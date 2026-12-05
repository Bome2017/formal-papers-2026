module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gunnar Birke, Christian Engwer, Sandra May,
   Louis Petri, Hendrik Ranocha, "An Energy-Preserving Domain of Dependence Stabilization for
   the Linear Wave Equation on Cut-Cell Meshes", arXiv:2601.19877,
   https://arxiv.org/abs/2601.19877. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_19877.DoDStabilization

import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Energy-Preserving and Reflecting Propagation Forms and Energy Conservation

Formalizes the energy-preservation and wall-reflection theory for Domain of Dependence (DoD)
propagation forms from Section 4 of Birke, Engwer, May, Petri, and Ranocha (`arXiv:2601.19877`):
energy-preserving propagation forms (flux-potential and energy-conservative flux conditions),
energy preservation of the central propagation forms, reflecting propagation forms across wall
boundary faces, the kernel-perturbed reflecting central propagation forms and canonical cellwise
choice, and cellwise as well as global energy conservation $J_h^{0,E}(u_h, u_h) +
J_h^{1,E}(u_h, u_h) = 0$ and $J_h^a(u_h, u_h) = 0$ under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2601_19877.IsEnergyPreserving`, `isEnergyPreserving_iff`,
  `isEnergyPreserving_centralPropForms`
* `Papers.arxiv_2601_19877.IsReflecting`, `isReflecting_iff`,
  `IsReflecting.surf_mirror_add_eq_zero`, `IsReflecting.surf_mirror_self_add_eq_zero`
* `Papers.arxiv_2601_19877.reflectingKernelSurf`, `reflectingKernelSurf_add_swap_eq_zero`,
  `reflectingKernelSurf_sum_eq_zero`, `reflectingCentralPropForms`,
  `isReflecting_reflectingCentralPropForms`, `isEnergyPreserving_reflectingCentralPropForms`
* `Papers.arxiv_2601_19877.canonicalDoDPropForms`, `canonicalDoDPropForms_of_no_extFaces`,
  `isEnergyPreserving_canonicalDoDPropForms`, `isReflecting_canonicalDoDPropForms`
* `Papers.arxiv_2601_19877.dodCellCentralStab_self_eq_zero`, `dodCentralStab_self_eq_zero`,
  `dodCentralStab_canonical_self_eq_zero`

## Source correspondence

* `main.tex`:
  Definition 9 (`def: energy preserving propagation forms`, `item: flux potential`,
  `item: energy conservative flux`), Proposition 1
  (`prop: energy preservation central propagation forms`,
  `eq: central propagation form splitting`, `eq: central propagation form symmetry`),
  Definition 10 (`def: reflected propagation form`, `eq: reflected propagation form`),
  Example 2 (`exam: reflecting propagation forms`, `eq: reflected central propagation forms`),
  Section 5.1 (`main.tex` line 1142 canonical choice), and Proposition 2
  (`prop: l2-conservation`).
-/

public section

noncomputable section

open Bornology Filter Matrix MeasureTheory Metric Module Set TauCeti TopologicalSpace
open scoped ContDiff ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2601_19877

/-! ### 1. Energy-Preserving Propagation Forms and Central Forms (Definition 9, Proposition 1) -/

section EnergyPreservingForms

variable {Ω : Set (EuclideanSpace ℝ (Fin 2))}

/-- Energy-preserving conditions on a set of propagation forms `P` on cell `E`:
the flux-potential identity relating the volume flux-gradient integral to diagonal surface forms,
and the energy-conservative jump identity in the third argument. -/
structure IsEnergyPreserving (M : CutCellMesh Ω) {r : ℕ} {c : ℝ} {E : M.Cell}
    (P : PropagationForms M r c E) : Prop where
  /-- Flux-potential property: scaled cell integral of `f(w) · ∇w` equals the symmetrized
  diagonal surface propagation forms. -/
  flux_potential :
    ∀ i j : Fin (M.faceCount E), i ≠ j → ∀ w : PolyVec r,
      (2 / ((M.faceCount E : ℝ) * ((M.faceCount E : ℝ) - 1))) *
        (∫ x in M.cell E, fluxDotGrad c w w x) =
      (1 / 2 : ℝ) * P.surf i j w w w + (1 / 2 : ℝ) * P.surf j i w w w
  /-- Energy-conservative flux property: testing `p_{ij}^E(u^μ, u^ν, ·)` against `u^μ - u^ν`
  equals half the difference of the diagonal cubic terms. -/
  energy_conservative_flux :
    ∀ i j : Fin (M.faceCount E), i ≠ j → ∀ uμ uν : PolyVec r,
      P.surf i j uμ uν (uμ - uν) =
        (1 / 2 : ℝ) * P.surf i j uμ uμ uμ - (1 / 2 : ℝ) * P.surf i j uν uν uν

theorem isEnergyPreserving_iff (M : CutCellMesh Ω) {r : ℕ} {c : ℝ} {E : M.Cell}
    (P : PropagationForms M r c E) :
    IsEnergyPreserving M P ↔
      (∀ i j : Fin (M.faceCount E), i ≠ j → ∀ w : PolyVec r,
        (2 / ((M.faceCount E : ℝ) * ((M.faceCount E : ℝ) - 1))) *
          (∫ x in M.cell E, fluxDotGrad c w w x) =
        (1 / 2 : ℝ) * P.surf i j w w w + (1 / 2 : ℝ) * P.surf j i w w w) ∧
      (∀ i j : Fin (M.faceCount E), i ≠ j → ∀ uμ uν : PolyVec r,
        P.surf i j uμ uν (uμ - uν) =
          (1 / 2 : ℝ) * P.surf i j uμ uμ uμ - (1 / 2 : ℝ) * P.surf i j uν uν uν) :=
  ⟨fun h ↦ ⟨h.flux_potential, h.energy_conservative_flux⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩

private lemma integrableOn_cell_of_continuous_local (M : CutCellMesh Ω) (E : M.Cell)
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : Continuous f) :
    IntegrableOn f (M.cell E) volume :=
  let ⟨_, hC⟩ := (M.isCompact_closure_cell E).exists_bound_of_continuousOn hf.continuousOn
  Measure.integrableOn_of_bounded
    ((M.isCompact_closure_cell E).measure_lt_top.trans_le' (measure_mono subset_closure)).ne
    hf.aestronglyMeasurable ((ae_restrict_mem (M.measurableSet_cell E)).mono
      fun x hx ↦ hC x (subset_closure hx))

/-- Any propagation forms sharing the central volume and adjoint volume forms satisfy the
flux-potential condition via symmetry of `f_k` and pairwise surface-volume balance. -/
theorem flux_potential_of_centralVol (M : CutCellMesh Ω) {r : ℕ} {c : ℝ} {E : M.Cell}
    (P : PropagationForms M r c E)
    (hvol : P.vol = centralVolPropForm M c E)
    (hvolAdj : P.volAdj = centralVolAdjPropForm M c E)
    (i j : Fin (M.faceCount E)) (hij : i ≠ j) (w : PolyVec r) :
    (2 / ((M.faceCount E : ℝ) * ((M.faceCount E : ℝ) - 1))) *
      (∫ x in M.cell E, fluxDotGrad c w w x) =
    (1 / 2 : ℝ) * P.surf i j w w w + (1 / 2 : ℝ) * P.surf j i w w w := by
  have hf : IntegrableOn (fluxDotGrad c w w) (M.cell E) volume :=
    integrableOn_cell_of_continuous_local M E (continuous_fluxDotGrad c w w)
  have hd : IntegrableOn (fun x ↦ ⟪divFlux c w x, evalPolyVec w x⟫) (M.cell E) volume :=
    integrableOn_cell_of_continuous_local M E
      ((continuous_divFlux c w).inner (continuous_evalPolyVec w))
  have hint_split :
      ∫ x in M.cell E, fluxDotGrad c w w x =
        (1 / 2 : ℝ) * (∫ x in M.cell E, fluxDotGrad c w w x) +
          (1 / 2 : ℝ) * ∫ x in M.cell E, ⟪divFlux c w x, evalPolyVec w x⟫ := by
    have hpt : fluxDotGrad c w w =
        fun x ↦ (1 / 2 : ℝ) * fluxDotGrad c w w x +
          (1 / 2 : ℝ) * ⟪divFlux c w x, evalPolyVec w x⟫ := by
      funext x
      exact fluxDotGrad_self_eq_half_add_divFlux c w x
    conv_lhs => rw [hpt]
    rw [integral_add (hf.const_mul _) (hd.const_mul _), integral_const_mul, integral_const_mul]
  have hvol_diag : P.vol w w w =
      (2 / ((M.faceCount E : ℝ) * ((M.faceCount E : ℝ) - 1))) *
        ∫ x in M.cell E, fluxDotGrad c w w x := by
    rw [hvol, centralVolPropForm_def]
    dsimp only
    congr 1
    refine setIntegral_congr_fun (M.measurableSet_cell E) fun x _ ↦ ?_
    ring
  have hvolAdj_diag : P.volAdj w w w =
      (2 / ((M.faceCount E : ℝ) * ((M.faceCount E : ℝ) - 1))) *
        ∫ x in M.cell E, ⟪divFlux c w x, evalPolyVec w x⟫ := by
    rw [hvolAdj, centralVolAdjPropForm_def]
    dsimp only
    congr 1
    refine setIntegral_congr_fun (M.measurableSet_cell E) fun x _ ↦ ?_
    rw [inner_add_left]
    ring
  calc
    (2 / ((M.faceCount E : ℝ) * ((M.faceCount E : ℝ) - 1))) *
        (∫ x in M.cell E, fluxDotGrad c w w x)
      = (1 / 2 : ℝ) *
          ((2 / ((M.faceCount E : ℝ) * ((M.faceCount E : ℝ) - 1))) *
            ∫ x in M.cell E, fluxDotGrad c w w x) +
        (1 / 2 : ℝ) *
          ((2 / ((M.faceCount E : ℝ) * ((M.faceCount E : ℝ) - 1))) *
            ∫ x in M.cell E, ⟪divFlux c w x, evalPolyVec w x⟫) := by
          conv_lhs => rw [hint_split]
          ring
    _ = (1 / 2 : ℝ) * (P.vol w w w + P.volAdj w w w) := by
          rw [← hvol_diag, ← hvolAdj_diag]; ring
    _ = (1 / 2 : ℝ) * P.surf i j w w w + (1 / 2 : ℝ) * P.surf j i w w w := by
          rw [← P.balance i j hij w w w]; ring

/-- Any propagation forms whose surface forms satisfy the central splitting and diagonal
swap-symmetry identities satisfy the energy-conservative flux condition. -/
theorem energy_conservative_flux_of_split_symm (M : CutCellMesh Ω) {r : ℕ} {c : ℝ} {E : M.Cell}
    (P : PropagationForms M r c E)
    (hsplit : ∀ i j uμ uν w,
      P.surf i j uμ uν w = (1 / 2 : ℝ) * P.surf i j uμ uμ w + (1 / 2 : ℝ) * P.surf i j uν uν w)
    (hsymm : ∀ i j uμ uν, P.surf i j uμ uμ uν = P.surf i j uν uν uμ)
    (i j : Fin (M.faceCount E)) (_hij : i ≠ j) (uμ uν : PolyVec r) :
    P.surf i j uμ uν (uμ - uν) =
      (1 / 2 : ℝ) * P.surf i j uμ uμ uμ - (1 / 2 : ℝ) * P.surf i j uν uν uν := by
  rw [P.surf_sub_right, hsplit i j uμ uν uμ, hsplit i j uμ uν uν, hsymm i j uν uμ]
  ring

/-- The central propagation forms on cell `E` are energy preserving. -/
theorem isEnergyPreserving_centralPropForms (M : CutCellMesh Ω) (r : ℕ) (c : ℝ) (E : M.Cell) :
    IsEnergyPreserving M (centralPropForms M r c E) where
  flux_potential :=
    flux_potential_of_centralVol M (centralPropForms M r c E)
      (centralPropForms_vol M r c E) (centralPropForms_volAdj M r c E)
  energy_conservative_flux :=
    energy_conservative_flux_of_split_symm M (centralPropForms M r c E)
      (fun i j uμ uν w ↦ by
        rw [centralPropForms_surf]
        exact centralSurfPropForm_self_split M c E i j uμ uν w)
      (fun i j uμ uν ↦ by
        rw [centralPropForms_surf]
        exact centralSurfPropForm_self_symm M c E i j uμ uν)

end EnergyPreservingForms

/-! ### 2. Reflecting Propagation Forms (Definition 10) -/

section ReflectingForms

variable {Ω : Set (EuclideanSpace ℝ (Fin 2))}

/-- Reflecting wall condition on propagation forms `P` on cell `E`: for every boundary face
`γ_i ∈ M.extFaces` and every distinct face index `j ≠ i`, mirroring across `γ_i` skew-symmetrizes
`p_{ji}^E`. -/
def IsReflecting (M : CutCellMesh Ω) {r : ℕ} {c : ℝ} {E : M.Cell}
    (P : PropagationForms M r c E) : Prop :=
  ∀ i : Fin (M.faceCount E), M.faceAt E i ∈ M.extFaces →
    ∀ j : Fin (M.faceCount E), j ≠ i → ∀ uμ uν w : PolyVec r,
      P.surf j i uμ
        (mirrorPolyVec (M.faceNormal (M.faceAt E i)) (M.faceOffset (M.faceAt E i)) uν) w =
      - P.surf j i
          (mirrorPolyVec (M.faceNormal (M.faceAt E i)) (M.faceOffset (M.faceAt E i)) uμ) uν
          (mirrorPolyVec (M.faceNormal (M.faceAt E i)) (M.faceOffset (M.faceAt E i)) w)

theorem IsReflecting_def (M : CutCellMesh Ω) {r : ℕ} {c : ℝ} {E : M.Cell}
    (P : PropagationForms M r c E) :
    IsReflecting M P =
      (∀ i : Fin (M.faceCount E), M.faceAt E i ∈ M.extFaces →
        ∀ j : Fin (M.faceCount E), j ≠ i → ∀ uμ uν w : PolyVec r,
          P.surf j i uμ
            (mirrorPolyVec (M.faceNormal (M.faceAt E i)) (M.faceOffset (M.faceAt E i)) uν) w =
          - P.surf j i
              (mirrorPolyVec (M.faceNormal (M.faceAt E i)) (M.faceOffset (M.faceAt E i)) uμ) uν
              (mirrorPolyVec (M.faceNormal (M.faceAt E i)) (M.faceOffset (M.faceAt E i)) w)) := by
  rfl

@[simp]
theorem isReflecting_iff (M : CutCellMesh Ω) {r : ℕ} {c : ℝ} {E : M.Cell}
    (P : PropagationForms M r c E) :
    IsReflecting M P ↔
      ∀ i : Fin (M.faceCount E), M.faceAt E i ∈ M.extFaces →
        ∀ j : Fin (M.faceCount E), j ≠ i → ∀ uμ uν w : PolyVec r,
          P.surf j i uμ
            (mirrorPolyVec (M.faceNormal (M.faceAt E i)) (M.faceOffset (M.faceAt E i)) uν) w =
          - P.surf j i
              (mirrorPolyVec (M.faceNormal (M.faceAt E i)) (M.faceOffset (M.faceAt E i)) uμ) uν
              (mirrorPolyVec (M.faceNormal (M.faceAt E i)) (M.faceOffset (M.faceAt E i)) w) :=
  Iff.rfl

/-- On a cell with no boundary faces, every set of propagation forms is vacuously reflecting. -/
theorem isReflecting_of_no_extFaces (M : CutCellMesh Ω) {r : ℕ} {c : ℝ} {E : M.Cell}
    (P : PropagationForms M r c E)
    (hno : ∀ γ ∈ M.cellFaces E, γ ∉ M.extFaces) :
    IsReflecting M P :=
  fun i hi ↦ False.elim (hno (M.faceAt E i) (M.faceAt_mem E i) hi)

/-- First diagonal consequence of `IsReflecting`: testing `(v^M, v)` against `v + v^M` vanishes
for `γ_i ∈ M.extFaces` and `j ≠ i`. -/
theorem IsReflecting.surf_mirror_add_eq_zero {M : CutCellMesh Ω} {r : ℕ} {c : ℝ} {E : M.Cell}
    {P : PropagationForms M r c E} (hRefl : IsReflecting M P)
    {i j : Fin (M.faceCount E)} (hi : M.faceAt E i ∈ M.extFaces) (hji : j ≠ i)
    (v : PolyVec r) :
    let vM := mirrorPolyVec (M.faceNormal (M.faceAt E i)) (M.faceOffset (M.faceAt E i)) v
    P.surf j i vM v (v + vM) = 0 := by
  intro vM
  have h1 : P.surf j i vM v (v + vM) = P.surf j i vM v v + P.surf j i vM v vM :=
    P.surf_add_right j i vM v v vM
  have h2 : P.surf j i vM v v = P.surf j i v vM v := P.surf_symm j i vM v v
  have h3 : P.surf j i v vM v = -P.surf j i vM v vM := hRefl i hi j hji v v v
  linarith

/-- Second diagonal consequence of `IsReflecting`: the mirrored cubic term `(v^M, v^M, v^M)`
cancels `(v, v, v)` for `γ_i ∈ M.extFaces` and `j ≠ i`. -/
theorem IsReflecting.surf_mirror_self_add_eq_zero {M : CutCellMesh Ω} {r : ℕ} {c : ℝ} {E : M.Cell}
    {P : PropagationForms M r c E} (hRefl : IsReflecting M P)
    {i j : Fin (M.faceCount E)} (hi : M.faceAt E i ∈ M.extFaces) (hji : j ≠ i)
    (v : PolyVec r) :
    let vM := mirrorPolyVec (M.faceNormal (M.faceAt E i)) (M.faceOffset (M.faceAt E i)) v
    P.surf j i vM vM vM + P.surf j i v v v = 0 := by
  intro vM
  have hinv :
      mirrorPolyVec (M.faceNormal (M.faceAt E i)) (M.faceOffset (M.faceAt E i)) vM = v :=
    mirrorPolyVec_involutive (M.faceNormal_norm (M.faceAt E i)) (M.faceOffset (M.faceAt E i)) v
  have h := hRefl i hi j hji v vM v
  rw [hinv] at h
  linarith

end ReflectingForms

/-! ### 3. Reflecting Central Propagation Forms and Canonical Choice (Example 2) -/

section ReflectingCentralForms

variable {Ω : Set (EuclideanSpace ℝ (Fin 2))}

/-- Kernel perturbation `\tilde{p}_{jk}^E(u^μ, u^ν, w)` around boundary face index `i₀` on cell
`E`, annihilating both pairwise sums `\tilde{p}_{jk}^E + \tilde{p}_{kj}^E` and incoming face sums
`∑_{j ≠ k} \tilde{p}_{jk}^E`. -/
def reflectingKernelSurf (M : CutCellMesh Ω) (r : ℕ) (c : ℝ) (E : M.Cell)
    (i₀ j k : Fin (M.faceCount E)) (uμ uν w : PolyVec r) : ℝ :=
  let K : ℝ := M.faceCount E
  if j = k then
    0
  else if j = i₀ then
    - ((K - 2) / (K * (K - 1))) * cellSurfaceForm M c E (M.faceAt E k) uμ uν w +
      (1 / (K * (K - 1))) *
        ∑ m ∈ (Finset.univ.erase i₀).erase k,
          cellSurfaceForm M c E (M.faceAt E m) uμ uν w
  else if k = i₀ then
    ((K - 2) / (K * (K - 1))) * cellSurfaceForm M c E (M.faceAt E j) uμ uν w -
      (1 / (K * (K - 1))) *
        ∑ m ∈ (Finset.univ.erase i₀).erase j,
          cellSurfaceForm M c E (M.faceAt E m) uμ uν w
  else
    (1 / (K * (K - 1))) * cellSurfaceForm M c E (M.faceAt E k) uμ uν w -
      (1 / (K * (K - 1))) * cellSurfaceForm M c E (M.faceAt E j) uμ uν w

theorem reflectingKernelSurf_def (M : CutCellMesh Ω) (r : ℕ) (c : ℝ) (E : M.Cell)
    (i₀ j k : Fin (M.faceCount E)) (uμ uν w : PolyVec r) :
    reflectingKernelSurf M r c E i₀ j k uμ uν w =
      let K : ℝ := M.faceCount E
      if j = k then
        0
      else if j = i₀ then
        - ((K - 2) / (K * (K - 1))) * cellSurfaceForm M c E (M.faceAt E k) uμ uν w +
          (1 / (K * (K - 1))) *
            ∑ m ∈ (Finset.univ.erase i₀).erase k,
              cellSurfaceForm M c E (M.faceAt E m) uμ uν w
      else if k = i₀ then
        ((K - 2) / (K * (K - 1))) * cellSurfaceForm M c E (M.faceAt E j) uμ uν w -
          (1 / (K * (K - 1))) *
            ∑ m ∈ (Finset.univ.erase i₀).erase j,
              cellSurfaceForm M c E (M.faceAt E m) uμ uν w
      else
        (1 / (K * (K - 1))) * cellSurfaceForm M c E (M.faceAt E k) uμ uν w -
          (1 / (K * (K - 1))) * cellSurfaceForm M c E (M.faceAt E j) uμ uν w := by
  rfl

@[simp, grind =]
theorem reflectingKernelSurf_diag (M : CutCellMesh Ω) (r : ℕ) (c : ℝ) (E : M.Cell)
    (i₀ j : Fin (M.faceCount E)) (uμ uν w : PolyVec r) :
    reflectingKernelSurf M r c E i₀ j j uμ uν w = 0 := by
  simp [reflectingKernelSurf_def]

theorem reflectingKernelSurf_symm_args (M : CutCellMesh Ω) (r : ℕ) (c : ℝ) (E : M.Cell)
    (i₀ j k : Fin (M.faceCount E)) (uμ uν w : PolyVec r) :
    reflectingKernelSurf M r c E i₀ j k uμ uν w =
      reflectingKernelSurf M r c E i₀ j k uν uμ w := by
  simp only [reflectingKernelSurf_def, cellSurfaceForm_comm M c E _ uμ uν w]

theorem reflectingKernelSurf_add_right (M : CutCellMesh Ω) (r : ℕ) (c : ℝ) (E : M.Cell)
    (i₀ j k : Fin (M.faceCount E)) (uμ uν w₁ w₂ : PolyVec r) :
    reflectingKernelSurf M r c E i₀ j k uμ uν (w₁ + w₂) =
      reflectingKernelSurf M r c E i₀ j k uμ uν w₁ +
        reflectingKernelSurf M r c E i₀ j k uμ uν w₂ := by
  simp only [reflectingKernelSurf_def]
  split_ifs
  · ring
  · simp only [cellSurfaceForm_add_right, Finset.sum_add_distrib]; ring
  · simp only [cellSurfaceForm_add_right, Finset.sum_add_distrib]; ring
  · simp only [cellSurfaceForm_add_right]; ring

theorem reflectingKernelSurf_smul_right (M : CutCellMesh Ω) (r : ℕ) (c : ℝ) (E : M.Cell)
    (i₀ j k : Fin (M.faceCount E)) (a : ℝ) (uμ uν w : PolyVec r) :
    reflectingKernelSurf M r c E i₀ j k uμ uν (a • w) =
      a * reflectingKernelSurf M r c E i₀ j k uμ uν w := by
  simp only [reflectingKernelSurf_def]
  split_ifs
  · ring
  · simp only [cellSurfaceForm_smul_right, ← Finset.mul_sum]; ring
  · simp only [cellSurfaceForm_smul_right, ← Finset.mul_sum]; ring
  · simp only [cellSurfaceForm_smul_right]; ring

theorem reflectingKernelSurf_self_split (M : CutCellMesh Ω) (r : ℕ) (c : ℝ) (E : M.Cell)
    (i₀ j k : Fin (M.faceCount E)) (uμ uν w : PolyVec r) :
    reflectingKernelSurf M r c E i₀ j k uμ uν w =
      (1 / 2 : ℝ) * reflectingKernelSurf M r c E i₀ j k uμ uμ w +
        (1 / 2 : ℝ) * reflectingKernelSurf M r c E i₀ j k uν uν w := by
  simp only [reflectingKernelSurf_def]
  split_ifs
  · ring
  · simp only [cellSurfaceForm_self_split M c E _ uμ uν w, Finset.sum_add_distrib,
      ← Finset.mul_sum]
    ring
  · simp only [cellSurfaceForm_self_split M c E _ uμ uν w, Finset.sum_add_distrib,
      ← Finset.mul_sum]
    ring
  · simp only [cellSurfaceForm_self_split M c E _ uμ uν w]
    ring

theorem reflectingKernelSurf_self_symm (M : CutCellMesh Ω) (r : ℕ) (c : ℝ) (E : M.Cell)
    (i₀ j k : Fin (M.faceCount E)) (uμ uν : PolyVec r) :
    reflectingKernelSurf M r c E i₀ j k uμ uμ uν =
      reflectingKernelSurf M r c E i₀ j k uν uν uμ := by
  simp only [reflectingKernelSurf_def, cellSurfaceForm_self_symm M c E _ uμ uν]

/-- Skew-symmetry `\tilde{p}_{jk}^E + \tilde{p}_{kj}^E = 0` in the face indices `(j, k)`. -/
theorem reflectingKernelSurf_add_swap_eq_zero (M : CutCellMesh Ω) (r : ℕ) (c : ℝ) (E : M.Cell)
    (i₀ j k : Fin (M.faceCount E)) (uμ uν w : PolyVec r) :
    reflectingKernelSurf M r c E i₀ j k uμ uν w +
      reflectingKernelSurf M r c E i₀ k j uμ uν w = 0 := by
  by_cases hjk : j = k
  · subst hjk; simp
  have hkj : k ≠ j := Ne.symm hjk
  simp only [reflectingKernelSurf_def, ite_eq_right_iff.mpr fun h ↦ absurd h hjk,
    ite_eq_right_iff.mpr fun h ↦ absurd h hkj]
  by_cases hji : j = i₀
  · subst hji
    simp only [ite_true, ite_eq_right_iff.mpr fun h ↦ absurd h hkj]
    ring
  · by_cases hki : k = i₀
    · subst hki
      simp only [ite_true, ite_eq_right_iff.mpr fun h ↦ absurd h hji]
      ring
    · simp only [ite_eq_right_iff.mpr fun h ↦ absurd h hji,
        ite_eq_right_iff.mpr fun h ↦ absurd h hki]
      ring

/-- Zero incoming face sum `∑_{j ≠ k} \tilde{p}_{jk}^E = 0` for every face index `k`. -/
theorem reflectingKernelSurf_sum_eq_zero (M : CutCellMesh Ω) (r : ℕ) (c : ℝ) (E : M.Cell)
    (i₀ k : Fin (M.faceCount E)) (uμ uν w : PolyVec r) :
    ∑ j ∈ Finset.univ.erase k, reflectingKernelSurf M r c E i₀ j k uμ uν w = 0 := by
  have h3 : 3 ≤ M.faceCount E := M.three_le_faceCount E
  let K : ℝ := M.faceCount E
  let b : Fin (M.faceCount E) → ℝ :=
    fun m ↦ cellSurfaceForm M c E (M.faceAt E m) uμ uν w
  by_cases hki : k = i₀
  · subst hki
    let S : Finset (Fin (M.faceCount E)) := Finset.univ.erase k
    have hS_erase_card : ∀ m ∈ S, ((S.erase m).card : ℝ) = K - 2 := fun m hm ↦ by
      have hc : (S.erase m).card = M.faceCount E - 2 := by
        rw [Finset.card_erase_of_mem hm]
        simp [S, Finset.card_erase_of_mem]
        omega
      rw [hc, Nat.cast_sub (by omega)]
      norm_num [K]
    have hterm : ∀ j ∈ S,
        reflectingKernelSurf M r c E k j k uμ uν w =
          ((K - 2) / (K * (K - 1))) * b j -
            (1 / (K * (K - 1))) * ∑ m ∈ S.erase j, b m := fun j hj ↦ by
      have hjk : j ≠ k := (Finset.mem_erase.1 hj).1
      simp only [reflectingKernelSurf_def, ite_eq_right_iff.mpr fun h ↦ absurd h hjk, ite_true]
      rfl
    have hdouble :
        ∑ j ∈ S, ∑ m ∈ S.erase j, b m = (K - 2) * ∑ m ∈ S, b m := by
      have hinner : ∀ j ∈ S,
          ∑ m ∈ S.erase j, b m = ∑ m ∈ S, if m = j then 0 else b m := fun j hj ↦ by
        have hsplit := Finset.add_sum_erase S (fun m ↦ if m = j then (0 : ℝ) else b m) hj
        simp only [ite_true, zero_add] at hsplit
        rw [← hsplit]
        exact Finset.sum_congr rfl fun m hm ↦
          (ite_eq_right_iff.mpr fun hmj ↦ absurd hmj (Finset.mem_erase.1 hm).1).symm
      rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
      have houter : ∀ m ∈ S,
          (∑ j ∈ S, if m = j then 0 else b m) = (K - 2) * b m := fun m hm ↦ by
        have hsplit := Finset.add_sum_erase S (fun j ↦ if m = j then (0 : ℝ) else b m) hm
        simp only [ite_true, zero_add] at hsplit
        have heq : (∑ j ∈ S.erase m, if m = j then (0 : ℝ) else b m) =
            ∑ j ∈ S.erase m, b m :=
          Finset.sum_congr rfl fun j hj ↦
            ite_eq_right_iff.mpr fun hmj ↦ absurd hmj.symm (Finset.mem_erase.1 hj).1
        rw [← hsplit, heq, Finset.sum_const, nsmul_eq_mul, hS_erase_card m hm]
      rw [Finset.sum_congr rfl houter, ← Finset.mul_sum]
    change ∑ j ∈ S, reflectingKernelSurf M r c E k j k uμ uν w = 0
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, hdouble]
    ring
  · have hi₀_mem : i₀ ∈ (Finset.univ : Finset (Fin (M.faceCount E))).erase k :=
      Finset.mem_erase.2 ⟨Ne.symm hki, Finset.mem_univ i₀⟩
    rw [← Finset.add_sum_erase _ _ hi₀_mem]
    have hcomm : ((Finset.univ : Finset (Fin (M.faceCount E))).erase k).erase i₀ =
        (Finset.univ.erase i₀).erase k := Finset.erase_right_comm
    let T : Finset (Fin (M.faceCount E)) := (Finset.univ.erase i₀).erase k
    have hT_card : (T.card : ℝ) = K - 2 := by
      have hk_mem : k ∈ (Finset.univ : Finset (Fin (M.faceCount E))).erase i₀ :=
        Finset.mem_erase.2 ⟨hki, Finset.mem_univ k⟩
      have hc : T.card = M.faceCount E - 2 := by
        rw [Finset.card_erase_of_mem hk_mem, Finset.card_erase_of_mem (Finset.mem_univ i₀)]
        simp only [Finset.card_univ, Fintype.card_fin]
        omega
      rw [hc, Nat.cast_sub (by omega)]
      norm_num [K]
    have hfirst :
        reflectingKernelSurf M r c E i₀ i₀ k uμ uν w =
          - ((K - 2) / (K * (K - 1))) * b k + (1 / (K * (K - 1))) * ∑ m ∈ T, b m := by
      have hik : i₀ ≠ k := Ne.symm hki
      rw [reflectingKernelSurf_def]
      dsimp only
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hik,
        ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    have hrest : ∀ j ∈ T,
        reflectingKernelSurf M r c E i₀ j k uμ uν w =
          (1 / (K * (K - 1))) * b k - (1 / (K * (K - 1))) * b j := fun j hj ↦ by
      have hjk : j ≠ k := (Finset.mem_erase.1 hj).1
      have hji : j ≠ i₀ := (Finset.mem_erase.1 (Finset.mem_erase.1 hj).2).1
      simp only [reflectingKernelSurf_def,
        ite_eq_right_iff.mpr fun h ↦ absurd h hjk,
        ite_eq_right_iff.mpr fun h ↦ absurd h hji,
        ite_eq_right_iff.mpr fun h ↦ absurd h hki]
      rfl
    rw [hcomm]
    change reflectingKernelSurf M r c E i₀ i₀ k uμ uν w +
        ∑ j ∈ T, reflectingKernelSurf M r c E i₀ j k uμ uν w = 0
    rw [hfirst, Finset.sum_congr rfl hrest, Finset.sum_sub_distrib, Finset.sum_const,
      nsmul_eq_mul, hT_card, ← Finset.mul_sum]
    ring

/-- Reflecting central propagation forms `p^{E,M} = p^{E,Z} + \tilde{p}^E` around face index
`i₀` on cell `E`, keeping the central volume propagation forms `p_V^{E,Z}` and `p_V^{E,Z,*}`. -/
def reflectingCentralPropForms (M : CutCellMesh Ω) (r : ℕ) (c : ℝ) (E : M.Cell)
    (i₀ : Fin (M.faceCount E)) : PropagationForms M r c E where
  surf j k uμ uν w :=
    centralSurfPropForm M c E j k uμ uν w + reflectingKernelSurf M r c E i₀ j k uμ uν w
  vol := centralVolPropForm M c E
  volAdj := centralVolAdjPropForm M c E
  surf_symm j k uμ uν w := by
    have hs := (centralPropForms M r c E).surf_symm j k uμ uν w
    rw [centralPropForms_surf] at hs
    rw [hs, reflectingKernelSurf_symm_args M r c E i₀ j k uμ uν w]
  vol_symm uμ uν w := by
    simpa only [centralPropForms_vol] using (centralPropForms M r c E).vol_symm uμ uν w
  volAdj_symm uμ uν w := by
    simpa only [centralPropForms_volAdj] using (centralPropForms M r c E).volAdj_symm uμ uν w
  surf_add_right j k uμ uν w₁ w₂ := by
    have hs := (centralPropForms M r c E).surf_add_right j k uμ uν w₁ w₂
    rw [centralPropForms_surf] at hs
    rw [hs, reflectingKernelSurf_add_right M r c E i₀ j k uμ uν w₁ w₂]
    ring
  surf_smul_right j k a uμ uν w := by
    have hs := (centralPropForms M r c E).surf_smul_right j k a uμ uν w
    rw [centralPropForms_surf] at hs
    rw [hs, reflectingKernelSurf_smul_right M r c E i₀ j k a uμ uν w]
    ring
  vol_add_right uμ uν w₁ w₂ := by
    simpa only [centralPropForms_vol] using
      (centralPropForms M r c E).vol_add_right uμ uν w₁ w₂
  vol_smul_right a uμ uν w := by
    simpa only [centralPropForms_vol] using
      (centralPropForms M r c E).vol_smul_right a uμ uν w
  volAdj_add_right uμ uν w₁ w₂ := by
    simpa only [centralPropForms_volAdj] using
      (centralPropForms M r c E).volAdj_add_right uμ uν w₁ w₂
  volAdj_smul_right a uμ uν w := by
    simpa only [centralPropForms_volAdj] using
      (centralPropForms M r c E).volAdj_smul_right a uμ uν w
  balance j k hjk uμ uν w := by
    have hbal := (centralPropForms M r c E).balance j k hjk uμ uν w
    simp only [centralPropForms_surf, centralPropForms_vol, centralPropForms_volAdj] at hbal
    have hker := reflectingKernelSurf_add_swap_eq_zero M r c E i₀ j k uμ uν w
    linarith
  consistency k uμ uν w := by
    have hcons := (centralPropForms M r c E).consistency k uμ uν w
    simp only [centralPropForms_surf] at hcons
    have hker := reflectingKernelSurf_sum_eq_zero M r c E i₀ k uμ uν w
    rw [Finset.sum_add_distrib, hcons, hker, add_zero]

@[simp, grind =]
theorem reflectingCentralPropForms_surf_apply (M : CutCellMesh Ω) (r : ℕ) (c : ℝ) (E : M.Cell)
    (i₀ j k : Fin (M.faceCount E)) (uμ uν w : PolyVec r) :
    (reflectingCentralPropForms M r c E i₀).surf j k uμ uν w =
      centralSurfPropForm M c E j k uμ uν w + reflectingKernelSurf M r c E i₀ j k uμ uν w := by
  rfl

@[simp, grind =]
theorem reflectingCentralPropForms_vol (M : CutCellMesh Ω) (r : ℕ) (c : ℝ) (E : M.Cell)
    (i₀ : Fin (M.faceCount E)) :
    (reflectingCentralPropForms M r c E i₀).vol = centralVolPropForm M c E := by rfl

@[simp, grind =]
theorem reflectingCentralPropForms_volAdj (M : CutCellMesh Ω) (r : ℕ) (c : ℝ) (E : M.Cell)
    (i₀ : Fin (M.faceCount E)) :
    (reflectingCentralPropForms M r c E i₀).volAdj = centralVolAdjPropForm M c E := by rfl

/-- Explicit collapse of `p_{ji₀}^{E,M}` to `(1 / (K - 1)) b_{γ_{i₀}}^E` for `j ≠ i₀`. -/
theorem reflectingCentralPropForms_surf_to_ref (M : CutCellMesh Ω) (r : ℕ) (c : ℝ) (E : M.Cell)
    (i₀ j : Fin (M.faceCount E)) (hji : j ≠ i₀) (uμ uν w : PolyVec r) :
    (reflectingCentralPropForms M r c E i₀).surf j i₀ uμ uν w =
      (1 / ((M.faceCount E : ℝ) - 1)) * cellSurfaceForm M c E (M.faceAt E i₀) uμ uν w := by
  rw [reflectingCentralPropForms_surf_apply, centralSurfPropForm_def, reflectingKernelSurf_def]
  dsimp only
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hji,
    ite_eq_right_iff.mpr fun h ↦ absurd h hji,
    ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
  have hcomm : ((Finset.univ : Finset (Fin (M.faceCount E))).erase j).erase i₀ =
      (Finset.univ.erase i₀).erase j := Finset.erase_right_comm
  rw [hcomm]
  ring

/-- Skew-symmetry of the boundary surface form `surfaceForm M c γ` under polynomial mirroring
across `γ`. -/
theorem surfaceForm_mirrorPolyVec_skew (M : CutCellMesh Ω) {r : ℕ} (c : ℝ) (γ : M.Face)
    (uμ uν w : PolyVec r) :
    surfaceForm M c γ uμ (mirrorPolyVec (M.faceNormal γ) (M.faceOffset γ) uν) w =
      - surfaceForm M c γ (mirrorPolyVec (M.faceNormal γ) (M.faceOffset γ) uμ) uν
          (mirrorPolyVec (M.faceNormal γ) (M.faceOffset γ) w) := by
  rw [surfaceForm_def, surfaceForm_def, ← integral_neg]
  refine setIntegral_congr_fun (M.measurableSet_face γ) fun y hy ↦ ?_
  let n := M.faceNormal γ
  have hn : ‖n‖ = 1 := M.faceNormal_norm γ
  rw [evalPolyVec_mirrorPolyVec_on_face M uν γ hy,
    evalPolyVec_mirrorPolyVec_on_face M uμ γ hy,
    evalPolyVec_mirrorPolyVec_on_face M w γ hy]
  set Uμ := evalPolyVec uμ y
  set Uν := evalPolyVec uν y
  set W := evalPolyVec w y
  have h1 : ⟪dirFlux c n Uμ, W⟫ = -⟪dirFlux c n (mirrorState n Uμ), mirrorState n W⟫ := by
    have hskew := inner_dirFlux_mirrorState c hn (mirrorState n Uμ) W
    rwa [mirrorState_involutive hn Uμ] at hskew
  have h2 : ⟪dirFlux c n (mirrorState n Uν), W⟫ = -⟪dirFlux c n Uν, mirrorState n W⟫ :=
    inner_dirFlux_mirrorState c hn Uν W
  simp only [smul_add, inner_add_left, real_inner_smul_left]
  change (1 / 2 : ℝ) * ⟪dirFlux c n Uμ, W⟫ +
      (1 / 2 : ℝ) * ⟪dirFlux c n (mirrorState n Uν), W⟫ =
    - ((1 / 2 : ℝ) * ⟪dirFlux c n (mirrorState n Uμ), mirrorState n W⟫ +
      (1 / 2 : ℝ) * ⟪dirFlux c n Uν, mirrorState n W⟫)
  linarith

/-- When `γ_{i₀}` is a boundary face and `E` has at most one boundary face, the reflecting
central propagation forms `reflectingCentralPropForms M r c E i₀` satisfy `IsReflecting`. -/
theorem isReflecting_reflectingCentralPropForms (M : CutCellMesh Ω) (r : ℕ) (c : ℝ)
    (E : M.Cell) (i₀ : Fin (M.faceCount E)) (hi₀ : M.faceAt E i₀ ∈ M.extFaces)
    (huniq : ∀ γ₁ ∈ M.cellFaces E, ∀ γ₂ ∈ M.cellFaces E,
      γ₁ ∈ M.extFaces → γ₂ ∈ M.extFaces → γ₁ = γ₂) :
    IsReflecting M (reflectingCentralPropForms M r c E i₀) := by
  intro i hi j hji uμ uν w
  have hii₀ : i = i₀ :=
    M.faceAt_injective E (huniq _ (M.faceAt_mem E i) _ (M.faceAt_mem E i₀) hi hi₀)
  subst hii₀
  rw [reflectingCentralPropForms_surf_to_ref M r c E i j hji,
    reflectingCentralPropForms_surf_to_ref M r c E i j hji,
    cellSurfaceForm_eq_surfaceForm_of_mem_extFaces M c hi₀ (M.faceAt_mem E i),
    cellSurfaceForm_eq_surfaceForm_of_mem_extFaces M c hi₀ (M.faceAt_mem E i),
    surfaceForm_mirrorPolyVec_skew M c (M.faceAt E i) uμ uν w]
  ring

/-- The reflecting central propagation forms `reflectingCentralPropForms M r c E i₀` are energy
preserving for every cell `E` and every reference face index `i₀`. -/
theorem isEnergyPreserving_reflectingCentralPropForms (M : CutCellMesh Ω) (r : ℕ) (c : ℝ)
    (E : M.Cell) (i₀ : Fin (M.faceCount E)) :
    IsEnergyPreserving M (reflectingCentralPropForms M r c E i₀) where
  flux_potential :=
    flux_potential_of_centralVol M (reflectingCentralPropForms M r c E i₀) rfl rfl
  energy_conservative_flux :=
    energy_conservative_flux_of_split_symm M (reflectingCentralPropForms M r c E i₀)
      (fun j k uμ uν w ↦ by
        simp only [reflectingCentralPropForms_surf_apply,
          centralSurfPropForm_self_split M c E j k uμ uν w,
          reflectingKernelSurf_self_split M r c E i₀ j k uμ uν w]
        ring)
      (fun j k uμ uν ↦ by
        simp only [reflectingCentralPropForms_surf_apply,
          centralSurfPropForm_self_symm M c E j k uμ uν,
          reflectingKernelSurf_self_symm M r c E i₀ j k uμ uν])

/-- Canonical cellwise DoD propagation forms: uses `reflectingCentralPropForms` if cell `E` has a
boundary face in `M.extFaces`, and `centralPropForms` otherwise. -/
def canonicalDoDPropForms (M : CutCellMesh Ω) (r : ℕ) (c : ℝ) (E : M.Cell) :
    PropagationForms M r c E := by
  classical
  exact if h : ∃ i₀ : Fin (M.faceCount E), M.faceAt E i₀ ∈ M.extFaces then
    reflectingCentralPropForms M r c E h.choose
  else
    centralPropForms M r c E

theorem canonicalDoDPropForms_def (M : CutCellMesh Ω) (r : ℕ) (c : ℝ) (E : M.Cell) :
    canonicalDoDPropForms M r c E =
      by classical exact
        if h : ∃ i₀ : Fin (M.faceCount E), M.faceAt E i₀ ∈ M.extFaces then
          reflectingCentralPropForms M r c E h.choose
        else
          centralPropForms M r c E := by rfl

/-- When cell `E` has no boundary faces in `M.extFaces`, `canonicalDoDPropForms` coincides with
`centralPropForms`. -/
theorem canonicalDoDPropForms_of_no_extFaces (M : CutCellMesh Ω) (r : ℕ) (c : ℝ) (E : M.Cell)
    (hno : ∀ γ ∈ M.cellFaces E, γ ∉ M.extFaces) :
    canonicalDoDPropForms M r c E = centralPropForms M r c E := by
  classical
  have hnot : ¬ ∃ i₀ : Fin (M.faceCount E), M.faceAt E i₀ ∈ M.extFaces :=
    fun ⟨i₀, hi₀⟩ ↦ hno (M.faceAt E i₀) (M.faceAt_mem E i₀) hi₀
  rw [canonicalDoDPropForms_def, dite_eq_right hnot]

/-- When `γ_{i₀}` is the unique boundary face of `E`, `canonicalDoDPropForms` coincides with
`reflectingCentralPropForms M r c E i₀`. -/
theorem canonicalDoDPropForms_of_mem_extFaces (M : CutCellMesh Ω) (r : ℕ) (c : ℝ) (E : M.Cell)
    (i₀ : Fin (M.faceCount E)) (hi₀ : M.faceAt E i₀ ∈ M.extFaces)
    (huniq : ∀ γ₁ ∈ M.cellFaces E, ∀ γ₂ ∈ M.cellFaces E,
      γ₁ ∈ M.extFaces → γ₂ ∈ M.extFaces → γ₁ = γ₂) :
    canonicalDoDPropForms M r c E = reflectingCentralPropForms M r c E i₀ := by
  classical
  have hex : ∃ idx : Fin (M.faceCount E), M.faceAt E idx ∈ M.extFaces := ⟨i₀, hi₀⟩
  rw [canonicalDoDPropForms_def, dite_eq_left hex]
  have heq : hex.choose = i₀ :=
    M.faceAt_injective E
      (huniq _ (M.faceAt_mem E hex.choose) _ (M.faceAt_mem E i₀) hex.choose_spec hi₀)
  rw [heq]

/-- `canonicalDoDPropForms` is energy preserving on every cell `E`. -/
theorem isEnergyPreserving_canonicalDoDPropForms (M : CutCellMesh Ω) (r : ℕ) (c : ℝ)
    (E : M.Cell) :
    IsEnergyPreserving M (canonicalDoDPropForms M r c E) := by
  classical
  rw [canonicalDoDPropForms_def]
  by_cases h : ∃ i₀ : Fin (M.faceCount E), M.faceAt E i₀ ∈ M.extFaces
  · rw [dite_eq_left h]
    exact isEnergyPreserving_reflectingCentralPropForms M r c E h.choose
  · rw [dite_eq_right h]
    exact isEnergyPreserving_centralPropForms M r c E

/-- Under `DoDMeshHypotheses M α`, `canonicalDoDPropForms` is reflecting on every small cut cell
`E ∈ smallCells M α`. -/
theorem isReflecting_canonicalDoDPropForms {M : CutCellMesh Ω} {α : ℝ}
    (hMesh : DoDMeshHypotheses M α) (r : ℕ) (c : ℝ) {E : M.Cell}
    (hE : E ∈ smallCells M α) :
    IsReflecting M (canonicalDoDPropForms M r c E) := by
  classical
  rw [canonicalDoDPropForms_def]
  by_cases h : ∃ i₀ : Fin (M.faceCount E), M.faceAt E i₀ ∈ M.extFaces
  · rw [dite_eq_left h]
    exact isReflecting_reflectingCentralPropForms M r c E h.choose h.choose_spec
      (hMesh.at_most_one_extFace E hE)
  · rw [dite_eq_right h]
    exact fun i hi ↦ False.elim (h ⟨i, hi⟩)

end ReflectingCentralForms

/-! ### 4. Energy Conservation of Central DoD Stabilization (Proposition 2) -/

section EnergyConservation

variable {Ω : Set (EuclideanSpace ℝ (Fin 2))}

/-- On a boundary face `γ ∈ M.extFaces` of `E`, skew-symmetry of `A_n ∘ M_n` collapses
`b_γ^E(L_E u, L_E^γ u, L_E u)` to `(1 / 2) b_γ^E(L_E u, L_E u, L_E u)`. -/
theorem cellSurfaceForm_reflectedExtOp_eq_half_self (M : CutCellMesh Ω) {r : ℕ} (c : ℝ)
    {E : M.Cell} {γ : M.Face} (hγ : γ ∈ M.extFaces) (hE : γ ∈ M.cellFaces E)
    (u : DGFunction M r) :
    cellSurfaceForm M c E γ (extOp M E u) (reflectedExtOp M E γ u) (extOp M E u) =
      (1 / 2 : ℝ) * cellSurfaceForm M c E γ (extOp M E u) (extOp M E u) (extOp M E u) := by
  rw [cellSurfaceForm_self_split M c E γ (extOp M E u) (reflectedExtOp M E γ u) (extOp M E u)]
  have hm_zero :
      cellSurfaceForm M c E γ (reflectedExtOp M E γ u) (reflectedExtOp M E γ u)
        (extOp M E u) = 0 := by
    rw [cellSurfaceForm_eq_surfaceForm_of_mem_extFaces M c hγ hE, surfaceForm_def]
    trans (∫ y in M.face γ, (0 : ℝ) ∂μHE[1])
    · refine setIntegral_congr_fun (M.measurableSet_face γ) fun y hy ↦ ?_
      have h2 : ∀ z : EuclideanSpace ℝ (Fin 3), (1 / 2 : ℝ) • (z + z) = z := fun z ↦ by
        rw [← two_smul ℝ z, smul_smul]; norm_num
      rw [h2, evalPolyVec_reflectedExtOp_on_face M E γ u hy,
        inner_dirFlux_mirrorState_self c (M.faceNormal_norm γ)]
    · simp
  rw [hm_zero]
  ring

/-- Pairwise central volume stabilization evaluated on `(u, u)` rewritten exclusively in terms of
surface propagation forms via `P.balance` and `hEP.flux_potential`. -/
theorem dodPairVolTerm_self_eq_surf (M : CutCellMesh Ω) {r : ℕ} {c : ℝ} {E : M.Cell}
    (P : PropagationForms M r c E) (hEP : IsEnergyPreserving M P)
    {i j : Fin (M.faceCount E)} (hij : i ≠ j) (u : DGFunction M r) :
    let uE := extOp M E u
    let ui := unifiedExtOp M E i j .first u
    let uj := unifiedExtOp M E i j .second u
    dodPairVolTerm M P i j u u =
      - (P.surf i j ui uj uE + P.surf j i ui uj uE)
      + (1 / 2 : ℝ) * (P.surf i j uE uE uE + P.surf j i uE uE uE)
      + (1 / 2 : ℝ) * (P.surf i j ui uj ui + P.surf j i ui uj ui)
      - (1 / 4 : ℝ) * (P.surf i j ui ui ui + P.surf j i ui ui ui)
      + (1 / 2 : ℝ) * (P.surf i j ui uj uj + P.surf j i ui uj uj)
      - (1 / 4 : ℝ) * (P.surf i j uj uj uj + P.surf j i uj uj uj) := by
  intro uE ui uj
  rw [dodPairVolTerm_def]
  simp only [sum_stencilSlot, stencilWeight_center, stencilWeight_first, stencilWeight_second,
    unifiedExtOp_center]
  have hbal0 := P.balance i j hij ui uj uE
  have hbal1 := P.balance i j hij ui uj ui
  have hbal2 := P.balance i j hij ui uj uj
  have hfp0 := hEP.flux_potential i j hij uE
  have hfp1 := hEP.flux_potential i j hij ui
  have hfp2 := hEP.flux_potential i j hij uj
  change ((-1 : ℝ) * (P.vol ui uj uE -
        (2 / ((M.faceCount E : ℝ) * ((M.faceCount E : ℝ) - 1))) *
          ∫ x in M.cell E, fluxDotGrad c uE uE x) +
      (1 / 2 : ℝ) * (P.vol ui uj ui -
        (2 / ((M.faceCount E : ℝ) * ((M.faceCount E : ℝ) - 1))) *
          ∫ x in M.cell E, fluxDotGrad c ui ui x) +
      (1 / 2 : ℝ) * (P.vol ui uj uj -
        (2 / ((M.faceCount E : ℝ) * ((M.faceCount E : ℝ) - 1))) *
          ∫ x in M.cell E, fluxDotGrad c uj uj x)) +
      ((-1 : ℝ) * P.volAdj ui uj uE + (1 / 2 : ℝ) * P.volAdj ui uj ui +
        (1 / 2 : ℝ) * P.volAdj ui uj uj) = _
  rw [hfp0, hfp1, hfp2]
  linarith

private def dodSubFaceContrib (M : CutCellMesh Ω) {r : ℕ} {c : ℝ} {E : M.Cell}
    (P : PropagationForms M r c E) (u : DGFunction M r)
    (i j : Fin (M.faceCount E)) : ℝ := by
  classical
  exact if M.faceAt E j ∈ M.intFaces then
    (1 / 2 : ℝ) * P.surf i j (extOp M E u) (extOp M E u) (extOp M E u) -
      (1 / 2 : ℝ) *
        P.surf i j (extOp M (M.neighborCell E (M.faceAt E j)) u)
          (extOp M (M.neighborCell E (M.faceAt E j)) u)
          (extOp M (M.neighborCell E (M.faceAt E j)) u)
  else
    (1 / 2 : ℝ) * P.surf i j (extOp M E u) (extOp M E u) (extOp M E u)

private lemma dodSubFaceContrib_of_int (M : CutCellMesh Ω) {r : ℕ} {c : ℝ} {E : M.Cell}
    (P : PropagationForms M r c E) (u : DGFunction M r)
    (i : Fin (M.faceCount E)) {j : Fin (M.faceCount E)} (hj : M.faceAt E j ∈ M.intFaces) :
    dodSubFaceContrib M P u i j =
      (1 / 2 : ℝ) * P.surf i j (extOp M E u) (extOp M E u) (extOp M E u) -
        (1 / 2 : ℝ) *
          P.surf i j (extOp M (M.neighborCell E (M.faceAt E j)) u)
            (extOp M (M.neighborCell E (M.faceAt E j)) u)
            (extOp M (M.neighborCell E (M.faceAt E j)) u) := by
  classical
  rw [dodSubFaceContrib, ite_eq_left_iff.mpr fun h ↦ absurd hj h]

private lemma dodSubFaceContrib_of_ext (M : CutCellMesh Ω) {r : ℕ} {c : ℝ} {E : M.Cell}
    (P : PropagationForms M r c E) (u : DGFunction M r)
    (i : Fin (M.faceCount E)) {j : Fin (M.faceCount E)} (hj : M.faceAt E j ∈ M.extFaces) :
    dodSubFaceContrib M P u i j =
      (1 / 2 : ℝ) * P.surf i j (extOp M E u) (extOp M E u) (extOp M E u) := by
  classical
  have hnj := M.not_mem_intFaces_of_ext hj
  rw [dodSubFaceContrib, ite_eq_right_iff.mpr fun h ↦ absurd h hnj]

/-- Pairwise central stabilization identity when both `γ_i` and `γ_j` are internal faces. -/
private lemma dodPairCentralStab_self_of_int_int (M : CutCellMesh Ω) {r : ℕ} {c : ℝ} {E : M.Cell}
    (P : PropagationForms M r c E) (hEP : IsEnergyPreserving M P)
    {i j : Fin (M.faceCount E)} (hij : i ≠ j)
    (hi : M.faceAt E i ∈ M.intFaces) (hj : M.faceAt E j ∈ M.intFaces)
    (u : DGFunction M r) :
    dodPairSurfTerm M P i j u u + dodPairVolTerm M P i j u u =
      dodSubFaceContrib M P u i j + dodSubFaceContrib M P u j i := by
  let uE := extOp M E u
  let ui := extOp M (M.neighborCell E (M.faceAt E i)) u
  let uj := extOp M (M.neighborCell E (M.faceAt E j)) u
  rw [dodPairSurfTerm_of_int_int M P hi hj u u,
    dodPairVolTerm_self_eq_surf M P hEP hij u,
    dodSubFaceContrib_of_int M P u i hj,
    dodSubFaceContrib_of_int M P u j hi,
    unifiedExtOp_first_of_int M E i j hi u,
    unifiedExtOp_second_of_int M E i j hj u]
  have hs1 := P.surf_sub_right i j ui uj uE uj
  have hs2 := P.surf_sub_right j i ui uj uE ui
  have hjump1 :
      P.surf i j ui uj ui - P.surf i j ui uj uj =
        (1 / 2 : ℝ) * P.surf i j ui ui ui - (1 / 2 : ℝ) * P.surf i j uj uj uj := by
    rw [← P.surf_sub_right, hEP.energy_conservative_flux i j hij ui uj]
  have hjump2 :
      P.surf j i ui uj uj - P.surf j i ui uj ui =
        (1 / 2 : ℝ) * P.surf j i uj uj uj - (1 / 2 : ℝ) * P.surf j i ui ui ui := by
    rw [← P.surf_sub_right, P.surf_symm j i ui uj (uj - ui),
      hEP.energy_conservative_flux j i hij.symm uj ui]
  linarith

/-- Pairwise central stabilization identity when `γ_i` is a boundary face and `γ_j` is an
internal face. -/
private lemma dodPairCentralStab_self_of_ext_int (M : CutCellMesh Ω) {r : ℕ} {c : ℝ} {E : M.Cell}
    (P : PropagationForms M r c E) (hEP : IsEnergyPreserving M P) (hRefl : IsReflecting M P)
    {i j : Fin (M.faceCount E)} (hij : i ≠ j)
    (hi : M.faceAt E i ∈ M.extFaces) (hj : M.faceAt E j ∈ M.intFaces)
    (u : DGFunction M r) :
    dodPairSurfTerm M P i j u u + dodPairVolTerm M P i j u u =
      dodSubFaceContrib M P u i j + dodSubFaceContrib M P u j i := by
  let uE := extOp M E u
  let uj := extOp M (M.neighborCell E (M.faceAt E j)) u
  let ui := reflectedExtOp M (M.neighborCell E (M.faceAt E j)) (M.faceAt E i) u
  rw [dodPairSurfTerm_of_ext_int M P hi hj u u,
    dodPairVolTerm_self_eq_surf M P hEP hij u,
    dodSubFaceContrib_of_int M P u i hj,
    dodSubFaceContrib_of_ext M P u j hi,
    unifiedExtOp_first_of_ext M E i j hi u,
    unifiedExtOp_second_of_int M E i j hj u]
  have hs1 := P.surf_sub_right i j ui uj uE uj
  have hjump1 :
      P.surf i j ui uj ui - P.surf i j ui uj uj =
        (1 / 2 : ℝ) * P.surf i j ui ui ui - (1 / 2 : ℝ) * P.surf i j uj uj uj := by
    rw [← P.surf_sub_right, hEP.energy_conservative_flux i j hij ui uj]
  have hui : ui =
      mirrorPolyVec (M.faceNormal (M.faceAt E i)) (M.faceOffset (M.faceAt E i)) uj :=
    reflectedExtOp_def M (M.neighborCell E (M.faceAt E j)) (M.faceAt E i) u
  have hrefl_add : P.surf j i ui uj uj + P.surf j i ui uj ui = 0 := by
    rw [← P.surf_add_right, hui]
    exact hRefl.surf_mirror_add_eq_zero hi hij.symm uj
  have hrefl_diag : P.surf j i ui ui ui + P.surf j i uj uj uj = 0 := by
    rw [hui]
    exact hRefl.surf_mirror_self_add_eq_zero hi hij.symm uj
  linarith

/-- Pairwise central stabilization identity across any distinct face pair `i ≠ j` of a small cell
`E ∈ smallCells M α`. -/
private lemma dodPairCentralStab_self_eq (M : CutCellMesh Ω) {r : ℕ} {c α : ℝ}
    (hMesh : DoDMeshHypotheses M α) {E : M.Cell} (hE : E ∈ smallCells M α)
    (P : PropagationForms M r c E) (hEP : IsEnergyPreserving M P) (hRefl : IsReflecting M P)
    {i j : Fin (M.faceCount E)} (hij : i ≠ j) (u : DGFunction M r) :
    dodPairSurfTerm M P i j u u + dodPairVolTerm M P i j u u =
      dodSubFaceContrib M P u i j + dodSubFaceContrib M P u j i := by
  rcases hMesh.faceAt_pair_cases hE hij with ⟨hi, hj⟩ | ⟨hi, hj⟩ | ⟨hi, hj⟩
  · exact dodPairCentralStab_self_of_int_int M P hEP hij hi hj u
  · exact dodPairCentralStab_self_of_ext_int M P hEP hRefl hij hi hj u
  · rw [dodPairSurfTerm_symm M P i j u u, dodPairVolTerm_symm M P i j u u,
      add_comm (dodSubFaceContrib M P u i j)]
    exact dodPairCentralStab_self_of_ext_int M P hEP hRefl hij.symm hj hi u

private lemma sum_lt_pairs_add_swap {n : ℕ} (g : Fin n → Fin n → ℝ) :
    (∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2),
      (g p.1 p.2 + g p.2 p.1)) =
    ∑ j : Fin n, ∑ i ∈ Finset.univ.erase j, g i j := by
  let ltSet := (Finset.univ : Finset (Fin n × Fin n)).filter (fun p ↦ p.1 < p.2)
  let gtSet := (Finset.univ : Finset (Fin n × Fin n)).filter (fun p ↦ p.2 < p.1)
  let neSet := (Finset.univ : Finset (Fin n × Fin n)).filter (fun p ↦ p.1 ≠ p.2)
  have hswap : (∑ p ∈ ltSet, g p.2 p.1) = ∑ p ∈ gtSet, g p.1 p.2 := by
    refine Finset.sum_nbij Prod.swap (fun p hp ↦ ?_) Prod.swap_injective.injOn
      (fun q hq ↦ ⟨Prod.swap q, ?_, Prod.swap_swap q⟩) (fun _ _ ↦ rfl)
    · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hp).2⟩
    · rw [Finset.mem_coe, Finset.mem_filter] at hq ⊢
      exact ⟨Finset.mem_univ _, hq.2⟩
  have hdisj : Disjoint ltSet gtSet :=
    Finset.disjoint_left.2 fun p h1 h2 ↦
      lt_asymm (Finset.mem_filter.1 h1).2 (Finset.mem_filter.1 h2).2
  have hunion : ltSet ∪ gtSet = neSet := by
    ext p
    simp only [ltSet, gtSet, neSet, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and, ne_iff_lt_or_gt]
  change (∑ p ∈ ltSet, (g p.1 p.2 + g p.2 p.1)) = _
  rw [Finset.sum_add_distrib, hswap, ← Finset.sum_union hdisj, hunion, Finset.sum_filter,
    Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hsplit := Finset.add_sum_erase (Finset.univ : Finset (Fin n))
    (fun i ↦ if i ≠ j then g i j else 0) (Finset.mem_univ j)
  simp only [ne_eq, not_true_eq_false, ite_false, zero_add] at hsplit
  rw [← hsplit]
  exact Finset.sum_congr rfl fun i hi ↦
    ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_erase.1 hi).1 h

/-- Cellwise energy conservation for the central DoD stabilization terms: on any small cut cell
`E ∈ smallCells M α` with energy-preserving and reflecting propagation forms `P`,
`J_h^{0,E}(u_h, u_h) + J_h^{1,E}(u_h, u_h) = 0`. -/
theorem dodCellCentralStab_self_eq_zero (M : CutCellMesh Ω) {r : ℕ} {c : ℝ} (dt : ℝ)
    {α : ℝ} (hMesh : DoDMeshHypotheses M α) {E : M.Cell} (hE : E ∈ smallCells M α)
    (P : PropagationForms M r c E)
    (hEP : IsEnergyPreserving M P) (hRefl : IsReflecting M P)
    (u : DGFunction M r) :
    dodCellSurfTerm M dt P u u + dodCellVolTerm M dt P u u = 0 := by
  classical
  rw [dodCellSurfTerm_eq_cellSurfaceForm, dodCellVolTerm_def]
  let ltPairs :=
    (Finset.univ : Finset (Fin (M.faceCount E) × Fin (M.faceCount E))).filter
      (fun p ↦ p.1 < p.2)
  let intIdx :=
    (Finset.univ : Finset (Fin (M.faceCount E))).filter (fun j ↦ M.faceAt E j ∈ M.intFaces)
  let extIdx :=
    (Finset.univ : Finset (Fin (M.faceCount E))).filter (fun j ↦ M.faceAt E j ∈ M.extFaces)
  have hpair_sum :
      (∑ p ∈ ltPairs, dodPairSurfTerm M P p.1 p.2 u u) +
        (∑ p ∈ ltPairs, dodPairVolTerm M P p.1 p.2 u u) =
      ∑ j : Fin (M.faceCount E), ∑ i ∈ Finset.univ.erase j, dodSubFaceContrib M P u i j := by
    rw [← Finset.sum_add_distrib]
    have hcongr :
        (∑ p ∈ ltPairs, (dodPairSurfTerm M P p.1 p.2 u u + dodPairVolTerm M P p.1 p.2 u u)) =
        ∑ p ∈ ltPairs, (dodSubFaceContrib M P u p.1 p.2 + dodSubFaceContrib M P u p.2 p.1) :=
      Finset.sum_congr rfl fun p hp ↦
        dodPairCentralStab_self_eq M hMesh hE P hEP hRefl (Finset.mem_filter.1 hp).2.ne u
    rw [hcongr, sum_lt_pairs_add_swap]
  have hpart_disj : Disjoint intIdx extIdx :=
    Finset.disjoint_left.2 fun j h1 h2 ↦
      M.not_mem_intFaces_of_ext (Finset.mem_filter.1 h2).2 (Finset.mem_filter.1 h1).2
  have hpart_union : intIdx ∪ extIdx = Finset.univ := by
    ext j
    simp only [intIdx, extIdx, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    exact iff_true_intro (M.mem_intFaces_or_extFaces (M.faceAt E j))
  have hint_sum :
      ∀ j ∈ intIdx,
        (∑ i ∈ Finset.univ.erase j, dodSubFaceContrib M P u i j) =
          cellSurfaceForm M c E (M.faceAt E j) (extOp M E u)
            (extOp M (M.neighborCell E (M.faceAt E j)) u)
            (extOp M E u - extOp M (M.neighborCell E (M.faceAt E j)) u) := fun j hj ↦ by
    have hj_int : M.faceAt E j ∈ M.intFaces := (Finset.mem_filter.1 hj).2
    have hstep : ∀ i ∈ (Finset.univ : Finset (Fin (M.faceCount E))).erase j,
        dodSubFaceContrib M P u i j =
          P.surf i j (extOp M E u) (extOp M (M.neighborCell E (M.faceAt E j)) u)
            (extOp M E u - extOp M (M.neighborCell E (M.faceAt E j)) u) := fun i hi ↦ by
      rw [dodSubFaceContrib_of_int M P u i hj_int,
        ← hEP.energy_conservative_flux i j (Finset.mem_erase.1 hi).1 (extOp M E u)
          (extOp M (M.neighborCell E (M.faceAt E j)) u)]
    rw [Finset.sum_congr rfl hstep, P.consistency]
  have hext_sum :
      ∀ j ∈ extIdx,
        (∑ i ∈ Finset.univ.erase j, dodSubFaceContrib M P u i j) =
          cellSurfaceForm M c E (M.faceAt E j) (extOp M E u)
            (reflectedExtOp M E (M.faceAt E j) u) (extOp M E u) := fun j hj ↦ by
    have hj_ext : M.faceAt E j ∈ M.extFaces := (Finset.mem_filter.1 hj).2
    have hstep : ∀ i ∈ (Finset.univ : Finset (Fin (M.faceCount E))).erase j,
        dodSubFaceContrib M P u i j =
          (1 / 2 : ℝ) * P.surf i j (extOp M E u) (extOp M E u) (extOp M E u) :=
      fun i _ ↦ dodSubFaceContrib_of_ext M P u i hj_ext
    rw [Finset.sum_congr rfl hstep, ← Finset.mul_sum, P.consistency,
      ← cellSurfaceForm_reflectedExtOp_eq_half_self M c hj_ext (M.faceAt_mem E j) u]
  have hsplit_univ : ∀ f : Fin (M.faceCount E) → ℝ,
      (∑ j : Fin (M.faceCount E), f j) = (∑ j ∈ intIdx, f j) + (∑ j ∈ extIdx, f j) := fun f ↦ by
    rw [← hpart_union, Finset.sum_union hpart_disj]
  have htotal :
      (∑ j : Fin (M.faceCount E), ∑ i ∈ Finset.univ.erase j, dodSubFaceContrib M P u i j) =
        (∑ j ∈ intIdx,
          cellSurfaceForm M c E (M.faceAt E j) (extOp M E u)
            (extOp M (M.neighborCell E (M.faceAt E j)) u)
            (extOp M E u - extOp M (M.neighborCell E (M.faceAt E j)) u)) +
        (∑ j ∈ extIdx,
          cellSurfaceForm M c E (M.faceAt E j) (extOp M E u)
            (reflectedExtOp M E (M.faceAt E j) u) (extOp M E u)) := by
    rw [hsplit_univ, Finset.sum_congr rfl hint_sum, Finset.sum_congr rfl hext_sum]
  rw [htotal] at hpair_sum
  change stabParam M r c dt E * (∑ p ∈ ltPairs, dodPairSurfTerm M P p.1 p.2 u u) -
      stabParam M r c dt E * (∑ j ∈ intIdx,
        cellSurfaceForm M c E (M.faceAt E j) (extOp M E u)
          (extOp M (M.neighborCell E (M.faceAt E j)) u)
          (extOp M E u - extOp M (M.neighborCell E (M.faceAt E j)) u)) -
      stabParam M r c dt E * (∑ j ∈ extIdx,
        cellSurfaceForm M c E (M.faceAt E j) (extOp M E u)
          (reflectedExtOp M E (M.faceAt E j) u) (extOp M E u)) +
      stabParam M r c dt E * (∑ p ∈ ltPairs, dodPairVolTerm M P p.1 p.2 u u) = 0
  calc
    stabParam M r c dt E * (∑ p ∈ ltPairs, dodPairSurfTerm M P p.1 p.2 u u) -
        stabParam M r c dt E * (∑ j ∈ intIdx,
          cellSurfaceForm M c E (M.faceAt E j) (extOp M E u)
            (extOp M (M.neighborCell E (M.faceAt E j)) u)
            (extOp M E u - extOp M (M.neighborCell E (M.faceAt E j)) u)) -
        stabParam M r c dt E * (∑ j ∈ extIdx,
          cellSurfaceForm M c E (M.faceAt E j) (extOp M E u)
            (reflectedExtOp M E (M.faceAt E j) u) (extOp M E u)) +
        stabParam M r c dt E * (∑ p ∈ ltPairs, dodPairVolTerm M P p.1 p.2 u u)
      = stabParam M r c dt E *
          (((∑ p ∈ ltPairs, dodPairSurfTerm M P p.1 p.2 u u) +
              (∑ p ∈ ltPairs, dodPairVolTerm M P p.1 p.2 u u)) -
            ((∑ j ∈ intIdx,
                cellSurfaceForm M c E (M.faceAt E j) (extOp M E u)
                  (extOp M (M.neighborCell E (M.faceAt E j)) u)
                  (extOp M E u - extOp M (M.neighborCell E (M.faceAt E j)) u)) +
              (∑ j ∈ extIdx,
                cellSurfaceForm M c E (M.faceAt E j) (extOp M E u)
                  (reflectedExtOp M E (M.faceAt E j) u) (extOp M E u)))) := by ring
    _ = 0 := by rw [hpair_sum, sub_self, mul_zero]

/-- Global energy conservation `J_h^a(u_h, u_h) = 0` for the central DoD stabilization operator
whenever `P E` is energy preserving and reflecting on every small cut cell `E ∈ smallCells M α`. -/
theorem dodCentralStab_self_eq_zero (M : CutCellMesh Ω) {r : ℕ} {c : ℝ} (dt α : ℝ)
    (hMesh : DoDMeshHypotheses M α)
    (P : ∀ E : M.Cell, PropagationForms M r c E)
    (hEP : ∀ E ∈ smallCells M α, IsEnergyPreserving M (P E))
    (hRefl : ∀ E ∈ smallCells M α, IsReflecting M (P E))
    (u : DGFunction M r) :
    dodCentralStab M dt α P u u = 0 := by
  rw [dodCentralStab_eq_sum]
  exact Finset.sum_eq_zero fun E hE ↦
    dodCellCentralStab_self_eq_zero M dt hMesh hE (P E) (hEP E hE) (hRefl E hE) u

/-- Specialization of global central DoD energy conservation `J_h^a(u_h, u_h) = 0` to the
canonical cellwise choice `canonicalDoDPropForms M r c`. -/
theorem dodCentralStab_canonical_self_eq_zero (M : CutCellMesh Ω) {r : ℕ} {c : ℝ} (dt α : ℝ)
    (hMesh : DoDMeshHypotheses M α) (u : DGFunction M r) :
    dodCentralStab M dt α (canonicalDoDPropForms M r c) u u = 0 :=
  dodCentralStab_self_eq_zero M dt α hMesh (canonicalDoDPropForms M r c)
    (fun E _ ↦ isEnergyPreserving_canonicalDoDPropForms M r c E)
    (fun _ hE ↦ isReflecting_canonicalDoDPropForms hMesh r c hE) u

end EnergyConservation

end Papers.arxiv_2601_19877
