module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joscha Henheik, Marius Lemm, Tom Wessel,
   "Response theory at low temperature for weakly interacting quantum spin systems",
   arXiv:2610.25249 (v1), https://arxiv.org/abs/2610.25249. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_25249.WeaklyInteractingSpectral

import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Weakly Interacting On-Site Gapped Quantum Spin Systems

This module formalizes Section 1.1 (`\eqref{eq:H0def}`, `\eqref{eq:formbound}`) and Section 5.2
(`\eqref{eq:cledosest1}`) of Henheik–Lemm–Wessel (`arXiv:2610.25249v1`) on top of
`WeaklyInteractingSpectral` and `GibbsConvergence`:

- **`WeaklyInteractingSystem` (`\eqref{eq:H0def}`, `\eqref{eq:formbound}`)**:
  on-site positive-semidefinite Hamiltonians `h_x ≥ 0` with unique zero ground state and gap `≥ 1`,
  range-`R` Hermitian interactions `j_x` supported in `B_R(x) ⊆ Λ` satisfying the relative form
  bound `\eqref{eq:formbound}` with parameter `a ∈ (0, 1)`, associated spin interaction
  `WeaklyInteractingSystem.interaction`, and uniform SLT norm bound
  `weaklyInteracting_sltNorm_le`.
- **Subregion form comparison & `(CLEDOS)` / `(UGGS)` (`\eqref{eq:cledosest1}`)**:
  `weaklyInteracting_loewner_bounds`, `weaklyInteracting_hasCLEDOS` (with `δ = (1 - a) / 2` and
  `m = 3 ⌈(q - 1) / log 2⌉`), and `weaklyInteracting_hasUGGS` (with gap `1 - a`).
- **Non-vacuity witness**:
  `exists_weaklyInteractingSystem_witness` constructs a concrete `WeaklyInteractingSystem` on the
  two-site `1D` lattice `{0, 1}` with non-zero on-site `h` and non-zero interaction `j`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2610_25249

open Complex Finset Matrix NormedSpace SimpleGraph TauCeti.QuantumSpin
open scoped ComplexOrder Kronecker Matrix.Norms.L2Operator MatrixOrder

/-! ### 1. Bulk Sites, On-Site Operators, and `WeaklyInteractingSystem` -/

section WeaklyInteractingSetup

/-- A site `x ∈ Λ` is a bulk site at range `R` if the closed `ℓ¹`-ball of radius `R` around `x`
in `ℤ^D` is contained in `Λ`. -/
def IsLatticeBulkSite {D : ℕ} (Λ : Finset (Fin D → ℤ)) (R : ℕ) (x : Λ) : Prop :=
  ∀ y : Fin D → ℤ, graphDist (SimpleGraph.intLatticeGraph D) x.1 y ≤ (R : ℝ) → y ∈ Λ

/-- Decidability of the bulk-site ball containment predicate `IsLatticeBulkSite`. -/
local instance instDecidableIsLatticeBulkSite {D : ℕ} (Λ : Finset (Fin D → ℤ)) (R : ℕ) :
    DecidablePred (IsLatticeBulkSite Λ R) := fun x =>
  decidable_of_iff
    (∀ y ∈ Fintype.piFinset fun i : Fin D => Finset.Icc (x.1 i - (R : ℤ)) (x.1 i + (R : ℤ)),
      graphDist (SimpleGraph.intLatticeGraph D) x.1 y ≤ (R : ℝ) → y ∈ Λ)
    ⟨fun h y hd =>
      have hcoord : ∀ i : Fin D, Int.natAbs (x.1 i - y i) ≤ R :=
        Combinatorics.Grid.intLInfDist_le_iff.mp
          ((Combinatorics.Grid.intLInfDist_le_intL1Dist x.1 y).trans
            ((SimpleGraph.intLatticeGraph_dist_eq_intL1Dist x.1 y) ▸ Nat.cast_le.mp hd))
      h y (Fintype.mem_piFinset.mpr fun i => Finset.mem_Icc.mpr
        ⟨by have := hcoord i; omega, by have := hcoord i; omega⟩) hd,
     fun h y _ hd => h y hd⟩

/-- Maximum ball volume `κ_R = \sup_{y ∈ Λ} |B_R(y)|` (`\eqref{eq:formbound}`). -/
def kappaR {D : ℕ} (Λ : Finset (Fin D → ℤ)) (R : ℕ) : ℕ :=
  Finset.univ.sup fun y : Λ => (graphBall (latticeInducedGraph Λ) (R : ℝ) y).card

theorem one_le_kappaR {D : ℕ} {Λ : Finset (Fin D → ℤ)} [Nonempty Λ] (R : ℕ) :
    1 ≤ kappaR Λ R := by
  obtain ⟨y₀⟩ := ‹Nonempty Λ›
  have hmem : y₀ ∈ graphBall (latticeInducedGraph Λ) (R : ℝ) y₀ :=
    self_mem_graphBall (latticeInducedGraph Λ) (Nat.cast_nonneg R) y₀
  have h1 : 1 ≤ (graphBall (latticeInducedGraph Λ) (R : ℝ) y₀).card :=
    Finset.card_pos.mpr ⟨y₀, hmem⟩
  exact h1.trans (Finset.le_sup (f := fun y : Λ =>
    (graphBall (latticeInducedGraph Λ) (R : ℝ) y).card) (Finset.mem_univ y₀))

/-- Reindex a single-site `q × q` matrix onto a singleton region `Z : Finset Λ`. -/
def onSiteSingletonOp {D q : ℕ} {Λ : Finset (Fin D → ℤ)}
    (h : (Fin D → ℤ) → Matrix (Fin q) (Fin q) ℂ) (Z : Finset Λ) (hZ : Z.card = 1) :
    LocalAlg (Fin q) Z :=
  let eZ : Z ≃ Fin 1 := Fintype.equivFinOfCardEq (by simpa using hZ)
  let x : Λ := (eZ.symm 0).1
  (h x.1).submatrix (fun σ : Z → Fin q => σ (eZ.symm 0)) (fun τ : Z → Fin q => τ (eZ.symm 0))

theorem onSiteSingletonOp_def {D q : ℕ} {Λ : Finset (Fin D → ℤ)}
    (h : (Fin D → ℤ) → Matrix (Fin q) (Fin q) ℂ) (Z : Finset Λ) (hZ : Z.card = 1) :
    onSiteSingletonOp h Z hZ =
      let eZ : Z ≃ Fin 1 := Fintype.equivFinOfCardEq (by simpa using hZ)
      let x : Λ := (eZ.symm 0).1
      (h x.1).submatrix (fun σ : Z → Fin q => σ (eZ.symm 0))
        (fun τ : Z → Fin q => τ (eZ.symm 0)) :=
  rfl

private lemma onSiteSingletonOp_singleton_apply {D q : ℕ} {Λ : Finset (Fin D → ℤ)}
    (h : (Fin D → ℤ) → Matrix (Fin q) (Fin q) ℂ) (x : Λ)
    (σ τ : ({x} : Finset Λ) → Fin q) :
    onSiteSingletonOp h {x} (Finset.card_singleton x) σ τ =
      h x.1 (σ ⟨x, Finset.mem_singleton_self x⟩) (τ ⟨x, Finset.mem_singleton_self x⟩) := by
  dsimp only [onSiteSingletonOp, Matrix.submatrix_apply]
  have h0 : ((Fintype.equivFinOfCardEq (by simp : Fintype.card ({x} : Finset Λ) = 1)).symm 0) =
      ⟨x, Finset.mem_singleton_self x⟩ := by
    apply Subtype.ext
    exact Finset.mem_singleton.mp
      ((Fintype.equivFinOfCardEq (by simp : Fintype.card ({x} : Finset Λ) = 1)).symm 0).2
  rw [h0]

private lemma isHermitian_onSiteSingletonOp {D q : ℕ} {Λ : Finset (Fin D → ℤ)}
    {h : (Fin D → ℤ) → Matrix (Fin q) (Fin q) ℂ} (hh : ∀ x, (h x).IsHermitian)
    (Z : Finset Λ) (hZ : Z.card = 1) :
    (onSiteSingletonOp h Z hZ).IsHermitian :=
  (hh _).submatrix _

private lemma norm_onSiteSingletonOp_le {D q : ℕ} {Λ : Finset (Fin D → ℤ)}
    (h : (Fin D → ℤ) → Matrix (Fin q) (Fin q) ℂ) (x : Λ) :
    ‖onSiteSingletonOp h {x} (Finset.card_singleton x)‖ ≤ ‖h x.1‖ := by
  let e : (({x} : Finset Λ) → Fin q) ≃ Fin q :=
    { toFun := fun σ => σ ⟨x, Finset.mem_singleton_self x⟩
      invFun := fun c _ => c
      left_inv := fun σ => by
        ext ⟨y, hy⟩
        rw [Finset.mem_singleton] at hy
        subst hy
        rfl
      right_inv := fun _ => rfl }
  have hsub : onSiteSingletonOp h {x} (Finset.card_singleton x) = (h x.1).submatrix e e := by
    ext σ τ
    exact onSiteSingletonOp_singleton_apply h x σ τ
  rw [hsub, ← Matrix.l2_opNorm_toEuclideanCLM, ← Matrix.l2_opNorm_toEuclideanCLM,
    ContinuousLinearMap.opNorm_le_iff (norm_nonneg _)]
  intro v
  let w : EuclideanSpace ℂ (Fin q) := WithLp.toLp 2 fun c => v.ofLp (e.symm c)
  have hw_norm : ‖w‖ = ‖v‖ := by
    have hsq : ‖w‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      exact Equiv.sum_comp e.symm fun σ => ‖v.ofLp σ‖ ^ 2
    exact (sq_eq_sq₀ (norm_nonneg w) (norm_nonneg v)).mp hsq
  have hmul : ∀ σ : ({x} : Finset Λ) → Fin q,
      (((h x.1).submatrix e e) *ᵥ v.ofLp) σ = (h x.1 *ᵥ w.ofLp) (e σ) := by
    intro σ
    simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, w]
    have hcomp := Equiv.sum_comp e fun c => h x.1 (e σ) c * v.ofLp (e.symm c)
    simpa only [Equiv.symm_apply_apply] using hcomp
  have hlhs_sq : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) ((h x.1).submatrix e e) v‖ ^ 2 ≤
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (h x.1) w‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    have hre : (∑ σ : ({x} : Finset Λ) → Fin q,
          ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) ((h x.1).submatrix e e) v).ofLp σ‖ ^ 2) =
        ∑ σ : ({x} : Finset Λ) → Fin q,
          ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) (h x.1) w).ofLp (e σ)‖ ^ 2 := by
      refine Finset.sum_congr rfl fun σ _ => ?_
      change ‖(((h x.1).submatrix e e) *ᵥ v.ofLp) σ‖ ^ 2 = ‖(h x.1 *ᵥ w.ofLp) (e σ)‖ ^ 2
      rw [hmul]
    rw [hre]
    exact (Equiv.sum_comp e fun c =>
      ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) (h x.1) w).ofLp c‖ ^ 2).le
  have hhw : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (h x.1) w‖ ≤
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (h x.1)‖ * ‖w‖ :=
    ContinuousLinearMap.le_opNorm _ w
  have hlhs_le : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) ((h x.1).submatrix e e) v‖ ≤
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (h x.1) w‖ :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hlhs_sq
  exact hlhs_le.trans (hhw.trans_eq (by rw [hw_norm]))

/-- Non-interacting local Hamiltonian `H_{\mathrm{non}}^{\Lambda'} = \sum_{x \in \Lambda'} h_x` on
a subregion `Λ' : Finset Λ` (Section 5.2, line 1153). -/
def noninteractingLocalHam {D q : ℕ} {Λ : Finset (Fin D → ℤ)}
    (h : (Fin D → ℤ) → Matrix (Fin q) (Fin q) ℂ) (Λ' : Finset Λ) :
    LocalAlg (Fin q) Λ' :=
  ∑ x ∈ Λ'.attach,
    localEmbed (Finset.singleton_subset_iff.mpr x.2)
      (onSiteSingletonOp h {x.1} (Finset.card_singleton x.1))

theorem noninteractingLocalHam_def {D q : ℕ} {Λ : Finset (Fin D → ℤ)}
    (h : (Fin D → ℤ) → Matrix (Fin q) (Fin q) ℂ) (Λ' : Finset Λ) :
    noninteractingLocalHam h Λ' =
      ∑ x ∈ Λ'.attach,
        localEmbed (Finset.singleton_subset_iff.mpr x.2)
          (onSiteSingletonOp h {x.1} (Finset.card_singleton x.1)) :=
  rfl

private lemma isHermitian_noninteractingLocalHam {D q : ℕ} {Λ : Finset (Fin D → ℤ)}
    {h : (Fin D → ℤ) → Matrix (Fin q) (Fin q) ℂ} (hh : ∀ x, (h x).IsHermitian)
    (Λ' : Finset Λ) :
    (noninteractingLocalHam h Λ').IsHermitian := by
  rw [noninteractingLocalHam, isHermitian_iff_isSelfAdjoint]
  refine isSelfAdjoint_sum _ fun x _ => ?_
  exact ((isHermitian_onSiteSingletonOp hh {x.1} (Finset.card_singleton x.1)).isSelfAdjoint).map _

private lemma noninteractingLocalHam_apply {D q : ℕ} {Λ : Finset (Fin D → ℤ)}
    (h : (Fin D → ℤ) → Matrix (Fin q) (Fin q) ℂ) (Λ' : Finset Λ) (σ τ : Λ' → Fin q) :
    noninteractingLocalHam h Λ' σ τ =
      ∑ x : Λ', if ∀ y : Λ', y ≠ x → σ y = τ y then h x.1.1 (σ x) (τ x) else 0 := by
  rw [noninteractingLocalHam, Matrix.sum_apply, ← Finset.univ_eq_attach]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [localEmbed_apply]
  have hcond : (∀ y : Λ', (y : Λ) ∉ ({x.1} : Finset Λ) → σ y = τ y) ↔
      ∀ y : Λ', y ≠ x → σ y = τ y := by
    refine ⟨fun H y hy => H y (fun hmem => hy (Subtype.ext (Finset.mem_singleton.mp hmem))),
      fun H y hy => H y (fun hxy => hy (Finset.mem_singleton.mpr (congrArg Subtype.val hxy)))⟩
  by_cases hc : ∀ y : Λ', y ≠ x → σ y = τ y
  · rw [ite_eq_left_iff.mpr (fun hnot => absurd (hcond.mpr hc) hnot),
      ite_eq_left_iff.mpr (fun hnot => absurd hc hnot), onSiteSingletonOp_singleton_apply]
    rfl
  · rw [ite_eq_right_iff.mpr (fun hyes => absurd (hcond.mp hyes) hc),
      ite_eq_right_iff.mpr (fun hyes => absurd hyes hc)]

/-- Weakly interacting on-site gapped quantum spin system (`\eqref{eq:H0def}`,
`\eqref{eq:formbound}`) on a finite connected induced lattice subgraph `Λ ⋐ ℤ^D` (`1 ≤ D`, `2 ≤ q`,
`1 ≤ R`, `0 < Cint`, `a ∈ (0, 1)`). -/
@[ext]
structure WeaklyInteractingSystem (D q R : ℕ) (Cint a : ℝ) (Λ : Finset (Fin D → ℤ)) where
  /-- Single-site on-site Hamiltonians `h_x ∈ \mathcal{L}(\mathbb{C}^q)`. -/
  h : (Fin D → ℤ) → Matrix (Fin q) (Fin q) ℂ
  /-- Each on-site operator `h_x` is positive semidefinite (`h_x ≥ 0`). -/
  h_posSemidef : ∀ x : Fin D → ℤ, (h x).PosSemidef
  /-- Each on-site operator `h_x` has ground-state energy `0` (`2 ≤ q`). -/
  h_ground_zero : ∀ (x : Fin D → ℤ) (hq : 2 ≤ q),
    (h_posSemidef x).isHermitian.eigenvalues₀ ⟨q - 1, by simp; omega⟩ = 0
  /-- Each on-site operator `h_x` has on-site spectral gap at least `1` (`2 ≤ q`). -/
  h_gap_one : ∀ (x : Fin D → ℤ) (hq : 2 ≤ q),
    1 ≤ (h_posSemidef x).isHermitian.eigenvalues₀ ⟨q - 2, by simp; omega⟩
  /-- Uniform operator-norm bound `‖h_x‖ ≤ Cint`. -/
  h_norm_le : ∀ x : Fin D → ℤ, ‖h x‖ ≤ Cint
  /-- Range-`R` interaction terms `j_x` supported on `B_R(x) ⊆ Λ`. -/
  j : ∀ x : Λ, LocalAlg (Fin q) (graphBall (latticeInducedGraph Λ) (R : ℝ) x)
  /-- Each interaction term `j_x` is Hermitian. -/
  j_herm : ∀ x : Λ, (j x).IsHermitian
  /-- Uniform operator-norm bound `‖j_x‖ ≤ Cint`. -/
  j_norm_le : ∀ x : Λ, ‖j x‖ ≤ Cint
  /-- Relative form bound (`\eqref{eq:formbound}`): for every bulk site `x ∈ Λ` (`B_R(x) ⊆ Λ`)
  and every state vector `ψ`,
  `‖⟨ψ, J_x ψ⟩‖ ≤ (a / κ_R) ‖⟨ψ, (∑_{z ∈ B_R(x)} h_z) ψ⟩‖`. -/
  form_bound : ∀ (x : Λ), IsLatticeBulkSite Λ R x →
    ∀ ψ : (↥(Finset.univ : Finset Λ) → Fin q) → ℂ,
      ‖star ψ ⬝ᵥ
          ((localEmbed (Finset.subset_univ (graphBall (latticeInducedGraph Λ) (R : ℝ) x))
            (j x)) *ᵥ ψ)‖ ≤
        (a / (kappaR Λ R : ℝ)) *
          ‖star ψ ⬝ᵥ
            ((∑ z ∈ (graphBall (latticeInducedGraph Λ) (R : ℝ) x).attach,
              localEmbed (Finset.singleton_subset_iff.mpr (Finset.mem_univ z.1))
                (onSiteSingletonOp h {z.1} (Finset.card_singleton z.1))) *ᵥ ψ)‖

private lemma localEmbed_submatrix_eq {Λ S : Type*} [DecidableEq Λ] [Fintype S] [DecidableEq S]
    {B Z Λ' : Finset Λ} (hBZ : B = Z) (hZΛ' : Z ⊆ Λ') (hBΛ' : B ⊆ Λ') (M : LocalAlg S B) :
    localEmbed hZΛ' (M.submatrix (fun σ : Z → S => fun y : B => σ ⟨y.1, hBZ ▸ y.2⟩)
      (fun τ : Z → S => fun y : B => τ ⟨y.1, hBZ ▸ y.2⟩)) =
    localEmbed hBΛ' M := by
  subst hBZ
  rfl

private lemma localEmbed_onSiteSingletonOp_eq {D q : ℕ} {Λ : Finset (Fin D → ℤ)}
    {h : (Fin D → ℤ) → Matrix (Fin q) (Fin q) ℂ} {Z : Finset Λ} {Λ' : Finset Λ}
    {x : Λ} (hZ : Z = {x}) (hZcard : Z.card = 1) (hZΛ' : Z ⊆ Λ') (hxΛ' : x ∈ Λ') :
    localEmbed hZΛ' (onSiteSingletonOp h Z hZcard) =
      localEmbed (Finset.singleton_subset_iff.mpr hxΛ')
        (onSiteSingletonOp h {x} (Finset.card_singleton x)) := by
  subst hZ
  rfl

/-- Associated quantum spin interaction `Φ ∈ Interaction ℂ Λ (Fin q)`
realizing `\eqref{eq:H0def}`. -/
def WeaklyInteractingSystem.interaction {D q R : ℕ} {Cint a : ℝ}
    {Λ : Finset (Fin D → ℤ)} (sys : WeaklyInteractingSystem D q R Cint a Λ) :
    TauCeti.QuantumSpin.Interaction ℂ Λ (Fin q) where
  toFun Z :=
    (if hZ : Z.card = 1 then onSiteSingletonOp sys.h Z hZ else 0) +
    ∑ x ∈ Finset.univ.filter (fun x : Λ => IsLatticeBulkSite Λ R x),
      if hBx : graphBall (latticeInducedGraph Λ) (R : ℝ) x = Z then
        (sys.j x).submatrix (fun σ : Z → Fin q => fun y => σ ⟨y.1, hBx ▸ y.2⟩)
          (fun τ : Z → Fin q => fun y => τ ⟨y.1, hBx ▸ y.2⟩)
      else 0
  isHermitian' Z := by
    refine Matrix.IsHermitian.add ?_ ?_
    · by_cases hZ : Z.card = 1
      · simp only [hZ, ↓reduceDIte]
        exact isHermitian_onSiteSingletonOp (fun x => (sys.h_posSemidef x).isHermitian) Z hZ
      · rw [dite_eq_right_iff.mpr (fun h' => absurd h' hZ)]
        exact Matrix.isHermitian_zero
    · rw [isHermitian_iff_isSelfAdjoint]
      refine isSelfAdjoint_sum _ fun x _ => ?_
      by_cases hBx : graphBall (latticeInducedGraph Λ) (R : ℝ) x = Z
      · simp only [hBx, ↓reduceDIte]
        exact ((sys.j_herm x).submatrix _).isSelfAdjoint
      · rw [dite_eq_right_iff.mpr (fun h' => absurd h' hBx)]
        exact Matrix.isHermitian_zero.isSelfAdjoint
  apply_empty' := by
    simp only [Finset.card_empty, Nat.zero_ne_one, ↓reduceDIte, zero_add]
    refine Finset.sum_eq_zero fun x _ => ?_
    have hne : graphBall (latticeInducedGraph Λ) (R : ℝ) x ≠ ∅ :=
      Finset.nonempty_iff_ne_empty.mp
        ⟨x, self_mem_graphBall (latticeInducedGraph Λ) (Nat.cast_nonneg R) x⟩
    rw [dite_eq_right_iff.mpr (fun h' => absurd h' hne)]

/-- Exact formula `\eqref{eq:H0def}` for the local Hamiltonian `H_0^{\Lambda'}` of a
`WeaklyInteractingSystem` on any subregion `Λ' : Finset Λ`. -/
theorem WeaklyInteractingSystem.localHamiltonian_eq {D q R : ℕ} {Cint a : ℝ}
    {Λ : Finset (Fin D → ℤ)} (sys : WeaklyInteractingSystem D q R Cint a Λ)
    (Λ' : Finset Λ) :
    sys.interaction.localHamiltonian Λ' =
      noninteractingLocalHam sys.h Λ' +
      ∑ x ∈ (Λ'.filter fun x : Λ =>
          IsLatticeBulkSite Λ R x ∧ graphBall (latticeInducedGraph Λ) (R : ℝ) x ⊆ Λ').attach,
        localEmbed (Finset.mem_filter.mp x.2).2.2 (sys.j x.1) := by
  rw [TauCeti.QuantumSpin.Interaction.localHamiltonian_def]
  change ∑ X ∈ Λ'.powerset.attach,
      localEmbed (Finset.mem_powerset.mp X.2)
        ((if hZ : X.1.card = 1 then onSiteSingletonOp sys.h X.1 hZ else 0) +
        ∑ x ∈ Finset.univ.filter (fun x : Λ => IsLatticeBulkSite Λ R x),
          if hBx : graphBall (latticeInducedGraph Λ) (R : ℝ) x = X.1 then
            (sys.j x).submatrix (fun σ : X.1 → Fin q => fun y => σ ⟨y.1, hBx ▸ y.2⟩)
              (fun τ : X.1 → Fin q => fun y => τ ⟨y.1, hBx ▸ y.2⟩)
          else 0) = _
  simp only [map_add, Finset.sum_add_distrib]
  congr 1
  · rw [noninteractingLocalHam]
    have hsub_sum : ∑ Z ∈ Λ'.powerset.attach,
        localEmbed (Finset.mem_powerset.mp Z.2)
          (if hZ : Z.1.card = 1 then onSiteSingletonOp sys.h Z.1 hZ else 0) =
      ∑ Z ∈ Λ'.powerset.attach.filter (fun Z => Z.1.card = 1),
        localEmbed (Finset.mem_powerset.mp Z.2)
          (if hZ : Z.1.card = 1 then onSiteSingletonOp sys.h Z.1 hZ else 0) := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun Z _ hZnot => ?_
      have hne : Z.1.card ≠ 1 := fun h => hZnot (Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, h⟩)
      rw [dite_eq_right_iff.mpr (fun h => absurd h hne), map_zero]
    rw [hsub_sum]
    refine Finset.sum_bij (fun Z hZ =>
      ⟨(Finset.card_eq_one.mp (Finset.mem_filter.mp hZ).2).choose,
        Finset.mem_powerset.mp Z.2 (by
          have hspec := (Finset.card_eq_one.mp (Finset.mem_filter.mp hZ).2).choose_spec
          have hmem : (Finset.card_eq_one.mp (Finset.mem_filter.mp hZ).2).choose ∈
              ({(Finset.card_eq_one.mp (Finset.mem_filter.mp hZ).2).choose} : Finset Λ) :=
            Finset.mem_singleton_self _
          rw [← hspec] at hmem
          exact hmem)⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_attach _ _
    · intro Z₁ hZ₁ Z₂ hZ₂ h_eq
      have h1 := (Finset.card_eq_one.mp (Finset.mem_filter.mp hZ₁).2).choose_spec
      have h2 := (Finset.card_eq_one.mp (Finset.mem_filter.mp hZ₂).2).choose_spec
      have hval : (Finset.card_eq_one.mp (Finset.mem_filter.mp hZ₁).2).choose =
          (Finset.card_eq_one.mp (Finset.mem_filter.mp hZ₂).2).choose :=
        congrArg Subtype.val h_eq
      exact Subtype.ext (by rw [h1, h2, hval])
    · intro x _
      have hmem : ({x.1} : Finset Λ) ∈ Λ'.powerset :=
        Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr x.2)
      refine ⟨⟨{x.1}, hmem⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, Finset.card_singleton _⟩, ?_⟩
      apply Subtype.ext
      have hspec := (Finset.card_eq_one.mp (Finset.card_singleton x.1)).choose_spec
      exact Finset.singleton_injective hspec.symm
    · intro Z hZ
      have hZcard : Z.1.card = 1 := (Finset.mem_filter.mp hZ).2
      split_ifs
      have hspec := (Finset.card_eq_one.mp hZcard).choose_spec
      set x := (Finset.card_eq_one.mp hZcard).choose
      have hxΛ' : x ∈ Λ' :=
        Finset.mem_powerset.mp Z.2 (by rw [hspec]; exact Finset.mem_singleton_self _)
      exact localEmbed_onSiteSingletonOp_eq hspec hZcard (Finset.mem_powerset.mp Z.2) hxΛ'
  · simp_rw [map_sum]
    rw [Finset.sum_comm]
    let S_bulk := Finset.univ.filter fun x : Λ => IsLatticeBulkSite Λ R x
    let S_act := Λ'.filter fun x : Λ =>
      IsLatticeBulkSite Λ R x ∧ graphBall (latticeInducedGraph Λ) (R : ℝ) x ⊆ Λ'
    have hsum_att : (∑ x ∈ S_bulk, ∑ Z ∈ Λ'.powerset.attach,
          localEmbed (Finset.mem_powerset.mp Z.2)
            (if hBx : graphBall (latticeInducedGraph Λ) (R : ℝ) x = Z.1 then
              (sys.j x).submatrix (fun σ : Z.1 → Fin q => fun y => σ ⟨y.1, hBx ▸ y.2⟩)
                (fun τ : Z.1 → Fin q => fun y => τ ⟨y.1, hBx ▸ y.2⟩)
            else 0)) =
        ∑ x ∈ S_bulk.attach,
          if hBxΛ' : graphBall (latticeInducedGraph Λ) (R : ℝ) x.1 ⊆ Λ' then
            localEmbed hBxΛ' (sys.j x.1)
          else 0 := by
      rw [Finset.sum_attach S_bulk (fun x =>
        if hBxΛ' : graphBall (latticeInducedGraph Λ) (R : ℝ) x ⊆ Λ' then
          localEmbed hBxΛ' (sys.j x)
        else 0)]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hBxΛ' : graphBall (latticeInducedGraph Λ) (R : ℝ) x ⊆ Λ'
      · split_ifs
        let Z₀ : Λ'.powerset := ⟨graphBall (latticeInducedGraph Λ) (R : ℝ) x,
          Finset.mem_powerset.mpr hBxΛ'⟩
        rw [Finset.sum_eq_single Z₀]
        · dsimp only [Z₀]
          split_ifs with h'
          · exact localEmbed_submatrix_eq rfl (Finset.mem_powerset.mp Z₀.2) hBxΛ' (sys.j x)
          · exact False.elim (h' rfl)
        · intro Z _ hZne
          have hne : graphBall (latticeInducedGraph Λ) (R : ℝ) x ≠ Z.1 :=
            fun h => hZne (Subtype.ext h.symm)
          rw [dite_eq_right_iff.mpr (fun h' => absurd h' hne), map_zero]
        · intro hmem
          exact False.elim (hmem (Finset.mem_attach _ _))
      · split_ifs
        refine Finset.sum_eq_zero fun Z _ => ?_
        have hne : graphBall (latticeInducedGraph Λ) (R : ℝ) x ≠ Z.1 :=
          fun h => hBxΛ' (h ▸ Finset.mem_powerset.mp Z.2)
        rw [dite_eq_right_iff.mpr (fun h' => absurd h' hne), map_zero]
    have hsub_bulk : ∑ x ∈ S_bulk.attach,
        (if hBxΛ' : graphBall (latticeInducedGraph Λ) (R : ℝ) x.1 ⊆ Λ' then
          localEmbed hBxΛ' (sys.j x.1)
        else 0) =
      ∑ x ∈ S_bulk.attach.filter (fun x =>
          graphBall (latticeInducedGraph Λ) (R : ℝ) x.1 ⊆ Λ'),
        (if hBxΛ' : graphBall (latticeInducedGraph Λ) (R : ℝ) x.1 ⊆ Λ' then
          localEmbed hBxΛ' (sys.j x.1)
        else 0) := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun x _ hxnot => ?_
      have hne : ¬ graphBall (latticeInducedGraph Λ) (R : ℝ) x.1 ⊆ Λ' :=
        fun h => hxnot (Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, h⟩)
      rw [dite_eq_right_iff.mpr (fun h => absurd h hne)]
    rw [hsum_att, hsub_bulk]
    refine Finset.sum_bij (fun x hx =>
      ⟨x.1, Finset.mem_filter.mpr
        ⟨(Finset.mem_filter.mp hx).2
          (self_mem_graphBall (latticeInducedGraph Λ) (Nat.cast_nonneg R) x.1),
          (Finset.mem_filter.mp x.2).2, (Finset.mem_filter.mp hx).2⟩⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_attach _ _
    · intro a _ b _ h; exact Subtype.ext (Subtype.mk.inj h)
    · intro y _
      have hy_filt := Finset.mem_filter.mp y.2
      refine ⟨⟨y.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy_filt.2.1⟩⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hy_filt.2.2⟩, Subtype.ext rfl⟩
    · intro x hx
      have hBxΛ' : graphBall (latticeInducedGraph Λ) (R : ℝ) x.1 ⊆ Λ' :=
        (Finset.mem_filter.mp hx).2
      split_ifs
      rfl

private theorem localHamiltonian_bulk_filter_mem {D R : ℕ}
    {Λ : Finset (Fin D → ℤ)} (Λ' : Finset Λ) (x : Λ) :
    x ∈ (Λ'.filter fun x : Λ =>
      IsLatticeBulkSite Λ R x ∧ graphBall (latticeInducedGraph Λ) (R : ℝ) x ⊆ Λ') ↔
      x ∈ Λ' ∧ IsLatticeBulkSite Λ R x ∧ graphBall (latticeInducedGraph Λ) (R : ℝ) x ⊆ Λ' :=
  Finset.mem_filter

private lemma finsetDiam_eq_sup {Λ : Type*} (G : SimpleGraph Λ) (Z : Finset Λ) :
    finsetDiam G Z = (((Z ×ˢ Z).sup fun p : Λ × Λ => G.dist p.1 p.2 : ℕ) : ℝ) :=
  QuantumSpin.subsetDiam_def G Z

private lemma sltNorm_eq_sup' {Λ S : Type*} [Fintype Λ] [DecidableEq Λ] [Nonempty Λ]
    [Fintype S] [DecidableEq S] (G : SimpleGraph Λ) (b p : ℝ)
    (Φ : TauCeti.QuantumSpin.Interaction ℂ Λ S) :
    sltNorm G b p Φ =
      Finset.univ.sup' Finset.univ_nonempty fun x : Λ =>
        ∑ Z ∈ Finset.univ.filter fun Z : Finset Λ => x ∈ Z,
          ‖Φ Z‖ / stretchedExp b p (finsetDiam G Z) := by
  have h := QuantumSpin.sltInteractionNorm_def G b p Φ
  simp only [Finset.univ_nonempty, ↓reduceDIte, QuantumSpin.siteSltNorm_def] at h
  exact h

/-- Uniform `(b, p)`-SLT interaction norm bound for `WeaklyInteractingSystem`, independent of the
system size `Λ` (`\eqref{eq:interaction-norm}`). -/
theorem weaklyInteracting_sltNorm_le {D q R : ℕ} {Cint a b p : ℝ}
    (hD : 1 ≤ D) (hCint : 0 < Cint) (hb : 0 < b) (hp : 0 < p) :
    ∃ C_slt > 0, ∀ (Λ : Finset (Fin D → ℤ)) [Nonempty Λ],
      IsConnectedSubgraph (SimpleGraph.intLatticeGraph D) Λ →
      ∀ (sys : WeaklyInteractingSystem D q R Cint a Λ),
      sltNorm (latticeInducedGraph Λ) b p sys.interaction ≤ C_slt := by
  classical
  obtain ⟨Cvol, hCvol_pos, hvol⟩ := latticeInducedGraph_isVolumeGrowthGraph hD
  let χ2R : ℝ := stretchedExp b p (2 * (R : ℝ))
  have hχ2R_pos : 0 < χ2R := QuantumSpin.stretchedExp_pos b p _
  let C_slt : ℝ := Cint + (1 + Cvol * (R : ℝ) ^ D) * (Cint / χ2R)
  have hC_slt_pos : 0 < C_slt := by
    have hnonneg : 0 ≤ (1 + Cvol * (R : ℝ) ^ D) * (Cint / χ2R) := by positivity
    linarith
  refine ⟨C_slt, hC_slt_pos, ?_⟩
  intro Λ _ hΛ sys
  rw [sltNorm_eq_sup', Finset.sup'_le_iff]
  intro z _
  have hterm_le : ∀ Z ∈ Finset.univ.filter (fun Z : Finset Λ => z ∈ Z),
      ‖sys.interaction Z‖ / stretchedExp b p (finsetDiam (latticeInducedGraph Λ) Z) ≤
        (if Z = {z} then Cint else 0) +
        ∑ x ∈ Finset.univ.filter (fun x : Λ =>
          IsLatticeBulkSite Λ R x ∧ z ∈ graphBall (latticeInducedGraph Λ) (R : ℝ) x),
          if graphBall (latticeInducedGraph Λ) (R : ℝ) x = Z then Cint / χ2R else (0 : ℝ) := by
    intro Z hZ
    have hzZ : z ∈ Z := (Finset.mem_filter.mp hZ).2
    have hnorm_split : ‖sys.interaction Z‖ ≤
        (if hZc : Z.card = 1 then ‖onSiteSingletonOp sys.h Z hZc‖ else 0) +
        ∑ x ∈ Finset.univ.filter (fun x : Λ => IsLatticeBulkSite Λ R x),
          if hBx : graphBall (latticeInducedGraph Λ) (R : ℝ) x = Z then
            ‖(sys.j x).submatrix (fun σ : Z → Fin q => fun y => σ ⟨y.1, hBx ▸ y.2⟩)
              (fun τ : Z → Fin q => fun y => τ ⟨y.1, hBx ▸ y.2⟩)‖
          else 0 := by
      dsimp only [WeaklyInteractingSystem.interaction]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · by_cases hZc : Z.card = 1
        · simp only [hZc, ↓reduceDIte]
          exact le_rfl
        · rw [dite_eq_right_iff.mpr (fun h' => absurd h' hZc),
            dite_eq_right_iff.mpr (fun h' => absurd h' hZc), norm_zero]
      · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ?_)
        by_cases hBx : graphBall (latticeInducedGraph Λ) (R : ℝ) x = Z
        · simp only [hBx, ↓reduceDIte]
          exact le_rfl
        · rw [dite_eq_right_iff.mpr (fun h' => absurd h' hBx),
            dite_eq_right_iff.mpr (fun h' => absurd h' hBx), norm_zero]
    rw [div_le_iff₀ (QuantumSpin.stretchedExp_pos b p _)]
    have h_onsite : (if hZc : Z.card = 1 then ‖onSiteSingletonOp sys.h Z hZc‖ else 0) ≤
        (if Z = {z} then Cint else 0) *
          stretchedExp b p (finsetDiam (latticeInducedGraph Λ) Z) := by
      by_cases hZc : Z.card = 1
      · simp only [hZc, ↓reduceDIte]
        obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hZc
        have hwz : w = z := (Finset.mem_singleton.mp (by rw [hw] at hzZ; exact hzZ)).symm
        subst hwz
        have hZ_eq : Z = {w} := hw
        subst hZ_eq
        have hdiam0 : finsetDiam (latticeInducedGraph Λ) ({w} : Finset Λ) = 0 := by
          rw [finsetDiam_eq_sup]
          simp
        rw [ite_eq_left_iff.mpr (fun h => absurd rfl h), hdiam0]
        have hz : stretchedExp b p 0 = 1 := QuantumSpin.stretchedExp_zero b hp
        rw [hz, mul_one]
        exact (norm_onSiteSingletonOp_le sys.h w).trans (sys.h_norm_le w.1)
      · rw [dite_eq_right_iff.mpr (fun h' => absurd h' hZc)]
        have hne : Z ≠ {z} := fun h => hZc (h ▸ Finset.card_singleton z)
        rw [ite_eq_right_iff.mpr (fun h => absurd h hne), zero_mul]
    have h_int : (∑ x ∈ Finset.univ.filter (fun x : Λ => IsLatticeBulkSite Λ R x),
          if hBx : graphBall (latticeInducedGraph Λ) (R : ℝ) x = Z then
            ‖(sys.j x).submatrix (fun σ : Z → Fin q => fun y => σ ⟨y.1, hBx ▸ y.2⟩)
              (fun τ : Z → Fin q => fun y => τ ⟨y.1, hBx ▸ y.2⟩)‖
          else 0) ≤
        (∑ x ∈ Finset.univ.filter (fun x : Λ =>
            IsLatticeBulkSite Λ R x ∧ z ∈ graphBall (latticeInducedGraph Λ) (R : ℝ) x),
          if graphBall (latticeInducedGraph Λ) (R : ℝ) x = Z then Cint / χ2R else (0 : ℝ)) *
          stretchedExp b p (finsetDiam (latticeInducedGraph Λ) Z) := by
      rw [Finset.sum_mul]
      have hfilt_eq : (Finset.univ.filter fun x : Λ => IsLatticeBulkSite Λ R x) =
          (Finset.univ.filter fun x : Λ =>
            IsLatticeBulkSite Λ R x ∧ z ∈ graphBall (latticeInducedGraph Λ) (R : ℝ) x) ∪
          (Finset.univ.filter fun x : Λ =>
            IsLatticeBulkSite Λ R x ∧ z ∉ graphBall (latticeInducedGraph Λ) (R : ℝ) x) := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
        tauto
      have hdisj : Disjoint
          (Finset.univ.filter fun x : Λ =>
            IsLatticeBulkSite Λ R x ∧ z ∈ graphBall (latticeInducedGraph Λ) (R : ℝ) x)
          (Finset.univ.filter fun x : Λ =>
            IsLatticeBulkSite Λ R x ∧ z ∉ graphBall (latticeInducedGraph Λ) (R : ℝ) x) := by
        rw [Finset.disjoint_left]
        intro x h1 h2
        exact (Finset.mem_filter.mp h2).2.2 (Finset.mem_filter.mp h1).2.2
      rw [hfilt_eq, Finset.sum_union hdisj]
      have hzero_part : (∑ x ∈ Finset.univ.filter (fun x : Λ =>
            IsLatticeBulkSite Λ R x ∧ z ∉ graphBall (latticeInducedGraph Λ) (R : ℝ) x),
          if hBx : graphBall (latticeInducedGraph Λ) (R : ℝ) x = Z then
            ‖(sys.j x).submatrix (fun σ : Z → Fin q => fun y => σ ⟨y.1, hBx ▸ y.2⟩)
              (fun τ : Z → Fin q => fun y => τ ⟨y.1, hBx ▸ y.2⟩)‖
          else 0) = 0 := by
        refine Finset.sum_eq_zero fun x hx => ?_
        have hnotz : z ∉ graphBall (latticeInducedGraph Λ) (R : ℝ) x :=
          (Finset.mem_filter.mp hx).2.2
        have hne : graphBall (latticeInducedGraph Λ) (R : ℝ) x ≠ Z :=
          fun h => hnotz (h ▸ hzZ)
        rw [dite_eq_right_iff.mpr (fun h' => absurd h' hne)]
      rw [hzero_part, add_zero]
      refine Finset.sum_le_sum fun x _ => ?_
      by_cases hBx : graphBall (latticeInducedGraph Λ) (R : ℝ) x = Z
      · simp only [hBx, ↓reduceDIte]
        have hdiam_le : finsetDiam (latticeInducedGraph Λ) Z ≤ 2 * (R : ℝ) := by
          subst hBx
          rw [finsetDiam_eq_sup]
          have hsup_le : ((graphBall (latticeInducedGraph Λ) (R : ℝ) x ×ˢ
              graphBall (latticeInducedGraph Λ) (R : ℝ) x).sup
              fun p : Λ × Λ => (latticeInducedGraph Λ).dist p.1 p.2) ≤ 2 * R := by
            rw [Finset.sup_le_iff]
            rintro ⟨u, v⟩ huv
            dsimp only
            rw [Finset.mem_product, QuantumSpin.mem_graphBall_iff,
              QuantumSpin.mem_graphBall_iff] at huv
            have hu : (latticeInducedGraph Λ).dist x u ≤ R := Nat.cast_le.mp huv.1
            have hv : (latticeInducedGraph Λ).dist x v ≤ R := Nat.cast_le.mp huv.2
            have htri : (latticeInducedGraph Λ).dist u v ≤
                (latticeInducedGraph Λ).dist x u + (latticeInducedGraph Λ).dist x v := by
              rw [SimpleGraph.dist_comm (u := x) (v := u)]
              exact hΛ.dist_triangle
            omega
          exact (Nat.cast_le.mpr hsup_le).trans_eq (by push_cast; ring)
        have hχ_le : χ2R ≤ stretchedExp b p (finsetDiam (latticeInducedGraph Λ) Z) :=
          QuantumSpin.stretchedExp_anti hb.le hp.le (QuantumSpin.subsetDiam_nonneg _ _) hdiam_le
        have hnorm_sub : ‖(sys.j x).submatrix (fun σ : Z → Fin q => fun y => σ ⟨y.1, hBx ▸ y.2⟩)
            (fun τ : Z → Fin q => fun y => τ ⟨y.1, hBx ▸ y.2⟩)‖ = ‖sys.j x‖ := by
          subst hBx
          rfl
        rw [hnorm_sub]
        calc ‖sys.j x‖ ≤ Cint := sys.j_norm_le x
          _ = (Cint / χ2R) * χ2R := by field_simp [hχ2R_pos.ne']
          _ ≤ (Cint / χ2R) * stretchedExp b p (finsetDiam (latticeInducedGraph Λ) Z) :=
              mul_le_mul_of_nonneg_left hχ_le (by positivity)
      · rw [dite_eq_right_iff.mpr (fun h' => absurd h' hBx),
          ite_eq_right_iff.mpr (fun h => absurd h hBx), zero_mul]
    calc ‖sys.interaction Z‖
        ≤ (if hZc : Z.card = 1 then ‖onSiteSingletonOp sys.h Z hZc‖ else 0) +
          ∑ x ∈ Finset.univ.filter (fun x : Λ => IsLatticeBulkSite Λ R x),
            if hBx : graphBall (latticeInducedGraph Λ) (R : ℝ) x = Z then
              ‖(sys.j x).submatrix (fun σ : Z → Fin q => fun y => σ ⟨y.1, hBx ▸ y.2⟩)
                (fun τ : Z → Fin q => fun y => τ ⟨y.1, hBx ▸ y.2⟩)‖
            else 0 := hnorm_split
      _ ≤ ((if Z = {z} then Cint else 0) +
            ∑ x ∈ Finset.univ.filter (fun x : Λ =>
              IsLatticeBulkSite Λ R x ∧ z ∈ graphBall (latticeInducedGraph Λ) (R : ℝ) x),
              if graphBall (latticeInducedGraph Λ) (R : ℝ) x = Z then Cint / χ2R else (0 : ℝ)) *
            stretchedExp b p (finsetDiam (latticeInducedGraph Λ) Z) := by
          rw [add_mul]
          exact add_le_add h_onsite h_int
  calc ∑ Z ∈ Finset.univ.filter (fun Z : Finset Λ => z ∈ Z),
        ‖sys.interaction Z‖ / stretchedExp b p (finsetDiam (latticeInducedGraph Λ) Z)
      ≤ ∑ Z ∈ Finset.univ.filter (fun Z : Finset Λ => z ∈ Z),
          ((if Z = {z} then Cint else 0) +
            ∑ x ∈ Finset.univ.filter (fun x : Λ =>
              IsLatticeBulkSite Λ R x ∧ z ∈ graphBall (latticeInducedGraph Λ) (R : ℝ) x),
              if graphBall (latticeInducedGraph Λ) (R : ℝ) x = Z then Cint / χ2R else (0 : ℝ)) :=
        Finset.sum_le_sum hterm_le
    _ = (∑ Z ∈ Finset.univ.filter (fun Z : Finset Λ => z ∈ Z), if Z = {z} then Cint else 0) +
        ∑ x ∈ Finset.univ.filter (fun x : Λ =>
          IsLatticeBulkSite Λ R x ∧ z ∈ graphBall (latticeInducedGraph Λ) (R : ℝ) x),
          ∑ Z ∈ Finset.univ.filter (fun Z : Finset Λ => z ∈ Z),
            if graphBall (latticeInducedGraph Λ) (R : ℝ) x = Z then Cint / χ2R else (0 : ℝ) := by
        rw [Finset.sum_add_distrib, Finset.sum_comm]
    _ ≤ Cint + (1 + Cvol * (R : ℝ) ^ D) * (Cint / χ2R) := by
        refine add_le_add ?_ ?_
        · rw [Finset.sum_eq_single ({z} : Finset Λ)]
          · simp
          · intro Z _ hne; simp [hne]
          · intro hnot
            exact False.elim (hnot (Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, Finset.mem_singleton_self z⟩))
        · have hinner : ∀ x ∈ Finset.univ.filter (fun x : Λ =>
              IsLatticeBulkSite Λ R x ∧ z ∈ graphBall (latticeInducedGraph Λ) (R : ℝ) x),
              (∑ Z ∈ Finset.univ.filter (fun Z : Finset Λ => z ∈ Z),
                if graphBall (latticeInducedGraph Λ) (R : ℝ) x = Z then Cint / χ2R else (0 : ℝ)) ≤
              Cint / χ2R := by
            intro x hx
            rw [Finset.sum_eq_single (graphBall (latticeInducedGraph Λ) (R : ℝ) x)]
            · simp
            · intro Z _ hne
              rw [ite_eq_right_iff.mpr (fun h => absurd h.symm hne)]
            · intro hnot
              exact False.elim (hnot (Finset.mem_filter.mpr
                ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2.2⟩))
          have hsum_inner_le : (∑ x ∈ Finset.univ.filter (fun x : Λ =>
                  IsLatticeBulkSite Λ R x ∧ z ∈ graphBall (latticeInducedGraph Λ) (R : ℝ) x),
                ∑ Z ∈ Finset.univ.filter (fun Z : Finset Λ => z ∈ Z),
                  if graphBall (latticeInducedGraph Λ) (R : ℝ) x = Z then Cint / χ2R else (0 : ℝ)) ≤
              (((Finset.univ.filter (fun x : Λ =>
                  IsLatticeBulkSite Λ R x ∧
                    z ∈ graphBall (latticeInducedGraph Λ) (R : ℝ) x)).card : ℝ)) *
                (Cint / χ2R) := by
            refine (Finset.sum_le_sum hinner).trans_eq ?_
            rw [Finset.sum_const, nsmul_eq_mul]
          refine hsum_inner_le.trans ?_
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have hsub_ball : (Finset.univ.filter (fun x : Λ =>
              IsLatticeBulkSite Λ R x ∧
                z ∈ graphBall (latticeInducedGraph Λ) (R : ℝ) x)) ⊆
              graphBall (latticeInducedGraph Λ) (R : ℝ) z := by
            intro x hx
            have hxz := (Finset.mem_filter.mp hx).2.2
            rw [QuantumSpin.mem_graphBall_iff] at hxz ⊢
            rw [SimpleGraph.dist_comm]
            exact hxz
          rcases Nat.eq_zero_or_pos R with rfl | hR1
          · have hball0 : graphBall (latticeInducedGraph Λ) ((0 : ℕ) : ℝ) z ⊆ {z} := by
              intro x hx
              rw [QuantumSpin.mem_graphBall_iff] at hx
              have hdist0 : (latticeInducedGraph Λ).dist z x = 0 :=
                Nat.eq_zero_of_le_zero (Nat.cast_le.mp hx)
              exact Finset.mem_singleton.mpr (hΛ.dist_eq_zero_iff.mp hdist0).symm
            have hle1 : ((Finset.univ.filter (fun x : Λ =>
                IsLatticeBulkSite Λ 0 x ∧
                  z ∈ graphBall (latticeInducedGraph Λ) ((0 : ℕ) : ℝ) x)).card : ℝ) ≤ 1 := by
              have hc : (Finset.univ.filter (fun x : Λ =>
                  IsLatticeBulkSite Λ 0 x ∧
                    z ∈ graphBall (latticeInducedGraph Λ) ((0 : ℕ) : ℝ) x)).card ≤ 1 :=
                (Finset.card_le_card (hsub_ball.trans hball0)).trans
                  (Finset.card_singleton z).le
              exact_mod_cast hc
            have hle_rhs : (1 : ℝ) ≤ 1 + Cvol * ((0 : ℕ) : ℝ) ^ D := by
              have : 0 ≤ Cvol * ((0 : ℕ) : ℝ) ^ D := by positivity
              linarith
            exact hle1.trans hle_rhs
          · have hRpos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr hR1
            have hvol' := hvol Λ hΛ
            change QuantumSpin.IsVolumeGrowthGraph (latticeInducedGraph Λ) D Cvol at hvol'
            rw [QuantumSpin.isVolumeGrowthGraph_def] at hvol'
            exact (Nat.cast_le.mpr (Finset.card_le_card hsub_ball)).trans
              (hvol' z (R : ℝ) hRpos)

end WeaklyInteractingSetup

/-! ### 2. Subregion Form-Bound Comparison, `(CLEDOS)`, and `(UGGS)` -/

section SubregionCLEDOS

/-- Embedding a vector `ψ : (↥Λ' → Fin q) → ℂ` into `(↥(Finset.univ : Finset Λ) → Fin q) → ℂ`
by tensoring with the all-zeros configuration on `Λ \ Λ'`. -/
private def liftSubregionVec {D q : ℕ} (hq : 2 ≤ q) {Λ : Finset (Fin D → ℤ)}
    (Λ' : Finset Λ) (ψ : (↥Λ' → Fin q) → ℂ) :
    (↥(Finset.univ : Finset Λ) → Fin q) → ℂ :=
  fun σ =>
    if ∀ i : ↥(Finset.univ : Finset Λ), i.1 ∉ Λ' → σ i = ⟨0, by omega⟩ then
      ψ (fun y : Λ' => σ ⟨y.1, Finset.mem_univ y.1⟩)
    else 0

/-- Restricting the quadratic form of a local operator supported on `B ⊆ Λ'` against
`liftSubregionVec Λ' ψ` recovers its quadratic form on `Λ'`. -/
private lemma dotProduct_mulVec_localEmbed_lift {D q : ℕ} (hq : 2 ≤ q)
    {Λ : Finset (Fin D → ℤ)} {B Λ' : Finset Λ} (hBΛ' : B ⊆ Λ')
    (M : LocalAlg (Fin q) B) (ψ : (↥Λ' → Fin q) → ℂ) :
    star (liftSubregionVec hq Λ' ψ) ⬝ᵥ
        ((localEmbed (Finset.subset_univ B) M) *ᵥ (liftSubregionVec hq Λ' ψ)) =
      star ψ ⬝ᵥ ((localEmbed hBΛ' M) *ᵥ ψ) := by
  let hΛ' : Λ' ⊆ (Finset.univ : Finset Λ) := Finset.subset_univ Λ'
  let e := TauCeti.QuantumSpin.configurationEquiv (S := Fin q) hΛ'
  let K := {i : ↥(Finset.univ : Finset Λ) // i.1 ∉ Λ'}
  let ζ₀ : K → Fin q := fun _ => ⟨0, by omega⟩
  have hlift_eq : ∀ (σ' : Λ' → Fin q) (ζ : K → Fin q),
      liftSubregionVec hq Λ' ψ (e.symm (σ', ζ)) = if ζ = ζ₀ then ψ σ' else 0 := by
    intro σ' ζ
    dsimp only [liftSubregionVec]
    have hcond : (∀ i : ↥(Finset.univ : Finset Λ), i.1 ∉ Λ' → e.symm (σ', ζ) i = ⟨0, by omega⟩) ↔
        ζ = ζ₀ := by
      refine ⟨fun H => funext fun k => ?_, fun hζ i hi => ?_⟩
      · have hk := H k.1 k.2
        rwa [TauCeti.QuantumSpin.configurationEquiv_symm_apply_of_notMem hΛ' (σ', ζ) k.2] at hk
      · rw [TauCeti.QuantumSpin.configurationEquiv_symm_apply_of_notMem hΛ' (σ', ζ) hi, hζ]
    by_cases hζ : ζ = ζ₀
    · rw [ite_eq_left_iff.mpr (fun hnot => absurd (hcond.mpr hζ) hnot),
        ite_eq_left_iff.mpr (fun hnot => absurd hζ hnot)]
      congr 1
      funext y
      dsimp only [e]
      exact TauCeti.QuantumSpin.configurationEquiv_symm_apply_of_mem hΛ' (σ', ζ)
        (i := ⟨y.1, Finset.mem_univ y.1⟩) y.2
    · rw [ite_eq_right_iff.mpr (fun hyes => absurd (hcond.mp hyes) hζ),
        ite_eq_right_iff.mpr (fun hyes => absurd hyes hζ)]
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply]
  rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
  have houter : ∀ σ' : Λ' → Fin q,
      (∑ ζ : K → Fin q, star (liftSubregionVec hq Λ' ψ (e.symm (σ', ζ))) *
        ∑ τ : ↥(Finset.univ : Finset Λ) → Fin q,
          localEmbed (Finset.subset_univ B) M (e.symm (σ', ζ)) τ *
            liftSubregionVec hq Λ' ψ τ) =
      star (ψ σ') * ∑ τ' : Λ' → Fin q, localEmbed hBΛ' M σ' τ' * ψ τ' := by
    intro σ'
    simp_rw [hlift_eq]
    rw [Finset.sum_eq_single ζ₀]
    · simp only [↓reduceIte]
      congr 1
      rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun τ' _ => ?_
      rw [Finset.sum_eq_single ζ₀]
      · rw [hlift_eq]
        simp only [↓reduceIte, localEmbed_apply]
        congr 1
        have hagree : (∀ i : ↥(Finset.univ : Finset Λ),
              i.1 ∉ B → e.symm (σ', ζ₀) i = e.symm (τ', ζ₀) i) ↔
            ∀ y : Λ', y.1 ∉ B → σ' y = τ' y := by
          refine ⟨fun H y hy => ?_, fun H i hi => ?_⟩
          · have hy' := H ⟨y.1, Finset.mem_univ y.1⟩ hy
            rwa [TauCeti.QuantumSpin.configurationEquiv_symm_apply_of_mem hΛ' (σ', ζ₀)
                (i := ⟨y.1, Finset.mem_univ y.1⟩) y.2,
              TauCeti.QuantumSpin.configurationEquiv_symm_apply_of_mem hΛ' (τ', ζ₀)
                (i := ⟨y.1, Finset.mem_univ y.1⟩) y.2] at hy'
          · by_cases hiΛ' : i.1 ∈ Λ'
            · rw [TauCeti.QuantumSpin.configurationEquiv_symm_apply_of_mem hΛ' (σ', ζ₀)
                  (i := i) hiΛ',
                TauCeti.QuantumSpin.configurationEquiv_symm_apply_of_mem hΛ' (τ', ζ₀)
                  (i := i) hiΛ']
              exact H ⟨i.1, hiΛ'⟩ hi
            · rw [TauCeti.QuantumSpin.configurationEquiv_symm_apply_of_notMem hΛ' (σ', ζ₀) hiΛ',
                TauCeti.QuantumSpin.configurationEquiv_symm_apply_of_notMem hΛ' (τ', ζ₀) hiΛ']
        have hrest_σ : Finset.restrict₂ (π := fun _ => Fin q) (Finset.subset_univ B)
            (e.symm (σ', ζ₀)) = Finset.restrict₂ (π := fun _ => Fin q) hBΛ' σ' := by
          funext b
          dsimp only [e, Finset.restrict₂]
          exact TauCeti.QuantumSpin.configurationEquiv_symm_apply_of_mem hΛ' (σ', ζ₀)
            (i := ⟨b.1, Finset.mem_univ b.1⟩) (hBΛ' b.2)
        have hrest_τ : Finset.restrict₂ (π := fun _ => Fin q) (Finset.subset_univ B)
            (e.symm (τ', ζ₀)) = Finset.restrict₂ (π := fun _ => Fin q) hBΛ' τ' := by
          funext b
          dsimp only [e, Finset.restrict₂]
          exact TauCeti.QuantumSpin.configurationEquiv_symm_apply_of_mem hΛ' (τ', ζ₀)
            (i := ⟨b.1, Finset.mem_univ b.1⟩) (hBΛ' b.2)
        by_cases hc : ∀ y : Λ', y.1 ∉ B → σ' y = τ' y
        · rw [ite_eq_left_iff.mpr (fun hnot => absurd (hagree.mpr hc) hnot),
            ite_eq_left_iff.mpr (fun hnot => absurd hc hnot), hrest_σ, hrest_τ]
        · rw [ite_eq_right_iff.mpr (fun hyes => absurd (hagree.mp hyes) hc),
            ite_eq_right_iff.mpr (fun hyes => absurd hyes hc)]
      · intro ζ _ hne
        rw [hlift_eq, ite_eq_right_iff.mpr (fun h => absurd h hne), mul_zero]
      · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
    · intro ζ _ hne
      rw [ite_eq_right_iff.mpr (fun h => absurd h hne), star_zero, zero_mul]
    · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
  exact Finset.sum_congr rfl fun σ' _ => houter σ'

private lemma posSemidef_localEmbed {Λ S : Type*} [DecidableEq Λ] [Fintype S] [DecidableEq S]
    {X Y : Finset Λ} (h : X ⊆ Y) {A : LocalAlg S X} (hA : A.PosSemidef) :
    (localEmbed h A).PosSemidef := by
  rw [localEmbed_def, ← Matrix.posSemidef_submatrix_equiv
    (TauCeti.QuantumSpin.configurationEquiv h).symm,
    TauCeti.QuantumSpin.submatrix_inclusion h A]
  exact hA.kronecker Matrix.PosSemidef.one

private lemma posSemidef_onSiteSingletonOp {D q : ℕ} {Λ : Finset (Fin D → ℤ)}
    {h : (Fin D → ℤ) → Matrix (Fin q) (Fin q) ℂ} (hh : ∀ x, (h x).PosSemidef) (x : Λ) :
    (onSiteSingletonOp h {x} (Finset.card_singleton x)).PosSemidef := by
  dsimp only [onSiteSingletonOp]
  exact (hh _).submatrix _

/-- Loewner comparison
`(1 - a) • H_{\mathrm{non}}^{\Lambda'} ≤ H_0^{\Lambda'} ≤ (1 + a) • H_{\mathrm{non}}^{\Lambda'}`
(`main.tex`, line 1171) on every subregion `Λ' : Finset Λ`. -/
theorem weaklyInteracting_loewner_bounds {D q R : ℕ} {Cint a : ℝ}
    (hq : 2 ≤ q) (ha : a ∈ Set.Ioo (0 : ℝ) 1)
    {Λ : Finset (Fin D → ℤ)} [Nonempty Λ]
    (sys : WeaklyInteractingSystem D q R Cint a Λ) (Λ' : Finset Λ) :
    (1 - a) • noninteractingLocalHam sys.h Λ' ≤ sys.interaction.localHamiltonian Λ' ∧
    sys.interaction.localHamiltonian Λ' ≤ (1 + a) • noninteractingLocalHam sys.h Λ' := by
  obtain ⟨ha0, ha1⟩ := ha
  let Hnon := noninteractingLocalHam sys.h Λ'
  let H₀ := sys.interaction.localHamiltonian Λ'
  have hHnon_herm : Hnon.IsHermitian :=
    isHermitian_noninteractingLocalHam (fun x => (sys.h_posSemidef x).isHermitian) Λ'
  have hH₀_herm : H₀.IsHermitian := sys.interaction.isHermitian_localHamiltonian Λ'
  obtain ⟨S_act, hS_sub, hS_act_mem, hH₀_eq⟩ : ∃ (S_act : Finset Λ)
      (hS_sub : ∀ x : S_act, graphBall (latticeInducedGraph Λ) (R : ℝ) x.1 ⊆ Λ'),
      (∀ x : Λ, x ∈ S_act ↔
        x ∈ Λ' ∧ IsLatticeBulkSite Λ R x ∧ graphBall (latticeInducedGraph Λ) (R : ℝ) x ⊆ Λ') ∧
      H₀ = Hnon + ∑ x ∈ S_act.attach, localEmbed (hS_sub x) (sys.j x.1) :=
    ⟨_, _, ⟨fun _ => localHamiltonian_bulk_filter_mem Λ' _, sys.localHamiltonian_eq Λ'⟩⟩
  classical
  have hquad_bound : ∀ ψ : (↥Λ' → Fin q) → ℂ,
      ‖star ψ ⬝ᵥ ((H₀ - Hnon) *ᵥ ψ)‖ ≤ a * (star ψ ⬝ᵥ (Hnon *ᵥ ψ)).re := by
    intro ψ
    have hdiff : H₀ - Hnon = ∑ x ∈ S_act.attach, localEmbed (hS_sub x) (sys.j x.1) := by
      rw [hH₀_eq, add_sub_cancel_left]
    rw [hdiff, Matrix.sum_mulVec, dotProduct_sum]
    let Ψ := liftSubregionVec hq Λ' ψ
    let qz : Λ → ℝ := fun z =>
      if hz : z ∈ Λ' then
        (star ψ ⬝ᵥ ((localEmbed (Finset.singleton_subset_iff.mpr hz)
          (onSiteSingletonOp sys.h {z} (Finset.card_singleton z))) *ᵥ ψ)).re
      else 0
    have hqz_nonneg : ∀ z : Λ, 0 ≤ qz z := by
      intro z
      dsimp only [qz]
      by_cases hz : z ∈ Λ'
      · simp only [hz, ↓reduceDIte]
        have hpsd : (localEmbed (Finset.singleton_subset_iff.mpr hz)
            (onSiteSingletonOp sys.h {z} (Finset.card_singleton z))).PosSemidef :=
          posSemidef_localEmbed _ (posSemidef_onSiteSingletonOp sys.h_posSemidef z)
        exact (hpsd.dotProduct_mulVec_nonneg ψ).1
      · rw [dite_eq_right_iff.mpr (fun h' => absurd h' hz)]
    have hterm : ∀ x ∈ S_act.attach,
        ‖star ψ ⬝ᵥ ((localEmbed (hS_sub x) (sys.j x.1)) *ᵥ ψ)‖ ≤
          (a / (kappaR Λ R : ℝ)) *
            ∑ z ∈ graphBall (latticeInducedGraph Λ) (R : ℝ) x.1, qz z := by
      intro x _
      have hx_bulk : IsLatticeBulkSite Λ R x.1 := (hS_act_mem x.1).mp x.2 |>.2.1
      have hBxΛ' : graphBall (latticeInducedGraph Λ) (R : ℝ) x.1 ⊆ Λ' := hS_sub x
      rw [← dotProduct_mulVec_localEmbed_lift hq hBxΛ' (sys.j x.1) ψ]
      refine (sys.form_bound x.1 hx_bulk Ψ).trans ?_
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [Matrix.sum_mulVec, dotProduct_sum]
      have hz_eq : ∀ z ∈ (graphBall (latticeInducedGraph Λ) (R : ℝ) x.1).attach,
          star Ψ ⬝ᵥ ((localEmbed (Finset.singleton_subset_iff.mpr (Finset.mem_univ z.1))
            (onSiteSingletonOp sys.h {z.1} (Finset.card_singleton z.1))) *ᵥ Ψ) =
          ((qz z.1 : ℝ) : ℂ) := by
        intro z _
        have hzΛ' : z.1 ∈ Λ' := hBxΛ' z.2
        dsimp only [qz]
        simp only [hzΛ', ↓reduceDIte]
        rw [dotProduct_mulVec_localEmbed_lift hq (Finset.singleton_subset_iff.mpr hzΛ')]
        have hpsd : (localEmbed (Finset.singleton_subset_iff.mpr hzΛ')
            (onSiteSingletonOp sys.h {z.1} (Finset.card_singleton z.1))).PosSemidef :=
          posSemidef_localEmbed _ (posSemidef_onSiteSingletonOp sys.h_posSemidef z.1)
        have hnonneg := hpsd.dotProduct_mulVec_nonneg ψ
        exact Complex.ext rfl ((Complex.nonneg_iff.mp hnonneg).2).symm
      have hsum_real : (∑ z ∈ (graphBall (latticeInducedGraph Λ) (R : ℝ) x.1).attach,
            star Ψ ⬝ᵥ ((localEmbed (Finset.singleton_subset_iff.mpr (Finset.mem_univ z.1))
              (onSiteSingletonOp sys.h {z.1} (Finset.card_singleton z.1))) *ᵥ Ψ)) =
          ((∑ z ∈ graphBall (latticeInducedGraph Λ) (R : ℝ) x.1, qz z : ℝ) : ℂ) := by
        rw [Finset.sum_congr rfl hz_eq, ← Complex.ofReal_sum, Finset.sum_attach]
      rw [hsum_real, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
      exact Finset.sum_nonneg fun z _ => hqz_nonneg z
    have hsum_swap : (∑ x ∈ S_act.attach,
          ∑ z ∈ graphBall (latticeInducedGraph Λ) (R : ℝ) x.1, qz z) ≤
        (kappaR Λ R : ℝ) * (star ψ ⬝ᵥ (Hnon *ᵥ ψ)).re := by
      rw [Finset.sum_attach S_act
        (fun x => ∑ z ∈ graphBall (latticeInducedGraph Λ) (R : ℝ) x, qz z)]
      have hfib : (∑ x ∈ S_act, ∑ z ∈ graphBall (latticeInducedGraph Λ) (R : ℝ) x, qz z) =
          ∑ z ∈ Λ',
            ((S_act.filter fun x => z ∈ graphBall (latticeInducedGraph Λ) (R : ℝ) x).card : ℝ) *
              qz z := by
        have hstep : ∀ x ∈ S_act,
            (∑ z ∈ graphBall (latticeInducedGraph Λ) (R : ℝ) x, qz z) =
              ∑ z ∈ Λ', if z ∈ graphBall (latticeInducedGraph Λ) (R : ℝ) x then qz z else 0 := by
          intro x hx
          rw [← Finset.sum_filter]
          congr 1
          ext z
          simp only [Finset.mem_filter]
          exact ⟨fun h => ⟨((hS_act_mem x).mp hx).2.2 h, h⟩, fun h => h.2⟩
        rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      rw [hfib]
      have hHnon_re : (star ψ ⬝ᵥ (Hnon *ᵥ ψ)).re = ∑ z ∈ Λ', qz z := by
        dsimp only [Hnon, noninteractingLocalHam]
        rw [Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum, ← Finset.sum_attach Λ' qz]
        refine Finset.sum_congr rfl fun z _ => ?_
        dsimp only [qz]
        split_ifs with h
        · rfl
        · exact False.elim (h z.2)
      rw [hHnon_re, Finset.mul_sum]
      refine Finset.sum_le_sum fun z _ => ?_
      refine mul_le_mul_of_nonneg_right ?_ (hqz_nonneg z)
      have hsub_z : (S_act.filter fun x => z ∈ graphBall (latticeInducedGraph Λ) (R : ℝ) x) ⊆
          graphBall (latticeInducedGraph Λ) (R : ℝ) z := by
        intro x hx
        have hxz := (Finset.mem_filter.mp hx).2
        rw [QuantumSpin.mem_graphBall_iff] at hxz ⊢
        rw [SimpleGraph.dist_comm]
        exact hxz
      have hcard_le : (S_act.filter fun x => z ∈ graphBall (latticeInducedGraph Λ) (R : ℝ) x).card ≤
          kappaR Λ R :=
        (Finset.card_le_card hsub_z).trans
          (Finset.le_sup (f := fun y : Λ =>
            (graphBall (latticeInducedGraph Λ) (R : ℝ) y).card) (Finset.mem_univ z))
      exact Nat.cast_le.mpr hcard_le
    have hκ_pos : (0 : ℝ) < (kappaR Λ R : ℝ) := Nat.cast_pos.mpr (one_le_kappaR R)
    calc ‖∑ x ∈ S_act.attach,
          star ψ ⬝ᵥ ((localEmbed (hS_sub x) (sys.j x.1)) *ᵥ ψ)‖
        ≤ ∑ x ∈ S_act.attach,
            ‖star ψ ⬝ᵥ ((localEmbed (hS_sub x) (sys.j x.1)) *ᵥ ψ)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ x ∈ S_act.attach, (a / (kappaR Λ R : ℝ)) *
            ∑ z ∈ graphBall (latticeInducedGraph Λ) (R : ℝ) x.1, qz z :=
          Finset.sum_le_sum hterm
      _ = (a / (kappaR Λ R : ℝ)) * ∑ x ∈ S_act.attach,
            ∑ z ∈ graphBall (latticeInducedGraph Λ) (R : ℝ) x.1, qz z := by
          rw [← Finset.mul_sum]
      _ ≤ (a / (kappaR Λ R : ℝ)) * ((kappaR Λ R : ℝ) * (star ψ ⬝ᵥ (Hnon *ᵥ ψ)).re) :=
          mul_le_mul_of_nonneg_left hsum_swap (by positivity)
      _ = a * (star ψ ⬝ᵥ (Hnon *ᵥ ψ)).re := by
          field_simp [hκ_pos.ne']
  have hreal_herm : ∀ (M : Matrix (↥Λ' → Fin q) (↥Λ' → Fin q) ℂ),
      M.IsHermitian → ∀ ψ, (star ψ ⬝ᵥ (M *ᵥ ψ)).im = 0 := by
    intro M hM ψ
    have hconj : star (star ψ ⬝ᵥ (M *ᵥ ψ)) = star ψ ⬝ᵥ (M *ᵥ ψ) := by
      simp only [dotProduct, Matrix.mulVec, star_sum, star_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      have hij : star (M j i) = M i j := congrFun (congrFun hM.eq i) j
      simp only [Pi.star_apply, _root_.star_star, hij]
      ring
    have him := congrArg Complex.im hconj
    simp only [Complex.star_def, Complex.conj_im] at him
    linarith
  have hreal_diff := hreal_herm (H₀ - Hnon) (hH₀_herm.sub hHnon_herm)
  have hreal_Hnon := hreal_herm Hnon hHnon_herm
  refine ⟨?_, ?_⟩
  · refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (hH₀_herm.sub (isHermitian_iff_isSelfAdjoint.mpr
        (IsSelfAdjoint.smul (IsSelfAdjoint.of_nonneg (by linarith)) hHnon_herm.isSelfAdjoint)))
      fun ψ => ?_
    rw [Complex.nonneg_iff]
    have hquad_rewrite : star ψ ⬝ᵥ ((H₀ - (1 - a) • Hnon) *ᵥ ψ) =
        star ψ ⬝ᵥ ((H₀ - Hnon) *ᵥ ψ) + (a : ℂ) * (star ψ ⬝ᵥ (Hnon *ᵥ ψ)) := by
      have hmat : H₀ - (1 - a) • Hnon = (H₀ - Hnon) + a • Hnon := by
        rw [sub_smul, one_smul]
        abel
      rw [hmat, Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, dotProduct_smul,
        Complex.real_smul]
    rw [hquad_rewrite]
    refine ⟨?_, ?_⟩
    · simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]
      have habs : |(star ψ ⬝ᵥ ((H₀ - Hnon) *ᵥ ψ)).re| ≤ a * (star ψ ⬝ᵥ (Hnon *ᵥ ψ)).re :=
        (Complex.abs_re_le_norm _).trans (hquad_bound ψ)
      linarith [(abs_le.mp habs).1]
    · simp [hreal_diff ψ, hreal_Hnon ψ]
  · refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      ((isHermitian_iff_isSelfAdjoint.mpr
        (IsSelfAdjoint.smul (IsSelfAdjoint.of_nonneg (by linarith)) hHnon_herm.isSelfAdjoint)).sub
        hH₀_herm)
      fun ψ => ?_
    rw [Complex.nonneg_iff]
    have hquad_rewrite : star ψ ⬝ᵥ (((1 + a) • Hnon - H₀) *ᵥ ψ) =
        (a : ℂ) * (star ψ ⬝ᵥ (Hnon *ᵥ ψ)) - star ψ ⬝ᵥ ((H₀ - Hnon) *ᵥ ψ) := by
      have hmat : (1 + a) • Hnon - H₀ = a • Hnon - (H₀ - Hnon) := by
        rw [add_smul, one_smul]
        abel
      rw [hmat, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul,
        Complex.real_smul]
    rw [hquad_rewrite]
    refine ⟨?_, ?_⟩
    · simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]
      have habs : |(star ψ ⬝ᵥ ((H₀ - Hnon) *ᵥ ψ)).re| ≤ a * (star ψ ⬝ᵥ (Hnon *ᵥ ψ)).re :=
        (Complex.abs_re_le_norm _).trans (hquad_bound ψ)
      linarith [(abs_le.mp habs).2]
    · simp [hreal_diff ψ, hreal_Hnon ψ]

/-- Weakly interacting systems satisfy Assumption `(CLEDOS)` with
`δ = (1 - a) / 2` and `m = 3 * Nat.ceil ((q - 1 : ℝ) / Real.log 2)` (Section 5.2, line 1183). -/
theorem weaklyInteracting_hasCLEDOS {D q R : ℕ} {Cint a R₀ : ℝ}
    (hq : 2 ≤ q) (ha : a ∈ Set.Ioo (0 : ℝ) 1)
    {Λ : Finset (Fin D → ℤ)} [Nonempty Λ]
    (sys : WeaklyInteractingSystem D q R Cint a Λ) :
    @HasControlledLowEnergyDOS _ (Fin q) _ _ _ _ ⟨⟨0, by omega⟩⟩
      (latticeInducedGraph Λ) sys.interaction R₀
      ((1 - a) / 2) (3 * Nat.ceil ((q - 1 : ℝ) / Real.log 2)) := by
  have : Nonempty (Fin q) := ⟨⟨0, by omega⟩⟩
  obtain ⟨ha0, ha1⟩ := ha
  have h1a_pos : 0 < 1 - a := by linarith
  have h1pa_pos : 0 < 1 + a := by linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let m₀ : ℕ := Nat.ceil ((q - 1 : ℝ) / Real.log 2)
  have hm₀_pos : 1 ≤ m₀ := by
    rw [Nat.one_le_iff_ne_zero]
    intro h0
    have hle0 : (q - 1 : ℝ) / Real.log 2 ≤ 0 := Nat.ceil_eq_zero.mp h0
    have hq_ge2 : (2 : ℝ) ≤ (q : ℝ) := Nat.cast_le.mpr hq
    have : 0 < (q - 1 : ℝ) / Real.log 2 := div_pos (by linarith) hlog2_pos
    linarith
  let m : ℕ := 3 * m₀
  have hm_pos : 1 ≤ m := by omega
  let δ : ℝ := (1 - a) / 2
  refine ⟨half_pos h1a_pos, hm_pos, ?_⟩
  intro Λ' _ hΛ'ball
  obtain ⟨x₀, hx₀, _⟩ := hΛ'ball
  have hΛ'_ne : Nonempty Λ' := ⟨⟨x₀, hx₀⟩⟩
  have hΛ'_pos : 1 ≤ Λ'.card := Finset.card_pos.mpr ⟨x₀, hx₀⟩
  let hH₀ := sys.interaction.isHermitian_localHamiltonian Λ'
  let Hnon := noninteractingLocalHam sys.h Λ'
  have hHnon : Hnon.IsHermitian :=
    isHermitian_noninteractingLocalHam (fun x => (sys.h_posSemidef x).isHermitian) Λ'
  obtain ⟨hlow, hhigh⟩ := weaklyInteracting_loewner_bounds hq ⟨ha0, ha1⟩ sys Λ'
  let N : ℕ := Fintype.card (↥Λ' → Fin q)
  have hN_pos : 0 < N := @Fintype.card_pos (↥Λ' → Fin q) inferInstance inferInstance
  have hsmul_low : ((1 - a) • Hnon).IsHermitian :=
    isHermitian_iff_isSelfAdjoint.mpr
      (IsSelfAdjoint.smul (IsSelfAdjoint.of_nonneg h1a_pos.le) hHnon.isSelfAdjoint)
  have hsmul_high : ((1 + a) • Hnon).IsHermitian :=
    isHermitian_iff_isSelfAdjoint.mpr
      (IsSelfAdjoint.smul (IsSelfAdjoint.of_nonneg h1pa_pos.le) hHnon.isSelfAdjoint)
  have heig_bounds : ∀ j : Fin N,
      (1 - a) * hHnon.eigenvalues₀ j ≤ hH₀.eigenvalues₀ j ∧
      hH₀.eigenvalues₀ j ≤ (1 + a) * hHnon.eigenvalues₀ j := by
    intro j
    refine ⟨?_, ?_⟩
    · rw [← eigenvalues₀_smul_of_nonneg hHnon h1a_pos.le hsmul_low j]
      exact eigenvalues₀_mono_of_le hsmul_low hH₀ hlow j
    · rw [← eigenvalues₀_smul_of_nonneg hHnon h1pa_pos.le hsmul_high j]
      exact eigenvalues₀_mono_of_le hH₀ hsmul_high hhigh j
  obtain ⟨hHnon_min, _⟩ := noninteracting_ground_and_gap hq
    (fun i : Λ' => sys.h_posSemidef i.1.1)
    (fun i : Λ' => sys.h_ground_zero i.1.1 hq)
    (fun i : Λ' => sys.h_gap_one i.1.1 hq)
    hHnon (noninteractingLocalHam_apply sys.h Λ')
  refine ⟨?_, ?_⟩
  · obtain ⟨hl, hu⟩ := heig_bounds ⟨N - 1, Nat.sub_lt hN_pos Nat.one_pos⟩
    rw [hHnon_min, mul_zero] at hl hu
    linarith
  · intro k
    have hcount_k : ∀ (k' : ℕ), 1 ≤ k' →
        (∀ j : Fin N, hH₀.eigenvalues₀ j < (k' : ℝ) * (1 - a) →
          hHnon.eigenvalues₀ j < (k' : ℝ)) := by
      intro k' _ j hj
      have hl := (heig_bounds j).1
      have hmul : (1 - a) * hHnon.eigenvalues₀ j < (1 - a) * (k' : ℝ) := by linarith
      exact lt_of_mul_lt_mul_left hmul h1a_pos.le
    rcases le_or_gt k 1 with hk1 | hk2
    · have hsub1 : (Finset.univ.filter fun j : Fin N =>
          (k : ℝ) * δ ≤ hH₀.eigenvalues₀ j ∧
            hH₀.eigenvalues₀ j < ((k + 1 : ℕ) : ℝ) * δ) ⊆
          Finset.univ.filter fun j : Fin N => hHnon.eigenvalues₀ j < 1 := by
        intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        have hlt_1a : hH₀.eigenvalues₀ j < (1 : ℕ) * (1 - a) := by
          have hk_le1 : ((k + 1 : ℕ) : ℝ) ≤ 2 := by exact_mod_cast (by omega : k + 1 ≤ 2)
          have hstep : ((k + 1 : ℕ) : ℝ) * δ ≤ 2 * δ :=
            mul_le_mul_of_nonneg_right hk_le1 (half_pos h1a_pos).le
          have h2δ : 2 * δ = (1 : ℕ) * (1 - a) := by dsimp [δ]; ring
          linarith [hj.2]
        have h1 := hcount_k 1 le_rfl j hlt_1a
        simpa only [Nat.cast_one] using h1
      have hcard1 := card_eigenvalues₀_lt_noninteracting_le hq
        (fun i : Λ' => (sys.h_posSemidef i.1.1).isHermitian)
        (fun i : Λ' => sys.h_ground_zero i.1.1 hq)
        (fun i : Λ' => sys.h_gap_one i.1.1 hq)
        hHnon (noninteractingLocalHam_apply sys.h Λ') 1
      simp only [Finset.range_one, Finset.sum_singleton, Nat.choose_zero_right, Nat.cast_one,
        pow_zero, mul_one] at hcard1
      have hle1 : (((Finset.univ.filter fun j : Fin N =>
            (k : ℝ) * δ ≤ hH₀.eigenvalues₀ j ∧
              hH₀.eigenvalues₀ j < ((k + 1 : ℕ) : ℝ) * δ).card : ℕ) : ℝ) ≤ 1 :=
        (Nat.cast_le.mpr (Finset.card_le_card hsub1)).trans hcard1
      have hnonneg : 0 ≤ ((k : ℝ) ^ m) * ((Λ'.card : ℝ) ^ (m * k)) := by positivity
      linarith
    · have hsub_k : (Finset.univ.filter fun j : Fin N =>
          (k : ℝ) * δ ≤ hH₀.eigenvalues₀ j ∧
            hH₀.eigenvalues₀ j < ((k + 1 : ℕ) : ℝ) * δ) ⊆
          Finset.univ.filter fun j : Fin N => hHnon.eigenvalues₀ j < (k : ℝ) := by
        intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        have hlt_k1a : hH₀.eigenvalues₀ j < (k : ℝ) * (1 - a) := by
          have hk_half : ((k + 1 : ℕ) : ℝ) ≤ 2 * (k : ℝ) := by
            push_cast
            have : (2 : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk2
            linarith
          have hstep : ((k + 1 : ℕ) : ℝ) * δ ≤ (2 * (k : ℝ)) * δ :=
            mul_le_mul_of_nonneg_right hk_half (half_pos h1a_pos).le
          have h2δ : (2 * (k : ℝ)) * δ = (k : ℝ) * (1 - a) := by dsimp [δ]; ring
          linarith [hj.2]
        exact hcount_k k (by omega) j hlt_k1a
      have hcard_k := card_eigenvalues₀_lt_noninteracting_le hq
        (fun i : Λ' => (sys.h_posSemidef i.1.1).isHermitian)
        (fun i : Λ' => sys.h_ground_zero i.1.1 hq)
        (fun i : Λ' => sys.h_gap_one i.1.1 hq)
        hHnon (noninteractingLocalHam_apply sys.h Λ') k
      rw [Fintype.card_coe] at hcard_k
      have hsum_k := sum_choose_mul_pow_le_one_add_exp Λ'.card q k hq
      rw [ite_eq_left_iff.mpr (fun h => absurd (by omega : 2 ≤ k) h)] at hsum_k
      have hcard_le : (((Finset.univ.filter fun j : Fin N =>
            (k : ℝ) * δ ≤ hH₀.eigenvalues₀ j ∧
              hH₀.eigenvalues₀ j < ((k + 1 : ℕ) : ℝ) * δ).card : ℕ) : ℝ) ≤
          1 + Real.exp (q - 1) * (Λ'.card : ℝ) ^ k :=
        (Nat.cast_le.mpr (Finset.card_le_card hsub_k)).trans (hcard_k.trans hsum_k)
      have hexp_le_2m₀ : Real.exp ((q : ℝ) - 1) ≤ (2 : ℝ) ^ m₀ := by
        have hceil : (q - 1 : ℝ) / Real.log 2 ≤ (m₀ : ℝ) := Nat.le_ceil _
        have hmul : (q : ℝ) - 1 ≤ (m₀ : ℝ) * Real.log 2 := (div_le_iff₀ hlog2_pos).mp hceil
        calc Real.exp ((q : ℝ) - 1)
            ≤ Real.exp ((m₀ : ℝ) * Real.log 2) := Real.exp_le_exp.mpr hmul
          _ = Real.exp (Real.log ((2 : ℝ) ^ m₀)) := by rw [Real.log_pow]
          _ = (2 : ℝ) ^ m₀ := Real.exp_log (by positivity)
      have h2m₀_le_km : (2 : ℝ) ^ m₀ ≤ (k : ℝ) ^ m := by
        have hk_ge2 : (2 : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk2
        have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by linarith
        calc (2 : ℝ) ^ m₀
            ≤ (k : ℝ) ^ m₀ := pow_le_pow_left₀ (by norm_num) hk_ge2 m₀
          _ ≤ (k : ℝ) ^ m := pow_le_pow_right₀ hk_ge1 (by dsimp [m]; omega)
      have hΛ_pow : (Λ'.card : ℝ) ^ k ≤ (Λ'.card : ℝ) ^ (m * k) := by
        have hΛ_ge1 : (1 : ℝ) ≤ (Λ'.card : ℝ) := Nat.one_le_cast.mpr hΛ'_pos
        have hk_le_mk : k ≤ m * k := Nat.le_mul_of_pos_left k hm_pos
        exact pow_le_pow_right₀ hΛ_ge1 hk_le_mk
      have hprod_le : Real.exp ((q : ℝ) - 1) * (Λ'.card : ℝ) ^ k ≤
          ((k : ℝ) ^ m) * ((Λ'.card : ℝ) ^ (m * k)) :=
        mul_le_mul (hexp_le_2m₀.trans h2m₀_le_km) hΛ_pow (by positivity) (by positivity)
      linarith

/-- Weakly interacting systems have a unique gapped ground state on `Λ` with spectral gap at
least `1 - a` (`main.tex`, line 1019). -/
theorem weaklyInteracting_hasUGGS {D q R : ℕ} {Cint a : ℝ}
    (hq : 2 ≤ q) (ha : a ∈ Set.Ioo (0 : ℝ) 1)
    {Λ : Finset (Fin D → ℤ)} [Nonempty Λ]
    (sys : WeaklyInteractingSystem D q R Cint a Λ) :
    HasUniqueGappedGroundState (sys.interaction.localHamiltonian Finset.univ)
      (sys.interaction.isHermitian_localHamiltonian Finset.univ) (1 - a) := by
  obtain ⟨ha0, ha1⟩ := ha
  have h1a_pos : 0 < 1 - a := by linarith
  have h1pa_pos : 0 < 1 + a := by linarith
  let Λ' : Finset Λ := Finset.univ
  have hΛ'_ne : Nonempty Λ' := by
    obtain ⟨x₀⟩ := ‹Nonempty Λ›
    exact ⟨⟨x₀, Finset.mem_univ x₀⟩⟩
  let hH₀ := sys.interaction.isHermitian_localHamiltonian Λ'
  let Hnon := noninteractingLocalHam sys.h Λ'
  have hHnon : Hnon.IsHermitian :=
    isHermitian_noninteractingLocalHam (fun x => (sys.h_posSemidef x).isHermitian) Λ'
  obtain ⟨hlow, hhigh⟩ := weaklyInteracting_loewner_bounds hq ⟨ha0, ha1⟩ sys Λ'
  let N : ℕ := Fintype.card (↥Λ' → Fin q)
  have hsmul_low : ((1 - a) • Hnon).IsHermitian :=
    isHermitian_iff_isSelfAdjoint.mpr
      (IsSelfAdjoint.smul (IsSelfAdjoint.of_nonneg h1a_pos.le) hHnon.isSelfAdjoint)
  have hsmul_high : ((1 + a) • Hnon).IsHermitian :=
    isHermitian_iff_isSelfAdjoint.mpr
      (IsSelfAdjoint.smul (IsSelfAdjoint.of_nonneg h1pa_pos.le) hHnon.isSelfAdjoint)
  have heig_bounds : ∀ j : Fin N,
      (1 - a) * hHnon.eigenvalues₀ j ≤ hH₀.eigenvalues₀ j ∧
      hH₀.eigenvalues₀ j ≤ (1 + a) * hHnon.eigenvalues₀ j := by
    intro j
    refine ⟨?_, ?_⟩
    · rw [← eigenvalues₀_smul_of_nonneg hHnon h1a_pos.le hsmul_low j]
      exact eigenvalues₀_mono_of_le hsmul_low hH₀ hlow j
    · rw [← eigenvalues₀_smul_of_nonneg hHnon h1pa_pos.le hsmul_high j]
      exact eigenvalues₀_mono_of_le hH₀ hsmul_high hhigh j
  obtain ⟨hHnon_min, hHnon_gap⟩ := noninteracting_ground_and_gap hq
    (fun i : Λ' => sys.h_posSemidef i.1.1)
    (fun i : Λ' => sys.h_ground_zero i.1.1 hq)
    (fun i : Λ' => sys.h_gap_one i.1.1 hq)
    hHnon (noninteractingLocalHam_apply sys.h Λ')
  have hN2 : 2 ≤ N := by
    dsimp only [N]
    rw [Fintype.card_fun, Fintype.card_fin]
    calc 2 ≤ q := hq
      _ = q ^ 1 := (pow_one q).symm
      _ ≤ q ^ Fintype.card Λ' := Nat.pow_le_pow_right (by omega) Fintype.card_pos
  refine (QuantumSpin.hasUniqueGappedGroundState_def _ _ _).mpr ⟨hN2, fun _ => ?_⟩
  have hmin0 : hH₀.eigenvalues₀ ⟨N - 1, by omega⟩ = 0 := by
    obtain ⟨hl, hu⟩ := heig_bounds ⟨N - 1, by omega⟩
    rw [hHnon_min, mul_zero] at hl hu
    linarith
  have hsec_ge : 1 - a ≤ hH₀.eigenvalues₀ ⟨N - 2, by omega⟩ := by
    have hl := (heig_bounds ⟨N - 2, by omega⟩).1
    have hmul : (1 - a) * 1 ≤ (1 - a) * hHnon.eigenvalues₀ ⟨N - 2, by omega⟩ :=
      mul_le_mul_of_nonneg_left hHnon_gap h1a_pos.le
    linarith
  linarith

end SubregionCLEDOS

/-! ### 3. Non-Vacuity Witness for `WeaklyInteractingSystem` -/

section NonVacuityWitness

/-- Unconditional non-vacuity witness for `WeaklyInteractingSystem` on the two-site `1D` chain
`Λ = {0, 1} ⊂ ℤ^1` with local dimension `q = 2`, interaction range `R = 1`, norm bound
`Cint = 1`, coupling `a = 1 / 4`, non-zero on-site Hamiltonian `h`, and non-zero interaction `j`. -/
theorem exists_weaklyInteractingSystem_witness :
    ∃ sys : WeaklyInteractingSystem 1 2 1 1 (1 / 4) ({0, 1} : Finset (Fin 1 → ℤ)),
      IsConnectedSubgraph (SimpleGraph.intLatticeGraph 1) ({0, 1} : Finset (Fin 1 → ℤ)) ∧
      (∀ x : Fin 1 → ℤ, sys.h x ≠ 0) ∧
      (∀ x : ({0, 1} : Finset (Fin 1 → ℤ)), sys.j x ≠ 0) := by
  classical
  let Λ : Finset (Fin 1 → ℤ) := {0, 1}
  let p₀ : Fin 1 → ℤ := 0
  let p₁ : Fin 1 → ℤ := 1
  have hadj01 : (SimpleGraph.intLatticeGraph 1).Adj p₀ p₁ := by
    rw [SimpleGraph.intLatticeGraph_adj]
    simp [p₀, p₁]
  have : Nonempty Λ := ⟨⟨p₀, by simp [Λ, p₀]⟩⟩
  have hΛ_conn : IsConnectedSubgraph (SimpleGraph.intLatticeGraph 1) Λ := by
    refine SimpleGraph.Connected.mk fun u v => ?_
    have hu : u.1 = p₀ ∨ u.1 = p₁ := by simpa [Λ, p₀, p₁] using u.2
    have hv : v.1 = p₀ ∨ v.1 = p₁ := by simpa [Λ, p₀, p₁] using v.2
    rcases hu with hu0 | hu1 <;> rcases hv with hv0 | hv1
    · have : u = v := Subtype.ext (hu0.trans hv0.symm)
      exact this ▸ SimpleGraph.Reachable.refl _
    · have hadj : (latticeInducedGraph Λ).Adj u v := by
        change (SimpleGraph.intLatticeGraph 1).Adj u.1 v.1
        rw [hu0, hv1]; exact hadj01
      exact hadj.reachable
    · have hadj : (latticeInducedGraph Λ).Adj v u := by
        change (SimpleGraph.intLatticeGraph 1).Adj v.1 u.1
        rw [hv0, hu1]; exact hadj01
      exact hadj.symm.reachable
    · have : u = v := Subtype.ext (hu1.trans hv1.symm)
      exact this ▸ SimpleGraph.Reachable.refl _
  let d : Fin 2 → ℝ := fun i => if i = 0 then 0 else 1
  let h0 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal fun i : Fin 2 => ((d i : ℝ) : ℂ)
  have hh0_psd : h0.PosSemidef :=
    Matrix.PosSemidef.diagonal fun i => by fin_cases i <;> simp [d]
  have hh0_herm : h0.IsHermitian := hh0_psd.isHermitian
  have hc2 : Fintype.card (Fin 2) = 2 := Fintype.card_fin 2
  have hh0_ground : hh0_herm.eigenvalues₀ ⟨2 - 1, by simp⟩ = 0 := by
    have hcard := card_eigenvalues₀_diagonal_eq d hh0_herm (· = 0)
    have hrhs : (Finset.univ.filter fun i : Fin 2 => d i = 0) = {0} := by
      ext i; fin_cases i <;> simp [d]
    rw [hrhs, Finset.card_singleton, Finset.card_eq_one] at hcard
    obtain ⟨j₀, hj₀⟩ := hcard
    have hj₀_eq : hh0_herm.eigenvalues₀ j₀ = 0 := by
      have hm : j₀ ∈ ({j₀} : Finset (Fin (Fintype.card (Fin 2)))) := Finset.mem_singleton_self _
      rw [← hj₀] at hm
      exact (Finset.mem_filter.mp hm).2
    have hle : hh0_herm.eigenvalues₀ ⟨1, by omega⟩ ≤ hh0_herm.eigenvalues₀ j₀ :=
      hh0_herm.eigenvalues₀_antitone (by simp only [Fin.le_def]; omega)
    have hge : 0 ≤ hh0_herm.eigenvalues₀ ⟨1, by omega⟩ := by
      rw [← hh0_herm.eigenvalues_apply_equivOfCardEq]
      exact hh0_psd.eigenvalues_nonneg _
    change hh0_herm.eigenvalues₀ ⟨1, by omega⟩ = 0
    linarith
  have hh0_gap : 1 ≤ hh0_herm.eigenvalues₀ ⟨2 - 2, by simp⟩ := by
    have hcard := card_eigenvalues₀_diagonal_eq d hh0_herm (· = 1)
    have hrhs : (Finset.univ.filter fun i : Fin 2 => d i = 1) = {1} := by
      ext i; fin_cases i <;> simp [d]
    rw [hrhs, Finset.card_singleton, Finset.card_eq_one] at hcard
    obtain ⟨j₁, hj₁⟩ := hcard
    have hj₁_eq : hh0_herm.eigenvalues₀ j₁ = 1 := by
      have hm : j₁ ∈ ({j₁} : Finset (Fin (Fintype.card (Fin 2)))) := Finset.mem_singleton_self _
      rw [← hj₁] at hm
      exact (Finset.mem_filter.mp hm).2
    have hle : hh0_herm.eigenvalues₀ j₁ ≤ hh0_herm.eigenvalues₀ ⟨0, by omega⟩ :=
      hh0_herm.eigenvalues₀_antitone (by simp only [Fin.le_def]; omega)
    change 1 ≤ hh0_herm.eigenvalues₀ ⟨0, by omega⟩
    linarith
  have hh0_norm : ‖h0‖ ≤ 1 := by
    rw [← Matrix.l2_opNorm_toEuclideanCLM, ContinuousLinearMap.opNorm_le_iff zero_le_one]
    intro v
    have hsq : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) h0 v‖ ^ 2 ≤ (1 * ‖v‖) ^ 2 := by
      rw [one_mul, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_le_sum fun i _ => ?_
      change ‖(h0 *ᵥ v.ofLp) i‖ ^ 2 ≤ ‖v.ofLp i‖ ^ 2
      fin_cases i <;> simp [h0, d, Matrix.mulVec_diagonal]
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg zero_le_one (norm_nonneg v))).mp hsq
  have hnot_bulk : ∀ x : Λ, ¬ IsLatticeBulkSite Λ 1 x := by
    intro x hbulk
    have hx : x.1 = 0 ∨ x.1 = 1 := by
      have hx' := x.2
      simp only [Λ, Finset.mem_insert, Finset.mem_singleton] at hx'
      exact hx'
    rcases hx with hx0 | hx1
    · let y : Fin 1 → ℤ := fun _ => -1
      have hadj : (SimpleGraph.intLatticeGraph 1).Adj x.1 y := by
        rw [SimpleGraph.intLatticeGraph_adj, hx0]; simp [y]
      have hdist : graphDist (SimpleGraph.intLatticeGraph 1) x.1 y ≤ (1 : ℕ) := by
        rw [graphDist_def]
        exact_mod_cast SimpleGraph.dist_le (SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil)
      have hy_mem : y ∈ Λ := hbulk y hdist
      simp only [Λ, Finset.mem_insert, Finset.mem_singleton] at hy_mem
      rcases hy_mem with h1 | h2
      · have := congrFun h1 0; simp [y] at this
      · have := congrFun h2 0; simp [y] at this
    · let y : Fin 1 → ℤ := fun _ => 2
      have hadj : (SimpleGraph.intLatticeGraph 1).Adj x.1 y := by
        rw [SimpleGraph.intLatticeGraph_adj, hx1]; simp [y]
      have hdist : graphDist (SimpleGraph.intLatticeGraph 1) x.1 y ≤ (1 : ℕ) := by
        rw [graphDist_def]
        exact_mod_cast SimpleGraph.dist_le (SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil)
      have hy_mem : y ∈ Λ := hbulk y hdist
      simp only [Λ, Finset.mem_insert, Finset.mem_singleton] at hy_mem
      rcases hy_mem with h1 | h2
      · have := congrFun h1 0; simp [y] at this
      · have := congrFun h2 0; simp [y] at this
  let sys : WeaklyInteractingSystem 1 2 1 1 (1 / 4) Λ :=
    { h := fun _ => h0
      h_posSemidef := fun _ => hh0_psd
      h_ground_zero := fun _ _ => hh0_ground
      h_gap_one := fun _ _ => hh0_gap
      h_norm_le := fun _ => hh0_norm
      j := fun _ => (1 / 4 : ℂ) • 1
      j_herm := fun _ => by
        rw [isHermitian_iff_isSelfAdjoint, IsSelfAdjoint, star_smul, star_one,
          Complex.star_def, starRingEnd_apply]
        norm_num
      j_norm_le := fun x => by
        have h1 : ‖(1 : LocalAlg (Fin 2) (graphBall (latticeInducedGraph Λ) (1 : ℕ) x))‖ ≤ 1 := by
          rw [← Matrix.l2_opNorm_toEuclideanCLM, ContinuousLinearMap.opNorm_le_iff zero_le_one]
          intro v; simp
        calc ‖(1 / 4 : ℂ) • (1 : LocalAlg (Fin 2) _)‖
            = ‖(1 / 4 : ℂ)‖ * ‖(1 : LocalAlg (Fin 2) _)‖ := norm_smul _ _
          _ ≤ (1 / 4 : ℝ) * 1 := by
              have hn : ‖(1 / 4 : ℂ)‖ = 1 / 4 := by norm_num
              rw [hn]; gcongr
          _ ≤ 1 := by norm_num
      form_bound := fun x hx _ => False.elim (hnot_bulk x hx) }
  refine ⟨sys, hΛ_conn, fun _ h0_eq => ?_, fun x hj_eq => ?_⟩
  · have h11 := congrFun (congrFun h0_eq 1) 1
    simp [sys, h0, d] at h11
  · let σ₀ : graphBall (latticeInducedGraph Λ) (1 : ℕ) x → Fin 2 := fun _ => 0
    have hdiag := congrFun (congrFun hj_eq σ₀) σ₀
    simp [sys, Matrix.smul_apply] at hdiag

end NonVacuityWitness

end Papers.arxiv_2610_25249
