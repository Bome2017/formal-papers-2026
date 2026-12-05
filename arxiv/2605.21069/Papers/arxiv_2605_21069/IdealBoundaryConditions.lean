module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philipp Bartmann, Matthias Keller, "The
   complex property of the boundary operator on simplicial complexes", arXiv:2605.21069,
   https://arxiv.org/abs/2605.21069v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_21069.ComplexProperty
public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-!
# Ideal Boundary Conditions, Weak Hodge Decomposition & Harmonic Eigenfunctions

This module formalizes Section 5.2 (Theorem 5.2, Corollary 5.3 weak Hodge decomposition, and
Corollary 5.4) of Bartmann and Keller, *The complex property of the boundary operator on
simplicial complexes* (`arXiv:2605.21069`):

- **Adjointness (`[BK, Lemma 3.7]`)**: `δ_D† = ∂_N` (`deltaD_adjoint_eq_boundaryN`) and
  `∂_N† = δ_D` (`boundaryN_adjoint_eq_deltaD`).
- **Theorem 5.2**: `δ_D` is an ideal boundary condition (`δ_D ⊆ δ_I ⊆ δ_N`,
  `δ_I` closed, `range(δ_I) ⊆ D(δ_I)`) if and only if `∂ ∂_N = 0`; in particular, this holds
  whenever all connected components of every link graph `b_ρ` are recurrent.
- **Corollary 5.3 (Weak Hodge decomposition)**: When all link graphs have recurrent components,
  `ℓ²(Σ, m) = ker Δ ⊕ \overline{range(δ_D)} ⊕ \overline{range(∂_N)}` with pairwise orthogonal
  closed summands (`weak_hodge_decomposition`).
- **Corollary 5.4**: When all connected components of `b_ρ` are recurrent,
  `δ_D 1_ρ ∈ D(δ_D)` (`deltaD_single_mem_domPlusD`), `δ_D 1_ρ ∈ ker(Δ⁺_D)`
  (`laplacianPlusD_deltaD_single_eq_zero`), and `δ_D 1_ρ ≠ 0` iff `ρ` has a coface
  (`deltaD_single_ne_zero_iff`).

## Main declarations

- `Papers.arxiv_2605_21069.deltaD_adjoint_eq_boundaryN`,
  `Papers.arxiv_2605_21069.boundaryN_adjoint_eq_deltaD`.
- `Papers.arxiv_2605_21069.IsIdealBoundaryCondition`,
  `Papers.arxiv_2605_21069.isIdealBoundaryCondition_deltaD_iff`,
  `Papers.arxiv_2605_21069.isIdealBoundaryCondition_deltaD_of_link_recurrent` (Theorem 5.2).
- `Papers.arxiv_2605_21069.hodgeLaplacianOp`,
  `Papers.arxiv_2605_21069.harmonicForms`,
  `Papers.arxiv_2605_21069.exactClosureForms`,
  `Papers.arxiv_2605_21069.coexactClosureForms`,
  `Papers.arxiv_2605_21069.weak_hodge_decomposition` (Corollary 5.3).
- `Papers.arxiv_2605_21069.deltaD_single_mem_domPlusD`,
  `Papers.arxiv_2605_21069.laplacianPlusD_deltaD_single_eq_zero`,
  `Papers.arxiv_2605_21069.deltaD_single_ne_zero_iff` (Corollary 5.4).

## Source correspondence

- `Recurrence_26_05_19.tex`, Section 5.2 (lines 366–420), Theorem 5.2, Corollary 5.3, and
  Corollary 5.4.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory Topology
open scoped ENNReal InnerProductSpace ComplexConjugate LinearPMap

namespace Papers.arxiv_2605_21069

open scoped Papers.arxiv_2605_21069

section AdjointnessAndIdeal

variable {X : Type*} {K : PreAbstractSimplicialComplex X}
  (W : WeightedSimplicialComplex K) (δ : CoboundaryOperator W)

@[simp]
private theorem deltaD_domain_eq : (deltaD W δ).domain = domPlusD W δ :=
  inf_of_le_left (domPlusD_le_domPlusN W δ)

@[simp]
private theorem boundaryN_domain_eq : (boundaryN W δ).domain = domMinusN W δ := rfl

theorem finsupp_mem_deltaD_domain (φ : W.Simplex →₀ ℂ) :
    finsuppToL2 W φ ∈ (deltaD W δ).domain :=
  ⟨finsupp_mem_domPlusD W δ φ, finsupp_mem_domPlusN W δ φ⟩

private theorem apply_finsupp_single (τ σ : W.Simplex) :
    δ.toLinearMap (Finsupp.single τ (1 : ℂ)) σ = (δ.sign τ σ : ℂ) := by
  classical
  have hfn : (Finsupp.single τ (1 : ℂ) : W.Simplex → ℂ) = Pi.single τ (1 : ℂ) := by
    ext ρ
    simp [Finsupp.single_apply, Pi.single_apply, eq_comm]
  rw [hfn, CoboundaryOperator.apply_single]

private noncomputable def basisVec (ρ : W.Simplex) : L2Form W :=
  finsuppToL2 W (Finsupp.single ρ 1)

private theorem basisVec_apply [DecidableEq W.Simplex] (ρ τ : W.Simplex) :
    (basisVec W ρ : W.Simplex → ℂ) τ = if ρ = τ then 1 else 0 := by
  change (finsuppToL2 W (Finsupp.single ρ 1) : W.Simplex → ℂ) τ = _
  rw [finsuppToL2_apply, Finsupp.single_apply]

private theorem deltaD_single_apply (ρ : W.Simplex) :
    ((deltaD W δ ⟨finsuppToL2 W (Finsupp.single ρ 1),
      finsupp_mem_deltaD_domain W δ (Finsupp.single ρ 1)⟩ : L2Form W) : W.Simplex → ℂ) =
      δ.toLinearMap (Finsupp.single ρ (1 : ℂ)) := by
  ext σ
  have hs := (energyPlus_lt_top_iff W δ _).mp (finsupp_mem_domPlusN W δ (Finsupp.single ρ 1))
  change toL2Form W (δ.toLinearMap ((finsuppToL2 W (Finsupp.single ρ 1) :
    L2Form W) : W.Simplex → ℂ)) hs σ = _
  rw [toL2Form_apply]
  have hfn : ((finsuppToL2 W (Finsupp.single ρ 1) : L2Form W) : W.Simplex → ℂ) =
      (Finsupp.single ρ (1 : ℂ) : W.Simplex → ℂ) := funext (finsuppToL2_apply W _)
  rw [hfn]

private theorem inner_basisVec_left (ρ : W.Simplex) (g : L2Form W) :
    ⟪basisVec W ρ, g⟫_ℂ = (W.weight ρ.1 : ℂ) * (g : W.Simplex → ℂ) ρ := by
  classical
  rw [inner_l2Form_eq_tsum, tsum_eq_single ρ]
  · simp [basisVec_apply]
  · intro τ hτ
    simp [basisVec_apply, Ne.symm hτ]

private theorem inner_left_basisVec (g : L2Form W) (ρ : W.Simplex) :
    ⟪g, basisVec W ρ⟫_ℂ = (W.weight ρ.1 : ℂ) * starRingEnd ℂ ((g : W.Simplex → ℂ) ρ) := by
  rw [← inner_conj_symm, inner_basisVec_left, map_mul, Complex.conj_ofReal]

private theorem inner_deltaN_basisVec (f : L2Form W) (ρ : W.Simplex) :
    ⟪f, deltaN W δ ⟨basisVec W ρ, finsupp_mem_domPlusN W δ _⟩⟫_ℂ =
      (W.weight ρ.1 : ℂ) * starRingEnd ℂ (boundary W δ (f : W.Simplex → ℂ) ρ) := by
  classical
  have hstokes := stokes_theorem W δ (l2Form_mem_boundaryDom W f) (Finsupp.single ρ 1)
  have hstokes_conj := congrArg (starRingEnd ℂ) hstokes
  have hlhs : starRingEnd ℂ (∑' τ : W.Simplex,
      (W.weight τ.1 : ℂ) * boundary W δ (f : W.Simplex → ℂ) τ *
        (Finsupp.single ρ (1 : ℂ)) τ) =
      (W.weight ρ.1 : ℂ) * starRingEnd ℂ (boundary W δ (f : W.Simplex → ℂ) ρ) := by
    rw [tsum_eq_single ρ]
    · simp [Complex.conj_ofReal]
    · intro τ hτ
      simp [Finsupp.single_eq_of_ne hτ]
  have hrhs : starRingEnd ℂ (∑' σ : W.Simplex,
      (W.weight σ.1 : ℂ) * (f : W.Simplex → ℂ) σ *
        δ.toLinearMap (Finsupp.single ρ (1 : ℂ)) σ) =
      ⟪f, deltaN W δ ⟨basisVec W ρ, finsupp_mem_domPlusN W δ _⟩⟫_ℂ := by
    rw [inner_l2Form_eq_tsum, Complex.conj_tsum]
    refine tsum_congr fun σ ↦ ?_
    have hδ_apply :
        ((deltaN W δ ⟨basisVec W ρ, finsupp_mem_domPlusN W δ _⟩ : L2Form W) : W.Simplex → ℂ) σ =
          δ.toLinearMap (Finsupp.single ρ (1 : ℂ)) σ := by
      have hs := (energyPlus_lt_top_iff W δ _).mp
        (finsupp_mem_domPlusN W δ (Finsupp.single ρ (1 : ℂ)))
      change toL2Form W (δ.toLinearMap ((finsuppToL2 W (Finsupp.single ρ 1) :
        L2Form W) : W.Simplex → ℂ)) hs σ = _
      rw [toL2Form_apply]
      have hfn : ((finsuppToL2 W (Finsupp.single ρ 1) : L2Form W) : W.Simplex → ℂ) =
          (Finsupp.single ρ (1 : ℂ) : W.Simplex → ℂ) :=
        funext (finsuppToL2_apply W _)
      rw [hfn]
    rw [hδ_apply, map_mul, map_mul, Complex.conj_ofReal]
    have hreal : starRingEnd ℂ (δ.toLinearMap (Finsupp.single ρ (1 : ℂ)) σ) =
        δ.toLinearMap (Finsupp.single ρ (1 : ℂ)) σ := by
      rw [δ.apply_eq_tsum, Complex.conj_tsum]
      refine tsum_congr fun τ ↦ ?_
      by_cases hτρ : τ = ρ
      · subst hτρ; simp [Complex.conj_ofReal]
      · simp [Finsupp.single_eq_of_ne hτρ]
    rw [hreal]
  exact hrhs.symm.trans (hstokes_conj.symm.trans hlhs)

private theorem inner_boundaryN_basisVec (f : L2Form W) (ρ : W.Simplex) :
    ⟪f, boundaryN W δ ⟨basisVec W ρ, finsupp_mem_domMinusN W δ _⟩⟫_ℂ =
      (W.weight ρ.1 : ℂ) * starRingEnd ℂ (δ.toLinearMap (f : W.Simplex → ℂ) ρ) := by
  classical
  rw [inner_l2Form_eq_tsum]
  have hb_apply :
      ((boundaryN W δ ⟨basisVec W ρ, finsupp_mem_domMinusN W δ _⟩ : L2Form W) :
        W.Simplex → ℂ) =
        boundary W δ (Finsupp.single ρ (1 : ℂ)) := by
    ext τ
    have hs := (energyMinus_lt_top_iff W δ _).mp
      (finsupp_mem_domMinusN W δ (Finsupp.single ρ (1 : ℂ)))
    change toL2Form W (boundary W δ ((finsuppToL2 W (Finsupp.single ρ 1) :
      L2Form W) : W.Simplex → ℂ)) hs τ = _
    rw [toL2Form_apply]
    have hfn : ((finsuppToL2 W (Finsupp.single ρ 1) : L2Form W) : W.Simplex → ℂ) =
        (Finsupp.single ρ (1 : ℂ) : W.Simplex → ℂ) :=
      funext (finsuppToL2_apply W _)
    rw [hfn]
  rw [hb_apply]
  have hterm : ∀ τ : W.Simplex,
      (W.weight τ.1 : ℂ) * starRingEnd ℂ ((f : W.Simplex → ℂ) τ) *
        boundary W δ (Finsupp.single ρ (1 : ℂ)) τ =
      (W.weight ρ.1 : ℂ) * (δ.sign τ ρ : ℂ) * starRingEnd ℂ ((f : W.Simplex → ℂ) τ) := by
    intro τ
    have hbτ : boundary W δ (Finsupp.single ρ (1 : ℂ)) τ =
        ((W.weight τ.1 : ℂ))⁻¹ * ((W.weight ρ.1 : ℂ) * (δ.sign τ ρ : ℂ)) := by
      rw [boundary_def]
      congr 1
      rw [tsum_eq_single ρ]
      · simp
      · intro σ hσ
        simp [Finsupp.single_eq_of_ne hσ]
    rw [hbτ]
    have hwτ : (W.weight τ.1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (W.weight_ne_zero τ)
    calc
      (W.weight τ.1 : ℂ) * starRingEnd ℂ ((f : W.Simplex → ℂ) τ) *
          (((W.weight τ.1 : ℂ))⁻¹ * ((W.weight ρ.1 : ℂ) * (δ.sign τ ρ : ℂ)))
        = ((W.weight τ.1 : ℂ) * ((W.weight τ.1 : ℂ))⁻¹) *
            ((W.weight ρ.1 : ℂ) * (δ.sign τ ρ : ℂ) * starRingEnd ℂ ((f : W.Simplex → ℂ) τ)) := by
          ring
      _ = (W.weight ρ.1 : ℂ) * (δ.sign τ ρ : ℂ) * starRingEnd ℂ ((f : W.Simplex → ℂ) τ) := by
          rw [mul_inv_cancel₀ hwτ, one_mul]
  simp_rw [hterm]
  rw [δ.apply_eq_tsum, Complex.conj_tsum, ← tsum_mul_left]
  refine tsum_congr fun τ ↦ ?_
  rw [map_mul, Complex.conj_ofReal]
  ring

/-- Formal adjointness `⟪δ_D η, f⟫ = ⟪η, ∂_N f⟫` on `D(δ_D) × D(∂_N)`. -/
theorem deltaD_isFormalAdjoint_boundaryN :
    (deltaD W δ).IsFormalAdjoint (boundaryN W δ) := by
  intro η f
  have hηD : η.1 ∈ domPlusD W δ := η.2.1
  rcases hηD with ⟨hηN, u, hu1, hu2⟩
  have hstep : ∀ n : ℕ,
      ⟪deltaN W δ ⟨finsuppToL2 W (u n), finsupp_mem_domPlusN W δ (u n)⟩, f.1⟫_ℂ =
      ⟪finsuppToL2 W (u n), boundaryN W δ f⟫_ℂ := by
    intro n
    let u_conj : W.Simplex →₀ ℂ := (u n).mapRange (starRingEnd ℂ) (map_zero _)
    have hstokes := stokes_theorem W δ (l2Form_mem_boundaryDom W f.1) u_conj
    have hδ_conj : ∀ σ : W.Simplex,
        δ.toLinearMap u_conj σ = starRingEnd ℂ (δ.toLinearMap (u n) σ) := by
      intro σ
      rw [δ.apply_eq_tsum, δ.apply_eq_tsum, Complex.conj_tsum]
      refine tsum_congr fun τ ↦ ?_
      simp [u_conj, map_mul, Complex.conj_ofReal]
    have hlhs : (∑' τ : W.Simplex,
        (W.weight τ.1 : ℂ) * boundary W δ (f.1 : W.Simplex → ℂ) τ * u_conj τ) =
        ⟪finsuppToL2 W (u n), boundaryN W δ f⟫_ℂ := by
      rw [inner_l2Form_eq_tsum]
      refine tsum_congr fun τ ↦ ?_
      have hb_apply : ((boundaryN W δ f : L2Form W) : W.Simplex → ℂ) τ =
          boundary W δ (f.1 : W.Simplex → ℂ) τ := by
        have hs := (energyMinus_lt_top_iff W δ _).mp f.2
        change toL2Form W (boundary W δ (f.1 : W.Simplex → ℂ)) hs τ = _
        rw [toL2Form_apply]
      have hu_apply : u_conj τ = starRingEnd ℂ ((finsuppToL2 W (u n) : L2Form W) τ) := by
        rw [finsuppToL2_apply]
        rfl
      rw [hu_apply, hb_apply]
      exact mul_right_comm _ _ _
    have hrhs : (∑' σ : W.Simplex,
        (W.weight σ.1 : ℂ) * (f.1 : W.Simplex → ℂ) σ * δ.toLinearMap u_conj σ) =
        ⟪deltaN W δ ⟨finsuppToL2 W (u n), finsupp_mem_domPlusN W δ (u n)⟩, f.1⟫_ℂ := by
      rw [inner_l2Form_eq_tsum]
      refine tsum_congr fun σ ↦ ?_
      have hδ_apply :
          ((deltaN W δ ⟨finsuppToL2 W (u n), finsupp_mem_domPlusN W δ (u n)⟩ : L2Form W) :
            W.Simplex → ℂ) σ = δ.toLinearMap (u n) σ := by
        have hs := (energyPlus_lt_top_iff W δ _).mp (finsupp_mem_domPlusN W δ (u n))
        change toL2Form W (δ.toLinearMap ((finsuppToL2 W (u n) : L2Form W) :
          W.Simplex → ℂ)) hs σ = _
        rw [toL2Form_apply]
        have hfn : ((finsuppToL2 W (u n) : L2Form W) : W.Simplex → ℂ) = (u n : W.Simplex → ℂ) :=
          funext (finsuppToL2_apply W _)
        rw [hfn]
      rw [hδ_apply, hδ_conj]
      exact mul_right_comm _ _ _
    exact hrhs.symm.trans (hstokes.symm.trans hlhs)
  have hlimL : Tendsto
      (fun n ↦ ⟪deltaN W δ ⟨finsuppToL2 W (u n), finsupp_mem_domPlusN W δ (u n)⟩, f.1⟫_ℂ)
      atTop (𝓝 ⟪deltaD W δ η, f.1⟫_ℂ) := by
    have hval : deltaD W δ η = deltaN W δ ⟨η.1, hηN⟩ := rfl
    rw [hval]
    exact hu2.inner tendsto_const_nhds
  have hlimR : Tendsto
      (fun n ↦ ⟪finsuppToL2 W (u n), boundaryN W δ f⟫_ℂ)
      atTop (𝓝 ⟪η.1, boundaryN W δ f⟫_ℂ) :=
    hu1.inner tendsto_const_nhds
  simp_rw [hstep] at hlimL
  exact tendsto_nhds_unique hlimL hlimR

/-- Density of `D(δ_D)` in `ℓ²(Σ, m)`. -/
theorem dense_domPlusD : Dense ((deltaD W δ).domain : Set (L2Form W)) := by
  rw [dense_iff_closure_eq, Set.eq_univ_iff_forall]
  intro x
  exact closure_mono (by rintro _ ⟨φ, rfl⟩; exact finsupp_mem_deltaD_domain W δ φ)
    (denseRange_finsuppToL2 W x)

/-- Density of `D(∂_N)` in `ℓ²(Σ, m)`. -/
theorem dense_domMinusN : Dense ((boundaryN W δ).domain : Set (L2Form W)) := by
  rw [dense_iff_closure_eq, Set.eq_univ_iff_forall]
  intro x
  exact closure_mono (by rintro _ ⟨φ, rfl⟩; exact finsupp_mem_domMinusN W δ φ)
    (denseRange_finsuppToL2 W x)

/-- `[BK, Lemma 3.7]`: `(deltaD W δ).adjoint = boundaryN W δ`. -/
theorem deltaD_adjoint_eq_boundaryN : (deltaD W δ).adjoint = boundaryN W δ := by
  classical
  refine le_antisymm ?_ ((deltaD_isFormalAdjoint_boundaryN W δ).le_adjoint (dense_domPlusD W δ))
  refine ⟨fun f hf ↦ ?_, fun x y hxy ↦ ?_⟩
  · let g : L2Form W := (deltaD W δ).adjoint ⟨f, hf⟩
    have hpt : ∀ ρ : W.Simplex, (g : W.Simplex → ℂ) ρ = boundary W δ (f : W.Simplex → ℂ) ρ := by
      intro ρ
      let e_ρ : (deltaD W δ).domain :=
        ⟨basisVec W ρ, finsupp_mem_deltaD_domain W δ (Finsupp.single ρ 1)⟩
      have hadj := congrArg (starRingEnd ℂ)
        ((deltaD W δ).adjoint_isFormalAdjoint (dense_domPlusD W δ) ⟨f, hf⟩ e_ρ)
      have hlhs : starRingEnd ℂ ⟪(deltaD W δ).adjoint ⟨f, hf⟩, e_ρ.1⟫_ℂ =
          (W.weight ρ.1 : ℂ) * (g : W.Simplex → ℂ) ρ := by
        change starRingEnd ℂ ⟪g, basisVec W ρ⟫_ℂ = _
        rw [inner_left_basisVec, map_mul, Complex.conj_ofReal, starRingEnd_self_apply]
      have hrhs : starRingEnd ℂ ⟪f, deltaD W δ e_ρ⟫_ℂ =
          (W.weight ρ.1 : ℂ) * boundary W δ (f : W.Simplex → ℂ) ρ := by
        have hval : deltaD W δ e_ρ =
            deltaN W δ ⟨basisVec W ρ, finsupp_mem_domPlusN W δ (Finsupp.single ρ 1)⟩ := rfl
        rw [hval, inner_deltaN_basisVec, map_mul, Complex.conj_ofReal, starRingEnd_self_apply]
      exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (W.weight_ne_zero ρ))
        (hlhs.symm.trans (hadj.trans hrhs))
    change energyMinus W δ (f : W.Simplex → ℂ) < ⊤
    rw [energyMinus_lt_top_iff]
    exact (summable_l2Form W g).congr fun ρ ↦ by rw [hpt ρ]
  · rw [lpForm_ext_iff]
    intro ρ
    let e_ρ : (deltaD W δ).domain :=
      ⟨basisVec W ρ, finsupp_mem_deltaD_domain W δ (Finsupp.single ρ 1)⟩
    have hadj := congrArg (starRingEnd ℂ)
      ((deltaD W δ).adjoint_isFormalAdjoint (dense_domPlusD W δ) x e_ρ)
    have hlhs : starRingEnd ℂ ⟪(deltaD W δ).adjoint x, e_ρ.1⟫_ℂ =
        (W.weight ρ.1 : ℂ) * (((deltaD W δ).adjoint x : L2Form W) : W.Simplex → ℂ) ρ := by
      rw [inner_left_basisVec, map_mul, Complex.conj_ofReal, starRingEnd_self_apply]
    have hrhs : starRingEnd ℂ ⟪x.1, deltaD W δ e_ρ⟫_ℂ =
        (W.weight ρ.1 : ℂ) * ((boundaryN W δ y : L2Form W) : W.Simplex → ℂ) ρ := by
      have hval : deltaD W δ e_ρ =
          deltaN W δ ⟨basisVec W ρ, finsupp_mem_domPlusN W δ (Finsupp.single ρ 1)⟩ := rfl
      have hb_apply : ((boundaryN W δ y : L2Form W) : W.Simplex → ℂ) ρ =
          boundary W δ (x.1 : W.Simplex → ℂ) ρ := by
        have hs := (energyMinus_lt_top_iff W δ _).mp y.2
        change toL2Form W (boundary W δ (y.1 : W.Simplex → ℂ)) hs ρ = _
        rw [toL2Form_apply, hxy]
      rw [hval, inner_deltaN_basisVec, map_mul, Complex.conj_ofReal, starRingEnd_self_apply,
        hb_apply]
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (W.weight_ne_zero ρ))
      (hlhs.symm.trans (hadj.trans hrhs))

/-- `[BK, Lemma 3.7]`: `(boundaryN W δ).adjoint = deltaD W δ`. -/
theorem boundaryN_adjoint_eq_deltaD : (boundaryN W δ).adjoint = deltaD W δ := by
  classical
  have hle : deltaD W δ ≤ (boundaryN W δ).adjoint :=
    (deltaD_isFormalAdjoint_boundaryN W δ).symm.le_adjoint (dense_domMinusN W δ)
  refine le_antisymm ?_ hle
  have hpt_all : ∀ (η : L2Form W) (hη : η ∈ (boundaryN W δ).adjoint.domain) (ρ : W.Simplex),
      (((boundaryN W δ).adjoint ⟨η, hη⟩ : L2Form W) : W.Simplex → ℂ) ρ =
        δ.toLinearMap (η : W.Simplex → ℂ) ρ := by
    intro η hη ρ
    let e_ρ : (boundaryN W δ).domain :=
      ⟨basisVec W ρ, finsupp_mem_domMinusN W δ (Finsupp.single ρ 1)⟩
    have hadj := congrArg (starRingEnd ℂ)
      ((boundaryN W δ).adjoint_isFormalAdjoint (dense_domMinusN W δ) ⟨η, hη⟩ e_ρ)
    have hlhs : starRingEnd ℂ ⟪(boundaryN W δ).adjoint ⟨η, hη⟩, e_ρ.1⟫_ℂ =
        (W.weight ρ.1 : ℂ) * (((boundaryN W δ).adjoint ⟨η, hη⟩ : L2Form W) : W.Simplex → ℂ) ρ := by
      rw [inner_left_basisVec, map_mul, Complex.conj_ofReal, starRingEnd_self_apply]
    have hrhs : starRingEnd ℂ ⟪η, boundaryN W δ e_ρ⟫_ℂ =
        (W.weight ρ.1 : ℂ) * δ.toLinearMap (η : W.Simplex → ℂ) ρ := by
      rw [inner_boundaryN_basisVec, map_mul, Complex.conj_ofReal, starRingEnd_self_apply]
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (W.weight_ne_zero ρ))
      (hlhs.symm.trans (hadj.trans hrhs))
  have hmem_dom : (boundaryN W δ).adjoint.domain ≤ (deltaD W δ).domain := by
    intro η hη
    let h_adj : L2Form W := (boundaryN W δ).adjoint ⟨η, hη⟩
    have hηN : η ∈ domPlusN W δ := by
      change energyPlus W δ (η : W.Simplex → ℂ) < ⊤
      rw [energyPlus_lt_top_iff]
      exact (summable_l2Form W h_adj).congr fun ρ ↦ by rw [hpt_all η hη ρ]
    have hadj_eq : deltaN W δ ⟨η, hηN⟩ = h_adj := by
      rw [lpForm_ext_iff]
      intro ρ
      have hs := (energyPlus_lt_top_iff W δ _).mp hηN
      change toL2Form W (δ.toLinearMap (η : W.Simplex → ℂ)) hs ρ = _
      rw [toL2Form_apply, ← hpt_all η hη ρ]
    let mkPair : (W.Simplex →₀ ℂ) → WithLp 2 (L2Form W × L2Form W) := fun φ ↦
      WithLp.toLp 2 (finsuppToL2 W φ, deltaN W δ ⟨finsuppToL2 W φ, finsupp_mem_domPlusN W δ φ⟩)
    let S_D : Set (WithLp 2 (L2Form W × L2Form W)) := Set.range mkPair
    let G_D : Submodule ℂ (WithLp 2 (L2Form W × L2Form W)) := Submodule.span ℂ S_D
    have hG_D_eq : ∀ p ∈ G_D, p ∈ S_D := by
      intro p hp
      induction hp using Submodule.span_induction with
      | mem x hx => exact hx
      | zero =>
        refine ⟨0, ?_⟩
        apply WithLp.ofLp_injective
        refine Prod.ext (by simp [mkPair]) ?_
        have h0 : deltaN W δ ⟨0, zero_mem _⟩ = 0 := (deltaN W δ).map_zero
        simp [mkPair, h0]
      | add x y _ _ ihx ihy =>
        rcases ihx with ⟨φ₁, rfl⟩
        rcases ihy with ⟨φ₂, rfl⟩
        refine ⟨φ₁ + φ₂, ?_⟩
        apply WithLp.ofLp_injective
        refine Prod.ext (by simp [mkPair]) ?_
        have hsub : (⟨finsuppToL2 W (φ₁ + φ₂), finsupp_mem_domPlusN W δ (φ₁ + φ₂)⟩ :
              (deltaN W δ).domain) =
              ⟨finsuppToL2 W φ₁, finsupp_mem_domPlusN W δ φ₁⟩ +
              ⟨finsuppToL2 W φ₂, finsupp_mem_domPlusN W δ φ₂⟩ := by ext; simp
        change deltaN W δ ⟨finsuppToL2 W (φ₁ + φ₂), finsupp_mem_domPlusN W δ (φ₁ + φ₂)⟩ =
          deltaN W δ ⟨finsuppToL2 W φ₁, finsupp_mem_domPlusN W δ φ₁⟩ +
          deltaN W δ ⟨finsuppToL2 W φ₂, finsupp_mem_domPlusN W δ φ₂⟩
        rw [hsub, LinearPMap.map_add]
      | smul c x _ ihx =>
        rcases ihx with ⟨φ, rfl⟩
        refine ⟨c • φ, ?_⟩
        apply WithLp.ofLp_injective
        refine Prod.ext (by simp [mkPair]) ?_
        have hsub : (⟨finsuppToL2 W (c • φ), finsupp_mem_domPlusN W δ (c • φ)⟩ :
              (deltaN W δ).domain) =
              c • ⟨finsuppToL2 W φ, finsupp_mem_domPlusN W δ φ⟩ := by ext; simp
        change deltaN W δ ⟨finsuppToL2 W (c • φ), finsupp_mem_domPlusN W δ (c • φ)⟩ =
          c • deltaN W δ ⟨finsuppToL2 W φ, finsupp_mem_domPlusN W δ φ⟩
        rw [hsub, LinearPMap.map_smul]
    have horth : WithLp.toLp 2 (η, h_adj) ∈ G_Dᗮᗮ := by
      rw [Submodule.mem_orthogonal']
      intro uv huv
      let u : L2Form W := uv.ofLp.1
      let v : L2Form W := uv.ofLp.2
      have hpair : ∀ ρ : W.Simplex,
          ⟪u, basisVec W ρ⟫_ℂ +
            ⟪v, deltaN W δ ⟨basisVec W ρ,
              finsupp_mem_domPlusN W δ (Finsupp.single ρ 1)⟩⟫_ℂ = 0 := by
        intro ρ
        have hmemG : mkPair (Finsupp.single ρ 1) ∈ G_D :=
          Submodule.subset_span ⟨Finsupp.single ρ 1, rfl⟩
        have h0 := congrArg (starRingEnd ℂ) (huv _ hmemG)
        rw [WithLp.prod_inner_apply] at h0
        simp only [map_add, map_zero, inner_conj_symm] at h0
        exact h0
      have hv_eq_u : ∀ ρ : W.Simplex,
          boundary W δ (v : W.Simplex → ℂ) ρ = -((u : W.Simplex → ℂ) ρ) := by
        intro ρ
        have h0 := hpair ρ
        rw [inner_left_basisVec, inner_deltaN_basisVec, ← mul_add, ← map_add] at h0
        have hw : (W.weight ρ.1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (W.weight_ne_zero ρ)
        have hsum_conj : starRingEnd ℂ ((u : W.Simplex → ℂ) ρ +
            boundary W δ (v : W.Simplex → ℂ) ρ) = 0 :=
          mul_left_cancel₀ hw (h0.trans (mul_zero _).symm)
        have hsum : (u : W.Simplex → ℂ) ρ + boundary W δ (v : W.Simplex → ℂ) ρ = 0 := by
          have h := congrArg (starRingEnd ℂ) hsum_conj
          simpa only [map_zero, starRingEnd_self_apply] using h
        exact eq_neg_of_add_eq_zero_right hsum
      have hvM : v ∈ domMinusN W δ := by
        change energyMinus W δ (v : W.Simplex → ℂ) < ⊤
        rw [energyMinus_lt_top_iff]
        exact (summable_l2Form W u).congr fun ρ ↦ by rw [hv_eq_u ρ, norm_neg]
      have hbv : boundaryN W δ ⟨v, hvM⟩ = (-1 : ℂ) • u := by
        rw [lpForm_ext_iff]
        intro ρ
        have hs := (energyMinus_lt_top_iff W δ _).mp hvM
        change toL2Form W (boundary W δ (v : W.Simplex → ℂ)) hs ρ = _
        rw [toL2Form_apply, hv_eq_u ρ, lpForm_smul_apply]
        ring
      rw [WithLp.prod_inner_apply]
      have hadj_v := (boundaryN W δ).adjoint_isFormalAdjoint (dense_domMinusN W δ) ⟨η, hη⟩ ⟨v, hvM⟩
      have hadj_v' : ⟪h_adj, v⟫_ℂ = ⟪η, boundaryN W δ ⟨v, hvM⟩⟫_ℂ := hadj_v
      change ⟪η, u⟫_ℂ + ⟪h_adj, v⟫_ℂ = 0
      rw [hadj_v', hbv, inner_smul_right]
      ring
    rw [Submodule.orthogonal_orthogonal_eq_closure] at horth
    rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe, Metric.mem_closure_iff] at horth
    have hex_seq : ∀ n : ℕ, ∃ φ : W.Simplex →₀ ℂ,
        dist (WithLp.toLp 2 (η, h_adj)) (mkPair φ) < 1 / (n + 1 : ℝ) := by
      intro n
      obtain ⟨p, hpG, hdist⟩ := horth (1 / (n + 1 : ℝ)) (by positivity)
      obtain ⟨φ, rfl⟩ := hG_D_eq p hpG
      exact ⟨φ, hdist⟩
    choose φ hφ_dist using hex_seq
    refine ⟨⟨hηN, φ, ?_, ?_⟩, hηN⟩
    · rw [tendsto_iff_dist_tendsto_zero]
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)) (fun _ ↦ dist_nonneg) fun n ↦ ?_
      have h1 : dist (finsuppToL2 W (φ n)) η ≤
          dist (WithLp.toLp 2 (η, h_adj)) (mkPair (φ n)) := by
        rw [dist_comm, dist_eq_norm, dist_eq_norm]
        exact WithLp.norm_fst_le (x := WithLp.toLp 2 (η, h_adj) - mkPair (φ n))
      exact h1.trans (hφ_dist n).le
    · rw [hadj_eq, tendsto_iff_dist_tendsto_zero]
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)) (fun _ ↦ dist_nonneg) fun n ↦ ?_
      have h2 : dist (deltaN W δ ⟨finsuppToL2 W (φ n), finsupp_mem_domPlusN W δ (φ n)⟩) h_adj ≤
          dist (WithLp.toLp 2 (η, h_adj)) (mkPair (φ n)) := by
        rw [dist_comm, dist_eq_norm, dist_eq_norm]
        exact WithLp.norm_snd_le (x := WithLp.toLp 2 (η, h_adj) - mkPair (φ n))
      exact h2.trans (hφ_dist n).le
  refine ⟨hmem_dom, fun x y hxy ↦ ?_⟩
  rw [lpForm_ext_iff]
  intro ρ
  have hxD : x.1 ∈ (deltaD W δ).domain := hxy ▸ y.2
  have hxN : x.1 ∈ (deltaN W δ).domain := hxD.2
  have hsub : y = ⟨x.1, hxD⟩ := Subtype.ext hxy.symm
  have hval : deltaD W δ y = deltaN W δ ⟨x.1, hxN⟩ := by
    rw [hsub]; rfl
  rw [hpt_all x.1 x.2 ρ, hval]
  have hs := (energyPlus_lt_top_iff W δ _).mp hxN
  have hval2 : ((deltaN W δ ⟨x.1, hxN⟩ : L2Form W) : W.Simplex → ℂ) ρ =
      toL2Form W (δ.toLinearMap (x.1 : W.Simplex → ℂ)) hs ρ := rfl
  rw [hval2, toL2Form_apply]

/-- An ideal boundary condition on `(Σ, m)` (Section 5.2 of Bartmann–Keller): a closed restriction
`δ_D ⊆ δ_I ⊆ δ_N` satisfying `range(δ_I) ⊆ D(δ_I)`. -/
def IsIdealBoundaryCondition (deltaI : L2Form W →ₗ.[ℂ] L2Form W) : Prop :=
  deltaD W δ ≤ deltaI ∧ deltaI ≤ deltaN W δ ∧ deltaI.IsClosed ∧
    ∀ x : deltaI.domain, deltaI x ∈ deltaI.domain

/-- **Theorem 5.2**: `δ_D` is an ideal boundary condition if and only if
`∂ ∂_N = 0` on `D(∂_N)`. -/
theorem isIdealBoundaryCondition_deltaD_iff :
    IsIdealBoundaryCondition W δ (deltaD W δ) ↔
      ∀ f : domMinusN W δ,
        boundary W δ ((boundaryN W δ f : L2Form W) : W.Simplex → ℂ) = 0 := by
  classical
  have hclosed : (deltaD W δ).IsClosed := by
    rw [← boundaryN_adjoint_eq_deltaD W δ]
    exact (boundaryN W δ).adjoint_isClosed (dense_domMinusN W δ)
  constructor
  · rintro ⟨_, _, _, hrange⟩ f
    let f' : (boundaryN W δ).domain := ⟨f.1, f.2⟩
    have hf_eq : boundaryN W δ f = boundaryN W δ f' := rfl
    rw [hf_eq]
    ext ρ
    let e_ρ : (deltaD W δ).domain :=
      ⟨basisVec W ρ, finsupp_mem_deltaD_domain W δ (Finsupp.single ρ 1)⟩
    have hde_mem : deltaD W δ e_ρ ∈ (deltaD W δ).domain := hrange e_ρ
    have hde_memN : deltaD W δ e_ρ ∈ (deltaN W δ).domain := hde_mem.2
    have hadj := (deltaD W δ).adjoint_isFormalAdjoint (dense_domPlusD W δ)
      ⟨f'.1, by rw [deltaD_adjoint_eq_boundaryN]; exact f'.2⟩
      ⟨deltaD W δ e_ρ, hde_mem⟩
    have hadj_val : (deltaD W δ).adjoint ⟨f'.1,
        by rw [deltaD_adjoint_eq_boundaryN]; exact f'.2⟩ =
        boundaryN W δ f' :=
      (le_of_eq (deltaD_adjoint_eq_boundaryN W δ)).2 rfl
    rw [hadj_val] at hadj
    have hdd0 : deltaD W δ ⟨deltaD W δ e_ρ, hde_mem⟩ = 0 := by
      rw [lpForm_ext_iff]
      intro τ
      have hval2 : (deltaD W δ e_ρ : W.Simplex → ℂ) =
          δ.toLinearMap (Finsupp.single ρ (1 : ℂ)) :=
        deltaD_single_apply W δ ρ
      have hs :=
        (energyPlus_lt_top_iff W δ ((deltaD W δ e_ρ : L2Form W) : W.Simplex → ℂ)).mp hde_memN
      have hval1 : ((deltaD W δ ⟨deltaD W δ e_ρ, hde_mem⟩ : L2Form W) : W.Simplex → ℂ) τ =
          toL2Form W (δ.toLinearMap (deltaD W δ e_ρ : W.Simplex → ℂ)) hs τ := rfl
      rw [hval1, toL2Form_apply, hval2, lpForm_zero_apply]
      exact congrFun (δ.comp_eq_zero _) τ
    rw [hdd0, inner_zero_right] at hadj
    have hlhs : ⟪boundaryN W δ f', deltaD W δ e_ρ⟫_ℂ =
        (W.weight ρ.1 : ℂ) *
          starRingEnd ℂ (boundary W δ ((boundaryN W δ f' : L2Form W) : W.Simplex → ℂ) ρ) := by
      have hval_e : deltaD W δ e_ρ =
          deltaN W δ ⟨basisVec W ρ, finsupp_mem_domPlusN W δ (Finsupp.single ρ 1)⟩ := rfl
      rw [hval_e, inner_deltaN_basisVec]
    have hadj' : ⟪boundaryN W δ f', deltaD W δ e_ρ⟫_ℂ = 0 := hadj
    rw [hlhs] at hadj'
    have hconj0 : starRingEnd ℂ
        (boundary W δ ((boundaryN W δ f' : L2Form W) : W.Simplex → ℂ) ρ) = 0 :=
      mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (W.weight_ne_zero ρ))
        (hadj'.trans (mul_zero _).symm)
    have h := congrArg (starRingEnd ℂ) hconj0
    rw [map_zero, starRingEnd_self_apply] at h
    exact h
  · intro hbb
    refine ⟨le_rfl, (deltaN W δ).domRestrict_le, hclosed, fun η ↦ ?_⟩
    have hmem_adj : deltaD W δ η ∈ (boundaryN W δ).adjoint.domain := by
      refine LinearPMap.mem_adjoint_domain_of_exists _ ⟨0, fun f ↦ ?_⟩
      rw [inner_zero_left]
      symm
      have hf_dom : boundaryN W δ f ∈ domMinusN W δ := by
        change energyMinus W δ ((boundaryN W δ f : L2Form W) : W.Simplex → ℂ) < ⊤
        rw [energyMinus_lt_top_iff, hbb f]
        simp
      have hbf0 : boundaryN W δ ⟨boundaryN W δ f, hf_dom⟩ = 0 := by
        rw [lpForm_ext_iff]
        intro τ
        have hs :=
          (energyMinus_lt_top_iff W δ ((boundaryN W δ f : L2Form W) : W.Simplex → ℂ)).mp hf_dom
        have hval : ((boundaryN W δ ⟨boundaryN W δ f, hf_dom⟩ : L2Form W) : W.Simplex → ℂ) τ =
            toL2Form W (boundary W δ ((boundaryN W δ f : L2Form W) : W.Simplex → ℂ)) hs τ := rfl
        rw [hval, toL2Form_apply, hbb f, Pi.zero_apply, lpForm_zero_apply]
      have hadj := (deltaD_isFormalAdjoint_boundaryN W δ) η ⟨boundaryN W δ f, hf_dom⟩
      rw [hadj, hbf0, inner_zero_right]
    exact (le_of_eq (boundaryN_adjoint_eq_deltaD W δ)).1 hmem_adj

/-- Second statement of **Theorem 5.2**: if for all `ρ ∈ Σ`, all connected components of `b_ρ`
over `lk(ρ)` are recurrent, then `δ_D` is an ideal boundary condition. -/
theorem isIdealBoundaryCondition_deltaD_of_link_recurrent [DecidableEq X]
    (hrec : ∀ (ρ : W.Simplex) (C : Set (LinkVertex W ρ)),
      (linkGraph W ρ).IsConnectedComponent C → (linkGraph W ρ).IsRecurrentComponent C) :
    IsIdealBoundaryCondition W δ (deltaD W δ) := by
  rw [isIdealBoundaryCondition_deltaD_iff]
  intro f
  ext ρ
  have hb_eq : ((boundaryN W δ f : L2Form W) : W.Simplex → ℂ) =
      boundary W δ ((f.1 : L2Form W) : W.Simplex → ℂ) := by
    ext τ
    have hs := (energyMinus_lt_top_iff W δ _).mp f.2
    change toL2Form W (boundary W δ ((f.1 : L2Form W) : W.Simplex → ℂ)) hs τ = _
    rw [toL2Form_apply]
  have hf_dd : ((f.1 : L2Form W) : W.Simplex → ℂ) ∈ doubleBoundaryDom W δ := by
    refine ⟨l2Form_mem_boundaryDom W f.1, ?_⟩
    rw [← hb_eq]
    exact l2Form_mem_boundaryDom W (boundaryN W δ f)
  rw [hb_eq]
  exact (boundary_double_eq_zero_iff_link_recurrent W δ ρ).mpr (hrec ρ) f.1 hf_dd

/-- Domain of the Hodge Laplacian `Δ = δ_D ∂_N + ∂_N δ_D` from Corollary 5.3. -/
def domHodgeLaplacianOp : Submodule ℂ (L2Form W) where
  carrier := {x | ∃ (hxM : x ∈ (boundaryN W δ).domain) (hxP : x ∈ (deltaD W δ).domain),
    boundaryN W δ ⟨x, hxM⟩ ∈ (deltaD W δ).domain ∧ deltaD W δ ⟨x, hxP⟩ ∈ (boundaryN W δ).domain}
  zero_mem' := ⟨zero_mem _, zero_mem _,
    by
      have h0 : boundaryN W δ ⟨0, zero_mem _⟩ = 0 := (boundaryN W δ).map_zero
      rw [h0]; exact zero_mem _,
    by
      have h0 : deltaD W δ ⟨0, zero_mem _⟩ = 0 := (deltaD W δ).map_zero
      rw [h0]; exact zero_mem _⟩
  add_mem' {x y} hx hy := by
    rcases hx with ⟨hxM, hxP, hxMP, hxPM⟩
    rcases hy with ⟨hyM, hyP, hyMP, hyPM⟩
    refine ⟨add_mem hxM hyM, add_mem hxP hyP, ?_, ?_⟩
    · have hsub : (⟨x + y, add_mem hxM hyM⟩ : (boundaryN W δ).domain) =
          ⟨x, hxM⟩ + ⟨y, hyM⟩ := Subtype.ext rfl
      rw [hsub, LinearPMap.map_add]
      exact add_mem hxMP hyMP
    · have hsub : (⟨x + y, add_mem hxP hyP⟩ : (deltaD W δ).domain) =
          ⟨x, hxP⟩ + ⟨y, hyP⟩ := Subtype.ext rfl
      rw [hsub, LinearPMap.map_add]
      exact add_mem hxPM hyPM
  smul_mem' c {x} hx := by
    rcases hx with ⟨hxM, hxP, hxMP, hxPM⟩
    refine ⟨Submodule.smul_mem _ c hxM, Submodule.smul_mem _ c hxP, ?_, ?_⟩
    · have hsub : (⟨c • x, Submodule.smul_mem _ c hxM⟩ : (boundaryN W δ).domain) =
          c • ⟨x, hxM⟩ := Subtype.ext rfl
      rw [hsub, LinearPMap.map_smul]
      exact Submodule.smul_mem _ c hxMP
    · have hsub : (⟨c • x, Submodule.smul_mem _ c hxP⟩ : (deltaD W δ).domain) =
          c • ⟨x, hxP⟩ := Subtype.ext rfl
      rw [hsub, LinearPMap.map_smul]
      exact Submodule.smul_mem _ c hxPM

private theorem domHodgeLaplacianOpSpec {x : L2Form W} (hx : x ∈ domHodgeLaplacianOp W δ) :
    ∃ (hxM : x ∈ (boundaryN W δ).domain) (hxP : x ∈ (deltaD W δ).domain),
      boundaryN W δ ⟨x, hxM⟩ ∈ (deltaD W δ).domain ∧
      deltaD W δ ⟨x, hxP⟩ ∈ (boundaryN W δ).domain := hx

theorem domHodgeLaplacianOpMemB {x : L2Form W} (hx : x ∈ domHodgeLaplacianOp W δ) :
    x ∈ (boundaryN W δ).domain :=
  (domHodgeLaplacianOpSpec W δ hx).choose

theorem domHodgeLaplacianOpMemD {x : L2Form W} (hx : x ∈ domHodgeLaplacianOp W δ) :
    x ∈ (deltaD W δ).domain :=
  (domHodgeLaplacianOpSpec W δ hx).choose_spec.choose

theorem domHodgeLaplacianOpMemBD {x : L2Form W} (hx : x ∈ domHodgeLaplacianOp W δ) :
    boundaryN W δ ⟨x, domHodgeLaplacianOpMemB W δ hx⟩ ∈ (deltaD W δ).domain :=
  (domHodgeLaplacianOpSpec W δ hx).choose_spec.choose_spec.1

theorem domHodgeLaplacianOpMemDB {x : L2Form W} (hx : x ∈ domHodgeLaplacianOp W δ) :
    deltaD W δ ⟨x, domHodgeLaplacianOpMemD W δ hx⟩ ∈ (boundaryN W δ).domain :=
  (domHodgeLaplacianOpSpec W δ hx).choose_spec.choose_spec.2

/-- The Hodge Laplacian `Δ = δ_D ∂_N + ∂_N δ_D` from Corollary 5.3. -/
def hodgeLaplacianOp : L2Form W →ₗ.[ℂ] L2Form W where
  domain := domHodgeLaplacianOp W δ
  toFun :=
    { toFun := fun x ↦
        deltaD W δ ⟨boundaryN W δ ⟨x.1, domHodgeLaplacianOpMemB W δ x.2⟩,
          domHodgeLaplacianOpMemBD W δ x.2⟩ +
        boundaryN W δ ⟨deltaD W δ ⟨x.1, domHodgeLaplacianOpMemD W δ x.2⟩,
          domHodgeLaplacianOpMemDB W δ x.2⟩
      map_add' := fun x y ↦ by
        have h1 : deltaD W δ ⟨boundaryN W δ ⟨(x + y).1, domHodgeLaplacianOpMemB W δ (x + y).2⟩,
            domHodgeLaplacianOpMemBD W δ (x + y).2⟩ =
            deltaD W δ ⟨boundaryN W δ ⟨x.1, domHodgeLaplacianOpMemB W δ x.2⟩,
              domHodgeLaplacianOpMemBD W δ x.2⟩ +
            deltaD W δ ⟨boundaryN W δ ⟨y.1, domHodgeLaplacianOpMemB W δ y.2⟩,
              domHodgeLaplacianOpMemBD W δ y.2⟩ := by
          have hb : boundaryN W δ ⟨(x + y).1, domHodgeLaplacianOpMemB W δ (x + y).2⟩ =
              boundaryN W δ ⟨x.1, domHodgeLaplacianOpMemB W δ x.2⟩ +
              boundaryN W δ ⟨y.1, domHodgeLaplacianOpMemB W δ y.2⟩ := by
            have hs : (⟨(x + y).1, domHodgeLaplacianOpMemB W δ (x + y).2⟩ :
                (boundaryN W δ).domain) =
                ⟨x.1, domHodgeLaplacianOpMemB W δ x.2⟩ +
                ⟨y.1, domHodgeLaplacianOpMemB W δ y.2⟩ := Subtype.ext rfl
            rw [hs, LinearPMap.map_add]
          have hd : (⟨boundaryN W δ ⟨(x + y).1, domHodgeLaplacianOpMemB W δ (x + y).2⟩,
              domHodgeLaplacianOpMemBD W δ (x + y).2⟩ : (deltaD W δ).domain) =
              ⟨boundaryN W δ ⟨x.1, domHodgeLaplacianOpMemB W δ x.2⟩,
                domHodgeLaplacianOpMemBD W δ x.2⟩ +
              ⟨boundaryN W δ ⟨y.1, domHodgeLaplacianOpMemB W δ y.2⟩,
                domHodgeLaplacianOpMemBD W δ y.2⟩ :=
            Subtype.ext hb
          rw [hd, LinearPMap.map_add]
        have h2 : boundaryN W δ ⟨deltaD W δ ⟨(x + y).1, domHodgeLaplacianOpMemD W δ (x + y).2⟩,
            domHodgeLaplacianOpMemDB W δ (x + y).2⟩ =
            boundaryN W δ ⟨deltaD W δ ⟨x.1, domHodgeLaplacianOpMemD W δ x.2⟩,
              domHodgeLaplacianOpMemDB W δ x.2⟩ +
            boundaryN W δ ⟨deltaD W δ ⟨y.1, domHodgeLaplacianOpMemD W δ y.2⟩,
              domHodgeLaplacianOpMemDB W δ y.2⟩ := by
          have hd : deltaD W δ ⟨(x + y).1, domHodgeLaplacianOpMemD W δ (x + y).2⟩ =
              deltaD W δ ⟨x.1, domHodgeLaplacianOpMemD W δ x.2⟩ +
              deltaD W δ ⟨y.1, domHodgeLaplacianOpMemD W δ y.2⟩ := by
            have hs : (⟨(x + y).1, domHodgeLaplacianOpMemD W δ (x + y).2⟩ :
                (deltaD W δ).domain) =
                ⟨x.1, domHodgeLaplacianOpMemD W δ x.2⟩ +
                ⟨y.1, domHodgeLaplacianOpMemD W δ y.2⟩ := Subtype.ext rfl
            rw [hs, LinearPMap.map_add]
          have hb : (⟨deltaD W δ ⟨(x + y).1, domHodgeLaplacianOpMemD W δ (x + y).2⟩,
              domHodgeLaplacianOpMemDB W δ (x + y).2⟩ : (boundaryN W δ).domain) =
              ⟨deltaD W δ ⟨x.1, domHodgeLaplacianOpMemD W δ x.2⟩,
                domHodgeLaplacianOpMemDB W δ x.2⟩ +
              ⟨deltaD W δ ⟨y.1, domHodgeLaplacianOpMemD W δ y.2⟩,
                domHodgeLaplacianOpMemDB W δ y.2⟩ :=
            Subtype.ext hd
          rw [hb, LinearPMap.map_add]
        rw [h1, h2]
        abel
      map_smul' := fun c x ↦ by
        simp only [RingHom.id_apply]
        have h1 : deltaD W δ ⟨boundaryN W δ ⟨(c • x).1, domHodgeLaplacianOpMemB W δ (c • x).2⟩,
            domHodgeLaplacianOpMemBD W δ (c • x).2⟩ =
            c • deltaD W δ ⟨boundaryN W δ ⟨x.1, domHodgeLaplacianOpMemB W δ x.2⟩,
              domHodgeLaplacianOpMemBD W δ x.2⟩ := by
          have hb : boundaryN W δ ⟨(c • x).1, domHodgeLaplacianOpMemB W δ (c • x).2⟩ =
              c • boundaryN W δ ⟨x.1, domHodgeLaplacianOpMemB W δ x.2⟩ := by
            have hs : (⟨(c • x).1, domHodgeLaplacianOpMemB W δ (c • x).2⟩ :
                (boundaryN W δ).domain) =
                c • ⟨x.1, domHodgeLaplacianOpMemB W δ x.2⟩ := Subtype.ext rfl
            rw [hs, LinearPMap.map_smul]
          have hd : (⟨boundaryN W δ ⟨(c • x).1, domHodgeLaplacianOpMemB W δ (c • x).2⟩,
              domHodgeLaplacianOpMemBD W δ (c • x).2⟩ : (deltaD W δ).domain) =
              c • ⟨boundaryN W δ ⟨x.1, domHodgeLaplacianOpMemB W δ x.2⟩,
                domHodgeLaplacianOpMemBD W δ x.2⟩ :=
            Subtype.ext hb
          rw [hd, LinearPMap.map_smul]
        have h2 : boundaryN W δ ⟨deltaD W δ ⟨(c • x).1, domHodgeLaplacianOpMemD W δ (c • x).2⟩,
            domHodgeLaplacianOpMemDB W δ (c • x).2⟩ =
            c • boundaryN W δ ⟨deltaD W δ ⟨x.1, domHodgeLaplacianOpMemD W δ x.2⟩,
              domHodgeLaplacianOpMemDB W δ x.2⟩ := by
          have hd : deltaD W δ ⟨(c • x).1, domHodgeLaplacianOpMemD W δ (c • x).2⟩ =
              c • deltaD W δ ⟨x.1, domHodgeLaplacianOpMemD W δ x.2⟩ := by
            have hs : (⟨(c • x).1, domHodgeLaplacianOpMemD W δ (c • x).2⟩ :
                (deltaD W δ).domain) =
                c • ⟨x.1, domHodgeLaplacianOpMemD W δ x.2⟩ := Subtype.ext rfl
            rw [hs, LinearPMap.map_smul]
          have hb : (⟨deltaD W δ ⟨(c • x).1, domHodgeLaplacianOpMemD W δ (c • x).2⟩,
              domHodgeLaplacianOpMemDB W δ (c • x).2⟩ : (boundaryN W δ).domain) =
              c • ⟨deltaD W δ ⟨x.1, domHodgeLaplacianOpMemD W δ x.2⟩,
                domHodgeLaplacianOpMemDB W δ x.2⟩ :=
            Subtype.ext hd
          rw [hb, LinearPMap.map_smul]
        rw [h1, h2, smul_add] }

/-- Harmonic forms `ker Δ` in `ℓ²(Σ, m)`. -/
def harmonicForms : Submodule ℂ (L2Form W) :=
  (LinearMap.ker (hodgeLaplacianOp W δ).toFun).map (hodgeLaplacianOp W δ).domain.subtype

/-- Closure `\overline{range(δ_D)}` in `ℓ²(Σ, m)`. -/
def exactClosureForms : Submodule ℂ (L2Form W) :=
  (LinearMap.range (deltaD W δ).toFun).topologicalClosure

/-- Closure `\overline{range(∂_N)}` in `ℓ²(Σ, m)`. -/
def coexactClosureForms : Submodule ℂ (L2Form W) :=
  (LinearMap.range (boundaryN W δ).toFun).topologicalClosure

/-- Characterization `ker Δ = (\overline{range(δ_D)} ⊔ \overline{range(∂_N)})ᗮ`. -/
theorem harmonicForms_eq_orth_sup :
    harmonicForms W δ = (exactClosureForms W δ ⊔ coexactClosureForms W δ)ᗮ := by
  ext x
  constructor
  · rintro ⟨y, hy0, rfl⟩
    change (hodgeLaplacianOp W δ).toFun y = 0 at hy0
    let hy_dom : y.1 ∈ domHodgeLaplacianOp W δ := y.2
    let yB : (boundaryN W δ).domain := ⟨y.1, domHodgeLaplacianOpMemB W δ hy_dom⟩
    let yD : (deltaD W δ).domain := ⟨y.1, domHodgeLaplacianOpMemD W δ hy_dom⟩
    let byD : (deltaD W δ).domain :=
      ⟨boundaryN W δ yB, domHodgeLaplacianOpMemBD W δ hy_dom⟩
    let dyB : (boundaryN W δ).domain :=
      ⟨deltaD W δ yD, domHodgeLaplacianOpMemDB W δ hy_dom⟩
    have hval : (hodgeLaplacianOp W δ).toFun y = deltaD W δ byD + boundaryN W δ dyB := rfl
    have hinner0 : ⟪y.1, deltaD W δ byD + boundaryN W δ dyB⟫_ℂ = 0 := by
      rw [← hval, hy0, inner_zero_right]
    have hsum_norm : ‖boundaryN W δ yB‖ ^ 2 + ‖deltaD W δ yD‖ ^ 2 = 0 := by
      have hadj1 : ⟪deltaD W δ byD, y.1⟫_ℂ = ⟪boundaryN W δ yB, boundaryN W δ yB⟫_ℂ :=
        (deltaD_isFormalAdjoint_boundaryN W δ) byD yB
      have hadj2 : ⟪deltaD W δ yD, deltaD W δ yD⟫_ℂ = ⟪y.1, boundaryN W δ dyB⟫_ℂ :=
        (deltaD_isFormalAdjoint_boundaryN W δ) yD dyB
      have hconj : RCLike.re ⟪y.1, deltaD W δ byD⟫_ℂ = RCLike.re ⟪deltaD W δ byD, y.1⟫_ℂ := by
        rw [← inner_conj_symm]
        exact Complex.conj_re _
      have hre : RCLike.re ⟪y.1, deltaD W δ byD + boundaryN W δ dyB⟫_ℂ = 0 := by
        rw [hinner0, map_zero]
      rw [inner_add_right, map_add, hconj, hadj1, ← hadj2,
        inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at hre
      norm_cast at hre
    have hb0 : boundaryN W δ yB = 0 := by
      have h1 : ‖boundaryN W δ yB‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖deltaD W δ yD‖]
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp h1)
    have hd0 : deltaD W δ yD = 0 := by
      have h2 : ‖deltaD W δ yD‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖boundaryN W δ yB‖]
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp h2)
    rw [Submodule.mem_orthogonal']
    intro z hz
    have hclosed : z ∈ (LinearMap.range (deltaD W δ).toFun ⊔
        LinearMap.range (boundaryN W δ).toFun).topologicalClosure := by
      have hle : exactClosureForms W δ ⊔ coexactClosureForms W δ ≤
          (LinearMap.range (deltaD W δ).toFun ⊔
            LinearMap.range (boundaryN W δ).toFun).topologicalClosure :=
        sup_le (Submodule.topologicalClosure_mono le_sup_left)
          (Submodule.topologicalClosure_mono le_sup_right)
      exact hle hz
    rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe] at hclosed
    refine isClosed_eq ((continuous_const : Continuous fun _ : L2Form W ↦ y.1).inner continuous_id)
      continuous_const |>.closure_subset_iff.mpr ?_ hclosed
    rintro w hw
    rw [SetLike.mem_coe, Submodule.mem_sup] at hw
    rcases hw with ⟨w₁, ⟨a, rfl⟩, w₂, ⟨b, rfl⟩, rfl⟩
    change ⟪y.1, deltaD W δ a + boundaryN W δ b⟫_ℂ = 0
    rw [inner_add_right]
    have h1 : ⟪y.1, deltaD W δ a⟫_ℂ = 0 := by
      have h1' : ⟪deltaD W δ a, y.1⟫_ℂ = 0 := by
        rw [(deltaD_isFormalAdjoint_boundaryN W δ) a yB, hb0, inner_zero_right]
      exact inner_eq_zero_symm.mp h1'
    have h2 : ⟪y.1, boundaryN W δ b⟫_ℂ = 0 := by
      have hadj := (deltaD_isFormalAdjoint_boundaryN W δ) yD b
      rw [hd0, inner_zero_left] at hadj
      exact hadj.symm
    rw [h1, h2, add_zero]
  · intro hx
    rw [Submodule.mem_orthogonal'] at hx
    have hdomD : x ∈ (deltaD W δ).adjoint.domain :=
      LinearPMap.mem_adjoint_domain_of_exists _ ⟨0, fun a ↦ by
        rw [inner_zero_left]
        symm
        exact hx _ (Submodule.mem_sup_left
          (Submodule.le_topologicalClosure _ (LinearMap.mem_range.mpr ⟨a, rfl⟩)))⟩
    have hadjD0 : (deltaD W δ).adjoint ⟨x, hdomD⟩ = 0 := by
      refine LinearPMap.adjoint_apply_eq (dense_domPlusD W δ) _ fun a ↦ ?_
      rw [inner_zero_left]
      symm
      exact hx _ (Submodule.mem_sup_left
        (Submodule.le_topologicalClosure _ (LinearMap.mem_range.mpr ⟨a, rfl⟩)))
    have hdomB : x ∈ (boundaryN W δ).adjoint.domain :=
      LinearPMap.mem_adjoint_domain_of_exists _ ⟨0, fun b ↦ by
        rw [inner_zero_left]
        symm
        exact hx _ (Submodule.mem_sup_right
          (Submodule.le_topologicalClosure _ (LinearMap.mem_range.mpr ⟨b, rfl⟩)))⟩
    have hadjB0 : (boundaryN W δ).adjoint ⟨x, hdomB⟩ = 0 := by
      refine LinearPMap.adjoint_apply_eq (dense_domMinusN W δ) _ fun b ↦ ?_
      rw [inner_zero_left]
      symm
      exact hx _ (Submodule.mem_sup_right
        (Submodule.le_topologicalClosure _ (LinearMap.mem_range.mpr ⟨b, rfl⟩)))
    have hxM : x ∈ (boundaryN W δ).domain := (le_of_eq (deltaD_adjoint_eq_boundaryN W δ)).1 hdomD
    have hxP : x ∈ (deltaD W δ).domain := (le_of_eq (boundaryN_adjoint_eq_deltaD W δ)).1 hdomB
    have hbx0 : boundaryN W δ ⟨x, hxM⟩ = 0 :=
      ((le_of_eq (deltaD_adjoint_eq_boundaryN W δ).symm).2 rfl).trans hadjD0
    have hdx0 : deltaD W δ ⟨x, hxP⟩ = 0 :=
      ((le_of_eq (boundaryN_adjoint_eq_deltaD W δ).symm).2 rfl).trans hadjB0
    have hbx_dom : boundaryN W δ ⟨x, hxM⟩ ∈ (deltaD W δ).domain := by
      rw [hbx0]; exact zero_mem _
    have hdx_dom : deltaD W δ ⟨x, hxP⟩ ∈ (boundaryN W δ).domain := by
      rw [hdx0]; exact zero_mem _
    have hx_dom : x ∈ domHodgeLaplacianOp W δ := ⟨hxM, hxP, hbx_dom, hdx_dom⟩
    have hker : deltaD W δ ⟨boundaryN W δ ⟨x, hxM⟩, hbx_dom⟩ +
        boundaryN W δ ⟨deltaD W δ ⟨x, hxP⟩, hdx_dom⟩ = 0 := by
      have h1 : (⟨boundaryN W δ ⟨x, hxM⟩, hbx_dom⟩ : (deltaD W δ).domain) = 0 :=
        Subtype.ext hbx0
      have h2 : (⟨deltaD W δ ⟨x, hxP⟩, hdx_dom⟩ : (boundaryN W δ).domain) = 0 :=
        Subtype.ext hdx0
      rw [h1, h2, LinearPMap.map_zero, LinearPMap.map_zero, add_zero]
    exact ⟨⟨x, hx_dom⟩, hker, rfl⟩

/-- **Corollary 5.3 (Weak Hodge decomposition)**: If for all `ρ ∈ Σ`, all connected components
of `b_ρ` over `lk(ρ)` are recurrent, then
`ℓ²(Σ, m) = ker Δ ⊕ \overline{range(δ_D)} ⊕ \overline{range(∂_N)}` with pairwise orthogonal
closed summands (`K ≤ R₁ᗮ`, `K ≤ R₂ᗮ`, `R₁ ≤ R₂ᗮ`, and `K ⊔ R₁ ⊔ R₂ = ⊤`). -/
theorem weak_hodge_decomposition [DecidableEq X]
    (hrec : ∀ (ρ : W.Simplex) (C : Set (LinkVertex W ρ)),
      (linkGraph W ρ).IsConnectedComponent C → (linkGraph W ρ).IsRecurrentComponent C) :
    (harmonicForms W δ ≤ (exactClosureForms W δ)ᗮ) ∧
    (harmonicForms W δ ≤ (coexactClosureForms W δ)ᗮ) ∧
    (exactClosureForms W δ ≤ (coexactClosureForms W δ)ᗮ) ∧
    (harmonicForms W δ ⊔ exactClosureForms W δ ⊔ coexactClosureForms W δ = ⊤) := by
  have hideal := isIdealBoundaryCondition_deltaD_of_link_recurrent W δ hrec
  have hrange_orth : exactClosureForms W δ ≤ (coexactClosureForms W δ)ᗮ := by
    intro u hu
    rw [Submodule.mem_orthogonal']
    intro v hv
    have hu' : u ∈ closure ((LinearMap.range (deltaD W δ).toFun :
        Submodule ℂ (L2Form W)) : Set (L2Form W)) := hu
    have hv' : v ∈ closure ((LinearMap.range (boundaryN W δ).toFun :
        Submodule ℂ (L2Form W)) : Set (L2Form W)) := hv
    have h1 (a : (deltaD W δ).domain) : ⟪deltaD W δ a, v⟫_ℂ = 0 := by
      refine isClosed_eq ((continuous_const :
          Continuous fun _ : L2Form W ↦ (deltaD W δ a : L2Form W)).inner continuous_id)
        continuous_const |>.closure_subset_iff.mpr ?_ hv'
      rintro _ ⟨b, rfl⟩
      have ha_dom : deltaD W δ a ∈ (deltaD W δ).domain := hideal.2.2.2 a
      have ha_domN : deltaD W δ a ∈ (deltaN W δ).domain := ha_dom.2
      have hdd0 : deltaD W δ ⟨deltaD W δ a, ha_dom⟩ = 0 := by
        rw [lpForm_ext_iff]
        intro τ
        have hval2 : (deltaD W δ a : W.Simplex → ℂ) =
            δ.toLinearMap (a.1 : W.Simplex → ℂ) := by
          ext σ
          have hs := (energyPlus_lt_top_iff W δ _).mp a.2.2
          change toL2Form W (δ.toLinearMap (a.1 : W.Simplex → ℂ)) hs σ = _
          rw [toL2Form_apply]
        have hs := (energyPlus_lt_top_iff W δ _).mp ha_domN
        have hval1 : ((deltaD W δ ⟨deltaD W δ a, ha_dom⟩ : L2Form W) : W.Simplex → ℂ) τ =
            toL2Form W (δ.toLinearMap (deltaD W δ a : W.Simplex → ℂ)) hs τ := rfl
        rw [hval1, toL2Form_apply, hval2, lpForm_zero_apply]
        exact congrFun (δ.comp_eq_zero _) τ
      have hadj := (deltaD_isFormalAdjoint_boundaryN W δ) ⟨deltaD W δ a, ha_dom⟩ b
      rw [hdd0, inner_zero_left] at hadj
      exact hadj.symm
    refine isClosed_eq (continuous_id.inner (continuous_const : Continuous fun _ : L2Form W ↦ v))
      continuous_const |>.closure_subset_iff.mpr ?_ hu'
    rintro _ ⟨a, rfl⟩
    exact h1 a
  have hK_eq := harmonicForms_eq_orth_sup W δ
  have hK_orth1 : harmonicForms W δ ≤ (exactClosureForms W δ)ᗮ := by
    rw [hK_eq]
    exact Submodule.orthogonal_le le_sup_left
  have hK_orth2 : harmonicForms W δ ≤ (coexactClosureForms W δ)ᗮ := by
    rw [hK_eq]
    exact Submodule.orthogonal_le le_sup_right
  have _ : (exactClosureForms W δ).HasOrthogonalProjection :=
    @Submodule.HasOrthogonalProjection.ofCompleteSpace _ _ _ _ _ _
      (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  have _ : (coexactClosureForms W δ).HasOrthogonalProjection :=
    @Submodule.HasOrthogonalProjection.ofCompleteSpace _ _ _ _ _ _
      (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  have hsup_closed : IsClosed ((exactClosureForms W δ ⊔ coexactClosureForms W δ :
      Submodule ℂ (L2Form W)) : Set (L2Form W)) := by
    rw [isClosed_iff_clusterPt]
    intro y hy
    have hy_cl : y ∈ (exactClosureForms W δ ⊔ coexactClosureForms W δ).topologicalClosure := by
      rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe]
      exact mem_closure_iff_clusterPt.mpr hy
    let y₁ : L2Form W := (exactClosureForms W δ).starProjection y
    let y₂ : L2Form W := (coexactClosureForms W δ).starProjection y
    have hy₁_mem : y₁ ∈ exactClosureForms W δ :=
      Submodule.coe_mem ((exactClosureForms W δ).orthogonalProjectionOnto y)
    have hy₂_mem : y₂ ∈ coexactClosureForms W δ :=
      Submodule.coe_mem ((coexactClosureForms W δ).orthogonalProjectionOnto y)
    have hdiff_orth : y - (y₁ + y₂) ∈ (exactClosureForms W δ ⊔ coexactClosureForms W δ)ᗮ := by
      rw [Submodule.mem_orthogonal']
      intro z hz
      rw [Submodule.mem_sup] at hz
      rcases hz with ⟨z₁, hz₁, z₂, hz₂, rfl⟩
      have h1 : ⟪y - y₁, z₁⟫_ℂ = 0 :=
        (Submodule.mem_orthogonal' _ _).mp
          ((exactClosureForms W δ).sub_starProjection_mem_orthogonal y) z₁ hz₁
      have h2 : ⟪y - y₂, z₂⟫_ℂ = 0 :=
        (Submodule.mem_orthogonal' _ _).mp
          ((coexactClosureForms W δ).sub_starProjection_mem_orthogonal y) z₂ hz₂
      have hy₂z₁ : ⟪y₂, z₁⟫_ℂ = 0 :=
        inner_eq_zero_symm.mp ((Submodule.mem_orthogonal' _ _).mp (hrange_orth hz₁) y₂ hy₂_mem)
      have hy₁z₂ : ⟪y₁, z₂⟫_ℂ = 0 :=
        (Submodule.mem_orthogonal' _ _).mp (hrange_orth hy₁_mem) z₂ hz₂
      calc
        ⟪y - (y₁ + y₂), z₁ + z₂⟫_ℂ =
            (⟪y - y₁, z₁⟫_ℂ - ⟪y₂, z₁⟫_ℂ) + (⟪y - y₂, z₂⟫_ℂ - ⟪y₁, z₂⟫_ℂ) := by
          simp only [inner_sub_left, inner_add_left, inner_add_right]
          ring
        _ = 0 := by rw [h1, hy₂z₁, h2, hy₁z₂]; ring
    have hdiff_cl :
        y - (y₁ + y₂) ∈ (exactClosureForms W δ ⊔ coexactClosureForms W δ).topologicalClosure :=
      Submodule.sub_mem _ hy_cl
        (Submodule.le_topologicalClosure _ (Submodule.add_mem_sup hy₁_mem hy₂_mem))
    rw [← Submodule.orthogonal_orthogonal_eq_closure] at hdiff_cl
    have hdiff0 : y - (y₁ + y₂) = 0 := by
      have hself : ⟪y - (y₁ + y₂), y - (y₁ + y₂)⟫_ℂ = 0 :=
        (Submodule.mem_orthogonal' _ _).mp hdiff_cl _ hdiff_orth
      exact inner_self_eq_zero.mp hself
    rw [sub_eq_zero.mp hdiff0]
    exact Submodule.add_mem_sup hy₁_mem hy₂_mem
  have _ : (exactClosureForms W δ ⊔ coexactClosureForms W δ).HasOrthogonalProjection :=
    @Submodule.HasOrthogonalProjection.ofCompleteSpace _ _ _ _ _ _ hsup_closed.completeSpace_coe
  have htop : harmonicForms W δ ⊔ exactClosureForms W δ ⊔ coexactClosureForms W δ = ⊤ := by
    rw [sup_assoc, hK_eq, sup_comm]
    exact Submodule.sup_orthogonal_of_hasOrthogonalProjection
  exact ⟨hK_orth1, hK_orth2, hrange_orth, htop⟩

/-- **Corollary 5.4 (`\label{harmonic}`, first part)**: If `ρ ∈ Σ` and all connected components of
`b_ρ` are recurrent, then `δ_D 1_ρ ∈ D(δ_D)`. -/
theorem deltaD_single_mem_domPlusD [DecidableEq X] {ρ : W.Simplex}
    (hrec : ∀ C : Set (LinkVertex W ρ),
      (linkGraph W ρ).IsConnectedComponent C → (linkGraph W ρ).IsRecurrentComponent C) :
    deltaD W δ ⟨finsuppToL2 W (Finsupp.single ρ 1),
      finsupp_mem_deltaD_domain W δ (Finsupp.single ρ 1)⟩ ∈ domPlusD W δ := by
  classical
  have hmem_adj : deltaD W δ ⟨finsuppToL2 W (Finsupp.single ρ 1),
      finsupp_mem_deltaD_domain W δ (Finsupp.single ρ 1)⟩ ∈
      (boundaryN W δ).adjoint.domain := by
    refine LinearPMap.mem_adjoint_domain_of_exists _ ⟨0, fun f ↦ ?_⟩
    rw [inner_zero_left]
    symm
    have hb_eq : ((boundaryN W δ f : L2Form W) : W.Simplex → ℂ) =
        boundary W δ ((f.1 : L2Form W) : W.Simplex → ℂ) := by
      ext τ
      have hs := (energyMinus_lt_top_iff W δ _).mp f.2
      change toL2Form W (boundary W δ ((f.1 : L2Form W) : W.Simplex → ℂ)) hs τ = _
      rw [toL2Form_apply]
    have hf_dd : ((f.1 : L2Form W) : W.Simplex → ℂ) ∈ doubleBoundaryDom W δ := by
      refine ⟨l2Form_mem_boundaryDom W f.1, ?_⟩
      rw [← hb_eq]
      exact l2Form_mem_boundaryDom W (boundaryN W δ f)
    have hbb_ρ : boundary W δ (boundary W δ ((f.1 : L2Form W) : W.Simplex → ℂ)) ρ = 0 :=
      (boundary_double_eq_zero_iff_link_recurrent W δ ρ).mpr hrec f.1 hf_dd
    have hb_dom : basisVec W ρ ∈ (deltaN W δ).domain :=
      finsupp_mem_domPlusN W δ (Finsupp.single ρ 1)
    have hval : deltaD W δ ⟨finsuppToL2 W (Finsupp.single ρ 1),
        finsupp_mem_deltaD_domain W δ (Finsupp.single ρ 1)⟩ =
        deltaN W δ ⟨basisVec W ρ, hb_dom⟩ := rfl
    have hinner1 :
        ⟪(boundaryN W δ f : L2Form W), deltaN W δ ⟨basisVec W ρ, hb_dom⟩⟫_ℂ = 0 := by
      rw [inner_deltaN_basisVec, hb_eq, hbb_ρ, map_zero, mul_zero]
    rw [hval]
    exact (inner_conj_symm _ _).symm.trans (by rw [hinner1, map_zero])
  exact ((le_of_eq (boundaryN_adjoint_eq_deltaD W δ)).1 hmem_adj).1

/-- **Corollary 5.4 (`\label{harmonic}`, second part)**: If `ρ ∈ Σ` and all connected components
of `b_ρ` are recurrent, then `δ_D 1_ρ ∈ D(Δ⁺_D)` and `Δ⁺_D (δ_D 1_ρ) = 0`. -/
theorem laplacianPlusD_deltaD_single_eq_zero [DecidableEq X] {ρ : W.Simplex}
    (hrec : ∀ C : Set (LinkVertex W ρ),
      (linkGraph W ρ).IsConnectedComponent C → (linkGraph W ρ).IsRecurrentComponent C) :
    ∃ hdom : deltaD W δ ⟨finsuppToL2 W (Finsupp.single ρ 1),
        finsupp_mem_deltaD_domain W δ (Finsupp.single ρ 1)⟩ ∈
        (laplacianPlusD W δ).domain,
      laplacianPlusD W δ
        ⟨deltaD W δ ⟨finsuppToL2 W (Finsupp.single ρ 1),
          finsupp_mem_deltaD_domain W δ (Finsupp.single ρ 1)⟩, hdom⟩ = 0 := by
  let ψ := deltaD W δ ⟨finsuppToL2 W (Finsupp.single ρ 1),
    finsupp_mem_deltaD_domain W δ (Finsupp.single ρ 1)⟩
  have hψ_domN : ψ ∈ (deltaN W δ).domain :=
    domPlusD_le_domPlusN W δ (deltaD_single_mem_domPlusD W δ hrec)
  have hψ_dom : ψ ∈ (deltaD W δ).domain :=
    ⟨deltaD_single_mem_domPlusD W δ hrec, hψ_domN⟩
  have hδψ0 : deltaD W δ ⟨ψ, hψ_dom⟩ = 0 := by
    rw [lpForm_ext_iff]
    intro τ
    have hψ_fn : (ψ : W.Simplex → ℂ) = δ.toLinearMap (Finsupp.single ρ (1 : ℂ)) :=
      deltaD_single_apply W δ ρ
    have hs := (energyPlus_lt_top_iff W δ (ψ : W.Simplex → ℂ)).mp hψ_domN
    have hval1 : ((deltaD W δ ⟨ψ, hψ_dom⟩ : L2Form W) : W.Simplex → ℂ) τ =
        toL2Form W (δ.toLinearMap (ψ : W.Simplex → ℂ)) hs τ := rfl
    rw [hval1, toL2Form_apply, hψ_fn, lpForm_zero_apply]
    exact congrFun (δ.comp_eq_zero _) τ
  have hdom : ψ ∈ (laplacianPlusD W δ).domain := by
    have hδψ0' : (deltaD W δ).toFun ⟨ψ, hψ_dom⟩ = 0 := hδψ0
    refine ⟨Submodule.mem_map.mpr ⟨⟨ψ, hψ_dom⟩, ?_, rfl⟩, hψ_dom⟩
    rw [Submodule.mem_comap, hδψ0']
    exact zero_mem _
  refine ⟨hdom, ?_⟩
  have hval_lap : laplacianPlusD W δ ⟨ψ, hdom⟩ =
      boundaryN W δ ⟨deltaD W δ ⟨ψ, hψ_dom⟩, by
        rw [hδψ0]; exact zero_mem _⟩ := by
    change boundaryN W δ ⟨deltaD W δ ⟨(⟨ψ, hdom⟩ : (laplacianPlusD W δ).domain).1, _⟩, _⟩ = _
    congr 1
  have hsub : (⟨deltaD W δ ⟨ψ, hψ_dom⟩, by rw [hδψ0]; exact zero_mem _⟩ :
      (boundaryN W δ).domain) = 0 := Subtype.ext hδψ0
  rw [hval_lap, hsub, LinearPMap.map_zero]

/-- **Corollary 5.4 (`\label{harmonic}`, non-vanishing)**: `δ_D 1_ρ ≠ 0` if and only if `ρ` has at
least one coface `σ ≻ ρ` in `Σ`. -/
theorem deltaD_single_ne_zero_iff (ρ : W.Simplex) :
    deltaD W δ ⟨finsuppToL2 W (Finsupp.single ρ 1),
      finsupp_mem_deltaD_domain W δ (Finsupp.single ρ 1)⟩ ≠ 0 ↔
      ∃ σ : W.Simplex, IsFace ρ.1 σ.1 := by
  have hψ_fn : ∀ σ : W.Simplex,
      ((deltaD W δ ⟨finsuppToL2 W (Finsupp.single ρ 1),
        finsupp_mem_deltaD_domain W δ (Finsupp.single ρ 1)⟩ :
        L2Form W) : W.Simplex → ℂ) σ = (δ.sign ρ σ : ℂ) := by
    intro σ
    rw [congrFun (deltaD_single_apply W δ ρ) σ, apply_finsupp_single]
  constructor
  · intro hne
    by_contra hno
    push Not at hno
    apply hne
    rw [lpForm_ext_iff]
    intro σ
    rw [hψ_fn σ, lpForm_zero_apply, δ.sign_eq_zero_of_not_isFace (hno σ), Complex.ofReal_zero]
  · rintro ⟨σ, hf⟩ hzero
    have h0 := congrArg (fun g : L2Form W ↦ (g : W.Simplex → ℂ) σ) hzero
    rw [hψ_fn σ, lpForm_zero_apply, Complex.ofReal_eq_zero] at h0
    exact ((δ.sign_ne_zero_iff ρ σ).mpr hf) h0

end AdjointnessAndIdeal

end Papers.arxiv_2605_21069
