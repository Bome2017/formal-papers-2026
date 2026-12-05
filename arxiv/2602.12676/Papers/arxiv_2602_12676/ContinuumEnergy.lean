module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Changjian Xie, "Semi-implicit Structure
   Preserving Method for The Landau-Lifshitz Equation", arXiv:2602.12676 (v1),
   https://arxiv.org/abs/2602.12676v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Papers.arxiv_2602_12676.ContinuumLLG

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Homogeneous Neumann Boundary Conditions, Gibbs Exchange Energy, and Dissipation

In Lean with standard Lean axioms, this module formalizes homogeneous Neumann boundary conditions
on the unit hypercube $[0, 1]^d$, integration by parts, the first variation of the Gibbs exchange
energy functional $F[m] = \int_{[0, 1]^d} |\nabla m|^2 \, \mathrm{d}x$, and the continuum
energy dissipation law along smooth solutions of the simplified exchange LLG equation from
Sections 2--3 of Changjian Xie, *"Semi-implicit Structure Preserving Method for The
Landau-Lifshitz Equation"* (`arXiv:2602.12676v1`, `draft1_simulation_v1.tex`).

## Main declarations

* `Papers.arxiv_2602_12676.unitBox`,
  `Papers.arxiv_2602_12676.SatisfiesBoxNeumannBC`,
  `Papers.arxiv_2602_12676.gibbsExchangeEnergy`,
  `Papers.arxiv_2602_12676.integral_unitBox_sum_inner_fderiv_eq_neg_laplacian`,
  `Papers.arxiv_2602_12676.hasDerivAt_gibbsExchangeEnergy_perturbation`,
  `Papers.arxiv_2602_12676.exists_neumannBC_two_laplacian_ne_laplacian`: $[0, 1]^d$ Neumann BC,
  integration by parts, first variation of $F[u] = \int_{[0, 1]^d} |\nabla u|^2$, and witness.
* `Papers.arxiv_2602_12676.hasDerivAt_gibbsExchangeEnergy_of_isSimplifiedLLGSolution`,
  `Papers.arxiv_2602_12676.gibbsExchangeEnergy_antitone_of_isSimplifiedLLGSolution`,
  `Papers.arxiv_2602_12676.gibbsExchangeEnergy_const_of_isUndampedLLGSolution`: exchange energy
  dissipation ($\alpha \ge 0$) and conservation ($\alpha = 0$).

## Source correspondence

* Homogeneous Neumann BC `\label{boundary-large}` (`draft1_simulation_v1.tex`, Section 2,
  lines 147--150): `Papers.arxiv_2602_12676.unitBox`,
  `Papers.arxiv_2602_12676.SatisfiesBoxNeumannBC`.
* Gibbs exchange energy `\label{LL-Energy}` (Section 2, lines 154--160):
  `Papers.arxiv_2602_12676.gibbsExchangeEnergy`,
  `Papers.arxiv_2602_12676.hasDerivAt_gibbsExchangeEnergy_perturbation`.
* Continuum energy dissipation along `\label{eq-5}` and conservation along `\label{eq-alpha-0}`
  (Sections 2--3, lines 162--179):
  `Papers.arxiv_2602_12676.hasDerivAt_gibbsExchangeEnergy_of_isSimplifiedLLGSolution`,
  `Papers.arxiv_2602_12676.gibbsExchangeEnergy_antitone_of_isSimplifiedLLGSolution`,
  `Papers.arxiv_2602_12676.gibbsExchangeEnergy_const_of_isUndampedLLGSolution`.

## Formalization Notes

* In `arXiv:2602.12676v1` (`draft1_simulation_v1.tex`, Section 2, lines 154--160), the simplified
  exchange energy is written without the $1/2$ prefactor as $F[\mathbf{m}] = \int_\Omega
  |\nabla \mathbf{m}|^2 \, \mathrm{d}\mathbf{x}$, while the effective
  field $\mathbf{h}_{\mathrm{eff}} = -\delta F/\delta \mathbf{m}$ is stated as $\Delta \mathbf{m}$
  rather than $2\Delta \mathbf{m}$. Both `hasDerivAt_gibbsExchangeEnergy_perturbation` and
  `hasDerivAt_gibbsExchangeEnergy_of_isSimplifiedLLGSolution` retain this factor of $2$, and
  `exists_neumannBC_two_laplacian_ne_laplacian` gives a smooth Neumann-BC witness with
  $2\Delta u(0) \neq \Delta u(0)$.
-/

public section

open Filter MeasureTheory Set
open scoped InnerProductSpace RealInnerProductSpace Topology

namespace Papers.arxiv_2602_12676

section BoxNeumannAndEnergy

/-- The $d$-dimensional closed unit box $\Omega = [0, 1]^d \subset \mathbb{R}^d$. -/
def unitBox (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ r : Fin d, x.ofLp r ∈ Set.Icc (0 : ℝ) 1}

/-- Definitional unfolding of `unitBox`. -/
theorem unitBox_def (d : ℕ) :
    unitBox d = {x | ∀ r : Fin d, x.ofLp r ∈ Set.Icc (0 : ℝ) 1} := by rfl

/-- Membership characterization for `unitBox`. -/
@[simp, grind =]
theorem mem_unitBox_iff (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    x ∈ unitBox d ↔ ∀ r : Fin d, x.ofLp r ∈ Set.Icc (0 : ℝ) 1 := by rfl

/-- Homogeneous Neumann boundary condition $\partial_\nu u|_{\partial [0, 1]^d} = 0$ on the faces
of the unit box $[0, 1]^d$. -/
def SatisfiesBoxNeumannBC {d : ℕ}
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 3)) : Prop :=
  ∀ x ∈ unitBox d, ∀ r : Fin d, x.ofLp r = 0 ∨ x.ofLp r = 1 →
    fderiv ℝ u x (EuclideanSpace.single r 1) = 0

/-- Definitional unfolding of `SatisfiesBoxNeumannBC`. -/
theorem satisfiesBoxNeumannBC_def {d : ℕ}
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 3)) :
    SatisfiesBoxNeumannBC u =
      (∀ x ∈ unitBox d, ∀ r : Fin d, x.ofLp r = 0 ∨ x.ofLp r = 1 →
        fderiv ℝ u x (EuclideanSpace.single r 1) = 0) := by rfl

/-- Characterization of `SatisfiesBoxNeumannBC`. -/
@[simp, grind =]
theorem satisfiesBoxNeumannBC_iff {d : ℕ}
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 3)) :
    SatisfiesBoxNeumannBC u ↔
      (∀ x, (∀ r : Fin d, x.ofLp r ∈ Set.Icc (0 : ℝ) 1) → ∀ r : Fin d,
        x.ofLp r = 0 ∨ x.ofLp r = 1 → fderiv ℝ u x (EuclideanSpace.single r 1) = 0) := by rfl

/-- Simplified Gibbs exchange free energy functional $F[u] = \int_{[0, 1]^d} |\nabla u|^2 \, dx$
from `\label{LL-Energy}`. -/
noncomputable def gibbsExchangeEnergy {d : ℕ}
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ∫ x in unitBox d, gradNormSq u x

/-- Definitional unfolding of `gibbsExchangeEnergy`. -/
theorem gibbsExchangeEnergy_def {d : ℕ}
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 3)) :
    gibbsExchangeEnergy u = ∫ x in unitBox d, gradNormSq u x := by rfl

private lemma isCompact_unitBox (d : ℕ) : IsCompact (unitBox d) := by
  let e := (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).toContinuousLinearEquiv
  have himg : unitBox d = e.symm '' Set.Icc (0 : Fin d → ℝ) 1 := by
    ext x
    constructor
    · intro hx
      refine ⟨x.ofLp, ⟨fun r ↦ (hx r).1, fun r ↦ (hx r).2⟩, rfl⟩
    · rintro ⟨p, hp, rfl⟩ r
      exact ⟨hp.1 r, hp.2 r⟩
  rw [himg]
  exact isCompact_Icc.image e.symm.continuous

private lemma measurableSet_unitBox (d : ℕ) : MeasurableSet (unitBox d) :=
  (isCompact_unitBox d).measurableSet

/-- Nonnegativity of `gibbsExchangeEnergy`. -/
theorem gibbsExchangeEnergy_nonneg {d : ℕ}
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 3)) :
    0 ≤ gibbsExchangeEnergy u :=
  setIntegral_nonneg (measurableSet_unitBox d) fun x _ ↦ by
    rw [gradNormSq_def]
    exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

private lemma laplacian_eq_sum_single_box {d : ℕ}
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin d)) :
    Laplacian.laplacian u x =
      ∑ r : Fin d,
        iteratedFDeriv ℝ 2 u x ![EuclideanSpace.single r 1, EuclideanSpace.single r 1] := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis u
    (EuclideanSpace.basisFun (Fin d) ℝ)]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp [EuclideanSpace.basisFun_apply]

private lemma continuous_fderiv_single {d : ℕ} {n : WithTop ℕ∞}
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 3)} (hu : ContDiff ℝ n u) (hn : 1 ≤ n)
    (r : Fin d) :
    Continuous (fun x ↦ fderiv ℝ u x (EuclideanSpace.single r 1)) :=
  (hu.fderiv_right (m := 0) (by simpa using hn)).continuous.clm_apply continuous_const

private lemma continuous_sndFDeriv_diag {d : ℕ}
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 3)} (hu : ContDiff ℝ 2 u) (r : Fin d) :
    Continuous (fun x ↦
      iteratedFDeriv ℝ 2 u x ![EuclideanSpace.single r 1, EuclideanSpace.single r 1]) := by
  have heq : (fun x ↦
      iteratedFDeriv ℝ 2 u x ![EuclideanSpace.single r 1, EuclideanSpace.single r 1]) =
      fun x ↦ fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single r 1)
        (EuclideanSpace.single r 1) := by
    ext x; rw [iteratedFDeriv_two_apply]; rfl
  rw [heq]
  exact (((hu.fderiv_right (m := 1) le_rfl).fderiv_right (m := 0) le_rfl).continuous.clm_apply
    continuous_const).clm_apply continuous_const

private lemma coord_ibp_unitBox {n : ℕ}
    {u v : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin 3)}
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 1 v) (hbc : SatisfiesBoxNeumannBC u)
    (r : Fin (n + 1)) :
    ∫ x in unitBox (n + 1),
        ⟪fderiv ℝ u x (EuclideanSpace.single r 1),
          fderiv ℝ v x (EuclideanSpace.single r 1)⟫_ℝ =
      -∫ x in unitBox (n + 1),
        ⟪iteratedFDeriv ℝ 2 u x ![EuclideanSpace.single r 1, EuclideanSpace.single r 1],
          v x⟫_ℝ := by
  let er : EuclideanSpace ℝ (Fin (n + 1)) := EuclideanSpace.single r 1
  let g₁ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun x ↦ ⟪fderiv ℝ u x er, fderiv ℝ v x er⟫_ℝ
  let g₂ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ :=
    fun x ↦ ⟪iteratedFDeriv ℝ 2 u x ![er, er], v x⟫_ℝ
  have hg₁_cont : Continuous g₁ :=
    (continuous_fderiv_single hu (by simp) r).inner (continuous_fderiv_single hv le_rfl r)
  have hg₂_cont : Continuous g₂ := (continuous_sndFDeriv_diag hu r).inner hv.continuous
  let e₀ := MeasurableEquiv.toLp 2 (Fin (n + 1) → ℝ)
  let e₁ := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) r).symm
  have he₀ : MeasurePreserving e₀ := PiLp.volume_preserving_toLp (Fin (n + 1))
  have he₁ : MeasurePreserving e₁ :=
    (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) r).symm _
  have hpre₀ : e₀ ⁻¹' unitBox (n + 1) = Set.Icc (0 : Fin (n + 1) → ℝ) 1 := by
    ext p; exact ⟨fun hp ↦ ⟨fun i ↦ (hp i).1, fun i ↦ (hp i).2⟩, fun hp i ↦ ⟨hp.1 i, hp.2 i⟩⟩
  have hpre₁ : e₁ ⁻¹' Set.Icc (0 : Fin (n + 1) → ℝ) 1 =
      Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : Fin n → ℝ) 1 :=
    ((Fin.insertNthOrderIso (fun _ ↦ ℝ) r).preimage_Icc _ _).trans (Set.Icc_prod_eq _ _)
  have hint_zero : ∫ x in unitBox (n + 1), (g₁ x + g₂ x) = 0 := by
    let G : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun x ↦ g₁ x + g₂ x
    have hG_cont : Continuous G := hg₁_cont.add hg₂_cont
    have he₁_cont : Continuous e₁ := continuous_pi fun i ↦ by
      by_cases hir : i = r
      · subst hir
        simp only [e₁, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply,
          Fin.insertNth_apply_same]
        exact continuous_fst (X := ℝ) (Y := Fin n → ℝ)
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hir
        simp only [e₁, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply,
          Fin.insertNth_apply_succAbove]
        exact (continuous_apply j).comp (continuous_snd (X := ℝ) (Y := Fin n → ℝ))
    have he₀_cont : Continuous e₀ :=
      (WithLp.linearEquiv 2 ℝ (Fin (n + 1) → ℝ)).toContinuousLinearEquiv.symm.continuous
    have hprod_int : IntegrableOn (fun z : (Fin n → ℝ) × ℝ ↦ G (e₀ (e₁ z.swap)))
        (Set.Icc (0 : Fin n → ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) :=
      ((hG_cont.comp (he₀_cont.comp (he₁_cont.comp continuous_swap))).continuousOn
        ).integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    rw [← he₀.map_eq, setIntegral_map_equiv, hpre₀, ← he₁.map_eq, setIntegral_map_equiv, hpre₁,
      Measure.volume_eq_prod, ← setIntegral_prod_swap, setIntegral_prod _ hprod_int]
    refine setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ ?_
    let x₀ : EuclideanSpace ℝ (Fin (n + 1)) := WithLp.toLp 2 (r.insertNth 0 y)
    let γ : ℝ → EuclideanSpace ℝ (Fin (n + 1)) := fun s ↦ x₀ + s • er
    have hγ_eq : ∀ s : ℝ, e₀ (e₁ (s, y)) = γ s := fun s ↦ by
      apply WithLp.ofLp_injective 2
      ext i
      by_cases hir : i = r
      · subst hir; simp [e₀, e₁, γ, x₀, er, Fin.insertNth_apply_same]
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hir
        simp [e₀, e₁, γ, x₀, er, Fin.insertNth_apply_succAbove]
    have hγ_deriv : ∀ s : ℝ, HasDerivAt γ er s := fun s ↦ by
      simpa only [one_smul] using ((hasDerivAt_id' s).smul_const er).const_add x₀
    let F : ℝ → ℝ := fun s ↦ ⟪fderiv ℝ u (γ s) er, v (γ s)⟫_ℝ
    have hF_deriv : ∀ s : ℝ, HasDerivAt F (G (γ s)) s := fun s ↦ by
      have h1 : HasFDerivAt (fun x ↦ fderiv ℝ u x er)
          ((fderiv ℝ (fderiv ℝ u) (γ s)).flip er) (γ s) := by
        simpa using ((hu.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero
          (γ s)).hasFDerivAt.clm_apply (hasFDerivAt_const er (γ s))
      have hfu : HasDerivAt (fun t ↦ fderiv ℝ u (γ t) er)
          (iteratedFDeriv ℝ 2 u (γ s) ![er, er]) s := by
        have hc := h1.comp_hasDerivAt s (hγ_deriv s)
        rw [iteratedFDeriv_two_apply]
        exact hc
      have hfv : HasDerivAt (fun t ↦ v (γ t)) (fderiv ℝ v (γ s) er) s :=
        (hv.differentiable one_ne_zero (γ s)).hasFDerivAt.comp_hasDerivAt s (hγ_deriv s)
      simpa only [F, G, g₁, g₂, add_comm] using hfu.inner ℝ hfv
    have hbox : ∀ s ∈ Set.Icc (0 : ℝ) 1, γ s ∈ unitBox (n + 1) := fun s hs i ↦ by
      by_cases hir : i = r
      · subst hir; simpa [γ, x₀, er, Fin.insertNth_apply_same] using hs
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hir
        simpa [γ, x₀, er, Fin.insertNth_apply_succAbove] using ⟨hy.1 j, hy.2 j⟩
    have hF0 : F 0 = 0 := by
      have h0 := hbc (γ 0) (hbox 0 ⟨le_rfl, zero_le_one⟩) r
        (Or.inl (by simp [γ, x₀, er, Fin.insertNth_apply_same]))
      dsimp only [F, er]
      rw [h0, inner_zero_left]
    have hF1 : F 1 = 0 := by
      have h1 := hbc (γ 1) (hbox 1 ⟨zero_le_one, le_rfl⟩) r
        (Or.inr (by simp [γ, x₀, er, Fin.insertNth_apply_same]))
      dsimp only [F, er]
      rw [h1, inner_zero_left]
    simp_rw [Prod.swap_prod_mk, hγ_eq]
    have hγ_cont : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
    have hF_deriv_eq : deriv F = fun s ↦ G (γ s) := funext fun s ↦ (hF_deriv s).deriv
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one, ← hF_deriv_eq,
      intervalIntegral.integral_deriv_eq_sub (fun s _ ↦ (hF_deriv s).differentiableAt)
        (by rw [hF_deriv_eq]; exact (hG_cont.comp hγ_cont).intervalIntegrable 0 1),
      hF1, hF0, sub_zero]
  have hi₁ : IntegrableOn g₁ (unitBox (n + 1)) :=
    hg₁_cont.continuousOn.integrableOn_compact (isCompact_unitBox (n + 1))
  have hi₂ : IntegrableOn g₂ (unitBox (n + 1)) :=
    hg₂_cont.continuousOn.integrableOn_compact (isCompact_unitBox (n + 1))
  have hadd := integral_add hi₁ hi₂
  change ∫ x in unitBox (n + 1), (g₁ x + g₂ x) = _ at hadd
  linarith [hint_zero, hadd]

/-- Integration by parts on $[0, 1]^d$ for $u \in C^2$ satisfying `SatisfiesBoxNeumannBC u` and
$v \in C^1$: $\int_{[0, 1]^d} \sum_r \langle \partial_r u, \partial_r v \rangle =
-\int_{[0, 1]^d} \langle \Delta u, v \rangle$. -/
theorem integral_unitBox_sum_inner_fderiv_eq_neg_laplacian {d : ℕ}
    {u v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 3)}
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 1 v) (hbc : SatisfiesBoxNeumannBC u) :
    ∫ x in unitBox d,
        ∑ r : Fin d,
          ⟪fderiv ℝ u x (EuclideanSpace.single r 1),
            fderiv ℝ v x (EuclideanSpace.single r 1)⟫_ℝ =
      -∫ x in unitBox d, ⟪Laplacian.laplacian u x, v x⟫_ℝ := by
  have hint1 : ∀ r : Fin d, IntegrableOn
      (fun x ↦ ⟪fderiv ℝ u x (EuclideanSpace.single r 1),
        fderiv ℝ v x (EuclideanSpace.single r 1)⟫_ℝ) (unitBox d) := fun r ↦
    ((continuous_fderiv_single hu (by simp) r).inner
      (continuous_fderiv_single hv le_rfl r)).continuousOn.integrableOn_compact
      (isCompact_unitBox d)
  have hint2 : ∀ r : Fin d, IntegrableOn
      (fun x ↦ ⟪iteratedFDeriv ℝ 2 u x ![EuclideanSpace.single r 1, EuclideanSpace.single r 1],
        v x⟫_ℝ) (unitBox d) := fun r ↦
    ((continuous_sndFDeriv_diag hu r).inner hv.continuous).continuousOn.integrableOn_compact
      (isCompact_unitBox d)
  have hsum2 : (fun x ↦ ⟪Laplacian.laplacian u x, v x⟫_ℝ) = fun x ↦ ∑ r : Fin d,
      ⟪iteratedFDeriv ℝ 2 u x ![EuclideanSpace.single r 1, EuclideanSpace.single r 1],
        v x⟫_ℝ := by
    funext x; rw [laplacian_eq_sum_single_box, sum_inner]
  rw [integral_finsetSum _ (fun r _ ↦ hint1 r), hsum2, integral_finsetSum _ (fun r _ ↦ hint2 r),
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  cases d with
  | zero => exact r.elim0
  | succ n => exact coord_ibp_unitBox hu hv hbc r

/-- First variation of the Gibbs exchange energy $F[u] = \int_{[0, 1]^d} |\nabla u|^2$:
$\left.\frac{\mathrm{d}}{\mathrm{d}\varepsilon}\right|_{\varepsilon = 0} F[u + \varepsilon \varphi]
= -2 \int_{[0, 1]^d} \langle \Delta u, \varphi \rangle$ when $u \in C^2$ satisfies the homogeneous
Neumann boundary condition and $\varphi \in C^1$. -/
theorem hasDerivAt_gibbsExchangeEnergy_perturbation {d : ℕ}
    {u φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 3)}
    (hu : ContDiff ℝ 2 u) (hφ : ContDiff ℝ 1 φ) (hbc : SatisfiesBoxNeumannBC u) :
    HasDerivAt (fun ε : ℝ ↦ gibbsExchangeEnergy (fun x ↦ u x + ε • φ x))
      (-2 * ∫ x in unitBox d, ⟪Laplacian.laplacian u x, φ x⟫_ℝ) 0 := by
  let I₀ : ℝ := gibbsExchangeEnergy u
  let I₁ : ℝ := ∫ x in unitBox d, ∑ r : Fin d,
    ⟪fderiv ℝ u x (EuclideanSpace.single r 1), fderiv ℝ φ x (EuclideanSpace.single r 1)⟫_ℝ
  let I₂ : ℝ := gibbsExchangeEnergy φ
  have hi0 : IntegrableOn (gradNormSq u) (unitBox d) := by
    have hc : Continuous (gradNormSq u) := by
      have heq : gradNormSq u =
          fun x ↦ ∑ r : Fin d, ‖fderiv ℝ u x (EuclideanSpace.single r 1)‖ ^ 2 :=
        funext fun x ↦ gradNormSq_def u x
      rw [heq]
      exact continuous_finsetSum Finset.univ fun r _ ↦
        ((continuous_fderiv_single hu (by simp) r).norm).pow 2
    exact hc.continuousOn.integrableOn_compact (isCompact_unitBox d)
  have hi1 : IntegrableOn (fun x ↦ ∑ r : Fin d,
      ⟪fderiv ℝ u x (EuclideanSpace.single r 1), fderiv ℝ φ x (EuclideanSpace.single r 1)⟫_ℝ)
      (unitBox d) :=
    (continuous_finsetSum Finset.univ fun r _ ↦ (continuous_fderiv_single hu (by simp) r).inner
      (continuous_fderiv_single hφ le_rfl r)).continuousOn.integrableOn_compact
      (isCompact_unitBox d)
  have hi2 : IntegrableOn (gradNormSq φ) (unitBox d) := by
    have hc : Continuous (gradNormSq φ) := by
      have heq : gradNormSq φ =
          fun x ↦ ∑ r : Fin d, ‖fderiv ℝ φ x (EuclideanSpace.single r 1)‖ ^ 2 :=
        funext fun x ↦ gradNormSq_def φ x
      rw [heq]
      exact continuous_finsetSum Finset.univ fun r _ ↦
        ((continuous_fderiv_single hφ le_rfl r).norm).pow 2
    exact hc.continuousOn.integrableOn_compact (isCompact_unitBox d)
  have hpoly : ∀ ε : ℝ, gibbsExchangeEnergy (fun x ↦ u x + ε • φ x) =
      I₀ + (2 * ε) * I₁ + ε ^ 2 * I₂ := fun ε ↦ by
    have hpt : ∀ x, gradNormSq (fun y ↦ u y + ε • φ y) x =
        gradNormSq u x + (2 * ε) * (∑ r : Fin d,
          ⟪fderiv ℝ u x (EuclideanSpace.single r 1), fderiv ℝ φ x (EuclideanSpace.single r 1)⟫_ℝ) +
          ε ^ 2 * gradNormSq φ x := fun x ↦ by
      simp only [gradNormSq_def, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hfd : fderiv ℝ (fun y ↦ u y + ε • φ y) x = fderiv ℝ u x + ε • fderiv ℝ φ x :=
        ((hu.differentiable two_ne_zero x).hasFDerivAt.add
          ((hφ.differentiable one_ne_zero x).hasFDerivAt.const_smul ε)).fderiv
      rw [hfd, add_apply, smul_apply, norm_add_sq_real, real_inner_smul_right, norm_smul,
        Real.norm_eq_abs, mul_pow, sq_abs]
      ring
    simp_rw [gibbsExchangeEnergy_def, hpt]
    have hadd1 := integral_add hi0 (hi1.const_mul (2 * ε))
    have hadd2 := integral_add (hi0.add (hi1.const_mul (2 * ε))) (hi2.const_mul (ε ^ 2))
    simp only [Pi.add_apply] at hadd2
    rw [hadd2, hadd1, integral_const_mul, integral_const_mul,
      ← gibbsExchangeEnergy_def u, ← gibbsExchangeEnergy_def φ]
  have hd1 : HasDerivAt (fun ε : ℝ ↦ I₀ + (2 * ε) * I₁) (2 * I₁) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul 2 |>.mul_const I₁).const_add I₀
  have hd2 : HasDerivAt (fun ε : ℝ ↦ ε ^ 2 * I₂) 0 0 := by
    simpa using (hasDerivAt_pow 2 (0 : ℝ)).mul_const I₂
  have hd : HasDerivAt (fun ε : ℝ ↦ I₀ + (2 * ε) * I₁ + ε ^ 2 * I₂) (2 * I₁) 0 := by
    simpa using hd1.fun_add hd2
  have hIBP : 2 * I₁ = -2 * ∫ x in unitBox d, ⟪Laplacian.laplacian u x, φ x⟫_ℝ := by
    dsimp [I₁]
    rw [integral_unitBox_sum_inner_fderiv_eq_neg_laplacian hu hφ hbc]
    ring
  rw [← hIBP]
  exact hd.congr_of_eventuallyEq (Filter.Eventually.of_forall hpoly)

/-- Explicit smooth homogeneous-Neumann-BC witness on $[0, 1]$ showing $2 \Delta u(0) \neq
\Delta u(0)$, documenting the factor-of-two difference between $F[m] = \int |\nabla m|^2$
and $h_{\mathrm{eff}} = \Delta m$. -/
theorem exists_neumannBC_two_laplacian_ne_laplacian :
    ∃ u : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 3),
      ContDiff ℝ 2 u ∧ SatisfiesBoxNeumannBC u ∧
        2 • Laplacian.laplacian u 0 ≠ Laplacian.laplacian u 0 := by
  let e0 : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  let L : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (0 : Fin 1)).comp
      (WithLp.linearEquiv 2 ℝ (Fin 1 → ℝ)).toContinuousLinearEquiv.toContinuousLinearMap
  let u : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 3) :=
    fun x ↦ Real.cos (Real.pi * L x) • e0
  have hu : ContDiff ℝ 2 u :=
    ((Real.contDiff_cos.comp (contDiff_const.mul L.contDiff)).of_le le_top).smul contDiff_const
  have hfd : ∀ x : EuclideanSpace ℝ (Fin 1),
      fderiv ℝ u x = ((-Real.pi * Real.sin (Real.pi * L x)) • L).smulRight e0 := fun x ↦ by
    have hc : HasDerivAt (fun t : ℝ ↦ Real.cos (Real.pi * t))
        (-Real.pi * Real.sin (Real.pi * L x)) (L x) := by
      have h1 : HasDerivAt (fun t : ℝ ↦ Real.pi * t) Real.pi (L x) := by
        simpa using (hasDerivAt_id (L x)).const_mul Real.pi
      exact ((Real.hasDerivAt_cos (Real.pi * L x)).comp (L x) h1).congr_deriv (by ring)
    have hs : HasFDerivAt (fun y ↦ Real.cos (Real.pi * L y))
        ((-Real.pi * Real.sin (Real.pi * L x)) • L) x := by
      have hcomp := hc.hasFDerivAt.comp x L.hasFDerivAt
      have heq :
          (ContinuousLinearMap.toSpanSingleton ℝ (-Real.pi * Real.sin (Real.pi * L x))).comp L =
            (-Real.pi * Real.sin (Real.pi * L x)) • L := by
        ext v; simp [mul_comm]
      rwa [heq] at hcomp
    simpa [u] using (hs.smul_const e0).fderiv
  have hbc : SatisfiesBoxNeumannBC u := by
    intro x _ r hr
    fin_cases r
    rw [hfd x, ContinuousLinearMap.smulRight_apply, smul_apply]
    have hx0 : x.ofLp 0 = 0 ∨ x.ofLp 0 = 1 := hr
    rcases hx0 with h0 | h1
    · have hLx : L x = 0 := by simp [L, h0]
      simp [hLx]
    · have hLx : L x = 1 := by simp [L, h1]
      simp [hLx]
  have hlap0 : Laplacian.laplacian u 0 = (-(Real.pi ^ 2)) • e0 := by
    rw [laplacian_eq_sum_single_box, Fin.sum_univ_one]
    let e01 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    have hLe : L e01 = 1 := by simp [L, e01]
    have hfd_apply : ∀ y : EuclideanSpace ℝ (Fin 1),
        fderiv ℝ u y e01 = (-Real.pi * Real.sin (Real.pi * L y)) • e0 := fun y ↦ by
      rw [hfd y, ContinuousLinearMap.smulRight_apply, smul_apply, hLe]
      simp
    have hsin : HasDerivAt (fun t : ℝ ↦ -Real.pi * Real.sin (Real.pi * t))
        (-(Real.pi ^ 2) * Real.cos (Real.pi * L 0)) (L 0) := by
      have h1 : HasDerivAt (fun t : ℝ ↦ Real.pi * t) Real.pi (L 0) := by
        simpa using (hasDerivAt_id (L 0)).const_mul Real.pi
      exact (((Real.hasDerivAt_sin (Real.pi * L 0)).comp (L 0) h1).const_mul
        (-Real.pi)).congr_deriv (by ring)
    have h2 : HasFDerivAt (fun y ↦ fderiv ℝ u y e01)
        (((-(Real.pi ^ 2) * Real.cos (Real.pi * L 0)) • L).smulRight e0) 0 := by
      simp_rw [hfd_apply]
      have hsc : HasFDerivAt (fun y ↦ -Real.pi * Real.sin (Real.pi * L y))
          ((-(Real.pi ^ 2) * Real.cos (Real.pi * L 0)) • L) 0 := by
        have hcomp := hsin.hasFDerivAt.comp 0 L.hasFDerivAt
        have heq :
            (ContinuousLinearMap.toSpanSingleton ℝ
              (-(Real.pi ^ 2) * Real.cos (Real.pi * L 0))).comp L =
              (-(Real.pi ^ 2) * Real.cos (Real.pi * L 0)) • L := by
          ext v; simp [mul_comm]
        rwa [heq] at hcomp
      exact hsc.smul_const e0
    have hit : iteratedFDeriv ℝ 2 u 0 ![e01, e01] =
        fderiv ℝ (fun y ↦ fderiv ℝ u y e01) 0 e01 := by
      rw [iteratedFDeriv_two_apply]
      have hap := ((hu.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero
        0).hasFDerivAt.clm_apply (hasFDerivAt_const e01 0)
      simpa using (congrArg (fun K ↦ K e01) hap.fderiv).symm
    change iteratedFDeriv ℝ 2 u 0 ![e01, e01] = (-(Real.pi ^ 2)) • e0
    rw [hit, h2.fderiv, ContinuousLinearMap.smulRight_apply, smul_apply, hLe, map_zero L]
    simp
  refine ⟨u, hu, hbc, ?_⟩
  rw [hlap0]
  intro heq
  have hsub : (2 • (-(Real.pi ^ 2)) • e0) - ((-(Real.pi ^ 2)) • e0) = 0 := sub_eq_zero.mpr heq
  have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v.ofLp 0) hsub
  simp only [PiLp.sub_apply, PiLp.smul_apply, PiLp.zero_apply, e0, nsmul_eq_mul, smul_eq_mul,
    Nat.cast_ofNat] at hcoord
  have he0_0 : (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)).ofLp 0 = 1 := by simp
  rw [he0_0] at hcoord
  nlinarith [Real.pi_pos]

end BoxNeumannAndEnergy

section EnergyDissipation

private lemma deriv_uncurry_eq {d : ℕ}
    {m : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 3)}
    (hm : ContDiff ℝ 2 (Function.uncurry m)) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    deriv (fun s ↦ m s x) t = fderiv ℝ (Function.uncurry m) (t, x) (1, 0) := by
  have h1 : HasDerivAt (fun s : ℝ ↦ (s, x)) (1, 0) t :=
    (hasFDerivAt_prodMk_left t x).hasDerivAt
  exact ((hm.differentiable two_ne_zero (t, x)).hasFDerivAt.comp_hasDerivAt t h1).deriv

private lemma fderiv_slice_eq {d : ℕ}
    {m : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 3)}
    (hm : ContDiff ℝ 2 (Function.uncurry m)) (t : ℝ) (x v : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (m t) x v = fderiv ℝ (Function.uncurry m) (t, x) (0, v) := by
  have h2 := (hm.differentiable two_ne_zero (t, x)).hasFDerivAt.comp x
    (hasFDerivAt_prodMk_right t x)
  simpa [Function.comp_def] using congrArg (fun L ↦ L v) h2.fderiv

private lemma fderiv_deriv_slice_eq {d : ℕ}
    {m : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 3)}
    (hm : ContDiff ℝ 2 (Function.uncurry m)) (s : ℝ) (x v : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (fun y ↦ deriv (fun u ↦ m u y) s) x v =
      fderiv ℝ (fderiv ℝ (Function.uncurry m)) (s, x) (0, v) (1, 0) := by
  have hM_fd := (hm.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero (s, x)
  have hcong : (fun y ↦ deriv (fun u ↦ m u y) s) =
      fun y ↦ fderiv ℝ (Function.uncurry m) (s, y) (1, 0) :=
    funext fun y ↦ deriv_uncurry_eq hm s y
  have hR := (hM_fd.hasFDerivAt.clm_apply
    (hasFDerivAt_const ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin d))) (s, x))).comp x
    (hasFDerivAt_prodMk_right s x)
  rw [hcong]
  simpa [Function.comp_def] using congrArg (fun K ↦ K v) hR.fderiv

private lemma hasDerivAt_fderiv_slice {d : ℕ}
    {m : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 3)}
    (hm : ContDiff ℝ 2 (Function.uncurry m)) (s : ℝ) (x v : EuclideanSpace ℝ (Fin d)) :
    HasDerivAt (fun u ↦ fderiv ℝ (m u) x v)
      (fderiv ℝ (fun y ↦ deriv (fun u ↦ m u y) s) x v) s := by
  let M := Function.uncurry m
  have hM_fd := (hm.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero (s, x)
  have h1 : HasDerivAt (fun u : ℝ ↦ (u, x)) (1, 0) s :=
    (hasFDerivAt_prodMk_left s x).hasDerivAt
  have hL : HasDerivAt (fun u ↦ fderiv ℝ M (u, x) (0, v))
      (fderiv ℝ (fderiv ℝ M) (s, x) (1, 0) (0, v)) s := by
    simpa [Function.comp_def] using
      (hM_fd.hasFDerivAt.clm_apply
        (hasFDerivAt_const ((0 : ℝ), v) (s, x))).comp_hasDerivAt s h1
  have hsymm : fderiv ℝ (fderiv ℝ M) (s, x) (1, 0) (0, v) =
      fderiv ℝ (fderiv ℝ M) (s, x) (0, v) (1, 0) :=
    (hm.contDiffAt.isSymmSndFDerivAt (by simp)).eq (1, 0) (0, v)
  rw [hsymm, ← fderiv_deriv_slice_eq hm s x v] at hL
  exact hL.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u ↦ fderiv_slice_eq hm u x v)

private lemma continuous_gradNormSq_uncurry {d : ℕ}
    {m : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 3)}
    (hm_smooth : ContDiff ℝ 2 (Function.uncurry m)) :
    Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ gradNormSq (m p.1) p.2) := by
  have heq : (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ gradNormSq (m p.1) p.2) =
      fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
        ∑ r : Fin d, ‖fderiv ℝ (Function.uncurry m) p (0, EuclideanSpace.single r 1)‖ ^ 2 := by
    ext ⟨s, x⟩
    simp only [gradNormSq_def]
    exact Finset.sum_congr rfl fun r _ ↦ by rw [fderiv_slice_eq hm_smooth]
  rw [heq]
  exact continuous_finsetSum Finset.univ fun r _ ↦
    (((hm_smooth.fderiv_right (m := 1) le_rfl).continuous.clm_apply continuous_const).norm).pow 2

private lemma continuous_timeDerivGradNormSq_uncurry {d : ℕ}
    {m : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 3)}
    (hm_smooth : ContDiff ℝ 2 (Function.uncurry m)) :
    Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      2 * ∑ r : Fin d, ⟪fderiv ℝ (m p.1) p.2 (EuclideanSpace.single r 1),
        fderiv ℝ (fun y ↦ deriv (fun u ↦ m u y) p.1) p.2 (EuclideanSpace.single r 1)⟫_ℝ) := by
  have heq : (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      2 * ∑ r : Fin d, ⟪fderiv ℝ (m p.1) p.2 (EuclideanSpace.single r 1),
        fderiv ℝ (fun y ↦ deriv (fun u ↦ m u y) p.1) p.2 (EuclideanSpace.single r 1)⟫_ℝ) =
      fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
        2 * ∑ r : Fin d, ⟪fderiv ℝ (Function.uncurry m) p (0, EuclideanSpace.single r 1),
          fderiv ℝ (fderiv ℝ (Function.uncurry m)) p (0, EuclideanSpace.single r 1) (1, 0)⟫_ℝ := by
    ext ⟨s, x⟩
    congr 1
    exact Finset.sum_congr rfl fun r _ ↦ by
      rw [fderiv_slice_eq hm_smooth, fderiv_deriv_slice_eq hm_smooth]
  rw [heq]
  refine continuous_const.mul (continuous_finsetSum Finset.univ fun r _ ↦ ?_)
  have hc1 := (hm_smooth.fderiv_right (m := 1) le_rfl).continuous.clm_apply
    (continuous_const (y := (0, EuclideanSpace.single r 1)))
  have hc2 := (((hm_smooth.fderiv_right (m := 1) le_rfl).fderiv_right
    (m := 0) le_rfl).continuous.clm_apply
    (continuous_const (y := (0, EuclideanSpace.single r 1)))).clm_apply
    (continuous_const (y := (1, (0 : EuclideanSpace ℝ (Fin d)))))
  exact hc1.inner hc2

private lemma hasDerivAt_integral_unitBox_gradNormSq {d : ℕ}
    {m : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 3)}
    (hm_smooth : ContDiff ℝ 2 (Function.uncurry m)) (t : ℝ) :
    HasDerivAt (fun s ↦ ∫ x in unitBox d, gradNormSq (m s) x)
      (∫ x in unitBox d, 2 * ∑ r : Fin d, ⟪fderiv ℝ (m t) x (EuclideanSpace.single r 1),
        fderiv ℝ (fun y ↦ deriv (fun u ↦ m u y) t) x (EuclideanSpace.single r 1)⟫_ℝ) t := by
  have hF_cont := continuous_gradNormSq_uncurry hm_smooth
  have hD_cont := continuous_timeDerivGradNormSq_uncurry hm_smooth
  have hK_compact : IsCompact (Set.Icc (t - 1) (t + 1) ×ˢ unitBox d) :=
    isCompact_Icc.prod (isCompact_unitBox d)
  have hK_ne : (Set.Icc (t - 1) (t + 1) ×ˢ unitBox d).Nonempty :=
    ⟨(t, 0), ⟨by linarith, by linarith⟩, fun _ ↦ by simp⟩
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ p ∈ Set.Icc (t - 1) (t + 1) ×ˢ unitBox d,
      ‖2 * ∑ r : Fin d, ⟪fderiv ℝ (m p.1) p.2 (EuclideanSpace.single r 1),
        fderiv ℝ (fun y ↦ deriv (fun u ↦ m u y) p.1) p.2 (EuclideanSpace.single r 1)⟫_ℝ‖ ≤ C := by
    obtain ⟨pmax, -, hpmax⟩ := hK_compact.exists_isMaxOn hK_ne hD_cont.norm.continuousOn
    exact ⟨_, fun p hp ↦ hpmax hp⟩
  have h_diff : ∀ᵐ x ∂volume.restrict (unitBox d), ∀ s ∈ Set.Icc (t - 1) (t + 1),
      HasDerivAt (fun u ↦ gradNormSq (m u) x)
        (2 * ∑ r : Fin d, ⟪fderiv ℝ (m s) x (EuclideanSpace.single r 1),
          fderiv ℝ (fun y ↦ deriv (fun u ↦ m u y) s) x (EuclideanSpace.single r 1)⟫_ℝ) s :=
    Filter.Eventually.of_forall fun x s _ ↦ by
      have hsum : ∀ r : Fin d,
          HasDerivAt (fun u ↦ ‖fderiv ℝ (m u) x (EuclideanSpace.single r 1)‖ ^ 2)
            (2 * ⟪fderiv ℝ (m s) x (EuclideanSpace.single r 1),
              fderiv ℝ (fun y ↦ deriv (fun u ↦ m u y) s) x (EuclideanSpace.single r 1)⟫_ℝ) s :=
        fun r ↦ by
          have h1 := hasDerivAt_fderiv_slice hm_smooth s x (EuclideanSpace.single r 1)
          have h2 := h1.inner ℝ h1
          rw [real_inner_comm (fderiv ℝ (m s) x (EuclideanSpace.single r 1))] at h2
          simpa [real_inner_self_eq_norm_sq, two_mul] using h2
      have hsum_all : HasDerivAt
          (fun u ↦ ∑ r : Fin d, ‖fderiv ℝ (m u) x (EuclideanSpace.single r 1)‖ ^ 2)
          (∑ r : Fin d, 2 * ⟪fderiv ℝ (m s) x (EuclideanSpace.single r 1),
            fderiv ℝ (fun y ↦ deriv (fun u ↦ m u y) s) x (EuclideanSpace.single r 1)⟫_ℝ) s := by
        convert HasDerivAt.sum (u := Finset.univ) fun r _ ↦ hsum r using 1
        ext u
        exact (Finset.sum_apply u Finset.univ
          (fun r : Fin d ↦ fun v : ℝ ↦ ‖fderiv ℝ (m v) x (EuclideanSpace.single r 1)‖ ^ 2)).symm
      rw [← Finset.mul_sum] at hsum_all
      have hfun_eq : (fun u ↦ gradNormSq (m u) x) =
          fun u ↦ ∑ r : Fin d, ‖fderiv ℝ (m u) x (EuclideanSpace.single r 1)‖ ^ 2 :=
        funext fun u ↦ gradNormSq_def (m u) x
      rwa [hfun_eq]
  have h_bound : ∀ᵐ x ∂volume.restrict (unitBox d), ∀ s ∈ Set.Icc (t - 1) (t + 1),
      ‖2 * ∑ r : Fin d, ⟪fderiv ℝ (m s) x (EuclideanSpace.single r 1),
        fderiv ℝ (fun y ↦ deriv (fun u ↦ m u y) s) x (EuclideanSpace.single r 1)⟫_ℝ‖ ≤ C :=
    (ae_restrict_iff' (measurableSet_unitBox d)).mpr (Filter.Eventually.of_forall
      fun x hx s hs ↦ hC (s, x) ⟨hs, hx⟩)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun s x ↦ gradNormSq (m s) x)
    (F' := fun s x ↦ 2 * ∑ r : Fin d, ⟪fderiv ℝ (m s) x (EuclideanSpace.single r 1),
      fderiv ℝ (fun y ↦ deriv (fun u ↦ m u y) s) x (EuclideanSpace.single r 1)⟫_ℝ)
    (Icc_mem_nhds (by linarith) (by linarith))
    (Filter.Eventually.of_forall fun s ↦
      (hF_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    ((hF_cont.comp (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_compact
      (isCompact_unitBox d))
    (hD_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    h_bound (integrableOn_const (hs := (isCompact_unitBox d).measure_lt_top.ne)) h_diff).2

/-- Continuum Gibbs exchange energy dissipation law along any $C^2$ solution of the simplified
exchange LLG equation `\label{eq-5}` with homogeneous Neumann boundary conditions:
$\frac{\mathrm{d}}{\mathrm{d}t} F[m(t)] = -2 \alpha \int_{[0, 1]^d} \|m(t, x) \times
\Delta m(t, x)\|_2^2 \, \mathrm{d}x$. -/
theorem hasDerivAt_gibbsExchangeEnergy_of_isSimplifiedLLGSolution {d : ℕ}
    {m : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 3)} {α : ℝ}
    (hm : IsSimplifiedLLGSolution m α) (hm_smooth : ContDiff ℝ 2 (Function.uncurry m))
    (hm_bc : ∀ t, SatisfiesBoxNeumannBC (m t)) (t : ℝ) :
    HasDerivAt (fun s ↦ gibbsExchangeEnergy (m s))
      (-2 * α * ∫ x in unitBox d, ‖euclidCross (m t x) (Laplacian.laplacian (m t) x)‖ ^ 2) t := by
  have hm_slice : ContDiff ℝ 2 (m t) := hm_smooth.comp (contDiff_const.prodMk contDiff_id)
  have hderiv_slice : ContDiff ℝ 1 (fun y ↦ deriv (fun u ↦ m u y) t) := by
    have heq : (fun y ↦ deriv (fun u ↦ m u y) t) =
        fun y ↦ fderiv ℝ (Function.uncurry m) (t, y) (1, 0) :=
      funext fun y ↦ deriv_uncurry_eq hm_smooth t y
    rw [heq]
    exact ((hm_smooth.fderiv_right (m := 1) le_rfl).comp
      (contDiff_const.prodMk contDiff_id)).clm_apply contDiff_const
  have hderiv_int := hasDerivAt_integral_unitBox_gradNormSq hm_smooth t
  have hIBP := integral_unitBox_sum_inner_fderiv_eq_neg_laplacian hm_slice hderiv_slice (hm_bc t)
  have hRHS : (∫ x in unitBox d, 2 * ∑ r : Fin d, ⟪fderiv ℝ (m t) x (EuclideanSpace.single r 1),
      fderiv ℝ (fun y ↦ deriv (fun u ↦ m u y) t) x (EuclideanSpace.single r 1)⟫_ℝ) =
      -2 * α * ∫ x in unitBox d, ‖euclidCross (m t x) (Laplacian.laplacian (m t) x)‖ ^ 2 := by
    rw [integral_const_mul, hIBP]
    have hm_cont := (isSimplifiedLLGSolution_def m α).mp hm
    have hpt : (fun x ↦ ⟪Laplacian.laplacian (m t) x, deriv (fun s ↦ m s x) t⟫_ℝ) =
        fun x ↦ α * ‖euclidCross (m t x) (Laplacian.laplacian (m t) x)‖ ^ 2 := by
      ext x; rw [real_inner_comm, inner_deriv_hEff_of_isContinuousLLGSolution hm_cont]
    rw [hpt, integral_const_mul]
    ring
  rw [hRHS] at hderiv_int
  simpa only [gibbsExchangeEnergy_def] using hderiv_int

/-- Non-increasing Gibbs exchange energy along smooth Neumann-BC solutions of the simplified
exchange LLG equation for $\alpha \ge 0$. -/
theorem gibbsExchangeEnergy_antitone_of_isSimplifiedLLGSolution {d : ℕ}
    {m : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 3)} {α : ℝ}
    (hα : 0 ≤ α) (hm : IsSimplifiedLLGSolution m α)
    (hm_smooth : ContDiff ℝ 2 (Function.uncurry m)) (hm_bc : ∀ t, SatisfiesBoxNeumannBC (m t)) :
    Antitone (fun t ↦ gibbsExchangeEnergy (m t)) := by
  refine antitone_of_deriv_nonpos ?_ ?_
  · intro t
    exact (hasDerivAt_gibbsExchangeEnergy_of_isSimplifiedLLGSolution hm hm_smooth hm_bc
      t).differentiableAt
  · intro t
    rw [(hasDerivAt_gibbsExchangeEnergy_of_isSimplifiedLLGSolution hm hm_smooth hm_bc t).deriv]
    have hint : 0 ≤ ∫ x in unitBox d,
        ‖euclidCross (m t x) (Laplacian.laplacian (m t) x)‖ ^ 2 :=
      setIntegral_nonneg (measurableSet_unitBox d) fun x _ ↦ sq_nonneg _
    nlinarith

/-- Exact conservation of the Gibbs exchange energy along smooth Neumann-BC solutions of the
undamped exchange LLG equation (`\label{eq-alpha-0}`, $\alpha = 0$). -/
theorem gibbsExchangeEnergy_const_of_isUndampedLLGSolution {d : ℕ}
    {m : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 3)}
    (hm : IsUndampedLLGSolution m) (hm_smooth : ContDiff ℝ 2 (Function.uncurry m))
    (hm_bc : ∀ t, SatisfiesBoxNeumannBC (m t)) (t s : ℝ) :
    gibbsExchangeEnergy (m t) = gibbsExchangeEnergy (m s) := by
  have hm0 : IsSimplifiedLLGSolution m 0 := (isUndampedLLGSolution_def m).mp hm
  refine is_const_of_deriv_eq_zero (f := fun u ↦ gibbsExchangeEnergy (m u)) ?_ ?_ t s
  · intro u
    exact (hasDerivAt_gibbsExchangeEnergy_of_isSimplifiedLLGSolution hm0 hm_smooth hm_bc
      u).differentiableAt
  · intro u
    rw [(hasDerivAt_gibbsExchangeEnergy_of_isSimplifiedLLGSolution hm0 hm_smooth hm_bc u).deriv]
    ring

end EnergyDissipation

end Papers.arxiv_2602_12676
