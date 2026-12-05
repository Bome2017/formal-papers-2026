module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Murad Banaji, "On the computation of fold
   and cusp bifurcations in mass action networks via dual equations", arXiv:2609.07265,
   https://arxiv.org/abs/2609.07265. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_07265.AlternativeDerivatives

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Alternative Equations: Equilibrium Bijection, Kernel Isomorphism, and Special Cases

Formalization of Theorem `\label{thm:degensolvability}` and Remark `\label{remspecial}` of Section
4.4 (*The alternative equations*) of Murad Banaji, *"On the computation of fold and cusp
bifurcations in mass action networks via dual equations"* (`arXiv:2609.07265`), under standard Lean
axioms inside `namespace Papers.arxiv_2609_07265`.

## Main declarations
- `equilibriumParam_mapsTo_equilibria`, `equilibriumParamInv`, `equilibriumParam_bijOn`,
  `equilibriumParamInv_rightInv`: bijection between zeros of `altEqBlockMap` on
  $Y \times \mathbb{R}^{d_Q}_+$ and positive equilibria of `M` on the stoichiometric class $S_K$,
  together with the explicit inverse map.
- `ker_stateJac_altEqBlockMap_equiv`, `coe_ker_stateJac_altEqBlockMap_equiv`,
  `ker_stateJac_altEqMap_equiv`, `satisfiesB0_altEqMap_iff_altEqBlockMap`,
  `satisfiesB0_stoichRestrictedMap_iff_altEqBlockMap`,
  `satisfiesB0_stoichRestrictedMap_iff_altEqMap`: linear isomorphism
  $\ker J^{(f_K)} \simeq_{\mathbb{R}} \ker J^{(g)} \cap \mathrm{im}\,\Gamma$ induced by
  $J^{(F)} = \partial_{(\alpha,\mu)} F(\alpha_0, \mu_0, \kappa_0)$ and Condition B0 transfer.
- `IsPIndependentSources`, `altEqBlockMap_eq_zero_iff_of_isPIndependentSources`,
  `isPOverdetermined_or_isPIndependentSources_of_stoichiometricRank_add_eq`,
  `equilibriumParam_eq_of_sourceRank_eq`, `isPOverdetermined_or_sourceRank_eq_of_isFullRankNetwork`,
  `not_satisfiesB0_altEqBlockMap_of_isPIndependentSources_of_isFullRankNetwork`: special cases
  with empty dual matrices $W$, $Q$, or $Z$.

## Source correspondence
- `FoldCusp.tex` (`arXiv:2609.07265`), Section 4.4 (lines 685–738):
  Theorem `\label{thm:degensolvability}` and Remark `\label{remspecial}`.

## Formalization Notes
None.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_07265

open Filter Finset Matrix ODE Set Topology
open scoped ContDiff Matrix

/-! ## Bijection and Kernel Isomorphism -/

section DegenSolvability

variable {n m p dα dW dQ dZ : ℕ} {κ R : Type*}
  {M : MassActionNetwork (Fin n) κ (Fin m) R} {P : ReactionPartition m p}

private lemma log_vecMatPow {d k : ℕ} {x : Fin d → ℝ} (hx : x ∈ PosOrthant d)
    (A : Matrix (Fin k) (Fin d) ℝ) :
    (fun r ↦ Real.log (vecMatPow x A r)) = A *ᵥ (fun j ↦ Real.log (x j)) := by
  ext r; rw [vecMatPow_apply, powerLawMonomial_eq_exp_sum_log (A r) (mem_posOrthant_iff.mp hx),
    Real.log_exp]; rfl

private lemma vecMatPow_eq_iff_mulVec_log_eq_zero {d k : ℕ} {a b : Fin d → ℝ}
    (ha : a ∈ PosOrthant d) (hb : b ∈ PosOrthant d) (A : Matrix (Fin k) (Fin d) ℝ) :
    vecMatPow a A = vecMatPow b A ↔ A *ᵥ (fun j ↦ Real.log (a j / b j)) = 0 := by
  have hlog_div : (fun j ↦ Real.log (a j / b j)) =
      (fun j ↦ Real.log (a j)) - fun j ↦ Real.log (b j) := by
    ext j; exact Real.log_div (posOrthant_ne_zero ha j) (posOrthant_ne_zero hb j)
  rw [hlog_div, Matrix.mulVec_sub, sub_eq_zero, ← log_vecMatPow ha A, ← log_vecMatPow hb A]
  refine ⟨fun h ↦ by rw [h], fun h ↦ funext fun r ↦ ?_⟩
  exact Real.log_injOn_pos (vecMatPow_pos ha A r) (vecMatPow_pos hb A r) (congrFun h r)

private lemma log_equilibriumParam_eq {CS : FluxCrossSection M P dα}
    (G : Matrix (Fin n ⊕ Fin p) (Fin m) ℝ) (Q : Matrix (Fin n ⊕ Fin p) (Fin dQ) ℝ)
    {α : Fin dα → ℝ} {μ : Fin dQ → ℝ} {k₀ : Fin m → ℝ}
    (hα : α ∈ CS.domain) (hμ : μ ∈ PosOrthant dQ) (hk₀ : k₀ ∈ PosOrthant m) :
    topGenInverse G *ᵥ (fun j ↦ Real.log (CS.toFun α j / k₀ j)) +
        topSourceKernel Q *ᵥ (fun l ↦ Real.log (μ l)) =
      fun i ↦ Real.log (equilibriumParam CS G Q (α, μ) k₀ i) := by
  have hdiv : CS.toFun α / k₀ ∈ PosOrthant m :=
    div_mem_posOrthant (CS.toFun_mem_posOrthant hα) hk₀
  have hGlog := log_vecMatPow hdiv (topGenInverse G)
  have hQlog := log_vecMatPow hμ (topSourceKernel Q)
  change topGenInverse G *ᵥ (fun j ↦ Real.log ((CS.toFun α / k₀) j)) + _ = _
  rw [← hGlog, ← hQlog]
  ext i
  rw [Pi.add_apply, ← Real.log_mul (vecMatPow_ne_zero hdiv _ i) (vecMatPow_ne_zero hμ _ i),
    equilibriumParam_apply]

private lemma flux_ray_of_solvability_eq {CS : FluxCrossSection M P dα}
    {W : Matrix (Fin dW) (Fin m) ℝ} {G : Matrix (Fin n ⊕ Fin p) (Fin m) ℝ}
    {Q : Matrix (Fin n ⊕ Fin p) (Fin dQ) ℝ}
    (hW : IsSolvabilityMatrix M P W) (hQ : IsSourceKernelMatrix M P Q)
    (hG : IsAugGenInverse M P G) {α : Fin dα → ℝ} {μ : Fin dQ → ℝ} {k₀ : Fin m → ℝ}
    (hα : α ∈ CS.domain) (hμ : μ ∈ PosOrthant dQ) (hk₀ : k₀ ∈ PosOrthant m)
    (hsolv : vecMatPow (CS.toFun α) W = vecMatPow k₀ W) :
    ∃ lam ∈ PosOrthant p,
      k₀ * vecMatPow (equilibriumParam CS G Q (α, μ) k₀) (exponentMatrixReal M) =
        (P.partMatrix *ᵥ lam) * CS.toFun α := by
  set x := equilibriumParam CS G Q (α, μ) k₀
  have hx_pos : x ∈ PosOrthant n := equilibriumParam_mem_posOrthant CS G Q hα hμ hk₀
  have hc_pos : CS.toFun α ∈ PosOrthant m := CS.toFun_mem_posOrthant hα
  have hWu := (vecMatPow_eq_iff_mulVec_log_eq_zero hc_pos hk₀ W).mp hsolv
  obtain ⟨t, ht⟩ := exists_part_eq_of_genInverse_add_kernel hQ hG
    ((hW.mulVec_eq_zero_iff _).mp hWu) (log_equilibriumParam_eq G Q hα hμ hk₀)
  refine ⟨fun i ↦ Real.exp (-t i), mem_posOrthant_iff.mpr fun _ ↦ Real.exp_pos _, ?_⟩
  ext j
  have hj := congrFun ht j
  rw [Real.log_div (posOrthant_ne_zero hc_pos j) (posOrthant_ne_zero hk₀ j)] at hj
  have hexp := congrArg Real.exp hj
  rw [Real.exp_sub, Real.exp_log (mem_posOrthant_iff.mp hc_pos j),
    Real.exp_log (mem_posOrthant_iff.mp hk₀ j), Pi.add_apply, Real.exp_add] at hexp
  have hpow : Real.exp ((exponentMatrixReal M *ᵥ fun i ↦ Real.log (x i)) j) =
      vecMatPow x (exponentMatrixReal M) j := by
    rw [vecMatPow_apply, powerLawMonomial_eq_exp_sum_log _ (mem_posOrthant_iff.mp hx_pos)]; rfl
  have hpt : (P.partMatrix *ᵥ fun i ↦ Real.exp (-t i)) j =
      (Real.exp ((P.partMatrix *ᵥ t) j))⁻¹ := by
    rw [P.partMatrix_mulVec_apply, P.partMatrix_mulVec_apply, Real.exp_neg]
  rw [hpow] at hexp
  simp only [Pi.mul_apply, hpt]
  have hkj := posOrthant_ne_zero hk₀ j
  have het := (Real.exp_pos ((P.partMatrix *ᵥ t) j)).ne'
  have hmul : CS.toFun α j =
      k₀ j * (vecMatPow x (exponentMatrixReal M) j * Real.exp ((P.partMatrix *ᵥ t) j)) := by
    have := (div_eq_iff hkj).mp hexp; linarith
  field_simp [het]; linarith

/-- Forward mapping property: every zero `(α, μ)` of `altEqBlockMap CS W G Q Z K (·, k₀)` on
`Y × ℝ^{dQ}_+` maps under `equilibriumParam` to a positive equilibrium of `M` on the
stoichiometric class `posStoichClass Z K`. -/
theorem equilibriumParam_mapsTo_equilibria (hfac : NetworkFactorsOver M P)
    (CS : FluxCrossSection M P dα) {W : Matrix (Fin dW) (Fin m) ℝ}
    {G : Matrix (Fin n ⊕ Fin p) (Fin m) ℝ} {Q : Matrix (Fin n ⊕ Fin p) (Fin dQ) ℝ}
    {Z : Matrix (Fin dZ) (Fin n) ℝ} (K : Fin dZ → ℝ)
    (hW : IsSolvabilityMatrix M P W) (hQ : IsSourceKernelMatrix M P Q)
    (hG : IsAugGenInverse M P G) {k₀ : Fin m → ℝ} (hk₀ : k₀ ∈ PosOrthant m) :
    Set.MapsTo (fun y ↦ equilibriumParam CS G Q y k₀)
      {y ∈ CS.domain ×ˢ PosOrthant dQ | altEqBlockMap CS W G Q Z K (y, k₀) = 0}
      {x ∈ posStoichClass Z K | massActionMap M (x, k₀) = 0} := by
  rintro ⟨α, μ⟩ ⟨⟨hα, hμ⟩, hzero⟩
  rcases (altEqBlockMap_eq_zero_iff CS W G Q Z K (α, μ) k₀).mp hzero with ⟨hsolv, hcons⟩
  obtain ⟨lam, -, hflux⟩ := flux_ray_of_solvability_eq hW hQ hG hα hμ hk₀ hsolv
  refine ⟨(mem_posStoichClass_iff Z K _).mpr
    ⟨equilibriumParam_mem_posOrthant CS G Q hα hμ hk₀, hcons⟩, ?_⟩
  rw [massActionMap_eq_mulVec, hflux]
  exact hfac.mulVec_partMatrix_mul_eq_zero lam (CS.stoichiometricMatrix_mulVec_toFun hα)

/-- Explicit inverse map $x \mapsto (\alpha(x), \mu(x))$ from positive equilibria of `M` to
`CS.domain ×ˢ PosOrthant dQ`. -/
def equilibriumParamInv (CS : FluxCrossSection M P dα)
    (G : Matrix (Fin n ⊕ Fin p) (Fin m) ℝ) (Q : Matrix (Fin n ⊕ Fin p) (Fin dQ) ℝ)
    (k₀ : Fin m → ℝ) (x : Fin n → ℝ) : (Fin dα → ℝ) × (Fin dQ → ℝ) := by
  classical
  exact if h : k₀ * vecMatPow x (exponentMatrixReal M) ∈ posFluxCone M then
    let α := (CS.ray_decomp_toFun h).choose.1
    let rhs := (fun i ↦ Real.log (x i)) -
      topGenInverse G *ᵥ (fun j ↦ Real.log (CS.toFun α j / k₀ j))
    let μ := fun l ↦ Real.exp (if hv : ∃ v : Fin dQ → ℝ, topSourceKernel Q *ᵥ v = rhs then
      hv.choose l else 0)
    (α, μ)
  else (0, 1)

/-- Bijection between the zero set of `altEqBlockMap CS W G Q Z K (·, k₀)` in
`CS.domain ×ˢ PosOrthant dQ` and the set of positive equilibria of `M` on `posStoichClass Z K`. -/
theorem equilibriumParam_bijOn (hfac : NetworkFactorsOver M P) (CS : FluxCrossSection M P dα)
    {W : Matrix (Fin dW) (Fin m) ℝ} {G : Matrix (Fin n ⊕ Fin p) (Fin m) ℝ}
    {Q : Matrix (Fin n ⊕ Fin p) (Fin dQ) ℝ} {Z : Matrix (Fin dZ) (Fin n) ℝ} (K : Fin dZ → ℝ)
    (hW : IsSolvabilityMatrix M P W) (hQ : IsSourceKernelMatrix M P Q)
    (hG : IsAugGenInverse M P G) {k₀ : Fin m → ℝ} (hk₀ : k₀ ∈ PosOrthant m) :
    Set.BijOn (fun y ↦ equilibriumParam CS G Q y k₀)
      {y ∈ CS.domain ×ˢ PosOrthant dQ | altEqBlockMap CS W G Q Z K (y, k₀) = 0}
      {x ∈ posStoichClass Z K | massActionMap M (x, k₀) = 0} := by
  refine ⟨equilibriumParam_mapsTo_equilibria hfac CS K hW hQ hG hk₀, ?_, ?_⟩
  · rintro ⟨α₁, μ₁⟩ ⟨⟨hα₁, hμ₁⟩, hzero₁⟩ ⟨α₂, μ₂⟩ ⟨⟨hα₂, hμ₂⟩, hzero₂⟩ heq
    set x := equilibriumParam CS G Q (α₁, μ₁) k₀
    have hx_pos := equilibriumParam_mem_posOrthant CS G Q hα₁ hμ₁ hk₀
    obtain ⟨lam₁, hlam₁, hf₁⟩ := flux_ray_of_solvability_eq hW hQ hG hα₁ hμ₁ hk₀
      ((altEqBlockMap_eq_zero_iff CS W G Q Z K (α₁, μ₁) k₀).mp hzero₁).1
    obtain ⟨lam₂, hlam₂, hf₂⟩ := flux_ray_of_solvability_eq hW hQ hG hα₂ hμ₂ hk₀
      ((altEqBlockMap_eq_zero_iff CS W G Q Z K (α₂, μ₂) k₀).mp hzero₂).1
    have hcone := equilibriumFlux_mem_posFluxCone hx_pos hk₀
      (equilibriumParam_mapsTo_equilibria hfac CS K hW hQ hG hk₀ ⟨⟨hα₁, hμ₁⟩, hzero₁⟩).2
    obtain ⟨_, -, huniq⟩ := CS.ray_decomp_toFun hcone
    have hα_eq : α₁ = α₂ := congrArg Prod.fst <|
      (huniq (α₁, lam₁) ⟨hα₁, hlam₁, hf₁⟩).trans
        (huniq (α₂, lam₂) ⟨hα₂, hlam₂, by rwa [show equilibriumParam CS G Q (α₂, μ₂) k₀ = x from
          heq.symm] at hf₂⟩).symm
    subst hα_eq
    have hQeq := add_left_cancel ((log_equilibriumParam_eq G Q hα₁ hμ₁ hk₀).trans
      (by rw [show equilibriumParam CS G Q (α₁, μ₁) k₀ = equilibriumParam CS G Q (α₁, μ₂) k₀ from
        heq]; exact (log_equilibriumParam_eq G Q hα₂ hμ₂ hk₀).symm))
    have hlog_eq := hQ.topSourceKernel_mulVec_injective hQeq
    exact Prod.ext rfl (funext fun l ↦ Real.log_injOn_pos (mem_posOrthant_iff.mp hμ₁ l)
      (mem_posOrthant_iff.mp hμ₂ l) (congrFun hlog_eq l))
  · intro x ⟨hx_sc, heq⟩
    rcases (mem_posStoichClass_iff Z K x).mp hx_sc with ⟨hx_pos, hZx⟩
    obtain ⟨⟨α, lam⟩, ⟨hα, hlam, hflux⟩, -⟩ :=
      CS.ray_decomp_toFun (equilibriumFlux_mem_posFluxCone hx_pos hk₀ heq)
    have hc_pos := CS.toFun_mem_posOrthant hα
    have hlog_u : (fun j ↦ Real.log (CS.toFun α j / k₀ j)) =
        exponentMatrixReal M *ᵥ (fun i ↦ Real.log (x i)) +
          P.partMatrix *ᵥ (fun i ↦ -Real.log (lam i)) := by
      ext j
      have hj := congrFun hflux j
      have hlj : 0 < (P.partMatrix *ᵥ lam) j := by
        rw [P.partMatrix_mulVec_apply]; exact mem_posOrthant_iff.mp hlam _
      have hdiv : CS.toFun α j / k₀ j =
          vecMatPow x (exponentMatrixReal M) j / (P.partMatrix *ᵥ lam) j := by
        have hkj := posOrthant_ne_zero hk₀ j; have hln := hlj.ne'
        simp only [Pi.mul_apply] at hj; field_simp; linarith
      rw [hdiv, Real.log_div (vecMatPow_ne_zero hx_pos _ j) hlj.ne',
        vecMatPow_apply, powerLawMonomial_eq_exp_sum_log _ (mem_posOrthant_iff.mp hx_pos),
        Real.log_exp, P.partMatrix_mulVec_apply, Pi.add_apply, P.partMatrix_mulVec_apply]
      change (exponentMatrixReal M *ᵥ fun i ↦ Real.log (x i)) j - Real.log (lam (P.blockOf j)) =
        (exponentMatrixReal M *ᵥ fun i ↦ Real.log (x i)) j + -Real.log (lam (P.blockOf j))
      ring
    have hsolv : vecMatPow (CS.toFun α) W = vecMatPow k₀ W := by
      rw [vecMatPow_eq_iff_mulVec_log_eq_zero hc_pos hk₀ W, hlog_u]
      exact (hW.mulVec_eq_zero_iff _).mpr
        ⟨Sum.elim (fun i ↦ Real.log (x i)) (fun i ↦ -Real.log (lam i)), by simp⟩
    obtain ⟨v, hv_eq, -⟩ := existsUnique_kernel_of_genInverse_add hQ hG
      (fun i ↦ Real.log (x i)) (fun i ↦ -Real.log (lam i))
    let μ : Fin dQ → ℝ := fun l ↦ Real.exp (v l)
    have hμ_pos : μ ∈ PosOrthant dQ := mem_posOrthant_iff.mpr fun _ ↦ Real.exp_pos _
    have hFx : equilibriumParam CS G Q (α, μ) k₀ = x := by
      ext i
      have hi : Real.log (equilibriumParam CS G Q (α, μ) k₀ i) = Real.log (x i) := by
        have hlogF := congrFun (log_equilibriumParam_eq G Q hα hμ_pos hk₀).symm i
        rw [hlogF, show (fun l ↦ Real.log (μ l)) = v from funext fun l ↦ Real.log_exp (v l),
          hlog_u, hv_eq]
      exact Real.log_injOn_pos
        (mem_posOrthant_iff.mp (equilibriumParam_mem_posOrthant CS G Q hα hμ_pos hk₀) i)
        (mem_posOrthant_iff.mp hx_pos i) hi
    refine ⟨(α, μ), ⟨⟨hα, hμ_pos⟩, ?_⟩, hFx⟩
    rw [altEqBlockMap_eq_zero_iff, hFx]; exact ⟨hsolv, hZx⟩

/-- Inverse identity on the positive equilibrium locus: `equilibriumParamInv` returns the unique
zero of `altEqBlockMap CS W G Q Z K (·, k₀)` mapping to `x` under `equilibriumParam`. -/
theorem equilibriumParamInv_rightInv (hfac : NetworkFactorsOver M P) (CS : FluxCrossSection M P dα)
    {W : Matrix (Fin dW) (Fin m) ℝ} {G : Matrix (Fin n ⊕ Fin p) (Fin m) ℝ}
    {Q : Matrix (Fin n ⊕ Fin p) (Fin dQ) ℝ} {Z : Matrix (Fin dZ) (Fin n) ℝ} (K : Fin dZ → ℝ)
    (hW : IsSolvabilityMatrix M P W) (hQ : IsSourceKernelMatrix M P Q)
    (hG : IsAugGenInverse M P G) {k₀ : Fin m → ℝ} (hk₀ : k₀ ∈ PosOrthant m)
    {x : Fin n → ℝ} (hx : x ∈ posStoichClass Z K) (heq : massActionMap M (x, k₀) = 0) :
    equilibriumParamInv CS G Q k₀ x ∈ CS.domain ×ˢ PosOrthant dQ ∧
      altEqBlockMap CS W G Q Z K (equilibriumParamInv CS G Q k₀ x, k₀) = 0 ∧
      equilibriumParam CS G Q (equilibriumParamInv CS G Q k₀ x) k₀ = x := by
  obtain ⟨⟨α, μ⟩, ⟨⟨hα, hμ⟩, hzero⟩, hFx⟩ :=
    (equilibriumParam_bijOn hfac CS K hW hQ hG hk₀).2.2 ⟨hx, heq⟩
  have hinv_eq : equilibriumParamInv CS G Q k₀ x = (α, μ) := by
    classical
    have hx_pos := ((mem_posStoichClass_iff Z K x).mp hx).1
    have hcone := equilibriumFlux_mem_posFluxCone hx_pos hk₀ heq
    obtain ⟨lam, hlam, hflux⟩ := flux_ray_of_solvability_eq hW hQ hG hα hμ hk₀
      ((altEqBlockMap_eq_zero_iff CS W G Q Z K (α, μ) k₀).mp hzero).1
    have hFx' : equilibriumParam CS G Q (α, μ) k₀ = x := hFx
    rw [hFx'] at hflux
    have hα_eq : (CS.ray_decomp_toFun hcone).choose.1 = α :=
      congrArg Prod.fst ((CS.ray_decomp_toFun hcone).choose_spec.2 (α, lam)
        ⟨hα, hlam, hflux⟩).symm
    have hrhs : topSourceKernel Q *ᵥ (fun r ↦ Real.log (μ r)) =
        (fun i ↦ Real.log (x i)) -
          topGenInverse G *ᵥ (fun j ↦ Real.log (CS.toFun (CS.ray_decomp_toFun hcone).choose.1 j /
            k₀ j)) := by
      rw [hα_eq, eq_sub_iff_add_eq', ← hFx']; exact log_equilibriumParam_eq G Q hα hμ hk₀
    have hex : ∃ v : Fin dQ → ℝ, topSourceKernel Q *ᵥ v =
        (fun i ↦ Real.log (x i)) -
          topGenInverse G *ᵥ (fun j ↦ Real.log (CS.toFun (CS.ray_decomp_toFun hcone).choose.1 j /
            k₀ j)) := ⟨fun r ↦ Real.log (μ r), hrhs⟩
    dsimp only [equilibriumParamInv]
    simp only [hcone, ↓reduceDIte]
    refine Prod.ext hα_eq (funext fun l ↦ ?_)
    simp only [hex, ↓reduceDIte]
    have hv_eq : hex.choose = fun r ↦ Real.log (μ r) :=
      hQ.topSourceKernel_mulVec_injective (hex.choose_spec.trans hrhs.symm)
    rw [hv_eq, Real.exp_log (mem_posOrthant_iff.mp hμ l)]
  rw [hinv_eq]
  exact ⟨⟨hα, hμ⟩, hzero, hFx⟩

private lemma fderiv_equilibriumParam_mapsTo_ker (hfac : NetworkFactorsOver M P)
    (CS : FluxCrossSection M P dα) {W : Matrix (Fin dW) (Fin m) ℝ}
    {G : Matrix (Fin n ⊕ Fin p) (Fin m) ℝ} {Q : Matrix (Fin n ⊕ Fin p) (Fin dQ) ℝ}
    {Z : Matrix (Fin dZ) (Fin n) ℝ} (K : Fin dZ → ℝ)
    (hW : IsSolvabilityMatrix M P W) (hQ : IsSourceKernelMatrix M P Q)
    (hG : IsAugGenInverse M P G) (hZ : IsConservationMatrix M Z)
    {α₀ : Fin dα → ℝ} {μ₀ : Fin dQ → ℝ} {k₀ : Fin m → ℝ}
    (hα₀ : α₀ ∈ CS.domain) (hμ₀ : μ₀ ∈ PosOrthant dQ) (hk₀ : k₀ ∈ PosOrthant m)
    (hzero : altEqBlockMap CS W G Q Z K ((α₀, μ₀), k₀) = 0) :
    ∀ q ∈ LinearMap.ker (stateJac (altEqBlockMap CS W G Q Z K) ((α₀, μ₀), k₀)).toLinearMap,
      (fderiv ℝ (fun y ↦ equilibriumParam CS G Q y k₀) (α₀, μ₀)).toLinearMap q ∈
        LinearMap.ker
          (stateJac (massActionMap M) (equilibriumParam CS G Q (α₀, μ₀) k₀, k₀)).toLinearMap ⊓
          M.stoichiometricSubspace ℝ := by
  set x₀ : Fin n → ℝ := equilibriumParam CS G Q (α₀, μ₀) k₀
  set cHat₀ : Fin m → ℝ := CS.toFun α₀
  set c₀ : Fin m → ℝ := k₀ * vecMatPow x₀ (exponentMatrixReal M)
  have hx₀_pos := equilibriumParam_mem_posOrthant CS G Q (y := (α₀, μ₀)) hα₀ hμ₀ hk₀
  have hcHat₀_pos := CS.toFun_mem_posOrthant hα₀
  have hmap := equilibriumParam_mapsTo_equilibria hfac CS K hW hQ hG hk₀ ⟨⟨hα₀, hμ₀⟩, hzero⟩
  have hc₀_cone := equilibriumFlux_mem_posFluxCone hx₀_pos hk₀ hmap.2
  obtain ⟨lam₀, -, hlam₀⟩ := flux_ray_of_solvability_eq hW hQ hG hα₀ hμ₀ hk₀
    ((altEqBlockMap_eq_zero_iff CS W G Q Z K (α₀, μ₀) k₀).mp hzero).1
  intro q hq
  have hJq : stateJac (altEqBlockMap CS W G Q Z K) ((α₀, μ₀), k₀) q = 0 := hq
  rw [stateJac_altEqBlockMap CS W G Q Z K hα₀ hμ₀ hk₀ q, Prod.mk_eq_zero] at hJq
  have hWv : W *ᵥ (CS.linPart q.1 / cHat₀) = 0 := by
    ext r; exact (mul_eq_zero.mp (congrFun hJq.1 r)).resolve_left
      (vecMatPow_ne_zero hcHat₀_pos W r)
  have hqHat_eq : fderiv ℝ (fun y ↦ equilibriumParam CS G Q y k₀) (α₀, μ₀) q =
      x₀ * (topGenInverse G *ᵥ (CS.linPart q.1 / cHat₀) + topSourceKernel Q *ᵥ (q.2 / μ₀)) :=
    fderiv_equilibriumParam_fst CS G Q hα₀ hμ₀ hk₀ q
  have hdiv : fderiv ℝ (fun y ↦ equilibriumParam CS G Q y k₀) (α₀, μ₀) q / x₀ =
      topGenInverse G *ᵥ (CS.linPart q.1 / cHat₀) + topSourceKernel Q *ᵥ (q.2 / μ₀) := by
    ext i; rw [Pi.div_apply, hqHat_eq, Pi.mul_apply,
      mul_div_cancel_left₀ _ (posOrthant_ne_zero hx₀_pos i)]
  obtain ⟨t, ht⟩ := exists_part_eq_of_genInverse_add_kernel hQ hG
    ((hW.mulVec_eq_zero_iff _).mp hWv) hdiv.symm
  refine ⟨?_, (hZ.mulVec_eq_zero_iff _).mp (hqHat_eq ▸ hJq.2)⟩
  change stateJac (massActionMap M) (x₀, k₀)
    (fderiv ℝ (fun y ↦ equilibriumParam CS G Q y k₀) (α₀, μ₀) q) = 0
  rw [stateJac_massActionMap M hx₀_pos k₀]
  have hAv : c₀ * (exponentMatrixReal M *ᵥ
      (fderiv ℝ (fun y ↦ equilibriumParam CS G Q y k₀) (α₀, μ₀) q / x₀)) =
      (P.partMatrix *ᵥ lam₀) * CS.linPart q.1 - (P.partMatrix *ᵥ t) * c₀ := by
    ext j
    have hj := congrFun ht j
    have hc0j : c₀ j = (P.partMatrix *ᵥ lam₀) j * cHat₀ j := congrFun hlam₀ j
    have hcj : cHat₀ j ≠ 0 := posOrthant_ne_zero hcHat₀_pos j
    simp only [Pi.mul_apply, Pi.sub_apply, Pi.add_apply, Pi.div_apply] at hj ⊢
    rw [hc0j, (div_eq_iff hcj).mp hj]; ring
  change M.stoichiometricMatrixRing ℝ *ᵥ (c₀ * (exponentMatrixReal M *ᵥ _)) = 0
  rw [hAv, Matrix.mulVec_sub,
    hfac.mulVec_partMatrix_mul_eq_zero lam₀ (CS.stoichiometricMatrix_mulVec_linPart q.1),
    hfac.mulVec_partMatrix_mul_eq_zero t (mem_posFluxCone_iff.mp hc₀_cone).2, sub_self]

private lemma fderiv_equilibriumParam_restrict_bijective (hfac : NetworkFactorsOver M P)
    (CS : FluxCrossSection M P dα) {W : Matrix (Fin dW) (Fin m) ℝ}
    {G : Matrix (Fin n ⊕ Fin p) (Fin m) ℝ} {Q : Matrix (Fin n ⊕ Fin p) (Fin dQ) ℝ}
    {Z : Matrix (Fin dZ) (Fin n) ℝ} (K : Fin dZ → ℝ)
    (hW : IsSolvabilityMatrix M P W) (hQ : IsSourceKernelMatrix M P Q)
    (hG : IsAugGenInverse M P G) (hZ : IsConservationMatrix M Z)
    {α₀ : Fin dα → ℝ} {μ₀ : Fin dQ → ℝ} {k₀ : Fin m → ℝ}
    (hα₀ : α₀ ∈ CS.domain) (hμ₀ : μ₀ ∈ PosOrthant dQ) (hk₀ : k₀ ∈ PosOrthant m)
    (hzero : altEqBlockMap CS W G Q Z K ((α₀, μ₀), k₀) = 0) :
    Function.Bijective
      ((fderiv ℝ (fun y ↦ equilibriumParam CS G Q y k₀) (α₀, μ₀)).toLinearMap.restrict
        (fderiv_equilibriumParam_mapsTo_ker hfac CS K hW hQ hG hZ hα₀ hμ₀ hk₀ hzero)) := by
  set x₀ : Fin n → ℝ := equilibriumParam CS G Q (α₀, μ₀) k₀
  set cHat₀ : Fin m → ℝ := CS.toFun α₀
  set c₀ : Fin m → ℝ := k₀ * vecMatPow x₀ (exponentMatrixReal M)
  have hx₀_pos := equilibriumParam_mem_posOrthant CS G Q (y := (α₀, μ₀)) hα₀ hμ₀ hk₀
  have hcHat₀_pos := CS.toFun_mem_posOrthant hα₀
  have hlam₀_ex := flux_ray_of_solvability_eq hW hQ hG hα₀ hμ₀ hk₀
    ((altEqBlockMap_eq_zero_iff CS W G Q Z K (α₀, μ₀) k₀).mp hzero).1
  refine ⟨?_, ?_⟩
  · rw [injective_iff_map_eq_zero]; rintro ⟨⟨q₁, q₂⟩, hq⟩ hφ0
    have hJF0 : fderiv ℝ (fun y ↦ equilibriumParam CS G Q y k₀) (α₀, μ₀) (q₁, q₂) = 0 :=
      congrArg Subtype.val hφ0
    have hJq : stateJac (altEqBlockMap CS W G Q Z K) ((α₀, μ₀), k₀) (q₁, q₂) = 0 := hq
    rw [stateJac_altEqBlockMap CS W G Q Z K hα₀ hμ₀ hk₀ (q₁, q₂), Prod.mk_eq_zero] at hJq
    have hWv : W *ᵥ (CS.linPart q₁ / cHat₀) = 0 := by
      ext r; exact (mul_eq_zero.mp (congrFun hJq.1 r)).resolve_left
        (vecMatPow_ne_zero hcHat₀_pos W r)
    have hGsum : topGenInverse G *ᵥ (CS.linPart q₁ / cHat₀) +
        topSourceKernel Q *ᵥ (q₂ / μ₀) = 0 := by
      rw [fderiv_equilibriumParam_fst CS G Q hα₀ hμ₀ hk₀ (q₁, q₂)] at hJF0
      ext i; exact (mul_eq_zero.mp (congrFun hJF0 i)).resolve_left (posOrthant_ne_zero hx₀_pos i)
    obtain ⟨t, ht⟩ := exists_part_eq_of_genInverse_add_kernel hQ hG
      ((hW.mulVec_eq_zero_iff _).mp hWv) hGsum
    rw [Matrix.mulVec_zero, zero_add] at ht
    have hHmul : CS.linPart q₁ = cHat₀ * (P.partMatrix *ᵥ t) := by
      ext j
      have hj := congrFun ht j; have hcj := posOrthant_ne_zero hcHat₀_pos j
      simp only [Pi.div_apply, Pi.mul_apply] at hj ⊢
      exact ((div_eq_iff hcj).mp hj).trans (mul_comm _ _)
    have hq₁0 : q₁ = 0 := (CS.eq_zero_of_linPart_eq_mul_partMatrix hα₀ hHmul).1
    subst hq₁0
    have h0div : (0 : Fin m → ℝ) / cHat₀ = 0 := by ext j; simp
    have hQ0 : topSourceKernel Q *ᵥ (q₂ / μ₀) = 0 := by
      simpa [h0div] using hGsum
    have hw0 := hQ.topSourceKernel_mulVec_injective (hQ0.trans (Matrix.mulVec_zero _).symm)
    have hq₂0 : q₂ = 0 := funext fun l ↦
      (div_eq_zero_iff.mp (congrFun hw0 l)).resolve_right (posOrthant_ne_zero hμ₀ l)
    subst hq₂0; rfl
  · rintro ⟨qHat, hqHat_ker, hqHat_im⟩
    obtain ⟨lam₀, hlam₀_pos, hlam₀⟩ := hlam₀_ex
    have hJg0 : M.stoichiometricMatrixRing ℝ *ᵥ
        (c₀ * (exponentMatrixReal M *ᵥ (qHat / x₀))) = 0 := by
      have h' : stateJac (massActionMap M) (x₀, k₀) qHat = 0 := hqHat_ker
      rwa [stateJac_massActionMap M hx₀_pos k₀ qHat] at h'
    have hcHat_ker : cHat₀ * (exponentMatrixReal M *ᵥ (qHat / x₀)) ∈
        LinearMap.ker (M.stoichiometricMatrixRing ℝ).mulVecLin := by
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply,
        ← hfac.mulVec_partMatrix_mul_eq_zero_iff _ hlam₀_pos]
      have hlam₀' : (P.partMatrix *ᵥ lam₀) * cHat₀ = c₀ := hlam₀.symm
      rwa [← mul_assoc, hlam₀']
    rw [← CS.sup_range_linPart_diagonal_partMatrix hfac hα₀, Submodule.mem_sup] at hcHat_ker
    rcases hcHat_ker with ⟨_, ⟨q₁, rfl⟩, _, ⟨s, rfl⟩, hdecomp⟩
    have hv_eq : CS.linPart q₁ / cHat₀ =
        exponentMatrixReal M *ᵥ (qHat / x₀) + P.partMatrix *ᵥ (-s) := by
      ext j
      have hj := congrFun hdecomp j
      have hcj : cHat₀ j ≠ 0 := posOrthant_ne_zero hcHat₀_pos j
      dsimp only [cHat₀] at hj hcj ⊢
      simp only [ContinuousLinearMap.coe_coe, Matrix.mulVecLin_apply, ← Matrix.mulVec_mulVec,
        Matrix.mulVec_diagonal, Pi.add_apply, Pi.mul_apply, Pi.div_apply, Matrix.mulVec_neg,
        Pi.neg_apply] at hj ⊢
      rw [div_eq_iff hcj]; linarith
    obtain ⟨w, hw_eq, -⟩ := existsUnique_kernel_of_genInverse_add hQ hG (qHat / x₀) (-s)
    let q₂ : Fin dQ → ℝ := μ₀ * w
    have hw_div : q₂ / μ₀ = w := funext fun l ↦
      mul_div_cancel_left₀ _ (posOrthant_ne_zero hμ₀ l)
    have hJF_eq : fderiv ℝ (fun y ↦ equilibriumParam CS G Q y k₀) (α₀, μ₀) (q₁, q₂) = qHat := by
      rw [fderiv_equilibriumParam_fst CS G Q hα₀ hμ₀ hk₀ (q₁, q₂), hv_eq, hw_div, hw_eq]
      ext i; exact mul_div_cancel₀ _ (posOrthant_ne_zero hx₀_pos i)
    have hq_ker : (q₁, q₂) ∈
        LinearMap.ker (stateJac (altEqBlockMap CS W G Q Z K) ((α₀, μ₀), k₀)).toLinearMap := by
      change stateJac (altEqBlockMap CS W G Q Z K) ((α₀, μ₀), k₀) (q₁, q₂) = 0
      rw [stateJac_altEqBlockMap CS W G Q Z K hα₀ hμ₀ hk₀ (q₁, q₂), Prod.mk_eq_zero]
      refine ⟨?_, ?_⟩
      · have hWv : W *ᵥ (CS.linPart q₁ / cHat₀) = 0 := by
          rw [hv_eq]; exact (hW.mulVec_eq_zero_iff _).mpr ⟨Sum.elim (qHat / x₀) (-s), by simp⟩
        rw [hWv, mul_zero]
      · rw [← fderiv_equilibriumParam_fst CS G Q hα₀ hμ₀ hk₀ (q₁, q₂), hJF_eq]
        exact (hZ.mulVec_eq_zero_iff qHat).mpr hqHat_im
    exact ⟨⟨(q₁, q₂), hq_ker⟩, Subtype.ext hJF_eq⟩

/-- Linear equivalence $\ker J^{(f_K)} \simeq_{\mathbb{R}} \ker J^{(g)} \cap \mathrm{im}\,\Gamma$
induced by $J^{(F)} = \partial_{(\alpha, \mu)} F(\alpha_0, \mu_0, \kappa_0)$ at any zero
`(α₀, μ₀) ∈ Y × ℝ^{dQ}_+` of `altEqBlockMap CS W G Q Z K (·, k₀)`. -/
def ker_stateJac_altEqBlockMap_equiv (hfac : NetworkFactorsOver M P)
    (CS : FluxCrossSection M P dα) {W : Matrix (Fin dW) (Fin m) ℝ}
    {G : Matrix (Fin n ⊕ Fin p) (Fin m) ℝ} {Q : Matrix (Fin n ⊕ Fin p) (Fin dQ) ℝ}
    {Z : Matrix (Fin dZ) (Fin n) ℝ} (K : Fin dZ → ℝ)
    (hW : IsSolvabilityMatrix M P W) (hQ : IsSourceKernelMatrix M P Q)
    (hG : IsAugGenInverse M P G) (hZ : IsConservationMatrix M Z)
    {α₀ : Fin dα → ℝ} {μ₀ : Fin dQ → ℝ} {k₀ : Fin m → ℝ}
    (hα₀ : α₀ ∈ CS.domain) (hμ₀ : μ₀ ∈ PosOrthant dQ) (hk₀ : k₀ ∈ PosOrthant m)
    (hzero : altEqBlockMap CS W G Q Z K ((α₀, μ₀), k₀) = 0) :
    LinearMap.ker (stateJac (altEqBlockMap CS W G Q Z K) ((α₀, μ₀), k₀)).toLinearMap ≃ₗ[ℝ]
      ↥(LinearMap.ker
          (stateJac (massActionMap M) (equilibriumParam CS G Q (α₀, μ₀) k₀, k₀)).toLinearMap ⊓
        M.stoichiometricSubspace ℝ) :=
  LinearEquiv.ofBijective
    ((fderiv ℝ (fun y ↦ equilibriumParam CS G Q y k₀) (α₀, μ₀)).toLinearMap.restrict
      (fderiv_equilibriumParam_mapsTo_ker hfac CS K hW hQ hG hZ hα₀ hμ₀ hk₀ hzero))
    (fderiv_equilibriumParam_restrict_bijective hfac CS K hW hQ hG hZ hα₀ hμ₀ hk₀ hzero)

/-- Evaluation formula for `ker_stateJac_altEqBlockMap_equiv`: its underlying map is
`fderiv ℝ (fun y ↦ equilibriumParam CS G Q y k₀) (α₀, μ₀)`. -/
@[simp]
theorem coe_ker_stateJac_altEqBlockMap_equiv (hfac : NetworkFactorsOver M P)
    (CS : FluxCrossSection M P dα) {W : Matrix (Fin dW) (Fin m) ℝ}
    {G : Matrix (Fin n ⊕ Fin p) (Fin m) ℝ} {Q : Matrix (Fin n ⊕ Fin p) (Fin dQ) ℝ}
    {Z : Matrix (Fin dZ) (Fin n) ℝ} (K : Fin dZ → ℝ)
    (hW : IsSolvabilityMatrix M P W) (hQ : IsSourceKernelMatrix M P Q)
    (hG : IsAugGenInverse M P G) (hZ : IsConservationMatrix M Z)
    {α₀ : Fin dα → ℝ} {μ₀ : Fin dQ → ℝ} {k₀ : Fin m → ℝ}
    (hα₀ : α₀ ∈ CS.domain) (hμ₀ : μ₀ ∈ PosOrthant dQ) (hk₀ : k₀ ∈ PosOrthant m)
    (hzero : altEqBlockMap CS W G Q Z K ((α₀, μ₀), k₀) = 0)
    (q : LinearMap.ker (stateJac (altEqBlockMap CS W G Q Z K) ((α₀, μ₀), k₀)).toLinearMap) :
    (ker_stateJac_altEqBlockMap_equiv hfac CS K hW hQ hG hZ hα₀ hμ₀ hk₀ hzero q : Fin n → ℝ) =
      fderiv ℝ (fun y ↦ equilibriumParam CS G Q y k₀) (α₀, μ₀) q.1 := by rfl

/-- Linear equivalence between the state-Jacobian kernels of `altEqMap` and `altEqBlockMap`. -/
def ker_stateJac_altEqMap_equiv (CS : FluxCrossSection M P dα)
    (W : Matrix (Fin dW) (Fin m) ℝ) (G : Matrix (Fin n ⊕ Fin p) (Fin m) ℝ)
    (Q : Matrix (Fin n ⊕ Fin p) (Fin dQ) ℝ) (Z : Matrix (Fin dZ) (Fin n) ℝ) (K : Fin dZ → ℝ)
    (hdim : dW + dZ = dα + dQ) (z₀ : Fin (dα + dQ) → ℝ) (k₀ : Fin m → ℝ) :
    LinearMap.ker (stateJac (altEqMap CS W G Q Z K hdim) (z₀, k₀)).toLinearMap ≃ₗ[ℝ]
      LinearMap.ker (stateJac (altEqBlockMap CS W G Q Z K)
        ((prodFinEquivL dα dQ).symm z₀, k₀)).toLinearMap where
  toFun q := ⟨(prodFinEquivL dα dQ).symm q.1, by
    have hq0 : stateJac (altEqMap CS W G Q Z K hdim) (z₀, k₀) q.1 = 0 := q.2
    have hq := (congrArg (fun L : (Fin (dα + dQ) → ℝ) →L[ℝ] (Fin (dα + dQ) → ℝ) ↦ L q.1)
      (stateJac_altEqMap CS W G Q Z K hdim z₀ k₀)).symm.trans hq0
    exact (altEqOutEquivL hdim).injective (hq.trans (map_zero _).symm)⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)
  invFun q := ⟨prodFinEquivL dα dQ q.1, by
    change stateJac (altEqMap CS W G Q Z K hdim) (z₀, k₀) (prodFinEquivL dα dQ q.1) = 0
    rw [stateJac_altEqMap, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
    change altEqOutEquivL hdim (stateJac (altEqBlockMap CS W G Q Z K)
      ((prodFinEquivL dα dQ).symm z₀, k₀) ((prodFinEquivL dα dQ).symm (prodFinEquivL dα dQ q.1))) =
      0
    rw [ContinuousLinearEquiv.symm_apply_apply]
    have hq : stateJac (altEqBlockMap CS W G Q Z K) ((prodFinEquivL dα dQ).symm z₀, k₀) q.1 = 0 :=
      q.2
    rw [hq, map_zero]⟩
  left_inv q := Subtype.ext (ContinuousLinearEquiv.apply_symm_apply _ q.1)
  right_inv q := Subtype.ext (ContinuousLinearEquiv.symm_apply_apply _ q.1)

/-- Condition B0 equivalence between `altEqMap` and `altEqBlockMap`. -/
theorem satisfiesB0_altEqMap_iff_altEqBlockMap (CS : FluxCrossSection M P dα)
    (W : Matrix (Fin dW) (Fin m) ℝ) (G : Matrix (Fin n ⊕ Fin p) (Fin m) ℝ)
    (Q : Matrix (Fin n ⊕ Fin p) (Fin dQ) ℝ) (Z : Matrix (Fin dZ) (Fin n) ℝ) (K : Fin dZ → ℝ)
    (hdim : dW + dZ = dα + dQ) (z₀ : Fin (dα + dQ) → ℝ) (k₀ : Fin m → ℝ) :
    SatisfiesB0 (altEqMap CS W G Q Z K hdim) (z₀, k₀) ↔
      SatisfiesB0 (altEqBlockMap CS W G Q Z K) ((prodFinEquivL dα dQ).symm z₀, k₀) := by
  rw [satisfiesB0_iff, satisfiesB0_iff,
    (ker_stateJac_altEqMap_equiv CS W G Q Z K hdim z₀ k₀).finrank_eq]

/-- Condition B0 equivalence between the stoichiometrically restricted mass-action map
`stoichRestrictedMap M x₀` and the alternative equations `altEqBlockMap CS W G Q Z K`. -/
theorem satisfiesB0_stoichRestrictedMap_iff_altEqBlockMap (hfac : NetworkFactorsOver M P)
    (CS : FluxCrossSection M P dα) {W : Matrix (Fin dW) (Fin m) ℝ}
    {G : Matrix (Fin n ⊕ Fin p) (Fin m) ℝ} {Q : Matrix (Fin n ⊕ Fin p) (Fin dQ) ℝ}
    {Z : Matrix (Fin dZ) (Fin n) ℝ} (K : Fin dZ → ℝ)
    (hW : IsSolvabilityMatrix M P W) (hQ : IsSourceKernelMatrix M P Q)
    (hG : IsAugGenInverse M P G) (hZ : IsConservationMatrix M Z)
    {α₀ : Fin dα → ℝ} {μ₀ : Fin dQ → ℝ} {k₀ : Fin m → ℝ}
    (hα₀ : α₀ ∈ CS.domain) (hμ₀ : μ₀ ∈ PosOrthant dQ) (hk₀ : k₀ ∈ PosOrthant m)
    (hzero : altEqBlockMap CS W G Q Z K ((α₀, μ₀), k₀) = 0) :
    SatisfiesB0 (stoichRestrictedMap M (equilibriumParam CS G Q (α₀, μ₀) k₀)) (0, k₀) ↔
      SatisfiesB0 (altEqBlockMap CS W G Q Z K) ((α₀, μ₀), k₀) := by
  rw [satisfiesB0_stoichRestrictedMap_iff, satisfiesB0_iff,
    (ker_stateJac_altEqBlockMap_equiv hfac CS K hW hQ hG hZ hα₀ hμ₀ hk₀ hzero).finrank_eq]

/-- Condition B0 equivalence between `stoichRestrictedMap M x₀` and the Euclidean square map
`altEqMap CS W G Q Z K hdim`. -/
theorem satisfiesB0_stoichRestrictedMap_iff_altEqMap (hfac : NetworkFactorsOver M P)
    (CS : FluxCrossSection M P dα) {W : Matrix (Fin dW) (Fin m) ℝ}
    {G : Matrix (Fin n ⊕ Fin p) (Fin m) ℝ} {Q : Matrix (Fin n ⊕ Fin p) (Fin dQ) ℝ}
    {Z : Matrix (Fin dZ) (Fin n) ℝ} (K : Fin dZ → ℝ)
    (hW : IsSolvabilityMatrix M P W) (hQ : IsSourceKernelMatrix M P Q)
    (hG : IsAugGenInverse M P G) (hZ : IsConservationMatrix M Z)
    (hdim : dW + dZ = dα + dQ) {z₀ : Fin (dα + dQ) → ℝ} {k₀ : Fin m → ℝ}
    (hα₀ : ((prodFinEquivL dα dQ).symm z₀).1 ∈ CS.domain)
    (hμ₀ : ((prodFinEquivL dα dQ).symm z₀).2 ∈ PosOrthant dQ) (hk₀ : k₀ ∈ PosOrthant m)
    (hzero : altEqMap CS W G Q Z K hdim (z₀, k₀) = 0) :
    SatisfiesB0 (stoichRestrictedMap M
        (equilibriumParam CS G Q ((prodFinEquivL dα dQ).symm z₀) k₀)) (0, k₀) ↔
      SatisfiesB0 (altEqMap CS W G Q Z K hdim) (z₀, k₀) := by
  rw [satisfiesB0_altEqMap_iff_altEqBlockMap]
  exact satisfiesB0_stoichRestrictedMap_iff_altEqBlockMap hfac CS K hW hQ hG hZ hα₀ hμ₀ hk₀
    ((altEqMap_eq_zero_iff CS W G Q Z K hdim (z₀, k₀)).mp hzero)

end DegenSolvability

/-! ## Special Cases of the Alternative Equations -/

section SpecialCases

variable {n m p dα dW dQ dZ : ℕ} {κ R : Type*}
  {M : MassActionNetwork (Fin n) κ (Fin m) R} {P : ReactionPartition m p}

/-- A network has $\mathcal{P}$-independent sources when $s_{\mathcal{P}} + p = m$ (equivalently
the solvability matrix $W$ is empty). -/
def IsPIndependentSources (M : MassActionNetwork (Fin n) κ (Fin m) R)
    (P : ReactionPartition m p) : Prop :=
  sourceRank M P + p = m

/-- Definitional unfolding of `IsPIndependentSources`. -/
theorem isPIndependentSources_def (M : MassActionNetwork (Fin n) κ (Fin m) R)
    (P : ReactionPartition m p) :
    IsPIndependentSources M P = (sourceRank M P + p = m) := by rfl

/-- Characterization of `IsPIndependentSources`. -/
@[simp, grind =] theorem isPIndependentSources_iff {M : MassActionNetwork (Fin n) κ (Fin m) R}
    {P : ReactionPartition m p} :
    IsPIndependentSources M P ↔ sourceRank M P + p = m := Iff.rfl

/-- When the sources are $\mathcal{P}$-independent ($m = s_{\mathcal{P}} + p$), `dW = 0` and
`altEqBlockMap = 0` reduces to the conservation equation $Z F(\alpha, \mu, \kappa) - K = 0$. -/
theorem altEqBlockMap_eq_zero_iff_of_isPIndependentSources (CS : FluxCrossSection M P dα)
    {W : Matrix (Fin dW) (Fin m) ℝ} (G : Matrix (Fin n ⊕ Fin p) (Fin m) ℝ)
    (Q : Matrix (Fin n ⊕ Fin p) (Fin dQ) ℝ) (Z : Matrix (Fin dZ) (Fin n) ℝ) (K : Fin dZ → ℝ)
    (hW : IsSolvabilityMatrix M P W) (hind : IsPIndependentSources M P)
    (y : (Fin dα → ℝ) × (Fin dQ → ℝ)) (k : Fin m → ℝ) :
    dW = 0 ∧ (altEqBlockMap CS W G Q Z K (y, k) = 0 ↔
      Z *ᵥ equilibriumParam CS G Q y k - K = 0) := by
  have hdW : dW = 0 := by have := hW.card_eq; have := isPIndependentSources_iff.mp hind; omega
  refine ⟨hdW, ?_⟩
  subst hdW
  rw [altEqBlockMap_def, Prod.mk_eq_zero]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨Subsingleton.elim _ _, h⟩⟩

/-- When $m = r + p$ (`dα = 0`), either the network is $\mathcal{P}$-overdetermined or its sources
are $\mathcal{P}$-independent ($m = s_{\mathcal{P}} + p$). -/
theorem isPOverdetermined_or_isPIndependentSources_of_stoichiometricRank_add_eq
    (hfac : NetworkFactorsOver M P) (CS : FluxCrossSection M P dα)
    (hm : M.stoichiometricRank ℝ + p = m) :
    dα = 0 ∧ (IsPOverdetermined M P ∨ IsPIndependentSources M P) := by
  have hdα : dα = 0 := by have := CS.card_eq hfac; omega
  have hle := sourceRank_add_le_reactions M P
  refine ⟨hdα, ?_⟩
  by_cases hlt : sourceRank M P < M.stoichiometricRank ℝ
  · exact Or.inl ((isPOverdetermined_iff M P).mpr hlt)
  · exact Or.inr (isPIndependentSources_iff.mpr (by omega))

/-- When $n = s_{\mathcal{P}}$ (`dQ = 0`), the kernel factor $\mu^{\widehat{Q}}$ is identically
`1` and `equilibriumParam CS G Q (α, μ) k = (h(\alpha) / \kappa)^{\widehat{G}}`. -/
theorem equilibriumParam_eq_of_sourceRank_eq (CS : FluxCrossSection M P dα)
    (G : Matrix (Fin n ⊕ Fin p) (Fin m) ℝ) {Q : Matrix (Fin n ⊕ Fin p) (Fin dQ) ℝ}
    (hQ : IsSourceKernelMatrix M P Q) (hns : sourceRank M P = n)
    (α : Fin dα → ℝ) (μ : Fin dQ → ℝ) (k : Fin m → ℝ) :
    dQ = 0 ∧
      equilibriumParam CS G Q (α, μ) k = vecMatPow (CS.toFun α / k) (topGenInverse G) := by
  have hdQ : dQ = 0 := by have := hQ.card_eq; omega
  refine ⟨hdQ, ?_⟩
  subst hdQ
  ext i
  simp [equilibriumParam_apply, vecMatPow_apply, powerLawMonomial_def]

/-- When `IsFullRankNetwork M` ($n = r$, so `dZ = 0`), `altEqBlockMap = 0` reduces to
`solvabilityMap = 0`, and either the network is $\mathcal{P}$-overdetermined or
$s_{\mathcal{P}} = n$ (`dQ = 0`). -/
theorem isPOverdetermined_or_sourceRank_eq_of_isFullRankNetwork (CS : FluxCrossSection M P dα)
    (W : Matrix (Fin dW) (Fin m) ℝ) (G : Matrix (Fin n ⊕ Fin p) (Fin m) ℝ)
    {Q : Matrix (Fin n ⊕ Fin p) (Fin dQ) ℝ} {Z : Matrix (Fin dZ) (Fin n) ℝ} (K : Fin dZ → ℝ)
    (hQ : IsSourceKernelMatrix M P Q) (hZ : IsConservationMatrix M Z)
    (hfull : IsFullRankNetwork M) :
    dZ = 0 ∧
      (∀ y k, altEqBlockMap CS W G Q Z K (y, k) = 0 ↔ solvabilityMap CS W (y.1, k) = 0) ∧
      (IsPOverdetermined M P ∨ (sourceRank M P = n ∧ dQ = 0)) := by
  have hr : M.stoichiometricRank ℝ = n := (isFullRankNetwork_iff M).mp hfull
  have hdZ : dZ = 0 := by have := hZ.card_eq; omega
  refine ⟨hdZ, ?_, ?_⟩
  · subst hdZ; intro y k
    rw [altEqBlockMap_def, Prod.mk_eq_zero]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, Subsingleton.elim _ _⟩⟩
  · have hle := sourceRank_le_species M P
    by_cases hlt : sourceRank M P < n
    · exact Or.inl ((isPOverdetermined_iff M P).mpr (by omega))
    · exact Or.inr ⟨by omega, by have := hQ.card_eq; omega⟩

/-- When `IsPIndependentSources M P` and `IsFullRankNetwork M` for a network factoring over `P`
with a flat cross-section `CS`, all four dimensions `dW, dZ, dα, dQ` vanish and Condition B0 fails
for `altEqBlockMap`. -/
theorem not_satisfiesB0_altEqBlockMap_of_isPIndependentSources_of_isFullRankNetwork
    (hfac : NetworkFactorsOver M P) (CS : FluxCrossSection M P dα)
    {W : Matrix (Fin dW) (Fin m) ℝ} (G : Matrix (Fin n ⊕ Fin p) (Fin m) ℝ)
    {Q : Matrix (Fin n ⊕ Fin p) (Fin dQ) ℝ} {Z : Matrix (Fin dZ) (Fin n) ℝ} (K : Fin dZ → ℝ)
    (hW : IsSolvabilityMatrix M P W) (hQ : IsSourceKernelMatrix M P Q)
    (hZ : IsConservationMatrix M Z) (hind : IsPIndependentSources M P)
    (hfull : IsFullRankNetwork M) (p₀ : ((Fin dα → ℝ) × (Fin dQ → ℝ)) × (Fin m → ℝ)) :
    dW = 0 ∧ dZ = 0 ∧ dα = 0 ∧ dQ = 0 ∧
      ¬ SatisfiesB0 (altEqBlockMap CS W G Q Z K) p₀ := by
  have hdW : dW = 0 := by have := hW.card_eq; have := isPIndependentSources_iff.mp hind; omega
  have hdZ : dZ = 0 := by have := hZ.card_eq; have := (isFullRankNetwork_iff M).mp hfull; omega
  have hdim := altEq_dim_eq CS hfac hW hQ hZ
  have hdα : dα = 0 := by omega
  have hdQ : dQ = 0 := by omega
  refine ⟨hdW, hdZ, hdα, hdQ, ?_⟩
  subst hdα; subst hdQ
  rw [satisfiesB0_iff]
  have hle : Module.finrank ℝ
      (LinearMap.ker (stateJac (altEqBlockMap CS W G Q Z K) p₀).toLinearMap) ≤
      Module.finrank ℝ ((Fin 0 → ℝ) × (Fin 0 → ℝ)) := Submodule.finrank_le _
  have hzero : Module.finrank ℝ ((Fin 0 → ℝ) × (Fin 0 → ℝ)) = 0 := by
    simp [Module.finrank_prod]
  omega

end SpecialCases

end Papers.arxiv_2609_07265
