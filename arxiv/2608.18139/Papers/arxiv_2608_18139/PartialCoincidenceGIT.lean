module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ferdinand Kafando, Jean Kaboré, Ibrahim
   Nonkané, "Differential Operators on $G(r,n)$-Invariant Functions", arXiv:2608.18139,
   https://arxiv.org/abs/2608.18139. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Papers.arxiv_2608_18139.OriginResolution
public import Papers.arxiv_2608_18139.PartialCoincidenceFacts
public import Papers.arxiv_2608_18139.TotalDiagonal
public import Papers.arxiv_2608_18139.WeylDiscriminant

import PaperLib.Analysis.SeveralComplexVariables.HurwitzZeroFree
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Baire.Lemmas
import TauCeti.Analysis.Analytic.Inverse
import TauCeti.Analysis.MvPolynomial.Jacobian
import TauCeti.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Holomorphic Descent, Block Reduction, and Tangent Space to $\mathbb{C}^n / G(r, n)$

Formalizes Section 8.2 (nonzero-type block reduction to `\label{prop:thm16delta}` and
`\label{thm:16brut}`) and Section 8.3 (`\label{lem:Phi-holo}`, extended chain rule across an
isolated zero, and `\label{cor:git-partiel}`) of `arXiv:2608.18139` under standard Lean axioms.

## Main declarations

- `isOpenMap_pow_complex`, `isOpenMap_powVec`, `grnDualCoordMap_eq_dualSymmMap_powVec`,
  `isOpenMap_grnDualCoordMap`, `grnDualCoordMap_eq_iff`: openness and orbit fiber
  characterization of $U = u \circ \mathrm{powVec}_r$.
- `lem_Phi_holo_of_isGrnStable`, `lem_Phi_holo`: holomorphic descent of local $G(r, n)$-invariant
  functions across ramification points.
- `grnDiffOpOriginExt`, `grnSymmDiffOpOriginExt`, `extended_chainRule_isolated_zero`: extended
  chain rule across an isolated coordinate zero.
- `partial_coincidence_block_structure`, `sliceEmb`, `blockGrnLift`, `nonzero_block_reduction`:
  nonzero-type block reduction along partial-coincidence strata.
- `blockGrnSymmDiffOp`, `gitBlockDeriv`, `gitBlockDeriv_tendsto_and_eq_partialDeriv`,
  `gitBlockDeriv_leibniz`, `gitBlockDeriv_chainRule`, `gitTransitionMatrix`,
  `isUnit_det_gitTransitionMatrix`, `gitTangentBasis`, `cor_git_partiel`,
  `cor_git_partiel_nonvacuity_example`: resolved block derivations, invertible transition matrix,
  tangent-space basis of $\mathbb{C}^n / G(r, n)$, and non-vacuity witness.

## Source correspondence

- `manuscript.tex` (`arXiv:2608.18139`):
  - Section 8.2: `partial_coincidence_block_structure`, `nonzero_block_reduction` (reduction of
    nonzero-type blocks to `\label{prop:thm16delta}` and `\label{thm:16brut}`).
  - Section 8.2 (`\label{lem:Phi-holo}`): `lem_Phi_holo_of_isGrnStable`, `lem_Phi_holo`.
  - Section 8.2 (isolated-zero chain rule): `grnSymmDiffOpOriginExt`,
    `extended_chainRule_isolated_zero`.
  - Section 8.3 (`\label{cor:git-partiel}`): `gitBlockDeriv`,
    `gitBlockDeriv_tendsto_and_eq_partialDeriv`, `gitBlockDeriv_leibniz`,
    `gitBlockDeriv_chainRule`, `gitTransitionMatrix`, `isUnit_det_gitTransitionMatrix`,
    `gitTangentBasis`, `cor_git_partiel`, `cor_git_partiel_nonvacuity_example`.
-/

@[expose] public section
namespace Papers.arxiv_2608_18139
open ComplexReflectionGroup Filter Set
open scoped Matrix
local notation "upd" => Function.update
local notation "bSet" => blockSet
local notation "bElem" => blockElemEquiv
local notation "bMap" => blockDualMap
local notation "bCoord" => blockCoordEquiv
local notation "UCoord" => grnDualCoordMap
local notation "uMap" => dualSymmMap
local notation "pDeriv" => partialDeriv
local notation "peval" => MvPolynomial.eval
local notation "AnOn" => AnalyticOnNhd ℂ
local notation "AnAt" => AnalyticAt ℂ
local notation "DiffOn" => DifferentiableOn ℂ
local notation "DiffAt" => DifferentiableAt ℂ
local notation "CMap" n:max => (Fin n → ℂ) → ℂ
local notation "BIdx" block:max => Σ α : Fin _, Fin (Finset.card (blockSet block α))
private lemma rou_pow {r : ℕ} (ζ : rootsOfUnity r ℂ) : ((ζ : ℂˣ) : ℂ) ^ r = 1 := by
  rw [← Units.val_pow_eq_pow_val, (mem_rootsOfUnity r (ζ : ℂˣ)).mp ζ.2, Units.val_one]
private lemma grn_an (n r : ℕ) : AnOn (UCoord n r) univ :=
  TauCeti.analyticOnNhd_eval_family fun j : Fin n ↦ grnDualCoord n (j.1 + 1) r ℂ
private lemma grn_cont (n r : ℕ) : Continuous (UCoord n r) :=
  continuous_pi fun j ↦ MvPolynomial.continuous_eval (p := grnDualCoord n (j.1 + 1) r ℂ)
private lemma pd_an {n : ℕ} {U : Set (Fin n → ℂ)} (hU : IsOpen U) {f : CMap n} (hf : AnOn f U)
    (i : Fin n) : AnOn (pDeriv i f) U := DifferentiableOn.analyticOnNhd_of_finiteDimensional
  (fun w hw ↦ (((hf w hw).fderiv.differentiableAt.clm_apply
    (differentiableAt_const _)).congr_of_eventuallyEq (eventually_of_mem (hU.mem_nhds hw)
      fun z hz ↦ partialDeriv_eq_fderiv i (hf z hz).differentiableAt)).differentiableWithinAt) hU
private lemma diffAt_upd {n : ℕ} {f : CMap n} {w : Fin n → ℂ} (hf : DiffAt f w) (i : Fin n) :
    DiffAt (fun t ↦ f (upd w i t)) (w i) :=
  (Function.update_eq_self i w ▸ hf).comp (w i) (differentiableAt_pi.mpr fun j ↦
    if hj : j = i then by subst hj; simpa only [Function.update_self] using differentiableAt_fun_id
    else by simp only [Function.update_of_ne hj]; exact differentiableAt_const _)
private lemma pd_comp_pi {n : ℕ} (i : Fin n) {g : Fin n → CMap n} {Φ : CMap n} {w₀ : Fin n → ℂ}
    (hg : ∀ k, DiffAt (g k) w₀) (hΦ : DiffAt Φ (fun k ↦ g k w₀)) : pDeriv i (fun w ↦ Φ
      (fun k ↦ g k w)) w₀ = ∑ k : Fin n, pDeriv k Φ (fun k ↦ g k w₀) * pDeriv i (g k) w₀ := by
  classical
  have hc := hΦ.hasFDerivAt.comp w₀ (hasFDerivAt_pi.mpr fun k ↦ (hg k).hasFDerivAt)
  change pDeriv i (Φ ∘ fun w k ↦ g k w) w₀ = _; rw [partialDeriv_eq_fderiv i hc.differentiableAt,
    hc.fderiv, ContinuousLinearMap.comp_apply, show (ContinuousLinearMap.pi fun k ↦ fderiv ℂ
      (g k) w₀) (Pi.single i 1) = ∑ k : Fin n, fderiv ℂ (g k) w₀ (Pi.single i 1) •
        Pi.single k (1 : ℂ) by ext l; simp [Finset.sum_apply, Pi.single_apply], map_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [map_smul, smul_eq_mul, mul_comm,
    partialDeriv_eq_fderiv k hΦ, partialDeriv_eq_fderiv i (hg k)]
/-- For $1 \le r$, the complex power map $z \mapsto z^r$ is an open map on $\mathbb{C}$. -/
theorem isOpenMap_pow_complex {r : ℕ} (hr : 1 ≤ r) : IsOpenMap (fun z : ℂ ↦ z ^ r) := by
  rw [isOpenMap_iff_nhds_le]; intro z₀; rw [le_map_iff]; intro U hz₀; by_cases hz : z₀ = 0
  · subst hz; obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.mp isOpen_interior 0
      (mem_interior_iff_mem_nhds.mpr hz₀); rw [zero_pow (by omega : r ≠ 0)]
    refine mem_of_superset (Metric.ball_mem_nhds (0 : ℂ) (pow_pos hε r)) fun w hw ↦ ?_
    obtain ⟨z, rfl⟩ := IsAlgClosed.exists_pow_nat_eq w (by omega : 0 < r)
    refine ⟨z, interior_subset (hεU ?_), rfl⟩; rw [Metric.mem_ball, dist_zero_right, norm_pow] at hw
    exact Metric.mem_ball.mpr (by rw [dist_zero_right]; exact (pow_lt_pow_iff_left₀
      (norm_nonneg z) hε.le (by omega : r ≠ 0)).mp hw)
  · let c : ℂ := (r : ℂ) * z₀ ^ (r - 1); have hc : c ≠ 0 :=
      mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (pow_ne_zero _ hz)
    let L := (LinearEquiv.ofBijective (LinearMap.mul ℂ ℂ c) ⟨mul_right_injective₀ hc,
      fun w ↦ ⟨c⁻¹ * w, mul_inv_cancel_left₀ hc w⟩⟩).toContinuousLinearEquiv
    obtain ⟨Θ, hΘc, hz₀s, hΘs, _, _⟩ := ((analyticAt_id (𝕜 := ℂ)).pow
      r).exists_openPartialHomeomorph (((hasDerivAt_pow r z₀).hasFDerivAt.congr_fderiv
        (show _ = (L : ℂ →L[ℂ] ℂ) from ContinuousLinearMap.ext fun v ↦ mul_comm v c)).fderiv) hz₀
    have hwt : z₀ ^ r ∈ Θ.target := by have h := Θ.map_source hz₀s; rwa [hΘc] at h
    exact mem_of_superset (Θ.open_target.mem_nhds hwt) fun w hw ↦
      ⟨Θ.symm w, hΘs (Θ.map_target hw), by have h := Θ.right_inv hw; rwa [hΘc] at h⟩
/-- For $1 \le r$, `powVec r : (Fin n → ℂ) → (Fin n → ℂ)` is an open map. -/
theorem isOpenMap_powVec {n r : ℕ} (hr : 1 ≤ r) : IsOpenMap (powVec r (n := n)) :=
  IsOpenMap.piMap (fun _ : Fin n ↦ isOpenMap_pow_complex hr)
    (Eventually.of_forall fun _ w ↦ IsAlgClosed.exists_pow_nat_eq w (by omega : 0 < r))
/-- Pointwise factorization $U(x) = u(x^r)$ relating `grnDualCoordMap` and `dualSymmMap`. -/
theorem grnDualCoordMap_eq_dualSymmMap_powVec (n r : ℕ) (x : Fin n → ℂ) :
    UCoord n r x = uMap n (powVec r x) := by
  ext k; simp only [grnDualCoordMap_apply, eval_grnDualCoord, dualSymmMap_apply]
private alias grnDual_eq := grnDualCoordMap_eq_dualSymmMap_powVec
/-- For $1 \le r$, `grnDualCoordMap n r : (Fin n → ℂ) → (Fin n → ℂ)` is an open map. -/
theorem isOpenMap_grnDualCoordMap {n r : ℕ} (hr : 1 ≤ r) : IsOpenMap (UCoord n r) :=
  funext (grnDual_eq n r) ▸ (isOpenMap_dualSymmMap n).comp (isOpenMap_powVec hr)
/-- Exact fiber characterization: equal `grnDualCoordMap` values iff equal $G(r, n)$-orbits. -/
theorem grnDualCoordMap_eq_iff {n r : ℕ} (hr : 1 ≤ r) {x₁ x₂ : Fin n → ℂ} :
    UCoord n r x₁ = UCoord n r x₂ ↔ ∃ g ∈ grnGroup n r, g x₁ = x₂ := by
  rw [grnDual_eq, grnDual_eq, dualSymmMap_eq_iff]; refine ⟨fun ⟨σ, hσ⟩ ↦ ?_, fun ⟨g, hg, hgx⟩ ↦ ?_⟩
  · have hp : ∀ i, x₁ (σ i) ^ r = x₂ i ^ r := fun i ↦ by simpa [powVec_apply] using congrFun hσ i
    have hex : ∀ i : Fin n, ∃ ζ : rootsOfUnity r ℂ, ((ζ : ℂˣ) : ℂ) * x₁ (σ i) = x₂ i := fun i ↦ by
      by_cases h0 : x₁ (σ i) = 0; · exact ⟨1, by simp [h0, eq_zero_of_pow_eq_zero
        (by rw [← hp i, h0, zero_pow (by omega)])]⟩
      · have h2 : x₂ i ≠ 0 := fun e ↦ h0 (eq_zero_of_pow_eq_zero
          (by rw [hp i, e, zero_pow (by omega)]))
        exact ⟨⟨Units.mk0 (x₂ i / x₁ (σ i)) (div_ne_zero h2 h0), (mem_rootsOfUnity r _).mpr <|
          Units.ext <| by rw [Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one, div_pow,
            hp i, div_self (pow_ne_zero r h2)]⟩, by simp [div_mul_cancel₀ _ h0]⟩
    choose u hu using hex; exact ⟨monomialLinearEquiv (fun i ↦ (u i : ℂˣ)) σ⁻¹, mem_grnGroup_iff.mpr
      ⟨u, σ⁻¹, rfl⟩, funext fun i ↦ by simpa [monomialLinearEquiv_apply] using hu i⟩
  · subst hgx; rcases mem_grnGroup_iff.mp hg with ⟨u, σ, rfl⟩
    exact ⟨σ⁻¹, funext fun i ↦ by simp [monomialLinearEquiv_apply, powVec_apply, mul_pow, rou_pow]⟩
private lemma grn_inv_comp {n r : ℕ} (hr : 1 ≤ r) {V : Set (Fin n → ℂ)} (f : CMap n) :
    IsGrnInvariantOn V r (fun x ↦ f (UCoord n r x)) :=
  fun g hg x _ ↦ congrArg f ((grnDualCoordMap_eq_iff hr).mpr ⟨g, hg, (rfl : g x = g x)⟩).symm
private noncomputable def uDisc (n r : ℕ) (hr : 1 ≤ r) : MvPolynomial (Fin n) ℂ :=
  let V := (Matrix.vandermonde fun i : Fin n ↦ (MvPolynomial.X i : MvPolynomial _ ℂ) ^ r).det ^ 2
  have hP : grnEsymm n ℂ r n * V ∈ grnInvariantSubalgebra n r := by
    rw [mem_grnInvariantSubalgebra_iff]; refine (grnInvariantSubalgebra n r).mul_mem
      (grnEsymm_isGrnInvariantPoly n r n) fun g hg x ↦ ?_
    rcases mem_grnGroup_iff.mp hg with ⟨u, σ, rfl⟩
    have hV : ∀ z : Fin n → ℂ, peval z V = (Matrix.vandermonde fun i ↦ z i ^ r).det ^ 2 := fun z ↦
      by simp only [V, map_pow, RingHom.map_det, RingHom.mapMatrix_apply]; congr 2; ext i j
         simp [Matrix.vandermonde_apply]
    have hsm : (Matrix.vandermonde fun i ↦ (monomialLinearEquiv (fun j ↦ (u j : ℂˣ)) σ x i) ^ r) =
        (Matrix.vandermonde fun i ↦ x i ^ r).submatrix ⇑σ⁻¹ id := Matrix.ext fun i j ↦ by
      simp [Matrix.vandermonde_apply, monomialLinearEquiv_apply, mul_pow, rou_pow]
    rw [hV, hV, hsm, Matrix.det_permute, mul_pow]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ⁻¹) with hs | hs <;> simp [hs]
  (grnDualCoord_algEquiv n r hr).symm ⟨grnEsymm n ℂ r n * V, hP⟩
private lemma eval_uDisc_ne_zero_iff {n r : ℕ} (hr : 1 ≤ r) (x : Fin n → ℂ) :
    peval (UCoord n r x) (uDisc n r hr) ≠ 0 ↔ x ∈ distinctPowDomain n r := by
  let V := (Matrix.vandermonde fun i : Fin n ↦ (MvPolynomial.X i : MvPolynomial _ ℂ) ^ r).det ^ 2
  have hev : peval (UCoord n r x) (uDisc n r hr) = peval x (grnEsymm n ℂ r n * V) := by
    let φ := (grnInvariantSubalgebra n r).val.comp (grnDualCoord_algEquiv n r hr).toAlgHom
    have hc : (peval x).comp φ.toRingHom = peval (UCoord n r x) := MvPolynomial.ringHom_ext
      (fun c ↦ by rw [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        ← MvPolynomial.algebraMap_eq, AlgHom.commutes, MvPolynomial.algebraMap_eq,
        MvPolynomial.eval_C, MvPolynomial.eval_C]) fun j ↦ by simp [φ, coe_grnDualCoord_algEquiv_X]
    exact (congrArg (fun f : MvPolynomial (Fin n) ℂ →+* ℂ ↦ f (uDisc n r hr)) hc).symm.trans
      (congrArg (peval x) <| congrArg Subtype.val <|
        (grnDualCoord_algEquiv n r hr).apply_symm_apply _)
  have hes : peval (powVec r x) (MvPolynomial.esymm (Fin n) ℂ n) = ∏ i, x i ^ r := by
    rw [MvPolynomial.esymm, show Finset.powersetCard n (Finset.univ : Finset (Fin n)) =
      {Finset.univ} by simpa using Finset.powersetCard_self (Finset.univ : Finset (Fin n)),
      Finset.sum_singleton, map_prod]; simp [powVec_apply]
  have hd : peval x V = (Matrix.vandermonde fun i : Fin n ↦ x i ^ r).det ^ 2 := by
    simp only [V, map_pow, RingHom.map_det, RingHom.mapMatrix_apply]
    congr 2; ext i j; simp [Matrix.vandermonde_apply]
  rw [hev, map_mul, eval_grnEsymm, hes, hd, mul_ne_zero_iff, Finset.prod_ne_zero_iff,
    pow_ne_zero_iff (by norm_num : 2 ≠ 0), Matrix.det_vandermonde_ne_zero_iff,
    mem_distinctPowDomain_iff, show (∀ i ∈ Finset.univ, x i ^ r ≠ 0) ↔ ∀ i, x i ≠ 0 by
      simp [pow_ne_zero_iff (by omega : r ≠ 0)]]
  exact and_congr Iff.rfl ⟨fun h i j hij ↦ h.ne hij, fun h i j e ↦ by_contra fun hij ↦ h i j hij e⟩
private lemma uDisc_ne_zero (n r : ℕ) (hr : 1 ≤ r) : uDisc n r hr ≠ 0 := fun h0 ↦ by
  let x₀ : Fin n → ℂ := fun i ↦ ((i.1 + 1 : ℕ) : ℂ); have hnz := (eval_uDisc_ne_zero_iff hr x₀).mpr
    ⟨fun i ↦ Nat.cast_ne_zero.mpr (by omega), fun i j hij hp ↦ hij <| Fin.ext <| by
      have := (Nat.pow_left_inj (by omega : r ≠ 0)).mp (Nat.cast_injective (by simpa only [x₀,
        Nat.cast_pow] using hp : (((i.1 + 1) ^ r : ℕ) : ℂ) = (((j.1 + 1) ^ r : ℕ) : ℂ))); omega⟩
  simp [h0] at hnz
/-- Holomorphic descent at a ramification point on any open $G(r, n)$-stable neighborhood. -/
theorem lem_Phi_holo_of_isGrnStable {n r : ℕ} (hr : 1 ≤ r) {V : Set (Fin n → ℂ)} (hVo : IsOpen V)
    (hVs : IsGrnStable V r) {φ : CMap n} (hφd : DiffOn φ V) (hφi : IsGrnInvariantOn V r φ) :
    IsOpen (UCoord n r '' V) ∧ ∃ Φ : CMap n, AnOn Φ (UCoord n r '' V) ∧ (∀ x ∈ V, φ x =
      Φ (UCoord n r x)) ∧ ∀ Ψ : CMap n, (∀ x ∈ V, φ x = Ψ (UCoord n r x)) →
      EqOn Ψ Φ (UCoord n r '' V) := by
  classical
  let W := UCoord n r '' V; have hWo := isOpenMap_grnDualCoordMap hr V hVo
  let Φ : CMap n := fun w ↦ if h : ∃ x ∈ V, UCoord n r x = w then φ h.choose else 0
  have hΦe : ∀ x ∈ V, φ x = Φ (UCoord n r x) := fun x hx ↦ by
    have hex : ∃ x' ∈ V, UCoord n r x' = UCoord n r x := ⟨x, hx, rfl⟩
    obtain ⟨g, hg, hgx⟩ := (grnDualCoordMap_eq_iff hr).mp hex.choose_spec.2
    have hinv : g⁻¹ (g hex.choose) = hex.choose := by simp [← mul_apply_eq_comp]
    have hv : Φ (UCoord n r x) = φ hex.choose := by simp only [Φ, hex, ↓reduceDIte]
    exact (congrArg φ hgx.symm).trans (((hφi g⁻¹ ((grnGroup n r).inv_mem hg) _
      (hVs g hg _ hex.choose_spec.1)).symm.trans (congrArg φ hinv)).trans hv.symm)
  have hΦc : ContinuousOn Φ W := by
    rw [continuousOn_iff]; intro w hw s hs hws
    have himg : UCoord n r '' (V ∩ φ ⁻¹' s) = W ∩ Φ ⁻¹' s := by
      ext v; simp only [W, mem_image, mem_inter_iff, mem_preimage]
      exact ⟨fun ⟨x, ⟨hxV, hxs⟩, hx⟩ ↦ ⟨⟨x, hxV, hx⟩, by rwa [← hx, ← hΦe x hxV]⟩,
        fun ⟨⟨x, hxV, hx⟩, hvs⟩ ↦ ⟨x, ⟨hxV, by rwa [hΦe x hxV, hx]⟩, hx⟩⟩
    exact ⟨UCoord n r '' (V ∩ φ ⁻¹' s), isOpenMap_grnDualCoordMap hr _
      (hφd.continuousOn.isOpen_inter_preimage hVo hs), himg ▸ ⟨hw, hws⟩,
      himg ▸ inter_subset_left.trans inter_subset_right⟩
  have hΦd : DiffOn Φ (W \ {w | peval w (uDisc n r hr) = 0}) := by
    rintro w ⟨⟨x, hxV, rfl⟩, hwr⟩; let L := (LinearEquiv.ofBijective
      (fderiv ℂ (UCoord n r) x).toLinearMap (grnDualCoordMap_fderiv_bijective hr
        ((eval_uDisc_ne_zero_iff hr x).mp (by simpa using hwr)))).toContinuousLinearEquiv
    obtain ⟨Θ, hΘc, hxs, hΘs, _, hΘy⟩ := (grn_an n r x (mem_univ x)).exists_openPartialHomeomorph
      (show fderiv ℂ (UCoord n r) x = L from by ext v; rfl) (hVo.mem_nhds hxV)
    have hwt : UCoord n r x ∈ Θ.target := by have h := Θ.map_source hxs; rwa [hΘc] at h
    have hev : Φ =ᶠ[nhds (UCoord n r x)] fun z ↦ φ (Θ.symm z) :=
      eventually_of_mem (Θ.open_target.mem_nhds hwt) fun z hz ↦ by
        have hze : UCoord n r (Θ.symm z) = z := by have h := Θ.right_inv hz; rwa [hΘc] at h
        rw [← hze, ← hΦe (Θ.symm z) (hΘs (Θ.map_target hz)), hze]
    exact (((hφd.analyticOnNhd_of_finiteDimensional hVo _ (hΘs (Θ.map_target hwt))).comp
      (hΘy _ hwt)).congr hev.symm).differentiableAt.differentiableWithinAt
  exact ⟨hWo, Φ, analyticOnNhd_of_continuousOn_of_differentiableOn_zeroLocus hWo (uDisc_ne_zero
    n r hr) hΦc hΦd, hΦe, fun Ψ hΨ w ⟨x, hxV, hx⟩ ↦ by rw [← hx, ← hΨ x hxV, hΦe x hxV]⟩
private lemma grn_isom {n r : ℕ} (hr : 1 ≤ r) {g : (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ)}
    (hg : g ∈ grnGroup n r) (x y : Fin n → ℂ) : dist (g x) (g y) = dist x y := by
  rcases mem_grnGroup_iff.mp hg with ⟨u, σ, rfl⟩; have hu : ∀ i, ‖((u i : ℂˣ) : ℂ)‖ = 1 :=
    fun i ↦ Complex.norm_eq_one_of_pow_eq_one (rou_pow (u i)) (by omega)
  let gx := monomialLinearEquiv (fun j ↦ (u j : ℂˣ)) σ x
  let gy := monomialLinearEquiv (fun j ↦ (u j : ℂˣ)) σ y
  have hd : ∀ i, dist (gx i) (gy i) = dist (x (σ⁻¹ i)) (y (σ⁻¹ i)) := fun i ↦ by
    simp only [gx, gy, dist_eq_norm, monomialLinearEquiv_apply, ← mul_sub, norm_mul, hu i, one_mul]
  refine le_antisymm ((dist_pi_le_iff dist_nonneg).mpr fun i ↦ by
    rw [hd i]; exact dist_le_pi_dist x y (σ⁻¹ i)) ((dist_pi_le_iff dist_nonneg).mpr fun i ↦ ?_)
  simpa [hd (σ i)] using dist_le_pi_dist gx gy (σ i)
/-- Local holomorphic descent of $G(r, n)$-invariant functions at a ramification point. -/
theorem lem_Phi_holo {n r : ℕ} (hr : 1 ≤ r) (x₀ : Fin n → ℂ) : ∃ δ : ℝ, 0 < δ ∧
    let P := univ.pi fun i ↦ Metric.ball (x₀ i) δ; let V := ⋃ g ∈ grnGroup n r, g '' P
    (∀ g ∈ grnGroup n r, ∀ h ∈ grnGroup n r, g x₀ ≠ h x₀ → Disjoint (g '' P) (h '' P)) ∧
    IsOpen V ∧ x₀ ∈ V ∧ IsGrnStable V r ∧ ∀ {φ : CMap n}, DiffOn φ V → IsGrnInvariantOn V r φ →
      IsOpen (UCoord n r '' V) ∧ UCoord n r x₀ ∈ UCoord n r '' V ∧ ∃ Φ : CMap n,
        AnOn Φ (UCoord n r '' V) ∧ DiffOn Φ (UCoord n r '' V) ∧ (∀ x ∈ V, φ x = Φ (UCoord n r x)) ∧
        ∀ Ψ : CMap n, (∀ x ∈ V, φ x = Ψ (UCoord n r x)) → EqOn Ψ Φ (UCoord n r '' V) := by
  classical
  have : Finite (grnGroup n r) := grnGroup_finite hr; obtain ⟨r₀, hr₀, hr₀O⟩ := Metric.isOpen_iff.mp
    ((finite_range fun g : grnGroup n r ↦ g.1 x₀).sdiff.isClosed).isOpen_compl x₀
    fun h ↦ h.2 (mem_singleton x₀); let δ : ℝ := r₀ / 2; have hδ : 0 < δ := half_pos hr₀
  let P : Set (Fin n → ℂ) := univ.pi fun i ↦ Metric.ball (x₀ i) δ
  let V := ⋃ g ∈ grnGroup n r, g '' P; have hPb : P = Metric.ball x₀ δ := (ball_pi x₀ hδ).symm
  have hdisj : ∀ g ∈ grnGroup n r, ∀ h ∈ grnGroup n r, g x₀ ≠ h x₀ →
      Disjoint (g '' P) (h '' P) := by
    intro g hg h hh hne; rw [disjoint_left]; rintro _ ⟨x, hxP, rfl⟩ ⟨y, hyP, hyx⟩
    have hxd : dist x x₀ < δ := by simpa [hPb] using hxP
    have hyd : dist y x₀ < δ := by simpa [hPb] using hyP
    have hgh : g⁻¹ * h ∈ grnGroup n r := (grnGroup n r).mul_mem ((grnGroup n r).inv_mem hg) hh
    have hmv : (g⁻¹ * h) x₀ ≠ x₀ := fun hf ↦ hne <| by
      simpa [mul_apply_eq_comp] using (congrArg g hf).symm
    have hge : r₀ ≤ dist ((g⁻¹ * h) x₀) x₀ := not_lt.mp fun hlt ↦ (hr₀O
      (Metric.mem_ball.mpr hlt)) ⟨⟨⟨g⁻¹ * h, hgh⟩, rfl⟩, hmv⟩
    have h1 : dist ((g⁻¹ * h) x₀) x = dist (h x₀) (g x) := by
      simpa [mul_apply_eq_comp] using (grn_isom hr hg ((g⁻¹ * h) x₀) x).symm
    have hlt : dist ((g⁻¹ * h) x₀) x₀ < r₀ := (dist_triangle _ x _).trans_lt <| by
      rw [h1, ← hyx, grn_isom hr hh x₀ y, dist_comm x₀ y, ← add_halves r₀]; exact add_lt_add hyd hxd
    linarith
  have hVo : IsOpen V := isOpen_biUnion fun g _ ↦
    (LinearEquiv.toContinuousLinearEquiv g).toHomeomorph.isOpenMap P (hPb ▸ Metric.isOpen_ball)
  have hx₀V : x₀ ∈ V := mem_biUnion (grnGroup n r).one_mem ⟨x₀, hPb ▸ Metric.mem_ball_self hδ, rfl⟩
  have hVs : IsGrnStable V r := fun g hg _ hv ↦ by
    rcases mem_iUnion₂.mp hv with ⟨h, hh, x, hxP, rfl⟩
    exact mem_iUnion₂.mpr ⟨g * h, (grnGroup n r).mul_mem hg hh, x, hxP, rfl⟩
  refine ⟨δ, hδ, hdisj, hVo, hx₀V, hVs, fun hφd hφi ↦ ?_⟩
  obtain ⟨hWo, Φ, hΦa, hΦe, hΦu⟩ := lem_Phi_holo_of_isGrnStable hr hVo hVs hφd hφi
  exact ⟨hWo, ⟨x₀, hx₀V, rfl⟩, Φ, hΦa, hΦa.differentiableOn, hΦe, hΦu⟩
/-- Subset operator $\mathcal{D}_I$ with $\Delta_{i_0}$ resolved via `deltaOpOriginExt`. -/
noncomputable def grnDiffOpOriginExt (r : ℕ) {n : ℕ} (i₀ : Fin n) (I : Finset (Fin n)) (φ : CMap n)
    (x : Fin n → ℂ) : ℂ := ∑ i ∈ I, (if i = i₀ then deltaOpOriginExt r i₀ φ x else
  deltaOp r i φ x) / ∏ j ∈ I.erase i, (x j ^ r - x i ^ r)
/-- Symmetrized operator $\mathcal{D}_d$ with $\Delta_{i_0}$ resolved via `deltaOpOriginExt`. -/
noncomputable def grnSymmDiffOpOriginExt (d r : ℕ) {n : ℕ} (i₀ : Fin n) (φ : CMap n)
    (x : Fin n → ℂ) : ℂ := (d.factorial : ℂ) *
  ∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard d, grnDiffOpOriginExt r i₀ I φ x
theorem grnSymmDiffOpOriginExt_of_ne_zero {d r n : ℕ} {i₀ : Fin n} {φ : CMap n} {x : Fin n → ℂ}
    (hx : x i₀ ≠ 0) : grnSymmDiffOpOriginExt d r i₀ φ x = grnSymmDiffOp d r φ x := by
  simp only [grnSymmDiffOpOriginExt, grnSymmDiffOp_def, grnDiffOpOriginExt, grnDiffOp_def]; congr 1
  exact Finset.sum_congr rfl fun I _ ↦ Finset.sum_congr rfl fun i _ ↦
    if hi : i = i₀ then by subst hi; simp [deltaOpOriginExt_of_ne_zero hx] else by simp [hi]
/-- Extended chain rule across an isolated coordinate zero $x_{i_0}^0 = 0$. -/
theorem extended_chainRule_isolated_zero {n r : ℕ} (hr : 1 ≤ r) (i₀ : Fin n) {V : Set (Fin n → ℂ)}
    (hVo : IsOpen V) {x₀ : Fin n → ℂ} (hx₀V : x₀ ∈ V) (hxi₀ : x₀ i₀ = 0)
    (hx_ne : ∀ j : Fin n, j ≠ i₀ → x₀ j ≠ 0) (hx_pow : ∀ j k : Fin n, j ≠ k → x₀ j ^ r ≠ x₀ k ^ r)
    {φ Φ : CMap n} (hφd : DiffOn φ V) (hφi : IsGrnInvariantOn V r φ) (hΦa : AnAt Φ (UCoord n r x₀))
    (hφ_Φ : ∀ x ∈ V, φ x = Φ (UCoord n r x)) : ∃ W : Set (Fin n → ℂ), IsOpen W ∧ x₀ ∈ W ∧ W ⊆ V ∧
      ∀ d : Fin n, AnOn (grnSymmDiffOpOriginExt (d.1 + 1) r i₀ φ) W ∧ (∀ x ∈ W, x i₀ ≠ 0 →
        grnSymmDiffOpOriginExt (d.1 + 1) r i₀ φ x = grnSymmDiffOp (d.1 + 1) r φ x) ∧
      grnSymmDiffOpOriginExt (d.1 + 1) r i₀ φ x₀ = pDeriv d Φ (UCoord n r x₀) := by
  classical
  obtain ⟨U_Φ, hUΦa, hUΦo, hUx₀⟩ := eventually_nhds_iff.mp hΦa.eventually_analyticAt
  let W : Set (Fin n → ℂ) := V ∩ (⋂ j : {j : Fin n // j ≠ i₀}, {x | x j.1 ≠ 0}) ∩
    (⋂ p : {p : Fin n × Fin n // p.1 ≠ p.2}, {x | x p.1.1 ^ r ≠ x p.1.2 ^ r}) ∩ UCoord n r ⁻¹' U_Φ
  have hWo : IsOpen W := ((hVo.inter (isOpen_iInter_of_finite fun j : {j : Fin n // j ≠ i₀} ↦
      isOpen_ne_fun (continuous_apply j.1) continuous_const)).inter (isOpen_iInter_of_finite
    fun p : {p : Fin n × Fin n // p.1 ≠ p.2} ↦ isOpen_ne_fun ((continuous_apply p.1.1).pow r)
      ((continuous_apply p.1.2).pow r))).inter (hUΦo.preimage (grn_cont n r))
  have hx₀W : x₀ ∈ W := ⟨⟨⟨hx₀V, mem_iInter.mpr fun j ↦ hx_ne j.1 j.2⟩,
    mem_iInter.mpr fun p ↦ hx_pow p.1.1 p.1.2 p.2⟩, hUx₀⟩; have hWV : W ⊆ V := fun _ hx ↦ hx.1.1.1
  obtain ⟨_, hδ₀_an, _, _⟩ := resolution_deltaOp_origin_of_open hr i₀ hVo hφd
    fun u x hx ↦ hφi _ (coordScale_mem_imprimitiveGroupG1 i₀ u) x hx
  refine ⟨W, hWo, hx₀W, hWV, fun d ↦ ?_⟩
  have hEd : DiffOn (grnSymmDiffOpOriginExt (d.1 + 1) r i₀ φ) W := fun x hxW ↦ by
    have hpj : ∀ j : Fin n, DiffAt (fun z : Fin n → ℂ ↦ z j) x := fun j ↦
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ ℂ) j).differentiableAt
    refine ((differentiableAt_const _).mul (DifferentiableAt.fun_sum fun I _ ↦
      DifferentiableAt.fun_sum fun i _ ↦ ?_)).differentiableWithinAt
    have hnum : DiffAt (fun z ↦ if i = i₀ then deltaOpOriginExt r i₀ φ z else deltaOp r i φ z) x :=
      if hi : i = i₀ then by subst hi; simpa using (hδ₀_an x (hWV hxW)).differentiableAt
      else by simp only [hi, ↓reduceIte]; exact (((differentiableAt_const _).mul ((hpj i).pow
        (r - 1))).inv (mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (pow_ne_zero _
          (mem_iInter.mp hxW.1.1.2 ⟨i, hi⟩)))).mul ((differentiableOn_partialDeriv i hVo
            hφd).differentiableAt (hVo.mem_nhds (hWV hxW)))
    have hden : DiffAt (fun z : Fin n → ℂ ↦ ∏ j ∈ I.erase i, (z j ^ r - z i ^ r)) x :=
      (MvPolynomial.differentiable_eval (∏ j ∈ I.erase i, ((MvPolynomial.X j :
        MvPolynomial (Fin n) ℂ) ^ r - MvPolynomial.X i ^ r)) x).congr_of_eventuallyEq
        (Eventually.of_forall fun z ↦ by simp [map_prod])
    have hdnz : (∏ j ∈ I.erase i, (x j ^ r - x i ^ r)) ≠ 0 := Finset.prod_ne_zero_iff.mpr
      fun j hj ↦ sub_ne_zero.mpr (mem_iInter.mp hxW.1.2 ⟨(j, i), Finset.ne_of_mem_erase hj⟩)
    exact (hnum.mul (hden.inv hdnz)).congr_of_eventuallyEq
      (Eventually.of_forall fun z ↦ (div_eq_mul_inv _ _).symm)
  have hEa := hEd.analyticOnNhd_of_finiteDimensional hWo
  have hpda : AnOn (fun z ↦ pDeriv d Φ (UCoord n r z)) W :=
    fun x hxW ↦ (pd_an hUΦo hUΦa d _ hxW.2).comp (grn_an n r x (mem_univ x))
  let z : ℕ → (Fin n → ℂ) := fun m ↦ upd x₀ i₀ (1 / ((m : ℂ) + 1))
  have hzt : Tendsto z atTop (nhds x₀) := by
    rw [← show upd x₀ i₀ 0 = x₀ by rw [← hxi₀, Function.update_eq_self]]
    refine (continuousAt_pi.mpr fun j ↦ ?_).tendsto.comp
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℂ))
    by_cases hj : j = i₀; · subst hj; simp only [Function.update_self]; exact continuousAt_id
    · simp [hj, continuousAt_const]
  refine ⟨hEa, fun _ _ hx ↦ grnSymmDiffOpOriginExt_of_ne_zero hx, tendsto_nhds_unique
    ((hEa x₀ hx₀W).continuousAt.tendsto.comp hzt) (((hpda x₀ hx₀W).continuousAt.tendsto.comp
      hzt).congr' ((hzt.eventually (hWo.mem_nhds hx₀W)).mono fun m hm ↦ ?_))⟩
  have hzn : z m i₀ ≠ 0 := by simp [z, Function.update_self, Nat.cast_add_one_ne_zero]
  simp only [Function.comp_apply]; rw [grnSymmDiffOpOriginExt_of_ne_zero hzn]
  exact (cor_cor12_chainRule hr d ⟨fun j ↦ if hj : j = i₀ then hj ▸ hzn else
      mem_iInter.mp hm.1.1.2 ⟨j, hj⟩, fun j k hjk ↦ mem_iInter.mp hm.1.2 ⟨(j, k), hjk⟩⟩
    (hUΦa _ hm.2).differentiableAt (eventually_of_mem (hWo.mem_nhds hm) fun w hw ↦
      hφ_Φ w (hWV hw))).symm
/-- Algebraic block structure of fibers along a partial-coincidence stratum. -/
theorem partial_coincidence_block_structure {n M r : ℕ} (hr : 1 ≤ r) {block : Fin n → Fin M}
    (hblock : Function.Surjective block) {b : Fin M → ℂ} (hb : Function.Injective b)
    {x₀ : Fin n → ℂ} (hx₀ : ∀ i : Fin n, x₀ i ^ r = b (block i)) :
    (∀ α : Fin M, b α ≠ 0 → ∃ (a : ℂ) (ζ : Fin (bSet block α).card → rootsOfUnity r ℂ), a ≠ 0 ∧
      a ^ r = b α ∧ ∀ j : Fin (bSet block α).card, x₀ (bElem block α j).1 = ((ζ j : ℂˣ) : ℂ) * a) ∧
    (∀ α : Fin M, b α = 0 → ∀ i ∈ bSet block α, x₀ i = 0) ∧
    (∀ α β : Fin M, b α = 0 → b β = 0 → α = β) := by
  refine ⟨fun α hbα ↦ ?_, fun α hbα i hi ↦ ?_, fun α β hα hβ ↦ hb (hα.trans hβ.symm)⟩
  · obtain ⟨i₀, hi₀⟩ := blockSet_nonempty hblock α; let E := bElem block α
    have hbi₀ : b (block i₀) = b α := by rw [(mem_blockSet_iff block α i₀).mp hi₀]
    have hane : x₀ i₀ ≠ 0 := fun h0 ↦ hbα (by rw [← hbi₀, ← hx₀ i₀, h0, zero_pow (by omega)])
    have hxne : ∀ j, x₀ (E j).1 ≠ 0 := fun j h0 ↦ hbα (by
      rw [← (mem_blockSet_iff block α _).mp (E j).2, ← hx₀, h0, zero_pow (by omega)])
    exact ⟨x₀ i₀, fun j ↦ ⟨Units.mk0 (x₀ (E j).1 / x₀ i₀) (div_ne_zero (hxne j) hane),
      (mem_rootsOfUnity r _).mpr <| Units.ext <| by rw [Units.val_pow_eq_pow_val, Units.val_mk0,
        Units.val_one, div_pow, hx₀, hx₀, (mem_blockSet_iff block α _).mp (E j).2, hbi₀,
        div_self hbα]⟩, hane, by rw [hx₀ i₀, hbi₀], fun j ↦ (div_mul_cancel₀ _ hane).symm⟩
  · exact eq_zero_of_pow_eq_zero (by rw [hx₀ i, (mem_blockSet_iff block α i).mp hi, hbα])
/-- Slice embedding $\mathbb{C}^{|H_\alpha|} \hookrightarrow \mathbb{C}^n$ outside $H_\alpha$. -/
noncomputable def sliceEmb {n M : ℕ} (block : Fin n → Fin M) (α : Fin M) (x₀ : Fin n → ℂ)
    (z : Fin (bSet block α).card → ℂ) (i : Fin n) : ℂ :=
  if hi : i ∈ bSet block α then z ((bElem block α).symm ⟨i, hi⟩) else x₀ i
@[simp] theorem sliceEmb_apply_blockElemEquiv {n M : ℕ} (block : Fin n → Fin M) (α : Fin M)
    (x₀ : Fin n → ℂ) (z : Fin (bSet block α).card → ℂ) (j : Fin (bSet block α).card) :
    sliceEmb block α x₀ z (bElem block α j).1 = z j := by simp [sliceEmb]
theorem sliceEmb_of_notMem {n M : ℕ} (block : Fin n → Fin M) (α : Fin M) (x₀ : Fin n → ℂ)
    (z : Fin (bSet block α).card → ℂ) {i : Fin n} (hi : i ∉ bSet block α) :
    sliceEmb block α x₀ z i = x₀ i := by simp [sliceEmb, hi]
theorem sliceEmb_self {n M : ℕ} (block : Fin n → Fin M) (α : Fin M) (x₀ : Fin n → ℂ) :
    sliceEmb block α x₀ (fun j ↦ x₀ (bElem block α j).1) = x₀ := by
  ext i; by_cases hi : i ∈ bSet block α <;> simp [sliceEmb, hi]
/-- Block lifting of $g \in \mathrm{GL}_{|H_\alpha|}(\mathbb{C})$ fixing outside $H_\alpha$. -/
noncomputable def blockGrnLift {n M : ℕ} (block : Fin n → Fin M) (α : Fin M)
    (g : (Fin (bSet block α).card → ℂ) ≃ₗ[ℂ] (Fin (bSet block α).card → ℂ)) :
    (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ) :=
  let B := bSet block α; let E := bElem block α
  let sp : (Fin n → ℂ) ≃ₗ[ℂ] (Fin B.card → ℂ) × ({i : Fin n // i ∉ B} → ℂ) :=
    { toFun := fun x ↦ (fun j ↦ x (E j).1, fun i ↦ x i.1),
      invFun := fun p i ↦ if hi : i ∈ B then p.1 (E.symm ⟨i, hi⟩) else p.2 ⟨i, hi⟩,
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
      left_inv := fun x ↦ funext fun i ↦ by
        dsimp only; split_ifs with hi
        · exact congrArg x (congrArg Subtype.val (E.apply_symm_apply _))
        · rfl,
      right_inv := fun p ↦ Prod.ext (funext fun j ↦ by
          dsimp only; split_ifs with hj; · simp [E]
          · exact absurd (E j).2 hj) (funext fun i ↦ by dsimp only; simp [i.2]) }
  sp.trans ((g.prodCongr (LinearEquiv.refl ℂ _)).trans sp.symm)
private lemma blockGrnLift_apply {n M : ℕ} (block : Fin n → Fin M) (α : Fin M)
    (g : (Fin (bSet block α).card → ℂ) ≃ₗ[ℂ] (Fin (bSet block α).card → ℂ)) (x : Fin n → ℂ)
    (i : Fin n) : blockGrnLift block α g x i = if hi : i ∈ bSet block α then
      g (fun j ↦ x (bElem block α j).1) ((bElem block α).symm ⟨i, hi⟩) else x i := rfl
theorem blockGrnLift_mem_grnGroup {n M r : ℕ} (block : Fin n → Fin M) (α : Fin M)
    {g : (Fin (bSet block α).card → ℂ) ≃ₗ[ℂ] (Fin (bSet block α).card → ℂ)}
    (hg : g ∈ grnGroup (bSet block α).card r) : blockGrnLift block α g ∈ grnGroup n r := by
  classical
  rcases mem_grnGroup_iff.mp hg with ⟨u, σ, rfl⟩; let e := bElem block α; let u' : Fin n →
    rootsOfUnity r ℂ := fun i ↦ if hi : i ∈ bSet block α then u (e.symm ⟨i, hi⟩) else 1
  refine mem_grnGroup_iff.mpr ⟨u', σ.extendDomain e, LinearEquiv.ext fun x ↦ funext fun i ↦ ?_⟩
  rw [blockGrnLift_apply, monomialLinearEquiv_apply, Equiv.Perm.extendDomain_inv]; dsimp only [u']
  split_ifs with hi
  · rw [Equiv.Perm.extendDomain_apply_subtype _ _ hi, monomialLinearEquiv_apply]
  · rw [Equiv.Perm.extendDomain_apply_not_subtype _ _ hi]; simp
theorem blockGrnLift_sliceEmb {n M : ℕ} (block : Fin n → Fin M) (α : Fin M) (x₀ : Fin n → ℂ)
    (g : (Fin (bSet block α).card → ℂ) ≃ₗ[ℂ] (Fin (bSet block α).card → ℂ))
    (z : Fin (bSet block α).card → ℂ) : blockGrnLift block α g (sliceEmb block α x₀ z) =
      sliceEmb block α x₀ (g z) := by
  ext i; rw [blockGrnLift_apply, show (fun j ↦ sliceEmb block α x₀ z (bElem block α j).1) = z from
    funext fun j ↦ sliceEmb_apply_blockElemEquiv block α x₀ z j]; dsimp only [sliceEmb]
  split_ifs with hi <;> rfl
/-- Reduction of nonzero-type blocks on a partial-coincidence stratum to the total diagonal. -/
theorem nonzero_block_reduction {n M r : ℕ} (hr : 1 ≤ r) (block : Fin n → Fin M) (α : Fin M)
    {b : Fin M → ℂ} {x₀ : Fin n → ℂ} (hx₀ : ∀ i : Fin n, x₀ i ^ r = b (block i)) (hbα : b α ≠ 0) :
    let m := (bSet block α).card; let x₀_α : Fin m → ℂ := fun j ↦ x₀ (bElem block α j).1
    sliceEmb block α x₀ x₀_α = x₀ ∧ x₀_α ∈ totalDiagonal m r ∩ regularDomain m ∧
    (∀ g ∈ grnGroup m r, ∀ z : Fin m → ℂ, blockGrnLift block α g ∈ grnGroup n r ∧
      blockGrnLift block α g (sliceEmb block α x₀ z) = sliceEmb block α x₀ (g z)) ∧
    (∀ (k : ℕ) (seq : List (Fin m)), 1 ≤ k → k ≤ m → 1 ≤ seq.length → seq.length ≠ k →
      deltaSeq r seq (fun z ↦ peval z (grnDualCoord m k r ℂ)) x₀_α = 0) ∧
    (∀ (k d : ℕ) (j : Fin m), 1 ≤ k → k ≤ m → 1 ≤ d →
      iteratedPartialDeriv j d (fun z ↦ peval z (grnDualCoord m k r ℂ)) x₀_α = if k ≤ d ∧ d ≤ k * r
        then (kappa r d k : ℂ) * x₀_α j ^ (k * r - d) * gammaConst k m else 0) := by
  intro m x₀_α; have hT : x₀_α ∈ totalDiagonal m r := fun j₁ j₂ ↦ by
    dsimp only [x₀_α]; rw [hx₀, hx₀, (mem_blockSet_iff block α _).mp (bElem block α j₁).2,
      (mem_blockSet_iff block α _).mp (bElem block α j₂).2]
  have hreg : x₀_α ∈ regularDomain m := fun j h0 ↦ hbα <| by
    have hp : x₀_α j ^ r = b α := by dsimp only [x₀_α]; rw [hx₀,
      (mem_blockSet_iff block α _).mp (bElem block α j).2]
    rw [h0, zero_pow (by omega)] at hp; exact hp.symm
  exact ⟨sliceEmb_self block α x₀, ⟨hT, hreg⟩, fun g hg z ↦ ⟨blockGrnLift_mem_grnGroup block α hg,
    blockGrnLift_sliceEmb block α x₀ g z⟩, fun k s hk hm hp hn ↦
      prop_thm16delta_deltaSeq_grnDualCoord_totalDiagonal hr hk hm s hp hn ⟨hT, hreg⟩,
    fun k d j hk hm hd ↦ thm_16brut_eval hr hk hm hd hT j⟩
/-- Block symmetrized transferred operator $\mathcal{D}_{H_\alpha}^d$. -/
noncomputable def blockGrnSymmDiffOp {n : ℕ} (H : Finset (Fin n)) (d r : ℕ) (φ : CMap n)
    (x : Fin n → ℂ) : ℂ := (d.factorial : ℂ) * ∑ I ∈ H.powersetCard d, grnDiffOp I r φ x
/-- Resolved block derivation $\Delta_{H_\alpha}^d$ at $x^0$. -/
noncomputable def gitBlockDeriv {n M : ℕ} (block : Fin n → Fin M) (b : Fin M → ℂ) (x₀ : Fin n → ℂ)
    (r : ℕ) (p : BIdx block) (φ : CMap n) : ℂ :=
  if b p.1 = 0 then deltaOpOriginExt r (bElem block p.1 p.2).1 φ x₀
  else limUnder (nhdsWithin x₀ {x | InjOn (powVec r x) (bSet block p.1)})
    (fun x ↦ blockGrnSymmDiffOp (bSet block p.1) (p.2.1 + 1) r φ x)
local notation "gDeriv" => gitBlockDeriv
@[simp] theorem gitBlockDeriv_of_eq_zero {n M : ℕ} (block : Fin n → Fin M) (b : Fin M → ℂ)
    (x₀ : Fin n → ℂ) (r : ℕ) (p : BIdx block) (hp : b p.1 = 0) (φ : CMap n) : gDeriv block b x₀
      r p φ = deltaOpOriginExt r (bElem block p.1 p.2).1 φ x₀ := by simp [gitBlockDeriv, hp]
@[simp] theorem gitBlockDeriv_of_ne_zero {n M : ℕ} (block : Fin n → Fin M) (b : Fin M → ℂ)
    (x₀ : Fin n → ℂ) (r : ℕ) (p : BIdx block) (hp : b p.1 ≠ 0) (φ : CMap n) :
    gDeriv block b x₀ r p φ = limUnder (nhdsWithin x₀ {x | InjOn (powVec r x) (bSet block p.1)})
      (fun x ↦ blockGrnSymmDiffOp (bSet block p.1) (p.2.1 + 1) r φ x) := by simp [gitBlockDeriv, hp]
private lemma dense_injOn_powVec_blk {n M r : ℕ} (hr : 1 ≤ r) (block : Fin n → Fin M) (α : Fin M) :
    Dense {x : Fin n → ℂ | InjOn (powVec r x) (bSet block α)} :=
  ((dense_iInter_of_isOpen (ι := {p : Fin n × Fin n // p.1 ≠ p.2}) (fun p ↦ isOpen_ne_fun
      (continuous_apply p.1.1) (continuous_apply p.1.2)) fun p ↦ by
    rw [Metric.dense_iff]; intro y ε hε; by_cases h : y p.1.1 ≠ y p.1.2
    · exact ⟨y, Metric.mem_ball_self hε, h⟩
    · push Not at h; refine ⟨upd y p.1.1 (y p.1.1 + ((ε / 2 : ℝ) : ℂ)), Metric.mem_ball.mpr
        ((dist_pi_lt_iff hε).mpr fun k ↦ ?_), by simp [Function.update_self,
          Function.update_of_ne p.2.symm, ← h, hε.ne']⟩
      by_cases hk : k = p.1.1
      · subst hk; simpa [dist_eq_norm, Complex.norm_real, abs_of_pos hε] using half_lt_self hε
      · simp [Function.update_of_ne hk, hε]).mono
    (show _ ⊆ {y : Fin n → ℂ | InjOn y (bSet block α)} from fun y hy i _ j _ e ↦ by
      by_contra hn; exact mem_iInter.mp hy ⟨(i, j), hn⟩ e)).preimage (isOpenMap_powVec hr)
private lemma deltaOp_powVec {r n : ℕ} (hr : 1 ≤ r) (i : Fin n) {η φ : CMap n} {x : Fin n → ℂ}
    (hxi : x i ≠ 0) (hη : DiffAt η (powVec r x)) (hφ : φ =ᶠ[nhds x] fun z ↦ η (powVec r z)) :
    deltaOp r i φ x = pDeriv i η (powVec r x) := by
  classical
  rw [deltaOp_congr_nhds i hφ]; have hl : (fun t ↦ η (powVec r (upd x i t))) =
    fun t ↦ η (upd (powVec r x) i (t ^ r)) := funext fun t ↦ congrArg η <| funext fun j ↦ by
      by_cases hj : j = i <;> simp [hj, powVec_apply]
  have hcd := ((powVec_apply r x i ▸ diffAt_upd hη i).hasDerivAt.comp (x i)
    (hasDerivAt_pow r (x i))).deriv; have hnz : (r : ℂ) * x i ^ (r - 1) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (pow_ne_zero _ hxi)
  rw [deltaOp_def, partialDeriv_def, hl, show deriv (fun t ↦ η (upd (powVec r x) i (t ^ r))) (x i) =
    deriv (fun u ↦ η (upd (powVec r x) i u)) (x i ^ r) * ((r : ℂ) * x i ^ (r - 1)) from hcd,
    partialDeriv_def, powVec_apply, mul_comm _ ((r : ℂ) * x i ^ (r - 1)), ← mul_assoc,
    inv_mul_cancel₀ hnz, one_mul]
/-- Agreement of resolved $x$-side block derivations with $y$-side block partial derivatives. -/
theorem gitBlockDeriv_tendsto_and_eq_partialDeriv {n M r : ℕ} (hr : 1 ≤ r) {block : Fin n → Fin M}
    {b : Fin M → ℂ} {x₀ : Fin n → ℂ} (hx₀ : ∀ i : Fin n, x₀ i ^ r = b (block i))
    (hnull : ∀ α : Fin M, b α = 0 → (bSet block α).card ≤ 1) {V : Set (Fin n → ℂ)} (hVo : IsOpen V)
    (hx₀V : x₀ ∈ V) {φ Φ ψ : CMap n} (hφd : DiffOn φ V) (hφi : IsGrnInvariantOn V r φ)
    (hΦa : AnAt Φ (UCoord n r x₀)) (hφ_Φ : ∀ x ∈ V, φ x = Φ (UCoord n r x)) (hψa : AnAt ψ
      (bMap block (powVec r x₀))) (hΦ_ψ : (fun y ↦ Φ (uMap n y)) =ᶠ[nhds (powVec r x₀)] fun y ↦
      ψ (bMap block y)) (p : BIdx block) : (b p.1 ≠ 0 → Tendsto (fun x ↦ blockGrnSymmDiffOp
      (bSet block p.1) (p.2.1 + 1) r φ x) (nhdsWithin x₀ {x | InjOn (powVec r x) (bSet block p.1)})
      (nhds (gDeriv block b x₀ r p φ))) ∧ gDeriv block b x₀ r p φ = pDeriv (bCoord block p) ψ
      (bMap block (powVec r x₀)) := by
  classical
  let y₀ := powVec r x₀; let η : CMap n := fun y ↦ Φ (uMap n y)
  have hηa : AnAt η y₀ := ((grnDual_eq n r x₀) ▸ hΦa).comp (analyticOnNhd_dualSymmMap n y₀
    (mem_univ y₀))
  obtain ⟨U_η, hUηa, hUηo, hy₀U⟩ := eventually_nhds_iff.mp hηa.eventually_analyticAt
  by_cases hbα : b p.1 = 0
  · refine ⟨fun hne ↦ absurd hbα hne, ?_⟩; rw [gitBlockDeriv_of_eq_zero block b x₀ r p hbα]
    have hc1 : (bSet block p.1).card = 1 := le_antisymm (hnull p.1 hbα) (Nat.zero_lt_of_lt p.2.isLt)
    let i₀ : Fin n := (bElem block p.1 p.2).1; have hbeq : bSet block p.1 = {i₀} :=
      Finset.eq_singleton_iff_unique_mem.mpr ⟨(bElem block p.1 p.2).2, fun j hj ↦
        Finset.card_le_one.mp (hnull p.1 hbα) j hj i₀ (bElem block p.1 p.2).2⟩
    have hge : pDeriv i₀ η y₀ = deltaOpOriginExt r i₀ φ x₀ := resolution_deltaOp_origin_unique hr i₀
      (hVo.inter (hUηo.preimage (continuous_powVec n r))) ⟨hx₀V, hy₀U⟩ (hφd.mono inter_subset_left)
      (fun u x hx ↦ hφi _ (coordScale_mem_imprimitiveGroupG1 i₀ u) x hx.1)
      (ContinuousAt.comp (g := pDeriv i₀ η) (f := powVec r)
        (pd_an hUηo hUηa i₀ y₀ hy₀U).continuousAt (continuous_powVec n r).continuousAt)
      fun x hxW hxi ↦ (deltaOp_powVec hr i₀ hxi (hUηa _ hxW.2).differentiableAt
        (eventually_of_mem (hVo.mem_nhds hxW.1) fun z hz ↦ by rw [hφ_Φ z hz, grnDual_eq])).symm
    have hbop : blockSymmDiffOpY (bSet block p.1) 1 η y₀ = pDeriv i₀ η y₀ := by
      rw [hbeq, blockSymmDiffOpY_def, Nat.factorial_one, Nat.cast_one, one_mul,
        Finset.powersetCard_one, Finset.sum_map]; simp [diffOpY_def]
    rw [← hge, ← hbop, blockSymmDiffOpY_comp_blockDualMap block p.1 (by omega : 1 ≤ 1)
      (by omega : 1 ≤ (bSet block p.1).card)
      (by rw [hbeq, Finset.coe_singleton]; exact injOn_singleton y₀ i₀) hψa.differentiableAt hΦ_ψ,
      show (⟨0, by omega⟩ : Fin _) = p.2 from Fin.ext (by have := p.2.isLt; omega)]
  · have hbnz : ∀ i ∈ bSet block p.1, x₀ i ≠ 0 := fun i hi h0 ↦ hbα <| by
      have hp := hx₀ i; rw [h0, zero_pow (by omega), (mem_blockSet_iff block p.1 i).mp hi] at hp
      exact hp.symm
    let O_α : Set (Fin n → ℂ) := V ∩ (⋂ i ∈ bSet block p.1, {x | x i ≠ 0}) ∩ powVec r ⁻¹' U_η
    have hOo : IsOpen O_α := (hVo.inter (isOpen_biInter_finset fun i _ ↦ isOpen_ne_fun
      (continuous_apply i) continuous_const)).inter (hUηo.preimage (continuous_powVec n r))
    obtain ⟨U_ψ, hUψa, hUψo, hby₀⟩ := eventually_nhds_iff.mp hψa.eventually_analyticAt
    let idx := bCoord block p; have hlc : ContinuousAt (fun x ↦ pDeriv idx ψ (bMap block
        (powVec r x))) x₀ := ((pd_an hUψo hUψa idx _ hby₀).continuousAt.comp
      (continuous_blockDualMap block).continuousAt).comp (continuous_powVec n r).continuousAt
    have hev : ∀ᶠ x in nhds x₀, x ∈ O_α ∧ bMap block (powVec r x) ∈ U_ψ ∧
        (η =ᶠ[nhds (powVec r x)] fun z ↦ ψ (bMap block z)) := eventually_and.mpr
      ⟨hOo.mem_nhds ⟨⟨hx₀V, mem_iInter₂.mpr hbnz⟩, hy₀U⟩, eventually_and.mpr
        ⟨((continuous_blockDualMap block).continuousAt.comp
          (continuous_powVec n r).continuousAt).tendsto.eventually (hUψo.mem_nhds hby₀),
        (continuous_powVec n r).continuousAt.tendsto.eventually
          (eventually_eventually_nhds.mpr hΦ_ψ)⟩⟩
    have ht : Tendsto (fun x ↦ blockGrnSymmDiffOp (bSet block p.1) (p.2.1 + 1) r φ x)
        (nhdsWithin x₀ {x | InjOn (powVec r x) (bSet block p.1)})
        (nhds (pDeriv idx ψ (bMap block y₀))) := by
      refine (hlc.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
      filter_upwards [nhdsWithin_le_nhds hev, self_mem_nhdsWithin] with x ⟨hxO, hxψ, hxη⟩ hxi
      have hop : blockGrnSymmDiffOp (bSet block p.1) (p.2.1 + 1) r φ x =
          blockSymmDiffOpY (bSet block p.1) (p.2.1 + 1) η (powVec r x) := by
        dsimp only [blockGrnSymmDiffOp]; rw [blockSymmDiffOpY_def]; congr 1
        refine Finset.sum_congr rfl fun I hI ↦ ?_; rw [grnDiffOp_def, diffOpY_def]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [deltaOp_powVec hr i (mem_iInter₂.mp hxO.1.2 i ((Finset.mem_powersetCard.mp hI).1 hi))
          (hUηa _ hxO.2).differentiableAt (eventually_of_mem (hVo.mem_nhds hxO.1.1) fun z hz ↦ by
            rw [hφ_Φ z hz, grnDual_eq])]; rfl
      exact (hop.trans (blockSymmDiffOpY_comp_blockDualMap block p.1 (Nat.succ_pos p.2.1) p.2.isLt
        hxi (hUψa _ hxψ).differentiableAt hxη)).symm
    have : NeBot (nhdsWithin x₀ {x | InjOn (powVec r x) (bSet block p.1)}) :=
      mem_closure_iff_nhdsWithin_neBot.mp ((dense_injOn_powVec_blk hr block p.1).closure_eq ▸
        mem_univ x₀)
    have hle := ht.limUnder_eq; rw [gitBlockDeriv_of_ne_zero block b x₀ r p hbα]
    exact ⟨fun _ ↦ hle ▸ ht, hle⟩
private alias gDeriv_eq := gitBlockDeriv_tendsto_and_eq_partialDeriv
private lemma blkDual_rep {n M : ℕ} (block : Fin n → Fin M) {y₀ : Fin n → ℂ} {Φ : CMap n}
    (hΦa : AnAt Φ (uMap n y₀)) : ∃ ψ : CMap n, AnAt ψ (bMap block y₀) ∧
      ((fun y ↦ Φ (uMap n y)) =ᶠ[nhds y₀] fun y ↦ ψ (bMap block y)) := by
  obtain ⟨U_Φ, hUΦa, hUΦo, hy₀U⟩ := eventually_nhds_iff.mp hΦa.eventually_analyticAt
  have hUyo : IsOpen (uMap n ⁻¹' U_Φ) := hUΦo.preimage (continuous_dualSymmMap n)
  obtain ⟨_, ψ, hψa, hψe⟩ := blockDualMap_holomorphic_descent block hUyo (fun y hy ↦ ((hUΦa _
    hy).comp (analyticOnNhd_dualSymmMap n y (mem_univ y))).differentiableAt.differentiableWithinAt)
    (fun σ _ _ _ _ ↦ congrArg Φ (dualSymmMap_eq_iff.mpr ⟨σ, funext fun _ ↦ by simp⟩))
  exact ⟨ψ, hψa _ ⟨y₀, hy₀U, rfl⟩, eventually_of_mem (hUyo.mem_nhds hy₀U) hψe⟩
private lemma blkDual_coord {n M : ℕ} (block : Fin n → Fin M) (k : Fin n) : ∃ ψk : CMap n,
    AnOn ψk (bMap block '' univ) ∧ ∀ y, uMap n y k = ψk (bMap block y) :=
  let ⟨_, ψk, hψka, hψke⟩ := blockDualMap_holomorphic_descent block isOpen_univ (fun y _ ↦
    (differentiableAt_pi.mp (analyticOnNhd_dualSymmMap n y (mem_univ y)).differentiableAt
      k).differentiableWithinAt) fun σ _ _ _ _ ↦
    congrFun (dualSymmMap_eq_iff.mpr ⟨σ, funext fun _ ↦ by simp⟩) k
  ⟨ψk, hψka, fun y ↦ hψke y (mem_univ y)⟩
private lemma gitDeriv_coord {n M r : ℕ} (hr : 1 ≤ r) {block : Fin n → Fin M} {b : Fin M → ℂ}
    {x₀ : Fin n → ℂ} (hx₀ : ∀ i : Fin n, x₀ i ^ r = b (block i))
    (hnull : ∀ α : Fin M, b α = 0 → (bSet block α).card ≤ 1) {ψk : CMap n} (k : Fin n)
    (hψka : AnOn ψk (bMap block '' univ)) (hψke : ∀ y : Fin n → ℂ, uMap n y k = ψk (bMap block y))
    (p : BIdx block) : gDeriv block b x₀ r p (fun x ↦ UCoord n r x k) =
      pDeriv (bCoord block p) ψk (bMap block (powVec r x₀)) :=
  (gDeriv_eq hr hx₀ hnull isOpen_univ (mem_univ x₀) (fun x _ ↦
    (differentiableAt_pi.mp (grn_an n r x (mem_univ x)).differentiableAt k).differentiableWithinAt)
    (grn_inv_comp hr fun w ↦ w k) ((ContinuousLinearMap.proj (R := ℂ)
      (φ := fun _ : Fin n ↦ ℂ) k).analyticAt _) (fun _ _ ↦ rfl)
    (hψka _ ⟨powVec r x₀, mem_univ _, rfl⟩) (Eventually.of_forall hψke) p).2
/-- Leibniz rule at $x^0$ for resolved block derivations $\Delta_{H_\alpha}^d$. -/
theorem gitBlockDeriv_leibniz {n M r : ℕ} (hr : 1 ≤ r) {block : Fin n → Fin M} {b : Fin M → ℂ}
    {x₀ : Fin n → ℂ} (hx₀ : ∀ i : Fin n, x₀ i ^ r = b (block i))
    (hnull : ∀ α : Fin M, b α = 0 → (bSet block α).card ≤ 1) {V : Set (Fin n → ℂ)} (hVo : IsOpen V)
    (hVs : IsGrnStable V r) (hx₀V : x₀ ∈ V) {φ₁ φ₂ : CMap n} (hφ₁d : DiffOn φ₁ V)
    (hφ₂d : DiffOn φ₂ V) (hφ₁i : IsGrnInvariantOn V r φ₁) (hφ₂i : IsGrnInvariantOn V r φ₂)
    (p : BIdx block) : gDeriv block b x₀ r p (fun x ↦ φ₁ x * φ₂ x) =
      gDeriv block b x₀ r p φ₁ * φ₂ x₀ + φ₁ x₀ * gDeriv block b x₀ r p φ₂ := by
  have hd : ∀ φ : CMap n, DiffOn φ V → IsGrnInvariantOn V r φ → ∃ Φ ψ : CMap n,
      AnAt Φ (UCoord n r x₀) ∧ (∀ x ∈ V, φ x = Φ (UCoord n r x)) ∧
      AnAt ψ (bMap block (powVec r x₀)) ∧ ((fun y ↦ Φ (uMap n y)) =ᶠ[nhds (powVec r x₀)]
        fun y ↦ ψ (bMap block y)) ∧ φ x₀ = ψ (bMap block (powVec r x₀)) ∧
      gDeriv block b x₀ r p φ = pDeriv (bCoord block p) ψ (bMap block (powVec r x₀)) := by
    intro φ hφd hφi; obtain ⟨_, Φ, hΦa, hφ_Φ, _⟩ := lem_Phi_holo_of_isGrnStable hr hVo hVs hφd hφi
    have hΦ0 : AnAt Φ (UCoord n r x₀) := hΦa _ ⟨x₀, hx₀V, rfl⟩
    obtain ⟨ψ, hψa, hΦ_ψ⟩ := blkDual_rep block ((grnDual_eq n r x₀) ▸ hΦ0)
    exact ⟨Φ, ψ, hΦ0, hφ_Φ, hψa, hΦ_ψ, by rw [hφ_Φ x₀ hx₀V, grnDual_eq]; exact hΦ_ψ.eq_of_nhds,
      (gDeriv_eq hr hx₀ hnull hVo hx₀V hφd hφi hΦ0 hφ_Φ hψa hΦ_ψ p).2⟩
  obtain ⟨Φ₁, ψ₁, hΦ₁, hφ₁Φ, hψ₁, hΦ₁ψ, hv₁, hd₁⟩ := hd φ₁ hφ₁d hφ₁i
  obtain ⟨Φ₂, ψ₂, hΦ₂, hφ₂Φ, hψ₂, hΦ₂ψ, hv₂, hd₂⟩ := hd φ₂ hφ₂d hφ₂i
  have h12 := (gDeriv_eq hr hx₀ hnull hVo hx₀V (hφ₁d.mul hφ₂d) (fun g hg x hx ↦ by
      change φ₁ (g x) * φ₂ (g x) = φ₁ x * φ₂ x; rw [hφ₁i g hg x hx, hφ₂i g hg x hx])
    (hΦ₁.mul hΦ₂) (fun x hx ↦ by change φ₁ x * φ₂ x = Φ₁ _ * Φ₂ _; rw [hφ₁Φ x hx, hφ₂Φ x hx])
    (hψ₁.mul hψ₂) (hΦ₁ψ.mp (hΦ₂ψ.mono fun y h2 h1 ↦ by
      dsimp only at h1 h2; change Φ₁ _ * Φ₂ _ = ψ₁ _ * ψ₂ _; rw [h1, h2])) p).2
  change gDeriv block b x₀ r p (fun x ↦ φ₁ x * φ₂ x) = pDeriv (bCoord block p)
    (fun y ↦ ψ₁ y * ψ₂ y) (bMap block (powVec r x₀)) at h12
  rw [h12, hd₁, hd₂, hv₁, hv₂, partialDeriv_mul (bCoord block p)
    (diffAt_upd hψ₁.differentiableAt _) (diffAt_upd hψ₂.differentiableAt _)]
/-- Chain rule in $U$-coordinates at $x^0$ for resolved block derivations $\Delta_{H_\alpha}^d$. -/
theorem gitBlockDeriv_chainRule {n M r : ℕ} (hr : 1 ≤ r) {block : Fin n → Fin M} {b : Fin M → ℂ}
    {x₀ : Fin n → ℂ} (hx₀ : ∀ i : Fin n, x₀ i ^ r = b (block i))
    (hnull : ∀ α : Fin M, b α = 0 → (bSet block α).card ≤ 1) {Φ : CMap n}
    (hΦa : AnAt Φ (UCoord n r x₀)) (p : BIdx block) :
    gDeriv block b x₀ r p (fun x ↦ Φ (UCoord n r x)) =
      ∑ k : Fin n, gDeriv block b x₀ r p (fun x ↦ UCoord n r x k) * pDeriv k Φ (UCoord n r x₀) := by
  classical
  let y₀ := powVec r x₀; obtain ⟨U_Φ, hUΦa, hUΦo, hUx₀⟩ :=
    eventually_nhds_iff.mp hΦa.eventually_analyticAt
  have hΦa' : AnAt Φ (uMap n y₀) := (grnDual_eq n r x₀) ▸ hΦa
  obtain ⟨ψ, hψa, hΦ_ψ⟩ := blkDual_rep block hΦa'; choose ψk hψka hψke using blkDual_coord block
  have hlhs := (gDeriv_eq hr hx₀ hnull (hUΦo.preimage (grn_cont n r)) hUx₀ (fun x hx ↦ ((hUΦa _
    hx).comp (grn_an n r x (mem_univ x))).differentiableAt.differentiableWithinAt)
    (grn_inv_comp hr Φ) hΦa (fun _ _ ↦ rfl) hψa hΦ_ψ p).2
  change gDeriv block b x₀ r p (fun x ↦ Φ (UCoord n r x)) = _ at hlhs
  have hψc : ψ =ᶠ[nhds (bMap block y₀)] fun w ↦ Φ (fun k ↦ ψk k w) := by
    obtain ⟨U_y, hUye, hUyo, hy₀U⟩ := eventually_nhds_iff.mp hΦ_ψ
    refine eventually_of_mem ((isOpenMap_blockDualMap block U_y hUyo).mem_nhds ⟨y₀, hy₀U, rfl⟩) ?_
    rintro _ ⟨y, hyU, rfl⟩; have hye := hUye y hyU; dsimp only at hye; rw [← hye]; congr 1
    ext k; exact hψke k y
  have harg : (fun k ↦ ψk k (bMap block y₀)) = uMap n y₀ := funext fun k ↦ (hψke k y₀).symm
  have hcpd := pd_comp_pi (bCoord block p) (fun k ↦ (hψka k _
    ⟨y₀, mem_univ y₀, rfl⟩).differentiableAt) (harg ▸ hΦa'.differentiableAt)
  rw [harg] at hcpd; rw [hlhs, partialDeriv_congr_nhds _ hψc, hcpd]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [gitDeriv_coord hr hx₀ hnull k (hψka k) (hψke k) p, grnDual_eq, mul_comm]
/-- The $n \times n$ transition Jacobian matrix with entry $\Delta_{H_\alpha}^d(U_k)(x^0)$. -/
noncomputable def gitTransitionMatrix {n M : ℕ} (block : Fin n → Fin M) (b : Fin M → ℂ)
    (x₀ : Fin n → ℂ) (r : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun m k ↦ gDeriv block b x₀ r ((bCoord block).symm m) (fun x ↦ UCoord n r x k)
@[simp] theorem gitTransitionMatrix_apply {n M : ℕ} (block : Fin n → Fin M) (b : Fin M → ℂ)
    (x₀ : Fin n → ℂ) (r : ℕ) (m k : Fin n) : gitTransitionMatrix block b x₀ r m k =
      gDeriv block b x₀ r ((bCoord block).symm m) (fun x ↦ UCoord n r x k) := rfl
/-- Invertibility of the $n \times n$ transition Jacobian matrix at $x^0$. -/
theorem isUnit_det_gitTransitionMatrix {n M r : ℕ} (hr : 1 ≤ r) {block : Fin n → Fin M}
    {b : Fin M → ℂ} (hb : Function.Injective b) {x₀ : Fin n → ℂ}
    (hx₀ : ∀ i : Fin n, x₀ i ^ r = b (block i))
    (hnull : ∀ α : Fin M, b α = 0 → (bSet block α).card ≤ 1) :
    IsUnit (gitTransitionMatrix block b x₀ r).det := by
  classical
  obtain ⟨δ, hδ, hδOM⟩ := Metric.isOpen_iff.mp (isOpen_iInter_of_finite
    fun p : {p : Fin M × Fin M // p.1 ≠ p.2} ↦ isOpen_ne_fun (continuous_apply p.1.1)
      (continuous_apply p.1.2)) b (mem_iInter.mpr fun p ↦ hb.ne p.2)
  let y₀ := powVec r x₀; let U_y : Set (Fin n → ℂ) := univ.pi fun i ↦ Metric.ball (y₀ i) δ
  have hUyo : IsOpen U_y := isOpen_set_pi finite_univ fun _ _ ↦ Metric.isOpen_ball
  have hy₀U : y₀ ∈ U_y := fun _ _ ↦ Metric.mem_ball_self hδ
  have hfib : ∀ y₁ ∈ U_y, ∀ y₂ ∈ U_y, (uMap n y₁ = uMap n y₂ ↔ bMap block y₁ = bMap block y₂) := by
    intro y₁ hy₁ y₂ hy₂; rw [dualSymmMap_eq_iff, blockDualMap_eq_iff]
    refine ⟨fun ⟨σ, hσ⟩ ↦ ⟨σ, fun i ↦ ?_, hσ⟩, fun ⟨σ, _, hσ⟩ ↦ ⟨σ, hσ⟩⟩; by_contra hne
    let w := upd (upd b (block (σ i)) (y₁ (σ i))) (block i) (y₁ (σ i))
    have hwb : w ∈ Metric.ball b δ := by
      rw [Metric.mem_ball, dist_pi_lt_iff hδ]; intro α; by_cases h1 : α = block i
      · subst h1; simp only [w, Function.update_self]; have hy₂i : dist (y₂ i) (b (block i)) < δ :=
          by simpa [y₀, powVec_apply, hx₀ i] using hy₂ i (mem_univ i)
        rwa [← congrFun hσ i] at hy₂i
      · by_cases h2 : α = block (σ i)
        · subst h2; simp only [w, Function.update_of_ne h1, Function.update_self]
          simpa [y₀, powVec_apply, hx₀ (σ i)] using hy₁ (σ i) (mem_univ (σ i))
        · simp [w, h1, h2, hδ]
    have hwi : Function.Injective w := fun α β hab ↦
      by_contra fun hn ↦ mem_iInter.mp (hδOM hwb) ⟨(α, β), hn⟩ hab
    exact hne (hwi (by simp [w, hne]))
  have hΘx : ∀ m : Fin n, ∃ Θm : CMap n, AnOn Θm (uMap n '' U_y) ∧
      ∀ y ∈ U_y, bMap block y m = Θm (uMap n y) := fun m ↦
    (symmetric_holomorphic_descent_dualSymmY hUyo (fun y _ ↦ (differentiableAt_pi.mp
      (analyticOnNhd_blockDualMap block y (mem_univ y)).differentiableAt m).differentiableWithinAt)
      fun σ y hy hy' ↦ congrFun ((hfib _ hy' _ hy).mp
        (dualSymmMap_eq_iff.mpr ⟨σ, funext fun _ ↦ by simp⟩)) m).2
  choose Θ hΘa hΘe using hΘx; let J_Θ := Matrix.of fun m k : Fin n ↦ pDeriv k (Θ m) (UCoord n r x₀)
  have hVo : IsOpen (powVec r ⁻¹' U_y) := hUyo.preimage (continuous_powVec n r)
  have hinv : gitTransitionMatrix block b x₀ r * J_Θᵀ = 1 := by
    ext m' m; rw [Matrix.mul_apply, Matrix.one_apply]
    have hΘ0 : AnAt (Θ m) (UCoord n r x₀) := (grnDual_eq n r x₀).symm ▸ hΘa m _ ⟨y₀, hy₀U, rfl⟩
    have hφd : DiffOn (fun x ↦ Θ m (UCoord n r x)) (powVec r ⁻¹' U_y) := fun x hx ↦
      ((grnDual_eq n r x ▸ hΘa m _ ⟨powVec r x, hx, rfl⟩).comp
        (grn_an n r x (mem_univ x))).differentiableAt.differentiableWithinAt
    have hψa : AnAt (fun w : Fin n → ℂ ↦ w m) (bMap block y₀) :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ ℂ) m).analyticAt _
    have hch := gitBlockDeriv_chainRule hr hx₀ hnull hΘ0 ((bCoord block).symm m')
    have hdv := (gDeriv_eq hr hx₀ hnull hVo hy₀U hφd (grn_inv_comp hr (Θ m)) hΘ0 (fun _ _ ↦ rfl)
      hψa (eventually_of_mem (hUyo.mem_nhds hy₀U) fun y hy ↦ (hΘe m y hy).symm)
      ((bCoord block).symm m')).2; rw [Equiv.apply_symm_apply, partialDeriv_def] at hdv
    have hpj : deriv (fun t ↦ upd (bMap block y₀) m' t m) (bMap block y₀ m') =
        if m' = m then 1 else 0 := if hm : m' = m then by subst hm; simp [Function.update_self]
      else by simp [Function.update_of_ne (Ne.symm hm), hm]
    rw [← hpj, ← hdv, hch]; rfl
  have hdet := congrArg Matrix.det hinv; rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one]
    at hdet; exact isUnit_iff_exists_inv.mpr ⟨J_Θ.det, hdet⟩
/-- Tangent-space basis of $\mathbb{C}^n / G(r, n)$ away from multiple-zero strata. -/
noncomputable def gitTangentBasis {n M r : ℕ} (hr : 1 ≤ r) {block : Fin n → Fin M} {b : Fin M → ℂ}
    (hb : Function.Injective b) {x₀ : Fin n → ℂ} (hx₀ : ∀ i : Fin n, x₀ i ^ r = b (block i))
    (hnull : ∀ α : Fin M, b α = 0 → (bSet block α).card ≤ 1) :
    Module.Basis (Fin n) ℂ ((Fin n → ℂ) →ₗ[ℂ] ℂ) :=
  Module.Basis.ofEquivFun ((LinearMap.lsum ℂ (fun _ : Fin n ↦ ℂ) ℂ).symm.trans
    ((LinearEquiv.piCongrRight fun _ ↦ LinearMap.ringLmapEquivSelf ℂ ℂ ℂ).trans
      ((gitTransitionMatrix block b x₀ r).toLinearEquiv (Pi.basisFun ℂ (Fin n))
        (isUnit_det_gitTransitionMatrix hr hb hx₀ hnull))))
theorem gitTangentBasis_repr_apply {n M r : ℕ} (hr : 1 ≤ r) {block : Fin n → Fin M} {b : Fin M → ℂ}
    (hb : Function.Injective b) {x₀ : Fin n → ℂ} (hx₀ : ∀ i : Fin n, x₀ i ^ r = b (block i))
    (hnull : ∀ α : Fin M, b α = 0 → (bSet block α).card ≤ 1) (df : (Fin n → ℂ) →ₗ[ℂ] ℂ)
    (m : Fin n) : (gitTangentBasis hr hb hx₀ hnull).repr df m =
      ∑ k : Fin n, gitTransitionMatrix block b x₀ r m k * df (Pi.single k 1) := by
  rw [gitTangentBasis, Module.Basis.ofEquivFun_repr_apply, LinearEquiv.trans_apply,
    LinearEquiv.trans_apply, Matrix.toLinearEquiv_basisFun_apply]; rfl
theorem gitTangentBasis_repr_fderiv {n M r : ℕ} (hr : 1 ≤ r) {block : Fin n → Fin M} {b : Fin M → ℂ}
    (hb : Function.Injective b) {x₀ : Fin n → ℂ} (hx₀ : ∀ i : Fin n, x₀ i ^ r = b (block i))
    (hnull : ∀ α : Fin M, b α = 0 → (bSet block α).card ≤ 1) {Φ : CMap n}
    (hΦa : AnAt Φ (UCoord n r x₀)) (m : Fin n) :
    (gitTangentBasis hr hb hx₀ hnull).repr (fderiv ℂ Φ (UCoord n r x₀)).toLinearMap m =
      gDeriv block b x₀ r ((bCoord block).symm m) (fun x ↦ Φ (UCoord n r x)) := by
  rw [gitTangentBasis_repr_apply, gitBlockDeriv_chainRule hr hx₀ hnull hΦa]
  exact Finset.sum_congr rfl fun k _ ↦ congrArg (gitTransitionMatrix block b x₀ r m k * ·)
    (partialDeriv_eq_fderiv k hΦa.differentiableAt).symm
/-- Partial-coincidence GIT tangent-space theorem away from multiple-zero strata. -/
theorem cor_git_partiel {n M r : ℕ} (hr : 1 ≤ r) {block : Fin n → Fin M} {b : Fin M → ℂ}
    (hb : Function.Injective b) {x₀ : Fin n → ℂ} (hx₀ : ∀ i : Fin n, x₀ i ^ r = b (block i))
    (hnull : ∀ α : Fin M, b α = 0 → (bSet block α).card ≤ 1) :
    IsUnit (gitTransitionMatrix block b x₀ r).det ∧
    (∀ (V : Set (Fin n → ℂ)), IsOpen V → IsGrnStable V r → x₀ ∈ V → ∀ (φ₁ φ₂ : CMap n),
      DiffOn φ₁ V → DiffOn φ₂ V → IsGrnInvariantOn V r φ₁ → IsGrnInvariantOn V r φ₂ →
      ∀ p : BIdx block, gDeriv block b x₀ r p (fun x ↦ φ₁ x * φ₂ x) =
        gDeriv block b x₀ r p φ₁ * φ₂ x₀ + φ₁ x₀ * gDeriv block b x₀ r p φ₂) ∧
    (∀ (Φ : CMap n), AnAt Φ (UCoord n r x₀) → ∀ m : Fin n,
      (gitTangentBasis hr hb hx₀ hnull).repr (fderiv ℂ Φ (UCoord n r x₀)).toLinearMap m =
        gDeriv block b x₀ r ((bCoord block).symm m) (fun x ↦ Φ (UCoord n r x))) :=
  ⟨isUnit_det_gitTransitionMatrix hr hb hx₀ hnull, fun _ hV hstab hx₀V _ _ hφ₁ hφ₂ hinv₁ hinv₂ p ↦
    gitBlockDeriv_leibniz hr hx₀ hnull hV hstab hx₀V hφ₁ hφ₂ hinv₁ hinv₂ p,
    fun _ hΦ m ↦ gitTangentBasis_repr_fderiv hr hb hx₀ hnull hΦ m⟩
/-- Intended-domain non-vacuity witness for `cor_git_partiel` ($n=3, r=2, M=2$). -/
theorem cor_git_partiel_nonvacuity_example : let block : Fin 3 → Fin 2 := ![0, 1, 1]
    let b : Fin 2 → ℂ := ![0, 1]; let x₀ : Fin 3 → ℂ := ![0, 1, -1]
    1 ≤ (2 : ℕ) ∧ Function.Surjective block ∧ Function.Injective b ∧ (∀ i : Fin 3, x₀ i ^ (2 : ℕ) =
      b (block i)) ∧ (∀ α : Fin 2, b α = 0 → (bSet block α).card ≤ 1) ∧
    IsUnit (gitTransitionMatrix block b x₀ 2).det := by
  intro block b x₀
  have hinj : Function.Injective b := fun α β hab ↦ by fin_cases α <;> fin_cases β <;> simp_all [b]
  have hx₀ : ∀ i : Fin 3, x₀ i ^ (2 : ℕ) = b (block i) :=
    fun i ↦ by fin_cases i <;> norm_num [x₀, b, block]
  have hnull : ∀ α : Fin 2, b α = 0 → (bSet block α).card ≤ 1 := fun α hα ↦ by
    fin_cases α; · suffices bSet block 0 = {0} by simp [this]
                   ext i; rw [mem_blockSet_iff, Finset.mem_singleton]; fin_cases i <;> simp [block]
    · simp [b] at hα
  exact ⟨by omega, fun α ↦ by fin_cases α; exacts [⟨0, rfl⟩, ⟨1, rfl⟩], hinj, hx₀, hnull,
    isUnit_det_gitTransitionMatrix (by omega) hinj hx₀ hnull⟩
end Papers.arxiv_2608_18139
end
