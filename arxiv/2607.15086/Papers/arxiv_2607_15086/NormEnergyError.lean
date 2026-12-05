module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eddy de Leon, Caroline Lasser,
   "Residual-Based Time Discretization on Nonlinear Approximation Manifolds: Analysis and
   Gaussian Applications", arXiv:2607.15086 (v1), https://arxiv.org/abs/2607.15086v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.UnboundedOperator.HarmonicOscillator1D
public import Papers.arxiv_2607_15086.DiscretizeThenError
public import TauCeti.Analysis.Semigroups.Group.Stone.Unbounded

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.InnerProductSpace.LinearPMap.SelfAdjoint
import TauCeti.LinearAlgebra.LinearPMap.Basic

/-!
# Norm and Energy Error Estimates for Time-Dependent Schrödinger Approximations

Formalization of the norm and energy conservation laws for the autonomous time-dependent
Schrödinger equation $i \partial_t \psi(t) = \hat{H} \psi(t)$ and the quantitative norm and
relative energy error bounds for residual-based parametric approximations from Eddy de Leon and
Caroline Lasser, *Residual-Based Time Discretization on Nonlinear Approximation Manifolds:
Analysis and Gaussian Applications* (`arXiv:2607.15086v1`), together with an infinite-dimensional
realization for the unbounded self-adjoint one-dimensional quantum harmonic oscillator on
`MeasureTheory.Lp ℂ 2 (volume : Measure ℝ)`. All declarations in this module are proved under
standard Lean axioms.

## Main declarations

* **Stone-group Schrödinger evolution and conservation laws**:
  `Papers.arxiv_2607_15086.existsUnique_schrodingerUnitaryGroup`,
  `Papers.arxiv_2607_15086.schrodingerUnitaryGroup_mem_domain`,
  `Papers.arxiv_2607_15086.schrodingerUnitaryGroup_commute_apply`,
  `Papers.arxiv_2607_15086.hasDerivAt_schrodingerUnitaryGroup`,
  `Papers.arxiv_2607_15086.I_smul_deriv_schrodingerUnitaryGroup`,
  `Papers.arxiv_2607_15086.norm_schrodingerUnitaryGroup`,
  `Papers.arxiv_2607_15086.energy_schrodingerUnitaryGroup`,
  `Papers.arxiv_2607_15086.norm_eq_of_schrodinger_trajectory`.
* **Norm and energy error estimates**:
  `Papers.arxiv_2607_15086.abs_norm_sub_one_le_globalStepError`,
  `Papers.arxiv_2607_15086.im_inner_self_apply_eq_zero`,
  `Papers.arxiv_2607_15086.ofReal_re_inner_self_apply`,
  `Papers.arxiv_2607_15086.norm_energy_sub_le_globalStepError`,
  `Papers.arxiv_2607_15086.schrodingerEnergyConst`,
  `Papers.arxiv_2607_15086.schrodingerEnergyConst_def`,
  `Papers.arxiv_2607_15086.schrodingerEnergyConst_nonneg`,
  `Papers.arxiv_2607_15086.norm_and_energy_error_le`,
  `Papers.arxiv_2607_15086.norm_and_energy_error_le_of_unitaryGroup`.
* **Harmonic oscillator $L^2(\mathbb{R})$ realization**:
  `Papers.arxiv_2607_15086.exists_harmonicOscillator_norm_energy_error_bound`.

## Source correspondence

Corresponds to Section 4.3 of `main.tex`
(`arXiv:2607.15086v1`), under standard Lean axioms.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_15086

open Complex MeasureTheory Set
open scoped ComplexConjugate InnerProductSpace

/-! ### Autonomous Schrödinger Evolution and Conservation Laws -/

section SchrodingerConservation

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- For a self-adjoint unbounded operator `H_op` on a complex Hilbert space `H`, Stone's theorem
yields a unique unitary strongly continuous group `U` whose complex generator is `(-I) • H_op`. -/
theorem existsUnique_schrodingerUnitaryGroup [CompleteSpace H] {H_op : H →ₗ.[ℂ] H}
    (hH : IsSelfAdjoint H_op) :
    ∃! U : TauCeti.Semigroups.StronglyContinuousGroup H,
      ∃ hU : U.IsUnitary, U.complexGenerator hU = (-Complex.I) • H_op := by
  obtain ⟨U, hU, hUA⟩ := (LinearPMap.isSelfAdjoint_real_smul hH
    (by norm_num : (-1 : ℝ) ≠ 0)).exists_isUnitary_complexGenerator_eq_I_smul
  have hgen : U.complexGenerator hU = (-Complex.I) • H_op := by
    rw [hUA, smul_smul]; congr 1; push_cast; ring
  exact ⟨U, ⟨hU, hgen⟩, fun V ⟨hV, hVA⟩ ↦
    TauCeti.Semigroups.StronglyContinuousGroup.eq_of_complexGenerator_eq hV hU
      (hVA.trans hgen.symm)⟩

private lemma mem_domain_iff_mem_group_domain {H_op : H →ₗ.[ℂ] H}
    {U : TauCeti.Semigroups.StronglyContinuousGroup H} (hU : U.IsUnitary)
    (hgen : U.complexGenerator hU = (-Complex.I) • H_op) (x : H) :
    x ∈ H_op.domain ↔ x ∈ U.domain := by
  have h1 := congrArg LinearPMap.domain hgen.symm
  rw [U.complexGenerator_domain hU, LinearPMap.smul_domain] at h1
  rw [← U.mem_complexDomain_iff hU, ← h1]

private lemma generator_apply_eq_neg_I_smul {H_op : H →ₗ.[ℂ] H}
    {U : TauCeti.Semigroups.StronglyContinuousGroup H} (hU : U.IsUnitary)
    (hgen : U.complexGenerator hU = (-Complex.I) • H_op) {x : H}
    (hx : x ∈ H_op.domain) (hx_gen : x ∈ U.generator.domain) :
    U.generator ⟨x, hx_gen⟩ = (-Complex.I) • H_op ⟨x, hx⟩ := by
  have hx_cgen : x ∈ (U.complexGenerator hU).domain := by
    rw [hgen, LinearPMap.smul_domain]; exact hx
  have hx_smul : x ∈ ((-Complex.I) • H_op).domain := by rwa [LinearPMap.smul_domain]
  have h2 := LinearPMap.congr_fun hgen hx_cgen hx_smul
  rw [LinearPMap.smul_apply] at h2
  exact (U.complexGenerator_apply hU ⟨x, hx_cgen⟩).symm.trans h2

/-- A unitary strongly continuous group `U` with complex generator `(-I) • H_op` leaves the domain
`H_op.domain` invariant at every time `t : ℝ`. -/
theorem schrodingerUnitaryGroup_mem_domain {H_op : H →ₗ.[ℂ] H}
    {U : TauCeti.Semigroups.StronglyContinuousGroup H} (hU : U.IsUnitary)
    (hgen : U.complexGenerator hU = (-Complex.I) • H_op) (ψ₀ : H_op.domain) (t : ℝ) :
    U t (ψ₀ : H) ∈ H_op.domain :=
  (mem_domain_iff_mem_group_domain hU hgen _).mpr
    (U.map_mem_domain ⟨(ψ₀ : H), (mem_domain_iff_mem_group_domain hU hgen (ψ₀ : H)).mp ψ₀.2⟩ t)

/-- A unitary strongly continuous group `U` with complex generator `(-I) • H_op` commutes with
`H_op` on `H_op.domain`: `H_op (U t ψ₀) = U t (H_op ψ₀)`. -/
theorem schrodingerUnitaryGroup_commute_apply {H_op : H →ₗ.[ℂ] H}
    {U : TauCeti.Semigroups.StronglyContinuousGroup H} (hU : U.IsUnitary)
    (hgen : U.complexGenerator hU = (-Complex.I) • H_op) (ψ₀ : H_op.domain) (t : ℝ) :
    H_op ⟨U t (ψ₀ : H), schrodingerUnitaryGroup_mem_domain hU hgen ψ₀ t⟩ = U t (H_op ψ₀) := by
  have h0 : (ψ₀ : H) ∈ U.domain := (mem_domain_iff_mem_group_domain hU hgen (ψ₀ : H)).mp ψ₀.2
  have hmap := U.generator_map ⟨(ψ₀ : H), h0⟩ t
  rw [generator_apply_eq_neg_I_smul hU hgen (schrodingerUnitaryGroup_mem_domain hU hgen ψ₀ t),
    generator_apply_eq_neg_I_smul hU hgen ψ₀.2, hU.map_smul] at hmap
  simpa [smul_smul] using congrArg (fun v : H ↦ Complex.I • v) hmap

/-- For `ψ₀ : H_op.domain`, the orbit `s ↦ U s ψ₀` of a unitary group `U` with complex generator
`(-I) • H_op` on a complex Hilbert space is differentiable at every `t : ℝ` with derivative
`(-I) • H_op (U t ψ₀)`. -/
theorem hasDerivAt_schrodingerUnitaryGroup [CompleteSpace H] {H_op : H →ₗ.[ℂ] H}
    {U : TauCeti.Semigroups.StronglyContinuousGroup H} (hU : U.IsUnitary)
    (hgen : U.complexGenerator hU = (-Complex.I) • H_op) (ψ₀ : H_op.domain) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ U s (ψ₀ : H))
      ((-Complex.I) • H_op ⟨U t (ψ₀ : H), schrodingerUnitaryGroup_mem_domain hU hgen ψ₀ t⟩) t := by
  have h0 : (ψ₀ : H) ∈ U.domain := (mem_domain_iff_mem_group_domain hU hgen (ψ₀ : H)).mp ψ₀.2
  have hd := U.hasDerivAt ⟨(ψ₀ : H), h0⟩ t
  rwa [← U.generator_map ⟨(ψ₀ : H), h0⟩ t,
    generator_apply_eq_neg_I_smul hU hgen (schrodingerUnitaryGroup_mem_domain hU hgen ψ₀ t)] at hd

/-- Exact time-dependent Schrödinger equation `I • ∂_t (U t ψ₀) = H_op (U t ψ₀)` for `ψ₀` in
`H_op.domain` along a unitary group `U` with complex generator `(-I) • H_op`. -/
theorem I_smul_deriv_schrodingerUnitaryGroup [CompleteSpace H] {H_op : H →ₗ.[ℂ] H}
    {U : TauCeti.Semigroups.StronglyContinuousGroup H} (hU : U.IsUnitary)
    (hgen : U.complexGenerator hU = (-Complex.I) • H_op) (ψ₀ : H_op.domain) (t : ℝ) :
    Complex.I • deriv (fun s : ℝ ↦ U s (ψ₀ : H)) t =
      H_op ⟨U t (ψ₀ : H), schrodingerUnitaryGroup_mem_domain hU hgen ψ₀ t⟩ := by
  rw [(hasDerivAt_schrodingerUnitaryGroup hU hgen ψ₀ t).deriv, smul_smul]; simp

/-- Exact norm conservation `‖U t ψ₀‖ = ‖ψ₀‖` along a unitary strongly continuous group `U`. -/
theorem norm_schrodingerUnitaryGroup {U : TauCeti.Semigroups.StronglyContinuousGroup H}
    (hU : U.IsUnitary) (ψ₀ : H) (t : ℝ) : ‖U t ψ₀‖ = ‖ψ₀‖ := hU.norm_map t ψ₀

/-- Exact energy conservation `⟪U t ψ₀, H_op (U t ψ₀)⟫_ℂ = ⟪ψ₀, H_op ψ₀⟫_ℂ` for `ψ₀ : H_op.domain`
along a unitary group `U` with complex generator `(-I) • H_op`. -/
theorem energy_schrodingerUnitaryGroup {H_op : H →ₗ.[ℂ] H}
    {U : TauCeti.Semigroups.StronglyContinuousGroup H} (hU : U.IsUnitary)
    (hgen : U.complexGenerator hU = (-Complex.I) • H_op) (ψ₀ : H_op.domain) (t : ℝ) :
    ⟪U t (ψ₀ : H), H_op ⟨U t (ψ₀ : H), schrodingerUnitaryGroup_mem_domain hU hgen ψ₀ t⟩⟫_ℂ =
      ⟪(ψ₀ : H), H_op ψ₀⟫_ℂ := by
  rw [schrodingerUnitaryGroup_commute_apply hU hgen ψ₀ t]
  exact hU.inner_map_map t (ψ₀ : H) (H_op ψ₀)

private lemma isFormalAdjoint_of_complexGenerator_eq {H_op : H →ₗ.[ℂ] H}
    {U : TauCeti.Semigroups.StronglyContinuousGroup H} (hU : U.IsUnitary)
    (hgen : U.complexGenerator hU = (-Complex.I) • H_op) : H_op.IsFormalAdjoint H_op := fun x y ↦ by
  have hx : (x : H) ∈ (U.complexGenerator hU).domain := by
    rw [hgen, LinearPMap.smul_domain]; exact x.2
  have hy : (y : H) ∈ (U.complexGenerator hU).domain := by
    rw [hgen, LinearPMap.smul_domain]; exact y.2
  have hx' : (x : H) ∈ ((-Complex.I) • H_op).domain := by rw [LinearPMap.smul_domain]; exact x.2
  have hy' : (y : H) ∈ ((-Complex.I) • H_op).domain := by rw [LinearPMap.smul_domain]; exact y.2
  have hskew := hU.inner_complexGenerator_eq_neg ⟨(x : H), hx⟩ ⟨(y : H), hy⟩
  rw [LinearPMap.congr_fun hgen hx hx', LinearPMap.congr_fun hgen hy hy',
    LinearPMap.smul_apply, LinearPMap.smul_apply, inner_smul_left, inner_smul_right] at hskew
  exact mul_left_cancel₀ Complex.I_ne_zero (by simpa [mul_assoc] using hskew)

/-- Classical norm conservation along any differentiable trajectory `ψ : ℝ → H` on `Set.Icc 0 T`
(`0 ≤ T`) taking values in the domain of a symmetric operator `H_op` and satisfying
`ψ'(t) = (-I) • H_op (ψ t)` within `Set.Icc 0 T`. -/
theorem norm_eq_of_schrodinger_trajectory {H_op : H →ₗ.[ℂ] H} {ψ : ℝ → H} {T : ℝ}
    (hT : 0 ≤ T) (hsym : H_op.IsFormalAdjoint H_op) (hdom : ∀ t ∈ Set.Icc 0 T, ψ t ∈ H_op.domain)
    (hderiv : ∀ t (ht : t ∈ Set.Icc 0 T),
      HasDerivWithinAt ψ ((-Complex.I) • H_op ⟨ψ t, hdom t ht⟩) (Set.Icc 0 T) t)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) : ‖ψ t‖ = ‖ψ 0‖ := by
  rcases eq_or_lt_of_le hT with rfl | hT_pos
  · obtain rfl : t = 0 := le_antisymm ht.2 ht.1; rfl
  · have hd_in : ∀ s ∈ Set.Icc 0 T, HasDerivWithinAt (fun τ ↦ ⟪ψ τ, ψ τ⟫_ℂ) 0 (Set.Icc 0 T) s := by
      intro s hs
      have hd := (hderiv s hs).inner ℂ (hderiv s hs)
      have hz : ⟪ψ s, (-Complex.I) • H_op ⟨ψ s, hdom s hs⟩⟫_ℂ +
          ⟪(-Complex.I) • H_op ⟨ψ s, hdom s hs⟩, ψ s⟫_ℂ = 0 := by
        rw [inner_smul_right, inner_smul_left, hsym ⟨ψ s, hdom s hs⟩ ⟨ψ s, hdom s hs⟩]; simp
      rwa [hz] at hd
    have hin_eq := Convex.is_const_of_fderivWithin_eq_zero (convex_Icc 0 T)
      (fun s hs ↦ (hd_in s hs).differentiableWithinAt)
      (fun s hs ↦ by
        rw [(hd_in s hs).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Icc hT_pos s hs)]; simp)
      ht ⟨le_rfl, hT_pos.le⟩
    have hsq : ‖ψ t‖ ^ 2 = ‖ψ 0‖ ^ 2 := by
      simpa only [inner_self_eq_norm_sq (𝕜 := ℂ)] using congrArg RCLike.re hin_eq
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

end SchrodingerConservation

/-! ### Norm and Energy Error Bounds -/

section NormAndEnergyError

/-- Norm deviation bound at uniform grid step `k`: if the exact state is normalized at `t_k`
(`‖ψ (timeGrid h k)‖ = 1`), then `|‖u (θ k)‖ - 1| ≤ ‖globalStepError ψ u h θ k‖`. -/
theorem abs_norm_sub_one_le_globalStepError {P H : Type*} [SeminormedAddCommGroup H]
    (ψ : ℝ → H) (u : P → H) (h : ℝ) (θ : ℕ → P) {k : ℕ} (hnorm : ‖ψ (timeGrid h k)‖ = 1) :
    |‖u (θ k)‖ - 1| ≤ ‖globalStepError ψ u h θ k‖ := by
  rw [globalStepError_def, abs_sub_le_iff]
  refine ⟨?_, ?_⟩
  · have h1 := norm_add_le (u (θ k) - ψ (timeGrid h k)) (ψ (timeGrid h k))
    rw [sub_add_cancel, norm_sub_rev, hnorm] at h1; linarith
  · have h2 := norm_add_le (u (θ k)) (ψ (timeGrid h k) - u (θ k))
    rw [add_sub_cancel, hnorm] at h2; linarith

section SymmetricEnergy

variable {P H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- For a symmetric operator `H_op : H →ₗ.[ℂ] H`, every expectation value `⟪x, H_op x⟫_ℂ` on
`H_op.domain` has zero imaginary part. -/
theorem im_inner_self_apply_eq_zero {H_op : H →ₗ.[ℂ] H} (hsym : H_op.IsFormalAdjoint H_op)
    (x : H_op.domain) : (⟪(x : H), H_op x⟫_ℂ).im = 0 := by simpa using hsym.im_inner_self_apply x

/-- For a symmetric operator `H_op : H →ₗ.[ℂ] H`, every expectation value `⟪x, H_op x⟫_ℂ` on
`H_op.domain` equals the coercion of its real part to `ℂ`. -/
theorem ofReal_re_inner_self_apply {H_op : H →ₗ.[ℂ] H} (hsym : H_op.IsFormalAdjoint H_op)
    (x : H_op.domain) : ((⟪(x : H), H_op x⟫_ℂ).re : ℂ) = ⟪(x : H), H_op x⟫_ℂ :=
  Complex.ext rfl (by simp [im_inner_self_apply_eq_zero hsym x])

/-- Absolute energy error bound at step `k`: for a symmetric operator `H_op` and an energy-
conserving reference trajectory `ψ`, the energy difference between `u (θ k)` and `ψ 0` is bounded
by `‖globalStepError ψ u h θ k‖ * (‖H_op (ψ (timeGrid h k))‖ + ‖H_op (u (θ k))‖)`. -/
theorem norm_energy_sub_le_globalStepError {H_op : H →ₗ.[ℂ] H} (hsym : H_op.IsFormalAdjoint H_op)
    {ψ : ℝ → H} {u : P → H} {h : ℝ} {θ : ℕ → P} {k : ℕ}
    (hψ₀ : ψ 0 ∈ H_op.domain) (hψk : ψ (timeGrid h k) ∈ H_op.domain) (huk : u (θ k) ∈ H_op.domain)
    (henergy_cons : ⟪ψ (timeGrid h k), H_op ⟨ψ (timeGrid h k), hψk⟩⟫_ℂ =
      ⟪ψ 0, H_op ⟨ψ 0, hψ₀⟩⟫_ℂ) :
    ‖⟪u (θ k), H_op ⟨u (θ k), huk⟩⟫_ℂ - ⟪ψ 0, H_op ⟨ψ 0, hψ₀⟩⟫_ℂ‖ ≤
      ‖globalStepError ψ u h θ k‖ *
        (‖H_op ⟨ψ (timeGrid h k), hψk⟩‖ + ‖H_op ⟨u (θ k), huk⟩‖) := by
  let ψk : H_op.domain := ⟨ψ (timeGrid h k), hψk⟩
  let uk : H_op.domain := ⟨u (θ k), huk⟩
  rw [← henergy_cons, show ⟪(uk : H), H_op uk⟫_ℂ - ⟪(ψk : H), H_op ψk⟫_ℂ =
      ⟪(uk : H) - (ψk : H), H_op uk⟫_ℂ + ⟪(ψk : H), H_op (uk - ψk)⟫_ℂ by
    rw [inner_sub_left, H_op.map_sub uk ψk, inner_sub_right]; ring, ← hsym ψk (uk - ψk)]
  have herr : ‖(uk : H) - (ψk : H)‖ = ‖globalStepError ψ u h θ k‖ := by
    rw [globalStepError_def, norm_sub_rev]
  calc ‖⟪(uk : H) - (ψk : H), H_op uk⟫_ℂ + ⟪H_op ψk, (uk : H) - (ψk : H)⟫_ℂ‖
      ≤ ‖⟪(uk : H) - (ψk : H), H_op uk⟫_ℂ‖ + ‖⟪H_op ψk, (uk : H) - (ψk : H)⟫_ℂ‖ := norm_add_le _ _
    _ ≤ ‖(uk : H) - (ψk : H)‖ * ‖H_op uk‖ + ‖H_op ψk‖ * ‖(uk : H) - (ψk : H)‖ :=
        add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _)
    _ = ‖globalStepError ψ u h θ k‖ * (‖H_op ψk‖ + ‖H_op uk‖) := by rw [herr]; ring

/-- Uniform relative energy error constant
`max_{0 ≤ j ≤ N} (‖H_op (ψ (timeGrid h j))‖ + ‖H_op (u (θ j))‖) / ‖⟪ψ 0, H_op (ψ 0)⟫_ℂ‖`. -/
noncomputable def schrodingerEnergyConst (H_op : H →ₗ.[ℂ] H) (ψ : ℝ → H) (u : P → H)
    (h : ℝ) (θ : ℕ → P) (N : ℕ) (hψ : ∀ j ≤ N, ψ (timeGrid h j) ∈ H_op.domain)
    (hu : ∀ j ≤ N, u (θ j) ∈ H_op.domain) : ℝ :=
  ((Finset.range (N + 1)).sup' (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero N)) fun j ↦
    if hj : j ≤ N then ‖H_op ⟨ψ (timeGrid h j), hψ j hj⟩‖ + ‖H_op ⟨u (θ j), hu j hj⟩‖ else 0) /
    ‖⟪ψ 0, H_op ⟨ψ 0, timeGrid_zero h ▸ hψ 0 (Nat.zero_le N)⟩⟫_ℂ‖

/-- Explicit formula for `schrodingerEnergyConst`. -/
lemma schrodingerEnergyConst_def (H_op : H →ₗ.[ℂ] H) (ψ : ℝ → H) (u : P → H)
    (h : ℝ) (θ : ℕ → P) (N : ℕ) (hψ : ∀ j ≤ N, ψ (timeGrid h j) ∈ H_op.domain)
    (hu : ∀ j ≤ N, u (θ j) ∈ H_op.domain) :
    schrodingerEnergyConst H_op ψ u h θ N hψ hu =
      ((Finset.range (N + 1)).sup' (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero N)) fun j ↦
        if hj : j ≤ N then ‖H_op ⟨ψ (timeGrid h j), hψ j hj⟩‖ + ‖H_op ⟨u (θ j), hu j hj⟩‖ else 0) /
        ‖⟪ψ 0, H_op ⟨ψ 0, timeGrid_zero h ▸ hψ 0 (Nat.zero_le N)⟩⟫_ℂ‖ := by rfl

/-- The uniform relative energy error constant `schrodingerEnergyConst` is nonnegative. -/
theorem schrodingerEnergyConst_nonneg (H_op : H →ₗ.[ℂ] H) (ψ : ℝ → H) (u : P → H)
    (h : ℝ) (θ : ℕ → P) (N : ℕ) (hψ : ∀ j ≤ N, ψ (timeGrid h j) ∈ H_op.domain)
    (hu : ∀ j ≤ N, u (θ j) ∈ H_op.domain) : 0 ≤ schrodingerEnergyConst H_op ψ u h θ N hψ hu := by
  rw [schrodingerEnergyConst_def]; refine div_nonneg ?_ (norm_nonneg _)
  have hle := Finset.le_sup' (s := Finset.range (N + 1))
    (f := fun j ↦ if hj : j ≤ N then
      ‖H_op ⟨ψ (timeGrid h j), hψ j hj⟩‖ + ‖H_op ⟨u (θ j), hu j hj⟩‖ else 0)
    (Finset.mem_range.mpr (Nat.zero_lt_succ N))
  exact le_trans (by split_ifs <;> positivity) hle

private lemma div_norm_le_schrodingerEnergyConst (H_op : H →ₗ.[ℂ] H) (ψ : ℝ → H) (u : P → H)
    (h : ℝ) (θ : ℕ → P) {N k : ℕ} (hψ : ∀ j ≤ N, ψ (timeGrid h j) ∈ H_op.domain)
    (hu : ∀ j ≤ N, u (θ j) ∈ H_op.domain) (hk : k ≤ N) :
    (‖H_op ⟨ψ (timeGrid h k), hψ k hk⟩‖ + ‖H_op ⟨u (θ k), hu k hk⟩‖) /
        ‖⟪ψ 0, H_op ⟨ψ 0, timeGrid_zero h ▸ hψ 0 (Nat.zero_le N)⟩⟫_ℂ‖ ≤
      schrodingerEnergyConst H_op ψ u h θ N hψ hu := by
  rw [schrodingerEnergyConst_def]; refine div_le_div_of_nonneg_right ?_ (norm_nonneg _)
  have hsup := Finset.le_sup' (s := Finset.range (N + 1))
    (f := fun j ↦ if hj : j ≤ N then
      ‖H_op ⟨ψ (timeGrid h j), hψ j hj⟩‖ + ‖H_op ⟨u (θ j), hu j hj⟩‖ else 0)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
  split_ifs at hsup; exact hsup

/-- Norm and relative energy error bounds up to step `N`: for a symmetric Hamiltonian `H_op`, a
normalized energy-conserving reference trajectory `ψ` with nonzero initial energy, and an
approximate state sequence `u (θ k)` in `H_op.domain`, both `|‖u (θ k)‖ - 1|` and the complex and
real relative energy deviations are bounded in terms of `‖globalStepError ψ u h θ k‖`. -/
theorem norm_and_energy_error_le {H_op : H →ₗ.[ℂ] H} (hsym : H_op.IsFormalAdjoint H_op)
    {ψ : ℝ → H} {u : P → H} {h : ℝ} {θ : ℕ → P} {N k : ℕ}
    (hψ : ∀ j ≤ N, ψ (timeGrid h j) ∈ H_op.domain) (hu : ∀ j ≤ N, u (θ j) ∈ H_op.domain)
    (hnorm : ∀ j ≤ N, ‖ψ (timeGrid h j)‖ = 1)
    (henergy : ∀ j (hj : j ≤ N), ⟪ψ (timeGrid h j), H_op ⟨ψ (timeGrid h j), hψ j hj⟩⟫_ℂ =
      ⟪ψ 0, H_op ⟨ψ 0, timeGrid_zero h ▸ hψ 0 (Nat.zero_le N)⟩⟫_ℂ)
    (hE₀ : ⟪ψ 0, H_op ⟨ψ 0, timeGrid_zero h ▸ hψ 0 (Nat.zero_le N)⟩⟫_ℂ ≠ 0) (hk : k ≤ N) :
    |‖u (θ k)‖ - 1| ≤ ‖globalStepError ψ u h θ k‖ ∧
      ‖⟪u (θ k), H_op ⟨u (θ k), hu k hk⟩⟫_ℂ /
          ⟪ψ 0, H_op ⟨ψ 0, timeGrid_zero h ▸ hψ 0 (Nat.zero_le N)⟩⟫_ℂ - 1‖ ≤
        schrodingerEnergyConst H_op ψ u h θ N hψ hu * ‖globalStepError ψ u h θ k‖ ∧
      |(⟪u (θ k), H_op ⟨u (θ k), hu k hk⟩⟫_ℂ).re /
          (⟪ψ 0, H_op ⟨ψ 0, timeGrid_zero h ▸ hψ 0 (Nat.zero_le N)⟩⟫_ℂ).re - 1| ≤
        schrodingerEnergyConst H_op ψ u h θ N hψ hu * ‖globalStepError ψ u h θ k‖ := by
  have hψ₀ : ψ 0 ∈ H_op.domain := timeGrid_zero h ▸ hψ 0 (Nat.zero_le N)
  let Ek : ℂ := ⟪u (θ k), H_op ⟨u (θ k), hu k hk⟩⟫_ℂ
  let E0 : ℂ := ⟪ψ 0, H_op ⟨ψ 0, hψ₀⟩⟫_ℂ
  have habs := norm_energy_sub_le_globalStepError hsym hψ₀ (hψ k hk) (hu k hk) (henergy k hk)
  have hK := div_norm_le_schrodingerEnergyConst H_op ψ u h θ hψ hu hk
  have hrel_c : ‖Ek / E0 - 1‖ ≤
      schrodingerEnergyConst H_op ψ u h θ N hψ hu * ‖globalStepError ψ u h θ k‖ := by
    rw [div_sub_one hE₀, norm_div]
    calc ‖Ek - E0‖ / ‖E0‖
        ≤ (‖globalStepError ψ u h θ k‖ *
            (‖H_op ⟨ψ (timeGrid h k), hψ k hk⟩‖ + ‖H_op ⟨u (θ k), hu k hk⟩‖)) / ‖E0‖ :=
          div_le_div_of_nonneg_right habs (norm_nonneg _)
      _ = ((‖H_op ⟨ψ (timeGrid h k), hψ k hk⟩‖ + ‖H_op ⟨u (θ k), hu k hk⟩‖) / ‖E0‖) *
            ‖globalStepError ψ u h θ k‖ := by ring
      _ ≤ schrodingerEnergyConst H_op ψ u h θ N hψ hu * ‖globalStepError ψ u h θ k‖ :=
          mul_le_mul_of_nonneg_right hK (norm_nonneg _)
  have hre_eq : |Ek.re / E0.re - 1| = ‖Ek / E0 - 1‖ := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real, show ((Ek.re / E0.re - 1 : ℝ) : ℂ) = Ek / E0 - 1 by
      push_cast; rw [ofReal_re_inner_self_apply hsym ⟨u (θ k), hu k hk⟩,
        ofReal_re_inner_self_apply hsym ⟨ψ 0, hψ₀⟩]]
  exact ⟨abs_norm_sub_one_le_globalStepError ψ u h θ (hnorm k hk), hrel_c, hre_eq ▸ hrel_c⟩

/-- Stone-group specialization of the norm and relative energy error bounds: for a unitary group
`U` with complex generator `(-I) • H_op` and a normalized initial state `ψ₀ : H_op.domain` with
nonzero initial energy `⟪ψ₀, H_op ψ₀⟫_ℂ ≠ 0`, norm and energy conservation hold automatically
along `ψ t = U t ψ₀`. -/
theorem norm_and_energy_error_le_of_unitaryGroup {H_op : H →ₗ.[ℂ] H}
    {U : TauCeti.Semigroups.StronglyContinuousGroup H} (hU : U.IsUnitary)
    (hgen : U.complexGenerator hU = (-Complex.I) • H_op)
    (ψ₀ : H_op.domain) (hψ₀_norm : ‖(ψ₀ : H)‖ = 1) (hE₀ : ⟪(ψ₀ : H), H_op ψ₀⟫_ℂ ≠ 0)
    (u : P → H) (h : ℝ) (θ : ℕ → P) {N k : ℕ}
    (hu : ∀ j ≤ N, u (θ j) ∈ H_op.domain) (hk : k ≤ N) :
    let hψ : ∀ j ≤ N, U (timeGrid h j) (ψ₀ : H) ∈ H_op.domain :=
      fun j _ ↦ schrodingerUnitaryGroup_mem_domain hU hgen ψ₀ (timeGrid h j)
    |‖u (θ k)‖ - 1| ≤ ‖globalStepError (fun t ↦ U t (ψ₀ : H)) u h θ k‖ ∧
      ‖⟪u (θ k), H_op ⟨u (θ k), hu k hk⟩⟫_ℂ / ⟪(ψ₀ : H), H_op ψ₀⟫_ℂ - 1‖ ≤
        schrodingerEnergyConst H_op (fun t ↦ U t (ψ₀ : H)) u h θ N hψ hu *
          ‖globalStepError (fun t ↦ U t (ψ₀ : H)) u h θ k‖ ∧
      |(⟪u (θ k), H_op ⟨u (θ k), hu k hk⟩⟫_ℂ).re / (⟪(ψ₀ : H), H_op ψ₀⟫_ℂ).re - 1| ≤
        schrodingerEnergyConst H_op (fun t ↦ U t (ψ₀ : H)) u h θ N hψ hu *
          ‖globalStepError (fun t ↦ U t (ψ₀ : H)) u h θ k‖ := by
  intro hψ
  have hsym : H_op.IsFormalAdjoint H_op := isFormalAdjoint_of_complexGenerator_eq hU hgen
  have hψ₀ : U 0 (ψ₀ : H) ∈ H_op.domain := timeGrid_zero h ▸ hψ 0 (Nat.zero_le N)
  have h0_eq : (⟨U 0 (ψ₀ : H), hψ₀⟩ : H_op.domain) = ψ₀ := Subtype.ext (U.map_zero_apply (ψ₀ : H))
  have hE₀' : ⟪U 0 (ψ₀ : H), H_op ⟨U 0 (ψ₀ : H), hψ₀⟩⟫_ℂ ≠ 0 := by
    simpa [U.map_zero_apply, h0_eq] using hE₀
  have hres := norm_and_energy_error_le (ψ := fun t ↦ U t (ψ₀ : H)) (h := h) hsym hψ hu
    (fun j _ ↦ (norm_schrodingerUnitaryGroup hU (ψ₀ : H) (timeGrid h j)).trans hψ₀_norm)
    (fun j _ ↦ by
      rw [energy_schrodingerUnitaryGroup hU hgen ψ₀ (timeGrid h j), h0_eq, U.map_zero_apply])
    hE₀' hk
  simpa [U.map_zero_apply, h0_eq] using hres

end SymmetricEnergy
end NormAndEnergyError

/-! ### Non-Vacuous 1D Quantum Harmonic Oscillator Realization on `Lp ℂ 2 volume` -/

section HarmonicOscillatorWitness

/-- Concrete infinite-dimensional realization on `MeasureTheory.Lp ℂ 2 (volume : Measure ℝ)` of
the unbounded self-adjoint quantum harmonic oscillator
`((1 / 2 : ℝ) : ℂ) • TauCeti.harmonicOscillator1D` with normalized ground state
`TauCeti.hermiteFunctionLp ℂ 0` (ground-state energy `1 / 2 ≠ 0`), its Stone unitary evolution
group `U`, and a Hermite-superposition parametric manifold with nontrivial initial approximation
error satisfying all Schrödinger conservation laws and discrete norm and relative energy error
bounds simultaneously. -/
theorem exists_harmonicOscillator_norm_energy_error_bound :
    let H_half : Lp ℂ 2 (volume : Measure ℝ) →ₗ.[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
      ((1 / 2 : ℝ) : ℂ) • TauCeti.harmonicOscillator1D
    let ψ₀_vec : Lp ℂ 2 (volume : Measure ℝ) := TauCeti.hermiteFunctionLp ℂ 0
    IsSelfAdjoint H_half ∧
    ∃ (hψ₀_mem : ψ₀_vec ∈ H_half.domain)
      (U : TauCeti.Semigroups.StronglyContinuousGroup (Lp ℂ 2 (volume : Measure ℝ)))
      (hU : U.IsUnitary) (hgen : U.complexGenerator hU = (-Complex.I) • H_half)
      (u : ℂ → Lp ℂ 2 (volume : Measure ℝ)) (θ : ℕ → ℂ)
      (hu : ∀ j ≤ 4, u (θ j) ∈ H_half.domain),
      let hψ : ∀ j ≤ 4, U (timeGrid (1 / 4) j) ψ₀_vec ∈ H_half.domain :=
        fun j _ ↦ schrodingerUnitaryGroup_mem_domain hU hgen ⟨ψ₀_vec, hψ₀_mem⟩ (timeGrid (1 / 4) j)
      ‖ψ₀_vec‖ = 1 ∧ ⟪ψ₀_vec, H_half ⟨ψ₀_vec, hψ₀_mem⟩⟫_ℂ = (1 / 2 : ℂ) ∧ U 0 ψ₀_vec ≠ u (θ 0) ∧
      0 < schrodingerEnergyConst H_half (fun t ↦ U t ψ₀_vec) u (1 / 4) θ 4 hψ hu ∧
      (∀ t : ℝ, Complex.I • deriv (fun s : ℝ ↦ U s ψ₀_vec) t =
        H_half ⟨U t ψ₀_vec, schrodingerUnitaryGroup_mem_domain hU hgen ⟨ψ₀_vec, hψ₀_mem⟩ t⟩) ∧
      ∀ k (hk : k ≤ 4),
        |‖u (θ k)‖ - 1| ≤ ‖globalStepError (fun t ↦ U t ψ₀_vec) u (1 / 4) θ k‖ ∧
        ‖⟪u (θ k), H_half ⟨u (θ k), hu k hk⟩⟫_ℂ / (1 / 2 : ℂ) - 1‖ ≤
          schrodingerEnergyConst H_half (fun t ↦ U t ψ₀_vec) u (1 / 4) θ 4 hψ hu *
            ‖globalStepError (fun t ↦ U t ψ₀_vec) u (1 / 4) θ k‖ ∧
        |(⟪u (θ k), H_half ⟨u (θ k), hu k hk⟩⟫_ℂ).re / (1 / 2 : ℝ) - 1| ≤
          schrodingerEnergyConst H_half (fun t ↦ U t ψ₀_vec) u (1 / 4) θ 4 hψ hu *
            ‖globalStepError (fun t ↦ U t ψ₀_vec) u (1 / 4) θ k‖ := by
  dsimp only
  let H_half := ((1 / 2 : ℝ) : ℂ) • TauCeti.harmonicOscillator1D
  let ψ₀_vec : Lp ℂ 2 (volume : Measure ℝ) := TauCeti.hermiteFunctionLp ℂ 0
  have hH : IsSelfAdjoint H_half :=
    LinearPMap.isSelfAdjoint_real_smul TauCeti.isSelfAdjoint_harmonicOscillator1D (by norm_num)
  have hmem : ∀ n, TauCeti.hermiteFunctionLp ℂ n ∈ H_half.domain := fun n ↦ by
    change TauCeti.hermiteFunctionLp ℂ n ∈ (((1 / 2 : ℝ) : ℂ) • TauCeti.harmonicOscillator1D).domain
    rw [LinearPMap.smul_domain]; exact TauCeti.hermiteFunctionLp_mem_harmonicOscillator1D_domain n
  obtain ⟨U, ⟨hU, hgen⟩, _⟩ := existsUnique_schrodingerUnitaryGroup hH
  let u : ℂ → Lp ℂ 2 (volume : Measure ℝ) :=
    fun ϑ ↦ ϑ • ψ₀_vec + (1 / 4 : ℂ) • TauCeti.hermiteFunctionLp ℂ 1
  let θ : ℕ → ℂ := fun j ↦ Complex.exp (-(Complex.I * ((timeGrid (1 / 4) j : ℝ) : ℂ) * (1 / 2 : ℂ)))
  have hu : ∀ j ≤ 4, u (θ j) ∈ H_half.domain := fun j _ ↦
    H_half.domain.add_mem (H_half.domain.smul_mem (θ j) (hmem 0))
      (H_half.domain.smul_mem (1 / 4 : ℂ) (hmem 1))
  have hnorm₀ : ‖ψ₀_vec‖ = 1 := TauCeti.norm_hermiteFunctionLp 0
  have happ₀ : H_half ⟨ψ₀_vec, hmem 0⟩ = (1 / 2 : ℂ) • ψ₀_vec := by
    change (((1 / 2 : ℝ) : ℂ) • TauCeti.harmonicOscillator1D) ⟨ψ₀_vec, hmem 0⟩ = _
    rw [LinearPMap.smul_apply]
    change ((1 / 2 : ℝ) : ℂ) • TauCeti.harmonicOscillator1D
      ⟨TauCeti.hermiteFunctionLp ℂ 0, TauCeti.hermiteFunctionLp_mem_harmonicOscillator1D_domain 0⟩ =
      _
    rw [TauCeti.harmonicOscillator1D_hermiteFunctionLp, smul_smul]; congr 1; norm_num
  have hE₀_eq : ⟪ψ₀_vec, H_half ⟨ψ₀_vec, hmem 0⟩⟫_ℂ = (1 / 2 : ℂ) := by
    have h00 : ⟪ψ₀_vec, ψ₀_vec⟫_ℂ = 1 := by simp [ψ₀_vec]
    rw [happ₀, inner_smul_right, h00, mul_one]
  have hE₀_ne : ⟪ψ₀_vec, H_half ⟨ψ₀_vec, hmem 0⟩⟫_ℂ ≠ 0 := by rw [hE₀_eq]; norm_num
  have hinit_ne : U 0 ψ₀_vec ≠ u (θ 0) := fun heq ↦ by
    have hin := congrArg (fun v ↦ ⟪TauCeti.hermiteFunctionLp ℂ 1, v⟫_ℂ) heq
    have h10 : ⟪TauCeti.hermiteFunctionLp ℂ 1, ψ₀_vec⟫_ℂ = 0 := by
      simp [TauCeti.inner_hermiteFunctionLp, ψ₀_vec]
    have h11 : ⟪TauCeti.hermiteFunctionLp ℂ 1, TauCeti.hermiteFunctionLp ℂ 1⟫_ℂ = 1 := by simp
    rw [U.map_zero_apply] at hin; dsimp only [u] at hin
    rw [inner_add_right, inner_smul_right, inner_smul_right, h10, h11] at hin; norm_num at hin
  let hψ : ∀ j ≤ 4, U (timeGrid (1 / 4) j) ψ₀_vec ∈ H_half.domain :=
    fun j _ ↦ schrodingerUnitaryGroup_mem_domain hU hgen ⟨ψ₀_vec, hmem 0⟩ (timeGrid (1 / 4) j)
  have hK_pos : 0 < schrodingerEnergyConst H_half (fun t ↦ U t ψ₀_vec) u (1 / 4) θ 4 hψ hu := by
    have hle := div_norm_le_schrodingerEnergyConst H_half (fun t ↦ U t ψ₀_vec) u (1 / 4) θ hψ hu
      (Nat.zero_le 4)
    have hsub : (⟨U (timeGrid (1 / 4) 0) ψ₀_vec, hψ 0 (Nat.zero_le 4)⟩ : H_half.domain) =
        ⟨ψ₀_vec, hmem 0⟩ := Subtype.ext (by simp)
    have hsub0 : (⟨U 0 ψ₀_vec, timeGrid_zero (1 / 4) ▸ hψ 0 (Nat.zero_le 4)⟩ : H_half.domain) =
        ⟨ψ₀_vec, hmem 0⟩ := Subtype.ext (U.map_zero_apply ψ₀_vec)
    refine lt_of_lt_of_le ?_ hle
    rw [hsub, hsub0, U.map_zero_apply, hE₀_eq, happ₀, norm_smul, hnorm₀]
    have hu_nn : 0 ≤ ‖H_half ⟨u (θ 0), hu 0 (Nat.zero_le 4)⟩‖ := norm_nonneg _
    norm_num at *; positivity
  refine ⟨hH, ⟨hmem 0, U, hU, hgen, u, θ, hu, hnorm₀, hE₀_eq, hinit_ne, hK_pos,
    fun t ↦ I_smul_deriv_schrodingerUnitaryGroup hU hgen ⟨ψ₀_vec, hmem 0⟩ t, fun k hk ↦ ?_⟩⟩
  have hbound := norm_and_energy_error_le_of_unitaryGroup hU hgen ⟨ψ₀_vec, hmem 0⟩ hnorm₀ hE₀_ne
    u (1 / 4) θ hu hk
  dsimp only at hbound
  have hE₀_re : (⟪ψ₀_vec, H_half ⟨ψ₀_vec, hmem 0⟩⟫_ℂ).re = (1 / 2 : ℝ) := by rw [hE₀_eq]; norm_num
  rw [hE₀_re, hE₀_eq] at hbound; exact hbound

end HarmonicOscillatorWitness
end Papers.arxiv_2607_15086
