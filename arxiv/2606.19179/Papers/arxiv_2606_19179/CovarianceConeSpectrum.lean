module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Depen Morwani, Alexandru Meterez, Pranav
   Nair, Sham Kakade, "Compute Efficiency and Serial Runtime Tradeoffs for Stochastic Momentum
   Methods", arXiv:2606.19179 (v1), https://arxiv.org/abs/2606.19179. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Normed.KreinRutman.Theorem
public import PaperLib.Optimization.Conic.SemidefiniteCone

import PaperLib.Analysis.Normed.ComplexificationSpectrum
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# Positive Cone Krein–Rutman and Deterministic Dominance

This module establishes the PSD-cone Krein–Rutman theorem (`kreinRutman_psdCone`) and positive-cone
spectral-radius monotonicity (`gelfandRadius_le_of_psdCone_le`) shared by the Heavy Ball and
Accelerated SGD covariance analyses in Appendix A and Appendix B of `arXiv:2606.19179v1`.

## Main declarations

- `Papers.«arxiv-2606.19179».psdCone_isSolidCone`,
  `Papers.«arxiv-2606.19179».psdCone_isTotalCone`.
- `Papers.«arxiv-2606.19179».isNilpotent_of_gelfandRadius_eq_zero`,
  `Papers.«arxiv-2606.19179».kreinRutman_psdCone`.
- `Papers.«arxiv-2606.19179».frobenius_norm_mono_psdCone`,
  `Papers.«arxiv-2606.19179».gelfandRadius_le_of_psdCone_le`.
- `Papers.«arxiv-2606.19179».neumann_psdCone_solve`,
  `Papers.«arxiv-2606.19179».schur_quadratic_lt_one_iff`,
  `Papers.«arxiv-2606.19179».charpoly_fin_two_companion`,
  `Papers.«arxiv-2606.19179».symmTwoBlock_resolvent_00`.

## Source correspondence

Compiled source `main.tex` (`arXiv:2606.19179v1`):
- Appendix A.5 (`\label{lem:det_upper_bound}`, `\label{lem:PF}`, lines 967–1130): Krein–Rutman
  theorem for covariance maps and deterministic spectral-radius dominance
  $\rho(\mathcal{T}_{H,\eta,\beta,B}) \ge \rho(\mathcal{T}^{(\infty)})$.

## Formalization notes

- `main.tex` line 790 refers to Corollary `\ref{lem:PF}` as `Conjecture~\ref{lem:PF}`; we prove
  Corollary `\ref{lem:PF}` unconditionally from Krein–Rutman
  (`ContinuousLinearMap.exists_mem_cone_eigenvector_gelfandRadius`) when `0 < gelfandRadius T`
  and from finite-dimensional nilpotency when `gelfandRadius T = 0`.
-/

@[expose] public section

namespace Papers.arxiv_2606_19179

open Filter Metric Set Topology
open scoped MatrixOrder BigOperators

section ConeAndKreinRutman

variable {n : Type*} [Fintype n]

/-- The positive semidefinite cone in `Matrix.SymmFrobenius n` is a solid proper closed convex
cone in the sense of `PaperLib.Analysis.Normed.KreinRutman.Basic`. -/
theorem psdCone_isSolidCone :
    IsSolidCone (ProperCone.psdCone n : Set (Matrix.SymmFrobenius n)) := by
  let K := ProperCone.psdCone n
  have hclosed : IsClosed (K : Set (Matrix.SymmFrobenius n)) := K.isClosed'
  have hconv : Convex ℝ (K : Set (Matrix.SymmFrobenius n)) := K.convex
  have hzero : (0 : Matrix.SymmFrobenius n) ∈ (K : Set (Matrix.SymmFrobenius n)) := K.zero_mem
  have hsmul : ∀ c : ℝ, 0 ≤ c →
      ∀ x ∈ (K : Set (Matrix.SymmFrobenius n)), c • x ∈ (K : Set (Matrix.SymmFrobenius n)) :=
    fun c hc x hx ↦ K.smul_mem hx hc
  have hsal : ∀ x ∈ (K : Set (Matrix.SymmFrobenius n)),
      -x ∈ (K : Set (Matrix.SymmFrobenius n)) → x = 0 :=
    fun _ hx hnx ↦ ProperCone.isSalient_psdCone n hx hnx
  have hint : (interior (K : Set (Matrix.SymmFrobenius n))).Nonempty :=
    (ProperCone.isSolid_psdCone n).interior_nonempty
  exact ⟨⟨hclosed, hconv, hzero, hsmul, hsal⟩, hint⟩

/-- The positive semidefinite cone in `Matrix.SymmFrobenius n` is a total cone. -/
theorem psdCone_isTotalCone :
    IsTotalCone (ProperCone.psdCone n : Set (Matrix.SymmFrobenius n)) :=
  psdCone_isSolidCone.isTotalCone

/-- Every continuous linear endomorphism of a finite-dimensional real Banach space with
`gelfandRadius T = 0` is nilpotent (`∃ k : ℕ, T ^ k = 0`). -/
theorem isNilpotent_of_gelfandRadius_eq_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {T : E →L[ℝ] E}
    (hT0 : gelfandRadius T = 0) : IsNilpotent T := by
  classical
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have : FiniteDimensional ℂ (TauCeti.Complexification E) :=
    (TauCeti.Complexification.finiteDimensional_iff E).mpr inferInstance
  let f : Module.End ℂ (TauCeti.Complexification E) := T.complexify.toLinearMap
  have hbot : ∀ μ : ℂ, μ ≠ 0 → f.maxGenEigenspace μ = ⊥ := by
    intro μ hμ
    by_contra hne
    rw [Module.End.maxGenEigenspace_eq_genEigenspace_finrank] at hne
    have hev : f.HasEigenvalue μ :=
      Module.End.hasEigenvalue_of_hasGenEigenvalue
        (k := Module.finrank ℂ (TauCeti.Complexification E)) hne
    obtain ⟨z, hz_mem, hz_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hev
    have hTz : T.complexify z = μ • z := by
      simpa [f, Module.End.mem_eigenspace_iff] using hz_mem
    have hnorm := ContinuousLinearMap.norm_le_gelfandRadius_of_eigenvalue_complexify hz_ne hTz
    rw [hT0] at hnorm
    exact hμ (norm_le_zero_iff.mp hnorm)
  have htop : f.maxGenEigenspace 0 = ⊤ := by
    have hsup := Module.End.iSup_maxGenEigenspace_eq_top f
    have hsplit : (⨆ μ : ℂ, f.maxGenEigenspace μ) = f.maxGenEigenspace 0 := by
      refine le_antisymm (iSup_le fun μ ↦ ?_) (le_iSup f.maxGenEigenspace 0)
      by_cases hμ : μ = 0
      · simp [hμ]
      · simp [hbot μ hμ]
    simpa [hsplit] using hsup
  let fsub : Module.End ℂ (TauCeti.Complexification E) :=
    f - algebraMap ℂ (Module.End ℂ (TauCeti.Complexification E)) 0
  have hmaps : MapsTo fsub ↑(f.maxGenEigenspace 0) ↑(f.maxGenEigenspace 0) :=
    Module.End.mapsTo_maxGenEigenspace_of_comm (Algebra.mul_sub_algebraMap_commutes f 0) 0
  have hnil_res : IsNilpotent (fsub.restrict hmaps) :=
    Module.End.isNilpotent_restrict_maxGenEigenspace_sub_algebraMap f 0
  obtain ⟨k, hk⟩ := hnil_res
  refine ⟨k, ?_⟩
  ext x
  have hz_mem : TauCeti.Complexification.ofReal x ∈ f.maxGenEigenspace 0 := by
    rw [htop]; trivial
  let v : f.maxGenEigenspace 0 := ⟨TauCeti.Complexification.ofReal x, hz_mem⟩
  have hv0 : ((fsub.restrict hmaps) ^ k) v = 0 := by
    rw [hk]; rfl
  have hf_pow : ∀ m : ℕ, ∀ y : f.maxGenEigenspace 0,
      (((fsub.restrict hmaps) ^ m) y : TauCeti.Complexification E) = (T.complexify ^ m) y.1 :=
    fun m y ↦ by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ', mul_apply_eq_comp]
        change fsub (((fsub.restrict hmaps) ^ m) y).1 = (T.complexify ^ (m + 1)) y.1
        rw [ih, pow_succ', mul_apply_eq_comp]
        simp [fsub, f]
  have hfk := congrArg (fun z : TauCeti.Complexification E ↦ z.re) (congrArg Subtype.val hv0)
  rw [hf_pow k v, ← ContinuousLinearMap.complexify_pow T k,
    ContinuousLinearMap.complexify_ofReal, TauCeti.Complexification.ofReal_re] at hfk
  simpa [TauCeti.Complexification.zero_re] using hfk

/-- Krein–Rutman theorem on the positive-semidefinite matrix cone: every bounded linear operator
`T : Matrix.SymmFrobenius n →L[ℝ] Matrix.SymmFrobenius n` preserving `ProperCone.psdCone n`
(`Nonempty n`, `Fintype n`) admits a nonzero PSD eigenmatrix `Sstar ∈ ProperCone.psdCone n` with
eigenvalue `gelfandRadius T ≥ 0`. -/
theorem kreinRutman_psdCone [Nonempty n] (T : Matrix.SymmFrobenius n →L[ℝ] Matrix.SymmFrobenius n)
    (hpos : MapsTo T (ProperCone.psdCone n : Set (Matrix.SymmFrobenius n))
      (ProperCone.psdCone n : Set (Matrix.SymmFrobenius n))) :
    ∃ Sstar ∈ (ProperCone.psdCone n : Set (Matrix.SymmFrobenius n)),
      Sstar ≠ 0 ∧ T Sstar = gelfandRadius T • Sstar := by
  classical
  have hcomp : IsCompactOperator T := isCompactOperator_of_locallyCompactSpace_dom T
  rcases (gelfandRadius_nonneg T).lt_or_eq with hr | hr0
  · exact ContinuousLinearMap.exists_mem_cone_eigenvector_gelfandRadius
      psdCone_isTotalCone hcomp hpos hr
  · rw [← hr0]
    obtain ⟨k, hk⟩ := isNilpotent_of_gelfandRadius_eq_zero hr0.symm
    obtain ⟨i₀⟩ := ‹Nonempty n›
    let X₀ : Matrix.SymmFrobenius n := Matrix.SymmFrobenius.symmSingle i₀ i₀
    have hX₀_mem : X₀ ∈ (ProperCone.psdCone n : Set (Matrix.SymmFrobenius n)) :=
      ProperCone.symmSingle_self_mem_psdCone i₀
    have hX₀_ne : X₀ ≠ 0 := Matrix.SymmFrobenius.symmSingle_ne_zero i₀ i₀
    have hex : ∃ m : ℕ, (T ^ m) X₀ = 0 := ⟨k, by rw [hk]; rfl⟩
    let m₀ := Nat.find hex
    have hm₀_eq : (T ^ m₀) X₀ = 0 := Nat.find_spec hex
    have hm₀_pos : 0 < m₀ := by
      by_contra h0
      have hm₀0 : m₀ = 0 := Nat.eq_zero_of_not_pos h0
      rw [hm₀0, pow_zero] at hm₀_eq
      exact hX₀_ne hm₀_eq
    let Sstar := (T ^ (m₀ - 1)) X₀
    have hpow_mem : ∀ m : ℕ, (T ^ m) X₀ ∈ (ProperCone.psdCone n : Set (Matrix.SymmFrobenius n)) :=
      fun m ↦ by
        induction m with
        | zero => simpa using hX₀_mem
        | succ m ih =>
          rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
          exact hpos ih
    have hS_ne : Sstar ≠ 0 := Nat.find_min hex (Nat.sub_lt hm₀_pos one_pos)
    have hTS : T Sstar = (0 : ℝ) • Sstar := by
      rw [zero_smul]
      change T ((T ^ (m₀ - 1)) X₀) = 0
      have hrew : T ((T ^ (m₀ - 1)) X₀) = (T ^ m₀) X₀ := by
        have hsucc : m₀ - 1 + 1 = m₀ := Nat.sub_add_cancel hm₀_pos
        conv_rhs => rw [← hsucc, pow_succ', ContinuousLinearMap.mul_def,
          ContinuousLinearMap.comp_apply]
      rw [hrew, hm₀_eq]
    exact ⟨Sstar, hpow_mem (m₀ - 1), hS_ne, hTS⟩

end ConeAndKreinRutman

section Dominance

variable {n : Type*} [Fintype n]

/-- Monotonicity of the Frobenius norm on `ProperCone.psdCone n`: if `Y, X ∈ psdCone n` and
`X - Y ∈ psdCone n` (`Y.toMatrix ≤ X.toMatrix`), then `‖Y‖ ≤ ‖X‖`. -/
theorem frobenius_norm_mono_psdCone {Y X : Matrix.SymmFrobenius n}
    (hY : Y ∈ (ProperCone.psdCone n : Set (Matrix.SymmFrobenius n)))
    (hX : X ∈ (ProperCone.psdCone n : Set (Matrix.SymmFrobenius n)))
    (hXY : X - Y ∈ (ProperCone.psdCone n : Set (Matrix.SymmFrobenius n))) :
    ‖Y‖ ≤ ‖X‖ := by
  refine (sq_le_sq₀ (norm_nonneg Y) (norm_nonneg X)).mp ?_
  rw [Matrix.SymmFrobenius.norm_sq_eq_trace_sq, Matrix.SymmFrobenius.norm_sq_eq_trace_sq,
    ← sub_nonneg]
  have hrew : (X.toMatrix * X.toMatrix).trace - (Y.toMatrix * Y.toMatrix).trace =
      ((X - Y).toMatrix * X.toMatrix).trace + (Y.toMatrix * (X - Y).toMatrix).trace := by
    rw [map_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_sub, Matrix.trace_sub,
      Matrix.trace_mul_comm Y.toMatrix X.toMatrix]
    ring
  rw [hrew]
  exact add_nonneg (Matrix.PosSemidef.trace_mul_nonneg hXY hX)
    (Matrix.PosSemidef.trace_mul_nonneg hY hXY)

/-- Positive-cone monotonicity of the Gelfand spectral radius: if `T₁` and `T₂` preserve
`ProperCone.psdCone n` (`Nonempty n`) and `T₂ S - T₁ S ∈ ProperCone.psdCone n` for all
`S ∈ ProperCone.psdCone n`, then `gelfandRadius T₁ ≤ gelfandRadius T₂`. -/
theorem gelfandRadius_le_of_psdCone_le [Nonempty n]
    {T₁ T₂ : Matrix.SymmFrobenius n →L[ℝ] Matrix.SymmFrobenius n}
    (hpos₁ : MapsTo T₁ (ProperCone.psdCone n : Set (Matrix.SymmFrobenius n))
      (ProperCone.psdCone n : Set (Matrix.SymmFrobenius n)))
    (hpos₂ : MapsTo T₂ (ProperCone.psdCone n : Set (Matrix.SymmFrobenius n))
      (ProperCone.psdCone n : Set (Matrix.SymmFrobenius n)))
    (hdom : ∀ S ∈ (ProperCone.psdCone n : Set (Matrix.SymmFrobenius n)),
      T₂ S - T₁ S ∈ (ProperCone.psdCone n : Set (Matrix.SymmFrobenius n))) :
    gelfandRadius T₁ ≤ gelfandRadius T₂ := by
  obtain ⟨Sstar, hS_mem, hS_ne, hTS⟩ := kreinRutman_psdCone T₁ hpos₁
  have hS_norm : 0 < ‖Sstar‖ := norm_pos_iff.mpr hS_ne
  have hr₁ : 0 ≤ gelfandRadius T₁ := gelfandRadius_nonneg T₁
  have hpow₁ : ∀ k : ℕ, (T₁ ^ k) Sstar = (gelfandRadius T₁ ^ k) • Sstar := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, ih, map_smul,
        hTS, smul_smul, ← pow_succ]
  have hpow_dom : ∀ k : ℕ,
      (T₂ ^ k) Sstar - (T₁ ^ k) Sstar ∈ (ProperCone.psdCone n : Set (Matrix.SymmFrobenius n)) :=
    fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih =>
        have hstep1 : T₂ ((T₂ ^ k) Sstar - (T₁ ^ k) Sstar) ∈
            (ProperCone.psdCone n : Set (Matrix.SymmFrobenius n)) := hpos₂ ih
        have hTk_mem : (T₁ ^ k) Sstar ∈ (ProperCone.psdCone n : Set (Matrix.SymmFrobenius n)) := by
          rw [hpow₁ k]
          exact (ProperCone.psdCone n).smul_mem hS_mem (pow_nonneg hr₁ k)
        have hstep2 := hdom ((T₁ ^ k) Sstar) hTk_mem
        have hsum := (ProperCone.psdCone n).add_mem hstep1 hstep2
        have heq : T₂ ((T₂ ^ k) Sstar - (T₁ ^ k) Sstar) +
            (T₂ ((T₁ ^ k) Sstar) - T₁ ((T₁ ^ k) Sstar)) =
            (T₂ ^ (k + 1)) Sstar - (T₁ ^ (k + 1)) Sstar := by
          rw [map_sub, pow_succ', pow_succ', ContinuousLinearMap.mul_def,
            ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_def,
            ContinuousLinearMap.comp_apply]
          abel
        rwa [heq] at hsum
  have hT2_mem_all : ∀ k : ℕ,
      (T₂ ^ k) Sstar ∈ (ProperCone.psdCone n : Set (Matrix.SymmFrobenius n)) := fun k ↦ by
    induction k with
    | zero => simpa using hS_mem
    | succ k ih =>
      rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
      exact hpos₂ ih
  have hpow_le : ∀ k : ℕ, 0 < k → gelfandRadius T₁ ≤ ‖T₂ ^ k‖ ^ (k : ℝ)⁻¹ := fun k hk ↦ by
    have hT2_mem := hT2_mem_all k
    have hT1_mem : (T₁ ^ k) Sstar ∈ (ProperCone.psdCone n : Set (Matrix.SymmFrobenius n)) := by
      rw [hpow₁ k]
      exact (ProperCone.psdCone n).smul_mem hS_mem (pow_nonneg hr₁ k)
    have hnorm := frobenius_norm_mono_psdCone hT1_mem hT2_mem (hpow_dom k)
    rw [hpow₁ k, norm_smul, Real.norm_of_nonneg (pow_nonneg hr₁ k)] at hnorm
    have hle_op : gelfandRadius T₁ ^ k * ‖Sstar‖ ≤ ‖T₂ ^ k‖ * ‖Sstar‖ :=
      hnorm.trans ((T₂ ^ k).le_opNorm Sstar)
    have hpow_k : gelfandRadius T₁ ^ k ≤ ‖T₂ ^ k‖ :=
      (mul_le_mul_iff_left₀ hS_norm).mp hle_op
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
    calc
      gelfandRadius T₁ = (gelfandRadius T₁ ^ k) ^ (k : ℝ)⁻¹ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hr₁, mul_inv_cancel₀ hk_ne, Real.rpow_one]
      _ ≤ ‖T₂ ^ k‖ ^ (k : ℝ)⁻¹ := Real.rpow_le_rpow (pow_nonneg hr₁ k) hpow_k (by positivity)
  have hev : ∀ᶠ k : ℕ in atTop, gelfandRadius T₁ ≤ ‖T₂ ^ k‖ ^ (k : ℝ)⁻¹ :=
    eventually_atTop.mpr ⟨1, fun k hk ↦ hpow_le k hk⟩
  exact ge_of_tendsto (tendsto_gelfandRadius T₂) hev

end Dominance

section NeumannAndTwoByTwo

open scoped Matrix

variable {n : Type*} [Fintype n]

/-- Neumann-series resolvent solver in `ProperCone.psdCone n`: if `T` preserves `psdCone n`,
`0 < s`, and `gelfandRadius T < s`, then for every `P ∈ ProperCone.psdCone n`, the convergent
series `∑' k, s⁻¹ ^ (k + 1) • (T ^ k) P` lies in `ProperCone.psdCone n` and satisfies
`s • X - T X = P`. -/
theorem neumann_psdCone_solve {T : Matrix.SymmFrobenius n →L[ℝ] Matrix.SymmFrobenius n}
    (hpos : MapsTo T (ProperCone.psdCone n : Set (Matrix.SymmFrobenius n))
      (ProperCone.psdCone n : Set (Matrix.SymmFrobenius n)))
    {s : ℝ} (hs : 0 < s) (hg : gelfandRadius T < s)
    {P : Matrix.SymmFrobenius n} (hP : P ∈ (ProperCone.psdCone n : Set (Matrix.SymmFrobenius n))) :
    ∃ X ∈ (ProperCone.psdCone n : Set (Matrix.SymmFrobenius n)), s • X - T X = P := by
  let r : ℝ := (gelfandRadius T + s) / 2
  have hr_pos : 0 < r := by dsimp [r]; linarith [gelfandRadius_nonneg T]
  have hr_lt : r < s := by dsimp [r]; linarith
  have hgr : gelfandRadius T < r := by dsimp [r]; linarith
  have hev : ∀ᶠ k : ℕ in atTop, ‖T ^ k‖ ≤ r ^ k := by
    filter_upwards [(tendsto_gelfandRadius T).eventually (gt_mem_nhds hgr),
      eventually_ge_atTop 1] with k hk hk1
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
    have hpow := Real.rpow_le_rpow (by positivity) hk.le hk_pos.le
    rwa [← Real.rpow_mul (norm_nonneg _), inv_mul_cancel₀ hk_pos.ne', Real.rpow_one,
      Real.rpow_natCast] at hpow
  let f : ℕ → Matrix.SymmFrobenius n := fun k ↦ (s⁻¹ ^ (k + 1)) • (T ^ k) P
  have hsum_geom : Summable (fun k : ℕ ↦ (s⁻¹ * ‖P‖) * (r / s) ^ k) :=
    (summable_geometric_of_lt_one (div_nonneg hr_pos.le hs.le)
      ((div_lt_one hs).mpr hr_lt)).mul_left _
  have hbound : ∀ᶠ k : ℕ in atTop, ‖f k‖ ≤ (s⁻¹ * ‖P‖) * (r / s) ^ k := by
    filter_upwards [hev] with k hk
    have hk_norm : ‖(T ^ k) P‖ ≤ r ^ k * ‖P‖ :=
      ((T ^ k).le_opNorm P).trans (mul_le_mul_of_nonneg_right hk (norm_nonneg P))
    calc
      ‖f k‖ = ‖(s⁻¹ ^ (k + 1)) • (T ^ k) P‖ := rfl
      _ = |s⁻¹ ^ (k + 1)| * ‖(T ^ k) P‖ := norm_smul _ _
      _ = s⁻¹ ^ (k + 1) * ‖(T ^ k) P‖ := by
          rw [abs_of_nonneg (pow_nonneg (inv_nonneg.mpr hs.le) _)]
      _ ≤ s⁻¹ ^ (k + 1) * (r ^ k * ‖P‖) :=
          mul_le_mul_of_nonneg_left hk_norm (pow_nonneg (inv_nonneg.mpr hs.le) _)
      _ = (s⁻¹ * ‖P‖) * (r / s) ^ k := by
          rw [pow_succ', div_eq_mul_inv, mul_pow]; ring
  have hsum_f : Summable f :=
    hsum_geom.of_norm_bounded_eventually (Nat.cofinite_eq_atTop ▸ hbound)
  let X : Matrix.SymmFrobenius n := ∑' k : ℕ, f k
  have hpow_mem : ∀ k : ℕ, (T ^ k) P ∈ (ProperCone.psdCone n : Set (Matrix.SymmFrobenius n)) :=
    fun k ↦ by
      induction k with
      | zero => simpa using hP
      | succ k ih =>
        rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
        exact hpos ih
  have hf_mem : ∀ k : ℕ, f k ∈ (ProperCone.psdCone n : Set (Matrix.SymmFrobenius n)) := fun k ↦
    (ProperCone.psdCone n).smul_mem (hpow_mem k) (pow_nonneg (inv_nonneg.mpr hs.le) _)
  have hpart_mem : ∀ N : ℕ,
      (∑ k ∈ Finset.range N, f k) ∈ (ProperCone.psdCone n : Set (Matrix.SymmFrobenius n)) :=
    fun N ↦ by
      induction N with
      | zero => simp
      | succ N ih =>
        rw [Finset.sum_range_succ]
        exact (ProperCone.psdCone n).add_mem ih (hf_mem N)
  have hX_mem : X ∈ (ProperCone.psdCone n : Set (Matrix.SymmFrobenius n)) :=
    (ProperCone.psdCone n).isClosed'.mem_of_tendsto hsum_f.hasSum.tendsto_sum_nat
      (Eventually.of_forall hpart_mem)
  have hTX_eq : T X = ∑' k : ℕ, s • f (k + 1) := by
    have hshift : ∀ k : ℕ, T (f k) = s • f (k + 1) := fun k ↦ by
      simp only [f, map_smul, smul_smul]
      congr 1
      · rw [pow_succ s⁻¹ (k + 1), pow_succ s⁻¹ k]; field_simp [hs.ne']
      · rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
    have hT_has : HasSum (fun k : ℕ ↦ T (f k)) (T X) := hsum_f.hasSum.mapL T
    rw [hT_has.tsum_eq.symm]
    exact tsum_congr hshift
  have hs_shift : HasSum (fun k : ℕ ↦ s • f k) (s • X) :=
    hsum_f.hasSum.mapL (ContinuousLinearMap.lsmul ℝ ℝ s)
  have hs_sum : Summable (fun k : ℕ ↦ s • f k) := hsum_f.const_smul s
  have hsX_eq : s • X = P + ∑' k : ℕ, s • f (k + 1) := by
    rw [← hs_shift.tsum_eq, hs_sum.tsum_eq_zero_add]
    simp only [f, zero_add, pow_one, smul_smul, mul_inv_cancel₀ hs.ne', one_smul]
    rfl
  refine ⟨X, hX_mem, ?_⟩
  rw [hsX_eq, hTX_eq]
  abel

/-- **Degree-2 Jury / Schur-Cohn stability criterion**: every complex root `z` of
`z ^ 2 + (p : ℂ) * z + (q : ℂ) = 0` (`p, q : ℝ`) satisfies `‖z‖ < 1` if and only if
`|q| < 1`, `0 < 1 + p + q`, and `0 < 1 - p + q`. -/
theorem schur_quadratic_lt_one_iff (p q : ℝ) :
    (∀ z : ℂ, z ^ 2 + (p : ℂ) * z + (q : ℂ) = 0 → ‖z‖ < 1) ↔
      |q| < 1 ∧ 0 < 1 + p + q ∧ 0 < 1 - p + q := by
  constructor
  · intro h
    by_cases hdisc : 0 ≤ p ^ 2 - 4 * q
    · let d : ℝ := Real.sqrt (p ^ 2 - 4 * q)
      have hd2 : d ^ 2 = p ^ 2 - 4 * q := Real.sq_sqrt hdisc
      let z₁ : ℝ := (-p + d) / 2
      let z₂ : ℝ := (-p - d) / 2
      have hz₁ : ((z₁ : ℝ) : ℂ) ^ 2 + (p : ℂ) * ((z₁ : ℝ) : ℂ) + (q : ℂ) = 0 := by
        norm_cast; dsimp [z₁]; ring_nf; rw [hd2]; ring
      have hz₂ : ((z₂ : ℝ) : ℂ) ^ 2 + (p : ℂ) * ((z₂ : ℝ) : ℂ) + (q : ℂ) = 0 := by
        norm_cast; dsimp [z₂]; ring_nf; rw [hd2]; ring
      have h1 : |z₁| < 1 := by simpa [Complex.norm_real, Real.norm_eq_abs] using h z₁ hz₁
      have h2 : |z₂| < 1 := by simpa [Complex.norm_real, Real.norm_eq_abs] using h z₂ hz₂
      have h1b := abs_lt.mp h1
      have h2b := abs_lt.mp h2
      have hq_eq : q = z₁ * z₂ := by dsimp [z₁, z₂]; ring_nf; rw [hd2]; ring
      have hp_eq : p = -(z₁ + z₂) := by dsimp [z₁, z₂]; ring
      have hq_abs : |q| < 1 := by
        rw [hq_eq, abs_mul]
        nlinarith [abs_nonneg z₁, abs_nonneg z₂]
      refine ⟨hq_abs, ?_, ?_⟩
      · rw [hp_eq, hq_eq]
        have : 1 + -(z₁ + z₂) + z₁ * z₂ = (1 - z₁) * (1 - z₂) := by ring
        rw [this]
        exact mul_pos (by linarith) (by linarith)
      · rw [hp_eq, hq_eq]
        have : 1 - -(z₁ + z₂) + z₁ * z₂ = (1 + z₁) * (1 + z₂) := by ring
        rw [this]
        exact mul_pos (by linarith) (by linarith)
    · have hdisc_pos : 0 < 4 * q - p ^ 2 := by linarith
      let d : ℝ := Real.sqrt (4 * q - p ^ 2)
      have hd2 : d ^ 2 = 4 * q - p ^ 2 := Real.sq_sqrt hdisc_pos.le
      let z₁ : ℂ := ((-p / 2 : ℝ) : ℂ) + ((d / 2 : ℝ) : ℂ) * Complex.I
      have hz₁ : z₁ ^ 2 + (p : ℂ) * z₁ + (q : ℂ) = 0 := by
        apply Complex.ext
        · simp [z₁, pow_two]; ring_nf; rw [hd2]; ring
        · simp [z₁, pow_two]; ring
      have hnorm : ‖z₁‖ < 1 := h z₁ hz₁
      have hnsq : ‖z₁‖ ^ 2 < 1 := by nlinarith [norm_nonneg z₁]
      have hz_sq : ‖z₁‖ ^ 2 = q := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        simp [z₁]
        ring_nf; rw [hd2]; ring
      have hq_pos : 0 < q := by nlinarith
      have hq_lt : q < 1 := by linarith
      refine ⟨abs_lt.mpr ⟨by linarith, hq_lt⟩, ?_, ?_⟩
      · nlinarith [sq_nonneg (1 + p / 2)]
      · nlinarith [sq_nonneg (1 - p / 2)]
  · rintro ⟨hq, hp1, hp2⟩ z hz
    have hsq : (2 * z + (p : ℂ)) ^ 2 = ((p ^ 2 - 4 * q : ℝ) : ℂ) := by
      push_cast; linear_combination 4 * hz
    by_cases hdisc : p ^ 2 ≤ 4 * q
    · have hnonneg : 0 ≤ 4 * q - p ^ 2 := sub_nonneg.mpr hdisc
      let d : ℝ := Real.sqrt (4 * q - p ^ 2)
      have hd2 : (d : ℂ) ^ 2 = ((4 * q - p ^ 2 : ℝ) : ℂ) := by
        exact_mod_cast Real.sq_sqrt hnonneg
      have hfac : (2 * z + (p : ℂ) - Complex.I * d) * (2 * z + (p : ℂ) + Complex.I * d) = 0 := by
        have hsum : ((p ^ 2 - 4 * q : ℝ) : ℂ) + ((4 * q - p ^ 2 : ℝ) : ℂ) = 0 := by
          rw [← Complex.ofReal_add]; norm_num
        calc (2 * z + (p : ℂ) - Complex.I * d) * (2 * z + (p : ℂ) + Complex.I * d)
            = (2 * z + (p : ℂ)) ^ 2 - Complex.I ^ 2 * (d : ℂ) ^ 2 := by ring
          _ = ((p ^ 2 - 4 * q : ℝ) : ℂ) + ((4 * q - p ^ 2 : ℝ) : ℂ) := by
              rw [hsq, Complex.I_sq, hd2]; ring
          _ = 0 := hsum
      have hnorm4 : ‖2 * z‖ ^ 2 = 4 * q := by
        rcases mul_eq_zero.mp hfac with hm | hp
        · rw [show 2 * z = (-p : ℝ) + (d : ℝ) * Complex.I by push_cast; linear_combination hm,
            ← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I]
          dsimp [d]; rw [Real.sq_sqrt hnonneg]; ring
        · rw [show 2 * z = (-p : ℝ) + ((-d : ℝ) : ℂ) * Complex.I by
              push_cast; linear_combination hp,
            ← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I]
          dsimp [d]; simp only [neg_sq]; rw [Real.sq_sqrt hnonneg]; ring
      rw [norm_mul, Complex.norm_ofNat, mul_pow] at hnorm4
      have hq1 : q < 1 := (abs_lt.mp hq).2
      have hz2 : ‖z‖ ^ 2 < 1 := by linarith
      nlinarith [norm_nonneg z]
    · have hpos : 0 < p ^ 2 - 4 * q := sub_pos.mpr (not_le.mp hdisc)
      let d : ℝ := Real.sqrt (p ^ 2 - 4 * q)
      have hd2 : (d : ℂ) ^ 2 = ((p ^ 2 - 4 * q : ℝ) : ℂ) := by
        exact_mod_cast Real.sq_sqrt hpos.le
      have hfac : (2 * z + (p : ℂ) - d) * (2 * z + (p : ℂ) + d) = 0 := by
        calc (2 * z + (p : ℂ) - d) * (2 * z + (p : ℂ) + d)
            = (2 * z + (p : ℂ)) ^ 2 - (d : ℂ) ^ 2 := by ring
          _ = 0 := by rw [hsq, hd2, sub_self]
      have hbound : ‖2 * z‖ ≤ |p| + d := by
        rcases mul_eq_zero.mp hfac with hm | hp
        · rw [show 2 * z = ((-p + d : ℝ) : ℂ) by push_cast; linear_combination hm,
            Complex.norm_real, Real.norm_eq_abs, abs_le]
          have hd_nn : 0 ≤ d := Real.sqrt_nonneg _
          exact ⟨by linarith [le_abs_self p], by linarith [neg_abs_le p]⟩
        · rw [show 2 * z = ((-p - d : ℝ) : ℂ) by push_cast; linear_combination hp,
            Complex.norm_real, Real.norm_eq_abs, abs_le]
          have hd_nn : 0 ≤ d := Real.sqrt_nonneg _
          exact ⟨by linarith [le_abs_self p], by linarith [neg_abs_le p]⟩
      have hq_b := abs_lt.mp hq
      have hp_abs : |p| < 1 + q := abs_lt.mpr ⟨by linarith, by linarith⟩
      have h2p_pos : 0 < 2 - |p| := by linarith
      have hdiff : p ^ 2 - 4 * q < (2 - |p|) ^ 2 := by
        have hp2 : |p| ^ 2 = p ^ 2 := sq_abs p
        nlinarith
      have hsqrt : d < 2 - |p| := (Real.sqrt_lt' h2p_pos).mpr hdiff
      rw [norm_mul, Complex.norm_ofNat] at hbound
      linarith

/-- Characteristic-polynomial root equivalence for a `2 × 2` companion-form matrix
`Matrix.of (fun i j ↦ match i, j with | 0, 0 => a | 0, 1 => b | 1, 0 => c | 1, 1 => 0)`. -/
theorem charpoly_fin_two_companion (a b c : ℝ) (z : ℂ) :
    ((Matrix.of fun i j : Fin 2 ↦
        match i, j with
        | 0, 0 => a
        | 0, 1 => b
        | 1, 0 => c
        | 1, 1 => 0).map Complex.ofReal).charpoly.IsRoot z ↔
      z ^ 2 - (a : ℂ) * z - ((b * c : ℝ) : ℂ) = 0 := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j : Fin 2 ↦
    match i, j with
    | 0, 0 => a
    | 0, 1 => b
    | 1, 0 => c
    | 1, 1 => 0
  have hdet : (Matrix.scalar (Fin 2) z - M.map Complex.ofReal).det =
      z ^ 2 - (a : ℂ) * z - ((b * c : ℝ) : ℂ) := by
    rw [Matrix.det_fin_two]
    have h00 : (Matrix.scalar (Fin 2) z - M.map Complex.ofReal) 0 0 = z - a := by simp [M]
    have h01 : (Matrix.scalar (Fin 2) z - M.map Complex.ofReal) 0 1 = -b := by simp [M]
    have h10 : (Matrix.scalar (Fin 2) z - M.map Complex.ofReal) 1 0 = -c := by simp [M]
    have h11 : (Matrix.scalar (Fin 2) z - M.map Complex.ofReal) 1 1 = z := by simp [M]
    rw [h00, h01, h10, h11]
    push_cast
    ring
  rw [Polynomial.IsRoot, Matrix.eval_charpoly, hdet]

/-- Exact `(0, 0)`-entry identity for the symmetric `2 × 2` block Lyapunov / resolvent system
`s • S - M * S * Mᵀ = P` with `M = [[a, b], [c, 0]]` and rank-1 symmetric RHS `P`. -/
theorem symmTwoBlock_resolvent_00 {a b c s p0 p1 : ℝ}
    {S P : Matrix (Fin 2) (Fin 2) ℝ} (hS : S.IsSymm)
    (hP00 : P 0 0 = p0 ^ 2) (hP01 : P 0 1 = p0 * p1) (hP11 : P 1 1 = p1 ^ 2)
    (hsolve :
      s • S - (Matrix.of fun i j : Fin 2 ↦
        match i, j with
        | 0, 0 => a
        | 0, 1 => b
        | 1, 0 => c
        | 1, 1 => 0) * S * (Matrix.of fun i j : Fin 2 ↦
        match i, j with
        | 0, 0 => a
        | 0, 1 => b
        | 1, 0 => c
        | 1, 1 => 0)ᵀ = P) :
    (s + b * c) * ((s - b * c) ^ 2 - a ^ 2 * s) * S 0 0 =
      (s - b * c) * (s * p0 ^ 2 + b ^ 2 * p1 ^ 2) + 2 * a * b * s * p0 * p1 := by
  have h10 : S 1 0 = S 0 1 := congrFun (congrFun hS 0) 1
  have e00 := congrFun (congrFun hsolve 0) 0
  have e01 := congrFun (congrFun hsolve 0) 1
  have e11 := congrFun (congrFun hsolve 1) 1
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
    Matrix.transpose_apply, Matrix.of_apply, Fin.sum_univ_two, Fin.isValue, h10,
    hP00, hP01, hP11] at e00 e01 e11
  linear_combination (s * (s - b * c)) * e00 + (2 * a * b * s) * e01 +
    (b ^ 2 * (s - b * c)) * e11

end NeumannAndTwoByTwo

end Papers.arxiv_2606_19179
