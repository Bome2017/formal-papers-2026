module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Natham Aguirre, "Asymptotic values of solutions to a periodic linear difference equation modeling
discrimination training", arXiv:2601.07113 (v1), https://arxiv.org/abs/2601.07113. Original paper
copyright (c) 2026 Natham Aguirre, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2601_07113/README.md. -/

public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.FieldTheory.Minpoly.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Projection

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
import Mathlib.Order.CompactlyGenerated.Basic

/-!
# Stable and Unstable Subspaces and Spectral Projections of Real Matrices

This module develops the invariant stable/unstable subspace decomposition and canonical spectral
projection associated with a finite-dimensional real square matrix `A : Matrix ι ι ℝ`. Because `A`
may possess non-real complex conjugate eigenvalues, its stable and unstable subspaces are defined
by pulling back the complex generalized-eigenspace decompositions for `‖μ‖ < 1` and `1 ≤ ‖μ‖` along
coordinatewise complexification `ofRealVec : (ι → ℝ) →ₗ[ℝ] (ι → ℂ)`.

## Main declarations

* `ofRealVec`: coordinatewise `ℝ`-linear embedding `(ι → ℝ) →ₗ[ℝ] (ι → ℂ)`.
* `complexStableSubspace`, `complexUnstableSubspace`: complex generalized-eigenspace
  sums of `A.map Complex.ofRealHom` over `‖μ‖ < 1` and `1 ≤ ‖μ‖`.
* `stableSubspace`, `unstableSubspace`: real stable and unstable subspaces of `A` in `ι → ℝ`.
* `isCompl_complexStableSubspace_complexUnstableSubspace`,
  `star_mem_complexStableSubspace`, `star_mem_complexUnstableSubspace`,
  `isCompl_stableSubspace_unstableSubspace`: conjugation invariance and direct-sum
  complement decompositions over `ℂ` and `ℝ`.
* `span_complex_stableSubspace`, `span_complex_unstableSubspace`: complex-span
  faithfulness showing that the complexifications of `(stableSubspace A)` and `(unstableSubspace A)`
  recover `(complexStableSubspace A)` and `(complexUnstableSubspace A)`.
* `mulVec_mem_complexStableSubspace`, `mulVec_mem_complexUnstableSubspace`,
  `mulVec_mem_stableSubspace`, `mulVec_mem_unstableSubspace`: `A`-invariance of the
  complex and real stable and unstable subspaces.
* `stableProjection`: canonical idempotent matrix projecting onto `(stableSubspace A)` along
  `(unstableSubspace A)`, together with `isIdempotentElem_stableProjection`,
  `range_toLin'_stableProjection`, `ker_toLin'_stableProjection`,
  `commute_stableProjection`, `eq_stableProjection_of_range_of_ker`, and
  `stableProjection_eq_one_of_unstableSubspace_eq_bot`.
* `tendsto_pow_mulVec_of_mem_complexStableSubspace`,
  `tendsto_pow_mulVec_of_mem_stableSubspace`,
  `tendsto_pow_mulVec_stableProjection`: asymptotic decay `A ^ m *ᵥ x → 0` on the stable
  subspace.
* `maxGenEigenspace_complex_toLin'_one_eq_eigenspace`,
  `maxGenEigenspace_toLin'_one_eq_eigenspace`,
  `unstableSubspace_eq_eigenspace_one`, `unstableSubspace_eq_ker_one_sub`,
  `pow_mulVec_one_sub_stableProjection_of_unstableSubspace_eq`,
  `pow_mulVec_one_sub_stableProjection`: collapse of the unstable subspace to `ker (1 - A)`
  when `1` is the unique peripheral eigenvalue and is non-defective.
* `stableProjection_eq_one_sub_smul_aeval`,
  `minpoly_eq_X_sub_one_mul_divByMonic`,
  `eval_one_minpoly_divByMonic_X_sub_one_ne_zero`,
  `stableProjection_eq_one_sub_minpoly_divByMonic`,
  `stableProjection_eq_one_sub_minpoly_divByMonic_of_peripheral`: explicit polynomial and
  minimal-polynomial quotient formulas for `(stableProjection A)`.

## Source correspondence

* `AV_arxiv.tex`, Section 1 (line 128) and Theorem 1 (`\label{main_thm}`): definition of the stable
  and unstable subspaces via generalized eigenvectors for `|μ| < 1` and `|μ| ≥ 1`, and the spectral
  projection `P` onto the stable subspace along the unstable subspace (including `P = I` when the
  unstable subspace is trivial).
* `AV_arxiv.tex`, Section 4 (`\label{eigenvalues}`, lines 487–529): non-defectiveness criterion
  `ker ((M - I)^2) ⊆ ker (M - I)`, identification of the unstable subspace with `ker (I - M)`,
  stationarity `M^m (I - P) x = (I - P) x`, decay `M^m P x → 0`, and the minimal-polynomial
  formula `P = I - q(M) / q(1)` where `q(μ) = r(μ) / (μ - 1)`.
-/

@[expose] public section

namespace Papers.arxiv_2601_07113

open Matrix

section OfRealVec

variable {ι : Type*}

/-- Coordinatewise `ℝ`-linear embedding of real vectors `ι → ℝ` into complex vectors `ι → ℂ`. -/
def ofRealVec : (ι → ℝ) →ₗ[ℝ] (ι → ℂ) where
  toFun x i := (x i : ℂ)
  map_add' x y := by ext i; simp
  map_smul' c x := by ext i; simp

lemma ofRealVec_def (x : ι → ℝ) : ofRealVec x = fun i ↦ (x i : ℂ) := rfl

@[simp]
lemma ofRealVec_apply (x : ι → ℝ) (i : ι) : ofRealVec x i = (x i : ℂ) := rfl

/-- Coordinatewise complexification `ofRealVec` is injective. -/
lemma ofRealVec_injective : Function.Injective (ofRealVec (ι := ι)) := by
  intro x y h
  ext i
  exact Complex.ofReal_injective (congr_fun h i)

private lemma ofRealVec_re_add_I_smul_im (z : ι → ℂ) :
    ofRealVec (fun i ↦ (z i).re) + Complex.I • ofRealVec (fun i ↦ (z i).im) = z := by
  ext i
  simp [mul_comm Complex.I, Complex.re_add_im]

private lemma ofRealVec_re_eq_inv_two_smul_add_star (z : ι → ℂ) :
    ofRealVec (fun i ↦ (z i).re) = (2 : ℂ)⁻¹ • (z + star z) := by
  ext i
  simp only [ofRealVec_apply, Pi.smul_apply, Pi.add_apply, Pi.star_apply, RCLike.star_def,
    Complex.add_conj, smul_eq_mul]
  push_cast
  ring

private lemma ofRealVec_re_mem_of_star_closed {W : Submodule ℂ (ι → ℂ)}
    (hW : ∀ w ∈ W, star w ∈ W) {z : ι → ℂ} (hz : z ∈ W) :
    ofRealVec (fun i ↦ (z i).re) ∈ W := by
  rw [ofRealVec_re_eq_inv_two_smul_add_star]
  exact W.smul_mem _ (W.add_mem hz (hW z hz))

private lemma ofRealVec_im_mem_of_star_closed {W : Submodule ℂ (ι → ℂ)}
    (hW : ∀ w ∈ W, star w ∈ W) {z : ι → ℂ} (hz : z ∈ W) :
    ofRealVec (fun i ↦ (z i).im) ∈ W := by
  have him : (fun i ↦ (z i).im) = fun i ↦ (((-Complex.I) • z) i).re := by
    ext i
    simp [Complex.mul_re]
  rw [him]
  exact ofRealVec_re_mem_of_star_closed hW (W.smul_mem (-Complex.I) hz)

private lemma span_complex_comap_ofRealVec_of_star_closed {W : Submodule ℂ (ι → ℂ)}
    (hW : ∀ w ∈ W, star w ∈ W) :
    Submodule.span ℂ (Set.image ofRealVec ((W.restrictScalars ℝ).comap ofRealVec : Set (ι → ℝ))) =
      W := by
  refine le_antisymm (Submodule.span_le.mpr ?_) fun z hz ↦ ?_
  · rintro _ ⟨x, hx, rfl⟩
    exact hx
  · rw [← ofRealVec_re_add_I_smul_im z]
    have hre : ofRealVec (fun i ↦ (z i).re) ∈
        Submodule.span ℂ
          (Set.image ofRealVec ((W.restrictScalars ℝ).comap ofRealVec : Set (ι → ℝ))) :=
      Submodule.subset_span ⟨fun i ↦ (z i).re, ofRealVec_re_mem_of_star_closed hW hz, rfl⟩
    have him : ofRealVec (fun i ↦ (z i).im) ∈
        Submodule.span ℂ
          (Set.image ofRealVec ((W.restrictScalars ℝ).comap ofRealVec : Set (ι → ℝ))) :=
      Submodule.subset_span ⟨fun i ↦ (z i).im, ofRealVec_im_mem_of_star_closed hW hz, rfl⟩
    exact Submodule.add_mem _ hre (Submodule.smul_mem _ Complex.I him)

private lemma tendsto_choose_mul_pow_sub_of_norm_lt_one {μ : ℂ} (hμ : ‖μ‖ < 1) (j : ℕ) :
    Filter.Tendsto (fun m : ℕ ↦ (m.choose j : ℂ) * μ ^ (m - j)) Filter.atTop (nhds 0) := by
  by_cases hμ0 : μ = 0
  · subst hμ0
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (j + 1)] with m hm
    have hmj : m - j ≠ 0 := by omega
    simp [zero_pow hmj]
  · have hnorm_pos : 0 < ‖μ‖ ^ j := pow_pos (norm_pos_iff.mpr hμ0) j
    have hlim : Filter.Tendsto (fun m : ℕ ↦ (‖μ‖ ^ j)⁻¹ * ((m : ℝ) ^ j * ‖μ‖ ^ m))
        Filter.atTop (nhds 0) := by
      simpa using (tendsto_pow_const_mul_const_pow_of_lt_one j (norm_nonneg μ) hμ).const_mul
        (‖μ‖ ^ j)⁻¹
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [Filter.eventually_ge_atTop j] with m hm
    have hpow : ‖μ‖ ^ (m - j) = (‖μ‖ ^ j)⁻¹ * ‖μ‖ ^ m := by
      have hm_eq : m - j + j = m := Nat.sub_add_cancel hm
      calc
        ‖μ‖ ^ (m - j) = (‖μ‖ ^ j)⁻¹ * (‖μ‖ ^ j * ‖μ‖ ^ (m - j)) := by
          rw [inv_mul_cancel_left₀ hnorm_pos.ne']
        _ = (‖μ‖ ^ j)⁻¹ * ‖μ‖ ^ m := by rw [mul_comm (‖μ‖ ^ j), ← pow_add, hm_eq]
    have hchoose : (m.choose j : ℝ) ≤ (m : ℝ) ^ j := by
      exact_mod_cast Nat.choose_le_pow m j
    rw [norm_mul, Complex.norm_natCast, norm_pow, hpow, ← mul_assoc,
      mul_comm (m.choose j : ℝ) (‖μ‖ ^ j)⁻¹, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hchoose (pow_nonneg (norm_nonneg μ) m))
      (inv_nonneg.mpr hnorm_pos.le)

private lemma tendsto_pow_apply_of_mem_maxGenEigenspace {f : Module.End ℂ (ι → ℂ)} {μ : ℂ}
    (hμ : ‖μ‖ < 1) {z : ι → ℂ} (hz : z ∈ f.maxGenEigenspace μ) :
    Filter.Tendsto (fun m : ℕ ↦ (f ^ m) z) Filter.atTop (nhds 0) := by
  obtain ⟨k, hk⟩ := (Module.End.mem_maxGenEigenspace f μ z).mp hz
  let N : Module.End ℂ (ι → ℂ) := f - μ • 1
  have hf_eq : N + μ • (1 : Module.End ℂ (ι → ℂ)) = f := sub_add_cancel f (μ • 1)
  have hcomm : Commute N (μ • (1 : Module.End ℂ (ι → ℂ))) :=
    Commute.smul_right (Commute.one_right N) μ
  have hN_zero : ∀ j : ℕ, k ≤ j → (N ^ j) z = 0 := by
    intro j hj
    have hj_eq : j = (j - k) + k := (Nat.sub_add_cancel hj).symm
    rw [hj_eq, pow_add, mul_apply_eq_comp, hk, map_zero]
  have htrunc : ∀ m : ℕ, k ≤ m →
      (f ^ m) z = ∑ j ∈ Finset.range k, ((m.choose j : ℂ) * μ ^ (m - j)) • (N ^ j) z := by
    intro m hm
    rw [← hf_eq, hcomm.add_pow m, LinearMap.coe_sum, Finset.sum_apply]
    have hterm : ∀ j : ℕ, (N ^ j * (μ • (1 : Module.End ℂ (ι → ℂ))) ^ (m - j) * m.choose j) z =
        ((m.choose j : ℂ) * μ ^ (m - j)) • (N ^ j) z := by
      intro j
      have hcast : (m.choose j : Module.End ℂ (ι → ℂ)) = (m.choose j : ℂ) • 1 :=
        LinearMap.ext fun v ↦ by ext n; simp
      rw [hcast, smul_pow, one_pow, mul_apply_eq_comp, mul_apply_eq_comp,
        LinearMap.smul_apply, one_apply_eq_self, LinearMap.smul_apply, one_apply_eq_self,
        map_smul, map_smul, smul_smul, mul_comm]
    simp_rw [hterm]
    refine (Finset.sum_subset (Finset.range_mono (by omega : k ≤ m + 1)) ?_).symm
    intro j _ hj_not
    rw [Finset.mem_range, not_lt] at hj_not
    rw [hN_zero j hj_not, smul_zero]
  have hsum_tendsto : Filter.Tendsto
      (fun m : ℕ ↦ ∑ j ∈ Finset.range k, ((m.choose j : ℂ) * μ ^ (m - j)) • (N ^ j) z)
      Filter.atTop (nhds 0) := by
    have h0 : (0 : ι → ℂ) = ∑ _j ∈ Finset.range k, (0 : ι → ℂ) := Finset.sum_const_zero.symm
    rw [h0]
    refine tendsto_finsetSum (Finset.range k) fun j _ ↦ ?_
    simpa using (tendsto_choose_mul_pow_sub_of_norm_lt_one hμ j).smul_const ((N ^ j) z)
  refine hsum_tendsto.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop k] with m hm
  exact (htrunc m hm).symm

private lemma maxGenEigenspace_eq_eigenspace_of_ker_sq_le {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] {f : Module.End K V} {μ : K}
    (h : LinearMap.ker ((f - μ • 1) ^ 2) ≤ LinearMap.ker (f - μ • 1)) :
    f.maxGenEigenspace μ = f.eigenspace μ := by
  refine le_antisymm (fun x hx ↦ ?_) Module.End.eigenspace_le_maxGenEigenspace
  obtain ⟨k, hk⟩ := (Module.End.mem_maxGenEigenspace f μ x).mp hx
  suffices ∀ n : ℕ, LinearMap.ker ((f - μ • 1) ^ (n + 1)) ≤ LinearMap.ker (f - μ • 1) by
    rcases k with _ | n
    · simp only [pow_zero, one_apply_eq_self] at hk
      simp [hk]
    · rw [Module.End.eigenspace_def]
      exact this n hk
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    intro y hy
    have hy' : (f - μ • 1) y ∈ LinearMap.ker ((f - μ • 1) ^ (n + 1)) := by
      rw [LinearMap.mem_ker] at hy ⊢
      rwa [pow_succ, mul_apply_eq_comp] at hy
    have hy2 : y ∈ LinearMap.ker ((f - μ • 1) ^ 2) := by
      rw [LinearMap.mem_ker, sq, mul_apply_eq_comp]
      exact ih hy'
    exact h hy2

end OfRealVec

section MulVecFintype

variable {ι : Type*} [Fintype ι]

@[simp]
lemma ofRealVec_mulVec (A : Matrix ι ι ℝ) (x : ι → ℝ) :
    ofRealVec (A *ᵥ x) = (A.map Complex.ofRealHom) *ᵥ ofRealVec x := by
  ext i
  simp [mulVec, dotProduct]

private lemma star_map_ofRealHom_mulVec (A : Matrix ι ι ℝ) (z : ι → ℂ) :
    star ((A.map Complex.ofRealHom) *ᵥ z) = (A.map Complex.ofRealHom) *ᵥ star z := by
  ext i
  simp [mulVec, dotProduct]

end MulVecFintype

section SpectralDecomposition

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma pow_sub_smul_star_eq (A : Matrix ι ι ℝ) (μ : ℂ) (k : ℕ) (z : ι → ℂ) :
    (((A.map Complex.ofRealHom).toLin' - star μ • 1) ^ k) (star z) =
      star ((((A.map Complex.ofRealHom).toLin' - μ • 1) ^ k) z) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, pow_succ', mul_apply_eq_comp]
    ext i
    have hmul := congr_fun
      (star_map_ofRealHom_mulVec A ((((A.map Complex.ofRealHom).toLin' - μ • 1) ^ k) z)) i
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self, toLin'_apply,
      Pi.sub_apply, Pi.smul_apply, Pi.star_apply, star_sub, star_smul] at hmul ⊢
    rw [hmul]

private lemma star_mem_maxGenEigenspace_map_ofRealHom (A : Matrix ι ι ℝ) {μ : ℂ} {z : ι → ℂ}
    (hz : z ∈ Module.End.maxGenEigenspace (A.map Complex.ofRealHom).toLin' μ) :
    star z ∈ Module.End.maxGenEigenspace (A.map Complex.ofRealHom).toLin' (star μ) := by
  rw [Module.End.mem_maxGenEigenspace] at hz ⊢
  obtain ⟨k, hk⟩ := hz
  exact ⟨k, by rw [pow_sub_smul_star_eq, hk, star_zero]⟩

/-- The complex stable subspace of a real square matrix `A`, spanned by the complex generalized
eigenspaces of `A.map Complex.ofRealHom` for eigenvalues `μ ∈ ℂ` satisfying `‖μ‖ < 1`. -/
noncomputable def complexStableSubspace (A : Matrix ι ι ℝ) : Submodule ℂ (ι → ℂ) :=
  ⨆ (μ : ℂ) (_ : ‖μ‖ < 1), Module.End.maxGenEigenspace (A.map Complex.ofRealHom).toLin' μ

lemma complexStableSubspace_def (A : Matrix ι ι ℝ) :
    (complexStableSubspace A) =
      ⨆ (μ : ℂ) (_ : ‖μ‖ < 1), Module.End.maxGenEigenspace (A.map Complex.ofRealHom).toLin' μ :=
  rfl

/-- The complex unstable subspace of a real square matrix `A`, spanned by the complex generalized
eigenspaces of `A.map Complex.ofRealHom` for eigenvalues `μ ∈ ℂ` satisfying `1 ≤ ‖μ‖`. -/
noncomputable def complexUnstableSubspace (A : Matrix ι ι ℝ) : Submodule ℂ (ι → ℂ) :=
  ⨆ (μ : ℂ) (_ : 1 ≤ ‖μ‖), Module.End.maxGenEigenspace (A.map Complex.ofRealHom).toLin' μ

lemma complexUnstableSubspace_def (A : Matrix ι ι ℝ) :
    (complexUnstableSubspace A) =
      ⨆ (μ : ℂ) (_ : 1 ≤ ‖μ‖), Module.End.maxGenEigenspace (A.map Complex.ofRealHom).toLin' μ :=
  rfl

/-- The real stable subspace of `A : Matrix ι ι ℝ`, consisting of real vectors whose
complexifications lie in `(complexStableSubspace A)`. -/
noncomputable def stableSubspace (A : Matrix ι ι ℝ) : Submodule ℝ (ι → ℝ) :=
  ((complexStableSubspace A).restrictScalars ℝ).comap ofRealVec

lemma stableSubspace_def (A : Matrix ι ι ℝ) :
    (stableSubspace A) = ((complexStableSubspace A).restrictScalars ℝ).comap ofRealVec := rfl

@[simp]
lemma mem_stableSubspace_iff (A : Matrix ι ι ℝ) {x : ι → ℝ} :
    x ∈ (stableSubspace A) ↔ ofRealVec x ∈ (complexStableSubspace A) := Iff.rfl

/-- The real unstable subspace of `A : Matrix ι ι ℝ`, consisting of real vectors whose
complexifications lie in `(complexUnstableSubspace A)`. -/
noncomputable def unstableSubspace (A : Matrix ι ι ℝ) : Submodule ℝ (ι → ℝ) :=
  ((complexUnstableSubspace A).restrictScalars ℝ).comap ofRealVec

lemma unstableSubspace_def (A : Matrix ι ι ℝ) :
    (unstableSubspace A) = ((complexUnstableSubspace A).restrictScalars ℝ).comap ofRealVec := rfl

@[simp]
lemma mem_unstableSubspace_iff (A : Matrix ι ι ℝ) {x : ι → ℝ} :
    x ∈ (unstableSubspace A) ↔ ofRealVec x ∈ (complexUnstableSubspace A) := Iff.rfl

/-- Over `ℂ`, the stable and unstable generalized-eigenspace sums of `A` are complementary
subspaces of `ι → ℂ`. -/
theorem isCompl_complexStableSubspace_complexUnstableSubspace (A : Matrix ι ι ℝ) :
    IsCompl (complexStableSubspace A) (complexUnstableSubspace A) := by
  let f : Module.End ℂ (ι → ℂ) := (A.map Complex.ofRealHom).toLin'
  constructor
  · have hdisj_set : Disjoint {μ : ℂ | ‖μ‖ < 1} {μ : ℂ | 1 ≤ ‖μ‖} :=
      Set.disjoint_left.mpr fun μ (hlt : ‖μ‖ < 1) (hge : 1 ≤ ‖μ‖) ↦ not_le_of_gt hlt hge
    have hdisj := f.independent_maxGenEigenspace.disjoint_biSup_biSup hdisj_set
    simp only [Set.mem_ofPred_eq] at hdisj
    exact hdisj
  · rw [codisjoint_iff]
    have hsplit := iSup_split (fun μ : ℂ ↦ f.maxGenEigenspace μ) (fun μ : ℂ ↦ ‖μ‖ < 1)
    simp only [not_lt] at hsplit
    rw [complexStableSubspace, complexUnstableSubspace, ← hsplit]
    exact f.iSup_maxGenEigenspace_eq_top

private lemma star_mem_biSup_norm_maxGenEigenspace (A : Matrix ι ι ℝ) (P : ℝ → Prop) {z : ι → ℂ}
    (hz : z ∈ ⨆ (μ : ℂ) (_ : P ‖μ‖),
      Module.End.maxGenEigenspace (A.map Complex.ofRealHom).toLin' μ) :
    star z ∈ ⨆ (μ : ℂ) (_ : P ‖μ‖),
      Module.End.maxGenEigenspace (A.map Complex.ofRealHom).toLin' μ := by
  induction hz using Submodule.iSup_induction' with
  | mem μ w hw =>
    induction hw using Submodule.iSup_induction' with
    | mem hμ u hu =>
      have hμ' : P ‖star μ‖ := by rwa [norm_star]
      exact Submodule.mem_iSup_of_mem (star μ)
        (Submodule.mem_iSup_of_mem hμ' (star_mem_maxGenEigenspace_map_ofRealHom A hu))
    | zero => simp
    | add u v _ _ hu hv =>
      rw [star_add]
      exact add_mem hu hv
  | zero => simp
  | add u v _ _ hu hv =>
    rw [star_add]
    exact add_mem hu hv

/-- Coordinatewise complex conjugation preserves `(complexStableSubspace A)`. -/
theorem star_mem_complexStableSubspace (A : Matrix ι ι ℝ) {z : ι → ℂ}
    (hz : z ∈ complexStableSubspace A) : star z ∈ (complexStableSubspace A) :=
  star_mem_biSup_norm_maxGenEigenspace A (· < 1) hz

/-- Coordinatewise complex conjugation preserves `(complexUnstableSubspace A)`. -/
theorem star_mem_complexUnstableSubspace (A : Matrix ι ι ℝ) {z : ι → ℂ}
    (hz : z ∈ complexUnstableSubspace A) : star z ∈ (complexUnstableSubspace A) :=
  star_mem_biSup_norm_maxGenEigenspace A (1 ≤ ·) hz

/-- The real stable and unstable subspaces of any real square matrix `A` form a direct-sum
complement pair in `ι → ℝ`. -/
theorem isCompl_stableSubspace_unstableSubspace (A : Matrix ι ι ℝ) :
    IsCompl (stableSubspace A) (unstableSubspace A) := by
  have hC := (isCompl_complexStableSubspace_complexUnstableSubspace A)
  constructor
  · rw [disjoint_iff_inf_le]
    intro x ⟨hxS, hxU⟩
    have hx0 : ofRealVec x ∈ (complexStableSubspace A) ⊓ (complexUnstableSubspace A) := ⟨hxS, hxU⟩
    rw [hC.disjoint.eq_bot, Submodule.mem_bot] at hx0
    simpa using ofRealVec_injective (hx0.trans (map_zero ofRealVec).symm)
  · rw [codisjoint_iff_le_sup]
    intro x _
    have htop : ofRealVec x ∈ (complexStableSubspace A) ⊔ (complexUnstableSubspace A) := by
      rw [hC.sup_eq_top]
      exact Submodule.mem_top
    obtain ⟨z₁, hz₁, z₂, hz₂, hz⟩ := Submodule.mem_sup.mp htop
    have hx_eq : (fun i ↦ (z₁ i).re) + (fun i ↦ (z₂ i).re) = x := by
      ext i
      have hi := congr_arg Complex.re (congr_fun hz i)
      simpa using hi
    exact Submodule.mem_sup.mpr
      ⟨fun i ↦ (z₁ i).re,
        ofRealVec_re_mem_of_star_closed (fun _ hw ↦ star_mem_complexStableSubspace A hw) hz₁,
        fun i ↦ (z₂ i).re,
        ofRealVec_re_mem_of_star_closed (fun _ hw ↦ star_mem_complexUnstableSubspace A hw) hz₂,
        hx_eq⟩

/-- The `ℂ`-span of the embedded real stable subspace equals `(complexStableSubspace A)`. -/
theorem span_complex_stableSubspace (A : Matrix ι ι ℝ) :
    Submodule.span ℂ (Set.image ofRealVec (stableSubspace A : Set (ι → ℝ))) =
      (complexStableSubspace A) :=
  span_complex_comap_ofRealVec_of_star_closed fun _ hw ↦ star_mem_complexStableSubspace A hw

/-- The `ℂ`-span of the embedded real unstable subspace equals `(complexUnstableSubspace A)`. -/
theorem span_complex_unstableSubspace (A : Matrix ι ι ℝ) :
    Submodule.span ℂ (Set.image ofRealVec (unstableSubspace A : Set (ι → ℝ))) =
      (complexUnstableSubspace A) :=
  span_complex_comap_ofRealVec_of_star_closed fun _ hw ↦ star_mem_complexUnstableSubspace A hw

private lemma mulVec_mem_biSup_norm_maxGenEigenspace (A : Matrix ι ι ℝ) (P : ℝ → Prop) {z : ι → ℂ}
    (hz : z ∈ ⨆ (μ : ℂ) (_ : P ‖μ‖),
      Module.End.maxGenEigenspace (A.map Complex.ofRealHom).toLin' μ) :
    (A.map Complex.ofRealHom) *ᵥ z ∈ ⨆ (μ : ℂ) (_ : P ‖μ‖),
      Module.End.maxGenEigenspace (A.map Complex.ofRealHom).toLin' μ := by
  let f : Module.End ℂ (ι → ℂ) := (A.map Complex.ofRealHom).toLin'
  change f z ∈ _
  induction hz using Submodule.iSup_induction' with
  | mem μ w hw =>
    induction hw using Submodule.iSup_induction' with
    | mem hμ u hu =>
      exact Submodule.mem_iSup_of_mem μ (Submodule.mem_iSup_of_mem hμ
        (f.mapsTo_maxGenEigenspace_of_comm (Commute.refl f) μ hu))
    | zero => simp
    | add u v _ _ hu hv =>
      rw [map_add]
      exact add_mem hu hv
  | zero => simp
  | add u v _ _ hu hv =>
    rw [map_add]
    exact add_mem hu hv

/-- `(complexStableSubspace A)` is invariant under multiplication by `A.map Complex.ofRealHom`. -/
theorem mulVec_mem_complexStableSubspace (A : Matrix ι ι ℝ) {z : ι → ℂ}
    (hz : z ∈ complexStableSubspace A) :
    (A.map Complex.ofRealHom) *ᵥ z ∈ (complexStableSubspace A) :=
  mulVec_mem_biSup_norm_maxGenEigenspace A (· < 1) hz

/-- `(complexUnstableSubspace A)` is invariant under multiplication by `A.map Complex.ofRealHom`. -/
theorem mulVec_mem_complexUnstableSubspace (A : Matrix ι ι ℝ) {z : ι → ℂ}
    (hz : z ∈ complexUnstableSubspace A) :
    (A.map Complex.ofRealHom) *ᵥ z ∈ (complexUnstableSubspace A) :=
  mulVec_mem_biSup_norm_maxGenEigenspace A (1 ≤ ·) hz

/-- The real stable subspace of `A` is invariant under matrix-vector multiplication by `A`. -/
theorem mulVec_mem_stableSubspace (A : Matrix ι ι ℝ) {x : ι → ℝ} (hx : x ∈ stableSubspace A) :
    A *ᵥ x ∈ (stableSubspace A) := by
  rw [mem_stableSubspace_iff, ofRealVec_mulVec]
  exact (mulVec_mem_complexStableSubspace A) hx

/-- The real unstable subspace of `A` is invariant under matrix-vector multiplication by `A`. -/
theorem mulVec_mem_unstableSubspace (A : Matrix ι ι ℝ) {x : ι → ℝ} (hx : x ∈ unstableSubspace A) :
    A *ᵥ x ∈ (unstableSubspace A) := by
  rw [mem_unstableSubspace_iff, ofRealVec_mulVec]
  exact (mulVec_mem_complexUnstableSubspace A) hx

/-! ### Canonical Spectral Projection onto the Stable Subspace -/

/-- The canonical real matrix projecting onto `stableSubspace A` along `unstableSubspace A`. -/
noncomputable def stableProjection (A : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  ((stableSubspace A).projection (unstableSubspace A)
    (isCompl_stableSubspace_unstableSubspace A)).toMatrix'

lemma stableProjection_def (A : Matrix ι ι ℝ) :
    (stableProjection A) =
      ((stableSubspace A).projection (unstableSubspace A)
        (isCompl_stableSubspace_unstableSubspace A)).toMatrix' :=
  rfl

@[simp]
lemma toLin'_stableProjection (A : Matrix ι ι ℝ) :
    (stableProjection A).toLin' =
      (stableSubspace A).projection (unstableSubspace A)
        (isCompl_stableSubspace_unstableSubspace A) :=
  toLin'_toMatrix' _

/-- `stableProjection A` is an idempotent matrix (`P * P = P`). -/
theorem isIdempotentElem_stableProjection (A : Matrix ι ι ℝ) :
    IsIdempotentElem (stableProjection A) := by
  rw [IsIdempotentElem, stableProjection, ← LinearMap.toMatrix'_mul]
  exact congr_arg LinearMap.toMatrix'
    (Submodule.isIdempotentElem_projection (isCompl_stableSubspace_unstableSubspace A)).eq

/-- The range of `stableProjection A` as a linear endomorphism of `ι → ℝ` is
`stableSubspace A`. -/
theorem range_toLin'_stableProjection (A : Matrix ι ι ℝ) :
    LinearMap.range (stableProjection A).toLin' = (stableSubspace A) := by
  rw [toLin'_stableProjection, Submodule.range_projection]

/-- The kernel of `stableProjection A` as a linear endomorphism of `ι → ℝ` is
`unstableSubspace A`. -/
theorem ker_toLin'_stableProjection (A : Matrix ι ι ℝ) :
    LinearMap.ker (stableProjection A).toLin' = (unstableSubspace A) := by
  rw [toLin'_stableProjection, Submodule.ker_projection]

/-- Applying `stableProjection A` sends every vector in `ι → ℝ` into `stableSubspace A`. -/
lemma stableProjection_mulVec_mem (A : Matrix ι ι ℝ) (x : ι → ℝ) :
    (stableProjection A) *ᵥ x ∈ (stableSubspace A) := by
  rw [← toLin'_apply, toLin'_stableProjection]
  exact Submodule.projection_apply_mem _ x

/-- Applying `1 - stableProjection A` sends every vector in `ι → ℝ` into `unstableSubspace A`. -/
lemma one_sub_stableProjection_mulVec_mem (A : Matrix ι ι ℝ) (x : ι → ℝ) :
    (1 - stableProjection A) *ᵥ x ∈ (unstableSubspace A) := by
  have hsub : (1 - stableProjection A) *ᵥ x =
      x - (stableSubspace A).projection (unstableSubspace A)
        (isCompl_stableSubspace_unstableSubspace A) x := by
    rw [sub_mulVec, one_mulVec, ← toLin'_apply, toLin'_stableProjection]
  rw [hsub]
  exact Submodule.sub_projection_mem _ x

/-- `(stableProjection A)` acts as the identity on `(stableSubspace A)`. -/
lemma stableProjection_mulVec_of_mem_stableSubspace (A : Matrix ι ι ℝ) {x : ι → ℝ}
    (hx : x ∈ stableSubspace A) : (stableProjection A) *ᵥ x = x := by
  rw [← toLin'_apply, toLin'_stableProjection]
  exact Submodule.projection_apply_of_mem_left _ hx

/-- `(stableProjection A)` vanishes on `(unstableSubspace A)`. -/
lemma stableProjection_mulVec_of_mem_unstableSubspace (A : Matrix ι ι ℝ) {x : ι → ℝ}
    (hx : x ∈ unstableSubspace A) : (stableProjection A) *ᵥ x = 0 := by
  rw [← toLin'_apply, toLin'_stableProjection]
  exact Submodule.projection_apply_of_mem_right _ hx

/-- Any real square matrix `A` commutes with its canonical spectral projection
`(stableProjection A)`. -/
theorem commute_stableProjection (A : Matrix ι ι ℝ) : Commute A (stableProjection A) := by
  refine toLin'.injective (LinearMap.ext fun x ↦ ?_)
  let u := (stableProjection A) *ᵥ x
  let v := (1 - stableProjection A) *ᵥ x
  have hdecomp : u + v = x := by simp [u, v, sub_mulVec]
  have hu : u ∈ (stableSubspace A) := (stableProjection_mulVec_mem A) x
  have hv : v ∈ (unstableSubspace A) := (one_sub_stableProjection_mulVec_mem A) x
  simp only [toLin'_mul, LinearMap.comp_apply, toLin'_apply]
  calc
    A *ᵥ (stableProjection A *ᵥ x) = A *ᵥ (stableProjection A *ᵥ (u + v)) := by rw [hdecomp]
    _ = A *ᵥ u := by
      rw [mulVec_add, (stableProjection_mulVec_of_mem_stableSubspace A) hu,
        (stableProjection_mulVec_of_mem_unstableSubspace A) hv, add_zero]
    _ = (stableProjection A) *ᵥ (A *ᵥ u) + (stableProjection A) *ᵥ (A *ᵥ v) := by
      rw [(stableProjection_mulVec_of_mem_stableSubspace A) (mulVec_mem_stableSubspace A hu),
        (stableProjection_mulVec_of_mem_unstableSubspace A) (mulVec_mem_unstableSubspace A hv),
        add_zero]
    _ = (stableProjection A) *ᵥ (A *ᵥ x) := by
      rw [← mulVec_add, ← mulVec_add, hdecomp]

/-- Any idempotent real matrix whose image is `(stableSubspace A)` and whose kernel is
`(unstableSubspace A)` coincides with `(stableProjection A)`. -/
theorem eq_stableProjection_of_range_of_ker {A P : Matrix ι ι ℝ} (hP : IsIdempotentElem P)
    (hr : LinearMap.range P.toLin' = stableSubspace A)
    (hk : LinearMap.ker P.toLin' = unstableSubspace A) :
    P = (stableProjection A) := by
  refine toLin'.injective (LinearMap.ext fun x ↦ ?_)
  have hdecomp : (stableProjection A) *ᵥ x + (1 - stableProjection A) *ᵥ x = x := by
    simp [sub_mulVec]
  simp only [toLin'_apply]
  conv_lhs => rw [← hdecomp]
  conv_rhs => rw [← hdecomp]
  have hu : (stableProjection A) *ᵥ x ∈ LinearMap.range P.toLin' :=
    hr.symm ▸ (stableProjection_mulVec_mem A) x
  obtain ⟨w, hw⟩ := hu
  have hPu : P *ᵥ (stableProjection A *ᵥ x) = (stableProjection A) *ᵥ x := by
    rw [← hw, toLin'_apply, mulVec_mulVec, hP.eq]
  have hv : (1 - stableProjection A) *ᵥ x ∈ LinearMap.ker P.toLin' :=
    hk.symm ▸ (one_sub_stableProjection_mulVec_mem A) x
  have hPv : P *ᵥ ((1 - stableProjection A) *ᵥ x) = 0 := LinearMap.mem_ker.mp hv
  rw [mulVec_add, mulVec_add, hPu, hPv,
    (stableProjection_mulVec_of_mem_stableSubspace A) (stableProjection_mulVec_mem A x),
    (stableProjection_mulVec_of_mem_unstableSubspace A) (one_sub_stableProjection_mulVec_mem A x)]

/-- When `(unstableSubspace A)` is trivial, `(stableProjection A)` is the identity matrix. -/
theorem stableProjection_eq_one_of_unstableSubspace_eq_bot {A : Matrix ι ι ℝ}
    (h : (unstableSubspace A) = ⊥) : (stableProjection A) = 1 := by
  symm
  refine eq_stableProjection_of_range_of_ker IsIdempotentElem.one ?_ ?_
  · have htop := (isCompl_stableSubspace_unstableSubspace A).sup_eq_top
    rw [h, sup_bot_eq] at htop
    rw [toLin'_one, LinearMap.range_id, htop]
  · rw [toLin'_one, LinearMap.ker_id, h]

/-! ### Asymptotic Convergence on the Stable Subspace -/

private lemma toLin'_pow_apply {R : Type*} [CommSemiring R] (M : Matrix ι ι R) (m : ℕ)
    (v : ι → R) : (M.toLin' ^ m) v = (M ^ m) *ᵥ v := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, pow_succ', ← mulVec_mulVec, toLin'_apply]

/-- For every vector `z` in `(complexStableSubspace A)`, the matrix powers
`((A.map Complex.ofRealHom) ^ m) *ᵥ z` converge to `0` as `m → ∞`. -/
theorem tendsto_pow_mulVec_of_mem_complexStableSubspace (A : Matrix ι ι ℝ) {z : ι → ℂ}
    (hz : z ∈ complexStableSubspace A) :
    Filter.Tendsto (fun m : ℕ ↦ ((A.map Complex.ofRealHom) ^ m) *ᵥ z) Filter.atTop (nhds 0) := by
  simp_rw [← toLin'_pow_apply (A.map Complex.ofRealHom)]
  induction hz using Submodule.iSup_induction' with
  | mem μ w hw =>
    induction hw using Submodule.iSup_induction' with
    | mem hμ u hu => exact tendsto_pow_apply_of_mem_maxGenEigenspace hμ hu
    | zero => simp
    | add u v _ _ hu hv =>
      simpa [map_add] using hu.add hv
  | zero => simp
  | add u v _ _ hu hv =>
    simpa [map_add] using hu.add hv

/-- For every real vector `x` in `(stableSubspace A)`, the iterates `(A ^ m) *ᵥ x` converge to `0`
as `m → ∞`. -/
theorem tendsto_pow_mulVec_of_mem_stableSubspace (A : Matrix ι ι ℝ) {x : ι → ℝ}
    (hx : x ∈ stableSubspace A) :
    Filter.Tendsto (fun m : ℕ ↦ (A ^ m) *ᵥ x) Filter.atTop (nhds 0) := by
  have hC := (tendsto_pow_mulVec_of_mem_complexStableSubspace A) hx
  rw [tendsto_pi_nhds] at hC ⊢
  intro i
  have hi := (Complex.continuous_re.tendsto 0).comp (hC i)
  refine hi.congr fun m ↦ ?_
  have hpow : (A ^ m).map Complex.ofRealHom = (A.map Complex.ofRealHom) ^ m :=
    (Complex.ofRealHom.mapMatrix : Matrix ι ι ℝ →+* Matrix ι ι ℂ).map_pow A m
  have hvec := congr_fun (ofRealVec_mulVec (A ^ m) x) i
  rw [hpow, ofRealVec_apply] at hvec
  simpa using congr_arg Complex.re hvec.symm

/-- For every vector `x : ι → ℝ`, the iterates `(A ^ m) *ᵥ (stableProjection A *ᵥ x)` converge to
`0` as `m → ∞`. -/
theorem tendsto_pow_mulVec_stableProjection (A : Matrix ι ι ℝ) (x : ι → ℝ) :
    Filter.Tendsto (fun m : ℕ ↦ (A ^ m) *ᵥ (stableProjection A *ᵥ x)) Filter.atTop (nhds 0) :=
  (tendsto_pow_mulVec_of_mem_stableSubspace A) (stableProjection_mulVec_mem A x)

/-! ### Non-Defective Peripheral Eigenvalue `1` and Minimal-Polynomial Formula -/

private lemma mem_ker_map_ofRealHom_iff (B : Matrix ι ι ℝ) (z : ι → ℂ) :
    z ∈ LinearMap.ker (B.map Complex.ofRealHom).toLin' ↔
      (fun i ↦ (z i).re) ∈ LinearMap.ker B.toLin' ∧
        (fun i ↦ (z i).im) ∈ LinearMap.ker B.toLin' := by
  have hz_eq : (B.map Complex.ofRealHom) *ᵥ z =
      ofRealVec (B *ᵥ fun i ↦ (z i).re) + Complex.I • ofRealVec (B *ᵥ fun i ↦ (z i).im) := by
    conv_lhs => rw [← ofRealVec_re_add_I_smul_im z]
    rw [mulVec_add, mulVec_smul, ← ofRealVec_mulVec, ← ofRealVec_mulVec]
  rw [LinearMap.mem_ker, LinearMap.mem_ker, LinearMap.mem_ker, toLin'_apply, toLin'_apply,
    toLin'_apply, hz_eq]
  constructor
  · intro h0
    constructor <;> ext i <;> rw [Pi.zero_apply]
    · have hi := congr_arg Complex.re (congr_fun h0 i)
      simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, ofRealVec_apply, smul_eq_mul,
        Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_im, Complex.zero_re] at hi
      linarith
    · have hi := congr_arg Complex.im (congr_fun h0 i)
      simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, ofRealVec_apply, smul_eq_mul,
        Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.zero_im] at hi
      linarith
  · rintro ⟨hre, him⟩
    simp [hre, him]

/-- If `ker ((A - 1).toLin' ^ 2) ≤ ker (A - 1).toLin'`, then the real maximal generalized
eigenspace of `A` at `1` equals its `1`-eigenspace. -/
theorem maxGenEigenspace_toLin'_one_eq_eigenspace (A : Matrix ι ι ℝ)
    (h_nondef : LinearMap.ker ((A - 1).toLin' ^ 2) ≤ LinearMap.ker (A - 1).toLin') :
    Module.End.maxGenEigenspace A.toLin' 1 = Module.End.eigenspace A.toLin' 1 := by
  apply maxGenEigenspace_eq_eigenspace_of_ker_sq_le
  have hsub : A.toLin' - (1 : ℝ) • (1 : Module.End ℝ (ι → ℝ)) = (A - 1).toLin' :=
    LinearMap.ext fun x ↦ by simp
  rwa [hsub]

/-- If `ker ((A - 1).toLin' ^ 2) ≤ ker (A - 1).toLin'`, then the complex maximal generalized
eigenspace of `A.map Complex.ofRealHom` at `1` equals its complex `1`-eigenspace. -/
theorem maxGenEigenspace_complex_toLin'_one_eq_eigenspace (A : Matrix ι ι ℝ)
    (h_nondef : LinearMap.ker ((A - 1).toLin' ^ 2) ≤ LinearMap.ker (A - 1).toLin') :
    Module.End.maxGenEigenspace (A.map Complex.ofRealHom).toLin' 1 =
      Module.End.eigenspace (A.map Complex.ofRealHom).toLin' 1 := by
  apply maxGenEigenspace_eq_eigenspace_of_ker_sq_le
  have hsub : (A.map Complex.ofRealHom).toLin' - (1 : ℂ) • (1 : Module.End ℂ (ι → ℂ)) =
      ((A - 1).map Complex.ofRealHom).toLin' :=
    LinearMap.ext fun z ↦ by
      have hmap : (A - 1).map Complex.ofRealHom = A.map Complex.ofRealHom - 1 := by
        ext r s
        by_cases hrs : r = s <;> simp [hrs]
      simp [hmap]
  have hsq : (((A - 1).map Complex.ofRealHom).toLin' ^ 2) =
      (((A - 1) ^ 2).map Complex.ofRealHom).toLin' :=
    LinearMap.ext fun z ↦ by
      rw [toLin'_pow_apply, toLin'_apply]
      have hpow : ((A - 1) ^ 2).map Complex.ofRealHom = ((A - 1).map Complex.ofRealHom) ^ 2 :=
        (Complex.ofRealHom.mapMatrix : Matrix ι ι ℝ →+* Matrix ι ι ℂ).map_pow (A - 1) 2
      rw [hpow]
  have hsq_real : ((A - 1) ^ 2).toLin' = (A - 1).toLin' ^ 2 :=
    LinearMap.ext fun x ↦ by rw [toLin'_pow_apply, toLin'_apply]
  rw [hsub, hsq]
  intro z hz
  rw [mem_ker_map_ofRealHom_iff, hsq_real] at hz
  rw [mem_ker_map_ofRealHom_iff]
  exact ⟨h_nondef hz.1, h_nondef hz.2⟩

/-- If every complex eigenvalue `μ` of `A` satisfies `‖μ‖ ≤ 1`, the only possible eigenvalue of
modulus `1` is `1`, and `1` is non-defective, then `(unstableSubspace A)` equals the `1`-eigenspace
of `A.toLin'`. -/
theorem unstableSubspace_eq_eigenspace_one (A : Matrix ι ι ℝ)
    (h_le : ∀ μ : ℂ, Module.End.HasEigenvalue (A.map Complex.ofRealHom).toLin' μ → ‖μ‖ ≤ 1)
    (h_one : ∀ μ : ℂ, Module.End.HasEigenvalue (A.map Complex.ofRealHom).toLin' μ →
      ‖μ‖ = 1 → μ = 1)
    (h_nondef : LinearMap.ker ((A - 1).toLin' ^ 2) ≤ LinearMap.ker (A - 1).toLin') :
    (unstableSubspace A) = Module.End.eigenspace A.toLin' 1 := by
  let f : Module.End ℂ (ι → ℂ) := (A.map Complex.ofRealHom).toLin'
  have hC : (complexUnstableSubspace A) = f.eigenspace 1 := by
    refine le_antisymm ?_ ?_
    · refine iSup₂_le fun μ hμ_ge ↦ ?_
      by_cases hbot : f.maxGenEigenspace μ = ⊥
      · rw [hbot]
        exact bot_le
      · have heig : f.HasEigenvalue μ :=
          Module.End.HasUnifEigenvalue.lt zero_lt_one hbot
        have hμ1 : μ = 1 := h_one μ heig (le_antisymm (h_le μ heig) hμ_ge)
        rw [hμ1, (maxGenEigenspace_complex_toLin'_one_eq_eigenspace A) h_nondef]
    · have hnorm1 : (1 : ℝ) ≤ ‖(1 : ℂ)‖ := by simp
      exact Module.End.eigenspace_le_maxGenEigenspace.trans
        (le_iSup₂_of_le (f := fun (μ : ℂ) (_ : 1 ≤ ‖μ‖) ↦ f.maxGenEigenspace μ)
          (1 : ℂ) hnorm1 le_rfl)
  ext x
  rw [mem_unstableSubspace_iff, hC, Module.End.mem_eigenspace_iff, Module.End.mem_eigenspace_iff,
    one_smul, one_smul, toLin'_apply, ← ofRealVec_mulVec, ofRealVec_injective.eq_iff, toLin'_apply]

/-- Under the peripheral spectral hypotheses `‖μ‖ ≤ 1`, `‖μ‖ = 1 → μ = 1`, and non-defectiveness
at `1`, `(unstableSubspace A)` coincides with `LinearMap.ker (1 - A).toLin'`. -/
theorem unstableSubspace_eq_ker_one_sub (A : Matrix ι ι ℝ)
    (h_le : ∀ μ : ℂ, Module.End.HasEigenvalue (A.map Complex.ofRealHom).toLin' μ → ‖μ‖ ≤ 1)
    (h_one : ∀ μ : ℂ, Module.End.HasEigenvalue (A.map Complex.ofRealHom).toLin' μ →
      ‖μ‖ = 1 → μ = 1)
    (h_nondef : LinearMap.ker ((A - 1).toLin' ^ 2) ≤ LinearMap.ker (A - 1).toLin') :
    (unstableSubspace A) = LinearMap.ker (1 - A).toLin' := by
  rw [(unstableSubspace_eq_eigenspace_one A) h_le h_one h_nondef]
  ext x
  rw [Module.End.mem_eigenspace_iff, LinearMap.mem_ker, toLin'_apply, toLin'_apply, sub_mulVec,
    one_mulVec, one_smul, sub_eq_zero, eq_comm]

/-- Whenever `(unstableSubspace A)` equals the `1`-eigenspace of `A`, every matrix power `A ^ m`
fixes `(1 - stableProjection A) *ᵥ x`. -/
theorem pow_mulVec_one_sub_stableProjection_of_unstableSubspace_eq (A : Matrix ι ι ℝ)
    (h_unst : (unstableSubspace A) = Module.End.eigenspace A.toLin' 1) (x : ι → ℝ) (m : ℕ) :
    (A ^ m) *ᵥ ((1 - stableProjection A) *ᵥ x) = (1 - stableProjection A) *ᵥ x := by
  have hy : (1 - stableProjection A) *ᵥ x ∈ Module.End.eigenspace A.toLin' 1 :=
    h_unst ▸ (one_sub_stableProjection_mulVec_mem A) x
  have hfix : A *ᵥ ((1 - stableProjection A) *ᵥ x) = (1 - stableProjection A) *ᵥ x := by
    simpa [Module.End.mem_eigenspace_iff] using hy
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ', ← mulVec_mulVec, ih, hfix]

/-- Under the peripheral spectral hypotheses `‖μ‖ ≤ 1`, `‖μ‖ = 1 → μ = 1`, and non-defectiveness
at `1`, every matrix power `A ^ m` fixes `(1 - stableProjection A) *ᵥ x`. -/
theorem pow_mulVec_one_sub_stableProjection (A : Matrix ι ι ℝ)
    (h_le : ∀ μ : ℂ, Module.End.HasEigenvalue (A.map Complex.ofRealHom).toLin' μ → ‖μ‖ ≤ 1)
    (h_one : ∀ μ : ℂ, Module.End.HasEigenvalue (A.map Complex.ofRealHom).toLin' μ →
      ‖μ‖ = 1 → μ = 1)
    (h_nondef : LinearMap.ker ((A - 1).toLin' ^ 2) ≤ LinearMap.ker (A - 1).toLin')
    (x : ι → ℝ) (m : ℕ) :
    (A ^ m) *ᵥ ((1 - stableProjection A) *ᵥ x) = (1 - stableProjection A) *ᵥ x :=
  (pow_mulVec_one_sub_stableProjection_of_unstableSubspace_eq A)
    (unstableSubspace_eq_eigenspace_one A h_le h_one h_nondef) x m

private lemma aeval_mulVec_mem_stableSubspace (A : Matrix ι ι ℝ) (q : Polynomial ℝ) {x : ι → ℝ}
    (hx : x ∈ stableSubspace A) : (Polynomial.aeval A q) *ᵥ x ∈ (stableSubspace A) := by
  induction q using Polynomial.induction_on' with
  | add p r hp hr =>
    rw [map_add, add_mulVec]
    exact (stableSubspace A).add_mem hp hr
  | monomial n c =>
    rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      smul_mulVec]
    refine (stableSubspace A).smul_mem c ?_
    induction n with
    | zero => simpa using hx
    | succ n ih =>
      rw [pow_succ', ← mulVec_mulVec]
      exact (mulVec_mem_stableSubspace A) ih

private lemma aeval_mulVec_of_mulVec_eq_self (A : Matrix ι ι ℝ) (q : Polynomial ℝ) {x : ι → ℝ}
    (hx : A *ᵥ x = x) : (Polynomial.aeval A q) *ᵥ x = Polynomial.eval 1 q • x := by
  induction q using Polynomial.induction_on' with
  | add p r hp hr =>
    rw [map_add, add_mulVec, hp, hr, Polynomial.eval_add, add_smul]
  | monomial n c =>
    have hpow : (A ^ n) *ᵥ x = x := by
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ', ← mulVec_mulVec, ih, hx]
    rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      smul_mulVec, hpow, Polynomial.eval_monomial, one_pow, mul_one]

/-- When `(unstableSubspace A) = Module.End.eigenspace A.toLin' 1`, any polynomial `q` satisfying
`(A - 1) * q(A) = 0` and `q(1) ≠ 0` yields the explicit projection formula
`(stableProjection A) = 1 - q(1)⁻¹ • q(A)`. -/
theorem stableProjection_eq_one_sub_smul_aeval (A : Matrix ι ι ℝ)
    (h_unst : (unstableSubspace A) = Module.End.eigenspace A.toLin' 1) {q : Polynomial ℝ}
    (hq_ann : (A - 1) * Polynomial.aeval A q = 0) (hq_eval : Polynomial.eval 1 q ≠ 0) :
    (stableProjection A) = 1 - (Polynomial.eval 1 q)⁻¹ • Polynomial.aeval A q := by
  refine toLin'.injective (LinearMap.ext fun x ↦ ?_)
  have hdecomp : (stableProjection A) *ᵥ x + (1 - stableProjection A) *ᵥ x = x := by
    simp [sub_mulVec]
  let u := (stableProjection A) *ᵥ x
  let v := (1 - stableProjection A) *ᵥ x
  have hu : u ∈ (stableSubspace A) := (stableProjection_mulVec_mem A) x
  have hv : v ∈ (unstableSubspace A) := (one_sub_stableProjection_mulVec_mem A) x
  have hqu_unst : (Polynomial.aeval A q) *ᵥ u ∈ (unstableSubspace A) := by
    rw [h_unst, Module.End.mem_eigenspace_iff, one_smul, toLin'_apply, ← sub_eq_zero]
    have hann_u : ((A - 1) * Polynomial.aeval A q) *ᵥ u = 0 := by rw [hq_ann, zero_mulVec]
    rwa [sub_mul, one_mul, sub_mulVec, ← mulVec_mulVec] at hann_u
  have hqu_zero : (Polynomial.aeval A q) *ᵥ u = 0 := by
    have hboth : (Polynomial.aeval A q) *ᵥ u ∈ (stableSubspace A) ⊓ (unstableSubspace A) :=
      ⟨aeval_mulVec_mem_stableSubspace A q hu, hqu_unst⟩
    rwa [(isCompl_stableSubspace_unstableSubspace A).disjoint.eq_bot, Submodule.mem_bot] at hboth
  have hv_eig : v ∈ Module.End.eigenspace A.toLin' 1 := h_unst ▸ hv
  have hv_fix : A *ᵥ v = v := by
    simpa [Module.End.mem_eigenspace_iff] using hv_eig
  have hqv : (Polynomial.aeval A q) *ᵥ v = Polynomial.eval 1 q • v :=
    aeval_mulVec_of_mulVec_eq_self A q hv_fix
  simp only [toLin'_apply]
  conv_lhs => rw [← hdecomp]
  conv_rhs => rw [← hdecomp]
  change (stableProjection A) *ᵥ (u + v) =
    (1 - (Polynomial.eval 1 q)⁻¹ • Polynomial.aeval A q) *ᵥ (u + v)
  rw [mulVec_add, (stableProjection_mulVec_of_mem_stableSubspace A) hu,
    (stableProjection_mulVec_of_mem_unstableSubspace A) hv, add_zero,
    sub_mulVec, one_mulVec, smul_mulVec, mulVec_add, hqu_zero, hqv, zero_add,
    inv_smul_smul₀ hq_eval, add_sub_cancel_right]

/-- If `1` is an eigenvalue of `A`, then `minpoly ℝ A` factors exactly as
`(Polynomial.X - 1) * (minpoly ℝ A /ₘ (Polynomial.X - 1))`. -/
theorem minpoly_eq_X_sub_one_mul_divByMonic (A : Matrix ι ι ℝ)
    (h_eig : Module.End.HasEigenvalue A.toLin' 1) :
    minpoly ℝ A = (Polynomial.X - 1) * (minpoly ℝ A /ₘ (Polynomial.X - 1)) := by
  have hroot : (minpoly ℝ A).IsRoot 1 := by
    rw [← minpoly_toLin' A]
    exact Module.End.isRoot_of_hasEigenvalue h_eig
  have hC1 : (1 : Polynomial ℝ) = Polynomial.C 1 := (map_one Polynomial.C).symm
  rw [hC1]
  exact ((Polynomial.mul_divByMonic_eq_iff_isRoot).mpr hroot).symm

/-- If `1` is a non-defective eigenvalue of `A`, then the quotient polynomial
`q := minpoly ℝ A /ₘ (Polynomial.X - 1)` satisfies `q(1) ≠ 0`. -/
theorem eval_one_minpoly_divByMonic_X_sub_one_ne_zero (A : Matrix ι ι ℝ)
    (h_eig : Module.End.HasEigenvalue A.toLin' 1)
    (h_nondef : LinearMap.ker ((A - 1).toLin' ^ 2) ≤ LinearMap.ker (A - 1).toLin') :
    Polynomial.eval 1 (minpoly ℝ A /ₘ (Polynomial.X - 1)) ≠ 0 := by
  let q := minpoly ℝ A /ₘ (Polynomial.X - 1)
  have hfac : minpoly ℝ A = (Polynomial.X - 1) * q :=
    (minpoly_eq_X_sub_one_mul_divByMonic A) h_eig
  intro hq0
  have hq_root : q.IsRoot 1 := hq0
  obtain ⟨r, hr⟩ := Polynomial.dvd_iff_isRoot.mpr hq_root
  rw [map_one] at hr
  have hq_aeval : Polynomial.aeval A q = 0 := by
    refine toLin'.injective (LinearMap.ext fun x ↦ ?_)
    have hsq_zero : ((A - 1).toLin' ^ 2) ((Polynomial.aeval A r) *ᵥ x) = 0 := by
      rw [toLin'_pow_apply, mulVec_mulVec]
      have hmin_ann : (A - 1) ^ 2 * Polynomial.aeval A r = 0 := by
        calc
          (A - 1) ^ 2 * Polynomial.aeval A r =
              Polynomial.aeval A ((Polynomial.X - 1) * ((Polynomial.X - 1) * r)) := by
            simp [sq, mul_assoc]
          _ = Polynomial.aeval A (minpoly ℝ A) := by rw [← hr, ← hfac]
          _ = 0 := minpoly.aeval ℝ A
      rw [hmin_ann, zero_mulVec]
    have hlin_zero : (A - 1).toLin' ((Polynomial.aeval A r) *ᵥ x) = 0 := h_nondef hsq_zero
    have hqr : Polynomial.aeval A q = (A - 1) * Polynomial.aeval A r := by
      rw [hr]
      simp
    simpa [toLin'_apply, mulVec_mulVec, hqr] using hlin_zero
  obtain ⟨c, hc⟩ := minpoly.dvd ℝ A hq_aeval
  have hq_ne : q ≠ 0 := by
    intro hzero
    have hmin_ne : minpoly ℝ A ≠ 0 := (minpoly.monic (Matrix.isIntegral A)).ne_zero
    exact hmin_ne (by rw [hfac, hzero, mul_zero])
  have hmul : q * 1 = q * ((Polynomial.X - 1) * c) := by
    calc
      q * 1 = q := mul_one q
      _ = minpoly ℝ A * c := hc
      _ = (Polynomial.X - 1) * q * c := by rw [hfac]
      _ = q * ((Polynomial.X - 1) * c) := by ring
  have hone : (1 : Polynomial ℝ) = (Polynomial.X - 1) * c := mul_left_cancel₀ hq_ne hmul
  have heval := congr_arg (Polynomial.eval 1) hone
  simp at heval

/-- Minimal-polynomial quotient formula for `(stableProjection A)`: if
`(unstableSubspace A) = Module.End.eigenspace A.toLin' 1` and `1` is a non-defective eigenvalue of
`A`, then for `q := minpoly ℝ A /ₘ (Polynomial.X - 1)` one has `minpoly ℝ A = (X - 1) * q`,
`q(1) ≠ 0`, and `(stableProjection A) = 1 - q(1)⁻¹ • q(A)`. -/
theorem stableProjection_eq_one_sub_minpoly_divByMonic (A : Matrix ι ι ℝ)
    (h_unst : (unstableSubspace A) = Module.End.eigenspace A.toLin' 1)
    (h_eig : Module.End.HasEigenvalue A.toLin' 1)
    (h_nondef : LinearMap.ker ((A - 1).toLin' ^ 2) ≤ LinearMap.ker (A - 1).toLin') :
    let q := minpoly ℝ A /ₘ (Polynomial.X - 1)
    minpoly ℝ A = (Polynomial.X - 1) * q ∧
      Polynomial.eval 1 q ≠ 0 ∧
      (stableProjection A) = 1 - (Polynomial.eval 1 q)⁻¹ • Polynomial.aeval A q := by
  dsimp only
  have hfac := (minpoly_eq_X_sub_one_mul_divByMonic A) h_eig
  have heval := (eval_one_minpoly_divByMonic_X_sub_one_ne_zero A) h_eig h_nondef
  have hann : (A - 1) * Polynomial.aeval A (minpoly ℝ A /ₘ (Polynomial.X - 1)) = 0 := by
    calc
      (A - 1) * Polynomial.aeval A (minpoly ℝ A /ₘ (Polynomial.X - 1)) =
          Polynomial.aeval A ((Polynomial.X - 1) * (minpoly ℝ A /ₘ (Polynomial.X - 1))) := by
        simp
      _ = Polynomial.aeval A (minpoly ℝ A) := by rw [← hfac]
      _ = 0 := minpoly.aeval ℝ A
  exact ⟨hfac, heval, (stableProjection_eq_one_sub_smul_aeval A) h_unst hann heval⟩

/-- Minimal-polynomial quotient formula for `(stableProjection A)` directly under the peripheral
spectral hypotheses `‖μ‖ ≤ 1`, `‖μ‖ = 1 → μ = 1`, `HasEigenvalue A.toLin' 1`, and
non-defectiveness at `1`. -/
theorem stableProjection_eq_one_sub_minpoly_divByMonic_of_peripheral (A : Matrix ι ι ℝ)
    (h_le : ∀ μ : ℂ, Module.End.HasEigenvalue (A.map Complex.ofRealHom).toLin' μ → ‖μ‖ ≤ 1)
    (h_one : ∀ μ : ℂ, Module.End.HasEigenvalue (A.map Complex.ofRealHom).toLin' μ →
      ‖μ‖ = 1 → μ = 1)
    (h_eig : Module.End.HasEigenvalue A.toLin' 1)
    (h_nondef : LinearMap.ker ((A - 1).toLin' ^ 2) ≤ LinearMap.ker (A - 1).toLin') :
    (stableProjection A) =
      1 - (Polynomial.eval 1 (minpoly ℝ A /ₘ (Polynomial.X - 1)))⁻¹ •
        Polynomial.aeval A (minpoly ℝ A /ₘ (Polynomial.X - 1)) :=
  (stableProjection_eq_one_sub_minpoly_divByMonic A
    (unstableSubspace_eq_eigenspace_one A h_le h_one h_nondef) h_eig h_nondef).2.2

end SpectralDecomposition

end Papers.arxiv_2601_07113
