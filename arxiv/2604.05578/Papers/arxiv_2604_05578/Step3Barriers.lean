/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isabeau Birindelli, Ariela Briani, Hitoshi
   Ishii, "Fully nonlinear elliptic PDEs in thin domains with oblique-Dirichlet mixed boundary
   conditions", arXiv:2604.05578v1, https://arxiv.org/abs/2604.05578v1, DOI:
   https://doi.org/10.3934/dcds.2026137. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_05578.BarrierStep1
public import Papers.arxiv_2604_05578.ImplicitBoundaryGraphs
public import Papers.arxiv_2604_05578.Step3PullbackDefs

import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.TietzeExtension
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Topology.MetricSpace.Lipschitz.Extension

/-!
# Step 3 Strict Supersolution and Subsolution Barriers on Thin Domains (`Lemma main.lem`)

Formalizes Lemma `main.lem` (`\label{main.lem}`, `\eqref{m.1}`–`\eqref{m.7}`) together with the
lateral Dirichlet separation `\eqref{m.8}` from Section 6, Step 3 of `arXiv:2604.05578`,
constructing `C^2` strict supersolution and subsolution barriers `\overline{\psi_\varepsilon}` and
`\underline{\psi_\varepsilon}` on `closure Ω × [-r, r]` for general tangential oblique vector
fields `γ₀`.

## Main declarations

* `Papers.«arxiv-2604.05578».exists_strictBarriers_thinDomain`: existence of `r ∈ (0, 1)`,
  `ε₁ ∈ (0, 1)`, `C > 0`, and `C^2` barriers `\overline{\psi_\varepsilon}`,
  `\underline{\psi_\varepsilon}` satisfying `\eqref{m.1}`–`\eqref{m.7}` on `closure Ω_ε` and
  `\eqref{m.8}` on `frontier Ω × [-r, r]` for all `ε ∈ (0, ε₁)`.

## Source correspondence

Corresponds to `Ver20bliqueDirchletJanuary2026DCDS.tex`:
* Section 6, Lemma `\ref{main.lem}` (`\eqref{m.1}`–`\eqref{m.7}`) and `\eqref{m.8}`: existence of
  strict supersolution and subsolution barriers on `Ω_ε`.
* Section 6, Step 3 (`\eqref{positive+}`, `\eqref{hat-gamma-beta}`–`\eqref{hat_beta}`,
  `\eqref{hat-positive}`, `\eqref{s3.1}`–`\eqref{s3.14}`): straightening diffeomorphism `Q = P⁻¹`,
  thickened cylindrical domain `\hat Ω_ε`, pulled-back Step 1 barriers, and vertical shift for
  `\eqref{m.8}`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2604_05578

open Filter InnerProductSpace Metric Set Topology
open scoped BoundedContinuousFunction Gradient Matrix MatrixOrder Matrix.Norms.Frobenius
  RealInnerProductSpace

section Step3Helpers

private lemma rowVecToThin_fst {N : ℕ} (r : SpatialVec N) (s : ℝ) : (rowVecToThin r s).fst = r := by
  rw [rowVecToThin_apply]; rfl
private lemma rowVecToThin_snd {N : ℕ} (r : SpatialVec N) (s : ℝ) : (rowVecToThin r s).snd = s := by
  rw [rowVecToThin_apply]; rfl
private lemma rowVecToThin_fst_snd {N : ℕ} (z : ThinVec N) : rowVecToThin z.fst z.snd = z := by
  rw [rowVecToThin_apply]; exact WithLp.ofLp_injective 2 rfl
private lemma thinVec_ext {N : ℕ} {z w : ThinVec N} (h1 : z.fst = w.fst) (h2 : z.snd = w.snd) :
    z = w := WithLp.ofLp_injective 2 (Prod.ext h1 h2)
private lemma norm_fst_le_thinVec {N : ℕ} (z : ThinVec N) : ‖z.fst‖ ≤ ‖z‖ := by
  have h := norm_sq_rowVecToThin z.fst z.snd; rw [rowVecToThin_fst_snd] at h
  nlinarith [norm_nonneg z.fst, norm_nonneg z, sq_nonneg z.snd]
private lemma abs_snd_le_thinVec {N : ℕ} (z : ThinVec N) : |z.snd| ≤ ‖z‖ := by
  have h := norm_sq_rowVecToThin z.fst z.snd; rw [rowVecToThin_fst_snd, ← sq_abs z.snd] at h
  nlinarith [abs_nonneg z.snd, norm_nonneg z, sq_nonneg ‖z.fst‖]
private lemma norm_rowVecToThin_zero {N : ℕ} (r : SpatialVec N) : ‖rowVecToThin r 0‖ = ‖r‖ := by
  have h := norm_sq_rowVecToThin r 0
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] at h
  nlinarith [norm_nonneg (rowVecToThin r 0), norm_nonneg r]

private lemma norm_toEuclideanLin_le {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) : ‖Matrix.toEuclideanLin A v‖ ≤ ‖A‖ * ‖v‖ := by
  have hA : ∑ i : Fin m, ∑ j : Fin n, |A i j| ^ 2 = ‖A‖ ^ 2 := by
    rw [Matrix.frobenius_norm_def, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; simp
  have hsq : ‖Matrix.toEuclideanLin A v‖ ^ 2 ≤ (‖A‖ * ‖v‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, ← hA, EuclideanSpace.norm_sq_eq, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Real.norm_eq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg _) (Finset.abs_sum_le_sum_abs _ _) 2).trans (by
      simpa only [abs_mul, Real.norm_eq_abs] using
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ |A i j|) (fun j ↦ |v.ofLp j|))
  nlinarith [norm_nonneg (Matrix.toEuclideanLin A v), mul_nonneg (norm_nonneg A) (norm_nonneg v)]
private lemma norm_transpose_mul_self_le {m n : ℕ} (S : Matrix (Fin m) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    ‖Matrix.toEuclideanLin (Sᵀ * S)ᵀ v‖ ≤ ‖S‖ * ‖Matrix.toEuclideanLin S v‖ := by
  have heq : Matrix.toEuclideanLin (Sᵀ * S)ᵀ v =
    Matrix.toEuclideanLin Sᵀ (Matrix.toEuclideanLin S v) := by
    rw [Matrix.transpose_mul, Matrix.transpose_transpose]
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
  exact heq ▸ (norm_toEuclideanLin_le Sᵀ _).trans_eq (by rw [Matrix.frobenius_norm_transpose])
private lemma sq_norm_toEuclideanLin_le {m n : ℕ} (S : Matrix (Fin m) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    ‖Matrix.toEuclideanLin S v‖ ^ 2 ≤ ‖Matrix.toEuclideanLin (Sᵀ * S)ᵀ v‖ * ‖v‖ := by
  have hadj := Matrix.toEuclideanLin_conjTranspose_eq_adjoint S
  rw [Matrix.conjTranspose_eq_transpose_of_trivial] at hadj
  have heq : Matrix.toEuclideanLin (Sᵀ * S)ᵀ v =
    Matrix.toEuclideanLin Sᵀ (Matrix.toEuclideanLin S v) := by
    rw [Matrix.transpose_mul, Matrix.transpose_transpose]
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
  rw [heq, ← real_inner_self_eq_norm_sq, hadj, ← LinearMap.adjoint_inner_left, ← hadj]
  exact (le_abs_self _).trans (abs_real_inner_le_norm _ _)
private lemma exists_lipschitz_ext_real {N : ℕ} {K : Set (ThinVec N)} {C : ℝ} (hC : 0 ≤ C)
    {u : ThinVec N → ℝ} (hbdd : ∀ z ∈ K, |u z| ≤ C)
    (hlip : ∀ z ∈ K, ∀ z' ∈ K, |u z - u z'| ≤ C * ‖z - z'‖) :
    ∃ uExt : ThinVec N → ℝ, EqOn uExt u K ∧ (∀ z, |uExt z| ≤ C) ∧
      (∀ z z', |uExt z - uExt z'| ≤ C * ‖z - z'‖) := by
  obtain ⟨g, hgl, hge, hgm⟩ := (LipschitzOnWith.of_dist_le_mul (K := ⟨C, hC⟩) fun x hx y hy ↦ by
    rw [Real.dist_eq, dist_eq_norm]; exact hlip x hx y hy).extend_real_mem_Icc (by linarith)
    fun z hz ↦ abs_le.mp (hbdd z hz)
  exact ⟨g, hge.symm, fun z ↦ abs_le.mpr (hgm z), fun z z' ↦
    by rw [← Real.dist_eq, ← dist_eq_norm]; exact hgl.dist_le_mul z z'⟩

private lemma exists_coeff_ext_bdd {N k : ℕ} {L M : Type*} {Ω : Set (SpatialVec N)}
    {σ : L → M → ThinVec N → Matrix (Fin k) (Fin (N + 1)) ℝ}
    {b : L → M → ThinVec N → ThinVec N} {c f : L → M → ThinVec N → ℝ}
    {C_F : ℝ} {ω_F : ℝ → ℝ} (hreg : IsBellmanIsaacsRegular Ω σ b c f C_F ω_F)
    (hc : IsCoeffNonneg Ω c) :
    ∃ (σExt : L → M → ThinVec N → Matrix (Fin k) (Fin (N + 1)) ℝ)
      (bExt : L → M → ThinVec N → ThinVec N) (cExt fExt : L → M → ThinVec N → ℝ),
      ∃ C_F' > 0,
        (∀ z ∈ thinProd (closure Ω) (Icc (-1 : ℝ) 1), ∀ (lam : L) (mu : M),
          σExt lam mu z = σ lam mu z ∧ bExt lam mu z = b lam mu z ∧
          cExt lam mu z = c lam mu z ∧ fExt lam mu z = f lam mu z) ∧
        (∀ z (lam : L) (mu : M), ‖σExt lam mu z‖ ≤ C_F' ∧ ‖bExt lam mu z‖ ≤ C_F' ∧
          |cExt lam mu z| ≤ C_F' ∧ |fExt lam mu z| ≤ C_F' ∧ 0 ≤ cExt lam mu z) ∧
        (∀ z z' (lam : L) (mu : M),
          ‖σExt lam mu z - σExt lam mu z'‖ ≤ C_F' * ‖z - z'‖) := by
  obtain ⟨hCF, _, _, hbdd_c, hlip_c⟩ := isBellmanIsaacsRegular_iff.mp hreg
  have hcnn := isCoeffNonneg_iff.mp hc
  let K := thinProd (closure Ω) (Icc (-1 : ℝ) 1)
  let C_F' := Real.sqrt ((k * (N + 1) + (N + 1) + 1 : ℕ) : ℝ) * C_F
  have hCF' : 0 < C_F' := by positivity
  have hsq (m : ℕ) (hm : m ≤ k * (N + 1) + (N + 1) + 1) : Real.sqrt (m : ℝ) * C_F ≤ C_F' :=
    mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by exact_mod_cast hm)) hCF.le
  have hb_ent (v : ThinVec N) (j : Fin (N + 1)) : |((thinSplitEquiv N).symm v).ofLp j| ≤ ‖v‖ :=
    (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le ((thinSplitEquiv N).symm v) j).trans_eq
      (LinearIsometryEquiv.norm_map _ _)
  choose σE hσE_eq hσE_b hσE_l using fun (lam : L) (mu : M) (i : Fin k) (j : Fin (N + 1)) ↦
    exists_lipschitz_ext_real (K := K) hCF.le
      (fun z hz ↦ (Real.norm_eq_abs _ ▸
        Matrix.norm_apply_le_frobenius_norm (σ lam mu z) i j).trans (hbdd_c z hz lam mu).1)
      (fun z hz z' hz' ↦ (Real.norm_eq_abs _ ▸ Matrix.norm_apply_le_frobenius_norm
        (σ lam mu z - σ lam mu z') i j).trans (hlip_c z hz z' hz' lam mu).1)
  choose bE hbE_eq hbE_b _ using fun (lam : L) (mu : M) (j : Fin (N + 1)) ↦
    exists_lipschitz_ext_real (K := K) hCF.le
      (fun z hz ↦ (hb_ent (b lam mu z) j).trans (hbdd_c z hz lam mu).2.1)
      (fun z hz z' hz' ↦ by
        have h1 := hb_ent (b lam mu z - b lam mu z') j; rw [map_sub, PiLp.sub_apply] at h1
        exact h1.trans (hlip_c z hz z' hz' lam mu).2.1)
  let σExt (lam : L) (mu : M) (z : ThinVec N) := Matrix.of fun i j ↦ σE lam mu i j z
  let bExt (lam : L) (mu : M) (z : ThinVec N) :=
    thinSplitEquiv N (WithLp.toLp 2 fun j ↦ bE lam mu j z)
  let cExt (lam : L) (mu : M) (z : ThinVec N) : ℝ := max 0 (min C_F (c lam mu z))
  let fExt (lam : L) (mu : M) (z : ThinVec N) : ℝ := max (-C_F) (min C_F (f lam mu z))
  have hmat_le (A : Matrix (Fin k) (Fin (N + 1)) ℝ) {B : ℝ} (hB : 0 ≤ B)
      (hA : ∀ i j, |A i j| ≤ B) : ‖A‖ ≤ Real.sqrt ((k * (N + 1) : ℕ) : ℝ) * B := by
    rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
    have hle : ∑ i, ∑ j, ‖A i j‖ ^ (2 : ℝ) ≤ ↑(k * (N + 1)) * B ^ 2 :=
      (Finset.sum_le_sum fun i _ ↦ (Finset.sum_le_sum fun j _ ↦ by
        rw [Real.rpow_two, Real.norm_eq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hA i j) 2)
        |>.trans_eq (by simp : ∑ _ : Fin (N + 1), B ^ 2 = ((N + 1 : ℕ) : ℝ) * B ^ 2)).trans_eq
        (by simp [Finset.sum_const, nsmul_eq_mul]; ring)
    exact (Real.sqrt_le_sqrt hle).trans_eq
      (by rw [Nat.cast_mul, Real.sqrt_mul (by positivity), Real.sqrt_sq hB])
  have hσ_l (z z') (lam : L) (mu : M) : ‖σExt lam mu z - σExt lam mu z'‖ ≤ C_F' * ‖z - z'‖ :=
    (hmat_le _ (by positivity) fun i j ↦ hσE_l lam mu i j z z').trans
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (hsq _ (by omega)) (norm_nonneg _))
  refine ⟨σExt, bExt, cExt, fExt, C_F', hCF', fun z hz lam mu ↦ ?_, fun z lam mu ↦ ?_, hσ_l⟩
  · have hc_b := abs_le.mp (hbdd_c z hz lam mu).2.2.1
    have hf_b := abs_le.mp (hbdd_c z hz lam mu).2.2.2
    refine ⟨Matrix.ext fun i j ↦ hσE_eq lam mu i j hz, ?_, ?_, ?_⟩
    · dsimp [bExt]
      rw [show (WithLp.toLp 2 fun j ↦ bE lam mu j z) = (thinSplitEquiv N).symm (b lam mu z) from
        WithLp.ofLp_injective 2 (funext fun j ↦ hbE_eq lam mu j hz),
        LinearIsometryEquiv.apply_symm_apply]
    · simp only [cExt, min_eq_right hc_b.2, max_eq_right (hcnn z hz lam mu)]
    · simp only [fExt, min_eq_right hf_b.2, max_eq_right hf_b.1]
  · refine ⟨(hmat_le _ hCF.le fun i j ↦ hσE_b lam mu i j z).trans (hsq _ (by omega)), ?_, ?_,
      ?_, le_max_left _ _⟩
    · dsimp [bExt]; rw [LinearIsometryEquiv.norm_map, ← Real.sqrt_sq (norm_nonneg _)]
      have h1 : ‖WithLp.toLp 2 fun j ↦ bE lam mu j z‖ ^ 2 ≤ ↑(N + 1) * C_F ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        exact (Finset.sum_le_sum fun j _ ↦ Real.norm_eq_abs _ ▸
          pow_le_pow_left₀ (abs_nonneg _) (hbE_b lam mu j z) 2).trans_eq (by simp)
      exact ((Real.sqrt_le_sqrt h1).trans_eq
        (by rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hCF.le])).trans (hsq _ (by omega))
    · exact (abs_le.mpr ⟨by linarith [le_max_left (0 : ℝ) (min C_F (c lam mu z))],
        max_le hCF.le (min_le_left _ _)⟩).trans (by simpa using hsq 1 (by omega))
    · exact (abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩).trans
        (by simpa using hsq 1 (by omega))

private lemma exists_tietze_real {X : Type*} [MetricSpace X] {K : Set X}
    (hK_cl : IsClosed K) (hK : IsCompact K) {u : X → ℝ} (hu : ContinuousOn u K) :
    ∃ uExt : X → ℝ, Continuous uExt ∧ EqOn uExt u K ∧ ∃ M ≥ 0, ∀ x, |uExt x| ≤ M := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  obtain ⟨g, _, hres⟩ := BoundedContinuousFunction.exists_norm_eq_domRestrict_eq_of_closed
    (BoundedContinuousFunction.mkOfCompact ⟨fun x : K ↦ u x.1,
      continuousOn_iff_continuous_domRestrict.mp hu⟩) hK_cl
  exact ⟨g, g.continuous, fun x hx ↦ congrArg (fun φ : K →ᵇ ℝ ↦ φ ⟨x, hx⟩) hres,
    ‖g‖, norm_nonneg g, fun x ↦ Real.norm_eq_abs _ ▸ g.norm_coe_le_norm x⟩
private lemma exists_tietze_spatial {N : ℕ} {X : Type*} [MetricSpace X] {K : Set X}
    (hK_cl : IsClosed K) (hK : IsCompact K) {u : X → SpatialVec N} (hu : ContinuousOn u K) :
    ∃ uExt : X → SpatialVec N, Continuous uExt ∧ EqOn uExt u K ∧ ∃ M ≥ 0, ∀ x, ‖uExt x‖ ≤ M := by
  choose g hg_c hg_eq M _ hMb using fun i : Fin N ↦ exists_tietze_real hK_cl hK
    ((PiLp.continuous_apply 2 (fun _ : Fin N ↦ ℝ) i).continuousOn.comp hu (mapsTo_univ _ _))
  refine ⟨fun x ↦ WithLp.toLp 2 fun i ↦ g i x, (PiLp.continuous_toLp 2 (fun _ ↦ ℝ)).comp
    (continuous_pi hg_c), fun x hx ↦ WithLp.ofLp_injective 2 (funext fun i ↦ hg_eq i hx),
    Real.sqrt (∑ i : Fin N, M i ^ 2), Real.sqrt_nonneg _, fun x ↦ ?_⟩
  rw [← Real.sqrt_sq (norm_nonneg _), Real.sqrt_le_sqrt_iff (by positivity),
    EuclideanSpace.norm_sq_eq]
  exact Finset.sum_le_sum fun i _ ↦ Real.norm_eq_abs _ ▸
    pow_le_pow_left₀ (abs_nonneg _) (hMb i x) 2
private lemma exists_asymp_diffQuot_ext {N : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {Ω : Set (SpatialVec N)}
    (htietze : ∀ u : ThinVec N → F, ContinuousOn u (thinProd (closure Ω) (Icc (-1 : ℝ) 1)) →
      ∃ uExt : ThinVec N → F, Continuous uExt ∧
        EqOn uExt u (thinProd (closure Ω) (Icc (-1 : ℝ) 1)) ∧ ∃ M ≥ 0, ∀ z, ‖uExt z‖ ≤ M)
    {g : ThinVec N → F} {g₀ g₀Ext k : SpatialVec N → F}
    (hg : ContinuousOn g (thinProd (closure Ω) (Icc (-1 : ℝ) 1)))
    (hg₀ : ContinuousOn g₀ (closure Ω)) (hg₀Ext : Continuous g₀Ext)
    (hg₀_eq : ∀ x ∈ closure Ω, g₀Ext x = g₀ x) (hk : ContinuousOn k (closure Ω))
    (hzero : ∀ x ∈ closure Ω, g (rowVecToThin x 0) = g₀ x)
    (hexp : ∀ ε > 0, ∃ δ > 0, ∀ x ∈ closure Ω, ∀ y ∈ Icc (-1 : ℝ) 1, |y| < δ →
      ‖g (rowVecToThin x y) - (g₀ x + y • k x)‖ ≤ ε * |y|) :
    ∃ gExt : ThinVec N → F, Continuous gExt ∧
      EqOn gExt g (thinProd (closure Ω) (Icc (-1 : ℝ) 1)) ∧
      ∃ C ≥ 0, ∀ x y, ‖gExt (rowVecToThin x y) - g₀Ext x‖ ≤ C * |y| := by
  let Lfst := WithLp.fstL 2 ℝ (SpatialVec N) ℝ; let Lsnd := WithLp.sndL 2 ℝ (SpatialVec N) ℝ
  let q : ThinVec N → F := fun z ↦ if z.snd = 0 then k z.fst else z.snd⁻¹ • (g z - g₀ z.fst)
  have hqc : ContinuousOn q (thinProd (closure Ω) (Icc (-1 : ℝ) 1)) := fun z₀ hz₀ ↦ by
    by_cases hy0 : z₀.snd = 0
    · rw [Metric.continuousWithinAt_iff]; intro ε hε
      obtain ⟨δ₁, hδ₁, h1⟩ := hexp (ε / 2) (half_pos hε)
      obtain ⟨δ₂, hδ₂, h2⟩ := Metric.continuousWithinAt_iff.mp
        (hk z₀.fst (mem_thinProd_iff.mp hz₀).1) (ε / 2) (half_pos hε)
      refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun z hz hdz ↦ ?_⟩
      have hzm := mem_thinProd_iff.mp hz; rw [dist_eq_norm] at hdz
      have hkd : ‖k z.fst - k z₀.fst‖ < ε / 2 := dist_eq_norm (k z.fst) (k z₀.fst) ▸ h2 hzm.1
        (by rw [dist_eq_norm]; exact (show ‖z.fst - z₀.fst‖ ≤ ‖z - z₀‖ by
          simpa using norm_fst_le_thinVec (z - z₀)).trans_lt (hdz.trans_le (min_le_right _ _)))
      have hqk : ‖q z - k z.fst‖ ≤ ε / 2 := by
        by_cases hzy : z.snd = 0
        · simp only [q, hzy, ↓reduceIte, sub_self, norm_zero]; exact (half_pos hε).le
        · have hs : |z.snd| < δ₁ := by simpa [hy0] using
            (abs_snd_le_thinVec (z - z₀)).trans_lt (hdz.trans_le (min_le_left _ _))
          have hrem := h1 z.fst hzm.1 z.snd hzm.2 hs; rw [rowVecToThin_fst_snd] at hrem
          rw [show q z - k z.fst = z.snd⁻¹ • (g z - (g₀ z.fst + z.snd • k z.fst)) by
            simp only [q, hzy, ↓reduceIte, smul_sub, smul_add, smul_smul, inv_mul_cancel₀ hzy,
              one_smul]; abel, norm_smul, Real.norm_eq_abs, abs_inv]
          exact (mul_le_mul_of_nonneg_left hrem (by positivity)).trans_eq (by field_simp)
      rw [dist_eq_norm, show q z₀ = k z₀.fst by simp [q, hy0]]
      linarith [norm_sub_le_norm_sub_add_norm_sub (q z) (k z.fst) (k z₀.fst)]
    · refine ((Lsnd.continuous.continuousWithinAt.inv₀ hy0).smul ((hg z₀ hz₀).sub
        ((hg₀ z₀.fst (mem_thinProd_iff.mp hz₀).1).comp Lfst.continuous.continuousWithinAt
          fun _ hz ↦ (mem_thinProd_iff.mp hz).1))).congr_of_eventuallyEq (EventuallyEq.symm ?_)
        (by simp [q, hy0, Lsnd, WithLp.sndL_apply])
      filter_upwards [nhdsWithin_le_nhds ((isOpen_ne.preimage Lsnd.continuous).mem_nhds hy0)]
        with z (hz : z.snd ≠ 0); simp [q, hz, Lsnd, WithLp.sndL_apply]
  obtain ⟨qExt, hqExt_c, hqExt_eq, C, hC, hq_b⟩ := htietze q hqc
  refine ⟨fun z ↦ g₀Ext z.fst + z.snd • qExt z, (hg₀Ext.comp Lfst.continuous).add
    (Lsnd.continuous.smul hqExt_c), fun z hz ↦ ?_, C, hC, fun x y ↦ ?_⟩
  · have hzf := (mem_thinProd_iff.mp hz).1; dsimp only
    rw [hg₀_eq z.fst hzf, hqExt_eq hz]; dsimp only [q]; split_ifs with hy0
    · rw [hy0, zero_smul, add_zero, ← hzero z.fst hzf,
        thinVec_ext (rowVecToThin_fst _ _) (by rw [rowVecToThin_snd, hy0])]
    · rw [smul_smul, mul_inv_cancel₀ hy0, one_smul, add_sub_cancel]
  · simp only [rowVecToThin_fst, rowVecToThin_snd, add_sub_cancel_left, norm_smul,
      Real.norm_eq_abs]
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (hq_b (rowVecToThin x y)) (abs_nonneg y)
private lemma exists_bdy_ext {N : ℕ} {Ω : Set (SpatialVec N)}
    (hΩ : Bornology.IsBounded Ω) {β : ThinVec N → ℝ} {γPlus γMinus : ThinVec N → ThinVec N}
    {βPlus βMinus : ThinVec N → ℝ} {γ₀ : SpatialVec N → SpatialVec N}
    {β₀ : SpatialVec N → ℝ} {kPlus kMinus : SpatialVec N → SpatialVec N}
    {lPlus lMinus : SpatialVec N → ℝ}
    (hbdy : IsBoundaryRegularity Ω β γPlus γMinus βPlus βMinus γ₀ β₀ kPlus kMinus lPlus lMinus) :
    ∃ (βExt : ThinVec N → ℝ) (γPlusExt γMinusExt : ThinVec N → ThinVec N)
      (βPlusExt βMinusExt : ThinVec N → ℝ) (γ₀Ext : SpatialVec N → SpatialVec N)
      (β₀Ext : SpatialVec N → ℝ),
      (∃ V : Set (SpatialVec N), IsOpen V ∧ closure Ω ⊆ V ∧
        ∀ x ∈ V, γ₀Ext x = γ₀ x ∧ β₀Ext x = β₀ x) ∧
      ContDiff ℝ 2 γ₀Ext ∧ ContDiff ℝ 2 β₀Ext ∧
      (∃ M₀ ≥ 0, ∀ x, ‖γ₀Ext x‖ ≤ M₀ ∧ ‖fderiv ℝ γ₀Ext x‖ ≤ M₀ ∧
        ‖fderiv ℝ (fderiv ℝ γ₀Ext) x‖ ≤ M₀ ∧ |β₀Ext x| ≤ M₀ ∧ ‖fderiv ℝ β₀Ext x‖ ≤ M₀) ∧
      (∃ M_β ≥ 0, ∀ z, |βExt z| ≤ M_β) ∧
      (∀ z ∈ thinProd (closure Ω) (Icc (-1 : ℝ) 1),
        βExt z = β z ∧ γPlusExt z = γPlus z ∧ γMinusExt z = γMinus z ∧
        βPlusExt z = βPlus z ∧ βMinusExt z = βMinus z) ∧
      (∀ z, (γPlusExt z).snd = 1 ∧ (γMinusExt z).snd = -1) ∧
      (∃ C_γ C_β : ℝ, 0 ≤ C_γ ∧ 0 ≤ C_β ∧ ∀ x : SpatialVec N, ∀ y : ℝ,
        ‖(γPlusExt (rowVecToThin x y)).fst - γ₀Ext x‖ ≤ C_γ * |y| ∧
        ‖(γMinusExt (rowVecToThin x y)).fst + γ₀Ext x‖ ≤ C_γ * |y| ∧
        |βPlusExt (rowVecToThin x y) - β₀Ext x| ≤ C_β * |y| ∧
        |βMinusExt (rowVecToThin x y) + β₀Ext x| ≤ C_β * |y|) := by
  obtain ⟨hβ_c, hγP_c, hγM_c, hβP_c, hβM_c, hγ_snd, hγ₀_cd, hβ₀_cd, hkP_cd, hkM_cd,
    hlP_c, hlM_c, hexp⟩ := isBoundaryRegularity_iff.mp hbdy
  have hh7 := h6_implies_h7 hbdy
  obtain ⟨γ₀Ext, hγ₀Ext_cd, ⟨V1, hV1, hKV1, hγ₀Ext_eq⟩, M1, _, hM1₀, hM1₁, hM1₂⟩ :=
    exists_contDiff_extension_with_bounds hΩ hγ₀_cd
  obtain ⟨β₀Ext, hβ₀Ext_cd, ⟨V2, hV2, hKV2, hβ₀Ext_eq⟩, M2, _, hM2₀, hM2₁, _⟩ :=
    exists_contDiff_extension_with_bounds hΩ hβ₀_cd
  have hS_cl := isClosed_thinProd hΩ.isCompact_closure.isClosed (isClosed_Icc (a := -1) (b := 1))
  have hS_cp := isCompact_thinProd hΩ.isCompact_closure (isCompact_Icc (a := (-1 : ℝ)) (b := 1))
  obtain ⟨βExt, _, hβExt_eq, M_β, hMβ_nn, hMβ_b⟩ :=
    exists_tietze_real hS_cl hS_cp hβ_c
  have hfstL := (WithLp.fstL 2 ℝ (SpatialVec N) ℝ).continuous
  obtain ⟨γPF, _, hγPF_eq, Cγ1, hCγ1, hγPF_b⟩ := exists_asymp_diffQuot_ext
    (fun _ hu ↦ exists_tietze_spatial (N := N) (X := ThinVec N) hS_cl hS_cp hu)
    (hfstL.continuousOn.comp hγP_c (mapsTo_univ _ _)) hγ₀_cd.continuousOn hγ₀Ext_cd.continuous
    (fun x hx ↦ hγ₀Ext_eq x (hKV1 hx)) hkP_cd.continuousOn (fun x hx ↦ (hh7 x hx).2.2.1)
    fun ε hε ↦ let ⟨δ, hδ, h⟩ := hexp ε hε; ⟨δ, hδ, fun x hx y hy hd ↦ (h x hx y hy hd).1⟩
  obtain ⟨γMF, _, hγMF_eq, Cγ2, _, hγMF_b⟩ := exists_asymp_diffQuot_ext
    (fun _ hu ↦ exists_tietze_spatial (N := N) (X := ThinVec N) hS_cl hS_cp hu)
    (g₀ := -γ₀) (g₀Ext := -γ₀Ext) (hfstL.continuousOn.comp hγM_c (mapsTo_univ _ _))
    hγ₀_cd.continuousOn.neg hγ₀Ext_cd.continuous.neg
    (fun x hx ↦ congrArg Neg.neg (hγ₀Ext_eq x (hKV1 hx))) hkM_cd.continuousOn
    (fun x hx ↦ (hh7 x hx).2.2.2)
    fun ε hε ↦ let ⟨δ, hδ, h⟩ := hexp ε hε; ⟨δ, hδ, fun x hx y hy hd ↦ (h x hx y hy hd).2.1⟩
  obtain ⟨βPlusExt, _, hβP_eq, Cβ1, hCβ1, hβP_b⟩ := exists_asymp_diffQuot_ext
    (fun _ hu ↦ exists_tietze_real (X := ThinVec N) hS_cl hS_cp hu) hβP_c
    hβ₀_cd.continuousOn hβ₀Ext_cd.continuous (fun x hx ↦ hβ₀Ext_eq x (hKV2 hx)) hlP_c
    (fun x hx ↦ (hh7 x hx).1)
    fun ε hε ↦ let ⟨δ, hδ, h⟩ := hexp ε hε; ⟨δ, hδ, fun x hx y hy hd ↦ (h x hx y hy hd).2.2.1⟩
  obtain ⟨βMinusExt, _, hβM_eq, Cβ2, _, hβM_b⟩ := exists_asymp_diffQuot_ext
    (fun _ hu ↦ exists_tietze_real (X := ThinVec N) hS_cl hS_cp hu) (g₀ := -β₀)
    (g₀Ext := -β₀Ext) hβM_c hβ₀_cd.continuousOn.neg hβ₀Ext_cd.continuous.neg
    (fun x hx ↦ congrArg Neg.neg (hβ₀Ext_eq x (hKV2 hx))) hlM_c (fun x hx ↦ (hh7 x hx).2.1)
    fun ε hε ↦ let ⟨δ, hδ, h⟩ := hexp ε hε; ⟨δ, hδ, fun x hx y hy hd ↦ (h x hx y hy hd).2.2.2⟩
  let M₀ := max M1 M2
  refine ⟨βExt, fun z ↦ rowVecToThin (γPF z) 1, fun z ↦ rowVecToThin (γMF z) (-1), βPlusExt,
    βMinusExt, γ₀Ext, β₀Ext,
    ⟨V1 ∩ V2, hV1.inter hV2, fun x hx ↦ ⟨hKV1 hx, hKV2 hx⟩,
      fun x hx ↦ ⟨hγ₀Ext_eq x hx.1, hβ₀Ext_eq x hx.2⟩⟩,
    hγ₀Ext_cd, hβ₀Ext_cd,
    ⟨M₀, by positivity, fun x ↦ ⟨(hM1₀ x).trans (le_max_left _ _),
      (hM1₁ x).trans (le_max_left _ _), (hM1₂ x).trans (le_max_left _ _),
      (Real.norm_eq_abs _ ▸ hM2₀ x).trans (le_max_right _ _),
      (hM2₁ x).trans (le_max_right _ _)⟩⟩,
    ⟨M_β, hMβ_nn, hMβ_b⟩,
    fun z hz ↦ ⟨hβExt_eq hz,
      thinVec_ext (by simp [hγPF_eq hz]) (by simp [(hγ_snd z hz).1]),
      thinVec_ext (by simp [hγMF_eq hz]) (by simp [(hγ_snd z hz).2]), hβP_eq hz, hβM_eq hz⟩,
    fun z ↦ ⟨rowVecToThin_snd _ _, rowVecToThin_snd _ _⟩,
    max Cγ1 Cγ2, max Cβ1 Cβ2, hCγ1.trans (le_max_left _ _), hCβ1.trans (le_max_left _ _),
    fun x y ↦ by
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [rowVecToThin_fst]
        exact (hγPF_b x y).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))
      · rw [rowVecToThin_fst, ← sub_neg_eq_add]
        exact (hγMF_b x y).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _))
      · rw [← Real.norm_eq_abs]
        exact (hβP_b x y).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))
      · rw [← Real.norm_eq_abs, ← sub_neg_eq_add]
        exact (hβM_b x y).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _))⟩
private lemma exists_elliptic_nhds {N k : ℕ} {L M : Type*} {Ω : Set (SpatialVec N)}
    (hΩ : Bornology.IsBounded Ω) {σ : L → M → ThinVec N → Matrix (Fin k) (Fin (N + 1)) ℝ}
    {C_F : ℝ} (hCF : 0 < C_F) (hσ_bdd : ∀ x lam mu, ‖σ lam mu (rowVecToThin x 0)‖ ≤ C_F)
    (hσ_lip : ∀ x x' lam mu,
      ‖σ lam mu (rowVecToThin x 0) - σ lam mu (rowVecToThin x' 0)‖ ≤ C_F * ‖x - x'‖)
    {γ₀ γ₀Ext : SpatialVec N → SpatialVec N} (hγ₀_cd : ContDiff ℝ 2 γ₀Ext)
    (hγ₀_eq : ∃ V, IsOpen V ∧ closure Ω ⊆ V ∧ ∀ x ∈ V, γ₀Ext x = γ₀ x)
    {s : SpatialVec N → ℝ} (hglob : IsGlobalEllipticWith Ω σ γ₀ s) :
    ∃ sExt : SpatialVec N → ℝ, ContDiff ℝ 2 sExt ∧
      ∃ U_ell : Set (SpatialVec N), IsOpen U_ell ∧ closure Ω ⊆ U_ell ∧
        ∀ Ωhat : Set (SpatialVec N), closure Ωhat ⊆ U_ell →
          IsGlobalEllipticWith Ωhat σ γ₀Ext sExt := by
  obtain ⟨hs_cd, hglob_pt⟩ := isGlobalEllipticWith_iff.mp hglob
  obtain ⟨sExt, hsExt_cd, ⟨V_s, hVs_open, hKVs, hsExt_eq⟩, _⟩ :=
    exists_contDiff_extension_with_bounds hΩ hs_cd
  obtain ⟨V_γ, _, hKVγ, hγ₀Ext_eq⟩ := hγ₀_eq
  let v (x : SpatialVec N) :=
    (thinSplitEquiv N).symm (rowVecToThin (∇ sExt x) (-⟪∇ sExt x, γ₀Ext x⟫_ℝ))
  have hv_cont : Continuous v := (thinSplitEquiv N).symm.continuous.comp
    (continuous_rowVecToThin.comp ((hsExt_cd.continuous_gradient (by norm_num)).prodMk
      ((hsExt_cd.continuous_gradient (by norm_num)).inner hγ₀_cd.continuous).neg))
  let S x lam mu := Matrix.toEuclideanLin (σ lam mu (rowVecToThin x 0))
  have hopen_cover : ∀ x ∈ closure Ω, ∃ c₀ > 0, ∃ r > 0,
      ∀ y ∈ Metric.ball x r, ∀ (lam : L) (mu : M), c₀ ≤ ‖S y lam mu (v y)‖ := fun x hx ↦ by
    obtain ⟨c_x, hcx_pos, hcx⟩ := hglob_pt x hx
    have hv_eq : v x = (thinSplitEquiv N).symm (rowVecToThin (∇ s x) (-⟪∇ s x, γ₀ x⟫_ℝ)) := by
      have hfd : fderiv ℝ sExt x = fderiv ℝ s x := Filter.EventuallyEq.fderiv_eq
        (Filter.eventually_of_mem (hVs_open.mem_nhds (hKVs hx)) hsExt_eq)
      dsimp only [v]; simp only [gradient, hfd, hγ₀Ext_eq x (hKVγ hx)]
    let c₀ : ℝ := c_x / (2 * C_F)
    have hpt (lam : L) (mu : M) : 2 * c₀ ≤ ‖S x lam mu (v x)‖ := by
      have h2 := (hv_eq.symm ▸ hcx lam mu).trans ((norm_transpose_mul_self_le
        (σ lam mu (rowVecToThin x 0)) (v x)).trans
        (mul_le_mul_of_nonneg_right (hσ_bdd x lam mu) (norm_nonneg _)))
      dsimp only [c₀, S] at h2 ⊢
      rwa [show 2 * (c_x / (2 * C_F)) = c_x / C_F by field_simp, div_le_iff₀' hCF]
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuous_iff.mp hv_cont x (c₀ / (2 * C_F)) (by positivity)
    set P := ‖v x‖ + c₀ / (2 * C_F) + 1; have hP : 0 < P := by positivity
    refine ⟨c₀, by positivity, min δ (c₀ / (2 * C_F * P)), lt_min hδ_pos (by positivity),
      fun y hy lam mu ↦ ?_⟩
    have hyx : ‖y - x‖ < min δ (c₀ / (2 * C_F * P)) := by simpa [dist_eq_norm] using hy
    have hvy_vx : ‖v y - v x‖ < c₀ / (2 * C_F) :=
      dist_eq_norm (v y) (v x) ▸ hδ y (hyx.trans_le (min_le_left _ _))
    have hvy_le : ‖v y‖ ≤ P := by
      have h := norm_add_le (v y - v x) (v x); rw [sub_add_cancel] at h; linarith
    have h1 : ‖Matrix.toEuclideanLin (σ lam mu (rowVecToThin x 0) -
        σ lam mu (rowVecToThin y 0)) (v y)‖ ≤ c₀ / 2 := (norm_toEuclideanLin_le _ _).trans
      (((mul_le_mul (norm_sub_rev (σ _ _ _) (σ _ _ _) ▸ hσ_lip y x lam mu) hvy_le
        (norm_nonneg _) (by positivity)).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hyx.trans_le (min_le_right _ _)).le hCF.le) hP.le)).trans_eq
        (by field_simp))
    have h2 : ‖S x lam mu (v x - v y)‖ ≤ c₀ / 2 := (norm_toEuclideanLin_le _ _).trans
      ((mul_le_mul (hσ_bdd x lam mu) (norm_sub_rev (v y) (v x) ▸ hvy_vx.le)
        (norm_nonneg _) hCF.le).trans_eq (by field_simp))
    have hdiff : ‖S x lam mu (v x) - S y lam mu (v y)‖ ≤ c₀ := by
      rw [show S x lam mu (v x) - S y lam mu (v y) = Matrix.toEuclideanLin
        (σ lam mu (rowVecToThin x 0) - σ lam mu (rowVecToThin y 0)) (v y) +
        S x lam mu (v x - v y) by simp only [S, map_sub, LinearMap.sub_apply]; abel]
      exact (norm_add_le _ _).trans (by linarith)
    linarith [hpt lam mu, norm_sub_norm_le (S x lam mu (v x)) (S y lam mu (v y))]
  choose! c_x hc_pos r_x hr_pos hball using hopen_cover
  obtain ⟨t, hts, hcov⟩ := hΩ.isCompact_closure.elim_nhds_subcover
    (fun x ↦ Metric.ball x (r_x x)) (fun x hx ↦ Metric.ball_mem_nhds x (hr_pos x hx))
  refine ⟨sExt, hsExt_cd, ⋃ x ∈ t, Metric.ball x (r_x x),
    isOpen_biUnion fun _ _ ↦ isOpen_ball, hcov, fun Ωhat hsub ↦ isGlobalEllipticWith_iff.mpr
      ⟨isContDiffOnClosure_of_contDiff hsExt_cd _, fun y hy ↦ ?_⟩⟩
  obtain ⟨x, hxt, hy_ball⟩ := mem_iUnion₂.mp (hsub hy)
  refine ⟨c_x x ^ 2 / (‖v y‖ + 1), div_pos (sq_pos_of_pos (hc_pos x (hts x hxt))) (by positivity),
    fun lam mu ↦ (div_le_iff₀ (by positivity : 0 < ‖v y‖ + 1)).mpr ((pow_le_pow_left₀
      (hc_pos x (hts x hxt)).le (hball x (hts x hxt) y hy_ball lam mu) 2).trans
      ((sq_norm_toEuclideanLin_le (σ lam mu (rowVecToThin y 0)) (v y)).trans
        (mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _))))⟩

private lemma clampTwist_lip_strip {N : ℕ} {γ : SpatialVec N → SpatialVec N}
    (hγ : ContDiff ℝ 2 γ) {M_γ : ℝ} (hM₀ : ∀ x, ‖γ x‖ ≤ M_γ) (hM₁ : ∀ x, ‖fderiv ℝ γ x‖ ≤ M_γ)
    (hM₂ : ∀ x, ‖fderiv ℝ (fderiv ℝ γ) x‖ ≤ M_γ) {r₀ r : ℝ} (hr : 0 < r) (hrr₀ : r < r₀)
    (hr₀1 : r₀ ≤ 1) (hr₀ : r₀ * M_γ ≤ 1 / 2) :
    let P_c : ThinVec N → ThinVec N := fun z ↦ coordTwistMap γ (clampThin r hr.le z)
    let Q := coordUntwistMap γ r₀
    (∀ z, P_c z ∈ thinProd (univ : Set (SpatialVec N)) (Icc (-r) r)) ∧
    ∃ C_Q ≥ 0, (∀ z z', ‖P_c z - P_c z'‖ ≤ (2 + 2 * M_γ) * ‖z - z'‖) ∧
      (∀ w ∈ thinProd (univ : Set (SpatialVec N)) (Icc (-r) r),
        ‖fderiv ℝ Q w‖ ≤ C_Q ∧ ‖fderiv ℝ (fderiv ℝ Q) w‖ ≤ C_Q) ∧
      (∀ w₁ ∈ thinProd (univ : Set (SpatialVec N)) (Icc (-r) r),
        ∀ w₂ ∈ thinProd (univ : Set (SpatialVec N)) (Icc (-r) r),
          ‖fderiv ℝ Q w₁ - fderiv ℝ Q w₂‖ ≤ C_Q * ‖w₁ - w₂‖) := by
  have hM0 : 0 ≤ M_γ := (norm_nonneg _).trans (hM₀ 0)
  have hdγ := hγ.differentiable (by norm_num)
  have hdiffeo := coordTwistMap_diffeo hγ hM₀ hM₁ hM₂ hr hrr₀ hr₀1 hr₀
  have hQ_cd := hdiffeo.2.1
  obtain ⟨C_Q, hCQ, hDQ_b⟩ := hdiffeo.2.2.2
  have hPc_s (z) : coordTwistMap γ (clampThin r hr.le z) ∈
      thinProd (univ : Set (SpatialVec N)) (Icc (-r) r) := by
    rw [mem_thinProd_iff, coordTwistMap_snd]
    exact ⟨trivial, (mem_thinProd_iff.mp (clampThin_mem_strip hr.le z)).2⟩
  refine ⟨hPc_s, C_Q, hCQ, fun z z' ↦ ?_, hDQ_b, fun w₁ hw₁ w₂ hw₂ ↦ ?_⟩
  · refine ((convex_thinStrip r).norm_image_sub_le_of_norm_fderiv_le
      (fun w _ ↦ (hasFDerivAt_coordTwistMap (hdγ w.fst)).differentiableAt) (fun w hw ↦
        ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_)
      (clampThin_mem_strip hr.le z') (clampThin_mem_strip hr.le z)).trans
      (mul_le_mul_of_nonneg_left (norm_clampThin_sub_le hr.le z z') (by positivity))
    rw [(hasFDerivAt_coordTwistMap (hdγ w.fst)).fderiv, coordTwistDeriv_apply]
    let d := v.fst + w.snd • fderiv ℝ γ w.fst v.fst + v.snd • γ w.fst
    have h1 := norm_sq_rowVecToThin d v.snd
    have hws : |w.snd| ≤ 1 := (abs_le.mpr (mem_thinProd_iff.mp hw).2).trans (hrr₀.le.trans hr₀1)
    have hlin : ‖d‖ ≤ (1 + 2 * M_γ) * ‖v‖ := by
      have ha1 := norm_add_le (v.fst + w.snd • fderiv ℝ γ w.fst v.fst) (v.snd • γ w.fst)
      have ha2 := norm_add_le v.fst (w.snd • fderiv ℝ γ w.fst v.fst)
      rw [norm_smul, Real.norm_eq_abs] at ha1 ha2
      have ht1 : |w.snd| * ‖fderiv ℝ γ w.fst v.fst‖ ≤ 1 * (M_γ * ‖v‖) :=
        mul_le_mul hws ((fderiv ℝ γ w.fst).le_of_opNorm_le (hM₁ w.fst) v.fst |>.trans
          (mul_le_mul_of_nonneg_left (norm_fst_le_thinVec v) hM0)) (norm_nonneg _) zero_le_one
      have ht2 : |v.snd| * ‖γ w.fst‖ ≤ ‖v‖ * M_γ :=
        mul_le_mul (abs_snd_le_thinVec v) (hM₀ w.fst) (norm_nonneg _) (norm_nonneg _)
      dsimp only [d]; linarith [norm_fst_le_thinVec v]
    have htot : ‖rowVecToThin d v.snd‖ ≤ ‖d‖ + |v.snd| := by
      have hsq : ‖rowVecToThin d v.snd‖ ^ 2 ≤ (‖d‖ + |v.snd|) ^ 2 := by
        rw [h1, ← sq_abs v.snd]; nlinarith [norm_nonneg d, abs_nonneg v.snd]
      exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
    linarith [abs_snd_le_thinVec v]
  · exact (convex_thinStrip r).norm_image_sub_le_of_norm_fderiv_le (fun w hw ↦ ((hQ_cd.contDiffAt
      ((isOpen_thinStrip r₀).mem_nhds (mem_thinStrip_Ioo hrr₀ hw))).fderiv_right (m := 1)
      (by norm_num)).differentiableAt one_ne_zero) (fun w hw ↦ (hDQ_b w hw).2) hw₂ hw₁

private lemma pullback_strip_bounds {N k : ℕ} {L M : Type*}
    {γ : SpatialVec N → SpatialVec N} (hγ : ContDiff ℝ 2 γ) {M_γ : ℝ}
    (hM₀ : ∀ x, ‖γ x‖ ≤ M_γ) (hM₁ : ∀ x, ‖fderiv ℝ γ x‖ ≤ M_γ)
    (hM₂ : ∀ x, ‖fderiv ℝ (fderiv ℝ γ) x‖ ≤ M_γ) {r₀ r : ℝ} (hr : 0 < r) (hrr₀ : r < r₀)
    (hr₀1 : r₀ ≤ 1) (hr₀ : r₀ * M_γ ≤ 1 / 2)
    {σ : L → M → ThinVec N → Matrix (Fin k) (Fin (N + 1)) ℝ}
    {b : L → M → ThinVec N → ThinVec N} {c f : L → M → ThinVec N → ℝ}
    {C_F : ℝ} (hCF : 0 < C_F)
    (hbdd : ∀ z (lam : L) (mu : M), ‖σ lam mu z‖ ≤ C_F ∧ ‖b lam mu z‖ ≤ C_F ∧
      |c lam mu z| ≤ C_F ∧ |f lam mu z| ≤ C_F ∧ 0 ≤ c lam mu z)
    (hσ_lip : ∀ z z' (lam : L) (mu : M), ‖σ lam mu z - σ lam mu z'‖ ≤ C_F * ‖z - z'‖) :
    ∃ C_hat > 0,
      (∀ z (lam : L) (mu : M), ‖hatSigma γ r₀ r hr.le σ lam mu z‖ ≤ C_hat ∧
        ‖hatB γ r₀ r hr.le σ b lam mu z‖ ≤ C_hat ∧ |hatC γ r hr.le c lam mu z| ≤ C_hat ∧
        |hatF γ r hr.le f lam mu z| ≤ C_hat ∧ 0 ≤ hatC γ r hr.le c lam mu z) ∧
      (∀ z z' (lam : L) (mu : M),
        ‖hatSigma γ r₀ r hr.le σ lam mu z - hatSigma γ r₀ r hr.le σ lam mu z'‖ ≤
          C_hat * ‖z - z'‖) := by
  have hM0 : 0 ≤ M_γ := (norm_nonneg _).trans (hM₀ 0)
  obtain ⟨hPc_s, C_Q, hCQ, hPc_lip, hDQ_b, hDQ_lip⟩ :=
    clampTwist_lip_strip hγ hM₀ hM₁ hM₂ hr hrr₀ hr₀1 hr₀
  let Q := coordUntwistMap γ r₀
  let P_c : ThinVec N → ThinVec N := fun z ↦ coordTwistMap γ (clampThin r hr.le z)
  let L_P : ℝ := 2 + 2 * M_γ
  let C_hat := max (C_Q * C_F + C_Q * C_F ^ 2 + C_F) (C_Q * L_P * C_F + C_Q * C_F * L_P) + 1
  have hChat : 0 < C_hat := by positivity
  have hmax1 : C_Q * C_F + C_Q * C_F ^ 2 + C_F ≤ C_hat := (le_max_left _ _).trans (by linarith)
  have hmax2 : C_Q * L_P * C_F + C_Q * C_F * L_P ≤ C_hat := (le_max_right _ _).trans (by linarith)
  have hCF_le : C_F ≤ C_hat := by
    linarith [hmax1, mul_nonneg hCQ hCF.le, mul_nonneg hCQ (sq_nonneg C_F)]
  refine ⟨C_hat, hChat, fun z lam mu ↦ ⟨?_, ?_, ?_, ?_, ?_⟩, fun z z' lam mu ↦ ?_⟩
  · rw [hatSigma_apply]
    exact (norm_rowsToThinMatrix_comp_le _ _).trans (by
      linarith [hmax1, mul_le_mul (hDQ_b (P_c z) (hPc_s z)).1 (hbdd (P_c z) lam mu).1
        (norm_nonneg _) hCQ, mul_nonneg hCQ (sq_nonneg C_F)])
  · rw [hatB_apply]; refine (norm_add_le _ _).trans ?_
    have h1 := ((fderiv ℝ Q (P_c z)).le_of_opNorm_le (hDQ_b (P_c z) (hPc_s z)).1
      (b lam mu (P_c z))).trans (mul_le_mul_of_nonneg_left (hbdd (P_c z) lam mu).2.1 hCQ)
    have h2 : ‖∑ i : Fin k, fderiv ℝ (fderiv ℝ Q) (P_c z)
        (thinSplitEquiv N (WithLp.toLp 2 (σ lam mu (P_c z) i)))
        (thinSplitEquiv N (WithLp.toLp 2 (σ lam mu (P_c z) i)))‖ ≤ C_Q * C_F ^ 2 := by
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun i : Fin k ↦
        C_Q * ‖thinSplitEquiv N (WithLp.toLp 2 (σ lam mu (P_c z) i))‖ ^ 2) fun i _ ↦
        ((fderiv ℝ (fderiv ℝ Q) (P_c z) _).le_of_opNorm_le
          ((fderiv ℝ (fderiv ℝ Q)
            (P_c z)).le_of_opNorm_le (hDQ_b (P_c z) (hPc_s z)).2 _) _).trans_eq
          (by ring)).trans ?_)
      rw [← Finset.mul_sum, sum_norm_sq_row_eq_frobenius]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
        (hbdd (P_c z) lam mu).1 2) hCQ
    linarith [hmax1, hCF]
  · rw [hatC_apply]; exact (hbdd (P_c z) lam mu).2.2.1.trans hCF_le
  · rw [hatF_apply]; exact (hbdd (P_c z) lam mu).2.2.2.1.trans hCF_le
  · rw [hatC_apply]; exact (hbdd (P_c z) lam mu).2.2.2.2
  · let row w i := thinSplitEquiv N (WithLp.toLp 2 (σ lam mu (P_c w) i))
    rw [hatSigma_apply, hatSigma_apply, rowsToThinMatrix_sub, show (fun i ↦
        fderiv ℝ Q (P_c z) (row z i) - fderiv ℝ Q (P_c z') (row z' i)) =
        (fun i ↦ (fderiv ℝ Q (P_c z) - fderiv ℝ Q (P_c z')) (row z i) + fderiv ℝ Q (P_c z')
          (thinSplitEquiv N (WithLp.toLp 2 ((σ lam mu (P_c z) - σ lam mu (P_c z')) i)))) from
        funext fun i ↦ by rw [← thinRow_sub, sub_apply, map_sub]; abel, ← rowsToThinMatrix_add]
    have ht1 := (norm_rowsToThinMatrix_comp_le (fderiv ℝ Q (P_c z) - fderiv ℝ Q (P_c z')) _).trans
      (mul_le_mul ((hDQ_lip (P_c z) (hPc_s z) (P_c z') (hPc_s z')).trans
        (mul_le_mul_of_nonneg_left (hPc_lip z z') hCQ)) (hbdd (P_c z) lam mu).1
        (norm_nonneg _) (mul_nonneg hCQ (mul_nonneg (by positivity) (norm_nonneg _))))
    have ht2 := (norm_rowsToThinMatrix_comp_le (fderiv ℝ Q (P_c z')) _).trans (mul_le_mul
      (hDQ_b (P_c z') (hPc_s z')).1 ((hσ_lip (P_c z) (P_c z') lam mu).trans
        (mul_le_mul_of_nonneg_left (hPc_lip z z') hCF.le)) (norm_nonneg _) hCQ)
    exact (norm_add_le _ _).trans (((add_le_add ht1 ht2).trans_eq (by ring)).trans
      (mul_le_mul_of_nonneg_right hmax2 (norm_nonneg _)))

private lemma norm_fst_le_of_twist_eq {N : ℕ} {γ : SpatialVec N → SpatialVec N}
    {M_γ r₀ : ℝ} (hM₀ : ∀ x, ‖γ x‖ ≤ M_γ) (hM₁ : ∀ x, ‖fderiv ℝ γ x‖ ≤ M_γ)
    (hr₀ : r₀ * M_γ ≤ 1 / 2) {sgn C_γ : ℝ} (hsgn1 : |sgn| ≤ 1)
    {x : SpatialVec N} {y' : ℝ} (hy'_r0 : |y'| ≤ r₀)
    {w_fst g_fst : SpatialVec N}
    (hwfst : w_fst + y' • fderiv ℝ γ x w_fst + sgn • γ x = g_fst)
    (hga : ‖g_fst - sgn • γ (x + y' • γ x)‖ ≤ C_γ * |y'|)
    (hγ_diff : ‖γ (x + y' • γ x) - γ x‖ ≤ M_γ ^ 2 * |y'|) :
    ‖w_fst‖ ≤ 2 * (C_γ + M_γ ^ 2) * |y'| := by
  have hM0 : 0 ≤ M_γ := (norm_nonneg _).trans (hM₀ 0)
  have hgap : ‖g_fst - sgn • γ x‖ ≤ (C_γ + M_γ ^ 2) * |y'| := by
    rw [show g_fst - sgn • γ x =
      (g_fst - sgn • γ (x + y' • γ x)) + sgn • (γ (x + y' • γ x) - γ x) by
      rw [smul_sub]; abel]
    have hsm : ‖sgn • (γ (x + y' • γ x) - γ x)‖ ≤ M_γ ^ 2 * |y'| := by
      rw [norm_smul, Real.norm_eq_abs]
      exact (mul_le_mul hsgn1 hγ_diff (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    exact (norm_add_le _ _).trans (by linarith)
  have hlin : ‖y' • fderiv ℝ γ x w_fst‖ ≤ (1 / 2) * ‖w_fst‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    calc |y'| * ‖fderiv ℝ γ x w_fst‖
        ≤ |y'| * (M_γ * ‖w_fst‖) := mul_le_mul_of_nonneg_left
            ((fderiv ℝ γ x).le_of_opNorm_le (hM₁ x) w_fst) (abs_nonneg _)
      _ = (|y'| * M_γ) * ‖w_fst‖ := by ring
      _ ≤ (1 / 2) * ‖w_fst‖ := mul_le_mul_of_nonneg_right
            ((mul_le_mul_of_nonneg_right hy'_r0 hM0).trans hr₀) (norm_nonneg _)
  have h1 := norm_sub_le (g_fst - sgn • γ x) (y' • fderiv ℝ γ x w_fst)
  rw [show g_fst - sgn • γ x - y' • fderiv ℝ γ x w_fst = w_fst by rw [← hwfst]; abel] at h1
  linarith

private lemma hatGamma_asymp_one {N : ℕ} {γ : SpatialVec N → SpatialVec N}
    (hγ : ContDiff ℝ 2 γ) {M_γ : ℝ} (hM₀ : ∀ x, ‖γ x‖ ≤ M_γ) (hM₁ : ∀ x, ‖fderiv ℝ γ x‖ ≤ M_γ)
    (hM₂ : ∀ x, ‖fderiv ℝ (fderiv ℝ γ) x‖ ≤ M_γ) {r₀ r : ℝ} (hr : 0 < r) (hrr₀ : r < r₀)
    (hr₀1 : r₀ ≤ 1) (hr₀ : r₀ * M_γ ≤ 1 / 2) {γb : ThinVec N → ThinVec N} {sgn C_γ : ℝ}
    (hCγ : 0 ≤ C_γ) (hsgn1 : |sgn| ≤ 1) (hgsnd : ∀ z, (γb z).snd = sgn)
    (hga : ∀ x y, ‖(γb (rowVecToThin x y)).fst - sgn • γ x‖ ≤ C_γ * |y|)
    (x : SpatialVec N) (y : ℝ) :
    ‖(hatGamma γ r₀ r hr.le γb sgn (rowVecToThin x y)).fst‖ ≤ 2 * (C_γ + M_γ ^ 2) * |y| := by
  have hM0 : 0 ≤ M_γ := (norm_nonneg _).trans (hM₀ 0)
  have hdγ := hγ.differentiable (by norm_num)
  let z' := clampThin r hr.le (rowVecToThin x y)
  have hz'_fst : z'.fst = x := by simp [z', clampThin_apply]
  have hy'_mem : z'.snd ∈ Icc (-r) r := (mem_thinProd_iff.mp (clampThin_mem_strip hr.le _)).2
  have hy'_le : |z'.snd| ≤ |y| := by
    simpa [z', rowVecToThin_snd] using abs_clampThin_snd_le hr.le (rowVecToThin x y)
  have hPz'_eq : coordTwistMap γ z' = rowVecToThin (x + z'.snd • γ x) z'.snd := by
    rw [coordTwistMap_apply, hz'_fst]
  have hcomp := fderiv_coordTwistMap_comp_untwist hγ hM₀ hM₁ hM₂ hr hrr₀ hr₀1 hr₀
    (mem_thinProd_iff.mpr ⟨trivial, Icc_subset_Ioo (neg_lt_neg hrr₀) hrr₀ hy'_mem⟩)
    (γb (coordTwistMap γ z'))
  have hwsnd : (fderiv ℝ (coordUntwistMap γ r₀) (coordTwistMap γ z')
      (γb (coordTwistMap γ z'))).snd = sgn := by
    have h := congrArg (fun p : ThinVec N ↦ p.snd) hcomp
    rwa [coordTwistDeriv_apply, rowVecToThin_snd, hgsnd _] at h
  have hwfst : (fderiv ℝ (coordUntwistMap γ r₀) (coordTwistMap γ z')
      (γb (coordTwistMap γ z'))).fst +
      z'.snd • fderiv ℝ γ x (fderiv ℝ (coordUntwistMap γ r₀) (coordTwistMap γ z')
        (γb (coordTwistMap γ z'))).fst +
      sgn • γ x = (γb (coordTwistMap γ z')).fst := by
    have h := congrArg (fun p : ThinVec N ↦ p.fst) hcomp
    rwa [coordTwistDeriv_apply, rowVecToThin_fst, hz'_fst, hwsnd] at h
  have hγ_diff : ‖γ (x + z'.snd • γ x) - γ x‖ ≤ M_γ ^ 2 * |z'.snd| := by
    refine (convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun u _ ↦ hdγ u)
      (fun u _ ↦ hM₁ u) (mem_univ x) (mem_univ (x + z'.snd • γ x))).trans ?_
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, mul_comm |z'.snd|, sq, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hM₀ x) (abs_nonneg _)) hM0
  rw [hatGamma_apply, rowVecToThin_fst]
  exact (norm_fst_le_of_twist_eq hM₀ hM₁ hr₀ hsgn1 ((abs_le.mpr hy'_mem).trans hrr₀.le)
    hwfst (by rw [hPz'_eq]; exact hga _ _) hγ_diff).trans
    (mul_le_mul_of_nonneg_left hy'_le (by positivity))

private lemma hatBeta_asymp_one {N : ℕ} {γ : SpatialVec N → SpatialVec N}
    {M_γ r : ℝ} (hr : 0 < r) (hM₀ : ∀ x, ‖γ x‖ ≤ M_γ)
    {βb : ThinVec N → ℝ} {β₀ : SpatialVec N → ℝ} {sgn M_β0 C_β : ℝ}
    (hCβ : 0 ≤ C_β) (hsgn1 : |sgn| ≤ 1)
    (hβ₀_lip : ∀ x x', |β₀ x - β₀ x'| ≤ M_β0 * ‖x - x'‖)
    (hba : ∀ x y, |βb (rowVecToThin x y) - sgn * β₀ x| ≤ C_β * |y|)
    (x : SpatialVec N) (y : ℝ) :
    |hatBeta γ r hr.le βb (rowVecToThin x y) - sgn * β₀ x| ≤ (C_β + max M_β0 0 * M_γ) * |y| := by
  have hM0 : 0 ≤ M_γ := (norm_nonneg _).trans (hM₀ 0)
  have hMβ0' : 0 ≤ max M_β0 0 := le_max_right _ _
  let z' := clampThin r hr.le (rowVecToThin x y)
  have hz'_fst : z'.fst = x := by simp [z', clampThin_apply]
  have hy'_le : |z'.snd| ≤ |y| := by
    simpa [z', rowVecToThin_snd] using abs_clampThin_snd_le hr.le (rowVecToThin x y)
  have hPz'_eq : coordTwistMap γ z' = rowVecToThin (x + z'.snd • γ x) z'.snd := by
    rw [coordTwistMap_apply, hz'_fst]
  have hβ₀_diff : |β₀ (x + z'.snd • γ x) - β₀ x| ≤ max M_β0 0 * M_γ * |z'.snd| := by
    refine ((hβ₀_lip _ x).trans (mul_le_mul_of_nonneg_right (le_max_left M_β0 0)
      (norm_nonneg _))).trans ?_
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, mul_comm |z'.snd|, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hM₀ x) hMβ0') (abs_nonneg _)
  rw [show hatBeta γ r hr.le βb (rowVecToThin x y) - sgn * β₀ x =
      (βb (rowVecToThin (x + z'.snd • γ x) z'.snd) - sgn * β₀ (x + z'.snd • γ x)) +
        sgn * (β₀ (x + z'.snd • γ x) - β₀ x) by
    dsimp only [z']; rw [hatBeta_apply, hPz'_eq]; ring]
  have hsgn_d : |sgn * (β₀ (x + z'.snd • γ x) - β₀ x)| ≤ max M_β0 0 * M_γ * |z'.snd| := by
    rw [abs_mul]
    exact (mul_le_mul hsgn1 hβ₀_diff (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  exact ((abs_add_le _ _).trans (by linarith [hba (x + z'.snd • γ x) z'.snd])).trans
    (mul_le_mul_of_nonneg_left hy'_le (by positivity))

private lemma isGlobalEllipticWith_hatSigma_aux {N k : ℕ} {L M : Type*}
    {γ : SpatialVec N → SpatialVec N} (hγ : ContDiff ℝ 2 γ) {M_γ : ℝ}
    (hM₀ : ∀ x, ‖γ x‖ ≤ M_γ) (hM₁ : ∀ x, ‖fderiv ℝ γ x‖ ≤ M_γ)
    (hM₂ : ∀ x, ‖fderiv ℝ (fderiv ℝ γ) x‖ ≤ M_γ) {r₀ r : ℝ} (hr : 0 < r)
    (hrr₀ : r < r₀) (hr₀1 : r₀ ≤ 1) (hr₀ : r₀ * M_γ ≤ 1 / 2)
    {Ωhat : Set (SpatialVec N)} {σ : L → M → ThinVec N → Matrix (Fin k) (Fin (N + 1)) ℝ}
    {C_F : ℝ} (hCF : 0 < C_F)
    (hσ_bdd : ∀ x ∈ closure Ωhat, ∀ (lam : L) (mu : M), ‖σ lam mu (rowVecToThin x 0)‖ ≤ C_F)
    {s : SpatialVec N → ℝ} (hglob : IsGlobalEllipticWith Ωhat σ γ s) :
    IsGlobalEllipticWith Ωhat (hatSigma γ r₀ r hr.le σ) 0 s := by
  obtain ⟨hs_cd, hglob_pt⟩ := isGlobalEllipticWith_iff.mp hglob
  refine isGlobalEllipticWith_iff.mpr ⟨hs_cd, fun x hx ↦ ?_⟩
  obtain ⟨c_x, hcx_pos, hcx⟩ := hglob_pt x hx
  let z₀ := rowVecToThin x 0
  let v_hat := (thinSplitEquiv N).symm
    (rowVecToThin (∇ s x) (-⟪∇ s x, (0 : SpatialVec N → SpatialVec N) x⟫_ℝ))
  let v := (thinSplitEquiv N).symm (rowVecToThin (∇ s x) (-⟪∇ s x, γ x⟫_ℝ))
  have hvec_eq (lam : L) (mu : M) :
      Matrix.toEuclideanLin (hatSigma γ r₀ r hr.le σ lam mu z₀) v_hat =
        Matrix.toEuclideanLin (σ lam mu z₀) v := by
    apply WithLp.ofLp_injective 2; ext i
    have hrow (A : Matrix (Fin k) (Fin (N + 1)) ℝ) (w) : (Matrix.toEuclideanLin A w).ofLp i =
        ⟪thinSplitEquiv N (WithLp.toLp 2 (A i)), thinSplitEquiv N w⟫_ℝ := by
      rw [thinSplitEquiv_inner]; simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply,
        Matrix.mulVec, dotProduct, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
      exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    rw [hrow, hrow, hatSigma_apply, clampThin_eq_self hr.le (by simpa [z₀, rowVecToThin_snd] using
      hr.le)]; dsimp only [z₀, v_hat, v]
    rw [coordTwistMap_zero_snd, thinSplitEquiv_rowsToThinMatrix_row]
    simp only [LinearIsometryEquiv.apply_symm_apply, Pi.zero_apply, inner_zero_right, neg_zero]
    let u := thinSplitEquiv N (WithLp.toLp 2 (σ lam mu (rowVecToThin x 0) i))
    let u' := fderiv ℝ (coordUntwistMap γ r₀) (rowVecToThin x 0) u
    have hc : coordTwistDeriv γ (rowVecToThin x 0) u' = u := by
      simpa only [coordTwistMap_zero_snd] using fderiv_coordTwistMap_comp_untwist hγ hM₀ hM₁ hM₂
        hr hrr₀ hr₀1 hr₀ (z := rowVecToThin x 0) (mem_thinProd_iff.mpr ⟨trivial, mem_Ioo.mpr
          ⟨by rw [rowVecToThin_snd]; linarith, by rw [rowVecToThin_snd]; linarith⟩⟩) u
    have hsnd : u'.snd = u.snd := by
      have h := congrArg (fun p : ThinVec N ↦ p.snd) hc
      rwa [coordTwistDeriv_apply, rowVecToThin_snd] at h
    have hfst : u'.fst = u.fst - u.snd • γ x := eq_sub_of_add_eq (by
      have h := congrArg (fun p : ThinVec N ↦ p.fst) hc; rwa [coordTwistDeriv_apply,
        rowVecToThin_fst, rowVecToThin_snd, rowVecToThin_fst, zero_smul, add_zero, hsnd] at h)
    change ⟪u', rowVecToThin (∇ s x) 0⟫_ℝ = ⟪u, rowVecToThin (∇ s x) (-⟪∇ s x, γ x⟫_ℝ)⟫_ℝ
    rw [← rowVecToThin_fst_snd u', ← rowVecToThin_fst_snd u, inner_rowVecToThin,
      inner_rowVecToThin, hfst, hsnd, inner_sub_left, real_inner_smul_left, real_inner_comm (γ x)]
    ring
  refine ⟨(c_x / C_F) ^ 2 / (‖v_hat‖ + 1), div_pos (sq_pos_of_pos (div_pos hcx_pos hCF))
    (by positivity), fun lam mu ↦ ?_⟩
  rw [div_le_iff₀ (by positivity : 0 < ‖v_hat‖ + 1)]
  have hfac : c_x / C_F ≤ ‖Matrix.toEuclideanLin (hatSigma γ r₀ r hr.le σ lam mu z₀) v_hat‖ := by
    rw [hvec_eq, div_le_iff₀ hCF]; exact (hcx lam mu).trans ((norm_transpose_mul_self_le
      (σ lam mu z₀) v).trans ((mul_le_mul_of_nonneg_right (hσ_bdd x hx lam mu)
      (norm_nonneg _)).trans_eq (mul_comm _ _)))
  exact (pow_le_pow_left₀ (div_pos hcx_pos hCF).le hfac 2).trans
    ((sq_norm_toEuclideanLin_le (hatSigma γ r₀ r hr.le σ lam mu z₀) v_hat).trans
      (mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)))

private theorem exists_strictBarriers_graph_step1_of_bdd {N k : ℕ} {L M : Type*}
    [Nonempty L] [Nonempty M] {Ω : Set (SpatialVec N)} (hbdd : Bornology.IsBounded Ω)
    {σ : L → M → ThinVec N → Matrix (Fin k) (Fin (N + 1)) ℝ}
    {b : L → M → ThinVec N → ThinVec N} {c f : L → M → ThinVec N → ℝ}
    {C_F : ℝ} (hCF : 0 < C_F)
    (hbdd_coeff : ∀ z ∈ thinProd (closure Ω) (Icc (-1 : ℝ) 1), ∀ (lam : L) (mu : M),
      ‖σ lam mu z‖ ≤ C_F ∧ ‖b lam mu z‖ ≤ C_F ∧ |c lam mu z| ≤ C_F ∧ |f lam mu z| ≤ C_F)
    (hσ_lip : ∀ z ∈ thinProd (closure Ω) (Icc (-1 : ℝ) 1),
      ∀ z' ∈ thinProd (closure Ω) (Icc (-1 : ℝ) 1), ∀ (lam : L) (mu : M),
        ‖σ lam mu z - σ lam mu z'‖ ≤ C_F * ‖z - z'‖)
    (hc_nonneg : IsCoeffNonneg Ω c)
    {γ₀ : SpatialVec N → SpatialVec N} {s : SpatialVec N → ℝ}
    (hglob : IsGlobalEllipticWith Ω σ γ₀ s) (hγ₀ : ∀ x ∈ closure Ω, γ₀ x = 0)
    {β₀ : SpatialVec N → ℝ} (hβ₀ : IsContDiffOnClosure 2 β₀ (closure Ω))
    {γPlus γMinus : ThinVec N → ThinVec N} {βPlus βMinus : ThinVec N → ℝ}
    {C_γ C_β : ℝ}
    (hγ_snd : ∀ z ∈ thinProd (closure Ω) (Icc (-1 : ℝ) 1), (γPlus z).snd = 1 ∧ (γMinus z).snd = -1)
    (hasymp : ∀ x ∈ closure Ω, ∀ y ∈ Icc (-1 : ℝ) 1,
      ‖(γPlus (rowVecToThin x y)).fst‖ ≤ C_γ * |y| ∧
      ‖(γMinus (rowVecToThin x y)).fst‖ ≤ C_γ * |y| ∧
      |βPlus (rowVecToThin x y) - β₀ x| ≤ C_β * |y| ∧
      |βMinus (rowVecToThin x y) + β₀ x| ≤ C_β * |y|)
    {gEpsMinus gEpsPlus : ℝ → SpatialVec N → ℝ}
    {ε₀ δ_g C_g : ℝ} (hε₀ : 0 < ε₀) (hδ_g : 0 < δ_g)
    {h : SpatialVec N → ℝ} (hh : IsContDiffOnClosure 2 h (closure Ω))
    (hg_cont : ∀ ε ∈ Ioo 0 ε₀,
      ContinuousOn (gEpsMinus ε) (closure Ω) ∧ ContinuousOn (gEpsPlus ε) (closure Ω))
    (hg_sep : ∀ ε ∈ Ioo 0 ε₀, ∀ x ∈ closure Ω,
      gEpsMinus ε x + δ_g * ε ≤ ε * h x ∧ ε * h x ≤ gEpsPlus ε x - δ_g * ε)
    (hg_bdd : ∀ ε ∈ Ioo 0 ε₀, ∀ x ∈ closure Ω,
      |gEpsMinus ε x| ≤ C_g * ε ∧ |gEpsPlus ε x| ≤ C_g * ε) :
    ∃ r ∈ Ioo (0 : ℝ) 1, ∃ ε₁ ∈ Ioo (0 : ℝ) ε₀, ∃ C > 0,
      ∃ wBar wSub : ℝ → ThinVec N → ℝ,
        ∀ ε ∈ Ioo 0 ε₁,
          IsContDiffOnClosure 2 (wBar ε) (thinProd (closure Ω) (Icc (-r) r)) ∧
          IsContDiffOnClosure 2 (wSub ε) (thinProd (closure Ω) (Icc (-r) r)) ∧
          (∀ z ∈ graphTopBoundary Ω (gEpsPlus ε),
            0 < ⟪γPlus z, ∇ (wBar ε) z⟫_ℝ - βPlus z) ∧
          (∀ z ∈ graphBottomBoundary Ω (gEpsMinus ε),
            0 < ⟪γMinus z, ∇ (wBar ε) z⟫_ℝ - βMinus z) ∧
          (∀ z ∈ closure (graphThinDomain Ω (gEpsMinus ε) (gEpsPlus ε)),
            0 < bellmanIsaacsOp σ b c f z (wBar ε z) (∇ (wBar ε) z)
              (TauCeti.hessianOperator (wBar ε) z)) ∧
          (∀ z ∈ graphTopBoundary Ω (gEpsPlus ε),
            ⟪γPlus z, ∇ (wSub ε) z⟫_ℝ - βPlus z < 0) ∧
          (∀ z ∈ graphBottomBoundary Ω (gEpsMinus ε),
            ⟪γMinus z, ∇ (wSub ε) z⟫_ℝ - βMinus z < 0) ∧
          (∀ z ∈ closure (graphThinDomain Ω (gEpsMinus ε) (gEpsPlus ε)),
            bellmanIsaacsOp σ b c f z (wSub ε z) (∇ (wSub ε) z)
              (TauCeti.hessianOperator (wSub ε) z) < 0) ∧
          (∀ z ∈ thinProd (closure Ω) (Icc (-r) r),
            -C < wSub ε z ∧ wSub ε z < wBar ε z ∧ wBar ε z < C) := by
  have hmod_id : IsUniformModulus (fun t : ℝ ↦ max 0 t) := by
    have h0 : ContinuousAt (fun t : ℝ ↦ max 0 t) 0 :=
      (continuous_const.max continuous_id).continuousAt
    exact isUniformModulus_iff.mpr ⟨by simp, fun _ _ ↦ le_max_left _ _,
      fun _ _ _ _ hab ↦ max_le_max le_rfl hab,
      by simpa using h0.tendsto.mono_left nhdsWithin_le_nhds⟩
  have hreg_aux : IsBellmanIsaacsRegular Ω σ (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0)
      C_F (fun t ↦ max 0 t) := isBellmanIsaacsRegular_iff.mpr
    ⟨hCF, hmod_id, fun lam mu ↦ ⟨Metric.continuousOn_iff.mpr fun z hz ε hε ↦
        ⟨ε / C_F, div_pos hε hCF, fun z' hz' hd ↦ by
          rw [dist_eq_norm] at hd ⊢
          exact (hσ_lip z' hz' z hz lam mu).trans_lt ((mul_lt_mul_of_pos_left hd hCF).trans_eq
            (mul_div_cancel₀ ε hCF.ne'))⟩,
      continuousOn_const, continuousOn_const, continuousOn_const⟩,
      fun z hz lam mu ↦ ⟨(hbdd_coeff z hz lam mu).1, by simp [hCF.le], by simp [hCF.le],
        by simp [hCF.le]⟩,
      fun z hz z' hz' lam mu ↦ ⟨hσ_lip z hz z' hz' lam mu,
        by rw [sub_self, norm_zero]; positivity,
        by rw [sub_self, abs_zero]; exact le_max_left _ _,
        by rw [sub_self, abs_zero]; exact le_max_left _ _⟩⟩
  rcases (closure Ω).eq_empty_or_nonempty with hempty | _
  · refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ε₀ / 2, ⟨half_pos hε₀, half_lt_self hε₀⟩,
      1, zero_lt_one, fun _ _ ↦ 0, fun _ _ ↦ 0, fun ε hε ↦ ?_⟩
    have hcl := closure_graphThinDomain_eq (hg_cont ε ⟨hε.1, hε.2.trans (half_lt_self hε₀)⟩).1
      (hg_cont ε ⟨hε.1, hε.2.trans (half_lt_self hε₀)⟩).2 fun x hx ↦ (hempty ▸ hx).elim
    refine ⟨isContDiffOnClosure_of_contDiff contDiff_const _,
      isContDiffOnClosure_of_contDiff contDiff_const _,
      fun z hz ↦ (hempty ▸ (mem_graphTopBoundary_iff.mp hz).1).elim,
      fun z hz ↦ (hempty ▸ (mem_graphBottomBoundary_iff.mp hz).1).elim,
      fun z hz ↦ by rw [hcl] at hz; exact (hempty ▸ hz.1).elim,
      fun z hz ↦ (hempty ▸ (mem_graphTopBoundary_iff.mp hz).1).elim,
      fun z hz ↦ (hempty ▸ (mem_graphBottomBoundary_iff.mp hz).1).elim,
      fun z hz ↦ by rw [hcl] at hz; exact (hempty ▸ hz.1).elim,
      fun z hz ↦ (hempty ▸ (mem_thinProd_iff.mp hz).1).elim⟩
  obtain ⟨s₁, r₁, hr₁, hs₁, hs₁_nn, hs₁_ell⟩ :=
    exists_scaled_potential_of_gammaZero_eq_zero hbdd hreg_aux hglob hγ₀
  obtain ⟨U₁, hU₁, hKU₁, hs₁U⟩ := isContDiffOnClosure_iff.mp hs₁
  obtain ⟨U₂, hU₂, hKU₂, hβ₀U⟩ := isContDiffOnClosure_iff.mp hβ₀
  obtain ⟨U₃, hU₃, hKU₃, hhU⟩ := isContDiffOnClosure_iff.mp hh
  let U : Set (SpatialVec N) := U₁ ∩ (U₂ ∩ U₃)
  have hU_open : IsOpen U := hU₁.inter (hU₂.inter hU₃)
  have hKU : closure Ω ⊆ U := fun x hx ↦ ⟨hKU₁ hx, hKU₂ hx, hKU₃ hx⟩
  have hs₁U' : ContDiffOn ℝ 2 s₁ U := hs₁U.mono inter_subset_left
  have hβ₀U' : ContDiffOn ℝ 2 β₀ U := hβ₀U.mono (inter_subset_right.trans inter_subset_left)
  have hhU' : ContDiffOn ℝ 2 h U := hhU.mono (inter_subset_right.trans inter_subset_right)
  have hK_comp : IsCompact (closure Ω) := hbdd.isCompact_closure
  have hcd_bds {f : SpatialVec N → ℝ} (hfU : ContDiffOn ℝ 2 f U) :
      ∃ M ≥ (1 : ℝ), (∀ x ∈ closure Ω, |f x| ≤ M) ∧ (∀ x ∈ closure Ω, ‖∇ f x‖ ≤ M) ∧
        (∀ x ∈ closure Ω, ‖TauCeti.hessianOperator f x‖ ≤ M) := by
    obtain ⟨B1, hB1⟩ := hK_comp.exists_bound_of_continuousOn (hfU.continuousOn.mono hKU)
    obtain ⟨B2, hB2⟩ := hK_comp.exists_bound_of_continuousOn fun x hx ↦
      ((hfU.contDiffAt (hU_open.mem_nhds (hKU hx))).gradient_right (m := 1)
        (by norm_num)).continuousAt.continuousWithinAt
    obtain ⟨B3, hB3⟩ := hK_comp.exists_bound_of_continuousOn fun x hx ↦
      ((hfU.contDiffAt (hU_open.mem_nhds (hKU hx))).contDiffAt_hessianOperator (m := 0)
        le_rfl).continuousAt.continuousWithinAt
    refine ⟨max (max B1 (max B2 B3)) 1, le_max_right _ _,
      fun x hx ↦ (Real.norm_eq_abs _ ▸ hB1 x hx).trans ((le_max_left _ _).trans (le_max_left _ _)),
      fun x hx ↦ (hB2 x hx).trans
        ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))),
      fun x hx ↦ (hB3 x hx).trans
        ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _)))⟩
  obtain ⟨M_s1, hMs1, hs1_b, hDs1_b, hHs1_b⟩ := hcd_bds hs₁U'
  obtain ⟨M_b0, hMb0, hb0_b, hDb0_b, hHb0_b⟩ := hcd_bds hβ₀U'
  obtain ⟨M_h, hMh, hh_b, hDh_b, hHh_b⟩ := hcd_bds hhU'
  let K_γ : ℝ := max C_γ 0
  let K_β : ℝ := max C_β 0
  let K_g : ℝ := max C_g 1
  have hKg : 1 ≤ K_g := le_max_right _ _
  let B_b0 : ℝ := K_γ * K_g * (M_s1 + M_b0 + 2 * (K_g + M_h) * M_h) + K_β * K_g
  let B_b2 : ℝ := K_γ * K_g * (K_g + M_h) ^ 2 * M_s1
  let Λ₀ : ℝ := max 1 ((B_b0 + 2) / (2 * δ_g))
  have hΛ₀ : 1 ≤ Λ₀ := le_max_left _ _
  let δ₀ : ℝ := min (1 / 2 : ℝ) (1 / (B_b2 * Λ₀ + 1))
  have hδ₀ : 0 < δ₀ := lt_min (by norm_num) (by positivity)
  let K_hess : ℝ := M_s1 + 3 * M_b0 + (K_g + M_h) ^ 2 * M_s1 ^ 2 +
    (K_g + M_h) ^ 2 * M_s1 + 4 * (K_g + M_h) * M_s1 * (1 + M_h) +
    2 * (K_g + M_h) * M_h + 2 * Λ₀ * (1 + M_h) ^ 2
  let K_grad : ℝ := M_s1 + 2 * M_b0 + (K_g + M_h) ^ 2 * M_s1 + 2 * (K_g + M_h) * M_h +
    2 * (K_g + M_h)
  let α₀ : ℝ := max 1 (C_F ^ 2 * K_hess + C_F * K_grad + C_F + 1)
  have hα₀ : 1 ≤ α₀ := le_max_left _ _
  let C_α : ℝ := Real.exp (α₀ * M_s1)
  let C_D : ℝ := M_b0 + 2
  let r : ℝ := min r₁ (1 / 2 : ℝ)
  have hr_mem : r ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_min hr₁.1 (by norm_num), (min_le_right _ _).trans_lt (by norm_num)⟩
  let ε₁ : ℝ := min (ε₀ / 2) (min (δ₀ / (α₀ ^ 2 * Λ₀)) (min (r / K_g) 1))
  have hε₁_mem : ε₁ ∈ Ioo (0 : ℝ) ε₀ :=
    ⟨lt_min (half_pos hε₀)
      (lt_min (div_pos hδ₀ (by positivity))
        (lt_min (div_pos hr_mem.1 (by positivity)) zero_lt_one)),
      (min_le_left _ _).trans_lt (half_lt_self hε₀)⟩
  let C : ℝ := C_D + C_α + M_b0 + α₀ * Λ₀ * C_α * (1 + M_h) ^ 2 + 1
  refine ⟨r, hr_mem, ε₁, hε₁_mem, C, by positivity,
    fun ε ↦ step1UpperBarrier s₁ β₀ h α₀ Λ₀ C_D C_α ε,
    fun ε ↦ step1LowerBarrier s₁ β₀ h α₀ Λ₀ C_D C_α ε,
    fun ε hε ↦ ?_⟩
  have hε_eps0 : ε ∈ Ioo 0 ε₀ := ⟨hε.1, hε.2.trans hε₁_mem.2⟩
  have hεα2Λ_δ0 : ε * (α₀ ^ 2 * Λ₀) ≤ δ₀ := (le_div_iff₀ (by positivity)).mp
    (hε.2.le.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hεαΛ : ε * α₀ ^ 2 * Λ₀ ≤ 1 := by
    linarith [hεα2Λ_δ0, min_le_left (1 / 2 : ℝ) (1 / (B_b2 * Λ₀ + 1)),
      show ε * α₀ ^ 2 * Λ₀ = ε * (α₀ ^ 2 * Λ₀) by ring]
  have hKgε_r : K_g * ε ≤ r := by
    rw [mul_comm]; exact (le_div_iff₀ (by positivity)).mp (hε.2.le.trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hε1 : ε ≤ 1 := hε.2.le.trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hΛ₀_bdy : 2 ≤ 2 * δ_g * Λ₀ - B_b0 := by
    have := (div_le_iff₀ (by positivity : 0 < 2 * δ_g)).mp
      (le_max_right 1 ((B_b0 + 2) / (2 * δ_g)))
    linarith
  have hα₀_bdy : B_b2 * (ε * α₀) * Λ₀ ≤ 1 := by
    have h1 : δ₀ * (B_b2 * Λ₀ + 1) ≤ 1 :=
      (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    have h2 : ε * α₀ ≤ δ₀ := by
      have h1' : 1 ≤ α₀ * Λ₀ := one_le_mul_of_one_le_of_one_le hα₀ hΛ₀
      calc ε * α₀ = (ε * α₀) * 1 := (mul_one _).symm
        _ ≤ (ε * α₀) * (α₀ * Λ₀) :=
            mul_le_mul_of_nonneg_left h1' (mul_nonneg hε.1.le (by positivity))
        _ = ε * (α₀ ^ 2 * Λ₀) := by ring
        _ ≤ δ₀ := hεα2Λ_δ0
    have : 0 ≤ B_b2 * Λ₀ := by positivity
    nlinarith [show 0 ≤ δ₀ by positivity]
  have hχ_ge : ∀ x ∈ closure Ω, 1 ≤ step1Chi s₁ α₀ x := fun x hx ↦ by
    rw [step1Chi_apply]; exact Real.one_le_exp (mul_nonneg (by positivity) (hs₁_nn x hx))
  have hχ_le : ∀ x ∈ closure Ω, step1Chi s₁ α₀ x ≤ C_α := fun x hx ↦ by
    rw [step1Chi_apply]; dsimp [C_α]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      ((le_abs_self _).trans (hs1_b x hx)) (by positivity))
  have hhasymp_K : ∀ x ∈ closure Ω, ∀ y ∈ Icc (-1 : ℝ) 1,
      ‖(γPlus (rowVecToThin x y)).fst‖ ≤ K_γ * |y| ∧
      ‖(γMinus (rowVecToThin x y)).fst‖ ≤ K_γ * |y| ∧
      |βPlus (rowVecToThin x y) - β₀ x| ≤ K_β * |y| ∧
      |βMinus (rowVecToThin x y) + β₀ x| ≤ K_β * |y| := fun x hx y hy ↦ by
    obtain ⟨h1, h2, h3, h4⟩ := hasymp x hx y hy
    exact ⟨h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)),
      h2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)),
      h3.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)),
      h4.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))⟩
  have hgbdd_K : ∀ x ∈ closure Ω, |gEpsMinus ε x| ≤ K_g * ε ∧ |gEpsPlus ε x| ≤ K_g * ε :=
    fun x hx ↦ ⟨(hg_bdd ε hε_eps0 x hx).1.trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hε.1.le),
      (hg_bdd ε hε_eps0 x hx).2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hε.1.le)⟩
  have hCD_le : M_b0 + 1 ≤ C_D := by dsimp only [C_D]; linarith
  have hbar_valid := step1UpperBarrier_valid hU_open hKU hCF hbdd_coeff hc_nonneg
    hs₁U' hβ₀U' hhU' hs₁_nn hr₁ hs₁_ell hMs1 hMb0 hMh (le_max_right _ _) (le_max_right _ _)
    hKg hδ_g hDs1_b hHs1_b hb0_b hDb0_b hHb0_b hh_b hDh_b hHh_b
    hγ_snd hhasymp_K (hg_cont ε hε_eps0) (hg_sep ε hε_eps0) hgbdd_K hχ_le hΛ₀ hΛ₀_bdy
    hα₀ hα₀_bdy (le_max_right _ _) hCD_le hε.1 hε1
    hεαΛ (hKgε_r.trans (min_le_left _ _))
  have hsub_valid := step1UpperBarrier_valid (f := fun lam mu z ↦ -f lam mu z)
    (β₀ := -β₀) (βPlus := fun z ↦ -βPlus z) (βMinus := fun z ↦ -βMinus z)
    hU_open hKU hCF
    (fun z hz lam mu ↦ by
      obtain ⟨h1, h2, h3, h4⟩ := hbdd_coeff z hz lam mu
      exact ⟨h1, h2, h3, by simpa only [abs_neg] using h4⟩)
    hc_nonneg hs₁U' hβ₀U'.neg hhU' hs₁_nn hr₁ hs₁_ell hMs1 hMb0 hMh
    (le_max_right _ _) (le_max_right _ _) hKg hδ_g hDs1_b hHs1_b
    (fun x hx ↦ by simpa only [Pi.neg_apply, abs_neg] using hb0_b x hx)
    (fun x hx ↦ by rw [TauCeti.gradient_neg, norm_neg]; exact hDb0_b x hx)
    (fun x hx ↦ by
      have hneg_hess : TauCeti.hessianOperator (-β₀) x = -TauCeti.hessianOperator β₀ x := by
        rw [← TauCeti.fderiv_gradient, ← TauCeti.fderiv_gradient]
        have hfun : ∇ (-β₀) = -∇ β₀ := funext fun _ ↦ TauCeti.gradient_neg
        rw [hfun, fderiv_neg]
      rw [hneg_hess, norm_neg]; exact hHb0_b x hx)
    hh_b hDh_b hHh_b hγ_snd
    (fun x hx y hy ↦ by
      obtain ⟨h1, h2, h3, h4⟩ := hhasymp_K x hx y hy
      refine ⟨h1, h2, ?_, ?_⟩
      · simpa only [Pi.neg_apply, neg_sub_neg, abs_sub_comm] using h3
      · have heq : -βMinus (rowVecToThin x y) + (-β₀) x =
            -(βMinus (rowVecToThin x y) + β₀ x) := by
          simp only [Pi.neg_apply]; ring
        rw [heq, abs_neg]; exact h4)
    (hg_cont ε hε_eps0) (hg_sep ε hε_eps0) hgbdd_K hχ_le hΛ₀ hΛ₀_bdy
    hα₀ hα₀_bdy (le_max_right _ _) hCD_le hε.1 hε1
    hεαΛ (hKgε_r.trans (min_le_left _ _))
  have hsub_eq : step1LowerBarrier s₁ β₀ h α₀ Λ₀ C_D C_α ε =
      -(step1UpperBarrier s₁ (-β₀) h α₀ Λ₀ C_D C_α ε) :=
    funext (step1LowerBarrier_eq_neg_upperBarrier s₁ β₀ h α₀ Λ₀ C_D C_α ε)
  have hg_lt : ∀ x ∈ closure Ω, gEpsMinus ε x < gEpsPlus ε x := fun x hx ↦ by
    have hs := hg_sep ε hε_eps0 x hx; linarith [mul_pos hδ_g hε.1]
  have hcl_eq := closure_graphThinDomain_eq (hg_cont ε hε_eps0).1 (hg_cont ε hε_eps0).2 hg_lt
  have hy_cl_b : ∀ z : ThinVec N, z.fst ∈ closure Ω →
      gEpsMinus ε z.fst ≤ z.snd → z.snd ≤ gEpsPlus ε z.fst → |z.snd| ≤ 1 := by
    intro z hx hlow hhigh
    have h1 : |z.snd| ≤ K_g * ε := by
      rw [abs_le]; constructor
      · linarith [(abs_le.mp (hgbdd_K z.fst hx).1).1]
      · linarith [(abs_le.mp (hgbdd_K z.fst hx).2).2]
    exact h1.trans (hKgε_r.trans ((min_le_right _ _).trans (by norm_num)))
  refine ⟨isContDiffOnClosure_step1UpperBarrier hs₁ hβ₀ hh α₀ Λ₀ C_D C_α ε
      (fun z hz ↦ (mem_thinProd_iff.mp hz).1),
    isContDiffOnClosure_step1LowerBarrier hs₁ hβ₀ hh α₀ Λ₀ C_D C_α ε
      (fun z hz ↦ (mem_thinProd_iff.mp hz).1),
    hbar_valid.1, hbar_valid.2.1, fun z hz ↦ ?_,
    fun z hz ↦ ?_, fun z hz ↦ ?_, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · dsimp only; rw [bellmanIsaacsOp_def]
    refine lt_of_lt_of_le zero_lt_one (le_csInf (Set.range_nonempty _) ?_)
    rintro _ ⟨lam, rfl⟩; obtain ⟨mu₀⟩ := ‹Nonempty M›
    rw [hcl_eq] at hz
    have hzp : z ∈ thinProd (closure Ω) (Icc (-1 : ℝ) 1) :=
      mem_thinProd_iff.mpr ⟨hz.1, abs_le.mp (hy_cl_b z hz.1 hz.2.1 hz.2.2)⟩
    have hb_sup := bddAbove_bellmanIsaacsOpTerm_range (hbdd_coeff z hzp) lam
      (step1UpperBarrier s₁ β₀ h α₀ Λ₀ C_D C_α ε z)
      (∇ (step1UpperBarrier s₁ β₀ h α₀ Λ₀ C_D C_α ε) z)
      (TauCeti.hessianOperator (step1UpperBarrier s₁ β₀ h α₀ Λ₀ C_D C_α ε) z)
    exact (hbar_valid.2.2 z (hcl_eq ▸ hz) lam mu₀).trans (le_csSup hb_sup ⟨mu₀, rfl⟩)
  · dsimp only; have h1 := hsub_valid.1 z hz; dsimp only [C_D] at hsub_eq ⊢
    rw [hsub_eq, TauCeti.gradient_neg, inner_neg_right]; linarith
  · dsimp only; have h1 := hsub_valid.2.1 z hz; dsimp only [C_D] at hsub_eq ⊢
    rw [hsub_eq, TauCeti.gradient_neg, inner_neg_right]; linarith
  · dsimp only; rw [bellmanIsaacsOp_def]; obtain ⟨lam₀⟩ := ‹Nonempty L›
    have hz' := hcl_eq ▸ hz
    have hzp : z ∈ thinProd (closure Ω) (Icc (-1 : ℝ) 1) :=
      mem_thinProd_iff.mpr ⟨hz'.1, abs_le.mp (hy_cl_b z hz'.1 hz'.2.1 hz'.2.2)⟩
    have hb_out := bddBelow_bellmanIsaacsOp_outer_range (hbdd_coeff z hzp)
      (step1LowerBarrier s₁ β₀ h α₀ Λ₀ C_D C_α ε z)
      (∇ (step1LowerBarrier s₁ β₀ h α₀ Λ₀ C_D C_α ε) z)
      (TauCeti.hessianOperator (step1LowerBarrier s₁ β₀ h α₀ Λ₀ C_D C_α ε) z)
    have hsup_le : sSup (Set.range fun mu : M ↦
        bellmanIsaacsOpTerm (σ lam₀ mu z) (b lam₀ mu z) (c lam₀ mu z) (f lam₀ mu z)
          (step1LowerBarrier s₁ β₀ h α₀ Λ₀ C_D C_α ε z)
          (∇ (step1LowerBarrier s₁ β₀ h α₀ Λ₀ C_D C_α ε) z)
          (TauCeti.hessianOperator (step1LowerBarrier s₁ β₀ h α₀ Λ₀ C_D C_α ε) z)) ≤ -1 := by
      refine csSup_le (Set.range_nonempty _) ?_
      rintro _ ⟨mu, rfl⟩; have h1 := hsub_valid.2.2 z hz lam₀ mu
      have hhess_neg : TauCeti.hessianOperator (step1LowerBarrier s₁ β₀ h α₀ Λ₀ C_D C_α ε) z =
          -TauCeti.hessianOperator (step1UpperBarrier s₁ (-β₀) h α₀ Λ₀ C_D C_α ε) z := by
        rw [hsub_eq, ← TauCeti.fderiv_gradient, ← TauCeti.fderiv_gradient]
        have hfun : ∇ (-step1UpperBarrier s₁ (-β₀) h α₀ Λ₀ C_D C_α ε) =
            -∇ (step1UpperBarrier s₁ (-β₀) h α₀ Λ₀ C_D C_α ε) :=
          funext fun _ ↦ TauCeti.gradient_neg
        rw [hfun, fderiv_neg]
      have htr_neg : matrixTraceThinOp ((σ lam₀ mu z)ᵀ * σ lam₀ mu z)
          (-TauCeti.hessianOperator (step1UpperBarrier s₁ (-β₀) h α₀ Λ₀ C_D C_α ε) z) =
          -matrixTraceThinOp ((σ lam₀ mu z)ᵀ * σ lam₀ mu z)
            (TauCeti.hessianOperator (step1UpperBarrier s₁ (-β₀) h α₀ Λ₀ C_D C_α ε) z) := by
        simp only [matrixTraceThinOp_transpose_mul]; rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [neg_apply, inner_neg_left]
      dsimp only
      rw [bellmanIsaacsOpTerm_def, hhess_neg, htr_neg, hsub_eq, Pi.neg_apply,
        TauCeti.gradient_neg, inner_neg_right]
      rw [bellmanIsaacsOpTerm_def] at h1
      change 1 ≤ -matrixTraceThinOp ((σ lam₀ mu z)ᵀ * σ lam₀ mu z)
            (TauCeti.hessianOperator (step1UpperBarrier s₁ (-β₀) h α₀ Λ₀ C_D C_α ε) z) -
          ⟪b lam₀ mu z, ∇ (step1UpperBarrier s₁ (-β₀) h α₀ Λ₀ C_D C_α ε) z⟫ +
        c lam₀ mu z * step1UpperBarrier s₁ (-β₀) h α₀ Λ₀ C_D C_α ε z - (-f lam₀ mu z) at h1
      linarith
    exact (csInf_le hb_out ⟨lam₀, rfl⟩).trans_lt (by linarith)
  · obtain ⟨hx, hy_r⟩ := mem_thinProd_iff.mp hz
    have hy_b : |z.snd| ≤ 1 := (abs_le.mpr hy_r).trans (hr_mem.2.le)
    have hρ1 : C_D ≤ step1Rho s₁ α₀ C_D C_α z.fst := by
      rw [step1Rho_apply]; linarith [hχ_le z.fst hx]
    have hρ2 : step1Rho s₁ α₀ C_D C_α z.fst ≤ C_D + C_α := by
      rw [step1Rho_apply]; linarith [hχ_ge z.fst hx]
    have hb0_z : |β₀ z.fst * z.snd| ≤ M_b0 := by
      rw [abs_mul]; exact (mul_le_mul (hb0_b z.fst hx) hy_b (abs_nonneg _)
        (by positivity)).trans_eq (mul_one _)
    have hquad_b : 0 ≤ α₀ * Λ₀ * step1Chi s₁ α₀ z.fst * (z.snd - ε * h z.fst) ^ 2 ∧
        α₀ * Λ₀ * step1Chi s₁ α₀ z.fst * (z.snd - ε * h z.fst) ^ 2 ≤
          α₀ * Λ₀ * C_α * (1 + M_h) ^ 2 := by
      refine ⟨mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (by positivity))
        (lt_of_lt_of_le zero_lt_one (hχ_ge z.fst hx)).le) (sq_nonneg _), ?_⟩
      have hw : |z.snd - ε * h z.fst| ≤ 1 + M_h := by
        have h1 := abs_sub z.snd (ε * h z.fst)
        rw [abs_mul, abs_of_pos hε.1] at h1
        nlinarith [hh_b z.fst hx, abs_nonneg (h z.fst)]
      have hwsq : (z.snd - ε * h z.fst) ^ 2 ≤ (1 + M_h) ^ 2 := by
        rw [← sq_abs (z.snd - ε * h z.fst)]
        exact pow_le_pow_left₀ (abs_nonneg _) hw 2
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hχ_le z.fst hx) (by positivity))
        hwsq (sq_nonneg _) (by positivity)
    dsimp only; rw [step1LowerBarrier_apply, step1UpperBarrier_apply]
    have h1 := abs_le.mp hb0_z; dsimp [C, C_D] at *
    refine ⟨by linarith, by linarith, by linarith⟩

end Step3Helpers

section Step3MainLemma

/-- **Lemma `main.lem` (`\label{main.lem}`, `\eqref{m.1}`–`\eqref{m.7}`) and `\eqref{m.8}`**:
under the standing hypotheses `IsStandingHypotheses`, there exist `r ∈ (0, 1)`, `ε₁ ∈ (0, 1)`,
`C > 0`, and `C^2` functions `\overline{\psi_\varepsilon}`, `\underline{\psi_\varepsilon}` on
`closure Ω × [-r, r]` that are strict classical supersolutions and subsolutions of `(D_ε)` on
`closure Ω_ε`, uniformly bounded by `C`, and strictly separated from `β` on
`frontier Ω × [-r, r]` for every `ε ∈ (0, ε₁)`. -/
theorem exists_strictBarriers_thinDomain {N k : ℕ} {L M : Type*}
    {hN : 0 < N} {Ω : Set (SpatialVec N)} {gMinus gPlus : SpatialVec N → ℝ}
    {σ : L → M → ThinVec N → Matrix (Fin k) (Fin (N + 1)) ℝ}
    {b : L → M → ThinVec N → ThinVec N} {c f : L → M → ThinVec N → ℝ}
    {C_F : ℝ} {ω_F : ℝ → ℝ} {β : ThinVec N → ℝ} {γPlus γMinus : ThinVec N → ThinVec N}
    {βPlus βMinus : ThinVec N → ℝ} {γ₀ : SpatialVec N → SpatialVec N}
    {β₀ : SpatialVec N → ℝ} {kPlus kMinus : SpatialVec N → SpatialVec N}
    {lPlus lMinus : SpatialVec N → ℝ}
    (hstand : IsStandingHypotheses hN Ω gMinus gPlus σ b c f C_F ω_F β γPlus γMinus βPlus βMinus
      γ₀ β₀ kPlus kMinus lPlus lMinus) :
    ∃ r ∈ Ioo (0 : ℝ) 1, ∃ ε₁ ∈ Ioo (0 : ℝ) 1, ∃ C > 0,
      ∃ ψBar ψSub : ℝ → ThinVec N → ℝ,
        ∀ ε ∈ Ioo 0 ε₁,
          IsContDiffOnClosure 2 (ψBar ε) (thinProd (closure Ω) (Icc (-r) r)) ∧
          IsContDiffOnClosure 2 (ψSub ε) (thinProd (closure Ω) (Icc (-r) r)) ∧
          (∀ z ∈ topBoundary Ω gPlus ε,
            0 < ⟪γPlus z, ∇ (ψBar ε) z⟫_ℝ - βPlus z) ∧
          (∀ z ∈ bottomBoundary Ω gMinus ε,
            0 < ⟪γMinus z, ∇ (ψBar ε) z⟫_ℝ - βMinus z) ∧
          (∀ z ∈ closure (thinDomain Ω gMinus gPlus ε),
            0 < bellmanIsaacsOp σ b c f z (ψBar ε z) (∇ (ψBar ε) z)
              (TauCeti.hessianOperator (ψBar ε) z)) ∧
          (∀ z ∈ topBoundary Ω gPlus ε,
            ⟪γPlus z, ∇ (ψSub ε) z⟫_ℝ - βPlus z < 0) ∧
          (∀ z ∈ bottomBoundary Ω gMinus ε,
            ⟪γMinus z, ∇ (ψSub ε) z⟫_ℝ - βMinus z < 0) ∧
          (∀ z ∈ closure (thinDomain Ω gMinus gPlus ε),
            bellmanIsaacsOp σ b c f z (ψSub ε z) (∇ (ψSub ε) z)
              (TauCeti.hessianOperator (ψSub ε) z) < 0) ∧
          (∀ z ∈ closure (thinDomain Ω gMinus gPlus ε),
            -C < ψSub ε z ∧ ψSub ε z < ψBar ε z ∧ ψBar ε z < C) ∧
          (∀ z ∈ thinProd (frontier Ω) (Icc (-r) r),
            ψSub ε z < β z ∧ β z < ψBar ε z) := by
  obtain ⟨hL, hM, hreg, hc_nonneg, hext, hbdy, hglob_ex, _, hheight⟩ :=
    isStandingHypotheses_iff.mp hstand
  have hC1 : TauCeti.PDE.IsC1Domain hN Ω := (isExteriorSphereDomain_iff.mp hext).1
  have hbdd : Bornology.IsBounded Ω := hC1.isBounded
  have hK_comp : IsCompact (closure Ω) := hC1.isCompact_closure
  obtain ⟨σExt, bExt, cExt, fExt, C_F', hCF', hcoeff_eq, hcoeff_bdd, hσExt_lip⟩ :=
    exists_coeff_ext_bdd hreg hc_nonneg
  obtain ⟨βExt, γPlusExt, γMinusExt, βPlusExt, βMinusExt, γ₀Ext, β₀Ext,
      ⟨V_bdy, hVbdy_open, hKVbdy, hbdy_V_eq⟩,
      hγ₀Ext_cd, hβ₀Ext_cd, ⟨M_b0, hMb0_nn, hMb0_all⟩,
      ⟨M_βExt, hMβExt_nn, hMβExt_b⟩,
      hbdy_prod_eq, hγExt_snd, ⟨C_γ, C_β, hCγ_nn, hCβ_nn, hasymp_ext⟩⟩ :=
    exists_bdy_ext hbdd hbdy
  let M_γ : ℝ := max M_b0 1
  have hMγ1 : 1 ≤ M_γ := le_max_right _ _
  have hMγ0 : 0 < M_γ := by positivity
  have hM₀ : ∀ x, ‖γ₀Ext x‖ ≤ M_γ := fun x ↦ (hMb0_all x).1.trans (le_max_left _ _)
  have hM₁ : ∀ x, ‖fderiv ℝ γ₀Ext x‖ ≤ M_γ := fun x ↦ (hMb0_all x).2.1.trans (le_max_left _ _)
  have hM₂ : ∀ x, ‖fderiv ℝ (fderiv ℝ γ₀Ext) x‖ ≤ M_γ := fun x ↦
    (hMb0_all x).2.2.1.trans (le_max_left _ _)
  have hβ₀_lip : ∀ x x', |β₀Ext x - β₀Ext x'| ≤ M_γ * ‖x - x'‖ := fun x x' ↦
    (convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun u _ ↦ (hβ₀Ext_cd.differentiable (by norm_num)) u)
      (fun u _ ↦ (hMb0_all u).2.2.2.2.trans (le_max_left _ _))
      (mem_univ x') (mem_univ x))
  obtain ⟨s, hglob⟩ := isGlobalElliptic_iff.mp hglob_ex
  have hglob_ext : IsGlobalEllipticWith Ω σExt γ₀ s := by
    obtain ⟨hs_cd, hpt⟩ := isGlobalEllipticWith_iff.mp hglob
    refine isGlobalEllipticWith_iff.mpr ⟨hs_cd, fun x hx ↦ ?_⟩
    obtain ⟨c₀, hc₀, hlam⟩ := hpt x hx
    refine ⟨c₀, hc₀, fun lam mu ↦ ?_⟩
    have h0 : rowVecToThin x 0 ∈ thinProd (closure Ω) (Icc (-1 : ℝ) 1) :=
      mem_thinProd_iff.mpr ⟨by simpa [rowVecToThin_apply] using hx,
        by simp [rowVecToThin_apply]⟩
    rw [(hcoeff_eq (rowVecToThin x 0) h0 lam mu).1]; exact hlam lam mu
  obtain ⟨sExt, _, U_ell, hUell_open, hKUell, hUell_glob⟩ :=
    exists_elliptic_nhds hbdd hCF'
      (fun x lam mu ↦ (hcoeff_bdd (rowVecToThin x 0) lam mu).1)
      (fun x x' lam mu ↦ (hσExt_lip (rowVecToThin x 0) (rowVecToThin x' 0) lam mu).trans (by
        have hdiff : rowVecToThin x 0 - rowVecToThin x' 0 = rowVecToThin (x - x') 0 :=
          thinVec_ext (by simp) (by simp)
        rw [hdiff, norm_rowVecToThin_zero]))
      hγ₀Ext_cd ⟨V_bdy, hVbdy_open, hKVbdy, fun x hx ↦ (hbdy_V_eq x hx).1⟩ hglob_ext
  obtain ⟨hgM_cd, hgP_cd, hheight_lt⟩ := isHeightRegularity_iff.mp hheight
  obtain ⟨gMExt, hgMExt_cd, ⟨V_gM, hVgM_open, hKVgM, hgMExt_eq⟩, _⟩ :=
    exists_contDiff_one_extension_with_bounds hbdd hgM_cd
  obtain ⟨gPExt, hgPExt_cd, ⟨V_gP, hVgP_open, hKVgP, hgPExt_eq⟩, _⟩ :=
    exists_contDiff_one_extension_with_bounds hbdd hgP_cd
  obtain ⟨hExt, hhExt_top, hhExt_sep⟩ := exists_contDiff_between_of_isHeightRegularity hbdd hheight
  have hhExt_cd : ContDiff ℝ 2 hExt := hhExt_top.of_le (by simp)
  let U_sep : Set (SpatialVec N) :=
    U_ell ∩ V_gM ∩ V_gP ∩ {x : SpatialVec N | gMExt x < hExt x ∧ hExt x < gPExt x}
  have hU_sep_open : IsOpen U_sep :=
    ((hUell_open.inter hVgM_open).inter hVgP_open).inter
      ((isOpen_lt hgMExt_cd.continuous hhExt_cd.continuous).inter
        (isOpen_lt hhExt_cd.continuous hgPExt_cd.continuous))
  have hKU_sep : closure Ω ⊆ U_sep := fun x hx ↦
    ⟨⟨⟨hKUell hx, hKVgM hx⟩, hKVgP hx⟩,
      by rw [hgMExt_eq x (hKVgM hx)]; exact (hhExt_sep x hx).1,
      by rw [hgPExt_eq x (hKVgP hx)]; exact (hhExt_sep x hx).2⟩
  obtain ⟨δ_big, hδ_big, hthick_sub⟩ :=
    hK_comp.exists_thickening_subset_open hU_sep_open hKU_sep
  let δ_hat : ℝ := δ_big / 2
  have hδ_hat : 0 < δ_hat := half_pos hδ_big
  let Ωhat : Set (SpatialVec N) := Metric.thickening δ_hat (closure Ω)
  have hΩhat_bdd : Bornology.IsBounded Ωhat := hK_comp.isBounded.thickening
  have hmem_Ωhat : ∀ x ∈ closure Ω, ∀ y : SpatialVec N, ‖y - x‖ < δ_hat → y ∈ Ωhat :=
    fun x hx y hy ↦ Metric.mem_thickening_iff.mpr ⟨x, hx, by rwa [dist_eq_norm]⟩
  have hΩhat_cl_sub : closure Ωhat ⊆ U_sep := fun y hy ↦ by
    obtain ⟨w, hw_Ωhat, hdyw⟩ := Metric.mem_closure_iff.mp hy δ_hat hδ_hat
    obtain ⟨x, hx_cl, hdw_x⟩ := Metric.mem_thickening_iff.mp hw_Ωhat
    have hdyx : dist y x < δ_big := by
      have htri := dist_triangle y w x; dsimp [δ_hat] at hdyw hdw_x; linarith
    exact hthick_sub (Metric.mem_thickening_iff.mpr ⟨x, hx_cl, hdyx⟩)
  have hΩhat_ell : IsGlobalEllipticWith Ωhat σExt γ₀Ext sExt :=
    hUell_glob Ωhat fun x hx ↦ (hΩhat_cl_sub hx).1.1.1
  have hΩhat_height : IsHeightRegularity Ωhat gMExt gPExt :=
    isHeightRegularity_iff.mpr ⟨isContDiffOnClosure_of_contDiff hgMExt_cd _,
      isContDiffOnClosure_of_contDiff hgPExt_cd _,
      fun x hx ↦ (hΩhat_cl_sub hx).2.1.trans (hΩhat_cl_sub hx).2.2⟩
  let r₀ : ℝ := 1 / (2 * M_γ)
  have hr₀_pos : 0 < r₀ := by positivity
  have hr₀1 : r₀ ≤ 1 := by dsimp [r₀]; rw [div_le_one (by positivity)]; linarith
  have hr₀_half : r₀ * M_γ ≤ 1 / 2 := by dsimp [r₀]; field_simp [hMγ0.ne']; norm_num
  let r_init : ℝ := min (r₀ / 2) (δ_hat / (2 * M_γ))
  have hr_init_pos : 0 < r_init := lt_min (half_pos hr₀_pos) (by positivity)
  have hr_init_r₀ : r_init < r₀ := (min_le_left _ _).trans_lt (half_lt_self hr₀_pos)
  have hr_init_δ : r_init * M_γ < δ_hat := by
    have h1 : r_init * (2 * M_γ) ≤ δ_hat := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    nlinarith [hr_init_pos]
  obtain ⟨gEpsMinus, gEpsPlus, ε₀_graph, hε₀_graph, δ_g, hδ_g, C_g, _, _, _, hgraph_pair⟩ :=
    exists_implicitBoundaryGraphs_pair hΩhat_bdd hΩhat_height (hγ₀Ext_cd.of_le (by simp))
      hr_init_pos hr_init_r₀ hM₀ hM₁ hr₀_half (hhExt_cd.continuous.continuousOn)
      (fun x hx ↦ (hΩhat_cl_sub hx).2)
  obtain ⟨C_hat, hChat, hhat_bdd, hhat_σ_lip⟩ :=
    pullback_strip_bounds hγ₀Ext_cd hM₀ hM₁ hM₂ hr_init_pos hr_init_r₀ hr₀1 hr₀_half
      hCF' hcoeff_bdd hσExt_lip
  have hhat_ell : IsGlobalEllipticWith Ωhat
      (hatSigma γ₀Ext r₀ r_init hr_init_pos.le σExt) 0 sExt :=
    isGlobalEllipticWith_hatSigma_aux hγ₀Ext_cd hM₀ hM₁ hM₂ hr_init_pos hr_init_r₀ hr₀1 hr₀_half
      hCF' (fun x _ lam mu ↦ (hcoeff_bdd (rowVecToThin x 0) lam mu).1) hΩhat_ell
  obtain ⟨r_hat, hr_hat, ε₁_hat, hε₁_hat, C_hat_bar, hChat_bar, wBar, wSub, hw_valid⟩ :=
    exists_strictBarriers_graph_step1_of_bdd
      (γPlus := hatGamma γ₀Ext r₀ r_init hr_init_pos.le γPlusExt 1)
      (γMinus := hatGamma γ₀Ext r₀ r_init hr_init_pos.le γMinusExt (-1))
      (βPlus := hatBeta γ₀Ext r_init hr_init_pos.le βPlusExt)
      (βMinus := hatBeta γ₀Ext r_init hr_init_pos.le βMinusExt)
      (gEpsMinus := gEpsMinus) (gEpsPlus := gEpsPlus) (h := hExt)
      hΩhat_bdd hChat
      (fun z _ lam mu ↦ ⟨(hhat_bdd z lam mu).1, (hhat_bdd z lam mu).2.1,
        (hhat_bdd z lam mu).2.2.1, (hhat_bdd z lam mu).2.2.2.1⟩)
      (fun z _ z' _ lam mu ↦ hhat_σ_lip z z' lam mu)
      (isCoeffNonneg_iff.mpr fun z _ lam mu ↦ (hhat_bdd z lam mu).2.2.2.2)
      hhat_ell (fun _ _ ↦ rfl) (isContDiffOnClosure_of_contDiff hβ₀Ext_cd _)
      (fun z _ ↦ ⟨by rw [hatGamma_apply, rowVecToThin_snd],
        by rw [hatGamma_apply, rowVecToThin_snd]⟩)
      (fun x _ y _ ↦ by
        refine ⟨?_, ?_, ?_, ?_⟩
        · exact hatGamma_asymp_one hγ₀Ext_cd hM₀ hM₁ hM₂ hr_init_pos hr_init_r₀ hr₀1
            hr₀_half hCγ_nn (by simp) (fun z ↦ (hγExt_snd z).1)
            (fun x' y' ↦ by simpa only [one_smul] using (hasymp_ext x' y').1) x y
        · exact hatGamma_asymp_one hγ₀Ext_cd hM₀ hM₁ hM₂ hr_init_pos hr_init_r₀ hr₀1 hr₀_half
            hCγ_nn (by simp) (fun z ↦ (hγExt_snd z).2)
            (fun x' y' ↦ by simpa only [neg_one_smul, sub_neg_eq_add] using
              (hasymp_ext x' y').2.1) x y
        · simpa only [one_mul] using hatBeta_asymp_one (βb := βPlusExt) (sgn := 1)
            hr_init_pos hM₀ hCβ_nn (by simp)
            hβ₀_lip (fun x' y' ↦ by simpa only [one_mul] using (hasymp_ext x' y').2.2.1) x y
        · simpa only [neg_one_mul, sub_neg_eq_add] using
            hatBeta_asymp_one (βb := βMinusExt) (sgn := -1) hr_init_pos hM₀ hCβ_nn
            (by simp) hβ₀_lip (fun x' y' ↦ by simpa only [neg_one_mul, sub_neg_eq_add] using
              (hasymp_ext x' y').2.2.2) x y)
      hε₀_graph.1 hδ_g (isContDiffOnClosure_of_contDiff hhExt_cd _)
      (fun ε hε ↦ ⟨(hgraph_pair ε hε).1.continuous.continuousOn,
        (hgraph_pair ε hε).2.1.continuous.continuousOn⟩)
      (fun ε hε x hx ↦ (hgraph_pair ε hε).2.2.2.2.2.1 x hx)
      (fun ε hε x _ ↦ (hgraph_pair ε hε).2.2.2.1 x)
  obtain ⟨BgM, hBgM⟩ := hK_comp.exists_bound_of_continuousOn hgM_cd.continuousOn
  obtain ⟨BgP, hBgP⟩ := hK_comp.exists_bound_of_continuousOn hgP_cd.continuousOn
  let M_g : ℝ := max (max BgM BgP) 1
  have hMg1 : 1 ≤ M_g := le_max_right _ _
  have hMg_b : ∀ x ∈ closure Ω, |gMinus x| ≤ M_g ∧ |gPlus x| ≤ M_g := fun x hx ↦
    ⟨(Real.norm_eq_abs _ ▸ hBgM x hx).trans ((le_max_left _ _).trans (le_max_left _ _)),
      (Real.norm_eq_abs _ ▸ hBgP x hx).trans ((le_max_right _ _).trans (le_max_left _ _))⟩
  let r : ℝ := min r_init r_hat
  have hr_pos : 0 < r := lt_min hr_init_pos hr_hat.1
  have hr_lt1 : r < 1 := (min_le_right _ _).trans_lt hr_hat.2
  have hr_r₀ : r < r₀ := (min_le_left _ _).trans_lt hr_init_r₀
  let ε₁ : ℝ := min ε₁_hat (r / M_g)
  have hε₁_pos : 0 < ε₁ := lt_min hε₁_hat.1 (by positivity)
  have hε₁_lt1 : ε₁ < 1 :=
    (min_le_left _ _).trans_lt (hε₁_hat.2.trans (hε₀_graph.2.trans_lt
      (hr_init_r₀.trans_le hr₀1)))
  let Q := coordUntwistMap γ₀Ext r₀
  let P := coordTwistMap γ₀Ext
  let M_shift : ℝ := M_βExt + C_hat_bar + 1
  have hMshift_pos : 0 < M_shift := by positivity
  let C : ℝ := C_hat_bar + M_shift
  let ψBar : ℝ → ThinVec N → ℝ := fun ε w ↦ wBar ε (Q w) + M_shift
  let ψSub : ℝ → ThinVec N → ℝ := fun ε w ↦ wSub ε (Q w) - M_shift
  obtain ⟨-, hQ_cd, hPQ_inv, -⟩ :=
    coordTwistMap_diffeo hγ₀Ext_cd hM₀ hM₁ hM₂ hr_init_pos hr_init_r₀ hr₀1 hr₀_half
  have hQ_map : ∀ w ∈ thinProd (closure Ω) (Icc (-r) r),
      Q w ∈ thinProd (closure Ωhat) (Icc (-r_hat) r_hat) ∧
      |(Q w).snd| ≤ r_init ∧ P (Q w) = w := by
    intro w hw
    obtain ⟨hw_cl, hw_r⟩ := mem_thinProd_iff.mp hw
    have hw_rinit : w.snd ∈ Icc (-r_init) r_init :=
      Icc_subset_Icc (neg_le_neg (min_le_left _ _)) (min_le_left _ _) hw_r
    have hw_strip : w ∈ thinProd (univ : Set (SpatialVec N)) (Icc (-r_init) r_init) :=
      mem_thinProd_iff.mpr ⟨trivial, hw_rinit⟩
    have hdisp := norm_coordUntwistMap_sub_le (hγ₀Ext_cd.differentiable (by norm_num))
      hM₀ hM₁ hr₀_half hr_init_r₀.le hw_strip
    have hfst_le : ‖(Q w).fst - w.fst‖ ≤ ‖coordUntwistMap γ₀Ext r₀ w - w‖ :=
      norm_fst_le_thinVec (Q w - w)
    have hfst_d : ‖(Q w).fst - w.fst‖ < δ_hat := hfst_le.trans_lt (hdisp.trans_lt hr_init_δ)
    have hQfst_Ωhat : (Q w).fst ∈ Ωhat := hmem_Ωhat w.fst hw_cl (Q w).fst hfst_d
    have hQsnd : (Q w).snd = w.snd := coordUntwistMap_snd γ₀Ext r₀ w
    refine ⟨mem_thinProd_iff.mpr ⟨subset_closure hQfst_Ωhat, by
        rw [hQsnd]; exact Icc_subset_Icc (neg_le_neg (min_le_right _ _)) (min_le_right _ _) hw_r⟩,
      by rw [hQsnd]; exact abs_le.mpr hw_rinit,
      (hPQ_inv w (mem_thinStrip_Ioo hr_r₀ (mem_thinProd_iff.mpr ⟨trivial, hw_r⟩))).1⟩
  refine ⟨r, ⟨hr_pos, hr_lt1⟩, ε₁, ⟨hε₁_pos, hε₁_lt1⟩, C, by positivity, ψBar, ψSub, fun ε hε ↦ ?_⟩
  have hε_hat : ε ∈ Ioo 0 ε₁_hat := ⟨hε.1, hε.2.trans_le (min_le_left _ _)⟩
  have hε_graph : ε ∈ Ioo 0 ε₀_graph := ⟨hε.1, hε_hat.2.trans hε₁_hat.2⟩
  have hε_Mg : ε * M_g ≤ r :=
    (le_div_iff₀ (by positivity)).mp (hε.2.le.trans (min_le_right _ _))
  have hcl_sub_prod : closure (thinDomain Ω gMinus gPlus ε) ⊆
      thinProd (closure Ω) (Icc (-r) r) := by
    rw [closure_thinDomain_eq hgM_cd.continuousOn hgP_cd.continuousOn hheight_lt hε.1]
    rintro w ⟨hxcl, hlow, hhigh⟩
    exact mem_thinProd_iff.mpr ⟨hxcl,
      by have := (abs_le.mp (hMg_b w.fst hxcl).1).1; nlinarith [hε.1],
      by have := (abs_le.mp (hMg_b w.fst hxcl).2).2; nlinarith [hε.1]⟩
  obtain ⟨hwBar_cd, hwSub_cd, hwBar_top, hwBar_bot, hwBar_pde,
      hwSub_top, hwSub_bot, hwSub_pde, hw_bounds⟩ := hw_valid ε hε_hat
  obtain ⟨U_wB, hUwB_open, hKUwB, hwBar_U⟩ := isContDiffOnClosure_iff.mp hwBar_cd
  obtain ⟨U_wS, hUwS_open, hKUwS, hwSub_U⟩ := isContDiffOnClosure_iff.mp hwSub_cd
  have hcd_pull {w : ThinVec N → ℝ} {U_w : Set (ThinVec N)} (hUw_open : IsOpen U_w)
      (hKUw : thinProd (closure Ωhat) (Icc (-r_hat) r_hat) ⊆ U_w)
      (hwU : ContDiffOn ℝ 2 w U_w) (c₀ : ℝ) :
      IsContDiffOnClosure 2 (fun x ↦ w (Q x) + c₀) (thinProd (closure Ω) (Icc (-r) r)) := by
    let V₀ := thinProd (univ : Set (SpatialVec N)) (Ioo (-r₀) r₀)
    refine isContDiffOnClosure_iff.mpr ⟨V₀ ∩ Q ⁻¹' U_w,
      hQ_cd.continuousOn.isOpen_inter_preimage (isOpen_thinStrip r₀) hUw_open,
      fun x hx ↦ ⟨mem_thinStrip_Ioo hr_r₀ (mem_thinProd_iff.mpr
        ⟨trivial, (mem_thinProd_iff.mp hx).2⟩), hKUw (hQ_map x hx).1⟩,
      (hwU.comp (hQ_cd.mono inter_subset_left) inter_subset_right).add contDiffOn_const⟩
  have hwfst_Ωhat : ∀ x ∈ closure Ω, x ∈ closure Ωhat := fun x hx ↦
    subset_closure (hmem_Ωhat x hx x (by simp [hδ_hat]))
  have hQ_stratum_top : ∀ w ∈ topBoundary Ω gPlus ε, Q w ∈ graphTopBoundary Ωhat (gEpsPlus ε) := by
    intro w hw
    have hw_cl : w ∈ closure (thinDomain Ω gMinus gPlus ε) := by
      rw [closure_thinDomain_eq hgM_cd.continuousOn hgP_cd.continuousOn hheight_lt hε.1]
      obtain ⟨hx, hy⟩ := mem_topBoundary_iff.mp hw
      exact ⟨hx, by rw [hy]; exact mul_le_mul_of_nonneg_left (hheight_lt _ hx).le hε.1.le, hy.le⟩
    obtain ⟨hQw_prod, hy_rinit, _⟩ := hQ_map w (hcl_sub_prod hw_cl)
    obtain ⟨hx, hy⟩ := mem_topBoundary_iff.mp hw
    have hy_rinit' : w.snd ∈ Icc (-r_init) r_init := by
      rw [← coordUntwistMap_snd γ₀Ext r₀ w]; exact abs_le.mp hy_rinit
    have hord := (hgraph_pair ε hε_graph).2.2.2.2.2.2.2 w.fst (hwfst_Ωhat w.fst hx)
      w.snd hy_rinit'
    have hsim : rowVecToThin w.fst w.snd = w := rowVecToThin_fst_snd w
    rw [hsim] at hord
    rw [hgPExt_eq w.fst (hKVgP hx)] at hord
    refine mem_graphTopBoundary_iff.mpr ⟨(mem_thinProd_iff.mp hQw_prod).1, ?_⟩
    rw [coordUntwistMap_snd]; exact hord.2.2.1.mp hy
  have hQ_stratum_bot : ∀ w ∈ bottomBoundary Ω gMinus ε,
      Q w ∈ graphBottomBoundary Ωhat (gEpsMinus ε) := by
    intro w hw
    have hw_cl : w ∈ closure (thinDomain Ω gMinus gPlus ε) := by
      rw [closure_thinDomain_eq hgM_cd.continuousOn hgP_cd.continuousOn hheight_lt hε.1]
      obtain ⟨hx, hy⟩ := mem_bottomBoundary_iff.mp hw
      exact ⟨hx, hy.ge, by rw [hy]; exact mul_le_mul_of_nonneg_left (hheight_lt _ hx).le hε.1.le⟩
    obtain ⟨hQw_prod, hy_rinit, _⟩ := hQ_map w (hcl_sub_prod hw_cl)
    obtain ⟨hx, hy⟩ := mem_bottomBoundary_iff.mp hw
    have hy_rinit' : w.snd ∈ Icc (-r_init) r_init := by
      rw [← coordUntwistMap_snd γ₀Ext r₀ w]; exact abs_le.mp hy_rinit
    have hord := (hgraph_pair ε hε_graph).2.2.2.2.2.2.2 w.fst (hwfst_Ωhat w.fst hx)
      w.snd hy_rinit'
    have hsim : rowVecToThin w.fst w.snd = w := rowVecToThin_fst_snd w
    rw [hsim] at hord
    rw [hgMExt_eq w.fst (hKVgM hx)] at hord
    refine mem_graphBottomBoundary_iff.mpr ⟨(mem_thinProd_iff.mp hQw_prod).1, ?_⟩
    rw [coordUntwistMap_snd]; exact hord.2.2.2.2.2.mp hy
  have hQ_stratum_cl : ∀ w ∈ closure (thinDomain Ω gMinus gPlus ε),
      Q w ∈ closure (graphThinDomain Ωhat (gEpsMinus ε) (gEpsPlus ε)) := by
    intro w hw
    obtain ⟨hQw_prod, hy_rinit, _⟩ := hQ_map w (hcl_sub_prod hw)
    have hw' := hw
    rw [closure_thinDomain_eq hgM_cd.continuousOn hgP_cd.continuousOn hheight_lt hε.1] at hw'
    obtain ⟨hx, hlow, hhigh⟩ := hw'
    have hy_rinit' : w.snd ∈ Icc (-r_init) r_init := by
      rw [← coordUntwistMap_snd γ₀Ext r₀ w]; exact abs_le.mp hy_rinit
    have hord := (hgraph_pair ε hε_graph).2.2.2.2.2.2.2 w.fst (hwfst_Ωhat w.fst hx)
      w.snd hy_rinit'
    have hsim : rowVecToThin w.fst w.snd = w := rowVecToThin_fst_snd w
    rw [hsim] at hord
    rw [hgPExt_eq w.fst (hKVgP hx), hgMExt_eq w.fst (hKVgM hx)] at hord
    rw [closure_graphThinDomain_eq (hgraph_pair ε hε_graph).1.continuous.continuousOn
      (hgraph_pair ε hε_graph).2.1.continuous.continuousOn (hgraph_pair ε hε_graph).2.2.2.2.2.2.1]
    refine ⟨(mem_thinProd_iff.mp hQw_prod).1, ?_, ?_⟩
    · rw [coordUntwistMap_snd]; exact not_lt.mp fun hlt ↦ not_lt.mpr hlow (hord.2.2.2.1.mpr hlt)
    · rw [coordUntwistMap_snd]; exact not_lt.mp fun hlt ↦ not_lt.mpr hhigh (hord.2.1.mpr hlt)
  have hgrad_shift (φ : ThinVec N → ℝ) (c₀ : ℝ) (w : ThinVec N) :
      ∇ (fun x ↦ φ (Q x) + c₀) w = ∇ (φ ∘ Q) w := by
    have hfun : (fun x ↦ φ (Q x) + c₀) = (fun x ↦ (φ ∘ Q) x + c₀) := rfl
    simp only [gradient, hfun, fderiv_add_const]
  have hhess_shift (φ : ThinVec N → ℝ) (c₀ : ℝ) (w : ThinVec N) :
      TauCeti.hessianOperator (fun x ↦ φ (Q x) + c₀) w =
        TauCeti.hessianOperator (φ ∘ Q) w := by
    rw [← TauCeti.fderiv_gradient, ← TauCeti.fderiv_gradient]
    have hfun : ∇ (fun x ↦ φ (Q x) + c₀) = ∇ (φ ∘ Q) := funext (hgrad_shift φ c₀)
    rw [hfun]
  have hw_top_prod : ∀ w ∈ topBoundary Ω gPlus ε, w ∈ thinProd (closure Ω) (Icc (-r) r) := by
    intro w hw; apply hcl_sub_prod
    rw [closure_thinDomain_eq hgM_cd.continuousOn hgP_cd.continuousOn hheight_lt hε.1]
    obtain ⟨hx, hy⟩ := mem_topBoundary_iff.mp hw
    exact ⟨hx, by rw [hy]; exact mul_le_mul_of_nonneg_left (hheight_lt _ hx).le hε.1.le, hy.le⟩
  have hw_bot_prod : ∀ w ∈ bottomBoundary Ω gMinus ε, w ∈ thinProd (closure Ω) (Icc (-r) r) := by
    intro w hw; apply hcl_sub_prod
    rw [closure_thinDomain_eq hgM_cd.continuousOn hgP_cd.continuousOn hheight_lt hε.1]
    obtain ⟨hx, hy⟩ := mem_bottomBoundary_iff.mp hw
    exact ⟨hx, hy.ge, by rw [hy]; exact mul_le_mul_of_nonneg_left (hheight_lt _ hx).le hε.1.le⟩
  have hw_prod_1 : ∀ w ∈ thinProd (closure Ω) (Icc (-r) r),
      w ∈ thinProd (closure Ω) (Icc (-1 : ℝ) 1) := fun w hw ↦
    mem_thinProd_iff.mpr ⟨(mem_thinProd_iff.mp hw).1,
      Icc_subset_Icc (neg_le_neg hr_lt1.le) hr_lt1.le (mem_thinProd_iff.mp hw).2⟩
  have hbdy_pull_top {φ : ThinVec N → ℝ} {U_φ : Set (ThinVec N)} (hUφ_open : IsOpen U_φ)
      (hKUφ : thinProd (closure Ωhat) (Icc (-r_hat) r_hat) ⊆ U_φ)
      (hφU : ContDiffOn ℝ 2 φ U_φ) (c₀ : ℝ) (w : ThinVec N)
      (hw : w ∈ topBoundary Ω gPlus ε) :
      ⟪γPlus w, ∇ (fun x ↦ φ (Q x) + c₀) w⟫_ℝ - βPlus w =
      ⟪hatGamma γ₀Ext r₀ r_init hr_init_pos.le γPlusExt 1 (Q w), ∇ φ (Q w)⟫_ℝ -
        hatBeta γ₀Ext r_init hr_init_pos.le βPlusExt (Q w) := by
    obtain ⟨hQw_prod, hy_rinit, hPQw⟩ := hQ_map w (hw_top_prod w hw)
    have hp := hatGamma_inner_grad_eq_pullback hγ₀Ext_cd hM₀ hM₁ hM₂ hr_init_pos hr_init_r₀
      hr₀1 hr₀_half γPlusExt βPlusExt 1 (w := φ) (z := Q w) hy_rinit
      (by dsimp only [P] at hPQw; rw [hPQw]; exact (hγExt_snd w).1)
      ((hφU.contDiffAt (hUφ_open.mem_nhds (hKUφ hQw_prod))).differentiableAt (by norm_num))
    have hPQw' : coordTwistMap γ₀Ext (coordUntwistMap γ₀Ext r₀ w) = w := hPQw
    dsimp only at hp; rw [hPQw'] at hp
    have hb := hbdy_prod_eq w (hw_prod_1 w (hw_top_prod w hw))
    rw [hgrad_shift, ← hb.2.1, ← hb.2.2.2.1]; dsimp only [Q]; exact hp.symm
  have hbdy_pull_bot {φ : ThinVec N → ℝ} {U_φ : Set (ThinVec N)} (hUφ_open : IsOpen U_φ)
      (hKUφ : thinProd (closure Ωhat) (Icc (-r_hat) r_hat) ⊆ U_φ)
      (hφU : ContDiffOn ℝ 2 φ U_φ) (c₀ : ℝ) (w : ThinVec N)
      (hw : w ∈ bottomBoundary Ω gMinus ε) :
      ⟪γMinus w, ∇ (fun x ↦ φ (Q x) + c₀) w⟫_ℝ - βMinus w =
      ⟪hatGamma γ₀Ext r₀ r_init hr_init_pos.le γMinusExt (-1) (Q w), ∇ φ (Q w)⟫_ℝ -
        hatBeta γ₀Ext r_init hr_init_pos.le βMinusExt (Q w) := by
    obtain ⟨hQw_prod, hy_rinit, hPQw⟩ := hQ_map w (hw_bot_prod w hw)
    have hp := hatGamma_inner_grad_eq_pullback hγ₀Ext_cd hM₀ hM₁ hM₂ hr_init_pos hr_init_r₀
      hr₀1 hr₀_half γMinusExt βMinusExt (-1) (w := φ) (z := Q w) hy_rinit
      (by dsimp only [P] at hPQw; rw [hPQw]; exact (hγExt_snd w).2)
      ((hφU.contDiffAt (hUφ_open.mem_nhds (hKUφ hQw_prod))).differentiableAt (by norm_num))
    have hPQw' : coordTwistMap γ₀Ext (coordUntwistMap γ₀Ext r₀ w) = w := hPQw
    dsimp only at hp; rw [hPQw'] at hp
    have hb := hbdy_prod_eq w (hw_prod_1 w (hw_bot_prod w hw))
    rw [hgrad_shift, ← hb.2.2.1, ← hb.2.2.2.2]; dsimp only [Q]; exact hp.symm
  have hpde_pull {φ : ThinVec N → ℝ} {U_φ : Set (ThinVec N)} (hUφ_open : IsOpen U_φ)
      (hKUφ : thinProd (closure Ωhat) (Icc (-r_hat) r_hat) ⊆ U_φ)
      (hφU : ContDiffOn ℝ 2 φ U_φ) (c₀ : ℝ) (w : ThinVec N)
      (hw : w ∈ closure (thinDomain Ω gMinus gPlus ε)) :
      bellmanIsaacsOp σ b c f w (φ (Q w)) (∇ (fun x ↦ φ (Q x) + c₀) w)
        (TauCeti.hessianOperator (fun x ↦ φ (Q x) + c₀) w) =
      bellmanIsaacsOp (hatSigma γ₀Ext r₀ r_init hr_init_pos.le σExt)
        (hatB γ₀Ext r₀ r_init hr_init_pos.le σExt bExt)
        (hatC γ₀Ext r_init hr_init_pos.le cExt)
        (hatF γ₀Ext r_init hr_init_pos.le fExt)
        (Q w) (φ (Q w)) (∇ φ (Q w)) (TauCeti.hessianOperator φ (Q w)) := by
    obtain ⟨hQw_prod, hy_rinit, hPQw⟩ := hQ_map w (hcl_sub_prod hw)
    have hp := hatBellmanIsaacsOp_eq_pullback hγ₀Ext_cd hM₀ hM₁ hM₂ hr_init_pos hr_init_r₀
      hr₀1 hr₀_half σExt bExt cExt fExt (w := φ) (z := Q w) hy_rinit
      (hφU.contDiffAt (hUφ_open.mem_nhds (hKUφ hQw_prod)))
    have hPQw' : coordTwistMap γ₀Ext (coordUntwistMap γ₀Ext r₀ w) = w := hPQw
    dsimp only at hp; rw [hPQw'] at hp
    have hwp1 := hw_prod_1 w (hcl_sub_prod hw)
    have hce := hcoeff_eq w hwp1
    rw [hgrad_shift, hhess_shift]
    dsimp only [Q] at hp ⊢
    dsimp only [Function.comp_apply] at hp
    rw [hp, bellmanIsaacsOp_def, bellmanIsaacsOp_def]
    refine congrArg sInf (congrArg Set.range (funext fun lam ↦
      congrArg sSup (congrArg Set.range (funext fun mu ↦ ?_))))
    obtain ⟨h1', h2', h3', h4'⟩ := hce lam mu
    rw [h1', h2', h3', h4']
  refine ⟨hcd_pull hUwB_open hKUwB hwBar_U M_shift,
    by simpa only [ψSub, sub_eq_add_neg] using hcd_pull hUwS_open hKUwS hwSub_U (-M_shift),
    fun w hw ↦ (hbdy_pull_top hUwB_open hKUwB hwBar_U M_shift w hw).symm ▸
      hwBar_top (Q w) (hQ_stratum_top w hw),
    fun w hw ↦ (hbdy_pull_bot hUwB_open hKUwB hwBar_U M_shift w hw).symm ▸
      hwBar_bot (Q w) (hQ_stratum_bot w hw),
    fun w hw ↦ ?_,
    fun w hw ↦ (hbdy_pull_top hUwS_open hKUwS hwSub_U (-M_shift) w hw).symm ▸
      hwSub_top (Q w) (hQ_stratum_top w hw),
    fun w hw ↦ (hbdy_pull_bot hUwS_open hKUwS hwSub_U (-M_shift) w hw).symm ▸
      hwSub_bot (Q w) (hQ_stratum_bot w hw),
    fun w hw ↦ ?_, fun w hw ↦ ?_, fun w hw ↦ ?_⟩
  · have hwp1 := hw_prod_1 w (hcl_sub_prod hw)
    have h1 := hwBar_pde (Q w) (hQ_stratum_cl w hw)
    have h2 := hpde_pull hUwB_open hKUwB hwBar_U M_shift w hw
    have hmono := bellmanIsaacsOp_mono_r ((isBellmanIsaacsRegular_iff.mp hreg).2.2.2.1 w hwp1)
      (isCoeffNonneg_iff.mp hc_nonneg w hwp1)
      (by dsimp [ψBar]; linarith : wBar ε (Q w) ≤ ψBar ε w)
      (∇ (ψBar ε) w) (TauCeti.hessianOperator (ψBar ε) w)
    dsimp only [ψBar] at *; linarith
  · have hwp1 := hw_prod_1 w (hcl_sub_prod hw)
    have h1 := hwSub_pde (Q w) (hQ_stratum_cl w hw)
    have h2 := hpde_pull hUwS_open hKUwS hwSub_U (-M_shift) w hw
    have hmono := bellmanIsaacsOp_mono_r ((isBellmanIsaacsRegular_iff.mp hreg).2.2.2.1 w hwp1)
      (isCoeffNonneg_iff.mp hc_nonneg w hwp1)
      (by dsimp [ψSub]; linarith : ψSub ε w ≤ wSub ε (Q w))
      (∇ (ψSub ε) w) (TauCeti.hessianOperator (ψSub ε) w)
    dsimp only [ψSub] at *; simp only [sub_eq_add_neg] at *; linarith
  · obtain ⟨hQw_prod, _, _⟩ := hQ_map w (hcl_sub_prod hw)
    obtain ⟨hb1, hb2, hb3⟩ := hw_bounds (Q w) hQw_prod
    dsimp only [ψBar, ψSub, C]; refine ⟨by linarith, by linarith, by linarith⟩
  · obtain ⟨hfr, hy_r⟩ := mem_thinProd_iff.mp hw
    have hw_cl_prod : w ∈ thinProd (closure Ω) (Icc (-r) r) :=
      mem_thinProd_iff.mpr ⟨frontier_subset_closure hfr, hy_r⟩
    obtain ⟨hQw_prod, _, _⟩ := hQ_map w hw_cl_prod
    obtain ⟨hb1, _, hb3⟩ := hw_bounds (Q w) hQw_prod
    have hβ_eq := (hbdy_prod_eq w (hw_prod_1 w hw_cl_prod)).1
    have hβ_b := abs_le.mp (hβ_eq ▸ hMβExt_b w)
    dsimp only [ψBar, ψSub, M_shift]; refine ⟨by linarith, by linarith⟩

end Step3MainLemma

end Papers.arxiv_2604_05578
