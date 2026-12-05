module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shingyu Leung, "Geodesic Interpolation on
   the Grassmann Manifold: GLERP and Recursive GIDER Interpolants", arXiv:2606.16463,
   https://arxiv.org/abs/2606.16463. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_16463.GiderAccuracy

import PaperLib.Analysis.Matrix.OrthogonalProcrustes
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Matrix.Spectrum
import TauCeti.Analysis.InnerProductSpace.Spectrum
import TauCeti.Analysis.InnerProductSpace.YuWangSamworth.SinTheta
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Geometry.Manifold.Riemannian.Distance
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Compact
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Exponential
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Exponential.VariableBase
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Gauss.Distance
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Uniform
import TauCeti.Geometry.Manifold.VectorBundle.Trivialization
import TauCeti.Topology.VectorBundle.Riemannian.Basic

/-!
# Comparison of `GIDER_n`, Tangent-Space Interpolation (`TSI_n`), and `PROJ_n`

This module formalizes Section 7 (`\label{sec:comparison_three_methods}`) of Shingyu Leung,
*"Geodesic Interpolation on the Grassmann Manifold: GLERP and Recursive GIDER Interpolants"*
(`arXiv:2606.16463v1`), under standard Lean axioms:

1. **Tangent-space interpolation (`\mathrm{TSI}_n`)**:
   `tsiTangent`, `tsiInterp`, nodal interpolation (`tsi_interpolation`), and uniform
   $O(h^{n+1})$ local accuracy both on a normal ball (`tsi_accuracy_of_normalDomain`) and
   uniformly over nearby reference points (`tsi_accuracy_around_point`,
   `tsi_accuracy_uniform_ref_around_point`).
2. **Projection-matrix interpolation (`\mathrm{PROJ}_n`)**:
   `projMatrixLagrange`, `leadingEigenvectorSubspace`, projector eigendecomposition
   (`eigenvalues₀_projMatrix`, `leadingEigenvectorSubspace_projMatrix`), `projInterp`, nodal
   interpolation (`projInterp_interpolation`), Davis–Kahan stability (`projInterp_davisKahan`),
   Weyl spectral-gap stability (`projInterp_spectralGap_of_norm_sub_lt`), and uniform
   $O(h^{n+1})$ accuracy (`projInterp_accuracy`, `projInterp_accuracy_spectralGap`).
3. **Three-method local comparison and normal-coordinate consistency**:
   `three_methods_local_comparison` (local $O(h^{n+1})$ consistency of `GIDER_n`, `TSI_n`, and
   `PROJ_n`, together with reference-point insensitivity of `TSI_n`) and
   `glerp_vs_tsi_normal_coord_quadratic_diff` (quadratic $O(\|u - v\|^2)$ discrepancy between
   `GLERP` and `TSI_1` in normal coordinates and intrinsic geodesic distance).

## Source correspondence

* `leu26_NoFormat.tex` (`arXiv:2606.16463v1`):
  - Section 7 (`\label{sec:comparison_three_methods}`): $\mathrm{TSI}_n$, $\mathrm{PROJ}_n$, and
    local consistency of $\mathrm{GIDER}_n$, $\mathrm{TSI}_n$, and $\mathrm{PROJ}_n$.
-/

public section

open Bundle Matrix Set TauCeti TauCeti.finiteGrassmannian TauCeti.Manifold
open scoped ContDiff Manifold Topology RealInnerProductSpace Matrix.Norms.Frobenius

noncomputable section

namespace Papers.arxiv_2606_16463

/-! ### 0. Lagrange Error, Derivative-Slice, and Normal-Chart Helpers -/

private lemma natDegree_lagrangeBasis_le {n : ℕ} (tNodes : Fin (n + 1) → ℝ)
    (j : Fin (n + 1)) : (Lagrange.basis Finset.univ tNodes j).natDegree ≤ n := by
  rw [Lagrange.basis]
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  have hle : ∀ l ∈ Finset.univ.erase j,
      (Lagrange.basisDivisor (tNodes j) (tNodes l)).natDegree ≤ 1 := fun l _ ↦ by
    by_cases h : tNodes j = tNodes l
    · rw [h, Lagrange.natDegree_basisDivisor_self]; exact zero_le_one
    · rw [Lagrange.natDegree_basisDivisor_of_ne h]
  calc ∑ l ∈ Finset.univ.erase j,
          (Lagrange.basisDivisor (tNodes j) (tNodes l)).natDegree
      ≤ ∑ _l ∈ Finset.univ.erase j, 1 := Finset.sum_le_sum hle
    _ = n := by simp [Finset.card_erase_of_mem (Finset.mem_univ j)]

private lemma contDiff_polynomial_eval (p : Polynomial ℝ) :
    ContDiff ℝ ∞ (fun t : ℝ ↦ p.eval t) := by
  have heq : (fun t : ℝ ↦ p.eval t) = fun t : ℝ ↦ p.aeval t := funext fun t ↦ by
    rw [Polynomial.aeval_def]; exact Polynomial.eval₂_id.symm
  rw [heq]; exact p.contDiff_aeval (R := ℝ) (𝕜 := ℝ) (n := (∞ : WithTop ℕ∞))

private lemma iteratedDeriv_polynomial_eval_smul {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (k : ℕ) (p : Polynomial ℝ) (v : F) (t : ℝ) :
    iteratedDeriv k (fun x ↦ p.eval x • v) t = (Polynomial.derivative^[k] p).eval t • v := by
  induction k generalizing p with
  | zero => simp
  | succ k ih =>
      rw [iteratedDeriv_succ']
      have hderiv : deriv (fun x ↦ p.eval x • v) = fun x ↦ p.derivative.eval x • v :=
        funext fun x ↦ ((p.hasDerivAt x).smul_const v).deriv
      rw [hderiv, ih p.derivative, Function.iterate_succ_apply]

private lemma contDiff_lagrange_sum {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {n : ℕ} (tNodes : Fin (n + 1) → ℝ) (v : Fin (n + 1) → F) :
    ContDiff ℝ ∞
      (fun x ↦ ∑ j : Fin (n + 1), (Lagrange.basis Finset.univ tNodes j).eval x • v j) :=
  ContDiff.sum fun j _ ↦
    (contDiff_polynomial_eval (Lagrange.basis Finset.univ tNodes j)).smul contDiff_const

private lemma iteratedDerivWithin_lagrange_sum_eq_zero {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {n : ℕ} (hn : 1 ≤ n) {t₀ h : ℝ} (hh : 0 < h)
    (tNodes : Fin (n + 1) → ℝ) (v : Fin (n + 1) → F) {t : ℝ}
    (ht : t ∈ Set.Icc t₀ (t₀ + (n : ℝ) * h)) :
    iteratedDerivWithin (n + 1)
      (fun x ↦ ∑ j : Fin (n + 1), (Lagrange.basis Finset.univ tNodes j).eval x • v j)
      (Set.Icc t₀ (t₀ + (n : ℝ) * h)) t = 0 := by
  let s : Set ℝ := Set.Icc t₀ (t₀ + (n : ℝ) * h)
  have hs_uniq : UniqueDiffOn ℝ s :=
    uniqueDiffOn_Icc (lt_add_of_pos_right t₀ (mul_pos (by exact_mod_cast hn) hh))
  have hcd : ∀ j ∈ (Finset.univ : Finset (Fin (n + 1))),
      ContDiffWithinAt ℝ (n + 1)
        (fun x ↦ (Lagrange.basis Finset.univ tNodes j).eval x • v j) s t := fun j _ ↦
    (((contDiff_polynomial_eval (Lagrange.basis Finset.univ tNodes j)).smul
      contDiff_const).contDiffAt.of_le (by simp)).contDiffWithinAt
  have hfun : (fun x ↦ ∑ j : Fin (n + 1), (Lagrange.basis Finset.univ tNodes j).eval x • v j) =
      ∑ j : Fin (n + 1), fun x ↦ (Lagrange.basis Finset.univ tNodes j).eval x • v j := by
    ext x; simp
  change iteratedDerivWithin (n + 1)
    (fun x ↦ ∑ j : Fin (n + 1), (Lagrange.basis Finset.univ tNodes j).eval x • v j) s t = 0
  rw [hfun, iteratedDerivWithin_sum ht hs_uniq hcd]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have hcdAt : ContDiffAt ℝ (n + 1)
      (fun x ↦ (Lagrange.basis Finset.univ tNodes j).eval x • v j) t :=
    ((contDiff_polynomial_eval (Lagrange.basis Finset.univ tNodes j)).smul
      contDiff_const).contDiffAt.of_le (by simp)
  have hzero : Polynomial.derivative^[n + 1] (Lagrange.basis Finset.univ tNodes j) = 0 :=
    Polynomial.iterate_derivative_eq_zero (Nat.lt_succ_of_le (natDegree_lagrangeBasis_le tNodes j))
  rw [iteratedDerivWithin_eq_iteratedDeriv hs_uniq hcdAt ht,
    iteratedDeriv_polynomial_eval_smul, hzero, Polynomial.eval_zero, zero_smul]

private lemma iteratedDerivWithin_subset_eq {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {m : ℕ} {f : ℝ → F} {s t : Set ℝ} (hst : s ⊆ t)
    (hs : UniqueDiffOn ℝ s) (ht : UniqueDiffOn ℝ t) (hf : ContDiffOn ℝ m f t) :
    ∀ k ≤ m, ∀ x ∈ s, iteratedDerivWithin k f s x = iteratedDerivWithin k f t x := by
  intro k hk; induction k with
  | zero => intro x _; simp
  | succ k ih =>
      intro x hx; rw [iteratedDerivWithin_succ, iteratedDerivWithin_succ]
      have hk_le : k ≤ m := Nat.le_of_succ_le hk
      exact ((((hf.differentiableOn_iteratedDerivWithin (by exact_mod_cast hk) ht x
        (hst hx)).hasDerivWithinAt.mono hst).congr (fun y hy ↦ ih hk_le y hy)
        (ih hk_le x hx)).derivWithin (hs x hx))

private lemma iteratedDerivWithin_sub_eq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {m : ℕ} {f g : ℝ → F} {s : Set ℝ} (hs : UniqueDiffOn ℝ s)
    (hf : ContDiffOn ℝ m f s) (hg : ContDiffOn ℝ m g s) :
    ∀ k ≤ m, ∀ x ∈ s,
      iteratedDerivWithin k (fun y ↦ f y - g y) s x =
        iteratedDerivWithin k f s x - iteratedDerivWithin k g s x := by
  intro k hk; induction k with
  | zero => intro x _; simp
  | succ k ih =>
      intro x hx
      rw [iteratedDerivWithin_succ, iteratedDerivWithin_succ, iteratedDerivWithin_succ]
      have hk_le : k ≤ m := Nat.le_of_succ_le hk
      have hdf := (hf.differentiableOn_iteratedDerivWithin
        (by exact_mod_cast hk) hs x hx).hasDerivWithinAt
      have hdg := (hg.differentiableOn_iteratedDerivWithin
        (by exact_mod_cast hk) hs x hx).hasDerivWithinAt
      exact ((hdf.sub hdg).congr (fun y hy ↦ ih hk_le y hy) (ih hk_le x hx)).derivWithin
        (hs x hx)

private lemma lagrange_uniform_sub_norm_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {n : ℕ} {f : ℝ → F} {a' b' M : ℝ} (ha'b' : a' < b') (hM_nn : 0 ≤ M)
    (hf : ContDiffOn ℝ (n + 1 : ℕ) f (Set.Icc a' b'))
    (hM : ∀ t ∈ Set.Icc a' b', ‖iteratedDerivWithin (n + 1) f (Set.Icc a' b') t‖ ≤ M)
    {t₀ h : ℝ} (hh : 0 < h) (hsub : Set.Icc t₀ (t₀ + (n : ℝ) * h) ⊆ Set.Icc a' b') :
    let tNodes : Fin (n + 1) → ℝ := fun i ↦ t₀ + (i : ℝ) * h
    ∀ t ∈ Set.Icc t₀ (t₀ + (n : ℝ) * h),
      ‖(∑ j : Fin (n + 1), (Lagrange.basis Finset.univ tNodes j).eval t • f (tNodes j)) - f t‖ ≤
        rootEstimateConst n * M * h ^ (n + 1) := by
  intro tNodes t ht
  have htNodes_inj : Function.Injective tNodes := fun i j hij ↦ by
    have h1 : ((i : ℝ) - (j : ℝ)) * h = 0 := by dsimp only [tNodes] at hij; linarith
    exact Fin.ext (Nat.cast_injective (sub_eq_zero.1 ((mul_eq_zero.1 h1).resolve_right hh.ne')))
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · simp only [Nat.cast_zero, zero_mul, add_zero, Set.mem_Icc] at ht
    rw [le_antisymm ht.2 ht.1, Fin.sum_univ_one]
    have h1 : (Lagrange.basis Finset.univ tNodes 0).eval t₀ = 1 := by simp [tNodes]
    rw [h1, one_smul]
    simp only [tNodes, Fin.val_zero, Nat.cast_zero, zero_mul, add_zero, sub_self, norm_zero]
    exact mul_nonneg (mul_nonneg (rootEstimateConst_nonneg 0) hM_nn) (pow_nonneg hh.le _)
  · let s_h : Set ℝ := Set.Icc t₀ (t₀ + (n : ℝ) * h)
    have hs_uniq : UniqueDiffOn ℝ s_h :=
      uniqueDiffOn_Icc (lt_add_of_pos_right t₀ (mul_pos (by exact_mod_cast hn_pos) hh))
    let P_f : ℝ → F := fun x ↦
      ∑ j : Fin (n + 1), (Lagrange.basis Finset.univ tNodes j).eval x • f (tNodes j)
    have hP_cd : ContDiffOn ℝ (n + 1 : ℕ) P_f s_h :=
      ((contDiff_lagrange_sum tNodes fun j ↦ f (tNodes j)).of_le (by simp)).contDiffOn
    have hE_roots : ∀ j : Fin (n + 1), P_f (t₀ + (j : ℝ) * h) - f (t₀ + (j : ℝ) * h) = 0 :=
      fun j ↦ by
        change P_f (tNodes j) - f (tNodes j) = 0; dsimp only [P_f]; rw [Finset.sum_eq_single j]
        · rw [Lagrange.eval_basis_self htNodes_inj.injOn (Finset.mem_univ j), one_smul, sub_self]
        · intro i _ hij; rw [Lagrange.eval_basis_of_ne hij (Finset.mem_univ j), zero_smul]
        · intro hj; exact (hj (Finset.mem_univ j)).elim
    have hE_M : ∀ x ∈ s_h, ‖iteratedDerivWithin (n + 1) (fun y ↦ P_f y - f y) s_h x‖ ≤ M :=
      fun x hx ↦ by
        rw [iteratedDerivWithin_sub_eq hs_uniq hP_cd (hf.mono hsub) (n + 1) le_rfl x hx,
          iteratedDerivWithin_lagrange_sum_eq_zero hn_pos hh tNodes (fun j ↦ f (tNodes j)) hx,
          zero_sub, norm_neg, iteratedDerivWithin_subset_eq hsub hs_uniq (uniqueDiffOn_Icc ha'b')
            hf (n + 1) le_rfl x hx]
        exact hM x (hsub hx)
    exact root_estimate hh (hP_cd.sub (hf.mono hsub)) hE_roots hE_M t ht

private lemma uniform_slice_iteratedDerivWithin_bound {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {U_E K_E : Set E} (hU : IsOpen U_E) (hK : IsCompact K_E)
    (hKU : K_E ⊆ U_E) (hKne : K_E.Nonempty) {a' b' : ℝ} (ha'b' : a' < b')
    {n : ℕ} {g : E × ℝ → E} (hg : ContDiffOn ℝ (n + 1 : ℕ) g (U_E ×ˢ Set.Icc a' b')) :
    ∃ M ≥ 0, ∀ u ∈ K_E, ∀ t ∈ Set.Icc a' b',
      ‖iteratedDerivWithin (n + 1) (fun s ↦ g (u, s)) (Set.Icc a' b') t‖ ≤ M := by
  let I : Set ℝ := Set.Icc a' b'; let D : Set (E × ℝ) := U_E ×ˢ I
  have hI_uniq : UniqueDiffOn ℝ I := uniqueDiffOn_Icc ha'b'
  have hD_uniq : UniqueDiffOn ℝ D := hU.uniqueDiffOn.prod hI_uniq
  let g_seq : ℕ → E × ℝ → E :=
    Nat.rec g (fun _ fn z ↦ fderivWithin ℝ fn D z ((0 : E), (1 : ℝ)))
  have hgseq : ∀ k ≤ n + 1,
      ContDiffOn ℝ ((n + 1 - k : ℕ) : WithTop ℕ∞) (g_seq k) D ∧
      (∀ u ∈ U_E, ∀ t ∈ I, iteratedDerivWithin k (fun s ↦ g (u, s)) I t = g_seq k (u, t)) :=
    fun k hk ↦ by
      induction k with
      | zero =>
          have h0 : g_seq 0 = g := rfl
          rw [h0, Nat.sub_zero]; exact ⟨hg, fun _ _ _ _ ↦ by simp⟩
      | succ k ih =>
          obtain ⟨hcd_k, hiter_k⟩ := ih (Nat.le_of_succ_le hk)
          have hm_le : (((n + 1 - (k + 1) : ℕ) : WithTop ℕ∞) + 1) ≤ (n + 1 - k : ℕ) := by
            norm_cast; omega
          refine ⟨(hcd_k.fderivWithin hD_uniq hm_le).clm_apply contDiffOn_const,
            fun u hu t ht ↦ ?_⟩
          rw [iteratedDerivWithin_succ,
            derivWithin_congr (fun s hs ↦ hiter_k u hu s hs) (hiter_k u hu t ht)]
          have hfat := ((hcd_k.differentiableOn (by norm_cast; omega))
            (u, t) ⟨hu, ht⟩).hasFDerivWithinAt
          have hline : HasDerivWithinAt (fun s : ℝ ↦ (u, s)) ((0 : E), (1 : ℝ)) I t :=
            (hasDerivAt_const t u).hasDerivWithinAt.prodMk (hasDerivAt_id t).hasDerivWithinAt
          exact (hfat.comp_hasDerivWithinAt t hline fun s hs ↦ ⟨hu, hs⟩).derivWithin
            (hI_uniq t ht)
  obtain ⟨hcd_last, hiter_last⟩ := hgseq (n + 1) le_rfl
  obtain ⟨z₀, _, hz₀⟩ := (hK.prod isCompact_Icc).exists_isMaxOn (hKne.prod ⟨a', le_rfl, ha'b'.le⟩)
    (hcd_last.continuousOn.mono (Set.prod_mono hKU Subset.rfl)).norm
  refine ⟨max ‖g_seq (n + 1) z₀‖ 0, le_max_right _ _, fun u hu t ht ↦ ?_⟩
  rw [hiter_last u (hKU hu) t ht]; exact (hz₀ ⟨hu, ht⟩).trans (le_max_left _ _)

private lemma frobenius_proj_sub_le {r m : ℕ} {x y : Grassmannian r m} {B : ℝ}
    (hB : dist x y ≤ B) :
    ‖projMatrix x - projMatrix y‖ ≤ Real.sqrt 2 * B := by
  have h1 := inv_sqrt_two_mul_frobenius_proj_sub_le_dist x y
  have hsq : 0 < Real.sqrt 2 := by positivity
  calc ‖projMatrix x - projMatrix y‖
      = Real.sqrt 2 * ((1 / Real.sqrt 2 : ℝ) * ‖projMatrix x - projMatrix y‖) := by
        field_simp [hsq.ne']
    _ ≤ Real.sqrt 2 * dist x y := mul_le_mul_of_nonneg_left h1 hsq.le
    _ ≤ Real.sqrt 2 * B := mul_le_mul_of_nonneg_left hB hsq.le

private lemma pow_mul_le_of_h_lim {n : ℕ} {h h_lim A B : ℝ} (hh : 0 < h) (hh_le : h ≤ h_lim)
    (h1 : h_lim ≤ 1) (h2 : h_lim ≤ B / (A + 1)) (hA : 0 ≤ A) :
    A * h ^ (n + 1) ≤ B := by
  have hpow : h ^ (n + 1) ≤ h :=
    (pow_le_pow_of_le_one hh.le (hh_le.trans h1) (Nat.succ_pos n)).trans_eq (pow_one h)
  have hden : 0 < A + 1 := by linarith
  have hc : A * h ≤ B := by
    calc A * h ≤ (A + 1) * h := by nlinarith [hh.le]
      _ ≤ (A + 1) * (B / (A + 1)) := mul_le_mul_of_nonneg_left (hh_le.trans h2) hden.le
      _ = B := mul_div_cancel₀ _ hden.ne'
  exact (mul_le_mul_of_nonneg_left hpow hA).trans hc

private lemma totalSpace_snd_cast_eq {r m : ℕ} {p : Grassmannian r m}
    (z : TangentBundle (GrassmannModel r m) (Grassmannian r m)) (hp : z.proj = p) :
    ∃ v : TangentSpace (GrassmannModel r m) p,
      z = TotalSpace.mk' (GrassmannModelSpace r m) p v ∧ ‖v‖ = ‖z.2‖ := by
  obtain ⟨q, w⟩ := z; cases hp; exact ⟨w, rfl, rfl⟩

private lemma totalSpace_mk_grassmannLog_congr {r m : ℕ} {y₁ y₂ x₁ x₂ : Grassmannian r m}
    (hy : y₁ = y₂) (hx : x₁ = x₂) :
    TotalSpace.mk' (GrassmannModelSpace r m) y₁ (grassmannLog y₁ x₁) =
      TotalSpace.mk' (GrassmannModelSpace r m) y₂ (grassmannLog y₂ x₂) := by
  subst hy hx; rfl

private lemma exists_local_normalChart_triv {r m : ℕ} (p₀ : Grassmannian r m) :
    ∃ (r₁ ρ₀ : ℝ) (V₀ : Set (Grassmannian r m))
      (logChart : GrassmannModelSpace r m × GrassmannModelSpace r m → GrassmannModelSpace r m)
      (expChart : GrassmannModelSpace r m × GrassmannModelSpace r m → Grassmannian r m),
      0 < r₁ ∧ r₁ ≤ Real.pi / 2 ∧ 0 < ρ₀ ∧ IsOpen V₀ ∧ p₀ ∈ V₀ ∧
      V₀ ⊆ (chartAt (GrassmannModelSpace r m) p₀).source ∧
      (∀ x ∈ V₀, chartAt (GrassmannModelSpace r m) p₀ x ∈
        Metric.closedBall (chartAt (GrassmannModelSpace r m) p₀ p₀) ρ₀) ∧
      Metric.closedBall (chartAt (GrassmannModelSpace r m) p₀ p₀) ρ₀ ⊆
        Metric.ball (chartAt (GrassmannModelSpace r m) p₀ p₀) (2 * ρ₀) ∧
      Metric.ball (chartAt (GrassmannModelSpace r m) p₀ p₀) (2 * ρ₀) ⊆
        (chartAt (GrassmannModelSpace r m) p₀).target ∧
      ContDiffOn ℝ ∞ logChart
        (Metric.ball (chartAt (GrassmannModelSpace r m) p₀ p₀) (2 * ρ₀) ×ˢ
          Metric.ball (chartAt (GrassmannModelSpace r m) p₀ p₀) (2 * ρ₀)) ∧
      ContMDiffOn 𝓘(ℝ, GrassmannModelSpace r m × GrassmannModelSpace r m) (GrassmannModel r m) ∞
        expChart (Metric.ball (chartAt (GrassmannModelSpace r m) p₀ p₀) (2 * ρ₀) ×ˢ Set.univ) ∧
      (∀ x ∈ V₀, ∀ y ∈ V₀, dist x y < r₁) ∧
      (∀ y ∈ V₀, y ∈ (trivializationAt (GrassmannModelSpace r m)
        (TangentSpace (GrassmannModel r m)) p₀).baseSet) ∧
      (∀ y ∈ V₀, ∀ x ∈ V₀, ∀ hy : y ∈ (trivializationAt (GrassmannModelSpace r m)
        (TangentSpace (GrassmannModel r m)) p₀).baseSet,
        (trivializationAt (GrassmannModelSpace r m) (TangentSpace (GrassmannModel r m))
          p₀).continuousLinearEquivAt ℝ y hy (grassmannLog y x) =
          logChart (chartAt (GrassmannModelSpace r m) p₀ y,
            chartAt (GrassmannModelSpace r m) p₀ x)) ∧
      (∀ y ∈ V₀, ∀ (hy : y ∈ (trivializationAt (GrassmannModelSpace r m)
        (TangentSpace (GrassmannModel r m)) p₀).baseSet)
        (w : TangentSpace (GrassmannModel r m) y),
        expChart (chartAt (GrassmannModelSpace r m) p₀ y,
          (trivializationAt (GrassmannModelSpace r m) (TangentSpace (GrassmannModel r m))
            p₀).continuousLinearEquivAt ℝ y hy w) = grassmannExp y w) := by
  classical
  let E := GrassmannModelSpace r m
  let I_gr := GrassmannModel r m
  let M_gr := Grassmannian r m
  let c := chartAt E p₀
  let triv := trivializationAt E (TangentSpace I_gr) p₀
  have : IsContinuousRiemannianBundle E (fun x : M_gr ↦ TangentSpace I_gr x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I_gr) (n := ∞)
  let e := triv.toPartialDiffeomorph I_gr ∞
  obtain ⟨r₀, hr₀, W₀, hW₀, hnorm_W₀⟩ :=
    TauCeti.Manifold.exists_mem_nhds_forall_isNormalDomain_ball (I := I_gr) (M := M_gr) p₀
  let r₁ := min r₀ (Real.pi / 2)
  have hr₁ : 0 < r₁ := lt_min hr₀ (by positivity)
  have hr₁_pi : r₁ ≤ Real.pi / 2 := min_le_right _ _
  have hloc :=
    TauCeti.Manifold.isLocalDiffeomorphAt_prodMk_proj_riemannianExp_zeroSection
      (I := I_gr) (M := M_gr) p₀
  let Φ := hloc.localInverse
  let z₀ : TangentBundle I_gr M_gr := zeroSection E (TangentSpace I_gr) p₀
  have hExp : (z₀.proj, TauCeti.Manifold.riemannianExp I_gr M_gr z₀.proj z₀.2) = (p₀, p₀) := by
    simp [z₀, zeroSection, TauCeti.Manifold.riemannianExp_zero]
  have hpp_src : (p₀, p₀) ∈ Φ.source := by rw [← hExp]; exact hloc.localInverse_mem_source
  have hΦ_pp : Φ (p₀, p₀) = z₀ := by
    rw [← hExp]; exact hloc.localInverse_left_inv hloc.localInverse_mem_target
  have hev_norm : ∀ᶠ p : M_gr × M_gr in 𝓝 (p₀, p₀), ‖(Φ p).2‖ < r₁ := by
    have hΦ_cont : ContinuousAt Φ (p₀, p₀) :=
      hloc.contMDiffOn_localInverse.continuousOn.continuousAt
        (hloc.localInverse_open_source.mem_nhds hpp_src)
    have h0 : ‖(Φ (p₀, p₀)).2‖ < r₁ := by
      rw [hΦ_pp]; change ‖(0 : TangentSpace I_gr p₀)‖ < r₁; simpa only [norm_zero] using hr₁
    exact ((TauCeti.continuous_norm_bundle E
      (fun x : M_gr ↦ TangentSpace I_gr x)).continuousAt.comp hΦ_cont) (isOpen_Iio.mem_nhds h0)
  have hev_all : {p : M_gr × M_gr | p ∈ Φ.source ∧ ‖(Φ p).2‖ < r₁} ∈ 𝓝 (p₀, p₀) :=
    Filter.inter_mem (hloc.localInverse_open_source.mem_nhds hpp_src) hev_norm
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hev_all
  obtain ⟨P, hP, Q, hQ, hPQ⟩ := hev_all
  obtain ⟨V_big, hV_sub, hV_open, hp₀_V⟩ := mem_nhds_iff.1
    (Filter.inter_mem (Filter.inter_mem (Filter.inter_mem hP hQ) hW₀)
      (c.open_source.mem_nhds (mem_chart_source E p₀)))
  obtain ⟨δ_c, hδ_c, hδ_ball⟩ := Metric.isOpen_iff.1
    (c.isOpen_image_of_subset_source hV_open fun x hx ↦ (hV_sub hx).2)
    (c p₀) ⟨p₀, hp₀_V, rfl⟩
  let ρ₀ := δ_c / 2; have hρ₀ : 0 < ρ₀ := half_pos hδ_c
  let U_E : Set E := Metric.ball (c p₀) (2 * ρ₀)
  have hB_sub : Metric.closedBall (c p₀) ρ₀ ⊆ U_E := Metric.closedBall_subset_ball (by linarith)
  have hUE_sub : U_E ⊆ c '' V_big := fun u hu ↦
    hδ_ball (by simpa [U_E, ρ₀, two_mul, add_halves] using hu)
  have hUE_target : U_E ⊆ c.target := fun u hu ↦ by
    obtain ⟨x, hxV, hxu⟩ := hUE_sub hu; rw [← hxu]; exact c.map_source (hV_sub hxV).2
  have hUE_symm : ∀ u ∈ U_E, c.symm u ∈ V_big := fun u hu ↦ by
    obtain ⟨x, hxV, hxu⟩ := hUE_sub hu; rw [← hxu, c.left_inv (hV_sub hxV).2]; exact hxV
  let V₀ : Set M_gr := c.source ∩ c ⁻¹' Metric.ball (c p₀) ρ₀
  have hV₀_open : IsOpen V₀ :=
    c.continuousOn.isOpen_inter_preimage c.open_source Metric.isOpen_ball
  have hp₀_V₀ : p₀ ∈ V₀ := ⟨mem_chart_source E p₀, Metric.mem_ball_self hρ₀⟩
  have hV₀_sub : V₀ ⊆ c.source := fun _ h ↦ h.1
  have hV₀_ball : ∀ x ∈ V₀, c x ∈ Metric.closedBall (c p₀) ρ₀ := fun x hx ↦
    Metric.ball_subset_closedBall hx.2
  have hV₀_UE : ∀ x ∈ V₀, c x ∈ U_E := fun x hx ↦ hB_sub (hV₀_ball x hx)
  let logChart : E × E → E := fun p ↦ (triv (Φ (c.symm p.1, c.symm p.2))).2
  let expChart : E × E → M_gr := fun p ↦
    let z := e.symm (c.symm p.1, p.2); TauCeti.Manifold.riemannianExp I_gr M_gr z.proj z.2
  have hPhi_props : ∀ u ∈ U_E, ∀ v ∈ U_E,
      Φ (c.symm u, c.symm v) = TotalSpace.mk' E (c.symm u) (grassmannLog (c.symm u) (c.symm v)) ∧
      ‖grassmannLog (c.symm u) (c.symm v)‖ < r₁ ∧ dist (c.symm u) (c.symm v) < r₁ :=
    fun u hu v hv ↦ by
      have hmem : (c.symm u, c.symm v) ∈ Φ.source ∧ ‖(Φ (c.symm u, c.symm v)).2‖ < r₁ :=
        hPQ (Set.mk_mem_prod (hV_sub (hUE_symm u hu)).1.1.1 (hV_sub (hUE_symm v hv)).1.1.2)
      have hright := hloc.localInverse_right_inv hmem.1
      obtain ⟨w, hΦ_eq, hw_norm⟩ := totalSpace_snd_cast_eq (Φ (c.symm u, c.symm v))
        (congrArg Prod.fst hright)
      have hexp_w : TauCeti.Manifold.riemannianExp I_gr M_gr (c.symm u) w = c.symm v :=
        (congrArg (fun z : TangentBundle I_gr M_gr ↦
          TauCeti.Manifold.riemannianExp I_gr M_gr z.proj z.2) hΦ_eq).symm.trans
          (congrArg Prod.snd hright)
      have hw_lt : ‖w‖ < r₁ := hw_norm.symm ▸ hmem.2
      have hw_ball : w ∈ Metric.ball (0 : TangentSpace I_gr (c.symm u)) r₁ :=
        mem_ball_zero_iff.2 hw_lt
      have hnd : TauCeti.Manifold.IsNormalDomain I_gr M_gr (c.symm u) (Metric.ball 0 r₁) :=
        (hnorm_W₀ (c.symm u) (hV_sub (hUE_symm u hu)).1.2).1.ball
          (Metric.ball_subset_ball (min_le_left _ _)) hr₁
      have hw_rlog :
          TauCeti.Manifold.riemannianLog I_gr M_gr (c.symm u) (Metric.ball 0 r₁) (c.symm v) = w :=
        by rw [← hexp_w]; exact hnd.riemannianLog_riemannianExp hw_ball
      have hw_glog : grassmannLog (c.symm u) (c.symm v) = w := by
        rw [grassmannLog_eq_riemannianLog_of_norm_lt ⟨w, hw_ball, hexp_w⟩
          (hw_rlog ▸ hw_lt.trans_le hr₁_pi), hw_rlog]
      refine ⟨by rw [hΦ_eq, hw_glog], hw_glog ▸ hw_lt, ?_⟩
      rw [← hexp_w, hnd.dist_riemannianExp_eq_of_mem_ball (Metric.ball_subset_ball le_rfl) hw_ball]
      exact hw_lt
  have hc_symm : ContMDiffOn 𝓘(ℝ, E) I_gr ∞ c.symm U_E :=
    (contMDiffOn_chart_symm (I := I_gr) (x := p₀)).mono hUE_target
  have hlog_smooth : ContDiffOn ℝ ∞ logChart (U_E ×ˢ U_E) := by
    rw [← contMDiffOn_iff_contDiffOn]
    have hprod_map : ContMDiffOn 𝓘(ℝ, E × E) (I_gr.prod I_gr) ∞
        (fun p : E × E ↦ (c.symm p.1, c.symm p.2)) (U_E ×ˢ U_E) :=
      (hc_symm.comp (ContinuousLinearMap.fst ℝ E E).contMDiffOn
        fun _ hp ↦ (Set.mem_prod.1 hp).1).prodMk
        (hc_symm.comp (ContinuousLinearMap.snd ℝ E E).contMDiffOn fun _ hp ↦ (Set.mem_prod.1 hp).2)
    have hPhi_comp : ContMDiffOn 𝓘(ℝ, E × E) I_gr.tangent ∞
        (fun p : E × E ↦ Φ (c.symm p.1, c.symm p.2)) (U_E ×ˢ U_E) :=
      hloc.contMDiffOn_localInverse.comp hprod_map fun p hp ↦
        (hPQ (Set.mk_mem_prod (hV_sub (hUE_symm p.1 hp.1)).1.1.1
          (hV_sub (hUE_symm p.2 hp.2)).1.1.2)).1
    have hmaps_triv : Set.MapsTo (fun p : E × E ↦ Φ (c.symm p.1, c.symm p.2))
        (U_E ×ˢ U_E) e.source := fun p hp ↦ by
      rw [Bundle.Trivialization.toPartialDiffeomorph_source, triv.source_eq, Set.mem_preimage]
      dsimp only; rw [(hPhi_props p.1 hp.1 p.2 hp.2).1, TangentBundle.trivializationAt_baseSet]
      exact c.map_target (hUE_target hp.1)
    have htriv_snd : ContMDiffOn I_gr.tangent 𝓘(ℝ, E) ∞
        (fun z : TangentBundle I_gr M_gr ↦ (triv z).2) e.source :=
      (contMDiff_snd.comp_contMDiffOn e.contMDiffOn).congr fun z _ ↦
        congrArg Prod.snd (congrFun
          (Bundle.Trivialization.coe_toPartialDiffeomorph (IB := I_gr) (n := ∞) triv).symm z)
    exact htriv_snd.comp hPhi_comp hmaps_triv
  have hexp_smooth : ContMDiffOn 𝓘(ℝ, E × E) I_gr ∞ expChart (U_E ×ˢ Set.univ) := by
    have hpair1 : ContMDiffOn 𝓘(ℝ, E × E) (I_gr.prod 𝓘(ℝ, E)) ∞
        (fun p : E × E ↦ (c.symm p.1, p.2)) (U_E ×ˢ Set.univ) :=
      (hc_symm.comp (ContinuousLinearMap.fst ℝ E E).contMDiffOn
        fun _ hp ↦ (Set.mem_prod.1 hp).1).prodMk (ContinuousLinearMap.snd ℝ E E).contMDiffOn
    have hmaps_tgt : Set.MapsTo (fun p : E × E ↦ (c.symm p.1, p.2))
        (U_E ×ˢ Set.univ) e.target := fun p hp ↦ by
      rw [Bundle.Trivialization.toPartialDiffeomorph_target, triv.target_eq,
        TangentBundle.trivializationAt_baseSet]
      exact ⟨c.map_target (hUE_target hp.1), Set.mem_univ _⟩
    have hexp_tb : ContMDiff I_gr.tangent I_gr ∞
        (fun z : TangentBundle I_gr M_gr ↦
          TauCeti.Manifold.riemannianExp I_gr M_gr z.proj z.2) := by
      have h := TauCeti.Manifold.contMDiffOn_prodMk_proj_riemannianExp (I := I_gr) (M := M_gr)
      have huniv : {z : TangentBundle I_gr M_gr |
          z.2 ∈ TauCeti.Manifold.expDomain I_gr M_gr z.proj} = Set.univ := by
        ext z; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        rw [expDomain_grassmannian_eq_univ]; trivial
      rw [huniv, contMDiffOn_univ] at h; exact contMDiff_snd.comp h
    exact hexp_tb.comp_contMDiffOn (e.symm.contMDiffOn.comp hpair1 hmaps_tgt)
  have hdist_V₀ : ∀ x ∈ V₀, ∀ y ∈ V₀, dist x y < r₁ := fun x hx y hy ↦ by
    have hd := (hPhi_props (c x) (hV₀_UE x hx) (c y) (hV₀_UE y hy)).2.2
    rwa [c.left_inv (hV₀_sub hx), c.left_inv (hV₀_sub hy)] at hd
  refine ⟨r₁, ρ₀, V₀, logChart, expChart, hr₁, hr₁_pi, hρ₀, hV₀_open, hp₀_V₀, hV₀_sub, hV₀_ball,
    hB_sub, hUE_target, hlog_smooth, hexp_smooth, hdist_V₀,
    fun y hy ↦ by rw [TangentBundle.trivializationAt_baseSet]; exact hV₀_sub hy,
    fun y hy x hx _ ↦ ?_, fun y hy hy_triv w ↦ ?_⟩
  · change (triv (TotalSpace.mk' E y (grassmannLog y x))).2 =
      (triv (Φ (c.symm (c y), c.symm (c x)))).2
    rw [(hPhi_props (c y) (hV₀_UE y hy) (c x) (hV₀_UE x hx)).1,
      totalSpace_mk_grassmannLog_congr (c.left_inv (hV₀_sub hy)) (c.left_inv (hV₀_sub hx))]
  · dsimp only [expChart]
    have hsymm : e.symm (c.symm (c y), triv.continuousLinearEquivAt ℝ y hy_triv w) =
        triv.toOpenPartialHomeomorph.symm
          ⟨c.symm (c y), triv.continuousLinearEquivAt ℝ y hy_triv w⟩ :=
      Bundle.Trivialization.toPartialDiffeomorph_symm_apply (IB := I_gr) (n := ∞) triv _
    rw [hsymm, c.left_inv (hV₀_sub hy),
      Bundle.Trivialization.symm_apply_eq_mk_continuousLinearEquivAt_symm (R := ℝ) (e := triv)
        _ hy_triv,
      (triv.continuousLinearEquivAt ℝ y hy_triv).symm_apply_apply w, grassmannExp_eq_riemannianExp]

/-! ### 1. Tangent-Space Interpolation (`TSI_n`) -/

/-- Tangent-space Lagrange polynomial $\Delta(t) = \sum_{j=0}^n L_j(t)\,\mathrm{Log}_{\mathcal{Y}
_{\mathrm{ref}}}(\mathcal{Y}_j) \in T_{\mathcal{Y}_{\mathrm{ref}}}\mathrm{Gr}(r, m)$ for
$\mathrm{TSI}_n$. -/
def tsiTangent {r m n : ℕ} (yRef : Grassmannian r m)
    (Y : Fin (n + 1) → Grassmannian r m) (tNodes : Fin (n + 1) → ℝ) (t : ℝ) :
    TangentSpace (GrassmannModel r m) yRef :=
  ∑ j : Fin (n + 1), (Lagrange.basis Finset.univ tNodes j).eval t • grassmannLog yRef (Y j)

/-- Definitional expansion of `tsiTangent`. -/
theorem tsiTangent_def {r m n : ℕ} (yRef : Grassmannian r m)
    (Y : Fin (n + 1) → Grassmannian r m) (tNodes : Fin (n + 1) → ℝ) (t : ℝ) :
    tsiTangent yRef Y tNodes t =
      ∑ j : Fin (n + 1),
        (Lagrange.basis Finset.univ tNodes j).eval t • grassmannLog yRef (Y j) := by
  rfl

/-- Equivalence between `tsiTangent` and classical Euclidean Neville interpolation in
$T_{\mathcal{Y}_{\mathrm{ref}}}\mathrm{Gr}(r, m)$ when the nodes are distinct. -/
theorem tsiTangent_eq_neville {r m n : ℕ} (yRef : Grassmannian r m)
    (Y : Fin (n + 1) → Grassmannian r m) {tNodes : Fin (n + 1) → ℝ}
    (hInj : Function.Injective tNodes) (t : ℝ) :
    tsiTangent yRef Y tNodes t = neville (fun j ↦ grassmannLog yRef (Y j)) tNodes t := by
  rw [tsiTangent_def, neville_eq_sum_lagrangeBasis _ hInj t]

/-- Nodal evaluation of `tsiTangent`: $\Delta(t_\ell) = \mathrm{Log}_{\mathcal{Y}_{\mathrm{ref}}}
(\mathcal{Y}_\ell)$ when the nodes are distinct. -/
theorem tsiTangent_at_node {r m n : ℕ} (yRef : Grassmannian r m)
    (Y : Fin (n + 1) → Grassmannian r m) {tNodes : Fin (n + 1) → ℝ}
    (hInj : Function.Injective tNodes) (l : Fin (n + 1)) :
    tsiTangent yRef Y tNodes (tNodes l) = grassmannLog yRef (Y l) := by
  rw [tsiTangent_def, Finset.sum_eq_single l]
  · rw [Lagrange.eval_basis_self hInj.injOn (Finset.mem_univ l), one_smul]
  · intro j _ hjl; rw [Lagrange.eval_basis_of_ne hjl (Finset.mem_univ l), zero_smul]
  · intro hl; exact (hl (Finset.mem_univ l)).elim

/-- Tangent-space interpolation $\mathrm{TSI}_n(\mathcal{Y}_{\mathrm{ref}}; \mathcal{Y}_0, \dots,
\mathcal{Y}_n; t) = \mathrm{Exp}_{\mathcal{Y}_{\mathrm{ref}}}(\Delta(t))$. -/
def tsiInterp {r m n : ℕ} (yRef : Grassmannian r m)
    (Y : Fin (n + 1) → Grassmannian r m) (tNodes : Fin (n + 1) → ℝ) (t : ℝ) :
    Grassmannian r m :=
  grassmannExp yRef (tsiTangent yRef Y tNodes t)

/-- Definitional expansion of `tsiInterp`. -/
theorem tsiInterp_def {r m n : ℕ} (yRef : Grassmannian r m)
    (Y : Fin (n + 1) → Grassmannian r m) (tNodes : Fin (n + 1) → ℝ) (t : ℝ) :
    tsiInterp yRef Y tNodes t = grassmannExp yRef (tsiTangent yRef Y tNodes t) := by
  rfl

/-- Exact nodal interpolation for $\mathrm{TSI}_n$: if the nodes are distinct and all principal
angles between $\mathcal{Y}_{\mathrm{ref}}$ and $\mathcal{Y}_\ell$ are strictly below $\pi / 2$,
then $\mathrm{TSI}_n(t_\ell) = \mathcal{Y}_\ell$. -/
theorem tsi_interpolation {r m n : ℕ} (yRef : Grassmannian r m)
    (Y : Fin (n + 1) → Grassmannian r m) {tNodes : Fin (n + 1) → ℝ}
    (hInj : Function.Injective tNodes) (l : Fin (n + 1))
    (hacute : ∀ j : Fin r, principalAnglesVec yRef (Y l) j < Real.pi / 2) :
    tsiInterp yRef Y tNodes (tNodes l) = Y l := by
  rw [tsiInterp_def, tsiTangent_at_node yRef Y hInj l, grassmannExp_grassmannLog_eq hacute]

/-- Distance form of nodal interpolation for $\mathrm{TSI}_n$ when
$d_{\mathrm{Gr}}(\mathcal{Y}_{\mathrm{ref}}, \mathcal{Y}_\ell) < \pi / 2$. -/
theorem tsi_interpolation_of_dist_lt {r m n : ℕ} (yRef : Grassmannian r m)
    (Y : Fin (n + 1) → Grassmannian r m) {tNodes : Fin (n + 1) → ℝ}
    (hInj : Function.Injective tNodes) (l : Fin (n + 1))
    (hdist : dist yRef (Y l) < Real.pi / 2) :
    tsiInterp yRef Y tNodes (tNodes l) = Y l :=
  tsi_interpolation yRef Y hInj l (forall_principalAnglesVec_lt_pi_div_two_of_dist_lt hdist)

/-- **Uniform $(n + 1)$-st order accuracy of `TSI_n` on a normal ball**: if
$\gamma \in C^{n+1}([a, b])$ lies inside a normal ball `Metric.ball 0 R` ($0 < R \le \pi / 2$)
centered at $\mathcal{Y}_{\mathrm{ref}}$, then there exist $h_{\lim} > 0$ and $C \ge 0$ such that
both $d_{\mathrm{Gr}}(\gamma(t), \mathrm{TSI}_n(t)) \le C h^{n+1}$ and
$\|P_{\gamma(t)} - P_{\mathrm{TSI}_n(t)}\|_F \le \sqrt{2}\,C\,h^{n+1}$ hold uniformly on
subgrids $[t_0, t_0 + n h] \subseteq [a, b]$ with $0 < h \le h_{\lim}$. -/
theorem tsi_accuracy_of_normalDomain {r m n : ℕ} {γ : ℝ → Grassmannian r m} {a b : ℝ}
    (hab : a < b) (hγ : ContMDiffOn 𝓘(ℝ, ℝ) (GrassmannModel r m) (n + 1 : ℕ) γ (Set.Icc a b))
    (yRef : Grassmannian r m) {R : ℝ} (_hR_pos : 0 < R) (hR_pi : R ≤ Real.pi / 2)
    (hdom : TauCeti.Manifold.IsNormalDomain (GrassmannModel r m) (Grassmannian r m) yRef
      (Metric.ball 0 R))
    (hγ_dist : ∀ t ∈ Set.Icc a b, dist yRef (γ t) < R) :
    ∃ h_lim > 0, ∃ C ≥ 0, ∀ (t₀ h : ℝ), 0 < h → h ≤ h_lim →
      Set.Icc t₀ (t₀ + (n : ℝ) * h) ⊆ Set.Icc a b →
      let Y : Fin (n + 1) → Grassmannian r m := fun i ↦ γ (t₀ + (i : ℝ) * h)
      let tNodes : Fin (n + 1) → ℝ := fun i ↦ t₀ + (i : ℝ) * h
      ∀ t ∈ Set.Icc t₀ (t₀ + (n : ℝ) * h),
        dist (γ t) (tsiInterp yRef Y tNodes t) ≤ C * h ^ (n + 1) ∧
          ‖projMatrix (γ t) - projMatrix (tsiInterp yRef Y tNodes t)‖ ≤
            Real.sqrt 2 * C * h ^ (n + 1) := by
  let I_gr := GrassmannModel r m; let M_gr := Grassmannian r m; let E := GrassmannModelSpace r m
  let V : Set (TangentSpace I_gr yRef) := Metric.ball 0 R
  let φ := SmoothCoordChart.ofNormalDomain hdom
  let L : TangentSpace I_gr yRef ≃L[ℝ] E :=
    (trivializationAt E (TangentSpace I_gr) yRef).continuousLinearEquivAt ℝ yRef
      (mem_baseSet_trivializationAt E (TangentSpace I_gr) yRef)
  let ξ : ℝ → TangentSpace I_gr yRef := fun t ↦ grassmannLog yRef (γ t)
  have hlog_ball : ∀ t ∈ Set.Icc a b,
      γ t ∈ TauCeti.Manifold.riemannianExp I_gr M_gr yRef '' V ∧
        ξ t = TauCeti.Manifold.riemannianLog I_gr M_gr yRef V (γ t) := fun t ht ↦
    grassmannLog_eq_riemannianLog_ball hdom hR_pi (hγ_dist t ht)
  have hφ_cd : ContDiffOn ℝ (n + 1 : ℕ) (fun t ↦ φ (γ t)) (Set.Icc a b) := by
    rw [← contMDiffOn_iff_contDiffOn]
    exact (φ.contMDiffOn_toFun.of_le (by simp)).comp hγ fun t ht ↦ (hlog_ball t ht).1
  have hξ_cd : ContDiffOn ℝ (n + 1 : ℕ) ξ (Set.Icc a b) :=
    ((L.symm : E →L[ℝ] TangentSpace I_gr yRef).contDiff.comp_contDiffOn hφ_cd).congr
      fun t ht ↦ by
        dsimp only [Function.comp_def]; rw [SmoothCoordChart.ofNormalDomain_apply hdom (γ t)]
        change ξ t = L.symm (L (TauCeti.Manifold.riemannianLog I_gr M_gr yRef V (γ t)))
        rw [L.symm_apply_apply, (hlog_ball t ht).2]
  have hab_ne : (Set.Icc a b).Nonempty := ⟨a, le_rfl, hab.le⟩
  obtain ⟨t_max, _, ht_max⟩ := isCompact_Icc.exists_isMaxOn hab_ne
    (hξ_cd.continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Icc hab)).norm
  let M_ξ : ℝ := max ‖iteratedDerivWithin (n + 1) ξ (Set.Icc a b) t_max‖ 0
  have hMξ_nn : 0 ≤ M_ξ := le_max_right _ _
  obtain ⟨t_rad, ht_rad_mem, ht_rad_max⟩ :=
    isCompact_Icc.exists_isMaxOn hab_ne hξ_cd.continuousOn.norm
  let R_curve : ℝ := ‖ξ t_rad‖
  have hR_curve_lt : R_curve < R := by
    have h1 := norm_grassmannLog_eq_dist (forall_principalAnglesVec_lt_pi_div_two_of_dist_lt
      ((hγ_dist t_rad ht_rad_mem).trans_le hR_pi))
    change R_curve = dist yRef (γ t_rad) at h1; rw [h1]; exact hγ_dist t_rad ht_rad_mem
  let R₁ : ℝ := (R_curve + R) / 2; have hR₁_lt : R₁ < R := by dsimp only [R₁]; linarith
  let h_lim : ℝ := min 1 (((R - R_curve) / 2) / (rootEstimateConst n * M_ξ + 1))
  have hh_lim_pos : 0 < h_lim := lt_min zero_lt_one (div_pos (by linarith) (by
    have := mul_nonneg (rootEstimateConst_nonneg n) hMξ_nn; linarith))
  have : IsContinuousRiemannianBundle E (fun x : M_gr ↦ TangentSpace I_gr x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I_gr) (n := ∞)
  let K_ref : Set M_gr :=
    TauCeti.Manifold.riemannianExp I_gr M_gr yRef '' Metric.closedBall 0 R₁
  obtain ⟨C_K, hC_K_nn, hC_K⟩ := dist_le_lipschitz_norm_sub_of_compact_subset φ
    ((isCompact_closedBall 0 R₁).image_of_continuousOn
      ((TauCeti.Manifold.contMDiffOn_riemannianExp (I := I_gr) (M := M_gr) yRef).continuousOn.mono
        ((Metric.closedBall_subset_ball hR₁_lt).trans hdom.subset_expDomain)))
    (Set.image_mono (Metric.closedBall_subset_ball hR₁_lt))
  let L_clm : TangentSpace I_gr yRef →L[ℝ] E := L
  let C : ℝ := C_K * ‖L_clm‖ * (rootEstimateConst n * M_ξ)
  refine ⟨h_lim, hh_lim_pos, C, mul_nonneg (mul_nonneg hC_K_nn (norm_nonneg L_clm))
    (mul_nonneg (rootEstimateConst_nonneg n) hMξ_nn), fun t₀ h hh hh_le hsub t ht ↦ ?_⟩
  let Y : Fin (n + 1) → Grassmannian r m := fun i ↦ γ (t₀ + (i : ℝ) * h)
  let tNodes : Fin (n + 1) → ℝ := fun i ↦ t₀ + (i : ℝ) * h
  let Δ : ℝ → TangentSpace I_gr yRef := tsiTangent yRef Y tNodes
  have hE_est : ‖Δ t - ξ t‖ ≤ rootEstimateConst n * M_ξ * h ^ (n + 1) := by
    simpa only [Δ, tsiTangent_def] using lagrange_uniform_sub_norm_le hab hMξ_nn hξ_cd
      (fun s hs ↦ (ht_max hs).trans (le_max_left _ _)) hh hsub t ht
  have hΔ_ball : Δ t ∈ Metric.closedBall (0 : TangentSpace I_gr yRef) R₁ := by
    have hΔ_diff_eps := hE_est.trans (pow_mul_le_of_h_lim hh hh_le (min_le_left _ _)
      (min_le_right _ _) (mul_nonneg (rootEstimateConst_nonneg n) hMξ_nn))
    rw [mem_closedBall_zero_iff]
    calc ‖Δ t‖ = ‖ξ t + (Δ t - ξ t)‖ := by rw [add_sub_cancel]
      _ ≤ ‖ξ t‖ + ‖Δ t - ξ t‖ := norm_add_le _ _
      _ ≤ R_curve + (R - R_curve) / 2 := add_le_add (ht_rad_max (hsub ht)) hΔ_diff_eps
      _ = R₁ := by dsimp only [R₁]; ring
  have hγ_K : γ t ∈ K_ref := ⟨ξ t, mem_closedBall_zero_iff.2
    ((ht_rad_max (hsub ht)).trans (by dsimp only [R₁]; linarith)), by
      rw [(hlog_ball t (hsub ht)).2]
      exact TauCeti.Manifold.riemannianExp_riemannianLog (hlog_ball t (hsub ht)).1⟩
  have htsi_K : tsiInterp yRef Y tNodes t ∈ K_ref :=
    ⟨Δ t, hΔ_ball, by rw [tsiInterp_def, grassmannExp_eq_riemannianExp]⟩
  have hφ_tsi : φ (tsiInterp yRef Y tNodes t) = L (Δ t) := by
    rw [tsiInterp_def, grassmannExp_eq_riemannianExp, SmoothCoordChart.ofNormalDomain_apply hdom _]
    change L (TauCeti.Manifold.riemannianLog I_gr M_gr yRef V
      (TauCeti.Manifold.riemannianExp I_gr M_gr yRef (Δ t))) = L (Δ t)
    rw [hdom.riemannianLog_riemannianExp (Metric.closedBall_subset_ball hR₁_lt hΔ_ball)]
  have hφ_γ : φ (γ t) = L (ξ t) := by
    rw [SmoothCoordChart.ofNormalDomain_apply hdom _]
    change L (TauCeti.Manifold.riemannianLog I_gr M_gr yRef V (γ t)) = L (ξ t)
    rw [(hlog_ball t (hsub ht)).2]
  have hdist_est : dist (γ t) (tsiInterp yRef Y tNodes t) ≤ C * h ^ (n + 1) := by
    calc dist (γ t) (tsiInterp yRef Y tNodes t)
        ≤ C_K * ‖φ (γ t) - φ (tsiInterp yRef Y tNodes t)‖ :=
          hC_K (γ t) hγ_K (tsiInterp yRef Y tNodes t) htsi_K
      _ = C_K * ‖L_clm (ξ t - Δ t)‖ := by rw [hφ_γ, hφ_tsi, ← L.map_sub]; rfl
      _ ≤ C_K * (‖L_clm‖ * ‖ξ t - Δ t‖) :=
          mul_le_mul_of_nonneg_left (L_clm.le_opNorm _) hC_K_nn
      _ = C_K * ‖L_clm‖ * ‖Δ t - ξ t‖ := by rw [norm_sub_rev]; ring
      _ ≤ C_K * ‖L_clm‖ * (rootEstimateConst n * M_ξ * h ^ (n + 1)) :=
          mul_le_mul_of_nonneg_left hE_est (mul_nonneg hC_K_nn (norm_nonneg L_clm))
      _ = C * h ^ (n + 1) := by dsimp only [C]; ring
  exact ⟨hdist_est, (frobenius_proj_sub_le hdist_est).trans_eq (by ring)⟩

/-- **Uniform variable-reference $(n + 1)$-st order accuracy of `TSI_n`**:
around any interior point $t_\ast \in (a, b)$ of a $C^{n+1}$ curve $\gamma$, there exist an
open neighborhood $V_{\mathrm{ref}} \ni \gamma(t_\ast)$, a subinterval $[a', b'] \subseteq [a, b]$
containing $t_\ast$ in $(a', b')$ with $\gamma([a', b']) \subseteq V_{\mathrm{ref}}$, a uniform
step bound $h_{\lim} > 0$, and a uniform constant $C \ge 0$ such that for **every** reference
subspace $\mathcal{Y}_{\mathrm{ref}} \in V_{\mathrm{ref}}$ (such as $\gamma(t_0)$, the stencil
midpoint, or a target-dependent point), $\mathrm{TSI}_n$ attains $(n + 1)$-st order accuracy. -/
theorem tsi_accuracy_uniform_ref_around_point {r m n : ℕ} {γ : ℝ → Grassmannian r m}
    {a b t_star : ℝ} (ht_star : t_star ∈ Set.Ioo a b)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) (GrassmannModel r m) (n + 1 : ℕ) γ (Set.Icc a b)) :
    ∃ (V_ref : Set (Grassmannian r m)), IsOpen V_ref ∧ γ t_star ∈ V_ref ∧
      ∃ (a' b' h_lim C : ℝ), t_star ∈ Set.Ioo a' b' ∧ Set.Icc a' b' ⊆ Set.Icc a b ∧
        (∀ t ∈ Set.Icc a' b', γ t ∈ V_ref) ∧ 0 < h_lim ∧ 0 ≤ C ∧
        ∀ yRef ∈ V_ref, ∀ (t₀ h : ℝ), 0 < h → h ≤ h_lim →
          Set.Icc t₀ (t₀ + (n : ℝ) * h) ⊆ Set.Icc a' b' →
          let Y : Fin (n + 1) → Grassmannian r m := fun i ↦ γ (t₀ + (i : ℝ) * h)
          let tNodes : Fin (n + 1) → ℝ := fun i ↦ t₀ + (i : ℝ) * h
          ∀ t ∈ Set.Icc t₀ (t₀ + (n : ℝ) * h),
            dist (γ t) (tsiInterp yRef Y tNodes t) ≤ C * h ^ (n + 1) ∧
              ‖projMatrix (γ t) - projMatrix (tsiInterp yRef Y tNodes t)‖ ≤
                Real.sqrt 2 * C * h ^ (n + 1) := by
  let I_gr := GrassmannModel r m; let M_gr := Grassmannian r m; let E := GrassmannModelSpace r m
  let p₀ := γ t_star; let c := chartAt E p₀
  let triv := trivializationAt E (TangentSpace I_gr) p₀
  obtain ⟨r₁, ρ₀, V₀, logChart, expChart, hr₁, hr₁_pi, hρ₀, hV₀_open, hp₀_V₀, hV₀_sub, hV₀_ball,
    hB_sub, _hUE_target, hlog_smooth, hexp_smooth, hdist_V₀, hy_triv_mem, hlog_triv, hexp_triv⟩ :=
    exists_local_normalChart_triv p₀
  have : IsContinuousRiemannianBundle E (fun x : M_gr ↦ TangentSpace I_gr x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I_gr) (n := ∞)
  let U_E : Set E := Metric.ball (c p₀) (2 * ρ₀)
  have hpt_exp : (c p₀, (0 : E)) ∈ U_E ×ˢ (Set.univ : Set E) :=
    ⟨Metric.mem_ball_self (by positivity), Set.mem_univ _⟩
  obtain ⟨r_lip, hr_lip_pos, L_exp, hlip⟩ :=
    TauCeti.IsRiemannianManifold.exists_lipschitzOnWith_of_contMDiffAt
      ((hexp_smooth.contMDiffAt ((Metric.isOpen_ball.prod isOpen_univ).mem_nhds hpt_exp)).of_le
        (by simp))
  have hlog_self0 : logChart (c p₀, c p₀) = 0 := by
    rw [← hlog_triv p₀ hp₀_V₀ p₀ hp₀_V₀ (hy_triv_mem p₀ hp₀_V₀), grassmannLog_self, map_zero]
  have hpt_log : (c p₀, c p₀) ∈ U_E ×ˢ U_E :=
    ⟨Metric.mem_ball_self (by positivity), Metric.mem_ball_self (by positivity)⟩
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousAt_iff.1
    (hlog_smooth.continuousOn.continuousAt
      ((Metric.isOpen_ball.prod Metric.isOpen_ball).mem_nhds hpt_log))
    (r_lip / 2) (half_pos hr_lip_pos)
  let V_ref : Set M_gr := V₀ ∩ (c.source ∩ c ⁻¹' Metric.ball (c p₀) (min ρ₀ (min r_lip δ₁)))
  have hVref_open : IsOpen V_ref :=
    hV₀_open.inter (c.continuousOn.isOpen_inter_preimage c.open_source Metric.isOpen_ball)
  have hp₀_Vref : p₀ ∈ V_ref :=
    ⟨hp₀_V₀, mem_chart_source E p₀, Metric.mem_ball_self (lt_min hρ₀ (lt_min hr_lip_pos hδ₁_pos))⟩
  have hVref_dist : ∀ x ∈ V_ref, dist (c x) (c p₀) < min r_lip δ₁ := fun x hx ↦
    lt_of_lt_of_le (Metric.mem_ball.1 hx.2.2) (min_le_right _ _)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhds_iff.1
    ((hγ.continuousOn.continuousAt (Icc_mem_nhds ht_star.1 ht_star.2)).preimage_mem_nhds
      (hVref_open.mem_nhds hp₀_Vref))
  let d := min (δ / 2) (min (t_star - a) (b - t_star))
  have hd_pos : 0 < d :=
    lt_min (half_pos hδ_pos) (lt_min (sub_pos.2 ht_star.1) (sub_pos.2 ht_star.2))
  let a' := t_star - d; let b' := t_star + d
  have ha'b' : a' < b' := by dsimp only [a', b']; linarith
  have hsub_ab : Set.Icc a' b' ⊆ Set.Icc a b := fun t ht ↦ by
    have hd1 : d ≤ t_star - a := (min_le_right _ _).trans (min_le_left _ _)
    have hd2 : d ≤ b - t_star := (min_le_right _ _).trans (min_le_right _ _)
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hγ_Vref : ∀ t ∈ Set.Icc a' b', γ t ∈ V_ref := fun t ht ↦ by
    apply hδ; rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    have hd0 : d ≤ δ / 2 := min_le_left _ _; constructor <;> linarith [ht.1, ht.2]
  have hcγ_cd : ContDiffOn ℝ (n + 1 : ℕ) (fun t ↦ c (γ t)) (Set.Icc a' b') := by
    rw [← contMDiffOn_iff_contDiffOn]
    exact (contMDiffOn_chart (I := I_gr) (x := p₀) (n := (n + 1 : ℕ))).comp
      (hγ.mono hsub_ab) fun t ht ↦ hV₀_sub (hγ_Vref t ht).1
  let g : E × ℝ → E := fun z ↦ logChart (z.1, c (γ z.2))
  have hg_cd : ContDiffOn ℝ (n + 1 : ℕ) g (U_E ×ˢ Set.Icc a' b') :=
    (hlog_smooth.of_le (WithTop.coe_le_coe.2 le_top)).comp
      ((contDiff_fst (n := (n + 1 : ℕ))).contDiffOn.prodMk
        (hcγ_cd.comp (contDiff_snd (n := (n + 1 : ℕ))).contDiffOn fun _ hz ↦ hz.2))
      fun z hz ↦ ⟨hz.1, hB_sub (hV₀_ball (γ z.2) (hγ_Vref z.2 hz.2).1)⟩
  obtain ⟨M_ξ, hMξ_nn, hMξ_le⟩ := uniform_slice_iteratedDerivWithin_bound Metric.isOpen_ball
    (isCompact_closedBall (c p₀) ρ₀) hB_sub ⟨c p₀, Metric.mem_closedBall_self hρ₀.le⟩ ha'b' hg_cd
  let h_lim : ℝ := min 1 ((r_lip / 4) / (rootEstimateConst n * M_ξ + 1))
  have hh_lim_pos : 0 < h_lim := lt_min zero_lt_one (div_pos (by positivity) (by
    have := mul_nonneg (rootEstimateConst_nonneg n) hMξ_nn; linarith))
  let C : ℝ := (L_exp : ℝ) * (rootEstimateConst n * M_ξ)
  refine ⟨V_ref, hVref_open, hp₀_Vref, a', b', h_lim, C,
    ⟨by dsimp only [a']; linarith, by dsimp only [b']; linarith⟩, hsub_ab, hγ_Vref, hh_lim_pos,
    mul_nonneg L_exp.coe_nonneg (mul_nonneg (rootEstimateConst_nonneg n) hMξ_nn),
    fun yRef hyRef t₀ h hh hh_le hsub t ht ↦ ?_⟩
  let Y : Fin (n + 1) → Grassmannian r m := fun i ↦ γ (t₀ + (i : ℝ) * h)
  let tNodes : Fin (n + 1) → ℝ := fun i ↦ t₀ + (i : ℝ) * h
  have hy_ball : c yRef ∈ Metric.closedBall (c p₀) ρ₀ := hV₀_ball yRef hyRef.1
  have hy_triv : yRef ∈ triv.baseSet := hy_triv_mem yRef hyRef.1
  let L_y : TangentSpace I_gr yRef ≃L[ℝ] E := triv.continuousLinearEquivAt ℝ yRef hy_triv
  let ξ_E : ℝ → E := fun s ↦ logChart (c yRef, c (γ s))
  let Δ_E : ℝ → E := fun s ↦
    ∑ j : Fin (n + 1), (Lagrange.basis Finset.univ tNodes j).eval s • logChart (c yRef, c (Y j))
  have hΔE_sub : ‖Δ_E t - ξ_E t‖ ≤ rootEstimateConst n * M_ξ * h ^ (n + 1) := by
    have hξE_cd : ContDiffOn ℝ (n + 1 : ℕ) ξ_E (Set.Icc a' b') :=
      hg_cd.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun _ hs ↦ ⟨hB_sub hy_ball, hs⟩
    have hMξ_ξ : ∀ s ∈ Set.Icc a' b',
        ‖iteratedDerivWithin (n + 1) ξ_E (Set.Icc a' b') s‖ ≤ M_ξ :=
      fun s hs ↦ hMξ_le (c yRef) hy_ball s hs
    exact lagrange_uniform_sub_norm_le ha'b' hMξ_nn hξE_cd hMξ_ξ hh hsub t ht
  have hξE_norm : ‖ξ_E t‖ < r_lip / 2 := by
    have hdist_prod : dist (c yRef, c (γ t)) (c p₀, c p₀) < δ₁ := by
      rw [Prod.dist_eq, max_lt_iff]
      exact ⟨(hVref_dist yRef hyRef).trans_le (min_le_right _ _),
        (hVref_dist (γ t) (hγ_Vref t (hsub ht))).trans_le (min_le_right _ _)⟩
    have h1 := hδ₁ hdist_prod
    rwa [hlog_self0, dist_zero_right] at h1
  have hΔE_norm : ‖Δ_E t‖ < r_lip := by
    have hΔ_diff_eps := hΔE_sub.trans (pow_mul_le_of_h_lim hh hh_le (min_le_left _ _)
      (min_le_right _ _) (mul_nonneg (rootEstimateConst_nonneg n) hMξ_nn))
    calc ‖Δ_E t‖ = ‖ξ_E t + (Δ_E t - ξ_E t)‖ := by rw [add_sub_cancel]
      _ ≤ ‖ξ_E t‖ + ‖Δ_E t - ξ_E t‖ := norm_add_le _ _
      _ < r_lip / 2 + r_lip / 4 := add_lt_add_of_lt_of_le hξE_norm hΔ_diff_eps
      _ < r_lip := by linarith
  have hy_lip : dist (c yRef) (c p₀) < r_lip :=
    (hVref_dist yRef hyRef).trans_le (min_le_left _ _)
  have hmem_ξ : (c yRef, ξ_E t) ∈ Metric.ball (c p₀, (0 : E)) r_lip := by
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, dist_zero_right]
    exact ⟨hy_lip, hξE_norm.trans (by linarith)⟩
  have hmem_Δ : (c yRef, Δ_E t) ∈ Metric.ball (c p₀, (0 : E)) r_lip := by
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, dist_zero_right]; exact ⟨hy_lip, hΔE_norm⟩
  have hL_Δ : L_y (tsiTangent yRef Y tNodes t) = Δ_E t := by
    rw [tsiTangent_def, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [L_y.map_smul]; congr 1
    have hj_mem : tNodes j ∈ Set.Icc a' b' := hsub ⟨le_add_of_nonneg_right
      (mul_nonneg (Nat.cast_nonneg _) hh.le), add_le_add_right
        (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_of_lt_succ j.isLt) hh.le) t₀⟩
    exact hlog_triv yRef hyRef.1 (Y j) (hγ_Vref _ hj_mem).1 hy_triv
  have hexp_γ : expChart (c yRef, ξ_E t) = γ t := by
    dsimp only [ξ_E]
    rw [← hlog_triv yRef hyRef.1 (γ t) (hγ_Vref t (hsub ht)).1 hy_triv,
      hexp_triv yRef hyRef.1 hy_triv]
    exact grassmannExp_grassmannLog_eq (forall_principalAnglesVec_lt_pi_div_two_of_dist_lt
      ((hdist_V₀ yRef hyRef.1 (γ t) (hγ_Vref t (hsub ht)).1).trans_le hr₁_pi))
  have hexp_tsi : expChart (c yRef, Δ_E t) = tsiInterp yRef Y tNodes t := by
    rw [← hL_Δ, hexp_triv yRef hyRef.1 hy_triv, tsiInterp_def]
  have hdist_est : dist (γ t) (tsiInterp yRef Y tNodes t) ≤ C * h ^ (n + 1) := by
    have hlip_le := hlip.dist_le_mul (c yRef, ξ_E t) hmem_ξ (c yRef, Δ_E t) hmem_Δ
    rw [hexp_γ, hexp_tsi, Prod.dist_eq, dist_self, dist_eq_norm, norm_sub_rev,
      max_eq_right (norm_nonneg _)] at hlip_le
    calc dist (γ t) (tsiInterp yRef Y tNodes t)
        ≤ (L_exp : ℝ) * ‖Δ_E t - ξ_E t‖ := hlip_le
      _ ≤ (L_exp : ℝ) * (rootEstimateConst n * M_ξ * h ^ (n + 1)) :=
          mul_le_mul_of_nonneg_left hΔE_sub L_exp.coe_nonneg
      _ = C * h ^ (n + 1) := by dsimp only [C]; ring
  exact ⟨hdist_est, (frobenius_proj_sub_le hdist_est).trans_eq (by ring)⟩

/-- **Local $(n + 1)$-st order accuracy of `TSI_n` around an interior point** with reference
point $\mathcal{Y}_{\mathrm{ref}} = \gamma(t_\ast)$. -/
theorem tsi_accuracy_around_point {r m n : ℕ} {γ : ℝ → Grassmannian r m} {a b t_star : ℝ}
    (ht_star : t_star ∈ Set.Ioo a b)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) (GrassmannModel r m) (n + 1 : ℕ) γ (Set.Icc a b)) :
    ∃ (a' b' h_lim C : ℝ), t_star ∈ Set.Ioo a' b' ∧ Set.Icc a' b' ⊆ Set.Icc a b ∧
      0 < h_lim ∧ 0 ≤ C ∧
      ∀ (t₀ h : ℝ), 0 < h → h ≤ h_lim →
        Set.Icc t₀ (t₀ + (n : ℝ) * h) ⊆ Set.Icc a' b' →
        let Y : Fin (n + 1) → Grassmannian r m := fun i ↦ γ (t₀ + (i : ℝ) * h)
        let tNodes : Fin (n + 1) → ℝ := fun i ↦ t₀ + (i : ℝ) * h
        ∀ t ∈ Set.Icc t₀ (t₀ + (n : ℝ) * h),
          dist (γ t) (tsiInterp (γ t_star) Y tNodes t) ≤ C * h ^ (n + 1) ∧
            ‖projMatrix (γ t) - projMatrix (tsiInterp (γ t_star) Y tNodes t)‖ ≤
              Real.sqrt 2 * C * h ^ (n + 1) := by
  obtain ⟨_V, _hVo, hp₀, a', b', h_lim, C, ht', hsub, _, hh, hC, hacc⟩ :=
    tsi_accuracy_uniform_ref_around_point ht_star hγ
  exact ⟨a', b', h_lim, C, ht', hsub, hh, hC, hacc (γ t_star) hp₀⟩

/-! ### 2. Projection-Matrix Interpolation (`PROJ_n`) -/

/-- Ambient Lagrange interpolation of orthogonal projector matrices:
$\widetilde{P}(t) = \sum_{j=0}^n L_j(t) P_j$ where $P_j = P(\mathcal{Y}_j)$. -/
def projMatrixLagrange {r m n : ℕ} (Y : Fin (n + 1) → Grassmannian r m)
    (tNodes : Fin (n + 1) → ℝ) (t : ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  ∑ j : Fin (n + 1), (Lagrange.basis Finset.univ tNodes j).eval t • projMatrix (Y j)

/-- Definitional expansion of `projMatrixLagrange`. -/
theorem projMatrixLagrange_def {r m n : ℕ} (Y : Fin (n + 1) → Grassmannian r m)
    (tNodes : Fin (n + 1) → ℝ) (t : ℝ) :
    projMatrixLagrange Y tNodes t =
      ∑ j : Fin (n + 1), (Lagrange.basis Finset.univ tNodes j).eval t • projMatrix (Y j) := by
  rfl

/-- Every Grassmannian orthogonal projector matrix is real symmetric (`IsHermitian`). -/
theorem isHermitian_projMatrix {r m : ℕ} (x : Grassmannian r m) :
    (projMatrix x).IsHermitian := by
  obtain ⟨Y, hY, rfl⟩ := exists_orthonormal_rep x
  rw [projMatrix_ofOrthonormalCols Y hY, Matrix.IsHermitian,
    Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul, Matrix.transpose_transpose]

/-- The ambient Lagrange interpolant $\widetilde{P}(t)$ of projector matrices is real symmetric
(`IsHermitian`). -/
theorem isHermitian_projMatrixLagrange {r m n : ℕ} (Y : Fin (n + 1) → Grassmannian r m)
    (tNodes : Fin (n + 1) → ℝ) (t : ℝ) :
    (projMatrixLagrange Y tNodes t).IsHermitian := by
  rw [projMatrixLagrange_def, Matrix.IsHermitian, Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.conjTranspose_smul, star_trivial, (isHermitian_projMatrix (Y j)).eq]

/-- Nodal evaluation of `projMatrixLagrange`: $\widetilde{P}(t_\ell) = P_{\mathcal{Y}_\ell}$
when the nodes are distinct. -/
theorem projMatrixLagrange_at_node {r m n : ℕ} (Y : Fin (n + 1) → Grassmannian r m)
    {tNodes : Fin (n + 1) → ℝ} (hInj : Function.Injective tNodes) (l : Fin (n + 1)) :
    projMatrixLagrange Y tNodes (tNodes l) = projMatrix (Y l) := by
  rw [projMatrixLagrange_def, Finset.sum_eq_single l]
  · rw [Lagrange.eval_basis_self hInj.injOn (Finset.mem_univ l), one_smul]
  · intro j _ hjl; rw [Lagrange.eval_basis_of_ne hjl (Finset.mem_univ l), zero_smul]
  · intro hl; exact (hl (Finset.mem_univ l)).elim

private lemma card_fin_filter_lt {r N : ℕ} (hrm : r ≤ N) :
    (Finset.univ.filter fun i : Fin N ↦ (i : ℕ) < r).card = r := by
  have heq : (Finset.univ.filter fun i : Fin N ↦ (i : ℕ) < r) =
      Finset.image (fun j : Fin r ↦ ⟨j.1, j.2.trans_le hrm⟩) Finset.univ := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Fin.ext_iff]
    exact ⟨fun hi ↦ ⟨⟨i.1, hi⟩, rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.2⟩
  rw [heq, Finset.card_image_of_injective _ fun a b h ↦ by simpa [Fin.ext_iff] using h,
    Finset.card_fin]

private lemma eigenvalues_cast {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {T : E →ₗ[ℝ] E} (hT : T.IsSymmetric)
    {n₁ n₂ : ℕ} (hn₁ : Module.finrank ℝ E = n₁) (hn₂ : Module.finrank ℝ E = n₂)
    (heq : n₁ = n₂) (j : Fin n₁) :
    hT.eigenvalues hn₁ j = hT.eigenvalues hn₂ (Fin.cast heq j) := by
  subst heq; rfl

private lemma symm_eigenvalues_eq_eigenvalues₀ {m : ℕ} {P : Matrix (Fin m) (Fin m) ℝ}
    (hP : P.IsHermitian) (j : Fin m) :
    (isSymmetric_toEuclideanLin_iff.mpr hP).eigenvalues finrank_euclideanSpace_fin j =
      hP.eigenvalues₀ (Fin.cast (Fintype.card_fin m).symm j) :=
  eigenvalues_cast _ finrank_euclideanSpace_fin finrank_euclideanSpace (Fintype.card_fin m).symm j

/-- Canonical $r$-dimensional subspace spanned by the leading $r$ eigenvectors (in decreasing
eigenvalue order) of a real symmetric $m \times m$ matrix $P$ ($r \le m$). -/
def leadingEigenvectorSubspace (r m : ℕ) (hrm : r ≤ m) (P : Matrix (Fin m) (Fin m) ℝ)
    (hP : P.IsHermitian) : Grassmannian r m :=
  ⟨((Matrix.isSymmetric_toEuclideanLin_iff.mpr hP).eigenvectorSpan
      finrank_euclideanSpace_fin {i : Fin m | (i : ℕ) < r}).map
      (WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).toLinearMap, by
    rw [(WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).finrank_map_eq,
      LinearMap.IsSymmetric.finrank_eigenvectorSpan]
    have hset : ({i : Fin m | (i : ℕ) < r} : Set (Fin m)) =
        ((Finset.univ.filter fun i : Fin m ↦ (i : ℕ) < r : Finset (Fin m)) : Set (Fin m)) := by
      ext i; simp
    rw [hset, Set.ncard_coe_finset, card_fin_filter_lt hrm]⟩

/-- The Euclidean subspace corresponding to `leadingEigenvectorSubspace r m hrm P hP` is the
canonical `eigenvectorSpan` of the first $r$ eigenvectors. -/
@[simp]
theorem toEuclidean_leadingEigenvectorSubspace (r m : ℕ) (hrm : r ≤ m)
    (P : Matrix (Fin m) (Fin m) ℝ) (hP : P.IsHermitian) :
    (leadingEigenvectorSubspace r m hrm P hP).toEuclidean =
      (Matrix.isSymmetric_toEuclideanLin_iff.mpr hP).eigenvectorSpan
        finrank_euclideanSpace_fin {i : Fin m | (i : ℕ) < r} := by
  ext v
  rw [TauCeti.finiteGrassmannian.mem_toEuclidean]
  change WithLp.ofLp v ∈ Submodule.map (WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).toLinearMap _ ↔ _
  rw [Submodule.mem_map_equiv]; rfl

/-- Congruence of `leadingEigenvectorSubspace` under equality of Hermitian matrices. -/
theorem leadingEigenvectorSubspace_congr {r m : ℕ} (hrm : r ≤ m)
    {P₁ P₂ : Matrix (Fin m) (Fin m) ℝ} (hP₁ : P₁.IsHermitian) (hP₂ : P₂.IsHermitian)
    (h : P₁ = P₂) :
    leadingEigenvectorSubspace r m hrm P₁ hP₁ = leadingEigenvectorSubspace r m hrm P₂ hP₂ := by
  subst h; rfl

/-- Exact sorted eigenvalues of an orthogonal projector matrix $P_{\mathcal{X}}$:
$\lambda_i(P_{\mathcal{X}}) = 1$ for $i < r$ and $0$ for $r \le i$. -/
theorem eigenvalues₀_projMatrix {r m : ℕ} (x : Grassmannian r m)
    (i : Fin (Fintype.card (Fin m))) :
    (isHermitian_projMatrix x).eigenvalues₀ i = if (i : ℕ) < r then 1 else 0 := by
  let P := projMatrix x; let hP := isHermitian_projMatrix x
  let hSymm := isSymmetric_toEuclideanLin_iff.mpr hP
  let μ : Fin (Fintype.card (Fin m)) → ℝ := hP.eigenvalues₀
  have hrc : r ≤ Fintype.card (Fin m) := by
    simpa [Fintype.card_fin] using TauCeti.finiteGrassmannian.nonempty_iff_le.1 ⟨x⟩
  obtain ⟨Y, hY, rfl⟩ := exists_orthonormal_rep x
  have hPP : P * P = P := by
    dsimp only [P]
    rw [projMatrix_ofOrthonormalCols Y hY, Matrix.mul_assoc, ← Matrix.mul_assoc Yᵀ Y, hY,
      Matrix.one_mul]
  have hμ_01 : ∀ k : Fin (Fintype.card (Fin m)), μ k = 0 ∨ μ k = 1 := fun k ↦ by
    let v := hSymm.eigenvectorBasis finrank_euclideanSpace k
    have hv_ne : v ≠ 0 := (hSymm.eigenvectorBasis finrank_euclideanSpace).orthonormal.ne_zero k
    have hv_eig : P.toEuclideanLin v = μ k • v :=
      hSymm.apply_eigenvectorBasis finrank_euclideanSpace k
    have hT_idem : P.toEuclideanLin (P.toEuclideanLin v) = P.toEuclideanLin v := by
      apply WithLp.ofLp_injective 2; change P *ᵥ (P *ᵥ v.ofLp) = P *ᵥ v.ofLp
      rw [Matrix.mulVec_mulVec, hPP]
    rw [hv_eig, map_smul, hv_eig, smul_smul] at hT_idem
    have hscal : μ k * (μ k - 1) = 0 := by
      have : (μ k * μ k - μ k) • v = 0 := by rw [sub_smul, hT_idem, sub_self]
      linarith [(smul_eq_zero.1 this).resolve_right hv_ne]
    rcases mul_eq_zero.1 hscal with h0 | h1 <;> [exact Or.inl h0; exact Or.inr (sub_eq_zero.1 h1)]
  have htrace : (∑ k : Fin (Fintype.card (Fin m)), μ k) = (r : ℝ) := by
    have htr_P : P.trace = (r : ℝ) := by
      dsimp only [P]
      rw [projMatrix_ofOrthonormalCols Y hY, Matrix.trace_mul_comm, hY, Matrix.trace_one,
        Fintype.card_fin]
    rw [← htr_P, hP.trace_eq_sum_eigenvalues]
    exact Fintype.sum_equiv (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin m))))
      μ hP.eigenvalues fun k ↦ (hP.eigenvalues_apply_equivOfCardEq k).symm
  let S : Finset (Fin (Fintype.card (Fin m))) := Finset.univ.filter fun k ↦ μ k = 1
  have hS_sum : (∑ k : Fin (Fintype.card (Fin m)), μ k) = (S.card : ℝ) := by
    calc (∑ k : Fin (Fintype.card (Fin m)), μ k)
        = ∑ k : Fin (Fintype.card (Fin m)), (if μ k = 1 then (1 : ℝ) else 0) :=
            Finset.sum_congr rfl fun k _ ↦ by rcases hμ_01 k with hk | hk <;> simp [hk]
      _ = (S.card : ℝ) := by simp [S]
  have hS_card : S.card = r := Nat.cast_injective (hS_sum.symm.trans htrace)
  have hS_sub : S ⊆ Finset.univ.filter fun k : Fin (Fintype.card (Fin m)) ↦ (k : ℕ) < r :=
    fun k hk ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]; by_contra hk_ge; push Not at hk_ge
      have hcard_le := Finset.card_le_card
        (show (Finset.univ.filter fun a : Fin (Fintype.card (Fin m)) ↦ a ≤ k) ⊆ S from
          fun a ha ↦ by
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
            have hge : 1 ≤ μ a := hk ▸ hP.eigenvalues₀_antitone (Finset.mem_filter.1 ha).2
            rcases hμ_01 a with h0 | h1 <;> [linarith; exact h1])
      have hset_eq : (Finset.univ.filter fun a : Fin (Fintype.card (Fin m)) ↦ a ≤ k) =
          Finset.univ.filter fun a : Fin (Fintype.card (Fin m)) ↦ (a : ℕ) < (k : ℕ) + 1 := by
        ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def]; omega
      rw [hset_eq, card_fin_filter_lt (Nat.succ_le_of_lt k.isLt)] at hcard_le; omega
  have hi_mem : μ i = 1 ↔ (i : ℕ) < r := by
    have hS_eq := Finset.eq_of_subset_of_card_le hS_sub (by rw [hS_card, card_fin_filter_lt hrc])
    simpa [S] using congrFun (congrArg Membership.mem hS_eq) i
  change μ i = if (i : ℕ) < r then 1 else 0
  rcases hμ_01 i with h0 | h1
  · have hnot : ¬((i : ℕ) < r) := fun h ↦ by linarith [hi_mem.mpr h]
    simp [h0, hnot]
  · simp [h1, hi_mem.mp h1]

/-- Exact recovery of a subspace from its orthogonal projector matrix:
`leadingEigenvectorSubspace r m hrm (projMatrix x) (isHermitian_projMatrix x) = x`. -/
@[simp]
theorem leadingEigenvectorSubspace_projMatrix {r m : ℕ} (hrm : r ≤ m) (x : Grassmannian r m) :
    leadingEigenvectorSubspace r m hrm (projMatrix x) (isHermitian_projMatrix x) = x := by
  apply TauCeti.finiteGrassmannian.toEuclidean_injective
  rw [toEuclidean_leadingEigenvectorSubspace]
  let P := projMatrix x; let hP := isHermitian_projMatrix x
  let hSymm := isSymmetric_toEuclideanLin_iff.mpr hP
  refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
  · intro v hv
    rw [LinearMap.IsSymmetric.mem_eigenvectorSpan_iff] at hv
    let b := (hSymm.eigenvectorBasis finrank_euclideanSpace_fin).toBasis
    rw [← b.sum_repr v]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    by_cases hi_supp : i ∈ (b.repr v).support
    · refine Submodule.smul_mem _ _ ?_
      have hi_lt : (i : ℕ) < r := hv (Finset.mem_coe.2 hi_supp)
      have h2 : hSymm.eigenvalues finrank_euclideanSpace_fin i = 1 := by
        rw [symm_eigenvalues_eq_eigenvalues₀ hP i, eigenvalues₀_projMatrix x _, Fin.val_cast]
        exact ite_eq_left_iff.mpr fun hnot ↦ (hnot hi_lt).elim
      have hv_eig : P.toEuclideanLin (b i) = b i := by
        have h1 := hSymm.apply_eigenvectorBasis finrank_euclideanSpace_fin i
        simp only [b, OrthonormalBasis.coe_toBasis, h2] at h1 ⊢; simpa using h1
      have hP_proj : P.toEuclideanLin (b i) = x.toEuclidean.starProjection (b i) := by
        have hclm : Matrix.toEuclideanCLM (𝕜 := ℝ) P =
            TauCeti.finiteGrassmannian.starProjectionMap x := by
          obtain ⟨Y, hY, hx_eq⟩ := exists_orthonormal_rep x
          dsimp only [P]
          rw [hx_eq, projMatrix_ofOrthonormalCols Y hY,
            TauCeti.finiteGrassmannian.starProjectionMap_ofOrthonormalCols Y hY,
            Matrix.conjTranspose_eq_transpose_of_trivial]
        change Matrix.toEuclideanCLM (𝕜 := ℝ) P (b i) = _
        rw [hclm, TauCeti.finiteGrassmannian.starProjectionMap_def]
      change b i ∈ x.toEuclidean; rw [← hv_eig, hP_proj]
      exact Submodule.starProjection_apply_mem _ _
    · rw [Finsupp.notMem_support_iff.1 hi_supp, zero_smul]; exact Submodule.zero_mem _
  · rw [← toEuclidean_leadingEigenvectorSubspace r m hrm P hP,
      TauCeti.finiteGrassmannian.finrank_toEuclidean,
      TauCeti.finiteGrassmannian.finrank_toEuclidean]

/-- Projection-matrix interpolation $\mathrm{PROJ}_n(\mathcal{Y}_0, \dots, \mathcal{Y}_n; t)$:
take the leading $r$-dimensional eigenspace of the Lagrange-interpolated projector
$\widetilde{P}(t) = \sum_{j=0}^n L_j(t) P_j$. -/
def projInterp {r m n : ℕ} (Y : Fin (n + 1) → Grassmannian r m) (tNodes : Fin (n + 1) → ℝ)
    (t : ℝ) : Grassmannian r m :=
  leadingEigenvectorSubspace r m (TauCeti.finiteGrassmannian.nonempty_iff_le.1 ⟨Y 0⟩)
    (projMatrixLagrange Y tNodes t) (isHermitian_projMatrixLagrange Y tNodes t)

/-- Definitional expansion of `projInterp`. -/
theorem projInterp_def {r m n : ℕ} (Y : Fin (n + 1) → Grassmannian r m)
    (tNodes : Fin (n + 1) → ℝ) (t : ℝ) :
    projInterp Y tNodes t =
      leadingEigenvectorSubspace r m (TauCeti.finiteGrassmannian.nonempty_iff_le.1 ⟨Y 0⟩)
        (projMatrixLagrange Y tNodes t) (isHermitian_projMatrixLagrange Y tNodes t) := by
  rfl

/-- Exact nodal interpolation for $\mathrm{PROJ}_n$: when the nodes are distinct,
$\mathrm{PROJ}_n(t_\ell) = \mathcal{Y}_\ell$. -/
theorem projInterp_interpolation {r m n : ℕ} (Y : Fin (n + 1) → Grassmannian r m)
    {tNodes : Fin (n + 1) → ℝ} (hInj : Function.Injective tNodes) (l : Fin (n + 1)) :
    projInterp Y tNodes (tNodes l) = Y l := by
  rw [projInterp_def]
  have hrm := TauCeti.finiteGrassmannian.nonempty_iff_le.1 ⟨Y 0⟩
  rw [leadingEigenvectorSubspace_congr hrm (isHermitian_projMatrixLagrange Y tNodes (tNodes l))
    (isHermitian_projMatrix (Y l)) (projMatrixLagrange_at_node Y hInj l)]
  exact leadingEigenvectorSubspace_projMatrix hrm (Y l)

/-- Orthonormal-frame form of `projMatrixLagrange`: if $\mathcal{Y}_j = \mathrm{span}(Y_j)$, then
$\widetilde{P}(t) = \sum_{j=0}^n L_j(t) Y_j Y_j^T$. -/
theorem projMatrixLagrange_ofOrthonormalCols {r m n : ℕ}
    (Y_rep : Fin (n + 1) → Matrix (Fin m) (Fin r) ℝ) (hY : ∀ j, (Y_rep j)ᵀ * Y_rep j = 1)
    (tNodes : Fin (n + 1) → ℝ) (t : ℝ) :
    projMatrixLagrange (fun j ↦ TauCeti.finiteGrassmannian.ofOrthonormalCols (Y_rep j) (hY j))
        tNodes t =
      ∑ j : Fin (n + 1), (Lagrange.basis Finset.univ tNodes j).eval t •
        (Y_rep j * (Y_rep j)ᵀ) := by
  rw [projMatrixLagrange_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [projMatrix_ofOrthonormalCols (Y_rep j) (hY j)]

/-- **Davis–Kahan projector-subspace stability bound**: for any target subspace
$\mathcal{X} \in \mathrm{Gr}(r, m)$ and any real symmetric perturbation $\widetilde{P}$ of
$P_{\mathcal{X}}$, the leading-$r$ eigenspace $\widehat{\mathcal{Y}} =
\mathrm{span}_r(\widetilde{P})$ satisfies
$\mathrm{chordalDist}(\mathcal{X}, \widehat{\mathcal{Y}}) \le
2 \|\widetilde{P} - P_{\mathcal{X}}\|_F$ and
$d_{\mathrm{Gr}}(\mathcal{X}, \widehat{\mathcal{Y}}) \le
\pi \|\widetilde{P} - P_{\mathcal{X}}\|_F$. -/
theorem projInterp_davisKahan {r m : ℕ} (x : Grassmannian r m) (hrm : r ≤ m)
    (Ptilde : Matrix (Fin m) (Fin m) ℝ) (hPtilde : Ptilde.IsHermitian) :
    let y := leadingEigenvectorSubspace r m hrm Ptilde hPtilde
    TauCeti.finiteGrassmannian.chordalDist x y ≤ 2 * ‖Ptilde - projMatrix x‖ ∧
      dist x y ≤ Real.pi * ‖Ptilde - projMatrix x‖ := by
  intro y
  have hchord : TauCeti.finiteGrassmannian.chordalDist x y ≤ 2 * ‖Ptilde - projMatrix x‖ := by
    by_cases hr0 : r = 0
    · subst hr0; rw [Subsingleton.elim x y, TauCeti.finiteGrassmannian.chordalDist_self]; positivity
    · by_cases hrm_eq : r = m
      · subst hrm_eq
        rw [Subsingleton.elim x y, TauCeti.finiteGrassmannian.chordalDist_self]; positivity
      · let P := projMatrix x; let hP := isHermitian_projMatrix x
        let hA := isSymmetric_toEuclideanLin_iff.mpr hP
        let hB := isSymmetric_toEuclideanLin_iff.mpr hPtilde
        let s : Finset (Fin m) := Finset.univ.filter fun i : Fin m ↦ (i : ℕ) < r
        have hs_set : (s : Set (Fin m)) = {i : Fin m | (i : ℕ) < r} := by ext i; simp [s]
        have hx_euc : x.toEuclidean =
            hA.eigenvectorSpan finrank_euclideanSpace_fin (s : Set (Fin m)) := by
          calc x.toEuclidean = (leadingEigenvectorSubspace r m hrm P hP).toEuclidean :=
                congrArg TauCeti.finiteGrassmannian.toEuclidean
                  (leadingEigenvectorSubspace_projMatrix hrm x).symm
            _ = hA.eigenvectorSpan finrank_euclideanSpace_fin (s : Set (Fin m)) := by
                rw [toEuclidean_leadingEigenvectorSubspace, hs_set]
        have hy_euc : y.toEuclidean =
            hB.eigenvectorSpan finrank_euclideanSpace_fin (s : Set (Fin m)) := by
          dsimp only [y]; rw [toEuclidean_leadingEigenvectorSubspace, hs_set]
        have hgap : ∀ j ∈ s, ∀ k ∉ s,
            (1 : ℝ) ≤ |hA.eigenvalues finrank_euclideanSpace_fin j -
              hA.eigenvalues finrank_euclideanSpace_fin k| := fun j hj k hk ↦ by
          simp only [s, Finset.mem_filter, Finset.mem_univ, true_and] at hj hk
          rw [symm_eigenvalues_eq_eigenvalues₀ hP j, symm_eigenvalues_eq_eigenvalues₀ hP k,
            eigenvalues₀_projMatrix x _, eigenvalues₀_projMatrix x _, Fin.val_cast, Fin.val_cast,
            ite_eq_left_iff.mpr (fun h ↦ (h hj).elim),
            ite_eq_right_iff.mpr (fun h ↦ (hk h).elim), sub_zero, abs_one]
        have hdk := LinearMap.IsSymmetric.sinThetaFrobenius_eigenvectorSpan_le
          hA hB finrank_euclideanSpace_fin s zero_lt_one hgap
        rw [TauCeti.finiteGrassmannian.chordalDist_def, hx_euc, hy_euc]
        refine hdk.trans ?_
        rw [div_one]
        refine mul_le_mul_of_nonneg_left ((min_le_right _ _).trans_eq ?_) (by norm_num)
        rw [← map_sub Matrix.toEuclideanLin Ptilde P,
          ← Matrix.frobenius_norm_eq_tauCeti_frobenius (Ptilde - P)]
  refine ⟨hchord, ?_⟩
  calc dist x y ≤ (Real.pi / 2) * TauCeti.finiteGrassmannian.chordalDist x y :=
        dist_le_pi_div_two_mul_chordalDist x y
    _ ≤ (Real.pi / 2) * (2 * ‖Ptilde - projMatrix x‖) :=
        mul_le_mul_of_nonneg_left hchord (by positivity)
    _ = Real.pi * ‖Ptilde - projMatrix x‖ := by ring

/-- **Weyl spectral-gap stability** for $\widetilde{P}$ near $P_{\mathcal{X}}$ when
$0 < r < m$ and $\|\widetilde{P} - P_{\mathcal{X}}\|_F < 1 / 2$: the top $r$ eigenvalues stay
strictly above $1 / 2$, the remaining $m - r$ eigenvalues stay strictly below $1 / 2$, and the
spectral gap satisfies $\lambda_{r-1}(\widetilde{P}) - \lambda_r(\widetilde{P}) \ge
1 - 2 \|\widetilde{P} - P_{\mathcal{X}}\|_F > 0$. -/
theorem projInterp_spectralGap_of_norm_sub_lt {r m : ℕ} (hr : 0 < r) (hrm : r < m)
    (x : Grassmannian r m) (Ptilde : Matrix (Fin m) (Fin m) ℝ) (hPtilde : Ptilde.IsHermitian)
    (hsmall : ‖Ptilde - projMatrix x‖ < 1 / 2) :
    (∀ i : Fin (Fintype.card (Fin m)), (i : ℕ) < r → 1 / 2 < hPtilde.eigenvalues₀ i) ∧
    (∀ k : Fin (Fintype.card (Fin m)), r ≤ (k : ℕ) → hPtilde.eigenvalues₀ k < 1 / 2) ∧
    0 < 1 - 2 * ‖Ptilde - projMatrix x‖ ∧
    1 - 2 * ‖Ptilde - projMatrix x‖ ≤
      hPtilde.eigenvalues₀ ⟨r - 1, by rw [Fintype.card_fin]; omega⟩ -
        hPtilde.eigenvalues₀ ⟨r, by rw [Fintype.card_fin]; omega⟩ := by
  let P := projMatrix x; let hP := isHermitian_projMatrix x
  have hop_le : ∀ k : Fin (Fintype.card (Fin m)),
      |hP.eigenvalues₀ k - hPtilde.eigenvalues₀ k| ≤ ‖Ptilde - P‖ := fun k ↦ by
    have hrev : @Norm.norm (Matrix (Fin m) (Fin m) ℝ) instL2OpNormedAddCommGroup.toNorm
        (P - Ptilde) =
        @Norm.norm (Matrix (Fin m) (Fin m) ℝ) instL2OpNormedAddCommGroup.toNorm
        (Ptilde - P) :=
      @norm_sub_rev _ (instL2OpNormedAddCommGroup (m := Fin m) (n := Fin m)
        (𝕜 := ℝ)).toSeminormedAddCommGroup.toSeminormedAddGroup P Ptilde
    exact (hP.abs_eigenvalues₀_sub_le_norm hPtilde k).trans
      (hrev ▸ Matrix.l2_opNorm_le_frobeniusNorm (Ptilde - P))
  have htop : ∀ i : Fin (Fintype.card (Fin m)), (i : ℕ) < r →
      1 - ‖Ptilde - P‖ ≤ hPtilde.eigenvalues₀ i := fun i hi ↦ by
    have hweyl := (abs_le.1 (hop_le i)).2
    have hi1 : hP.eigenvalues₀ i = 1 := by simpa [P, hP, hi] using eigenvalues₀_projMatrix x i
    rw [hi1] at hweyl; linarith
  have hbot : ∀ k : Fin (Fintype.card (Fin m)), r ≤ (k : ℕ) →
      hPtilde.eigenvalues₀ k ≤ ‖Ptilde - P‖ := fun k hk ↦ by
    have hweyl := (abs_le.1 (hop_le k)).1
    have hk0 : hP.eigenvalues₀ k = 0 := by
      have hk_not : ¬((k : ℕ) < r) := not_lt.2 hk
      simpa [P, hP, hk_not] using eigenvalues₀_projMatrix x k
    rw [hk0] at hweyl; linarith
  refine ⟨fun i hi ↦ by linarith [htop i hi], fun k hk ↦ by linarith [hbot k hk],
    by linarith, ?_⟩
  have h1 := htop ⟨r - 1, by rw [Fintype.card_fin]; omega⟩ (Nat.sub_lt hr Nat.zero_lt_one)
  have h2 := hbot ⟨r, by rw [Fintype.card_fin]; omega⟩ le_rfl
  linarith

private lemma contDiffOn_projMatrix_comp {r m n : ℕ} {γ : ℝ → Grassmannian r m} {a b : ℝ}
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) (GrassmannModel r m) (n + 1 : ℕ) γ (Set.Icc a b)) :
    ContDiffOn ℝ (n + 1 : ℕ) (fun t ↦ projMatrix (γ t)) (Set.Icc a b) := by
  let clm : EuclideanSpace ℝ (Fin (m * m)) →L[ℝ] Matrix (Fin m) (Fin m) ℝ :=
    Real.sqrt 2 • (matModelCLE m m).symm.toContinuousLinearMap
  have hcomp_cd : ContDiffOn ℝ (n + 1 : ℕ) (fun t ↦ scaledProjectorVec r m (γ t)) (Set.Icc a b) :=
    contMDiffOn_iff_contDiffOn.1
      (((contMDiff_scaledProjectorVec r m).of_le (WithTop.coe_le_coe.2 le_top)).comp_contMDiffOn hγ)
  have heq : (fun t ↦ clm (scaledProjectorVec r m (γ t))) = fun t ↦ projMatrix (γ t) := by
    funext t
    change Real.sqrt 2 • (matModelCLE m m).symm
      ((1 / Real.sqrt 2 : ℝ) • matModelCLE m m (projMatrix (γ t))) = projMatrix (γ t)
    rw [ContinuousLinearEquiv.map_smul, ContinuousLinearEquiv.symm_apply_apply, smul_smul]
    have hs : Real.sqrt 2 ≠ 0 := by positivity
    rw [show Real.sqrt 2 * (1 / Real.sqrt 2) = 1 by field_simp [hs], one_smul]
  rw [← heq]; exact (clm.contDiff (n := (n + 1 : ℕ))).comp_contDiffOn hcomp_cd

/-- **Uniform $(n + 1)$-st order accuracy of `PROJ_n`**: for any $C^{n+1}$ curve
$\gamma : [a, b] \to \mathrm{Gr}(r, m)$, there exists $C \ge 0$ such that on every uniform
stencil $[t_0, t_0 + n h] \subseteq [a, b]$ ($h > 0$) and every $t \in [t_0, t_0 + n h]$,
1. $\|\widetilde{P}(t) - P_{\gamma(t)}\|_F \le C h^{n+1}$,
2. $d_{\mathrm{Gr}}(\gamma(t), \mathrm{PROJ}_n(t)) \le \pi C h^{n+1}$,
3. $\|P_{\gamma(t)} - P_{\mathrm{PROJ}_n(t)}\|_F \le \sqrt{2}\,\pi C h^{n+1}$. -/
theorem projInterp_accuracy {r m n : ℕ} {γ : ℝ → Grassmannian r m} {a b : ℝ}
    (hab : a < b) (hγ : ContMDiffOn 𝓘(ℝ, ℝ) (GrassmannModel r m) (n + 1 : ℕ) γ (Set.Icc a b)) :
    ∃ C ≥ 0, ∀ (t₀ h : ℝ), 0 < h →
      Set.Icc t₀ (t₀ + (n : ℝ) * h) ⊆ Set.Icc a b →
      let Y : Fin (n + 1) → Grassmannian r m := fun i ↦ γ (t₀ + (i : ℝ) * h)
      let tNodes : Fin (n + 1) → ℝ := fun i ↦ t₀ + (i : ℝ) * h
      ∀ t ∈ Set.Icc t₀ (t₀ + (n : ℝ) * h),
        ‖projMatrixLagrange Y tNodes t - projMatrix (γ t)‖ ≤ C * h ^ (n + 1) ∧
        dist (γ t) (projInterp Y tNodes t) ≤ (Real.pi * C) * h ^ (n + 1) ∧
        ‖projMatrix (γ t) - projMatrix (projInterp Y tNodes t)‖ ≤
          (Real.sqrt 2 * Real.pi * C) * h ^ (n + 1) := by
  let P_γ : ℝ → Matrix (Fin m) (Fin m) ℝ := fun t ↦ projMatrix (γ t)
  have hP_cd : ContDiffOn ℝ (n + 1 : ℕ) P_γ (Set.Icc a b) := contDiffOn_projMatrix_comp hγ
  obtain ⟨t_max, _, ht_max⟩ := isCompact_Icc.exists_isMaxOn ⟨a, le_rfl, hab.le⟩
    (hP_cd.continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Icc hab)).norm
  let M_P : ℝ := max ‖iteratedDerivWithin (n + 1) P_γ (Set.Icc a b) t_max‖ 0
  have hMP_nn : 0 ≤ M_P := le_max_right _ _
  let C : ℝ := rootEstimateConst n * M_P
  refine ⟨C, mul_nonneg (rootEstimateConst_nonneg n) hMP_nn, fun t₀ h hh hsub t ht ↦ ?_⟩
  let Y : Fin (n + 1) → Grassmannian r m := fun i ↦ γ (t₀ + (i : ℝ) * h)
  let tNodes : Fin (n + 1) → ℝ := fun i ↦ t₀ + (i : ℝ) * h
  have h_mat : ‖projMatrixLagrange Y tNodes t - projMatrix (γ t)‖ ≤ C * h ^ (n + 1) := by
    simpa only [projMatrixLagrange_def, P_γ, C] using
      lagrange_uniform_sub_norm_le hab hMP_nn hP_cd
        (fun s hs ↦ (ht_max hs).trans (le_max_left _ _)) hh hsub t ht
  have hrm := TauCeti.finiteGrassmannian.nonempty_iff_le.1 ⟨Y 0⟩
  have h_dist : dist (γ t) (projInterp Y tNodes t) ≤ (Real.pi * C) * h ^ (n + 1) :=
    ((projInterp_davisKahan (γ t) hrm (projMatrixLagrange Y tNodes t)
      (isHermitian_projMatrixLagrange Y tNodes t)).2.trans
      (mul_le_mul_of_nonneg_left h_mat Real.pi_pos.le)).trans_eq (by ring)
  exact ⟨h_mat, h_dist, (frobenius_proj_sub_le h_dist).trans_eq (by ring)⟩

/-- **Spectral-gap version of `projInterp_accuracy`**: when $0 < r < m$, choosing $h_{\lim} > 0$
sufficiently small additionally guarantees a strict uniform spectral gap separating the top $r$
eigenvalues ($> 1/2$) from the bottom $m - r$ eigenvalues ($< 1/2$) of $\widetilde{P}(t)$. -/
theorem projInterp_accuracy_spectralGap {r m n : ℕ} (hr : 0 < r) (hrm : r < m)
    {γ : ℝ → Grassmannian r m} {a b : ℝ} (hab : a < b)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) (GrassmannModel r m) (n + 1 : ℕ) γ (Set.Icc a b)) :
    ∃ h_lim > 0, ∃ C ≥ 0, ∀ (t₀ h : ℝ), 0 < h → h ≤ h_lim →
      Set.Icc t₀ (t₀ + (n : ℝ) * h) ⊆ Set.Icc a b →
      let Y : Fin (n + 1) → Grassmannian r m := fun i ↦ γ (t₀ + (i : ℝ) * h)
      let tNodes : Fin (n + 1) → ℝ := fun i ↦ t₀ + (i : ℝ) * h
      ∀ t ∈ Set.Icc t₀ (t₀ + (n : ℝ) * h),
        let Ptilde := projMatrixLagrange Y tNodes t
        let hPtilde := isHermitian_projMatrixLagrange Y tNodes t
        ‖Ptilde - projMatrix (γ t)‖ ≤ C * h ^ (n + 1) ∧
        dist (γ t) (projInterp Y tNodes t) ≤ (Real.pi * C) * h ^ (n + 1) ∧
        (∀ i : Fin (Fintype.card (Fin m)), (i : ℕ) < r → 1 / 2 < hPtilde.eigenvalues₀ i) ∧
        (∀ k : Fin (Fintype.card (Fin m)), r ≤ (k : ℕ) → hPtilde.eigenvalues₀ k < 1 / 2) ∧
        0 < 1 - 2 * C * h ^ (n + 1) ∧
        1 - 2 * C * h ^ (n + 1) ≤
          hPtilde.eigenvalues₀ ⟨r - 1, by rw [Fintype.card_fin]; omega⟩ -
            hPtilde.eigenvalues₀ ⟨r, by rw [Fintype.card_fin]; omega⟩ := by
  obtain ⟨C, hC_nn, hacc⟩ := projInterp_accuracy hab hγ
  let h_lim : ℝ := min 1 ((1 / 4 : ℝ) / (C + 1))
  refine ⟨h_lim, lt_min zero_lt_one (div_pos (by norm_num) (by linarith)), C, hC_nn,
    fun t₀ h hh hh_le hsub t ht ↦ ?_⟩
  let Y : Fin (n + 1) → Grassmannian r m := fun i ↦ γ (t₀ + (i : ℝ) * h)
  let tNodes : Fin (n + 1) → ℝ := fun i ↦ t₀ + (i : ℝ) * h
  obtain ⟨h_mat, h_dist, _⟩ := hacc t₀ h hh hsub t ht
  have hCh_lt : C * h ^ (n + 1) < 1 / 2 :=
    (pow_mul_le_of_h_lim hh hh_le (min_le_left _ _) (min_le_right _ _) hC_nn).trans_lt
      (by norm_num)
  obtain ⟨h_top, h_bot, _, h_gap⟩ := projInterp_spectralGap_of_norm_sub_lt hr hrm (γ t)
    (projMatrixLagrange Y tNodes t) (isHermitian_projMatrixLagrange Y tNodes t)
    (h_mat.trans_lt hCh_lt)
  refine ⟨h_mat, h_dist, h_top, h_bot, by linarith, ?_⟩
  calc 1 - 2 * C * h ^ (n + 1)
      ≤ 1 - 2 * ‖projMatrixLagrange Y tNodes t - projMatrix (γ t)‖ := by linarith
    _ ≤ _ := h_gap

/-! ### 3. Three-Method Local Comparison and Normal-Coordinate Consistency -/

/-- **Local consistency and comparison of $\mathrm{GIDER}_n$, $\mathrm{TSI}_n$, and
$\mathrm{PROJ}_n$**: around any interior point $t_\ast \in (a, b)$ of a $C^{n+1}$ Grassmannian
curve $\gamma$, there exist an open reference neighborhood $V_{\mathrm{ref}} \ni \gamma(t_\ast)$,
a subinterval $[a', b'] \subseteq [a, b]$ with $t_\ast \in (a', b')$ and $\gamma([a', b'])
\subseteq V_{\mathrm{ref}}$, a step threshold $h_{\lim} > 0$, and a constant $C \ge 0$ such that
on every uniform stencil $[t_0, t_0 + n h] \subseteq [a', b']$ with $0 < h \le h_{\lim}$ and for
any reference points $\mathcal{Y}_{\mathrm{ref}}, \mathcal{Y}_{\mathrm{ref}, 1},
\mathcal{Y}_{\mathrm{ref}, 2} \in V_{\mathrm{ref}}$:
1. All three interpolants $\mathrm{GIDER}_n$, $\mathrm{TSI}_n$, and $\mathrm{PROJ}_n$ achieve
   $O(h^{n+1})$ geodesic and projector-Frobenius accuracy.
2. All pairwise geodesic distances between $\mathrm{GIDER}_n$, $\mathrm{TSI}_n$, and
   $\mathrm{PROJ}_n$ are bounded by $2 C h^{n+1}$.
3. Reference-point changes for $\mathrm{TSI}_n$ inside $V_{\mathrm{ref}}$ induce at most a
   $2 C h^{n+1}$ discrepancy. -/
theorem three_methods_local_comparison {r m n : ℕ} {γ : ℝ → Grassmannian r m}
    {a b t_star : ℝ} (ht_star : t_star ∈ Set.Ioo a b)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) (GrassmannModel r m) (n + 1 : ℕ) γ (Set.Icc a b)) :
    ∃ (V_ref : Set (Grassmannian r m)), IsOpen V_ref ∧ γ t_star ∈ V_ref ∧
      ∃ (a' b' h_lim C : ℝ), t_star ∈ Set.Ioo a' b' ∧ Set.Icc a' b' ⊆ Set.Icc a b ∧
        (∀ t ∈ Set.Icc a' b', γ t ∈ V_ref) ∧ 0 < h_lim ∧ 0 ≤ C ∧
        ∀ (t₀ h : ℝ), 0 < h → h ≤ h_lim →
          Set.Icc t₀ (t₀ + (n : ℝ) * h) ⊆ Set.Icc a' b' →
          let Y : Fin (n + 1) → Grassmannian r m := fun i ↦ γ (t₀ + (i : ℝ) * h)
          let tNodes : Fin (n + 1) → ℝ := fun i ↦ t₀ + (i : ℝ) * h
          ∀ t ∈ Set.Icc t₀ (t₀ + (n : ℝ) * h),
            dist (γ t) (gider Y tNodes t) ≤ C * h ^ (n + 1) ∧
            dist (γ t) (projInterp Y tNodes t) ≤ C * h ^ (n + 1) ∧
            ‖projMatrix (γ t) - projMatrix (gider Y tNodes t)‖ ≤
              Real.sqrt 2 * C * h ^ (n + 1) ∧
            ‖projMatrix (γ t) - projMatrix (projInterp Y tNodes t)‖ ≤
              Real.sqrt 2 * C * h ^ (n + 1) ∧
            dist (gider Y tNodes t) (projInterp Y tNodes t) ≤ 2 * C * h ^ (n + 1) ∧
            (∀ yRef ∈ V_ref,
              dist (γ t) (tsiInterp yRef Y tNodes t) ≤ C * h ^ (n + 1) ∧
              ‖projMatrix (γ t) - projMatrix (tsiInterp yRef Y tNodes t)‖ ≤
                Real.sqrt 2 * C * h ^ (n + 1) ∧
              dist (gider Y tNodes t) (tsiInterp yRef Y tNodes t) ≤ 2 * C * h ^ (n + 1) ∧
              dist (tsiInterp yRef Y tNodes t) (projInterp Y tNodes t) ≤ 2 * C * h ^ (n + 1)) ∧
            (∀ yRef₁ ∈ V_ref, ∀ yRef₂ ∈ V_ref,
              dist (tsiInterp yRef₁ Y tNodes t) (tsiInterp yRef₂ Y tNodes t) ≤
                2 * C * h ^ (n + 1)) := by
  obtain ⟨a₁, b₁, h₁, C₁, ht₁, hsub₁, hh₁, hC₁_nn, hgid⟩ :=
    gider_accuracy_around_point ht_star hγ
  obtain ⟨V_ref, hV_open, hp₀_V, a₂, b₂, h₂, C₂, ht₂, hsub₂, hγ_V₂, hh₂, _hC₂_nn, htsi⟩ :=
    tsi_accuracy_uniform_ref_around_point ht_star hγ
  obtain ⟨C₃, _, hproj⟩ := projInterp_accuracy (ht_star.1.trans ht_star.2) hγ
  let a' : ℝ := max a₁ a₂; let b' : ℝ := min b₁ b₂
  have hsub_a₁b₁ : Set.Icc a' b' ⊆ Set.Icc a₁ b₁ :=
    Set.Icc_subset_Icc (le_max_left _ _) (min_le_left _ _)
  have hsub_a₂b₂ : Set.Icc a' b' ⊆ Set.Icc a₂ b₂ :=
    Set.Icc_subset_Icc (le_max_right _ _) (min_le_right _ _)
  have hsub_ab : Set.Icc a' b' ⊆ Set.Icc a b := hsub_a₁b₁.trans hsub₁
  let C : ℝ := max C₁ (max C₂ (Real.pi * C₃))
  refine ⟨V_ref, hV_open, hp₀_V, a', b', min h₁ h₂, C,
    ⟨max_lt ht₁.1 ht₂.1, lt_min ht₁.2 ht₂.2⟩, hsub_ab, fun t ht ↦ hγ_V₂ t (hsub_a₂b₂ ht),
    lt_min hh₁ hh₂, le_max_of_le_left hC₁_nn, fun t₀ h hh hh_le hsub t ht ↦ ?_⟩
  let Y : Fin (n + 1) → Grassmannian r m := fun i ↦ γ (t₀ + (i : ℝ) * h)
  let tNodes : Fin (n + 1) → ℝ := fun i ↦ t₀ + (i : ℝ) * h
  have hh_pow_nn : 0 ≤ h ^ (n + 1) := pow_nonneg hh.le _
  have h_gid : dist (γ t) (gider Y tNodes t) ≤ C * h ^ (n + 1) :=
    (hgid t₀ h hh (hh_le.trans (min_le_left _ _)) (hsub.trans hsub_a₁b₁) t ht).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hh_pow_nn)
  have h_proj : dist (γ t) (projInterp Y tNodes t) ≤ C * h ^ (n + 1) :=
    (hproj t₀ h hh (hsub.trans hsub_ab) t ht).2.1.trans
      (mul_le_mul_of_nonneg_right (le_max_of_le_right (le_max_right _ _)) hh_pow_nn)
  have h_tsi : ∀ yRef ∈ V_ref, dist (γ t) (tsiInterp yRef Y tNodes t) ≤ C * h ^ (n + 1) :=
    fun yRef hyRef ↦ (htsi yRef hyRef t₀ h hh (hh_le.trans (min_le_right _ _))
      (hsub.trans hsub_a₂b₂) t ht).1.trans
      (mul_le_mul_of_nonneg_right (le_max_of_le_right (le_max_left _ _)) hh_pow_nn)
  have hpair : ∀ x y : Grassmannian r m,
      dist (γ t) x ≤ C * h ^ (n + 1) → dist (γ t) y ≤ C * h ^ (n + 1) →
      dist x y ≤ 2 * C * h ^ (n + 1) := fun x y hx hy ↦ by
    calc dist x y ≤ dist (γ t) x + dist (γ t) y := by
          rw [dist_comm (γ t) x]; exact dist_triangle _ _ _
      _ ≤ C * h ^ (n + 1) + C * h ^ (n + 1) := add_le_add hx hy
      _ = 2 * C * h ^ (n + 1) := by ring
  refine ⟨h_gid, h_proj, (frobenius_proj_sub_le h_gid).trans_eq (by ring),
    (frobenius_proj_sub_le h_proj).trans_eq (by ring), hpair _ _ h_gid h_proj,
    fun yRef hyRef ↦ ?_, fun yRef₁ hyRef₁ yRef₂ hyRef₂ ↦
      hpair _ _ (h_tsi yRef₁ hyRef₁) (h_tsi yRef₂ hyRef₂)⟩
  have ht_ref := h_tsi yRef hyRef
  exact ⟨ht_ref, (frobenius_proj_sub_le ht_ref).trans_eq (by ring),
    hpair _ _ h_gid ht_ref, hpair _ _ ht_ref h_proj⟩

/-- Exact tangent-space evaluation of $\mathrm{TSI}_1$ on nodes $[0, 1]$ for
$\mathcal{Y}_0 = \mathrm{Exp}_q(u)$, $\mathcal{Y}_1 = \mathrm{Exp}_q(v)$ inside the open
normal ball of radius $\pi / 2$ around $q$: $\Delta(\tau) = (1 - \tau) u + \tau v$. -/
theorem tsiTangent_two_eq {r m : ℕ} (q : Grassmannian r m)
    {u v : TangentSpace (GrassmannModel r m) q} (hu : ‖u‖ < Real.pi / 2)
    (hv : ‖v‖ < Real.pi / 2) (τ : ℝ) :
    tsiTangent q ![grassmannExp q u, grassmannExp q v] ![0, 1] τ = (1 - τ) • u + τ • v := by
  have hu_log : grassmannLog q (grassmannExp q u) = u := by
    rw [grassmannExp_eq_riemannianExp]; exact grassmannLog_riemannianExp_of_norm_lt hu
  have hv_log : grassmannLog q (grassmannExp q v) = v := by
    rw [grassmannExp_eq_riemannianExp]; exact grassmannLog_riemannianExp_of_norm_lt hv
  have hL0 : (Lagrange.basis Finset.univ (![0, 1] : Fin 2 → ℝ) 0).eval τ = 1 - τ := by
    rw [Lagrange.basis, show (Finset.univ : Finset (Fin 2)).erase 0 = {1} by decide,
      Finset.prod_singleton, Lagrange.basisDivisor]
    simp [zero_sub]
  have hL1 : (Lagrange.basis Finset.univ (![0, 1] : Fin 2 → ℝ) 1).eval τ = τ := by
    rw [Lagrange.basis, show (Finset.univ : Finset (Fin 2)).erase 1 = {0} by decide,
      Finset.prod_singleton, Lagrange.basisDivisor]
    simp [sub_zero]
  rw [tsiTangent_def, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hu_log, hv_log, hL0, hL1]

/-- **Quadratic normal-coordinate discrepancy between `GLERP` and `TSI_1`**:
around any basepoint $q \in \mathrm{Gr}(r, m)$ and bounded parameter range $\tau \in [-M, M]$
($M \ge 0$), there exist a radius $\rho_q > 0$ and constants $C_{\mathrm{coord}},
C_{\mathrm{dist}} \ge 0$ such that for all $u, v \in B(0, \rho_q) \subseteq
T_q\mathrm{Gr}(r, m)$ and $\tau \in [-M, M]$,
1. $\bigl\|\mathrm{Log}_q\bigl(\mathrm{GLERP}(\mathrm{Exp}_q u, \mathrm{Exp}_q v; \tau)\bigr)
   - \Delta_{\mathrm{TSI}}(\tau)\bigr\| \le C_{\mathrm{coord}} \|u - v\|^2 \le
   C_{\mathrm{coord}} (\|u\| + \|v\|)^2$,
2. $d_{\mathrm{Gr}}\bigl(\mathrm{GLERP}(\mathrm{Exp}_q u, \mathrm{Exp}_q v; \tau),
   \mathrm{TSI}_1(q; \mathrm{Exp}_q u, \mathrm{Exp}_q v; \tau)\bigr) \le
   C_{\mathrm{dist}} \|u - v\|^2 \le C_{\mathrm{dist}} (\|u\| + \|v\|)^2$. -/
theorem glerp_vs_tsi_normal_coord_quadratic_diff {r m : ℕ} (q : Grassmannian r m)
    (M : ℝ) (hM : 0 ≤ M) :
    ∃ ρ_q > 0, ρ_q ≤ Real.pi / 2 ∧ ∃ C_coord ≥ 0, ∃ C_dist ≥ 0,
      ∀ u ∈ Metric.ball (0 : TangentSpace (GrassmannModel r m) q) ρ_q,
        ∀ v ∈ Metric.ball (0 : TangentSpace (GrassmannModel r m) q) ρ_q,
          ∀ τ ∈ Set.Icc (-M) M,
            let Y : Fin 2 → Grassmannian r m := ![grassmannExp q u, grassmannExp q v]
            let tNodes : Fin 2 → ℝ := ![0, 1]
            let diff_tan := grassmannLog q (glerp (grassmannExp q u) (grassmannExp q v) τ) -
              tsiTangent q Y tNodes τ
            ‖diff_tan‖ ≤ C_coord * ‖u - v‖ ^ 2 ∧
            ‖diff_tan‖ ≤ C_coord * (‖u‖ + ‖v‖) ^ 2 ∧
            dist (glerp (grassmannExp q u) (grassmannExp q v) τ) (tsiInterp q Y tNodes τ) ≤
              C_dist * ‖u - v‖ ^ 2 ∧
            dist (glerp (grassmannExp q u) (grassmannExp q v) τ) (tsiInterp q Y tNodes τ) ≤
              C_dist * (‖u‖ + ‖v‖) ^ 2 := by
  let I_gr := GrassmannModel r m; let M_gr := Grassmannian r m; let E := GrassmannModelSpace r m
  obtain ⟨ρ₀, hρ₀_pos, hρ₀_pi, C_coord, hC_coord_nn, hexp⟩ :=
    glerp_normal_coord_expansion q M hM
  have : IsContinuousRiemannianBundle E (fun x : M_gr ↦ TangentSpace I_gr x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I_gr) (n := ∞)
  have hexp_at : ContMDiffAt 𝓘(ℝ, TangentSpace I_gr q) I_gr 1 (grassmannExp q) 0 := by
    have h1 := (TauCeti.Manifold.contMDiffOn_riemannianExp (I := I_gr) (M := M_gr) q)
    rw [expDomain_grassmannian_eq_univ q, contMDiffOn_univ] at h1
    exact ((h1.congr fun w ↦ grassmannExp_eq_riemannianExp q w).contMDiffAt).of_le (by simp)
  obtain ⟨r_lip, hr_lip_pos, L_exp, hlip⟩ :=
    TauCeti.IsRiemannianManifold.exists_lipschitzOnWith_of_contMDiffAt hexp_at
  let r_lim : ℝ := min r_lip (Real.pi / 2)
  let ρ_q : ℝ := min ρ₀ (r_lim / (2 * (1 + M)))
  have hden_pos : 0 < 2 * (1 + M) := by positivity
  have hρq_pos : 0 < ρ_q := lt_min hρ₀_pos (div_pos (lt_min hr_lip_pos (by positivity)) hden_pos)
  have hρq_le_ρ0 : ρ_q ≤ ρ₀ := min_le_left _ _
  have hρq_pi : ρ_q ≤ Real.pi / 2 := hρq_le_ρ0.trans hρ₀_pi
  have hρq_mul2 : 2 * (1 + M) * ρ_q ≤ r_lim :=
    (mul_le_mul_of_nonneg_left (min_le_right _ _) hden_pos.le).trans_eq
      (mul_div_cancel₀ _ hden_pos.ne')
  have hρq_mul : (1 + 2 * M) * ρ_q ≤ r_lim :=
    (mul_le_mul_of_nonneg_right (by linarith) hρq_pos.le).trans hρq_mul2
  let C_dist : ℝ := (L_exp : ℝ) * C_coord
  have hC_dist_nn : 0 ≤ C_dist := mul_nonneg L_exp.coe_nonneg hC_coord_nn
  refine ⟨ρ_q, hρq_pos, hρq_pi, C_coord, hC_coord_nn, C_dist, hC_dist_nn,
    fun u hu v hv τ hτ ↦ ?_⟩
  have hu_lt : ‖u‖ < ρ_q := mem_ball_zero_iff.1 hu
  have hv_lt : ‖v‖ < ρ_q := mem_ball_zero_iff.1 hv
  have htsi_eq := tsiTangent_two_eq q (hu_lt.trans_le hρq_pi) (hv_lt.trans_le hρq_pi) τ
  obtain ⟨hc₁, hc₂⟩ := hexp u (Metric.ball_subset_ball hρq_le_ρ0 hu)
    v (Metric.ball_subset_ball hρq_le_ρ0 hv) τ hτ
  dsimp only at hc₁ hc₂ ⊢; rw [htsi_eq]; refine ⟨hc₁, hc₂, ?_⟩
  have hτ_abs : |τ| ≤ M := abs_le.2 hτ
  have h1τ_abs : |1 - τ| ≤ 1 + M := (abs_sub 1 τ).trans (by simp [hτ_abs])
  have hd_q : ∀ w : TangentSpace I_gr q, ‖w‖ < ρ_q → dist q (grassmannExp q w) < ρ_q :=
    fun w hw ↦ by
      rw [grassmannExp_eq_riemannianExp]
      exact (TauCeti.Manifold.dist_riemannianExp_le q w).trans_lt hw
  have hd_qu := hd_q u hu_lt; have hd_qv := hd_q v hv_lt
  have hd_uv : dist (grassmannExp q u) (grassmannExp q v) < 2 * ρ_q :=
    (dist_triangle (grassmannExp q u) q (grassmannExp q v)).trans_lt
      (by rw [dist_comm _ q]; linarith)
  have hd_uv_pi : dist (grassmannExp q u) (grassmannExp q v) < Real.pi / 2 :=
    hd_uv.trans_le (by nlinarith [hρq_mul2, hρq_pos, min_le_right r_lip (Real.pi / 2)])
  have hd_qgl : dist q (glerp (grassmannExp q u) (grassmannExp q v) τ) < r_lim := by
    have hd_ugl :=
      dist_glerp_left_le (forall_principalAnglesVec_lt_pi_div_two_of_dist_lt hd_uv_pi) τ
    have h1 := (dist_triangle q (grassmannExp q u) _).trans_lt (add_lt_add_of_lt_of_le hd_qu
      (hd_ugl.trans (mul_le_mul hτ_abs hd_uv.le dist_nonneg hM)))
    exact h1.trans_le ((by ring : ρ_q + M * (2 * ρ_q) = (1 + 2 * M) * ρ_q).symm ▸ hρq_mul)
  let w_gl : TangentSpace I_gr q := grassmannLog q (glerp (grassmannExp q u) (grassmannExp q v) τ)
  let w_tsi : TangentSpace I_gr q := (1 - τ) • u + τ • v
  have hw_gl_ball : w_gl ∈ Metric.ball (0 : TangentSpace I_gr q) r_lip := by
    refine mem_ball_zero_iff.2 ((?_: ‖w_gl‖ < r_lim).trans_le (min_le_left _ _))
    rwa [norm_grassmannLog_eq_dist (forall_principalAnglesVec_lt_pi_div_two_of_dist_lt
      (hd_qgl.trans_le (min_le_right _ _)))]
  have hw_tsi_ball : w_tsi ∈ Metric.ball (0 : TangentSpace I_gr q) r_lip := by
    refine mem_ball_zero_iff.2 ((?_: ‖w_tsi‖ < r_lim).trans_le (min_le_left _ _))
    have h1 : |1 - τ| * ‖u‖ < (1 + M) * ρ_q := by nlinarith [h1τ_abs, hu_lt, norm_nonneg u]
    have h2 : |τ| * ‖v‖ ≤ M * ρ_q := mul_le_mul hτ_abs hv_lt.le (norm_nonneg _) hM
    calc ‖w_tsi‖ ≤ ‖(1 - τ) • u‖ + ‖τ • v‖ := norm_add_le _ _
      _ = |1 - τ| * ‖u‖ + |τ| * ‖v‖ := by simp [norm_smul, Real.norm_eq_abs]
      _ < (1 + 2 * M) * ρ_q := by linarith
      _ ≤ r_lim := hρq_mul
  have h1 := hlip.dist_le_mul w_gl hw_gl_ball w_tsi hw_tsi_ball
  rw [grassmannExp_grassmannLog_eq (forall_principalAnglesVec_lt_pi_div_two_of_dist_lt
    (hd_qgl.trans_le (min_le_right _ _))), show grassmannExp q w_tsi =
    tsiInterp q ![grassmannExp q u, grassmannExp q v] ![0, 1] τ by rw [tsiInterp_def, htsi_eq],
    dist_eq_norm] at h1
  have hdist_le : dist (glerp (grassmannExp q u) (grassmannExp q v) τ)
      (tsiInterp q ![grassmannExp q u, grassmannExp q v] ![0, 1] τ) ≤
      C_dist * ‖u - v‖ ^ 2 :=
    h1.trans ((mul_le_mul_of_nonneg_left hc₁ L_exp.coe_nonneg).trans_eq
      (by dsimp only [C_dist]; ring))
  exact ⟨hdist_le, hdist_le.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le u v) 2) hC_dist_nn)⟩

end Papers.arxiv_2606_16463
