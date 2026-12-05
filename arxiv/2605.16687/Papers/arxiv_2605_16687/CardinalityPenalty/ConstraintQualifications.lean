module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lili Pan, Huilin Xie, Xianchao Xiu, Jiyuan
   Tao, "New Bounds for Exact Penalized Cardinality-Constrained Optimization with
   Pseudonormality Conditions", arXiv:2605.16687, https://arxiv.org/abs/2605.16687. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_16687.ClassicalNLP.ConstraintQualifications
public import Papers.arxiv_2605_16687.SparseCones

import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Cardinality-Constrained Constraint Qualifications and Normal Cone Inclusion

Formalizes Section 3.1 of `arXiv:2605.16687`:
- Motzkin positive-independence consequences of `HasMaxCCMFCQ` and `HasCCMFCQ` (`main.tex:646-655`);
- Comparison with restricted MFCQ on $\Gamma(x^*)$ and Example 3.1 (`main.tex:658-675`);
- `HasMaxCCMFCQ` and `HasCCMFCQ` imply classical MFCQ (`main.tex:681`);
- Equality $N_\Omega(x^*) = L_\Omega(x^*)^\circ$ under classical MFCQ and `\eqref{M-normal-cap}`
  $N_{\Omega \cap S}(x^*) \subseteq L_\Omega(x^*)^\circ + N_S(x^*)$ (`main.tex:677-681`).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2605.16687`), Section 3.1
(`main.tex:637-681`).
-/

public section

open Filter Set Finset
open scoped Topology BigOperators Gradient InnerProductSpace NNReal Pointwise

namespace Papers.arxiv_2605_16687

/-! ### 1. Coordinate Restriction Helpers and Motzkin Positive Independence -/

section MotzkinPositiveIndependence

private def restrictSupportLM {n : ℕ} (J : Finset (Fin n)) :
    EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
  ⟨⟨restrictSupport J, restrictSupport_add J⟩, restrictSupport_smul J⟩

private lemma restrictSupport_single_eq_zero_of_notMem {n : ℕ} {J : Finset (Fin n)} {k : Fin n}
    (hk : k ∉ J) (a : ℝ) : restrictSupport J (EuclideanSpace.single k a) = 0 := by
  ext i
  simp only [restrictSupport_apply, EuclideanSpace.single, PiLp.single_apply, PiLp.zero_apply]
  split_ifs with hi hik <;> [exact absurd (hik ▸ hi) hk; rfl; rfl]

private lemma grad_eq_of_eq_inner_sub {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (v : EuclideanSpace ℝ (Fin n)) (c : ℝ) (hf : ∀ y, f y = ⟪v, y⟫_ℝ - c)
    (x : EuclideanSpace ℝ (Fin n)) : ∇ f x = v := by
  have heq : f = fun y ↦ (innerSL ℝ v) y - c :=
    funext fun y ↦ by simpa [innerSL_apply_apply] using hf y
  rw [heq, (((innerSL ℝ v).hasFDerivAt (x := x)).sub_const c).hasGradientAt.gradient]
  exact (InnerProductSpace.toDual ℝ _).symm_apply_apply v

private lemma gradient_coord_apply {n : ℕ} (k : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    ∇ (fun y : EuclideanSpace ℝ (Fin n) ↦ y k) x = EuclideanSpace.single k (1 : ℝ) :=
  grad_eq_of_eq_inner_sub _ 0 (fun y ↦ by simp [EuclideanSpace.inner_single_left]) x

private abbrev SupportSlater {n m p : ℕ} (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (h : Fin p → EuclideanSpace ℝ (Fin n) → ℝ) (xStar : EuclideanSpace ℝ (Fin n))
    (J : Finset (Fin n)) : Prop :=
  LinearIndependent ℝ (fun j : Fin p ↦ gradSupport J (h j) xStar) ∧ ∃ d ∈ subspaceOfSupport J,
    (∀ i ∈ activeIneqSet g xStar, ⟪∇ (g i) xStar, d⟫_ℝ < 0) ∧
      (∀ j : Fin p, ⟪∇ (h j) xStar, d⟫_ℝ = 0)

private lemma posIndependent_active_eq_of_slater {n m p : ℕ}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} {h : Fin p → EuclideanSpace ℝ (Fin n) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin n)} {J : Finset (Fin n)} (hslater : SupportSlater g h xStar J)
    {lam : Fin m → ℝ} {mu : Fin p → ℝ} (hlam_nn : ∀ i, 0 ≤ lam i)
    (hlam_compl : ∀ i, i ∉ activeIneqSet g xStar → lam i = 0)
    (hsum : ∑ i : Fin m, lam i • gradSupport J (g i) xStar +
      ∑ j : Fin p, mu j • gradSupport J (h j) xStar = 0) :
    (∀ i, lam i = 0) ∧ (∀ j, mu j = 0) := by
  obtain ⟨hli, d, hdJ, hd_ineq, hd_eq⟩ := hslater
  have hinner_d : ∀ v, ⟪restrictSupport J v, d⟫_ℝ = ⟪v, d⟫_ℝ := fun v ↦
    (inner_restrictSupport_left J v d).trans ((inner_restrictSupport_right J v d).symm.trans
      (by rw [restrictSupport_eq_self_of_supportSet_subset (mem_subspaceOfSupport_iff.mp hdJ)]))
  have hinner0 : ∑ i : Fin m, lam i * ⟪∇ (g i) xStar, d⟫_ℝ = 0 := by
    have h0 : ⟪∑ i : Fin m, lam i • gradSupport J (g i) xStar +
        ∑ j : Fin p, mu j • gradSupport J (h j) xStar, d⟫_ℝ = 0 := by rw [hsum, inner_zero_left]
    simp only [inner_add_left, sum_inner, real_inner_smul_left, gradSupport_def, hinner_d] at h0
    rwa [Finset.sum_eq_zero (fun (j : Fin p) _ ↦ by rw [hd_eq j, mul_zero]), add_zero] at h0
  have hterm_np : ∀ i ∈ (Finset.univ : Finset (Fin m)), lam i * ⟪∇ (g i) xStar, d⟫_ℝ ≤ 0 :=
    fun i _ ↦ if hi : i ∈ activeIneqSet g xStar then
      mul_nonpos_of_nonneg_of_nonpos (hlam_nn i) (hd_ineq i hi).le
    else by rw [hlam_compl i hi, zero_mul]
  have hterm0 := (Finset.sum_eq_zero_iff_of_nonpos hterm_np).mp hinner0
  have hlam0 : ∀ i : Fin m, lam i = 0 := fun i ↦ if hi : i ∈ activeIneqSet g xStar then
    (mul_eq_zero.mp (hterm0 i (Finset.mem_univ i))).resolve_right (hd_ineq i hi).ne
    else hlam_compl i hi
  exact ⟨hlam0, fun j ↦ (Fintype.linearIndependent_iff.mp hli mu (by simpa [hlam0] using hsum)) j⟩

private lemma posIndependent_full_basis_aux {n m p : ℕ}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} {h : Fin p → EuclideanSpace ℝ (Fin n) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin n)} {J : Finset (Fin n)} (hslater : SupportSlater g h xStar J)
    {h_vec : Fin p → EuclideanSpace ℝ (Fin n)}
    (hh_proj : ∀ j, restrictSupport J (h_vec j) = gradSupport J (h j) xStar)
    {lam : Fin m → ℝ} {mu : Fin p → ℝ} {gamma : Fin n → ℝ} (hlam_nn : ∀ i, 0 ≤ lam i)
    (hlam_compl : ∀ i, i ∉ activeIneqSet g xStar → lam i = 0)
    (hsum : ∑ i : Fin m, lam i • ∇ (g i) xStar + ∑ j : Fin p, mu j • h_vec j +
      ∑ k ∈ Jᶜ, gamma k • EuclideanSpace.single k (1 : ℝ) = 0) :
    (∀ i, lam i = 0) ∧ (∀ j, mu j = 0) ∧ (∀ k ∈ Jᶜ, gamma k = 0) := by
  have hproj := congr_arg (restrictSupportLM J) hsum
  simp only [map_add, map_sum, map_smul, map_zero] at hproj
  change ∑ i : Fin m, lam i • restrictSupport J (∇ (g i) xStar) +
      ∑ j : Fin p, mu j • restrictSupport J (h_vec j) +
      ∑ k ∈ Jᶜ, gamma k • restrictSupport J (EuclideanSpace.single k (1 : ℝ)) = 0 at hproj
  simp only [hh_proj, ← gradSupport_def] at hproj
  rw [Finset.sum_eq_zero (fun (k : Fin n) (hk : k ∈ Jᶜ) ↦ by
    rw [restrictSupport_single_eq_zero_of_notMem (Finset.mem_compl.mp hk), smul_zero]),
    add_zero] at hproj
  obtain ⟨hlam0, hmu0⟩ := posIndependent_active_eq_of_slater hslater hlam_nn hlam_compl hproj
  have hgamma_sum : ∑ k ∈ Jᶜ, gamma k • EuclideanSpace.single k (1 : ℝ) = 0 := by
    simpa [hlam0, hmu0] using hsum
  refine ⟨hlam0, hmu0, fun k hk ↦ ?_⟩
  have hcoord := congr_arg (fun v ↦ ⟪v, EuclideanSpace.single k (1 : ℝ)⟫_ℝ) hgamma_sum
  simp only [inner_zero_left, sum_inner, real_inner_smul_left] at hcoord
  rw [Finset.sum_eq_single k] at hcoord
  · simpa [EuclideanSpace.inner_single_right] using hcoord
  · intro r _ hrk; simp [EuclideanSpace.inner_single_right, EuclideanSpace.single, hrk]
  · exact fun hnot ↦ absurd hk hnot

/-- Motzkin positive independence under `HasMaxCCMFCQ` (`main.tex:646-650`). -/
theorem HasMaxCCMFCQ.posIndependent_active_eq {n m p s : ℕ}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} {h : Fin p → EuclideanSpace ℝ (Fin n) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin n)} (hmfcq : HasMaxCCMFCQ s g h xStar)
    {J : Finset (Fin n)} (hJ : J ∈ maximalSuperSupportFamily s xStar)
    {lam : Fin m → ℝ} {mu : Fin p → ℝ} (hlam_nn : ∀ i, 0 ≤ lam i)
    (hlam_compl : ∀ i, i ∉ activeIneqSet g xStar → lam i = 0)
    (hsum : ∑ i : Fin m, lam i • gradSupport J (g i) xStar +
      ∑ j : Fin p, mu j • gradSupport J (h j) xStar = 0) : (∀ i, lam i = 0) ∧ (∀ j, mu j = 0) :=
  posIndependent_active_eq_of_slater ((hasMaxCCMFCQ_iff.mp hmfcq) J hJ) hlam_nn hlam_compl hsum

/-- Motzkin positive independence under `HasCCMFCQ` (`main.tex:646-650`). -/
theorem HasCCMFCQ.posIndependent_active_eq {n m p s : ℕ}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} {h : Fin p → EuclideanSpace ℝ (Fin n) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin n)} (hmfcq : HasCCMFCQ s g h xStar)
    {J : Finset (Fin n)} (hJ : J ∈ superSupportFamily s xStar)
    {lam : Fin m → ℝ} {mu : Fin p → ℝ} (hlam_nn : ∀ i, 0 ≤ lam i)
    (hlam_compl : ∀ i, i ∉ activeIneqSet g xStar → lam i = 0)
    (hsum : ∑ i : Fin m, lam i • gradSupport J (g i) xStar +
      ∑ j : Fin p, mu j • gradSupport J (h j) xStar = 0) : (∀ i, lam i = 0) ∧ (∀ j, mu j = 0) :=
  posIndependent_active_eq_of_slater ((hasCCMFCQ_iff.mp hmfcq) J hJ) hlam_nn hlam_compl hsum

/-- Positive independence with $\nabla_J h_j(x^*)$ under `HasMaxCCMFCQ` (`main.tex:653`). -/
theorem HasMaxCCMFCQ.posIndependent_full_basis {n m p s : ℕ}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} {h : Fin p → EuclideanSpace ℝ (Fin n) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin n)} (hmfcq : HasMaxCCMFCQ s g h xStar)
    {J : Finset (Fin n)} (hJ : J ∈ maximalSuperSupportFamily s xStar)
    {lam : Fin m → ℝ} {mu : Fin p → ℝ} {gamma : Fin n → ℝ} (hlam_nn : ∀ i, 0 ≤ lam i)
    (hlam_compl : ∀ i, i ∉ activeIneqSet g xStar → lam i = 0)
    (hsum : ∑ i : Fin m, lam i • ∇ (g i) xStar + ∑ j : Fin p, mu j • gradSupport J (h j) xStar +
      ∑ k ∈ Jᶜ, gamma k • EuclideanSpace.single k (1 : ℝ) = 0) :
    (∀ i, lam i = 0) ∧ (∀ j, mu j = 0) ∧ (∀ k ∈ Jᶜ, gamma k = 0) :=
  posIndependent_full_basis_aux ((hasMaxCCMFCQ_iff.mp hmfcq) J hJ)
    (fun j ↦ by rw [gradSupport_def, restrictSupport_idem]) hlam_nn hlam_compl hsum

/-- Positive independence with $\nabla_J h_j(x^*)$ under `HasCCMFCQ` (`main.tex:653`). -/
theorem HasCCMFCQ.posIndependent_full_basis {n m p s : ℕ}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} {h : Fin p → EuclideanSpace ℝ (Fin n) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin n)} (hmfcq : HasCCMFCQ s g h xStar)
    {J : Finset (Fin n)} (hJ : J ∈ superSupportFamily s xStar)
    {lam : Fin m → ℝ} {mu : Fin p → ℝ} {gamma : Fin n → ℝ} (hlam_nn : ∀ i, 0 ≤ lam i)
    (hlam_compl : ∀ i, i ∉ activeIneqSet g xStar → lam i = 0)
    (hsum : ∑ i : Fin m, lam i • ∇ (g i) xStar + ∑ j : Fin p, mu j • gradSupport J (h j) xStar +
      ∑ k ∈ Jᶜ, gamma k • EuclideanSpace.single k (1 : ℝ) = 0) :
    (∀ i, lam i = 0) ∧ (∀ j, mu j = 0) ∧ (∀ k ∈ Jᶜ, gamma k = 0) :=
  posIndependent_full_basis_aux ((hasCCMFCQ_iff.mp hmfcq) J hJ)
    (fun j ↦ by rw [gradSupport_def, restrictSupport_idem]) hlam_nn hlam_compl hsum

/-- Positive independence with $\nabla h_j(x^*)$ under `HasMaxCCMFCQ` (`main.tex:651`). -/
theorem HasMaxCCMFCQ.posIndependent_full_basis_fullGrad {n m p s : ℕ}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} {h : Fin p → EuclideanSpace ℝ (Fin n) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin n)} (hmfcq : HasMaxCCMFCQ s g h xStar)
    {J : Finset (Fin n)} (hJ : J ∈ maximalSuperSupportFamily s xStar)
    {lam : Fin m → ℝ} {mu : Fin p → ℝ} {gamma : Fin n → ℝ} (hlam_nn : ∀ i, 0 ≤ lam i)
    (hlam_compl : ∀ i, i ∉ activeIneqSet g xStar → lam i = 0)
    (hsum : ∑ i : Fin m, lam i • ∇ (g i) xStar + ∑ j : Fin p, mu j • ∇ (h j) xStar +
      ∑ k ∈ Jᶜ, gamma k • EuclideanSpace.single k (1 : ℝ) = 0) :
    (∀ i, lam i = 0) ∧ (∀ j, mu j = 0) ∧ (∀ k ∈ Jᶜ, gamma k = 0) :=
  posIndependent_full_basis_aux ((hasMaxCCMFCQ_iff.mp hmfcq) J hJ)
    (fun j ↦ (gradSupport_def J (h j) xStar).symm) hlam_nn hlam_compl hsum

/-- Positive independence with $\nabla h_j(x^*)$ under `HasCCMFCQ` (`main.tex:651`). -/
theorem HasCCMFCQ.posIndependent_full_basis_fullGrad {n m p s : ℕ}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} {h : Fin p → EuclideanSpace ℝ (Fin n) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin n)} (hmfcq : HasCCMFCQ s g h xStar)
    {J : Finset (Fin n)} (hJ : J ∈ superSupportFamily s xStar)
    {lam : Fin m → ℝ} {mu : Fin p → ℝ} {gamma : Fin n → ℝ} (hlam_nn : ∀ i, 0 ≤ lam i)
    (hlam_compl : ∀ i, i ∉ activeIneqSet g xStar → lam i = 0)
    (hsum : ∑ i : Fin m, lam i • ∇ (g i) xStar + ∑ j : Fin p, mu j • ∇ (h j) xStar +
      ∑ k ∈ Jᶜ, gamma k • EuclideanSpace.single k (1 : ℝ) = 0) :
    (∀ i, lam i = 0) ∧ (∀ j, mu j = 0) ∧ (∀ k ∈ Jᶜ, gamma k = 0) :=
  posIndependent_full_basis_aux ((hasCCMFCQ_iff.mp hmfcq) J hJ)
    (fun j ↦ (gradSupport_def J (h j) xStar).symm) hlam_nn hlam_compl hsum

end MotzkinPositiveIndependence

/-! ### 2. Restricted MFCQ and Example 3.1 -/

section RestrictedMFCQAndExample

/-- Restricted MFCQ (R-MFCQ) at $x^*$ on the active support $\Gamma(x^*)$ (`main.tex:658`). -/
noncomputable def HasRestrictedMFCQ {n m p : ℕ}
    (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (h : Fin p → EuclideanSpace ℝ (Fin n) → ℝ)
    (xStar : EuclideanSpace ℝ (Fin n)) : Prop :=
  LinearIndependent ℝ (fun j : Fin p ↦ gradSupport (supportSet xStar) (h j) xStar) ∧
    ∃ d ∈ subspaceOfSupport (supportSet xStar),
      (∀ i ∈ activeIneqSet g xStar, ⟪∇ (g i) xStar, d⟫_ℝ < 0) ∧
        (∀ j : Fin p, ⟪∇ (h j) xStar, d⟫_ℝ = 0)

theorem hasRestrictedMFCQ_def {n m p : ℕ} (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (h : Fin p → EuclideanSpace ℝ (Fin n) → ℝ) (xStar : EuclideanSpace ℝ (Fin n)) :
    HasRestrictedMFCQ g h xStar =
      (LinearIndependent ℝ (fun j : Fin p ↦ gradSupport (supportSet xStar) (h j) xStar) ∧
        ∃ d ∈ subspaceOfSupport (supportSet xStar),
          (∀ i ∈ activeIneqSet g xStar, ⟪∇ (g i) xStar, d⟫_ℝ < 0) ∧
            (∀ j : Fin p, ⟪∇ (h j) xStar, d⟫_ℝ = 0)) := by unfold HasRestrictedMFCQ; rfl

@[simp, grind =] theorem hasRestrictedMFCQ_iff {n m p : ℕ}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} {h : Fin p → EuclideanSpace ℝ (Fin n) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin n)} :
    HasRestrictedMFCQ g h xStar ↔
      LinearIndependent ℝ (fun j : Fin p ↦ gradSupport (supportSet xStar) (h j) xStar) ∧
        ∃ d ∈ subspaceOfSupport (supportSet xStar),
          (∀ i ∈ activeIneqSet g xStar, ⟪∇ (g i) xStar, d⟫_ℝ < 0) ∧
            (∀ j : Fin p, ⟪∇ (h j) xStar, d⟫_ℝ = 0) := by unfold HasRestrictedMFCQ; rfl

/-- Restricted MFCQ on $\Gamma(x^*)$ implies CC-MFCQ (`main.tex:658`). -/
theorem HasRestrictedMFCQ.hasCCMFCQ {n m p : ℕ} (s : ℕ)
    {g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} {h : Fin p → EuclideanSpace ℝ (Fin n) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin n)} (hrmfcq : HasRestrictedMFCQ g h xStar) :
    HasCCMFCQ s g h xStar := by
  rw [hasRestrictedMFCQ_iff] at hrmfcq; obtain ⟨hli, d, hd_supp, hd_ineq, hd_eq⟩ := hrmfcq
  rw [hasCCMFCQ_iff]; intro J hJ; obtain ⟨hxJ, _⟩ := mem_superSupportFamily_iff.mp hJ
  refine ⟨?_, d, mem_subspaceOfSupport_iff.mpr
    ((mem_subspaceOfSupport_iff.mp hd_supp).trans hxJ), hd_ineq, hd_eq⟩
  have hcomp : (fun j : Fin p ↦ restrictSupportLM (supportSet xStar) (gradSupport J (h j) xStar)) =
      fun j : Fin p ↦ gradSupport (supportSet xStar) (h j) xStar := funext fun j ↦ by
    change restrictSupport (supportSet xStar) (gradSupport J (h j) xStar) = _
    rw [gradSupport_def, gradSupport_def]; ext i; simp only [restrictSupport_apply]
    split_ifs with hi hx <;> [rfl; exact absurd (hxJ hi) hx; rfl]
  rw [← hcomp] at hli; exact LinearIndependent.of_comp (restrictSupportLM (supportSet xStar)) hli

/-- Restricted MFCQ on $\Gamma(x^*)$ implies `HasMaxCCMFCQ`. -/
theorem HasRestrictedMFCQ.hasMaxCCMFCQ {n m p : ℕ} (s : ℕ)
    {g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} {h : Fin p → EuclideanSpace ℝ (Fin n) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin n)} (hrmfcq : HasRestrictedMFCQ g h xStar) :
    HasMaxCCMFCQ s g h xStar := (hrmfcq.hasCCMFCQ s).hasMaxCCMFCQ

/-- When $x^* \in S(n, s)$, $\Gamma(x^*) \in \mathcal{J}(x^*)$, so CC-MFCQ implies R-MFCQ. -/
theorem HasCCMFCQ.hasRestrictedMFCQ {n m p s : ℕ}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} {h : Fin p → EuclideanSpace ℝ (Fin n) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin n)} (hx : xStar ∈ sparseSet n s)
    (hmfcq : HasCCMFCQ s g h xStar) : HasRestrictedMFCQ g h xStar :=
  hasRestrictedMFCQ_iff.mpr ((hasCCMFCQ_iff.mp hmfcq) (supportSet xStar)
    (mem_superSupportFamily_iff.mpr ⟨Finset.Subset.rfl, by simpa using hx⟩))

/-- Point $x^* = (1, 1, 0, 0)^\top \in \mathbb{R}^4$ in Example 3.1 (`main.tex:661-662`). -/
noncomputable def example3_1_xStar : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![1, 1, 0, 0]

/-- Inequality constraints in Example 3.1 (`main.tex:664-665`). -/
def example3_1_g : Fin 3 → EuclideanSpace ℝ (Fin 4) → ℝ
  | 0 => fun x ↦ x 0 + x 2 + x 3 - 1 | 1 => fun x ↦ x 2 + x 3 | 2 => fun x ↦ x 1 - 1

/-- Empty equality constraint family in Example 3.1 (`main.tex:664-665`). -/
def example3_1_h : Fin 0 → EuclideanSpace ℝ (Fin 4) → ℝ := Fin.elim0

private lemma example3_1_grad_g1 (x : EuclideanSpace ℝ (Fin 4)) :
    ∇ (example3_1_g 1) x = EuclideanSpace.single 2 (1 : ℝ) + EuclideanSpace.single 3 (1 : ℝ) :=
  grad_eq_of_eq_inner_sub _ 0 (fun y ↦ by
    simp [example3_1_g, inner_add_left, EuclideanSpace.inner_single_left]) x

/-- Feasibility of `example3_1_xStar` in Example 3.1 (`main.tex:661-666`). -/
theorem example3_1_isFeasible :
    (toNonlinearProgram (fun _ ↦ 0) example3_1_g example3_1_h).IsFeasible example3_1_xStar := by
  rw [isFeasible_toNonlinearProgram_iff]; refine ⟨fun j ↦ Fin.elim0 j, fun i ↦ ?_⟩
  fin_cases i <;> simp [example3_1_g, example3_1_xStar]

/-- Sparsity membership $x^* \in S(4, 3)$ in Example 3.1 (`main.tex:661-662`). -/
theorem example3_1_mem_sparseSet : example3_1_xStar ∈ sparseSet 4 3 := by
  rw [mem_sparseSet_iff, ← card_supportSet_eq_l0Norm]
  have hsub : supportSet example3_1_xStar ⊆ ({0, 1} : Finset (Fin 4)) := fun i hi ↦ by
    rw [mem_supportSet_iff] at hi; fin_cases i <;> simp [example3_1_xStar] at hi ⊢
  exact (Finset.card_le_card hsub).trans (by decide)

/-- Restricted MFCQ fails in Example 3.1 (`main.tex:675`). -/
theorem example3_1_not_hasRestrictedMFCQ :
    ¬ HasRestrictedMFCQ example3_1_g example3_1_h example3_1_xStar := by
  rw [hasRestrictedMFCQ_iff]; rintro ⟨_, d, hd_supp, hd_ineq, _⟩
  have hk0 : ∀ k : Fin 4, example3_1_xStar k = 0 → d k = 0 := fun k hk ↦ not_not.mp fun hne ↦
    (mem_supportSet_iff.mp ((mem_subspaceOfSupport_iff.mp hd_supp) (mem_supportSet_iff.mpr hne))) hk
  have hlt := hd_ineq 1 (mem_activeIneqSet_iff.mpr (by simp [example3_1_g, example3_1_xStar]))
  rw [example3_1_grad_g1, inner_add_left, EuclideanSpace.inner_single_left,
    EuclideanSpace.inner_single_left] at hlt
  simp [hk0 2 (by simp [example3_1_xStar]), hk0 3 (by simp [example3_1_xStar])] at hlt

/-- `HasCCMFCQ 3` fails at `example3_1_xStar` because $J = \{0, 1\} \in \mathcal{J}(x^*)$. -/
theorem example3_1_not_hasCCMFCQ : ¬ HasCCMFCQ 3 example3_1_g example3_1_h example3_1_xStar :=
  fun h ↦ example3_1_not_hasRestrictedMFCQ (h.hasRestrictedMFCQ example3_1_mem_sparseSet)

private lemma example3_1_ineq_neg {d : EuclideanSpace ℝ (Fin 4)}
    (hd0 : d 0 + d 2 + d 3 < 0) (hd23 : d 2 + d 3 < 0) (hd1 : d 1 < 0) :
    ∀ i ∈ activeIneqSet example3_1_g example3_1_xStar,
      ⟪∇ (example3_1_g i) example3_1_xStar, d⟫_ℝ < 0 := fun i _ ↦ by
  fin_cases i
  · have hg0 := grad_eq_of_eq_inner_sub (f := example3_1_g 0) (EuclideanSpace.single 0 1 +
      EuclideanSpace.single 2 1 + EuclideanSpace.single 3 1) 1 (fun y ↦ by
      simp [example3_1_g, inner_add_left, EuclideanSpace.inner_single_left]) example3_1_xStar
    change ⟪∇ (example3_1_g 0) example3_1_xStar, d⟫_ℝ < 0
    rw [hg0]; simpa [inner_add_left, EuclideanSpace.inner_single_left] using hd0
  · change ⟪∇ (example3_1_g 1) example3_1_xStar, d⟫_ℝ < 0
    rw [example3_1_grad_g1]; simpa [inner_add_left, EuclideanSpace.inner_single_left] using hd23
  · have hg2 := grad_eq_of_eq_inner_sub (f := example3_1_g 2) (EuclideanSpace.single 1 1) 1
      (fun y ↦ by simp [example3_1_g, EuclideanSpace.inner_single_left]) example3_1_xStar
    change ⟪∇ (example3_1_g 2) example3_1_xStar, d⟫_ℝ < 0
    rw [hg2]; simpa [EuclideanSpace.inner_single_left] using hd1

/-- Maximal-support CC-MFCQ (`HasMaxCCMFCQ 3`) holds at `example3_1_xStar` (`main.tex:669-675`). -/
theorem example3_1_hasMaxCCMFCQ : HasMaxCCMFCQ 3 example3_1_g example3_1_h example3_1_xStar := by
  rw [hasMaxCCMFCQ_iff]; intro J hJ; obtain ⟨hxJ, hcard⟩ := mem_maximalSuperSupportFamily_iff.mp hJ
  refine ⟨linearIndependent_empty_type, ?_⟩
  have h0J : (0 : Fin 4) ∈ J := hxJ (by rw [mem_supportSet_iff]; simp [example3_1_xStar])
  have h1J : (1 : Fin 4) ∈ J := hxJ (by rw [mem_supportSet_iff]; simp [example3_1_xStar])
  have h23 : (2 : Fin 4) ∈ J ∨ (3 : Fin 4) ∈ J := by
    by_contra hneither; push Not at hneither
    have hle := Finset.card_le_card (fun k hk ↦ by
      fin_cases k <;> simp [h0J, h1J, hneither.1, hneither.2] at hk ⊢ :
      J ⊆ ({0, 1} : Finset (Fin 4)))
    simp at hle; omega
  rcases h23 with h2J | h3J
  · refine ⟨WithLp.toLp 2 ![-1, -1, -1, 0], mem_subspaceOfSupport_iff.mpr fun k hk ↦ ?_,
      example3_1_ineq_neg (by norm_num) (by norm_num) (by norm_num), fun j ↦ Fin.elim0 j⟩
    rw [mem_supportSet_iff] at hk; fin_cases k <;> simp [h0J, h1J, h2J] at hk ⊢
  · refine ⟨WithLp.toLp 2 ![-1, -1, 0, -1], mem_subspaceOfSupport_iff.mpr fun k hk ↦ ?_,
      example3_1_ineq_neg (by norm_num) (by norm_num) (by norm_num), fun j ↦ Fin.elim0 j⟩
    rw [mem_supportSet_iff] at hk; fin_cases k <;> simp [h0J, h1J, h3J] at hk ⊢

/-- On every cardinality-$3$ super-support $J \in \mathcal{J}(x^*)$ with $|J| = 3$, the CC-MFCQ
Slater condition holds (`main.tex:669-675`). -/
theorem example3_1_hasCCMFCQ_of_card_eq :
    ∀ J ∈ superSupportFamily 3 example3_1_xStar, J.card = 3 →
      LinearIndependent ℝ (fun j : Fin 0 ↦ gradSupport J (example3_1_h j) example3_1_xStar) ∧
        ∃ d ∈ subspaceOfSupport J,
          (∀ i ∈ activeIneqSet example3_1_g example3_1_xStar,
            ⟪∇ (example3_1_g i) example3_1_xStar, d⟫_ℝ < 0) ∧
            (∀ j : Fin 0, ⟪∇ (example3_1_h j) example3_1_xStar, d⟫_ℝ = 0) := fun J hJ hcard ↦
  (hasMaxCCMFCQ_iff.mp example3_1_hasMaxCCMFCQ) J
    (mem_maximalSuperSupportFamily_iff.mpr ⟨(mem_superSupportFamily_iff.mp hJ).1, hcard⟩)

end RestrictedMFCQAndExample

/-! ### 3. CC-MFCQ Implies Classical MFCQ -/

section CCMFCQToClassical

private lemma hasClassicalMFCQ_of_slater {n m p : ℕ}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} {h : Fin p → EuclideanSpace ℝ (Fin n) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin n)} {J : Finset (Fin n)}
    (hslater : SupportSlater g h xStar J) : HasClassicalMFCQ g h xStar := by
  obtain ⟨hli, d, _, hd_ineq, hd_eq⟩ := hslater
  have hcomp : (fun j : Fin p ↦ restrictSupportLM J (∇ (h j) xStar)) =
      fun j : Fin p ↦ gradSupport J (h j) xStar :=
    funext fun j ↦ (gradSupport_def J (h j) xStar).symm
  rw [← hcomp] at hli; rw [hasClassicalMFCQ_iff]
  exact ⟨LinearIndependent.of_comp (restrictSupportLM J) hli, d, hd_ineq, hd_eq⟩

/-- `HasMaxCCMFCQ` at $x^* \in S(n, s)$ with $s \le n$ implies classical MFCQ (`main.tex:681`). -/
theorem HasMaxCCMFCQ.hasClassicalMFCQ {n m p s : ℕ}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} {h : Fin p → EuclideanSpace ℝ (Fin n) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin n)} (hs : s ≤ n) (hx : xStar ∈ sparseSet n s)
    (hmfcq : HasMaxCCMFCQ s g h xStar) : HasClassicalMFCQ g h xStar :=
  let ⟨J, hJ⟩ := maximalSuperSupportFamily_nonempty hs hx
  hasClassicalMFCQ_of_slater ((hasMaxCCMFCQ_iff.mp hmfcq) J hJ)

/-- CC-MFCQ at $x^* \in S(n, s)$ implies classical MFCQ (`main.tex:681`). -/
theorem HasCCMFCQ.hasClassicalMFCQ {n m p s : ℕ}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} {h : Fin p → EuclideanSpace ℝ (Fin n) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin n)} (hx : xStar ∈ sparseSet n s)
    (hmfcq : HasCCMFCQ s g h xStar) : HasClassicalMFCQ g h xStar :=
  let ⟨J, hJ⟩ := superSupportFamily_nonempty hx
  hasClassicalMFCQ_of_slater ((hasCCMFCQ_iff.mp hmfcq) J hJ)

end CCMFCQToClassical

/-! ### 4. Limiting Normal Cone Equalities and `\eqref{M-normal-cap}` -/

section NormalConeCalculus

private lemma fderiv_apply_eq_inner_gradient {n : ℕ}
    (φ : EuclideanSpace ℝ (Fin n) → ℝ) (x y : EuclideanSpace ℝ (Fin n)) :
    (fderiv ℝ φ x) y = ⟪∇ φ x, y⟫_ℝ := by simp [gradient]

private lemma gradient_neg_apply {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ∇ (fun z ↦ -φ z) x = -(∇ φ x) := by
  change ∇ (-φ) x = -(∇ φ x); rw [gradient, fderiv_neg, map_neg]; rfl

private lemma toNonlinearProgram_eqCon_apply {n m p : ℕ}
    (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (h : Fin p → EuclideanSpace ℝ (Fin n) → ℝ)
    (j : Fin p) : (toNonlinearProgram (fun _ ↦ 0) g h).eqCon j = h j := by
  rw [toNonlinearProgram_def]

private lemma toNonlinearProgram_ineqCon_apply {n m p : ℕ}
    (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (h : Fin p → EuclideanSpace ℝ (Fin n) → ℝ)
    (i : Fin m) : (toNonlinearProgram (fun _ ↦ 0) g h).ineqCon i = fun y ↦ -g i y := by
  rw [toNonlinearProgram_def]

private lemma innerSL_eq_neg_kkt_iff {n m p : ℕ}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} {h : Fin p → EuclideanSpace ℝ (Fin n) → ℝ}
    {y v : EuclideanSpace ℝ (Fin n)} {lam : Fin m → ℝ} {μ : Fin p → ℝ} :
    innerSL ℝ v =
      -((∑ j : Fin p, μ j • fderiv ℝ ((toNonlinearProgram (fun _ ↦ 0) g h).eqCon j) y) +
        ∑ i : Fin m, lam i • fderiv ℝ ((toNonlinearProgram (fun _ ↦ 0) g h).ineqCon i) y) ↔
      v = ∑ i : Fin m, lam i • ∇ (g i) y + ∑ j : Fin p, (-μ j) • ∇ (h j) y := by
  rw [ContinuousLinearMap.ext_iff,
    ← (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).injective.eq_iff,
    ContinuousLinearMap.ext_iff]
  simp only [toNonlinearProgram_eqCon_apply, toNonlinearProgram_ineqCon_apply, neg_apply,
    add_apply, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    innerSL_apply_apply, fderiv_apply_eq_inner_gradient, gradient_neg_apply, inner_neg_left,
    mul_neg, Finset.sum_neg_distrib, InnerProductSpace.toDual_apply_apply, inner_add_left,
    sum_inner, real_inner_smul_left, neg_mul]
  exact forall_congr' fun z ↦ ⟨fun hz ↦ by linarith, fun hz ↦ by linarith⟩

private lemma exists_kkt_multipliers_of_mem_innerFrechetNormalCone {n m p : ℕ}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} {h : Fin p → EuclideanSpace ℝ (Fin n) → ℝ}
    {y v : EuclideanSpace ℝ (Fin n)}
    (hy : y ∈ (toNonlinearProgram (fun _ ↦ 0) g h).feasibleSet)
    (hgy : ∀ i, ContDiffAt ℝ 1 (g i) y) (hhy : ∀ j, ContDiffAt ℝ 1 (h j) y)
    (hmfcqy : (toNonlinearProgram (fun _ ↦ 0) g h).HasMFCQ y)
    (hv : v ∈ VariationalAnalysis.innerFrechetNormalCone
      (toNonlinearProgram (fun _ ↦ 0) g h).feasibleSet y) :
    ∃ (lam : Fin m → ℝ) (mu : Fin p → ℝ), (∀ i, 0 ≤ lam i) ∧ (∀ i, lam i * g i y = 0) ∧
      v = ∑ i : Fin m, lam i • ∇ (g i) y + ∑ j : Fin p, mu j • ∇ (h j) y := by
  rw [VariationalAnalysis.mem_innerFrechetNormalCone_iff,
    (toNonlinearProgram (fun _ ↦ 0) g h).mem_frechetNormalCone_feasibleSet_iff_of_hasMFCQ hy
      (fun j ↦ (toNonlinearProgram_eqCon_apply g h j).symm ▸
        (hhy j).hasStrictFDerivAt_fderiv one_ne_zero)
      (fun i ↦ (toNonlinearProgram_ineqCon_apply g h i).symm ▸
        ((hgy i).neg).differentiableAt one_ne_zero) hmfcqy] at hv
  obtain ⟨μ, lam, hlam_nn, hcomp, hdual⟩ := hv
  exact ⟨lam, -μ, hlam_nn, fun i ↦ by
    have hci := hcomp i; rw [toNonlinearProgram_ineqCon_apply] at hci
    simpa [mul_neg, neg_eq_zero] using hci, innerSL_eq_neg_kkt_iff.mp hdual⟩

private lemma tendsto_grad_comb {n m p : ℕ}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} {h : Fin p → EuclideanSpace ℝ (Fin n) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin n)}
    (hg : ∀ i, ContDiffAt ℝ 1 (g i) xStar) (hh : ∀ j, ContDiffAt ℝ 1 (h j) xStar)
    {uSeq : ℕ → EuclideanSpace ℝ (Fin n)} {lamSeq : ℕ → Fin m → ℝ} {muSeq : ℕ → Fin p → ℝ}
    {lam : Fin m → ℝ} {mu : Fin p → ℝ} (hu : Tendsto uSeq atTop (𝓝 xStar))
    (hlam : Tendsto lamSeq atTop (𝓝 lam)) (hmu : Tendsto muSeq atTop (𝓝 mu)) :
    Tendsto (fun k ↦ ∑ i : Fin m, lamSeq k i • ∇ (g i) (uSeq k) +
        ∑ j : Fin p, muSeq k j • ∇ (h j) (uSeq k)) atTop
      (𝓝 (∑ i : Fin m, lam i • ∇ (g i) xStar + ∑ j : Fin p, mu j • ∇ (h j) xStar)) := by
  have hcont : ∀ {φ : EuclideanSpace ℝ (Fin n) → ℝ},
      ContDiffAt ℝ 1 φ xStar → ContinuousAt (∇ φ) xStar := fun {φ} hφ ↦
    ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.tendsto _).comp
      (by simpa using hφ.fderiv_right (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1) :
        ContDiffAt ℝ 0 (fderiv ℝ φ) xStar).continuousAt
  exact (tendsto_finset_sum_nhds Finset.univ fun i _ ↦
    (tendsto_pi_nhds.mp hlam i).smul ((hcont (hg i)).tendsto.comp hu)).add
    (tendsto_finset_sum_nhds Finset.univ fun j _ ↦
      (tendsto_pi_nhds.mp hmu j).smul ((hcont (hh j)).tendsto.comp hu))

private lemma exists_subseq_tendsto_multiplier_box {n m p : ℕ}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} {xStar : EuclideanSpace ℝ (Fin n)}
    (lam : ℕ → Fin m → ℝ) (mu : ℕ → Fin p → ℝ) (B : ℝ)
    (hlam_nn : ∀ k i, 0 ≤ lam k i) (hlam_le : ∀ k i, lam k i ≤ B) (hmu_le : ∀ k j, |mu k j| ≤ B)
    (hcompl : ∀ k i, i ∉ activeIneqSet g xStar → lam k i = 0) :
    ∃ (lam' : Fin m → ℝ) (mu' : Fin p → ℝ) (φ : ℕ → ℕ),
      StrictMono φ ∧ (∀ i, 0 ≤ lam' i) ∧ (∀ i, i ∉ activeIneqSet g xStar → lam' i = 0) ∧
        Tendsto (fun k ↦ lam (φ k)) atTop (𝓝 lam') ∧
        Tendsto (fun k ↦ mu (φ k)) atTop (𝓝 mu') := by
  have hbox : ∀ k, (lam k, mu k) ∈ (Set.univ.pi fun _ : Fin m ↦ Set.Icc (0 : ℝ) B) ×ˢ
      (Set.univ.pi fun _ : Fin p ↦ Set.Icc (-B) B) := fun k ↦
    ⟨fun i _ ↦ ⟨hlam_nn k i, hlam_le k i⟩, fun j _ ↦ abs_le.mp (hmu_le k j)⟩
  obtain ⟨⟨lam', mu'⟩, ⟨hlam'_box, _⟩, φ, hφ_mono, hpair⟩ :=
    ((isCompact_univ_pi fun _ ↦ isCompact_Icc).prod
      (isCompact_univ_pi fun _ ↦ isCompact_Icc)).tendsto_subseq hbox
  have hlam'_lim : Tendsto (fun k ↦ lam (φ k)) atTop (𝓝 lam') :=
    continuous_fst.continuousAt.tendsto.comp hpair
  exact ⟨lam', mu', φ, hφ_mono, fun i ↦ (hlam'_box i (Set.mem_univ i)).1, fun i hi ↦
    tendsto_nhds_unique (tendsto_pi_nhds.mp hlam'_lim i)
      (tendsto_const_nhds.congr fun k ↦ by simp [hcompl (φ k) i hi]),
    hlam'_lim, continuous_snd.continuousAt.tendsto.comp hpair⟩

private lemma mem_polarLinearizedCone_of_tendsto_mem_frechetNormalCone {n m p : ℕ}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} {h : Fin p → EuclideanSpace ℝ (Fin n) → ℝ}
    {xStar w : EuclideanSpace ℝ (Fin n)}
    (hx : xStar ∈ (toNonlinearProgram (fun _ ↦ 0) g h).feasibleSet)
    (hg : ∀ i, ContDiffAt ℝ 1 (g i) xStar) (hh : ∀ j, ContDiffAt ℝ 1 (h j) xStar)
    (hmfcq : HasClassicalMFCQ g h xStar) {u v : ℕ → EuclideanSpace ℝ (Fin n)}
    (hu_mem : ∀ k, u k ∈ (toNonlinearProgram (fun _ ↦ 0) g h).feasibleSet)
    (hu_lim : Tendsto u atTop (𝓝 xStar)) (hv_lim : Tendsto v atTop (𝓝 w))
    (hv_mem : ∀ k, v k ∈ VariationalAnalysis.innerFrechetNormalCone
      (toNonlinearProgram (fun _ ↦ 0) g h).feasibleSet (u k)) :
    w ∈ polarLinearizedCone g h xStar := by
  classical
  have hmfcq_ev : ∀ᶠ y in 𝓝 xStar, (toNonlinearProgram (fun _ ↦ 0) g h).HasMFCQ y :=
    (hmfcq.toNonlinearProgram_hasMFCQ (fun _ ↦ 0)).eventually_of_contDiffAt
      (fun j ↦ (toNonlinearProgram_eqCon_apply g h j).symm ▸ hh j)
      (fun i ↦ (toNonlinearProgram_ineqCon_apply g h i).symm ▸ (hg i).neg)
  have hneg_ev : ∀ᶠ y in 𝓝 xStar, ∀ i : Fin m, i ∉ activeIneqSet g xStar → g i y < 0 :=
    Filter.eventually_all.mpr fun i ↦ if hi : i ∈ activeIneqSet g xStar then
      Eventually.of_forall fun _ h ↦ absurd hi h
    else ((hg i).continuousAt.tendsto.eventually (Iio_mem_nhds (lt_of_le_of_ne
      ((isFeasible_toNonlinearProgram_iff.mp hx).2 i)
      (mem_activeIneqSet_iff.not.mp hi)))).mono fun _ hy _ ↦ hy
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp (hu_lim.eventually
    ((Filter.eventually_all.mpr fun i ↦ (hg i).eventually (by norm_num)).and
      ((Filter.eventually_all.mpr fun j ↦ (hh j).eventually (by norm_num)).and
        (hmfcq_ev.and hneg_ev))))
  let u' := fun k ↦ u (k + K₀); let v' := fun k ↦ v (k + K₀)
  have hu'_lim : Tendsto u' atTop (𝓝 xStar) := hu_lim.comp (tendsto_add_atTop_nat K₀)
  have hv'_lim : Tendsto v' atTop (𝓝 w) := hv_lim.comp (tendsto_add_atTop_nat K₀)
  have hmult_step : ∀ k : ℕ, ∃ (lam : Fin m → ℝ) (mu : Fin p → ℝ), (∀ i, 0 ≤ lam i) ∧
      (∀ i, i ∉ activeIneqSet g xStar → lam i = 0) ∧
      v' k = ∑ i : Fin m, lam i • ∇ (g i) (u' k) + ∑ j : Fin p, mu j • ∇ (h j) (u' k) := fun k ↦ by
    obtain ⟨hgk, hhk, hmfcqk, hnegk⟩ := hK₀ (k + K₀) (Nat.le_add_left K₀ k)
    obtain ⟨lam, mu, hlam_nn, hcomp, hvk_eq⟩ := exists_kkt_multipliers_of_mem_innerFrechetNormalCone
      (hu_mem (k + K₀)) hgk hhk hmfcqk (hv_mem (k + K₀))
    exact ⟨lam, mu, hlam_nn,
      fun i hi ↦ (mul_eq_zero.mp (hcomp i)).resolve_right (ne_of_lt (hnegk i hi)), hvk_eq⟩
  choose lam mu hlam_nn hlam_compl hv'_eq using hmult_step
  let delta : ℕ → ℝ := fun k ↦ (∑ i : Fin m, lam k i) + (∑ j : Fin p, |mu k j|)
  have hdelta_nn : ∀ k, 0 ≤ delta k := fun k ↦
    add_nonneg (Finset.sum_nonneg fun i _ ↦ hlam_nn k i) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  have hle_delta : ∀ k, (∀ i, lam k i ≤ delta k) ∧ (∀ j, |mu k j| ≤ delta k) := fun k ↦
    ⟨fun i ↦ le_add_of_le_of_nonneg (Finset.single_le_sum (fun i' _ ↦ hlam_nn k i')
        (Finset.mem_univ i)) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _),
      fun j ↦ le_add_of_nonneg_of_le (Finset.sum_nonneg fun i' _ ↦ hlam_nn k i')
        (Finset.single_le_sum (f := fun j' : Fin p ↦ |mu k j'|)
          (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j))⟩
  have hdelta_bdd : ∃ B : ℝ, ∀ k : ℕ, delta k ≤ B := by
    by_contra hnot; push Not at hnot
    have hstep : ∀ M N : ℕ, ∃ k, M ≤ k ∧ (N : ℝ) + 1 ≤ delta k := fun M N ↦ by
      obtain ⟨k, hk⟩ := hnot ((∑ r ∈ Finset.range M, delta r) + (N : ℝ) + 1)
      refine ⟨k, by_contra fun hlt ↦ ?_,
        by linarith [Finset.sum_nonneg fun r (_ : r ∈ Finset.range M) ↦ hdelta_nn r]⟩
      linarith [Finset.single_le_sum (fun r _ ↦ hdelta_nn r) (Finset.mem_range.mpr (not_le.mp hlt))]
    choose next hnext_ge hnext_delta using hstep
    let φ : ℕ → ℕ := Nat.rec (next 0 0) fun k prev ↦ next (prev + 1) (k + 1)
    have hφ_mono : StrictMono φ :=
      strictMono_nat_of_lt_succ fun k ↦ Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (hnext_ge _ _)
    have hdelta_lb : ∀ k : ℕ, (k : ℝ) + 1 ≤ delta (φ k) := by
      rintro (_ | k)
      · simpa [φ] using hnext_delta 0 0
      · simpa [φ, Nat.cast_add, Nat.cast_one] using hnext_delta (φ k + 1) (k + 1)
    have hdelta_pos : ∀ k, 0 < delta (φ k) := fun k ↦ lt_of_lt_of_le (by positivity) (hdelta_lb k)
    let lamN : ℕ → Fin m → ℝ := fun k i ↦ lam (φ k) i / delta (φ k)
    let muN : ℕ → Fin p → ℝ := fun k j ↦ mu (φ k) j / delta (φ k)
    obtain ⟨lamBar, muBar, ρ, hρ_mono, hlamBar_nn, hlamBar_compl, hlamN_lim, hmuN_lim⟩ :=
      exists_subseq_tendsto_multiplier_box lamN muN 1
        (fun k i ↦ div_nonneg (hlam_nn (φ k) i) (hdelta_pos k).le)
        (fun k i ↦ div_le_one_of_le₀ ((hle_delta (φ k)).1 i) (hdelta_pos k).le)
        (fun k j ↦ by
          dsimp only [muN]; rw [abs_div, abs_of_pos (hdelta_pos k)]
          exact div_le_one_of_le₀ ((hle_delta (φ k)).2 j) (hdelta_pos k).le)
        (fun k i hi ↦ by simp [lamN, hlam_compl (φ k) i hi])
    have hbar_sum_one : (∑ i : Fin m, lamBar i) + (∑ j : Fin p, |muBar j|) = 1 :=
      tendsto_nhds_unique
        ((tendsto_finset_sum_nhds Finset.univ fun i _ ↦ tendsto_pi_nhds.mp hlamN_lim i).add
          (tendsto_finset_sum_nhds Finset.univ fun j _ ↦
            continuous_abs.continuousAt.tendsto.comp (tendsto_pi_nhds.mp hmuN_lim j)))
        (tendsto_const_nhds.congr fun k ↦ by
          have hd := hdelta_pos (ρ k)
          simp only [Function.comp_apply, lamN, muN, abs_div, abs_of_pos hd, ← Finset.sum_div,
            ← add_div]
          exact (div_self hd.ne').symm)
    have hlhs_zero : Tendsto (fun k ↦ (delta (φ (ρ k)))⁻¹ • v' (φ (ρ k))) atTop (𝓝 0) := by
      have hinv := Tendsto.inv_tendsto_atTop (tendsto_atTop_mono (fun k ↦ hdelta_lb (ρ k))
        ((tendsto_natCast_atTop_atTop.comp hρ_mono.tendsto_atTop).atTop_add tendsto_const_nhds))
      simpa using hinv.smul (hv'_lim.comp (hφ_mono.comp hρ_mono).tendsto_atTop)
    have hrhs_lim : Tendsto (fun k ↦ (delta (φ (ρ k)))⁻¹ • v' (φ (ρ k))) atTop
        (𝓝 (∑ i : Fin m, lamBar i • ∇ (g i) xStar + ∑ j : Fin p, muBar j • ∇ (h j) xStar)) :=
      Tendsto.congr' (Eventually.of_forall fun k ↦ by
          dsimp only [Function.comp_apply]; rw [hv'_eq (φ (ρ k)), smul_add, Finset.smul_sum,
            Finset.smul_sum]; simp only [lamN, muN, div_eq_inv_mul, mul_smul])
        (tendsto_grad_comb hg hh (hu'_lim.comp (hφ_mono.comp hρ_mono).tendsto_atTop)
          hlamN_lim hmuN_lim)
    obtain ⟨hli, d, hd_ineq, hd_eq⟩ := hasClassicalMFCQ_iff.mp hmfcq
    obtain ⟨hlamBar0, hmuBar0⟩ := posIndependent_active_eq_of_slater (J := Finset.univ)
      ⟨by simpa [gradSupport_def] using hli, d,
        mem_subspaceOfSupport_iff.mpr (Finset.subset_univ _), hd_ineq, hd_eq⟩
      hlamBar_nn hlamBar_compl
      (by simpa [gradSupport_def] using tendsto_nhds_unique hrhs_lim hlhs_zero)
    simp [hlamBar0, hmuBar0] at hbar_sum_one
  obtain ⟨B, hB⟩ := hdelta_bdd
  obtain ⟨lamStar, muStar, ψ, hψ_mono, hlamStar_nn, hlamStar_compl, hlamStar_lim, hmuStar_lim⟩ :=
    exists_subseq_tendsto_multiplier_box lam mu B hlam_nn
      (fun k i ↦ (hle_delta k).1 i |>.trans (hB k))
      (fun k j ↦ (hle_delta k).2 j |>.trans (hB k)) hlam_compl
  have hrhs_lim : Tendsto (fun k ↦ v' (ψ k)) atTop
      (𝓝 (∑ i : Fin m, lamStar i • ∇ (g i) xStar + ∑ j : Fin p, muStar j • ∇ (h j) xStar)) :=
    (tendsto_grad_comb hg hh (hu'_lim.comp hψ_mono.tendsto_atTop) hlamStar_lim
      hmuStar_lim).congr' (Eventually.of_forall fun k ↦ (hv'_eq (ψ k)).symm)
  exact mem_polarLinearizedCone_iff.mpr ⟨lamStar, muStar, hlamStar_nn, hlamStar_compl,
    tendsto_nhds_unique (hv'_lim.comp hψ_mono.tendsto_atTop) hrhs_lim⟩

/-- Equality $N_\Omega(x^*) = L_\Omega(x^*)^\circ$ under classical MFCQ (`main.tex:679`). -/
theorem innerLimitingNormalCone_feasibleSet_eq_polarLinearizedCone_of_hasClassicalMFCQ
    {n m p : ℕ} {g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {h : Fin p → EuclideanSpace ℝ (Fin n) → ℝ} {xStar : EuclideanSpace ℝ (Fin n)}
    (hx : xStar ∈ (toNonlinearProgram (fun _ ↦ 0) g h).feasibleSet)
    (hg : ∀ i, ContDiffAt ℝ 1 (g i) xStar) (hh : ∀ j, ContDiffAt ℝ 1 (h j) xStar)
    (hmfcq : HasClassicalMFCQ g h xStar) :
    VariationalAnalysis.innerLimitingNormalCone
        (toNonlinearProgram (fun _ ↦ 0) g h).feasibleSet xStar = polarLinearizedCone g h xStar := by
  refine Subset.antisymm (fun w hw ↦ ?_) (fun w hw ↦ ?_)
  · rw [VariationalAnalysis.mem_innerLimitingNormalCone_iff_exists_seq] at hw
    obtain ⟨u, v, hu_mem, hu_lim, hv_lim, hv_mem⟩ := hw
    exact mem_polarLinearizedCone_of_tendsto_mem_frechetNormalCone
      hx hg hh hmfcq hu_mem hu_lim hv_lim hv_mem
  · obtain ⟨lam, mu, hlam_nn, hcompl, hw_eq⟩ := mem_polarLinearizedCone_iff.mp hw
    refine VariationalAnalysis.innerFrechetNormalCone_subset_innerLimitingNormalCone _ _ ?_
    rw [VariationalAnalysis.mem_innerFrechetNormalCone_iff,
      (toNonlinearProgram (fun _ ↦ 0) g h).mem_frechetNormalCone_feasibleSet_iff_of_hasMFCQ hx
        (fun j ↦ (toNonlinearProgram_eqCon_apply g h j).symm ▸
          (hh j).hasStrictFDerivAt_fderiv one_ne_zero)
        (fun i ↦ (toNonlinearProgram_ineqCon_apply g h i).symm ▸
          ((hg i).neg).differentiableAt one_ne_zero)
        (hmfcq.toNonlinearProgram_hasMFCQ (fun _ ↦ 0))]
    refine ⟨-mu, lam, hlam_nn, fun i ↦ ?_, innerSL_eq_neg_kkt_iff.mpr (by simpa using hw_eq)⟩
    rw [toNonlinearProgram_ineqCon_apply]
    exact if hi : i ∈ activeIneqSet g xStar then by simp [mem_activeIneqSet_iff.mp hi]
      else by rw [hcompl i hi, zero_mul]

private lemma exists_subseq_const_of_finite {α : Type*} [Finite α] (f : ℕ → α) :
    ∃ (a : α) (φ : ℕ → ℕ), StrictMono φ ∧ ∀ k, f (φ k) = a := by
  obtain ⟨a, ha⟩ := Finite.exists_infinite_fiber f
  have hstep : ∀ N : ℕ, ∃ m > N, f m = a := fun N ↦ by
    obtain ⟨m, hm, h⟩ := (Set.infinite_coe_iff.mp ha).exists_gt N; exact ⟨m, h, hm⟩
  choose next hgt heq using hstep
  let φ : ℕ → ℕ := Nat.rec (next 0) fun _ p ↦ next p
  exact ⟨a, φ, strictMono_nat_of_lt_succ fun k ↦ hgt (φ k), by rintro (_ | k) <;> exact heq _⟩

private lemma innerFrechetNormalCone_antitone {n : ℕ} {A B : Set (EuclideanSpace ℝ (Fin n))}
    (hAB : A ⊆ B) {x v : EuclideanSpace ℝ (Fin n)} (hxA : x ∈ A)
    (hv : v ∈ VariationalAnalysis.innerFrechetNormalCone B x) :
    v ∈ VariationalAnalysis.innerFrechetNormalCone A x := by
  rw [VariationalAnalysis.mem_innerFrechetNormalCone_iff_exists_pos] at hv ⊢
  exact ⟨hxA, fun ε hε ↦ let ⟨δ, hδ, hb⟩ := hv.2 ε hε; ⟨δ, hδ, fun y hyA hd ↦ hb y (hAB hyA) hd⟩⟩

/-- Normal-cone intersection inclusion `\eqref{M-normal-cap}` (`main.tex:679`): under
`HasMaxCCMFCQ` at $x^* \in \Omega \cap S(n, s)$ with $s \le n$,
$N_{\Omega \cap S}(x^*) \subseteq L_\Omega(x^*)^\circ + N_S(x^*)$. -/
theorem innerLimitingNormalCone_inter_sparseSet_subset {n m p s : ℕ}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} {h : Fin p → EuclideanSpace ℝ (Fin n) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin n)} (hs : s ≤ n)
    (hx_feas : xStar ∈ (toNonlinearProgram (fun _ ↦ 0) g h).feasibleSet)
    (hx_sparse : xStar ∈ sparseSet n s) (hg : ∀ i, ContDiffAt ℝ 1 (g i) xStar)
    (hh : ∀ j, ContDiffAt ℝ 1 (h j) xStar) (hmfcq : HasMaxCCMFCQ s g h xStar) :
    VariationalAnalysis.innerLimitingNormalCone
        ((toNonlinearProgram (fun _ ↦ 0) g h).feasibleSet ∩ sparseSet n s) xStar ⊆
      polarLinearizedCone g h xStar +
        VariationalAnalysis.innerLimitingNormalCone (sparseSet n s) xStar := by
  classical
  intro w hw; rw [VariationalAnalysis.mem_innerLimitingNormalCone_iff_exists_seq] at hw
  obtain ⟨u, v, hu_mem, hu_lim, hv_lim, hv_mem⟩ := hw
  obtain ⟨J₀, φ, hφ_mono, hφ_supp⟩ := exists_subseq_const_of_finite (fun k ↦ supportSet (u k))
  have hx_sub_J₀ : supportSet xStar ⊆ J₀ := fun i hi ↦ by
    have hev : ∀ᶠ k in atTop, u (φ k) i ≠ 0 :=
      ((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i).continuousAt.tendsto.comp
        (hu_lim.comp hφ_mono.tendsto_atTop)).eventually
          (isOpen_ne.mem_nhds (mem_supportSet_iff.mp hi))
    obtain ⟨k, hk⟩ := hev.exists; rw [← hφ_supp k]; exact mem_supportSet_iff.mpr hk
  have hJ₀_card : J₀.card ≤ s := by
    rw [← hφ_supp 0, card_supportSet_eq_l0Norm]; exact mem_sparseSet_iff.mp (hu_mem (φ 0)).2
  obtain ⟨J, hJ₀J, hJcard⟩ := exists_superset_finset_card_eq hs hJ₀_card
  have hJ_max : J ∈ maximalSuperSupportFamily s xStar :=
    mem_maximalSuperSupportFamily_iff.mpr ⟨hx_sub_J₀.trans hJ₀J, hJcard⟩
  let e : Fin Jᶜ.card ≃ {k : Fin n // k ∈ Jᶜ} := (Finset.equivFin Jᶜ).symm
  let hExt : Fin (p + Jᶜ.card) → EuclideanSpace ℝ (Fin n) → ℝ := fun idx x ↦
    match finSumFinEquiv.symm idx with | Sum.inl j => h j x | Sum.inr r => x (e r).1
  have hfeas_eq : (toNonlinearProgram (fun _ ↦ 0) g hExt).feasibleSet =
      (toNonlinearProgram (fun _ ↦ 0) g h).feasibleSet ∩ subspaceOfSupport J := by
    ext x
    have hfa : (∀ idx, hExt idx x = 0) ↔ (∀ j, h j x = 0) ∧ (∀ r, x (e r).1 = 0) :=
      ⟨fun ha ↦ ⟨fun j ↦ by simpa [hExt] using ha (finSumFinEquiv (Sum.inl j)),
        fun r ↦ by simpa [hExt] using ha (finSumFinEquiv (Sum.inr r))⟩, fun ⟨hj, hr⟩ idx ↦ by
        rcases hidx : finSumFinEquiv.symm idx with j | r <;> simp [hExt, hidx, hj, hr]⟩
    simp only [Set.mem_inter_iff, Optimization.NonlinearProgram.mem_feasibleSet_iff,
      isFeasible_toNonlinearProgram_iff, mem_subspaceOfSupport_iff, Finset.subset_iff,
      mem_supportSet_iff, hfa]
    refine ⟨fun ⟨⟨hh_eq, hr_eq⟩, hg_le⟩ ↦ ⟨⟨hh_eq, hg_le⟩, fun k hxk ↦ ?_⟩,
      fun ⟨⟨hh_eq, hg_le⟩, hxJ⟩ ↦ ⟨⟨hh_eq, fun r ↦ ?_⟩, hg_le⟩⟩
    · by_contra hkJ; exact hxk (by simpa using hr_eq (e.symm ⟨k, Finset.mem_compl.mpr hkJ⟩))
    · by_contra hne; exact Finset.mem_compl.mp (e r).2 (hxJ hne)
  have hx_ext : xStar ∈ (toNonlinearProgram (fun _ ↦ 0) g hExt).feasibleSet := by
    rw [hfeas_eq]; exact ⟨hx_feas, mem_subspaceOfSupport_iff.mpr (hx_sub_J₀.trans hJ₀J)⟩
  have hhExt_smooth : ∀ idx : Fin (p + Jᶜ.card), ContDiffAt ℝ 1 (hExt idx) xStar := fun idx ↦ by
    dsimp only [hExt]; rcases finSumFinEquiv.symm idx with j | r
    · exact hh j
    · exact ((PiLp.proj (2 : ENNReal) (fun _ : Fin n ↦ ℝ)
        (e r).1).toContinuousLinearMap.contDiff (𝕜 := ℝ) (n := 1)).contDiffAt
  have hgrad_inl : ∀ j : Fin p, ∇ (hExt (finSumFinEquiv (Sum.inl j))) xStar = ∇ (h j) xStar :=
    fun j ↦ by rw [show hExt (finSumFinEquiv (Sum.inl j)) = h j by ext x; simp [hExt]]
  have hgrad_inr : ∀ r : Fin Jᶜ.card,
      ∇ (hExt (finSumFinEquiv (Sum.inr r))) xStar = EuclideanSpace.single (e r).1 (1 : ℝ) :=
    fun r ↦ by rw [show hExt (finSumFinEquiv (Sum.inr r)) = fun x ↦ x (e r).1 by
      ext x; simp [hExt], gradient_coord_apply]
  have hmfcq_ext : HasClassicalMFCQ g hExt xStar := by
    obtain ⟨_, d, hdJ, hd_ineq, hd_eq⟩ := (hasMaxCCMFCQ_iff.mp hmfcq) J hJ_max
    rw [hasClassicalMFCQ_iff]
    refine ⟨Fintype.linearIndependent_iff.mpr fun c hc idx ↦ ?_, d, hd_ineq, fun idx ↦ ?_⟩
    · rw [← finSumFinEquiv.sum_comp (fun i ↦ c i • ∇ (hExt i) xStar), Fintype.sum_sum_type] at hc
      simp_rw [hgrad_inl, hgrad_inr] at hc
      let gamma : Fin n → ℝ := fun k ↦
        if hk : k ∈ Jᶜ then c (finSumFinEquiv (Sum.inr (e.symm ⟨k, hk⟩))) else 0
      have hgam : ∀ r : Fin Jᶜ.card, gamma (e r).1 = c (finSumFinEquiv (Sum.inr r)) := fun r ↦ by
        dsimp only [gamma]; split_ifs with hk <;> [rw [e.symm_apply_apply]; exact absurd (e r).2 hk]
      have hgamma_eq : ∑ r : Fin Jᶜ.card,
            c (finSumFinEquiv (Sum.inr r)) • EuclideanSpace.single (e r).1 (1 : ℝ) =
          ∑ k ∈ Jᶜ, gamma k • EuclideanSpace.single k (1 : ℝ) := by
        rw [← Finset.sum_coe_sort Jᶜ]; exact Fintype.sum_equiv e _ _ fun r ↦ by rw [hgam r]
      obtain ⟨_, hmu0, hgam0⟩ := hmfcq.posIndependent_full_basis_fullGrad hJ_max
        (fun _ ↦ le_rfl) (fun _ _ ↦ rfl) (by
          rw [← hgamma_eq]; simpa only [zero_smul, Finset.sum_const_zero, zero_add] using hc)
      obtain ⟨j | r, rfl⟩ := finSumFinEquiv.surjective idx <;>
        [exact hmu0 j; exact (hgam r).symm ▸ hgam0 (e r).1 (e r).2]
    · obtain ⟨j | r, rfl⟩ := finSumFinEquiv.surjective idx
      · rw [hgrad_inl]; exact hd_eq j
      · rw [hgrad_inr, EuclideanSpace.inner_single_left, RCLike.conj_to_real, one_mul]
        exact by_contra fun hne ↦ Finset.mem_compl.mp (e r).2
          ((mem_subspaceOfSupport_iff.mp hdJ) (mem_supportSet_iff.mpr hne))
  have hsub_feas : (toNonlinearProgram (fun _ ↦ 0) g hExt).feasibleSet ⊆
      (toNonlinearProgram (fun _ ↦ 0) g h).feasibleSet ∩ sparseSet n s := by
    rw [hfeas_eq]; refine Set.inter_subset_inter_right _ fun x hxJ ↦ ?_
    rw [mem_sparseSet_iff, ← card_supportSet_eq_l0Norm]
    exact (Finset.card_le_card (mem_subspaceOfSupport_iff.mp hxJ)).trans hJcard.le
  have huφ_mem : ∀ k : ℕ, u (φ k) ∈ (toNonlinearProgram (fun _ ↦ 0) g hExt).feasibleSet := fun k ↦
    by rw [hfeas_eq]; exact ⟨(hu_mem (φ k)).1,
      mem_subspaceOfSupport_iff.mpr (by rw [hφ_supp k]; exact hJ₀J)⟩
  have hw_ext := mem_polarLinearizedCone_of_tendsto_mem_frechetNormalCone hx_ext hg hhExt_smooth
    hmfcq_ext huφ_mem (hu_lim.comp hφ_mono.tendsto_atTop) (hv_lim.comp hφ_mono.tendsto_atTop)
    fun k ↦ innerFrechetNormalCone_antitone hsub_feas (huφ_mem k) (hv_mem (φ k))
  rw [mem_polarLinearizedCone_iff] at hw_ext
  obtain ⟨lam, muExt, hlam_nn, hlam_compl, hw_eq⟩ := hw_ext
  rw [← finSumFinEquiv.sum_comp (fun idx ↦ muExt idx • ∇ (hExt idx) xStar),
    Fintype.sum_sum_type] at hw_eq
  simp_rw [hgrad_inl, hgrad_inr] at hw_eq
  let vS := ∑ r : Fin Jᶜ.card,
    muExt (finSumFinEquiv (Sum.inr r)) • EuclideanSpace.single (e r).1 (1 : ℝ)
  have hvS_sub : vS ∈ subspaceOfSupport Jᶜ := mem_subspaceOfSupport_iff.mpr fun k hk ↦ by
    rw [mem_supportSet_iff] at hk; by_contra hkc
    have h0 : ⟪vS, EuclideanSpace.single k (1 : ℝ)⟫_ℝ = 0 := by
      simp only [vS, sum_inner, EuclideanSpace.inner_single_right]
      exact Finset.sum_eq_zero fun r _ ↦ by
        simp [EuclideanSpace.single, show k ≠ (e r).1 from fun hval ↦ hkc (hval ▸ (e r).2)]
    exact hk (by simpa [EuclideanSpace.inner_single_right] using h0)
  rw [show w = (∑ i : Fin m, lam i • ∇ (g i) xStar +
      ∑ j : Fin p, muExt (finSumFinEquiv (Sum.inl j)) • ∇ (h j) xStar) + vS by
    dsimp only [vS]; rw [hw_eq]; abel]
  exact Set.add_mem_add (mem_polarLinearizedCone_iff.mpr
    ⟨lam, fun j ↦ muExt (finSumFinEquiv (Sum.inl j)), hlam_nn, hlam_compl, rfl⟩)
    (by rw [innerLimitingNormalCone_sparseSet_eq_iUnion hs hx_sparse]
        exact Set.mem_iUnion₂.mpr ⟨J, hJ_max, hvS_sub⟩)

/-- Normal-cone intersection inclusion `\eqref{M-normal-cap}` (`main.tex:679`) under `HasCCMFCQ`
for all $s \in \mathbb{N}$ (handling $s > n$ via `sparseSet n s = Set.univ`). -/
theorem innerLimitingNormalCone_inter_sparseSet_subset_of_hasCCMFCQ {n m p s : ℕ}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} {h : Fin p → EuclideanSpace ℝ (Fin n) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin n)}
    (hx_feas : xStar ∈ (toNonlinearProgram (fun _ ↦ 0) g h).feasibleSet)
    (hx_sparse : xStar ∈ sparseSet n s) (hg : ∀ i, ContDiffAt ℝ 1 (g i) xStar)
    (hh : ∀ j, ContDiffAt ℝ 1 (h j) xStar) (hmfcq : HasCCMFCQ s g h xStar) :
    VariationalAnalysis.innerLimitingNormalCone
        ((toNonlinearProgram (fun _ ↦ 0) g h).feasibleSet ∩ sparseSet n s) xStar ⊆
      polarLinearizedCone g h xStar +
        VariationalAnalysis.innerLimitingNormalCone (sparseSet n s) xStar := by
  by_cases hs : s ≤ n
  · exact innerLimitingNormalCone_inter_sparseSet_subset
      hs hx_feas hx_sparse hg hh hmfcq.hasMaxCCMFCQ
  · have hsparse_univ : sparseSet n s = Set.univ := by
      ext x; simp only [mem_sparseSet_iff, Set.mem_univ, iff_true, ← card_supportSet_eq_l0Norm]
      exact (by simpa using (supportSet x).card_le_univ : (supportSet x).card ≤ n).trans (by omega)
    intro w hw
    rw [hsparse_univ, Set.inter_univ,
      innerLimitingNormalCone_feasibleSet_eq_polarLinearizedCone_of_hasClassicalMFCQ
        hx_feas hg hh (hmfcq.hasClassicalMFCQ hx_sparse)] at hw
    have h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈
        VariationalAnalysis.innerLimitingNormalCone (sparseSet n s) xStar := by
      rw [hsparse_univ, VariationalAnalysis.innerLimitingNormalCone_univ]; exact Set.mem_singleton 0
    simpa only [add_zero] using Set.add_mem_add hw h0

end NormalConeCalculus

end Papers.arxiv_2605_16687
