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

public import Papers.arxiv_2605_16687.CardinalityPenalty.ConstraintQualifications

import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Cardinality-Constrained Optimality Conditions and Exact $\ell_1$ Penalization

Formalizes Sections 3.1–3.2 of `arXiv:2605.16687` (`main.tex:683-766`):
- First-order M-stationarity and full-support S-stationarity via `\eqref{M-normal-cap}`
  (Theorem 3.1, `main.tex:683-693`);
- CC-MFCQ implies CC-pseudonormality (`main.tex:700-706`);
- Exact $\ell_1$ penalization over $S(n, s)$ under CC-pseudonormality (Theorem 3.2,
  `main.tex:716-766`).

## Main declarations

- `exists_mStationary_of_isLocalMinOn_hasMaxCCMFCQ`, `exists_mStationary_of_isLocalMinOn_hasCCMFCQ`,
  `exists_sStationary_of_isLocalMinOn_hasMaxCCMFCQ_of_card_eq`,
  `exists_sStationary_of_isLocalMinOn_hasCCMFCQ_of_card_eq`: Theorem 3.1 M- and S-stationarity.
- `HasMaxCCMFCQ.isCCPseudonormal`, `HasCCMFCQ.isCCPseudonormal`: CC-MFCQ implies
  CC-pseudonormality.
- `exists_exactPenalty_sparseSet_of_isCCPseudonormal`: Theorem 3.2 exact $\ell_1$ penalization.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2605.16687`), Sections 3.1–3.2
(`main.tex:683-766`).
-/

public section

open Filter Set Finset
open scoped Topology BigOperators Gradient InnerProductSpace NNReal Pointwise

namespace Papers.arxiv_2605_16687

/-! ### 1. Coordinate Restriction Linear Maps -/

section RestrictionHelpers

private def restrictSupportLM {n : ℕ} (J : Finset (Fin n)) :
    EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
  ⟨⟨restrictSupport J, restrictSupport_add J⟩, restrictSupport_smul J⟩

private noncomputable def restrictSupportCLM {n : ℕ} (J : Finset (Fin n)) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (restrictSupportLM J).toContinuousLinearMap

private lemma restrictSupportCLM_apply {n : ℕ} (J : Finset (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : restrictSupportCLM J x = restrictSupport J x := rfl

private lemma restrictSupport_eq_zero_of_mem_compl {n : ℕ} {J : Finset (Fin n)}
    {v : EuclideanSpace ℝ (Fin n)} (hv : v ∈ subspaceOfSupport Jᶜ) :
    restrictSupport J v = 0 := by
  ext i; simp only [restrictSupport_apply, PiLp.zero_apply]
  split_ifs with hi
  · by_contra hvi
    exact Finset.mem_compl.mp ((mem_subspaceOfSupport_iff.mp hv) (mem_supportSet_iff.mpr hvi)) hi
  · rfl

end RestrictionHelpers

/-! ### 2. First-Order M- and S-Stationarity (Theorem 3.1) -/

section Theorem3_1

private lemma feasibleSet_toNonlinearProgram_eq {n m p : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (h : Fin p → EuclideanSpace ℝ (Fin n) → ℝ) :
    (toNonlinearProgram f g h).feasibleSet =
      (toNonlinearProgram (fun _ ↦ 0) g h).feasibleSet := by
  ext x
  simp only [Optimization.NonlinearProgram.mem_feasibleSet_iff, isFeasible_toNonlinearProgram_iff]

private lemma neg_grad_mem_innerLimitingNormalCone_of_isLocalMinOn {n : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin n)} (hx : xStar ∈ S) (hmin : IsLocalMinOn f S xStar)
    (hf : ContDiffAt ℝ 1 f xStar) :
    -∇ f xStar ∈ VariationalAnalysis.innerLimitingNormalCone S xStar := by
  have heq : InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (∇ f xStar) =
      innerSL ℝ (∇ f xStar) := by ext w; simp [innerSL_apply_apply]
  have hf' : HasFDerivAt f (innerSL ℝ (∇ f xStar)) xStar :=
    heq ▸ (hf.differentiableAt one_ne_zero).hasGradientAt.hasFDerivAt
  refine VariationalAnalysis.innerFrechetNormalCone_subset_innerLimitingNormalCone S xStar ?_
  rw [VariationalAnalysis.mem_innerFrechetNormalCone_iff, map_neg]
  exact VariationalAnalysis.neg_mem_frechetNormalCone_of_isLocalMinOn_hasFDerivAt hx hmin hf'

private lemma exists_mStationary_of_normalCone_subset {n m p s : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {h : Fin p → EuclideanSpace ℝ (Fin n) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin n)}
    (hx_feas : xStar ∈ (toNonlinearProgram f g h).feasibleSet)
    (hx_sparse : xStar ∈ sparseSet n s)
    (hmin : IsLocalMinOn f ((toNonlinearProgram f g h).feasibleSet ∩ sparseSet n s) xStar)
    (hf : ContDiffAt ℝ 1 f xStar)
    (hsub : VariationalAnalysis.innerLimitingNormalCone
        ((toNonlinearProgram (fun _ ↦ 0) g h).feasibleSet ∩ sparseSet n s) xStar ⊆
      polarLinearizedCone g h xStar +
        VariationalAnalysis.innerLimitingNormalCone (sparseSet n s) xStar) :
    ∃ (lam : Fin m → ℝ) (mu : Fin p → ℝ),
      (∀ i, 0 ≤ lam i) ∧ (∀ i, lam i * g i xStar = 0) ∧
        -∇ f xStar - ∑ i : Fin m, lam i • ∇ (g i) xStar -
          ∑ j : Fin p, mu j • ∇ (h j) xStar ∈
          VariationalAnalysis.innerLimitingNormalCone (sparseSet n s) xStar := by
  rw [feasibleSet_toNonlinearProgram_eq f g h] at hx_feas hmin
  obtain ⟨u, hu, v, hv, huv⟩ := Set.mem_add.mp
    (hsub (neg_grad_mem_innerLimitingNormalCone_of_isLocalMinOn ⟨hx_feas, hx_sparse⟩ hmin hf))
  obtain ⟨lam, mu, hlam_nn, hcompl, rfl⟩ := mem_polarLinearizedCone_iff.mp hu
  refine ⟨lam, mu, hlam_nn, fun i ↦ ?_, ?_⟩
  · by_cases hi : i ∈ activeIneqSet g xStar
    · rw [mem_activeIneqSet_iff.mp hi, mul_zero]
    · rw [hcompl i hi, zero_mul]
  · rwa [show -∇ f xStar - ∑ i : Fin m, lam i • ∇ (g i) xStar -
      ∑ j : Fin p, mu j • ∇ (h j) xStar = v by rw [← huv]; abel]

/-- **Theorem 3.1 (M-stationarity under `HasMaxCCMFCQ`)** (`main.tex:683-693`): at a local
minimizer $x^* \in \Omega \cap S(n, s)$ with $s \le n$ satisfying `HasMaxCCMFCQ`, there exist
multipliers $\lambda^* \ge 0$ and $\mu^*$ with $\lambda^*_i g_i(x^*) = 0$ and
$-\nabla f(x^*) - \sum_i \lambda^*_i \nabla g_i(x^*) - \sum_j \mu^*_j \nabla h_j(x^*) \in
N_S(x^*)$. -/
theorem exists_mStationary_of_isLocalMinOn_hasMaxCCMFCQ {n m p s : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {h : Fin p → EuclideanSpace ℝ (Fin n) → ℝ} {xStar : EuclideanSpace ℝ (Fin n)} (hs : s ≤ n)
    (hx_feas : xStar ∈ (toNonlinearProgram f g h).feasibleSet)
    (hx_sparse : xStar ∈ sparseSet n s)
    (hmin : IsLocalMinOn f ((toNonlinearProgram f g h).feasibleSet ∩ sparseSet n s) xStar)
    (hf : ContDiffAt ℝ 1 f xStar) (hg : ∀ i, ContDiffAt ℝ 1 (g i) xStar)
    (hh : ∀ j, ContDiffAt ℝ 1 (h j) xStar) (hmfcq : HasMaxCCMFCQ s g h xStar) :
    ∃ (lam : Fin m → ℝ) (mu : Fin p → ℝ),
      (∀ i, 0 ≤ lam i) ∧ (∀ i, lam i * g i xStar = 0) ∧
        -∇ f xStar - ∑ i : Fin m, lam i • ∇ (g i) xStar -
          ∑ j : Fin p, mu j • ∇ (h j) xStar ∈
          VariationalAnalysis.innerLimitingNormalCone (sparseSet n s) xStar :=
  exists_mStationary_of_normalCone_subset hx_feas hx_sparse hmin hf
    (innerLimitingNormalCone_inter_sparseSet_subset hs
      (by rwa [← feasibleSet_toNonlinearProgram_eq f g h]) hx_sparse hg hh hmfcq)

/-- **Theorem 3.1 (M-stationarity under `HasCCMFCQ`)** (`main.tex:683-693`): at a local
minimizer $x^* \in \Omega \cap S(n, s)$ satisfying `HasCCMFCQ`, M-stationarity holds for all
$s \in \mathbb{N}$. -/
theorem exists_mStationary_of_isLocalMinOn_hasCCMFCQ {n m p s : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {h : Fin p → EuclideanSpace ℝ (Fin n) → ℝ} {xStar : EuclideanSpace ℝ (Fin n)}
    (hx_feas : xStar ∈ (toNonlinearProgram f g h).feasibleSet)
    (hx_sparse : xStar ∈ sparseSet n s)
    (hmin : IsLocalMinOn f ((toNonlinearProgram f g h).feasibleSet ∩ sparseSet n s) xStar)
    (hf : ContDiffAt ℝ 1 f xStar) (hg : ∀ i, ContDiffAt ℝ 1 (g i) xStar)
    (hh : ∀ j, ContDiffAt ℝ 1 (h j) xStar) (hmfcq : HasCCMFCQ s g h xStar) :
    ∃ (lam : Fin m → ℝ) (mu : Fin p → ℝ),
      (∀ i, 0 ≤ lam i) ∧ (∀ i, lam i * g i xStar = 0) ∧
        -∇ f xStar - ∑ i : Fin m, lam i • ∇ (g i) xStar -
          ∑ j : Fin p, mu j • ∇ (h j) xStar ∈
          VariationalAnalysis.innerLimitingNormalCone (sparseSet n s) xStar :=
  exists_mStationary_of_normalCone_subset hx_feas hx_sparse hmin hf
    (innerLimitingNormalCone_inter_sparseSet_subset_of_hasCCMFCQ
      (by rwa [← feasibleSet_toNonlinearProgram_eq f g h]) hx_sparse hg hh hmfcq)

/-- **Theorem 3.1 (S-stationarity at full support under `HasMaxCCMFCQ`)** (`main.tex:683-693`):
when $|\Gamma(x^*)| = s$, the normal cone inclusion holds in $\widehat{N}_S(x^*)$. -/
theorem exists_sStationary_of_isLocalMinOn_hasMaxCCMFCQ_of_card_eq {n m p s : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {h : Fin p → EuclideanSpace ℝ (Fin n) → ℝ} {xStar : EuclideanSpace ℝ (Fin n)}
    (hx_feas : xStar ∈ (toNonlinearProgram f g h).feasibleSet)
    (hx_sparse : xStar ∈ sparseSet n s) (hcard : (supportSet xStar).card = s)
    (hmin : IsLocalMinOn f ((toNonlinearProgram f g h).feasibleSet ∩ sparseSet n s) xStar)
    (hf : ContDiffAt ℝ 1 f xStar) (hg : ∀ i, ContDiffAt ℝ 1 (g i) xStar)
    (hh : ∀ j, ContDiffAt ℝ 1 (h j) xStar) (hmfcq : HasMaxCCMFCQ s g h xStar) :
    ∃ (lam : Fin m → ℝ) (mu : Fin p → ℝ),
      (∀ i, 0 ≤ lam i) ∧ (∀ i, lam i * g i xStar = 0) ∧
        -∇ f xStar - ∑ i : Fin m, lam i • ∇ (g i) xStar -
          ∑ j : Fin p, mu j • ∇ (h j) xStar ∈
          VariationalAnalysis.innerFrechetNormalCone (sparseSet n s) xStar := by
  have hs : s ≤ n := by rw [← hcard]; simpa using (supportSet xStar).card_le_univ
  obtain ⟨lam, mu, hlam_nn, hcomp, hmem⟩ :=
    exists_mStationary_of_isLocalMinOn_hasMaxCCMFCQ hs hx_feas hx_sparse hmin hf hg hh hmfcq
  rw [innerLimitingNormalCone_sparseSet_eq_of_card_eq hx_sparse hcard,
    ← innerFrechetNormalCone_sparseSet_eq_of_card_eq hx_sparse hcard] at hmem
  exact ⟨lam, mu, hlam_nn, hcomp, hmem⟩

/-- **Theorem 3.1 (S-stationarity at full support under `HasCCMFCQ`)** (`main.tex:683-693`):
when $|\Gamma(x^*)| = s$, the normal cone inclusion holds in $\widehat{N}_S(x^*)$. -/
theorem exists_sStationary_of_isLocalMinOn_hasCCMFCQ_of_card_eq {n m p s : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {h : Fin p → EuclideanSpace ℝ (Fin n) → ℝ} {xStar : EuclideanSpace ℝ (Fin n)}
    (hx_feas : xStar ∈ (toNonlinearProgram f g h).feasibleSet)
    (hx_sparse : xStar ∈ sparseSet n s) (hcard : (supportSet xStar).card = s)
    (hmin : IsLocalMinOn f ((toNonlinearProgram f g h).feasibleSet ∩ sparseSet n s) xStar)
    (hf : ContDiffAt ℝ 1 f xStar) (hg : ∀ i, ContDiffAt ℝ 1 (g i) xStar)
    (hh : ∀ j, ContDiffAt ℝ 1 (h j) xStar) (hmfcq : HasCCMFCQ s g h xStar) :
    ∃ (lam : Fin m → ℝ) (mu : Fin p → ℝ),
      (∀ i, 0 ≤ lam i) ∧ (∀ i, lam i * g i xStar = 0) ∧
        -∇ f xStar - ∑ i : Fin m, lam i • ∇ (g i) xStar -
          ∑ j : Fin p, mu j • ∇ (h j) xStar ∈
          VariationalAnalysis.innerFrechetNormalCone (sparseSet n s) xStar :=
  exists_sStationary_of_isLocalMinOn_hasMaxCCMFCQ_of_card_eq
    hx_feas hx_sparse hcard hmin hf hg hh hmfcq.hasMaxCCMFCQ

end Theorem3_1

/-! ### 3. CC-MFCQ Implies CC-Pseudonormality (`main.tex:700-706`) -/

section CCPseudonormality

/-- `HasMaxCCMFCQ` at $x^* \in S(n, s)$ with $s \le n$ implies CC-pseudonormality
(`main.tex:700-706`). -/
theorem HasMaxCCMFCQ.isCCPseudonormal {n m p s : ℕ}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} {h : Fin p → EuclideanSpace ℝ (Fin n) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin n)} (hs : s ≤ n) (hx : xStar ∈ sparseSet n s)
    (hmfcq : HasMaxCCMFCQ s g h xStar) : IsCCPseudonormal s g h xStar := by
  rw [isCCPseudonormal_def]
  rintro ⟨lam, mu, seq, _, hstat, hlam_nonneg, hlam_compl, _, hpos⟩
  rw [innerLimitingNormalCone_sparseSet_eq_iUnion hs hx] at hstat
  obtain ⟨J, hJ_mem, hres_J⟩ := Set.mem_iUnion₂.mp hstat
  have hproj : restrictSupportLM J
      (-(∑ i : Fin m, lam i • ∇ (g i) xStar + ∑ j : Fin p, mu j • ∇ (h j) xStar)) = 0 :=
    restrictSupport_eq_zero_of_mem_compl hres_J
  rw [map_neg, map_add, map_sum, map_sum, neg_eq_zero] at hproj
  have hsum_J : ∑ i : Fin m, lam i • gradSupport J (g i) xStar +
      ∑ j : Fin p, mu j • gradSupport J (h j) xStar = 0 := by
    simpa only [restrictSupportLM, LinearMap.coe_mk, AddHom.coe_mk, restrictSupport_smul,
      gradSupport_def] using hproj
  obtain ⟨hlam_zero, hmu_zero⟩ :=
    hmfcq.posIndependent_active_eq hJ_mem hlam_nonneg hlam_compl hsum_J
  have h0 := hpos 0
  simp [hlam_zero, hmu_zero] at h0

/-- CC-MFCQ at $x^* \in S(n, s)$ implies CC-pseudonormality (`main.tex:700-706`). -/
theorem HasCCMFCQ.isCCPseudonormal {n m p s : ℕ}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} {h : Fin p → EuclideanSpace ℝ (Fin n) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin n)} (hx : xStar ∈ sparseSet n s)
    (hmfcq : HasCCMFCQ s g h xStar) : IsCCPseudonormal s g h xStar := by
  by_cases hs : s ≤ n
  · exact hmfcq.hasMaxCCMFCQ.isCCPseudonormal hs hx
  · rw [isCCPseudonormal_def]
    rintro ⟨lam, mu, seq, _, hstat, hlam_nonneg, hlam_compl, hseq_lim, hpos⟩
    have hsparse_univ : sparseSet n s = Set.univ := by
      ext x
      simp only [mem_sparseSet_iff, Set.mem_univ, iff_true, ← card_supportSet_eq_l0Norm]
      exact (by simpa using (supportSet x).card_le_univ : (supportSet x).card ≤ n).trans (by omega)
    rw [hsparse_univ, VariationalAnalysis.innerLimitingNormalCone_univ, Set.mem_singleton_iff]
      at hstat
    exact (isClassicalPseudonormal_def g h xStar).mp
      (hmfcq.hasClassicalMFCQ hx).isClassicalPseudonormal
      ⟨lam, mu, seq, hstat, hlam_nonneg, hlam_compl, hseq_lim, hpos⟩

end CCPseudonormality

/-! ### 4. Exact $\ell_1$ Penalization Under CC-Pseudonormality (Theorem 3.2) -/

section Theorem3_2

private lemma continuousAt_grad_of_contDiffAt {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hφ : ContDiffAt ℝ 1 φ x) : ContinuousAt (∇ φ) x :=
  ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.tendsto _).comp
    (by simpa using hφ.fderiv_right (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1) :
      ContDiffAt ℝ 0 (fderiv ℝ φ) x).continuousAt

private lemma gradient_comp_restrictSupport {n : ℕ} (J : Finset (Fin n))
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hφ : DifferentiableAt ℝ φ (restrictSupport J x)) :
    ∇ (fun y ↦ φ (restrictSupport J y)) x = restrictSupport J (∇ φ (restrictSupport J x)) := by
  have heq : (fun y ↦ φ (restrictSupport J y)) = φ ∘ (restrictSupportCLM J) := rfl
  have hderiv : HasFDerivAt (fun y ↦ φ (restrictSupport J y))
      ((fderiv ℝ φ (restrictSupport J x)).comp (restrictSupportCLM J)) x := by
    rw [heq]; exact hφ.hasFDerivAt.comp x (restrictSupportCLM J).hasFDerivAt
  rw [hderiv.hasGradientAt.gradient]
  apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).injective; ext v
  simp only [InnerProductSpace.toDual_symm_apply, ContinuousLinearMap.comp_apply,
    restrictSupportCLM_apply, InnerProductSpace.toDual_apply_apply]
  rw [← InnerProductSpace.toDual_symm_apply (𝕜 := ℝ)]
  exact (inner_restrictSupport_right J (∇ φ (restrictSupport J x)) v).trans
    (inner_restrictSupport_left J (∇ φ (restrictSupport J x)) v).symm

private lemma exists_penaltySubgrad_neg_mem_limitingNormalCone_sparseSet {n m p s : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → ℝ} {g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {h : Fin p → EuclideanSpace ℝ (Fin n) → ℝ} {tau : ℝ} (htau : 0 < tau)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ sparseSet n s)
    (hF : DifferentiableAt ℝ F x) (hg : ∀ i, DifferentiableAt ℝ (g i) x)
    (hh : ∀ j, DifferentiableAt ℝ (h j) x)
    (hmin : IsLocalMinOn (exactPenaltyObj F g h tau) (sparseSet n s) x) :
    ∃ (alpha : Fin m → ℝ) (beta : Fin p → ℝ),
      (∀ i, 0 ≤ alpha i ∧ alpha i ≤ 1 ∧ (0 < g i x → alpha i = 1) ∧
        (g i x < 0 → alpha i = 0)) ∧
      (∀ j, -1 ≤ beta j ∧ beta j ≤ 1 ∧ (0 < h j x → beta j = 1) ∧
        (h j x < 0 → beta j = -1)) ∧
      -(∇ F x + tau • (∑ i : Fin m, alpha i • ∇ (g i) x + ∑ j : Fin p, beta j • ∇ (h j) x)) ∈
        VariationalAnalysis.innerLimitingNormalCone (sparseSet n s) x := by
  by_cases hs : s ≤ n
  · obtain ⟨J, hxJ, hJcard⟩ := exists_superset_finset_card_eq hs
      (by rw [card_supportSet_eq_l0Norm]; exact mem_sparseSet_iff.mp hx)
    have hPx : restrictSupport J x = x := restrictSupport_eq_self_of_supportSet_subset hxJ
    have hP_mem : ∀ z, restrictSupport J z ∈ sparseSet n s := fun z ↦ by
      rw [mem_sparseSet_iff, ← card_supportSet_eq_l0Norm]
      exact (Finset.card_le_card (supportSet_restrictSupport_subset J z)).trans hJcard.le
    have hloc_P : IsLocalMin
        (exactPenaltyObj (fun y ↦ F (restrictSupport J y))
          (fun i y ↦ g i (restrictSupport J y))
          (fun j y ↦ h j (restrictSupport J y)) tau) x := by
      have hmin' : IsLocalMinOn (exactPenaltyObj F g h tau) (sparseSet n s)
          (restrictSupportCLM J x) := by rw [restrictSupportCLM_apply, hPx]; exact hmin
      refine (((restrictSupportCLM J).continuous.tendsto x).eventually
        (eventually_nhdsWithin_iff.mp hmin')).mono fun z hz ↦ ?_
      have hle : exactPenaltyObj F g h tau (restrictSupport J x) ≤
          exactPenaltyObj F g h tau (restrictSupport J z) := by
        rw [← restrictSupportCLM_apply, ← restrictSupportCLM_apply]
        exact hz (hP_mem z)
      simpa only [exactPenaltyObj_def, constraintViolation_def, hPx] using hle
    have hdiff_P : DifferentiableAt ℝ (restrictSupport J) x :=
      (restrictSupportCLM J).differentiableAt
    have hFx : DifferentiableAt ℝ F (restrictSupport J x) := by rw [hPx]; exact hF
    have hgx : ∀ i, DifferentiableAt ℝ (g i) (restrictSupport J x) := fun i ↦ by
      rw [hPx]; exact hg i
    have hhx : ∀ j, DifferentiableAt ℝ (h j) (restrictSupport J x) := fun j ↦ by
      rw [hPx]; exact hh j
    have hpen := exists_isPenaltySubgrad_zero_of_isLocalMin htau
      (hFx.comp x hdiff_P) (fun i ↦ (hgx i).comp x hdiff_P)
      (fun j ↦ (hhx j).comp x hdiff_P) hloc_P
    rw [isPenaltySubgrad_def] at hpen
    obtain ⟨alpha, beta, ha, hb, hstat⟩ := hpen
    simp only [Function.comp_apply, hPx] at ha hb
    change 0 = ∇ (fun y ↦ F (restrictSupport J y)) x + tau •
      (∑ i : Fin m, alpha i • ∇ (fun y ↦ g i (restrictSupport J y)) x +
       ∑ j : Fin p, beta j • ∇ (fun y ↦ h j (restrictSupport J y)) x) at hstat
    rw [gradient_comp_restrictSupport J hFx, hPx] at hstat
    have hg_grad : ∀ i : Fin m,
        ∇ (fun y ↦ g i (restrictSupport J y)) x = restrictSupport J (∇ (g i) x) :=
      fun i ↦ by rw [gradient_comp_restrictSupport J (hgx i), hPx]
    have hh_grad : ∀ j : Fin p,
        ∇ (fun y ↦ h j (restrictSupport J y)) x = restrictSupport J (∇ (h j) x) :=
      fun j ↦ by rw [gradient_comp_restrictSupport J (hhx j), hPx]
    simp only [hg_grad, hh_grad] at hstat
    have hproj0 : restrictSupport J
        (∇ F x + tau • (∑ i : Fin m, alpha i • ∇ (g i) x +
          ∑ j : Fin p, beta j • ∇ (h j) x)) = 0 := by
      rw [restrictSupport_add, restrictSupport_smul, restrictSupport_add]
      change _ + tau • (restrictSupportLM J (∑ i, _) + restrictSupportLM J (∑ j, _)) = 0
      rw [map_sum, map_sum]
      simpa only [restrictSupportLM, LinearMap.coe_mk, AddHom.coe_mk, restrictSupport_smul]
        using hstat.symm
    refine ⟨alpha, beta, ha, hb, ?_⟩
    rw [innerLimitingNormalCone_sparseSet_eq_iUnion hs hx]
    refine Set.mem_iUnion₂.mpr ⟨J, mem_maximalSuperSupportFamily_iff.mpr ⟨hxJ, hJcard⟩, ?_⟩
    rw [mem_subspaceOfSupport_iff]; intro r hr
    rw [mem_supportSet_iff, PiLp.neg_apply, neg_ne_zero] at hr
    rw [Finset.mem_compl]; intro hrJ
    have hcoord := congr_arg (fun v : EuclideanSpace ℝ (Fin n) ↦ v r) hproj0
    simp only [restrictSupport_apply, hrJ, ↓reduceIte, PiLp.zero_apply] at hcoord
    exact hr hcoord
  · have hall_sparse : ∀ z : EuclideanSpace ℝ (Fin n), z ∈ sparseSet n s := fun z ↦ by
      rw [mem_sparseSet_iff, ← card_supportSet_eq_l0Norm]
      exact (by simpa using (supportSet z).card_le_univ : (supportSet z).card ≤ n).trans (by omega)
    have hpen := exists_isPenaltySubgrad_zero_of_isLocalMin htau hF hg hh
      ((eventually_nhdsWithin_iff.mp hmin).mono fun z hz ↦ hz (hall_sparse z))
    rw [isPenaltySubgrad_def] at hpen
    obtain ⟨alpha, beta, ha, hb, hstat⟩ := hpen
    refine ⟨alpha, beta, ha, hb, ?_⟩
    rw [← hstat, neg_zero]
    exact VariationalAnalysis.innerFrechetNormalCone_subset_innerLimitingNormalCone
      (sparseSet n s) x (VariationalAnalysis.zero_mem_innerFrechetNormalCone_iff.mpr hx)

private lemma tendsto_mem_innerLimitingNormalCone_of_mem_limiting {n s : ℕ}
    {seq : ℕ → EuclideanSpace ℝ (Fin n)} {xStar : EuclideanSpace ℝ (Fin n)}
    (hseq_tendsto : Tendsto seq atTop (𝓝 xStar))
    {w : ℕ → EuclideanSpace ℝ (Fin n)}
    (hw_mem : ∀ k, w k ∈ VariationalAnalysis.innerLimitingNormalCone (sparseSet n s) (seq k))
    {wStar : EuclideanSpace ℝ (Fin n)} (hw_tendsto : Tendsto w atTop (𝓝 wStar)) :
    wStar ∈ VariationalAnalysis.innerLimitingNormalCone (sparseSet n s) xStar := by
  have happrox : ∀ k : ℕ, ∃ (u v : EuclideanSpace ℝ (Fin n)),
      u ∈ sparseSet n s ∧ v ∈ VariationalAnalysis.innerFrechetNormalCone (sparseSet n s) u ∧
      dist u (seq k) < 1 / ((k : ℝ) + 1) ∧ dist v (w k) < 1 / ((k : ℝ) + 1) := fun k ↦ by
    have hwk := hw_mem k; rw [VariationalAnalysis.mem_innerLimitingNormalCone_iff_exists_seq] at hwk
    obtain ⟨u_seq, v_seq, hu_mem, hu_lim, hv_lim, hv_fr⟩ := hwk
    have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    obtain ⟨m, hm1, hm2⟩ := ((hu_lim.eventually (Metric.ball_mem_nhds _ hpos)).and
      (hv_lim.eventually (Metric.ball_mem_nhds _ hpos))).exists
    exact ⟨u_seq m, v_seq m, hu_mem m, hv_fr m, hm1, hm2⟩
  choose u v hu_sp hv_fr hdu hdv using happrox
  have h1_zero : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hu_tendsto : Tendsto u atTop (𝓝 xStar) :=
    tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ ↦ dist_nonneg)
      (fun k ↦ (dist_triangle _ (seq k) _).trans (add_le_add (hdu k).le le_rfl))
      (by simpa using h1_zero.add (tendsto_iff_dist_tendsto_zero.mp hseq_tendsto)))
  have hv_tendsto : Tendsto v atTop (𝓝 wStar) :=
    tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ ↦ dist_nonneg)
      (fun k ↦ (dist_triangle _ (w k) _).trans (add_le_add (hdv k).le le_rfl))
      (by simpa using h1_zero.add (tendsto_iff_dist_tendsto_zero.mp hw_tendsto)))
  exact (tendsto_mem_innerLimitingNormalCone_sparseSet hu_sp hu_tendsto hv_fr hv_tendsto).2

private lemma eventually_nonpos_of_tendsto_div {u φ d : ℕ → ℝ} {a C : ℝ}
    (ha : a ≤ 0) (hu : Tendsto u atTop (𝓝 a)) (hd_pos : ∀ k, 0 < d k) (hd_le : ∀ k, d k ≤ C)
    (hC : 0 < C) (himp : ∀ k, 0 < φ k → u k = 1 / d k) : ∀ᶠ k in atTop, φ k ≤ 0 := by
  by_contra hnot_ev; rw [not_eventually] at hnot_ev
  have hfreq : ∃ᶠ k in atTop, 1 / C ≤ u k := hnot_ev.mono fun k hk ↦ by
    rw [himp k (not_le.mp hk)]; exact one_div_le_one_div_of_le (hd_pos k) (hd_le k)
  linarith [le_of_tendsto_of_frequently_ge hu hfreq, div_pos zero_lt_one hC]

/-- **Theorem 3.2** (`main.tex:716-766`): if $x^* \in \Omega \cap S(n, s)$ is a strict local
minimizer of the $C^1$ objective $f$ over $\Omega \cap S(n, s)$ and CC-pseudonormality holds at
$x^*$, then there exists $\tau^* > 0$ such that for all $\tau > \tau^*$, $x^*$ is a local
minimizer of $F_\tau(x) = f(x) + \tau(\|g^+(x)\|_1 + \|h(x)\|_1)$ over $S(n, s)$. -/
theorem exists_exactPenalty_sparseSet_of_isCCPseudonormal {n m p s : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {h : Fin p → EuclideanSpace ℝ (Fin n) → ℝ} {xStar : EuclideanSpace ℝ (Fin n)}
    (hx_sparse : xStar ∈ sparseSet n s)
    (hmin : Optimization.IsStrictLocalMinOn f
      ((toNonlinearProgram f g h).feasibleSet ∩ sparseSet n s) xStar)
    (hf : ContDiffAt ℝ 1 f xStar) (hg : ∀ i, ContDiffAt ℝ 1 (g i) xStar)
    (hh : ∀ j, ContDiffAt ℝ 1 (h j) xStar) (hpseudo : IsCCPseudonormal s g h xStar) :
    ∃ tauStar > (0 : ℝ),
      ∀ tau > tauStar, IsLocalMinOn (exactPenaltyObj f g h tau) (sparseSet n s) xStar := by
  classical
  rw [Optimization.isStrictLocalMinOn_iff] at hmin
  obtain ⟨hx_inter, hstrict⟩ := hmin
  have hx_feas_rel : (toNonlinearProgram f g h).IsFeasible xStar :=
    (toNonlinearProgram f g h).mem_feasibleSet_iff.mp hx_inter.1
  have hdiff_cont : ∀ {φ : EuclideanSpace ℝ (Fin n) → ℝ}, ContDiffAt ℝ 1 φ xStar →
      ∀ᶠ x in 𝓝 xStar, DifferentiableAt ℝ φ x ∧ ContinuousAt φ x := fun hφ ↦
    (hφ.eventually (by norm_num)).mono fun _ hy ↦ ⟨hy.differentiableAt one_ne_zero, hy.continuousAt⟩
  obtain ⟨r₀, hr₀, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp <| hstrict.and
    ((hdiff_cont hf).and ((eventually_all.mpr fun i ↦ hdiff_cont (hg i)).and
      (eventually_all.mpr fun j ↦ hdiff_cont (hh j))))
  by_contra hnot; push Not at hnot
  choose tau htau_gt htau_notMin using fun k : ℕ ↦ hnot ((k : ℝ) + 1) (by positivity)
  have htau_pos : ∀ k : ℕ, 0 < tau k := fun k ↦ by linarith [htau_gt k]
  have hy_step : ∀ k : ℕ, ∃ y ∈ Metric.ball xStar (min r₀ (1 / ((k : ℝ) + 1))) ∩ sparseSet n s,
      exactPenaltyObj f g h (tau k) y < f xStar := fun k ↦ by
    have hnot_ev := htau_notMin k
    rw [IsLocalMinOn, IsMinFilter, Metric.nhdsWithin_basis_ball.eventually_iff] at hnot_ev
    push Not at hnot_ev
    obtain ⟨y, hy_mem, hy_lt⟩ := hnot_ev (min r₀ (1 / ((k : ℝ) + 1))) (lt_min hr₀ (by positivity))
    exact ⟨y, hy_mem, by rwa [exactPenaltyObj_eq_of_isFeasible (tau k) hx_feas_rel] at hy_lt⟩
  choose y hy_ball_sparse hy_lt using hy_step
  let eps : ℕ → ℝ := fun k ↦
    min 1 ((f xStar - exactPenaltyObj f g h (tau k) (y k)) / (2 * ‖y k - xStar‖ ^ 2 + 1))
  have heps_pos : ∀ k : ℕ, 0 < eps k := fun k ↦
    lt_min zero_lt_one (div_pos (sub_pos.mpr (hy_lt k)) (by positivity))
  have heps_le_one : ∀ k : ℕ, eps k ≤ 1 := fun _ ↦ min_le_left _ _
  let fk : ℕ → EuclideanSpace ℝ (Fin n) → ℝ := fun k x ↦ f x + eps k * ‖x - xStar‖ ^ 2
  have hfk_min_step : ∀ k : ℕ, ∃ xk ∈ Metric.closedBall xStar r₀ ∩ sparseSet n s,
      IsMinOn (exactPenaltyObj (fk k) g h (tau k))
        (Metric.closedBall xStar r₀ ∩ sparseSet n s) xk := fun k ↦
    ((isCompact_closedBall xStar r₀).inter_right (isClosed_sparseSet n s)).exists_isMinOn
      ⟨xStar, Metric.mem_closedBall_self hr₀.le, hx_sparse⟩ fun x hxK ↦ by
        have hx_props := hball hxK.1
        rw [show exactPenaltyObj (fk k) g h (tau k) =
            fun w ↦ fk k w + tau k * constraintViolation g h w from
          funext fun w ↦ exactPenaltyObj_def (fk k) g h (tau k) w]
        exact ((hx_props.2.1.2.add (continuousAt_const.mul
          ((continuous_id.sub continuous_const).norm.pow 2).continuousAt)).add
          (continuousAt_const.mul (continuousAt_constraintViolation
            (fun i ↦ (hx_props.2.2.1 i).2) (fun j ↦ (hx_props.2.2.2 j).2)))).continuousWithinAt
  choose xk hxk_K hxk_min using hfk_min_step
  have hxk_ball : ∀ k : ℕ, xk k ∈ Metric.closedBall xStar r₀ := fun k ↦ (hxk_K k).1
  have hxk_sparse : ∀ k : ℕ, xk k ∈ sparseSet n s := fun k ↦ (hxk_K k).2
  have hxk_lt : ∀ k : ℕ, exactPenaltyObj (fk k) g h (tau k) (xk k) < f xStar := fun k ↦ by
    have hle : exactPenaltyObj (fk k) g h (tau k) (xk k) ≤
        exactPenaltyObj (fk k) g h (tau k) (y k) :=
      hxk_min k ⟨Metric.ball_subset_closedBall
        (Metric.ball_subset_ball (min_le_left _ _) (hy_ball_sparse k).1), (hy_ball_sparse k).2⟩
    have hdef : exactPenaltyObj (fk k) g h (tau k) (y k) =
        exactPenaltyObj f g h (tau k) (y k) + eps k * ‖y k - xStar‖ ^ 2 := by
      simp only [exactPenaltyObj_def, fk]; ring
    have hmul_le : eps k * ‖y k - xStar‖ ^ 2 ≤
        ((f xStar - exactPenaltyObj f g h (tau k) (y k)) / (2 * ‖y k - xStar‖ ^ 2 + 1)) *
          ‖y k - xStar‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)
    have hdiv_lt :
        ((f xStar - exactPenaltyObj f g h (tau k) (y k)) / (2 * ‖y k - xStar‖ ^ 2 + 1)) *
          ‖y k - xStar‖ ^ 2 < f xStar - exactPenaltyObj f g h (tau k) (y k) := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith [hy_lt k, sq_nonneg ‖y k - xStar‖]
    linarith
  have hxk_ne : ∀ k : ℕ, xk k ≠ xStar := fun k heq ↦ by
    have hlt := hxk_lt k; rw [heq, exactPenaltyObj_def] at hlt; dsimp only [fk] at hlt
    simp [constraintViolation_eq_zero_iff_isFeasible.mpr hx_feas_rel] at hlt
  have hxk_viol_pos : ∀ k : ℕ, 0 < constraintViolation g h (xk k) := fun k ↦ by
    refine lt_of_le_of_ne (constraintViolation_nonneg g h (xk k)) (Ne.symm fun h0 ↦ ?_)
    have hfeas : xk k ∈ (toNonlinearProgram f g h).feasibleSet :=
      (toNonlinearProgram f g h).mem_feasibleSet_iff.mpr
        (constraintViolation_eq_zero_iff_isFeasible.mp h0)
    have hlt := hxk_lt k
    rw [exactPenaltyObj_def, h0, mul_zero, add_zero] at hlt
    have hfx_gt := (hball (hxk_ball k)).1 ⟨hfeas, hxk_sparse k⟩ (hxk_ne k)
    have hnonneg : 0 ≤ eps k * ‖xk k - xStar‖ ^ 2 := mul_nonneg (heps_pos k).le (sq_nonneg _)
    dsimp only [fk] at hlt; linarith
  obtain ⟨xMinB, -, hxMinB⟩ :=
    (isCompact_closedBall xStar r₀).exists_isMinOn ⟨xStar, Metric.mem_closedBall_self hr₀.le⟩
      fun _ hxB ↦ (hball hxB).2.1.2.continuousWithinAt
  have hviol_tendsto : Tendsto (fun k : ℕ ↦ constraintViolation g h (xk k)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      ((tendsto_const_nhds (x := max 0 (f xStar - f xMinB))).div_atTop
        (tendsto_atTop_mono (fun k ↦ (htau_gt k).le)
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)))
      (fun k ↦ constraintViolation_nonneg g h (xk k)) (fun k ↦ ?_)
    have hlt := hxk_lt k; rw [exactPenaltyObj_def] at hlt; dsimp only [fk] at hlt
    have hlow : f xMinB ≤ f (xk k) := hxMinB (hxk_ball k)
    have hnonneg : 0 ≤ eps k * ‖xk k - xStar‖ ^ 2 := mul_nonneg (heps_pos k).le (sq_nonneg _)
    rw [le_div_iff₀ (htau_pos k)]; nlinarith [le_max_right 0 (f xStar - f xMinB)]
  obtain ⟨xBar, hxBar_ball, φ, hφ_mono, hxφ_lim⟩ :=
    (isCompact_closedBall xStar r₀).tendsto_subseq hxk_ball
  have hxBar_sparse : xBar ∈ sparseSet n s :=
    (isClosed_sparseSet n s).mem_of_tendsto hxφ_lim (Eventually.of_forall fun k ↦ hxk_sparse (φ k))
  have hxBar_eq : xBar = xStar := by
    have hp := hball hxBar_ball
    have hviol_xBar := tendsto_nhds_unique ((continuousAt_constraintViolation
      (fun i ↦ (hp.2.2.1 i).2) (fun j ↦ (hp.2.2.2 j).2)).tendsto.comp hxφ_lim)
      (hviol_tendsto.comp hφ_mono.tendsto_atTop)
    have hxBar_feas : xBar ∈ (toNonlinearProgram f g h).feasibleSet :=
      (toNonlinearProgram f g h).mem_feasibleSet_iff.mpr
        (constraintViolation_eq_zero_iff_isFeasible.mp hviol_xBar)
    have hfxBar_le : f xBar ≤ f xStar := by
      refine le_of_tendsto (hp.2.1.2.tendsto.comp hxφ_lim) (Eventually.of_forall fun k ↦ ?_)
      dsimp only [Function.comp_apply]
      have hlt := hxk_lt (φ k); rw [exactPenaltyObj_def] at hlt; dsimp only [fk] at hlt
      have h1 := mul_nonneg (htau_pos (φ k)).le (constraintViolation_nonneg g h (xk (φ k)))
      have h2 : 0 ≤ eps (φ k) * ‖xk (φ k) - xStar‖ ^ 2 := mul_nonneg (heps_pos _).le (sq_nonneg _)
      linarith
    by_contra hne
    exact absurd hfxBar_le (not_le.mpr (hp.1 ⟨hxBar_feas, hxBar_sparse⟩ hne))
  rw [hxBar_eq] at hxφ_lim
  obtain ⟨K₀, hK₀⟩ := Metric.tendsto_atTop.mp hxφ_lim r₀ hr₀
  let ψ : ℕ → ℕ := fun k ↦ φ (k + K₀)
  have hψ_mono : StrictMono ψ := fun _ _ hab ↦ hφ_mono (by omega)
  have hxψ_lim : Tendsto (fun k ↦ xk (ψ k)) atTop (𝓝 xStar) :=
    hxφ_lim.comp (tendsto_add_atTop_nat K₀)
  have hsubgrad_step (k : ℕ) :=
    let hx_props := hball (hxk_ball (ψ k))
    exists_penaltySubgrad_neg_mem_limitingNormalCone_sparseSet (htau_pos (ψ k))
      (hxk_sparse (ψ k))
      (hx_props.2.1.1.add ((differentiableAt_norm_sq_sub xStar (xk (ψ k))).const_mul _))
      (fun i ↦ (hx_props.2.2.1 i).1) (fun j ↦ (hx_props.2.2.2 j).1)
      (eventually_nhdsWithin_iff.mpr (Filter.eventually_of_mem
        (Metric.isOpen_ball.mem_nhds (Metric.mem_ball.mpr (hK₀ (k + K₀) (Nat.le_add_left K₀ k))))
        fun z hz_b hz_s ↦ hxk_min (ψ k) ⟨Metric.ball_subset_closedBall hz_b, hz_s⟩))
  choose alpha beta halpha_prop hbeta_prop hnormal_k using hsubgrad_step
  let delta : ℕ → ℝ := fun k ↦ (∑ i : Fin m, alpha k i) + (∑ j : Fin p, |beta k j|)
  have hdelta_ge_one : ∀ k : ℕ, 1 ≤ delta k := fun k ↦ by
    have hviol := hxk_viol_pos (ψ k); rw [constraintViolation_def] at hviol
    by_cases hg_pos : ∃ i : Fin m, 0 < g i (xk (ψ k))
    · obtain ⟨i₀, hi₀⟩ := hg_pos
      have hsum_g : 1 ≤ ∑ i : Fin m, alpha k i := by
        rw [← (halpha_prop k i₀).2.2.1 hi₀]
        exact Finset.single_le_sum (fun i _ ↦ (halpha_prop k i).1) (Finset.mem_univ i₀)
      linarith [Finset.sum_nonneg fun j (_ : j ∈ (Finset.univ : Finset (Fin p))) ↦
        abs_nonneg (beta k j)]
    · push Not at hg_pos
      rw [Finset.sum_eq_zero fun i _ ↦ max_eq_left (hg_pos i), zero_add] at hviol
      obtain ⟨j₀, -, hj₀_ne_zero⟩ := Finset.exists_ne_zero_of_sum_ne_zero hviol.ne'
      have hj₀_ne : h j₀ (xk (ψ k)) ≠ 0 := fun h0 ↦ hj₀_ne_zero (by simp [h0])
      have hb1 : |beta k j₀| = 1 := by
        rcases lt_or_gt_of_ne hj₀_ne with hneg | hpos
        · rw [(hbeta_prop k j₀).2.2.2 hneg, abs_neg, abs_one]
        · rw [(hbeta_prop k j₀).2.2.1 hpos, abs_one]
      have hsum_h : 1 ≤ ∑ j : Fin p, |beta k j| := by
        rw [← hb1]; exact Finset.single_le_sum (f := fun j : Fin p ↦ |beta k j|)
          (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j₀)
      linarith [Finset.sum_nonneg fun i (_ : i ∈ (Finset.univ : Finset (Fin m))) ↦
        (halpha_prop k i).1]
  have hdelta_le : ∀ k : ℕ, delta k ≤ (m : ℝ) + (p : ℝ) := fun k ↦ by
    have hg_le : ∑ i : Fin m, alpha k i ≤ m := by
      simpa using Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ (halpha_prop k i).2.1
    have hh_le : ∑ j : Fin p, |beta k j| ≤ p := by
      simpa using Finset.sum_le_sum (s := Finset.univ) fun j _ ↦
        abs_le.mpr ⟨(hbeta_prop k j).1, (hbeta_prop k j).2.1⟩
    dsimp only [delta]; linarith
  let lamK : ℕ → Fin m → ℝ := fun k i ↦ alpha k i / delta k
  let muK : ℕ → Fin p → ℝ := fun k j ↦ beta k j / delta k
  have hpair_in_box : ∀ k : ℕ, (lamK k, muK k) ∈
      (Set.univ.pi fun _ : Fin m ↦ Set.Icc (0 : ℝ) 1) ×ˢ
      (Set.univ.pi fun _ : Fin p ↦ Set.Icc (-1 : ℝ) 1) := fun k ↦ by
    have hd_pos : 0 < delta k := lt_of_lt_of_le zero_lt_one (hdelta_ge_one k)
    refine ⟨fun i _ ↦ ⟨div_nonneg (halpha_prop k i).1 hd_pos.le,
        div_le_one_of_le₀ ((halpha_prop k i).2.1.trans (hdelta_ge_one k)) hd_pos.le⟩,
      fun j _ ↦ ⟨(le_div_iff₀ hd_pos).mpr (by linarith [(hbeta_prop k j).1, hdelta_ge_one k]),
        div_le_one_of_le₀ ((hbeta_prop k j).2.1.trans (hdelta_ge_one k)) hd_pos.le⟩⟩
  obtain ⟨⟨lam, mu⟩, ⟨hlam_box, _⟩, ρ, hρ_mono, hpair_lim⟩ :=
    ((isCompact_univ_pi fun _ ↦ isCompact_Icc).prod
      (isCompact_univ_pi fun _ ↦ isCompact_Icc)).tendsto_subseq hpair_in_box
  have hlam_lim : Tendsto (fun k ↦ lamK (ρ k)) atTop (𝓝 lam) :=
    continuous_fst.continuousAt.tendsto.comp hpair_lim
  have hmu_lim : Tendsto (fun k ↦ muK (ρ k)) atTop (𝓝 mu) :=
    continuous_snd.continuousAt.tendsto.comp hpair_lim
  have hlam_nonneg : ∀ i : Fin m, 0 ≤ lam i := fun i ↦ (hlam_box i (Set.mem_univ i)).1
  have hlam_compl : ∀ i : Fin m, i ∉ activeIneqSet g xStar → lam i = 0 := fun i hi ↦ by
    rw [mem_activeIneqSet_iff] at hi
    have hgi_neg : g i xStar < 0 :=
      lt_of_le_of_ne ((isFeasible_toNonlinearProgram_iff.mp hx_feas_rel).2 i) hi
    have hev_neg : ∀ᶠ k in atTop, g i (xk (ψ (ρ k))) < 0 :=
      ((hg i).continuousAt.tendsto.comp (hxψ_lim.comp hρ_mono.tendsto_atTop)).eventually
        (Iio_mem_nhds hgi_neg)
    exact tendsto_nhds_unique ((continuous_apply i).continuousAt.tendsto.comp hlam_lim)
      (tendsto_const_nhds.congr' (hev_neg.mono fun k hk ↦ by
        simp [lamK, (halpha_prop (ρ k) i).2.2.2 hk]))
  have hgrad_fk_eq : ∀ k : ℕ,
      ∇ (fk (ψ k)) (xk (ψ k)) = ∇ f (xk (ψ k)) + (2 * eps (ψ k)) • (xk (ψ k) - xStar) :=
    fun k ↦ by
      have hx_props := hball (hxk_ball (ψ k))
      have hnsq := differentiableAt_norm_sq_sub xStar (xk (ψ k))
      change (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm
        (fderiv ℝ (fun y ↦ f y + eps (ψ k) * ‖y - xStar‖ ^ 2) (xk (ψ k))) = _
      rw [fderiv_fun_add hx_props.2.1.1 (hnsq.const_mul (eps (ψ k))),
        fderiv_const_mul hnsq (eps (ψ k)), map_add, map_smul]
      change ∇ f (xk (ψ k)) + eps (ψ k) • ∇ (fun y ↦ ‖y - xStar‖ ^ 2) (xk (ψ k)) = _
      rw [gradient_norm_sq_sub, smul_smul, mul_comm]
  let w : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦
    ((tau (ψ (ρ k)) * delta (ρ k))⁻¹) •
      -(∇ (fk (ψ (ρ k))) (xk (ψ (ρ k))) +
        tau (ψ (ρ k)) • (∑ i : Fin m, alpha (ρ k) i • ∇ (g i) (xk (ψ (ρ k))) +
          ∑ j : Fin p, beta (ρ k) j • ∇ (h j) (xk (ψ (ρ k)))))
  have hw_mem : ∀ k : ℕ,
      w k ∈ VariationalAnalysis.innerLimitingNormalCone (sparseSet n s) (xk (ψ (ρ k))) :=
    fun k ↦ VariationalAnalysis.smul_mem_innerLimitingNormalCone
      (inv_nonneg.mpr (mul_nonneg (htau_pos _).le (by linarith [hdelta_ge_one (ρ k)])))
      (hnormal_k (ρ k))
  have hw_eq : ∀ k : ℕ,
      w k = -((tau (ψ (ρ k)) * delta (ρ k))⁻¹ •
          (∇ f (xk (ψ (ρ k))) + (2 * eps (ψ (ρ k))) • (xk (ψ (ρ k)) - xStar))) -
        (∑ i : Fin m, lamK (ρ k) i • ∇ (g i) (xk (ψ (ρ k))) +
          ∑ j : Fin p, muK (ρ k) j • ∇ (h j) (xk (ψ (ρ k)))) := fun k ↦ by
    have hcomb : ((tau (ψ (ρ k)) * delta (ρ k))⁻¹) • (tau (ψ (ρ k)) •
          (∑ i : Fin m, alpha (ρ k) i • ∇ (g i) (xk (ψ (ρ k))) +
           ∑ j : Fin p, beta (ρ k) j • ∇ (h j) (xk (ψ (ρ k))))) =
        ∑ i : Fin m, lamK (ρ k) i • ∇ (g i) (xk (ψ (ρ k))) +
          ∑ j : Fin p, muK (ρ k) j • ∇ (h j) (xk (ψ (ρ k))) := by
      have hscalar : (tau (ψ (ρ k)) * delta (ρ k))⁻¹ * tau (ψ (ρ k)) = (delta (ρ k))⁻¹ := by
        field_simp [(htau_pos _).ne']
      rw [smul_smul, hscalar]
      simp only [lamK, muK, div_eq_inv_mul, mul_smul, Finset.smul_sum, smul_add]
    dsimp only [w]
    rw [hgrad_fk_eq (ρ k), smul_neg, smul_add, neg_add, hcomb, ← sub_eq_add_neg]
  have hw_lim : Tendsto w atTop
      (𝓝 (-(∑ i : Fin m, lam i • ∇ (g i) xStar + ∑ j : Fin p, mu j • ∇ (h j) xStar))) := by
    have hscale_lim : Tendsto
        (fun k ↦ -((tau (ψ (ρ k)) * delta (ρ k))⁻¹ •
          (∇ f (xk (ψ (ρ k))) + (2 * eps (ψ (ρ k))) • (xk (ψ (ρ k)) - xStar))))
        atTop (𝓝 (-((0 : ℝ) • (∇ f xStar + 0)))) := by
      refine Tendsto.neg (Tendsto.smul ?_ ?_)
      · refine Tendsto.inv_tendsto_atTop (tendsto_atTop_mono (fun k ↦ ?_)
          (tendsto_atTop_mono (fun k ↦ (htau_gt (ψ (ρ k))).le)
            ((tendsto_natCast_atTop_atTop.comp
              (hψ_mono.comp hρ_mono).tendsto_atTop).atTop_add tendsto_const_nhds)))
        have hd_ge := hdelta_ge_one (ρ k); have ht_pos := htau_pos (ψ (ρ k)); nlinarith
      · refine ((continuousAt_grad_of_contDiffAt hf).tendsto.comp
          (hxψ_lim.comp hρ_mono.tendsto_atTop)).add ?_
        have hdiff_zero : Tendsto (fun k ↦ xk (ψ (ρ k)) - xStar) atTop (𝓝 0) := by
          simpa using (hxψ_lim.comp hρ_mono.tendsto_atTop).sub (tendsto_const_nhds (x := xStar))
        refine tendsto_zero_iff_norm_tendsto_zero.mpr
          (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
            (by simpa using (tendsto_zero_iff_norm_tendsto_zero.mp hdiff_zero).const_mul 2)
            (fun _ ↦ norm_nonneg _) fun k ↦ ?_)
        rw [norm_smul, Real.norm_of_nonneg (mul_nonneg zero_le_two (heps_pos _).le)]
        have he1 := heps_le_one (ψ (ρ k)); nlinarith [norm_nonneg (xk (ψ (ρ k)) - xStar)]
    have hcomb_lim : Tendsto
        (fun k ↦ ∑ i : Fin m, lamK (ρ k) i • ∇ (g i) (xk (ψ (ρ k))) +
          ∑ j : Fin p, muK (ρ k) j • ∇ (h j) (xk (ψ (ρ k))))
        atTop (𝓝 (∑ i : Fin m, lam i • ∇ (g i) xStar + ∑ j : Fin p, mu j • ∇ (h j) xStar)) :=
      (tendsto_finset_sum_nhds Finset.univ fun i _ ↦
        ((continuous_apply i).continuousAt.tendsto.comp hlam_lim).smul
          ((continuousAt_grad_of_contDiffAt (hg i)).tendsto.comp
            (hxψ_lim.comp hρ_mono.tendsto_atTop))).add
      (tendsto_finset_sum_nhds Finset.univ fun j _ ↦
        ((continuous_apply j).continuousAt.tendsto.comp hmu_lim).smul
          ((continuousAt_grad_of_contDiffAt (hh j)).tendsto.comp
            (hxψ_lim.comp hρ_mono.tendsto_atTop)))
    rw [zero_smul, neg_zero] at hscale_lim
    rw [← zero_sub (∑ i : Fin m, lam i • ∇ (g i) xStar + ∑ j : Fin p, mu j • ∇ (h j) xStar)]
    exact (hscale_lim.sub hcomb_lim).congr' (Eventually.of_forall fun k ↦ (hw_eq k).symm)
  have hstat_lim : -(∑ i : Fin m, lam i • ∇ (g i) xStar + ∑ j : Fin p, mu j • ∇ (h j) xStar) ∈
      VariationalAnalysis.innerLimitingNormalCone (sparseSet n s) xStar :=
    tendsto_mem_innerLimitingNormalCone_of_mem_limiting
      (hxψ_lim.comp hρ_mono.tendsto_atTop) hw_mem hw_lim
  have hmp_pos : (0 : ℝ) < (m : ℝ) + (p : ℝ) := by
    by_cases hmp0 : m = 0 ∧ p = 0
    · obtain ⟨hm0, hp0⟩ := hmp0
      have hviol := hxk_viol_pos (ψ 0); subst hm0; subst hp0
      rw [constraintViolation_def] at hviol; simp at hviol
    · rcases not_and_or.mp hmp0 with hm | hp
      · have : 0 < m := Nat.pos_of_ne_zero hm; positivity
      · have : 0 < p := Nat.pos_of_ne_zero hp; positivity
  have hpos_ev : ∀ᶠ k in atTop,
      0 < ∑ i : Fin m, lam i * g i (xk (ψ (ρ k))) + ∑ j : Fin p, mu j * h j (xk (ψ (ρ k))) := by
    have hd_pos : ∀ k, 0 < delta (ρ k) := fun k ↦ lt_of_lt_of_le zero_lt_one (hdelta_ge_one (ρ k))
    have hg_ev : ∀ᶠ k in atTop, ∀ i : Fin m,
        0 ≤ lam i * g i (xk (ψ (ρ k))) ∧ (0 < g i (xk (ψ (ρ k))) → 0 < lam i) :=
      eventually_all.mpr fun i ↦ by
        rcases eq_or_lt_of_le (hlam_nonneg i) with h0 | hp
        · have hbad := eventually_nonpos_of_tendsto_div h0.symm.le
            ((continuous_apply i).continuousAt.tendsto.comp hlam_lim) hd_pos
            (fun k ↦ hdelta_le (ρ k)) hmp_pos fun k hk ↦ by
              change alpha (ρ k) i / delta (ρ k) = 1 / delta (ρ k)
              rw [(halpha_prop (ρ k) i).2.2.1 hk]
          exact hbad.mono fun k hk ↦ ⟨by rw [← h0, zero_mul], fun hp ↦ absurd hk (not_le.mpr hp)⟩
        · have hsign : ∀ᶠ k in atTop, 0 ≤ g i (xk (ψ (ρ k))) :=
            (((continuous_apply i).continuousAt.tendsto.comp hlam_lim).eventually
              (Ioi_mem_nhds hp)).mono fun k hk ↦ by
                by_contra hneg
                have ha0 := (halpha_prop (ρ k) i).2.2.2 (not_le.mp hneg); simp [lamK, ha0] at hk
          exact hsign.mono fun k hk ↦ ⟨mul_nonneg hp.le hk, fun _ ↦ hp⟩
    have hh_pos_bad : ∀ j : Fin p, mu j ≤ 0 → ∀ᶠ k in atTop, h j (xk (ψ (ρ k))) ≤ 0 :=
      fun j hmj ↦ eventually_nonpos_of_tendsto_div hmj
        ((continuous_apply j).continuousAt.tendsto.comp hmu_lim) hd_pos
        (fun k ↦ hdelta_le (ρ k)) hmp_pos fun k hk ↦ by
          change beta (ρ k) j / delta (ρ k) = 1 / delta (ρ k)
          rw [(hbeta_prop (ρ k) j).2.2.1 hk]
    have hh_neg_bad : ∀ j : Fin p, 0 ≤ mu j → ∀ᶠ k in atTop, 0 ≤ h j (xk (ψ (ρ k))) :=
      fun j hmj ↦ (eventually_nonpos_of_tendsto_div (neg_nonpos.mpr hmj)
        (((continuous_apply j).continuousAt.tendsto.comp hmu_lim).neg) hd_pos
        (fun k ↦ hdelta_le (ρ k)) hmp_pos fun k hk ↦ by
          change -(beta (ρ k) j / delta (ρ k)) = 1 / delta (ρ k)
          rw [(hbeta_prop (ρ k) j).2.2.2 (neg_pos.mp hk), neg_div, neg_neg]).mono fun _ hk ↦
        neg_nonpos.mp hk
    have hh_ev : ∀ᶠ k in atTop, ∀ j : Fin p,
        0 ≤ mu j * h j (xk (ψ (ρ k))) ∧ (h j (xk (ψ (ρ k))) < 0 → mu j < 0) ∧
          (0 < h j (xk (ψ (ρ k))) → 0 < mu j) :=
      eventually_all.mpr fun j ↦ by
        rcases lt_trichotomy (mu j) 0 with hn | h0 | hp
        · exact (hh_pos_bad j hn.le).mono fun k hk ↦
            ⟨mul_nonneg_of_nonpos_of_nonpos hn.le hk, fun _ ↦ hn,
              fun hpos ↦ absurd hk (not_le.mpr hpos)⟩
        · exact ((hh_pos_bad j h0.le).and (hh_neg_bad j h0.ge)).mono fun k ⟨hle, hge⟩ ↦
            ⟨by rw [h0, zero_mul], fun hlt ↦ absurd hge (not_le.mpr hlt),
              fun hgt ↦ absurd hle (not_le.mpr hgt)⟩
        · exact (hh_neg_bad j hp.le).mono fun k hk ↦
            ⟨mul_nonneg hp.le hk, fun hneg ↦ absurd hk (not_le.mpr hneg), fun _ ↦ hp⟩
    filter_upwards [hg_ev, hh_ev] with k hgk hhk
    have hviol := hxk_viol_pos (ψ (ρ k)); rw [constraintViolation_def] at hviol
    by_cases hg_any : ∃ i : Fin m, 0 < max 0 (g i (xk (ψ (ρ k))))
    · obtain ⟨i₀, hi₀⟩ := hg_any
      have hgi₀ : 0 < g i₀ (xk (ψ (ρ k))) := by
        rcases lt_or_ge 0 (g i₀ (xk (ψ (ρ k)))) with hp | hn
        · exact hp
        · rw [max_eq_left hn] at hi₀; exact absurd hi₀ (lt_irrefl 0)
      have hsum_g_pos : 0 < ∑ i : Fin m, lam i * g i (xk (ψ (ρ k))) :=
        Finset.sum_pos' (fun i _ ↦ (hgk i).1)
          ⟨i₀, Finset.mem_univ i₀, mul_pos ((hgk i₀).2 hgi₀) hgi₀⟩
      linarith [Finset.sum_nonneg (s := Finset.univ) fun j _ ↦ (hhk j).1]
    · push Not at hg_any
      rw [Finset.sum_eq_zero fun i _ ↦ le_antisymm (hg_any i) (le_max_left 0 _), zero_add]
        at hviol
      obtain ⟨j₀, -, hj₀_ne_zero⟩ := Finset.exists_ne_zero_of_sum_ne_zero hviol.ne'
      have hj₀_ne : h j₀ (xk (ψ (ρ k))) ≠ 0 := fun h0 ↦ hj₀_ne_zero (by simp [h0])
      have hsum_h_pos : 0 < ∑ j : Fin p, mu j * h j (xk (ψ (ρ k))) := by
        rcases lt_or_gt_of_ne hj₀_ne with hn | hp
        · exact Finset.sum_pos' (fun j _ ↦ (hhk j).1)
            ⟨j₀, Finset.mem_univ j₀, mul_pos_of_neg_of_neg ((hhk j₀).2.1 hn) hn⟩
        · exact Finset.sum_pos' (fun j _ ↦ (hhk j).1)
            ⟨j₀, Finset.mem_univ j₀, mul_pos ((hhk j₀).2.2 hp) hp⟩
      linarith [Finset.sum_nonneg (s := Finset.univ) fun i _ ↦ (hgk i).1]
  obtain ⟨K₁, hK₁⟩ := eventually_atTop.mp hpos_ev
  exact (isCCPseudonormal_def s g h xStar).mp hpseudo ⟨lam, mu, fun k ↦ xk (ψ (ρ (k + K₁))),
    fun k ↦ hxk_sparse (ψ (ρ (k + K₁))), hstat_lim, hlam_nonneg, hlam_compl,
    (hxψ_lim.comp hρ_mono.tendsto_atTop).comp (tendsto_add_atTop_nat K₁),
    fun k ↦ hK₁ (k + K₁) (Nat.le_add_left K₁ k)⟩

end Theorem3_2

end Papers.arxiv_2605_16687
