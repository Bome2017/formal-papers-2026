module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yunhui He, Leo G Rebholz, "Convergence
   analysis and proof of acceleration for NGMRES applied to the Picard iteration for
   Navier-Stokes equations", arXiv:2604.12922, https://arxiv.org/abs/2604.12922. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_12922.PicardAndDepthZero

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Chebyshev

/-!
# General-Depth ($m \ge 1$) Convergence Analysis of NGMRES for Navier–Stokes

This module proves Lemma 3.2, Lemma 3.3, and Theorem 3.4 from Section 3.2 of He and Rebholz
(`arXiv:2604.12922`).

## Main declarations

- **Lemma 3.2 (`eg1`)**: `formNorm_iterateDiff_le`, bounding the difference between successive
  iterates $\|e_k\|_A \le \frac{\nu^{-1}}{1 - \kappa}(\|g(u_k)\|_{V'} + \|g(u_{k-1})\|_{V'})$
  under $\kappa < 1$.
- **History differences & Lemma 3.3 (`glemma`, `Glem`)**: `histDiff`, `histDiffPrefixSum`,
  `histDiffPrefixSum_eq_sub`, `ngmres_sub_picard_eq` (`(GI0)`), `ngmresRemainder`,
  `ngmresRemainder_eq_compact`, `nsNonlinearResidual_generalDepth_eq`.
- **Theorem 3.4 (`thmm`)**: `ngmresGeneralDepthConst`, `dualFormNorm_ngmresRemainder_le`,
  `thm_ngmres_generalDepth_explicit`, `thm_ngmres_generalDepth`,
  `thm_ngmres_generalDepth_seq`.
-/

public section

noncomputable section

namespace Papers.arxiv_2604_12922

open TauCeti.PDE

section Lemma32

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Assuming $\kappa = M \nu^{-2} F < 1$, for any two iterates $u_{k-1}, u_k \in V$ and Picard
update $\tilde{u}_k$ solving the Oseen–Picard step from $u_{k-1}$,
$$\|\nabla e_k\| \le \frac{\nu^{-1}}{1 - \kappa}
  \bigl(\|g(u_k)\|_{V'} + \|g(u_{k-1})\|_{V'}\bigr),$$
where $e_k = u_k - u_{k-1}$. -/
theorem formNorm_iterateDiff_le {A : V →ₗ[ℝ] V →ₗ[ℝ] ℝ} (hA : IsInnerProductForm A)
    {b : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ} {ν M F : ℝ}
    (hν : 0 < ν) (hM : 0 ≤ M) (hF : 0 ≤ F) (hκ : oseenKappa M ν F < 1)
    {f : V →ₗ[ℝ] ℝ} (hf : ∀ v : V, |f v| ≤ F * formNorm A v)
    {uPrev uCurr uTilde : V}
    (hskew_prev : ∀ w : V, b uPrev w w = 0)
    (hskew_curr : ∀ w : V, b uCurr w w = 0)
    (hb : ∀ x y z : V, |b x y z| ≤ M * formNorm A x * formNorm A y * formNorm A z)
    (hpic : IsOseenPicardStep A b ν f uPrev uTilde) :
    formNorm A (iterateDiff uPrev uCurr) ≤
      (ν⁻¹ / (1 - oseenKappa M ν F)) *
        (dualFormNorm A (nsNonlinearResidual A b ν f uCurr) +
          dualFormNorm A (nsNonlinearResidual A b ν f uPrev)) := by
  set e : V := iterateDiff uPrev uCurr
  set d : V := uCurr - uTilde
  set w : V := picardResidual uPrev uTilde
  have he_split : e = d + w := by
    simp only [e, d, w, iterateDiff_def, picardResidual_def]
    abel
  have htri : formNorm A e ≤ formNorm A d + formNorm A w := by
    rw [he_split]
    exact formNorm_add_le hA d w
  have hgCurr : IsDualFormBounded A (nsNonlinearResidual A b ν f uCurr) :=
    isDualFormBounded_nsNonlinearResidual hA hb (isDualFormBounded_iff.mpr ⟨F, hf⟩) uCurr
  have hgPrev : IsDualFormBounded A (nsNonlinearResidual A b ν f uPrev) :=
    isDualFormBounded_nsNonlinearResidual hA hb (isDualFormBounded_iff.mpr ⟨F, hf⟩) uPrev
  have huTilde : formNorm A uTilde ≤ ν⁻¹ * F :=
    formNorm_le_of_isOseenPicardStep hA hν hF hf (hskew_prev uTilde) hpic
  have hdiff_eq : ν * A d d = -b e uTilde d + nsNonlinearResidual A b ν f uCurr d := by
    have h1 := nsNonlinearResidual_apply A b ν f uCurr d
    have h2 := hpic d
    have hAd : A d d = A uCurr d - A uTilde d := by simp [d]
    have hbd : b uCurr uCurr d - b uPrev uTilde d = b uCurr d d + b e uTilde d := by
      simp only [d, e, iterateDiff_def, map_sub, LinearMap.sub_apply]
      ring
    rw [hAd]
    linarith [h1, h2, hbd, hskew_curr d]
  rw [← formNorm_sq hA d] at hdiff_eq
  have hd_sq_le :
      ν * formNorm A d ^ 2 ≤
        (M * formNorm A e * (ν⁻¹ * F) + dualFormNorm A (nsNonlinearResidual A b ν f uCurr)) *
          formNorm A d := by
    have hb_le : -b e uTilde d ≤ M * formNorm A e * (ν⁻¹ * F) * formNorm A d := by
      calc
        -b e uTilde d ≤ |-b e uTilde d| := le_abs_self _
        _ = |b e uTilde d| := abs_neg _
        _ ≤ M * formNorm A e * formNorm A uTilde * formNorm A d := hb e uTilde d
        _ ≤ M * formNorm A e * (ν⁻¹ * F) * formNorm A d := by
            have hnn1 : 0 ≤ M * formNorm A e := mul_nonneg hM (formNorm_nonneg A e)
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left huTilde hnn1) (formNorm_nonneg A d)
    have hg_le :
        nsNonlinearResidual A b ν f uCurr d ≤
          dualFormNorm A (nsNonlinearResidual A b ν f uCurr) * formNorm A d :=
      (le_abs_self _).trans (abs_apply_le_dualFormNorm_mul hA (isDualFormBounded_iff.mp hgCurr) d)
    linarith
  have hd_le :
      formNorm A d ≤
        oseenKappa M ν F * formNorm A e +
          ν⁻¹ * dualFormNorm A (nsNonlinearResidual A b ν f uCurr) := by
    have hrhs_nn :
        0 ≤ oseenKappa M ν F * formNorm A e +
          ν⁻¹ * dualFormNorm A (nsNonlinearResidual A b ν f uCurr) :=
      add_nonneg (mul_nonneg (oseenKappa_nonneg hM hF) (formNorm_nonneg A e))
        (mul_nonneg (inv_nonneg.mpr hν.le) (dualFormNorm_nonneg A _))
    by_cases hd0 : formNorm A d = 0
    · rw [hd0]; exact hrhs_nn
    · have hd_pos : 0 < formNorm A d := lt_of_le_of_ne (formNorm_nonneg A d) (Ne.symm hd0)
      have hmul :
          ν * formNorm A d ≤
            M * formNorm A e * (ν⁻¹ * F) +
              dualFormNorm A (nsNonlinearResidual A b ν f uCurr) := by
        nlinarith [sq (formNorm A d)]
      have hinv := (le_inv_mul_iff₀ hν).mpr hmul
      have hrw :
          ν⁻¹ * (M * formNorm A e * (ν⁻¹ * F) +
              dualFormNorm A (nsNonlinearResidual A b ν f uCurr)) =
            oseenKappa M ν F * formNorm A e +
              ν⁻¹ * dualFormNorm A (nsNonlinearResidual A b ν f uCurr) := by
        rw [oseenKappa_def]; ring
      exact hrw ▸ hinv
  have hw_le : formNorm A w ≤ ν⁻¹ * dualFormNorm A (nsNonlinearResidual A b ν f uPrev) :=
    formNorm_picardResidual_le hA hν (hskew_prev _) hgPrev hpic
  have h1mκ : 0 < 1 - oseenKappa M ν F := sub_pos.mpr hκ
  have hcomb :
      (1 - oseenKappa M ν F) * formNorm A e ≤
        ν⁻¹ * (dualFormNorm A (nsNonlinearResidual A b ν f uCurr) +
          dualFormNorm A (nsNonlinearResidual A b ν f uPrev)) := by
    linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ h1mκ]
  linarith

end Lemma32

section Lemma33

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Successive difference $e_{k - s} = u_{k - s} - u_{k - s - 1}$ extracted from the history
window `uHist : Fin (m + 1) → V` (where `uHist 0 = u_k`, `uHist i = u_{k - i}`). -/
def histDiff {m : ℕ} (uHist : Fin (m + 1) → V) (s : Fin m) : V :=
  iterateDiff (uHist s.succ) (uHist s.castSucc)

omit [Module ℝ V] in
/-- Explicit formula unfolding `histDiff`. -/
lemma histDiff_def {m : ℕ} (uHist : Fin (m + 1) → V) (s : Fin m) :
    histDiff uHist s = uHist s.castSucc - uHist s.succ := by
  exact iterateDiff_def (uHist s.succ) (uHist s.castSucc)

/-- Prefix sum $S_{r+1} = \sum_{s=0}^{r} e_{k - s} = e_k + \dots + e_{k - r}$ of successive
differences in the history window `uHist`. -/
def histDiffPrefixSum {m : ℕ} (uHist : Fin (m + 1) → V) (r : Fin m) : V :=
  ∑ s : Fin m with s.1 ≤ r.1, histDiff uHist s

omit [Module ℝ V] in
/-- Explicit formula unfolding `histDiffPrefixSum`. -/
lemma histDiffPrefixSum_def {m : ℕ} (uHist : Fin (m + 1) → V) (r : Fin m) :
    histDiffPrefixSum uHist r = ∑ s : Fin m with s.1 ≤ r.1, histDiff uHist s := by
  rfl

omit [Module ℝ V] in
/-- Telescoping identity: $S_{r+1} = \sum_{s=0}^r (u_{k-s} - u_{k-s-1}) = u_k - u_{k - r - 1}$. -/
theorem histDiffPrefixSum_eq_sub {m : ℕ} (uHist : Fin (m + 1) → V) (r : Fin m) :
    histDiffPrefixSum uHist r = uHist 0 - uHist r.succ := by
  obtain ⟨k, hk⟩ := r
  induction k with
  | zero =>
    rw [histDiffPrefixSum_def]
    have hfilt :
        (Finset.univ.filter fun s : Fin m ↦ s.1 ≤ 0) = ({⟨0, hk⟩} : Finset (Fin m)) := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
      omega
    rw [hfilt, Finset.sum_singleton, histDiff_def]
    rfl
  | succ k ih =>
    have hk' : k < m := Nat.lt_of_succ_lt hk
    rw [histDiffPrefixSum_def]
    have hfilt :
        (Finset.univ.filter fun s : Fin m ↦ s.1 ≤ k + 1) =
          insert ⟨k + 1, hk⟩ (Finset.univ.filter fun s : Fin m ↦ s.1 ≤ k) := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    have hnotmem :
        (⟨k + 1, hk⟩ : Fin m) ∉ (Finset.univ.filter fun s : Fin m ↦ s.1 ≤ k) := by
      simp
    rw [hfilt, Finset.sum_insert hnotmem]
    have hprev : (∑ s : Fin m with s.1 ≤ k, histDiff uHist s) =
        histDiffPrefixSum uHist ⟨k, hk'⟩ := by
      rw [histDiffPrefixSum_def]
    rw [hprev, ih hk', histDiff_def]
    have hcast : (⟨k + 1, hk⟩ : Fin m).castSucc = (⟨k, hk'⟩ : Fin m).succ := by
      ext; rfl
    rw [hcast]
    abel

/-- Displacement $u_{k+1} - \tilde{u}_{k+1}$ for unit-sum weights $\alpha \in \mathbb{R}^{m+2}$
and $u_{k+1} = \alpha_{k+1} \tilde{u}_{k+1} + \sum_{i=0}^m \alpha_{k-i} u_{k-i}$:
$$u_{k+1} - \tilde{u}_{k+1} = -(1 - \alpha_{k+1}) w_{k+1}
  - \sum_{r=0}^{m-1} \alpha_{k - r - 1} S_{r+1}.$$ -/
theorem ngmres_sub_picard_eq {m : ℕ} (uHist : Fin (m + 1) → V) (uTilde : V)
    {α : Fin (m + 2) → ℝ} (hα : IsAffineWeight α) :
    affineComb (Fin.cons uTilde uHist) α - uTilde =
      (-(1 - α 0)) • picardResidual (uHist 0) uTilde -
        ∑ r : Fin m, α r.succ.succ • histDiffPrefixSum uHist r := by
  have hsum := isAffineWeight_iff.mp hα
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at hsum
  have hα1 : α (0 : Fin (m + 1)).succ = 1 - α 0 - ∑ r : Fin m, α r.succ.succ := by
    linarith
  rw [affineComb_def, Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  rw [hα1, neg_sub]
  simp_rw [histDiffPrefixSum_eq_sub, picardResidual_def, smul_sub, sub_smul, one_smul,
    Finset.sum_smul, Finset.sum_sub_distrib]
  abel

/-- Displacement $u_{k+1} - u_k$ expressed in terms of $w_{k+1}$ and the history differences
$S_{r+1} = u_k - u_{k - r - 1}$:
$$u_{k+1} - u_k = \alpha_{k+1} w_{k+1} - \sum_{r=0}^{m-1} \alpha_{k - r - 1} S_{r+1}.$$ -/
theorem ngmres_sub_curr_eq {m : ℕ} (uHist : Fin (m + 1) → V) (uTilde : V)
    {α : Fin (m + 2) → ℝ} (hα : IsAffineWeight α) :
    affineComb (Fin.cons uTilde uHist) α - uHist 0 =
      α 0 • picardResidual (uHist 0) uTilde -
        ∑ r : Fin m, α r.succ.succ • histDiffPrefixSum uHist r := by
  have hgi := ngmres_sub_picard_eq uHist uTilde hα
  have hsplit :
      affineComb (Fin.cons uTilde uHist) α - uHist 0 =
        (affineComb (Fin.cons uTilde uHist) α - uTilde) + picardResidual (uHist 0) uTilde := by
    simp only [picardResidual_def]
    abel
  rw [hsplit, hgi]
  simp only [neg_smul, sub_smul, one_smul]
  abel

/-- The four-block quadratic convective remainder functional $R \in V^*$ arising from expanding
$g(\alpha_0 \tilde{u}_{k+1} + \sum_{i=0}^m \alpha_{i+1} u_{k-i})$. -/
def ngmresRemainder (b : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) {m : ℕ}
    (uHist : Fin (m + 1) → V) (uTilde : V) (α : Fin (m + 2) → ℝ) : V →ₗ[ℝ] ℝ :=
  let w := picardResidual (uHist 0) uTilde
  let S := fun r : Fin m ↦ histDiffPrefixSum uHist r
  let D := α 0 • w - ∑ r : Fin m, α r.succ.succ • S r
  let tailSum := ∑ r : Fin m, α r.succ.succ • S r
  (-(1 - α 0)) • b D w
    - ∑ r : Fin m, α r.succ.succ • b D (S r)
    - b tailSum w
    - ∑ s : Fin m, b (∑ r : Fin m with s.1 ≤ r.1, α r.succ.succ • S r) (histDiff uHist s)

/-- Explicit formula unfolding `ngmresRemainder`. -/
lemma ngmresRemainder_def (b : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) {m : ℕ}
    (uHist : Fin (m + 1) → V) (uTilde : V) (α : Fin (m + 2) → ℝ) :
    ngmresRemainder b uHist uTilde α =
      let w := picardResidual (uHist 0) uTilde
      let S := fun r : Fin m ↦ histDiffPrefixSum uHist r
      let D := α 0 • w - ∑ r : Fin m, α r.succ.succ • S r
      let tailSum := ∑ r : Fin m, α r.succ.succ • S r
      (-(1 - α 0)) • b D w
        - ∑ r : Fin m, α r.succ.succ • b D (S r)
        - b tailSum w
        - ∑ s : Fin m, b (∑ r : Fin m with s.1 ≤ r.1, α r.succ.succ • S r) (histDiff uHist s) := by
  rfl

/-- Compact factored representation of `ngmresRemainder`, obtained by factoring the second argument
and exchanging the double sum over $s \le r$:
$$R = b(D, u_{k+1} - \tilde{u}_{k+1}) - \sum_{r=0}^{m-1} \alpha_{k-r-1} b(S_{r+1}, w_{k+1})
  - \sum_{r=0}^{m-1} \alpha_{k-r-1} b(S_{r+1}, S_{r+1}).$$ -/
theorem ngmresRemainder_eq_compact (b : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) {m : ℕ}
    (uHist : Fin (m + 1) → V) (uTilde : V) {α : Fin (m + 2) → ℝ} (hα : IsAffineWeight α) :
    ngmresRemainder b uHist uTilde α =
      b (α 0 • picardResidual (uHist 0) uTilde -
          ∑ r : Fin m, α r.succ.succ • histDiffPrefixSum uHist r)
        (affineComb (Fin.cons uTilde uHist) α - uTilde)
      - ∑ r : Fin m, α r.succ.succ •
          b (histDiffPrefixSum uHist r) (picardResidual (uHist 0) uTilde)
      - ∑ r : Fin m, α r.succ.succ •
          b (histDiffPrefixSum uHist r) (histDiffPrefixSum uHist r) := by
  ext χ
  rw [ngmresRemainder_def]
  dsimp only
  set w := picardResidual (uHist 0) uTilde
  set S : Fin m → V := fun r ↦ histDiffPrefixSum uHist r
  set D := α 0 • w - ∑ r : Fin m, α r.succ.succ • S r
  have h1 :
      b D (affineComb (Fin.cons uTilde uHist) α - uTilde) χ =
        (-(1 - α 0)) * b D w χ - ∑ r : Fin m, α r.succ.succ * b D (S r) χ := by
    rw [ngmres_sub_picard_eq uHist uTilde hα]
    simp only [map_sub, map_smul, map_sum, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.sum_apply, smul_eq_mul, w, S]
  have h2 :
      b (∑ r : Fin m, α r.succ.succ • S r) w χ =
        ∑ r : Fin m, α r.succ.succ * b (S r) w χ := by
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  have h3 :
      ∑ s : Fin m,
          b (∑ r : Fin m with s.1 ≤ r.1, α r.succ.succ • S r) (histDiff uHist s) χ =
        ∑ r : Fin m, α r.succ.succ * b (S r) (S r) χ := by
    have hlhs :
        ∑ s : Fin m,
            b (∑ r : Fin m with s.1 ≤ r.1, α r.succ.succ • S r) (histDiff uHist s) χ =
          ∑ s : Fin m, ∑ r : Fin m with s.1 ≤ r.1,
            α r.succ.succ * b (S r) (histDiff uHist s) χ := by
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    have hrhs :
        ∑ r : Fin m, α r.succ.succ * b (S r) (S r) χ =
          ∑ r : Fin m, ∑ s : Fin m with s.1 ≤ r.1,
            α r.succ.succ * b (S r) (histDiff uHist s) χ := by
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hSr : b (S r) (S r) χ =
          ∑ s : Fin m with s.1 ≤ r.1, b (S r) (histDiff uHist s) χ := by
        have hdef := congrArg (fun x ↦ b (S r) x χ) (histDiffPrefixSum_def uHist r)
        simpa only [map_sum, LinearMap.sum_apply] using hdef
      rw [hSr, Finset.mul_sum]
    rw [hlhs, hrhs]
    simp_rw [Finset.sum_filter]
    exact Finset.sum_comm
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.sum_apply, smul_eq_mul]
  rw [h1, h2, h3]

/-- General-depth nonlinear residual expansion: for any depth $m \ge 0$, arbitrary vectors
`uHist : Fin (m + 1) → V` and `uTilde : V`, and unit-sum affine weights
$\alpha \in \mathbb{R}^{m+2}$, setting
$u_{k+1} = \alpha_{k+1} \tilde{u}_{k+1} + \sum_{i=0}^m \alpha_{k-i} u_{k-i}$ gives
$$g(u_{k+1}) = \alpha_{k+1} g(\tilde{u}_{k+1}) + \sum_{i=0}^m \alpha_{k-i} g(u_{k-i}) + R.$$ -/
theorem nsNonlinearResidual_generalDepth_eq {A : V →ₗ[ℝ] V →ₗ[ℝ] ℝ}
    {b : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ} {ν : ℝ} {f : V →ₗ[ℝ] ℝ}
    {m : ℕ} (uHist : Fin (m + 1) → V) (uTilde : V)
    {α : Fin (m + 2) → ℝ} (hα : IsAffineWeight α) :
    nsNonlinearResidual A b ν f (affineComb (Fin.cons uTilde uHist) α) =
      affineComb (ngmresResidualTuple (nsNonlinearResidual A b ν f) uTilde uHist) α +
        ngmresRemainder b uHist uTilde α := by
  set uNext := affineComb (Fin.cons uTilde uHist) α
  set w := picardResidual (uHist 0) uTilde
  set S : Fin m → V := fun r ↦ histDiffPrefixSum uHist r
  set D := α 0 • w - ∑ r : Fin m, α r.succ.succ • S r
  have hsum := isAffineWeight_iff.mp hα
  rw [ngmresRemainder_eq_compact b uHist uTilde hα]
  ext χ
  have hlin :
      nsNonlinearResidual A b ν f uNext χ -
          affineComb (ngmresResidualTuple (nsNonlinearResidual A b ν f) uTilde uHist) α χ =
        b uNext uNext χ -
          (α 0 * b uTilde uTilde χ + ∑ i : Fin (m + 1), α i.succ * b (uHist i) (uHist i) χ) := by
    have hA_comb :
        A uNext χ = α 0 * A uTilde χ + ∑ i : Fin (m + 1), α i.succ * A (uHist i) χ := by
      simp only [uNext, affineComb_def, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
        map_add, map_sum, map_smul, LinearMap.add_apply, LinearMap.sum_apply,
        LinearMap.smul_apply, smul_eq_mul]
    have hf_comb :
        f χ = α 0 * f χ + ∑ i : Fin (m + 1), α i.succ * f χ := by
      rw [← Finset.sum_mul, ← add_mul, ← Fin.sum_univ_succ, hsum, one_mul]
    have hres_comb :
        affineComb (ngmresResidualTuple (nsNonlinearResidual A b ν f) uTilde uHist) α χ =
          ν * (α 0 * A uTilde χ + ∑ i : Fin (m + 1), α i.succ * A (uHist i) χ) +
            (α 0 * b uTilde uTilde χ +
              ∑ i : Fin (m + 1), α i.succ * b (uHist i) (uHist i) χ) -
            (α 0 * f χ + ∑ i : Fin (m + 1), α i.succ * f χ) := by
      simp only [affineComb_def, Fin.sum_univ_succ, ngmresResidualTuple_zero,
        ngmresResidualTuple_succ, LinearMap.add_apply, LinearMap.sum_apply,
        LinearMap.smul_apply, smul_eq_mul, nsNonlinearResidual_apply, mul_sub, mul_add,
        Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]
      have hswap :
          ∑ x : Fin m, ν * (α x.succ.succ * A (uHist x.succ) χ) =
            ∑ x : Fin m, α x.succ.succ * (ν * A (uHist x.succ) χ) :=
        Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hswap]
      ring
    rw [nsNonlinearResidual_apply, hres_comb, ← hA_comb, ← hf_comb]
    ring
  have hconv :
      b D (uNext - uTilde) χ -
          ∑ r : Fin m, α r.succ.succ * b (S r) w χ -
          ∑ r : Fin m, α r.succ.succ * b (S r) (S r) χ =
        b uNext uNext χ -
          (α 0 * b uTilde uTilde χ + ∑ i : Fin (m + 1), α i.succ * b (uHist i) (uHist i) χ) := by
    have hterm1 :
        b D (uNext - uTilde) χ =
          α 0 * b w (uNext - uTilde) χ -
            ∑ r : Fin m, α r.succ.succ * b (S r) (uNext - uTilde) χ := by
      have h1 : b D = α 0 • b w - ∑ r : Fin m, α r.succ.succ • b (S r) := by
        simp only [D, map_sub, map_sum, map_smul]
      rw [h1]
      simp only [LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    have hcombine :
        (∑ r : Fin m, α r.succ.succ * b (S r) (uNext - uTilde) χ) +
            (∑ r : Fin m, α r.succ.succ * b (S r) w χ) +
            (∑ r : Fin m, α r.succ.succ * b (S r) (S r) χ) =
          ∑ r : Fin m, α r.succ.succ * b (S r) (uNext - uHist r.succ) χ := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have harg : (uNext - uTilde) + w + S r = uNext - uHist r.succ := by
        simp only [w, S, picardResidual_def, histDiffPrefixSum_eq_sub]
        abel
      rw [← harg]
      simp only [map_add, LinearMap.add_apply]
      ring
    have hstep1 :
        b D (uNext - uTilde) χ -
            ∑ r : Fin m, α r.succ.succ * b (S r) w χ -
            ∑ r : Fin m, α r.succ.succ * b (S r) (S r) χ =
          α 0 * b w (uNext - uTilde) χ -
            ∑ r : Fin m, α r.succ.succ * b (S r) (uNext - uHist r.succ) χ := by
      linarith [hterm1, hcombine]
    rw [hstep1]
    have hα_split :
        α 0 + α (0 : Fin (m + 1)).succ + ∑ r : Fin m, α r.succ.succ = 1 := by
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at hsum
      linarith
    have hu :
        uNext = α 0 • uTilde + α (0 : Fin (m + 1)).succ • uHist 0 +
          ∑ r : Fin m, α r.succ.succ • uHist r.succ := by
      simp only [uNext, affineComb_def, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
      abel
    have hb_uNext_left :
        b uNext uNext χ =
          α 0 * b uTilde uNext χ + α (0 : Fin (m + 1)).succ * b (uHist 0) uNext χ +
            ∑ r : Fin m, α r.succ.succ * b (uHist r.succ) uNext χ := by
      have h1 := congrArg (fun x ↦ b x uNext χ) hu
      simpa only [map_add, map_sum, map_smul, LinearMap.add_apply, LinearMap.sum_apply,
        LinearMap.smul_apply, smul_eq_mul] using h1
    have hb_uNext_right :
        b (uHist 0) uNext χ =
          α 0 * b (uHist 0) uTilde χ + α (0 : Fin (m + 1)).succ * b (uHist 0) (uHist 0) χ +
            ∑ r : Fin m, α r.succ.succ * b (uHist 0) (uHist r.succ) χ := by
      have h2 := congrArg (fun x ↦ b (uHist 0) x χ) hu
      simpa only [map_add, map_sum, map_smul, LinearMap.add_apply, LinearMap.sum_apply,
        LinearMap.smul_apply, smul_eq_mul] using h2
    have hw_exp :
        b w (uNext - uTilde) χ =
          b uTilde uNext χ - b uTilde uTilde χ - b (uHist 0) uNext χ + b (uHist 0) uTilde χ := by
      simp only [w, picardResidual_def, map_sub, LinearMap.sub_apply]
      ring
    have hS_exp :
        ∑ r : Fin m, α r.succ.succ * b (S r) (uNext - uHist r.succ) χ =
          (∑ r : Fin m, α r.succ.succ) * b (uHist 0) uNext χ -
            ∑ r : Fin m, α r.succ.succ * b (uHist 0) (uHist r.succ) χ -
            ∑ r : Fin m, α r.succ.succ * b (uHist r.succ) uNext χ +
            ∑ r : Fin m, α r.succ.succ * b (uHist r.succ) (uHist r.succ) χ := by
      have hterm :
          ∀ r : Fin m,
            α r.succ.succ * b (S r) (uNext - uHist r.succ) χ =
              α r.succ.succ * b (uHist 0) uNext χ -
                α r.succ.succ * b (uHist 0) (uHist r.succ) χ -
                α r.succ.succ * b (uHist r.succ) uNext χ +
                α r.succ.succ * b (uHist r.succ) (uHist r.succ) χ := fun r ↦ by
        simp only [S, histDiffPrefixSum_eq_sub, map_sub, LinearMap.sub_apply]
        ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul]
    have hsum_i :
        ∑ i : Fin (m + 1), α i.succ * b (uHist i) (uHist i) χ =
          α (0 : Fin (m + 1)).succ * b (uHist 0) (uHist 0) χ +
            ∑ r : Fin m, α r.succ.succ * b (uHist r.succ) (uHist r.succ) χ :=
      Fin.sum_univ_succ _
    rw [hw_exp, hS_exp, hsum_i, hb_uNext_left]
    have hzero :
        (α 0 + α (0 : Fin (m + 1)).succ + ∑ r : Fin m, α r.succ.succ - 1) *
            b (uHist 0) uNext χ = 0 := by
      rw [hα_split, sub_self, zero_mul]
    linarith [hb_uNext_right, hzero]
  simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.sum_apply,
    LinearMap.smul_apply, smul_eq_mul]
  linarith

end Lemma33

section Theorem34

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Explicit quadratic-in-residuals constant $C(m, M, \nu, \kappa, \bar{\alpha})$ bounding
$\|R\|_{V'} \le C(m, M, \nu, \kappa, \bar{\alpha}) \sum_{i=0}^{m} \|g(u_{k-i})\|_{V'}^2$.
For $m = 0$, this collapses to $M \nu^{-2} \bar{\alpha}(1 + \bar{\alpha})$. -/
def ngmresGeneralDepthConst (m : ℕ) (M ν κ αBar : ℝ) : ℝ :=
  M * ν⁻¹ ^ 2 *
    (αBar * (1 + αBar)
      + 4 * (m : ℝ) * αBar * (1 + αBar) * ((m : ℝ) + 1) / (1 - κ)
      + 4 * ((m : ℝ) ^ 2 * αBar ^ 2 + (m : ℝ) * αBar) * ((m : ℝ) + 1) / (1 - κ) ^ 2)

/-- Explicit formula unfolding `ngmresGeneralDepthConst`. -/
lemma ngmresGeneralDepthConst_def (m : ℕ) (M ν κ αBar : ℝ) :
    ngmresGeneralDepthConst m M ν κ αBar =
      M * ν⁻¹ ^ 2 *
        (αBar * (1 + αBar)
          + 4 * (m : ℝ) * αBar * (1 + αBar) * ((m : ℝ) + 1) / (1 - κ)
          + 4 * ((m : ℝ) ^ 2 * αBar ^ 2 + (m : ℝ) * αBar) * ((m : ℝ) + 1) / (1 - κ) ^ 2) := by
  rfl

/-- Nonnegativity of `ngmresGeneralDepthConst` whenever $M \ge 0$, $\kappa < 1$, and
$\bar{\alpha} \ge 0$. -/
lemma ngmresGeneralDepthConst_nonneg (m : ℕ) {M ν κ αBar : ℝ}
    (hM : 0 ≤ M) (hκ : κ < 1) (hαBar : 0 ≤ αBar) :
    0 ≤ ngmresGeneralDepthConst m M ν κ αBar := by
  rw [ngmresGeneralDepthConst_def]
  have h1mκ : 0 < 1 - κ := sub_pos.mpr hκ
  positivity

private lemma sq_sum_fin_le_mul_sum_sq {n : ℕ} (x : Fin n → ℝ) :
    (∑ i : Fin n, x i) ^ 2 ≤ (n : ℝ) * ∑ i : Fin n, x i ^ 2 := by
  have h := _root_.sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin n))) (f := x)
  simpa using h

private lemma formNorm_sub_le_add {A : V →ₗ[ℝ] V →ₗ[ℝ] ℝ} (hA : IsInnerProductForm A) (x y : V) :
    formNorm A (x - y) ≤ formNorm A x + formNorm A y := by
  rw [sub_eq_add_neg]
  exact (formNorm_add_le hA x (-y)).trans (by rw [formNorm_neg])

/-- Explicit $V'$-norm remainder bound for general depth $m \ge 0$: assuming $\kappa < 1$ and
$|\alpha_j| \le \bar{\alpha}$ for all $j$,
$$\|R\|_{V'} \le C(m, M, \nu, \kappa, \bar{\alpha}) \sum_{i=0}^{m} \|g(u_{k-i})\|_{V'}^2.$$ -/
theorem dualFormNorm_ngmresRemainder_le {A : V →ₗ[ℝ] V →ₗ[ℝ] ℝ} (hA : IsInnerProductForm A)
    {b : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ} {ν M F αBar : ℝ}
    (hν : 0 < ν) (hM : 0 ≤ M) (hF : 0 ≤ F) (hκ : oseenKappa M ν F < 1)
    {f : V →ₗ[ℝ] ℝ} (hf : ∀ v : V, |f v| ≤ F * formNorm A v)
    {m : ℕ} (uHist : Fin (m + 1) → V) (uTilde : V) {α : Fin (m + 2) → ℝ}
    (hα : IsAffineWeight α) (hαBar : ∀ j : Fin (m + 2), |α j| ≤ αBar)
    (hskew : ∀ u w : V, b u w w = 0)
    (hb : ∀ x y z : V, |b x y z| ≤ M * formNorm A x * formNorm A y * formNorm A z)
    (hpic : IsOseenPicardStep A b ν f (uHist 0) uTilde)
    (hpicHist : ∀ s : Fin m, ∃ uT : V, IsOseenPicardStep A b ν f (uHist s.succ) uT) :
    dualFormNorm A (ngmresRemainder b uHist uTilde α) ≤
      ngmresGeneralDepthConst m M ν (oseenKappa M ν F) αBar *
        ∑ i : Fin (m + 1), dualFormNorm A (nsNonlinearResidual A b ν f (uHist i)) ^ 2 := by
  set κ := oseenKappa M ν F
  set w := picardResidual (uHist 0) uTilde
  set S : Fin m → V := fun r ↦ histDiffPrefixSum uHist r
  set D := α 0 • w - ∑ r : Fin m, α r.succ.succ • S r
  set W := formNorm A w
  set E₀ := ∑ s : Fin m, formNorm A (histDiff uHist s)
  set G₁ := ∑ i : Fin (m + 1), dualFormNorm A (nsNonlinearResidual A b ν f (uHist i))
  set G₂ := ∑ i : Fin (m + 1), dualFormNorm A (nsNonlinearResidual A b ν f (uHist i)) ^ 2
  have hαBar_nn : 0 ≤ αBar := (abs_nonneg (α 0)).trans (hαBar 0)
  have h1mκ : 0 < 1 - κ := sub_pos.mpr hκ
  have hW_nn : 0 ≤ W := formNorm_nonneg A w
  have hE₀_nn : 0 ≤ E₀ := Finset.sum_nonneg fun s _ ↦ formNorm_nonneg A _
  have hG₁_nn : 0 ≤ G₁ := Finset.sum_nonneg fun i _ ↦ dualFormNorm_nonneg A _
  have hG₂_nn : 0 ≤ G₂ := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have hS_le : ∀ r : Fin m, formNorm A (S r) ≤ E₀ := fun r ↦ by
    have htri : formNorm A (S r) ≤
        ∑ s : Fin m with s.1 ≤ r.1, formNorm A (histDiff uHist s) := by
      rw [show S r = ∑ s : Fin m with s.1 ≤ r.1, histDiff uHist s from
        histDiffPrefixSum_def uHist r]
      have hsum_le :
          ∀ t : Finset (Fin m),
            formNorm A (∑ s ∈ t, histDiff uHist s) ≤ ∑ s ∈ t, formNorm A (histDiff uHist s) := by
        intro t
        classical
        induction t using Finset.induction_on with
        | empty => simp
        | @insert a t' ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha]
          exact (formNorm_add_le hA _ _).trans (add_le_add le_rfl ih)
      exact hsum_le _
    refine htri.trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) ?_)
    intro s _ _
    exact formNorm_nonneg A _
  have htail_norm :
      formNorm A (∑ r : Fin m, α r.succ.succ • S r) ≤ (m : ℝ) * αBar * E₀ := by
    have hsum_le :
        ∀ t : Finset (Fin m),
          formNorm A (∑ r ∈ t, α r.succ.succ • S r) ≤
            ∑ r ∈ t, formNorm A (α r.succ.succ • S r) := by
      intro t
      classical
      induction t using Finset.induction_on with
      | empty => simp
      | @insert a t' ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        exact (formNorm_add_le hA _ _).trans (add_le_add le_rfl ih)
    calc
      formNorm A (∑ r : Fin m, α r.succ.succ • S r)
        ≤ ∑ r : Fin m, formNorm A (α r.succ.succ • S r) := hsum_le Finset.univ
      _ = ∑ r : Fin m, |α r.succ.succ| * formNorm A (S r) := by
          refine Finset.sum_congr rfl fun r _ ↦ formNorm_smul A _ _
      _ ≤ ∑ _r : Fin m, αBar * E₀ :=
          Finset.sum_le_sum fun r _ ↦
            mul_le_mul (hαBar r.succ.succ) (hS_le r) (formNorm_nonneg A _) hαBar_nn
      _ = (m : ℝ) * αBar * E₀ := by simp [mul_assoc]
  have hD_le : formNorm A D ≤ αBar * W + (m : ℝ) * αBar * E₀ := by
    calc
      formNorm A D ≤ formNorm A (α 0 • w) + formNorm A (∑ r : Fin m, α r.succ.succ • S r) :=
        formNorm_sub_le_add hA _ _
      _ = |α 0| * W + formNorm A (∑ r : Fin m, α r.succ.succ • S r) := by rw [formNorm_smul]
      _ ≤ αBar * W + (m : ℝ) * αBar * E₀ :=
        add_le_add (mul_le_mul_of_nonneg_right (hαBar 0) hW_nn) htail_norm
  have hsub_le :
      formNorm A (affineComb (Fin.cons uTilde uHist) α - uTilde) ≤
        (1 + αBar) * W + (m : ℝ) * αBar * E₀ := by
    rw [ngmres_sub_picard_eq uHist uTilde hα]
    have h1α : |-(1 - α 0)| ≤ 1 + αBar := by
      rw [abs_neg]
      calc
        |1 - α 0| = |1 + (-α 0)| := by ring_nf
        _ ≤ |1| + |-α 0| := abs_add_le 1 (-α 0)
        _ = 1 + |α 0| := by simp
        _ ≤ 1 + αBar := add_le_add le_rfl (hαBar 0)
    calc
      formNorm A ((-(1 - α 0)) • w - ∑ r : Fin m, α r.succ.succ • S r)
        ≤ formNorm A ((-(1 - α 0)) • w) + formNorm A (∑ r : Fin m, α r.succ.succ • S r) :=
          formNorm_sub_le_add hA _ _
      _ = |-(1 - α 0)| * W + formNorm A (∑ r : Fin m, α r.succ.succ • S r) := by
          rw [formNorm_smul]
      _ ≤ (1 + αBar) * W + (m : ℝ) * αBar * E₀ :=
          add_le_add (mul_le_mul_of_nonneg_right h1α hW_nn) htail_norm
  have hR_WE :
      dualFormNorm A (ngmresRemainder b uHist uTilde α) ≤
        M * (αBar * (1 + αBar) * W ^ 2
          + 2 * (m : ℝ) * αBar * (1 + αBar) * W * E₀
          + ((m : ℝ) ^ 2 * αBar ^ 2 + (m : ℝ) * αBar) * E₀ ^ 2) := by
    rw [ngmresRemainder_eq_compact b uHist uTilde hα]
    have hb1 : IsDualFormBounded A (b D (affineComb (Fin.cons uTilde uHist) α - uTilde)) :=
      isDualFormBounded_convective hb _ _
    have hb2 : IsDualFormBounded A (∑ r : Fin m, α r.succ.succ • b (S r) w) :=
      isDualFormBounded_sum Finset.univ fun r _ ↦ (isDualFormBounded_convective hb _ _).smul _
    have hb3 : IsDualFormBounded A (∑ r : Fin m, α r.succ.succ • b (S r) (S r)) :=
      isDualFormBounded_sum Finset.univ fun r _ ↦ (isDualFormBounded_convective hb _ _).smul _
    have htri1 := dualFormNorm_sub_le hA (hb1.sub hb2) hb3
    have htri2 := dualFormNorm_sub_le hA hb1 hb2
    have hterm1 :
        dualFormNorm A (b D (affineComb (Fin.cons uTilde uHist) α - uTilde)) ≤
          M * (αBar * W + (m : ℝ) * αBar * E₀) * ((1 + αBar) * W + (m : ℝ) * αBar * E₀) := by
      refine (dualFormNorm_convective_le hM hb _ _).trans ?_
      have hmul := mul_le_mul hD_le hsub_le (formNorm_nonneg A _) (by positivity)
      rw [mul_assoc]
      exact (mul_le_mul_of_nonneg_left hmul hM).trans_eq (by ring)
    have hterm2 :
        dualFormNorm A (∑ r : Fin m, α r.succ.succ • b (S r) w) ≤
          M * ((m : ℝ) * αBar * E₀ * W) := by
      calc
        dualFormNorm A (∑ r : Fin m, α r.succ.succ • b (S r) w)
          ≤ ∑ r : Fin m, dualFormNorm A (α r.succ.succ • b (S r) w) :=
            dualFormNorm_sum_le Finset.univ hA fun r _ ↦
              (isDualFormBounded_convective hb _ _).smul _
        _ = ∑ r : Fin m, |α r.succ.succ| * dualFormNorm A (b (S r) w) :=
            Finset.sum_congr rfl fun r _ ↦ dualFormNorm_smul A _ _
        _ ≤ ∑ _r : Fin m, αBar * (M * E₀ * W) :=
            Finset.sum_le_sum fun r _ ↦
              mul_le_mul (hαBar r.succ.succ)
                ((dualFormNorm_convective_le hM hb (S r) w).trans
                  (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hS_le r) hM) hW_nn))
                (dualFormNorm_nonneg A _) hαBar_nn
        _ = M * ((m : ℝ) * αBar * E₀ * W) := by simp; ring
    have hterm3 :
        dualFormNorm A (∑ r : Fin m, α r.succ.succ • b (S r) (S r)) ≤
          M * ((m : ℝ) * αBar * E₀ ^ 2) := by
      calc
        dualFormNorm A (∑ r : Fin m, α r.succ.succ • b (S r) (S r))
          ≤ ∑ r : Fin m, dualFormNorm A (α r.succ.succ • b (S r) (S r)) :=
            dualFormNorm_sum_le Finset.univ hA fun r _ ↦
              (isDualFormBounded_convective hb _ _).smul _
        _ = ∑ r : Fin m, |α r.succ.succ| * dualFormNorm A (b (S r) (S r)) :=
            Finset.sum_congr rfl fun r _ ↦ dualFormNorm_smul A _ _
        _ ≤ ∑ _r : Fin m, αBar * (M * E₀ * E₀) :=
            Finset.sum_le_sum fun r _ ↦
              mul_le_mul (hαBar r.succ.succ)
                ((dualFormNorm_convective_le hM hb (S r) (S r)).trans
                  (mul_le_mul (mul_le_mul_of_nonneg_left (hS_le r) hM) (hS_le r)
                    (formNorm_nonneg A _) (mul_nonneg hM hE₀_nn)))
                (dualFormNorm_nonneg A _) hαBar_nn
        _ = M * ((m : ℝ) * αBar * E₀ ^ 2) := by simp; ring
    linarith [htri1, htri2, hterm1, hterm2, hterm3]
  have hW_le : W ≤ ν⁻¹ * dualFormNorm A (nsNonlinearResidual A b ν f (uHist 0)) :=
    formNorm_picardResidual_le hA hν (hskew _ _)
      (isDualFormBounded_nsNonlinearResidual hA hb (isDualFormBounded_iff.mpr ⟨F, hf⟩) (uHist 0))
      hpic
  have hE₀_le : E₀ ≤ (2 * ν⁻¹ / (1 - κ)) * G₁ := by
    have hterm :
        ∀ s : Fin m,
          formNorm A (histDiff uHist s) ≤
            (ν⁻¹ / (1 - κ)) *
              (dualFormNorm A (nsNonlinearResidual A b ν f (uHist s.castSucc)) +
                dualFormNorm A (nsNonlinearResidual A b ν f (uHist s.succ))) := fun s ↦ by
      obtain ⟨uT, huT⟩ := hpicHist s
      exact formNorm_iterateDiff_le hA hν hM hF hκ hf (hskew _) (hskew _) hb huT
    have hsum1 :
        ∑ s : Fin m, dualFormNorm A (nsNonlinearResidual A b ν f (uHist s.castSucc)) ≤ G₁ := by
      have := Fin.sum_univ_castSucc (fun i : Fin (m + 1) ↦
        dualFormNorm A (nsNonlinearResidual A b ν f (uHist i)))
      have hlast : 0 ≤ dualFormNorm A (nsNonlinearResidual A b ν f (uHist (Fin.last m))) :=
        dualFormNorm_nonneg A _
      linarith
    have hsum2 :
        ∑ s : Fin m, dualFormNorm A (nsNonlinearResidual A b ν f (uHist s.succ)) ≤ G₁ := by
      have := Fin.sum_univ_succ (fun i : Fin (m + 1) ↦
        dualFormNorm A (nsNonlinearResidual A b ν f (uHist i)))
      have hfirst : 0 ≤ dualFormNorm A (nsNonlinearResidual A b ν f (uHist 0)) :=
        dualFormNorm_nonneg A _
      linarith
    calc
      E₀ ≤ ∑ s : Fin m,
          (ν⁻¹ / (1 - κ)) *
            (dualFormNorm A (nsNonlinearResidual A b ν f (uHist s.castSucc)) +
              dualFormNorm A (nsNonlinearResidual A b ν f (uHist s.succ))) :=
        Finset.sum_le_sum fun s _ ↦ hterm s
      _ = (ν⁻¹ / (1 - κ)) *
          ((∑ s : Fin m, dualFormNorm A (nsNonlinearResidual A b ν f (uHist s.castSucc))) +
            (∑ s : Fin m, dualFormNorm A (nsNonlinearResidual A b ν f (uHist s.succ)))) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib]
      _ ≤ (ν⁻¹ / (1 - κ)) * (G₁ + G₁) :=
        mul_le_mul_of_nonneg_left (add_le_add hsum1 hsum2)
          (div_nonneg (inv_nonneg.mpr hν.le) h1mκ.le)
      _ = (2 * ν⁻¹ / (1 - κ)) * G₁ := by ring
  have hg0_le_G₁ : dualFormNorm A (nsNonlinearResidual A b ν f (uHist 0)) ≤ G₁ :=
    Finset.single_le_sum (f := fun i : Fin (m + 1) ↦
      dualFormNorm A (nsNonlinearResidual A b ν f (uHist i)))
      (fun i _ ↦ dualFormNorm_nonneg A _) (Finset.mem_univ 0)
  have hg0_sq_le_G₂ : dualFormNorm A (nsNonlinearResidual A b ν f (uHist 0)) ^ 2 ≤ G₂ :=
    Finset.single_le_sum (f := fun i : Fin (m + 1) ↦
      dualFormNorm A (nsNonlinearResidual A b ν f (uHist i)) ^ 2)
      (fun i _ ↦ sq_nonneg _) (Finset.mem_univ 0)
  have hCS : G₁ ^ 2 ≤ ((m : ℝ) + 1) * G₂ := by
    have h := sq_sum_fin_le_mul_sum_sq (fun i : Fin (m + 1) ↦
      dualFormNorm A (nsNonlinearResidual A b ν f (uHist i)))
    simpa [Nat.cast_add, Nat.cast_one] using h
  have hW_sq : W ^ 2 ≤ ν⁻¹ ^ 2 * G₂ := by
    calc
      W ^ 2 ≤ (ν⁻¹ * dualFormNorm A (nsNonlinearResidual A b ν f (uHist 0))) ^ 2 :=
        pow_le_pow_left₀ hW_nn hW_le 2
      _ = ν⁻¹ ^ 2 * dualFormNorm A (nsNonlinearResidual A b ν f (uHist 0)) ^ 2 := by ring
      _ ≤ ν⁻¹ ^ 2 * G₂ := mul_le_mul_of_nonneg_left hg0_sq_le_G₂ (sq_nonneg _)
  have hWE₀ : W * E₀ ≤ (2 * ν⁻¹ ^ 2 * ((m : ℝ) + 1) / (1 - κ)) * G₂ := by
    calc
      W * E₀ ≤ (ν⁻¹ * dualFormNorm A (nsNonlinearResidual A b ν f (uHist 0))) *
          ((2 * ν⁻¹ / (1 - κ)) * G₁) :=
        mul_le_mul hW_le hE₀_le hE₀_nn (mul_nonneg (inv_nonneg.mpr hν.le) (dualFormNorm_nonneg A _))
      _ ≤ (ν⁻¹ * G₁) * ((2 * ν⁻¹ / (1 - κ)) * G₁) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hg0_le_G₁ (inv_nonneg.mpr hν.le))
          (by positivity)
      _ = (2 * ν⁻¹ ^ 2 / (1 - κ)) * G₁ ^ 2 := by ring
      _ ≤ (2 * ν⁻¹ ^ 2 / (1 - κ)) * (((m : ℝ) + 1) * G₂) :=
        mul_le_mul_of_nonneg_left hCS (by positivity)
      _ = (2 * ν⁻¹ ^ 2 * ((m : ℝ) + 1) / (1 - κ)) * G₂ := by ring
  have hE₀_sq : E₀ ^ 2 ≤ (4 * ν⁻¹ ^ 2 * ((m : ℝ) + 1) / (1 - κ) ^ 2) * G₂ := by
    calc
      E₀ ^ 2 ≤ ((2 * ν⁻¹ / (1 - κ)) * G₁) ^ 2 := pow_le_pow_left₀ hE₀_nn hE₀_le 2
      _ = (4 * ν⁻¹ ^ 2 / (1 - κ) ^ 2) * G₁ ^ 2 := by field_simp [h1mκ.ne']; ring
      _ ≤ (4 * ν⁻¹ ^ 2 / (1 - κ) ^ 2) * (((m : ℝ) + 1) * G₂) :=
        mul_le_mul_of_nonneg_left hCS (by positivity)
      _ = (4 * ν⁻¹ ^ 2 * ((m : ℝ) + 1) / (1 - κ) ^ 2) * G₂ := by ring
  have hpart1 :
      αBar * (1 + αBar) * W ^ 2 ≤ αBar * (1 + αBar) * (ν⁻¹ ^ 2 * G₂) :=
    mul_le_mul_of_nonneg_left hW_sq (by positivity)
  have hpart2 :
      2 * (m : ℝ) * αBar * (1 + αBar) * W * E₀ ≤
        2 * (m : ℝ) * αBar * (1 + αBar) * ((2 * ν⁻¹ ^ 2 * ((m : ℝ) + 1) / (1 - κ)) * G₂) := by
    have hmul : 2 * (m : ℝ) * αBar * (1 + αBar) * W * E₀ =
        (2 * (m : ℝ) * αBar * (1 + αBar)) * (W * E₀) := by ring
    rw [hmul]
    exact mul_le_mul_of_nonneg_left hWE₀ (by positivity)
  have hpart3 :
      ((m : ℝ) ^ 2 * αBar ^ 2 + (m : ℝ) * αBar) * E₀ ^ 2 ≤
        ((m : ℝ) ^ 2 * αBar ^ 2 + (m : ℝ) * αBar) *
          ((4 * ν⁻¹ ^ 2 * ((m : ℝ) + 1) / (1 - κ) ^ 2) * G₂) :=
    mul_le_mul_of_nonneg_left hE₀_sq (by positivity)
  refine hR_WE.trans ?_
  rw [ngmresGeneralDepthConst_def]
  have hsum_parts :
      αBar * (1 + αBar) * W ^ 2 + 2 * (m : ℝ) * αBar * (1 + αBar) * W * E₀ +
          ((m : ℝ) ^ 2 * αBar ^ 2 + (m : ℝ) * αBar) * E₀ ^ 2 ≤
        ν⁻¹ ^ 2 *
          (αBar * (1 + αBar)
            + 4 * (m : ℝ) * αBar * (1 + αBar) * ((m : ℝ) + 1) / (1 - κ)
            + 4 * ((m : ℝ) ^ 2 * αBar ^ 2 + (m : ℝ) * αBar) * ((m : ℝ) + 1) / (1 - κ) ^ 2) *
          G₂ :=
    (add_le_add (add_le_add hpart1 hpart2) hpart3).trans_eq (by ring)
  exact (mul_le_mul_of_nonneg_left hsum_parts hM).trans_eq (by ring)

/-- General-depth one-step convergence bounds with explicit constant: assuming $\kappa < 1$ and
$\max_j |\alpha_j| \le \bar{\alpha}$, for any depth $m \ge 0$,
$$\|g(u_{k+1})\|_{V'} \le \theta_{k+1} \|g(u_k)\|_{V'}
  + C(m, M, \nu, \kappa, \bar{\alpha}) \sum_{i=0}^{m} \|g(u_{k-i})\|_{V'}^2,$$
$$\|g(u_{k+1})\|_{V'} \le \gamma_{k+1} \kappa \|g(u_k)\|_{V'}
  + C(m, M, \nu, \kappa, \bar{\alpha}) \sum_{i=0}^{m} \|g(u_{k-i})\|_{V'}^2.$$ -/
theorem thm_ngmres_generalDepth_explicit {A : V →ₗ[ℝ] V →ₗ[ℝ] ℝ} (hA : IsInnerProductForm A)
    {b : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ} {ν M F αBar : ℝ}
    (hν : 0 < ν) (hM : 0 ≤ M) (hF : 0 ≤ F) (hκ : oseenKappa M ν F < 1)
    {f : V →ₗ[ℝ] ℝ} (hf : ∀ v : V, |f v| ≤ F * formNorm A v)
    {m : ℕ} (uHist : Fin (m + 1) → V) (uTilde uNext : V) (α : Fin (m + 2) → ℝ)
    (hαBar : ∀ j : Fin (m + 2), |α j| ≤ αBar)
    (hskew : ∀ u w : V, b u w w = 0)
    (hb : ∀ x y z : V, |b x y z| ≤ M * formNorm A x * formNorm A y * formNorm A z)
    (hstep : IsNGMRESStep A b ν f uHist uTilde α uNext)
    (hpicHist : ∀ s : Fin m, ∃ uT : V, IsOseenPicardStep A b ν f (uHist s.succ) uT) :
    dualFormNorm A (nsNonlinearResidual A b ν f uNext) ≤
        ngmresGainTheta A
            (ngmresResidualTuple (nsNonlinearResidual A b ν f) uTilde uHist) α *
          dualFormNorm A (nsNonlinearResidual A b ν f (uHist 0)) +
        ngmresGeneralDepthConst m M ν (oseenKappa M ν F) αBar *
          ∑ i : Fin (m + 1), dualFormNorm A (nsNonlinearResidual A b ν f (uHist i)) ^ 2 ∧
      dualFormNorm A (nsNonlinearResidual A b ν f uNext) ≤
        ngmresGainGamma A
            (ngmresResidualTuple (nsNonlinearResidual A b ν f) uTilde uHist) α *
          oseenKappa M ν F *
          dualFormNorm A (nsNonlinearResidual A b ν f (uHist 0)) +
        ngmresGeneralDepthConst m M ν (oseenKappa M ν F) αBar *
          ∑ i : Fin (m + 1), dualFormNorm A (nsNonlinearResidual A b ν f (uHist i)) ^ 2 := by
  obtain ⟨hpic, hmin, huNext⟩ := isNGMRESStep_iff.mp hstep
  have hα : IsAffineWeight α := (isDualAffineMinimizer_iff.mp hmin).1
  subst huNext
  rw [nsNonlinearResidual_generalDepth_eq uHist uTilde hα]
  have hf_bdd : IsDualFormBounded A f := isDualFormBounded_iff.mpr ⟨F, hf⟩
  have hcomb_bdd : IsDualFormBounded A
      (affineComb (ngmresResidualTuple (nsNonlinearResidual A b ν f) uTilde uHist) α) := by
    rw [affineComb_def]
    refine isDualFormBounded_sum Finset.univ fun j _ ↦ ?_
    refine Fin.cases ?_ (fun i ↦ ?_) j
    · simpa using (isDualFormBounded_nsNonlinearResidual hA hb hf_bdd uTilde).smul (α 0)
    · simpa using (isDualFormBounded_nsNonlinearResidual hA hb hf_bdd (uHist i)).smul (α i.succ)
  have hrem_bdd : IsDualFormBounded A (ngmresRemainder b uHist uTilde α) := by
    rw [ngmresRemainder_eq_compact b uHist uTilde hα]
    exact ((isDualFormBounded_convective hb _ _).sub
      (isDualFormBounded_sum Finset.univ fun r _ ↦
        (isDualFormBounded_convective hb _ _).smul _)).sub
      (isDualFormBounded_sum Finset.univ fun r _ ↦
        (isDualFormBounded_convective hb _ _).smul _)
  have htri := dualFormNorm_add_le hA hcomb_bdd hrem_bdd
  have hR := dualFormNorm_ngmresRemainder_le hA hν hM hF hκ hf uHist uTilde hα hαBar hskew hb
    hpic hpicHist
  have htheta :
      dualFormNorm A
          (affineComb (ngmresResidualTuple (nsNonlinearResidual A b ν f) uTilde uHist) α) =
        ngmresGainTheta A
            (ngmresResidualTuple (nsNonlinearResidual A b ν f) uTilde uHist) α *
          dualFormNorm A (nsNonlinearResidual A b ν f (uHist 0)) := by
    have h := hmin.dualFormNorm_affineComb_eq_theta_mul
    have hr1 : ngmresResidualTuple (nsNonlinearResidual A b ν f) uTilde uHist 1 =
        nsNonlinearResidual A b ν f (uHist 0) := ngmresResidualTuple_succ _ _ _ 0
    rwa [hr1] at h
  have hgamma :
      dualFormNorm A
          (affineComb (ngmresResidualTuple (nsNonlinearResidual A b ν f) uTilde uHist) α) ≤
        ngmresGainGamma A
            (ngmresResidualTuple (nsNonlinearResidual A b ν f) uTilde uHist) α *
          oseenKappa M ν F *
          dualFormNorm A (nsNonlinearResidual A b ν f (uHist 0)) := by
    have h := hmin.dualFormNorm_affineComb_eq_gamma_mul
    have hr0 : ngmresResidualTuple (nsNonlinearResidual A b ν f) uTilde uHist 0 =
        nsNonlinearResidual A b ν f uTilde := ngmresResidualTuple_zero _ _ _
    rw [hr0] at h
    rw [h, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (dualFormNorm_nsNonlinearResidual_picard_le hA hν hM hF hf (hskew _) hb hpic)
      (ngmresGainGamma_nonneg A _ _)
  exact ⟨htri.trans (by rw [htheta]; exact add_le_add le_rfl hR),
    htri.trans (add_le_add hgamma hR)⟩

/-- Uniform $\mathcal{O}(\cdot)$ general-depth convergence bounds: there exists a constant
$C \ge 0$ depending only on $(m, M, \nu, F, \bar{\alpha})$ (independent of the iterates) such
that for every NGMRES step of depth $m \ge 0$ with $|\alpha_j| \le \bar{\alpha}$,
$$\|g(u_{k+1})\|_{V'} \le \theta_{k+1} \|g(u_k)\|_{V'}
  + C \sum_{i=0}^{m} \|g(u_{k-i})\|_{V'}^2,$$
$$\|g(u_{k+1})\|_{V'} \le \gamma_{k+1} \kappa \|g(u_k)\|_{V'}
  + C \sum_{i=0}^{m} \|g(u_{k-i})\|_{V'}^2.$$ -/
theorem thm_ngmres_generalDepth {A : V →ₗ[ℝ] V →ₗ[ℝ] ℝ} (hA : IsInnerProductForm A)
    {b : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ} {ν M F αBar : ℝ}
    (hν : 0 < ν) (hM : 0 ≤ M) (hF : 0 ≤ F) (hκ : oseenKappa M ν F < 1) (hαBar : 0 ≤ αBar)
    {f : V →ₗ[ℝ] ℝ} (hf : ∀ v : V, |f v| ≤ F * formNorm A v)
    (hskew : ∀ u w : V, b u w w = 0)
    (hb : ∀ x y z : V, |b x y z| ≤ M * formNorm A x * formNorm A y * formNorm A z)
    (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (uHist : Fin (m + 1) → V) (uTilde uNext : V) (α : Fin (m + 2) → ℝ),
        (∀ j : Fin (m + 2), |α j| ≤ αBar) →
        IsNGMRESStep A b ν f uHist uTilde α uNext →
        (∀ s : Fin m, ∃ uT : V, IsOseenPicardStep A b ν f (uHist s.succ) uT) →
        dualFormNorm A (nsNonlinearResidual A b ν f uNext) ≤
            ngmresGainTheta A
                (ngmresResidualTuple (nsNonlinearResidual A b ν f) uTilde uHist) α *
              dualFormNorm A (nsNonlinearResidual A b ν f (uHist 0)) +
            C * ∑ i : Fin (m + 1), dualFormNorm A (nsNonlinearResidual A b ν f (uHist i)) ^ 2 ∧
          dualFormNorm A (nsNonlinearResidual A b ν f uNext) ≤
            ngmresGainGamma A
                (ngmresResidualTuple (nsNonlinearResidual A b ν f) uTilde uHist) α *
              oseenKappa M ν F *
              dualFormNorm A (nsNonlinearResidual A b ν f (uHist 0)) +
            C * ∑ i : Fin (m + 1), dualFormNorm A (nsNonlinearResidual A b ν f (uHist i)) ^ 2 :=
  ⟨ngmresGeneralDepthConst m M ν (oseenKappa M ν F) αBar,
    ngmresGeneralDepthConst_nonneg m hM hκ hαBar,
    fun uHist uTilde uNext α hαB hstep hpicHist ↦
      thm_ngmres_generalDepth_explicit hA hν hM hF hκ hf uHist uTilde uNext α hαB hskew hb
        hstep hpicHist⟩

/-- Sequence-indexed general-depth convergence bounds for an iterate sequence $u : \mathbb{N} \to V$
and any depth $m \le k$, expressing the quadratic tail over $j \in \{k - m, \dots, k\}$. -/
theorem thm_ngmres_generalDepth_seq {A : V →ₗ[ℝ] V →ₗ[ℝ] ℝ} (hA : IsInnerProductForm A)
    {b : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ} {ν M F αBar : ℝ}
    (hν : 0 < ν) (hM : 0 ≤ M) (hF : 0 ≤ F) (hκ : oseenKappa M ν F < 1)
    {f : V →ₗ[ℝ] ℝ} (hf : ∀ v : V, |f v| ≤ F * formNorm A v)
    (hskew : ∀ u w : V, b u w w = 0)
    (hb : ∀ x y z : V, |b x y z| ≤ M * formNorm A x * formNorm A y * formNorm A z)
    {m k : ℕ} (hmk : m ≤ k) (u : ℕ → V) (uTilde : V) (α : Fin (m + 2) → ℝ)
    (hαBar : ∀ j : Fin (m + 2), |α j| ≤ αBar)
    (hstep : IsNGMRESStep A b ν f (fun i : Fin (m + 1) ↦ u (k - i.1)) uTilde α (u (k + 1)))
    (hpicHist : ∀ j ∈ Finset.Icc (k - m) (k - 1), ∃ uT : V, IsOseenPicardStep A b ν f (u j) uT) :
    let uHist : Fin (m + 1) → V := fun i ↦ u (k - i.1)
    dualFormNorm A (nsNonlinearResidual A b ν f (u (k + 1))) ≤
        ngmresGainTheta A
            (ngmresResidualTuple (nsNonlinearResidual A b ν f) uTilde uHist) α *
          dualFormNorm A (nsNonlinearResidual A b ν f (u k)) +
        ngmresGeneralDepthConst m M ν (oseenKappa M ν F) αBar *
          ∑ j ∈ Finset.Icc (k - m) k, dualFormNorm A (nsNonlinearResidual A b ν f (u j)) ^ 2 ∧
      dualFormNorm A (nsNonlinearResidual A b ν f (u (k + 1))) ≤
        ngmresGainGamma A
            (ngmresResidualTuple (nsNonlinearResidual A b ν f) uTilde uHist) α *
          oseenKappa M ν F *
          dualFormNorm A (nsNonlinearResidual A b ν f (u k)) +
        ngmresGeneralDepthConst m M ν (oseenKappa M ν F) αBar *
          ∑ j ∈ Finset.Icc (k - m) k, dualFormNorm A (nsNonlinearResidual A b ν f (u j)) ^ 2 := by
  intro uHist
  have hpicFin : ∀ s : Fin m, ∃ uT : V, IsOseenPicardStep A b ν f (uHist s.succ) uT := by
    intro s
    refine hpicHist (k - (s.1 + 1)) ?_
    simp only [Finset.mem_Icc]
    omega
  have hsum_eq :
      ∑ i : Fin (m + 1), dualFormNorm A (nsNonlinearResidual A b ν f (uHist i)) ^ 2 =
        ∑ j ∈ Finset.Icc (k - m) k, dualFormNorm A (nsNonlinearResidual A b ν f (u j)) ^ 2 := by
    refine Finset.sum_nbij (fun i : Fin (m + 1) ↦ k - i.1) ?_ ?_ ?_ ?_
    · intro i _
      simp only [Finset.mem_Icc]
      omega
    · intro i₁ _ i₂ _ h
      dsimp only at h
      ext
      omega
    · intro j hj
      simp only [Finset.mem_coe, Finset.mem_Icc] at hj
      refine ⟨⟨k - j, by omega⟩, Finset.mem_univ _, ?_⟩
      dsimp only
      omega
    · intro i _
      rfl
  have hmain := thm_ngmres_generalDepth_explicit hA hν hM hF hκ hf uHist uTilde (u (k + 1)) α
    hαBar hskew hb hstep hpicFin
  simpa only [uHist, Fin.val_zero, Nat.sub_zero, hsum_eq] using hmain

end Theorem34

end Papers.arxiv_2604_12922
