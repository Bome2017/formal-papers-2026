module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jorge Buescu, Saber N. Elaydi, and
   Henrique M. Oliveira, "Evolutionary Entropy Shapes Reproductive Lifespan in Age-Structured
   Populations", arXiv:2606.22001 (v1), https://arxiv.org/abs/2606.22001. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Papers.arxiv_2606_22001.LeslieFramework
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Open-Group Leslie Matrices and Infinite Geometric-Tail Entropy Functionals

This module formalizes Section 2.3 of Buescu, Elaydi, and Oliveira (`arXiv:2606.22001v1`):
open-group Leslie projection matrices with terminal persistence parameter $\rho$, the equivalence
between nonzero right eigenvectors and the open-group Euler--Lotka characteristic equation, the
infinite geometric-tail Euler--Lotka survivorship sequence $\ell_{\omega + k} = \ell_\omega q^k$,
finite-time cohort extinction, and exact closed-form infinite series evaluations for $S_\infty$,
$M_\infty$, $C_\infty$, $T_\infty$, and $H_\infty$.

## Main declarations

* `Papers.arxiv_2606_22001.openGroupLeslieMatrix`, `Papers.arxiv_2606_22001.openGroupRatio`,
  `Papers.arxiv_2606_22001.openGroupEulerLotkaVec`: open-group $\omega \times \omega$ Leslie
  matrix with terminal persistence $\rho$, rescaled geometric ratio $q = \rho / \lambda$, and
  candidate right eigenvector.
* `Papers.arxiv_2606_22001.mulVec_openGroupLeslieMatrix_iff`,
  `Papers.arxiv_2606_22001.exists_ne_zero_mulVec_openGroupLeslieMatrix_iff`: exact equivalence
  between nonzero right eigenvectors of `openGroupLeslieMatrix` and the open-group Euler--Lotka
  equation $\sum_{j=1}^{\omega-1} \ell_j m_j + \ell_\omega m_\omega / (1 - q) = 1$.
* `Papers.arxiv_2606_22001.openGroupEl`, `Papers.arxiv_2606_22001.exists_openGroup_tail_lt_one`,
  `Papers.arxiv_2606_22001.openGroup_eulerLotka_sum_eq`: geometric-tail survivorship weights,
  finite-time cohort extinction, and infinite-tail Euler--Lotka series identity.
* `Papers.arxiv_2606_22001.openSurvMass`, `Papers.arxiv_2606_22001.openFirstMoment`,
  `Papers.arxiv_2606_22001.openLogDispersion`, `Papers.arxiv_2606_22001.openGenTime`,
  `Papers.arxiv_2606_22001.openShannonEntropy`, `Papers.arxiv_2606_22001.openEvolEntropy`,
  `Papers.arxiv_2606_22001.openSurvMass_eq_add_tsum`,
  `Papers.arxiv_2606_22001.openFirstMoment_eq_add_tsum`,
  `Papers.arxiv_2606_22001.openLogDispersion_eq_sub_tsum`,
  `Papers.arxiv_2606_22001.openShannonEntropy_eq`,
  `Papers.arxiv_2606_22001.openShannonEntropy_div_openGenTime_eq`: closed-form infinite-tail
  functional components $S_\infty, M_\infty, C_\infty, T_\infty, \Psi_\infty, H_\infty$ and series
  summation theorems.

## Source correspondence

* Section 2.3: `openGroupLeslieMatrix` through
  `openShannonEntropy_div_openGenTime_eq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_22001

open Matrix
open scoped BigOperators

noncomputable section

/-! ### Open-group Leslie matrices and right-eigenvector Euler--Lotka characterization -/

/-- The open-group $\omega \times \omega$ Leslie matrix, which coincides with `pureLeslieMatrix`
except at the bottom-right corner $(\omega - 1, \omega - 1)$ (for $\omega \ge 2$), where the entry
$\rho$ records the probability of remaining in the terminal age class. -/
def openGroupLeslieMatrix (ω : ℕ) (m s : ℕ → ℝ) (ρ : ℝ) : Matrix (Fin ω) (Fin ω) ℝ :=
  Matrix.of fun i j ↦
    if i.val = 0 then m (j.val + 1)
    else if i.val = j.val + 1 then s (j.val + 1)
    else if i.val + 1 = ω ∧ j.val + 1 = ω then ρ else 0

theorem openGroupLeslieMatrix_def (ω : ℕ) (m s : ℕ → ℝ) (ρ : ℝ) :
    openGroupLeslieMatrix ω m s ρ =
      Matrix.of fun i j ↦
        if i.val = 0 then m (j.val + 1)
        else if i.val = j.val + 1 then s (j.val + 1)
        else if i.val + 1 = ω ∧ j.val + 1 = ω then ρ else 0 := by rfl

@[simp, grind =]
theorem openGroupLeslieMatrix_apply (ω : ℕ) (m s : ℕ → ℝ) (ρ : ℝ) (i j : Fin ω) :
    openGroupLeslieMatrix ω m s ρ i j =
      if i.val = 0 then m (j.val + 1)
      else if i.val = j.val + 1 then s (j.val + 1)
      else if i.val + 1 = ω ∧ j.val + 1 = ω then ρ else 0 := by rfl

/-- An open-group Leslie matrix with terminal persistence $\rho = 0$ reduces to the pure Leslie
matrix. -/
@[simp, grind =]
theorem openGroupLeslieMatrix_zero (ω : ℕ) (m s : ℕ → ℝ) :
    openGroupLeslieMatrix ω m s 0 = pureLeslieMatrix ω m s := by
  ext i j; simp [openGroupLeslieMatrix_apply, pureLeslieMatrix_apply]

/-- For $\omega \ge 2$, the bottom-right entry of `openGroupLeslieMatrix` equals $\rho$. -/
theorem openGroupLeslieMatrix_bottom_right {ω : ℕ} (m s : ℕ → ℝ) (ρ : ℝ) {i j : Fin ω}
    (hω : 2 ≤ ω) (hi : i.val + 1 = ω) (hj : j.val + 1 = ω) :
    openGroupLeslieMatrix ω m s ρ i j = ρ := by
  rw [openGroupLeslieMatrix_apply]; split_ifs <;> first | rfl | omega

/-- Away from the bottom-right corner, `openGroupLeslieMatrix` agrees with `pureLeslieMatrix`. -/
theorem openGroupLeslieMatrix_eq_pureLeslieMatrix_of_ne {ω : ℕ} (m s : ℕ → ℝ) (ρ : ℝ)
    {i j : Fin ω} (h : ¬(i.val + 1 = ω ∧ j.val + 1 = ω)) :
    openGroupLeslieMatrix ω m s ρ i j = pureLeslieMatrix ω m s i j := by
  simp [openGroupLeslieMatrix_apply, pureLeslieMatrix_apply, h]

/-- The rescaled open-group ratio $q = \rho / \lambda$ governing the geometric survivorship tail
beyond age class $\omega$. -/
def openGroupRatio (ρ lam : ℝ) : ℝ := ρ / lam

@[simp, grind =]
theorem openGroupRatio_def (ρ lam : ℝ) : openGroupRatio ρ lam = ρ / lam := by rfl

/-- Candidate right eigenvector of the open-group $\omega \times \omega$ Leslie matrix, equal to
$\ell_{i+1}$ for $i + 1 < \omega$ and to $\ell_\omega / (1 - \rho / \lambda)$ in the terminal age
class $i = \omega - 1$. -/
def openGroupEulerLotkaVec (ω : ℕ) (s : ℕ → ℝ) (ρ lam : ℝ) (i : Fin ω) : ℝ :=
  if i.val + 1 < ω then elWeight (cumSurvivorship s) lam (i.val + 1)
  else elWeight (cumSurvivorship s) lam ω / (1 - openGroupRatio ρ lam)

theorem openGroupEulerLotkaVec_def (ω : ℕ) (s : ℕ → ℝ) (ρ lam : ℝ) (i : Fin ω) :
    openGroupEulerLotkaVec ω s ρ lam i =
      if i.val + 1 < ω then elWeight (cumSurvivorship s) lam (i.val + 1)
      else elWeight (cumSurvivorship s) lam ω / (1 - openGroupRatio ρ lam) := by rfl

@[simp, grind =]
theorem openGroupEulerLotkaVec_of_lt {ω : ℕ} (s : ℕ → ℝ) (ρ lam : ℝ) {i : Fin ω}
    (hi : i.val + 1 < ω) :
    openGroupEulerLotkaVec ω s ρ lam i = elWeight (cumSurvivorship s) lam (i.val + 1) := by
  simp [openGroupEulerLotkaVec, hi]

@[simp, grind =]
theorem openGroupEulerLotkaVec_of_ge {ω : ℕ} (s : ℕ → ℝ) (ρ lam : ℝ) {i : Fin ω}
    (hi : ω ≤ i.val + 1) :
    openGroupEulerLotkaVec ω s ρ lam i =
      elWeight (cumSurvivorship s) lam ω / (1 - openGroupRatio ρ lam) := by
  simp [openGroupEulerLotkaVec, not_lt.mpr hi]

private lemma mulVec_openGroup_zero {ω : ℕ} (m s : ℕ → ℝ) (ρ : ℝ) (v : Fin ω → ℝ)
    (hω : 1 ≤ ω) :
    (openGroupLeslieMatrix ω m s ρ *ᵥ v) ⟨0, hω⟩ = ∑ j : Fin ω, m (j.val + 1) * v j := by
  simp [Matrix.mulVec, dotProduct, openGroupLeslieMatrix_apply]

private lemma mulVec_openGroup_mid {ω : ℕ} (m s : ℕ → ℝ) (ρ : ℝ) (v : Fin ω → ℝ)
    {k : ℕ} (hk : k + 2 < ω) :
    (openGroupLeslieMatrix ω m s ρ *ᵥ v) ⟨k + 1, by omega⟩ = s (k + 1) * v ⟨k, by omega⟩ := by
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single ⟨k, by omega⟩]
  · simp [openGroupLeslieMatrix_apply]
  · intro j _ hj
    have hval : k ≠ j.val := fun h ↦ hj (Fin.ext h.symm)
    have hnot : k + 1 + 1 ≠ ω := by omega
    simp [openGroupLeslieMatrix_apply, hval, hnot]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma mulVec_openGroup_last {ω : ℕ} (m s : ℕ → ℝ) (ρ : ℝ) (v : Fin ω → ℝ)
    (hω : 2 ≤ ω) :
    (openGroupLeslieMatrix ω m s ρ *ᵥ v) ⟨ω - 1, by omega⟩ =
      s (ω - 1) * v ⟨ω - 2, by omega⟩ + ρ * v ⟨ω - 1, by omega⟩ := by
  set j₀ : Fin ω := ⟨ω - 2, by omega⟩
  set j₁ : Fin ω := ⟨ω - 1, by omega⟩
  have hj01 : j₀ ≠ j₁ := fun h ↦ by have := congrArg Fin.val h; dsimp [j₀, j₁] at this; omega
  rw [Matrix.mulVec, dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ j₀),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hj01.symm, Finset.mem_univ j₁⟩)]
  have hrest : ∑ j ∈ (Finset.univ.erase j₀).erase j₁,
      openGroupLeslieMatrix ω m s ρ j₁ j * v j = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hj1 : j ≠ j₁ := (Finset.mem_erase.mp hj).1
    have hj0 : j ≠ j₀ := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hj)).1
    have hv0 : j₁.val ≠ 0 := by dsimp [j₁]; omega
    have hv1 : j₁.val ≠ j.val + 1 := fun h ↦ hj0 (Fin.ext (by dsimp [j₀, j₁] at *; omega))
    have hv2 : j.val + 1 ≠ ω := fun h ↦ hj1 (Fin.ext (by dsimp [j₁]; omega))
    rw [openGroupLeslieMatrix_apply]; split_ifs <;> first | exact zero_mul _ | omega
  have h_at_j0 : openGroupLeslieMatrix ω m s ρ j₁ j₀ = s (ω - 1) := by
    have hv1 : j₁.val = j₀.val + 1 := by dsimp [j₀, j₁]; omega
    have hv2 : j₀.val + 1 = ω - 1 := by dsimp [j₀]; omega
    simp [openGroupLeslieMatrix_apply, hv1, hv2]; omega
  have h_at_j1 : openGroupLeslieMatrix ω m s ρ j₁ j₁ = ρ :=
    openGroupLeslieMatrix_bottom_right m s ρ hω (by dsimp [j₁]; omega) (by dsimp [j₁]; omega)
  rw [hrest, add_zero, h_at_j0, h_at_j1]

private lemma sum_fin_openGroupEulerLotkaVec {ω : ℕ} (hω : 2 ≤ ω) (m s : ℕ → ℝ) (ρ lam : ℝ) :
    (∑ j : Fin ω, m (j.val + 1) * openGroupEulerLotkaVec ω s ρ lam j) =
      (∑ j ∈ Finset.Ico 1 ω, elWeight (cumSurvivorship s) lam j * m j) +
        elWeight (cumSurvivorship s) lam ω * m ω / (1 - openGroupRatio ρ lam) := by
  set j₁ : Fin ω := ⟨ω - 1, by omega⟩
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j₁)]
  have hlast : m (j₁.val + 1) * openGroupEulerLotkaVec ω s ρ lam j₁ =
      elWeight (cumSurvivorship s) lam ω * m ω / (1 - openGroupRatio ρ lam) := by
    have hj1_eq : j₁.val + 1 = ω := by dsimp [j₁]; omega
    rw [openGroupEulerLotkaVec_of_ge s ρ lam (by omega), hj1_eq, mul_div_assoc', mul_comm]
  have hinit : ∑ j ∈ Finset.univ.erase j₁, m (j.val + 1) * openGroupEulerLotkaVec ω s ρ lam j =
      ∑ k ∈ Finset.Ico 1 ω, elWeight (cumSurvivorship s) lam k * m k := by
    refine Finset.sum_nbij (fun j ↦ j.val + 1) (fun j hj ↦ ?_)
      (fun a _ b _ h ↦ Fin.ext (by dsimp only at h; omega))
      (fun k hk ↦ ?_) (fun j hj ↦ ?_)
    · have hj_ne : j ≠ j₁ := (Finset.mem_erase.mp hj).1
      have hlt : j.val + 1 < ω := by
        by_contra hge; apply hj_ne; exact Fin.ext (by dsimp [j₁]; omega)
      exact Finset.mem_Ico.mpr ⟨by omega, hlt⟩
    · rw [Finset.mem_coe, Finset.mem_Ico] at hk
      refine ⟨⟨k - 1, by omega⟩, ?_, by dsimp only; omega⟩
      rw [Finset.mem_coe, Finset.mem_erase]
      exact ⟨fun h ↦ by have := congrArg Fin.val h; dsimp [j₁] at this; omega,
        Finset.mem_univ _⟩
    · have hj_ne : j ≠ j₁ := (Finset.mem_erase.mp hj).1
      have hlt : j.val + 1 < ω := by
        by_contra hge; apply hj_ne; exact Fin.ext (by dsimp [j₁]; omega)
      rw [openGroupEulerLotkaVec_of_lt s ρ lam hlt, mul_comm]
  rw [hinit, hlast]

/-- For $\omega \ge 2$, $\lambda \ne 0$, and $q = \rho / \lambda \ne 1$, the vector
`openGroupEulerLotkaVec ω s ρ lam` is a right eigenvector of `openGroupLeslieMatrix ω m s ρ`
with eigenvalue $\lambda$ if and only if the open-group Euler--Lotka equation
$\sum_{j=1}^{\omega-1} \ell_j m_j + \ell_\omega m_\omega / (1 - q) = 1$ holds. -/
theorem mulVec_openGroupLeslieMatrix_iff {ω : ℕ} (hω : 2 ≤ ω) (m s : ℕ → ℝ) {ρ lam : ℝ}
    (hlam : lam ≠ 0) (hq : openGroupRatio ρ lam ≠ 1) :
    openGroupLeslieMatrix ω m s ρ *ᵥ openGroupEulerLotkaVec ω s ρ lam =
        lam • openGroupEulerLotkaVec ω s ρ lam ↔
      (∑ j ∈ Finset.Ico 1 ω, elWeight (cumSurvivorship s) lam j * m j) +
        elWeight (cumSurvivorship s) lam ω * m ω / (1 - openGroupRatio ρ lam) = 1 := by
  have h1q : 1 - openGroupRatio ρ lam ≠ 0 := sub_ne_zero.mpr hq.symm
  have hlam_sub : lam - ρ ≠ 0 := by
    intro hsub; apply h1q
    rw [openGroupRatio_def, sub_eq_zero]
    exact ((div_eq_one_iff_eq hlam).mpr (by linarith)).symm
  have htop_lhs : (openGroupLeslieMatrix ω m s ρ *ᵥ openGroupEulerLotkaVec ω s ρ lam)
      ⟨0, by omega⟩ =
      (∑ j ∈ Finset.Ico 1 ω, elWeight (cumSurvivorship s) lam j * m j) +
        elWeight (cumSurvivorship s) lam ω * m ω / (1 - openGroupRatio ρ lam) := by
    rw [mulVec_openGroup_zero m s ρ _ (by omega), sum_fin_openGroupEulerLotkaVec hω]
  have htop_rhs : (lam • openGroupEulerLotkaVec ω s ρ lam) ⟨0, by omega⟩ = 1 := by
    have hlt : (⟨0, by omega⟩ : Fin ω).val + 1 < ω := by dsimp; omega
    rw [Pi.smul_apply, smul_eq_mul, openGroupEulerLotkaVec_of_lt s ρ lam hlt]
    simp [elWeight_def, hlam]
  constructor
  · intro heig
    have h0 := congrFun heig ⟨0, by omega⟩
    rwa [htop_lhs, htop_rhs] at h0
  · intro hEL
    ext ⟨i, hi⟩
    by_cases hi0 : i = 0
    · subst hi0; rw [htop_lhs, htop_rhs, hEL]
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi0
      by_cases hmid : k + 2 < ω
      · rw [mulVec_openGroup_mid m s ρ _ hmid, Pi.smul_apply, smul_eq_mul,
          openGroupEulerLotkaVec_of_lt s ρ lam (by dsimp; omega),
          openGroupEulerLotkaVec_of_lt s ρ lam (by dsimp; omega),
          elWeight_def, elWeight_def]
        dsimp only
        rw [cumSurvivorship_succ s (by omega : 1 ≤ k + 1), pow_succ lam (k + 1)]
        have hlamk : lam ^ (k + 1) ≠ 0 := pow_ne_zero (k + 1) hlam
        field_simp [hlam, hlamk]
      · have hlast_eq : k + 1 = ω - 1 := by omega
        have hfin : (⟨k + 1, hi⟩ : Fin ω) = ⟨ω - 1, by omega⟩ := Fin.ext hlast_eq
        rw [hfin, mulVec_openGroup_last m s ρ _ hω, Pi.smul_apply, smul_eq_mul,
          openGroupEulerLotkaVec_of_lt s ρ lam (by dsimp; omega),
          openGroupEulerLotkaVec_of_ge s ρ lam (by dsimp; omega)]
        dsimp only
        have hidx : ω - 2 + 1 = ω - 1 := by omega
        have hω_succ : (ω - 1) + 1 = ω := by omega
        have hcs : cumSurvivorship s (ω - 1) * s (ω - 1) = cumSurvivorship s ω := by
          have h1 := cumSurvivorship_succ s (by omega : 1 ≤ ω - 1)
          rwa [hω_succ, eq_comm] at h1
        have hpow : lam ^ ω = lam ^ (ω - 1) * lam := by
          conv_lhs => rw [← hω_succ, pow_succ]
        have hlam_w : lam ^ (ω - 1) ≠ 0 := pow_ne_zero (ω - 1) hlam
        rw [hidx, elWeight_def, elWeight_def, openGroupRatio_def]
        have lhs_rw : s (ω - 1) * (cumSurvivorship s (ω - 1) / lam ^ (ω - 1)) =
            cumSurvivorship s ω / lam ^ (ω - 1) := by
          rw [← mul_div_assoc, mul_comm (s (ω - 1)), hcs]
        rw [lhs_rw, hpow]
        field_simp [hlam, hlam_w, h1q, hlam_sub]
        ring

/-- For $\omega \ge 2$, $\lambda \ne 0$, and $q = \rho / \lambda \ne 1$, the open-group Leslie
matrix `openGroupLeslieMatrix ω m s ρ` admits a nonzero right eigenvector with eigenvalue
$\lambda$ if and only if $\sum_{j=1}^{\omega-1} \ell_j m_j + \ell_\omega m_\omega / (1 - q) = 1$. -/
theorem exists_ne_zero_mulVec_openGroupLeslieMatrix_iff {ω : ℕ} (hω : 2 ≤ ω) (m s : ℕ → ℝ)
    {ρ lam : ℝ} (hlam : lam ≠ 0) (hq : openGroupRatio ρ lam ≠ 1) :
    (∃ v : Fin ω → ℝ, v ≠ 0 ∧ openGroupLeslieMatrix ω m s ρ *ᵥ v = lam • v) ↔
      (∑ j ∈ Finset.Ico 1 ω, elWeight (cumSurvivorship s) lam j * m j) +
        elWeight (cumSurvivorship s) lam ω * m ω / (1 - openGroupRatio ρ lam) = 1 := by
  have h1q : 1 - openGroupRatio ρ lam ≠ 0 := sub_ne_zero.mpr hq.symm
  have hlam_sub : lam - ρ ≠ 0 := by
    intro hsub; apply h1q
    rw [openGroupRatio_def, sub_eq_zero]
    exact ((div_eq_one_iff_eq hlam).mpr (by linarith)).symm
  constructor
  · rintro ⟨v, hv_ne, hv_eig⟩
    have hmid : ∀ (n : ℕ) (hn : n + 1 < ω),
        v ⟨n, by omega⟩ =
          (lam * v ⟨0, by omega⟩) * elWeight (cumSurvivorship s) lam (n + 1) := by
      intro n
      induction n with
      | zero =>
        intro hn
        simp only [zero_add, elWeight_def, cumSurvivorship_one, pow_one]
        field_simp [hlam]
      | succ k ih =>
        intro hk
        have hstep := congrFun hv_eig ⟨k + 1, by omega⟩
        rw [mulVec_openGroup_mid m s ρ v hk, Pi.smul_apply, smul_eq_mul,
          ih (by omega)] at hstep
        have hcs := cumSurvivorship_succ s (by omega : 1 ≤ k + 1)
        have hlamk : lam ^ (k + 1) ≠ 0 := pow_ne_zero (k + 1) hlam
        apply mul_left_cancel₀ hlam
        rw [← hstep, elWeight_def, elWeight_def, hcs, pow_succ lam (k + 1)]
        field_simp [hlam, hlamk]
    have hlast : v ⟨ω - 1, by omega⟩ =
        (lam * v ⟨0, by omega⟩) *
          (elWeight (cumSurvivorship s) lam ω / (1 - openGroupRatio ρ lam)) := by
      have hstep := congrFun hv_eig ⟨ω - 1, by omega⟩
      rw [mulVec_openGroup_last m s ρ v hω, Pi.smul_apply, smul_eq_mul,
        hmid (ω - 2) (by omega)] at hstep
      have hidx : ω - 2 + 1 = ω - 1 := by omega
      have hω_succ : (ω - 1) + 1 = ω := by omega
      have hcs : cumSurvivorship s (ω - 1) * s (ω - 1) = cumSurvivorship s ω := by
        have h1 := cumSurvivorship_succ s (by omega : 1 ≤ ω - 1)
        rwa [hω_succ, eq_comm] at h1
      have hpow : lam ^ ω = lam ^ (ω - 1) * lam := by
        conv_lhs => rw [← hω_succ, pow_succ]
      have hlam_w : lam ^ (ω - 1) ≠ 0 := pow_ne_zero (ω - 1) hlam
      apply mul_left_cancel₀ hlam_sub
      have hlhs : (lam - ρ) * v ⟨ω - 1, by omega⟩ =
          s (ω - 1) * (lam * v ⟨0, by omega⟩ *
            elWeight (cumSurvivorship s) lam (ω - 2 + 1)) := by linarith
      rw [hlhs, hidx, elWeight_def, elWeight_def, openGroupRatio_def, hpow]
      have hmul_cs : s (ω - 1) * (lam * v ⟨0, by omega⟩ *
          (cumSurvivorship s (ω - 1) / lam ^ (ω - 1))) =
          lam * v ⟨0, by omega⟩ * (cumSurvivorship s ω / lam ^ (ω - 1)) := by
        rw [← hcs]; ring
      rw [hmul_cs]
      field_simp [hlam, hlam_w, h1q, hlam_sub]
    have hv_eq : v = (lam * v ⟨0, by omega⟩) • openGroupEulerLotkaVec ω s ρ lam := by
      ext ⟨n, hn⟩
      rw [Pi.smul_apply, smul_eq_mul]
      by_cases hn_lt : n + 1 < ω
      · rw [openGroupEulerLotkaVec_of_lt s ρ lam hn_lt]; exact hmid n hn_lt
      · have hn_val : n = ω - 1 := by omega
        have hn_eq : (⟨n, hn⟩ : Fin ω) = ⟨ω - 1, by omega⟩ := Fin.ext hn_val
        rw [openGroupEulerLotkaVec_of_ge s ρ lam (not_lt.mp hn_lt), hn_eq, hlast]
    have hscale_ne : lam * v ⟨0, by omega⟩ ≠ 0 := by
      intro h0; apply hv_ne; rw [hv_eq, h0, zero_smul]
    rw [hv_eq, Matrix.mulVec_smul, smul_comm] at hv_eig
    exact (mulVec_openGroupLeslieMatrix_iff hω m s hlam hq).mp
      (smul_right_injective (Fin ω → ℝ) hscale_ne hv_eig)
  · intro hEL
    refine ⟨openGroupEulerLotkaVec ω s ρ lam, ?_,
      (mulVec_openGroupLeslieMatrix_iff hω m s hlam hq).mpr hEL⟩
    intro hzero
    have h0 := congrFun hzero ⟨0, by omega⟩
    have hlt : (⟨0, by omega⟩ : Fin ω).val + 1 < ω := by dsimp; omega
    rw [openGroupEulerLotkaVec_of_lt s ρ lam hlt] at h0
    simp [elWeight_def, hlam] at h0

/-! ### Infinite geometric-tail survivorship and closed-form entropy series -/

/-- The extended Euler--Lotka survivorship sequence of an open-group Leslie population with
geometric tail $\ell_{\omega + k} = \ell_\omega q^k$ for $k \ge 0$. -/
def openGroupEl (ell : ℕ → ℝ) (ω : ℕ) (q : ℝ) (j : ℕ) : ℝ :=
  if j < ω then ell j else ell ω * q ^ (j - ω)

theorem openGroupEl_def (ell : ℕ → ℝ) (ω : ℕ) (q : ℝ) (j : ℕ) :
    openGroupEl ell ω q j = if j < ω then ell j else ell ω * q ^ (j - ω) := by rfl

@[simp, grind =]
theorem openGroupEl_of_lt (ell : ℕ → ℝ) (ω : ℕ) (q : ℝ) {j : ℕ} (h : j < ω) :
    openGroupEl ell ω q j = ell j := by simp [openGroupEl, h]

@[simp, grind =]
theorem openGroupEl_add (ell : ℕ → ℝ) (ω : ℕ) (q : ℝ) (k : ℕ) :
    openGroupEl ell ω q (ω + k) = ell ω * q ^ k := by
  have h : ¬(ω + k < ω) := by omega
  simp [openGroupEl, h]

@[simp, grind =]
theorem openGroupEl_self (ell : ℕ → ℝ) (ω : ℕ) (q : ℝ) :
    openGroupEl ell ω q ω = ell ω := by simpa using openGroupEl_add ell ω q 0

/-- Effective extinction of the open-group geometric tail: for any initial population factor $N_0$,
terminal survivorship weight $\ell_\omega$, and ratio $q \in [0, 1)$, there exists a cycle $k$ such
that $N_0 \ell_\omega q^k < 1$. -/
theorem exists_openGroup_tail_lt_one (N₀ ell_ω q : ℝ) (hq0 : 0 ≤ q) (hq1 : q < 1) :
    ∃ k : ℕ, N₀ * ell_ω * q ^ k < 1 := by
  by_cases hle : N₀ * ell_ω ≤ 0
  · refine ⟨1, ?_⟩
    linarith [mul_nonpos_of_nonpos_of_nonneg hle (pow_nonneg hq0 1)]
  · push Not at hle
    rcases exists_pow_lt_of_lt_one (one_div_pos.mpr hle) hq1 with ⟨k, hk⟩
    exact ⟨k, (lt_div_iff₀' hle).mp hk⟩

/-- Geometric series evaluation of the terminal reproductive contributions
$\sum_{k=0}^\infty \ell_{\omega + k} m_\omega = \ell_\omega m_\omega / (1 - q)$ for
$\ell = \text{openGroupEl}$ and $q \in [0, 1)$. -/
theorem tsum_openGroup_tail_fertility (ell m : ℕ → ℝ) (ω : ℕ) {q : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q < 1) :
    (∑' k : ℕ, openGroupEl ell ω q (ω + k) * m ω) = ell ω * m ω / (1 - q) := by
  have hcongr : (fun k : ℕ ↦ openGroupEl ell ω q (ω + k) * m ω) =
      fun k : ℕ ↦ (ell ω * m ω) * q ^ k := by
    ext k; rw [openGroupEl_add]; ring
  rw [hcongr, tsum_mul_left, tsum_geometric_of_lt_one hq0 hq1, div_eq_mul_inv]

/-- Open-group Euler--Lotka sum identity under constant terminal fertility
$m_{\omega + k} = m_\omega$ and $q \in [0, 1)$:
$\sum_{j=1}^{\omega-1} \ell_j^{\mathrm{open}} m_j +
\sum_{k=0}^\infty \ell_{\omega + k}^{\mathrm{open}} m_\omega =
\sum_{j=1}^{\omega-1} \ell_j m_j + \ell_\omega m_\omega / (1 - q)$. -/
theorem openGroup_eulerLotka_sum_eq (ell m : ℕ → ℝ) (ω : ℕ) {q : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q < 1) :
    (∑ j ∈ Finset.Ico 1 ω, openGroupEl ell ω q j * m j) +
        (∑' k : ℕ, openGroupEl ell ω q (ω + k) * m ω) =
      (∑ j ∈ Finset.Ico 1 ω, ell j * m j) + ell ω * m ω / (1 - q) := by
  rw [tsum_openGroup_tail_fertility ell m ω hq0 hq1]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [openGroupEl_of_lt ell ω q (Finset.mem_Ico.mp hj).2]

/-- The open-group total survivorship mass
$S_\infty = \sum_{j=A}^{\omega-1} \ell_j + \ell_\omega / (1 - q)$. -/
def openSurvMass (ell : ℕ → ℝ) (A ω : ℕ) (q : ℝ) : ℝ :=
  (∑ j ∈ Finset.Ico A ω, ell j) + ell ω / (1 - q)

theorem openSurvMass_def (ell : ℕ → ℝ) (A ω : ℕ) (q : ℝ) :
    openSurvMass ell A ω q = (∑ j ∈ Finset.Ico A ω, ell j) + ell ω / (1 - q) := by rfl

/-- The open-group first temporal moment
$M_\infty = \sum_{j=A}^{\omega-1} j \ell_j + \ell_\omega (\omega / (1 - q) + q / (1 - q)^2)$. -/
def openFirstMoment (ell : ℕ → ℝ) (A ω : ℕ) (q : ℝ) : ℝ :=
  (∑ j ∈ Finset.Ico A ω, (j : ℝ) * ell j) + ell ω * ((ω : ℝ) / (1 - q) + q / (1 - q) ^ 2)

theorem openFirstMoment_def (ell : ℕ → ℝ) (A ω : ℕ) (q : ℝ) :
    openFirstMoment ell A ω q =
      (∑ j ∈ Finset.Ico A ω, (j : ℝ) * ell j) +
        ell ω * ((ω : ℝ) / (1 - q) + q / (1 - q) ^ 2) := by rfl

/-- The open-group logarithmic survivorship dispersion
$C_\infty = -\sum_{j=A}^{\omega-1} \ell_j \log \ell_j - \ell_\omega \log \ell_\omega / (1 - q) -
\ell_\omega q \log q / (1 - q)^2$. -/
def openLogDispersion (ell : ℕ → ℝ) (A ω : ℕ) (q : ℝ) : ℝ :=
  -(∑ j ∈ Finset.Ico A ω, ell j * Real.log (ell j)) -
    ell ω * Real.log (ell ω) / (1 - q) - ell ω * q * Real.log q / (1 - q) ^ 2

theorem openLogDispersion_def (ell : ℕ → ℝ) (A ω : ℕ) (q : ℝ) :
    openLogDispersion ell A ω q =
      -(∑ j ∈ Finset.Ico A ω, ell j * Real.log (ell j)) -
        ell ω * Real.log (ell ω) / (1 - q) - ell ω * q * Real.log q / (1 - q) ^ 2 := by rfl

/-- The open-group generation time $T_\infty = M_\infty / S_\infty$. -/
def openGenTime (ell : ℕ → ℝ) (A ω : ℕ) (q : ℝ) : ℝ :=
  openFirstMoment ell A ω q / openSurvMass ell A ω q

theorem openGenTime_def (ell : ℕ → ℝ) (A ω : ℕ) (q : ℝ) :
    openGenTime ell A ω q = openFirstMoment ell A ω q / openSurvMass ell A ω q := by rfl

/-- The open-group evolutionary entropy functional
$H_\infty = (S_\infty \log S_\infty + C_\infty) / M_\infty$. -/
def openEvolEntropy (ell : ℕ → ℝ) (A ω : ℕ) (q : ℝ) : ℝ :=
  (openSurvMass ell A ω q * Real.log (openSurvMass ell A ω q) + openLogDispersion ell A ω q) /
    openFirstMoment ell A ω q

theorem openEvolEntropy_def (ell : ℕ → ℝ) (A ω : ℕ) (q : ℝ) :
    openEvolEntropy ell A ω q =
      (openSurvMass ell A ω q * Real.log (openSurvMass ell A ω q) + openLogDispersion ell A ω q) /
        openFirstMoment ell A ω q := by rfl

/-- Series evaluation of the open-group total survivorship mass:
$\sum_{j=A}^{\omega-1} \ell_j + \sum_{k=0}^\infty \ell_\omega q^k = S_\infty$ for $q \in [0, 1)$. -/
theorem openSurvMass_eq_add_tsum (ell : ℕ → ℝ) (A ω : ℕ) {q : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q < 1) :
    (∑ j ∈ Finset.Ico A ω, ell j) + (∑' k : ℕ, ell ω * q ^ k) = openSurvMass ell A ω q := by
  rw [openSurvMass, tsum_mul_left, tsum_geometric_of_lt_one hq0 hq1, div_eq_mul_inv]

private lemma norm_lt_one_of_nonneg_of_lt_one {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) : ‖q‖ < 1 := by
  rwa [Real.norm_of_nonneg hq0]

private lemma summable_coe_mul_geometric {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Summable (fun k : ℕ ↦ (k : ℝ) * q ^ k) :=
  (hasSum_coe_mul_geometric_of_norm_lt_one (norm_lt_one_of_nonneg_of_lt_one hq0 hq1)).summable

private lemma tsum_coe_mul_geometric {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    (∑' k : ℕ, (k : ℝ) * q ^ k) = q / (1 - q) ^ 2 :=
  (hasSum_coe_mul_geometric_of_norm_lt_one (norm_lt_one_of_nonneg_of_lt_one hq0 hq1)).tsum_eq

/-- Series evaluation of the open-group first temporal moment:
$\sum_{j=A}^{\omega-1} j \ell_j + \sum_{k=0}^\infty (\omega + k) \ell_\omega q^k = M_\infty$
for $q \in [0, 1)$. -/
theorem openFirstMoment_eq_add_tsum (ell : ℕ → ℝ) (A ω : ℕ) {q : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q < 1) :
    (∑ j ∈ Finset.Ico A ω, (j : ℝ) * ell j) +
      (∑' k : ℕ, ((ω : ℝ) + (k : ℝ)) * (ell ω * q ^ k)) = openFirstMoment ell A ω q := by
  have hgeom : Summable (fun k : ℕ ↦ q ^ k) := summable_geometric_of_lt_one hq0 hq1
  have hkgeom : Summable (fun k : ℕ ↦ (k : ℝ) * q ^ k) := summable_coe_mul_geometric hq0 hq1
  have hcongr : (fun k : ℕ ↦ ((ω : ℝ) + (k : ℝ)) * (ell ω * q ^ k)) =
      fun k : ℕ ↦ (ell ω * (ω : ℝ)) * q ^ k + ell ω * ((k : ℝ) * q ^ k) := by ext k; ring
  rw [hcongr, (hgeom.mul_left (ell ω * (ω : ℝ))).tsum_add (hkgeom.mul_left (ell ω)),
    tsum_mul_left, tsum_mul_left, tsum_geometric_of_lt_one hq0 hq1,
    tsum_coe_mul_geometric hq0 hq1, openFirstMoment]
  ring

/-- Series evaluation of the open-group logarithmic survivorship dispersion:
$-\sum_{j=A}^{\omega-1} \ell_j \log \ell_j -
\sum_{k=0}^\infty (\ell_\omega q^k) \log (\ell_\omega q^k) = C_\infty$
for $q \in (0, 1)$ and $\ell_\omega \ge 0$. -/
theorem openLogDispersion_eq_sub_tsum (ell : ℕ → ℝ) (A ω : ℕ) {q : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hell : 0 ≤ ell ω) :
    -(∑ j ∈ Finset.Ico A ω, ell j * Real.log (ell j)) -
      (∑' k : ℕ, (ell ω * q ^ k) * Real.log (ell ω * q ^ k)) = openLogDispersion ell A ω q := by
  rcases eq_or_lt_of_le hell with h0 | hpos
  · simp [openLogDispersion, ← h0]
  · have hq_nonneg : 0 ≤ q := le_of_lt hq0
    have hgeom : Summable (fun k : ℕ ↦ q ^ k) := summable_geometric_of_lt_one hq_nonneg hq1
    have hkgeom : Summable (fun k : ℕ ↦ (k : ℝ) * q ^ k) := summable_coe_mul_geometric hq_nonneg hq1
    have hcongr : (fun k : ℕ ↦ (ell ω * q ^ k) * Real.log (ell ω * q ^ k)) =
        fun k : ℕ ↦ (ell ω * Real.log (ell ω)) * q ^ k +
          (ell ω * Real.log q) * ((k : ℝ) * q ^ k) := by
      ext k
      rw [Real.log_mul (ne_of_gt hpos) (ne_of_gt (pow_pos hq0 k)), Real.log_pow]
      ring
    rw [hcongr,
      (hgeom.mul_left (ell ω * Real.log (ell ω))).tsum_add
        (hkgeom.mul_left (ell ω * Real.log q)),
      tsum_mul_left, tsum_mul_left, tsum_geometric_of_lt_one hq_nonneg hq1,
      tsum_coe_mul_geometric hq_nonneg hq1, openLogDispersion]
    ring

/-- The infinite-horizon Shannon entropy $\Psi_\infty$ of the constant-fertility open-group
reproductive distribution $p_j = \ell_j^{\mathrm{open}} / S_\infty$ ($j \ge A$). -/
def openShannonEntropy (ell : ℕ → ℝ) (A ω : ℕ) (q : ℝ) : ℝ :=
  -(∑ j ∈ Finset.Ico A ω,
      (ell j / openSurvMass ell A ω q) * Real.log (ell j / openSurvMass ell A ω q)) -
    ∑' k : ℕ,
      (ell ω * q ^ k / openSurvMass ell A ω q) * Real.log (ell ω * q ^ k / openSurvMass ell A ω q)

theorem openShannonEntropy_def (ell : ℕ → ℝ) (A ω : ℕ) (q : ℝ) :
    openShannonEntropy ell A ω q =
      -(∑ j ∈ Finset.Ico A ω,
          (ell j / openSurvMass ell A ω q) * Real.log (ell j / openSurvMass ell A ω q)) -
        ∑' k : ℕ,
          (ell ω * q ^ k / openSurvMass ell A ω q) *
            Real.log (ell ω * q ^ k / openSurvMass ell A ω q) := by rfl

/-- Decomposition of the open-group Shannon entropy: $\Psi_\infty = \log S_\infty + C_\infty /
S_\infty$ for $q \in (0, 1)$, $\ell_\omega \ge 0$, and $S_\infty > 0$. -/
theorem openShannonEntropy_eq {ell : ℕ → ℝ} {A ω : ℕ} {q : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hell : 0 ≤ ell ω) (hS : 0 < openSurvMass ell A ω q) :
    openShannonEntropy ell A ω q =
      Real.log (openSurvMass ell A ω q) + openLogDispersion ell A ω q / openSurvMass ell A ω q := by
  set S := openSurvMass ell A ω q
  have hSne : S ≠ 0 := ne_of_gt hS
  have hfin : ∑ j ∈ Finset.Ico A ω, (ell j / S) * Real.log (ell j / S) =
      (∑ j ∈ Finset.Ico A ω, ell j * Real.log (ell j)) / S -
        (∑ j ∈ Finset.Ico A ω, ell j) * Real.log S / S := by
    have hterm : ∀ j ∈ Finset.Ico A ω, (ell j / S) * Real.log (ell j / S) =
        (ell j * Real.log (ell j)) / S - (ell j * Real.log S) / S := by
      intro j _
      by_cases h0 : ell j = 0
      · simp [h0]
      · rw [Real.log_div h0 hSne]; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_div,
      ← Finset.sum_mul]
  have htail : ∑' k : ℕ, (ell ω * q ^ k / S) * Real.log (ell ω * q ^ k / S) =
      (∑' k : ℕ, (ell ω * q ^ k) * Real.log (ell ω * q ^ k)) / S -
        (ell ω / (1 - q)) * Real.log S / S := by
    rcases eq_or_lt_of_le hell with h0 | hpos
    · simp [← h0]
    · have hq_nn : 0 ≤ q := le_of_lt hq0
      have hgeom : Summable (fun k : ℕ ↦ q ^ k) := summable_geometric_of_lt_one hq_nn hq1
      have hkgeom : Summable (fun k : ℕ ↦ (k : ℝ) * q ^ k) := summable_coe_mul_geometric hq_nn hq1
      have hlog_sum : Summable (fun k : ℕ ↦ (ell ω * q ^ k) * Real.log (ell ω * q ^ k)) := by
        have hcongr : (fun k : ℕ ↦ (ell ω * q ^ k) * Real.log (ell ω * q ^ k)) =
            fun k : ℕ ↦ (ell ω * Real.log (ell ω)) * q ^ k +
              (ell ω * Real.log q) * ((k : ℝ) * q ^ k) := by
          ext k; rw [Real.log_mul (ne_of_gt hpos) (ne_of_gt (pow_pos hq0 k)), Real.log_pow]; ring
        rw [hcongr]
        exact (hgeom.mul_left _).add (hkgeom.mul_left _)
      have hcongr : (fun k : ℕ ↦ (ell ω * q ^ k / S) * Real.log (ell ω * q ^ k / S)) =
          fun k : ℕ ↦ ((ell ω * q ^ k) * Real.log (ell ω * q ^ k)) / S -
            (ell ω * Real.log S / S) * q ^ k := by
        ext k
        rw [Real.log_div (mul_pos hpos (pow_pos hq0 k)).ne' hSne]; ring
      rw [hcongr, (hlog_sum.div_const S).tsum_sub (hgeom.mul_left _), tsum_div_const, tsum_mul_left,
        tsum_geometric_of_lt_one hq_nn hq1]
      ring
  have hC := openLogDispersion_eq_sub_tsum ell A ω hq0 hq1 hell
  rw [openShannonEntropy_def, hfin, htail, ← hC]
  have hS_def : S = (∑ j ∈ Finset.Ico A ω, ell j) + ell ω / (1 - q) := rfl
  have h1q : 1 - q ≠ 0 := (sub_pos.mpr hq1).ne'
  field_simp [hSne, h1q]
  rw [hS_def]; field_simp [h1q]; ring

/-- Equivalence between Demetrius's ratio $\Psi_\infty / T_\infty$ and the closed-form open-group
evolutionary entropy functional `openEvolEntropy` for $q \in (0, 1)$, $\ell_\omega \ge 0$, and
$S_\infty > 0$. -/
theorem openShannonEntropy_div_openGenTime_eq {ell : ℕ → ℝ} {A ω : ℕ} {q : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hell : 0 ≤ ell ω) (hS : 0 < openSurvMass ell A ω q) :
    openShannonEntropy ell A ω q / openGenTime ell A ω q = openEvolEntropy ell A ω q := by
  have hSne : openSurvMass ell A ω q ≠ 0 := ne_of_gt hS
  rw [openShannonEntropy_eq hq0 hq1 hell hS, openGenTime_def, openEvolEntropy_def]
  have hnum : Real.log (openSurvMass ell A ω q) +
      openLogDispersion ell A ω q / openSurvMass ell A ω q =
      (openSurvMass ell A ω q * Real.log (openSurvMass ell A ω q) + openLogDispersion ell A ω q) /
        openSurvMass ell A ω q := by
    rw [add_div, mul_div_cancel_left₀ _ hSne]
  rw [hnum, div_div_div_cancel_right₀ hSne]

end

end Papers.arxiv_2606_22001
