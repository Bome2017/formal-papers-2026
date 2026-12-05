module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alon Dogon and Thomas Vidick,
   "Polynomial Hilbert-Schmidt stability of the lamplighter group",
   arXiv:2607.20135 (v1), https://arxiv.org/abs/2607.20135.
   Original paper copyright (c) 2026 Alon Dogon and Thomas Vidick, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in
   Lean 4; no endorsement by the original authors is implied.
   See README.md. -/

public import Papers.arxiv_2607_20135.ProjectionTowers

/-!
# Approximate Closed Projection Towers, Rounding, and Support Invariance

Approximate $(\delta_1, \delta_2)$-closed projection towers, $(\varepsilon_1, \varepsilon_2)$-
closeness of projection towers, Claim 3.8 equal-rank sub-projection rounding, Lemma 3.7
stability rounding from approximate closed projection towers to exact closed projection towers
with explicit constant `64`, and Claim 4.9 approximate support invariance, following Alon Dogon and
Thomas Vidick, *Polynomial Hilbert-Schmidt stability of the lamplighter group*,
`arXiv:2607.20135v1`, proved under standard Lean axioms.

## Main declarations

- `IsApproxClosedProjTower`, `IsCloseProjTower`: approximate $(\delta_1, \delta_2)$-closed
  projection towers and $(\varepsilon_1, \varepsilon_2)$-closeness.
- `exists_eq_rank_subprojections_hsNorm_le`, `IsApproxClosedProjTower.re_normTrace_apply_le`:
  Claim 3.8 equal-rank sub-projection bound and levelwise trace upper bound.
- `exists_closedProjTower_close_of_approx`: Lemma 3.7 rounding with explicit constants
  $\varepsilon_1 = j \delta_1$ and $\varepsilon_2 = 64 (j^2 \delta_1 + \delta_2)$.
- `IsApproxClosedProjTower.hsNorm_comm_projTowerSupp_sq_eq`,
  `IsApproxClosedProjTower.hsNorm_star_mul_projTowerSupp_mul_sub_sq_le`,
  `IsApproxClosedProjTower.hsNorm_comm_projTowerSupp_sq_le`,
  `IsApproxClosedProjTower.hsNorm_comm_projTowerSupp_sq_le_mul`: Claim 4.9 approximate
  support invariance bounds.

## Source correspondence

- `main_v1.tex` (`arXiv:2607.20135v1`):
  - Section 3, Definitions 3.5 & 3.6 (`\label{def:approx-proj-tower}`, lines 462–484):
    `IsApproxClosedProjTower`, `IsCloseProjTower`.
  - Section 3.1, Claim 3.8 (`\label{claim:p-bound}`, lines 513–537) & Lemma 4.6 line 871:
    `exists_eq_rank_subprojections_hsNorm_le`, `IsApproxClosedProjTower.re_normTrace_apply_le`.
  - Section 3.1, Lemma 3.7 (`\label{lem:lowd}`, lines 491–500 & 573–634):
    `exists_closedProjTower_close_of_approx`.
  - Section 4, Claim 4.9 (`\label{claim:approx_inv_supp}`, lines 945–949):
    `IsApproxClosedProjTower.hsNorm_comm_projTowerSupp_sq_eq`,
    `IsApproxClosedProjTower.hsNorm_star_mul_projTowerSupp_mul_sub_sq_le`,
    `IsApproxClosedProjTower.hsNorm_comm_projTowerSupp_sq_le`,
    `IsApproxClosedProjTower.hsNorm_comm_projTowerSupp_sq_le_mul`.
-/

public section

namespace Papers.arxiv_2607_20135

open scoped InnerProductSpace ComplexOrder

section ApproximateTowers

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

private def cycNext' {j : ℕ} (hj : 0 < j) (i : Fin j) : Fin j := ⟨(i.1 + 1) % j, Nat.mod_lt _ hj⟩

private def cycPrev' {j : ℕ} (hj : 0 < j) (i : Fin j) : Fin j :=
  ⟨(i.1 + j - 1) % j, Nat.mod_lt _ hj⟩

private lemma cycNext'_cycPrev' {j : ℕ} (hj : 0 < j) (i : Fin j) :
    cycNext' hj (cycPrev' hj i) = i := by
  apply Fin.ext; dsimp [cycNext', cycPrev']
  by_cases hi : i.1 = 0
  · simp only [hi, zero_add]
    rw [Nat.mod_eq_of_lt (show j - 1 < j by omega), show j - 1 + 1 = j by omega, Nat.mod_self]
  · rw [show i.1 + j - 1 = j + (i.1 - 1) by omega, Nat.add_mod_left,
      Nat.mod_eq_of_lt (show i.1 - 1 < j by omega), show i.1 - 1 + 1 = i.1 by omega,
      Nat.mod_eq_of_lt i.isLt]

private lemma cycPrev'_cycNext' {j : ℕ} (hj : 0 < j) (i : Fin j) :
    cycPrev' hj (cycNext' hj i) = i := by
  apply Fin.ext; dsimp [cycNext', cycPrev']
  by_cases hi : i.1 + 1 = j
  · rw [hi, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (show j - 1 < j by omega)]; omega
  · rw [Nat.mod_eq_of_lt (show i.1 + 1 < j by omega), show i.1 + 1 + j - 1 = j + i.1 by omega,
      Nat.add_mod_left, Nat.mod_eq_of_lt i.isLt]

private lemma cycNext'_bijective {j : ℕ} (hj : 0 < j) : Function.Bijective (cycNext' hj) :=
  ⟨fun _ _ h ↦ by simpa [cycPrev'_cycNext'] using congr_arg (cycPrev' hj) h,
   fun i ↦ ⟨cycPrev' hj i, cycNext'_cycPrev' hj i⟩⟩

private lemma isStarProjection_one_sub' {P : H →ₗ[ℂ] H} (hP : IsStarProjection P) :
    IsStarProjection (1 - P) := by
  rw [isStarProjection_iff, IsIdempotentElem, sub_mul, one_mul, mul_sub, mul_one,
    hP.isIdempotentElem.eq]
  exact ⟨by abel, by rw [IsSelfAdjoint, star_sub, star_one, hP.isSelfAdjoint.star_eq]⟩

private lemma isStarProjection_star_mul_mul' {U P : H →ₗ[ℂ] H} (hU : U ∈ unitary (H →ₗ[ℂ] H))
    (hP : IsStarProjection P) : IsStarProjection (star U * P * U) := by
  rw [isStarProjection_iff, IsIdempotentElem, IsSelfAdjoint]
  refine ⟨?_, by rw [star_mul, star_mul, star_star, hP.isSelfAdjoint.star_eq, mul_assoc]⟩
  calc (star U * P * U) * (star U * P * U)
      = star U * P * (U * star U) * P * U := by simp only [mul_assoc]
    _ = star U * (P * P) * U := by
        rw [Unitary.mul_star_self_of_mem hU, mul_one]; simp only [mul_assoc]
    _ = star U * P * U := by rw [hP.isIdempotentElem.eq]

private lemma mul_eq_zero_of_mul_adjoint_eq_zero' {A : H →ₗ[ℂ] H}
    (h : A * _root_.LinearMap.adjoint A = 0) : A = 0 := by
  have hhs : LinearMap.hsNorm (_root_.LinearMap.adjoint A) ^ 2 = 0 := by
    rw [LinearMap.hsNorm_sq, _root_.LinearMap.adjoint_adjoint, h, LinearMap.normTrace_zero,
      Complex.zero_re]
  have hadj : _root_.LinearMap.adjoint A = 0 :=
    LinearMap.hsNorm_eq_zero_iff.mp (sq_eq_zero_iff.mp hhs)
  simpa using congr_arg _root_.LinearMap.adjoint hadj

private lemma mul_eq_zero_of_adjoint_mul_eq_zero' {A : H →ₗ[ℂ] H}
    (h : _root_.LinearMap.adjoint A * A = 0) : A = 0 := by
  have hhs : LinearMap.hsNorm A ^ 2 = 0 := by
    rw [LinearMap.hsNorm_sq, h, LinearMap.normTrace_zero, Complex.zero_re]
  exact LinearMap.hsNorm_eq_zero_iff.mp (sq_eq_zero_iff.mp hhs)

private lemma proj_mul_supp_eq'' {j : ℕ} {P : Fin j → (H →ₗ[ℂ] H)}
    (hP : ∀ i : Fin j, IsStarProjection (P i))
    (horth : Pairwise fun i₁ i₂ : Fin j ↦ P i₁ * P i₂ = 0) (i : Fin j) :
    P i * projTowerSupp P = P i := by
  rw [projTowerSupp_def, Finset.mul_sum, Finset.sum_eq_single i]
  · exact (hP i).isIdempotentElem.eq
  · intro k _ hki; exact horth hki.symm
  · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma supp_mul_proj_eq'' {j : ℕ} {P : Fin j → (H →ₗ[ℂ] H)}
    (hP : ∀ i : Fin j, IsStarProjection (P i))
    (horth : Pairwise fun i₁ i₂ : Fin j ↦ P i₁ * P i₂ = 0) (i : Fin j) :
    projTowerSupp P * P i = P i := by
  rw [projTowerSupp_def, Finset.sum_mul, Finset.sum_eq_single i]
  · exact (hP i).isIdempotentElem.eq
  · intro k _ hki; exact horth hki
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- An approximate $(\delta_1, \delta_2)$-closed projection tower of height $j$: pairwise orthogonal
self-adjoint projections $P_0, \dots, P_{j-1}$ and a unitary $R \in U(H)$ satisfying
$\sum_{i=0}^{j-2} \|R^* P_i R - P_{i+1}\|_{\mathrm{HS}}^2 \le \delta_1$ and (for $j > 0$)
$\|R^* P_{j-1} R - P_0\|_{\mathrm{HS}}^2 \le \delta_2$. -/
def IsApproxClosedProjTower {j : ℕ} (δ₁ δ₂ : ℝ) (P : Fin j → (H →ₗ[ℂ] H))
    (R : H →ₗ[ℂ] H) : Prop :=
  (∀ i : Fin j, IsStarProjection (P i)) ∧
    (Pairwise fun i₁ i₂ : Fin j ↦ P i₁ * P i₂ = 0) ∧
    R ∈ unitary (H →ₗ[ℂ] H) ∧
    (∑ i : Fin (j - 1),
      LinearMap.hsNorm (star R * P ⟨i.1, by omega⟩ * R - P ⟨i.1 + 1, by omega⟩) ^ 2) ≤ δ₁ ∧
    (∀ hj : 0 < j,
      LinearMap.hsNorm (star R * P ⟨j - 1, Nat.sub_lt hj Nat.one_pos⟩ * R - P ⟨0, hj⟩) ^ 2 ≤ δ₂)

/-- Definitional unfolding of `IsApproxClosedProjTower`. -/
lemma isApproxClosedProjTower_def {j : ℕ} (δ₁ δ₂ : ℝ) (P : Fin j → (H →ₗ[ℂ] H))
    (R : H →ₗ[ℂ] H) :
    IsApproxClosedProjTower δ₁ δ₂ P R =
      ((∀ i : Fin j, IsStarProjection (P i)) ∧
        (Pairwise fun i₁ i₂ : Fin j ↦ P i₁ * P i₂ = 0) ∧
        R ∈ unitary (H →ₗ[ℂ] H) ∧
        (∑ i : Fin (j - 1),
          LinearMap.hsNorm (star R * P ⟨i.1, by omega⟩ * R - P ⟨i.1 + 1, by omega⟩) ^ 2) ≤ δ₁ ∧
        (∀ hj : 0 < j,
          LinearMap.hsNorm
            (star R * P ⟨j - 1, Nat.sub_lt hj Nat.one_pos⟩ * R - P ⟨0, hj⟩) ^ 2 ≤ δ₂)) := by
  rfl

/-- Characterization of `IsApproxClosedProjTower`. -/
@[simp, grind =] theorem isApproxClosedProjTower_iff {j : ℕ} {δ₁ δ₂ : ℝ}
    {P : Fin j → (H →ₗ[ℂ] H)} {R : H →ₗ[ℂ] H} :
    IsApproxClosedProjTower δ₁ δ₂ P R ↔
      (∀ i : Fin j, IsStarProjection (P i)) ∧
      (Pairwise fun i₁ i₂ : Fin j ↦ P i₁ * P i₂ = 0) ∧
      R ∈ unitary (H →ₗ[ℂ] H) ∧
      (∑ i : Fin (j - 1),
        LinearMap.hsNorm (star R * P ⟨i.1, by omega⟩ * R - P ⟨i.1 + 1, by omega⟩) ^ 2) ≤ δ₁ ∧
      (∀ hj : 0 < j,
        LinearMap.hsNorm
          (star R * P ⟨j - 1, Nat.sub_lt hj Nat.one_pos⟩ * R - P ⟨0, hj⟩) ^ 2 ≤ δ₂) :=
  Iff.rfl

/-- Each level of an approximate closed projection tower is a self-adjoint projection. -/
theorem IsApproxClosedProjTower.isStarProjection {j : ℕ} {δ₁ δ₂ : ℝ}
    {P : Fin j → (H →ₗ[ℂ] H)} {R : H →ₗ[ℂ] H} (hτ : IsApproxClosedProjTower δ₁ δ₂ P R)
    (i : Fin j) : IsStarProjection (P i) := hτ.1 i

/-- Distinct levels of an approximate closed projection tower are pairwise orthogonal. -/
theorem IsApproxClosedProjTower.pairwise_mul {j : ℕ} {δ₁ δ₂ : ℝ}
    {P : Fin j → (H →ₗ[ℂ] H)} {R : H →ₗ[ℂ] H} (hτ : IsApproxClosedProjTower δ₁ δ₂ P R)
    {i₁ i₂ : Fin j} (hne : i₁ ≠ i₂) : P i₁ * P i₂ = 0 := hτ.2.1 hne

/-- The step operator of an approximate closed projection tower is unitary. -/
theorem IsApproxClosedProjTower.mem_unitary {j : ℕ} {δ₁ δ₂ : ℝ} {P : Fin j → (H →ₗ[ℂ] H)}
    {R : H →ₗ[ℂ] H} (hτ : IsApproxClosedProjTower δ₁ δ₂ P R) : R ∈ unitary (H →ₗ[ℂ] H) := hτ.2.2.1

/-- Stepwise Hilbert-Schmidt defect bound in an approximate closed projection tower. -/
theorem IsApproxClosedProjTower.sum_hsNorm_sq_le {j : ℕ} {δ₁ δ₂ : ℝ}
    {P : Fin j → (H →ₗ[ℂ] H)} {R : H →ₗ[ℂ] H} (hτ : IsApproxClosedProjTower δ₁ δ₂ P R) :
    (∑ i : Fin (j - 1),
      LinearMap.hsNorm (star R * P ⟨i.1, by omega⟩ * R - P ⟨i.1 + 1, by omega⟩) ^ 2) ≤ δ₁ :=
  hτ.2.2.2.1

/-- Wrap-around Hilbert-Schmidt defect bound in an approximate closed projection tower with
$j > 0$. -/
theorem IsApproxClosedProjTower.hsNorm_last_sq_le {j : ℕ} {δ₁ δ₂ : ℝ}
    {P : Fin j → (H →ₗ[ℂ] H)} {R : H →ₗ[ℂ] H} (hτ : IsApproxClosedProjTower δ₁ δ₂ P R)
    (hj : 0 < j) :
    LinearMap.hsNorm (star R * P ⟨j - 1, Nat.sub_lt hj Nat.one_pos⟩ * R - P ⟨0, hj⟩) ^ 2 ≤ δ₂ :=
  hτ.2.2.2.2 hj

/-- Nonnegativity of $\delta_1$ in `IsApproxClosedProjTower`. -/
theorem IsApproxClosedProjTower.nonneg_left {j : ℕ} {δ₁ δ₂ : ℝ} {P : Fin j → (H →ₗ[ℂ] H)}
    {R : H →ₗ[ℂ] H} (hτ : IsApproxClosedProjTower δ₁ δ₂ P R) : 0 ≤ δ₁ :=
  (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).trans hτ.sum_hsNorm_sq_le

/-- Nonnegativity of $\delta_2$ in `IsApproxClosedProjTower` when $j > 0$. -/
theorem IsApproxClosedProjTower.nonneg_right {j : ℕ} {δ₁ δ₂ : ℝ} {P : Fin j → (H →ₗ[ℂ] H)}
    {R : H →ₗ[ℂ] H} (hτ : IsApproxClosedProjTower δ₁ δ₂ P R) (hj : 0 < j) : 0 ≤ δ₂ :=
  (sq_nonneg _).trans (hτ.hsNorm_last_sq_le hj)

/-- Upward monotonicity in $(\delta_1, \delta_2)$ for `IsApproxClosedProjTower`. -/
theorem IsApproxClosedProjTower.mono {j : ℕ} {δ₁ δ₂ δ₁' δ₂' : ℝ}
    {P : Fin j → (H →ₗ[ℂ] H)} {R : H →ₗ[ℂ] H} (hτ : IsApproxClosedProjTower δ₁ δ₂ P R)
    (h₁ : δ₁ ≤ δ₁') (h₂ : δ₂ ≤ δ₂') : IsApproxClosedProjTower δ₁' δ₂' P R :=
  ⟨hτ.1, hτ.2.1, hτ.2.2.1, hτ.2.2.2.1.trans h₁, fun hj ↦ (hτ.2.2.2.2 hj).trans h₂⟩

/-- Every exact closed projection tower is an approximate `(0, 0)`-closed projection tower. -/
theorem IsClosedProjTower.isApproxClosedProjTower {j : ℕ} {P : Fin j → (H →ₗ[ℂ] H)}
    {R : H →ₗ[ℂ] H} (hτ : IsClosedProjTower P R) : IsApproxClosedProjTower 0 0 P R :=
  ⟨hτ.isProjTower.isStarProjection, fun _ _ h ↦ hτ.isProjTower.pairwise_mul h,
    hτ.isProjTower.mem_unitary, by
    refine le_of_eq (Finset.sum_eq_zero fun i _ ↦ ?_)
    have hi : i.1 + 1 < j := by have := i.isLt; omega
    simp [hτ.isProjTower.star_mul_apply_mul_succ i.1 hi],
   fun hj ↦ by simp [hτ.star_mul_last_mul hj]⟩

/-- The support $P_\tau = \sum_{i=0}^{j-1} P_i$ of an approximate closed projection tower is a
self-adjoint projection. -/
theorem IsApproxClosedProjTower.isStarProjection_projTowerSupp {j : ℕ} {δ₁ δ₂ : ℝ}
    {P : Fin j → (H →ₗ[ℂ] H)} {R : H →ₗ[ℂ] H} (hτ : IsApproxClosedProjTower δ₁ δ₂ P R) :
    IsStarProjection (projTowerSupp P) := by
  rw [projTowerSupp_def]
  exact LinearMap.isStarProjection_sum Finset.univ (fun i _ ↦ hτ.isStarProjection i)
    (fun _ _ _ _ hne ↦ hτ.pairwise_mul hne)

/-- Two towers $(P; R)$ and $(P'; R')$ of the same height are $(\varepsilon_1, \varepsilon_2)$-close
if $\sum_{i=0}^{j-1} \|P_i - P_i'\|_{\mathrm{HS}}^2 \le \varepsilon_1$ and
$\|P_\tau R P_\tau - P_{\tau'} R' P_{\tau'}\|_{\mathrm{HS}}^2 \le \varepsilon_2$. -/
def IsCloseProjTower {j : ℕ} (ε₁ ε₂ : ℝ) (P : Fin j → (H →ₗ[ℂ] H)) (R : H →ₗ[ℂ] H)
    (P' : Fin j → (H →ₗ[ℂ] H)) (R' : H →ₗ[ℂ] H) : Prop :=
  (∑ i : Fin j, LinearMap.hsNorm (P i - P' i) ^ 2 ≤ ε₁) ∧
    LinearMap.hsNorm
      (projTowerSupp P * R * projTowerSupp P - projTowerSupp P' * R' * projTowerSupp P') ^ 2 ≤ ε₂

/-- Definitional unfolding of `IsCloseProjTower`. -/
lemma isCloseProjTower_def {j : ℕ} (ε₁ ε₂ : ℝ) (P : Fin j → (H →ₗ[ℂ] H)) (R : H →ₗ[ℂ] H)
    (P' : Fin j → (H →ₗ[ℂ] H)) (R' : H →ₗ[ℂ] H) :
    IsCloseProjTower ε₁ ε₂ P R P' R' =
      ((∑ i : Fin j, LinearMap.hsNorm (P i - P' i) ^ 2 ≤ ε₁) ∧
        LinearMap.hsNorm
          (projTowerSupp P * R * projTowerSupp P -
            projTowerSupp P' * R' * projTowerSupp P') ^ 2 ≤ ε₂) := by rfl

/-- Characterization of `IsCloseProjTower`. -/
@[simp, grind =] theorem isCloseProjTower_iff {j : ℕ} {ε₁ ε₂ : ℝ} {P : Fin j → (H →ₗ[ℂ] H)}
    {R : H →ₗ[ℂ] H} {P' : Fin j → (H →ₗ[ℂ] H)} {R' : H →ₗ[ℂ] H} :
    IsCloseProjTower ε₁ ε₂ P R P' R' ↔
      (∑ i : Fin j, LinearMap.hsNorm (P i - P' i) ^ 2 ≤ ε₁) ∧
      LinearMap.hsNorm
        (projTowerSupp P * R * projTowerSupp P -
          projTowerSupp P' * R' * projTowerSupp P') ^ 2 ≤ ε₂ :=
  Iff.rfl

/-- Projection closeness bound in `IsCloseProjTower`. -/
theorem IsCloseProjTower.sum_hsNorm_sq_le {j : ℕ} {ε₁ ε₂ : ℝ} {P : Fin j → (H →ₗ[ℂ] H)}
    {R : H →ₗ[ℂ] H} {P' : Fin j → (H →ₗ[ℂ] H)} {R' : H →ₗ[ℂ] H}
    (h : IsCloseProjTower ε₁ ε₂ P R P' R') :
    ∑ i : Fin j, LinearMap.hsNorm (P i - P' i) ^ 2 ≤ ε₁ := h.1

/-- Compressed shift closeness bound in `IsCloseProjTower`. -/
theorem IsCloseProjTower.hsNorm_supp_mul_sq_le {j : ℕ} {ε₁ ε₂ : ℝ} {P : Fin j → (H →ₗ[ℂ] H)}
    {R : H →ₗ[ℂ] H} {P' : Fin j → (H →ₗ[ℂ] H)} {R' : H →ₗ[ℂ] H}
    (h : IsCloseProjTower ε₁ ε₂ P R P' R') :
    LinearMap.hsNorm
      (projTowerSupp P * R * projTowerSupp P -
        projTowerSupp P' * R' * projTowerSupp P') ^ 2 ≤ ε₂ := h.2

/-- Upward monotonicity in $(\varepsilon_1, \varepsilon_2)$ for `IsCloseProjTower`. -/
theorem IsCloseProjTower.mono {j : ℕ} {ε₁ ε₂ ε₁' ε₂' : ℝ} {P : Fin j → (H →ₗ[ℂ] H)}
    {R : H →ₗ[ℂ] H} {P' : Fin j → (H →ₗ[ℂ] H)} {R' : H →ₗ[ℂ] H}
    (h : IsCloseProjTower ε₁ ε₂ P R P' R') (h₁ : ε₁ ≤ ε₁') (h₂ : ε₂ ≤ ε₂') :
    IsCloseProjTower ε₁' ε₂' P R P' R' := ⟨h.1.trans h₁, h.2.trans h₂⟩

private lemma abs_sub_le_sum_fin_pred {j : ℕ} (f : Fin j → ℝ) (a b : Fin j) :
    |f b - f a| ≤
      ∑ i : Fin (j - 1), |f ⟨i.1 + 1, by omega⟩ - f ⟨i.1, by omega⟩| := by
  let g : ℕ → ℝ := fun k ↦ if hk : k + 1 < j then |f ⟨k + 1, hk⟩ - f ⟨k, by omega⟩| else 0
  have hg_sum : ∑ k ∈ Finset.range (j - 1), g k =
      ∑ i : Fin (j - 1), |f ⟨i.1 + 1, by omega⟩ - f ⟨i.1, by omega⟩| := by
    have hcongr : (∑ i : Fin (j - 1), |f ⟨i.1 + 1, by omega⟩ - f ⟨i.1, by omega⟩|) =
        ∑ i : Fin (j - 1), g i.1 :=
      Finset.sum_congr rfl fun i _ ↦ by
        dsimp only [g]
        split_ifs with h
        · rfl
        · exact absurd (show i.1 + 1 < j by have := i.isLt; omega) h
    rw [hcongr, Fin.sum_univ_eq_sum_range]
  have hle : ∀ (u v : ℕ) (huv : u ≤ v) (hv : v < j),
      |f ⟨v, hv⟩ - f ⟨u, huv.trans_lt hv⟩| ≤ ∑ k ∈ Finset.range (j - 1), g k := by
    intro u v huv hv
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le huv
    have hsum : |f ⟨u + d, hv⟩ - f ⟨u, (Nat.le_add_right u d).trans_lt hv⟩| ≤
        ∑ k ∈ Finset.Ico u (u + d), g k := by
      induction d with
      | zero => simp
      | succ d ih =>
        have hud : u + d < j := by omega
        have hico : ∑ k ∈ Finset.Ico u (u + (d + 1)), g k =
            ∑ k ∈ Finset.Ico u (u + d), g k + g (u + d) := by
          rw [← add_assoc]; exact Finset.sum_Ico_succ_top (show u ≤ u + d by omega) g
        rw [hico]
        have hg_top : g (u + d) = |f ⟨u + d + 1, hv⟩ - f ⟨u + d, hud⟩| := by
          dsimp only [g]
          split_ifs with h
          · rfl
          · exact absurd (by omega) h
        have hf_eq : f ⟨u + (d + 1), hv⟩ = f ⟨u + d + 1, hv⟩ :=
          congrArg f (Fin.ext (add_assoc u d 1).symm)
        rw [hf_eq]
        calc |f ⟨u + d + 1, hv⟩ - f ⟨u, (Nat.le_add_right u (d + 1)).trans_lt hv⟩|
            = |(f ⟨u + d + 1, hv⟩ - f ⟨u + d, hud⟩) +
                (f ⟨u + d, hud⟩ - f ⟨u, (Nat.le_add_right u (d + 1)).trans_lt hv⟩)| := by
              congr 1; ring
          _ ≤ |f ⟨u + d + 1, hv⟩ - f ⟨u + d, hud⟩| +
                |f ⟨u + d, hud⟩ - f ⟨u, (Nat.le_add_right u (d + 1)).trans_lt hv⟩| :=
              abs_add_le _ _
          _ ≤ g (u + d) + ∑ k ∈ Finset.Ico u (u + d), g k := by
              rw [hg_top]; exact add_le_add le_rfl (ih (Nat.le_add_right u d) hud)
          _ = ∑ k ∈ Finset.Ico u (u + d), g k + g (u + d) := add_comm _ _
    refine hsum.trans ?_
    have hsub : Finset.Ico u (u + d) ⊆ Finset.range (j - 1) := by
      intro k hk; rw [Finset.mem_Ico] at hk; rw [Finset.mem_range]; omega
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ ↦ by
      dsimp only [g]; split_ifs <;> positivity
  rcases le_total a.1 b.1 with hab | hba
  · exact (hle a.1 b.1 hab b.2).trans_eq hg_sum
  · rw [abs_sub_comm]; exact (hle b.1 a.1 hba a.2).trans_eq hg_sum

/-- **Claim 3.8** (`claim:p-bound`): for any finite family $P_0, \dots, P_{j-1}$ of pairwise
orthogonal self-adjoint projections on a finite-dimensional Hilbert space $H$, there exist
pairwise orthogonal self-adjoint sub-projections $P'_i \le P_i$ of common rank satisfying the
$\ell^1$-variation Hilbert-Schmidt bound and trace-average deviation bound. -/
theorem exists_eq_rank_subprojections_hsNorm_le {j : ℕ} {P : Fin j → (H →ₗ[ℂ] H)}
    (hP : ∀ i : Fin j, IsStarProjection (P i))
    (horth : Pairwise fun i₁ i₂ : Fin j ↦ P i₁ * P i₂ = 0) :
    ∃ P' : Fin j → (H →ₗ[ℂ] H),
      (∀ i : Fin j, IsStarProjection (P' i)) ∧
      (Pairwise fun i₁ i₂ : Fin j ↦ P' i₁ * P' i₂ = 0) ∧
      (∀ i : Fin j, P' i * P i = P' i ∧ P i * P' i = P' i ∧ (P i - P' i).IsPositive) ∧
      (∀ i₁ i₂ : Fin j,
        Module.finrank ℂ (_root_.LinearMap.range (P' i₁)) =
          Module.finrank ℂ (_root_.LinearMap.range (P' i₂))) ∧
      (∑ i : Fin j, LinearMap.hsNorm (P' i - P i) ^ 2 ≤
        (j : ℝ) * ∑ i : Fin (j - 1),
          |(LinearMap.normTrace (P ⟨i.1 + 1, by omega⟩)).re -
            (LinearMap.normTrace (P ⟨i.1, by omega⟩)).re|) ∧
      (∀ hj : 0 < j,
        ∑ i : Fin j,
          |(LinearMap.normTrace (P i)).re -
            (LinearMap.normTrace (projTowerSupp P)).re / (j : ℝ)| ≤
          2 * (j : ℝ) * ∑ i : Fin (j - 1),
            |(LinearMap.normTrace (P ⟨i.1 + 1, by omega⟩)).re -
              (LinearMap.normTrace (P ⟨i.1, by omega⟩)).re|) := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · exact ⟨P, hP, horth, fun i ↦ Fin.elim0 i, fun i₁ ↦ Fin.elim0 i₁, by simp,
      fun h ↦ absurd h (Nat.lt_irrefl 0)⟩
  · have hne : Nonempty (Fin j) := ⟨⟨0, hj⟩⟩
    let rk : Fin j → ℕ := fun i ↦ Module.finrank ℂ (_root_.LinearMap.range (P i))
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_min_image Finset.univ rk Finset.univ_nonempty
    choose P' hP'_proj hP'P hPP' hpos hP'_rk using fun i : Fin j ↦
      LinearMap.exists_isStarProjection_mul_eq_and_finrank_range_eq (hP i)
        (hi₀ i (Finset.mem_univ i))
    have hP'_orth : Pairwise fun i₁ i₂ : Fin j ↦ P' i₁ * P' i₂ = 0 := fun i₁ i₂ hne ↦ by
      calc P' i₁ * P' i₂ = (P' i₁ * P i₁) * (P i₂ * P' i₂) := by rw [hP'P i₁, hPP' i₂]
        _ = P' i₁ * (P i₁ * P i₂) * P' i₂ := by simp only [mul_assoc]
        _ = 0 := by rw [horth hne, mul_zero, zero_mul]
    have htr_P' : ∀ i : Fin j,
        (LinearMap.normTrace (P' i)).re = (LinearMap.normTrace (P i₀)).re := fun i ↦ by
      rw [LinearMap.re_normTrace_eq_finrank_range_of_isStarProjection (hP'_proj i),
        LinearMap.re_normTrace_eq_finrank_range_of_isStarProjection (hP i₀), hP'_rk i]
    have hdiff_eq : ∀ i : Fin j,
        LinearMap.hsNorm (P' i - P i) ^ 2 =
          (LinearMap.normTrace (P i)).re - (LinearMap.normTrace (P' i)).re := fun i ↦ by
      rw [LinearMap.hsNorm_sub_comm]
      exact LinearMap.hsNorm_sub_sq_of_isStarProjection_mul_eq (hP'_proj i) (hP i) (hP'P i)
    let S : ℝ :=
      ∑ i : Fin (j - 1),
        |(LinearMap.normTrace (P ⟨i.1 + 1, by omega⟩)).re -
          (LinearMap.normTrace (P ⟨i.1, by omega⟩)).re|
    have hsum_le : ∑ i : Fin j, LinearMap.hsNorm (P' i - P i) ^ 2 ≤ (j : ℝ) * S := by
      calc ∑ i : Fin j, LinearMap.hsNorm (P' i - P i) ^ 2
          = ∑ i : Fin j, ((LinearMap.normTrace (P i)).re - (LinearMap.normTrace (P i₀)).re) :=
            Finset.sum_congr rfl fun i _ ↦ by rw [hdiff_eq i, htr_P' i]
        _ ≤ ∑ _i : Fin j, S := Finset.sum_le_sum fun i _ ↦ (le_abs_self _).trans
            (abs_sub_le_sum_fin_pred (fun k ↦ (LinearMap.normTrace (P k)).re) i₀ i)
        _ = (j : ℝ) * S := by simp
    refine ⟨P', hP'_proj, hP'_orth, fun i ↦ ⟨hP'P i, hPP' i, hpos i⟩,
      fun i₁ i₂ ↦ (hP'_rk i₁).trans (hP'_rk i₂).symm, hsum_le, fun _ ↦ ?_⟩
    let M : ℝ := (LinearMap.normTrace (projTowerSupp P)).re / (j : ℝ)
    have hM_sum : ∑ _i : Fin j, M = (LinearMap.normTrace (projTowerSupp P)).re := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hj.ne')
    have htr_supp : (LinearMap.normTrace (projTowerSupp P)).re =
        ∑ i : Fin j, (LinearMap.normTrace (P i)).re := by
      rw [projTowerSupp_def, LinearMap.normTrace_sum, Complex.re_sum]
    have htr_le : ∀ i : Fin j, (LinearMap.normTrace (P' i)).re ≤ (LinearMap.normTrace (P i)).re :=
      fun i ↦ by
        have hnn := sq_nonneg (LinearMap.hsNorm (P' i - P i))
        rw [hdiff_eq i] at hnn; linarith
    have htr_le_M : ∀ i : Fin j, (LinearMap.normTrace (P' i)).re ≤ M := fun i ↦ by
      rw [le_div_iff₀ (Nat.cast_pos.mpr hj), mul_comm]
      have hconst : ∑ k : Fin j, (LinearMap.normTrace (P' k)).re =
          (j : ℝ) * (LinearMap.normTrace (P' i)).re := by
        have heq : ∑ k : Fin j, (LinearMap.normTrace (P' k)).re =
            ∑ _k : Fin j, (LinearMap.normTrace (P' i)).re :=
          Finset.sum_congr rfl fun k _ ↦ (htr_P' k).trans (htr_P' i).symm
        rw [heq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      calc (j : ℝ) * (LinearMap.normTrace (P' i)).re
          = ∑ k : Fin j, (LinearMap.normTrace (P' k)).re := hconst.symm
        _ ≤ ∑ k : Fin j, (LinearMap.normTrace (P k)).re := Finset.sum_le_sum fun k _ ↦ htr_le k
        _ = (LinearMap.normTrace (projTowerSupp P)).re := htr_supp.symm
    calc ∑ i : Fin j, |(LinearMap.normTrace (P i)).re - M|
        ≤ ∑ i : Fin j, (|(LinearMap.normTrace (P i)).re - (LinearMap.normTrace (P' i)).re| +
            |(LinearMap.normTrace (P' i)).re - M|) :=
          Finset.sum_le_sum fun i _ ↦ abs_sub_le _ _ _
      _ = ∑ i : Fin j, (((LinearMap.normTrace (P i)).re - (LinearMap.normTrace (P' i)).re) +
            (M - (LinearMap.normTrace (P' i)).re)) := Finset.sum_congr rfl fun i _ ↦ by
          rw [abs_of_nonneg (sub_nonneg.mpr (htr_le i)), abs_sub_comm,
            abs_of_nonneg (sub_nonneg.mpr (htr_le_M i))]
      _ = 2 * ∑ i : Fin j, LinearMap.hsNorm (P' i - P i) ^ 2 := by
          simp_rw [hdiff_eq]
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib, hM_sum,
            htr_supp]; ring
      _ ≤ 2 * (j : ℝ) * S := by nlinarith

/-- Corollary of Claim 3.8 used in Lemma 4.6 (`lem:tower-long`): in an approximate
$(\delta_1, \delta_2)$-closed projection tower of height $j > 0$, every level projection $P_i$
satisfies $\mathrm{Re}\,\mathrm{tr}(P_i) \le \mathrm{Re}\,\mathrm{tr}(P_\tau)/j + j\delta_1$. -/
theorem IsApproxClosedProjTower.re_normTrace_apply_le {j : ℕ} {δ₁ δ₂ : ℝ}
    {P : Fin j → (H →ₗ[ℂ] H)} {R : H →ₗ[ℂ] H} (hτ : IsApproxClosedProjTower δ₁ δ₂ P R)
    (hj : 0 < j) (i : Fin j) :
    (LinearMap.normTrace (P i)).re ≤
      (LinearMap.normTrace (projTowerSupp P)).re / (j : ℝ) + (j : ℝ) * δ₁ := by
  have hS : ∑ m : Fin (j - 1),
      |(LinearMap.normTrace (P ⟨m.1 + 1, by omega⟩)).re -
        (LinearMap.normTrace (P ⟨m.1, by omega⟩)).re| ≤ δ₁ := by
    refine (Finset.sum_le_sum fun m _ ↦ ?_).trans hτ.sum_hsNorm_sq_le
    rw [abs_sub_comm, ← LinearMap.normTrace_star_mul_mul_of_mem_unitary hτ.mem_unitary
      (P ⟨m.1, by omega⟩)]
    exact LinearMap.abs_re_normTrace_sub_le_hsNorm_sq
      (isStarProjection_star_mul_mul' hτ.mem_unitary (hτ.isStarProjection ⟨m.1, by omega⟩))
      (hτ.isStarProjection ⟨m.1 + 1, by omega⟩)
  have hsum : (j : ℝ) * (LinearMap.normTrace (P i)).re -
      (LinearMap.normTrace (projTowerSupp P)).re ≤ (j : ℝ) * δ₁ := by
    rw [projTowerSupp_def, LinearMap.normTrace_sum, Complex.re_sum]
    calc (j : ℝ) * (LinearMap.normTrace (P i)).re -
          ∑ k : Fin j, (LinearMap.normTrace (P k)).re
        = ∑ k : Fin j, ((LinearMap.normTrace (P i)).re - (LinearMap.normTrace (P k)).re) := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
      _ ≤ ∑ _k : Fin j, δ₁ := Finset.sum_le_sum fun k _ ↦ ((le_abs_self _).trans
          (abs_sub_le_sum_fin_pred (fun m ↦ (LinearMap.normTrace (P m)).re) k i)).trans hS
      _ = (j : ℝ) * δ₁ := by simp
  have hjpos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj
  have hdiv : (LinearMap.normTrace (P i)).re ≤
      (LinearMap.normTrace (projTowerSupp P)).re / (j : ℝ) + δ₁ := by
    have hmul : (j : ℝ) * (LinearMap.normTrace (P i)).re ≤
        (j : ℝ) * ((LinearMap.normTrace (projTowerSupp P)).re / (j : ℝ) + δ₁) := by
      rw [mul_add, mul_div_cancel₀ _ hjpos.ne']; linarith
    exact le_of_mul_le_mul_left hmul hjpos
  have h1j : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
  have hδ₁_le : δ₁ ≤ (j : ℝ) * δ₁ := le_mul_of_one_le_left hτ.nonneg_left h1j
  linarith

private lemma sum_fin_split_last {j : ℕ} (hj : 0 < j) (f : Fin j → ℝ) :
    (∑ i : Fin j, f i) =
      (∑ i : Fin (j - 1), f ⟨i.1, by omega⟩) + f ⟨j - 1, Nat.sub_lt hj Nat.one_pos⟩ := by
  have heq : (∑ i : Fin j, f i) = ∑ m : Fin ((j - 1) + 1), f ⟨m.1, by omega⟩ :=
    Fintype.sum_equiv (finCongr (by omega)) _ _ fun _ ↦ rfl
  rw [heq, Fin.sum_univ_castSucc]; rfl

private lemma norm_toContinuousLinearMap_mul_le (X Y : H →ₗ[ℂ] H) :
    ‖(X * Y).toContinuousLinearMap‖ ≤ ‖X.toContinuousLinearMap‖ * ‖Y.toContinuousLinearMap‖ :=
  ContinuousLinearMap.opNorm_comp_le X.toContinuousLinearMap Y.toContinuousLinearMap

private lemma partialIsometry_step {j : ℕ} {P' : Fin j → (H →ₗ[ℂ] H)} {R : H →ₗ[ℂ] H}
    (hP' : ∀ i, IsStarProjection (P' i)) (hR : R ∈ unitary (H →ₗ[ℂ] H))
    (hrk : ∀ i₁ i₂, Module.finrank ℂ (_root_.LinearMap.range (P' i₁)) =
      Module.finrank ℂ (_root_.LinearMap.range (P' i₂)))
    (hj : 0 < j) (i : Fin j) :
    ∃ V : H →ₗ[ℂ] H,
      _root_.LinearMap.adjoint V * V = P' (cycNext' hj i) ∧
      V * _root_.LinearMap.adjoint V = P' i ∧
      LinearMap.hsNorm ((P' i * R * P' (cycNext' hj i)) - V) ≤
        LinearMap.hsNorm (_root_.LinearMap.adjoint (P' i * R * P' (cycNext' hj i)) *
          (P' i * R * P' (cycNext' hj i)) - P' (cycNext' hj i)) := by
  let k := cycNext' hj i
  let A := P' i * R * P' k
  have hnormA : ‖A.toContinuousLinearMap‖ ≤ 1 := by
    have h1 := LinearMap.norm_toContinuousLinearMap_le_one_of_isStarProjection (hP' i)
    have h2 := LinearMap.norm_toContinuousLinearMap_le_one_of_mem_unitary hR
    have h3 := LinearMap.norm_toContinuousLinearMap_le_one_of_isStarProjection (hP' k)
    calc ‖(P' i * R * P' k).toContinuousLinearMap‖
        ≤ ‖(P' i * R).toContinuousLinearMap‖ * ‖(P' k).toContinuousLinearMap‖ :=
          norm_toContinuousLinearMap_mul_le (P' i * R) (P' k)
      _ ≤ (‖(P' i).toContinuousLinearMap‖ * ‖R.toContinuousLinearMap‖) *
            ‖(P' k).toContinuousLinearMap‖ :=
          mul_le_mul_of_nonneg_right (norm_toContinuousLinearMap_mul_le (P' i) R) (norm_nonneg _)
      _ ≤ (1 * 1) * 1 := by gcongr
      _ = 1 := by norm_num
  have hadjA : _root_.LinearMap.adjoint A = P' k * star R * P' i := by
    change star (P' i * R * P' k) = _
    rw [star_mul, star_mul, (hP' i).isSelfAdjoint.star_eq, (hP' k).isSelfAdjoint.star_eq, mul_assoc]
  have hPR : (P' i - A * _root_.LinearMap.adjoint A).IsPositive := by
    let Q := R * P' k * star R
    have hQ : IsStarProjection Q := by
      have h := isStarProjection_star_mul_mul' (Unitary.star_mem hR) (hP' k)
      rwa [star_star] at h
    have h1Q : IsStarProjection (1 - Q) := isStarProjection_one_sub' hQ
    have hadj_prod : _root_.LinearMap.adjoint ((1 - Q) * P' i) = P' i * (1 - Q) := by
      rw [← _root_.LinearMap.star_eq_adjoint, star_mul,
        h1Q.isSelfAdjoint.star_eq, (hP' i).isSelfAdjoint.star_eq]
    have heq : P' i - A * _root_.LinearMap.adjoint A =
        _root_.LinearMap.adjoint ((1 - Q) * P' i) ∘ₗ ((1 - Q) * P' i) := by
      rw [← Module.End.mul_eq_comp, hadj_prod, ← mul_assoc,
        mul_assoc (P' i) (1 - Q) (1 - Q), h1Q.isIdempotentElem.eq, mul_sub, mul_one, sub_mul,
        (hP' i).isIdempotentElem.eq]
      congr 1
      calc A * _root_.LinearMap.adjoint A
          = (P' i * R * P' k) * (P' k * star R * P' i) := by rw [hadjA]
        _ = P' i * R * (P' k * P' k) * star R * P' i := by simp only [mul_assoc]
        _ = P' i * Q * P' i := by
            rw [(hP' k).isIdempotentElem.eq]; dsimp only [Q]; simp only [mul_assoc]
    rw [heq]; exact _root_.LinearMap.isPositive_adjoint_comp_self _
  have hQR : (P' k - _root_.LinearMap.adjoint A * A).IsPositive := by
    let Q := star R * P' i * R
    have hQ : IsStarProjection Q := isStarProjection_star_mul_mul' hR (hP' i)
    have h1Q : IsStarProjection (1 - Q) := isStarProjection_one_sub' hQ
    have hadj_prod : _root_.LinearMap.adjoint ((1 - Q) * P' k) = P' k * (1 - Q) := by
      rw [← _root_.LinearMap.star_eq_adjoint, star_mul,
        h1Q.isSelfAdjoint.star_eq, (hP' k).isSelfAdjoint.star_eq]
    have heq : P' k - _root_.LinearMap.adjoint A * A =
        _root_.LinearMap.adjoint ((1 - Q) * P' k) ∘ₗ ((1 - Q) * P' k) := by
      rw [← Module.End.mul_eq_comp, hadj_prod]
      calc P' k - _root_.LinearMap.adjoint A * A
          = P' k * P' k - P' k * Q * P' k := by
            rw [(hP' k).isIdempotentElem.eq]; congr 1
            calc _root_.LinearMap.adjoint A * A
                = (P' k * star R * P' i) * (P' i * R * P' k) := by rw [hadjA]
              _ = P' k * star R * (P' i * P' i) * R * P' k := by simp only [mul_assoc]
              _ = P' k * Q * P' k := by
                  rw [(hP' i).isIdempotentElem.eq]; dsimp only [Q]; simp only [mul_assoc]
        _ = P' k * (1 - Q) * P' k := by rw [mul_sub, mul_one, sub_mul]
        _ = (P' k * ((1 - Q) * (1 - Q))) * P' k := by rw [h1Q.isIdempotentElem.eq]
        _ = (P' k * (1 - Q)) * ((1 - Q) * P' k) := by simp only [mul_assoc]
    rw [heq]; exact _root_.LinearMap.isPositive_adjoint_comp_self _
  exact LinearMap.exists_partialIsometry_hsNorm_le hnormA (hP' i) (hP' k) (hrk i k) hPR hQR

private lemma hsNorm_add3_le (X Y Z : H →ₗ[ℂ] H) :
    LinearMap.hsNorm (X + Y + Z) ≤
      LinearMap.hsNorm X + LinearMap.hsNorm Y + LinearMap.hsNorm Z := by
  have h1 : LinearMap.hsNorm (X + Y + Z) ≤ LinearMap.hsNorm (X + Y) + LinearMap.hsNorm Z :=
    LinearMap.hsNorm_add_le (X + Y) Z
  have h2 : LinearMap.hsNorm (X + Y) ≤ LinearMap.hsNorm X + LinearMap.hsNorm Y :=
    LinearMap.hsNorm_add_le X Y
  linarith

private lemma hsNorm_add4_le (W X Y Z : H →ₗ[ℂ] H) :
    LinearMap.hsNorm (W + X + Y + Z) ≤
      LinearMap.hsNorm W + LinearMap.hsNorm X + LinearMap.hsNorm Y + LinearMap.hsNorm Z := by
  have h1 : LinearMap.hsNorm (W + X + Y + Z) ≤
      LinearMap.hsNorm (W + X + Y) + LinearMap.hsNorm Z :=
    LinearMap.hsNorm_add_le (W + X + Y) Z
  have h2 := hsNorm_add3_le W X Y
  linarith

private lemma lowd_real_sq_bound {n₁ n₂ n₃ n₄ s a b : ℝ} (hn₁ : 0 ≤ n₁) (hn₂ : 0 ≤ n₂)
    (hn₃ : 0 ≤ n₃) (hn₄ : 0 ≤ n₄)
    (h₁ : n₁ ≤ s) (h₂ : n₂ ≤ a) (h₃ : n₃ ≤ b) (h₄ : n₄ ≤ a + s + b) :
    (n₁ + n₂ + n₃ + n₄) ^ 2 ≤ 16 * s ^ 2 + 16 * a ^ 2 + 16 * b ^ 2 := by
  have hs : 0 ≤ s := hn₁.trans h₁
  have ha : 0 ≤ a := hn₂.trans h₂
  have hb : 0 ≤ b := hn₃.trans h₃
  have h4 : (n₁ + n₂ + n₃ + n₄) ^ 2 ≤ 4 * (n₁ ^ 2 + n₂ ^ 2 + n₃ ^ 2 + n₄ ^ 2) := by
    nlinarith [sq_nonneg (n₁ - n₂), sq_nonneg (n₁ - n₃), sq_nonneg (n₁ - n₄),
      sq_nonneg (n₂ - n₃), sq_nonneg (n₂ - n₄), sq_nonneg (n₃ - n₄)]
  have hn₁_sq : n₁ ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ hn₁ h₁ 2
  have hn₂_sq : n₂ ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ hn₂ h₂ 2
  have hn₃_sq : n₃ ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ hn₃ h₃ 2
  have hn₄_sq : n₄ ^ 2 ≤ (a + s + b) ^ 2 := pow_le_pow_left₀ hn₄ h₄ 2
  have h3 : (a + s + b) ^ 2 ≤ 3 * (a ^ 2 + s ^ 2 + b ^ 2) := by
    nlinarith [sq_nonneg (a - s), sq_nonneg (a - b), sq_nonneg (s - b)]
  linarith

private lemma lowd_term_sq_bound_aux {j : ℕ} {P P' : Fin j → (H →ₗ[ℂ] H)} {R : H →ₗ[ℂ] H}
    (hP : ∀ i, IsStarProjection (P i)) (hP_sum : IsStarProjection (projTowerSupp P))
    (hP_mul : ∀ i, projTowerSupp P * P i = P i)
    (hR : R ∈ unitary (H →ₗ[ℂ] H)) (hP'_proj : ∀ i, IsStarProjection (P' i))
    (i k : Fin j) {V : H →ₗ[ℂ] H}
    (hV_le : LinearMap.hsNorm ((P' i * R * P' k) - V) ≤
      LinearMap.hsNorm (_root_.LinearMap.adjoint (P' i * R * P' k) *
        (P' i * R * P' k) - P' k)) :
    LinearMap.hsNorm (projTowerSupp P * R * P k - V) ^ 2 ≤
      16 * LinearMap.hsNorm (star R * P i * R - P k) ^ 2 +
        16 * LinearMap.hsNorm (P i - P' i) ^ 2 +
        16 * LinearMap.hsNorm (P k - P' k) ^ 2 := by
  have hsplit : projTowerSupp P * R * P k - V =
      projTowerSupp P * (R * P k - P i * R) * P k + (P i - P' i) * R * P k +
        P' i * R * (P k - P' k) + (P' i * R * P' k - V) := by
    have ht1 : projTowerSupp P * (R * P k - P i * R) * P k =
        projTowerSupp P * R * P k - P i * R * P k := by
      rw [mul_sub, sub_mul, mul_assoc (projTowerSupp P) (R * P k) (P k), mul_assoc R (P k) (P k),
        (hP k).isIdempotentElem.eq, ← mul_assoc (projTowerSupp P) R (P k),
        ← mul_assoc (projTowerSupp P) (P i) R, hP_mul i]
    have ht234 : (P i - P' i) * R * P k + P' i * R * (P k - P' k) + (P' i * R * P' k - V) =
        P i * R * P k - V := by
      rw [sub_mul, sub_mul, mul_sub]; abel
    rw [ht1, add_assoc, add_assoc, ← add_assoc ((P i - P' i) * R * P k) _ _, ht234]
    abel
  have ht₁ : LinearMap.hsNorm (projTowerSupp P * (R * P k - P i * R) * P k) ≤
      LinearMap.hsNorm (star R * P i * R - P k) := by
    calc LinearMap.hsNorm (projTowerSupp P * (R * P k - P i * R) * P k)
        ≤ LinearMap.hsNorm (R * P k - P i * R) :=
          LinearMap.hsNorm_mul_mul_le_of_isStarProjection hP_sum (hP k) _
      _ = LinearMap.hsNorm (star R * (R * P k - P i * R)) :=
          (LinearMap.hsNorm_mul_left_of_mem_unitary (Unitary.star_mem hR) _).symm
      _ = LinearMap.hsNorm (P k - star R * P i * R) := by
          rw [mul_sub, ← mul_assoc (star R) R (P k), Unitary.star_mul_self_of_mem hR, one_mul,
            mul_assoc]
      _ = LinearMap.hsNorm (star R * P i * R - P k) := LinearMap.hsNorm_sub_comm _ _
  have ht₂ : LinearMap.hsNorm ((P i - P' i) * R * P k) ≤ LinearMap.hsNorm (P i - P' i) :=
    (LinearMap.hsNorm_mul_right_le_of_isStarProjection (hP k) _).trans_eq
      (LinearMap.hsNorm_mul_right_of_mem_unitary hR _)
  have ht₃ : LinearMap.hsNorm (P' i * R * (P k - P' k)) ≤ LinearMap.hsNorm (P k - P' k) := by
    calc LinearMap.hsNorm (P' i * R * (P k - P' k))
        = LinearMap.hsNorm (P' i * (R * (P k - P' k))) := by rw [mul_assoc]
      _ ≤ LinearMap.hsNorm (R * (P k - P' k)) :=
          LinearMap.hsNorm_mul_left_le_of_isStarProjection (hP'_proj i) _
      _ = LinearMap.hsNorm (P k - P' k) := LinearMap.hsNorm_mul_left_of_mem_unitary hR _
  have ht₄_mid : LinearMap.hsNorm
      (_root_.LinearMap.adjoint (P' i * R * P' k) * (P' i * R * P' k) - P' k) ≤
      LinearMap.hsNorm (P i - P' i) + LinearMap.hsNorm (star R * P i * R - P k) +
        LinearMap.hsNorm (P k - P' k) := by
    have hadjA : _root_.LinearMap.adjoint (P' i * R * P' k) = P' k * star R * P' i := by
      change star (P' i * R * P' k) = _
      rw [star_mul, star_mul, (hP'_proj i).isSelfAdjoint.star_eq,
        (hP'_proj k).isSelfAdjoint.star_eq, mul_assoc]
    have hadjA_mul : _root_.LinearMap.adjoint (P' i * R * P' k) * (P' i * R * P' k) - P' k =
        P' k * (star R * P' i * R - P' k) * P' k := by
      rw [mul_sub, sub_mul, (hP'_proj k).isIdempotentElem.eq, (hP'_proj k).isIdempotentElem.eq]
      congr 1
      calc _root_.LinearMap.adjoint (P' i * R * P' k) * (P' i * R * P' k)
          = (P' k * star R * P' i) * (P' i * R * P' k) := by rw [hadjA]
        _ = P' k * star R * (P' i * P' i) * R * P' k := by simp only [mul_assoc]
        _ = P' k * (star R * P' i * R) * P' k := by
            rw [(hP'_proj i).isIdempotentElem.eq]; simp only [mul_assoc]
    have hstep1 : LinearMap.hsNorm
        (_root_.LinearMap.adjoint (P' i * R * P' k) * (P' i * R * P' k) - P' k) ≤
        LinearMap.hsNorm (star R * P' i * R - P' k) := by
      rw [hadjA_mul]
      exact LinearMap.hsNorm_mul_mul_le_of_isStarProjection (hP'_proj k) (hP'_proj k) _
    have hdecomp : star R * P' i * R - P' k =
        star R * (P' i - P i) * R + (star R * P i * R - P k) + (P k - P' k) := by
      rw [mul_sub, sub_mul]; abel
    have hunit : LinearMap.hsNorm (star R * (P' i - P i) * R) = LinearMap.hsNorm (P i - P' i) := by
      rw [LinearMap.hsNorm_mul_right_of_mem_unitary hR,
        LinearMap.hsNorm_mul_left_of_mem_unitary (Unitary.star_mem hR),
        LinearMap.hsNorm_sub_comm]
    have htri := hsNorm_add3_le (star R * (P' i - P i) * R) (star R * P i * R - P k) (P k - P' k)
    rw [← hdecomp, hunit] at htri
    exact hstep1.trans htri
  have hn₄ : LinearMap.hsNorm (P' i * R * P' k - V) ≤ LinearMap.hsNorm (P i - P' i) +
      LinearMap.hsNorm (star R * P i * R - P k) + LinearMap.hsNorm (P k - P' k) :=
    hV_le.trans ht₄_mid
  have hntri : LinearMap.hsNorm (projTowerSupp P * (R * P k - P i * R) * P k +
      (P i - P' i) * R * P k + P' i * R * (P k - P' k) + (P' i * R * P' k - V)) ≤
      LinearMap.hsNorm (projTowerSupp P * (R * P k - P i * R) * P k) +
        LinearMap.hsNorm ((P i - P' i) * R * P k) +
        LinearMap.hsNorm (P' i * R * (P k - P' k)) +
        LinearMap.hsNorm (P' i * R * P' k - V) :=
    hsNorm_add4_le _ _ _ _
  have hsq : LinearMap.hsNorm (projTowerSupp P * R * P k - V) ^ 2 ≤
      (LinearMap.hsNorm (projTowerSupp P * (R * P k - P i * R) * P k) +
        LinearMap.hsNorm ((P i - P' i) * R * P k) +
        LinearMap.hsNorm (P' i * R * (P k - P' k)) +
        LinearMap.hsNorm (P' i * R * P' k - V)) ^ 2 :=
    pow_le_pow_left₀ (LinearMap.hsNorm_nonneg _) (hsplit ▸ hntri) 2
  exact hsq.trans (lowd_real_sq_bound (LinearMap.hsNorm_nonneg _) (LinearMap.hsNorm_nonneg _)
    (LinearMap.hsNorm_nonneg _) (LinearMap.hsNorm_nonneg _) ht₁ ht₂ ht₃ hn₄)

private lemma lowd_term_sq_bound {j : ℕ} {P P' : Fin j → (H →ₗ[ℂ] H)} {R : H →ₗ[ℂ] H}
    (hP : ∀ i, IsStarProjection (P i)) (hP_orth : Pairwise fun i₁ i₂ : Fin j ↦ P i₁ * P i₂ = 0)
    (hR : R ∈ unitary (H →ₗ[ℂ] H)) (hP'_proj : ∀ i, IsStarProjection (P' i))
    (hj : 0 < j) (i : Fin j) {V : H →ₗ[ℂ] H}
    (hV_le : LinearMap.hsNorm ((P' i * R * P' (cycNext' hj i)) - V) ≤
      LinearMap.hsNorm (_root_.LinearMap.adjoint (P' i * R * P' (cycNext' hj i)) *
        (P' i * R * P' (cycNext' hj i)) - P' (cycNext' hj i))) :
    LinearMap.hsNorm (projTowerSupp P * R * P (cycNext' hj i) - V) ^ 2 ≤
      16 * LinearMap.hsNorm (star R * P i * R - P (cycNext' hj i)) ^ 2 +
        16 * LinearMap.hsNorm (P i - P' i) ^ 2 +
        16 * LinearMap.hsNorm (P (cycNext' hj i) - P' (cycNext' hj i)) ^ 2 := by
  have hP_sum : IsStarProjection (projTowerSupp P) := by
    rw [projTowerSupp_def]
    exact LinearMap.isStarProjection_sum Finset.univ (fun m _ ↦ hP m)
      (fun _ _ _ _ hne ↦ hP_orth hne)
  exact lowd_term_sq_bound_aux hP hP_sum (supp_mul_proj_eq'' hP hP_orth) hR hP'_proj i
    (cycNext' hj i) hV_le

/-- **Lemma 3.7** (`lem:lowd`, rounding approximate closed projection towers): any approximate
$(\delta_1, \delta_2)$-closed projection tower $(P_0, \dots, P_{j-1}; R)$ (with $0 \le \delta_2$)
can be rounded to an exact closed projection tower $(P'_0, \dots, P'_{j-1}; R')$ that is
$(j \delta_1, 64 (j^2 \delta_1 + \delta_2))$-close to $(P; R)$, with $P'_i \le P_i$,
$R'$ acting as the identity on $I - P_{\tau'}$, and
$\|P_\tau - P_{\tau'}\|_{\mathrm{HS}}^2 = \sum_{i=0}^{j-1} \|P_i - P'_i\|_{\mathrm{HS}}^2$. -/
theorem exists_closedProjTower_close_of_approx {j : ℕ} {δ₁ δ₂ : ℝ}
    {P : Fin j → (H →ₗ[ℂ] H)} {R : H →ₗ[ℂ] H} (hτ : IsApproxClosedProjTower δ₁ δ₂ P R)
    (hδ₂ : 0 ≤ δ₂) :
    ∃ (P' : Fin j → (H →ₗ[ℂ] H)) (R' : H →ₗ[ℂ] H),
      IsClosedProjTower P' R' ∧
      IsCloseProjTower ((j : ℝ) * δ₁) (64 * ((j : ℝ) ^ 2 * δ₁ + δ₂)) P R P' R' ∧
      (∀ i : Fin j, P' i * P i = P' i ∧ P i * P' i = P' i ∧ (P i - P' i).IsPositive) ∧
      R' * (1 - projTowerSupp P') = 1 - projTowerSupp P' ∧
      (1 - projTowerSupp P') * R' = 1 - projTowerSupp P' ∧
      LinearMap.hsNorm (projTowerSupp P - projTowerSupp P') ^ 2 =
        ∑ i : Fin j, LinearMap.hsNorm (P i - P' i) ^ 2 := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · refine ⟨P, 1, isClosedProjTower_iff.mpr ⟨isProjTower_iff.mpr ⟨fun i ↦ Fin.elim0 i,
        fun i ↦ Fin.elim0 i, one_mem _, fun _ hi ↦ absurd hi (by omega)⟩,
      fun h ↦ absurd h (Nat.lt_irrefl 0)⟩,
      isCloseProjTower_iff.mpr ⟨by simp only [Finset.univ_eq_empty, Finset.sum_empty,
          CharP.cast_eq_zero, zero_mul, le_refl],
        by simp only [projTowerSupp_zero, zero_mul, mul_zero, sub_self, LinearMap.hsNorm_zero,
            ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, CharP.cast_eq_zero,
            zero_add]; exact mul_nonneg (by norm_num) hδ₂⟩,
      fun i ↦ Fin.elim0 i, by simp, by simp, by simp⟩
  · obtain ⟨P', hP'_proj, hP'_orth, hP'_sub, hP'_rk, hP'_sum, _⟩ :=
      exists_eq_rank_subprojections_hsNorm_le hτ.isStarProjection (fun _ _ h ↦ hτ.pairwise_mul h)
    have hS : ∑ i : Fin (j - 1),
        |(LinearMap.normTrace (P ⟨i.1 + 1, by omega⟩)).re -
          (LinearMap.normTrace (P ⟨i.1, by omega⟩)).re| ≤ δ₁ := by
      refine (Finset.sum_le_sum fun i _ ↦ ?_).trans hτ.sum_hsNorm_sq_le
      rw [abs_sub_comm, ← LinearMap.normTrace_star_mul_mul_of_mem_unitary hτ.mem_unitary
        (P ⟨i.1, by omega⟩)]
      exact LinearMap.abs_re_normTrace_sub_le_hsNorm_sq
        (isStarProjection_star_mul_mul' hτ.mem_unitary (hτ.isStarProjection ⟨i.1, by omega⟩))
        (hτ.isStarProjection ⟨i.1 + 1, by omega⟩)
    have hε₁ : ∑ i : Fin j, LinearMap.hsNorm (P i - P' i) ^ 2 ≤ (j : ℝ) * δ₁ := by
      simp_rw [LinearMap.hsNorm_sub_comm (P _) (P' _)]
      exact hP'_sum.trans (mul_le_mul_of_nonneg_left hS (Nat.cast_nonneg _))
    have hD_proj : ∀ i : Fin j, IsStarProjection (P i - P' i) := fun i ↦
      LinearMap.isStarProjection_sub_of_mul_eq (hP'_proj i) (hτ.isStarProjection i) (hP'_sub i).1
    have hD_orth : Pairwise fun i₁ i₂ : Fin j ↦ (P i₁ - P' i₁) * (P i₂ - P' i₂) = 0 := by
      intro i₁ i₂ hne
      have h12 : P i₁ * (P i₂ - P' i₂) = 0 := by
        rw [mul_sub, ← (hP'_sub i₂).2.1, ← mul_assoc, hτ.pairwise_mul hne, zero_mul, sub_self]
      calc (P i₁ - P' i₁) * (P i₂ - P' i₂)
          = P i₁ * (P i₂ - P' i₂) - P' i₁ * (P i₂ - P' i₂) := sub_mul _ _ _
        _ = 0 - (P' i₁ * P i₁) * (P i₂ - P' i₂) := by rw [h12, (hP'_sub i₁).1]
        _ = 0 := by rw [mul_assoc, h12, mul_zero, sub_self]
    have hsupp_diff : LinearMap.hsNorm (projTowerSupp P - projTowerSupp P') ^ 2 =
        ∑ i : Fin j, LinearMap.hsNorm (P i - P' i) ^ 2 := by
      have heq : projTowerSupp P - projTowerSupp P' = ∑ i : Fin j, (P i - P' i) := by
        rw [projTowerSupp_def, projTowerSupp_def, Finset.sum_sub_distrib]
      have hsum_proj := LinearMap.isStarProjection_sum Finset.univ (fun i _ ↦ hD_proj i)
        (fun _ _ _ _ hne ↦ hD_orth hne)
      rw [heq, LinearMap.hsNorm_sq_of_isStarProjection hsum_proj, LinearMap.normTrace_sum,
        Complex.re_sum]
      exact Finset.sum_congr rfl fun i _ ↦
        (LinearMap.hsNorm_sq_of_isStarProjection (hD_proj i)).symm
    choose V hVdV hVVd hV_le using fun i : Fin j ↦
      partialIsometry_step hP'_proj hτ.mem_unitary hP'_rk hj i
    have hPV : ∀ i : Fin j, P' i * V i = V i := fun i ↦ by
      have h0 : (1 - P' i) * V i * _root_.LinearMap.adjoint ((1 - P' i) * V i) = 0 := by
        rw [← _root_.LinearMap.star_eq_adjoint, star_mul,
          (isStarProjection_one_sub' (hP'_proj i)).isSelfAdjoint.star_eq,
          _root_.LinearMap.star_eq_adjoint]
        calc (1 - P' i) * V i * (_root_.LinearMap.adjoint (V i) * (1 - P' i))
            = (1 - P' i) * (V i * _root_.LinearMap.adjoint (V i)) * (1 - P' i) := by
              simp only [mul_assoc]
          _ = (1 - P' i) * P' i * (1 - P' i) := by rw [hVVd i]
          _ = 0 := by rw [sub_mul, one_mul, (hP'_proj i).isIdempotentElem.eq, sub_self, zero_mul]
      have h1 := mul_eq_zero_of_mul_adjoint_eq_zero' h0
      rwa [sub_mul, one_mul, sub_eq_zero, eq_comm] at h1
    have hVP : ∀ i : Fin j, V i * P' (cycNext' hj i) = V i := fun i ↦ by
      have h0 : _root_.LinearMap.adjoint (V i * (1 - P' (cycNext' hj i))) *
          (V i * (1 - P' (cycNext' hj i))) = 0 := by
        rw [← _root_.LinearMap.star_eq_adjoint, star_mul,
          (isStarProjection_one_sub' (hP'_proj (cycNext' hj i))).isSelfAdjoint.star_eq,
          _root_.LinearMap.star_eq_adjoint]
        calc (1 - P' (cycNext' hj i)) * _root_.LinearMap.adjoint (V i) *
                (V i * (1 - P' (cycNext' hj i)))
            = (1 - P' (cycNext' hj i)) * (_root_.LinearMap.adjoint (V i) * V i) *
                (1 - P' (cycNext' hj i)) := by simp only [mul_assoc]
          _ = (1 - P' (cycNext' hj i)) * P' (cycNext' hj i) * (1 - P' (cycNext' hj i)) := by
              rw [hVdV i]
          _ = 0 := by
              rw [sub_mul, one_mul, (hP'_proj (cycNext' hj i)).isIdempotentElem.eq, sub_self,
                zero_mul]
      have h1 := mul_eq_zero_of_adjoint_mul_eq_zero' h0
      rwa [mul_sub, mul_one, sub_eq_zero, eq_comm] at h1
    let P_sum := projTowerSupp P
    let P'_sum := projTowerSupp P'
    have hP'_sum_proj : IsStarProjection P'_sum := by
      rw [show P'_sum = projTowerSupp P' from rfl, projTowerSupp_def]
      exact LinearMap.isStarProjection_sum Finset.univ (fun i _ ↦ hP'_proj i)
        (fun _ _ _ _ hne ↦ hP'_orth hne)
    have hP'i_supp : ∀ i, P' i * P'_sum = P' i := proj_mul_supp_eq'' hP'_proj hP'_orth
    have hsupp_P'i : ∀ i, P'_sum * P' i = P' i := supp_mul_proj_eq'' hP'_proj hP'_orth
    let R' : H →ₗ[ℂ] H := (∑ i : Fin j, V i) + (1 - P'_sum)
    have hstarR' : star R' = (∑ i : Fin j, _root_.LinearMap.adjoint (V i)) + (1 - P'_sum) := by
      rw [star_add, star_sum, (isStarProjection_one_sub' hP'_sum_proj).isSelfAdjoint.star_eq]; rfl
    have hV_compl : ∀ i : Fin j, V i * (1 - P'_sum) = 0 := fun i ↦ by
      calc V i * (1 - P'_sum) = V i * (P' (cycNext' hj i) * (1 - P'_sum)) := by
            rw [← mul_assoc, hVP i]
        _ = 0 := by rw [mul_sub, mul_one, hP'i_supp, sub_self, mul_zero]
    have hcompl_V : ∀ i : Fin j, (1 - P'_sum) * V i = 0 := fun i ↦ by
      calc (1 - P'_sum) * V i = ((1 - P'_sum) * P' i) * V i := by rw [mul_assoc, hPV i]
        _ = 0 := by rw [sub_mul, one_mul, hsupp_P'i, sub_self, zero_mul]
    have hadjV_compl : ∀ i : Fin j, _root_.LinearMap.adjoint (V i) * (1 - P'_sum) = 0 := fun i ↦ by
      rw [← _root_.LinearMap.star_eq_adjoint]
      have h := congr_arg star (hcompl_V i)
      rwa [star_mul, (isStarProjection_one_sub' hP'_sum_proj).isSelfAdjoint.star_eq, star_zero] at h
    have hcompl_adjV : ∀ i : Fin j, (1 - P'_sum) * _root_.LinearMap.adjoint (V i) = 0 := fun i ↦ by
      rw [← _root_.LinearMap.star_eq_adjoint]
      have h := congr_arg star (hV_compl i)
      rwa [star_mul, (isStarProjection_one_sub' hP'_sum_proj).isSelfAdjoint.star_eq, star_zero] at h
    have hadjV_V_ne : ∀ {i m : Fin j}, m ≠ i → _root_.LinearMap.adjoint (V i) * V m = 0 :=
      fun {i m} hmi ↦ by
      calc _root_.LinearMap.adjoint (V i) * V m
          = star (P' i * V i) * (P' m * V m) := by rw [hPV i, hPV m]; rfl
        _ = star (V i) * (P' i * P' m) * V m := by
            rw [star_mul, (hP'_proj i).isSelfAdjoint.star_eq]; simp only [mul_assoc]
        _ = 0 := by rw [hP'_orth hmi.symm, mul_zero, zero_mul]
    have hR'_unit : R' ∈ unitary (H →ₗ[ℂ] H) := by
      rw [Unitary.mem_iff]
      have h1P'_idem := (isStarProjection_one_sub' hP'_sum_proj).isIdempotentElem.eq
      have hleft : star R' * R' = 1 := by
        rw [hstarR', add_mul, mul_add, mul_add, h1P'_idem]
        have h1 : (∑ i : Fin j, _root_.LinearMap.adjoint (V i)) * (∑ m : Fin j, V m) = P'_sum := by
          rw [Finset.sum_mul]
          have hs : (∑ i : Fin j, _root_.LinearMap.adjoint (V i) * ∑ m : Fin j, V m) =
              ∑ i : Fin j, P' (cycNext' hj i) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.mul_sum, Finset.sum_eq_single i]
            · exact hVdV i
            · intro m _ hmi; exact hadjV_V_ne hmi
            · intro hi; exact absurd (Finset.mem_univ i) hi
          rw [hs, show P'_sum = projTowerSupp P' from rfl, projTowerSupp_def]
          exact Fintype.sum_bijective (cycNext' hj) (cycNext'_bijective hj) _ _ fun _ ↦ rfl
        have h2 : (∑ i : Fin j, _root_.LinearMap.adjoint (V i)) * (1 - P'_sum) = 0 := by
          rw [Finset.sum_mul]; exact Finset.sum_eq_zero fun i _ ↦ hadjV_compl i
        have h3 : (1 - P'_sum) * (∑ m : Fin j, V m) = 0 := by
          rw [Finset.mul_sum]; exact Finset.sum_eq_zero fun m _ ↦ hcompl_V m
        rw [h1, h2, h3, add_zero, zero_add, add_sub_cancel]
      have hright : R' * star R' = 1 := by
        rw [hstarR', add_mul, mul_add, mul_add, h1P'_idem]
        have h1 : (∑ i : Fin j, V i) * (∑ m : Fin j, _root_.LinearMap.adjoint (V m)) = P'_sum := by
          rw [Finset.sum_mul, show P'_sum = projTowerSupp P' from rfl, projTowerSupp_def]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum, Finset.sum_eq_single i]
          · exact hVVd i
          · intro m _ hmi
            calc V i * _root_.LinearMap.adjoint (V m)
                = (V i * P' (cycNext' hj i)) * star (V m * P' (cycNext' hj m)) := by
                  rw [hVP i, hVP m]; rfl
              _ = V i * (P' (cycNext' hj i) * P' (cycNext' hj m)) * star (V m) := by
                  rw [star_mul, (hP'_proj (cycNext' hj m)).isSelfAdjoint.star_eq]
                  simp only [mul_assoc]
              _ = 0 := by
                  rw [hP'_orth (fun h ↦ hmi ((cycNext'_bijective hj).1 h).symm),
                    mul_zero, zero_mul]
          · intro hi; exact absurd (Finset.mem_univ i) hi
        have h2 : (∑ i : Fin j, V i) * (1 - P'_sum) = 0 := by
          rw [Finset.sum_mul]; exact Finset.sum_eq_zero fun i _ ↦ hV_compl i
        have h3 : (1 - P'_sum) * (∑ m : Fin j, _root_.LinearMap.adjoint (V m)) = 0 := by
          rw [Finset.mul_sum]; exact Finset.sum_eq_zero fun m _ ↦ hcompl_adjV m
        rw [h1, h2, h3, add_zero, zero_add, add_sub_cancel]
      exact ⟨hleft, hright⟩
    have hconj_all : ∀ i : Fin j, star R' * P' i * R' = P' (cycNext' hj i) := fun i ↦ by
      have hleft : star R' * P' i = _root_.LinearMap.adjoint (V i) := by
        rw [hstarR', add_mul, Finset.sum_mul, Finset.sum_eq_single i]
        · have hcompl_Pi : (1 - P'_sum) * P' i = 0 := by
            rw [sub_mul, one_mul, hsupp_P'i i, sub_self]
          have hadj_Pi :
              _root_.LinearMap.adjoint (V i) * P' i = _root_.LinearMap.adjoint (V i) := by
            rw [← _root_.LinearMap.star_eq_adjoint]
            have h := congr_arg star (hPV i)
            rwa [star_mul, (hP'_proj i).isSelfAdjoint.star_eq] at h
          rw [hcompl_Pi, add_zero, hadj_Pi]
        · intro m _ hmi
          calc _root_.LinearMap.adjoint (V m) * P' i = star (P' m * V m) * P' i := by
                rw [hPV m]; rfl
            _ = star (V m) * (P' m * P' i) := by
                rw [star_mul, (hP'_proj m).isSelfAdjoint.star_eq, mul_assoc]
            _ = 0 := by rw [hP'_orth hmi, mul_zero]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      rw [hleft, mul_add, Finset.mul_sum, hadjV_compl i, add_zero, Finset.sum_eq_single i]
      · exact hVdV i
      · intro m _ hmi; exact hadjV_V_ne hmi
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have hclosed : IsClosedProjTower P' R' := by
      refine isClosedProjTower_iff.mpr
        ⟨isProjTower_iff.mpr ⟨hP'_proj, hP'_orth, hR'_unit, fun i hi ↦ ?_⟩, fun _ ↦ ?_⟩
      · have h := hconj_all ⟨i, by omega⟩
        have hmod : cycNext' hj ⟨i, by omega⟩ = ⟨i + 1, hi⟩ :=
          Fin.ext (Nat.mod_eq_of_lt hi)
        rwa [hmod] at h
      · have h := hconj_all ⟨j - 1, Nat.sub_lt hj Nat.one_pos⟩
        have hmod : cycNext' hj ⟨j - 1, Nat.sub_lt hj Nat.one_pos⟩ = ⟨0, hj⟩ :=
          Fin.ext (by dsimp [cycNext']; rw [show j - 1 + 1 = j by omega, Nat.mod_self])
        rwa [hmod] at h
    have hR'_compl_right : R' * (1 - P'_sum) = 1 - P'_sum := by
      dsimp [R']
      rw [add_mul, Finset.sum_mul, Finset.sum_eq_zero (fun i _ ↦ hV_compl i), zero_add,
        (isStarProjection_one_sub' hP'_sum_proj).isIdempotentElem.eq]
    have hR'_compl_left : (1 - P'_sum) * R' = 1 - P'_sum := by
      dsimp [R']
      rw [mul_add, Finset.mul_sum, Finset.sum_eq_zero (fun i _ ↦ hcompl_V i), zero_add,
        (isStarProjection_one_sub' hP'_sum_proj).isIdempotentElem.eq]
    have hP_mul_Psum : ∀ i : Fin j, P_sum * P i = P i :=
      supp_mul_proj_eq'' hτ.isStarProjection (fun _ _ h ↦ hτ.pairwise_mul h)
    have hP'sum_mul_Pk : ∀ k : Fin j, P'_sum * P k = P' k := fun k ↦ by
      rw [show P'_sum = projTowerSupp P' from rfl, projTowerSupp_def, Finset.sum_mul,
        Finset.sum_eq_single k]
      · exact (hP'_sub k).1
      · intro m _ hmk; rw [← (hP'_sub m).1, mul_assoc, hτ.pairwise_mul hmk, mul_zero]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    have hR'_P'k : ∀ k : Fin j, P'_sum * R' * P' k = V (cycPrev' hj k) := fun k ↦ by
      have hRk : R' * P' k = V (cycPrev' hj k) := by
        dsimp [R']; rw [add_mul, Finset.sum_mul]
        have hcompl_k : (1 - P'_sum) * P' k = 0 := by
          rw [sub_mul, one_mul, hsupp_P'i k, sub_self]
        rw [hcompl_k, add_zero, Finset.sum_eq_single (cycPrev' hj k)]
        · rw [← hVP (cycPrev' hj k), cycNext'_cycPrev', mul_assoc,
            (hP'_proj k).isIdempotentElem.eq]
        · intro m _ hm
          calc V m * P' k = V m * (P' (cycNext' hj m) * P' k) := by rw [← mul_assoc, hVP m]
            _ = 0 := by rw [hP'_orth (fun h ↦ hm (by rw [← cycPrev'_cycNext' hj m, h])), mul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [mul_assoc, hRk, ← hPV (cycPrev' hj k), ← mul_assoc, hsupp_P'i, hPV]
    have hpyth : LinearMap.hsNorm (P_sum * R * P_sum - P'_sum * R' * P'_sum) ^ 2 =
        ∑ i : Fin j, LinearMap.hsNorm (P_sum * R * P (cycNext' hj i) - V i) ^ 2 := by
      have hP'_mul_Psum : P'_sum * P_sum = P'_sum := by
        calc P'_sum * P_sum
            = P'_sum * ∑ k : Fin j, P k := congrArg (P'_sum * ·) (projTowerSupp_def P)
          _ = ∑ k : Fin j, P'_sum * P k := Finset.mul_sum _ _ _
          _ = ∑ k : Fin j, P' k := Finset.sum_congr rfl fun k _ ↦ hP'sum_mul_Pk k
          _ = P'_sum := (projTowerSupp_def P').symm
      have hX_right : (P_sum * R * P_sum - P'_sum * R' * P'_sum) * P_sum =
          P_sum * R * P_sum - P'_sum * R' * P'_sum := by
        rw [sub_mul, mul_assoc (P_sum * R) P_sum P_sum,
          hτ.isStarProjection_projTowerSupp.isIdempotentElem.eq,
          mul_assoc (P'_sum * R') P'_sum P_sum, hP'_mul_Psum]
      rw [← hX_right]
      have hsum := LinearMap.hsNorm_mul_sum_proj_sq Finset.univ
        (fun k _ ↦ hτ.isStarProjection k) (fun _ _ _ _ hne ↦ hτ.pairwise_mul hne)
        (P_sum * R * P_sum - P'_sum * R' * P'_sum)
      rw [← projTowerSupp_def] at hsum; rw [hsum]
      have hsum_k :
          (∑ k : Fin j, LinearMap.hsNorm ((P_sum * R * P_sum - P'_sum * R' * P'_sum) * P k) ^ 2) =
            ∑ k : Fin j, LinearMap.hsNorm (P_sum * R * P k - V (cycPrev' hj k)) ^ 2 :=
        Finset.sum_congr rfl fun k _ ↦ by
          rw [sub_mul, mul_assoc (P_sum * R) P_sum (P k), hP_mul_Psum k,
            mul_assoc (P'_sum * R') P'_sum (P k), hP'sum_mul_Pk k, hR'_P'k k]
      rw [hsum_k]
      refine (Fintype.sum_bijective (cycNext' hj) (cycNext'_bijective hj) _ _ fun i ↦ ?_).symm
      rw [cycPrev'_cycNext']
    have hterm_sq : ∀ i : Fin j,
        LinearMap.hsNorm (P_sum * R * P (cycNext' hj i) - V i) ^ 2 ≤
          16 * LinearMap.hsNorm (star R * P i * R - P (cycNext' hj i)) ^ 2 +
            16 * LinearMap.hsNorm (P i - P' i) ^ 2 +
            16 * LinearMap.hsNorm (P (cycNext' hj i) - P' (cycNext' hj i)) ^ 2 :=
      fun i ↦ lowd_term_sq_bound hτ.isStarProjection (fun _ _ h ↦ hτ.pairwise_mul h)
        hτ.mem_unitary hP'_proj hj i (hV_le i)
    have hstep_sum : ∑ i : Fin j, LinearMap.hsNorm (star R * P i * R - P (cycNext' hj i)) ^ 2 ≤
        δ₁ + δ₂ := by
      rw [sum_fin_split_last hj]
      have h1 : (∑ i : Fin (j - 1),
          LinearMap.hsNorm (star R * P ⟨i.1, by omega⟩ * R -
            P (cycNext' hj ⟨i.1, by omega⟩)) ^ 2) =
          ∑ i : Fin (j - 1),
            LinearMap.hsNorm (star R * P ⟨i.1, by omega⟩ * R - P ⟨i.1 + 1, by omega⟩) ^ 2 :=
        Finset.sum_congr rfl fun i _ ↦ by
          have hi : i.1 + 1 < j := by have := i.isLt; omega
          rw [show cycNext' hj ⟨i.1, by omega⟩ = ⟨i.1 + 1, hi⟩ from
            Fin.ext (Nat.mod_eq_of_lt hi)]
      have h2 : cycNext' hj ⟨j - 1, Nat.sub_lt hj Nat.one_pos⟩ = ⟨0, hj⟩ :=
        Fin.ext (by dsimp [cycNext']; rw [show j - 1 + 1 = j by omega, Nat.mod_self])
      rw [h1, h2]
      exact add_le_add hτ.sum_hsNorm_sq_le (hτ.hsNorm_last_sq_le hj)
    have hε₂ : LinearMap.hsNorm (P_sum * R * P_sum - P'_sum * R' * P'_sum) ^ 2 ≤
        64 * ((j : ℝ) ^ 2 * δ₁ + δ₂) := by
      rw [hpyth]
      calc ∑ i : Fin j, LinearMap.hsNorm (P_sum * R * P (cycNext' hj i) - V i) ^ 2
          ≤ ∑ i : Fin j,
              (16 * LinearMap.hsNorm (star R * P i * R - P (cycNext' hj i)) ^ 2 +
                16 * LinearMap.hsNorm (P i - P' i) ^ 2 +
                16 * LinearMap.hsNorm (P (cycNext' hj i) - P' (cycNext' hj i)) ^ 2) :=
            Finset.sum_le_sum fun i _ ↦ hterm_sq i
        _ = 16 * (∑ i : Fin j, LinearMap.hsNorm (star R * P i * R - P (cycNext' hj i)) ^ 2) +
              32 * (∑ i : Fin j, LinearMap.hsNorm (P i - P' i) ^ 2) := by
            have hcyc :
                ∑ i : Fin j, LinearMap.hsNorm (P (cycNext' hj i) - P' (cycNext' hj i)) ^ 2 =
                  ∑ i : Fin j, LinearMap.hsNorm (P i - P' i) ^ 2 :=
              Fintype.sum_bijective (cycNext' hj) (cycNext'_bijective hj) _ _ fun _ ↦ rfl
            simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hcyc]; ring
        _ ≤ 16 * (δ₁ + δ₂) + 32 * ((j : ℝ) * δ₁) := by gcongr
        _ ≤ 64 * ((j : ℝ) ^ 2 * δ₁ + δ₂) := by
            have h1j : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
            have hδ₁_nn := hτ.nonneg_left
            have hj_sq : (j : ℝ) ≤ (j : ℝ) ^ 2 := by nlinarith
            have h1_sq : (1 : ℝ) ≤ (j : ℝ) ^ 2 := by nlinarith
            have hδ₁_le : δ₁ ≤ (j : ℝ) ^ 2 * δ₁ := le_mul_of_one_le_left hδ₁_nn h1_sq
            have hjδ₁_le : (j : ℝ) * δ₁ ≤ (j : ℝ) ^ 2 * δ₁ :=
              mul_le_mul_of_nonneg_right hj_sq hδ₁_nn
            linarith
    exact ⟨P', R', hclosed, ⟨hε₁, hε₂⟩, hP'_sub, hR'_compl_right, hR'_compl_left, hsupp_diff⟩

/-- **Claim 4.9** (`claim:approx_inv_supp`, unitary conjugation identity): for any approximate
closed projection tower $(P; R)$, $\|P_\tau R - R P_\tau\|_{\mathrm{HS}}^2 =
\|R^* P_\tau R - P_\tau\|_{\mathrm{HS}}^2$. -/
theorem IsApproxClosedProjTower.hsNorm_comm_projTowerSupp_sq_eq {j : ℕ} {δ₁ δ₂ : ℝ}
    {P : Fin j → (H →ₗ[ℂ] H)} {R : H →ₗ[ℂ] H} (hτ : IsApproxClosedProjTower δ₁ δ₂ P R) :
    LinearMap.hsNorm (projTowerSupp P * R - R * projTowerSupp P) ^ 2 =
      LinearMap.hsNorm (star R * projTowerSupp P * R - projTowerSupp P) ^ 2 := by
  have heq : LinearMap.hsNorm (projTowerSupp P * R - R * projTowerSupp P) =
      LinearMap.hsNorm (star R * projTowerSupp P * R - projTowerSupp P) := by
    calc LinearMap.hsNorm (projTowerSupp P * R - R * projTowerSupp P)
        = LinearMap.hsNorm (star R * (projTowerSupp P * R - R * projTowerSupp P)) :=
          (LinearMap.hsNorm_mul_left_of_mem_unitary (Unitary.star_mem hτ.mem_unitary) _).symm
      _ = LinearMap.hsNorm (star R * projTowerSupp P * R - projTowerSupp P) := by
          rw [mul_sub, ← mul_assoc (star R) R, Unitary.star_mul_self_of_mem hτ.mem_unitary,
            one_mul, mul_assoc]
  rw [heq]

/-- **Claim 4.9** (`claim:approx_inv_supp`, sharpened bound): for any approximate
$(\delta_1, \delta_2)$-closed projection tower $(P; R)$ with $0 \le \delta_2$,
$\|R^* P_\tau R - P_\tau\|_{\mathrm{HS}}^2 \le \delta_1 + \delta_2$. -/
theorem IsApproxClosedProjTower.hsNorm_star_mul_projTowerSupp_mul_sub_sq_le {j : ℕ} {δ₁ δ₂ : ℝ}
    {P : Fin j → (H →ₗ[ℂ] H)} {R : H →ₗ[ℂ] H} (hτ : IsApproxClosedProjTower δ₁ δ₂ P R)
    (hδ₂ : 0 ≤ δ₂) :
    LinearMap.hsNorm (star R * projTowerSupp P * R - projTowerSupp P) ^ 2 ≤ δ₁ + δ₂ := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp; linarith [hτ.nonneg_left]
  · let Q : Fin j → (H →ₗ[ℂ] H) := fun i ↦ star R * P i * R
    let Q_sum : H →ₗ[ℂ] H := star R * projTowerSupp P * R
    let P_sum : H →ₗ[ℂ] H := projTowerSupp P
    have hP_sum := hτ.isStarProjection_projTowerSupp
    have hQ_sum := isStarProjection_star_mul_mul' hτ.mem_unitary hP_sum
    have hQ_i : ∀ i : Fin j, IsStarProjection (Q i) :=
      fun i ↦ isStarProjection_star_mul_mul' hτ.mem_unitary (hτ.isStarProjection i)
    have hQ_eq : Q_sum = ∑ i : Fin j, Q i := by
      dsimp [Q_sum, Q, P_sum]; rw [projTowerSupp_def, Finset.mul_sum, Finset.sum_mul]
    have hnorm_QP : ∀ (A B : H →ₗ[ℂ] H), IsStarProjection A → IsStarProjection B →
        LinearMap.hsNorm (A - B) ^ 2 =
          (LinearMap.normTrace A).re + (LinearMap.normTrace B).re -
            2 * (LinearMap.normTrace (A * B)).re := fun A B hA hB ↦ by
      rw [LinearMap.hsNorm_sq, ← _root_.LinearMap.star_eq_adjoint (A - B), star_sub,
        hA.isSelfAdjoint.star_eq, hB.isSelfAdjoint.star_eq, sub_mul, mul_sub, mul_sub,
        hA.isIdempotentElem.eq, hB.isIdempotentElem.eq, LinearMap.normTrace_sub,
        LinearMap.normTrace_sub, LinearMap.normTrace_sub, LinearMap.normTrace_mul_comm B A]
      simp only [Complex.sub_re]; ring
    have htr_Qsum : (LinearMap.normTrace Q_sum).re = (LinearMap.normTrace P_sum).re := by
      dsimp [Q_sum, P_sum]
      rw [LinearMap.normTrace_star_mul_mul_of_mem_unitary hτ.mem_unitary]
    have htr_QP_nn : ∀ i k : Fin j, 0 ≤ (LinearMap.normTrace (Q i * P k)).re := fun i k ↦ by
      have hQi := hQ_i i; have hPk := hτ.isStarProjection k
      have htr_eq : LinearMap.normTrace (Q i * P k) =
          LinearMap.normTrace (_root_.LinearMap.adjoint (P k * Q i) * (P k * Q i)) := by
        calc LinearMap.normTrace (Q i * P k)
            = LinearMap.normTrace ((Q i * Q i) * P k) := by rw [hQi.isIdempotentElem.eq]
          _ = LinearMap.normTrace (Q i * (Q i * P k)) := by rw [mul_assoc]
          _ = LinearMap.normTrace ((Q i * P k) * Q i) := by
              rw [LinearMap.normTrace_mul_comm (Q i) (Q i * P k)]
          _ = LinearMap.normTrace ((Q i * (P k * P k)) * Q i) := by
              rw [hPk.isIdempotentElem.eq]
          _ = LinearMap.normTrace (_root_.LinearMap.adjoint (P k * Q i) * (P k * Q i)) := by
              rw [← _root_.LinearMap.star_eq_adjoint, star_mul, hPk.isSelfAdjoint.star_eq,
                hQi.isSelfAdjoint.star_eq]
              simp only [mul_assoc]
      rw [htr_eq]
      exact LinearMap.re_normTrace_nonneg_of_isPositive
        (by simpa only [Module.End.mul_eq_comp] using
          _root_.LinearMap.isPositive_adjoint_comp_self (P k * Q i))
    have hmain : LinearMap.hsNorm (Q_sum - P_sum) ^ 2 ≤
        ∑ i : Fin j, LinearMap.hsNorm (Q i - P (cycNext' hj i)) ^ 2 := by
      rw [hnorm_QP Q_sum P_sum hQ_sum hP_sum, ← htr_Qsum]
      have hprod_sum : (LinearMap.normTrace (Q_sum * P_sum)).re =
          ∑ i : Fin j, ∑ k : Fin j, (LinearMap.normTrace (Q i * P k)).re := by
        rw [hQ_eq, show P_sum = ∑ k : Fin j, P k from projTowerSupp_def P, Finset.sum_mul]
        simp_rw [Finset.mul_sum, LinearMap.normTrace_sum, Complex.re_sum]
      have hQ_sum_tr : (LinearMap.normTrace Q_sum).re =
          ∑ i : Fin j, (LinearMap.normTrace (Q i)).re := by
        rw [hQ_eq, LinearMap.normTrace_sum, Complex.re_sum]
      have hP_cyc_tr : (LinearMap.normTrace Q_sum).re =
          ∑ i : Fin j, (LinearMap.normTrace (P (cycNext' hj i))).re := by
        rw [htr_Qsum, show P_sum = ∑ i : Fin j, P i from projTowerSupp_def P,
          LinearMap.normTrace_sum, Complex.re_sum]
        exact (Fintype.sum_bijective (cycNext' hj) (cycNext'_bijective hj) _ _ fun _ ↦ rfl).symm
      calc (LinearMap.normTrace Q_sum).re + (LinearMap.normTrace Q_sum).re -
            2 * (LinearMap.normTrace (Q_sum * P_sum)).re
          ≤ (LinearMap.normTrace Q_sum).re + (LinearMap.normTrace Q_sum).re -
              2 * ∑ i : Fin j, (LinearMap.normTrace (Q i * P (cycNext' hj i))).re := by
            rw [hprod_sum]
            gcongr with i
            exact Finset.single_le_sum (fun k _ ↦ htr_QP_nn i k) (Finset.mem_univ (cycNext' hj i))
        _ = ∑ i : Fin j,
              ((LinearMap.normTrace (Q i)).re + (LinearMap.normTrace (P (cycNext' hj i))).re -
                2 * (LinearMap.normTrace (Q i * P (cycNext' hj i))).re) := by
            nth_rw 1 [hQ_sum_tr]; nth_rw 1 [hP_cyc_tr]
            simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
        _ = ∑ i : Fin j, LinearMap.hsNorm (Q i - P (cycNext' hj i)) ^ 2 :=
            Finset.sum_congr rfl fun i _ ↦
              (hnorm_QP (Q i) (P (cycNext' hj i)) (hQ_i i) (hτ.isStarProjection _)).symm
    refine hmain.trans ?_
    rw [sum_fin_split_last hj]
    have h1 : (∑ i : Fin (j - 1),
        LinearMap.hsNorm (Q ⟨i.1, by omega⟩ - P (cycNext' hj ⟨i.1, by omega⟩)) ^ 2) =
        ∑ i : Fin (j - 1),
          LinearMap.hsNorm (star R * P ⟨i.1, by omega⟩ * R - P ⟨i.1 + 1, by omega⟩) ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ by
        have hi : i.1 + 1 < j := by have := i.isLt; omega
        rw [show cycNext' hj ⟨i.1, by omega⟩ = ⟨i.1 + 1, hi⟩ from
          Fin.ext (Nat.mod_eq_of_lt hi)]
    have h2 : cycNext' hj ⟨j - 1, Nat.sub_lt hj Nat.one_pos⟩ = ⟨0, hj⟩ :=
      Fin.ext (by dsimp [cycNext']; rw [show j - 1 + 1 = j by omega, Nat.mod_self])
    rw [h1, h2]
    exact add_le_add hτ.sum_hsNorm_sq_le (hτ.hsNorm_last_sq_le hj)

/-- **Claim 4.9** (`claim:approx_inv_supp`): for any approximate $(\delta_1, \delta_2)$-closed
projection tower $(P; R)$ with $0 \le \delta_2$,
$\|P_\tau R - R P_\tau\|_{\mathrm{HS}}^2 \le \delta_1 + \delta_2$. -/
theorem IsApproxClosedProjTower.hsNorm_comm_projTowerSupp_sq_le {j : ℕ} {δ₁ δ₂ : ℝ}
    {P : Fin j → (H →ₗ[ℂ] H)} {R : H →ₗ[ℂ] H} (hτ : IsApproxClosedProjTower δ₁ δ₂ P R)
    (hδ₂ : 0 ≤ δ₂) :
    LinearMap.hsNorm (projTowerSupp P * R - R * projTowerSupp P) ^ 2 ≤ δ₁ + δ₂ := by
  rw [hτ.hsNorm_comm_projTowerSupp_sq_eq]
  exact hτ.hsNorm_star_mul_projTowerSupp_mul_sub_sq_le hδ₂

/-- **Claim 4.9** (`claim:approx_inv_supp`, height-scaled form): for any approximate
$(\delta_1, \delta_2)$-closed projection tower $(P; R)$ of height $j \ge 1$ with $0 \le \delta_2$,
$\|P_\tau R - R P_\tau\|_{\mathrm{HS}}^2 \le j \delta_1 + \delta_2$. -/
theorem IsApproxClosedProjTower.hsNorm_comm_projTowerSupp_sq_le_mul {j : ℕ} {δ₁ δ₂ : ℝ}
    {P : Fin j → (H →ₗ[ℂ] H)} {R : H →ₗ[ℂ] H} (hτ : IsApproxClosedProjTower δ₁ δ₂ P R)
    (hj : 1 ≤ j) (hδ₂ : 0 ≤ δ₂) :
    LinearMap.hsNorm (projTowerSupp P * R - R * projTowerSupp P) ^ 2 ≤ (j : ℝ) * δ₁ + δ₂ := by
  have h1j : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
  exact (hτ.hsNorm_comm_projTowerSupp_sq_le hδ₂).trans
    (add_le_add_left (le_mul_of_one_le_left hτ.nonneg_left h1j) _)

end ApproximateTowers

section ApproxTowersWitness

private lemma toEuclideanLin_mul_eq''' {d : ℕ} (A B : _root_.Matrix (Fin d) (Fin d) ℂ) :
    _root_.Matrix.toEuclideanLin (A * B) =
      _root_.Matrix.toEuclideanLin A * _root_.Matrix.toEuclideanLin B := by
  rw [Module.End.mul_eq_comp]
  exact _root_.Matrix.toLpLin_mul_same 2 A B

private lemma star_toEuclideanLin_eq''' {d : ℕ} (A : _root_.Matrix (Fin d) (Fin d) ℂ) :
    star (_root_.Matrix.toEuclideanLin A) = _root_.Matrix.toEuclideanLin (star A) := by
  rw [_root_.LinearMap.star_eq_adjoint,
    ← _root_.Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
    ← _root_.Matrix.star_eq_conjTranspose]

/-- Unconditional, non-degenerate finite-dimensional witness on `EuclideanSpace ℂ (Fin 3)` with
height $j = 2$, unequal-rank projections $P_0 = \mathrm{diag}(1, 0, 0)$ and
$P_1 = \mathrm{diag}(0, 1, 1)$, coordinate-swap unitary $R$ ($e_0 \leftrightarrow e_1$, fixing
$e_2$), and $\delta_1 = \delta_2 = 1 / 3$, proving `IsApproxClosedProjTower (1 / 3) (1 / 3) P R`,
`¬ IsClosedProjTower P R`, and instantiating `exists_closedProjTower_close_of_approx` and
`IsApproxClosedProjTower.hsNorm_comm_projTowerSupp_sq_le_mul`. -/
theorem witness_approxClosedProjTower_rounding :
    ∃ (δ₁ δ₂ : ℝ)
      (P : Fin 2 → (EuclideanSpace ℂ (Fin 3) →ₗ[ℂ] EuclideanSpace ℂ (Fin 3)))
      (R : EuclideanSpace ℂ (Fin 3) →ₗ[ℂ] EuclideanSpace ℂ (Fin 3)),
      0 < δ₁ ∧ 0 < δ₂ ∧
      P 0 ≠ 0 ∧
      P 1 ≠ 0 ∧
      R ≠ 1 ∧
      ¬ IsClosedProjTower P R ∧
      IsApproxClosedProjTower δ₁ δ₂ P R ∧
      (∃ (P' : Fin 2 → (EuclideanSpace ℂ (Fin 3) →ₗ[ℂ] EuclideanSpace ℂ (Fin 3)))
        (R' : EuclideanSpace ℂ (Fin 3) →ₗ[ℂ] EuclideanSpace ℂ (Fin 3)),
        IsClosedProjTower P' R' ∧
        IsCloseProjTower ((2 : ℝ) * δ₁) (64 * ((2 : ℝ) ^ 2 * δ₁ + δ₂)) P R P' R' ∧
        (∀ i : Fin 2, P' i * P i = P' i ∧ P i * P' i = P' i ∧ (P i - P' i).IsPositive) ∧
        R' * (1 - projTowerSupp P') = 1 - projTowerSupp P' ∧
        (1 - projTowerSupp P') * R' = 1 - projTowerSupp P' ∧
        LinearMap.hsNorm (projTowerSupp P - projTowerSupp P') ^ 2 =
          ∑ i : Fin 2, LinearMap.hsNorm (P i - P' i) ^ 2) ∧
      LinearMap.hsNorm (projTowerSupp P * R - R * projTowerSupp P) ^ 2 ≤
        (2 : ℝ) * δ₁ + δ₂ := by
  let P₀M : _root_.Matrix (Fin 3) (Fin 3) ℂ := _root_.Matrix.diagonal ![1, 0, 0]
  let P₁M : _root_.Matrix (Fin 3) (Fin 3) ℂ := _root_.Matrix.diagonal ![0, 1, 1]
  let PM : Fin 2 → _root_.Matrix (Fin 3) (Fin 3) ℂ := fun i ↦ if i = 0 then P₀M else P₁M
  let RM : _root_.Matrix (Fin 3) (Fin 3) ℂ := !![0, 1, 0; 1, 0, 0; 0, 0, 1]
  let P : Fin 2 → (EuclideanSpace ℂ (Fin 3) →ₗ[ℂ] EuclideanSpace ℂ (Fin 3)) :=
    fun i ↦ _root_.Matrix.toEuclideanLin (PM i)
  let R : EuclideanSpace ℂ (Fin 3) →ₗ[ℂ] EuclideanSpace ℂ (Fin 3) :=
    _root_.Matrix.toEuclideanLin RM
  have hstar_PM : ∀ i : Fin 2, star (PM i) = PM i := fun i ↦ by
    rw [_root_.Matrix.star_eq_conjTranspose]
    ext k l; fin_cases i <;> fin_cases k <;> fin_cases l <;> simp [PM, P₀M, P₁M]
  have hmul_PM : ∀ i : Fin 2, PM i * PM i = PM i := fun i ↦ by
    ext k l
    simp only [_root_.Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases i <;> fin_cases k <;> fin_cases l <;> simp [PM, P₀M, P₁M]
  have hP : ∀ i : Fin 2, IsStarProjection (P i) := fun i ↦ by
    rw [isStarProjection_iff, IsIdempotentElem, IsSelfAdjoint, star_toEuclideanLin_eq''']
    refine ⟨?_, congr_arg _root_.Matrix.toEuclideanLin (hstar_PM i)⟩
    change _root_.Matrix.toEuclideanLin (PM i) * _root_.Matrix.toEuclideanLin (PM i) =
      _root_.Matrix.toEuclideanLin (PM i)
    rw [← toEuclideanLin_mul_eq''', hmul_PM i]
  have horth : Pairwise fun i₁ i₂ : Fin 2 ↦ P i₁ * P i₂ = 0 := fun i₁ i₂ hne ↦ by
    change _root_.Matrix.toEuclideanLin (PM i₁) * _root_.Matrix.toEuclideanLin (PM i₂) = 0
    rw [← toEuclideanLin_mul_eq''']
    have hm : PM i₁ * PM i₂ = 0 := by
      ext k l
      simp only [_root_.Matrix.mul_apply, Fin.sum_univ_three, _root_.Matrix.zero_apply]
      fin_cases i₁ <;> fin_cases i₂
      · exact absurd rfl hne
      · fin_cases k <;> fin_cases l <;> simp [PM, P₀M, P₁M]
      · fin_cases k <;> fin_cases l <;> simp [PM, P₀M, P₁M]
      · exact absurd rfl hne
    rw [hm, map_zero]
  have hstar_RM : star RM = RM := by
    rw [_root_.Matrix.star_eq_conjTranspose]
    ext i j; fin_cases i <;> fin_cases j <;> simp [RM]
  have hRM_sq : RM * RM = 1 := by
    ext i j
    simp only [_root_.Matrix.mul_apply, Fin.sum_univ_three, _root_.Matrix.one_apply]
    fin_cases i <;> fin_cases j <;> simp [RM]
  have hR_unit : R ∈ unitary (EuclideanSpace ℂ (Fin 3) →ₗ[ℂ] EuclideanSpace ℂ (Fin 3)) := by
    rw [Unitary.mem_iff, star_toEuclideanLin_eq''', hstar_RM]
    change _root_.Matrix.toEuclideanLin RM * _root_.Matrix.toEuclideanLin RM = 1 ∧
      _root_.Matrix.toEuclideanLin RM * _root_.Matrix.toEuclideanLin RM = 1
    rw [← toEuclideanLin_mul_eq''', hRM_sq, _root_.Matrix.toLpLin_one 2]
    exact ⟨rfl, rfl⟩
  have hdiff01_mat : star R * P 0 * R - P 1 =
      _root_.Matrix.toEuclideanLin (_root_.Matrix.diagonal ![0, 0, -1]) := by
    dsimp [R, P]
    rw [star_toEuclideanLin_eq''', hstar_RM, ← toEuclideanLin_mul_eq''',
      ← toEuclideanLin_mul_eq''', ← map_sub]
    congr 1; ext i j
    simp only [_root_.Matrix.sub_apply, _root_.Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> simp [RM, PM, P₀M, P₁M]
  have hdiff01 : LinearMap.hsNorm (star R * P 0 * R - P 1) ^ 2 = 1 / 3 := by
    rw [hdiff01_mat, Matrix.hsNorm_toEuclideanLin, Matrix.hsNorm_sq_eq_sum_sum_norm_sq]
    simp [Fin.sum_univ_three]
  have hdiff10 : LinearMap.hsNorm (star R * P 1 * R - P 0) ^ 2 = 1 / 3 := by
    have hmat : star R * P 1 * R - P 0 =
        _root_.Matrix.toEuclideanLin (_root_.Matrix.diagonal ![0, 0, 1]) := by
      dsimp [R, P]
      rw [star_toEuclideanLin_eq''', hstar_RM, ← toEuclideanLin_mul_eq''',
        ← toEuclideanLin_mul_eq''', ← map_sub]
      congr 1; ext i j
      simp only [_root_.Matrix.sub_apply, _root_.Matrix.mul_apply, Fin.sum_univ_three]
      fin_cases i <;> fin_cases j <;> simp [RM, PM, P₀M, P₁M]
    rw [hmat, Matrix.hsNorm_toEuclideanLin, Matrix.hsNorm_sq_eq_sum_sum_norm_sq]
    simp [Fin.sum_univ_three]
  have hτ : IsApproxClosedProjTower (1 / 3) (1 / 3) P R := by
    refine isApproxClosedProjTower_iff.mpr ⟨hP, horth, hR_unit, ?_, ?_⟩
    · rw [Fin.sum_univ_one]
      simpa using hdiff01.le
    · intro _; simpa using hdiff10.le
  have hnot_closed : ¬ IsClosedProjTower P R := fun hcl ↦ by
    have h01 : star R * P 0 * R - P 1 = 0 :=
      sub_eq_zero.mpr (hcl.isProjTower.star_mul_apply_mul_succ 0 (by omega))
    rw [hdiff01_mat] at h01
    have he2 := congr_fun (congr_arg WithLp.ofLp
      (_root_.LinearMap.congr_fun h01 (EuclideanSpace.single 2 (1 : ℂ)))) 2
    simp [_root_.Matrix.toLpLin_apply] at he2
  have hP0_ne : P 0 ≠ 0 := fun h ↦ by
    have h0 := congr_fun (congr_arg WithLp.ofLp
      (_root_.LinearMap.congr_fun h (EuclideanSpace.single 0 (1 : ℂ)))) 0
    simp [P, PM, P₀M, _root_.Matrix.toLpLin_apply] at h0
  have hP1_ne : P 1 ≠ 0 := fun h ↦ by
    have h1 := congr_fun (congr_arg WithLp.ofLp
      (_root_.LinearMap.congr_fun h (EuclideanSpace.single 1 (1 : ℂ)))) 1
    simp [P, PM, P₁M, _root_.Matrix.toLpLin_apply] at h1
  have hR_ne_one : R ≠ 1 := fun h ↦ by
    have h1 := congr_fun (congr_arg WithLp.ofLp
      (_root_.LinearMap.congr_fun h (EuclideanSpace.single 0 (1 : ℂ)))) 1
    simp [R, RM, _root_.Matrix.toLpLin_apply] at h1
  exact ⟨1 / 3, 1 / 3, P, R, by norm_num, by norm_num, hP0_ne, hP1_ne, hR_ne_one, hnot_closed,
    hτ, exists_closedProjTower_close_of_approx hτ (by norm_num),
    hτ.hsNorm_comm_projTowerSupp_sq_le_mul (by omega) (by norm_num)⟩

end ApproxTowersWitness

end Papers.arxiv_2607_20135
