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

public import Papers.arxiv_2607_20135.HilbertSchmidt
public import Papers.arxiv_2607_20135.LamplighterRep

/-!
# Projection Towers and Induced Lamplighter Representations

Exact and closed projection towers on finite-dimensional complex Hilbert spaces, their induced
unitary representations $\rho_{\tau, x} : \Gamma \to U(H)$ of the lamplighter group
$\Gamma = \mathbb{Z}/2 \wr \mathbb{Z}$, orthogonal subspace compressions on $\mathrm{range}(Q)$,
the repaired identity action on $(I - P_\tau) H$ under $R(I - P_\tau) = I - P_\tau$, and a
$\mathbb{C}^2$ counterexample to the unconditional complement-identity claim in Lemma 3.3,
following Alon Dogon and Thomas Vidick, *Polynomial Hilbert-Schmidt stability of the lamplighter
group*, `arXiv:2607.20135v1`, proved under standard Lean axioms.

## Main declarations

- `projTowerSupp`, `IsProjTower`, `IsClosedProjTower`, `IsClosedProjTower.commute_projTowerSupp`:
  support projection $P_\tau = \sum_{i=0}^{j-1} P_i$, exact and closed projection towers, and
  commutation of $R$ with $P_\tau$ for closed towers.
- `projTowerOpA`, `projTowerOpT`, `closedProjTowerRep`, `subspaceCompress`,
  `closedProjTowerSubspaceRep`: unitary representation $\rho_{\tau, x} : \Gamma \to U(H)$
  associated to a closed tower and its subspace-compression representation on $\mathrm{range}(Q)$.
- `closedProjTowerRep_apply_of_mem_range_one_sub`, `exists_closedProjTower_nonIdentity_on_compl`:
  repaired identity action on $(I - P_\tau)H$ under $R(I - P_\tau) = I - P_\tau$, and genuine
  $\mathbb{C}^2$ counterexample to unconditional complement identity.

## Source correspondence

- `main_v1.tex` (`arXiv:2607.20135v1`):
  - Section 3, Definition 3.1 (`\label{def:proj-tower}`, lines 422–434): `projTowerSupp`,
    `IsProjTower`, `IsClosedProjTower`, `IsProjTower.isStarProjection_projTowerSupp`,
    `IsClosedProjTower.star_mul_apply_mul`, `IsClosedProjTower.commute_projTowerSupp`.
  - Section 3, Lemma 3.3 (`\label{lem:tower_to_rep}`, lines 438–455): `projTowerOpA`,
    `projTowerOpT`, `closedProjTowerRep`, `closedProjTowerSubspaceRep`,
    `closedProjTowerRep_mem_range_projTowerSupp`, `closedProjTowerRep_mem_range_one_sub`,
    `closedProjTowerRep_apply_of_mem_range_one_sub`,
    `exists_closedProjTower_nonIdentity_on_compl`.

## Formalization notes

- **Unconditional complement-identity claim in Lemma 3.3**: In Lemma 3.3
  (`\label{lem:tower_to_rep}`, `main_v1.tex`, lines 445 and 452),
  the text states that $\rho_{\tau, x}$ includes "the identity representation on
  $(I - P_\tau)\mathcal H$" (line 445) and "acts as the identity on the complement" (line 452).
  While $\rho_{\tau, x}(a) = A_{\tau, x}$ acts as the identity on $(I - P_\tau)\mathcal H$, the
  standing hypotheses of a closed projection tower only require $R \in U(\mathcal H)$ to cyclically
  conjugate $P_0, \dots, P_{j-1}$, which leaves $\rho_{\tau, x}(t) = R^*$ unconstrained on the
  orthogonal invariant subspace $(I - P_\tau)\mathcal H$. On $\mathbb{C}^2$ with $j = 1$,
  $P_0 = \mathrm{diag}(1, 0)$, and $R = \mathrm{diag}(1, -1)$, $(P_0; R)$ is a closed projection
  tower with nontrivial complement, yet $\rho_{\tau, x}(t)$ acts as $-1$ on $(I - P_0)\mathbb{C}^2$
  (`exists_closedProjTower_nonIdentity_on_compl`). Under the additional assumption
  $R(I - P_\tau) = I - P_\tau$ (holding in the paper's applications by Lemma 3.7, line 498),
  the identity action on $(I - P_\tau)\mathcal H$ holds
  (`closedProjTowerRep_apply_of_mem_range_one_sub`).
-/

public section

namespace Papers.arxiv_2607_20135

open scoped InnerProductSpace ComplexOrder

/-! ### 1. Exact and closed projection towers -/

section ExactTowers

/-- Support projection $P_\tau = \sum_{i=0}^{j-1} P_i$ of a projection tower. -/
def projTowerSupp {H : Type*} [AddCommMonoid H] [Module ℂ H] {j : ℕ}
    (P : Fin j → (H →ₗ[ℂ] H)) : H →ₗ[ℂ] H :=
  ∑ i : Fin j, P i

/-- Definitional unfolding of `projTowerSupp`. -/
lemma projTowerSupp_def {H : Type*} [AddCommMonoid H] [Module ℂ H] {j : ℕ}
    (P : Fin j → (H →ₗ[ℂ] H)) : projTowerSupp P = ∑ i : Fin j, P i := by rfl

/-- Pointwise evaluation of `projTowerSupp`. -/
@[simp, grind =] theorem projTowerSupp_apply {H : Type*} [AddCommMonoid H] [Module ℂ H] {j : ℕ}
    (P : Fin j → (H →ₗ[ℂ] H)) (v : H) : projTowerSupp P v = ∑ i : Fin j, P i v := by
  simp [projTowerSupp_def, _root_.LinearMap.sum_apply]

/-- The support of a height-$0$ projection tower is `0`. -/
@[simp, grind =] theorem projTowerSupp_zero {H : Type*} [AddCommMonoid H] [Module ℂ H]
    (P : Fin 0 → (H →ₗ[ℂ] H)) : projTowerSupp P = 0 := by
  simp [projTowerSupp_def]

private def cycNext {j : ℕ} (hj : 0 < j) (i : Fin j) : Fin j := ⟨(i.1 + 1) % j, Nat.mod_lt _ hj⟩

private def cycPrev {j : ℕ} (hj : 0 < j) (i : Fin j) : Fin j :=
  ⟨(i.1 + j - 1) % j, Nat.mod_lt _ hj⟩

private lemma cycNext_cycPrev {j : ℕ} (hj : 0 < j) (i : Fin j) :
    cycNext hj (cycPrev hj i) = i := by
  apply Fin.ext; dsimp [cycNext, cycPrev]
  by_cases hi : i.1 = 0
  · simp only [hi, zero_add]
    rw [Nat.mod_eq_of_lt (show j - 1 < j by omega), show j - 1 + 1 = j by omega, Nat.mod_self]
  · rw [show i.1 + j - 1 = j + (i.1 - 1) by omega, Nat.add_mod_left,
      Nat.mod_eq_of_lt (show i.1 - 1 < j by omega), show i.1 - 1 + 1 = i.1 by omega,
      Nat.mod_eq_of_lt i.isLt]

private lemma cycPrev_cycNext {j : ℕ} (hj : 0 < j) (i : Fin j) :
    cycPrev hj (cycNext hj i) = i := by
  apply Fin.ext; dsimp [cycNext, cycPrev]
  by_cases hi : i.1 + 1 = j
  · rw [hi, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (show j - 1 < j by omega)]; omega
  · rw [Nat.mod_eq_of_lt (show i.1 + 1 < j by omega), show i.1 + 1 + j - 1 = j + i.1 by omega,
      Nat.add_mod_left, Nat.mod_eq_of_lt i.isLt]

private lemma cycNext_bijective {j : ℕ} (hj : 0 < j) : Function.Bijective (cycNext hj) :=
  ⟨fun _ _ h ↦ by simpa [cycPrev_cycNext] using congr_arg (cycPrev hj) h,
   fun i ↦ ⟨cycPrev hj i, cycNext_cycPrev hj i⟩⟩

private lemma isStarProjection_one_sub {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] {P : H →ₗ[ℂ] H} (hP : IsStarProjection P) :
    IsStarProjection (1 - P) := by
  rw [isStarProjection_iff, IsIdempotentElem, sub_mul, one_mul, mul_sub, mul_one,
    hP.isIdempotentElem.eq]
  exact ⟨by abel, by rw [IsSelfAdjoint, star_sub, star_one, hP.isSelfAdjoint.star_eq]⟩

private lemma isStarProjection_star_mul_mul {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] {U P : H →ₗ[ℂ] H}
    (hU : U ∈ unitary (H →ₗ[ℂ] H)) (hP : IsStarProjection P) :
    IsStarProjection (star U * P * U) := by
  rw [isStarProjection_iff, IsIdempotentElem, IsSelfAdjoint]
  refine ⟨?_, by rw [star_mul, star_mul, star_star, hP.isSelfAdjoint.star_eq, mul_assoc]⟩
  calc (star U * P * U) * (star U * P * U)
      = star U * P * (U * star U) * P * U := by simp only [mul_assoc]
    _ = star U * (P * P) * U := by
        rw [Unitary.mul_star_self_of_mem hU, mul_one]; simp only [mul_assoc]
    _ = star U * P * U := by rw [hP.isIdempotentElem.eq]

private lemma star_pow_mul_pow {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] {R : H →ₗ[ℂ] H} (hR : R ∈ unitary (H →ₗ[ℂ] H)) (n : ℕ) :
    (star R) ^ n * R ^ n = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc (star R) ^ (n + 1) * R ^ (n + 1)
        = (star R) ^ n * (star R * R) * R ^ n := by rw [pow_succ, pow_succ']; simp only [mul_assoc]
      _ = (star R) ^ n * R ^ n := by rw [Unitary.star_mul_self_of_mem hR, mul_one]
      _ = 1 := ih

private lemma pow_mul_star_pow {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] {R : H →ₗ[ℂ] H} (hR : R ∈ unitary (H →ₗ[ℂ] H)) (n : ℕ) :
    R ^ n * (star R) ^ n = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc R ^ (n + 1) * (star R) ^ (n + 1)
        = R ^ n * (R * star R) * (star R) ^ n := by rw [pow_succ, pow_succ']; simp only [mul_assoc]
      _ = R ^ n * (star R) ^ n := by rw [Unitary.mul_star_self_of_mem hR, mul_one]
      _ = 1 := ih

private lemma commute_star_of_mem_unitary {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] {U Q : H →ₗ[ℂ] H}
    (hU : U ∈ unitary (H →ₗ[ℂ] H)) (hUQ : Commute U Q) : Commute (star U) Q := by
  rw [commute_iff_eq]
  calc star U * Q = star U * Q * (U * star U) := by rw [Unitary.mul_star_self_of_mem hU, mul_one]
    _ = star U * (Q * U) * star U := by simp only [mul_assoc]
    _ = star U * (U * Q) * star U := by rw [← hUQ.eq]
    _ = (star U * U) * Q * star U := by simp only [mul_assoc]
    _ = Q * star U := by rw [Unitary.star_mul_self_of_mem hU, one_mul]

private lemma subtype_comp_adjoint_eq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] {Q : H →ₗ[ℂ] H} (hQ : IsStarProjection Q) :
    (_root_.LinearMap.range Q).subtypeₗᵢ.toLinearMap ∘ₗ
      (_root_.LinearMap.range Q).subtypeₗᵢ.toLinearMap.adjoint = Q := by
  have := FiniteDimensional.completeSpace ℂ H
  let F : Submodule ℂ H := _root_.LinearMap.range Q
  let ιF : F →ₗ[ℂ] H := F.subtypeₗᵢ.toLinearMap
  have hπF_ιF : ∀ z : F, ιF.adjoint (ιF z) = z :=
    fun z ↦ _root_.LinearMap.congr_fun F.subtypeₗᵢ.adjoint_comp_self' z
  have hproj : IsStarProjection (ιF ∘ₗ ιF.adjoint) := by
    rw [isStarProjection_iff]
    exact ⟨by ext x; simp [Module.End.mul_eq_comp, hπF_ιF],
      by rw [IsSelfAdjoint, _root_.LinearMap.star_eq_adjoint, _root_.LinearMap.adjoint_comp,
        _root_.LinearMap.adjoint_adjoint]⟩
  exact _root_.LinearMap.IsStarProjection.ext hproj hQ
    (by rw [_root_.LinearMap.range_self_comp_adjoint]; exact F.range_subtype)

private lemma proj_mul_supp_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] {j : ℕ} {P : Fin j → (H →ₗ[ℂ] H)}
    (hP : ∀ i : Fin j, IsStarProjection (P i))
    (horth : Pairwise fun i₁ i₂ : Fin j ↦ P i₁ * P i₂ = 0) (i : Fin j) :
    P i * projTowerSupp P = P i := by
  rw [projTowerSupp_def, Finset.mul_sum, Finset.sum_eq_single i]
  · exact (hP i).isIdempotentElem.eq
  · intro k _ hki; exact horth hki.symm
  · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma supp_mul_proj_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] {j : ℕ} {P : Fin j → (H →ₗ[ℂ] H)}
    (hP : ∀ i : Fin j, IsStarProjection (P i))
    (horth : Pairwise fun i₁ i₂ : Fin j ↦ P i₁ * P i₂ = 0) (i : Fin j) :
    projTowerSupp P * P i = P i := by
  rw [projTowerSupp_def, Finset.sum_mul, Finset.sum_eq_single i]
  · exact (hP i).isIdempotentElem.eq
  · intro k _ hki; exact horth hki
  · intro hi; exact absurd (Finset.mem_univ i) hi

section TowerDefs

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

/-- A tuple $(P_0, \dots, P_{j-1}; R)$ is a *projection tower of height $j$ on $H$* if
$P_0, \dots, P_{j-1}$ are pairwise orthogonal self-adjoint projections, $R \in U(H)$ is unitary,
and $R^* P_i R = P_{i+1}$ for all $0 \le i < j - 1$. -/
def IsProjTower {j : ℕ} (P : Fin j → (H →ₗ[ℂ] H)) (R : H →ₗ[ℂ] H) : Prop :=
  (∀ i : Fin j, IsStarProjection (P i)) ∧
    (Pairwise fun i₁ i₂ : Fin j ↦ P i₁ * P i₂ = 0) ∧
    R ∈ unitary (H →ₗ[ℂ] H) ∧
    (∀ (i : ℕ) (hi : i + 1 < j), star R * P ⟨i, by omega⟩ * R = P ⟨i + 1, hi⟩)

/-- Definitional unfolding of `IsProjTower`. -/
lemma isProjTower_def {j : ℕ} (P : Fin j → (H →ₗ[ℂ] H)) (R : H →ₗ[ℂ] H) :
    IsProjTower P R =
      ((∀ i : Fin j, IsStarProjection (P i)) ∧
        (Pairwise fun i₁ i₂ : Fin j ↦ P i₁ * P i₂ = 0) ∧
        R ∈ unitary (H →ₗ[ℂ] H) ∧
        (∀ (i : ℕ) (hi : i + 1 < j), star R * P ⟨i, by omega⟩ * R = P ⟨i + 1, hi⟩)) := by
  rfl

/-- Characterization of `IsProjTower`. -/
@[simp, grind =] theorem isProjTower_iff {j : ℕ} {P : Fin j → (H →ₗ[ℂ] H)} {R : H →ₗ[ℂ] H} :
    IsProjTower P R ↔
      (∀ i : Fin j, IsStarProjection (P i)) ∧
      (Pairwise fun i₁ i₂ : Fin j ↦ P i₁ * P i₂ = 0) ∧
      R ∈ unitary (H →ₗ[ℂ] H) ∧
      (∀ (i : ℕ) (hi : i + 1 < j), star R * P ⟨i, by omega⟩ * R = P ⟨i + 1, hi⟩) :=
  Iff.rfl

/-- Each level $P_i$ of a projection tower is a self-adjoint projection. -/
theorem IsProjTower.isStarProjection {j : ℕ} {P : Fin j → (H →ₗ[ℂ] H)} {R : H →ₗ[ℂ] H}
    (hτ : IsProjTower P R) (i : Fin j) : IsStarProjection (P i) := hτ.1 i

/-- Distinct levels of a projection tower are pairwise orthogonal. -/
theorem IsProjTower.pairwise_mul {j : ℕ} {P : Fin j → (H →ₗ[ℂ] H)} {R : H →ₗ[ℂ] H}
    (hτ : IsProjTower P R) {i₁ i₂ : Fin j} (hne : i₁ ≠ i₂) : P i₁ * P i₂ = 0 := hτ.2.1 hne

/-- The step operator $R$ of a projection tower is unitary. -/
theorem IsProjTower.mem_unitary {j : ℕ} {P : Fin j → (H →ₗ[ℂ] H)} {R : H →ₗ[ℂ] H}
    (hτ : IsProjTower P R) : R ∈ unitary (H →ₗ[ℂ] H) := hτ.2.2.1

/-- Step conjugation $R^* P_i R = P_{i+1}$ for $i + 1 < j$ in a projection tower. -/
theorem IsProjTower.star_mul_apply_mul_succ {j : ℕ} {P : Fin j → (H →ₗ[ℂ] H)} {R : H →ₗ[ℂ] H}
    (hτ : IsProjTower P R) (i : ℕ) (hi : i + 1 < j) :
    star R * P ⟨i, by omega⟩ * R = P ⟨i + 1, hi⟩ := hτ.2.2.2 i hi

/-- The support $P_\tau = \sum_{i=0}^{j-1} P_i$ of a projection tower is a self-adjoint
projection. -/
theorem IsProjTower.isStarProjection_projTowerSupp {j : ℕ} {P : Fin j → (H →ₗ[ℂ] H)}
    {R : H →ₗ[ℂ] H} (hτ : IsProjTower P R) : IsStarProjection (projTowerSupp P) := by
  rw [projTowerSupp_def]
  exact LinearMap.isStarProjection_sum Finset.univ (fun i _ ↦ hτ.isStarProjection i)
    (fun _ _ _ _ hne ↦ hτ.pairwise_mul hne)

/-- A projection tower $(P_0, \dots, P_{j-1}; R)$ is *closed* if additionally
$R^* P_{j-1} R = P_0$ when $j > 0$. -/
def IsClosedProjTower {j : ℕ} (P : Fin j → (H →ₗ[ℂ] H)) (R : H →ₗ[ℂ] H) : Prop :=
  IsProjTower P R ∧ ∀ hj : 0 < j, star R * P ⟨j - 1, Nat.sub_lt hj Nat.one_pos⟩ * R = P ⟨0, hj⟩

/-- Definitional unfolding of `IsClosedProjTower`. -/
lemma isClosedProjTower_def {j : ℕ} (P : Fin j → (H →ₗ[ℂ] H)) (R : H →ₗ[ℂ] H) :
    IsClosedProjTower P R =
      (IsProjTower P R ∧
        ∀ hj : 0 < j, star R * P ⟨j - 1, Nat.sub_lt hj Nat.one_pos⟩ * R = P ⟨0, hj⟩) := by
  rfl

/-- Characterization of `IsClosedProjTower`. -/
@[simp, grind =] theorem isClosedProjTower_iff {j : ℕ} {P : Fin j → (H →ₗ[ℂ] H)} {R : H →ₗ[ℂ] H} :
    IsClosedProjTower P R ↔
      IsProjTower P R ∧
        ∀ hj : 0 < j, star R * P ⟨j - 1, Nat.sub_lt hj Nat.one_pos⟩ * R = P ⟨0, hj⟩ :=
  Iff.rfl

/-- Underlying `IsProjTower` of a closed projection tower. -/
theorem IsClosedProjTower.isProjTower {j : ℕ} {P : Fin j → (H →ₗ[ℂ] H)} {R : H →ₗ[ℂ] H}
    (hτ : IsClosedProjTower P R) : IsProjTower P R := hτ.1

/-- Cyclic wrap-around relation $R^* P_{j-1} R = P_0$ for a closed projection tower with $j > 0$. -/
theorem IsClosedProjTower.star_mul_last_mul {j : ℕ} {P : Fin j → (H →ₗ[ℂ] H)} {R : H →ₗ[ℂ] H}
    (hτ : IsClosedProjTower P R) (hj : 0 < j) :
    star R * P ⟨j - 1, Nat.sub_lt hj Nat.one_pos⟩ * R = P ⟨0, hj⟩ := hτ.2 hj

/-- Cyclic shift identity $R^* P_i R = P_{(i+1) \bmod j}$ for every level $i$ of a closed
projection tower with $j > 0$. -/
theorem IsClosedProjTower.star_mul_apply_mul {j : ℕ} {P : Fin j → (H →ₗ[ℂ] H)} {R : H →ₗ[ℂ] H}
    (hτ : IsClosedProjTower P R) (hj : 0 < j) (i : Fin j) :
    star R * P i * R = P ⟨(i.1 + 1) % j, Nat.mod_lt _ hj⟩ := by
  have hi_lt := i.isLt
  by_cases hi : i.1 + 1 < j
  · have hmod : (⟨(i.1 + 1) % j, Nat.mod_lt _ hj⟩ : Fin j) = ⟨i.1 + 1, hi⟩ :=
      Fin.ext (Nat.mod_eq_of_lt hi)
    rw [hmod]; exact hτ.isProjTower.star_mul_apply_mul_succ i.1 hi
  · have hlast : i = ⟨j - 1, Nat.sub_lt hj Nat.one_pos⟩ := by apply Fin.ext; dsimp; omega
    have hzero : (⟨(i.1 + 1) % j, Nat.mod_lt _ hj⟩ : Fin j) = ⟨0, hj⟩ :=
      Fin.ext (by dsimp; rw [show i.1 + 1 = j by omega, Nat.mod_self])
    rw [hzero, hlast]; exact hτ.star_mul_last_mul hj

/-- Iterated cyclic conjugation $(R^*)^n P_i R^n = P_{(i+n) \bmod j}$ for a closed projection
tower with $j > 0$. -/
theorem IsClosedProjTower.star_pow_mul_apply_mul_pow {j : ℕ} {P : Fin j → (H →ₗ[ℂ] H)}
    {R : H →ₗ[ℂ] H} (hτ : IsClosedProjTower P R) (hj : 0 < j) (i : Fin j) (n : ℕ) :
    (star R) ^ n * P i * R ^ n = P ⟨(i.1 + n) % j, Nat.mod_lt _ hj⟩ := by
  induction n with
  | zero => simp [Nat.mod_eq_of_lt i.2]
  | succ n ih =>
    have hpow : (star R) ^ (n + 1) * P i * R ^ (n + 1) =
        star R * ((star R) ^ n * P i * R ^ n) * R := by
      rw [pow_succ', pow_succ]; simp only [mul_assoc]
    rw [hpow, ih, hτ.star_mul_apply_mul hj]
    congr 1; apply Fin.ext; dsimp
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc]

/-- Support invariance $R^* P_\tau R = P_\tau$ for a closed projection tower. -/
theorem IsClosedProjTower.star_mul_projTowerSupp_mul {j : ℕ} {P : Fin j → (H →ₗ[ℂ] H)}
    {R : H →ₗ[ℂ] H} (hτ : IsClosedProjTower P R) :
    star R * projTowerSupp P * R = projTowerSupp P := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp
  · rw [projTowerSupp_def, Finset.mul_sum, Finset.sum_mul]
    simp_rw [hτ.star_mul_apply_mul hj]
    exact Fintype.sum_bijective (cycNext hj) (cycNext_bijective hj) _ _ fun _ ↦ rfl

/-- In a closed projection tower, $R$ commutes with the support projection $P_\tau$. -/
theorem IsClosedProjTower.commute_projTowerSupp {j : ℕ} {P : Fin j → (H →ₗ[ℂ] H)}
    {R : H →ₗ[ℂ] H} (hτ : IsClosedProjTower P R) : Commute R (projTowerSupp P) := by
  rw [commute_iff_eq]
  calc R * projTowerSupp P = R * (star R * projTowerSupp P * R) := by
        rw [hτ.star_mul_projTowerSupp_mul]
    _ = (R * star R) * projTowerSupp P * R := by simp only [mul_assoc]
    _ = projTowerSupp P * R := by
        rw [Unitary.mul_star_self_of_mem hτ.isProjTower.mem_unitary, one_mul]

/-- In a closed projection tower, $R^*$ commutes with the support projection $P_\tau$. -/
theorem IsClosedProjTower.commute_star_projTowerSupp {j : ℕ} {P : Fin j → (H →ₗ[ℂ] H)}
    {R : H →ₗ[ℂ] H} (hτ : IsClosedProjTower P R) : Commute (star R) (projTowerSupp P) :=
  commute_star_of_mem_unitary hτ.isProjTower.mem_unitary hτ.commute_projTowerSupp

end TowerDefs

end ExactTowers

/-! ### 2. Unitary lamplighter representations from closed projection towers -/

section TowerRepresentations

/-- Lamp-flip operator
$A_{\tau, x} = \sum_{i=0}^{j-1} (-1)^{x_i} P_i + (I - P_\tau)$ associated to a projection family
`P` and pattern `x : Fin j → Bool`. -/
def projTowerOpA {H : Type*} [AddCommGroup H] [Module ℂ H] {j : ℕ}
    (P : Fin j → (H →ₗ[ℂ] H)) (x : Fin j → Bool) : H →ₗ[ℂ] H :=
  (∑ i : Fin j, (if x i then (-1 : ℂ) else 1) • P i) + (1 - projTowerSupp P)

/-- Definitional unfolding of `projTowerOpA`. -/
lemma projTowerOpA_def {H : Type*} [AddCommGroup H] [Module ℂ H] {j : ℕ}
    (P : Fin j → (H →ₗ[ℂ] H)) (x : Fin j → Bool) :
    projTowerOpA P x =
      (∑ i : Fin j, (if x i then (-1 : ℂ) else 1) • P i) + (1 - projTowerSupp P) := by rfl

/-- Pointwise evaluation of `projTowerOpA`. -/
@[simp, grind =] theorem projTowerOpA_apply {H : Type*} [AddCommGroup H] [Module ℂ H] {j : ℕ}
    (P : Fin j → (H →ₗ[ℂ] H)) (x : Fin j → Bool) (v : H) :
    projTowerOpA P x v =
      (∑ i : Fin j, (if x i then (-1 : ℂ) else 1) • P i v) + (v - projTowerSupp P v) := by
  rw [projTowerOpA_def, _root_.LinearMap.add_apply, _root_.LinearMap.sub_apply,
    one_apply_eq_self, _root_.LinearMap.sum_apply]; rfl

/-- For a height-$0$ tower, `projTowerOpA` equals the identity `1`. -/
@[simp] theorem projTowerOpA_zero {H : Type*} [AddCommGroup H] [Module ℂ H]
    (P : Fin 0 → (H →ₗ[ℂ] H)) (x : Fin 0 → Bool) : projTowerOpA P x = 1 := by
  simp [projTowerOpA_def]

/-- Shift operator $T_\tau = R^*$ associated to a projection tower. -/
noncomputable def projTowerOpT {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] (R : H →ₗ[ℂ] H) : H →ₗ[ℂ] H := star R

/-- Definitional unfolding of `projTowerOpT`. -/
lemma projTowerOpT_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] (R : H →ₗ[ℂ] H) : projTowerOpT R = star R := by rfl

/-- Pointwise evaluation of `projTowerOpT`. -/
@[simp, grind =] theorem projTowerOpT_apply {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] (R : H →ₗ[ℂ] H) (v : H) :
    projTowerOpT R v = star R v := by rw [projTowerOpT_def]

section TowerRepCore

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

private lemma projTowerLinearComb_mul {j : ℕ} {P : Fin j → (H →ₗ[ℂ] H)}
    (hP : ∀ i : Fin j, IsStarProjection (P i))
    (horth : Pairwise fun i₁ i₂ : Fin j ↦ P i₁ * P i₂ = 0) (a b : Fin j → ℂ) (ca cb : ℂ) :
    ((∑ i : Fin j, a i • P i) + ca • (1 - projTowerSupp P)) *
        ((∑ i : Fin j, b i • P i) + cb • (1 - projTowerSupp P)) =
      (∑ i : Fin j, (a i * b i) • P i) + (ca * cb) • (1 - projTowerSupp P) := by
  have hP_supp : IsStarProjection (projTowerSupp P) := by
    rw [projTowerSupp_def]
    exact LinearMap.isStarProjection_sum Finset.univ (fun i _ ↦ hP i)
      (fun _ _ _ _ hne ↦ horth hne)
  have h1P := isStarProjection_one_sub hP_supp
  have hP_compl : ∀ i : Fin j, P i * (1 - projTowerSupp P) = 0 := fun i ↦ by
    rw [mul_sub, mul_one, proj_mul_supp_eq hP horth i, sub_self]
  have hcompl_P : ∀ i : Fin j, (1 - projTowerSupp P) * P i = 0 := fun i ↦ by
    rw [sub_mul, one_mul, supp_mul_proj_eq hP horth i, sub_self]
  rw [add_mul, mul_add, mul_add, Finset.sum_mul]
  have h1 : (∑ i : Fin j, a i • P i * ∑ k : Fin j, b k • P k) =
      ∑ i : Fin j, (a i * b i) • P i := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_eq_single i]
    · rw [smul_mul_smul_comm, (hP i).isIdempotentElem.eq]
    · intro k _ hki; rw [smul_mul_smul_comm, horth hki.symm, smul_zero]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have h2 : (∑ i : Fin j, a i • P i) * (cb • (1 - projTowerSupp P)) = 0 := by
    rw [Finset.sum_mul]
    exact Finset.sum_eq_zero fun i _ ↦ by rw [smul_mul_smul_comm, hP_compl i, smul_zero]
  have h3 : (ca • (1 - projTowerSupp P)) * (∑ i : Fin j, b i • P i) = 0 := by
    rw [Finset.mul_sum]
    exact Finset.sum_eq_zero fun i _ ↦ by rw [smul_mul_smul_comm, hcompl_P i, smul_zero]
  have h4 : (ca • (1 - projTowerSupp P)) * (cb • (1 - projTowerSupp P)) =
      (ca * cb) • (1 - projTowerSupp P) := by
    rw [smul_mul_smul_comm, h1P.isIdempotentElem.eq]
  rw [h1, h2, h3, h4, add_zero, zero_add]

/-- `projTowerOpA P x` is self-adjoint whenever `P` is a family of self-adjoint projections. -/
theorem isSelfAdjoint_projTowerOpA {j : ℕ} {P : Fin j → (H →ₗ[ℂ] H)}
    (hP : ∀ i : Fin j, IsStarProjection (P i))
    (horth : Pairwise fun i₁ i₂ : Fin j ↦ P i₁ * P i₂ = 0) (x : Fin j → Bool) :
    IsSelfAdjoint (projTowerOpA P x) := by
  have hP_supp : IsStarProjection (projTowerSupp P) := by
    rw [projTowerSupp_def]
    exact LinearMap.isStarProjection_sum Finset.univ (fun i _ ↦ hP i)
      (fun _ _ _ _ hne ↦ horth hne)
  rw [IsSelfAdjoint, projTowerOpA_def, star_add, star_sum, star_sub, star_one,
    hP_supp.isSelfAdjoint.star_eq]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [star_smul, (hP i).isSelfAdjoint.star_eq]
  split_ifs <;> simp

/-- `projTowerOpA P x * projTowerOpA P x = 1` for pairwise orthogonal self-adjoint projections. -/
theorem projTowerOpA_mul_self {j : ℕ} {P : Fin j → (H →ₗ[ℂ] H)}
    (hP : ∀ i : Fin j, IsStarProjection (P i))
    (horth : Pairwise fun i₁ i₂ : Fin j ↦ P i₁ * P i₂ = 0) (x : Fin j → Bool) :
    projTowerOpA P x * projTowerOpA P x = 1 := by
  have heq := projTowerLinearComb_mul hP horth
    (fun i ↦ if x i then (-1 : ℂ) else 1) (fun i ↦ if x i then (-1 : ℂ) else 1) 1 1
  simp only [one_smul, one_mul] at heq
  rw [projTowerOpA_def, heq]
  have hsum : (∑ i : Fin j,
      ((if x i then (-1 : ℂ) else 1) * (if x i then (-1 : ℂ) else 1)) • P i) =
      projTowerSupp P := by
    rw [projTowerSupp_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; cases x i <;> simp
  rw [hsum, add_sub_cancel]

/-- `projTowerOpA P x ^ 2 = 1` for pairwise orthogonal self-adjoint projections. -/
@[simp] theorem projTowerOpA_sq {j : ℕ} {P : Fin j → (H →ₗ[ℂ] H)}
    (hP : ∀ i : Fin j, IsStarProjection (P i))
    (horth : Pairwise fun i₁ i₂ : Fin j ↦ P i₁ * P i₂ = 0) (x : Fin j → Bool) :
    projTowerOpA P x ^ 2 = 1 := by
  rw [sq, projTowerOpA_mul_self hP horth x]

/-- `projTowerOpA P x` is unitary for pairwise orthogonal self-adjoint projections. -/
theorem projTowerOpA_mem_unitary {j : ℕ} {P : Fin j → (H →ₗ[ℂ] H)}
    (hP : ∀ i : Fin j, IsStarProjection (P i))
    (horth : Pairwise fun i₁ i₂ : Fin j ↦ P i₁ * P i₂ = 0) (x : Fin j → Bool) :
    projTowerOpA P x ∈ unitary (H →ₗ[ℂ] H) := by
  rw [Unitary.mem_iff, (isSelfAdjoint_projTowerOpA hP horth x).star_eq,
    projTowerOpA_mul_self hP horth x]
  exact ⟨rfl, rfl⟩

/-- `projTowerOpT R` is unitary in a closed projection tower. -/
theorem IsClosedProjTower.projTowerOpT_mem_unitary {j : ℕ} {P : Fin j → (H →ₗ[ℂ] H)}
    {R : H →ₗ[ℂ] H} (hτ : IsClosedProjTower P R) : projTowerOpT R ∈ unitary (H →ₗ[ℂ] H) :=
  Unitary.star_mem hτ.isProjTower.mem_unitary

/-- For a closed projection tower, `projTowerOpA P x` commutes with all natural-number
`projTowerOpT R`-conjugates of itself. -/
theorem IsClosedProjTower.commute_projTowerOpA_conj_pow {j : ℕ} {P : Fin j → (H →ₗ[ℂ] H)}
    {R : H →ₗ[ℂ] H} (hτ : IsClosedProjTower P R) (x : Fin j → Bool) (n : ℕ) :
    Commute (projTowerOpA P x) ((projTowerOpT R) ^ n * projTowerOpA P x * R ^ n) := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp [projTowerOpA_zero, Commute.one_left]
  · have hconj_supp : (star R) ^ n * (1 - projTowerSupp P) * R ^ n = 1 - projTowerSupp P := by
      have hcomm : Commute ((star R) ^ n) (1 - projTowerSupp P) :=
        (Commute.one_right _).sub_right ((hτ.commute_star_projTowerSupp).pow_left n)
      rw [hcomm.eq, mul_assoc, star_pow_mul_pow hτ.isProjTower.mem_unitary n, mul_one]
    have hconjA : (projTowerOpT R) ^ n * projTowerOpA P x * R ^ n =
        (∑ k : Fin j, (if x ((cycPrev hj)^[n] k) then (-1 : ℂ) else 1) • P k) +
          (1 - projTowerSupp P) := by
      rw [projTowerOpT_def, projTowerOpA_def, mul_add, add_mul, Finset.mul_sum, Finset.sum_mul,
        hconj_supp]
      congr 1
      have hterm : ∀ i : Fin j, (star R) ^ n * ((if x i then (-1 : ℂ) else 1) • P i) * R ^ n =
          (if x i then (-1 : ℂ) else 1) • P (((cycNext hj)^[n]) i) := fun i ↦ by
        rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
        congr 1; clear hconj_supp
        induction n generalizing i with
        | zero => simp
        | succ m ihm =>
          calc (star R) ^ (m + 1) * P i * R ^ (m + 1)
              = star R * ((star R) ^ m * P i * R ^ m) * R := by
                rw [pow_succ', pow_succ]; simp only [mul_assoc]
            _ = star R * P (((cycNext hj)^[m]) i) * R := by rw [ihm]
            _ = P (((cycNext hj)^[m + 1]) i) := by
                rw [Function.iterate_succ_apply']; exact hτ.star_mul_apply_mul hj _
      simp_rw [hterm]
      have hinvL : Function.LeftInverse ((cycPrev hj)^[n]) ((cycNext hj)^[n]) :=
        Function.LeftInverse.iterate (cycPrev_cycNext hj) n
      have hinvR : Function.RightInverse ((cycPrev hj)^[n]) ((cycNext hj)^[n]) :=
        Function.RightInverse.iterate (cycNext_cycPrev hj) n
      exact Fintype.sum_bijective ((cycNext hj)^[n])
        ⟨hinvL.injective, hinvR.surjective⟩ _ _ fun i ↦ by rw [hinvL i]
    rw [hconjA, projTowerOpA_def, commute_iff_eq]
    have hl := projTowerLinearComb_mul hτ.isProjTower.isStarProjection
      (fun _ _ h ↦ hτ.isProjTower.pairwise_mul h) (fun i ↦ if x i then (-1 : ℂ) else 1)
      (fun i ↦ if x ((cycPrev hj)^[n] i) then (-1 : ℂ) else 1) 1 1
    have hr := projTowerLinearComb_mul hτ.isProjTower.isStarProjection
      (fun _ _ h ↦ hτ.isProjTower.pairwise_mul h)
      (fun i ↦ if x ((cycPrev hj)^[n] i) then (-1 : ℂ) else 1)
      (fun i ↦ if x i then (-1 : ℂ) else 1) 1 1
    simp only [one_smul] at hl hr
    rw [hl, hr]; congr 1; exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_comm]

/-- Unitary representation $\rho_{\tau, x} : \Gamma \to U(H)$ induced by a closed projection
tower $(P_0, \dots, P_{j-1}; R)$ and sign pattern $x \in \{0, 1\}^j$, sending $a$ to
$A_{\tau, x}$ and $t$ to $R^*$. -/
noncomputable def closedProjTowerRep {j : ℕ} {P : Fin j → (H →ₗ[ℂ] H)} {R : H →ₗ[ℂ] H}
    (hτ : IsClosedProjTower P R) (x : Fin j → Bool) :
    SimpleGraph.LamplighterGroup →* unitary (H →ₗ[ℂ] H) :=
  let uA : unitary (H →ₗ[ℂ] H) :=
    ⟨projTowerOpA P x, projTowerOpA_mem_unitary hτ.isProjTower.isStarProjection
      (fun _ _ h ↦ hτ.isProjTower.pairwise_mul h) x⟩
  let uT : unitary (H →ₗ[ℂ] H) := ⟨projTowerOpT R, hτ.projTowerOpT_mem_unitary⟩
  have huA_sq : uA ^ 2 = 1 :=
    Subtype.ext (projTowerOpA_sq hτ.isProjTower.isStarProjection
      (fun _ _ h ↦ hτ.isProjTower.pairwise_mul h) x)
  have hu_comm : ∀ n : ℕ, Commute uA (uT ^ n * uA * (uT ^ n)⁻¹) := fun n ↦ by
    rw [commute_iff_eq]; apply Subtype.ext
    change projTowerOpA P x *
        ((projTowerOpT R) ^ n * projTowerOpA P x * star ((projTowerOpT R) ^ n)) =
      ((projTowerOpT R) ^ n * projTowerOpA P x * star ((projTowerOpT R) ^ n)) *
        projTowerOpA P x
    have hstar : star ((projTowerOpT R) ^ n) = R ^ n := by
      rw [projTowerOpT_def, star_pow, star_star]
    rw [hstar]
    exact (hτ.commute_projTowerOpA_conj_pow x n).eq
  lampLiftOfNat uA uT huA_sq hu_comm

/-- Definitional unfolding of `closedProjTowerRep`. -/
lemma closedProjTowerRep_def {j : ℕ} {P : Fin j → (H →ₗ[ℂ] H)} {R : H →ₗ[ℂ] H}
    (hτ : IsClosedProjTower P R) (x : Fin j → Bool) :
    closedProjTowerRep hτ x =
      lampLiftOfNat
        ⟨projTowerOpA P x, projTowerOpA_mem_unitary hτ.isProjTower.isStarProjection
          (fun _ _ h ↦ hτ.isProjTower.pairwise_mul h) x⟩
        ⟨projTowerOpT R, hτ.projTowerOpT_mem_unitary⟩
        (Subtype.ext (projTowerOpA_sq hτ.isProjTower.isStarProjection
          (fun _ _ h ↦ hτ.isProjTower.pairwise_mul h) x))
        (fun n ↦ by
          rw [commute_iff_eq]; apply Subtype.ext
          change projTowerOpA P x *
              ((projTowerOpT R) ^ n * projTowerOpA P x * star ((projTowerOpT R) ^ n)) =
            ((projTowerOpT R) ^ n * projTowerOpA P x * star ((projTowerOpT R) ^ n)) *
              projTowerOpA P x
          have hstar : star ((projTowerOpT R) ^ n) = R ^ n := by
            rw [projTowerOpT_def, star_pow, star_star]
          rw [hstar]
          exact (hτ.commute_projTowerOpA_conj_pow x n).eq) := by rfl

/-- Evaluation of `closedProjTowerRep` at `lampGenA`. -/
@[simp] theorem coe_closedProjTowerRep_lampGenA {j : ℕ} {P : Fin j → (H →ₗ[ℂ] H)}
    {R : H →ₗ[ℂ] H} (hτ : IsClosedProjTower P R) (x : Fin j → Bool) :
    (closedProjTowerRep hτ x lampGenA : H →ₗ[ℂ] H) = projTowerOpA P x := by
  rw [closedProjTowerRep_def, lampLiftOfNat_lampGenA]

/-- Evaluation of `closedProjTowerRep` at `lampGenT`. -/
@[simp] theorem coe_closedProjTowerRep_lampGenT {j : ℕ} {P : Fin j → (H →ₗ[ℂ] H)}
    {R : H →ₗ[ℂ] H} (hτ : IsClosedProjTower P R) (x : Fin j → Bool) :
    (closedProjTowerRep hτ x lampGenT : H →ₗ[ℂ] H) = projTowerOpT R := by
  rw [closedProjTowerRep_def, lampLiftOfNat_lampGenT]

/-- Evaluation of `closedProjTowerRep` at `lampGenT⁻¹`. -/
theorem coe_closedProjTowerRep_lampGenT_inv {j : ℕ} {P : Fin j → (H →ₗ[ℂ] H)}
    {R : H →ₗ[ℂ] H} (hτ : IsClosedProjTower P R) (x : Fin j → Bool) :
    (closedProjTowerRep hτ x lampGenT⁻¹ : H →ₗ[ℂ] H) = R := by
  rw [map_inv]
  change star (closedProjTowerRep hτ x lampGenT : H →ₗ[ℂ] H) = R
  rw [coe_closedProjTowerRep_lampGenT, projTowerOpT_def, star_star]

/-- If `Q` is a self-adjoint projection commuting with both `projTowerOpA P x` and `R`, then
`(closedProjTowerRep hτ x g : H →ₗ[ℂ] H)` commutes with `Q` for every group element `g`. -/
theorem commute_closedProjTowerRep_of_commute {j : ℕ} {P : Fin j → (H →ₗ[ℂ] H)}
    {R Q : H →ₗ[ℂ] H} (hτ : IsClosedProjTower P R) (x : Fin j → Bool)
    (hAQ : Commute (projTowerOpA P x) Q) (hRQ : Commute R Q)
    (g : SimpleGraph.LamplighterGroup) :
    Commute (closedProjTowerRep hτ x g : H →ₗ[ℂ] H) Q := by
  let K : Subgroup SimpleGraph.LamplighterGroup :=
    { carrier := {g | Commute (closedProjTowerRep hτ x g : H →ₗ[ℂ] H) Q}
      mul_mem' := fun ha hb ↦ by
        change Commute (closedProjTowerRep hτ x (_ * _) : H →ₗ[ℂ] H) Q
        rw [map_mul, Submonoid.coe_mul]; exact ha.mul_left hb
      one_mem' := by simp [Commute.one_left]
      inv_mem' := fun {g} hg ↦ by
        change Commute (closedProjTowerRep hτ x g⁻¹ : H →ₗ[ℂ] H) Q
        rw [map_inv]
        exact commute_star_of_mem_unitary (closedProjTowerRep hτ x g).2 hg }
  have htop : (⊤ : Subgroup SimpleGraph.LamplighterGroup) ≤ K := by
    rw [← closure_lampStdGen, Subgroup.closure_le]
    intro s hs; rcases mem_lampStdGen_iff.mp hs with rfl | rfl
    · simpa [K] using hAQ
    · simpa [K, projTowerOpT_def] using
        commute_star_of_mem_unitary hτ.isProjTower.mem_unitary hRQ
  exact htop (Subgroup.mem_top g)

/-- In a closed projection tower, `(closedProjTowerRep hτ x g : H →ₗ[ℂ] H)` commutes with
`projTowerSupp P` for every group element `g`. -/
theorem commute_closedProjTowerRep_projTowerSupp {j : ℕ} {P : Fin j → (H →ₗ[ℂ] H)}
    {R : H →ₗ[ℂ] H} (hτ : IsClosedProjTower P R) (x : Fin j → Bool)
    (g : SimpleGraph.LamplighterGroup) :
    Commute (closedProjTowerRep hτ x g : H →ₗ[ℂ] H) (projTowerSupp P) := by
  refine commute_closedProjTowerRep_of_commute hτ x ?_ hτ.commute_projTowerSupp g
  rw [projTowerOpA_def, commute_iff_eq]
  have hL := projTowerLinearComb_mul hτ.isProjTower.isStarProjection
    (fun _ _ h ↦ hτ.isProjTower.pairwise_mul h) (fun i ↦ if x i then (-1 : ℂ) else 1)
    (fun _ ↦ 1) 0 0
  have hR := projTowerLinearComb_mul hτ.isProjTower.isStarProjection
    (fun _ _ h ↦ hτ.isProjTower.pairwise_mul h) (fun _ ↦ 1)
    (fun i ↦ if x i then (-1 : ℂ) else 1) 0 0
  simp only [zero_smul, add_zero, one_smul] at hL hR
  rw [← projTowerSupp_def P] at hL hR
  have hsum : (∑ i : Fin j, (if x i then (-1 : ℂ) else 1) • P i) * projTowerSupp P =
      projTowerSupp P * ∑ i : Fin j, (if x i then (-1 : ℂ) else 1) • P i := by
    rw [hL, hR]; congr 1; exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_comm]
  rw [add_mul, mul_add, hsum, sub_mul, mul_sub, one_mul, mul_one]

/-- The support subspace `LinearMap.range (projTowerSupp P)` is invariant under
`closedProjTowerRep hτ x g` for every `g : SimpleGraph.LamplighterGroup`. -/
theorem closedProjTowerRep_mem_range_projTowerSupp {j : ℕ} {P : Fin j → (H →ₗ[ℂ] H)}
    {R : H →ₗ[ℂ] H} (hτ : IsClosedProjTower P R) (x : Fin j → Bool)
    (g : SimpleGraph.LamplighterGroup) {v : H}
    (hv : v ∈ _root_.LinearMap.range (projTowerSupp P)) :
    (closedProjTowerRep hτ x g : H →ₗ[ℂ] H) v ∈ _root_.LinearMap.range (projTowerSupp P) := by
  rcases hv with ⟨w, rfl⟩
  refine ⟨(closedProjTowerRep hτ x g : H →ₗ[ℂ] H) w, ?_⟩
  exact (congr_arg (fun T : H →ₗ[ℂ] H ↦ T w)
    (commute_closedProjTowerRep_projTowerSupp hτ x g).eq).symm

/-- The complement subspace `LinearMap.range (1 - projTowerSupp P)` is invariant under
`closedProjTowerRep hτ x g` for every `g : SimpleGraph.LamplighterGroup`. -/
theorem closedProjTowerRep_mem_range_one_sub {j : ℕ} {P : Fin j → (H →ₗ[ℂ] H)}
    {R : H →ₗ[ℂ] H} (hτ : IsClosedProjTower P R) (x : Fin j → Bool)
    (g : SimpleGraph.LamplighterGroup) {v : H}
    (hv : v ∈ _root_.LinearMap.range (1 - projTowerSupp P)) :
    (closedProjTowerRep hτ x g : H →ₗ[ℂ] H) v ∈ _root_.LinearMap.range (1 - projTowerSupp P) := by
  rcases hv with ⟨w, rfl⟩
  refine ⟨(closedProjTowerRep hτ x g : H →ₗ[ℂ] H) w, ?_⟩
  have hcomm : Commute (closedProjTowerRep hτ x g : H →ₗ[ℂ] H) (1 - projTowerSupp P) :=
    (Commute.one_right _).sub_right (commute_closedProjTowerRep_projTowerSupp hτ x g)
  exact (congr_arg (fun T : H →ₗ[ℂ] H ↦ T w) hcomm.eq).symm

/-- Compression of an operator `A : H →ₗ[ℂ] H` onto the range of a projection `Q`. -/
noncomputable def subspaceCompress (Q A : H →ₗ[ℂ] H) :
    _root_.LinearMap.range Q →ₗ[ℂ] _root_.LinearMap.range Q :=
  (_root_.LinearMap.range Q).subtypeₗᵢ.toLinearMap.adjoint ∘ₗ A ∘ₗ
    (_root_.LinearMap.range Q).subtypeₗᵢ.toLinearMap

/-- Definitional unfolding of `subspaceCompress`. -/
lemma subspaceCompress_def (Q A : H →ₗ[ℂ] H) :
    subspaceCompress Q A =
      (_root_.LinearMap.range Q).subtypeₗᵢ.toLinearMap.adjoint ∘ₗ A ∘ₗ
        (_root_.LinearMap.range Q).subtypeₗᵢ.toLinearMap := by rfl

/-- Pointwise evaluation of `subspaceCompress`. -/
@[simp, grind =] theorem subspaceCompress_apply (Q A : H →ₗ[ℂ] H)
    (v : _root_.LinearMap.range Q) :
    subspaceCompress Q A v =
      (_root_.LinearMap.range Q).subtypeₗᵢ.toLinearMap.adjoint (A (v : H)) := by
  rw [subspaceCompress_def]; rfl

/-- Lifting `subspaceCompress Q A` back to `H` via the orthogonal subspace inclusion yields
`Q * A * Q` when `Q` is a self-adjoint projection. -/
theorem subtype_comp_subspaceCompress_comp_adjoint {Q : H →ₗ[ℂ] H}
    (hQ : IsStarProjection Q) (A : H →ₗ[ℂ] H) :
    (_root_.LinearMap.range Q).subtypeₗᵢ.toLinearMap ∘ₗ subspaceCompress Q A ∘ₗ
      (_root_.LinearMap.range Q).subtypeₗᵢ.toLinearMap.adjoint = Q * A * Q := by
  have hcomp := subtype_comp_adjoint_eq hQ
  rw [subspaceCompress_def]
  calc (_root_.LinearMap.range Q).subtypeₗᵢ.toLinearMap ∘ₗ
        ((_root_.LinearMap.range Q).subtypeₗᵢ.toLinearMap.adjoint ∘ₗ A ∘ₗ
          (_root_.LinearMap.range Q).subtypeₗᵢ.toLinearMap) ∘ₗ
        (_root_.LinearMap.range Q).subtypeₗᵢ.toLinearMap.adjoint
      = ((_root_.LinearMap.range Q).subtypeₗᵢ.toLinearMap ∘ₗ
          (_root_.LinearMap.range Q).subtypeₗᵢ.toLinearMap.adjoint) ∘ₗ A ∘ₗ
          ((_root_.LinearMap.range Q).subtypeₗᵢ.toLinearMap ∘ₗ
            (_root_.LinearMap.range Q).subtypeₗᵢ.toLinearMap.adjoint) := by
          simp only [_root_.LinearMap.comp_assoc]
    _ = Q * A * Q := by rw [hcomp]; rfl

/-- Restriction of an operator commuting with a self-adjoint projection `Q` acts directly on
vectors in `LinearMap.range Q`. -/
theorem subspaceCompress_coe_of_mem_invariant {Q A : H →ₗ[ℂ] H} (hQ : IsStarProjection Q)
    (hAQ : Commute A Q) (v : _root_.LinearMap.range Q) :
    ((subspaceCompress Q A v : _root_.LinearMap.range Q) : H) = A (v : H) := by
  have := FiniteDimensional.completeSpace ℂ H
  have h1 : Q (v : H) = (v : H) := by
    rcases v with ⟨x, w, rfl⟩
    exact congr_arg (fun T : H →ₗ[ℂ] H ↦ T w) hQ.isIdempotentElem.eq
  have hcomp := congr_arg (fun T : H →ₗ[ℂ] H ↦ T (v : H))
    (subtype_comp_subspaceCompress_comp_adjoint hQ A)
  have hπ : (_root_.LinearMap.range Q).subtypeₗᵢ.toLinearMap.adjoint (v : H) = v :=
    _root_.LinearMap.congr_fun (_root_.LinearMap.range Q).subtypeₗᵢ.adjoint_comp_self' v
  calc ((subspaceCompress Q A v : _root_.LinearMap.range Q) : H)
      = ((_root_.LinearMap.range Q).subtypeₗᵢ.toLinearMap ∘ₗ subspaceCompress Q A ∘ₗ
          (_root_.LinearMap.range Q).subtypeₗᵢ.toLinearMap.adjoint) (v : H) := by
          simp only [_root_.LinearMap.comp_apply, hπ]; rfl
    _ = (Q * A * Q) (v : H) := hcomp
    _ = (Q * A) (v : H) := by change Q (A (Q (v : H))) = Q (A (v : H)); rw [h1]
    _ = (A * Q) (v : H) := by rw [hAQ.eq]
    _ = A (v : H) := by change A (Q (v : H)) = A (v : H); rw [h1]

/-- Compression of the identity operator onto `LinearMap.range Q` is the identity. -/
theorem subspaceCompress_one {Q : H →ₗ[ℂ] H} : subspaceCompress Q 1 = 1 := by
  have := FiniteDimensional.completeSpace ℂ H
  rw [subspaceCompress_def]
  ext v
  have h := _root_.LinearMap.congr_fun (_root_.LinearMap.range Q).subtypeₗᵢ.adjoint_comp_self' v
  exact congr_arg Subtype.val h

/-- Subspace compression commutes with adjoint (`star`). -/
theorem subspaceCompress_star {Q A : H →ₗ[ℂ] H} :
    subspaceCompress Q (star A) = star (subspaceCompress Q A) := by
  have := FiniteDimensional.completeSpace ℂ H
  rw [_root_.LinearMap.star_eq_adjoint, _root_.LinearMap.star_eq_adjoint, subspaceCompress_def,
    subspaceCompress_def, _root_.LinearMap.adjoint_comp, _root_.LinearMap.adjoint_comp,
    _root_.LinearMap.adjoint_adjoint, _root_.LinearMap.comp_assoc]

/-- Subspace compression is multiplicative when the left factor commutes with `Q`. -/
theorem subspaceCompress_mul_of_commute {Q A B : H →ₗ[ℂ] H} (hQ : IsStarProjection Q)
    (hAQ : Commute A Q) :
    subspaceCompress Q A * subspaceCompress Q B = subspaceCompress Q (A * B) := by
  have := FiniteDimensional.completeSpace ℂ H
  have hcomp := subtype_comp_adjoint_eq hQ
  have hπQ : (_root_.LinearMap.range Q).subtypeₗᵢ.toLinearMap.adjoint ∘ₗ Q =
      (_root_.LinearMap.range Q).subtypeₗᵢ.toLinearMap.adjoint := by
    conv_lhs => rhs; rw [← hcomp]
    ext x
    have h := _root_.LinearMap.congr_fun
      (_root_.LinearMap.range Q).subtypeₗᵢ.adjoint_comp_self'
      ((_root_.LinearMap.range Q).subtypeₗᵢ.toLinearMap.adjoint x)
    exact congr_arg Subtype.val h
  rw [Module.End.mul_eq_comp, subspaceCompress_def, subspaceCompress_def, subspaceCompress_def]
  calc (_root_.LinearMap.range Q).subtypeₗᵢ.toLinearMap.adjoint ∘ₗ A ∘ₗ
        (_root_.LinearMap.range Q).subtypeₗᵢ.toLinearMap ∘ₗ
        (_root_.LinearMap.range Q).subtypeₗᵢ.toLinearMap.adjoint ∘ₗ B ∘ₗ
        (_root_.LinearMap.range Q).subtypeₗᵢ.toLinearMap
      = (_root_.LinearMap.range Q).subtypeₗᵢ.toLinearMap.adjoint ∘ₗ
          (A ∘ₗ ((_root_.LinearMap.range Q).subtypeₗᵢ.toLinearMap ∘ₗ
            (_root_.LinearMap.range Q).subtypeₗᵢ.toLinearMap.adjoint)) ∘ₗ B ∘ₗ
          (_root_.LinearMap.range Q).subtypeₗᵢ.toLinearMap := by
          simp only [_root_.LinearMap.comp_assoc]
    _ = (_root_.LinearMap.range Q).subtypeₗᵢ.toLinearMap.adjoint ∘ₗ (A * Q) ∘ₗ B ∘ₗ
          (_root_.LinearMap.range Q).subtypeₗᵢ.toLinearMap := by
          rw [hcomp]; rfl
    _ = (_root_.LinearMap.range Q).subtypeₗᵢ.toLinearMap.adjoint ∘ₗ (Q * A) ∘ₗ B ∘ₗ
          (_root_.LinearMap.range Q).subtypeₗᵢ.toLinearMap := by rw [← hAQ.eq]
    _ = ((_root_.LinearMap.range Q).subtypeₗᵢ.toLinearMap.adjoint ∘ₗ Q) ∘ₗ (A * B) ∘ₗ
          (_root_.LinearMap.range Q).subtypeₗᵢ.toLinearMap := by
          simp only [Module.End.mul_eq_comp, _root_.LinearMap.comp_assoc]
    _ = (_root_.LinearMap.range Q).subtypeₗᵢ.toLinearMap.adjoint ∘ₗ (A * B) ∘ₗ
          (_root_.LinearMap.range Q).subtypeₗᵢ.toLinearMap := by rw [hπQ]

private lemma commute_of_mul_eq_and_isStarProjection {P Q : H →ₗ[ℂ] H}
    (hP : IsStarProjection P) (hQ : IsStarProjection Q) (hPQ : P * Q = P) : Commute P Q := by
  have hQP : Q * P = P := by
    have h := congr_arg star hPQ
    rwa [star_mul, hQ.isSelfAdjoint.star_eq, hP.isSelfAdjoint.star_eq] at h
  exact hPQ.trans hQP.symm

/-- Compressing a closed projection tower `(P; R)` onto `LinearMap.range Q`, where `Q` is a
self-adjoint projection with `∀ i, P i * Q = P i` and `Commute R Q`, yields a closed projection
tower on `LinearMap.range Q`. -/
theorem IsClosedProjTower.subspaceCompress {j : ℕ} {P : Fin j → (H →ₗ[ℂ] H)}
    {R Q : H →ₗ[ℂ] H} (hτ : IsClosedProjTower P R) (hQ : IsStarProjection Q)
    (hPQ : ∀ i : Fin j, P i * Q = P i) (hRQ : Commute R Q) :
    IsClosedProjTower (fun i ↦ subspaceCompress Q (P i)) (subspaceCompress Q R) := by
  have hcommP : ∀ i : Fin j, Commute (P i) Q :=
    fun i ↦ commute_of_mul_eq_and_isStarProjection (hτ.isProjTower.isStarProjection i) hQ (hPQ i)
  have hRQ_star := commute_star_of_mem_unitary hτ.isProjTower.mem_unitary hRQ
  refine ⟨⟨fun i ↦ ?_, fun i₁ i₂ hne ↦ ?_, ?_, fun i hi ↦ ?_⟩, fun hj ↦ ?_⟩
  · rw [isStarProjection_iff, IsIdempotentElem, IsSelfAdjoint,
      subspaceCompress_mul_of_commute hQ (hcommP i),
      (hτ.isProjTower.isStarProjection i).isIdempotentElem.eq, ← subspaceCompress_star,
      (hτ.isProjTower.isStarProjection i).isSelfAdjoint.star_eq]
    exact ⟨rfl, rfl⟩
  · dsimp only
    rw [subspaceCompress_mul_of_commute hQ (hcommP i₁), hτ.isProjTower.pairwise_mul hne]
    simp [subspaceCompress_def]
  · rw [Unitary.mem_iff, ← subspaceCompress_star, subspaceCompress_mul_of_commute hQ hRQ_star,
      Unitary.star_mul_self_of_mem hτ.isProjTower.mem_unitary, subspaceCompress_one,
      subspaceCompress_mul_of_commute hQ hRQ,
      Unitary.mul_star_self_of_mem hτ.isProjTower.mem_unitary, subspaceCompress_one]
    exact ⟨rfl, rfl⟩
  · rw [← subspaceCompress_star, subspaceCompress_mul_of_commute hQ hRQ_star,
      subspaceCompress_mul_of_commute hQ (hRQ_star.mul_left (hcommP _)),
      hτ.isProjTower.star_mul_apply_mul_succ i hi]
  · rw [← subspaceCompress_star, subspaceCompress_mul_of_commute hQ hRQ_star,
      subspaceCompress_mul_of_commute hQ (hRQ_star.mul_left (hcommP _)),
      hτ.star_mul_last_mul hj]

/-- Unitary representation of `SimpleGraph.LamplighterGroup` on `LinearMap.range Q` obtained by
compressing a closed projection tower `(P; R)` onto `LinearMap.range Q`. -/
noncomputable def closedProjTowerSubspaceRep {j : ℕ} {P : Fin j → (H →ₗ[ℂ] H)}
    {R Q : H →ₗ[ℂ] H} (hτ : IsClosedProjTower P R) (hQ : IsStarProjection Q)
    (hPQ : ∀ i : Fin j, P i * Q = P i) (hRQ : Commute R Q) (x : Fin j → Bool) :
    SimpleGraph.LamplighterGroup →*
      unitary (_root_.LinearMap.range Q →ₗ[ℂ] _root_.LinearMap.range Q) :=
  closedProjTowerRep (hτ.subspaceCompress hQ hPQ hRQ) x

/-- Definitional unfolding of `closedProjTowerSubspaceRep`. -/
lemma closedProjTowerSubspaceRep_def {j : ℕ} {P : Fin j → (H →ₗ[ℂ] H)}
    {R Q : H →ₗ[ℂ] H} (hτ : IsClosedProjTower P R) (hQ : IsStarProjection Q)
    (hPQ : ∀ i : Fin j, P i * Q = P i) (hRQ : Commute R Q) (x : Fin j → Bool) :
    closedProjTowerSubspaceRep hτ hQ hPQ hRQ x =
      closedProjTowerRep (hτ.subspaceCompress hQ hPQ hRQ) x := by rfl

/-- Evaluation of `closedProjTowerSubspaceRep` at `lampGenA`. -/
@[simp] theorem coe_closedProjTowerSubspaceRep_lampGenA {j : ℕ} {P : Fin j → (H →ₗ[ℂ] H)}
    {R Q : H →ₗ[ℂ] H} (hτ : IsClosedProjTower P R) (hQ : IsStarProjection Q)
    (hPQ : ∀ i : Fin j, P i * Q = P i) (hRQ : Commute R Q) (x : Fin j → Bool) :
    (closedProjTowerSubspaceRep hτ hQ hPQ hRQ x lampGenA :
      _root_.LinearMap.range Q →ₗ[ℂ] _root_.LinearMap.range Q) =
      projTowerOpA (fun i ↦ subspaceCompress Q (P i)) x := by
  rw [closedProjTowerSubspaceRep_def, coe_closedProjTowerRep_lampGenA]

/-- Evaluation of `closedProjTowerSubspaceRep` at `lampGenT`. -/
@[simp] theorem coe_closedProjTowerSubspaceRep_lampGenT {j : ℕ} {P : Fin j → (H →ₗ[ℂ] H)}
    {R Q : H →ₗ[ℂ] H} (hτ : IsClosedProjTower P R) (hQ : IsStarProjection Q)
    (hPQ : ∀ i : Fin j, P i * Q = P i) (hRQ : Commute R Q) (x : Fin j → Bool) :
    (closedProjTowerSubspaceRep hτ hQ hPQ hRQ x lampGenT :
      _root_.LinearMap.range Q →ₗ[ℂ] _root_.LinearMap.range Q) =
      projTowerOpT (subspaceCompress Q R) := by
  rw [closedProjTowerSubspaceRep_def, coe_closedProjTowerRep_lampGenT]

/-- Evaluation of `closedProjTowerSubspaceRep` at `lampGenT⁻¹`. -/
theorem coe_closedProjTowerSubspaceRep_lampGenT_inv {j : ℕ} {P : Fin j → (H →ₗ[ℂ] H)}
    {R Q : H →ₗ[ℂ] H} (hτ : IsClosedProjTower P R) (hQ : IsStarProjection Q)
    (hPQ : ∀ i : Fin j, P i * Q = P i) (hRQ : Commute R Q) (x : Fin j → Bool) :
    (closedProjTowerSubspaceRep hτ hQ hPQ hRQ x lampGenT⁻¹ :
      _root_.LinearMap.range Q →ₗ[ℂ] _root_.LinearMap.range Q) =
      subspaceCompress Q R := by
  rw [closedProjTowerSubspaceRep_def, coe_closedProjTowerRep_lampGenT_inv]

/-- Compressing `closedProjTowerRep hτ x g` onto `LinearMap.range Q` equals
`closedProjTowerSubspaceRep hτ hQ hPQ hRQ x g` for every `g : SimpleGraph.LamplighterGroup`. -/
theorem subspaceCompress_closedProjTowerRep {j : ℕ} {P : Fin j → (H →ₗ[ℂ] H)}
    {R Q : H →ₗ[ℂ] H} (hτ : IsClosedProjTower P R) (hQ : IsStarProjection Q)
    (hPQ : ∀ i : Fin j, P i * Q = P i) (hRQ : Commute R Q) (x : Fin j → Bool)
    (g : SimpleGraph.LamplighterGroup) :
    (closedProjTowerSubspaceRep hτ hQ hPQ hRQ x g :
      _root_.LinearMap.range Q →ₗ[ℂ] _root_.LinearMap.range Q) =
      subspaceCompress Q (closedProjTowerRep hτ x g : H →ₗ[ℂ] H) := by
  have := FiniteDimensional.completeSpace ℂ H
  have hcommP : ∀ i : Fin j, Commute (P i) Q :=
    fun i ↦ commute_of_mul_eq_and_isStarProjection (hτ.isProjTower.isStarProjection i) hQ (hPQ i)
  have hcommA : Commute (projTowerOpA P x) Q := by
    rw [projTowerOpA_def]
    refine Commute.add_left (Commute.sum_left _ _ _ fun i _ ↦ (hcommP i).smul_left _)
      ((Commute.one_left Q).sub_left ?_)
    rw [projTowerSupp_def]; exact Commute.sum_left _ _ _ fun i _ ↦ hcommP i
  have hcomm_all := commute_closedProjTowerRep_of_commute hτ x hcommA hRQ
  let ψ : SimpleGraph.LamplighterGroup →*
      unitary (_root_.LinearMap.range Q →ₗ[ℂ] _root_.LinearMap.range Q) :=
    { toFun := fun u ↦
        ⟨subspaceCompress Q (closedProjTowerRep hτ x u : H →ₗ[ℂ] H), by
          have hu := (closedProjTowerRep hτ x u).2
          rw [Unitary.mem_iff, ← subspaceCompress_star,
            subspaceCompress_mul_of_commute hQ
              (commute_star_of_mem_unitary hu (hcomm_all u)),
            Unitary.star_mul_self_of_mem hu, subspaceCompress_one,
            subspaceCompress_mul_of_commute hQ (hcomm_all u),
            Unitary.mul_star_self_of_mem hu, subspaceCompress_one]
          exact ⟨rfl, rfl⟩⟩
      map_one' := Subtype.ext (by simp [subspaceCompress_one])
      map_mul' := fun u v ↦ Subtype.ext (by
        simp [map_mul, subspaceCompress_mul_of_commute hQ (hcomm_all u)]) }
  have heq : closedProjTowerSubspaceRep hτ hQ hPQ hRQ x = ψ := by
    apply lampHom_ext <;> apply Subtype.ext
    · rw [coe_closedProjTowerSubspaceRep_lampGenA]
      change projTowerOpA (fun i ↦ subspaceCompress Q (P i)) x =
        subspaceCompress Q (closedProjTowerRep hτ x lampGenA : H →ₗ[ℂ] H)
      rw [coe_closedProjTowerRep_lampGenA]
      ext v
      have hA_coe := subspaceCompress_coe_of_mem_invariant hQ hcommA v
      have hP_coe : ∀ i : Fin j,
          (_root_.LinearMap.range Q).subtype (subspaceCompress Q (P i) v) = P i (v : H) :=
        fun i ↦ subspaceCompress_coe_of_mem_invariant hQ (hcommP i) v
      change (_root_.LinearMap.range Q).subtype
          (projTowerOpA (fun i ↦ subspaceCompress Q (P i)) x v) =
        ((subspaceCompress Q (projTowerOpA P x) v : _root_.LinearMap.range Q) : H)
      rw [hA_coe, projTowerOpA_apply, projTowerOpA_apply, projTowerSupp_apply, projTowerSupp_apply,
        map_add, map_sub, map_sum, map_sum]
      simp_rw [map_smul, hP_coe]; rfl
    · rw [coe_closedProjTowerSubspaceRep_lampGenT, projTowerOpT_def, ← subspaceCompress_star]
      change subspaceCompress Q (star R) =
        subspaceCompress Q (closedProjTowerRep hτ x lampGenT : H →ₗ[ℂ] H)
      rw [coe_closedProjTowerRep_lampGenT, projTowerOpT_def]
  exact congr_arg Subtype.val (DFunLike.congr_fun heq g)

/-- Lifting `closedProjTowerSubspaceRep hτ hQ hPQ hRQ x g` back to `H` via the orthogonal
subspace inclusion `ι : LinearMap.range Q →ₗ[ℂ] H` gives `Q * (closedProjTowerRep hτ x g) * Q`. -/
theorem subtype_comp_closedProjTowerSubspaceRep_comp_adjoint {j : ℕ}
    {P : Fin j → (H →ₗ[ℂ] H)} {R Q : H →ₗ[ℂ] H} (hτ : IsClosedProjTower P R)
    (hQ : IsStarProjection Q) (hPQ : ∀ i : Fin j, P i * Q = P i) (hRQ : Commute R Q)
    (x : Fin j → Bool) (g : SimpleGraph.LamplighterGroup) :
    (_root_.LinearMap.range Q).subtypeₗᵢ.toLinearMap ∘ₗ
      (closedProjTowerSubspaceRep hτ hQ hPQ hRQ x g :
        _root_.LinearMap.range Q →ₗ[ℂ] _root_.LinearMap.range Q) ∘ₗ
      (_root_.LinearMap.range Q).subtypeₗᵢ.toLinearMap.adjoint =
      Q * (closedProjTowerRep hτ x g : H →ₗ[ℂ] H) * Q := by
  rw [subspaceCompress_closedProjTowerRep hτ hQ hPQ hRQ x g,
    subtype_comp_subspaceCompress_comp_adjoint hQ]

/-- Ambient lift on `H` of `closedProjTowerSubspaceRep` evaluated at `lampGenA`. -/
theorem subtype_comp_closedProjTowerSubspaceRep_lampGenA {j : ℕ}
    {P : Fin j → (H →ₗ[ℂ] H)} {R Q : H →ₗ[ℂ] H} (hτ : IsClosedProjTower P R)
    (hQ : IsStarProjection Q) (hPQ : ∀ i : Fin j, P i * Q = P i) (hRQ : Commute R Q)
    (x : Fin j → Bool) :
    (_root_.LinearMap.range Q).subtypeₗᵢ.toLinearMap ∘ₗ
      (closedProjTowerSubspaceRep hτ hQ hPQ hRQ x lampGenA :
        _root_.LinearMap.range Q →ₗ[ℂ] _root_.LinearMap.range Q) ∘ₗ
      (_root_.LinearMap.range Q).subtypeₗᵢ.toLinearMap.adjoint =
      (∑ i : Fin j, (if x i then (-1 : ℂ) else 1) • P i) + (Q - projTowerSupp P) := by
  rw [subtype_comp_closedProjTowerSubspaceRep_comp_adjoint, coe_closedProjTowerRep_lampGenA,
    projTowerOpA_def]
  have hQP : ∀ i : Fin j, Q * P i = P i := fun i ↦
    (commute_of_mul_eq_and_isStarProjection (hτ.isProjTower.isStarProjection i) hQ
      (hPQ i)).symm.eq.trans (hPQ i)
  have hQsupp : Q * projTowerSupp P * Q = projTowerSupp P := by
    rw [projTowerSupp_def, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hQP i, hPQ i]
  rw [mul_add, add_mul, Finset.mul_sum, Finset.sum_mul, mul_sub, sub_mul, mul_one,
    hQ.isIdempotentElem.eq, hQsupp]
  congr 1; exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_smul_comm, smul_mul_assoc, hQP i, hPQ i]

/-- Ambient lift on `H` of `closedProjTowerSubspaceRep` evaluated at `lampGenT`. -/
theorem subtype_comp_closedProjTowerSubspaceRep_lampGenT {j : ℕ}
    {P : Fin j → (H →ₗ[ℂ] H)} {R Q : H →ₗ[ℂ] H} (hτ : IsClosedProjTower P R)
    (hQ : IsStarProjection Q) (hPQ : ∀ i : Fin j, P i * Q = P i) (hRQ : Commute R Q)
    (x : Fin j → Bool) :
    (_root_.LinearMap.range Q).subtypeₗᵢ.toLinearMap ∘ₗ
      (closedProjTowerSubspaceRep hτ hQ hPQ hRQ x lampGenT :
        _root_.LinearMap.range Q →ₗ[ℂ] _root_.LinearMap.range Q) ∘ₗ
      (_root_.LinearMap.range Q).subtypeₗᵢ.toLinearMap.adjoint = Q * star R * Q := by
  rw [subtype_comp_closedProjTowerSubspaceRep_comp_adjoint, coe_closedProjTowerRep_lampGenT,
    projTowerOpT_def]

/-- Ambient lift on `H` of `closedProjTowerSubspaceRep` evaluated at `lampGenT⁻¹`. -/
theorem subtype_comp_closedProjTowerSubspaceRep_lampGenT_inv {j : ℕ}
    {P : Fin j → (H →ₗ[ℂ] H)} {R Q : H →ₗ[ℂ] H} (hτ : IsClosedProjTower P R)
    (hQ : IsStarProjection Q) (hPQ : ∀ i : Fin j, P i * Q = P i) (hRQ : Commute R Q)
    (x : Fin j → Bool) :
    (_root_.LinearMap.range Q).subtypeₗᵢ.toLinearMap ∘ₗ
      (closedProjTowerSubspaceRep hτ hQ hPQ hRQ x lampGenT⁻¹ :
        _root_.LinearMap.range Q →ₗ[ℂ] _root_.LinearMap.range Q) ∘ₗ
      (_root_.LinearMap.range Q).subtypeₗᵢ.toLinearMap.adjoint = Q * R * Q := by
  rw [subtype_comp_closedProjTowerSubspaceRep_comp_adjoint, coe_closedProjTowerRep_lampGenT_inv]

/-- Repaired complement identity: if `R` additionally acts as the identity on
`(1 - projTowerSupp P) H`, then `closedProjTowerRep hτ x g` fixes every vector in
`LinearMap.range (1 - projTowerSupp P)` for every `g : SimpleGraph.LamplighterGroup`. -/
theorem closedProjTowerRep_apply_of_mem_range_one_sub {j : ℕ} {P : Fin j → (H →ₗ[ℂ] H)}
    {R : H →ₗ[ℂ] H} (hτ : IsClosedProjTower P R) (x : Fin j → Bool)
    (hR_compl : R * (1 - projTowerSupp P) = 1 - projTowerSupp P)
    (g : SimpleGraph.LamplighterGroup) {v : H}
    (hv : v ∈ _root_.LinearMap.range (1 - projTowerSupp P)) :
    (closedProjTowerRep hτ x g : H →ₗ[ℂ] H) v = v := by
  have hstar_compl : star R * (1 - projTowerSupp P) = 1 - projTowerSupp P := by
    calc star R * (1 - projTowerSupp P) = star R * (R * (1 - projTowerSupp P)) := by rw [hR_compl]
      _ = (star R * R) * (1 - projTowerSupp P) := by rw [← mul_assoc]
      _ = 1 - projTowerSupp P := by
          rw [Unitary.star_mul_self_of_mem hτ.isProjTower.mem_unitary, one_mul]
  let K : Subgroup SimpleGraph.LamplighterGroup :=
    { carrier := {g | ∀ w ∈ _root_.LinearMap.range (1 - projTowerSupp P),
        (closedProjTowerRep hτ x g : H →ₗ[ℂ] H) w = w}
      mul_mem' := fun {a b} ha hb w hw ↦ by
        change (closedProjTowerRep hτ x (a * b) : H →ₗ[ℂ] H) w = w
        rw [map_mul, Submonoid.coe_mul, mul_apply_eq_comp, hb w hw, ha w hw]
      one_mem' := fun w _ ↦ by simp
      inv_mem' := fun {a} ha w hw ↦ by
        change (closedProjTowerRep hτ x a⁻¹ : H →ₗ[ℂ] H) w = w
        have h1 : (closedProjTowerRep hτ x a⁻¹ : H →ₗ[ℂ] H)
            ((closedProjTowerRep hτ x a : H →ₗ[ℂ] H) w) = w := by
          rw [← mul_apply_eq_comp, ← Submonoid.coe_mul, ← map_mul, inv_mul_cancel,
            map_one, OneMemClass.coe_one, one_apply_eq_self]
        rwa [ha w hw] at h1 }
  have htop : (⊤ : Subgroup SimpleGraph.LamplighterGroup) ≤ K := by
    rw [← closure_lampStdGen, Subgroup.closure_le]
    intro s hs w hw
    rcases hw with ⟨y, rfl⟩
    rcases mem_lampStdGen_iff.mp hs with rfl | rfl
    · rw [coe_closedProjTowerRep_lampGenA, projTowerOpA_def, _root_.LinearMap.add_apply,
        _root_.LinearMap.sum_apply]
      have h1P := isStarProjection_one_sub hτ.isProjTower.isStarProjection_projTowerSupp
      have hP_compl : ∀ i : Fin j, P i * (1 - projTowerSupp P) = 0 := fun i ↦ by
        rw [mul_sub, mul_one, proj_mul_supp_eq hτ.isProjTower.isStarProjection
          (fun _ _ h ↦ hτ.isProjTower.pairwise_mul h) i, sub_self]
      have hsum0 : (∑ i : Fin j, ((if x i then (-1 : ℂ) else 1) • P i)
          ((1 - projTowerSupp P) y)) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by
          rw [_root_.LinearMap.smul_apply]
          change (if x i then (-1 : ℂ) else 1) • ((P i * (1 - projTowerSupp P)) y) = 0
          rw [hP_compl i, _root_.LinearMap.zero_apply, smul_zero]
      rw [hsum0, zero_add]
      exact congr_arg (fun T : H →ₗ[ℂ] H ↦ T y) h1P.isIdempotentElem.eq
    · rw [coe_closedProjTowerRep_lampGenT, projTowerOpT_def]
      exact congr_arg (fun T : H →ₗ[ℂ] H ↦ T y) hstar_compl
  exact htop (Subgroup.mem_top g) v hv

end TowerRepCore

private lemma toEuclideanLin_mul_eq {d : ℕ} (A B : _root_.Matrix (Fin d) (Fin d) ℂ) :
    _root_.Matrix.toEuclideanLin (A * B) =
      _root_.Matrix.toEuclideanLin A * _root_.Matrix.toEuclideanLin B := by
  rw [Module.End.mul_eq_comp]
  exact _root_.Matrix.toLpLin_mul_same 2 A B

/-- $\mathbb{C}^2$ source-erratum counterexample to the unconditional complement-identity claim
in Lemma 3.3 (`lem:tower_to_rep`, lines 445 and 452): there exist a height-$1$ closed projection
tower `(P; R)` on `EuclideanSpace ℂ (Fin 2)` and a vector `v ∈ range (1 - projTowerSupp P)` such
that `closedProjTowerRep hτ (fun _ ↦ false) lampGenT` does not act as the identity on `v`. -/
theorem exists_closedProjTower_nonIdentity_on_compl :
    ∃ (P : Fin 1 → (EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)))
      (R : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2))
      (hτ : IsClosedProjTower P R)
      (v : EuclideanSpace ℂ (Fin 2)),
      v ∈ _root_.LinearMap.range (1 - projTowerSupp P) ∧
        (closedProjTowerRep hτ (fun _ ↦ false) lampGenT :
          EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)) v ≠ v := by
  let P₀M : _root_.Matrix (Fin 2) (Fin 2) ℂ := _root_.Matrix.diagonal ![1, 0]
  let RM : _root_.Matrix (Fin 2) (Fin 2) ℂ := _root_.Matrix.diagonal ![1, -1]
  let P : Fin 1 → (EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)) :=
    fun _ ↦ _root_.Matrix.toEuclideanLin P₀M
  let R : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2) := _root_.Matrix.toEuclideanLin RM
  have hP₀ : IsStarProjection (P 0) := by
    rw [isStarProjection_iff, IsIdempotentElem, IsSelfAdjoint, _root_.LinearMap.star_eq_adjoint,
      ← _root_.Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      ← _root_.Matrix.star_eq_conjTranspose]
    have hid : P₀M * P₀M = P₀M := by
      dsimp [P₀M]; rw [_root_.Matrix.diagonal_mul_diagonal]; congr 1; ext i; fin_cases i <;> simp
    have hsa : star P₀M = P₀M := by
      dsimp [P₀M]; rw [_root_.Matrix.star_eq_conjTranspose, _root_.Matrix.diagonal_conjTranspose]
      congr 1; ext i; fin_cases i <;> simp
    refine ⟨?_, congr_arg _root_.Matrix.toEuclideanLin hsa⟩
    change _root_.Matrix.toEuclideanLin P₀M * _root_.Matrix.toEuclideanLin P₀M =
      _root_.Matrix.toEuclideanLin P₀M
    rw [← toEuclideanLin_mul_eq, hid]
  have hstarRM : star RM = RM := by
    dsimp [RM]; rw [_root_.Matrix.star_eq_conjTranspose, _root_.Matrix.diagonal_conjTranspose]
    congr 1; ext i; fin_cases i <;> simp
  have hR_unit : R ∈ unitary (EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)) := by
    rw [Unitary.mem_iff, _root_.LinearMap.star_eq_adjoint,
      ← _root_.Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      ← _root_.Matrix.star_eq_conjTranspose]
    have h1 : star RM * RM = 1 := by
      rw [hstarRM]; dsimp [RM]
      rw [_root_.Matrix.diagonal_mul_diagonal, ← _root_.Matrix.diagonal_one]
      congr 1; ext i; fin_cases i <;> simp
    have h2 : RM * star RM = 1 := by rw [hstarRM] at h1 ⊢; exact h1
    refine ⟨?_, ?_⟩
    · change _root_.Matrix.toEuclideanLin (star RM) * _root_.Matrix.toEuclideanLin RM = 1
      rw [← toEuclideanLin_mul_eq, h1]; exact _root_.Matrix.toLpLin_one 2
    · change _root_.Matrix.toEuclideanLin RM * _root_.Matrix.toEuclideanLin (star RM) = 1
      rw [← toEuclideanLin_mul_eq, h2]; exact _root_.Matrix.toLpLin_one 2
  have hconj : star R * P 0 * R = P 0 := by
    rw [_root_.LinearMap.star_eq_adjoint, ← _root_.Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      ← _root_.Matrix.star_eq_conjTranspose]
    change _root_.Matrix.toEuclideanLin (star RM) * _root_.Matrix.toEuclideanLin P₀M *
      _root_.Matrix.toEuclideanLin RM = _root_.Matrix.toEuclideanLin P₀M
    rw [← toEuclideanLin_mul_eq, ← toEuclideanLin_mul_eq]
    have hc : star RM * P₀M * RM = P₀M := by
      rw [hstarRM]; dsimp [RM, P₀M]
      rw [_root_.Matrix.diagonal_mul_diagonal, _root_.Matrix.diagonal_mul_diagonal]
      congr 1; ext i; fin_cases i <;> simp
    rw [hc]
  have hτ : IsClosedProjTower P R :=
    ⟨⟨fun _ ↦ hP₀, fun i₁ i₂ h ↦ absurd (Subsingleton.elim i₁ i₂) h, hR_unit,
      fun _ hi ↦ absurd hi (by omega)⟩, fun _ ↦ hconj⟩
  let v : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 (1 : ℂ)
  refine ⟨P, R, hτ, v, ⟨v, ?_⟩, ?_⟩
  · rw [projTowerSupp_def, Fin.sum_univ_one]
    have hP0v : P 0 v = 0 := by
      ext i; fin_cases i <;> simp [P, P₀M, v, _root_.Matrix.toLpLin_apply]
    simp [hP0v]
  · intro heq
    have heq1 := congr_fun (congr_arg WithLp.ofLp heq) 1
    rw [coe_closedProjTowerRep_lampGenT, projTowerOpT_def, _root_.LinearMap.star_eq_adjoint,
      ← _root_.Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      ← _root_.Matrix.star_eq_conjTranspose, hstarRM] at heq1
    simp [RM, v, _root_.Matrix.toLpLin_apply] at heq1
    norm_num at heq1

end TowerRepresentations

end Papers.arxiv_2607_20135
