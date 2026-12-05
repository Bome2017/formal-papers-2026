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

public import Papers.arxiv_2607_20135.AlmostCommutingProj
public import Papers.arxiv_2607_20135.PeriodicExtension

import Mathlib.Tactic.NoncommRing

/-!
# Preprocessing Approximate Unitary Lamplighter Generators

Rounding approximate unitary lamplighter generators $(A, T)$ on a finite-dimensional Hilbert space
$H$ (satisfying $\|A^2 - 1\|_{\mathrm{HS}} \le \varepsilon$ and $\|[A, T^{-i} A T^i]\|_{\mathrm{HS}}
\le \varepsilon$ for $0 \le i \le 2 M$) into pairwise commuting self-adjoint unitary involutions
$(B_i)_{i \in F_M}$ approximating $T^{-i} A T^i$ and satisfying approximate $T$-conjugation shift
equivariance, following Section 4 of Dogon–Vidick (`arXiv:2607.20135v1`).

## Main declarations

- `add_one_mem_symmWindow`: shift closure from `symmWindow (M - 1)` into `symmWindow M`.
- `exists_commuting_involutions_of_approx_lamplighter`: preprocessing $(A, T)$ into commuting
  self-adjoint unitary involutions $B : F_M \to \mathrm{End}_{\mathbb{C}}(H)$ with explicit
  bound $6400 (M + 1)^2 \varepsilon^2$.
- `exists_commuting_involutions_of_approx_lamplighter_of_one_le`: $1 \le M$ specialization with
  bound $25600 M^2 \varepsilon^2$.

## Source correspondence

- `main_v1.tex` (`arXiv:2607.20135v1`):
  - Section 4, Equations `(4.1)`–`(4.3)` (lines 644–680):
    `exists_commuting_involutions_of_approx_lamplighter`,
    `exists_commuting_involutions_of_approx_lamplighter_of_one_le`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2607_20135

open scoped InnerProductSpace ComplexOrder ComplexConjugate

section LamplighterPreprocessing

/-- Shifting an index in $F_{M - 1}$ upward by $1$ lands in $F_M$ whenever $1 \le M$. -/
theorem add_one_mem_symmWindow {M : ℕ} (hM : 1 ≤ M) {i : ℤ} (hi : i ∈ symmWindow (M - 1)) :
    i + 1 ∈ symmWindow M := by
  rw [mem_symmWindow_iff] at hi ⊢; omega

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

private lemma isStarProjection_half_one_add {X : H →ₗ[ℂ] H} (hsa : IsSelfAdjoint X)
    (hsq : X ^ 2 = 1) : IsStarProjection ((2 : ℂ)⁻¹ • (1 + X)) := by
  rw [isStarProjection_iff, IsIdempotentElem, IsSelfAdjoint]
  refine ⟨?_, by rw [star_smul, star_add, star_one, hsa.star_eq]; norm_num⟩
  have h1 : (1 + X) * (1 + X) = (2 : ℂ) • (1 + X) := by
    calc (1 + X) * (1 + X) = 1 + X + X + X ^ 2 := by noncomm_ring
      _ = 1 + 1 + (X + X) := by rw [hsq]; abel
      _ = (2 : ℂ) • (1 + X) := by rw [smul_add, two_smul, two_smul]
  rw [smul_mul_smul_comm, h1, smul_smul]; congr 1; norm_num

private noncomputable def unitaryZPowConj (u : unitary (H →ₗ[ℂ] H)) (k : ℤ) (X : H →ₗ[ℂ] H) :
    H →ₗ[ℂ] H :=
  ((u ^ (-k) : unitary (H →ₗ[ℂ] H)) : H →ₗ[ℂ] H) * X *
    ((u ^ k : unitary (H →ₗ[ℂ] H)) : H →ₗ[ℂ] H)

private lemma coe_zpow_mul_neg (u : unitary (H →ₗ[ℂ] H)) (k : ℤ) :
    ((u ^ k : unitary (H →ₗ[ℂ] H)) : H →ₗ[ℂ] H) *
      ((u ^ (-k) : unitary (H →ₗ[ℂ] H)) : H →ₗ[ℂ] H) = 1 := by
  change ((u ^ k * u ^ (-k) : unitary (H →ₗ[ℂ] H)) : H →ₗ[ℂ] H) = 1
  rw [← zpow_add, add_neg_cancel, zpow_zero]; rfl

private lemma coe_neg_zpow_mul (u : unitary (H →ₗ[ℂ] H)) (k : ℤ) :
    ((u ^ (-k) : unitary (H →ₗ[ℂ] H)) : H →ₗ[ℂ] H) *
      ((u ^ k : unitary (H →ₗ[ℂ] H)) : H →ₗ[ℂ] H) = 1 := by
  simpa using coe_zpow_mul_neg u (-k)

private lemma star_coe_unitary_zpow (u : unitary (H →ₗ[ℂ] H)) (k : ℤ) :
    star ((u ^ k : unitary (H →ₗ[ℂ] H)) : H →ₗ[ℂ] H) =
      ((u ^ (-k) : unitary (H →ₗ[ℂ] H)) : H →ₗ[ℂ] H) := by
  calc star ((u ^ k : unitary (H →ₗ[ℂ] H)) : H →ₗ[ℂ] H)
      = star ((u ^ k : unitary (H →ₗ[ℂ] H)) : H →ₗ[ℂ] H) *
          (((u ^ k : unitary (H →ₗ[ℂ] H)) : H →ₗ[ℂ] H) *
            ((u ^ (-k) : unitary (H →ₗ[ℂ] H)) : H →ₗ[ℂ] H)) := by
        rw [coe_zpow_mul_neg, mul_one]
    _ = ((u ^ (-k) : unitary (H →ₗ[ℂ] H)) : H →ₗ[ℂ] H) := by
        rw [← mul_assoc, Unitary.star_mul_self_of_mem (u ^ k).2, one_mul]

private lemma unitaryZPowConj_mul (u : unitary (H →ₗ[ℂ] H)) (k : ℤ) (X Y : H →ₗ[ℂ] H) :
    unitaryZPowConj u k (X * Y) = unitaryZPowConj u k X * unitaryZPowConj u k Y := by
  dsimp [unitaryZPowConj]
  calc ((u ^ (-k) : unitary (H →ₗ[ℂ] H)) : H →ₗ[ℂ] H) * (X * Y) *
          ((u ^ k : unitary (H →ₗ[ℂ] H)) : H →ₗ[ℂ] H)
      = ((u ^ (-k) : unitary (H →ₗ[ℂ] H)) : H →ₗ[ℂ] H) * X *
          (((u ^ k : unitary (H →ₗ[ℂ] H)) : H →ₗ[ℂ] H) *
            ((u ^ (-k) : unitary (H →ₗ[ℂ] H)) : H →ₗ[ℂ] H)) * Y *
          ((u ^ k : unitary (H →ₗ[ℂ] H)) : H →ₗ[ℂ] H) := by
        rw [coe_zpow_mul_neg]; simp only [mul_one, mul_assoc]
    _ = _ := by simp only [mul_assoc]

private lemma unitaryZPowConj_add_zpow (u : unitary (H →ₗ[ℂ] H)) (k m : ℤ) (X : H →ₗ[ℂ] H) :
    unitaryZPowConj u (k + m) X = unitaryZPowConj u m (unitaryZPowConj u k X) := by
  dsimp [unitaryZPowConj]
  rw [show -(k + m) = -m + -k by ring, zpow_add, zpow_add, Submonoid.coe_mul, Submonoid.coe_mul]
  simp only [mul_assoc]

/-- Preprocessing approximate unitary lamplighter generators $(A, T)$ into pairwise commuting
self-adjoint unitary involutions $(B_i)_{i \in F_M}$ approximating $T^{-i} A T^i$ and satisfying
approximate $T$-conjugation shift equivariance. -/
theorem exists_commuting_involutions_of_approx_lamplighter
    {A T : H →ₗ[ℂ] H} (hA : A ∈ unitary (H →ₗ[ℂ] H)) (hT : T ∈ unitary (H →ₗ[ℂ] H))
    {M : ℕ} {ε : ℝ} (hA_sq : LinearMap.hsNorm (A ^ 2 - 1) ≤ ε)
    (hcomm : ∀ i : ℕ, i ≤ 2 * M → LinearMap.hsNorm
      ⁅A, (((⟨T, hT⟩ : unitary (H →ₗ[ℂ] H)) ^ (-(i : ℤ)) : unitary (H →ₗ[ℂ] H)) : H →ₗ[ℂ] H) *
        A * (((⟨T, hT⟩ : unitary (H →ₗ[ℂ] H)) ^ (i : ℤ) : unitary (H →ₗ[ℂ] H)) : H →ₗ[ℂ] H)⁆ ≤
        ε) :
    ∃ B : symmWindow M → (H →ₗ[ℂ] H),
      (∀ i, B i ∈ unitary (H →ₗ[ℂ] H) ∧ IsSelfAdjoint (B i) ∧ B i ^ 2 = 1) ∧
      (∀ i j, Commute (B i) (B j)) ∧
      LinearMap.hsNorm (A - B ⟨0, zero_mem_symmWindow M⟩) ^ 2 ≤
        6400 * ((M : ℝ) + 1) ^ 2 * ε ^ 2 ∧
      (∀ i : symmWindow M, LinearMap.hsNorm
        ((((⟨T, hT⟩ : unitary (H →ₗ[ℂ] H)) ^ (-i.1) : unitary (H →ₗ[ℂ] H)) : H →ₗ[ℂ] H) * A *
          (((⟨T, hT⟩ : unitary (H →ₗ[ℂ] H)) ^ i.1 : unitary (H →ₗ[ℂ] H)) : H →ₗ[ℂ] H) - B i) ^ 2 ≤
          6400 * ((M : ℝ) + 1) ^ 2 * ε ^ 2) ∧
      ∀ hM : 1 ≤ M, ∀ i : symmWindow (M - 1), LinearMap.hsNorm
        (star T * B ⟨i.1, symmWindow_mono (Nat.sub_le M 1) i.2⟩ * T -
          B ⟨i.1 + 1, add_one_mem_symmWindow hM i.2⟩) ^ 2 ≤
          6400 * ((M : ℝ) + 1) ^ 2 * ε ^ 2 := by
  have hε : 0 ≤ ε := (LinearMap.hsNorm_nonneg _).trans hA_sq
  let uT : unitary (H →ₗ[ℂ] H) := ⟨T, hT⟩
  have hhs_conj (k : ℤ) (X : H →ₗ[ℂ] H) :
      LinearMap.hsNorm (unitaryZPowConj uT k X) = LinearMap.hsNorm X := by
    dsimp [unitaryZPowConj]
    rw [LinearMap.hsNorm_mul_right_of_mem_unitary (uT ^ k).2,
      LinearMap.hsNorm_mul_left_of_mem_unitary (uT ^ (-k)).2]
  have hconj_sub (k : ℤ) (X Y : H →ₗ[ℂ] H) :
      unitaryZPowConj uT k (X - Y) = unitaryZPowConj uT k X - unitaryZPowConj uT k Y := by
    dsimp [unitaryZPowConj]; noncomm_ring
  have hconj_lie (k : ℤ) (X Y : H →ₗ[ℂ] H) :
      unitaryZPowConj uT k ⁅X, Y⁆ = ⁅unitaryZPowConj uT k X, unitaryZPowConj uT k Y⁆ := by
    rw [Ring.lie_def, Ring.lie_def, hconj_sub, unitaryZPowConj_mul, unitaryZPowConj_mul]
  have hconj_one (k : ℤ) : unitaryZPowConj uT k 1 = 1 := by
    dsimp [unitaryZPowConj]; rw [mul_one, coe_neg_zpow_mul]
  have hcomm_A (i j : symmWindow M) :
      LinearMap.hsNorm ⁅unitaryZPowConj uT i.1 A, unitaryZPowConj uT j.1 A⁆ ≤ ε := by
    have hle {a b : ℤ} (hab : a ≤ b) (ha : a ∈ symmWindow M) (hb : b ∈ symmWindow M) :
        LinearMap.hsNorm ⁅unitaryZPowConj uT a A, unitaryZPowConj uT b A⁆ ≤ ε := by
      rw [mem_symmWindow_iff] at ha hb
      let m : ℕ := (b - a).toNat
      rw [show b = (m : ℤ) + a by omega, unitaryZPowConj_add_zpow, ← hconj_lie, hhs_conj]
      exact hcomm m (by omega)
    rcases le_total i.1 j.1 with hij | hji
    · exact hle hij i.2 j.2
    · rw [show ⁅unitaryZPowConj uT i.1 A, unitaryZPowConj uT j.1 A⁆ =
        -⁅unitaryZPowConj uT j.1 A, unitaryZPowConj uT i.1 A⁆ by simp only [Ring.lie_def]; abel,
        LinearMap.hsNorm_neg]
      exact hle hji j.2 i.2
  obtain ⟨A', _, hA'_sa, hA'_sq, hA'_le⟩ := LinearMap.exists_selfAdjoint_involution_hsNorm_le hA
  have hAA' : LinearMap.hsNorm (A - A') ≤ ε := hA'_le.trans hA_sq
  let A_sh : symmWindow M → (H →ₗ[ℂ] H) := fun i ↦ unitaryZPowConj uT i.1 A'
  have hA_sh_sa (i : symmWindow M) : IsSelfAdjoint (A_sh i) := by
    rw [IsSelfAdjoint]; dsimp [A_sh, unitaryZPowConj]
    rw [star_mul, star_mul, hA'_sa.star_eq, star_coe_unitary_zpow, star_coe_unitary_zpow, neg_neg,
      mul_assoc]
  have hA_sh_sq (i : symmWindow M) : A_sh i ^ 2 = 1 := by
    dsimp [A_sh]; rw [sq, ← unitaryZPowConj_mul, ← sq, hA'_sq, hconj_one]
  have hA_sh_u (i : symmWindow M) : A_sh i ∈ unitary (H →ₗ[ℂ] H) := by
    rw [Unitary.mem_iff, (hA_sh_sa i).star_eq, ← sq]; exact ⟨hA_sh_sq i, hA_sh_sq i⟩
  have hconjA_u (k : ℤ) : unitaryZPowConj uT k A ∈ unitary (H →ₗ[ℂ] H) :=
    Submonoid.mul_mem _ (Submonoid.mul_mem _ (uT ^ (-k)).2 hA) (uT ^ k).2
  have hcomm_A_sh (i j : symmWindow M) : LinearMap.hsNorm ⁅A_sh i, A_sh j⁆ ≤ 5 * ε := by
    have hdiff := LinearMap.hsNorm_lie_sub_lie_le
      (LinearMap.norm_toContinuousLinearMap_le_one_of_mem_unitary (hconjA_u i.1))
      (LinearMap.norm_toContinuousLinearMap_le_one_of_mem_unitary (hA_sh_u i))
      (LinearMap.norm_toContinuousLinearMap_le_one_of_mem_unitary (hconjA_u j.1))
      (LinearMap.norm_toContinuousLinearMap_le_one_of_mem_unitary (hA_sh_u j))
    have hi_le : LinearMap.hsNorm (unitaryZPowConj uT i.1 A - A_sh i) ≤ ε := by
      dsimp [A_sh]; rwa [← hconj_sub, hhs_conj]
    have hj_le : LinearMap.hsNorm (unitaryZPowConj uT j.1 A - A_sh j) ≤ ε := by
      dsimp [A_sh]; rwa [← hconj_sub, hhs_conj]
    have htri := LinearMap.hsNorm_sub_le ⁅unitaryZPowConj uT i.1 A, unitaryZPowConj uT j.1 A⁆
      (⁅unitaryZPowConj uT i.1 A, unitaryZPowConj uT j.1 A⁆ - ⁅A_sh i, A_sh j⁆)
    rw [sub_sub_cancel] at htri; linarith [hcomm_A i j]
  let P : symmWindow M → (H →ₗ[ℂ] H) := fun i ↦ (2 : ℂ)⁻¹ • (1 + A_sh i)
  have hP_proj (i : symmWindow M) : IsStarProjection (P i) :=
    isStarProjection_half_one_add (hA_sh_sa i) (hA_sh_sq i)
  have hP_comm (i j : symmWindow M) : LinearMap.hsNorm ⁅P i, P j⁆ ≤ (5 / 4) * ε := by
    have hlie : ⁅P i, P j⁆ = (4 : ℂ)⁻¹ • ⁅A_sh i, A_sh j⁆ := by
      dsimp [P]; rw [Ring.lie_def, Ring.lie_def, smul_mul_smul_comm, smul_mul_smul_comm,
        show (2 : ℂ)⁻¹ * (2 : ℂ)⁻¹ = (4 : ℂ)⁻¹ by norm_num, ← smul_sub]
      congr 1; noncomm_ring
    rw [hlie, LinearMap.hsNorm_smul, show ‖(4 : ℂ)⁻¹‖ = (1 / 4 : ℝ) by norm_num]
    linarith [hcomm_A_sh i j]
  obtain ⟨Q, hQ_proj, hQ_comm, hQ_le⟩ :=
    LinearMap.exists_commuting_isStarProjection_hsNorm_le_fintype hP_proj hP_comm
  let B : symmWindow M → (H →ₗ[ℂ] H) := fun i ↦ (2 : ℂ) • Q i - 1
  have hB_props (i : symmWindow M) :
      B i ∈ unitary (H →ₗ[ℂ] H) ∧ IsSelfAdjoint (B i) ∧ B i ^ 2 = 1 := by
    have hsa : IsSelfAdjoint (B i) := by
      dsimp [B]
      rw [IsSelfAdjoint, star_sub, star_smul, star_one, (hQ_proj i).isSelfAdjoint.star_eq]
      norm_num
    have hsq : B i ^ 2 = 1 := by
      dsimp [B]
      have hq : Q i * Q i = Q i := (hQ_proj i).isIdempotentElem.eq
      calc ((2 : ℂ) • Q i - 1) ^ 2
          = ((2 : ℂ) • (Q i * Q i) - (2 : ℂ) • Q i) + ((2 : ℂ) • (Q i * Q i) - (2 : ℂ) • Q i) +
              1 := by
            rw [sq, sub_mul, mul_sub, mul_sub, one_mul, mul_one, smul_mul_smul_comm]
            have h4 : ((2 : ℂ) * 2) • (Q i * Q i) =
                (2 : ℂ) • (Q i * Q i) + (2 : ℂ) • (Q i * Q i) := by
              rw [← add_smul]; congr 1; norm_num
            rw [h4]; abel
        _ = 1 := by rw [hq, sub_self, zero_add, zero_add]
    exact ⟨by rw [Unitary.mem_iff, hsa.star_eq, ← sq]; exact ⟨hsq, hsq⟩, hsa, hsq⟩
  have hB_comm (i j : symmWindow M) : Commute (B i) (B j) :=
    (((hQ_comm i j).smul_left _ |>.smul_right _).sub_left
      (Commute.one_left _)).sub_right (Commute.one_right _)
  have hcard_symm : (Fintype.card (symmWindow M) : ℝ) = 2 * (M : ℝ) + 1 := by
    rw [Fintype.card_coe, card_symmWindow]; push_cast; ring
  have hdist_i (i : symmWindow M) :
      LinearMap.hsNorm (unitaryZPowConj uT i.1 A - B i) ≤ (40 * (M : ℝ) + 21) * ε := by
    have hAB_eq : A_sh i - B i = (2 : ℂ) • (P i - Q i) := by
      dsimp [B, P]; rw [smul_sub, smul_smul, show (2 : ℂ) * (2 : ℂ)⁻¹ = 1 by norm_num, one_smul]
      abel
    have h1 : LinearMap.hsNorm (unitaryZPowConj uT i.1 A - A_sh i) ≤ ε := by
      dsimp [A_sh]; rwa [← hconj_sub, hhs_conj]
    have h2 : LinearMap.hsNorm (A_sh i - B i) ≤ (40 * (M : ℝ) + 20) * ε := by
      rw [hAB_eq, LinearMap.hsNorm_smul, show ‖(2 : ℂ)‖ = 2 by norm_num, LinearMap.hsNorm_sub_comm]
      have hQi := hQ_le i; rw [hcard_symm] at hQi; linarith
    linarith [LinearMap.hsNorm_sub_le_add (unitaryZPowConj uT i.1 A) (A_sh i) (B i)]
  have hbound_i (i : symmWindow M) :
      LinearMap.hsNorm (unitaryZPowConj uT i.1 A - B i) ^ 2 ≤
        6400 * ((M : ℝ) + 1) ^ 2 * ε ^ 2 := by
    have hle : LinearMap.hsNorm (unitaryZPowConj uT i.1 A - B i) ≤ 80 * ((M : ℝ) + 1) * ε :=
      (hdist_i i).trans (by nlinarith [Nat.cast_nonneg (α := ℝ) M])
    exact (pow_le_pow_left₀ (LinearMap.hsNorm_nonneg _) hle 2).trans_eq (by ring)
  refine ⟨B, hB_props, hB_comm, ?_, hbound_i, fun hM i ↦ ?_⟩
  · simpa [unitaryZPowConj] using hbound_i ⟨0, zero_mem_symmWindow M⟩
  · let i₀ : symmWindow M := ⟨i.1, symmWindow_mono (Nat.sub_le M 1) i.2⟩
    let i₁ : symmWindow M := ⟨i.1 + 1, add_one_mem_symmWindow hM i.2⟩
    have hconj1 (X : H →ₗ[ℂ] H) : unitaryZPowConj uT 1 X = star T * X * T := by
      dsimp [unitaryZPowConj]; rw [← star_coe_unitary_zpow uT 1, zpow_one]
    have hsplit : star T * B i₀ * T - B i₁ =
        unitaryZPowConj uT 1 (B i₀ - unitaryZPowConj uT i₀.1 A) +
          (unitaryZPowConj uT i₁.1 A - B i₁) := by
      rw [hconj_sub, ← unitaryZPowConj_add_zpow, hconj1]; dsimp [i₀, i₁]; abel
    have hnorm1 : LinearMap.hsNorm (star T * B i₀ * T - B i₁) ≤ 80 * ((M : ℝ) + 1) * ε := by
      rw [hsplit]
      have ht1 := LinearMap.hsNorm_add_le (unitaryZPowConj uT 1 (B i₀ - unitaryZPowConj uT i₀.1 A))
        (unitaryZPowConj uT i₁.1 A - B i₁)
      rw [hhs_conj, LinearMap.hsNorm_sub_comm] at ht1
      nlinarith [hdist_i i₀, hdist_i i₁, Nat.cast_nonneg (α := ℝ) M]
    exact (pow_le_pow_left₀ (LinearMap.hsNorm_nonneg _) hnorm1 2).trans_eq (by ring)

/-- Specialization of `exists_commuting_involutions_of_approx_lamplighter` to $M \ge 1$, giving
the uniform $O(M^2 \varepsilon^2)$ bound $25600 M^2 \varepsilon^2$. -/
theorem exists_commuting_involutions_of_approx_lamplighter_of_one_le
    {A T : H →ₗ[ℂ] H} (hA : A ∈ unitary (H →ₗ[ℂ] H)) (hT : T ∈ unitary (H →ₗ[ℂ] H))
    {M : ℕ} (hM : 1 ≤ M) {ε : ℝ} (hA_sq : LinearMap.hsNorm (A ^ 2 - 1) ≤ ε)
    (hcomm : ∀ i : ℕ, i ≤ 2 * M → LinearMap.hsNorm
      ⁅A, (((⟨T, hT⟩ : unitary (H →ₗ[ℂ] H)) ^ (-(i : ℤ)) : unitary (H →ₗ[ℂ] H)) : H →ₗ[ℂ] H) *
        A * (((⟨T, hT⟩ : unitary (H →ₗ[ℂ] H)) ^ (i : ℤ) : unitary (H →ₗ[ℂ] H)) : H →ₗ[ℂ] H)⁆ ≤
        ε) :
    ∃ B : symmWindow M → (H →ₗ[ℂ] H),
      (∀ i, B i ∈ unitary (H →ₗ[ℂ] H) ∧ IsSelfAdjoint (B i) ∧ B i ^ 2 = 1) ∧
      (∀ i j, Commute (B i) (B j)) ∧
      LinearMap.hsNorm (A - B ⟨0, zero_mem_symmWindow M⟩) ^ 2 ≤ 25600 * (M : ℝ) ^ 2 * ε ^ 2 ∧
      (∀ i : symmWindow M, LinearMap.hsNorm
        ((((⟨T, hT⟩ : unitary (H →ₗ[ℂ] H)) ^ (-i.1) : unitary (H →ₗ[ℂ] H)) : H →ₗ[ℂ] H) * A *
          (((⟨T, hT⟩ : unitary (H →ₗ[ℂ] H)) ^ i.1 : unitary (H →ₗ[ℂ] H)) : H →ₗ[ℂ] H) - B i) ^ 2 ≤
          25600 * (M : ℝ) ^ 2 * ε ^ 2) ∧
      ∀ i : symmWindow (M - 1), LinearMap.hsNorm
        (star T * B ⟨i.1, symmWindow_mono (Nat.sub_le M 1) i.2⟩ * T -
          B ⟨i.1 + 1, add_one_mem_symmWindow hM i.2⟩) ^ 2 ≤ 25600 * (M : ℝ) ^ 2 * ε ^ 2 := by
  obtain ⟨B, h1, h2, h3, h4, h5⟩ :=
    exists_commuting_involutions_of_approx_lamplighter hA hT hA_sq hcomm
  have hM_real : (1 : ℝ) ≤ (M : ℝ) := Nat.one_le_cast.mpr hM
  have hscale : 6400 * ((M : ℝ) + 1) ^ 2 * ε ^ 2 ≤ 25600 * (M : ℝ) ^ 2 * ε ^ 2 := by
    nlinarith [show ((M : ℝ) + 1) ^ 2 ≤ 4 * (M : ℝ) ^ 2 by nlinarith, sq_nonneg ε]
  exact ⟨B, h1, h2, h3.trans hscale, fun i ↦ (h4 i).trans hscale, fun i ↦ (h5 hM i).trans hscale⟩

end LamplighterPreprocessing

end Papers.arxiv_2607_20135
