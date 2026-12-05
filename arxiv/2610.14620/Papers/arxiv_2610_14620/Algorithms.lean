module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Natalia Hajlasz, Christopher Musco,
   Jonathan Weare, Robert J. Webber, "Dimension-independent eigenvalue approximation for sparse
   matrices", arXiv:2610.14620, https://arxiv.org/abs/2610.14620. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.Lanczos
public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.Spectral
public import Papers.arxiv_2610_14620.Truncation

/-!
# Iterative Eigenvalue Algorithms and Support-Growth Properties

Formalizes the five eigenvalue approximation algorithms from `arXiv:2610.14620` together with
structural bridges:

- Unsparsified submatrix selection (`alg:greedy`): `supportExpandStep`, `greedySupportSeq`,
  `IsGreedySubmatrixOutput`, plus sparsity-growth bounds `card_supportExpandStep_le` and
  `greedySupportSeq_card_le`.
- Truncated / sparsified power method (`eq:deterministic`, `alg:sparsified`):
  `IsTruncatedPowerStep`, `IsTruncatedPowerSeq`, `IsSparsifiedPowerAlgSeq`, and equivalence
  `isTruncatedPowerStep_iff_normed`.
- Sparsified submatrix selection (`eq:recursion_1`--`eq:recursion_2`, `alg:sparsified_greedy`):
  `IsSparsifiedSubmatrixStep`, `IsSparsifiedSubmatrixSeq`, `IsTruncatedSubmatrixSeq`.
- Lanczos method (`alg:lanczos`): `lanczosEffDim`, `lanczosMatrixQ`, `lanczosMatrixT`,
  `IsLanczosOutput`, `lanczosEstimate`, `isLanczosOutput_lanczosEstimate`.
- Classical power method (`alg:power`): `powerMethodLoop`, `powerMethod`.

## Source correspondence

- `paper.tex` (`arXiv:2610.14620`):
  - Section 2.1 (`alg:greedy`, L175--189): `supportExpandStep`, `greedySupportSeq`,
    `IsGreedySubmatrixOutput`.
  - Section 2.2 (`eq:deterministic`, `eq:recursion_1`--`eq:recursion_2`, L265--336):
    `IsTruncatedPowerStep`, `IsTruncatedPowerSeq`, `IsSparsifiedSubmatrixStep`,
    `IsSparsifiedSubmatrixSeq`.
  - Section 3.1 (`alg:sparsified`, `alg:sparsified_greedy`, L460--495):
    `IsSparsifiedPowerAlgSeq`, `IsTruncatedSubmatrixSeq`.
  - Section 4.1 (`alg:lanczos`, L659--673): `lanczosEffDim`, `lanczosMatrixQ`,
    `lanczosMatrixT`, `IsLanczosOutput`, `lanczosEstimate`.
  - Section 4.2 (`alg:power`, L788--806): `powerMethodLoop`, `powerMethod`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2610_14620

open scoped InnerProductSpace Matrix

section Algorithms

variable {ι 𝕜 : Type*} [Fintype ι] [RCLike 𝕜]

/-! ### 1. Support Expansion and Greedy Submatrix Selection (`alg:greedy`) -/

/-- One step of neighbor support expansion: `S ∪ {k | ∃ j ∈ S, A k j ≠ 0}`. -/
noncomputable def supportExpandStep [DecidableEq ι] (A : Matrix ι ι 𝕜) (S : Finset ι) :
    Finset ι :=
  S ∪ @Finset.filter ι (fun k ↦ ∃ j ∈ S, A k j ≠ 0) (Classical.decPred _) Finset.univ

/-- Definitional expansion of `supportExpandStep`. -/
theorem supportExpandStep_def [DecidableEq ι] (A : Matrix ι ι 𝕜) (S : Finset ι) :
    supportExpandStep A S =
      S ∪ @Finset.filter ι (fun k ↦ ∃ j ∈ S, A k j ≠ 0) (Classical.decPred _) Finset.univ := by
  rfl

/-- Membership characterization for `supportExpandStep`. -/
@[simp, grind =]
theorem mem_supportExpandStep_iff [DecidableEq ι] (A : Matrix ι ι 𝕜) (S : Finset ι) (k : ι) :
    k ∈ supportExpandStep A S ↔ k ∈ S ∨ ∃ j ∈ S, A k j ≠ 0 := by
  classical
  simp [supportExpandStep_def]

/-- `S ⊆ supportExpandStep A S`. -/
theorem subset_supportExpandStep [DecidableEq ι] (A : Matrix ι ι 𝕜) (S : Finset ι) :
    S ⊆ supportExpandStep A S := fun _ hk ↦ (mem_supportExpandStep_iff A S _).mpr (Or.inl hk)

/-- Support expansion is monotone in `S`. -/
theorem supportExpandStep_mono [DecidableEq ι] (A : Matrix ι ι 𝕜) {S T : Finset ι}
    (hST : S ⊆ T) : supportExpandStep A S ⊆ supportExpandStep A T := by
  intro k hk
  rcases (mem_supportExpandStep_iff A S k).mp hk with hkS | ⟨j, hjS, hAkj⟩
  · exact (mem_supportExpandStep_iff A T k).mpr (Or.inl (hST hkS))
  · exact (mem_supportExpandStep_iff A T k).mpr (Or.inr ⟨j, hST hjS, hAkj⟩)

/-- Multiplying a vector supported on `S` by `A` yields a vector supported on
`supportExpandStep A S`. -/
theorem vecSupport_toEuclideanLin_subset [DecidableEq ι] (A : Matrix ι ι 𝕜) {S : Finset ι}
    {x : EuclideanSpace 𝕜 ι} (hx : vecSupport x ⊆ S) :
    vecSupport (A.toEuclideanLin x) ⊆ supportExpandStep A S := by
  intro k hk
  rw [mem_vecSupport_iff] at hk
  rw [mem_supportExpandStep_iff]
  right
  by_contra hnone
  push Not at hnone
  apply hk
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  by_cases hj : j ∈ S
  · simp [hnone j hj]
  · have hxj : x.ofLp j = 0 := by
      by_contra hne
      exact hj (hx ((mem_vecSupport_iff x j).mpr hne))
    simp [hxj]

/-- If every column of `A` has at most `s` nonzero entries, then `supportExpandStep A S` has
cardinality at most `S.card * (s + 1)`. -/
theorem card_supportExpandStep_le [DecidableEq ι] {A : Matrix ι ι 𝕜} {s : ℕ}
    (hA : HasMaxColRowNnz A s) (S : Finset ι) :
    (supportExpandStep A S).card ≤ S.card * (s + 1) := by
  classical
  have hsub : supportExpandStep A S ⊆
      S ∪ S.biUnion fun j ↦
        @Finset.filter ι (fun k ↦ A k j ≠ 0) (Classical.decPred _) Finset.univ := by
    intro k hk
    rcases (mem_supportExpandStep_iff A S k).mp hk with hkS | ⟨j, hjS, hAkj⟩
    · exact Finset.mem_union_left _ hkS
    · refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j, hjS, ?_⟩)
      simp [hAkj]
  have hcol : ∀ j : ι,
      (@Finset.filter ι (fun k ↦ A k j ≠ 0) (Classical.decPred _) Finset.univ).card ≤ s :=
    (hasMaxColRowNnz_def A s).mp hA |>.1
  calc
    (supportExpandStep A S).card
        ≤ (S ∪ S.biUnion fun j ↦
            @Finset.filter ι (fun k ↦ A k j ≠ 0) (Classical.decPred _) Finset.univ).card :=
          Finset.card_le_card hsub
    _ ≤ S.card + (S.biUnion fun j ↦
            @Finset.filter ι (fun k ↦ A k j ≠ 0) (Classical.decPred _) Finset.univ).card :=
          Finset.card_union_le _ _
    _ ≤ S.card + ∑ j ∈ S,
          (@Finset.filter ι (fun k ↦ A k j ≠ 0) (Classical.decPred _) Finset.univ).card :=
          Nat.add_le_add_left Finset.card_biUnion_le _
    _ ≤ S.card + ∑ _j ∈ S, s := Nat.add_le_add_left (Finset.sum_le_sum fun j _ ↦ hcol j) _
    _ = S.card * (s + 1) := by rw [Finset.sum_const, smul_eq_mul]; ring

/-- Sequence of active index sets in the unsparsified submatrix selection method. -/
noncomputable def greedySupportSeq [DecidableEq ι] (A : Matrix ι ι 𝕜) (S₀ : Finset ι) :
    ℕ → Finset ι
  | 0 => S₀
  | t + 1 => supportExpandStep A (greedySupportSeq A S₀ t)

@[simp, grind =]
theorem greedySupportSeq_zero [DecidableEq ι] (A : Matrix ι ι 𝕜) (S₀ : Finset ι) :
    greedySupportSeq A S₀ 0 = S₀ := by
  rfl

@[simp, grind =]
theorem greedySupportSeq_succ [DecidableEq ι] (A : Matrix ι ι 𝕜) (S₀ : Finset ι) (t : ℕ) :
    greedySupportSeq A S₀ (t + 1) = supportExpandStep A (greedySupportSeq A S₀ t) := by
  rfl

/-- `greedySupportSeq` is monotone in the iteration index `t`. -/
theorem greedySupportSeq_mono [DecidableEq ι] (A : Matrix ι ι 𝕜) (S₀ : Finset ι) {t₁ t₂ : ℕ}
    (ht : t₁ ≤ t₂) : greedySupportSeq A S₀ t₁ ⊆ greedySupportSeq A S₀ t₂ := by
  induction ht with
  | refl => exact Finset.Subset.rfl
  | step _ ih => exact ih.trans (subset_supportExpandStep A _)

/-- Cardinality growth bound `(greedySupportSeq A S₀ t).card ≤ S₀.card * (s + 1) ^ t`. -/
theorem greedySupportSeq_card_le [DecidableEq ι] {A : Matrix ι ι 𝕜} {s : ℕ}
    (hA : HasMaxColRowNnz A s) (S₀ : Finset ι) (t : ℕ) :
    (greedySupportSeq A S₀ t).card ≤ S₀.card * (s + 1) ^ t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [greedySupportSeq_succ, pow_succ, ← mul_assoc]
    exact (card_supportExpandStep_le hA _).trans (Nat.mul_le_mul_right (s + 1) ih)

/-- Any Krylov power `(A.toEuclideanLin ^ t) x₀` has support contained in
`greedySupportSeq A (vecSupport x₀) t`. -/
theorem vecSupport_pow_toEuclideanLin_subset [DecidableEq ι] (A : Matrix ι ι 𝕜)
    (x₀ : EuclideanSpace 𝕜 ι) (t : ℕ) :
    vecSupport ((A.toEuclideanLin ^ t) x₀) ⊆ greedySupportSeq A (vecSupport x₀) t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ', Module.End.mul_eq_comp, LinearMap.comp_apply, greedySupportSeq_succ]
    exact vecSupport_toEuclideanLin_subset A ih

/-- An output `(λ̂₁, v̂₁) = (λ̃₁, I(·, S_q) ṽ₁)` of the unsparsified submatrix selection method
(`alg:greedy`) at depth `q`, where `(λ̃₁, ṽ₁)` is a leading eigenpair of `A(S_q, S_q)`. -/
def IsGreedySubmatrixOutput [DecidableEq ι] (A : Matrix ι ι 𝕜) (hA : A.IsHermitian)
    (S₀ : Finset ι) (q : ℕ) (lamHat : ℝ) (vHat : EuclideanSpace 𝕜 ι) : Prop :=
  let S := greedySupportSeq A S₀ q
  ∃ vTilde : EuclideanSpace 𝕜 S,
    IsLeadingEigenpair (A.finsetPrincipalSubmatrix S)
      (hA.finsetPrincipalSubmatrix S) lamHat vTilde ∧
    vHat = embedVec S vTilde

/-- Definitional expansion of `IsGreedySubmatrixOutput`. -/
theorem isGreedySubmatrixOutput_def [DecidableEq ι] (A : Matrix ι ι 𝕜) (hA : A.IsHermitian)
    (S₀ : Finset ι) (q : ℕ) (lamHat : ℝ) (vHat : EuclideanSpace 𝕜 ι) :
    IsGreedySubmatrixOutput A hA S₀ q lamHat vHat ↔
      let S := greedySupportSeq A S₀ q
      ∃ vTilde : EuclideanSpace 𝕜 S,
        IsLeadingEigenpair (A.finsetPrincipalSubmatrix S)
          (hA.finsetPrincipalSubmatrix S) lamHat vTilde ∧
        vHat = embedVec S vTilde := by
  rfl

/-- Any output vector `vHat` of `alg:greedy` at depth `q` is supported inside
`greedySupportSeq A S₀ q`. -/
theorem vecSupport_of_isGreedySubmatrixOutput [DecidableEq ι] {A : Matrix ι ι 𝕜}
    {hA : A.IsHermitian} {S₀ : Finset ι} {q : ℕ} {lamHat : ℝ} {vHat : EuclideanSpace 𝕜 ι}
    (hout : IsGreedySubmatrixOutput A hA S₀ q lamHat vHat) :
    vecSupport vHat ⊆ greedySupportSeq A S₀ q := by
  rw [isGreedySubmatrixOutput_def] at hout
  obtain ⟨vTilde, -, rfl⟩ := hout
  exact vecSupport_embedVec_subset _ vTilde

private lemma isLeadingEigenpair_embedPrincipalSubmatrix_of_finset [DecidableEq ι]
    {A : Matrix ι ι 𝕜} (hA : A.IsHermitian) (S : Finset ι) {lamHat : ℝ}
    {vTilde : EuclideanSpace 𝕜 S}
    (hvTilde : IsLeadingEigenpair (A.finsetPrincipalSubmatrix S)
      (hA.finsetPrincipalSubmatrix S) lamHat vTilde) :
    IsLeadingEigenpair (embedPrincipalSubmatrix A S)
      (embedPrincipalSubmatrix_isHermitian hA S) lamHat (embedVec S vTilde) := by
  have hvT_eig := ((isLeadingEigenpair_def _ _ _ _).mp hvTilde).1
  rw [isEigenpair_def] at hvT_eig
  rw [isLeadingEigenpair_def, isEigenpair_def]
  refine ⟨⟨by rw [norm_embedVec, hvT_eig.1], ?_⟩, fun i ↦ ?_⟩
  · rw [toEuclideanLin_embedPrincipalSubmatrix_embedVec, hvT_eig.2, embedVec_smul]
  · let hE := embedPrincipalSubmatrix_isHermitian hA S
    have hnorm : ‖(embedPrincipalSubmatrix A S).toEuclideanLin (hE.eigenvectorBasis i)‖ =
        |hE.eigenvalues i| := by
      have hmul : (embedPrincipalSubmatrix A S).toEuclideanLin (hE.eigenvectorBasis i) =
          (hE.eigenvalues i : 𝕜) • hE.eigenvectorBasis i := by
        apply WithLp.ofLp_injective 2
        simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply, RCLike.real_smul_eq_coe_smul] using
          hE.mulVec_eigenvectorBasis i
      rw [hmul, norm_smul, hE.eigenvectorBasis.norm_eq_one i, mul_one, RCLike.norm_ofReal]
    rw [← hnorm]
    let u := hE.eigenvectorBasis i
    have hsub_norm : ‖subvec u S‖ ≤ 1 := by
      have hsq : ‖subvec u S‖ ^ 2 ≤ ‖u‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        simp only [subvec_apply]
        rw [Finset.sum_coe_sort S (fun j ↦ ‖u.ofLp j‖ ^ 2)]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun _ _ _ ↦ sq_nonneg _
      have hu1 : ‖u‖ = 1 := hE.eigenvectorBasis.norm_eq_one i
      rw [hu1, one_pow] at hsq
      nlinarith [norm_nonneg (subvec u S)]
    have hlin_eq : (embedPrincipalSubmatrix A S).toEuclideanLin u =
        embedVec S ((A.finsetPrincipalSubmatrix S).toEuclideanLin (subvec u S)) := by
      ext k
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        embedPrincipalSubmatrix_apply]
      by_cases hk : k ∈ S
      · rw [embedVec_apply_mem _ hk]
        calc
          ∑ j : ι, (if k ∈ S ∧ j ∈ S then A k j else 0) * u.ofLp j
              = ∑ j ∈ S, A k j * u.ofLp j := by
                rw [← Finset.sum_subset (Finset.subset_univ S) (fun j _ hj ↦ by simp [hj])]
                refine Finset.sum_congr rfl fun j hj ↦ by simp [hk, hj]
          _ = ∑ j ∈ S.attach, A k j.1 * (subvec u S).ofLp j := by
                rw [← Finset.sum_attach (s := S)]
                refine Finset.sum_congr rfl fun j _ ↦ by simp
          _ = ((A.finsetPrincipalSubmatrix S).toEuclideanLin (subvec u S)).ofLp ⟨k, hk⟩ := by
                simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
                  Matrix.finsetPrincipalSubmatrix_apply]
      · rw [embedVec_apply_notMem _ hk]
        exact Finset.sum_eq_zero fun j _ ↦ by simp [hk]
    have hsub_bd : ‖(A.finsetPrincipalSubmatrix S).toEuclideanLin (subvec u S)‖ ≤
        |lamHat| * ‖subvec u S‖ := by
      let hS := hA.finsetPrincipalSubmatrix S
      have hAb : ∀ r : S, (A.finsetPrincipalSubmatrix S).toEuclideanLin (hS.eigenvectorBasis r) =
          (hS.eigenvalues r : 𝕜) • hS.eigenvectorBasis r := fun r ↦ by
        apply WithLp.ofLp_injective 2
        simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply, RCLike.real_smul_eq_coe_smul] using
          hS.mulVec_eigenvectorBasis r
      have hx : (A.finsetPrincipalSubmatrix S).toEuclideanLin (subvec u S) =
          ∑ r : S, ((hS.eigenvalues r : 𝕜) * ⟪hS.eigenvectorBasis r, subvec u S⟫_𝕜) •
            hS.eigenvectorBasis r := by
        conv_lhs => rw [← hS.eigenvectorBasis.sum_repr' (subvec u S)]
        rw [map_sum]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [map_smul, hAb r, smul_smul, mul_comm]
      have hsq : ‖(A.finsetPrincipalSubmatrix S).toEuclideanLin (subvec u S)‖ ^ 2 ≤
          (|lamHat| * ‖subvec u S‖) ^ 2 := by
        rw [← hS.eigenvectorBasis.sum_sq_norm_inner_right]
        have hcoeff : ∀ r : S,
            ‖⟪hS.eigenvectorBasis r,
                (A.finsetPrincipalSubmatrix S).toEuclideanLin (subvec u S)⟫_𝕜‖ ^ 2 =
              hS.eigenvalues r ^ 2 * ‖⟪hS.eigenvectorBasis r, subvec u S⟫_𝕜‖ ^ 2 := fun r ↦ by
          rw [hx, inner_sum]
          have hinner : ∑ j : S, ⟪hS.eigenvectorBasis r,
              ((hS.eigenvalues j : 𝕜) * ⟪hS.eigenvectorBasis j, subvec u S⟫_𝕜) •
                hS.eigenvectorBasis j⟫_𝕜 =
              (hS.eigenvalues r : 𝕜) * ⟪hS.eigenvectorBasis r, subvec u S⟫_𝕜 := by
            simp_rw [inner_smul_right, hS.eigenvectorBasis.inner_eq_ite, mul_ite, mul_one, mul_zero,
              Finset.sum_ite_eq, Finset.mem_univ, ite_true]
          rw [hinner, norm_mul, mul_pow, RCLike.norm_ofReal, sq_abs]
        simp_rw [hcoeff]
        have hbd := ((isLeadingEigenpair_def _ _ _ _).mp hvTilde).2
        calc
          ∑ r : S, hS.eigenvalues r ^ 2 * ‖⟪hS.eigenvectorBasis r, subvec u S⟫_𝕜‖ ^ 2
              ≤ ∑ r : S, lamHat ^ 2 * ‖⟪hS.eigenvectorBasis r, subvec u S⟫_𝕜‖ ^ 2 := by
                refine Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
                rw [← sq_abs (hS.eigenvalues r), ← sq_abs lamHat]
                exact sq_le_sq' (by linarith [abs_nonneg (hS.eigenvalues r), abs_nonneg lamHat])
                  (hbd r)
          _ = lamHat ^ 2 * ∑ r : S, ‖⟪hS.eigenvectorBasis r, subvec u S⟫_𝕜‖ ^ 2 := by
                rw [← Finset.mul_sum]
          _ = lamHat ^ 2 * ‖subvec u S‖ ^ 2 := by rw [hS.eigenvectorBasis.sum_sq_norm_inner_right]
          _ = (|lamHat| * ‖subvec u S‖) ^ 2 := by rw [mul_pow, sq_abs]
      exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (abs_nonneg _) (norm_nonneg _))).mp hsq
    calc
      ‖(embedPrincipalSubmatrix A S).toEuclideanLin u‖
          = ‖embedVec S ((A.finsetPrincipalSubmatrix S).toEuclideanLin (subvec u S))‖ := by
            rw [hlin_eq]
      _ = ‖(A.finsetPrincipalSubmatrix S).toEuclideanLin (subvec u S)‖ := norm_embedVec S _
      _ ≤ |lamHat| * ‖subvec u S‖ := hsub_bd
      _ ≤ |lamHat| * 1 := mul_le_mul_of_nonneg_left hsub_norm (abs_nonneg _)
      _ = |lamHat| := mul_one _

/-- Any output `(lamHat, vHat)` of `alg:greedy` is a leading eigenpair of the zero-padded
principal submatrix `embedPrincipalSubmatrix A (greedySupportSeq A S₀ q)` (`alg:greedy`, L187). -/
theorem isGreedySubmatrixOutput_isLeadingEigenpair_embedPrincipalSubmatrix [DecidableEq ι]
    {A : Matrix ι ι 𝕜} {hA : A.IsHermitian} {S₀ : Finset ι} {q : ℕ} {lamHat : ℝ}
    {vHat : EuclideanSpace 𝕜 ι} (hout : IsGreedySubmatrixOutput A hA S₀ q lamHat vHat) :
    IsLeadingEigenpair (embedPrincipalSubmatrix A (greedySupportSeq A S₀ q))
      (embedPrincipalSubmatrix_isHermitian hA (greedySupportSeq A S₀ q)) lamHat vHat := by
  rw [isGreedySubmatrixOutput_def] at hout
  obtain ⟨vTilde, hvTilde, rfl⟩ := hout
  exact isLeadingEigenpair_embedPrincipalSubmatrix_of_finset hA (greedySupportSeq A S₀ q) hvTilde

/-- Whenever `greedySupportSeq A S₀ q` is nonempty, `alg:greedy` admits a valid output
`(lamHat, vHat)` satisfying `IsGreedySubmatrixOutput A hA S₀ q lamHat vHat`. -/
theorem exists_isGreedySubmatrixOutput [DecidableEq ι] (A : Matrix ι ι 𝕜) (hA : A.IsHermitian)
    {S₀ : Finset ι} (hS₀ : S₀.Nonempty) (q : ℕ) :
    ∃ (lamHat : ℝ) (vHat : EuclideanSpace 𝕜 ι),
      IsGreedySubmatrixOutput A hA S₀ q lamHat vHat := by
  have hS : (greedySupportSeq A S₀ q).Nonempty := by
    induction q with
    | zero => simpa using hS₀
    | succ q ih =>
      rw [greedySupportSeq_succ]
      exact ih.mono (subset_supportExpandStep A _)
  let S := greedySupportSeq A S₀ q
  have : Nonempty S := hS.to_subtype
  let hS_herm := hA.finsetPrincipalSubmatrix S
  have hex := Finset.exists_max_image Finset.univ
    (fun i : S ↦ |hS_herm.eigenvalues i|) Finset.univ_nonempty
  let i₀ := Classical.choose hex
  refine ⟨hS_herm.eigenvalues i₀, embedVec S (hS_herm.eigenvectorBasis i₀),
    hS_herm.eigenvectorBasis i₀, ?_, rfl⟩
  rw [isLeadingEigenpair_def, isEigenpair_def]
  refine ⟨⟨hS_herm.eigenvectorBasis.norm_eq_one i₀, ?_⟩, fun j ↦ ?_⟩
  · apply WithLp.ofLp_injective 2
    simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply, RCLike.real_smul_eq_coe_smul] using
      hS_herm.mulVec_eigenvectorBasis i₀
  · exact (Classical.choose_spec hex).2 j (Finset.mem_univ j)

/-! ### 2. Truncated / Sparsified Power Method (`eq:deterministic`, `alg:sparsified`) -/

/-- One step of the deterministically truncated power method (`eq:deterministic`), allowing
arbitrary tie-breaking in `ψ_m`. -/
def IsTruncatedPowerStep [DecidableEq ι] (A : Matrix ι ι 𝕜) (m : ℕ)
    (x x' : EuclideanSpace 𝕜 ι) : Prop :=
  ∃ z : EuclideanSpace 𝕜 ι, IsTopKTruncation m (A.toEuclideanLin x) z ∧ x' = (‖z‖ : 𝕜)⁻¹ • z

/-- Definitional expansion of `IsTruncatedPowerStep`. -/
theorem isTruncatedPowerStep_def [DecidableEq ι] (A : Matrix ι ι 𝕜) (m : ℕ)
    (x x' : EuclideanSpace 𝕜 ι) :
    IsTruncatedPowerStep A m x x' ↔
      ∃ z : EuclideanSpace 𝕜 ι,
        IsTopKTruncation m (A.toEuclideanLin x) z ∧ x' = (‖z‖ : 𝕜)⁻¹ • z := by
  rfl

/-- A sequence `(x_t)` generated by the truncated power method starting at `x₀`. -/
def IsTruncatedPowerSeq [DecidableEq ι] (A : Matrix ι ι 𝕜) (m : ℕ) (x₀ : EuclideanSpace 𝕜 ι)
    (x : ℕ → EuclideanSpace 𝕜 ι) : Prop :=
  x 0 = x₀ ∧ ∀ t : ℕ, IsTruncatedPowerStep A m (x t) (x (t + 1))

/-- Definitional expansion of `IsTruncatedPowerSeq`. -/
theorem isTruncatedPowerSeq_def [DecidableEq ι] (A : Matrix ι ι 𝕜) (m : ℕ)
    (x₀ : EuclideanSpace 𝕜 ι) (x : ℕ → EuclideanSpace 𝕜 ι) :
    IsTruncatedPowerSeq A m x₀ x ↔
      x 0 = x₀ ∧ ∀ t : ℕ, IsTruncatedPowerStep A m (x t) (x (t + 1)) := by
  rfl

/-- Concrete deterministic realization of the truncated power sequence (`eq:deterministic`) using
`topKTruncate`. -/
noncomputable def truncatedPowerSeq [DecidableEq ι] (A : Matrix ι ι 𝕜) (m : ℕ)
    (x₀ : EuclideanSpace 𝕜 ι) : ℕ → EuclideanSpace 𝕜 ι
  | 0 => x₀
  | t + 1 =>
    let z := topKTruncate m (A.toEuclideanLin (truncatedPowerSeq A m x₀ t))
    (‖z‖ : 𝕜)⁻¹ • z

/-- `truncatedPowerSeq A m x₀` satisfies `IsTruncatedPowerSeq A m x₀`. -/
theorem isTruncatedPowerSeq_truncatedPowerSeq [DecidableEq ι] (A : Matrix ι ι 𝕜) (m : ℕ)
    (x₀ : EuclideanSpace 𝕜 ι) :
    IsTruncatedPowerSeq A m x₀ (truncatedPowerSeq A m x₀) := by
  rw [isTruncatedPowerSeq_def]
  refine ⟨rfl, fun t ↦ ?_⟩
  rw [isTruncatedPowerStep_def]
  exact ⟨topKTruncate m (A.toEuclideanLin (truncatedPowerSeq A m x₀ t)),
    isTopKTruncation_topKTruncate m _, rfl⟩

/-- A sequence `(x_t)` generated by the sparsified power method with normalization before
truncation, matching `alg:sparsified` (`y_t ← A x_{t-1}/‖A x_{t-1}‖`, `z_t ← ψ_m(y_t)`,
`x_t ← z_t/‖z_t‖`). -/
def IsSparsifiedPowerAlgSeq [DecidableEq ι] (A : Matrix ι ι 𝕜) (m : ℕ)
    (x₀ : EuclideanSpace 𝕜 ι) (x : ℕ → EuclideanSpace 𝕜 ι) : Prop :=
  x 0 = x₀ ∧ ∀ t : ℕ,
    let y := (‖A.toEuclideanLin (x t)‖ : 𝕜)⁻¹ • A.toEuclideanLin (x t)
    ∃ z : EuclideanSpace 𝕜 ι, IsTopKTruncation m y z ∧ x (t + 1) = (‖z‖ : 𝕜)⁻¹ • z

/-- Definitional expansion of `IsSparsifiedPowerAlgSeq`. -/
theorem isSparsifiedPowerAlgSeq_def [DecidableEq ι] (A : Matrix ι ι 𝕜) (m : ℕ)
    (x₀ : EuclideanSpace 𝕜 ι) (x : ℕ → EuclideanSpace 𝕜 ι) :
    IsSparsifiedPowerAlgSeq A m x₀ x ↔
      x 0 = x₀ ∧ ∀ t : ℕ,
        let y := (‖A.toEuclideanLin (x t)‖ : 𝕜)⁻¹ • A.toEuclideanLin (x t)
        ∃ z : EuclideanSpace 𝕜 ι, IsTopKTruncation m y z ∧ x (t + 1) = (‖z‖ : 𝕜)⁻¹ • z := by
  rfl

/-- Concrete deterministic realization of `alg:sparsified` using `topKTruncate`. -/
noncomputable def sparsifiedPowerAlgSeq [DecidableEq ι] (A : Matrix ι ι 𝕜) (m : ℕ)
    (x₀ : EuclideanSpace 𝕜 ι) : ℕ → EuclideanSpace 𝕜 ι
  | 0 => x₀
  | t + 1 =>
    let cur := sparsifiedPowerAlgSeq A m x₀ t
    let y := (‖A.toEuclideanLin cur‖ : 𝕜)⁻¹ • A.toEuclideanLin cur
    let z := topKTruncate m y
    (‖z‖ : 𝕜)⁻¹ • z

/-- `sparsifiedPowerAlgSeq A m x₀` satisfies `IsSparsifiedPowerAlgSeq A m x₀`. -/
theorem isSparsifiedPowerAlgSeq_sparsifiedPowerAlgSeq [DecidableEq ι] (A : Matrix ι ι 𝕜) (m : ℕ)
    (x₀ : EuclideanSpace 𝕜 ι) :
    IsSparsifiedPowerAlgSeq A m x₀ (sparsifiedPowerAlgSeq A m x₀) := by
  rw [isSparsifiedPowerAlgSeq_def]
  refine ⟨rfl, fun t ↦ ?_⟩
  dsimp only [sparsifiedPowerAlgSeq]
  exact ⟨topKTruncate m _, isTopKTruncation_topKTruncate m _, rfl⟩

/-- Whenever `A x ≠ 0`, one step of `eq:deterministic` (`IsTruncatedPowerStep`) is equivalent to
one step of `alg:sparsified` (normalizing before truncating). -/
theorem isTruncatedPowerStep_iff_normed [DecidableEq ι] (A : Matrix ι ι 𝕜) (m : ℕ)
    {x x' : EuclideanSpace 𝕜 ι} (hAx : A.toEuclideanLin x ≠ 0) :
    IsTruncatedPowerStep A m x x' ↔
      ∃ z : EuclideanSpace 𝕜 ι,
        IsTopKTruncation m ((‖A.toEuclideanLin x‖ : 𝕜)⁻¹ • A.toEuclideanLin x) z ∧
        x' = (‖z‖ : 𝕜)⁻¹ • z := by
  have hr : 0 < ‖A.toEuclideanLin x‖ := norm_pos_iff.mpr hAx
  have hrinv : 0 < ‖A.toEuclideanLin x‖⁻¹ := inv_pos.mpr hr
  constructor
  · rintro ⟨z, hz, rfl⟩
    refine ⟨((‖A.toEuclideanLin x‖⁻¹ : ℝ) : 𝕜) • z, ?_, ?_⟩
    · have hz' := hz.smul_pos hrinv
      simpa [RCLike.ofReal_inv] using hz'
    · by_cases hz0 : z = 0
      · simp [hz0]
      · have hnz : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz0
        have hnr : ‖A.toEuclideanLin x‖ ≠ 0 := hr.ne'
        have hnorm : ‖((‖A.toEuclideanLin x‖⁻¹ : ℝ) : 𝕜) • z‖ =
            ‖A.toEuclideanLin x‖⁻¹ * ‖z‖ := by
          rw [norm_smul, RCLike.norm_ofReal, abs_of_pos hrinv]
        rw [hnorm, smul_smul, ← RCLike.ofReal_inv, ← RCLike.ofReal_inv, ← RCLike.ofReal_mul]
        congr 1
        apply RCLike.ofReal_inj.mpr
        field_simp [hnz, hnr]
  · rintro ⟨z, hz, rfl⟩
    refine ⟨((‖A.toEuclideanLin x‖ : ℝ) : 𝕜) • z, ?_, ?_⟩
    · have hz' := hz.smul_pos hr
      have hmul : ((‖A.toEuclideanLin x‖ : ℝ) : 𝕜) •
          ((‖A.toEuclideanLin x‖ : 𝕜)⁻¹ • A.toEuclideanLin x) = A.toEuclideanLin x := by
        rw [smul_smul, mul_inv_cancel₀ (RCLike.ofReal_ne_zero.mpr hr.ne'), one_smul]
      simpa [hmul] using hz'
    · by_cases hz0 : z = 0
      · simp [hz0]
      · have hnz : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz0
        have hnr : ‖A.toEuclideanLin x‖ ≠ 0 := hr.ne'
        have hnorm : ‖((‖A.toEuclideanLin x‖ : ℝ) : 𝕜) • z‖ =
            ‖A.toEuclideanLin x‖ * ‖z‖ := by
          rw [norm_smul, RCLike.norm_ofReal, abs_of_pos hr]
        rw [hnorm, smul_smul, ← RCLike.ofReal_inv, ← RCLike.ofReal_inv, ← RCLike.ofReal_mul]
        congr 1
        apply RCLike.ofReal_inj.mpr
        field_simp [hnz, hnr]

/-! ### 3. Sparsified Submatrix Selection (`eq:recursion_1`--`eq:recursion_2`,
`alg:sparsified_greedy`) -/

/-- One step of the sparsified submatrix selection method (`eq:recursion_1`--`eq:recursion_2`):
restrict to `supp(x)`, expand once via `supportExpandStep`, and take `I(·, S') x̃` for a
leading unit eigenvector `x̃` of `A(S', S')`. -/
def IsSparsifiedSubmatrixStep [DecidableEq ι] (A : Matrix ι ι 𝕜) (hA : A.IsHermitian)
    (x x' : EuclideanSpace 𝕜 ι) : Prop :=
  let S := supportExpandStep A (vecSupport x)
  ∃ (lam : ℝ) (xTilde : EuclideanSpace 𝕜 S),
    IsLeadingEigenpair (A.finsetPrincipalSubmatrix S) (hA.finsetPrincipalSubmatrix S) lam xTilde ∧
    x' = embedVec S xTilde

/-- Definitional expansion of `IsSparsifiedSubmatrixStep`. -/
theorem isSparsifiedSubmatrixStep_def [DecidableEq ι] (A : Matrix ι ι 𝕜) (hA : A.IsHermitian)
    (x x' : EuclideanSpace 𝕜 ι) :
    IsSparsifiedSubmatrixStep A hA x x' ↔
      let S := supportExpandStep A (vecSupport x)
      ∃ (lam : ℝ) (xTilde : EuclideanSpace 𝕜 S),
        IsLeadingEigenpair (A.finsetPrincipalSubmatrix S)
          (hA.finsetPrincipalSubmatrix S) lam xTilde ∧
        x' = embedVec S xTilde := by
  rfl

/-- Any step `IsSparsifiedSubmatrixStep A hA x x'` produces a leading eigenpair of the zero-padded
principal submatrix `embedPrincipalSubmatrix A (supportExpandStep A (vecSupport x))`
(`paper.tex` L335). -/
theorem isSparsifiedSubmatrixStep_isLeadingEigenpair_embedPrincipalSubmatrix [DecidableEq ι]
    {A : Matrix ι ι 𝕜} {hA : A.IsHermitian} {x x' : EuclideanSpace 𝕜 ι}
    (hstep : IsSparsifiedSubmatrixStep A hA x x') :
    ∃ lam : ℝ, IsLeadingEigenpair
      (embedPrincipalSubmatrix A (supportExpandStep A (vecSupport x)))
      (embedPrincipalSubmatrix_isHermitian hA (supportExpandStep A (vecSupport x))) lam x' := by
  rw [isSparsifiedSubmatrixStep_def] at hstep
  obtain ⟨lam, xTilde, hxTilde, rfl⟩ := hstep
  exact ⟨lam, isLeadingEigenpair_embedPrincipalSubmatrix_of_finset hA
    (supportExpandStep A (vecSupport x)) hxTilde⟩

/-- A sequence `(x_t)` generated by the sparsified submatrix selection method from `x₀`. -/
def IsSparsifiedSubmatrixSeq [DecidableEq ι] (A : Matrix ι ι 𝕜) (hA : A.IsHermitian)
    (x₀ : EuclideanSpace 𝕜 ι) (x : ℕ → EuclideanSpace 𝕜 ι) : Prop :=
  x 0 = x₀ ∧ ∀ t : ℕ, IsSparsifiedSubmatrixStep A hA (x t) (x (t + 1))

/-- Definitional expansion of `IsSparsifiedSubmatrixSeq`. -/
theorem isSparsifiedSubmatrixSeq_def [DecidableEq ι] (A : Matrix ι ι 𝕜) (hA : A.IsHermitian)
    (x₀ : EuclideanSpace 𝕜 ι) (x : ℕ → EuclideanSpace 𝕜 ι) :
    IsSparsifiedSubmatrixSeq A hA x₀ x ↔
      x 0 = x₀ ∧ ∀ t : ℕ, IsSparsifiedSubmatrixStep A hA (x t) (x (t + 1)) := by
  rfl

/-- A sequence `(x_t)` and eigenvalue estimates `(λ_t)` generated by `alg:sparsified_greedy`
(truncating `A x_{t-1}/‖A x_{t-1}‖` to `m` entries before principal-submatrix diagonalization). -/
def IsTruncatedSubmatrixSeq [DecidableEq ι] (A : Matrix ι ι 𝕜) (hA : A.IsHermitian) (m : ℕ)
    (x₀ : EuclideanSpace 𝕜 ι) (lam : ℕ → ℝ) (x : ℕ → EuclideanSpace 𝕜 ι) : Prop :=
  x 0 = x₀ ∧ ∀ t : ℕ,
    let y := (‖A.toEuclideanLin (x t)‖ : 𝕜)⁻¹ • A.toEuclideanLin (x t)
    ∃ z : EuclideanSpace 𝕜 ι, IsTopKTruncation m y z ∧
      let S := vecSupport z
      ∃ xTilde : EuclideanSpace 𝕜 S,
        IsLeadingEigenpair (A.finsetPrincipalSubmatrix S)
          (hA.finsetPrincipalSubmatrix S) (lam (t + 1)) xTilde ∧
        x (t + 1) = embedVec S xTilde

/-- Definitional expansion of `IsTruncatedSubmatrixSeq`. -/
theorem isTruncatedSubmatrixSeq_def [DecidableEq ι] (A : Matrix ι ι 𝕜) (hA : A.IsHermitian)
    (m : ℕ) (x₀ : EuclideanSpace 𝕜 ι) (lam : ℕ → ℝ) (x : ℕ → EuclideanSpace 𝕜 ι) :
    IsTruncatedSubmatrixSeq A hA m x₀ lam x ↔
      x 0 = x₀ ∧ ∀ t : ℕ,
        let y := (‖A.toEuclideanLin (x t)‖ : 𝕜)⁻¹ • A.toEuclideanLin (x t)
        ∃ z : EuclideanSpace 𝕜 ι, IsTopKTruncation m y z ∧
          let S := vecSupport z
          ∃ xTilde : EuclideanSpace 𝕜 S,
            IsLeadingEigenpair (A.finsetPrincipalSubmatrix S)
              (hA.finsetPrincipalSubmatrix S) (lam (t + 1)) xTilde ∧
            x (t + 1) = embedVec S xTilde := by
  rfl

/-- Every iterate `(lam (t + 1), x (t + 1))` of `alg:sparsified_greedy` (`IsTruncatedSubmatrixSeq`)
is a leading eigenpair of `embedPrincipalSubmatrix A S` for an active index set `S` of
cardinality at most `m` containing `vecSupport (x (t + 1))` (`paper.tex` L490--491). -/
theorem isTruncatedSubmatrixSeq_isLeadingEigenpair_embedPrincipalSubmatrix [DecidableEq ι]
    {A : Matrix ι ι 𝕜} {hA : A.IsHermitian} {m : ℕ} {x₀ : EuclideanSpace 𝕜 ι}
    {lam : ℕ → ℝ} {x : ℕ → EuclideanSpace 𝕜 ι}
    (hx : IsTruncatedSubmatrixSeq A hA m x₀ lam x) (t : ℕ) :
    ∃ S : Finset ι, S.card ≤ m ∧ vecSupport (x (t + 1)) ⊆ S ∧
      IsLeadingEigenpair (embedPrincipalSubmatrix A S)
        (embedPrincipalSubmatrix_isHermitian hA S) (lam (t + 1)) (x (t + 1)) := by
  rw [isTruncatedSubmatrixSeq_def] at hx
  obtain ⟨z, hz, xTilde, hxTilde, hxt⟩ := hx.2 t
  refine ⟨vecSupport z, ?_, ?_, ?_⟩
  · simpa [vecNnz_def] using hz.vecNnz_le
  · rw [hxt]
    exact vecSupport_embedVec_subset _ xTilde
  · rw [hxt]
    exact isLeadingEigenpair_embedPrincipalSubmatrix_of_finset hA (vecSupport z) hxTilde

/-! ### 4. Lanczos Method (`alg:lanczos`) and Classical Power Method (`alg:power`) -/

/-- Effective Lanczos basis dimension `min (q + 1) (A.krylovBreakdownIdx x₀)` at Krylov depth
`q`, accounting for early invariant breakdown in `alg:lanczos`. -/
noncomputable def lanczosEffDim [DecidableEq ι] (A : Matrix ι ι 𝕜) (x₀ : EuclideanSpace 𝕜 ι)
    (q : ℕ) : ℕ :=
  min (q + 1) (Matrix.krylovBreakdownIdx A x₀)

/-- Definitional expansion of `lanczosEffDim`. -/
theorem lanczosEffDim_def [DecidableEq ι] (A : Matrix ι ι 𝕜) (x₀ : EuclideanSpace 𝕜 ι) (q : ℕ) :
    lanczosEffDim A x₀ q = min (q + 1) (Matrix.krylovBreakdownIdx A x₀) := by
  rfl

/-- When `x₀ ≠ 0`, `1 ≤ lanczosEffDim A x₀ q`. -/
theorem one_le_lanczosEffDim [DecidableEq ι] (A : Matrix ι ι 𝕜) {x₀ : EuclideanSpace 𝕜 ι}
    (hx₀ : x₀ ≠ 0) (q : ℕ) : 1 ≤ lanczosEffDim A x₀ q := by
  have hbd : 1 ≤ Matrix.krylovBreakdownIdx A x₀ :=
    Nat.pos_of_ne_zero (mt (Matrix.krylovBreakdownIdx_eq_zero_iff A x₀).mp hx₀)
  exact le_min (Nat.succ_pos q) hbd

/-- `lanczosEffDim A x₀ q ≤ A.krylovBreakdownIdx x₀`. -/
theorem lanczosEffDim_le_krylovBreakdownIdx [DecidableEq ι] (A : Matrix ι ι 𝕜)
    (x₀ : EuclideanSpace 𝕜 ι) (q : ℕ) :
    lanczosEffDim A x₀ q ≤ Matrix.krylovBreakdownIdx A x₀ :=
  min_le_right _ _

/-- The Lanczos orthonormal basis matrix `Q = lanczosQ A x₀ k_eff`. -/
noncomputable def lanczosMatrixQ [DecidableEq ι] (A : Matrix ι ι 𝕜) (x₀ : EuclideanSpace 𝕜 ι)
    (q : ℕ) : Matrix ι (Fin (lanczosEffDim A x₀ q)) 𝕜 :=
  Matrix.lanczosQ A x₀ (lanczosEffDim A x₀ q)

/-- Definitional expansion of `lanczosMatrixQ`. -/
theorem lanczosMatrixQ_def [DecidableEq ι] (A : Matrix ι ι 𝕜) (x₀ : EuclideanSpace 𝕜 ι)
    (q : ℕ) : lanczosMatrixQ A x₀ q = Matrix.lanczosQ A x₀ (lanczosEffDim A x₀ q) := by
  rfl

/-- The Lanczos projected tridiagonal matrix `T = lanczosT A x₀ k_eff`. -/
noncomputable def lanczosMatrixT [DecidableEq ι] (A : Matrix ι ι 𝕜) (x₀ : EuclideanSpace 𝕜 ι)
    (q : ℕ) : Matrix (Fin (lanczosEffDim A x₀ q)) (Fin (lanczosEffDim A x₀ q)) 𝕜 :=
  Matrix.lanczosT A x₀ (lanczosEffDim A x₀ q)

/-- Definitional expansion of `lanczosMatrixT`. -/
theorem lanczosMatrixT_def [DecidableEq ι] (A : Matrix ι ι 𝕜) (x₀ : EuclideanSpace 𝕜 ι)
    (q : ℕ) : lanczosMatrixT A x₀ q = Matrix.lanczosT A x₀ (lanczosEffDim A x₀ q) := by
  rfl

/-- `lanczosMatrixT A x₀ q` is Hermitian whenever `A` is Hermitian. -/
theorem isHermitian_lanczosMatrixT [DecidableEq ι] {A : Matrix ι ι 𝕜} (hA : A.IsHermitian)
    (x₀ : EuclideanSpace 𝕜 ι) (q : ℕ) : (lanczosMatrixT A x₀ q).IsHermitian := by
  rw [lanczosMatrixT_def]
  exact Matrix.isHermitian_lanczosT hA x₀ (lanczosEffDim A x₀ q)

/-- Predicate characterizing any valid output `(λ̂₁, v̂₁) = (λ̃₁, Q ṽ₁)` of `alg:lanczos` at
Krylov depth `q`. -/
def IsLanczosOutput [DecidableEq ι] (A : Matrix ι ι 𝕜) (hA : A.IsHermitian)
    (x₀ : EuclideanSpace 𝕜 ι) (q : ℕ) (lamHat : ℝ) (vHat : EuclideanSpace 𝕜 ι) : Prop :=
  ∃ vTilde : EuclideanSpace 𝕜 (Fin (lanczosEffDim A x₀ q)),
    IsLeadingEigenpair (lanczosMatrixT A x₀ q)
      (isHermitian_lanczosMatrixT hA x₀ q) lamHat vTilde ∧
    vHat = WithLp.toLp 2 (lanczosMatrixQ A x₀ q *ᵥ vTilde.ofLp)

/-- Definitional expansion of `IsLanczosOutput`. -/
theorem isLanczosOutput_def [DecidableEq ι] (A : Matrix ι ι 𝕜) (hA : A.IsHermitian)
    (x₀ : EuclideanSpace 𝕜 ι) (q : ℕ) (lamHat : ℝ) (vHat : EuclideanSpace 𝕜 ι) :
    IsLanczosOutput A hA x₀ q lamHat vHat ↔
      ∃ vTilde : EuclideanSpace 𝕜 (Fin (lanczosEffDim A x₀ q)),
        IsLeadingEigenpair (lanczosMatrixT A x₀ q)
          (isHermitian_lanczosMatrixT hA x₀ q) lamHat vTilde ∧
        vHat = WithLp.toLp 2 (lanczosMatrixQ A x₀ q *ᵥ vTilde.ofLp) := by
  rfl

/-- Canonical eigenpair output `(λ̂₁, v̂₁)` produced by `alg:lanczos` for a nonzero vector `x₀`. -/
noncomputable def lanczosEstimate [DecidableEq ι] (A : Matrix ι ι 𝕜) (hA : A.IsHermitian)
    (x₀ : EuclideanSpace 𝕜 ι) (q : ℕ) : ℝ × EuclideanSpace 𝕜 ι :=
  let k := lanczosEffDim A x₀ q
  let hT := isHermitian_lanczosMatrixT hA x₀ q
  if hk : 0 < k then
    have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
    let i₀ : Fin k := Classical.choose
      (Finset.exists_max_image Finset.univ (fun i : Fin k ↦ |hT.eigenvalues i|)
        Finset.univ_nonempty)
    let vTilde := hT.eigenvectorBasis i₀
    (hT.eigenvalues i₀, WithLp.toLp 2 (lanczosMatrixQ A x₀ q *ᵥ vTilde.ofLp))
  else
    (0, 0)

/-- The canonical `lanczosEstimate` satisfies `IsLanczosOutput` whenever `x₀ ≠ 0`. -/
theorem isLanczosOutput_lanczosEstimate [DecidableEq ι] (A : Matrix ι ι 𝕜) (hA : A.IsHermitian)
    {x₀ : EuclideanSpace 𝕜 ι} (hx₀ : x₀ ≠ 0) (q : ℕ) :
    IsLanczosOutput A hA x₀ q (lanczosEstimate A hA x₀ q).1 (lanczosEstimate A hA x₀ q).2 := by
  have hk_pos : 0 < lanczosEffDim A x₀ q := one_le_lanczosEffDim A hx₀ q
  let : Nonempty (Fin (lanczosEffDim A x₀ q)) := ⟨⟨0, hk_pos⟩⟩
  let hT := isHermitian_lanczosMatrixT hA x₀ q
  have hex := Finset.exists_max_image Finset.univ
    (fun i : Fin (lanczosEffDim A x₀ q) ↦ |hT.eigenvalues i|) Finset.univ_nonempty
  let i₀ := Classical.choose hex
  have hlanc : lanczosEstimate A hA x₀ q =
      (hT.eigenvalues i₀,
        WithLp.toLp 2 (lanczosMatrixQ A x₀ q *ᵥ (hT.eigenvectorBasis i₀).ofLp)) := by
    simp only [lanczosEstimate, hk_pos, ↓reduceDIte]
    rfl
  rw [hlanc]
  refine ⟨hT.eigenvectorBasis i₀, ?_, rfl⟩
  rw [isLeadingEigenpair_def, isEigenpair_def]
  refine ⟨⟨hT.eigenvectorBasis.norm_eq_one i₀, ?_⟩, ?_⟩
  · apply WithLp.ofLp_injective 2
    simpa [lanczosMatrixT, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
      RCLike.real_smul_eq_coe_smul] using hT.mulVec_eigenvectorBasis i₀
  · intro j
    exact (Classical.choose_spec hex).2 j (Finset.mem_univ j)

/-- Recursive loop state `(terminated?, x_cur)` of the classical power method (`alg:power`). -/
noncomputable def powerMethodLoop [DecidableEq ι] (A : Matrix ι ι 𝕜)
    (x₀ : EuclideanSpace 𝕜 ι) : ℕ → Bool × EuclideanSpace 𝕜 ι
  | 0 => (false, x₀)
  | t + 1 =>
    let st := powerMethodLoop A x₀ t
    if st.1 then st
    else
      let y := A.toEuclideanLin st.2
      if y = 0 then (true, st.2) else (false, (‖y‖ : 𝕜)⁻¹ • y)

/-- Output `(λ̂₁, v̂₁)` of `alg:power` after `q` iterations starting from `x₀`. -/
noncomputable def powerMethod [DecidableEq ι] (A : Matrix ι ι 𝕜) (x₀ : EuclideanSpace 𝕜 ι)
    (q : ℕ) : ℝ × EuclideanSpace 𝕜 ι :=
  let st := powerMethodLoop A x₀ q
  if st.1 then (0, st.2)
  else (RCLike.re ⟪st.2, A.toEuclideanLin st.2⟫_𝕜, st.2)

@[simp, grind =]
theorem powerMethodLoop_zero [DecidableEq ι] (A : Matrix ι ι 𝕜) (x₀ : EuclideanSpace 𝕜 ι) :
    powerMethodLoop A x₀ 0 = (false, x₀) := by
  rfl

@[simp, grind =]
theorem powerMethodLoop_succ [DecidableEq ι] (A : Matrix ι ι 𝕜) (x₀ : EuclideanSpace 𝕜 ι)
    (t : ℕ) :
    powerMethodLoop A x₀ (t + 1) =
      let st := powerMethodLoop A x₀ t
      if st.1 then st
      else
        let y := A.toEuclideanLin st.2
        if y = 0 then (true, st.2) else (false, (‖y‖ : 𝕜)⁻¹ • y) := by
  rfl

theorem powerMethod_def [DecidableEq ι] (A : Matrix ι ι 𝕜) (x₀ : EuclideanSpace 𝕜 ι) (q : ℕ) :
    powerMethod A x₀ q =
      let st := powerMethodLoop A x₀ q
      if st.1 then (0, st.2)
      else (RCLike.re ⟪st.2, A.toEuclideanLin st.2⟫_𝕜, st.2) := by
  rfl

end Algorithms

end Papers.arxiv_2610_14620
