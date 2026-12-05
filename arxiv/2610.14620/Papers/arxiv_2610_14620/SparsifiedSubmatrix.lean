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

public import Papers.arxiv_2610_14620.Algorithms
public import Papers.arxiv_2610_14620.Spectrum

/-!
# Sparsified Submatrix Selection: Variational Monotonicity and Threshold Converse

Formalizes the variational monotonicity and threshold converse results of Section 2.2.2
(`sec:sparsified_bag_growing`) of `arXiv:2610.14620v1` (the negative counterexample
`prop_greedy_negative_thm` is formalized separately in `SubmatrixCounterexample.lean`):

1. **Variational monotonicity (`L339–345`)**: `isSparsifiedSubmatrixStep_variational`,
   `sparsifiedSubmatrix_rayleigh_mono`, and trajectory existence `exists_isSparsifiedSubmatrixSeq`
   and `exists_isTruncatedSubmatrixSeq`.
2. **Threshold converse (`L384–405`)**: `sparsifiedSubmatrix_above_threshold_nonzero_overlap`.

## Main declarations

- `isSparsifiedSubmatrixStep_variational`, `sparsifiedSubmatrix_rayleigh_mono`,
  `exists_isSparsifiedSubmatrixSeq`, `exists_isTruncatedSubmatrixSeq`.
- `sparsifiedSubmatrix_above_threshold_nonzero_overlap`.

## Source correspondence

- `paper.tex` (`arXiv:2610.14620v1`):
  - Section 2.2.2 (`sec:sparsified_bag_growing`, L339--345):
    `isSparsifiedSubmatrixStep_variational`, `sparsifiedSubmatrix_rayleigh_mono`.
  - Section 2.2.2 (`L384--405`): `sparsifiedSubmatrix_above_threshold_nonzero_overlap`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2610_14620

open Polynomial
open scoped ComplexOrder InnerProductSpace Matrix

/-! ### 1. Variational Principle and Monotonicity (`L339–345`) -/

section Monotonicity

variable {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [RCLike 𝕜]

/-- Variational optimality of one step of sparsified submatrix selection (`L339–340`):
for any vector `y` supported on `S = supportExpandStep A (vecSupport x)`,
`|Re ⟪y, A y⟫| ≤ |Re ⟪x', A x'⟫| ‖y‖^2` and `‖x'‖ = 1`. -/
theorem isSparsifiedSubmatrixStep_variational {A : Matrix ι ι 𝕜} {hA : A.IsHermitian}
    {x x' y : EuclideanSpace 𝕜 ι} (hstep : IsSparsifiedSubmatrixStep A hA x x')
    (hy : vecSupport y ⊆ supportExpandStep A (vecSupport x)) :
    ‖x'‖ = 1 ∧
      |RCLike.re ⟪y, A.toEuclideanLin y⟫_𝕜| ≤
        |RCLike.re ⟪x', A.toEuclideanLin x'⟫_𝕜| * ‖y‖ ^ 2 := by
  let S := supportExpandStep A (vecSupport x)
  rw [isSparsifiedSubmatrixStep_def] at hstep
  rcases hstep with ⟨lam, xTilde, hl, rfl⟩
  have hl_eig := ((isLeadingEigenpair_def (A.finsetPrincipalSubmatrix S)
    (hA.finsetPrincipalSubmatrix S) lam xTilde).mp hl).1
  rw [isEigenpair_def] at hl_eig
  obtain ⟨hxT_norm, hxT_eig⟩ := hl_eig
  have hx'_norm : ‖embedVec S xTilde‖ = 1 := by
    rw [norm_embedVec, hxT_norm]
  have hx'_ray : RCLike.re ⟪embedVec S xTilde, A.toEuclideanLin (embedVec S xTilde)⟫_𝕜 = lam := by
    have hinner : ⟪embedVec S xTilde, A.toEuclideanLin (embedVec S xTilde)⟫_𝕜 =
        ⟪xTilde, (A.finsetPrincipalSubmatrix S).toEuclideanLin xTilde⟫_𝕜 := by
      rw [← inner_toEuclideanLin_embedPrincipalSubmatrix_eq_of_support A
        (vecSupport_embedVec_subset S xTilde),
        inner_toEuclideanLin_embedPrincipalSubmatrix, subvec_embedVec]
    rw [hinner, hxT_eig, inner_smul_right, inner_self_eq_norm_sq_to_K, hxT_norm,
      RCLike.ofReal_one, one_pow, mul_one, RCLike.ofReal_re]
  have hy_sub : ‖subvec y S‖ = ‖y‖ := by
    conv_rhs => rw [← embedVec_subvec_of_support_subset hy]
    rw [norm_embedVec]
  have hy_inner : ⟪y, A.toEuclideanLin y⟫_𝕜 =
      ⟪subvec y S, (A.finsetPrincipalSubmatrix S).toEuclideanLin (subvec y S)⟫_𝕜 := by
    rw [← inner_toEuclideanLin_embedPrincipalSubmatrix_eq_of_support A hy,
      inner_toEuclideanLin_embedPrincipalSubmatrix]
  have hbd := abs_re_inner_toEuclideanLin_le hl (subvec y S)
  rw [← hy_inner, hy_sub, ← hx'_ray] at hbd
  exact ⟨hx'_norm, hbd⟩

/-- Variational monotonicity of the sparsified submatrix selection method (`L340–345`):
one step preserves unit norm and does not decrease `|Re ⟪x, A x⟫|`. -/
theorem sparsifiedSubmatrix_rayleigh_mono {A : Matrix ι ι 𝕜} {hA : A.IsHermitian}
    {x x' : EuclideanSpace 𝕜 ι} (hstep : IsSparsifiedSubmatrixStep A hA x x') (hx : ‖x‖ = 1) :
    ‖x'‖ = 1 ∧
      |RCLike.re ⟪x, A.toEuclideanLin x⟫_𝕜| ≤ |RCLike.re ⟪x', A.toEuclideanLin x'⟫_𝕜| := by
  have hvar := isSparsifiedSubmatrixStep_variational hstep
    (subset_supportExpandStep A (vecSupport x))
  refine ⟨hvar.1, ?_⟩
  simpa [hx] using hvar.2

/-- Any nonzero starting vector `x₀` admits a valid sparsified submatrix selection sequence
`IsSparsifiedSubmatrixSeq A hA x₀ x`. -/
theorem exists_isSparsifiedSubmatrixSeq {A : Matrix ι ι 𝕜} (hA : A.IsHermitian)
    {x₀ : EuclideanSpace 𝕜 ι} (hx₀ : x₀ ≠ 0) :
    ∃ x : ℕ → EuclideanSpace 𝕜 ι, IsSparsifiedSubmatrixSeq A hA x₀ x := by
  have hstep_ex : ∀ x : EuclideanSpace 𝕜 ι, x ≠ 0 →
      ∃ x' : EuclideanSpace 𝕜 ι, IsSparsifiedSubmatrixStep A hA x x' ∧ x' ≠ 0 := by
    intro x hx
    let S := supportExpandStep A (vecSupport x)
    have hx_supp : (vecSupport x).Nonempty := by
      by_contra hnone
      rw [Finset.not_nonempty_iff_eq_empty] at hnone
      have hcard : vecNnz x = 0 := by rw [vecNnz_def, hnone, Finset.card_empty]
      exact hx ((vecNnz_eq_zero_iff x).mp hcard)
    obtain ⟨j, hj⟩ := hx_supp
    have hS_ne : 0 < Fintype.card S :=
      Fintype.card_pos_iff.mpr ⟨⟨j, subset_supportExpandStep A (vecSupport x) hj⟩⟩
    obtain ⟨lam, v, hsys⟩ := exists_isEigenSystem (hA.finsetPrincipalSubmatrix S)
    have hl := hsys.isLeadingEigenpair_zero (hA.finsetPrincipalSubmatrix S) hS_ne
    let xTilde := v ⟨0, hS_ne⟩
    refine ⟨embedVec S xTilde, ?_, ?_⟩
    · rw [isSparsifiedSubmatrixStep_def]
      exact ⟨lam ⟨0, hS_ne⟩, xTilde, hl, rfl⟩
    · intro h0
      have hn1 : ‖embedVec S xTilde‖ = 1 := by
        rw [norm_embedVec, v.norm_eq_one ⟨0, hS_ne⟩]
      rw [h0, norm_zero] at hn1
      exact zero_ne_one hn1
  let F : {x : EuclideanSpace 𝕜 ι // x ≠ 0} → {x : EuclideanSpace 𝕜 ι // x ≠ 0} :=
    fun p ↦ ⟨Classical.choose (hstep_ex p.1 p.2),
      (Classical.choose_spec (hstep_ex p.1 p.2)).2⟩
  let seq : ℕ → {x : EuclideanSpace 𝕜 ι // x ≠ 0} := Nat.rec ⟨x₀, hx₀⟩ fun _ p ↦ F p
  refine ⟨fun t ↦ (seq t).1, ?_⟩
  rw [isSparsifiedSubmatrixSeq_def]
  refine ⟨rfl, fun t ↦ ?_⟩
  exact (Classical.choose_spec (hstep_ex (seq t).1 (seq t).2)).1

/-- When `1 ≤ m` and `A.toEuclideanLin` has trivial kernel, any nonzero starting vector `x₀`
admits a valid `alg:sparsified_greedy` trajectory `IsTruncatedSubmatrixSeq A hA m x₀ lam x`. -/
theorem exists_isTruncatedSubmatrixSeq {A : Matrix ι ι 𝕜} (hA : A.IsHermitian) {m : ℕ}
    (hm : 1 ≤ m) (hA_inj : ∀ u : EuclideanSpace 𝕜 ι, u ≠ 0 → A.toEuclideanLin u ≠ 0)
    {x₀ : EuclideanSpace 𝕜 ι} (hx₀ : x₀ ≠ 0) :
    ∃ (lam : ℕ → ℝ) (x : ℕ → EuclideanSpace 𝕜 ι), IsTruncatedSubmatrixSeq A hA m x₀ lam x := by
  have hstep_ex : ∀ x : EuclideanSpace 𝕜 ι, x ≠ 0 →
      ∃ (lam' : ℝ) (x' : EuclideanSpace 𝕜 ι),
        (let y := (‖A.toEuclideanLin x‖ : 𝕜)⁻¹ • A.toEuclideanLin x
        ∃ z : EuclideanSpace 𝕜 ι, IsTopKTruncation m y z ∧
          let S := vecSupport z
          ∃ xTilde : EuclideanSpace 𝕜 S,
            IsLeadingEigenpair (A.finsetPrincipalSubmatrix S)
              (hA.finsetPrincipalSubmatrix S) lam' xTilde ∧
            x' = embedVec S xTilde) ∧ x' ≠ 0 := by
    intro x hx
    have hAx : A.toEuclideanLin x ≠ 0 := hA_inj x hx
    have hAx_pos : 0 < ‖A.toEuclideanLin x‖ := norm_pos_iff.mpr hAx
    let y : EuclideanSpace 𝕜 ι := (‖A.toEuclideanLin x‖ : 𝕜)⁻¹ • A.toEuclideanLin x
    have hy_norm : ‖y‖ = 1 := by
      dsimp only [y]
      rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos hAx_pos, inv_mul_cancel₀ hAx_pos.ne']
    let z := topKTruncate m y
    have hz : IsTopKTruncation m y z := isTopKTruncation_topKTruncate m y
    have hz_ne : z ≠ 0 := hz.ne_zero_of_norm_eq_one hm hy_norm
    let S := vecSupport z
    have hS_pos : 0 < Fintype.card S := by
      have hnnz : 0 < vecNnz z := vecNnz_pos_of_ne_zero hz_ne
      rw [vecNnz_def] at hnnz
      obtain ⟨j, hj⟩ := Finset.card_pos.mp hnnz
      exact Fintype.card_pos_iff.mpr ⟨⟨j, hj⟩⟩
    obtain ⟨lamS, vS, hsys⟩ := exists_isEigenSystem (hA.finsetPrincipalSubmatrix S)
    have hl := hsys.isLeadingEigenpair_zero (hA.finsetPrincipalSubmatrix S) hS_pos
    let xTilde := vS ⟨0, hS_pos⟩
    refine ⟨lamS ⟨0, hS_pos⟩, embedVec S xTilde, ⟨z, hz, xTilde, hl, rfl⟩, ?_⟩
    intro h0
    have hn1 : ‖embedVec S xTilde‖ = 1 := by
      rw [norm_embedVec, vS.norm_eq_one ⟨0, hS_pos⟩]
    rw [h0, norm_zero] at hn1
    exact zero_ne_one hn1
  let F : {x : EuclideanSpace 𝕜 ι // x ≠ 0} → {x : EuclideanSpace 𝕜 ι // x ≠ 0} :=
    fun p ↦ ⟨Classical.choose (Classical.choose_spec (hstep_ex p.1 p.2)),
      (Classical.choose_spec (Classical.choose_spec (hstep_ex p.1 p.2))).2⟩
  let seq : ℕ → {x : EuclideanSpace 𝕜 ι // x ≠ 0} := Nat.rec ⟨x₀, hx₀⟩ fun _ p ↦ F p
  let lam : ℕ → ℝ
    | 0 => 0
    | t + 1 => Classical.choose (hstep_ex (seq t).1 (seq t).2)
  refine ⟨lam, fun t ↦ (seq t).1, ?_⟩
  rw [isTruncatedSubmatrixSeq_def]
  exact ⟨rfl, fun t ↦
    (Classical.choose_spec (Classical.choose_spec (hstep_ex (seq t).1 (seq t).2))).1⟩

end Monotonicity

/-! ### 2. Threshold Converse (`L384–405`) -/

section ThresholdConverse

variable {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [RCLike 𝕜]

/-- Threshold converse (`L384–405`): if `λ_0 = 1`, all other eigenvalues satisfy `|λ_i| ≤ 1 - r`
for `r ∈ (0, 1)`, and the initial squared overlap satisfies
`|⟪v_0, x₀⟫|^2 > 2(1 - r)^3 / ((1 + r)^2 (2 - r))`, then every iterate `x t` (`t ≥ 1`) of
sparsified submatrix selection has Rayleigh quotient strictly exceeding `1 - r` and nonzero
overlap with `v_0`. -/
theorem sparsifiedSubmatrix_above_threshold_nonzero_overlap
    {A : Matrix ι ι 𝕜} {hA : A.IsHermitian} (hn : 2 ≤ Fintype.card ι)
    {lam : Fin (Fintype.card ι) → ℝ}
    {v : OrthonormalBasis (Fin (Fintype.card ι)) 𝕜 (EuclideanSpace 𝕜 ι)}
    (hsys : IsEigenSystem A (Fintype.card ι) lam v)
    (hlam0 : lam ⟨0, by omega⟩ = 1) {r : ℝ} (hr : r ∈ Set.Ioo 0 1)
    (hlam_rest : ∀ i : Fin (Fintype.card ι), i ≠ ⟨0, by omega⟩ → |lam i| ≤ 1 - r)
    {x₀ : EuclideanSpace 𝕜 ι} (hx₀ : ‖x₀‖ = 1)
    (hoverlap :
      2 * (1 - r) ^ 3 / ((1 + r) ^ 2 * (2 - r)) < ‖⟪v ⟨0, by omega⟩, x₀⟫_𝕜‖ ^ 2)
    {x : ℕ → EuclideanSpace 𝕜 ι} (hseq : IsSparsifiedSubmatrixSeq A hA x₀ x) :
    ∀ t : ℕ, 1 ≤ t →
      1 - r < RCLike.re ⟪x t, A.toEuclideanLin (x t)⟫_𝕜 ∧ ⟪v ⟨0, by omega⟩, x t⟫_𝕜 ≠ 0 := by
  rw [isSparsifiedSubmatrixSeq_def] at hseq
  rcases hr with ⟨hr0, hr1⟩
  let s : ℝ := 1 - r
  have hs0 : 0 < s := sub_pos.mpr hr1
  have hAb := ((isEigenSystem_def A (Fintype.card ι) lam v).mp hsys).1
  let p : ℝ[X] := Polynomial.C 2 * Polynomial.X + Polynomial.C s
  let z : EuclideanSpace 𝕜 ι := Polynomial.aeval A.toEuclideanLin (p.map (algebraMap ℝ 𝕜)) x₀
  have hz_eq : z = (2 : 𝕜) • A.toEuclideanLin x₀ + (s : 𝕜) • x₀ := by
    dsimp only [z, p]
    simp [mul_apply_eq_comp, Algebra.algebraMap_eq_smul_one, two_smul]
  have hz_supp : vecSupport z ⊆ supportExpandStep A (vecSupport x₀) := by
    intro k hk
    by_contra hnot
    have hk_x₀ : k ∉ vecSupport x₀ := fun h ↦ hnot (subset_supportExpandStep A _ h)
    have hk_Ax₀ : k ∉ vecSupport (A.toEuclideanLin x₀) :=
      fun h ↦ hnot (vecSupport_toEuclideanLin_subset A Finset.Subset.rfl h)
    have hx₀_k : x₀.ofLp k = 0 := by
      by_contra hne
      exact hk_x₀ ((mem_vecSupport_iff x₀ k).mpr hne)
    have hAx₀_k : (A.toEuclideanLin x₀).ofLp k = 0 := by
      by_contra hne
      exact hk_Ax₀ ((mem_vecSupport_iff (A.toEuclideanLin x₀) k).mpr hne)
    have hz_k : z.ofLp k = 0 := by
      rw [hz_eq]
      simp [hx₀_k, hAx₀_k]
    exact ((mem_vecSupport_iff z k).mp hk) hz_k
  have hp_eval : ∀ a : ℝ, p.eval a = 2 * a + s := fun a ↦ by simp [p]
  have hdiff : RCLike.re ⟪z, A.toEuclideanLin z⟫_𝕜 - s * ‖z‖ ^ 2 =
      (∑ i : Fin (Fintype.card ι),
        (2 * lam i - s) ^ 2 * (lam i + s) * ‖⟪v i, x₀⟫_𝕜‖ ^ 2) - 2 * s ^ 3 := by
    rw [re_inner_aeval_map_toEuclideanLin_eq_sum A v lam hAb p x₀,
      norm_sq_aeval_map_toEuclideanLin_eq_sum A v lam hAb p x₀, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    have hterm : ∀ i : Fin (Fintype.card ι),
        lam i * p.eval (lam i) ^ 2 * ‖⟪v i, x₀⟫_𝕜‖ ^ 2 -
          s * (p.eval (lam i) ^ 2 * ‖⟪v i, x₀⟫_𝕜‖ ^ 2) =
          (2 * lam i - s) ^ 2 * (lam i + s) * ‖⟪v i, x₀⟫_𝕜‖ ^ 2 -
            2 * s ^ 3 * ‖⟪v i, x₀⟫_𝕜‖ ^ 2 := fun i ↦ by
      rw [hp_eval]
      ring
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, v.sum_sq_norm_inner_right, hx₀,
      one_pow, mul_one]
  have hnonneg_terms : ∀ i : Fin (Fintype.card ι),
      0 ≤ (2 * lam i - s) ^ 2 * (lam i + s) * ‖⟪v i, x₀⟫_𝕜‖ ^ 2 := fun i ↦ by
    have hlam_ge : -s ≤ lam i := by
      by_cases hi : i = ⟨0, by omega⟩
      · subst hi; rw [hlam0]; linarith
      · exact (abs_le.mp (hlam_rest i hi)).1
    exact mul_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) (sq_nonneg _)
  have hsingle : (1 + r) ^ 2 * (2 - r) * ‖⟪v ⟨0, by omega⟩, x₀⟫_𝕜‖ ^ 2 ≤
      ∑ i : Fin (Fintype.card ι), (2 * lam i - s) ^ 2 * (lam i + s) * ‖⟪v i, x₀⟫_𝕜‖ ^ 2 := by
    have h0 : (1 + r) ^ 2 * (2 - r) * ‖⟪v ⟨0, by omega⟩, x₀⟫_𝕜‖ ^ 2 =
        (2 * lam ⟨0, by omega⟩ - s) ^ 2 * (lam ⟨0, by omega⟩ + s) *
          ‖⟪v ⟨0, by omega⟩, x₀⟫_𝕜‖ ^ 2 := by
      rw [hlam0]
      dsimp only [s]
      ring
    rw [h0]
    exact Finset.single_le_sum (fun i _ ↦ hnonneg_terms i)
      (Finset.mem_univ (⟨0, by omega⟩ : Fin (Fintype.card ι)))
  have h2r : 0 < 2 - r := by linarith
  have hden_pos : 0 < (1 + r) ^ 2 * (2 - r) := by positivity
  have hstrict : 2 * s ^ 3 < (1 + r) ^ 2 * (2 - r) * ‖⟪v ⟨0, by omega⟩, x₀⟫_𝕜‖ ^ 2 := by
    have hmul := (div_lt_iff₀ hden_pos).mp hoverlap
    dsimp only [s]
    linarith
  have hz_pos : s * ‖z‖ ^ 2 < RCLike.re ⟪z, A.toEuclideanLin z⟫_𝕜 := by linarith
  have hz_norm_pos : 0 < ‖z‖ ^ 2 := by
    by_contra hle
    have h0 : ‖z‖ ^ 2 = 0 := le_antisymm (not_lt.mp hle) (sq_nonneg _)
    have hz0 : z = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp h0)
    simp [hz0] at hz_pos
  have hstep0 : IsSparsifiedSubmatrixStep A hA x₀ (x 1) := by
    simpa [hseq.1] using hseq.2 0
  have hvar := isSparsifiedSubmatrixStep_variational hstep0 hz_supp
  have h1_abs : s < |RCLike.re ⟪x 1, A.toEuclideanLin (x 1)⟫_𝕜| := by
    have hle1 : s * ‖z‖ ^ 2 < |RCLike.re ⟪x 1, A.toEuclideanLin (x 1)⟫_𝕜| * ‖z‖ ^ 2 :=
      lt_of_lt_of_le (lt_of_lt_of_le hz_pos (le_abs_self _)) hvar.2
    exact (mul_lt_mul_iff_left₀ hz_norm_pos).mp hle1
  have hseq_prop : ∀ k : ℕ,
      ‖x (k + 1)‖ = 1 ∧ s < |RCLike.re ⟪x (k + 1), A.toEuclideanLin (x (k + 1))⟫_𝕜| := by
    intro k
    induction k with
    | zero => exact ⟨hvar.1, h1_abs⟩
    | succ k ih =>
      have hm := sparsifiedSubmatrix_rayleigh_mono (hseq.2 (k + 1)) ih.1
      exact ⟨hm.1, lt_of_lt_of_le ih.2 hm.2⟩
  intro t ht
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, t = k + 1 := ⟨t - 1, by omega⟩
  obtain ⟨hxt_norm, hxt_abs⟩ := hseq_prop k
  have hxt_lower : -s ≤ RCLike.re ⟪x (k + 1), A.toEuclideanLin (x (k + 1))⟫_𝕜 := by
    rw [re_inner_toEuclideanLin_eq_sum A v lam hAb (x (k + 1))]
    have hsum_neg : -s = ∑ i : Fin (Fintype.card ι), (-s) * ‖⟪v i, x (k + 1)⟫_𝕜‖ ^ 2 := by
      rw [← Finset.mul_sum, v.sum_sq_norm_inner_right, hxt_norm, one_pow, mul_one]
    rw [hsum_neg]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hlam_ge : -s ≤ lam i := by
      by_cases hi : i = ⟨0, by omega⟩
      · subst hi; rw [hlam0]; linarith
      · exact (abs_le.mp (hlam_rest i hi)).1
    exact mul_le_mul_of_nonneg_right hlam_ge (sq_nonneg _)
  have hxt_gt : s < RCLike.re ⟪x (k + 1), A.toEuclideanLin (x (k + 1))⟫_𝕜 := by
    rcases abs_cases (RCLike.re ⟪x (k + 1), A.toEuclideanLin (x (k + 1))⟫_𝕜) with
      ⟨_, _⟩ | ⟨_, _⟩
    · linarith
    · linarith
  refine ⟨hxt_gt, fun hzero ↦ ?_⟩
  have hxt_upper : RCLike.re ⟪x (k + 1), A.toEuclideanLin (x (k + 1))⟫_𝕜 ≤ s := by
    rw [re_inner_toEuclideanLin_eq_sum A v lam hAb (x (k + 1))]
    have hsum_pos : s = ∑ i : Fin (Fintype.card ι), s * ‖⟪v i, x (k + 1)⟫_𝕜‖ ^ 2 := by
      rw [← Finset.mul_sum, v.sum_sq_norm_inner_right, hxt_norm, one_pow, mul_one]
    rw [hsum_pos]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    by_cases hi : i = ⟨0, by omega⟩
    · subst hi; simp [hzero]
    · exact mul_le_mul_of_nonneg_right (abs_le.mp (hlam_rest i hi)).2 (sq_nonneg _)
  linarith

end ThresholdConverse

end Papers.arxiv_2610_14620
