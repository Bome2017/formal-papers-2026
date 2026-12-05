module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ikhan Choi, Sunghyeon Jo, "A counterexample
   to Haagerup's problem on subadditive weights", arXiv:2608.23896,
   https://arxiv.org/abs/2608.23896v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.l2Space

import Mathlib.Analysis.Complex.Order

/-!
# Hilbert-Space Operators and Sequence Series for the Choi–Jo Counterexample

This module defines the separable infinite-dimensional complex Hilbert space
`H₀ = lp (fun _ : ℕ ↦ ℂ) 2` ($\mathbb{C}\varepsilon_0 \oplus \ell^2(\mathbb{N}_{\ge 1})$), its
standard orthonormal basis `basisVec`, the rank-one operators `qGen n` (with `(1 / 2) • qGen n`
the orthogonal projection onto $\mathbb{C}(\varepsilon_0 + \varepsilon_n)$ for `n ≥ 1`), the
positive bounded linear map `qSeriesCLM : lp (fun _ : ℕ ↦ ℂ) 1 →L[ℂ] (H₀ →L[ℂ] H₀)`, the tail
projection `projTail` onto $\ell^2(\mathbb{N}_{\ge 1})$, and the test vectors
`etaVec n = ε₀ - ∑ k < n, ε_{k+1}` from Section 2 of Choi and Jo (`arXiv:2608.23896`,
`arXiv:2608.23896v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2608_23896.H₀`: the separable Hilbert space $\ell^2(\mathbb{N}, \mathbb{C})$.
* `Papers.arxiv_2608_23896.basisVec`: standard orthonormal basis vectors $\varepsilon_k$.
* `Papers.arxiv_2608_23896.qGen`: rank-one operators $q_n$ for $n \in \mathbb{N}$.
* `Papers.arxiv_2608_23896.qSeriesCLM`: positive bounded linear map $a \mapsto q_a$.
* `Papers.arxiv_2608_23896.projTail`: orthogonal projection $p$ onto
  $\ell^2(\mathbb{N}_{\ge 1})$.
* `Papers.arxiv_2608_23896.etaVec`: test vectors
  $\eta_n = \varepsilon_0 - \sum_{k=1}^n \varepsilon_k$.

## Source correspondence

* `hfp.tex` (Section 2, lines 52–63):
  * Orthonormal basis $\varepsilon_k$: `basisVec`, `orthonormal_basisVec`.
  * Rank-one generators $q_n$: `qGen`, `isStarProjection_half_qGen`,
    `inner_basisVec_qGen_basisVec_iff`, `norm_qGen`, `nonneg_qGen`.
  * Positive linear map $a \mapsto q_a$: `qSeriesCLM`, `qSeriesCLM_nonneg`,
    `re_inner_qSeriesCLM_self`.
  * Tail projection $p$ and diagonal compression $p q_a p$: `projTail`, `nonneg_projTail`,
    `inner_projTail_qSeriesCLM_projTail_basisVec`.
  * Vectors $\eta_n$ and quadratic-form tail decay: `etaVec`, `re_inner_qSeriesCLM_etaVec`,
    `tendsto_re_inner_qSeriesCLM_etaVec`.

## Formalization Notes

None.
-/

public section

open Filter Topology
open scoped ComplexOrder ENNReal InnerProduct InnerProductSpace

namespace Papers.arxiv_2608_23896

/-- Canonical separable infinite-dimensional complex Hilbert space $\ell^2(\mathbb{N}, \mathbb{C})$,
identified with $\mathbb{C}\varepsilon_0 \oplus \ell^2(\mathbb{N}_{\ge 1})$. -/
abbrev H₀ : Type := lp (fun _ : ℕ ↦ ℂ) 2

/-- Standard orthonormal basis vector $\varepsilon_k$ in `H₀`. -/
noncomputable def basisVec (k : ℕ) : H₀ := lp.single 2 k (1 : ℂ)

@[simp]
theorem basisVec_apply (k i : ℕ) : basisVec k i = if i = k then 1 else 0 := by
  simp [basisVec, lp.single_apply, Pi.single_apply]

@[simp]
theorem inner_basisVec_left (k : ℕ) (ξ : H₀) : ⟪basisVec k, ξ⟫_ℂ = ξ k := by
  simpa [basisVec] using lp.inner_single_left (𝕜 := ℂ) k (1 : ℂ) ξ

@[simp]
theorem inner_basisVec_right (ξ : H₀) (k : ℕ) : ⟪ξ, basisVec k⟫_ℂ = starRingEnd ℂ (ξ k) := by
  rw [← inner_conj_symm, inner_basisVec_left]

/-- The sequence `basisVec` is an orthonormal family in `H₀`. -/
theorem orthonormal_basisVec : Orthonormal ℂ basisVec := by
  rw [orthonormal_iff_ite]
  intro i j
  rw [inner_basisVec_left, basisVec_apply]

@[simp]
theorem norm_basisVec (k : ℕ) : ‖basisVec k‖ = 1 :=
  orthonormal_basisVec.1 k

/-- Rank-one positive operator
$q_n = |\varepsilon_0 + \varepsilon_n\rangle\langle\varepsilon_0 + \varepsilon_n|$ on `H₀` (so
`qGen n / 2` is the orthogonal projection onto $\mathbb{C}(\varepsilon_0 + \varepsilon_n)$ for
$n \ge 1$). -/
noncomputable def qGen (n : ℕ) : H₀ →L[ℂ] H₀ :=
  InnerProductSpace.rankOne ℂ (basisVec 0 + basisVec n) (basisVec 0 + basisVec n)

@[simp]
theorem qGen_apply (n : ℕ) (ξ : H₀) :
    qGen n ξ = (ξ 0 + ξ n) • (basisVec 0 + basisVec n) := by
  rw [qGen, InnerProductSpace.rankOne_apply, inner_add_left, inner_basisVec_left,
    inner_basisVec_left]

/-- Inner product formula for `qGen n` applied to a vector in `H₀`. -/
theorem inner_qGen_apply (n : ℕ) (η ξ : H₀) :
    ⟪η, qGen n ξ⟫_ℂ = (ξ 0 + ξ n) * starRingEnd ℂ (η 0 + η n) := by
  rw [qGen_apply, inner_smul_right, inner_add_right, inner_basisVec_right, inner_basisVec_right,
    ← map_add]

/-- Quadratic form of `qGen n` evaluated at `ξ ∈ H₀`. -/
theorem re_inner_qGen_self (n : ℕ) (ξ : H₀) :
    (⟪ξ, qGen n ξ⟫_ℂ).re = ‖ξ 0 + ξ n‖ ^ 2 := by
  rw [inner_qGen_apply, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

/-- Each `qGen n` is self-adjoint. -/
theorem isSelfAdjoint_qGen (n : ℕ) : IsSelfAdjoint (qGen n) :=
  (InnerProductSpace.isPositive_rankOne_self (basisVec 0 + basisVec n)).isSelfAdjoint

/-- Each `qGen n` is a positive operator in the Loewner order. -/
theorem nonneg_qGen (n : ℕ) : 0 ≤ qGen n :=
  ContinuousLinearMap.nonneg_iff_isPositive.mpr
    (InnerProductSpace.isPositive_rankOne_self (basisVec 0 + basisVec n))

/-- For `n ≠ 0`, `‖qGen n‖ = 2`. -/
@[simp]
theorem norm_qGen {n : ℕ} (hn : n ≠ 0) : ‖qGen n‖ = 2 := by
  rw [qGen, InnerProductSpace.norm_rankOne,
    norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := ℂ) (basisVec 0) (basisVec n)
      (by simp [hn]),
    norm_basisVec, norm_basisVec]
  norm_num

/-- For `n ≥ 1`, `(1 / 2 : ℂ) • qGen n` is an orthogonal (star) projection onto
$\mathbb{C}(\varepsilon_0 + \varepsilon_n)$. -/
theorem isStarProjection_half_qGen {n : ℕ} (hn : 1 ≤ n) :
    IsStarProjection ((1 / 2 : ℂ) • qGen n) := by
  have hn0 : n ≠ 0 := by omega
  refine ⟨?_, ?_⟩
  · rw [IsIdempotentElem]
    refine ContinuousLinearMap.ext fun ξ ↦ ?_
    change (1 / 2 : ℂ) • qGen n ((1 / 2 : ℂ) • qGen n ξ) = (1 / 2 : ℂ) • qGen n ξ
    simp only [qGen_apply, map_smul, map_add, basisVec_apply]
    simp [hn0, hn0.symm]
    module
  · have hhalf : star (1 / 2 : ℂ) = (1 / 2 : ℂ) := by norm_num
    rw [IsSelfAdjoint, star_smul, hhalf, (isSelfAdjoint_qGen n).star_eq]

/-- Matrix entries of `qGen n` (`n ≥ 1`) in the basis `basisVec`:
`⟪ε_j, q_n ε_i⟫ = 1` iff `{i, j} ⊆ {0, n}`. -/
theorem inner_basisVec_qGen_basisVec_iff {n : ℕ} (hn : 1 ≤ n) (i j : ℕ) :
    ⟪basisVec j, qGen n (basisVec i)⟫_ℂ = 1 ↔ (i = 0 ∨ i = n) ∧ (j = 0 ∨ j = n) := by
  have hn0 : n ≠ 0 := by omega
  rw [inner_qGen_apply, basisVec_apply, basisVec_apply, basisVec_apply, basisVec_apply]
  simp only [@eq_comm ℕ 0, @eq_comm ℕ n]
  by_cases hi0 : i = 0 <;> by_cases hin : i = n <;>
    by_cases hj0 : j = 0 <;> by_cases hjn : j = n <;>
    simp [hi0, hin, hj0, hjn, hn0, hn0.symm]

private lemma summable_norm_lp_one (a : lp (fun _ : ℕ ↦ ℂ) 1) :
    Summable (fun k : ℕ ↦ ‖a k‖) := by
  have h1 : (0 : ℝ) < (1 : ℝ≥0∞).toReal := by norm_num
  simpa using (lp.memℓp a).summable h1

private lemma norm_lp_one_eq_tsum (a : lp (fun _ : ℕ ↦ ℂ) 1) :
    ‖a‖ = ∑' k : ℕ, ‖a k‖ := by
  have h1 : (0 : ℝ) < (1 : ℝ≥0∞).toReal := by norm_num
  simpa using lp.norm_eq_tsum_rpow h1 a

private lemma summable_norm_smul_qGen (a : lp (fun _ : ℕ ↦ ℂ) 1) :
    Summable (fun k : ℕ ↦ ‖a k • qGen (k + 1)‖) := by
  have heq : (fun k : ℕ ↦ ‖a k • qGen (k + 1)‖) = fun k : ℕ ↦ ‖a k‖ * 2 := by
    ext k
    rw [norm_smul, norm_qGen (Nat.succ_ne_zero k)]
  rw [heq]
  exact (summable_norm_lp_one a).mul_right 2

/-- Norm-convergent series $\sum_{k=0}^\infty a_k q_{k+1}$ for
$a \in \ell^1(\mathbb{N}, \mathbb{C})$. -/
theorem summable_smul_qGen (a : lp (fun _ : ℕ ↦ ℂ) 1) :
    Summable (fun k : ℕ ↦ a k • qGen (k + 1)) :=
  (summable_norm_smul_qGen a).of_norm

/-- Bounded linear map $a \mapsto q_a = \sum_{k=0}^\infty a_k q_{k+1}$ from
$\ell^1(\mathbb{N}, \mathbb{C})$ into $\mathcal{B}(H_0)$. -/
noncomputable def qSeriesCLM : lp (fun _ : ℕ ↦ ℂ) 1 →L[ℂ] (H₀ →L[ℂ] H₀) :=
  LinearMap.mkContinuous
    { toFun := fun a ↦ ∑' k : ℕ, a k • qGen (k + 1)
      map_add' := fun a b ↦ by
        simp only [lp.coeFn_add, Pi.add_apply, add_smul]
        exact (summable_smul_qGen a).tsum_add (summable_smul_qGen b)
      map_smul' := fun c a ↦ by
        simp only [RingHom.id_apply]
        have hmul : (fun k : ℕ ↦ ((c • a : lp (fun _ : ℕ ↦ ℂ) 1) k) • qGen (k + 1)) =
            fun k : ℕ ↦ c • (a k • qGen (k + 1)) :=
          funext fun k ↦ by simp [smul_smul]
        rw [hmul]
        exact ((summable_smul_qGen a).hasSum.const_smul c).tsum_eq }
    2
    fun a ↦ by
      change ‖∑' k : ℕ, a k • qGen (k + 1)‖ ≤ 2 * ‖a‖
      calc ‖∑' k : ℕ, a k • qGen (k + 1)‖
          ≤ ∑' k : ℕ, ‖a k • qGen (k + 1)‖ := norm_tsum_le_tsum_norm (summable_norm_smul_qGen a)
        _ = ∑' k : ℕ, ‖a k‖ * 2 := by
            refine tsum_congr fun k ↦ ?_
            rw [norm_smul, norm_qGen (Nat.succ_ne_zero k)]
        _ = 2 * ∑' k : ℕ, ‖a k‖ := by rw [tsum_mul_right, mul_comm]
        _ = 2 * ‖a‖ := by rw [norm_lp_one_eq_tsum a]

@[simp]
theorem qSeriesCLM_apply (a : lp (fun _ : ℕ ↦ ℂ) 1) :
    qSeriesCLM a = ∑' k : ℕ, a k • qGen (k + 1) := by rfl

/-- On a coordinate basis element of `ℓ¹(ℕ)`, `qSeriesCLM` selects the corresponding `qGen`. -/
theorem qSeriesCLM_apply_single (n : ℕ) (c : ℂ) :
    qSeriesCLM (lp.single (E := fun _ : ℕ ↦ ℂ) 1 n c) = c • qGen (n + 1) := by
  rw [qSeriesCLM_apply, tsum_eq_single n]
  · rw [lp.single_apply_self]
  · intro k hk
    rw [lp.single_apply_ne (E := fun _ : ℕ ↦ ℂ) 1 n c hk, zero_smul]

private lemma complex_nonneg_re_and_eq {z : ℂ} (hz : 0 ≤ z) :
    0 ≤ z.re ∧ z = (z.re : ℂ) := by
  obtain ⟨hre, him⟩ := Complex.nonneg_iff.mp hz
  exact ⟨hre, Complex.ext rfl him.symm⟩

/-- For non-negative `a ∈ ℓ¹(ℕ)`, `qSeriesCLM a` is self-adjoint. -/
theorem isSelfAdjoint_qSeriesCLM {a : lp (fun _ : ℕ ↦ ℂ) 1} (ha : ∀ k, 0 ≤ a k) :
    IsSelfAdjoint (qSeriesCLM a) := by
  rw [qSeriesCLM_apply, IsSelfAdjoint]
  have hsum : HasSum (fun k : ℕ ↦ a k • qGen (k + 1))
      (star (∑' k : ℕ, a k • qGen (k + 1))) := by
    refine (summable_smul_qGen a).hasSum.star.congr_fun fun k ↦ ?_
    obtain ⟨_, haeq⟩ := complex_nonneg_re_and_eq (ha k)
    have hstar : star (a k) = a k := by
      rw [haeq, Complex.star_def, Complex.conj_ofReal]
    rw [star_smul, hstar, (isSelfAdjoint_qGen (k + 1)).star_eq]
  exact hsum.tsum_eq.symm

/-- Quadratic form identity `(⟪ξ, q_a ξ⟫).re = ∑' k, (a k).re * ‖ξ 0 + ξ (k + 1)‖^2` for
non-negative `a ∈ ℓ¹(ℕ)`. -/
theorem re_inner_qSeriesCLM_self {a : lp (fun _ : ℕ ↦ ℂ) 1} (ha : ∀ k, 0 ≤ a k) (ξ : H₀) :
    (⟪ξ, qSeriesCLM a ξ⟫_ℂ).re = ∑' k : ℕ, (a k).re * ‖ξ 0 + ξ (k + 1)‖ ^ 2 := by
  have hs1 : Summable (fun k : ℕ ↦ (a k • qGen (k + 1)) ξ) :=
    (ContinuousLinearMap.apply ℂ H₀ ξ).summable (summable_smul_qGen a)
  have h1 : qSeriesCLM a ξ = ∑' k : ℕ, (a k • qGen (k + 1)) ξ := by
    rw [qSeriesCLM_apply]
    exact (ContinuousLinearMap.apply ℂ H₀ ξ).map_tsum (summable_smul_qGen a)
  have hs2 : Summable (fun k : ℕ ↦ ⟪ξ, (a k • qGen (k + 1)) ξ⟫_ℂ) :=
    (innerSL ℂ ξ).summable hs1
  have h2 : ⟪ξ, qSeriesCLM a ξ⟫_ℂ = ∑' k : ℕ, ⟪ξ, (a k • qGen (k + 1)) ξ⟫_ℂ := by
    rw [h1]
    exact (innerSL ℂ ξ).map_tsum hs1
  have h3 : (⟪ξ, qSeriesCLM a ξ⟫_ℂ).re = ∑' k : ℕ, (⟪ξ, (a k • qGen (k + 1)) ξ⟫_ℂ).re := by
    rw [h2]
    exact Complex.reCLM.map_tsum hs2
  rw [h3]
  refine tsum_congr fun k ↦ ?_
  obtain ⟨_, haeq⟩ := complex_nonneg_re_and_eq (ha k)
  rw [smul_apply, inner_smul_right, haeq, Complex.re_ofReal_mul, re_inner_qGen_self]
  rfl

/-- The map `a ↦ qSeriesCLM a` sends non-negative sequences in `ℓ¹(ℕ)` to positive operators. -/
theorem qSeriesCLM_nonneg {a : lp (fun _ : ℕ ↦ ℂ) 1} (ha : ∀ k, 0 ≤ a k) :
    0 ≤ qSeriesCLM a := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_def']
  refine ⟨isSelfAdjoint_qSeriesCLM ha, fun ξ ↦ ?_⟩
  rw [ContinuousLinearMap.reApplyInnerSelf_apply, RCLike.re_to_complex, ← Complex.conj_re,
    inner_conj_symm, re_inner_qSeriesCLM_self ha ξ]
  exact tsum_nonneg fun k ↦ mul_nonneg (Complex.nonneg_iff.mp (ha k)).1 (sq_nonneg _)

/-- Orthogonal projection `p = 1 - |ε₀⟩⟨ε₀|` onto $\ell^2(\mathbb{N}_{\ge 1}) \subset H_0$. -/
noncomputable def projTail : H₀ →L[ℂ] H₀ :=
  1 - InnerProductSpace.rankOne ℂ (basisVec 0) (basisVec 0)

@[simp]
theorem one_sub_projTail :
    1 - projTail = InnerProductSpace.rankOne ℂ (basisVec 0) (basisVec 0) := by
  exact sub_sub_cancel 1 _

/-- Evaluation formula for `projTail` on `H₀`. -/
theorem projTail_apply (ξ : H₀) : projTail ξ = ξ - ξ 0 • basisVec 0 := by
  simp [projTail, InnerProductSpace.rankOne_apply]

/-- `projTail` is self-adjoint. -/
theorem isSelfAdjoint_projTail : IsSelfAdjoint projTail :=
  (IsSelfAdjoint.one (H₀ →L[ℂ] H₀)).sub
    (InnerProductSpace.isPositive_rankOne_self (basisVec 0)).isSelfAdjoint

/-- `projTail` is idempotent. -/
theorem isIdempotentElem_projTail : IsIdempotentElem projTail := by
  rw [IsIdempotentElem]
  refine ContinuousLinearMap.ext fun ξ ↦ ?_
  change projTail (projTail ξ) = projTail ξ
  have happly : ∀ η : H₀, projTail η = η - η 0 • basisVec 0 := fun η ↦ by
    simp [projTail, InnerProductSpace.rankOne_apply]
  rw [happly, happly]
  have h0 : (ξ - ξ 0 • basisVec 0) 0 = 0 := by
    rw [lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply, Pi.smul_apply, basisVec_apply]
    simp
  rw [h0, zero_smul, sub_zero]

/-- `projTail` is a positive operator (`0 ≤ projTail`). -/
theorem nonneg_projTail : 0 ≤ projTail := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive]
  have hcomp : projTail.adjoint ∘L projTail = projTail := by
    rw [← ContinuousLinearMap.star_eq_adjoint, isSelfAdjoint_projTail.star_eq]
    exact isIdempotentElem_projTail
  rw [← hcomp]
  exact ContinuousLinearMap.isPositive_adjoint_comp_self projTail

@[simp]
theorem projTail_basisVec_zero : projTail (basisVec 0) = 0 := by
  simp [projTail, InnerProductSpace.rankOne_apply]

@[simp]
theorem projTail_basisVec_succ (k : ℕ) : projTail (basisVec (k + 1)) = basisVec (k + 1) := by
  simp [projTail, InnerProductSpace.rankOne_apply]

private lemma inner_basisVec_succ_qGen_succ (m j k : ℕ) :
    ⟪basisVec (j + 1), qGen (m + 1) (basisVec (k + 1))⟫_ℂ =
      if m = k ∧ j = k then 1 else 0 := by
  rw [inner_qGen_apply, basisVec_apply, basisVec_apply, basisVec_apply, basisVec_apply]
  simp only [@eq_comm ℕ 0, Nat.succ_ne_zero, ↓reduceIte, zero_add, Nat.add_right_cancel_iff]
  by_cases hmk : m = k <;> by_cases hjk : j = k <;> by_cases hmj : m = j <;>
    simp [hmk, hjk, hmj] <;>
    omega

/-- On $\ell^2(\mathbb{N}_{\ge 1})$, the compression `p q_a p` acts as the diagonal operator
$\mathrm{diag}(a_0, a_1, \dots)$ on the orthonormal basis `(ε_{k+1})_{k ≥ 0}`. -/
theorem inner_projTail_qSeriesCLM_projTail_basisVec (a : lp (fun _ : ℕ ↦ ℂ) 1) (j k : ℕ) :
    ⟪basisVec (j + 1), (projTail ∘L qSeriesCLM a ∘L projTail) (basisVec (k + 1))⟫_ℂ =
      if j = k then a k else 0 := by
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, projTail_basisVec_succ]
  have hadj : ⟪basisVec (j + 1), projTail (qSeriesCLM a (basisVec (k + 1)))⟫_ℂ =
      ⟪projTail (basisVec (j + 1)), qSeriesCLM a (basisVec (k + 1))⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_left projTail,
      ← ContinuousLinearMap.star_eq_adjoint, isSelfAdjoint_projTail.star_eq]
  rw [hadj, projTail_basisVec_succ]
  have hs1 : Summable (fun m : ℕ ↦ (a m • qGen (m + 1)) (basisVec (k + 1))) :=
    (ContinuousLinearMap.apply ℂ H₀ (basisVec (k + 1))).summable (summable_smul_qGen a)
  have h1 : qSeriesCLM a (basisVec (k + 1)) =
      ∑' m : ℕ, (a m • qGen (m + 1)) (basisVec (k + 1)) := by
    rw [qSeriesCLM_apply]
    exact (ContinuousLinearMap.apply ℂ H₀ (basisVec (k + 1))).map_tsum (summable_smul_qGen a)
  have h2 : ⟪basisVec (j + 1), qSeriesCLM a (basisVec (k + 1))⟫_ℂ =
      ∑' m : ℕ, ⟪basisVec (j + 1), (a m • qGen (m + 1)) (basisVec (k + 1))⟫_ℂ := by
    rw [h1]
    exact (innerSL ℂ (basisVec (j + 1))).map_tsum hs1
  rw [h2]
  have hterm : (fun m : ℕ ↦ ⟪basisVec (j + 1), (a m • qGen (m + 1)) (basisVec (k + 1))⟫_ℂ) =
      fun m : ℕ ↦ if m = k then (if j = k then (a k : ℂ) else 0) else 0 := by
    ext m
    rw [smul_apply, inner_smul_right, inner_basisVec_succ_qGen_succ]
    by_cases hmk : m = k <;> by_cases hjk : j = k <;>
      simp only [hmk, hjk, and_self, and_true, and_false, ↓reduceIte, mul_one, mul_zero]
  rw [hterm, tsum_ite_eq]

/-- Test vector $\eta_n = \varepsilon_0 - \sum_{k=0}^{n-1} \varepsilon_{k+1} \in H_0$. -/
noncomputable def etaVec (n : ℕ) : H₀ :=
  basisVec 0 - ∑ k ∈ Finset.range n, basisVec (k + 1)

private noncomputable def sumBasisSucc (n : ℕ) : H₀ :=
  ∑ k ∈ Finset.range n, basisVec (k + 1)

private lemma sumBasisSucc_apply (n i : ℕ) :
    sumBasisSucc n i = if 1 ≤ i ∧ i ≤ n then 1 else 0 := by
  induction n with
  | zero =>
    simp [sumBasisSucc]
    omega
  | succ n ih =>
    rw [sumBasisSucc, Finset.sum_range_succ, ← sumBasisSucc, lp.coeFn_add, Pi.add_apply,
      ih, basisVec_apply]
    split_ifs <;> simp_all <;> omega

@[simp]
theorem etaVec_apply_zero (n : ℕ) : etaVec n 0 = 1 := by
  have h : etaVec n = basisVec 0 - sumBasisSucc n := rfl
  rw [h, lp.coeFn_sub, Pi.sub_apply, basisVec_apply, sumBasisSucc_apply]
  simp

@[simp]
theorem etaVec_apply_succ (n k : ℕ) : etaVec n (k + 1) = if k < n then -1 else 0 := by
  have h : etaVec n = basisVec 0 - sumBasisSucc n := rfl
  rw [h, lp.coeFn_sub, Pi.sub_apply, basisVec_apply, sumBasisSucc_apply]
  split_ifs <;> simp_all

/-- Exact tail formula `(⟪η_n, q_a η_n⟫).re = ∑' k, (a (k + n)).re` for non-negative
`a ∈ ℓ¹(ℕ)`. -/
theorem re_inner_qSeriesCLM_etaVec {a : lp (fun _ : ℕ ↦ ℂ) 1} (ha : ∀ k, 0 ≤ a k) (n : ℕ) :
    (⟪etaVec n, qSeriesCLM a (etaVec n)⟫_ℂ).re = ∑' k : ℕ, (a (k + n)).re := by
  rw [re_inner_qSeriesCLM_self ha (etaVec n)]
  have hterm : (fun k : ℕ ↦ (a k).re * ‖etaVec n 0 + etaVec n (k + 1)‖ ^ 2) =
      fun k : ℕ ↦ if k < n then 0 else (a k).re := by
    ext k
    rw [etaVec_apply_zero, etaVec_apply_succ]
    split_ifs <;> norm_num
  rw [hterm]
  have hs : Summable (fun k : ℕ ↦ (a k).re) :=
    Complex.reCLM.summable (Summable.of_norm (summable_norm_lp_one a))
  have hzero : ∑ k ∈ Finset.range n, (if k < n then (0 : ℝ) else (a k).re) = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by simp [Finset.mem_range.mp hk]
  have htail : (fun k : ℕ ↦ if k + n < n then (0 : ℝ) else (a (k + n)).re) =
      fun k : ℕ ↦ (a (k + n)).re := by
    ext k
    simp [show ¬ (k + n < n) by omega]
  have hs_ite : Summable (fun k : ℕ ↦ if k < n then (0 : ℝ) else (a k).re) :=
    Summable.of_nonneg_of_le
      (fun k ↦ by split_ifs <;> simp [(Complex.nonneg_iff.mp (ha k)).1])
      (fun k ↦ by split_ifs <;> simp [(Complex.nonneg_iff.mp (ha k)).1]) hs
  rw [← hs_ite.sum_add_tsum_nat_add n, hzero, zero_add, htail]

/-- For every non-negative `a ∈ ℓ¹(ℕ)`, `(⟪η_n, q_a η_n⟫).re → 0` as `n → ∞`. -/
theorem tendsto_re_inner_qSeriesCLM_etaVec {a : lp (fun _ : ℕ ↦ ℂ) 1} (ha : ∀ k, 0 ≤ a k) :
    Tendsto (fun n : ℕ ↦ (⟪etaVec n, qSeriesCLM a (etaVec n)⟫_ℂ).re)
      Filter.atTop (𝓝 0) := by
  simp_rw [re_inner_qSeriesCLM_etaVec ha]
  have hs : Summable (fun k : ℕ ↦ (a k).re) :=
    Complex.reCLM.summable (Summable.of_norm (summable_norm_lp_one a))
  exact tendsto_sum_nat_add (fun k ↦ (a k).re)

end Papers.arxiv_2608_23896
