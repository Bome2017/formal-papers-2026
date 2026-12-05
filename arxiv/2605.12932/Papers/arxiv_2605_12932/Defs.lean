module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ren-Cang Li, Li Wang, Mei Yang, "An NPDo
   Approach for Tensor Block-Diagonalization", arXiv:2605.12932,
   https://arxiv.org/abs/2605.12932. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.TensorProduct.Rank
public import PaperLib.Optimization.NonlinearProgramming.CoupledTrace

/-!
# Principal Tensor Block-Diagonalization Carriers, Partitions, and NPDo Model Definitions

Core mathematical definitions and foundational algebraic/topological APIs for *An NPDo Approach for
Tensor Block-Diagonalization* (`arXiv:2605.12932`), proved under standard Lean axioms inside
`namespace Papers.arxiv_2605_12932`:

1. **Multiway tensor Frobenius geometry (`tensorFrobNorm`)**: complex/real `[RCLike 𝕜]` Euclidean
   `ℓ²` Frobenius norm `‖B‖_F`, mode-`ℓ` unfolding isometry `‖B_{ufd,ℓ}‖_F = ‖B‖_F`, adjointness
   of `Matrix.multilinearContract`, and unitary-column contraction norm preservation.
2. **Contiguous mode partitions and block extraction (`blockOffset`, `blockEmbed`, `colBlock`,
   `diagCoreBlock`, `blockDiag`, `IsBlockDiagTensor`)**: partitions `τ_{k_ℓ} = (k_{ℓ1}, …, k_{ℓt})`
   with `∑_s k_{ℓs} = k_ℓ`, column-block slices `P_{ℓs}`, core tensor `T = B ×₁ P₁ᴴ ⋯ ×ₘ Pₘᴴ`, and
   `(τ_{k₁}, …, τ_{kₘ})`-block diagonal operator `BDiag`.
3. **PTBD objective, complementary unfoldings, partial gradients, KKT conditions, and Algorithm 3.1
   (`ptbdObj`, `ptbdApproxErrSq`, `complModeUnfold`, `modeGram`, `ptbdScaledGrad`, `IsPTBDKKT`,
   `IsPTBDPolarKKT`, `gsIntermTuple`, `IsAltNPDoSeq`)**: objective `f(P₁, …, Pₘ)`, sum-of-blocks
   and coupled-trace identities, mode-`ℓ` partial gradient `ℋ_ℓ` (with `2 • ℋ_ℓ` equal to
   `Matrix.coupledTraceGrad`), KKT and polar-KKT predicates, and Gauss–Seidel alternating NPDo
   trajectories.

## Main declarations

* `Papers.arxiv_2605_12932.tensorFrobNorm`, `Papers.arxiv_2605_12932.FactorTuple`,
  `Papers.arxiv_2605_12932.stiefelTupleSet`.
* `Papers.arxiv_2605_12932.blockOffset`, `Papers.arxiv_2605_12932.blockEmbed`,
  `Papers.arxiv_2605_12932.colBlock`, `Papers.arxiv_2605_12932.coreTensor`,
  `Papers.arxiv_2605_12932.diagCoreBlock`, `Papers.arxiv_2605_12932.IsInDiagBlock`,
  `Papers.arxiv_2605_12932.blockDiag`, `Papers.arxiv_2605_12932.IsBlockDiagTensor`.
* `Papers.arxiv_2605_12932.ptbdObj`, `Papers.arxiv_2605_12932.ptbdApproxErrSq`,
  `Papers.arxiv_2605_12932.complModeUnfold`, `Papers.arxiv_2605_12932.modeGram`,
  `Papers.arxiv_2605_12932.ptbdScaledGrad`, `Papers.arxiv_2605_12932.symMatrix`,
  `Papers.arxiv_2605_12932.ptbdResidual`, `Papers.arxiv_2605_12932.IsPTBDKKT`,
  `Papers.arxiv_2605_12932.IsPTBDPolarKKT`, `Papers.arxiv_2605_12932.gsIntermTuple`,
  `Papers.arxiv_2605_12932.IsAltNPDoSeq`.

## Source correspondence

- `NPDo4TensorV2.tex` (`arXiv:2605.12932`), Section 1
  (`\label{sec:intro}`, `\eqref{eq:ufd,j}`--`\eqref{eq:opt-PBTD}`) and Section 3.1
  (`\label{ssec:NPDo-alt:PBTD}`, `\eqref{eq:UVW-part'n}`--`\eqref{eq:PBTD:KKTatMAX}`,
  Algorithm `\label{alg:NPDo:PBTD}`, and `\eqref{eq:scrH4proof}`).

## Formalization Notes

- In `\eqref{eq:opt-PBTD-partdiff}` (line 688), the final block column writes `P_{i_{m-1}1}` for
  `P_{i_{m-1}t}` and omits the scalar factor `2` of the Euclidean gradient `\eqref{eq:f(P+E)}`
  (compare `\eqref{eq:scrH-NPDo}`); `ptbdScaledGrad` formalizes `[H_{ℓ1} P_{ℓ1}, …, H_{ℓt} P_{ℓt}]`
  with exact block-`s` indexing and records `(2 : 𝕜) • ptbdScaledGrad = coupledTraceGrad`. See
  `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2605_12932

open Filter Matrix Topology
open scoped BigOperators ComplexOrder InnerProductSpace MatrixOrder

/-! ### 1. Multiway Tensor Frobenius Norm, Unfolding Isometry, and Unitary Contractions -/

section TensorFrobenius

/-- The Euclidean Frobenius norm `‖B‖_F = (∑_{i₁,…,iₘ} ‖B(i₁,…,iₘ)‖^2)^{1/2}` of an `m`-mode
coordinate tensor `B : ((ℓ : Fin m) → Fin (n ℓ)) → 𝕜`. -/
noncomputable def tensorFrobNorm {𝕜 : Type*} [RCLike 𝕜] {m : ℕ} {n : Fin m → ℕ}
    (B : ((ℓ : Fin m) → Fin (n ℓ)) → 𝕜) : ℝ :=
  ‖WithLp.toLp 2 B‖

/-- Definitional expansion of `tensorFrobNorm`. -/
theorem tensorFrobNorm_def {𝕜 : Type*} [RCLike 𝕜] {m : ℕ} {n : Fin m → ℕ}
    (B : ((ℓ : Fin m) → Fin (n ℓ)) → 𝕜) :
    tensorFrobNorm B = ‖WithLp.toLp 2 B‖ := Eq.refl _

@[simp]
theorem tensorFrobNorm_zero {𝕜 : Type*} [RCLike 𝕜] {m : ℕ} {n : Fin m → ℕ} :
    tensorFrobNorm (0 : ((ℓ : Fin m) → Fin (n ℓ)) → 𝕜) = 0 := by
  simp [tensorFrobNorm_def]

theorem tensorFrobNorm_nonneg {𝕜 : Type*} [RCLike 𝕜] {m : ℕ} {n : Fin m → ℕ}
    (B : ((ℓ : Fin m) → Fin (n ℓ)) → 𝕜) : 0 ≤ tensorFrobNorm B :=
  norm_nonneg _

@[simp]
theorem tensorFrobNorm_eq_zero_iff {𝕜 : Type*} [RCLike 𝕜] {m : ℕ} {n : Fin m → ℕ}
    {B : ((ℓ : Fin m) → Fin (n ℓ)) → 𝕜} :
    tensorFrobNorm B = 0 ↔ B = 0 := by
  rw [tensorFrobNorm_def, norm_eq_zero]
  exact ⟨fun h ↦ congrArg WithLp.ofLp h, fun h ↦ by subst h; rfl⟩

theorem tensorFrobNorm_sq {𝕜 : Type*} [RCLike 𝕜] {m : ℕ} {n : Fin m → ℕ}
    (B : ((ℓ : Fin m) → Fin (n ℓ)) → 𝕜) :
    tensorFrobNorm B ^ 2 = ∑ idx : (ℓ : Fin m) → Fin (n ℓ), ‖B idx‖ ^ 2 := by
  rw [tensorFrobNorm_def, EuclideanSpace.norm_sq_eq]

@[simp]
theorem tensorFrobNorm_neg {𝕜 : Type*} [RCLike 𝕜] {m : ℕ} {n : Fin m → ℕ}
    (B : ((ℓ : Fin m) → Fin (n ℓ)) → 𝕜) : tensorFrobNorm (-B) = tensorFrobNorm B := by
  rw [tensorFrobNorm_def, tensorFrobNorm_def, WithLp.toLp_neg, norm_neg]

theorem tensorFrobNorm_smul {𝕜 : Type*} [RCLike 𝕜] {m : ℕ} {n : Fin m → ℕ}
    (c : 𝕜) (B : ((ℓ : Fin m) → Fin (n ℓ)) → 𝕜) :
    tensorFrobNorm (c • B) = ‖c‖ * tensorFrobNorm B := by
  rw [tensorFrobNorm_def, tensorFrobNorm_def, WithLp.toLp_smul, norm_smul]

theorem continuous_tensorFrobNorm {𝕜 : Type*} [RCLike 𝕜] {m : ℕ} {n : Fin m → ℕ} :
    Continuous (tensorFrobNorm (𝕜 := 𝕜) (m := m) (n := n)) := by
  have hsq : Continuous fun B : ((ℓ : Fin m) → Fin (n ℓ)) → 𝕜 ↦ tensorFrobNorm B ^ 2 := by
    simp_rw [tensorFrobNorm_sq]
    fun_prop
  have heq : (tensorFrobNorm (𝕜 := 𝕜) (m := m) (n := n)) =
      fun B ↦ Real.sqrt (tensorFrobNorm B ^ 2) :=
    funext fun B ↦ (Real.sqrt_sq (tensorFrobNorm_nonneg B)).symm
  rw [heq]
  exact Real.continuous_sqrt.comp hsq

private def unfoldIndexEquiv {m : ℕ} (n : Fin m → ℕ) (ℓ : Fin m) :
    (Fin (n ℓ) × ((j : {j : Fin m // j ≠ ℓ}) → Fin (n j.1))) ≃ ((j : Fin m) → Fin (n j)) where
  toFun p j := if h : j = ℓ then h ▸ p.1 else p.2 ⟨j, h⟩
  invFun idx := (idx ℓ, fun j ↦ idx j.1)
  left_inv p := by
    ext
    · simp
    · rename_i j; simp [j.2]
  right_inv idx := by
    ext j; by_cases h : j = ℓ
    · subst h; simp
    · simp [h]

open scoped Matrix.Norms.Frobenius in
/-- Squared Frobenius norm of any matrix over `[RCLike 𝕜]` equals the sum of squared entry norms
and the real trace `RCLike.re (Aᴴ * A).trace`. -/
theorem matrix_frobenius_norm_sq_eq_sum {𝕜 α β : Type*} [RCLike 𝕜] [Fintype α] [Fintype β]
    (A : Matrix α β 𝕜) : ‖A‖ ^ 2 = ∑ i : α, ∑ j : β, ‖A i j‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_inner_def]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  exact real_inner_self_eq_norm_sq (A i j)

open scoped Matrix.Norms.Frobenius in
/-- Squared Frobenius norm of `A : Matrix α β 𝕜` equals `RCLike.re (Aᴴ * A).trace`. -/
theorem matrix_frobenius_norm_sq_eq_re_trace {𝕜 α β : Type*} [RCLike 𝕜] [Fintype α] [Fintype β]
    (A : Matrix α β 𝕜) : ‖A‖ ^ 2 = RCLike.re (Aᴴ * A).trace := by
  have h := congrArg RCLike.re (inner_self_eq_norm_sq_to_K (𝕜 := 𝕜) A)
  rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul] at h
  simpa using h.symm

open scoped Matrix.Norms.Frobenius in
/-- Mode-`ℓ` matricization preserves squared Frobenius norm: `‖modeUnfold ℓ B‖_F^2 = ‖B‖_F^2`. -/
theorem frobenius_norm_sq_modeUnfold {𝕜 : Type*} [RCLike 𝕜] {m : ℕ} {n : Fin m → ℕ}
    (ℓ : Fin m) (B : ((j : Fin m) → Fin (n j)) → 𝕜) :
    ‖Matrix.modeUnfold ℓ B‖ ^ 2 = tensorFrobNorm B ^ 2 := by
  rw [matrix_frobenius_norm_sq_eq_sum, tensorFrobNorm_sq,
    ← Fintype.sum_prod_type' fun i rest ↦ ‖Matrix.modeUnfold ℓ B i rest‖ ^ 2]
  exact Fintype.sum_equiv (unfoldIndexEquiv n ℓ)
    (fun p ↦ ‖Matrix.modeUnfold ℓ B p.1 p.2‖ ^ 2) (fun idx ↦ ‖B idx‖ ^ 2)
    fun p ↦ by simp [unfoldIndexEquiv, Matrix.modeUnfold_apply]

open scoped Matrix.Norms.Frobenius in
/-- Mode-`ℓ` matricization preserves the Frobenius norm: `‖modeUnfold ℓ B‖_F = ‖B‖_F`. -/
theorem frobenius_norm_modeUnfold {𝕜 : Type*} [RCLike 𝕜] {m : ℕ} {n : Fin m → ℕ}
    (ℓ : Fin m) (B : ((j : Fin m) → Fin (n j)) → 𝕜) :
    ‖Matrix.modeUnfold ℓ B‖ = tensorFrobNorm B := by
  have h := congrArg Real.sqrt (frobenius_norm_sq_modeUnfold ℓ B)
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (tensorFrobNorm_nonneg _)] at h

/-- Conjugate-transpose adjointness of `Matrix.multilinearContract` with respect to the `ℓ²`
inner product over `[RCLike 𝕜]`. -/
theorem inner_multilinearContract_eq {𝕜 : Type*} [RCLike 𝕜] {m : ℕ} {n k : Fin m → ℕ}
    (U : (ℓ : Fin m) → Matrix (Fin (n ℓ)) (Fin (k ℓ)) 𝕜)
    (A : ((ℓ : Fin m) → Fin (k ℓ)) → 𝕜) (B : ((ℓ : Fin m) → Fin (n ℓ)) → 𝕜) :
    ⟪WithLp.toLp 2 (Matrix.multilinearContract U A), WithLp.toLp 2 B⟫_𝕜 =
      ⟪WithLp.toLp 2 A, WithLp.toLp 2 (Matrix.multilinearContract (fun ℓ ↦ (U ℓ)ᴴ) B)⟫_𝕜 := by
  simp only [PiLp.inner_apply, Matrix.multilinearContract_apply,
    RCLike.inner_apply, map_sum, Finset.sum_mul, Finset.mul_sum, map_mul, map_prod,
    conjTranspose_apply, RCLike.star_def]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω _ ↦ Finset.sum_congr rfl fun θ _ ↦ ?_
  ring

/-- Contracting along unitary-column factor matrices preserves `ℓ²` inner products. -/
theorem inner_multilinearContract_of_isUnitaryCols {𝕜 : Type*} [RCLike 𝕜] {m : ℕ}
    {n k : Fin m → ℕ} {U : (ℓ : Fin m) → Matrix (Fin (n ℓ)) (Fin (k ℓ)) 𝕜}
    (hU : ∀ ℓ, (U ℓ).IsUnitaryCols) (A₁ A₂ : ((ℓ : Fin m) → Fin (k ℓ)) → 𝕜) :
    ⟪WithLp.toLp 2 (Matrix.multilinearContract U A₁),
      WithLp.toLp 2 (Matrix.multilinearContract U A₂)⟫_𝕜 =
      ⟪WithLp.toLp 2 A₁, WithLp.toLp 2 A₂⟫_𝕜 := by
  rw [inner_multilinearContract_eq, Matrix.multilinearContract_multilinearContract,
    show (fun ℓ ↦ (U ℓ)ᴴ * U ℓ) = fun ℓ ↦ 1 from funext fun ℓ ↦ isUnitaryCols_iff.mp (hU ℓ),
    Matrix.multilinearContract_one]

/-- Contracting along unitary-column factor matrices preserves `tensorFrobNorm`. -/
theorem tensorFrobNorm_multilinearContract_of_isUnitaryCols {𝕜 : Type*} [RCLike 𝕜] {m : ℕ}
    {n k : Fin m → ℕ} {U : (ℓ : Fin m) → Matrix (Fin (n ℓ)) (Fin (k ℓ)) 𝕜}
    (hU : ∀ ℓ, (U ℓ).IsUnitaryCols) (A : ((ℓ : Fin m) → Fin (k ℓ)) → 𝕜) :
    tensorFrobNorm (Matrix.multilinearContract U A) = tensorFrobNorm A := by
  have hsq : tensorFrobNorm (Matrix.multilinearContract U A) ^ 2 = tensorFrobNorm A ^ 2 := by
    rw [tensorFrobNorm_def, tensorFrobNorm_def, ← RCLike.ofReal_inj (K := 𝕜), RCLike.ofReal_pow,
      RCLike.ofReal_pow, ← inner_self_eq_norm_sq_to_K, ← inner_self_eq_norm_sq_to_K,
      inner_multilinearContract_of_isUnitaryCols hU]
  have h := congrArg Real.sqrt hsq
  rwa [Real.sqrt_sq (tensorFrobNorm_nonneg _), Real.sqrt_sq (tensorFrobNorm_nonneg _)] at h

end TensorFrobenius

/-! ### 2. Contiguous Mode Partitions `τ_{k_ℓ}` and Column-Block Extraction -/

section ModePartitions

/-- Prefix offset `∑_{j < s} b j` for the `s`-th contiguous block of a partition `b : Fin t → ℕ`. -/
def blockOffset {t : ℕ} (b : Fin t → ℕ) (s : Fin t) : ℕ :=
  ∑ j ∈ Finset.univ.filter (· < s), b j

/-- Definitional expansion of `blockOffset`. -/
theorem blockOffset_def {t : ℕ} (b : Fin t → ℕ) (s : Fin t) :
    blockOffset b s = ∑ j ∈ Finset.univ.filter (· < s), b j := Eq.refl _

@[simp]
theorem blockOffset_zero {t : ℕ} (b : Fin (t + 1) → ℕ) : blockOffset b 0 = 0 := by
  rw [blockOffset_def]
  exact Finset.sum_eq_zero fun j hj ↦ absurd (Finset.mem_filter.mp hj).2 (Fin.not_lt_zero j)

theorem blockOffset_add_le_of_lt {t : ℕ} (b : Fin t → ℕ) {s₁ s₂ : Fin t} (h : s₁ < s₂) :
    blockOffset b s₁ + b s₁ ≤ blockOffset b s₂ := by
  rw [blockOffset_def, blockOffset_def]
  have hsub : insert s₁ (Finset.univ.filter (· < s₁)) ⊆ Finset.univ.filter (· < s₂) := by
    intro j hj; simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    rcases hj with rfl | hjlt; · exact h
    · exact hjlt.trans h
  have hmem : s₁ ∉ Finset.univ.filter (· < s₁) := by simp
  calc (∑ j ∈ Finset.univ.filter (· < s₁), b j) + b s₁
      = ∑ j ∈ insert s₁ (Finset.univ.filter (· < s₁)), b j := by
          rw [Finset.sum_insert hmem, add_comm]
    _ ≤ ∑ j ∈ Finset.univ.filter (· < s₂), b j := Finset.sum_le_sum_of_subset hsub

theorem blockOffset_add_lt_sum {t : ℕ} (b : Fin t → ℕ) (s : Fin t) (r : Fin (b s)) :
    blockOffset b s + r.1 < ∑ j : Fin t, b j := by
  have hsub : insert s (Finset.univ.filter (· < s)) ⊆ Finset.univ := Finset.subset_univ _
  have hmem : s ∉ Finset.univ.filter (· < s) := by simp
  have hle : blockOffset b s + b s ≤ ∑ j : Fin t, b j := by
    calc blockOffset b s + b s
        = ∑ j ∈ insert s (Finset.univ.filter (· < s)), b j := by
            rw [blockOffset_def, Finset.sum_insert hmem, add_comm]
      _ ≤ ∑ j : Fin t, b j := Finset.sum_le_sum_of_subset hsub
  omega

/-- Order-preserving index embedding of block `s` into `Fin k` when `∑ s, b s = k`. -/
def blockEmbed {t : ℕ} (b : Fin t → ℕ) {k : ℕ} (hk : ∑ s : Fin t, b s = k) (s : Fin t) :
    Fin (b s) ↪o Fin k :=
  OrderEmbedding.ofStrictMono
    (fun r ↦ ⟨blockOffset b s + r.1, hk ▸ blockOffset_add_lt_sum b s r⟩)
    fun _ _ h ↦ Fin.mk_lt_mk.mpr (Nat.add_lt_add_left h _)

/-- Definitional characterization of `blockEmbed` on underlying `ℕ` values. -/
@[simp, grind =]
theorem blockEmbed_val {t : ℕ} (b : Fin t → ℕ) {k : ℕ} (hk : ∑ s : Fin t, b s = k)
    (s : Fin t) (r : Fin (b s)) : (blockEmbed b hk s r).1 = blockOffset b s + r.1 := Eq.refl _

/-- Distinct block indices `s₁ ≠ s₂` have disjoint `blockEmbed` images. -/
theorem blockEmbed_ne_of_ne {t : ℕ} (b : Fin t → ℕ) {k : ℕ} (hk : ∑ s : Fin t, b s = k)
    {s₁ s₂ : Fin t} (hne : s₁ ≠ s₂) (r₁ : Fin (b s₁)) (r₂ : Fin (b s₂)) :
    blockEmbed b hk s₁ r₁ ≠ blockEmbed b hk s₂ r₂ := by
  intro heq; have hv := congrArg Fin.val heq
  simp only [blockEmbed_val] at hv
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := blockOffset_add_le_of_lt b hlt; omega
  · have := blockOffset_add_le_of_lt b hgt; omega

/-- Canonical bijection between `(s : Fin t) × Fin (b s)` and `Fin k` for `∑ s, b s = k`. -/
noncomputable def blockSigmaEquiv {t : ℕ} (b : Fin t → ℕ) {k : ℕ} (hk : ∑ s : Fin t, b s = k) :
    ((s : Fin t) × Fin (b s)) ≃ Fin k := by
  refine Equiv.ofBijective (fun p ↦ blockEmbed b hk p.1 p.2) ?_
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun p₁ p₂ heq ↦ ?_, by simp [hk]⟩
  by_cases hs : p₁.1 = p₂.1
  · cases p₁ with | mk s₁ r₁ => cases p₂ with | mk s₂ r₂ =>
      dsimp at hs; subst hs
      exact Sigma.ext rfl (heq_of_eq ((blockEmbed b hk s₁).injective heq))
  · exact absurd heq (blockEmbed_ne_of_ne b hk hs p₁.2 p₂.2)

@[simp]
theorem blockSigmaEquiv_apply {t : ℕ} (b : Fin t → ℕ) {k : ℕ} (hk : ∑ s : Fin t, b s = k)
    (p : (s : Fin t) × Fin (b s)) : blockSigmaEquiv b hk p = blockEmbed b hk p.1 p.2 := Eq.refl _

/-- Every index `idx : Fin k` belongs to a unique block `(s, r)`. -/
theorem existsUnique_blockEmbed {t : ℕ} (b : Fin t → ℕ) {k : ℕ} (hk : ∑ s : Fin t, b s = k)
    (idx : Fin k) : ∃! p : (s : Fin t) × Fin (b s), blockEmbed b hk p.1 p.2 = idx :=
  (blockSigmaEquiv b hk).bijective.existsUnique idx

/-- Column-selection matrix `J_{ℓ s}` for block `s` of partition `(b, hk)`. -/
def blockColSelector (𝕜 : Type*) [Semiring 𝕜] {t k : ℕ} (b : Fin t → ℕ)
    (hk : ∑ s : Fin t, b s = k) (s : Fin t) : Matrix (Fin k) (Fin (b s)) 𝕜 :=
  Matrix.colSelection (blockEmbed b hk s)

theorem blockColSelector_def (𝕜 : Type*) [Semiring 𝕜] {t k : ℕ} (b : Fin t → ℕ)
    (hk : ∑ s : Fin t, b s = k) (s : Fin t) :
    blockColSelector 𝕜 b hk s = Matrix.colSelection (blockEmbed b hk s) := Eq.refl _

@[simp, grind =]
theorem blockColSelector_apply (𝕜 : Type*) [Semiring 𝕜] {t k : ℕ} (b : Fin t → ℕ)
    (hk : ∑ s : Fin t, b s = k) (s : Fin t) (a : Fin k) (r : Fin (b s)) :
    blockColSelector 𝕜 b hk s a r = if a = blockEmbed b hk s r then 1 else 0 := by
  rw [blockColSelector_def, Matrix.colSelection_apply]

theorem isUnitaryCols_blockColSelector (𝕜 : Type*) [Semiring 𝕜] [StarRing 𝕜] {t k : ℕ}
    (b : Fin t → ℕ) (hk : ∑ s : Fin t, b s = k) (s : Fin t) :
    (blockColSelector 𝕜 b hk s).IsUnitaryCols :=
  Matrix.isUnitaryCols_colSelection_of_injective (blockEmbed b hk s).injective

theorem conjTranspose_blockColSelector_mul_of_ne (𝕜 : Type*) [Semiring 𝕜] [StarRing 𝕜] {t k : ℕ}
    (b : Fin t → ℕ) (hk : ∑ s : Fin t, b s = k) {s₁ s₂ : Fin t} (hne : s₁ ≠ s₂) :
    (blockColSelector 𝕜 b hk s₁)ᴴ * blockColSelector 𝕜 b hk s₂ = 0 := by
  ext r₁ r₂; simp only [Matrix.mul_apply, conjTranspose_apply, blockColSelector_apply]
  refine Finset.sum_eq_zero fun a _ ↦ ?_
  by_cases ha : a = blockEmbed b hk s₁ r₁
  · subst ha; simp [blockEmbed_ne_of_ne b hk hne r₁ r₂]
  · simp [ha]

theorem sum_blockColSelector_mul_conjTranspose (𝕜 : Type*) [Semiring 𝕜] [StarRing 𝕜] {t k : ℕ}
    (b : Fin t → ℕ) (hk : ∑ s : Fin t, b s = k) :
    ∑ s : Fin t, blockColSelector 𝕜 b hk s * (blockColSelector 𝕜 b hk s)ᴴ = 1 := by
  ext a₁ a₂
  obtain ⟨⟨s₁, r₁⟩, hp₁, huniq₁⟩ := existsUnique_blockEmbed b hk a₁
  dsimp at hp₁
  simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, blockColSelector_apply,
    Matrix.one_apply]
  rw [Finset.sum_eq_single s₁ (fun s _ hs ↦ Finset.sum_eq_zero fun r _ ↦ by
      have hne : a₁ ≠ blockEmbed b hk s r := fun h ↦
        hs (congrArg Sigma.fst (huniq₁ ⟨s, r⟩ h.symm))
      simp [hne])
    (fun h ↦ (h (Finset.mem_univ s₁)).elim)]
  rw [Finset.sum_eq_single r₁ (fun r _ hr ↦ by
      have hne : a₁ ≠ blockEmbed b hk s₁ r := fun h ↦
        hr ((blockEmbed b hk s₁).injective (hp₁.trans h).symm)
      simp [hne])
    (fun h ↦ (h (Finset.mem_univ r₁)).elim)]
  subst hp₁
  by_cases h12 : a₂ = blockEmbed b hk s₁ r₁ <;> simp [h12, eq_comm]

/-- The `s`-th column block `P_{ℓ s} = P * J_{ℓ s} ∈ 𝕜^{n × b_s}` (`\eqref{eq:UVW-part'n}`). -/
def colBlock {𝕜 : Type*} [Semiring 𝕜] {n t k : ℕ} (b : Fin t → ℕ) (hk : ∑ s : Fin t, b s = k)
    (P : Matrix (Fin n) (Fin k) 𝕜) (s : Fin t) : Matrix (Fin n) (Fin (b s)) 𝕜 :=
  P * blockColSelector 𝕜 b hk s

theorem colBlock_def {𝕜 : Type*} [Semiring 𝕜] {n t k : ℕ} (b : Fin t → ℕ)
    (hk : ∑ s : Fin t, b s = k) (P : Matrix (Fin n) (Fin k) 𝕜) (s : Fin t) :
    colBlock b hk P s = P * blockColSelector 𝕜 b hk s := Eq.refl _

@[simp, grind =]
theorem colBlock_apply {𝕜 : Type*} [Semiring 𝕜] {n t k : ℕ} (b : Fin t → ℕ)
    (hk : ∑ s : Fin t, b s = k) (P : Matrix (Fin n) (Fin k) 𝕜) (s : Fin t)
    (i : Fin n) (r : Fin (b s)) :
    colBlock b hk P s i r = P i (blockEmbed b hk s r) :=
  Matrix.mul_colSelection_apply P (blockEmbed b hk s) i r

theorem isUnitaryCols_colBlock {𝕜 : Type*} [CommSemiring 𝕜] [StarRing 𝕜] {n t k : ℕ}
    (b : Fin t → ℕ) (hk : ∑ s : Fin t, b s = k) {P : Matrix (Fin n) (Fin k) 𝕜}
    (hP : P.IsUnitaryCols) (s : Fin t) : (colBlock b hk P s).IsUnitaryCols :=
  hP.mul (isUnitaryCols_blockColSelector 𝕜 b hk s)

theorem sum_colBlock_mul_conjTranspose {𝕜 : Type*} [Semiring 𝕜] [StarRing 𝕜] {n t k : ℕ}
    (b : Fin t → ℕ) (hk : ∑ s : Fin t, b s = k) (P : Matrix (Fin n) (Fin k) 𝕜) :
    ∑ s : Fin t, colBlock b hk P s * (blockColSelector 𝕜 b hk s)ᴴ = P := by
  simp_rw [colBlock_def, Matrix.mul_assoc]
  rw [← Matrix.mul_sum, sum_blockColSelector_mul_conjTranspose, Matrix.mul_one]

end ModePartitions

/-! ### 3. Core Tensor, Block-Diagonal Projection `BDiag`, and PTBD Objective -/

section PTBDModel

/-- Tuple of mode factor matrices `(P₁, …, Pₘ) ∈ 𝕜^{n₁×k₁} × ⋯ × 𝕜^{nₘ×kₘ}`. -/
abbrev FactorTuple (𝕜 : Type*) {m : ℕ} (n k : Fin m → ℕ) : Type _ :=
  (ℓ : Fin m) → Matrix (Fin (n ℓ)) (Fin (k ℓ)) 𝕜

/-- The product Stiefel manifold `∏_{ℓ=1}^m St(k_ℓ, n_ℓ)`. -/
def stiefelTupleSet (𝕜 : Type*) [Semiring 𝕜] [StarRing 𝕜] {m : ℕ} (n k : Fin m → ℕ) :
    Set (FactorTuple 𝕜 n k) :=
  Set.pi Set.univ fun ℓ ↦ Matrix.unitaryColsSet 𝕜 (Fin (n ℓ)) (Fin (k ℓ))

theorem stiefelTupleSet_def (𝕜 : Type*) [Semiring 𝕜] [StarRing 𝕜] {m : ℕ} (n k : Fin m → ℕ) :
    stiefelTupleSet 𝕜 n k =
      Set.pi Set.univ fun ℓ ↦ Matrix.unitaryColsSet 𝕜 (Fin (n ℓ)) (Fin (k ℓ)) := Eq.refl _

@[simp, grind =]
theorem mem_stiefelTupleSet_iff {𝕜 : Type*} [Semiring 𝕜] [StarRing 𝕜] {m : ℕ}
    {n k : Fin m → ℕ} {P : FactorTuple 𝕜 n k} :
    P ∈ stiefelTupleSet 𝕜 n k ↔ ∀ ℓ : Fin m, (P ℓ).IsUnitaryCols := by
  simp [stiefelTupleSet_def]

theorem isClosed_stiefelTupleSet (𝕜 : Type*) [RCLike 𝕜] {m : ℕ} (n k : Fin m → ℕ) :
    IsClosed (stiefelTupleSet 𝕜 n k) :=
  isClosed_set_pi fun ℓ _ ↦ Matrix.isClosed_unitaryColsSet 𝕜 (Fin (n ℓ)) (Fin (k ℓ))

theorem isCompact_stiefelTupleSet (𝕜 : Type*) [RCLike 𝕜] {m : ℕ} (n k : Fin m → ℕ) :
    IsCompact (stiefelTupleSet 𝕜 n k) :=
  isCompact_univ_pi fun ℓ ↦ Matrix.isCompact_unitaryColsSet 𝕜 (Fin (n ℓ)) (Fin (k ℓ))

theorem stiefelTupleSet_nonempty_iff (𝕜 : Type*) [CommSemiring 𝕜] [StarRing 𝕜]
    [StrongRankCondition 𝕜] {m : ℕ} (n k : Fin m → ℕ) :
    (stiefelTupleSet 𝕜 n k).Nonempty ↔ ∀ ℓ : Fin m, k ℓ ≤ n ℓ := by
  constructor
  · rintro ⟨P, hP⟩ ℓ
    simpa using (mem_stiefelTupleSet_iff.mp hP ℓ).card_le
  · intro hle
    have hex : ∀ ℓ : Fin m, ∃ Pℓ, Pℓ ∈ Matrix.unitaryColsSet 𝕜 (Fin (n ℓ)) (Fin (k ℓ)) :=
      fun ℓ ↦ (Matrix.unitaryColsSet_nonempty_iff 𝕜 (Fin (n ℓ)) (Fin (k ℓ))).mpr
        (by simpa using hle ℓ)
    choose P hP using hex
    exact ⟨P, fun ℓ _ ↦ hP ℓ⟩

/-- Compressed core tensor `T := B ×₁ P₁ᴴ ×₂ P₂ᴴ ⋯ ×ₘ Pₘᴴ ∈ 𝕜^{k₁×⋯×kₘ}` (`\eqref{eq:C}`). -/
def coreTensor {𝕜 : Type*} [CommSemiring 𝕜] [StarRing 𝕜] {m : ℕ} {n k : Fin m → ℕ}
    (B : ((ℓ : Fin m) → Fin (n ℓ)) → 𝕜) (P : FactorTuple 𝕜 n k) :
    ((ℓ : Fin m) → Fin (k ℓ)) → 𝕜 :=
  Matrix.multilinearContract (fun ℓ ↦ (P ℓ)ᴴ) B

theorem coreTensor_def {𝕜 : Type*} [CommSemiring 𝕜] [StarRing 𝕜] {m : ℕ} {n k : Fin m → ℕ}
    (B : ((ℓ : Fin m) → Fin (n ℓ)) → 𝕜) (P : FactorTuple 𝕜 n k) :
    coreTensor B P = Matrix.multilinearContract (fun ℓ ↦ (P ℓ)ᴴ) B := Eq.refl _

@[simp, grind =]
theorem coreTensor_apply {𝕜 : Type*} [CommSemiring 𝕜] [StarRing 𝕜] {m : ℕ} {n k : Fin m → ℕ}
    (B : ((ℓ : Fin m) → Fin (n ℓ)) → 𝕜) (P : FactorTuple 𝕜 n k)
    (idx : (ℓ : Fin m) → Fin (k ℓ)) :
    coreTensor B P idx =
      ∑ θ : (ℓ : Fin m) → Fin (n ℓ), (∏ ℓ : Fin m, (P ℓ)ᴴ (idx ℓ) (θ ℓ)) * B θ := by
  rw [coreTensor_def, Matrix.multilinearContract_apply]

/-- The `s`-th diagonal core block `T_{s⋯s} ∈ 𝕜^{b_{1s}×⋯×b_{ms}}` (`\eqref{eq:BDiag-dfn}`). -/
def diagCoreBlock {𝕜 : Type*} {m t : ℕ} {k : Fin m → ℕ} (b : Fin m → Fin t → ℕ)
    (hk : ∀ ℓ, ∑ s, b ℓ s = k ℓ) (T : ((ℓ : Fin m) → Fin (k ℓ)) → 𝕜) (s : Fin t) :
    ((ℓ : Fin m) → Fin (b ℓ s)) → 𝕜 :=
  fun α ↦ T fun ℓ ↦ blockEmbed (b ℓ) (hk ℓ) s (α ℓ)

theorem diagCoreBlock_def {𝕜 : Type*} {m t : ℕ} {k : Fin m → ℕ} (b : Fin m → Fin t → ℕ)
    (hk : ∀ ℓ, ∑ s, b ℓ s = k ℓ) (T : ((ℓ : Fin m) → Fin (k ℓ)) → 𝕜) (s : Fin t) :
    diagCoreBlock b hk T s = fun α ↦ T fun ℓ ↦ blockEmbed (b ℓ) (hk ℓ) s (α ℓ) := Eq.refl _

@[simp, grind =]
theorem diagCoreBlock_apply {𝕜 : Type*} {m t : ℕ} {k : Fin m → ℕ} (b : Fin m → Fin t → ℕ)
    (hk : ∀ ℓ, ∑ s, b ℓ s = k ℓ) (T : ((ℓ : Fin m) → Fin (k ℓ)) → 𝕜) (s : Fin t)
    (α : (ℓ : Fin m) → Fin (b ℓ s)) :
    diagCoreBlock b hk T s α = T fun ℓ ↦ blockEmbed (b ℓ) (hk ℓ) s (α ℓ) := Eq.refl _

/-- Predicate asserting that multi-index `idx` lies in the `s`-th diagonal block `(s, …, s)`. -/
def IsInDiagBlock {m t : ℕ} {k : Fin m → ℕ} (b : Fin m → Fin t → ℕ)
    (hk : ∀ ℓ, ∑ s, b ℓ s = k ℓ) (s : Fin t) (idx : (ℓ : Fin m) → Fin (k ℓ)) : Prop :=
  ∀ ℓ : Fin m, ∃ r : Fin (b ℓ s), blockEmbed (b ℓ) (hk ℓ) s r = idx ℓ

@[simp, grind =]
theorem isInDiagBlock_iff {m t : ℕ} {k : Fin m → ℕ} (b : Fin m → Fin t → ℕ)
    (hk : ∀ ℓ, ∑ s, b ℓ s = k ℓ) (s : Fin t) (idx : (ℓ : Fin m) → Fin (k ℓ)) :
    IsInDiagBlock b hk s idx ↔
      ∀ ℓ : Fin m, ∃ r : Fin (b ℓ s), blockEmbed (b ℓ) (hk ℓ) s r = idx ℓ := Iff.rfl

theorem isInDiagBlock_unique {m t : ℕ} (hm : 1 ≤ m) {k : Fin m → ℕ} (b : Fin m → Fin t → ℕ)
    (hk : ∀ ℓ, ∑ s, b ℓ s = k ℓ) {s₁ s₂ : Fin t} {idx : (ℓ : Fin m) → Fin (k ℓ)}
    (h₁ : IsInDiagBlock b hk s₁ idx) (h₂ : IsInDiagBlock b hk s₂ idx) : s₁ = s₂ := by
  let ℓ₀ : Fin m := ⟨0, hm⟩
  obtain ⟨r₁, hr₁⟩ := h₁ ℓ₀
  obtain ⟨r₂, hr₂⟩ := h₂ ℓ₀
  by_contra hne
  exact blockEmbed_ne_of_ne (b ℓ₀) (hk ℓ₀) hne r₁ r₂ (hr₁.trans hr₂.symm)

/-- The `(τ_{k₁}, …, τ_{kₘ})`-block diagonal part `BDiag(T)` (`\eqref{eq:BDiag-dfn}`). -/
noncomputable def blockDiag {𝕜 : Type*} [Zero 𝕜] {m t : ℕ} {k : Fin m → ℕ}
    (b : Fin m → Fin t → ℕ) (hk : ∀ ℓ, ∑ s, b ℓ s = k ℓ)
    (T : ((ℓ : Fin m) → Fin (k ℓ)) → 𝕜) : ((ℓ : Fin m) → Fin (k ℓ)) → 𝕜 := by
  classical exact fun idx ↦ if ∃ s : Fin t, IsInDiagBlock b hk s idx then T idx else 0

theorem blockDiag_apply_of_mem {𝕜 : Type*} [Zero 𝕜] {m t : ℕ} {k : Fin m → ℕ}
    (b : Fin m → Fin t → ℕ) (hk : ∀ ℓ, ∑ s, b ℓ s = k ℓ)
    (T : ((ℓ : Fin m) → Fin (k ℓ)) → 𝕜) {idx : (ℓ : Fin m) → Fin (k ℓ)}
    (h : ∃ s : Fin t, IsInDiagBlock b hk s idx) : blockDiag b hk T idx = T idx := by
  rw [blockDiag]; split_ifs; rfl

theorem blockDiag_apply_of_not_mem {𝕜 : Type*} [Zero 𝕜] {m t : ℕ} {k : Fin m → ℕ}
    (b : Fin m → Fin t → ℕ) (hk : ∀ ℓ, ∑ s, b ℓ s = k ℓ)
    (T : ((ℓ : Fin m) → Fin (k ℓ)) → 𝕜) {idx : (ℓ : Fin m) → Fin (k ℓ)}
    (h : ¬ ∃ s : Fin t, IsInDiagBlock b hk s idx) : blockDiag b hk T idx = 0 := by
  rw [blockDiag]; split_ifs; rfl

/-- Predicate that a tensor `T` is `(τ_{k₁}, …, τ_{kₘ})`-block diagonal (all off-diagonal blocks
vanish, Section 1 line 372). -/
def IsBlockDiagTensor {𝕜 : Type*} [Zero 𝕜] {m t : ℕ} {k : Fin m → ℕ}
    (b : Fin m → Fin t → ℕ) (hk : ∀ ℓ, ∑ s, b ℓ s = k ℓ)
    (T : ((ℓ : Fin m) → Fin (k ℓ)) → 𝕜) : Prop :=
  ∀ idx : (ℓ : Fin m) → Fin (k ℓ), (¬ ∃ s : Fin t, IsInDiagBlock b hk s idx) → T idx = 0

@[simp]
theorem isBlockDiagTensor_iff_blockDiag_eq {𝕜 : Type*} [Zero 𝕜] {m t : ℕ} {k : Fin m → ℕ}
    (b : Fin m → Fin t → ℕ) (hk : ∀ ℓ, ∑ s, b ℓ s = k ℓ)
    (T : ((ℓ : Fin m) → Fin (k ℓ)) → 𝕜) :
    IsBlockDiagTensor b hk T ↔ blockDiag b hk T = T := by
  classical
  refine ⟨fun h ↦ funext fun idx ↦ ?_, fun heq idx hnot ↦ ?_⟩
  · by_cases hm : ∃ s, IsInDiagBlock b hk s idx
    · exact blockDiag_apply_of_mem b hk T hm
    · rw [blockDiag_apply_of_not_mem b hk T hm, h idx hm]
  · rw [← heq, blockDiag_apply_of_not_mem b hk T hnot]

/-- Principal tensor block-diagonalization objective
`f(P₁, …, Pₘ) = ‖BDiag(B ×₁ P₁ᴴ ⋯ ×ₘ Pₘᴴ)‖_F^2` (`\eqref{eq:opt-PBTD-obj}`). -/
noncomputable def ptbdObj {𝕜 : Type*} [RCLike 𝕜] {m t : ℕ} {n k : Fin m → ℕ}
    (B : ((ℓ : Fin m) → Fin (n ℓ)) → 𝕜) (b : Fin m → Fin t → ℕ)
    (hk : ∀ ℓ, ∑ s, b ℓ s = k ℓ) (P : FactorTuple 𝕜 n k) : ℝ :=
  tensorFrobNorm (blockDiag b hk (coreTensor B P)) ^ 2

theorem ptbdObj_def {𝕜 : Type*} [RCLike 𝕜] {m t : ℕ} {n k : Fin m → ℕ}
    (B : ((ℓ : Fin m) → Fin (n ℓ)) → 𝕜) (b : Fin m → Fin t → ℕ)
    (hk : ∀ ℓ, ∑ s, b ℓ s = k ℓ) (P : FactorTuple 𝕜 n k) :
    ptbdObj B b hk P = tensorFrobNorm (blockDiag b hk (coreTensor B P)) ^ 2 := Eq.refl _

theorem ptbdObj_nonneg {𝕜 : Type*} [RCLike 𝕜] {m t : ℕ} {n k : Fin m → ℕ}
    (B : ((ℓ : Fin m) → Fin (n ℓ)) → 𝕜) (b : Fin m → Fin t → ℕ)
    (hk : ∀ ℓ, ∑ s, b ℓ s = k ℓ) (P : FactorTuple 𝕜 n k) :
    0 ≤ ptbdObj B b hk P := sq_nonneg _

/-- Squared Frobenius reconstruction error
`‖B - BDiag(B ×₁ P₁ᴴ ⋯ ×ₘ Pₘᴴ) ×₁ P₁ ⋯ ×ₘ Pₘ‖_F^2` (`\eqref{eq:BTD}`, lines 430--433). -/
noncomputable def ptbdApproxErrSq {𝕜 : Type*} [RCLike 𝕜] {m t : ℕ} {n k : Fin m → ℕ}
    (B : ((ℓ : Fin m) → Fin (n ℓ)) → 𝕜) (b : Fin m → Fin t → ℕ)
    (hk : ∀ ℓ, ∑ s, b ℓ s = k ℓ) (P : FactorTuple 𝕜 n k) : ℝ :=
  tensorFrobNorm (B - Matrix.multilinearContract P (blockDiag b hk (coreTensor B P))) ^ 2

theorem ptbdApproxErrSq_def {𝕜 : Type*} [RCLike 𝕜] {m t : ℕ} {n k : Fin m → ℕ}
    (B : ((ℓ : Fin m) → Fin (n ℓ)) → 𝕜) (b : Fin m → Fin t → ℕ)
    (hk : ∀ ℓ, ∑ s, b ℓ s = k ℓ) (P : FactorTuple 𝕜 n k) :
    ptbdApproxErrSq B b hk P =
      tensorFrobNorm (B - Matrix.multilinearContract P (blockDiag b hk (coreTensor B P))) ^ 2 :=
  Eq.refl _

end PTBDModel

/-! ### 4. Complementary-Mode Unfolding `C_{ℓ s}`, Mode Gram `H_{ℓ s}`, Gradient `ℋ_ℓ`, and KKT -/

section GradientAndKKT

private def complModeFactors {𝕜 : Type*} [Semiring 𝕜] [StarRing 𝕜] {m t : ℕ} {n k : Fin m → ℕ}
    (b : Fin m → Fin t → ℕ) (hk : ∀ ℓ, ∑ s, b ℓ s = k ℓ) (P : FactorTuple 𝕜 n k)
    (ℓ : Fin m) (s : Fin t) (j : Fin m) :
    Matrix (Fin (Function.update (fun d ↦ b d s) ℓ (n ℓ) j)) (Fin (n j)) 𝕜 :=
  if h : j = ℓ then
    (1 : Matrix (Fin (n ℓ)) (Fin (n ℓ)) 𝕜).submatrix
      (Fin.cast ((congr_arg (Function.update (fun d ↦ b d s) ℓ (n ℓ)) h).trans
        (Function.update_self (β := fun _ ↦ ℕ) ℓ (n ℓ) (fun d ↦ b d s))))
      (Fin.cast (congr_arg n h))
  else
    (colBlock (b j) (hk j) (P j) s)ᴴ.submatrix
      (Fin.cast (Function.update_of_ne (β := fun _ ↦ ℕ) h (n ℓ) (fun d ↦ b d s))) id

/-- Complementary-mode unfolding `C_{ℓ s} = [B ×_{j ≠ ℓ} P_{j s}ᴴ]_{ufd, ℓ}` (`\eqref{eq:Cs}`),
obtained by contracting `B` along `P_{j s}ᴴ` on all modes `j ≠ ℓ` and taking `modeUnfold ℓ`. -/
def complModeUnfold {𝕜 : Type*} [CommSemiring 𝕜] [StarRing 𝕜] {m t : ℕ} {n k : Fin m → ℕ}
    (B : ((ℓ : Fin m) → Fin (n ℓ)) → 𝕜) (b : Fin m → Fin t → ℕ)
    (hk : ∀ ℓ, ∑ s, b ℓ s = k ℓ) (P : FactorTuple 𝕜 n k) (ℓ : Fin m) (s : Fin t) :
    Matrix (Fin (n ℓ)) ((j : {j : Fin m // j ≠ ℓ}) → Fin (b j.1 s)) 𝕜 :=
  (Matrix.modeUnfold ℓ (Matrix.multilinearContract (complModeFactors b hk P ℓ s) B)).submatrix
    (Fin.cast (Function.update_self (β := fun _ ↦ ℕ) ℓ (n ℓ) (fun d ↦ b d s)).symm)
    (fun rest j ↦
      Fin.cast (Function.update_of_ne (β := fun _ ↦ ℕ) j.2 (n ℓ) (fun d ↦ b d s)).symm (rest j))

/-- Entrywise expansion of `complModeUnfold`: row `i : Fin (n ℓ)` and column `rest` contract `B`
along `star (colBlock (b j) (hk j) (P j) s)` across all complementary modes `j ≠ ℓ`. -/
theorem complModeUnfold_apply {𝕜 : Type*} [CommSemiring 𝕜] [StarRing 𝕜] {m t : ℕ}
    {n k : Fin m → ℕ} (B : ((ℓ : Fin m) → Fin (n ℓ)) → 𝕜) (b : Fin m → Fin t → ℕ)
    (hk : ∀ ℓ, ∑ s, b ℓ s = k ℓ) (P : FactorTuple 𝕜 n k) (ℓ : Fin m) (s : Fin t)
    (i : Fin (n ℓ)) (rest : (j : {j : Fin m // j ≠ ℓ}) → Fin (b j.1 s)) :
    complModeUnfold B b hk P ℓ s i rest =
      ∑ θ : (j : {j : Fin m // j ≠ ℓ}) → Fin (n j.1),
        (∏ j : {j : Fin m // j ≠ ℓ}, star (colBlock (b j.1) (hk j.1) (P j.1) s (θ j) (rest j))) *
          B (fun d ↦ if h : d = ℓ then h ▸ i else θ ⟨d, h⟩) := by
  simp only [complModeUnfold, submatrix_apply, Matrix.modeUnfold_apply,
    Matrix.multilinearContract_apply]
  let e := unfoldIndexEquiv n ℓ
  rw [← e.sum_comp]
  simp only [Fintype.sum_prod_type]
  have hcast : n ℓ = Function.update (fun d ↦ b d s) ℓ (n ℓ) ℓ :=
    (Function.update_self (β := fun _ ↦ ℕ) ℓ (n ℓ) (fun d ↦ b d s)).symm
  rw [Finset.sum_eq_single i (fun i' _ hi' ↦ Finset.sum_eq_zero fun θ _ ↦ ?_)
    (fun h ↦ (h (Finset.mem_univ i)).elim)]
  · refine Finset.sum_congr rfl fun θ _ ↦ congrArg (· * _) ?_
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ℓ)]
    have hsame : complModeFactors b hk P ℓ s ℓ
        (if h : ℓ = ℓ then h ▸ Fin.cast hcast i else
          Fin.cast (Function.update_of_ne (β := fun _ ↦ ℕ) h (n ℓ) (fun d ↦ b d s)).symm
            (rest ⟨ℓ, h⟩)) ((e (i, θ)) ℓ) = 1 := by
      simp [e, unfoldIndexEquiv, complModeFactors, Matrix.one_apply]
    rw [hsame, one_mul, Finset.prod_subtype (Finset.univ.erase ℓ)
      (fun j ↦ Finset.mem_erase.trans (and_iff_left (Finset.mem_univ j)))]
    refine Finset.prod_congr rfl fun ⟨j, hj⟩ _ ↦ ?_
    simp [hj, e, unfoldIndexEquiv, complModeFactors, conjTranspose_apply]
  · have hzero : complModeFactors b hk P ℓ s ℓ
        (if h : ℓ = ℓ then h ▸ Fin.cast hcast i else
          Fin.cast (Function.update_of_ne (β := fun _ ↦ ℕ) h (n ℓ) (fun d ↦ b d s)).symm
            (rest ⟨ℓ, h⟩)) ((e (i', θ)) ℓ) = 0 := by
      simp [e, unfoldIndexEquiv, complModeFactors, Ne.symm hi']
    rw [Finset.prod_eq_zero (Finset.mem_univ ℓ) hzero, zero_mul]

/-- `complModeUnfold B b hk P ℓ s` is independent of `P ℓ`. -/
theorem complModeUnfold_congr_off {𝕜 : Type*} [CommSemiring 𝕜] [StarRing 𝕜] {m t : ℕ}
    {n k : Fin m → ℕ} (B : ((ℓ : Fin m) → Fin (n ℓ)) → 𝕜) (b : Fin m → Fin t → ℕ)
    (hk : ∀ ℓ, ∑ s, b ℓ s = k ℓ) {P Q : FactorTuple 𝕜 n k} {ℓ : Fin m}
    (hoff : ∀ j : Fin m, j ≠ ℓ → P j = Q j) (s : Fin t) :
    complModeUnfold B b hk P ℓ s = complModeUnfold B b hk Q ℓ s := by
  ext i rest; simp only [complModeUnfold_apply]
  refine Finset.sum_congr rfl fun θ _ ↦ congrArg (· * _) (Finset.prod_congr rfl fun j _ ↦ ?_)
  rw [hoff j.1 j.2]

/-- Mode-`(ℓ, s)` positive-semidefinite Gram matrix `H_{ℓ s} = C_{ℓ s} C_{ℓ s}ᴴ` (`\eqref{eq:Hi}`).
-/
def modeGram {𝕜 : Type*} [CommSemiring 𝕜] [StarRing 𝕜] {m t : ℕ} {n k : Fin m → ℕ}
    (B : ((ℓ : Fin m) → Fin (n ℓ)) → 𝕜) (b : Fin m → Fin t → ℕ)
    (hk : ∀ ℓ, ∑ s, b ℓ s = k ℓ) (P : FactorTuple 𝕜 n k) (ℓ : Fin m) (s : Fin t) :
    Matrix (Fin (n ℓ)) (Fin (n ℓ)) 𝕜 :=
  complModeUnfold B b hk P ℓ s * (complModeUnfold B b hk P ℓ s)ᴴ

theorem modeGram_def {𝕜 : Type*} [CommSemiring 𝕜] [StarRing 𝕜] {m t : ℕ} {n k : Fin m → ℕ}
    (B : ((ℓ : Fin m) → Fin (n ℓ)) → 𝕜) (b : Fin m → Fin t → ℕ)
    (hk : ∀ ℓ, ∑ s, b ℓ s = k ℓ) (P : FactorTuple 𝕜 n k) (ℓ : Fin m) (s : Fin t) :
    modeGram B b hk P ℓ s =
      complModeUnfold B b hk P ℓ s * (complModeUnfold B b hk P ℓ s)ᴴ := Eq.refl _

theorem posSemidef_modeGram {𝕜 : Type*} [RCLike 𝕜] {m t : ℕ} {n k : Fin m → ℕ}
    (B : ((ℓ : Fin m) → Fin (n ℓ)) → 𝕜) (b : Fin m → Fin t → ℕ)
    (hk : ∀ ℓ, ∑ s, b ℓ s = k ℓ) (P : FactorTuple 𝕜 n k) (ℓ : Fin m) (s : Fin t) :
    (modeGram B b hk P ℓ s).PosSemidef :=
  Matrix.posSemidef_self_mul_conjTranspose _

theorem modeGram_congr_off {𝕜 : Type*} [CommSemiring 𝕜] [StarRing 𝕜] {m t : ℕ} {n k : Fin m → ℕ}
    (B : ((ℓ : Fin m) → Fin (n ℓ)) → 𝕜) (b : Fin m → Fin t → ℕ)
    (hk : ∀ ℓ, ∑ s, b ℓ s = k ℓ) {P Q : FactorTuple 𝕜 n k} {ℓ : Fin m}
    (hoff : ∀ j : Fin m, j ≠ ℓ → P j = Q j) (s : Fin t) :
    modeGram B b hk P ℓ s = modeGram B b hk Q ℓ s := by
  rw [modeGram_def, modeGram_def, complModeUnfold_congr_off B b hk hoff s]

/-- Mode-`ℓ` scaled partial gradient `ℋ_ℓ(P₁, …, Pₘ) = [H_{ℓ 1} P_{ℓ 1}, …, H_{ℓ t} P_{ℓ t}]`
(`\eqref{eq:opt-PBTD-partdiff}`). -/
def ptbdScaledGrad {𝕜 : Type*} [CommSemiring 𝕜] [StarRing 𝕜] {m t : ℕ} {n k : Fin m → ℕ}
    (B : ((ℓ : Fin m) → Fin (n ℓ)) → 𝕜) (b : Fin m → Fin t → ℕ)
    (hk : ∀ ℓ, ∑ s, b ℓ s = k ℓ) (P : FactorTuple 𝕜 n k) (ℓ : Fin m) :
    Matrix (Fin (n ℓ)) (Fin (k ℓ)) 𝕜 :=
  ∑ s : Fin t, modeGram B b hk P ℓ s * colBlock (b ℓ) (hk ℓ) (P ℓ) s *
    (blockColSelector 𝕜 (b ℓ) (hk ℓ) s)ᴴ

theorem ptbdScaledGrad_def {𝕜 : Type*} [CommSemiring 𝕜] [StarRing 𝕜] {m t : ℕ} {n k : Fin m → ℕ}
    (B : ((ℓ : Fin m) → Fin (n ℓ)) → 𝕜) (b : Fin m → Fin t → ℕ)
    (hk : ∀ ℓ, ∑ s, b ℓ s = k ℓ) (P : FactorTuple 𝕜 n k) (ℓ : Fin m) :
    ptbdScaledGrad B b hk P ℓ =
      ∑ s : Fin t, modeGram B b hk P ℓ s * colBlock (b ℓ) (hk ℓ) (P ℓ) s *
        (blockColSelector 𝕜 (b ℓ) (hk ℓ) s)ᴴ := Eq.refl _

/-- Extracting the `s`-th column block of `ptbdScaledGrad` gives `H_{ℓ s} P_{ℓ s}`
(`\eqref{eq:opt-PBTD-partdiff}`). -/
@[simp]
theorem colBlock_ptbdScaledGrad {𝕜 : Type*} [CommSemiring 𝕜] [StarRing 𝕜] {m t : ℕ}
    {n k : Fin m → ℕ} (B : ((ℓ : Fin m) → Fin (n ℓ)) → 𝕜) (b : Fin m → Fin t → ℕ)
    (hk : ∀ ℓ, ∑ s, b ℓ s = k ℓ) (P : FactorTuple 𝕜 n k) (ℓ : Fin m) (s : Fin t) :
    colBlock (b ℓ) (hk ℓ) (ptbdScaledGrad B b hk P ℓ) s =
      modeGram B b hk P ℓ s * colBlock (b ℓ) (hk ℓ) (P ℓ) s := by
  rw [colBlock_def, ptbdScaledGrad_def, Matrix.sum_mul]
  refine (Finset.sum_eq_single s (fun s' _ hs' ↦ ?_)
    (fun h ↦ (h (Finset.mem_univ s)).elim)).trans ?_
  · rw [Matrix.mul_assoc, conjTranspose_blockColSelector_mul_of_ne 𝕜 (b ℓ) (hk ℓ) hs',
      Matrix.mul_zero]
  · rw [Matrix.mul_assoc, isUnitaryCols_iff.mp (isUnitaryCols_blockColSelector 𝕜 (b ℓ) (hk ℓ) s),
      Matrix.mul_one]

/-- Exact bridge between `2 • ptbdScaledGrad` and `Matrix.coupledTraceGrad`
(`\eqref{eq:scrH-NPDo}` vs `\eqref{eq:opt-PBTD-partdiff}`). -/
theorem two_smul_ptbdScaledGrad_eq_coupledTraceGrad {𝕜 : Type*} [CommSemiring 𝕜] [StarRing 𝕜]
    {m t : ℕ} {n k : Fin m → ℕ} (B : ((ℓ : Fin m) → Fin (n ℓ)) → 𝕜)
    (b : Fin m → Fin t → ℕ) (hk : ∀ ℓ, ∑ s, b ℓ s = k ℓ) (P : FactorTuple 𝕜 n k) (ℓ : Fin m) :
    (2 : 𝕜) • ptbdScaledGrad B b hk P ℓ =
      Matrix.coupledTraceGrad (modeGram B b hk P ℓ)
        (fun s ↦ blockColSelector 𝕜 (b ℓ) (hk ℓ) s) (P ℓ) := by
  rw [ptbdScaledGrad_def, Finset.smul_sum, Matrix.coupledTraceGrad_def]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  simp only [colBlock_def, Matrix.mul_assoc]

/-- First-order KKT stationarity condition `\eqref{eq:PBTD:KKT}`: every `P ℓ` has unitary columns
and `ℋ_ℓ(P) = P ℓ * Λ_ℓ` for a Hermitian multiplier `Λ_ℓ`. -/
def IsPTBDKKT {𝕜 : Type*} [CommSemiring 𝕜] [StarRing 𝕜] {m t : ℕ} {n k : Fin m → ℕ}
    (B : ((ℓ : Fin m) → Fin (n ℓ)) → 𝕜) (b : Fin m → Fin t → ℕ)
    (hk : ∀ ℓ, ∑ s, b ℓ s = k ℓ) (P : FactorTuple 𝕜 n k) : Prop :=
  ∀ ℓ : Fin m, (P ℓ).IsUnitaryCols ∧
    ∃ Λ : Matrix (Fin (k ℓ)) (Fin (k ℓ)) 𝕜, Λ.IsHermitian ∧ ptbdScaledGrad B b hk P ℓ = P ℓ * Λ

@[simp, grind =]
theorem isPTBDKKT_iff {𝕜 : Type*} [CommSemiring 𝕜] [StarRing 𝕜] {m t : ℕ} {n k : Fin m → ℕ}
    (B : ((ℓ : Fin m) → Fin (n ℓ)) → 𝕜) (b : Fin m → Fin t → ℕ)
    (hk : ∀ ℓ, ∑ s, b ℓ s = k ℓ) (P : FactorTuple 𝕜 n k) :
    IsPTBDKKT B b hk P ↔ ∀ ℓ : Fin m, (P ℓ).IsUnitaryCols ∧
      ∃ Λ : Matrix (Fin (k ℓ)) (Fin (k ℓ)) 𝕜,
        Λ.IsHermitian ∧ ptbdScaledGrad B b hk P ℓ = P ℓ * Λ := Iff.rfl

/-- Polar-decomposition KKT optimality condition `\eqref{eq:PBTD:KKTatMAX}`: every `P ℓ` is a
unitary polar factor of `ℋ_ℓ(P)`. -/
def IsPTBDPolarKKT {𝕜 : Type*} [CommRing 𝕜] [PartialOrder 𝕜] [StarRing 𝕜] {m t : ℕ}
    {n k : Fin m → ℕ} (B : ((ℓ : Fin m) → Fin (n ℓ)) → 𝕜) (b : Fin m → Fin t → ℕ)
    (hk : ∀ ℓ, ∑ s, b ℓ s = k ℓ) (P : FactorTuple 𝕜 n k) : Prop :=
  ∀ ℓ : Fin m, (ptbdScaledGrad B b hk P ℓ).IsUnitaryPolarFactor (P ℓ)

@[simp, grind =]
theorem isPTBDPolarKKT_iff {𝕜 : Type*} [CommRing 𝕜] [PartialOrder 𝕜] [StarRing 𝕜] {m t : ℕ}
    {n k : Fin m → ℕ} (B : ((ℓ : Fin m) → Fin (n ℓ)) → 𝕜) (b : Fin m → Fin t → ℕ)
    (hk : ∀ ℓ, ∑ s, b ℓ s = k ℓ) (P : FactorTuple 𝕜 n k) :
    IsPTBDPolarKKT B b hk P ↔
      ∀ ℓ : Fin m, (ptbdScaledGrad B b hk P ℓ).IsUnitaryPolarFactor (P ℓ) := Iff.rfl

theorem IsPTBDPolarKKT.isPTBDKKT {𝕜 : Type*} [CommRing 𝕜] [PartialOrder 𝕜] [StarRing 𝕜] {m t : ℕ}
    {n k : Fin m → ℕ} {B : ((ℓ : Fin m) → Fin (n ℓ)) → 𝕜} {b : Fin m → Fin t → ℕ}
    {hk : ∀ ℓ, ∑ s, b ℓ s = k ℓ} {P : FactorTuple 𝕜 n k} (h : IsPTBDPolarKKT B b hk P) :
    IsPTBDKKT B b hk P :=
  fun ℓ ↦ ⟨(h ℓ).isUnitaryCols, (P ℓ)ᴴ * ptbdScaledGrad B b hk P ℓ,
    (h ℓ).posSemidef_conjTranspose_mul.isHermitian, (h ℓ).eq_mul_conjTranspose_mul⟩

/-- Gauss–Seidel intermediate tuple `(P₁^{(j+1)}, …, P_{ℓ-1}^{(j+1)}, P_ℓ^{(j)}, …, Pₘ^{(j)})`
(`\eqref{eq:scrH4proof-2}`). -/
def gsIntermTuple {𝕜 : Type*} {m : ℕ} {n k : Fin m → ℕ}
    (P_curr P_next : FactorTuple 𝕜 n k) (ℓ : Fin m) : FactorTuple 𝕜 n k :=
  fun d ↦ if d < ℓ then P_next d else P_curr d

theorem gsIntermTuple_def {𝕜 : Type*} {m : ℕ} {n k : Fin m → ℕ}
    (P_curr P_next : FactorTuple 𝕜 n k) (ℓ : Fin m) :
    gsIntermTuple P_curr P_next ℓ = fun d ↦ if d < ℓ then P_next d else P_curr d := Eq.refl _

@[simp, grind =]
theorem gsIntermTuple_apply {𝕜 : Type*} {m : ℕ} {n k : Fin m → ℕ}
    (P_curr P_next : FactorTuple 𝕜 n k) (ℓ d : Fin m) :
    gsIntermTuple P_curr P_next ℓ d = if d < ℓ then P_next d else P_curr d := Eq.refl _

@[simp]
theorem gsIntermTuple_zero {𝕜 : Type*} {m : ℕ} {n k : Fin (m + 1) → ℕ}
    (P_curr P_next : FactorTuple 𝕜 n k) :
    gsIntermTuple P_curr P_next 0 = P_curr := by
  ext d; simp [gsIntermTuple_apply]

/-- Trajectory predicate for Algorithm 3.1: `P 0` lies in the product
Stiefel manifold and for each outer step `j` and mode `ℓ`, `P (j + 1) ℓ` is a unitary polar factor
of `ℋ_ℓ(P₁^{(j+1)}, …, P_{ℓ-1}^{(j+1)}, P_ℓ^{(j)}, …, Pₘ^{(j)})`. -/
def IsAltNPDoSeq {𝕜 : Type*} [CommRing 𝕜] [PartialOrder 𝕜] [StarRing 𝕜] {m t : ℕ}
    {n k : Fin m → ℕ} (B : ((ℓ : Fin m) → Fin (n ℓ)) → 𝕜) (b : Fin m → Fin t → ℕ)
    (hk : ∀ ℓ, ∑ s, b ℓ s = k ℓ) (P : ℕ → FactorTuple 𝕜 n k) : Prop :=
  P 0 ∈ stiefelTupleSet 𝕜 n k ∧ ∀ (j : ℕ) (ℓ : Fin m),
    (ptbdScaledGrad B b hk (gsIntermTuple (P j) (P (j + 1)) ℓ) ℓ).IsUnitaryPolarFactor
      (P (j + 1) ℓ)

@[simp, grind =]
theorem isAltNPDoSeq_iff {𝕜 : Type*} [CommRing 𝕜] [PartialOrder 𝕜] [StarRing 𝕜] {m t : ℕ}
    {n k : Fin m → ℕ} (B : ((ℓ : Fin m) → Fin (n ℓ)) → 𝕜) (b : Fin m → Fin t → ℕ)
    (hk : ∀ ℓ, ∑ s, b ℓ s = k ℓ) (P : ℕ → FactorTuple 𝕜 n k) :
    IsAltNPDoSeq B b hk P ↔ P 0 ∈ stiefelTupleSet 𝕜 n k ∧ ∀ (j : ℕ) (ℓ : Fin m),
      (ptbdScaledGrad B b hk (gsIntermTuple (P j) (P (j + 1)) ℓ) ℓ).IsUnitaryPolarFactor
        (P (j + 1) ℓ) := Iff.rfl

theorem IsAltNPDoSeq.mem_stiefelTupleSet {𝕜 : Type*} [CommRing 𝕜] [PartialOrder 𝕜] [StarRing 𝕜]
    {m t : ℕ} {n k : Fin m → ℕ} {B : ((ℓ : Fin m) → Fin (n ℓ)) → 𝕜} {b : Fin m → Fin t → ℕ}
    {hk : ∀ ℓ, ∑ s, b ℓ s = k ℓ} {P : ℕ → FactorTuple 𝕜 n k}
    (hP : IsAltNPDoSeq B b hk P) (j : ℕ) : P j ∈ stiefelTupleSet 𝕜 n k := by
  cases j with
  | zero => exact hP.1
  | succ j => exact mem_stiefelTupleSet_iff.mpr fun ℓ ↦ (hP.2 j ℓ).isUnitaryCols

end GradientAndKKT

/-! ### 5. Foundational Block-Sum and Coupled-Trace Identities for `ptbdObj` -/

section CoreIdentities

/-- Sum-of-blocks expansion `\eqref{eq:f(UVW)-sum}` (`1 ≤ m`):
`ptbdObj B b hk P = ∑ s : Fin t, ‖B ×₁ P_{1s}ᴴ ⋯ ×ₘ P_{ms}ᴴ‖_F^2`. -/
theorem ptbdObj_eq_sum_block_contraction {𝕜 : Type*} [RCLike 𝕜] {m t : ℕ} (hm : 1 ≤ m)
    {n k : Fin m → ℕ} (B : ((ℓ : Fin m) → Fin (n ℓ)) → 𝕜) (b : Fin m → Fin t → ℕ)
    (hk : ∀ ℓ, ∑ s, b ℓ s = k ℓ) (P : FactorTuple 𝕜 n k) :
    ptbdObj B b hk P = ∑ s : Fin t, tensorFrobNorm
      (Matrix.multilinearContract (fun ℓ ↦ (colBlock (b ℓ) (hk ℓ) (P ℓ) s)ᴴ) B) ^ 2 := by
  classical
  have hdiag : ∀ s : Fin t, diagCoreBlock b hk (coreTensor B P) s =
      Matrix.multilinearContract (fun ℓ ↦ (colBlock (b ℓ) (hk ℓ) (P ℓ) s)ᴴ) B := fun s ↦ by
    ext α
    simp only [diagCoreBlock_apply, coreTensor_apply, Matrix.multilinearContract_apply,
      conjTranspose_apply, colBlock_apply]
  simp_rw [← hdiag, tensorFrobNorm_sq]
  rw [ptbdObj_def, tensorFrobNorm_sq]
  let S : Fin t → Finset ((ℓ : Fin m) → Fin (k ℓ)) :=
    fun s ↦ Finset.univ.filter fun idx ↦ IsInDiagBlock b hk s idx
  have hdisj : Pairwise fun s₁ s₂ ↦ Disjoint (S s₁) (S s₂) := fun s₁ s₂ hne ↦
    Finset.disjoint_left.mpr fun idx h₁ h₂ ↦
      hne (isInDiagBlock_unique hm b hk (Finset.mem_filter.mp h₁).2 (Finset.mem_filter.mp h₂).2)
  have hunion : (∑ idx : (ℓ : Fin m) → Fin (k ℓ), ‖blockDiag b hk (coreTensor B P) idx‖ ^ 2) =
      ∑ idx ∈ Finset.univ.biUnion S, ‖coreTensor B P idx‖ ^ 2 := by
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.biUnion S))]
    · refine Finset.sum_congr rfl fun idx hidx ↦ ?_
      obtain ⟨s, _, hs⟩ := Finset.mem_biUnion.mp hidx
      rw [blockDiag_apply_of_mem b hk _ ⟨s, (Finset.mem_filter.mp hs).2⟩]
    · intro idx _ hnot
      have hne : ¬ ∃ s : Fin t, IsInDiagBlock b hk s idx := fun ⟨s, hs⟩ ↦
        hnot (Finset.mem_biUnion.mpr
          ⟨s, Finset.mem_univ s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩⟩)
      simp [blockDiag_apply_of_not_mem b hk _ hne]
  rw [hunion, Finset.sum_biUnion fun s₁ _ s₂ _ hne ↦ hdisj hne]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  let emb : ((ℓ : Fin m) → Fin (b ℓ s)) → ((ℓ : Fin m) → Fin (k ℓ)) :=
    fun α ℓ ↦ blockEmbed (b ℓ) (hk ℓ) s (α ℓ)
  have hinj : Function.Injective emb := fun α₁ α₂ heq ↦ funext fun ℓ ↦
    (blockEmbed (b ℓ) (hk ℓ) s).injective (congrFun heq ℓ)
  have himg : Finset.univ.image emb = S s := by
    ext idx; simp only [Finset.mem_image, Finset.mem_univ, true_and, S, Finset.mem_filter]
    refine ⟨fun ⟨α, hα⟩ ↦ hα ▸ fun ℓ ↦ ⟨α ℓ, rfl⟩, fun h ↦ ?_⟩
    choose r hr using h
    exact ⟨r, funext hr⟩
  rw [← himg, Finset.sum_image fun _ _ _ _ h ↦ hinj h]
  rfl

open scoped Matrix.Norms.Frobenius in
/-- Mode-`(ℓ, s)` unfolding identity `[B ×₁ P_{1s}ᴴ ⋯ ×ₘ P_{ms}ᴴ]_{ufd, ℓ} = P_{ℓ s}ᴴ * C_{ℓ s}`
(`\eqref{eq:Cs}`--`\eqref{eq:opt-PBTD:obj-tr}`). -/
theorem modeUnfold_block_contraction_eq {𝕜 : Type*} [CommSemiring 𝕜] [StarRing 𝕜] {m t : ℕ}
    {n k : Fin m → ℕ} (B : ((ℓ : Fin m) → Fin (n ℓ)) → 𝕜) (b : Fin m → Fin t → ℕ)
    (hk : ∀ ℓ, ∑ s, b ℓ s = k ℓ) (P : FactorTuple 𝕜 n k) (ℓ : Fin m) (s : Fin t) :
    Matrix.modeUnfold ℓ
        (Matrix.multilinearContract (fun j ↦ (colBlock (b j) (hk j) (P j) s)ᴴ) B) =
      (colBlock (b ℓ) (hk ℓ) (P ℓ) s)ᴴ * complModeUnfold B b hk P ℓ s := by
  ext r rest
  simp only [Matrix.modeUnfold_apply, Matrix.multilinearContract_apply, Matrix.mul_apply,
    conjTranspose_apply, complModeUnfold_apply]
  let e := unfoldIndexEquiv n ℓ
  rw [← e.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun θ _ ↦ ?_
  rw [← mul_assoc]
  refine congrArg (· * B (fun d ↦ if h : d = ℓ then h ▸ i else θ ⟨d, h⟩)) ?_
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ℓ)]
  have head : star (colBlock (b ℓ) (hk ℓ) (P ℓ) s ((e (i, θ)) ℓ)
      (if h : ℓ = ℓ then h ▸ r else rest ⟨ℓ, h⟩)) =
      star (colBlock (b ℓ) (hk ℓ) (P ℓ) s i r) := by
    simp [e, unfoldIndexEquiv]
  rw [head]
  refine congrArg (star (colBlock (b ℓ) (hk ℓ) (P ℓ) s i r) * ·) ?_
  rw [Finset.prod_subtype (Finset.univ.erase ℓ)
    (fun j ↦ Finset.mem_erase.trans (and_iff_left (Finset.mem_univ j)))]
  exact Finset.prod_congr rfl fun ⟨j, hj⟩ _ ↦ by simp [e, unfoldIndexEquiv, hj]

/-- Mode-`ℓ` coupled-trace identity `\eqref{eq:opt-PBTD:obj-tr}` (`1 ≤ m`): for every mode `ℓ`,
`ptbdObj B b hk P = Matrix.coupledTraceObj (modeGram B b hk P ℓ) (blockColSelector …) (P ℓ)`. -/
theorem ptbdObj_eq_coupledTraceObj {𝕜 : Type*} [RCLike 𝕜] {m t : ℕ} (hm : 1 ≤ m)
    {n k : Fin m → ℕ} (B : ((ℓ : Fin m) → Fin (n ℓ)) → 𝕜) (b : Fin m → Fin t → ℕ)
    (hk : ∀ ℓ, ∑ s, b ℓ s = k ℓ) (P : FactorTuple 𝕜 n k) (ℓ : Fin m) :
    ptbdObj B b hk P = Matrix.coupledTraceObj (modeGram B b hk P ℓ)
      (fun s ↦ blockColSelector 𝕜 (b ℓ) (hk ℓ) s) (P ℓ) := by
  open scoped Matrix.Norms.Frobenius in
  rw [ptbdObj_eq_sum_block_contraction hm B b hk P, Matrix.coupledTraceObj_def]
  open scoped Matrix.Norms.Frobenius in
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  open scoped Matrix.Norms.Frobenius in
  rw [← frobenius_norm_sq_modeUnfold ℓ, modeUnfold_block_contraction_eq,
    matrix_frobenius_norm_sq_eq_re_trace]
  congr 1
  rw [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.trace_mul_comm]
  simp only [colBlock_def, modeGram_def, Matrix.mul_assoc]

/-- Continuity of `complModeUnfold`, `modeGram`, `ptbdScaledGrad`, and `ptbdObj`. -/
theorem continuous_complModeUnfold {𝕜 : Type*} [RCLike 𝕜] {m t : ℕ} {n k : Fin m → ℕ}
    (B : ((ℓ : Fin m) → Fin (n ℓ)) → 𝕜) (b : Fin m → Fin t → ℕ)
    (hk : ∀ ℓ, ∑ s, b ℓ s = k ℓ) (ℓ : Fin m) (s : Fin t) :
    Continuous fun P : FactorTuple 𝕜 n k ↦ complModeUnfold B b hk P ℓ s := by
  refine continuous_matrix fun i rest ↦ ?_
  simp_rw [complModeUnfold_apply, colBlock_apply]
  fun_prop

theorem continuous_modeGram {𝕜 : Type*} [RCLike 𝕜] {m t : ℕ} {n k : Fin m → ℕ}
    (B : ((ℓ : Fin m) → Fin (n ℓ)) → 𝕜) (b : Fin m → Fin t → ℕ)
    (hk : ∀ ℓ, ∑ s, b ℓ s = k ℓ) (ℓ : Fin m) (s : Fin t) :
    Continuous fun P : FactorTuple 𝕜 n k ↦ modeGram B b hk P ℓ s :=
  (continuous_complModeUnfold B b hk ℓ s).matrix_mul
    (continuous_complModeUnfold B b hk ℓ s).matrix_conjTranspose

theorem continuous_ptbdScaledGrad {𝕜 : Type*} [RCLike 𝕜] {m t : ℕ} {n k : Fin m → ℕ}
    (B : ((ℓ : Fin m) → Fin (n ℓ)) → 𝕜) (b : Fin m → Fin t → ℕ)
    (hk : ∀ ℓ, ∑ s, b ℓ s = k ℓ) (ℓ : Fin m) :
    Continuous fun P : FactorTuple 𝕜 n k ↦ ptbdScaledGrad B b hk P ℓ := by
  simp_rw [ptbdScaledGrad_def, colBlock_def]
  exact continuous_matrix fun i r ↦ by
    simp only [Matrix.sum_apply, Matrix.mul_apply]
    have h1 := fun s ↦ continuous_modeGram B b hk ℓ s
    fun_prop

theorem continuous_ptbdObj {𝕜 : Type*} [RCLike 𝕜] {m t : ℕ} {n k : Fin m → ℕ}
    (B : ((ℓ : Fin m) → Fin (n ℓ)) → 𝕜) (b : Fin m → Fin t → ℕ)
    (hk : ∀ ℓ, ∑ s, b ℓ s = k ℓ) :
    Continuous (ptbdObj B b hk) := by
  have hcore : Continuous (coreTensor B : FactorTuple 𝕜 n k → _) := by
    refine continuous_pi fun idx ↦ ?_
    simp_rw [coreTensor_apply, conjTranspose_apply]
    fun_prop
  have hbdiag : Continuous (blockDiag b hk : (((ℓ : Fin m) → Fin (k ℓ)) → 𝕜) → _) := by
    classical
    refine continuous_pi fun idx ↦ ?_
    by_cases h : ∃ s, IsInDiagBlock b hk s idx
    · simp_rw [blockDiag_apply_of_mem b hk _ h]; exact continuous_apply idx
    · simp_rw [blockDiag_apply_of_not_mem b hk _ h]; exact continuous_const
  exact ((continuous_tensorFrobNorm.comp hbdiag).comp hcore).pow 2

/-- Hermitian symmetrization `sym(X) = (X + Xᴴ) / 2` (Section 3.1 line 808). -/
noncomputable def symMatrix {𝕜 α : Type*} [RCLike 𝕜] (X : Matrix α α 𝕜) : Matrix α α 𝕜 :=
  (2 : 𝕜)⁻¹ • (X + Xᴴ)

theorem symMatrix_def {𝕜 α : Type*} [RCLike 𝕜] (X : Matrix α α 𝕜) :
    symMatrix X = (2 : 𝕜)⁻¹ • (X + Xᴴ) := Eq.refl _

theorem isHermitian_symMatrix {𝕜 α : Type*} [RCLike 𝕜] (X : Matrix α α 𝕜) :
    (symMatrix X).IsHermitian := by
  rw [Matrix.IsHermitian, symMatrix_def, conjTranspose_smul, conjTranspose_add,
    conjTranspose_conjTranspose, add_comm]
  simp

theorem symMatrix_eq_self_of_isHermitian {𝕜 α : Type*} [RCLike 𝕜] {X : Matrix α α 𝕜}
    (hX : X.IsHermitian) : symMatrix X = X := by
  rw [symMatrix_def, hX.eq, ← two_smul 𝕜 X, smul_smul, inv_mul_cancel₀ (two_ne_zero' 𝕜), one_smul]

/-- Mode-`ℓ` Riemannian KKT residual `ℛ_ℓ(P) = ℋ_ℓ(P) - P_ℓ sym(P_ℓᴴ ℋ_ℓ(P))`
(`\eqref{eq:stop-BTSVD}` and `\eqref{eq:Rs(P1toPm)}`). -/
noncomputable def ptbdResidual {𝕜 : Type*} [RCLike 𝕜] {m t : ℕ} {n k : Fin m → ℕ}
    (B : ((ℓ : Fin m) → Fin (n ℓ)) → 𝕜) (b : Fin m → Fin t → ℕ)
    (hk : ∀ ℓ, ∑ s, b ℓ s = k ℓ) (P : FactorTuple 𝕜 n k) (ℓ : Fin m) :
    Matrix (Fin (n ℓ)) (Fin (k ℓ)) 𝕜 :=
  ptbdScaledGrad B b hk P ℓ - P ℓ * symMatrix ((P ℓ)ᴴ * ptbdScaledGrad B b hk P ℓ)

theorem ptbdResidual_def {𝕜 : Type*} [RCLike 𝕜] {m t : ℕ} {n k : Fin m → ℕ}
    (B : ((ℓ : Fin m) → Fin (n ℓ)) → 𝕜) (b : Fin m → Fin t → ℕ)
    (hk : ∀ ℓ, ∑ s, b ℓ s = k ℓ) (P : FactorTuple 𝕜 n k) (ℓ : Fin m) :
    ptbdResidual B b hk P ℓ =
      ptbdScaledGrad B b hk P ℓ - P ℓ * symMatrix ((P ℓ)ᴴ * ptbdScaledGrad B b hk P ℓ) :=
  Eq.refl _

/-- On `stiefelTupleSet`, `IsPTBDKKT B b hk P` holds iff `ptbdResidual B b hk P ℓ = 0` for all `ℓ`.
-/
theorem isPTBDKKT_iff_ptbdResidual_eq_zero {𝕜 : Type*} [RCLike 𝕜] {m t : ℕ} {n k : Fin m → ℕ}
    (B : ((ℓ : Fin m) → Fin (n ℓ)) → 𝕜) (b : Fin m → Fin t → ℕ)
    (hk : ∀ ℓ, ∑ s, b ℓ s = k ℓ) {P : FactorTuple 𝕜 n k}
    (hP : P ∈ stiefelTupleSet 𝕜 n k) :
    IsPTBDKKT B b hk P ↔ ∀ ℓ : Fin m, ptbdResidual B b hk P ℓ = 0 := by
  refine ⟨fun h ℓ ↦ ?_, fun h ℓ ↦ ⟨mem_stiefelTupleSet_iff.mp hP ℓ,
    symMatrix ((P ℓ)ᴴ * ptbdScaledGrad B b hk P ℓ), isHermitian_symMatrix _, ?_⟩⟩
  · obtain ⟨hU, Λ, hΛ, hgrad⟩ := h ℓ
    rw [ptbdResidual_def, hgrad, ← Matrix.mul_assoc, isUnitaryCols_iff.mp hU, Matrix.one_mul,
      symMatrix_eq_self_of_isHermitian hΛ, sub_self]
  · exact sub_eq_zero.mp (h ℓ)

end CoreIdentities

end Papers.arxiv_2605_12932
