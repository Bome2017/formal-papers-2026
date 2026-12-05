module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lukas Liehr, Mitchell A. Taylor, Peiyang
   Yu, "Grothendieck's theorem for Bessel sequences", arXiv:2608.12280,
   https://arxiv.org/abs/2608.12280v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SeipSamplingInterpolation.HilbertFrame
public import TauCeti.Analysis.InnerProductSpace.ContinuousFunctionalCalculus

/-!
# Bessel Sequences, Gram Matrix Loewner Order, and $\ell^2(\mathbb{N})$ Operator Realizations

Theory of Bessel sequences with bound $B$ and bound $1$, finite and countable principal Gram matrix
Loewner bounds $0 \le G \le I$, infinite $\ell^2(\mathbb{N})$ Gram operator characterizations and
operator square-root realizations, and the Schur / Kaczmarz--Steinhaus orthonormal dilation
criterion for Lukas Liehr, Mitchell A. Taylor, and Peiyang Yu, *Grothendieck's theorem for Bessel
sequences* (`arXiv:2608.12280v1`).

## Inner-product convention

In `arXiv:2608.12280v1`, complex inner products $\langle u, v \rangle_{\mathrm{paper}}$ are linear
in the first variable and conjugate-linear in the second variable, whereas Mathlib's `⟪u, v⟫_𝕜` is
conjugate-linear in the first variable and linear in the second variable:
$$\langle x_j, x_k \rangle_{\mathrm{paper}} = \⟪x_k, x_j\⟫_{\mathbb{K}}.$$
Consequently, the paper's Gram matrix $G = (\langle x_j, x_k \rangle_{\mathrm{paper}})_{j,k}$ is
modeled by `Papers.arxiv_2608_12280.InnerProductSpace.paperGram 𝕜 x`
(`fun j k ↦ ⟪x k, x j⟫_𝕜`), which equals the transpose `(Matrix.gram 𝕜 x)ᵀ` of Mathlib's
`Matrix.gram 𝕜 x` (`fun j k ↦ ⟪x j, x k⟫_𝕜`). All Loewner-order characterizations are
established simultaneously for both `paperGram 𝕜 x` and `Matrix.gram 𝕜 x`.

## Main declarations

- **Bessel sequences and synthesis--analysis duality**
  (`Papers.arxiv_2608_12280.InnerProductSpace`): `IsBesselSeq`, `IsBesselSeqBoundOne`,
  `BesselSequenceBoundOne`, `besselSequenceBoundOne_iff_isBesselSeqBoundOne`,
  `isBesselSeqBoundOne_iff_isBesselSeq_one`, `IsBesselSeqBoundOne.norm_le_one`,
  `isBesselSeqBoundOne_zero`, `orthonormal_isBesselSeqBoundOne`, `isBesselSeqBoundOne_single_iff`,
  `isBesselSeq_iff_isBesselFamily`, `isBesselSeqBoundOne_iff_isBesselFamily_one`.
- **Finite and principal Gram matrix Loewner characterizations**
  (`Papers.arxiv_2608_12280.InnerProductSpace`): `paperGram`, `paperGram_eq_transpose_gram`,
  `isHermitian_paperGram`, `posSemidef_paperGram`, `isBesselSeqBoundOne_fintype_iff_paperGram`,
  `isBesselSeqBoundOne_fintype_iff_gram`, `isBesselSeqBoundOne_iff_forall_finset_paperGram`,
  `isBesselSeqBoundOne_iff_forall_finset_gram`, `principalSubmatrix`, `finsetSubmatrix`,
  `forall_principalSubmatrix_loewner_iff_forall_finsetSubmatrix`, `identityMinusKernel`,
  `principalSubmatrix_identityMinusKernel`,
  `forall_principalSubmatrix_identityMinusKernel_loewner_iff`,
  `isBesselSeqBoundOne_nat_iff_principalSubmatrix`,
  `isBesselSeqBoundOne_nat_iff_principalSubmatrix_gram`.
- **Infinite $\ell^2(\mathbb{N})$ Gram operators and `CFC.sqrt` realization**
  (`Papers.arxiv_2608_12280.InnerProductSpace`): `besselGramCLM`, `isPositive_besselGramCLM`,
  `isPositive_id_sub_besselGramCLM`, `inner_single_besselGramCLM_single`,
  `paperGram_eq_inner_single_besselGramCLM`, `principalSubmatrix_loewner_of_isPositive_le_id`,
  `principalSubmatrix_transpose_loewner_of_isPositive_le_id`,
  `isPositive_and_id_sub_isPositive_iff_principalSubmatrix`, `isBesselSeqBoundOne_cfcSqrt_single`,
  `inner_cfcSqrt_single_eq`, `inner_cfcSqrt_single_symm_eq`,
  `exists_isBesselSeqBoundOne_of_isPositive_le_id`.
- **Schur / Kaczmarz--Steinhaus contractive image and orthonormal dilation**
  (`Papers.arxiv_2608_12280.InnerProductSpace`): `IsBesselSeq.map_continuousLinearMap`,
  `IsBesselSeqBoundOne.map_of_opNorm_le_one`, `orthonormal_isBesselSeqBoundOne_of_opNorm_le_one`,
  `orthonormal_isBesselSeqBoundOne_starProjection`,
  `exists_orthonormal_dilation_iff_isBesselSeqBoundOne`.

## Source correspondence

From `paper.tex`:

- Section 1.3 & Appendix Section 3.2: `IsBesselSeq`, `IsBesselSeqBoundOne`,
  `BesselSequenceBoundOne`, `IsBesselSeqBoundOne.norm_le_one`, `isBesselSeq_iff_isBesselFamily`.
- Section 1.5 (`\label{Olevskii extension}`, Eq. `\label{eq:gram}`) & Section 2
  (`\label{thm:countable_gram_realization}`, proof of `\label{thm:main2}`): `paperGram`,
  `principalSubmatrix`, `finsetSubmatrix`, `identityMinusKernel`,
  `forall_principalSubmatrix_loewner_iff_forall_finsetSubmatrix`,
  `isBesselSeqBoundOne_nat_iff_principalSubmatrix`, `besselGramCLM`,
  `isBesselSeqBoundOne_cfcSqrt_single`, `orthonormal_isBesselSeqBoundOne_of_opNorm_le_one`,
  `exists_orthonormal_dilation_iff_isBesselSeqBoundOne`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set Topology ContinuousLinearMap Matrix
open scoped InnerProductSpace ComplexOrder ComplexConjugate ENNReal NNReal lp

namespace Papers.arxiv_2608_12280

open _root_.InnerProductSpace

namespace InnerProductSpace

/-! ### Bessel sequences with bound `B` and bound `1` -/

/-- A family `x : ι → H` over `𝕜` is a Bessel sequence with synthesis bound `B` if `0 ≤ B` and
`‖∑ j ∈ F, c j • x j‖ ^ 2 ≤ B * ∑ j ∈ F, ‖c j‖ ^ 2` for all `F : Finset ι` and `c : ι → 𝕜`. -/
def IsBesselSeq (𝕜 : Type*) {H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] (x : ι → H) (B : ℝ) : Prop :=
  0 ≤ B ∧ ∀ (F : Finset ι) (c : ι → 𝕜), ‖∑ j ∈ F, c j • x j‖ ^ 2 ≤ B * ∑ j ∈ F, ‖c j‖ ^ 2
/-- Definitional equation for `InnerProductSpace.IsBesselSeq`. -/
theorem isBesselSeq_def (𝕜 : Type*) {H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] (x : ι → H) (B : ℝ) :
    IsBesselSeq 𝕜 x B = (0 ≤ B ∧ ∀ (F : Finset ι) (c : ι → 𝕜),
      ‖∑ j ∈ F, c j • x j‖ ^ 2 ≤ B * ∑ j ∈ F, ‖c j‖ ^ 2) := rfl

/-- A family `x : ι → H` over `𝕜` is a Bessel sequence with Bessel bound `1` if
`‖∑ j ∈ F, c j • x j‖ ^ 2 ≤ ∑ j ∈ F, ‖c j‖ ^ 2` for all `F : Finset ι` and `c : ι → 𝕜`. -/
def IsBesselSeqBoundOne (𝕜 : Type*) {H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] (x : ι → H) : Prop :=
  ∀ (F : Finset ι) (c : ι → 𝕜), ‖∑ j ∈ F, c j • x j‖ ^ 2 ≤ ∑ j ∈ F, ‖c j‖ ^ 2
/-- Definitional equation for `InnerProductSpace.IsBesselSeqBoundOne`. -/
theorem isBesselSeqBoundOne_def (𝕜 : Type*) {H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] (x : ι → H) :
    IsBesselSeqBoundOne 𝕜 x =
      (∀ (F : Finset ι) (c : ι → 𝕜), ‖∑ j ∈ F, c j • x j‖ ^ 2 ≤ ∑ j ∈ F, ‖c j‖ ^ 2) := rfl

section BesselSeq
variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

@[simp, grind =] theorem isBesselSeq_iff {x : ι → H} {B : ℝ} :
    IsBesselSeq 𝕜 x B ↔ 0 ≤ B ∧ ∀ (F : Finset ι) (c : ι → 𝕜),
      ‖∑ j ∈ F, c j • x j‖ ^ 2 ≤ B * ∑ j ∈ F, ‖c j‖ ^ 2 := Iff.rfl

/-- Nonnegativity of the Bessel synthesis bound `B`. -/
theorem IsBesselSeq.nonneg {x : ι → H} {B : ℝ} (hx : IsBesselSeq 𝕜 x B) : 0 ≤ B := hx.1
/-- Finite-sum synthesis inequality `‖∑ j ∈ F, c j • x j‖ ^ 2 ≤ B * ∑ j ∈ F, ‖c j‖ ^ 2`. -/
theorem IsBesselSeq.norm_sum_sq_le {x : ι → H} {B : ℝ} (hx : IsBesselSeq 𝕜 x B)
    (F : Finset ι) (c : ι → 𝕜) :
    ‖∑ j ∈ F, c j • x j‖ ^ 2 ≤ B * ∑ j ∈ F, ‖c j‖ ^ 2 := hx.2 F c
/-- Every element of a `B`-Bessel sequence satisfies `‖x j‖ ^ 2 ≤ B`. -/
theorem IsBesselSeq.norm_sq_le {x : ι → H} {B : ℝ} (hx : IsBesselSeq 𝕜 x B) (j : ι) :
    ‖x j‖ ^ 2 ≤ B := by simpa using hx.norm_sum_sq_le {j} (fun _ ↦ (1 : 𝕜))
/-- Every element of a `B`-Bessel sequence satisfies `‖x j‖ ≤ √B`. -/
theorem IsBesselSeq.norm_le_sqrt {x : ι → H} {B : ℝ} (hx : IsBesselSeq 𝕜 x B) (j : ι) :
    ‖x j‖ ≤ √B := Real.le_sqrt_of_sq_le (hx.norm_sq_le j)

/-- Monotonicity of `IsBesselSeq` in the Bessel bound `B`. -/
theorem IsBesselSeq.mono {x : ι → H} {B B' : ℝ} (hx : IsBesselSeq 𝕜 x B) (hBB' : B ≤ B') :
    IsBesselSeq 𝕜 x B' := ⟨hx.nonneg.trans hBB', fun F c ↦ (hx.norm_sum_sq_le F c).trans
  (mul_le_mul_of_nonneg_right hBB' (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))⟩
/-- The zero family is a `B`-Bessel sequence for every `B ≥ 0`. -/
theorem isBesselSeq_zero {B : ℝ} (hB : 0 ≤ B) : IsBesselSeq 𝕜 (0 : ι → H) B :=
  ⟨hB, fun F c ↦ by simpa using mul_nonneg hB (Finset.sum_nonneg fun _ _ ↦ sq_nonneg (‖c _‖))⟩

/-- Restriction along an injective index map preserves `IsBesselSeq`. -/
theorem IsBesselSeq.comp_injective {κ : Type*} {x : ι → H} {B : ℝ} (hx : IsBesselSeq 𝕜 x B)
    {e : κ → ι} (he : Function.Injective e) : IsBesselSeq 𝕜 (x ∘ e) B := by
  classical
  refine ⟨hx.nonneg, fun F c ↦ ?_⟩
  let emb : κ ↪ ι := ⟨e, he⟩
  let c' : ι → 𝕜 := fun i ↦ if h : ∃ k ∈ F, e k = i then c h.choose else 0
  have hc' : ∀ k ∈ F, c' (e k) = c k := fun k hk ↦ by
    have hex : ∃ k' ∈ F, e k' = e k := ⟨k, hk, rfl⟩
    simp only [c', hex, ↓reduceDIte]; exact congrArg c (he hex.choose_spec.2)
  have hvec : ∑ k ∈ F, c k • x (e k) = ∑ i ∈ F.map emb, c' i • x i := by
    rw [Finset.sum_map]; exact Finset.sum_congr rfl fun k hk ↦ by simp [emb, hc' k hk]
  have hnorm : ∑ k ∈ F, ‖c k‖ ^ 2 = ∑ i ∈ F.map emb, ‖c' i‖ ^ 2 := by
    rw [Finset.sum_map]; exact Finset.sum_congr rfl fun k hk ↦ by simp [emb, hc' k hk]
  dsimp only [Function.comp_apply]; rw [hvec, hnorm]; exact hx.norm_sum_sq_le (F.map emb) c'

@[simp, grind =] theorem isBesselSeqBoundOne_iff {x : ι → H} :
    IsBesselSeqBoundOne 𝕜 x ↔
      ∀ (F : Finset ι) (c : ι → 𝕜), ‖∑ j ∈ F, c j • x j‖ ^ 2 ≤ ∑ j ∈ F, ‖c j‖ ^ 2 := Iff.rfl

/-- Equivalence between `IsBesselSeqBoundOne 𝕜 x` and `IsBesselSeq 𝕜 x 1`. -/
theorem isBesselSeqBoundOne_iff_isBesselSeq_one {x : ι → H} :
    IsBesselSeqBoundOne 𝕜 x ↔ IsBesselSeq 𝕜 x 1 := by simp [IsBesselSeq]
/-- View a Bessel sequence of bound `1` as `IsBesselSeq 𝕜 x 1`. -/
theorem IsBesselSeqBoundOne.isBesselSeq {x : ι → H} (hx : IsBesselSeqBoundOne 𝕜 x) :
    IsBesselSeq 𝕜 x 1 := isBesselSeqBoundOne_iff_isBesselSeq_one.mp hx
/-- Every element of a Bessel sequence with Bessel bound `1` lies in the closed unit ball. -/
theorem IsBesselSeqBoundOne.norm_le_one {x : ι → H} (hx : IsBesselSeqBoundOne 𝕜 x) (j : ι) :
    ‖x j‖ ≤ 1 := by simpa using hx.isBesselSeq.norm_le_sqrt j
/-- The zero family is a Bessel sequence with Bessel bound `1`. -/
theorem isBesselSeqBoundOne_zero : IsBesselSeqBoundOne 𝕜 (0 : ι → H) :=
  isBesselSeqBoundOne_iff_isBesselSeq_one.mpr (isBesselSeq_zero zero_le_one)
/-- Restriction along an injective index map preserves `IsBesselSeqBoundOne`. -/
theorem IsBesselSeqBoundOne.comp_injective {κ : Type*} {x : ι → H}
    (hx : IsBesselSeqBoundOne 𝕜 x) {e : κ → ι} (he : Function.Injective e) :
    IsBesselSeqBoundOne 𝕜 (x ∘ e) :=
  isBesselSeqBoundOne_iff_isBesselSeq_one.mpr (hx.isBesselSeq.comp_injective he)

/-- Every orthonormal family is a Bessel sequence with Bessel bound `1`. -/
theorem orthonormal_isBesselSeqBoundOne {x : ι → H} (h : Orthonormal 𝕜 x) :
    IsBesselSeqBoundOne 𝕜 x := fun F c ↦ by
  have hpyth : ‖∑ j ∈ F, c j • x j‖ ^ 2 = ∑ j ∈ F, ‖c j‖ ^ 2 := by
    simpa [LinearIsometry.toSpanSingleton_apply] using h.orthogonalFamily.norm_sum c F
  exact hpyth.le

/-- A single-vector family `j ↦ if j = j₀ then v else 0` is a Bessel sequence with bound `1`
if and only if `‖v‖ ≤ 1`. -/
theorem isBesselSeqBoundOne_single_iff [DecidableEq ι] {j₀ : ι} {v : H} :
    IsBesselSeqBoundOne 𝕜 (fun j : ι ↦ if j = j₀ then v else 0) ↔ ‖v‖ ≤ 1 := by
  refine ⟨fun hx ↦ by simpa using hx.norm_le_one j₀, fun hv F c ↦ ?_⟩
  by_cases hj : j₀ ∈ F
  · have hsum : (∑ j ∈ F, c j • (if j = j₀ then v else 0)) = c j₀ • v := by
      rw [← Finset.add_sum_erase F _ hj]; simp only [↓reduceIte]
      rw [Finset.sum_eq_zero fun j hj' ↦ by simp [Finset.ne_of_mem_erase hj'], add_zero]
    rw [hsum, norm_smul, mul_pow]
    calc ‖c j₀‖ ^ 2 * ‖v‖ ^ 2 ≤ ‖c j₀‖ ^ 2 * 1 ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg v) hv 2) (sq_nonneg _)
      _ = ‖c j₀‖ ^ 2 := by ring
      _ ≤ ∑ j ∈ F, ‖c j‖ ^ 2 :=
        Finset.single_le_sum (f := fun j ↦ ‖c j‖ ^ 2) (fun _ _ ↦ sq_nonneg _) hj
  · rw [Finset.sum_eq_zero fun j hjF ↦ by simp [show j ≠ j₀ from fun h ↦ hj (h ▸ hjF)],
      norm_zero, zero_pow two_ne_zero]
    exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- On a `[Fintype ι]` index type, `IsBesselSeqBoundOne 𝕜 x` is equivalent to the synthesis bound
over `Finset.univ`. -/
theorem isBesselSeqBoundOne_fintype_iff [Fintype ι] {x : ι → H} :
    IsBesselSeqBoundOne 𝕜 x ↔ ∀ c : ι → 𝕜, ‖∑ j, c j • x j‖ ^ 2 ≤ ∑ j, ‖c j‖ ^ 2 := by
  classical
  refine ⟨fun hx c ↦ hx Finset.univ c, fun h F c ↦ ?_⟩
  let c' : ι → 𝕜 := fun j ↦ if j ∈ F then c j else 0
  have hvec : ∑ j, c' j • x j = ∑ j ∈ F, c j • x j := by simp [c', Finset.sum_ite_mem]
  have hnorm : ∑ j, ‖c' j‖ ^ 2 = ∑ j ∈ F, ‖c j‖ ^ 2 := by
    have hpt : ∀ j : ι, ‖c' j‖ ^ 2 = if j ∈ F then ‖c j‖ ^ 2 else 0 := fun j ↦ by
      by_cases hj : j ∈ F <;> simp [c', hj]
    simp_rw [hpt]; simp [Finset.sum_ite_mem]
  simpa [hvec, hnorm] using h c'

/-- **Synthesis--analysis Bessel duality**: a family `x : ι → H` satisfies the finite-sum synthesis
bound `IsBesselSeq 𝕜 x B` if and only if it satisfies the `ℓ²` analysis bound
`IsBesselFamily 𝕜 x B`. -/
theorem isBesselSeq_iff_isBesselFamily {x : ι → H} {B : ℝ} :
    IsBesselSeq 𝕜 x B ↔ IsBesselFamily 𝕜 x B := by
  rw [isBesselSeq_iff, isBesselFamily_iff]
  refine ⟨fun ⟨hB, hx⟩ ↦ ⟨hB, fun y ↦ ?_⟩, fun ⟨hB, hv⟩ ↦ ⟨hB, fun F c ↦ ?_⟩⟩
  · have hbound : ∀ F : Finset ι, ∑ j ∈ F, ‖⟪x j, y⟫_𝕜‖ ^ 2 ≤ B * ‖y‖ ^ 2 := fun F ↦ by
      set S := ∑ j ∈ F, ‖⟪x j, y⟫_𝕜‖ ^ 2
      by_cases hS : S = 0
      · rw [hS]; positivity
      have hS_pos : 0 < S := lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Ne.symm hS)
      let w := ∑ j ∈ F, ⟪x j, y⟫_𝕜 • x j
      have hwy : RCLike.re ⟪w, y⟫_𝕜 = S := by
        simp only [w, S, sum_inner, inner_smul_left, RCLike.conj_mul, ← RCLike.ofReal_pow,
          map_sum, RCLike.ofReal_re]
      have hle1 : S ≤ ‖w‖ * ‖y‖ := hwy ▸ (RCLike.re_le_norm _).trans (norm_inner_le_norm w y)
      have hle2 : S * S ≤ S * (B * ‖y‖ ^ 2) := by
        calc S * S = S ^ 2 := (sq S).symm
          _ ≤ (‖w‖ * ‖y‖) ^ 2 := pow_le_pow_left₀ hS_pos.le hle1 2
          _ = ‖w‖ ^ 2 * ‖y‖ ^ 2 := mul_pow _ _ 2
          _ ≤ (B * S) * ‖y‖ ^ 2 :=
            mul_le_mul_of_nonneg_right (hx F fun j ↦ ⟪x j, y⟫_𝕜) (sq_nonneg _)
          _ = S * (B * ‖y‖ ^ 2) := by ring
      exact le_of_mul_le_mul_left hle2 hS_pos
    have hsum := summable_of_sum_le (fun _ ↦ sq_nonneg _) hbound
    exact ⟨hsum, hsum.tsum_le_of_sum_le hbound⟩
  · set w := ∑ j ∈ F, c j • x j
    by_cases hw : ‖w‖ ^ 2 = 0
    · rw [hw]; exact mul_nonneg hB (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hw_pos : 0 < ‖w‖ ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hw)
    have hcs1 : ‖w‖ ^ 2 ≤ ∑ j ∈ F, ‖c j‖ * ‖⟪x j, w⟫_𝕜‖ :=
      calc ‖w‖ ^ 2 = RCLike.re ⟪w, w⟫_𝕜 := (inner_self_eq_norm_sq (𝕜 := 𝕜) w).symm
        _ ≤ ‖⟪w, w⟫_𝕜‖ := RCLike.re_le_norm ⟪w, w⟫_𝕜
        _ = ‖∑ j ∈ F, conj (c j) * ⟪x j, w⟫_𝕜‖ :=
          congrArg norm (by simp only [w, sum_inner, inner_smul_left])
        _ ≤ ∑ j ∈ F, ‖c j‖ * ‖⟪x j, w⟫_𝕜‖ := by
          simpa [norm_mul] using norm_sum_le F (fun j ↦ conj (c j) * ⟪x j, w⟫_𝕜)
    have hsum_le : ∑ j ∈ F, ‖⟪x j, w⟫_𝕜‖ ^ 2 ≤ B * ‖w‖ ^ 2 :=
      ((hv w).1.sum_le_tsum F fun _ _ ↦ sq_nonneg _).trans (hv w).2
    have hcs2 : (‖w‖ ^ 2) * (‖w‖ ^ 2) ≤ (‖w‖ ^ 2) * (B * ∑ j ∈ F, ‖c j‖ ^ 2) :=
      calc (‖w‖ ^ 2) * (‖w‖ ^ 2) = (‖w‖ ^ 2) ^ 2 := (sq _).symm
        _ ≤ (∑ j ∈ F, ‖c j‖ * ‖⟪x j, w⟫_𝕜‖) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) hcs1 2
        _ ≤ (∑ j ∈ F, ‖c j‖ ^ 2) * (∑ j ∈ F, ‖⟪x j, w⟫_𝕜‖ ^ 2) := Finset.sum_mul_sq_le_sq_mul_sq ..
        _ ≤ (∑ j ∈ F, ‖c j‖ ^ 2) * (B * ‖w‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hsum_le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        _ = (‖w‖ ^ 2) * (B * ∑ j ∈ F, ‖c j‖ ^ 2) := by ring
    exact le_of_mul_le_mul_left hcs2 hw_pos

/-- Equivalence between `IsBesselSeqBoundOne 𝕜 x` and `IsBesselFamily 𝕜 x 1`. -/
theorem isBesselSeqBoundOne_iff_isBesselFamily_one {x : ι → H} :
    IsBesselSeqBoundOne 𝕜 x ↔ IsBesselFamily 𝕜 x 1 :=
  isBesselSeqBoundOne_iff_isBesselSeq_one.trans isBesselSeq_iff_isBesselFamily
/-- View a `B`-Bessel sequence as `IsBesselFamily 𝕜 x B`. -/
theorem IsBesselSeq.isBesselFamily {x : ι → H} {B : ℝ} (hx : IsBesselSeq 𝕜 x B) :
    IsBesselFamily 𝕜 x B := isBesselSeq_iff_isBesselFamily.mp hx
/-- View a `B`-Bessel family as `IsBesselSeq 𝕜 x B`. -/
theorem IsBesselFamily.isBesselSeq {x : ι → H} {B : ℝ} (hv : IsBesselFamily 𝕜 x B) :
    IsBesselSeq 𝕜 x B := isBesselSeq_iff_isBesselFamily.mpr hv
/-- View a Bessel sequence with bound `1` as `IsBesselFamily 𝕜 x 1`. -/
theorem IsBesselSeqBoundOne.isBesselFamily {x : ι → H} (hx : IsBesselSeqBoundOne 𝕜 x) :
    IsBesselFamily 𝕜 x 1 := isBesselSeqBoundOne_iff_isBesselFamily_one.mp hx
end BesselSeq

section ComplexNatBessel
/-- Countable complex Bessel sequence with Bessel bound `1`: for every finite `F : Finset ℕ` and
coefficients `c : ℕ → ℂ`, `‖∑ j ∈ F, c j • x j‖ ^ 2 ≤ ∑ j ∈ F, ‖c j‖ ^ 2`. -/
def BesselSequenceBoundOne {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (x : ℕ → H) : Prop :=
  ∀ (F : Finset ℕ) (c : ℕ → ℂ), ‖∑ j ∈ F, c j • x j‖ ^ 2 ≤ ∑ j ∈ F, ‖c j‖ ^ 2
/-- Definitional equation for `InnerProductSpace.BesselSequenceBoundOne`. -/
theorem besselSequenceBoundOne_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (x : ℕ → H) : BesselSequenceBoundOne x =
      (∀ (F : Finset ℕ) (c : ℕ → ℂ), ‖∑ j ∈ F, c j • x j‖ ^ 2 ≤ ∑ j ∈ F, ‖c j‖ ^ 2) := rfl
theorem besselSequenceBoundOne_iff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {x : ℕ → H} : BesselSequenceBoundOne x ↔
      ∀ (F : Finset ℕ) (c : ℕ → ℂ), ‖∑ j ∈ F, c j • x j‖ ^ 2 ≤ ∑ j ∈ F, ‖c j‖ ^ 2 := Iff.rfl
@[simp, grind =] theorem besselSequenceBoundOne_iff_isBesselSeqBoundOne {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] {x : ℕ → H} :
    BesselSequenceBoundOne x ↔ IsBesselSeqBoundOne ℂ x := Iff.rfl
end ComplexNatBessel

/-! ### Finite and principal Gram matrix Loewner characterizations -/

/-- Gram matrix of `x : ι → H` in the first-slot-linear inner-product convention:
`paperGram 𝕜 x j k = ⟪x k, x j⟫_𝕜`, which equals `(Matrix.gram 𝕜 x)ᵀ j k`. -/
def paperGram (𝕜 : Type*) {H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    (x : ι → H) : Matrix ι ι 𝕜 := Matrix.of fun j k ↦ ⟪x k, x j⟫_𝕜
/-- Definitional equation for `InnerProductSpace.paperGram`. -/
theorem paperGram_def (𝕜 : Type*) {H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] (x : ι → H) : paperGram 𝕜 x = Matrix.of fun j k ↦ ⟪x k, x j⟫_𝕜 := rfl

section PaperGram
variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

@[simp, grind =] theorem paperGram_apply (x : ι → H) (j k : ι) :
    paperGram 𝕜 x j k = ⟪x k, x j⟫_𝕜 := rfl
/-- `paperGram 𝕜 x` is the transpose of Mathlib's `Matrix.gram 𝕜 x`. -/
theorem paperGram_eq_transpose_gram (x : ι → H) :
    paperGram 𝕜 x = (Matrix.gram 𝕜 x)ᵀ := by ext j k; rfl
/-- Submatrix functoriality `(paperGram 𝕜 x).submatrix e e = paperGram 𝕜 (x ∘ e)`. -/
theorem submatrix_paperGram (x : ι → H) {κ : Type*} (e : κ → ι) :
    (paperGram 𝕜 x).submatrix e e = paperGram 𝕜 (x ∘ e) := rfl
/-- The Gram matrix `paperGram 𝕜 x` is Hermitian. -/
theorem isHermitian_paperGram (x : ι → H) : (paperGram 𝕜 x).IsHermitian :=
  Matrix.ext fun _ _ ↦ inner_conj_symm _ _

private lemma posSemidef_gram_univ (x : ι → H) : (Matrix.gram 𝕜 x).PosSemidef := by
  refine ⟨Matrix.isHermitian_gram 𝕜 x, fun c ↦ ?_⟩
  have hsum : (c.sum fun i ci ↦ c.sum fun j cj ↦ star ci * Matrix.gram 𝕜 x i j * cj) =
      ⟪∑ i ∈ c.support, c i • x i, ∑ j ∈ c.support, c j • x j⟫_𝕜 := by
    rw [sum_inner]
    simp only [Finsupp.sum, Matrix.gram_apply, inner_sum, inner_smul_left, inner_smul_right,
      RCLike.star_def]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsum, inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow]
  exact RCLike.ofReal_nonneg.mpr (sq_nonneg _)

/-- The Gram matrix `paperGram 𝕜 x` is positive semidefinite over any index type `ι`. -/
theorem posSemidef_paperGram (x : ι → H) : (paperGram 𝕜 x).PosSemidef := by
  rw [paperGram_eq_transpose_gram]; exact (posSemidef_gram_univ x).transpose

private lemma finsupp_quadForm_one_sub_gram [DecidableEq ι] (x : ι → H) (c : ι →₀ 𝕜) :
    (c.sum fun i ci ↦ c.sum fun j cj ↦ star ci * (1 - Matrix.gram 𝕜 x) i j * cj) =
      ((∑ i ∈ c.support, ‖c i‖ ^ 2 - ‖∑ i ∈ c.support, c i • x i‖ ^ 2 : ℝ) : 𝕜) := by
  have hsub : ∀ i j : ι, star (c i) * (1 - Matrix.gram 𝕜 x) i j * c j =
        (if i = j then star (c i) * c j else 0) - star (c i) * ⟪x i, x j⟫_𝕜 * c j := fun i j ↦ by
    rw [Matrix.sub_apply, Matrix.one_apply, Matrix.gram_apply, mul_sub, sub_mul]; split_ifs <;> ring
  simp only [Finsupp.sum]; simp_rw [hsub, Finset.sum_sub_distrib]
  have hone : (∑ i ∈ c.support, ∑ j ∈ c.support, if i = j then star (c i) * c j else 0) =
      ((∑ i ∈ c.support, ‖c i‖ ^ 2 : ℝ) : 𝕜) := by
    rw [RCLike.ofReal_sum]; refine Finset.sum_congr rfl fun i hi ↦ ?_
    simp only [Finset.sum_ite_eq, hi, ↓reduceIte, RCLike.star_def, RCLike.conj_mul,
      RCLike.ofReal_pow]
  have hgram : (∑ i ∈ c.support, ∑ j ∈ c.support, star (c i) * ⟪x i, x j⟫_𝕜 * c j) =
      ((‖∑ i ∈ c.support, c i • x i‖ ^ 2 : ℝ) : 𝕜) := by
    rw [RCLike.ofReal_pow, ← inner_self_eq_norm_sq_to_K (𝕜 := 𝕜), sum_inner]
    simp only [inner_sum, inner_smul_left, inner_smul_right, RCLike.star_def]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hone, hgram, RCLike.ofReal_sub]

/-- Loewner characterization `IsBesselSeqBoundOne 𝕜 x ↔ (1 - Matrix.gram 𝕜 x).PosSemidef`. -/
theorem isBesselSeqBoundOne_fintype_iff_gram [DecidableEq ι] {x : ι → H} :
    IsBesselSeqBoundOne 𝕜 x ↔ (1 - Matrix.gram 𝕜 x).PosSemidef := by
  refine ⟨fun hx ↦ ⟨isHermitian_one.sub (Matrix.isHermitian_gram 𝕜 x), fun c ↦ ?_⟩,
    fun h F c ↦ ?_⟩
  · rw [finsupp_quadForm_one_sub_gram, RCLike.ofReal_nonneg, sub_nonneg]; exact hx c.support c
  · let c₀ : ι →₀ 𝕜 := Finsupp.onFinset F (fun i ↦ if i ∈ F then c i else 0)
      fun i hi ↦ by by_contra hiF; simp [hiF] at hi
    have hsub : c₀.support ⊆ F := Finsupp.support_onFinset_subset
    have hzero : ∀ i ∈ F, i ∉ c₀.support → c i = 0 := fun i hi hni ↦ by
      simpa [c₀, hi] using Finsupp.notMem_support_iff.mp hni
    have hsum_norm : ∑ i ∈ c₀.support, ‖c₀ i‖ ^ 2 = ∑ i ∈ F, ‖c i‖ ^ 2 :=
      (Finset.sum_congr rfl fun i hi ↦ by simp [c₀, hsub hi]).trans
        (Finset.sum_subset hsub fun i hi hni ↦ by simp [hzero i hi hni])
    have hsum_vec : ∑ i ∈ c₀.support, c₀ i • x i = ∑ i ∈ F, c i • x i :=
      (Finset.sum_congr rfl fun i hi ↦ by simp [c₀, hsub hi]).trans
        (Finset.sum_subset hsub fun i hi hni ↦ by simp [hzero i hi hni])
    have hc₀ := h.2 c₀
    rwa [finsupp_quadForm_one_sub_gram, RCLike.ofReal_nonneg, sub_nonneg, hsum_norm,
      hsum_vec] at hc₀

/-- Loewner characterization `IsBesselSeqBoundOne 𝕜 x ↔ (1 - paperGram 𝕜 x).PosSemidef` in the
paper's first-slot-linear Gram convention. -/
theorem isBesselSeqBoundOne_fintype_iff_paperGram [DecidableEq ι] {x : ι → H} :
    IsBesselSeqBoundOne 𝕜 x ↔ (1 - paperGram 𝕜 x).PosSemidef := by
  have htr : (1 : Matrix ι ι 𝕜) - paperGram 𝕜 x = (1 - Matrix.gram 𝕜 x)ᵀ := by
    rw [paperGram_eq_transpose_gram, transpose_sub, transpose_one]
  rw [isBesselSeqBoundOne_fintype_iff_gram, htr, Matrix.posSemidef_transpose_iff]
/-- Finite-subfamily Gram matrix characterization: `IsBesselSeqBoundOne 𝕜 x` holds if and only if
`(1 - paperGram 𝕜 (fun j : F ↦ x j)).PosSemidef` for every `F : Finset ι`. -/
theorem isBesselSeqBoundOne_iff_forall_finset_paperGram [DecidableEq ι] {x : ι → H} :
    IsBesselSeqBoundOne 𝕜 x ↔
      ∀ F : Finset ι, (1 - paperGram 𝕜 (fun j : F ↦ x j)).PosSemidef := by
  refine ⟨fun hx F ↦ isBesselSeqBoundOne_fintype_iff_paperGram.mp
    (hx.comp_injective Subtype.val_injective), fun h F c ↦ ?_⟩
  have hu := (isBesselSeqBoundOne_fintype_iff_paperGram.mpr (h F)) Finset.univ (fun j : F ↦ c j.1)
  rw [Finset.univ_eq_attach] at hu
  rwa [← Finset.sum_attach F (fun j ↦ c j • x j), ← Finset.sum_attach F (fun j ↦ ‖c j‖ ^ 2)]
/-- Finite-subfamily `Matrix.gram` characterization: `IsBesselSeqBoundOne 𝕜 x` holds if and only if
`(1 - Matrix.gram 𝕜 (fun j : F ↦ x j)).PosSemidef` for every `F : Finset ι`. -/
theorem isBesselSeqBoundOne_iff_forall_finset_gram [DecidableEq ι] {x : ι → H} :
    IsBesselSeqBoundOne 𝕜 x ↔
      ∀ F : Finset ι, (1 - Matrix.gram 𝕜 (fun j : F ↦ x j)).PosSemidef := by
  rw [isBesselSeqBoundOne_iff_forall_finset_paperGram]; refine forall_congr' fun F ↦ ?_
  rw [← isBesselSeqBoundOne_fintype_iff_paperGram, isBesselSeqBoundOne_fintype_iff_gram]
end PaperGram

section SubmatrixDefs
/-- Leading `N × N` principal submatrix `(h j k)_{0 ≤ j, k < N}` of an infinite kernel
`h : ℕ → ℕ → α`. -/
def principalSubmatrix {α : Type*} (h : ℕ → ℕ → α) (N : ℕ) : Matrix (Fin N) (Fin N) α :=
  Matrix.of fun j k ↦ h j.1 k.1
/-- Definitional equation for `InnerProductSpace.principalSubmatrix`. -/
theorem principalSubmatrix_def {α : Type*} (h : ℕ → ℕ → α) (N : ℕ) :
    principalSubmatrix h N = Matrix.of fun j k ↦ h j.1 k.1 := rfl
@[simp, grind =] theorem principalSubmatrix_apply {α : Type*} (h : ℕ → ℕ → α) (N : ℕ)
    (j k : Fin N) : principalSubmatrix h N j k = h j.1 k.1 := rfl
/-- Principal submatrix over an arbitrary finite index set `F : Finset ℕ`. -/
def finsetSubmatrix {α : Type*} (h : ℕ → ℕ → α) (F : Finset ℕ) : Matrix F F α :=
  Matrix.of fun j k ↦ h j.1 k.1
/-- Definitional equation for `InnerProductSpace.finsetSubmatrix`. -/
theorem finsetSubmatrix_def {α : Type*} (h : ℕ → ℕ → α) (F : Finset ℕ) :
    finsetSubmatrix h F = Matrix.of fun j k ↦ h j.1 k.1 := rfl
@[simp, grind =] theorem finsetSubmatrix_apply {α : Type*} (h : ℕ → ℕ → α) (F : Finset ℕ)
    (j k : F) : finsetSubmatrix h F j k = h j.1 k.1 := rfl
/-- Complementary infinite matrix kernel `I - H`, with `(j, k)`-entry `δ_{jk} - h j k`. -/
def identityMinusKernel {R : Type*} [Ring R] (h : ℕ → ℕ → R) : ℕ → ℕ → R :=
  fun j k ↦ (if j = k then 1 else 0) - h j k
/-- Definitional equation for `InnerProductSpace.identityMinusKernel`. -/
theorem identityMinusKernel_def {R : Type*} [Ring R] (h : ℕ → ℕ → R) :
    identityMinusKernel h = fun j k ↦ (if j = k then 1 else 0) - h j k := rfl
@[simp, grind =] theorem identityMinusKernel_apply {R : Type*} [Ring R] (h : ℕ → ℕ → R)
    (j k : ℕ) : identityMinusKernel h j k = (if j = k then 1 else 0) - h j k := rfl
@[simp] theorem identityMinusKernel_identityMinusKernel {R : Type*} [Ring R] (h : ℕ → ℕ → R) :
    identityMinusKernel (identityMinusKernel h) = h := by ext j k; simp
/-- Leading `N × N` principal submatrix of `identityMinusKernel h` equals
`1 - principalSubmatrix h N`. -/
@[simp] theorem principalSubmatrix_identityMinusKernel {R : Type*} [Ring R] (h : ℕ → ℕ → R)
    (N : ℕ) : principalSubmatrix (identityMinusKernel h) N = 1 - principalSubmatrix h N := by
  ext j k; obtain rfl | hne := eq_or_ne j k
  · simp
  · simp [hne, Fin.val_ne_of_ne hne]
/-- Finite-subset submatrix of `identityMinusKernel h` equals `1 - finsetSubmatrix h F`. -/
@[simp] theorem finsetSubmatrix_identityMinusKernel {R : Type*} [Ring R] (h : ℕ → ℕ → R)
    (F : Finset ℕ) : finsetSubmatrix (identityMinusKernel h) F = 1 - finsetSubmatrix h F := by
  ext j k; obtain rfl | hne := eq_or_ne j k
  · simp
  · simp [hne, Subtype.coe_ne_coe.mpr hne]
end SubmatrixDefs

section PrincipalAndFinsetSubmatrix
variable {𝕜 : Type*} [RCLike 𝕜]
private lemma submatrix_one_sub_of_injective {α β : Type*} [DecidableEq α] [DecidableEq β]
    (M : Matrix β β 𝕜) {e : α → β} (he : Function.Injective e) :
    (1 - M).submatrix e e = 1 - M.submatrix e e := by ext i j; simp [Matrix.one_apply, he.eq_iff]
/-- Equivalence between Loewner bounds `0 ≤ H_N ≤ I_N` on all leading `N × N` principal
submatrices and `0 ≤ H_F ≤ I_F` on all finite-subset submatrices `F : Finset ℕ`. -/
theorem forall_principalSubmatrix_loewner_iff_forall_finsetSubmatrix {h : ℕ → ℕ → 𝕜} :
    (∀ N : ℕ, (principalSubmatrix h N).IsHermitian ∧ (principalSubmatrix h N).PosSemidef ∧
      (1 - principalSubmatrix h N).PosSemidef) ↔
    (∀ F : Finset ℕ, (finsetSubmatrix h F).IsHermitian ∧ (finsetSubmatrix h F).PosSemidef ∧
      (1 - finsetSubmatrix h F).PosSemidef) := by
  refine ⟨fun hN F ↦ ?_, fun hF N ↦ ?_⟩
  · let N : ℕ := F.sup id + 1
    let e : F → Fin N := fun j ↦ ⟨j.1, Nat.lt_succ_of_le (Finset.le_sup (f := id) j.2)⟩
    have he : Function.Injective e := fun x y hxy ↦ Subtype.ext (congrArg Fin.val hxy)
    have hsub : (principalSubmatrix h N).submatrix e e = finsetSubmatrix h F := rfl
    have hsub1 : (1 - principalSubmatrix h N).submatrix e e = 1 - finsetSubmatrix h F :=
      (submatrix_one_sub_of_injective _ he).trans (by rw [hsub])
    obtain ⟨hH, hP, hI⟩ := hN N
    exact ⟨hsub ▸ hH.submatrix e, hsub ▸ hP.submatrix e, hsub1 ▸ hI.submatrix e⟩
  · let F : Finset ℕ := Finset.range N
    let e : Fin N → F := fun j ↦ ⟨j.1, Finset.mem_range.mpr j.2⟩
    have he : Function.Injective e := fun x y hxy ↦ Fin.ext (congrArg Subtype.val hxy)
    have hsub : (finsetSubmatrix h F).submatrix e e = principalSubmatrix h N := rfl
    have hsub1 : (1 - finsetSubmatrix h F).submatrix e e = 1 - principalSubmatrix h N :=
      (submatrix_one_sub_of_injective _ he).trans (by rw [hsub])
    obtain ⟨hH, hP, hI⟩ := hF F
    exact ⟨hsub ▸ hH.submatrix e, hsub ▸ hP.submatrix e, hsub1 ▸ hI.submatrix e⟩

/-- Invariance of the `N × N` Loewner bounds `0 ≤ H_N ≤ I_N` under `identityMinusKernel`. -/
theorem principalSubmatrix_identityMinusKernel_loewner_iff {h : ℕ → ℕ → 𝕜} {N : ℕ} :
    ((principalSubmatrix (identityMinusKernel h) N).IsHermitian ∧
      (principalSubmatrix (identityMinusKernel h) N).PosSemidef ∧
      (1 - principalSubmatrix (identityMinusKernel h) N).PosSemidef) ↔
    ((principalSubmatrix h N).IsHermitian ∧ (principalSubmatrix h N).PosSemidef ∧
      (1 - principalSubmatrix h N).PosSemidef) := by
  rw [principalSubmatrix_identityMinusKernel, sub_sub_cancel]
  exact ⟨fun ⟨_, h1, h2⟩ ↦ ⟨h2.isHermitian, h2, h1⟩, fun ⟨_, h1, h2⟩ ↦ ⟨h2.isHermitian, h2, h1⟩⟩
/-- Countable Loewner bounds `∀ N, 0 ≤ H_N ≤ I_N` are preserved under `H ↦ I - H`. -/
theorem forall_principalSubmatrix_identityMinusKernel_loewner_iff {h : ℕ → ℕ → 𝕜} :
    (∀ N : ℕ, (principalSubmatrix (identityMinusKernel h) N).IsHermitian ∧
      (principalSubmatrix (identityMinusKernel h) N).PosSemidef ∧
      (1 - principalSubmatrix (identityMinusKernel h) N).PosSemidef) ↔
    (∀ N : ℕ, (principalSubmatrix h N).IsHermitian ∧ (principalSubmatrix h N).PosSemidef ∧
      (1 - principalSubmatrix h N).PosSemidef) :=
  forall_congr' fun _ ↦ principalSubmatrix_identityMinusKernel_loewner_iff
/-- Countable Bessel sequence characterization via `0 ≤ G_N ≤ I_N` on all leading `N × N`
principal submatrices of `paperGram 𝕜 x`. -/
theorem isBesselSeqBoundOne_nat_iff_principalSubmatrix {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] {x : ℕ → H} :
    IsBesselSeqBoundOne 𝕜 x ↔ ∀ N : ℕ, (principalSubmatrix (paperGram 𝕜 x) N).IsHermitian ∧
      (principalSubmatrix (paperGram 𝕜 x) N).PosSemidef ∧
      (1 - principalSubmatrix (paperGram 𝕜 x) N).PosSemidef := by
  refine isBesselSeqBoundOne_iff_forall_finset_paperGram.trans ((forall_congr' fun F ↦ ?_).trans
    (forall_principalSubmatrix_loewner_iff_forall_finsetSubmatrix (h := paperGram 𝕜 x)).symm)
  have heq : finsetSubmatrix (paperGram 𝕜 x) F = paperGram 𝕜 (fun j : F ↦ x j) := rfl
  rw [heq]; exact ⟨fun h ↦ ⟨isHermitian_paperGram _, posSemidef_paperGram _, h⟩, fun h ↦ h.2.2⟩
/-- Countable Bessel sequence characterization via `0 ≤ G_N ≤ I_N` on all leading `N × N`
principal submatrices of `Matrix.gram 𝕜 x`. -/
theorem isBesselSeqBoundOne_nat_iff_principalSubmatrix_gram {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] {x : ℕ → H} :
    IsBesselSeqBoundOne 𝕜 x ↔ ∀ N : ℕ, (principalSubmatrix (Matrix.gram 𝕜 x) N).IsHermitian ∧
      (principalSubmatrix (Matrix.gram 𝕜 x) N).PosSemidef ∧
      (1 - principalSubmatrix (Matrix.gram 𝕜 x) N).PosSemidef := by
  refine isBesselSeqBoundOne_iff_forall_finset_gram.trans ((forall_congr' fun F ↦ ?_).trans
    (forall_principalSubmatrix_loewner_iff_forall_finsetSubmatrix (h := Matrix.gram 𝕜 x)).symm)
  have heq : finsetSubmatrix (Matrix.gram 𝕜 x) F = Matrix.gram 𝕜 (fun j : F ↦ x j) := rfl
  rw [heq]
  exact ⟨fun h ↦ ⟨Matrix.isHermitian_gram 𝕜 _, Matrix.posSemidef_gram 𝕜 _, h⟩, fun h ↦ h.2.2⟩
end PrincipalAndFinsetSubmatrix

/-! ### Infinite `ℓ²(ℕ)` operator characterization and square-root realization -/

section BesselGramOperator
variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- Bounded linear Gram operator `G = T_x ∘ T_x^* : ℓ²(ι, 𝕜) →L[𝕜] ℓ²(ι, 𝕜)` associated to a
Bessel sequence `x : ι → H` with Bessel bound `1`. -/
noncomputable def besselGramCLM {x : ι → H} (hx : IsBesselSeqBoundOne 𝕜 x) :
    lp (fun _ : ι ↦ 𝕜) 2 →L[𝕜] lp (fun _ : ι ↦ 𝕜) 2 :=
  hx.isBesselFamily.analysisCLM.comp hx.isBesselFamily.synthesisCLM
/-- Definitional equation for `InnerProductSpace.besselGramCLM`. -/
theorem besselGramCLM_def {x : ι → H} (hx : IsBesselSeqBoundOne 𝕜 x) :
    besselGramCLM hx = hx.isBesselFamily.analysisCLM.comp hx.isBesselFamily.synthesisCLM := rfl
/-- The Gram operator `besselGramCLM hx` is positive (`0 ≤ G`) on `ℓ²(ι, 𝕜)`. -/
theorem isPositive_besselGramCLM {x : ι → H} (hx : IsBesselSeqBoundOne 𝕜 x) :
    ContinuousLinearMap.IsPositive (besselGramCLM hx) := by
  rw [besselGramCLM_def, hx.isBesselFamily.synthesisCLM_def]
  exact ContinuousLinearMap.isPositive_self_comp_adjoint hx.isBesselFamily.analysisCLM
/-- For a Bessel sequence `x` with bound `1`, `id - besselGramCLM hx` is positive (`G ≤ I`). -/
theorem isPositive_id_sub_besselGramCLM {x : ι → H} (hx : IsBesselSeqBoundOne 𝕜 x) :
    ContinuousLinearMap.IsPositive
      (ContinuousLinearMap.id 𝕜 (lp (fun _ : ι ↦ 𝕜) 2) - besselGramCLM hx) := by
  refine ContinuousLinearMap.isPositive_def'.mpr ⟨ContinuousLinearMap.isPositive_id.isSelfAdjoint
    |>.sub (isPositive_besselGramCLM hx).isSelfAdjoint, fun c ↦ ?_⟩
  rw [ContinuousLinearMap.reApplyInnerSelf_apply, sub_apply, ContinuousLinearMap.id_apply,
    inner_sub_left, map_sub, inner_self_eq_norm_sq, besselGramCLM_def,
    ContinuousLinearMap.comp_apply, inner_re_symm,
    ← hx.isBesselFamily.inner_synthesisCLM_left, inner_self_eq_norm_sq, sub_nonneg]
  have hle : ‖hx.isBesselFamily.synthesisCLM c‖ ≤ ‖c‖ :=
    (hx.isBesselFamily.synthesisCLM.le_opNorm c).trans
      ((mul_le_mul_of_nonneg_right hx.isBesselFamily.norm_synthesisCLM_le (norm_nonneg c)).trans_eq
        (by simp))
  exact pow_le_pow_left₀ (norm_nonneg _) hle 2
/-- Action of `besselGramCLM hx` on a standard basis vector `lp.single 2 k c`. -/
theorem besselGramCLM_single [DecidableEq ι] {x : ι → H} (hx : IsBesselSeqBoundOne 𝕜 x)
    (k : ι) (c : 𝕜) :
    besselGramCLM hx (lp.single 2 k c) = c • hx.isBesselFamily.analysisCLM (x k) := by
  rw [besselGramCLM_def, ContinuousLinearMap.comp_apply, hx.isBesselFamily.synthesisCLM_single,
    map_smul]
/-- Matrix entries of `besselGramCLM hx` in standard unit basis vectors satisfy
`⟪lp.single 2 j 1, besselGramCLM hx (lp.single 2 k 1)⟫_𝕜 = ⟪x j, x k⟫_𝕜`. -/
@[simp, grind =] theorem inner_single_besselGramCLM_single [DecidableEq ι] {x : ι → H}
    (hx : IsBesselSeqBoundOne 𝕜 x) (j k : ι) :
    ⟪lp.single 2 j (1 : 𝕜), besselGramCLM hx (lp.single 2 k (1 : 𝕜))⟫_𝕜 = ⟪x j, x k⟫_𝕜 := by
  rw [besselGramCLM_single, one_smul, lp.inner_single_left]; simp
/-- Paper-convention Gram entries read off from `besselGramCLM hx`:
`paperGram 𝕜 x j k = ⟪lp.single 2 k 1, besselGramCLM hx (lp.single 2 j 1)⟫_𝕜`. -/
theorem paperGram_eq_inner_single_besselGramCLM [DecidableEq ι] {x : ι → H}
    (hx : IsBesselSeqBoundOne 𝕜 x) (j k : ι) :
    paperGram 𝕜 x j k = ⟪lp.single 2 k (1 : 𝕜), besselGramCLM hx (lp.single 2 j (1 : 𝕜))⟫_𝕜 := by
  rw [inner_single_besselGramCLM_single, paperGram_apply]
end BesselGramOperator

section OperatorMatrixConverseAndSqrt
private lemma single_eq_smul_single_one {𝕜 : Type*} [RCLike 𝕜] (m : ℕ) (a : 𝕜) :
    lp.single (E := fun _ : ℕ ↦ 𝕜) 2 m a = a • lp.single (E := fun _ : ℕ ↦ 𝕜) 2 m (1 : 𝕜) := by
  ext n; by_cases h : n = m <;> simp [lp.single_apply, h]

private lemma inner_sum_single_apply {𝕜 : Type*} [RCLike 𝕜]
    (T : lp (fun _ : ℕ ↦ 𝕜) 2 →L[𝕜] lp (fun _ : ℕ ↦ 𝕜) 2) (N : ℕ) (c d : Fin N → 𝕜) :
    ⟪∑ j : Fin N, lp.single 2 j.1 (c j), T (∑ k : Fin N, lp.single 2 k.1 (d k))⟫_𝕜 =
      star c ⬝ᵥ (principalSubmatrix
        (fun j k ↦ ⟪lp.single 2 j (1 : 𝕜), T (lp.single 2 k (1 : 𝕜))⟫_𝕜) N *ᵥ d) := by
  have hc : (∑ j : Fin N, lp.single (E := fun _ : ℕ ↦ 𝕜) 2 j.1 (c j)) =
      ∑ j : Fin N, c j • lp.single (E := fun _ : ℕ ↦ 𝕜) 2 j.1 (1 : 𝕜) :=
    Finset.sum_congr rfl fun j _ ↦ single_eq_smul_single_one j.1 (c j)
  have hd : (∑ k : Fin N, lp.single (E := fun _ : ℕ ↦ 𝕜) 2 k.1 (d k)) =
      ∑ k : Fin N, d k • lp.single (E := fun _ : ℕ ↦ 𝕜) 2 k.1 (1 : 𝕜) :=
    Finset.sum_congr rfl fun k _ ↦ single_eq_smul_single_one k.1 (d k)
  rw [hc, hd, map_sum, sum_inner]
  simp only [map_smul, inner_sum, inner_smul_left, inner_smul_right, dotProduct, mulVec,
    principalSubmatrix_apply, Pi.star_apply, RCLike.star_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
private lemma posSemidef_principalSubmatrix_of_isPositive {𝕜 : Type*} [RCLike 𝕜]
    {T : lp (fun _ : ℕ ↦ 𝕜) 2 →L[𝕜] lp (fun _ : ℕ ↦ 𝕜) 2} (hT : T.IsPositive) (N : ℕ) :
    (principalSubmatrix
      (fun j k ↦ ⟪lp.single 2 j (1 : 𝕜), T (lp.single 2 k (1 : 𝕜))⟫_𝕜) N).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun c ↦ ?_
  · ext j k; simp only [conjTranspose_apply, principalSubmatrix_apply, RCLike.star_def]
    rw [inner_conj_symm, hT.inner_left_eq_inner_right]
  · rw [← inner_sum_single_apply]; exact hT.inner_nonneg_right _
private lemma principalSubmatrix_id_sub_eq {𝕜 : Type*} [RCLike 𝕜]
    (G : lp (fun _ : ℕ ↦ 𝕜) 2 →L[𝕜] lp (fun _ : ℕ ↦ 𝕜) 2) (N : ℕ) :
    principalSubmatrix (fun j k ↦ ⟪lp.single 2 j (1 : 𝕜),
        (ContinuousLinearMap.id 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2) - G) (lp.single 2 k (1 : 𝕜))⟫_𝕜) N =
      1 - principalSubmatrix
        (fun j k ↦ ⟪lp.single 2 j (1 : 𝕜), G (lp.single 2 k (1 : 𝕜))⟫_𝕜) N := by
  ext j k; rw [principalSubmatrix_apply, sub_apply, ContinuousLinearMap.id_apply, inner_sub_right,
    Matrix.sub_apply, principalSubmatrix_apply, lp.inner_single_left]
  obtain rfl | hne := eq_or_ne j k
  · simp [lp.single_apply]
  · simp [lp.single_apply, hne, Fin.val_ne_of_ne hne]

/-- If `G : ℓ²(ℕ, 𝕜) →L[𝕜] ℓ²(ℕ, 𝕜)` satisfies `G.IsPositive` and
`(ContinuousLinearMap.id 𝕜 _ - G).IsPositive`, then its matrix entries
`g_{jk} = ⟪e_j, G e_k⟫_𝕜` satisfy `0 ≤ G_N ≤ I_N` for every `N : ℕ`. -/
theorem principalSubmatrix_loewner_of_isPositive_le_id {𝕜 : Type*} [RCLike 𝕜]
    {G : lp (fun _ : ℕ ↦ 𝕜) 2 →L[𝕜] lp (fun _ : ℕ ↦ 𝕜) 2} (hG : G.IsPositive)
    (hIdG : (ContinuousLinearMap.id 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2) - G).IsPositive) (N : ℕ) :
    (principalSubmatrix
        (fun j k ↦ ⟪lp.single 2 j (1 : 𝕜), G (lp.single 2 k (1 : 𝕜))⟫_𝕜) N).IsHermitian ∧
      (principalSubmatrix
        (fun j k ↦ ⟪lp.single 2 j (1 : 𝕜), G (lp.single 2 k (1 : 𝕜))⟫_𝕜) N).PosSemidef ∧
      (1 - principalSubmatrix
        (fun j k ↦ ⟪lp.single 2 j (1 : 𝕜), G (lp.single 2 k (1 : 𝕜))⟫_𝕜) N).PosSemidef := by
  have hP := posSemidef_principalSubmatrix_of_isPositive hG N
  exact ⟨hP.isHermitian, hP,
    principalSubmatrix_id_sub_eq G N ▸ posSemidef_principalSubmatrix_of_isPositive hIdG N⟩
/-- If `G : ℓ²(ℕ, 𝕜) →L[𝕜] ℓ²(ℕ, 𝕜)` satisfies `G.IsPositive` and
`(ContinuousLinearMap.id 𝕜 _ - G).IsPositive`, then its transposed (paper-convention) matrix
entries `g_{jk} = ⟪e_k, G e_j⟫_𝕜` also satisfy `0 ≤ G_N ≤ I_N` for every `N : ℕ`. -/
theorem principalSubmatrix_transpose_loewner_of_isPositive_le_id {𝕜 : Type*} [RCLike 𝕜]
    {G : lp (fun _ : ℕ ↦ 𝕜) 2 →L[𝕜] lp (fun _ : ℕ ↦ 𝕜) 2} (hG : G.IsPositive)
    (hIdG : (ContinuousLinearMap.id 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2) - G).IsPositive) (N : ℕ) :
    (principalSubmatrix
        (fun j k ↦ ⟪lp.single 2 k (1 : 𝕜), G (lp.single 2 j (1 : 𝕜))⟫_𝕜) N).IsHermitian ∧
      (principalSubmatrix
        (fun j k ↦ ⟪lp.single 2 k (1 : 𝕜), G (lp.single 2 j (1 : 𝕜))⟫_𝕜) N).PosSemidef ∧
      (1 - principalSubmatrix
        (fun j k ↦ ⟪lp.single 2 k (1 : 𝕜), G (lp.single 2 j (1 : 𝕜))⟫_𝕜) N).PosSemidef := by
  obtain ⟨_, hP, hI⟩ := principalSubmatrix_loewner_of_isPositive_le_id hG hIdG N
  have htr : principalSubmatrix
      (fun j k ↦ ⟪lp.single 2 k (1 : 𝕜), G (lp.single 2 j (1 : 𝕜))⟫_𝕜) N =
    (principalSubmatrix
      (fun j k ↦ ⟪lp.single 2 j (1 : 𝕜), G (lp.single 2 k (1 : 𝕜))⟫_𝕜) N)ᵀ := rfl
  have htr1 : 1 - principalSubmatrix
      (fun j k ↦ ⟪lp.single 2 k (1 : 𝕜), G (lp.single 2 j (1 : 𝕜))⟫_𝕜) N =
    (1 - principalSubmatrix
      (fun j k ↦ ⟪lp.single 2 j (1 : 𝕜), G (lp.single 2 k (1 : 𝕜))⟫_𝕜) N)ᵀ := by
    rw [htr, transpose_sub, transpose_one]
  exact ⟨htr ▸ hP.transpose.isHermitian, htr ▸ hP.transpose, htr1 ▸ hI.transpose⟩

/-- Equivalence between the operator order bounds `0 ≤ G ≤ I` on `ℓ²(ℕ, 𝕜)` and the principal
submatrix Loewner bounds `0 ≤ G_N ≤ I_N` for all `N : ℕ`. -/
theorem isPositive_and_id_sub_isPositive_iff_principalSubmatrix {𝕜 : Type*} [RCLike 𝕜]
    {G : lp (fun _ : ℕ ↦ 𝕜) 2 →L[𝕜] lp (fun _ : ℕ ↦ 𝕜) 2} :
    (G.IsPositive ∧
        (ContinuousLinearMap.id 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2) - G).IsPositive) ↔
      ∀ N : ℕ, (principalSubmatrix
          (fun j k ↦ ⟪lp.single 2 j (1 : 𝕜), G (lp.single 2 k (1 : 𝕜))⟫_𝕜) N).IsHermitian ∧
        (principalSubmatrix
          (fun j k ↦ ⟪lp.single 2 j (1 : 𝕜), G (lp.single 2 k (1 : 𝕜))⟫_𝕜) N).PosSemidef ∧
        (1 - principalSubmatrix
          (fun j k ↦ ⟪lp.single 2 j (1 : 𝕜), G (lp.single 2 k (1 : 𝕜))⟫_𝕜) N).PosSemidef := by
  refine ⟨fun ⟨hG, hIdG⟩ N ↦ principalSubmatrix_loewner_of_isPositive_le_id hG hIdG N,
    fun hN ↦ ?_⟩
  have htend : ∀ c : lp (fun _ : ℕ ↦ 𝕜) 2,
      Tendsto (fun N : ℕ ↦ ∑ j ∈ Finset.range N, lp.single 2 j (c j)) atTop (𝓝 c) := fun c ↦
    (lp.hasSum_single (E := fun _ : ℕ ↦ 𝕜) (p := 2) (by norm_num) c).tendsto_sum_nat
  have hfin_eq : ∀ (N : ℕ) (c : lp (fun _ : ℕ ↦ 𝕜) 2),
      (∑ j ∈ Finset.range N, lp.single 2 j (c j)) =
        ∑ j : Fin N, lp.single 2 j.1 (c j.1) := fun N c ↦ (Fin.sum_univ_eq_sum_range _ N).symm
  have hsymm : G.IsSymmetric := fun c d ↦ by
    have hstep : ∀ N : ℕ, ⟪G (∑ j ∈ Finset.range N, lp.single 2 j (c j)),
          ∑ k ∈ Finset.range N, lp.single 2 k (d k)⟫_𝕜 =
        ⟪∑ j ∈ Finset.range N, lp.single 2 j (c j),
          G (∑ k ∈ Finset.range N, lp.single 2 k (d k))⟫_𝕜 := fun N ↦ by
      let cF : Fin N → 𝕜 := fun j ↦ (c : ℕ → 𝕜) j.1
      let dF : Fin N → 𝕜 := fun j ↦ (d : ℕ → 𝕜) j.1
      have hH := (hN N).1
      rw [hfin_eq N c, hfin_eq N d, ← inner_conj_symm (G _)]
      change conj ⟪∑ k : Fin N, lp.single 2 k.1 (dF k), G (∑ j : Fin N, lp.single 2 j.1 (cF j))⟫_𝕜 =
        ⟪∑ j : Fin N, lp.single 2 j.1 (cF j), G (∑ k : Fin N, lp.single 2 k.1 (dF k))⟫_𝕜
      rw [inner_sum_single_apply, inner_sum_single_apply, ← RCLike.star_def,
        ← Matrix.IsHermitian.star_dotProduct_mulVec_comm hH cF dF, star_star]
    exact tendsto_nhds_unique ((Filter.Tendsto.inner (G.continuous.tendsto c |>.comp (htend c))
      (htend d)).congr hstep) (Filter.Tendsto.inner (htend c)
        (G.continuous.tendsto d |>.comp (htend d)))
  have hpos_of : ∀ (T : lp (fun _ : ℕ ↦ 𝕜) 2 →L[𝕜] lp (fun _ : ℕ ↦ 𝕜) 2), T.IsSymmetric →
      (∀ N : ℕ, (principalSubmatrix
        (fun j k ↦ ⟪lp.single 2 j (1 : 𝕜), T (lp.single 2 k (1 : 𝕜))⟫_𝕜) N).PosSemidef) →
      T.IsPositive := fun T hTsymm hTP ↦ ⟨hTsymm, fun c ↦ by
    have hstep : ∀ N : ℕ, 0 ≤ RCLike.re ⟪T (∑ j ∈ Finset.range N, lp.single 2 j (c j)),
        ∑ j ∈ Finset.range N, lp.single 2 j (c j)⟫_𝕜 := fun N ↦ by
      rw [inner_re_symm, hfin_eq N c, inner_sum_single_apply]
      exact (RCLike.nonneg_iff.mp ((hTP N).dotProduct_mulVec_nonneg fun j ↦ c j.1)).1
    exact ge_of_tendsto (RCLike.continuous_re.continuousAt.tendsto.comp
      (Filter.Tendsto.inner (T.continuous.tendsto c |>.comp (htend c)) (htend c)))
      (Eventually.of_forall hstep)⟩
  refine ⟨hpos_of G hsymm (fun N ↦ (hN N).2.1),
    hpos_of (ContinuousLinearMap.id 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2) - G)
      (ContinuousLinearMap.isPositive_id.isSymmetric.sub hsymm) (fun N ↦ ?_)⟩
  rw [principalSubmatrix_id_sub_eq]; exact (hN N).2.2

/-- **Operator square-root Bessel realization**: for any positive operator
`G : ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ)` with `(id - G).IsPositive`, the sequence
`x j := (CFC.sqrt G) (lp.single 2 j 1)` is a Bessel sequence with Bessel bound `1`. -/
theorem isBesselSeqBoundOne_cfcSqrt_single
    {G : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2} (hG : G.IsPositive)
    (hIdG : (ContinuousLinearMap.id ℂ (lp (fun _ : ℕ ↦ ℂ) 2) - G).IsPositive) :
    IsBesselSeqBoundOne ℂ (fun j : ℕ ↦ (CFC.sqrt G) (lp.single 2 j (1 : ℂ))) := by
  intro F c
  have hG0 : 0 ≤ G := ContinuousLinearMap.nonneg_iff_isPositive.mpr hG
  have hsqrt_pos : (CFC.sqrt G).IsPositive :=
    ContinuousLinearMap.nonneg_iff_isPositive.mp (CFC.sqrt_nonneg G)
  have hsqrt_sq : ∀ v : lp (fun _ : ℕ ↦ ℂ) 2, (CFC.sqrt G) ((CFC.sqrt G) v) = G v := fun v ↦ by
    rw [← mul_apply_eq_comp, CFC.sqrt_mul_sqrt_self G hG0]
  let u : lp (fun _ : ℕ ↦ ℂ) 2 := ∑ j ∈ F, lp.single 2 j (c j)
  have hsum_eq : (∑ j ∈ F, c j • (CFC.sqrt G) (lp.single 2 j (1 : ℂ))) = (CFC.sqrt G) u := by
    simp_rw [← map_smul]; rw [← map_sum]
    exact congrArg (fun v ↦ (CFC.sqrt G) v)
      (Finset.sum_congr rfl fun j _ ↦ (single_eq_smul_single_one j (c j)).symm)
  have hnorm_sq : ‖(CFC.sqrt G) u‖ ^ 2 = RCLike.re ⟪G u, u⟫_ℂ := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), hsqrt_pos.inner_left_eq_inner_right, hsqrt_sq,
      ← hG.inner_left_eq_inner_right]
  have hle_u : RCLike.re ⟪G u, u⟫_ℂ ≤ ‖u‖ ^ 2 := by
    have hnn := hIdG.re_inner_nonneg_left u
    rwa [sub_apply, ContinuousLinearMap.id_apply, inner_sub_left, map_sub,
      inner_self_eq_norm_sq, sub_nonneg] at hnn
  have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
  have hu_norm : ‖u‖ ^ 2 = ∑ j ∈ F, ‖c j‖ ^ 2 := by
    have hn := lp.norm_sum_single (E := fun _ : ℕ ↦ ℂ) (p := 2) (by rw [h2]; positivity) c F
    rw [h2] at hn; simpa [u, Real.rpow_two] using hn
  rw [hsum_eq, hnorm_sq, ← hu_norm]; exact hle_u
/-- Standard inner-product realization for `x j := (CFC.sqrt G) (lp.single 2 j 1)`:
`⟪x j, x k⟫_ℂ = ⟪lp.single 2 j 1, G (lp.single 2 k 1)⟫_ℂ`. -/
theorem inner_cfcSqrt_single_eq
    {G : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2} (hG : G.IsPositive) (j k : ℕ) :
    ⟪(CFC.sqrt G) (lp.single 2 j (1 : ℂ)), (CFC.sqrt G) (lp.single 2 k (1 : ℂ))⟫_ℂ =
      ⟪lp.single 2 j (1 : ℂ), G (lp.single 2 k (1 : ℂ))⟫_ℂ := by
  have hG0 : 0 ≤ G := ContinuousLinearMap.nonneg_iff_isPositive.mpr hG
  have hsqrt_pos : (CFC.sqrt G).IsPositive :=
    ContinuousLinearMap.nonneg_iff_isPositive.mp (CFC.sqrt_nonneg G)
  rw [hsqrt_pos.inner_left_eq_inner_right, ← mul_apply_eq_comp, CFC.sqrt_mul_sqrt_self G hG0]
/-- Paper-convention inner-product realization for `x j := (CFC.sqrt G) (lp.single 2 j 1)`:
`⟪x k, x j⟫_ℂ = ⟪lp.single 2 k 1, G (lp.single 2 j 1)⟫_ℂ`. -/
theorem inner_cfcSqrt_single_symm_eq
    {G : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2} (hG : G.IsPositive) (j k : ℕ) :
    ⟪(CFC.sqrt G) (lp.single 2 k (1 : ℂ)), (CFC.sqrt G) (lp.single 2 j (1 : ℂ))⟫_ℂ =
      ⟪lp.single 2 k (1 : ℂ), G (lp.single 2 j (1 : ℂ))⟫_ℂ := inner_cfcSqrt_single_eq hG k j
/-- Every operator `G : ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ)` with `0 ≤ G ≤ I` is realized as the Gram
operator of a Bessel sequence `x : ℕ → ℓ²(ℕ, ℂ)` with Bessel bound `1`. -/
theorem exists_isBesselSeqBoundOne_of_isPositive_le_id
    {G : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2} (hG : G.IsPositive)
    (hIdG : (ContinuousLinearMap.id ℂ (lp (fun _ : ℕ ↦ ℂ) 2) - G).IsPositive) :
    ∃ x : ℕ → lp (fun _ : ℕ ↦ ℂ) 2, IsBesselSeqBoundOne ℂ x ∧
      (∀ j k : ℕ, ⟪x k, x j⟫_ℂ = ⟪lp.single 2 k (1 : ℂ), G (lp.single 2 j (1 : ℂ))⟫_ℂ) ∧
      (∀ j k : ℕ, ⟪x j, x k⟫_ℂ = ⟪lp.single 2 j (1 : ℂ), G (lp.single 2 k (1 : ℂ))⟫_ℂ) :=
  ⟨fun j ↦ (CFC.sqrt G) (lp.single 2 j (1 : ℂ)), isBesselSeqBoundOne_cfcSqrt_single hG hIdG,
    inner_cfcSqrt_single_symm_eq hG, inner_cfcSqrt_single_eq hG⟩
end OperatorMatrixConverseAndSqrt

/-! ### Schur / Kaczmarz--Steinhaus contractive image and orthonormal dilation -/

section SchurExtension

variable {𝕜 H H' ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [NormedAddCommGroup H'] [InnerProductSpace 𝕜 H']

/-- A continuous linear map `P : H' →L[𝕜] H` maps any `B`-Bessel sequence in `H'` to a
`(‖P‖ ^ 2 * B)`-Bessel sequence in `H`. -/
theorem IsBesselSeq.map_continuousLinearMap {y : ι → H'} {B : ℝ} (hy : IsBesselSeq 𝕜 y B)
    (P : H' →L[𝕜] H) : IsBesselSeq 𝕜 (fun j ↦ P (y j)) (‖P‖ ^ 2 * B) := by
  refine ⟨mul_nonneg (sq_nonneg ‖P‖) hy.nonneg, fun F c ↦ ?_⟩
  have hmap : ∑ j ∈ F, c j • P (y j) = P (∑ j ∈ F, c j • y j) := by rw [map_sum]; simp
  rw [hmap]
  calc ‖P (∑ j ∈ F, c j • y j)‖ ^ 2 ≤ (‖P‖ * ‖∑ j ∈ F, c j • y j‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (P.le_opNorm _) 2
    _ = ‖P‖ ^ 2 * ‖∑ j ∈ F, c j • y j‖ ^ 2 := mul_pow _ _ 2
    _ ≤ ‖P‖ ^ 2 * (B * ∑ j ∈ F, ‖c j‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (hy.norm_sum_sq_le F c) (sq_nonneg ‖P‖)
    _ = (‖P‖ ^ 2 * B) * ∑ j ∈ F, ‖c j‖ ^ 2 := by ring

/-- A contraction `P : H' →L[𝕜] H` (`‖P‖ ≤ 1`) preserves `IsBesselSeqBoundOne`. -/
theorem IsBesselSeqBoundOne.map_of_opNorm_le_one {y : ι → H'} (hy : IsBesselSeqBoundOne 𝕜 y)
    (P : H' →L[𝕜] H) (hP : ‖P‖ ≤ 1) : IsBesselSeqBoundOne 𝕜 (fun j ↦ P (y j)) := by
  have h1 : ‖P‖ ^ 2 * 1 ≤ 1 := by rw [mul_one, sq_le_one_iff₀ (norm_nonneg P)]; exact hP
  exact isBesselSeqBoundOne_iff_isBesselSeq_one.mpr
    ((hy.isBesselSeq.map_continuousLinearMap P).mono h1)
/-- **Schur / Kaczmarz--Steinhaus orthonormal extension necessity**: the image of an orthonormal
family `φ : ι → H'` under any linear contraction `P : H' →L[𝕜] H` (`‖P‖ ≤ 1`) is a Bessel
sequence with Bessel bound `1`. -/
theorem orthonormal_isBesselSeqBoundOne_of_opNorm_le_one {φ : ι → H'}
    (hφ : Orthonormal 𝕜 φ) (P : H' →L[𝕜] H) (hP : ‖P‖ ≤ 1) :
    IsBesselSeqBoundOne 𝕜 (fun j ↦ P (φ j)) :=
  (orthonormal_isBesselSeqBoundOne hφ).map_of_opNorm_le_one P hP
/-- Orthogonal projection of an orthonormal family onto a closed subspace `U : Submodule 𝕜 H` is a
Bessel sequence with Bessel bound `1`. -/
theorem orthonormal_isBesselSeqBoundOne_starProjection {φ : ι → H} (hφ : Orthonormal 𝕜 φ)
    (U : Submodule 𝕜 H) [U.HasOrthogonalProjection] :
    IsBesselSeqBoundOne 𝕜 (fun j ↦ U.starProjection (φ j)) :=
  orthonormal_isBesselSeqBoundOne_of_opNorm_le_one hφ U.starProjection U.starProjection_norm_le
end SchurExtension

section SchurNaimarkDilation

/-- **Schur / Kaczmarz--Steinhaus orthonormal dilation criterion**: in a complex Hilbert space
`H`, a countable family `x : ℕ → H` is a Bessel sequence with Bessel bound `1` if and only if
`x` is the contractive image `x j = P (φ j)` of an orthonormal sequence `φ : ℕ → H ⊕₂ ℓ²(ℕ, ℂ)`
under a continuous linear map `P` with `‖P‖ ≤ 1`. -/
theorem exists_orthonormal_dilation_iff_isBesselSeqBoundOne
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {x : ℕ → H} :
    (∃ (φ : ℕ → WithLp 2 (H × lp (fun _ : ℕ ↦ ℂ) 2))
        (P : WithLp 2 (H × lp (fun _ : ℕ ↦ ℂ) 2) →L[ℂ] H),
        Orthonormal ℂ φ ∧ ‖P‖ ≤ 1 ∧ ∀ j : ℕ, P (φ j) = x j) ↔
      IsBesselSeqBoundOne ℂ x := by
  refine ⟨fun ⟨φ, P, hφ, hP, hPx⟩ ↦ ?_, fun hx ↦ ?_⟩
  · simpa [hPx] using orthonormal_isBesselSeqBoundOne_of_opNorm_le_one hφ P hP
  · let G := besselGramCLM hx
    let D := ContinuousLinearMap.id ℂ (lp (fun _ : ℕ ↦ ℂ) 2) - G
    have hD : D.IsPositive := isPositive_id_sub_besselGramCLM hx
    let y : ℕ → lp (fun _ : ℕ ↦ ℂ) 2 := fun j ↦ (CFC.sqrt D) (lp.single 2 j (1 : ℂ))
    let φ : ℕ → WithLp 2 (H × lp (fun _ : ℕ ↦ ℂ) 2) := fun j ↦ WithLp.toLp 2 (x j, y j)
    let P : WithLp 2 (H × lp (fun _ : ℕ ↦ ℂ) 2) →L[ℂ] H :=
      (ContinuousLinearMap.fst ℂ H (lp (fun _ : ℕ ↦ ℂ) 2)).comp
        (WithLp.prodContinuousLinearEquiv 2 ℂ H (lp (fun _ : ℕ ↦ ℂ) 2)).toContinuousLinearMap
    have hP_norm : ‖P‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound P zero_le_one fun z ↦ ?_
      rw [one_mul, WithLp.prod_norm_eq_add (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
      have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
      rw [h2]; change ‖(WithLp.ofLp z).1‖ ≤ _
      have hsq : ‖(WithLp.ofLp z).1‖ ^ (2 : ℝ) ≤
          ‖(WithLp.ofLp z).1‖ ^ (2 : ℝ) + ‖(WithLp.ofLp z).2‖ ^ (2 : ℝ) :=
        le_add_of_nonneg_right (by positivity)
      calc ‖(WithLp.ofLp z).1‖ = (‖(WithLp.ofLp z).1‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := by
            rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel two_ne_zero, Real.rpow_one]
        _ ≤ (‖(WithLp.ofLp z).1‖ ^ (2 : ℝ) + ‖(WithLp.ofLp z).2‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) :=
          Real.rpow_le_rpow (by positivity) hsq (by positivity)
    have hφ_ortho : Orthonormal ℂ φ := by
      rw [orthonormal_iff_ite]; intro j k
      have hinner : ⟪φ j, φ k⟫_ℂ = ⟪x j, x k⟫_ℂ + ⟪y j, y k⟫_ℂ := rfl
      rw [hinner, inner_cfcSqrt_single_eq hD j k, sub_apply, ContinuousLinearMap.id_apply,
        inner_sub_right, inner_single_besselGramCLM_single hx j k, add_sub_cancel,
        lp.inner_single_left]
      by_cases hjk : j = k <;> simp [hjk, lp.single_apply]
    exact ⟨φ, P, hφ_ortho, hP_norm, fun _ ↦ rfl⟩

end SchurNaimarkDilation

end InnerProductSpace

end Papers.arxiv_2608_12280
