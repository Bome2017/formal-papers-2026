module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Benner, Martin Köhler, Xiaobo Liu,
   Eda Oktay, "Reduced and Mixed-Precision Block Householder QR Factorization",
   arXiv:2610.38537, https://arxiv.org/abs/2610.38537. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Papers.arxiv_2610_38537.Defs

import PaperLib.Analysis.Matrix.OrthogonalProcrustes
import PaperLib.Analysis.Matrix.UnitaryProductPerturbation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Sequential Reflector Application and Lower-Right Block Embeddings

Unconditional Householder reflector helpers, sequential application of `r` mixed-precision
Householder reflectors to a matrix, and lower-right block embeddings with exact Frobenius and
spectral operator norm preservation in Lean with standard axioms, matching Sections 2–4 of Benner,
Köhler, Liu, and Oktay (*Reduced and Mixed-Precision Block Householder QR Factorization*,
`arXiv:2610.38537`):

1. **Unconditional exact Householder helpers and rank-one perturbations**: zero-vector behavior of
   exact and mixed-precision reflectors, unconditional orthogonality and elimination identities,
   and Frobenius-bounded rank-one backward perturbations.
2. **Sequential application of `r` reflectors to a matrix**: exact reflector sequence
   `seqExactReflector`, accumulated orthogonal matrices `seqExactQ` and `seqExactQTranspose`,
   recursive mixed-precision vector/matrix updates `mpSeqApplyVec` and `mpSeqApplyMat`, exact
   recovery, and generic per-step perturbation composition.
3. **Lower-right block embeddings and norm preservation**: `lowerTail`, `embedLowerBlock`
   (`I_k ⊕ M`), `embedLowerZeroBlock` (`0_k ⊕ ΔM`), multiplicative/transpose and unitary-group
   preservation, exact Frobenius and Euclidean operator norm preservation, and embedded
   mixed-precision reflector application `mpApplyEmbeddedReflector`.

## Main declarations

In `namespace Papers.arxiv_2610_38537`:
- Exact helpers: `householderReflector_unitVec_eq_householder`,
  `householderReflector_unitVec_mem_unitaryGroup_all`, `householderReflector_unitVec_mulVec_all`,
  `mpApplyReflector_zero_exact`, `exists_rankOne_perturbation_of_norm_le`,
  `l2_opNorm_le_of_opNorm_toEuclideanCLM_le`.
- Sequential application: `seqExactReflector`, `seqExactQ`, `seqExactQTranspose`,
  `mpSeqApplyVec`, `mpSeqApplyMat`, `mpSeqApplyVec_zero_round`, `mpSeqApplyMat_zero_round`,
  `mpSeqApplyVec_exists_perturbation_prod`.
- Block embeddings: `lowerTail`, `embedLowerBlock`, `embedLowerZeroBlock`,
  `embedLowerBlock_mem_unitaryGroup`, `frobenius_norm_embedLowerZeroBlock`,
  `opNorm_toEuclideanCLM_embedLowerZeroBlock_le_frobenius`, `l2_opNorm_embedLowerZeroBlock`,
  `mpApplyEmbeddedReflector`, `mpApplyEmbeddedReflector_zero_round`,
  `mpApplyEmbeddedReflector_eq_add_mulVec_of_sub`.

## Source correspondence

- `background.tex`: classical Householder reflector identities.
- `reduced_mixed_house.tex`: active subvectors of length `m - k`.
- `error.tex`: sequential reflector application (`Q^T = P_r ⋯ P_1`),
  and rank-one backward perturbation construction.

## Formalization Notes

None.
-/

public section

open Matrix

namespace Papers.arxiv_2610_38537

/-! ### 1. Unconditional exact Householder helpers and rank-one perturbations -/

section ExactAndPerturbationHelpers

private lemma list_ofFn_prod_succ' {m r : ℕ} (f : Fin (r + 1) → Matrix (Fin m) (Fin m) ℝ) :
    (List.ofFn f).prod = (List.ofFn (Fin.init f)).prod * f (Fin.last r) := by
  have h : List.ofFn f = List.ofFn (Fin.init f) ++ [f (Fin.last r)] := by
    rw [List.ofFn_succ', List.concat_eq_append]; rfl
  rw [h, List.prod_append, List.prod_singleton]

private lemma list_ofFn_reverse_prod_succ {m r : ℕ} (f : Fin (r + 1) → Matrix (Fin m) (Fin m) ℝ) :
    (List.ofFn f).reverse.prod = (List.ofFn fun k : Fin r ↦ f k.succ).reverse.prod * f 0 := by
  rw [List.ofFn_succ, List.reverse_cons, List.prod_append, List.prod_singleton]

private lemma flSum_zero_vec : ∀ {m : ℕ} (η : Fin m → ℝ), FloatingPoint.flSum 0 η = 0
  | 0, _ => FloatingPoint.flSum_zero _ _
  | 1, _ => FloatingPoint.flSum_one _ _
  | m + 2, η => by
      rw [FloatingPoint.flSum_succ_succ]
      have hinit : Fin.init (0 : Fin (m + 2) → ℝ) = 0 := rfl
      rw [hinit, flSum_zero_vec (Fin.init η)]
      simp

private lemma flDot_zero_left {m : ℕ} (y δ η : Fin m → ℝ) :
    FloatingPoint.flDot 0 y δ η = 0 := by
  rw [FloatingPoint.flDot_def]
  have h0 : (fun i : Fin m ↦ (0 : Fin m → ℝ) i * y i * (1 + δ i)) = 0 := by
    ext i; simp
  rw [h0, flSum_zero_vec]

/-- Exact Householder target scalar vanishes on the zero vector. -/
@[simp] theorem householderAlpha_zero_vec {m : ℕ} [NeZero m] :
    householderAlpha (0 : Fin m → ℝ) = 0 := by
  rw [householderAlpha_def]
  have h0 : WithLp.toLp 2 (0 : Fin m → ℝ) = 0 := rfl
  simp [h0]

/-- Exact unnormalized Householder vector vanishes on the zero vector. -/
@[simp] theorem householderUnnormVec_zero_vec {m : ℕ} [NeZero m] :
    householderUnnormVec (0 : Fin m → ℝ) = 0 := by
  rw [householderUnnormVec_def, householderAlpha_zero_vec]; simp

/-- Exact unit Householder vector vanishes on the zero vector. -/
@[simp] theorem householderUnitVec_zero_vec {m : ℕ} [NeZero m] :
    householderUnitVec (0 : Fin m → ℝ) = 0 := by
  rw [householderUnitVec_def, householderUnnormVec_zero_vec]; simp

/-- The Householder reflector associated with the zero vector is the identity matrix. -/
@[simp] theorem householderReflector_zero_right {m : ℕ} (β : ℝ) :
    householderReflector β (0 : Fin m → ℝ) = 1 := by
  rw [householderReflector_def]
  ext i j; simp

/-- The exact Householder reflector associated with the zero vector is the identity matrix. -/
theorem householderReflector_unitVec_zero_vec {m : ℕ} [NeZero m] :
    householderReflector 2 (householderUnitVec (0 : Fin m → ℝ)) = 1 := by
  rw [householderUnitVec_zero_vec, householderReflector_zero_right]

/-- Unconditional bridge to `Matrix.householder`, valid for both `x = 0` and `x ≠ 0`. -/
theorem householderReflector_unitVec_eq_householder {m : ℕ} [NeZero m] (x : Fin m → ℝ) :
    householderReflector 2 (householderUnitVec x) =
      Matrix.householder (WithLp.toLp 2 (householderUnitVec x)) := by
  by_cases hx : x = 0
  · subst hx
    have h0 : WithLp.toLp 2 (0 : Fin m → ℝ) = 0 := rfl
    rw [householderReflector_unitVec_zero_vec, householderUnitVec_zero_vec, h0,
      Matrix.householder_zero]
  · exact householderReflector_eq_householder hx

/-- Every exact Householder reflector `householderReflector 2 (householderUnitVec x)` is
orthogonal (including at `x = 0`). -/
theorem householderReflector_unitVec_mem_unitaryGroup_all {m : ℕ} [NeZero m] (x : Fin m → ℝ) :
    householderReflector 2 (householderUnitVec x) ∈ Matrix.unitaryGroup (Fin m) ℝ := by
  rw [householderReflector_unitVec_eq_householder]; exact Matrix.householder_mem_unitaryGroup _

/-- Every exact Householder reflector `householderReflector 2 (householderUnitVec x)` is
involutive (including at `x = 0`). -/
theorem householderReflector_unitVec_mul_self_all {m : ℕ} [NeZero m] (x : Fin m → ℝ) :
    householderReflector 2 (householderUnitVec x) *
      householderReflector 2 (householderUnitVec x) = 1 := by
  rw [householderReflector_unitVec_eq_householder]; exact Matrix.householder_mul_self _

/-- Unconditional coordinate elimination: for all `x : Fin m → ℝ`,
`householderReflector 2 (householderUnitVec x) *ᵥ x = householderAlpha x • Pi.single 0 1`. -/
theorem householderReflector_unitVec_mulVec_all {m : ℕ} [NeZero m] (x : Fin m → ℝ) :
    householderReflector 2 (householderUnitVec x) *ᵥ x = householderAlpha x • Pi.single 0 1 := by
  by_cases hx : x = 0
  · subst hx; simp
  · exact householderReflector_unitVec_mulVec hx

/-- Mixed-precision norm evaluation vanishes identically on the zero vector. -/
@[simp] theorem flNormHighToLow_zero_vec {m : ℕ} (δMul δAdd : Fin m → ℝ) (δSqrt δConv : ℝ) :
    flNormHighToLow (0 : Fin m → ℝ) δMul δAdd δSqrt δConv = 0 := by
  rw [flNormHighToLow_def, flDot_zero_left, FloatingPoint.flSqrt_def]; simp

/-- Computed Householder target scalar `mpHouseholderAlpha` vanishes on the zero vector. -/
@[simp] theorem mpHouseholderAlpha_zero_vec {m : ℕ} [NeZero m] (ρ : ReflectorRound m) :
    mpHouseholderAlpha (0 : Fin m → ℝ) ρ = 0 := by
  rw [mpHouseholderAlpha_def, flNormHighToLow_zero_vec]; simp

/-- Exact-arithmetic recovery for applying a computed reflector to any vector `b`, valid for both
`x = 0` and `x ≠ 0`. -/
theorem mpApplyReflector_zero_exact {m : ℕ} [NeZero m] (x b : Fin m → ℝ) :
    mpApplyReflector (mpHouseholderBeta x (ReflectorRound.zero m))
        (mpHouseholderVec x (ReflectorRound.zero m)) b (ApplyRound.zero m) =
      householderReflector 2 (householderUnitVec x) *ᵥ b := by
  rw [mpApplyReflector_zero, mpHouseholderVec_zero]
  by_cases hx : x = 0
  · subst hx
    rw [householderUnitVec_zero_vec, householderReflector_def, householderReflector_def]
    simp
  · rw [mpHouseholderBeta_zero hx]

open scoped Matrix.Norms.Frobenius in
/-- **Rank-one backward perturbation**: if `‖WithLp.toLp 2 u‖ ≤ ε * ‖WithLp.toLp 2 v‖` with
`0 ≤ ε`, then there exists `ΔP : Matrix (Fin m) (Fin m) ℝ` satisfying `ΔP *ᵥ v = u` and
Frobenius norm `‖ΔP‖ ≤ ε`. -/
theorem exists_rankOne_perturbation_of_norm_le {m : ℕ} (u v : Fin m → ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    (h : ‖WithLp.toLp 2 u‖ ≤ ε * ‖WithLp.toLp 2 v‖) :
    ∃ ΔP : Matrix (Fin m) (Fin m) ℝ, ΔP *ᵥ v = u ∧ ‖ΔP‖ ≤ ε := by
  by_cases hv : v = 0
  · subst hv
    have hv0 : WithLp.toLp 2 (0 : Fin m → ℝ) = 0 := rfl
    have hu0 : WithLp.toLp 2 u = 0 := norm_le_zero_iff.mp (by simpa [hv0] using h)
    refine ⟨0, ?_, by simpa using hε⟩
    rw [zero_mulVec]; exact (congrArg WithLp.ofLp hu0).symm
  · have hv_ne : WithLp.toLp 2 v ≠ 0 := fun h0 ↦ hv (congrArg WithLp.ofLp h0)
    set nv : ℝ := ‖WithLp.toLp 2 v‖
    have hnv_pos : 0 < nv := norm_pos_iff.mpr hv_ne
    have hdot : v ⬝ᵥ v = nv ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, sq, Real.norm_eq_abs]
    refine ⟨(nv ^ 2)⁻¹ • Matrix.vecMulVec u v, ?_, ?_⟩
    · ext i
      simp only [smul_mulVec, vecMulVec_mulVec, Pi.smul_apply, smul_eq_mul,
        MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, hdot]
      have hsq : nv ^ 2 ≠ 0 := pow_ne_zero 2 hnv_pos.ne'
      field_simp [hsq]
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (sq_pos_of_pos hnv_pos)),
        Matrix.frobenius_norm_vecMulVec]
      have hle : (nv ^ 2)⁻¹ * (‖WithLp.toLp 2 u‖ * nv) ≤ (nv ^ 2)⁻¹ * ((ε * nv) * nv) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h hnv_pos.le) (by positivity)
      refine hle.trans_eq ?_
      have hnv_ne : nv ≠ 0 := hnv_pos.ne'
      field_simp [hnv_ne]

open scoped Matrix.Norms.L2Operator in
/-- Converts an upper bound on `‖Matrix.toEuclideanCLM A‖` directly into an upper bound on the
scoped `ℓ²` operator norm `‖A‖`. -/
theorem l2_opNorm_le_of_opNorm_toEuclideanCLM_le {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) {c : ℝ}
    (h : ‖Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) A‖ ≤ c) : ‖A‖ ≤ c := by
  rwa [← Matrix.l2_opNorm_toEuclideanCLM]

end ExactAndPerturbationHelpers

/-! ### 2. Sequential application of `r` reflectors to a matrix -/

section SequentialApplication

/-- Exact Householder reflector `P_k = I - 2 v_k v_kᵀ` associated with the `k`-th seed vector
`x k` (reducing to `I` when `x k = 0`). -/
noncomputable def seqExactReflector {m r : ℕ} [NeZero m] (x : Fin r → Fin m → ℝ) (k : Fin r) :
    Matrix (Fin m) (Fin m) ℝ :=
  householderReflector 2 (householderUnitVec (x k))

/-- Definitional expansion of `seqExactReflector`. -/
theorem seqExactReflector_def {m r : ℕ} [NeZero m] (x : Fin r → Fin m → ℝ) (k : Fin r) :
    seqExactReflector x k = householderReflector 2 (householderUnitVec (x k)) := by rfl

/-- Every exact reflector `seqExactReflector x k` is symmetric. -/
@[simp] theorem seqExactReflector_transpose {m r : ℕ} [NeZero m] (x : Fin r → Fin m → ℝ)
    (k : Fin r) : (seqExactReflector x k)ᵀ = seqExactReflector x k := by
  rw [seqExactReflector_def]; exact householderReflector_transpose 2 _

/-- Every exact reflector `seqExactReflector x k` is symmetric (`Matrix.IsSymm`). -/
theorem seqExactReflector_isSymm {m r : ℕ} [NeZero m] (x : Fin r → Fin m → ℝ) (k : Fin r) :
    (seqExactReflector x k).IsSymm := seqExactReflector_transpose x k

/-- Every exact reflector `seqExactReflector x k` lies in `Matrix.unitaryGroup (Fin m) ℝ`. -/
theorem seqExactReflector_mem_unitaryGroup {m r : ℕ} [NeZero m] (x : Fin r → Fin m → ℝ)
    (k : Fin r) : seqExactReflector x k ∈ Matrix.unitaryGroup (Fin m) ℝ := by
  rw [seqExactReflector_def]; exact householderReflector_unitVec_mem_unitaryGroup_all (x k)

/-- Every exact reflector `seqExactReflector x k` is involutive. -/
@[simp] theorem seqExactReflector_mul_self {m r : ℕ} [NeZero m] (x : Fin r → Fin m → ℝ)
    (k : Fin r) : seqExactReflector x k * seqExactReflector x k = 1 := by
  rw [seqExactReflector_def]; exact householderReflector_unitVec_mul_self_all (x k)

/-- Exact accumulated orthogonal matrix `Q = P_0 P_1 ⋯ P_{r-1}` for a sequence of `r`
Householder reflectors. -/
noncomputable def seqExactQ {m r : ℕ} [NeZero m] (x : Fin r → Fin m → ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  (List.ofFn (seqExactReflector x)).prod

/-- Definitional expansion of `seqExactQ`. -/
theorem seqExactQ_def {m r : ℕ} [NeZero m] (x : Fin r → Fin m → ℝ) :
    seqExactQ x = (List.ofFn (seqExactReflector x)).prod := by rfl

/-- Exact accumulated transpose orthogonal matrix `Qᵀ = P_{r-1} ⋯ P_1 P_0` corresponding to
left-applying `P_0`, then `P_1`, ..., up to `P_{r-1}`. -/
noncomputable def seqExactQTranspose {m r : ℕ} [NeZero m] (x : Fin r → Fin m → ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  (List.ofFn (seqExactReflector x)).reverse.prod

/-- Definitional expansion of `seqExactQTranspose`. -/
theorem seqExactQTranspose_def {m r : ℕ} [NeZero m] (x : Fin r → Fin m → ℝ) :
    seqExactQTranspose x = (List.ofFn (seqExactReflector x)).reverse.prod := by rfl

/-- For `r = 0`, `seqExactQ x = 1`. -/
@[simp] theorem seqExactQ_zero {m : ℕ} [NeZero m] (x : Fin 0 → Fin m → ℝ) :
    seqExactQ x = 1 := by simp [seqExactQ_def]

/-- For `r = 0`, `seqExactQTranspose x = 1`. -/
@[simp] theorem seqExactQTranspose_zero {m : ℕ} [NeZero m] (x : Fin 0 → Fin m → ℝ) :
    seqExactQTranspose x = 1 := by simp [seqExactQTranspose_def]

/-- Tail step recurrence for `seqExactQ`: `Q_{r+1} = Q_r * P_r`. -/
theorem seqExactQ_succ {m r : ℕ} [NeZero m] (x : Fin (r + 1) → Fin m → ℝ) :
    seqExactQ x = seqExactQ (Fin.init x) * seqExactReflector x (Fin.last r) := by
  rw [seqExactQ_def, seqExactQ_def, list_ofFn_prod_succ']; rfl

/-- Head step recurrence for `seqExactQ`: `Q_{r+1} = P_0 * Q_{tail}`. -/
theorem seqExactQ_succ_head {m r : ℕ} [NeZero m] (x : Fin (r + 1) → Fin m → ℝ) :
    seqExactQ x = seqExactReflector x 0 * seqExactQ (fun k ↦ x k.succ) := by
  rw [seqExactQ_def, seqExactQ_def, List.ofFn_succ, List.prod_cons]; rfl

/-- Tail step recurrence for `seqExactQTranspose`: `Q_{r+1}ᵀ = P_r * Q_rᵀ`. -/
theorem seqExactQTranspose_succ {m r : ℕ} [NeZero m] (x : Fin (r + 1) → Fin m → ℝ) :
    seqExactQTranspose x = seqExactReflector x (Fin.last r) * seqExactQTranspose (Fin.init x) := by
  rw [seqExactQTranspose_def, seqExactQTranspose_def, List.ofFn_succ', List.concat_eq_append,
    List.reverse_concat, List.prod_cons]; rfl

/-- Head step recurrence for `seqExactQTranspose`: `Q_{r+1}ᵀ = Q_{tail}ᵀ * P_0`. -/
theorem seqExactQTranspose_succ_head {m r : ℕ} [NeZero m] (x : Fin (r + 1) → Fin m → ℝ) :
    seqExactQTranspose x = seqExactQTranspose (fun k ↦ x k.succ) * seqExactReflector x 0 := by
  rw [seqExactQTranspose_def, seqExactQTranspose_def, list_ofFn_reverse_prod_succ]; rfl

/-- Transpose identity `(seqExactQ x)ᵀ = seqExactQTranspose x`. -/
@[simp] theorem seqExactQ_transpose {m r : ℕ} [NeZero m] (x : Fin r → Fin m → ℝ) :
    (seqExactQ x)ᵀ = seqExactQTranspose x := by
  rw [seqExactQ_def, seqExactQTranspose_def, Matrix.transpose_list_prod]
  have hL : (List.ofFn (seqExactReflector x)).map transpose = List.ofFn (seqExactReflector x) := by
    rw [List.map_ofFn]
    exact congrArg List.ofFn (funext fun k ↦ seqExactReflector_transpose x k)
  rw [hL]

/-- Transpose identity `(seqExactQTranspose x)ᵀ = seqExactQ x`. -/
@[simp] theorem seqExactQTranspose_transpose {m r : ℕ} [NeZero m] (x : Fin r → Fin m → ℝ) :
    (seqExactQTranspose x)ᵀ = seqExactQ x := by
  rw [← seqExactQ_transpose, transpose_transpose]

/-- `seqExactQ x` is orthogonal (`∈ Matrix.unitaryGroup (Fin m) ℝ`). -/
theorem seqExactQ_mem_unitaryGroup {m r : ℕ} [NeZero m] (x : Fin r → Fin m → ℝ) :
    seqExactQ x ∈ Matrix.unitaryGroup (Fin m) ℝ := by
  rw [seqExactQ_def]
  refine Matrix.list_prod_mem_unitaryGroup _ fun M hM ↦ ?_
  rw [List.mem_ofFn] at hM; rcases hM with ⟨k, rfl⟩
  exact seqExactReflector_mem_unitaryGroup x k

/-- `seqExactQTranspose x` is orthogonal (`∈ Matrix.unitaryGroup (Fin m) ℝ`). -/
theorem seqExactQTranspose_mem_unitaryGroup {m r : ℕ} [NeZero m] (x : Fin r → Fin m → ℝ) :
    seqExactQTranspose x ∈ Matrix.unitaryGroup (Fin m) ℝ := by
  rw [← seqExactQ_transpose]
  simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
    Unitary.star_mem (seqExactQ_mem_unitaryGroup x)

/-- Orthogonality identity `seqExactQ x * seqExactQTranspose x = 1`. -/
@[simp] theorem seqExactQ_mul_seqExactQTranspose {m r : ℕ} [NeZero m] (x : Fin r → Fin m → ℝ) :
    seqExactQ x * seqExactQTranspose x = 1 := by
  have h := mem_unitaryGroup_iff.mp (seqExactQ_mem_unitaryGroup x)
  simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial,
    seqExactQ_transpose] using h

/-- Orthogonality identity `seqExactQTranspose x * seqExactQ x = 1`. -/
@[simp] theorem seqExactQTranspose_mul_seqExactQ {m r : ℕ} [NeZero m] (x : Fin r → Fin m → ℝ) :
    seqExactQTranspose x * seqExactQ x = 1 := by
  have h := mem_unitaryGroup_iff'.mp (seqExactQ_mem_unitaryGroup x)
  simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial,
    seqExactQ_transpose] using h

/-- Sequential mixed-precision application of `r` computed Householder reflectors to a single
vector `b : Fin m → ℝ`, applying step `0`, then step `1`, ..., up to step `r - 1`. -/
noncomputable def mpSeqApplyVec {m : ℕ} [NeZero m] :
    {r : ℕ} → (Fin r → Fin m → ℝ) → (Fin r → ReflectorRound m) →
      (Fin r → ApplyRound m) → (Fin m → ℝ) → (Fin m → ℝ)
  | 0, _, _, _, b => b
  | r + 1, x, ρ, σ, b =>
      let y := mpSeqApplyVec (Fin.init x) (Fin.init ρ) (Fin.init σ) b
      mpApplyReflector (mpHouseholderBeta (x (Fin.last r)) (ρ (Fin.last r)))
        (mpHouseholderVec (x (Fin.last r)) (ρ (Fin.last r))) y (σ (Fin.last r))

/-- Base step (`r = 0`) of `mpSeqApplyVec`. -/
@[simp] theorem mpSeqApplyVec_zero {m : ℕ} [NeZero m] (x : Fin 0 → Fin m → ℝ)
    (ρ : Fin 0 → ReflectorRound m) (σ : Fin 0 → ApplyRound m) (b : Fin m → ℝ) :
    mpSeqApplyVec x ρ σ b = b := by rfl

/-- Tail step unfolding (`r + 1`) of `mpSeqApplyVec`. -/
theorem mpSeqApplyVec_succ {m r : ℕ} [NeZero m] (x : Fin (r + 1) → Fin m → ℝ)
    (ρ : Fin (r + 1) → ReflectorRound m) (σ : Fin (r + 1) → ApplyRound m) (b : Fin m → ℝ) :
    mpSeqApplyVec x ρ σ b =
      mpApplyReflector (mpHouseholderBeta (x (Fin.last r)) (ρ (Fin.last r)))
        (mpHouseholderVec (x (Fin.last r)) (ρ (Fin.last r)))
        (mpSeqApplyVec (Fin.init x) (Fin.init ρ) (Fin.init σ) b) (σ (Fin.last r)) := by rfl

/-- Head step unfolding (`0` followed by `1, ..., r`) of `mpSeqApplyVec`. -/
theorem mpSeqApplyVec_succ_head {m : ℕ} [NeZero m] :
    ∀ {r : ℕ} (x : Fin (r + 1) → Fin m → ℝ) (ρ : Fin (r + 1) → ReflectorRound m)
      (σ : Fin (r + 1) → ApplyRound m) (b : Fin m → ℝ),
      mpSeqApplyVec x ρ σ b =
        mpSeqApplyVec (fun k ↦ x k.succ) (fun k ↦ ρ k.succ) (fun k ↦ σ k.succ)
          (mpApplyReflector (mpHouseholderBeta (x 0) (ρ 0))
            (mpHouseholderVec (x 0) (ρ 0)) b (σ 0))
  | 0, _, _, _, _ => by simp [mpSeqApplyVec_succ]
  | r + 1, x, ρ, σ, b => by
      rw [mpSeqApplyVec_succ, mpSeqApplyVec_succ_head (Fin.init x) (Fin.init ρ) (Fin.init σ) b]
      have hx0 : Fin.init x 0 = x 0 := rfl
      have hρ0 : Fin.init ρ 0 = ρ 0 := rfl
      have hσ0 : Fin.init σ 0 = σ 0 := rfl
      have hxi : (fun k : Fin r ↦ Fin.init x k.succ) = Fin.init (fun k : Fin (r + 1) ↦ x k.succ) :=
        funext fun k ↦ congrArg x (Fin.ext rfl)
      have hρi : (fun k : Fin r ↦ Fin.init ρ k.succ) = Fin.init (fun k : Fin (r + 1) ↦ ρ k.succ) :=
        funext fun k ↦ congrArg ρ (Fin.ext rfl)
      have hσi : (fun k : Fin r ↦ Fin.init σ k.succ) = Fin.init (fun k : Fin (r + 1) ↦ σ k.succ) :=
        funext fun k ↦ congrArg σ (Fin.ext rfl)
      have hxl : x (Fin.last (r + 1)) = (fun k : Fin (r + 1) ↦ x k.succ) (Fin.last r) :=
        congrArg x (Fin.ext rfl)
      have hρl : ρ (Fin.last (r + 1)) = (fun k : Fin (r + 1) ↦ ρ k.succ) (Fin.last r) :=
        congrArg ρ (Fin.ext rfl)
      have hσl : σ (Fin.last (r + 1)) = (fun k : Fin (r + 1) ↦ σ k.succ) (Fin.last r) :=
        congrArg σ (Fin.ext rfl)
      rw [hx0, hρ0, hσ0, hxi, hρi, hσi, hxl, hρl, hσl]
      exact (mpSeqApplyVec_succ (fun k ↦ x k.succ) (fun k ↦ ρ k.succ) (fun k ↦ σ k.succ) _).symm

/-- Exact-arithmetic recovery for `mpSeqApplyVec`: with zero rounding perturbations,
`mpSeqApplyVec x 0 0 b = seqExactQTranspose x *ᵥ b`. -/
theorem mpSeqApplyVec_zero_round {m : ℕ} [NeZero m] :
    ∀ {r : ℕ} (x : Fin r → Fin m → ℝ) (b : Fin m → ℝ),
      mpSeqApplyVec x (fun _ ↦ ReflectorRound.zero m) (fun _ ↦ ApplyRound.zero m) b =
        seqExactQTranspose x *ᵥ b
  | 0, _, _ => by simp
  | r + 1, x, b => by
      rw [mpSeqApplyVec_succ, seqExactQTranspose_succ, ← mulVec_mulVec]
      have ih := mpSeqApplyVec_zero_round (Fin.init x) b
      have hρ : Fin.init (fun _ : Fin (r + 1) ↦ ReflectorRound.zero m) =
          fun _ : Fin r ↦ ReflectorRound.zero m := rfl
      have hσ : Fin.init (fun _ : Fin (r + 1) ↦ ApplyRound.zero m) =
          fun _ : Fin r ↦ ApplyRound.zero m := rfl
      rw [hρ, hσ, ih, mpApplyReflector_zero_exact, seqExactReflector_def]

/-- Generic backward-error product composition for `mpSeqApplyVec`: if each step `k` admits a
perturbation `ΔP` satisfying `Good k ΔP` on any vector, then `mpSeqApplyVec x ρ σ b` equals a
perturbed product `(P_{r-1} + ΔP_{r-1}) ⋯ (P_0 + ΔP_0) *ᵥ b` with `∀ k, Good k (ΔP k)`. -/
theorem mpSeqApplyVec_exists_perturbation_prod {m : ℕ} [NeZero m] :
    ∀ {r : ℕ} (x : Fin r → Fin m → ℝ) (ρ : Fin r → ReflectorRound m)
      (σ : Fin r → ApplyRound m) (b : Fin m → ℝ)
      (Good : Fin r → Matrix (Fin m) (Fin m) ℝ → Prop),
      (∀ (k : Fin r) (v : Fin m → ℝ),
        ∃ ΔP : Matrix (Fin m) (Fin m) ℝ, Good k ΔP ∧
          mpApplyReflector (mpHouseholderBeta (x k) (ρ k))
            (mpHouseholderVec (x k) (ρ k)) v (σ k) = (seqExactReflector x k + ΔP) *ᵥ v) →
      ∃ ΔP : Fin r → Matrix (Fin m) (Fin m) ℝ,
        (∀ k, Good k (ΔP k)) ∧
          mpSeqApplyVec x ρ σ b =
            (List.ofFn fun k ↦ seqExactReflector x k + ΔP k).reverse.prod *ᵥ b
  | 0, _, _, _, _, _, _ => ⟨Fin.elim0, fun k ↦ Fin.elim0 k, by simp⟩
  | r + 1, x, ρ, σ, b, Good, hstep => by
      obtain ⟨ΔP', hGood', hEq'⟩ :=
        mpSeqApplyVec_exists_perturbation_prod (Fin.init x) (Fin.init ρ) (Fin.init σ) b
          (fun k M ↦ Good k.castSucc M) (fun k v ↦ hstep k.castSucc v)
      obtain ⟨ΔPlast, hGoodLast, hEqLast⟩ :=
        hstep (Fin.last r) (mpSeqApplyVec (Fin.init x) (Fin.init ρ) (Fin.init σ) b)
      let ΔP : Fin (r + 1) → Matrix (Fin m) (Fin m) ℝ := Fin.lastCases ΔPlast ΔP'
      refine ⟨ΔP, fun k ↦ ?_, ?_⟩
      · cases k using Fin.lastCases with
        | last => simpa [ΔP] using hGoodLast
        | cast j => simpa [ΔP] using hGood' j
      · rw [mpSeqApplyVec_succ, hEqLast, hEq', List.ofFn_succ', List.concat_eq_append,
          List.reverse_concat, List.prod_cons, ← mulVec_mulVec]
        have hlast : ΔP (Fin.last r) = ΔPlast := by simp [ΔP]
        have hinit : (fun j : Fin r ↦ seqExactReflector x j.castSucc + ΔP j.castSucc) =
            fun j : Fin r ↦ seqExactReflector (Fin.init x) j + ΔP' j := by
          ext j i₁ i₂; simp [ΔP, Fin.init, seqExactReflector_def]
        rw [hlast, hinit]

/-- Sequential mixed-precision application of `r` computed Householder reflectors to a matrix
`A : Matrix (Fin m) (Fin n) ℝ`, applying `mpSeqApplyVec` columnwise. -/
noncomputable def mpSeqApplyMat {m n r : ℕ} [NeZero m] (A : Matrix (Fin m) (Fin n) ℝ)
    (x : Fin r → Fin m → ℝ) (ρ : Fin r → ReflectorRound m)
    (σ : Fin r → Fin n → ApplyRound m) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j ↦ mpSeqApplyVec x ρ (fun k ↦ σ k j) (fun l ↦ A l j) i

/-- Definitional expansion of `mpSeqApplyMat`. -/
theorem mpSeqApplyMat_def {m n r : ℕ} [NeZero m] (A : Matrix (Fin m) (Fin n) ℝ)
    (x : Fin r → Fin m → ℝ) (ρ : Fin r → ReflectorRound m)
    (σ : Fin r → Fin n → ApplyRound m) :
    mpSeqApplyMat A x ρ σ =
      Matrix.of fun i j ↦ mpSeqApplyVec x ρ (fun k ↦ σ k j) (fun l ↦ A l j) i := by rfl

/-- Entrywise evaluation of `mpSeqApplyMat`. -/
@[simp, grind =] theorem mpSeqApplyMat_apply {m n r : ℕ} [NeZero m] (A : Matrix (Fin m) (Fin n) ℝ)
    (x : Fin r → Fin m → ℝ) (ρ : Fin r → ReflectorRound m)
    (σ : Fin r → Fin n → ApplyRound m) (i : Fin m) (j : Fin n) :
    mpSeqApplyMat A x ρ σ i j = mpSeqApplyVec x ρ (fun k ↦ σ k j) (fun l ↦ A l j) i := by rfl

/-- Column `j` of `mpSeqApplyMat A x ρ σ` equals `mpSeqApplyVec` applied to column `j` of `A`. -/
theorem mpSeqApplyMat_col {m n r : ℕ} [NeZero m] (A : Matrix (Fin m) (Fin n) ℝ)
    (x : Fin r → Fin m → ℝ) (ρ : Fin r → ReflectorRound m)
    (σ : Fin r → Fin n → ApplyRound m) (j : Fin n) :
    (fun i ↦ mpSeqApplyMat A x ρ σ i j) = mpSeqApplyVec x ρ (fun k ↦ σ k j) (fun l ↦ A l j) := by
  rfl

/-- Base step (`r = 0`) of `mpSeqApplyMat`: `mpSeqApplyMat A x ρ σ = A`. -/
@[simp] theorem mpSeqApplyMat_zero {m n : ℕ} [NeZero m] (A : Matrix (Fin m) (Fin n) ℝ)
    (x : Fin 0 → Fin m → ℝ) (ρ : Fin 0 → ReflectorRound m)
    (σ : Fin 0 → Fin n → ApplyRound m) : mpSeqApplyMat A x ρ σ = A := by
  ext i j; simp

/-- Step unfolding on column `j` of `mpSeqApplyMat` at `r + 1`. -/
theorem mpSeqApplyMat_succ_col {m n r : ℕ} [NeZero m] (A : Matrix (Fin m) (Fin n) ℝ)
    (x : Fin (r + 1) → Fin m → ℝ) (ρ : Fin (r + 1) → ReflectorRound m)
    (σ : Fin (r + 1) → Fin n → ApplyRound m) (j : Fin n) :
    (fun i ↦ mpSeqApplyMat A x ρ σ i j) =
      mpApplyReflector (mpHouseholderBeta (x (Fin.last r)) (ρ (Fin.last r)))
        (mpHouseholderVec (x (Fin.last r)) (ρ (Fin.last r)))
        (fun i ↦ mpSeqApplyMat A (Fin.init x) (Fin.init ρ) (Fin.init σ) i j)
        (σ (Fin.last r) j) := by
  rw [mpSeqApplyMat_col, mpSeqApplyVec_succ]; rfl

/-- Exact-arithmetic recovery for `mpSeqApplyMat`: with zero rounding perturbations,
`mpSeqApplyMat A x 0 0 = seqExactQTranspose x * A`. -/
theorem mpSeqApplyMat_zero_round {m n r : ℕ} [NeZero m] (A : Matrix (Fin m) (Fin n) ℝ)
    (x : Fin r → Fin m → ℝ) :
    mpSeqApplyMat A x (fun _ ↦ ReflectorRound.zero m) (fun _ _ ↦ ApplyRound.zero m) =
      seqExactQTranspose x * A := by
  ext i j
  rw [mpSeqApplyMat_apply, mpSeqApplyVec_zero_round, mulVec, Matrix.mul_apply, dotProduct]

end SequentialApplication

/-! ### 3. Lower-right block embeddings and norm preservation -/

section BlockEmbeddings

private lemma sum_fin_eq_sum_lowerTail {m : ℕ} (k : ℕ) (f : Fin m → ℝ)
    (hf : ∀ i : Fin m, i.1 < k → f i = 0) :
    ∑ i : Fin m, f i = ∑ i : Fin (m - k), f ⟨k + i.1, by omega⟩ := by
  have hfilt : ∑ i : Fin m, f i =
      ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ k ≤ i.1), f i := by
    symm
    refine Finset.sum_filter_of_ne fun i _ hne ↦ ?_
    exact not_lt.mp fun hlt ↦ hne (hf i hlt)
  rw [hfilt]
  symm
  refine Finset.sum_bij (fun (i : Fin (m - k)) _ ↦ (⟨k + i.1, by omega⟩ : Fin m))
    (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_add_right k i.1⟩)
    (fun a _ b _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
    (fun b hb ↦ ⟨⟨b.1 - k, by have := (Finset.mem_filter.mp hb).2; omega⟩,
      Finset.mem_univ _, Fin.ext (by have := (Finset.mem_filter.mp hb).2; dsimp; omega)⟩)
    (fun _ _ ↦ rfl)

/-- Lower tail subvector of `v : Fin m → ℝ` starting at index `k`, of length `m - k`. -/
def lowerTail {m : ℕ} (k : ℕ) (v : Fin m → ℝ) : Fin (m - k) → ℝ :=
  fun i ↦ v ⟨k + i.1, by omega⟩

/-- Definitional expansion of `lowerTail`. -/
theorem lowerTail_def {m : ℕ} (k : ℕ) (v : Fin m → ℝ) :
    lowerTail k v = fun i ↦ v ⟨k + i.1, by omega⟩ := by rfl

/-- Entrywise evaluation of `lowerTail`. -/
@[simp, grind =] theorem lowerTail_apply {m : ℕ} (k : ℕ) (v : Fin m → ℝ) (i : Fin (m - k)) :
    lowerTail k v i = v ⟨k + i.1, by omega⟩ := by rfl

/-- Lower tail of the zero vector is zero. -/
@[simp] theorem lowerTail_zero {m : ℕ} (k : ℕ) : lowerTail k (0 : Fin m → ℝ) = 0 := by rfl

/-- Euclidean norm of a lower tail never exceeds the Euclidean norm of the full vector. -/
theorem norm_toLp_lowerTail_le {m : ℕ} (k : ℕ) (v : Fin m → ℝ) :
    ‖WithLp.toLp 2 (lowerTail k v)‖ ≤ ‖WithLp.toLp 2 v‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  have htail : ∑ i : Fin (m - k), ‖lowerTail k v i‖ ^ 2 =
      ∑ i : Fin m, if k ≤ i.1 then ‖v i‖ ^ 2 else 0 := by
    symm
    rw [sum_fin_eq_sum_lowerTail (m := m) k _ (fun i hi ↦ by simp [not_le.mpr hi])]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [lowerTail_apply]
  simpa only [WithLp.ofLp_toLp] using
    htail.le.trans (Finset.sum_le_sum fun i _ ↦ by
      split_ifs
      · exact le_rfl
      · exact sq_nonneg _)

/-- Block-diagonal embedding `I_k ⊕ M` of `M : Matrix (Fin (m - k)) (Fin (m - k)) ℝ` into
`Matrix (Fin m) (Fin m) ℝ`. -/
def embedLowerBlock {m : ℕ} (k : ℕ) (M : Matrix (Fin (m - k)) (Fin (m - k)) ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j ↦
    if hi : k ≤ i.1 then
      if hj : k ≤ j.1 then M ⟨i.1 - k, by omega⟩ ⟨j.1 - k, by omega⟩ else 0
    else
      if i = j then 1 else 0

/-- Definitional expansion of `embedLowerBlock`. -/
theorem embedLowerBlock_def {m : ℕ} (k : ℕ) (M : Matrix (Fin (m - k)) (Fin (m - k)) ℝ) :
    embedLowerBlock k M = Matrix.of fun i j ↦
      if hi : k ≤ i.1 then
        if hj : k ≤ j.1 then M ⟨i.1 - k, by omega⟩ ⟨j.1 - k, by omega⟩ else 0
      else
        if i = j then 1 else 0 := by rfl

/-- Entry of `embedLowerBlock k M` when `i.1 < k`. -/
theorem embedLowerBlock_apply_lt {m : ℕ} (k : ℕ) (M : Matrix (Fin (m - k)) (Fin (m - k)) ℝ)
    {i : Fin m} (hi : i.1 < k) (j : Fin m) :
    embedLowerBlock k M i j = if i = j then 1 else 0 := by
  simp [embedLowerBlock_def, not_le.mpr hi]

/-- Entry of `embedLowerBlock k M` in the lower-right block (`k ≤ i.1` and `k ≤ j.1`). -/
theorem embedLowerBlock_apply_ge_ge {m : ℕ} (k : ℕ) (M : Matrix (Fin (m - k)) (Fin (m - k)) ℝ)
    {i j : Fin m} (hi : k ≤ i.1) (hj : k ≤ j.1) :
    embedLowerBlock k M i j = M ⟨i.1 - k, by omega⟩ ⟨j.1 - k, by omega⟩ := by
  simp [embedLowerBlock_def, hi, hj]

/-- Entry of `embedLowerBlock k M` in the lower-left off-diagonal block (`k ≤ i.1`, `j.1 < k`). -/
theorem embedLowerBlock_apply_ge_lt {m : ℕ} (k : ℕ) (M : Matrix (Fin (m - k)) (Fin (m - k)) ℝ)
    {i j : Fin m} (hi : k ≤ i.1) (hj : j.1 < k) :
    embedLowerBlock k M i j = 0 := by
  simp [embedLowerBlock_def, hi, not_le.mpr hj]

/-- Entry of `embedLowerBlock k M` in the upper-right off-diagonal block (`i.1 < k`, `k ≤ j.1`). -/
theorem embedLowerBlock_apply_lt_ge {m : ℕ} (k : ℕ) (M : Matrix (Fin (m - k)) (Fin (m - k)) ℝ)
    {i j : Fin m} (hi : i.1 < k) (hj : k ≤ j.1) :
    embedLowerBlock k M i j = 0 := by
  have hne : i ≠ j := fun h ↦ by subst h; omega
  simp [embedLowerBlock_apply_lt k M hi j, hne]

/-- `embedLowerBlock k` preserves the identity matrix. -/
@[simp] theorem embedLowerBlock_one {m : ℕ} (k : ℕ) :
    embedLowerBlock k (1 : Matrix (Fin (m - k)) (Fin (m - k)) ℝ) = 1 := by
  ext i j
  by_cases hi : k ≤ i.1
  · by_cases hj : k ≤ j.1
    · rw [embedLowerBlock_apply_ge_ge k 1 hi hj, Matrix.one_apply, Matrix.one_apply]
      by_cases hij : i = j
      · subst hij; simp
      · have hne : (⟨i.1 - k, by omega⟩ : Fin (m - k)) ≠ ⟨j.1 - k, by omega⟩ := by
          intro h; apply hij; apply Fin.ext
          have := congrArg Fin.val h; dsimp at this; omega
        simp [hij, hne]
    · have hne : i ≠ j := fun h ↦ by subst h; exact hj hi
      rw [embedLowerBlock_apply_ge_lt k 1 hi (not_le.mp hj), Matrix.one_apply_ne hne]
  · rw [embedLowerBlock_apply_lt k 1 (not_le.mp hi) j, Matrix.one_apply]

/-- `embedLowerBlock k` commutes with transpose. -/
@[simp] theorem embedLowerBlock_transpose {m : ℕ} (k : ℕ)
    (M : Matrix (Fin (m - k)) (Fin (m - k)) ℝ) :
    (embedLowerBlock k M)ᵀ = embedLowerBlock k Mᵀ := by
  ext i j
  rw [transpose_apply]
  by_cases hi : k ≤ i.1 <;> by_cases hj : k ≤ j.1
  · rw [embedLowerBlock_apply_ge_ge k M hj hi, embedLowerBlock_apply_ge_ge k Mᵀ hi hj,
      transpose_apply]
  · rw [embedLowerBlock_apply_lt_ge k M (not_le.mp hj) hi,
      embedLowerBlock_apply_ge_lt k Mᵀ hi (not_le.mp hj)]
  · rw [embedLowerBlock_apply_ge_lt k M hj (not_le.mp hi),
      embedLowerBlock_apply_lt_ge k Mᵀ (not_le.mp hi) hj]
  · rw [embedLowerBlock_apply_lt k M (not_le.mp hj) i,
      embedLowerBlock_apply_lt k Mᵀ (not_le.mp hi) j]
    simp [eq_comm]

/-- `embedLowerBlock k` preserves matrix multiplication. -/
theorem embedLowerBlock_mul {m : ℕ} (k : ℕ)
    (A B : Matrix (Fin (m - k)) (Fin (m - k)) ℝ) :
    embedLowerBlock k (A * B) = embedLowerBlock k A * embedLowerBlock k B := by
  ext i j
  rw [Matrix.mul_apply]
  by_cases hi : k ≤ i.1
  · rw [sum_fin_eq_sum_lowerTail k _ (fun l hl ↦ by
      rw [embedLowerBlock_apply_ge_lt k A hi hl, zero_mul])]
    by_cases hj : k ≤ j.1
    · rw [embedLowerBlock_apply_ge_ge k (A * B) hi hj, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [embedLowerBlock_apply_ge_ge k A hi (Nat.le_add_right k l.1),
        embedLowerBlock_apply_ge_ge k B (Nat.le_add_right k l.1) hj]
      have hl : (⟨k + l.1 - k, by omega⟩ : Fin (m - k)) = l := Fin.ext (by simp)
      rw [hl]
    · rw [embedLowerBlock_apply_ge_lt k (A * B) hi (not_le.mp hj)]
      refine (Finset.sum_eq_zero fun l _ ↦ ?_).symm
      rw [embedLowerBlock_apply_ge_lt k B (Nat.le_add_right k l.1) (not_le.mp hj), mul_zero]
  · have hi_lt : i.1 < k := not_le.mp hi
    rw [embedLowerBlock_apply_lt k (A * B) hi_lt j]
    rw [Finset.sum_eq_single i]
    · rw [embedLowerBlock_apply_lt k A hi_lt i, embedLowerBlock_apply_lt k B hi_lt j]
      simp
    · intro l _ hli
      simp [embedLowerBlock_apply_lt k A hi_lt l, hli.symm]
    · intro hi_mem; exact absurd (Finset.mem_univ i) hi_mem

/-- `embedLowerBlock k` preserves orthogonality (`Matrix.unitaryGroup`). -/
theorem embedLowerBlock_mem_unitaryGroup {m : ℕ} (k : ℕ)
    {M : Matrix (Fin (m - k)) (Fin (m - k)) ℝ} (hM : M ∈ Matrix.unitaryGroup (Fin (m - k)) ℝ) :
    embedLowerBlock k M ∈ Matrix.unitaryGroup (Fin m) ℝ := by
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial,
    embedLowerBlock_transpose, ← embedLowerBlock_mul]
  have hMtM : Mᵀ * M = 1 := by
    simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      mem_unitaryGroup_iff'.mp hM
  rw [hMtM, embedLowerBlock_one]

/-- `embedLowerBlock k M` fixes coordinates `i.1 < k` of any vector `v`. -/
theorem embedLowerBlock_mulVec_of_lt {m : ℕ} (k : ℕ)
    (M : Matrix (Fin (m - k)) (Fin (m - k)) ℝ) (v : Fin m → ℝ) {i : Fin m} (hi : i.1 < k) :
    (embedLowerBlock k M *ᵥ v) i = v i := by
  rw [mulVec, dotProduct, Finset.sum_eq_single i]
  · simp [embedLowerBlock_apply_lt k M hi i]
  · intro j _ hji; simp [embedLowerBlock_apply_lt k M hi j, hji.symm]
  · intro h; exact absurd (Finset.mem_univ i) h

/-- On the lower tail (`k ≤ i.1`), `embedLowerBlock k M` acts by `M *ᵥ lowerTail k v`. -/
theorem lowerTail_embedLowerBlock_mulVec {m : ℕ} (k : ℕ)
    (M : Matrix (Fin (m - k)) (Fin (m - k)) ℝ) (v : Fin m → ℝ) :
    lowerTail k (embedLowerBlock k M *ᵥ v) = M *ᵥ lowerTail k v := by
  ext i
  rw [lowerTail_apply, mulVec, dotProduct, mulVec, dotProduct]
  rw [sum_fin_eq_sum_lowerTail k _ (fun l hl ↦ by
    rw [embedLowerBlock_apply_ge_lt k M (Nat.le_add_right k i.1) hl, zero_mul])]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [embedLowerBlock_apply_ge_ge k M (Nat.le_add_right k i.1) (Nat.le_add_right k j.1),
    lowerTail_apply]
  have hi' : (⟨k + i.1 - k, by omega⟩ : Fin (m - k)) = i := Fin.ext (by simp)
  have hj' : (⟨k + j.1 - k, by omega⟩ : Fin (m - k)) = j := Fin.ext (by simp)
  rw [hi', hj']

/-- Entrywise lower-tail action of `embedLowerBlock k M` for `k ≤ i.1`. -/
theorem embedLowerBlock_mulVec_of_ge {m : ℕ} (k : ℕ)
    (M : Matrix (Fin (m - k)) (Fin (m - k)) ℝ) (v : Fin m → ℝ) {i : Fin m} (hi : k ≤ i.1) :
    (embedLowerBlock k M *ᵥ v) i = (M *ᵥ lowerTail k v) ⟨i.1 - k, by omega⟩ := by
  have h := congrFun (lowerTail_embedLowerBlock_mulVec k M v) ⟨i.1 - k, by omega⟩
  rw [lowerTail_apply] at h
  have hi_eq : (⟨k + (i.1 - k), by omega⟩ : Fin m) = i := Fin.ext (by dsimp; omega)
  rwa [hi_eq] at h

/-- If `v` vanishes on all coordinates `i.1 ≥ k`, then `embedLowerBlock k M *ᵥ v = v`. -/
theorem embedLowerBlock_mulVec_eq_self_of_vanish {m : ℕ} (k : ℕ)
    (M : Matrix (Fin (m - k)) (Fin (m - k)) ℝ) {v : Fin m → ℝ}
    (hv : ∀ i : Fin m, k ≤ i.1 → v i = 0) :
    embedLowerBlock k M *ᵥ v = v := by
  ext i
  by_cases hi : k ≤ i.1
  · have htail : lowerTail k v = 0 := funext fun j ↦ hv ⟨k + j.1, by omega⟩ (Nat.le_add_right k j.1)
    rw [embedLowerBlock_mulVec_of_ge k M v hi, htail, mulVec_zero, Pi.zero_apply, hv i hi]
  · exact embedLowerBlock_mulVec_of_lt k M v (not_le.mp hi)

/-- Zero-padded lower-right block embedding `0_k ⊕ M` of
`M : Matrix (Fin (m - k)) (Fin (m - k)) ℝ` into `Matrix (Fin m) (Fin m) ℝ`. -/
def embedLowerZeroBlock {m : ℕ} (k : ℕ) (M : Matrix (Fin (m - k)) (Fin (m - k)) ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j ↦
    if hi : k ≤ i.1 then
      if hj : k ≤ j.1 then M ⟨i.1 - k, by omega⟩ ⟨j.1 - k, by omega⟩ else 0
    else 0

/-- Definitional expansion of `embedLowerZeroBlock`. -/
theorem embedLowerZeroBlock_def {m : ℕ} (k : ℕ) (M : Matrix (Fin (m - k)) (Fin (m - k)) ℝ) :
    embedLowerZeroBlock k M = Matrix.of fun i j ↦
      if hi : k ≤ i.1 then
        if hj : k ≤ j.1 then M ⟨i.1 - k, by omega⟩ ⟨j.1 - k, by omega⟩ else 0
      else 0 := by rfl

/-- `embedLowerZeroBlock k M` vanishes on rows `i.1 < k`. -/
theorem embedLowerZeroBlock_apply_lt_left {m : ℕ} (k : ℕ)
    (M : Matrix (Fin (m - k)) (Fin (m - k)) ℝ) {i : Fin m} (hi : i.1 < k) (j : Fin m) :
    embedLowerZeroBlock k M i j = 0 := by
  simp [embedLowerZeroBlock_def, not_le.mpr hi]

/-- `embedLowerZeroBlock k M` vanishes on columns `j.1 < k`. -/
theorem embedLowerZeroBlock_apply_lt_right {m : ℕ} (k : ℕ)
    (M : Matrix (Fin (m - k)) (Fin (m - k)) ℝ) (i : Fin m) {j : Fin m} (hj : j.1 < k) :
    embedLowerZeroBlock k M i j = 0 := by
  by_cases hi : k ≤ i.1 <;> simp [embedLowerZeroBlock_def, hi, not_le.mpr hj]

/-- Entry of `embedLowerZeroBlock k M` in the lower-right block (`k ≤ i.1` and `k ≤ j.1`). -/
theorem embedLowerZeroBlock_apply_ge_ge {m : ℕ} (k : ℕ)
    (M : Matrix (Fin (m - k)) (Fin (m - k)) ℝ) {i j : Fin m} (hi : k ≤ i.1) (hj : k ≤ j.1) :
    embedLowerZeroBlock k M i j = M ⟨i.1 - k, by omega⟩ ⟨j.1 - k, by omega⟩ := by
  simp [embedLowerZeroBlock_def, hi, hj]

/-- `embedLowerZeroBlock k 0 = 0`. -/
@[simp] theorem embedLowerZeroBlock_zero {m : ℕ} (k : ℕ) :
    embedLowerZeroBlock k (0 : Matrix (Fin (m - k)) (Fin (m - k)) ℝ) = 0 := by
  ext i j; by_cases hi : k ≤ i.1 <;> by_cases hj : k ≤ j.1 <;>
    simp [embedLowerZeroBlock_def]

/-- Additive perturbation splitting: `I_k ⊕ (M + ΔM) = (I_k ⊕ M) + (0_k ⊕ ΔM)`. -/
theorem embedLowerBlock_add {m : ℕ} (k : ℕ) (M ΔM : Matrix (Fin (m - k)) (Fin (m - k)) ℝ) :
    embedLowerBlock k (M + ΔM) = embedLowerBlock k M + embedLowerZeroBlock k ΔM := by
  ext i j
  by_cases hi : k ≤ i.1 <;> by_cases hj : k ≤ j.1
  · simp [embedLowerBlock_apply_ge_ge, embedLowerZeroBlock_apply_ge_ge, hi, hj]
  · simp [embedLowerBlock_apply_ge_lt, embedLowerZeroBlock_apply_lt_right, hi, not_le.mp hj]
  · simp [embedLowerBlock_apply_lt_ge, embedLowerZeroBlock_apply_lt_left, not_le.mp hi, hj]
  · simp [embedLowerBlock_apply_lt, embedLowerZeroBlock_apply_lt_left, not_le.mp hi]

/-- Difference of two lower-block embeddings is a zero-padded lower-block embedding:
`(I_k ⊕ M) - (I_k ⊕ N) = 0_k ⊕ (M - N)`. -/
theorem embedLowerBlock_sub {m : ℕ} (k : ℕ) (M N : Matrix (Fin (m - k)) (Fin (m - k)) ℝ) :
    embedLowerBlock k M - embedLowerBlock k N = embedLowerZeroBlock k (M - N) := by
  ext i j
  by_cases hi : k ≤ i.1 <;> by_cases hj : k ≤ j.1
  · simp [embedLowerBlock_apply_ge_ge, embedLowerZeroBlock_apply_ge_ge, hi, hj]
  · simp [embedLowerBlock_apply_ge_lt, embedLowerZeroBlock_apply_lt_right, hi, not_le.mp hj]
  · simp [embedLowerBlock_apply_lt_ge, embedLowerZeroBlock_apply_lt_left, not_le.mp hi, hj]
  · simp [embedLowerBlock_apply_lt, embedLowerZeroBlock_apply_lt_left, not_le.mp hi]

/-- `embedLowerZeroBlock k ΔM *ᵥ v` vanishes on rows `i.1 < k`. -/
theorem embedLowerZeroBlock_mulVec_of_lt {m : ℕ} (k : ℕ)
    (ΔM : Matrix (Fin (m - k)) (Fin (m - k)) ℝ) (v : Fin m → ℝ) {i : Fin m} (hi : i.1 < k) :
    (embedLowerZeroBlock k ΔM *ᵥ v) i = 0 := by
  rw [mulVec, dotProduct]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [embedLowerZeroBlock_apply_lt_left k ΔM hi j, zero_mul]

/-- On the lower tail (`k ≤ i.1`), `embedLowerZeroBlock k ΔM` acts by `ΔM *ᵥ lowerTail k v`. -/
theorem lowerTail_embedLowerZeroBlock_mulVec {m : ℕ} (k : ℕ)
    (ΔM : Matrix (Fin (m - k)) (Fin (m - k)) ℝ) (v : Fin m → ℝ) :
    lowerTail k (embedLowerZeroBlock k ΔM *ᵥ v) = ΔM *ᵥ lowerTail k v := by
  ext i
  rw [lowerTail_apply, mulVec, dotProduct, mulVec, dotProduct]
  rw [sum_fin_eq_sum_lowerTail k _ (fun l hl ↦ by
    rw [embedLowerZeroBlock_apply_lt_right k ΔM _ hl, zero_mul])]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [embedLowerZeroBlock_apply_ge_ge k ΔM (Nat.le_add_right k i.1) (Nat.le_add_right k j.1),
    lowerTail_apply]
  have hi' : (⟨k + i.1 - k, by omega⟩ : Fin (m - k)) = i := Fin.ext (by simp)
  have hj' : (⟨k + j.1 - k, by omega⟩ : Fin (m - k)) = j := Fin.ext (by simp)
  rw [hi', hj']

open scoped Matrix.Norms.Frobenius in
/-- Exact Frobenius norm preservation of the zero-padded lower-block embedding:
`‖embedLowerZeroBlock k ΔM‖ = ‖ΔM‖`. -/
theorem frobenius_norm_embedLowerZeroBlock {m : ℕ} (k : ℕ)
    (ΔM : Matrix (Fin (m - k)) (Fin (m - k)) ℝ) :
    ‖embedLowerZeroBlock k ΔM‖ = ‖ΔM‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  have hsq : ∀ {p : ℕ} (B : Matrix (Fin p) (Fin p) ℝ),
      ‖B‖ ^ 2 = ∑ i : Fin p, ∑ j : Fin p, B i j ^ 2 := fun B ↦ by
    rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]
  rw [hsq, hsq]
  rw [sum_fin_eq_sum_lowerTail k _ (fun i hi ↦ Finset.sum_eq_zero fun j _ ↦ by
    rw [embedLowerZeroBlock_apply_lt_left k ΔM hi j, zero_pow two_ne_zero])]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [sum_fin_eq_sum_lowerTail k _ (fun j hj ↦ by
    rw [embedLowerZeroBlock_apply_lt_right k ΔM _ hj, zero_pow two_ne_zero])]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [embedLowerZeroBlock_apply_ge_ge k ΔM (Nat.le_add_right k i.1) (Nat.le_add_right k j.1)]
  have hi' : (⟨k + i.1 - k, by omega⟩ : Fin (m - k)) = i := Fin.ext (by simp)
  have hj' : (⟨k + j.1 - k, by omega⟩ : Fin (m - k)) = j := Fin.ext (by simp)
  rw [hi', hj']

open scoped Matrix.Norms.Frobenius in
/-- Euclidean operator norm of `embedLowerZeroBlock k ΔM` is bounded by the Frobenius norm of
`ΔM`: `‖Matrix.toEuclideanCLM (embedLowerZeroBlock k ΔM)‖ ≤ ‖ΔM‖`. -/
theorem opNorm_toEuclideanCLM_embedLowerZeroBlock_le_frobenius {m : ℕ} (k : ℕ)
    (ΔM : Matrix (Fin (m - k)) (Fin (m - k)) ℝ) :
    ‖Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) (embedLowerZeroBlock k ΔM)‖ ≤ ‖ΔM‖ := by
  rw [← frobenius_norm_embedLowerZeroBlock k ΔM, Matrix.l2_opNorm_toEuclideanCLM]
  exact Matrix.l2_opNorm_le_frobeniusNorm (embedLowerZeroBlock k ΔM)

open scoped Matrix.Norms.L2Operator in
/-- Exact `ℓ²` operator norm preservation of the zero-padded lower-block embedding:
`‖embedLowerZeroBlock k ΔM‖ = ‖ΔM‖`. -/
theorem l2_opNorm_embedLowerZeroBlock {m : ℕ} (k : ℕ)
    (ΔM : Matrix (Fin (m - k)) (Fin (m - k)) ℝ) :
    ‖embedLowerZeroBlock k ΔM‖ = ‖ΔM‖ := by
  have hnorm_eq : ∀ v : Fin m → ℝ,
      ‖WithLp.toLp 2 (embedLowerZeroBlock k ΔM *ᵥ v)‖ =
        ‖WithLp.toLp 2 (ΔM *ᵥ lowerTail k v)‖ := fun v ↦ by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    dsimp only
    rw [sum_fin_eq_sum_lowerTail k _ (fun i hi ↦ by
      rw [embedLowerZeroBlock_mulVec_of_lt k ΔM v hi]; simp)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hlt := congrFun (lowerTail_embedLowerZeroBlock_mulVec k ΔM v) i
    rw [lowerTail_apply] at hlt
    rw [hlt]
  apply le_antisymm
  · rw [← Matrix.l2_opNorm_toEuclideanCLM]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg ΔM) fun x ↦ ?_
    change ‖WithLp.toLp 2 (embedLowerZeroBlock k ΔM *ᵥ x.ofLp)‖ ≤ ‖ΔM‖ * ‖x‖
    rw [hnorm_eq x.ofLp]
    calc ‖WithLp.toLp 2 (ΔM *ᵥ lowerTail k x.ofLp)‖
        ≤ ‖ΔM‖ * ‖WithLp.toLp 2 (lowerTail k x.ofLp)‖ :=
          ΔM.l2_opNorm_mulVec (WithLp.toLp 2 (lowerTail k x.ofLp))
      _ ≤ ‖ΔM‖ * ‖x‖ :=
          mul_le_mul_of_nonneg_left (norm_toLp_lowerTail_le k x.ofLp) (norm_nonneg ΔM)
  · rw [← Matrix.l2_opNorm_toEuclideanCLM]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (embedLowerZeroBlock k ΔM)) fun y ↦ ?_
    let xVec : Fin m → ℝ := fun i ↦ if hi : k ≤ i.1 then y.ofLp ⟨i.1 - k, by omega⟩ else 0
    have hxtail : lowerTail k xVec = y.ofLp := by
      ext i; simp only [lowerTail_apply, xVec, Nat.le_add_right, ↓reduceDIte]
      exact congrArg y.ofLp (Fin.ext (by simp))
    have hxnorm : ‖WithLp.toLp 2 xVec‖ = ‖y‖ := by
      refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      dsimp only
      rw [sum_fin_eq_sum_lowerTail k _ (fun i hi ↦ by simp [xVec, not_le.mpr hi])]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hx_i : xVec ⟨k + i.1, by omega⟩ = y.ofLp i := by
        simpa only [lowerTail_apply] using congrFun hxtail i
      rw [hx_i]
    change ‖WithLp.toLp 2 (ΔM *ᵥ y.ofLp)‖ ≤ ‖embedLowerZeroBlock k ΔM‖ * ‖y‖
    rw [← hxtail, ← hnorm_eq xVec, ← hxnorm]
    exact (embedLowerZeroBlock k ΔM).l2_opNorm_mulVec (WithLp.toLp 2 xVec)

/-- Embedded mixed-precision reflector application at offset `k < m`: leaves coordinates `< k`
unchanged, acts as the identity when the active subvector `x` is zero, and otherwise applies
`mpApplyReflector` to `lowerTail k b`. -/
noncomputable def mpApplyEmbeddedReflector {m : ℕ} (k : ℕ) (hkm : k < m)
    (x : Fin (m - k) → ℝ) (ρ : ReflectorRound (m - k)) (σ : ApplyRound (m - k))
    (b : Fin m → ℝ) : Fin m → ℝ :=
  have : NeZero (m - k) := ⟨by omega⟩
  if x = 0 then b
  else
    let y := mpApplyReflector (mpHouseholderBeta x ρ) (mpHouseholderVec x ρ) (lowerTail k b) σ
    fun i ↦ if hi : i.1 < k then b i else y ⟨i.1 - k, by omega⟩

/-- Definitional expansion of `mpApplyEmbeddedReflector`. -/
theorem mpApplyEmbeddedReflector_def {m : ℕ} (k : ℕ) (hkm : k < m)
    (x : Fin (m - k) → ℝ) (ρ : ReflectorRound (m - k)) (σ : ApplyRound (m - k))
    (b : Fin m → ℝ) :
    mpApplyEmbeddedReflector k hkm x ρ σ b =
      have : NeZero (m - k) := ⟨by omega⟩
      if x = 0 then b
      else
        let y := mpApplyReflector (mpHouseholderBeta x ρ) (mpHouseholderVec x ρ) (lowerTail k b) σ
        fun i ↦ if hi : i.1 < k then b i else y ⟨i.1 - k, by omega⟩ := by rfl

/-- `mpApplyEmbeddedReflector` always leaves coordinates `i.1 < k` unchanged. -/
theorem mpApplyEmbeddedReflector_apply_lt {m : ℕ} (k : ℕ) (hkm : k < m)
    (x : Fin (m - k) → ℝ) (ρ : ReflectorRound (m - k)) (σ : ApplyRound (m - k))
    (b : Fin m → ℝ) {i : Fin m} (hi : i.1 < k) :
    mpApplyEmbeddedReflector k hkm x ρ σ b i = b i := by
  rw [mpApplyEmbeddedReflector_def]
  by_cases hx : x = 0
  · simp [hx]
  · simp [hx, hi]

/-- When `x = 0`, `mpApplyEmbeddedReflector` is the identity map. -/
@[simp] theorem mpApplyEmbeddedReflector_of_eq_zero {m : ℕ} (k : ℕ) (hkm : k < m)
    (ρ : ReflectorRound (m - k)) (σ : ApplyRound (m - k)) (b : Fin m → ℝ) :
    mpApplyEmbeddedReflector k hkm 0 ρ σ b = b := by
  simp [mpApplyEmbeddedReflector_def]

/-- On the lower tail when `x ≠ 0`, `mpApplyEmbeddedReflector` equals `mpApplyReflector` on
`lowerTail k b`. -/
theorem lowerTail_mpApplyEmbeddedReflector_of_ne_zero {m : ℕ} (k : ℕ) (hkm : k < m)
    {x : Fin (m - k) → ℝ} (hx : x ≠ 0) (ρ : ReflectorRound (m - k)) (σ : ApplyRound (m - k))
    (b : Fin m → ℝ) :
    have : NeZero (m - k) := ⟨by omega⟩
    lowerTail k (mpApplyEmbeddedReflector k hkm x ρ σ b) =
      mpApplyReflector (mpHouseholderBeta x ρ) (mpHouseholderVec x ρ) (lowerTail k b) σ := by
  have : NeZero (m - k) := ⟨by omega⟩
  ext i
  rw [lowerTail_apply, mpApplyEmbeddedReflector_def]
  simp only [hx, ↓reduceIte]
  have hnotlt : ¬ k + i.1 < k := by omega
  simp only [hnotlt, ↓reduceDIte]
  exact congrArg (mpApplyReflector (mpHouseholderBeta x ρ) (mpHouseholderVec x ρ)
    (lowerTail k b) σ) (Fin.ext (by simp))

/-- Exact-arithmetic recovery for `mpApplyEmbeddedReflector`. -/
theorem mpApplyEmbeddedReflector_zero_round {m : ℕ} (k : ℕ) (hkm : k < m)
    (x : Fin (m - k) → ℝ) (b : Fin m → ℝ) :
    have : NeZero (m - k) := ⟨by omega⟩
    mpApplyEmbeddedReflector k hkm x (ReflectorRound.zero (m - k)) (ApplyRound.zero (m - k)) b =
      embedLowerBlock k (householderReflector 2 (householderUnitVec x)) *ᵥ b := by
  by_cases hx : x = 0
  · subst hx
    ext i
    have : NeZero (m - k) := ⟨by omega⟩
    rw [mpApplyEmbeddedReflector_of_eq_zero, householderReflector_unitVec_zero_vec,
      embedLowerBlock_one, one_mulVec]
  · ext i
    have : NeZero (m - k) := ⟨by omega⟩
    by_cases hi : i.1 < k
    · rw [mpApplyEmbeddedReflector_apply_lt k hkm x _ _ b hi,
        embedLowerBlock_mulVec_of_lt k _ b hi]
    · have hge : k ≤ i.1 := not_lt.mp hi
      have hi_eq : (⟨k + (i.1 - k), by omega⟩ : Fin m) = i := Fin.ext (by dsimp; omega)
      have hlt := congrFun (lowerTail_mpApplyEmbeddedReflector_of_ne_zero k hkm hx
        (ReflectorRound.zero (m - k)) (ApplyRound.zero (m - k)) b) ⟨i.1 - k, by omega⟩
      rw [lowerTail_apply, hi_eq, mpApplyReflector_zero_exact] at hlt
      rw [hlt, embedLowerBlock_mulVec_of_ge k _ b hge]

/-- Lifts a sub-dimension backward perturbation `ΔM` on `Fin (m - k)` to an embedded perturbation
`embedLowerZeroBlock k ΔM` on `Fin m` for `mpApplyEmbeddedReflector`. -/
theorem mpApplyEmbeddedReflector_eq_add_mulVec_of_sub {m : ℕ} (k : ℕ) (hkm : k < m)
    {x : Fin (m - k) → ℝ} (hx : x ≠ 0) (ρ : ReflectorRound (m - k)) (σ : ApplyRound (m - k))
    (b : Fin m → ℝ) (ΔM : Matrix (Fin (m - k)) (Fin (m - k)) ℝ)
    (hsub : have : NeZero (m - k) := ⟨by omega⟩
      mpApplyReflector (mpHouseholderBeta x ρ) (mpHouseholderVec x ρ) (lowerTail k b) σ =
        (householderReflector 2 (householderUnitVec x) + ΔM) *ᵥ lowerTail k b) :
    have : NeZero (m - k) := ⟨by omega⟩
    mpApplyEmbeddedReflector k hkm x ρ σ b =
      (embedLowerBlock k (householderReflector 2 (householderUnitVec x)) +
        embedLowerZeroBlock k ΔM) *ᵥ b := by
  ext i
  have : NeZero (m - k) := ⟨by omega⟩
  have hsub' : mpApplyReflector (mpHouseholderBeta x ρ) (mpHouseholderVec x ρ) (lowerTail k b) σ =
      (householderReflector 2 (householderUnitVec x) + ΔM) *ᵥ lowerTail k b := hsub
  have hadd := congrFun
    (congrArg (· *ᵥ b)
      (embedLowerBlock_add k (householderReflector 2 (householderUnitVec x)) ΔM)) i
  rw [← hadd]
  by_cases hi : i.1 < k
  · rw [mpApplyEmbeddedReflector_apply_lt k hkm x ρ σ b hi,
      embedLowerBlock_mulVec_of_lt k _ b hi]
  · have hge : k ≤ i.1 := not_lt.mp hi
    have hi_eq : (⟨k + (i.1 - k), by omega⟩ : Fin m) = i := Fin.ext (by dsimp; omega)
    have hlt := congrFun (lowerTail_mpApplyEmbeddedReflector_of_ne_zero k hkm hx ρ σ b)
      ⟨i.1 - k, by omega⟩
    rw [lowerTail_apply, hi_eq, hsub'] at hlt
    rw [hlt, embedLowerBlock_mulVec_of_ge k _ b hge]

end BlockEmbeddings

end Papers.arxiv_2610_38537
