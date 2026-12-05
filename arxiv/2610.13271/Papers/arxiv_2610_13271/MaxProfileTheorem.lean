module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenwen Zhang, Qi Liu, "On Surjective
   Max-Phase Isometries of Schatten p-Classes (0<p<1)", arXiv:2610.13271v1,
   https://arxiv.org/abs/2610.13271v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_13271.MaxPhaseSupport
public import Papers.arxiv_2610_13271.MaxProfileUniqueness
public import Papers.arxiv_2610_13271.MolnarTheorem

import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.EckartYoung

/-!
# Max-Profile Uniqueness Theorem and Single-Value Counterexample

This module formalizes Theorem 2.10 (`thm:max-profile`) and Remark 2.11 (`rem:why-profile`) of
Zhang and Liu in Lean with standard Lean axioms.

## Main declarations

* `matrixToSchatten`, `matrixToSchattenEquiv`, `schattenQuasiNorm_toEuclideanCLM_eq`, and
  `mem_Umin_toEuclideanCLM_iff`: the isometric isomorphism between `Matrix (Fin n) (Fin n) ℂ`
  equipped with `Matrix.schattenNorm p` and `SchattenClass p (EuclideanSpace ℂ (Fin n))`,
  together with the matrix characterization of rank-one partial isometries in `Umin`.
* `supportOrthogonal_mkRankOne_iff`, `leftSupport_eq_of_supportOrthogonal_mkRankOne_iff`, and
  `rightSupport_eq_of_supportOrthogonal_mkRankOne_iff`: equality of rank-one orthogonality loci
  forces equality of left and right support subspaces (`eq:same-supports`).
* `eq_or_eq_neg_of_maxPhaseKernel_rankOne_eq_hasFiniteRange`,
  `eq_or_eq_neg_of_maxPhaseKernel_rankOne_eq`, `eq_or_eq_neg_of_maxPhaseKernel_Umin_eq`, and
  `matrix_eq_or_eq_neg_of_maxPhase_rankOne_eq`: **Theorem 2.10** (`thm:max-profile`) in both
  general finite-rank Hilbert-space form and matrix form.
* `exists_noncollinear_unit_lp_two_maxPhase_eq_two`,
  `exists_noncollinear_unit_diag_matrix_maxPhase_eq_two`, and
  `exists_noncollinear_unit_schatten_maxPhase_eq_two`: **Remark 2.11** (`rem:why-profile`)
  showing that a single value of the max-phase kernel equal to `2` does not detect collinearity
  when $0 < p < 1$.

## Source correspondence

* Theorem 2.10 (`thm:max-profile`, `eq:profile-hyp`, `eq:same-supports`):
  `eq_or_eq_neg_of_maxPhaseKernel_rankOne_eq_hasFiniteRange`,
  `eq_or_eq_neg_of_maxPhaseKernel_rankOne_eq`, `eq_or_eq_neg_of_maxPhaseKernel_Umin_eq`,
  `matrix_eq_or_eq_neg_of_maxPhase_rankOne_eq`.
* Remark 2.11 (`rem:why-profile`):
  `exists_noncollinear_unit_lp_two_maxPhase_eq_two`,
  `exists_noncollinear_unit_diag_matrix_maxPhase_eq_two`,
  `exists_noncollinear_unit_schatten_maxPhase_eq_two`.
-/

public section

noncomputable section

open Filter Set Topology InnerProductSpace
open scoped BigOperators ENNReal NNReal InnerProduct InnerProductSpace Matrix
open scoped Matrix.Norms.L2Operator

namespace Papers.arxiv_2610_13271

/-! ### 1. Matrix to `SchattenClass` Bridge -/

section MatrixBridge

private lemma clm_hasFiniteRange_of_finiteDimensional {K : Type*}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]
    (T : K →L[ℂ] K) : (T : K →ₗ[ℂ] K).HasFiniteRange :=
  Module.Finite.iff_fg.mp (inferInstance : Module.Finite ℂ (LinearMap.range (T : K →ₗ[ℂ] K)))

/-- Embed a square complex matrix `A` into `SchattenClass p (EuclideanSpace ℂ (Fin n))`
for `p > 0`. -/
def matrixToSchatten {p : ℝ} (hp : 0 < p) {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    SchattenClass p (EuclideanSpace ℂ (Fin n)) :=
  ofHasFiniteRange hp (clm_hasFiniteRange_of_finiteDimensional (Matrix.toEuclideanCLM (𝕜 := ℂ) A))

/-- Definitional unfolding of `matrixToSchatten`. -/
theorem matrixToSchatten_def {p : ℝ} (hp : 0 < p) {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    matrixToSchatten hp A =
      ofHasFiniteRange hp
        (T := Matrix.toEuclideanCLM (𝕜 := ℂ) A) (Module.Finite.iff_fg.mp inferInstance) := by
  rw [matrixToSchatten]

@[simp, grind =]
theorem op_matrixToSchatten {p : ℝ} (hp : 0 < p) {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    (matrixToSchatten hp A).op = Matrix.toEuclideanCLM (𝕜 := ℂ) A := by
  rw [matrixToSchatten, op_ofHasFiniteRange]

@[simp]
theorem matrixToSchatten_zero {p : ℝ} (hp : 0 < p) {n : ℕ} :
    matrixToSchatten hp (0 : Matrix (Fin n) (Fin n) ℂ) = 0 :=
  SchattenClass.ext (by simp)

@[simp]
theorem matrixToSchatten_add {p : ℝ} (hp : 0 < p) {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) :
    matrixToSchatten hp (A + B) = matrixToSchatten hp A + matrixToSchatten hp B :=
  SchattenClass.ext (by simp)

@[simp]
theorem matrixToSchatten_sub {p : ℝ} (hp : 0 < p) {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) :
    matrixToSchatten hp (A - B) = matrixToSchatten hp A - matrixToSchatten hp B :=
  SchattenClass.ext (by simp)

@[simp]
theorem matrixToSchatten_neg {p : ℝ} (hp : 0 < p) {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    matrixToSchatten hp (-A) = -matrixToSchatten hp A :=
  SchattenClass.ext (by simp)

@[simp]
theorem matrixToSchatten_smul {p : ℝ} (hp : 0 < p) {n : ℕ} (c : ℂ)
    (A : Matrix (Fin n) (Fin n) ℂ) :
    matrixToSchatten hp (c • A) = c • matrixToSchatten hp A :=
  SchattenClass.ext (by simp)

@[simp]
theorem matrixToSchatten_real_smul {p : ℝ} (hp : 0 < p) {n : ℕ} (r : ℝ)
    (A : Matrix (Fin n) (Fin n) ℂ) :
    matrixToSchatten hp (r • A) = r • matrixToSchatten hp A :=
  SchattenClass.ext (by
    rw [op_matrixToSchatten, SchattenClass.op_real_smul, op_matrixToSchatten, ← Complex.coe_smul,
      map_smul, Complex.coe_smul])

/-- Linear equivalence
`Matrix (Fin n) (Fin n) ℂ ≃ₗ[ℂ] SchattenClass p (EuclideanSpace ℂ (Fin n))` for `p > 0`. -/
def matrixToSchattenEquiv {p : ℝ} {n : ℕ} (hp : 0 < p) :
    Matrix (Fin n) (Fin n) ℂ ≃ₗ[ℂ] SchattenClass p (EuclideanSpace ℂ (Fin n)) where
  toFun := matrixToSchatten hp
  map_add' := matrixToSchatten_add hp
  map_smul' := matrixToSchatten_smul hp
  invFun B := (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)).symm B.op
  left_inv A := by simp [op_matrixToSchatten]
  right_inv B := SchattenClass.ext (by simp [op_matrixToSchatten])

/-- Definitional expansion of `matrixToSchattenEquiv`. -/
theorem matrixToSchattenEquiv_def {p : ℝ} {n : ℕ} (hp : 0 < p)
    (A : Matrix (Fin n) (Fin n) ℂ) :
    matrixToSchattenEquiv hp A = matrixToSchatten hp A := by
  rw [matrixToSchattenEquiv]
  rfl

@[simp]
theorem matrixToSchattenEquiv_apply {p : ℝ} {n : ℕ} (hp : 0 < p)
    (A : Matrix (Fin n) (Fin n) ℂ) :
    matrixToSchattenEquiv hp A = matrixToSchatten hp A :=
  matrixToSchattenEquiv_def hp A

@[simp]
theorem matrixToSchattenEquiv_symm_apply {p : ℝ} {n : ℕ} (hp : 0 < p)
    (B : SchattenClass p (EuclideanSpace ℂ (Fin n))) :
    (matrixToSchattenEquiv hp).symm B =
      (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)).symm B.op := by
  rw [matrixToSchattenEquiv]
  rfl

/-- If `B : SchattenClass p H` has the same singular values as `Matrix.toEuclideanCLM A` and
vanishing singular values from `n` onward, its quasi-norm equals `Matrix.schattenNorm p A`. -/
private lemma schattenQuasiNorm_eq_schattenNorm_of_singularValue_eq
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {p : ℝ} (hp : 0 < p) {n : ℕ}
    {B : SchattenClass p H} (A : Matrix (Fin n) (Fin n) ℂ)
    (hsv : ∀ k : ℕ, B.op.singularValue k = (Matrix.toEuclideanCLM (𝕜 := ℂ) A).singularValue k) :
    schattenQuasiNorm B = Matrix.schattenNorm p A := by
  rw [schattenQuasiNorm_of_pos hp, Matrix.schattenNorm_def]
  congr 1
  have htsum :
      (∑' k : ℕ, (B.op.singularValue k : ℝ) ^ p) =
        ∑ k ∈ Finset.range n, (B.op.singularValue k : ℝ) ^ p := by
    refine tsum_eq_sum fun k hk ↦ ?_
    have hle : Module.rank ℂ (EuclideanSpace ℂ (Fin n)) ≤ k := by
      rw [← Module.finrank_eq_rank, finrank_euclideanSpace, Fintype.card_fin]
      exact_mod_cast not_lt.mp (Finset.mem_range.not.mp hk)
    rw [hsv k, (Matrix.toEuclideanCLM (𝕜 := ℂ) A).singularValue_eq_zero_of_rank_domain_le hle,
      NNReal.coe_zero, Real.zero_rpow hp.ne']
  rw [htsum, ← Fin.sum_univ_eq_sum_range]
  refine Fintype.sum_equiv (finCongr (Fintype.card_fin n).symm) _ _ fun i ↦ ?_
  rw [hsv i, ContinuousLinearMap.singularValue_eq_linearMap_singularValues,
    Matrix.coe_toEuclideanCLM_eq_toEuclideanLin]
  rfl

/-- For `p > 0`, any element of `SchattenClass p (EuclideanSpace ℂ (Fin n))` whose underlying
operator is `Matrix.toEuclideanCLM A` has quasi-norm `Matrix.schattenNorm p A`. -/
theorem schattenQuasiNorm_eq_schattenNorm_of_op_eq {p : ℝ} (hp : 0 < p) {n : ℕ}
    {B : SchattenClass p (EuclideanSpace ℂ (Fin n))} (A : Matrix (Fin n) (Fin n) ℂ)
    (hB : B.op = Matrix.toEuclideanCLM (𝕜 := ℂ) A) :
    schattenQuasiNorm B = Matrix.schattenNorm p A :=
  schattenQuasiNorm_eq_schattenNorm_of_singularValue_eq hp A fun k ↦ by rw [hB]

/-- Bridge between `schattenQuasiNorm` on `ofHasFiniteRange` and `Matrix.schattenNorm`. -/
theorem schattenQuasiNorm_toEuclideanCLM_eq {p : ℝ} (hp : 0 < p) {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ)
    (hfin : (((Matrix.toEuclideanCLM (𝕜 := ℂ) A :
      EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) :
      EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n)).HasFiniteRange) :=
      Module.Finite.iff_fg.mp inferInstance) :
    schattenQuasiNorm (ofHasFiniteRange hp hfin) = Matrix.schattenNorm p A :=
  schattenQuasiNorm_eq_schattenNorm_of_op_eq hp A (op_ofHasFiniteRange hp hfin)

@[simp]
theorem schattenQuasiNorm_matrixToSchatten {p : ℝ} (hp : 0 < p) {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) :
    schattenQuasiNorm (matrixToSchatten hp A) = Matrix.schattenNorm p A :=
  schattenQuasiNorm_eq_schattenNorm_of_op_eq hp A (op_matrixToSchatten hp A)

@[simp]
theorem maxPhaseKernel_matrixToSchatten {p : ℝ} (hp : 0 < p) {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) ℂ) :
    maxPhaseKernel p (matrixToSchatten hp A) (matrixToSchatten hp B) =
      max (Matrix.schattenNorm p (A + B)) (Matrix.schattenNorm p (A - B)) := by
  rw [maxPhaseKernel_def, ← matrixToSchatten_add hp, ← matrixToSchatten_sub hp,
    schattenQuasiNorm_matrixToSchatten, schattenQuasiNorm_matrixToSchatten]

private lemma toEuclideanCLM_vecMulVec_star {n : ℕ}
    (ξ η : EuclideanSpace ℂ (Fin n)) :
    Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.vecMulVec ξ.ofLp (star η.ofLp)) =
      rankOne ℂ ξ η := by
  ext x i
  rw [Matrix.toEuclideanCLM_apply_apply, rankOne_apply, PiLp.smul_apply, smul_eq_mul,
    PiLp.inner_apply]
  simp only [Matrix.vecMulVec_apply, Pi.star_apply, RCLike.inner_apply, Complex.star_def,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Characterization of `Matrix.toEuclideanCLM E ∈ Umin (EuclideanSpace ℂ (Fin n))` in pure
matrix terms: $E E^* E = E$ and $\mathrm{rank}(E) = 1$. -/
theorem mem_Umin_toEuclideanCLM_iff {n : ℕ} {E : Matrix (Fin n) (Fin n) ℂ} :
    (Matrix.toEuclideanCLM (𝕜 := ℂ) E :
      EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) ∈
        Umin (EuclideanSpace ℂ (Fin n)) ↔
      E * Eᴴ * E = E ∧ E.rank = 1 := by
  have hrank :
      Module.rank ℂ (LinearMap.range ((Matrix.toEuclideanCLM (𝕜 := ℂ) E :
        EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) :
        EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n))) = ↑E.rank :=
    Matrix.rank_coe_toEuclideanCLM E
  rw [Umin_def, Set.mem_ofPred_eq, ContinuousLinearMap.isPartialIsometry_iff,
    Matrix.adjoint_toEuclideanCLM, ← ContinuousLinearMap.mul_def, ← ContinuousLinearMap.mul_def,
    ← map_mul, ← map_mul, ← Matrix.mul_assoc,
    EquivLike.apply_eq_iff_eq (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)), hrank]
  exact and_congr Iff.rfl (by exact_mod_cast Iff.rfl)

/-- Characterization of `Matrix.toEuclideanCLM E ∈ Umin (EuclideanSpace ℂ (Fin n))` as rank-one
outer products of unit Euclidean vectors. -/
theorem mem_Umin_toEuclideanCLM_iff_exists_vecMulVec {n : ℕ}
    {E : Matrix (Fin n) (Fin n) ℂ} :
    (Matrix.toEuclideanCLM (𝕜 := ℂ) E :
      EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) ∈
        Umin (EuclideanSpace ℂ (Fin n)) ↔
      ∃ ξ η : EuclideanSpace ℂ (Fin n), ‖ξ‖ = 1 ∧ ‖η‖ = 1 ∧
        E = Matrix.vecMulVec ξ.ofLp (star η.ofLp) := by
  rw [mem_Umin_iff]
  constructor
  · rintro ⟨ξ, η, hξ, hη, he⟩
    refine ⟨ξ, η, hξ, hη, ?_⟩
    exact EquivLike.injective (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ))
      (he.trans (toEuclideanCLM_vecMulVec_star ξ η).symm)
  · rintro ⟨ξ, η, hξ, hη, rfl⟩
    exact ⟨ξ, η, hξ, hη, toEuclideanCLM_vecMulVec_star ξ η⟩

end MatrixBridge

/-! ### 2. Rank-One Orthogonality Locus and Equal Supports (`eq:same-supports`) -/

section RankOneSupportLocus

variable {p : ℝ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A rank-one operator $\xi \otimes \eta$ ($\xi \ne 0$, $\eta \ne 0$) is two-sided support
orthogonal to $A$ if and only if $\xi \in \ell(A)^\perp$ and $\eta \in r(A)^\perp$. -/
theorem supportOrthogonal_mkRankOne_iff (hp0 : 0 < p) (A : SchattenClass p H)
    {ξ η : H} (hξ : ξ ≠ 0) (hη : η ≠ 0) :
    SupportOrthogonal A (mkRankOne hp0 ξ η) ↔
      ξ ∈ (leftSupport A)ᗮ ∧ η ∈ (rightSupport A)ᗮ := by
  constructor
  · intro h
    obtain ⟨hl, hr⟩ := supportOrthogonal_iff_support_le_orthogonal.mp h
    have hξ_mem : ξ ∈ leftSupport (mkRankOne hp0 ξ η) := by
      have hinner : ⟪η, η⟫_ℂ ≠ 0 := inner_self_ne_zero.mpr hη
      have hmem : ⟪η, η⟫_ℂ • ξ ∈ leftSupport (mkRankOne hp0 ξ η) := by
        refine Submodule.le_topologicalClosure _ ⟨η, ?_⟩
        change (mkRankOne hp0 ξ η).op η = ⟪η, η⟫_ℂ • ξ
        rw [op_mkRankOne, rankOne_apply]
      simpa only [smul_smul, inv_mul_cancel₀ hinner, one_smul] using
        (leftSupport (mkRankOne hp0 ξ η)).smul_mem (⟪η, η⟫_ℂ)⁻¹ hmem
    have hη_mem : η ∈ rightSupport (mkRankOne hp0 ξ η) := by
      have hinner : ⟪ξ, ξ⟫_ℂ ≠ 0 := inner_self_ne_zero.mpr hξ
      have hmem : ⟪ξ, ξ⟫_ℂ • η ∈ rightSupport (mkRankOne hp0 ξ η) := by
        refine Submodule.le_topologicalClosure _ ⟨ξ, ?_⟩
        change ((mkRankOne hp0 ξ η).op†) ξ = ⟪ξ, ξ⟫_ℂ • η
        rw [op_mkRankOne, InnerProductSpace.adjoint_rankOne, rankOne_apply]
      simpa only [smul_smul, inv_mul_cancel₀ hinner, one_smul] using
        (rightSupport (mkRankOne hp0 ξ η)).smul_mem (⟪ξ, ξ⟫_ℂ)⁻¹ hmem
    exact ⟨hl hξ_mem, hr hη_mem⟩
  · rintro ⟨hξ_orth, hη_orth⟩
    rw [orthogonal_leftSupport] at hξ_orth
    rw [orthogonal_rightSupport] at hη_orth
    have hξ0 : (A.op†) ξ = 0 := hξ_orth
    have hη0 : A.op η = 0 := hη_orth
    rw [supportOrthogonal_iff]
    refine ⟨ContinuousLinearMap.ext fun x ↦ ?_, ContinuousLinearMap.ext fun x ↦ ?_⟩
    · simp only [ContinuousLinearMap.comp_apply, op_mkRankOne, rankOne_apply, map_smul,
        hξ0, smul_zero, zero_apply]
    · simp only [ContinuousLinearMap.comp_apply, op_mkRankOne, InnerProductSpace.adjoint_rankOne,
        rankOne_apply, map_smul, hη0, smul_zero, zero_apply]

private lemma finiteDimensional_leftSupport_and_rightSupport {A : SchattenClass p H}
    (hfin : (A.op : H →ₗ[ℂ] H).HasFiniteRange) :
    FiniteDimensional ℂ (leftSupport A) ∧ FiniteDimensional ℂ (rightSupport A) := by
  have hfd_ran : FiniteDimensional ℂ (LinearMap.range (A.op : H →ₗ[ℂ] H)) :=
    Module.Finite.iff_fg.mpr hfin
  have hl_eq : leftSupport A = LinearMap.range (A.op : H →ₗ[ℂ] H) :=
    (LinearMap.range (A.op : H →ₗ[ℂ]
      H)).isClosed_of_finiteDimensional.submodule_topologicalClosure_eq
  let φ : rightSupport A →ₗ[ℂ] LinearMap.range (A.op : H →ₗ[ℂ] H) :=
    { toFun := fun u ↦ ⟨A.op (u : H), ⟨(u : H), rfl⟩⟩
      map_add' := fun u v ↦ Subtype.ext (map_add A.op _ _)
      map_smul' := fun c u ↦ Subtype.ext (map_smul A.op _ _) }
  have hφ_inj : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro u hu
    rw [LinearMap.mem_ker, Subtype.ext_iff] at hu
    have hker : (u : H) ∈ (rightSupport A)ᗮ := by
      rw [orthogonal_rightSupport]
      exact hu
    have hinf : (u : H) ∈ rightSupport A ⊓ (rightSupport A)ᗮ := ⟨u.2, hker⟩
    rw [Submodule.inf_orthogonal_eq_bot, Submodule.mem_bot] at hinf
    exact Subtype.ext hinf
  exact ⟨hl_eq ▸ hfd_ran, Module.Finite.of_injective φ hφ_inj⟩

omit [CompleteSpace H] in
private lemma exists_unit_of_ne_bot {U : Submodule ℂ H} (hU : U ≠ ⊥) :
    ∃ v : H, ‖v‖ = 1 ∧ v ∈ U := by
  obtain ⟨w, hw_mem, hw_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hU
  refine ⟨(‖w‖⁻¹ : ℂ) • w, ?_, U.smul_mem _ hw_mem⟩
  rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg w),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw_ne)]

omit [CompleteSpace H] in
private lemma mem_orthogonal_iff_unit_smul_mem {U : Submodule ℂ H} {v : H} (hv : v ≠ 0) :
    v ∈ Uᗮ ↔ (‖v‖⁻¹ : ℂ) • v ∈ Uᗮ := by
  refine ⟨fun h ↦ Uᗮ.smul_mem _ h, fun h ↦ ?_⟩
  have hne : (‖v‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hv)
  simpa only [smul_smul, mul_inv_cancel₀ hne, one_smul] using
    Uᗮ.smul_mem (‖v‖ : ℂ) h

private lemma supports_eq_of_supportOrthogonal_mkRankOne_iff (hp0 : 0 < p)
    {A B : SchattenClass p H} (_hA : A ≠ 0) (_hB : B ≠ 0)
    (hfinA : (A.op : H →ₗ[ℂ] H).HasFiniteRange)
    (hiff : ∀ ξ η : H, ‖ξ‖ = 1 → ‖η‖ = 1 →
      (SupportOrthogonal A (mkRankOne hp0 ξ η) ↔ SupportOrthogonal B (mkRankOne hp0 ξ η))) :
    leftSupport A = leftSupport B ∧ rightSupport A = rightSupport B ∧
      (B.op : H →ₗ[ℂ] H).HasFiniteRange := by
  have ⟨hfd_lA, hfd_rA⟩ := finiteDimensional_leftSupport_and_rightSupport hfinA
  have hdim_A : Module.finrank ℂ (leftSupport A) = Module.finrank ℂ (rightSupport A) := by
    rw [finrank_leftSupport_eq_finrank_range hfinA, finrank_rightSupport_eq_finrank_range hfinA]
  by_cases hbotA : (leftSupport A)ᗮ = ⊥ ∨ (rightSupport A)ᗮ = ⊥
  · have htopA_one : leftSupport A = ⊤ ∨ rightSupport A = ⊤ :=
      hbotA.imp (fun h ↦ by rw [← (leftSupport A).orthogonal_orthogonal, h,
          Submodule.bot_orthogonal_eq_top])
        (fun h ↦ by rw [← (rightSupport A).orthogonal_orthogonal, h,
          Submodule.bot_orthogonal_eq_top])
    have hfd_H : FiniteDimensional ℂ H := by
      rcases htopA_one with ht | ht
      · exact Module.Finite.equiv (LinearEquiv.ofTop (leftSupport A) ht)
      · exact Module.Finite.equiv (LinearEquiv.ofTop (rightSupport A) ht)
    have htopA : leftSupport A = ⊤ ∧ rightSupport A = ⊤ := by
      rcases htopA_one with ht | ht
      · refine ⟨ht, Submodule.eq_top_of_finrank_eq ?_⟩
        rw [← hdim_A, ht, finrank_top]
      · refine ⟨Submodule.eq_top_of_finrank_eq ?_, ht⟩
        rw [hdim_A, ht, finrank_top]
    have hbotA_both : (leftSupport A)ᗮ = ⊥ ∧ (rightSupport A)ᗮ = ⊥ := by
      rw [htopA.1, htopA.2, Submodule.top_orthogonal_eq_bot]
      exact ⟨rfl, rfl⟩
    have hfinB : (B.op : H →ₗ[ℂ] H).HasFiniteRange :=
      clm_hasFiniteRange_of_finiteDimensional B.op
    have hbotB : (leftSupport B)ᗮ = ⊥ ∨ (rightSupport B)ᗮ = ⊥ := by
      by_contra! hneB
      obtain ⟨ξ, hξ, hξ_mem⟩ := exists_unit_of_ne_bot hneB.1
      obtain ⟨η, hη, hη_mem⟩ := exists_unit_of_ne_bot hneB.2
      have hξ_ne : ξ ≠ 0 := norm_ne_zero_iff.mp (hξ ▸ one_ne_zero)
      have hη_ne : η ≠ 0 := norm_ne_zero_iff.mp (hη ▸ one_ne_zero)
      have horthB : SupportOrthogonal B (mkRankOne hp0 ξ η) :=
        (supportOrthogonal_mkRankOne_iff hp0 B hξ_ne hη_ne).mpr ⟨hξ_mem, hη_mem⟩
      have horthA : SupportOrthogonal A (mkRankOne hp0 ξ η) :=
        (hiff ξ η hξ hη).mpr horthB
      have hξ_A := ((supportOrthogonal_mkRankOne_iff hp0 A hξ_ne hη_ne).mp horthA).1
      rw [hbotA_both.1, Submodule.mem_bot] at hξ_A
      exact hξ_ne hξ_A
    have htopB_one : leftSupport B = ⊤ ∨ rightSupport B = ⊤ :=
      hbotB.imp (fun h ↦ by rw [← (leftSupport B).orthogonal_orthogonal, h,
          Submodule.bot_orthogonal_eq_top])
        (fun h ↦ by rw [← (rightSupport B).orthogonal_orthogonal, h,
          Submodule.bot_orthogonal_eq_top])
    have hdim_B : Module.finrank ℂ (leftSupport B) = Module.finrank ℂ (rightSupport B) := by
      rw [finrank_leftSupport_eq_finrank_range hfinB, finrank_rightSupport_eq_finrank_range hfinB]
    have htopB : leftSupport B = ⊤ ∧ rightSupport B = ⊤ := by
      rcases htopB_one with ht | ht
      · refine ⟨ht, Submodule.eq_top_of_finrank_eq ?_⟩
        rw [← hdim_B, ht, finrank_top]
      · refine ⟨Submodule.eq_top_of_finrank_eq ?_, ht⟩
        rw [hdim_B, ht, finrank_top]
    exact ⟨htopA.1.trans htopB.1.symm, htopA.2.trans htopB.2.symm, hfinB⟩
  · push Not at hbotA
    obtain ⟨ξ₀, hξ₀, hξ₀_A⟩ := exists_unit_of_ne_bot hbotA.1
    obtain ⟨η₀, hη₀, hη₀_A⟩ := exists_unit_of_ne_bot hbotA.2
    have hξ₀_ne : ξ₀ ≠ 0 := norm_ne_zero_iff.mp (hξ₀ ▸ one_ne_zero)
    have hη₀_ne : η₀ ≠ 0 := norm_ne_zero_iff.mp (hη₀ ▸ one_ne_zero)
    have horthA₀ : SupportOrthogonal A (mkRankOne hp0 ξ₀ η₀) :=
      (supportOrthogonal_mkRankOne_iff hp0 A hξ₀_ne hη₀_ne).mpr ⟨hξ₀_A, hη₀_A⟩
    have horthB₀ := (supportOrthogonal_mkRankOne_iff hp0 B hξ₀_ne hη₀_ne).mp
      ((hiff ξ₀ η₀ hξ₀ hη₀).mp horthA₀)
    have hξ₀_B : ξ₀ ∈ (leftSupport B)ᗮ := horthB₀.1
    have hη₀_B : η₀ ∈ (rightSupport B)ᗮ := horthB₀.2
    have hl_orth : (leftSupport A)ᗮ = (leftSupport B)ᗮ := by
      ext ξ
      by_cases hξ : ξ = 0
      · subst hξ; simp
      · let ξ' : H := (‖ξ‖⁻¹ : ℂ) • ξ
        have hξ' : ‖ξ'‖ = 1 := by
          rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (norm_nonneg ξ), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hξ)]
        have hξ'_ne : ξ' ≠ 0 := norm_ne_zero_iff.mp (hξ' ▸ one_ne_zero)
        have h1 := hiff ξ' η₀ hξ' hη₀
        rw [supportOrthogonal_mkRankOne_iff hp0 A hξ'_ne hη₀_ne,
          supportOrthogonal_mkRankOne_iff hp0 B hξ'_ne hη₀_ne] at h1
        rw [mem_orthogonal_iff_unit_smul_mem hξ, mem_orthogonal_iff_unit_smul_mem hξ]
        exact ⟨fun hx ↦ (h1.mp ⟨hx, hη₀_A⟩).1, fun hx ↦ (h1.mpr ⟨hx, hη₀_B⟩).1⟩
    have hr_orth : (rightSupport A)ᗮ = (rightSupport B)ᗮ := by
      ext η
      by_cases hη : η = 0
      · subst hη; simp
      · let η' : H := (‖η‖⁻¹ : ℂ) • η
        have hη' : ‖η'‖ = 1 := by
          rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (norm_nonneg η), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hη)]
        have hη'_ne : η' ≠ 0 := norm_ne_zero_iff.mp (hη' ▸ one_ne_zero)
        have h1 := hiff ξ₀ η' hξ₀ hη'
        rw [supportOrthogonal_mkRankOne_iff hp0 A hξ₀_ne hη'_ne,
          supportOrthogonal_mkRankOne_iff hp0 B hξ₀_ne hη'_ne] at h1
        rw [mem_orthogonal_iff_unit_smul_mem hη, mem_orthogonal_iff_unit_smul_mem hη]
        exact ⟨fun hy ↦ (h1.mp ⟨hξ₀_A, hy⟩).2, fun hy ↦ (h1.mpr ⟨hξ₀_B, hy⟩).2⟩
    have hl_eq : leftSupport A = leftSupport B := by
      rw [← (leftSupport A).orthogonal_orthogonal, ← (leftSupport B).orthogonal_orthogonal,
        hl_orth]
    have hr_eq : rightSupport A = rightSupport B := by
      rw [← (rightSupport A).orthogonal_orthogonal, ← (rightSupport B).orthogonal_orthogonal,
        hr_orth]
    have hfd_ranB : FiniteDimensional ℂ (LinearMap.range (B.op : H →ₗ[ℂ] H)) := by
      have hle : LinearMap.range (B.op : H →ₗ[ℂ] H) ≤ leftSupport A :=
        hl_eq ▸ Submodule.le_topologicalClosure _
      exact Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)
    exact ⟨hl_eq, hr_eq, Module.Finite.iff_fg.mp hfd_ranB⟩

/-- **Equation (`eq:same-supports`)** (left support): if $A, B \ne 0$ have the same rank-one
support-orthogonality locus and $A$ has finite rank, then $\ell(A) = \ell(B)$. -/
theorem leftSupport_eq_of_supportOrthogonal_mkRankOne_iff (hp0 : 0 < p)
    {A B : SchattenClass p H} (hA : A ≠ 0) (hB : B ≠ 0)
    (hfinA : (A.op : H →ₗ[ℂ] H).HasFiniteRange)
    (hiff : ∀ ξ η : H, ‖ξ‖ = 1 → ‖η‖ = 1 →
      (SupportOrthogonal A (mkRankOne hp0 ξ η) ↔ SupportOrthogonal B (mkRankOne hp0 ξ η))) :
    leftSupport A = leftSupport B :=
  (supports_eq_of_supportOrthogonal_mkRankOne_iff hp0 hA hB hfinA hiff).1

/-- **Equation (`eq:same-supports`)** (right support): if $A, B \ne 0$ have the same rank-one
support-orthogonality locus and $A$ has finite rank, then $r(A) = r(B)$. -/
theorem rightSupport_eq_of_supportOrthogonal_mkRankOne_iff (hp0 : 0 < p)
    {A B : SchattenClass p H} (hA : A ≠ 0) (hB : B ≠ 0)
    (hfinA : (A.op : H →ₗ[ℂ] H).HasFiniteRange)
    (hiff : ∀ ξ η : H, ‖ξ‖ = 1 → ‖η‖ = 1 →
      (SupportOrthogonal A (mkRankOne hp0 ξ η) ↔ SupportOrthogonal B (mkRankOne hp0 ξ η))) :
    rightSupport A = rightSupport B :=
  (supports_eq_of_supportOrthogonal_mkRankOne_iff hp0 hA hB hfinA hiff).2.1

/-- If $A, B \ne 0$ have the same rank-one support-orthogonality locus and $A$ has finite rank,
then $B$ also has finite rank. -/
theorem hasFiniteRange_of_supportOrthogonal_mkRankOne_iff (hp0 : 0 < p)
    {A B : SchattenClass p H} (hA : A ≠ 0) (hB : B ≠ 0)
    (hfinA : (A.op : H →ₗ[ℂ] H).HasFiniteRange)
    (hiff : ∀ ξ η : H, ‖ξ‖ = 1 → ‖η‖ = 1 →
      (SupportOrthogonal A (mkRankOne hp0 ξ η) ↔ SupportOrthogonal B (mkRankOne hp0 ξ η))) :
    (B.op : H →ₗ[ℂ] H).HasFiniteRange :=
  (supports_eq_of_supportOrthogonal_mkRankOne_iff hp0 hA hB hfinA hiff).2.2

end RankOneSupportLocus

/-! ### 3. Corner Reduction and Max-Profile Uniqueness Theorem (Theorem 2.10) -/

section MaxProfileTheorem

private lemma corner_clm_hasFiniteRange {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {r : ℕ}
    (ιE ιF : EuclideanSpace ℂ (Fin r) →L[ℂ] H)
    (T₀ : EuclideanSpace ℂ (Fin r) →L[ℂ] EuclideanSpace ℂ (Fin r)) :
    ((ιF ∘L T₀ ∘L (ιE†) : H →L[ℂ] H) : H →ₗ[ℂ] H).HasFiniteRange := by
  have hfd : FiniteDimensional ℂ
      (LinearMap.range ((ιF ∘L T₀ ∘L (ιE†) : H →L[ℂ] H) : H →ₗ[ℂ] H)) := by
    have hle : LinearMap.range ((ιF ∘L T₀ ∘L (ιE†) : H →L[ℂ] H) : H →ₗ[ℂ] H) ≤
        LinearMap.range (ιF : EuclideanSpace ℂ (Fin r) →ₗ[ℂ] H) := by
      rintro _ ⟨x, rfl⟩
      exact ⟨(T₀ ∘L (ιE†)) x, rfl⟩
    exact Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)
  exact Module.Finite.iff_fg.mp hfd

private lemma exists_iso_embedding_of_finrank_eq
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (U : Submodule ℂ H) [FiniteDimensional ℂ U] {r : ℕ} (hr : Module.finrank ℂ U = r) :
    ∃ ι : EuclideanSpace ℂ (Fin r) →L[ℂ] H,
      Isometry ι ∧ ι† ∘L ι = 1 ∧ ι ∘L ι† = U.starProjection ∧
        ‖ι‖₊ ≤ 1 ∧ ‖ι†‖₊ ≤ 1 ∧ ∀ x : EuclideanSpace ℂ (Fin r), ι x ∈ U := by
  let b : OrthonormalBasis (Fin r) ℂ U := (stdOrthonormalBasis ℂ U).reindex (finCongr hr)
  let ι : EuclideanSpace ℂ (Fin r) →L[ℂ] H :=
    U.subtypeL.comp (b.repr.symm : EuclideanSpace ℂ (Fin r) →L[ℂ] U)
  have hnorm (x : EuclideanSpace ℂ (Fin r)) : ‖ι x‖ = ‖x‖ := by
    change ‖(b.repr.symm x : H)‖ = ‖x‖
    rw [Submodule.norm_coe, b.repr.symm.norm_map]
  have hiso : Isometry ι := (AddMonoidHomClass.isometry_iff_norm ι).mpr hnorm
  have hadj_comp : ι† ∘L ι = 1 :=
    (ContinuousLinearMap.isometry_iff_adjoint_comp_self ι).mp hiso
  have hnorm_le : ‖ι‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
    rw [one_mul, hnorm]
  have hadj_norm_le : ‖(ι†)‖ ≤ 1 := by
    rw [LinearIsometryEquiv.norm_map ContinuousLinearMap.adjoint ι]
    exact hnorm_le
  have hmem (x : EuclideanSpace ℂ (Fin r)) : ι x ∈ U := (b.repr.symm x).2
  have hproj : ι ∘L ι† = U.starProjection := by
    ext y
    rw [ContinuousLinearMap.comp_apply]
    refine (Submodule.eq_starProjection_of_mem_of_inner_eq_zero
      (hmem ((ι†) y)) fun w hw ↦ ?_).symm
    let z : EuclideanSpace ℂ (Fin r) := b.repr ⟨w, hw⟩
    have hw_eq : w = ι z := by
      change w = ((b.repr.symm (b.repr ⟨w, hw⟩) : U) : H)
      rw [b.repr.symm_apply_apply]
    rw [hw_eq, inner_sub_left]
    have h1 : ⟪ι ((ι†) y), ι z⟫_ℂ = ⟪y, ι z⟫_ℂ := by
      calc ⟪ι ((ι†) y), ι z⟫_ℂ
          = ⟪(ι†) y, (ι†) (ι z)⟫_ℂ :=
            (ContinuousLinearMap.adjoint_inner_right ι ((ι†) y) (ι z)).symm
        _ = ⟪(ι†) y, ((ι†) ∘L ι) z⟫_ℂ := rfl
        _ = ⟪(ι†) y, z⟫_ℂ := by rw [hadj_comp, one_apply_eq_self]
        _ = ⟪y, ι z⟫_ℂ := ContinuousLinearMap.adjoint_inner_left ι z y
    rw [h1, sub_self]
  exact ⟨ι, hiso, hadj_comp, hproj, by exact_mod_cast hnorm_le, by exact_mod_cast hadj_norm_le,
    hmem⟩

private lemma singularValue_corner_lift
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {r : ℕ} {ιE ιF : EuclideanSpace ℂ (Fin r) →L[ℂ] H}
    (hE : ιE† ∘L ιE = 1) (hF : ιF† ∘L ιF = 1)
    (hEn : ‖ιE‖₊ ≤ 1) (hFn : ‖ιF‖₊ ≤ 1)
    (hEan : ‖ιE†‖₊ ≤ 1) (hFan : ‖ιF†‖₊ ≤ 1)
    (T₀ : EuclideanSpace ℂ (Fin r) →L[ℂ] EuclideanSpace ℂ (Fin r)) (n : ℕ) :
    (ιF ∘L T₀ ∘L ιE†).singularValue n = T₀.singularValue n := by
  refine le_antisymm ?_ ?_
  · calc (ιF ∘L T₀ ∘L ιE†).singularValue n
        ≤ ‖ιF‖₊ * T₀.singularValue n * ‖ιE†‖₊ :=
          ContinuousLinearMap.singularValue_comp_comp_le ιF T₀ (ιE†) n
      _ ≤ 1 * T₀.singularValue n * 1 :=
          mul_le_mul' (mul_le_mul_of_nonneg_right hFn bot_le) hEan
      _ = T₀.singularValue n := by simp
  · have hback : ιF† ∘L (ιF ∘L T₀ ∘L ιE†) ∘L ιE = T₀ := by
      calc ιF† ∘L (ιF ∘L T₀ ∘L ιE†) ∘L ιE
          = (ιF† ∘L ιF) ∘L T₀ ∘L (ιE† ∘L ιE) := by simp only [ContinuousLinearMap.comp_assoc]
        _ = 1 ∘L T₀ ∘L 1 := by rw [hF, hE]
        _ = T₀ := by
          rw [ContinuousLinearMap.one_def, ContinuousLinearMap.comp_id, ContinuousLinearMap.id_comp]
    calc T₀.singularValue n
        = (ιF† ∘L (ιF ∘L T₀ ∘L ιE†) ∘L ιE).singularValue n := by rw [hback]
      _ ≤ ‖ιF†‖₊ * (ιF ∘L T₀ ∘L ιE†).singularValue n * ‖ιE‖₊ :=
          ContinuousLinearMap.singularValue_comp_comp_le (ιF†) (ιF ∘L T₀ ∘L (ιE†)) ιE n
      _ ≤ 1 * (ιF ∘L T₀ ∘L ιE†).singularValue n * 1 :=
          mul_le_mul' (mul_le_mul_of_nonneg_right hFan bot_le) hEn
      _ = (ιF ∘L T₀ ∘L ιE†).singularValue n := by simp

private lemma corner_lift_rankOne
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {r : ℕ} (ιE ιF : EuclideanSpace ℂ (Fin r) →L[ℂ] H)
    (ξ η : EuclideanSpace ℂ (Fin r)) :
    ιF ∘L Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.vecMulVec ξ.ofLp (star η.ofLp)) ∘L ιE† =
      rankOne ℂ (ιF ξ) (ιE η) := by
  rw [toEuclideanCLM_vecMulVec_star]
  ext x
  simp only [ContinuousLinearMap.comp_apply, rankOne_apply, map_smul,
    ContinuousLinearMap.adjoint_inner_right]

private lemma corner_compress_spec
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {p : ℝ} {E F : Submodule ℂ H} [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]
    {r : ℕ} {ιE ιF : EuclideanSpace ℂ (Fin r) →L[ℂ] H}
    (hE_iso : Isometry ιE)
    (hE_proj : ιE ∘L ιE† = E.starProjection) (hF_proj : ιF ∘L ιF† = F.starProjection)
    (hE_mem : ∀ x, ιE x ∈ E)
    (X : SchattenClass p H) (hXE : rightSupport X = E) (hXF : leftSupport X = F) :
    let M := (Matrix.toEuclideanCLM (n := Fin r) (𝕜 := ℂ)).symm (ιF† ∘L X.op ∘L ιE)
    X.op = ιF ∘L Matrix.toEuclideanCLM (𝕜 := ℂ) M ∘L ιE† ∧ IsUnit M := by
  intro M
  have hTM : Matrix.toEuclideanCLM (𝕜 := ℂ) M = ιF† ∘L X.op ∘L ιE :=
    StarAlgEquiv.apply_symm_apply (Matrix.toEuclideanCLM (n := Fin r) (𝕜 := ℂ)) _
  refine ⟨?_, ?_⟩
  · rw [hTM]
    ext x
    have hcomp : (ιF ∘L (ιF† ∘L X.op ∘L ιE) ∘L ιE†) x =
        F.starProjection (X.op (E.starProjection x)) := by
      have h1 : ιF ∘L (ιF† ∘L X.op ∘L ιE) ∘L ιE† =
          (ιF ∘L ιF†) ∘L X.op ∘L (ιE ∘L ιE†) := by
        simp only [ContinuousLinearMap.comp_assoc]
      rw [h1, hE_proj, hF_proj]
      rfl
    rw [hcomp]
    have hker_mem : x - E.starProjection x ∈ X.op.ker := by
      rw [← orthogonal_rightSupport, hXE]
      exact E.sub_starProjection_mem_orthogonal x
    have hker : X.op x = X.op (E.starProjection x) := by
      have hsub : (X.op : H →ₗ[ℂ] H) (x - E.starProjection x) = 0 := hker_mem
      simpa [map_sub, sub_eq_zero] using hsub
    rw [← hker]
    have hmemF : X.op x ∈ F := by
      rw [← hXF]
      exact Submodule.le_topologicalClosure _ ⟨x, rfl⟩
    exact (Submodule.starProjection_eq_self_iff.mpr hmemF).symm
  · have hinj : Function.Injective (ιF† ∘L X.op ∘L ιE) := by
      rw [injective_iff_map_eq_zero]
      intro v hv
      have hFv : (ιF ∘L ιF†) (X.op (ιE v)) = 0 := by
        change ιF ((ιF† ∘L X.op ∘L ιE) v) = 0
        rw [hv, map_zero]
      rw [hF_proj] at hFv
      have hmemF : X.op (ιE v) ∈ F := by
        rw [← hXF]
        exact Submodule.le_topologicalClosure _ ⟨ιE v, rfl⟩
      rw [Submodule.starProjection_eq_self_iff.mpr hmemF] at hFv
      have hker : ιE v ∈ Eᗮ := by
        rw [← hXE, orthogonal_rightSupport]
        exact hFv
      have hinf : ιE v ∈ E ⊓ Eᗮ := ⟨hE_mem v, hker⟩
      rw [Submodule.inf_orthogonal_eq_bot, Submodule.mem_bot] at hinf
      exact hE_iso.injective (hinf.trans (map_zero ιE).symm)
    have hker_bot : LinearMap.ker ((ιF† ∘L X.op ∘L ιE :
        EuclideanSpace ℂ (Fin r) →L[ℂ] EuclideanSpace ℂ (Fin r)) :
        EuclideanSpace ℂ (Fin r) →ₗ[ℂ] EuclideanSpace ℂ (Fin r)) = ⊥ :=
      LinearMap.ker_eq_bot.mpr hinj
    have hunit_clm : IsUnit (ιF† ∘L X.op ∘L ιE) :=
      ContinuousLinearMap.isUnit_iff_isUnit_toLinearMap.mpr
        ((LinearMap.isUnit_iff_ker_eq_bot _).mpr hker_bot)
    obtain ⟨u, hu⟩ := hunit_clm
    let uM : (Matrix (Fin r) (Fin r) ℂ)ˣ :=
      Units.map (Matrix.toEuclideanCLM (n := Fin r) (𝕜 := ℂ)).symm.toMonoidHom u
    have huM : (uM : Matrix (Fin r) (Fin r) ℂ) = M := by
      change (Matrix.toEuclideanCLM (n := Fin r) (𝕜 := ℂ)).symm (u : _ →L[ℂ] _) = M
      rw [hu]
    exact huM ▸ uM.isUnit

private lemma tendsto_max_sub_div_nhdsGT_zero {f g : ℝ → ℝ} {a b c : ℝ}
    (hf0 : f 0 = c) (hg0 : g 0 = c)
    (hf : HasDerivAt f a 0) (hg : HasDerivAt g b 0) :
    Tendsto (fun t : ℝ ↦ (max (f t) (g t) - c) / t) (𝓝[>] (0 : ℝ)) (𝓝 (max a b)) := by
  have hfa : Tendsto (fun t : ℝ ↦ (f t - c) / t) (𝓝[>] (0 : ℝ)) (𝓝 a) := by
    have h1 := hf.tendsto_slope_zero_right
    simpa [hf0, zero_add, smul_eq_mul, div_eq_inv_mul] using h1
  have hgb : Tendsto (fun t : ℝ ↦ (g t - c) / t) (𝓝[>] (0 : ℝ)) (𝓝 b) := by
    have h1 := hg.tendsto_slope_zero_right
    simpa [hg0, zero_add, smul_eq_mul, div_eq_inv_mul] using h1
  refine (hfa.max hgb).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  rcases le_total (f t) (g t) with hfg | hfg
  · have hdiv : (f t - c) / t ≤ (g t - c) / t :=
      div_le_div_of_nonneg_right (sub_le_sub_right hfg c) ht.le
    rw [max_eq_right hdiv, max_eq_right hfg]
  · have hdiv : (g t - c) / t ≤ (f t - c) / t :=
      div_le_div_of_nonneg_right (sub_le_sub_right hfg c) ht.le
    rw [max_eq_left hdiv, max_eq_left hfg]

private lemma abs_re_trace_matrixJp_eq_of_maxPhase_eq {r : ℕ} {p : ℝ}
    (hp0 : 0 < p) {M_A M_B : Matrix (Fin r) (Fin r) ℂ}
    (hMA : IsUnit M_A) (hMB : IsUnit M_B)
    (hmat : ∀ (t : ℝ) (ξ η : EuclideanSpace ℂ (Fin r)), ‖ξ‖ = 1 → ‖η‖ = 1 →
      max (Matrix.schattenNorm p (M_A + (t : ℂ) • Matrix.vecMulVec ξ.ofLp (star η.ofLp)))
          (Matrix.schattenNorm p (M_A - (t : ℂ) • Matrix.vecMulVec ξ.ofLp (star η.ofLp))) =
      max (Matrix.schattenNorm p (M_B + (t : ℂ) • Matrix.vecMulVec ξ.ofLp (star η.ofLp)))
          (Matrix.schattenNorm p (M_B - (t : ℂ) • Matrix.vecMulVec ξ.ofLp (star η.ofLp)))) :
    ∀ ξ η : Fin r → ℂ,
      |(matrixJp p M_Aᴴ * Matrix.vecMulVec ξ (star η)).trace.re| =
        |(matrixJp p M_Bᴴ * Matrix.vecMulVec ξ (star η)).trace.re| := by
  have hunit_eq (ξ η : EuclideanSpace ℂ (Fin r)) (hξ : ‖ξ‖ = 1) (hη : ‖η‖ = 1) :
      |(matrixJp p M_Aᴴ * Matrix.vecMulVec ξ.ofLp (star η.ofLp)).trace.re| =
        |(matrixJp p M_Bᴴ * Matrix.vecMulVec ξ.ofLp (star η.ofLp)).trace.re| := by
    let E₀ : Matrix (Fin r) (Fin r) ℂ := Matrix.vecMulVec ξ.ofLp (star η.ofLp)
    let fA : ℝ → ℝ := fun t ↦ Matrix.schattenNorm p (M_A + (t : ℂ) • E₀) ^ p
    let gA : ℝ → ℝ := fun t ↦ Matrix.schattenNorm p (M_A - (t : ℂ) • E₀) ^ p
    let fB : ℝ → ℝ := fun t ↦ Matrix.schattenNorm p (M_B + (t : ℂ) • E₀) ^ p
    let gB : ℝ → ℝ := fun t ↦ Matrix.schattenNorm p (M_B - (t : ℂ) • E₀) ^ p
    let dA : ℝ := (matrixJp p M_Aᴴ * E₀).trace.re
    let dB : ℝ := (matrixJp p M_Bᴴ * E₀).trace.re
    have hfA : HasDerivAt fA (p * dA) 0 :=
      hasDerivAt_schattenNorm_rpow_add_smul hp0 hMA E₀
    have hgA : HasDerivAt gA (p * (-dA)) 0 := by
      have hg_rew : gA = fun t : ℝ ↦ Matrix.schattenNorm p (M_A + (t : ℂ) • (-E₀)) ^ p := by
        ext t; simp [gA, smul_neg, sub_eq_add_neg]
      rw [hg_rew]
      simpa only [dA, Matrix.mul_neg, Matrix.trace_neg, Complex.neg_re] using
        hasDerivAt_schattenNorm_rpow_add_smul hp0 hMA (-E₀)
    have hfB : HasDerivAt fB (p * dB) 0 :=
      hasDerivAt_schattenNorm_rpow_add_smul hp0 hMB E₀
    have hgB : HasDerivAt gB (p * (-dB)) 0 := by
      have hg_rew : gB = fun t : ℝ ↦ Matrix.schattenNorm p (M_B + (t : ℂ) • (-E₀)) ^ p := by
        ext t; simp [gB, smul_neg, sub_eq_add_neg]
      rw [hg_rew]
      simpa only [dB, Matrix.mul_neg, Matrix.trace_neg, Complex.neg_re] using
        hasDerivAt_schattenNorm_rpow_add_smul hp0 hMB (-E₀)
    have hpow_max (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
        max a b ^ p = max (a ^ p) (b ^ p) := by
      rcases le_total a b with h | h
      · rw [max_eq_right h, max_eq_right (Real.rpow_le_rpow ha h hp0.le)]
      · rw [max_eq_left h, max_eq_left (Real.rpow_le_rpow hb h hp0.le)]
    have hmax_eq (t : ℝ) : max (fA t) (gA t) = max (fB t) (gB t) := by
      have h1 := congrArg (fun z ↦ z ^ p) (hmat t ξ η hξ hη)
      dsimp only at h1
      rw [hpow_max _ _ (Matrix.schattenNorm_nonneg _ _) (Matrix.schattenNorm_nonneg _ _),
        hpow_max _ _ (Matrix.schattenNorm_nonneg _ _) (Matrix.schattenNorm_nonneg _ _)] at h1
      exact h1
    have h0_norm : Matrix.schattenNorm p M_A ^ p = Matrix.schattenNorm p M_B ^ p := by
      have h0 := hmax_eq 0
      simpa [fA, gA, fB, gB] using h0
    have hcA : fA 0 = Matrix.schattenNorm p M_A ^ p := by simp [fA]
    have hcA' : gA 0 = Matrix.schattenNorm p M_A ^ p := by simp [gA]
    have hcB : fB 0 = Matrix.schattenNorm p M_A ^ p := by simp [fB, h0_norm]
    have hcB' : gB 0 = Matrix.schattenNorm p M_A ^ p := by simp [gB, h0_norm]
    have htendA := tendsto_max_sub_div_nhdsGT_zero hcA hcA' hfA hgA
    have htendB := tendsto_max_sub_div_nhdsGT_zero hcB hcB' hfB hgB
    have hfun_eq : (fun t : ℝ ↦ (max (fA t) (gA t) - Matrix.schattenNorm p M_A ^ p) / t) =
        (fun t : ℝ ↦ (max (fB t) (gB t) - Matrix.schattenNorm p M_A ^ p) / t) := by
      ext t; rw [hmax_eq t]
    rw [hfun_eq] at htendA
    have hlim : max (p * dA) (p * (-dA)) = max (p * dB) (p * (-dB)) :=
      tendsto_nhds_unique htendA htendB
    have hmax_abs (d : ℝ) : max (p * d) (p * (-d)) = p * |d| := by
      rw [← mul_max_of_nonneg d (-d) hp0.le, ← abs_eq_max_neg]
    rw [hmax_abs dA, hmax_abs dB] at hlim
    exact mul_left_cancel₀ hp0.ne' hlim
  intro ξ η
  let ξ' : EuclideanSpace ℂ (Fin r) := WithLp.toLp 2 ξ
  let η' : EuclideanSpace ℂ (Fin r) := WithLp.toLp 2 η
  by_cases hξ : ξ' = 0
  · have hξ_eq : ξ = 0 := by
      ext i
      exact congrArg (fun v : EuclideanSpace ℂ (Fin r) ↦ v i) hξ
    simp [hξ_eq]
  by_cases hη : η' = 0
  · have hη_eq : η = 0 := by
      ext i
      exact congrArg (fun v : EuclideanSpace ℂ (Fin r) ↦ v i) hη
    simp [hη_eq]
  let a : ℝ := ‖ξ'‖
  let b : ℝ := ‖η'‖
  have ha_pos : 0 < a := norm_pos_iff.mpr hξ
  have hb_pos : 0 < b := norm_pos_iff.mpr hη
  let u : EuclideanSpace ℂ (Fin r) := (a⁻¹ : ℂ) • ξ'
  let v : EuclideanSpace ℂ (Fin r) := (b⁻¹ : ℂ) • η'
  have hu : ‖u‖ = 1 := by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha_pos,
      inv_mul_cancel₀ ha_pos.ne']
  have hv : ‖v‖ = 1 := by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hb_pos,
      inv_mul_cancel₀ hb_pos.ne']
  have hvec : Matrix.vecMulVec ξ (star η) =
      ((a * b : ℝ) : ℂ) • Matrix.vecMulVec u.ofLp (star v.ofLp) := by
    ext i j
    simp only [Matrix.vecMulVec_apply, Matrix.smul_apply, smul_eq_mul, Pi.star_apply,
      WithLp.ofLp_smul, Pi.smul_apply, Complex.star_def, map_mul, map_inv₀,
      Complex.conj_ofReal, u, v, ξ', η']
    have ha_ne : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha_pos.ne'
    have hb_ne : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb_pos.ne'
    push_cast
    field_simp [ha_ne, hb_ne]
  simp only [hvec, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul, abs_mul,
    hunit_eq u v hu hv]

/-- **Theorem 2.10** (`thm:max-profile`, finite-rank Hilbert-space form): for $0 < p < 1$, if
$A \in \mathcal{S}_p(H)$ has finite rank and $B \in \mathcal{S}_p(H)$ satisfies
$\mathfrak{M}_p(A, t(\xi \otimes \eta)) = \mathfrak{M}_p(B, t(\xi \otimes \eta))$ for all
$t \in \mathbb{R}$ and unit $\xi, \eta \in H$, then $B = A$ or $B = -A$. -/
theorem eq_or_eq_neg_of_maxPhaseKernel_rankOne_eq_hasFiniteRange
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {A B : SchattenClass p H}
    (hfinA : (A.op : H →ₗ[ℂ] H).HasFiniteRange)
    (hprof : ∀ (t : ℝ) (ξ η : H), ‖ξ‖ = 1 → ‖η‖ = 1 →
      maxPhaseKernel p A (t • mkRankOne hp0 ξ η) =
        maxPhaseKernel p B (t • mkRankOne hp0 ξ η)) :
    B = A ∨ B = -A := by
  rcases subsingleton_or_nontrivial H with hsub | hnt
  · exact Or.inl (SchattenClass.ext (Subsingleton.elim _ _))
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : H)
  let u₀ : H := (‖x₀‖⁻¹ : ℂ) • x₀
  have hu₀ : ‖u₀‖ = 1 := by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg x₀),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx₀)]
  have hnorm_eq : schattenQuasiNorm A = schattenQuasiNorm B := by
    have h0 := hprof 0 u₀ u₀ hu₀ hu₀
    simpa only [zero_smul, maxPhaseKernel_zero_right] using h0
  by_cases hA0 : A = 0
  · subst hA0
    rw [schattenQuasiNorm_zero, eq_comm, schattenQuasiNorm_eq_zero_iff] at hnorm_eq
    exact Or.inl hnorm_eq
  have hB0 : B ≠ 0 := by
    intro hB
    rw [hB, schattenQuasiNorm_zero, schattenQuasiNorm_eq_zero_iff] at hnorm_eq
    exact hA0 hnorm_eq
  have hiff : ∀ ξ η : H, ‖ξ‖ = 1 → ‖η‖ = 1 →
      (SupportOrthogonal A (mkRankOne hp0 ξ η) ↔ SupportOrthogonal B (mkRankOne hp0 ξ η)) := by
    intro ξ η hξ hη
    have h1 := congrArg (fun z ↦ z ^ p) (hprof 1 ξ η hξ hη)
    rw [one_smul] at h1
    rw [← maxPhaseKernel_rpow_eq_iff_supportOrthogonal hp0 hp1 A (mkRankOne hp0 ξ η),
      ← maxPhaseKernel_rpow_eq_iff_supportOrthogonal hp0 hp1 B (mkRankOne hp0 ξ η),
      h1, hnorm_eq]
  have hF_eq : leftSupport A = leftSupport B :=
    leftSupport_eq_of_supportOrthogonal_mkRankOne_iff hp0 hA0 hB0 hfinA hiff
  have hE_eq : rightSupport A = rightSupport B :=
    rightSupport_eq_of_supportOrthogonal_mkRankOne_iff hp0 hA0 hB0 hfinA hiff
  have ⟨hfd_lA, hfd_rA⟩ := finiteDimensional_leftSupport_and_rightSupport hfinA
  let E : Submodule ℂ H := rightSupport A
  let F : Submodule ℂ H := leftSupport A
  let r : ℕ := Module.finrank ℂ E
  have hrF : Module.finrank ℂ F = r := by
    change Module.finrank ℂ (leftSupport A) = Module.finrank ℂ (rightSupport A)
    rw [finrank_leftSupport_eq_finrank_range hfinA, finrank_rightSupport_eq_finrank_range hfinA]
  obtain ⟨ιE, hιE_iso, hιE_adj, hιE_proj, hιE_n, hιEa_n, hιE_mem⟩ :=
    exists_iso_embedding_of_finrank_eq E (rfl : Module.finrank ℂ E = r)
  obtain ⟨ιF, hιF_iso, hιF_adj, hιF_proj, hιF_n, hιFa_n, _⟩ :=
    exists_iso_embedding_of_finrank_eq F hrF
  let M_A : Matrix (Fin r) (Fin r) ℂ :=
    (Matrix.toEuclideanCLM (n := Fin r) (𝕜 := ℂ)).symm (ιF† ∘L A.op ∘L ιE)
  let M_B : Matrix (Fin r) (Fin r) ℂ :=
    (Matrix.toEuclideanCLM (n := Fin r) (𝕜 := ℂ)).symm (ιF† ∘L B.op ∘L ιE)
  obtain ⟨hA_op, hMA_unit⟩ :=
    corner_compress_spec hιE_iso hιE_proj hιF_proj hιE_mem A rfl rfl
  obtain ⟨hB_op, hMB_unit⟩ :=
    corner_compress_spec hιE_iso hιE_proj hιF_proj hιE_mem B hE_eq.symm hF_eq.symm
  have hmat : ∀ (t : ℝ) (ξ η : EuclideanSpace ℂ (Fin r)), ‖ξ‖ = 1 → ‖η‖ = 1 →
      max (Matrix.schattenNorm p (M_A + (t : ℂ) • Matrix.vecMulVec ξ.ofLp (star η.ofLp)))
          (Matrix.schattenNorm p (M_A - (t : ℂ) • Matrix.vecMulVec ξ.ofLp (star η.ofLp))) =
      max (Matrix.schattenNorm p (M_B + (t : ℂ) • Matrix.vecMulVec ξ.ofLp (star η.ofLp)))
          (Matrix.schattenNorm p (M_B - (t : ℂ) • Matrix.vecMulVec ξ.ofLp (star η.ofLp))) := by
    intro t ξ η hξ hη
    let E₀ : Matrix (Fin r) (Fin r) ℂ := Matrix.vecMulVec ξ.ofLp (star η.ofLp)
    have hιFξ : ‖ιF ξ‖ = 1 := by rw [hιF_iso.norm_map_of_map_zero (map_zero ιF) ξ, hξ]
    have hιEη : ‖ιE η‖ = 1 := by rw [hιE_iso.norm_map_of_map_zero (map_zero ιE) η, hη]
    let e_op : SchattenClass p H := mkRankOne hp0 (ιF ξ) (ιE η)
    have he_lift : (t • e_op).op =
        ιF ∘L Matrix.toEuclideanCLM (𝕜 := ℂ) ((t : ℂ) • E₀) ∘L (ιE†) := by
      rw [SchattenClass.op_real_smul, op_mkRankOne, ← Complex.coe_smul,
        ← corner_lift_rankOne ιE ιF,
        map_smul (Matrix.toEuclideanCLM (n := Fin r) (𝕜 := ℂ)) (t : ℂ) E₀,
        ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul]
    have hnorm_lift (X : SchattenClass p H) (M_X : Matrix (Fin r) (Fin r) ℂ)
        (hX_op : X.op = ιF ∘L Matrix.toEuclideanCLM (𝕜 := ℂ) M_X ∘L (ιE†))
        (s : ℝ) :
        schattenQuasiNorm (X + (s • t) • e_op) =
          Matrix.schattenNorm p (M_X + (s * t : ℂ) • E₀) := by
      refine schattenQuasiNorm_eq_schattenNorm_of_singularValue_eq hp0 _ fun k ↦ ?_
      have hop : (X + (s • t) • e_op).op =
          ιF ∘L Matrix.toEuclideanCLM (𝕜 := ℂ) (M_X + (s * t : ℂ) • E₀) ∘L (ιE†) := by
        rw [SchattenClass.op_add, smul_assoc, SchattenClass.op_real_smul, he_lift, hX_op,
          ← Complex.coe_smul, ← ContinuousLinearMap.comp_smul, ← ContinuousLinearMap.smul_comp,
          ← ContinuousLinearMap.comp_add, ← ContinuousLinearMap.add_comp, ← map_smul, ← map_add,
          smul_smul, ← Complex.ofReal_mul]
      rw [hop]
      exact singularValue_corner_lift hιE_adj hιF_adj hιE_n hιF_n hιEa_n hιFa_n _ k
    have hAp := hnorm_lift A M_A hA_op 1
    have hAm := hnorm_lift A M_A hA_op (-1)
    have hBp := hnorm_lift B M_B hB_op 1
    have hBm := hnorm_lift B M_B hB_op (-1)
    simp only [one_smul, Complex.ofReal_one, one_mul, Complex.ofReal_neg, neg_one_mul, neg_smul,
      ← sub_eq_add_neg] at hAp hAm hBp hBm
    have hk := hprof t (ιF ξ) (ιE η) hιFξ hιEη
    change maxPhaseKernel p A (t • e_op) = maxPhaseKernel p B (t • e_op) at hk
    rw [maxPhaseKernel_def, maxPhaseKernel_def, hAp, hAm, hBp, hBm] at hk
    exact hk
  have hJp_abs := abs_re_trace_matrixJp_eq_of_maxPhase_eq hp0 hMA_unit hMB_unit hmat
  rcases eq_or_eq_neg_of_abs_re_trace_matrixJp_eq hp0 hp1.ne hMA_unit hMB_unit hJp_abs with
    hM_eq | hM_neg
  · left
    exact SchattenClass.ext (by rw [hB_op, hA_op, hM_eq])
  · right
    exact SchattenClass.ext (by
      rw [SchattenClass.op_neg, hB_op, hA_op, hM_neg, map_neg,
        ContinuousLinearMap.neg_comp, ContinuousLinearMap.comp_neg])

/-- **Theorem 2.10** (`thm:max-profile`, finite-dimensional Hilbert-space form): for $0 < p < 1$,
if $A, B \in \mathcal{S}_p(H)$ on a finite-dimensional complex Hilbert space $H$ satisfy
$\mathfrak{M}_p(A, t(\xi \otimes \eta)) = \mathfrak{M}_p(B, t(\xi \otimes \eta))$ for all
$t \in \mathbb{R}$ and unit $\xi, \eta \in H$, then $B = A$ or $B = -A$. -/
theorem eq_or_eq_neg_of_maxPhaseKernel_rankOne_eq
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {A B : SchattenClass p H}
    (hprof : ∀ (t : ℝ) (ξ η : H), ‖ξ‖ = 1 → ‖η‖ = 1 →
      maxPhaseKernel p A (t • mkRankOne hp0 ξ η) =
        maxPhaseKernel p B (t • mkRankOne hp0 ξ η)) :
    B = A ∨ B = -A :=
  eq_or_eq_neg_of_maxPhaseKernel_rankOne_eq_hasFiniteRange hp0 hp1
    (clm_hasFiniteRange_of_finiteDimensional A.op) hprof

/-- **Theorem 2.10** (`thm:max-profile`, `Umin` finite-rank Hilbert-space form): for $0 < p < 1$,
if $A$ has finite rank and $\mathfrak{M}_p(A, te) = \mathfrak{M}_p(B, te)$ for all
$t \in \mathbb{R}$ and all $e \in \mathcal{U}_{\min}(H)$, then $B = A$ or $B = -A$. -/
theorem eq_or_eq_neg_of_maxPhaseKernel_Umin_eq_hasFiniteRange
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {A B : SchattenClass p H}
    (hfinA : (A.op : H →ₗ[ℂ] H).HasFiniteRange)
    (hprof : ∀ (t : ℝ) (e : SchattenClass p H), e.op ∈ Umin H →
      maxPhaseKernel p A (t • e) = maxPhaseKernel p B (t • e)) :
    B = A ∨ B = -A :=
  eq_or_eq_neg_of_maxPhaseKernel_rankOne_eq_hasFiniteRange hp0 hp1 hfinA fun t ξ η hξ hη ↦
    hprof t (mkRankOne hp0 ξ η) (mem_Umin_iff.mpr ⟨ξ, η, hξ, hη, op_mkRankOne hp0 ξ η⟩)

/-- **Theorem 2.10** (`thm:max-profile`, `Umin` finite-dimensional form). -/
theorem eq_or_eq_neg_of_maxPhaseKernel_Umin_eq
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {A B : SchattenClass p H}
    (hprof : ∀ (t : ℝ) (e : SchattenClass p H), e.op ∈ Umin H →
      maxPhaseKernel p A (t • e) = maxPhaseKernel p B (t • e)) :
    B = A ∨ B = -A :=
  eq_or_eq_neg_of_maxPhaseKernel_Umin_eq_hasFiniteRange hp0 hp1
    (clm_hasFiniteRange_of_finiteDimensional A.op) hprof

/-- **Theorem 2.10** (`thm:max-profile`, matrix form): for $0 < p < 1$ and
$A, B \in M_n(\mathbb{C})$, if $\mathfrak{M}_p(A, tE) = \mathfrak{M}_p(B, tE)$ for all
$t \in \mathbb{R}$ and all rank-one partial isometries $E \in M_n(\mathbb{C})$ ($E E^* E = E$,
$\mathrm{rank}(E) = 1$), then $B = A$ or $B = -A$. -/
theorem matrix_eq_or_eq_neg_of_maxPhase_rankOne_eq {n : ℕ} {p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) {A B : Matrix (Fin n) (Fin n) ℂ}
    (hprof : ∀ (t : ℝ) (E : Matrix (Fin n) (Fin n) ℂ),
      E * Eᴴ * E = E → E.rank = 1 →
        max (Matrix.schattenNorm p (A + (t : ℂ) • E))
            (Matrix.schattenNorm p (A - (t : ℂ) • E)) =
        max (Matrix.schattenNorm p (B + (t : ℂ) • E))
            (Matrix.schattenNorm p (B - (t : ℂ) • E))) :
    B = A ∨ B = -A := by
  have hres := eq_or_eq_neg_of_maxPhaseKernel_rankOne_eq hp0 hp1
    (A := matrixToSchatten hp0 A) (B := matrixToSchatten hp0 B) fun t ξ η hξ hη ↦ by
      let E : Matrix (Fin n) (Fin n) ℂ := Matrix.vecMulVec ξ.ofLp (star η.ofLp)
      have hUmin : (Matrix.toEuclideanCLM (𝕜 := ℂ) E :
          EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) ∈
            Umin (EuclideanSpace ℂ (Fin n)) :=
        mem_Umin_toEuclideanCLM_iff_exists_vecMulVec.mpr ⟨ξ, η, hξ, hη, rfl⟩
      obtain ⟨hpi, hrk⟩ := mem_Umin_toEuclideanCLM_iff.mp hUmin
      have he_eq : mkRankOne hp0 ξ η = matrixToSchatten hp0 E :=
        SchattenClass.ext (by
          rw [op_mkRankOne, op_matrixToSchatten, toEuclideanCLM_vecMulVec_star])
      rw [he_eq, ← matrixToSchatten_real_smul hp0, maxPhaseKernel_matrixToSchatten,
        maxPhaseKernel_matrixToSchatten]
      simp only [← Complex.coe_smul]
      exact hprof t E hpi hrk
  rcases hres with h | h
  · left
    exact (matrixToSchattenEquiv hp0).injective
      (by simpa only [matrixToSchattenEquiv_apply] using h)
  · right
    exact (matrixToSchattenEquiv hp0).injective
      (by simpa only [matrixToSchattenEquiv_apply, map_neg] using h)

end MaxProfileTheorem

/-! ### 4. Single-Value Max-Kernel Counterexample (Remark 2.11) -/

section WhyProfile

/-- **Remark 2.11** (`rem:why-profile`, $\ell_p^2$ form): for every $0 < p < 1$, there exist
noncollinear unit vectors $x, y \in \ell_p^2(\mathbb{R})$ satisfying
$\max\{\|x + y\|_p, \|x - y\|_p\} = 2$. -/
theorem exists_noncollinear_unit_lp_two_maxPhase_eq_two {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ∃ x y : Fin 2 → ℝ,
      (|x 0| ^ p + |x 1| ^ p) ^ (1 / p) = 1 ∧
      (|y 0| ^ p + |y 1| ^ p) ^ (1 / p) = 1 ∧
      (¬ ∃ c : ℝ, y = c • x) ∧ (¬ ∃ c : ℝ, x = c • y) ∧
      max ((|(x + y) 0| ^ p + |(x + y) 1| ^ p) ^ (1 / p))
          ((|(x - y) 0| ^ p + |(x - y) 1| ^ p) ^ (1 / p)) = 2 := by
  have hinv_gt : 1 < 1 / p := one_lt_one_div hp0 hp1
  have hinv_pos : 0 < 1 / p := one_div_pos.mpr hp0
  let xfn : ℝ → Fin 2 → ℝ := fun s ↦ ![s ^ (1 / p), (1 - s) ^ (1 / p)]
  let yfn : ℝ → Fin 2 → ℝ := fun s ↦ ![(1 - s) ^ (1 / p), -(s ^ (1 / p))]
  let g : ℝ → ℝ := fun s ↦
    ((s ^ (1 / p) + (1 - s) ^ (1 / p)) ^ p + (s ^ (1 / p) - (1 - s) ^ (1 / p)) ^ p) ^ (1 / p)
  have hg_cont : ContinuousOn g (Set.Icc (1 / 2 : ℝ) 1) := by
    have h1 : Continuous fun s : ℝ ↦ s ^ (1 / p) :=
      continuous_id.rpow_const fun _ ↦ Or.inr hinv_pos.le
    have h2 : Continuous fun s : ℝ ↦ (1 - s) ^ (1 / p) :=
      (continuous_const.sub continuous_id).rpow_const fun _ ↦ Or.inr hinv_pos.le
    have h3 : Continuous fun s : ℝ ↦ (s ^ (1 / p) + (1 - s) ^ (1 / p)) ^ p :=
      (h1.add h2).rpow_const fun _ ↦ Or.inr hp0.le
    have h4 : Continuous fun s : ℝ ↦ (s ^ (1 / p) - (1 - s) ^ (1 / p)) ^ p :=
      (h1.sub h2).rpow_const fun _ ↦ Or.inr hp0.le
    exact ((h3.add h4).rpow_const fun _ ↦ Or.inr hinv_pos.le).continuousOn
  have hg_half : g (1 / 2) ≤ 2 := by
    have hhalf_lt : (1 / 2 : ℝ) ^ (1 / p) < 1 / 2 := by
      simpa only [Real.rpow_one] using
        Real.rpow_lt_rpow_of_exponent_gt (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) hinv_gt
    have hval : g (1 / 2) = (1 / 2 : ℝ) ^ (1 / p) + (1 / 2 : ℝ) ^ (1 / p) := by
      dsimp only [g]
      rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, sub_self, Real.zero_rpow hp0.ne',
        add_zero, ← Real.rpow_mul (by positivity), mul_one_div_cancel hp0.ne', Real.rpow_one]
    linarith
  have hg_one : 2 ≤ g 1 := by
    have h2_lt : (2 : ℝ) < (2 : ℝ) ^ (1 / p) := by
      simpa only [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_lt one_lt_two hinv_gt
    have hval : g 1 = (2 : ℝ) ^ (1 / p) := by
      dsimp only [g]
      simp only [sub_self, Real.zero_rpow hinv_pos.ne', Real.one_rpow, add_zero, sub_zero,
        one_add_one_eq_two]
    linarith
  obtain ⟨s, hs, hgs⟩ :=
    intermediate_value_Icc (by norm_num : (1 / 2 : ℝ) ≤ 1) hg_cont ⟨hg_half, hg_one⟩
  have hs0 : 0 ≤ s := by linarith [hs.1]
  have hs1 : 0 ≤ 1 - s := by linarith [hs.2]
  have hle_rpow : (1 - s) ^ (1 / p) ≤ s ^ (1 / p) :=
    Real.rpow_le_rpow hs1 (by linarith [hs.1]) hinv_pos.le
  have h_unit : (|(xfn s) 0| ^ p + |(xfn s) 1| ^ p) ^ (1 / p) = 1 := by
    dsimp only [xfn, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [abs_of_nonneg (Real.rpow_nonneg hs0 _), abs_of_nonneg (Real.rpow_nonneg hs1 _),
      ← Real.rpow_mul hs0, ← Real.rpow_mul hs1, one_div_mul_cancel hp0.ne',
      Real.rpow_one, Real.rpow_one, add_sub_cancel, Real.one_rpow]
  have hy_unit : (|(yfn s) 0| ^ p + |(yfn s) 1| ^ p) ^ (1 / p) = 1 := by
    dsimp only [yfn, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [abs_neg, abs_of_nonneg (Real.rpow_nonneg hs1 _), abs_of_nonneg (Real.rpow_nonneg hs0 _),
      ← Real.rpow_mul hs1, ← Real.rpow_mul hs0, one_div_mul_cancel hp0.ne',
      Real.rpow_one, Real.rpow_one, sub_add_cancel, Real.one_rpow]
  have hdet_neg : (xfn s) 0 * (yfn s) 1 - (xfn s) 1 * (yfn s) 0 < 0 := by
    dsimp only [xfn, yfn, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hpos : 0 < s ^ (1 / p) * s ^ (1 / p) :=
      mul_pos (Real.rpow_pos_of_pos (by linarith [hs.1]) _)
        (Real.rpow_pos_of_pos (by linarith [hs.1]) _)
    have hnn : 0 ≤ (1 - s) ^ (1 / p) * (1 - s) ^ (1 / p) :=
      mul_self_nonneg _
    linarith
  have hnot1 : ¬ ∃ c : ℝ, yfn s = c • xfn s := by
    rintro ⟨c, hc⟩
    have h0 := congr_fun hc 0
    have h1 := congr_fun hc 1
    simp only [Pi.smul_apply, smul_eq_mul] at h0 h1
    rw [h0, h1] at hdet_neg
    linarith
  have hnot2 : ¬ ∃ c : ℝ, xfn s = c • yfn s := by
    rintro ⟨c, hc⟩
    have h0 := congr_fun hc 0
    have h1 := congr_fun hc 1
    simp only [Pi.smul_apply, smul_eq_mul] at h0 h1
    rw [h0, h1] at hdet_neg
    linarith
  have hplus : (|(xfn s + yfn s) 0| ^ p + |(xfn s + yfn s) 1| ^ p) ^ (1 / p) = g s := by
    simp only [xfn, yfn, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one, g]
    have hn0 : 0 ≤ s ^ (1 / p) + (1 - s) ^ (1 / p) := by
      exact add_nonneg (Real.rpow_nonneg hs0 _) (Real.rpow_nonneg hs1 _)
    have hn1 : (1 - s) ^ (1 / p) + -(s ^ (1 / p)) ≤ 0 := by linarith
    rw [abs_of_nonneg hn0, abs_of_nonpos hn1, neg_add_rev, neg_neg, add_comm (s ^ (1 / p))]
    rfl
  have hminus : (|(xfn s - yfn s) 0| ^ p + |(xfn s - yfn s) 1| ^ p) ^ (1 / p) = g s := by
    simp only [xfn, yfn, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, g]
    have hn0 : 0 ≤ s ^ (1 / p) - (1 - s) ^ (1 / p) := sub_nonneg.mpr hle_rpow
    have hn1 : 0 ≤ (1 - s) ^ (1 / p) - -(s ^ (1 / p)) := by
      rw [sub_neg_eq_add]
      exact add_nonneg (Real.rpow_nonneg hs1 _) (Real.rpow_nonneg hs0 _)
    rw [abs_of_nonneg hn0, abs_of_nonneg hn1, sub_neg_eq_add, add_comm ((1 - s) ^ (1 / p)),
      add_comm ((s ^ (1 / p) - (1 - s) ^ (1 / p)) ^ p)]
  refine ⟨xfn s, yfn s, h_unit, hy_unit, hnot1, hnot2, ?_⟩
  rw [hplus, hminus, max_self, hgs]

/-- Explicit Schatten $p$-quasinorm of a $2 \times 2$ diagonal matrix over $\mathbb{C}$. -/
theorem schattenNorm_diagonal_fin_two {p : ℝ} (a b : ℂ) :
    Matrix.schattenNorm p (Matrix.diagonal ![a, b]) = (‖a‖ ^ p + ‖b‖ ^ p) ^ (1 / p) := by
  rw [Matrix.schattenNorm_def, Fintype.card_fin, Fin.sum_univ_two,
    Matrix.toEuclideanLin_eq_toLin_orthonormal]
  let e := EuclideanSpace.basisFun (Fin 2) ℂ
  rcases le_total ‖b‖ ‖a‖ with hba | hab
  · have hanti : Antitone fun k : Fin 2 ↦ ‖![a, b] (Equiv.refl (Fin 2) k)‖ := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | simp [hba]
    rw [Matrix.singularValues_toLin_diagonal e ![a, b] (Equiv.refl _) hanti 0,
      Matrix.singularValues_toLin_diagonal e ![a, b] (Equiv.refl _) hanti 1]
    simp
  · have hanti : Antitone fun k : Fin 2 ↦ ‖![a, b] (Equiv.swap (0 : Fin 2) 1 k)‖ := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | simp [hab]
    rw [Matrix.singularValues_toLin_diagonal e ![a, b] (Equiv.swap (0 : Fin 2) 1) hanti 0,
      Matrix.singularValues_toLin_diagonal e ![a, b] (Equiv.swap (0 : Fin 2) 1) hanti 1]
    simp [add_comm]

/-- **Remark 2.11** (`rem:why-profile`, $2 \times 2$ matrix form): for every $0 < p < 1$, there
exist noncollinear unit-norm diagonal matrices $X, Y \in M_2(\mathbb{C})$ satisfying
$\max\{\|X + Y\|_p, \|X - Y\|_p\} = 2$. -/
theorem exists_noncollinear_unit_diag_matrix_maxPhase_eq_two
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ∃ X Y : Matrix (Fin 2) (Fin 2) ℂ,
      Matrix.schattenNorm p X = 1 ∧ Matrix.schattenNorm p Y = 1 ∧
      (¬ ∃ c : ℂ, Y = c • X) ∧ (¬ ∃ c : ℂ, X = c • Y) ∧
      max (Matrix.schattenNorm p (X + Y)) (Matrix.schattenNorm p (X - Y)) = 2 := by
  obtain ⟨x, y, hx, hy, hnot1, hnot2, hmax⟩ :=
    exists_noncollinear_unit_lp_two_maxPhase_eq_two hp0 hp1
  let X : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![(x 0 : ℂ), (x 1 : ℂ)]
  let Y : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![(y 0 : ℂ), (y 1 : ℂ)]
  have hX_norm : Matrix.schattenNorm p X = 1 := by
    rw [schattenNorm_diagonal_fin_two]
    simpa [Complex.norm_real, Real.norm_eq_abs] using hx
  have hY_norm : Matrix.schattenNorm p Y = 1 := by
    rw [schattenNorm_diagonal_fin_two]
    simpa [Complex.norm_real, Real.norm_eq_abs] using hy
  have hXY_add : X + Y = Matrix.diagonal ![((x + y) 0 : ℂ), ((x + y) 1 : ℂ)] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [X, Y]
  have hXY_sub : X - Y = Matrix.diagonal ![((x - y) 0 : ℂ), ((x - y) 1 : ℂ)] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [X, Y]
  have hmax_mat : max (Matrix.schattenNorm p (X + Y)) (Matrix.schattenNorm p (X - Y)) = 2 := by
    rw [hXY_add, hXY_sub, schattenNorm_diagonal_fin_two, schattenNorm_diagonal_fin_two]
    simpa [Complex.norm_real, Real.norm_eq_abs, ← Complex.ofReal_add, ← Complex.ofReal_sub] using
      hmax
  have hnot1_c : ¬ ∃ c : ℂ, Y = c • X := by
    rintro ⟨c, hc⟩
    apply hnot1 ⟨c.re, ?_⟩
    ext i
    have hi := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ (M i i).re) hc
    fin_cases i <;> simp [X, Y] at hi <;> simp [hi]
  have hnot2_c : ¬ ∃ c : ℂ, X = c • Y := by
    rintro ⟨c, hc⟩
    apply hnot2 ⟨c.re, ?_⟩
    ext i
    have hi := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ (M i i).re) hc
    fin_cases i <;> simp [X, Y] at hi <;> simp [hi]
  exact ⟨X, Y, hX_norm, hY_norm, hnot1_c, hnot2_c, hmax_mat⟩

/-- **Remark 2.11** (`rem:why-profile`, general `SchattenClass` form): whenever
$\dim H \ge 2$ and $0 < p < 1$, there exist noncollinear unit-norm operators
$A, B \in \mathcal{S}_p(H)$ satisfying $\mathfrak{M}_p(A, B) = 2$. -/
theorem exists_noncollinear_unit_schatten_maxPhase_eq_two
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (hdim : 2 ≤ Module.rank ℂ H) :
    ∃ A B : SchattenClass p H,
      schattenQuasiNorm A = 1 ∧ schattenQuasiNorm B = 1 ∧
      (¬ ∃ c : ℂ, B = c • A) ∧ (¬ ∃ c : ℂ, A = c • B) ∧
      maxPhaseKernel p A B = 2 := by
  have hnt : Nontrivial H := by
    rw [← rank_pos_iff_nontrivial (R := ℂ)]
    exact lt_of_lt_of_le (by norm_num) hdim
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : H)
  let u₀ : H := (‖x₀‖⁻¹ : ℂ) • x₀
  have hu₀ : ‖u₀‖ = 1 := by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg x₀),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx₀)]
  have horth_ne : (ℂ ∙ u₀)ᗮ ≠ ⊥ := by
    intro hbot
    have htop : (ℂ ∙ u₀) = ⊤ :=
      (ℂ ∙ u₀).isClosed_of_finiteDimensional.submodule_topologicalClosure_eq.symm.trans
        ((Submodule.topologicalClosure_eq_top_iff).mpr hbot)
    have hr1 : Module.rank ℂ H = 1 := by
      rw [← rank_top ℂ H, ← htop, ← Module.finrank_eq_rank,
        finrank_span_singleton (norm_ne_zero_iff.mp (hu₀ ▸ one_ne_zero))]
      norm_num
    rw [hr1] at hdim
    norm_num at hdim
  obtain ⟨u₁, hu₁, hu₁_mem⟩ := exists_unit_of_ne_bot horth_ne
  have h01 : ⟪u₀, u₁⟫_ℂ = 0 :=
    (Submodule.mem_orthogonal_singleton_iff_inner_right).mp hu₁_mem
  have h10 : ⟪u₁, u₀⟫_ℂ = 0 := by rw [← inner_conj_symm, h01, map_zero]
  let U : Submodule ℂ H := Submodule.span ℂ ({u₀, u₁} : Set H)
  have hfdU : FiniteDimensional ℂ U := FiniteDimensional.span_of_finite ℂ (by simp)
  have hdisj : Disjoint (ℂ ∙ u₀) (ℂ ∙ u₁) := by
    refine Submodule.disjoint_def.mpr fun z hz0 hz1 ↦ ?_
    obtain ⟨c₀, rfl⟩ := Submodule.mem_span_singleton.mp hz0
    obtain ⟨c₁, hc₁⟩ := Submodule.mem_span_singleton.mp hz1
    have hinner : ⟪c₁ • u₁, c₀ • u₀⟫_ℂ = 0 := by
      simp [inner_smul_left, inner_smul_right, h10]
    rw [hc₁, inner_self_eq_zero] at hinner
    exact hinner
  have hU_eq : U = (ℂ ∙ u₀) ⊔ (ℂ ∙ u₁) := by
    simp [U, Submodule.span_insert]
  have hdimU : Module.finrank ℂ U = 2 := by
    have hadd := Submodule.finrank_sup_add_finrank_inf_eq (ℂ ∙ u₀) (ℂ ∙ u₁)
    rw [← hU_eq, hdisj.eq_bot, finrank_bot, add_zero,
      finrank_span_singleton (norm_ne_zero_iff.mp (hu₀ ▸ one_ne_zero)),
      finrank_span_singleton (norm_ne_zero_iff.mp (hu₁ ▸ one_ne_zero))] at hadd
    exact hadd
  obtain ⟨ι, _, hι_adj, _, hι_n, hιa_n, _⟩ := exists_iso_embedding_of_finrank_eq U hdimU
  let lift (M : Matrix (Fin 2) (Fin 2) ℂ) : SchattenClass p H :=
    ofHasFiniteRange hp0 (corner_clm_hasFiniteRange ι ι (Matrix.toEuclideanCLM (𝕜 := ℂ) M))
  have hlift_op (M : Matrix (Fin 2) (Fin 2) ℂ) :
      (lift M).op = ι ∘L Matrix.toEuclideanCLM (𝕜 := ℂ) M ∘L (ι†) :=
    op_ofHasFiniteRange hp0 _
  have hnorm_lift (M : Matrix (Fin 2) (Fin 2) ℂ) :
      schattenQuasiNorm (lift M) = Matrix.schattenNorm p M := by
    refine schattenQuasiNorm_eq_schattenNorm_of_singularValue_eq hp0 M fun k ↦ ?_
    rw [hlift_op M]
    exact singularValue_corner_lift hι_adj hι_adj hι_n hι_n hιa_n hιa_n _ k
  obtain ⟨X, Y, hX, hY, hnot1, hnot2, hmax⟩ :=
    exists_noncollinear_unit_diag_matrix_maxPhase_eq_two hp0 hp1
  let A := lift X
  let B := lift Y
  have hadd : A + B = lift (X + Y) := SchattenClass.ext (by
    rw [SchattenClass.op_add, hlift_op X, hlift_op Y, hlift_op (X + Y), map_add,
      ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add])
  have hsub : A - B = lift (X - Y) := SchattenClass.ext (by
    rw [SchattenClass.op_sub, hlift_op X, hlift_op Y, hlift_op (X - Y), map_sub,
      ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub])
  have hcomp (M : Matrix (Fin 2) (Fin 2) ℂ) :
      (ι†) ∘L (ι ∘L Matrix.toEuclideanCLM (𝕜 := ℂ) M ∘L (ι†)) ∘L ι =
        Matrix.toEuclideanCLM (𝕜 := ℂ) M := by
    calc (ι†) ∘L (ι ∘L Matrix.toEuclideanCLM (𝕜 := ℂ) M ∘L (ι†)) ∘L ι
        = ((ι†) ∘L ι) ∘L Matrix.toEuclideanCLM (𝕜 := ℂ) M ∘L ((ι†) ∘L ι) := by
          simp only [ContinuousLinearMap.comp_assoc]
      _ = 1 ∘L Matrix.toEuclideanCLM (𝕜 := ℂ) M ∘L 1 := by rw [hι_adj]
      _ = Matrix.toEuclideanCLM (𝕜 := ℂ) M := by
          rw [ContinuousLinearMap.one_def, ContinuousLinearMap.comp_id, ContinuousLinearMap.id_comp]
  have hAB_not1 : ¬ ∃ c : ℂ, B = c • A := by
    rintro ⟨c, hc⟩
    apply hnot1 ⟨c, ?_⟩
    have hop := congrArg (fun S : SchattenClass p H ↦ (ι†) ∘L S.op ∘L ι) hc
    rw [SchattenClass.op_smul, ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul] at hop
    change (ι†) ∘L (lift Y).op ∘L ι = c • ((ι†) ∘L (lift X).op ∘L ι) at hop
    rw [hlift_op Y, hlift_op X, hcomp Y, hcomp X, ← map_smul] at hop
    exact EquivLike.injective (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)) hop
  have hAB_not2 : ¬ ∃ c : ℂ, A = c • B := by
    rintro ⟨c, hc⟩
    apply hnot2 ⟨c, ?_⟩
    have hop := congrArg (fun S : SchattenClass p H ↦ (ι†) ∘L S.op ∘L ι) hc
    rw [SchattenClass.op_smul, ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul] at hop
    change (ι†) ∘L (lift X).op ∘L ι = c • ((ι†) ∘L (lift Y).op ∘L ι) at hop
    rw [hlift_op X, hlift_op Y, hcomp X, hcomp Y, ← map_smul] at hop
    exact EquivLike.injective (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)) hop
  refine ⟨A, B, ?_, ?_, hAB_not1, hAB_not2, ?_⟩
  · rw [hnorm_lift X, hX]
  · rw [hnorm_lift Y, hY]
  · rw [maxPhaseKernel_def, hadd, hsub, hnorm_lift (X + Y), hnorm_lift (X - Y), hmax]

end WhyProfile

end Papers.arxiv_2610_13271
