module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jing Yang, Satoya Imai, Luca Pezzè, "A
   geometric criterion for optimal measurements in multiparameter quantum metrology",
   arXiv:2601.21801, https://arxiv.org/abs/2601.21801. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_21801.GeometricCriteria
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Dilation-Invariance, Refutation of Theorem 3 and Observation 3, and Non-Vacuity Witnesses

This module establishes:

1. **Dilation-invariance under zero-padding** (`MetrologyModel.zeroPad`,
   `not_saturable_zeroPad_of_not_saturable`, `zeroPad_finrank_hollowSubspace`): embedding any
   `MetrologyModel d₀ r s` into `ℂ^d` (`d₀ ≤ d`) preserves `SatisfiesPCC`, `qfim`,
   `IsCanonicalSLD`, `HasSpectralDerivatives`, and `dim_ℝ 𝒱`, and preserves non-saturability of
   the QCRB (`¬ M.IsQCRBSaturable → ¬ (M.zeroPad hd).IsQCRBSaturable`).
2. **Exact base counterexample** (`counterexampleBase : MetrologyModel 4 3 2`) with distinct
   positive eigenvalues `(1/2, 1/3, 1/6)`, canonical real symmetric SLDs realized by explicit
   `HasSpectralDerivatives`, non-singular QFIM (`det F^Q = 14 ≠ 0`), exact PCC,
   `dim_ℝ 𝒱 = 15`, `dim_ℝ 𝒱_⊥ = 1 < 4` (`pcc_not_sufficient_dim_bound`), and an elementary
   algebraic proof of non-saturability (`counterexampleBase_not_saturable`).
3. **Case-2 refutation of Theorem 3 (`thm:suff-ineq` / `thm:sufficiency`, `main.tex:377-388`)**:
   `disproof_theorem_sufficiency` and `not_theorem_sufficiency` show that for every `d ≥ 7`,
   `counterexampleModel d` satisfies every standing and local hypothesis — including the exact
   dimension inequality `n ≥ max_{μ ∈ [1, ..., d-2]} 2μ(d + 1/2 - μ) + (d - 2)` — yet the QCRB
   cannot be saturated by any rank-one POVM.
4. **Case-2 refutation of Observation 3 (Asymptotic sufficiency of PCC, `main.tex:400-411`)**:
   `disproof_observation_asymptotic_sufficiency` shows that with fixed `r = 3, s = 2` and
   arbitrarily large Hilbert-space dimension `d ≥ D₀`, `counterexampleModel d` satisfies PCC,
   non-singular QFIM, `HasSpectralDerivatives`, `IsCanonicalSLD`, and `n = d² - 16`, yet the QCRB
   is never saturable.
5. **Standing-hypothesis non-vacuity** (`nonvacuity_standing_hypotheses_and_thm3_bound`):
   an explicit non-degenerate commuting-SLD `MetrologyModel 7 3 2` satisfying every standing
   hypothesis of Theorem 3 together with `IsProjectivelySaturable`.
6. **Case-1 discrepancy witness for Eq. (2) (`eq:Opt-Reg`, `main.tex:136`)**:
   `eq_opt_reg_reciprocal_counterexample` demonstrates that a regular optimal outcome can satisfy
   `⟨π | L_i | ψ_a⟩ = 0` while `⟨π | ψ_a⟩ ≠ 0`, confirming that the forward relation
   `⟨π | L_i | ψ_a⟩ = ξ ⟨π | ψ_a⟩` (Eq. (S10)) rather than the printed reciprocal in Eq. (2) is
   the true saturation condition.
-/

public section

noncomputable section

namespace Papers.arxiv_2601_21801

open Matrix Finset Complex
open scoped ComplexOrder ComplexConjugate InnerProductSpace

/-! ### Dilation-invariance under zero-padding -/

/-- Zero-pad a vector from `ℂ^{d₀}` into `ℂ^d`. -/
def padVec {d₀ : ℕ} (d : ℕ) (v : EuclideanSpace ℂ (Fin d₀)) :
    EuclideanSpace ℂ (Fin d) :=
  WithLp.toLp 2 fun k : Fin d ↦ if hk : k.1 < d₀ then v.ofLp ⟨k.1, hk⟩ else 0

/-- Orthogonal projection of a vector from `ℂ^d` onto the first `d₀` coordinates (`d₀ ≤ d`). -/
def projVec {d₀ d : ℕ} (hd : d₀ ≤ d) (w : EuclideanSpace ℂ (Fin d)) :
    EuclideanSpace ℂ (Fin d₀) :=
  WithLp.toLp 2 fun k : Fin d₀ ↦ w.ofLp ⟨k.1, lt_of_lt_of_le k.2 hd⟩

/-- Zero-pad a `d₀ × d₀` complex matrix to a `d × d` matrix. -/
def padMat {d₀ : ℕ} (d : ℕ) (A : Matrix (Fin d₀) (Fin d₀) ℂ) :
    Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun i j ↦
    if hi : i.1 < d₀ then if hj : j.1 < d₀ then A ⟨i.1, hi⟩ ⟨j.1, hj⟩ else 0 else 0

/-- Restrict a sum over `Fin d` of a function supported on `{k | k.1 < d₀}` to `Fin d₀`. -/
private theorem sum_fin_pad {α : Type*} [AddCommMonoid α] {d₀ d : ℕ} (hd : d₀ ≤ d)
    (f : Fin d₀ → α) :
    (∑ k : Fin d, if hk : k.1 < d₀ then f ⟨k.1, hk⟩ else 0) = ∑ k : Fin d₀, f k := by
  let S : Finset (Fin d) := Finset.univ.filter fun k : Fin d ↦ k.1 < d₀
  have h1 : (∑ k : Fin d, if hk : k.1 < d₀ then f ⟨k.1, hk⟩ else 0) =
      ∑ k ∈ S, if hk : k.1 < d₀ then f ⟨k.1, hk⟩ else 0 := by
    refine (Finset.sum_subset (Finset.subset_univ S) fun k _ hnot ↦ ?_).symm
    have hge : ¬ k.1 < d₀ := by simpa [S] using hnot
    simp [hge]
  rw [h1]
  refine Finset.sum_bij (fun k hk ↦ (⟨k.1, (Finset.mem_filter.mp hk).2⟩ : Fin d₀)) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro k₁ _ k₂ _ h; exact Fin.ext (congrArg (Fin.val : Fin d₀ → ℕ) h)
  · intro j _
    exact ⟨⟨j.1, lt_of_lt_of_le j.2 hd⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩,
      Fin.ext rfl⟩
  · intro k hk
    have hlt : k.1 < d₀ := (Finset.mem_filter.mp hk).2
    simp [hlt]

/-- `padVec` preserves complex inner products when `d₀ ≤ d`. -/
theorem inner_padVec {d₀ d : ℕ} (hd : d₀ ≤ d) (u v : EuclideanSpace ℂ (Fin d₀)) :
    ⟪padVec d u, padVec d v⟫_ℂ = ⟪u, v⟫_ℂ := by
  rw [inner_eq_star_dotProduct, inner_eq_star_dotProduct, dotProduct, dotProduct]
  have hterm : ∀ k : Fin d,
      star ((padVec d u).ofLp k) * (padVec d v).ofLp k =
        if hk : k.1 < d₀ then star (u.ofLp ⟨k.1, hk⟩) * v.ofLp ⟨k.1, hk⟩ else 0 := fun k ↦ by
    dsimp only [padVec]
    split_ifs <;> simp
  simp_rw [Pi.star_apply, hterm]
  exact sum_fin_pad hd fun k ↦ star (u.ofLp k) * v.ofLp k

/-- `padVec` preserves norms when `d₀ ≤ d`. -/
theorem norm_padVec {d₀ d : ℕ} (hd : d₀ ≤ d) (u : EuclideanSpace ℂ (Fin d₀)) :
    ‖padVec d u‖ = ‖u‖ := by
  have hsq : ‖padVec d u‖ ^ 2 = ‖u‖ ^ 2 := by
    have h1 := inner_padVec hd u u
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h1
    exact_mod_cast h1
  nlinarith [norm_nonneg (padVec d u), norm_nonneg u]

/-- Adjoint relation `⟨w | padVec v⟩ = ⟨projVec w | v⟩`. -/
theorem inner_padVec_right {d₀ d : ℕ} (hd : d₀ ≤ d) (w : EuclideanSpace ℂ (Fin d))
    (v : EuclideanSpace ℂ (Fin d₀)) :
    ⟪w, padVec d v⟫_ℂ = ⟪projVec hd w, v⟫_ℂ := by
  rw [inner_eq_star_dotProduct, inner_eq_star_dotProduct, dotProduct, dotProduct]
  have hterm : ∀ k : Fin d,
      star (w.ofLp k) * (padVec d v).ofLp k =
        if hk : k.1 < d₀ then star ((projVec hd w).ofLp ⟨k.1, hk⟩) * v.ofLp ⟨k.1, hk⟩ else 0 := by
    intro k
    dsimp only [padVec, projVec]
    split_ifs <;> simp
  simp_rw [Pi.star_apply, hterm]
  exact sum_fin_pad hd fun k ↦ star ((projVec hd w).ofLp k) * v.ofLp k

/-- Adjoint relation `⟨padVec u | w⟩ = ⟨u | projVec w⟩`. -/
theorem inner_padVec_left {d₀ d : ℕ} (hd : d₀ ≤ d) (u : EuclideanSpace ℂ (Fin d₀))
    (w : EuclideanSpace ℂ (Fin d)) :
    ⟪padVec d u, w⟫_ℂ = ⟪u, projVec hd w⟫_ℂ := by
  rw [← inner_conj_symm (𝕜 := ℂ) (padVec d u) w, inner_padVec_right hd w u, inner_conj_symm]

/-- `padMat` preserves Hermiticity. -/
theorem padMat_isHermitian {d₀ : ℕ} (d : ℕ) {A : Matrix (Fin d₀) (Fin d₀) ℂ}
    (hA : A.IsHermitian) : (padMat d A).IsHermitian := by
  ext i j
  simp only [conjTranspose_apply, padMat, Matrix.of_apply]
  by_cases hi : i.1 < d₀ <;> by_cases hj : j.1 < d₀
  · simp only [dite_eq_left hi, dite_eq_left hj]
    exact congrFun (congrFun hA.eq ⟨i.1, hi⟩) ⟨j.1, hj⟩
  · simp [hi, hj]
  · simp [hi, hj]
  · simp [hi, hj]

/-- `padMat` preserves matrix multiplication when `d₀ ≤ d`. -/
theorem padMat_mul {d₀ d : ℕ} (hd : d₀ ≤ d) (A B : Matrix (Fin d₀) (Fin d₀) ℂ) :
    padMat d A * padMat d B = padMat d (A * B) := by
  ext i j
  simp only [Matrix.mul_apply, padMat, Matrix.of_apply]
  by_cases hi : i.1 < d₀
  · by_cases hj : j.1 < d₀
    · simp only [dite_eq_left hi, dite_eq_left hj]
      have hterm : ∀ k : Fin d,
          (if hk : k.1 < d₀ then A ⟨i.1, hi⟩ ⟨k.1, hk⟩ else 0) *
            (if hk : k.1 < d₀ then B ⟨k.1, hk⟩ ⟨j.1, hj⟩ else 0) =
            if hk : k.1 < d₀ then A ⟨i.1, hi⟩ ⟨k.1, hk⟩ * B ⟨k.1, hk⟩ ⟨j.1, hj⟩ else 0 := by
        intro k; split_ifs <;> simp
      simp_rw [hterm]
      exact sum_fin_pad hd fun k ↦ A ⟨i.1, hi⟩ k * B k ⟨j.1, hj⟩
    · simp [hi, hj]
  · simp [hi]

/-- `padMat` preserves outer products `ketBra`. -/
theorem ketBra_padVec {d₀ : ℕ} (d : ℕ) (u v : EuclideanSpace ℂ (Fin d₀)) :
    ketBra (padVec d u) (padVec d v) = padMat d (ketBra u v) := by
  ext i j
  simp only [ketBra_apply, padVec, padMat, Matrix.of_apply]
  split_ifs <;> simp

/-- `padMat` preserves `pureState`. -/
theorem pureState_padVec {d₀ : ℕ} (d : ℕ) (u : EuclideanSpace ℂ (Fin d₀)) :
    Cslib.Quantum.pureState (padVec d u) = padMat d (Cslib.Quantum.pureState u) := by
  rw [← ketBra_self, ← ketBra_self, ketBra_padVec]

/-- `padMat` preserves addition. -/
theorem padMat_add {d₀ : ℕ} (d : ℕ) (A B : Matrix (Fin d₀) (Fin d₀) ℂ) :
    padMat d (A + B) = padMat d A + padMat d B := by
  ext i j; simp only [Matrix.add_apply, padMat, Matrix.of_apply]; split_ifs <;> simp

/-- `padMat` preserves subtraction. -/
theorem padMat_sub {d₀ : ℕ} (d : ℕ) (A B : Matrix (Fin d₀) (Fin d₀) ℂ) :
    padMat d (A - B) = padMat d A - padMat d B := by
  ext i j; simp only [Matrix.sub_apply, padMat, Matrix.of_apply]; split_ifs <;> simp

/-- `padMat` preserves scalar multiplication. -/
theorem padMat_smul {d₀ : ℕ} (d : ℕ) (c : ℂ) (A : Matrix (Fin d₀) (Fin d₀) ℂ) :
    padMat d (c • A) = c • padMat d A := by
  ext i j; simp only [Matrix.smul_apply, smul_eq_mul, padMat, Matrix.of_apply]; split_ifs <;> simp

/-- `padMat` sends `0` to `0`. -/
@[simp] theorem padMat_zero {d₀ : ℕ} (d : ℕ) :
    padMat d (0 : Matrix (Fin d₀) (Fin d₀) ℂ) = 0 := by
  ext i j; simp [padMat]

/-- `padMat` is injective when `d₀ ≤ d`. -/
theorem padMat_injective {d₀ d : ℕ} (hd : d₀ ≤ d) :
    Function.Injective (padMat (d₀ := d₀) d) := by
  intro A B h
  ext i j
  have hij := congrFun (congrFun h ⟨i.1, lt_of_lt_of_le i.2 hd⟩) ⟨j.1, lt_of_lt_of_le j.2 hd⟩
  simpa [padMat, i.2, j.2] using hij

/-- `padMat` preserves sums. -/
theorem padMat_sum {d₀ : ℕ} {ι : Type*} (d : ℕ) (s : Finset ι)
    (f : ι → Matrix (Fin d₀) (Fin d₀) ℂ) :
    padMat d (∑ k ∈ s, f k) = ∑ k ∈ s, padMat d (f k) := by
  ext i j
  simp only [Matrix.sum_apply, padMat, Matrix.of_apply]
  split_ifs <;> simp

/-- `padMat` preserves traces when `d₀ ≤ d`. -/
theorem trace_padMat {d₀ d : ℕ} (hd : d₀ ≤ d) (A : Matrix (Fin d₀) (Fin d₀) ℂ) :
    (padMat d A).trace = A.trace := by
  simp only [Matrix.trace, Matrix.diag_apply, padMat, Matrix.of_apply]
  have hterm : ∀ k : Fin d,
      (if hk : k.1 < d₀ then if hk' : k.1 < d₀ then A ⟨k.1, hk⟩ ⟨k.1, hk'⟩ else 0 else 0) =
        if hk : k.1 < d₀ then A ⟨k.1, hk⟩ ⟨k.1, hk⟩ else 0 := fun k ↦ by
    split_ifs <;> rfl
  simp_rw [hterm]
  exact sum_fin_pad hd fun k ↦ A k k

/-- Matrix-vector action of `padMat d A` on `w` equals `padVec d (A *ᵥ projVec hd w)`. -/
theorem padMat_mulVec {d₀ d : ℕ} (hd : d₀ ≤ d) (A : Matrix (Fin d₀) (Fin d₀) ℂ)
    (w : EuclideanSpace ℂ (Fin d)) :
    padMat d A *ᵥ w.ofLp = (padVec d (WithLp.toLp 2 (A *ᵥ (projVec hd w).ofLp))).ofLp := by
  ext i
  simp only [mulVec, dotProduct, padMat, padVec, projVec, Matrix.of_apply]
  by_cases hi : i.1 < d₀
  · simp only [dite_eq_left hi]
    have hterm : ∀ k : Fin d,
        (if hk : k.1 < d₀ then A ⟨i.1, hi⟩ ⟨k.1, hk⟩ else 0) * w.ofLp k =
          if hk : k.1 < d₀ then A ⟨i.1, hi⟩ ⟨k.1, hk⟩ * w.ofLp ⟨k.1, lt_of_lt_of_le hk hd⟩
          else 0 := fun k ↦ by
      split_ifs <;> simp
    simp_rw [hterm]
    exact sum_fin_pad hd fun k ↦ A ⟨i.1, hi⟩ k * w.ofLp ⟨k.1, lt_of_lt_of_le k.2 hd⟩
  · simp [hi]

/-- Matrix element `⟨u | padMat A | w⟩ = ⟨projVec u | A | projVec w⟩`. -/
theorem braKet_padMat {d₀ d : ℕ} (hd : d₀ ≤ d) (u w : EuclideanSpace ℂ (Fin d))
    (A : Matrix (Fin d₀) (Fin d₀) ℂ) :
    braKet u (padMat d A) w = braKet (projVec hd u) A (projVec hd w) := by
  rw [braKet_eq_inner_mulVec, padMat_mulVec hd, WithLp.toLp_ofLp, inner_padVec_right hd,
    braKet_eq_inner_mulVec]

/-- Matrix element `⟨padVec u | padMat A | w⟩ = ⟨u | A | projVec w⟩`. -/
theorem braKet_padVec_padMat {d₀ d : ℕ} (hd : d₀ ≤ d) (u : EuclideanSpace ℂ (Fin d₀))
    (A : Matrix (Fin d₀) (Fin d₀) ℂ) (w : EuclideanSpace ℂ (Fin d)) :
    braKet (padVec d u) (padMat d A) w = braKet u A (projVec hd w) := by
  rw [braKet_padMat hd]
  have hpu : projVec hd (padVec d u) = u := by
    ext k; simp [projVec, padVec]
  rw [hpu]

/-- Zero-padding of Hermitian matrices as an `ℝ`-linear map `HermMat d₀ →ₗ[ℝ] HermMat d`. -/
def padHerm {d₀ : ℕ} (d : ℕ) : HermMat d₀ →ₗ[ℝ] HermMat d where
  toFun A := toHermMat (padMat d A.1) (padMat_isHermitian d (isHermitian_coe A))
  map_add' A B := Subtype.ext (by simp [padMat_add])
  map_smul' c A := Subtype.ext (by
    ext i j
    simp only [coe_toHermMat, Submodule.coe_smul_of_tower, RingHom.id_apply, Matrix.smul_apply,
      padMat, Matrix.of_apply, Complex.real_smul]
    split_ifs <;> simp)

/-- `padHerm d` is injective when `d₀ ≤ d`. -/
theorem padHerm_injective {d₀ d : ℕ} (hd : d₀ ≤ d) :
    Function.Injective (padHerm (d₀ := d₀) d) := by
  intro A B h
  apply Subtype.ext
  exact padMat_injective hd (by simpa [padHerm] using congrArg Subtype.val h)

namespace MetrologyModel

variable {d₀ d r s : ℕ}

/-- Embed a `MetrologyModel d₀ r s` into a larger Hilbert space `ℂ^d` (`d₀ ≤ d`) by zero-padding
the eigenstates and SLD operators. -/
def zeroPad (M : MetrologyModel d₀ r s) (hd : d₀ ≤ d) : MetrologyModel d r s where
  prob := M.prob
  prob_pos := M.prob_pos
  sum_prob := M.sum_prob
  eigvec a := padVec d (M.eigvec a)
  orthonormal_eigvec :=
    ⟨fun a ↦ by rw [norm_padVec hd]; exact M.orthonormal_eigvec.1 a,
     fun a b hab ↦ by dsimp only; rw [inner_padVec hd]; exact M.orthonormal_eigvec.2 hab⟩
  sld i := padMat d (M.sld i)
  sld_isHermitian i := padMat_isHermitian d (M.sld_isHermitian i)

/-- Density matrix of `M.zeroPad hd` is `padMat d M.densityMatrix`. -/
theorem zeroPad_densityMatrix (M : MetrologyModel d₀ r s) (hd : d₀ ≤ d) :
    (M.zeroPad hd).densityMatrix = padMat d M.densityMatrix := by
  rw [densityMatrix_eq_sum, densityMatrix_eq_sum, padMat_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  change (M.prob a : ℂ) • Cslib.Quantum.pureState (padVec d (M.eigvec a)) = _
  rw [padMat_smul, pureState_padVec]

/-- Support projector of `M.zeroPad hd` is `padMat d M.supportProj`. -/
theorem zeroPad_supportProj (M : MetrologyModel d₀ r s) (hd : d₀ ≤ d) :
    (M.zeroPad hd).supportProj = padMat d M.supportProj := by
  rw [supportProj_eq_sum, supportProj_eq_sum, padMat_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  exact pureState_padVec d (M.eigvec a)

/-- `M.zeroPad hd` preserves `IsCanonicalSLD`. -/
theorem zeroPad_isCanonicalSLD (M : MetrologyModel d₀ r s) (hd : d₀ ≤ d)
    (hcan : M.IsCanonicalSLD) : (M.zeroPad hd).IsCanonicalSLD := by
  rw [isCanonicalSLD_iff] at hcan ⊢
  intro i
  rw [sldKK_eq_mul, kernelProj_eq_one_sub, M.zeroPad_supportProj hd]
  change (1 - padMat d M.supportProj) * padMat d (M.sld i) * (1 - padMat d M.supportProj) = 0
  have hleft : (1 - padMat d M.supportProj) * padMat d (M.sld i) =
      padMat d (M.kernelProj * M.sld i) := by
    rw [sub_mul, Matrix.one_mul, padMat_mul hd, ← padMat_sub, kernelProj_eq_one_sub, sub_mul,
      Matrix.one_mul]
  have hker_eq : M.kernelProj * M.sld i - M.kernelProj * M.sld i * M.supportProj = M.sldKK i := by
    rw [sldKK_eq_mul, kernelProj_eq_one_sub, mul_sub, Matrix.mul_one]
  rw [hleft, mul_sub, Matrix.mul_one, padMat_mul hd, ← padMat_sub, hker_eq, hcan i, padMat_zero]

/-- `M.zeroPad hd` preserves `HasSpectralDerivatives`. -/
def zeroPad_hasSpectralDerivatives (M : MetrologyModel d₀ r s) (hd : d₀ ≤ d)
    (hspec : HasSpectralDerivatives M) : HasSpectralDerivatives (M.zeroPad hd) where
  probDeriv := hspec.probDeriv
  eigvecDeriv i a := padVec d (hspec.eigvecDeriv i a)
  sum_probDeriv := hspec.sum_probDeriv
  orth_deriv i a b := by
    change ⟪padVec d (hspec.eigvecDeriv i a), padVec d (M.eigvec b)⟫_ℂ +
      ⟪padVec d (M.eigvec a), padVec d (hspec.eigvecDeriv i b)⟫_ℂ = 0
    rw [inner_padVec hd, inner_padVec hd]
    exact hspec.orth_deriv i a b
  sld_eq i := by
    rw [M.zeroPad_densityMatrix hd]
    change (2 : ℂ)⁻¹ • (padMat d (M.sld i) * padMat d M.densityMatrix +
        padMat d M.densityMatrix * padMat d (M.sld i)) = _
    rw [padMat_mul hd, padMat_mul hd, ← padMat_add, ← padMat_smul, hspec.sld_eq i, padMat_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    change padMat d ((hspec.probDeriv i a : ℂ) • Cslib.Quantum.pureState (M.eigvec a) +
        (M.prob a : ℂ) • (ketBra (hspec.eigvecDeriv i a) (M.eigvec a) +
          ketBra (M.eigvec a) (hspec.eigvecDeriv i a))) =
      (hspec.probDeriv i a : ℂ) • Cslib.Quantum.pureState (padVec d (M.eigvec a)) +
        (M.prob a : ℂ) • (ketBra (padVec d (hspec.eigvecDeriv i a)) (padVec d (M.eigvec a)) +
          ketBra (padVec d (M.eigvec a)) (padVec d (hspec.eigvecDeriv i a)))
    rw [padMat_add, padMat_smul, padMat_smul, padMat_add, pureState_padVec, ketBra_padVec,
      ketBra_padVec]

/-- `M.zeroPad hd` has the exact same QFIM as `M`. -/
theorem zeroPad_qfim (M : MetrologyModel d₀ r s) (hd : d₀ ≤ d) :
    (M.zeroPad hd).qfim = M.qfim := by
  ext i j
  rw [qfim_apply, qfim_apply, M.zeroPad_densityMatrix hd]
  change (padMat d M.densityMatrix * padMat d (M.sld i) * padMat d (M.sld j)).trace.re = _
  rw [padMat_mul hd, padMat_mul hd, trace_padMat hd]

/-- `M.zeroPad hd` satisfies PCC iff `M` satisfies PCC. -/
theorem zeroPad_pcc_iff (M : MetrologyModel d₀ r s) (hd : d₀ ≤ d) :
    (M.zeroPad hd).SatisfiesPCC ↔ M.SatisfiesPCC := by
  rw [satisfiesPCC_iff, satisfiesPCC_iff]
  refine forall_congr' fun i ↦ forall_congr' fun j ↦ forall_congr' fun a ↦ forall_congr' fun b ↦ ?_
  rw [matComm_eq_sub, matComm_eq_sub]
  change braKet (padVec d (M.eigvec a))
      (padMat d (M.sld i) * padMat d (M.sld j) - padMat d (M.sld j) * padMat d (M.sld i))
      (padVec d (M.eigvec b)) = 0 ↔ _
  rw [padMat_mul hd, padMat_mul hd, ← padMat_sub, braKet_padVec_padMat hd]
  have hpb : projVec hd (padVec d (M.eigvec b)) = M.eigvec b := by
    ext k; simp [projVec, padVec]
  rw [hpb]

/-- Outcome optimality on `M.zeroPad hd` reduces to outcome optimality of `projVec hd w` on `M`. -/
theorem zeroPad_isOutcomeOptimal_iff (M : MetrologyModel d₀ r s) (hd : d₀ ≤ d)
    (w : EuclideanSpace ℂ (Fin d)) :
    (M.zeroPad hd).IsOutcomeOptimal w ↔ M.IsOutcomeOptimal (projVec hd w) := by
  rw [simultaneous_hollowization_theorem, simultaneous_hollowization_theorem]
  have hW : ∀ (i j : Fin s) (a b : Fin r),
      braKet w ((M.zeroPad hd).wOp i j a b) w =
        braKet (projVec hd w) (M.wOp i j a b) (projVec hd w) := by
    intro i j a b
    have hmat : (M.zeroPad hd).wOp i j a b = padMat d (M.wOp i j a b) := by
      rw [wOp_eq_sub, wOp_eq_sub, outerProd_eq_ketBra, outerProd_eq_ketBra]
      change padMat d (M.sld i) * ketBra (padVec d (M.eigvec a)) (padVec d (M.eigvec b)) *
        padMat d (M.sld j) -
        padMat d (M.sld j) * ketBra (padVec d (M.eigvec a)) (padVec d (M.eigvec b)) *
        padMat d (M.sld i) = _
      rw [ketBra_padVec, padMat_mul hd, padMat_mul hd, padMat_mul hd, padMat_mul hd, ← padMat_sub]
    rw [hmat, braKet_padMat hd]
  have hM : ∀ (i : Fin s) (a b : Fin r),
      braKet w ((M.zeroPad hd).mOp i a b) w =
        braKet (projVec hd w) (M.mOp i a b) (projVec hd w) := by
    intro i a b
    have hmat : (M.zeroPad hd).mOp i a b = padMat d (M.mOp i a b) := by
      rw [mOp_eq_matComm, mOp_eq_matComm, matComm_eq_sub, matComm_eq_sub,
        outerProd_eq_ketBra, outerProd_eq_ketBra]
      change padMat d (M.sld i) * ketBra (padVec d (M.eigvec a)) (padVec d (M.eigvec b)) -
        ketBra (padVec d (M.eigvec a)) (padVec d (M.eigvec b)) * padMat d (M.sld i) = _
      rw [ketBra_padVec, padMat_mul hd, padMat_mul hd, ← padMat_sub]
    rw [hmat, braKet_padMat hd]
  simp_rw [hW, hM]

/-- **Dilation-invariance of QCRB non-saturability**: zero-padding a model into any larger Hilbert
space `ℂ^d` (`d₀ ≤ d`) never makes an unsaturable QCRB saturable. -/
theorem not_saturable_zeroPad_of_not_saturable (M : MetrologyModel d₀ r s) (hd : d₀ ≤ d)
    (hnsat : ¬ M.IsQCRBSaturable) : ¬ (M.zeroPad hd).IsQCRBSaturable := by
  intro hsat
  apply hnsat
  rw [isQCRBSaturable_iff] at hsat ⊢
  rcases hsat with ⟨k, P, hP⟩
  have hsum : ∑ ω : Fin k, Cslib.Quantum.pureState (projVec hd (P.vec ω)) = 1 := by
    ext i j
    have hij := congrFun (congrFun P.sum_pureState
      ⟨i.1, lt_of_lt_of_le i.2 hd⟩) ⟨j.1, lt_of_lt_of_le j.2 hd⟩
    simp only [Matrix.sum_apply, Cslib.Quantum.pureState_apply, projVec] at hij ⊢
    by_cases heq : i = j
    · subst heq; simpa [Matrix.one_apply] using hij
    · have hne : (⟨i.1, lt_of_lt_of_le i.2 hd⟩ : Fin d) ≠ ⟨j.1, lt_of_lt_of_le j.2 hd⟩ :=
        fun h ↦ heq (Fin.ext (congrArg (Fin.val : Fin d → ℕ) h))
      simpa [Matrix.one_apply_ne heq, Matrix.one_apply_ne hne] using hij
  refine ⟨k, ⟨fun ω ↦ projVec hd (P.vec ω), hsum⟩, (M.isOptimalRankOnePOVM_iff _).mpr fun ω ↦ ?_⟩
  exact (M.zeroPad_isOutcomeOptimal_iff hd (P.vec ω)).mp ((isOptimalRankOnePOVM_iff _ P).mp hP ω)

/-- `padHerm d` maps `M.hollowSubspace` onto `(M.zeroPad hd).hollowSubspace`. -/
theorem zeroPad_hollowSubspace_eq_map (M : MetrologyModel d₀ r s) (hd : d₀ ≤ d) :
    (M.zeroPad hd).hollowSubspace = Submodule.map (padHerm d) M.hollowSubspace := by
  have hsigma : ∀ β : SupportBasisIdx r,
      (M.zeroPad hd).sigmaBasis β = padMat d (M.sigmaBasis β) := fun β ↦ by
    cases β with
    | diag a =>
      rw [sigmaBasis_diag, sigmaBasis_diag]; exact ketBra_padVec d _ _
    | sym a b hab =>
      rw [sigmaBasis_sym _ hab, sigmaBasis_sym _ hab, padMat_add]
      exact congrArg₂ (· + ·) (ketBra_padVec d _ _) (ketBra_padVec d _ _)
    | antisym a b hab =>
      rw [sigmaBasis_antisym _ hab, sigmaBasis_antisym _ hab, padMat_smul, padMat_sub]
      congr 1
      exact congrArg₂ (· - ·) (ketBra_padVec d _ _) (ketBra_padVec d _ _)
  have hwHerm : ∀ i j β, (M.zeroPad hd).wHerm i j β = padHerm d (M.wHerm i j β) := fun i j β ↦ by
    apply Subtype.ext
    rw [coe_wHerm]
    have hpad : ((padHerm d (M.wHerm i j β)) : Matrix (Fin d) (Fin d) ℂ) =
        padMat d (Complex.I • M.wAntiHerm i j β) := by
      simp [padHerm]
    rw [hpad, padMat_smul]
    congr 1
    rw [wAntiHerm_eq_sub, wAntiHerm_eq_sub, hsigma]
    change padMat d (M.sld i) * padMat d (M.sigmaBasis β) * padMat d (M.sld j) -
      padMat d (M.sld j) * padMat d (M.sigmaBasis β) * padMat d (M.sld i) = _
    rw [padMat_mul hd, padMat_mul hd, padMat_mul hd, padMat_mul hd, ← padMat_sub]
  have hmHerm : ∀ i β, (M.zeroPad hd).mHerm i β = padHerm d (M.mHerm i β) := fun i β ↦ by
    apply Subtype.ext
    rw [coe_mHerm]
    have hpad : ((padHerm d (M.mHerm i β)) : Matrix (Fin d) (Fin d) ℂ) =
        padMat d (Complex.I • M.mAntiHerm i β) := by
      simp [padHerm]
    rw [hpad, padMat_smul]
    congr 1
    rw [mAntiHerm_eq_matComm, mAntiHerm_eq_matComm, matComm_eq_sub, matComm_eq_sub, hsigma]
    change padMat d (M.sigmaBasis β) * padMat d (M.sld i) -
      padMat d (M.sld i) * padMat d (M.sigmaBasis β) = _
    rw [padMat_mul hd, padMat_mul hd, ← padMat_sub]
  rw [hollowSubspace_eq_span, hollowSubspace_eq_span, Submodule.map_span]
  congr 1
  ext X
  simp only [Set.mem_image, Set.mem_union, Set.mem_range, Prod.exists]
  constructor
  · rintro (⟨i, j, β, rfl⟩ | ⟨i, β, rfl⟩)
    · exact ⟨M.wHerm i j β, Or.inl ⟨i, j, β, rfl⟩, (hwHerm i j β).symm⟩
    · exact ⟨M.mHerm i β, Or.inr ⟨i, β, rfl⟩, (hmHerm i β).symm⟩
  · rintro ⟨Y, (⟨i, j, β, rfl⟩ | ⟨i, β, rfl⟩), rfl⟩
    · exact Or.inl ⟨i, j, β, hwHerm i j β⟩
    · exact Or.inr ⟨i, β, hmHerm i β⟩

/-- **Invariance of `dim_ℝ 𝒱` under zero-padding**:
`dim_ℝ (M.zeroPad hd).hollowSubspace = dim_ℝ M.hollowSubspace`. -/
theorem zeroPad_finrank_hollowSubspace (M : MetrologyModel d₀ r s) (hd : d₀ ≤ d) :
    Module.finrank ℝ (M.zeroPad hd).hollowSubspace = Module.finrank ℝ M.hollowSubspace := by
  rw [M.zeroPad_hollowSubspace_eq_map hd]
  exact (Submodule.equivMapOfInjective (padHerm d) (padHerm_injective hd)
    M.hollowSubspace).finrank_eq.symm

/-- Exact formula for `hollowDimN` under zero-padding. -/
theorem zeroPad_hollowDimN (M : MetrologyModel d₀ r s) (hd : d₀ ≤ d) :
    (M.zeroPad hd).hollowDimN = d ^ 2 - Module.finrank ℝ M.hollowSubspace - 1 := by
  rw [hollowDimN_eq]
  have hsum := (M.zeroPad hd).finrank_hollowSubspace_add_hollowOrtho
  rw [M.zeroPad_finrank_hollowSubspace hd] at hsum
  omega

end MetrologyModel

/-! ### Exact `d₀ = 4, r = 3, s = 2` Counterexample Model -/

/-- First integer real symmetric SLD `L₁` of the `d₀ = 4, r = 3, s = 2` counterexample. -/
private def ceL1 : Matrix (Fin 4) (Fin 4) ℂ :=
  !![1, 0, 0, 1;
     0, 0, 0, 1;
     0, 0, -3, 1;
     1, 1, 1, 0]

/-- Second integer real symmetric SLD `L₂` of the `d₀ = 4, r = 3, s = 2` counterexample. -/
private def ceL2 : Matrix (Fin 4) (Fin 4) ℂ :=
  !![0, 1, 1, 0;
     1, 0, 1, -1;
     1, 1, 0, -4;
     0, -1, -4, 0]

private theorem ceL1_isHermitian : ceL1.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [ceL1]

private theorem ceL2_isHermitian : ceL2.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [ceL2]

/-- Base counterexample `MetrologyModel 4 3 2` with distinct positive eigenvalues
`(1/2, 1/3, 1/6)`, standard basis eigenstates `|e_0⟩, |e_1⟩, |e_2⟩`, and integer real symmetric
SLDs `L₁, L₂` satisfying exact PCC, non-singular QFIM (`det = 14`), `IsCanonicalSLD`, and
`HasSpectralDerivatives`, while admitting no optimal rank-one POVM. -/
def counterexampleBase : MetrologyModel 4 3 2 where
  prob := ![1 / 2, 1 / 3, 1 / 6]
  prob_pos a := by fin_cases a <;> norm_num
  sum_prob := by rw [Fin.sum_univ_three]; norm_num
  eigvec a := EuclideanSpace.single ⟨a.1, by omega⟩ (1 : ℂ)
  orthonormal_eigvec := by
    refine ⟨fun a ↦ by simp, fun a b hab ↦ ?_⟩
    have hne : (⟨a.1, by omega⟩ : Fin 4) ≠ ⟨b.1, by omega⟩ :=
      fun h ↦ hab (Fin.ext (congrArg (Fin.val : Fin 4 → ℕ) h))
    simp [EuclideanSpace.inner_single_left, hne]
  sld := ![ceL1, ceL2]
  sld_isHermitian i := by
    fin_cases i
    · exact ceL1_isHermitian
    · exact ceL2_isHermitian

/-- Helper for evaluating `braKet (EuclideanSpace.single i 1) A v`. -/
private theorem braKet_single_left {n : ℕ} (i : Fin n) (A : Matrix (Fin n) (Fin n) ℂ)
    (v : EuclideanSpace ℂ (Fin n)) :
    braKet (EuclideanSpace.single i (1 : ℂ)) A v = (A *ᵥ v.ofLp) i := by
  rw [braKet_eq_inner_mulVec, EuclideanSpace.inner_single_left]
  simp

/-- Helper for evaluating `braKet (EuclideanSpace.single i 1) A (EuclideanSpace.single j 1)`. -/
private theorem braKet_single_single {n : ℕ} (i j : Fin n) (A : Matrix (Fin n) (Fin n) ℂ) :
    braKet (EuclideanSpace.single i (1 : ℂ)) A (EuclideanSpace.single j (1 : ℂ)) = A i j := by
  rw [braKet_single_left, mulVec, dotProduct]
  rw [Finset.sum_eq_single j]
  · simp
  · intro k _ hk; simp [hk]
  · intro h; exact absurd (Finset.mem_univ j) h

/-- Eigenvalues of `counterexampleBase` are pairwise distinct. -/
theorem counterexampleBase_prob_injective : Function.Injective counterexampleBase.prob := by
  intro a b h
  fin_cases a <;> fin_cases b <;> simp [counterexampleBase] at h ⊢

/-- `counterexampleBase` satisfies the canonical SLD condition `L_i^{kk} = 0`. -/
theorem counterexampleBase_isCanonicalSLD : counterexampleBase.IsCanonicalSLD := by
  rw [MetrologyModel.isCanonicalSLD_iff]
  intro i
  have hker : counterexampleBase.kernelProj =
      !![0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 1] := by
    ext p q
    rw [MetrologyModel.kernelProj_eq_one_sub, MetrologyModel.supportProj_eq_sum]
    simp only [Matrix.sub_apply, counterexampleBase, Fin.sum_univ_three]
    fin_cases p <;> fin_cases q <;> simp
  rw [MetrologyModel.sldKK_eq_mul, hker]
  fin_cases i
  · ext p q
    simp only [counterexampleBase, ceL1, Matrix.mul_apply, Fin.sum_univ_four]
    fin_cases p <;> fin_cases q <;> simp
  · ext p q
    simp only [counterexampleBase, ceL2, Matrix.mul_apply, Fin.sum_univ_four]
    fin_cases p <;> fin_cases q <;> simp

/-- Explicit `HasSpectralDerivatives` witnessing that `counterexampleBase` arises from a smooth
parameterized density matrix family `(L_i ρ + ρ L_i) / 2 = ∂_i ρ`. -/
def counterexampleBase_hasSpectralDerivatives :
    MetrologyModel.HasSpectralDerivatives counterexampleBase where
  probDeriv := ![![1 / 2, 0, -1 / 2], ![0, 0, 0]]
  eigvecDeriv i a := match i, a with
    | ⟨0, _⟩, _ => WithLp.toLp 2 ![0, 0, 0, (1 / 2 : ℂ)]
    | ⟨1, _⟩, ⟨0, _⟩ => WithLp.toLp 2 ![0, (5 / 2 : ℂ), 1, 0]
    | ⟨1, _⟩, ⟨1, _⟩ => WithLp.toLp 2 ![(-5 / 2 : ℂ), 0, (3 / 2 : ℂ), (-1 / 2 : ℂ)]
    | ⟨1, _⟩, ⟨2, _⟩ => WithLp.toLp 2 ![(-1 : ℂ), (-3 / 2 : ℂ), 0, (-2 : ℂ)]
  sum_probDeriv i := by
    fin_cases i <;> rw [Fin.sum_univ_three] <;> norm_num
  orth_deriv i a b := by
    simp only [inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_four, Pi.star_apply,
      counterexampleBase]
    fin_cases i <;> fin_cases a <;> fin_cases b <;> simp <;> ring
  sld_eq i := by
    have hrho : counterexampleBase.densityMatrix =
        !![(1 / 2 : ℂ), 0, 0, 0;
           0, (1 / 3 : ℂ), 0, 0;
           0, 0, (1 / 6 : ℂ), 0;
           0, 0, 0, 0] := by
      ext p q
      rw [MetrologyModel.densityMatrix_eq_sum]
      simp only [counterexampleBase, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
        Cslib.Quantum.pureState_apply, Fin.sum_univ_three]
      fin_cases p <;> fin_cases q <;> simp
    rw [hrho]
    fin_cases i
    · ext p q
      simp only [counterexampleBase, ceL1, Matrix.smul_apply, Matrix.add_apply, Matrix.mul_apply,
        Matrix.sum_apply, Cslib.Quantum.pureState_apply, ketBra_apply, smul_eq_mul,
        Fin.sum_univ_three, Fin.sum_univ_four]
      fin_cases p <;> fin_cases q <;> norm_num
    · ext p q
      simp only [counterexampleBase, ceL2, Matrix.smul_apply, Matrix.add_apply, Matrix.mul_apply,
        Matrix.sum_apply, Cslib.Quantum.pureState_apply, ketBra_apply, smul_eq_mul,
        Fin.sum_univ_three, Fin.sum_univ_four]
      fin_cases p <;> fin_cases q <;> norm_num

/-- Exact QFIM of `counterexampleBase`: `F^Q = [[3, -1], [-1, 5]]`. -/
theorem counterexampleBase_qfim :
    counterexampleBase.qfim = !![(3 : ℝ), -1; -1, 5] := by
  have hrho : counterexampleBase.densityMatrix =
      !![(1 / 2 : ℂ), 0, 0, 0;
         0, (1 / 3 : ℂ), 0, 0;
         0, 0, (1 / 6 : ℂ), 0;
         0, 0, 0, 0] := by
    ext p q
    rw [MetrologyModel.densityMatrix_eq_sum]
    simp only [counterexampleBase, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      Cslib.Quantum.pureState_apply, Fin.sum_univ_three]
    fin_cases p <;> fin_cases q <;> simp
  ext i j
  rw [MetrologyModel.qfim_apply, hrho]
  simp only [counterexampleBase, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;> simp [ceL1, ceL2] <;> norm_num

/-- The QFIM of `counterexampleBase` is non-singular (`det F^Q = 14 ≠ 0`). -/
theorem counterexampleBase_qfim_det : counterexampleBase.qfim.det = 14 := by
  rw [counterexampleBase_qfim, Matrix.det_fin_two]
  norm_num

/-- `counterexampleBase` satisfies the Partial Commutativity Condition (PCC). -/
theorem counterexampleBase_pcc : counterexampleBase.SatisfiesPCC := by
  rw [MetrologyModel.satisfiesPCC_iff]
  intro i j a b
  change braKet (EuclideanSpace.single ⟨a.1, by omega⟩ (1 : ℂ))
      (matComm (counterexampleBase.sld i) (counterexampleBase.sld j))
      (EuclideanSpace.single ⟨b.1, by omega⟩ (1 : ℂ)) = 0
  rw [braKet_single_single, matComm_eq_sub]
  fin_cases i <;> fin_cases j
  · simp
  · simp only [counterexampleBase, Matrix.sub_apply, Matrix.mul_apply, ceL1, ceL2,
    Fin.sum_univ_four]
    fin_cases a <;> fin_cases b <;> norm_num
  · simp only [counterexampleBase, Matrix.sub_apply, Matrix.mul_apply, ceL1, ceL2,
    Fin.sum_univ_four]
    fin_cases a <;> fin_cases b <;> norm_num
  · simp

/-- Elementary algebraic proof that every optimal outcome vector `π` of `counterexampleBase`
vanishes (`π = 0`). -/
theorem counterexampleBase_optimal_eq_zero (π : EuclideanSpace ℂ (Fin 4))
    (hopt : counterexampleBase.IsOutcomeOptimal π) : π = 0 := by
  let z0 : ℂ := π.ofLp 0
  let z1 : ℂ := π.ofLp 1
  let z2 : ℂ := π.ofLp 2
  let z3 : ℂ := π.ofLp 3
  have hL1 : ∀ a : Fin 3, braKet (counterexampleBase.eigvec a) (counterexampleBase.sld 0) π =
      match a with
      | ⟨0, _⟩ => z0 + z3
      | ⟨1, _⟩ => z3
      | ⟨2, _⟩ => -3 * z2 + z3 := fun a ↦ by
    change braKet (EuclideanSpace.single ⟨a.1, by omega⟩ (1 : ℂ)) ceL1 π = _
    rw [braKet_single_left]
    simp only [mulVec, dotProduct, ceL1, Fin.sum_univ_four, z0, z2, z3]
    fin_cases a <;> simp
  have hL2 : ∀ a : Fin 3, braKet (counterexampleBase.eigvec a) (counterexampleBase.sld 1) π =
      match a with
      | ⟨0, _⟩ => z1 + z2
      | ⟨1, _⟩ => z0 + z2 - z3
      | ⟨2, _⟩ => z0 + z1 - 4 * z3 := fun a ↦ by
    change braKet (EuclideanSpace.single ⟨a.1, by omega⟩ (1 : ℂ)) ceL2 π = _
    rw [braKet_single_left]
    simp only [mulVec, dotProduct, ceL2, Fin.sum_univ_four, z0, z1, z2, z3]
    fin_cases a <;> simp <;> ring
  have hψ : ∀ a : Fin 3, ⟪counterexampleBase.eigvec a, π⟫_ℂ =
      match a with
      | ⟨0, _⟩ => z0
      | ⟨1, _⟩ => z1
      | ⟨2, _⟩ => z2 := fun a ↦ by
    change ⟪EuclideanSpace.single ⟨a.1, by omega⟩ (1 : ℂ), π⟫_ℂ = _
    rw [EuclideanSpace.inner_single_left]
    fin_cases a <;> simp [z0, z1, z2]
  have hz_all : z0 = 0 ∧ z1 = 0 ∧ z2 = 0 ∧ z3 = 0 := by
    by_cases hp : counterexampleBase.outcomeProb π = 0
    · -- Null case: z0 = z1 = z2 = 0, and u₁ = (z3, z3, z3), u₂ = (0, -z3, -4 z3)
      have hz012 := (counterexampleBase.outcomeProb_eq_zero_iff π).mp hp
      have hz0 : z0 = 0 := by
        have h := hz012 0
        rw [← inner_conj_symm (𝕜 := ℂ), hψ 0] at h
        exact star_eq_zero.mp h
      have hz1 : z1 = 0 := by
        have h := hz012 1
        rw [← inner_conj_symm (𝕜 := ℂ), hψ 1] at h
        exact star_eq_zero.mp h
      have hz2 : z2 = 0 := by
        have h := hz012 2
        rw [← inner_conj_symm (𝕜 := ℂ), hψ 2] at h
        exact star_eq_zero.mp h
      have hnull := (counterexampleBase.isOutcomeOptimal_iff_of_prob_eq_zero hp).mp hopt
      rcases hnull with ⟨u, hu⟩
      rcases hu 0 with ⟨c1, hc1⟩
      rcases hu 1 with ⟨c2, hc2⟩
      have h10 : z3 = (c1 : ℂ) * u 0 := by
        have h := hc1 0; rw [hL1 0] at h; simpa [hz0] using h
      have h11 : z3 = (c1 : ℂ) * u 1 := by
        have h := hc1 1; rw [hL1 1] at h; simpa using h
      have h20 : (0 : ℂ) = (c2 : ℂ) * u 0 := by
        have h := hc2 0; rw [hL2 0] at h; simpa [hz1, hz2] using h
      have h21 : -z3 = (c2 : ℂ) * u 1 := by
        have h := hc2 1; rw [hL2 1] at h; simpa [hz0, hz2] using h
      have hz3 : z3 = 0 := by
        by_contra hz3_ne
        have hc1_ne : (c1 : ℂ) ≠ 0 := fun h0 ↦ hz3_ne (by rw [h10, h0, zero_mul])
        have hu0 : u 0 = u 1 := mul_left_cancel₀ hc1_ne (h10.symm.trans h11)
        have hneg : -z3 = 0 := by rw [h21, ← hu0, ← h20]
        exact hz3_ne (neg_eq_zero.mp hneg)
      exact ⟨hz0, hz1, hz2, hz3⟩
    · -- Regular case: ⟨ψ_a | L_i | π⟩ = ξ_i ⟨ψ_a | π⟩ with ξ_i ∈ ℝ
      have hreg := (counterexampleBase.isOutcomeOptimal_iff_of_prob_ne_zero hp).mp hopt
      rw [counterexampleBase.outcomeCFIM_eq_outcomeQFIM_iff π hp] at hreg
      obtain ⟨ξ0, hξ0⟩ := hreg 0
      obtain ⟨ξ1, hξ1⟩ := hreg 1
      let t : ℂ := (ξ0 : ℂ)
      let s : ℂ := (ξ1 : ℂ)
      have h1 : ∀ a : Fin 3, braKet (counterexampleBase.eigvec a) (counterexampleBase.sld 0) π =
          t * ⟪counterexampleBase.eigvec a, π⟫_ℂ := fun a ↦ by
        have h := congrArg star (hξ0 a)
        rw [star_braKet_of_isHermitian (counterexampleBase.sld_isHermitian 0), star_mul',
          Complex.star_def, Complex.conj_ofReal, inner_conj_symm] at h
        exact h
      have h2 : ∀ a : Fin 3, braKet (counterexampleBase.eigvec a) (counterexampleBase.sld 1) π =
          s * ⟪counterexampleBase.eigvec a, π⟫_ℂ := fun a ↦ by
        have h := congrArg star (hξ1 a)
        rw [star_braKet_of_isHermitian (counterexampleBase.sld_isHermitian 1), star_mul',
          Complex.star_def, Complex.conj_ofReal, inner_conj_symm] at h
        exact h
      have eq10 : z0 + z3 = t * z0 := by simpa [hL1 0, hψ 0] using h1 0
      have eq11 : z3 = t * z1 := by simpa [hL1 1, hψ 1] using h1 1
      have eq12 : -3 * z2 + z3 = t * z2 := by simpa [hL1 2, hψ 2] using h1 2
      have eq20 : z1 + z2 = s * z0 := by simpa [hL2 0, hψ 0] using h2 0
      have eq21 : z0 + z2 - z3 = s * z1 := by simpa [hL2 1, hψ 1] using h2 1
      have eq22 : z0 + z1 - 4 * z3 = s * z2 := by simpa [hL2 2, hψ 2] using h2 2
      have hnz : ¬ (z0 = 0 ∧ z1 = 0 ∧ z2 = 0) := by
        rintro ⟨h0, h1', h2'⟩
        apply hp
        rw [counterexampleBase.outcomeProb_eq_zero_iff]
        intro a
        rw [← inner_conj_symm (𝕜 := ℂ), hψ a]
        fin_cases a <;> simp [h0, h1', h2']
      exfalso
      by_cases hz3 : z3 = 0
      · rw [hz3] at eq10 eq11 eq12 eq21 eq22
        have h0_or : t = 1 ∨ z0 = 0 := by
          have : (t - 1) * z0 = 0 := by linear_combination -eq10
          rcases mul_eq_zero.mp this with ht | hz
          · exact Or.inl (sub_eq_zero.mp ht)
          · exact Or.inr hz
        have h1_or : t = 0 ∨ z1 = 0 := mul_eq_zero.mp eq11.symm
        have h2_or : t = -3 ∨ z2 = 0 := by
          have : (t + 3) * z2 = 0 := by linear_combination -eq12
          rcases mul_eq_zero.mp this with ht | hz
          · exact Or.inl (by linear_combination ht)
          · exact Or.inr hz
        rcases h0_or with ht1 | hz0
        · rw [ht1] at h1_or h2_or
          have hz1 : z1 = 0 := h1_or.resolve_left (by norm_num)
          have hz2 : z2 = 0 := h2_or.resolve_left (by norm_num)
          have hz0 : z0 = 0 := by linear_combination eq21 - hz2 + s * hz1
          exact hnz ⟨hz0, hz1, hz2⟩
        · rcases h1_or with ht0 | hz1
          · rw [ht0] at h2_or
            have hz2 : z2 = 0 := h2_or.resolve_left (by norm_num)
            have hz1 : z1 = 0 := by linear_combination eq20 - hz2 + s * hz0
            exact hnz ⟨hz0, hz1, hz2⟩
          · have hz2 : z2 = 0 := by linear_combination eq20 - hz1 + s * hz0
            exact hnz ⟨hz0, hz1, hz2⟩
      · have htm1 : (t - 1) * z0 = z3 := by linear_combination -eq10
        have ht0 : t * z1 = z3 := eq11.symm
        have htp3 : (t + 3) * z2 = z3 := by linear_combination -eq12
        have htm1_ne : t - 1 ≠ 0 := fun h ↦ hz3 (by rw [← htm1, h, zero_mul])
        have ht0_ne : t ≠ 0 := fun h ↦ hz3 (by rw [← ht0, h, zero_mul])
        have htp3_ne : t + 3 ≠ 0 := fun h ↦ hz3 (by rw [← htp3, h, zero_mul])
        have hz0_eq : z0 = z3 / (t - 1) := eq_div_of_mul_eq htm1_ne (by linear_combination htm1)
        have hz1_eq : z1 = z3 / t := eq_div_of_mul_eq ht0_ne (by linear_combination ht0)
        have hz2_eq : z2 = z3 / (t + 3) := eq_div_of_mul_eq htp3_ne (by linear_combination htp3)
        have helim1 : z1 ^ 2 + z1 * z2 - z0 ^ 2 - z0 * z2 + z0 * z3 = 0 := by
          linear_combination z1 * eq20 - z0 * eq21
        have helim2 : z1 * z2 + z2 ^ 2 - z0 ^ 2 - z0 * z1 + 4 * z0 * z3 = 0 := by
          linear_combination z2 * eq20 - z0 * eq22
        rw [hz0_eq, hz1_eq, hz2_eq] at helim1 helim2
        field_simp [htm1_ne, ht0_ne, htp3_ne] at helim1 helim2
        have hP1 : (t ^ 4 + 2 * t ^ 3 - 6 * t ^ 2 - 4 * t + 3) * z3 ^ 2 = 0 := by
          linear_combination helim1
        have hP2 : (4 * t ^ 4 + 20 * t ^ 3 - 52 * t + 12) * z3 ^ 2 = 0 := by
          linear_combination helim2
        have hdiff : (12 : ℂ) * t * (t + 3) * (t - 1) * z3 ^ 2 = 0 := by
          linear_combination hP2 - 4 * hP1
        have hne : (12 : ℂ) * t * (t + 3) * (t - 1) * z3 ^ 2 ≠ 0 := by
          exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) ht0_ne) htp3_ne)
            htm1_ne) (pow_ne_zero 2 hz3)
        exact hne hdiff
  ext k
  fin_cases k <;> simp [z0, z1, z2, z3] at hz_all ⊢ <;> tauto

/-- `counterexampleBase` is NOT QCRB-saturable by any rank-one POVM. -/
theorem counterexampleBase_not_saturable : ¬ counterexampleBase.IsQCRBSaturable := by
  rw [MetrologyModel.isQCRBSaturable_iff]
  rintro ⟨k, P, hP⟩
  have hall0 : ∀ ω : Fin k, P.vec ω = 0 := fun ω ↦
    counterexampleBase_optimal_eq_zero (P.vec ω)
      ((counterexampleBase.isOptimalRankOnePOVM_iff P).mp hP ω)
  have h1 := congrFun (congrFun P.sum_pureState 0) 0
  simp only [Matrix.sum_apply, Cslib.Quantum.pureState_apply, Matrix.one_apply_eq] at h1
  have h0 : (∑ ω : Fin k, (P.vec ω).ofLp 0 * star ((P.vec ω).ofLp 0)) = 0 :=
    Finset.sum_eq_zero fun ω _ ↦ by simp [hall0 ω]
  rw [h0] at h1
  norm_num at h1

/-- Solve the 15-equation complex linear system forcing `M` to be a scalar matrix `M 3 3 • 1`. -/
private theorem solve_hollowOrtho_complex (M : Matrix (Fin 4) (Fin 4) ℂ)
    (hm1_00 : -M 0 3 + M 3 0 = 0) (hm1_11 : -M 1 3 + M 3 1 = 0) (hm1_22 : -M 2 3 + M 3 2 = 0)
    (hm1_01 : M 0 1 - M 0 3 + M 3 1 = 0) (hm1_02 : 4 * M 0 2 - M 0 3 + M 3 2 = 0)
    (hm1_10 : -M 1 0 - M 1 3 + M 3 0 = 0) (hm1_12 : 3 * M 1 2 - M 1 3 + M 3 2 = 0)
    (hm1_20 : -4 * M 2 0 - M 2 3 + M 3 0 = 0) (hm1_21 : -3 * M 2 1 - M 2 3 + M 3 1 = 0)
    (hm2_01 : -M 0 0 - M 0 2 + M 0 3 + M 1 1 + M 2 1 = 0)
    (hm2_02 : -M 0 0 - M 0 1 + 4 * M 0 3 + M 1 2 + M 2 2 = 0)
    (hm2_12 : M 0 2 - M 1 0 - M 1 1 + 4 * M 1 3 + M 2 2 - M 3 2 = 0)
    (hw_01 : M 0 0 + M 0 2 - M 0 3 - M 1 3 - M 2 3 + M 3 0 + M 3 2 - M 3 3 = 0)
    (hw_12 : 3 * M 0 2 - M 0 3 + 3 * M 2 2 - M 2 3 + M 3 0 + M 3 1 - 3 * M 3 2 - 3 * M 3 3 = 0)
    (hw_02 : M 0 0 + M 0 1 - 4 * M 0 3 + 3 * M 1 2 - M 1 3 + 3 * M 2 2 - M 2 3 + M 3 0 + M 3 1 -
      4 * M 3 3 = 0) :
    ∀ p q : Fin 4, M p q = if p = q then M 3 3 else 0 := by
  have h30 : M 3 0 = M 0 3 := by linear_combination hm1_00
  have h31 : M 3 1 = M 1 3 := by linear_combination hm1_11
  have h32 : M 3 2 = M 2 3 := by linear_combination hm1_22
  have h01 : M 0 1 = M 0 3 - M 1 3 := by linear_combination hm1_01 - hm1_11
  have h10 : M 1 0 = M 0 3 - M 1 3 := by linear_combination -hm1_10 + hm1_00
  have h02 : 4 * M 0 2 = M 0 3 - M 2 3 := by linear_combination hm1_02 - hm1_22
  have h20 : 4 * M 2 0 = M 0 3 - M 2 3 := by linear_combination -hm1_20 + hm1_00
  have h12 : 3 * M 1 2 = M 1 3 - M 2 3 := by linear_combination hm1_12 - hm1_22
  have h21 : 3 * M 2 1 = M 1 3 - M 2 3 := by linear_combination -hm1_21 + hm1_11
  have r10 : 12 * (M 1 1 - M 0 0) + 9 * M 0 3 + 4 * M 1 3 - M 2 3 = 0 := by
    linear_combination 12 * hm2_01 + 3 * h02 - 4 * h21
  have r11 : 3 * (M 2 2 - M 0 0) + 9 * M 0 3 + 4 * M 1 3 - M 2 3 = 0 := by
    linear_combination 3 * hm2_02 + 3 * h01 - h12
  have r12 : 4 * (M 2 2 - M 1 1) - 3 * M 0 3 + 20 * M 1 3 - 5 * M 2 3 = 0 := by
    linear_combination 4 * hm2_12 - h02 + 4 * h10 + 4 * h32
  have r13 : 4 * (M 0 0 - M 3 3) + M 0 3 - 4 * M 1 3 - M 2 3 = 0 := by
    linear_combination 4 * hw_01 - h02 - 4 * h30 - 4 * h32
  have r14 : 12 * (M 2 2 - M 3 3) + 3 * M 0 3 + 4 * M 1 3 - 19 * M 2 3 = 0 := by
    linear_combination 4 * hw_12 - 3 * h02 - 4 * h30 - 4 * h31 + 12 * h32
  have r15 : (M 0 0 - M 3 3) + 3 * (M 2 2 - M 3 3) - 2 * M 0 3 - 2 * M 2 3 = 0 := by
    linear_combination hw_02 - h01 - h12 - h30 - h31
  have hac : M 2 3 = M 0 3 := by linear_combination (4 * r15 - r13 - r14) / 12
  have h03 : M 0 3 = 0 := by linear_combination (4 * r11 + 3 * r13 - r14 - 12 * hac) / 48
  have h23 : M 2 3 = 0 := by linear_combination hac + h03
  have h13 : M 1 3 = 0 := by
    linear_combination (r10 + 3 * r12 - 4 * r11 + 36 * h03 + 12 * h23) / 48
  have h00 : M 0 0 = M 3 3 := by linear_combination (r13 - h03 + 4 * h13 + h23) / 4
  have h22 : M 2 2 = M 3 3 := by linear_combination (r14 - 3 * h03 - 4 * h13 + 19 * h23) / 12
  have h11 : M 1 1 = M 3 3 := by linear_combination (r10 - 9 * h03 - 4 * h13 + h23) / 12 + h00
  intro p q
  fin_cases p <;> fin_cases q <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, ↓reduceIte]
  · exact h00
  · linear_combination h01 + h03 - h13
  · linear_combination (h02 + h03 - h23) / 4
  · exact h03
  · linear_combination h10 + h03 - h13
  · exact h11
  · linear_combination (h12 + h13 - h23) / 3
  · exact h13
  · linear_combination (h20 + h03 - h23) / 4
  · linear_combination (h21 + h13 - h23) / 3
  · exact h22
  · exact h23
  · linear_combination h30 + h03
  · linear_combination h31 + h13
  · linear_combination h32 + h23

/-- Exact orthogonal complement characterization: `counterexampleBase.hollowOrtho = span {1}`. -/
theorem counterexampleBase_hollowOrtho_eq_span_one :
    counterexampleBase.hollowOrtho = Submodule.span ℝ {oneHerm 4} := by
  apply le_antisymm
  · intro X hX
    have hX_herm : (X : Matrix (Fin 4) (Fin 4) ℂ).IsHermitian := isHermitian_coe X
    rw [counterexampleBase.mem_hollowOrtho_iff] at hX
    rcases hX with ⟨hW, hM⟩
    have hM_tr : ∀ (i : Fin 2) (β : MetrologyModel.SupportBasisIdx 3),
        (counterexampleBase.mAntiHerm i β * (X : Matrix (Fin 4) (Fin 4) ℂ)).trace = 0 := by
      intro i β
      have hre : ⟪counterexampleBase.mHerm i β, X⟫_ℝ = 0 := hM i β
      rw [herm_inner_eq_re_trace_mul, counterexampleBase.coe_mHerm, Matrix.smul_mul,
        Matrix.trace_smul, smul_eq_mul, Complex.I_mul_re] at hre
      have him0 : (counterexampleBase.mAntiHerm i β * (X : Matrix (Fin 4) (Fin 4) ℂ)).trace.im =
          0 := neg_eq_zero.mp hre
      have hre0 : (counterexampleBase.mAntiHerm i β * (X : Matrix (Fin 4) (Fin 4) ℂ)).trace.re =
          0 := by
        have hst : star (counterexampleBase.mAntiHerm i β * (X : Matrix (Fin 4) (Fin 4) ℂ)).trace =
            -(counterexampleBase.mAntiHerm i β * (X : Matrix (Fin 4) (Fin 4) ℂ)).trace := by
          rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hX_herm.eq,
            counterexampleBase.mAntiHerm_isAntiHermitian i β, Matrix.mul_neg, Matrix.trace_neg,
            Matrix.trace_mul_comm]
        have hr := congrArg Complex.re hst
        simp only [Complex.star_def, Complex.conj_re, Complex.neg_re] at hr
        linarith
      exact Complex.ext (by simp [hre0]) (by simp [him0])
    have hW_tr : ∀ (β : MetrologyModel.SupportBasisIdx 3),
        (counterexampleBase.wAntiHerm 0 1 β * (X : Matrix (Fin 4) (Fin 4) ℂ)).trace = 0 := by
      intro β
      have hre : ⟪counterexampleBase.wHerm 0 1 β, X⟫_ℝ = 0 := hW 0 1 β
      rw [herm_inner_eq_re_trace_mul, counterexampleBase.coe_wHerm, Matrix.smul_mul,
        Matrix.trace_smul, smul_eq_mul, Complex.I_mul_re] at hre
      have him0 : (counterexampleBase.wAntiHerm 0 1 β * (X : Matrix (Fin 4) (Fin 4) ℂ)).trace.im =
          0 := neg_eq_zero.mp hre
      have hre0 : (counterexampleBase.wAntiHerm 0 1 β * (X : Matrix (Fin 4) (Fin 4) ℂ)).trace.re =
          0 := by
        have hst :
            star (counterexampleBase.wAntiHerm 0 1 β * (X : Matrix (Fin 4) (Fin 4) ℂ)).trace =
            -(counterexampleBase.wAntiHerm 0 1 β * (X : Matrix (Fin 4) (Fin 4) ℂ)).trace := by
          rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hX_herm.eq,
            counterexampleBase.wAntiHerm_isAntiHermitian 0 1 β, Matrix.mul_neg, Matrix.trace_neg,
            Matrix.trace_mul_comm]
        have hr := congrArg Complex.re hst
        simp only [Complex.star_def, Complex.conj_re, Complex.neg_re] at hr
        linarith
      exact Complex.ext (by simp [hre0]) (by simp [him0])
    have hM_op : ∀ (i : Fin 2) (a b : Fin 3),
        (counterexampleBase.mOp i a b * (X : Matrix (Fin 4) (Fin 4) ℂ)).trace = 0 := by
      intro i a b
      rcases lt_trichotomy a b with hab | rfl | hba
      · have h1 := hM_tr i (.sym a b hab)
        have h2 := hM_tr i (.antisym a b hab)
        rw [counterexampleBase.mAntiHerm_sym i hab, Matrix.neg_mul, Matrix.trace_neg, neg_eq_zero,
          add_mul, Matrix.trace_add] at h1
        rw [counterexampleBase.mAntiHerm_antisym i hab, Matrix.smul_mul, Matrix.trace_smul,
          smul_eq_mul, sub_mul, Matrix.trace_sub] at h2
        have hsub : (counterexampleBase.mOp i a b * (X : Matrix (Fin 4) (Fin 4) ℂ)).trace -
            (counterexampleBase.mOp i b a * (X : Matrix (Fin 4) (Fin 4) ℂ)).trace = 0 :=
          (mul_eq_zero.mp h2).resolve_left Complex.I_ne_zero
        have h2x : (2 : ℂ) * (counterexampleBase.mOp i a b * (X : Matrix (Fin 4) (Fin 4) ℂ)).trace =
            0 := by linear_combination h1 + hsub
        exact (mul_eq_zero.mp h2x).resolve_left (by norm_num)
      · have h1 := hM_tr i (.diag a)
        rw [counterexampleBase.mAntiHerm_diag, Matrix.neg_mul, Matrix.trace_neg, neg_eq_zero] at h1
        exact h1
      · have h1 := hM_tr i (.sym b a hba)
        have h2 := hM_tr i (.antisym b a hba)
        rw [counterexampleBase.mAntiHerm_sym i hba, Matrix.neg_mul, Matrix.trace_neg, neg_eq_zero,
          add_mul, Matrix.trace_add] at h1
        rw [counterexampleBase.mAntiHerm_antisym i hba, Matrix.smul_mul, Matrix.trace_smul,
          smul_eq_mul, sub_mul, Matrix.trace_sub] at h2
        have hsub : (counterexampleBase.mOp i b a * (X : Matrix (Fin 4) (Fin 4) ℂ)).trace -
            (counterexampleBase.mOp i a b * (X : Matrix (Fin 4) (Fin 4) ℂ)).trace = 0 :=
          (mul_eq_zero.mp h2).resolve_left Complex.I_ne_zero
        have h2x : (2 : ℂ) * (counterexampleBase.mOp i a b * (X : Matrix (Fin 4) (Fin 4) ℂ)).trace =
            0 := by linear_combination h1 - hsub
        exact (mul_eq_zero.mp h2x).resolve_left (by norm_num)
    have hW_op : ∀ (a b : Fin 3),
        (counterexampleBase.wOp 0 1 a b * (X : Matrix (Fin 4) (Fin 4) ℂ)).trace = 0 := by
      intro a b
      rcases lt_trichotomy a b with hab | rfl | hba
      · have h1 := hW_tr (.sym a b hab)
        have h2 := hW_tr (.antisym a b hab)
        rw [counterexampleBase.wAntiHerm_sym 0 1 hab, add_mul, Matrix.trace_add] at h1
        rw [counterexampleBase.wAntiHerm_antisym 0 1 hab, Matrix.smul_mul, Matrix.trace_smul,
          smul_eq_mul, sub_mul, Matrix.trace_sub] at h2
        have hsub : (counterexampleBase.wOp 0 1 a b * (X : Matrix (Fin 4) (Fin 4) ℂ)).trace -
            (counterexampleBase.wOp 0 1 b a * (X : Matrix (Fin 4) (Fin 4) ℂ)).trace = 0 :=
          (mul_eq_zero.mp h2).resolve_left (neg_ne_zero.mpr Complex.I_ne_zero)
        have h2x : (2 : ℂ) *
            (counterexampleBase.wOp 0 1 a b * (X : Matrix (Fin 4) (Fin 4) ℂ)).trace = 0 := by
          linear_combination h1 + hsub
        exact (mul_eq_zero.mp h2x).resolve_left (by norm_num)
      · simpa only [counterexampleBase.wAntiHerm_diag] using hW_tr (.diag a)
      · have h1 := hW_tr (.sym b a hba)
        have h2 := hW_tr (.antisym b a hba)
        rw [counterexampleBase.wAntiHerm_sym 0 1 hba, add_mul, Matrix.trace_add] at h1
        rw [counterexampleBase.wAntiHerm_antisym 0 1 hba, Matrix.smul_mul, Matrix.trace_smul,
          smul_eq_mul, sub_mul, Matrix.trace_sub] at h2
        have hsub : (counterexampleBase.wOp 0 1 b a * (X : Matrix (Fin 4) (Fin 4) ℂ)).trace -
            (counterexampleBase.wOp 0 1 a b * (X : Matrix (Fin 4) (Fin 4) ℂ)).trace = 0 :=
          (mul_eq_zero.mp h2).resolve_left (neg_ne_zero.mpr Complex.I_ne_zero)
        have h2x : (2 : ℂ) *
            (counterexampleBase.wOp 0 1 a b * (X : Matrix (Fin 4) (Fin 4) ℂ)).trace = 0 := by
          linear_combination h1 - hsub
        exact (mul_eq_zero.mp h2x).resolve_left (by norm_num)
    let M : Matrix (Fin 4) (Fin 4) ℂ := X.1
    have hM_comm : ∀ (i : Fin 2) (a b : Fin 3),
        (counterexampleBase.sld i * M - M * counterexampleBase.sld i)
          ⟨a.1, by omega⟩ ⟨b.1, by omega⟩ = 0 := by
      intro i a b
      have h := hM_op i b a
      rw [MetrologyModel.mOp_eq_matComm, matComm_eq_sub, sub_mul, Matrix.trace_sub] at h
      have ht1 : (counterexampleBase.sld i * counterexampleBase.outerProd b a * M).trace =
          (M * counterexampleBase.sld i) ⟨a.1, by omega⟩ ⟨b.1, by omega⟩ := by
        calc (counterexampleBase.sld i * counterexampleBase.outerProd b a * M).trace
            = (counterexampleBase.sld i * (counterexampleBase.outerProd b a * M)).trace := by
                rw [Matrix.mul_assoc]
          _ = (counterexampleBase.outerProd b a * M * counterexampleBase.sld i).trace := by
                rw [Matrix.trace_mul_comm]
          _ = (counterexampleBase.outerProd b a * (M * counterexampleBase.sld i)).trace := by
                rw [Matrix.mul_assoc]
          _ = (M * counterexampleBase.sld i) ⟨a.1, by omega⟩ ⟨b.1, by omega⟩ := by
                rw [MetrologyModel.outerProd_eq_ketBra, trace_ketBra_mul]
                exact braKet_single_single _ _ _
      have ht2 : (counterexampleBase.outerProd b a * counterexampleBase.sld i * M).trace =
          (counterexampleBase.sld i * M) ⟨a.1, by omega⟩ ⟨b.1, by omega⟩ := by
        rw [Matrix.mul_assoc, MetrologyModel.outerProd_eq_ketBra, trace_ketBra_mul]
        exact braKet_single_single _ _ _
      change (counterexampleBase.sld i * counterexampleBase.outerProd b a * M).trace -
          (counterexampleBase.outerProd b a * counterexampleBase.sld i * M).trace = 0 at h
      rw [ht1, ht2] at h
      simp only [Matrix.sub_apply]
      linear_combination -h
    have hM1 : ∀ a b : Fin 3, (ceL1 * M - M * ceL1) ⟨a.1, by omega⟩ ⟨b.1, by omega⟩ = 0 :=
      hM_comm 0
    have hM2 : ∀ a b : Fin 3, (ceL2 * M - M * ceL2) ⟨a.1, by omega⟩ ⟨b.1, by omega⟩ = 0 :=
      hM_comm 1
    have hW12 : ∀ a b : Fin 3,
        (ceL1 * M * ceL2 - ceL2 * M * ceL1) ⟨a.1, by omega⟩ ⟨b.1, by omega⟩ = 0 := by
      intro a b
      have h := hW_op b a
      rw [MetrologyModel.wOp_eq_sub, sub_mul, Matrix.trace_sub] at h
      have ht1 : (ceL1 * counterexampleBase.outerProd b a * ceL2 * M).trace =
          (ceL2 * M * ceL1) ⟨a.1, by omega⟩ ⟨b.1, by omega⟩ := by
        calc (ceL1 * counterexampleBase.outerProd b a * ceL2 * M).trace
            = (ceL1 * (counterexampleBase.outerProd b a * ceL2 * M)).trace := by
                simp only [Matrix.mul_assoc]
          _ = (counterexampleBase.outerProd b a * ceL2 * M * ceL1).trace := by
                rw [Matrix.trace_mul_comm]
          _ = (counterexampleBase.outerProd b a * (ceL2 * M * ceL1)).trace := by
                simp only [Matrix.mul_assoc]
          _ = (ceL2 * M * ceL1) ⟨a.1, by omega⟩ ⟨b.1, by omega⟩ := by
                rw [MetrologyModel.outerProd_eq_ketBra, trace_ketBra_mul]
                exact braKet_single_single _ _ _
      have ht2 : (ceL2 * counterexampleBase.outerProd b a * ceL1 * M).trace =
          (ceL1 * M * ceL2) ⟨a.1, by omega⟩ ⟨b.1, by omega⟩ := by
        calc (ceL2 * counterexampleBase.outerProd b a * ceL1 * M).trace
            = (ceL2 * (counterexampleBase.outerProd b a * ceL1 * M)).trace := by
                simp only [Matrix.mul_assoc]
          _ = (counterexampleBase.outerProd b a * ceL1 * M * ceL2).trace := by
                rw [Matrix.trace_mul_comm]
          _ = (counterexampleBase.outerProd b a * (ceL1 * M * ceL2)).trace := by
                simp only [Matrix.mul_assoc]
          _ = (ceL1 * M * ceL2) ⟨a.1, by omega⟩ ⟨b.1, by omega⟩ := by
                rw [MetrologyModel.outerProd_eq_ketBra, trace_ketBra_mul]
                exact braKet_single_single _ _ _
      change (ceL1 * counterexampleBase.outerProd b a * ceL2 * M).trace -
          (ceL2 * counterexampleBase.outerProd b a * ceL1 * M).trace = 0 at h
      rw [ht1, ht2] at h
      simp only [Matrix.sub_apply]
      linear_combination -h
    have hM_scalar : ∀ p q : Fin 4, M p q = if p = q then M 3 3 else 0 := by
      refine solve_hollowOrtho_complex M ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · have h := hM1 0 0; simp only [Matrix.sub_apply, Matrix.mul_apply, ceL1,
          Fin.sum_univ_four] at h; simp at h; linear_combination h
      · have h := hM1 1 1; simp only [Matrix.sub_apply, Matrix.mul_apply, ceL1,
          Fin.sum_univ_four] at h; simp at h; linear_combination h
      · have h := hM1 2 2; simp only [Matrix.sub_apply, Matrix.mul_apply, ceL1,
          Fin.sum_univ_four] at h; simp at h; linear_combination h
      · have h := hM1 0 1; simp only [Matrix.sub_apply, Matrix.mul_apply, ceL1,
          Fin.sum_univ_four] at h; simp at h; linear_combination h
      · have h := hM1 0 2; simp only [Matrix.sub_apply, Matrix.mul_apply, ceL1,
          Fin.sum_univ_four] at h; simp at h; linear_combination h
      · have h := hM1 1 0; simp only [Matrix.sub_apply, Matrix.mul_apply, ceL1,
          Fin.sum_univ_four] at h; simp at h; linear_combination h
      · have h := hM1 1 2; simp only [Matrix.sub_apply, Matrix.mul_apply, ceL1,
          Fin.sum_univ_four] at h; simp at h; linear_combination h
      · have h := hM1 2 0; simp only [Matrix.sub_apply, Matrix.mul_apply, ceL1,
          Fin.sum_univ_four] at h; simp at h; linear_combination h
      · have h := hM1 2 1; simp only [Matrix.sub_apply, Matrix.mul_apply, ceL1,
          Fin.sum_univ_four] at h; simp at h; linear_combination h
      · have h := hM2 0 1; simp only [Matrix.sub_apply, Matrix.mul_apply, ceL2,
          Fin.sum_univ_four] at h; simp at h; linear_combination h
      · have h := hM2 0 2; simp only [Matrix.sub_apply, Matrix.mul_apply, ceL2,
          Fin.sum_univ_four] at h; simp at h; linear_combination h
      · have h := hM2 1 2; simp only [Matrix.sub_apply, Matrix.mul_apply, ceL2,
          Fin.sum_univ_four] at h; simp at h; linear_combination h
      · have h := hW12 0 1; simp only [Matrix.sub_apply, Matrix.mul_apply, ceL1, ceL2,
          Fin.sum_univ_four] at h; simp at h; linear_combination h
      · have h := hW12 1 2; simp only [Matrix.sub_apply, Matrix.mul_apply, ceL1, ceL2,
          Fin.sum_univ_four] at h; simp at h; linear_combination h
      · have h := hW12 0 2; simp only [Matrix.sub_apply, Matrix.mul_apply, ceL1, ceL2,
          Fin.sum_univ_four] at h; simp at h; linear_combination h
    have him33 : (M 3 3).im = 0 := by
      have hdiag := congrFun (congrFun hX_herm.eq 3) 3
      simp only [conjTranspose_apply, Complex.star_def] at hdiag
      exact Complex.conj_eq_iff_im.mp hdiag
    have hX_eq : X = (M 3 3).re • oneHerm 4 := by
      apply Subtype.ext
      rw [SetLike.val_smul, coe_oneHerm]
      ext p q
      change M p q = ((M 3 3).re • (1 : Matrix (Fin 4) (Fin 4) ℂ)) p q
      have hpq := hM_scalar p q
      apply Complex.ext
      · by_cases h : p = q
        · subst h; simp [hpq, Complex.real_smul]
        · simp [hpq, h, Matrix.one_apply_ne h]
      · by_cases h : p = q
        · subst h; simp [hpq, him33, Complex.real_smul]
        · simp [hpq, h, Matrix.one_apply_ne h]
    rw [hX_eq]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  · rw [Submodule.span_le, Set.singleton_subset_iff]
    exact counterexampleBase.oneHerm_mem_hollowOrtho_iff_pcc.mpr counterexampleBase_pcc

/-- Exact dimension of `counterexampleBase.hollowOrtho`: `dim_ℝ 𝒱_⊥ = 1`. -/
theorem counterexampleBase_finrank_hollowOrtho :
    Module.finrank ℝ counterexampleBase.hollowOrtho = 1 := by
  rw [counterexampleBase_hollowOrtho_eq_span_one]
  apply finrank_span_singleton
  intro h
  have h0 := congrFun (congrFun (congrArg Subtype.val h) 0) 0
  simp at h0

/-- Exact dimension of `counterexampleBase.hollowSubspace`: `dim_ℝ 𝒱 = 15`. -/
theorem counterexampleBase_finrank_hollowSubspace :
    Module.finrank ℝ counterexampleBase.hollowSubspace = 15 := by
  have hsum := counterexampleBase.finrank_hollowSubspace_add_hollowOrtho
  rw [counterexampleBase_finrank_hollowOrtho] at hsum
  omega

/-- **Concrete PCC witness for Observation 2** (`arXiv:2601.21801`, p. 3, comment after
Observation 2): `counterexampleBase` (`d = 4, r = 3, s = 2`) satisfies PCC, non-singular QFIM,
`IsCanonicalSLD`, and `HasSpectralDerivatives`, yet `dim_ℝ 𝒱_⊥ = 1 < 4` (`n = 0 < 3`), so the
QCRB is not saturable. -/
theorem pcc_not_sufficient_dim_bound :
    counterexampleBase.SatisfiesPCC ∧
      IsUnit counterexampleBase.qfim.det ∧
      Module.finrank ℝ counterexampleBase.hollowOrtho < 4 ∧
      ¬ counterexampleBase.IsQCRBSaturable := by
  refine ⟨counterexampleBase_pcc, ?_, ?_, counterexampleBase_not_saturable⟩
  · rw [counterexampleBase_qfim_det]; exact isUnit_iff_ne_zero.mpr (by norm_num)
  · rw [counterexampleBase_finrank_hollowOrtho]; omega

/-! ### Dilated Counterexample Family and Case-2 Refutation of Theorem 3 & Observation 3 -/

/-- Exact dimension inequality of Theorem 3 (`arXiv:2601.21801`, Theorem 3, `thm:suff-ineq` /
`thm:sufficiency`, Eq. (13), `eq:suff-ineq`, `main.tex:377-388`):
`n ≥ max_{μ ∈ [1, ..., d - 2]} (2 μ (d + 1/2 - μ) + (d - 2))`. -/
def MetrologyModel.SatisfiesThm3Bound {d r s : ℕ} (M : MetrologyModel d r s) : Prop :=
  ∀ μ : ℕ, 1 ≤ μ → μ ≤ d - 2 →
    (2 * (μ : ℝ)) * ((d : ℝ) + 1 / 2 - (μ : ℝ)) + ((d : ℝ) - 2) ≤ (M.hollowDimN : ℝ)

/-- The dilated counterexample family `counterexampleModel d hd : MetrologyModel d 3 2` for any
`d ≥ 4`, obtained by zero-padding `counterexampleBase` into `ℂ^d`. -/
def counterexampleModel (d : ℕ) (hd : 4 ≤ d) : MetrologyModel d 3 2 :=
  counterexampleBase.zeroPad hd

/-- Exact `hollowDimN` of `counterexampleModel d hd` is `d² - 16`. -/
theorem counterexampleModel_hollowDimN (d : ℕ) (hd : 4 ≤ d) :
    (counterexampleModel d hd).hollowDimN = d ^ 2 - 16 := by
  rw [counterexampleModel, MetrologyModel.zeroPad_hollowDimN,
    counterexampleBase_finrank_hollowSubspace]
  omega

/-- For every `d ≥ 7`, `counterexampleModel d` satisfies the exact inequality of Theorem 3
(`eq:suff-ineq`). -/
theorem counterexampleModel_satisfiesThm3Bound (d : ℕ) (hd : 7 ≤ d) :
    (counterexampleModel d (by omega)).SatisfiesThm3Bound := by
  intro μ hμ1 hμ2
  rw [counterexampleModel_hollowDimN d (by omega)]
  have h16 : 16 ≤ d ^ 2 := by nlinarith
  rw [Nat.cast_sub h16, Nat.cast_pow, Nat.cast_ofNat]
  by_cases hd7 : d = 7
  · subst hd7
    have hμ_cases : μ = 1 ∨ μ = 2 ∨ μ = 3 ∨ μ = 4 ∨ μ = 5 := by omega
    rcases hμ_cases with rfl | rfl | rfl | rfl | rfl <;> norm_num
  · have hd8 : (8 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 8 ≤ d)
    have hsq : 0 ≤ (4 * (μ : ℝ) - (2 * (d : ℝ) + 1)) ^ 2 := sq_nonneg _
    have hquad : 0 ≤ 4 * (d : ℝ) ^ 2 - 12 * (d : ℝ) - 113 := by nlinarith
    linarith

/-- **Case-2 Refutation of Theorem 3 (`thm:suff-ineq` / `thm:sufficiency`, `main.tex:377-388`)**:
For EVERY dimension `d ≥ 7`, there exists a rank-`3`, `2`-parameter `MetrologyModel d 3 2`
satisfying all standing hypotheses (strictly positive distinct eigenvalues, canonical SLDs
`L_i^{kk} = 0`, explicit smooth spectral derivatives `(L_i ρ + ρ L_i)/2 = ∂_i ρ`, non-singular
QFIM `det F^Q = 14 ≠ 0`, exact PCC) AND Theorem 3's dimension inequality
`n ≥ max_{μ ∈ [1..d-2]} 2μ(d + 1/2 - μ) + (d - 2)`, yet whose QCRB cannot be saturated by ANY
rank-one POVM (nor any projective measurement). -/
theorem disproof_theorem_sufficiency (d : ℕ) (hd : 7 ≤ d) :
    ∃ M : MetrologyModel d 3 2,
      Function.Injective M.prob ∧
      M.IsCanonicalSLD ∧
      Nonempty (MetrologyModel.HasSpectralDerivatives M) ∧
      IsUnit M.qfim.det ∧
      M.SatisfiesPCC ∧
      M.SatisfiesThm3Bound ∧
      ¬ M.IsQCRBSaturable ∧
      ¬ M.IsProjectivelySaturable := by
  let hd4 : 4 ≤ d := by omega
  refine ⟨counterexampleModel d hd4,
    counterexampleBase_prob_injective,
    counterexampleBase.zeroPad_isCanonicalSLD hd4 counterexampleBase_isCanonicalSLD,
    ⟨counterexampleBase.zeroPad_hasSpectralDerivatives hd4
      counterexampleBase_hasSpectralDerivatives⟩,
    ?_,
    (counterexampleBase.zeroPad_pcc_iff hd4).mpr counterexampleBase_pcc,
    counterexampleModel_satisfiesThm3Bound d hd,
    counterexampleBase.not_saturable_zeroPad_of_not_saturable hd4 counterexampleBase_not_saturable,
    fun hproj ↦ counterexampleBase.not_saturable_zeroPad_of_not_saturable hd4
      counterexampleBase_not_saturable (MetrologyModel.isQCRBSaturable_of_projective _ hproj)⟩
  rw [counterexampleModel, MetrologyModel.zeroPad_qfim, counterexampleBase_qfim_det]
  exact isUnit_iff_ne_zero.mpr (by norm_num)

/-- Direct negated universal form of the Case-2 refutation of Theorem 3 (`thm:suff-ineq` /
`thm:sufficiency`, `main.tex:377-388`) under all standing and local hypotheses. -/
theorem not_theorem_sufficiency :
    ¬ (∀ (d r s : ℕ) (M : MetrologyModel d r s),
        3 ≤ d →
        Function.Injective M.prob →
        M.IsCanonicalSLD →
        Nonempty (MetrologyModel.HasSpectralDerivatives M) →
        IsUnit M.qfim.det →
        M.SatisfiesPCC →
        M.SatisfiesThm3Bound →
        M.IsQCRBSaturable) := by
  intro hall
  rcases disproof_theorem_sufficiency 7 (by omega) with
    ⟨M, hinj, hcan, hspec, hdet, hpcc, hthm3, hnsat, _⟩
  exact hnsat (hall 7 3 2 M (by omega) hinj hcan hspec hdet hpcc hthm3)

/-- **Case-2 Refutation of Observation 3 (Asymptotic sufficiency of PCC, `main.tex:400-411`)**:
With fixed rank `r = 3` and parameter count `s = 2`, for EVERY dimension threshold `D₀ : ℕ`
there exists `d ≥ D₀` and a valid `MetrologyModel d 3 2` with distinct positive eigenvalues,
canonical SLDs, explicit spectral derivatives, non-singular QFIM (`det = 14`), exact PCC, and
`n = d² - 16`, yet whose QCRB is not saturable by any rank-one POVM. Thus taking `d ≫ r, s`
with `n = d² - O(1)` does NOT make PCC sufficient for QCRB saturation. -/
theorem disproof_observation_asymptotic_sufficiency (D₀ : ℕ) :
    ∃ (d : ℕ) (M : MetrologyModel d 3 2),
      D₀ ≤ d ∧
      Function.Injective M.prob ∧
      M.IsCanonicalSLD ∧
      Nonempty (MetrologyModel.HasSpectralDerivatives M) ∧
      IsUnit M.qfim.det ∧
      M.SatisfiesPCC ∧
      M.hollowDimN = d ^ 2 - 16 ∧
      ¬ M.IsQCRBSaturable := by
  let d := max D₀ 7
  have hd4 : 4 ≤ d := by omega
  refine ⟨d, counterexampleModel d hd4, le_max_left D₀ 7,
    counterexampleBase_prob_injective,
    counterexampleBase.zeroPad_isCanonicalSLD hd4 counterexampleBase_isCanonicalSLD,
    ⟨counterexampleBase.zeroPad_hasSpectralDerivatives hd4
      counterexampleBase_hasSpectralDerivatives⟩,
    ?_,
    (counterexampleBase.zeroPad_pcc_iff hd4).mpr counterexampleBase_pcc,
    counterexampleModel_hollowDimN d hd4,
    counterexampleBase.not_saturable_zeroPad_of_not_saturable hd4 counterexampleBase_not_saturable⟩
  rw [counterexampleModel, MetrologyModel.zeroPad_qfim, counterexampleBase_qfim_det]
  exact isUnit_iff_ne_zero.mpr (by norm_num)

/-! ### Standing-Hypothesis Non-Vacuity Witness and Eq. (2) Discrepancy Witness -/

/-- Non-degenerate commuting-SLD `MetrologyModel 3 3 2` (`p = (1/2, 1/3, 1/6)`,
`L₁ = diag(1, 0, -3)`, `L₂ = diag(0, 1, -2)`), zero-padded to `d = 7` for joint non-vacuity. -/
def commutingWitnessBase : MetrologyModel 3 3 2 where
  prob := ![1 / 2, 1 / 3, 1 / 6]
  prob_pos a := by fin_cases a <;> norm_num
  sum_prob := by rw [Fin.sum_univ_three]; norm_num
  eigvec a := EuclideanSpace.single a (1 : ℂ)
  orthonormal_eigvec :=
    ⟨fun a ↦ by simp, fun a b hab ↦ by simp [EuclideanSpace.inner_single_left, hab]⟩
  sld := ![Matrix.diagonal ![1, 0, -3], Matrix.diagonal ![0, 1, -2]]
  sld_isHermitian i := by
    fin_cases i <;>
      · ext p q; fin_cases p <;> fin_cases q <;> simp [Matrix.diagonal]

/-- Explicit `HasSpectralDerivatives` for `commutingWitnessBase`. -/
private def commutingWitnessBase_hasSpectralDerivatives :
    MetrologyModel.HasSpectralDerivatives commutingWitnessBase where
  probDeriv := ![![1 / 2, 0, -1 / 2], ![0, 1 / 3, -1 / 3]]
  eigvecDeriv _ _ := 0
  sum_probDeriv i := by fin_cases i <;> rw [Fin.sum_univ_three] <;> norm_num
  orth_deriv _ _ _ := by simp
  sld_eq i := by
    have hrho : commutingWitnessBase.densityMatrix =
        Matrix.diagonal ![(1 / 2 : ℂ), 1 / 3, 1 / 6] := by
      ext p q
      rw [MetrologyModel.densityMatrix_eq_sum]
      simp only [commutingWitnessBase, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
        Cslib.Quantum.pureState_apply, Fin.sum_univ_three]
      fin_cases p <;> fin_cases q <;> simp [Matrix.diagonal]
    rw [hrho]
    fin_cases i <;>
      · ext p q
        simp only [commutingWitnessBase, Matrix.smul_apply, Matrix.add_apply, Matrix.mul_apply,
          Matrix.sum_apply, Cslib.Quantum.pureState_apply, ketBra_apply, smul_eq_mul,
          Fin.sum_univ_three]
        fin_cases p <;> fin_cases q <;> simp [Matrix.diagonal] <;> norm_num

/-- **Unconditional non-degenerate standing-hypothesis non-vacuity theorem**:
There exists a genuinely non-degenerate `MetrologyModel 7 3 2` (distinct positive eigenvalues,
`IsCanonicalSLD`, `HasSpectralDerivatives`, non-singular QFIM `det F^Q = 1 ≠ 0`, `SatisfiesPCC`,
and `SatisfiesThm3Bound`) that IS projectively saturable (`IsProjectivelySaturable`, hence
`IsQCRBSaturable`), confirming that the standing hypotheses of the paper and of Theorem 3 are
jointly non-vacuous and consistent with saturability. -/
theorem nonvacuity_standing_hypotheses_and_thm3_bound :
    ∃ M : MetrologyModel 7 3 2,
      Function.Injective M.prob ∧
      M.IsCanonicalSLD ∧
      Nonempty (MetrologyModel.HasSpectralDerivatives M) ∧
      IsUnit M.qfim.det ∧
      M.SatisfiesPCC ∧
      M.SatisfiesThm3Bound ∧
      M.IsProjectivelySaturable := by
  let hd : 3 ≤ 7 := by omega
  let M : MetrologyModel 7 3 2 := commutingWitnessBase.zeroPad hd
  have hinj : Function.Injective M.prob := by
    intro a b h
    fin_cases a <;> fin_cases b <;> simp [M, MetrologyModel.zeroPad,
      commutingWitnessBase] at h ⊢
  have hcan0 : commutingWitnessBase.IsCanonicalSLD := by
    rw [MetrologyModel.isCanonicalSLD_iff]
    intro i
    have hker : commutingWitnessBase.kernelProj = 0 := by
      ext p q
      rw [MetrologyModel.kernelProj_eq_one_sub, MetrologyModel.supportProj_eq_sum]
      simp only [Matrix.sub_apply, commutingWitnessBase, Fin.sum_univ_three]
      fin_cases p <;> fin_cases q <;> simp
    rw [MetrologyModel.sldKK_eq_mul, hker, Matrix.zero_mul, Matrix.mul_zero]
  have hqfim0 : commutingWitnessBase.qfim = !![(2 : ℝ), 1; 1, 1] := by
    have hrho : commutingWitnessBase.densityMatrix =
        Matrix.diagonal ![(1 / 2 : ℂ), 1 / 3, 1 / 6] := by
      ext p q
      rw [MetrologyModel.densityMatrix_eq_sum]
      simp only [commutingWitnessBase, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
        Cslib.Quantum.pureState_apply, Fin.sum_univ_three]
      fin_cases p <;> fin_cases q <;> simp [Matrix.diagonal]
    ext i j
    rw [MetrologyModel.qfim_apply, hrho]
    simp only [commutingWitnessBase, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
      Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal] <;> norm_num
  have hpcc0 : commutingWitnessBase.SatisfiesPCC := by
    rw [MetrologyModel.satisfiesPCC_iff]
    intro i j a b
    have hcomm : matComm (commutingWitnessBase.sld i) (commutingWitnessBase.sld j) = 0 := by
      rw [matComm_eq_sub]
      ext p q
      simp only [Matrix.sub_apply, Matrix.mul_apply, commutingWitnessBase, Fin.sum_univ_three]
      fin_cases i <;> fin_cases j <;> fin_cases p <;> fin_cases q <;>
        simp [Matrix.diagonal] <;> norm_num
    rw [hcomm, braKet_zero]
  have hfin_le : Module.finrank ℝ commutingWitnessBase.hollowSubspace ≤ 9 := by
    have hsum := commutingWitnessBase.finrank_hollowSubspace_add_hollowOrtho
    omega
  have hthm3 : M.SatisfiesThm3Bound := by
    intro μ hμ1 hμ2
    have hdim : 39 ≤ M.hollowDimN := by
      rw [show M = commutingWitnessBase.zeroPad hd from rfl, MetrologyModel.zeroPad_hollowDimN]
      omega
    have hdimR : (39 : ℝ) ≤ (M.hollowDimN : ℝ) := by exact_mod_cast hdim
    have hμ_cases : μ = 1 ∨ μ = 2 ∨ μ = 3 ∨ μ = 4 ∨ μ = 5 := by omega
    rcases hμ_cases with rfl | rfl | rfl | rfl | rfl <;> linarith
  have hproj : M.IsProjectivelySaturable := by
    rw [MetrologyModel.isProjectivelySaturable_iff]
    refine ⟨EuclideanSpace.basisFun (Fin 7) ℂ, (M.isOptimalRankOnePOVM_iff _).mpr fun ω ↦ ?_⟩
    rw [MetrologyModel.RankOnePOVM.ofOrthonormalBasis_vec]
    have hbasis : EuclideanSpace.basisFun (Fin 7) ℂ ω = EuclideanSpace.single ω (1 : ℂ) := by
      ext k; simp [EuclideanSpace.basisFun_apply]
    rw [hbasis, show M = commutingWitnessBase.zeroPad hd from rfl,
      commutingWitnessBase.zeroPad_isOutcomeOptimal_iff hd]
    by_cases hω : ω.1 < 3
    · have hproj_eq : projVec hd (EuclideanSpace.single ω (1 : ℂ)) =
          EuclideanSpace.single ⟨ω.1, hω⟩ (1 : ℂ) := by
        ext k; simp [projVec, Fin.ext_iff]
      rw [hproj_eq]
      have hprob_ne : commutingWitnessBase.outcomeProb (EuclideanSpace.single ⟨ω.1, hω⟩ (1 : ℂ)) ≠
          0 := by
        rw [commutingWitnessBase.outcomeProb_eq_sum]
        have hpos : 0 < commutingWitnessBase.prob ⟨ω.1, hω⟩ *
            ‖⟪EuclideanSpace.single ⟨ω.1, hω⟩ (1 : ℂ),
              commutingWitnessBase.eigvec ⟨ω.1, hω⟩⟫_ℂ‖ ^ 2 := by
          have h1 : ‖⟪EuclideanSpace.single ⟨ω.1, hω⟩ (1 : ℂ),
              commutingWitnessBase.eigvec ⟨ω.1, hω⟩⟫_ℂ‖ ^ 2 = 1 := by
            simp [commutingWitnessBase]
          rw [h1, mul_one]
          exact commutingWitnessBase.prob_pos _
        have hle := Finset.single_le_sum (f := fun a : Fin 3 ↦ commutingWitnessBase.prob a *
            ‖⟪EuclideanSpace.single ⟨ω.1, hω⟩ (1 : ℂ), commutingWitnessBase.eigvec a⟫_ℂ‖ ^ 2)
          (fun a _ ↦ mul_nonneg (le_of_lt (commutingWitnessBase.prob_pos a)) (sq_nonneg _))
          (Finset.mem_univ ⟨ω.1, hω⟩)
        linarith
      rw [commutingWitnessBase.isOutcomeOptimal_iff_of_prob_ne_zero hprob_ne,
        commutingWitnessBase.outcomeCFIM_eq_outcomeQFIM_iff _ hprob_ne]
      let k₀ : Fin 3 := ⟨ω.1, hω⟩
      let d1 : Fin 3 → ℝ := ![1, 0, -3]
      let d2 : Fin 3 → ℝ := ![0, 1, -2]
      have hdiag : ∀ (x : Fin 3) (i : Fin 2) (a : Fin 3),
          (commutingWitnessBase.sld i) x a =
            ((![d1 x, d2 x] i : ℝ) : ℂ) * (if x = a then (1 : ℂ) else 0) := by
        intro x i a
        fin_cases x <;> fin_cases i <;> fin_cases a <;>
          simp [commutingWitnessBase, d1, d2, Matrix.diagonal]
      intro i
      refine ⟨![d1 k₀, d2 k₀] i, fun a ↦ ?_⟩
      change braKet (EuclideanSpace.single k₀ (1 : ℂ)) (commutingWitnessBase.sld i)
          (EuclideanSpace.single a (1 : ℂ)) =
        ((![d1 k₀, d2 k₀] i : ℝ) : ℂ) *
          ⟪EuclideanSpace.single k₀ (1 : ℂ), EuclideanSpace.single a (1 : ℂ)⟫_ℂ
      rw [braKet_single_single, EuclideanSpace.inner_single_left]
      simpa using hdiag k₀ i a
    · have hproj_zero : projVec hd (EuclideanSpace.single ω (1 : ℂ)) = 0 := by
        ext k
        have hne : (⟨k.1, lt_of_lt_of_le k.2 hd⟩ : Fin 7) ≠ ω := fun h ↦
          hω (by rw [← congrArg Fin.val h]; exact k.2)
        simp [projVec, hne]
      rw [hproj_zero, commutingWitnessBase.simultaneous_hollowization_theorem]
      exact ⟨fun _ _ _ _ _ ↦ by rw [braKet_eq_inner_mulVec]; simp,
        fun _ _ _ ↦ by rw [braKet_eq_inner_mulVec]; simp⟩
  refine ⟨M, hinj, commutingWitnessBase.zeroPad_isCanonicalSLD hd hcan0,
    ⟨commutingWitnessBase.zeroPad_hasSpectralDerivatives hd
      commutingWitnessBase_hasSpectralDerivatives⟩,
    ?_, (commutingWitnessBase.zeroPad_pcc_iff hd).mpr hpcc0, hthm3, hproj⟩
  rw [show M = commutingWitnessBase.zeroPad hd from rfl, MetrologyModel.zeroPad_qfim, hqfim0,
    Matrix.det_fin_two]
  exact isUnit_iff_ne_zero.mpr (by norm_num)

/-- **Case-1 discrepancy witness for Eq. (2) (`eq:Opt-Reg`, `main.tex:136`)**:
On `commutingWitnessBase`, the regular outcome `|π⟩ = |e_1⟩` has strictly positive probability
`p(π) = 1/3 > 0` and saturates the outcome-wise QCRB (`IsOutcomeOptimal`), yet
`⟨e_1 | e_1⟩ = 1 ≠ 0` while `⟨e_1 | L₁ | e_1⟩ = 0`, so NO real coefficient `ξ` satisfies the
reciprocal relation `⟨π | ψ_a⟩ = ξ ⟨π | L_i | ψ_a⟩` printed in Eq. (2). By contrast, the forward
relation `⟨π | L_i | ψ_a⟩ = ξ ⟨π | ψ_a⟩` used in Eq. (S10) (`main.tex:742`) holds with `ξ = 0`. -/
theorem eq_opt_reg_reciprocal_counterexample :
    let π : EuclideanSpace ℂ (Fin 3) := EuclideanSpace.single 1 (1 : ℂ)
    commutingWitnessBase.outcomeProb π ≠ 0 ∧
      commutingWitnessBase.IsOutcomeOptimal π ∧
      ¬ (∃ ξ : ℝ, ∀ a : Fin 3,
          ⟪π, commutingWitnessBase.eigvec a⟫_ℂ =
            (ξ : ℂ) * braKet π (commutingWitnessBase.sld 0) (commutingWitnessBase.eigvec a)) := by
  intro π
  have hprob : commutingWitnessBase.outcomeProb π = 1 / 3 := by
    rw [commutingWitnessBase.outcomeProb_eq_sum, Fin.sum_univ_three]
    simp [π, commutingWitnessBase, EuclideanSpace.inner_single_left]
  have hopt : commutingWitnessBase.IsOutcomeOptimal π := by
    rw [commutingWitnessBase.isOutcomeOptimal_iff_of_prob_ne_zero (by rw [hprob]; norm_num),
      commutingWitnessBase.outcomeCFIM_eq_outcomeQFIM_iff π (by rw [hprob]; norm_num)]
    intro i
    refine ⟨![0, 1] i, fun a ↦ ?_⟩
    change braKet (EuclideanSpace.single 1 (1 : ℂ)) (commutingWitnessBase.sld i)
        (EuclideanSpace.single a (1 : ℂ)) =
      ((![0, 1] i : ℝ) : ℂ) *
        ⟪EuclideanSpace.single 1 (1 : ℂ), EuclideanSpace.single a (1 : ℂ)⟫_ℂ
    rw [braKet_single_single, EuclideanSpace.inner_single_left]
    fin_cases i <;> fin_cases a <;> simp [commutingWitnessBase, Matrix.diagonal]
  refine ⟨by rw [hprob]; norm_num, hopt, ?_⟩
  rintro ⟨ξ, hξ⟩
  have h1 := hξ 1
  change ⟪EuclideanSpace.single 1 (1 : ℂ), EuclideanSpace.single 1 (1 : ℂ)⟫_ℂ =
    (ξ : ℂ) * braKet (EuclideanSpace.single 1 (1 : ℂ)) (commutingWitnessBase.sld 0)
      (EuclideanSpace.single 1 (1 : ℂ)) at h1
  rw [braKet_single_single, EuclideanSpace.inner_single_left] at h1
  simp [commutingWitnessBase, Matrix.diagonal] at h1

end Papers.arxiv_2601_21801
