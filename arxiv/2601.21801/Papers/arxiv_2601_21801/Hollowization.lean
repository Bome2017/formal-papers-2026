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

public import Mathlib.Analysis.Convex.Hull
public import Papers.arxiv_2601_21801.Defs
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Simultaneous Hollowization Theorem and Geometric Interpretation

Formalization of the main hollowization and geometric equivalence results of
*A geometric criterion for optimal measurements in multiparameter quantum metrology*
(`arXiv:2601.21801`):

* Refined Helstrom inequality `F^C_ω ⪯ F^Q_ω` (Eq. (1), `eq:Refined-Helstrom`) and exact regular /
  null outcome-wise saturation characterizations (Eqs. (2)-(3), `eq:Opt-Reg`, `eq:Opt-Null`).
* **Theorem 1** (`thm:Simultaneous Hollowization Theorem`, Eqs. (2)-(3) & Section S1):
  equivalence between outcome-wise QCRB saturation and simultaneous hollowization of
  `W_{ij,ab}` and `M_{i,ab}`, together with `U(1)` gauge and scaling invariance, same-parameter
  compatibility, and the necessity of the Partial Commutativity Condition (PCC, Eq. (6)).
* **Observation S1** (`obs:non-singular`, Eq. (S15)) and the **Reduced Pair-Hollowization
  Theorem** (Eqs. (4)-(5), `eq:W-opt-pair`, `eq:M-opt-pair`, Section S2).
* **Geometric characterization** (Eqs. (8)-(10), `eq:Tr-condition`): equivalence between
  outcome-wise optimality and membership `|π⟩⟨π| ∈ 𝒱_⊥`, convex-hull criterion
  `Conv{E_ω} ⊆ 𝒱_⊥`, `1 ∈ 𝒱_⊥ ↔ PCC`, and the dimension upper bound
  `dim_ℝ 𝒱 ≤ s(s + 1) r² / 2`.
-/

public section

noncomputable section

namespace Papers.arxiv_2601_21801

open Matrix Finset Complex
open scoped ComplexOrder ComplexConjugate InnerProductSpace

namespace MetrologyModel

variable {d r s : ℕ}

/-! ### Private complex-algebra helpers -/

private theorem norm_sq_eq_re_star_mul (z : ℂ) : ‖z‖ ^ 2 = (star z * z).re := by
  rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

private theorem norm_sq_eq_re_mul_star (z : ℂ) : ‖z‖ ^ 2 = (z * star z).re := by
  rw [mul_comm, norm_sq_eq_re_star_mul]

private theorem re_star_mul_comm (x y : ℂ) : (star y * x).re = (star x * y).re := by
  have h := Complex.conj_re (star x * y)
  rw [← Complex.star_def, star_mul', star_star, mul_comm] at h
  exact h

private theorem re_mul_star_comm (x y : ℂ) : (y * star x).re = (x * star y).re := by
  rw [mul_comm y, mul_comm x, re_star_mul_comm]

private theorem norm_sub_ofReal_mul_sq (x y : ℂ) (c : ℝ) :
    ‖x - (c : ℂ) * y‖ ^ 2 = ‖x‖ ^ 2 - 2 * c * (star x * y).re + c ^ 2 * ‖y‖ ^ 2 := by
  rw [norm_sq_eq_re_star_mul, norm_sq_eq_re_star_mul x, norm_sq_eq_re_star_mul y]
  have hstar : star (x - (c : ℂ) * y) = star x - (c : ℂ) * star y := by
    simp
  rw [hstar]
  have hexp : (star x - (c : ℂ) * star y) * (x - (c : ℂ) * y) =
      star x * x - (c : ℂ) * (star x * y) - (c : ℂ) * (star y * x) +
        ((c ^ 2 : ℝ) : ℂ) * (star y * y) := by
    push_cast; ring
  rw [hexp]
  simp only [Complex.add_re, Complex.sub_re, Complex.re_ofReal_mul]
  rw [re_star_mul_comm x y]
  ring

private theorem norm_sub_ofReal_mul_sq' (x y : ℂ) (c : ℝ) :
    ‖x - (c : ℂ) * y‖ ^ 2 = ‖x‖ ^ 2 - 2 * c * (x * star y).re + c ^ 2 * ‖y‖ ^ 2 := by
  rw [norm_sub_ofReal_mul_sq, mul_comm (star x) y, re_mul_star_comm]

private theorem outcomeQFIM_symm (M : MetrologyModel d r s) (π : EuclideanSpace ℂ (Fin d))
    (i j : Fin s) : M.outcomeQFIM π i j = M.outcomeQFIM π j i := by
  rw [M.outcomeQFIM_apply_eq_sum, M.outcomeQFIM_apply_eq_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  congr 1
  have h1 : braKet π (M.sld j) (M.eigvec a) = star (braKet (M.eigvec a) (M.sld j) π) :=
    (star_braKet_of_isHermitian (M.sld_isHermitian j) _ _).symm
  have h2 : braKet π (M.sld i) (M.eigvec a) = star (braKet (M.eigvec a) (M.sld i) π) :=
    (star_braKet_of_isHermitian (M.sld_isHermitian i) _ _).symm
  rw [h1, h2, re_mul_star_comm]

/-! ### Refined Helstrom inequality and regular/null saturation characterizations -/

/-- Weighted quadratic identity underlying the refined Helstrom inequality:
for `p(ω) ≠ 0`, `w a = ∑ i, x i * ⟨π | L_i | ψ_a⟩`, `z a = ⟨π | ψ_a⟩`, and
`c = (∑ i, x i * ∂_i p(ω)) / p(ω)`, we have
`xᵀ (F^Q_ω - F^C_ω) x = ∑ a, p_a ‖w a - c * z a‖²`. -/
private theorem quadForm_outcomeQFIM_sub_outcomeCFIM (M : MetrologyModel d r s)
    (π : EuclideanSpace ℂ (Fin d)) (hprob : M.outcomeProb π ≠ 0) (x : Fin s → ℝ) :
    let w : Fin r → ℂ := fun a ↦ ∑ i : Fin s, (x i : ℂ) * braKet π (M.sld i) (M.eigvec a)
    let z : Fin r → ℂ := fun a ↦ ⟪π, M.eigvec a⟫_ℂ
    let c : ℝ := (∑ i : Fin s, x i * M.outcomeProbDeriv π i) / M.outcomeProb π
    x ⬝ᵥ ((M.outcomeQFIM π - M.outcomeCFIM π) *ᵥ x) =
      ∑ a : Fin r, M.prob a * ‖w a - (c : ℂ) * z a‖ ^ 2 := by
  intro w z c
  have hstar_w : ∀ a : Fin r,
      star (w a) = ∑ i : Fin s, (x i : ℂ) * braKet (M.eigvec a) (M.sld i) π := by
    intro a
    simp only [w, star_sum, star_mul', Complex.star_def, Complex.conj_ofReal]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Complex.star_def, star_braKet_of_isHermitian (M.sld_isHermitian i), mul_comm]
  have hQ : x ⬝ᵥ (M.outcomeQFIM π *ᵥ x) = ∑ a : Fin r, M.prob a * ‖w a‖ ^ 2 := by
    have h1 : x ⬝ᵥ (M.outcomeQFIM π *ᵥ x) =
        ∑ a : Fin r, M.prob a *
          ∑ i : Fin s, ∑ j : Fin s,
            (x i * x j) *
              (braKet (M.eigvec a) (M.sld i) π * braKet π (M.sld j) (M.eigvec a)).re := by
      simp only [dotProduct, mulVec, M.outcomeQFIM_apply_eq_sum]
      calc ∑ i : Fin s, x i * ∑ j : Fin s,
              (∑ a : Fin r, M.prob a *
                (braKet (M.eigvec a) (M.sld i) π * braKet π (M.sld j) (M.eigvec a)).re) * x j
          = ∑ i : Fin s, ∑ j : Fin s, ∑ a : Fin r,
              M.prob a * (x i * x j *
                (braKet (M.eigvec a) (M.sld i) π * braKet π (M.sld j) (M.eigvec a)).re) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ ↦ by ring
        _ = ∑ i : Fin s, ∑ a : Fin r, ∑ j : Fin s,
              M.prob a * (x i * x j *
                (braKet (M.eigvec a) (M.sld i) π * braKet π (M.sld j) (M.eigvec a)).re) := by
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
        _ = ∑ a : Fin r, ∑ i : Fin s, ∑ j : Fin s,
              M.prob a * (x i * x j *
                (braKet (M.eigvec a) (M.sld i) π * braKet π (M.sld j) (M.eigvec a)).re) :=
            Finset.sum_comm
        _ = ∑ a : Fin r, M.prob a * ∑ i : Fin s, ∑ j : Fin s,
              x i * x j *
                (braKet (M.eigvec a) (M.sld i) π * braKet π (M.sld j) (M.eigvec a)).re := by
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.mul_sum]
    rw [h1]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    congr 1
    rw [norm_sq_eq_re_star_mul, hstar_w a, Finset.sum_mul, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have heq : ((x i : ℂ) * braKet (M.eigvec a) (M.sld i) π) *
        ((x j : ℂ) * braKet π (M.sld j) (M.eigvec a)) =
        (((x i * x j : ℝ) : ℂ)) *
          (braKet (M.eigvec a) (M.sld i) π * braKet π (M.sld j) (M.eigvec a)) := by
      push_cast; ring
    rw [heq, Complex.re_ofReal_mul]
  have hD : ∑ i : Fin s, x i * M.outcomeProbDeriv π i =
      ∑ a : Fin r, M.prob a * (star (w a) * z a).re := by
    simp only [M.outcomeProbDeriv_eq_sum]
    calc ∑ i : Fin s, x i * ∑ a : Fin r,
            M.prob a * (braKet (M.eigvec a) (M.sld i) π * z a).re
        = ∑ i : Fin s, ∑ a : Fin r,
            M.prob a * (x i * (braKet (M.eigvec a) (M.sld i) π * z a).re) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ ↦ by ring
      _ = ∑ a : Fin r, ∑ i : Fin s,
            M.prob a * (x i * (braKet (M.eigvec a) (M.sld i) π * z a).re) := Finset.sum_comm
      _ = ∑ a : Fin r, M.prob a * (star (w a) * z a).re := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [← Finset.mul_sum]
          congr 1
          rw [hstar_w a, Finset.sum_mul, Complex.re_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [mul_assoc, Complex.re_ofReal_mul]
  have hC : x ⬝ᵥ (M.outcomeCFIM π *ᵥ x) =
      (∑ i : Fin s, x i * M.outcomeProbDeriv π i) ^ 2 / M.outcomeProb π := by
    simp only [dotProduct, mulVec, M.outcomeCFIM_apply]
    have hnum : ∑ i : Fin s, x i * ∑ j : Fin s,
        M.outcomeProbDeriv π i * M.outcomeProbDeriv π j / M.outcomeProb π * x j =
        (∑ i : Fin s, x i * M.outcomeProbDeriv π i) *
          (∑ j : Fin s, x j * M.outcomeProbDeriv π j) / M.outcomeProb π := by
      rw [Finset.sum_mul, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hnum, sq]
  have hRHS : ∑ a : Fin r, M.prob a * ‖w a - (c : ℂ) * z a‖ ^ 2 =
      (∑ a : Fin r, M.prob a * ‖w a‖ ^ 2) -
        2 * c * (∑ a : Fin r, M.prob a * (star (w a) * z a).re) +
        c ^ 2 * M.outcomeProb π := by
    rw [M.outcomeProb_eq_sum]
    have hterm : ∀ a : Fin r,
        M.prob a * ‖w a - (c : ℂ) * z a‖ ^ 2 =
          M.prob a * ‖w a‖ ^ 2 - 2 * c * (M.prob a * (star (w a) * z a).re) +
            c ^ 2 * (M.prob a * ‖z a‖ ^ 2) := fun a ↦ by
      rw [norm_sub_ofReal_mul_sq]; ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rfl
  rw [sub_mulVec, dotProduct_sub, hQ, hC, hRHS, ← hD]
  have hc : c * M.outcomeProb π = ∑ i : Fin s, x i * M.outcomeProbDeriv π i :=
    div_mul_cancel₀ _ hprob
  set S : ℝ := ∑ i : Fin s, x i * M.outcomeProbDeriv π i
  set Q : ℝ := ∑ a : Fin r, M.prob a * ‖w a‖ ^ 2
  set P : ℝ := M.outcomeProb π
  have hdiv : S ^ 2 / P = 2 * c * S - c ^ 2 * P := by
    rw [div_eq_iff hprob]
    nlinarith [hc]
  linarith [hdiv]

/-- **Refined Helstrom inequality** (`arXiv:2601.21801`, Eq. (1), `eq:Refined-Helstrom`):
for every regular rank-one operator `|π⟩⟨π|` (`p(ω) ≠ 0`), `F^C_ω ⪯ F^Q_ω`, i.e.,
`F^Q_ω - F^C_ω` is positive semidefinite. -/
theorem outcomeCFIM_le_outcomeQFIM (M : MetrologyModel d r s) (π : EuclideanSpace ℂ (Fin d))
    (hprob : M.outcomeProb π ≠ 0) :
    (M.outcomeQFIM π - M.outcomeCFIM π).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x ↦ ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    ext i j
    simp only [Matrix.transpose_apply, Matrix.sub_apply, M.outcomeCFIM_apply]
    rw [M.outcomeQFIM_symm π j i]
    ring
  · simp only [star_trivial]
    rw [M.quadForm_outcomeQFIM_sub_outcomeCFIM π hprob x]
    exact Finset.sum_nonneg fun a _ ↦ mul_nonneg (le_of_lt (M.prob_pos a)) (sq_nonneg _)

/-- **Regular outcome-wise saturation characterization** (`arXiv:2601.21801`, Eq. (2), `eq:Opt-Reg`,
in division-free proportionality form matching Section S1.B Eq. (S10)):
for a regular vector `|π⟩` (`p(ω) ≠ 0`), `F^C_ω = F^Q_ω` iff for each parameter `i` there exists
`ξ_i ∈ ℝ` independent of `a` such that `⟨π | L_i | ψ_a⟩ = ξ_i ⟨π | ψ_a⟩` for all `a`. -/
theorem outcomeCFIM_eq_outcomeQFIM_iff (M : MetrologyModel d r s) (π : EuclideanSpace ℂ (Fin d))
    (hprob : M.outcomeProb π ≠ 0) :
    M.outcomeCFIM π = M.outcomeQFIM π ↔
      ∀ i : Fin s, ∃ ξ : ℝ, ∀ a : Fin r,
        braKet π (M.sld i) (M.eigvec a) = (ξ : ℂ) * ⟪π, M.eigvec a⟫_ℂ := by
  constructor
  · intro hEq i
    refine ⟨M.outcomeProbDeriv π i / M.outcomeProb π, fun a ↦ ?_⟩
    let ei : Fin s → ℝ := Pi.single i (1 : ℝ)
    have hq := M.quadForm_outcomeQFIM_sub_outcomeCFIM π hprob ei
    rw [hEq, sub_self, zero_mulVec, dotProduct_zero] at hq
    have hs1 : ∀ b : Fin r,
        (∑ j : Fin s, (ei j : ℂ) * braKet π (M.sld j) (M.eigvec b)) =
          braKet π (M.sld i) (M.eigvec b) := fun b ↦ by
      rw [Finset.sum_eq_single i]
      · simp [ei]
      · intro j _ hji; simp [ei, Pi.single_eq_of_ne hji]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have hs2 : (∑ j : Fin s, ei j * M.outcomeProbDeriv π j) =
        M.outcomeProbDeriv π i := by
      rw [Finset.sum_eq_single i]
      · simp [ei]
      · intro j _ hji; simp [ei, Pi.single_eq_of_ne hji]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    dsimp only at hq
    simp_rw [hs1, hs2] at hq
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg
      (fun b _ ↦ mul_nonneg (le_of_lt (M.prob_pos b)) (sq_nonneg _))).mp hq.symm a
      (Finset.mem_univ a)
    rcases mul_eq_zero.mp hterm with hp | hnorm
    · exact absurd hp (ne_of_gt (M.prob_pos a))
    · exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm))
  · intro hξ
    choose ξ hξ using hξ
    ext i j
    rw [M.outcomeCFIM_apply, M.outcomeQFIM_apply_eq_sum]
    have hconj : ∀ k a, braKet (M.eigvec a) (M.sld k) π = (ξ k : ℂ) * ⟪M.eigvec a, π⟫_ℂ := by
      intro k a
      rw [← star_braKet_of_isHermitian (M.sld_isHermitian k), hξ k a, star_mul',
        Complex.star_def, Complex.conj_ofReal, inner_conj_symm (𝕜 := ℂ) (M.eigvec a) π, mul_comm]
    have hinner : ∀ a : Fin r,
        ⟪M.eigvec a, π⟫_ℂ * ⟪π, M.eigvec a⟫_ℂ = ((‖⟪π, M.eigvec a⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := fun a ↦ by
      rw [← inner_conj_symm (M.eigvec a) π, Complex.conj_mul']
      simp
    have hderiv : ∀ k : Fin s, M.outcomeProbDeriv π k = ξ k * M.outcomeProb π := by
      intro k
      rw [M.outcomeProbDeriv_eq_sum, M.outcomeProb_eq_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [hconj k a, mul_assoc, hinner a, Complex.re_ofReal_mul]
      norm_cast
      ring
    rw [hderiv i, hderiv j]
    have hLHS : ξ i * M.outcomeProb π * (ξ j * M.outcomeProb π) / M.outcomeProb π =
        ξ i * ξ j * M.outcomeProb π := by
      field_simp [hprob]
    rw [hLHS, M.outcomeProb_eq_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [hconj i a, hξ j a]
    have hmul : (ξ i : ℂ) * ⟪M.eigvec a, π⟫_ℂ * ((ξ j : ℂ) * ⟪π, M.eigvec a⟫_ℂ) =
        (((ξ i * ξ j * ‖⟪π, M.eigvec a⟫_ℂ‖ ^ 2 : ℝ) : ℂ)) := by
      calc (ξ i : ℂ) * ⟪M.eigvec a, π⟫_ℂ * ((ξ j : ℂ) * ⟪π, M.eigvec a⟫_ℂ)
          = ((ξ i : ℂ) * (ξ j : ℂ)) * (⟪M.eigvec a, π⟫_ℂ * ⟪π, M.eigvec a⟫_ℂ) := by ring
        _ = ((ξ i : ℂ) * (ξ j : ℂ)) * ((‖⟪π, M.eigvec a⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by rw [hinner a]
        _ = (((ξ i * ξ j * ‖⟪π, M.eigvec a⟫_ℂ‖ ^ 2 : ℝ) : ℂ)) := by push_cast; ring
    rw [hmul, Complex.ofReal_re]
    ring

/-- **Null outcome-wise rank characterization**: for any vector `|π⟩`, `rank(F^Q_ω) ≤ 1` iff
the vectors `a ↦ ⟨ψ_a | L_i | π⟩` lie in a single `1`-dimensional real subspace of `ℂ^r`. -/
theorem rank_outcomeQFIM_le_one_iff (M : MetrologyModel d r s) (π : EuclideanSpace ℂ (Fin d)) :
    (M.outcomeQFIM π).rank ≤ 1 ↔
      ∃ u : Fin r → ℂ, ∀ i : Fin s, ∃ c : ℝ, ∀ a : Fin r,
        braKet (M.eigvec a) (M.sld i) π = (c : ℂ) * u a := by
  constructor
  · intro hrank
    have hdiag_eq : ∀ k : Fin s, M.outcomeQFIM π k k =
        ∑ b : Fin r, M.prob b * ‖braKet (M.eigvec b) (M.sld k) π‖ ^ 2 := by
      intro k
      rw [M.outcomeQFIM_apply_eq_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      congr 1
      have hst : braKet π (M.sld k) (M.eigvec b) = star (braKet (M.eigvec b) (M.sld k) π) :=
        (star_braKet_of_isHermitian (M.sld_isHermitian k) _ _).symm
      rw [hst, norm_sq_eq_re_mul_star]
    by_cases h0 : ∀ i : Fin s, M.outcomeQFIM π i i = 0
    · refine ⟨0, fun i ↦ ⟨0, fun a ↦ ?_⟩⟩
      have hi := h0 i
      rw [hdiag_eq i] at hi
      have ha := (Finset.sum_eq_zero_iff_of_nonneg
        (fun b _ ↦ mul_nonneg (le_of_lt (M.prob_pos b)) (sq_nonneg _))).mp hi a
        (Finset.mem_univ a)
      rcases mul_eq_zero.mp ha with hp | hn
      · exact absurd hp (ne_of_gt (M.prob_pos a))
      · simp [norm_eq_zero.mp (sq_eq_zero_iff.mp hn)]
    · push Not at h0
      rcases h0 with ⟨i₀, hi₀⟩
      refine ⟨fun a ↦ braKet (M.eigvec a) (M.sld i₀) π, fun i ↦ ?_⟩
      let c : ℝ := M.outcomeQFIM π i i₀ / M.outcomeQFIM π i₀ i₀
      refine ⟨c, fun a ↦ ?_⟩
      have hcol_dep : ∀ k : Fin s, M.outcomeQFIM π i k = c * M.outcomeQFIM π i₀ k := by
        let R := LinearMap.range (M.outcomeQFIM π).mulVecLin
        let v₀ : Fin s → ℝ := M.outcomeQFIM π *ᵥ Pi.single i₀ 1
        let vi : Fin s → ℝ := M.outcomeQFIM π *ᵥ Pi.single i 1
        have hv₀_mem : v₀ ∈ R := ⟨Pi.single i₀ 1, rfl⟩
        have hvi_mem : vi ∈ R := ⟨Pi.single i 1, rfl⟩
        have hv₀_apply : ∀ k : Fin s, v₀ k = M.outcomeQFIM π k i₀ := fun k ↦ by
          simp [v₀]
        have hvi_apply : ∀ k : Fin s, vi k = M.outcomeQFIM π k i := fun k ↦ by
          simp [vi]
        have hv₀_ne : v₀ ≠ 0 := by
          intro h
          have hval : v₀ i₀ = 0 := congrFun h i₀
          rw [hv₀_apply] at hval
          exact hi₀ hval
        let w₀ : R := ⟨v₀, hv₀_mem⟩
        let wi : R := ⟨vi, hvi_mem⟩
        have hw₀_ne : w₀ ≠ 0 := fun h ↦ hv₀_ne (congrArg Subtype.val h)
        have hspan_top : Submodule.span ℝ ({w₀} : Set R) = ⊤ := by
          apply Submodule.eq_top_of_finrank_eq
          have hle : Module.finrank ℝ (Submodule.span ℝ ({w₀} : Set R)) ≤ Module.finrank ℝ R :=
            Submodule.finrank_le _
          have hge : 1 ≤ Module.finrank ℝ (Submodule.span ℝ ({w₀} : Set R)) := by
            rw [finrank_span_singleton hw₀_ne]
          have hR : Module.finrank ℝ R ≤ 1 := hrank
          omega
        have hmem : wi ∈ Submodule.span ℝ ({w₀} : Set R) := by rw [hspan_top]; trivial
        rcases Submodule.mem_span_singleton.mp hmem with ⟨t, ht⟩
        have htv : t • v₀ = vi := congrArg Subtype.val ht
        have hti₀ : t * M.outcomeQFIM π i₀ i₀ = M.outcomeQFIM π i₀ i := by
          have h1 := congrFun htv i₀
          simpa [hv₀_apply, hvi_apply] using h1
        have ht_eq : t = c := by
          dsimp only [c]
          rw [← M.outcomeQFIM_symm π i₀ i, ← hti₀, mul_div_cancel_right₀ _ hi₀]
        intro k
        have hk := congrFun htv k
        have hkv : t * M.outcomeQFIM π k i₀ = M.outcomeQFIM π k i := by
          simpa [hv₀_apply, hvi_apply] using hk
        rw [M.outcomeQFIM_symm π i k, M.outcomeQFIM_symm π i₀ k, ← ht_eq, hkv]
      have hminor : M.outcomeQFIM π i i - 2 * c * M.outcomeQFIM π i i₀ +
          c ^ 2 * M.outcomeQFIM π i₀ i₀ = 0 := by
        have h1 := hcol_dep i
        rw [M.outcomeQFIM_symm π i₀ i] at h1
        have h2 : c * M.outcomeQFIM π i₀ i₀ = M.outcomeQFIM π i i₀ := div_mul_cancel₀ _ hi₀
        have h3 : c ^ 2 * M.outcomeQFIM π i₀ i₀ = c * M.outcomeQFIM π i i₀ := by
          rw [sq, mul_assoc, h2]
        linarith [h1, h3]
      have hsum_sq : ∑ b : Fin r, M.prob b *
          ‖braKet (M.eigvec b) (M.sld i) π - (c : ℂ) * braKet (M.eigvec b) (M.sld i₀) π‖ ^ 2 =
          0 := by
        have hexp : ∑ b : Fin r, M.prob b *
            ‖braKet (M.eigvec b) (M.sld i) π - (c : ℂ) * braKet (M.eigvec b) (M.sld i₀) π‖ ^ 2 =
            M.outcomeQFIM π i i - 2 * c * M.outcomeQFIM π i i₀ +
              c ^ 2 * M.outcomeQFIM π i₀ i₀ := by
          rw [hdiag_eq i, hdiag_eq i₀, M.outcomeQFIM_apply_eq_sum π i i₀,
            Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          have hy : braKet π (M.sld i₀) (M.eigvec b) = star (braKet (M.eigvec b) (M.sld i₀) π) :=
            (star_braKet_of_isHermitian (M.sld_isHermitian i₀) _ _).symm
          rw [hy, norm_sub_ofReal_mul_sq']
          ring
        rw [hexp, hminor]
      have ha := (Finset.sum_eq_zero_iff_of_nonneg
        (fun b _ ↦ mul_nonneg (le_of_lt (M.prob_pos b)) (sq_nonneg _))).mp hsum_sq a
        (Finset.mem_univ a)
      rcases mul_eq_zero.mp ha with hp | hn
      · exact absurd hp (ne_of_gt (M.prob_pos a))
      · exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hn))
  · rintro ⟨u, hu⟩
    choose c hc using hu
    let α : ℝ := ∑ a : Fin r, M.prob a * ‖u a‖ ^ 2
    have hmat : M.outcomeQFIM π = Matrix.vecMulVec (α • c) c := by
      ext i j
      rw [M.outcomeQFIM_apply_eq_sum, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
      have hterm : ∀ a : Fin r,
          M.prob a * (braKet (M.eigvec a) (M.sld i) π * braKet π (M.sld j) (M.eigvec a)).re =
            c i * c j * (M.prob a * ‖u a‖ ^ 2) := by
        intro a
        have h1 : braKet (M.eigvec a) (M.sld i) π = (c i : ℂ) * u a := hc i a
        have h2 : braKet π (M.sld j) (M.eigvec a) = (c j : ℂ) * star (u a) := by
          rw [← star_braKet_of_isHermitian (M.sld_isHermitian j), hc j a, star_mul',
            Complex.star_def, Complex.conj_ofReal, mul_comm]
        rw [h1, h2]
        have hu2 : u a * star (u a) = ((‖u a‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        have hprod : ((c i : ℂ) * u a) * ((c j : ℂ) * star (u a)) =
            (((c i * c j * ‖u a‖ ^ 2 : ℝ) : ℂ)) := by
          calc ((c i : ℂ) * u a) * ((c j : ℂ) * star (u a))
              = ((c i : ℂ) * (c j : ℂ)) * (u a * star (u a)) := by ring
            _ = ((c i : ℂ) * (c j : ℂ)) * ((‖u a‖ ^ 2 : ℝ) : ℂ) := by rw [hu2]
            _ = (((c i * c j * ‖u a‖ ^ 2 : ℝ) : ℂ)) := by push_cast; ring
        rw [hprod, Complex.ofReal_re]
        ring
      simp_rw [hterm, ← Finset.mul_sum]
      ring
    rw [hmat]
    exact Matrix.rank_vecMulVec_le (α • c) c

/-! ### Theorem 1: Simultaneous Hollowization Theorem -/

/-- **Theorem 1 (Simultaneous Hollowization Theorem)** (`arXiv:2601.21801`, Theorem 1,
Eqs. (2)-(3) and Supplemental Material Section S1):
A rank-one POVM vector `|π⟩` saturates the outcome-wise QCRB if and only if
`⟨π | W_{ij,ab} | π⟩ = 0` for all `i ≠ j, a, b` and `⟨π | M_{i,ab} | π⟩ = 0` for all `i, a, b`. -/
theorem simultaneous_hollowization_theorem (M : MetrologyModel d r s)
    (π : EuclideanSpace ℂ (Fin d)) :
    M.IsOutcomeOptimal π ↔
      (∀ (i j : Fin s), i ≠ j → ∀ (a b : Fin r), braKet π (M.wOp i j a b) π = 0) ∧
      (∀ (i : Fin s) (a b : Fin r), braKet π (M.mOp i a b) π = 0) := by
  by_cases hprob : M.outcomeProb π ≠ 0
  · rw [M.isOutcomeOptimal_iff_of_prob_ne_zero hprob, M.outcomeCFIM_eq_outcomeQFIM_iff π hprob]
    constructor
    · intro hξ
      choose ξ hξ using hξ
      have hconj : ∀ i a, braKet (M.eigvec a) (M.sld i) π = (ξ i : ℂ) * ⟪M.eigvec a, π⟫_ℂ := by
        intro i a
        rw [← star_braKet_of_isHermitian (M.sld_isHermitian i), hξ i a, star_mul',
          Complex.star_def, Complex.conj_ofReal, inner_conj_symm (𝕜 := ℂ) (M.eigvec a) π, mul_comm]
      constructor
      · intro i j _ a b
        rw [M.braKet_wOp, hξ i a, hξ j a, hconj i b, hconj j b]
        ring
      · intro i a b
        rw [M.braKet_mOp, hξ i a, hconj i b]
        ring
    · rintro ⟨_, hM⟩ i
      have hne : ∃ b₀ : Fin r, ⟪π, M.eigvec b₀⟫_ℂ ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hprob ((M.outcomeProb_eq_zero_iff π).mpr hall)
      rcases hne with ⟨b₀, hb₀⟩
      have hb₀_conj : ⟪M.eigvec b₀, π⟫_ℂ ≠ 0 := by
        rw [← inner_conj_symm (M.eigvec b₀) π]
        exact star_ne_zero.mpr hb₀
      have hdiag := hM i b₀ b₀
      rw [M.braKet_mOp, sub_eq_zero] at hdiag
      let z : ℂ := braKet π (M.sld i) (M.eigvec b₀) / ⟪π, M.eigvec b₀⟫_ℂ
      have hstar_den : star ⟪π, M.eigvec b₀⟫_ℂ = ⟪M.eigvec b₀, π⟫_ℂ :=
        inner_conj_symm (M.eigvec b₀) π
      have hz_real : star z = z := by
        dsimp only [z]
        rw [star_div₀, star_braKet_of_isHermitian (M.sld_isHermitian i), hstar_den,
          div_eq_div_iff hb₀_conj hb₀, mul_comm (braKet (M.eigvec b₀) (M.sld i) π)]
        exact hdiag.symm
      have hz_eq : (z.re : ℂ) = z :=
        Complex.ext rfl (by simp [Complex.conj_eq_iff_im.mp hz_real])
      refine ⟨z.re, fun a ↦ ?_⟩
      have hEq := hM i a b₀
      rw [M.braKet_mOp, sub_eq_zero] at hEq
      have hcb : braKet (M.eigvec b₀) (M.sld i) π = z * ⟪M.eigvec b₀, π⟫_ℂ := by
        have h1 : braKet (M.eigvec b₀) (M.sld i) π = star z * ⟪M.eigvec b₀, π⟫_ℂ := by
          dsimp only [z]
          rw [star_div₀, star_braKet_of_isHermitian (M.sld_isHermitian i), hstar_den,
            div_mul_cancel₀ _ hb₀_conj]
        rwa [hz_real] at h1
      rw [hcb] at hEq
      have hmul : braKet π (M.sld i) (M.eigvec a) * ⟪M.eigvec b₀, π⟫_ℂ =
          (z * ⟪π, M.eigvec a⟫_ℂ) * ⟪M.eigvec b₀, π⟫_ℂ := by
        rw [hEq]; ring
      rw [hz_eq]
      exact mul_right_cancel₀ hb₀_conj hmul
  · have hprob0 : M.outcomeProb π = 0 := not_not.mp hprob
    have hzero : ∀ a : Fin r, ⟪π, M.eigvec a⟫_ℂ = 0 := (M.outcomeProb_eq_zero_iff π).mp hprob0
    have hzero' : ∀ a : Fin r, ⟪M.eigvec a, π⟫_ℂ = 0 := fun a ↦ by
      rw [← inner_conj_symm (M.eigvec a) π, hzero a, map_zero]
    rw [M.isOutcomeOptimal_iff_of_prob_eq_zero hprob0]
    constructor
    · rintro ⟨u, hu⟩
      choose c hc using hu
      have hconj : ∀ i a, braKet π (M.sld i) (M.eigvec a) = (c i : ℂ) * star (u a) := by
        intro i a
        rw [← star_braKet_of_isHermitian (M.sld_isHermitian i), hc i a, star_mul',
          Complex.star_def, Complex.conj_ofReal, mul_comm]
      constructor
      · intro i j _ a b
        rw [M.braKet_wOp, hconj i a, hconj j a, hc i b, hc j b]
        ring
      · intro i a b
        rw [M.braKet_mOp, hzero a, hzero' b]
        ring
    · rintro ⟨hW, _⟩
      by_cases hall : ∀ (i : Fin s) (a : Fin r), braKet (M.eigvec a) (M.sld i) π = 0
      · exact ⟨0, fun i ↦ ⟨0, fun a ↦ by simp [hall i a]⟩⟩
      · push Not at hall
        rcases hall with ⟨j₀, b₀, hne⟩
        have hne_conj : braKet π (M.sld j₀) (M.eigvec b₀) ≠ 0 := by
          rw [← star_braKet_of_isHermitian (M.sld_isHermitian j₀)]
          exact star_ne_zero.mpr hne
        refine ⟨fun a ↦ braKet (M.eigvec a) (M.sld j₀) π, fun i ↦ ?_⟩
        by_cases hij : i = j₀
        · subst hij
          exact ⟨1, fun a ↦ by simp⟩
        · have hdiag := hW i j₀ hij b₀ b₀
          rw [M.braKet_wOp, sub_eq_zero] at hdiag
          let η : ℂ := braKet (M.eigvec b₀) (M.sld i) π / braKet (M.eigvec b₀) (M.sld j₀) π
          have hη_real : star η = η := by
            dsimp only [η]
            rw [star_div₀, star_braKet_of_isHermitian (M.sld_isHermitian i),
              star_braKet_of_isHermitian (M.sld_isHermitian j₀),
              div_eq_div_iff hne_conj hne, mul_comm (braKet (M.eigvec b₀) (M.sld i) π)]
            exact hdiag
          have hη_eq : (η.re : ℂ) = η :=
            Complex.ext rfl (by simp [Complex.conj_eq_iff_im.mp hη_real])
          refine ⟨η.re, fun a ↦ ?_⟩
          have hEq := hW i j₀ hij b₀ a
          rw [M.braKet_wOp, sub_eq_zero] at hEq
          have hi_b₀ : braKet π (M.sld i) (M.eigvec b₀) =
              η * braKet π (M.sld j₀) (M.eigvec b₀) := by
            have h1 : braKet π (M.sld i) (M.eigvec b₀) =
                star η * braKet π (M.sld j₀) (M.eigvec b₀) := by
              dsimp only [η]
              rw [star_div₀, star_braKet_of_isHermitian (M.sld_isHermitian i),
                star_braKet_of_isHermitian (M.sld_isHermitian j₀),
                div_mul_cancel₀ _ hne_conj]
            rwa [hη_real] at h1
          rw [hi_b₀] at hEq
          have hmul : braKet π (M.sld j₀) (M.eigvec b₀) * braKet (M.eigvec a) (M.sld i) π =
              braKet π (M.sld j₀) (M.eigvec b₀) * (η * braKet (M.eigvec a) (M.sld j₀) π) := by
            calc braKet π (M.sld j₀) (M.eigvec b₀) * braKet (M.eigvec a) (M.sld i) π
                = η * braKet π (M.sld j₀) (M.eigvec b₀) * braKet (M.eigvec a) (M.sld j₀) π :=
                    hEq.symm
              _ = braKet π (M.sld j₀) (M.eigvec b₀) * (η * braKet (M.eigvec a) (M.sld j₀) π) := by
                    ring
          rw [hη_eq]
          exact mul_left_cancel₀ hne_conj hmul

/-- Scaling invariance of outcome-wise optimality (`arXiv:2601.21801`, footnote 1):
multiplying `|π⟩` by any scalar `α ∈ ℂ` preserves optimality. -/
theorem isOutcomeOptimal_smul (M : MetrologyModel d r s) (π : EuclideanSpace ℂ (Fin d))
    (α : ℂ) (h : M.IsOutcomeOptimal π) : M.IsOutcomeOptimal (α • π) := by
  rw [M.simultaneous_hollowization_theorem] at h ⊢
  refine ⟨fun i j hij a b ↦ ?_, fun i a b ↦ ?_⟩
  · rw [braKet_smul_left, braKet_smul_right, h.1 i j hij a b, mul_zero, mul_zero]
  · rw [braKet_smul_left, braKet_smul_right, h.2 i a b, mul_zero, mul_zero]

/-- Nonzero scaling invariance (`↔` form) of outcome-wise optimality. -/
theorem isOutcomeOptimal_smul_iff (M : MetrologyModel d r s) (π : EuclideanSpace ℂ (Fin d))
    {α : ℂ} (hα : α ≠ 0) : M.IsOutcomeOptimal (α • π) ↔ M.IsOutcomeOptimal π := by
  refine ⟨fun h ↦ ?_, M.isOutcomeOptimal_smul π α⟩
  have := M.isOutcomeOptimal_smul (α • π) α⁻¹ h
  rwa [smul_smul, inv_mul_cancel₀ hα, one_smul] at this

/-- `U(1)` gauge invariance of the hollowization operators under phase redefinitions
`|ψ_a⟩ ↦ e^{i θ_a} |ψ_a⟩` (`arXiv:2601.21801`, footnote 1). -/
theorem hollowization_u1_gauge_invariance (M : MetrologyModel d r s) (θ : Fin r → ℝ)
    (π : EuclideanSpace ℂ (Fin d)) :
    let phase : Fin r → ℂ := fun a ↦ Complex.exp (Complex.I * (θ a : ℂ))
    let eigvec' : Fin r → EuclideanSpace ℂ (Fin d) := fun a ↦ phase a • M.eigvec a
    (∀ i j a b,
      braKet π (M.sld i * ketBra (eigvec' a) (eigvec' b) * M.sld j -
        M.sld j * ketBra (eigvec' a) (eigvec' b) * M.sld i) π =
        phase a * star (phase b) * braKet π (M.wOp i j a b) π) ∧
    (∀ i a b,
      braKet π (matComm (M.sld i) (ketBra (eigvec' a) (eigvec' b))) π =
        phase a * star (phase b) * braKet π (M.mOp i a b) π) := by
  intro phase eigvec'
  have hket : ∀ a b : Fin r,
      ketBra (eigvec' a) (eigvec' b) = (phase a * star (phase b)) • M.outerProd a b := by
    intro a b
    ext p q
    rw [M.outerProd_eq_ketBra]
    simp only [ketBra_apply, eigvec', Matrix.smul_apply, smul_eq_mul,
      WithLp.ofLp_smul, Pi.smul_apply, star_mul']
    ring
  constructor
  · intro i j a b
    rw [hket, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, ← smul_sub,
      braKet_smul, M.wOp_eq_sub]
  · intro i a b
    rw [hket, matComm_eq_sub, Matrix.mul_smul, Matrix.smul_mul, ← smul_sub, braKet_smul,
      M.mOp_eq_matComm, matComm_eq_sub]

/-- Same-parameter pair compatibility (`arXiv:2601.21801`, p. 2):
any eigenvector `|π⟩` of `L_i` automatically satisfies `⟨π | M_{i,ab} | π⟩ = 0` for all `a, b`. -/
theorem braKet_mOp_eq_zero_of_eigenvector (M : MetrologyModel d r s) (i : Fin s)
    (π : EuclideanSpace ℂ (Fin d)) (μ : ℝ)
    (heig : M.sld i *ᵥ π.ofLp = (μ : ℂ) • π.ofLp) (a b : Fin r) :
    braKet π (M.mOp i a b) π = 0 := by
  rw [M.braKet_mOp]
  have hR : braKet (M.eigvec b) (M.sld i) π = (μ : ℂ) * ⟪M.eigvec b, π⟫_ℂ := by
    rw [braKet_eq_inner_mulVec, heig]
    have hto : WithLp.toLp 2 ((μ : ℂ) • π.ofLp) = (μ : ℂ) • π := rfl
    rw [hto, inner_smul_right]
  have hL : braKet π (M.sld i) (M.eigvec a) = (μ : ℂ) * ⟪π, M.eigvec a⟫_ℂ := by
    rw [← star_braKet_of_isHermitian (M.sld_isHermitian i), braKet_eq_inner_mulVec, heig]
    have hto : WithLp.toLp 2 ((μ : ℂ) • π.ofLp) = (μ : ℂ) • π := rfl
    rw [hto, inner_smul_right, star_mul', Complex.star_def, Complex.conj_ofReal,
      inner_conj_symm π (M.eigvec a), mul_comm]
  rw [hL, hR]
  ring

/-! ### Necessity of the Partial Commutativity Condition (PCC) -/

/-- `W_{ij,ab}` is traceless for all `i ≠ j, a, b` iff PCC holds (`arXiv:2601.21801`, Eq. (6)). -/
theorem trace_wOp_eq_zero_iff_pcc (M : MetrologyModel d r s) :
    (∀ (i j : Fin s), i ≠ j → ∀ (a b : Fin r), (M.wOp i j a b).trace = 0) ↔ M.SatisfiesPCC := by
  rw [M.satisfiesPCC_iff]
  constructor
  · intro h i j a b
    by_cases hij : i = j
    · subst hij; simp [matComm_eq_sub]
    · have h1 := h j i (Ne.symm hij) b a
      rwa [M.trace_wOp] at h1
  · intro h i j _ a b
    rw [M.trace_wOp]
    exact h j i b a

/-- **Necessity of PCC** (`arXiv:2601.21801`, p. 2):
if a rank-one POVM saturates the QCRB, then PCC holds. -/
theorem pcc_of_isOptimalRankOnePOVM {Ω : Type*} [Fintype Ω] (M : MetrologyModel d r s)
    (P : RankOnePOVM Ω d) (hP : M.IsOptimalRankOnePOVM P) : M.SatisfiesPCC := by
  rw [M.isOptimalRankOnePOVM_iff] at hP
  rw [← M.trace_wOp_eq_zero_iff_pcc]
  intro i j hij a b
  have hsum : (M.wOp i j a b).trace =
      ∑ ω : Ω, braKet (P.vec ω) (M.wOp i j a b) (P.vec ω) := by
    calc (M.wOp i j a b).trace
        = (M.wOp i j a b * 1).trace := by rw [Matrix.mul_one]
      _ = (M.wOp i j a b * ∑ ω : Ω, Cslib.Quantum.pureState (P.vec ω)).trace := by
            rw [P.sum_pureState]
      _ = ∑ ω : Ω, (M.wOp i j a b * Cslib.Quantum.pureState (P.vec ω)).trace := by
            rw [Matrix.mul_sum, Matrix.trace_sum]
      _ = ∑ ω : Ω, braKet (P.vec ω) (M.wOp i j a b) (P.vec ω) := by
            simp_rw [trace_mul_pureState]
  rw [hsum]
  exact Finset.sum_eq_zero fun ω _ ↦
    ((M.simultaneous_hollowization_theorem (P.vec ω)).mp (hP ω)).1 i j hij a b

/-- If the QCRB is saturable by any rank-one POVM, then PCC holds. -/
theorem pcc_of_isQCRBSaturable (M : MetrologyModel d r s) (h : M.IsQCRBSaturable) :
    M.SatisfiesPCC := by
  rw [M.isQCRBSaturable_iff] at h
  rcases h with ⟨_, P, hP⟩
  exact M.pcc_of_isOptimalRankOnePOVM P hP

/-! ### Observation S1 and Reduced Pair-Hollowization Theorem (Section S2) -/

/-- **Observation S1** (`arXiv:2601.21801`, Observation S1, `obs:non-singular`, Eq. (S15)):
If `F^Q_ω ≠ 0`, then there exist a central parameter `i₀` and central eigenstate `a₀`
such that `⟨ψ_{a₀} | L_{i₀} | π⟩ ≠ 0`. -/
theorem exists_central_pair_of_outcomeQFIM_ne_zero (M : MetrologyModel d r s)
    (π : EuclideanSpace ℂ (Fin d)) (h : M.outcomeQFIM π ≠ 0) :
    ∃ (i₀ : Fin s) (a₀ : Fin r), braKet (M.eigvec a₀) (M.sld i₀) π ≠ 0 := by
  by_contra hall
  push Not at hall
  apply h
  ext i j
  rw [M.outcomeQFIM_apply_eq_sum, Matrix.zero_apply]
  exact Finset.sum_eq_zero fun a _ ↦ by simp [hall i a]

/-- **Reduced Pair-Hollowization Theorem** (`arXiv:2601.21801`, Eqs. (4)-(5), `eq:W-opt-pair`,
`eq:M-opt-pair`, and Supplemental Material Section S2):
For any central pair `(i₀, a₀)` with `⟨ψ_{a₀} | L_{i₀} | π⟩ ≠ 0`, outcome-wise QCRB saturation
is equivalent to the reduced system `⟨π | W_{i₀ j, a₀ b} | π⟩ = 0` (`j ≠ i₀, b`) and
`⟨π | M_{i₀, a₀ b} | π⟩ = 0` (`b`). -/
theorem pair_hollowization_theorem (M : MetrologyModel d r s) (π : EuclideanSpace ℂ (Fin d))
    (i₀ : Fin s) (a₀ : Fin r) (h₀ : braKet (M.eigvec a₀) (M.sld i₀) π ≠ 0) :
    M.IsOutcomeOptimal π ↔
      (∀ (j : Fin s), j ≠ i₀ → ∀ (b : Fin r), braKet π (M.wOp i₀ j a₀ b) π = 0) ∧
      (∀ (b : Fin r), braKet π (M.mOp i₀ a₀ b) π = 0) := by
  rw [M.simultaneous_hollowization_theorem]
  constructor
  · rintro ⟨hW, hM⟩
    exact ⟨fun j hj b ↦ hW i₀ j (Ne.symm hj) a₀ b, fun b ↦ hM i₀ a₀ b⟩
  · rintro ⟨hW₀, hM₀⟩
    have h₀_conj : braKet π (M.sld i₀) (M.eigvec a₀) ≠ 0 := by
      rw [← star_braKet_of_isHermitian (M.sld_isHermitian i₀)]
      exact star_ne_zero.mpr h₀
    have hη : ∀ j : Fin s, ∃ η : ℝ, ∀ b : Fin r,
        braKet (M.eigvec b) (M.sld j) π = (η : ℂ) * braKet (M.eigvec b) (M.sld i₀) π := by
      intro j
      by_cases hj : j = i₀
      · subst hj; exact ⟨1, fun b ↦ by simp⟩
      · have hdiag := hW₀ j hj a₀
        rw [M.braKet_wOp, sub_eq_zero] at hdiag
        let η : ℂ := braKet (M.eigvec a₀) (M.sld j) π / braKet (M.eigvec a₀) (M.sld i₀) π
        have hη_real : star η = η := by
          dsimp only [η]
          rw [star_div₀, star_braKet_of_isHermitian (M.sld_isHermitian j),
            star_braKet_of_isHermitian (M.sld_isHermitian i₀),
            div_eq_div_iff h₀_conj h₀, mul_comm (braKet (M.eigvec a₀) (M.sld j) π)]
          exact hdiag.symm
        have hη_eq : (η.re : ℂ) = η :=
          Complex.ext rfl (by simp [Complex.conj_eq_iff_im.mp hη_real])
        refine ⟨η.re, fun b ↦ ?_⟩
        have hEq := hW₀ j hj b
        rw [M.braKet_wOp, sub_eq_zero] at hEq
        have hj_a₀ : braKet π (M.sld j) (M.eigvec a₀) =
            η * braKet π (M.sld i₀) (M.eigvec a₀) := by
          have h1 : braKet π (M.sld j) (M.eigvec a₀) =
              star η * braKet π (M.sld i₀) (M.eigvec a₀) := by
            dsimp only [η]
            rw [star_div₀, star_braKet_of_isHermitian (M.sld_isHermitian j),
              star_braKet_of_isHermitian (M.sld_isHermitian i₀), div_mul_cancel₀ _ h₀_conj]
          rwa [hη_real] at h1
        rw [hj_a₀] at hEq
        have hmul : braKet π (M.sld i₀) (M.eigvec a₀) * braKet (M.eigvec b) (M.sld j) π =
            braKet π (M.sld i₀) (M.eigvec a₀) * (η * braKet (M.eigvec b) (M.sld i₀) π) := by
          calc braKet π (M.sld i₀) (M.eigvec a₀) * braKet (M.eigvec b) (M.sld j) π
              = η * braKet π (M.sld i₀) (M.eigvec a₀) * braKet (M.eigvec b) (M.sld i₀) π := hEq
            _ = braKet π (M.sld i₀) (M.eigvec a₀) * (η * braKet (M.eigvec b) (M.sld i₀) π) := by
                  ring
        rw [hη_eq]
        exact mul_left_cancel₀ h₀_conj hmul
    have hκ : ∃ κ : ℝ, ∀ b : Fin r,
        ⟪M.eigvec b, π⟫_ℂ = (κ : ℂ) * braKet (M.eigvec b) (M.sld i₀) π := by
      have hdiag := hM₀ a₀
      rw [M.braKet_mOp, sub_eq_zero] at hdiag
      let κ : ℂ := ⟪M.eigvec a₀, π⟫_ℂ / braKet (M.eigvec a₀) (M.sld i₀) π
      have hstar_num : star ⟪M.eigvec a₀, π⟫_ℂ = ⟪π, M.eigvec a₀⟫_ℂ :=
        inner_conj_symm π (M.eigvec a₀)
      have hκ_real : star κ = κ := by
        dsimp only [κ]
        rw [star_div₀, star_braKet_of_isHermitian (M.sld_isHermitian i₀), hstar_num,
          div_eq_div_iff h₀_conj h₀, mul_comm ⟪M.eigvec a₀, π⟫_ℂ]
        exact hdiag.symm
      have hκ_eq : (κ.re : ℂ) = κ :=
        Complex.ext rfl (by simp [Complex.conj_eq_iff_im.mp hκ_real])
      refine ⟨κ.re, fun b ↦ ?_⟩
      have hEq := hM₀ b
      rw [M.braKet_mOp, sub_eq_zero] at hEq
      have hπ_a₀ : ⟪π, M.eigvec a₀⟫_ℂ = κ * braKet π (M.sld i₀) (M.eigvec a₀) := by
        have h1 : ⟪π, M.eigvec a₀⟫_ℂ = star κ * braKet π (M.sld i₀) (M.eigvec a₀) := by
          dsimp only [κ]
          rw [star_div₀, star_braKet_of_isHermitian (M.sld_isHermitian i₀), hstar_num,
            div_mul_cancel₀ _ h₀_conj]
        rwa [hκ_real] at h1
      rw [hπ_a₀] at hEq
      have hmul : braKet π (M.sld i₀) (M.eigvec a₀) * ⟪M.eigvec b, π⟫_ℂ =
          braKet π (M.sld i₀) (M.eigvec a₀) * (κ * braKet (M.eigvec b) (M.sld i₀) π) := by
        calc braKet π (M.sld i₀) (M.eigvec a₀) * ⟪M.eigvec b, π⟫_ℂ
            = κ * braKet π (M.sld i₀) (M.eigvec a₀) * braKet (M.eigvec b) (M.sld i₀) π := hEq
          _ = braKet π (M.sld i₀) (M.eigvec a₀) * (κ * braKet (M.eigvec b) (M.sld i₀) π) := by
                ring
      rw [hκ_eq]
      exact mul_left_cancel₀ h₀_conj hmul
    choose η hη using hη
    rcases hκ with ⟨κ, hκ⟩
    have hη_conj : ∀ j a,
        braKet π (M.sld j) (M.eigvec a) = (η j : ℂ) * braKet π (M.sld i₀) (M.eigvec a) := by
      intro j a
      rw [← star_braKet_of_isHermitian (M.sld_isHermitian j), hη j a, star_mul',
        Complex.star_def, Complex.conj_ofReal, ← Complex.star_def,
        star_braKet_of_isHermitian (M.sld_isHermitian i₀), mul_comm]
    have hκ_conj : ∀ a, ⟪π, M.eigvec a⟫_ℂ = (κ : ℂ) * braKet π (M.sld i₀) (M.eigvec a) := by
      intro a
      rw [← inner_conj_symm π (M.eigvec a), hκ a, map_mul, Complex.conj_ofReal,
        ← Complex.star_def, star_braKet_of_isHermitian (M.sld_isHermitian i₀)]
    constructor
    · intro i j _ a b
      rw [M.braKet_wOp, hη_conj i a, hη_conj j a, hη i b, hη j b]
      ring
    · intro i a b
      rw [M.braKet_mOp, hη_conj i a, hκ b, hκ_conj a, hη i b]
      ring

/-! ### Geometric equivalence: `|π⟩⟨π| ∈ 𝒱_⊥`, convex hull, and dimension bound -/

private theorem inner_wHerm_pureStateHerm_eq_zero_iff (M : MetrologyModel d r s)
    (i j : Fin s) (β : SupportBasisIdx r) (π : EuclideanSpace ℂ (Fin d)) :
    ⟪M.wHerm i j β, pureStateHerm π⟫_ℝ = 0 ↔ braKet π (M.wAntiHerm i j β) π = 0 := by
  rw [inner_pureStateHerm, M.coe_wHerm, braKet_smul, Complex.I_mul_re]
  have hre : (braKet π (M.wAntiHerm i j β) π).re = 0 :=
    re_braKet_self_of_isAntiHermitian (M.wAntiHerm_isAntiHermitian i j β) π
  constructor
  · intro him
    have him0 : (braKet π (M.wAntiHerm i j β) π).im = 0 := neg_eq_zero.mp him
    exact Complex.ext (by simp [hre]) (by simp [him0])
  · intro h0
    rw [h0, Complex.zero_im, neg_zero]

private theorem inner_mHerm_pureStateHerm_eq_zero_iff (M : MetrologyModel d r s)
    (i : Fin s) (β : SupportBasisIdx r) (π : EuclideanSpace ℂ (Fin d)) :
    ⟪M.mHerm i β, pureStateHerm π⟫_ℝ = 0 ↔ braKet π (M.mAntiHerm i β) π = 0 := by
  rw [inner_pureStateHerm, M.coe_mHerm, braKet_smul, Complex.I_mul_re]
  have hre : (braKet π (M.mAntiHerm i β) π).re = 0 :=
    re_braKet_self_of_isAntiHermitian (M.mAntiHerm_isAntiHermitian i β) π
  constructor
  · intro him
    have him0 : (braKet π (M.mAntiHerm i β) π).im = 0 := neg_eq_zero.mp him
    exact Complex.ext (by simp [hre]) (by simp [him0])
  · intro h0
    rw [h0, Complex.zero_im, neg_zero]

private theorem braKet_neg_mat {n : ℕ} (u : EuclideanSpace ℂ (Fin n))
    (A : Matrix (Fin n) (Fin n) ℂ) (v : EuclideanSpace ℂ (Fin n)) :
    braKet u (-A) v = -braKet u A v := by
  have h : -A = (-1 : ℂ) • A := by simp
  rw [h, braKet_smul]; ring

/-- **Geometric equivalence** (`arXiv:2601.21801`, Eq. (8), `eq:Tr-condition`):
A rank-one operator `|π⟩⟨π|` saturates the outcome-wise QCRB if and only if
`pureStateHerm π ∈ M.hollowOrtho` (`|π⟩⟨π| ∈ 𝒱_⊥`). -/
theorem isOutcomeOptimal_iff_mem_hollowOrtho (M : MetrologyModel d r s)
    (π : EuclideanSpace ℂ (Fin d)) :
    M.IsOutcomeOptimal π ↔ pureStateHerm π ∈ M.hollowOrtho := by
  rw [M.simultaneous_hollowization_theorem, M.mem_hollowOrtho_iff]
  have hW_iff :
      (∀ (i j : Fin s), i ≠ j → ∀ (a b : Fin r), braKet π (M.wOp i j a b) π = 0) ↔
      (∀ (i j : Fin s) (β : SupportBasisIdx r), ⟪M.wHerm i j β, pureStateHerm π⟫_ℝ = 0) := by
    simp_rw [M.inner_wHerm_pureStateHerm_eq_zero_iff]
    constructor
    · intro hW i j β
      by_cases hij : i = j
      · subst hij
        have h0 : M.wHerm i i β = 0 := M.wHerm_self i β
        have h1 : (M.wHerm i i β : Matrix (Fin d) (Fin d) ℂ) = 0 := congrArg Subtype.val h0
        rw [M.coe_wHerm] at h1
        have h2 : M.wAntiHerm i i β = 0 := by
          have := congrArg (fun X ↦ (-Complex.I) • X) h1
          simpa [smul_smul] using this
        rw [h2, braKet_zero]
      · cases β with
        | diag a => rw [M.wAntiHerm_diag]; exact hW i j hij a a
        | sym a b hab =>
          rw [M.wAntiHerm_sym i j hab, braKet_add, hW i j hij a b, hW i j hij b a, add_zero]
        | antisym a b hab =>
          rw [M.wAntiHerm_antisym i j hab, braKet_smul, braKet_sub, hW i j hij a b, hW i j hij b a,
            sub_self, mul_zero]
    · intro hW i j _ a b
      rcases lt_trichotomy a b with hab | rfl | hba
      · have h1 := hW i j (.sym a b hab)
        have h2 := hW i j (.antisym a b hab)
        rw [M.wAntiHerm_sym i j hab, braKet_add] at h1
        rw [M.wAntiHerm_antisym i j hab, braKet_smul, braKet_sub] at h2
        have hsub : braKet π (M.wOp i j a b) π - braKet π (M.wOp i j b a) π = 0 :=
          (mul_eq_zero.mp h2).resolve_left (neg_ne_zero.mpr Complex.I_ne_zero)
        have h2x : (2 : ℂ) * braKet π (M.wOp i j a b) π = 0 := by linear_combination h1 + hsub
        exact (mul_eq_zero.mp h2x).resolve_left (by norm_num)
      · simpa only [M.wAntiHerm_diag] using hW i j (.diag a)
      · have h1 := hW i j (.sym b a hba)
        have h2 := hW i j (.antisym b a hba)
        rw [M.wAntiHerm_sym i j hba, braKet_add] at h1
        rw [M.wAntiHerm_antisym i j hba, braKet_smul, braKet_sub] at h2
        have hsub : braKet π (M.wOp i j b a) π - braKet π (M.wOp i j a b) π = 0 :=
          (mul_eq_zero.mp h2).resolve_left (neg_ne_zero.mpr Complex.I_ne_zero)
        have h2x : (2 : ℂ) * braKet π (M.wOp i j a b) π = 0 := by linear_combination h1 - hsub
        exact (mul_eq_zero.mp h2x).resolve_left (by norm_num)
  have hM_iff :
      (∀ (i : Fin s) (a b : Fin r), braKet π (M.mOp i a b) π = 0) ↔
      (∀ (i : Fin s) (β : SupportBasisIdx r), ⟪M.mHerm i β, pureStateHerm π⟫_ℝ = 0) := by
    simp_rw [M.inner_mHerm_pureStateHerm_eq_zero_iff]
    constructor
    · intro hM i β
      cases β with
      | diag a =>
        rw [M.mAntiHerm_diag, braKet_neg_mat, hM i a a, neg_zero]
      | sym a b hab =>
        rw [M.mAntiHerm_sym i hab, braKet_neg_mat, braKet_add, hM i a b, hM i b a, add_zero,
          neg_zero]
      | antisym a b hab =>
        rw [M.mAntiHerm_antisym i hab, braKet_smul, braKet_sub, hM i a b, hM i b a,
          sub_self, mul_zero]
    · intro hM i a b
      rcases lt_trichotomy a b with hab | rfl | hba
      · have h1 := hM i (.sym a b hab)
        have h2 := hM i (.antisym a b hab)
        rw [M.mAntiHerm_sym i hab, braKet_neg_mat, neg_eq_zero, braKet_add] at h1
        rw [M.mAntiHerm_antisym i hab, braKet_smul, braKet_sub] at h2
        have hsub : braKet π (M.mOp i a b) π - braKet π (M.mOp i b a) π = 0 :=
          (mul_eq_zero.mp h2).resolve_left Complex.I_ne_zero
        have h2x : (2 : ℂ) * braKet π (M.mOp i a b) π = 0 := by linear_combination h1 + hsub
        exact (mul_eq_zero.mp h2x).resolve_left (by norm_num)
      · have h1 := hM i (.diag a)
        rw [M.mAntiHerm_diag, braKet_neg_mat, neg_eq_zero] at h1
        exact h1
      · have h1 := hM i (.sym b a hba)
        have h2 := hM i (.antisym b a hba)
        rw [M.mAntiHerm_sym i hba, braKet_neg_mat, neg_eq_zero, braKet_add] at h1
        rw [M.mAntiHerm_antisym i hba, braKet_smul, braKet_sub] at h2
        have hsub : braKet π (M.mOp i b a) π - braKet π (M.mOp i a b) π = 0 :=
          (mul_eq_zero.mp h2).resolve_left Complex.I_ne_zero
        have h2x : (2 : ℂ) * braKet π (M.mOp i a b) π = 0 := by linear_combination h1 - hsub
        exact (mul_eq_zero.mp h2x).resolve_left (by norm_num)
  exact and_congr hW_iff hM_iff

/-- **Convex hull geometric criterion** (`arXiv:2601.21801`, Eq. (10)):
a rank-one POVM saturates the QCRB iff the convex hull of its effects lies in `𝒱_⊥`. -/
theorem isOptimalRankOnePOVM_iff_convexHull_subset {Ω : Type*} [Fintype Ω]
    (M : MetrologyModel d r s) (P : RankOnePOVM Ω d) :
    M.IsOptimalRankOnePOVM P ↔
      convexHull ℝ (Set.range fun ω : Ω ↦ pureStateHerm (P.vec ω)) ⊆
        (M.hollowOrtho : Set (HermMat d)) := by
  rw [M.isOptimalRankOnePOVM_iff]
  constructor
  · intro h
    refine convexHull_min ?_ (Submodule.convex M.hollowOrtho)
    rintro _ ⟨ω, rfl⟩
    exact (M.isOutcomeOptimal_iff_mem_hollowOrtho (P.vec ω)).mp (h ω)
  · intro h ω
    exact (M.isOutcomeOptimal_iff_mem_hollowOrtho (P.vec ω)).mpr
      (h (subset_convexHull ℝ _ ⟨ω, rfl⟩))

private theorem inner_wHerm_oneHerm_eq_zero_iff (M : MetrologyModel d r s)
    (i j : Fin s) (β : SupportBasisIdx r) :
    ⟪M.wHerm i j β, oneHerm d⟫_ℝ = 0 ↔ (M.wAntiHerm i j β).trace = 0 := by
  rw [inner_oneHerm, M.coe_wHerm, Matrix.trace_smul, smul_eq_mul, Complex.I_mul_re]
  have hre : (M.wAntiHerm i j β).trace.re = 0 := by
    have hstar : star (M.wAntiHerm i j β).trace = -(M.wAntiHerm i j β).trace := by
      rw [← Matrix.trace_conjTranspose, M.wAntiHerm_isAntiHermitian i j β, Matrix.trace_neg]
    have hr := congrArg Complex.re hstar
    simp only [Complex.star_def, Complex.conj_re, Complex.neg_re] at hr
    linarith
  constructor
  · intro him
    have him0 : (M.wAntiHerm i j β).trace.im = 0 := neg_eq_zero.mp him
    exact Complex.ext (by simp [hre]) (by simp [him0])
  · intro h0
    rw [h0, Complex.zero_im, neg_zero]

private theorem inner_mHerm_oneHerm_eq_zero (M : MetrologyModel d r s)
    (i : Fin s) (β : SupportBasisIdx r) :
    ⟪M.mHerm i β, oneHerm d⟫_ℝ = 0 := by
  rw [inner_oneHerm, M.coe_mHerm, Matrix.trace_smul, smul_eq_mul, M.mAntiHerm_eq_matComm,
    trace_matComm, mul_zero, Complex.zero_re]

/-- **Identity-membership equivalence** (`arXiv:2601.21801`, p. 3):
`1 ∈ 𝒱_⊥` if and only if PCC holds. -/
theorem oneHerm_mem_hollowOrtho_iff_pcc (M : MetrologyModel d r s) :
    oneHerm d ∈ M.hollowOrtho ↔ M.SatisfiesPCC := by
  rw [M.mem_hollowOrtho_iff, ← M.trace_wOp_eq_zero_iff_pcc]
  rw [and_iff_left (fun i β ↦ M.inner_mHerm_oneHerm_eq_zero i β)]
  simp_rw [M.inner_wHerm_oneHerm_eq_zero_iff]
  constructor
  · intro hW i j _ a b
    rcases lt_trichotomy a b with hab | rfl | hba
    · have h1 := hW i j (.sym a b hab)
      have h2 := hW i j (.antisym a b hab)
      rw [M.wAntiHerm_sym i j hab, Matrix.trace_add] at h1
      rw [M.wAntiHerm_antisym i j hab, Matrix.trace_smul, smul_eq_mul, Matrix.trace_sub] at h2
      have hsub : (M.wOp i j a b).trace - (M.wOp i j b a).trace = 0 :=
        (mul_eq_zero.mp h2).resolve_left (neg_ne_zero.mpr Complex.I_ne_zero)
      have h2x : (2 : ℂ) * (M.wOp i j a b).trace = 0 := by linear_combination h1 + hsub
      exact (mul_eq_zero.mp h2x).resolve_left (by norm_num)
    · simpa only [M.wAntiHerm_diag] using hW i j (.diag a)
    · have h1 := hW i j (.sym b a hba)
      have h2 := hW i j (.antisym b a hba)
      rw [M.wAntiHerm_sym i j hba, Matrix.trace_add] at h1
      rw [M.wAntiHerm_antisym i j hba, Matrix.trace_smul, smul_eq_mul, Matrix.trace_sub] at h2
      have hsub : (M.wOp i j b a).trace - (M.wOp i j a b).trace = 0 :=
        (mul_eq_zero.mp h2).resolve_left (neg_ne_zero.mpr Complex.I_ne_zero)
      have h2x : (2 : ℂ) * (M.wOp i j a b).trace = 0 := by linear_combination h1 - hsub
      exact (mul_eq_zero.mp h2x).resolve_left (by norm_num)
  · intro hW i j β
    by_cases hij : i = j
    · subst hij
      have h0 : M.wHerm i i β = 0 := M.wHerm_self i β
      have h1 : (M.wHerm i i β : Matrix (Fin d) (Fin d) ℂ) = 0 := congrArg Subtype.val h0
      rw [M.coe_wHerm] at h1
      have h2 : M.wAntiHerm i i β = 0 := by
        have := congrArg (fun X ↦ (-Complex.I) • X) h1
        simpa [smul_smul] using this
      rw [h2, Matrix.trace_zero]
    · cases β with
      | diag a => rw [M.wAntiHerm_diag]; exact hW i j hij a a
      | sym a b hab =>
        rw [M.wAntiHerm_sym i j hab, Matrix.trace_add, hW i j hij a b, hW i j hij b a, add_zero]
      | antisym a b hab =>
        rw [M.wAntiHerm_antisym i j hab, Matrix.trace_smul, smul_eq_mul, Matrix.trace_sub,
          hW i j hij a b, hW i j hij b a, sub_self, mul_zero]

/-- Cardinality of strictly ordered pairs in `Fin s`: `|{(i, j) | i < j}| = s(s - 1) / 2`. -/
private theorem card_lt_pairs (s : ℕ) :
    (Finset.univ.filter fun q : Fin s × Fin s ↦ q.1 < q.2).card = s * (s - 1) / 2 := by
  let A := Finset.univ.filter fun q : Fin s × Fin s ↦ q.1 < q.2
  let B := Finset.univ.filter fun q : Fin s × Fin s ↦ q.2 < q.1
  let C := Finset.univ.filter fun q : Fin s × Fin s ↦ q.1 = q.2
  have hAB : A.card = B.card := by
    refine Finset.card_bij (fun q _ ↦ (q.2, q.1)) ?_ ?_ ?_
    · intro q hq
      simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
      exact hq
    · intro q₁ _ q₂ _ h
      exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
    · intro q hq
      refine ⟨(q.2, q.1), ?_, rfl⟩
      simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
      exact hq
  have hC : C.card = s := by
    calc C.card = (Finset.univ : Finset (Fin s)).card := by
          refine Finset.card_bij (fun q _ ↦ q.1) ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro q₁ hq₁ q₂ hq₂ h
            simp only [C, Finset.mem_filter, Finset.mem_univ, true_and] at hq₁ hq₂
            exact Prod.ext h (hq₁.symm.trans (h.trans hq₂))
          · intro i _
            exact ⟨(i, i), by simp [C], rfl⟩
      _ = s := by simp
  have hdisjAB : Disjoint A B := by
    rw [Finset.disjoint_filter]
    intro q _ h1 h2; exact lt_asymm h1 h2
  have hdisjABC : Disjoint (A ∪ B) C := by
    rw [Finset.disjoint_left]
    intro q hq heq
    simp only [A, B, C, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hq heq
    rcases hq with h | h
    · exact ne_of_lt h heq
    · exact ne_of_gt h heq
  have hunion : A ∪ B ∪ C = Finset.univ := by
    ext q
    simp only [A, B, C, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    rcases lt_trichotomy q.1 q.2 with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inr h
    · exact Or.inl (Or.inr h)
  have htot : A.card + B.card + C.card = s * s := by
    rw [← Finset.card_union_of_disjoint hdisjAB, ← Finset.card_union_of_disjoint hdisjABC,
      hunion, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
  have h2A : 2 * A.card = s * (s - 1) := by
    have hsum : A.card + A.card + s = s * s := by linarith [hAB, hC, htot]
    cases s with
    | zero => simp at hsum; omega
    | succ k =>
      have hmul : (k + 1) * (k + 1) = (k + 1) * k + (k + 1) := by ring
      simp only [Nat.add_sub_cancel]
      linarith
  exact Nat.eq_div_of_mul_eq_right (by norm_num) h2A

/-- **Dimension upper bound on `𝒱`** (`arXiv:2601.21801`, p. 3, comment (i)):
`dim_ℝ 𝒱 ≤ s(s + 1) r² / 2`. -/
theorem finrank_hollowSubspace_le (M : MetrologyModel d r s) :
    Module.finrank ℝ M.hollowSubspace ≤ s * (s + 1) / 2 * r ^ 2 := by
  let I := ({q : Fin s × Fin s // q.1 < q.2} × SupportBasisIdx r) ⊕ (Fin s × SupportBasisIdx r)
  let f : I → HermMat d := fun x ↦ match x with
    | Sum.inl p => M.wHerm p.1.1.1 p.1.1.2 p.2
    | Sum.inr p => M.mHerm p.1 p.2
  have hspan : M.hollowSubspace = Submodule.span ℝ (Set.range f) := by
    rw [M.hollowSubspace_eq_span_lt]
    congr 1
    ext X
    constructor
    · rintro (⟨p, rfl⟩ | ⟨p, rfl⟩)
      · exact ⟨Sum.inl p, rfl⟩
      · exact ⟨Sum.inr p, rfl⟩
    · rintro ⟨x, rfl⟩
      cases x with
      | inl p => exact Or.inl ⟨p, rfl⟩
      | inr p => exact Or.inr ⟨p, rfl⟩
  rw [hspan]
  have hle : Module.finrank ℝ (Submodule.span ℝ (Set.range f)) ≤ Fintype.card I := by
    have hrange : Submodule.span ℝ (Set.range f) =
        LinearMap.range (Fintype.linearCombination ℝ f) := by
      rw [Fintype.range_linearCombination]
    rw [hrange]
    calc Module.finrank ℝ (LinearMap.range (Fintype.linearCombination ℝ f))
        ≤ Module.finrank ℝ (I → ℝ) := LinearMap.finrank_range_le _
      _ = Fintype.card I := Module.finrank_fintype_fun_eq_card ℝ
  have hcard_lt : Fintype.card {q : Fin s × Fin s // q.1 < q.2} = s * (s - 1) / 2 := by
    rw [Fintype.card_subtype, card_lt_pairs s]
  have hcardI : Fintype.card I = s * (s + 1) / 2 * r ^ 2 := by
    simp only [I, Fintype.card_sum, Fintype.card_prod, hcard_lt, card_supportBasisIdx,
      Fintype.card_fin]
    have hchoose : s * (s - 1) / 2 + s = s * (s + 1) / 2 := by
      cases s with
      | zero => simp
      | succ k =>
        have heven : Even (k * (k + 1)) := by
          rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
          · exact ⟨m * (m + m + 1), by ring⟩
          · exact ⟨(2 * m + 1) * (m + 1), by ring⟩
        rcases heven with ⟨m, hm⟩
        have h1 : (k + 1) * k = 2 * m := by linarith
        have h2 : (k + 1) * (k + 1 + 1) = 2 * (m + k + 1) := by linarith
        rw [Nat.add_sub_cancel, h1, h2, Nat.mul_div_right _ (by norm_num),
          Nat.mul_div_right _ (by norm_num)]
        omega
    calc s * (s - 1) / 2 * r ^ 2 + s * r ^ 2
        = (s * (s - 1) / 2 + s) * r ^ 2 := by ring
      _ = s * (s + 1) / 2 * r ^ 2 := by rw [hchoose]
  exact hcardI ▸ hle

end MetrologyModel

end Papers.arxiv_2601_21801
