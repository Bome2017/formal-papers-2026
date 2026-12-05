module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex May, Philip Verduyn Lunel, "Quantum
   gate lower bounds for loss-tolerant position verification", arXiv:2608.16495,
   https://arxiv.org/abs/2608.16495. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Foundations.Quantum.DensityMatrix.TraceDistanceDataProcessing
public import CslibFrontier.Foundations.Quantum.POVM.Density
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefTrace
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# BB84 states, Breidbart basis, and quantum matrix utilities

Foundational definitions and lemmas for the formalization of Alex May and Philip Verduyn Lunel,
*Quantum gate lower bounds for loss-tolerant position verification* (`arXiv:2608.16495`).

## Main definitions

* `LossyOutcome`: the three-element outcome alphabet `{0, 1, ⊥}` for lossy BB84 games and
  protocols.
* `bb84Ket`, `bb84Proj`: the computational (`θ = false`) and Hadamard (`θ = true`) basis states
  and rank-one projectors `V^θ_z = H^θ |z⟩⟨z| H^θ` on `ℂ²`.
* `breidbartKet`, `breidbartMatrix`, `breidbartGate`: the Breidbart basis `{|B₀⟩, |B₁⟩}` and
  its unitary rotation to the computational basis.
* `bb84SinSq`, `bb84CosSq`: shorthand for `sin²(π/8)` and `cos²(π/8)`.

## Main results

* `cos_sq_pi_div_eight`, `sin_sq_pi_div_eight`, `two_mul_sin_sq_pi_div_eight`: exact radical
  identities for `cos²(π/8)` and `sin²(π/8)`.
* `posSemidef_half_one_add_sub_avg_pureState`: for any two unit vectors `u, v` with overlap
  `‖⟪u, v⟫‖ ≤ γ`, the average projector `(pureState u + pureState v) / 2` is bounded above by
  `((1 + γ) / 2) • 1` in the Loewner order.
* `traceDistance_kronecker_right_le`, `isDensityMatrix_re_trace_eq_one`: density-matrix trace and
  trace-distance utilities reused across the monogamy, communication, and `f`-BB84 modules.
* `holevo_helstrom_upper_bound`, `holevo_helstrom_optimal`: recall of the Holevo–Helstrom state
  discrimination theorem from `CslibFrontier` (Section 2.1 of `arXiv:2608.16495`).
-/

public section

namespace Papers.arxiv_2608_16495

open Matrix Finset Cslib.Quantum
open scoped Kronecker ComplexOrder MatrixOrder

/-! ### Three-outcome lossy alphabet `{0, 1, ⊥}` -/

/-- The three-element outcome alphabet `{0, 1, ⊥}` used in lossy monogamy-of-entanglement games
and lossy `f`-BB84 protocols (`main.tex` Definition `def:lossyMoE`, `def:qubitfbb84`). -/
inductive LossyOutcome : Type
  /-- A classical bit outcome `0` (`false`) or `1` (`true`). -/
  | bit (b : Bool)
  /-- The declared loss / abort symbol `⊥`. -/
  | loss
  deriving DecidableEq

namespace LossyOutcome

/-- Equivalence between `LossyOutcome` and `Option Bool` (`bit b ↦ some b`, `loss ↦ none`). -/
def equivOptionBool : LossyOutcome ≃ Option Bool where
  toFun
    | .bit b => some b
    | .loss => none
  invFun
    | some b => .bit b
    | none => .loss
  left_inv x := by cases x <;> rfl
  right_inv x := by cases x <;> rfl

/-- `equivOptionBool.symm (some b) = .bit b`. -/
@[simp] theorem equivOptionBool_symm_some (b : Bool) :
    equivOptionBool.symm (some b) = .bit b := by rfl

/-- `equivOptionBool.symm none = .loss`. -/
@[simp] theorem equivOptionBool_symm_none :
    equivOptionBool.symm none = .loss := by rfl

instance instFintype : Fintype LossyOutcome :=
  Fintype.ofEquiv (Option Bool) equivOptionBool.symm

instance instNonempty : Nonempty LossyOutcome :=
  ⟨.loss⟩

/-- Summing a function over `LossyOutcome` splits into the two bit outcomes plus `loss`. -/
theorem sum_univ {M : Type*} [AddCommMonoid M] (f : LossyOutcome → M) :
    ∑ a : LossyOutcome, f a = f (.bit false) + f (.bit true) + f .loss := by
  have h : (Finset.univ : Finset LossyOutcome) = {.bit false, .bit true, .loss} := by
    ext x
    cases x with
    | bit b => cases b <;> simp
    | loss => simp
  rw [h, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  ac_rfl

/-- Summing over `LossyOutcome` separates the `bit` branch from `loss`. -/
theorem sum_univ_bit_add_loss {M : Type*} [AddCommMonoid M] (f : LossyOutcome → M) :
    ∑ a : LossyOutcome, f a = (∑ b : Bool, f (.bit b)) + f .loss := by
  rw [sum_univ, Fintype.sum_bool]
  ac_rfl

end LossyOutcome

/-! ### Exact identities for `cos²(π/8)` and `sin²(π/8)` -/

/-- The BB84 error threshold `s = sin²(π/8)`. -/
noncomputable def bb84SinSq : ℝ :=
  Real.sin (Real.pi / 8) ^ 2

/-- Value of `bb84SinSq`. -/
theorem bb84SinSq_eq : bb84SinSq = Real.sin (Real.pi / 8) ^ 2 := by rfl

/-- The BB84 optimal winning probability `cos²(π/8)`. -/
noncomputable def bb84CosSq : ℝ :=
  Real.cos (Real.pi / 8) ^ 2

/-- Value of `bb84CosSq`. -/
theorem bb84CosSq_eq : bb84CosSq = Real.cos (Real.pi / 8) ^ 2 := by rfl

/-- `1 / √2 = √2 / 2`. -/
theorem inv_sqrt_two_eq : (Real.sqrt 2)⁻¹ = Real.sqrt 2 / 2 := by
  rw [inv_eq_one_div, div_eq_div_iff (Real.sqrt_ne_zero'.mpr (by norm_num)) (by norm_num)]
  nlinarith [Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]

/-- `cos²(π/8) = (1 + 1 / √2) / 2`. -/
theorem cos_sq_pi_div_eight :
    Real.cos (Real.pi / 8) ^ 2 = (1 + (Real.sqrt 2)⁻¹) / 2 := by
  have h : 2 * (Real.pi / 8) = Real.pi / 4 := by ring
  rw [Real.cos_sq, h, Real.cos_pi_div_four, ← inv_sqrt_two_eq]
  ring

/-- `sin²(π/8) = (1 - 1 / √2) / 2`. -/
theorem sin_sq_pi_div_eight :
    Real.sin (Real.pi / 8) ^ 2 = (1 - (Real.sqrt 2)⁻¹) / 2 := by
  rw [Real.sin_sq, cos_sq_pi_div_eight]
  ring

/-- `cos²(π/8) + sin²(π/8) = 1`. -/
theorem bb84CosSq_add_bb84SinSq : bb84CosSq + bb84SinSq = 1 :=
  Real.cos_sq_add_sin_sq (Real.pi / 8)

/-- `2 sin²(π/8) = 1 - 1 / √2`. -/
theorem two_mul_bb84SinSq : 2 * bb84SinSq = 1 - (Real.sqrt 2)⁻¹ := by
  rw [bb84SinSq, sin_sq_pi_div_eight]
  ring

/-- `cos²(π/8) = 1 - sin²(π/8)`. -/
theorem bb84CosSq_eq_one_sub_bb84SinSq : bb84CosSq = 1 - bb84SinSq := by
  linarith [bb84CosSq_add_bb84SinSq]

/-- `1 / √2 = 1 - 2 sin²(π/8)`. -/
theorem inv_sqrt_two_eq_one_sub_two_mul_bb84SinSq :
    (Real.sqrt 2)⁻¹ = 1 - 2 * bb84SinSq := by
  linarith [two_mul_bb84SinSq]

/-- `0 < sin²(π/8)`. -/
theorem bb84SinSq_pos : 0 < bb84SinSq := by
  rw [bb84SinSq]
  have hsin : 0 < Real.sin (Real.pi / 8) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  positivity

/-- `0 < 2 sin²(π/8)`. -/
theorem two_mul_bb84SinSq_pos : 0 < 2 * bb84SinSq := by
  linarith [bb84SinSq_pos]

/-- `2 sin²(π/8) ≤ 1`. -/
theorem two_mul_bb84SinSq_le_one : 2 * bb84SinSq ≤ 1 := by
  rw [two_mul_bb84SinSq]
  have h : 0 ≤ (Real.sqrt 2)⁻¹ := by positivity
  linarith

/-- `1 / √2 ≤ 1`. -/
theorem inv_sqrt_two_le_one : (Real.sqrt 2)⁻¹ ≤ 1 := by
  rw [inv_le_one_iff₀]
  right
  have h : (1 : ℝ) ^ 2 ≤ (Real.sqrt 2) ^ 2 := by
    rw [Real.sq_sqrt (by norm_num)]
    norm_num
  nlinarith [Real.sqrt_nonneg 2]

/-- `2 sin(π/8) cos(π/8) = 1 / √2`. -/
theorem two_mul_sin_mul_cos_pi_div_eight :
    2 * Real.sin (Real.pi / 8) * Real.cos (Real.pi / 8) = (Real.sqrt 2)⁻¹ := by
  have h := Real.sin_two_mul (Real.pi / 8)
  have harg : 2 * (Real.pi / 8) = Real.pi / 4 := by ring
  rw [harg, Real.sin_pi_div_four, ← inv_sqrt_two_eq] at h
  linarith

/-! ### Positive semidefinite, Kronecker, and trace helper lemmas -/

/-- Scaling a positive semidefinite complex matrix by a nonnegative real coerced to `ℂ` preserves
positive semidefiniteness. -/
theorem posSemidef_ofReal_smul {ι : Type*} {M : Matrix ι ι ℂ}
    (hM : M.PosSemidef) {r : ℝ} (hr : 0 ≤ r) : ((r : ℂ) • M).PosSemidef := by
  have h : (r : ℂ) • M = r • M := by
    ext i j
    simp [Complex.real_smul]
  rw [h]
  exact hM.smul hr

/-- The real part of the trace of the product of two positive semidefinite matrices is
nonnegative. -/
theorem re_trace_mul_nonneg {ι : Type*} [Fintype ι] {A B : Matrix ι ι ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) : 0 ≤ (A * B).trace.re :=
  (Complex.nonneg_iff.mp (hA.trace_mul_nonneg hB)).1

/-- Trace pairing with a positive semidefinite matrix is monotone in the Loewner order. -/
theorem re_trace_mul_le_of_sub_posSemidef {ι : Type*} [Fintype ι] {A B ρ : Matrix ι ι ℂ}
    (hAB : (B - A).PosSemidef) (hρ : ρ.PosSemidef) :
    (A * ρ).trace.re ≤ (B * ρ).trace.re := by
  have h := re_trace_mul_nonneg hAB hρ
  rw [Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re] at h
  linarith

/-- Every effect of a POVM is bounded above by the identity in the Loewner order. -/
theorem posSemidef_one_sub_effect {A ι : Type*} [Fintype A] [Fintype ι] [DecidableEq ι]
    (M : POVM A ι) (a : A) : (1 - M.effect a).PosSemidef := by
  classical
  have h : (1 : Matrix ι ι ℂ) - M.effect a = ∑ b ∈ Finset.univ.erase a, M.effect b := by
    have hsum := M.sum_effect
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)] at hsum
    exact (eq_sub_of_add_eq' hsum).symm
  rw [h]
  exact Matrix.posSemidef_sum _ fun b _ => M.posSemidef b

/-- For any density matrix `ρ`, `ρ.trace.re = 1`. -/
theorem isDensityMatrix_re_trace_eq_one {ι : Type*} [Fintype ι] {ρ : Matrix ι ι ℂ}
    (hρ : IsDensityMatrix ρ) : ρ.trace.re = 1 := by
  rw [hρ.trace_eq_one, Complex.one_re]

/-- The Kronecker product of two density matrices is a density matrix. -/
theorem isDensityMatrix_kronecker {ι κ : Type*} [Fintype ι] [Fintype κ]
    {ρ : Matrix ι ι ℂ} {σ : Matrix κ κ ℂ}
    (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ) :
    IsDensityMatrix (ρ ⊗ₖ σ) where
  posSemidef := hρ.posSemidef.kronecker hσ.posSemidef
  trace_eq_one := by rw [Matrix.trace_kronecker, hρ.trace_eq_one, hσ.trace_eq_one, mul_one]

/-- Reindexing a density matrix along a bijection preserves being a density matrix. -/
theorem isDensityMatrix_reindex {ι κ : Type*} [Fintype ι] [Fintype κ]
    {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) (e : ι ≃ κ) :
    IsDensityMatrix (Matrix.reindex e e ρ) where
  posSemidef := hρ.posSemidef.submatrix e.symm
  trace_eq_one := by
    rw [Matrix.trace]
    simp only [Matrix.diag_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
    rw [e.symm.sum_comp (fun i => ρ i i)]
    exact hρ.trace_eq_one

private theorem star_dotProduct_self_eq_norm_sq {ι : Type*} [Fintype ι]
    (w : EuclideanSpace ℂ ι) :
    star w.ofLp ⬝ᵥ w.ofLp = ((‖w‖ ^ 2 : ℝ) : ℂ) := by
  rw [EuclideanSpace.norm_sq_eq, dotProduct, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pi.star_apply, Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]

private theorem star_dotProduct_pureState_mulVec {ι : Type*} [Fintype ι]
    (u w : EuclideanSpace ℂ ι) :
    star w.ofLp ⬝ᵥ (pureState u *ᵥ w.ofLp) = ((‖inner ℂ u w‖ ^ 2 : ℝ) : ℂ) := by
  have hmul : pureState u *ᵥ w.ofLp = (star u.ofLp ⬝ᵥ w.ofLp) • u.ofLp := by
    ext i
    simp only [Matrix.mulVec, dotProduct, pureState_apply, Pi.smul_apply, smul_eq_mul,
      Pi.star_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have hinner : star u.ofLp ⬝ᵥ w.ofLp = inner ℂ u w := by
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
  have hconj : star w.ofLp ⬝ᵥ u.ofLp = star (inner ℂ u w) := by
    rw [← hinner, star_dotProduct, dotProduct_comm]
  rw [hmul, dotProduct_smul, smul_eq_mul, hinner, hconj, mul_comm, Complex.star_def,
    Complex.conj_mul', Complex.ofReal_pow]

/-- For any unit vector `u` on `ℂ^ι`, `1 - |u⟩⟨u|` is positive semidefinite. -/
theorem posSemidef_one_sub_pureState {ι : Type*} [Fintype ι] [DecidableEq ι]
    {u : EuclideanSpace ℂ ι} (hu : ‖u‖ = 1) :
    ((1 : Matrix ι ι ℂ) - pureState u).PosSemidef := by
  have hH : ((1 : Matrix ι ι ℂ) - pureState u).IsHermitian :=
    Matrix.isHermitian_one.sub (posSemidef_pureState u).isHermitian
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hH, fun w => ?_⟩
  let w' : EuclideanSpace ℂ ι := WithLp.toLp 2 w
  have h1 : star w ⬝ᵥ ((1 : Matrix ι ι ℂ) *ᵥ w) = ((‖w'‖ ^ 2 : ℝ) : ℂ) := by
    rw [Matrix.one_mulVec]
    exact star_dotProduct_self_eq_norm_sq w'
  have h2 : star w ⬝ᵥ (pureState u *ᵥ w) = ((‖inner ℂ u w'‖ ^ 2 : ℝ) : ℂ) :=
    star_dotProduct_pureState_mulVec u w'
  rw [Matrix.sub_mulVec, dotProduct_sub, h1, h2]
  have hcs : ‖inner ℂ u w'‖ ^ 2 ≤ ‖w'‖ ^ 2 := by
    have := norm_inner_le_norm (𝕜 := ℂ) u w'
    rw [hu, one_mul] at this
    exact sq_le_sq' (by linarith [norm_nonneg (inner ℂ u w'), norm_nonneg w']) this
  rw [← Complex.ofReal_sub, Complex.nonneg_iff]
  exact ⟨by rw [Complex.ofReal_re]; linarith, rfl⟩

/-- **Overlap bound on the average of two rank-one projectors**: for any two unit vectors
`u, v ∈ ℂ^ι` with `‖⟪u, v⟫‖ ≤ γ`, we have `(pureState u + pureState v) / 2 ≤ ((1 + γ) / 2) • 1`
in the Loewner order. Used for Proposition 2, Theorem `thm:optimal_lossy_bb84_bound`, and the
arbitrary-overlap remark in Section 3 of `arXiv:2608.16495`. -/
theorem posSemidef_half_one_add_sub_avg_pureState {ι : Type*} [Fintype ι] [DecidableEq ι]
    {u v : EuclideanSpace ℂ ι} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) {γ : ℝ}
    (hγ : ‖inner ℂ u v‖ ≤ γ) :
    ((((1 + γ) / 2 : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) -
      (2⁻¹ : ℂ) • (pureState u + pureState v)).PosSemidef := by
  have hH : ((((1 + γ) / 2 : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) -
      (2⁻¹ : ℂ) • (pureState u + pureState v)).IsHermitian := by
    refine IsHermitian.sub ?_ ?_
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
        Complex.star_def, Complex.conj_ofReal]
    · have h2 : IsSelfAdjoint (2⁻¹ : ℂ) := by simp [IsSelfAdjoint]
      exact ((posSemidef_pureState u).add (posSemidef_pureState v)).isHermitian.smul h2
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hH, fun w => ?_⟩
  let w' : EuclideanSpace ℂ ι := WithLp.toLp 2 w
  let α : ℂ := inner ℂ u w'
  let β : ℂ := inner ℂ v w'
  have h1 : star w ⬝ᵥ ((1 : Matrix ι ι ℂ) *ᵥ w) = ((‖w'‖ ^ 2 : ℝ) : ℂ) := by
    rw [Matrix.one_mulVec]
    exact star_dotProduct_self_eq_norm_sq w'
  have hquad :
      star w ⬝ᵥ (((((1 + γ) / 2 : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) -
        (2⁻¹ : ℂ) • (pureState u + pureState v)) *ᵥ w) =
      ((((1 + γ) / 2) * ‖w'‖ ^ 2 - (‖α‖ ^ 2 + ‖β‖ ^ 2) / 2 : ℝ) : ℂ) := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.add_mulVec,
      dotProduct_sub, dotProduct_smul, dotProduct_smul, dotProduct_add, h1,
      star_dotProduct_pureState_mulVec u w', star_dotProduct_pureState_mulVec v w']
    simp only [smul_eq_mul, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_div,
      Complex.ofReal_add, Complex.ofReal_pow, Complex.ofReal_ofNat]
    ring
  rw [hquad, Complex.nonneg_iff]
  refine ⟨?_, rfl⟩
  have hγ_nn : 0 ≤ γ := (norm_nonneg _).trans hγ
  have hkey : ‖α‖ ^ 2 + ‖β‖ ^ 2 ≤ (1 + γ) * ‖w'‖ ^ 2 := by
    by_cases hzero : ‖α‖ ^ 2 + ‖β‖ ^ 2 = 0
    · rw [hzero]; positivity
    have hpos : 0 < ‖α‖ ^ 2 + ‖β‖ ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm hzero)
    let z : EuclideanSpace ℂ ι := α • u + β • v
    have hzw : inner ℂ z w' = ((‖α‖ ^ 2 + ‖β‖ ^ 2 : ℝ) : ℂ) := by
      rw [inner_add_left, inner_smul_left, inner_smul_left]
      change (starRingEnd ℂ) α * α + (starRingEnd ℂ) β * β = _
      rw [Complex.conj_mul', Complex.conj_mul']
      push_cast
      rfl
    have hzz : ‖z‖ ^ 2 ≤ (1 + γ) * (‖α‖ ^ 2 + ‖β‖ ^ 2) := by
      have hnorm : ‖z‖ ^ 2 = (inner ℂ z z).re := by
        rw [inner_self_eq_norm_sq_to_K]
        simp [← Complex.ofReal_pow]
      rw [hnorm]
      have hexp : inner ℂ z z =
          ((‖α‖ ^ 2 * ‖u‖ ^ 2 + ‖β‖ ^ 2 * ‖v‖ ^ 2 : ℝ) : ℂ) +
          ((starRingEnd ℂ) α * β * inner ℂ u v + (starRingEnd ℂ) β * α * inner ℂ v u) := by
        dsimp only [z]
        rw [inner_add_left, inner_add_right, inner_add_right,
          inner_smul_left, inner_smul_left, inner_smul_left, inner_smul_left,
          inner_smul_right, inner_smul_right, inner_smul_right, inner_smul_right,
          inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K]
        have ha : (starRingEnd ℂ) α * (α * (↑‖u‖ : ℂ) ^ 2) =
            ((‖α‖ ^ 2 * ‖u‖ ^ 2 : ℝ) : ℂ) := by
          rw [← mul_assoc, Complex.conj_mul']
          push_cast; rfl
        have hb : (starRingEnd ℂ) β * (β * (↑‖v‖ : ℂ) ^ 2) =
            ((‖β‖ ^ 2 * ‖v‖ ^ 2 : ℝ) : ℂ) := by
          rw [← mul_assoc, Complex.conj_mul']
          push_cast; rfl
        change (starRingEnd ℂ) α * (α * (↑‖u‖ : ℂ) ^ 2) +
            (starRingEnd ℂ) α * (β * inner ℂ u v) +
            ((starRingEnd ℂ) β * (α * inner ℂ v u) +
              (starRingEnd ℂ) β * (β * (↑‖v‖ : ℂ) ^ 2)) = _
        rw [ha, hb]
        push_cast
        ring
      rw [hexp, Complex.add_re, Complex.ofReal_re, Complex.add_re, hu, hv, one_pow, mul_one,
        mul_one]
      have hre1 : ((starRingEnd ℂ) α * β * inner ℂ u v).re ≤ ‖α‖ * ‖β‖ * γ := by
        calc ((starRingEnd ℂ) α * β * inner ℂ u v).re
            ≤ ‖(starRingEnd ℂ) α * β * inner ℂ u v‖ := Complex.re_le_norm _
          _ = ‖α‖ * ‖β‖ * ‖inner ℂ u v‖ := by
            rw [norm_mul, norm_mul, Complex.norm_conj]
          _ ≤ ‖α‖ * ‖β‖ * γ := mul_le_mul_of_nonneg_left hγ (by positivity)
      have hre2 : ((starRingEnd ℂ) β * α * inner ℂ v u).re ≤ ‖α‖ * ‖β‖ * γ := by
        calc ((starRingEnd ℂ) β * α * inner ℂ v u).re
            ≤ ‖(starRingEnd ℂ) β * α * inner ℂ v u‖ := Complex.re_le_norm _
          _ = ‖β‖ * ‖α‖ * ‖inner ℂ v u‖ := by
            rw [norm_mul, norm_mul, Complex.norm_conj]
          _ = ‖α‖ * ‖β‖ * ‖inner ℂ u v‖ := by
            rw [norm_inner_symm u v, mul_comm ‖β‖ ‖α‖]
          _ ≤ ‖α‖ * ‖β‖ * γ := mul_le_mul_of_nonneg_left hγ (by positivity)
      have ham : 2 * (‖α‖ * ‖β‖) ≤ ‖α‖ ^ 2 + ‖β‖ ^ 2 := by nlinarith [sq_nonneg (‖α‖ - ‖β‖)]
      nlinarith
    have hcs : (‖α‖ ^ 2 + ‖β‖ ^ 2) ^ 2 ≤ ‖z‖ ^ 2 * ‖w'‖ ^ 2 := by
      have h1 := norm_inner_le_norm (𝕜 := ℂ) z w'
      rw [hzw, Complex.norm_real, Real.norm_of_nonneg hpos.le] at h1
      have h2 := sq_le_sq' (by linarith [mul_nonneg (norm_nonneg z) (norm_nonneg w')]) h1
      rwa [mul_pow] at h2
    have hprod : (‖α‖ ^ 2 + ‖β‖ ^ 2) ^ 2 ≤ (1 + γ) * (‖α‖ ^ 2 + ‖β‖ ^ 2) * ‖w'‖ ^ 2 :=
      hcs.trans (mul_le_mul_of_nonneg_right hzz (sq_nonneg _))
    nlinarith
  rw [Complex.ofReal_re]
  linarith

/-- Appending a fixed density matrix on an ancilla register does not increase trace distance. -/
theorem traceDistance_kronecker_right_le {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (ρ σ : Matrix ι ι ℂ) {τ : Matrix κ κ ℂ}
    (hτ : IsDensityMatrix τ) :
    traceDistance (ρ ⊗ₖ τ) (σ ⊗ₖ τ) ≤ traceDistance ρ σ := by
  obtain ⟨L, hL⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hτ.posSemidef.nonneg
  let C : Matrix κ κ ℂ := Lᴴ
  have hCC : C * Cᴴ = τ := by
    simpa [C, Matrix.star_eq_conjTranspose] using hL.symm
  let K : κ → Matrix (ι × κ) ι ℂ := fun j => Matrix.of fun p i' => if p.1 = i' then C p.2 j else 0
  have hK_apply (j : κ) (p : ι × κ) (i' : ι) :
      K j p i' = if p.1 = i' then C p.2 j else 0 := rfl
  have hK : ∑ j : κ, (K j)ᴴ * K j = 1 := by
    ext i₁ i₂
    rw [Matrix.sum_apply, Matrix.one_apply]
    have hmul (j : κ) : ((K j)ᴴ * K j) i₁ i₂ =
        ∑ a : ι, ∑ b : κ,
          star (if a = i₁ then C b j else 0) * (if a = i₂ then C b j else 0) := by
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      rw [Matrix.conjTranspose_apply, hK_apply, hK_apply]
    simp_rw [hmul]
    by_cases h : i₁ = i₂
    · subst h
      simp only [↓reduceIte]
      have hcollapse (j : κ) :
          ∑ a : ι, ∑ b : κ,
            star (if a = i₁ then C b j else 0) * (if a = i₁ then C b j else 0) =
          ∑ b : κ, star (C b j) * C b j := by
        rw [Finset.sum_eq_single i₁]
        · simp
        · intro a _ ha; simp [ha]
        · simp
      simp_rw [hcollapse]
      have htr : ∑ j : κ, ∑ b : κ, star (C b j) * C b j = (C * Cᴴ).trace := by
        rw [Finset.sum_comm]
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
        refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun j _ => mul_comm _ _
      rw [htr, hCC, hτ.trace_eq_one]
    · simp only [h, ↓reduceIte]
      refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun a _ =>
        Finset.sum_eq_zero fun b _ => ?_
      by_cases ha : a = i₁
      · subst ha; simp [h]
      · simp [ha]
  have hact (A : Matrix ι ι ℂ) : ∑ j : κ, K j * A * (K j)ᴴ = A ⊗ₖ τ := by
    ext ⟨i₁, k₁⟩ ⟨i₂, k₂⟩
    rw [Matrix.sum_apply, Matrix.kroneckerMap_apply]
    have hterm (j : κ) :
        (K j * A * (K j)ᴴ) (i₁, k₁) (i₂, k₂) = A i₁ i₂ * (C k₁ j * star (C k₂ j)) := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, hK_apply]
      rw [Finset.sum_eq_single i₂]
      · simp only [↓reduceIte]
        rw [Finset.sum_eq_single i₁]
        · simp only [↓reduceIte]; ring
        · intro y _ hy; simp [Ne.symm hy]
        · simp
      · intro x _ hx; simp [Ne.symm hx]
      · simp
    simp_rw [hterm, ← Finset.mul_sum]
    congr 1
    rw [← hCC, Matrix.mul_apply]
    rfl
  rw [← hact ρ, ← hact σ]
  exact traceDistance_kraus_le Finset.univ K hK ρ σ

/-! ### BB84 states and projectors -/

/-- The BB84 basis vector `H^θ |z⟩ ∈ ℂ²`:
* `θ = false`: computational basis `|0⟩, |1⟩`;
* `θ = true`: Hadamard basis `|+⟩ = (|0⟩ + |1⟩)/√2`, `|-⟩ = (|0⟩ - |1⟩)/√2`. -/
noncomputable def bb84Ket (θ z : Bool) : EuclideanSpace ℂ Bool :=
  if θ then
    WithLp.toLp 2 (Gate.hadamardMatrix *ᵥ (ket z).ofLp)
  else
    ket z

/-- Explicit amplitudes of `bb84Ket θ z`. -/
theorem bb84Ket_apply (θ z b : Bool) :
    (bb84Ket θ z).ofLp b =
      if θ then (if b && z then (-1 : ℂ) else 1) * ((Real.sqrt 2)⁻¹ : ℝ)
      else if b = z then 1 else 0 := by
  cases θ
  · simp [bb84Ket, ket_apply]
  · simp only [bb84Ket, ↓reduceIte, Matrix.mulVec, dotProduct, Gate.hadamardMatrix, ket_apply,
      Fintype.sum_bool]
    cases z <;> cases b <;> simp

/-- Every BB84 basis vector is a unit vector. -/
theorem bb84Ket_norm (θ z : Bool) : ‖bb84Ket θ z‖ = 1 := by
  have hsq : ‖bb84Ket θ z‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_bool]
    cases θ
    · cases z <;> simp [bb84Ket_apply]
    · have h2 : ‖(((Real.sqrt 2)⁻¹ : ℝ) : ℂ)‖ ^ 2 = 1 / 2 := by
        rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), inv_pow,
          Real.sq_sqrt (by norm_num)]
        norm_num
      cases z <;> simp only [bb84Ket_apply, Bool.false_eq_true, ↓reduceIte, Bool.and_false,
        Bool.and_true, one_mul, neg_mul, norm_neg, h2] <;> ring
  nlinarith [norm_nonneg (bb84Ket θ z)]

/-- The computational and Hadamard BB84 bases have constant overlap `|⟨ψ⁰_a | ψ¹_b⟩| = 1 / √2`. -/
theorem norm_inner_bb84Ket (a b : Bool) :
    ‖inner ℂ (bb84Ket false a) (bb84Ket true b)‖ = (Real.sqrt 2)⁻¹ := by
  have h : inner ℂ (bb84Ket false a) (bb84Ket true b) =
      (if a && b then (-1 : ℂ) else 1) * ((Real.sqrt 2)⁻¹ : ℝ) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fintype.sum_bool]
    cases a <;> cases b <;> simp [bb84Ket_apply]
  rw [h, norm_mul]
  cases a <;> cases b <;> simp [Complex.norm_real]

/-- The rank-one BB84 projector `V^θ_z = H^θ |z⟩⟨z| H^θ` on `ℂ²`. -/
noncomputable def bb84Proj (θ z : Bool) : Matrix Bool Bool ℂ :=
  pureState (bb84Ket θ z)

/-- `bb84Proj θ z` is the rank-one pure state `pureState (bb84Ket θ z)`. -/
theorem bb84Proj_eq_pureState (θ z : Bool) : bb84Proj θ z = pureState (bb84Ket θ z) := by rfl

/-- `1 - V^θ_z` is positive semidefinite for every BB84 projector. -/
theorem posSemidef_one_sub_bb84Proj (θ z : Bool) :
    ((1 : Matrix Bool Bool ℂ) - bb84Proj θ z).PosSemidef :=
  posSemidef_one_sub_pureState (bb84Ket_norm θ z)

/-- Every BB84 projector is a density matrix. -/
theorem bb84Proj_isDensityMatrix (θ z : Bool) : IsDensityMatrix (bb84Proj θ z) :=
  isDensityMatrix_pureState (bb84Ket_norm θ z)

/-- Every BB84 projector is positive semidefinite. -/
theorem bb84Proj_posSemidef (θ z : Bool) : (bb84Proj θ z).PosSemidef :=
  posSemidef_pureState (bb84Ket θ z)

/-- For each basis `θ`, the two BB84 projectors form a projective measurement (`∑_z V^θ_z = 1`). -/
theorem bb84Proj_sum_eq_one (θ : Bool) : ∑ z : Bool, bb84Proj θ z = 1 := by
  have h2 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = 2⁻¹ := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
    norm_num
  ext i j
  rw [Matrix.sum_apply, Fintype.sum_bool]
  cases θ <;> cases i <;> cases j
  · simp [bb84Proj, pureState_apply, bb84Ket_apply]
  · simp [bb84Proj, pureState_apply, bb84Ket_apply]
  · simp [bb84Proj, pureState_apply, bb84Ket_apply]
  · simp [bb84Proj, pureState_apply, bb84Ket_apply]
  · simp only [bb84Proj, pureState_apply, bb84Ket_apply, Bool.false_eq_true, ↓reduceIte,
      Bool.false_and, one_mul, Complex.star_def, Complex.conj_ofReal, h2, Matrix.one_apply_eq]
    norm_num
  · simp only [bb84Proj, pureState_apply, bb84Ket_apply, Bool.false_eq_true, ↓reduceIte,
      Bool.false_and, Bool.true_and, one_mul, neg_mul, Complex.star_def, Complex.conj_ofReal,
      map_neg, Matrix.one_apply_ne (by decide : false ≠ true)]
    ring
  · simp only [bb84Proj, pureState_apply, bb84Ket_apply, Bool.false_eq_true, ↓reduceIte,
      Bool.false_and, Bool.true_and, one_mul, neg_mul, Complex.star_def, Complex.conj_ofReal,
      Matrix.one_apply_ne (by decide : true ≠ false)]
    ring
  · simp only [bb84Proj, pureState_apply, bb84Ket_apply, Bool.false_eq_true, ↓reduceIte,
      Bool.true_and, one_mul, neg_mul, Complex.star_def, Complex.conj_ofReal, map_neg, mul_neg,
      neg_neg, h2, Matrix.one_apply_eq]
    norm_num

/-- The BB84 basis as a two-outcome POVM on `ℂ²`. -/
noncomputable def bb84POVM (θ : Bool) : POVM Bool Bool where
  effect := bb84Proj θ
  posSemidef := bb84Proj_posSemidef θ
  sum_effect := bb84Proj_sum_eq_one θ

/-- Every BB84 projector is symmetric (`(V^θ_z)ᵀ = V^θ_z`), which equates the prepare-and-send
and purified-Bell views of `f`-BB84. -/
theorem bb84Proj_transpose_eq_self (θ z : Bool) : (bb84Proj θ z)ᵀ = bb84Proj θ z := by
  ext i j
  cases θ <;> cases z <;> cases i <;> cases j <;>
    simp [bb84Proj, pureState_apply, bb84Ket_apply, Complex.conj_ofReal]

/-- For every pair of BB84 projectors from opposite bases, `(V^0_a + V^1_b) / 2 ≤ cos²(π/8) • 1`. -/
theorem posSemidef_cos_sq_sub_avg_bb84Proj (a b : Bool) :
    ((bb84CosSq : ℂ) • (1 : Matrix Bool Bool ℂ) -
      (2⁻¹ : ℂ) • (bb84Proj false a + bb84Proj true b)).PosSemidef := by
  have h := posSemidef_half_one_add_sub_avg_pureState
    (bb84Ket_norm false a) (bb84Ket_norm true b) (le_of_eq (norm_inner_bb84Ket a b))
  rwa [← cos_sq_pi_div_eight] at h

/-! ### Breidbart basis and rotation -/

/-- The Breidbart basis vectors `|B₀⟩ = cos(π/8)|0⟩ + sin(π/8)|1⟩` and
`|B₁⟩ = sin(π/8)|0⟩ - cos(π/8)|1⟩` (`main.tex` lines 703–704). -/
noncomputable def breidbartKet (b : Bool) : EuclideanSpace ℂ Bool :=
  WithLp.toLp 2 fun i =>
    match b, i with
    | false, false => (Real.cos (Real.pi / 8) : ℂ)
    | false, true => (Real.sin (Real.pi / 8) : ℂ)
    | true, false => (Real.sin (Real.pi / 8) : ℂ)
    | true, true => -(Real.cos (Real.pi / 8) : ℂ)

/-- Both Breidbart basis vectors are unit vectors. -/
theorem breidbartKet_norm (b : Bool) : ‖breidbartKet b‖ = 1 := by
  have hsq : ‖breidbartKet b‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_bool]
    cases b
    · simp only [breidbartKet, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      linarith [Real.cos_sq_add_sin_sq (Real.pi / 8)]
    · simp only [breidbartKet, norm_neg, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      linarith [Real.cos_sq_add_sin_sq (Real.pi / 8)]
  nlinarith [norm_nonneg (breidbartKet b)]

/-- Trace pairing of two rank-one pure states equals the squared inner product. -/
theorem trace_pureState_mul_pureState {ι : Type*} [Fintype ι]
    (u v : EuclideanSpace ℂ ι) :
    (pureState u * pureState v).trace = ((‖inner ℂ u v‖ ^ 2 : ℝ) : ℂ) := by
  have h : (pureState u * pureState v).trace = star v.ofLp ⬝ᵥ (pureState u *ᵥ v.ofLp) := by
    rw [Matrix.trace, dotProduct]
    simp only [Matrix.diag_apply, Matrix.mul_apply, pureState_apply, Matrix.mulVec, dotProduct,
      Pi.star_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [h, star_dotProduct_pureState_mulVec]

/-- `Tr(V^θ_z V^θ_z) = 1`. -/
theorem re_trace_bb84Proj_mul_self (θ z : Bool) :
    (bb84Proj θ z * bb84Proj θ z).trace.re = 1 := by
  rw [bb84Proj_eq_pureState, trace_pureState_mul_pureState, inner_self_eq_norm_sq_to_K,
    bb84Ket_norm]
  simp

/-- Measuring any Breidbart state `|B_z⟩` in either BB84 basis `θ` yields outcome `z` with
probability `cos²(π/8)`. -/
theorem re_trace_bb84Proj_mul_breidbart (θ z : Bool) :
    (bb84Proj θ z * pureState (breidbartKet z)).trace.re = bb84CosSq := by
  have h2 : ((Real.sqrt 2)⁻¹ : ℝ) * ((Real.sqrt 2)⁻¹ : ℝ) = 1 / 2 := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
    norm_num
  rw [bb84Proj, trace_pureState_mul_pureState, Complex.ofReal_re]
  have hinner : inner ℂ (bb84Ket θ z) (breidbartKet z) =
      match θ, z with
      | false, false => (Real.cos (Real.pi / 8) : ℂ)
      | false, true => -(Real.cos (Real.pi / 8) : ℂ)
      | true, false => (((Real.cos (Real.pi / 8) + Real.sin (Real.pi / 8)) *
          (Real.sqrt 2)⁻¹ : ℝ) : ℂ)
      | true, true => (((Real.sin (Real.pi / 8) + Real.cos (Real.pi / 8)) *
          (Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fintype.sum_bool]
    cases θ <;> cases z <;>
      simp only [Pi.star_apply, bb84Ket_apply, breidbartKet, Bool.false_eq_true, Bool.true_eq_false,
        ↓reduceIte, Bool.and_false, Bool.and_true, one_mul, neg_mul, Complex.star_def,
        Complex.conj_ofReal, map_neg, map_one, map_zero, Complex.ofReal_add,
        Complex.ofReal_mul] <;> ring
  rw [hinner]
  cases θ <;> cases z
  · simp only [bb84CosSq, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  · simp only [bb84CosSq, norm_neg, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  · rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow, add_sq,
      show Real.cos (Real.pi / 8) ^ 2 + 2 * Real.cos (Real.pi / 8) * Real.sin (Real.pi / 8) +
        Real.sin (Real.pi / 8) ^ 2 = 1 + (Real.sqrt 2)⁻¹ by
          linarith [Real.cos_sq_add_sin_sq (Real.pi / 8), two_mul_sin_mul_cos_pi_div_eight],
      show ((Real.sqrt 2)⁻¹ : ℝ) ^ 2 = 1 / 2 by rw [sq, h2], bb84CosSq, cos_sq_pi_div_eight]
    ring
  · rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow, add_sq,
      show Real.sin (Real.pi / 8) ^ 2 + 2 * Real.sin (Real.pi / 8) * Real.cos (Real.pi / 8) +
        Real.cos (Real.pi / 8) ^ 2 = 1 + (Real.sqrt 2)⁻¹ by
          linarith [Real.cos_sq_add_sin_sq (Real.pi / 8), two_mul_sin_mul_cos_pi_div_eight],
      show ((Real.sqrt 2)⁻¹ : ℝ) ^ 2 = 1 / 2 by rw [sq, h2], bb84CosSq, cos_sq_pi_div_eight]
    ring

/-- The single-qubit Breidbart unitary `R_B = [[cos(π/8), sin(π/8)], [sin(π/8), -cos(π/8)]]`,
which rotates the Breidbart basis to the computational basis. -/
noncomputable def breidbartMatrix : Matrix Bool Bool ℂ :=
  fun i j =>
    match i, j with
    | false, false => (Real.cos (Real.pi / 8) : ℂ)
    | false, true => (Real.sin (Real.pi / 8) : ℂ)
    | true, false => (Real.sin (Real.pi / 8) : ℂ)
    | true, true => -(Real.cos (Real.pi / 8) : ℂ)

/-- `breidbartMatrix` is unitary (`R_B ∈ U(2)`). -/
theorem breidbartMatrix_mem_unitaryGroup : breidbartMatrix ∈ unitaryGroup Bool ℂ := by
  have hcs : ((Real.cos (Real.pi / 8) : ℂ) * (Real.cos (Real.pi / 8) : ℂ) +
      (Real.sin (Real.pi / 8) : ℂ) * (Real.sin (Real.pi / 8) : ℂ)) = 1 := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add, ← sq, ← sq,
      Real.cos_sq_add_sin_sq, Complex.ofReal_one]
  rw [Matrix.mem_unitaryGroup_iff]
  ext i j
  rw [Matrix.mul_apply, Fintype.sum_bool]
  cases i <;> cases j
  · simp only [breidbartMatrix, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      Complex.star_def, Complex.conj_ofReal, Matrix.one_apply_eq]
    linear_combination hcs
  · simp only [breidbartMatrix, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      Complex.star_def, Complex.conj_ofReal, map_neg,
      Matrix.one_apply_ne (by decide : false ≠ true)]
    ring
  · simp only [breidbartMatrix, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      Complex.star_def, Complex.conj_ofReal,
      Matrix.one_apply_ne (by decide : true ≠ false)]
    ring
  · simp only [breidbartMatrix, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      Complex.star_def, Complex.conj_ofReal, map_neg, Matrix.one_apply_eq]
    linear_combination hcs

/-- The Breidbart rotation as a `1`-qubit quantum gate. -/
noncomputable def breidbartGate : Gate 1 :=
  ⟨breidbartMatrix.submatrix (Equiv.funUnique (Fin 1) Bool) (Equiv.funUnique (Fin 1) Bool),
    submatrix_equiv_mem_unitary.mpr breidbartMatrix_mem_unitaryGroup⟩

/-- Entrywise action of `breidbartGate`. -/
theorem breidbartGate_apply (y x : Fin 1 → Bool) :
    (breidbartGate : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x =
      breidbartMatrix (y 0) (x 0) := by rfl

/-- Rotating any BB84 state `V^θ_z` by `breidbartMatrix` and measuring in the computational basis
yields outcome `z` with probability `cos²(π/8)`. -/
theorem breidbartMatrix_born_bb84 (θ z : Bool) :
    (∑ b₁ : Bool, ∑ b₂ : Bool,
      breidbartMatrix z b₁ * bb84Proj θ z b₁ b₂ * star (breidbartMatrix z b₂)).re =
      bb84CosSq := by
  have htr : ∑ b₁ : Bool, ∑ b₂ : Bool,
      breidbartMatrix z b₁ * bb84Proj θ z b₁ b₂ * star (breidbartMatrix z b₂) =
      (bb84Proj θ z * pureState (breidbartKet z)).trace := by
    rw [Matrix.trace]
    simp only [Matrix.diag_apply, Matrix.mul_apply, pureState_apply]
    refine Finset.sum_congr rfl fun b₁ _ => Finset.sum_congr rfl fun b₂ _ => ?_
    have hrow (b : Bool) : breidbartMatrix z b = (breidbartKet z).ofLp b := by
      cases z <;> cases b <;> rfl
    have hreal (b : Bool) : star ((breidbartKet z).ofLp b) = (breidbartKet z).ofLp b := by
      cases z <;> cases b <;> simp [breidbartKet, Complex.conj_ofReal]
    rw [hrow b₁, hrow b₂, hreal b₁, hreal b₂]
    ring
  rw [htr]
  exact re_trace_bb84Proj_mul_breidbart θ z

/-! ### Holevo–Helstrom state discrimination (Section 2.1) -/

/-- **Holevo–Helstrom upper bound** (`main.tex` Section 2.1): any two-outcome POVM distinguishing
equal-prior states `ρ` and `σ` succeeds with probability at most `½ + ½ D(ρ, σ)`. -/
theorem holevo_helstrom_upper_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : POVM Bool ι) {ρ σ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ) :
    (1 / 2 : ℝ) * (M.densityProb ρ false + M.densityProb σ true) ≤
      1 / 2 + traceDistance ρ σ / 2 :=
  helstrom_success_le M hρ hσ

/-- **Holevo–Helstrom attainment** (`main.tex` Section 2.1): the spectral Helstrom measurement
achieves equal-prior discrimination probability `½ + ½ D(ρ, σ)`. -/
theorem holevo_helstrom_optimal {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ σ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ) :
    ∃ M : POVM Bool ι,
      (1 / 2 : ℝ) * (M.densityProb ρ false + M.densityProb σ true) =
        1 / 2 + traceDistance ρ σ / 2 :=
  ⟨helstromPOVM (hρ.posSemidef.isHermitian.sub hσ.posSemidef.isHermitian),
    helstromPOVM_success hρ hσ⟩

end Papers.arxiv_2608_16495
