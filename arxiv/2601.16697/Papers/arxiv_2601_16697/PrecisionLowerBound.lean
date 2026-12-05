module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hitomi Mori, Yuta Kikuchi, Marcello
   Benedetti, Matthias Rosenkranz, "Sparsity-dependent Complexity Lower Bound of Quantum Linear
   System Solvers", arXiv:2601.16697, https://arxiv.org/abs/2601.16697, DOI:
   https://doi.org/10.1088/2058-9565/ae89e0. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_16697.BooleanComplexity
public import Papers.arxiv_2601_16697.OracleSimulation
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Query-Complexity Lower Bound of QLS in Condition Number and Target Error

Formalization of Section 3 (`sec:precision`) and Theorem 1 (`lem:qls_unbounded`) of Mori,
Kikuchi, Benedetti, and Rosenkranz, *"Sparsity-dependent Complexity Lower Bound of Quantum Linear
System Solvers"* (`arXiv:2601.16697`): for constant sparsity `s = 3`, condition number `κ ≥ 5`,
and target error `0 < ε < 1 / 6`, every quantum linear system solver in the sparse-matrix oracle
model requires `Ω(κ log(1 / ε))` queries (explicitly at least `(1 / 40) κ log(1 / ε)`).

## Main definitions

* `Papers.arxiv_2601_16697.clockPostProcessDensity`, `parityProjector`: post-processing
  single-qubit density matrix `ρ` (Eqs. `3.6`, `3.9`) and projector `Π = |1⟩⟨1|`.
* `Papers.arxiv_2601_16697.parityBMat`, `parityAMat`, `parityAMatFin`, `parityPosOracle`:
  clock-evolution matrices `B` and `A = I - δ^{1/n} B` (Eqs. `eq:a_def_parity`–`eq:u_def_parity`)
  and their input-independent `3`-sparse position oracle.

## Main results

* `Papers.arxiv_2601_16697.isDensityMatrix_clockPostProcessDensity` and
  `Papers.arxiv_2601_16697.trace_clockPostProcessDensity_parityProjector`: exact density-matrix
  validity and Eq. `3.10` acceptance probability identity.
* `Papers.arxiv_2601_16697.clockPostProcess_bias_of_approx`: sharp orthogonal-decomposition
  error bound `1 / 2 ± (p - 2 ε²) / 4` shared with Section 4.
* `Papers.arxiv_2601_16697.section3_triangle_bound_neg_at_one_tenth`: witness for the
  formalization note documenting that the loose triangle bound `p/2 - 3√p ε + ε²/2` in
  Eq. `3.13` becomes negative at `ε = 1/10, δ = 6ε`.
* `Papers.arxiv_2601_16697.qls_precision_lower_bound` (Theorem 1, `lem:qls_unbounded`):
  `(1 / 40) · κ · log(1 / ε) ≤ alg.queries` for every `3`-sparse QLS solver with `κ ≥ 5` and
  `0 < ε < 1 / 6`.
-/

public section

namespace Papers.arxiv_2601_16697

open Finset Matrix Cslib Cslib.Quantum
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder

/-! ### Shared clock-measurement post-processing and orthogonal error analysis -/

/-- Single-qubit projector `Π = |1⟩⟨1|` on `Bool` (Section 3, line 286). -/
def parityProjector : Matrix Bool Bool ℂ :=
  Matrix.diagonal fun b => if b then 1 else 0

/-- `parityProjector` is an orthogonal projector. -/
theorem isProjector_parityProjector : IsProjector parityProjector := by
  rw [isProjector_iff]
  refine ⟨?_, ?_⟩
  · ext a b
    simp only [parityProjector, conjTranspose_apply, diagonal_apply]
    by_cases h : a = b
    · subst h; cases a <;> simp
    · simp [h, Ne.symm h]
  · rw [parityProjector, Matrix.diagonal_mul_diagonal]
    congr 1; funext b; cases b <;> simp

/-- Clock projector `Π_c = ∑_{c ∈ S_c} |c⟩⟨c|` on a finite clock/auxiliary register `C`. -/
def clockProjector {C : Type*} [DecidableEq C] (S_c : Finset C) : Matrix C C ℂ :=
  Matrix.diagonal fun c => if c ∈ S_c then 1 else 0

/-- Post-processed single-qubit density matrix
`ρ := Tr_c[(I ⊗ Π_c)|ψ⟩⟨ψ|] + Tr[(I ⊗ (I - Π_c))|ψ⟩⟨ψ|] · (I / 2)`
(Section 3, Eqs. `3.6` and `3.9`). -/
noncomputable def clockPostProcessDensity {C : Type*} [Fintype C] [DecidableEq C]
    (S_c : Finset C) (ψ : EuclideanSpace ℂ (Bool × C)) : Matrix Bool Bool ℂ :=
  partialTraceRight (((1 : Matrix Bool Bool ℂ) ⊗ₖ clockProjector S_c) * pureState ψ) +
    ((((1 : Matrix Bool Bool ℂ) ⊗ₖ (1 - clockProjector S_c)) * pureState ψ).trace / 2) •
      (1 : Matrix Bool Bool ℂ)

/-- Entrywise formula for `clockPostProcessDensity S_c ψ`. -/
theorem clockPostProcessDensity_apply {C : Type*} [Fintype C] [DecidableEq C]
    (S_c : Finset C) (ψ : EuclideanSpace ℂ (Bool × C)) (a b : Bool) :
    clockPostProcessDensity S_c ψ a b =
      (∑ c ∈ S_c, ψ.ofLp (a, c) * star (ψ.ofLp (b, c))) +
        (if a = b then
          ((∑ x : Bool, ∑ c ∈ S_cᶜ, ‖ψ.ofLp (x, c)‖ ^ 2 : ℝ) : ℂ) / 2
        else 0) := by
  have h1 : partialTraceRight (((1 : Matrix Bool Bool ℂ) ⊗ₖ clockProjector S_c) * pureState ψ) a b =
      ∑ c ∈ S_c, ψ.ofLp (a, c) * star (ψ.ofLp (b, c)) := by
    simp only [partialTraceRight_apply, Matrix.mul_apply, Fintype.sum_prod_type,
      kroneckerMap_apply, Matrix.one_apply, clockProjector, diagonal_apply, pureState_apply]
    have hinner (c : C) :
        ∑ a' : Bool, ∑ c' : C,
          ((if a = a' then (1 : ℂ) else 0) *
            if c = c' then (if c ∈ S_c then 1 else 0) else 0) *
          (ψ.ofLp (a', c') * star (ψ.ofLp (b, c))) =
        if c ∈ S_c then ψ.ofLp (a, c) * star (ψ.ofLp (b, c)) else 0 := by
      rw [sum_eq_single a]
      · rw [sum_eq_single c]
        · by_cases hc : c ∈ S_c <;> simp [hc]
        · intro c' _ hc'; simp [hc'.symm]
        · intro h; exact absurd (mem_univ c) h
      · intro a' _ ha'; refine sum_eq_zero fun c' _ => by simp [ha'.symm]
      · intro h; exact absurd (mem_univ a) h
    simp_rw [hinner]
    rw [← sum_filter, filter_mem_eq_inter, univ_inter]
  have h2 : (((1 : Matrix Bool Bool ℂ) ⊗ₖ (1 - clockProjector S_c)) * pureState ψ).trace =
      ((∑ x : Bool, ∑ c ∈ S_cᶜ, ‖ψ.ofLp (x, c)‖ ^ 2 : ℝ) : ℂ) := by
    simp only [trace, diag_apply, Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply,
      Matrix.sub_apply, Matrix.one_apply, clockProjector, diagonal_apply, pureState_apply]
    push_cast
    refine sum_congr rfl fun x _ => ?_
    have hterm (c : C) :
        ∑ a' : Bool, ∑ c' : C,
          ((if x = a' then (1 : ℂ) else 0) *
            ((if c = c' then 1 else 0) - if c = c' then (if c ∈ S_c then 1 else 0) else 0)) *
          (ψ.ofLp (a', c') * star (ψ.ofLp (x, c))) =
        if c ∉ S_c then (‖ψ.ofLp (x, c)‖ : ℂ) ^ 2 else 0 := by
      rw [sum_eq_single x]
      · rw [sum_eq_single c]
        · simp only [↓reduceIte, one_mul, Complex.star_def, Complex.mul_conj,
            Complex.normSq_eq_norm_sq]
          push_cast
          by_cases hc : c ∈ S_c <;> simp [hc]
        · intro c' _ hc'; simp [hc'.symm]
        · intro h; exact absurd (mem_univ c) h
      · intro a' _ ha'; refine sum_eq_zero fun c' _ => by simp [ha'.symm]
      · intro h; exact absurd (mem_univ x) h
    simp_rw [hterm]
    rw [← sum_filter]
    congr 1; ext c; simp
  simp only [clockPostProcessDensity, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul, h1, h2]
  split_ifs <;> simp

/-- For any unit state `ψ`, `clockPostProcessDensity S_c ψ` is a genuine density matrix. -/
theorem isDensityMatrix_clockPostProcessDensity {C : Type*} [Fintype C] [DecidableEq C]
    (S_c : Finset C) {ψ : EuclideanSpace ℂ (Bool × C)} (hψ : ‖ψ‖ = 1) :
    IsDensityMatrix (clockPostProcessDensity S_c ψ) := by
  let M₁ : Matrix Bool Bool ℂ :=
    ∑ c ∈ S_c, pureState (WithLp.toLp 2 fun b => ψ.ofLp (b, c))
  let p_rem : ℝ := ∑ x : Bool, ∑ c ∈ S_cᶜ, ‖ψ.ofLp (x, c)‖ ^ 2
  have hp_rem_nn : 0 ≤ p_rem := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have hdecomp : clockPostProcessDensity S_c ψ =
      M₁ + ((p_rem / 2 : ℝ) : ℂ) • (1 : Matrix Bool Bool ℂ) := by
    ext a b
    rw [clockPostProcessDensity_apply]
    simp only [M₁, Matrix.add_apply, Matrix.sum_apply, pureState_apply,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, p_rem]
    push_cast
    split_ifs <;> simp
  rw [hdecomp]
  refine ⟨?_, ?_⟩
  · refine (posSemidef_sum S_c fun c _ => posSemidef_pureState _).add ?_
    exact PosSemidef.smul PosSemidef.one
      (by rw [Complex.le_def]; exact ⟨by simp; linarith, by simp⟩)
  · simp only [M₁, trace_add, trace_sum, trace_smul, trace_pureState, trace_one, Fintype.card_bool,
      smul_eq_mul]
    have hM₁ : ∑ c ∈ S_c, ((‖(WithLp.toLp 2 fun b => ψ.ofLp (b, c) :
        EuclideanSpace ℂ Bool)‖ ^ 2 : ℝ) : ℂ) =
        ((∑ x : Bool, ∑ c ∈ S_c, ‖ψ.ofLp (x, c)‖ ^ 2 : ℝ) : ℂ) := by
      simp_rw [EuclideanSpace.norm_sq_eq]
      push_cast
      exact sum_comm
    rw [hM₁]
    have htot : (∑ x : Bool, ∑ c ∈ S_c, ‖ψ.ofLp (x, c)‖ ^ 2) + p_rem = 1 := by
      simp only [p_rem, ← sum_add_distrib]
      have h1 : ∑ x : Bool, ((∑ c ∈ S_c, ‖ψ.ofLp (x, c)‖ ^ 2) +
          ∑ c ∈ S_cᶜ, ‖ψ.ofLp (x, c)‖ ^ 2) = ‖ψ‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
        refine sum_congr rfl fun x _ => Finset.sum_add_sum_compl S_c _
      rw [h1, hψ, one_pow]
    have hcast : ((∑ x : Bool, ∑ c ∈ S_c, ‖ψ.ofLp (x, c)‖ ^ 2 : ℝ) : ℂ) +
        ((p_rem / 2 : ℝ) : ℂ) * 2 = 1 := by
      have : (∑ x : Bool, ∑ c ∈ S_c, ‖ψ.ofLp (x, c)‖ ^ 2) + p_rem / 2 * 2 = 1 := by linarith
      exact_mod_cast this
    simpa using hcast

/-- **Exact acceptance probability of `clockPostProcessDensity`** (Eq. `3.10`, lines 315–318, and
its sharp orthogonal form): for any unit state `ψ : EuclideanSpace ℂ (Bool × C)`,
`Re Tr[ρ Π] = 1/2 + (‖(Π ⊗ Π_c) ψ‖² - ‖((I - Π) ⊗ Π_c) ψ‖²) / 2`. -/
theorem trace_clockPostProcessDensity_parityProjector {C : Type*} [Fintype C] [DecidableEq C]
    (S_c : Finset C) {ψ : EuclideanSpace ℂ (Bool × C)} (hψ : ‖ψ‖ = 1) :
    ((clockPostProcessDensity S_c ψ) * parityProjector).trace.re =
      1 / 2 + ((∑ c ∈ S_c, ‖ψ.ofLp (true, c)‖ ^ 2) -
        (∑ c ∈ S_c, ‖ψ.ofLp (false, c)‖ ^ 2)) / 2 := by
  have htr : ((clockPostProcessDensity S_c ψ) * parityProjector).trace =
      clockPostProcessDensity S_c ψ true true := by
    simp [trace, diag_apply, Matrix.mul_apply, parityProjector]
  rw [htr, clockPostProcessDensity_apply]
  have hnorm_sum : (∑ c ∈ S_c, ψ.ofLp (true, c) * star (ψ.ofLp (true, c))) =
      ((∑ c ∈ S_c, ‖ψ.ofLp (true, c)‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    refine sum_congr rfl fun c _ => ?_
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast; rfl
  have hcompl : ∑ x : Bool, ∑ c ∈ S_cᶜ, ‖ψ.ofLp (x, c)‖ ^ 2 =
      1 - ((∑ c ∈ S_c, ‖ψ.ofLp (true, c)‖ ^ 2) + (∑ c ∈ S_c, ‖ψ.ofLp (false, c)‖ ^ 2)) := by
    have htot : (∑ x : Bool, ∑ c ∈ S_c, ‖ψ.ofLp (x, c)‖ ^ 2) +
        (∑ x : Bool, ∑ c ∈ S_cᶜ, ‖ψ.ofLp (x, c)‖ ^ 2) = 1 := by
      rw [← sum_add_distrib]
      have h1 : ∑ x : Bool, ((∑ c ∈ S_c, ‖ψ.ofLp (x, c)‖ ^ 2) +
          ∑ c ∈ S_cᶜ, ‖ψ.ofLp (x, c)‖ ^ 2) = ‖ψ‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
        refine sum_congr rfl fun x _ => Finset.sum_add_sum_compl S_c _
      rw [h1, hψ, one_pow]
    rw [Fintype.sum_bool] at htot
    linarith
  simp only [↓reduceIte, hnorm_sum, hcompl]
  rw [Complex.add_re, Complex.ofReal_re, Complex.div_ofNat_re, Complex.ofReal_re]
  ring

/-- **Sharp orthogonal error bound** for clock post-processing (shared by Section 3 and Section 4):
if a unit state `φ` on `(Bool × C) × Aux` approximates `ψ ⊗ w` within `ℓ²`-distance `ε`, where
on `S_c` the exact state `ψ` is supported exclusively on `(targetBit, c)` with total squared
weight `p > 2 ε²`, then the post-processed acceptance probability `1/2 + (p₁ - p₀) / 2` separates
`targetBit = true` and `targetBit = false` by at least `(p - 2 ε²) / 4`. -/
theorem clockPostProcess_bias_of_approx {C Aux : Type*} [Fintype C] [Fintype Aux]
    (S_c : Finset C) {φ : EuclideanSpace ℂ ((Bool × C) × Aux)}
    {ψ : EuclideanSpace ℂ (Bool × C)} {w : EuclideanSpace ℂ Aux}
    (hw : ‖w‖ = 1) {ε p : ℝ} (happrox : ‖φ - tensorVec ψ w‖ ≤ ε)
    (targetBit : Bool)
    (hp_pos : ∑ c ∈ S_c, ‖ψ.ofLp (targetBit, c)‖ ^ 2 = p)
    (hp_zero : ∀ c ∈ S_c, ψ.ofLp (!targetBit, c) = 0)
    (hgap : 2 * ε ^ 2 < p) :
    let p₁ : ℝ := ∑ c ∈ S_c, ∑ a : Aux, ‖φ.ofLp ((true, c), a)‖ ^ 2
    let p₀ : ℝ := ∑ c ∈ S_c, ∑ a : Aux, ‖φ.ofLp ((false, c), a)‖ ^ 2
    (targetBit = true → 1 / 2 + (p - 2 * ε ^ 2) / 4 ≤ 1 / 2 + (p₁ - p₀) / 2) ∧
    (targetBit = false → 1 / 2 + (p₁ - p₀) / 2 ≤ 1 / 2 - (p - 2 * ε ^ 2) / 4) := by
  intro p₁ p₀
  have hp0 : 0 ≤ p := by rw [← hp_pos]; exact sum_nonneg fun _ _ => sq_nonneg _
  -- Orthogonal projection norms on `(b, c, a)` for `c ∈ S_c`.
  let projVec (b : Bool) (u : EuclideanSpace ℂ ((Bool × C) × Aux)) :
      EuclideanSpace ℂ (S_c × Aux) :=
    WithLp.toLp 2 fun (c, a) => u.ofLp ((b, c.1), a)
  have hproj_norm_sq (b : Bool) (u : EuclideanSpace ℂ ((Bool × C) × Aux)) :
      ‖projVec b u‖ ^ 2 = ∑ c ∈ S_c, ∑ a : Aux, ‖u.ofLp ((b, c), a)‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    simpa [projVec] using Finset.sum_attach S_c fun c => ∑ a : Aux, ‖u.ofLp ((b, c), a)‖ ^ 2
  let Δ := φ - tensorVec ψ w
  let e_hit := ‖projVec targetBit Δ‖
  let e_miss := ‖projVec (!targetBit) Δ‖
  have hsum_err : e_hit ^ 2 + e_miss ^ 2 ≤ ε ^ 2 := by
    have h1 : e_hit ^ 2 + e_miss ^ 2 ≤ ‖Δ‖ ^ 2 := by
      rw [hproj_norm_sq, hproj_norm_sq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type,
        Fintype.sum_prod_type]
      have hsplit : ∑ b : Bool, ∑ c : C, ∑ a : Aux, ‖Δ.ofLp ((b, c), a)‖ ^ 2 =
          (∑ c : C, ∑ a : Aux, ‖Δ.ofLp ((targetBit, c), a)‖ ^ 2) +
          (∑ c : C, ∑ a : Aux, ‖Δ.ofLp ((!targetBit, c), a)‖ ^ 2) := by
        cases targetBit
        · simp only [Bool.not_false, Fintype.sum_bool]; ring
        · simp only [Bool.not_true, Fintype.sum_bool]
      rw [hsplit]
      exact add_le_add
        (sum_le_sum_of_subset_of_nonneg (subset_univ S_c) fun _ _ _ =>
          sum_nonneg fun _ _ => sq_nonneg _)
        (sum_le_sum_of_subset_of_nonneg (subset_univ S_c) fun _ _ _ =>
          sum_nonneg fun _ _ => sq_nonneg _)
    exact h1.trans (pow_le_pow_left₀ (norm_nonneg _) happrox 2)
  have hhit_exact : ‖projVec targetBit (tensorVec ψ w)‖ = Real.sqrt p := by
    have hsq : ‖projVec targetBit (tensorVec ψ w)‖ ^ 2 = p := by
      rw [hproj_norm_sq]
      calc ∑ c ∈ S_c, ∑ a : Aux, ‖(tensorVec ψ w).ofLp ((targetBit, c), a)‖ ^ 2
          = ∑ c ∈ S_c, ‖ψ.ofLp (targetBit, c)‖ ^ 2 * ∑ a : Aux, ‖w.ofLp a‖ ^ 2 := by
              refine sum_congr rfl fun c _ => ?_
              rw [mul_sum]
              refine sum_congr rfl fun a _ => ?_
              rw [tensorVec_ofLp, norm_mul, mul_pow]
        _ = ∑ c ∈ S_c, ‖ψ.ofLp (targetBit, c)‖ ^ 2 := by
              have hwn : ∑ a : Aux, ‖w.ofLp a‖ ^ 2 = 1 := by
                rw [← EuclideanSpace.norm_sq_eq, hw, one_pow]
              simp [hwn]
        _ = p := hp_pos
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  have hmiss_exact : projVec (!targetBit) (tensorVec ψ w) = 0 := by
    ext ⟨⟨c, hc⟩, a⟩
    simp [projVec, tensorVec_ofLp, hp_zero c hc]
  have hproj_sub (b : Bool) : projVec b Δ = projVec b φ - projVec b (tensorVec ψ w) := by
    ext ⟨⟨c, hc⟩, a⟩; rfl
  have hhit_lb : Real.sqrt p - e_hit ≤ ‖projVec targetBit φ‖ := by
    have htri := norm_sub_norm_le (projVec targetBit (tensorVec ψ w)) (projVec targetBit φ)
    have hsym : ‖projVec targetBit (tensorVec ψ w) - projVec targetBit φ‖ = e_hit := by
      rw [norm_sub_rev, ← hproj_sub]
    rw [hhit_exact, hsym] at htri
    linarith
  have he_hit_le : e_hit ≤ Real.sqrt p := by
    have hsq : e_hit ^ 2 ≤ p := by nlinarith [sq_nonneg e_miss]
    exact Real.le_sqrt_of_sq_le hsq
  have hmiss_eq : ‖projVec (!targetBit) φ‖ = e_miss := by
    change ‖projVec (!targetBit) φ‖ = ‖projVec (!targetBit) Δ‖
    rw [hproj_sub, hmiss_exact, sub_zero]
  have hcore : (p - 2 * ε ^ 2) / 2 ≤
      ‖projVec targetBit φ‖ ^ 2 - ‖projVec (!targetBit) φ‖ ^ 2 := by
    have h1 : (Real.sqrt p - e_hit) ^ 2 ≤ ‖projVec targetBit φ‖ ^ 2 :=
      pow_le_pow_left₀ (by linarith) hhit_lb 2
    rw [hmiss_eq]
    have hsqp : Real.sqrt p ^ 2 = p := Real.sq_sqrt hp0
    nlinarith [sq_nonneg (Real.sqrt p - 2 * e_hit)]
  constructor
  · intro htb
    subst htb
    simp only [Bool.not_true] at hcore
    have hp1 : p₁ = ‖projVec true φ‖ ^ 2 := (hproj_norm_sq true φ).symm
    have hp0' : p₀ = ‖projVec false φ‖ ^ 2 := (hproj_norm_sq false φ).symm
    rw [hp1, hp0']
    linarith
  · intro htb
    subst htb
    simp only [Bool.not_false] at hcore
    have hp1 : p₁ = ‖projVec true φ‖ ^ 2 := (hproj_norm_sq true φ).symm
    have hp0' : p₀ = ‖projVec false φ‖ ^ 2 := (hproj_norm_sq false φ).symm
    rw [hp1, hp0']
    linarith

/-- Lift a `T`-query quantum algorithm whose output state lives in
`State M (Fin N × Aux)` (via a zero-extension embedding `emb` onto `(⟨0, hM⟩, false, ·)`) with a
coordinate equivalence `e : Bool × C ≃ Fin N` to a `T`-query algorithm with a coin qubit in the
workspace implementing the clock post-processing measurement probability `1/2 + (p₁ - p₀)/2`. -/
theorem quantumQuerySolvesWithBias_of_clockPostProcess {N M T : ℕ} {C Aux : Type}
    [Fintype Aux] (hM : 0 < M) (e : Bool × C ≃ Fin N) (S_c : Finset C)
    {P : BitString M → Prop} {f : BitString M → Bool} {ε : ℝ} (hε : 0 < ε)
    (emb : EuclideanSpace ℂ (Fin N × Aux) →ₗᵢ[ℂ] State M (Fin N × Aux))
    (hemb : ∀ (ψ : EuclideanSpace ℂ (Fin N × Aux)) (q : Fin M) (c : Bool) (p : Fin N × Aux),
      (emb ψ).ofLp (q, c, p) = if q = ⟨0, hM⟩ ∧ c = false then ψ.ofLp p else 0)
    (U : ℕ → State M (Fin N × Aux) →ₗᵢ[ℂ] State M (Fin N × Aux))
    {ψ₀ : EuclideanSpace ℂ (Fin N × Aux)} (hψ₀ : ‖ψ₀‖ = 1)
    (out : BitString M → EuclideanSpace ℂ (Fin N × Aux))
    (hout : ∀ x : BitString M, run U (emb ψ₀) x T = emb (out x))
    (hout_norm : ∀ x : BitString M, ‖out x‖ = 1)
    (h1 : ∀ x, P x → f x = true →
      (1 / 2 : ℝ) + ε ≤
        1 / 2 + ((∑ c ∈ S_c, ∑ a : Aux, ‖(out x).ofLp (e (true, c), a)‖ ^ 2) -
          (∑ c ∈ S_c, ∑ a : Aux, ‖(out x).ofLp (e (false, c), a)‖ ^ 2)) / 2)
    (h0 : ∀ x, P x → f x = false →
      1 / 2 + ((∑ c ∈ S_c, ∑ a : Aux, ‖(out x).ofLp (e (true, c), a)‖ ^ 2) -
        (∑ c ∈ S_c, ∑ a : Aux, ‖(out x).ofLp (e (false, c), a)‖ ^ 2)) / 2 ≤
        (1 / 2 : ℝ) - ε) :
    QuantumQuerySolvesWithBias P f T ε := by
  classical
  have : Finite C := Finite.of_injective (fun c => e (true, c)) fun _ _ h =>
    (Prod.mk.inj (e.injective h)).2
  let : Fintype C := Fintype.ofFinite C
  -- Adjoin a coin qubit `Bool` initialized in `|+⟩` via `Cslib.Quantum.controlled`.
  let φ₀ : State M (Fin N × Aux) := emb ψ₀
  have hφ₀_norm : ‖φ₀‖ = 1 := by rw [emb.norm_map, hψ₀]
  let initCoin : State M ((Fin N × Aux) × Bool) := WithLp.toLp 2 fun (q, c, p, coin) =>
    ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * φ₀.ofLp (q, c, p)
  have hinit_norm : ‖initCoin‖ = 1 := by
    have hsq : ‖initCoin‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
      simp only [initCoin, Fintype.sum_prod_type, norm_mul, mul_pow]
      have hinv : ‖((Real.sqrt 2 : ℝ) : ℂ)⁻¹‖ ^ 2 = (2 : ℝ)⁻¹ := by
        rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow,
          Real.sq_sqrt (by norm_num)]
      simp_rw [hinv]
      have htot : ∑ q : Fin M, ∑ c : Bool, ∑ i : Fin N, ∑ a : Aux, ∑ _coin : Bool,
            (2 : ℝ)⁻¹ * ‖φ₀.ofLp (q, c, i, a)‖ ^ 2 = ‖φ₀‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
        refine sum_congr rfl fun q _ => ?_
        rw [Fintype.sum_prod_type]
        refine sum_congr rfl fun c _ => ?_
        rw [Fintype.sum_prod_type]
        refine sum_congr rfl fun i _ => sum_congr rfl fun a _ => by
          rw [Fintype.sum_bool]; ring
      rw [htot, hφ₀_norm, one_pow]
    exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg initCoin])
  let Ucoin : ℕ → State M ((Fin N × Aux) × Bool) →ₗᵢ[ℂ] State M ((Fin N × Aux) × Bool) :=
    fun t => controlled fun _ : Bool => U t
  let S_acc : Finset (Fin M × Bool × ((Fin N × Aux) × Bool)) :=
    univ.filter fun (q, c, (i, a), coin) =>
      if (e.symm i).2 ∈ S_c then (e.symm i).1 = true else coin = true
  have hprob (x : BitString M) :
      measureProb (run Ucoin initCoin x T) S_acc =
        1 / 2 + ((∑ c ∈ S_c, ∑ a : Aux, ‖(out x).ofLp (e (true, c), a)‖ ^ 2) -
          (∑ c ∈ S_c, ∑ a : Aux, ‖(out x).ofLp (e (false, c), a)‖ ^ 2)) / 2 := by
    rw [measureProb_eq_sum_slice, Fintype.sum_bool]
    have hslice (coin : Bool) : slice coin (run Ucoin initCoin x T) =
        ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • emb (out x) := by
      rw [slice_run]
      have hs0 : slice coin initCoin = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • φ₀ := by
        ext ⟨q, c, p⟩; rfl
      rw [hs0, run_smul, hout x]
    rw [hslice true, hslice false, measureProb_smul, measureProb_smul]
    have hinv : ‖((Real.sqrt 2 : ℝ) : ℂ)⁻¹‖ ^ 2 = (2 : ℝ)⁻¹ := by
      rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow,
        Real.sq_sqrt (by norm_num)]
    rw [hinv]
    have hmp_emb (Ppred : Fin N × Aux → Prop) :
        measureProb (emb (out x))
          (univ.filter fun p : Fin M × Bool × (Fin N × Aux) => Ppred p.2.2) =
        ∑ p ∈ univ.filter Ppred, ‖(out x).ofLp p‖ ^ 2 := by
      rw [measureProb, sum_filter, Fintype.sum_prod_type]
      rw [sum_eq_single (⟨0, hM⟩ : Fin M)]
      · rw [Fintype.sum_prod_type, Fintype.sum_bool]
        have ht0 : ∑ p : Fin N × Aux,
            (if Ppred p then ‖(emb (out x)).ofLp (⟨0, hM⟩, true, p)‖ ^ 2 else 0) = 0 := by
          refine sum_eq_zero fun p _ => by simp [hemb]
        rw [ht0, zero_add, sum_filter]
        refine sum_congr rfl fun p _ => by simp [hemb]
      · intro q _ hq
        refine sum_eq_zero fun ⟨c, p⟩ _ => by simp [hemb, hq]
      · intro h; exact absurd (mem_univ (⟨0, hM⟩ : Fin M)) h
    have hfilt_t : (univ.filter fun p : Fin M × Bool × (Fin N × Aux) =>
        (p.1, p.2.1, p.2.2, true) ∈ S_acc) =
        univ.filter fun p : Fin M × Bool × (Fin N × Aux) =>
          ((e.symm p.2.2.1).2 ∈ S_c → (e.symm p.2.2.1).1 = true) := by
      ext ⟨q, c, i, a⟩
      simp only [mem_filter, mem_univ, true_and, S_acc]
      by_cases h : (e.symm i).2 ∈ S_c <;> simp [h]
    have hfilt_f : (univ.filter fun p : Fin M × Bool × (Fin N × Aux) =>
        (p.1, p.2.1, p.2.2, false) ∈ S_acc) =
        univ.filter fun p : Fin M × Bool × (Fin N × Aux) =>
          ((e.symm p.2.2.1).2 ∈ S_c ∧ (e.symm p.2.2.1).1 = true) := by
      ext ⟨q, c, i, a⟩
      simp only [mem_filter, mem_univ, true_and, S_acc]
      by_cases h : (e.symm i).2 ∈ S_c <;> simp [h]
    have hmp_t : measureProb (emb (out x))
        (univ.filter fun p : Fin M × Bool × (Fin N × Aux) =>
          (e.symm p.2.2.1).2 ∈ S_c → (e.symm p.2.2.1).1 = true) =
        ∑ p ∈ univ.filter (fun p : Fin N × Aux =>
          (e.symm p.1).2 ∈ S_c → (e.symm p.1).1 = true), ‖(out x).ofLp p‖ ^ 2 := by
      convert hmp_emb (fun p => (e.symm p.1).2 ∈ S_c → (e.symm p.1).1 = true)
    have hmp_f : measureProb (emb (out x))
        (univ.filter fun p : Fin M × Bool × (Fin N × Aux) =>
          (e.symm p.2.2.1).2 ∈ S_c ∧ (e.symm p.2.2.1).1 = true) =
        ∑ p ∈ univ.filter (fun p : Fin N × Aux =>
          (e.symm p.1).2 ∈ S_c ∧ (e.symm p.1).1 = true), ‖(out x).ofLp p‖ ^ 2 := by
      convert hmp_emb (fun p => (e.symm p.1).2 ∈ S_c ∧ (e.symm p.1).1 = true)
    rw [hfilt_t, hfilt_f, hmp_t, hmp_f]
    let eTot : (Bool × C) × Aux ≃ Fin N × Aux := Equiv.prodCongr e (Equiv.refl Aux)
    have hsum1 : ∑ p ∈ univ.filter (fun p : Fin N × Aux =>
          (e.symm p.1).2 ∈ S_c ∧ (e.symm p.1).1 = true), ‖(out x).ofLp p‖ ^ 2 =
        ∑ c ∈ S_c, ∑ a : Aux, ‖(out x).ofLp (e (true, c), a)‖ ^ 2 := by
      rw [sum_filter, ← Equiv.sum_comp eTot, Fintype.sum_prod_type, Fintype.sum_prod_type,
        Fintype.sum_bool]
      simp only [eTot, Equiv.prodCongr_apply, Equiv.refl_apply, Prod.map_apply,
        Equiv.symm_apply_apply, Bool.false_eq_true, and_false, ↓reduceIte, sum_const_zero,
        add_zero, and_true]
      conv_rhs => rw [show S_c = univ.filter (· ∈ S_c) by ext c; simp, sum_filter]
      refine sum_congr rfl fun c _ => by by_cases hc : c ∈ S_c <;> simp [hc]
    have hsum2 : ∑ p ∈ univ.filter (fun p : Fin N × Aux =>
          (e.symm p.1).2 ∈ S_c → (e.symm p.1).1 = true), ‖(out x).ofLp p‖ ^ 2 =
        1 - ∑ c ∈ S_c, ∑ a : Aux, ‖(out x).ofLp (e (false, c), a)‖ ^ 2 := by
      have hcompl := Finset.sum_filter_add_sum_filter_not (univ : Finset (Fin N × Aux))
        (fun p => (e.symm p.1).2 ∈ S_c → (e.symm p.1).1 = true) (fun p => ‖(out x).ofLp p‖ ^ 2)
      have htot : ∑ p : Fin N × Aux, ‖(out x).ofLp p‖ ^ 2 = 1 := by
        rw [← EuclideanSpace.norm_sq_eq, hout_norm x, one_pow]
      have hneg : ∑ p ∈ univ.filter (fun p : Fin N × Aux =>
            ¬((e.symm p.1).2 ∈ S_c → (e.symm p.1).1 = true)), ‖(out x).ofLp p‖ ^ 2 =
          ∑ c ∈ S_c, ∑ a : Aux, ‖(out x).ofLp (e (false, c), a)‖ ^ 2 := by
        rw [sum_filter, ← Equiv.sum_comp eTot, Fintype.sum_prod_type, Fintype.sum_prod_type,
          Fintype.sum_bool]
        simp only [eTot, Equiv.prodCongr_apply, Equiv.refl_apply, Prod.map_apply,
          Equiv.symm_apply_apply, not_imp, Bool.not_eq_true, not_true_eq_false, and_false,
          ↓reduceIte, sum_const_zero, zero_add, and_true]
        conv_rhs => rw [show S_c = univ.filter (· ∈ S_c) by ext c; simp, sum_filter]
        refine sum_congr rfl fun c _ => by by_cases hc : c ∈ S_c <;> simp [hc]
      linarith
    rw [hsum1, hsum2]
    ring
  refine quantumQuerySolvesWithBias_of_measureProb hε Ucoin hinit_norm S_acc
    (fun x hx hf => by rw [hprob x]; exact h1 x hx hf)
    (fun x hx hf => by rw [hprob x]; exact h0 x hx hf)

/-! ### Section 3 clock-evolution matrix `A = I - δ^{1/n} B` (Eqs. `3.1`–`3.3`) -/

/-- Canonical equivalence `Bool ≃ Fin 2` mapping `false ↦ 0` and `true ↦ 1`. -/
private def boolEquivFin2 : Bool ≃ Fin 2 where
  toFun b := if b then 1 else 0
  invFun i := i.val = 1
  left_inv b := by cases b <;> decide
  right_inv i := by fin_cases i <;> decide

/-- Index equivalence `Bool × Fin (3 * n) ≃ Fin (2 * (3 * n))`. -/
def parityClockEquiv (n : ℕ) : Bool × Fin (3 * n) ≃ Fin (2 * (3 * n)) :=
  (Equiv.prodCongr boolEquivFin2 (Equiv.refl _)).trans finProdFinEquiv

/-- Clock-step bit queried at step `s ∈ {0, …, 3n - 1}` in `B` (Eq. `eq:b_def_parity`):
`x_s` on `[0, n)`, `false` on `[n, 2n)`, and `x_{3n - 1 - s}` on `[2n, 3n)`. -/
def parityStepBit (n : ℕ) (x : BitString n) (s : Fin (3 * n)) : Bool :=
  if h1 : s.val < n then x ⟨s.val, h1⟩
  else if h2 : s.val < 2 * n then false
  else x ⟨3 * n - 1 - s.val, by omega⟩

/-- Basis permutation implementing the unitary clock operator `B` (Eq. `eq:b_def_parity`):
`|k, s⟩ ↦ |k ⊕ parityStepBit n x s, s + 1 mod 3n⟩`. -/
def parityBPerm {n : ℕ} (hn : 0 < n) (x : BitString n) : Equiv.Perm (Bool × Fin (3 * n)) :=
  let step : Fin (3 * n) := ⟨1 % (3 * n), Nat.mod_lt _ (by omega)⟩
  { toFun := fun (k, s) => (k ^^ parityStepBit n x s, finAddMod s step)
    invFun := fun (k, s) =>
      let s' := finSubMod s step
      (k ^^ parityStepBit n x s', s')
    left_inv := fun (k, s) => by
      simp [finSubMod_finAddMod]
    right_inv := fun (k, s) => by
      simp [finAddMod_finSubMod] }

/-- Matrix representation of the unitary operator `B` (Eq. `eq:b_def_parity`). -/
def parityBMat {n : ℕ} (hn : 0 < n) (x : BitString n) :
    Matrix (Bool × Fin (3 * n)) (Bool × Fin (3 * n)) ℂ :=
  Matrix.of fun p q => if parityBPerm hn x q = p then 1 else 0

/-- Action of `parityBMat` is the permutation unitary `parityBPerm`. -/
theorem applyMat_parityBMat {n : ℕ} (hn : 0 < n) (x : BitString n)
    (v : EuclideanSpace ℂ (Bool × Fin (3 * n))) :
    applyMat (parityBMat hn x) v =
      LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (parityBPerm hn x) v := by
  ext p
  rw [applyMat_ofLp, Matrix.mulVec, dotProduct, LinearIsometryEquiv.piLpCongrLeft_apply]
  simp only [parityBMat, Matrix.of_apply, ite_mul, one_mul, zero_mul]
  rw [sum_eq_single ((parityBPerm hn x).symm p)]
  · simp
  · intro q _ hq
    exact ite_eq_right_iff.mpr fun h => absurd ((Equiv.eq_symm_apply _).mpr h) hq
  · intro h; exact absurd (mem_univ _) h

/-- `parityBMat` preserves `ℓ²` norms (`B` is unitary, line 350). -/
theorem norm_applyMat_parityBMat {n : ℕ} (hn : 0 < n) (x : BitString n)
    (v : EuclideanSpace ℂ (Bool × Fin (3 * n))) :
    ‖applyMat (parityBMat hn x) v‖ = ‖v‖ := by
  rw [applyMat_parityBMat, LinearIsometryEquiv.norm_map]

/-- System matrix `A := I - δ^{1/n} B` on `Bool × Fin (3 * n)` (Eq. `eq:a_def_parity`). -/
noncomputable def parityAMat {n : ℕ} (hn : 0 < n) (δ : ℝ) (x : BitString n) :
    Matrix (Bool × Fin (3 * n)) (Bool × Fin (3 * n)) ℂ :=
  1 - ((δ ^ (1 / (n : ℝ)) : ℝ) : ℂ) • parityBMat hn x

/-- Reindexed `A` on `Fin (2 * (3 * n))` for Problem 1 (`prob:QLS`). -/
noncomputable def parityAMatFin {n : ℕ} (hn : 0 < n) (δ : ℝ) (x : BitString n) :
    Matrix (Fin (2 * (3 * n))) (Fin (2 * (3 * n))) ℂ :=
  (parityAMat hn δ x).submatrix (parityClockEquiv n).symm (parityClockEquiv n).symm

/-- Condition number and invertibility bound for `parityAMatFin` (Section 3, line 350):
`κ(A) ≤ 2 / (1 - δ^{1/n}) ≤ 2 + 2 n / log(1 / δ)`. -/
theorem parityAMatFin_invertible_and_cond {n : ℕ} (hn : 0 < n) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (x : BitString n) :
    IsUnit (parityAMatFin hn δ x).det ∧
      matrixConditionNumber (parityAMatFin hn δ x) ≤ 2 + 2 * (n : ℝ) / Real.log (1 / δ) := by
  let r : ℝ := δ ^ (1 / (n : ℝ))
  have hr0 : 0 < r := Real.rpow_pos_of_pos hδ0 _
  have hr1 : r < 1 := Real.rpow_lt_one hδ0.le hδ1 (by positivity)
  let e := parityClockEquiv n
  let eIso : EuclideanSpace ℂ (Fin (2 * (3 * n))) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Bool × Fin (3 * n)) :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e.symm
  have happly_sub (v : EuclideanSpace ℂ (Fin (2 * (3 * n)))) :
      eIso (applyMat (parityAMatFin hn δ x) v) =
        applyMat (parityAMat hn δ x) (eIso v) := by
    ext p
    simp only [eIso, LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply,
      Equiv.symm_symm, applyMat_ofLp, Matrix.mulVec, dotProduct, parityAMatFin,
      Matrix.submatrix_apply]
    rw [← Equiv.sum_comp e]
    refine sum_congr rfl fun q _ => by simp [e]
  have happly_A (u : EuclideanSpace ℂ (Bool × Fin (3 * n))) :
      applyMat (parityAMat hn δ x) u = u - (r : ℂ) • applyMat (parityBMat hn x) u := by
    ext p
    simp [parityAMat, applyMat_ofLp, Matrix.sub_mulVec, Matrix.smul_mulVec, r]
  have hnorm_upper (v : EuclideanSpace ℂ (Fin (2 * (3 * n)))) :
      ‖applyMat (parityAMatFin hn δ x) v‖ ≤ 2 * ‖v‖ := by
    rw [← eIso.norm_map (applyMat (parityAMatFin hn δ x) v), happly_sub, happly_A]
    have htri := norm_sub_le (eIso v) ((r : ℂ) • applyMat (parityBMat hn x) (eIso v))
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hr0.le, norm_applyMat_parityBMat,
      eIso.norm_map] at htri
    nlinarith [norm_nonneg v]
  have hnorm_lower (v : EuclideanSpace ℂ (Fin (2 * (3 * n)))) :
      (1 - r) * ‖v‖ ≤ ‖applyMat (parityAMatFin hn δ x) v‖ := by
    rw [← eIso.norm_map (applyMat (parityAMatFin hn δ x) v), happly_sub, happly_A]
    have htri := norm_sub_norm_le (eIso v) ((r : ℂ) • applyMat (parityBMat hn x) (eIso v))
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hr0.le, norm_applyMat_parityBMat,
      eIso.norm_map] at htri
    linarith
  have hnormA : ‖parityAMatFin hn δ x‖ ≤ 2 := l2_opNorm_le_of_mulVec (by norm_num) hnorm_upper
  obtain ⟨hdet, hnormInv⟩ := isUnit_det_and_l2_opNorm_inv_le (by linarith) hnorm_lower
  refine ⟨hdet, ?_⟩
  have hcond1 : matrixConditionNumber (parityAMatFin hn δ x) ≤ 2 * (1 - r)⁻¹ :=
    matrixConditionNumber_le hnormA hnormInv
  -- Elementary bound: `1 - δ^{1/n} = 1 - exp(-t) ≥ t / (1 + t)` where `t = log(1/δ) / n > 0`.
  have hlog_pos : 0 < Real.log (1 / δ) := Real.log_pos (one_lt_one_div hδ0 hδ1)
  let t : ℝ := Real.log (1 / δ) / n
  have ht_pos : 0 < t := div_pos hlog_pos (by exact_mod_cast hn)
  have hr_eq : r = Real.exp (-t) := by
    simp only [r, t]
    rw [Real.rpow_def_of_pos hδ0]
    congr 1
    rw [show Real.log (1 / δ) = -Real.log δ by rw [one_div, Real.log_inv]]
    ring
  have hexp_le : Real.exp (-t) ≤ 1 / (1 + t) := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by linarith) (by linarith [Real.add_one_le_exp t])
  have h1sub : t / (1 + t) ≤ 1 - r := by
    rw [hr_eq]
    have : 1 - 1 / (1 + t) = t / (1 + t) := by field_simp [show (1 + t) ≠ 0 by linarith]; ring
    linarith
  have hinv_le : (1 - r)⁻¹ ≤ 1 + 1 / t := by
    have h1 : (1 - r)⁻¹ ≤ (t / (1 + t))⁻¹ := inv_anti₀ (by positivity) h1sub
    have h2 : (t / (1 + t))⁻¹ = 1 + 1 / t := by
      field_simp [ht_pos.ne', show (1 + t) ≠ 0 by linarith]
      ring
    linarith
  have h2bound : 2 * (1 + 1 / t) = 2 + 2 * (n : ℝ) / Real.log (1 / δ) := by
    simp only [t]
    field_simp [hlog_pos.ne', show (n : ℝ) ≠ 0 by exact_mod_cast hn.ne']
  linarith

/-- Input-independent `3`-sparse position oracle for `parityAMatFin` (Section 3, line 349). -/
def parityPosOracle {n : ℕ} (hn : 0 < n) :
    Fin (2 * (3 * n)) → Fin 3 → Fin (2 * (3 * n)) := fun i ν =>
  let p := (parityClockEquiv n).symm i
  let step : Fin (3 * n) := ⟨1 % (3 * n), Nat.mod_lt _ (by omega)⟩
  let prev := finSubMod p.2 step
  match ν.val with
  | 0 => i
  | 1 => parityClockEquiv n (false, prev)
  | _ => parityClockEquiv n (true, prev)

/-- `parityAMatFin` is `3`-sparse with input-independent position oracle `parityPosOracle`. -/
theorem parityAMatFin_sparse {n : ℕ} (hn : 0 < n) (δ : ℝ) (x : BitString n) :
    IsSparse 3 (parityAMatFin hn δ x) ∧
      IsSparsePosOracle 3 (parityAMatFin hn δ x) (parityPosOracle hn) := by
  let e := parityClockEquiv n
  let step : Fin (3 * n) := ⟨1 % (3 * n), Nat.mod_lt _ (by omega)⟩
  have hpos : IsSparsePosOracle 3 (parityAMatFin hn δ x) (parityPosOracle hn) := by
    rw [isSparsePosOracle_iff]
    intro i j hij
    by_cases hdiag : i = j
    · exact ⟨⟨0, by norm_num⟩, by simp [parityPosOracle, hdiag]⟩
    · have hB : parityBMat hn x (e.symm i) (e.symm j) ≠ 0 := by
        intro h0
        apply hij
        have h0' : parityBMat hn x ((parityClockEquiv n).symm i)
            ((parityClockEquiv n).symm j) = 0 := h0
        simp [parityAMatFin, parityAMat, hdiag, h0']
      have hperm : parityBPerm hn x (e.symm j) = e.symm i := by
        by_contra hne
        exact hB (by simp [parityBMat, hne])
      have hclk : (e.symm j).2 = finSubMod (e.symm i).2 step := by
        have h2 := congrArg Prod.snd hperm
        simp only [parityBPerm, Equiv.coe_fn_mk] at h2
        rw [← h2, finSubMod_finAddMod]
      cases hk : (e.symm j).1
      · refine ⟨⟨1, by norm_num⟩, ?_⟩
        simp only [parityPosOracle]
        rw [← hclk, ← hk, Prod.mk.eta, Equiv.apply_symm_apply]
      · refine ⟨⟨2, by norm_num⟩, ?_⟩
        simp only [parityPosOracle]
        rw [← hclk, ← hk, Prod.mk.eta, Equiv.apply_symm_apply]
  refine ⟨isSparse_iff_card.mpr ⟨fun i => ?_, fun j => ?_⟩, hpos⟩
  · have hsub : (univ.filter fun j => parityAMatFin hn δ x i j ≠ 0) ⊆
        (univ : Finset (Fin 3)).image (parityPosOracle hn i) := fun j hj => by
      obtain ⟨ν, hν⟩ := isSparsePosOracle_iff.mp hpos i j (mem_filter.mp hj).2
      exact mem_image.mpr ⟨ν, mem_univ ν, hν⟩
    exact (card_le_card hsub).trans
      (Finset.card_image_le.trans (by simp only [card_univ, Fintype.card_fin, le_refl]))
  · let q := e.symm j
    let next := finAddMod q.2 step
    let S : Finset (Fin (2 * (3 * n))) := {j, e (false, next), e (true, next)}
    have hScard : S.card ≤ 3 := by
      simp only [S]
      exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
        ((Finset.card_insert_le _ _).trans (by simp only [card_singleton, Nat.reduceLeDiff])))
    refine (card_le_card fun i hi => ?_).trans hScard
    have hij : parityAMatFin hn δ x i j ≠ 0 := (mem_filter.mp hi).2
    by_cases hdiag : i = j
    · subst hdiag; simp [S]
    · have hB : parityBMat hn x (e.symm i) (e.symm j) ≠ 0 := by
        intro h0
        apply hij
        have h0' : parityBMat hn x ((parityClockEquiv n).symm i)
            ((parityClockEquiv n).symm j) = 0 := h0
        simp [parityAMatFin, parityAMat, hdiag, h0']
      have hperm : parityBPerm hn x (e.symm j) = e.symm i := by
        by_contra hne
        exact hB (by simp [parityBMat, hne])
      have hclk : (e.symm i).2 = next := by
        have h2 := congrArg Prod.snd hperm
        simpa [parityBPerm, next, q, step] using h2.symm
      cases hk : (e.symm i).1
      · have hi' : i = e (false, next) := by
          rw [← hclk, ← hk, Prod.mk.eta, Equiv.apply_symm_apply]
        simp [S, hi']
      · have hi' : i = e (true, next) := by
          rw [← hclk, ← hk, Prod.mk.eta, Equiv.apply_symm_apply]
        simp [S, hi']

/-- Every encoded entry of `parityAMatFin` depends on at most one bit of `x` (Sec. 3, l. 349). -/
theorem parityAMatFin_oneBitDependent {n b : ℕ} (hn : 0 < n) (δ : ℝ) (enc : ℂ → BitString b) :
    ∃ (idx : Fin (2 * (3 * n)) → Fin (2 * (3 * n)) → Fin n)
      (v₀ v₁ : Fin (2 * (3 * n)) → Fin (2 * (3 * n)) → BitString b),
      ∀ (x : BitString n) (i j : Fin (2 * (3 * n))),
        enc (parityAMatFin hn δ x i j) = if x (idx i j) then v₁ i j else v₀ i j := by
  let e := parityClockEquiv n
  let step : Fin (3 * n) := ⟨1 % (3 * n), Nat.mod_lt _ (by omega)⟩
  let r : ℂ := ((δ ^ (1 / (n : ℝ)) : ℝ) : ℂ)
  let idxOfClock (s : Fin (3 * n)) : Fin n :=
    if h1 : s.val < n then ⟨s.val, h1⟩
    else if h2 : s.val < 2 * n then ⟨0, hn⟩
    else ⟨3 * n - 1 - s.val, by omega⟩
  let activeBit (s : Fin (3 * n)) : Bool :=
    decide (s.val < n ∨ 2 * n ≤ s.val)
  let entryVal (i j : Fin (2 * (3 * n))) (bit : Bool) : ℂ :=
    let p := e.symm i
    let q := e.symm j
    let stepB := if activeBit q.2 then bit else false
    (if p = q then 1 else 0) -
      r * (if (q.1 ^^ stepB, finAddMod q.2 step) = p then 1 else 0)
  refine ⟨fun _ j => idxOfClock (e.symm j).2,
    fun i j => enc (entryVal i j false),
    fun i j => enc (entryVal i j true), fun x i j => ?_⟩
  have hbit : parityStepBit n x (e.symm j).2 =
      if activeBit (e.symm j).2 then x (idxOfClock (e.symm j).2) else false := by
    by_cases h1 : (e.symm j).2.val < n
    · have ha : activeBit (e.symm j).2 = true := by simp [activeBit, h1]
      simp [parityStepBit, idxOfClock, h1, ha]
    · by_cases h2 : (e.symm j).2.val < 2 * n
      · have ha : activeBit (e.symm j).2 = false := by
          simp only [activeBit, decide_eq_false_iff_not]; omega
        simp [parityStepBit, h1, h2, ha]
      · have ha : activeBit (e.symm j).2 = true := by
          simp only [activeBit, decide_eq_true_eq]; omega
        simp [parityStepBit, idxOfClock, h1, h2, ha]
  have hmat : parityAMatFin hn δ x i j = entryVal i j (x (idxOfClock (e.symm j).2)) := by
    simp only [parityAMatFin, Matrix.submatrix_apply, parityAMat, Matrix.sub_apply,
      Matrix.one_apply, Matrix.smul_apply, smul_eq_mul, parityBMat, Matrix.of_apply,
      parityBPerm, Equiv.coe_fn_mk, entryVal, r, step]
    change _ - _ *
      (if ((e.symm j).1 ^^ parityStepBit n x (e.symm j).2, _) = e.symm i then 1 else 0) = _
    rw [hbit]
  rw [hmat]
  cases x (idxOfClock (e.symm j).2) <;> rfl

/-! ### Exact solution state `|Ψ⟩` and clock probability `p = δ² / (1 + δ² + δ⁴)` -/

/-- Accumulated parity along the `3n`-step orbit of `parityBPerm` (Eq. `eq:inverse_parity`). -/
def parityOrbitBit (n : ℕ) (x : BitString n) (r : ℕ) : Bool :=
  if r ≤ n then
    Cslib.parityOn (univ.filter fun j : Fin n => j.val < r) x
  else if r ≤ 2 * n then
    parityFun n x
  else
    Cslib.parityOn (univ.filter fun j : Fin n => j.val < 3 * n - r) x

/-- One step of `parityBPerm` advances `parityOrbitBit` across `[0, 3n)`. -/
private theorem parityBPerm_orbit_step {n : ℕ} (hn : 0 < n) (x : BitString n)
    {r : ℕ} (hr : r < 3 * n) :
    parityBPerm hn x (parityOrbitBit n x r, ⟨r, hr⟩) =
      (parityOrbitBit n x (r + 1), ⟨(r + 1) % (3 * n), Nat.mod_lt _ (by omega)⟩) := by
  have hclk : finAddMod ⟨r, hr⟩ ⟨1 % (3 * n), Nat.mod_lt _ (by omega)⟩ =
      ⟨(r + 1) % (3 * n), Nat.mod_lt _ (by omega)⟩ := by
    ext
    rw [finAddMod_val]
    have h1 : 1 % (3 * n) = 1 := Nat.mod_eq_of_lt (by omega)
    simp only [h1]
  refine Prod.ext ?_ hclk
  simp only [parityBPerm, Equiv.coe_fn_mk, parityStepBit, parityOrbitBit]
  by_cases h1 : r < n
  · have hle1 : r ≤ n := h1.le
    have hle2 : r + 1 ≤ n := h1
    simp only [h1, hle1, hle2, ↓reduceDIte, ↓reduceIte]
    have hset : (univ.filter fun j : Fin n => j.val < r + 1) =
        insert ⟨r, h1⟩ (univ.filter fun j : Fin n => j.val < r) := by
      ext j; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]; omega
    rw [hset, Cslib.parityOn_insert (by simp), Bool.xor_comm]
  · by_cases h2 : r < 2 * n
    · have hle2 : r + 1 ≤ 2 * n := h2
      have hnotle : ¬r + 1 ≤ n := by omega
      simp only [h1, h2, hle2, hnotle, ↓reduceDIte, ↓reduceIte, Bool.xor_false]
      by_cases hrn : r = n
      · rw [hrn]
        simp only [le_refl, ↓reduceIte]
        have hset : (univ.filter fun j : Fin n => j.val < n) = univ := by
          ext j; simp
        rw [hset, parityFun_apply, Cslib.parity]
      · simp [show ¬r ≤ n by omega, show r ≤ 2 * n by omega]
    · have hnotle1 : ¬r ≤ n := by omega
      have hnotle2 : ¬r + 1 ≤ n := by omega
      have hnotle3 : ¬r + 1 ≤ 2 * n := by omega
      simp only [h1, h2, hnotle1, hnotle2, hnotle3, ↓reduceDIte, ↓reduceIte]
      have hidx : 3 * n - 1 - r < n := by omega
      by_cases hr2n : r = 2 * n
      · subst hr2n
        have hset : (univ : Finset (Fin n)) =
            insert ⟨n - 1, by omega⟩
              (univ.filter fun j : Fin n => j.val < 3 * n - (2 * n + 1)) := by
          ext j
          simp only [mem_univ, mem_insert, mem_filter, true_and, Fin.ext_iff, true_iff]
          omega
        simp only [show 2 * n ≤ 2 * n by omega, ↓reduceIte]
        have hlhs : parityFun n x =
            (x ⟨n - 1, by omega⟩ ^^
              Cslib.parityOn (univ.filter fun j : Fin n => j.val < 3 * n - (2 * n + 1)) x) := by
          conv_lhs =>
            rw [parityFun_apply, Cslib.parity, hset,
              Cslib.parityOn_insert (by simp only [mem_filter, mem_univ, true_and]; omega)]
        rw [hlhs]
        have hidx_eq : (⟨3 * n - 1 - 2 * n, hidx⟩ : Fin n) = ⟨n - 1, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hidx_eq]
        cases x ⟨n - 1, by omega⟩ <;> cases Cslib.parityOn _ x <;> rfl
      · have hnotle4 : ¬r ≤ 2 * n := by omega
        simp only [hnotle4, ↓reduceIte]
        have hset : (univ.filter fun j : Fin n => j.val < 3 * n - r) =
            insert ⟨3 * n - 1 - r, hidx⟩
              (univ.filter fun j : Fin n => j.val < 3 * n - (r + 1)) := by
          ext j; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]; omega
        rw [hset, Cslib.parityOn_insert (by simp only [mem_filter, mem_univ, true_and]; omega)]
        cases x ⟨3 * n - 1 - r, hidx⟩ <;> cases Cslib.parityOn _ x <;> rfl

/-- Exact normalized solution state `|Ψ⟩ = A⁻¹|0, 0⟩ / ‖A⁻¹|0, 0⟩‖` and clock acceptance
probability `p = δ² / (1 + δ² + δ⁴)` on `[n, 2n)` (Eqs. `eq:inverse_parity` and `3.5`). -/
theorem parityAMatFin_targetState_clock_probs {n : ℕ} (hn : 0 < n) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (x : BitString n) :
    let e := parityClockEquiv n
    let b_vec : EuclideanSpace ℂ (Fin (2 * (3 * n))) := ket (e (false, ⟨0, by omega⟩))
    let ψ : EuclideanSpace ℂ (Bool × Fin (3 * n)) :=
      LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e.symm (qlsTargetState (parityAMatFin hn δ x) b_vec)
    let S_c : Finset (Fin (3 * n)) := univ.filter fun c => n ≤ c.val ∧ c.val < 2 * n
    (∑ c ∈ S_c, ‖ψ.ofLp (parityFun n x, c)‖ ^ 2 = δ ^ 2 / (1 + δ ^ 2 + δ ^ 4)) ∧
    (∀ c ∈ S_c, ψ.ofLp (!parityFun n x, c) = 0) := by
  intro e b_vec ψ S_c
  let r : ℝ := δ ^ (1 / (n : ℝ))
  have hr0 : 0 < r := Real.rpow_pos_of_pos hδ0 _
  have hr1 : r < 1 := Real.rpow_lt_one hδ0.le hδ1 (by positivity)
  have hr_pow_n : r ^ n = δ := by
    simp only [r, ← Real.rpow_natCast, ← Real.rpow_mul hδ0.le]
    rw [one_div_mul_cancel (by exact_mod_cast hn.ne'), Real.rpow_one]
  -- Construct the exact unnormalized solution vector `v = ∑ c, r^c |orbitBit c, c⟩`.
  let v : EuclideanSpace ℂ (Bool × Fin (3 * n)) := WithLp.toLp 2 fun (k, c) =>
    if k = parityOrbitBit n x c.val then (r ^ c.val : ℂ) else 0
  have hAv : applyMat (parityAMat hn δ x) v =
      ((1 - δ ^ 3 : ℝ) : ℂ) • ket (false, ⟨0, by omega⟩) := by
    have hBv : applyMat (parityBMat hn x) v = WithLp.toLp 2 fun (k, c) =>
        if c.val = 0 then
          if k = false then (r ^ (3 * n - 1) : ℂ) else 0
        else if k = parityOrbitBit n x c.val then (r ^ (c.val - 1) : ℂ) else 0 := by
      rw [applyMat_parityBMat]
      ext ⟨k, c⟩
      rw [LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply, WithLp.ofLp_toLp]
      by_cases hc0 : c.val = 0
      · have hceq : c = ⟨0, by omega⟩ := Fin.ext hc0
        rw [hceq]
        have hstep := parityBPerm_orbit_step hn x (r := 3 * n - 1) (by omega)
        have h3n : 3 * n - 1 + 1 = 3 * n := by omega
        have hbit3n : parityOrbitBit n x (3 * n) = false := by
          simp [parityOrbitBit, show ¬3 * n ≤ n by omega, show ¬3 * n ≤ 2 * n by omega,
            Cslib.parityOn_empty]
        have hmod3n : (⟨(3 * n - 1 + 1) % (3 * n), Nat.mod_lt _ (by omega)⟩ : Fin (3 * n)) =
            ⟨0, by omega⟩ := Fin.ext (by simp only [h3n, Nat.mod_self])
        rw [hmod3n] at hstep
        rw [h3n, hbit3n] at hstep
        simp only [↓reduceIte]
        by_cases hk : k = false
        · subst hk
          have hsym := (Equiv.symm_apply_eq (parityBPerm hn x)).mpr hstep.symm
          rw [hsym]
          simp
        · have hkt : k = true := Bool.eq_true_of_not_eq_false hk
          subst hkt
          have hne : (parityBPerm hn x).symm (true, ⟨0, by omega⟩) ≠
              (parityOrbitBit n x (3 * n - 1), ⟨3 * n - 1, by omega⟩) := by
            intro h
            have := (Equiv.symm_apply_eq (parityBPerm hn x)).mp h
            rw [hstep] at this
            exact Bool.noConfusion (congrArg Prod.fst this)
          have hclk : ((parityBPerm hn x).symm (true, ⟨0, by omega⟩)).2 =
              ⟨3 * n - 1, by omega⟩ := by
            simp only [parityBPerm, Equiv.coe_fn_symm_mk]
            ext
            rw [finSubMod_val]
            have h1 : 1 % (3 * n) = 1 := Nat.mod_eq_of_lt (by omega)
            simp only [h1, zero_add, Nat.mod_eq_of_lt (show 3 * n - 1 < 3 * n by omega)]
          have hne_bit : ((parityBPerm hn x).symm (true, ⟨0, by omega⟩)).1 ≠
              parityOrbitBit n x (3 * n - 1) := by
            intro hb
            exact hne (Prod.ext hb hclk)
          simp only [hclk, hne_bit, Bool.true_eq_false, ↓reduceIte]
      · simp only [hc0, ↓reduceIte]
        have hprev : c.val - 1 < 3 * n := by omega
        have hstep := parityBPerm_orbit_step hn x (r := c.val - 1) hprev
        have hsucc : c.val - 1 + 1 = c.val := by omega
        have hmod : (⟨(c.val - 1 + 1) % (3 * n), Nat.mod_lt _ (by omega)⟩ : Fin (3 * n)) = c :=
          Fin.ext (by simp only [hsucc, Nat.mod_eq_of_lt c.isLt])
        rw [hmod] at hstep
        rw [hsucc] at hstep
        by_cases hk : k = parityOrbitBit n x c.val
        · subst hk
          have hsym := (Equiv.symm_apply_eq (parityBPerm hn x)).mpr hstep.symm
          rw [hsym]
          simp
        · have hclk : ((parityBPerm hn x).symm (k, c)).2 = ⟨c.val - 1, hprev⟩ := by
            simp only [parityBPerm, Equiv.coe_fn_symm_mk]
            ext
            rw [finSubMod_val]
            have h1 : 1 % (3 * n) = 1 := Nat.mod_eq_of_lt (by omega)
            simp only [h1, show c.val + (3 * n - 1) = (c.val - 1) + 3 * n by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt hprev]
          have hne_bit : ((parityBPerm hn x).symm (k, c)).1 ≠ parityOrbitBit n x (c.val - 1) := by
            intro hb
            have hpair : (parityBPerm hn x).symm (k, c) =
                (parityOrbitBit n x (c.val - 1), ⟨c.val - 1, hprev⟩) := Prod.ext hb hclk
            have := (Equiv.symm_apply_eq (parityBPerm hn x)).mp hpair
            rw [hstep] at this
            exact hk (congrArg Prod.fst this)
          simp only [hk, ↓reduceIte, hclk, hne_bit]
    have hA_eq : applyMat (parityAMat hn δ x) v = v - (r : ℂ) • applyMat (parityBMat hn x) v := by
      ext p
      simp [parityAMat, applyMat_ofLp, Matrix.sub_mulVec, Matrix.smul_mulVec, r]
    rw [hA_eq, hBv]
    ext ⟨k, c⟩
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, ket_apply, v]
    by_cases hc0 : c.val = 0
    · have hceq : c = ⟨0, by omega⟩ := Fin.ext hc0
      rw [hceq]
      have hbit0 : parityOrbitBit n x 0 = false := by
        simp [parityOrbitBit, Cslib.parityOn_empty]
      have hr3n : (r : ℂ) * (r : ℂ) ^ (3 * n - 1) = (δ ^ 3 : ℝ) := by
        have hreal : r * r ^ (3 * n - 1) = δ ^ 3 := by
          rw [← pow_succ', show 3 * n - 1 + 1 = 3 * n by omega, mul_comm 3 n, pow_mul, hr_pow_n]
        exact_mod_cast hreal
      cases k <;> simp [hbit0, hr3n]
    · have hne0 : (k, c) ≠ (false, ⟨0, by omega⟩) := fun h =>
        hc0 (congrArg Fin.val (Prod.mk.inj h).2)
      simp only [hc0, ↓reduceIte, hne0, mul_zero]
      by_cases hk : k = parityOrbitBit n x c.val
      · simp only [hk, ↓reduceIte]
        have hpow : (r : ℂ) * (r : ℂ) ^ (c.val - 1) = (r : ℂ) ^ c.val := by
          rw [← pow_succ', show c.val - 1 + 1 = c.val by omega]
        rw [hpow, sub_self]
      · simp [hk]
  -- Transfer `hAv` across `e` to identify `qlsTargetState`.
  let eIso : EuclideanSpace ℂ (Fin (2 * (3 * n))) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Bool × Fin (3 * n)) :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e.symm
  have h1sub_pos : 0 < 1 - δ ^ 3 := by nlinarith [pow_lt_one₀ hδ0.le hδ1 (by norm_num : 3 ≠ 0)]
  have hdet := (parityAMatFin_invertible_and_cond hn hδ0 hδ1 x).1
  have hsol : applyMat (parityAMatFin hn δ x) (eIso.symm ((((1 - δ ^ 3 : ℝ)⁻¹ : ℝ) : ℂ) • v)) =
      b_vec := by
    apply eIso.injective
    have hsub : eIso (applyMat (parityAMatFin hn δ x)
        (eIso.symm ((((1 - δ ^ 3 : ℝ)⁻¹ : ℝ) : ℂ) • v))) =
        applyMat (parityAMat hn δ x) ((((1 - δ ^ 3 : ℝ)⁻¹ : ℝ) : ℂ) • v) := by
      ext p
      simp only [eIso, LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply,
        Equiv.symm_symm, applyMat_ofLp, Matrix.mulVec, dotProduct, parityAMatFin,
        Matrix.submatrix_apply]
      rw [← Equiv.sum_comp e]
      refine sum_congr rfl fun q _ => ?_
      simp [e]
    have hsmul : applyMat (parityAMat hn δ x) ((((1 - δ ^ 3 : ℝ)⁻¹ : ℝ) : ℂ) • v) =
        (((1 - δ ^ 3 : ℝ)⁻¹ : ℝ) : ℂ) • applyMat (parityAMat hn δ x) v := by
      ext p
      simp [applyMat_ofLp, Matrix.mulVec_smul]
    rw [hsub, hsmul, hAv, smul_smul]
    have hcancel : (((1 - δ ^ 3 : ℝ)⁻¹ : ℝ) : ℂ) * ((1 - δ ^ 3 : ℝ) : ℂ) = 1 := by
      exact_mod_cast inv_mul_cancel₀ h1sub_pos.ne'
    rw [hcancel, one_smul]
    ext p
    simp only [eIso, LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply,
      Equiv.symm_symm, b_vec, ket_apply]
    simp
  have hψ_eq : ψ = (((‖v‖⁻¹ : ℝ) : ℂ)) • v := by
    change eIso (qlsTargetState (parityAMatFin hn δ x) b_vec) = _
    rw [qlsTargetState_eq_of_applyMat hdet hsol, map_smul, LinearIsometryEquiv.apply_symm_apply,
      LinearIsometryEquiv.norm_map, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr h1sub_pos.le), smul_smul]
    congr 1
    have hv_pos : 0 < ‖v‖ := by
      refine norm_pos_iff.mpr fun hv0 => ?_
      have h0 := congrFun (congrArg WithLp.ofLp hv0) (false, ⟨0, by omega⟩)
      simp [v, parityOrbitBit, Cslib.parityOn_empty] at h0
    have hreal : ((1 - δ ^ 3)⁻¹ * ‖v‖)⁻¹ * (1 - δ ^ 3)⁻¹ = ‖v‖⁻¹ := by
      field_simp [h1sub_pos.ne', hv_pos.ne']
    exact_mod_cast hreal
  -- Compute `‖v‖² = (1 + δ² + δ⁴) · S_n` and `∑_{c ∈ S_c} ‖v(parity, c)‖² = δ² · S_n`.
  let Sn : ℝ := ∑ t : Fin n, r ^ (2 * t.val)
  have hSn_pos : 0 < Sn :=
    Finset.sum_pos (fun t _ => pow_pos hr0 _) ⟨⟨0, hn⟩, mem_univ _⟩
  have hv_sq : ‖v‖ ^ 2 = (1 + δ ^ 2 + δ ^ 4) * Sn := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, sum_comm]
    have hcol (c : Fin (3 * n)) : ∑ k : Bool, ‖v.ofLp (k, c)‖ ^ 2 = r ^ (2 * c.val) := by
      rw [Fintype.sum_bool]
      have hpow : ‖((r : ℂ) ^ c.val)‖ ^ 2 = r ^ (2 * c.val) := by
        rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hr0.le, ← pow_mul, mul_comm]
      cases h : parityOrbitBit n x c.val <;>
        simp only [v, h, ↓reduceIte, Bool.true_eq_false, Bool.false_eq_true, norm_zero,
          zero_pow two_ne_zero, zero_add, add_zero, hpow]
    simp_rw [hcol]
    rw [Fin.sum_univ_eq_sum_range (fun j => r ^ (2 * j))]
    have hsplit : ∑ j ∈ range (3 * n), r ^ (2 * j) =
        (∑ j ∈ range n, r ^ (2 * j)) +
        (∑ j ∈ range n, r ^ (2 * (j + n))) +
        (∑ j ∈ range n, r ^ (2 * (j + 2 * n))) := by
      rw [show 3 * n = 2 * n + n by omega, sum_range_add, show 2 * n = n + n by omega,
        sum_range_add]
      congr 1
      · congr 1; refine sum_congr rfl fun j _ => by ring_nf
      · refine sum_congr rfl fun j _ => by ring_nf
    rw [hsplit]
    have hS0 : ∑ j ∈ range n, r ^ (2 * j) = Sn :=
      (Fin.sum_univ_eq_sum_range (fun j => r ^ (2 * j)) n).symm
    have hS1 : ∑ j ∈ range n, r ^ (2 * (j + n)) = δ ^ 2 * Sn := by
      rw [← hS0, mul_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [show 2 * (j + n) = 2 * n + 2 * j by omega, pow_add, mul_comm 2 n, pow_mul, hr_pow_n]
    have hS2 : ∑ j ∈ range n, r ^ (2 * (j + 2 * n)) = δ ^ 4 * Sn := by
      rw [← hS0, mul_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [show 2 * (j + 2 * n) = 4 * n + 2 * j by omega, pow_add, mul_comm 4 n, pow_mul, hr_pow_n]
    rw [hS0, hS1, hS2]
    ring
  have hmid_sq : ∑ c ∈ S_c, ‖v.ofLp (parityFun n x, c)‖ ^ 2 = δ ^ 2 * Sn := by
    have hterm (c : Fin (3 * n)) (hc : c ∈ S_c) :
        ‖v.ofLp (parityFun n x, c)‖ ^ 2 = r ^ (2 * c.val) := by
      obtain ⟨hge, hlt⟩ := (mem_filter.mp hc).2
      have hbit : parityOrbitBit n x c.val = parityFun n x := by
        by_cases hcn : c.val = n
        · have hset : (univ.filter fun j : Fin n => j.val < n) = univ := by ext j; simp
          simp only [parityOrbitBit, hcn, le_refl, ↓reduceIte, hset]
          rw [parityFun_apply, Cslib.parity]
        · simp [parityOrbitBit, show ¬c.val ≤ n by omega, show c.val ≤ 2 * n by omega]
      simp only [v, hbit, ↓reduceIte, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr0.le,
        ← pow_mul, mul_comm]
    rw [sum_congr rfl hterm]
    have hbij : ∑ c ∈ S_c, r ^ (2 * c.val) = ∑ t : Fin n, r ^ (2 * (t.val + n)) := by
      symm
      refine Finset.sum_bij (fun (t : Fin n) _ => (⟨t.val + n, by omega⟩ : Fin (3 * n)))
        (fun t _ => mem_filter.mpr ⟨mem_univ _, by dsimp; omega, by dsimp; omega⟩)
        (fun t₁ _ t₂ _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
        (fun c hc => ⟨⟨c.val - n, by have := (mem_filter.mp hc).2; omega⟩, mem_univ _,
          Fin.ext (by have := (mem_filter.mp hc).2; dsimp; omega)⟩)
        (fun _ _ => rfl)
    rw [hbij, mul_sum]
    refine sum_congr rfl fun t _ => ?_
    rw [show 2 * (t.val + n) = 2 * n + 2 * t.val by omega, pow_add, mul_comm 2 n, pow_mul, hr_pow_n]
  rw [hψ_eq]
  refine ⟨?_, fun c hc => ?_⟩
  · have hscale : ∑ c ∈ S_c, ‖((((‖v‖⁻¹ : ℝ) : ℂ) • v).ofLp (parityFun n x, c))‖ ^ 2 =
        (‖v‖ ^ 2)⁻¹ * ∑ c ∈ S_c, ‖v.ofLp (parityFun n x, c)‖ ^ 2 := by
      rw [mul_sum]
      refine sum_congr rfl fun c _ => ?_
      rw [PiLp.smul_apply, smul_eq_mul, norm_mul, mul_pow, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg v)), inv_pow]
    rw [hscale, hv_sq, hmid_sq]
    field_simp [hSn_pos.ne', show (1 + δ ^ 2 + δ ^ 4) ≠ 0 by positivity]
  · obtain ⟨hge, hlt⟩ := (mem_filter.mp hc).2
    have hbit : parityOrbitBit n x c.val = parityFun n x := by
      by_cases hcn : c.val = n
      · have hset : (univ.filter fun j : Fin n => j.val < n) = univ := by ext j; simp
        simp only [parityOrbitBit, hcn, le_refl, ↓reduceIte, hset]
        rw [parityFun_apply, Cslib.parity]
      · simp [parityOrbitBit, show ¬c.val ≤ n by omega, show c.val ≤ 2 * n by omega]
    simp [v, hbit]

/-! ### Formalization Note witness for Section 3 Eq. `3.13` -/

/-- Compiling witness for Section 3 Eq. `3.13` (lines 336–346): at `ε = 1 / 10` (satisfying
`0 < ε < 1 / 6`) and `δ = 6 * ε`, the paper's loose triangle-inequality lower bound
`p / 2 - 3 √p ε + ε² / 2` is strictly negative, whereas the orthogonal-decomposition margin
`(p - 2 ε²) / 4` is strictly positive. -/
theorem section3_triangle_bound_neg_at_one_tenth :
    let ε : ℝ := 1 / 10
    let δ : ℝ := 6 * ε
    let p : ℝ := δ ^ 2 / (1 + δ ^ 2 + δ ^ 4)
    p / 2 - 3 * Real.sqrt p * ε + ε ^ 2 / 2 < 0 ∧ 0 < (p - 2 * ε ^ 2) / 4 := by
  intro ε δ p
  have hp_val : p = 900 / 3724 := by norm_num [p, δ, ε]
  have hsqrt_gt : (49 / 100 : ℝ) < Real.sqrt p := by
    rw [Real.lt_sqrt (by norm_num), hp_val]
    norm_num
  constructor
  · rw [hp_val]; nlinarith
  · rw [hp_val]; norm_num [ε]

/-- The 3-element entry alphabet `{0, 1, -δ^{1/n}}` of `parityAMatFin`. -/
noncomputable def parityEntries (n : ℕ) (δ : ℝ) : Finset ℂ :=
  {0, 1, -((δ ^ (1 / (n : ℝ)) : ℝ) : ℂ)}

/-- `parityEntries n δ` has cardinality at most `3`. -/
theorem card_parityEntries_le (n : ℕ) (δ : ℝ) : (parityEntries n δ).card ≤ 3 :=
  (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
    ((Finset.card_insert_le _ _).trans (by simp)))

/-- Every entry of `parityAMatFin hn δ x` belongs to `parityEntries n δ`. -/
theorem parityAMatFin_entry_mem {n : ℕ} (hn : 0 < n) (δ : ℝ) (x : BitString n)
    (i j : Fin (2 * (3 * n))) :
    parityAMatFin hn δ x i j ∈ parityEntries n δ := by
  let e := parityClockEquiv n
  simp only [parityAMatFin, Matrix.submatrix_apply, parityAMat, Matrix.sub_apply,
    Matrix.one_apply, Matrix.smul_apply, smul_eq_mul, parityBMat, Matrix.of_apply]
  change ((if e.symm i = e.symm j then (1 : ℂ) else 0) -
    ((δ ^ (1 / (n : ℝ)) : ℝ) : ℂ) * (if parityBPerm hn x (e.symm j) = e.symm i then 1 else 0)) ∈
    parityEntries n δ
  by_cases h1 : e.symm i = e.symm j
  · have hneq : parityBPerm hn x (e.symm j) ≠ e.symm j := by
      intro hfix
      have hclk := congrArg (fun p => p.2.val) hfix
      simp only [parityBPerm, Equiv.coe_fn_mk, finAddMod_val] at hclk
      have h1mod : 1 % (3 * n) = 1 := Nat.mod_eq_of_lt (by omega)
      simp only [h1mod] at hclk
      have hlt := (e.symm j).2.isLt
      by_cases htop : (e.symm j).2.val + 1 < 3 * n
      · rw [Nat.mod_eq_of_lt htop] at hclk; omega
      · have heq : (e.symm j).2.val + 1 = 3 * n := by omega
        rw [heq, Nat.mod_self] at hclk; omega
    simp [parityEntries, h1, hneq]
  · by_cases h2 : parityBPerm hn x (e.symm j) = e.symm i <;> simp [parityEntries, h1, h2]

/-! ### Theorem 1 (`lem:qls_unbounded`): `Ω(κ log(1 / ε))` lower bound -/

/-- **Theorem 1 (`lem:qls_unbounded`)**, fixed-dimension reduction form: for any `n ≥ 1`,
`0 < ε < 1 / 6`, `δ = 3 * ε`, representable entry set `ValSet` containing `parityEntries n δ`,
and any `SparseMatrixAlg` solving `SolvesQLS ValSet` at sparsity `3`, condition number
`κ ≥ 2 + 2 n / log(1 / (3ε))`, and error `ε` on the initial state `|0⟩|1⟩_c`, the algorithm
makes at least `⌈n / 2⌉` queries. -/
theorem qls_precision_reduction {n b : ℕ} {W : Type} [Fintype W] (hn : 0 < n)
    {ε κ : ℝ} (hε0 : 0 < ε) (hε6 : ε < 1 / 6)
    (hκ : 2 + 2 * (n : ℝ) / Real.log (1 / (3 * ε)) ≤ κ)
    (ValSet : Set ℂ) (hVal : (parityEntries n (3 * ε) : Set ℂ) ⊆ ValSet)
    (enc : ℂ → BitString b) (alg : SparseMatrixAlg (2 * (3 * n)) 3 b W)
    (hsolve : SolvesQLS ValSet alg enc κ (ket (parityClockEquiv n (false, ⟨0, by omega⟩))) ε) :
    (n + 1) / 2 ≤ alg.queries := by
  let δ : ℝ := 3 * ε
  have hδ0 : 0 < δ := by positivity
  have hδ_half : δ < 1 / 2 := by linarith
  have hδ1 : δ < 1 := by linarith
  let p : ℝ := δ ^ 2 / (1 + δ ^ 2 + δ ^ 4)
  have hgap : 2 * ε ^ 2 < p := by
    have hδ2 : δ ^ 2 < 1 / 4 := by nlinarith
    have hδ4 : δ ^ 4 < 1 / 16 := by
      have : δ ^ 4 = (δ ^ 2) ^ 2 := by ring
      rw [this]; nlinarith [sq_nonneg δ]
    have hdenom_lt : 1 + δ ^ 2 + δ ^ 4 < 2 := by linarith
    have hdenom_pos : 0 < 1 + δ ^ 2 + δ ^ 4 := by positivity
    rw [show p = δ ^ 2 / (1 + δ ^ 2 + δ ^ 4) by rfl, lt_div_iff₀ hdenom_pos]
    nlinarith [sq_nonneg ε]
  have hbias_pos : 0 < (p - 2 * ε ^ 2) / 4 := by linarith
  obtain ⟨idx, v₀, v₁, hdep⟩ := parityAMatFin_oneBitDependent hn δ enc
  obtain ⟨U, hsim⟩ := sim_sparseMatrixAlg_of_oneBitDependent hn (parityPosOracle hn) enc
    (fun x => parityAMatFin hn δ x) idx v₀ v₁ hdep alg
  let e := parityClockEquiv n
  let S_c : Finset (Fin (3 * n)) := univ.filter fun c => n ≤ c.val ∧ c.val < 2 * n
  have hsolves_parity :
      QuantumQuerySolvesWithBias (fun _ => True) (parityFun n) alg.queries
        ((p - 2 * ε ^ 2) / 4) := by
    refine quantumQuerySolvesWithBias_of_clockPostProcess hn e S_c hbias_pos
      (embedSparseState hn) (embedSparseState_apply hn) U alg.norm_init
      (fun x => runSparseAlg alg (parityPosOracle hn) enc (parityAMatFin hn δ x))
      (fun x => hsim x)
      (fun x => norm_runSparseAlg alg (parityPosOracle hn) enc (parityAMatFin hn δ x))
      (fun x _ hf => ?_) (fun x _ hf => ?_)
    all_goals
      have hcond := parityAMatFin_invertible_and_cond hn hδ0 hδ1 x
      have hsp := parityAMatFin_sparse hn δ x
      obtain ⟨w, hw, happrox⟩ := solvesQLSInstance_iff.mp
        (solvesQLS_iff.mp hsolve (parityAMatFin hn δ x) (parityPosOracle hn)
          hcond.1 hsp.1 hsp.2 (fun i j => hVal (parityAMatFin_entry_mem hn δ x i j))
          (hcond.2.trans hκ))
      have hprobs := parityAMatFin_targetState_clock_probs hn hδ0 hδ1 x
      let eIso : EuclideanSpace ℂ (Fin (2 * (3 * n)) × SparseAux (2 * (3 * n)) 3 b W) ≃ₗᵢ[ℂ]
          EuclideanSpace ℂ ((Bool × Fin (3 * n)) × SparseAux (2 * (3 * n)) 3 b W) :=
        LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Equiv.prodCongr e.symm (Equiv.refl _))
      let φ : EuclideanSpace ℂ ((Bool × Fin (3 * n)) × SparseAux (2 * (3 * n)) 3 b W) :=
        eIso (runSparseAlg alg (parityPosOracle hn) enc (parityAMatFin hn δ x))
      let ψ : EuclideanSpace ℂ (Bool × Fin (3 * n)) :=
        LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e.symm
          (qlsTargetState (parityAMatFin hn δ x) (ket (e (false, ⟨0, by omega⟩))))
      have hφ_approx : ‖φ - tensorVec ψ w‖ ≤ ε := by
        have htens : eIso (tensorVec (qlsTargetState (parityAMatFin hn δ x)
            (ket (e (false, ⟨0, by omega⟩)))) w) = tensorVec ψ w := by
          ext ⟨⟨k, c⟩, a⟩
          simp [eIso, ψ, tensorVec_ofLp, Equiv.piCongrLeft'_apply]
        rw [← htens, ← map_sub, eIso.norm_map]
        exact happrox
      have hbound := clockPostProcess_bias_of_approx S_c hw hφ_approx (parityFun n x)
        hprobs.1 hprobs.2 hgap
      have hφ_coord (k : Bool) (c : Fin (3 * n)) (a : SparseAux (2 * (3 * n)) 3 b W) :
          φ.ofLp ((k, c), a) =
            (runSparseAlg alg (parityPosOracle hn) enc (parityAMatFin hn δ x)).ofLp
              (e (k, c), a) := by
        simp [φ, eIso, Equiv.piCongrLeft'_apply]
      simp_rw [← hφ_coord]
      first | exact hbound.1 hf | exact hbound.2 hf
  have hlb := ceil_half_signDegree_le_of_quantumQuerySolvesWithBias hsolves_parity
  rwa [signDegree_parity] at hlb

/-- **Theorem 1 (`lem:qls_unbounded`, Lower bound of QLS with target error)**:
For every condition number `κ ≥ 5` and target error `0 < ε < 1 / 6`, there exist a dimension `N`,
unit state `|b⟩ ∈ ℂ^N`, and a 3-element entry alphabet `S_entries` such that EVERY `3`-sparse
QLS solver (for any representable entry domain `ValSet ⊇ S_entries`, any binary entry encoding
`enc : ℂ → BitString b`, and arbitrary finite workspace `W`) solving Problem 1 (`prob:QLS`) to
error `ε` for condition number `≤ κ` requires at least `(1 / 40) · κ · log(1 / ε)` queries
(`Ω(κ log(1 / ε))`). -/
theorem qls_precision_lower_bound {κ ε : ℝ} (hκ : 5 ≤ κ) (hε0 : 0 < ε) (hε6 : ε < 1 / 6) :
    ∃ (N : ℕ) (b_vec : EuclideanSpace ℂ (Fin N)) (S_entries : Finset ℂ),
      0 < N ∧ ‖b_vec‖ = 1 ∧ S_entries.card ≤ 3 ∧
      ∀ {b : ℕ} {W : Type} [Fintype W] (ValSet : Set ℂ) (enc : ℂ → BitString b)
        (alg : SparseMatrixAlg N 3 b W),
        (S_entries : Set ℂ) ⊆ ValSet →
        SolvesQLS ValSet alg enc κ b_vec ε →
        (1 / 40 : ℝ) * κ * Real.log (1 / ε) ≤ alg.queries := by
  have hlog3_gt : Real.log 2 < Real.log (1 / (3 * ε)) := by
    refine Real.log_lt_log (by norm_num) ?_
    rw [lt_div_iff₀ (by positivity)]
    linarith
  have hlog_ratio : Real.log (1 / ε) / 3 < Real.log (1 / (3 * ε)) := by
    have hpow : (1 / ε) < (1 / (3 * ε)) ^ 3 := by
      have h1 : 27 * ε ^ 2 < 1 := by nlinarith
      rw [div_pow, one_pow, lt_div_iff₀ (by positivity)]
      have : (1 / ε) * (3 * ε) ^ 3 = 27 * ε ^ 2 := by field_simp [hε0.ne']; ring
      linarith
    have hlog := Real.log_lt_log (by positivity) hpow
    rw [Real.log_pow] at hlog
    push_cast at hlog
    linarith
  let y : ℝ := (κ - 2) * Real.log (1 / (3 * ε)) / 2
  have hlog2_gt : (2 / 3 : ℝ) < Real.log 2 := by
    have he := Real.exp_one_lt_d9
    have hexp2 : Real.exp 2 < 8 := by
      have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      rw [h2]; nlinarith [Real.exp_pos 1]
    have hpow : (Real.exp (2 / 3)) ^ 3 = Real.exp 2 := by
      rw [← Real.exp_nat_mul]; norm_num
    have hexp_lt : Real.exp (2 / 3) < 2 := by
      by_contra hge
      have hle : (2 : ℝ) ≤ Real.exp (2 / 3) := not_lt.mp hge
      have h3 : (2 : ℝ) ^ 3 ≤ (Real.exp (2 / 3)) ^ 3 := pow_le_pow_left₀ (by norm_num) hle 3
      rw [hpow] at h3
      norm_num at h3
      linarith
    have := Real.log_lt_log (Real.exp_pos _) hexp_lt
    rwa [Real.log_exp] at this
  have hy_ge1 : 1 ≤ y := by
    simp only [y]
    nlinarith
  let n : ℕ := ⌊y⌋₊
  have hn : 0 < n := Nat.floor_pos.mpr hy_ge1
  have hn_le : (n : ℝ) ≤ y := Nat.floor_le (by linarith)
  have hn_ge : y / 2 ≤ (n : ℝ) := by
    have hlt : y < (n : ℝ) + 1 := Nat.lt_floor_add_one y
    have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  refine ⟨2 * (3 * n), ket (parityClockEquiv n (false, ⟨0, by omega⟩)), parityEntries n (3 * ε),
    by omega, norm_ket _, card_parityEntries_le n (3 * ε), fun ValSet enc alg hVal hsolve => ?_⟩
  have hlog3_pos : 0 < Real.log (1 / (3 * ε)) := lt_trans (by linarith) hlog3_gt
  have hκ_cond : 2 + 2 * (n : ℝ) / Real.log (1 / (3 * ε)) ≤ κ := by
    have h1 : 2 * (n : ℝ) ≤ (κ - 2) * Real.log (1 / (3 * ε)) := by
      have := hn_le; simp only [y] at this; linarith
    have h2 : 2 * (n : ℝ) / Real.log (1 / (3 * ε)) ≤ κ - 2 :=
      (div_le_iff₀ hlog3_pos).mpr h1
    linarith
  have hlb_nat : (n + 1) / 2 ≤ alg.queries :=
    qls_precision_reduction hn hε0 hε6 hκ_cond ValSet hVal enc alg hsolve
  have hlb_real : (n : ℝ) / 2 ≤ (alg.queries : ℝ) := by
    have h2 : n ≤ 2 * alg.queries := by omega
    have h2r : (n : ℝ) ≤ 2 * (alg.queries : ℝ) := by exact_mod_cast h2
    linarith
  have hlog_pos : 0 < Real.log (1 / ε) := Real.log_pos (by rw [one_lt_div hε0]; linarith)
  have hκ_sub : (3 / 5 : ℝ) * κ ≤ κ - 2 := by linarith
  have hchain : (1 / 40 : ℝ) * κ * Real.log (1 / ε) ≤ y / 4 := by
    simp only [y]
    nlinarith
  linarith

end Papers.arxiv_2601_16697
