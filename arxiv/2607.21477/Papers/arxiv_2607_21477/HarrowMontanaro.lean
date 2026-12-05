module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacob Beckey, Fernando Granha Jeronimo, Pei
   Wu, "An Optimal Analysis of the Product Test", arXiv:2607.21477,
   https://arxiv.org/abs/2607.21477. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Papers.arxiv_2607_21477.Consequences

import CslibFrontier.Foundations.Quantum.DensityMatrix.TraceDistanceDataProcessing
import CslibFrontier.Foundations.Quantum.POVM.Density
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Improved Parameters in the Harrow–Montanaro Collapse

Formalization of the operator-level and mixed-state analysis of Section 7 (`sec:qma-collapse`) of
*An Optimal Analysis of the Product Test* (`arXiv:2607.21477`): global product-test rejection
bounds (`eq:hm-rejection-exact`, `eq:hm-rejection-linear`), pure-state continuity, separability
of `Π_H`, `Π_{Prod, k}`, and the Harrow–Montanaro accepting operator `M_HM`, completeness and
soundness over arbitrary mixed two-Merlin strategies `ρ₁ ⊗ ρ₂` (`prop:hm-improved-parameter`),
and the collapse-constant and exact-curve remarks.

## Main definitions

* `Papers.arxiv_2607_21477.IsSeparableOp`: finite sum of tensor products `A_j ⊗ₖ B_j` of
  positive semidefinite operators (`T ∈ SEP`).
* `Papers.arxiv_2607_21477.hmAcceptOperator`: the Harrow–Montanaro two-Merlin accepting
  operator `M_HM = (1 / 2) Π_{Prod, k} + (1 / 4) (M ⊗ I) + (1 / 4) (I ⊗ M)`.
* `Papers.arxiv_2607_21477.exactRejectionCurve`: `R(ε) = (1 - s(1 - ε)) / 2` (Remark 7.2).

## Main results

* `Papers.arxiv_2607_21477.productTest_reject_ge_exact`,
  `Papers.arxiv_2607_21477.productTest_reject_ge_linear`: exact and optimal linear rejection
  bounds (`eq:hm-rejection-exact`, `eq:hm-rejection-linear`).
* `Papers.arxiv_2607_21477.abs_re_trace_pureState_sub_le_sqrt`: pure-state continuity estimate
  for any POVM effect `0 ≤ M ≤ I`.
* `Papers.arxiv_2607_21477.isSeparableOp_symProjMatrix`,
  `Papers.arxiv_2607_21477.isSeparableOp_productTestProjMatrix`,
  `Papers.arxiv_2607_21477.isSeparableOp_hmAcceptOperator`: separability across the two Merlins.
* `Papers.arxiv_2607_21477.hm_completeness_pure`,
  `Papers.arxiv_2607_21477.hm_soundness_mixed`: `c* = (1 + c) / 2` and
  `σ* = 1 - (1 - σ)² / 4` over all mixed two-Merlin strategies (`prop:hm-improved-parameter`).
* `Papers.arxiv_2607_21477.hm_soundness_inv_q`,
  `Papers.arxiv_2607_21477.hm_soundness_nonperfect_completeness`,
  `Papers.arxiv_2607_21477.hm_soundness_exact_curve_mixed`: Remarks 7.1 and 7.2.
-/

public section

namespace Papers.arxiv_2607_21477

open Finset Matrix Cslib.Quantum
open scoped ComplexOrder

/-! ### Global product-test rejection bounds (`eq:hm-rejection-exact`, `eq:hm-rejection-linear`) -/

/-- **Exact global rejection bound** (`eq:hm-rejection-exact`): if a `k`-partite unit state
(`k ≥ 1`) has `Overlap_k(|ψ⟩) ≤ 1 - ε`, then `1 - PT_k(|ψ⟩) ≥ (1 - s(1 - ε)) / 2`. -/
theorem productTest_reject_ge_exact {k : ℕ} (hk : 1 ≤ k) {ι : Fin k → Type*} [∀ i, Fintype (ι i)]
    {ψ : EuclideanSpace ℂ (∀ i, ι i)} (hψ : ‖ψ‖ = 1) {ε : ℝ}
    (hov : productOverlap ψ ≤ 1 - ε) :
    (1 - cappedCollisionProb (1 - ε)) / 2 ≤ 1 - productTestProb ψ := by
  have h := productTestProb_le_of_overlap_le hk hψ hov
  linarith

/-- **Optimal uniform linear rejection bound** (`eq:hm-rejection-linear`): if a `k`-partite unit
state (`k ≥ 1`) has `Overlap_k(|ψ⟩) ≤ 1 - ε`, then `1 - PT_k(|ψ⟩) ≥ ε / 2`. -/
theorem productTest_reject_ge_linear {k : ℕ} (hk : 1 ≤ k) {ι : Fin k → Type*} [∀ i, Fintype (ι i)]
    {ψ : EuclideanSpace ℂ (∀ i, ι i)} (hψ : ‖ψ‖ = 1) {ε : ℝ}
    (hov : productOverlap ψ ≤ 1 - ε) :
    ε / 2 ≤ 1 - productTestProb ψ := by
  have hnn : 0 ≤ 1 - ε := (productOverlap_pos hψ).le.trans hov
  have hex := productTest_reject_ge_exact hk hψ hov
  have hle := cappedCollisionProb_le hnn
  linarith

/-- The constant `1 / 2` in `eq:hm-rejection-linear` is tight at every reciprocal point
`ω = 1 / d`: `Cslib.Quantum.maxEntangled (Fin d)` has `ε = 1 - 1 / d` and rejection probability
exactly `ε / 2`. -/
theorem maxEntangled_reject_eq {d : ℕ} (hd : 1 ≤ d) :
    1 - productTestProb (ofBipartiteState (maxEntangled (Fin d))) = (1 - 1 / (d : ℝ)) / 2 := by
  have h := (maxEntangled_overlap_and_productTestProb hd).2
  linarith

/-! ### Pure-state continuity estimate -/

/-- **Pure-state continuity estimate** (Section 7, `eq:hm-verifier-branch`): for any measurement
effect `0 ≤ M ≤ I` and any two unit pure states `|φ⟩, |v⟩`,
`|Re Tr(M |φ⟩⟨φ|) - Re Tr(M |v⟩⟨v|)| ≤ √(1 - |⟨φ|v⟩|²)`. -/
theorem abs_re_trace_pureState_sub_le_sqrt {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℂ} (hM0 : M.PosSemidef) (hM1 : (1 - M).PosSemidef)
    {φ v : EuclideanSpace ℂ ι} (hφ : ‖φ‖ = 1) (hv : ‖v‖ = 1) :
    |(M * pureState φ).trace.re - (M * pureState v).trace.re| ≤
      Real.sqrt (1 - ‖inner ℂ φ v‖ ^ 2) := by
  let P : POVM Bool ι :=
    { effect := fun b => bif b then 1 - M else M
      posSemidef := fun b => by
        cases b with
        | false => exact hM0
        | true => exact hM1
      sum_effect := by rw [Fintype.sum_bool]; simp }
  have hbound := P.abs_sum_densityProb_sub_le_traceDistance {false}
    (isDensityMatrix_pureState hφ) (isDensityMatrix_pureState hv)
  simp only [sum_singleton, POVM.densityProb, P, Bool.cond_false] at hbound
  rwa [traceDistance_pureState_eq hφ hv] at hbound

/-- Real trace of `M * pureState φ` equals the real quadratic form `Re (φ† M φ)`. -/
theorem re_trace_mul_pureState {ι : Type*} [Fintype ι] (M : Matrix ι ι ℂ)
    (φ : EuclideanSpace ℂ ι) :
    (M * pureState φ).trace.re = (star φ.ofLp ⬝ᵥ (M *ᵥ φ.ofLp)).re := by
  congr 1
  simp only [Matrix.trace, diag_apply, Matrix.mul_apply, pureState_apply, dotProduct, mulVec,
    Pi.star_apply, mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

/-! ### Separability of `Π_H`, `Π_{Prod, k}`, and `M_HM` (`IsSeparableOp`) -/

/-- A bipartite operator `T` on `ι₁ × ι₂` is **separable** (`T ∈ SEP`) if it can be written as a
finite sum of tensor products `A_j ⊗ₖ B_j` of positive semidefinite operators. -/
def IsSeparableOp {ι₁ ι₂ : Type*} (T : Matrix (ι₁ × ι₂) (ι₁ × ι₂) ℂ) : Prop :=
  ∃ (m : ℕ) (A : Fin m → Matrix ι₁ ι₁ ℂ) (B : Fin m → Matrix ι₂ ι₂ ℂ),
    (∀ j, (A j).PosSemidef) ∧ (∀ j, (B j).PosSemidef) ∧
    T = ∑ j : Fin m, kroneckerMap (· * ·) (A j) (B j)

theorem isSeparableOp_kronecker {ι₁ ι₂ : Type*}
    {A : Matrix ι₁ ι₁ ℂ} {B : Matrix ι₂ ι₂ ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    IsSeparableOp (kroneckerMap (· * ·) A B) :=
  ⟨1, fun _ => A, fun _ => B, fun _ => hA, fun _ => hB, by simp⟩

theorem isSeparableOp_smul {ι₁ ι₂ : Type*}
    {c : ℝ} (hc : 0 ≤ c) {T : Matrix (ι₁ × ι₂) (ι₁ × ι₂) ℂ} (hT : IsSeparableOp T) :
    IsSeparableOp (((c : ℝ) : ℂ) • T) := by
  obtain ⟨m, A, B, hA, hB, rfl⟩ := hT
  refine ⟨m, fun j => ((c : ℝ) : ℂ) • A j, B, fun j => ?_, hB, ?_⟩
  · exact (hA j).smul (Complex.nonneg_iff.mpr ⟨by simpa using hc, by simp⟩)
  · rw [smul_sum]
    refine sum_congr rfl fun j _ => ?_
    ext p q
    simp [kroneckerMap_apply, mul_assoc]

theorem isSeparableOp_add {ι₁ ι₂ : Type*}
    {T₁ T₂ : Matrix (ι₁ × ι₂) (ι₁ × ι₂) ℂ}
    (h₁ : IsSeparableOp T₁) (h₂ : IsSeparableOp T₂) :
    IsSeparableOp (T₁ + T₂) := by
  obtain ⟨m₁, A₁, B₁, hA₁, hB₁, rfl⟩ := h₁
  obtain ⟨m₂, A₂, B₂, hA₂, hB₂, rfl⟩ := h₂
  refine ⟨m₁ + m₂, Fin.addCases A₁ A₂, Fin.addCases B₁ B₂, ?_, ?_, ?_⟩
  · intro j
    refine Fin.addCases (fun i => by simpa using hA₁ i) (fun i => by simpa using hA₂ i) j
  · intro j
    refine Fin.addCases (fun i => by simpa using hB₁ i) (fun i => by simpa using hB₂ i) j
  · rw [Fin.sum_univ_add]
    congr 1
    · refine sum_congr rfl fun i _ => by simp [Fin.addCases_left]
    · refine sum_congr rfl fun i _ => by simp [Fin.addCases_right]

/-- An 8-point complex discrete 2-design `{0, 0, 0, 0, √2, i√2, -√2, -i√2}` used to decompose
each local symmetric projector `Π_H` as an explicit finite separable sum. -/
private noncomputable def designVal : Fin 8 → ℂ
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 0
  | ⟨2, _⟩ => 0
  | ⟨3, _⟩ => 0
  | ⟨4, _⟩ => ((Real.sqrt 2 : ℝ) : ℂ)
  | ⟨5, _⟩ => Complex.I * ((Real.sqrt 2 : ℝ) : ℂ)
  | ⟨6, _⟩ => -((Real.sqrt 2 : ℝ) : ℂ)
  | ⟨7, _⟩ => -(Complex.I * ((Real.sqrt 2 : ℝ) : ℂ))

private theorem sum_designVal_pow (p q : ℕ) (hp : p ≤ 2) (hq : q ≤ 2) :
    ∑ u : Fin 8, designVal u ^ p * star (designVal u) ^ q =
      if p = q then (if p = 2 then 16 else 8) else 0 := by
  rw [Fin.sum_univ_eight]
  have hr2 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hr4 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 4 = 4 := by
    calc
      ((Real.sqrt 2 : ℝ) : ℂ) ^ 4 = (((Real.sqrt 2 : ℝ) : ℂ) ^ 2) ^ 2 := by ring
      _ = 4 := by rw [hr2]; norm_num
  have hstar : star ((Real.sqrt 2 : ℝ) : ℂ) = ((Real.sqrt 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.conj_ofReal]
  have hstarI : star Complex.I = -Complex.I := by simp
  interval_cases p <;> interval_cases q
  · simp [designVal]; norm_num
  · simp [designVal, hstar, hstarI]
  · simp only [designVal, pow_zero, one_mul, star_zero, star_neg, star_mul', hstar, hstarI,
      OfNat.zero_ne_ofNat, ↓reduceIte]
    have hcalc :
        (0 : ℂ) ^ 2 + 0 ^ 2 + 0 ^ 2 + 0 ^ 2 +
          ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 + (-Complex.I * ((Real.sqrt 2 : ℝ) : ℂ)) ^ 2 +
          (-((Real.sqrt 2 : ℝ) : ℂ)) ^ 2 + (-(-Complex.I * ((Real.sqrt 2 : ℝ) : ℂ))) ^ 2 =
        (2 + 2 * Complex.I ^ 2) * ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 := by ring
    rw [hcalc, Complex.I_sq]
    ring
  · simp [designVal, hstar, hstarI]
  · simp only [designVal, pow_one, star_zero, star_neg, star_mul', hstar, hstarI, ↓reduceIte,
      OfNat.one_ne_ofNat]
    have hcalc :
        0 * 0 + 0 * 0 + 0 * 0 + 0 * 0 +
          ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) +
          Complex.I * ((Real.sqrt 2 : ℝ) : ℂ) * (-Complex.I * ((Real.sqrt 2 : ℝ) : ℂ)) +
          -((Real.sqrt 2 : ℝ) : ℂ) * -((Real.sqrt 2 : ℝ) : ℂ) +
          -(Complex.I * ((Real.sqrt 2 : ℝ) : ℂ)) * -(-Complex.I * ((Real.sqrt 2 : ℝ) : ℂ)) =
        (2 - 2 * Complex.I ^ 2) * ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 := by ring
    rw [hcalc, Complex.I_sq, hr2]
    norm_num
  · simp only [designVal, pow_one, star_zero, star_neg, star_mul', hstar, hstarI,
      show ¬ (1 : ℕ) = 2 by omega, ↓reduceIte]
    have hcalc :
        0 * 0 ^ 2 + 0 * 0 ^ 2 + 0 * 0 ^ 2 + 0 * 0 ^ 2 +
          ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 +
          Complex.I * ((Real.sqrt 2 : ℝ) : ℂ) * (-Complex.I * ((Real.sqrt 2 : ℝ) : ℂ)) ^ 2 +
          -((Real.sqrt 2 : ℝ) : ℂ) * (-((Real.sqrt 2 : ℝ) : ℂ)) ^ 2 +
          -(Complex.I * ((Real.sqrt 2 : ℝ) : ℂ)) * (-(-Complex.I * ((Real.sqrt 2 : ℝ) : ℂ))) ^ 2 =
        0 := by ring
    exact hcalc
  · simp only [designVal, pow_zero, mul_one, show ¬ (2 : ℕ) = 0 by omega, ↓reduceIte]
    have hcalc :
        (0 : ℂ) ^ 2 + 0 ^ 2 + 0 ^ 2 + 0 ^ 2 +
          ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 + (Complex.I * ((Real.sqrt 2 : ℝ) : ℂ)) ^ 2 +
          (-((Real.sqrt 2 : ℝ) : ℂ)) ^ 2 + (-(Complex.I * ((Real.sqrt 2 : ℝ) : ℂ))) ^ 2 =
        (2 + 2 * Complex.I ^ 2) * ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 := by ring
    rw [hcalc, Complex.I_sq]
    ring
  · simp only [designVal, pow_one, star_zero, star_neg, star_mul', hstar, hstarI,
      show ¬ (2 : ℕ) = 1 by omega, ↓reduceIte]
    have hcalc :
        (0 : ℂ) ^ 2 * 0 + 0 ^ 2 * 0 + 0 ^ 2 * 0 + 0 ^ 2 * 0 +
          ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 * ((Real.sqrt 2 : ℝ) : ℂ) +
          (Complex.I * ((Real.sqrt 2 : ℝ) : ℂ)) ^ 2 * (-Complex.I * ((Real.sqrt 2 : ℝ) : ℂ)) +
          (-((Real.sqrt 2 : ℝ) : ℂ)) ^ 2 * -((Real.sqrt 2 : ℝ) : ℂ) +
          (-(Complex.I * ((Real.sqrt 2 : ℝ) : ℂ))) ^ 2 * -(-Complex.I * ((Real.sqrt 2 : ℝ) : ℂ)) =
        0 := by ring
    exact hcalc
  · simp only [designVal, star_zero, star_neg, star_mul', hstar, hstarI, ↓reduceIte]
    have hcalc :
        (0 : ℂ) ^ 2 * 0 ^ 2 + 0 ^ 2 * 0 ^ 2 + 0 ^ 2 * 0 ^ 2 + 0 ^ 2 * 0 ^ 2 +
          ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 * ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 +
          (Complex.I * ((Real.sqrt 2 : ℝ) : ℂ)) ^ 2 *
            (-Complex.I * ((Real.sqrt 2 : ℝ) : ℂ)) ^ 2 +
          (-((Real.sqrt 2 : ℝ) : ℂ)) ^ 2 * (-((Real.sqrt 2 : ℝ) : ℂ)) ^ 2 +
          (-(Complex.I * ((Real.sqrt 2 : ℝ) : ℂ))) ^ 2 *
            (-(-Complex.I * ((Real.sqrt 2 : ℝ) : ℂ))) ^ 2 =
        (2 + 2 * (Complex.I ^ 2) ^ 2) * ((Real.sqrt 2 : ℝ) : ℂ) ^ 4 := by ring
    rw [hcalc, Complex.I_sq, hr4]
    norm_num

private noncomputable def designVec {ι : Type*} (f : ι → Fin 8) : EuclideanSpace ℂ ι :=
  WithLp.toLp 2 fun t => designVal (f t)

/-- Exact finite-sum separable decomposition of the local symmetric projector `Π_H`:
`Π_H = (2 * 8^|ι|)⁻¹ ∑_{f : ι → Fin 8} |x_f⟩⟨x_f| ⊗ |x_f⟩⟨x_f|`. -/
private theorem symProjMatrix_eq_design_sum (ι : Type*) [Fintype ι] [DecidableEq ι] :
    symProjMatrix ι =
      (((2 * (8 : ℝ) ^ Fintype.card ι)⁻¹ : ℝ) : ℂ) •
        ∑ f : ι → Fin 8, kroneckerMap (· * ·) (pureState (designVec f))
          (pureState (designVec f)) := by
  ext ⟨a, b⟩ ⟨c, d⟩
  simp only [symProjMatrix_apply, Matrix.smul_apply, Matrix.sum_apply, kroneckerMap_apply,
    pureState_apply, designVec, smul_eq_mul]
  let p : ι → ℕ := fun t => (if t = a then 1 else 0) + (if t = b then 1 else 0)
  let q : ι → ℕ := fun t => (if t = c then 1 else 0) + (if t = d then 1 else 0)
  have hprod_pt (f : ι → Fin 8) :
      designVal (f a) * star (designVal (f c)) * (designVal (f b) * star (designVal (f d))) =
        ∏ t : ι, designVal (f t) ^ p t * star (designVal (f t)) ^ q t := by
    simp only [p, q, pow_add, Finset.prod_mul_distrib]
    have hsingle (g : ι → ℂ) (x : ι) :
        ∏ t : ι, g t ^ (if t = x then 1 else 0) = g x := by
      rw [Finset.prod_eq_single x]
      · simp
      · intro t _ htx; simp [htx]
      · intro h; exact (h (mem_univ x)).elim
    rw [hsingle (fun t => designVal (f t)) a, hsingle (fun t => designVal (f t)) b,
      hsingle (fun t => star (designVal (f t))) c, hsingle (fun t => star (designVal (f t))) d]
    ring
  have hsum_eq :
      ∑ f : ι → Fin 8,
        designVal (f a) * star (designVal (f c)) * (designVal (f b) * star (designVal (f d))) =
      ∏ t : ι, if p t = q t then (if p t = 2 then (16 : ℂ) else 8) else 0 := by
    simp_rw [hprod_pt]
    rw [← Fintype.prod_sum fun (t : ι) (u : Fin 8) =>
      designVal u ^ p t * star (designVal u) ^ q t]
    refine prod_congr rfl fun t _ => ?_
    have hp : p t ≤ 2 := by dsimp only [p]; split_ifs <;> omega
    have hq : q t ≤ 2 := by dsimp only [q]; split_ifs <;> omega
    exact sum_designVal_pow (p t) (q t) hp hq
  rw [hsum_eq]
  have hden_ne : (8 : ℂ) ^ Fintype.card ι ≠ 0 := by positivity
  have h2_ne : (2 : ℂ) ≠ 0 := by norm_num
  have hcoeff : (((2 * (8 : ℝ) ^ Fintype.card ι)⁻¹ : ℝ) : ℂ) =
      (2 : ℂ)⁻¹ * ((8 : ℂ) ^ Fintype.card ι)⁻¹ := by
    push_cast
    rw [mul_inv]
  rw [hcoeff]
  by_cases h1 : (a, b) = (c, d)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
    have hpq : ∀ t : ι, p t = q t := fun _ => rfl
    simp only [hpq, ↓reduceIte, Prod.swap_prod_mk]
    by_cases hab : a = b
    · subst hab
      have hprod : (∏ t : ι, if p t = 2 then (16 : ℂ) else 8) =
          2 * (8 : ℂ) ^ Fintype.card ι := by
        rw [← Finset.mul_prod_erase univ _ (mem_univ a)]
        have hpa : p a = 2 := by simp [p]
        have hrest : ∏ t ∈ univ.erase a, (if p t = 2 then (16 : ℂ) else 8) =
            (8 : ℂ) ^ (Fintype.card ι - 1) := by
          have hconst : ∀ t ∈ univ.erase a, (if p t = 2 then (16 : ℂ) else 8) = 8 := by
            intro t ht
            have hta : t ≠ a := (mem_erase.mp ht).1
            simp [p, hta]
          rw [prod_congr rfl hconst, prod_const, card_erase_of_mem (mem_univ a), card_univ]
        rw [hpa, ite_eq_left rfl, hrest]
        have hcard_pos : 1 ≤ Fintype.card ι := Fintype.card_pos_iff.mpr ⟨a⟩
        have hpow : (8 : ℂ) ^ Fintype.card ι = 8 * (8 : ℂ) ^ (Fintype.card ι - 1) := by
          conv_lhs => rw [show Fintype.card ι = (Fintype.card ι - 1) + 1 by omega, pow_succ]
          ring
        rw [hpow]
        ring
      rw [hprod]
      field_simp [hden_ne, h2_ne]
      norm_num
    · have hne : (a, b) ≠ (b, a) := fun h => hab (Prod.mk.inj h).1
      rw [ite_eq_right hne]
      have hprod : (∏ t : ι, if p t = 2 then (16 : ℂ) else 8) = (8 : ℂ) ^ Fintype.card ι := by
        have hconst : ∀ t : ι, (if p t = 2 then (16 : ℂ) else 8) = 8 := fun t => by
          have hne2 : p t ≠ 2 := by
            dsimp only [p]
            by_cases hta : t = a <;> by_cases htb : t = b
            · exact (hab (hta.symm.trans htb)).elim
            · simp [hta, hab]
            · simp [htb, Ne.symm hab]
            · simp [hta, htb]
          rw [ite_eq_right hne2]
        simp [hconst]
      rw [hprod]
      field_simp [hden_ne, h2_ne]
      norm_num
  · by_cases h2 : (a, b) = (d, c)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
      have hab : a ≠ b := fun h => h1 (by subst h; rfl)
      have hpq : ∀ t : ι, p t = q t := fun t => by dsimp only [p, q]; omega
      simp only [hpq, ↓reduceIte, Prod.swap_prod_mk, ite_eq_right h1]
      have hprod : (∏ t : ι, if q t = 2 then (16 : ℂ) else 8) = (8 : ℂ) ^ Fintype.card ι := by
        have hconst : ∀ t : ι, (if q t = 2 then (16 : ℂ) else 8) = 8 := fun t => by
          have hne2 : q t ≠ 2 := by
            dsimp only [q]
            by_cases htb : t = b <;> by_cases hta : t = a
            · exact (hab (hta.symm.trans htb)).elim
            · simp [htb, Ne.symm hab]
            · simp [hta, hab]
            · simp [htb, hta]
          rw [ite_eq_right hne2]
        simp [hconst]
      rw [hprod]
      field_simp [hden_ne, h2_ne]
      norm_num
    · simp only [Prod.swap_prod_mk, ite_eq_right h1, ite_eq_right h2, add_zero, mul_zero]
      have hex : ∃ t : ι, p t ≠ q t := by
        by_contra hall
        push Not at hall
        have ha := hall a
        have hb := hall b
        dsimp only [p, q] at ha hb
        by_cases hab : a = b
        · subst hab
          have hac : a = c := by by_contra h; simp [h] at ha; split_ifs at ha; omega
          have had : a = d := by by_contra h; simp [h] at ha; split_ifs at ha; omega
          exact h1 (Prod.ext hac had)
        · have hba : b ≠ a := Ne.symm hab
          simp only [↓reduceIte, hab, hba] at ha hb
          by_cases hac : a = c
          · subst hac
            have had : a ≠ d := by intro h; subst h; simp at ha
            have hbd : b = d := by by_contra h; simp [hba, h] at hb
            exact h1 (Prod.ext rfl hbd)
          · have had : a = d := by by_contra h; simp [hac, h] at ha
            subst had
            have hbc : b = c := by by_contra h; simp [h, hba] at hb
            exact h2 (Prod.ext rfl hbc)
      obtain ⟨t₀, ht₀⟩ := hex
      rw [Finset.prod_eq_zero (mem_univ t₀) (ite_eq_right ht₀), mul_zero]

/-- Each local symmetric projector `Π_H` is separable across the two copies
(Harrow–Montanaro Lemma 6, recorded in Section 7). -/
theorem isSeparableOp_symProjMatrix (ι : Type*) [Finite ι] [DecidableEq ι] :
    IsSeparableOp (symProjMatrix ι) := by
  have : Fintype ι := Fintype.ofFinite ι
  rw [symProjMatrix_eq_design_sum ι]
  refine isSeparableOp_smul (by positivity) ?_
  let e : Fin (Fintype.card (ι → Fin 8)) ≃ (ι → Fin 8) := (Fintype.equivFin (ι → Fin 8)).symm
  refine ⟨Fintype.card (ι → Fin 8), fun j => pureState (designVec (e j)),
    fun j => pureState (designVec (e j)), fun _ => posSemidef_pureState _,
    fun _ => posSemidef_pureState _, ?_⟩
  exact (Fintype.sum_equiv e
    (fun j => kroneckerMap (· * ·) (pureState (designVec (e j))) (pureState (designVec (e j))))
    (fun f => kroneckerMap (· * ·) (pureState (designVec f)) (pureState (designVec f)))
    fun _ => rfl).symm

/-- The `k`-partite product-test accepting projector `Π_{Prod, k} = ⨂_{i=1}^k Π_{H_i}` is
separable across the two Merlins (Harrow–Montanaro Lemma 6, Section 7). -/
theorem isSeparableOp_productTestProjMatrix {k : ℕ} (ι : Fin k → Type*)
    [∀ i, Finite (ι i)] [∀ i, DecidableEq (ι i)] :
    IsSeparableOp (productTestProjMatrix ι) := by
  have : ∀ i, Fintype (ι i) := fun i => Fintype.ofFinite (ι i)
  let c : ℝ := ∏ i : Fin k, (2 * (8 : ℝ) ^ Fintype.card (ι i))⁻¹
  have hc : 0 ≤ c := prod_nonneg fun i _ => by positivity
  have hdecomp :
      productTestProjMatrix ι =
        ((c : ℝ) : ℂ) •
          ∑ F : (∀ i : Fin k, ι i → Fin 8),
            kroneckerMap (· * ·)
              (pureState (multiProdState fun i => designVec (F i)))
              (pureState (multiProdState fun i => designVec (F i))) := by
    ext ⟨x₁, x₂⟩ ⟨y₁, y₂⟩
    rw [productTestProjMatrix_apply]
    simp_rw [symProjMatrix_eq_design_sum]
    simp only [Matrix.smul_apply, Matrix.sum_apply, kroneckerMap_apply, pureState_apply,
      smul_eq_mul, Finset.prod_mul_distrib, c, Complex.ofReal_prod]
    congr 1
    rw [Fintype.prod_sum fun (i : Fin k) (f : ι i → Fin 8) =>
      (designVec f).ofLp (x₁ i) * star ((designVec f).ofLp (y₁ i)) *
        ((designVec f).ofLp (x₂ i) * star ((designVec f).ofLp (y₂ i)))]
    refine sum_congr rfl fun F _ => ?_
    simp only [multiProdState_apply, star_prod, Finset.prod_mul_distrib]
  rw [hdecomp]
  refine isSeparableOp_smul hc ?_
  let α := ∀ i : Fin k, ι i → Fin 8
  let e : Fin (Fintype.card α) ≃ α := (Fintype.equivFin α).symm
  refine ⟨Fintype.card α, fun j => pureState (multiProdState fun i => designVec (e j i)),
    fun j => pureState (multiProdState fun i => designVec (e j i)),
    fun _ => posSemidef_pureState _, fun _ => posSemidef_pureState _, ?_⟩
  exact (Fintype.sum_equiv e
    (fun j => kroneckerMap (· * ·)
      (pureState (multiProdState fun i => designVec (e j i)))
      (pureState (multiProdState fun i => designVec (e j i))))
    (fun F => kroneckerMap (· * ·)
      (pureState (multiProdState fun i => designVec (F i)))
      (pureState (multiProdState fun i => designVec (F i))))
    fun _ => rfl).symm

/-- The **Harrow–Montanaro two-Merlin accepting operator** (Section 7,
`prop:hm-improved-parameter`): `M_HM = (1 / 2) Π_{Prod, k} + (1 / 4) (M ⊗ I) + (1 / 4) (I ⊗ M)`,
corresponding to choosing uniformly between the product test and applying the `k`-Merlin verifier
`M` to one uniformly chosen Merlin's `k`-block message. -/
noncomputable def hmAcceptOperator {k : ℕ} {ι : Fin k → Type*}
    [∀ i, DecidableEq (ι i)] (M : Matrix (∀ i, ι i) (∀ i, ι i) ℂ) :
    Matrix ((∀ i, ι i) × (∀ i, ι i)) ((∀ i, ι i) × (∀ i, ι i)) ℂ :=
  ((1 / 2 : ℝ) : ℂ) • productTestProjMatrix ι +
    ((1 / 4 : ℝ) : ℂ) • kroneckerMap (· * ·) M 1 +
    ((1 / 4 : ℝ) : ℂ) • kroneckerMap (· * ·) 1 M

/-- The Harrow–Montanaro accepting operator `M_HM` is separable across the two Merlins
(`prop:hm-improved-parameter`, Harrow–Montanaro Lemma 6). -/
theorem isSeparableOp_hmAcceptOperator {k : ℕ} {ι : Fin k → Type*}
    [∀ i, Finite (ι i)] [∀ i, DecidableEq (ι i)]
    {M : Matrix (∀ i, ι i) (∀ i, ι i) ℂ} (hM : M.PosSemidef) :
    IsSeparableOp (hmAcceptOperator M) := by
  unfold hmAcceptOperator
  refine isSeparableOp_add (isSeparableOp_add ?_ ?_) ?_
  · exact isSeparableOp_smul (by norm_num) (isSeparableOp_productTestProjMatrix ι)
  · exact isSeparableOp_smul (by norm_num) (isSeparableOp_kronecker hM Matrix.PosSemidef.one)
  · exact isSeparableOp_smul (by norm_num) (isSeparableOp_kronecker Matrix.PosSemidef.one hM)

/-- If `M` is Hermitian, then `hmAcceptOperator M` is Hermitian. -/
theorem isHermitian_hmAcceptOperator {k : ℕ} {ι : Fin k → Type*}
    [∀ i, DecidableEq (ι i)] {M : Matrix (∀ i, ι i) (∀ i, ι i) ℂ} (hM : M.IsHermitian) :
    (hmAcceptOperator M).IsHermitian := by
  have hPT := isHermitian_productTestProjMatrix ι
  have hkr (X Y : Matrix (∀ i, ι i) (∀ i, ι i) ℂ) (hX : X.IsHermitian) (hY : Y.IsHermitian) :
      (kroneckerMap (· * ·) X Y).IsHermitian := by
    ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
    simp only [conjTranspose_apply, kroneckerMap_apply, star_mul']
    rw [← conjTranspose_apply X, hX.eq, ← conjTranspose_apply Y, hY.eq]
  have hhalf : IsSelfAdjoint (((1 / 2 : ℝ) : ℂ)) := by simp [IsSelfAdjoint]
  have hqtr : IsSelfAdjoint (((1 / 4 : ℝ) : ℂ)) := by simp [IsSelfAdjoint]
  unfold hmAcceptOperator
  exact ((hPT.smul hhalf).add ((hkr M 1 hM Matrix.isHermitian_one).smul hqtr)).add
    ((hkr 1 M Matrix.isHermitian_one hM).smul hqtr)

/-- Trace of `hmAcceptOperator M * pureState Φ` splits linearly for any bipartite pure state `Φ`. -/
theorem re_trace_hmAcceptOperator_pureState_any {k : ℕ} {ι : Fin k → Type*}
    [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)]
    (M : Matrix (∀ i, ι i) (∀ i, ι i) ℂ)
    (Φ : EuclideanSpace ℂ ((∀ i, ι i) × (∀ i, ι i))) :
    (hmAcceptOperator M * pureState Φ).trace.re =
      (1 / 2 : ℝ) * (productTestProjMatrix ι * pureState Φ).trace.re +
      (1 / 4 : ℝ) * (kroneckerMap (· * ·) M 1 * pureState Φ).trace.re +
      (1 / 4 : ℝ) * (kroneckerMap (· * ·) 1 M * pureState Φ).trace.re := by
  unfold hmAcceptOperator
  rw [add_mul, add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.trace_add,
    Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul,
    Complex.add_re, Complex.add_re, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

/-! ### Spectral decomposition of density matrices and mixed-state reduction -/

/-- Every density matrix `ρ` decomposes as a convex combination of pure-state density matrices
`∑ j, λ_j |u_j⟩⟨u_j|` with `λ_j ≥ 0`, `∑ λ_j = 1`, and `‖u_j‖ = 1`. -/
theorem exists_densityMatrix_pureState_decomp {α : Type*} [Fintype α]
    {ρ : Matrix α α ℂ} (hρ : IsDensityMatrix ρ) :
    ∃ (lam : α → ℝ) (u : α → EuclideanSpace ℂ α),
      (∀ j, 0 ≤ lam j) ∧ (∑ j, lam j = 1) ∧ (∀ j, ‖u j‖ = 1) ∧
      ρ = ∑ j : α, ((lam j : ℝ) : ℂ) • pureState (u j) := by
  classical
  have hH : ρ.IsHermitian := hρ.posSemidef.isHermitian
  let u := hH.eigenvectorBasis
  let lam : α → ℝ := hH.eigenvalues
  have hlam_nn : ∀ j, 0 ≤ lam j := hρ.posSemidef.eigenvalues_nonneg
  have hlam_sum : ∑ j : α, lam j = 1 := by
    have htr := hH.trace_eq_sum_eigenvalues
    rw [hρ.trace_eq_one] at htr
    apply Complex.ofReal_injective
    simpa [lam, RCLike.ofReal_eq_complex_ofReal] using htr.symm
  have hu_norm : ∀ j, ‖u j‖ = 1 := fun j => u.orthonormal.1 j
  refine ⟨lam, fun j => u j, hlam_nn, hlam_sum, hu_norm, ?_⟩
  let B : Matrix α α ℂ := ∑ j : α, ((lam j : ℝ) : ℂ) • pureState (u j)
  have hmul_u (l : α) : B *ᵥ (u l).ofLp = ρ *ᵥ (u l).ofLp := by
    have heig : ρ *ᵥ (u l).ofLp = ((lam l : ℝ) : ℂ) • (u l).ofLp :=
      (hH.mulVec_eigenvectorBasis l).trans (funext fun y => Complex.real_smul ..)
    rw [heig]
    ext i
    simp only [B, mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, pureState_apply,
      Pi.smul_apply, smul_eq_mul, sum_mul]
    rw [sum_comm]
    have hterm (j : α) :
        ∑ a : α, ((lam j : ℝ) : ℂ) * ((u j).ofLp i * star ((u j).ofLp a)) * (u l).ofLp a =
          ((lam j : ℝ) : ℂ) * (u j).ofLp i * inner ℂ (u j) (u l) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_sum]
      refine sum_congr rfl fun a _ => by simp only [Pi.star_apply]; ring
    simp_rw [hterm]
    rw [sum_eq_single l]
    · rw [(orthonormal_iff_ite.mp u.orthonormal) l l, ite_eq_left rfl, mul_one]
    · intro j _ hjl
      rw [(orthonormal_iff_ite.mp u.orthonormal) j l, ite_eq_right hjl, mul_zero]
    · intro h; exact (h (mem_univ _)).elim
  have hmul_all (x : EuclideanSpace ℂ α) : B *ᵥ x.ofLp = ρ *ᵥ x.ofLp := by
    have hrepr : x = ∑ l : α, inner ℂ (u l) x • u l := (u.sum_repr' x).symm
    have hrepr_ofLp : x.ofLp = ∑ l : α, inner ℂ (u l) x • (u l).ofLp := by
      conv_lhs => rw [hrepr]
      ext i
      simp
    rw [hrepr_ofLp, Matrix.mulVec_sum, Matrix.mulVec_sum]
    refine sum_congr rfl fun l _ => ?_
    rw [Matrix.mulVec_smul, Matrix.mulVec_smul, hmul_u l]
  ext i j
  have h := congrFun (hmul_all (ket j)) i
  simpa [B, mulVec, dotProduct, ket_apply, Matrix.sum_apply, Matrix.smul_apply, pureState_apply,
    smul_eq_mul] using h.symm

/-- Trace of `(hmAcceptOperator M) * (pureState φ₁ ⊗ₖ pureState φ₂)` splits into the product test
branch and the two verifier branches. -/
theorem re_trace_hmAcceptOperator_pureState {k : ℕ} {ι : Fin k → Type*}
    [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)]
    (M : Matrix (∀ i, ι i) (∀ i, ι i) ℂ)
    {φ₁ φ₂ : EuclideanSpace ℂ (∀ i, ι i)} (hφ₁ : ‖φ₁‖ = 1) (hφ₂ : ‖φ₂‖ = 1) :
    (hmAcceptOperator M * kroneckerMap (· * ·) (pureState φ₁) (pureState φ₂)).trace.re =
      (1 / 2 : ℝ) * productTestProbTwo φ₁ φ₂ +
      (1 / 4 : ℝ) * (M * pureState φ₁).trace.re +
      (1 / 4 : ℝ) * (M * pureState φ₂).trace.re := by
  have hkr_pure : kroneckerMap (· * ·) (pureState φ₁) (pureState φ₂) =
      pureState (prodState φ₁ φ₂) := by
    ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
    simp only [kroneckerMap_apply, pureState_apply, prodState_apply, star_mul']
    ring
  have hpt : (productTestProjMatrix ι * pureState (prodState φ₁ φ₂)).trace.re =
      productTestProbTwo φ₁ φ₂ := by
    rw [re_trace_mul_pureState, productTestProbTwo_eq_re_inner,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, dotProduct]
    congr 1
    refine sum_congr rfl fun p _ => ?_
    rw [productTestProj_eq_mulVec, mul_comm]
  have htr_kr (A B C D : Matrix (∀ i, ι i) (∀ i, ι i) ℂ) :
      (kroneckerMap (· * ·) A B * kroneckerMap (· * ·) C D).trace =
        (A * C).trace * (B * D).trace := by
    simp only [Matrix.trace, diag_apply, Matrix.mul_apply, kroneckerMap_apply,
      Fintype.sum_prod_type]
    have hinner (a₁ a₂ : ∀ i, ι i) :
        ∑ b₁, ∑ b₂, A a₁ b₁ * B a₂ b₂ * (C b₁ a₁ * D b₂ a₂) =
          (∑ b₁, A a₁ b₁ * C b₁ a₁) * (∑ b₂, B a₂ b₂ * D b₂ a₂) := by
      rw [sum_mul_sum]
      refine sum_congr rfl fun b₁ _ => sum_congr rfl fun b₂ _ => by ring
    simp_rw [hinner]
    rw [← sum_mul_sum]
  have h1 : (kroneckerMap (· * ·) M 1 *
      kroneckerMap (· * ·) (pureState φ₁) (pureState φ₂)).trace = (M * pureState φ₁).trace := by
    rw [htr_kr, Matrix.one_mul, (isDensityMatrix_pureState hφ₂).trace_eq_one, mul_one]
  have h2 : (kroneckerMap (· * ·) 1 M *
      kroneckerMap (· * ·) (pureState φ₁) (pureState φ₂)).trace = (M * pureState φ₂).trace := by
    rw [htr_kr, Matrix.one_mul, (isDensityMatrix_pureState hφ₁).trace_eq_one, one_mul]
  unfold hmAcceptOperator
  rw [add_mul, add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.trace_add,
    Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul,
    Complex.add_re, Complex.add_re, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [h1, h2, hkr_pure, hpt]

/-! ### Proposition `prop:hm-improved-parameter` (operator-level, pure & mixed) and Remarks -/

/-- **Remark 7.2 (`exactRejectionCurve`)**: the exact product-test rejection function
`R(ε) = (1 - s(1 - ε)) / 2`, continuously extended to `R(1) = 1 / 2` via `s(0) = 0`. -/
noncomputable def exactRejectionCurve (ε : ℝ) : ℝ :=
  (1 - cappedCollisionProb (1 - ε)) / 2

theorem exactRejectionCurve_one : exactRejectionCurve 1 = 1 / 2 := by
  simp [exactRejectionCurve, cappedCollisionProb_zero]

theorem exactRejectionCurve_ge_half_mul {ε : ℝ} (hε1 : ε ≤ 1) :
    ε / 2 ≤ exactRejectionCurve ε := by
  unfold exactRejectionCurve
  have hle := cappedCollisionProb_le (show 0 ≤ 1 - ε by linarith)
  linarith

/-- **Remark 7.2 (pure-state exact-curve soundness bound)**: for any two unit `k`-partite states
`φ₁, φ₂` with `Overlap_k(φ_i) = 1 - ε_i`, if `0 ≤ M ≤ I` accepts every product unit state with
probability at most `σ`, then
`Re Tr(M_HM (|φ₁⟩⟨φ₁| ⊗ |φ₂⟩⟨φ₂|)) ≤ (1/2) (1 - (R(ε₁) + R(ε₂))/2 + min 1 (σ + (√ε₁ + √ε₂)/2))`. -/
theorem hm_soundness_exact_curve_pure {k : ℕ} (hk : 1 ≤ k) {ι : Fin k → Type*}
    [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)]
    {M : Matrix (∀ i, ι i) (∀ i, ι i) ℂ} (hM0 : M.PosSemidef) (hM1 : (1 - M).PosSemidef)
    {σ : ℝ}
    (hsound : ∀ v : ∀ i : Fin k, EuclideanSpace ℂ (ι i),
      (∀ i, ‖v i‖ = 1) → (M * pureState (multiProdState v)).trace.re ≤ σ)
    {φ₁ φ₂ : EuclideanSpace ℂ (∀ i, ι i)} (hφ₁ : ‖φ₁‖ = 1) (hφ₂ : ‖φ₂‖ = 1) :
    let ε₁ := 1 - productOverlap φ₁
    let ε₂ := 1 - productOverlap φ₂
    (hmAcceptOperator M * kroneckerMap (· * ·) (pureState φ₁) (pureState φ₂)).trace.re ≤
      (1 / 2 : ℝ) * (1 - (exactRejectionCurve ε₁ + exactRejectionCurve ε₂) / 2 +
        min 1 (σ + (Real.sqrt ε₁ + Real.sqrt ε₂) / 2)) := by
  intro ε₁ ε₂
  rw [re_trace_hmAcceptOperator_pureState M hφ₁ hφ₂]
  have hpt1 : productTestProb φ₁ ≤ 1 - exactRejectionCurve ε₁ := by
    have h := productTest_reject_ge_exact hk hφ₁ (ε := ε₁) (by simp [ε₁])
    unfold exactRejectionCurve
    linarith
  have hpt2 : productTestProb φ₂ ≤ 1 - exactRejectionCurve ε₂ := by
    have h := productTest_reject_ge_exact hk hφ₂ (ε := ε₂) (by simp [ε₂])
    unfold exactRejectionCurve
    linarith
  have hcross : productTestProbTwo φ₁ φ₂ ≤
      1 - (exactRejectionCurve ε₁ + exactRejectionCurve ε₂) / 2 := by
    have havg := productTestProbTwo_le_avg φ₁ φ₂
    linarith
  -- Bound each verifier branch by `min 1 (σ + √ε_i)` via closest product state + continuity.
  have hM_le_one (φ : EuclideanSpace ℂ (∀ i, ι i)) (hφ : ‖φ‖ = 1) :
      (M * pureState φ).trace.re ≤ 1 := by
    have hsub : 0 ≤ ((1 - M) * pureState φ).trace.re := by
      rw [re_trace_mul_pureState]
      exact (Complex.nonneg_iff.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hM1).2 φ.ofLp)).1
    rw [sub_mul, Matrix.one_mul, Matrix.trace_sub, Complex.sub_re,
      (isDensityMatrix_pureState hφ).trace_eq_one, Complex.one_re] at hsub
    linarith
  have hM_cont (φ : EuclideanSpace ℂ (∀ i, ι i)) (hφ : ‖φ‖ = 1) :
      (M * pureState φ).trace.re ≤ σ + Real.sqrt (1 - productOverlap φ) := by
    have hι := nonempty_of_norm_multi_eq_one hφ
    obtain ⟨v, hv, hv_eq⟩ := exists_productOverlap_eq hι φ
    have hcont := abs_re_trace_pureState_sub_le_sqrt hM0 hM1 hφ (norm_multiProdState_of_unit hv)
    have hle := (abs_le.mp hcont).2
    have hvs := hsound v hv
    rw [hv_eq] at hle
    linarith
  have hver_le :
      ((M * pureState φ₁).trace.re + (M * pureState φ₂).trace.re) / 2 ≤
        min 1 (σ + (Real.sqrt ε₁ + Real.sqrt ε₂) / 2) := by
    apply le_min
    · linarith [hM_le_one φ₁ hφ₁, hM_le_one φ₂ hφ₂]
    · linarith [hM_cont φ₁ hφ₁, hM_cont φ₂ hφ₂]
  linarith

/-- **Pure-state Harrow–Montanaro soundness** (`prop:hm-improved-parameter`, pure strategies):
for any `k ≥ 1`, any POVM effect `0 ≤ M ≤ I` accepting every product witness with probability at
most `σ ∈ [0, 1]`, and any two unit `k`-partite pure states `φ₁, φ₂`,
`Re Tr(M_HM (|φ₁⟩⟨φ₁| ⊗ |φ₂⟩⟨φ₂|)) ≤ 1 - (1 - σ)² / 4`. -/
theorem hm_soundness_pure {k : ℕ} (hk : 1 ≤ k) {ι : Fin k → Type*}
    [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)]
    {M : Matrix (∀ i, ι i) (∀ i, ι i) ℂ} (hM0 : M.PosSemidef) (hM1 : (1 - M).PosSemidef)
    {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1)
    (hsound : ∀ v : ∀ i : Fin k, EuclideanSpace ℂ (ι i),
      (∀ i, ‖v i‖ = 1) → (M * pureState (multiProdState v)).trace.re ≤ σ)
    {φ₁ φ₂ : EuclideanSpace ℂ (∀ i, ι i)} (hφ₁ : ‖φ₁‖ = 1) (hφ₂ : ‖φ₂‖ = 1) :
    (hmAcceptOperator M * kroneckerMap (· * ·) (pureState φ₁) (pureState φ₂)).trace.re ≤
      1 - (1 - σ) ^ 2 / 4 := by
  have hex := hm_soundness_exact_curve_pure hk hM0 hM1 hsound hφ₁ hφ₂
  dsimp only at hex
  set ε₁ := 1 - productOverlap φ₁ with hε₁_def
  set ε₂ := 1 - productOverlap φ₂ with hε₂_def
  have hε₁0 : 0 ≤ ε₁ := by linarith [productOverlap_le_one hφ₁]
  have hε₂0 : 0 ≤ ε₂ := by linarith [productOverlap_le_one hφ₂]
  have hε₁1 : ε₁ ≤ 1 := by linarith [productOverlap_pos hφ₁]
  have hε₂1 : ε₂ ≤ 1 := by linarith [productOverlap_pos hφ₂]
  set εbar := (ε₁ + ε₂) / 2 with hεbar_def
  have hεbar0 : 0 ≤ εbar := by linarith
  have hR : εbar / 2 ≤ (exactRejectionCurve ε₁ + exactRejectionCurve ε₂) / 2 := by
    have h1 := exactRejectionCurve_ge_half_mul hε₁1
    have h2 := exactRejectionCurve_ge_half_mul hε₂1
    linarith
  -- Concavity of `√·`: `(√ε₁ + √ε₂) / 2 ≤ √((ε₁ + ε₂) / 2)`.
  have hsqrt_conc : (Real.sqrt ε₁ + Real.sqrt ε₂) / 2 ≤ Real.sqrt εbar := by
    have hsq : ((Real.sqrt ε₁ + Real.sqrt ε₂) / 2) ^ 2 ≤ εbar := by
      have hdiff := sq_nonneg (Real.sqrt ε₁ - Real.sqrt ε₂)
      nlinarith [Real.sq_sqrt hε₁0, Real.sq_sqrt hε₂0]
    have hle := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (by positivity)] at hle
  have hmin_le : min 1 (σ + (Real.sqrt ε₁ + Real.sqrt ε₂) / 2) ≤ min 1 (σ + Real.sqrt εbar) :=
    min_le_min_left 1 (by linarith)
  have hopt : (1 / 2 : ℝ) * (1 - εbar / 2 + min 1 (σ + Real.sqrt εbar)) ≤ 1 - (1 - σ) ^ 2 / 4 := by
    set a := 1 - σ with ha_def
    have ha0 : 0 ≤ a := by linarith
    have ha1 : a ≤ 1 := by linarith
    by_cases hcase : a ^ 2 ≤ εbar
    · have h1 : min 1 (σ + Real.sqrt εbar) ≤ 1 := min_le_left _ _
      linarith
    · push Not at hcase
      have h2 : min 1 (σ + Real.sqrt εbar) ≤ σ + Real.sqrt εbar := min_le_right _ _
      set u := Real.sqrt εbar with hu_def
      have hu0 : 0 ≤ u := Real.sqrt_nonneg _
      have hu_le : u ≤ a := by
        have h := Real.sqrt_le_sqrt hcase.le
        rwa [Real.sqrt_sq ha0] at h
      have hu_sq : u ^ 2 = εbar := Real.sq_sqrt hεbar0
      -- `u / 2 - u² / 4 ≤ a / 2 - a² / 4` since `(a - u) * (2 - (a + u)) ≥ 0`.
      have hmono : u / 2 - u ^ 2 / 4 ≤ a / 2 - a ^ 2 / 4 := by
        nlinarith [mul_nonneg (show 0 ≤ a - u by linarith) (show 0 ≤ 2 - (a + u) by linarith)]
      linarith
  linarith

/-- **Proposition (`prop:hm-improved-parameter`, mixed-state soundness)**: for every `k ≥ 1`,
every measurement effect `0 ≤ M ≤ I` with product-state soundness `σ ∈ [0, 1]`, and EVERY pair
of unentangled mixed Merlin states `ρ₁, ρ₂` (`IsDensityMatrix ρ₁`, `IsDensityMatrix ρ₂`),
`Re Tr(M_HM (ρ₁ ⊗ ρ₂)) ≤ 1 - (1 - σ)² / 4`. -/
theorem hm_soundness_mixed {k : ℕ} (hk : 1 ≤ k) {ι : Fin k → Type*}
    [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)]
    {M : Matrix (∀ i, ι i) (∀ i, ι i) ℂ} (hM0 : M.PosSemidef) (hM1 : (1 - M).PosSemidef)
    {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1)
    (hsound : ∀ v : ∀ i : Fin k, EuclideanSpace ℂ (ι i),
      (∀ i, ‖v i‖ = 1) → (M * pureState (multiProdState v)).trace.re ≤ σ)
    {ρ₁ ρ₂ : Matrix (∀ i, ι i) (∀ i, ι i) ℂ}
    (hρ₁ : IsDensityMatrix ρ₁) (hρ₂ : IsDensityMatrix ρ₂) :
    (hmAcceptOperator M * kroneckerMap (· * ·) ρ₁ ρ₂).trace.re ≤ 1 - (1 - σ) ^ 2 / 4 := by
  obtain ⟨lam₁, u₁, hlam₁_nn, hlam₁_sum, hu₁, rfl⟩ := exists_densityMatrix_pureState_decomp hρ₁
  obtain ⟨lam₂, u₂, hlam₂_nn, hlam₂_sum, hu₂, rfl⟩ := exists_densityMatrix_pureState_decomp hρ₂
  have hlin :
      (hmAcceptOperator M *
          kroneckerMap (· * ·) (∑ i, ((lam₁ i : ℝ) : ℂ) • pureState (u₁ i))
            (∑ j, ((lam₂ j : ℝ) : ℂ) • pureState (u₂ j))).trace.re =
      ∑ i, ∑ j, lam₁ i * lam₂ j *
        (hmAcceptOperator M *
          kroneckerMap (· * ·) (pureState (u₁ i)) (pureState (u₂ j))).trace.re := by
    have hkr :
        kroneckerMap (· * ·) (∑ i, ((lam₁ i : ℝ) : ℂ) • pureState (u₁ i))
            (∑ j, ((lam₂ j : ℝ) : ℂ) • pureState (u₂ j)) =
        ∑ i, ∑ j, (((lam₁ i * lam₂ j : ℝ) : ℂ)) •
          kroneckerMap (· * ·) (pureState (u₁ i)) (pureState (u₂ j)) := by
      ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
      simp only [kroneckerMap_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
        Complex.ofReal_mul]
      rw [sum_mul]
      refine sum_congr rfl fun i _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun j _ => by ring
    rw [hkr, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
  rw [hlin]
  calc
    ∑ i, ∑ j, lam₁ i * lam₂ j *
        (hmAcceptOperator M *
          kroneckerMap (· * ·) (pureState (u₁ i)) (pureState (u₂ j))).trace.re
      ≤ ∑ i, ∑ j, lam₁ i * lam₂ j * (1 - (1 - σ) ^ 2 / 4) := by
          refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
          exact mul_le_mul_of_nonneg_left
            (hm_soundness_pure hk hM0 hM1 hσ0 hσ1 hsound (hu₁ i) (hu₂ j))
            (mul_nonneg (hlam₁_nn i) (hlam₂_nn j))
    _ = (∑ i, lam₁ i) * (∑ j, lam₂ j) * (1 - (1 - σ) ^ 2 / 4) := by
          simp_rw [← sum_mul, ← mul_sum]
          rw [← sum_mul]
    _ = 1 - (1 - σ) ^ 2 / 4 := by rw [hlam₁_sum, hlam₂_sum]; ring

/-- **Proposition (`prop:hm-improved-parameter`, completeness)**: if a product unit witness
`v₁ ⊗ ⋯ ⊗ v_k` is accepted by `M` with probability at least `c`, then sending two copies of that
product witness is accepted by `M_HM` with probability at least `c* = (1 + c) / 2`. -/
theorem hm_completeness_pure {k : ℕ} {ι : Fin k → Type*}
    [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)]
    (M : Matrix (∀ i, ι i) (∀ i, ι i) ℂ) {c : ℝ}
    {v : ∀ i : Fin k, EuclideanSpace ℂ (ι i)} (hv : ∀ i, ‖v i‖ = 1)
    (hcomp : c ≤ (M * pureState (multiProdState v)).trace.re) :
    (1 + c) / 2 ≤
      (hmAcceptOperator M *
        kroneckerMap (· * ·) (pureState (multiProdState v))
          (pureState (multiProdState v))).trace.re := by
  have hnorm : ‖multiProdState v‖ = 1 := norm_multiProdState_of_unit hv
  rw [re_trace_hmAcceptOperator_pureState M hnorm hnorm]
  have hpt : productTestProbTwo (multiProdState v) (multiProdState v) = 1 := by
    have hfix : productTestProj ι (prodState (multiProdState v) (multiProdState v)) =
        prodState (multiProdState v) (multiProdState v) := by
      ext ⟨x, y⟩
      rw [productTestProj_apply]
      have hterm (S : Finset (Fin k)) :
          (prodState (multiProdState v) (multiProdState v)).ofLp
              (swapSubset S x y, swapSubset S y x) =
            (prodState (multiProdState v) (multiProdState v)).ofLp (x, y) := by
        simp only [prodState_apply, multiProdState_apply, ← Finset.prod_mul_distrib]
        refine prod_congr rfl fun i _ => ?_
        by_cases hi : i ∈ S <;> simp [swapSubset_apply, hi, mul_comm]
      simp_rw [hterm, sum_const, card_univ, Fintype.card_finset, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_pow, Nat.cast_ofNat]
      rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ (show (2 : ℂ) ≠ 0 by norm_num), one_pow, one_mul]
    rw [productTestProbTwo_eq_norm_sq, hfix, norm_prodState, hnorm]
    norm_num
  linarith

/-- **Remark 7.1 (Collapse constants, part 1)**: when `σ = 1 - 1 / q`, the improved soundness is
`σ* = 1 - 1 / (4 q²)`. -/
theorem hm_soundness_inv_q {q : ℝ} (hq : q ≠ 0) :
    1 - (1 - (1 - 1 / q)) ^ 2 / 4 = 1 - 1 / (4 * q ^ 2) := by
  field_simp [hq]
  ring

/-- **Remark 7.1 (Collapse constants, part 2)**: in the non-perfect-completeness branch where
preliminary amplification gives soundness `σ = 1 - 1 / (3 q)`, the conversion yields soundness
`σ* = 1 - 1 / (36 q²)`. -/
theorem hm_soundness_nonperfect_completeness {q : ℝ} (hq : q ≠ 0) :
    1 - (1 - (1 - 1 / (3 * q))) ^ 2 / 4 = 1 - 1 / (36 * q ^ 2) := by
  field_simp [hq]
  ring

/-- **Remark 7.2 (mixed-state exact-curve soundness bound)**: retaining the full exact rejection
curve `R(ε) = (1 - s(1 - ε)) / 2` bounds the mixed-state soundness by the supremum over
`0 ≤ ε₁, ε₂ ≤ 1`. -/
theorem hm_soundness_exact_curve_mixed {k : ℕ} (hk : 1 ≤ k) {ι : Fin k → Type*}
    [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)]
    {M : Matrix (∀ i, ι i) (∀ i, ι i) ℂ} (hM0 : M.PosSemidef) (hM1 : (1 - M).PosSemidef)
    {σ : ℝ}
    (hsound : ∀ v : ∀ i : Fin k, EuclideanSpace ℂ (ι i),
      (∀ i, ‖v i‖ = 1) → (M * pureState (multiProdState v)).trace.re ≤ σ)
    {ρ₁ ρ₂ : Matrix (∀ i, ι i) (∀ i, ι i) ℂ}
    (hρ₁ : IsDensityMatrix ρ₁) (hρ₂ : IsDensityMatrix ρ₂) :
    (hmAcceptOperator M * kroneckerMap (· * ·) ρ₁ ρ₂).trace.re ≤
      sSup { r : ℝ | ∃ ε₁ ∈ Set.Icc (0 : ℝ) 1, ∃ ε₂ ∈ Set.Icc (0 : ℝ) 1,
        r = (1 / 2 : ℝ) * (1 - (exactRejectionCurve ε₁ + exactRejectionCurve ε₂) / 2 +
          min 1 (σ + (Real.sqrt ε₁ + Real.sqrt ε₂) / 2)) } := by
  have hbdd : BddAbove { r : ℝ | ∃ ε₁ ∈ Set.Icc (0 : ℝ) 1, ∃ ε₂ ∈ Set.Icc (0 : ℝ) 1,
      r = (1 / 2 : ℝ) * (1 - (exactRejectionCurve ε₁ + exactRejectionCurve ε₂) / 2 +
        min 1 (σ + (Real.sqrt ε₁ + Real.sqrt ε₂) / 2)) } := by
    refine ⟨1, ?_⟩
    rintro r ⟨ε₁, hε₁, ε₂, hε₂, rfl⟩
    have hR1 : 0 ≤ exactRejectionCurve ε₁ := by
      have h := exactRejectionCurve_ge_half_mul hε₁.2
      linarith [hε₁.1]
    have hR2 : 0 ≤ exactRejectionCurve ε₂ := by
      have h := exactRejectionCurve_ge_half_mul hε₂.2
      linarith [hε₂.1]
    have hmin : min 1 (σ + (Real.sqrt ε₁ + Real.sqrt ε₂) / 2) ≤ 1 := min_le_left _ _
    linarith
  obtain ⟨lam₁, u₁, hlam₁_nn, hlam₁_sum, hu₁, rfl⟩ := exists_densityMatrix_pureState_decomp hρ₁
  obtain ⟨lam₂, u₂, hlam₂_nn, hlam₂_sum, hu₂, rfl⟩ := exists_densityMatrix_pureState_decomp hρ₂
  have hlin :
      (hmAcceptOperator M *
          kroneckerMap (· * ·) (∑ i, ((lam₁ i : ℝ) : ℂ) • pureState (u₁ i))
            (∑ j, ((lam₂ j : ℝ) : ℂ) • pureState (u₂ j))).trace.re =
      ∑ i, ∑ j, lam₁ i * lam₂ j *
        (hmAcceptOperator M *
          kroneckerMap (· * ·) (pureState (u₁ i)) (pureState (u₂ j))).trace.re := by
    have hkr :
        kroneckerMap (· * ·) (∑ i, ((lam₁ i : ℝ) : ℂ) • pureState (u₁ i))
            (∑ j, ((lam₂ j : ℝ) : ℂ) • pureState (u₂ j)) =
        ∑ i, ∑ j, (((lam₁ i * lam₂ j : ℝ) : ℂ)) •
          kroneckerMap (· * ·) (pureState (u₁ i)) (pureState (u₂ j)) := by
      ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
      simp only [kroneckerMap_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
        Complex.ofReal_mul]
      rw [sum_mul]
      refine sum_congr rfl fun i _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun j _ => by ring
    rw [hkr, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
  rw [hlin]
  set S := sSup { r : ℝ | ∃ ε₁ ∈ Set.Icc (0 : ℝ) 1, ∃ ε₂ ∈ Set.Icc (0 : ℝ) 1,
      r = (1 / 2 : ℝ) * (1 - (exactRejectionCurve ε₁ + exactRejectionCurve ε₂) / 2 +
        min 1 (σ + (Real.sqrt ε₁ + Real.sqrt ε₂) / 2)) }
  calc
    ∑ i, ∑ j, lam₁ i * lam₂ j *
        (hmAcceptOperator M *
          kroneckerMap (· * ·) (pureState (u₁ i)) (pureState (u₂ j))).trace.re
      ≤ ∑ i, ∑ j, lam₁ i * lam₂ j * S := by
          refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
          refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hlam₁_nn i) (hlam₂_nn j))
          have hex := hm_soundness_exact_curve_pure hk hM0 hM1 hsound (hu₁ i) (hu₂ j)
          dsimp only at hex
          refine hex.trans (le_csSup hbdd ?_)
          exact ⟨1 - productOverlap (u₁ i),
            ⟨by linarith [productOverlap_le_one (hu₁ i)],
              by linarith [productOverlap_pos (hu₁ i)]⟩,
            1 - productOverlap (u₂ j),
            ⟨by linarith [productOverlap_le_one (hu₂ j)],
              by linarith [productOverlap_pos (hu₂ j)]⟩, rfl⟩
    _ = (∑ i, lam₁ i) * (∑ j, lam₂ j) * S := by
          simp_rw [← sum_mul, ← mul_sum]
          rw [← sum_mul]
    _ = S := by rw [hlam₁_sum, hlam₂_sum]; ring

end Papers.arxiv_2607_21477

end
