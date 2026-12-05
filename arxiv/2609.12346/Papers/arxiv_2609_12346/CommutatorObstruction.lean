module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Honghao Fu, Nengkun Yu, Tianrun Zhao, "The
   Low-Individual-Degree Test Without the Diagonal-Lines Test Is Not Quantum-Sound",
   arXiv:2609.12346, https://arxiv.org/abs/2609.12346. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.PCP.TwoProverGame.LowIndividualDegree.BoundedPolynomial
public import Mathlib.Algebra.BigOperators.Expect
public import Papers.arxiv_2609_12346.WeylMeasurements
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic.NoncommRing

/-!
# Exact Commutator Calculation and Obstruction to Global Quantum Soundness

This module formalizes Section 6 of `arXiv:2609.12346` (`FormalLargeQ.tex`), computing the exact
state-dependent pointwise commutator `Γ(u, v)` (Theorem 2) and its uniform expectation
`𝔼_{u, v} Γ(u, v) = 2 (1 - 1/q)^3` (Corollary 1), proving the general commutator obstruction to
consistency with any global function-valued projective measurement (Theorem 3, including its
specialization to low-individual-degree polynomials), and establishing the uniform `1 - 1/54`
constant separation across all odd primes `q` (Corollary 2).

## Main definitions

* `maxEntangledLeftVec`: the state vector `(M ⊗ I)|Φ⟩ ∈ ℋ ⊗ ℋ`.
* `pointwiseCommutator`: `Γ(u, v) := ∑_{a, b ∈ 𝔽_q} ‖([A_a^u, A_b^v] ⊗ I)|Φ⟩‖^2`
  (`FormalLargeQ.tex:1260-1264`).
* `globalConsistency`: average point-consistency
  `𝔼_{u ∼ 𝔽_q^2} ∑_{a ∈ 𝔽_q} ∑_{g : g(u) = a} Re ⟨Φ| A_a^u ⊗ G_g |Φ⟩` (`FormalLargeQ.tex:480-484`).

## Main results

* `pointwiseCommutator_eq` (`FormalLargeQ.tex`, Theorem 2, `thm:exact-pointwise-commutator`).
* `expect_pointwiseCommutator` (`FormalLargeQ.tex`, Corollary 1, `cor:exact-average-commutator`).
* `global_measurement_obstruction` and `boundedPolynomial_measurement_obstruction`
  (`FormalLargeQ.tex`, Theorem 3, `thm:global-measurement-obstruction`).
* `explicit_constant_separation` (`FormalLargeQ.tex`, Corollary 2).
-/

public section

namespace Papers.arxiv_2609_12346

open Cslib.PCP.LowIndividualDegree Cslib.Quantum Matrix Finset
open scoped BigOperators Kronecker MatrixOrder ComplexOrder

/-! ### Bipartite vector norms on the maximally entangled state -/

/-- Action `(M ⊗ I)|Φ⟩` of a left operator `M` on the maximally entangled state `|Φ⟩`
(`FormalLargeQ.tex:1263, 1477`). -/
noncomputable def maxEntangledLeftVec {q : ℕ} [NeZero q]
    (M : Matrix (BasisIdx q) (BasisIdx q) ℂ) :
    EuclideanSpace ℂ (BasisIdx q × BasisIdx q) :=
  WithLp.toLp 2 (((M ⊗ₖ (1 : Matrix (BasisIdx q) (BasisIdx q) ℂ)) *ᵥ (maxEntangledState q).ofLp))

/-- State-dependent pointwise commutator functional
`Γ(u, v) := ∑_{a, b ∈ 𝔽_q} ‖([A_a^u, A_b^v] ⊗ I)|Φ⟩‖^2` (`FormalLargeQ.tex:1260-1264`). -/
noncomputable def pointwiseCommutator {q : ℕ} [NeZero q] (u v : Point (ZMod q) 2) : ℝ :=
  ∑ a : ZMod q, ∑ b : ZMod q,
    ‖maxEntangledLeftVec (pointProj u a * pointProj v b - pointProj v b * pointProj u a)‖ ^ 2

theorem pointwiseCommutator_nonneg {q : ℕ} [NeZero q] (u v : Point (ZMod q) 2) :
    0 ≤ pointwiseCommutator u v :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

@[simp]
theorem maxEntangledLeftVec_zero {q : ℕ} [NeZero q] :
    maxEntangledLeftVec (0 : Matrix (BasisIdx q) (BasisIdx q) ℂ) = 0 := by
  ext ⟨i, j⟩
  simp [maxEntangledLeftVec]

theorem maxEntangledLeftVec_add {q : ℕ} [NeZero q]
    (M N : Matrix (BasisIdx q) (BasisIdx q) ℂ) :
    maxEntangledLeftVec (M + N) = maxEntangledLeftVec M + maxEntangledLeftVec N := by
  have hkr : (M + N) ⊗ₖ (1 : Matrix (BasisIdx q) (BasisIdx q) ℂ) =
      M ⊗ₖ (1 : Matrix (BasisIdx q) (BasisIdx q) ℂ) +
        N ⊗ₖ (1 : Matrix (BasisIdx q) (BasisIdx q) ℂ) := by
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    simp [add_mul]
  ext p
  change (((M + N) ⊗ₖ (1 : Matrix (BasisIdx q) (BasisIdx q) ℂ)) *ᵥ
    (maxEntangledState q).ofLp) p = _
  rw [hkr, Matrix.add_mulVec]
  rfl

theorem maxEntangledLeftVec_sub {q : ℕ} [NeZero q]
    (M N : Matrix (BasisIdx q) (BasisIdx q) ℂ) :
    maxEntangledLeftVec (M - N) = maxEntangledLeftVec M - maxEntangledLeftVec N := by
  have hkr : (M - N) ⊗ₖ (1 : Matrix (BasisIdx q) (BasisIdx q) ℂ) =
      M ⊗ₖ (1 : Matrix (BasisIdx q) (BasisIdx q) ℂ) -
        N ⊗ₖ (1 : Matrix (BasisIdx q) (BasisIdx q) ℂ) := by
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    simp [sub_mul]
  ext p
  change (((M - N) ⊗ₖ (1 : Matrix (BasisIdx q) (BasisIdx q) ℂ)) *ᵥ
    (maxEntangledState q).ofLp) p = _
  rw [hkr, Matrix.sub_mulVec]
  rfl

/-- Norm-squared trace identity `‖(M ⊗ I)|Φ⟩‖^2 = (1 / dim ℋ) Re Tr(M† M)`
(`FormalLargeQ.tex:1477-1478`). -/
theorem norm_maxEntangledLeftVec_sq {q : ℕ} [NeZero q]
    (M : Matrix (BasisIdx q) (BasisIdx q) ℂ) :
    ‖maxEntangledLeftVec M‖ ^ 2 =
      ((Fintype.card (BasisIdx q) : ℂ)⁻¹ * (Mᴴ * M).trace).re := by
  have hnorm : ‖maxEntangledLeftVec M‖ ^ 2 =
      (star (maxEntangledLeftVec M).ofLp ⬝ᵥ (maxEntangledLeftVec M).ofLp).re := by
    rw [EuclideanSpace.norm_sq_eq, dotProduct, Complex.re_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Pi.star_apply, mul_comm, Complex.star_def, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  rw [hnorm]
  congr 1
  dsimp only [maxEntangledLeftVec]
  rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
    ← Matrix.dotProduct_mulVec, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul, Matrix.mul_one, maxEntangledState_kronecker_eq_trace,
    Matrix.transpose_one, Matrix.mul_one]

/-! ### Section 6.1: Exact pointwise and averaged commutator (Theorem 2 & Corollary 1) -/

/-- Weyl braiding along two point labels (`FormalLargeQ.tex:1340-1343`):
`W(t w(v)) W(s w(u)) = ω^{-s t ⟨w(u), w(v)⟩} W(s w(u)) W(t w(v))`. -/
theorem weylOp_smul_braid {q : ℕ} [Fact q.Prime] (hq : Odd q)
    (u v : Point (ZMod q) 2) (s t : ZMod q) :
    weylOp (t • pointLabel v) * weylOp (s • pointLabel u) =
      ZMod.stdAddChar (-(s * t * symplecticForm (pointLabel u) (pointLabel v))) •
        (weylOp (s • pointLabel u) * weylOp (t • pointLabel v)) := by
  have h2 : (2 : ZMod q) * (2 : ZMod q)⁻¹ = 1 := mul_inv_cancel₀ (two_ne_zero_zmod hq)
  rw [weylOp_mul hq, weylOp_mul hq, smul_smul, ← ZMod.stdAddChar.map_add_eq_mul,
    add_comm (t • pointLabel v)]
  congr 2
  rw [symplecticForm_smul_left, symplecticForm_smul_right,
    symplecticForm_smul_left, symplecticForm_smul_right,
    symplecticForm_skew (pointLabel u) (pointLabel v)]
  linear_combination -(s * t * symplecticForm (pointLabel u) (pointLabel v)) * h2

/-- When `⟨w(u), w(v)⟩ ≠ 0`, linear combinations `s w(u) + t w(v)` determine `(s, t)` uniquely
(`FormalLargeQ.tex:1365-1370`). -/
theorem smul_pointLabel_add_inj {q : ℕ} [Fact q.Prime] {u v : Point (ZMod q) 2}
    (hc : symplecticForm (pointLabel u) (pointLabel v) ≠ 0)
    {s t s' t' : ZMod q}
    (h : s • pointLabel u + t • pointLabel v = s' • pointLabel u + t' • pointLabel v) :
    s = s' ∧ t = t' := by
  have hs : s = s' := by
    have h1 := congrArg (fun x ↦ symplecticForm x (pointLabel v)) h
    simp only [symplecticForm_add_left, symplecticForm_smul_left, symplecticForm_self,
      mul_zero, add_zero] at h1
    exact mul_right_cancel₀ hc h1
  have ht : t = t' := by
    have h2 := congrArg (fun x ↦ symplecticForm (pointLabel u) x) h
    simp only [symplecticForm_add_right, symplecticForm_smul_right, symplecticForm_self,
      mul_zero, zero_add] at h2
    exact mul_right_cancel₀ hc h2
  exact ⟨hs, ht⟩

/-- Character chord-length sum `∑_{z ∈ 𝔽_q} |1 - ω^z|^2 = 2q` (`FormalLargeQ.tex:1399-1402`). -/
theorem sum_norm_one_sub_stdAddChar_sq {q : ℕ} [Fact q.Prime] :
    (∑ z : ZMod q, ‖(1 : ℂ) - ZMod.stdAddChar z‖ ^ 2) = 2 * (q : ℝ) := by
  have hterm (z : ZMod q) :
      ‖(1 : ℂ) - ZMod.stdAddChar z‖ ^ 2 = 2 - 2 * (ZMod.stdAddChar z).re := by
    have hn : Complex.normSq (ZMod.stdAddChar z) = 1 := by
      rw [Complex.normSq_eq_norm_sq, norm_stdAddChar, one_pow]
    rw [← Complex.normSq_eq_norm_sq]
    simp only [Complex.normSq_apply] at hn ⊢
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, zero_sub]
    linear_combination hn
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul,
    ← Finset.mul_sum, ← Complex.re_sum, sum_stdAddChar, Complex.zero_re]
  ring

/-- Double character-chord sum `∑_{s, t ∈ 𝔽_q} |1 - ω^{-s t c}|^2 = 2 q (q - 1)` for `c ≠ 0`
(`FormalLargeQ.tex:1405-1406`). -/
theorem sum_double_norm_one_sub_stdAddChar_sq {q : ℕ} [Fact q.Prime] {c : ZMod q} (hc : c ≠ 0) :
    (∑ s : ZMod q, ∑ t : ZMod q, ‖(1 : ℂ) - ZMod.stdAddChar (-(s * t * c))‖ ^ 2) =
      2 * (q : ℝ) * ((q : ℝ) - 1) := by
  have hp : q.Prime := Fact.out
  have hs0 : (∑ t : ZMod q, ‖(1 : ℂ) - ZMod.stdAddChar (-((0 : ZMod q) * t * c))‖ ^ 2) = 0 := by
    simp
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : ZMod q)), hs0, zero_add]
  have hinner : ∀ s ∈ Finset.univ.erase (0 : ZMod q),
      (∑ t : ZMod q, ‖(1 : ℂ) - ZMod.stdAddChar (-(s * t * c))‖ ^ 2) = 2 * (q : ℝ) := by
    intro s hs
    have hs_ne : s ≠ 0 := (Finset.mem_erase.mp hs).1
    have hsc : -(s * c) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero hs_ne hc)
    have hbij : (∑ t : ZMod q, ‖(1 : ℂ) - ZMod.stdAddChar (-(s * t * c))‖ ^ 2) =
        ∑ z : ZMod q, ‖(1 : ℂ) - ZMod.stdAddChar z‖ ^ 2 :=
      Fintype.sum_equiv (Equiv.mulRight₀ (-(s * c)) hsc)
        (fun t ↦ ‖(1 : ℂ) - ZMod.stdAddChar (-(s * t * c))‖ ^ 2)
        (fun z ↦ ‖(1 : ℂ) - ZMod.stdAddChar z‖ ^ 2)
        (fun t ↦ by simp only [Equiv.mulRight₀_apply]; congr 4; ring)
    rw [hbij, sum_norm_one_sub_stdAddChar_sq]
  rw [Finset.sum_congr rfl hinner, Finset.sum_const,
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card, nsmul_eq_mul,
    Nat.cast_sub hp.pos, Nat.cast_one]
  ring

/-- **Exact pointwise commutator** (`FormalLargeQ.tex:1323-1335`, Theorem 2):
for `u, v ∈ 𝔽_q^2` and `c(u, v) := ⟨w(u), w(v)⟩`, `Γ(u, v) = 0` when `c(u, v) = 0` and
`Γ(u, v) = 2(q - 1)/q` when `c(u, v) ≠ 0`. -/
theorem pointwiseCommutator_eq {q : ℕ} [Fact q.Prime] (hq : Odd q)
    (u v : Point (ZMod q) 2) :
    pointwiseCommutator u v =
      if symplecticForm (pointLabel u) (pointLabel v) = 0 then 0
      else 2 * ((q : ℝ) - 1) / (q : ℝ) := by
  set c : ZMod q := symplecticForm (pointLabel u) (pointLabel v)
  by_cases hc : c = 0
  · simp only [hc, ↓reduceIte, pointwiseCommutator]
    refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_
    have hcomm : pointProj u a * pointProj v b = pointProj v b * pointProj u a := by
      rw [pointProj_eq_sum u a, pointProj_eq_sum v b]
      simp only [smul_mul_smul_comm, Finset.sum_mul, Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
      rw [weylOp_smul_braid hq u v s t, show symplecticForm (pointLabel u) (pointLabel v) =
        0 from hc,
        mul_zero, neg_zero, ZMod.stdAddChar.map_zero_eq_one, one_smul, mul_comm (ZMod.stdAddChar _)]
    rw [hcomm, sub_self, maxEntangledLeftVec_zero, norm_zero, sq, mul_zero]
  · simp only [hc, ↓reduceIte, pointwiseCommutator]
    have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : q.Prime).ne_zero
    have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : q.Prime).ne_zero
    -- Evaluate ‖([A_a^u, A_b^v] ⊗ I)|Φ⟩‖^2 = 2(q - 1)/q^3 for each pair (a, b)
    have hpair (a b : ZMod q) :
        ‖maxEntangledLeftVec
            (pointProj u a * pointProj v b - pointProj v b * pointProj u a)‖ ^ 2 =
          2 * ((q : ℝ) - 1) / (q : ℝ) ^ 3 := by
      let U : ZMod q × ZMod q → Matrix (BasisIdx q) (BasisIdx q) ℂ :=
        fun p ↦ weylOp (p.1 • pointLabel u) * weylOp (p.2 • pointLabel v)
      let α : ZMod q × ZMod q → ℂ :=
        fun p ↦ ZMod.stdAddChar (-(p.1 * a + p.2 * b)) *
          (1 - ZMod.stdAddChar (-(p.1 * p.2 * c)))
      -- Step 1: trace orthogonality of U_{s, t}
      have hU_orth (p p' : ZMod q × ZMod q) :
          (Fintype.card (BasisIdx q) : ℂ)⁻¹ * ((U p)ᴴ * U p').trace =
            if p = p' then 1 else 0 := by
        have hUp (x : ZMod q × ZMod q) :
            U x = ZMod.stdAddChar ((2 : ZMod q)⁻¹ * (x.1 * x.2 * c)) •
              weylOp (x.1 • pointLabel u + x.2 • pointLabel v) := by
          dsimp only [U]
          rw [weylOp_mul hq, symplecticForm_smul_left, symplecticForm_smul_right]
          congr 2
          ring
        rw [hUp p, hUp p', conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
          smul_smul, Matrix.trace_smul, smul_eq_mul,
          mul_left_comm (Fintype.card (BasisIdx q) : ℂ)⁻¹,
          weylOp_trace_orthogonality hq]
        by_cases hpp : p = p'
        · subst hpp
          have hexp :
              star (ZMod.stdAddChar ((2 : ZMod q)⁻¹ * (p.1 * p.2 * c))) *
                ZMod.stdAddChar ((2 : ZMod q)⁻¹ * (p.1 * p.2 * c)) = 1 := by
            rw [star_stdAddChar, ← ZMod.stdAddChar.map_add_eq_mul, neg_add_cancel,
              ZMod.stdAddChar.map_zero_eq_one]
          simp only [↓reduceIte, mul_one]
          exact hexp
        · have hw_ne : p.1 • pointLabel u + p.2 • pointLabel v ≠
              p'.1 • pointLabel u + p'.2 • pointLabel v := by
            intro heq
            have ⟨hs, ht⟩ := smul_pointLabel_add_inj hc heq
            exact hpp (Prod.ext hs ht)
          simp [hpp, hw_ne]
      -- Step 2: expand commutator [A_a^u, A_b^v] in the U_{s, t} basis
      have hcomm :
          pointProj u a * pointProj v b - pointProj v b * pointProj u a =
            ((q : ℂ) ^ 2)⁻¹ • ∑ p : ZMod q × ZMod q, α p • U p := by
        rw [pointProj_eq_sum u a, pointProj_eq_sum v b, smul_mul_smul_comm, smul_mul_smul_comm,
          ← mul_inv, ← sq, ← smul_sub]
        congr 1
        simp only [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
          (f := fun t s ↦ (ZMod.stdAddChar (-(s * a)) • weylOp (s • pointLabel u)) *
            (ZMod.stdAddChar (-(t * b)) • weylOp (t • pointLabel v))),
          ← Finset.sum_sub_distrib, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        dsimp only [α, U]
        rw [smul_mul_smul_comm, smul_mul_smul_comm, weylOp_smul_braid hq u v s t,
          smul_smul, ← sub_smul, ← ZMod.stdAddChar.map_add_eq_mul,
          ← ZMod.stdAddChar.map_add_eq_mul]
        congr 1
        have hph : -(s * a) + -(t * b) = -(s * a + t * b) := by ring
        have hph' : -(t * b) + -(s * a) = -(s * a + t * b) := by ring
        rw [hph, hph']
        ring
      -- Step 3: apply norm-trace formula and orthogonality
      rw [norm_maxEntangledLeftVec_sq, hcomm]
      have hprod_sum :
          (((q : ℂ) ^ 2)⁻¹ • ∑ p : ZMod q × ZMod q, α p • U p)ᴴ *
            (((q : ℂ) ^ 2)⁻¹ • ∑ p' : ZMod q × ZMod q, α p' • U p') =
          ((q : ℂ) ^ 4)⁻¹ • ∑ p : ZMod q × ZMod q, ∑ p' : ZMod q × ZMod q,
            (star (α p) * α p') • ((U p)ᴴ * U p') := by
        rw [conjTranspose_smul, smul_mul_smul_comm]
        have hq4 : star (((q : ℂ) ^ 2)⁻¹) * ((q : ℂ) ^ 2)⁻¹ = ((q : ℂ) ^ 4)⁻¹ := by
          simp only [star_inv₀, star_pow, star_natCast]
          field_simp
        rw [hq4]
        congr 1
        rw [conjTranspose_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p' _ ↦ ?_
        rw [conjTranspose_smul, smul_mul_smul_comm]
      rw [hprod_sum, Matrix.trace_smul, Matrix.trace_sum, smul_eq_mul,
        mul_left_comm (Fintype.card (BasisIdx q) : ℂ)⁻¹, Finset.mul_sum]
      have hinner_orth (p : ZMod q × ZMod q) :
          (Fintype.card (BasisIdx q) : ℂ)⁻¹ *
            (∑ p' : ZMod q × ZMod q, (star (α p) * α p') • ((U p)ᴴ * U p')).trace =
          ((‖α p‖ ^ 2 : ℝ) : ℂ) := by
        rw [Matrix.trace_sum, Finset.mul_sum, Finset.sum_eq_single p]
        · rw [Matrix.trace_smul, smul_eq_mul, mul_left_comm, hU_orth p p]
          simp only [↓reduceIte, mul_one]
          rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        · intro p' _ hp'
          rw [Matrix.trace_smul, smul_eq_mul, mul_left_comm, hU_orth p p']
          simp [hp'.symm]
        · intro hnot
          exact absurd (Finset.mem_univ p) hnot
      simp_rw [hinner_orth]
      have hα_norm (p : ZMod q × ZMod q) :
          ‖α p‖ ^ 2 = ‖(1 : ℂ) - ZMod.stdAddChar (-(p.1 * p.2 * c))‖ ^ 2 := by
        dsimp only [α]
        rw [norm_mul, norm_stdAddChar, one_mul]
      have hre :
          (((q : ℂ) ^ 4)⁻¹ * ∑ x : ZMod q × ZMod q, ((‖α x‖ ^ 2 : ℝ) : ℂ)).re =
            ((q : ℝ) ^ 4)⁻¹ * ∑ s : ZMod q, ∑ t : ZMod q,
              ‖(1 : ℂ) - ZMod.stdAddChar (-(s * t * c))‖ ^ 2 := by
        rw [← Complex.ofReal_sum, ← Complex.ofReal_natCast, ← Complex.ofReal_pow,
          ← Complex.ofReal_inv, ← Complex.ofReal_mul, Complex.ofReal_re,
          Fintype.sum_prod_type]
        congr 1
        refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun t _ ↦ hα_norm (s, t)
      rw [hre, sum_double_norm_one_sub_stdAddChar_sq hc]
      field_simp
    simp_rw [hpair]
    simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    field_simp

/-- **Exact averaged commutator** (`FormalLargeQ.tex:1416-1423`, Corollary 1):
for independent uniformly random `u, v ∈ 𝔽_q^2`,
`𝔼_{u, v} Γ(u, v) = 2 (1 - 1/q)^3`. -/
theorem expect_pointwiseCommutator {q : ℕ} [Fact q.Prime] (hq : Odd q) :
    (𝔼 u : Point (ZMod q) 2, 𝔼 v : Point (ZMod q) 2, pointwiseCommutator u v) =
      2 * (1 - 1 / (q : ℝ)) ^ 3 := by
  have hp : q.Prime := Fact.out
  have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  let e : Point (ZMod q) 2 ≃ ZMod q × ZMod q :=
    { toFun := fun v ↦ (v 0, v 1)
      invFun := fun p i ↦ if i = 0 then p.1 else p.2
      left_inv := fun v ↦ by
        funext i
        fin_cases i <;> simp
      right_inv := fun p ↦ by
        ext <;> simp }
  have hinner (u : Point (ZMod q) 2) :
      (𝔼 v : Point (ZMod q) 2, pointwiseCommutator u v) = 2 * (1 - 1 / (q : ℝ)) ^ 3 := by
    rw [Finset.expect_eq_sum_div_card, Finset.card_univ, Fintype.card_fun, ZMod.card,
      Fintype.card_fin]
    have hsum :
        (∑ v : Point (ZMod q) 2, pointwiseCommutator u v) =
          ∑ p : ZMod q × ZMod q,
            if p.1 ≠ u 0 ∧ p.2 ≠ u 1 then 2 * ((q : ℝ) - 1) / (q : ℝ) else 0 := by
      refine Fintype.sum_equiv e
        (fun v ↦ pointwiseCommutator u v)
        (fun p ↦ if p.1 ≠ u 0 ∧ p.2 ≠ u 1 then 2 * ((q : ℝ) - 1) / (q : ℝ) else 0)
        fun v ↦ ?_
      rw [pointwiseCommutator_eq hq u v, symplecticForm_pointLabel]
      have hzero : (v 0 - u 0) * (v 1 - u 1) ^ 2 = 0 ↔ ¬ (v 0 ≠ u 0 ∧ v 1 ≠ u 1) := by
        rw [mul_eq_zero, pow_eq_zero_iff (by decide), sub_eq_zero, sub_eq_zero]
        tauto
      by_cases hcond : v 0 ≠ u 0 ∧ v 1 ≠ u 1
      · have hnz : (v 0 - u 0) * (v 1 - u 1) ^ 2 ≠ 0 := mt hzero.mp (not_not.mpr hcond)
        simp [e, hcond, hnz]
      · have hz : (v 0 - u 0) * (v 1 - u 1) ^ 2 = 0 := hzero.mpr hcond
        simp [e, hcond, hz]
    rw [hsum, Fintype.sum_prod_type]
    have hcount (c₀ : ZMod q) :
        (∑ x : ZMod q, if x ≠ c₀ then (1 : ℝ) else 0) = (q : ℝ) - 1 := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ c₀)]
      simp only [ne_eq, not_true_eq_false, ↓reduceIte, zero_add]
      have hall : ∀ x ∈ Finset.univ.erase c₀, (if x ≠ c₀ then (1 : ℝ) else 0) = 1 := by
        intro x hx
        have hne : x ≠ c₀ := (Finset.mem_erase.mp hx).1
        simp [hne]
      rw [Finset.sum_congr rfl hall, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ c₀), Finset.card_univ, ZMod.card,
        nsmul_eq_mul, mul_one, Nat.cast_sub hp.pos, Nat.cast_one]
    have hprod :
        (∑ x : ZMod q, ∑ y : ZMod q,
          if x ≠ u 0 ∧ y ≠ u 1 then 2 * ((q : ℝ) - 1) / (q : ℝ) else 0) =
        (∑ x : ZMod q, if x ≠ u 0 then (1 : ℝ) else 0) *
          (∑ y : ZMod q, if y ≠ u 1 then (1 : ℝ) else 0) *
          (2 * ((q : ℝ) - 1) / (q : ℝ)) := by
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      by_cases hx : x ≠ u 0 <;> by_cases hy : y ≠ u 1 <;> simp [hx, hy]
    rw [hprod, hcount (u 0), hcount (u 1), Nat.cast_pow]
    field_simp
  simp_rw [hinner]
  rw [Finset.expect_const Finset.univ_nonempty]

/-! ### Section 6.2: Commutator obstruction and constant separation (Theorem 3 & Corollary 2) -/

/-- Average point-consistency between Alice's point measurements `A^u` and a global function-valued
measurement `G = {G_g}_{g : 𝔽_q^2 → 𝔽_q}` on Bob's Hilbert space (`FormalLargeQ.tex:480-484`):
`𝔼_{u ∼ 𝔽_q^2} ∑_{a ∈ 𝔽_q} ∑_{g : g(u) = a} Re ⟨Φ| A_a^u ⊗ G_g |Φ⟩`. -/
noncomputable def globalConsistency {q : ℕ} [NeZero q]
    (G : POVM (Point (ZMod q) 2 → ZMod q) (BasisIdx q)) : ℝ :=
  𝔼 u : Point (ZMod q) 2,
    ∑ a : ZMod q, ∑ g : (Point (ZMod q) 2 → ZMod q) with g u = a,
      (star (maxEntangledState q).ofLp ⬝ᵥ
        (((pointProj u a ⊗ₖ G.effect g) *ᵥ (maxEntangledState q).ofLp))).re

theorem globalConsistency_eq_expect {q : ℕ} [NeZero q]
    (G : POVM (Point (ZMod q) 2 → ZMod q) (BasisIdx q)) :
    globalConsistency G =
      𝔼 u : Point (ZMod q) 2,
        ∑ a : ZMod q, ∑ g : (Point (ZMod q) 2 → ZMod q) with g u = a,
          (star (maxEntangledState q).ofLp ⬝ᵥ
            (((pointProj u a ⊗ₖ G.effect g) *ᵥ (maxEntangledState q).ofLp))).re := by
  rfl

/-- Mutual orthogonality `G_g G_{g'} = 0` (`g ≠ g'`) of effects in any projective `POVM`. -/
theorem povm_isProjective_mul_eq_zero {α ι : Type*} [Fintype α] [Fintype ι] [DecidableEq ι]
    (G : POVM α ι) (hG : G.toMeasurement.IsProjective) {g g' : α} (hgg : g ≠ g') :
    G.effect g * G.effect g' = 0 := by
  have hQ_herm : (G.effect g')ᴴ = G.effect g' := (G.posSemidef g').isHermitian.eq
  have hP_idem : G.effect g * G.effect g = G.effect g := hG g
  have hQ_idem : G.effect g' * G.effect g' = G.effect g' := hG g'
  -- Prove Q * P = 0 column-by-column
  have hQP : G.effect g' * G.effect g = 0 := by
    ext k i
    let e_i : ι → ℂ := Pi.single i 1
    let v : ι → ℂ := G.effect g *ᵥ e_i
    let w : ι → ℂ := G.effect g' *ᵥ v
    have hPv : G.effect g *ᵥ v = v := by
      dsimp only [v]
      rw [Matrix.mulVec_mulVec, hP_idem]
    have hw_sq : (star w ⬝ᵥ w).re = (star v ⬝ᵥ (G.effect g' *ᵥ v)).re := by
      dsimp only [w]
      rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
        hQ_herm, hQ_idem, ← Matrix.dotProduct_mulVec]
    have hsum_one :
        (∑ x : α, (star v ⬝ᵥ (G.effect x *ᵥ v)).re) = (star v ⬝ᵥ v).re := by
      rw [← Complex.re_sum, ← dotProduct_sum, ← Matrix.sum_mulVec, G.sum_effect,
        Matrix.one_mulVec]
    have hnonneg (x : α) : 0 ≤ (star v ⬝ᵥ (G.effect x *ᵥ v)).re :=
      (Complex.nonneg_iff.mp ((G.posSemidef x).dotProduct_mulVec_nonneg v)).1
    have hpair_le :
        (star v ⬝ᵥ (G.effect g *ᵥ v)).re + (star v ⬝ᵥ (G.effect g' *ᵥ v)).re ≤
          (star v ⬝ᵥ v).re := by
      classical
      have hsub :
          ∑ x ∈ ({g, g'} : Finset α), (star v ⬝ᵥ (G.effect x *ᵥ v)).re ≤
            ∑ x : α, (star v ⬝ᵥ (G.effect x *ᵥ v)).re :=
        Finset.sum_le_univ_sum_of_nonneg hnonneg
      rw [Finset.sum_pair hgg, hsum_one] at hsub
      exact hsub
    rw [hPv, ← hw_sq] at hpair_le
    have hw_le_zero : (star w ⬝ᵥ w).re ≤ 0 := by linarith
    have hw_norm_sum : (∑ j : ι, ‖w j‖ ^ 2) = (star w ⬝ᵥ w).re := by
      rw [dotProduct, Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Pi.star_apply, mul_comm, Complex.star_def, Complex.mul_conj,
        Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    have hw_zero : ∀ j ∈ (Finset.univ : Finset ι), ‖w j‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ sq_nonneg _)).mp
        (le_antisymm (hw_norm_sum.trans_le hw_le_zero)
          (Finset.sum_nonneg fun j _ ↦ sq_nonneg _))
    have hwk : w k = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (hw_zero k (Finset.mem_univ k)))
    have hentry : (G.effect g' * G.effect g) k i = w k := by
      calc (G.effect g' * G.effect g) k i
          = ((G.effect g' * G.effect g) *ᵥ e_i) k := by simp [e_i]
        _ = w k := by dsimp only [w, v]; rw [Matrix.mulVec_mulVec]
    exact hentry.trans hwk
  -- Taking adjoints swaps the order: P * Q = (Q * P)ᴴ = 0
  have hPQ : G.effect g * G.effect g' = (G.effect g' * G.effect g)ᴴ := by
    rw [conjTranspose_mul, (G.posSemidef g).isHermitian.eq, hQ_herm]
  rw [hPQ, hQP, conjTranspose_zero]

/-- Right projective-resolution norm identity (`FormalLargeQ.tex:1538-1540`):
`∑_j ‖((X R_j) ⊗ I)|Φ⟩‖^2 = ‖(X ⊗ I)|Φ⟩‖^2`. -/
private theorem sum_norm_maxEntangledLeftVec_mul_proj_sq {q : ℕ} [NeZero q]
    (X : Matrix (BasisIdx q) (BasisIdx q) ℂ)
    (R : ZMod q → Matrix (BasisIdx q) (BasisIdx q) ℂ)
    (hH : ∀ j, (R j)ᴴ = R j) (hI : ∀ j, R j * R j = R j) (hS : ∑ j, R j = 1) :
    (∑ j : ZMod q, ‖maxEntangledLeftVec (X * R j)‖ ^ 2) = ‖maxEntangledLeftVec X‖ ^ 2 := by
  simp_rw [norm_maxEntangledLeftVec_sq]
  rw [← Complex.re_sum, ← Finset.mul_sum, ← Matrix.trace_sum]
  congr 2
  have hcyc (j : ZMod q) : ((X * R j)ᴴ * (X * R j)).trace = (Xᴴ * X * R j).trace := by
    rw [conjTranspose_mul, hH j, Matrix.mul_assoc (R j), Matrix.trace_mul_comm (R j),
      Matrix.mul_assoc, Matrix.mul_assoc, hI j, ← Matrix.mul_assoc]
  rw [Matrix.trace_sum]
  simp_rw [hcyc]
  rw [← Matrix.trace_sum, ← Finset.mul_sum, hS, Matrix.mul_one]

/-- Left projective-resolution norm identity (`FormalLargeQ.tex:1539-1540`):
`∑_j ‖((R_j X) ⊗ I)|Φ⟩‖^2 = ‖(X ⊗ I)|Φ⟩‖^2`. -/
private theorem sum_norm_maxEntangledLeftVec_proj_mul_sq {q : ℕ} [NeZero q]
    (X : Matrix (BasisIdx q) (BasisIdx q) ℂ)
    (R : ZMod q → Matrix (BasisIdx q) (BasisIdx q) ℂ)
    (hH : ∀ j, (R j)ᴴ = R j) (hI : ∀ j, R j * R j = R j) (hS : ∑ j, R j = 1) :
    (∑ j : ZMod q, ‖maxEntangledLeftVec (R j * X)‖ ^ 2) = ‖maxEntangledLeftVec X‖ ^ 2 := by
  simp_rw [norm_maxEntangledLeftVec_sq]
  rw [← Complex.re_sum, ← Finset.mul_sum, ← Matrix.trace_sum]
  congr 2
  have hstep (j : ZMod q) : ((R j * X)ᴴ * (R j * X)) = Xᴴ * R j * X := by
    rw [conjTranspose_mul, hH j, ← Matrix.mul_assoc, Matrix.mul_assoc Xᴴ, hI j]
  simp_rw [hstep, ← Finset.sum_mul, ← Finset.mul_sum, hS, Matrix.mul_one]

/-- **Commutator obstruction to global consistency** (`FormalLargeQ.tex:1445-1458`, Theorem 3):
for every projective measurement `G = {G_g}_g` on `ℋ` whose outcomes are functions
`g : 𝔽_q^2 → 𝔽_q`,
`𝔼_{u ∼ 𝔽_q^2} ∑_{a ∈ 𝔽_q} ∑_{g : g(u) = a} ⟨Φ| A_a^u ⊗ G_g |Φ⟩ ≤ 1 - (1/32) 𝔼_{u, v} Γ(u, v)`. -/
theorem global_measurement_obstruction {q : ℕ} [Fact q.Prime] (hq : Odd q)
    (G : POVM (Point (ZMod q) 2 → ZMod q) (BasisIdx q))
    (hG : G.toMeasurement.IsProjective) :
    globalConsistency G ≤
      1 - (1 / 32 : ℝ) *
        (𝔼 u : Point (ZMod q) 2, 𝔼 v : Point (ZMod q) 2, pointwiseCommutator u v) := by
  have hdim_pos : (0 : ℝ) < Fintype.card (BasisIdx q) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have hdim_ne : (Fintype.card (BasisIdx q) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  -- Coarse-grained global marginals G_a^u and their transposes Rt_a^u := (G_a^u)ᵀ
  let Gu (u : Point (ZMod q) 2) (a : ZMod q) : Matrix (BasisIdx q) (BasisIdx q) ℂ :=
    ∑ g : (Point (ZMod q) 2 → ZMod q) with g u = a, G.effect g
  let Rt (u : Point (ZMod q) 2) (a : ZMod q) : Matrix (BasisIdx q) (BasisIdx q) ℂ :=
    (Gu u a)ᵀ
  classical
  have hG_mul (g g' : Point (ZMod q) 2 → ZMod q) :
      G.effect g * G.effect g' = if g = g' then G.effect g else 0 := by
    by_cases h : g = g'
    · subst h
      simp only [↓reduceIte]
      exact hG g
    · simp only [h, ↓reduceIte]
      exact povm_isProjective_mul_eq_zero G hG h
  have hGu_herm (u : Point (ZMod q) 2) (a : ZMod q) : (Gu u a)ᴴ = Gu u a := by
    dsimp only [Gu]
    rw [conjTranspose_sum]
    exact Finset.sum_congr rfl fun g _ ↦ (G.posSemidef g).isHermitian.eq
  have hGu_idem (u : Point (ZMod q) 2) (a : ZMod q) : Gu u a * Gu u a = Gu u a := by
    dsimp only [Gu]
    simp only [Finset.sum_mul, Finset.mul_sum, hG_mul]
    refine Finset.sum_congr rfl fun g hg ↦ ?_
    rw [Finset.sum_eq_single g]
    · simp
    · intro g' _ hne
      simp [hne]
    · intro hnot
      exact absurd hg hnot
  have hGu_sum (u : Point (ZMod q) 2) : (∑ a : ZMod q, Gu u a) = 1 := by
    dsimp only [Gu]
    rw [Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _), G.sum_effect]
  have hGu_comm (u v : Point (ZMod q) 2) (a b : ZMod q) :
      Gu u a * Gu v b = Gu v b * Gu u a := by
    dsimp only [Gu]
    simp only [Finset.sum_mul, Finset.mul_sum, hG_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun g _ ↦ Finset.sum_congr rfl fun g' _ ↦ ?_
    by_cases h : g = g'
    · subst h; rfl
    · simp [h, Ne.symm h]
  -- Properties of Rt_a^u = (G_a^u)ᵀ
  have hRt_herm (u : Point (ZMod q) 2) (a : ZMod q) : (Rt u a)ᴴ = Rt u a := by
    ext i j
    exact congrFun (congrFun (congrArg Matrix.transpose (hGu_herm u a)) i) j
  have hRt_idem (u : Point (ZMod q) 2) (a : ZMod q) : Rt u a * Rt u a = Rt u a := by
    dsimp only [Rt]
    rw [← Matrix.transpose_mul, hGu_idem]
  have hRt_sum (u : Point (ZMod q) 2) : (∑ a : ZMod q, Rt u a) = 1 := by
    dsimp only [Rt]
    rw [← Matrix.transpose_sum, hGu_sum, Matrix.transpose_one]
  have hRt_comm (u v : Point (ZMod q) 2) (a b : ZMod q) :
      Rt u a * Rt v b = Rt v b * Rt u a := by
    dsimp only [Rt]
    rw [← Matrix.transpose_mul, ← Matrix.transpose_mul, hGu_comm v u b a]
  -- Difference operators Δ_a^u := A_a^u - (G_a^u)ᵀ and squared distances D_u
  let Δ (u : Point (ZMod q) 2) (a : ZMod q) : Matrix (BasisIdx q) (BasisIdx q) ℂ :=
    pointProj u a - Rt u a
  let D (u : Point (ZMod q) 2) : ℝ :=
    ∑ a : ZMod q, ‖maxEntangledLeftVec (Δ u a)‖ ^ 2
  have hD_nonneg (u : Point (ZMod q) 2) : 0 ≤ D u :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  -- Step 1 (lines 1482–1503): D_u = 2 (1 - ∑_a ∑_{g(u)=a} Re ⟨Φ| A_a^u ⊗ G_g |Φ⟩)
  have hD_eq (u : Point (ZMod q) 2) :
      D u = 2 * (1 - ∑ a : ZMod q, ∑ g : (Point (ZMod q) 2 → ZMod q) with g u = a,
        (star (maxEntangledState q).ofLp ⬝ᵥ
          (((pointProj u a ⊗ₖ G.effect g) *ᵥ (maxEntangledState q).ofLp))).re) := by
    dsimp only [D, Δ]
    simp_rw [norm_maxEntangledLeftVec_sq]
    rw [← Complex.re_sum, ← Finset.mul_sum, ← Matrix.trace_sum]
    have hsq (a : ZMod q) :
        ((pointProj u a - Rt u a)ᴴ * (pointProj u a - Rt u a)).trace =
          (pointProj u a).trace + (Rt u a).trace - 2 * (pointProj u a * Rt u a).trace := by
      have hp2 : pointProj u a * pointProj u a = pointProj u a := by
        simpa using pointProj_mul_pointProj hq u a a
      rw [conjTranspose_sub, pointProj_conjTranspose hq u a, hRt_herm u a,
        sub_mul, mul_sub, mul_sub,
        hp2, hRt_idem u a,
        Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub,
        Matrix.trace_mul_comm (Rt u a) (pointProj u a)]
      ring
    rw [Matrix.trace_sum]
    simp_rw [hsq]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Matrix.trace_sum, ← Matrix.trace_sum,
      sum_pointProj u, hRt_sum u, Matrix.trace_one, ← Finset.mul_sum]
    have hborn (a : ZMod q) :
        (Fintype.card (BasisIdx q) : ℂ)⁻¹ * (pointProj u a * Rt u a).trace =
          ∑ g : (Point (ZMod q) 2 → ZMod q) with g u = a,
            star (maxEntangledState q).ofLp ⬝ᵥ
              (((pointProj u a ⊗ₖ G.effect g) *ᵥ (maxEntangledState q).ofLp)) := by
      simp_rw [maxEntangledState_kronecker_eq_trace]
      rw [← Finset.mul_sum, ← Matrix.trace_sum, ← Finset.mul_sum, ← Matrix.transpose_sum]
    have hcalc :
        (Fintype.card (BasisIdx q) : ℂ)⁻¹ *
          ((Fintype.card (BasisIdx q) : ℂ) + (Fintype.card (BasisIdx q) : ℂ) -
            2 * ∑ a : ZMod q, (pointProj u a * Rt u a).trace) =
        2 - 2 * ∑ a : ZMod q,
          (Fintype.card (BasisIdx q) : ℂ)⁻¹ * (pointProj u a * Rt u a).trace := by
      rw [← Finset.mul_sum]
      field_simp [hdim_ne]
      ring
    rw [hcalc]
    simp_rw [hborn]
    simp only [Complex.sub_re, Complex.re_ofNat, Complex.mul_re, Complex.im_ofNat, zero_mul,
      sub_zero, Complex.re_sum]
    ring
  -- Step 2 (lines 1514–1527): 4-term commutator decomposition via [Rt_a^u, Rt_b^v] = 0
  have hcomm4 (u v : Point (ZMod q) 2) (a b : ZMod q) :
      pointProj u a * pointProj v b - pointProj v b * pointProj u a =
        Δ u a * pointProj v b + Rt u a * Δ v b -
          Δ v b * pointProj u a - Rt v b * Δ u a := by
    dsimp only [Δ]
    have hcomm_Rt := hRt_comm u v a b
    calc pointProj u a * pointProj v b - pointProj v b * pointProj u a
        = pointProj u a * pointProj v b - pointProj v b * pointProj u a -
            (Rt u a * Rt v b - Rt v b * Rt u a) := by
          rw [hcomm_Rt, sub_self, sub_zero]
      _ = (pointProj u a - Rt u a) * pointProj v b + Rt u a * (pointProj v b - Rt v b) -
            (pointProj v b - Rt v b) * pointProj u a - Rt v b * (pointProj u a - Rt u a) := by
          noncomm_ring
  -- Step 3 (lines 1552–1589): direct-sum ℓ² triangle inequality gives Γ(u, v) ≤ 8 (D_u + D_v)
  have hGamma_le (u v : Point (ZMod q) 2) :
      pointwiseCommutator u v ≤ 8 * (D u + D v) := by
    let Ambient :=
      PiLp 2 (fun _ : ZMod q × ZMod q ↦ EuclideanSpace ℂ (BasisIdx q × BasisIdx q))
    let F₁ : Ambient := WithLp.toLp 2 fun p ↦ maxEntangledLeftVec (Δ u p.1 * pointProj v p.2)
    let F₂ : Ambient := WithLp.toLp 2 fun p ↦ maxEntangledLeftVec (Rt u p.1 * Δ v p.2)
    let F₃ : Ambient := WithLp.toLp 2 fun p ↦ maxEntangledLeftVec (Δ v p.2 * pointProj u p.1)
    let F₄ : Ambient := WithLp.toLp 2 fun p ↦ maxEntangledLeftVec (Rt v p.2 * Δ u p.1)
    have hF_eq :
        pointwiseCommutator u v = ‖F₁ + F₂ - F₃ - F₄‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type, pointwiseCommutator]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      congr 2
      rw [hcomm4 u v a b, maxEntangledLeftVec_sub, maxEntangledLeftVec_sub,
        maxEntangledLeftVec_add]
      rfl
    have hF₁ : ‖F₁‖ = Real.sqrt (D u) := by
      rw [← Real.sqrt_sq (norm_nonneg F₁)]
      congr 1
      rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      exact sum_norm_maxEntangledLeftVec_mul_proj_sq (Δ u a) (pointProj v)
        (pointProj_conjTranspose hq v)
        (fun b ↦ by simpa using pointProj_mul_pointProj hq v b b)
        (sum_pointProj v)
    have hF₂ : ‖F₂‖ = Real.sqrt (D v) := by
      rw [← Real.sqrt_sq (norm_nonneg F₂)]
      congr 1
      rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      exact sum_norm_maxEntangledLeftVec_proj_mul_sq (Δ v b) (Rt u)
        (hRt_herm u) (hRt_idem u) (hRt_sum u)
    have hF₃ : ‖F₃‖ = Real.sqrt (D v) := by
      rw [← Real.sqrt_sq (norm_nonneg F₃)]
      congr 1
      rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      exact sum_norm_maxEntangledLeftVec_mul_proj_sq (Δ v b) (pointProj u)
        (pointProj_conjTranspose hq u)
        (fun a ↦ by simpa using pointProj_mul_pointProj hq u a a)
        (sum_pointProj u)
    have hF₄ : ‖F₄‖ = Real.sqrt (D u) := by
      rw [← Real.sqrt_sq (norm_nonneg F₄)]
      congr 1
      rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      exact sum_norm_maxEntangledLeftVec_proj_mul_sq (Δ u a) (Rt v)
        (hRt_herm v) (hRt_idem v) (hRt_sum v)
    have htri : ‖F₁ + F₂ - F₃ - F₄‖ ≤ 2 * (Real.sqrt (D u) + Real.sqrt (D v)) := by
      calc ‖F₁ + F₂ - F₃ - F₄‖
          ≤ ‖F₁ + F₂ - F₃‖ + ‖F₄‖ := norm_sub_le _ _
        _ ≤ ‖F₁ + F₂‖ + ‖F₃‖ + ‖F₄‖ := by gcongr; exact norm_sub_le _ _
        _ ≤ ‖F₁‖ + ‖F₂‖ + ‖F₃‖ + ‖F₄‖ := by gcongr; exact norm_add_le _ _
        _ = 2 * (Real.sqrt (D u) + Real.sqrt (D v)) := by
            rw [hF₁, hF₂, hF₃, hF₄]; ring
    have hsq_le :
        ‖F₁ + F₂ - F₃ - F₄‖ ^ 2 ≤ (2 * (Real.sqrt (D u) + Real.sqrt (D v))) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    have hcs : (Real.sqrt (D u) + Real.sqrt (D v)) ^ 2 ≤ 2 * (D u + D v) := by
      have hdiff : 0 ≤ (Real.sqrt (D u) - Real.sqrt (D v)) ^ 2 := sq_nonneg _
      have hdu : Real.sqrt (D u) ^ 2 = D u := Real.sq_sqrt (hD_nonneg u)
      have hdv : Real.sqrt (D v) ^ 2 = D v := Real.sq_sqrt (hD_nonneg v)
      nlinarith
    rw [hF_eq]
    nlinarith
  -- Step 4 (lines 1590–1605): average over independent uniform u, v ∈ 𝔽_q^2
  have hexp_le :
      (𝔼 u : Point (ZMod q) 2, 𝔼 v : Point (ZMod q) 2, pointwiseCommutator u v) ≤
        16 * (𝔼 u : Point (ZMod q) 2, D u) := by
    calc (𝔼 u : Point (ZMod q) 2, 𝔼 v : Point (ZMod q) 2, pointwiseCommutator u v)
        ≤ 𝔼 u : Point (ZMod q) 2, 𝔼 v : Point (ZMod q) 2, (8 * (D u + D v)) :=
          Finset.expect_le_expect fun u _ ↦ Finset.expect_le_expect fun v _ ↦ hGamma_le u v
      _ = 16 * (𝔼 u : Point (ZMod q) 2, D u) := by
          have hinner_exp (u : Point (ZMod q) 2) :
              (𝔼 v : Point (ZMod q) 2, (8 * (D u + D v))) =
                8 * D u + 8 * (𝔼 v : Point (ZMod q) 2, D v) := by
            simp only [mul_add, Finset.expect_add_distrib,
              Finset.expect_const Finset.univ_nonempty, ← Finset.mul_expect]
          simp_rw [hinner_exp]
          rw [Finset.expect_add_distrib, Finset.expect_const Finset.univ_nonempty,
            ← Finset.mul_expect]
          ring
  have hED_eq :
      (𝔼 u : Point (ZMod q) 2, D u) = 2 * (1 - globalConsistency G) := by
    simp_rw [hD_eq]
    rw [← Finset.mul_expect, Finset.expect_sub_distrib,
      Finset.expect_const Finset.univ_nonempty]
    rfl
  linarith

/-- Specialization of Theorem 3 (`FormalLargeQ.tex:1456-1457`) to projective measurements whose
outcomes are low-individual-degree polynomials `BoundedPolynomial (ZMod q) 2 d`:
pushing forward along `MvPolynomial.eval` yields a function-valued projective measurement obeying
the exact same commutator bound. -/
theorem boundedPolynomial_measurement_obstruction {q d : ℕ} [Fact q.Prime] (hq : Odd q)
    (G : POVM (BoundedPolynomial (ZMod q) 2 d) (BasisIdx q))
    (hG : G.toMeasurement.IsProjective) :
    (𝔼 u : Point (ZMod q) 2,
      ∑ a : ZMod q, ∑ g : BoundedPolynomial (ZMod q) 2 d with MvPolynomial.eval u g.val = a,
        (star (maxEntangledState q).ofLp ⬝ᵥ
          (((pointProj u a ⊗ₖ G.effect g) *ᵥ (maxEntangledState q).ofLp))).re) ≤
      1 - (1 / 32 : ℝ) *
        (𝔼 u : Point (ZMod q) 2, 𝔼 v : Point (ZMod q) 2, pointwiseCommutator u v) := by
  let evalFn : BoundedPolynomial (ZMod q) 2 d → (Point (ZMod q) 2 → ZMod q) :=
    fun g u ↦ MvPolynomial.eval u g.val
  let Gfn : POVM (Point (ZMod q) 2 → ZMod q) (BasisIdx q) :=
    (G.toMeasurement.map evalFn).toPOVM
  have hGfn : Gfn.toMeasurement.IsProjective := by
    intro f
    simp only [Gfn, POVM.toMeasurement_effect, Measurement.toPOVM_effect, Measurement.map_effect,
      Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun g hg ↦ ?_
    rw [Finset.sum_eq_single g]
    · exact hG g
    · intro g' _ hne
      exact povm_isProjective_mul_eq_zero G hG hne
    · intro hnot
      exact absurd hg hnot
  have heq :
      (𝔼 u : Point (ZMod q) 2,
        ∑ a : ZMod q, ∑ g : BoundedPolynomial (ZMod q) 2 d with MvPolynomial.eval u g.val = a,
          (star (maxEntangledState q).ofLp ⬝ᵥ
            (((pointProj u a ⊗ₖ G.effect g) *ᵥ (maxEntangledState q).ofLp))).re) =
      globalConsistency Gfn := by
    unfold globalConsistency
    refine Finset.expect_congr rfl fun u _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
    have hkr (f : Point (ZMod q) 2 → ZMod q) :
        pointProj u a ⊗ₖ Gfn.effect f =
          ∑ g : BoundedPolynomial (ZMod q) 2 d with evalFn g = f,
            (pointProj u a ⊗ₖ G.effect g) := by
      ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
      simp only [Gfn, POVM.toMeasurement_effect, Measurement.toPOVM_effect,
        Measurement.map_effect, Matrix.kroneckerMap_apply, Matrix.sum_apply, Finset.mul_sum]
    simp_rw [hkr, Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum]
    rw [← Finset.sum_biUnion]
    · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext g
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun hgu ↦ ⟨evalFn g, hgu, rfl⟩, fun ⟨f, hfu, hgf⟩ ↦ by rw [← hgf] at hfu; exact hfu⟩
    · intro f₁ _ f₂ _ hne
      exact Finset.disjoint_left.mpr fun g h₁ h₂ ↦
        hne ((Finset.mem_filter.mp h₁).2.symm.trans (Finset.mem_filter.mp h₂).2)
  rw [heq]
  exact global_measurement_obstruction hq Gfn hGfn

/-- Monotonicity bound `1 - (1/16)(1 - 1/q)^3 ≤ 1 - 1/54` for every odd prime `q ≥ 3`
(`FormalLargeQ.tex:1630-1636`). -/
theorem one_sub_sixteenth_cube_le {q : ℕ} [Fact q.Prime] (hq : Odd q) :
    1 - (1 / 16 : ℝ) * (1 - 1 / (q : ℝ)) ^ 3 ≤ 1 - (1 / 54 : ℝ) := by
  have h3 : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast three_le_of_prime_odd hq
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
  have hbase : (2 / 3 : ℝ) ≤ 1 - 1 / (q : ℝ) := by
    have hinv : 1 / (q : ℝ) ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) h3
    linarith
  have hcube : (2 / 3 : ℝ) ^ 3 ≤ (1 - 1 / (q : ℝ)) ^ 3 :=
    pow_le_pow_left₀ (by norm_num) hbase 3
  linarith

/-- **Explicit constant separation** (`FormalLargeQ.tex:1611-1622`, Corollary 2):
for every projective measurement `G = {G_g}_g` on `ℋ` whose outcomes are functions
`g : 𝔽_q^2 → 𝔽_q`,
`globalConsistency G ≤ 1 - (1/16)(1 - 1/q)^3` and `1 - (1/16)(1 - 1/q)^3 ≤ 1 - 1/54`. -/
theorem explicit_constant_separation {q : ℕ} [Fact q.Prime] (hq : Odd q)
    (G : POVM (Point (ZMod q) 2 → ZMod q) (BasisIdx q))
    (hG : G.toMeasurement.IsProjective) :
    globalConsistency G ≤ 1 - (1 / 16 : ℝ) * (1 - 1 / (q : ℝ)) ^ 3 ∧
      1 - (1 / 16 : ℝ) * (1 - 1 / (q : ℝ)) ^ 3 ≤ 1 - (1 / 54 : ℝ) := by
  refine ⟨?_, one_sub_sixteenth_cube_le hq⟩
  have h1 := global_measurement_obstruction hq G hG
  rw [expect_pointwiseCommutator hq] at h1
  linarith

end Papers.arxiv_2609_12346
