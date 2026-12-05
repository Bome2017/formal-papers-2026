module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jędrzej Stempin, Santiago Llorens, Felix
   Huber, "Counterexamples to the fractional coloring conjecture for triply efficient shadow
   tomography", arXiv:2608.20113, https://arxiv.org/abs/2608.20113. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Papers.arxiv_2608_20113.BetaNumber
public import Papers.arxiv_2608_20113.GraphInvariants
public import Papers.arxiv_2608_20113.PauliStrings

import CslibFrontier.Foundations.BooleanAnalysis.HadamardRectangles
import CslibFrontier.Foundations.Quantum.DensityMatrix.Pure
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# The Anti-Heptagon Counterexample, Appendix A Seed State, and Theorem A

This module formalizes Section 5 and Appendix A of `arXiv:2608.20113` unconditionally under
standard Lean axioms:

* The anti-heptagon `C̄_7 = (cycleGraph 7)ᶜ`, its independence number `α(C̄_7) = 2`, vertex
  transitivity, and fractional chromatic number `χ_f(C̄_7) = 7 / 2` (`main.tex:514`).
* The 3-qubit Pauli realization `𝒜 = {ZZI, ZII, IXI, XII, XZX, YZZ, YYY}` (`eq:pauli_set1`),
  its Hamiltonian `H = ∑_{A ∈ 𝒜} A`, the exact Appendix A seed vector `|ψ_min⟩`
  (`eq:seed-vector`), and proof that `-(1 + 2√2)` is the exact smallest eigenvalue of `H`
  (`app:seed`) with uniform expectations `tr(ρ_min A) = -(1 + 2√2) / 7 = -a` (`eq:value_a`).
* Strict separation `2 = α(C̄_7) < (9 + 4√2) / 7 ≤ β(C̄_7)` (`main.tex:633`).
* Amplified family `(𝒜^m, ρ_m)` (`eq:amp_obs`, `eq:amp_state`), **Theorem `thm:A_details`**
  (`eq:main_inequality_1`), **Corollary `cor:scaling`** (`Ω(ε_m^{-2.07598})` with a rigorous
  elementary Taylor proof of `2.07598 < -log(7/2) / log a`), and **Theorem A** (`thm:thmA`).
-/

public section

namespace Papers.arxiv_2608_20113

open Matrix Finset SimpleGraph Cslib.BitString Cslib.Quantum
open scoped ComplexOrder MatrixOrder

/-! ### 1. The Anti-Heptagon Graph `C̄_7` and Its Invariants -/

section AntiHeptagonGraph

/-- The **anti-heptagon** `C̄_7 = (C_7)ᶜ`, the complement of the 7-cycle (`main.tex:482`). -/
def antiHeptagon : SimpleGraph (Fin 7) :=
  (SimpleGraph.cycleGraph 7)ᶜ

/-- Adjacency characterization of `antiHeptagon`. -/
theorem antiHeptagon_adj_iff (i j : Fin 7) :
    antiHeptagon.Adj i j ↔ i ≠ j ∧ i - j ≠ 1 ∧ j - i ≠ 1 := by
  simp [antiHeptagon, SimpleGraph.compl_adj, SimpleGraph.cycleGraph_adj, not_or]

/-- The independence number of the anti-heptagon is `α(C̄_7) = 2` (`main.tex:514`). -/
theorem antiHeptagon_indepNum : antiHeptagon.indepNum = 2 := by
  apply le_antisymm
  · obtain ⟨I, hI⟩ := antiHeptagon.exists_isNIndepSet_indepNum
    rw [← hI.card_eq]
    by_contra hgt
    have h2 : 2 < I.card := by omega
    obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.mp h2
    have hnot (u v : Fin 7) (hu : u ∈ I) (hv : v ∈ I) (hne : u ≠ v) :
        (SimpleGraph.cycleGraph 7).Adj u v := by
      have hna := hI.isIndepSet hu hv hne
      rw [antiHeptagon, SimpleGraph.compl_adj] at hna
      push Not at hna
      exact hna hne
    have h1 := TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj (hnot a b ha hb hab)
    have h2 := TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj (hnot a c ha hc hac)
    have h3 := TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj (hnot b c hb hc hbc)
    rcases h1 with rfl | rfl <;> rcases h2 with rfl | h2 <;> rcases h3 with h3 | h3
    · exact hbc rfl
    · exact hbc rfl
    · rw [h2] at h3
      revert h3; fin_cases c <;> decide
    · have h := congrArg (fun x : Fin 7 ↦ x - (c + 1)) h3
      simp [h2] at h
    · have h := congrArg (fun x : Fin 7 ↦ x - (b + 1)) h3
      simp at h
    · revert h3; fin_cases b <;> decide
    · exact hbc (by
        have := congrArg (fun x : Fin 7 ↦ x - 1) h2
        simpa using this)
    · exact hbc (by
        have := congrArg (fun x : Fin 7 ↦ x - 1) h2
        simpa using this)
  · have hind : antiHeptagon.IsIndepSet (({0, 1} : Finset (Fin 7)) : Set (Fin 7)) := by
      intro u hu v hv hne hadj
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hu hv
      rw [antiHeptagon_adj_iff] at hadj
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · exact hne rfl
      · exact hadj.2.2 (by decide)
      · exact hadj.2.1 (by decide)
      · exact hne rfl
    simpa using hind.card_le_indepNum

/-- The anti-heptagon `C̄_7` is vertex-transitive (`main.tex:514`). -/
theorem antiHeptagon_isVertexTransitive : IsVertexTransitive antiHeptagon := by
  rw [isVertexTransitive_iff]
  intro u v
  refine ⟨{
    toEquiv := Equiv.addRight (v - u)
    map_rel_iff' := fun {a b} ↦ by
      simp only [Equiv.coe_addRight, antiHeptagon_adj_iff, ne_eq, add_right_cancel_iff,
        add_sub_add_right_eq_sub]
  }, ?_⟩
  simp

/-- The fractional chromatic number of the anti-heptagon is `χ_f(C̄_7) = 7 / 2` (`main.tex:514`). -/
theorem antiHeptagon_fractionalChromaticNumber :
    fractionalChromaticNumber antiHeptagon = 7 / 2 := by
  rw [fractionalChromaticNumber_eq_card_div_indepNum_of_isVertexTransitive
    antiHeptagon_isVertexTransitive, antiHeptagon_indepNum]
  norm_num

end AntiHeptagonGraph

/-! ### 2. The 3-Qubit Pauli Realization `𝒜` (`eq:pauli_set1`) -/

section AntiHeptagonRealization

/-- The 7 Pauli strings `𝒜 = {ZZI, ZII, IXI, XII, XZX, YZZ, YYY}` realizing `C̄_7`
(`eq:pauli_set1`). -/
def antiHeptagonLabel : Fin 7 → PauliLabel 3
  | 0 => PauliLabel.ofWord ![.Z, .Z, .I]
  | 1 => PauliLabel.ofWord ![.Z, .I, .I]
  | 2 => PauliLabel.ofWord ![.I, .X, .I]
  | 3 => PauliLabel.ofWord ![.X, .I, .I]
  | 4 => PauliLabel.ofWord ![.X, .Z, .X]
  | 5 => PauliLabel.ofWord ![.Y, .Z, .Z]
  | 6 => PauliLabel.ofWord ![.Y, .Y, .Y]

/-- `𝒜` is an injective Pauli realization of `antiHeptagon` on 3 qubits (`eq:pauli_set1`). -/
def antiHeptagonRealization : antiHeptagon ↪g pauliAnticommGraph 3 where
  toFun := antiHeptagonLabel
  inj' := fun i j h ↦ by
    fin_cases i <;> fin_cases j <;>
      first | rfl | (exfalso; have h' := congrArg (fun P : PauliLabel 3 ↦
        (P.x 0, P.x 1, P.x 2, P.z 0, P.z 1, P.z 2)) h; revert h'; decide)
  map_rel_iff' := fun {i j} ↦ by
    rw [antiHeptagon_adj_iff, pauliAnticommGraph_adj_iff]
    fin_cases i <;> fin_cases j <;> decide

/-- The Hamiltonian `H = ∑_{A ∈ 𝒜} A` on 3 qubits (`main.tex:507`). -/
noncomputable def antiHeptagonHamiltonian :
    Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ :=
  ∑ i : Fin 7, pauliMatrix (antiHeptagonRealization i)

/-- `antiHeptagonHamiltonian` is Hermitian. -/
theorem antiHeptagonHamiltonian_isHermitian : antiHeptagonHamiltonian.IsHermitian := by
  rw [IsHermitian, antiHeptagonHamiltonian, conjTranspose_sum]
  exact Finset.sum_congr rfl fun i _ ↦ (pauliMatrix_isHermitian _).eq

/-- The smallest eigenvalue `λ_min = -(1 + 2√2)` of `H` (`app:seed`). -/
noncomputable def antiHeptagonGroundEnergy : ℝ :=
  -(1 + 2 * Real.sqrt 2)

/-- The uniform expectation value magnitude `a = (1 + 2√2) / 7` (`eq:value_a`). -/
noncomputable def antiHeptagonExpVal : ℝ :=
  (1 + 2 * Real.sqrt 2) / 7

/-- `0 < antiHeptagonExpVal`. -/
theorem antiHeptagonExpVal_pos : 0 < antiHeptagonExpVal := by
  unfold antiHeptagonExpVal
  positivity

/-- `antiHeptagonExpVal < 1`. -/
theorem antiHeptagonExpVal_lt_one : antiHeptagonExpVal < 1 := by
  unfold antiHeptagonExpVal
  have hsq : Real.sqrt 2 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  linarith

end AntiHeptagonRealization

/-! ### 3. Appendix A Seed Vector, Uniform Expectations, and Exact Ground-State Proof -/

section SeedState

/-- Bijection between `Fin 8` and 3-qubit computational basis bitstrings `Fin 3 → Bool`
in lexicographic order `|b₀ b₁ b₂⟩` (`000` to `111`). -/
def bitsOfFin8 : Fin 8 ≃ (Fin 3 → Bool) where
  toFun k := ![decide (4 ≤ k.val), decide (2 ≤ k.val % 4), decide (k.val % 2 = 1)]
  invFun b := ⟨(if b 0 then 4 else 0) + (if b 1 then 2 else 0) + (if b 2 then 1 else 0), by
    cases b 0 <;> cases b 1 <;> cases b 2 <;> decide⟩
  left_inv k := by fin_cases k <;> decide
  right_inv b := by
    ext i
    cases hb0 : b 0 <;> cases hb1 : b 1 <;> cases hb2 : b 2 <;> fin_cases i <;>
      simp [hb0, hb1, hb2]

/-- Unnormalized seed amplitudes scaled by `√2`, matching `√2 · (2√(3 + √2)) · |ψ_min⟩`
in Eq. (27) / `eq:seed-vector`. -/
noncomputable def rawSeedAmp : Fin 8 → ℂ
  | 0 => -1 + Complex.I
  | 1 => -((Real.sqrt 2 : ℝ) : ℂ)
  | 2 => 1 + Complex.I
  | 3 => -((Real.sqrt 2 : ℝ) : ℂ) * Complex.I
  | 4 => ((2 + Real.sqrt 2 : ℝ) : ℂ)
  | 5 => ((1 + Real.sqrt 2 : ℝ) : ℂ) * (1 - Complex.I)
  | 6 => -((Real.sqrt 2 : ℝ) : ℂ)
  | 7 => -1 + Complex.I

/-- Normalization constant `2√2 · √(3 + √2)` for `rawSeedAmp`. -/
private noncomputable def rawSeedNorm : ℝ :=
  2 * Real.sqrt 2 * Real.sqrt (3 + Real.sqrt 2)

private lemma rawSeedNorm_pos : 0 < rawSeedNorm := by
  unfold rawSeedNorm
  positivity

private lemma rawSeedNorm_sq : rawSeedNorm ^ 2 = 24 + 8 * Real.sqrt 2 := by
  unfold rawSeedNorm
  have h1 : (0 : ℝ) ≤ 2 := by norm_num
  have h2 : (0 : ℝ) ≤ 3 + Real.sqrt 2 := by positivity
  calc (2 * Real.sqrt 2 * Real.sqrt (3 + Real.sqrt 2)) ^ 2
      = 4 * (Real.sqrt 2) ^ 2 * (Real.sqrt (3 + Real.sqrt 2)) ^ 2 := by ring
    _ = 4 * 2 * (3 + Real.sqrt 2) := by rw [Real.sq_sqrt h1, Real.sq_sqrt h2]
    _ = 24 + 8 * Real.sqrt 2 := by ring

/-- The explicit normalized Appendix A ground-state vector `|ψ_min⟩` (`eq:seed-vector` of
`arXiv:2608.20113`), indexed by 3-qubit computational basis states `Fin 3 → Bool`. -/
noncomputable def seedVec : EuclideanSpace ℂ (Fin 3 → Bool) :=
  WithLp.toLp 2 fun b ↦ ((rawSeedNorm⁻¹ : ℝ) : ℂ) * rawSeedAmp (bitsOfFin8.symm b)

/-- The pure ground state `ρ_min = |ψ_min⟩⟨ψ_min|` (`main.tex:508`, `app:seed`). -/
noncomputable def seedState : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ :=
  pureState seedVec

/-- `|ψ_min⟩` has unit Euclidean norm (`‖seedVec‖ = 1`). -/
theorem norm_seedVec : ‖seedVec‖ = 1 := by
  have hraw_sum : ∑ k : Fin 8, ‖rawSeedAmp k‖ ^ 2 = 24 + 8 * Real.sqrt 2 := by
    rw [Fin.sum_univ_eight]
    have hns (z : ℂ) : ‖z‖ ^ 2 = Complex.normSq z := Complex.sq_norm z
    simp only [hns, rawSeedAmp, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im,
      Complex.I_re, Complex.I_im]
    have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    ring_nf
    rw [show Real.sqrt 2 ^ 2 = 2 from Real.sq_sqrt (by norm_num)]
    ring
  have hnorm_sq : ‖seedVec‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, ← bitsOfFin8.sum_comp]
    have hterm (k : Fin 8) :
        ‖seedVec (bitsOfFin8 k)‖ ^ 2 = rawSeedNorm⁻¹ ^ 2 * ‖rawSeedAmp k‖ ^ 2 := by
      simp only [seedVec, Equiv.symm_apply_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr rawSeedNorm_pos), mul_pow]
    simp_rw [hterm, ← Finset.mul_sum, hraw_sum, ← rawSeedNorm_sq]
    have hne : rawSeedNorm ^ 2 ≠ 0 := pow_ne_zero 2 rawSeedNorm_pos.ne'
    rw [inv_pow, inv_mul_cancel₀ hne]
  nlinarith [norm_nonneg seedVec]

/-- `seedState` is a 3-qubit density matrix. -/
theorem isDensityMatrix_seedState : IsDensityMatrix seedState :=
  isDensityMatrix_pureState norm_seedVec

/-- Gaussian integers `ℤ[i]` used for exact kernel verification of `H` and its minimal
polynomial. -/
private structure GInt where
  re : ℤ
  im : ℤ
  deriving DecidableEq

private def gZero : GInt := ⟨0, 0⟩
private def gOne : GInt := ⟨1, 0⟩
private def gAdd (a b : GInt) : GInt := ⟨a.re + b.re, a.im + b.im⟩
private def gSub (a b : GInt) : GInt := ⟨a.re - b.re, a.im - b.im⟩
private def gNeg (a : GInt) : GInt := ⟨-a.re, -a.im⟩
private def gMul (a b : GInt) : GInt := ⟨a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re⟩
private def gScale (c : ℤ) (a : GInt) : GInt := ⟨c * a.re, c * a.im⟩

private def gPowI : ℕ → GInt
  | 0 => ⟨1, 0⟩
  | n + 1 => let p := gPowI n; ⟨-p.im, p.re⟩

private def gToC (a : GInt) : ℂ :=
  (a.re : ℂ) + (a.im : ℂ) * Complex.I

private lemma gToC_add (a b : GInt) : gToC (gAdd a b) = gToC a + gToC b := by
  simp only [gToC, gAdd, Int.cast_add]; ring

private lemma gToC_sub (a b : GInt) : gToC (gSub a b) = gToC a - gToC b := by
  simp only [gToC, gSub, Int.cast_sub]; ring

private lemma gToC_neg (a : GInt) : gToC (gNeg a) = -gToC a := by
  simp only [gToC, gNeg, Int.cast_neg]; ring

private lemma gToC_mul (a b : GInt) : gToC (gMul a b) = gToC a * gToC b := by
  simp only [gToC, gMul, Int.cast_sub, Int.cast_add, Int.cast_mul]
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  calc (a.re : ℂ) * b.re - a.im * b.im + (a.re * b.im + a.im * b.re) * Complex.I
      = (a.re : ℂ) * b.re + a.im * b.im * (-1) + (a.re * b.im + a.im * b.re) * Complex.I := by
          ring
    _ = (a.re : ℂ) * b.re + a.im * b.im * (Complex.I * Complex.I) +
          (a.re * b.im + a.im * b.re) * Complex.I := by rw [← hI]
    _ = _ := by ring

private lemma gToC_scale (c : ℤ) (a : GInt) : gToC (gScale c a) = (c : ℂ) * gToC a := by
  simp only [gToC, gScale, Int.cast_mul]; ring

private lemma gToC_powI (n : ℕ) : gToC (gPowI n) = Complex.I ^ n := by
  induction n with
  | zero => simp [gPowI, gToC]
  | succ n ih =>
    simp only [gPowI, gToC, Int.cast_neg, pow_succ] at ih ⊢
    rw [← ih]
    have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
    calc -((gPowI n).im : ℂ) + ((gPowI n).re : ℂ) * Complex.I
        = ((gPowI n).im : ℂ) * (-1) + ((gPowI n).re : ℂ) * Complex.I := by ring
      _ = ((gPowI n).im : ℂ) * (Complex.I * Complex.I) + ((gPowI n).re : ℂ) * Complex.I := by
          rw [← hI]
      _ = _ := by ring

private def gPauliEntry (P : PauliLabel 3) (i j : Fin 8) : GInt :=
  let y := bitsOfFin8 i
  let z := bitsOfFin8 j
  if z = y + P.x then
    if P.z ⬝ᵥ z then gNeg (gPowI P.yCount) else gPowI P.yCount
  else gZero

private lemma gToC_gPauliEntry (P : PauliLabel 3) (i j : Fin 8) :
    gToC (gPauliEntry P i j) = pauliMatrix P (bitsOfFin8 i) (bitsOfFin8 j) := by
  simp only [gPauliEntry, pauliMatrix_apply]
  split_ifs with h1 h2
  · rw [gToC_neg, gToC_powI, h2, signVal_true]; simp
  · have hf : P.z ⬝ᵥ bitsOfFin8 j = false := Bool.eq_false_iff.mpr h2
    rw [gToC_powI, hf, signVal_false]; simp
  · simp [gToC, gZero]

private def gSumList {α : Type*} (f : α → GInt) : List α → GInt
  | [] => gZero
  | a :: l => gAdd (f a) (gSumList f l)

private lemma gToC_gSumList {α : Type*} (f : α → GInt) (l : List α) :
    gToC (gSumList f l) = (l.map (fun a ↦ gToC (f a))).sum := by
  induction l with
  | nil => simp [gSumList, gToC, gZero]
  | cons a l ih => simp [gSumList, gToC_add, ih]

private lemma sum_finRange_eq_sum_univ {n : ℕ} (f : Fin n → ℂ) :
    ((List.finRange n).map f).sum = ∑ k : Fin n, f k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.finRange_succ, List.map_cons, List.sum_cons, List.map_map, Fin.sum_univ_succ, ih]
    rfl

private def gH (i j : Fin 8) : GInt :=
  gSumList (fun a : Fin 7 ↦ gPauliEntry (antiHeptagonLabel a) i j) (List.finRange 7)

private lemma gToC_gH (i j : Fin 8) :
    gToC (gH i j) = antiHeptagonHamiltonian (bitsOfFin8 i) (bitsOfFin8 j) := by
  rw [gH, gToC_gSumList, sum_finRange_eq_sum_univ, antiHeptagonHamiltonian, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  exact gToC_gPauliEntry (antiHeptagonLabel a) i j

/-- Elements of `ℤ[i, √2]` represented as `(a + b√2) + (c + d√2)i` for exact kernel verification
of `H |ψ_min⟩` and `⟨ψ_min | A_j | ψ_min⟩`. -/
private structure GIntSqrt2 where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  deriving DecidableEq

private def g2Zero : GIntSqrt2 := ⟨0, 0, 0, 0⟩
private def g2Add (x y : GIntSqrt2) : GIntSqrt2 :=
  ⟨x.a + y.a, x.b + y.b, x.c + y.c, x.d + y.d⟩
private def g2Conj (x : GIntSqrt2) : GIntSqrt2 :=
  ⟨x.a, x.b, -x.c, -x.d⟩
private def g2Mul (x y : GIntSqrt2) : GIntSqrt2 :=
  ⟨x.a * y.a + 2 * x.b * y.b - x.c * y.c - 2 * x.d * y.d,
   x.a * y.b + x.b * y.a - x.c * y.d - x.d * y.c,
   x.a * y.c + 2 * x.b * y.d + x.c * y.a + 2 * x.d * y.b,
   x.a * y.d + x.b * y.c + x.c * y.b + x.d * y.a⟩
private def gIntToG2 (z : GInt) : GIntSqrt2 := ⟨z.re, 0, z.im, 0⟩

private def g2SumList {α : Type*} (f : α → GIntSqrt2) : List α → GIntSqrt2
  | [] => g2Zero
  | x :: l => g2Add (f x) (g2SumList f l)

private noncomputable def g2ToC (x : GIntSqrt2) : ℂ :=
  ((x.a : ℂ) + (x.b : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ)) +
    ((x.c : ℂ) + (x.d : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ)) * Complex.I

private lemma g2ToC_add (x y : GIntSqrt2) : g2ToC (g2Add x y) = g2ToC x + g2ToC y := by
  simp only [g2ToC, g2Add, Int.cast_add]; ring

private lemma g2ToC_conj (x : GIntSqrt2) : g2ToC (g2Conj x) = star (g2ToC x) := by
  simp only [g2ToC, g2Conj, Complex.star_def, map_add, map_mul, Complex.conj_ofReal,
    Complex.conj_I, map_intCast, Int.cast_neg]
  ring

private lemma g2ToC_mul (x y : GIntSqrt2) : g2ToC (g2Mul x y) = g2ToC x * g2ToC y := by
  simp only [g2ToC, g2Mul, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
  have hs : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  ring_nf
  rw [hs, Complex.I_sq]
  ring

private lemma g2ToC_gIntToG2 (z : GInt) : g2ToC (gIntToG2 z) = gToC z := by
  simp [g2ToC, gIntToG2, gToC]

private lemma g2ToC_g2SumList {α : Type*} (f : α → GIntSqrt2) (l : List α) :
    g2ToC (g2SumList f l) = (l.map (fun a ↦ g2ToC (f a))).sum := by
  induction l with
  | nil => simp [g2SumList, g2ToC, g2Zero]
  | cons a l ih => simp [g2SumList, g2ToC_add, ih]

private def g2RawSeedAmp : Fin 8 → GIntSqrt2
  | 0 => ⟨-1, 0, 1, 0⟩
  | 1 => ⟨0, -1, 0, 0⟩
  | 2 => ⟨1, 0, 1, 0⟩
  | 3 => ⟨0, 0, 0, -1⟩
  | 4 => ⟨2, 1, 0, 0⟩
  | 5 => ⟨1, 1, -1, -1⟩
  | 6 => ⟨0, -1, 0, 0⟩
  | 7 => ⟨-1, 0, 1, 0⟩

private lemma g2ToC_g2RawSeedAmp (k : Fin 8) : g2ToC (g2RawSeedAmp k) = rawSeedAmp k := by
  fin_cases k <;> simp [g2RawSeedAmp, g2ToC, rawSeedAmp, Complex.ofReal_add]; ring

private lemma g2H_mulVec_rawSeedAmp :
    ∀ k : Fin 8,
      g2SumList (fun j : Fin 8 ↦ g2Mul (gIntToG2 (gH k j)) (g2RawSeedAmp j)) (List.finRange 8) =
        g2Mul ⟨-1, -2, 0, 0⟩ (g2RawSeedAmp k) := by
  decide

private lemma g2RawExpect :
    ∀ a : Fin 7,
      g2SumList (fun k : Fin 8 ↦
        g2Mul (g2Conj (g2RawSeedAmp k))
          (g2SumList (fun j : Fin 8 ↦
            g2Mul (gIntToG2 (gPauliEntry (antiHeptagonLabel a) k j)) (g2RawSeedAmp j))
            (List.finRange 8))) (List.finRange 8) = ⟨-8, -8, 0, 0⟩ := by
  decide

private lemma rawSeedAmp_mulVec_H (k : Fin 8) :
    (antiHeptagonHamiltonian *ᵥ fun b ↦ rawSeedAmp (bitsOfFin8.symm b)) (bitsOfFin8 k) =
      (antiHeptagonGroundEnergy : ℂ) * rawSeedAmp k := by
  have h1 := congrArg g2ToC (g2H_mulVec_rawSeedAmp k)
  rw [g2ToC_g2SumList, sum_finRange_eq_sum_univ, g2ToC_mul, g2ToC_g2RawSeedAmp] at h1
  have hlhs :
      (∑ j : Fin 8, g2ToC (g2Mul (gIntToG2 (gH k j)) (g2RawSeedAmp j))) =
        (antiHeptagonHamiltonian *ᵥ fun b ↦ rawSeedAmp (bitsOfFin8.symm b)) (bitsOfFin8 k) := by
    rw [Matrix.mulVec, dotProduct, ← bitsOfFin8.sum_comp]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [g2ToC_mul, g2ToC_gIntToG2, gToC_gH, g2ToC_g2RawSeedAmp, Equiv.symm_apply_apply]
  have heig : g2ToC ⟨-1, -2, 0, 0⟩ = (antiHeptagonGroundEnergy : ℂ) := by
    simp only [g2ToC, antiHeptagonGroundEnergy, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
      Int.cast_zero, zero_mul, add_zero, Complex.ofReal_neg, Complex.ofReal_add,
      Complex.ofReal_one, Complex.ofReal_mul, Complex.ofReal_ofNat]
    ring
  rw [hlhs, heig] at h1
  exact h1

/-- `seedVec` is an eigenvector of `H = ∑_{A ∈ 𝒜} A` with eigenvalue `-(1 + 2√2)` (`app:seed`). -/
theorem antiHeptagonHamiltonian_mulVec_seedVec :
    antiHeptagonHamiltonian *ᵥ seedVec.ofLp = (antiHeptagonGroundEnergy : ℂ) • seedVec.ofLp := by
  ext b
  obtain ⟨k, rfl⟩ := bitsOfFin8.surjective b
  have hvec : seedVec.ofLp =
      ((rawSeedNorm⁻¹ : ℝ) : ℂ) • (fun c ↦ rawSeedAmp (bitsOfFin8.symm c)) := rfl
  rw [hvec, Matrix.mulVec_smul, Pi.smul_apply, rawSeedAmp_mulVec_H k]
  simp only [Pi.smul_apply, smul_eq_mul, Equiv.symm_apply_apply]
  ring

/-- Uniform expectation values (`eq:value_a`): every observable `A ∈ 𝒜` has expectation
`tr(ρ_min A) = -(1 + 2√2) / 7 = -a`. -/
theorem pauliExpect_seedState (i : Fin 7) :
    pauliExpect seedState (antiHeptagonRealization i) = -antiHeptagonExpVal := by
  have htr : (seedState * pauliMatrix (antiHeptagonRealization i)).trace =
      ((rawSeedNorm⁻¹ ^ 2 : ℝ) : ℂ) *
        ∑ k : Fin 8,
          star (rawSeedAmp k) *
            (pauliMatrix (antiHeptagonRealization i) *ᵥ
              fun b ↦ rawSeedAmp (bitsOfFin8.symm b)) (bitsOfFin8 k) := by
    have h1 : (seedState * pauliMatrix (antiHeptagonRealization i)).trace =
        ∑ b : Fin 3 → Bool,
          star (seedVec.ofLp b) * (pauliMatrix (antiHeptagonRealization i) *ᵥ seedVec.ofLp) b := by
      simp only [seedState, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, pureState_apply,
        Matrix.mulVec, dotProduct]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      ring
    rw [h1, ← bitsOfFin8.sum_comp, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hvec : seedVec.ofLp =
        ((rawSeedNorm⁻¹ : ℝ) : ℂ) • (fun c ↦ rawSeedAmp (bitsOfFin8.symm c)) := rfl
    rw [hvec, Matrix.mulVec_smul]
    simp only [Pi.smul_apply, smul_eq_mul, star_mul, Complex.star_def, Complex.conj_ofReal,
      Equiv.symm_apply_apply, Complex.ofReal_pow]
    ring
  have hraw (j : Fin 7) :
      (∑ k : Fin 8,
        star (rawSeedAmp k) *
          (pauliMatrix (antiHeptagonRealization j) *ᵥ
            fun b ↦ rawSeedAmp (bitsOfFin8.symm b)) (bitsOfFin8 k)).re =
      -(8 + 8 * Real.sqrt 2) := by
    have h1 := congrArg g2ToC (g2RawExpect j)
    rw [g2ToC_g2SumList, sum_finRange_eq_sum_univ] at h1
    have hlhs :
        (∑ k : Fin 8, g2ToC (g2Mul (g2Conj (g2RawSeedAmp k))
          (g2SumList (fun j' : Fin 8 ↦
            g2Mul (gIntToG2 (gPauliEntry (antiHeptagonLabel j) k j')) (g2RawSeedAmp j'))
            (List.finRange 8)))) =
        ∑ k : Fin 8,
          star (rawSeedAmp k) *
            (pauliMatrix (antiHeptagonRealization j) *ᵥ
              fun b ↦ rawSeedAmp (bitsOfFin8.symm b)) (bitsOfFin8 k) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [g2ToC_mul, g2ToC_conj, g2ToC_g2RawSeedAmp, g2ToC_g2SumList, sum_finRange_eq_sum_univ,
        Matrix.mulVec, dotProduct, ← bitsOfFin8.sum_comp]
      congr 1
      refine Finset.sum_congr rfl fun j' _ ↦ ?_
      rw [g2ToC_mul, g2ToC_gIntToG2, gToC_gPauliEntry, g2ToC_g2RawSeedAmp,
        Equiv.symm_apply_apply]
      rfl
    rw [hlhs] at h1
    rw [h1]
    simp [g2ToC]
    ring
  have hre := congrArg Complex.re (trace_mul_pauliMatrix_eq_ofReal
    isDensityMatrix_seedState.posSemidef.isHermitian (antiHeptagonRealization i))
  simp only [Complex.ofReal_re] at hre
  rw [← hre, htr, Complex.re_ofReal_mul, hraw i, inv_pow, rawSeedNorm_sq]
  unfold antiHeptagonExpVal
  have hden : (24 + 8 * Real.sqrt 2 : ℝ) ≠ 0 := by positivity
  field_simp [hden]
  ring_nf
  rw [show Real.sqrt 2 ^ 2 = 2 from Real.sq_sqrt (by norm_num)]
  ring

/-- Magnitude of every expectation value in `𝒜` on `seedState` equals `a = (1 + 2√2) / 7`
(`eq:value_a`). -/
theorem abs_pauliExpect_seedState (i : Fin 7) :
    |pauliExpect seedState (antiHeptagonRealization i)| = antiHeptagonExpVal := by
  rw [pauliExpect_seedState i, abs_neg, abs_of_pos antiHeptagonExpVal_pos]

private def gMatMul (A B : Fin 8 → Fin 8 → GInt) (i j : Fin 8) : GInt :=
  gSumList (fun k : Fin 8 ↦ gMul (A i k) (B k j)) (List.finRange 8)

private def gMatAdd (A B : Fin 8 → Fin 8 → GInt) (i j : Fin 8) : GInt :=
  gAdd (A i j) (B i j)

private def gMatSub (A B : Fin 8 → Fin 8 → GInt) (i j : Fin 8) : GInt :=
  gSub (A i j) (B i j)

private def gMatScale (c : ℤ) (A : Fin 8 → Fin 8 → GInt) (i j : Fin 8) : GInt :=
  gScale c (A i j)

private def gMatOne (i j : Fin 8) : GInt :=
  if i = j then gOne else gZero

private def gH2 : Fin 8 → Fin 8 → GInt := gMatMul gH gH
private def gH3 : Fin 8 → Fin 8 → GInt := gMatMul gH2 gH

private def gPoly1 : Fin 8 → Fin 8 → GInt :=
  gMatSub (gMatAdd gH2 (gMatScale 2 gH)) (gMatScale 7 gMatOne)

private def gPoly2 : Fin 8 → Fin 8 → GInt :=
  gMatAdd (gMatSub (gMatSub gH3 gH2) (gMatScale 9 gH)) gMatOne

private def gPolyH : Fin 8 → Fin 8 → GInt :=
  gMatMul gPoly1 gPoly2

private lemma gPolyH_eq_zero : ∀ i j : Fin 8, gPolyH i j = gZero := by
  decide

private lemma gToC_gMatMul (A B : Fin 8 → Fin 8 → GInt)
    (MA MB : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ)
    (hA : ∀ i j, gToC (A i j) = MA (bitsOfFin8 i) (bitsOfFin8 j))
    (hB : ∀ i j, gToC (B i j) = MB (bitsOfFin8 i) (bitsOfFin8 j)) (i j : Fin 8) :
    gToC (gMatMul A B i j) = (MA * MB) (bitsOfFin8 i) (bitsOfFin8 j) := by
  rw [gMatMul, gToC_gSumList, sum_finRange_eq_sum_univ, Matrix.mul_apply, ← bitsOfFin8.sum_comp]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [gToC_mul, hA i k, hB k j]

/-- Exact annihilating polynomial of `H = ∑_{A ∈ 𝒜} A`:
`(H^2 + 2H - 7I)(H^3 - H^2 - 9H + I) = 0`. -/
theorem antiHeptagonHamiltonian_minPoly :
    (antiHeptagonHamiltonian ^ 2 + (2 : ℂ) • antiHeptagonHamiltonian - (7 : ℂ) • 1) *
      (antiHeptagonHamiltonian ^ 3 - antiHeptagonHamiltonian ^ 2 -
        (9 : ℂ) • antiHeptagonHamiltonian + 1) = 0 := by
  have h2 (i j : Fin 8) :
      gToC (gH2 i j) = (antiHeptagonHamiltonian ^ 2) (bitsOfFin8 i) (bitsOfFin8 j) := by
    rw [sq]; exact gToC_gMatMul gH gH _ _ gToC_gH gToC_gH i j
  have h3 (i j : Fin 8) :
      gToC (gH3 i j) = (antiHeptagonHamiltonian ^ 3) (bitsOfFin8 i) (bitsOfFin8 j) := by
    rw [pow_succ]; exact gToC_gMatMul gH2 gH _ _ h2 gToC_gH i j
  have h1 (i j : Fin 8) :
      gToC (gMatOne i j) = (1 : Matrix (Fin 3 → Bool) _ ℂ) (bitsOfFin8 i) (bitsOfFin8 j) := by
    simp only [gMatOne, Matrix.one_apply, bitsOfFin8.injective.eq_iff]
    split_ifs <;> simp [gToC, gOne, gZero]
  let P1 : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ :=
    antiHeptagonHamiltonian ^ 2 + (2 : ℂ) • antiHeptagonHamiltonian - (7 : ℂ) • 1
  let P2 : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ :=
    antiHeptagonHamiltonian ^ 3 - antiHeptagonHamiltonian ^ 2 -
      (9 : ℂ) • antiHeptagonHamiltonian + 1
  have hp1 (i j : Fin 8) : gToC (gPoly1 i j) = P1 (bitsOfFin8 i) (bitsOfFin8 j) := by
    simp only [P1, gPoly1, gMatSub, gMatAdd, gMatScale, gToC_sub, gToC_add, gToC_scale,
      h2, gToC_gH, h1, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    norm_num
  have hp2 (i j : Fin 8) : gToC (gPoly2 i j) = P2 (bitsOfFin8 i) (bitsOfFin8 j) := by
    simp only [P2, gPoly2, gMatSub, gMatAdd, gMatScale, gToC_sub, gToC_add, gToC_scale,
      h3, h2, gToC_gH, h1, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    norm_num
  ext y z
  obtain ⟨i, rfl⟩ := bitsOfFin8.surjective y
  obtain ⟨j, rfl⟩ := bitsOfFin8.surjective z
  have hmul := gToC_gMatMul gPoly1 gPoly2 P1 P2 hp1 hp2 i j
  change (P1 * P2) (bitsOfFin8 i) (bitsOfFin8 j) = 0
  rw [← hmul, show gMatMul gPoly1 gPoly2 i j = gPolyH i j from rfl, gPolyH_eq_zero i j]
  simp [gToC, gZero]

/-- Every real eigenvalue of `H = ∑_{A ∈ 𝒜} A` is at least `-(1 + 2√2)` (`app:seed`). -/
theorem antiHeptagonHamiltonian_eigenvalue_ge {μ : ℝ} {v : (Fin 3 → Bool) → ℂ} (hv : v ≠ 0)
    (heig : antiHeptagonHamiltonian *ᵥ v = (μ : ℂ) • v) :
    antiHeptagonGroundEnergy ≤ μ := by
  have hpow2 : antiHeptagonHamiltonian ^ 2 *ᵥ v = ((μ ^ 2 : ℝ) : ℂ) • v := by
    rw [sq, ← Matrix.mulVec_mulVec, heig, Matrix.mulVec_smul, heig, smul_smul, sq,
      Complex.ofReal_mul]
  have hpow3 : antiHeptagonHamiltonian ^ 3 *ᵥ v = ((μ ^ 3 : ℝ) : ℂ) • v := by
    rw [pow_succ, ← Matrix.mulVec_mulVec, heig, Matrix.mulVec_smul, hpow2, smul_smul]
    congr 1
    push_cast
    ring
  have hp2v :
      (antiHeptagonHamiltonian ^ 3 - antiHeptagonHamiltonian ^ 2 -
        (9 : ℂ) • antiHeptagonHamiltonian + 1) *ᵥ v =
      (((μ ^ 3 - μ ^ 2 - 9 * μ + 1 : ℝ)) : ℂ) • v := by
    simp only [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      hpow3, hpow2, heig]
    ext b
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    push_cast
    ring
  have hp1v :
      (antiHeptagonHamiltonian ^ 2 + (2 : ℂ) • antiHeptagonHamiltonian - (7 : ℂ) • 1) *ᵥ v =
      (((μ ^ 2 + 2 * μ - 7 : ℝ)) : ℂ) • v := by
    simp only [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      hpow2, heig]
    ext b
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    push_cast
    ring
  have hzero :
      ((((μ ^ 2 + 2 * μ - 7) * (μ ^ 3 - μ ^ 2 - 9 * μ + 1) : ℝ)) : ℂ) • v = 0 := by
    calc ((((μ ^ 2 + 2 * μ - 7) * (μ ^ 3 - μ ^ 2 - 9 * μ + 1) : ℝ)) : ℂ) • v
        = ((μ ^ 3 - μ ^ 2 - 9 * μ + 1 : ℝ) : ℂ) • (((μ ^ 2 + 2 * μ - 7 : ℝ) : ℂ) • v) := by
            rw [smul_smul, Complex.ofReal_mul, mul_comm]
      _ = (antiHeptagonHamiltonian ^ 2 + (2 : ℂ) • antiHeptagonHamiltonian - (7 : ℂ) • 1) *ᵥ
            ((antiHeptagonHamiltonian ^ 3 - antiHeptagonHamiltonian ^ 2 -
              (9 : ℂ) • antiHeptagonHamiltonian + 1) *ᵥ v) := by
            rw [hp2v, Matrix.mulVec_smul, hp1v]
      _ = ((antiHeptagonHamiltonian ^ 2 + (2 : ℂ) • antiHeptagonHamiltonian - (7 : ℂ) • 1) *
            (antiHeptagonHamiltonian ^ 3 - antiHeptagonHamiltonian ^ 2 -
              (9 : ℂ) • antiHeptagonHamiltonian + 1)) *ᵥ v := by
            rw [Matrix.mulVec_mulVec]
      _ = 0 := by rw [antiHeptagonHamiltonian_minPoly, Matrix.zero_mulVec]
  have hrootC : (((μ ^ 2 + 2 * μ - 7) * (μ ^ 3 - μ ^ 2 - 9 * μ + 1) : ℝ) : ℂ) = 0 :=
    (smul_eq_zero.mp hzero).resolve_right hv
  have hroot : (μ ^ 2 + 2 * μ - 7) * (μ ^ 3 - μ ^ 2 - 9 * μ + 1) = 0 := by
    exact_mod_cast hrootC
  unfold antiHeptagonGroundEnergy
  rcases mul_eq_zero.mp hroot with hq | hc
  · have hsq : (μ + 1) ^ 2 = (2 * Real.sqrt 2) ^ 2 := by
      have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      nlinarith
    have habs : |μ + 1| = 2 * Real.sqrt 2 := by
      have := congrArg Real.sqrt hsq
      rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq (by positivity)] at this
    have hge : -(2 * Real.sqrt 2) ≤ μ + 1 := (abs_le.mp habs.le).1
    linarith
  · by_contra hlt
    push Not at hlt
    have hsq2 : (1 : ℝ) < Real.sqrt 2 := by
      rw [Real.lt_sqrt (by norm_num)]
      norm_num
    have hμ3 : μ + 3 < 0 := by linarith
    have hμ1 : μ - 1 < 0 := by linarith
    have hμp3 : μ - 3 < 0 := by linarith
    have hprod_neg : (μ + 3) * (μ - 1) * (μ - 3) < 0 := by nlinarith
    nlinarith

/-- Variational ground-state optimality (`app:seed`): every 3-qubit density matrix `ρ` satisfies
`-(1 + 2√2) ≤ Re(tr(ρ H))`, with equality attained by `seedState`. -/
theorem antiHeptagonHamiltonian_expect_ge {ρ : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ}
    (hρ : IsDensityMatrix ρ) :
    antiHeptagonGroundEnergy ≤ ((ρ * antiHeptagonHamiltonian).trace).re := by
  have hH := antiHeptagonHamiltonian_isHermitian
  let U : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ :=
    (hH.eigenvectorUnitary : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ)
  have hUU' : U * Uᴴ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using
      Matrix.mem_unitaryGroup_iff.mp hH.eigenvectorUnitary.2
  have hUHU : Uᴴ * antiHeptagonHamiltonian * U =
      Matrix.diagonal (fun b ↦ (hH.eigenvalues b : ℂ)) := by
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using
      hH.conjStarAlgAut_star_eigenvectorUnitary
  let ρ' : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ := Uᴴ * ρ * U
  have hρ' : IsDensityMatrix ρ' := by
    have hUct : (Uᴴ)ᴴ * Uᴴ = 1 := by simpa [conjTranspose_conjTranspose] using hUU'
    simpa [ρ', conjTranspose_conjTranspose] using hρ.conj_isometry hUct
  have htr : (ρ * antiHeptagonHamiltonian).trace =
      ∑ b : Fin 3 → Bool, ρ' b b * (hH.eigenvalues b : ℂ) := by
    calc (ρ * antiHeptagonHamiltonian).trace
        = ((U * Uᴴ) * ρ * (U * Uᴴ) * antiHeptagonHamiltonian).trace := by
            rw [hUU', Matrix.one_mul, Matrix.mul_one]
      _ = (ρ' * (Uᴴ * antiHeptagonHamiltonian * U)).trace := by
            dsimp only [ρ']
            rw [Matrix.mul_assoc U, Matrix.mul_assoc U, Matrix.mul_assoc U,
              Matrix.trace_mul_comm U]
            simp only [Matrix.mul_assoc]
      _ = (ρ' * Matrix.diagonal (fun b ↦ (hH.eigenvalues b : ℂ))).trace := by rw [hUHU]
      _ = ∑ b : Fin 3 → Bool, ρ' b b * (hH.eigenvalues b : ℂ) := by
            simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_diagonal]
  have hre : ((ρ * antiHeptagonHamiltonian).trace).re =
      ∑ b : Fin 3 → Bool, (ρ' b b).re * hH.eigenvalues b := by
    rw [htr, Complex.re_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [mul_comm, Complex.re_ofReal_mul, mul_comm]
  have hdiag_nn (b : Fin 3 → Bool) : 0 ≤ (ρ' b b).re :=
    (Complex.le_def.mp hρ'.posSemidef.diag_nonneg).1
  have hdiag_sum : ∑ b : Fin 3 → Bool, (ρ' b b).re = 1 := by
    have := congrArg Complex.re hρ'.trace_eq_one
    simpa [Matrix.trace, Complex.re_sum] using this
  have heig_ge (b : Fin 3 → Bool) : antiHeptagonGroundEnergy ≤ hH.eigenvalues b := by
    refine antiHeptagonHamiltonian_eigenvalue_ge (v := (hH.eigenvectorBasis b).ofLp) ?_ ?_
    · intro h0
      have hnorm : ‖hH.eigenvectorBasis b‖ = 1 := hH.eigenvectorBasis.orthonormal.1 b
      have h0' : hH.eigenvectorBasis b = 0 := by
        ext k; exact congrFun h0 k
      rw [h0', norm_zero] at hnorm
      norm_num at hnorm
    · simpa [RCLike.ofReal_real_eq_id] using hH.mulVec_eigenvectorBasis b
  rw [hre]
  calc antiHeptagonGroundEnergy
      = (∑ b : Fin 3 → Bool, (ρ' b b).re) * antiHeptagonGroundEnergy := by rw [hdiag_sum, one_mul]
    _ = ∑ b : Fin 3 → Bool, (ρ' b b).re * antiHeptagonGroundEnergy := Finset.sum_mul _ _ _
    _ ≤ ∑ b : Fin 3 → Bool, (ρ' b b).re * hH.eigenvalues b :=
        Finset.sum_le_sum fun b _ ↦ mul_le_mul_of_nonneg_left (heig_ge b) (hdiag_nn b)

/-- Strict separation `2 = α(C̄_7) < (9 + 4√2) / 7 ≤ β(C̄_7)` (`main.tex:633`). -/
theorem antiHeptagon_beta_lower_bound :
    (9 + 4 * Real.sqrt 2) / 7 ≤ betaNumber antiHeptagon := by
  have hle := sum_pauliExpect_sq_le_betaNumber antiHeptagonRealization isDensityMatrix_seedState
  have hsum : ∑ i : Fin 7, pauliExpect seedState (antiHeptagonRealization i) ^ 2 =
      (9 + 4 * Real.sqrt 2) / 7 := by
    simp_rw [pauliExpect_seedState, neg_sq, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, antiHeptagonExpVal]
    ring_nf
    rw [show Real.sqrt 2 ^ 2 = 2 from Real.sq_sqrt (by norm_num)]
    ring
  linarith

/-- The anti-heptagon satisfies `α(C̄_7) < β(C̄_7)` (`main.tex:633`). -/
theorem antiHeptagon_alpha_lt_beta :
    (antiHeptagon.indepNum : ℝ) < betaNumber antiHeptagon := by
  rw [antiHeptagon_indepNum]
  have hlb := antiHeptagon_beta_lower_bound
  have hsq2 : (1.4 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  push_cast
  linarith

end SeedState

/-! ### 4. Amplified Family, Theorem `thm:A_details`, Corollary `cor:scaling`, and Theorem A -/

section AmplificationAndTheoremA

/-- Number of qubits hosting the `m`-fold amplified anti-heptagon realization `𝒜^m`. -/
def ampQubits (m : ℕ) : ℕ :=
  lexPowQubits (Fintype.card (Fin 7)) 3 m

/-- Amplified Pauli realization `𝒜^m = 𝒜^{lex m}` of `C̄_7^{lex m}` (`eq:amp_obs`). -/
noncomputable def ampRealization (m : ℕ) :
    lexPow antiHeptagon m ↪g pauliAnticommGraph (ampQubits m) :=
  lexPowRealization antiHeptagonRealization m

/-- Amplified product state `ρ_m = ρ_min^{⊗ K_m}` (`eq:amp_state`). -/
noncomputable def ampState (m : ℕ) :
    Matrix (Fin (ampQubits m) → Bool) (Fin (ampQubits m) → Bool) ℂ :=
  lexPowState (Fintype.card (Fin 7)) seedState m

/-- `ampState m` is a density matrix for every `m`. -/
theorem isDensityMatrix_ampState (m : ℕ) : IsDensityMatrix (ampState m) :=
  isDensityMatrix_lexPowState (Fintype.card (Fin 7)) isDensityMatrix_seedState m

/-- Every amplified observable `A ∈ 𝒜^m` has exact expectation magnitude `a^m` on `ρ_m`
(`main.tex:532`). -/
theorem abs_pauliExpect_ampState (m : ℕ) (x : Fin m → Fin 7) :
    |pauliExpect (ampState m) (ampRealization m x)| = antiHeptagonExpVal ^ m := by
  have hexp := pauliExpect_lexPowRealization antiHeptagonRealization isDensityMatrix_seedState m x
  change |pauliExpect (lexPowState (Fintype.card (Fin 7)) seedState m)
    (lexPowRealization antiHeptagonRealization m x)| = _
  rw [hexp, Finset.abs_prod]
  simp [abs_pauliExpect_seedState]

/-- Core lower bound for any real exponent `s`:
`χ_f(B_{a^m}(ρ_m)) · (a^m)^s ≥ ((7 / 2) · a^s)^m` (`main.tex:591`). -/
theorem chifBigExpectation_ampState_rpow_ge (m : ℕ) (s : ℝ) :
    ((7 / 2 : ℝ) * antiHeptagonExpVal ^ s) ^ m ≤
      chifBigExpectation (ampQubits m) (ampState m) (antiHeptagonExpVal ^ m) *
        (antiHeptagonExpVal ^ m) ^ s := by
  have hle : fractionalChromaticNumber (lexPow antiHeptagon m) ≤
      chifBigExpectation (ampQubits m) (ampState m) (antiHeptagonExpVal ^ m) := by
    refine fractionalChromaticNumber_le_chifBigExpectation (ampRealization m) fun x ↦ ?_
    rw [norm_trace_mul_pauliMatrix (isDensityMatrix_ampState m), abs_pauliExpect_ampState m x]
  rw [fractionalChromaticNumber_lexPow, antiHeptagon_fractionalChromaticNumber] at hle
  have hrpow_pos : 0 ≤ (antiHeptagonExpVal ^ m) ^ s :=
    Real.rpow_nonneg (pow_nonneg antiHeptagonExpVal_pos.le m) s
  have hpow_eq : (antiHeptagonExpVal ^ m) ^ s = (antiHeptagonExpVal ^ s) ^ m := by
    rw [← Real.rpow_natCast antiHeptagonExpVal m, ← Real.rpow_mul antiHeptagonExpVal_pos.le,
      mul_comm, Real.rpow_mul antiHeptagonExpVal_pos.le, Real.rpow_natCast]
  calc ((7 / 2 : ℝ) * antiHeptagonExpVal ^ s) ^ m
      = (7 / 2 : ℝ) ^ m * (antiHeptagonExpVal ^ s) ^ m := mul_pow _ _ m
    _ = (7 / 2 : ℝ) ^ m * (antiHeptagonExpVal ^ m) ^ s := by rw [hpow_eq]
    _ ≤ chifBigExpectation (ampQubits m) (ampState m) (antiHeptagonExpVal ^ m) *
          (antiHeptagonExpVal ^ m) ^ s := mul_le_mul_of_nonneg_right hle hrpow_pos

/-- **Theorem `thm:A_details` (`eq:main_inequality_1`)**: for every `m : ℕ`,
`χ_f(B_{a^m}(ρ_m)) · (a^m)^2 ≥ ((9 + 4√2) / 14)^m`. -/
theorem theorem_A_details (m : ℕ) :
    ((9 + 4 * Real.sqrt 2) / 14) ^ m ≤
      chifBigExpectation (ampQubits m) (ampState m) (antiHeptagonExpVal ^ m) *
        (antiHeptagonExpVal ^ m) ^ 2 := by
  have h := chifBigExpectation_ampState_rpow_ge m 2
  have hbase : (7 / 2 : ℝ) * antiHeptagonExpVal ^ (2 : ℝ) = (9 + 4 * Real.sqrt 2) / 14 := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, antiHeptagonExpVal]
    ring_nf
    rw [show Real.sqrt 2 ^ 2 = 2 from Real.sq_sqrt (by norm_num)]
    ring
  rw [hbase] at h
  simpa only [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] using h

private lemma exists_pow_gt_real {a : ℝ} (ha : 1 < a) (B : ℝ) :
    ∃ m : ℕ, 1 ≤ m ∧ B < a ^ m := by
  have hδ : 0 < a - 1 := sub_pos.mpr ha
  obtain ⟨k, hk⟩ := exists_nat_gt (max B 0 / (a - 1))
  refine ⟨k + 1, Nat.succ_pos k, ?_⟩
  have hbern := one_add_mul_le_pow (show (-2 : ℝ) ≤ a - 1 by linarith) (k + 1)
  have hadd : 1 + (a - 1) = a := by ring
  rw [hadd] at hbern
  have hmul : max B 0 < (k : ℝ) * (a - 1) := (div_lt_iff₀ hδ).mp hk
  have h1 : (k : ℝ) * (a - 1) < ((k + 1 : ℕ) : ℝ) * (a - 1) := by
    push_cast
    nlinarith
  linarith [le_max_left B 0]

/-- **Refutation of Conjecture 13 via the anti-heptagon (`thm:A_details`, `main.tex:540-576`)**. -/
theorem not_fractionalColoringConjecture_of_antiHeptagon : ¬ FractionalColoringConjecture := by
  intro hFCC
  obtain ⟨C, hC⟩ := fractionalColoringConjecture_iff.mp hFCC
  have hbase_gt : (1 : ℝ) < (9 + 4 * Real.sqrt 2) / 14 := by
    have hsq2 : (1.4 : ℝ) < Real.sqrt 2 := by
      rw [Real.lt_sqrt (by norm_num)]
      norm_num
    linarith
  obtain ⟨m, hm1, hm⟩ := exists_pow_gt_real hbase_gt C
  have hε_pos : 0 < antiHeptagonExpVal ^ m := pow_pos antiHeptagonExpVal_pos m
  have hε_lt : antiHeptagonExpVal ^ m < 1 :=
    pow_lt_one₀ antiHeptagonExpVal_pos.le antiHeptagonExpVal_lt_one (by omega)
  have hupper := hC (ampQubits m) (ampState m) (isDensityMatrix_ampState m)
    (antiHeptagonExpVal ^ m) hε_pos hε_lt
  have hlower := theorem_A_details m
  linarith

/-- Elementary 4-term odd Taylor polynomial for `log((1 + u) / (1 - u))`. -/
private noncomputable def logAtanhPoly (u : ℝ) : ℝ :=
  2 * (u + u ^ 3 / 3 + u ^ 5 / 5 + u ^ 7 / 7)

private lemma hasDerivAt_log_one_add_div_one_sub {t : ℝ} (ht1 : -1 < t) (ht2 : t < 1) :
    HasDerivAt (fun x ↦ Real.log ((1 + x) / (1 - x))) (2 / (1 - t ^ 2)) t := by
  have hpos1 : (0 : ℝ) < 1 + t := by linarith
  have hpos2 : (0 : ℝ) < 1 - t := by linarith
  have hne : (1 - t ^ 2 : ℝ) ≠ 0 := by nlinarith
  have h1 : HasDerivAt (fun x : ℝ ↦ 1 + x) 1 t := (hasDerivAt_id t).const_add 1
  have h2 : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) t := by
    have hneg : HasDerivAt (fun x : ℝ ↦ 1 + (-x)) (-1) t := (hasDerivAt_id t).neg.const_add 1
    simpa [sub_eq_add_neg] using hneg
  have hdiv : HasDerivAt (fun x ↦ (1 + x) / (1 - x))
      ((1 * (1 - t) - (1 + t) * (-1)) / (1 - t) ^ 2) t := h1.div h2 hpos2.ne'
  have hlog := hdiv.log (div_pos hpos1 hpos2).ne'
  convert hlog using 1
  field_simp [hpos1.ne', hpos2.ne', hne]
  ring

private lemma hasDerivAt_logAtanhPoly (t : ℝ) :
    HasDerivAt logAtanhPoly (2 * (1 + t ^ 2 + t ^ 4 + t ^ 6)) t := by
  unfold logAtanhPoly
  have hd1 : HasDerivAt (fun x : ℝ ↦ x) 1 t := hasDerivAt_id t
  have hd3 : HasDerivAt (fun x : ℝ ↦ x ^ 3 / 3) (t ^ 2) t := by
    convert ((hasDerivAt_pow 3 t).div_const 3) using 1; ring
  have hd5 : HasDerivAt (fun x : ℝ ↦ x ^ 5 / 5) (t ^ 4) t := by
    convert ((hasDerivAt_pow 5 t).div_const 5) using 1; ring
  have hd7 : HasDerivAt (fun x : ℝ ↦ x ^ 7 / 7) (t ^ 6) t := by
    convert ((hasDerivAt_pow 7 t).div_const 7) using 1; ring
  exact (((hd1.add hd3).add hd5).add hd7).const_mul 2

private lemma logAtanhPoly_le_log {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    logAtanhPoly u ≤ Real.log ((1 + u) / (1 - u)) := by
  let f : ℝ → ℝ := fun t ↦ Real.log ((1 + t) / (1 - t)) - logAtanhPoly t
  have hf_deriv : ∀ t ∈ Set.Icc (0 : ℝ) u,
      HasDerivAt f (2 * t ^ 8 / (1 - t ^ 2)) t := by
    intro t ht
    have hlt1 : t < 1 := lt_of_le_of_lt ht.2 hu1
    have hgt1 : -1 < t := by linarith [ht.1]
    have hsub := (hasDerivAt_log_one_add_div_one_sub hgt1 hlt1).sub (hasDerivAt_logAtanhPoly t)
    convert hsub using 1
    have hne : 1 - t ^ 2 ≠ 0 := by nlinarith
    field_simp [hne]
    ring
  have hf_mono : MonotoneOn f (Set.Icc 0 u) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 u) ?_ ?_ ?_
    · exact fun t ht ↦ (hf_deriv t ht).continuousAt.continuousWithinAt
    · exact fun t ht ↦ (hf_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have hmem : t ∈ Set.Icc (0 : ℝ) u := interior_subset ht
      rw [(hf_deriv t hmem).deriv]
      have hden : 0 < 1 - t ^ 2 := by nlinarith [hmem.1, hmem.2]
      positivity
  have h0u := hf_mono (Set.left_mem_Icc.mpr hu0) (Set.right_mem_Icc.mpr hu0) hu0
  have hf0 : f 0 = 0 := by simp [f, logAtanhPoly]
  rw [hf0] at h0u
  linarith

private lemma log_le_logAtanhPoly_add {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    Real.log ((1 + u) / (1 - u)) ≤ logAtanhPoly u + 2 * u ^ 9 / (9 * (1 - u ^ 2)) := by
  let c : ℝ := 2 / (9 * (1 - u ^ 2))
  let g : ℝ → ℝ := fun t ↦ logAtanhPoly t + c * t ^ 9 - Real.log ((1 + t) / (1 - t))
  have hg_deriv : ∀ t ∈ Set.Icc (0 : ℝ) u,
      HasDerivAt g (2 * t ^ 8 / (1 - u ^ 2) - 2 * t ^ 8 / (1 - t ^ 2)) t := by
    intro t ht
    have hlt1 : t < 1 := lt_of_le_of_lt ht.2 hu1
    have hgt1 : -1 < t := by linarith [ht.1]
    have hdc : HasDerivAt (fun x : ℝ ↦ c * x ^ 9) (c * (9 * t ^ 8)) t := by
      simpa using (hasDerivAt_pow 9 t).const_mul c
    have hd := ((hasDerivAt_logAtanhPoly t).add hdc).sub
      (hasDerivAt_log_one_add_div_one_sub hgt1 hlt1)
    convert hd using 1
    have hne1 : 1 - t ^ 2 ≠ 0 := by nlinarith
    have hne2 : 1 - u ^ 2 ≠ 0 := by nlinarith
    dsimp only [c]
    field_simp [hne1, hne2]
    ring
  have hg_mono : MonotoneOn g (Set.Icc 0 u) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 u) ?_ ?_ ?_
    · exact fun t ht ↦ (hg_deriv t ht).continuousAt.continuousWithinAt
    · exact fun t ht ↦ (hg_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have hmem : t ∈ Set.Icc (0 : ℝ) u := interior_subset ht
      rw [(hg_deriv t hmem).deriv]
      have hden1 : 0 < 1 - u ^ 2 := by nlinarith
      have hden2 : 0 < 1 - t ^ 2 := by nlinarith [hmem.1, hmem.2]
      have hle : 1 - u ^ 2 ≤ 1 - t ^ 2 := by nlinarith [hmem.1, hmem.2]
      have hinv : (1 - t ^ 2)⁻¹ ≤ (1 - u ^ 2)⁻¹ := inv_anti₀ hden1 hle
      have hmul := mul_le_mul_of_nonneg_left hinv (show 0 ≤ 2 * t ^ 8 by positivity)
      simp only [← div_eq_mul_inv] at hmul
      linarith
  have h0u := hg_mono (Set.left_mem_Icc.mpr hu0) (Set.right_mem_Icc.mpr hu0) hu0
  have hg0 : g 0 = 0 := by simp [g, logAtanhPoly]
  rw [hg0] at h0u
  have hrew : c * u ^ 9 = 2 * u ^ 9 / (9 * (1 - u ^ 2)) := by dsimp only [c]; ring
  linarith

/-- Rigorous numerical bound (`cor:scaling`, `main.tex:606`):
`2.07598 < -log(7/2) / log(a)`. -/
theorem scaling_exponent_gt_two_point_zero_seven_five_nine_eight :
    (2.07598 : ℝ) < -Real.log (7 / 2) / Real.log antiHeptagonExpVal := by
  have hinv_a : antiHeptagonExpVal⁻¹ = 2 * Real.sqrt 2 - 1 := by
    unfold antiHeptagonExpVal
    have hpos : (1 + 2 * Real.sqrt 2 : ℝ) ≠ 0 := by positivity
    field_simp [hpos]
    ring_nf
    rw [show Real.sqrt 2 ^ 2 = 2 from Real.sq_sqrt (by norm_num)]
    ring
  have hlog_neg : Real.log antiHeptagonExpVal < 0 :=
    Real.log_neg antiHeptagonExpVal_pos antiHeptagonExpVal_lt_one
  have hlog_inv : -Real.log antiHeptagonExpVal = Real.log (2 * Real.sqrt 2 - 1) := by
    rw [← Real.log_inv, hinv_a]
  have hq_gt : 2 * Real.sqrt 2 - 1 < (12671 / 6930 : ℝ) := by
    have hsq : (2 * Real.sqrt 2) ^ 2 < ((12671 / 6930 : ℝ) + 1) ^ 2 := by
      have h2 : (2 * Real.sqrt 2) ^ 2 = 8 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
      rw [h2]; norm_num
    nlinarith [Real.sqrt_nonneg 2]
  have hlog_a_lt : -Real.log antiHeptagonExpVal < Real.log (12671 / 6930 : ℝ) := by
    rw [hlog_inv]
    have hpos_a : 0 < 2 * Real.sqrt 2 - 1 := by
      have : (1 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
      linarith
    exact Real.log_lt_log hpos_a hq_gt
  have hlog54_lb : logAtanhPoly (1 / 9) ≤ Real.log (5 / 4 : ℝ) := by
    have h := logAtanhPoly_le_log (u := 1 / 9) (by norm_num) (by norm_num)
    convert h using 2; norm_num
  have hlog54_ub :
      Real.log (5 / 4 : ℝ) ≤
        logAtanhPoly (1 / 9) + 2 * (1 / 9 : ℝ) ^ 9 / (9 * (1 - (1 / 9 : ℝ) ^ 2)) := by
    have h := log_le_logAtanhPoly_add (u := 1 / 9) (by norm_num) (by norm_num)
    convert h using 2; norm_num
  have hlog1_ub :
      Real.log (15625 / 14336 : ℝ) ≤
        logAtanhPoly (1289 / 29961) +
          2 * (1289 / 29961 : ℝ) ^ 9 / (9 * (1 - (1289 / 29961 : ℝ) ^ 2)) := by
    have h := log_le_logAtanhPoly_add (u := 1289 / 29961) (by norm_num) (by norm_num)
    convert h using 2; norm_num
  have hlog2_lb : logAtanhPoly (27653 / 838597) ≤ Real.log (866250 / 810944 : ℝ) := by
    have h := logAtanhPoly_le_log (u := 27653 / 838597) (by norm_num) (by norm_num)
    convert h using 2; norm_num
  have hlog72_id : Real.log (7 / 2 : ℝ) = 6 * Real.log (5 / 4) - Real.log (15625 / 14336) := by
    have h1 : (7 / 2 : ℝ) = (5 / 4 : ℝ) ^ 6 / (15625 / 14336 : ℝ) := by norm_num
    rw [h1, Real.log_div (by positivity) (by positivity), Real.log_pow]
    norm_num
  have hlogq_id : Real.log (12671 / 6930 : ℝ) =
      3 * Real.log (5 / 4) - Real.log (866250 / 810944) := by
    have h1 : (12671 / 6930 : ℝ) = (5 / 4 : ℝ) ^ 3 / (866250 / 810944 : ℝ) := by norm_num
    rw [h1, Real.log_div (by positivity) (by positivity), Real.log_pow]
    norm_num
  have hlog72_ge :
      6 * logAtanhPoly (1 / 9) -
        (logAtanhPoly (1289 / 29961) +
          2 * (1289 / 29961 : ℝ) ^ 9 / (9 * (1 - (1289 / 29961 : ℝ) ^ 2))) ≤
      Real.log (7 / 2 : ℝ) := by linarith
  have hlogq_le :
      Real.log (12671 / 6930 : ℝ) ≤
        3 * (logAtanhPoly (1 / 9) + 2 * (1 / 9 : ℝ) ^ 9 / (9 * (1 - (1 / 9 : ℝ) ^ 2))) -
          logAtanhPoly (27653 / 838597) := by linarith
  have hrat :
      (2.07598 : ℝ) *
        (3 * (logAtanhPoly (1 / 9) + 2 * (1 / 9 : ℝ) ^ 9 / (9 * (1 - (1 / 9 : ℝ) ^ 2))) -
          logAtanhPoly (27653 / 838597)) <
      6 * logAtanhPoly (1 / 9) -
        (logAtanhPoly (1289 / 29961) +
          2 * (1289 / 29961 : ℝ) ^ 9 / (9 * (1 - (1289 / 29961 : ℝ) ^ 2))) := by
    unfold logAtanhPoly
    norm_num
  have hmain : (2.07598 : ℝ) * (-Real.log antiHeptagonExpVal) < Real.log (7 / 2 : ℝ) := by
    nlinarith
  have hpos_den : 0 < -Real.log antiHeptagonExpVal := by linarith
  rw [neg_div, ← div_neg, lt_div_iff₀ hpos_den]
  exact hmain

/-- General exponent amplification (`main.tex:587-607`): for any exponent
`s < -log(7/2) / log(a)`, we have `(7 / 2) * a^s > 1`, so `χ_f(B_{ε_m}(ρ_m)) · ε_m^s` grows
exponentially and is unbounded as `m → ∞`. -/
theorem antiHeptagon_base_gt_one_of_lt_exponent {s : ℝ}
    (hs : s < -Real.log (7 / 2) / Real.log antiHeptagonExpVal) :
    (1 : ℝ) < (7 / 2 : ℝ) * antiHeptagonExpVal ^ s := by
  have hlog_neg : Real.log antiHeptagonExpVal < 0 :=
    Real.log_neg antiHeptagonExpVal_pos antiHeptagonExpVal_lt_one
  have hpos_den : 0 < -Real.log antiHeptagonExpVal := by linarith
  rw [neg_div, ← div_neg, lt_div_iff₀ hpos_den] at hs
  have hlog_pos : 0 < Real.log ((7 / 2 : ℝ) * antiHeptagonExpVal ^ s) := by
    rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos antiHeptagonExpVal_pos s).ne',
      Real.log_rpow antiHeptagonExpVal_pos]
    linarith
  have hexp := Real.exp_lt_exp.mpr hlog_pos
  rw [Real.exp_zero, Real.exp_log (mul_pos (by norm_num)
    (Real.rpow_pos_of_pos antiHeptagonExpVal_pos s))] at hexp
  exact hexp

/-- **Corollary `cor:scaling` (`main.tex:581-611`)**: for lexicographic powers of the
anti-heptagon, `χ_f(B_{ε_m}(ρ_m))` scales as `Ω(ε_m^{-2.07598})`; in fact
`χ_f(B_{ε_m}(ρ_m)) ≥ ε_m^{-2.07598}` for all `m ≥ 1` and `χ_f(B_{ε_m}(ρ_m)) · ε_m^{2.07598}` is
unbounded as `m → ∞`. -/
theorem corollary_scaling :
    (∀ m : ℕ, 1 ≤ m →
      (antiHeptagonExpVal ^ m) ^ (-(2.07598 : ℝ)) ≤
        chifBigExpectation (ampQubits m) (ampState m) (antiHeptagonExpVal ^ m)) ∧
    (∀ C : ℝ, ∃ m : ℕ, 1 ≤ m ∧
      C < chifBigExpectation (ampQubits m) (ampState m) (antiHeptagonExpVal ^ m) *
        (antiHeptagonExpVal ^ m) ^ (2.07598 : ℝ)) := by
  have hbase : (1 : ℝ) < (7 / 2 : ℝ) * antiHeptagonExpVal ^ (2.07598 : ℝ) :=
    antiHeptagon_base_gt_one_of_lt_exponent scaling_exponent_gt_two_point_zero_seven_five_nine_eight
  constructor
  · intro m hm
    have hge := chifBigExpectation_ampState_rpow_ge m 2.07598
    have hpow1 : (1 : ℝ) ≤ ((7 / 2 : ℝ) * antiHeptagonExpVal ^ (2.07598 : ℝ)) ^ m :=
      one_le_pow₀ hbase.le
    have hpos : 0 < (antiHeptagonExpVal ^ m) ^ (2.07598 : ℝ) :=
      Real.rpow_pos_of_pos (pow_pos antiHeptagonExpVal_pos m) _
    rw [Real.rpow_neg (pow_nonneg antiHeptagonExpVal_pos.le m), inv_le_iff_one_le_mul₀ hpos,
      mul_comm]
    linarith
  · intro C
    obtain ⟨m, hm1, hm⟩ := exists_pow_gt_real hbase C
    refine ⟨m, hm1, ?_⟩
    have hge := chifBigExpectation_ampState_rpow_ge m 2.07598
    linarith

/-- **Theorem A (`thm:thmA`, `main.tex:193-195`)**: Conjecture 13 is false; explicitly, there
exists a family of quantum states `ρ_m` on `n_m` qubits and errors `ε_m ∈ (0, 1)` such that
`χ_f(B_{ε_m}(ρ_m))` scales as `Ω(ε_m^{-2.07598})` (and `χ_f(B_{ε_m}(ρ_m)) · ε_m^2` is
unbounded). -/
theorem theorem_A :
    ¬ FractionalColoringConjecture ∧
    (∀ C : ℝ, ∃ m : ℕ, 1 ≤ m ∧
      0 < antiHeptagonExpVal ^ m ∧ antiHeptagonExpVal ^ m < 1 ∧
      IsDensityMatrix (ampState m) ∧
      C < chifBigExpectation (ampQubits m) (ampState m) (antiHeptagonExpVal ^ m) *
        (antiHeptagonExpVal ^ m) ^ (2.07598 : ℝ)) := by
  refine ⟨not_fractionalColoringConjecture_of_antiHeptagon, fun C ↦ ?_⟩
  obtain ⟨m, hm1, hgt⟩ := corollary_scaling.2 C
  exact ⟨m, hm1, pow_pos antiHeptagonExpVal_pos m,
    pow_lt_one₀ antiHeptagonExpVal_pos.le antiHeptagonExpVal_lt_one (by omega),
    isDensityMatrix_ampState m, hgt⟩

end AmplificationAndTheoremA

end Papers.arxiv_2608_20113
