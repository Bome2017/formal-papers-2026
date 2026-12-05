module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ayanava Dasgupta, Naqueeb Ahmad Warsi,
   Premanshu Chatterjee, "Uniqueness, Cramér-Rao Efficiency and Concentration Bounds for Quantum
   U-Statistics", arXiv:2609.08745 (v1), https://arxiv.org/abs/2609.08745. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_08745.PolyKernel

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.RealDeriv

/-!
# Quantum Information Examples, SWAP Operator, and Table 1 Closed-Form Kernels

This module formalizes Section I (lines 387–416), Table 1
(`\label{tab:quantum_functional_kernels_hoeffding}`, lines 1346–1369), and the closed-form local
kernels and marginal identities of `arXiv:2609.08745v1` under standard Lean axioms:
1. 2-copy SWAP unitary `swapMatrix` (`\mathbb{S}`) and degree-1/degree-2 kernel reductions.
2. Table 1 Row 1: Hilbert-Schmidt inner product `hsInnerPoly` (`Tr[ρ σ]`).
3. Table 1 Rows 3 & 4: State purity `purityPoly` and `k`-th order purity `kPurityPoly`.
4. Table 1 Row 2: Squared Hilbert-Schmidt distance `hsDistSqPoly` (`Tr[(ρ - σ)^2]`).
5. Table 1 Row 6: Maximal `χ²`-divergence `maxChi2Poly` (`Tr[ρ^2 σ⁻¹] - 1`).
6. Table 1 Row 7: Sandwiched `χ²`-divergence `sandChi2Poly` (`Tr[ρ σ^{-1/2} ρ σ^{-1/2}] - 1`).
7. Table 1 Row 5: Bures `χ²`-divergence `buresChi2SpectralPoly`, `buresOmegaSpectral`, and
   weighted SWAP `buresWeightedSwap` (`\mathbb{S}_σ`) with its eigenbasis ket-bra form.
8. Example 7: Krylov shadow tomography polynomial `krylovTkPoly`,
   analytical gradient `polyGrad_krylovTkPoly`, and first-order marginal kernel.

## Main declarations

* `Papers.arxiv_2609_08745.swapMatrix`, `Papers.arxiv_2609_08745.backwardCycle_two`,
  `Papers.arxiv_2609_08745.swapMatrix_conj_piKronecker`,
  `Papers.arxiv_2609_08745.swapMatrix_mul_piKronecker_trace`.
* `Papers.arxiv_2609_08745.hsInnerPoly`, `Papers.arxiv_2609_08745.genericSymKernel_hsInnerPoly`,
  `Papers.arxiv_2609_08745.firstMarginalKernel_genericSymKernel_hsInnerPoly`.
* `Papers.arxiv_2609_08745.kPurityPoly`, `Papers.arxiv_2609_08745.purityPoly`,
  `Papers.arxiv_2609_08745.genericSymKernel_kPurityPoly`,
  `Papers.arxiv_2609_08745.genericSymKernel_purityPoly`.
* `Papers.arxiv_2609_08745.hsDistSqPoly`, `Papers.arxiv_2609_08745.maxChi2Poly`,
  `Papers.arxiv_2609_08745.sandChi2Poly`,
  `Papers.arxiv_2609_08745.genericSymKernel_hsDistSqPoly`,
  `Papers.arxiv_2609_08745.genericSymKernel_maxChi2Poly`,
  `Papers.arxiv_2609_08745.genericSymKernel_sandChi2Poly`.
* `Papers.arxiv_2609_08745.buresSpectralProj`, `Papers.arxiv_2609_08745.buresOmegaSpectral`,
  `Papers.arxiv_2609_08745.buresWeightedSwap`, `Papers.arxiv_2609_08745.buresChi2SpectralPoly`,
  `Papers.arxiv_2609_08745.genericSymKernel_buresChi2SpectralPoly`.
* `Papers.arxiv_2609_08745.krylovCoeff`, `Papers.arxiv_2609_08745.krylovTkPoly`,
  `Papers.arxiv_2609_08745.polyGrad_krylovTkPoly`,
  `Papers.arxiv_2609_08745.firstMarginalKernel_genericSymKernel_krylovTkPoly`.

## Source correspondence & errata

Source: `main.tex` (`arXiv:2609.08745v1`, Section I lines
387–416, Section III line 808, Table 1 lines 1346–1369). Errata: None.
-/

@[expose] public section

noncomputable section

open scoped ComplexOrder Kronecker Matrix MatrixOrder

namespace Papers.arxiv_2609_08745

section SwapOperator

/-! ### 2-Copy SWAP Operator `\mathbb{S}` and Kernel Reduction Helpers -/

/-- The 2-copy SWAP permutation unitary `\mathbb{S} = P_{(0\ 1)}` on `Fin 2 → d`
(Section I/II-A/III and Table 1, line 1368). -/
def swapMatrix (d : Type*) [DecidableEq d] : Matrix (Fin 2 → d) (Fin 2 → d) ℂ :=
  permMatrix (d := d) (Equiv.swap (0 : Fin 2) 1)

theorem swapMatrix_def (d : Type*) [DecidableEq d] :
    swapMatrix d = permMatrix (d := d) (Equiv.swap (0 : Fin 2) 1) := rfl

/-- The 2-copy backward cycle `backwardCycle 2` equals the transposition `Equiv.swap 0 1`. -/
theorem backwardCycle_two : backwardCycle 2 = Equiv.swap (0 : Fin 2) 1 := by
  ext i; fin_cases i <;> decide

theorem swapMatrix_eq_permMatrix_backwardCycle (d : Type*) [DecidableEq d] :
    swapMatrix d = permMatrix (d := d) (backwardCycle 2) := by
  rw [swapMatrix_def, backwardCycle_two]

theorem swapMatrix_apply (d : Type*) [DecidableEq d] (x y : Fin 2 → d) :
    swapMatrix d x y = if x 1 = y 0 ∧ x 0 = y 1 then 1 else 0 := by
  rw [swapMatrix_def, permMatrix_apply]
  have hiff : x ∘ Equiv.swap (0 : Fin 2) 1 = y ↔ x 1 = y 0 ∧ x 0 = y 1 := by
    simp only [funext_iff, Fin.forall_fin_two, Function.comp_apply, Equiv.swap_apply_left,
      Equiv.swap_apply_right]
  by_cases h : x 1 = y 0 ∧ x 0 = y 1
  · simp [h, hiff.mpr h]
  · simp [h, mt hiff.mp h]

@[simp]
theorem swapMatrix_conjTranspose (d : Type*) [DecidableEq d] :
    (swapMatrix d)ᴴ = swapMatrix d := by
  rw [swapMatrix_def, permMatrix_conjTranspose, Equiv.swap_inv]

theorem isHermitian_swapMatrix (d : Type*) [DecidableEq d] :
    (swapMatrix d).IsHermitian :=
  swapMatrix_conjTranspose d

private lemma piKronecker_two_apply {d : Type*} (A B : Matrix d d ℂ) (x y : Fin 2 → d) :
    Matrix.piKronecker ![A, B] x y = A (x 0) (y 0) * B (x 1) (y 1) := by
  simp [Matrix.piKronecker_apply, Fin.prod_univ_two]

private lemma piKronecker_two_eq_finCases {d : Type*} (A B : Matrix d d ℂ) :
    Matrix.piKronecker ![A, B] =
      Matrix.piKronecker (Fin.cases (motive := fun _ ↦ Matrix d d ℂ) A fun _ ↦ B) := by
  congr 1; funext i; fin_cases i <;> rfl

private abbrev finOrderRefl (k : ℕ) : Fin k ↪o Fin k := RelEmbedding.refl (· ≤ ·)

private lemma orderEmbedding_fin_self_eq_refl {k : ℕ} (e : Fin k ↪o Fin k) :
    e = finOrderRefl k := by
  apply DFunLike.coe_injective
  have h1 := Finset.orderEmbOfFin_unique (Finset.card_fin k)
    (fun x ↦ Finset.mem_univ (e x)) e.strictMono
  have h2 := Finset.orderEmbOfFin_unique (Finset.card_fin k)
    (fun x ↦ Finset.mem_univ x) (finOrderRefl k).strictMono
  exact h1.trans h2.symm

private lemma liftSubset_refl {d : Type*} [DecidableEq d] {k : ℕ}
    (K : Matrix (Fin k → d) (Fin k → d) ℂ) :
    liftSubset (finOrderRefl k).toEmbedding K = K := by
  ext x y
  have h : ∀ j : Fin k, j ∉ Set.range (finOrderRefl k).toEmbedding → x j = y j :=
    fun j hj ↦ absurd ⟨j, rfl⟩ hj
  rw [liftSubset_apply, ite_eq_left_iff.mpr fun hn ↦ absurd h hn]
  rfl

private def embFin1To2Zero : Fin 1 ↪o Fin 2 where
  toFun _ := 0
  inj' a b _ := Subsingleton.elim a b
  map_rel_iff' := by intro a b; fin_cases a; fin_cases b; simp

private def embFin1To2One : Fin 1 ↪o Fin 2 where
  toFun _ := 1
  inj' a b _ := Subsingleton.elim a b
  map_rel_iff' := by intro a b; fin_cases a; fin_cases b; simp

private lemma liftSubset_embFin1To2Zero {d : Type*} [DecidableEq d] (A : Matrix d d ℂ) :
    liftSubset embFin1To2Zero.toEmbedding (Matrix.piKronecker (fun _ : Fin 1 ↦ A)) =
      Matrix.piKronecker ![A, 1] := by
  ext x y; rw [liftSubset_apply, piKronecker_two_apply]
  have he0 : embFin1To2Zero.toEmbedding 0 = 0 := rfl
  have hiff : (∀ j : Fin 2, j ∉ Set.range embFin1To2Zero.toEmbedding → x j = y j) ↔
      x 1 = y 1 := by
    refine ⟨fun h ↦ h 1 ?_, fun h j hj ↦ ?_⟩
    · rintro ⟨i, hi⟩; fin_cases i; cases hi
    · fin_cases j
      · exact absurd ⟨0, rfl⟩ hj
      · exact h
  by_cases h1 : x 1 = y 1
  · rw [ite_eq_left_iff.mpr fun hn ↦ absurd (hiff.mpr h1) hn, Matrix.piKronecker_apply,
      Fin.prod_univ_one, Function.comp_apply, Function.comp_apply, he0, h1, Matrix.one_apply_eq,
      mul_one]
  · rw [ite_eq_right_iff.mpr fun hn ↦ absurd (hiff.mp hn) h1, Matrix.one_apply_ne h1, mul_zero]

private lemma liftSubset_embFin1To2One {d : Type*} [DecidableEq d] (A : Matrix d d ℂ) :
    liftSubset embFin1To2One.toEmbedding (Matrix.piKronecker (fun _ : Fin 1 ↦ A)) =
      Matrix.piKronecker ![1, A] := by
  ext x y; rw [liftSubset_apply, piKronecker_two_apply]
  have he0 : embFin1To2One.toEmbedding 0 = 1 := rfl
  have hiff : (∀ j : Fin 2, j ∉ Set.range embFin1To2One.toEmbedding → x j = y j) ↔
      x 0 = y 0 := by
    refine ⟨fun h ↦ h 0 ?_, fun h j hj ↦ ?_⟩
    · rintro ⟨i, hi⟩; fin_cases i; cases hi
    · fin_cases j
      · exact h
      · exact absurd ⟨0, rfl⟩ hj
  by_cases h0 : x 0 = y 0
  · rw [ite_eq_left_iff.mpr fun hn ↦ absurd (hiff.mpr h0) hn, Matrix.piKronecker_apply,
      Fin.prod_univ_one, Function.comp_apply, Function.comp_apply, he0, h0, Matrix.one_apply_eq,
      one_mul]
  · rw [ite_eq_right_iff.mpr fun hn ↦ absurd (hiff.mp hn) h0, Matrix.one_apply_ne h0, zero_mul]

section SwapAlgebra

variable {d : Type*} [Fintype d] [DecidableEq d]

@[simp]
theorem swapMatrix_sq : swapMatrix d * swapMatrix d = 1 := by
  rw [swapMatrix_def, permMatrix_mul, Equiv.swap_mul_self, permMatrix_one]

theorem swapMatrix_conj_piKronecker (A B : Matrix d d ℂ) :
    swapMatrix d * Matrix.piKronecker ![A, B] * swapMatrix d = Matrix.piKronecker ![B, A] := by
  have h := permMatrix_conj_piKronecker (d := d) (Equiv.swap (0 : Fin 2) 1) ![A, B]
  rw [← swapMatrix_def, swapMatrix_conjTranspose] at h
  rw [h]; congr 1; funext i; fin_cases i <;> simp

theorem swapMatrix_mul_piKronecker_eq (A B : Matrix d d ℂ) :
    swapMatrix d * Matrix.piKronecker ![A, B] = Matrix.piKronecker ![B, A] * swapMatrix d := by
  calc swapMatrix d * Matrix.piKronecker ![A, B]
      = (swapMatrix d * Matrix.piKronecker ![A, B] * swapMatrix d) * swapMatrix d := by
          simp only [Matrix.mul_assoc, swapMatrix_sq, Matrix.mul_one]
    _ = Matrix.piKronecker ![B, A] * swapMatrix d := by rw [swapMatrix_conj_piKronecker]

theorem piKronecker_mul_swapMatrix_eq (A B : Matrix d d ℂ) :
    Matrix.piKronecker ![A, B] * swapMatrix d = swapMatrix d * Matrix.piKronecker ![B, A] :=
  (swapMatrix_mul_piKronecker_eq B A).symm

theorem swapMatrix_mul_piKronecker_trace (A B : Matrix d d ℂ) :
    (swapMatrix d * Matrix.piKronecker ![A, B]).trace = (A * B).trace := by
  rw [swapMatrix_eq_permMatrix_backwardCycle, trace_permMatrix_backwardCycle_piKronecker,
    finMatProd_succ, finMatProd_succ, finMatProd_zero, Matrix.mul_one]; rfl

private lemma padTermKernel_self (t : InterleavedTerm d) :
    padTermKernel (t.m + 1) t = symmetrizeKernel (termRawKernel t) := by
  rw [padTermKernel_def, Nat.choose_self, Nat.cast_one, inv_one, one_smul]
  have heq (e : Fin (t.m + 1) ↪o Fin (t.m + 1)) :
      liftSubset e.toEmbedding (symmetrizeKernel (termRawKernel t)) =
        symmetrizeKernel (termRawKernel t) := by
    rw [orderEmbedding_fin_self_eq_refl e, liftSubset_refl]
  simp_rw [heq, Finset.sum_const, Finset.card_univ]
  have hcard : Fintype.card (Fin (t.m + 1) ↪o Fin (t.m + 1)) = 1 :=
    Fintype.card_eq_one_iff.mpr ⟨finOrderRefl (t.m + 1), orderEmbedding_fin_self_eq_refl⟩
  rw [hcard, one_smul]

private lemma perm_fin_two_eq (π : Equiv.Perm (Fin 2)) :
    π = 1 ∨ π = Equiv.swap (0 : Fin 2) 1 := by
  have hfin2 (x : Fin 2) : x = 0 ∨ x = 1 := by fin_cases x <;> simp
  rcases hfin2 (π 0) with h0 | h0
  · left; refine Equiv.Perm.ext fun i ↦ ?_; fin_cases i
    · rw [Equiv.Perm.one_apply]; exact h0
    · rcases hfin2 (π 1) with h1 | h1
      · exact absurd (π.injective (h1.trans h0.symm)) (by decide)
      · rw [Equiv.Perm.one_apply]; exact h1
  · right; refine Equiv.Perm.ext fun i ↦ ?_; fin_cases i
    · simp [h0]
    · rcases hfin2 (π 1) with h1 | h1
      · simp [h1]
      · exact absurd (π.injective (h1.trans h0.symm)) (by decide)

private lemma symmetrizeKernel_finTwo (K : Matrix (Fin 2 → d) (Fin 2 → d) ℂ) :
    symmetrizeKernel K = (1 / 2 : ℂ) • (K + swapMatrix d * K * swapMatrix d) := by
  have hsum :
      (∑ π : Equiv.Perm (Fin 2), (permMatrix (d := d) π)ᴴ * K * permMatrix (d := d) π) =
        K + swapMatrix d * K * swapMatrix d := by
    have heq : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by
      ext π; simp [perm_fin_two_eq π]
    rw [heq, Finset.sum_pair (by decide : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1)]
    simp [swapMatrix_def]
  rw [symmetrizeKernel_def, hsum]; norm_num [Nat.factorial]

private lemma padTermKernel_two_deg2 (c : ℂ) (M : Fin 2 → Matrix d d ℂ) :
    padTermKernel 2 ⟨1, c, M⟩ =
      (c / 2 : ℂ) •
        (Matrix.piKronecker M * swapMatrix d + swapMatrix d * Matrix.piKronecker M) := by
  rw [padTermKernel_self ⟨1, c, M⟩, symmetrizeKernel_finTwo, termRawKernel_def, backwardCycle_two,
    ← swapMatrix_def]
  simp only [Matrix.mul_smul, Matrix.smul_mul]
  rw [← smul_add, smul_smul, show (1 / 2 : ℂ) * c = c / 2 by ring]
  have hss : swapMatrix d * (Matrix.piKronecker M * swapMatrix d) * swapMatrix d =
      swapMatrix d * Matrix.piKronecker M := by
    rw [Matrix.mul_assoc (swapMatrix d), Matrix.mul_assoc (Matrix.piKronecker M), swapMatrix_sq,
      Matrix.mul_one]
  rw [hss]

private lemma padTermKernel_two_deg1 (c : ℂ) (A : Matrix d d ℂ) :
    padTermKernel 2 ⟨0, c, fun _ ↦ A⟩ =
      (c / 2 : ℂ) • (Matrix.piKronecker ![A, 1] + Matrix.piKronecker ![1, A]) := by
  classical
  have hraw : termRawKernel (d := d) ⟨0, c, fun _ ↦ A⟩ =
      c • Matrix.piKronecker (fun _ : Fin 1 ↦ A) := by
    rw [termRawKernel_def, show backwardCycle 1 = 1 from Subsingleton.elim _ _, permMatrix_one,
      Matrix.mul_one]
  have hperm : IsPermInvariant (termRawKernel (d := d) ⟨0, c, fun _ ↦ A⟩) := by
    change ∀ π : Equiv.Perm (Fin 1), _
    intro π; rw [show π = 1 from Subsingleton.elim π 1, permMatrix_one,
      Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
  rw [padTermKernel_def, symmetrizeKernel_eq_self hperm, hraw]
  have heq : (Finset.univ : Finset (Fin 1 ↪o Fin 2)) = {embFin1To2Zero, embFin1To2One} := by
    ext e; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    have h0 : e 0 = 0 ∨ e 0 = 1 := by generalize hx : e 0 = x; fin_cases x <;> simp
    rcases h0 with h | h
    · left; refine DFunLike.ext e embFin1To2Zero fun i ↦ ?_; fin_cases i; exact h
    · right; refine DFunLike.ext e embFin1To2One fun i ↦ ?_; fin_cases i; exact h
  have hne : embFin1To2Zero ≠ embFin1To2One := fun h ↦
    (by decide : (0 : Fin 2) ≠ 1) (congrArg (fun f : Fin 1 ↪o Fin 2 ↦ f 0) h)
  rw [heq, Finset.sum_pair hne, liftSubset_smul, liftSubset_smul, liftSubset_embFin1To2Zero,
    liftSubset_embFin1To2One, ← smul_add, smul_smul,
    show ((Nat.choose 2 (0 + 1) : ℂ)⁻¹) * c = c / 2 by norm_num [Nat.choose]; ring]

private lemma genericSymKernel_mk_eq (c₀ : ℂ) (k : ℕ) (ts : List (InterleavedTerm d))
    (hdeg : ∀ t ∈ ts, t.m + 1 ≤ k) {M : Matrix (Fin k → d) (Fin k → d) ℂ}
    (hraw : c₀ • (1 : Matrix (Fin k → d) (Fin k → d) ℂ) +
      (ts.map fun t ↦ padTermKernel k t).sum = M)
    (hM : M.IsHermitian) :
    genericSymKernel ⟨c₀, k, ts, hdeg⟩ = M :=
  ((genericSymKernel_def ⟨c₀, k, ts, hdeg⟩).trans
    (congrArg Matrix.hermitianPart ((genericSymKernelRaw_def ⟨c₀, k, ts, hdeg⟩).trans hraw))).trans
    hM.hermitianPart_eq

end SwapAlgebra

end SwapOperator

section SevenExamples

/-! ### All Seven Quantum Information Examples (Section I, lines 387–416) and Table 1 -/

/-- Hilbert-Schmidt inner product `f(ρ) = Tr[ρ σ]` as a degree-1 interleaved polynomial in `ρ`
(Table 1, line 1346). -/
def hsInnerPoly {d : Type*} (σ : Matrix d d ℂ) : InterleavedPoly d where
  constTerm := 0
  maxDeg := 1
  terms := [⟨0, 1, fun _ ↦ σ⟩]
  deg_le := by simp

theorem hsInnerPoly_def {d : Type*} (σ : Matrix d d ℂ) :
    hsInnerPoly σ = ⟨0, 1, [⟨0, 1, fun _ ↦ σ⟩], by simp⟩ := rfl

/-- The `k`-th order purity polynomial `Tr[ρ^(m+1)]` of degree `m + 1 ≥ 1` (Section I, line 390;
Table 1, line 1352). -/
def kPurityPoly (d : Type*) [DecidableEq d] (m : ℕ) : InterleavedPoly d where
  constTerm := 0
  maxDeg := m + 1
  terms := [⟨m, 1, fun _ ↦ 1⟩]
  deg_le := by simp

theorem kPurityPoly_def (d : Type*) [DecidableEq d] (m : ℕ) :
    kPurityPoly d m = ⟨0, m + 1, [⟨m, 1, fun _ ↦ 1⟩], by simp⟩ := rfl

/-- State purity `Pur(ρ) = Tr[ρ^2]` as an `InterleavedPoly` (Section I, line 388; Table 1, line
1350). -/
def purityPoly (d : Type*) [DecidableEq d] : InterleavedPoly d := kPurityPoly d 1

theorem purityPoly_def (d : Type*) [DecidableEq d] : purityPoly d = kPurityPoly d 1 := rfl

section ExampleTheorems

variable {d : Type*} [Fintype d] [DecidableEq d]

private lemma finMatProd_const_mul_right (n : ℕ) (ρ : Matrix d d ℂ) :
    finMatProd (fun _ : Fin n ↦ (1 : Matrix d d ℂ) * ρ) = ρ ^ n := by
  simp_rw [Matrix.one_mul, finMatProd_const]

private lemma evalTerm_pair (c : ℂ) (A B ρ : Matrix d d ℂ) :
    evalTerm ⟨1, c, Fin.cases (motive := fun _ ↦ Matrix d d ℂ) A fun _ : Fin 1 ↦ B⟩ ρ =
      c * (A * ρ * B * ρ).trace := by
  rw [evalTerm_def, finMatProd_succ, finMatProd_succ, finMatProd_zero, Matrix.mul_one]
  change c * (A * ρ * (B * ρ)).trace = _; simp only [Matrix.mul_assoc]

private lemma termGrad_pair (c : ℂ) (A B ρ : Matrix d d ℂ) :
    termGrad ⟨1, c, Fin.cases (motive := fun _ ↦ Matrix d d ℂ) A fun _ : Fin 1 ↦ B⟩ ρ =
      c • (B * ρ * A + A * ρ * B) := by
  let M : Fin 2 → Matrix d d ℂ := Fin.cases (motive := fun _ ↦ Matrix d d ℂ) A fun _ : Fin 1 ↦ B
  change termGrad ⟨1, c, M⟩ ρ = _; rw [termGrad_def, Fin.sum_univ_two]
  dsimp only [Fin.val_zero, Fin.val_one]
  have h0 : finMatProd (fun l : Fin (1 - 0) ↦ M ⟨0 + 1 + l.1, by omega⟩ * ρ) *
      finMatProd (fun j : Fin 0 ↦ M ⟨j.1, by omega⟩ * ρ) * M 0 = B * ρ * A := by
    rw [finMatProd_succ, finMatProd_zero, finMatProd_zero, Matrix.mul_one, Matrix.mul_one]; rfl
  have h1 : finMatProd (fun l : Fin (1 - 1) ↦ M ⟨1 + 1 + l.1, by omega⟩ * ρ) *
      finMatProd (fun j : Fin 1 ↦ M ⟨j.1, by omega⟩ * ρ) * M 1 = A * ρ * B := by
    rw [finMatProd_zero, finMatProd_succ, finMatProd_zero, Matrix.one_mul, Matrix.mul_one]; rfl
  rw [h0, h1]

private lemma firstMarginalKernel_deg2 {P : InterleavedPoly d} (hdeg : P.maxDeg = 2)
    (hP : P.IsRealOnHermitian) {ρ : Matrix d d ℂ} (hρ : ρ.IsHermitian) (htr : ρ.trace = 1)
    {G : Matrix d d ℂ} (hG : polyGrad P ρ = (2 : ℂ) • G)
    {c : ℂ} (hc : polyPaddingShift P ρ = 2 * c) :
    firstMarginalKernel (hdeg ▸ genericSymKernel P) ρ = G + c • 1 := by
  have hm := firstMarginalKernel_genericSymKernel (P := P) (m := 1) hdeg hP hρ htr
  rw [hG, hc] at hm
  have hsc := congrArg ((2 : ℂ)⁻¹ • ·) hm
  rw [show ((1 : ℕ) + 1 : ℂ) = 2 by norm_num, smul_smul, inv_mul_cancel₀ (by norm_num),
    one_smul, smul_add, smul_smul, smul_smul, inv_mul_cancel₀ (by norm_num), one_smul,
    show (2 : ℂ)⁻¹ * (2 * c) = c by ring] at hsc
  exact hsc

/-! #### Table 1 Row 1: Hilbert-Schmidt Inner Product -/

theorem evalPoly_hsInnerPoly (σ ρ : Matrix d d ℂ) :
    evalPoly (hsInnerPoly σ) ρ = (ρ * σ).trace := by
  rw [evalPoly_def, hsInnerPoly_def]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, zero_add,
    evalTerm_def, one_mul, finMatProd_succ, finMatProd_zero, Matrix.mul_one]
  exact Matrix.trace_mul_comm σ ρ

theorem isRealOnHermitian_hsInnerPoly {σ : Matrix d d ℂ} (hσ : σ.IsHermitian) :
    (hsInnerPoly σ).IsRealOnHermitian := by
  intro ρ hρ
  rw [evalPoly_hsInnerPoly, ← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hσ.eq, hρ.eq,
    Matrix.trace_mul_comm]

theorem polyGrad_hsInnerPoly (σ ρ : Matrix d d ℂ) : polyGrad (hsInnerPoly σ) ρ = σ := by
  rw [polyGrad_def, hsInnerPoly_def]; simp [termGrad_def, finMatProd_zero]

theorem polyPaddingShift_hsInnerPoly (σ ρ : Matrix d d ℂ) :
    polyPaddingShift (hsInnerPoly σ) ρ = 0 := by
  simp [polyPaddingShift_def, hsInnerPoly_def]

theorem genericSymKernel_hsInnerPoly {σ : Matrix d d ℂ} (hσ : σ.IsHermitian) :
    genericSymKernel (hsInnerPoly σ) = Matrix.piKronecker (fun _ : Fin 1 ↦ σ) := by
  change genericSymKernel ⟨0, 1, [⟨0, 1, fun _ ↦ σ⟩], (hsInnerPoly σ).deg_le⟩ = _
  refine genericSymKernel_mk_eq _ _ _ _ ?_ (Matrix.IsHermitian.piKronecker fun _ ↦ hσ)
  simp only [zero_smul, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    zero_add]
  have hperm : IsPermInvariant (termRawKernel (d := d) ⟨0, 1, fun _ ↦ σ⟩) := by
    change ∀ π : Equiv.Perm (Fin 1), _
    intro π; rw [show π = 1 from Subsingleton.elim π 1, permMatrix_one,
      Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
  rw [padTermKernel_self ⟨0, 1, fun _ ↦ σ⟩, symmetrizeKernel_eq_self hperm, termRawKernel_def,
    one_smul, show backwardCycle 1 = 1 from Subsingleton.elim _ _, permMatrix_one, Matrix.mul_one]

theorem genericSymKernel_hsInnerPoly_eq_submatrix {σ : Matrix d d ℂ} (hσ : σ.IsHermitian) :
    genericSymKernel (hsInnerPoly σ) =
      σ.submatrix (Equiv.funUnique (Fin 1) d) (Equiv.funUnique (Fin 1) d) := by
  rw [genericSymKernel_hsInnerPoly hσ]; ext x y; simp [Matrix.piKronecker_apply]

theorem genericSymKernel_hsInnerPoly_eq_subsystemLift {σ : Matrix d d ℂ} (hσ : σ.IsHermitian) :
    genericSymKernel (hsInnerPoly σ) = Matrix.subsystemLift (0 : Fin 1) σ := by
  rw [genericSymKernel_hsInnerPoly hσ, subsystemLift_zero_eq_piKronecker]
  congr 1; funext i; fin_cases i; rfl

theorem firstMarginalKernel_genericSymKernel_hsInnerPoly {σ : Matrix d d ℂ} (hσ : σ.IsHermitian)
    (ρ : Matrix d d ℂ) :
    firstMarginalKernel (genericSymKernel (hsInnerPoly σ)) ρ = σ := by
  rw [genericSymKernel_hsInnerPoly hσ, firstMarginalKernel_def]
  have h1 : Matrix.piKronecker (Fin.cases (motive := fun _ ↦ Matrix d d ℂ) (1 : Matrix d d ℂ)
      fun _ : Fin 0 ↦ ρ) = 1 := by
    rw [show (Fin.cases (motive := fun _ ↦ Matrix d d ℂ) (1 : Matrix d d ℂ) fun _ : Fin 0 ↦ ρ) =
        fun _ : Fin 1 ↦ 1 from funext fun i ↦ by fin_cases i; rfl,
      Matrix.piKronecker_one]
  rw [h1, Matrix.mul_one]
  exact Matrix.marginal_piKronecker_of_trace_one _ fun j hj ↦ absurd (Fin.ext (by omega) : j = 0) hj

/-! #### `k`-th Order Purity and Purity (Table 1 Rows 3 & 4) -/

theorem evalPoly_kPurityPoly (m : ℕ) (ρ : Matrix d d ℂ) :
    evalPoly (kPurityPoly d m) ρ = (ρ ^ (m + 1)).trace := by
  rw [evalPoly_def, kPurityPoly_def]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, zero_add,
    evalTerm_def, one_mul, finMatProd_const]

theorem evalPoly_purityPoly (ρ : Matrix d d ℂ) :
    evalPoly (purityPoly d) ρ = (ρ ^ 2).trace := evalPoly_kPurityPoly 1 ρ

theorem isRealOnHermitian_kPurityPoly (m : ℕ) : (kPurityPoly d m).IsRealOnHermitian := by
  intro σ hσ
  rw [evalPoly_kPurityPoly, ← Matrix.trace_conjTranspose, Matrix.conjTranspose_pow, hσ.eq]

theorem isRealOnHermitian_purityPoly : (purityPoly d).IsRealOnHermitian :=
  isRealOnHermitian_kPurityPoly 1

theorem polyGrad_kPurityPoly (m : ℕ) (ρ : Matrix d d ℂ) :
    polyGrad (kPurityPoly d m) ρ = ((m + 1 : ℕ) : ℂ) • ρ ^ m := by
  rw [polyGrad_def, kPurityPoly_def]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, termGrad_def,
    one_smul, Matrix.mul_one, finMatProd_const_mul_right]
  have hsum : (∑ a : Fin (m + 1), ρ ^ (m - a.1) * ρ ^ a.1) = ∑ _ : Fin (m + 1), ρ ^ m :=
    Finset.sum_congr rfl fun a _ ↦ by
      rw [← pow_add, Nat.sub_add_cancel (Nat.le_of_lt_succ a.isLt)]
  rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.cast_smul_eq_nsmul]

theorem polyGrad_purityPoly (ρ : Matrix d d ℂ) : polyGrad (purityPoly d) ρ = (2 : ℂ) • ρ := by
  rw [purityPoly_def, polyGrad_kPurityPoly, pow_one, show ((1 + 1 : ℕ) : ℂ) = 2 by norm_num]

theorem polyPaddingShift_kPurityPoly (m : ℕ) (ρ : Matrix d d ℂ) :
    polyPaddingShift (kPurityPoly d m) ρ = 0 := by simp [polyPaddingShift_def, kPurityPoly_def]

theorem polyPaddingShift_purityPoly (ρ : Matrix d d ℂ) :
    polyPaddingShift (purityPoly d) ρ = 0 := polyPaddingShift_kPurityPoly 1 ρ

private lemma isHermitian_symmetrizeKernel_backwardCycle (m : ℕ) :
    (symmetrizeKernel (permMatrix (d := d) (backwardCycle (m + 1)))).IsHermitian := by
  let revPerm : Equiv.Perm (Fin (m + 1)) :=
    { toFun := Fin.rev, invFun := Fin.rev, left_inv := Fin.rev_rev, right_inv := Fin.rev_rev }
  have hconj_cycle :
      (permMatrix (d := d) revPerm)ᴴ * permMatrix (d := d) (backwardCycle (m + 1)) *
          permMatrix (d := d) revPerm =
        (permMatrix (d := d) (backwardCycle (m + 1)))ᴴ := by
    rw [permMatrix_conjTranspose, permMatrix_mul, permMatrix_mul, permMatrix_conjTranspose]
    congr 1; refine Equiv.Perm.ext fun i ↦ ?_
    simp only [Equiv.Perm.mul_apply, Equiv.Perm.inv_def, backwardCycle_succ_apply]
    change Fin.rev (Fin.rev i - 1) = (backwardCycle (m + 1))⁻¹ i
    rw [backwardCycle_succ_symm_apply]
    have hsub : Fin.rev i - 1 = Fin.rev (i + 1) := sub_eq_of_eq_add <| by
      have hlast : Fin.last m + 1 = 0 := Fin.ext (by simp [Fin.last, Fin.val_add])
      by_cases him : i.1 = m
      · have hi : i = Fin.last m := Fin.ext him
        rw [hi, hlast, Fin.rev_zero, Fin.rev_last, hlast]
      · have hlt : i < Fin.last m := Fin.lt_def.mpr (by rw [Fin.val_last]; omega)
        have hadd1 : (i + 1).1 = i.1 + 1 := Fin.val_add_one_of_lt hlt
        have hrev_lt : Fin.rev (i + 1) < Fin.last m := by
          rw [Fin.lt_def, Fin.val_rev, Fin.val_last, hadd1]; omega
        ext; rw [Fin.val_add_one_of_lt hrev_lt, Fin.val_rev, Fin.val_rev, hadd1]; omega
    rw [hsub, Fin.rev_rev]
  rw [Matrix.IsHermitian, symmetrizeKernel_def, Matrix.conjTranspose_smul, Matrix.conjTranspose_sum]
  have hstar : star ((Nat.factorial (m + 1) : ℂ)⁻¹) = (Nat.factorial (m + 1) : ℂ)⁻¹ := by simp
  rw [hstar]; congr 1
  refine Fintype.sum_equiv (Equiv.mulLeft revPerm) _ _ fun π ↦ ?_
  rw [Equiv.coe_mulLeft, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, ← hconj_cycle]
  simp only [← Matrix.mul_assoc]
  rw [← Matrix.conjTranspose_mul, ← permMatrix_mul]
  simp only [Matrix.mul_assoc]

theorem genericSymKernel_kPurityPoly (m : ℕ) :
    genericSymKernel (kPurityPoly d m) =
      symmetrizeKernel (permMatrix (d := d) (backwardCycle (m + 1))) := by
  change genericSymKernel ⟨0, m + 1, [⟨m, 1, fun _ ↦ 1⟩], (kPurityPoly d m).deg_le⟩ = _
  refine genericSymKernel_mk_eq _ _ _ _ ?_ (isHermitian_symmetrizeKernel_backwardCycle m)
  simp only [zero_smul, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    zero_add]
  rw [padTermKernel_self ⟨m, 1, fun _ ↦ 1⟩, termRawKernel_def, one_smul, Matrix.piKronecker_one,
    Matrix.one_mul]

theorem genericSymKernel_purityPoly : genericSymKernel (purityPoly d) = swapMatrix d := by
  have h1 : (1 / 2 : ℂ) • (swapMatrix d + swapMatrix d * swapMatrix d * swapMatrix d) =
      swapMatrix d := by
    rw [swapMatrix_sq, Matrix.one_mul, ← two_smul ℂ, smul_smul]; norm_num
  exact (genericSymKernel_kPurityPoly 1).trans ((symmetrizeKernel_finTwo _).trans
    (by rw [← swapMatrix_eq_permMatrix_backwardCycle]; exact h1))

theorem firstMarginalKernel_genericSymKernel_kPurityPoly (m : ℕ) {ρ : Matrix d d ℂ}
    (hρ : ρ.IsHermitian) (htr : ρ.trace = 1) :
    firstMarginalKernel (genericSymKernel (kPurityPoly d m)) ρ = ρ ^ m := by
  have hm := firstMarginalKernel_genericSymKernel (P := kPurityPoly d m) (m := m) rfl
    (isRealOnHermitian_kPurityPoly m) hρ htr
  rw [polyGrad_kPurityPoly, polyPaddingShift_kPurityPoly, zero_smul, add_zero] at hm
  have hne : (m + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
  simpa [smul_smul, inv_mul_cancel₀ hne] using congrArg ((m + 1 : ℂ)⁻¹ • ·) hm

theorem firstMarginalKernel_genericSymKernel_purityPoly {ρ : Matrix d d ℂ}
    (hρ : ρ.IsHermitian) (htr : ρ.trace = 1) :
    firstMarginalKernel (genericSymKernel (purityPoly d)) ρ = ρ := by
  change firstMarginalKernel (genericSymKernel (kPurityPoly d 1)) ρ = ρ
  simpa using firstMarginalKernel_genericSymKernel_kPurityPoly 1 hρ htr

/-! #### 3. Squared Hilbert-Schmidt Distance (Table 1 Row 2) -/

/-- Squared Hilbert-Schmidt distance `D_HS^2(ρ, σ) = Tr[(ρ - σ)^2]` as a degree-2 interleaved
polynomial in `ρ` (Section I, line 392; Table 1, line 1348). -/
def hsDistSqPoly (σ : Matrix d d ℂ) : InterleavedPoly d where
  constTerm := (σ ^ 2).trace
  maxDeg := 2
  terms := [⟨0, 1, fun _ ↦ (-2 : ℂ) • σ⟩, ⟨1, 1, fun _ ↦ 1⟩]
  deg_le := by
    intro t ht; rcases List.mem_cons.mp ht with rfl | ht'
    · norm_num
    · rcases List.mem_singleton.mp ht' with rfl; norm_num

theorem hsDistSqPoly_def (σ : Matrix d d ℂ) :
    hsDistSqPoly σ = ⟨(σ ^ 2).trace, 2, [⟨0, 1, fun _ ↦ (-2 : ℂ) • σ⟩, ⟨1, 1, fun _ ↦ 1⟩],
      (hsDistSqPoly σ).deg_le⟩ := rfl

theorem evalPoly_hsDistSqPoly (σ ρ : Matrix d d ℂ) :
    evalPoly (hsDistSqPoly σ) ρ = ((ρ - σ) ^ 2).trace := by
  rw [evalPoly_def, hsDistSqPoly_def]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, evalTerm_def,
    one_mul]
  have ht1 : (finMatProd fun _ : Fin 1 ↦ (-2 : ℂ) • σ * ρ).trace = (-2 : ℂ) * (σ * ρ).trace := by
    rw [finMatProd_succ, finMatProd_zero, Matrix.mul_one, Matrix.smul_mul, Matrix.trace_smul,
      smul_eq_mul]
  have ht2 : (finMatProd fun _ : Fin 2 ↦ ρ).trace = (ρ ^ 2).trace := by rw [finMatProd_const]
  rw [ht1, ht2, sq (ρ - σ), sq σ, sq ρ, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
    Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_mul_comm ρ σ]
  ring

theorem isRealOnHermitian_hsDistSqPoly {σ : Matrix d d ℂ} (hσ : σ.IsHermitian) :
    (hsDistSqPoly σ).IsRealOnHermitian := by
  intro ρ hρ
  rw [evalPoly_hsDistSqPoly, ← Matrix.trace_conjTranspose, Matrix.conjTranspose_pow,
    Matrix.conjTranspose_sub, hρ.eq, hσ.eq]

theorem polyGrad_hsDistSqPoly (σ ρ : Matrix d d ℂ) :
    polyGrad (hsDistSqPoly σ) ρ = (2 : ℂ) • (ρ - σ) := by
  rw [polyGrad_def, hsDistSqPoly_def]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, termGrad_def,
    one_smul]
  have hg1 :
      (∑ a : Fin 1, finMatProd (fun _ : Fin (0 - a.1) ↦ (-2 : ℂ) • σ * ρ) *
          finMatProd (fun _ : Fin a.1 ↦ (-2 : ℂ) • σ * ρ) * ((-2 : ℂ) • σ)) = -((2 : ℂ) • σ) := by
    rw [Fin.sum_univ_one]; simp [finMatProd_zero, ← neg_smul]
  have hg2 :
      (∑ a : Fin 2, finMatProd (fun _ : Fin (1 - a.1) ↦ (1 : Matrix d d ℂ) * ρ) *
          finMatProd (fun _ : Fin a.1 ↦ (1 : Matrix d d ℂ) * ρ) * 1) = (2 : ℂ) • ρ := by
    rw [Fin.sum_univ_two]; simp [finMatProd_succ, finMatProd_zero, two_smul]
  rw [hg1, hg2, smul_sub]; abel

theorem polyPaddingShift_hsDistSqPoly (σ ρ : Matrix d d ℂ) :
    polyPaddingShift (hsDistSqPoly σ) ρ = (2 : ℂ) * ((σ ^ 2).trace - (ρ * σ).trace) := by
  rw [polyPaddingShift_def, hsDistSqPoly_def]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, evalTerm_def,
    one_mul]
  have ht1 : (finMatProd fun _ : Fin 1 ↦ (-2 : ℂ) • σ * ρ).trace = (-2 : ℂ) * (σ * ρ).trace := by
    rw [finMatProd_succ, finMatProd_zero, Matrix.mul_one, Matrix.smul_mul, Matrix.trace_smul,
      smul_eq_mul]
  rw [ht1, Matrix.trace_mul_comm ρ σ]; norm_num; ring

theorem genericSymKernel_hsDistSqPoly {σ : Matrix d d ℂ} (hσ : σ.IsHermitian) :
    genericSymKernel (hsDistSqPoly σ) =
      (swapMatrix d - Matrix.piKronecker ![σ, 1] - Matrix.piKronecker ![1, σ] +
        (σ ^ 2).trace • 1 : Matrix (Fin 2 → d) (Fin 2 → d) ℂ) := by
  have h1 : Matrix.piKronecker ![(-2 : ℂ) • σ, 1] = (-2 : ℂ) • Matrix.piKronecker ![σ, 1] := by
    ext x y; simp [Matrix.piKronecker_apply]; ring
  have h2 : Matrix.piKronecker ![1, (-2 : ℂ) • σ] = (-2 : ℂ) • Matrix.piKronecker ![1, σ] := by
    ext x y; simp [Matrix.piKronecker_apply]; ring
  have hherm :
      (swapMatrix d - Matrix.piKronecker ![σ, 1] - Matrix.piKronecker ![1, σ] +
          (σ ^ 2).trace • (1 : Matrix (Fin 2 → d) (Fin 2 → d) ℂ)).IsHermitian := by
    have htr_star : star (σ ^ 2).trace = (σ ^ 2).trace := by
      rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_pow, hσ.eq]
    have hp1 : (Matrix.piKronecker ![σ, 1]).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.piKronecker_conjTranspose]
      congr 1; funext i; fin_cases i <;> simp [hσ.eq]
    have hp2 : (Matrix.piKronecker ![1, σ]).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.piKronecker_conjTranspose]
      congr 1; funext i; fin_cases i <;> simp [hσ.eq]
    have hsc : ((σ ^ 2).trace • (1 : Matrix (Fin 2 → d) (Fin 2 → d) ℂ)).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, htr_star]
    exact (((isHermitian_swapMatrix d).sub hp1).sub hp2).add hsc
  change genericSymKernel ⟨(σ ^ 2).trace, 2,
    [⟨0, 1, fun _ ↦ (-2 : ℂ) • σ⟩, ⟨1, 1, fun _ ↦ 1⟩], (hsDistSqPoly σ).deg_le⟩ = _
  refine genericSymKernel_mk_eq _ _ _ _ ?_ hherm
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  rw [padTermKernel_two_deg1 1 ((-2 : ℂ) • σ), padTermKernel_two_deg2 1 (fun _ ↦ 1),
    Matrix.piKronecker_one, Matrix.one_mul, Matrix.mul_one, ← two_smul ℂ (swapMatrix d),
    smul_smul, show (1 / 2 : ℂ) * 2 = 1 by norm_num, one_smul, h1, h2, ← smul_add, smul_smul,
    show (1 / 2 : ℂ) * -2 = -1 by norm_num, neg_one_smul]
  abel

theorem firstMarginalKernel_genericSymKernel_hsDistSqPoly {σ ρ : Matrix d d ℂ}
    (hσ : σ.IsHermitian) (hρ : ρ.IsHermitian) (htr : ρ.trace = 1) :
    firstMarginalKernel (genericSymKernel (hsDistSqPoly σ)) ρ =
      ρ - σ + ((σ ^ 2).trace - (ρ * σ).trace) • 1 :=
  firstMarginalKernel_deg2 rfl (isRealOnHermitian_hsDistSqPoly hσ) hρ htr
    (polyGrad_hsDistSqPoly σ ρ) (polyPaddingShift_hsDistSqPoly σ ρ)

/-! #### 4. Maximal `χ²`-Divergence (Table 1 Row 6 & Section III) -/

/-- Maximal `χ²`-divergence `χ²_max(ρ‖σ) = Tr[ρ^2 σ⁻¹] - 1` as a degree-2 interleaved polynomial
in `ρ` (Section I, line 394; Table 1, line 1356). -/
def maxChi2Poly (σ : Matrix d d ℂ) : InterleavedPoly d where
  constTerm := -1
  maxDeg := 2
  terms := [⟨1, 1, Fin.cases (motive := fun _ ↦ Matrix d d ℂ) σ⁻¹ fun _ : Fin 1 ↦ 1⟩]
  deg_le := by simp

theorem maxChi2Poly_def (σ : Matrix d d ℂ) :
    maxChi2Poly σ = ⟨-1, 2, [⟨1, 1, Fin.cases (motive := fun _ ↦ Matrix d d ℂ) σ⁻¹
      fun _ : Fin 1 ↦ 1⟩], (maxChi2Poly σ).deg_le⟩ := rfl

theorem evalPoly_maxChi2Poly (σ ρ : Matrix d d ℂ) :
    evalPoly (maxChi2Poly σ) ρ = (ρ ^ 2 * σ⁻¹).trace - 1 := by
  rw [evalPoly_def, maxChi2Poly_def]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, evalTerm_pair,
    one_mul, Matrix.mul_one]
  rw [Matrix.mul_assoc σ⁻¹ ρ ρ, Matrix.trace_mul_comm σ⁻¹ (ρ * ρ), ← sq]; ring

theorem isRealOnHermitian_maxChi2Poly {σ : Matrix d d ℂ} (hσ : σ.IsHermitian) :
    (maxChi2Poly σ).IsRealOnHermitian := by
  intro ρ hρ
  rw [evalPoly_maxChi2Poly, star_sub, star_one, ← Matrix.trace_conjTranspose,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_pow, hρ.eq, hσ.inv.eq, Matrix.trace_mul_comm]

theorem polyGrad_maxChi2Poly (σ ρ : Matrix d d ℂ) :
    polyGrad (maxChi2Poly σ) ρ = ρ * σ⁻¹ + σ⁻¹ * ρ := by
  rw [polyGrad_def, maxChi2Poly_def]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, termGrad_pair,
    one_smul, Matrix.one_mul, Matrix.mul_one]

theorem polyPaddingShift_maxChi2Poly (σ ρ : Matrix d d ℂ) :
    polyPaddingShift (maxChi2Poly σ) ρ = -2 := by simp [polyPaddingShift_def, maxChi2Poly_def]

theorem genericSymKernel_maxChi2Poly {σ : Matrix d d ℂ} (hσ : σ.IsHermitian) :
    genericSymKernel (maxChi2Poly σ) =
      ((1 / 2 : ℂ) • (swapMatrix d * Matrix.piKronecker ![1, σ⁻¹] +
        Matrix.piKronecker ![1, σ⁻¹] * swapMatrix d) - 1 :
          Matrix (Fin 2 → d) (Fin 2 → d) ℂ) := by
  have hpi : Matrix.piKronecker (Fin.cases (motive := fun _ ↦ Matrix d d ℂ) σ⁻¹ fun _ : Fin 1 ↦ 1) =
      Matrix.piKronecker ![σ⁻¹, 1] := (piKronecker_two_eq_finCases σ⁻¹ 1).symm
  have hherm :
      ((1 / 2 : ℂ) • (swapMatrix d * Matrix.piKronecker ![1, σ⁻¹] +
          Matrix.piKronecker ![1, σ⁻¹] * swapMatrix d) - 1).IsHermitian := by
    have hpk : (Matrix.piKronecker ![1, σ⁻¹]).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.piKronecker_conjTranspose]
      congr 1; funext i; fin_cases i <;> simp [hσ.inv.eq]
    have hsum : (swapMatrix d * Matrix.piKronecker ![1, σ⁻¹] +
        Matrix.piKronecker ![1, σ⁻¹] * swapMatrix d).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_mul, swapMatrix_conjTranspose, hpk.eq, add_comm]
    have hsc : ((1 / 2 : ℂ) • (swapMatrix d * Matrix.piKronecker ![1, σ⁻¹] +
        Matrix.piKronecker ![1, σ⁻¹] * swapMatrix d)).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, hsum.eq]; congr 1; simp
    exact hsc.sub Matrix.isHermitian_one
  change genericSymKernel ⟨-1, 2,
    [⟨1, 1, Fin.cases (motive := fun _ ↦ Matrix d d ℂ) σ⁻¹ fun _ : Fin 1 ↦ 1⟩],
    (maxChi2Poly σ).deg_le⟩ = _
  refine genericSymKernel_mk_eq _ _ _ _ ?_ hherm
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, neg_smul,
    one_smul]
  rw [padTermKernel_two_deg2, hpi, piKronecker_mul_swapMatrix_eq σ⁻¹ 1,
    swapMatrix_mul_piKronecker_eq σ⁻¹ 1,
    add_comm (-1 : Matrix (Fin 2 → d) (Fin 2 → d) ℂ), ← sub_eq_add_neg]

theorem genericSymKernel_maxChi2Poly_eq_left {σ : Matrix d d ℂ} (hσ : σ.IsHermitian) :
    genericSymKernel (maxChi2Poly σ) =
      ((1 / 2 : ℂ) • (swapMatrix d * Matrix.piKronecker ![σ⁻¹, 1] +
        Matrix.piKronecker ![σ⁻¹, 1] * swapMatrix d) - 1 :
          Matrix (Fin 2 → d) (Fin 2 → d) ℂ) := by
  rw [genericSymKernel_maxChi2Poly hσ, swapMatrix_mul_piKronecker_eq 1 σ⁻¹,
    piKronecker_mul_swapMatrix_eq 1 σ⁻¹, add_comm (Matrix.piKronecker ![σ⁻¹, 1] * swapMatrix d)]

theorem firstMarginalKernel_genericSymKernel_maxChi2Poly {σ ρ : Matrix d d ℂ}
    (hσ : σ.IsHermitian) (hρ : ρ.IsHermitian) (htr : ρ.trace = 1) :
    firstMarginalKernel (genericSymKernel (maxChi2Poly σ)) ρ =
      (1 / 2 : ℂ) • (ρ * σ⁻¹ + σ⁻¹ * ρ) - 1 := by
  have hgrad : polyGrad (maxChi2Poly σ) ρ = (2 : ℂ) • ((1 / 2 : ℂ) • (ρ * σ⁻¹ + σ⁻¹ * ρ)) := by
    rw [polyGrad_maxChi2Poly, smul_smul]; norm_num
  simpa [sub_eq_add_neg] using firstMarginalKernel_deg2 (P := maxChi2Poly σ) (c := -1) rfl
    (isRealOnHermitian_maxChi2Poly hσ) hρ htr hgrad
    (by rw [polyPaddingShift_maxChi2Poly]; norm_num)

/-! #### 5. Sandwiched `χ²`-Divergence (Table 1 Row 7) -/

/-- Sandwiched `χ²`-divergence `χ²_sand(ρ‖σ) = Tr[ρ σ^{-1/2} ρ σ^{-1/2}] - 1` as a degree-2
interleaved polynomial in `ρ` (Section I, line 396; Table 1, line 1358). -/
def sandChi2Poly (σ : Matrix d d ℂ) : InterleavedPoly d where
  constTerm := -1
  maxDeg := 2
  terms := [⟨1, 1, fun _ ↦ (CFC.sqrt σ)⁻¹⟩]
  deg_le := by simp

theorem sandChi2Poly_def (σ : Matrix d d ℂ) :
    sandChi2Poly σ = ⟨-1, 2, [⟨1, 1, fun _ ↦ (CFC.sqrt σ)⁻¹⟩], (sandChi2Poly σ).deg_le⟩ := rfl

theorem evalPoly_sandChi2Poly (σ ρ : Matrix d d ℂ) :
    evalPoly (sandChi2Poly σ) ρ = (ρ * (CFC.sqrt σ)⁻¹ * ρ * (CFC.sqrt σ)⁻¹).trace - 1 := by
  rw [evalPoly_def, sandChi2Poly_def]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, evalTerm_def,
    one_mul, finMatProd_succ, finMatProd_zero, Matrix.mul_one]
  dsimp only [Fin.tail]
  rw [Matrix.mul_assoc ((CFC.sqrt σ)⁻¹) ρ, Matrix.trace_mul_comm ((CFC.sqrt σ)⁻¹)]
  simp only [Matrix.mul_assoc]; ring

theorem isRealOnHermitian_sandChi2Poly (σ : Matrix d d ℂ) :
    (sandChi2Poly σ).IsRealOnHermitian := by
  intro ρ hρ
  have hsqrt : ((CFC.sqrt σ)⁻¹).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg σ)).isHermitian.inv
  rw [evalPoly_sandChi2Poly, star_sub, star_one, ← Matrix.trace_conjTranspose,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    hsqrt.eq, hρ.eq, Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

theorem polyGrad_sandChi2Poly (σ ρ : Matrix d d ℂ) :
    polyGrad (sandChi2Poly σ) ρ = (2 : ℂ) • ((CFC.sqrt σ)⁻¹ * ρ * (CFC.sqrt σ)⁻¹) := by
  rw [polyGrad_def, sandChi2Poly_def]
  have hmats :
      (fun _ : Fin 2 ↦ (CFC.sqrt σ)⁻¹) =
        Fin.cases (motive := fun _ ↦ Matrix d d ℂ) (CFC.sqrt σ)⁻¹ fun _ : Fin 1 ↦
          (CFC.sqrt σ)⁻¹ := by ext1 i; cases i using Fin.cases <;> rfl
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  rw [hmats, termGrad_pair, one_smul, ← two_smul ℂ]

theorem polyPaddingShift_sandChi2Poly (σ ρ : Matrix d d ℂ) :
    polyPaddingShift (sandChi2Poly σ) ρ = -2 := by simp [polyPaddingShift_def, sandChi2Poly_def]

theorem genericSymKernel_sandChi2Poly (σ : Matrix d d ℂ) :
    genericSymKernel (sandChi2Poly σ) =
      (swapMatrix d * Matrix.piKronecker ![(CFC.sqrt σ)⁻¹, (CFC.sqrt σ)⁻¹] - 1 :
        Matrix (Fin 2 → d) (Fin 2 → d) ℂ) := by
  have hpi : Matrix.piKronecker (fun _ : Fin 2 ↦ (CFC.sqrt σ)⁻¹) =
      Matrix.piKronecker ![(CFC.sqrt σ)⁻¹, (CFC.sqrt σ)⁻¹] := by
    congr 1; funext i; fin_cases i <;> rfl
  have hcomm :
      Matrix.piKronecker ![(CFC.sqrt σ)⁻¹, (CFC.sqrt σ)⁻¹] * swapMatrix d =
        swapMatrix d * Matrix.piKronecker ![(CFC.sqrt σ)⁻¹, (CFC.sqrt σ)⁻¹] :=
    piKronecker_mul_swapMatrix_eq _ _
  have hherm :
      (swapMatrix d * Matrix.piKronecker ![(CFC.sqrt σ)⁻¹, (CFC.sqrt σ)⁻¹] - 1).IsHermitian := by
    have hsqrt : ((CFC.sqrt σ)⁻¹).IsHermitian :=
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg σ)).isHermitian.inv
    have hpk : (Matrix.piKronecker ![(CFC.sqrt σ)⁻¹, (CFC.sqrt σ)⁻¹]).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.piKronecker_conjTranspose]
      congr 1; funext i; fin_cases i <;> simp [hsqrt.eq]
    have hm :
        (swapMatrix d * Matrix.piKronecker ![(CFC.sqrt σ)⁻¹, (CFC.sqrt σ)⁻¹]).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, swapMatrix_conjTranspose, hpk.eq, hcomm]
    exact hm.sub Matrix.isHermitian_one
  change genericSymKernel ⟨-1, 2, [⟨1, 1, fun _ ↦ (CFC.sqrt σ)⁻¹⟩],
    (sandChi2Poly σ).deg_le⟩ = _
  refine genericSymKernel_mk_eq _ _ _ _ ?_ hherm
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, neg_smul,
    one_smul]
  rw [padTermKernel_two_deg2, hpi, hcomm, ← two_smul ℂ, smul_smul,
    show (1 / 2 : ℂ) * 2 = 1 by norm_num, one_smul, add_comm, ← sub_eq_add_neg]

theorem firstMarginalKernel_genericSymKernel_sandChi2Poly (σ : Matrix d d ℂ)
    {ρ : Matrix d d ℂ} (hρ : ρ.IsHermitian) (htr : ρ.trace = 1) :
    firstMarginalKernel (genericSymKernel (sandChi2Poly σ)) ρ =
      (CFC.sqrt σ)⁻¹ * ρ * (CFC.sqrt σ)⁻¹ - 1 := by
  simpa [sub_eq_add_neg] using firstMarginalKernel_deg2 (P := sandChi2Poly σ) (c := -1) rfl
    (isRealOnHermitian_sandChi2Poly σ) hρ htr (polyGrad_sandChi2Poly σ ρ)
    (by rw [polyPaddingShift_sandChi2Poly]; norm_num)

/-! #### 6. Bures `χ²`-Divergence Spectral Representation (Table 1 Row 5) -/

/-- Rank-1 spectral eigenprojector `|x⟩⟨x| = U * E_{xx} * Uᴴ` for `σ.PosDef` with
`U = hσ.isHermitian.eigenvectorUnitary`. -/
def buresSpectralProj {σ : Matrix d d ℂ} (hσ : σ.PosDef) (x : d) : Matrix d d ℂ :=
  (hσ.isHermitian.eigenvectorUnitary : Matrix d d ℂ) * Matrix.single x x (1 : ℂ) *
    (hσ.isHermitian.eigenvectorUnitary : Matrix d d ℂ)ᴴ

theorem buresSpectralProj_def {σ : Matrix d d ℂ} (hσ : σ.PosDef) (x : d) :
    buresSpectralProj hσ x =
      (hσ.isHermitian.eigenvectorUnitary : Matrix d d ℂ) * Matrix.single x x (1 : ℂ) *
        (hσ.isHermitian.eigenvectorUnitary : Matrix d d ℂ)ᴴ := rfl

theorem isHermitian_buresSpectralProj {σ : Matrix d d ℂ} (hσ : σ.PosDef) (x : d) :
    (buresSpectralProj hσ x).IsHermitian := by
  have hs : (Matrix.single x x (1 : ℂ))ᴴ = Matrix.single x x 1 := by
    ext i j; by_cases hi : x = i <;> by_cases hj : x = j <;> simp [Matrix.single_apply, hi, hj]
  rw [Matrix.IsHermitian, buresSpectralProj_def, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, hs, Matrix.mul_assoc]

/-- Spectral expansion of the inverse SLD super-operator `Ω_σ(ρ)` (Corollary 5, line 1238):
`∑_{x, y} (2 / (λ_x + λ_y)) |x⟩⟨x| ρ |y⟩⟨y|`. -/
def buresOmegaSpectral {σ : Matrix d d ℂ} (hσ : σ.PosDef) (ρ : Matrix d d ℂ) : Matrix d d ℂ :=
  ∑ x : d, ∑ y : d,
    ((2 : ℂ) *
      ((hσ.isHermitian.eigenvalues x + hσ.isHermitian.eigenvalues y : ℝ) : ℂ)⁻¹) •
      (buresSpectralProj hσ x * ρ * buresSpectralProj hσ y)

theorem buresOmegaSpectral_def {σ : Matrix d d ℂ} (hσ : σ.PosDef) (ρ : Matrix d d ℂ) :
    buresOmegaSpectral hσ ρ =
      ∑ x : d, ∑ y : d,
        ((2 : ℂ) *
          ((hσ.isHermitian.eigenvalues x + hσ.isHermitian.eigenvalues y : ℝ) : ℂ)⁻¹) •
          (buresSpectralProj hσ x * ρ * buresSpectralProj hσ y) := rfl

/-- Weighted 2-copy SWAP operator `\mathbb{S}_σ` (Table 1, line 1368):
`∑_{x, y} (2 / (λ_x + λ_y)) S * (|x⟩⟨x| ⊗ |y⟩⟨y|)`. -/
def buresWeightedSwap {σ : Matrix d d ℂ} (hσ : σ.PosDef) : Matrix (Fin 2 → d) (Fin 2 → d) ℂ :=
  ∑ x : d, ∑ y : d,
    ((2 : ℂ) *
      ((hσ.isHermitian.eigenvalues x + hσ.isHermitian.eigenvalues y : ℝ) : ℂ)⁻¹) •
      (swapMatrix d * Matrix.piKronecker
        (Fin.cases (motive := fun _ ↦ Matrix d d ℂ) (buresSpectralProj hσ x)
          fun _ ↦ buresSpectralProj hσ y))

theorem buresWeightedSwap_def {σ : Matrix d d ℂ} (hσ : σ.PosDef) :
    buresWeightedSwap hσ =
      ∑ x : d, ∑ y : d,
        ((2 : ℂ) *
          ((hσ.isHermitian.eigenvalues x + hσ.isHermitian.eigenvalues y : ℝ) : ℂ)⁻¹) •
          (swapMatrix d * Matrix.piKronecker
            (Fin.cases (motive := fun _ ↦ Matrix d d ℂ) (buresSpectralProj hσ x)
              fun _ ↦ buresSpectralProj hσ y)) := rfl

private lemma mul_single_mul_conjTranspose_apply {α : Type*} [Fintype α] [DecidableEq α]
    (V : Matrix α α ℂ) (p q a b : α) :
    (V * Matrix.single p q (1 : ℂ) * Vᴴ) a b = V a p * star (V b q) := by
  rw [Matrix.mul_assoc, Matrix.mul_apply, Finset.sum_eq_single p]
  · rw [Matrix.mul_apply, Finset.sum_eq_single q]
    · simp
    · intro r _ hr; simp [Ne.symm hr]
    · simp
  · intro w _ hw
    have hz : (Matrix.single p q (1 : ℂ) * Vᴴ) w b = 0 := by
      rw [Matrix.mul_apply]; exact Finset.sum_eq_zero fun r _ ↦ by simp [Ne.symm hw]
    rw [hz, mul_zero]
  · simp

private lemma buresSpectralProj_apply {σ : Matrix d d ℂ} (hσ : σ.PosDef) (x i j : d) :
    buresSpectralProj hσ x i j =
      (hσ.isHermitian.eigenvectorUnitary : Matrix d d ℂ) i x *
        star ((hσ.isHermitian.eigenvectorUnitary : Matrix d d ℂ) j x) :=
  mul_single_mul_conjTranspose_apply _ x x i j

theorem buresWeightedSwap_apply {σ : Matrix d d ℂ} (hσ : σ.PosDef) (a b : Fin 2 → d) :
    buresWeightedSwap hσ a b =
      ∑ x : d, ∑ y : d,
        ((2 : ℂ) *
          ((hσ.isHermitian.eigenvalues x + hσ.isHermitian.eigenvalues y : ℝ) : ℂ)⁻¹) *
          ((hσ.isHermitian.eigenvectorUnitary : Matrix d d ℂ) (a 0) y *
            (hσ.isHermitian.eigenvectorUnitary : Matrix d d ℂ) (a 1) x *
            star ((hσ.isHermitian.eigenvectorUnitary : Matrix d d ℂ) (b 0) x) *
            star ((hσ.isHermitian.eigenvectorUnitary : Matrix d d ℂ) (b 1) y)) := by
  rw [buresWeightedSwap_def]; simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  congr 1; rw [← piKronecker_two_eq_finCases, Matrix.mul_apply]
  let a' : Fin 2 → d := ![a 1, a 0]
  rw [Finset.sum_eq_single a']
  · have ha' : a 1 = a' 0 ∧ a 0 = a' 1 := ⟨rfl, rfl⟩
    rw [swapMatrix_apply, ite_eq_left_iff.mpr fun h ↦ absurd ha' h, one_mul, piKronecker_two_apply]
    dsimp only [a', Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [buresSpectralProj_apply, buresSpectralProj_apply]; ring
  · intro z _ hz
    have hne : ¬(a 1 = z 0 ∧ a 0 = z 1) := fun h ↦ hz (by ext i; fin_cases i <;> simp [a', h])
    rw [swapMatrix_apply]; simp [hne]
  · simp

theorem buresWeightedSwap_eq_prodUnitary_conj {σ : Matrix d d ℂ} (hσ : σ.PosDef) :
    buresWeightedSwap hσ =
      prodUnitary 2 hσ.isHermitian.eigenvectorUnitary *
        (∑ x : d, ∑ y : d,
          ((2 : ℂ) *
            ((hσ.isHermitian.eigenvalues x + hσ.isHermitian.eigenvalues y : ℝ) : ℂ)⁻¹) •
            Matrix.single ![y, x] ![x, y] (1 : ℂ)) *
        (prodUnitary 2 hσ.isHermitian.eigenvectorUnitary)ᴴ := by
  let U : Matrix d d ℂ := (hσ.isHermitian.eigenvectorUnitary : Matrix d d ℂ)
  let U2 := prodUnitary 2 hσ.isHermitian.eigenvectorUnitary
  have hU2 (p q : Fin 2 → d) : U2 p q = U (p 0) (q 0) * U (p 1) (q 1) := by
    simp [U2, prodUnitary_def, Matrix.piKronecker_apply, Fin.prod_univ_two, U]
  ext a b; rw [buresWeightedSwap_apply]
  simp_rw [Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  rw [mul_single_mul_conjTranspose_apply U2 ![y, x] ![x, y] a b, hU2, hU2]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, star_mul']; ring

theorem commute_swapMatrix_buresWeightedSwap {σ : Matrix d d ℂ} (hσ : σ.PosDef) :
    Commute (swapMatrix d) (buresWeightedSwap hσ) := by
  rw [Commute, SemiconjBy, buresWeightedSwap_def]
  have h1 (x y : d) : swapMatrix d * (swapMatrix d * Matrix.piKronecker
      (Fin.cases (motive := fun _ ↦ Matrix d d ℂ) (buresSpectralProj hσ x)
        fun _ ↦ buresSpectralProj hσ y)) =
      Matrix.piKronecker ![buresSpectralProj hσ x, buresSpectralProj hσ y] := by
    rw [← Matrix.mul_assoc, swapMatrix_sq, Matrix.one_mul, piKronecker_two_eq_finCases]
  have h2 (x y : d) : (swapMatrix d * Matrix.piKronecker
      (Fin.cases (motive := fun _ ↦ Matrix d d ℂ) (buresSpectralProj hσ x)
        fun _ ↦ buresSpectralProj hσ y)) * swapMatrix d =
      Matrix.piKronecker ![buresSpectralProj hσ y, buresSpectralProj hσ x] := by
    rw [← piKronecker_two_eq_finCases, swapMatrix_conj_piKronecker]
  simp_rw [Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul, h1, h2]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  rw [add_comm (hσ.isHermitian.eigenvalues x) (hσ.isHermitian.eigenvalues y)]

theorem isHermitian_buresWeightedSwap {σ : Matrix d d ℂ} (hσ : σ.PosDef) :
    (buresWeightedSwap hσ).IsHermitian := by
  rw [Matrix.IsHermitian, buresWeightedSwap_def, Matrix.conjTranspose_sum]
  have hterm (x y : d) :
      (((2 : ℂ) *
        ((hσ.isHermitian.eigenvalues x + hσ.isHermitian.eigenvalues y : ℝ) : ℂ)⁻¹) •
        (swapMatrix d * Matrix.piKronecker
          (Fin.cases (motive := fun _ ↦ Matrix d d ℂ) (buresSpectralProj hσ x)
            fun _ ↦ buresSpectralProj hσ y)))ᴴ =
        ((2 : ℂ) *
          ((hσ.isHermitian.eigenvalues x + hσ.isHermitian.eigenvalues y : ℝ) : ℂ)⁻¹) •
          (swapMatrix d * Matrix.piKronecker
            (Fin.cases (motive := fun _ ↦ Matrix d d ℂ) (buresSpectralProj hσ y)
              fun _ ↦ buresSpectralProj hσ x)) := by
    have hpk :
        (Matrix.piKronecker ![buresSpectralProj hσ x, buresSpectralProj hσ y])ᴴ =
          Matrix.piKronecker ![buresSpectralProj hσ x, buresSpectralProj hσ y] := by
      rw [Matrix.piKronecker_conjTranspose]; congr 1; funext i; fin_cases i
      · exact (isHermitian_buresSpectralProj hσ x).eq
      · exact (isHermitian_buresSpectralProj hσ y).eq
    have hstar : star ((2 : ℂ) * ((hσ.isHermitian.eigenvalues x +
        hσ.isHermitian.eigenvalues y : ℝ) : ℂ)⁻¹) =
        (2 : ℂ) * ((hσ.isHermitian.eigenvalues x + hσ.isHermitian.eigenvalues y : ℝ) : ℂ)⁻¹ := by
      simp
    rw [Matrix.conjTranspose_smul, hstar, ← piKronecker_two_eq_finCases, Matrix.conjTranspose_mul,
      swapMatrix_conjTranspose, hpk, piKronecker_mul_swapMatrix_eq, piKronecker_two_eq_finCases]
  simp_rw [Matrix.conjTranspose_sum, hterm]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  rw [add_comm (hσ.isHermitian.eigenvalues x) (hσ.isHermitian.eigenvalues y)]

/-- Bures `χ²`-divergence `χ²_B(ρ‖σ) = ∑_{x,y} (2 / (λ_x + λ_y)) Tr[ρ |y⟩⟨y| ρ |x⟩⟨x|] - 1`
in the spectral eigenbasis of a positive-definite reference state `σ` (Section I, lines 400–408). -/
def buresChi2SpectralPoly (σ : Matrix d d ℂ) (hσ : σ.PosDef) : InterleavedPoly d where
  constTerm := -1
  maxDeg := 2
  terms := (Finset.univ : Finset (d × d)).toList.map fun p ↦
    ⟨1, (2 : ℂ) * ((hσ.isHermitian.eigenvalues p.1 + hσ.isHermitian.eigenvalues p.2 : ℝ) : ℂ)⁻¹,
      Fin.cases (motive := fun _ ↦ Matrix d d ℂ) (buresSpectralProj hσ p.1)
        fun _ : Fin 1 ↦ buresSpectralProj hσ p.2⟩
  deg_le := by intro t ht; obtain ⟨p, _, rfl⟩ := List.mem_map.mp ht; exact le_rfl

theorem buresChi2SpectralPoly_def (σ : Matrix d d ℂ) (hσ : σ.PosDef) :
    buresChi2SpectralPoly σ hσ =
      ⟨-1, 2, (Finset.univ : Finset (d × d)).toList.map fun p ↦
        ⟨1, (2 : ℂ) *
            ((hσ.isHermitian.eigenvalues p.1 + hσ.isHermitian.eigenvalues p.2 : ℝ) : ℂ)⁻¹,
          Fin.cases (motive := fun _ ↦ Matrix d d ℂ) (buresSpectralProj hσ p.1)
            fun _ : Fin 1 ↦ buresSpectralProj hσ p.2⟩,
        by intro t ht; obtain ⟨p, _, rfl⟩ := List.mem_map.mp ht; exact le_rfl⟩ := rfl

private lemma finset_toList_map_sum {α M : Type*} [AddCommMonoid M] (s : Finset α) (f : α → M) :
    (s.toList.map f).sum = ∑ x ∈ s, f x := by
  have h : (s.toList.map f).sum = (Multiset.map f ↑s.toList).sum := rfl
  rw [h, Finset.coe_toList]; exact (Finset.sum_eq_multiset_sum s f).symm

theorem evalPoly_buresChi2SpectralPoly {σ : Matrix d d ℂ} (hσ : σ.PosDef) (ρ : Matrix d d ℂ) :
    evalPoly (buresChi2SpectralPoly σ hσ) ρ =
      (∑ x : d, ∑ y : d,
        (2 : ℂ) * ((hσ.isHermitian.eigenvalues x + hσ.isHermitian.eigenvalues y : ℝ) : ℂ)⁻¹ *
          (buresSpectralProj hσ x * ρ * buresSpectralProj hσ y * ρ).trace) - 1 := by
  rw [evalPoly_def, buresChi2SpectralPoly_def]; dsimp only
  rw [List.map_map, finset_toList_map_sum, Fintype.sum_prod_type]
  simp only [Function.comp_apply, evalTerm_pair]; ring

private lemma single_diag_one_mul (x : d) (M : Matrix d d ℂ) (a b : d) :
    (Matrix.single x x (1 : ℂ) * M) a b = if x = a then M x b else 0 := by
  by_cases ha : x = a <;> simp [Matrix.mul_apply, Matrix.single_apply, ha]

theorem trace_buresSpectralProj_mul_eq_normSq {σ : Matrix d d ℂ} (hσ : σ.PosDef)
    {ρ : Matrix d d ℂ} (hρ : ρ.IsHermitian) (x y : d) :
    (buresSpectralProj hσ x * ρ * buresSpectralProj hσ y * ρ).trace =
      (Complex.normSq (((hσ.isHermitian.eigenvectorUnitary : Matrix d d ℂ)ᴴ * ρ *
        (hσ.isHermitian.eigenvectorUnitary : Matrix d d ℂ)) x y) : ℂ) := by
  let U : Matrix d d ℂ := (hσ.isHermitian.eigenvectorUnitary : Matrix d d ℂ)
  let R : Matrix d d ℂ := Uᴴ * ρ * U
  have hR_herm : R.IsHermitian := by
    rw [Matrix.IsHermitian]; simp only [R, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hρ.eq, Matrix.mul_assoc]
  have htr : (buresSpectralProj hσ x * ρ * buresSpectralProj hσ y * ρ).trace =
      ((Matrix.single x x (1 : ℂ) * R) * (Matrix.single y y (1 : ℂ) * R)).trace := by
    change (U * Matrix.single x x 1 * Uᴴ * ρ * (U * Matrix.single y y 1 * Uᴴ) * ρ).trace = _
    rw [show U * Matrix.single x x 1 * Uᴴ * ρ * (U * Matrix.single y y 1 * Uᴴ) * ρ =
        U * (Matrix.single x x 1 * Uᴴ * ρ * U * Matrix.single y y 1 * Uᴴ * ρ) from by
          simp only [Matrix.mul_assoc],
      Matrix.trace_mul_comm U]
    simp only [R, Matrix.mul_assoc]
  have hcalc : ((Matrix.single x x (1 : ℂ) * R) * (Matrix.single y y (1 : ℂ) * R)).trace =
      R x y * R y x := by
    change ∑ a : d, ∑ b : d, (Matrix.single x x (1 : ℂ) * R) a b *
      (Matrix.single y y (1 : ℂ) * R) b a = R x y * R y x
    simp_rw [single_diag_one_mul]
    rw [Finset.sum_eq_single x (fun a _ ha ↦ by simp [ha.symm]) (by simp)]
    simp only [↓reduceIte]
    rw [Finset.sum_eq_single y (fun b _ hb ↦ by simp [hb.symm]) (by simp)]; simp
  rw [htr, hcalc, ← hR_herm.apply y x]; exact Complex.mul_conj _

theorem isRealOnHermitian_buresChi2SpectralPoly {σ : Matrix d d ℂ} (hσ : σ.PosDef) :
    (buresChi2SpectralPoly σ hσ).IsRealOnHermitian := by
  intro ρ hρ
  rw [evalPoly_buresChi2SpectralPoly, star_sub, star_one, star_sum]; congr 1
  refine Finset.sum_congr rfl fun x _ ↦ ?_; rw [star_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  have htr_star : star (buresSpectralProj hσ x * ρ * buresSpectralProj hσ y * ρ).trace =
      (buresSpectralProj hσ x * ρ * buresSpectralProj hσ y * ρ).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_mul, (isHermitian_buresSpectralProj hσ x).eq,
      (isHermitian_buresSpectralProj hσ y).eq, hρ.eq]
    simp only [← Matrix.mul_assoc]
    rw [Matrix.trace_mul_comm _ (buresSpectralProj hσ x)]; simp only [← Matrix.mul_assoc]
  rw [star_mul', star_mul', show star (2 : ℂ) = 2 from by simp,
    show star ((hσ.isHermitian.eigenvalues x + hσ.isHermitian.eigenvalues y : ℝ) : ℂ)⁻¹ =
      ((hσ.isHermitian.eigenvalues x + hσ.isHermitian.eigenvalues y : ℝ) : ℂ)⁻¹ from by simp,
    htr_star]

theorem polyGrad_buresChi2SpectralPoly {σ : Matrix d d ℂ} (hσ : σ.PosDef) (ρ : Matrix d d ℂ) :
    polyGrad (buresChi2SpectralPoly σ hσ) ρ = (2 : ℂ) • buresOmegaSpectral hσ ρ := by
  rw [polyGrad_def, buresChi2SpectralPoly_def, buresOmegaSpectral_def]; dsimp only
  rw [List.map_map, finset_toList_map_sum, Fintype.sum_prod_type]
  simp only [Function.comp_apply, termGrad_pair, smul_add, Finset.sum_add_distrib]
  have hswap :
      (∑ x : d, ∑ y : d,
        ((2 : ℂ) * ((hσ.isHermitian.eigenvalues x + hσ.isHermitian.eigenvalues y : ℝ) : ℂ)⁻¹) •
          (buresSpectralProj hσ y * ρ * buresSpectralProj hσ x)) =
        ∑ x : d, ∑ y : d,
          ((2 : ℂ) * ((hσ.isHermitian.eigenvalues x + hσ.isHermitian.eigenvalues y : ℝ) : ℂ)⁻¹) •
            (buresSpectralProj hσ x * ρ * buresSpectralProj hσ y) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    rw [add_comm (hσ.isHermitian.eigenvalues y) (hσ.isHermitian.eigenvalues x)]
  rw [hswap, ← two_smul ℂ]

theorem polyPaddingShift_buresChi2SpectralPoly {σ : Matrix d d ℂ} (hσ : σ.PosDef)
    (ρ : Matrix d d ℂ) :
    polyPaddingShift (buresChi2SpectralPoly σ hσ) ρ = -2 := by
  rw [polyPaddingShift_def, buresChi2SpectralPoly_def]; dsimp only
  rw [List.map_map, finset_toList_map_sum]; simp

theorem genericSymKernel_buresChi2SpectralPoly {σ : Matrix d d ℂ} (hσ : σ.PosDef) :
    genericSymKernel (buresChi2SpectralPoly σ hσ) =
      (buresWeightedSwap hσ - 1 : Matrix (Fin 2 → d) (Fin 2 → d) ℂ) := by
  let w (x y : d) : ℂ :=
    ((hσ.isHermitian.eigenvalues x + hσ.isHermitian.eigenvalues y : ℝ) : ℂ)⁻¹
  let K (x y : d) : Matrix (Fin 2 → d) (Fin 2 → d) ℂ :=
    swapMatrix d * Matrix.piKronecker
      (Fin.cases (motive := fun _ ↦ Matrix d d ℂ) (buresSpectralProj hσ x)
        fun _ ↦ buresSpectralProj hσ y)
  have hdeg : ∀ t ∈ ((Finset.univ : Finset (d × d)).toList.map fun p ↦
      ({ m := 1, coeff := (2 : ℂ) * w p.1 p.2,
         mats := Fin.cases (motive := fun _ ↦ Matrix d d ℂ) (buresSpectralProj hσ p.1)
           fun _ : Fin 1 ↦ buresSpectralProj hσ p.2 } : InterleavedTerm d)), t.m + 1 ≤ 2 := by
    intro t ht; obtain ⟨p, _, rfl⟩ := List.mem_map.mp ht; exact le_rfl
  change genericSymKernel ⟨-1, 2, _, hdeg⟩ = _
  refine genericSymKernel_mk_eq _ _ _ _ ?_ ((isHermitian_buresWeightedSwap hσ).sub
    Matrix.isHermitian_one)
  rw [List.map_map, finset_toList_map_sum, Fintype.sum_prod_type]
  simp only [Function.comp_apply, neg_smul, one_smul]
  have hterm (x y : d) :
      padTermKernel 2 ⟨1, (2 : ℂ) * w x y,
        Fin.cases (motive := fun _ ↦ Matrix d d ℂ) (buresSpectralProj hσ x)
          fun _ : Fin 1 ↦ buresSpectralProj hσ y⟩ = w x y • K y x + w x y • K x y := by
    rw [padTermKernel_two_deg2, ← piKronecker_two_eq_finCases,
      piKronecker_mul_swapMatrix_eq, piKronecker_two_eq_finCases,
      piKronecker_two_eq_finCases (buresSpectralProj hσ x), smul_add,
      show ((2 : ℂ) * w x y) / 2 = w x y by ring]
  simp_rw [hterm, Finset.sum_add_distrib]
  have hswap : (∑ x : d, ∑ y : d, w x y • K y x) = ∑ x : d, ∑ y : d, w x y • K x y := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    dsimp only [w]; rw [add_comm]
  rw [hswap, ← Finset.sum_add_distrib, buresWeightedSwap_def]
  have hsum : (∑ x : d, (∑ y : d, w x y • K x y + ∑ y : d, w x y • K x y)) =
      ∑ x : d, ∑ y : d, ((2 : ℂ) * w x y) • K x y := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun y _ ↦ by rw [← add_smul, ← two_mul]
  rw [hsum, add_comm, ← sub_eq_add_neg]

theorem firstMarginalKernel_genericSymKernel_buresChi2SpectralPoly {σ ρ : Matrix d d ℂ}
    (hσ : σ.PosDef) (hρ : ρ.IsHermitian) (htr : ρ.trace = 1) :
    firstMarginalKernel (genericSymKernel (buresChi2SpectralPoly σ hσ)) ρ =
      buresOmegaSpectral hσ ρ - 1 := by
  simpa [sub_eq_add_neg] using firstMarginalKernel_deg2 (P := buresChi2SpectralPoly σ hσ) (c := -1)
    rfl (isRealOnHermitian_buresChi2SpectralPoly hσ) hρ htr (polyGrad_buresChi2SpectralPoly hσ ρ)
    (by rw [polyPaddingShift_buresChi2SpectralPoly]; norm_num)

/-! #### 7. Krylov Shadow Tomography Polynomial `T_k` -/

/-- Binomial alternating coefficient `μ_l^{(k)} = choose k l - 2 * choose k (l-1) + choose k (l-2)`
with explicit guards at `l = 0` and `l = 1` against `ℕ` subtraction saturation. -/
def krylovCoeff (k l : ℕ) : ℤ :=
  (Nat.choose k l : ℤ) - (if 1 ≤ l then 2 * (Nat.choose k (l - 1) : ℤ) else 0) +
    (if 2 ≤ l then (Nat.choose k (l - 2) : ℤ) else 0)

theorem krylovCoeff_def (k l : ℕ) :
    krylovCoeff k l =
      (Nat.choose k l : ℤ) - (if 1 ≤ l then 2 * (Nat.choose k (l - 1) : ℤ) else 0) +
        (if 2 ≤ l then (Nat.choose k (l - 2) : ℤ) else 0) := rfl

/-- Interleaved operator sequence for the `l`-th term of the Krylov polynomial `T_k`. -/
def krylovTermMats (H : Matrix d d ℂ) (k : ℕ) (l : Fin (k + 3)) :
    Fin (k + 2) → Matrix d d ℂ :=
  if l.1 = 0 ∨ l.1 = k + 2 then
    Fin.cases (motive := fun _ ↦ Matrix d d ℂ) (H ^ 2) fun _ : Fin (k + 1) ↦ 1
  else
    fun j ↦ if j.1 = 0 then H else if j.1 = l.1 then H else 1

/-- Krylov shadow tomography polynomial `T_k` (`\label{eq:Tk_general}`, line 412) of degree `k + 2`
for a known Hermitian observable `H`. -/
def krylovTkPoly (H : Matrix d d ℂ) (k : ℕ) : InterleavedPoly d where
  constTerm := 0
  maxDeg := k + 2
  terms := List.ofFn fun l : Fin (k + 3) ↦
    ⟨k + 1, ((2 : ℂ) ^ k)⁻¹ * (krylovCoeff k l.1 : ℂ), krylovTermMats H k l⟩
  deg_le := by intro t ht; obtain ⟨l, rfl⟩ := List.mem_ofFn.mp ht; exact le_rfl

theorem krylovTkPoly_def (H : Matrix d d ℂ) (k : ℕ) :
    krylovTkPoly H k =
      ⟨0, k + 2, List.ofFn fun l : Fin (k + 3) ↦
        ⟨k + 1, ((2 : ℂ) ^ k)⁻¹ * (krylovCoeff k l.1 : ℂ), krylovTermMats H k l⟩,
        (krylovTkPoly H k).deg_le⟩ := rfl

private lemma finMatProd_if_zero (H ρ : Matrix d d ℂ) :
    ∀ (n : ℕ) (_ : 0 < n),
      finMatProd (fun j : Fin n ↦ if j.1 = 0 then H * ρ else ρ) = H * ρ ^ n
  | 0, hn => absurd hn (lt_irrefl 0)
  | n + 1, _ => by
    rw [finMatProd_succ]; simp only [Fin.val_zero, ↓reduceIte]
    have htail : Fin.tail (fun j : Fin (n + 1) ↦ if j.1 = 0 then H * ρ else ρ) = fun _ ↦ ρ := by
      funext j; simp [Fin.tail]
    rw [htail, finMatProd_const, Matrix.mul_assoc, ← pow_succ']

private lemma trace_finMatProd_krylovTermMats (H ρ : Matrix d d ℂ) (k : ℕ) (l : Fin (k + 3)) :
    (finMatProd fun j : Fin (k + 2) ↦ krylovTermMats H k l j * ρ).trace =
      (H * ρ ^ l.1 * H * ρ ^ (k + 2 - l.1)).trace := by
  by_cases h0 : l.1 = 0
  · simp only [krylovTermMats, h0, true_or, ↓reduceIte]
    rw [finMatProd_succ, Fin.cases_zero, show Fin.tail (fun j : Fin (k + 2) ↦
        (Fin.cases (motive := fun _ ↦ Matrix d d ℂ) (H ^ 2) fun _ : Fin (k + 1) ↦ 1) j * ρ) =
        fun _ : Fin (k + 1) ↦ (1 : Matrix d d ℂ) * ρ from rfl,
      finMatProd_const_mul_right, Nat.sub_zero, pow_zero, Matrix.mul_one, sq]
    simp only [Matrix.mul_assoc, ← pow_succ']
  · by_cases hlast : l.1 = k + 2
    · simp only [krylovTermMats, hlast, or_true, ↓reduceIte]
      rw [finMatProd_succ, Fin.cases_zero, show Fin.tail (fun j : Fin (k + 2) ↦
          (Fin.cases (motive := fun _ ↦ Matrix d d ℂ) (H ^ 2) fun _ : Fin (k + 1) ↦ 1) j * ρ) =
          fun _ : Fin (k + 1) ↦ (1 : Matrix d d ℂ) * ρ from rfl,
        finMatProd_const_mul_right, Nat.sub_self, pow_zero, Matrix.mul_one, sq,
        Matrix.mul_assoc (H * H) ρ, ← pow_succ', Matrix.mul_assoc H H, Matrix.trace_mul_comm H]
    · have hmid : 0 < l.1 ∧ l.1 < k + 2 := by have := l.isLt; omega
      have hmats : krylovTermMats H k l =
          fun j ↦ if j.1 = 0 then H else if j.1 = l.1 then H else 1 := by
        simp only [krylovTermMats, h0, hlast, or_self, ↓reduceIte]
      rw [hmats]
      have hsplit : l.1 + (k + 2 - l.1) = k + 2 := Nat.add_sub_of_le hmid.2.le
      let B : Fin (k + 2) → Matrix d d ℂ :=
        fun j ↦ (if j.1 = 0 then H else if j.1 = l.1 then H else 1) * ρ
      let B₁ : Fin l.1 → Matrix d d ℂ := fun j ↦ if j.1 = 0 then H * ρ else ρ
      let B₂ : Fin (k + 2 - l.1) → Matrix d d ℂ := fun j ↦ if j.1 = 0 then H * ρ else ρ
      have hB_eq : B ∘ finCongr hsplit = Fin.append B₁ B₂ := by
        ext1 j; refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) j
        · simp only [Function.comp_apply, finCongr_apply, Fin.append_left, B, B₁]
          by_cases ha : a.1 = 0 <;> simp [ha, a.isLt.ne]
        · simp only [Function.comp_apply, finCongr_apply, Fin.append_right, B, B₂]
          by_cases hb : b.1 = 0
          · simp [hb, h0]
          · simp only [hb, ↓reduceIte, Fin.val_cast, Fin.val_natAdd]
            rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)),
              ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)), Matrix.one_mul]
      change (finMatProd B).trace = _
      rw [← finMatProd_congr_len hsplit (B ∘ finCongr hsplit) B (fun _ ↦ rfl), hB_eq,
        finMatProd_append, finMatProd_if_zero H ρ l.1 hmid.1,
        finMatProd_if_zero H ρ (k + 2 - l.1) (by omega)]
      simp only [Matrix.mul_assoc]

theorem evalPoly_krylovTkPoly (H : Matrix d d ℂ) (k : ℕ) (ρ : Matrix d d ℂ) :
    evalPoly (krylovTkPoly H k) ρ =
      ((2 : ℂ) ^ k)⁻¹ * ∑ l : Fin (k + 3),
        (krylovCoeff k l.1 : ℂ) * (H * ρ ^ l.1 * H * ρ ^ (k + 2 - l.1)).trace := by
  rw [evalPoly_def, krylovTkPoly_def]; dsimp only
  rw [zero_add, List.map_ofFn, List.sum_ofFn, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  simp only [Function.comp_apply, evalTerm_def]; rw [trace_finMatProd_krylovTermMats]; ring

private lemma krylovCoeff_rev (k : ℕ) (l : Fin (k + 3)) :
    krylovCoeff k l.rev.1 = krylovCoeff k l.1 := by
  have hl : l.rev.1 = k + 2 - l.1 := by rw [Fin.val_rev]; omega
  rw [krylovCoeff_def, krylovCoeff_def, hl]
  have h1 : (Nat.choose k (k + 2 - l.1) : ℤ) =
      if 2 ≤ l.1 then (Nat.choose k (l.1 - 2) : ℤ) else 0 := by
    split_ifs with h2
    · rw [← show k - (l.1 - 2) = k + 2 - l.1 by omega,
        Nat.choose_symm (by have := l.isLt; omega)]
    · simp [Nat.choose_eq_zero_of_lt (by omega : k < k + 2 - l.1)]
  have h2 : (if 1 ≤ k + 2 - l.1 then 2 * (Nat.choose k (k + 2 - l.1 - 1) : ℤ) else 0) =
      if 1 ≤ l.1 then 2 * (Nat.choose k (l.1 - 1) : ℤ) else 0 := by
    by_cases ha : 1 ≤ k + 2 - l.1 <;> by_cases hb : 1 ≤ l.1
    · simp only [ha, ↓reduceIte, hb]
      rw [← show k - (l.1 - 1) = k + 2 - l.1 - 1 by omega, Nat.choose_symm (by omega)]
    · simp [ha, hb, Nat.choose_eq_zero_of_lt (by omega : k < k + 2 - l.1 - 1)]
    · simp [ha, hb, Nat.choose_eq_zero_of_lt (by omega : k < l.1 - 1)]
    · simp [ha, hb]
  have h3 : (if 2 ≤ k + 2 - l.1 then (Nat.choose k (k + 2 - l.1 - 2) : ℤ) else 0) =
      (Nat.choose k l.1 : ℤ) := by
    split_ifs with ha
    · rw [← show k - l.1 = k + 2 - l.1 - 2 by omega, Nat.choose_symm (by omega)]
    · simp [Nat.choose_eq_zero_of_lt (by omega : k < l.1)]
  rw [h1, h2, h3]; ring

theorem isRealOnHermitian_krylovTkPoly {H : Matrix d d ℂ} (hH : H.IsHermitian) (k : ℕ) :
    (krylovTkPoly H k).IsRealOnHermitian := by
  intro ρ hρ
  have h2 : star (((2 : ℂ) ^ k)⁻¹) = ((2 : ℂ) ^ k)⁻¹ := by simp
  have hc (l : Fin (k + 3)) : star (krylovCoeff k l.1 : ℂ) = (krylovCoeff k l.1 : ℂ) := by simp
  rw [evalPoly_krylovTkPoly, star_mul', h2]; congr 1; rw [star_sum]
  refine (Finset.sum_congr rfl fun l _ ↦ ?_).trans
    (Fintype.sum_equiv Fin.revPerm
      (fun l : Fin (k + 3) ↦
        (krylovCoeff k l.1 : ℂ) * (H * ρ ^ (k + 2 - l.1) * H * ρ ^ l.1).trace)
      (fun l : Fin (k + 3) ↦
        (krylovCoeff k l.1 : ℂ) * (H * ρ ^ l.1 * H * ρ ^ (k + 2 - l.1)).trace)
      fun l ↦ ?_)
  · rw [star_mul', hc, ← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_pow,
      Matrix.conjTranspose_pow, hH.eq, hρ.eq]
    simp only [← Matrix.mul_assoc]; rw [Matrix.trace_mul_comm _ H]; simp only [← Matrix.mul_assoc]
  · simp only [Fin.revPerm_apply, krylovCoeff_rev]
    have hl : l.rev.1 = k + 2 - l.1 := by rw [Fin.val_rev]; omega
    have hl' : k + 2 - (k + 2 - l.1) = l.1 := by omega
    rw [hl, hl']

private lemma hasDerivAt_pow_add_smul_entry (ρ X : Matrix d d ℂ) :
    ∀ (n : ℕ) (i j : d),
      HasDerivAt (fun s : ℝ ↦ ((ρ + (s : ℂ) • X) ^ n) i j)
        ((∑ u : Fin n, ρ ^ (n - 1 - u.1) * X * ρ ^ u.1) i j) 0
  | 0, i, j => by simpa using hasDerivAt_const (0 : ℝ) ((1 : Matrix d d ℂ) i j)
  | n + 1, i, j => by
    have hadd (a b : d) : HasDerivAt (fun s : ℝ ↦ (ρ + (s : ℂ) • X) a b) (X a b) 0 := by
      have h1 : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 0 := (hasDerivAt_id (0 : ℝ)).ofReal_comp
      simpa using (h1.mul_const (X a b)).const_add (ρ a b)
    have hpow :
        (fun s : ℝ ↦ ((ρ + (s : ℂ) • X) ^ (n + 1)) i j) =
          fun s : ℝ ↦ ∑ k ∈ (Finset.univ : Finset d),
            ((ρ + (s : ℂ) • X) ^ n) i k * (ρ + (s : ℂ) • X) k j := by
      funext s; rw [pow_succ, Matrix.mul_apply]
    rw [hpow]
    have hsum := HasDerivAt.fun_sum (u := (Finset.univ : Finset d)) fun k _ ↦
      (hasDerivAt_pow_add_smul_entry ρ X n i k).fun_mul (hadd k j)
    convert hsum using 1
    have h0 : (ρ ^ (n + 1 - 1 - (0 : Fin (n + 1)).1) * X * ρ ^ (0 : Fin (n + 1)).1) i j =
        ∑ k : d, (ρ ^ n) i k * X k j := by
      rw [Fin.val_zero, Nat.add_sub_cancel, Nat.sub_zero, pow_zero, Matrix.mul_one,
        Matrix.mul_apply]
    have htail :
        (∑ u : Fin n, (ρ ^ (n + 1 - 1 - u.succ.1) * X * ρ ^ u.succ.1) i j) =
          ∑ k : d, (∑ u : Fin n, (ρ ^ (n - 1 - u.1) * X * ρ ^ u.1) i k) * ρ k j := by
      simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [Fin.val_succ, show n + 1 - 1 - (u.1 + 1) = n - 1 - u.1 by omega, pow_succ,
        ← Matrix.mul_assoc, Matrix.mul_apply]
    rw [Matrix.sum_apply, Fin.sum_univ_succ, h0, htail, add_comm]
    simp only [Complex.ofReal_zero, zero_smul, add_zero, Matrix.sum_apply, Finset.sum_add_distrib]

private lemma hasDerivAt_trace_mul_pow_mul_pow (H ρ X : Matrix d d ℂ) (l r : ℕ) :
    HasDerivAt
      (fun s : ℝ ↦ (H * (ρ + (s : ℂ) • X) ^ l * H * (ρ + (s : ℂ) • X) ^ r).trace)
      (((∑ a : Fin l, ρ ^ a.1 * H * ρ ^ r * H * ρ ^ (l - 1 - a.1) +
        ∑ b : Fin r, ρ ^ b.1 * H * ρ ^ l * H * ρ ^ (r - 1 - b.1)) * X).trace) 0 := by
  let Pl := ∑ a : Fin l, ρ ^ (l - 1 - a.1) * X * ρ ^ a.1
  let Pr := ∑ b : Fin r, ρ ^ (r - 1 - b.1) * X * ρ ^ b.1
  have hf1 (i j : d) :
      HasDerivAt (fun s : ℝ ↦ (H * (ρ + (s : ℂ) • X) ^ l) i j) ((H * Pl) i j) 0 := by
    simp only [Matrix.mul_apply]
    exact HasDerivAt.fun_sum (u := (Finset.univ : Finset d)) fun k _ ↦
      (hasDerivAt_pow_add_smul_entry ρ X l k j).const_mul (H i k)
  have hf2 (i j : d) :
      HasDerivAt (fun s : ℝ ↦ (H * (ρ + (s : ℂ) • X) ^ r) i j) ((H * Pr) i j) 0 := by
    simp only [Matrix.mul_apply]
    exact HasDerivAt.fun_sum (u := (Finset.univ : Finset d)) fun k _ ↦
      (hasDerivAt_pow_add_smul_entry ρ X r k j).const_mul (H i k)
  have hfn :
      (fun s : ℝ ↦ (H * (ρ + (s : ℂ) • X) ^ l * H * (ρ + (s : ℂ) • X) ^ r).trace) =
        fun s : ℝ ↦ ∑ i ∈ (Finset.univ : Finset d), ∑ k ∈ (Finset.univ : Finset d),
          (H * (ρ + (s : ℂ) • X) ^ l) i k * (H * (ρ + (s : ℂ) • X) ^ r) k i := by
    funext s; rw [Matrix.mul_assoc (H * (ρ + (s : ℂ) • X) ^ l)]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  rw [hfn]
  have hder := HasDerivAt.fun_sum (u := (Finset.univ : Finset d)) fun i _ ↦
    HasDerivAt.fun_sum (u := (Finset.univ : Finset d)) fun k _ ↦ (hf1 i k).fun_mul (hf2 k i)
  convert hder using 1
  simp only [Complex.ofReal_zero, zero_smul, add_zero, Matrix.add_mul, Matrix.trace_add,
    Finset.sum_mul, Matrix.trace_sum]
  have hcyc1 (a : Fin l) :
      (ρ ^ a.1 * H * ρ ^ r * H * ρ ^ (l - 1 - a.1) * X).trace =
        ∑ i : d, ∑ k : d, (H * (ρ ^ (l - 1 - a.1) * X * ρ ^ a.1)) i k * (H * ρ ^ r) k i := by
    have ht : (ρ ^ a.1 * H * ρ ^ r * H * ρ ^ (l - 1 - a.1) * X).trace =
        (H * (ρ ^ (l - 1 - a.1) * X * ρ ^ a.1) * (H * ρ ^ r)).trace := by
      rw [show ρ ^ a.1 * H * ρ ^ r * H * ρ ^ (l - 1 - a.1) * X =
          (ρ ^ a.1 * (H * ρ ^ r)) * (H * ρ ^ (l - 1 - a.1) * X) by simp only [Matrix.mul_assoc],
        Matrix.trace_mul_comm]
      simp only [Matrix.mul_assoc]
    rw [ht]; simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  have hcyc2 (b : Fin r) :
      (ρ ^ b.1 * H * ρ ^ l * H * ρ ^ (r - 1 - b.1) * X).trace =
        ∑ i : d, ∑ k : d, (H * ρ ^ l) i k * (H * (ρ ^ (r - 1 - b.1) * X * ρ ^ b.1)) k i := by
    have ht : (ρ ^ b.1 * H * ρ ^ l * H * ρ ^ (r - 1 - b.1) * X).trace =
        (H * ρ ^ l * (H * (ρ ^ (r - 1 - b.1) * X * ρ ^ b.1))).trace := by
      rw [show ρ ^ b.1 * H * ρ ^ l * H * ρ ^ (r - 1 - b.1) * X =
          ρ ^ b.1 * (H * ρ ^ l * H * ρ ^ (r - 1 - b.1) * X) by simp only [Matrix.mul_assoc],
        Matrix.trace_mul_comm]
      simp only [Matrix.mul_assoc]
    rw [ht]; simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  simp_rw [hcyc1, hcyc2]
  simp only [Pl, Pr, Matrix.sum_apply, Finset.sum_mul, Finset.mul_sum]
  have hcomm {m : ℕ} (f : Fin m → d → d → ℂ) :
      (∑ a : Fin m, ∑ i : d, ∑ k : d, f a i k) = ∑ i : d, ∑ k : d, ∑ a : Fin m, f a i k := by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  rw [hcomm, hcomm, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_add_distrib).symm

theorem polyGrad_krylovTkPoly (H : Matrix d d ℂ) (k : ℕ) (ρ : Matrix d d ℂ) :
    polyGrad (krylovTkPoly H k) ρ =
      ((2 : ℂ) * ((2 : ℂ) ^ k)⁻¹) •
        ∑ l : Fin (k + 3), (krylovCoeff k l.1 : ℂ) •
          ∑ b : Fin (k + 2 - l.1),
            ρ ^ b.1 * H * ρ ^ l.1 * H * ρ ^ (k + 1 - l.1 - b.1) := by
  let G : Matrix d d ℂ :=
    ((2 : ℂ) * ((2 : ℂ) ^ k)⁻¹) •
      ∑ l : Fin (k + 3), (krylovCoeff k l.1 : ℂ) •
        ∑ b : Fin (k + 2 - l.1), ρ ^ b.1 * H * ρ ^ l.1 * H * ρ ^ (k + 1 - l.1 - b.1)
  refine (polyGrad_unique (P := krylovTkPoly H k) (ρ := ρ) (G := G) fun X _ ↦ ?_).symm
  have hfn :
      (fun s : ℝ ↦ evalPoly (krylovTkPoly H k) (ρ + (s : ℂ) • X)) =
        fun s : ℝ ↦ ((2 : ℂ) ^ k)⁻¹ * ∑ l ∈ (Finset.univ : Finset (Fin (k + 3))),
          (krylovCoeff k l.1 : ℂ) *
            (H * (ρ + (s : ℂ) • X) ^ l.1 * H * (ρ + (s : ℂ) • X) ^ (k + 2 - l.1)).trace :=
    funext fun s ↦ evalPoly_krylovTkPoly H k (ρ + (s : ℂ) • X)
  rw [hfn]
  have hsum :
      HasDerivAt
        (fun s : ℝ ↦ ((2 : ℂ) ^ k)⁻¹ * ∑ l ∈ (Finset.univ : Finset (Fin (k + 3))),
          (krylovCoeff k l.1 : ℂ) *
            (H * (ρ + (s : ℂ) • X) ^ l.1 * H * (ρ + (s : ℂ) • X) ^ (k + 2 - l.1)).trace)
        (((2 : ℂ) ^ k)⁻¹ * ∑ l ∈ (Finset.univ : Finset (Fin (k + 3))), (krylovCoeff k l.1 : ℂ) *
          (((∑ a : Fin l.1, ρ ^ a.1 * H * ρ ^ (k + 2 - l.1) * H * ρ ^ (l.1 - 1 - a.1) +
            ∑ b : Fin (k + 2 - l.1),
              ρ ^ b.1 * H * ρ ^ l.1 * H * ρ ^ (k + 2 - l.1 - 1 - b.1)) * X).trace)) 0 :=
    (HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin (k + 3)))) fun l _ ↦
      (hasDerivAt_trace_mul_pow_mul_pow H ρ X l.1 (k + 2 - l.1)).const_mul
        (krylovCoeff k l.1 : ℂ)).const_mul ((2 : ℂ) ^ k)⁻¹
  convert hsum using 1
  have hrev :
      (∑ l : Fin (k + 3), (krylovCoeff k l.1 : ℂ) *
          ((∑ a : Fin l.1, ρ ^ a.1 * H * ρ ^ (k + 2 - l.1) * H * ρ ^ (l.1 - 1 - a.1)) * X).trace) =
        ∑ l : Fin (k + 3), (krylovCoeff k l.1 : ℂ) *
          ((∑ b : Fin (k + 2 - l.1),
            ρ ^ b.1 * H * ρ ^ l.1 * H * ρ ^ (k + 1 - l.1 - b.1)) * X).trace := by
    refine Fintype.sum_equiv Fin.revPerm _ _ fun l ↦ ?_
    simp only [Fin.revPerm_apply, krylovCoeff_rev]
    have hl : l.rev.1 = k + 2 - l.1 := by rw [Fin.val_rev]; omega
    have hl1 : k + 2 - l.rev.1 = l.1 := by rw [hl]; omega
    congr 1; simp only [Finset.sum_mul, Matrix.trace_sum]
    refine Fintype.sum_equiv (finCongr hl1).symm _ _ fun a ↦ ?_
    have hidx : ((finCongr hl1).symm a).1 = a.1 := rfl
    have hexp : k + 1 - l.rev.1 - a.1 = l.1 - 1 - a.1 := by have := a.isLt; omega
    rw [hidx, hexp, hl]
  have hsub (l : Fin (k + 3)) : k + 2 - l.1 - 1 = k + 1 - l.1 := by omega
  simp_rw [Matrix.add_mul, Matrix.trace_add, mul_add, Finset.sum_add_distrib, hsub]
  rw [hrev, ← two_mul]
  simp only [G, Matrix.smul_mul, Finset.sum_mul, Matrix.trace_smul, Matrix.trace_sum, smul_eq_mul]
  ring

theorem polyPaddingShift_krylovTkPoly (H : Matrix d d ℂ) (k : ℕ) (ρ : Matrix d d ℂ) :
    polyPaddingShift (krylovTkPoly H k) ρ = 0 := by
  refine polyPaddingShift_eq_zero_of_homogeneous rfl (fun t ht ↦ ?_) ρ
  rw [krylovTkPoly_def] at ht; obtain ⟨l, rfl⟩ := List.mem_ofFn.mp ht; rfl

theorem firstMarginalKernel_genericSymKernel_krylovTkPoly {H : Matrix d d ℂ}
    (hH : H.IsHermitian) (k : ℕ) {ρ : Matrix d d ℂ} (hρ : ρ.IsHermitian) (htr : ρ.trace = 1) :
    firstMarginalKernel (genericSymKernel (krylovTkPoly H k)) ρ =
      ((k + 2 : ℂ)⁻¹ * ((2 : ℂ) * ((2 : ℂ) ^ k)⁻¹)) •
        ∑ l : Fin (k + 3), (krylovCoeff k l.1 : ℂ) •
          ∑ b : Fin (k + 2 - l.1), ρ ^ b.1 * H * ρ ^ l.1 * H * ρ ^ (k + 1 - l.1 - b.1) := by
  have hm := firstMarginalKernel_genericSymKernel (P := krylovTkPoly H k) (m := k + 1) rfl
    (isRealOnHermitian_krylovTkPoly hH k) hρ htr
  rw [polyGrad_krylovTkPoly, polyPaddingShift_krylovTkPoly, zero_smul, add_zero] at hm
  have hne : ((k + 1 : ℕ) + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (k + 1)
  have hcast : ((k + 1 : ℕ) + 1 : ℂ) = (k + 2 : ℂ) := by push_cast; ring
  rw [hcast] at hm
  have hsc := congrArg ((k + 2 : ℂ)⁻¹ • ·) hm
  rw [hcast] at hne
  rwa [smul_smul, inv_mul_cancel₀ hne, one_smul, smul_smul] at hsc

end ExampleTheorems

end SevenExamples

end arxiv_2609_08745

end Papers
