module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guy Blanc, Jordan Docter, Carmen Strassle,
   Li-Yang Tan, "Quantum Speedups Require Structure or Depth", arXiv:2608.19158,
   https://arxiv.org/abs/2608.19158. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_19158.ComplexityClasses
public import Papers.arxiv_2608_19158.Warmup

import CslibFrontier.Computability.Circuit.Quantum.Reversible.Circuit
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Basic
import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import CslibFrontier.Computability.Probabilistic.PPT.Composition
import CslibFrontier.Foundations.Quantum.Measurement
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Intended-Domain Non-Vacuity Witnesses and Formalization-Note Counterexamples

This module collects two families of compiling certificates under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Intended-domain non-vacuity witnesses** confirming that the main models and complexity classes
   defined in this formalization are inhabited by genuinely nontrivial objects:
   - `witness_parallelQuantumAlg_nondegenerate`: an adaptive `2`-round, `2`-parallel quantum query
     algorithm on `N = 4` oracle bits and workspace `W = Fin 2` with balanced acceptance
     (`unifProb (accSet A.acceptProb) = 1 / 2`, `unifProb (rejSet A.acceptProb) = 1 / 2`), exact
     regularity threshold (`A.IsRegular 1 ∧ ¬ A.IsRegular (1 / 2)`), and input-dependent round-2
     query weights.
   - `witness_uniformQNCOracleFamily_nondegenerate`: a constant-depth `UniformQNCOracleFamily`
     (and hence `UniformOracleCircuitFamily`) that makes a coherent oracle query and achieves
     `F.acceptProb O [] = if O [] then 1 else 0` for every oracle `O`.
   - `witness_promise_classes_nonempty`: a nontrivial promise problem (nonempty `yes` and `no`
     sets) witnessed in `PromiseBPP`, `PromiseQNC`, `PromiseBQP`, `PromiseQuasi`,
     `PromiseHeurBPP`, and their relativized counterparts for every oracle `O`.

2. **Compiling disproof and repair witnesses** for the two items documented in `README.md`
   `## Formalization Notes`:
   - `claim_induction_single_coord_counterexample`: shows that the single-coordinate expectation
     hypothesis of `claim:induction` (`firstproof.tex:217-229`) does not control the
     all-coordinates bad event `Bad^{(≤ r)}(4 γ_r) ∩ Good^{(≤ r-1)}(γ_{r-1})`, motivating the
     universal hypothesis `∀ i, 𝔼[w_i^{(r)}] ≤ γ_r` in `ParallelQuantumAlg.warmup_inductive_step`.
   - `union_bound_five_neg_n_disproof` and `union_bound_five_neg_succ_n_repaired`: show that
     `∑' n : ℕ, 2^n * 5^(-n) = 5 / 3 > 1` (not `≤ 2 / 3`, cf. `oracle-implications.tex:176`),
     whereas tightening the per-input failure bound to `5^{-(n+1)}` yields `1 / 3 < 1`.
-/

public section

open scoped BigOperators InnerProductSpace
open Finset Cslib Cslib.Quantum Cslib.Quantum.GateCode Cslib.BitString Cslib.Complexity
open Cslib.Probability Turing.MultiTapeTM

namespace Papers.arxiv_2608_19158

/-! ### Part 1: Non-Degenerate Adaptive `ParallelQuantumAlg 4 2 2 (Fin 2)` Witness -/

private def basisKet {α : Type*} [DecidableEq α] (a : α) : EuclideanSpace ℂ α :=
  WithLp.toLp 2 fun b ↦ if b = a then (1 : ℂ) else 0

private lemma basisKet_apply {α : Type*} [DecidableEq α] (a b : α) :
    (basisKet a).ofLp b = if b = a then (1 : ℂ) else 0 := rfl

private lemma norm_basisKet {α : Type*} [Fintype α] [DecidableEq α] (a : α) :
    ‖basisKet a‖ = 1 := by
  have hsq : ‖basisKet a‖ ^ 2 = 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Finset.sum_eq_single a]
    · simp [basisKet_apply]
    · intro b _ hne; simp [basisKet_apply, hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq

/-- Two-dimensional Hadamard unitary acting on `span{|a⟩, |b⟩}` and as the identity on all other
basis vectors (`a ≠ b`). -/
private noncomputable def twoStateHadamard {α : Type*} [Fintype α] [DecidableEq α]
    {a b : α} (hab : a ≠ b) : EuclideanSpace ℂ α →ₗᵢ[ℂ] EuclideanSpace ℂ α := by
  let s : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
  have hs_sq : ‖s‖ ^ 2 = (1 / 2 : ℝ) := by
    simp only [s, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg 2)), inv_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_div]
  refine
    { toLinearMap :=
        { toFun := fun ψ ↦ WithLp.toLp 2 fun c ↦
            if c = a then s * (ψ.ofLp a + ψ.ofLp b)
            else if c = b then s * (ψ.ofLp a - ψ.ofLp b)
            else ψ.ofLp c
          map_add' := fun ψ₁ ψ₂ ↦ by
            ext c
            simp only [PiLp.add_apply]
            split_ifs <;> ring
          map_smul' := fun r ψ ↦ by
            ext c
            simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
            split_ifs <;> ring }
      norm_map' := fun ψ ↦ ?_ }
  have hsq : ‖WithLp.toLp 2 (fun c : α ↦
      if c = a then s * (ψ.ofLp a + ψ.ofLp b)
      else if c = b then s * (ψ.ofLp a - ψ.ofLp b)
      else ψ.ofLp c)‖ ^ 2 = ‖ψ‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    have hsplit : ∀ f : α → ℝ,
        ∑ c : α, f c = f a + f b + ∑ c ∈ (Finset.univ.erase a).erase b, f c := fun f ↦ by
      have ha : a ∈ (Finset.univ : Finset α) := Finset.mem_univ a
      have hb : b ∈ (Finset.univ : Finset α).erase a :=
        Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
      rw [← Finset.add_sum_erase _ _ ha, ← Finset.add_sum_erase _ _ hb, add_assoc]
    rw [hsplit, hsplit]
    have hrest : ∑ c ∈ (Finset.univ.erase a).erase b,
        ‖(WithLp.toLp 2 (fun c : α ↦
          if c = a then s * (ψ.ofLp a + ψ.ofLp b)
          else if c = b then s * (ψ.ofLp a - ψ.ofLp b)
          else ψ.ofLp c)).ofLp c‖ ^ 2 =
        ∑ c ∈ (Finset.univ.erase a).erase b, ‖ψ.ofLp c‖ ^ 2 := by
      refine Finset.sum_congr rfl fun c hc ↦ ?_
      have hcb : c ≠ b := (Finset.mem_erase.mp hc).1
      have hca : c ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).1
      simp [hca, hcb]
    rw [hrest]
    simp only [↓reduceIte, hab.symm, norm_mul, mul_pow, hs_sq]
    have hpar : ‖ψ.ofLp a + ψ.ofLp b‖ ^ 2 + ‖ψ.ofLp a - ψ.ofLp b‖ ^ 2 =
        2 * (‖ψ.ofLp a‖ ^ 2 + ‖ψ.ofLp b‖ ^ 2) := by
      have h1 := parallelogram_law_with_norm (𝕜 := ℂ) (ψ.ofLp a) (ψ.ofLp b)
      linarith
    linarith
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private lemma twoStateHadamard_apply {α : Type*} [Fintype α] [DecidableEq α]
    {a b : α} (hab : a ≠ b) (ψ : EuclideanSpace ℂ α) (c : α) :
    (twoStateHadamard hab ψ).ofLp c =
      if c = a then (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (ψ.ofLp a + ψ.ofLp b)
      else if c = b then (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (ψ.ofLp a - ψ.ofLp b)
      else ψ.ofLp c := rfl

/-- Two-dimensional swap unitary exchanging basis vectors `a` and `b`. -/
private noncomputable def twoStateSwap {α : Type*} [Fintype α] [DecidableEq α] (a b : α) :
    EuclideanSpace ℂ α →ₗᵢ[ℂ] EuclideanSpace ℂ α where
  toLinearMap :=
    { toFun := fun ψ ↦ WithLp.toLp 2 fun c ↦
        if c = a then ψ.ofLp b else if c = b then ψ.ofLp a else ψ.ofLp c
      map_add' := fun _ _ ↦ by
        ext c; simp only [PiLp.add_apply]; split_ifs <;> rfl
      map_smul' := fun _ _ ↦ by
        ext c; simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
        split_ifs <;> rfl }
  norm_map' := fun ψ ↦ by
    have hsq : ‖WithLp.toLp 2 (fun c : α ↦
        if c = a then ψ.ofLp b else if c = b then ψ.ofLp a else ψ.ofLp c)‖ ^ 2 = ‖ψ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      refine Fintype.sum_equiv (Equiv.swap a b) _ _ fun c ↦ ?_
      by_cases hca : c = a
      · subst hca; simp [Equiv.swap_apply_left]
      · by_cases hcb : c = b
        · subst hcb; simp [hca, Equiv.swap_apply_right]
        · simp [hca, hcb, Equiv.swap_apply_of_ne_of_ne hca hcb]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Orthogonal projection onto a single basis vector `|a⟩`. -/
private noncomputable def basisProj {α : Type*} [DecidableEq α] (a : α) :
    EuclideanSpace ℂ α →ₗ[ℂ] EuclideanSpace ℂ α where
  toFun ψ := WithLp.toLp 2 fun c ↦ if c = a then ψ.ofLp a else 0
  map_add' _ _ := by
    ext c; simp only [PiLp.add_apply]; split_ifs <;> simp
  map_smul' _ _ := by
    ext c; simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> simp

private lemma sum_eq_add_of_support_pair {α : Type*} [Fintype α]
    {a b : α} (hab : a ≠ b) (f : α → ℝ) (hzero : ∀ c, c ≠ a → c ≠ b → f c = 0) :
    ∑ c : α, f c = f a + f b := by
  classical
  have ha : a ∈ (Finset.univ : Finset α) := Finset.mem_univ a
  have hb : b ∈ (Finset.univ : Finset α).erase a :=
    Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
  rw [← Finset.add_sum_erase _ _ ha, ← Finset.add_sum_erase _ _ hb]
  have hrest : ∑ c ∈ (Finset.univ.erase a).erase b, f c = 0 :=
    Finset.sum_eq_zero fun c hc ↦
      hzero c (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).1 (Finset.mem_erase.mp hc).1
  rw [hrest, add_zero]

private lemma basisProj_apply {α : Type*} [DecidableEq α] (a : α)
    (ψ : EuclideanSpace ℂ α) (c : α) :
    (basisProj a ψ).ofLp c = if c = a then ψ.ofLp a else 0 := rfl

private lemma basisProj_contractive {α : Type*} [Fintype α] [DecidableEq α] (a : α)
    (ψ : EuclideanSpace ℂ α) : ‖basisProj a ψ‖ ≤ ‖ψ‖ := by
  have hsq : ‖basisProj a ψ‖ ^ 2 ≤ ‖ψ‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_le_sum fun c _ ↦ ?_
    rw [basisProj_apply]
    split_ifs with h
    · subst h; exact le_rfl
    · simp
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- **Intended-domain witness for `ParallelQuantumAlg`**: there exists an adaptive `2`-round,
`2`-parallel quantum query algorithm on `N = 4` oracle bits and nontrivial workspace `W = Fin 2`
that computes `x 0` with zero error (`Pr[Acc] = Pr[Rej] = 1 / 2`), is `1`-regular but not
`(1 / 2)`-regular, and exhibits input-dependent round-2 query weights. -/
theorem witness_parallelQuantumAlg_nondegenerate :
    ∃ A : ParallelQuantumAlg 4 2 2 (Fin 2),
      (∀ x : Fin 4 → Bool, A.acceptProb x = if x 0 then 1 else 0) ∧
      unifProb (accSet A.acceptProb) = 1 / 2 ∧
      unifProb (rejSet A.acceptProb) = 1 / 2 ∧
      A.IsRegular 1 ∧ ¬ A.IsRegular (1 / 2) ∧
      ∃ x y : Fin 4 → Bool,
        A.roundIndexWeight x ⟨1, by omega⟩ 0 ≠ A.roundIndexWeight y ⟨1, by omega⟩ 0 := by
  let qA : QueryTuple 4 2 := fun j ↦ if j.val = 0 then (some 0, true) else (some 2, false)
  let qB : QueryTuple 4 2 := fun j ↦ if j.val = 0 then (some 1, false) else (some 3, false)
  let pA : QueryTuple 4 2 × Fin 2 := (qA, 0)
  let pB : QueryTuple 4 2 × Fin 2 := (qB, 1)
  have hpAB : pA ≠ pB := by intro h; have := congrArg Prod.snd h; simp [pA, pB] at this
  let s : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
  have hs_sq : ‖s‖ ^ 2 = (1 / 2 : ℝ) := by
    simp only [s, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg 2)), inv_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_div]
  have hs2 : s * s = (2 : ℂ)⁻¹ := by
    have hr : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (2 : ℝ)⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
    calc s * s = (((Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
          simp [s, Complex.ofReal_mul]
      _ = (((2 : ℝ)⁻¹ : ℝ) : ℂ) := congrArg Complex.ofReal hr
      _ = (2 : ℂ)⁻¹ := by simp
  let ψ0 : ParallelState 4 2 (Fin 2) := s • basisKet pA + s • basisKet pB
  have hψ0_apply : ∀ p, ψ0.ofLp p = (if p = pA then s else 0) + (if p = pB then s else 0) :=
    fun p ↦ by simp [ψ0, basisKet_apply]
  have hψ0_norm : ‖ψ0‖ = 1 := by
    have hsq : ‖ψ0‖ ^ 2 = 1 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, sum_eq_add_of_support_pair hpAB _ fun p h1 h2 ↦ by
        simp [hψ0_apply, h1, h2]]
      simp [hψ0_apply, hpAB, hpAB.symm, hs_sq]; norm_num
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq
  let A : ParallelQuantumAlg 4 2 2 (Fin 2) :=
    { unitary := fun r ↦ if r.val = 0 then LinearIsometry.id else twoStateHadamard hpAB
      initState := ψ0
      norm_initState := hψ0_norm
      measOp := basisProj pB
      measOp_contractive := basisProj_contractive pB }
  have hphA : ∀ x : Fin 4 → Bool, parallelPhase x qA = if x 0 then -1 else 1 := fun x ↦ by
    rw [parallelPhase_eq_prod, Fin.prod_univ_two]
    simp [qA]
  have hphB : ∀ x : Fin 4 → Bool, parallelPhase x qB = 1 := fun x ↦ by
    rw [parallelPhase_eq_prod, Fin.prod_univ_two]
    simp [qB]
  have hpre0 : ∀ x : Fin 4 → Bool, A.preQueryState x 0 = ψ0 := fun x ↦ by
    change A.preQueryState x ⟨0, by omega⟩ = ψ0
    rw [ParallelQuantumAlg.preQueryState_eq, ParallelQuantumAlg.stateAfterRounds_zero]
    simp [A]
  have hpre1 : ∀ x : Fin 4 → Bool,
      A.preQueryState x 1 =
        if x 0 then -(basisKet pB) else basisKet pA := fun x ↦ by
    change A.preQueryState x ⟨1, by omega⟩ = _
    rw [ParallelQuantumAlg.preQueryState_eq, ParallelQuantumAlg.stateAfterRounds_succ,
      ParallelQuantumAlg.stateAfterRounds_zero]
    have h0 : A.unitary ⟨0, by omega⟩ = LinearIsometry.id := by simp [A]
    have h1 : A.unitary ⟨1, by omega⟩ = twoStateHadamard hpAB := by simp [A]
    have hinit : A.initState = ψ0 := rfl
    rw [h0, h1, hinit, LinearIsometry.id_apply]
    ext p
    rw [twoStateHadamard_apply]
    simp only [parallelPhaseOracle_apply, hψ0_apply]
    have hA_val : parallelPhase x pA.1 = if x 0 then -1 else 1 := hphA x
    have hB_val : parallelPhase x pB.1 = 1 := hphB x
    by_cases hx : x 0 = true
    · simp only [hx, ↓reduceIte, PiLp.neg_apply, basisKet_apply, hA_val, hB_val,
        hpAB, hpAB.symm, add_zero, zero_add]
      by_cases hpa : p = pA
      · subst hpa
        simp only [↓reduceIte, hpAB]
        ring
      · by_cases hpb : p = pB
        · subst hpb
          simp only [hpa, ↓reduceIte]
          change s * (-1 * s - 1 * s) = -1
          calc s * (-1 * s - 1 * s) = -2 * (s * s) := by ring
            _ = -2 * (2 : ℂ)⁻¹ := by rw [hs2]
            _ = -1 := by norm_num
        · simp [hpa, hpb]
    · have hxf : x 0 = false := Bool.eq_false_iff.mpr hx
      simp only [hxf, Bool.false_eq_true, ↓reduceIte, basisKet_apply, hA_val, hB_val,
        hpAB, hpAB.symm, add_zero, zero_add]
      by_cases hpa : p = pA
      · subst hpa
        simp only [↓reduceIte]
        change s * (1 * s + 1 * s) = 1
        calc s * (1 * s + 1 * s) = 2 * (s * s) := by ring
          _ = 2 * (2 : ℂ)⁻¹ := by rw [hs2]
          _ = 1 := by norm_num
      · by_cases hpb : p = pB
        · subst hpb
          simp only [hpa, ↓reduceIte]
          ring
        · simp [hpa, hpb]
  have hacc : ∀ x : Fin 4 → Bool, A.acceptProb x = if x 0 then 1 else 0 := fun x ↦ by
    rw [ParallelQuantumAlg.acceptProb_eq, ParallelQuantumAlg.finalState_eq,
      ParallelQuantumAlg.stateAfterRounds_succ]
    have hmeas : A.measOp = basisProj pB := rfl
    have hst : A.unitary ⟨1, by omega⟩ (A.stateAfterRounds x 1 (by omega)) =
        A.preQueryState x 1 := (A.preQueryState_eq x 1).symm
    rw [hmeas, hst, hpre1 x]
    cases hx : x 0
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hzero : basisProj pB (parallelPhaseOracle x (basisKet pA)) = 0 := by
        ext p; rw [basisProj_apply]
        split_ifs with hp
        · subst hp; simp [parallelPhaseOracle_apply, basisKet_apply, hpAB.symm]
        · rfl
      rw [hzero, norm_zero, zero_pow two_ne_zero]
    · simp only [↓reduceIte]
      have hone : basisProj pB (parallelPhaseOracle x (-(basisKet pB))) = -(basisKet pB) := by
        ext p; rw [basisProj_apply]
        split_ifs with hp
        · subst hp
          rw [parallelPhaseOracle_apply, show pB.1 = qB from rfl, hphB]
          simp [basisKet_apply]
        · simp [basisKet_apply, hp]
      rw [hone, norm_neg, norm_basisKet, one_pow]
  have hcard_half : (Finset.univ.filter fun x : Fin 4 → Bool ↦ x 0 = true).card = 8 ∧
      (Finset.univ.filter fun x : Fin 4 → Bool ↦ x 0 = false).card = 8 := by decide
  have hacc_set : accSet A.acceptProb = Finset.univ.filter fun x : Fin 4 → Bool ↦ x 0 = true := by
    ext x; simp only [mem_accSet, hacc x, Finset.mem_filter, Finset.mem_univ, true_and]
    cases x 0 <;> norm_num
  have hrej_set : rejSet A.acceptProb = Finset.univ.filter fun x : Fin 4 → Bool ↦ x 0 = false := by
    ext x; simp only [mem_rejSet, hacc x, Finset.mem_filter, Finset.mem_univ, true_and]
    cases x 0 <;> norm_num
  have hprob_acc : unifProb (accSet A.acceptProb) = 1 / 2 := by
    rw [hacc_set, unifProb_eq_card_div, hcard_half.1]; norm_num
  have hprob_rej : unifProb (rejSet A.acceptProb) = 1 / 2 := by
    rw [hrej_set, unifProb_eq_card_div, hcard_half.2]; norm_num
  have hqA_mem : ∀ i : Fin 4, i ∈ queriedSet qA ↔ i = 0 ∨ i = 2 := fun i ↦ by
    rw [mem_queriedSet, Fin.exists_fin_two]; fin_cases i <;> simp [qA]
  have hqB_mem : ∀ i : Fin 4, i ∈ queriedSet qB ↔ i = 1 ∨ i = 3 := fun i ↦ by
    rw [mem_queriedSet, Fin.exists_fin_two]; fin_cases i <;> simp [qB]
  have hw0 : ∀ (x : Fin 4 → Bool) (i : Fin 4),
      A.roundIndexWeight x 0 i = 1 / 2 := fun x i ↦ by
    rw [ParallelQuantumAlg.roundIndexWeight_eq_sum, hpre0 x,
      sum_eq_add_of_support_pair hpAB _ fun p h1 h2 ↦ by simp [hψ0_apply, h1, h2]]
    fin_cases i <;>
      simp [pA, pB, hψ0_apply, hpAB, hpAB.symm, hqA_mem, hqB_mem, hs_sq]
  have hw1 : ∀ (x : Fin 4 → Bool) (i : Fin 4),
      A.roundIndexWeight x 1 i =
        if x 0 then (if i = 1 ∨ i = 3 then 1 else 0)
        else (if i = 0 ∨ i = 2 then 1 else 0) := fun x i ↦ by
    rw [ParallelQuantumAlg.roundIndexWeight_eq_sum, hpre1 x]
    cases hx : x 0
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [Finset.sum_eq_single pA]
      · simp [pA, basisKet_apply, hqA_mem]
      · intro p _ hne; simp [basisKet_apply, hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [↓reduceIte]
      rw [Finset.sum_eq_single pB]
      · simp [pB, basisKet_apply, hqB_mem]
      · intro p _ hne; simp [basisKet_apply, hne]
      · intro h; exact absurd (Finset.mem_univ _) h
  have htot_exp : ∀ i : Fin 4, 𝔼 x : Fin 4 → Bool, A.totalIndexWeight x i = 1 := fun i ↦ by
    have hpt : ∀ x : Fin 4 → Bool,
        A.totalIndexWeight x i =
          (1 / 2 : ℝ) + if x 0 then (if i = 1 ∨ i = 3 then 1 else 0)
            else (if i = 0 ∨ i = 2 then 1 else 0) := fun x ↦ by
      rw [ParallelQuantumAlg.totalIndexWeight_eq_sum, Fin.sum_univ_two, hw0, hw1]
    simp_rw [hpt]
    rw [Finset.expect_add_distrib, Finset.expect_const Finset.univ_nonempty]
    have hsplit : (𝔼 x : Fin 4 → Bool,
        if x 0 then (if i = 1 ∨ i = 3 then (1 : ℝ) else 0)
        else (if i = 0 ∨ i = 2 then 1 else 0)) = 1 / 2 := by
      rw [Finset.expect_eq_sum_div_card]
      have hcard_not : (Finset.univ.filter fun x : Fin 4 → Bool ↦ ¬ x 0 = true).card = 8 := by
        decide
      fin_cases i
      · have hs : (∑ x : Fin 4 → Bool, if x 0 = true then (0 : ℝ) else 1) = 8 := by
          rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul,
            mul_one, hcard_not]; norm_num
        simpa using (by rw [hs]; norm_num :
          (∑ x : Fin 4 → Bool, if x 0 = true then (0 : ℝ) else 1) /
            ((Finset.univ : Finset (Fin 4 → Bool)).card : ℝ) = 1 / 2)
      · have hs : (∑ x : Fin 4 → Bool, if x 0 = true then (1 : ℝ) else 0) = 8 := by
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
            mul_one, hcard_half.1]; norm_num
        simpa using (by rw [hs]; norm_num :
          (∑ x : Fin 4 → Bool, if x 0 = true then (1 : ℝ) else 0) /
            ((Finset.univ : Finset (Fin 4 → Bool)).card : ℝ) = 1 / 2)
      · have hs : (∑ x : Fin 4 → Bool, if x 0 = true then (0 : ℝ) else 1) = 8 := by
          rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul,
            mul_one, hcard_not]; norm_num
        simpa using (by rw [hs]; norm_num :
          (∑ x : Fin 4 → Bool, if x 0 = true then (0 : ℝ) else 1) /
            ((Finset.univ : Finset (Fin 4 → Bool)).card : ℝ) = 1 / 2)
      · have hs : (∑ x : Fin 4 → Bool, if x 0 = true then (1 : ℝ) else 0) = 8 := by
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
            mul_one, hcard_half.1]; norm_num
        simpa using (by rw [hs]; norm_num :
          (∑ x : Fin 4 → Bool, if x 0 = true then (1 : ℝ) else 0) /
            ((Finset.univ : Finset (Fin 4 → Bool)).card : ℝ) = 1 / 2)
    rw [hsplit]; norm_num
  refine ⟨A, hacc, hprob_acc, hprob_rej,
    (ParallelQuantumAlg.isRegular_iff A).mpr fun i ↦ (htot_exp i).le, ?_,
    fun _ ↦ false, fun _ ↦ true, ?_⟩
  · intro hhalf; have := hhalf.le 0; linarith [htot_exp 0]
  · change A.roundIndexWeight (fun _ ↦ false) 1 0 ≠ A.roundIndexWeight (fun _ ↦ true) 1 0
    rw [hw1, hw1]; norm_num

/-! ### Part 2: Non-Degenerate Oracle-Dependent `UniformQNCOracleFamily` Witness -/

/-- A 4-layer `QNC^O` oracle circuit on `n + 2` qubits that sets wire `1` to `|1⟩`, applies `H` on
wire `0`, queries `O([])` onto phase qubit `0`, and applies `H` on wire `0`. -/
private def emptyQueryCircuit (n : ℕ) : LayeredOracleCircuit where
  width := n + 2
  queryWidth := 0
  layers :=
    [OracleLayer.gates [(false, 1, [])],
     OracleLayer.gates [(true, 0, [])],
     OracleLayer.query [([1], 0)],
     OracleLayer.gates [(true, 0, [])]]

/-- **Intended-domain witness for `UniformQNCOracleFamily` (and `UniformOracleCircuitFamily`)**:
there exists a polynomial-time uniform polylog-depth quantum oracle circuit family `F` with
constant depth `4`, `1` query round, and `1` query slot whose acceptance probability on `[]`
equals `if O [] then 1 else 0` for every oracle `O`. -/
theorem witness_uniformQNCOracleFamily_nondegenerate :
    ∃ F : UniformQNCOracleFamily,
      (∀ n, (F.circuit n).depth = 4 ∧ (F.circuit n).queryRounds = 1 ∧
        (F.circuit n).maxParallelSlots = 1) ∧
      (∀ O : Oracle, F.acceptProb O [] = if O [] then 1 else 0) := by
  let F : UniformQNCOracleFamily :=
    { circuit := emptyQueryCircuit
      computableInPolyTime_circuit := by
        have hw : ComputableInPolyTime (fun n : ℕ ↦ n + 2) encUnary encUnary :=
          ComputableInPolyTime.unary_add' ComputableInPolyTime.id' (ComputableInPolyTime.const 2)
        have hqw : ComputableInPolyTime (fun _ : ℕ ↦ (0 : ℕ)) encUnary encUnary :=
          ComputableInPolyTime.const 0
        have hls : ComputableInPolyTime
            (fun _ : ℕ ↦ (emptyQueryCircuit 0).layers) encUnary (encList encOracleLayer) :=
          ComputableInPolyTime.const (emptyQueryCircuit 0).layers
        exact (hw.prod (hqw.prod hls)).of_enc_eq fun _ ↦ rfl
      wellFormed := fun n ↦ by
        rw [LayeredOracleCircuit.wellFormed_iff]
        dsimp only [emptyQueryCircuit]
        refine ⟨by omega, by omega, ?_⟩
        intro L hL
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hL
        rcases hL with rfl | rfl | rfl | rfl
        · rw [OracleLayer.wellFormed_gates_iff, wellFormedGateLayer_iff]
          refine ⟨fun g hg ↦ ?_, by simp [gateCodeWires_eq]⟩
          simp only [List.mem_singleton] at hg; subst hg
          refine ⟨by simp, by simp, fun w hw ↦ ?_⟩
          simp only [List.mem_singleton] at hw; subst hw; omega
        · rw [OracleLayer.wellFormed_gates_iff, wellFormedGateLayer_iff]
          refine ⟨fun g hg ↦ ?_, by simp [gateCodeWires_eq]⟩
          simp only [List.mem_singleton] at hg; subst hg
          exact ⟨by omega, rfl⟩
        · rw [OracleLayer.wellFormed_query_iff]
          refine ⟨by simp, by simp, fun s hs q hq ↦ ?_⟩
          simp only [List.mem_singleton] at hs; subst hs
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl <;> omega
        · rw [OracleLayer.wellFormed_gates_iff, wellFormedGateLayer_iff]
          refine ⟨fun g hg ↦ ?_, by simp [gateCodeWires_eq]⟩
          simp only [List.mem_singleton] at hg; subst hg
          exact ⟨by omega, rfl⟩
      polylog_depth := ⟨4, 0, fun n ↦ by
        rw [pow_zero, mul_one, LayeredOracleCircuit.depth_eq]
        rfl⟩ }
  refine ⟨F, fun n ↦ ⟨by rw [LayeredOracleCircuit.depth_eq]; rfl,
      by rw [LayeredOracleCircuit.queryRounds_eq]; simp [F, emptyQueryCircuit],
      by rw [LayeredOracleCircuit.maxParallelSlots_eq]; rfl⟩, fun O ↦ ?_⟩
  rw [UniformOracleCircuitFamily.acceptProb_eq, LayeredOracleCircuit.acceptProb_eq]
  change measureProb (LayeredOracleCircuit.runLayers 2 O (emptyQueryCircuit 0).layers
    (ket (inputState 2 []))) (accepting 2) = if O [] then 1 else 0
  let Y0 : Fin 2 → Bool := inputState 2 []
  have hY0 : ∀ i : Fin 2, Y0 i = false := fun i ↦ by
    dsimp only [Y0, inputState]; simp
  let Y1 : Fin 2 → Bool := fun i ↦ decide (i.val = 1)
  have hstep1 : (OracleLayer.gates [(false, 1, [])]).eval 2 O (ket Y0) = ket Y1 := by
    rw [OracleLayer.eval_gates]
    have hcl : GateCode.IsClassical 2 [(false, 1, [])] := fun g hg ↦ by
      simp only [List.mem_singleton] at hg; subst hg
      exact ⟨rfl, by simp, by simp, fun w hw ↦ by rcases List.mem_singleton.mp hw with rfl; omega⟩
    rw [Cslib.Quantum.Circuit.eval_ofCodes_ket hcl Y0]
    congr 1; funext i
    have hri : GateCode.classicalRun [(false, 1, [])] Y0 i =
        GateCode.classicalStep (false, 1, []) Y0 i := rfl
    rw [hri]
    fin_cases i
    · have := GateCode.readBit_classicalStep (false, 1, []) Y0 0
      simpa [readBit_of_lt, hY0, Y1] using this
    · have := GateCode.readBit_classicalStep (false, 1, []) Y0 1
      simpa [readBit_of_lt, hY0, Y1] using this
  obtain ⟨gH, hgH⟩ : ∃ gH, toPlacedGate? 2 (true, 0, []) = some gH :=
    Option.isSome_iff_exists.mp (isSome_toPlacedGate?_iff.mpr ⟨by omega, rfl⟩)
  have hofH : Quantum.Circuit.ofCodes 2 [(true, 0, [])] = [gH] := by
    simp [Quantum.Circuit.ofCodes, hgH]
  set s : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
  have hs2 : s ^ 2 = (2 : ℂ)⁻¹ := by
    have hr : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (2 : ℝ)⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
    calc s ^ 2 = (((Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
          rw [sq]; simp [s, Complex.ofReal_mul]
      _ = (((2 : ℝ)⁻¹ : ℝ) : ℂ) := congrArg Complex.ofReal hr
      _ = (2 : ℂ)⁻¹ := by simp
  have hY1_upd : Function.update Y1 0 false = Y1 := by
    funext i; fin_cases i <;> simp [Y1]
  have hH_ket (c : Bool) :
      Quantum.Circuit.eval (Quantum.Circuit.ofCodes 2 [(true, 0, [])])
          (ket (Function.update Y1 0 c)) =
        s • ket (Function.update Y1 0 false) +
          ((if c then (-1 : ℂ) else 1) * s) • ket (Function.update Y1 0 true) := by
    rw [hofH, Quantum.Circuit.eval_cons, Quantum.Circuit.eval_nil,
      eval_toPlacedGate_hadamard_ket hgH (by omega), Fintype.sum_bool]
    simp only [Fin.mk_zero, Function.update_self, Function.update_idem, Bool.and_true,
      Bool.and_false, Bool.false_eq_true, ↓reduceIte, one_mul, add_comm]
    rfl
  have hphase (c : Bool) :
      OracleLayer.slotsPhaseIsometry 2 O [([1], 0)] (ket (Function.update Y1 0 c)) =
        (if c && O [] then (-1 : ℂ) else 1) • ket (Function.update Y1 0 c) := by
    ext z
    rw [OracleLayer.slotsPhaseIsometry_apply]
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, ket_apply]
    by_cases hz : z = Function.update Y1 0 c
    · subst hz
      simp only [↓reduceIte, mul_one]
      rw [OracleLayer.slotsPhase_eq, List.map_singleton, List.prod_singleton,
        OracleLayer.slotPhase_eq]
      have h1 : readBit (Function.update Y1 0 c) 1 = true := by
        rw [readBit_of_lt _ (by omega), Function.update_of_ne (by decide)]; simp [Y1]
      have h0 : readBit (Function.update Y1 0 c) 0 = c := by
        rw [readBit_of_lt _ (by omega)]; exact Function.update_self 0 c Y1
      have hdec1 : decodeQueryNat 1 = some [] := by
        have := decodeQueryNat_encodeQueryNat []
        rwa [encodeQueryNat_eq_add_pow] at this
      simp only [List.map_cons, List.map_nil, h1, h0, lsbValue, Bool.toNat_true, mul_zero,
        add_zero, hdec1]
    · simp [hz]
  have hfinal : LayeredOracleCircuit.runLayers 2 O (emptyQueryCircuit 0).layers (ket Y0) =
      ket (Function.update Y1 0 (O [])) := by
    dsimp only [emptyQueryCircuit]
    rw [LayeredOracleCircuit.runLayers_cons, hstep1,
      LayeredOracleCircuit.runLayers_cons, LayeredOracleCircuit.runLayers_cons,
      LayeredOracleCircuit.runLayers_cons, LayeredOracleCircuit.runLayers_nil]
    simp only [OracleLayer.eval_gates, OracleLayer.eval_query]
    rw [← hY1_upd, hH_ket false]
    simp only [Bool.false_eq_true, ↓reduceIte, one_mul, map_add, map_smul, hphase,
      Bool.false_and, Bool.true_and, one_smul, hH_ket false, hH_ket true, Function.update_idem]
    cases hO : O [] <;> simp only [Bool.false_eq_true, ↓reduceIte, one_smul, one_mul, smul_add,
      smul_smul, neg_mul, neg_smul]
    · ext z
      simp only [WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_neg, Pi.add_apply, Pi.smul_apply,
        Pi.neg_apply, smul_eq_mul]
      ring_nf; rw [hs2]; ring
    · ext z
      simp only [WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_neg, Pi.add_apply, Pi.smul_apply,
        Pi.neg_apply, smul_eq_mul]
      ring_nf; rw [hs2]; ring
  rw [hfinal, measureProb_ket]
  have hmem : (Function.update Y1 0 (O []) ∈ accepting 2) ↔ O [] = true := by
    rw [Cslib.Quantum.mem_accepting (by omega)]
    exact by simp
  simp only [hmem]

/-! ### Part 3: Nontrivial Promise Problem Witness Across All Complexity Classes -/

/-- Concrete nontrivial promise problem deciding the leading bit of a nonempty binary string. -/
private def firstBitPromise : PromiseProblem (List Bool) where
  yes := {x | x.head? = some true}
  no := {x | x.head? = some false}
  disjoint := Set.disjoint_left.mpr fun x h1 h2 ↦ by
    change x.head? = some true at h1
    change x.head? = some false at h2
    rw [h1] at h2; simp at h2

private lemma oracleAcceptProb_sample_eq (M : List Bool → ProbComp Bool) (O : Oracle)
    (x : List Bool) :
    oracleAcceptProb (fun w ↦ ProbOracleComp.sample (M w)) O x = Pr[M x] := by
  rw [oracleAcceptProb_eq, ProbOracleComp.runWith_sample, PMF.map_comp]
  have hfn : (Prod.fst ∘ fun b : Bool ↦ (b, ())) = id := rfl
  rw [hfn, PMF.map_id]

/-- **Intended-domain witness for complexity classes**: `firstBitPromise` has both nonempty `yes`
and nonempty `no` sets and belongs to `PromiseBPP`, `PromiseQNC`, `PromiseBQP`, `PromiseQuasi`,
`PromiseHeurBPP`, and their relativized counterparts for every oracle `O`. -/
theorem witness_promise_classes_nonempty :
    ∃ L : PromiseProblem (List Bool),
      L.yes.Nonempty ∧ L.no.Nonempty ∧
      L ∈ PromiseBPP ∧ L ∈ PromiseQNC ∧ L ∈ PromiseBQP ∧
      L ∈ PromiseQuasi ∧ L ∈ PromiseHeurBPP ∧
      ∀ O : Oracle,
        L ∈ PromiseBPPOracle O ∧ L ∈ PromiseQNCOracle O ∧ L ∈ PromiseBQPOracle O ∧
        L ∈ PromiseQuasiOracle O ∧ L ∈ PromiseHeurBPPOracle O := by
  classical
  have hpt_head : ComputableInPolyTime (fun x : List Bool ↦ x.getD 0 false) encBits encBool :=
    ComputableInPolyTime.bitsGetDWithInput ComputableInPolyTime.id'
      (ComputableInPolyTime.const 0) false
  let M : List Bool → ProbComp Bool := fun x ↦ pure (x.getD 0 false)
  have hM_ppt : IsPPTOn encBits encBool M := hpt_head.isPPTOn
  have hM_yes : ∀ x ∈ firstBitPromise.yes, (2 / 3 : ℝ) ≤ Pr[M x] := fun x hx ↦ by
    cases x with
    | nil => simp [firstBitPromise] at hx
    | cons b xs =>
      have hb : b = true := by simpa [firstBitPromise] using hx
      subst hb; simp [M]; norm_num
  have hM_no : ∀ x ∈ firstBitPromise.no, Pr[M x] ≤ (1 / 3 : ℝ) := fun x hx ↦ by
    cases x with
    | nil => simp [firstBitPromise] at hx
    | cons b xs =>
      have hb : b = false := by simpa [firstBitPromise] using hx
      subst hb; simp [M]
  have hBPP : firstBitPromise ∈ PromiseBPP := by
    rw [mem_PromiseBPP_iff_exists_isPPTOn]
    exact ⟨M, hM_ppt, hM_yes, fun x hx ↦ by
      rw [ProbComp.probability_not]; linarith [hM_no x hx]⟩
  have hBQP : firstBitPromise ∈ PromiseBQP := PromiseBPP_subset_PromiseBQP hBPP
  have hQNC : firstBitPromise ∈ PromiseQNC := by
    let F : UniformQNCFamily :=
      { circuit := fun n ↦ { width := n + 1, layers := [] }
        computableInPolyTime_circuit := by
          have hw : ComputableInPolyTime (fun n : ℕ ↦ n + 1) encUnary encUnary :=
            ComputableInPolyTime.unary_add' ComputableInPolyTime.id' (ComputableInPolyTime.const 1)
          have hls : ComputableInPolyTime (fun _ : ℕ ↦ ([] : List (List GateCode))) encUnary
              (encList (encList encGateCode)) := ComputableInPolyTime.const []
          exact (hw.prod hls).of_enc_eq fun _ ↦ rfl
        wellFormed := fun n ↦ by
          rw [LayeredCircuit.wellFormed_iff]; dsimp only; exact ⟨by omega, by omega, by simp⟩
        polylog_depth := ⟨0, 0, fun _ ↦ by rw [LayeredCircuit.depth_eq]; simp⟩ }
    refine mem_PromiseQNC_iff.mpr ⟨F, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · cases x with
      | nil => simp [firstBitPromise] at hx
      | cons b xs =>
        have hb : b = true := by simpa [firstBitPromise] using hx
        subst hb
        rw [UniformQNCFamily.acceptProb_eq, LayeredCircuit.acceptProb_eq]
        simp only [F, List.flatten_nil, Cslib.Quantum.acceptProb, Circuit.ofCodes_nil,
          Circuit.run, Circuit.eval_nil, measureProb_ket]
        have hmem : inputState (xs.length + 1 + 1) (true :: xs) ∈
            accepting (xs.length + 1 + 1) := by
          rw [Cslib.Quantum.mem_accepting (by omega)]
          simp [inputState]
        simp [hmem]; norm_num
    · cases x with
      | nil => simp [firstBitPromise] at hx
      | cons b xs =>
        have hb : b = false := by simpa [firstBitPromise] using hx
        subst hb
        rw [UniformQNCFamily.acceptProb_eq, LayeredCircuit.acceptProb_eq]
        simp only [F, List.flatten_nil, Cslib.Quantum.acceptProb, Circuit.ofCodes_nil,
          Circuit.run, Circuit.eval_nil, measureProb_ket]
        have hmem : inputState (xs.length + 1 + 1) (false :: xs) ∉
            accepting (xs.length + 1 + 1) := by
          rw [Cslib.Quantum.mem_accepting (by omega)]
          simp [inputState]
        simp [hmem]
  let pairDec := Decoder.pair Decoder.bits Decoder.unary
  let Mq : List Bool → ProbComp Bool := fun w ↦ M (pairDec.decode w).1
  have hMq_ppt : IsPPTOn encBits encBool Mq :=
    hM_ppt.preprocess pairDec.computableInPolyTime.fst'
  have hMq_pad : ∀ x : List Bool, Mq (padQuasi 0 x) = M x := fun x ↦ by
    dsimp only [Mq]; rw [padQuasi_eq, pairDec.decode_enc]
  have hQuasi : firstBitPromise ∈ PromiseQuasi := by
    refine mem_PromiseQuasi_iff.mpr ⟨0, Mq, hMq_ppt, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · rw [hMq_pad]; exact hM_yes x hx
    · rw [hMq_pad]; exact hM_no x hx
  have hHeur : firstBitPromise ∈ PromiseHeurBPP := by
    refine mem_PromiseHeurBPP_iff.mpr fun c ↦ ⟨M, hM_ppt, fun n _ ↦ ?_⟩
    rw [incorrectFraction_eq]
    have hzero : ∀ x : Fin n → Bool, ¬ IsIncorrectAt firstBitPromise (List.ofFn x)
        (Pr[M (List.ofFn x)]) := fun x hinc ↦ by
      rw [isIncorrectAt_iff] at hinc
      rcases hinc with ⟨hy, hlt⟩ | ⟨hn, hgt⟩
      · linarith [hM_yes _ hy]
      · linarith [hM_no _ hn]
    rw [unifProbPred_eq_expect]
    simp [hzero]
  refine ⟨firstBitPromise, ⟨[true], rfl⟩, ⟨[false], rfl⟩, hBPP, hQNC, hBQP, hQuasi, hHeur,
    fun O ↦ ?_⟩
  have hBPP_O : firstBitPromise ∈ PromiseBPPOracle O := by
    refine mem_PromiseBPPOracle_iff.mpr ⟨fun x ↦ ProbOracleComp.sample (M x), hM_ppt.isOraclePPTOn,
      fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · rw [oracleAcceptProb_sample_eq]; exact hM_yes x hx
    · rw [oracleAcceptProb_sample_eq]; exact hM_no x hx
  have hQNC_O : firstBitPromise ∈ PromiseQNCOracle O :=
    PromiseQNC_subset_PromiseQNCOracle O hQNC
  have hBQP_O : firstBitPromise ∈ PromiseBQPOracle O :=
    PromiseBQP_subset_PromiseBQPOracle O hBQP
  have hQuasi_O : firstBitPromise ∈ PromiseQuasiOracle O := by
    refine mem_PromiseQuasiOracle_iff.mpr ⟨0, fun w ↦ ProbOracleComp.sample (Mq w),
      hMq_ppt.isOraclePPTOn, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · rw [oracleAcceptProb_sample_eq, hMq_pad]; exact hM_yes x hx
    · rw [oracleAcceptProb_sample_eq, hMq_pad]; exact hM_no x hx
  have hHeur_O : firstBitPromise ∈ PromiseHeurBPPOracle O := by
    refine mem_PromiseHeurBPPOracle_iff.mpr fun c ↦
      ⟨fun x ↦ ProbOracleComp.sample (M x), hM_ppt.isOraclePPTOn, fun n _ ↦ ?_⟩
    rw [incorrectFraction_eq, unifProbPred_eq_expect]
    have hzero : ∀ x : Fin n → Bool, ¬ IsIncorrectAt firstBitPromise (List.ofFn x)
        (oracleAcceptProb (fun x ↦ ProbOracleComp.sample (M x)) O (List.ofFn x)) := fun x hinc ↦ by
      rw [isIncorrectAt_iff, oracleAcceptProb_sample_eq] at hinc
      rcases hinc with ⟨hy, hlt⟩ | ⟨hn, hgt⟩
      · linarith [hM_yes _ hy]
      · linarith [hM_no _ hn]
    simp [hzero]
  exact ⟨hBPP_O, hQNC_O, hBQP_O, hQuasi_O, hHeur_O⟩

/-! ### Part 4: Formalization-Note Counterexamples and Repairs -/

/-- **Counterexample for single-coordinate `claim:induction` (`firstproof.tex:217-229`)**:
there exists a `2`-round, `1`-parallel quantum algorithm `A` on `N = 2` oracle bits (`W = Unit`)
and parameters `γ_prev = 1 / 16`, `γ_r = 1 / 8`, `δ = 1 / 2` such that for the single fixed
coordinate `i = 0`, `𝔼_x[w_0^{(1)}(x)] = 0 ≤ γ_r`, yet every input is `goodUpTo 1 γ_prev` and
`badUpTo 2 (4 * γ_r)`, so
`Pr[Bad^{(≤ 2)}(4 γ_r) ∩ Good^{(≤ 1)}(γ_prev)] = 1 > δ`.
This motivates quantifying `∀ i, 𝔼_x[w_i^{(r)}(x)] ≤ γ_r` in
`ParallelQuantumAlg.warmup_inductive_step`. -/
theorem claim_induction_single_coord_counterexample :
    ∃ A : ParallelQuantumAlg 2 1 2 Unit,
      (𝔼 x : Fin 2 → Bool, A.roundIndexWeight x ⟨1, by omega⟩ 0) ≤ (1 / 8 : ℝ) ∧
      (1 / 2 : ℝ) < unifProbPred (fun x : Fin 2 → Bool ↦
        A.badUpTo 2 (4 * (1 / 8 : ℝ)) x ∧ A.goodUpTo 1 (1 / 16 : ℝ) x) := by
  classical
  let pNone : QueryTuple 2 1 × Unit := (fun _ ↦ (none, false), ())
  let pOne : QueryTuple 2 1 × Unit := (fun _ ↦ (some 1, false), ())
  have hpne : pNone ≠ pOne := by
    intro h
    have := congrFun (congrArg Prod.fst h) 0
    simp [pNone, pOne] at this
  let A : ParallelQuantumAlg 2 1 2 Unit :=
    { unitary := fun r ↦ if r.val = 0 then LinearIsometry.id else twoStateSwap pNone pOne
      initState := basisKet pNone
      norm_initState := norm_basisKet pNone
      measOp := LinearMap.id
      measOp_contractive := fun _ ↦ le_rfl }
  have hpre0 : ∀ x : Fin 2 → Bool, A.preQueryState x ⟨0, by omega⟩ = basisKet pNone := fun x ↦ by
    rw [ParallelQuantumAlg.preQueryState_eq, ParallelQuantumAlg.stateAfterRounds_zero]
    simp [A]
  have hphNone : ∀ x : Fin 2 → Bool, parallelPhase x pNone.1 = 1 := fun x ↦ by
    rw [parallelPhase_eq_prod]; simp [pNone]
  have hpre1 : ∀ x : Fin 2 → Bool, A.preQueryState x ⟨1, by omega⟩ = basisKet pOne := fun x ↦ by
    rw [ParallelQuantumAlg.preQueryState_eq, ParallelQuantumAlg.stateAfterRounds_succ,
      ParallelQuantumAlg.stateAfterRounds_zero]
    have h0 : A.unitary ⟨0, by omega⟩ = LinearIsometry.id := by simp [A]
    have h1 : A.unitary ⟨1, by omega⟩ = twoStateSwap pNone pOne := by simp [A]
    have hinit : A.initState = basisKet pNone := rfl
    rw [h0, h1, hinit, LinearIsometry.id_apply]
    have hor : parallelPhaseOracle x (basisKet pNone) = basisKet pNone := by
      ext p; rw [parallelPhaseOracle_apply, basisKet_apply]
      split_ifs with hp
      · subst hp; rw [hphNone, mul_one]
      · rw [mul_zero]
    rw [hor]
    ext p
    dsimp only [twoStateSwap]
    simp only [LinearIsometry.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, basisKet_apply]
    by_cases h1' : p = pNone
    · subst h1'; simp [hpne, hpne.symm]
    · by_cases h2' : p = pOne
      · subst h2'; simp [h1']
      · simp [h1', h2']
  have hw0 : ∀ (x : Fin 2 → Bool) (i : Fin 2), A.roundIndexWeight x ⟨0, by omega⟩ i = 0 :=
    fun x i ↦ by
      rw [ParallelQuantumAlg.roundIndexWeight_eq_sum, hpre0 x]
      refine Finset.sum_eq_zero fun p _ ↦ ?_
      by_cases hp : p = pNone
      · subst hp
        have hnot : i ∉ queriedSet pNone.1 := by rw [mem_queriedSet]; simp [pNone]
        simp [hnot]
      · simp [basisKet_apply, hp]
  have hw1_0 : ∀ x : Fin 2 → Bool, A.roundIndexWeight x ⟨1, by omega⟩ 0 = 0 := fun x ↦ by
    rw [ParallelQuantumAlg.roundIndexWeight_eq_sum, hpre1 x]
    refine Finset.sum_eq_zero fun p _ ↦ ?_
    by_cases hp : p = pOne
    · subst hp
      have hnot : (0 : Fin 2) ∉ queriedSet pOne.1 := by rw [mem_queriedSet]; simp [pOne]
      simp [hnot]
    · simp [basisKet_apply, hp]
  have hw1_1 : ∀ x : Fin 2 → Bool, A.roundIndexWeight x ⟨1, by omega⟩ 1 = 1 := fun x ↦ by
    rw [ParallelQuantumAlg.roundIndexWeight_eq_sum, hpre1 x]
    rw [Finset.sum_eq_single pOne]
    · have hmem : (1 : Fin 2) ∈ queriedSet pOne.1 := by rw [mem_queriedSet]; exact ⟨0, rfl⟩
      simp [hmem, basisKet_apply]
    · intro p _ hne; simp [basisKet_apply, hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  refine ⟨A, ?_, ?_⟩
  · simp_rw [hw1_0, Finset.expect_const_zero]; norm_num
  · have hall : ∀ x : Fin 2 → Bool,
        A.badUpTo 2 (4 * (1 / 8 : ℝ)) x ∧ A.goodUpTo 1 (1 / 16 : ℝ) x := fun x ↦ by
      constructor
      · rw [ParallelQuantumAlg.badUpTo_iff, ParallelQuantumAlg.goodUpTo_iff]
        intro hgood
        have hle := hgood ⟨1, by omega⟩ (by omega) 1
        rw [hw1_1 x] at hle
        norm_num at hle
      · rw [ParallelQuantumAlg.goodUpTo_iff]
        intro r' hr' i
        have hr0 : r' = ⟨0, by omega⟩ := Fin.ext (by dsimp only; omega)
        rw [hr0, hw0 x i]; norm_num
    rw [unifProbPred_eq_expect]
    have h1 : ∀ x : Fin 2 → Bool,
        (if A.badUpTo 2 (4 * (1 / 8 : ℝ)) x ∧ A.goodUpTo 1 (1 / 16 : ℝ) x then (1 : ℝ) else 0) =
          1 := fun x ↦ by simp only [hall x, and_self, ↓reduceIte]
    simp_rw [h1]
    rw [Finset.expect_const Finset.univ_nonempty]
    norm_num

/-- **Disproof of the unshifted union-bound series (`oracle-implications.tex:176`)**:
`∑' n : ℕ, 2^n * 5^(-n) = 5 / 3`, which exceeds `1` and violates the claimed `≤ 2 / 3` bound
(the `n = 0` empty-string term alone contributes `1`). -/
theorem union_bound_five_neg_n_disproof :
    (∑' n : ℕ, (2 : ℝ) ^ n * (5 : ℝ) ^ (-(n : ℤ))) = 5 / 3 ∧
    1 < (∑' n : ℕ, (2 : ℝ) ^ n * (5 : ℝ) ^ (-(n : ℤ))) ∧
    ¬ ((∑' n : ℕ, (2 : ℝ) ^ n * (5 : ℝ) ^ (-(n : ℤ))) ≤ 2 / 3) := by
  have heq : (∑' n : ℕ, (2 : ℝ) ^ n * (5 : ℝ) ^ (-(n : ℤ))) = 5 / 3 := by
    have hterm : ∀ n : ℕ, (2 : ℝ) ^ n * (5 : ℝ) ^ (-(n : ℤ)) = (2 / 5 : ℝ) ^ n := fun n ↦ by
      rw [zpow_neg, zpow_natCast, div_pow, div_eq_mul_inv]
    simp_rw [hterm]
    rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  exact ⟨heq, by linarith, by linarith⟩

/-- **Repaired union-bound series (`oracle-implications.tex:176`)**: shifting the per-input failure
probability from `5^{-n}` to `5^{-(n+1)}` yields `∑' n : ℕ, 2^n * 5^{-(n+1)} = 1 / 3 < 1`, leaving
success probability at least `2 / 3 > 0`. -/
theorem union_bound_five_neg_succ_n_repaired :
    (∑' n : ℕ, (2 : ℝ) ^ n * (5 : ℝ) ^ (-((n + 1 : ℕ) : ℤ))) = 1 / 3 ∧
    (∑' n : ℕ, (2 : ℝ) ^ n * (5 : ℝ) ^ (-((n + 1 : ℕ) : ℤ))) < 1 := by
  have heq : (∑' n : ℕ, (2 : ℝ) ^ n * (5 : ℝ) ^ (-((n + 1 : ℕ) : ℤ))) = 1 / 3 := by
    have hterm : ∀ n : ℕ,
        (2 : ℝ) ^ n * (5 : ℝ) ^ (-((n + 1 : ℕ) : ℤ)) = (1 / 5 : ℝ) * (2 / 5 : ℝ) ^ n := fun n ↦ by
      rw [zpow_neg, zpow_natCast, pow_succ, mul_inv, div_pow, div_eq_mul_inv]; ring
    simp_rw [hterm]
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  exact ⟨heq, by linarith⟩

end Papers.arxiv_2608_19158
