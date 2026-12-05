module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Baptiste Claudon, Alexis Lucas, Jean-Philip
   Piquemal, César Feniou, Julien Zylberman, "Logarithmic-depth quantum state preparation of
   polynomials", arXiv:2603.16527, https://arxiv.org/abs/2603.16527. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_16527.ControlledWalk
public import CslibFrontier.Foundations.Quantum.Measurement
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Polynomial Block-Encoding and Logarithmic-Depth Quantum State Preparation

This module formalizes Appendix C (`main.tex` lines 966–1018) and Informal Theorem 2
(`main.tex` lines 148–154) of `arXiv:2603.16527` unconditionally under standard Lean axioms:

* `hadamardCircuit`, `uniformSuperposition`, `prop_hadamardCircuit`: depth-`≤ 1`, size-`n`
  parallel Hadamard layer preparing `|s_n⟩ = 2^{-n/2} ∑_x |x⟩`.
* `norm_eval_sub_le_mul_unitIntervalSup_deriv`, `opNorm_aeval_perturbed_linearOp_sub_le`:
  Banach-space mean-value perturbation bound replacing complex Rolle's theorem on `[-1, 1]`.
* `prop_appendixC_poly_linearOp`, `cor_poly_positionOp_pue`: Appendix C Proposition
  (`main.tex` lines 970–979) for both `L_n` and `X_n = ∑_{x ∈ B_n} x |x⟩⟨x|`.
* `polyState`, `polyDiscreteNorm`, `polyTargetState`, `ancZeroEvent`, `measureProb_ancZeroEvent`,
  `norm_polyTargetState_sub_le`, `tendsto_successProb_polyState`, `thm_maintheorem`:
  target polynomial state, discrete `L²` norm, `Cslib.Quantum.measureProb` postselection
  probability, normalized perturbation bound, Riemann-sum `L²` convergence via
  `TauCeti.intervalIntegral.tendsto_riemannSum_zero_one`, and Theorem `thm:maintheorem`
  (`main.tex` lines 997–1018).
* `linearOp_poly_ne_positionOp_poly`, `success_prob_limit_complex_sq_counterexample`,
  `unit_interval_bound_not_implies_neg_one_one`: Appendix C counterexample witnesses documented
  in `README.md` `## Formalization Notes`.
* `witness_thm_maintheorem_nondegenerate`: unconditional non-degenerate joint-hypothesis witness.
-/

open Cslib.Quantum Polynomial

namespace Papers.arxiv_2603_16527

public section

/-! ### Parallel Hadamard Layer and Uniform Superposition -/

/-- Parallel Hadamard layer `H^⊗n` on `n` qubits (depth `≤ 1`, size `n`). -/
noncomputable def hadamardCircuit (n : ℕ) : LayeredCircuit n :=
  if _ : n = 0 then LayeredCircuit.empty n
  else
    LayeredCircuit.ofLayer
      ⟨(List.finRange n).map fun k => placed1 Gate.hadamard k,
        fun g hg => by
          rcases List.mem_map.mp hg with ⟨k, _, rfl⟩
          rw [placed1_arity]; decide,
        by
          rw [List.pairwise_map]
          exact (List.nodup_finRange n).imp fun {a b} hab => by
            rw [placedGateDisjoint_iff]
            intro i j hij
            rw [placed1_wires, placed1_wires] at hij
            exact hab hij⟩

/-- Uniform superposition `|s_n⟩ = (1 / √(2^n)) ∑_{x ∈ {0,1}^n} |x⟩`. -/
noncomputable def uniformSuperposition (n : ℕ) : Qubits n :=
  (((Real.sqrt ((2 : ℝ) ^ n))⁻¹ : ℝ) : ℂ) • ∑ x : Fin n → Bool, ket x

/-- Entrywise amplitude of `uniformSuperposition n`. -/
theorem uniformSuperposition_apply {n : ℕ} (x : Fin n → Bool) :
    (uniformSuperposition n).ofLp x = (((Real.sqrt ((2 : ℝ) ^ n))⁻¹ : ℝ) : ℂ) := by
  rw [uniformSuperposition, PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_sum, Finset.sum_apply]
  rw [Finset.sum_eq_single x]
  · simp [ket_apply]
  · intro y _ hne; simp [ket_apply, Ne.symm hne]
  · intro hm; exact (hm (Finset.mem_univ x)).elim

/-- Depth, size, and action of `hadamardCircuit n` on `zeroKet n`. -/
theorem prop_hadamardCircuit (n : ℕ) :
    (hadamardCircuit n).depth ≤ 1 ∧
      (hadamardCircuit n).size = n ∧
      (hadamardCircuit n).eval (zeroKet n) = uniformSuperposition n := by
  by_cases hn : n = 0
  · subst hn
    refine ⟨by simp [hadamardCircuit], by simp [hadamardCircuit], ?_⟩
    ext x
    rw [hadamardCircuit, dite_eq_left rfl, LayeredCircuit.eval_empty, zeroKet_eq_ket,
      ket_apply, uniformSuperposition_apply]
    have hx : x = fun _ => false := by ext i; exact Fin.elim0 i
    rw [ite_eq_left hx]; simp
  · refine ⟨by simp [hadamardCircuit, hn], by simp [hadamardCircuit, hn], ?_⟩
    have hstep : ∀ (k : Fin n) (ψ : Qubits n),
        (∀ z, ψ.ofLp z ≠ 0 → z k = false) →
        ∀ y : Fin n → Bool,
          ((placed1 Gate.hadamard k).eval ψ).ofLp y =
            (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * ψ.ofLp (Function.update y k false) := by
      intro k ψ hψ y
      change ((placed1 Gate.hadamard k).matrix : Matrix _ _ ℂ).mulVec ψ.ofLp y = _
      rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single (Function.update y k false)]
      · rw [placed1_matrix_apply]
        have hoff : ∀ j, j ≠ k → y j = Function.update y k false j :=
          fun j hj => (Function.update_of_ne hj _ _).symm
        rw [ite_eq_left hoff, Function.update_self]
        cases y k <;> simp [Gate.hadamard_apply]
      · intro z _ hne
        by_cases hzk : z k = false
        · have hnotoff : ¬∀ j, j ≠ k → y j = z j := by
            intro hoff; apply hne; ext j
            by_cases hj : j = k
            · subst hj; simp [hzk]
            · rw [Function.update_of_ne hj]; exact (hoff j hj).symm
          rw [placed1_matrix_apply, ite_eq_right hnotoff, zero_mul]
        · have h0 : ψ.ofLp z = 0 := by by_contra hnz; exact hzk (hψ z hnz)
          rw [h0, mul_zero]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    have haux : ∀ (ks : List (Fin n)) (hnd : ks.Nodup) (ψ : Qubits n)
        (_ : ∀ z, ψ.ofLp z ≠ 0 → ∀ k ∈ ks, z k = false) (y : Fin n → Bool),
        (Circuit.eval (ks.map fun k => placed1 Gate.hadamard k) ψ).ofLp y =
          (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ ks.length *
            ψ.ofLp (fun j => if j ∈ ks then false else y j) := by
      intro ks
      induction ks with
      | nil =>
        intro _ ψ _ y
        simp [Circuit.eval_nil]
      | cons k ks ih =>
        intro hnd ψ hψ y
        rcases List.nodup_cons.mp hnd with ⟨hknot, hnd'⟩
        rw [List.map_cons, Circuit.eval_cons]
        have hstep_supp : ∀ z, ((placed1 Gate.hadamard k).eval ψ).ofLp z ≠ 0 →
            ∀ k' ∈ ks, z k' = false := by
          intro z hz k' hk'
          rw [hstep k ψ (fun w hw => hψ w hw k (List.mem_cons_self ..)) z] at hz
          have hnz : ψ.ofLp (Function.update z k false) ≠ 0 := right_ne_zero_of_mul hz
          have hne : k' ≠ k := fun h => hknot (h ▸ hk')
          have := hψ (Function.update z k false) hnz k' (List.mem_cons_of_mem k hk')
          simpa [Function.update_of_ne hne] using this
        rw [ih hnd' ((placed1 Gate.hadamard k).eval ψ) hstep_supp y,
          hstep k ψ (fun w hw => hψ w hw k (List.mem_cons_self ..)), List.length_cons, pow_succ']
        have hfn : Function.update (fun j => if j ∈ ks then false else y j) k false =
            fun j => if j ∈ k :: ks then false else y j := by
          ext j
          by_cases hjk : j = k
          · subst hjk; simp
          · simp [hjk]
        rw [hfn]; ring
    ext y
    have hcircuit : (hadamardCircuit n).toCircuit =
        (List.finRange n).map fun k => placed1 Gate.hadamard k := by
      simp [hadamardCircuit, hn]
    rw [LayeredCircuit.eval_eq_circuit_eval, hcircuit, uniformSuperposition_apply,
      haux (List.finRange n) (List.nodup_finRange n) (zeroKet n)
        (fun z hz k _ => by
          rw [zeroKet_eq_ket, ket_apply] at hz
          have hzeq : z = fun _ => false := by by_contra hne; exact hz (ite_eq_right hne)
          rw [hzeq]) y]
    have hall : (fun j : Fin n => if j ∈ List.finRange n then false else y j) =
        fun _ => false := by ext j; simp
    have hsqrt_pow : ∀ m : ℕ, Real.sqrt 2 ^ m = Real.sqrt ((2 : ℝ) ^ m) := fun m => by
      induction m with
      | zero => simp
      | succ k ih => rw [pow_succ, ih, pow_succ, Real.sqrt_mul (by positivity)]
    rw [hall, zeroKet_eq_ket, ket_apply, ite_eq_left rfl, mul_one, List.length_finRange,
      ← Complex.ofReal_pow, inv_pow, hsqrt_pow n]

/-! ### Diagonal Operator Polynomial Action and Banach Mean-Value Perturbation Bound -/

/-- Action of `Polynomial.aeval T p` on an eigenvector `ket x` of `T`. -/
theorem aeval_apply_ket_of_eigenvector {n : ℕ} {T : Qubits n →L[ℂ] Qubits n}
    {d : (Fin n → Bool) → ℂ} (hT : ∀ x, T (ket x) = d x • ket x)
    (p : ℂ[X]) (x : Fin n → Bool) :
    Polynomial.aeval T p (ket x) = p.eval (d x) • ket x := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
    simp only [map_add, add_apply, Polynomial.eval_add, add_smul, ihp, ihq]
  | monomial k c =>
    have hpow : ∀ m : ℕ, (T ^ m) (ket x) = d x ^ m • ket x := by
      intro m; induction m with
      | zero => simp
      | succ m ihm =>
        rw [pow_succ']
        change T ((T ^ m) (ket x)) = _
        rw [ihm, map_smul, hT x, smul_smul, mul_comm, ← pow_succ']
    simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      smul_apply, hpow, smul_smul, Polynomial.eval_monomial]

/-- Action of `matrixToCLM (positionOp n)` on `ket x`. -/
theorem matrixToCLM_positionOp_ket {n : ℕ} (x : Fin n → Bool) :
    matrixToCLM (positionOp n) (ket x) = (dyadic x : ℂ) • ket x := by
  ext y
  rw [matrixToCLM_apply]
  change (positionOp n).mulVec (ket x).ofLp y = _
  rw [Matrix.mulVec, dotProduct, PiLp.smul_apply, smul_eq_mul, ket_apply]
  rw [Finset.sum_eq_single x]
  · rw [positionOp_apply, ket_apply, ite_eq_left rfl, mul_one]
    by_cases h : y = x <;> simp [h]
  · intro z _ hne; simp [ket_apply, hne]
  · intro hm; exact (hm (Finset.mem_univ x)).elim

/-- Action of `matrixToCLM (linearOp n)` on `ket x`. -/
theorem matrixToCLM_linearOp_ket {n : ℕ} (x : Fin n → Bool) :
    matrixToCLM (linearOp n) (ket x) =
      (((1 - ((2 : ℝ)⁻¹) ^ n)⁻¹ * dyadic x : ℝ) : ℂ) • ket x := by
  ext y
  rw [matrixToCLM_apply]
  change (linearOp n).mulVec (ket x).ofLp y = _
  rw [Matrix.mulVec, dotProduct, PiLp.smul_apply, smul_eq_mul, ket_apply]
  rw [Finset.sum_eq_single x]
  · rw [linearOp_apply, ket_apply, ite_eq_left rfl, mul_one]
    by_cases h : y = x <;> simp [h]
  · intro z _ hne; simp [ket_apply, hne]
  · intro hm; exact (hm (Finset.mem_univ x)).elim

/-- Operator norm bound for a diagonal operator on `Qubits n`. -/
theorem opNorm_le_of_diag_ket {n : ℕ} {T : Qubits n →L[ℂ] Qubits n}
    {d : (Fin n → Bool) → ℂ} (hT : ∀ x, T (ket x) = d x • ket x)
    {M : ℝ} (hM : 0 ≤ M) (hd : ∀ x, ‖d x‖ ≤ M) :
    ‖T‖ ≤ M := by
  apply ContinuousLinearMap.opNorm_le_bound _ hM
  intro v
  have hTv : ∀ y, (T v).ofLp y = d y * v.ofLp y := by
    intro y
    conv_lhs => rw [← sum_smul_ket v]
    rw [map_sum, WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single y]
    · rw [map_smul, hT y, smul_smul, PiLp.smul_apply, smul_eq_mul, ket_apply, ite_eq_left rfl,
        mul_one, mul_comm]
    · intro z _ hne
      rw [map_smul, hT z, smul_smul, PiLp.smul_apply, smul_eq_mul, ket_apply,
        ite_eq_right (Ne.symm hne), mul_zero]
    · intro hm; exact (hm (Finset.mem_univ y)).elim
  have hsq : ‖T v‖ ^ 2 ≤ (M * ‖v‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun y _ => ?_
    rw [hTv y, norm_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) (hd y) 2) (sq_nonneg _)
  nlinarith [norm_nonneg (T v), mul_nonneg hM (norm_nonneg v)]

/-- Banach-space mean-value theorem on `[-1, 1]` for complex polynomials (valid for all `ℂ[X]`,
replacing the complex Rolle's theorem step in `main.tex` lines 986–989):
`‖p(b) - p(a)‖ ≤ unitIntervalSup p.derivative * |b - a|` for all `a, b ∈ [-1, 1]`. -/
theorem norm_eval_sub_le_mul_unitIntervalSup_deriv (p : ℂ[X]) {a b : ℝ}
    (ha : a ∈ Set.Icc (-1 : ℝ) 1) (hb : b ∈ Set.Icc (-1 : ℝ) 1) :
    ‖p.eval (b : ℂ) - p.eval (a : ℂ)‖ ≤ unitIntervalSup p.derivative * |b - a| := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun t : ℝ => p.eval (t : ℂ))
    (f' := fun t : ℝ => p.derivative.eval (t : ℂ))
    (s := Set.Icc (-1 : ℝ) 1) (C := unitIntervalSup p.derivative)
    (fun t _ => (p.hasDerivAt (t : ℂ)).comp_ofReal.hasDerivWithinAt)
    (fun t ht => norm_eval_le_unitIntervalSup p.derivative ht)
    (convex_Icc (-1 : ℝ) 1) ha hb
  simpa [Real.norm_eq_abs] using h

/-- Spectral-norm perturbation bound (`main.tex` line 992):
`‖p((1 - ε) L_n) - p(L_n)‖ ≤ ε * ‖p'‖_∞` for all `n ≥ 1` and `ε ∈ [0, 1]`. -/
theorem opNorm_aeval_perturbed_linearOp_sub_le {n : ℕ} (hn : 1 ≤ n) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (p : ℂ[X]) :
    ‖Polynomial.aeval (matrixToCLM (((1 - ε : ℝ) : ℂ) • linearOp n)) p -
        Polynomial.aeval (matrixToCLM (linearOp n)) p‖ ≤
      ε * unitIntervalSup p.derivative := by
  let lam : (Fin n → Bool) → ℝ := fun x => (1 - ((2 : ℝ)⁻¹) ^ n)⁻¹ * dyadic x
  have hlam0 : ∀ x, 0 ≤ lam x := fun x =>
    mul_nonneg (inv_nonneg.mpr (le_of_lt (one_sub_inv_two_pow_pos hn))) (dyadic_nonneg x)
  have hlam1 : ∀ x, lam x ≤ 1 := fun x => by
    have hpos := one_sub_inv_two_pow_pos hn
    dsimp only [lam]
    rw [inv_mul_le_iff₀ hpos, mul_one]
    exact dyadic_le x
  have hM : 0 ≤ ε * unitIntervalSup p.derivative := by
    have hderiv0 : 0 ≤ unitIntervalSup p.derivative :=
      le_trans (norm_nonneg _) (norm_eval_le_unitIntervalSup p.derivative (x := 0) (by norm_num))
    exact mul_nonneg hε0 hderiv0
  have hdiag : ∀ x : Fin n → Bool,
      (Polynomial.aeval (matrixToCLM (((1 - ε : ℝ) : ℂ) • linearOp n)) p -
        Polynomial.aeval (matrixToCLM (linearOp n)) p) (ket x) =
        (p.eval (((1 - ε) * lam x : ℝ) : ℂ) - p.eval (lam x : ℂ)) • ket x := by
    intro x
    have h1 : ∀ z, matrixToCLM (((1 - ε : ℝ) : ℂ) • linearOp n) (ket z) =
        (((1 - ε) * lam z : ℝ) : ℂ) • ket z := by
      intro z
      rw [matrixToCLM_smul, smul_apply, matrixToCLM_linearOp_ket, smul_smul, ← Complex.ofReal_mul]
    rw [sub_apply, aeval_apply_ket_of_eigenvector h1,
      aeval_apply_ket_of_eigenvector matrixToCLM_linearOp_ket, sub_smul]
  refine opNorm_le_of_diag_ket hdiag hM fun x => ?_
  have hx1 : lam x ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hlam0 x], hlam1 x⟩
  have hx2 : (1 - ε) * lam x ∈ Set.Icc (-1 : ℝ) 1 := by
    have h0 : 0 ≤ (1 - ε) * lam x := mul_nonneg (by linarith) (hlam0 x)
    have h1 : (1 - ε) * lam x ≤ 1 := by nlinarith [hlam0 x, hlam1 x]
    exact ⟨by linarith, h1⟩
  have hmvt := norm_eval_sub_le_mul_unitIntervalSup_deriv p hx1 hx2
  have habs : |(1 - ε) * lam x - lam x| = ε * lam x := by
    rw [show (1 - ε) * lam x - lam x = -(ε * lam x) by ring, abs_neg,
      abs_of_nonneg (mul_nonneg hε0 (hlam0 x))]
  rw [habs] at hmvt
  have hderiv0 : 0 ≤ unitIntervalSup p.derivative :=
    le_trans (norm_nonneg _) (norm_eval_le_unitIntervalSup p.derivative (x := 0) (by norm_num))
  calc
    ‖p.eval (((1 - ε) * lam x : ℝ) : ℂ) - p.eval (lam x : ℂ)‖
      ≤ unitIntervalSup p.derivative * (ε * lam x) := hmvt
    _ ≤ unitIntervalSup p.derivative * (ε * 1) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hlam1 x) hε0) hderiv0
    _ = ε * unitIntervalSup p.derivative := by ring

/-! ### Appendix C Proposition (`main.tex` lines 970–979) -/

/-- **Appendix C Proposition (`main.tex` lines 970–979) — Polynomial PUE of `L_n`**:
For every `n ≥ 1`, `η > 0`, and every nonzero complex polynomial `p : ℂ[X]` bounded by `1` on
`[-1, 1]` with scaling factor `β = scalingFactor p`, there exists a concrete `LayeredCircuit`
`G : LayeredCircuit ((2 * n + 10) + n)` of depth
`≤ p.natDegree * (1022 * Nat.clog 2 n + 72 * Nat.log 2 (n + 3) + 36 * Nat.log 2 (2 * n + 7) + 969)`
`+ 1` and size `≤ p.natDegree * (781 * n + 1054) + 1`, which is an **exact** PUE
`(G, |0^{2n+10}⟩, |0^{2n+10}⟩)` of `(β⁻¹ : ℂ) • p(L_n)` (hence spectral-norm error `0 ≤ η / β`). -/
theorem prop_appendixC_poly_linearOp {n : ℕ} (hn : 1 ≤ n) {η : ℝ} (hη : 0 < η)
    (p : ℂ[X]) (hp0 : p ≠ 0) (hbound : ∀ x ∈ Set.Icc (-1 : ℝ) 1, ‖p.eval (x : ℂ)‖ ≤ 1) :
    ∃ G : LayeredCircuit ((2 * n + 10) + n),
      G.depth ≤ p.natDegree *
        (1022 * Nat.clog 2 n + 72 * Nat.log 2 (n + 3) + 36 * Nat.log 2 (2 * n + 7) + 969) + 1 ∧
      G.size ≤ p.natDegree * (781 * n + 1054) + 1 ∧
      IsPUE G.toCLM (stateProjIso (zeroKet (2 * n + 10))) (stateProjIso (zeroKet (2 * n + 10)))
        (((scalingFactor p : ℝ)⁻¹ : ℂ) • Polynomial.aeval (matrixToCLM (linearOp n)) p) ∧
      ‖ContinuousLinearMap.adjoint (stateProjIso (zeroKet (2 * n + 10))) ∘L
          G.toCLM ∘L stateProjIso (zeroKet (2 * n + 10)) -
        ((scalingFactor p : ℝ)⁻¹ : ℂ) • Polynomial.aeval (matrixToCLM (linearOp n)) p‖ ≤
        η / scalingFactor p := by
  have hβ_pos : 0 < scalingFactor p := lt_of_lt_of_le zero_lt_one (one_le_scalingFactor hp0)
  let υ : ℂ[X] := ((scalingFactor p : ℝ)⁻¹ : ℂ) • p
  have hυ_deg : υ.natDegree ≤ p.natDegree := Polynomial.natDegree_smul_le _ _
  have hυ_bound : ∀ θ : ℝ, ‖(signalProcessingPoly υ).eval (Complex.exp (Complex.I * θ))‖ ≤ 1 :=
    unitCircle_bound_div_scalingFactor hp0 hbound
  have h0_le : (0 : ℝ) ≤ 1 - overlapProb n := by linarith [overlapProb_le_two_thirds hn]
  rcases exists_gqet_circuit_linear_spue hn le_rfl h0_le υ hυ_bound with ⟨G, hGd, hGs, hGPUE⟩
  have h1m0 : (((1 - (0 : ℝ) : ℝ) : ℂ) • linearOp n) = linearOp n := by simp
  have haeval_υ : Polynomial.aeval (matrixToCLM (((1 - (0 : ℝ) : ℝ) : ℂ) • linearOp n)) υ =
      ((scalingFactor p : ℝ)⁻¹ : ℂ) • Polynomial.aeval (matrixToCLM (linearOp n)) p := by
    rw [h1m0]; dsimp only [υ]; rw [map_smul]
  rw [haeval_υ] at hGPUE
  refine ⟨G, hGd.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ hυ_deg) 1),
    hGs.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ hυ_deg) 1), hGPUE, ?_⟩
  rw [hGPUE.2.2.2, sub_self, norm_zero]
  exact div_nonneg (le_of_lt hη) (le_of_lt hβ_pos)

/-- **Exact Polynomial PUE of the Position Operator `X_n = ∑_{x ∈ B_n} x |x⟩⟨x|`**:
Choosing `ε = 2^{-n} ≤ 1 - overlapProb n` in `exists_gqet_circuit_linear_spue` yields an exact
log-depth, linear-size, `(2n + 10)`-ancilla PUE of
`(β⁻¹ : ℂ) • p(X_n) = (β⁻¹ : ℂ) • ∑_{x ∈ B_n} p(x) |x⟩⟨x|`. -/
theorem cor_poly_positionOp_pue {n : ℕ} (hn : 1 ≤ n)
    (p : ℂ[X]) (hp0 : p ≠ 0) (hbound : ∀ x ∈ Set.Icc (-1 : ℝ) 1, ‖p.eval (x : ℂ)‖ ≤ 1) :
    ∃ G : LayeredCircuit ((2 * n + 10) + n),
      G.depth ≤ p.natDegree *
        (1022 * Nat.clog 2 n + 72 * Nat.log 2 (n + 3) + 36 * Nat.log 2 (2 * n + 7) + 969) + 1 ∧
      G.size ≤ p.natDegree * (781 * n + 1054) + 1 ∧
      IsPUE G.toCLM (stateProjIso (zeroKet (2 * n + 10))) (stateProjIso (zeroKet (2 * n + 10)))
        (((scalingFactor p : ℝ)⁻¹ : ℂ) • Polynomial.aeval (matrixToCLM (positionOp n)) p) := by
  let υ : ℂ[X] := ((scalingFactor p : ℝ)⁻¹ : ℂ) • p
  have hυ_deg : υ.natDegree ≤ p.natDegree := Polynomial.natDegree_smul_le _ _
  have hυ_bound : ∀ θ : ℝ, ‖(signalProcessingPoly υ).eval (Complex.exp (Complex.I * θ))‖ ≤ 1 :=
    unitCircle_bound_div_scalingFactor hp0 hbound
  have hε0 : (0 : ℝ) ≤ ((2 : ℝ)⁻¹) ^ n := by positivity
  have hε1 : ((2 : ℝ)⁻¹) ^ n ≤ 1 - overlapProb n := two_pow_inv_le_one_sub_overlapProb hn
  rcases exists_gqet_circuit_linear_spue hn hε0 hε1 υ hυ_bound with ⟨G, hGd, hGs, hGPUE⟩
  have hpos := one_sub_inv_two_pow_pos hn
  have hmat : (((1 - ((2 : ℝ)⁻¹) ^ n : ℝ) : ℂ) • linearOp n) = positionOp n := by
    ext y x
    rw [Matrix.smul_apply, linearOp_apply, positionOp_apply, smul_eq_mul]
    by_cases h : y = x
    · rw [ite_eq_left h, ite_eq_left h, ← Complex.ofReal_mul]
      congr 1; rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hpos), one_mul]
    · rw [ite_eq_right h, ite_eq_right h, mul_zero]
  have haeval_υ : Polynomial.aeval (matrixToCLM (((1 - ((2 : ℝ)⁻¹) ^ n : ℝ) : ℂ) • linearOp n)) υ =
      ((scalingFactor p : ℝ)⁻¹ : ℂ) • Polynomial.aeval (matrixToCLM (positionOp n)) p := by
    rw [hmat]; dsimp only [υ]; rw [map_smul]
  rw [haeval_υ] at hGPUE
  exact ⟨G, hGd.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ hυ_deg) 1),
    hGs.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ hυ_deg) 1), hGPUE⟩

/-! ### Polynomial Quantum State Preparation, Perturbation, and Riemann-Sum `L²` Limit -/

/-- Unnormalized polynomial state `∑_{x ∈ B_n} p(x) |x⟩` on `n` qubits. -/
noncomputable def polyState (n : ℕ) (p : ℂ[X]) : Qubits n :=
  ∑ x : Fin n → Bool, p.eval (dyadic x : ℂ) • ket x

/-- Entrywise amplitude of `polyState n p`. -/
theorem polyState_apply {n : ℕ} (p : ℂ[X]) (x : Fin n → Bool) :
    (polyState n p).ofLp x = p.eval (dyadic x : ℂ) := by
  rw [polyState, WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single x]
  · simp [ket_apply]
  · intro y _ hne; simp [ket_apply, Ne.symm hne]
  · intro hm; exact (hm (Finset.mem_univ x)).elim

/-- Discrete `L²` norm `‖p‖_{2,N} = √(∑_{x ∈ B_n} |p(x)|²)` (`main.tex` line 153). -/
noncomputable def polyDiscreteNorm (n : ℕ) (p : ℂ[X]) : ℝ :=
  ‖polyState n p‖

/-- Explicit sum-of-squares formula for `polyDiscreteNorm n p ^ 2`. -/
theorem polyDiscreteNorm_sq (n : ℕ) (p : ℂ[X]) :
    polyDiscreteNorm n p ^ 2 = ∑ x : Fin n → Bool, ‖p.eval (dyadic x : ℂ)‖ ^ 2 := by
  rw [polyDiscreteNorm, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun x _ => by rw [polyState_apply]

/-- Target normalized polynomial state `|p⟩ = (1 / ‖p‖_{2,N}) ∑_{x ∈ B_n} p(x) |x⟩`
(`main.tex` lines 151 & 999). -/
noncomputable def polyTargetState (n : ℕ) (p : ℂ[X]) : Qubits n :=
  ((polyDiscreteNorm n p)⁻¹ : ℂ) • polyState n p

/-- `polyTargetState n p` has unit norm whenever `polyDiscreteNorm n p ≠ 0`. -/
theorem norm_polyTargetState {n : ℕ} {p : ℂ[X]} (h : polyDiscreteNorm n p ≠ 0) :
    ‖polyTargetState n p‖ = 1 := by
  rw [polyTargetState, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    polyDiscreteNorm, abs_of_nonneg (norm_nonneg _)]
  exact inv_mul_cancel₀ h

/-- Measurement event that all `a` ancilla qubits measure `0` (`false`). -/
def ancZeroEvent (a n : ℕ) : Finset (Fin (a + n) → Bool) :=
  Finset.univ.filter fun s => ∀ i : Fin a, s (Fin.castAdd n i) = false

/-- Postselection probability of measuring `|0^a⟩` on the ancilla register of `ψ : Qubits (a + n)`
equals `‖(stateProjIso (zeroKet a))† ψ‖ ^ 2`. -/
theorem measureProb_ancZeroEvent {a n : ℕ} (ψ : Qubits (a + n)) :
    Cslib.Quantum.measureProb ψ (ancZeroEvent a n) =
      ‖ContinuousLinearMap.adjoint (stateProjIso (zeroKet a)) ψ‖ ^ 2 := by
  have hcomp : ∀ x : Fin n → Bool,
      (ContinuousLinearMap.adjoint (stateProjIso (zeroKet a)) ψ).ofLp x =
        ψ.ofLp (Fin.append (fun _ : Fin a => false) x) := by
    intro x
    have hi : (ContinuousLinearMap.adjoint (stateProjIso (zeroKet a)) ψ).ofLp x =
        inner ℂ (ket x) (ContinuousLinearMap.adjoint (stateProjIso (zeroKet a)) ψ) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Finset.sum_eq_single x]
      · simp [ket_apply]
      · intro y _ hne; simp [ket_apply, hne]
      · intro hm; exact (hm (Finset.mem_univ x)).elim
    rw [hi, ContinuousLinearMap.adjoint_inner_right, zeroKet_eq_ket, stateProjIso_ket,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      Finset.sum_eq_single (Fin.append (fun _ : Fin a => false) x)]
    · simp [ket_apply]
    · intro z _ hne; simp [ket_apply, hne]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  rw [Cslib.Quantum.measureProb, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_nbij (fun s => fun j : Fin n => s (Fin.natAdd a j)) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro s₁ hs₁ s₂ hs₂ heq
    rw [Finset.mem_coe, ancZeroEvent, Finset.mem_filter] at hs₁ hs₂
    apply (splitBitsEquiv a n).injective
    exact Prod.ext
      (funext fun i => by simp [splitBitsEquiv_apply, hs₁.2 i, hs₂.2 i])
      (funext fun j => by
        simp only [splitBitsEquiv_apply]
        exact congrFun heq j)
  · intro x _
    refine ⟨Fin.append (fun _ : Fin a => false) x, ?_, ?_⟩
    · rw [Finset.mem_coe, ancZeroEvent, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, fun i => by simp [Fin.append_left]⟩
    · ext j; simp [Fin.append_right]
  · intro s hs
    rw [ancZeroEvent, Finset.mem_filter] at hs
    rw [hcomp]
    have hseq : Fin.append (fun _ : Fin a => false) (fun j : Fin n => s (Fin.natAdd a j)) = s := by
      apply (splitBitsEquiv a n).injective
      exact Prod.ext
        (funext fun i => by simp [splitBitsEquiv_apply, Fin.append_left, hs.2 i])
        (funext fun j => by simp [splitBitsEquiv_apply, Fin.append_right])
    rw [hseq]

/-- Normalized state perturbation bound (`main.tex` lines 1010–1012):
for nonzero `u, v : Qubits n`, `‖u / ‖u‖ - v / ‖v‖‖ ≤ 2 * ‖u - v‖ / ‖u‖`. -/
theorem norm_normalize_sub_le {n : ℕ} {u v : Qubits n} (hu : u ≠ 0) (hv : v ≠ 0) :
    ‖((‖u‖⁻¹ : ℝ) : ℂ) • u - ((‖v‖⁻¹ : ℝ) : ℂ) • v‖ ≤ 2 * ‖u - v‖ / ‖u‖ := by
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have h1 : ((‖u‖⁻¹ : ℝ) : ℂ) • u - ((‖v‖⁻¹ : ℝ) : ℂ) • v =
      ((‖u‖⁻¹ : ℝ) : ℂ) • (u - v) + (((‖u‖⁻¹ - ‖v‖⁻¹ : ℝ) : ℂ) • v) := by
    rw [smul_sub, Complex.ofReal_sub, sub_smul]; abel
  rw [h1]
  have ht1 : ‖((‖u‖⁻¹ : ℝ) : ℂ) • (u - v)‖ = ‖u - v‖ / ‖u‖ := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hu_pos),
      inv_mul_eq_div]
  have ht2 : ‖((‖u‖⁻¹ - ‖v‖⁻¹ : ℝ) : ℂ) • v‖ ≤ ‖u - v‖ / ‖u‖ := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    have hdiff : ‖u‖⁻¹ - ‖v‖⁻¹ = (‖v‖ - ‖u‖) / (‖u‖ * ‖v‖) := by
      field_simp [ne_of_gt hu_pos, ne_of_gt hv_pos]
    rw [hdiff, abs_div, abs_of_pos (mul_pos hu_pos hv_pos), div_mul_eq_mul_div,
      mul_div_mul_right _ _ (ne_of_gt hv_pos)]
    have hrev : |‖v‖ - ‖u‖| ≤ ‖u - v‖ := by
      rw [abs_sub_comm]; exact abs_norm_sub_norm_le u v
    exact div_le_div_of_nonneg_right hrev (le_of_lt hu_pos)
  calc
    ‖((‖u‖⁻¹ : ℝ) : ℂ) • (u - v) + ((‖u‖⁻¹ - ‖v‖⁻¹ : ℝ) : ℂ) • v‖
      ≤ ‖((‖u‖⁻¹ : ℝ) : ℂ) • (u - v)‖ + ‖((‖u‖⁻¹ - ‖v‖⁻¹ : ℝ) : ℂ) • v‖ := norm_add_le _ _
    _ ≤ ‖u - v‖ / ‖u‖ + ‖u - v‖ / ‖u‖ := by linarith
    _ = 2 * ‖u - v‖ / ‖u‖ := by ring

/-- Concrete polynomial state perturbation bound (`main.tex` line 1011):
comparing `polyTargetState n p` against `p_ε(x) = p((1 - ε) x)`. -/
theorem norm_polyTargetState_sub_le {n : ℕ} (p : ℂ[X]) (ε : ℝ)
    (hp : polyDiscreteNorm n p ≠ 0)
    (hpε : polyDiscreteNorm n (p.comp (C (((1 - ε : ℝ) : ℂ)) * X)) ≠ 0) :
    ‖polyTargetState n p - polyTargetState n (p.comp (C (((1 - ε : ℝ) : ℂ)) * X))‖ ≤
      2 / polyDiscreteNorm n p *
        Real.sqrt (∑ x : Fin n → Bool,
          ‖p.eval (dyadic x : ℂ) - p.eval (((1 - ε) * dyadic x : ℝ) : ℂ)‖ ^ 2) := by
  let q := p.comp (C (((1 - ε : ℝ) : ℂ)) * X)
  have hu : polyState n p ≠ 0 := fun h => hp (by rw [polyDiscreteNorm, h, norm_zero])
  have hv : polyState n q ≠ 0 := fun h => hpε (by rw [polyDiscreteNorm, h, norm_zero])
  have hle := norm_normalize_sub_le hu hv
  have hnorm_diff : ‖polyState n p - polyState n q‖ =
      Real.sqrt (∑ x : Fin n → Bool,
        ‖p.eval (dyadic x : ℂ) - p.eval (((1 - ε) * dyadic x : ℝ) : ℂ)‖ ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [PiLp.sub_apply, polyState_apply, polyState_apply]
    simp only [q, Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Complex.ofReal_mul]
  have h1 : 2 * ‖polyState n p - polyState n q‖ / ‖polyState n p‖ =
      2 / polyDiscreteNorm n p * ‖polyState n p - polyState n q‖ := by
    rw [polyDiscreteNorm]; ring
  rw [polyTargetState, polyTargetState]
  have hcast : ∀ r : ℝ, ((r⁻¹ : ℝ) : ℂ) = (r : ℂ)⁻¹ := fun r => Complex.ofReal_inv r
  rw [← hcast, ← hcast, polyDiscreteNorm, polyDiscreteNorm]
  calc
    ‖((‖polyState n p‖⁻¹ : ℝ) : ℂ) • polyState n p -
        ((‖polyState n q‖⁻¹ : ℝ) : ℂ) • polyState n q‖
      ≤ 2 * ‖polyState n p - polyState n q‖ / ‖polyState n p‖ := hle
    _ = 2 / polyDiscreteNorm n p *
        Real.sqrt (∑ x : Fin n → Bool,
          ‖p.eval (dyadic x : ℂ) - p.eval (((1 - ε) * dyadic x : ℝ) : ℂ)‖ ^ 2) := by
        rw [h1, hnorm_diff]

/-- Riemann-sum `L²` convergence of the success probability (`main.tex` lines 1002 & 1016)
via `TauCeti.intervalIntegral.tendsto_riemannSum_zero_one`:
`‖(β⁻¹ 2^{-n/2}) • ∑_{x ∈ B_n} p(x) |x⟩‖² → β⁻² ∫₀¹ |p(x)|² dx` as `n → ∞`. -/
theorem tendsto_successProb_polyState (p : ℂ[X]) :
    Filter.Tendsto
      (fun n : ℕ =>
        ‖(((scalingFactor p)⁻¹ * (Real.sqrt ((2 : ℝ) ^ n))⁻¹ : ℝ) : ℂ) • polyState n p‖ ^ 2)
      Filter.atTop
      (nhds ((scalingFactor p)⁻¹ ^ 2 * ∫ x in (0 : ℝ)..1, ‖p.eval (x : ℂ)‖ ^ 2)) := by
  let f : ℝ → ℝ := fun t => ‖p.eval (t : ℂ)‖ ^ 2
  have hcont : ContinuousOn f (Set.Icc (0 : ℝ) 1) := by
    have hpc : Continuous fun t : ℝ => p.eval (t : ℂ) :=
      p.continuous.comp Complex.continuous_ofReal
    exact (hpc.norm.pow 2).continuousOn
  have hriem := TauCeti.intervalIntegral.tendsto_riemannSum_zero_one hcont
  have htend_idx : Filter.Tendsto (fun n : ℕ => 2 ^ n - 1) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro b
    refine ⟨b + 1, fun n hn => ?_⟩
    have hlt : n < 2 ^ n := Nat.lt_two_pow_self
    omega
  have hsub := hriem.comp htend_idx
  have hscaled := hsub.const_mul ((scalingFactor p)⁻¹ ^ 2)
  refine hscaled.congr fun n => ?_
  dsimp only [Function.comp_apply, f]
  have hN1 : ((2 ^ n - 1 : ℕ) + 1 : ℕ) = 2 ^ n := by
    have hpos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    omega
  have hN1R : (((2 ^ n - 1 : ℕ) : ℝ) + 1) = (2 : ℝ) ^ n := by exact_mod_cast hN1
  rw [smul_eq_mul, hN1R, hN1]
  have hsum_eq : ∑ k ∈ Finset.range (2 ^ n), ‖p.eval (((k : ℝ) / (2 : ℝ) ^ n : ℝ) : ℂ)‖ ^ 2 =
      ∑ x : Fin n → Bool, ‖p.eval (dyadic x : ℂ)‖ ^ 2 := by
    rw [← Fin.sum_univ_eq_sum_range
      (fun k : ℕ => ‖p.eval (((k : ℝ) / (2 : ℝ) ^ n : ℝ) : ℂ)‖ ^ 2)]
    rw [← Equiv.sum_comp (bitstringEquivFin n).symm]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [dyadic_bitstringEquivFin_symm]
  rw [hsum_eq, ← polyDiscreteNorm_sq, norm_smul, Complex.norm_real, Real.norm_eq_abs,
    mul_pow, sq_abs, mul_pow, inv_pow, inv_pow, Real.sq_sqrt (by positivity), polyDiscreteNorm]
  ring

/-! ### Main Theorem (`thm:maintheorem`, `main.tex` lines 997–1018 & Informal Theorem 2) -/

/-- **Main Theorem (`thm:maintheorem`, `main.tex` lines 997–1018; Informal Theorem 2,
`main.tex` lines 148–154) — Logarithmic-Depth Quantum State Preparation of Polynomials**:
For every `n ≥ 1`, every nonzero degree-`d` complex polynomial `p : ℂ[X]` bounded by `1` on
`[-1, 1]` with `polyDiscreteNorm n p ≠ 0` (and scaling factor `β = scalingFactor p`), and every
accuracy parameter `ε > 0`, there exists a concrete quantum circuit
`C : LayeredCircuit ((2 * n + 10) + n)` using `2 * n + 10` ancilla qubits, depth
`≤ p.natDegree * (1022 * Nat.clog 2 n + 72 * Nat.log 2 (n + 3) + 36 * Nat.log 2 (2 * n + 7) + 969)`
`+ 2` (`O((d + 1) log n)`), and size `≤ p.natDegree * (781 * n + 1054) + n + 1` (`O((d + 1) n)`)
such that, setting `ψ := C.eval (zeroKet ((2 * n + 10) + n))` and
`φ := (stateProjIso (zeroKet (2 * n + 10)))† ψ` (the postselected ancilla-`0` state):
1. `φ = ((β⁻¹ * (√(2^n))⁻¹ : ℝ) : ℂ) • polyState n p`;
2. the success probability `Cslib.Quantum.measureProb ψ (ancZeroEvent (2 * n + 10) n)` equals
   `‖((β⁻¹ * (√(2^n))⁻¹ : ℝ) : ℂ) • polyState n p‖ ^ 2`;
3. normalizing `φ` prepares `polyTargetState n p` **exactly** (hence within error `< ε` in
   two-norm);
4. as `n → ∞`, the success probability converges to `(1 / β²) ∫₀¹ |p(x)|² dx`. -/
theorem thm_maintheorem {n : ℕ} (hn : 1 ≤ n) (p : ℂ[X]) (hp0 : p ≠ 0)
    (hbound : ∀ x ∈ Set.Icc (-1 : ℝ) 1, ‖p.eval (x : ℂ)‖ ≤ 1)
    (hpN : polyDiscreteNorm n p ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : LayeredCircuit ((2 * n + 10) + n),
      C.depth ≤ p.natDegree *
        (1022 * Nat.clog 2 n + 72 * Nat.log 2 (n + 3) + 36 * Nat.log 2 (2 * n + 7) + 969) + 2 ∧
      C.size ≤ p.natDegree * (781 * n + 1054) + n + 1 ∧
      let ψ := C.eval (zeroKet ((2 * n + 10) + n))
      let φ := ContinuousLinearMap.adjoint (stateProjIso (zeroKet (2 * n + 10))) ψ
      φ = (((scalingFactor p)⁻¹ * (Real.sqrt ((2 : ℝ) ^ n))⁻¹ : ℝ) : ℂ) • polyState n p ∧
      Cslib.Quantum.measureProb ψ (ancZeroEvent (2 * n + 10) n) =
        ‖(((scalingFactor p)⁻¹ * (Real.sqrt ((2 : ℝ) ^ n))⁻¹ : ℝ) : ℂ) • polyState n p‖ ^ 2 ∧
      0 < Cslib.Quantum.measureProb ψ (ancZeroEvent (2 * n + 10) n) ∧
      ‖polyTargetState n p‖ = 1 ∧
      ((‖φ‖⁻¹ : ℝ) : ℂ) • φ = polyTargetState n p ∧
      ‖((‖φ‖⁻¹ : ℝ) : ℂ) • φ - polyTargetState n p‖ < ε ∧
      Filter.Tendsto
        (fun m : ℕ =>
          ‖(((scalingFactor p)⁻¹ * (Real.sqrt ((2 : ℝ) ^ m))⁻¹ : ℝ) : ℂ) • polyState m p‖ ^ 2)
        Filter.atTop
        (nhds ((scalingFactor p)⁻¹ ^ 2 * ∫ x in (0 : ℝ)..1, ‖p.eval (x : ℂ)‖ ^ 2)) := by
  rcases cor_poly_positionOp_pue hn p hp0 hbound with ⟨G, hGd, hGs, hGPUE⟩
  let Htgt : LayeredCircuit ((2 * n + 10) + n) :=
    (hadamardCircuit n).mapWires (Fin.natAddEmb (2 * n + 10))
  let C : LayeredCircuit ((2 * n + 10) + n) := Htgt.append G
  rcases prop_hadamardCircuit n with ⟨hHd, hHs, hHeval⟩
  have hzero_split : zeroKet ((2 * n + 10) + n) =
      stateProjIso (zeroKet (2 * n + 10)) (zeroKet n) := by
    rw [zeroKet_eq_ket, zeroKet_eq_ket, zeroKet_eq_ket, stateProjIso_ket]
    congr 1; ext q
    by_cases hq : q.val < 2 * n + 10
    · have : q = Fin.castAdd n ⟨q.val, hq⟩ := Fin.ext rfl; rw [this, Fin.append_left]
    · have : q = Fin.natAdd (2 * n + 10) ⟨q.val - (2 * n + 10), by omega⟩ :=
        Fin.ext (by simp; omega)
      rw [this, Fin.append_right]
  have hφ : ContinuousLinearMap.adjoint (stateProjIso (zeroKet (2 * n + 10)))
      (C.eval (zeroKet ((2 * n + 10) + n))) =
      (((scalingFactor p)⁻¹ * (Real.sqrt ((2 : ℝ) ^ n))⁻¹ : ℝ) : ℂ) • polyState n p := by
    rw [LayeredCircuit.eval_append, hzero_split, eval_mapWires_natAdd_stateProjIso, hHeval]
    have hcomp := congrArg (fun T : Qubits n →L[ℂ] Qubits n => T (uniformSuperposition n))
      hGPUE.2.2.2
    simp only [ContinuousLinearMap.comp_apply, LayeredCircuit.toCLM_apply] at hcomp
    rw [hcomp, smul_apply, uniformSuperposition, map_smul, map_sum]
    have hsum : ∑ x : Fin n → Bool,
        Polynomial.aeval (matrixToCLM (positionOp n)) p (ket x) = polyState n p := by
      unfold polyState
      refine Finset.sum_congr rfl fun x _ =>
        aeval_apply_ket_of_eigenvector matrixToCLM_positionOp_ket p x
    rw [hsum, smul_smul, ← Complex.ofReal_inv, ← Complex.ofReal_mul]
  have hβ_pos : 0 < scalingFactor p := lt_of_lt_of_le zero_lt_one (one_le_scalingFactor hp0)
  have hsq_pos : 0 < Real.sqrt ((2 : ℝ) ^ n) := Real.sqrt_pos.mpr (by positivity)
  have hc_pos : 0 < (scalingFactor p)⁻¹ * (Real.sqrt ((2 : ℝ) ^ n))⁻¹ :=
    mul_pos (inv_pos.mpr hβ_pos) (inv_pos.mpr hsq_pos)
  have hnorm_eq : ((‖(((scalingFactor p)⁻¹ * (Real.sqrt ((2 : ℝ) ^ n))⁻¹ : ℝ) : ℂ) •
      polyState n p‖⁻¹ : ℝ) : ℂ) •
      ((((scalingFactor p)⁻¹ * (Real.sqrt ((2 : ℝ) ^ n))⁻¹ : ℝ) : ℂ) • polyState n p) =
      polyTargetState n p := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc_pos, smul_smul,
      ← Complex.ofReal_mul, mul_inv, polyTargetState, polyDiscreteNorm, ← Complex.ofReal_inv]
    congr 1; congr 1
    field_simp [ne_of_gt hc_pos]
  have hprob_pos : 0 < ‖(((scalingFactor p)⁻¹ * (Real.sqrt ((2 : ℝ) ^ n))⁻¹ : ℝ) : ℂ) •
      polyState n p‖ ^ 2 := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc_pos]
    have hpn_pos : 0 < ‖polyState n p‖ :=
      lt_of_le_of_ne (norm_nonneg _) (Ne.symm (by simpa [polyDiscreteNorm] using hpN))
    exact sq_pos_of_pos (mul_pos hc_pos hpn_pos)
  refine ⟨C, ?_, ?_, hφ, ?_, ?_, norm_polyTargetState hpN, ?_, ?_,
    tendsto_successProb_polyState p⟩
  · simp only [C, Htgt, LayeredCircuit.depth_append, LayeredCircuit.depth_mapWires]; omega
  · simp only [C, Htgt, LayeredCircuit.size_append, LayeredCircuit.size_mapWires]; omega
  · rw [measureProb_ancZeroEvent, hφ]
  · rw [measureProb_ancZeroEvent, hφ]; exact hprob_pos
  · rw [hφ]; exact hnorm_eq
  · rw [hφ, hnorm_eq, sub_self, norm_zero]; exact hε

/-! ### Appendix C Counterexample Witnesses (`## Formalization Notes`) & Non-Degenerate Witness -/

/-- Counterexample witness (`main.tex` line 976): `p(L_n) ≠ ∑_{x ∈ B_n} p(x) |x⟩⟨x|` because
`L_n = (1 - 2^{-n})⁻¹ X_n`. For `n = 1` and `p = X`, `L_1 |1⟩ = 1 • |1⟩` whereas
`X_1 |1⟩ = (1/2) • |1⟩`. -/
theorem linearOp_poly_ne_positionOp_poly :
    Polynomial.aeval (matrixToCLM (linearOp 1)) (X : ℂ[X]) ≠
      Polynomial.aeval (matrixToCLM (positionOp 1)) (X : ℂ[X]) := by
  intro heq
  have h1 := congrArg
    (fun T : Qubits 1 →L[ℂ] Qubits 1 => (T (ket (oneHot (0 : Fin 1)))).ofLp (oneHot (0 : Fin 1)))
    heq
  simp only [Polynomial.aeval_X, matrixToCLM_linearOp_ket, matrixToCLM_positionOp_ket,
    PiLp.smul_apply, smul_eq_mul, ket_apply, ↓reduceIte, mul_one] at h1
  rw [dyadic_oneHot (0 : Fin 1)] at h1
  norm_num at h1

/-- Counterexample witness (`main.tex` line 1002): replacing `|p(x)|²` by `p(x)²` in the limit of
the success probability fails for complex polynomials. For `p = C Complex.I`,
`∫₀¹ p(x)² dx = -1 ≠ 1 = ∫₀¹ |p(x)|² dx`. -/
theorem success_prob_limit_complex_sq_counterexample :
    (∫ x in (0 : ℝ)..1, ((C Complex.I).eval (x : ℂ)) ^ 2) = (-1 : ℂ) ∧
      (∫ x in (0 : ℝ)..1, ‖(C Complex.I).eval (x : ℂ)‖ ^ 2) = (1 : ℝ) := by
  constructor
  · simp [intervalIntegral.integral_const]
  · simp [intervalIntegral.integral_const]

/-- Counterexample witness (`main.tex` lines 968 & 997): bounding `|p(x)| ≤ 1` on `[0, 1]` alone
does not imply `|p(x)| ≤ 1` on `[-1, 1]` as required by the GQET scaling factor `β`
(`Definition 3`, `main.tex` line 409). For `p = 2 X - 1`, `|p(x)| ≤ 1` on `[0, 1]`, yet
`‖p(-1)‖ = 3 > 1`. -/
theorem unit_interval_bound_not_implies_neg_one_one :
    let p : ℂ[X] := 2 * X - 1
    (∀ x ∈ Set.Icc (0 : ℝ) 1, ‖p.eval (x : ℂ)‖ ≤ 1) ∧
      1 < ‖p.eval ((-1 : ℝ) : ℂ)‖ := by
  intro p
  constructor
  · intro x hx
    have hval : p.eval (x : ℂ) = ((2 * x - 1 : ℝ) : ℂ) := by
      simp [p]
    rw [hval, Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> linarith [hx.1, hx.2]
  · have hval : p.eval ((-1 : ℝ) : ℂ) = ((-3 : ℝ) : ℂ) := by
      simp [p]; norm_num
    rw [hval, Complex.norm_real, Real.norm_eq_abs]
    norm_num

/-- Unconditional non-degenerate joint-hypothesis witness for `thm_maintheorem`:
for `n = 2` and the complex degree-`2` polynomial `p(x) = (1 / 4) (x + i x²)`, every hypothesis of
`thm_maintheorem` and `prop_appendixC_poly_linearOp` holds simultaneously, and the limiting
`L²` integral `∫₀¹ |p(x)|² dx` is strictly positive. -/
theorem witness_thm_maintheorem_nondegenerate :
    let p : ℂ[X] := C ((1 / 4 : ℝ) : ℂ) * (X + C Complex.I * X ^ 2)
    1 ≤ (2 : ℕ) ∧
      p ≠ 0 ∧
      p.natDegree = 2 ∧
      (∀ x ∈ Set.Icc (-1 : ℝ) 1, ‖p.eval (x : ℂ)‖ ≤ 1) ∧
      polyDiscreteNorm 2 p ≠ 0 ∧
      0 < ∫ x in (0 : ℝ)..1, ‖p.eval (x : ℂ)‖ ^ 2 := by
  intro p
  have heval : ∀ x : ℝ, p.eval (x : ℂ) =
      ((1 / 4 : ℝ) : ℂ) * ((x : ℂ) + Complex.I * (x : ℂ) ^ 2) := by
    intro x; simp [p]
  have hp1_ne : p.eval (1 : ℂ) ≠ 0 := by
    have h := heval 1
    rw [Complex.ofReal_one] at h
    rw [h]
    intro h0
    have hre := congrArg Complex.re h0
    simp at hre
  have hp0 : p ≠ 0 := fun h => hp1_ne (by simp [h])
  have hdeg : p.natDegree = 2 := by
    have hle : p.natDegree ≤ 2 := by
      dsimp only [p]
      refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
      refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
      exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
    have hc2 : p.coeff 2 ≠ 0 := by
      dsimp only [p]
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_add, Polynomial.coeff_X,
        Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      norm_num
    have hge : 2 ≤ p.natDegree := Polynomial.le_natDegree_of_ne_zero hc2
    omega
  have hbound : ∀ x ∈ Set.Icc (-1 : ℝ) 1, ‖p.eval (x : ℂ)‖ ≤ 1 := by
    intro x hx
    rw [heval x, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]
    have habs : |x| ≤ 1 := abs_le.mpr hx
    have htri : ‖(x : ℂ) + Complex.I * (x : ℂ) ^ 2‖ ≤ 2 := by
      calc ‖(x : ℂ) + Complex.I * (x : ℂ) ^ 2‖
          ≤ ‖(x : ℂ)‖ + ‖Complex.I * (x : ℂ) ^ 2‖ := norm_add_le _ _
        _ = |x| + |x| ^ 2 := by
            rw [norm_mul, Complex.norm_I, one_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
        _ ≤ 1 + 1 ^ 2 := by nlinarith [abs_nonneg x]
        _ = 2 := by norm_num
    linarith
  have hN_ne : polyDiscreteNorm 2 p ≠ 0 := by
    intro h0
    have hsq : polyDiscreteNorm 2 p ^ 2 = 0 := by rw [h0]; ring
    rw [polyDiscreteNorm_sq] at hsq
    let x1 : Fin 2 → Bool := oneHot (0 : Fin 2)
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg
      (fun x _ => sq_nonneg ‖p.eval (dyadic x : ℂ)‖)).mp hsq x1 (Finset.mem_univ _)
    have hd : dyadic x1 = (1 : ℝ) / 2 := by
      dsimp only [x1]; rw [dyadic_oneHot]; norm_num
    rw [hd] at hterm
    have hev0 : p.eval (((1 : ℝ) / 2 : ℝ) : ℂ) = 0 :=
      norm_eq_zero.mp (sq_eq_zero_iff.mp hterm)
    rw [heval] at hev0
    have hre := congrArg Complex.re hev0
    simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, sq, zero_mul, sub_zero, Complex.zero_re] at hre
    norm_num at hre
  have hint_pos : 0 < ∫ x in (0 : ℝ)..1, ‖p.eval (x : ℂ)‖ ^ 2 := by
    have hcont : ContinuousOn (fun x : ℝ => ‖p.eval (x : ℂ)‖ ^ 2) (Set.Icc (0 : ℝ) 1) :=
      ((p.continuous.comp Complex.continuous_ofReal).norm.pow 2).continuousOn
    refine intervalIntegral.integral_pos (by norm_num) hcont
      (fun x _ => sq_nonneg _) ⟨1, by norm_num, ?_⟩
    exact sq_pos_of_pos (norm_pos_iff.mpr (by simpa using hp1_ne))
  exact ⟨by omega, hp0, hdeg, hbound, hN_ne, hint_pos⟩

end

end Papers.arxiv_2603_16527
