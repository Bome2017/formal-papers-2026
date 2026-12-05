module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chengshen Gao, Yongzhen Xu, Shenggen Zheng,
   Lvzhou Li, "Quantum Speedups for Testing Similar Means", arXiv:2608.00741,
   https://arxiv.org/abs/2608.00741. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_00741.CayleyMeanEstimation
public import Papers.arxiv_2608_00741.QuantileSearch

import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantum Mean Estimation (Lemma 2.5, Kothari–O'Donnell Theorem 1.1)

This module proves **Lemma 2.5** (`lem: mean estimation`, Theorem 1.1 of Kothari–O'Donnell,
STOC 2023) of Gao–Xu–Zheng–Li, *"Quantum Speedups for Testing Similar Means"* (`arXiv:2608.00741`),
unconditionally under standard Lean axioms, by composing the four stages of the Kothari–O'Donnell
estimator and boosting with `median_boost_circuit`:

1. **Stage 1 (`sampleOnceCircuit`)**: draw a single pivot sample `ω₁ ~ p` in 1 query
   (`Y = X - X ω₁`).
2. **Stage 2 (`quantum_quantile_search`)**: find a truncation threshold `q ≥ 0` in `O(1/ε)` queries
   with tail probability `≤ (ε / 100)²` and `q ≤ 192 * T_Q * σ`.
3. **Stage 3 (`exists_variance_scale_qae`)**: estimate `E[(Ytrunc / q)²]` by a single call to
   `quantum_amplitude_estimation` (`t = 400 * T_Q`) via `exists_subst_tensor_post`, yielding a
   scale `s > 0` with `E[Ytrunc²] ≤ 2 s²` and `s ≤ 6 σ`.
4. **Stage 4 (`cayley_iterative_mean_estimation`)**: halve the estimation error to `(2 / 5) σ ε`
   in `O(1/ε)` queries, then boost total failure probability `≤ 1/4` to `≤ δ` via
   `median_boost_circuit` in `O(log(1/δ) / ε)` queries.
-/

public section

namespace Papers.arxiv_2608_00741

open scoped BigOperators ComplexConjugate
open Cslib.Quantum Cslib.Probability.PMF

/-! ### Stage 1: Single-Query Classical Sampling from a Purified Oracle -/

/-- A 1-query circuit preparing `U |init⟩` and leaving the oracle mode in `.fwd`, so measuring the
first register produces a classical sample `ω ~ p` for any `IsPurifiedOracle p init U`. -/
private noncomputable def sampleOnceCircuit {Ω G : Type} [Fintype Ω] [DecidableEq Ω]
    [Fintype G] [DecidableEq G] (init : Ω × G) : QuantumOracleCircuit (Ω × G) Unit :=
  { queries := 1
    init := ket (init, OracleMode.fwd, ())
    init_norm := norm_ket _
    step := fun _ ↦ LinearIsometryEquiv.refl ℂ _
    final := LinearIsometryEquiv.refl ℂ _ }

private theorem sampleOnceCircuit_map {Ω G : Type} [Fintype Ω] [DecidableEq Ω]
    [Fintype G] [DecidableEq G] {p : PMF Ω} {init : Ω × G}
    {U : EuclideanSpace ℂ (Ω × G) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Ω × G)}
    (hU : IsPurifiedOracle p init U) :
    ((sampleOnceCircuit init).outputDist U).map (fun x ↦ x.1.1) = p := by
  classical
  rcases isPurifiedOracle_iff.mp hU with ⟨φ, hφ_norm, hU_eq⟩
  have hrun : (sampleOnceCircuit init).run U =
    prodState (U (ket init)) (ket (OracleMode.fwd, ())) := by
    have hq1 : (sampleOnceCircuit init).queries = 0 + 1 := rfl
    have hle1 : 0 + 1 ≤ (sampleOnceCircuit init).queries := le_of_eq hq1.symm
    rw [QuantumOracleCircuit.run_eq,
      QuantumOracleCircuit.runPrefix_congr _ U hq1 le_rfl hle1,
      QuantumOracleCircuit.runPrefix_succ, QuantumOracleCircuit.runPrefix_zero]
    change oracleCall U (ket (init, OracleMode.fwd, ())) = _
    rw [← prodState_ket, oracleCall_prodState_ket]
  have hcoord : ∀ ω g, (U (ket init)).ofLp (ω, g) =
      ((Real.sqrt (p ω).toReal : ℝ) : ℂ) * (φ ω).ofLp g := fun ω g ↦ by
    rw [hU_eq, ofLp_sum, Finset.sum_eq_single ω]
    · simp [prodState_apply, ket_apply]
    · intro ω' _ hne; simp [prodState_apply, ket_apply, hne.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  ext ω
  rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single ω]
  · simp only [Fintype.sum_unique, ite_true]
    have hsum_m : ∀ g : G, ∑ m : OracleMode,
        (sampleOnceCircuit init).outputDist U ((ω, g), m, ()) =
        ENNReal.ofReal ((p ω).toReal * ‖(φ ω).ofLp g‖ ^ 2) := fun g ↦ by
      rw [Finset.sum_eq_single OracleMode.fwd]
      · rw [QuantumOracleCircuit.outputDist_apply, hrun, prodState_apply, ket_apply,
          ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
          mul_one, hcoord ω g, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
          Real.sq_sqrt ENNReal.toReal_nonneg]
      · intro m _ hm
        rw [QuantumOracleCircuit.outputDist_apply, hrun, prodState_apply, ket_apply]
        simp [hm]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hsum_m, ← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg
      (sq_nonneg _)), ← Finset.mul_sum]
    have hφ1 := congrArg (· ^ 2) (hφ_norm ω)
    rw [EuclideanSpace.norm_sq_eq, one_pow] at hφ1
    rw [hφ1, mul_one, ENNReal.ofReal_toReal (PMF.apply_ne_top p ω)]
  · intro ω' _ hne
    exact Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦
      Finset.sum_eq_zero fun _ _ ↦ by simp [hne.symm]
  · intro h; exact absurd (Finset.mem_univ _) h

/-! ### Stage 3: Variance-Scale Quantum Amplitude Estimation -/

/-- Two-dimensional real rotation on `EuclideanSpace ℂ Bool` mapping
`ket false ↦ r • ket false + s • ket true` for `r² + s² = 1`. -/
private noncomputable def rotBool (r s : ℝ) (hrs : r ^ 2 + s ^ 2 = 1) :
    EuclideanSpace ℂ Bool ≃ₗᵢ[ℂ] EuclideanSpace ℂ Bool :=
  let fwd (a b : ℝ) (φ : EuclideanSpace ℂ Bool) : EuclideanSpace ℂ Bool :=
    WithLp.toLp 2 fun x ↦
      match x with
      | false => (a : ℂ) * φ.ofLp false - (b : ℂ) * φ.ofLp true
      | true => (b : ℂ) * φ.ofLp false + (a : ℂ) * φ.ofLp true
  have hcomp : ∀ a b : ℝ, a ^ 2 + b ^ 2 = 1 → ∀ φ, fwd a (-b) (fwd a b φ) = φ := by
    intro a b hab φ
    have habC : (a : ℂ) ^ 2 + (b : ℂ) ^ 2 = 1 := by exact_mod_cast hab
    ext x
    cases x
    · change (a : ℂ) * ((a : ℂ) * φ.ofLp false - (b : ℂ) * φ.ofLp true) -
        ((-b : ℝ) : ℂ) * ((b : ℂ) * φ.ofLp false + (a : ℂ) * φ.ofLp true) = φ.ofLp false
      push_cast
      calc _ = ((a : ℂ) ^ 2 + (b : ℂ) ^ 2) * φ.ofLp false := by ring
        _ = φ.ofLp false := by rw [habC, one_mul]
    · change ((-b : ℝ) : ℂ) * ((a : ℂ) * φ.ofLp false - (b : ℂ) * φ.ofLp true) +
        (a : ℂ) * ((b : ℂ) * φ.ofLp false + (a : ℂ) * φ.ofLp true) = φ.ofLp true
      push_cast
      calc _ = ((a : ℂ) ^ 2 + (b : ℂ) ^ 2) * φ.ofLp true := by ring
        _ = φ.ofLp true := by rw [habC, one_mul]
  { toFun := fwd r s
    map_add' := fun φ ψ ↦ by ext x; cases x <;> simp only [fwd, PiLp.add_apply] <;> ring
    map_smul' := fun c φ ↦ by
      ext x; cases x <;> simp only [fwd, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply] <;> ring
    invFun := fwd r (-s)
    left_inv := hcomp r s hrs
    right_inv := fun φ ↦ by
      have hrs' : r ^ 2 + (-s) ^ 2 = 1 := by linarith
      simpa [neg_neg] using hcomp r (-s) hrs' φ
    norm_map' := fun φ ↦ by
      change ‖fwd r s φ‖ = ‖φ‖
      have hsq : ‖fwd r s φ‖ ^ 2 = ‖φ‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_bool,
          Fintype.sum_bool]
        have ha := norm_sub_sq (𝕜 := ℂ) ((r : ℂ) * φ.ofLp false) ((s : ℂ) * φ.ofLp true)
        have hb := norm_add_sq (𝕜 := ℂ) ((s : ℂ) * φ.ofLp false) ((r : ℂ) * φ.ofLp true)
        have hre1 : RCLike.re (inner ℂ ((r : ℂ) * φ.ofLp false) ((s : ℂ) * φ.ofLp true)) =
            r * s * RCLike.re (inner ℂ (φ.ofLp false) (φ.ofLp true)) := by
          change ((s : ℂ) * φ.ofLp true * (starRingEnd ℂ) ((r : ℂ) * φ.ofLp false)).re =
            r * s * (φ.ofLp true * (starRingEnd ℂ) (φ.ofLp false)).re
          rw [map_mul, Complex.conj_ofReal]
          have h1 : (s : ℂ) * φ.ofLp true * ((r : ℂ) * (starRingEnd ℂ) (φ.ofLp false)) =
              ((r * s : ℝ) : ℂ) * (φ.ofLp true * (starRingEnd ℂ) (φ.ofLp false)) := by
            push_cast; ring
          rw [h1, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        have hre2 : RCLike.re (inner ℂ ((s : ℂ) * φ.ofLp false) ((r : ℂ) * φ.ofLp true)) =
            r * s * RCLike.re (inner ℂ (φ.ofLp false) (φ.ofLp true)) := by
          change ((r : ℂ) * φ.ofLp true * (starRingEnd ℂ) ((s : ℂ) * φ.ofLp false)).re =
            r * s * (φ.ofLp true * (starRingEnd ℂ) (φ.ofLp false)).re
          rw [map_mul, Complex.conj_ofReal]
          have h1 : (r : ℂ) * φ.ofLp true * ((s : ℂ) * (starRingEnd ℂ) (φ.ofLp false)) =
              ((r * s : ℝ) : ℂ) * (φ.ofLp true * (starRingEnd ℂ) (φ.ofLp false)) := by
            push_cast; ring
          rw [h1, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs] at ha hb
        rw [hre1] at ha
        rw [hre2] at hb
        change ‖(s : ℂ) * φ.ofLp false + (r : ℂ) * φ.ofLp true‖ ^ 2 +
            ‖(r : ℂ) * φ.ofLp false - (s : ℂ) * φ.ofLp true‖ ^ 2 = _
        have hsum : ‖(s : ℂ) * φ.ofLp false + (r : ℂ) * φ.ofLp true‖ ^ 2 +
            ‖(r : ℂ) * φ.ofLp false - (s : ℂ) * φ.ofLp true‖ ^ 2 =
            (r ^ 2 + s ^ 2) * (‖φ.ofLp true‖ ^ 2 + ‖φ.ofLp false‖ ^ 2) := by
          rw [ha, hb]; ring
        rw [hsum, hrs, one_mul]
      nlinarith [norm_nonneg (fwd r s φ), norm_nonneg φ] }

/-- **Stage 3 (Variance-scale QAE)**: given a bounded random variable `|Ytrunc ω| ≤ q` (`0 < q`) and
precision parameter `t ≥ 1`, produces a circuit making at most `832 * t` queries to `U` whose
positive scale estimate `s > 0` satisfies, with failure probability at most `1 / 16`, BOTH
`rvSecondMoment p Ytrunc ≤ 2 * s ^ 2` AND `s ^ 2 ≤ 2 * rvSecondMoment p Ytrunc + 4 * (q / t) ^ 2`.
-/
theorem exists_variance_scale_qae {Ω G : Type} [Fintype Ω] [DecidableEq Ω]
    [Fintype G] [DecidableEq G] (init : Ω × G) (Ytrunc : Ω → ℝ)
    {q : ℝ} (hq : 0 < q) (hYtrunc : ∀ ω, |Ytrunc ω| ≤ q) (t : ℕ) (ht : 1 ≤ t) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
      (C : QuantumOracleCircuit (Ω × G) W) (s : (Ω × G) × OracleMode × W → ℝ),
      C.queries ≤ 832 * t ∧
      (∀ z, 0 < s z) ∧
      ∀ (p : PMF Ω) (U : EuclideanSpace ℂ (Ω × G) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Ω × G)),
        IsPurifiedOracle p init U →
        ((C.outputDist U).toOuterMeasure
          {z | ¬ (rvSecondMoment p Ytrunc ≤ 2 * (s z) ^ 2 ∧
            (s z) ^ 2 ≤ 2 * rvSecondMoment p Ytrunc + 4 * (q / (t : ℝ)) ^ 2)}).toReal ≤ 1 / 16 := by
  classical
  let s_amp (ω : Ω) : ℝ := |Ytrunc ω| / q
  have hs_le1 : ∀ ω, s_amp ω ^ 2 ≤ 1 := fun ω ↦ by
    dsimp [s_amp]
    rw [div_pow, div_le_one (sq_pos_of_pos hq)]
    exact pow_le_pow_left₀ (abs_nonneg _) (hYtrunc ω) 2
  let r_amp (ω : Ω) : ℝ := Real.sqrt (1 - s_amp ω ^ 2)
  have hrs : ∀ ω, r_amp ω ^ 2 + s_amp ω ^ 2 = 1 := fun ω ↦ by
    dsimp [r_amp]; rw [Real.sq_sqrt (by linarith [hs_le1 ω])]; ring
  let R : EuclideanSpace ℂ ((Ω × G) × Bool) ≃ₗᵢ[ℂ] EuclideanSpace ℂ ((Ω × G) × Bool) :=
    ctrlUnitary fun (x : Ω × G) ↦ rotBool (r_amp x.1) (s_amp x.1) (hrs x.1)
  let P_true : EuclideanSpace ℂ ((Ω × G) × Bool) →L[ℂ] EuclideanSpace ℂ ((Ω × G) × Bool) :=
    predProj (fun x : (Ω × G) × Bool ↦ x.2)
  have hP_true : IsOrthogonalProj P_true := isOrthogonalProj_predProj _
  obtain ⟨Wq, hFq, hDq, Cq, est_a, hqq, hest_a_bounds, hqae⟩ :=
    quantum_amplitude_estimation (init, false) P_true hP_true t ht
      (δ := 1 / 16) (by norm_num) (by norm_num)
  let _ : Fintype Wq := hFq
  let _ : DecidableEq Wq := hDq
  obtain ⟨C, hqC, houtC⟩ := QuantumOracleCircuit.exists_subst_tensor_post Cq R
  let e_inv : ((Ω × G) × OracleMode × (Bool × Wq)) → ((Ω × G) × Bool) × OracleMode × Wq :=
    fun ⟨x, m, ⟨b, w⟩⟩ ↦ ((x, b), m, w)
  let s_est : (Ω × G) × OracleMode × (Bool × Wq) → ℝ := fun z ↦
    q * Real.sqrt (est_a (e_inv z) + 2 / (t : ℝ) ^ 2)
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr (by omega)
  have hqueries : C.queries ≤ 832 * t := by
    rw [hqC]
    have hlog16 : Real.log (1 / (1 / 16 : ℝ)) < 25 / 9 := by
      rw [one_div_one_div]
      have h2_lt : (2 : ℝ) < Real.exp (25 / 36) := by
        have hsum := Real.sum_le_exp_of_nonneg (x := (25 / 36 : ℝ)) (by norm_num) 5
        have hnum : (2 : ℝ) < ∑ i ∈ Finset.range 5, (25 / 36 : ℝ) ^ i / (i.factorial : ℝ) := by
          simp [Finset.sum_range_succ, Nat.factorial]
          norm_num
        linarith
      have h16 : (16 : ℝ) < Real.exp (25 / 9) := by
        have hpow : (2 : ℝ) ^ (4 : ℕ) < (Real.exp (25 / 36)) ^ (4 : ℕ) :=
          pow_lt_pow_left₀ h2_lt (by norm_num) (by norm_num)
        rw [← Real.exp_nat_mul] at hpow
        have heq1 : (2 : ℝ) ^ (4 : ℕ) = 16 := by norm_num
        have heq2 : (4 : ℕ) * (25 / 36 : ℝ) = 25 / 9 := by norm_num
        rw [heq1, heq2] at hpow
        exact hpow
      exact (Real.log_lt_iff_lt_exp (by norm_num)).mpr h16
    have hceil : Nat.ceil (9 * Real.log (1 / (1 / 16 : ℝ))) ≤ 25 :=
      Nat.ceil_le.mpr (by linarith)
    exact hqq.trans (by
      have h1 : Nat.ceil (9 * Real.log (1 / (1 / 16 : ℝ))) + 1 ≤ 26 := by omega
      have h2 := Nat.mul_le_mul_left (32 * t) h1
      linarith)
  refine ⟨Bool × Wq, inferInstance, inferInstance, C, s_est, hqueries, fun z ↦ ?_, fun p U hU ↦ ?_⟩
  · have hnn := (hest_a_bounds (e_inv z)).1
    exact mul_pos hq (Real.sqrt_pos.mpr (by positivity))
  · let A := (tensorUnitary U (LinearIsometryEquiv.refl ℂ (EuclideanSpace ℂ Bool))).trans R
    -- Compute `a = ‖P_true (A |init, false⟩)‖² = rvSecondMoment p Ytrunc / q²`
    rcases isPurifiedOracle_iff.mp hU with ⟨φ, hφ_norm, hU_eq⟩
    have hslice_sq : ∀ ω : Ω, ∑ g : G, ‖(U (ket init)).ofLp (ω, g)‖ ^ 2 = (p ω).toReal := by
      intro ω
      have hcoord : ∀ g : G, (U (ket init)).ofLp (ω, g) =
          ((Real.sqrt (p ω).toReal : ℝ) : ℂ) * (φ ω).ofLp g := fun g ↦ by
        rw [hU_eq, ofLp_sum, Finset.sum_eq_single ω]
        · simp [prodState_apply, ket_apply]
        · intro ω' _ hne; simp [prodState_apply, ket_apply, hne.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
      have h1 := congrArg (· ^ 2) (hφ_norm ω)
      rw [EuclideanSpace.norm_sq_eq, one_pow] at h1
      calc ∑ g : G, ‖(U (ket init)).ofLp (ω, g)‖ ^ 2
          = ∑ g : G, (p ω).toReal * ‖(φ ω).ofLp g‖ ^ 2 := by
            refine Finset.sum_congr rfl fun g _ ↦ ?_
            rw [hcoord g, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
              Real.sq_sqrt ENNReal.toReal_nonneg]
        _ = (p ω).toReal * ∑ g : G, ‖(φ ω).ofLp g‖ ^ 2 := (Finset.mul_sum _ _ _).symm
        _ = (p ω).toReal := by rw [h1, mul_one]
    have ha_eq : ‖P_true (A (ket (init, false)))‖ ^ 2 = rvSecondMoment p Ytrunc / q ^ 2 := by
      have hA_apply : A (ket (init, false)) =
          R (prodState (U (ket init)) (ket false)) := by
        simp only [A, LinearIsometryEquiv.trans_apply, ← prodState_ket, tensorUnitary_prodState,
          LinearIsometryEquiv.coe_refl, id_eq]
      have hR_coord : ∀ (ω : Ω) (g : G),
          (R (prodState (U (ket init)) (ket false))).ofLp ((ω, g), true) =
            (s_amp ω : ℂ) * (U (ket init)).ofLp (ω, g) := fun ω g ↦ by
        rw [← condState_apply,
          show R = ctrlUnitary (fun x : Ω × G ↦ rotBool (r_amp x.1) (s_amp x.1) (hrs x.1))
          from rfl, condState_ctrlUnitary]
        have hcond : condState (ω, g) (prodState (U (ket init)) (ket false)) =
            (U (ket init)).ofLp (ω, g) • ket false := by
          ext b; simp [condState_apply, prodState_apply]
        rw [hcond, map_smul, PiLp.smul_apply, smul_eq_mul]
        change (U (ket init)).ofLp (ω, g) *
          ((s_amp ω : ℂ) * (ket false).ofLp false + (r_amp ω : ℂ) * (ket false).ofLp true) = _
        simp [ket_apply]; ring
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
      simp_rw [Fintype.sum_bool, Fintype.sum_prod_type]
      have hfalse : ∀ ω g, ‖(P_true (A (ket (init, false)))).ofLp ((ω, g), false)‖ ^ 2 = 0 := by
        intro ω g; simp [P_true, predProj_apply]
      simp_rw [hfalse, add_zero]
      have htrue : ∀ ω : Ω, ∑ g : G,
          ‖(P_true (A (ket (init, false)))).ofLp ((ω, g), true)‖ ^ 2 =
          (p ω).toReal * (Ytrunc ω) ^ 2 / q ^ 2 := fun ω ↦ by
        have hterm : ∀ g : G, ‖(P_true (A (ket (init, false)))).ofLp ((ω, g), true)‖ ^ 2 =
            s_amp ω ^ 2 * ‖(U (ket init)).ofLp (ω, g)‖ ^ 2 := fun g ↦ by
          simp only [P_true, predProj_apply, ite_true, hA_apply, hR_coord ω g, norm_mul, mul_pow,
            Complex.norm_real, Real.norm_eq_abs, sq_abs]
        simp_rw [hterm, ← Finset.mul_sum, hslice_sq ω]
        dsimp [s_amp]
        rw [div_pow, sq_abs]; ring
      simp_rw [htrue, ← Finset.sum_div, rvSecondMoment_eq]
    -- Apply QAE guarantee for `A`
    have hqae_A := hqae A
    dsimp only at hqae_A
    rw [ha_eq] at hqae_A
    set a : ℝ := rvSecondMoment p Ytrunc / q ^ 2
    have ha0 : 0 ≤ a := div_nonneg (rvSecondMoment_nonneg p Ytrunc) (sq_nonneg q)
    have ha1 : a ≤ 1 := by
      rw [show a = ‖P_true (A (ket (init, false)))‖ ^ 2 from ha_eq.symm]
      have hle := norm_sq_proj_add_compl hP_true (A (ket (init, false)))
      rw [A.norm_map, norm_ket, one_pow] at hle
      nlinarith [sq_nonneg ‖A (ket (init, false)) - P_true (A (ket (init, false)))‖]
    have hfail_qae : ((Cq.outputDist A).toOuterMeasure
        {y | ¬ (|est_a y - a| ≤ Real.sqrt (a * (1 - a)) / (t : ℝ) + 1 / (t : ℝ) ^ 2)}).toReal ≤
        1 / 16 := by
      have hcompl := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl (Cq.outputDist A)
        {y | |est_a y - a| ≤ Real.sqrt (a * (1 - a)) / (t : ℝ) + 1 / (t : ℝ) ^ 2}
      have hset : {y | ¬ (|est_a y - a| ≤ Real.sqrt (a * (1 - a)) / (t : ℝ) + 1 / (t : ℝ) ^ 2)} =
          ({y | |est_a y - a| ≤ Real.sqrt (a * (1 - a)) / (t : ℝ) + 1 / (t : ℝ) ^ 2})ᶜ := rfl
      rw [hset]; linarith
    -- Pull back from `C.outputDist U = (Cq.outputDist A).map ...`
    rw [houtC U, pmf_map_toOuterMeasure_toReal]
    refine (Cslib.Probability.PMF.toOuterMeasure_toReal_mono (Cq.outputDist A) ?_).trans hfail_qae
    intro y hy hgood
    apply hy
    have he_eq : e_inv (y.1.1, y.2.1, (y.1.2, y.2.2)) = y := by
      rcases y with ⟨⟨_, _⟩, _, _⟩; rfl
    have hs_sq : (s_est (y.1.1, y.2.1, (y.1.2, y.2.2))) ^ 2 =
        q ^ 2 * (est_a y + 2 / (t : ℝ) ^ 2) := by
      simp only [s_est, he_eq, mul_pow]
      rw [Real.sq_sqrt (by linarith [(hest_a_bounds y).1,
        show (0 : ℝ) < 2 / (t : ℝ) ^ 2 by positivity])]
    have hhalf : 1 / (2 * (t : ℝ) ^ 2) = (1 / (t : ℝ) ^ 2) / 2 := by ring
    have hsqrt_le : Real.sqrt (a * (1 - a)) / (t : ℝ) ≤ a / 2 + 1 / (2 * (t : ℝ) ^ 2) := by
      have h1 : Real.sqrt (a * (1 - a)) ≤ Real.sqrt a :=
        Real.sqrt_le_sqrt (by nlinarith)
      have h2 : Real.sqrt a / (t : ℝ) ≤ a / 2 + 1 / (2 * (t : ℝ) ^ 2) := by
        have hsq : 0 ≤ (Real.sqrt a - 1 / (t : ℝ)) ^ 2 := sq_nonneg _
        rw [sub_sq, Real.sq_sqrt ha0, div_pow, one_pow] at hsq
        have hprod : 2 * Real.sqrt a * (1 / (t : ℝ)) = 2 * (Real.sqrt a / (t : ℝ)) := by ring
        linarith
      have h3 : Real.sqrt (a * (1 - a)) / (t : ℝ) ≤ Real.sqrt a / (t : ℝ) :=
        div_le_div_of_nonneg_right h1 ht_pos.le
      linarith
    have habs := abs_le.mp hgood
    have ht2_nn : (0 : ℝ) ≤ 1 / (t : ℝ) ^ 2 := by positivity
    have hlow : a ≤ 2 * (est_a y + 2 / (t : ℝ) ^ 2) := by
      have h2eq : 2 / (t : ℝ) ^ 2 = 2 * (1 / (t : ℝ) ^ 2) := by ring
      linarith
    have hhi : est_a y + 2 / (t : ℝ) ^ 2 ≤ 2 * a + 4 / (t : ℝ) ^ 2 := by
      have h2eq : 2 / (t : ℝ) ^ 2 = 2 * (1 / (t : ℝ) ^ 2) := by ring
      have h4eq : 4 / (t : ℝ) ^ 2 = 4 * (1 / (t : ℝ) ^ 2) := by ring
      linarith
    have hM2_eq : rvSecondMoment p Ytrunc = q ^ 2 * a := by
      dsimp [a]; field_simp
    rw [hs_sq, hM2_eq]
    constructor
    · nlinarith [sq_pos_of_pos hq]
    · have hmul := mul_le_mul_of_nonneg_left hhi (sq_nonneg q)
      have hrew : q ^ 2 * (2 * a + 4 / (t : ℝ) ^ 2) =
          2 * (q ^ 2 * a) + 4 * (q / (t : ℝ)) ^ 2 := by rw [div_pow]; ring
      linarith

/-! ### Stage 1–4 Single-Shot Composition and Lemma 2.5 (Quantum Mean Estimation) -/

/-- Single-shot Kothari–O'Donnell estimator: achieves error `≤ (1 / 2) * rvStd p X * ε` with
failure probability at most `1 / 4`, using at most `10^13 / ε` queries. -/
private theorem quantum_mean_estimation_single_shot {Ω G : Type} [Fintype Ω] [DecidableEq Ω]
    [Fintype G] [DecidableEq G] (init : Ω × G) (X : Ω → ℝ)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
      (C : QuantumOracleCircuit (Ω × G) W) (est : (Ω × G) × OracleMode × W → ℝ),
      (C.queries : ℝ) ≤ 10000000000000 / ε ∧
      ∀ (p : PMF Ω) (U : EuclideanSpace ℂ (Ω × G) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Ω × G)),
        IsPurifiedOracle p init U →
        ((C.outputDist U).toOuterMeasure
          {x | ¬ (rvMean p X - rvStd p X * ε / 2 ≤ est x ∧
            est x ≤ rvMean p X + rvStd p X * ε / 2)}).toReal ≤ 1 / 4 := by
  classical
  have : Nonempty (Ω × G) := ⟨init⟩
  -- Stage 1: sample `ω₁ ~ p` in 1 query
  let C₁ := sampleOnceCircuit init
  have hGood₁_fail : ∀ (p : PMF Ω) (U : EuclideanSpace ℂ (Ω × G) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Ω × G)),
      IsPurifiedOracle p init U →
      ((C₁.outputDist U).toOuterMeasure
        {x₁ | ¬ (|X x₁.1.1 - rvMean p X| ≤ 4 * rvStd p X)}).toReal ≤ 1 / 16 := by
    intro p U hU
    have hpush : ((C₁.outputDist U).toOuterMeasure
        {x₁ | ¬ (|X x₁.1.1 - rvMean p X| ≤ 4 * rvStd p X)}).toReal =
        (p.toOuterMeasure {ω | 4 * rvStd p X < |X ω - rvMean p X|}).toReal := by
      rw [← sampleOnceCircuit_map hU, pmf_map_toOuterMeasure_toReal]
      congr 2; ext x₁; simp [not_le]
    rw [hpush]
    by_cases hσ0 : rvStd p X = 0
    · rw [hσ0, mul_zero]
      have hvar0 : rvVar p X = 0 := by rw [← rvStd_sq, hσ0, zero_pow two_ne_zero]
      have hconst : ∀ ω ∈ p.support, X ω = rvMean p X := by
        intro ω hω
        rw [rvVar_eq] at hvar0
        have hterm0 : (p ω).toReal * (X ω - rvMean p X) ^ 2 = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
            mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)).mp hvar0 ω (Finset.mem_univ ω)
        have hp_pos : 0 < (p ω).toReal :=
          ENNReal.toReal_pos ((p.mem_support_iff ω).mp hω) (PMF.apply_ne_top p ω)
        rcases mul_eq_zero.mp hterm0 with h | h
        · linarith
        · linarith [sq_eq_zero_iff.mp h]
      have hz : (p.toOuterMeasure {ω | 0 < |X ω - rvMean p X|}).toReal = 0 := by
        rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
        refine Finset.sum_eq_zero fun ω _ ↦ ?_
        by_cases hmem : ω ∈ p.support
        · simp [hconst ω hmem]
        · have : p ω = 0 := by simpa [PMF.mem_support_iff] using hmem
          simp [this]
      rw [hz]; norm_num
    · have hσ_pos : 0 < rvStd p X := lt_of_le_of_ne (rvStd_nonneg p X) (Ne.symm hσ0)
      have hcheb := chebyshev_rv p X (t := 4 * rvStd p X) (by positivity)
      rw [← rvStd_sq p X] at hcheb
      have hsimp : rvStd p X ^ 2 / (4 * rvStd p X) ^ 2 = 1 / 16 := by
        field_simp; ring
      linarith
  -- Stage 2: for each `x₁`, run `quantum_quantile_search` on `Y ω := X ω - X x₁.1.1`
  let T₂_max : ℕ := Nat.ceil (2400000 / ε)
  have hstage2 : ∀ x₁ : (Ω × G) × OracleMode × Unit,
      ∃ (W₂ : Type) (_ : Fintype W₂) (C₂ : QuantumOracleCircuit (Ω × G) W₂)
        (q₂ : (Ω × G) × OracleMode × W₂ → ℝ),
        1 ≤ C₂.queries ∧ C₂.queries ≤ T₂_max ∧ (∀ x₂, 0 ≤ q₂ x₂) ∧
        ∀ (p : PMF Ω) (U : EuclideanSpace ℂ (Ω × G) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Ω × G)),
          IsPurifiedOracle p init U →
          |X x₁.1.1 - rvMean p X| ≤ 4 * rvStd p X →
          ((C₂.outputDist U).toOuterMeasure
            {x₂ | ¬ ((p.toOuterMeasure {ω | q₂ x₂ < |X ω - X x₁.1.1|}).toReal ≤ (ε / 100) ^ 2 ∧
              q₂ x₂ ≤ 192 * (C₂.queries : ℝ) * rvStd p X)}).toReal ≤ 3 / 64 := by
    intro x₁
    obtain ⟨W₂, hF₂, _, C₂, q₂, hq2_pos, hq2_ub, hq2_nn, hq2_spec⟩ :=
      quantum_quantile_search init (fun ω ↦ X ω - X x₁.1.1) hε0 hε1
    refine ⟨W₂, hF₂, C₂, q₂, hq2_pos, Nat.cast_le.mp (hq2_ub.trans (Nat.le_ceil _)), hq2_nn,
      fun p U hU hgood1 ↦ ?_⟩
    · have hM2 : rvSecondMoment p (fun ω ↦ X ω - X x₁.1.1) ≤ 17 * (rvStd p X) ^ 2 := by
        rw [rvSecondMoment_sub_const, ← rvStd_sq p X]
        have hsq : (rvMean p X - X x₁.1.1) ^ 2 ≤ (4 * rvStd p X) ^ 2 := by
          rw [← sq_abs, abs_sub_comm]
          exact pow_le_pow_left₀ (abs_nonneg _) hgood1 2
        nlinarith
      obtain ⟨hA, hB⟩ := hq2_spec p U hU
      have hB' := hB (rvStd p X) (rvStd_nonneg p X) hM2
      -- Union bound on `BadA ∪ BadB`
      have hsub : ((C₂.outputDist U).toOuterMeasure
          {x₂ | ¬ ((p.toOuterMeasure {ω | q₂ x₂ < |X ω - X x₁.1.1|}).toReal ≤ (ε / 100) ^ 2 ∧
            q₂ x₂ ≤ 192 * (C₂.queries : ℝ) * rvStd p X)}).toReal ≤
          ((C₂.outputDist U).toOuterMeasure
            {x₂ | (ε / 100) ^ 2 < (p.toOuterMeasure {ω | q₂ x₂ < |X ω -
              X x₁.1.1|}).toReal}).toReal +
          ((C₂.outputDist U).toOuterMeasure
            {x₂ | 192 * (C₂.queries : ℝ) * rvStd p X < q₂ x₂}).toReal := by
        let _ : Fintype W₂ := hF₂
        set A : Set ((Ω × G) × OracleMode × W₂) :=
          {x₂ | (ε / 100) ^ 2 < (p.toOuterMeasure {ω | q₂ x₂ < |X ω - X x₁.1.1|}).toReal}
        set B : Set ((Ω × G) × OracleMode × W₂) :=
          {x₂ | 192 * (C₂.queries : ℝ) * rvStd p X < q₂ x₂}
        have hinc : {x₂ | ¬ ((p.toOuterMeasure {ω | q₂ x₂ < |X ω - X x₁.1.1|}).toReal ≤
            (ε / 100) ^ 2 ∧ q₂ x₂ ≤ 192 * (C₂.queries : ℝ) * rvStd p X)} ⊆ A ∪ B := by
          intro x₂ hx₂
          simp only [Set.mem_ofPred_eq, not_and_or, not_le] at hx₂
          exact hx₂
        refine (Cslib.Probability.PMF.toOuterMeasure_toReal_mono (C₂.outputDist U) hinc).trans ?_
        rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal,
          Cslib.Probability.PMF.toOuterMeasure_apply_toReal,
          Cslib.Probability.PMF.toOuterMeasure_apply_toReal, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun x₂ _ ↦ ?_
        by_cases h1 : x₂ ∈ A <;> by_cases h2 : x₂ ∈ B <;> simp [h1, h2]
      linarith
  choose W₂fam hF₂fam C₂fam q₂fam hq₂pos hq₂le hq₂nn hprob₂ using hstage2
  let _ : ∀ x₁, Fintype (W₂fam x₁) := hF₂fam
  obtain ⟨W₁₂, hF₁₂, C₁₂, out₁₂, hq₁₂, hout₁₂⟩ :=
    QuantumOracleCircuit.exists_seq_var C₁ T₂_max W₂fam C₂fam hq₂le
  let _ : Fintype W₁₂ := hF₁₂
  -- Combined Stage 1+2 failure probability ≤ 1/16 + 3/64 = 7/64
  let Good₁₂ (p : PMF Ω) (z₁₂ : (Ω × G) × OracleMode × W₁₂) : Prop :=
    let x₁ := (out₁₂ z₁₂).1
    let x₂ := (out₁₂ z₁₂).2
    |X x₁.1.1 - rvMean p X| ≤ 4 * rvStd p X ∧
    (p.toOuterMeasure {ω | q₂fam x₁ x₂ < |X ω - X x₁.1.1|}).toReal ≤ (ε / 100) ^ 2 ∧
    q₂fam x₁ x₂ ≤ 192 * ((C₂fam x₁).queries : ℝ) * rvStd p X
  have hfail₁₂ : ∀ (p : PMF Ω) (U : EuclideanSpace ℂ (Ω × G) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Ω × G)),
      IsPurifiedOracle p init U →
      ((C₁₂.outputDist U).toOuterMeasure {z | ¬ Good₁₂ p z}).toReal ≤ 7 / 64 := by
    intro p U hU
    let Bad (w : Σ x₁ : (Ω × G) × OracleMode × Unit, (Ω × G) × OracleMode × W₂fam x₁) : Prop :=
      ¬ (|X w.1.1.1 - rvMean p X| ≤ 4 * rvStd p X ∧
        (p.toOuterMeasure {ω | q₂fam w.1 w.2 < |X ω - X w.1.1.1|}).toReal ≤ (ε / 100) ^ 2 ∧
        q₂fam w.1 w.2 ≤ 192 * ((C₂fam w.1).queries : ℝ) * rvStd p X)
    let Good₁ (x₁ : (Ω × G) × OracleMode × Unit) : Prop :=
      |X x₁.1.1 - rvMean p X| ≤ 4 * rvStd p X
    have hpush : ((C₁₂.outputDist U).toOuterMeasure {z | ¬ Good₁₂ p z}).toReal =
        (((C₁₂.outputDist U).map out₁₂).toOuterMeasure {w | Bad w}).toReal := by
      rw [pmf_map_toOuterMeasure_toReal]; rfl
    rw [hpush, hout₁₂ U]
    have h := pmf_sigmaBind_bad_le (C₁.outputDist U) (fun x₁ ↦ (C₂fam x₁).outputDist U)
      Good₁ Bad (by norm_num : (0 : ℝ) ≤ 3 / 64) (hGood₁_fail p U hU) fun x₁ hg ↦ by
        refine (Cslib.Probability.PMF.toOuterMeasure_toReal_mono _ ?_).trans (hprob₂ x₁ p U hU hg)
        intro x₂ hx₂ hgood2
        exact hx₂ ⟨hg, hgood2.1, hgood2.2⟩
    linarith
  -- Stage 3 + Stage 4 combined per outcome `z₁₂` of Stages 1+2!
  let T₃_max : ℕ := 832 * (400 * T₂_max)
  let K : ℕ := Nat.clog 2 (Nat.ceil (30 / ε))
  let T₄_max : ℕ := 65000000 * 2 ^ K
  have h2K_ge : 30 / ε ≤ (2 : ℝ) ^ K := by
    have h1 : Nat.ceil (30 / ε) ≤ 2 ^ K := Nat.le_pow_clog (by norm_num) _
    exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
  have h2K_le : (2 : ℝ) ^ K ≤ 62 / ε := by
    have hgt : 1 < Nat.ceil (30 / ε) := by
      have : (1 : ℝ) < 30 / ε := by rw [lt_div_iff₀ hε0]; linarith
      exact Nat.one_lt_cast.mp (this.trans_le (Nat.le_ceil _))
    have hK_pos : 1 ≤ K := Nat.clog_pos (by norm_num) hgt
    have hprev : 2 ^ (K - 1) < Nat.ceil (30 / ε) := by
      by_contra hle
      push Not at hle
      have hle' : K ≤ K - 1 := (Nat.clog_le_iff_le_pow (by norm_num)).mpr hle
      omega
    have h1 : 2 ^ K < 2 * Nat.ceil (30 / ε) := by
      have hpow : 2 ^ K = 2 * 2 ^ (K - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hK_pos, pow_succ']
      omega
    have h2 : (Nat.ceil (30 / ε) : ℝ) < 30 / ε + 1 := Nat.ceil_lt_add_one (by positivity)
    have h3 : (1 : ℝ) ≤ 1 / ε := (one_le_div hε0).mpr hε1.le
    have h1r : (2 : ℝ) ^ K < 2 * (Nat.ceil (30 / ε) : ℝ) := by exact_mod_cast h1
    have h62 : 2 * (30 / ε + 1 / ε) = 62 / ε := by ring
    linarith
  have hstage34 : ∀ z₁₂ : (Ω × G) × OracleMode × W₁₂,
      ∃ (W₃₄ : Type) (_ : Fintype W₃₄) (C₃₄ : QuantumOracleCircuit (Ω × G) W₃₄)
        (est₃₄ : (Ω × G) × OracleMode × W₃₄ → ℝ),
        C₃₄.queries ≤ T₃_max + T₄_max ∧
        ∀ (p : PMF Ω) (U : EuclideanSpace ℂ (Ω × G) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Ω × G)),
          IsPurifiedOracle p init U →
          Good₁₂ p z₁₂ →
          ((C₃₄.outputDist U).toOuterMeasure
            {z₃₄ | ¬ (rvMean p X - rvStd p X * ε / 2 ≤ est₃₄ z₃₄ ∧
              est₃₄ z₃₄ ≤ rvMean p X + rvStd p X * ε / 2)}).toReal ≤ 1 / 8 := by
    intro z₁₂
    let x₁ := (out₁₂ z₁₂).1
    let x₂ := (out₁₂ z₁₂).2
    let m₁ : ℝ := X x₁.1.1
    let Y : Ω → ℝ := fun ω ↦ X ω - m₁
    let q : ℝ := q₂fam x₁ x₂
    let Ytrunc : Ω → ℝ := fun ω ↦ if |Y ω| ≤ q then Y ω else 0
    have hq_nn : 0 ≤ q := hq₂nn x₁ x₂
    have hYtrunc_bdd : ∀ ω, |Ytrunc ω| ≤ q := fun ω ↦ by
      dsimp [Ytrunc]; split_ifs with h
      · exact h
      · rw [abs_zero]; exact hq_nn
    have htrunc_err : ∀ p : PMF Ω, Good₁₂ p z₁₂ →
        |rvMean p Ytrunc - rvMean p Y| ≤ rvStd p X * ε / 20 := by
      intro p hg
      have hdiff : rvMean p Ytrunc - rvMean p Y =
          -(∑ ω : Ω, if q < |Y ω| then (p ω).toReal * Y ω else 0) := by
        rw [rvMean_eq, rvMean_eq, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun ω _ ↦ ?_
        dsimp [Ytrunc]
        by_cases h : |Y ω| ≤ q
        · have hnot : ¬ (q < |Y ω|) := not_lt.mpr h
          simp [h, hnot]
        · have hlt : q < |Y ω| := not_le.mp h
          simp [h, hlt]
      rw [hdiff, abs_neg]
      have hcs := abs_rvMean_indicator_le p Y (fun ω ↦ q < |Y ω|)
      have hM2 : rvSecondMoment p Y ≤ 17 * (rvStd p X) ^ 2 := by
        rw [show Y = fun ω ↦ X ω - m₁ from rfl, rvSecondMoment_sub_const, ← rvStd_sq p X]
        have hsq : (rvMean p X - m₁) ^ 2 ≤ (4 * rvStd p X) ^ 2 := by
          rw [← sq_abs, abs_sub_comm]
          exact pow_le_pow_left₀ (abs_nonneg _) hg.1 2
        nlinarith
      have hsqrtM2 : Real.sqrt (rvSecondMoment p Y) ≤ 5 * rvStd p X := by
        calc Real.sqrt (rvSecondMoment p Y)
            ≤ Real.sqrt ((5 * rvStd p X) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
          _ = 5 * rvStd p X := Real.sqrt_sq (mul_nonneg (by norm_num) (rvStd_nonneg p X))
      have hsqrtP : Real.sqrt (p.toOuterMeasure {ω | q < |Y ω|}).toReal ≤ ε / 100 := by
        calc Real.sqrt (p.toOuterMeasure {ω | q < |Y ω|}).toReal
            ≤ Real.sqrt ((ε / 100) ^ 2) := Real.sqrt_le_sqrt hg.2.1
          _ = ε / 100 := Real.sqrt_sq (by positivity)
      have hmul : Real.sqrt (rvSecondMoment p Y) *
          Real.sqrt (p.toOuterMeasure {ω | q < |Y ω|}).toReal ≤
          (5 * rvStd p X) * (ε / 100) :=
        mul_le_mul hsqrtM2 hsqrtP (Real.sqrt_nonneg _)
          (mul_nonneg (by norm_num) (rvStd_nonneg p X))
      linarith
    by_cases hq0 : q = 0
    · -- Zero-threshold case: return `m₁` directly in 0 queries!
      refine ⟨Unit, inferInstance, QuantumOracleCircuit.ofPMF init (PMF.pure ()), fun _ ↦ m₁,
        by rw [QuantumOracleCircuit.queries_ofPMF]; exact Nat.zero_le _, fun p U _ hg ↦ ?_⟩
      have hYtrunc0 : rvMean p Ytrunc = 0 := by
        rw [rvMean_eq]
        refine Finset.sum_eq_zero fun ω _ ↦ ?_
        have hval : Ytrunc ω = 0 := by
          dsimp [Ytrunc]; split_ifs with h
          · rw [hq0] at h; exact abs_nonpos_iff.mp h
          · rfl
        rw [hval, mul_zero]
      have herr := htrunc_err p hg
      rw [hYtrunc0, zero_sub, abs_neg,
        show rvMean p Y = rvMean p X - m₁ from rvMean_sub_const p X m₁] at herr
      have hgood : rvMean p X - rvStd p X * ε / 2 ≤ m₁ ∧ m₁ ≤ rvMean p X + rvStd p X * ε / 2 := by
        have habs := abs_le.mp herr
        have hnn : 0 ≤ rvStd p X * ε := mul_nonneg (rvStd_nonneg p X) hε0.le
        exact ⟨by linarith, by linarith⟩
      have hemp : {z : (Ω × G) × OracleMode × Unit |
          ¬ (rvMean p X - rvStd p X * ε / 2 ≤ m₁ ∧ m₁ ≤ rvMean p X + rvStd p X * ε / 2)} = ∅ := by
        ext z; simp [hgood]
      rw [hemp]; simp
    · -- Positive-threshold case `0 < q`: run Stage 3 (QAE) then Stage 4 (Cayley)!
      have hq_pos : 0 < q := lt_of_le_of_ne hq_nn (Ne.symm hq0)
      let t_qae : ℕ := 400 * (C₂fam x₁).queries
      have ht_pos : 1 ≤ t_qae := by have := hq₂pos x₁; dsimp [t_qae]; omega
      obtain ⟨W₃, hF₃, _, C₃, s_est, hq₃, hs_pos, hprob₃⟩ :=
        exists_variance_scale_qae init Ytrunc hq_pos hYtrunc_bdd t_qae ht_pos
      let _ : Fintype W₃ := hF₃
      have hstage4 : ∀ x₃ : (Ω × G) × OracleMode × W₃,
          ∃ (W₄ : Type) (_ : Fintype W₄) (C₄ : QuantumOracleCircuit (Ω × G) W₄)
            (est₄ : (Ω × G) × OracleMode × W₄ → ℝ),
            C₄.queries ≤ T₄_max ∧
            ∀ (p : PMF Ω) (U : EuclideanSpace ℂ (Ω × G) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Ω × G)),
              IsPurifiedOracle p init U →
              Good₁₂ p z₁₂ →
              rvSecondMoment p Ytrunc ≤ 2 * (s_est x₃) ^ 2 →
              (s_est x₃) ^ 2 ≤ 2 * rvSecondMoment p Ytrunc + 4 * (q / (t_qae : ℝ)) ^ 2 →
              ((C₄.outputDist U).toOuterMeasure
                {x₄ | ¬ (rvMean p X - rvStd p X * ε / 2 ≤ est₄ x₄ ∧
                  est₄ x₄ ≤ rvMean p X + rvStd p X * ε / 2)}).toReal ≤ 1 / 16 := by
        intro x₃
        obtain ⟨W₄, hF₄, _, C₄, est_Ytrunc, hq₄, hprob₄⟩ :=
          cayley_iterative_mean_estimation init Ytrunc 0 (s_est x₃) (hs_pos x₃) K
        refine ⟨W₄, hF₄, C₄, fun x₄ ↦ m₁ + est_Ytrunc x₄, hq₄, fun p U hU hg hs_lo hs_hi ↦ ?_⟩
        have hM2_Ytrunc : rvSecondMoment p Ytrunc ≤ rvSecondMoment p Y := by
          rw [rvSecondMoment_eq, rvSecondMoment_eq]
          refine Finset.sum_le_sum fun ω _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
          dsimp [Ytrunc]; split_ifs
          · exact le_rfl
          · rw [zero_pow two_ne_zero]; exact sq_nonneg _
        have hM2_Y : rvSecondMoment p Y ≤ 17 * (rvStd p X) ^ 2 := by
          rw [show Y = fun ω ↦ X ω - m₁ from rfl, rvSecondMoment_sub_const, ← rvStd_sq p X]
          have hsq : (rvMean p X - m₁) ^ 2 ≤ (4 * rvStd p X) ^ 2 := by
            rw [← sq_abs, abs_sub_comm]
            exact pow_le_pow_left₀ (abs_nonneg _) hg.1 2
          nlinarith
        have h0_le : |0 - rvMean p Ytrunc| ≤ 2 * s_est x₃ := by
          rw [zero_sub, abs_neg]
          calc |rvMean p Ytrunc| ≤ Real.sqrt (rvSecondMoment p Ytrunc) :=
                abs_rvMean_le_sqrt_rvSecondMoment p Ytrunc
            _ ≤ Real.sqrt ((2 * s_est x₃) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
            _ = 2 * s_est x₃ := Real.sqrt_sq (by linarith [hs_pos x₃])
        have hσ_le : rvStd p Ytrunc ≤ 2 * s_est x₃ := by
          rw [rvStd_eq]
          calc Real.sqrt (rvVar p Ytrunc) ≤ Real.sqrt (rvSecondMoment p Ytrunc) :=
                Real.sqrt_le_sqrt (rvVar_le_rvSecondMoment p Ytrunc)
            _ ≤ Real.sqrt ((2 * s_est x₃) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
            _ = 2 * s_est x₃ := Real.sqrt_sq (by linarith [hs_pos x₃])
        have hs_le6 : s_est x₃ ≤ 6 * rvStd p X := by
          have hqt : q / (t_qae : ℝ) ≤ (1 / 2 : ℝ) * rvStd p X := by
            have hTq_pos : (0 : ℝ) < ((C₂fam x₁).queries : ℝ) :=
              Nat.cast_pos.mpr (by have := hq₂pos x₁; omega)
            have ht_eq : (t_qae : ℝ) = 400 * ((C₂fam x₁).queries : ℝ) := by
              dsimp [t_qae]; push_cast; rfl
            rw [ht_eq, div_le_iff₀ (by positivity)]
            linarith [hg.2.2]
          have hqt_sq : (q / (t_qae : ℝ)) ^ 2 ≤ ((1 / 2 : ℝ) * rvStd p X) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hqt 2
          have hsq36 : (s_est x₃) ^ 2 ≤ (6 * rvStd p X) ^ 2 := by nlinarith
          nlinarith [hs_pos x₃, rvStd_nonneg p X]
        have herr_cayley : 2 * s_est x₃ / (2 : ℝ) ^ K ≤ 2 * rvStd p X * ε / 5 := by
          rw [div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ K)]
          have h1 : 2 * s_est x₃ ≤ 12 * rvStd p X := by linarith
          have h2 : (30 / ε) * (2 * rvStd p X * ε / 5) = 12 * rvStd p X := by field_simp; ring
          have h3 : 30 / ε * (2 * rvStd p X * ε / 5) ≤ (2 : ℝ) ^ K * (2 * rvStd p X * ε / 5) :=
            mul_le_mul_of_nonneg_right h2K_ge
              (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (rvStd_nonneg p X)) hε0.le)
                (by norm_num))
          linarith
        have hcay := hprob₄ p U hU h0_le hσ_le
        have hcay16 : ((C₄.outputDist U).toOuterMeasure
            {x₄ | ¬ (rvMean p Ytrunc - 2 * s_est x₃ / (2 : ℝ) ^ K ≤ est_Ytrunc x₄ ∧
              est_Ytrunc x₄ ≤ rvMean p Ytrunc + 2 * s_est x₃ / (2 : ℝ) ^ K)}).toReal ≤ 1 / 16 :=
          hcay.trans (by linarith [show (0 : ℝ) ≤ (1 / 16 : ℝ) / (2 : ℝ) ^ K by positivity])
        refine (Cslib.Probability.PMF.toOuterMeasure_toReal_mono (C₄.outputDist U) ?_).trans hcay16
        intro x₄ hx₄ hgood4
        apply hx₄
        have htrunc := abs_le.mp (htrunc_err p hg)
        have hμY : rvMean p Y = rvMean p X - m₁ := rvMean_sub_const p X m₁
        have hnn : 0 ≤ rvStd p X * ε := mul_nonneg (rvStd_nonneg p X) hε0.le
        exact ⟨by linarith [hgood4.1, htrunc.1], by linarith [hgood4.2, htrunc.2]⟩
      choose W₄fam hF₄fam C₄fam est₄fam hq₄le hprob₄ using hstage4
      let _ : ∀ x₃, Fintype (W₄fam x₃) := hF₄fam
      obtain ⟨W₃₄, hF₃₄, C₃₄, out₃₄, hq₃₄, hout₃₄⟩ :=
        QuantumOracleCircuit.exists_seq_var C₃ T₄_max W₄fam C₄fam hq₄le
      have hq₃₄_le : C₃₄.queries ≤ T₃_max + T₄_max := by
        rw [hq₃₄]
        have hq₃_le : C₃.queries ≤ T₃_max := hq₃.trans (Nat.mul_le_mul_left 832
          (Nat.mul_le_mul_left 400 (hq₂le x₁)))
        omega
      refine ⟨W₃₄, hF₃₄, C₃₄, fun z ↦ est₄fam (out₃₄ z).1 (out₃₄ z).2, hq₃₄_le,
        fun p U hU hg ↦ ?_⟩
      let Good₃ (x₃ : (Ω × G) × OracleMode × W₃) : Prop :=
        rvSecondMoment p Ytrunc ≤ 2 * (s_est x₃) ^ 2 ∧
        (s_est x₃) ^ 2 ≤ 2 * rvSecondMoment p Ytrunc + 4 * (q / (t_qae : ℝ)) ^ 2
      let Bad₄ (w : Σ x₃ : (Ω × G) × OracleMode × W₃, (Ω × G) × OracleMode × W₄fam x₃) : Prop :=
        ¬ (rvMean p X - rvStd p X * ε / 2 ≤ est₄fam w.1 w.2 ∧
          est₄fam w.1 w.2 ≤ rvMean p X + rvStd p X * ε / 2)
      have hpush : ((C₃₄.outputDist U).toOuterMeasure
          {z | ¬ (rvMean p X - rvStd p X * ε / 2 ≤ est₄fam (out₃₄ z).1 (out₃₄ z).2 ∧
            est₄fam (out₃₄ z).1 (out₃₄ z).2 ≤ rvMean p X + rvStd p X * ε / 2)}).toReal =
          (((C₃₄.outputDist U).map out₃₄).toOuterMeasure {w | Bad₄ w}).toReal := by
        rw [pmf_map_toOuterMeasure_toReal]; rfl
      rw [hpush, hout₃₄ U]
      have hcomb := pmf_sigmaBind_bad_le (C₃.outputDist U) (fun x₃ ↦ (C₄fam x₃).outputDist U)
        Good₃ Bad₄ (by norm_num : (0 : ℝ) ≤ 1 / 16) (hprob₃ p U hU) fun x₃ hg3 ↦
          hprob₄ x₃ p U hU hg hg3.1 hg3.2
      linarith
  choose W₃₄fam hF₃₄fam C₃₄fam est₃₄fam hq₃₄le hprob₃₄ using hstage34
  let _ : ∀ z₁₂, Fintype (W₃₄fam z₁₂) := hF₃₄fam
  obtain ⟨Wtot, hFtot, Ctot, outtot, hqtot, houttot⟩ :=
    QuantumOracleCircuit.exists_seq_var C₁₂ (T₃_max + T₄_max) W₃₄fam C₃₄fam hq₃₄le
  let est_tot : (Ω × G) × OracleMode × Wtot → ℝ := fun z ↦ est₃₄fam (outtot z).1 (outtot z).2
  have hqueries_tot : (Ctot.queries : ℝ) ≤ 10000000000000 / ε := by
    rw [hqtot, hq₁₂]
    have hT2 : (T₂_max : ℝ) ≤ 2400001 / ε := by
      have h1 : (T₂_max : ℝ) < 2400000 / ε + 1 := Nat.ceil_lt_add_one (by positivity)
      have h2 : (1 : ℝ) ≤ 1 / ε := (one_le_div hε0).mpr hε1.le
      have hsum : 2400000 / ε + 1 / ε = 2400001 / ε := by ring
      linarith
    have hC1 : (C₁.queries : ℝ) = 1 := by simp [C₁, sampleOnceCircuit]
    have hT3 : (T₃_max : ℝ) = 332800 * (T₂_max : ℝ) := by dsimp [T₃_max]; push_cast; ring
    have hT4 : (T₄_max : ℝ) = 65000000 * (2 : ℝ) ^ K := by dsimp [T₄_max]; push_cast; rfl
    have h1ε : (1 : ℝ) ≤ 1 / ε := (one_le_div hε0).mpr hε1.le
    have h2400 : 2400001 / ε = 2400001 * (1 / ε) := by ring
    have h62 : 62 / ε = 62 * (1 / ε) := by ring
    have hbig : 10000000000000 / ε = 10000000000000 * (1 / ε) := by ring
    push_cast
    rw [hC1, hT3, hT4]
    linarith
  refine ⟨Wtot, hFtot, Classical.decEq Wtot, Ctot, est_tot, hqueries_tot, fun p U hU ↦ ?_⟩
  let Bad (w : Σ z₁₂ : (Ω × G) × OracleMode × W₁₂, (Ω × G) × OracleMode × W₃₄fam z₁₂) : Prop :=
    ¬ (rvMean p X - rvStd p X * ε / 2 ≤ est₃₄fam w.1 w.2 ∧
      est₃₄fam w.1 w.2 ≤ rvMean p X + rvStd p X * ε / 2)
  have hpush : ((Ctot.outputDist U).toOuterMeasure
      {z | ¬ (rvMean p X - rvStd p X * ε / 2 ≤ est_tot z ∧
        est_tot z ≤ rvMean p X + rvStd p X * ε / 2)}).toReal =
      (((Ctot.outputDist U).map outtot).toOuterMeasure {w | Bad w}).toReal := by
    rw [pmf_map_toOuterMeasure_toReal]; rfl
  rw [hpush, houttot U]
  have hcomb := pmf_sigmaBind_bad_le (C₁₂.outputDist U) (fun z₁₂ ↦ (C₃₄fam z₁₂).outputDist U)
    (Good₁₂ p) Bad (by norm_num : (0 : ℝ) ≤ 1 / 8) (hfail₁₂ p U hU) fun z₁₂ hg ↦
      hprob₃₄ z₁₂ p U hU hg
  linarith

/-- **Lemma 2.5 (Quantum mean estimation, Theorem 1.1 of Kothari–O'Donnell 2023)** of
`arXiv:2608.00741`: given purified quantum query access `O_Ω` to a distribution `p` on a finite
space `Ω`, a real random variable `X : Ω → ℝ`, and `ε, δ ∈ (0, 1)`, there exists a quantum
algorithm making `O(log(1 / δ) / ε)` queries to `O_Ω` and `O_Ω†` that outputs an estimate `est`
satisfying `|est - 𝔼[X]| ≤ σ(X) * ε / 2` (hence `|est - 𝔼[X]| ≤ σ(X) * ε`, and `< σ(X) * ε`
whenever `0 < σ(X)`) with failure probability at most `δ`. -/
theorem quantum_mean_estimation {Ω G : Type} [Fintype Ω] [DecidableEq Ω]
    [Fintype G] [DecidableEq G] (init : Ω × G) (X : Ω → ℝ)
    {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
      (C : QuantumOracleCircuit (Ω × G) W) (est : (Ω × G) × OracleMode × W → ℝ),
      (C.queries : ℝ) ≤ 120000000000000 * (Real.log (1 / δ) + 1) / ε ∧
      ∀ (p : PMF Ω) (U : EuclideanSpace ℂ (Ω × G) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Ω × G)),
        IsPurifiedOracle p init U →
        ((C.outputDist U).toOuterMeasure
          {x | rvStd p X * ε / 2 < |est x - rvMean p X|}).toReal ≤ δ := by
  classical
  have : Nonempty (Ω × G) := ⟨init⟩
  obtain ⟨Ws, hFs, hDs, Cs, ests, hqs, hprobs⟩ :=
    quantum_mean_estimation_single_shot init X hε0 hε1
  let _ : Fintype Ws := hFs
  let _ : DecidableEq Ws := hDs
  have : Nonempty Ws := ⟨(Classical.choice Cs.nonempty_state).2.2⟩
  let r : ℕ := Nat.ceil (4 * Real.log (1 / δ)) + 1
  have hr : 1 ≤ r := Nat.le_add_left 1 _
  obtain ⟨W, hF, hD, C, est, hq, _, hboost⟩ := median_boost_circuit Cs ests hr
  have hlog_nn : 0 ≤ Real.log (1 / δ) := Real.log_nonneg ((one_le_div hδ0).mpr hδ1.le)
  have hr_ub : (r : ℝ) ≤ 4 * Real.log (1 / δ) + 2 := by
    have h1 : (Nat.ceil (4 * Real.log (1 / δ)) : ℝ) < 4 * Real.log (1 / δ) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    dsimp [r]; push_cast; linarith
  have hq_ub : (C.queries : ℝ) ≤ 120000000000000 * (Real.log (1 / δ) + 1) / ε := by
    rw [hq]; push_cast
    have h1 : 2 * (r : ℝ) ≤ 12 * (Real.log (1 / δ) + 1) := by linarith
    calc 2 * (r : ℝ) * (Cs.queries : ℝ)
        ≤ 12 * (Real.log (1 / δ) + 1) * (10000000000000 / ε) :=
          mul_le_mul h1 hqs (Nat.cast_nonneg _) (by positivity)
      _ = 120000000000000 * (Real.log (1 / δ) + 1) / ε := by ring
  have h34_le : (4 * (1 / 4 : ℝ) * (1 - 1 / 4)) ^ r ≤ δ := by
    have h34 : 4 * (1 / 4 : ℝ) * (1 - 1 / 4) = 1 - 1 / 4 := by norm_num
    rw [h34]
    have hr_ge : 4 * Real.log (1 / δ) ≤ (r : ℝ) := by
      have := Nat.le_ceil (4 * Real.log (1 / δ))
      dsimp [r]; push_cast; linarith
    have hexp : (1 - 1 / 4 : ℝ) ^ r ≤ Real.exp (-(Real.log (1 / δ))) :=
      Real.one_sub_pow_le_exp (by norm_num) (by linarith)
    rw [Real.exp_neg, Real.exp_log (by positivity), inv_div, div_one] at hexp
    exact hexp
  refine ⟨W, hF, hD, C, est, hq_ub, fun p U hU ↦ ?_⟩
  have hb := hboost U (rvMean p X - rvStd p X * ε / 2) (rvMean p X + rvStd p X * ε / 2)
    (1 / 4) (by norm_num) (hprobs p U hU)
  have hset : {x : (Ω × G) × OracleMode × W | rvStd p X * ε / 2 < |est x - rvMean p X|} =
      {x | ¬ (rvMean p X - rvStd p X * ε / 2 ≤ est x ∧
        est x ≤ rvMean p X + rvStd p X * ε / 2)} := by
    ext x; simp only [Set.mem_ofPred_eq, not_and_or, not_le, lt_abs, lt_sub_iff_add_lt]
    constructor
    · rintro (h | h)
      · exact Or.inr (by linarith)
      · exact Or.inl (by linarith)
    · rintro (h | h)
      · exact Or.inr (by linarith)
      · exact Or.inl (by linarith)
  rw [hset]
  exact hb.trans h34_le

/-- Corollary of **Lemma 2.5** matching the `≥ σ ε` failure event when `0 < σ(X)` (and `≤ σ ε`
with probability `≥ 1 - δ` for all `σ(X) ≥ 0`). -/
theorem quantum_mean_estimation_le {Ω G : Type} [Fintype Ω] [DecidableEq Ω]
    [Fintype G] [DecidableEq G] (init : Ω × G) (X : Ω → ℝ)
    {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
      (C : QuantumOracleCircuit (Ω × G) W) (est : (Ω × G) × OracleMode × W → ℝ),
      (C.queries : ℝ) ≤ 120000000000000 * (Real.log (1 / δ) + 1) / ε ∧
      (∀ (p : PMF Ω) (U : EuclideanSpace ℂ (Ω × G) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Ω × G)),
        IsPurifiedOracle p init U →
        1 - δ ≤ ((C.outputDist U).toOuterMeasure
          {x | |est x - rvMean p X| ≤ rvStd p X * ε}).toReal) ∧
      (∀ (p : PMF Ω) (U : EuclideanSpace ℂ (Ω × G) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Ω × G)),
        IsPurifiedOracle p init U → 0 < rvStd p X →
        ((C.outputDist U).toOuterMeasure
          {x | rvStd p X * ε ≤ |est x - rvMean p X|}).toReal ≤ δ) := by
  obtain ⟨W, hF, hD, C, est, hq, hmain⟩ := quantum_mean_estimation init X hε0 hε1 hδ0 hδ1
  refine ⟨W, hF, hD, C, est, hq, fun p U hU ↦ ?_, fun p U hU hσ ↦ ?_⟩
  · have hcompl := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl (C.outputDist U)
      {x | |est x - rvMean p X| ≤ rvStd p X * ε}
    have hmono : ((C.outputDist U).toOuterMeasure
        ({x | |est x - rvMean p X| ≤ rvStd p X * ε})ᶜ).toReal ≤
        ((C.outputDist U).toOuterMeasure
          {x | rvStd p X * ε / 2 < |est x - rvMean p X|}).toReal := by
      apply Cslib.Probability.PMF.toOuterMeasure_toReal_mono
      intro x hx
      have hgt : rvStd p X * ε < |est x - rvMean p X| := not_le.mp hx
      have hnn : 0 ≤ rvStd p X * ε := mul_nonneg (rvStd_nonneg p X) hε0.le
      change rvStd p X * ε / 2 < |est x - rvMean p X|
      linarith
    linarith [hmono.trans (hmain p U hU)]
  · refine (Cslib.Probability.PMF.toOuterMeasure_toReal_mono (C.outputDist U) ?_).trans
      (hmain p U hU)
    intro x hx
    change rvStd p X * ε ≤ |est x - rvMean p X| at hx
    change rvStd p X * ε / 2 < |est x - rvMean p X|
    have hpos : 0 < rvStd p X * ε := mul_pos hσ hε0
    linarith

end Papers.arxiv_2608_00741
