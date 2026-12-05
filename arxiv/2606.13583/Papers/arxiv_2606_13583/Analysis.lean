module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yumou Fei, Ronitt Rubinfeld, "Testing
   Bipartiteness in Logarithmic Rounds", arXiv:2606.13583, https://arxiv.org/abs/2606.13583.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_13583.BasicLemmas
public import Papers.arxiv_2606_13583.Defs
public import Papers.arxiv_2606_13583.RandomWalkAlgorithm
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Papers.arxiv_2606_13583.GoemansWilliamson

/-!
# SDP Construction, Parity Removal, Relative Entropy Mixing, and Main Theorem

This module proves Sections 3.2–3.5 and Theorem 2.3 (`thm:main`) of Fei and Rubinfeld,
*"Testing Bipartiteness in Logarithmic Rounds"* (`arXiv:2606.13583`), unconditionally under
standard Lean axioms:

- `approxSDPMatrix`, `prop_approximate_solution` (`prop:approximate_solution`), and
  `cor_approximate_solution` (`cor:approximate_solution`): patching local random-walk bipartitions
  `f_v^{(r)}` into a feasible solution `X` of `BasicSDP_A`.
- `lem_Q_vs_PR` (`lem:Q_vs_PR`) and `cor_Q_vs_PR` (`cor:Q_vs_PR`): bounding `‖Q_{2t} δ_v -
  P R_{2t} δ_v‖₁` and `‖P Q_{2t} δ_v - R_{2t} δ_v‖₁` via the binomial total variation bound and
  eliminating parity dependence.
- `relEntropyMu`, `relEntropy_contraction_hellinger` (`eq:JS_Hellinger`), `lem_JS_Hellinger`
  (`lem:JS_Hellinger`), and `cor_JS_Hellinger` (`cor:JS_Hellinger`): relative-entropy contraction
  for the lazy walk and telescoping Hellinger-form mixing bound.
- `thm_SDP` (`thm:SDP`): low rejection probability of `BipTest(G, 4t, ε)` implies
  `BasicSDP_A ≥ 1 - 3 √ε`.
- `thm_main` (`thm:main`): low rejection probability of `BipTest(G, 4t, ε')` implies
  `val_MC(G) ≥ 1 - ε`.
-/

public section

namespace Papers.arxiv_2606_13583

open Finset BigOperators
open Cslib.WeightedCut

variable {V : Type*} [Fintype V]

/-! ### Section 3.2: Approximate Solution to the SDP -/

section ApproximateSDP

variable [DecidableEq V]

/-- The approximate SDP matrix `X_{ij} = 𝔼_{v ∼ μ}[f_v^{(r)}(i) f_v^{(r)}(j)]`
(`eq:def_of_X`). -/
noncomputable def approxSDPMatrix (A : V → V → ℕ) (r : ℕ) : Matrix V V ℝ :=
  Matrix.of fun i j ↦ ∑ v : V, degWeight A v * (localBipFn A r v i * localBipFn A r v j)

theorem approxSDPMatrix_apply (A : V → V → ℕ) (r : ℕ) (i j : V) :
    approxSDPMatrix A r i j =
      ∑ v : V, degWeight A v * (localBipFn A r v i * localBipFn A r v j) := by
  rfl

/-- **Proposition 3.5** (`prop:approximate_solution`): for any `r` (in particular `r > 0`),
the matrix `X` defined in `eq:def_of_X` satisfies:
(1) `X` is positive semidefinite,
(2) `X_{ii} ≤ 1` for all `i`, and
(3) `tr(A X) = 2|E| · 𝔼_{v ∼ μ}[⟨f_v^{(r)}, P f_v^{(r)}⟩]`. -/
theorem prop_approximate_solution {A : V → V → ℕ} (hE : 0 < totalDoubledWeight A) (r : ℕ) :
    (approxSDPMatrix A r).PosSemidef ∧
      (∀ i : V, approxSDPMatrix A r i i ≤ 1) ∧
      Matrix.trace (adjMatrix A * approxSDPMatrix A r) =
        (totalDoubledWeight A : ℝ) *
          ∑ v : V, degWeight A v *
            innerMu A (localBipFn A r v) (markovOp A (localBipFn A r v)) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, ?_⟩
    · ext i j
      simp [approxSDPMatrix_apply, mul_comm]
    · intro x
      have hexp : star x ⬝ᵥ (approxSDPMatrix A r).mulVec x =
          ∑ v : V, degWeight A v * (∑ i : V, x i * localBipFn A r v i) ^ 2 := by
        simp only [dotProduct, Matrix.mulVec, approxSDPMatrix_apply, star_trivial]
        have hlhs : ∑ i : V, x i * ∑ j : V,
            (∑ v : V, degWeight A v * (localBipFn A r v i * localBipFn A r v j)) * x j =
            ∑ v : V, ∑ i : V, ∑ j : V,
              degWeight A v * ((x i * localBipFn A r v i) * (x j * localBipFn A r v j)) := by
          trans (∑ i : V, ∑ v : V, ∑ j : V,
              degWeight A v * ((x i * localBipFn A r v i) * (x j * localBipFn A r v j)))
          · refine sum_congr rfl fun i _ ↦ ?_
            rw [mul_sum]
            trans (∑ j : V, ∑ v : V,
                degWeight A v * ((x i * localBipFn A r v i) * (x j * localBipFn A r v j)))
            · refine sum_congr rfl fun j _ ↦ ?_
              rw [sum_mul, mul_sum]
              refine sum_congr rfl fun v _ ↦ by ring
            · exact sum_comm
          · exact sum_comm
        rw [hlhs]
        refine sum_congr rfl fun v _ ↦ ?_
        rw [sq, sum_mul, mul_sum]
        refine sum_congr rfl fun i _ ↦ ?_
        rw [mul_sum, mul_sum]
      rw [hexp]
      exact sum_nonneg fun v _ ↦ mul_nonneg (degWeight_nonneg A v) (sq_nonneg _)
  · intro i
    rw [approxSDPMatrix_apply]
    have hpt : ∀ v : V,
        localBipFn A r v i * localBipFn A r v i ≤ (lazyOp A ^ r) (pointMass A v) i := by
      intro v
      have hq : 0 ≤ (1 / 2 : ℝ) * evenOp A r (pointMass A v) i :=
        mul_nonneg (by norm_num) (evenOp_nonneg A r (pointMass_nonneg A v) i)
      have hr : 0 ≤ (1 / 2 : ℝ) * oddOp A r (pointMass A v) i :=
        mul_nonneg (by norm_num) (oddOp_nonneg A r (pointMass_nonneg A v) i)
      have hsum : (1 / 2 : ℝ) * evenOp A r (pointMass A v) i +
          (1 / 2 : ℝ) * oddOp A r (pointMass A v) i = (lazyOp A ^ r) (pointMass A v) i := by
        have h := congrFun (evenOp_add_oddOp A r (pointMass A v)) i
        simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using h
      rw [localBipFn_apply, ← hsum]
      have hsq : (Real.sqrt ((1 / 2 : ℝ) * evenOp A r (pointMass A v) i) -
          Real.sqrt ((1 / 2 : ℝ) * oddOp A r (pointMass A v) i)) *
          (Real.sqrt ((1 / 2 : ℝ) * evenOp A r (pointMass A v) i) -
          Real.sqrt ((1 / 2 : ℝ) * oddOp A r (pointMass A v) i)) =
          (1 / 2 : ℝ) * evenOp A r (pointMass A v) i +
          (1 / 2 : ℝ) * oddOp A r (pointMass A v) i -
          2 * (Real.sqrt ((1 / 2 : ℝ) * evenOp A r (pointMass A v) i) *
            Real.sqrt ((1 / 2 : ℝ) * oddOp A r (pointMass A v) i)) := by
        have ha := Real.mul_self_sqrt hq
        have hb := Real.mul_self_sqrt hr
        nlinarith
      rw [hsq]
      have hprod_nn : 0 ≤ Real.sqrt ((1 / 2 : ℝ) * evenOp A r (pointMass A v) i) *
          Real.sqrt ((1 / 2 : ℝ) * oddOp A r (pointMass A v) i) :=
        mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      linarith
    calc ∑ v : V, degWeight A v * (localBipFn A r v i * localBipFn A r v i)
        ≤ ∑ v : V, degWeight A v * (lazyOp A ^ r) (pointMass A v) i :=
          sum_le_sum fun v _ ↦ mul_le_mul_of_nonneg_left (hpt v) (degWeight_nonneg A v)
      _ ≤ 1 := sum_degWeight_mul_lazyOp_pow_pointMass_le_one hE r i
  · have hlhs : Matrix.trace (adjMatrix A * approxSDPMatrix A r) =
        ∑ v : V, degWeight A v *
          ∑ i : V, localBipFn A r v i * ∑ j : V, (A i j : ℝ) * localBipFn A r v j := by
      have htr : Matrix.trace (adjMatrix A * approxSDPMatrix A r) =
          ∑ i : V, (adjMatrix A * approxSDPMatrix A r) i i := rfl
      rw [htr]
      have hdiag : ∀ i : V, (adjMatrix A * approxSDPMatrix A r) i i =
          ∑ v : V, degWeight A v *
            (localBipFn A r v i * ∑ j : V, (A i j : ℝ) * localBipFn A r v j) := by
        intro i
        rw [Matrix.mul_apply]
        have h1 : ∑ j : V, adjMatrix A i j * approxSDPMatrix A r j i =
            ∑ j : V, ∑ v : V,
              degWeight A v * (localBipFn A r v i * ((A i j : ℝ) * localBipFn A r v j)) := by
          refine sum_congr rfl fun j _ ↦ ?_
          rw [adjMatrix_apply, approxSDPMatrix_apply, mul_sum]
          refine sum_congr rfl fun v _ ↦ by ring
        rw [h1, sum_comm]
        refine sum_congr rfl fun v _ ↦ by rw [← mul_sum, ← mul_sum]
      simp_rw [hdiag]
      rw [sum_comm]
      refine sum_congr rfl fun v _ ↦ by rw [← mul_sum]
    rw [hlhs, mul_sum]
    refine sum_congr rfl fun v _ ↦ ?_
    rw [innerMu_eq_sum]
    have hinner : (totalDoubledWeight A : ℝ) *
        ∑ i : V, degWeight A i * (localBipFn A r v i * markovOp A (localBipFn A r v) i) =
        ∑ i : V, localBipFn A r v i * ∑ j : V, (A i j : ℝ) * localBipFn A r v j := by
      rw [mul_sum]
      refine sum_congr rfl fun i _ ↦ ?_
      by_cases hi : 0 < rowDeg A i
      · rw [degWeight_eq, markovOp_apply]
        have hEne : (totalDoubledWeight A : ℝ) ≠ 0 := by exact_mod_cast hE.ne'
        have hdi : (rowDeg A i : ℝ) ≠ 0 := by exact_mod_cast hi.ne'
        field_simp [hEne, hdi]
      · have hi0 : rowDeg A i = 0 := by omega
        have hAi : ∀ j : V, A i j = 0 := fun j ↦ by
          have hle : A i j ≤ rowDeg A i :=
            Finset.single_le_sum (f := fun k ↦ A i k) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
          omega
        simp [degWeight_eq, hi0, hAi]
    rw [← mul_assoc, mul_comm (totalDoubledWeight A : ℝ), mul_assoc, hinner]

theorem isBasicSDPFeasible_approxSDPMatrix {A : V → V → ℕ} (hE : 0 < totalDoubledWeight A)
    (r : ℕ) : IsBasicSDPFeasible (approxSDPMatrix A r) :=
  ⟨(prop_approximate_solution hE r).1, (prop_approximate_solution hE r).2.1⟩

theorem sdpObjective_approxSDPMatrix {A : V → V → ℕ} (hE : 0 < totalDoubledWeight A) (r : ℕ) :
    sdpObjective A (approxSDPMatrix A r) =
      1 - (1 / 2 : ℝ) * ∑ v : V, degWeight A v *
        (innerMu A (localBipFn A r v) (markovOp A (localBipFn A r v)) + 1) := by
  rw [sdpObjective_eq, (prop_approximate_solution hE r).2.2]
  have hEne : (totalDoubledWeight A : ℝ) ≠ 0 := by exact_mod_cast hE.ne'
  have hsum_add : ∑ v : V, degWeight A v *
      (innerMu A (localBipFn A r v) (markovOp A (localBipFn A r v)) + 1) =
      (∑ v : V, degWeight A v * innerMu A (localBipFn A r v) (markovOp A (localBipFn A r v))) +
        1 := by
    simp_rw [mul_add, mul_one, sum_add_distrib, sum_degWeight hE]
  rw [hsum_add]
  field_simp [hEne]
  ring

theorem one_sub_half_avg_le_basicSDPOpt {A : V → V → ℕ} (hE : 0 < totalDoubledWeight A) (r : ℕ) :
    1 - (1 / 2 : ℝ) * ∑ v : V, degWeight A v *
      (innerMu A (localBipFn A r v) (markovOp A (localBipFn A r v)) + 1) ≤ basicSDPOpt A := by
  rw [← sdpObjective_approxSDPMatrix hE r]
  exact sdpObjective_le_basicSDPOpt A (isBasicSDPFeasible_approxSDPMatrix hE r)

/-- **Corollary 3.6** (`cor:approximate_solution`): the optimal value of `BasicSDP_A` is at least
`1 - (1/2) inf_{r > 0} 𝔼_{v ∼ μ}[⟨f_v^{(r)}, P f_v^{(r)}⟩ + 1]`. -/
theorem cor_approximate_solution {A : V → V → ℕ} (hE : 0 < totalDoubledWeight A) :
    1 - (1 / 2 : ℝ) * sInf { y : ℝ | ∃ r : ℕ, 0 < r ∧
      y = ∑ v : V, degWeight A v *
        (innerMu A (localBipFn A r v) (markovOp A (localBipFn A r v)) + 1) } ≤ basicSDPOpt A := by
  set S : Set ℝ := { y : ℝ | ∃ r : ℕ, 0 < r ∧
    y = ∑ v : V, degWeight A v *
      (innerMu A (localBipFn A r v) (markovOp A (localBipFn A r v)) + 1) }
  have hne : S.Nonempty := ⟨_, 1, Nat.one_pos, rfl⟩
  have hlb : 2 * (1 - basicSDPOpt A) ≤ sInf S := by
    refine le_csInf hne ?_
    rintro y ⟨r, _, rfl⟩
    linarith [one_sub_half_avg_le_basicSDPOpt hE r]
  linarith

end ApproximateSDP

/-! ### Section 3.3: Removing Parity (`lem:Q_vs_PR`, `cor:Q_vs_PR`) -/

section RemovingParity

/-- **Lemma 3.7** (`lem:Q_vs_PR`): for any `t ≥ 1` and non-isolated vertex `v`,
`‖Q_{2t} δ_v - P R_{2t} δ_v‖₁ ≤ √(2 / t)` and `‖P Q_{2t} δ_v - R_{2t} δ_v‖₁ ≤ √(2 / t)`. -/
theorem lem_Q_vs_PR [DecidableEq V] {A : V → V → ℕ} (hA : IsMultigraph A)
    (hE : 0 < totalDoubledWeight A) {v : V} (hv : 0 < rowDeg A v) {t : ℕ} (ht : 0 < t) :
    l1NormMu A (evenOp A (2 * t) (pointMass A v) -
        markovOp A (oddOp A (2 * t) (pointMass A v))) ≤ Real.sqrt (2 / (t : ℝ)) ∧
      l1NormMu A (markovOp A (evenOp A (2 * t) (pointMass A v)) -
        oddOp A (2 * t) (pointMass A v)) ≤ Real.sqrt (2 / (t : ℝ)) := by
  have hdens : IsProbDensity A (pointMass A v) := isProbDensity_pointMass hE hv
  have hnorm_pow : ∀ k : ℕ, l1NormMu A ((markovOp A ^ k) (pointMass A v)) = 1 := fun k ↦
    (l1NormMu_markovOp_pow_eq hA hdens.nonneg k).trans hdens.l1Norm_eq_one
  have h2t_bound : 2 * binomProb (2 * t) t ≤ Real.sqrt (2 / (t : ℝ)) := by
    have hcb := central_binom_div_pow_le ht
    have htpos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
    have hsqrt_eq : 2 * (1 / Real.sqrt (2 * (t : ℝ))) = Real.sqrt (2 / (t : ℝ)) := by
      have hpos : 0 < Real.sqrt (2 * (t : ℝ)) := Real.sqrt_pos.mpr (by positivity)
      rw [mul_one_div, eq_comm, Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 2),
        Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
      have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      have h2ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      have htne : Real.sqrt (t : ℝ) ≠ 0 := (Real.sqrt_pos.mpr htpos).ne'
      field_simp [h2ne, htne]
      linarith
    linarith
  have heven_filt : (range (2 * t + 1)).filter Even = (range (t + 1)).image (fun i ↦ 2 * i) := by
    ext j
    simp only [mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨hj, ⟨i, rfl⟩⟩; exact ⟨i, by omega, by omega⟩
    · rintro ⟨i, hi, rfl⟩; exact ⟨by omega, ⟨i, by omega⟩⟩
  have hodd_filt : (range (2 * t + 1)).filter Odd = (Finset.Icc 1 t).image (fun i ↦ 2 * i - 1) := by
    ext j
    simp only [mem_filter, Finset.mem_range, Finset.mem_image, Finset.mem_Icc]
    constructor
    · rintro ⟨hj, ⟨i, rfl⟩⟩; exact ⟨i + 1, ⟨by omega, by omega⟩, by omega⟩
    · rintro ⟨i, ⟨hi1, hit⟩, rfl⟩; exact ⟨by omega, ⟨i - 1, by omega⟩⟩
  have hQ_exp : evenOp A (2 * t) (pointMass A v) =
      (2 * binomProb (2 * t) 0) • (markovOp A ^ 0) (pointMass A v) +
      ∑ i ∈ Finset.Icc 1 t,
        (2 * binomProb (2 * t) (2 * i)) • (markovOp A ^ (2 * i)) (pointMass A v) := by
    rw [evenOp_eq_sum, heven_filt, LinearMap.sum_apply, sum_image
      (by intro a _ b _ h; dsimp only at h; omega),
      sum_range_eq_add_Ico _ (Nat.succ_pos t)]
    have hIco : Finset.Ico 1 (t + 1) = Finset.Icc 1 t := by
      ext i; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
    rw [hIco]
    congr 1
    · simp only [mul_zero, LinearMap.smul_apply, binomProb_eq]
      congr 1
      ring
    · refine sum_congr rfl fun i _ ↦ ?_
      simp only [LinearMap.smul_apply, binomProb_eq]
      congr 1
      ring
  have hPR_exp : markovOp A (oddOp A (2 * t) (pointMass A v)) =
      ∑ i ∈ Finset.Icc 1 t,
        (2 * binomProb (2 * t) (2 * i - 1)) • (markovOp A ^ (2 * i)) (pointMass A v) := by
    rw [oddOp_eq_sum, hodd_filt, LinearMap.sum_apply, map_sum,
      sum_image (by
        intro a ha b hb h
        simp only [mem_coe, Finset.mem_Icc] at ha hb
        dsimp only at h
        omega)]
    refine sum_congr rfl fun i hi ↦ ?_
    simp only [Finset.mem_Icc] at hi
    rw [LinearMap.smul_apply, map_smul]
    have hpow : markovOp A ((markovOp A ^ (2 * i - 1)) (pointMass A v)) =
        (markovOp A ^ (2 * i)) (pointMass A v) := by
      rw [← mul_apply_eq_comp, ← pow_succ', show 2 * i - 1 + 1 = 2 * i by omega]
    rw [hpow, binomProb_eq, mul_div_assoc]
  constructor
  · have hdiff_eq : evenOp A (2 * t) (pointMass A v) -
        markovOp A (oddOp A (2 * t) (pointMass A v)) =
        (2 * binomProb (2 * t) 0) • (markovOp A ^ 0) (pointMass A v) +
        ∑ i ∈ Finset.Icc 1 t,
          (2 * (binomProb (2 * t) (2 * i) - binomProb (2 * t) (2 * i - 1))) •
            (markovOp A ^ (2 * i)) (pointMass A v) := by
      rw [hQ_exp, hPR_exp, add_sub_assoc, ← sum_sub_distrib]
      congr 1
      refine sum_congr rfl fun i _ ↦ ?_
      rw [← sub_smul]
      congr 1
      ring
    rw [hdiff_eq]
    calc l1NormMu A ((2 * binomProb (2 * t) 0) • (markovOp A ^ 0) (pointMass A v) +
            ∑ i ∈ Finset.Icc 1 t,
              (2 * (binomProb (2 * t) (2 * i) - binomProb (2 * t) (2 * i - 1))) •
                (markovOp A ^ (2 * i)) (pointMass A v))
        ≤ l1NormMu A ((2 * binomProb (2 * t) 0) • (markovOp A ^ 0) (pointMass A v)) +
          ∑ i ∈ Finset.Icc 1 t,
            l1NormMu A ((2 * (binomProb (2 * t) (2 * i) - binomProb (2 * t) (2 * i - 1))) •
              (markovOp A ^ (2 * i)) (pointMass A v)) :=
          (l1NormMu_add_le A _ _).trans (add_le_add le_rfl (l1NormMu_sum_le A _ _))
      _ = 2 * (binomProb (2 * t) 0 +
            ∑ i ∈ Finset.Icc 1 t, |binomProb (2 * t) (2 * i) - binomProb (2 * t) (2 * i - 1)|) := by
          simp_rw [l1NormMu_smul, hnorm_pow, mul_one]
          rw [abs_of_nonneg (mul_nonneg (by norm_num) (binomProb_nonneg (2 * t) 0))]
          simp_rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
          rw [mul_add, mul_sum]
      _ = 2 * binomProb (2 * t) t := by rw [binomProb_abs_diff_sum]
      _ ≤ Real.sqrt (2 / (t : ℝ)) := h2t_bound
  · have hPQ_exp : markovOp A (evenOp A (2 * t) (pointMass A v)) =
        (2 * binomProb (2 * t) (2 * t)) • (markovOp A ^ (2 * t + 1)) (pointMass A v) +
        ∑ i ∈ range t,
          (2 * binomProb (2 * t) (2 * i)) • (markovOp A ^ (2 * i + 1)) (pointMass A v) := by
      rw [evenOp_eq_sum, heven_filt, LinearMap.sum_apply, map_sum,
        sum_image (by intro a _ b _ h; dsimp only at h; omega), sum_range_succ, add_comm]
      congr 1
      · rw [LinearMap.smul_apply, map_smul, ← mul_apply_eq_comp, ← pow_succ',
          binomProb_eq, mul_div_assoc]
      · refine sum_congr rfl fun i _ ↦ ?_
        rw [LinearMap.smul_apply, map_smul, ← mul_apply_eq_comp, ← pow_succ',
          binomProb_eq, mul_div_assoc]
    have hR_exp : oddOp A (2 * t) (pointMass A v) =
        ∑ i ∈ range t,
          (2 * binomProb (2 * t) (2 * i + 1)) • (markovOp A ^ (2 * i + 1)) (pointMass A v) := by
      have hodd_range : (range (2 * t + 1)).filter Odd = (range t).image (fun i ↦ 2 * i + 1) := by
        ext j
        simp only [mem_filter, Finset.mem_range, Finset.mem_image]
        constructor
        · rintro ⟨hj, ⟨i, rfl⟩⟩; exact ⟨i, by omega, by omega⟩
        · rintro ⟨i, hi, rfl⟩; exact ⟨by omega, ⟨i, by omega⟩⟩
      rw [oddOp_eq_sum, hodd_range, LinearMap.sum_apply,
        sum_image (by intro a _ b _ h; dsimp only at h; omega)]
      refine sum_congr rfl fun i _ ↦ ?_
      simp [binomProb_eq, mul_div_assoc]
    have hdiff_eq : markovOp A (evenOp A (2 * t) (pointMass A v)) -
        oddOp A (2 * t) (pointMass A v) =
        (2 * binomProb (2 * t) (2 * t)) • (markovOp A ^ (2 * t + 1)) (pointMass A v) +
        ∑ i ∈ range t,
          (2 * (binomProb (2 * t) (2 * i) - binomProb (2 * t) (2 * i + 1))) •
            (markovOp A ^ (2 * i + 1)) (pointMass A v) := by
      rw [hPQ_exp, hR_exp, add_sub_assoc, ← sum_sub_distrib]
      congr 1
      refine sum_congr rfl fun i _ ↦ ?_
      rw [← sub_smul]
      congr 1
      ring
    have hsymm_sum : binomProb (2 * t) (2 * t) +
        ∑ i ∈ range t, |binomProb (2 * t) (2 * i) - binomProb (2 * t) (2 * i + 1)| =
        binomProb (2 * t) 0 +
        ∑ j ∈ Finset.Icc 1 t, |binomProb (2 * t) (2 * j) - binomProb (2 * t) (2 * j - 1)| := by
      have h0 : binomProb (2 * t) (2 * t) = binomProb (2 * t) 0 := by
        simpa using binomProb_symm (m := 2 * t) (k := 0) (Nat.zero_le _)
      rw [h0]
      congr 1
      refine Finset.sum_bij (fun i _ ↦ t - i) ?_ ?_ ?_ ?_
      · intro i hi; simp only [Finset.mem_range] at hi; simp only [Finset.mem_Icc]; omega
      · intro a ha b hb h; simp only [Finset.mem_range] at ha hb; omega
      · intro j hj; simp only [Finset.mem_Icc] at hj; exact ⟨t - j, by simp; omega, by omega⟩
      · intro i hi
        simp only [Finset.mem_range] at hi
        have h1 : binomProb (2 * t) (2 * i) = binomProb (2 * t) (2 * (t - i)) := by
          rw [show 2 * (t - i) = 2 * t - 2 * i by omega]
          exact (binomProb_symm (by omega)).symm
        have h2 : binomProb (2 * t) (2 * i + 1) = binomProb (2 * t) (2 * (t - i) - 1) := by
          rw [show 2 * (t - i) - 1 = 2 * t - (2 * i + 1) by omega]
          exact (binomProb_symm (by omega)).symm
        rw [h1, h2]
    rw [hdiff_eq]
    calc l1NormMu A ((2 * binomProb (2 * t) (2 * t)) • (markovOp A ^ (2 * t + 1)) (pointMass A v) +
            ∑ i ∈ range t,
              (2 * (binomProb (2 * t) (2 * i) - binomProb (2 * t) (2 * i + 1))) •
                (markovOp A ^ (2 * i + 1)) (pointMass A v))
        ≤ l1NormMu A ((2 * binomProb (2 * t) (2 * t)) •
              (markovOp A ^ (2 * t + 1)) (pointMass A v)) +
          ∑ i ∈ range t,
            l1NormMu A ((2 * (binomProb (2 * t) (2 * i) - binomProb (2 * t) (2 * i + 1))) •
              (markovOp A ^ (2 * i + 1)) (pointMass A v)) :=
          (l1NormMu_add_le A _ _).trans (add_le_add le_rfl (l1NormMu_sum_le A _ _))
      _ = 2 * (binomProb (2 * t) (2 * t) +
            ∑ i ∈ range t, |binomProb (2 * t) (2 * i) - binomProb (2 * t) (2 * i + 1)|) := by
          simp_rw [l1NormMu_smul, hnorm_pow, mul_one]
          rw [abs_of_nonneg (mul_nonneg (by norm_num) (binomProb_nonneg (2 * t) (2 * t)))]
          simp_rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
          rw [mul_add, mul_sum]
      _ = 2 * binomProb (2 * t) t := by rw [hsymm_sum, binomProb_abs_diff_sum]
      _ ≤ Real.sqrt (2 / (t : ℝ)) := h2t_bound

private theorem inner_sqrt_markov_half_le {A : V → V → ℕ}
    {p q : V → ℝ} (hp : IsProbDensity A p) (hq : IsProbDensity A q)
    {t : ℕ} (ht : 0 < t)
    (hPQ : l1NormMu A (markovOp A p - q) ≤ Real.sqrt (2 / (t : ℝ))) :
    innerMu A (fun i ↦ Real.sqrt ((1 / 2 : ℝ) * p i))
      (markovOp A (fun i ↦ Real.sqrt ((1 / 2 : ℝ) * p i))) ≤
    (1 / 2 : ℝ) * Real.sqrt (2 - l1NormMu A (p - q)) +
      (1 / 2 : ℝ) * (2 / (t : ℝ)) ^ ((1 : ℝ) / 4) := by
  let g : V → ℝ := fun i ↦ (1 / 2 : ℝ) * p i
  let h : V → ℝ := fun i ↦ (1 / 2 : ℝ) * q i
  have hg_nn : ∀ i, 0 ≤ g i := fun i ↦ mul_nonneg (by norm_num) (hp.nonneg i)
  have hh_nn : ∀ i, 0 ≤ h i := fun i ↦ mul_nonneg (by norm_num) (hq.nonneg i)
  have hPg_nn : ∀ i, 0 ≤ markovOp A g i := markovOp_nonneg A hg_nn
  have h1 : innerMu A (fun i ↦ Real.sqrt (g i)) (markovOp A (fun i ↦ Real.sqrt (g i))) ≤
      innerMu A (fun i ↦ Real.sqrt (g i)) (fun i ↦ Real.sqrt (markovOp A g i)) := by
    rw [innerMu_eq_sum, innerMu_eq_sum]
    refine sum_le_sum fun i _ ↦ ?_
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (markovOp_sqrt_le A hg_nn i) (Real.sqrt_nonneg _))
      (degWeight_nonneg A i)
  have h2 : innerMu A (fun i ↦ Real.sqrt (g i)) (fun i ↦ Real.sqrt (markovOp A g i)) ≤
      innerMu A (fun i ↦ Real.sqrt (g i)) (fun i ↦ Real.sqrt (h i)) +
      l2NormMu A (fun i ↦ Real.sqrt (g i)) *
        l2NormMu A (fun i ↦ Real.sqrt (markovOp A g i) - Real.sqrt (h i)) := by
    have hsplit : innerMu A (fun i ↦ Real.sqrt (g i)) (fun i ↦ Real.sqrt (markovOp A g i)) =
        innerMu A (fun i ↦ Real.sqrt (g i)) (fun i ↦ Real.sqrt (h i)) +
        innerMu A (fun i ↦ Real.sqrt (g i))
          (fun i ↦ Real.sqrt (markovOp A g i) - Real.sqrt (h i)) := by
      rw [← innerMu_add_right]
      congr 1; ext i; simp
    rw [hsplit]
    linarith [innerMu_le_mul_l2NormMu A (fun i ↦ Real.sqrt (g i))
      (fun i ↦ Real.sqrt (markovOp A g i) - Real.sqrt (h i))]
  have hnorm_g : l2NormMu A (fun i ↦ Real.sqrt (g i)) = Real.sqrt (1 / 2 : ℝ) := by
    rw [l2NormMu_eq_sqrt, innerMu_eq_sum]
    congr 1
    calc ∑ i : V, degWeight A i * (Real.sqrt (g i) * Real.sqrt (g i))
        = ∑ i : V, degWeight A i * ((1 / 2 : ℝ) * p i) :=
          sum_congr rfl fun i _ ↦ by rw [Real.mul_self_sqrt (hg_nn i)]
      _ = (1 / 2 : ℝ) * ∑ i : V, degWeight A i * p i := by
          rw [mul_sum]; exact sum_congr rfl fun i _ ↦ by ring
      _ = (1 / 2 : ℝ) * l1NormMu A p := by rw [l1NormMu_eq_sum_of_nonneg hp.nonneg]
      _ = 1 / 2 := by rw [hp.l1Norm_eq_one, mul_one]
  have hdiff_l2 : l2NormMu A (fun i ↦ Real.sqrt (markovOp A g i) - Real.sqrt (h i)) ≤
      Real.sqrt ((1 / 2 : ℝ) * l1NormMu A (markovOp A p - q)) := by
    have hle := norm_sqrt_sub_le A hPg_nn hh_nn
    have hscale : markovOp A g - h = (1 / 2 : ℝ) • (markovOp A p - q) := by
      ext i
      have hg_smul : g = (1 / 2 : ℝ) • p := rfl
      rw [Pi.sub_apply, hg_smul, map_smul, Pi.smul_apply, Pi.smul_apply, Pi.sub_apply,
        smul_eq_mul, smul_eq_mul]
      simp [h, mul_sub]
    rw [hscale, l1NormMu_smul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hle
    exact hle
  have hterm1 : innerMu A (fun i ↦ Real.sqrt (g i)) (fun i ↦ Real.sqrt (h i)) ≤
      (1 / 2 : ℝ) * Real.sqrt (2 - l1NormMu A (p - q)) := by
    have heq : innerMu A (fun i ↦ Real.sqrt (g i)) (fun i ↦ Real.sqrt (h i)) =
        (1 / 2 : ℝ) * innerMu A (fun i ↦ Real.sqrt (p i)) (fun i ↦ Real.sqrt (q i)) := by
      rw [innerMu_eq_sum, innerMu_eq_sum, mul_sum]
      refine sum_congr rfl fun i _ ↦ ?_
      simp only [g, h, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      have hsq : Real.sqrt (1 / 2 : ℝ) * Real.sqrt (1 / 2 : ℝ) = 1 / 2 :=
        Real.mul_self_sqrt (by norm_num)
      calc degWeight A i * (Real.sqrt (1 / 2 : ℝ) * Real.sqrt (p i) *
              (Real.sqrt (1 / 2 : ℝ) * Real.sqrt (q i)))
          = degWeight A i * ((Real.sqrt (1 / 2 : ℝ) * Real.sqrt (1 / 2 : ℝ)) *
              (Real.sqrt (p i) * Real.sqrt (q i))) := by ring
        _ = (1 / 2 : ℝ) * (degWeight A i * (Real.sqrt (p i) * Real.sqrt (q i))) := by
            rw [hsq]; ring
    rw [heq]
    have his := inner_sqrt_le A hp hq
    linarith
  have hterm2 : Real.sqrt (1 / 2 : ℝ) * Real.sqrt ((1 / 2 : ℝ) * l1NormMu A (markovOp A p - q)) ≤
      (1 / 2 : ℝ) * (2 / (t : ℝ)) ^ ((1 : ℝ) / 4) := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 1 / 2), ← mul_assoc,
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 1 / 2 * (1 / 2)),
      Real.sqrt_mul_self (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    have hrt : Real.sqrt (l1NormMu A (markovOp A p - q)) ≤ (2 / (t : ℝ)) ^ ((1 : ℝ) / 4) := by
      calc Real.sqrt (l1NormMu A (markovOp A p - q))
          ≤ Real.sqrt (Real.sqrt (2 / (t : ℝ))) := Real.sqrt_le_sqrt hPQ
        _ = (2 / (t : ℝ)) ^ ((1 : ℝ) / 4) := by
            have htpos : (0 : ℝ) ≤ 2 / (t : ℝ) := by positivity
            rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul htpos]
            norm_num
    linarith
  calc innerMu A (fun i ↦ Real.sqrt (g i)) (markovOp A (fun i ↦ Real.sqrt (g i)))
      ≤ innerMu A (fun i ↦ Real.sqrt (g i)) (fun i ↦ Real.sqrt (h i)) +
        l2NormMu A (fun i ↦ Real.sqrt (g i)) *
          l2NormMu A (fun i ↦ Real.sqrt (markovOp A g i) - Real.sqrt (h i)) := h1.trans h2
    _ ≤ (1 / 2 : ℝ) * Real.sqrt (2 - l1NormMu A (p - q)) +
        Real.sqrt (1 / 2 : ℝ) * Real.sqrt ((1 / 2 : ℝ) * l1NormMu A (markovOp A p - q)) := by
        rw [hnorm_g]
        gcongr
    _ ≤ (1 / 2 : ℝ) * Real.sqrt (2 - l1NormMu A (p - q)) +
        (1 / 2 : ℝ) * (2 / (t : ℝ)) ^ ((1 : ℝ) / 4) := by linarith

/-- **Corollary 3.8** (`cor:Q_vs_PR`): for any `t ≥ 1` and non-isolated vertex `v`, letting
`γ = 2 - ‖Q_{2t} δ_v - R_{2t} δ_v‖₁`, we have
`⟨f_v^{(2t)}, P f_v^{(2t)}⟩ + ⟨√(W^{2t} δ_v), P √(W^{2t} δ_v)⟩ ≤ 2 √γ + 2 (2/t)^{1/4}`. -/
theorem cor_Q_vs_PR [DecidableEq V] {A : V → V → ℕ} (hA : IsMultigraph A)
    (hE : 0 < totalDoubledWeight A) {v : V} (hv : 0 < rowDeg A v) {t : ℕ} (ht : 0 < t) :
    let γ := 2 - l1NormMu A (evenOp A (2 * t) (pointMass A v) - oddOp A (2 * t) (pointMass A v))
    innerMu A (localBipFn A (2 * t) v) (markovOp A (localBipFn A (2 * t) v)) +
      innerMu A (fun i ↦ Real.sqrt ((lazyOp A ^ (2 * t)) (pointMass A v) i))
        (markovOp A (fun i ↦ Real.sqrt ((lazyOp A ^ (2 * t)) (pointMass A v) i))) ≤
      2 * Real.sqrt γ + 2 * (2 / (t : ℝ)) ^ ((1 : ℝ) / 4) := by
  intro γ
  let Qv := evenOp A (2 * t) (pointMass A v)
  let Rv := oddOp A (2 * t) (pointMass A v)
  let sg : V → ℝ := fun i ↦ Real.sqrt ((1 / 2 : ℝ) * Qv i)
  let sh : V → ℝ := fun i ↦ Real.sqrt ((1 / 2 : ℝ) * Rv i)
  have hQ_dens : IsProbDensity A Qv :=
    isProbDensity_evenOp hA (by omega) (isProbDensity_pointMass hE hv)
  have hR_dens : IsProbDensity A Rv :=
    isProbDensity_oddOp hA (by omega) (isProbDensity_pointMass hE hv)
  have hW_le : innerMu A (fun i ↦ Real.sqrt ((lazyOp A ^ (2 * t)) (pointMass A v) i))
      (markovOp A (fun i ↦ Real.sqrt ((lazyOp A ^ (2 * t)) (pointMass A v) i))) ≤
      innerMu A (sg + sh) (markovOp A (sg + sh)) := by
    have hpt : ∀ i : V, Real.sqrt ((lazyOp A ^ (2 * t)) (pointMass A v) i) ≤ sg i + sh i := by
      intro i
      have hsum : (lazyOp A ^ (2 * t)) (pointMass A v) i =
          (1 / 2 : ℝ) * Qv i + (1 / 2 : ℝ) * Rv i := by
        have h := congrFun (evenOp_add_oddOp A (2 * t) (pointMass A v)) i
        simpa [Qv, Rv, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using h.symm
      rw [hsum]
      refine Real.sqrt_le_iff.mpr ⟨add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), ?_⟩
      have hq_nn : 0 ≤ (1 / 2 : ℝ) * Qv i := mul_nonneg (by norm_num) (hQ_dens.nonneg i)
      have hr_nn : 0 ≤ (1 / 2 : ℝ) * Rv i := mul_nonneg (by norm_num) (hR_dens.nonneg i)
      have hsq : (sg i + sh i) ^ 2 = (1 / 2 : ℝ) * Qv i + (1 / 2 : ℝ) * Rv i + 2 * sg i * sh i := by
        simp only [sg, sh]
        have ha := Real.sq_sqrt hq_nn
        have hb := Real.sq_sqrt hr_nn
        nlinarith
      rw [hsq]
      have hprod : 0 ≤ sg i * sh i := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      linarith
    have hP_le : ∀ i : V,
        markovOp A (fun j ↦ Real.sqrt ((lazyOp A ^ (2 * t)) (pointMass A v) j)) i ≤
        markovOp A (sg + sh) i := fun i ↦ by
      have hsub := markovOp_nonneg A (f := (sg + sh) -
        fun j ↦ Real.sqrt ((lazyOp A ^ (2 * t)) (pointMass A v) j)) (fun j ↦ by
          simp only [Pi.sub_apply, Pi.add_apply]; linarith [hpt j]) i
      rw [map_sub, Pi.sub_apply] at hsub
      linarith
    rw [innerMu_eq_sum, innerMu_eq_sum]
    refine sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (degWeight_nonneg A i)
    exact mul_le_mul (hpt i) (hP_le i)
      (markovOp_nonneg A (fun j ↦ Real.sqrt_nonneg _) i)
      (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have hpar : innerMu A (localBipFn A (2 * t) v) (markovOp A (localBipFn A (2 * t) v)) +
      innerMu A (sg + sh) (markovOp A (sg + sh)) =
      2 * innerMu A sg (markovOp A sg) + 2 * innerMu A sh (markovOp A sh) := by
    have hf_eq : localBipFn A (2 * t) v = sg - sh := by
      ext i
      exact localBipFn_apply A (2 * t) v i
    rw [hf_eq, map_sub, map_add, innerMu_sub_left, innerMu_sub_right, innerMu_sub_right,
      innerMu_add_left, innerMu_add_right, innerMu_add_right]
    ring
  have hQR := lem_Q_vs_PR hA hE hv ht
  have h1 := inner_sqrt_markov_half_le hQ_dens hR_dens ht hQR.2
  have hsymm_l1 : l1NormMu A (Rv - Qv) = l1NormMu A (Qv - Rv) := by
    rw [show Rv - Qv = (-1 : ℝ) • (Qv - Rv) by ext i; simp, l1NormMu_smul]
    norm_num
  have hPQ_symm : l1NormMu A (markovOp A Rv - Qv) ≤ Real.sqrt (2 / (t : ℝ)) := by
    rw [show markovOp A Rv - Qv = (-1 : ℝ) • (Qv - markovOp A Rv) by ext i; simp, l1NormMu_smul]
    simpa using hQR.1
  have h2 := inner_sqrt_markov_half_le hR_dens hQ_dens ht hPQ_symm
  rw [hsymm_l1] at h2
  linarith

end RemovingParity

/-! ### Section 3.4: Relative Entropy Mixing (`lem:JS_Hellinger`, `cor:JS_Hellinger`) -/

section EntropyMixing

/-- Relative entropy `\mathrm{Ent}_\mu(g) = \mathbb{E}_{i \sim \mu}[g(i) \log_2 g(i)]`. -/
noncomputable def relEntropyMu (A : V → V → ℕ) (g : V → ℝ) : ℝ :=
  ∑ i : V, degWeight A i * phiInfo (g i)

theorem relEntropyMu_nonneg {A : V → V → ℕ} (hE : 0 < totalDoubledWeight A) {g : V → ℝ}
    (hg : IsProbDensity A g) : 0 ≤ relEntropyMu A g := by
  unfold relEntropyMu
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlb : ∑ i : V, degWeight A i * ((g i - 1) / Real.log 2) ≤
      ∑ i : V, degWeight A i * phiInfo (g i) :=
    sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_left (self_sub_one_div_log_two_le_phiInfo (hg.nonneg i))
        (degWeight_nonneg A i)
  have hzero : ∑ i : V, degWeight A i * ((g i - 1) / Real.log 2) = 0 := by
    have hfact : ∑ i : V, degWeight A i * ((g i - 1) / Real.log 2) =
        ((∑ i : V, degWeight A i * g i) - ∑ i : V, degWeight A i) / Real.log 2 := by
      rw [sub_div, sum_div, sum_div, ← sum_sub_distrib]
      refine sum_congr rfl fun i _ ↦ by ring
    rw [hfact, ← l1NormMu_eq_sum_of_nonneg hg.nonneg, hg.l1Norm_eq_one, sum_degWeight hE,
      sub_self, zero_div]
  linarith

theorem relEntropyMu_pointMass [DecidableEq V] {A : V → V → ℕ} (hE : 0 < totalDoubledWeight A)
    {v : V} (hv : 0 < rowDeg A v) :
    relEntropyMu A (pointMass A v) = Real.logb 2 (1 / degWeight A v) := by
  unfold relEntropyMu
  rw [sum_eq_single v]
  · rw [pointMass_self hv, phiInfo_eq]
    have hpos : 0 < degWeight A v := (degWeight_pos_iff hE v).mpr hv
    rw [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul, one_div]
  · intro i _ hiv
    rw [pointMass_ne A hiv, phiInfo_zero, mul_zero]
  · intro h; exact absurd (Finset.mem_univ v) h

/-- **Equation (`eq:JS_Hellinger`)**: for any probability density `g`,
`1 - ⟨√g, P √g⟩ ≤ Ent_μ(g) - Ent_μ(W g)`. -/
theorem relEntropy_contraction_hellinger {A : V → V → ℕ} (hA : IsMultigraph A)
    {g : V → ℝ} (hg : IsProbDensity A g) :
    1 - innerMu A (fun i ↦ Real.sqrt (g i)) (markovOp A (fun i ↦ Real.sqrt (g i))) ≤
      relEntropyMu A g - relEntropyMu A (lazyOp A g) := by
  have hpt : ∀ i : V,
      degWeight A i * phiInfo (lazyOp A g i) ≤
        degWeight A i *
          ((1 / 2 : ℝ) * phiInfo (g i) + (1 / 2 : ℝ) * markovOp A (fun j ↦ phiInfo (g j)) i +
            Real.sqrt (g i) * markovOp A (fun j ↦ Real.sqrt (g j)) i -
            (1 / 2 : ℝ) * g i - (1 / 2 : ℝ) * markovOp A g i) := by
    intro i
    by_cases hi : 0 < rowDeg A i
    · refine mul_le_mul_of_nonneg_left ?_ (degWeight_nonneg A i)
      have hd : (0 : ℝ) < (rowDeg A i : ℝ) := by exact_mod_cast hi
      let w : V → ℝ := fun j ↦ (A i j : ℝ) / (rowDeg A i : ℝ)
      have hw_nn : ∀ j ∈ (Finset.univ : Finset V), 0 ≤ w j := fun j _ ↦ by positivity
      have hw_sum : ∑ j ∈ (Finset.univ : Finset V), w j = 1 := by
        simp only [w, ← sum_div]
        have hnum : ∑ j : V, (A i j : ℝ) = (rowDeg A i : ℝ) := by simp [rowDeg]
        rw [hnum, div_self hd.ne']
      have hW_eq : lazyOp A g i = ∑ j : V, w j • ((g i + g j) / 2) := by
        rw [lazyOp_apply, markovOp_apply]
        simp only [w, smul_eq_mul]
        have hexp : ∑ j : V, (A i j : ℝ) / (rowDeg A i : ℝ) * ((g i + g j) / 2) =
            (1 / 2 : ℝ) * (g i * ((∑ j : V, (A i j : ℝ)) / (rowDeg A i : ℝ)) +
              (∑ j : V, (A i j : ℝ) * g j) / (rowDeg A i : ℝ)) := by
          rw [sum_div, sum_div, mul_sum, ← sum_add_distrib, mul_sum]
          refine sum_congr rfl fun j _ ↦ by ring
        rw [hexp]
        have hnum : ∑ j : V, (A i j : ℝ) = (rowDeg A i : ℝ) := by simp [rowDeg]
        rw [hnum, div_self hd.ne', mul_one]
      have hjensen : phiInfo (lazyOp A g i) ≤ ∑ j : V, w j * phiInfo ((g i + g j) / 2) := by
        rw [hW_eq]
        simpa [smul_eq_mul] using convexOn_phiInfo.map_sum_le hw_nn hw_sum
          (fun j _ ↦ Set.mem_Ici.mpr (by linarith [hg.nonneg i, hg.nonneg j]))
      have htwo : ∑ j : V, w j * phiInfo ((g i + g j) / 2) ≤
          ∑ j : V, w j *
            ((1 / 2 : ℝ) * phiInfo (g i) + (1 / 2 : ℝ) * phiInfo (g j) +
              Real.sqrt (g i * g j) - (1 / 2 : ℝ) * g i - (1 / 2 : ℝ) * g j) := by
        refine sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_ (hw_nn j (Finset.mem_univ j))
        linarith [two_point_information_ineq (hg.nonneg i) (hg.nonneg j)]
      have heval : ∑ j : V, w j *
          ((1 / 2 : ℝ) * phiInfo (g i) + (1 / 2 : ℝ) * phiInfo (g j) +
            Real.sqrt (g i * g j) - (1 / 2 : ℝ) * g i - (1 / 2 : ℝ) * g j) =
          (1 / 2 : ℝ) * phiInfo (g i) + (1 / 2 : ℝ) * markovOp A (fun j ↦ phiInfo (g j)) i +
            Real.sqrt (g i) * markovOp A (fun j ↦ Real.sqrt (g j)) i -
            (1 / 2 : ℝ) * g i - (1 / 2 : ℝ) * markovOp A g i := by
        have hmark : ∀ f : V → ℝ, ∑ j : V, w j * f j = markovOp A f i := fun f ↦ by
          rw [markovOp_apply, sum_div]
          refine sum_congr rfl fun j _ ↦ by simp only [w]; ring
        have hsq : ∀ j : V, Real.sqrt (g i * g j) = Real.sqrt (g i) * Real.sqrt (g j) :=
          fun j ↦ Real.sqrt_mul (hg.nonneg i) (g j)
        simp_rw [hsq]
        have hsplit : ∑ j : V, w j *
            ((1 / 2 : ℝ) * phiInfo (g i) + (1 / 2 : ℝ) * phiInfo (g j) +
              Real.sqrt (g i) * Real.sqrt (g j) - (1 / 2 : ℝ) * g i - (1 / 2 : ℝ) * g j) =
            ((1 / 2 : ℝ) * phiInfo (g i) - (1 / 2 : ℝ) * g i) * (∑ j : V, w j) +
            (1 / 2 : ℝ) * (∑ j : V, w j * phiInfo (g j)) +
            Real.sqrt (g i) * (∑ j : V, w j * Real.sqrt (g j)) -
            (1 / 2 : ℝ) * (∑ j : V, w j * g j) := by
          simp_rw [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
          refine sum_congr rfl fun j _ ↦ by ring
        rw [hsplit, hw_sum, mul_one, hmark, hmark, hmark]
        ring
      linarith
    · have hi0 : rowDeg A i = 0 := by omega
      simp [degWeight_eq, hi0]
  have hsum := sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hpt i
  have hrhs : ∑ i : V, degWeight A i *
      ((1 / 2 : ℝ) * phiInfo (g i) + (1 / 2 : ℝ) * markovOp A (fun j ↦ phiInfo (g j)) i +
        Real.sqrt (g i) * markovOp A (fun j ↦ Real.sqrt (g j)) i -
        (1 / 2 : ℝ) * g i - (1 / 2 : ℝ) * markovOp A g i) =
      relEntropyMu A g +
        innerMu A (fun i ↦ Real.sqrt (g i)) (markovOp A (fun i ↦ Real.sqrt (g i))) - 1 := by
    have hsplit : ∑ i : V, degWeight A i *
        ((1 / 2 : ℝ) * phiInfo (g i) + (1 / 2 : ℝ) * markovOp A (fun j ↦ phiInfo (g j)) i +
          Real.sqrt (g i) * markovOp A (fun j ↦ Real.sqrt (g j)) i -
          (1 / 2 : ℝ) * g i - (1 / 2 : ℝ) * markovOp A g i) =
        (1 / 2 : ℝ) * (∑ i : V, degWeight A i * phiInfo (g i)) +
        (1 / 2 : ℝ) * (∑ i : V, degWeight A i * markovOp A (fun j ↦ phiInfo (g j)) i) +
        (∑ i : V, degWeight A i * (Real.sqrt (g i) * markovOp A (fun j ↦ Real.sqrt (g j)) i)) -
        (1 / 2 : ℝ) * (∑ i : V, degWeight A i * g i) -
        (1 / 2 : ℝ) * (∑ i : V, degWeight A i * markovOp A g i) := by
      simp_rw [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
      refine sum_congr rfl fun i _ ↦ by ring
    rw [hsplit, sum_degWeight_mul_markovOp hA (fun j ↦ phiInfo (g j)),
      sum_degWeight_mul_markovOp hA g, ← l1NormMu_eq_sum_of_nonneg hg.nonneg, hg.l1Norm_eq_one,
      ← innerMu_eq_sum]
    unfold relEntropyMu
    ring
  unfold relEntropyMu at hrhs ⊢
  linarith

private theorem one_sub_inner_sqrt_markov_nonneg {A : V → V → ℕ} (hA : IsMultigraph A)
    {g : V → ℝ} (hg : IsProbDensity A g) :
    0 ≤ 1 - innerMu A (fun i ↦ Real.sqrt (g i)) (markovOp A (fun i ↦ Real.sqrt (g i))) := by
  have hnorm : l2NormMu A (fun i ↦ Real.sqrt (g i)) = 1 := by
    rw [l2NormMu_eq_sqrt, innerMu_eq_sum]
    have h1 : ∑ i : V, degWeight A i * (Real.sqrt (g i) * Real.sqrt (g i)) = 1 := by
      calc ∑ i : V, degWeight A i * (Real.sqrt (g i) * Real.sqrt (g i))
          = ∑ i : V, degWeight A i * g i :=
            sum_congr rfl fun i _ ↦ by rw [Real.mul_self_sqrt (hg.nonneg i)]
        _ = l1NormMu A g := (l1NormMu_eq_sum_of_nonneg hg.nonneg).symm
        _ = 1 := hg.l1Norm_eq_one
    rw [h1, Real.sqrt_one]
  have hle : innerMu A (fun i ↦ Real.sqrt (g i)) (markovOp A (fun i ↦ Real.sqrt (g i))) ≤ 1 := by
    calc innerMu A (fun i ↦ Real.sqrt (g i)) (markovOp A (fun i ↦ Real.sqrt (g i)))
        ≤ l2NormMu A (fun i ↦ Real.sqrt (g i)) *
            l2NormMu A (markovOp A (fun i ↦ Real.sqrt (g i))) := innerMu_le_mul_l2NormMu A _ _
      _ ≤ l2NormMu A (fun i ↦ Real.sqrt (g i)) * l2NormMu A (fun i ↦ Real.sqrt (g i)) :=
          mul_le_mul_of_nonneg_left (l2NormMu_markovOp_le hA _) (l2NormMu_nonneg A _)
      _ = 1 := by rw [hnorm, mul_one]
  linarith

/-- **Lemma 3.9** (`lem:JS_Hellinger`): for any non-isolated vertex `v`, the series
`\sum_{r=0}^{\infty} (1 - \langle \sqrt{W^r \delta_v}, P \sqrt{W^r \delta_v} \rangle)`
converges and is bounded by `\log_2(1 / \mu(\{v\}))`. -/
theorem lem_JS_Hellinger [DecidableEq V] {A : V → V → ℕ} (hA : IsMultigraph A)
    (hE : 0 < totalDoubledWeight A) {v : V} (hv : 0 < rowDeg A v) :
    Summable (fun r : ℕ ↦
      1 - innerMu A (fun i ↦ Real.sqrt ((lazyOp A ^ r) (pointMass A v) i))
        (markovOp A (fun i ↦ Real.sqrt ((lazyOp A ^ r) (pointMass A v) i)))) ∧
    ∑' r : ℕ, (1 - innerMu A (fun i ↦ Real.sqrt ((lazyOp A ^ r) (pointMass A v) i))
        (markovOp A (fun i ↦ Real.sqrt ((lazyOp A ^ r) (pointMass A v) i)))) ≤
      Real.logb 2 (1 / degWeight A v) := by
  let a : ℕ → ℝ := fun r ↦
    1 - innerMu A (fun i ↦ Real.sqrt ((lazyOp A ^ r) (pointMass A v) i))
      (markovOp A (fun i ↦ Real.sqrt ((lazyOp A ^ r) (pointMass A v) i)))
  have hdens : ∀ r : ℕ, IsProbDensity A ((lazyOp A ^ r) (pointMass A v)) := fun r ↦
    isProbDensity_lazyOp_pow hA r (isProbDensity_pointMass hE hv)
  have ha_nn : ∀ r : ℕ, 0 ≤ a r := fun r ↦ one_sub_inner_sqrt_markov_nonneg hA (hdens r)
  have hpart : ∀ N : ℕ, ∑ r ∈ range N, a r ≤ Real.logb 2 (1 / degWeight A v) := by
    intro N
    have hstep : ∑ r ∈ range N, a r ≤
        ∑ r ∈ range N, (relEntropyMu A ((lazyOp A ^ r) (pointMass A v)) -
          relEntropyMu A ((lazyOp A ^ (r + 1)) (pointMass A v))) := by
      refine sum_le_sum fun r _ ↦ ?_
      have hsucc : (lazyOp A ^ (r + 1)) (pointMass A v) =
          lazyOp A ((lazyOp A ^ r) (pointMass A v)) := by
        rw [pow_succ', mul_apply_eq_comp]
      rw [hsucc]
      exact relEntropy_contraction_hellinger hA (hdens r)
    have htele : ∑ r ∈ range N, (relEntropyMu A ((lazyOp A ^ r) (pointMass A v)) -
        relEntropyMu A ((lazyOp A ^ (r + 1)) (pointMass A v))) =
        relEntropyMu A ((lazyOp A ^ 0) (pointMass A v)) -
          relEntropyMu A ((lazyOp A ^ N) (pointMass A v)) :=
      sum_range_sub' (fun r ↦ relEntropyMu A ((lazyOp A ^ r) (pointMass A v))) N
    have h0 : relEntropyMu A ((lazyOp A ^ 0) (pointMass A v)) =
        Real.logb 2 (1 / degWeight A v) := by
      rw [pow_zero, one_apply_eq_self, relEntropyMu_pointMass hE hv]
    have hN := relEntropyMu_nonneg hE (hdens N)
    linarith
  exact ⟨summable_of_sum_range_le ha_nn hpart, Real.tsum_le_of_sum_range_le ha_nn hpart⟩

/-- **Corollary 3.10** (`cor:JS_Hellinger`): for any `t ≥ 1` and non-isolated vertex `v`,
letting `γ = 2 - ‖Q_{4t} δ_v - R_{4t} δ_v‖₁`, we have
`(1/t) ∑_{r=t}^{2t-1} (⟨f_v^{(2r)}, P f_v^{(2r)}⟩ + 1) ≤
  2 √γ + 2 (2/t)^{1/4} + (1/t) log₂(1 / μ({v}))`. -/
theorem cor_JS_Hellinger [DecidableEq V] {A : V → V → ℕ} (hA : IsMultigraph A)
    (hE : 0 < totalDoubledWeight A) {v : V} (hv : 0 < rowDeg A v) {t : ℕ} (ht : 0 < t) :
    let γ := 2 - l1NormMu A (evenOp A (4 * t) (pointMass A v) - oddOp A (4 * t) (pointMass A v))
    (1 / (t : ℝ)) * ∑ r ∈ Finset.Ico t (2 * t),
      (innerMu A (localBipFn A (2 * r) v) (markovOp A (localBipFn A (2 * r) v)) + 1) ≤
      2 * Real.sqrt γ + 2 * (2 / (t : ℝ)) ^ ((1 : ℝ) / 4) +
        (1 / (t : ℝ)) * Real.logb 2 (1 / degWeight A v) := by
  intro γ
  have htpos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
  have hcard : (Finset.Ico t (2 * t)).card = t := by
    rw [Nat.card_Ico]; omega
  have hpart1 : (1 / (t : ℝ)) * ∑ r ∈ Finset.Ico t (2 * t),
      (innerMu A (localBipFn A (2 * r) v) (markovOp A (localBipFn A (2 * r) v)) +
        innerMu A (fun i ↦ Real.sqrt ((lazyOp A ^ (2 * r)) (pointMass A v) i))
          (markovOp A (fun i ↦ Real.sqrt ((lazyOp A ^ (2 * r)) (pointMass A v) i)))) ≤
      2 * Real.sqrt γ + 2 * (2 / (t : ℝ)) ^ ((1 : ℝ) / 4) := by
    have hsum : ∑ r ∈ Finset.Ico t (2 * t),
        (innerMu A (localBipFn A (2 * r) v) (markovOp A (localBipFn A (2 * r) v)) +
          innerMu A (fun i ↦ Real.sqrt ((lazyOp A ^ (2 * r)) (pointMass A v) i))
            (markovOp A (fun i ↦ Real.sqrt ((lazyOp A ^ (2 * r)) (pointMass A v) i)))) ≤
        (t : ℝ) * (2 * Real.sqrt γ + 2 * (2 / (t : ℝ)) ^ ((1 : ℝ) / 4)) := by
      calc ∑ r ∈ Finset.Ico t (2 * t),
              (innerMu A (localBipFn A (2 * r) v) (markovOp A (localBipFn A (2 * r) v)) +
                innerMu A (fun i ↦ Real.sqrt ((lazyOp A ^ (2 * r)) (pointMass A v) i))
                  (markovOp A (fun i ↦ Real.sqrt ((lazyOp A ^ (2 * r)) (pointMass A v) i))))
          ≤ ∑ _r ∈ Finset.Ico t (2 * t), (2 * Real.sqrt γ + 2 * (2 / (t : ℝ)) ^ ((1 : ℝ) / 4)) := by
            refine sum_le_sum fun r hr ↦ ?_
            simp only [Finset.mem_Ico] at hr
            have hrpos : 0 < r := by omega
            have hcor := cor_Q_vs_PR hA hE hv hrpos
            have hγ_le : 2 - l1NormMu A (evenOp A (2 * r) (pointMass A v) -
                oddOp A (2 * r) (pointMass A v)) ≤ γ := by
              have hanti := l1NormMu_evenOp_sub_oddOp_antitone hA (show 2 * r ≤ 4 * t by omega)
                (pointMass A v)
              linarith
            have hrt_le : (2 / (r : ℝ)) ^ ((1 : ℝ) / 4) ≤ (2 / (t : ℝ)) ^ ((1 : ℝ) / 4) := by
              refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
              have hr_ge : (t : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr.1
              exact div_le_div_of_nonneg_left (by norm_num) htpos hr_ge
            have hsq_le : Real.sqrt (2 - l1NormMu A (evenOp A (2 * r) (pointMass A v) -
                oddOp A (2 * r) (pointMass A v))) ≤ Real.sqrt γ := Real.sqrt_le_sqrt hγ_le
            linarith
        _ = (t : ℝ) * (2 * Real.sqrt γ + 2 * (2 / (t : ℝ)) ^ ((1 : ℝ) / 4)) := by
            rw [sum_const, hcard, nsmul_eq_mul]
    rw [one_div_mul_eq_div, div_le_iff₀ htpos]
    linarith
  have hpart2 : (1 / (t : ℝ)) * ∑ r ∈ Finset.Ico t (2 * t),
      (1 - innerMu A (fun i ↦ Real.sqrt ((lazyOp A ^ (2 * r)) (pointMass A v) i))
        (markovOp A (fun i ↦ Real.sqrt ((lazyOp A ^ (2 * r)) (pointMass A v) i)))) ≤
      (1 / (t : ℝ)) * Real.logb 2 (1 / degWeight A v) := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    let a : ℕ → ℝ := fun k ↦
      1 - innerMu A (fun i ↦ Real.sqrt ((lazyOp A ^ k) (pointMass A v) i))
        (markovOp A (fun i ↦ Real.sqrt ((lazyOp A ^ k) (pointMass A v) i)))
    have ha_nn : ∀ k : ℕ, 0 ≤ a k := fun k ↦
      one_sub_inner_sqrt_markov_nonneg hA
        (isProbDensity_lazyOp_pow hA k (isProbDensity_pointMass hE hv))
    have hJS := lem_JS_Hellinger hA hE hv
    have himg : ∑ r ∈ Finset.Ico t (2 * t), a (2 * r) =
        ∑ k ∈ (Finset.Ico t (2 * t)).image (fun r ↦ 2 * r), a k := by
      rw [sum_image (by intro x _ y _ h; dsimp only at h; omega)]
    have hle_tsum : ∑ k ∈ (Finset.Ico t (2 * t)).image (fun r ↦ 2 * r), a k ≤ ∑' k : ℕ, a k :=
      hJS.1.sum_le_tsum _ (fun k _ ↦ ha_nn k)
    exact himg.le.trans (hle_tsum.trans hJS.2)
  have hadd : (1 / (t : ℝ)) * ∑ r ∈ Finset.Ico t (2 * t),
      (innerMu A (localBipFn A (2 * r) v) (markovOp A (localBipFn A (2 * r) v)) + 1) =
      (1 / (t : ℝ)) * ∑ r ∈ Finset.Ico t (2 * t),
        (innerMu A (localBipFn A (2 * r) v) (markovOp A (localBipFn A (2 * r) v)) +
          innerMu A (fun i ↦ Real.sqrt ((lazyOp A ^ (2 * r)) (pointMass A v) i))
            (markovOp A (fun i ↦ Real.sqrt ((lazyOp A ^ (2 * r)) (pointMass A v) i)))) +
      (1 / (t : ℝ)) * ∑ r ∈ Finset.Ico t (2 * t),
        (1 - innerMu A (fun i ↦ Real.sqrt ((lazyOp A ^ (2 * r)) (pointMass A v) i))
          (markovOp A (fun i ↦ Real.sqrt ((lazyOp A ^ (2 * r)) (pointMass A v) i)))) := by
    rw [← mul_add, ← sum_add_distrib]
    congr 1
    refine sum_congr rfl fun r _ ↦ by ring
  linarith

end EntropyMixing

/-! ### Section 3.5: Concluding `thm:SDP` and `thm:main` -/

section MainTheorems

private theorem sum_degWeight_mul_logb_inv_le {A : V → V → ℕ} (hE : 0 < totalDoubledWeight A) :
    ∑ v : V, degWeight A v * Real.logb 2 (1 / degWeight A v) ≤ Real.logb 2 (Fintype.card V) := by
  have hn_pos : 0 < Fintype.card V := by
    by_contra h0
    have hcard : Fintype.card V = 0 := by omega
    have : IsEmpty V := Fintype.card_eq_zero_iff.mp hcard
    have hzero : totalDoubledWeight A = 0 := by
      simp [totalDoubledWeight]
    omega
  have hn : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast hn_pos
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hdiff : (∑ v : V, degWeight A v * Real.logb 2 (1 / degWeight A v)) -
      Real.logb 2 (Fintype.card V) ≤ 0 := by
    have hlog_sum : Real.logb 2 (Fintype.card V) =
        ∑ v : V, degWeight A v * Real.logb 2 (Fintype.card V) := by
      rw [← sum_mul, sum_degWeight hE, one_mul]
    have hrew : (∑ v : V, degWeight A v * Real.logb 2 (1 / degWeight A v)) -
        Real.logb 2 (Fintype.card V) =
        (∑ v : V, degWeight A v * Real.log (1 / ((Fintype.card V : ℝ) * degWeight A v))) /
          Real.log 2 := by
      rw [hlog_sum, ← sum_sub_distrib, sum_div]
      refine sum_congr rfl fun v _ ↦ ?_
      by_cases hv : 0 < rowDeg A v
      · have hμ : 0 < degWeight A v := (degWeight_pos_iff hE v).mpr hv
        simp only [Real.logb]
        rw [show (1 : ℝ) / ((Fintype.card V : ℝ) * degWeight A v) =
            (1 / degWeight A v) / (Fintype.card V : ℝ) by field_simp [hn.ne', hμ.ne'],
          Real.log_div (one_div_pos.mpr hμ).ne' hn.ne']
        ring
      · have hv0 : rowDeg A v = 0 := by omega
        simp [degWeight_eq, hv0]
    rw [hrew]
    refine div_nonpos_of_nonpos_of_nonneg ?_ hlog2.le
    calc ∑ v : V, degWeight A v * Real.log (1 / ((Fintype.card V : ℝ) * degWeight A v))
        ≤ ∑ v : V, (if 0 < rowDeg A v then (1 / (Fintype.card V : ℝ)) - degWeight A v else 0) := by
          refine sum_le_sum fun v _ ↦ ?_
          by_cases hv : 0 < rowDeg A v
          · simp only [hv, ↓reduceIte]
            have hμ : 0 < degWeight A v := (degWeight_pos_iff hE v).mpr hv
            have hlog := Real.log_le_sub_one_of_pos
              (one_div_pos.mpr (mul_pos hn hμ))
            have hmul := mul_le_mul_of_nonneg_left hlog hμ.le
            have hcancel : degWeight A v * (1 / ((Fintype.card V : ℝ) * degWeight A v) - 1) =
                1 / (Fintype.card V : ℝ) - degWeight A v := by
              field_simp [hn.ne', hμ.ne']
            linarith
          · have hv0 : rowDeg A v = 0 := by omega
            simp [degWeight_eq, hv0]
      _ ≤ ∑ v : V, ((1 / (Fintype.card V : ℝ)) - degWeight A v) := by
          refine sum_le_sum fun v _ ↦ ?_
          split_ifs with hv
          · exact le_rfl
          · have hv0 : rowDeg A v = 0 := by omega
            simp only [degWeight_eq, hv0, Nat.cast_zero, zero_div, sub_zero]
            positivity
      _ = 0 := by
          rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, sum_degWeight hE]
          field_simp [hn.ne']
          ring
  linarith

/-- **Theorem 3.11** (`thm:SDP`): for any `ε ∈ (0, 1)` and `t ≥ 2 ε⁻² log₂ n` on a multigraph
with `n ≥ 2` vertices and `|E| ≥ 1`, if `BipTest(G, 4t, ε)` rejects with probability at most
`2 / 3`, then `BasicSDP_A` has value at least `1 - 3 √ε`. -/
theorem thm_SDP {A : V → V → ℕ} (hA : IsMultigraph A) (hE : 0 < totalDoubledWeight A)
    (hn : 2 ≤ Fintype.card V) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    {t : ℕ} (ht : 2 * ε⁻¹ ^ 2 * Real.logb 2 (Fintype.card V) ≤ (t : ℝ))
    (hrej : (bipTest A hE (4 * t) ε false).toReal ≤ 2 / 3) :
    1 - 3 * Real.sqrt ε ≤ basicSDPOpt A := by
  classical
  have hlog_ge1 : (1 : ℝ) ≤ Real.logb 2 (Fintype.card V) := by
    have hn2 : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hn
    rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) hn2
  have ht_ge_eps : 2 * ε⁻¹ ^ 2 ≤ (t : ℝ) := by
    have hpos : 0 ≤ 2 * ε⁻¹ ^ 2 := by positivity
    nlinarith
  have ht_pos_real : (0 : ℝ) < (t : ℝ) := by
    have : 0 < 2 * ε⁻¹ ^ 2 := by positivity
    linarith
  have ht_pos : 0 < t := by exact_mod_cast ht_pos_real
  have hcor_clash := cor_even_odd_clash hA hE (show 0 < 4 * t by omega) hε0 hε1 hrej
  let γ : V → ℝ := fun v ↦
    2 - l1NormMu A (evenOp A (4 * t) (pointMass A v) - oddOp A (4 * t) (pointMass A v))
  have hγ_nn : ∀ v : V, 0 < rowDeg A v → 0 ≤ γ v := fun v hv ↦ by
    have hle := l1NormMu_evenOp_sub_oddOp_le hA (4 * t) (pointMass A v)
    rw [(isProbDensity_pointMass hE hv).l1Norm_eq_one, mul_one] at hle
    linarith
  have hsqrt_avg : ∑ v : V, degWeight A v * Real.sqrt (γ v) ≤ Real.sqrt (2 * ε) := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset V)
      (fun v ↦ Real.sqrt (degWeight A v))
      (fun v ↦ Real.sqrt (degWeight A v) * Real.sqrt (γ v))
    have hL : ∑ v : V, Real.sqrt (degWeight A v) * (Real.sqrt (degWeight A v) * Real.sqrt (γ v)) =
        ∑ v : V, degWeight A v * Real.sqrt (γ v) := by
      refine sum_congr rfl fun v _ ↦ ?_
      rw [← mul_assoc, Real.mul_self_sqrt (degWeight_nonneg A v)]
    have hR1 : ∑ v : V, Real.sqrt (degWeight A v) ^ 2 = 1 := by
      have hsq : ∑ v : V, Real.sqrt (degWeight A v) ^ 2 = ∑ v : V, degWeight A v :=
        sum_congr rfl fun v _ ↦ Real.sq_sqrt (degWeight_nonneg A v)
      rw [hsq, sum_degWeight hE]
    have hR2 : ∑ v : V, (Real.sqrt (degWeight A v) * Real.sqrt (γ v)) ^ 2 =
        ∑ v : V, degWeight A v * γ v := by
      refine sum_congr rfl fun v _ ↦ ?_
      by_cases hv : 0 < rowDeg A v
      · rw [mul_pow, Real.sq_sqrt (degWeight_nonneg A v), Real.sq_sqrt (hγ_nn v hv)]
      · have hv0 : rowDeg A v = 0 := by omega
        simp [degWeight_eq, hv0]
    rw [hL, hR1, one_mul, hR2] at hcs
    exact Real.le_sqrt_of_sq_le (hcs.trans hcor_clash)
  have havg : (1 / (t : ℝ)) * ∑ r ∈ Finset.Ico t (2 * t),
      ∑ v : V, degWeight A v *
        (innerMu A (localBipFn A (2 * r) v) (markovOp A (localBipFn A (2 * r) v)) + 1) ≤
      6 * Real.sqrt ε := by
    have hswap : (1 / (t : ℝ)) * ∑ r ∈ Finset.Ico t (2 * t),
        ∑ v : V, degWeight A v *
          (innerMu A (localBipFn A (2 * r) v) (markovOp A (localBipFn A (2 * r) v)) + 1) =
        ∑ v : V, degWeight A v *
          ((1 / (t : ℝ)) * ∑ r ∈ Finset.Ico t (2 * t),
            (innerMu A (localBipFn A (2 * r) v) (markovOp A (localBipFn A (2 * r) v)) + 1)) := by
      rw [sum_comm, mul_sum]
      refine sum_congr rfl fun v _ ↦ ?_
      rw [← mul_sum]
      ring
    rw [hswap]
    have hstep1 : ∑ v : V, degWeight A v *
        ((1 / (t : ℝ)) * ∑ r ∈ Finset.Ico t (2 * t),
          (innerMu A (localBipFn A (2 * r) v) (markovOp A (localBipFn A (2 * r) v)) + 1)) ≤
        ∑ v : V, degWeight A v *
          (2 * Real.sqrt (γ v) + 2 * (2 / (t : ℝ)) ^ ((1 : ℝ) / 4) +
            (1 / (t : ℝ)) * Real.logb 2 (1 / degWeight A v)) := by
      refine sum_le_sum fun v _ ↦ ?_
      by_cases hv : 0 < rowDeg A v
      · exact mul_le_mul_of_nonneg_left (cor_JS_Hellinger hA hE hv ht_pos) (degWeight_nonneg A v)
      · have hv0 : rowDeg A v = 0 := by omega
        simp [degWeight_eq, hv0]
    have hstep2 : ∑ v : V, degWeight A v *
        (2 * Real.sqrt (γ v) + 2 * (2 / (t : ℝ)) ^ ((1 : ℝ) / 4) +
          (1 / (t : ℝ)) * Real.logb 2 (1 / degWeight A v)) =
        2 * (∑ v : V, degWeight A v * Real.sqrt (γ v)) +
        2 * (2 / (t : ℝ)) ^ ((1 : ℝ) / 4) +
        (1 / (t : ℝ)) * ∑ v : V, degWeight A v * Real.logb 2 (1 / degWeight A v) := by
      have hconst : ∑ v : V, degWeight A v * (2 * (2 / (t : ℝ)) ^ ((1 : ℝ) / 4)) =
          2 * (2 / (t : ℝ)) ^ ((1 : ℝ) / 4) := by
        rw [← sum_mul, sum_degWeight hE, one_mul]
      have hdist : ∑ v : V, degWeight A v *
          (2 * Real.sqrt (γ v) + 2 * (2 / (t : ℝ)) ^ ((1 : ℝ) / 4) +
            (1 / (t : ℝ)) * Real.logb 2 (1 / degWeight A v)) =
          (∑ v : V, degWeight A v * (2 * Real.sqrt (γ v))) +
          (∑ v : V, degWeight A v * (2 * (2 / (t : ℝ)) ^ ((1 : ℝ) / 4))) +
          (∑ v : V, degWeight A v * ((1 / (t : ℝ)) * Real.logb 2 (1 / degWeight A v))) := by
        simp_rw [mul_add, sum_add_distrib]
      rw [hdist, hconst, mul_sum, mul_sum]
      congr 1
      · congr 1
        refine sum_congr rfl fun v _ ↦ by ring
      · refine sum_congr rfl fun v _ ↦ by ring
    have hb1 : 2 * Real.sqrt (2 * ε) ≤ 3 * Real.sqrt ε := by
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
      have hsq2 : 2 * Real.sqrt 2 ≤ 3 := by
        have h : (2 * Real.sqrt 2) ^ 2 ≤ 3 ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
        nlinarith [Real.sqrt_nonneg 2]
      nlinarith [Real.sqrt_nonneg ε]
    have hb2 : (2 / (t : ℝ)) ^ ((1 : ℝ) / 4) ≤ Real.sqrt ε := by
      have h2t : 2 / (t : ℝ) ≤ ε ^ 2 := by
        rw [div_le_iff₀ ht_pos_real]
        have hmul : 2 * ε⁻¹ ^ 2 * ε ^ 2 ≤ (t : ℝ) * ε ^ 2 :=
          mul_le_mul_of_nonneg_right ht_ge_eps (by positivity)
        have hcancel : 2 * ε⁻¹ ^ 2 * ε ^ 2 = 2 := by field_simp [hε0.ne']
        linarith
      calc (2 / (t : ℝ)) ^ ((1 : ℝ) / 4)
          ≤ (ε ^ 2) ^ ((1 : ℝ) / 4) := Real.rpow_le_rpow (by positivity) h2t (by norm_num)
        _ = (ε ^ (2 : ℝ)) ^ ((1 : ℝ) / 4) := by rw [Real.rpow_two]
        _ = ε ^ ((1 : ℝ) / 2) := by
            rw [← Real.rpow_mul hε0.le]; norm_num
        _ = Real.sqrt ε := (Real.sqrt_eq_rpow ε).symm
    have hb3 : (1 / (t : ℝ)) * Real.logb 2 (Fintype.card V) ≤ (1 / 2 : ℝ) * Real.sqrt ε := by
      have hdiv : (1 / (t : ℝ)) * Real.logb 2 (Fintype.card V) ≤ ε ^ 2 / 2 := by
        rw [one_div_mul_eq_div, div_le_iff₀ ht_pos_real]
        have hmul : (2 * ε⁻¹ ^ 2 * Real.logb 2 (Fintype.card V)) * (ε ^ 2 / 2) ≤
            (t : ℝ) * (ε ^ 2 / 2) := mul_le_mul_of_nonneg_right ht (by positivity)
        have hcancel : (2 * ε⁻¹ ^ 2 * Real.logb 2 (Fintype.card V)) * (ε ^ 2 / 2) =
            Real.logb 2 (Fintype.card V) := by field_simp [hε0.ne']
        linarith
      have heps_sq : ε ^ 2 ≤ Real.sqrt ε := by
        have h1 : ε ≤ Real.sqrt ε := by
          have : ε ^ 2 ≤ ε := by nlinarith
          exact Real.le_sqrt_of_sq_le this
        nlinarith
      linarith
    have hlog_bd := sum_degWeight_mul_logb_inv_le hE
    have hterm3 : (1 / (t : ℝ)) * ∑ v : V, degWeight A v * Real.logb 2 (1 / degWeight A v) ≤
        (1 / (t : ℝ)) * Real.logb 2 (Fintype.card V) :=
      mul_le_mul_of_nonneg_left hlog_bd (by positivity)
    linarith [Real.sqrt_nonneg ε]
  have hex : ∃ r ∈ Finset.Ico t (2 * t),
      ∑ v : V, degWeight A v *
        (innerMu A (localBipFn A (2 * r) v) (markovOp A (localBipFn A (2 * r) v)) + 1) ≤
      6 * Real.sqrt ε := by
    by_contra hnone
    push Not at hnone
    have hcard : (Finset.Ico t (2 * t)).card = t := by rw [Nat.card_Ico]; omega
    have hne : (Finset.Ico t (2 * t)).Nonempty := by
      rw [Finset.nonempty_Ico]; omega
    have hgt : (t : ℝ) * (6 * Real.sqrt ε) < ∑ r ∈ Finset.Ico t (2 * t),
        ∑ v : V, degWeight A v *
          (innerMu A (localBipFn A (2 * r) v) (markovOp A (localBipFn A (2 * r) v)) + 1) := by
      calc (t : ℝ) * (6 * Real.sqrt ε)
          = ∑ _r ∈ Finset.Ico t (2 * t), (6 * Real.sqrt ε) := by
            rw [sum_const, hcard, nsmul_eq_mul]
        _ < ∑ r ∈ Finset.Ico t (2 * t),
            ∑ v : V, degWeight A v *
              (innerMu A (localBipFn A (2 * r) v) (markovOp A (localBipFn A (2 * r) v)) + 1) :=
            Finset.sum_lt_sum_of_nonempty hne hnone
    have havg_gt : 6 * Real.sqrt ε < (1 / (t : ℝ)) * ∑ r ∈ Finset.Ico t (2 * t),
        ∑ v : V, degWeight A v *
          (innerMu A (localBipFn A (2 * r) v) (markovOp A (localBipFn A (2 * r) v)) + 1) := by
      rw [one_div_mul_eq_div, lt_div_iff₀ ht_pos_real]
      linarith
    linarith
  obtain ⟨r, _, hr⟩ := hex
  have hopt := one_sub_half_avg_le_basicSDPOpt hE (2 * r)
  linarith

/-- **Theorem 2.3 (Main theorem)** (`thm:main`): for any `ε ∈ (0, 1)` on a multigraph with
`n ≥ 2` vertices and `|E| ≥ 1`, let `t = ⌈200 ε⁻⁸ log₂ n⌉` and `ε' = ε⁴ / 9`. If
`BipTest(G, 4t, ε')` rejects with probability at most `2 / 3`, then `val_MC(G) ≥ 1 - ε`. -/
theorem thm_main {A : V → V → ℕ} (hA : IsMultigraph A) (hE : 0 < totalDoubledWeight A)
    (hn : 2 ≤ Fintype.card V) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    let t := ⌈(200 : ℝ) * ε⁻¹ ^ 8 * Real.logb 2 (Fintype.card V)⌉₊
    let ε' := ε ^ 4 / 9
    (bipTest A hE (4 * t) ε' false).toReal ≤ 2 / 3 →
      1 - ε ≤ maxCutVal A := by
  intro t ε' hrej
  have hε'0 : 0 < ε' := by positivity
  have hε'1 : ε' < 1 := by
    have hpow : ε ^ 4 < 1 := pow_lt_one₀ hε0.le hε1 (by norm_num)
    simp only [ε']
    linarith
  have hlog_nn : 0 ≤ Real.logb 2 (Fintype.card V) := by
    have hn1 : (1 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast (by omega : 1 ≤ Fintype.card V)
    exact Real.logb_nonneg (by norm_num) hn1
  have ht_ge : 2 * ε'⁻¹ ^ 2 * Real.logb 2 (Fintype.card V) ≤ (t : ℝ) := by
    have hcoeff : 2 * ε'⁻¹ ^ 2 = 162 * ε⁻¹ ^ 8 := by
      simp only [ε']
      field_simp [hε0.ne']
      ring
    rw [hcoeff]
    have hle1 : 162 * ε⁻¹ ^ 8 * Real.logb 2 (Fintype.card V) ≤
        200 * ε⁻¹ ^ 8 * Real.logb 2 (Fintype.card V) := by
      have hpos : 0 ≤ ε⁻¹ ^ 8 * Real.logb 2 (Fintype.card V) := by positivity
      linarith
    exact hle1.trans (Nat.le_ceil _)
  have hsdp := thm_SDP hA hE hn hε'0 hε'1 ht_ge hrej
  have hsqrt : 3 * Real.sqrt ε' = ε ^ 2 := by
    have hsq : Real.sqrt ε' = ε ^ 2 / 3 := by
      rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)]
      simp only [ε']
      ring
    rw [hsq]
    ring
  rw [hsqrt] at hsdp
  have hgw := goemans_williamson_near_bipartite hA hE (sq_nonneg ε) hsdp
  rwa [Real.sqrt_sq hε0.le] at hgw

end MainTheorems

end Papers.arxiv_2606_13583
