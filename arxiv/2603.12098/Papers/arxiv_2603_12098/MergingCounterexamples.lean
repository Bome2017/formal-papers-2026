module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anqi Dong, Anzhi Sheng, Xin Mao, Can Chen,
   "Maximum-Entropy Random Walks on Hypergraphs", arXiv:2603.12098 (v2),
   https://arxiv.org/abs/2603.12098. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_12098.UniformBroadcastCounterexamples
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sharpness and Gauge Counterexamples for Merging MERWs and Sinkhorn

Constructs concrete counterexamples on the canonical hypergraph, simplex, and tensor carriers
of `Defs.lean` for `arXiv:2603.12098v2` under standard Lean axioms: necessity of the Slater
relative-interior hypothesis in Proposition 4 (`main.tex:535-555`), sharpness of the
`ProbSimplex n` domain in Lemma 2 (`main.tex:803-812`), non-uniqueness of stationary distributions
without the Dobrushin contraction hypothesis of Lemma 3 (`main.tex:884`), and power-weighted
projective gauge non-uniqueness of fixed points of Algorithm 2 (`main.tex:1057-1190`).
-/

public section

namespace Papers.arxiv_2603_12098

open Finset BigOperators Matrix Convexity

/-! ### Uniform Merging Slater-Boundary Example (`main.tex:535-555`) -/

/-- Necessity of the Slater relative-interior hypothesis in `v2` Proposition 4
(`main.tex:535-555`): on `bridgeHypergraph` with `uniformProb4`, `bridgeOptimalKernel` is the
unique feasible (hence unique KL-minimizing) kernel in
`MergeFeasible 2 4 uniformProb4 (mergeAdjTensor 2 4 bridgeHypergraph)`, yet
`bridgeOptimalKernel ![0, 2] = 0` while `mergePrior uniformProb4 A ![0, 2] > 0`, precluding any
strictly positive `(U, v)` in `mergePowScale`. -/
theorem merge_boundary_no_pos_pow_scaling :
    let A := mergeAdjTensor 2 4 bridgeHypergraph
    IsOneHeadUniform 2 bridgeHypergraph ∧
      (∀ v : Fin 4, 0 < directedTailSetDegree bridgeHypergraph {v}) ∧
      uniformProb4 ∈ PosProbSimplex 4 ∧
      bridgeOptimalKernel ∈ MergeFeasible 2 4 uniformProb4 A ∧
      (∀ M ∈ MergeFeasible 2 4 uniformProb4 A, M = bridgeOptimalKernel) ∧
      0 < mergePrior uniformProb4 A ![0, 2] ∧
      ¬ ∃ (U : CubicalTensor 1 4) (v : Fin 4 → ℝ), (∀ a, 0 < U a) ∧ (∀ i, 0 < v i) ∧
        bridgeOptimalKernel = mergePowScale (mergePrior uniformProb4 A) uniformProb4 U v := by
  intro A
  have h1a := broadcast_boundary_no_pos_scaling
  have hA : A = broadcastAdjTensor 2 4 bridgeHypergraph :=
    mergeAdjTensor_two_eq_broadcastAdjTensor _
  have hPrior : 0 < mergePrior uniformProb4 A ![0, 2] := by
    rw [mergePrior_two_eq_broadcastPrior, hA]; exact h1a.2.2.2.2.2.1
  refine ⟨isOneHeadUniform_iff.mpr
      ⟨le_rfl, fun e he ↦ by
        have h := (isOneTailUniform_iff.mp h1a.1).2 e he
        exact ⟨by simpa using h.1, by simpa using h.2⟩⟩,
    fun v ↦ by
      rw [directedTailSetDegree_apply, ← directedOutDegree_apply]
      exact h1a.2.1 v,
    h1a.2.2.1, ?_, ?_, hPrior, ?_⟩
  · rw [mem_mergeFeasible_two_iff, hA]; exact h1a.2.2.2.1
  · intro M hM; rw [mem_mergeFeasible_two_iff, hA] at hM; exact h1a.2.2.2.2.1 M hM
  · rintro ⟨U, v, hU, hv, hSc⟩
    have hval := congr_fun hSc ![0, 2]
    rw [mergePowScale_apply_of_le (by omega : 1 ≤ 2)] at hval
    have hz : bridgeOptimalKernel ![0, 2] = 0 := by
      rcases mem_broadcastFeasible_iff.mp h1a.2.2.2.1 with ⟨hAdm, hSupp⟩
      rcases mem_broadcastAdmissible_iff.mp hAdm with ⟨_, _, hRow, hStep⟩
      have hA0 (a b : Fin 4)
          (h0 : broadcastAdjTensor 2 4 bridgeHypergraph ![a, b] = 0) :
          bridgeOptimalKernel ![a, b] = 0 := supportSubset_iff.mp hSupp ![a, b] h0
      simp only [broadcastAdjTensor_bridge_apply] at hA0
      have h11 := hA0 1 1 (by simp); have h12 := hA0 1 2 (by simp)
      have h13 := hA0 1 3 (by simp)
      have hr1 := hRow 1; rw [broadcastRowSum_two, Fin.sum_univ_four] at hr1
      have h10 : bridgeOptimalKernel ![1, 0] = 1 := by linarith
      have hs0 := congr_fun hStep 0; rw [broadcastStep_two, Fin.sum_univ_four] at hs0
      have h00 := hA0 0 0 (by simp); have h20 := hA0 2 0 (by simp)
      have h30 := hA0 3 0 (by simp)
      have hp01 : uniformProb4 0 = uniformProb4 1 := by
        rw [h00, h10, h20, h30] at hs0; linarith
      have hs1 := congr_fun hStep 1; rw [broadcastStep_two, Fin.sum_univ_four] at hs1
      have h21 := hA0 2 1 (by simp); have h31 := hA0 3 1 (by simp)
      have h01_eq : uniformProb4 0 * bridgeOptimalKernel ![0, 1] = uniformProb4 0 := by
        rw [h11, h21, h31] at hs1; linarith [hp01]
      have hp0_pos : 0 < uniformProb4 0 := (mem_posProbSimplex_iff.mp h1a.2.2.1).2 0
      have h01 : bridgeOptimalKernel ![0, 1] = 1 :=
        mul_left_cancel₀ hp0_pos.ne' (h01_eq.trans (mul_one _).symm)
      have h03 := hA0 0 3 (by simp)
      have hr0 := hRow 0; rw [broadcastRowSum_two, Fin.sum_univ_four] at hr0
      linarith
    have hpos : 0 < mergePrior uniformProb4 A ![0, 2] * U (initTuple (by omega) ![0, 2]) *
        (v ((![0, 2] : Fin 2 → Fin 4) ⟨2 - 1, by omega⟩)) ^
          (∏ q : Fin 1, uniformProb4 (initTuple (by omega) ![0, 2] q)) :=
      mul_pos (mul_pos hPrior (hU _)) (Real.rpow_pos_of_pos (hv _) _)
    linarith

/-! ### Merging Ergodicity Domain Sharpness & Non-Contractive Examples (`main.tex:803-884`) -/

/-- Sharpness of the `ProbSimplex n` domain in `v2` Lemma 2 (`lem:merge-Lip`,
`main.tex:803-812`): constant output-stochastic `M : CubicalTensor 3 2` has `mergeRowVar M = 0`,
yet unnormalized `p = ![1, 1]` and `q = ![2, 2]` satisfy
`l1Norm (mergeStep M p - mergeStep M q) = 12 > 0`. -/
theorem mergeStep_not_lipschitz_on_pos_orthant :
    let M : CubicalTensor 3 2 := fun _ ↦ 1 / 2
    let p : Fin 2 → ℝ := ![1, 1]
    let q : Fin 2 → ℝ := ![2, 2]
    IsOutputStochasticMerge M ∧ mergeRowVar M = 0 ∧ (∀ i, 0 < p i) ∧ (∀ i, 0 < q i) ∧
      ¬ l1Norm (mergeStep M p - mergeStep M q) ≤
        ((3 : ℝ) - 1) * mergeRowVar M * l1Norm (p - q) := by
  intro M p q
  have hst : IsOutputStochasticMerge M := isOutputStochasticMerge_iff.mpr
    ⟨isNonnegTensor_iff.mpr fun _ ↦ by norm_num [M],
      isBackSymmetric_iff.mpr fun _ _ _ ↦ rfl, fun a ↦ by simp [M, mergeOutSum_apply]⟩
  have hrv : mergeRowVar M = 0 := by
    rw [mergeRowVar_def]
    simp only [Nat.zero_lt_two, Nat.one_le_ofNat, and_self, ↓reduceDIte, M, sub_self, abs_zero,
      Finset.sum_const_zero, mul_zero, Finset.sup'_const]
  have h1 : l1Norm (mergeStep M p - mergeStep M q) = 12 := by
    rw [l1Norm_apply, Fin.sum_univ_two]
    have hs (v : Fin 2 → ℝ) (c : ℝ) (hc : ∀ i, v i = c) (r : Fin 2) :
        mergeStep M v r = 2 * c ^ 2 := by
      rw [mergeStep_apply]; simp [M, hc]; ring
    rw [Pi.sub_apply, Pi.sub_apply, hs p 1 (fun i ↦ by fin_cases i <;> rfl),
      hs q 2 (fun i ↦ by fin_cases i <;> rfl), hs p 1 (fun i ↦ by fin_cases i <;> rfl),
      hs q 2 (fun i ↦ by fin_cases i <;> rfl)]
    norm_num
  refine ⟨hst, hrv, fun i ↦ by fin_cases i <;> norm_num [p],
    fun i ↦ by fin_cases i <;> norm_num [q], fun hle ↦ by rw [hrv, h1] at hle; norm_num at hle⟩

/-- Witness for the `v2` Lemma 3 remark (`main.tex:884`): when the contraction condition
`∑_{k=2}^K λ_k (k - 1) δ(M^{(k)}) < 1` fails, the dynamics may admit multiple stationary
distributions and need not be strongly ergodic. With `K = 3, n = 2`, `lam 2 = lam 3 = 1/2`, and
output-stochastic `M 2, M 3` having `mergeRowVar = 1`, the Lipschitz sum is `3/2 ≥ 1` and every
`p ∈ ProbSimplex 2` is a fixed point of `nonuniformMergeStep 3 2 lam M`. -/
theorem nonuniformMerge_noncontractive_nonunique :
    let lam : ℕ → ℝ := fun k ↦ if k = 2 ∨ k = 3 then 1 / 2 else 0
    let M : LayeredTensor 2 := fun k ↦
      if hk2 : k = 2 then hk2 ▸ fun j : Fin 2 → Fin 2 ↦ if j 0 = j 1 then 1 else 0
      else if hk3 : k = 3 then
        hk3 ▸ fun j : Fin 3 → Fin 2 ↦
          (if j 0 = j 2 then 1 / 2 else 0) + (if j 1 = j 2 then 1 / 2 else 0)
      else 0
    (∀ k ∈ Finset.Icc 2 3, 0 < lam k) ∧ (∑ k ∈ Finset.Icc 2 3, lam k = 1) ∧
      IsOutputStochasticMerge (M 2) ∧ IsOutputStochasticMerge (M 3) ∧
      1 ≤ (∑ k ∈ Finset.Icc 2 3, lam k * ((k : ℝ) - 1) * mergeRowVar (M k)) ∧
      (∀ p ∈ ProbSimplex 2, nonuniformMergeStep 3 2 lam M p = p) ∧
      ¬ IsStronglyErgodicMerge (nonuniformMergeStep 3 2 lam M) := by
  intro lam M
  have hIcc : (Finset.Icc 2 3 : Finset ℕ) = {2, 3} := by decide
  have hM2 (j : Fin 2 → Fin 2) : M 2 j = if j 0 = j 1 then 1 else 0 := by simp [M]
  have hM3 (j : Fin 3 → Fin 2) :
      M 3 j = (if j 0 = j 2 then 1 / 2 else 0) + (if j 1 = j 2 then 1 / 2 else 0) := by
    simp [M]
  have hst2 : IsOutputStochasticMerge (M 2) := isOutputStochasticMerge_iff.mpr
    ⟨isNonnegTensor_iff.mpr fun j ↦ by rw [hM2]; split_ifs <;> norm_num,
      isBackSymmetric_two _, fun a ↦ by
        rw [mergeOutSum_two, Fin.sum_univ_two, hM2, hM2]
        generalize a 0 = x; fin_cases x <;> norm_num⟩
  have hst3 : IsOutputStochasticMerge (M 3) := by
    refine isOutputStochasticMerge_iff.mpr ⟨isNonnegTensor_iff.mpr fun j ↦ by
        rw [hM3]; positivity,
      isBackSymmetric_iff.mpr fun σ hσ j ↦ ?_, fun a ↦ ?_⟩
    · have h2 : σ 2 = 2 := hσ 2 rfl
      have hne0 : (σ 0).val ≠ 2 :=
        fun h ↦ absurd (σ.injective ((Fin.ext h).trans h2.symm)) (by decide)
      have hne1 : (σ 1).val ≠ 2 :=
        fun h ↦ absurd (σ.injective ((Fin.ext h).trans h2.symm)) (by decide)
      have h01 : (σ 0).val ≠ (σ 1).val := fun h ↦ absurd (σ.injective (Fin.ext h)) (by decide)
      have hv0 := (σ 0).isLt; have hv1 := (σ 1).isLt
      rw [hM3, hM3]
      rcases (by omega : ((σ 0).val = 0 ∧ (σ 1).val = 1) ∨
          ((σ 0).val = 1 ∧ (σ 1).val = 0)) with ⟨h0v, h1v⟩ | ⟨h0v, h1v⟩
      · have h0 : σ 0 = 0 := Fin.ext h0v; have h1 : σ 1 = 1 := Fin.ext h1v
        simp [Function.comp_apply, h0, h1, h2]
      · have h0 : σ 0 = 1 := Fin.ext h0v; have h1 : σ 1 = 0 := Fin.ext h1v
        simp only [Function.comp_apply, h0, h1, h2]; ring
    · rw [mergeOutSum_apply, Fin.sum_univ_two, hM3, hM3]
      simp only [snocTuple_apply_lt (k := 3) _ _ 0 (by decide),
        snocTuple_apply_lt (k := 3) _ _ 1 (by decide),
        snocTuple_apply_last (k := 3) _ _ 2 (by decide)]
      have hhalf (z : Fin 2) :
          (if z = 0 then (1 / 2 : ℝ) else 0) + (if z = 1 then 1 / 2 else 0) = 1 / 2 := by
        fin_cases z <;> norm_num
      simp only [Fin.val_zero, Fin.val_one]
      change ((if a 0 = 0 then (1 / 2 : ℝ) else 0) + (if a 1 = 0 then 1 / 2 else 0)) +
        ((if a 0 = 1 then 1 / 2 else 0) + (if a 1 = 1 then 1 / 2 else 0)) = 1
      linarith [hhalf (a 0), hhalf (a 1)]
  have hrv2 : 1 ≤ mergeRowVar (M 2) := by
    rw [mergeRowVar_def]; simp only [Nat.zero_lt_two, Nat.one_le_ofNat, and_self, ↓reduceDIte]
    refine le_trans ?_ (Finset.le_sup' (f := fun ab : (Fin 1 → Fin 2) × (Fin 1 → Fin 2) ↦
        (1 / 2 : ℝ) * ∑ r : Fin 2, |M 2 (snocTuple ab.1 r) - M 2 (snocTuple ab.2 r)|)
      (Finset.mem_univ ((fun _ ↦ 0), (fun _ ↦ 1))))
    simp [Fin.sum_univ_two, snocTuple_one_eq, hM2]; norm_num
  have hrv3 : 1 ≤ mergeRowVar (M 3) := by
    rw [mergeRowVar_def]; simp only [Nat.zero_lt_two, Nat.reduceLeDiff, and_self, ↓reduceDIte]
    refine le_trans ?_ (Finset.le_sup' (f := fun ab : (Fin 2 → Fin 2) × (Fin 2 → Fin 2) ↦
        (1 / 2 : ℝ) * ∑ r : Fin 2, |M 3 (snocTuple ab.1 r) - M 3 (snocTuple ab.2 r)|)
      (Finset.mem_univ ((fun _ ↦ 0), (fun _ ↦ 1))))
    simp only [Fin.sum_univ_two, hM3, snocTuple_apply_lt (k := 3) _ _ 0 (by decide),
      snocTuple_apply_lt (k := 3) _ _ 1 (by decide),
      snocTuple_apply_last (k := 3) _ _ 2 (by decide)]
    norm_num
  have hLip : 1 ≤ ∑ k ∈ Finset.Icc 2 3, lam k * ((k : ℝ) - 1) * mergeRowVar (M k) := by
    rw [hIcc, Finset.sum_pair (by decide)]
    have hlam2 : lam 2 = 1 / 2 := by simp [lam]
    have hlam3 : lam 3 = 1 / 2 := by simp [lam]
    rw [hlam2, hlam3]
    linarith
  have hfix : ∀ p ∈ ProbSimplex 2, nonuniformMergeStep 3 2 lam M p = p := by
    intro p hp
    have hsum : p 0 + p 1 = 1 := by simpa [Fin.sum_univ_two] using (mem_probSimplex_iff.mp hp).2
    have hm2 (r : Fin 2) : mergeStep (M 2) p r = p r := by
      rw [mergeStep_two, Fin.sum_univ_two, hM2, hM2]; fin_cases r <;> simp
    have hm3 (r : Fin 2) : mergeStep (M 3) p r = p r := by
      rw [mergeStep_apply, sum_fin2]
      simp only [Fin.sum_univ_two, hM3,
        snocTuple_apply_lt (k := 3) _ _ 0 (by decide),
        snocTuple_apply_lt (k := 3) _ _ 1 (by decide),
        snocTuple_apply_last (k := 3) _ _ 2 (by decide)]
      fin_cases r
      · simp; linear_combination p 0 * hsum
      · simp; linear_combination p 1 * hsum
    ext r; rw [nonuniformMergeStep_apply, hIcc, Finset.sum_pair (by decide), hm2, hm3]
    simp only [lam, ↓reduceIte, or_true, true_or]; ring
  refine ⟨fun k hk ↦ by rw [hIcc] at hk; fin_cases hk <;> norm_num [lam],
    by rw [hIcc, Finset.sum_pair (by decide)]; norm_num [lam], hst2, hst3, hLip, hfix,
      fun hErg ↦ ?_⟩
  rw [isStronglyErgodicMerge_def] at hErg
  rcases hErg with ⟨pStar, hpStar, _⟩
  let p₁ : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  let p₂ : Fin 2 → ℝ := ![1 / 3, 2 / 3]
  have hp₁ : p₁ ∈ ProbSimplex 2 :=
    mem_probSimplex_iff.mpr (mem_posProbSimplex_iff.mp
      (posProb2_mem (by norm_num) (by norm_num) (by norm_num))).1
  have hp₂ : p₂ ∈ ProbSimplex 2 :=
    mem_probSimplex_iff.mpr (mem_posProbSimplex_iff.mp
      (posProb2_mem (by norm_num) (by norm_num) (by norm_num))).1
  have hconv1 : Filter.Tendsto (fun t : ℕ ↦ (nonuniformMergeStep 3 2 lam M)^[t] p₁)
      Filter.atTop (nhds p₁) := by
    rw [show (fun t : ℕ ↦ (nonuniformMergeStep 3 2 lam M)^[t] p₁) = fun _ ↦ p₁ from
      funext fun t ↦ Function.IsFixedPt.iterate (hfix p₁ hp₁) t]
    exact tendsto_const_nhds
  have hconv2 : Filter.Tendsto (fun t : ℕ ↦ (nonuniformMergeStep 3 2 lam M)^[t] p₂)
      Filter.atTop (nhds p₂) := by
    rw [show (fun t : ℕ ↦ (nonuniformMergeStep 3 2 lam M)^[t] p₂) = fun _ ↦ p₂ from
      funext fun t ↦ Function.IsFixedPt.iterate (hfix p₂ hp₂) t]
    exact tendsto_const_nhds
  have h1 : p₁ = pStar := tendsto_nhds_unique hconv1 (hpStar.2.2 p₁ hp₁)
  have h2 : p₂ = pStar := tendsto_nhds_unique hconv2 (hpStar.2.2 p₂ hp₂)
  exact absurd (congr_fun (h1.trans h2.symm) 0) (by norm_num [p₁, p₂])

/-! ### Merging Sinkhorn Power-Weighted Gauge Non-Uniqueness (`main.tex:1057-1190`) -/

/-- Power-weighted projective gauge symmetry of fixed points of `v2` Algorithm 2
(`sinkhornMergeStep`, `main.tex:1057-1190`): on `completeDigraph2` with `lam 2 = 1` and
`p = ![1 / 2, 1 / 2]`, every `d > 0` yields a strictly positive fixed point
`(fun k _ ↦ if k = 2 then 2 * d ^ (1 / 2 : ℝ) else 1, fun _ ↦ d⁻¹)`. -/
theorem sinkhornMerge_gauge_nonunique :
    let lam : ℕ → ℝ := fun k ↦ if k = 2 then 1 else 0
    let p : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let A : LayeredTensor 2 := fun k ↦
      if hk : k = 2 then hk ▸ mergeAdjTensor 2 2 completeDigraph2 else 0
    let Uv : ℝ → ((k : ℕ) → CubicalTensor (k - 1) 2) × (Fin 2 → ℝ) :=
      fun d ↦ (fun k _ ↦ if k = 2 then 2 * d ^ (1 / 2 : ℝ) else 1, fun _ ↦ d⁻¹)
    p ∈ PosProbSimplex 2 ∧
      (∀ d : ℝ, 0 < d → (∀ a, 0 < (Uv d).1 2 a) ∧ (∀ r, 0 < (Uv d).2 r) ∧
        sinkhornMergeStep 2 2 lam p A (Uv d) = Uv d) ∧
      Uv 1 ≠ Uv 4 := by
  intro lam p A Uv
  have hIcc : (Finset.Icc 2 2 : Finset ℕ) = {2} := by decide
  have hA2 (a b : Fin 2) : A 2 ![a, b] = if a = b then 0 else 1 := by
    simp only [A, ↓reduceDIte, mergeAdjTensor_two_eq_broadcastAdjTensor]
    exact broadcastAdjTensor_K2_apply a b
  have hp_mem : p ∈ PosProbSimplex 2 := posProb2_mem (by norm_num) (by norm_num) (by norm_num)
  have hp_half : ∀ x : Fin 2, p x = 1 / 2 := fun x ↦ by fin_cases x <;> norm_num [p]
  have hpow : (∏ _q : Fin (2 - 1), (1 / 2 : ℝ)) = 1 / 2 := by simp
  have hfix (d : ℝ) (hd : 0 < d) :
      (∀ a, 0 < (Uv d).1 2 a) ∧ (∀ r, 0 < (Uv d).2 r) ∧
        sinkhornMergeStep 2 2 lam p A (Uv d) = Uv d := by
    have hd_pos : 0 < d ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hd _
    have hzeta (a : Fin 1 → Fin 2) :
        mergeZeta 2 2 p (A 2) ((Uv d).1 2) (Uv d).2 a = 1 := by
      rw [mergeZeta_apply, mergeOutSum_apply, Fin.sum_univ_two]
      simp only [mergePowScale_apply_of_le (by omega : 1 ≤ 2),
        mergePrior_apply_of_le (by omega : 1 ≤ 2), snocTuple_one_eq, initTuple_apply,
        hp_half, hA2, Uv, hpow]
      rw [Real.inv_rpow hd.le]
      generalize a 0 = x
      fin_cases x <;> · simp; field_simp
    have hU' : (fun k a ↦ if k ∈ Finset.Icc 2 2 then
          (Uv d).1 k a / mergeZeta k 2 p (A k) ((Uv d).1 k) (Uv d).2 a
        else (Uv d).1 k a) = (Uv d).1 := by
      funext k a; rw [hIcc]; by_cases hk : k = 2
      · subst hk; simp only [Finset.mem_singleton, ↓reduceIte, hzeta a, div_one]
      · simp [hk]
    have hphi (j : Fin 2) (s : ℝ) :
        mergePhi 2 2 lam p A (Uv d).1 j s = (1 / 2 : ℝ) * (d ^ (1 / 2 : ℝ) * s ^ (1 / 2 : ℝ)) := by
      rw [mergePhi_apply, hIcc, Finset.sum_singleton]
      let e : Fin 2 ≃ (Fin 1 → Fin 2) :=
        ⟨fun x _ ↦ x, fun a ↦ a 0, fun _ ↦ rfl, fun a ↦ funext fun q ↦ by fin_cases q; rfl⟩
      rw [← Equiv.sum_comp e, Fin.sum_univ_two]
      simp only [e, Equiv.coe_fn_mk, lam, ↓reduceIte, one_mul, mergePivotWeight_apply,
        snocTuple_one_eq, mergePrior_apply_of_le (by omega : 1 ≤ 2),
        initTuple_apply, hp_half, hA2, Uv, hpow]
      fin_cases j <;> simp <;> ring
    have hex (j : Fin 2) : ∃ s : ℝ, 0 < s ∧ mergePhi 2 2 lam p A (Uv d).1 j s = p j := by
      refine ⟨d⁻¹, inv_pos.mpr hd, ?_⟩
      rw [hphi j d⁻¹, Real.inv_rpow hd.le, mul_inv_cancel₀ hd_pos.ne', hp_half j]
      norm_num
    have hv' (j : Fin 2) : mergePhiInv 2 2 lam p A (Uv d).1 j (p j) = d⁻¹ := by
      rw [mergePhiInv_def, dite_eq_left (hex j)]
      set s := Classical.choose (hex j)
      obtain ⟨hs_pos, hs_eq⟩ := Classical.choose_spec (hex j)
      rw [hphi j s, hp_half j] at hs_eq
      have hmul : s ^ (1 / 2 : ℝ) * d ^ (1 / 2 : ℝ) = 1 := by linarith
      have hs_rpow : s ^ (1 / 2 : ℝ) = (d⁻¹) ^ (1 / 2 : ℝ) := by
        rw [Real.inv_rpow hd.le]
        exact eq_inv_of_mul_eq_one_left hmul
      exact Real.rpow_left_inj hs_pos.le (inv_pos.mpr hd).le (by norm_num) |>.mp hs_rpow
    refine ⟨fun _ ↦ by positivity, fun _ ↦ by positivity, ?_⟩
    rw [sinkhornMergeStep_def]; dsimp only
    rw [hU']
    exact Prod.ext rfl (funext fun j ↦ hv' j)
  refine ⟨hp_mem, hfix, fun h ↦ ?_⟩
  have h0 := congr_fun (congr_arg Prod.snd h) 0
  norm_num [Uv] at h0

end Papers.arxiv_2603_12098
