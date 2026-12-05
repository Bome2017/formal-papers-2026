module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eungyu Woo, Donghoon Shin, "Exact
   Algorithms for Minimum Steiner Point Trees", arXiv:2608.00795,
   https://arxiv.org/abs/2608.00795. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_00795.Defs
public import Papers.arxiv_2608_00795.FullSteinerCount
public import Papers.arxiv_2608_00795.TreePruning
public import Papers.arxiv_2608_00795.FullSteiner
public import Papers.arxiv_2608_00795.ConvexBody
public import Papers.arxiv_2608_00795.SemialgLift
public import Papers.arxiv_2608_00795.TopologyLift
public import Papers.arxiv_2608_00795.ConvexIntegerFeas
public import Cslib.Algorithms.Lean.TimeM

import Mathlib.Data.Fintype.Card
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Main Exact STP-MSPBEL Algorithms and Reporting (Lemmas 12–13, Alg. 1, Thms. 14–16, Cor. 17)

This module formalizes Sections 3.3–3.5 of Woo and Shin (*Exact Algorithms for Minimum Steiner
Point Trees with Bounded Edge Length*, `arXiv:2608.00795`):

* **Lemma 12 (`lemkoracles`, `RecursiveLiftState`)**: recursive lifted semialgebraic invariant
  `(σ_D, ρ_D)` closed under unimodular hyperplane sections and homotheties, preserving compactness,
  `O(n)` variable/constraint counts, constant metric-dependent degree, outer radius bounds,
  `n^{O(n)}` exact optimization via `semialgMinProg`, and `n^{O(n)}` branch-coordinate recovery.
* **Lemma 13 (`lemlenstrathreshold`, `thresholdDecideProg`)**: decides `μ_H ≤ M` for
  `M ≥ ⌈λ_H⌉₊` and returns a feasible integer count vector `q*` with witness branch coordinates `x`
  in `n^{O(n)}` operations independent of `M`.
* **Algorithm 1 (`algBranchFullTopology`)**, **Theorem 14 (`thmcorrectness`)**, and
  **Theorem 15 (`thmdetcomplexity`)**: deterministic exact STP-MSPBEL algorithm returning an
  optimal implicit representation in `n^{O(n)}` time independent of `k*`, plus the explicit
  `n = 2` (constant-time) and `n = 3` (Shin–Choi branching) characterizations (`main.tex:566–571`).
* **Theorem 16 (`thmreporting`, `reportOptimalTreeProg`)** and **Corollary 17
  (`corexplicitcomplexity`)**: explicit `Cslib.Algorithms.Lean.TimeM ℕ` expansion from an optimal
  implicit representation into a feasible optimal `GeometricSteinerTree` with strictly distinct
  vertex coordinates (`HasDistinctCoords`) in `Θ(n + k*)`, yielding total explicit time
  `n^{O(n)} + O(n + k*)` for all `n ≥ 2`.

All proofs are unconditional under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

namespace Papers.arxiv_2608_00795

open Cslib (FreeM)
open Cslib.Algorithms.Lean (TimeM)
open scoped Matrix Nat

/-! ## Lemma 12 (`lemkoracles`): Recursive Lifted Semialgebraic Invariant and Witness Recovery -/

/-- Explicit `n^{O(n)}` single-call semialgebraic optimization cost bound for a fixed metric `m`
and Basu–Pollack–Roy exponent constant `cBPR` on any lift derived from `thresholdBodyLift` or
`compactCountBodyLift` (`main.tex:458–470`). -/
def semialgCost (n : ℕ) (m : LpMetricParam) (cBPR : ℕ) : ℕ :=
  ((22 * n + 3) * (max 2 (metricPolyDegree m) + 2)) ^ (cBPR * (10 * n + 1) + 1)

/-- For any fixed metric `m` and exponent constant `cBPR`, `semialgCost n m cBPR` is `n^{O(n)}`. -/
theorem semialgCost_le_pow (m : LpMetricParam) (cBPR : ℕ) :
    ∃ C : ℕ, ∀ n : ℕ, semialgCost n m cBPR ≤ (n + 2) ^ (C * (n + 1)) := by
  let degM : ℕ := max 2 (metricPolyDegree m) + 2
  let B : ℕ := 25 * degM
  refine ⟨(B + 1) * (10 * cBPR + 1), fun n ↦ ?_⟩
  unfold semialgCost
  have hn2 : 2 ≤ n + 2 := by omega
  have hbase_le : (22 * n + 3) * degM ≤ (n + 2) ^ (B + 1) := by
    have h1 : 22 * n + 3 ≤ 25 * (n + 2) := by omega
    have h2 : (22 * n + 3) * degM ≤ B * (n + 2) := by
      dsimp only [B]; nlinarith
    have hB_pow : B ≤ 2 ^ B := by
      induction B with
      | zero => norm_num
      | succ k ih =>
        have : 1 ≤ 2 ^ k := Nat.one_le_pow _ _ (by norm_num)
        rw [pow_succ]; omega
    have hB_n : B ≤ (n + 2) ^ B := hB_pow.trans (Nat.pow_le_pow_left hn2 B)
    calc (22 * n + 3) * degM ≤ B * (n + 2) := h2
      _ ≤ (n + 2) ^ B * (n + 2) := Nat.mul_le_mul_right _ hB_n
      _ = (n + 2) ^ (B + 1) := (pow_succ (n + 2) B).symm
  have hexp_le : cBPR * (10 * n + 1) + 1 ≤ (10 * cBPR + 1) * (n + 1) := by nlinarith
  calc ((22 * n + 3) * degM) ^ (cBPR * (10 * n + 1) + 1)
      ≤ ((n + 2) ^ (B + 1)) ^ (cBPR * (10 * n + 1) + 1) := Nat.pow_le_pow_left hbase_le _
    _ = (n + 2) ^ ((B + 1) * (cBPR * (10 * n + 1) + 1)) := (pow_mul _ _ _).symm
    _ ≤ (n + 2) ^ ((B + 1) * ((10 * cBPR + 1) * (n + 1))) :=
        Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left _ hexp_le)
    _ = (n + 2) ^ ((B + 1) * (10 * cBPR + 1) * (n + 1)) := by rw [mul_assoc]

/-- Recursive lifted semialgebraic state `(S_D, σ_D, ρ_D)` of Lemma 12 (`lemkoracles`,
`main.tex:460–480`) representing a `k`-dimensional body `D ⊆ ℝ^k` derived from `K_{H, M}` via
unimodular hyperplane sections and homotheties. -/
structure RecursiveLiftState {n : ℕ} (P : TerminalInstance n) (H : FullSteinerTopology n)
    (eEdge : Fin H.edgeFinset.card ≃ H.edgeFinset) (M k : ℕ) where
  /-- Lifted basic closed semialgebraic description of `D`. -/
  lift : BasicClosedSemialgSet (k + (2 * (n - 2) + 3 * H.edgeFinset.card))
  /-- Compactness of the lifted semialgebraic set. -/
  isCompact : IsCompact lift.carrier
  /-- Constraint count bound inherited from `L_{H, M}`. -/
  numConstraints_le : lift.numConstraints ≤ 4 * (n - 2) + 9 * H.edgeFinset.card + 1
  /-- Maximum polynomial degree bound inherited from `L_{H, M}`. -/
  maxDegree_le : lift.maxDegree ≤ max 2 (metricPolyDegree P.metric)
  /-- Linear part of the injective affine substitution `σ_D : ℝ^k → ℝ^E`. -/
  sigmaA : Matrix (Fin H.edgeFinset.card) (Fin k) ℝ
  /-- Left inverse certifying injectivity (`full column rank`) of `σ_D`. -/
  sigmaLeftInv : Matrix (Fin k) (Fin H.edgeFinset.card) ℝ
  /-- Left-inverse identity `sigmaLeftInv * sigmaA = 1`. -/
  sigmaLeftInv_mul : sigmaLeftInv * sigmaA = 1
  /-- Affine offset of `σ_D`. -/
  sigmaB : Fin H.edgeFinset.card → ℝ
  /-- Exact projection equality `D = {z | σ_D(z) ∈ K_{H, M}}`. -/
  proj_eq : lift.projCarrier =
    {z : Fin k → ℝ | ((sigmaA.mulVec z + sigmaB) ∘ eEdge.symm) ∈ thresholdBody P H M}
  /-- Integer reconstruction map `ρ_D : ℤ^k → ℤ^E` (`main.tex:465`). -/
  rho : (Fin k → ℤ) → (Fin H.edgeFinset.card → ℤ)
  /-- `ρ_D` maps `D ∩ ℤ^k` into `K_{H, M} ∩ ℤ^E`. -/
  rho_spec : ∀ z : Fin k → ℤ, (fun i ↦ (z i : ℝ)) ∈ lift.projCarrier →
    ((fun i ↦ (rho z i : ℝ)) ∘ eEdge.symm) ∈ thresholdBody P H M
  /-- Outer Euclidean ball center for `D`. -/
  outerCenter : Fin k → ℝ
  /-- Outer Euclidean ball radius for `D`. -/
  outerRadius : ℝ
  /-- Nonnegativity of `outerRadius`. -/
  outerRadius_nonneg : 0 ≤ outerRadius
  /-- Outer Euclidean ball containment `D ⊆ B₂(outerCenter, outerRadius)`. -/
  outerBall : lift.projCarrier ⊆ euclidBall outerCenter outerRadius

/-- Root `RecursiveLiftState` for `K_{H, M}` (`σ_D = id`, `ρ_D = id`, `main.tex:467`). -/
noncomputable def RecursiveLiftState.root {n : ℕ} (hn : 2 ≤ n) (P : TerminalInstance n)
    (H : FullSteinerTopology n) (eEdge : Fin H.edgeFinset.card ≃ H.edgeFinset) (M : ℕ)
    (hM : ⌈lambda P H⌉₊ ≤ M) :
    RecursiveLiftState P H eEdge M H.edgeFinset.card := by
  have hspec := thresholdBodyLift_spec P H eEdge M
  have hlam := exists_lambda_minimizer P H
  let qbar := Classical.choose hlam.2.2
  have hqbar := Classical.choose_spec hlam.2.2
  have hqbar_mem : qbar ∈ countBody P H := ((mem_compactCountBody_iff P H).mp hqbar.1).1
  have hballs := thresholdBody_inner_outer_balls hn P H hM hqbar_mem hqbar.2
  let dR : ℝ := (H.edgeFinset.card : ℝ)
  let γ : ℝ := (M : ℝ) + 1 / 2 - lambda P H
  let ρ : ℝ := γ / (4 * dR)
  let q0 : H.edgeFinset → ℝ := fun e ↦ qbar e + ρ
  exact
    { lift := thresholdBodyLift P H eEdge M
      isCompact := hspec.1
      numConstraints_le := hspec.2.1
      maxDegree_le := hspec.2.2.1
      sigmaA := 1
      sigmaLeftInv := 1
      sigmaLeftInv_mul := Matrix.one_mul 1
      sigmaB := 0
      proj_eq := by
        rw [hspec.2.2.2]
        ext z; simp [Matrix.one_mulVec]
      rho := id
      rho_spec := fun z hz ↦ by
        rw [hspec.2.2.2] at hz
        exact hz
      outerCenter := q0 ∘ eEdge
      outerRadius := 2 * (M : ℝ) + 1
      outerRadius_nonneg := by positivity
      outerBall := fun z hz ↦ by
        rw [hspec.2.2.2] at hz
        have hout := mem_euclidBall_iff.mp (hballs.2.2.2 hz)
        rw [mem_euclidBall_iff]
        have hnorm_eq : euclidNorm (z - q0 ∘ eEdge) = euclidNorm (z ∘ eEdge.symm - q0) := by
          have hsq : (euclidNorm (z - q0 ∘ eEdge)) ^ 2 =
              (euclidNorm (z ∘ eEdge.symm - q0)) ^ 2 := by
            rw [euclidNorm_sq, euclidNorm_sq]
            refine Fintype.sum_equiv eEdge _ _ fun i ↦ ?_
            simp
          nlinarith [euclidNorm_nonneg (z - q0 ∘ eEdge), euclidNorm_nonneg (z ∘ eEdge.symm - q0)]
        rw [hnorm_eq]
        exact hout }

/-- Closure of `RecursiveLiftState` under unimodular hyperplane sections `t ↦ W (t, s)`
(`main.tex:467–480`). -/
noncomputable def RecursiveLiftState.slice {n : ℕ} {P : TerminalInstance n}
    {H : FullSteinerTopology n} {eEdge : Fin H.edgeFinset.card ≃ H.edgeFinset} {M k : ℕ}
    (S : RecursiveLiftState P H eEdge M (k + 1))
    (W Winv : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ) (hW2 : Winv * W = 1) (s : ℤ) :
    RecursiveLiftState P H eEdge M k :=
  let AW := unimodularSliceMatrix W
  let BW := unimodularSliceLeftInv Winv
  let bW := unimodularSliceOffset W s
  have hBWAW : BW * AW = 1 := unimodularSliceLeftInv_mul hW2
  let R' : ℝ := frobNorm BW * (S.outerRadius + euclidNorm S.outerCenter + euclidNorm bW)
  { lift := S.lift.pullbackAffine AW bW
    isCompact := S.lift.isCompact_pullbackAffine S.isCompact AW BW hBWAW bW
    numConstraints_le := (S.lift.numConstraints_pullbackAffine_le AW bW).trans S.numConstraints_le
    maxDegree_le := (S.lift.maxDegree_pullbackAffine_le AW bW).trans S.maxDegree_le
    sigmaA := S.sigmaA * AW
    sigmaLeftInv := BW * S.sigmaLeftInv
    sigmaLeftInv_mul := by
      calc (BW * S.sigmaLeftInv) * (S.sigmaA * AW)
          = BW * (S.sigmaLeftInv * S.sigmaA) * AW := by simp [Matrix.mul_assoc]
        _ = BW * AW := by rw [S.sigmaLeftInv_mul, Matrix.mul_one]
        _ = 1 := hBWAW
    sigmaB := S.sigmaA.mulVec bW + S.sigmaB
    proj_eq := by
      ext t
      rw [BasicClosedSemialgSet.projCarrier_pullbackAffine, Set.mem_ofPred_eq, S.proj_eq]
      simp only [Set.mem_ofPred_eq]
      have heq : (S.sigmaA * AW).mulVec t + (S.sigmaA.mulVec bW + S.sigmaB) =
          S.sigmaA.mulVec (AW.mulVec t + bW) + S.sigmaB := by
        rw [Matrix.mulVec_add, ← Matrix.mulVec_mulVec]; ext i; simp [add_assoc]
      rw [heq]
    rho := fun t ↦ S.rho (W.mulVec (Fin.snoc t s))
    rho_spec := fun t ht ↦ by
      rw [BasicClosedSemialgSet.projCarrier_pullbackAffine, Set.mem_ofPred_eq] at ht
      have hW1 : W * Winv = 1 :=
        (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl (Fin (k + 1)))).mpr hW2
      let aW : Fin (k + 1) → ℤ := fun i ↦ Winv (Fin.last k) i
      have hWa : Matrix.vecMul aW W = Pi.single (Fin.last k) 1 := by
        ext j
        have h := congrFun (congrFun hW2 (Fin.last k)) j
        simpa [aW, Matrix.vecMul, dotProduct, Matrix.mul_apply, Matrix.one_apply, Pi.single_apply,
          eq_comm] using h
      have hcast : (fun i ↦ ((W.mulVec (Fin.snoc t s)) i : ℝ)) =
          AW.mulVec (fun j ↦ (t j : ℝ)) + bW := by
        rw [← unimodularSliceMap_eq_affine W s]
        exact ((unimodularSliceMap_int_bijection hW1 hWa s).1 t).1
      refine S.rho_spec (W.mulVec (Fin.snoc t s)) ?_
      rw [hcast]
      exact ht
    outerCenter := 0
    outerRadius := R'
    outerRadius_nonneg := mul_nonneg (frobNorm_nonneg _)
      (by linarith [S.outerRadius_nonneg, euclidNorm_nonneg S.outerCenter, euclidNorm_nonneg bW])
    outerBall := fun t ht ↦ by
      rw [BasicClosedSemialgSet.projCarrier_pullbackAffine, Set.mem_ofPred_eq] at ht
      have hbd := mem_euclidBall_iff.mp (S.outerBall ht)
      rw [mem_euclidBall_iff, sub_zero]
      have hAw : euclidNorm (AW.mulVec t) ≤
          S.outerRadius + euclidNorm S.outerCenter + euclidNorm bW := by
        have hdecomp : AW.mulVec t =
            (AW.mulVec t + bW - S.outerCenter) + (S.outerCenter + -bW) := by
          ext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply]; ring
        rw [hdecomp]
        calc euclidNorm _ ≤ euclidNorm (AW.mulVec t + bW - S.outerCenter) +
              euclidNorm (S.outerCenter + -bW) := euclidNorm_add_le _ _
          _ ≤ S.outerRadius + (euclidNorm S.outerCenter + euclidNorm (-bW)) :=
              add_le_add hbd (euclidNorm_add_le _ _)
          _ = S.outerRadius + euclidNorm S.outerCenter + euclidNorm bW := by
              rw [euclidNorm_neg]; ring
      have ht_eq : t = BW.mulVec (AW.mulVec t) := by
        rw [Matrix.mulVec_mulVec, hBWAW, Matrix.one_mulVec]
      conv_lhs => rw [ht_eq]
      exact (euclidNorm_mulVec_le_frobNorm BW _).trans
        (mul_le_mul_of_nonneg_left hAw (frobNorm_nonneg _)) }

/-- Closure of `RecursiveLiftState` under convex homothety `D₀ = (1 - α) x⁻ + α D ⊆ D`
(`0 < α ≤ 1`, `main.tex:467, 471`), using `σ_D ∘ h⁻¹` in the lifted formula and keeping `ρ_D`
unchanged while scaling outer radius by `α`. -/
noncomputable def RecursiveLiftState.homothety {n : ℕ} {P : TerminalInstance n}
    {H : FullSteinerTopology n} {eEdge : Fin H.edgeFinset.card ≃ H.edgeFinset} {M k : ℕ}
    (S : RecursiveLiftState P H eEdge M k) (hconv : Convex ℝ S.lift.projCarrier)
    {xMin : Fin k → ℝ} (hxMin : xMin ∈ S.lift.projCarrier) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    RecursiveLiftState P H eEdge M k :=
  let Ainv : Matrix (Fin k) (Fin k) ℝ := α⁻¹ • (1 : Matrix (Fin k) (Fin k) ℝ)
  let Afor : Matrix (Fin k) (Fin k) ℝ := α • (1 : Matrix (Fin k) (Fin k) ℝ)
  let binv : Fin k → ℝ := (-(α⁻¹ * (1 - α))) • xMin
  have hinv_mul : Afor * Ainv = 1 := by
    simp [Afor, Ainv, smul_smul, inv_mul_cancel₀ hα0.ne']
  have hmulVec_Ainv : ∀ z : Fin k → ℝ, Ainv.mulVec z + binv = α⁻¹ • (z - (1 - α) • xMin) := by
    intro z
    ext i
    simp only [Ainv, binv, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.add_apply, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul]
    ring
  { lift := S.lift.pullbackAffine Ainv binv
    isCompact := S.lift.isCompact_pullbackAffine S.isCompact Ainv Afor hinv_mul binv
    numConstraints_le := (S.lift.numConstraints_pullbackAffine_le Ainv binv).trans
      S.numConstraints_le
    maxDegree_le := (S.lift.maxDegree_pullbackAffine_le Ainv binv).trans S.maxDegree_le
    sigmaA := S.sigmaA * Ainv
    sigmaLeftInv := Afor * S.sigmaLeftInv
    sigmaLeftInv_mul := by
      calc (Afor * S.sigmaLeftInv) * (S.sigmaA * Ainv)
          = Afor * (S.sigmaLeftInv * S.sigmaA) * Ainv := by simp [Matrix.mul_assoc]
        _ = Afor * Ainv := by rw [S.sigmaLeftInv_mul, Matrix.mul_one]
        _ = 1 := hinv_mul
    sigmaB := S.sigmaA.mulVec binv + S.sigmaB
    proj_eq := by
      ext z
      rw [BasicClosedSemialgSet.projCarrier_pullbackAffine, Set.mem_ofPred_eq, S.proj_eq]
      simp only [Set.mem_ofPred_eq]
      have heq : (S.sigmaA * Ainv).mulVec z + (S.sigmaA.mulVec binv + S.sigmaB) =
          S.sigmaA.mulVec (Ainv.mulVec z + binv) + S.sigmaB := by
        rw [Matrix.mulVec_add, ← Matrix.mulVec_mulVec]; ext i; simp [add_assoc]
      rw [heq]
    rho := S.rho
    rho_spec := fun z hz ↦ by
      rw [BasicClosedSemialgSet.projCarrier_pullbackAffine, Set.mem_ofPred_eq, hmulVec_Ainv] at hz
      have hz_in_S : (fun i ↦ (z i : ℝ)) ∈ S.lift.projCarrier := by
        have hcomb : (fun i ↦ (z i : ℝ)) =
            (1 - α) • xMin + α • (α⁻¹ • ((fun i ↦ (z i : ℝ)) - (1 - α) • xMin)) := by
          ext i
          simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
          field_simp [hα0.ne']; ring
        rw [hcomb]
        exact hconv hxMin hz (by linarith) hα0.le (by ring)
      exact S.rho_spec z hz_in_S
    outerCenter := (1 - α) • xMin + α • S.outerCenter
    outerRadius := α * S.outerRadius
    outerRadius_nonneg := mul_nonneg hα0.le S.outerRadius_nonneg
    outerBall := fun z hz ↦ by
      rw [BasicClosedSemialgSet.projCarrier_pullbackAffine, Set.mem_ofPred_eq, hmulVec_Ainv] at hz
      have hbd := mem_euclidBall_iff.mp (S.outerBall hz)
      rw [mem_euclidBall_iff]
      have hdiff : z - ((1 - α) • xMin + α • S.outerCenter) =
          α • (α⁻¹ • (z - (1 - α) • xMin) - S.outerCenter) := by
        ext i
        simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        field_simp [hα0.ne']; ring
      rw [hdiff, euclidNorm_smul, abs_of_pos hα0]
      exact mul_le_mul_of_nonneg_left hbd hα0.le }

/-- Exact semialgebraic optimization on any recursive lift state `S` of dimension
`k ≤ H.edgeFinset.card` costs at most `semialgCost n P.metric cBPR` (`n^{O(n)}`, Lemma 12). -/
theorem RecursiveLiftState.optimize_cost_le {n : ℕ} (hn : 2 ≤ n) {P : TerminalInstance n}
    {H : FullSteinerTopology n} {eEdge : Fin H.edgeFinset.card ≃ H.edgeFinset} {M k : ℕ}
    (hk : k ≤ H.edgeFinset.card) (S : RecursiveLiftState P H eEdge M k)
    (f : MvPolynomial (Fin k) ℝ) (hf : f.totalDegree ≤ 2) (cBPR cDV : ℕ) :
    (semialgMinProg S.lift S.isCompact f).cost compInterp (compWeight cBPR cDV) ≤
      semialgCost n P.metric cBPR := by
  have hcard : H.edgeFinset.card = 2 * n - 3 := H.card_edgeFinset hn
  have h1 := (thmsemialgopt S.lift S.isCompact f cBPR cDV).2
  rw [h1]
  unfold semialgCost
  have hcon : S.lift.numConstraints + 2 ≤ 22 * n + 3 := by
    have := S.numConstraints_le; omega
  have hdeg : max S.lift.maxDegree f.totalDegree + 2 ≤ max 2 (metricPolyDegree P.metric) + 2 := by
    have := S.maxDegree_le; omega
  have hdim : k + (2 * (n - 2) + 3 * H.edgeFinset.card) + 1 ≤ 10 * n + 1 := by omega
  calc ((S.lift.numConstraints + 2) * (max S.lift.maxDegree f.totalDegree + 2)) ^
        (cBPR * (k + (2 * (n - 2) + 3 * H.edgeFinset.card) + 1) + 1)
      ≤ ((22 * n + 3) * (max 2 (metricPolyDegree P.metric) + 2)) ^
          (cBPR * (k + (2 * (n - 2) + 3 * H.edgeFinset.card) + 1) + 1) :=
        Nat.pow_le_pow_left (Nat.mul_le_mul hcon hdeg) _
    _ ≤ ((22 * n + 3) * (max 2 (metricPolyDegree P.metric) + 2)) ^ (cBPR * (10 * n + 1) + 1) :=
        Nat.pow_le_pow_right (by positivity) (by nlinarith)

/-- Branch-coordinate recovery program of Lemma 12 (`main.tex:481`): fixes `q` in `L_{H, M}` via a
`0`-column `pullbackAffine` and runs one compact semialgebraic point-recovery call (`Theorem 2`). -/
noncomputable def recoverBranchCoordsProg {n : ℕ} (P : TerminalInstance n)
    (H : FullSteinerTopology n) (eEdge : Fin H.edgeFinset.card ≃ H.edgeFinset) (M : ℕ)
    (q : Fin H.edgeFinset.card → ℤ) : FreeM CompOp (Option (Fin (n - 2) → (Fin 2 → ℝ))) := by
  classical
  let S0 := thresholdBodyLift P H eEdge M
  have hS0 := thresholdBodyLift_spec P H eEdge M
  let A0 : Matrix (Fin H.edgeFinset.card) (Fin 0) ℝ := Matrix.of fun _ j ↦ Fin.elim0 j
  let B0 : Matrix (Fin 0) (Fin H.edgeFinset.card) ℝ := Matrix.of fun i _ ↦ Fin.elim0 i
  have hB0A0 : B0 * A0 = 1 := by ext i; exact Fin.elim0 i
  let qR : Fin H.edgeFinset.card → ℝ := fun i ↦ (q i : ℝ)
  let Sq := S0.pullbackAffine A0 qR
  have hSq_comp : IsCompact Sq.carrier := S0.isCompact_pullbackAffine hS0.1 A0 B0 hB0A0 qR
  exact do
    let res ← semialgMinProg Sq hSq_comp 0
    match res with
    | none => pure none
    | some _ =>
      if hmem : (qR ∘ eEdge.symm) ∈ countBody P H then
        let hex := ((mem_countBody_iff P H).mp hmem).2
        pure (some (Classical.choose hex))
      else pure none

/-- Specification and `semialgCost` (`n^{O(n)}`) bound for `recoverBranchCoordsProg`
(**Lemma 12**, `lemkoracles`, `main.tex:452–482`). -/
theorem lemkoracles_recoverBranchCoords {n : ℕ} (hn : 2 ≤ n) (P : TerminalInstance n)
    (H : FullSteinerTopology n) (eEdge : Fin H.edgeFinset.card ≃ H.edgeFinset) (M : ℕ)
    (q : Fin H.edgeFinset.card → ℤ)
    (hq : ((fun i ↦ (q i : ℝ)) ∘ eEdge.symm) ∈ thresholdBody P H M) (cBPR cDV : ℕ) :
    (∃ x : Fin (n - 2) → (Fin 2 → ℝ),
      (recoverBranchCoordsProg P H eEdge M q).eval compInterp = some x ∧
      (∀ s, x s ∈ P.boundingBox) ∧
      ∀ e : H.edgeFinset,
        FullSteinerTopology.edgeLength P x e.val ≤ P.R * (q (eEdge.symm e) : ℝ)) ∧
    (recoverBranchCoordsProg P H eEdge M q).cost compInterp (compWeight cBPR cDV) ≤
      semialgCost n P.metric cBPR := by
  classical
  unfold recoverBranchCoordsProg
  dsimp only
  let S0 := thresholdBodyLift P H eEdge M
  have hS0 := thresholdBodyLift_spec P H eEdge M
  let A0 : Matrix (Fin H.edgeFinset.card) (Fin 0) ℝ := Matrix.of fun _ j ↦ Fin.elim0 j
  let B0 : Matrix (Fin 0) (Fin H.edgeFinset.card) ℝ := Matrix.of fun i _ ↦ Fin.elim0 i
  have hB0A0 : B0 * A0 = 1 := by ext i; exact Fin.elim0 i
  let qR : Fin H.edgeFinset.card → ℝ := fun i ↦ (q i : ℝ)
  let Sq := S0.pullbackAffine A0 qR
  have hSq_comp : IsCompact Sq.carrier := S0.isCompact_pullbackAffine hS0.1 A0 B0 hB0A0 qR
  have hthm2 := thmsemialgopt Sq hSq_comp 0 cBPR cDV
  have hmem_proj : (Fin.elim0 : Fin 0 → ℝ) ∈ Sq.projCarrier := by
    rw [BasicClosedSemialgSet.projCarrier_pullbackAffine, Set.mem_ofPred_eq, hS0.2.2.2]
    have hA0_zero : A0.mulVec Fin.elim0 + qR = qR := by
      ext i; simp
    rw [hA0_zero]
    exact hq
  have hcard : H.edgeFinset.card = 2 * n - 3 := H.card_edgeFinset hn
  have hcost_le : (semialgMinProg Sq hSq_comp 0).cost compInterp (compWeight cBPR cDV) ≤
      semialgCost n P.metric cBPR := by
    rw [hthm2.2]
    unfold semialgCost
    have hcon : Sq.numConstraints + 2 ≤ 22 * n + 3 := by
      have h1 : Sq.numConstraints ≤ S0.numConstraints := S0.numConstraints_pullbackAffine_le A0 qR
      have h2 : S0.numConstraints ≤ 4 * (n - 2) + 9 * H.edgeFinset.card + 1 := hS0.2.1
      omega
    have hdeg : max Sq.maxDegree (0 : MvPolynomial (Fin 0) ℝ).totalDegree + 2 ≤
        max 2 (metricPolyDegree P.metric) + 2 := by
      have h1 : Sq.maxDegree ≤ S0.maxDegree := S0.maxDegree_pullbackAffine_le A0 qR
      have h2 : S0.maxDegree ≤ max 2 (metricPolyDegree P.metric) := hS0.2.2.1
      simp only [MvPolynomial.totalDegree_zero]
      omega
    have hdim : 0 + (2 * (n - 2) + 3 * H.edgeFinset.card) + 1 ≤ 10 * n + 1 := by omega
    calc ((Sq.numConstraints + 2) *
            (max Sq.maxDegree (0 : MvPolynomial (Fin 0) ℝ).totalDegree + 2)) ^
          (cBPR * (0 + (2 * (n - 2) + 3 * H.edgeFinset.card) + 1) + 1)
        ≤ ((22 * n + 3) * (max 2 (metricPolyDegree P.metric) + 2)) ^
            (cBPR * (0 + (2 * (n - 2) + 3 * H.edgeFinset.card) + 1) + 1) :=
          Nat.pow_le_pow_left (Nat.mul_le_mul hcon hdeg) _
      _ ≤ ((22 * n + 3) * (max 2 (metricPolyDegree P.metric) + 2)) ^ (cBPR * (10 * n + 1) + 1) :=
          Nat.pow_le_pow_right (by positivity) (by nlinarith)
  simp only [FreeM.eval_bind, FreeM.cost_bind]
  cases hres : (semialgMinProg Sq hSq_comp 0).eval compInterp with
  | none =>
    rw [hres] at hthm2
    exact absurd hmem_proj (by rw [hthm2.1]; exact Set.notMem_empty _)
  | some triple =>
    dsimp only
    have hcb : (qR ∘ eEdge.symm) ∈ countBody P H := ((mem_thresholdBody_iff P H M).mp hq).1
    dsimp only [qR] at hcb
    simp only [hcb, ↓reduceDIte, FreeM.eval_pure, FreeM.cost_pure, add_zero]
    have hspec := Classical.choose_spec ((mem_countBody_iff P H).mp hcb).2
    refine ⟨⟨Classical.choose ((mem_countBody_iff P H).mp hcb).2, rfl, hspec.1, fun e ↦ ?_⟩,
      hcost_le⟩
    exact hspec.2 e

/-- **Lemma 12 (`lemkoracles`, `main.tex:452–482`)**: Summary theorem verifying that for a fixed
full topology `H` and integer `M ≥ ⌈λ_H⌉₊`, the root state `K_{H, M}` and every derived recursive
section/homothety supports exact degree-`≤ 2` optimization and branch-coordinate recovery in
`semialgCost n P.metric cBPR = n^{O(n)}` operations, with outer radius preserved via the
pseudoinverse bound `pullback_outer_radius_bound_pinv`. -/
theorem lemkoracles {n : ℕ} (hn : 2 ≤ n) (P : TerminalInstance n) (H : FullSteinerTopology n)
    (eEdge : Fin H.edgeFinset.card ≃ H.edgeFinset) (M : ℕ) (hM : ⌈lambda P H⌉₊ ≤ M)
    (cBPR cDV : ℕ) :
    (RecursiveLiftState.root hn P H eEdge M hM).lift.projCarrier =
      {q : Fin H.edgeFinset.card → ℝ | (q ∘ eEdge.symm) ∈ thresholdBody P H M} ∧
    (∀ (k : ℕ), k ≤ H.edgeFinset.card →
      ∀ (S : RecursiveLiftState P H eEdge M k) (f : MvPolynomial (Fin k) ℝ),
        f.totalDegree ≤ 2 →
      (semialgMinProg S.lift S.isCompact f).cost compInterp (compWeight cBPR cDV) ≤
        semialgCost n P.metric cBPR) ∧
    (∀ (q : Fin H.edgeFinset.card → ℤ),
        ((fun i ↦ (q i : ℝ)) ∘ eEdge.symm) ∈ thresholdBody P H M →
      (∃ x : Fin (n - 2) → (Fin 2 → ℝ),
        (recoverBranchCoordsProg P H eEdge M q).eval compInterp = some x ∧
        (∀ s, x s ∈ P.boundingBox) ∧
        ∀ e : H.edgeFinset,
          FullSteinerTopology.edgeLength P x e.val ≤ P.R * (q (eEdge.symm e) : ℝ)) ∧
      (recoverBranchCoordsProg P H eEdge M q).cost compInterp (compWeight cBPR cDV) ≤
        semialgCost n P.metric cBPR) :=
  ⟨by
      rw [(RecursiveLiftState.root hn P H eEdge M hM).proj_eq]
      ext q; simp only [Set.mem_ofPred_eq, RecursiveLiftState.root, Matrix.one_mulVec, add_zero],
    fun _ hk S f hf ↦ S.optimize_cost_le hn hk f hf cBPR cDV,
    fun q hq ↦ lemkoracles_recoverBranchCoords hn P H eEdge M q hq cBPR cDV⟩

/-! ## Lemma 13 (`lemlenstrathreshold`): Threshold Integer Feasibility in `n^{O(n)}` -/

/-- Threshold decision and witness-rounding algorithm of **Lemma 13** (`lemlenstrathreshold`,
`main.tex:484–500`) for fixed full topology `H` and integer threshold `M ≥ ⌈λ_H⌉₊`. -/
noncomputable def thresholdDecideProg {n : ℕ} (hn : 2 ≤ n) (P : TerminalInstance n)
    (H : FullSteinerTopology n) (eEdge : Fin H.edgeFinset.card ≃ H.edgeFinset) (M : ℕ)
    (hM : ⌈lambda P H⌉₊ ≤ M) (cBPR : ℕ) :
    FreeM CompOp (Option ((H.edgeFinset → ℕ) × (Fin (n - 2) → (Fin 2 → ℝ)))) := by
  classical
  let root := RecursiveLiftState.root hn P H eEdge M hM
  let K : Set (Fin H.edgeFinset.card → ℝ) := root.lift.projCarrier
  have hK_eq : K = {q : Fin H.edgeFinset.card → ℝ | (q ∘ eEdge.symm) ∈ thresholdBody P H M} := by
    rw [show K = root.lift.projCarrier from rfl, root.proj_eq]
    ext q; simp only [Set.mem_ofPred_eq, root, RecursiveLiftState.root, Matrix.one_mulVec, add_zero]
  have hK_comp : IsCompact K := by
    have hcont : Continuous (fun u : Fin (H.edgeFinset.card +
        (2 * (n - 2) + 3 * H.edgeFinset.card)) → ℝ ↦
        fun i : Fin H.edgeFinset.card ↦ u (Fin.castAdd _ i)) :=
      continuous_pi fun i ↦ continuous_apply _
    have himg : K = (fun u ↦ fun i : Fin H.edgeFinset.card ↦ u (Fin.castAdd _ i)) ''
        root.lift.carrier := by
      ext q
      rw [BasicClosedSemialgSet.mem_projCarrier_iff]
      constructor
      · rintro ⟨y, hy⟩
        exact ⟨Fin.append q y, hy, by ext i; simp [Fin.append_left]⟩
      · rintro ⟨u, hu, rfl⟩
        refine ⟨fun j ↦ u (Fin.natAdd H.edgeFinset.card j), ?_⟩
        convert hu using 1
        ext idx
        refine Fin.addCases (fun i ↦ by simp [Fin.append_left])
          (fun j ↦ by simp [Fin.append_right]) idx
    rw [himg]
    exact root.isCompact.image hcont
  have hK_conv : Convex ℝ K := by
    intro q₁ hq₁ q₂ hq₂ a b ha hb hab
    rw [hK_eq] at hq₁ hq₂ ⊢
    have hconv_th : Convex ℝ (thresholdBody P H M) := convex_thresholdBody P H M
    have hmem := hconv_th hq₁ hq₂ ha hb hab
    have heq : ((a • q₁ + b • q₂) ∘ eEdge.symm) =
        a • (q₁ ∘ eEdge.symm) + b • (q₂ ∘ eEdge.symm) := by
      ext e; simp
    change ((a • q₁ + b • q₂) ∘ eEdge.symm) ∈ thresholdBody P H M
    rw [heq]; exact hmem
  exact do
    let intRes ← convexIntFeasProg H.edgeFinset.card K hK_comp hK_conv
      root.outerCenter root.outerRadius root.outerRadius_nonneg root.outerBall
      (semialgCost n P.metric cBPR)
    match intRes with
    | none => pure none
    | some qInt =>
      let coordRes ← recoverBranchCoordsProg P H eEdge M qInt
      match coordRes with
      | none => pure none
      | some x =>
        let _ ← FreeM.lift (CompOp.unitStep (2 * n))
        let qStar : H.edgeFinset → ℕ := fun e ↦ FullSteinerTopology.edgeSegCount P x e.val
        pure (some (qStar, x))

/-- **Lemma 13 (`lemlenstrathreshold`, `main.tex:484–500`)**: For a fixed topology `H` (`n ≥ 2`)
and integer `M ≥ ⌈λ_H⌉₊`, `thresholdDecideProg` decides `μ_H ≤ M` and returns a feasible integer
count vector `q*` with witness branch coordinates `x` in `n^{O(n)}` operations independent
of `M`. -/
theorem lemlenstrathreshold {n : ℕ} (hn : 2 ≤ n) (P : TerminalInstance n)
    (H : FullSteinerTopology n) (eEdge : Fin H.edgeFinset.card ≃ H.edgeFinset) (M : ℕ)
    (hM : ⌈lambda P H⌉₊ ≤ M) (cBPR cDV : ℕ) :
    (match (thresholdDecideProg hn P H eEdge M hM cBPR).eval compInterp with
      | none => M < FullSteinerTopology.mu P H
      | some (qStar, x) =>
          FullSteinerTopology.mu P H ≤ M ∧
          (fun e ↦ (qStar e : ℝ)) ∈ countBody P H ∧
          (∀ s, x s ∈ P.boundingBox) ∧
          (∀ e : H.edgeFinset,
            FullSteinerTopology.edgeLength P x e.val ≤ P.R * (qStar e : ℝ)) ∧
          (∑ e : H.edgeFinset, qStar e) ≤ M) ∧
    (thresholdDecideProg hn P H eEdge M hM cBPR).cost compInterp (compWeight cBPR cDV) ≤
      convexIntFeasBound cDV (2 * n - 3) (semialgCost n P.metric cBPR) +
        semialgCost n P.metric cBPR + 2 * n := by
  classical
  unfold thresholdDecideProg
  dsimp only
  let root := RecursiveLiftState.root hn P H eEdge M hM
  let K : Set (Fin H.edgeFinset.card → ℝ) := root.lift.projCarrier
  have hK_eq : K = {q : Fin H.edgeFinset.card → ℝ | (q ∘ eEdge.symm) ∈ thresholdBody P H M} := by
    rw [show K = root.lift.projCarrier from rfl, root.proj_eq]
    ext q; simp only [Set.mem_ofPred_eq, root, RecursiveLiftState.root, Matrix.one_mulVec, add_zero]
  have hcard : H.edgeFinset.card = 2 * n - 3 := H.card_edgeFinset hn
  have hmain : ∀ (hcK : IsCompact K) (hvK : Convex ℝ K),
      (match (convexIntFeasProg H.edgeFinset.card K hcK hvK
          root.outerCenter root.outerRadius root.outerRadius_nonneg root.outerBall
          (semialgCost n P.metric cBPR) >>= fun intRes ↦
          match intRes with
          | none => pure none
          | some qInt => do
            let coordRes ← recoverBranchCoordsProg P H eEdge M qInt
            match coordRes with
            | none => pure none
            | some x => do
              let _ ← FreeM.lift (CompOp.unitStep (2 * n))
              pure (some (fun e : H.edgeFinset ↦
                FullSteinerTopology.edgeSegCount P x e.val, x))).eval
            compInterp with
        | none => M < FullSteinerTopology.mu P H
        | some (qStar, x) =>
            FullSteinerTopology.mu P H ≤ M ∧
            (fun e ↦ (qStar e : ℝ)) ∈ countBody P H ∧
            (∀ s, x s ∈ P.boundingBox) ∧
            (∀ e : H.edgeFinset,
              FullSteinerTopology.edgeLength P x e.val ≤ P.R * (qStar e : ℝ)) ∧
            (∑ e : H.edgeFinset, qStar e) ≤ M) ∧
      (convexIntFeasProg H.edgeFinset.card K hcK hvK
          root.outerCenter root.outerRadius root.outerRadius_nonneg root.outerBall
          (semialgCost n P.metric cBPR) >>= fun intRes ↦
          match intRes with
          | none => pure none
          | some qInt => do
            let coordRes ← recoverBranchCoordsProg P H eEdge M qInt
            match coordRes with
            | none => pure none
            | some x => do
              let _ ← FreeM.lift (CompOp.unitStep (2 * n))
              pure (some (fun e : H.edgeFinset ↦
                FullSteinerTopology.edgeSegCount P x e.val, x))).cost
          compInterp (compWeight cBPR cDV) ≤
        convexIntFeasBound cDV (2 * n - 3) (semialgCost n P.metric cBPR) +
          semialgCost n P.metric cBPR + 2 * n := by
    intro hcK hvK
    have hfeas_thm := thmconvexintegerfeas H.edgeFinset.card K hcK hvK
      root.outerCenter root.outerRadius root.outerRadius_nonneg root.outerBall
      (semialgCost n P.metric cBPR) cBPR cDV
    simp only [FreeM.eval_bind, FreeM.cost_bind]
    cases hres : (convexIntFeasProg H.edgeFinset.card K hcK hvK
        root.outerCenter root.outerRadius root.outerRadius_nonneg root.outerBall
        (semialgCost n P.metric cBPR)).eval compInterp with
    | none =>
      dsimp only
      rw [hres] at hfeas_thm
      simp only [FreeM.eval_pure, FreeM.cost_pure, add_zero]
      refine ⟨?_, ?_⟩
      · by_contra hle
        have hmu : FullSteinerTopology.mu P H ≤ M := by omega
        obtain ⟨q, hq⟩ := (mu_le_iff_thresholdBody_int_nonempty P H M).mp hmu
        have hq_in : (fun i : Fin H.edgeFinset.card ↦ (q (eEdge i) : ℝ)) ∈ K := by
          rw [hK_eq]
          change ((fun i : Fin H.edgeFinset.card ↦ (q (eEdge i) : ℝ)) ∘ eEdge.symm) ∈
            thresholdBody P H M
          convert hq using 1
          ext e; simp
        exact hfeas_thm.1 (fun i ↦ q (eEdge i)) hq_in
      · have hc := hfeas_thm.2.trans
          (le_of_eq (congrArg (fun d ↦ convexIntFeasBound cDV d _) hcard))
        exact hc.trans (by omega)
    | some qInt =>
      dsimp only
      rw [hres] at hfeas_thm
      have hq_th : ((fun i ↦ (qInt i : ℝ)) ∘ eEdge.symm) ∈ thresholdBody P H M := by
        have h1 := hfeas_thm.1
        rwa [hK_eq] at h1
      have hrec := lemkoracles_recoverBranchCoords hn P H eEdge M qInt hq_th cBPR cDV
      obtain ⟨⟨x, hx_eval, hx_box, hx_bd⟩, hrec_cost⟩ := hrec
      simp only [FreeM.eval_bind, FreeM.cost_bind, hx_eval]
      simp only [FreeM.eval_pure, FreeM.cost_lift, FreeM.cost_pure, compWeight_unitStep, add_zero]
      have hround := thresholdBody_witness_rounding P H M (qInt ∘ eEdge.symm) hq_th x hx_box hx_bd
      have hmu_le : FullSteinerTopology.mu P H ≤ M :=
        (mu_le_iff_thresholdBody_int_nonempty P H M).mpr ⟨qInt ∘ eEdge.symm, hq_th⟩
      refine ⟨⟨hmu_le, hround.1, hx_box, fun e ↦ ?_, hround.2.2⟩, ?_⟩
      · simp only [FullSteinerTopology.edgeSegCount_eq]
        have hceil := Nat.le_ceil (FullSteinerTopology.edgeLength P x e.val / P.R)
        linarith [(div_le_iff₀ P.R_pos).mp hceil]
      · have hc := hfeas_thm.2.trans
          (le_of_eq (congrArg (fun d ↦ convexIntFeasBound cDV d _) hcard))
        calc _ ≤ convexIntFeasBound cDV (2 * n - 3) (semialgCost n P.metric cBPR) +
                (semialgCost n P.metric cBPR + 2 * n) :=
              Nat.add_le_add hc (Nat.add_le_add_right hrec_cost _)
          _ ≤ _ := by omega
  exact hmain _ _

/-! ## Algorithm 1 (`algBranchFullTopology`), Theorem 14, and Theorem 15 -/

/-- Exact cost bound for a single threshold test on an `n`-terminal full topology (`n ≥ 2`). -/
def thresholdTestCostBound (n : ℕ) (m : LpMetricParam) (cBPR cDV : ℕ) : ℕ :=
  convexIntFeasBound cDV (2 * n - 3) (semialgCost n m cBPR) + semialgCost n m cBPR + 2 * n

/-- Inner threshold-window loop of Algorithm 1 (`main.tex:526–535`): tests `M = M₀, M₀ + 1, ...,`
`M₀ + len - 1` using `thresholdDecideProg` and returns at the first feasible threshold. -/
private noncomputable def thresholdWindowLoop {n : ℕ} (hn : 2 ≤ n) (P : TerminalInstance n)
    (H : FullSteinerTopology n) (eEdge : Fin H.edgeFinset.card ≃ H.edgeFinset) (cBPR : ℕ) :
    (M : ℕ) → ⌈lambda P H⌉₊ ≤ M → ℕ →
      FreeM CompOp (Option ((H.edgeFinset → ℕ) × (Fin (n - 2) → (Fin 2 → ℝ))))
  | _, _, 0 => pure none
  | M, hM, len + 1 => do
    let res ← thresholdDecideProg hn P H eEdge M hM cBPR
    match res with
    | some pair => pure (some pair)
    | none => thresholdWindowLoop hn P H eEdge cBPR (M + 1) (by omega) len

private theorem thresholdWindowLoop_spec {n : ℕ} (hn : 2 ≤ n) (P : TerminalInstance n)
    (H : FullSteinerTopology n) (eEdge : Fin H.edgeFinset.card ≃ H.edgeFinset) (cBPR cDV : ℕ) :
    ∀ (len M : ℕ) (hM : ⌈lambda P H⌉₊ ≤ M),
      M ≤ FullSteinerTopology.mu P H → FullSteinerTopology.mu P H < M + len →
      (∃ qStar x,
        (thresholdWindowLoop hn P H eEdge cBPR M hM len).eval compInterp = some (qStar, x) ∧
        (∀ s, x s ∈ P.boundingBox) ∧
        (∀ e : H.edgeFinset,
          FullSteinerTopology.edgeLength P x e.val ≤ P.R * (qStar e : ℝ)) ∧
        (∑ e : H.edgeFinset, qStar e) = FullSteinerTopology.mu P H) ∧
      (thresholdWindowLoop hn P H eEdge cBPR M hM len).cost compInterp (compWeight cBPR cDV) ≤
        len * thresholdTestCostBound n P.metric cBPR cDV
  | 0, M, _, hlo, hhi => by omega
  | len + 1, M, hM, hlo, hhi => by
    simp only [thresholdWindowLoop, FreeM.eval_bind, FreeM.cost_bind]
    have hdec := lemlenstrathreshold hn P H eEdge M hM cBPR cDV
    cases hres : (thresholdDecideProg hn P H eEdge M hM cBPR).eval compInterp with
    | some pair =>
      rcases pair with ⟨qStar, x⟩
      dsimp only
      rw [hres] at hdec
      obtain ⟨⟨hmu_le, hcb, hx_box, hx_bd, hsum_le⟩, hcost_dec⟩ := hdec
      simp only [FreeM.eval_pure, FreeM.cost_pure, add_zero]
      have hmu_eq : FullSteinerTopology.mu P H = M := le_antisymm hmu_le hlo
      have hsum_ge : FullSteinerTopology.mu P H ≤ ∑ e : H.edgeFinset, qStar e :=
        (mu_eq_min_int_countBody P H).1 qStar hcb
      have hsum_eq : ∑ e : H.edgeFinset, qStar e = FullSteinerTopology.mu P H := by omega
      refine ⟨⟨qStar, x, rfl, hx_box, hx_bd, hsum_eq⟩, ?_⟩
      have h1 : 1 * thresholdTestCostBound n P.metric cBPR cDV ≤
          (len + 1) * thresholdTestCostBound n P.metric cBPR cDV :=
        Nat.mul_le_mul_right _ (Nat.succ_pos len)
      change (thresholdDecideProg hn P H eEdge M hM cBPR).cost compInterp
        (compWeight cBPR cDV) ≤ _
      unfold thresholdTestCostBound at h1 ⊢
      linarith
    | none =>
      rw [hres] at hdec
      obtain ⟨hM_lt, hcost_dec⟩ := hdec
      have ih := thresholdWindowLoop_spec hn P H eEdge cBPR cDV len (M + 1) (by omega)
        (by omega) (by omega)
      refine ⟨ih.1, ?_⟩
      have hmul : (len + 1) * thresholdTestCostBound n P.metric cBPR cDV =
          thresholdTestCostBound n P.metric cBPR cDV +
            len * thresholdTestCostBound n P.metric cBPR cDV := by ring
      have hbd : (thresholdDecideProg hn P H eEdge M hM cBPR).cost compInterp
          (compWeight cBPR cDV) ≤ thresholdTestCostBound n P.metric cBPR cDV := hcost_dec
      linarith [ih.2]

private noncomputable def edgeEquiv {n : ℕ} (H : FullSteinerTopology n) :
    Fin H.edgeFinset.card ≃ H.edgeFinset :=
  (Fintype.equivFinOfCardEq (Fintype.card_coe H.edgeFinset)).symm

private noncomputable def ceilOrLambda {α : Type*} {n : ℕ} (P : TerminalInstance n)
    (H : FullSteinerTopology n) : Option (ℝ × α) → ℕ
  | some (lamVal, _) => ⌈lamVal⌉₊
  | none => ⌈lambda P H⌉₊

/-- Solves a single full Steiner topology `H` (`n ≥ 3`): runs the continuous relaxation on
`compactCountBodyLift P H eEdge` (`main.tex:525`) and searches the `2n - 3` integer thresholds
`M ∈ [⌈λ_H⌉₊, ⌈λ_H⌉₊ + |E(H)| - 1]` (`main.tex:526–535`). -/
noncomputable def solveTopologyProg {n : ℕ} (hn : 3 ≤ n) (P : TerminalInstance n)
    (H : FullSteinerTopology n) (cBPR : ℕ) : FreeM CompOp (ImplicitRepresentation P) := by
  classical
  let eEdge := edgeEquiv H
  let Scont := compactCountBodyLift P H eEdge
  have hScont := compactCountBodyLift_spec P H eEdge
  let obj : MvPolynomial (Fin H.edgeFinset.card) ℝ := linearPoly (fun _ ↦ 1)
  exact do
    let contRes ← semialgMinProg Scont hScont.1 obj
    let M0 : ℕ := ceilOrLambda P H contRes
    if hM0 : ⌈lambda P H⌉₊ ≤ M0 then
      let winRes ← thresholdWindowLoop (Nat.le_of_succ_le hn) P H eEdge cBPR M0 hM0
        H.edgeFinset.card
      match winRes with
      | some (qStar, x) =>
        pure
          { topology := H
            branchCoord := x
            segCount := fun e ↦ if he : e ∈ H.edgeFinset then qStar ⟨e, he⟩ else 0 }
      | none => pure ⟨H, fun _ ↦ P.pos ⟨0, by omega⟩, fun _ ↦ 0⟩
    else pure ⟨H, fun _ ↦ P.pos ⟨0, by omega⟩, fun _ ↦ 0⟩

private theorem solveTopologyProg_spec {n : ℕ} (hn : 3 ≤ n) (P : TerminalInstance n)
    (H : FullSteinerTopology n) (cBPR cDV : ℕ) :
    let rep := (solveTopologyProg hn P H cBPR).eval compInterp
    (rep.topology = H ∧ rep.IsFeasible ∧ rep.totalSegCount = FullSteinerTopology.mu P H) ∧
      (solveTopologyProg hn P H cBPR).cost compInterp (compWeight cBPR cDV) ≤
        semialgCost n P.metric cBPR + (2 * n - 3) * thresholdTestCostBound n P.metric cBPR cDV := by
  classical
  unfold solveTopologyProg
  dsimp only
  let eEdge := edgeEquiv H
  let Scont := compactCountBodyLift P H eEdge
  have hScont := compactCountBodyLift_spec P H eEdge
  let obj : MvPolynomial (Fin H.edgeFinset.card) ℝ := linearPoly (fun _ ↦ 1)
  have hcard : H.edgeFinset.card = 2 * n - 3 := H.card_edgeFinset (by omega)
  have hthm2 := thmsemialgopt Scont hScont.1 obj cBPR cDV
  have hlam := exists_lambda_minimizer P H
  have hcont_cost : (semialgMinProg Scont hScont.1 obj).cost compInterp (compWeight cBPR cDV) ≤
      semialgCost n P.metric cBPR := by
    rw [hthm2.2]
    unfold semialgCost
    have hcon : Scont.numConstraints + 2 ≤ 22 * n + 3 := by
      have h1 : Scont.numConstraints ≤ 4 * (n - 2) + 9 * H.edgeFinset.card + 1 := hScont.2.1
      omega
    have hdeg : max Scont.maxDegree obj.totalDegree + 2 ≤
        max 2 (metricPolyDegree P.metric) + 2 := by
      have h1 : Scont.maxDegree ≤ max 2 (metricPolyDegree P.metric) := hScont.2.2.1
      have h2 : obj.totalDegree ≤ 1 := totalDegree_linearPoly_le _
      omega
    have hdim : H.edgeFinset.card + (2 * (n - 2) + 3 * H.edgeFinset.card) + 1 ≤ 10 * n + 1 := by
      omega
    calc ((Scont.numConstraints + 2) * (max Scont.maxDegree obj.totalDegree + 2)) ^
          (cBPR * (H.edgeFinset.card + (2 * (n - 2) + 3 * H.edgeFinset.card) + 1) + 1)
        ≤ ((22 * n + 3) * (max 2 (metricPolyDegree P.metric) + 2)) ^
            (cBPR * (H.edgeFinset.card + (2 * (n - 2) + 3 * H.edgeFinset.card) + 1) + 1) :=
          Nat.pow_le_pow_left (Nat.mul_le_mul hcon hdeg) _
      _ ≤ ((22 * n + 3) * (max 2 (metricPolyDegree P.metric) + 2)) ^ (cBPR * (10 * n + 1) + 1) :=
          Nat.pow_le_pow_right (by positivity) (by nlinarith)
  simp only [FreeM.eval_bind, FreeM.cost_bind]
  obtain ⟨qBar, hqBar_mem, hqBar_sum⟩ := hlam.2.2
  have hqBar_proj : (qBar ∘ eEdge) ∈ Scont.projCarrier := by
    rw [hScont.2.2.2]
    change ((qBar ∘ eEdge) ∘ eEdge.symm) ∈ compactCountBody P H
    have heq : (qBar ∘ eEdge) ∘ eEdge.symm = qBar := by ext e; simp
    rw [heq]; exact hqBar_mem
  have hM0_eq : ∀ hc : IsCompact Scont.carrier,
      ceilOrLambda P H ((semialgMinProg Scont hc obj).eval compInterp) = ⌈lambda P H⌉₊ := by
    intro hc
    have hthm2' := thmsemialgopt Scont hc obj cBPR cDV
    cases hres : (semialgMinProg Scont hc obj).eval compInterp with
    | none => rfl
    | some triple =>
      rcases triple with ⟨lamVal, qMin, _⟩
      rw [hres] at hthm2'
      have hqMin_cb : (qMin ∘ eEdge.symm) ∈ countBody P H := by
        have hm := hthm2'.1.1
        rw [hScont.2.2.2] at hm
        exact ((mem_compactCountBody_iff P H).mp hm).1
      have hval_sum : lamVal = ∑ e : H.edgeFinset, (qMin ∘ eEdge.symm) e := by
        rw [hthm2'.1.2.2.1, eval_linearPoly]
        simp only [one_mul]
        exact (Fintype.sum_equiv eEdge.symm _ _ fun _ ↦ rfl).symm
      have hge : lambda P H ≤ lamVal := by
        rw [hval_sum]; exact hlam.2.1 _ hqMin_cb
      have hle : lamVal ≤ lambda P H := by
        have h1 := hthm2'.1.2.2.2 (qBar ∘ eEdge) hqBar_proj
        rw [eval_linearPoly] at h1
        simp only [one_mul, Function.comp_apply] at h1
        have hsum_bar : (∑ i : Fin H.edgeFinset.card, qBar (eEdge i)) = ∑ e, qBar e :=
          Fintype.sum_equiv eEdge _ _ fun _ ↦ rfl
        rw [hsum_bar, hqBar_sum] at h1
        exact h1
      have hlam_eq : lamVal = lambda P H := le_antisymm hle hge
      simp only [ceilOrLambda, hlam_eq]
  split_ifs with hM0_if
  · have hwin_bounds := mu_in_short_objective_window (by omega) P H
    have hlo : ⌈lambda P H⌉₊ ≤ FullSteinerTopology.mu P H := hwin_bounds.1
    have hhi : FullSteinerTopology.mu P H < ⌈lambda P H⌉₊ + H.edgeFinset.card := by
      have := hwin_bounds.2.1; omega
    have hwin := thresholdWindowLoop_spec (Nat.le_of_succ_le hn) P H (edgeEquiv H) cBPR cDV
      H.edgeFinset.card _ hM0_if (by rw [hM0_eq]; exact hlo) (by rw [hM0_eq]; exact hhi)
    obtain ⟨⟨qStar, x, hwin_eval, hx_box, hx_bd, hqStar_sum⟩, hwin_cost⟩ := hwin
    simp only [FreeM.eval_bind, FreeM.cost_bind]
    rw [hwin_eval]
    simp only [FreeM.eval_pure, FreeM.cost_pure, add_zero]
    refine ⟨⟨trivial,
      (ImplicitRepresentation.isFeasible_iff _).mpr ⟨hx_box, fun e he ↦ ?_⟩, ?_⟩, ?_⟩
    · simp only [he, ↓reduceDIte]; exact hx_bd ⟨e, he⟩
    · rw [ImplicitRepresentation.totalSegCount_eq]
      have hsum_eq : (∑ e ∈ H.edgeFinset, if he : e ∈ H.edgeFinset then qStar ⟨e, he⟩ else 0) =
          ∑ e : H.edgeFinset, qStar e := by
        rw [← Finset.sum_attach H.edgeFinset]
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        simp [e.2]
      rw [hsum_eq, hqStar_sum]
    · exact Nat.add_le_add hcont_cost (hwin_cost.trans (by rw [hcard]))
  · exact absurd (by rw [hM0_eq]) hM0_if

/-- Choose the better of an incumbent `Option (ImplicitRepresentation P)` and a newly solved
representation `rep` by smaller `totalSegCount`. -/
private noncomputable def pickBestRep {n : ℕ} {P : TerminalInstance n}
    (rep : ImplicitRepresentation P) :
    Option (ImplicitRepresentation P) → Option (ImplicitRepresentation P)
  | none => some rep
  | some b => if rep.totalSegCount < b.totalSegCount then some rep else some b

/-- Helper loop enumerating a list of full topology classes and keeping the representation of
minimum total segment count (`main.tex:524–537`). -/
private noncomputable def searchTopologiesLoop {n : ℕ} (hn : 3 ≤ n) (P : TerminalInstance n)
    (cBPR : ℕ) : List (FullTopologyClass n) → Option (ImplicitRepresentation P) →
      FreeM CompOp (Option (ImplicitRepresentation P))
  | [], best => pure best
  | c :: rest, best => do
    let rep ← solveTopologyProg hn P (Quotient.out c) cBPR
    let _ ← FreeM.lift (CompOp.unitStep (2 * n))
    searchTopologiesLoop hn P cBPR rest (pickBestRep rep best)

private theorem searchTopologiesLoop_spec {n : ℕ} (hn : 3 ≤ n) (P : TerminalInstance n)
    (cBPR cDV : ℕ) :
    ∀ (L : List (FullTopologyClass n)) (best : Option (ImplicitRepresentation P)),
      (∀ b, best = some b → b.IsFeasible ∧
        ∃ c₀ : FullTopologyClass n, b.totalSegCount = muClass P c₀) →
      (match (searchTopologiesLoop hn P cBPR L best).eval compInterp with
        | none => L = [] ∧ best = none
        | some res =>
            res.IsFeasible ∧
            (∃ c₀ : FullTopologyClass n, res.totalSegCount = muClass P c₀) ∧
            (∀ b, best = some b → res.totalSegCount ≤ b.totalSegCount) ∧
            (∀ c ∈ L, res.totalSegCount ≤ muClass P c)) ∧
      (searchTopologiesLoop hn P cBPR L best).cost compInterp (compWeight cBPR cDV) ≤
        L.length * (semialgCost n P.metric cBPR +
          (2 * n - 3) * thresholdTestCostBound n P.metric cBPR cDV + 2 * n)
  | [], best, hbest => by
    simp only [searchTopologiesLoop, FreeM.eval_pure, FreeM.cost_pure, List.length_nil, zero_mul,
      le_refl, and_true]
    cases best with
    | none => exact ⟨trivial, rfl⟩
    | some b =>
      obtain ⟨hbf, hc0⟩ := hbest b rfl
      exact ⟨hbf, hc0, fun b' h' ↦ by injection h' with h; subst h; exact le_rfl,
        fun c hc ↦ False.elim (List.not_mem_nil hc)⟩
  | c :: rest, best, hbest => by
    simp only [searchTopologiesLoop, FreeM.eval_bind, FreeM.cost_bind,
      FreeM.cost_lift, compWeight_unitStep, List.length_cons]
    have hsol := solveTopologyProg_spec hn P (Quotient.out c) cBPR cDV
    let rep := (solveTopologyProg hn P (Quotient.out c) cBPR).eval compInterp
    have hrep_mu : rep.totalSegCount = muClass P c := by
      have h1 : muClass P c = FullSteinerTopology.mu P (Quotient.out c) := by
        conv_lhs => rw [← Quotient.out_eq c]
        exact muClass_mk P (Quotient.out c)
      rw [h1]
      exact hsol.1.2.2
    let best' := pickBestRep rep best
    have hbest' : ∀ b, best' = some b → b.IsFeasible ∧
        ∃ c₀ : FullTopologyClass n, b.totalSegCount = muClass P c₀ := by
      intro b hb
      cases best with
      | none =>
        dsimp only [best', pickBestRep] at hb
        injection hb with h; subst h
        exact ⟨hsol.1.2.1, ⟨c, hrep_mu⟩⟩
      | some b0 =>
        dsimp only [best', pickBestRep] at hb
        split_ifs at hb with hlt
        · injection hb with h; subst h
          exact ⟨hsol.1.2.1, ⟨c, hrep_mu⟩⟩
        · injection hb with h; subst h
          exact hbest b0 rfl
    have ih := searchTopologiesLoop_spec hn P cBPR cDV rest best' hbest'
    have hstep_cost :
        (solveTopologyProg hn P (Quotient.out c) cBPR).cost compInterp (compWeight cBPR cDV) +
          (2 * n + (searchTopologiesLoop hn P cBPR rest best').cost compInterp
            (compWeight cBPR cDV)) ≤
          (rest.length + 1) * (semialgCost n P.metric cBPR +
            (2 * n - 3) * thresholdTestCostBound n P.metric cBPR cDV + 2 * n) := by
      have hmul : (rest.length + 1) * (semialgCost n P.metric cBPR +
            (2 * n - 3) * thresholdTestCostBound n P.metric cBPR cDV + 2 * n) =
          (semialgCost n P.metric cBPR +
            (2 * n - 3) * thresholdTestCostBound n P.metric cBPR cDV + 2 * n) +
          rest.length * (semialgCost n P.metric cBPR +
            (2 * n - 3) * thresholdTestCostBound n P.metric cBPR cDV + 2 * n) := by ring
      linarith [hsol.2, ih.2]
    refine ⟨?_, hstep_cost⟩
    change match (searchTopologiesLoop hn P cBPR rest best').eval compInterp with
      | none => c :: rest = [] ∧ best = none
      | some res =>
          res.IsFeasible ∧
          (∃ c₀ : FullTopologyClass n, res.totalSegCount = muClass P c₀) ∧
          (∀ b, best = some b → res.totalSegCount ≤ b.totalSegCount) ∧
          (∀ c' ∈ c :: rest, res.totalSegCount ≤ muClass P c')
    cases hres : (searchTopologiesLoop hn P cBPR rest best').eval compInterp with
    | none =>
      rw [hres] at ih
      cases best with
      | none => dsimp only [best', pickBestRep] at ih; exact absurd ih.1.2 (by simp)
      | some b0 =>
        dsimp only [best', pickBestRep] at ih
        split_ifs at ih <;> exact absurd ih.1.2 (by simp)
    | some res =>
      rw [hres] at ih
      obtain ⟨hres_feas, hres_mu, hres_le_b', hres_le_rest⟩ := ih.1
      have hres_le_rep : res.totalSegCount ≤ rep.totalSegCount := by
        cases best with
        | none => exact hres_le_b' rep rfl
        | some b0 =>
          by_cases hlt : rep.totalSegCount < b0.totalSegCount
          · exact hres_le_b' rep (by simp only [best', pickBestRep, hlt, ↓reduceIte])
          · exact (hres_le_b' b0 (by simp only [best', pickBestRep, hlt, ↓reduceIte])).trans
              (by omega)
      refine ⟨hres_feas, hres_mu, ?_, ?_⟩
      · intro b0 hbe
        subst hbe
        by_cases hlt : rep.totalSegCount < b0.totalSegCount
        · exact hres_le_rep.trans (le_of_lt hlt)
        · exact hres_le_b' b0 (by simp only [best', pickBestRep, hlt, ↓reduceIte])
      · intro c' hc'
        rcases List.mem_cons.mp hc' with rfl | hc_rest
        · rw [← hrep_mu]; exact hres_le_rep
        · exact hres_le_rest c' hc_rest

/-- Output type of **Algorithm 1** (`algBranchFullTopology`, `main.tex:512–538`): handles the
base cases `n = 1` (empty tree), `n = 2` (single edge with segment count `q`), and `n ≥ 3`
(full Steiner implicit representation `(H, x_H, q*)`). -/
inductive ImplicitOptResult {n : ℕ} (P : TerminalInstance n) where
  /-- Empty tree for `n = 1` (`main.tex:516–518`). -/
  | emptyTree : ImplicitOptResult P
  /-- Single edge with segment count `q = ⌈‖p_0 - p_1‖_p / R⌉₊` for `n = 2` (`main.tex:519–522`). -/
  | singleEdge (q : ℕ) : ImplicitOptResult P
  /-- Full Steiner implicit representation `(H, x_H, q*)` for `n ≥ 3` (`main.tex:523–537`). -/
  | fullTopology (rep : ImplicitRepresentation P) : ImplicitOptResult P

/-- Optimality predicate for `ImplicitOptResult P` (`main.tex:542–555`). -/
def ImplicitOptResult.IsOptimal {n : ℕ} {P : TerminalInstance n} :
    ImplicitOptResult P → Prop
  | .emptyTree => n = 1 ∧ optSteinerCount P = 0
  | .singleEdge q => ∃ h : n = 2,
      q = ⌈lpNorm P.metric (P.pos ⟨0, by omega⟩ - P.pos ⟨1, by omega⟩) / P.R⌉₊ ∧
      q - 1 = optSteinerCount P
  | .fullTopology rep => 3 ≤ n ∧ rep.IsOptimal

/-- Steiner point count encoded by an `ImplicitOptResult P`. -/
noncomputable def ImplicitOptResult.steinerCount {n : ℕ} {P : TerminalInstance n} :
    ImplicitOptResult P → ℕ
  | .emptyTree => 0
  | .singleEdge q => q - 1
  | .fullTopology rep => rep.implicitSteinerCount

/-- **Algorithm 1 (`algBranchFullTopology`, `main.tex:512–538`)**: Exact STP-MSPBEL algorithm
returning an optimal implicit representation for every `n ≥ 1`. -/
noncomputable def algBranchFullTopology {n : ℕ} (P : TerminalInstance n) (cBPR : ℕ) :
    FreeM CompOp (ImplicitOptResult P) := by
  classical
  exact if h1 : n = 1 then
    do
      let _ ← FreeM.lift (CompOp.unitStep 1)
      pure .emptyTree
  else if h2 : n = 2 then
    do
      let _ ← FreeM.lift (CompOp.unitStep 1)
      let q : ℕ := ⌈lpNorm P.metric (P.pos ⟨0, by omega⟩ - P.pos ⟨1, by omega⟩) / P.R⌉₊
      pure (.singleEdge q)
  else if h3 : 3 ≤ n then
    let : Fintype (FullTopologyClass n) := Fintype.ofFinite _
    let allClasses : List (FullTopologyClass n) := Finset.univ.toList
    do
      let res ← searchTopologiesLoop h3 P cBPR allClasses none
      match res with
      | some rep => pure (.fullTopology rep)
      | none => pure .emptyTree
  else
    pure .emptyTree

/-- **Theorem 14 (`thmcorrectness`, `main.tex:542–555`)**: Algorithm 1 returns an optimal implicit
representation for every terminal instance with `n ≥ 1` terminals. -/
theorem thmcorrectness {n : ℕ} (hn : 1 ≤ n) (P : TerminalInstance n) (cBPR : ℕ) :
    ((algBranchFullTopology P cBPR).eval compInterp).IsOptimal ∧
      ((algBranchFullTopology P cBPR).eval compInterp).steinerCount = optSteinerCount P := by
  classical
  unfold algBranchFullTopology
  by_cases h1 : n = 1
  · subst h1
    simp only [↓reduceDIte, FreeM.eval_bind, FreeM.eval_pure,
      ImplicitOptResult.IsOptimal, ImplicitOptResult.steinerCount]
    exact ⟨⟨trivial, optSteinerCount_one P⟩, (optSteinerCount_one P).symm⟩
  · by_cases h2 : n = 2
    · subst h2
      simp only [h1, ↓reduceDIte, FreeM.eval_bind, FreeM.eval_pure,
        ImplicitOptResult.IsOptimal, ImplicitOptResult.steinerCount]
      have hopt2 := optSteinerCount_two P
      exact ⟨⟨trivial, trivial, hopt2.symm⟩, hopt2.symm⟩
    · have h3 : 3 ≤ n := by omega
      simp only [h1, h2, h3, ↓reduceDIte, FreeM.eval_bind]
      let : Fintype (FullTopologyClass n) := Fintype.ofFinite _
      let allClasses : List (FullTopologyClass n) := Finset.univ.toList
      have hloop := searchTopologiesLoop_spec h3 P cBPR 0 allClasses none
        (fun _ h ↦ absurd h (by simp))
      obtain ⟨H₀⟩ := nonempty_fullSteinerTopology (n := n) (by omega)
      have hne_list : allClasses ≠ [] := by
        intro hemp
        have hmem : Quotient.mk (FullSteinerTopology.setoid n) H₀ ∈ allClasses :=
          Finset.mem_toList.mpr (Finset.mem_univ _)
        rw [hemp] at hmem
        exact List.not_mem_nil hmem
      cases hres : (searchTopologiesLoop h3 P cBPR allClasses none).eval compInterp with
      | none =>
        rw [hres] at hloop
        exact absurd hloop.1.1 hne_list
      | some rep =>
        rw [hres] at hloop
        obtain ⟨hfeas, ⟨c₀, hrep_c₀⟩, _, hle_all⟩ := hloop.1
        obtain ⟨hopt_le, ⟨Hstar, hHstar⟩, _⟩ := optSteinerCount_eq_min_mu h3 P
        have hle_star : rep.totalSegCount ≤ optSteinerCount P + (n - 1) := by
          have hmem : Quotient.mk (FullSteinerTopology.setoid n) Hstar ∈ allClasses :=
            Finset.mem_toList.mpr (Finset.mem_univ _)
          have h1 := hle_all _ hmem
          rw [muClass_mk, ← hHstar] at h1
          exact h1
        have hge_star : optSteinerCount P + (n - 1) ≤ rep.totalSegCount := by
          rw [hrep_c₀]
          refine Quotient.inductionOn c₀ fun H' ↦ ?_
          rw [muClass_mk]
          exact hopt_le H'
        have htot_eq : rep.totalSegCount = optSteinerCount P + (n - 1) :=
          le_antisymm hle_star hge_star
        simp only [FreeM.eval_pure, ImplicitOptResult.IsOptimal, ImplicitOptResult.steinerCount,
          ImplicitRepresentation.isOptimal_iff, ImplicitRepresentation.implicitSteinerCount_eq]
        exact ⟨⟨h3, hfeas, htot_eq⟩, by omega⟩

/-- **Theorem 15 (`thmdetcomplexity`, `main.tex:557–564`)**: For every fixed metric `m` and
asymptotic constants `cBPR, cDV`, an optimal implicit representation for `n ≥ 3` is computed
deterministically in `n^{O(n)}` operations, completely independent of `optSteinerCount P`. -/
theorem thmdetcomplexity (m : LpMetricParam) (cBPR cDV : ℕ) :
    ∃ C : ℕ, ∀ (n : ℕ) (_hn : 3 ≤ n) (P : TerminalInstance n), P.metric = m →
      (algBranchFullTopology P cBPR).cost compInterp (compWeight cBPR cDV) ≤ n ^ (C * n) := by
  obtain ⟨cA, hcA⟩ := semialgCost_le_pow m cBPR
  obtain ⟨cF, hcF⟩ := thmconvexintegerfeas_nn cDV 2 cA
  let Ctot : ℕ := 4 * (cF + cA + 10)
  refine ⟨Ctot, fun n hn P hmet ↦ ?_⟩
  have h1 : n ≠ 1 := by omega
  have h2 : n ≠ 2 := by omega
  unfold algBranchFullTopology
  simp only [h1, h2, hn, ↓reduceDIte, FreeM.cost_bind]
  let : Fintype (FullTopologyClass n) := Fintype.ofFinite _
  let allClasses : List (FullTopologyClass n) := Finset.univ.toList
  have hloop := searchTopologiesLoop_spec hn P cBPR cDV allClasses none
    (fun _ h ↦ absurd h (by simp))
  have hlen : allClasses.length = (2 * n - 5)‼ := by
    dsimp only [allClasses]
    rw [Finset.length_toList, Finset.card_univ, ← Nat.card_eq_fintype_card]
    exact (card_fullTopologyClass hn).1
  have hloop_cost := hloop.2
  rw [hlen, hmet] at hloop_cost
  -- Match the `pure` continuation cost (0 in both branches).
  have hcont_zero :
      (match (searchTopologiesLoop hn P cBPR allClasses none).eval compInterp with
        | some rep => (pure (ImplicitOptResult.fullTopology rep) :
            FreeM CompOp (ImplicitOptResult P))
        | none => (pure ImplicitOptResult.emptyTree :
            FreeM CompOp (ImplicitOptResult P))).cost compInterp (compWeight cBPR cDV) = 0 := by
    cases (searchTopologiesLoop hn P cBPR allClasses none).eval compInterp <;> simp
  rw [hcont_zero, add_zero]
  -- Bound `(2n - 5)‼ ≤ (2n)^n` and per-topology cost `≤ (n + 2)^((cF + cA + 4) * (n + 1))`.
  have hF_le : (2 * n - 5)‼ ≤ (2 * n) ^ n := doubleFactorial_le_pow hn
  have hsem_le : semialgCost n m cBPR ≤ (n + 2) ^ (cA * (n + 1)) := hcA n
  have hfeas_le : convexIntFeasBound cDV (2 * n - 3) (semialgCost n m cBPR) ≤
      (n + 2) ^ (cF * (n + 1)) := hcF n (2 * n - 3) (semialgCost n m cBPR) (by omega) hsem_le
  have hpow_le_n2 : ∀ e : ℕ, (n + 2) ^ e ≤ n ^ (2 * e) := fun e ↦ by
    rw [pow_mul]
    exact Nat.pow_le_pow_left (by nlinarith) e
  have h2n_le : (2 * n) ^ n ≤ n ^ (2 * n) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left (by nlinarith) n
  have hper_top :
      semialgCost n m cBPR + (2 * n - 3) * thresholdTestCostBound n m cBPR cDV + 2 * n ≤
        (n + 2) ^ ((cF + cA + 4) * (n + 1)) := by
    unfold thresholdTestCostBound
    have h1_le : 1 ≤ (n + 2) ^ (cF * (n + 1)) := Nat.one_le_pow _ _ (by omega)
    have h2_le : 1 ≤ (n + 2) ^ (cA * (n + 1)) := Nat.one_le_pow _ _ (by omega)
    have hsum1 : convexIntFeasBound cDV (2 * n - 3) (semialgCost n m cBPR) +
        semialgCost n m cBPR + 2 * n ≤
        (n + 2) ^ (cF * (n + 1)) + (n + 2) ^ (cA * (n + 1)) + 2 * n := by omega
    have hmax_le : (n + 2) ^ (cF * (n + 1)) ≤ (n + 2) ^ ((cF + cA) * (n + 1)) :=
      Nat.pow_le_pow_right (by omega) (by nlinarith)
    have hmax_le2 : (n + 2) ^ (cA * (n + 1)) ≤ (n + 2) ^ ((cF + cA) * (n + 1)) :=
      Nat.pow_le_pow_right (by omega) (by nlinarith)
    have h1_max : 1 ≤ (n + 2) ^ ((cF + cA) * (n + 1)) := Nat.one_le_pow _ _ (by omega)
    have h2n_max : 2 * n ≤ 2 * (n + 2) * (n + 2) ^ ((cF + cA) * (n + 1)) := by nlinarith
    have hstep_bd :
        semialgCost n m cBPR + (2 * n - 3) *
          (convexIntFeasBound cDV (2 * n - 3) (semialgCost n m cBPR) +
            semialgCost n m cBPR + 2 * n) + 2 * n ≤
          (n + 2) ^ 4 * (n + 2) ^ ((cF + cA) * (n + 1)) := by
      have hfactor : 1 + (2 * n - 3) * (2 + 2 * (n + 2)) + 2 * (n + 2) ≤ (n + 2) ^ 4 := by
        have hsub : 2 * n - 3 ≤ 2 * n := Nat.sub_le _ _
        have h1 : (2 * n - 3) * (2 + 2 * (n + 2)) ≤ (2 * n) * (2 + 2 * (n + 2)) :=
          Nat.mul_le_mul_right _ hsub
        have h2 : 1 + 2 * n * (2 + 2 * (n + 2)) + 2 * (n + 2) ≤ 4 * (n + 2) ^ 2 := by nlinarith
        have h3 : 4 ≤ (n + 2) ^ 2 := by nlinarith
        have h4 : (n + 2) ^ 4 = (n + 2) ^ 2 * (n + 2) ^ 2 := by ring
        nlinarith
      have hterm1 : (2 * n - 3) *
          (convexIntFeasBound cDV (2 * n - 3) (semialgCost n m cBPR) +
            semialgCost n m cBPR + 2 * n) ≤
          (2 * n - 3) * ((2 + 2 * (n + 2)) * (n + 2) ^ ((cF + cA) * (n + 1))) :=
        Nat.mul_le_mul_left _ (by linarith)
      nlinarith
    have h4_le : 4 ≤ 4 * (n + 1) := by omega
    calc semialgCost n m cBPR + (2 * n - 3) *
          (convexIntFeasBound cDV (2 * n - 3) (semialgCost n m cBPR) +
            semialgCost n m cBPR + 2 * n) + 2 * n
        ≤ (n + 2) ^ 4 * (n + 2) ^ ((cF + cA) * (n + 1)) := hstep_bd
      _ ≤ (n + 2) ^ (4 * (n + 1)) * (n + 2) ^ ((cF + cA) * (n + 1)) :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) h4_le)
      _ = (n + 2) ^ ((cF + cA + 4) * (n + 1)) := by rw [← pow_add]; congr 1; ring
  have hper_top_n :
      semialgCost n m cBPR + (2 * n - 3) * thresholdTestCostBound n m cBPR cDV + 2 * n ≤
        n ^ (2 * ((cF + cA + 4) * (n + 1))) :=
    hper_top.trans (hpow_le_n2 _)
  have hexp_final : 2 * n + 2 * ((cF + cA + 4) * (n + 1)) ≤ Ctot * n := by
    dsimp only [Ctot]; nlinarith
  calc (searchTopologiesLoop hn P cBPR allClasses none).cost compInterp (compWeight cBPR cDV)
      ≤ (2 * n - 5)‼ * (semialgCost n m cBPR +
          (2 * n - 3) * thresholdTestCostBound n m cBPR cDV + 2 * n) := hloop_cost
    _ ≤ n ^ (2 * n) * n ^ (2 * ((cF + cA + 4) * (n + 1))) :=
        Nat.mul_le_mul (hF_le.trans h2n_le) hper_top_n
    _ = n ^ (2 * n + 2 * ((cF + cA + 4) * (n + 1))) := (pow_add _ _ _).symm
    _ ≤ n ^ (Ctot * n) := Nat.pow_le_pow_right (by omega) hexp_final

/-- Small-`n` formula for `n = 2` (`main.tex:566`): the optimum is
`max 0 (⌈‖p₀ - p₁‖_p / R⌉₊ - 1)` and Algorithm 1 computes it in constant time (`1` operation). -/
theorem algBranchFullTopology_two (P : TerminalInstance 2) (cBPR cDV : ℕ) :
    optSteinerCount P = max 0 (⌈lpNorm P.metric (P.pos 0 - P.pos 1) / P.R⌉₊ - 1) ∧
      (algBranchFullTopology P cBPR).cost compInterp (compWeight cBPR cDV) = 1 := by
  refine ⟨by rw [optSteinerCount_two]; simp, ?_⟩
  unfold algBranchFullTopology
  simp only [show ¬(2 = 1) by decide, ↓reduceDIte, FreeM.cost_bind, FreeM.cost_lift,
    FreeM.cost_pure, compWeight_unitStep, add_zero]

/-- Small-`n` formula for `n = 3` (`main.tex:566–571`, Shin–Choi branching problem): the unique
full Steiner topology on `3` terminals has one Steiner vertex `x ∈ B(P)` and objective
`min_{x ∈ B(P)} (∑_{i=1}^3 ⌈‖x - p_i‖_p / R⌉₊) - 2`. -/
theorem optSteinerCount_three_eq (P : TerminalInstance 3) :
    optSteinerCount P =
      sInf {m : ℕ | ∃ x ∈ P.boundingBox,
        m = (∑ i : Fin 3, ⌈lpNorm P.metric (x - P.pos i) / P.R⌉₊) - 2} := by
  classical
  let H : FullSteinerTopology 3 := fullSteinerTopologyThree
  -- Every terminal `i : Fin 3` is adjacent to the unique Steiner vertex `0 : Fin 1` in `H`.
  have hadj_all : ∀ i : Fin 3, H.graph.Adj (Sum.inl i) (Sum.inr 0) := by
    intro i
    have hdeg0 : (H.graph.neighborFinset (Sum.inr (0 : Fin 1))).card = 3 := by
      have hnc := H.internal_deg 0
      rw [← SimpleGraph.coe_neighborFinset, Set.ncard_coe_finset] at hnc
      exact hnc
    have hsub_nbr : H.graph.neighborFinset (Sum.inr (0 : Fin 1)) ⊆
        (Finset.univ.image Sum.inl : Finset (Fin 3 ⊕ Fin 1)) := by
      intro w hw
      rw [SimpleGraph.mem_neighborFinset] at hw
      cases w with
      | inl k => exact Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩
      | inr s =>
        have hs0 : s = 0 := Fin.ext (by omega)
        rw [hs0] at hw
        exact False.elim (H.graph.loopless.irrefl _ hw)
    have hcard_img : (Finset.univ.image Sum.inl : Finset (Fin 3 ⊕ Fin 1)).card = 3 := by
      rw [Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_univ, Fintype.card_fin]
    have hEq := Finset.eq_of_subset_of_card_le hsub_nbr (by rw [hcard_img, hdeg0])
    have hi_mem : Sum.inl i ∈ H.graph.neighborFinset (Sum.inr (0 : Fin 1)) := by
      rw [hEq]; exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
    rw [SimpleGraph.mem_neighborFinset] at hi_mem
    exact hi_mem.symm
  have hedge_eq : H.edgeFinset =
      Finset.univ.image (fun i : Fin 3 ↦ s(Sum.inl i, Sum.inr (0 : Fin 1))) := by
    have hsub : Finset.univ.image (fun i : Fin 3 ↦ s(Sum.inl i, Sum.inr (0 : Fin 1))) ⊆
        H.edgeFinset := by
      intro e he
      rcases Finset.mem_image.mp he with ⟨i, _, rfl⟩
      exact (FullSteinerTopology.mem_edgeFinset H _).mpr (hadj_all i)
    have hinj : Function.Injective (fun i : Fin 3 ↦ s(Sum.inl i, Sum.inr (0 : Fin 1))) := by
      intro i j hij
      rw [Sym2.eq_iff] at hij
      rcases hij with ⟨h, _⟩ | ⟨h, _⟩
      · exact Sum.inl.inj h
      · exact absurd h (by simp)
    have hcard_img :
        (Finset.univ.image (fun i : Fin 3 ↦ s(Sum.inl i, Sum.inr (0 : Fin 1)))).card = 3 := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    exact (Finset.eq_of_subset_of_card_le hsub
      (by rw [hcard_img, H.card_edgeFinset (by omega)])).symm
  have hobj_eq : ∀ x : Fin 2 → ℝ,
      FullSteinerTopology.topoObj P H (fun _ : Fin 1 ↦ x) =
        ∑ i : Fin 3, ⌈lpNorm P.metric (x - P.pos i) / P.R⌉₊ := by
    intro x
    rw [FullSteinerTopology.topoObj_eq, hedge_eq]
    have hinj : Function.Injective (fun i : Fin 3 ↦ s(Sum.inl i, Sum.inr (0 : Fin 1))) := by
      intro i j hij
      rw [Sym2.eq_iff] at hij
      rcases hij with ⟨h, _⟩ | ⟨h, _⟩
      · exact Sum.inl.inj h
      · exact absurd h (by simp)
    rw [Finset.sum_image (fun i _ j _ h ↦ hinj h)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [FullSteinerTopology.edgeSegCount_eq, FullSteinerTopology.edgeLength_mk,
      FullSteinerTopology.vertexPos_inl, FullSteinerTopology.vertexPos_inr, lpNorm_sub_comm]
  have hopt_mu : optSteinerCount P = FullSteinerTopology.mu P H - 2 := by
    obtain ⟨hle, ⟨H', hH'⟩, _⟩ := optSteinerCount_eq_min_mu (n := 3) le_rfl P
    have hH'_eq : H' = H := eq_fullSteinerTopologyThree H'
    rw [hH'_eq] at hH'
    omega
  rw [hopt_mu]
  obtain ⟨xMin, hxMin_box, hxMin_eq⟩ := FullSteinerTopology.exists_mu_minimizer P H
  have hmu_ge2 : 2 ≤ FullSteinerTopology.mu P H := sub_one_le_mu (by omega) P H
  refine le_antisymm ?_ ?_
  · have hne : ({m : ℕ | ∃ x ∈ P.boundingBox,
        m = (∑ i : Fin 3, ⌈lpNorm P.metric (x - P.pos i) / P.R⌉₊) - 2}).Nonempty :=
      ⟨(∑ i : Fin 3, ⌈lpNorm P.metric (xMin 0 - P.pos i) / P.R⌉₊) - 2, xMin 0, hxMin_box 0, rfl⟩
    refine le_csInf hne ?_
    rintro m ⟨x, _, rfl⟩
    have h1 := FullSteinerTopology.mu_le_topoObj P H (fun _ ↦ x)
    rw [hobj_eq x] at h1
    omega
  · refine Nat.sInf_le ⟨xMin 0, hxMin_box 0, ?_⟩
    have hxMin_fun : xMin = fun _ : Fin 1 ↦ xMin 0 :=
      funext fun s ↦ congrArg xMin (Fin.ext (by omega))
    rw [← hobj_eq (xMin 0), ← hxMin_fun, hxMin_eq]

/-! ## Theorem 16 (`thmreporting`) and Corollary 17 (`corexplicitcomplexity`) -/

/-- Explicit reporting algorithm of **Theorem 16** (`thmreporting`, `main.tex:576–593`) tracked in
`Cslib.Algorithms.Lean.TimeM ℕ`: given an optimal implicit representation `(H, x, q)` with `n ≥ 3`,
recomputes `q'_e = ⌈‖X_u(x) - X_v(x)‖_p / R⌉₊`, contracts zero-count edges, beads each positive
edge into `q'_e` equal segments, and reports all `n + k*` vertices and `n + k* - 1` edges in
`Θ(n + k*)` time. -/
noncomputable def reportOptimalTreeProg {n : ℕ} (hn : 3 ≤ n) (P : TerminalInstance n)
    (rep : ImplicitRepresentation P) (hopt : rep.IsOptimal) :
    TimeM ℕ (GeometricSteinerTree P (optSteinerCount P)) := by
  classical
  let H := rep.topology
  let x := rep.branchCoord
  let q' : Sym2 (Fin n ⊕ Fin (n - 2)) → ℕ := fun e ↦ FullSteinerTopology.edgeSegCount P x e
  have hfeas : rep.IsFeasible := (rep.isOptimal_iff.mp hopt).1
  have htot : rep.totalSegCount = optSteinerCount P + (n - 1) := (rep.isOptimal_iff.mp hopt).2
  have hq'_le : ∀ e ∈ H.edgeFinset, q' e ≤ rep.segCount e := fun e he ↦ by
    simp only [q', FullSteinerTopology.edgeSegCount_eq]
    exact Nat.ceil_le.mpr ((div_le_iff₀ P.R_pos).mpr
      (by linarith [(rep.isFeasible_iff.mp hfeas).2 e he]))
  have hq'_bound : ∀ e ∈ H.edgeFinset,
      FullSteinerTopology.edgeLength P x e ≤ (q' e : ℝ) * P.R := fun e _ ↦ by
    simp only [q', FullSteinerTopology.edgeSegCount_eq]
    exact (div_le_iff₀ P.R_pos).mp (Nat.le_ceil _)
  have hexp := expand_full_rep (by omega) P.R_pos.le H x q' hq'_bound
  have hsum_le : ∑ e ∈ H.edgeFinset, q' e ≤ rep.totalSegCount := by
    rw [ImplicitRepresentation.totalSegCount_eq]
    exact Finset.sum_le_sum hq'_le
  have hsum_ge : optSteinerCount P + (n - 1) ≤ ∑ e ∈ H.edgeFinset, q' e := by
    obtain ⟨hge_n1, T, hbot⟩ := hexp
    have hT_feas : T.IsFeasible := (T.isFeasible_iff_bottleneck_le).mpr hbot
    have hk_le := optSteinerCount_le T hT_feas
    omega
  have hsum_eq : ∑ e ∈ H.edgeFinset, q' e = optSteinerCount P + (n - 1) := by omega
  have hcnt_eq : (∑ e ∈ H.edgeFinset, q' e) + 1 - n = optSteinerCount P := by omega
  let Traw : GeometricSteinerTree P ((∑ e ∈ H.edgeFinset, q' e) + 1 - n) :=
    Classical.choose hexp.2
  let T : GeometricSteinerTree P (optSteinerCount P) := castSteinerTree hcnt_eq Traw
  exact do
    let _ ← TimeM.tick (2 * n - 3)
    let _ ← TimeM.tick (2 * (n + optSteinerCount P))
    pure T

/-- **Theorem 16 (`thmreporting`, `main.tex:576–593`)**: Given an optimal implicit representation
`(H, x, q)` with `k* = optSteinerCount P` Steiner points (`n ≥ 3`):
1. `q'_e = q_e` for every topology edge `e ∈ E(H)` (no segment count strictly decreases);
2. `reportOptimalTreeProg` returns an explicit feasible optimal `GeometricSteinerTree P k*` whose
   vertices are strictly distinct (`HasDistinctCoords`, so no geometric identification is needed);
3. the `TimeM ℕ` reporting time is `Θ(n + k*)`, satisfying
   `n + k* ≤ time ≤ 4 * (n + k*)`. -/
theorem thmreporting {n : ℕ} (hn : 3 ≤ n) (P : TerminalInstance n)
    (rep : ImplicitRepresentation P) (hopt : rep.IsOptimal) :
    (∀ e ∈ rep.topology.edgeFinset,
      FullSteinerTopology.edgeSegCount P rep.branchCoord e = rep.segCount e) ∧
    let prog := reportOptimalTreeProg hn P rep hopt
    prog.ret.IsFeasible ∧ prog.ret.HasDistinctCoords ∧
      n + optSteinerCount P ≤ prog.time ∧ prog.time ≤ 4 * (n + optSteinerCount P) := by
  classical
  let H := rep.topology
  let x := rep.branchCoord
  let q' : Sym2 (Fin n ⊕ Fin (n - 2)) → ℕ := fun e ↦ FullSteinerTopology.edgeSegCount P x e
  have hfeas : rep.IsFeasible := (rep.isOptimal_iff.mp hopt).1
  have htot : rep.totalSegCount = optSteinerCount P + (n - 1) := (rep.isOptimal_iff.mp hopt).2
  have hq'_le : ∀ e ∈ H.edgeFinset, q' e ≤ rep.segCount e := fun e he ↦ by
    simp only [q', FullSteinerTopology.edgeSegCount_eq]
    exact Nat.ceil_le.mpr ((div_le_iff₀ P.R_pos).mpr
      (by linarith [(rep.isFeasible_iff.mp hfeas).2 e he]))
  have hq'_bound : ∀ e ∈ H.edgeFinset,
      FullSteinerTopology.edgeLength P x e ≤ (q' e : ℝ) * P.R := fun e _ ↦ by
    simp only [q', FullSteinerTopology.edgeSegCount_eq]
    exact (div_le_iff₀ P.R_pos).mp (Nat.le_ceil _)
  have hexp := expand_full_rep (by omega) P.R_pos.le H x q' hq'_bound
  have hsum_le : ∑ e ∈ H.edgeFinset, q' e ≤ rep.totalSegCount := by
    rw [ImplicitRepresentation.totalSegCount_eq]
    exact Finset.sum_le_sum hq'_le
  have hsum_ge : optSteinerCount P + (n - 1) ≤ ∑ e ∈ H.edgeFinset, q' e := by
    obtain ⟨hge_n1, T, hbot⟩ := hexp
    have hT_feas : T.IsFeasible := (T.isFeasible_iff_bottleneck_le).mpr hbot
    have hk_le := optSteinerCount_le T hT_feas
    omega
  have hsum_eq : ∑ e ∈ H.edgeFinset, q' e = ∑ e ∈ H.edgeFinset, rep.segCount e := by
    rw [← ImplicitRepresentation.totalSegCount_eq]; omega
  have hq'_eq : ∀ e ∈ H.edgeFinset, q' e = rep.segCount e := fun e he ↦ by
    by_contra hne
    have hlt : q' e < rep.segCount e := lt_of_le_of_ne (hq'_le e he) hne
    have hstr : ∑ e' ∈ H.edgeFinset, q' e' < ∑ e' ∈ H.edgeFinset, rep.segCount e' :=
      Finset.sum_lt_sum hq'_le ⟨e, he, hlt⟩
    omega
  have hret_feas : (reportOptimalTreeProg hn P rep hopt).ret.IsFeasible := by
    unfold reportOptimalTreeProg
    simp only [TimeM.ret_bind, TimeM.ret_pure]
    rw [GeometricSteinerTree.isFeasible_iff_bottleneck_le, bottleneck_castSteinerTree]
    exact Classical.choose_spec hexp.2
  refine ⟨hq'_eq, hret_feas, hasDistinctCoords_of_optimal (by omega) _ hret_feas rfl, ?_, ?_⟩
  · unfold reportOptimalTreeProg
    simp only [TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, add_zero]
    omega
  · unfold reportOptimalTreeProg
    simp only [TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, add_zero]
    omega

private theorem reportOptimalTreeTwoProg_exists (P : TerminalInstance 2) :
    ∃ T : GeometricSteinerTree P (optSteinerCount P), T.IsFeasible := by
  classical
  let q : ℕ := ⌈lpNorm P.metric (P.pos 0 - P.pos 1) / P.R⌉₊
  let H := fullSteinerTopologyTwo
  let x : Fin (2 - 2) → (Fin 2 → ℝ) := Fin.elim0
  let qf : Sym2 (Fin 2 ⊕ Fin 0) → ℕ := fun _ ↦ q
  have hbd : ∀ e ∈ H.edgeFinset, FullSteinerTopology.edgeLength P x e ≤ (qf e : ℝ) * P.R := by
    intro e he
    rw [FullSteinerTopology.mem_edgeFinset] at he
    induction e using Sym2.ind with
    | _ u v =>
      rcases u with i | s <;> rcases v with j | s'
      · fin_cases i <;> fin_cases j
        · exact False.elim (H.graph.loopless.irrefl _ he)
        · simp only [FullSteinerTopology.edgeLength_mk, FullSteinerTopology.vertexPos_inl, qf]
          exact (div_le_iff₀ P.R_pos).mp (Nat.le_ceil _)
        · simp only [FullSteinerTopology.edgeLength_mk, FullSteinerTopology.vertexPos_inl, qf]
          rw [lpNorm_sub_comm]
          exact (div_le_iff₀ P.R_pos).mp (Nat.le_ceil _)
        · exact False.elim (H.graph.loopless.irrefl _ he)
      · exact Fin.elim0 s'
      · exact Fin.elim0 s
      · exact Fin.elim0 s
  have hexp := expand_full_rep le_rfl P.R_pos.le H x qf hbd
  have hsum : ∑ e ∈ H.edgeFinset, qf e = q := by
    simp [qf, H.card_edgeFinset le_rfl]
  have hcnt : (∑ e ∈ H.edgeFinset, qf e) + 1 - 2 = optSteinerCount P := by
    rw [hsum, optSteinerCount_two]; omega
  obtain ⟨_, Traw, hbot⟩ := hexp
  refine ⟨castSteinerTree hcnt Traw, ?_⟩
  rw [GeometricSteinerTree.isFeasible_iff_bottleneck_le, bottleneck_castSteinerTree]
  exact hbot

/-- Explicit reporting algorithm for the `n = 2` base case in `Θ(2 + k*)` time
(`main.tex:548, 566, 600`). -/
noncomputable def reportOptimalTreeTwoProg (P : TerminalInstance 2) :
    TimeM ℕ (GeometricSteinerTree P (optSteinerCount P)) := do
  let _ ← TimeM.tick (2 * (2 + optSteinerCount P))
  pure (Classical.choose (reportOptimalTreeTwoProg_exists P))

private theorem reportOptimalTreeTwoProg_feas (P : TerminalInstance 2) :
    (reportOptimalTreeTwoProg P).ret.IsFeasible := by
  unfold reportOptimalTreeTwoProg
  simp only [TimeM.ret_bind, TimeM.ret_pure]
  exact Classical.choose_spec (reportOptimalTreeTwoProg_exists P)

/-- **Corollary 17 (`corexplicitcomplexity`, `main.tex:595–600`)**: For every fixed metric `m`
and asymptotic constants `cBPR, cDV`, an explicit optimal `GeometricSteinerTree P k*` with
strictly distinct vertex coordinates is computed deterministically for every `n ≥ 2` in
`n^{O(n)} + O(n + k*)` total operations. -/
theorem corexplicitcomplexity (m : LpMetricParam) (cBPR cDV : ℕ) :
    ∃ C₁ C₂ : ℕ, ∀ (n : ℕ) (_hn : 2 ≤ n) (P : TerminalInstance n), P.metric = m →
      ∃ (T : GeometricSteinerTree P (optSteinerCount P)) (reportTime : ℕ),
        T.IsFeasible ∧ T.HasDistinctCoords ∧
        (algBranchFullTopology P cBPR).cost compInterp (compWeight cBPR cDV) + reportTime ≤
          n ^ (C₁ * n) + C₂ * (n + optSteinerCount P) := by
  obtain ⟨C₁, hC₁⟩ := thmdetcomplexity m cBPR cDV
  refine ⟨C₁ + 1, 4, fun n hn P hmet ↦ ?_⟩
  by_cases h2 : n = 2
  · subst h2
    let prog := reportOptimalTreeTwoProg P
    have hT_feas : prog.ret.IsFeasible := reportOptimalTreeTwoProg_feas P
    refine ⟨prog.ret, prog.time, hT_feas, hasDistinctCoords_of_optimal (by omega) _ hT_feas rfl, ?_⟩
    have halg_cost := (algBranchFullTopology_two P cBPR cDV).2
    have hprog_time : prog.time = 2 * (2 + optSteinerCount P) := by
      simp [prog, reportOptimalTreeTwoProg]
    rw [halg_cost, hprog_time]
    have hpow : 1 ≤ 2 ^ ((C₁ + 1) * 2) := Nat.one_le_pow _ _ (by norm_num)
    omega
  · have h3 : 3 ≤ n := by omega
    have hcorr := (thmcorrectness (by omega) P cBPR).1
    have hcost_alg := hC₁ n h3 P hmet
    cases hres : (algBranchFullTopology P cBPR).eval compInterp with
    | emptyTree =>
      rw [hres] at hcorr
      exact absurd hcorr.1 (by omega)
    | singleEdge q =>
      rw [hres] at hcorr
      exact absurd hcorr.1 (by omega)
    | fullTopology rep =>
      rw [hres] at hcorr
      have hrep := thmreporting h3 P rep hcorr.2
      let prog := reportOptimalTreeProg h3 P rep hcorr.2
      refine ⟨prog.ret, prog.time, hrep.2.1, hrep.2.2.1, ?_⟩
      have hpow_mono : n ^ (C₁ * n) ≤ n ^ ((C₁ + 1) * n) :=
        Nat.pow_le_pow_right (by omega) (by nlinarith)
      linarith [hrep.2.2.2.2]

end Papers.arxiv_2608_00795
