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

public import Papers.arxiv_2608_00741.CubeRootLowerBound
public import Papers.arxiv_2608_00741.SampleToQueryLifting

import CslibFrontier.Probability.Collision
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lower Bounds in the Quantum Sampling Access Model (Lemma 4.3, Theorem 4.4)

This module completes Section 4.2 (`Lower Bound`) of Gao–Xu–Zheng–Li, *"Quantum Speedups for
Testing Similar Means"* (`arXiv:2608.00741`), unconditionally under standard Lean axioms:

- **Lemma 4.3 (`uniformity_testing_lower_bound`, `chen2025listlemma`)**:
  combines `uniformity_testing_cube_root_lower_bound` ($\Omega(n^{1/3})$) and
  `uniformity_testing_quarter_lower_bound` ($\Omega(n^{1/4}/\epsilon)$) to prove
  `(1 / 170) * (n^(1/3) + n^(1/4) / ε) ≤ C.queries` for any purified quantum uniformity tester.
- **Quarter-power sampling lower bound (`sampling_access_quarter_lower_bound`)**:
  combines planar-rotation Hellinger perturbation (for small `m`) with `sample_to_query_lifting`
  and Paninski's second-moment bound via `Cslib.Probability.PMF.dist_uniform_sq_le` (for `m ≥ 193`)
  to prove `(1 / 600) * (1 - γ) * m^(1/4) / ε ≤ C.queries` for every quantum sampling-access tester.
- **Theorem 4.4 (`sampling_access_lower_bound`, `thm: lower bound of Oracle B`)**:
  combines `sampling_access_cube_root_lower_bound` and `sampling_access_quarter_lower_bound` to
  prove `(1 / 1200) * (m^(1/3) + (1 - γ) * m^(1/4) / ε) ≤ C.queries`.
- **Formalization Note witness (`source_sampling_lower_bound_D'_has_similar_means`)**:
  verifies that the source proof's literal `D'` (`main.tex:567–568`) with identical component
  means `((1 - ε) / 2) * n` satisfies `HasSimilarMeans γ` and hence is not `ε`-far from
  `γ`-similar means.
-/

public section

namespace Papers.arxiv_2608_00741

open scoped BigOperators
open Cslib.Quantum Cslib.Probability.PMF Cslib.DistributionTesting

/-! ### Lemma 4.3 (`chen2025listlemma`): Purified Quantum Uniformity Testing Lower Bound -/

/-- **Lemma 4.3 (`chen2025listlemma`)** of `arXiv:2608.00741`: any purified quantum uniformity
tester over `Fin n` (`4 ≤ n`, `0 < ε ≤ 1/2`, `n^2 + 1 ≤ |G|`) makes
$\Omega(n^{1/3} + n^{1/4}/\epsilon)$ oracle queries, specifically at least
`(1 / 170) * (n^(1/3) + n^(1/4) / ε)` queries. -/
theorem uniformity_testing_lower_bound {n : ℕ} [NeZero n] (hn : 4 ≤ n)
    {G W : Type*} [Fintype G] [DecidableEq G] [Fintype W]
    (hG : n ^ 2 + 1 ≤ Fintype.card G) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (init : Fin n × G) (C : QuantumOracleCircuit (Fin n × G) W)
    (acc : Finset ((Fin n × G) × OracleMode × W))
    (htest : IsPurifiedUniformityTester ε init C acc) :
    (1 / 170 : ℝ) * ((n : ℝ) ^ (1 / 3 : ℝ) + (n : ℝ) ^ (1 / 4 : ℝ) / ε) ≤ (C.queries : ℝ) := by
  have h1 := uniformity_testing_cube_root_lower_bound hn hG hε1 init C acc htest
  have h2 := uniformity_testing_quarter_lower_bound hn hε0 hε1 init C acc htest
  have h2' : (1 / 85 : ℝ) * ((n : ℝ) ^ (1 / 4 : ℝ) / ε) ≤ (C.queries : ℝ) := by
    rw [← mul_div_assoc]; exact h2
  have hnn1 : 0 ≤ (n : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg n) _
  have hnn2 : 0 ≤ (n : ℝ) ^ (1 / 4 : ℝ) / ε :=
    div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _) hε0.le
  linarith

/-! ### Helper Lemmas: Ket Orthonormality, Mean–`ℓ₁` Bound, Reindexing, and Joint-PMF Bridge -/

private theorem ket_inner_ket_eq {α : Type*} [Fintype α] [DecidableEq α] (a b : α) :
    inner ℂ (ket a) (ket b) = if a = b then (1 : ℂ) else 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  change ∑ x : α, (ket b).ofLp x * star ((ket a).ofLp x) = _
  rw [Finset.sum_eq_single a]
  · by_cases hab : a = b
    · subst hab; simp [ket_apply]
    · simp [ket_apply, hab]
  · intro x _ hxa; simp [ket_apply, hxa]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Mean difference on `{0, …, n}` is bounded by `(n / 2)` times `ℓ₁` distance. -/
private theorem abs_distMean_sub_le_half_mul_l1Dist {n : ℕ} (D₁ D₂ : PMF (Fin (n + 1))) :
    |distMean D₁ - distMean D₂| ≤ ((n : ℝ) / 2) * l1Dist D₁ D₂ := by
  have hzero : ∑ j : Fin (n + 1), ((n : ℝ) / 2) * ((D₁ j).toReal - (D₂ j).toReal) = 0 := by
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Cslib.Probability.PMF.sum_toReal D₁,
      Cslib.Probability.PMF.sum_toReal D₂, sub_self, mul_zero]
  have heq : distMean D₁ - distMean D₂ =
      ∑ j : Fin (n + 1), ((j.1 : ℝ) - (n : ℝ) / 2) * ((D₁ j).toReal - (D₂ j).toReal) := by
    rw [distMean_eq, distMean_eq, ← Finset.sum_sub_distrib]
    calc ∑ j : Fin (n + 1), ((j.1 : ℝ) * (D₁ j).toReal - (j.1 : ℝ) * (D₂ j).toReal)
        = (∑ j : Fin (n + 1), ((j.1 : ℝ) - (n : ℝ) / 2) * ((D₁ j).toReal - (D₂ j).toReal)) +
            ∑ j : Fin (n + 1), ((n : ℝ) / 2) * ((D₁ j).toReal - (D₂ j).toReal) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
      _ = _ := by rw [hzero, add_zero]
  rw [heq, l1Dist_eq, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [abs_mul]
  have hj : |(j.1 : ℝ) - (n : ℝ) / 2| ≤ (n : ℝ) / 2 := by
    have hle : (j.1 : ℝ) ≤ n := Nat.cast_le.mpr (Nat.lt_succ_iff.mp j.2)
    have hnn : (0 : ℝ) ≤ j.1 := Nat.cast_nonneg _
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  exact mul_le_mul_of_nonneg_right hj (abs_nonneg _)

/-- Pairwise lower bound on `l1Dist` when a pair `(D_a, D_b)` has means separated by
`(γ + 2 δ) * n` compared to any interval `[a, b]` of length at most `γ * n`. -/
private theorem four_mul_le_l1Dist_pair {n : ℕ} (hn : 1 ≤ n) {γ δ a b : ℝ}
    {Da Db Da' Db' : PMF (Fin (n + 1))}
    (hlen : b - a ≤ γ * (n : ℝ))
    (hDa : distMean Da = ((1 - γ) / 2 - δ) * (n : ℝ))
    (hDb : distMean Db = ((1 + γ) / 2 + δ) * (n : ℝ))
    (ha' : a ≤ distMean Da') (hb' : distMean Db' ≤ b) :
    4 * δ ≤ l1Dist Da Da' + l1Dist Db Db' := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have h1 : a - distMean Da ≤ ((n : ℝ) / 2) * l1Dist Da Da' := by
    have h := (abs_le.mp (abs_distMean_sub_le_half_mul_l1Dist Da Da')).1
    linarith
  have h2 : distMean Db - b ≤ ((n : ℝ) / 2) * l1Dist Db Db' := by
    have h := (abs_le.mp (abs_distMean_sub_le_half_mul_l1Dist Db Db')).2
    linarith
  have hsum : 2 * δ * (n : ℝ) ≤ ((n : ℝ) / 2) * (l1Dist Da Da' + l1Dist Db Db') := by
    have hsep : distMean Db - distMean Da = (γ + 2 * δ) * (n : ℝ) := by rw [hDa, hDb]; ring
    linarith
  nlinarith

private theorem reindexUnitary_symm_apply {α β : Type*} [Fintype α] [Fintype β]
    (f : α ≃ β) (v : EuclideanSpace ℂ β) :
    reindexUnitary f (reindexUnitary f.symm v) = v := by
  ext x; simp [reindexUnitary_apply]

/-- Reindex a `QuantumOracleCircuit` along an equivalence `e : S₁ ≃ S₂` of the oracle register. -/
private theorem exists_reindex_circuit {S₁ S₂ W : Type*} [Fintype S₁] [Fintype S₂] [Fintype W]
    (e : S₁ ≃ S₂) (C : QuantumOracleCircuit S₁ W)
    (acc : Finset (S₁ × OracleMode × W)) :
    ∃ (C' : QuantumOracleCircuit S₂ W) (acc' : Finset (S₂ × OracleMode × W)),
      C'.queries = C.queries ∧
      ∀ U₂ : EuclideanSpace ℂ S₂ ≃ₗᵢ[ℂ] EuclideanSpace ℂ S₂,
        C'.acceptProb acc' U₂ =
          C.acceptProb acc (((reindexUnitary e).trans U₂).trans (reindexUnitary e.symm)) := by
  classical
  let E : (S₁ × OracleMode × W) ≃ (S₂ × OracleMode × W) := Equiv.prodCongr e (Equiv.refl _)
  let C' : QuantumOracleCircuit S₂ W :=
    { queries := C.queries
      init := reindexUnitary E C.init
      init_norm := by rw [LinearIsometryEquiv.norm_map, C.init_norm]
      step := fun k ↦ ((reindexUnitary E.symm).trans (C.step k)).trans (reindexUnitary E)
      final := ((reindexUnitary E.symm).trans C.final).trans (reindexUnitary E) }
  let acc' : Finset (S₂ × OracleMode × W) := acc.image E
  refine ⟨C', acc', rfl, fun U₂ ↦ ?_⟩
  let U₁ : EuclideanSpace ℂ S₁ ≃ₗᵢ[ℂ] EuclideanSpace ℂ S₁ :=
    ((reindexUnitary e).trans U₂).trans (reindexUnitary e.symm)
  have hE_prod : ∀ (φ : EuclideanSpace ℂ S₁) (χ : EuclideanSpace ℂ (OracleMode × W)),
      reindexUnitary E (prodState φ χ) = prodState (reindexUnitary e φ) χ := fun φ χ ↦ by
    ext ⟨s₂, m, w⟩
    simp [reindexUnitary_apply, prodState_apply, E]
  have horacle : ∀ ψ : EuclideanSpace ℂ (S₁ × OracleMode × W),
      oracleCall U₂ (reindexUnitary E ψ) = reindexUnitary E (oracleCall U₁ ψ) := by
    intro ψ
    rw [← sum_smul_ket ψ]
    simp only [map_sum, map_smul]
    refine Finset.sum_congr rfl fun ⟨s, m, w⟩ _ ↦ ?_
    congr 1
    rw [show ket (s, m, w) = prodState (ket s) (ket (m, w)) from (prodState_ket _ _).symm,
      hE_prod, oracleCall_prodState_ket, oracleCall_prodState_ket, hE_prod]
    congr 1
    cases m
    · rfl
    · simp only [U₁, LinearIsometryEquiv.trans_apply]
      rw [reindexUnitary_symm_apply]
    · have hU₁_symm : U₁.symm =
          ((reindexUnitary e).trans U₂.symm).trans (reindexUnitary e.symm) := by
        ext v x
        have h1 : U₁ (reindexUnitary e.symm (U₂.symm (reindexUnitary e v))) = v := by
          simp only [U₁, LinearIsometryEquiv.trans_apply]
          rw [reindexUnitary_symm_apply, LinearIsometryEquiv.apply_symm_apply]
          ext y; simp [reindexUnitary_apply]
        have h2 := U₁.symm_apply_eq.mpr h1.symm
        exact congrArg (fun z : EuclideanSpace ℂ S₁ ↦ z.ofLp x) h2
      rw [hU₁_symm]
      simp only [LinearIsometryEquiv.trans_apply]
      rw [reindexUnitary_symm_apply]
  have hpref : ∀ (t : ℕ) (ht : t ≤ C.queries),
      C'.runPrefix U₂ t ht = reindexUnitary E (C.runPrefix U₁ t ht) := by
    intro t
    induction t with
    | zero =>
      intro _
      rw [QuantumOracleCircuit.runPrefix_zero, QuantumOracleCircuit.runPrefix_zero]
    | succ t ih =>
      intro ht
      rw [QuantumOracleCircuit.runPrefix_succ, QuantumOracleCircuit.runPrefix_succ,
        ih (Nat.le_of_succ_le ht)]
      change oracleCall U₂ (reindexUnitary E (C.step ⟨t, ht⟩
        (reindexUnitary E.symm (reindexUnitary E (C.runPrefix U₁ t (Nat.le_of_succ_le ht)))))) = _
      have hcancel : reindexUnitary E.symm (reindexUnitary E
          (C.runPrefix U₁ t (Nat.le_of_succ_le ht))) =
          C.runPrefix U₁ t (Nat.le_of_succ_le ht) := by
        ext x; simp [reindexUnitary_apply]
      rw [hcancel, horacle]
  have hrun : C'.run U₂ = reindexUnitary E (C.run U₁) := by
    rw [QuantumOracleCircuit.run_eq, QuantumOracleCircuit.run_eq, hpref C.queries le_rfl]
    change reindexUnitary E (C.final (reindexUnitary E.symm (reindexUnitary E _))) = _
    have hcancel : reindexUnitary E.symm (reindexUnitary E (C.runPrefix U₁ C.queries le_rfl)) =
        C.runPrefix U₁ C.queries le_rfl := by
      ext x; simp [reindexUnitary_apply]
    rw [hcancel]
  rw [QuantumOracleCircuit.acceptProb_eq_sum, QuantumOracleCircuit.acceptProb_eq_sum, hrun,
    Finset.sum_image (fun _ _ _ _ h ↦ E.injective h)]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp only [reindexUnitary_apply, Equiv.symm_apply_apply]
  rfl

private theorem zero_ne_last {n : ℕ} (hn : 1 ≤ n) : (0 : Fin (n + 1)) ≠ Fin.last n := by
  intro h; have := congrArg Fin.val h; simp at this; omega

/-- Joint distribution `(1 / m) * D_i(j)` on `Fin m × Fin (n + 1)` associated with a collection
`𝒟 : Fin m → PMF (Fin (n + 1))`. -/
private noncomputable def jointPMF {m n : ℕ} [NeZero m]
    (𝒟 : Fin m → PMF (Fin (n + 1))) : PMF (Fin m × Fin (n + 1)) :=
  pmfOfWeights (fun p ↦ (1 / (m : ℝ)) * (𝒟 p.1 p.2).toReal)
    (fun p ↦ mul_nonneg (by positivity) ENNReal.toReal_nonneg)
    (by
      rw [Fintype.sum_prod_type]
      have hinner : ∀ i : Fin m, ∑ j : Fin (n + 1), (1 / (m : ℝ)) * (𝒟 i j).toReal =
          1 / (m : ℝ) := fun i ↦ by
        rw [← Finset.mul_sum, Cslib.Probability.PMF.sum_toReal, mul_one]
      simp_rw [hinner]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hm : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
      field_simp [hm])

private theorem jointPMF_toReal {m n : ℕ} [NeZero m]
    (𝒟 : Fin m → PMF (Fin (n + 1))) (i : Fin m) (j : Fin (n + 1)) :
    (jointPMF 𝒟 (i, j)).toReal = (1 / (m : ℝ)) * (𝒟 i j).toReal :=
  pmfOfWeights_toReal _ _ (i, j)

/-- Conjugating a `householderPurifiedOracle` for `jointPMF 𝒟` along `(Fin m × Fin (n + 1)) × G ≃
Fin m × Fin (n + 1) × G` yields a valid `IsQuantumSamplingAccess 𝒟 i₀ g₀` oracle whenever
`embG : Fin (n + 1) ↪ G` satisfies `embG 0 = g₀`. -/
private theorem isQuantumSamplingAccess_householder {m n : ℕ} [NeZero m]
    {G : Type*} [Fintype G] [DecidableEq G] (embG : Fin (n + 1) ↪ G)
    (i₀ : Fin m) (g₀ : G) (hemb0 : embG 0 = g₀)
    (𝒟 : Fin m → PMF (Fin (n + 1))) (K : ℕ)
    (θ : Fin m × Fin (n + 1) → Fin (K + 1)) :
    let eAssoc : (Fin m × Fin (n + 1) × G) ≃ ((Fin m × Fin (n + 1)) × G) :=
      (Equiv.prodAssoc (Fin m) (Fin (n + 1)) G).symm
    let U := householderPurifiedOracle (i₀, (0 : Fin (n + 1))) (fun p ↦ embG p.2)
      (jointPMF 𝒟) K θ
    IsQuantumSamplingAccess 𝒟 i₀ g₀
      (((reindexUnitary eAssoc).trans U).trans (reindexUnitary eAssoc.symm)) := by
  intro eAssoc U
  let phase : Fin m × Fin (n + 1) → ℂ := fun ω ↦
    if ω = (i₀, (0 : Fin (n + 1))) then (-1 : ℂ)
    else Complex.exp (((2 * Real.pi * ((θ ω).1 : ℝ) / ((K + 1 : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I)
  have hphase_norm : ∀ ω, ‖phase ω‖ = 1 := fun ω ↦ by
    dsimp [phase]; split_ifs
    · simp
    · exact Complex.norm_exp_ofReal_mul_I _
  refine isQuantumSamplingAccess_iff.mpr ⟨fun i j ↦ phase (i, j) • ket (embG j), fun i j ↦ ?_,
    fun i j l hjl ↦ ?_, ?_⟩
  · rw [norm_smul, hphase_norm, norm_ket, mul_one]
  · rw [inner_smul_left, inner_smul_right, ket_inner_ket_eq]
    simp only [eq_false (embG.injective.ne hjl), ite_false, mul_zero]
  · have hket : reindexUnitary eAssoc (ket (i₀, (0 : Fin (n + 1)), g₀)) =
        ket ((i₀, (0 : Fin (n + 1))), embG 0) := by
      rw [reindexUnitary_ket, hemb0]; rfl
    change reindexUnitary eAssoc.symm (U (reindexUnitary eAssoc (ket (i₀, (0 : Fin (n + 1)), g₀))))
      = _
    rw [hket, householderPurifiedOracle_apply_init]
    rw [map_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, smul_smul, jointPMF_toReal, Real.sqrt_mul (by positivity),
      Real.sqrt_div zero_le_one, Real.sqrt_one, Complex.ofReal_mul]
    congr 1
    ext ⟨i', j', g'⟩
    simp only [reindexUnitary_apply, prodState_apply, ket_apply, eAssoc, Equiv.symm_symm,
      Prod.mk.injEq, PiLp.smul_apply, smul_eq_mul, phase]
    by_cases h1 : i' = i <;> by_cases h2 : j' = j <;> simp [h1, h2]

/-! ### Factored Helpers for the Quarter-Power Sampling Lower Bound -/

/-- Universal planar-rotation Hellinger base bound `(1 / 6) * (1 - γ) / ε ≤ C.queries`, valid for
every `m ≥ 2` and `n ≥ 1`. -/
private theorem sampling_quarter_base_bound {m n : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n)
    {G W : Type*} [Fintype G] [DecidableEq G] [Fintype W]
    (embG : Fin (n + 1) ↪ G) (i₀ : Fin m) (g₀ : G)
    {γ ε : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (hε0 : 0 < ε) (hε1 : ε ≤ (1 - γ) / 5)
    (C : QuantumOracleCircuit (Fin m × Fin (n + 1) × G) W)
    (acc : Finset ((Fin m × Fin (n + 1) × G) × OracleMode × W))
    (htest : IsQuantumSamplingTester γ ε i₀ g₀ C acc) :
    (1 / 6 : ℝ) * (1 - γ) / ε ≤ (C.queries : ℝ) := by
  classical
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have h0_ne_last : (0 : Fin (n + 1)) ≠ Fin.last n := zero_ne_last hn
  let pL : ℝ := (1 - γ) / 2; let pR : ℝ := (1 + γ) / 2
  let mk2P (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) :=
    convexCombPMF (PMF.pure (0 : Fin (n + 1))) (PMF.pure (Fin.last n)) t h0 h1
  let DL_y := mk2P pL (by dsimp [pL]; linarith) (by dsimp [pL]; linarith)
  let DR_y := mk2P pR (by dsimp [pR]; linarith) (by dsimp [pR]; linarith)
  let DL_n := mk2P (pL - ε) (by dsimp [pL]; linarith) (by dsimp [pL]; linarith)
  let DR_n := mk2P (pR + ε) (by dsimp [pR]; linarith) (by dsimp [pR]; linarith)
  let 𝒟_y : Fin m → PMF (Fin (n + 1)) := fun i ↦ if i.1 < m / 2 then DL_y else DR_y
  let 𝒟_n : Fin m → PMF (Fin (n + 1)) := fun i ↦ if i.1 < m / 2 then DL_n else DR_n
  have hsim_y : HasSimilarMeans γ 𝒟_y := by
    refine hasSimilarMeans_iff.mpr ⟨pL * (n : ℝ), pR * (n : ℝ),
      by dsimp [pL, pR]; nlinarith, by dsimp [pL, pR]; linarith, fun i ↦ ?_⟩
    dsimp only [𝒟_y]; split_ifs <;>
      simp only [DL_y, DR_y, mk2P, distMean_convexCombPMF, distMean_pure, Fin.val_zero,
        Fin.val_last, Nat.cast_zero, mul_zero, zero_add, Set.mem_Icc]
    · exact ⟨le_rfl, by dsimp [pL, pR]; nlinarith⟩
    · exact ⟨by dsimp [pL, pR]; nlinarith, le_rfl⟩
  have hfar_n : IsFarFromSimilarMeans γ ε 𝒟_n := by
    refine isFarFromSimilarMeans_iff.mpr fun 𝒟' hsim' ↦ ?_
    rcases hasSimilarMeans_iff.mp hsim' with ⟨a, b, _, hlen, hmem⟩
    set k : ℕ := m / 2
    have h3k : m ≤ 3 * k := by omega
    let aIdx (r : Fin k) : Fin m := ⟨r.1, by omega⟩
    let bIdx (r : Fin k) : Fin m := ⟨k + r.1, by omega⟩
    let pairEmb : Fin k × Bool ↪ Fin m :=
      { toFun := fun ⟨r, c⟩ ↦ if c then bIdx r else aIdx r
        inj' := fun ⟨r₁, c₁⟩ ⟨r₂, c₂⟩ hEq ↦ by
          have hv := congrArg Fin.val hEq
          cases c₁ <;> cases c₂ <;> simp [aIdx, bIdx] at hv ⊢ <;> omega }
    have hsum_ge : ∑ r : Fin k,
          (l1Dist (𝒟_n (aIdx r)) (𝒟' (aIdx r)) + l1Dist (𝒟_n (bIdx r)) (𝒟' (bIdx r))) ≤
        ∑ i : Fin m, l1Dist (𝒟_n i) (𝒟' i) := by
      calc ∑ r : Fin k,
            (l1Dist (𝒟_n (aIdx r)) (𝒟' (aIdx r)) + l1Dist (𝒟_n (bIdx r)) (𝒟' (bIdx r)))
          = ∑ p : Fin k × Bool, l1Dist (𝒟_n (pairEmb p)) (𝒟' (pairEmb p)) := by
            rw [Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun r _ ↦ by
              rw [Fintype.sum_bool, add_comm]; rfl
        _ = ∑ i ∈ Finset.univ.image pairEmb, l1Dist (𝒟_n i) (𝒟' i) := by
            rw [Finset.sum_image (fun _ _ _ _ h ↦ pairEmb.injective h)]
        _ ≤ ∑ i : Fin m, l1Dist (𝒟_n i) (𝒟' i) :=
            Finset.sum_le_univ_sum_of_nonneg fun _ ↦ l1Dist_nonneg _ _
    have hpair_ge : ∀ r : Fin k,
        4 * ε ≤ l1Dist (𝒟_n (aIdx r)) (𝒟' (aIdx r)) + l1Dist (𝒟_n (bIdx r)) (𝒟' (bIdx r)) := by
      intro r
      have hDa : distMean (𝒟_n (aIdx r)) = ((1 - γ) / 2 - ε) * (n : ℝ) := by
        have hlt : (aIdx r).1 < m / 2 := r.2
        simp [𝒟_n, hlt, DL_n, mk2P, distMean_convexCombPMF, distMean_pure, pL]
      have hDb : distMean (𝒟_n (bIdx r)) = ((1 + γ) / 2 + ε) * (n : ℝ) := by
        have hge : ¬ ((bIdx r).1 < m / 2) := by dsimp [bIdx, k]; omega
        simp [𝒟_n, hge, DR_n, mk2P, distMean_convexCombPMF, distMean_pure, pR]
      exact four_mul_le_l1Dist_pair hn hlen hDa hDb (hmem (aIdx r)).1 (hmem (bIdx r)).2
    have htot : (k : ℝ) * (4 * ε) ≤ ∑ i : Fin m, l1Dist (𝒟_n i) (𝒟' i) := by
      calc (k : ℝ) * (4 * ε) = ∑ _r : Fin k, (4 * ε) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ ∑ r : Fin k,
              (l1Dist (𝒟_n (aIdx r)) (𝒟' (aIdx r)) + l1Dist (𝒟_n (bIdx r)) (𝒟' (bIdx r))) :=
            Finset.sum_le_sum fun r _ ↦ hpair_ge r
        _ ≤ ∑ i : Fin m, l1Dist (𝒟_n i) (𝒟' i) := hsum_ge
    have hdiv := mul_le_mul_of_nonneg_left htot (show (0 : ℝ) ≤ 1 / (m : ℝ) by positivity)
    have h3kR : (m : ℝ) ≤ 3 * (k : ℝ) := by exact_mod_cast h3k
    have h43 : (4 / 3 : ℝ) * ε ≤ (1 / (m : ℝ)) * ((k : ℝ) * (4 * ε)) := by
      rw [show (1 / (m : ℝ)) * ((k : ℝ) * (4 * ε)) = (4 * (k : ℝ) * ε) / (m : ℝ) by ring,
        le_div_iff₀ hm_pos]
      nlinarith
    linarith
  let mkState (𝒟 : Fin m → PMF (Fin (n + 1))) :
      EuclideanSpace ℂ (Fin m × Fin (n + 1) × G) :=
    ∑ i : Fin m, ((1 / Real.sqrt (m : ℝ) : ℝ) : ℂ) •
      ∑ j : Fin (n + 1), ((Real.sqrt (𝒟 i j).toReal : ℝ) : ℂ) •
        prodState (ket i) (prodState (ket j) (ket (embG j)))
  have hmk_coord : ∀ (𝒟 : Fin m → PMF (Fin (n + 1))) (i : Fin m) (j : Fin (n + 1)) (g : G),
      (mkState 𝒟).ofLp (i, j, g) =
        if g = embG j then ((1 / Real.sqrt (m : ℝ) * Real.sqrt (𝒟 i j).toReal : ℝ) : ℂ)
        else 0 := fun 𝒟 i j g ↦ by
    simp only [mkState, ofLp_sum, ofLp_smul]
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single j]
      · by_cases hg : g = embG j <;> simp [prodState_apply, ket_apply, hg, Complex.ofReal_mul]
      · intro k _ hk; simp [prodState_apply, ket_apply, hk.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro i' _ hi'
      rw [Finset.sum_eq_zero, mul_zero]
      intro k _; simp [prodState_apply, ket_apply, hi'.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hmk_norm : ∀ 𝒟 : Fin m → PMF (Fin (n + 1)), ‖mkState 𝒟‖ = 1 := fun 𝒟 ↦ by
    have hsq : ‖mkState 𝒟‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
      calc ∑ i : Fin m, ∑ p : Fin (n + 1) × G, ‖(mkState 𝒟).ofLp (i, p)‖ ^ 2
          = ∑ i : Fin m, (1 / (m : ℝ)) * ∑ j : Fin (n + 1), (𝒟 i j).toReal := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Fintype.sum_prod_type, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Finset.sum_eq_single (embG j)]
            · simp [hmk_coord, mul_pow, Real.sq_sqrt hm_pos.le,
                Real.sq_sqrt ENNReal.toReal_nonneg]
            · intro g _ hg; simp [hmk_coord, hg]
            · intro h; exact absurd (Finset.mem_univ _) h
        _ = 1 := by
            simp_rw [Cslib.Probability.PMF.sum_toReal, mul_one]
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            field_simp [hm_pos.ne']
    nlinarith [norm_nonneg (mkState 𝒟)]
  obtain ⟨O_y, hO_y⟩ := exists_unitary_map_unit (ket (i₀, (0 : Fin (n + 1)), g₀)) (mkState 𝒟_y)
    (norm_ket _) (hmk_norm 𝒟_y)
  have hinner_real : (inner ℂ (O_y (ket (i₀, (0 : Fin (n + 1)), g₀))) (mkState 𝒟_n)).im = 0 ∧
      0 ≤ (inner ℂ (O_y (ket (i₀, (0 : Fin (n + 1)), g₀))) (mkState 𝒟_n)).re := by
    rw [hO_y, EuclideanSpace.inner_eq_star_dotProduct]
    have hsum : (∑ x : Fin m × Fin (n + 1) × G,
          (mkState 𝒟_n).ofLp x * star ((mkState 𝒟_y).ofLp x)) =
        ((∑ i : Fin m, ∑ j : Fin (n + 1),
          (1 / (m : ℝ)) * Real.sqrt ((𝒟_n i j).toReal) *
            Real.sqrt ((𝒟_y i j).toReal) : ℝ) : ℂ) := by
      rw [Fintype.sum_prod_type, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Fintype.sum_prod_type, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_eq_single (embG j)]
      · simp only [hmk_coord, ite_true, Complex.star_def, Complex.conj_ofReal,
          ← Complex.ofReal_mul]
        congr 1
        have hsq : (1 / Real.sqrt (m : ℝ)) * (1 / Real.sqrt (m : ℝ)) = 1 / (m : ℝ) := by
          rw [← sq, one_div, inv_pow, Real.sq_sqrt hm_pos.le, one_div]
        calc 1 / Real.sqrt (m : ℝ) * Real.sqrt (𝒟_n i j).toReal *
              (1 / Real.sqrt (m : ℝ) * Real.sqrt (𝒟_y i j).toReal)
            = (1 / Real.sqrt (m : ℝ) * (1 / Real.sqrt (m : ℝ))) *
                Real.sqrt (𝒟_n i j).toReal * Real.sqrt (𝒟_y i j).toReal := by ring
          _ = 1 / (m : ℝ) * Real.sqrt (𝒟_n i j).toReal * Real.sqrt (𝒟_y i j).toReal := by
              rw [hsq]
      · intro g _ hg; simp [hmk_coord, hg]
      · intro h; exact absurd (Finset.mem_univ _) h
    change (∑ x, (mkState 𝒟_n).ofLp x * star ((mkState 𝒟_y).ofLp x)).im = 0 ∧
      0 ≤ (∑ x, (mkState 𝒟_n).ofLp x * star ((mkState 𝒟_y).ofLp x)).re
    rw [hsum, Complex.ofReal_im, Complex.ofReal_re]
    exact ⟨rfl, Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity⟩
  obtain ⟨O_n, hO_n, hdiff_acc⟩ := exists_unitary_map_close C acc (i₀, (0 : Fin (n + 1)), g₀)
    O_y (hmk_norm 𝒟_n) hinner_real.1 hinner_real.2
  have hacc_mk : ∀ (𝒟 : Fin m → PMF (Fin (n + 1))) (O : _ ≃ₗᵢ[ℂ] _),
      O (ket (i₀, (0 : Fin (n + 1)), g₀)) = mkState 𝒟 → IsQuantumSamplingAccess 𝒟 i₀ g₀ O :=
    fun _ _ hO ↦ isQuantumSamplingAccess_iff.mpr ⟨fun _ j ↦ ket (embG j), fun _ j ↦ norm_ket _,
      fun _ _ _ hjl ↦ by
        rw [ket_inner_ket_eq]; simp only [eq_false (embG.injective.ne hjl), ite_false], hO⟩
  have hnorm_sq : ‖O_y (ket (i₀, (0 : Fin (n + 1)), g₀)) - mkState 𝒟_n‖ ^ 2 ≤
      4 * ε ^ 2 / (1 - γ) := by
    rw [hO_y, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    have hcoord_sub : ∀ (i : Fin m) (j : Fin (n + 1)),
        ∑ g : G, ‖(mkState 𝒟_y - mkState 𝒟_n).ofLp (i, j, g)‖ ^ 2 =
          (1 / (m : ℝ)) *
            (Real.sqrt (𝒟_y i j).toReal - Real.sqrt (𝒟_n i j).toReal) ^ 2 := fun i j ↦ by
      rw [Finset.sum_eq_single (embG j)]
      · simp only [PiLp.sub_apply, hmk_coord, ite_true, ← Complex.ofReal_sub,
          Complex.norm_real, Real.norm_eq_abs, sq_abs]
        rw [← mul_sub, mul_pow, one_div, inv_pow, Real.sq_sqrt hm_pos.le, one_div]
      · intro g _ hg; simp [PiLp.sub_apply, hmk_coord, hg]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hsq_bd : ∀ a b : ℝ, 0 ≤ b → (1 - γ) / 2 ≤ a → |b - a| = ε →
        (Real.sqrt a - Real.sqrt b) ^ 2 ≤ 2 * ε ^ 2 / (1 - γ) := fun a b hb ha hdiff ↦ by
      rw [show (Real.sqrt a - Real.sqrt b) ^ 2 = (Real.sqrt b - Real.sqrt a) ^ 2 by ring]
      refine (sq_sqrt_sub_le hb (by linarith)).trans ?_
      rw [← sq_abs (b - a), hdiff]
      exact (div_le_div_of_nonneg_left (sq_nonneg _) (by linarith) ha).trans_eq
        (by rw [div_div_eq_mul_div, mul_comm])
    have hrow : ∀ i : Fin m,
        ∑ p : Fin (n + 1) × G, ‖(mkState 𝒟_y - mkState 𝒟_n).ofLp (i, p)‖ ^ 2 ≤
          (1 / (m : ℝ)) * (4 * ε ^ 2 / (1 - γ)) := fun i ↦ by
      rw [Fintype.sum_prod_type]
      simp_rw [hcoord_sub, ← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have htwo : ∀ (t₁ t₂ : ℝ) (ht₁0 : 0 ≤ t₁) (ht₁1 : t₁ ≤ 1) (ht₂0 : 0 ≤ t₂) (ht₂1 : t₂ ≤ 1),
          (1 - γ) / 2 ≤ t₁ → (1 - γ) / 2 ≤ 1 - t₁ → |t₂ - t₁| = ε →
          ∑ j : Fin (n + 1), (Real.sqrt (mk2P t₁ ht₁0 ht₁1 j).toReal -
            Real.sqrt (mk2P t₂ ht₂0 ht₂1 j).toReal) ^ 2 ≤ 4 * ε ^ 2 / (1 - γ) := by
        intro t₁ t₂ ht₁0 ht₁1 ht₂0 ht₂1 hlo1 hlo2 hdiff
        have hterm : ∀ j : Fin (n + 1),
            (Real.sqrt (mk2P t₁ ht₁0 ht₁1 j).toReal - Real.sqrt (mk2P t₂ ht₂0 ht₂1 j).toReal) ^ 2 =
            (if j = 0 then (Real.sqrt (1 - t₁) - Real.sqrt (1 - t₂)) ^ 2 else 0) +
            (if j = Fin.last n then (Real.sqrt t₁ - Real.sqrt t₂) ^ 2 else 0) := fun j ↦ by
          by_cases h0 : j = 0 <;> by_cases hl : j = Fin.last n
          · exact absurd (h0.symm.trans hl) h0_ne_last
          · simp [h0, mk2P, convexCombPMF_toReal, PMF.pure_apply, h0_ne_last]
          · simp [hl, mk2P, convexCombPMF_toReal, PMF.pure_apply, h0_ne_last.symm]
          · simp [h0, hl, mk2P, convexCombPMF_toReal, PMF.pure_apply]
        simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        have h1 := hsq_bd (1 - t₁) (1 - t₂) (by linarith) hlo2
          (by rw [show 1 - t₂ - (1 - t₁) = -(t₂ - t₁) by ring, abs_neg, hdiff])
        have h2 := hsq_bd t₁ t₂ ht₂0 hlo1 hdiff
        linarith [show 2 * ε ^ 2 / (1 - γ) + 2 * ε ^ 2 / (1 - γ) = 4 * ε ^ 2 / (1 - γ) by ring]
      dsimp only [𝒟_y, 𝒟_n]; split_ifs
      · exact htwo pL (pL - ε) _ _ _ _ (by dsimp [pL]; linarith) (by dsimp [pL]; linarith)
          (by rw [show pL - ε - pL = -ε by ring, abs_neg, abs_of_pos hε0])
      · exact htwo pR (pR + ε) _ _ _ _ (by dsimp [pR]; linarith) (by dsimp [pR]; linarith)
          (by rw [show pR + ε - pR = ε by ring, abs_of_pos hε0])
    calc ∑ i : Fin m, ∑ p : Fin (n + 1) × G, ‖(mkState 𝒟_y - mkState 𝒟_n).ofLp (i, p)‖ ^ 2
        ≤ ∑ _i : Fin m, (1 / (m : ℝ)) * (4 * ε ^ 2 / (1 - γ)) :=
          Finset.sum_le_sum fun i _ ↦ hrow i
      _ = 4 * ε ^ 2 / (1 - γ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hm_pos.ne']
  have hnorm_le : ‖O_y (ket (i₀, (0 : Fin (n + 1)), g₀)) - mkState 𝒟_n‖ ≤ 2 * ε / (1 - γ) := by
    have h1 : 4 * ε ^ 2 / (1 - γ) ≤ (2 * ε / (1 - γ)) ^ 2 := by
      rw [div_pow, mul_pow, div_le_div_iff₀ (by linarith) (sq_pos_of_pos (by linarith))]
      have hmul := mul_le_mul_of_nonneg_left (show (1 - γ) ^ 2 ≤ 1 - γ by nlinarith)
        (show (0 : ℝ) ≤ 4 * ε ^ 2 by positivity)
      linarith
    nlinarith [hnorm_sq.trans h1, norm_nonneg (O_y (ket (i₀, (0 : Fin (n + 1)), g₀)) - mkState 𝒟_n),
      show (0 : ℝ) ≤ 2 * ε / (1 - γ) by exact div_nonneg (by linarith) (by linarith)]
  have h1 := (isQuantumSamplingTester_iff.mp htest).1 𝒟_y O_y (hacc_mk 𝒟_y O_y hO_y) hsim_y
  have h2 := (isQuantumSamplingTester_iff.mp htest).2 𝒟_n O_n (hacc_mk 𝒟_n O_n hO_n) hfar_n
  have hgap : (1 / 3 : ℝ) ≤ (C.queries : ℝ) * (2 * ε / (1 - γ)) := by
    have habs : (1 / 3 : ℝ) ≤ |C.acceptProb acc O_y - C.acceptProb acc O_n| :=
      le_trans (by linarith) (le_abs_self _)
    calc (1 / 3 : ℝ) ≤ (C.queries : ℝ) * ‖O_y (ket (i₀, (0 : Fin (n + 1)), g₀)) - mkState 𝒟_n‖ :=
          habs.trans hdiff_acc
      _ ≤ (C.queries : ℝ) * (2 * ε / (1 - γ)) :=
          mul_le_mul_of_nonneg_left hnorm_le (Nat.cast_nonneg _)
  rw [div_le_iff₀ hε0]
  have hmul := mul_le_mul_of_nonneg_right hgap (show (0 : ℝ) ≤ 1 - γ by linarith)
  have hsimp : (C.queries : ℝ) * (2 * ε / (1 - γ)) * (1 - γ) = 2 * (C.queries : ℝ) * ε := by
    field_simp [show 1 - γ ≠ 0 by linarith]
  rw [hsimp] at hmul
  linarith

/-- Embedding of `(m - 1) / 2` disjoint pairs into `Fin m \ {i₀}`. -/
private def panEmbPair {m : ℕ} (hm : 2 ≤ m) (i₀ : Fin m) : Fin ((m - 1) / 2) × Bool ↪ Fin m :=
  { toFun := fun ⟨k, c⟩ ↦
      ⟨(i₀.1 + 1 + (2 * k.1 + if c then 1 else 0)) % m, Nat.mod_lt _ (by omega)⟩
    inj' := fun ⟨k₁, c₁⟩ ⟨k₂, c₂⟩ h ↦ by
      have hval := congrArg Fin.val h
      dsimp only at hval
      set t₁ := 2 * k₁.1 + if c₁ then 1 else 0
      set t₂ := 2 * k₂.1 + if c₂ then 1 else 0
      have ht1 : t₁ < m - 1 := by dsimp [t₁]; split_ifs <;> omega
      have ht2 : t₂ < m - 1 := by dsimp [t₂]; split_ifs <;> omega
      have hteq : t₁ = t₂ := by
        have hmod := Nat.ModEq.add_left_cancel' (i₀.1 + 1) hval
        rw [Nat.ModEq, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hmod
        exact hmod
      have hk : k₁ = k₂ := Fin.ext (by dsimp [t₁, t₂] at hteq; split_ifs at hteq <;> omega)
      have hc : c₁ = c₂ := by
        subst hk; dsimp [t₁, t₂] at hteq; cases c₁ <;> cases c₂ <;> simp_all
      exact Prod.ext hk hc }

private abbrev panEmbA {m : ℕ} (hm : 2 ≤ m) (i₀ : Fin m) (k : Fin ((m - 1) / 2)) : Fin m :=
  panEmbPair hm i₀ (k, false)

private abbrev panEmbB {m : ℕ} (hm : 2 ≤ m) (i₀ : Fin m) (k : Fin ((m - 1) / 2)) : Fin m :=
  panEmbPair hm i₀ (k, true)

private theorem panEmbPair_ne_i₀ {m : ℕ} (hm : 2 ≤ m) (i₀ : Fin m)
    (y : Fin ((m - 1) / 2) × Bool) : panEmbPair hm i₀ y ≠ i₀ := by
  rcases y with ⟨k, c⟩
  intro h
  have hval := congrArg Fin.val h
  dsimp only [panEmbPair, Function.Embedding.coeFn_mk] at hval
  set t := 2 * k.1 + if c then 1 else 0
  have ht : 1 + t < m := by dsimp [t]; split_ifs <;> omega
  have hmod : (i₀.1 + (1 + t)) % m = (i₀.1 + 0) % m := by
    rw [Nat.add_zero, Nat.mod_eq_of_lt i₀.2, ← Nat.add_assoc]; exact hval
  have h0 := Nat.ModEq.add_left_cancel' i₀.1 hmod
  rw [Nat.ModEq, Nat.mod_eq_of_lt ht, Nat.zero_mod] at h0
  omega

private theorem panEmbA_inj {m : ℕ} (hm : 2 ≤ m) (i₀ : Fin m) :
    Function.Injective (panEmbA hm i₀) := fun _ _ h ↦
  (Prod.mk.inj ((panEmbPair hm i₀).injective h)).1

private theorem panEmbB_inj {m : ℕ} (hm : 2 ≤ m) (i₀ : Fin m) :
    Function.Injective (panEmbB hm i₀) := fun _ _ h ↦
  (Prod.mk.inj ((panEmbPair hm i₀).injective h)).1

private theorem panEmbA_ne_B {m : ℕ} (hm : 2 ≤ m) (i₀ : Fin m)
    (k₁ k₂ : Fin ((m - 1) / 2)) : panEmbA hm i₀ k₁ ≠ panEmbB hm i₀ k₂ := fun h ↦
  Bool.false_ne_true (Prod.mk.inj ((panEmbPair hm i₀).injective h)).2

/-- Paired-means collection `𝒟_{δ,σ}` indexed by `σ : Fin ((m - 1) / 2) → Bool` (at `δ = 0` this
is the YES collection `𝒟_yes`). -/
private noncomputable def panD {m n : ℕ} (hm : 2 ≤ m) (i₀ : Fin m)
    {γ δ : ℝ} (hγ0 : 0 < γ) (hδ0 : 0 ≤ δ) (hδ1 : δ < (1 - γ) / 2)
    (σ : Fin ((m - 1) / 2) → Bool) : Fin m → PMF (Fin (n + 1)) := by
  classical
  exact fun i ↦
    if hA : ∃ k, panEmbA hm i₀ k = i then
      let s := if σ (Classical.choose hA) then -δ else δ
      convexCombPMF (PMF.pure 0) (PMF.pure (Fin.last n)) ((1 - γ) / 2 + s)
        (by dsimp [s]; split_ifs <;> linarith) (by dsimp [s]; split_ifs <;> linarith)
    else if hB : ∃ k, panEmbB hm i₀ k = i then
      let s := if σ (Classical.choose hB) then δ else -δ
      convexCombPMF (PMF.pure 0) (PMF.pure (Fin.last n)) ((1 + γ) / 2 + s)
        (by dsimp [s]; split_ifs <;> linarith) (by dsimp [s]; split_ifs <;> linarith)
    else
      convexCombPMF (PMF.pure 0) (PMF.pure (Fin.last n)) (1 / 2) (by norm_num) (by norm_num)

private theorem panD_zero_hasSimilarMeans {m n : ℕ} (hm : 2 ≤ m) (i₀ : Fin m)
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (σ : Fin ((m - 1) / 2) → Bool) :
    HasSimilarMeans γ (panD (n := n) hm i₀ hγ0 (δ := 0) le_rfl (by linarith) σ) := by
  classical
  have hn_nn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  refine hasSimilarMeans_iff.mpr ⟨((1 - γ) / 2) * (n : ℝ), ((1 + γ) / 2) * (n : ℝ),
    by nlinarith, by linarith, fun i ↦ ?_⟩
  dsimp only [panD]
  by_cases hA : ∃ k, panEmbA hm i₀ k = i
  · rw [dite_eq_left_of_eq_true (eq_true hA)]
    simp only [distMean_convexCombPMF, distMean_pure, Fin.val_zero, Fin.val_last, Nat.cast_zero,
      mul_zero, zero_add, neg_zero, ite_self, add_zero, Set.mem_Icc]
    exact ⟨le_rfl, by nlinarith⟩
  · rw [dite_eq_right_of_eq_false (eq_false hA)]
    by_cases hB : ∃ k, panEmbB hm i₀ k = i
    · rw [dite_eq_left_of_eq_true (eq_true hB)]
      simp only [distMean_convexCombPMF, distMean_pure, Fin.val_zero, Fin.val_last, Nat.cast_zero,
        mul_zero, zero_add, neg_zero, ite_self, add_zero, Set.mem_Icc]
      exact ⟨by nlinarith, le_rfl⟩
    · rw [dite_eq_right_of_eq_false (eq_false hB)]
      simp only [distMean_convexCombPMF, distMean_pure, Fin.val_zero, Fin.val_last, Nat.cast_zero,
        mul_zero, zero_add, Set.mem_Icc]
      exact ⟨by nlinarith, by nlinarith⟩

private theorem panD_isFar {m n : ℕ} (hm : 193 ≤ m) (hn : 1 ≤ n) (i₀ : Fin m)
    {γ ε : ℝ} (hγ0 : 0 < γ) (hε0 : 0 < ε) (hε1 : ε ≤ (1 - γ) / 5)
    (σ : Fin ((m - 1) / 2) → Bool)
    (hcnt : (((m - 1) / 2 : ℕ) : ℝ) / 4 ≤
      ((Finset.univ.filter fun k : Fin ((m - 1) / 2) ↦ σ k = true).card : ℝ)) :
    IsFarFromSimilarMeans γ ε
      (panD (n := n) (by omega) i₀ hγ0 (δ := (9 / 4 : ℝ) * ε)
        (by positivity) (by linarith) σ) := by
  classical
  have hm2 : 2 ≤ m := by omega
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  let δ : ℝ := (9 / 4 : ℝ) * ε
  let 𝒟 := panD (n := n) hm2 i₀ hγ0 (δ := δ) (by dsimp [δ]; positivity)
    (by dsimp [δ]; linarith) σ
  refine isFarFromSimilarMeans_iff.mpr fun 𝒟' hsim' ↦ ?_
  rcases hasSimilarMeans_iff.mp hsim' with ⟨a, b, _, hlen, hmem⟩
  let T : Finset (Fin ((m - 1) / 2)) := Finset.univ.filter fun k ↦ σ k = true
  have hsum_ge : ∑ k ∈ T,
        (l1Dist (𝒟 (panEmbA hm2 i₀ k)) (𝒟' (panEmbA hm2 i₀ k)) +
          l1Dist (𝒟 (panEmbB hm2 i₀ k)) (𝒟' (panEmbB hm2 i₀ k))) ≤
      ∑ i : Fin m, l1Dist (𝒟 i) (𝒟' i) := by
    have hdisj : Disjoint (T.image (panEmbA hm2 i₀)) (T.image (panEmbB hm2 i₀)) := by
      rw [Finset.disjoint_left]
      intro i hiA hiB
      rcases Finset.mem_image.mp hiA with ⟨k₁, _, rfl⟩
      rcases Finset.mem_image.mp hiB with ⟨k₂, _, hk₂⟩
      exact panEmbA_ne_B hm2 i₀ k₁ k₂ hk₂.symm
    calc ∑ k ∈ T,
          (l1Dist (𝒟 (panEmbA hm2 i₀ k)) (𝒟' (panEmbA hm2 i₀ k)) +
            l1Dist (𝒟 (panEmbB hm2 i₀ k)) (𝒟' (panEmbB hm2 i₀ k)))
        = (∑ i ∈ T.image (panEmbA hm2 i₀), l1Dist (𝒟 i) (𝒟' i)) +
            (∑ i ∈ T.image (panEmbB hm2 i₀), l1Dist (𝒟 i) (𝒟' i)) := by
          rw [Finset.sum_add_distrib, Finset.sum_image (fun _ _ _ _ h ↦ panEmbA_inj hm2 i₀ h),
            Finset.sum_image (fun _ _ _ _ h ↦ panEmbB_inj hm2 i₀ h)]
      _ = ∑ i ∈ T.image (panEmbA hm2 i₀) ∪ T.image (panEmbB hm2 i₀), l1Dist (𝒟 i) (𝒟' i) :=
          (Finset.sum_union hdisj).symm
      _ ≤ ∑ i : Fin m, l1Dist (𝒟 i) (𝒟' i) :=
          Finset.sum_le_univ_sum_of_nonneg fun _ ↦ l1Dist_nonneg _ _
  have hpair : ∀ k ∈ T,
      4 * δ ≤ l1Dist (𝒟 (panEmbA hm2 i₀ k)) (𝒟' (panEmbA hm2 i₀ k)) +
        l1Dist (𝒟 (panEmbB hm2 i₀ k)) (𝒟' (panEmbB hm2 i₀ k)) := fun k hk ↦ by
    have hσk : σ k = true := (Finset.mem_filter.mp hk).2
    have hexA : ∃ k', panEmbA hm2 i₀ k' = panEmbA hm2 i₀ k := ⟨k, rfl⟩
    have hchA : Classical.choose hexA = k := panEmbA_inj hm2 i₀ (Classical.choose_spec hexA)
    have hnotA : ¬ ∃ k', panEmbA hm2 i₀ k' = panEmbB hm2 i₀ k :=
      fun ⟨k', hk'⟩ ↦ panEmbA_ne_B hm2 i₀ k' k hk'
    have hexB : ∃ k', panEmbB hm2 i₀ k' = panEmbB hm2 i₀ k := ⟨k, rfl⟩
    have hchB : Classical.choose hexB = k := panEmbB_inj hm2 i₀ (Classical.choose_spec hexB)
    have hDa : distMean (𝒟 (panEmbA hm2 i₀ k)) = ((1 - γ) / 2 - δ) * (n : ℝ) := by
      dsimp only [𝒟, panD]
      rw [dite_eq_left_of_eq_true (eq_true hexA)]
      simp only [hchA, hσk, ite_true, distMean_convexCombPMF, distMean_pure, Fin.val_zero,
        Fin.val_last, Nat.cast_zero, mul_zero, zero_add]
      ring
    have hDb : distMean (𝒟 (panEmbB hm2 i₀ k)) = ((1 + γ) / 2 + δ) * (n : ℝ) := by
      dsimp only [𝒟, panD]
      rw [dite_eq_right_of_eq_false (eq_false hnotA), dite_eq_left_of_eq_true (eq_true hexB)]
      simp only [hchB, hσk, ite_true, distMean_convexCombPMF, distMean_pure, Fin.val_zero,
        Fin.val_last, Nat.cast_zero, mul_zero, zero_add]
    exact four_mul_le_l1Dist_pair hn hlen hDa hDb (hmem (panEmbA hm2 i₀ k)).1
      (hmem (panEmbB hm2 i₀ k)).2
  have htot : (T.card : ℝ) * (4 * δ) ≤ ∑ i : Fin m, l1Dist (𝒟 i) (𝒟' i) := by
    calc (T.card : ℝ) * (4 * δ) = ∑ _k ∈ T, (4 * δ) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ k ∈ T,
            (l1Dist (𝒟 (panEmbA hm2 i₀ k)) (𝒟' (panEmbA hm2 i₀ k)) +
              l1Dist (𝒟 (panEmbB hm2 i₀ k)) (𝒟' (panEmbB hm2 i₀ k))) :=
          Finset.sum_le_sum hpair
      _ ≤ ∑ i : Fin m, l1Dist (𝒟 i) (𝒟' i) := hsum_ge
  have h94 : (4 : ℝ) * (m : ℝ) < 9 * (((m - 1) / 2 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 4 * m < 9 * ((m - 1) / 2))
  have hlow : (m : ℝ) * ε < (T.card : ℝ) * (4 * δ) := by
    have h1 : (((m - 1) / 2 : ℕ) : ℝ) * δ ≤ (T.card : ℝ) * (4 * δ) := by dsimp [δ]; nlinarith
    have h2 : (m : ℝ) * ε < (((m - 1) / 2 : ℕ) : ℝ) * δ := by dsimp [δ]; nlinarith
    linarith
  have hdiv := mul_lt_mul_of_pos_left (hlow.trans_le htot) (show (0 : ℝ) < 1 / (m : ℝ) by
    positivity)
  have hcancel : (1 / (m : ℝ)) * ((m : ℝ) * ε) = ε := by field_simp [hm_pos.ne']
  linarith

/-- Unbalanced-fraction bound: for `96 ≤ m'`, at most `1 / 12` of all `σ : Fin m' → Bool` have
fewer than `m' / 4` `true` coordinates. -/
private theorem panBad_card_le {m' : ℕ} (hm' : 96 ≤ m') :
    let Good : Finset (Fin m' → Bool) :=
      Finset.univ.filter fun σ ↦ (m' : ℝ) / 4 ≤ ((Finset.univ.filter fun k ↦ σ k = true).card : ℝ)
    ((Finset.univ \ Good).card : ℝ) / (2 : ℝ) ^ m' ≤ 1 / 12 := by
  intro Good
  have : NeZero m' := ⟨by omega⟩
  have hm'_pos : (0 : ℝ) < m' := Nat.cast_pos.mpr (by omega)
  let Bad : Finset (Fin m' → Bool) := Finset.univ \ Good
  let eM' : ZMod m' ≃ Fin m' :=
    { toFun := fun a ↦ ⟨a.val, ZMod.val_lt a⟩
      invFun := fun k ↦ (k.1 : ZMod m')
      left_inv := fun a ↦ ZMod.natCast_zmod_val a
      right_inv := fun k ↦ Fin.ext (ZMod.val_natCast_of_lt k.2) }
  let BadZ := Finset.univ.filter fun x : ZMod m' → Bool ↦
    ¬ ((m' : ℝ) / 4 ≤ ((Finset.univ.filter fun a : ZMod m' ↦ x a = true).card : ℝ) ∧
      ((Finset.univ.filter fun a : ZMod m' ↦ x a = true).card : ℝ) ≤ 3 * (m' : ℝ) / 4)
  have hcard_le : Bad.card ≤ BadZ.card := by
    refine Finset.card_le_card_of_injOn (fun σ ↦ σ ∘ eM') ?_ ?_
    · intro σ hσ
      have hnot : ¬ ((m' : ℝ) / 4 ≤ ((Finset.univ.filter fun k ↦ σ k = true).card : ℝ)) := by
        have := (Finset.mem_sdiff.mp hσ).2
        simpa [Good] using this
      have hcnt_eq : (Finset.univ.filter fun a : ZMod m' ↦ (σ ∘ eM') a = true).card =
          (Finset.univ.filter fun k : Fin m' ↦ σ k = true).card :=
        Finset.card_bij (fun a _ ↦ eM' a)
          (fun a ha ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ha).2⟩)
          (fun _ _ _ _ h ↦ eM'.injective h)
          (fun k hk ↦ ⟨eM'.symm k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            simpa [Function.comp] using (Finset.mem_filter.mp hk).2⟩, eM'.apply_symm_apply k⟩)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h ↦ hnot (hcnt_eq ▸ h.1)⟩
    · intro σ₁ _ σ₂ _ hEq
      funext k; have := congrFun hEq (eM'.symm k)
      simpa [Function.comp] using this
  have h1 : (Bad.card : ℝ) / (2 : ℝ) ^ m' ≤ (BadZ.card : ℝ) / (2 : ℝ) ^ m' :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr hcard_le) (by positivity)
  have h2 : (BadZ.card : ℝ) / (2 : ℝ) ^ m' ≤ 8 / (m' : ℝ) := card_unbalanced_bool_fn_le
  have h3 : 8 / (m' : ℝ) ≤ 1 / 12 := by
    rw [div_le_div_iff₀ hm'_pos (by norm_num)]
    have : (96 : ℝ) ≤ m' := by exact_mod_cast hm'
    linarith
  exact h1.trans (h2.trans h3)

/-- Variable-component weight matrix of the Markov kernel lifting `Fin ((m - 1) / 2) × Bool` to
`Fin m × Fin (n + 1)`. -/
private noncomputable def panVarW {m : ℕ} (hm : 2 ≤ m) (i₀ : Fin m) (n : ℕ)
    (y : Fin ((m - 1) / 2) × Bool) (p : Fin m × Fin (n + 1)) : ℝ :=
  if y.2 then
    (if p = (panEmbA hm i₀ y.1, 0) then 1 / 2 else 0) +
    (if p = (panEmbB hm i₀ y.1, Fin.last n) then 1 / 2 else 0)
  else
    (if p = (panEmbA hm i₀ y.1, Fin.last n) then 1 / 2 else 0) +
    (if p = (panEmbB hm i₀ y.1, 0) then 1 / 2 else 0)

/-- Background-component weight of the Markov kernel lifting `Fin ((m - 1) / 2) × Bool` to
`Fin m × Fin (n + 1)`. -/
private noncomputable def panBgW {m : ℕ} (hm : 2 ≤ m) (i₀ : Fin m) (n : ℕ) (γ : ℝ)
    (p : Fin m × Fin (n + 1)) : ℝ := by
  classical
  exact
    if (∃ k, panEmbA hm i₀ k = p.1) ∧ p.2 = 0 then γ / (m : ℝ)
    else if (∃ k, panEmbB hm i₀ k = p.1) ∧ p.2 = Fin.last n then γ / (m : ℝ)
    else if (¬ ∃ k, panEmbA hm i₀ k = p.1) ∧ (¬ ∃ k, panEmbB hm i₀ k = p.1) ∧
        (p.2 = 0 ∨ p.2 = Fin.last n) then
      1 / (2 * (m : ℝ))
    else 0

private theorem panVarW_sum_embA_zero {m n : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n) (i₀ : Fin m)
    (w : Fin ((m - 1) / 2) × Bool → ℝ) (k₀ : Fin ((m - 1) / 2)) :
    ∑ y : Fin ((m - 1) / 2) × Bool, w y * panVarW hm i₀ n y (panEmbA hm i₀ k₀, 0) =
      w (k₀, true) * (1 / 2) := by
  rw [Finset.sum_eq_single (k₀, true)]
  · simp [panVarW, panEmbA_ne_B hm i₀]
  · intro ⟨k, c⟩ _ hne; cases c
    · simp [panVarW, zero_ne_last hn, panEmbA_ne_B hm i₀]
    · simp [panVarW, (panEmbA_inj hm i₀).ne (fun h ↦ hne (Prod.ext h.symm rfl)), panEmbA_ne_B hm i₀]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem panVarW_sum_embA_last {m n : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n) (i₀ : Fin m)
    (w : Fin ((m - 1) / 2) × Bool → ℝ) (k₀ : Fin ((m - 1) / 2)) :
    ∑ y : Fin ((m - 1) / 2) × Bool, w y * panVarW hm i₀ n y (panEmbA hm i₀ k₀, Fin.last n) =
      w (k₀, false) * (1 / 2) := by
  rw [Finset.sum_eq_single (k₀, false)]
  · simp [panVarW, panEmbA_ne_B hm i₀]
  · intro ⟨k, c⟩ _ hne; cases c
    · simp [panVarW, (panEmbA_inj hm i₀).ne (fun h ↦ hne (Prod.ext h.symm rfl)), panEmbA_ne_B hm i₀]
    · simp [panVarW, (zero_ne_last hn).symm, panEmbA_ne_B hm i₀]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem panVarW_sum_embB_zero {m n : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n) (i₀ : Fin m)
    (w : Fin ((m - 1) / 2) × Bool → ℝ) (k₀ : Fin ((m - 1) / 2)) :
    ∑ y : Fin ((m - 1) / 2) × Bool, w y * panVarW hm i₀ n y (panEmbB hm i₀ k₀, 0) =
      w (k₀, false) * (1 / 2) := by
  rw [Finset.sum_eq_single (k₀, false)]
  · simp [panVarW, (panEmbA_ne_B hm i₀ _ _).symm]
  · intro ⟨k, c⟩ _ hne; cases c
    · simp [panVarW, (panEmbB_inj hm i₀).ne (fun h ↦ hne (Prod.ext h.symm rfl)),
        (panEmbA_ne_B hm i₀ _ _).symm]
    · simp [panVarW, zero_ne_last hn, (panEmbA_ne_B hm i₀ _ _).symm]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem panVarW_sum_embB_last {m n : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n) (i₀ : Fin m)
    (w : Fin ((m - 1) / 2) × Bool → ℝ) (k₀ : Fin ((m - 1) / 2)) :
    ∑ y : Fin ((m - 1) / 2) × Bool, w y * panVarW hm i₀ n y (panEmbB hm i₀ k₀, Fin.last n) =
      w (k₀, true) * (1 / 2) := by
  rw [Finset.sum_eq_single (k₀, true)]
  · simp [panVarW, (panEmbA_ne_B hm i₀ _ _).symm]
  · intro ⟨k, c⟩ _ hne; cases c
    · simp [panVarW, (zero_ne_last hn).symm, (panEmbA_ne_B hm i₀ _ _).symm]
    · simp [panVarW, (panEmbB_inj hm i₀).ne (fun h ↦ hne (Prod.ext h.symm rfl)),
        (panEmbA_ne_B hm i₀ _ _).symm]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem panVarW_sum_other_j {m n : ℕ} (hm : 2 ≤ m) (i₀ : Fin m)
    (w : Fin ((m - 1) / 2) × Bool → ℝ) (i : Fin m) {j : Fin (n + 1)}
    (h0 : j ≠ 0) (hl : j ≠ Fin.last n) :
    ∑ y : Fin ((m - 1) / 2) × Bool, w y * panVarW hm i₀ n y (i, j) = 0 :=
  Finset.sum_eq_zero fun ⟨_, c⟩ _ ↦ by cases c <;> simp [panVarW, h0, hl]

private theorem panVarW_sum_other_i {m n : ℕ} (hm : 2 ≤ m) (i₀ : Fin m)
    (w : Fin ((m - 1) / 2) × Bool → ℝ) {i : Fin m} (j : Fin (n + 1))
    (hA : ¬ ∃ k, panEmbA hm i₀ k = i) (hB : ¬ ∃ k, panEmbB hm i₀ k = i) :
    ∑ y : Fin ((m - 1) / 2) × Bool, w y * panVarW hm i₀ n y (i, j) = 0 :=
  Finset.sum_eq_zero fun ⟨k, c⟩ _ ↦ by
    have hneA : i ≠ panEmbA hm i₀ k := fun h ↦ hA ⟨k, h.symm⟩
    have hneB : i ≠ panEmbB hm i₀ k := fun h ↦ hB ⟨k, h.symm⟩
    cases c <;> simp [panVarW, hneA, hneB]

/-- Markov kernel lifting `Fin ((m - 1) / 2) × Bool` to `Fin m × Fin (n + 1)` with total mass `1`.
-/
private noncomputable def panLiftKernel {m n : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n) (i₀ : Fin m)
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (y : Fin ((m - 1) / 2) × Bool) : PMF (Fin m × Fin (n + 1)) := by
  classical
  let m' : ℕ := (m - 1) / 2
  let p_var : ℝ := (2 * (m' : ℝ) / (m : ℝ)) * (1 - γ)
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have h2m'_lt : 2 * m' < m := by dsimp [m']; omega
  have h0_ne_last : (0 : Fin (n + 1)) ≠ Fin.last n := zero_ne_last hn
  have hp_var_nn : 0 ≤ p_var := by dsimp [p_var]; positivity
  have hvarW_nn : ∀ p, 0 ≤ panVarW hm i₀ n y p := fun p ↦ by
    dsimp [panVarW]; split_ifs <;> positivity
  have hbgW_nn : ∀ p, 0 ≤ panBgW hm i₀ n γ p := fun p ↦ by
    dsimp [panBgW]; split_ifs <;> positivity
  have hvarW_sum : ∑ p : Fin m × Fin (n + 1), panVarW hm i₀ n y p = 1 := by
    dsimp only [panVarW]
    cases y.2 <;> simp [Finset.sum_add_distrib] <;> norm_num
  have hbgW_sum : ∑ p : Fin m × Fin (n + 1), panBgW hm i₀ n γ p = 1 - p_var := by
    rw [Fintype.sum_prod_type]
    have hrow : ∀ i : Fin m, ∑ j : Fin (n + 1), panBgW hm i₀ n γ (i, j) =
        if (∃ k, panEmbA hm i₀ k = i) ∨ (∃ k, panEmbB hm i₀ k = i) then γ / (m : ℝ)
        else 1 / (m : ℝ) := fun i ↦ by
      by_cases hA : ∃ k, panEmbA hm i₀ k = i
      · have hnotB : ¬ ∃ k, panEmbB hm i₀ k = i := fun ⟨k₂, hk₂⟩ ↦ by
          rcases hA with ⟨k₁, hk₁⟩; exact panEmbA_ne_B hm i₀ k₁ k₂ (hk₁.trans hk₂.symm)
        simp only [hA, true_or, ite_true]
        rw [Finset.sum_eq_single (0 : Fin (n + 1))]
        · simp [panBgW, hA]
        · intro j _ hj; simp [panBgW, hA, hnotB, hj]
        · intro h; exact absurd (Finset.mem_univ _) h
      · by_cases hB : ∃ k, panEmbB hm i₀ k = i
        · simp only [hA, hB, or_true, ite_true]
          rw [Finset.sum_eq_single (Fin.last n)]
          · simp [panBgW, hA, hB]
          · intro j _ hj; simp [panBgW, hA, hB, hj]
          · intro h; exact absurd (Finset.mem_univ _) h
        · simp only [hA, hB, or_self, ite_false]
          have hterm : ∀ j : Fin (n + 1), panBgW hm i₀ n γ (i, j) =
              (if j = 0 then 1 / (2 * (m : ℝ)) else 0) +
              (if j = Fin.last n then 1 / (2 * (m : ℝ)) else 0) := fun j ↦ by
            by_cases h0 : j = 0 <;> by_cases hl : j = Fin.last n
            · exact absurd (h0.symm.trans hl) h0_ne_last
            · simp [panBgW, hA, hB, h0, h0_ne_last]
            · simp [panBgW, hA, hB, hl, h0_ne_last.symm]
            · simp [panBgW, hA, hB, h0, hl]
          simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
          ring
    simp_rw [hrow]
    let S_im : Finset (Fin m) := Finset.univ.image (panEmbPair hm i₀)
    have hiff_im : ∀ i : Fin m,
        ((∃ k, panEmbA hm i₀ k = i) ∨ (∃ k, panEmbB hm i₀ k = i)) ↔ i ∈ S_im := fun i ↦ by
      simp only [S_im, Finset.mem_image, Finset.mem_univ, true_and, Prod.exists, Bool.exists_bool,
        panEmbA, panEmbB, exists_or]
    simp_rw [hiff_im]
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
    have hcard_in : (Finset.univ.filter (· ∈ S_im)).card = 2 * m' := by
      have h1 : Finset.univ.filter (· ∈ S_im) = S_im := by ext i; simp
      rw [h1, Finset.card_image_of_injective _ (panEmbPair hm i₀).injective, Finset.card_univ,
        Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
      ring
    have hcard_out : (Finset.univ.filter (· ∉ S_im)).card = m - 2 * m' := by
      have hdisj : Disjoint (Finset.univ.filter (· ∈ S_im)) (Finset.univ.filter (· ∉ S_im)) :=
        Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
      have hun : Finset.univ.filter (· ∈ S_im) ∪ Finset.univ.filter (· ∉ S_im) =
          (Finset.univ : Finset (Fin m)) := by ext i; simp [em]
      have hpart := Finset.card_union_of_disjoint hdisj
      rw [hun, hcard_in, Finset.card_univ, Fintype.card_fin] at hpart
      omega
    rw [hcard_in, hcard_out, Nat.cast_sub h2m'_lt.le, Nat.cast_mul, Nat.cast_ofNat]
    dsimp [p_var]; field_simp [hm_pos.ne']; ring
  exact pmfOfWeights (fun p ↦ p_var * panVarW hm i₀ n y p + panBgW hm i₀ n γ p)
    (fun p ↦ add_nonneg (mul_nonneg hp_var_nn (hvarW_nn p)) (hbgW_nn p))
    (by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, hvarW_sum, mul_one, hbgW_sum]
      ring)

private theorem panLift_bind_toReal {m n : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n) (i₀ : Fin m)
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (q : PMF (Fin ((m - 1) / 2) × Bool)) (i : Fin m) (j : Fin (n + 1)) :
    (q.bind (panLiftKernel hm hn i₀ hγ0 hγ1) (i, j)).toReal =
      ((2 * (((m - 1) / 2 : ℕ) : ℝ) / (m : ℝ)) * (1 - γ)) *
        (∑ y : Fin ((m - 1) / 2) × Bool, (q y).toReal * panVarW hm i₀ n y (i, j)) +
      panBgW hm i₀ n γ (i, j) := by
  rw [bind_apply_toReal]
  have hterm : ∀ y : Fin ((m - 1) / 2) × Bool,
      (q y).toReal * (panLiftKernel hm hn i₀ hγ0 hγ1 y (i, j)).toReal =
        ((2 * (((m - 1) / 2 : ℕ) : ℝ) / (m : ℝ)) * (1 - γ)) *
          ((q y).toReal * panVarW hm i₀ n y (i, j)) +
        (q y).toReal * panBgW hm i₀ n γ (i, j) := fun y ↦ by
    dsimp only [panLiftKernel]; rw [pmfOfWeights_toReal]; ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
    Cslib.Probability.PMF.sum_toReal q, one_mul]

/-- Explicit Paninski weights `(1 ± ε) / (2 m)` on `Fin m × Bool` (used locally because
`Cslib.DistributionTesting.paninskiWeight` is opaque under Lean's `module` system). -/
private noncomputable def localPanW {m : ℕ} (ε : ℝ) (σ : Fin m → Bool) (y : Fin m × Bool) : ℝ :=
  (1 + if y.2 = σ y.1 then ε else -ε) / (2 * (m : ℝ))

private noncomputable def localPan {m : ℕ} [NeZero m] {ε : ℝ} (hε : |ε| ≤ 1)
    (σ : Fin m → Bool) : PMF (Fin m × Bool) :=
  pmfOfWeights (localPanW ε σ)
    (fun y ↦ by
      have habs := abs_le.mp hε
      refine div_nonneg ?_ (by positivity)
      split_ifs <;> linarith)
    (by
      have hm : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
      rw [Fintype.sum_prod_type]
      have hrow : ∀ i : Fin m, ∑ b : Bool, localPanW ε σ (i, b) = 1 / (m : ℝ) := fun i ↦ by
        rw [Fintype.sum_bool]
        dsimp only [localPanW]
        cases σ i <;> simp only [Bool.false_eq_true, Bool.true_eq_false, ite_true, ite_false] <;>
          field_simp [hm] <;> ring
      simp_rw [hrow]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hm])

private theorem localPan_apply_toReal {m : ℕ} [NeZero m] {ε : ℝ} (hε : |ε| ≤ 1)
    (σ : Fin m → Bool) (y : Fin m × Bool) :
    (localPan hε σ y).toReal = localPanW ε σ y :=
  pmfOfWeights_toReal _ _ y

private theorem localPan_zero_eq_uniform {m : ℕ} [NeZero m] (σ : Fin m → Bool) :
    localPan (ε := 0) (by norm_num) σ = uniformOfFintype (Fin m × Bool) := by
  ext y
  rw [← ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _),
    localPan_apply_toReal]
  simp [localPanW, uniformOfFintype_apply, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_bool, ENNReal.toReal_inv, ENNReal.toReal_natCast, mul_comm]

private noncomputable def localPanMix (m : ℕ) [NeZero m] {ε : ℝ} (hε : |ε| ≤ 1) (k : ℕ) :
    PMF (Fin k → Fin m × Bool) :=
  (uniformOfFintype (Fin m → Bool)).bind fun σ ↦ iid (localPan hε σ) k

private theorem localPanMix_apply_toReal {m : ℕ} [NeZero m] {ε : ℝ} (hε : |ε| ≤ 1) {k : ℕ}
    (x : Fin k → Fin m × Bool) :
    (localPanMix m hε k x).toReal =
      ∑ σ : Fin m → Bool, ((2 : ℝ) ^ m)⁻¹ * ∏ j, localPanW ε σ (x j) := by
  rw [localPanMix, bind_apply_toReal]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [uniformOfFintype_apply, iid_apply, ENNReal.toReal_prod, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  push_cast
  simp only [localPan_apply_toReal]

/-- Second-moment TV upper bound for `localPanMix` via `Cslib.Probability.PMF.dist_uniform_sq_le`.
-/
private theorem dist_localPanMix_sq_le {m : ℕ} [NeZero m] {ε : ℝ} (hε : |ε| ≤ 1) (k : ℕ) :
    4 * dist (iid (uniformOfFintype (Fin m × Bool)) k) (localPanMix m hε k) ^ 2 ≤
      Real.exp ((k : ℝ) ^ 2 * ε ^ 4 / (2 * (m : ℝ))) - 1 := by
  have hm : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  have hε2 : ε ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg ε]
  have hsum_mul : ∀ σ τ : Fin m → Bool,
      ∑ y : Fin m × Bool, localPanW ε σ y * localPanW ε τ y =
        (1 + ε ^ 2 / (m : ℝ) * ∑ i : Fin m, if σ i = τ i then (1 : ℝ) else -1) / (2 * (m : ℝ)) :=
    fun σ τ ↦ by
      have hrow : ∀ i : Fin m,
          ∑ b : Bool, localPanW ε σ (i, b) * localPanW ε τ (i, b) =
            (2 + 2 * ε ^ 2 * if σ i = τ i then (1 : ℝ) else -1) / (2 * (m : ℝ)) ^ 2 := fun i ↦ by
        rw [Fintype.sum_bool]
        dsimp only [localPanW]
        cases σ i <;> cases τ i <;>
          simp only [Bool.false_eq_true, Bool.true_eq_false, ite_true, ite_false] <;>
          field_simp [hm.ne'] <;> ring
      rw [Fintype.sum_prod_type]
      simp_rw [hrow]
      rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hm.ne']
  have hcoll : collisionProbability (localPanMix m hε k) =
      ((4 : ℝ) ^ m)⁻¹ * ∑ σ : Fin m → Bool, ∑ τ : Fin m → Bool,
        (∑ y, localPanW ε σ y * localPanW ε τ y) ^ k := by
    have hc : ((2 : ℝ) ^ m)⁻¹ ^ 2 = ((4 : ℝ) ^ m)⁻¹ := by
      rw [inv_pow, ← pow_mul, mul_comm, pow_mul]; norm_num
    have hx : ∀ x : Fin k → Fin m × Bool, (localPanMix m hε k x).toReal ^ 2 =
        ((4 : ℝ) ^ m)⁻¹ * ∑ σ : Fin m → Bool, ∑ τ : Fin m → Bool,
          ∏ j, (localPanW ε σ (x j) * localPanW ε τ (x j)) := fun x ↦ by
      rw [localPanMix_apply_toReal, ← Finset.mul_sum, mul_pow, hc, pow_two, Finset.sum_mul_sum]
      simp only [Finset.prod_mul_distrib]
    rw [collisionProbability_eq_sum]
    simp_rw [hx, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun τ _ ↦ by rw [Fintype.sum_pow]
  set lam : ℝ := (k : ℝ) * ε ^ 2 / (m : ℝ) with hlam
  have hterm : ∀ σ τ : Fin m → Bool,
      (2 * (m : ℝ)) ^ k * (∑ y, localPanW ε σ y * localPanW ε τ y) ^ k ≤
        Real.exp (lam * ∑ i : Fin m, if σ i = τ i then (1 : ℝ) else -1) := fun σ τ ↦ by
    have hS : -(m : ℝ) ≤ ∑ i : Fin m, if σ i = τ i then (1 : ℝ) else -1 := by
      simpa using Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin m))) ↦
        (show (-1 : ℝ) ≤ if σ i = τ i then 1 else -1 by split_ifs <;> norm_num)
    rw [hsum_mul, ← mul_pow, mul_div_assoc', mul_div_cancel_left₀ _ (by positivity)]
    have hge : -1 ≤ ε ^ 2 / (m : ℝ) * ∑ i : Fin m, if σ i = τ i then (1 : ℝ) else -1 := by
      have := mul_le_mul_of_nonneg_left hS (by positivity : (0 : ℝ) ≤ ε ^ 2 / (m : ℝ))
      rw [mul_neg, div_mul_cancel₀ _ hm.ne'] at this
      linarith
    have hpow : (1 + ε ^ 2 / (m : ℝ) * ∑ i : Fin m, if σ i = τ i then (1 : ℝ) else -1) ^ k ≤
        Real.exp ((k : ℝ) * (ε ^ 2 / (m : ℝ) *
          ∑ i : Fin m, if σ i = τ i then (1 : ℝ) else -1)) := by
      have hexp := Real.add_one_le_exp
        (ε ^ 2 / (m : ℝ) * ∑ i : Fin m, if σ i = τ i then (1 : ℝ) else -1)
      rw [Real.exp_nat_mul]
      exact pow_le_pow_left₀ (by linarith) (by linarith) k
    exact hpow.trans_eq (congrArg Real.exp (by rw [hlam]; ring))
  have hpair : ∀ σ : Fin m → Bool,
      ∑ τ : Fin m → Bool, Real.exp (lam * ∑ i : Fin m, if σ i = τ i then (1 : ℝ) else -1) =
        (2 * Real.cosh lam) ^ m := fun σ ↦ by
    simp only [Finset.mul_sum, Real.exp_sum]
    refine (Fintype.prod_sum
      (fun i (b : Bool) ↦ Real.exp (lam * if σ i = b then (1 : ℝ) else -1))).symm.trans ?_
    rw [show (2 * Real.cosh lam) ^ m = ∏ _i : Fin m, 2 * Real.cosh lam by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Fintype.sum_bool, Real.cosh_eq]
    cases σ i <;>
      simp only [Bool.false_eq_true, Bool.true_eq_false, ite_true, ite_false, mul_one, mul_neg] <;>
      ring
  have hcoll_le : (2 * (m : ℝ)) ^ k * collisionProbability (localPanMix m hε k) ≤
      Real.exp ((k : ℝ) ^ 2 * ε ^ 4 / (2 * (m : ℝ))) := by
    calc (2 * (m : ℝ)) ^ k * collisionProbability (localPanMix m hε k)
        = ((4 : ℝ) ^ m)⁻¹ * ∑ σ : Fin m → Bool, ∑ τ : Fin m → Bool,
            (2 * (m : ℝ)) ^ k * (∑ y, localPanW ε σ y * localPanW ε τ y) ^ k := by
          rw [hcoll, mul_left_comm]; simp only [Finset.mul_sum]
      _ ≤ ((4 : ℝ) ^ m)⁻¹ * ∑ σ : Fin m → Bool, ∑ τ : Fin m → Bool,
            Real.exp (lam * ∑ i : Fin m, if σ i = τ i then (1 : ℝ) else -1) := by
          gcongr with σ _ τ _; exact hterm σ τ
      _ = Real.cosh lam ^ m := by
          simp only [hpair, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
            Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
          push_cast
          rw [mul_pow, show (4 : ℝ) ^ m = 2 ^ m * 2 ^ m by rw [← mul_pow]; norm_num]
          field_simp
      _ ≤ Real.exp (lam ^ 2 / 2) ^ m :=
          pow_le_pow_left₀ (Real.cosh_pos _).le (Real.cosh_le_exp_half_sq _) m
      _ = Real.exp ((k : ℝ) ^ 2 * ε ^ 4 / (2 * (m : ℝ))) := by
          rw [← Real.exp_nat_mul, hlam]; congr 1; field_simp
  have h := dist_uniform_sq_le (localPanMix m hε k)
  simp only [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
    Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat, mul_comm (m : ℝ) 2] at h
  rw [iid_uniformOfFintype, dist_comm]
  linarith

private theorem panLift_eq {m n : ℕ} [NeZero m] [NeZero ((m - 1) / 2)]
    (hm : 3 ≤ m) (hn : 1 ≤ n) (i₀ : Fin m)
    {γ δ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (hδ0 : 0 ≤ δ) (hδ1 : δ < (1 - γ) / 2)
    (hε'_abs : |2 * δ / (1 - γ)| ≤ 1) (σ : Fin ((m - 1) / 2) → Bool) :
    (localPan hε'_abs σ).bind (panLiftKernel (by omega) hn i₀ hγ0 hγ1) =
    jointPMF (panD (n := n) (by omega) i₀ hγ0 hδ0 hδ1 σ) := by
  classical
  have hm2 : 2 ≤ m := by omega
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hm'_pos : (0 : ℝ) < ((m - 1) / 2 : ℕ) := Nat.cast_pos.mpr (by omega)
  have h1γ_pos : 0 < 1 - γ := by linarith
  have h0_ne_last : (0 : Fin (n + 1)) ≠ Fin.last n := zero_ne_last hn
  have hpan_mul : ∀ (k : Fin ((m - 1) / 2)) (c : Bool),
      ((2 * (((m - 1) / 2 : ℕ) : ℝ) / (m : ℝ)) * (1 - γ)) *
        ((localPan hε'_abs σ (k, c)).toReal * (1 / 2 : ℝ)) =
        ((1 - γ) / 2 + if c = σ k then δ else -δ) / (m : ℝ) := fun k c ↦ by
    rw [localPan_apply_toReal]
    dsimp only [localPanW]
    split_ifs <;> field_simp [hm'_pos.ne', hm_pos.ne', h1γ_pos.ne']
  ext ⟨i, j⟩
  rw [← ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _),
    panLift_bind_toReal hm2 hn i₀ hγ0 hγ1, jointPMF_toReal]
  by_cases hA : ∃ k, panEmbA hm2 i₀ k = i
  · rcases hA with ⟨k₀, rfl⟩
    have hnotB : ¬ ∃ k, panEmbB hm2 i₀ k = panEmbA hm2 i₀ k₀ :=
      fun ⟨k₂, hk₂⟩ ↦ panEmbA_ne_B hm2 i₀ k₀ k₂ hk₂.symm
    have hexA : ∃ k, panEmbA hm2 i₀ k = panEmbA hm2 i₀ k₀ := ⟨k₀, rfl⟩
    have hch : Classical.choose hexA = k₀ := panEmbA_inj hm2 i₀ (Classical.choose_spec hexA)
    by_cases h0 : j = 0
    · subst h0
      rw [panVarW_sum_embA_zero hm2 hn i₀ _ k₀, hpan_mul k₀ true]
      dsimp only [panD]; rw [dite_eq_left_of_eq_true (eq_true hexA), convexCombPMF_toReal, hch]
      simp only [panBgW, hexA, and_self, ite_true, PMF.pure_apply, h0_ne_last, ite_false,
        ENNReal.toReal_one, ENNReal.toReal_zero, mul_zero, add_zero, mul_one]
      cases σ k₀ <;> simp <;> ring
    · by_cases hl : j = Fin.last n
      · subst hl
        rw [panVarW_sum_embA_last hm2 hn i₀ _ k₀, hpan_mul k₀ false]
        dsimp only [panD]; rw [dite_eq_left_of_eq_true (eq_true hexA), convexCombPMF_toReal, hch]
        simp only [panBgW, hexA, hnotB, h0_ne_last.symm, and_false, false_and, ite_false,
          not_true_eq_false, add_zero, PMF.pure_apply, ENNReal.toReal_zero, mul_zero, zero_add]
        cases σ k₀ <;> simp <;> ring
      · rw [panVarW_sum_other_j hm2 i₀ _ _ h0 hl, mul_zero, zero_add]
        simp [panBgW, h0, hl, panD, convexCombPMF_toReal, PMF.pure_apply]
  · by_cases hB : ∃ k, panEmbB hm2 i₀ k = i
    · rcases hB with ⟨k₀, rfl⟩
      have hexB : ∃ k, panEmbB hm2 i₀ k = panEmbB hm2 i₀ k₀ := ⟨k₀, rfl⟩
      have hch : Classical.choose hexB = k₀ := panEmbB_inj hm2 i₀ (Classical.choose_spec hexB)
      by_cases h0 : j = 0
      · subst h0
        rw [panVarW_sum_embB_zero hm2 hn i₀ _ k₀, hpan_mul k₀ false]
        dsimp only [panD]
        rw [dite_eq_right_of_eq_false (eq_false hA), dite_eq_left_of_eq_true (eq_true hexB),
          convexCombPMF_toReal, hch]
        simp only [panBgW, hA, hexB, h0_ne_last, and_false, false_and, ite_false,
          not_true_eq_false, add_zero, PMF.pure_apply, ENNReal.toReal_zero, mul_zero]
        cases σ k₀ <;> simp <;> ring
      · by_cases hl : j = Fin.last n
        · subst hl
          rw [panVarW_sum_embB_last hm2 hn i₀ _ k₀, hpan_mul k₀ true]
          dsimp only [panD]
          rw [dite_eq_right_of_eq_false (eq_false hA), dite_eq_left_of_eq_true (eq_true hexB),
            convexCombPMF_toReal, hch]
          simp only [panBgW, hA, hexB, and_self, ite_false, ite_true, PMF.pure_apply,
            h0_ne_last.symm, ENNReal.toReal_one, ENNReal.toReal_zero, mul_zero, zero_add, mul_one]
          cases σ k₀ <;> simp <;> ring
        · rw [panVarW_sum_other_j hm2 i₀ _ _ h0 hl, mul_zero, zero_add]
          simp [panBgW, h0, hl, panD, convexCombPMF_toReal, PMF.pure_apply]
    · rw [panVarW_sum_other_i hm2 i₀ _ j hA hB, mul_zero, zero_add]
      by_cases h0 : j = 0 <;> by_cases hl : j = Fin.last n
      · exact absurd (h0.symm.trans hl) h0_ne_last
      · dsimp only [panD]
        rw [dite_eq_right_of_eq_false (eq_false hA), dite_eq_right_of_eq_false (eq_false hB)]
        simp only [panBgW, hA, hB, h0, h0_ne_last, false_and, not_false_eq_true, true_or,
          and_self, ite_false, ite_true, convexCombPMF_toReal, PMF.pure_apply, ENNReal.toReal_one,
          ENNReal.toReal_zero, mul_one, mul_zero, add_zero]
        ring
      · dsimp only [panD]
        rw [dite_eq_right_of_eq_false (eq_false hA), dite_eq_right_of_eq_false (eq_false hB)]
        simp only [panBgW, hA, hB, hl, h0_ne_last.symm, false_and, not_false_eq_true, or_true,
          and_self, ite_false, ite_true, convexCombPMF_toReal, PMF.pure_apply, ENNReal.toReal_one,
          ENNReal.toReal_zero, mul_one, mul_zero, zero_add]
        ring
      · simp [panBgW, hA, hB, h0, hl, panD, convexCombPMF_toReal, PMF.pure_apply]

/-- Shift Markov kernel matching `shiftedDist ω₀ p` whenever `(p ω₀).toReal = p₀`. -/
private noncomputable def panShiftKernel {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (ω₀ : Ω) {p₀ : ℝ} (hp₀ : 0 < p₀) (ω : Ω) : PMF Ω :=
  let c_sh : ℝ := 1 / (2 * (1 + Real.sqrt p₀))
  have hc_nn : 0 ≤ c_sh := by dsimp [c_sh]; positivity
  have hc_lt1 : c_sh < 1 := by
    dsimp [c_sh]; rw [div_lt_one (by positivity)]; linarith [Real.sqrt_nonneg p₀]
  pmfOfWeights
    (fun ω' ↦ c_sh * (if ω' = ω then 1 else 0) + (1 - c_sh) * (if ω' = ω₀ then 1 else 0))
    (fun ω' ↦ by
      have : 0 ≤ 1 - c_sh := by linarith
      split_ifs <;> positivity)
    (by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true, mul_one]
      ring)

private theorem panShift_eq {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (ω₀ : Ω) {p₀ : ℝ} (hp₀ : 0 < p₀) (p : PMF Ω) (hp : (p ω₀).toReal = p₀) :
    p.bind (panShiftKernel ω₀ hp₀) = shiftedDist ω₀ p := by
  let c_sh : ℝ := 1 / (2 * (1 + Real.sqrt p₀))
  ext ω
  rw [← ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _),
    bind_apply_toReal, shiftedDist_apply_toReal, hp]
  have hker : ∀ ω' : Ω, (panShiftKernel ω₀ hp₀ ω' ω).toReal =
      c_sh * (if ω = ω' then 1 else 0) + (1 - c_sh) * (if ω = ω₀ then 1 else 0) := fun ω' ↦ by
    dsimp only [panShiftKernel]
    exact pmfOfWeights_toReal _ _ ω
  simp_rw [hker, mul_add, Finset.sum_add_distrib]
  have hsum1 : ∑ ω' : Ω, (p ω').toReal * (c_sh * if ω = ω' then 1 else 0) =
      c_sh * (p ω).toReal := by
    rw [Finset.sum_eq_single ω]
    · simp [mul_comm]
    · intro ω' _ hne; simp [Ne.symm hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hsum2 : ∑ ω' : Ω, (p ω').toReal * ((1 - c_sh) * if ω = ω₀ then 1 else 0) =
      (1 - c_sh) * if ω = ω₀ then 1 else 0 := by
    rw [← Finset.sum_mul, Cslib.Probability.PMF.sum_toReal p, one_mul]
  rw [hsum1, hsum2]
  by_cases hω : ω = ω₀
  · subst hω
    simp only [ite_true, mul_one, hp]
    have hsq : Real.sqrt p₀ ^ 2 = p₀ := Real.sq_sqrt hp₀.le
    have hden : 1 + Real.sqrt p₀ ≠ 0 := by positivity
    dsimp [c_sh]; field_simp [hden]; nlinarith
  · simp only [hω, ite_false, mul_zero, add_zero]
    dsimp [c_sh]; ring

/-! ### Quarter-Power Sampling Lower Bound (`Ω((1 - γ) m^{1/4} / ε)`) and Theorem 4.4 -/

/-- **Quarter-power lower bound for quantum sampling-access similar-means testing** (the
$\Omega((1 - \gamma) m^{1/4} / \epsilon)$ term of Theorem 4.4 of `arXiv:2608.00741`):
for `2 ≤ m`, `1 ≤ n`, `n + 1 ≤ |G|`, `0 < γ < 1`, and `0 < ε ≤ (1 - γ) / 5`, every quantum
sampling-access tester makes at least `(1 / 600) * (1 - γ) * m^(1/4) / ε` queries. -/
theorem sampling_access_quarter_lower_bound {m n : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n)
    {G W : Type*} [Fintype G] [DecidableEq G] [Fintype W]
    (hG : n + 1 ≤ Fintype.card G) {γ ε : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hε0 : 0 < ε) (hε1 : ε ≤ (1 - γ) / 5)
    (i₀ : Fin m) (g₀ : G) (C : QuantumOracleCircuit (Fin m × Fin (n + 1) × G) W)
    (acc : Finset ((Fin m × Fin (n + 1) × G) × OracleMode × W))
    (htest : IsQuantumSamplingTester γ ε i₀ g₀ C acc) :
    (1 / 600 : ℝ) * (1 - γ) * (m : ℝ) ^ (1 / 4 : ℝ) / ε ≤ (C.queries : ℝ) := by
  classical
  have : NeZero m := ⟨by omega⟩
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have h0_ne_last : (0 : Fin (n + 1)) ≠ Fin.last n := zero_ne_last hn
  have hcard_G : Fintype.card (Fin (n + 1)) ≤ Fintype.card G := by
    simpa [Fintype.card_fin] using hG
  let emb0 : Fin (n + 1) ↪ G :=
    Classical.choice (Function.Embedding.nonempty_of_card_le hcard_G)
  let embG : Fin (n + 1) ↪ G := emb0.trans (Equiv.swap (emb0 0) g₀).toEmbedding
  have hembG0 : embG 0 = g₀ := by simp [embG]
  have hq_base : (1 / 6 : ℝ) * (1 - γ) / ε ≤ (C.queries : ℝ) :=
    sampling_quarter_base_bound hm hn embG i₀ g₀ hγ0 hγ1 hε0 hε1 C acc htest
  by_cases hm_small : m < 193
  · have hm14 : (m : ℝ) ^ (1 / 4 : ℝ) ≤ 4 := by
      have hm_le : (m : ℝ) ≤ (4 : ℝ) ^ 4 := by
        have : (m : ℝ) < 193 := by exact_mod_cast hm_small
        linarith
      have h1 := Real.rpow_le_rpow hm_pos.le hm_le (by norm_num : (0 : ℝ) ≤ 1 / 4)
      rw [← Real.rpow_natCast (4 : ℝ) 4, ← Real.rpow_mul (by norm_num)] at h1
      norm_num at h1; exact h1
    have hstep : (1 / 600 : ℝ) * (1 - γ) * (m : ℝ) ^ (1 / 4 : ℝ) / ε ≤
        (1 / 6 : ℝ) * (1 - γ) / ε := by
      refine div_le_div_of_nonneg_right ?_ hε0.le
      nlinarith
    exact hstep.trans hq_base
  have hm_big : 193 ≤ m := by omega
  have hT : 1 ≤ C.queries := by
    by_contra h0
    have hq0 : C.queries = 0 := by omega
    rw [hq0, Nat.cast_zero] at hq_base
    have hpos : (0 : ℝ) < (1 / 6 : ℝ) * (1 - γ) / ε := div_pos (by linarith) hε0
    linarith
  let eAssoc : (Fin m × Fin (n + 1) × G) ≃ ((Fin m × Fin (n + 1)) × G) :=
    (Equiv.prodAssoc (Fin m) (Fin (n + 1)) G).symm
  obtain ⟨C', acc', hqC', haccC'⟩ := exists_reindex_circuit eAssoc C acc
  have hT' : 1 ≤ C'.queries := by rw [hqC']; exact hT
  let ω₀ : Fin m × Fin (n + 1) := (i₀, 0)
  obtain ⟨K, f, hK_le, hf_bounds, hyes_f, hno_f⟩ :=
    sample_to_query_lifting ω₀ (fun p ↦ embG p.2) C' hT' acc'
  rw [hqC'] at hK_le
  let m' : ℕ := (m - 1) / 2
  have hm'_ge : 96 ≤ m' := by dsimp [m']; omega
  have : NeZero m' := ⟨by omega⟩
  have hm'_pos : (0 : ℝ) < m' := Nat.cast_pos.mpr (by omega)
  let δ : ℝ := (9 / 4 : ℝ) * ε
  let ε' : ℝ := 2 * δ / (1 - γ)
  have h1γ_pos : 0 < 1 - γ := by linarith
  have hδ0 : 0 ≤ δ := by dsimp [δ]; positivity
  have hδ1 : δ < (1 - γ) / 2 := by dsimp [δ]; linarith
  have hε'_pos : 0 < ε' := by dsimp [ε', δ]; positivity
  have hε'_abs : |ε'| ≤ 1 := by
    rw [abs_of_pos hε'_pos]; dsimp [ε', δ]; rw [div_le_iff₀ h1γ_pos]; linarith
  let σ₀ : Fin m' → Bool := fun _ ↦ false
  let 𝒟_yes := panD (n := n) hm i₀ hγ0 (δ := 0) le_rfl (by linarith) σ₀
  let 𝒟_σ := panD (n := n) hm i₀ hγ0 hδ0 hδ1
  let p₀ : ℝ := 1 / (2 * (m : ℝ))
  have hp₀_pos : 0 < p₀ := by dsimp [p₀]; positivity
  have hnotA₀ : ¬ ∃ k, panEmbA hm i₀ k = i₀ := fun ⟨k, hk⟩ ↦ panEmbPair_ne_i₀ hm i₀ (k, false) hk
  have hnotB₀ : ¬ ∃ k, panEmbB hm i₀ k = i₀ := fun ⟨k, hk⟩ ↦ panEmbPair_ne_i₀ hm i₀ (k, true) hk
  have hω₀_any : ∀ (d : ℝ) (hd0 : 0 ≤ d) (hd1 : d < (1 - γ) / 2) (σ : Fin m' → Bool),
      (jointPMF (panD (n := n) hm i₀ hγ0 hd0 hd1 σ) ω₀).toReal = p₀ := fun d hd0 hd1 σ ↦ by
    rw [jointPMF_toReal]
    dsimp only [panD]
    rw [dite_eq_right_of_eq_false (eq_false hnotA₀), dite_eq_right_of_eq_false (eq_false hnotB₀)]
    simp only [convexCombPMF_toReal, PMF.pure_apply, ite_true, h0_ne_last, ite_false,
      ENNReal.toReal_one, ENNReal.toReal_zero, mul_zero, add_zero, mul_one, p₀]
    ring
  let K1 (y : Fin m' × Bool) : PMF (Fin m × Fin (n + 1)) :=
    (panLiftKernel hm hn i₀ hγ0 hγ1 y).bind (panShiftKernel ω₀ hp₀_pos)
  let Kvec (x : Fin K → Fin m' × Bool) : PMF (Fin K → Fin m × Fin (n + 1)) :=
    Cslib.Probability.PMF.piFin fun t ↦ K1 (x t)
  have hK_yes : (iid (uniformOfFintype (Fin m' × Bool)) K).bind Kvec =
      iid (shiftedDist ω₀ (jointPMF 𝒟_yes)) K := by
    rw [← iid_bind_eq]; congr 1
    have h0eq : (2 * (0 : ℝ) / (1 - γ)) = 0 := by ring
    have hu_eq : uniformOfFintype (Fin m' × Bool) =
        localPan (ε := 2 * (0 : ℝ) / (1 - γ)) (by rw [h0eq]; norm_num) σ₀ := by
      have h := localPan_zero_eq_uniform (m := m') σ₀
      simpa only [h0eq] using h.symm
    rw [← PMF.bind_bind, hu_eq,
      panLift_eq (by omega) hn i₀ hγ0 hγ1 le_rfl (by linarith) _ σ₀,
      panShift_eq ω₀ hp₀_pos _ (hω₀_any 0 le_rfl (by linarith) σ₀)]
  have hK_pan : ∀ σ : Fin m' → Bool,
      (iid (localPan hε'_abs σ) K).bind Kvec = iid (shiftedDist ω₀ (jointPMF (𝒟_σ σ))) K :=
    fun σ ↦ by
      rw [← iid_bind_eq]; congr 1
      rw [← PMF.bind_bind, panLift_eq (by omega) hn i₀ hγ0 hγ1 hδ0 hδ1 hε'_abs σ,
        panShift_eq ω₀ hp₀_pos _ (hω₀_any δ hδ0 hδ1 σ)]
  let Good : Finset (Fin m' → Bool) :=
    Finset.univ.filter fun σ ↦ (m' : ℝ) / 4 ≤ ((Finset.univ.filter fun k ↦ σ k = true).card : ℝ)
  let Bad : Finset (Fin m' → Bool) := Finset.univ \ Good
  have hbad_le : (Bad.card : ℝ) / (2 : ℝ) ^ m' ≤ 1 / 12 := panBad_card_le hm'_ge
  have hyes_exp : (7 / 12 : ℝ) ≤
      ∑ x : Fin K → Fin m × Fin (n + 1),
        (((iid (uniformOfFintype (Fin m' × Bool)) K).bind Kvec) x).toReal * f x := by
    rw [hK_yes]
    refine hyes_f (jointPMF 𝒟_yes) fun θ ↦ ?_
    rw [haccC']
    exact (isQuantumSamplingTester_iff.mp htest).1 𝒟_yes _
      (isQuantumSamplingAccess_householder embG i₀ g₀ hembG0 𝒟_yes K θ)
      (panD_zero_hasSimilarMeans hm i₀ hγ0 hγ1 σ₀)
  have hno_exp :
      ∑ x : Fin K → Fin m × Fin (n + 1),
        (((localPanMix m' hε'_abs K).bind Kvec) x).toReal * f x ≤ (1 / 2 : ℝ) := by
    have hmix_bind : ∀ x : Fin K → Fin m × Fin (n + 1),
        (((localPanMix m' hε'_abs K).bind Kvec) x).toReal =
        ∑ σ : Fin m' → Bool, ((2 : ℝ) ^ m')⁻¹ *
          (iid (shiftedDist ω₀ (jointPMF (𝒟_σ σ))) K x).toReal := fun x ↦ by
      rw [bind_apply_toReal]
      simp_rw [localPanMix_apply_toReal, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      rw [← hK_pan σ, bind_apply_toReal, Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      rw [iid_apply, ENNReal.toReal_prod]
      simp_rw [localPan_apply_toReal]
      ring
    simp_rw [hmix_bind, Finset.sum_mul]
    rw [Finset.sum_comm]
    have hterm_le : ∀ σ : Fin m' → Bool,
        (∑ x : Fin K → Fin m × Fin (n + 1),
          ((2 : ℝ) ^ m')⁻¹ * (iid (shiftedDist ω₀ (jointPMF (𝒟_σ σ))) K x).toReal * f x) ≤
        ((2 : ℝ) ^ m')⁻¹ * (if σ ∈ Good then (5 / 12 : ℝ) else 1) := fun σ ↦ by
      have hfac : ∑ x : Fin K → Fin m × Fin (n + 1),
            ((2 : ℝ) ^ m')⁻¹ * (iid (shiftedDist ω₀ (jointPMF (𝒟_σ σ))) K x).toReal * f x =
          ((2 : ℝ) ^ m')⁻¹ * ∑ x : Fin K → Fin m × Fin (n + 1),
            (iid (shiftedDist ω₀ (jointPMF (𝒟_σ σ))) K x).toReal * f x := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hfac]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      by_cases hσ : σ ∈ Good
      · simp only [hσ, ite_true]
        refine hno_f (jointPMF (𝒟_σ σ)) fun θ ↦ ?_
        rw [haccC']
        exact (isQuantumSamplingTester_iff.mp htest).2 (𝒟_σ σ) _
          (isQuantumSamplingAccess_householder embG i₀ g₀ hembG0 (𝒟_σ σ) K θ)
          (panD_isFar hm_big hn i₀ hγ0 hε0 hε1 σ (Finset.mem_filter.mp hσ).2)
      · simp only [hσ, ite_false]
        calc ∑ x : Fin K → Fin m × Fin (n + 1),
              (iid (shiftedDist ω₀ (jointPMF (𝒟_σ σ))) K x).toReal * f x
            ≤ ∑ x : Fin K → Fin m × Fin (n + 1),
                (iid (shiftedDist ω₀ (jointPMF (𝒟_σ σ))) K x).toReal * 1 :=
              Finset.sum_le_sum fun x _ ↦
                mul_le_mul_of_nonneg_left (hf_bounds x).2 ENNReal.toReal_nonneg
          _ = 1 := by simp_rw [mul_one]; exact Cslib.Probability.PMF.sum_toReal _
    calc ∑ σ : Fin m' → Bool, ∑ x : Fin K → Fin m × Fin (n + 1),
          ((2 : ℝ) ^ m')⁻¹ * (iid (shiftedDist ω₀ (jointPMF (𝒟_σ σ))) K x).toReal * f x
        ≤ ∑ σ : Fin m' → Bool, ((2 : ℝ) ^ m')⁻¹ * (if σ ∈ Good then (5 / 12 : ℝ) else 1) :=
          Finset.sum_le_sum fun σ _ ↦ hterm_le σ
      _ ≤ ∑ σ : Fin m' → Bool,
            (((2 : ℝ) ^ m')⁻¹ * (5 / 12 : ℝ) +
              if σ ∈ Bad then ((2 : ℝ) ^ m')⁻¹ else 0) := by
          refine Finset.sum_le_sum fun σ _ ↦ ?_
          by_cases hσ : σ ∈ Good
          · have hnotB : σ ∉ Bad := by simp [Bad, hσ]
            simp [hσ, hnotB]
          · have hinB : σ ∈ Bad := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hσ⟩
            simp only [hσ, ite_false, hinB, ite_true, mul_one]
            linarith [show (0 : ℝ) ≤ ((2 : ℝ) ^ m')⁻¹ by positivity]
      _ = 5 / 12 + (Bad.card : ℝ) / (2 : ℝ) ^ m' := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
            Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat,
            ← Finset.sum_filter]
          have hflt : Finset.univ.filter (· ∈ Bad) = Bad := by ext σ; simp
          rw [hflt, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
          field_simp
      _ ≤ 1 / 2 := by linarith
  have hdist_ge : (1 / 12 : ℝ) ≤ dist (iid (uniformOfFintype (Fin m' × Bool)) K)
      (localPanMix m' hε'_abs K) := by
    have h1 : (1 / 12 : ℝ) ≤
        |(∑ x, (((iid (uniformOfFintype (Fin m' × Bool)) K).bind Kvec) x).toReal * f x) -
          ∑ x, (((localPanMix m' hε'_abs K).bind Kvec) x).toReal * f x| :=
      le_trans (by linarith) (le_abs_self _)
    exact h1.trans ((abs_sum_sub_le_dist _ _ f hf_bounds).trans (dist_bind_le _ _ Kvec))
  have hpan := dist_localPanMix_sq_le (m := m') hε'_abs K
  have hsq_ge : 4 * (1 / 12 : ℝ) ^ 2 ≤
      4 * dist (iid (uniformOfFintype (Fin m' × Bool)) K) (localPanMix m' hε'_abs K) ^ 2 := by
    gcongr
  have hexp_ge : (37 / 36 : ℝ) ≤ Real.exp ((K : ℝ) ^ 2 * ε' ^ 4 / (2 * (m' : ℝ))) := by linarith
  have hlog_le : Real.log (37 / 36 : ℝ) ≤ (K : ℝ) ^ 2 * ε' ^ 4 / (2 * (m' : ℝ)) := by
    rw [← Real.exp_le_exp, Real.exp_log (by norm_num)]; exact hexp_ge
  have hlog_ge : (1 / 37 : ℝ) ≤ Real.log (37 / 36 : ℝ) := by
    have h := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 37 / 36 by norm_num)
    linarith
  have hmul : (2 * (m' : ℝ)) / 37 ≤ (K : ℝ) ^ 2 * ε' ^ 4 := by
    have := (le_div_iff₀ (show (0 : ℝ) < 2 * (m' : ℝ) by positivity)).mp (hlog_ge.trans hlog_le)
    linarith
  have hm_le_3m' : (m : ℝ) ≤ 3 * (m' : ℝ) := by exact_mod_cast (by omega : m ≤ 3 * m')
  have hK_leR : (K : ℝ) ≤ 362 * (C.queries : ℝ) ^ 2 := by exact_mod_cast hK_le
  have hKsq : (K : ℝ) ^ 2 ≤ (362 * (C.queries : ℝ) ^ 2) ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) hK_leR 2
  have hm_le_pow4 : (m : ℝ) ≤ (600 * (C.queries : ℝ) * ε / (1 - γ)) ^ 4 := by
    have hstep1 : (2 / 111 : ℝ) * (m : ℝ) ≤
        (362 * (C.queries : ℝ) ^ 2) ^ 2 * ((9 / 2 : ℝ) * ε / (1 - γ)) ^ 4 := by
      have h1 : (2 / 111 : ℝ) * (m : ℝ) ≤ (2 * (m' : ℝ)) / 37 := by linarith
      have h2 : (K : ℝ) ^ 2 * ε' ^ 4 ≤
          (362 * (C.queries : ℝ) ^ 2) ^ 2 * ((9 / 2 : ℝ) * ε / (1 - γ)) ^ 4 := by
        have hε'_eq : ε' = (9 / 2 : ℝ) * ε / (1 - γ) := by dsimp [ε', δ]; ring
        rw [hε'_eq]; gcongr
      linarith
    have hcoeff : (111 / 2 : ℝ) *
          ((362 * (C.queries : ℝ) ^ 2) ^ 2 * ((9 / 2 : ℝ) * ε / (1 - γ)) ^ 4) ≤
        (600 * (C.queries : ℝ) * ε / (1 - γ)) ^ 4 := by
      have hnn : 0 ≤ ((C.queries : ℝ) * ε / (1 - γ)) ^ 4 := by positivity
      have heq1 : (111 / 2 : ℝ) *
            ((362 * (C.queries : ℝ) ^ 2) ^ 2 * ((9 / 2 : ℝ) * ε / (1 - γ)) ^ 4) =
          (111 / 2 * 362 ^ 2 * (9 / 2) ^ 4) * ((C.queries : ℝ) * ε / (1 - γ)) ^ 4 := by ring
      have heq2 : (600 * (C.queries : ℝ) * ε / (1 - γ)) ^ 4 =
          (600 ^ 4) * ((C.queries : ℝ) * ε / (1 - γ)) ^ 4 := by ring
      rw [heq1, heq2]
      exact mul_le_mul_of_nonneg_right (by norm_num) hnn
    linarith
  have hrpow : (m : ℝ) ^ (1 / 4 : ℝ) ≤ 600 * (C.queries : ℝ) * ε / (1 - γ) := by
    have h1 := Real.rpow_le_rpow hm_pos.le hm_le_pow4 (by norm_num : (0 : ℝ) ≤ 1 / 4)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at h1
    norm_num at h1; exact h1
  rw [div_le_iff₀ hε0]
  have hmul' := (le_div_iff₀ h1γ_pos).mp hrpow
  linarith

/-- **Theorem 4.4 (`thm: lower bound of Oracle B`)** of `arXiv:2608.00741`:
for any `m ≥ 2`, `n ≥ 1`, `γ ∈ (0, 1)`, `ε ∈ (0, (1 - γ) / 5]`, and finite garbage register `G`
with `m^2 + (n + 1) ≤ |G|`, every quantum sampling-access tester for `γ`-similar means with
proximity parameter `ε` makes $\Omega(m^{1/3} + (1 - \gamma) m^{1/4} / \epsilon)$ oracle queries,
specifically at least `(1 / 1200) * (m^(1/3) + (1 - γ) * m^(1/4) / ε)` queries. -/
theorem sampling_access_lower_bound {m n : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n)
    {G W : Type*} [Fintype G] [DecidableEq G] [Fintype W]
    (hG : m ^ 2 + (n + 1) ≤ Fintype.card G) {γ ε : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hε0 : 0 < ε) (hε1 : ε ≤ (1 - γ) / 5)
    (i₀ : Fin m) (g₀ : G) (C : QuantumOracleCircuit (Fin m × Fin (n + 1) × G) W)
    (acc : Finset ((Fin m × Fin (n + 1) × G) × OracleMode × W))
    (htest : IsQuantumSamplingTester γ ε i₀ g₀ C acc) :
    (1 / 1200 : ℝ) * ((m : ℝ) ^ (1 / 3 : ℝ) + (1 - γ) * (m : ℝ) ^ (1 / 4 : ℝ) / ε) ≤
      (C.queries : ℝ) := by
  have h1 := sampling_access_cube_root_lower_bound hm hn hG hγ0 hγ1 (by linarith) i₀ g₀ C acc
    htest
  have h2 := sampling_access_quarter_lower_bound hm hn (by omega) hγ0 hγ1 hε0 hε1 i₀ g₀ C acc htest
  have h2' : (1 / 600 : ℝ) * ((1 - γ) * (m : ℝ) ^ (1 / 4 : ℝ) / ε) ≤ (C.queries : ℝ) := by
    rw [show (1 / 600 : ℝ) * ((1 - γ) * (m : ℝ) ^ (1 / 4 : ℝ) / ε) =
      (1 / 600 : ℝ) * (1 - γ) * (m : ℝ) ^ (1 / 4 : ℝ) / ε by ring]
    exact h2
  have hnn1 : 0 ≤ (m : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg m) _
  have hnn2 : 0 ≤ (1 - γ) * (m : ℝ) ^ (1 / 4 : ℝ) / ε :=
    div_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg (Nat.cast_nonneg m) _)) hε0.le
  linarith

/-! ### Formalization Note Witness for Source Proof of Theorem 4.4 -/

/-- Witness for `## Formalization Notes`: the literal collection `D'` in the source proof of
Theorem 4.4 (`main.tex:567–568`), where every component `D'_i` puts mass `(1 + ε) / 2` on `0` and
`(1 - ε) / 2` on `n`, gives every `D'_i` the identical mean `((1 - ε) / 2) * n`, so `D'`
satisfies `HasSimilarMeans γ` and is NOT `ε`-far from `γ`-similar means. -/
theorem source_sampling_lower_bound_D'_has_similar_means {m n : ℕ}
    {γ ε : ℝ} (hγ0 : 0 ≤ γ) (hε0 : 0 < ε) (hε1 : ε < 1) :
    let 𝒟' : Fin m → PMF (Fin (n + 1)) := fun _ ↦
      convexCombPMF (PMF.pure 0) (PMF.pure (Fin.last n)) ((1 - ε) / 2)
        (by linarith) (by linarith)
    HasSimilarMeans γ 𝒟' ∧ ¬ IsFarFromSimilarMeans γ ε 𝒟' := by
  intro 𝒟'
  have hsim : HasSimilarMeans γ 𝒟' := by
    refine hasSimilarMeans_iff.mpr ⟨((1 - ε) / 2) * (n : ℝ), ((1 - ε) / 2) * (n : ℝ), le_rfl,
      by simp only [sub_self]; positivity, fun _ ↦ ?_⟩
    simp [𝒟', distMean_convexCombPMF, distMean_pure]
  refine ⟨hsim, fun hfar ↦ ?_⟩
  have hgt := (isFarFromSimilarMeans_iff.mp hfar) 𝒟' hsim
  simp only [l1Dist_self, Finset.sum_const_zero, mul_zero] at hgt
  linarith

end Papers.arxiv_2608_00741
