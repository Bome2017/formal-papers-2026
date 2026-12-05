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

public import CslibFrontier.Foundations.Quantum.Measurement
public import CslibFrontier.Foundations.Quantum.Bipartite
public import CslibFrontier.Probability.IID
public import Papers.arxiv_2608_00741.SimilarMeans
public import Papers.arxiv_2608_00741.UnitaryGadgets

import CslibFrontier.Foundations.Quantum.Measurement.Overlap
import CslibFrontier.Probability.PMF
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Quantum Oracle Access Models and Coherent Oracle Circuits

This module formalizes the quantum oracle models and coherent quantum query circuit framework for
Gao–Xu–Zheng–Li, *"Quantum Speedups for Testing Similar Means"* (`arXiv:2608.00741`):

- Definition 1.1 (`IsQuantumQueryAccess`): quantum query access oracle $O_A$ to a collection
  $\mathcal{D} = (D_1, \dots, D_m)$ over $\{0, \dots, n\}$.
- Definition 1.2 (`IsQuantumSamplingAccess`): quantum sampling access oracle $O_B$ to a collection
  $\mathcal{D} = (D_1, \dots, D_m)$.
- Purified quantum distribution oracle (`IsPurifiedOracle`) used in Lemmas 2.5, 3.3, and 4.3.
- Coherent quantum oracle circuits (`QuantumOracleCircuit`) with forward, inverse, and controlled
  oracle access (`oracleCall`), supporting both upper-bound algorithm constructions (via deferred
  measurement / sequential composition `exists_seq`, i.i.d. replication `exists_replicate`, and
  classical sampling `ofPMF`) and lower-bound hybrid arguments (`norm_run_sub_le`).

All results are proved unconditionally under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2608_00741

open scoped BigOperators ComplexConjugate
open Cslib.Quantum Cslib.Probability.PMF

/-! ### Quantum Distribution Access Models (Definitions 1.1, 1.2, and Purified Access) -/

/-- Purified quantum query access oracle for a single distribution `p : PMF ι` with garbage
register `G` and distinguished initial basis state `init : ι × G`
(used in Lemmas 2.5, 3.3, and 4.3 of `arXiv:2608.00741`). -/
def IsPurifiedOracle {ι G : Type*} [Fintype ι] [DecidableEq ι] [Fintype G] [DecidableEq G]
    (p : PMF ι) (init : ι × G)
    (U : EuclideanSpace ℂ (ι × G) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (ι × G)) : Prop :=
  ∃ φ : ι → EuclideanSpace ℂ G,
    (∀ j : ι, ‖φ j‖ = 1) ∧
    U (ket init) = ∑ j : ι, ((Real.sqrt (p j).toReal : ℝ) : ℂ) • prodState (ket j) (φ j)

/-- Unfolded characterization of `IsPurifiedOracle`. -/
theorem isPurifiedOracle_iff {ι G : Type*} [Fintype ι] [DecidableEq ι] [Fintype G] [DecidableEq G]
    {p : PMF ι} {init : ι × G}
    {U : EuclideanSpace ℂ (ι × G) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (ι × G)} :
    IsPurifiedOracle p init U ↔
      ∃ φ : ι → EuclideanSpace ℂ G,
        (∀ j : ι, ‖φ j‖ = 1) ∧
        U (ket init) = ∑ j : ι, ((Real.sqrt (p j).toReal : ℝ) : ℂ) • prodState (ket j) (φ j) := by
  rfl

/-- **Definition 1.1 (Quantum query access)** of `arXiv:2608.00741`:
a unitary $O_A$ on $\mathbb{C}^{[m]} \otimes \mathbb{C}^{\{0, \dots, n\}} \otimes \mathbb{C}^G$
satisfying
$O_A |i\rangle_1 |\vec{0}\rangle_{2,3} = |i\rangle_1 \sum_{j=0}^n \sqrt{D_i(j)} |j\rangle_2
|\varphi_{i,j}\rangle_3$ for every $i \in [m]$, with orthonormal garbage states
$\langle \varphi_{i,j} | \varphi_{i,l} \rangle = \delta_{jl}$. -/
def IsQuantumQueryAccess {m n : ℕ} {G : Type*} [Fintype G] [DecidableEq G]
    (𝒟 : Fin m → PMF (Fin (n + 1))) (g₀ : G)
    (O_A : EuclideanSpace ℂ (Fin m × Fin (n + 1) × G) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ (Fin m × Fin (n + 1) × G)) : Prop :=
  ∃ φ : Fin m → Fin (n + 1) → EuclideanSpace ℂ G,
    (∀ i j, ‖φ i j‖ = 1) ∧
    (∀ i j l, j ≠ l → inner ℂ (φ i j) (φ i l) = 0) ∧
    ∀ i : Fin m,
      O_A (ket (i, (0 : Fin (n + 1)), g₀)) =
        ∑ j : Fin (n + 1), ((Real.sqrt (𝒟 i j).toReal : ℝ) : ℂ) •
          prodState (ket i) (prodState (ket j) (φ i j))

/-- Unfolded characterization of `IsQuantumQueryAccess`. -/
theorem isQuantumQueryAccess_iff {m n : ℕ} {G : Type*} [Fintype G] [DecidableEq G]
    {𝒟 : Fin m → PMF (Fin (n + 1))} {g₀ : G}
    {O_A : EuclideanSpace ℂ (Fin m × Fin (n + 1) × G) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ (Fin m × Fin (n + 1) × G)} :
    IsQuantumQueryAccess 𝒟 g₀ O_A ↔
      ∃ φ : Fin m → Fin (n + 1) → EuclideanSpace ℂ G,
        (∀ i j, ‖φ i j‖ = 1) ∧
        (∀ i j l, j ≠ l → inner ℂ (φ i j) (φ i l) = 0) ∧
        ∀ i : Fin m,
          O_A (ket (i, (0 : Fin (n + 1)), g₀)) =
            ∑ j : Fin (n + 1), ((Real.sqrt (𝒟 i j).toReal : ℝ) : ℂ) •
              prodState (ket i) (prodState (ket j) (φ i j)) := by
  rfl

/-- **Definition 1.2 (Quantum sampling access)** of `arXiv:2608.00741`:
a unitary $O_B$ on $\mathbb{C}^{[m]} \otimes \mathbb{C}^{\{0, \dots, n\}} \otimes \mathbb{C}^G$
satisfying
$O_B |\vec{0}\rangle_1 |\vec{0}\rangle_{2,3} = \sum_{i=1}^m \frac{1}{\sqrt{m}} |i\rangle_1
\sum_{j=0}^n \sqrt{D_i(j)} |j\rangle_2 |\varphi_{i,j}\rangle_3$, with orthonormal garbage states
$\langle \varphi_{i,j} | \varphi_{i,l} \rangle = \delta_{jl}$. -/
def IsQuantumSamplingAccess {m n : ℕ} {G : Type*} [Fintype G] [DecidableEq G]
    (𝒟 : Fin m → PMF (Fin (n + 1))) (i₀ : Fin m) (g₀ : G)
    (O_B : EuclideanSpace ℂ (Fin m × Fin (n + 1) × G) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ (Fin m × Fin (n + 1) × G)) : Prop :=
  ∃ φ : Fin m → Fin (n + 1) → EuclideanSpace ℂ G,
    (∀ i j, ‖φ i j‖ = 1) ∧
    (∀ i j l, j ≠ l → inner ℂ (φ i j) (φ i l) = 0) ∧
    O_B (ket (i₀, (0 : Fin (n + 1)), g₀)) =
      ∑ i : Fin m, ((1 / Real.sqrt (m : ℝ) : ℝ) : ℂ) •
        ∑ j : Fin (n + 1), ((Real.sqrt (𝒟 i j).toReal : ℝ) : ℂ) •
          prodState (ket i) (prodState (ket j) (φ i j))

/-- Unfolded characterization of `IsQuantumSamplingAccess`. -/
theorem isQuantumSamplingAccess_iff {m n : ℕ} {G : Type*} [Fintype G] [DecidableEq G]
    {𝒟 : Fin m → PMF (Fin (n + 1))} {i₀ : Fin m} {g₀ : G}
    {O_B : EuclideanSpace ℂ (Fin m × Fin (n + 1) × G) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ (Fin m × Fin (n + 1) × G)} :
    IsQuantumSamplingAccess 𝒟 i₀ g₀ O_B ↔
      ∃ φ : Fin m → Fin (n + 1) → EuclideanSpace ℂ G,
        (∀ i j, ‖φ i j‖ = 1) ∧
        (∀ i j l, j ≠ l → inner ℂ (φ i j) (φ i l) = 0) ∧
        O_B (ket (i₀, (0 : Fin (n + 1)), g₀)) =
          ∑ i : Fin m, ((1 / Real.sqrt (m : ℝ) : ℝ) : ℂ) •
            ∑ j : Fin (n + 1), ((Real.sqrt (𝒟 i j).toReal : ℝ) : ℂ) •
              prodState (ket i) (prodState (ket j) (φ i j)) := by
  rfl

/-- Measuring register 2 of `O_A |i, 0, g₀⟩` yields the distribution `𝒟 i`. -/
theorem measure_quantumQueryAccess_reg2 {m n : ℕ} {G : Type*} [Fintype G] [DecidableEq G]
    {𝒟 : Fin m → PMF (Fin (n + 1))} {g₀ : G}
    {O_A : EuclideanSpace ℂ (Fin m × Fin (n + 1) × G) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ (Fin m × Fin (n + 1) × G)}
    (hO : IsQuantumQueryAccess 𝒟 g₀ O_A) (i : Fin m) :
    have hnorm : ‖O_A (ket (i, (0 : Fin (n + 1)), g₀))‖ = 1 := by
      rw [LinearIsometryEquiv.norm_map, norm_ket]
    (Cslib.Quantum.measure (O_A (ket (i, (0 : Fin (n + 1)), g₀))) hnorm).map
      (fun p ↦ p.2.1) = 𝒟 i := by
  classical
  obtain ⟨φ, hφ_norm, _, hOA⟩ := hO
  intro hnorm
  ext j
  rw [PMF.map_apply, tsum_fintype]
  have hcoeff : ∀ (i' : Fin m) (j' : Fin (n + 1)) (g : G),
      (O_A (ket (i, (0 : Fin (n + 1)), g₀))).ofLp (i', j', g) =
      if i' = i then ((Real.sqrt (𝒟 i j').toReal : ℝ) : ℂ) * (φ i j').ofLp g else 0 := by
    intro i' j' g
    rw [hOA, ofLp_sum]
    rw [Finset.sum_eq_single j']
    · simp only [ofLp_smul, prodState_apply, ket_apply, ite_true, one_mul]
      by_cases hi : i' = i <;> simp [hi]
    · intro k _ hkj
      simp [prodState_apply, ket_apply, hkj.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hstep1 : ∑ p : Fin m × Fin (n + 1) × G,
        (if j = p.2.1 then Cslib.Quantum.measure (O_A (ket (i, (0 : Fin (n + 1)), g₀))) hnorm p
         else 0) =
      ∑ g : G, ENNReal.ofReal
        (‖((Real.sqrt (𝒟 i j).toReal : ℝ) : ℂ) * (φ i j).ofLp g‖ ^ 2) := by
    rw [Fintype.sum_prod_type, Finset.sum_eq_single i]
    · rw [Fintype.sum_prod_type, Finset.sum_eq_single j]
      · refine Finset.sum_congr rfl fun g _ ↦ ?_
        simp [Cslib.Quantum.measure_apply, hcoeff]
      · intro j' _ hj'
        apply Finset.sum_eq_zero
        intro g _
        simp [hj'.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro i' _ hi'
      apply Finset.sum_eq_zero
      intro p _
      by_cases hj : j = p.1
      · simp [hj, Cslib.Quantum.measure_apply, hcoeff, hi']
      · simp [hj]
    · intro h; exact absurd (Finset.mem_univ _) h
  calc _ = ∑ g : G, ENNReal.ofReal
          (‖((Real.sqrt (𝒟 i j).toReal : ℝ) : ℂ) * (φ i j).ofLp g‖ ^ 2) := by
        convert hstep1 using 2
        split_ifs <;> rfl
    _ = ENNReal.ofReal (∑ g : G, (𝒟 i j).toReal * ‖(φ i j).ofLp g‖ ^ 2) := by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun g _ ↦ sq_nonneg _)]
        congr 1
        refine Finset.sum_congr rfl fun g _ ↦ ?_
        rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
          sq_abs, Real.sq_sqrt ENNReal.toReal_nonneg]
    _ = ENNReal.ofReal (𝒟 i j).toReal := by
        rw [← Finset.mul_sum]
        have h1 : ∑ g : G, ‖(φ i j).ofLp g‖ ^ 2 = 1 := by
          have hnm := hφ_norm i j
          rw [EuclideanSpace.norm_eq] at hnm
          have hsq := congrArg (· ^ 2) hnm
          rwa [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), one_pow] at hsq
        rw [h1, mul_one]
    _ = 𝒟 i j := ENNReal.ofReal_toReal (PMF.apply_ne_top (𝒟 i) j)

/-- Existence of a canonical purified oracle for any distribution `p : PMF ι`. -/
theorem exists_purifiedOracle {ι G : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype G] [DecidableEq G] (p : PMF ι) (init : ι × G) :
    ∃ U : EuclideanSpace ℂ (ι × G) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (ι × G),
      IsPurifiedOracle p init U := by
  let ψ : EuclideanSpace ℂ (ι × G) :=
    ∑ j : ι, ((Real.sqrt (p j).toReal : ℝ) : ℂ) • prodState (ket j) (ket init.2)
  have hψ_norm : ‖ψ‖ = 1 := by
    have hcoord : ∀ a : ι, ∀ g : G,
        ψ.ofLp (a, g) = if g = init.2 then ((Real.sqrt (p a).toReal : ℝ) : ℂ) else 0 := by
      intro a g
      simp only [ψ, ofLp_sum]
      rw [Finset.sum_eq_single a]
      · simp only [ofLp_smul, prodState_apply, ket_apply, ite_true, one_mul]
        by_cases hg : g = init.2 <;> simp [hg]
      · intro j _ hja
        simp [prodState_apply, ket_apply, hja.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [EuclideanSpace.norm_eq]
    have hsum : ∑ x : ι × G, ‖ψ.ofLp x‖ ^ 2 = 1 := by
      rw [Fintype.sum_prod_type]
      calc ∑ a : ι, ∑ g : G, ‖ψ.ofLp (a, g)‖ ^ 2
          = ∑ a : ι, (p a).toReal := by
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [Finset.sum_eq_single init.2]
            · simp [hcoord, Real.sq_sqrt ENNReal.toReal_nonneg]
            · intro g _ hg; simp [hcoord, hg]
            · intro h; exact absurd (Finset.mem_univ _) h
        _ = 1 := Cslib.Probability.PMF.sum_toReal p
    rw [hsum, Real.sqrt_one]
  obtain ⟨U, hU⟩ := exists_unitary_map_unit (ket init) ψ (norm_ket init) hψ_norm
  exact ⟨U, fun _ ↦ ket init.2, fun _ ↦ norm_ket init.2, hU⟩

/-- Existence of a quantum query access oracle `O_A` for any collection `𝒟` when
`G = Fin (n + 1)`. -/
theorem exists_quantumQueryAccess {m n : ℕ} (𝒟 : Fin m → PMF (Fin (n + 1))) :
    ∃ O_A : EuclideanSpace ℂ (Fin m × Fin (n + 1) × Fin (n + 1)) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ (Fin m × Fin (n + 1) × Fin (n + 1)),
      IsQuantumQueryAccess 𝒟 (0 : Fin (n + 1)) O_A := by
  have hslice : ∀ i : Fin m,
      ∃ U : EuclideanSpace ℂ (Fin (n + 1) × Fin (n + 1)) ≃ₗᵢ[ℂ]
        EuclideanSpace ℂ (Fin (n + 1) × Fin (n + 1)),
        U (ket ((0 : Fin (n + 1)), (0 : Fin (n + 1)))) =
          ∑ j : Fin (n + 1), ((Real.sqrt (𝒟 i j).toReal : ℝ) : ℂ) •
            prodState (ket j) (ket j) := by
    intro i
    let ψ : EuclideanSpace ℂ (Fin (n + 1) × Fin (n + 1)) :=
      ∑ j : Fin (n + 1), ((Real.sqrt (𝒟 i j).toReal : ℝ) : ℂ) • prodState (ket j) (ket j)
    have hψ : ‖ψ‖ = 1 := by
      have hcoord : ∀ j g : Fin (n + 1),
          ψ.ofLp (j, g) = if g = j then ((Real.sqrt (𝒟 i j).toReal : ℝ) : ℂ) else 0 := by
        intro j g
        simp only [ψ, ofLp_sum]
        rw [Finset.sum_eq_single j]
        · simp only [ofLp_smul, prodState_apply, ket_apply, ite_true, one_mul]
          by_cases hg : g = j <;> simp [hg]
        · intro k _ hkj; simp [prodState_apply, ket_apply, hkj.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [EuclideanSpace.norm_eq]
      have hsum : ∑ p : Fin (n + 1) × Fin (n + 1), ‖ψ.ofLp p‖ ^ 2 = 1 := by
        rw [Fintype.sum_prod_type]
        calc ∑ j : Fin (n + 1), ∑ g : Fin (n + 1), ‖ψ.ofLp (j, g)‖ ^ 2
            = ∑ j : Fin (n + 1), (𝒟 i j).toReal := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [Finset.sum_eq_single j]
              · simp [hcoord, Real.sq_sqrt ENNReal.toReal_nonneg]
              · intro g _ hg; simp [hcoord, hg]
              · intro h; exact absurd (Finset.mem_univ _) h
          _ = 1 := Cslib.Probability.PMF.sum_toReal (𝒟 i)
      rw [hsum, Real.sqrt_one]
    exact exists_unitary_map_unit (ket (0, 0)) ψ (norm_ket _) hψ
  choose U hU using hslice
  refine ⟨ctrlUnitary U, fun _ j ↦ ket j, fun _ j ↦ norm_ket j, ?_, fun i ↦ ?_⟩
  · intro _ j l hjl
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    change ∑ k : Fin (n + 1), (ket l).ofLp k * star ((ket j).ofLp k) = 0
    apply Finset.sum_eq_zero
    intro k _
    by_cases h1 : k = l
    · subst h1; simp [ket_apply, hjl.symm]
    · simp [ket_apply, h1]
  · rw [← prodState_ket, ctrlUnitary_prodState_ket, hU i]
    ext ⟨i', j', g⟩
    simp only [prodState_apply, ofLp_sum, ofLp_smul]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by ring

/-- Existence of a quantum sampling access oracle `O_B` for any collection `𝒟` (with `m > 0`) when
`G = Fin (n + 1)`. -/
theorem exists_quantumSamplingAccess {m n : ℕ} [NeZero m] (𝒟 : Fin m → PMF (Fin (n + 1))) :
    ∃ O_B : EuclideanSpace ℂ (Fin m × Fin (n + 1) × Fin (n + 1)) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ (Fin m × Fin (n + 1) × Fin (n + 1)),
      IsQuantumSamplingAccess 𝒟 (0 : Fin m) (0 : Fin (n + 1)) O_B := by
  let ψ : EuclideanSpace ℂ (Fin m × Fin (n + 1) × Fin (n + 1)) :=
    ∑ i : Fin m, ((1 / Real.sqrt (m : ℝ) : ℝ) : ℂ) •
      ∑ j : Fin (n + 1), ((Real.sqrt (𝒟 i j).toReal : ℝ) : ℂ) •
        prodState (ket i) (prodState (ket j) (ket j))
  have hm : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  have hψ : ‖ψ‖ = 1 := by
    have hcoord : ∀ (i : Fin m) (j g : Fin (n + 1)),
        ψ.ofLp (i, j, g) =
          if g = j then ((1 / Real.sqrt (m : ℝ) : ℝ) : ℂ) * ((Real.sqrt (𝒟 i j).toReal : ℝ) : ℂ)
          else 0 := by
      intro i j g
      simp only [ψ, ofLp_sum, ofLp_smul]
      rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single j]
        · simp only [prodState_apply, ket_apply, ite_true, one_mul]
          by_cases hg : g = j <;> simp [hg]
        · intro k _ hkj; simp [prodState_apply, ket_apply, hkj.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro i' _ hi'
        have hz : ∑ k : Fin (n + 1), ((Real.sqrt (𝒟 i' k).toReal : ℝ) : ℂ) *
            ((prodState (ket i') (prodState (ket k) (ket k))).ofLp (i, j, g)) = 0 :=
          Finset.sum_eq_zero fun k _ ↦ by simp [prodState_apply, ket_apply, hi'.symm]
        rw [hz, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [EuclideanSpace.norm_eq]
    have hsum : ∑ p : Fin m × Fin (n + 1) × Fin (n + 1), ‖ψ.ofLp p‖ ^ 2 = 1 := by
      rw [Fintype.sum_prod_type]
      calc ∑ i : Fin m, ∑ p : Fin (n + 1) × Fin (n + 1), ‖ψ.ofLp (i, p)‖ ^ 2
          = ∑ i : Fin m, (1 / (m : ℝ)) * ∑ j : Fin (n + 1), (𝒟 i j).toReal := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Fintype.sum_prod_type, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Finset.sum_eq_single j]
            · simp only [hcoord, ite_true, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
                sq_abs, div_pow, one_pow, Real.sq_sqrt hm.le, Real.sq_sqrt ENNReal.toReal_nonneg]
            · intro g _ hg; simp [hcoord, hg]
            · intro h; exact absurd (Finset.mem_univ _) h
        _ = ∑ _i : Fin m, (1 / (m : ℝ)) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Cslib.Probability.PMF.sum_toReal (𝒟 i), mul_one]
        _ = 1 := by simp [hm.ne']
    rw [hsum, Real.sqrt_one]
  obtain ⟨U, hU⟩ := exists_unitary_map_unit (ket (0, 0, 0)) ψ (norm_ket _) hψ
  refine ⟨U, fun _ j ↦ ket j, fun _ j ↦ norm_ket j, ?_, hU⟩
  intro _ j l hjl
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  change ∑ k : Fin (n + 1), (ket l).ofLp k * star ((ket j).ofLp k) = 0
  apply Finset.sum_eq_zero
  intro k _
  by_cases h1 : k = l
  · subst h1; simp [ket_apply, hjl.symm]
  · simp [ket_apply, h1]

/-! ### Coherent Quantum Oracle Circuits (`QuantumOracleCircuit`) -/

/-- Oracle query mode control tag supporting controlled forward and inverse oracle calls:
`id` applies identity, `fwd` applies $O$, and `inv` applies $O^\dagger$. -/
inductive OracleMode : Type
  | id
  | fwd
  | inv
  deriving DecidableEq, Repr

instance instFintypeOracleMode : Fintype OracleMode where
  elems := {OracleMode.id, OracleMode.fwd, OracleMode.inv}
  complete := fun x ↦ by cases x <;> simp

/-- Controlled forward/inverse oracle gate on `S × OracleMode × W`:
applies `I` when mode is `id`, `U` when mode is `fwd`, and `U.symm` when mode is `inv`. -/
noncomputable def oracleCall {S W : Type*} [Fintype S] [Fintype W]
    (U : EuclideanSpace ℂ S ≃ₗᵢ[ℂ] EuclideanSpace ℂ S) :
    EuclideanSpace ℂ (S × OracleMode × W) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (S × OracleMode × W) :=
  let e : (S × OracleMode × W) ≃ ((OracleMode × W) × S) :=
    { toFun := fun ⟨s, m, w⟩ ↦ ((m, w), s)
      invFun := fun ⟨⟨m, w⟩, s⟩ ↦ (s, m, w)
      left_inv := fun ⟨_, _, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
  let body : (OracleMode × W) → (EuclideanSpace ℂ S ≃ₗᵢ[ℂ] EuclideanSpace ℂ S) := fun ⟨m, _⟩ ↦
    match m with
    | .id => LinearIsometryEquiv.refl ℂ _
    | .fwd => U
    | .inv => U.symm
  (reindexUnitary e).trans ((ctrlUnitary body).trans (reindexUnitary e.symm))

/-- Action of `oracleCall U` on a product state `ψ ⊗ |m, w⟩`. -/
theorem oracleCall_prodState_ket {S W : Type*} [Fintype S] [Fintype W] [DecidableEq W]
    (U : EuclideanSpace ℂ S ≃ₗᵢ[ℂ] EuclideanSpace ℂ S)
    (ψ : EuclideanSpace ℂ S) (m : OracleMode) (w : W) :
    oracleCall U (prodState ψ (ket (m, w))) =
      prodState (match m with | .id => ψ | .fwd => U ψ | .inv => U.symm ψ) (ket (m, w)) := by
  ext ⟨s, m', w'⟩
  unfold oracleCall
  simp only [LinearIsometryEquiv.trans_apply, reindexUnitary_apply, prodState_apply]
  have h1 : reindexUnitary
      { toFun := fun ⟨s, m, w⟩ ↦ ((m, w), s)
        invFun := fun ⟨⟨m, w⟩, s⟩ ↦ (s, m, w)
        left_inv := fun ⟨_, _, _⟩ ↦ rfl
        right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
      (prodState ψ (ket (m, w))) = prodState (ket (m, w)) ψ := by
    ext ⟨⟨a, b⟩, c⟩
    simp [reindexUnitary_apply, prodState_apply, mul_comm]
  rw [h1, ctrlUnitary_prodState_ket]
  simp only [prodState_apply, ket_apply]
  by_cases hmw : (m', w') = (m, w)
  · rcases Prod.mk.inj hmw with ⟨rfl, rfl⟩
    cases m' <;> simp
  · simp [hmw]

/-- Operator-norm continuity of `oracleCall`: if `‖U φ - V φ‖ ≤ η * ‖φ‖` for all `φ`,
then `‖oracleCall U ψ - oracleCall V ψ‖ ≤ η * ‖ψ‖` for all `ψ`. -/
theorem norm_oracleCall_sub_le {S W : Type*} [Fintype S] [Fintype W]
    {U V : EuclideanSpace ℂ S ≃ₗᵢ[ℂ] EuclideanSpace ℂ S} {η : ℝ} (hη : 0 ≤ η)
    (hUV : ∀ φ : EuclideanSpace ℂ S, ‖U φ - V φ‖ ≤ η * ‖φ‖)
    (ψ : EuclideanSpace ℂ (S × OracleMode × W)) :
    ‖oracleCall U ψ - oracleCall V ψ‖ ≤ η * ‖ψ‖ := by
  have hUV_symm : ∀ φ : EuclideanSpace ℂ S, ‖U.symm φ - V.symm φ‖ ≤ η * ‖φ‖ := fun φ ↦ by
    calc ‖U.symm φ - V.symm φ‖
        = ‖U (U.symm φ - V.symm φ)‖ := (U.norm_map _).symm
      _ = ‖V (V.symm φ) - U (V.symm φ)‖ := by rw [map_sub, U.apply_symm_apply, V.apply_symm_apply]
      _ = ‖U (V.symm φ) - V (V.symm φ)‖ := norm_sub_rev _ _
      _ ≤ η * ‖V.symm φ‖ := hUV (V.symm φ)
      _ = η * ‖φ‖ := by rw [V.symm.norm_map]
  let e : (S × OracleMode × W) ≃ ((OracleMode × W) × S) :=
    { toFun := fun ⟨s, m, w⟩ ↦ ((m, w), s)
      invFun := fun ⟨⟨m, w⟩, s⟩ ↦ (s, m, w)
      left_inv := fun ⟨_, _, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
  set ψ' : EuclideanSpace ℂ ((OracleMode × W) × S) := reindexUnitary e ψ
  let fU : (OracleMode × W) → (EuclideanSpace ℂ S ≃ₗᵢ[ℂ] EuclideanSpace ℂ S) :=
    fun p ↦ match p.1 with | .id => LinearIsometryEquiv.refl ℂ _ | .fwd => U | .inv => U.symm
  let fV : (OracleMode × W) → (EuclideanSpace ℂ S ≃ₗᵢ[ℂ] EuclideanSpace ℂ S) :=
    fun p ↦ match p.1 with | .id => LinearIsometryEquiv.refl ℂ _ | .fwd => V | .inv => V.symm
  have hnorm_eq : ‖oracleCall U ψ - oracleCall V ψ‖ =
      ‖ctrlUnitary fU ψ' - ctrlUnitary fV ψ'‖ := by
    have hmap := (reindexUnitary e.symm).norm_map (ctrlUnitary fU ψ' - ctrlUnitary fV ψ')
    rw [map_sub] at hmap
    exact hmap
  rw [hnorm_eq]
  have hsq : ‖ctrlUnitary fU ψ' - ctrlUnitary fV ψ'‖ ^ 2 ≤ (η * ‖ψ'‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq]
    conv_lhs => rw [Fintype.sum_prod_type]
    conv_rhs => rw [Fintype.sum_prod_type, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro p _
    have hLHS : ∑ s : S, ‖(ctrlUnitary fU ψ' - ctrlUnitary fV ψ').ofLp (p, s)‖ ^ 2 =
        ‖fU p (condState p ψ') - fV p (condState p ψ')‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      have hcoord : (ctrlUnitary fU ψ' - ctrlUnitary fV ψ').ofLp (p, s) =
          (fU p (condState p ψ') - fV p (condState p ψ')).ofLp s := by
        rw [← condState_apply, map_sub, condState_ctrlUnitary, condState_ctrlUnitary]
      rw [hcoord]
    have hRHS : ∑ s : S, ‖ψ'.ofLp (p, s)‖ ^ 2 = ‖condState p ψ'‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      simp [condState_apply]
    rw [hLHS, hRHS]
    rcases p with ⟨m, w⟩
    cases m with
    | id =>
      simp only [fU, fV, LinearIsometryEquiv.coe_refl, id_eq, sub_self, norm_zero, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      exact mul_nonneg (sq_nonneg η) (sq_nonneg _)
    | fwd =>
      have h1 := hUV (condState (.fwd, w) ψ')
      have h2 := mul_self_le_mul_self (norm_nonneg _) h1
      simpa [fU, fV, sq, mul_assoc, mul_left_comm, mul_comm] using h2
    | inv =>
      have h1 := hUV_symm (condState (.inv, w) ψ')
      have h2 := mul_self_le_mul_self (norm_nonneg _) h1
      simpa [fU, fV, sq, mul_assoc, mul_left_comm, mul_comm] using h2
  have hnorm_ψ' : ‖ψ'‖ = ‖ψ‖ := (reindexUnitary e).norm_map ψ
  rw [hnorm_ψ'] at hsq
  nlinarith [norm_nonneg (ctrlUnitary fU ψ' - ctrlUnitary fV ψ'), mul_nonneg hη (norm_nonneg ψ)]

/-- A coherent quantum oracle circuit making `queries` calls to an oracle unitary `U` on `S`
(including forward, inverse, and controlled calls via `oracleCall U`) with workspace `W`. -/
structure QuantumOracleCircuit (S W : Type*) [Fintype S] [Fintype W] where
  /-- Number of oracle queries to `oracleCall U`. -/
  queries : ℕ
  /-- Normalized initial state. -/
  init : EuclideanSpace ℂ (S × OracleMode × W)
  /-- Unit norm of the initial state. -/
  init_norm : ‖init‖ = 1
  /-- Oracle-independent unitary applied before each oracle query `k`. -/
  step : Fin queries →
    (EuclideanSpace ℂ (S × OracleMode × W) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (S × OracleMode × W))
  /-- Final oracle-independent unitary applied after the last query. -/
  final : EuclideanSpace ℂ (S × OracleMode × W) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (S × OracleMode × W)

/-- Execute the first `t ≤ C.queries` oracle steps of a `QuantumOracleCircuit`. -/
noncomputable def QuantumOracleCircuit.runPrefix {S W : Type*} [Fintype S] [Fintype W]
    (C : QuantumOracleCircuit S W)
    (U : EuclideanSpace ℂ S ≃ₗᵢ[ℂ] EuclideanSpace ℂ S) :
    (t : ℕ) → t ≤ C.queries → EuclideanSpace ℂ (S × OracleMode × W)
  | 0, _ => C.init
  | t + 1, ht =>
      oracleCall U (C.step ⟨t, ht⟩ (C.runPrefix U t (Nat.le_of_succ_le ht)))

/-- Base case of `QuantumOracleCircuit.runPrefix`. -/
@[simp]
theorem QuantumOracleCircuit.runPrefix_zero {S W : Type*} [Fintype S] [Fintype W]
    (C : QuantumOracleCircuit S W) (U : EuclideanSpace ℂ S ≃ₗᵢ[ℂ] EuclideanSpace ℂ S)
    (h : 0 ≤ C.queries) :
    C.runPrefix U 0 h = C.init := by
  rfl

/-- Step case of `QuantumOracleCircuit.runPrefix`. -/
theorem QuantumOracleCircuit.runPrefix_succ {S W : Type*} [Fintype S] [Fintype W]
    (C : QuantumOracleCircuit S W) (U : EuclideanSpace ℂ S ≃ₗᵢ[ℂ] EuclideanSpace ℂ S)
    (t : ℕ) (ht : t + 1 ≤ C.queries) :
    C.runPrefix U (t + 1) ht =
      oracleCall U (C.step ⟨t, ht⟩ (C.runPrefix U t (Nat.le_of_succ_le ht))) := by
  rfl

/-- Congruence for `runPrefix` when two step counts are equal. -/
theorem QuantumOracleCircuit.runPrefix_congr {S W : Type*} [Fintype S] [Fintype W]
    (C : QuantumOracleCircuit S W) (U : EuclideanSpace ℂ S ≃ₗᵢ[ℂ] EuclideanSpace ℂ S)
    {t₁ t₂ : ℕ} (h : t₁ = t₂) (h₁ : t₁ ≤ C.queries) (h₂ : t₂ ≤ C.queries) :
    C.runPrefix U t₁ h₁ = C.runPrefix U t₂ h₂ := by
  subst h; rfl

/-- Final quantum state produced by running `C` with oracle `U`. -/
noncomputable def QuantumOracleCircuit.run {S W : Type*} [Fintype S] [Fintype W]
    (C : QuantumOracleCircuit S W)
    (U : EuclideanSpace ℂ S ≃ₗᵢ[ℂ] EuclideanSpace ℂ S) :
    EuclideanSpace ℂ (S × OracleMode × W) :=
  C.final (C.runPrefix U C.queries le_rfl)

/-- Unfolding formula for `QuantumOracleCircuit.run`. -/
theorem QuantumOracleCircuit.run_eq {S W : Type*} [Fintype S] [Fintype W]
    (C : QuantumOracleCircuit S W) (U : EuclideanSpace ℂ S ≃ₗᵢ[ℂ] EuclideanSpace ℂ S) :
    C.run U = C.final (C.runPrefix U C.queries le_rfl) := by
  rfl

/-- Every intermediate state of `C.runPrefix U` has norm 1. -/
theorem QuantumOracleCircuit.norm_runPrefix {S W : Type*} [Fintype S] [Fintype W]
    (C : QuantumOracleCircuit S W) (U : EuclideanSpace ℂ S ≃ₗᵢ[ℂ] EuclideanSpace ℂ S)
    (t : ℕ) (ht : t ≤ C.queries) :
    ‖C.runPrefix U t ht‖ = 1 := by
  induction t with
  | zero => exact C.init_norm
  | succ t ih =>
    simp only [QuantumOracleCircuit.runPrefix, LinearIsometryEquiv.norm_map]
    exact ih (Nat.le_of_succ_le ht)

/-- The final state `C.run U` has norm 1. -/
theorem QuantumOracleCircuit.norm_run {S W : Type*} [Fintype S] [Fintype W]
    (C : QuantumOracleCircuit S W) (U : EuclideanSpace ℂ S ≃ₗᵢ[ℂ] EuclideanSpace ℂ S) :
    ‖C.run U‖ = 1 := by
  simp only [QuantumOracleCircuit.run, LinearIsometryEquiv.norm_map]
  exact C.norm_runPrefix U C.queries le_rfl

/-- Computational-basis measurement distribution of `C` on oracle `U`. -/
noncomputable def QuantumOracleCircuit.outputDist {S W : Type*} [Fintype S] [Fintype W]
    (C : QuantumOracleCircuit S W) (U : EuclideanSpace ℂ S ≃ₗᵢ[ℂ] EuclideanSpace ℂ S) :
    PMF (S × OracleMode × W) :=
  Cslib.Quantum.measure (C.run U) (C.norm_run U)

/-- Pointwise mass formula for `QuantumOracleCircuit.outputDist`. -/
theorem QuantumOracleCircuit.outputDist_apply {S W : Type*} [Fintype S] [Fintype W]
    (C : QuantumOracleCircuit S W) (U : EuclideanSpace ℂ S ≃ₗᵢ[ℂ] EuclideanSpace ℂ S)
    (x : S × OracleMode × W) :
    C.outputDist U x = ENNReal.ofReal (‖(C.run U).ofLp x‖ ^ 2) := by
  exact Cslib.Quantum.measure_apply (C.run U) (C.norm_run U) x

/-- Acceptance probability of a decision circuit with accepting outcome set `acc`. -/
noncomputable def QuantumOracleCircuit.acceptProb {S W : Type*} [Fintype S] [Fintype W]
    (C : QuantumOracleCircuit S W) (acc : Finset (S × OracleMode × W))
    (U : EuclideanSpace ℂ S ≃ₗᵢ[ℂ] EuclideanSpace ℂ S) : ℝ :=
  Cslib.Quantum.measureProb (C.run U) acc

/-- Expansion of `QuantumOracleCircuit.acceptProb` in terms of `outputDist`. -/
theorem QuantumOracleCircuit.acceptProb_eq_sum {S W : Type*} [Fintype S] [Fintype W]
    (C : QuantumOracleCircuit S W) (acc : Finset (S × OracleMode × W))
    (U : EuclideanSpace ℂ S ≃ₗᵢ[ℂ] EuclideanSpace ℂ S) :
    C.acceptProb acc U = ∑ x ∈ acc, ‖(C.run U).ofLp x‖ ^ 2 := by
  rfl

/-- **Quantum Hybrid Lemma for `QuantumOracleCircuit`**: if `‖U φ - V φ‖ ≤ η * ‖φ‖` for all `φ`,
then `‖C.run U - C.run V‖ ≤ C.queries * η`. -/
theorem QuantumOracleCircuit.norm_run_sub_le {S W : Type*} [Fintype S] [Fintype W]
    (C : QuantumOracleCircuit S W)
    {U V : EuclideanSpace ℂ S ≃ₗᵢ[ℂ] EuclideanSpace ℂ S} {η : ℝ} (hη : 0 ≤ η)
    (hUV : ∀ φ : EuclideanSpace ℂ S, ‖U φ - V φ‖ ≤ η * ‖φ‖) :
    ‖C.run U - C.run V‖ ≤ (C.queries : ℝ) * η := by
  have hpref : ∀ (t : ℕ) (ht : t ≤ C.queries),
      ‖C.runPrefix U t ht - C.runPrefix V t ht‖ ≤ (t : ℝ) * η := by
    intro t
    induction t with
    | zero => intro _; simp [QuantumOracleCircuit.runPrefix]
    | succ t ih =>
      intro ht
      simp only [QuantumOracleCircuit.runPrefix]
      set ψU := C.step ⟨t, ht⟩ (C.runPrefix U t (Nat.le_of_succ_le ht))
      set ψV := C.step ⟨t, ht⟩ (C.runPrefix V t (Nat.le_of_succ_le ht))
      calc ‖oracleCall U ψU - oracleCall V ψV‖
          = ‖(oracleCall U ψU - oracleCall V ψU) + (oracleCall V ψU - oracleCall V ψV)‖ := by
            congr 1; abel
        _ ≤ ‖oracleCall U ψU - oracleCall V ψU‖ + ‖oracleCall V ψU - oracleCall V ψV‖ :=
            norm_add_le _ _
        _ ≤ η * ‖ψU‖ + ‖ψU - ψV‖ := by
            gcongr
            · exact norm_oracleCall_sub_le hη hUV ψU
            · rw [← map_sub, (oracleCall V).norm_map]
        _ = η + ‖C.runPrefix U t (Nat.le_of_succ_le ht) -
              C.runPrefix V t (Nat.le_of_succ_le ht)‖ := by
            have h1 : ‖ψU‖ = 1 := by
              simp only [ψU, LinearIsometryEquiv.norm_map]
              exact C.norm_runPrefix U t (Nat.le_of_succ_le ht)
            have h2 : ‖ψU - ψV‖ = ‖C.runPrefix U t (Nat.le_of_succ_le ht) -
                C.runPrefix V t (Nat.le_of_succ_le ht)‖ := by
              simp only [ψU, ψV, ← map_sub, LinearIsometryEquiv.norm_map]
            rw [h1, mul_one, h2]
        _ ≤ η + (t : ℝ) * η := by linarith [ih (Nat.le_of_succ_le ht)]
        _ = ((t + 1 : ℕ) : ℝ) * η := by push_cast; ring
  calc ‖C.run U - C.run V‖
      = ‖C.final (C.runPrefix U C.queries le_rfl - C.runPrefix V C.queries le_rfl)‖ := by
        simp only [QuantumOracleCircuit.run, map_sub]
    _ = ‖C.runPrefix U C.queries le_rfl - C.runPrefix V C.queries le_rfl‖ :=
        C.final.norm_map _
    _ ≤ (C.queries : ℝ) * η := hpref C.queries le_rfl

/-- Acceptance probability perturbation under oracle perturbation:
`|C.acceptProb acc U - C.acceptProb acc V| ≤ C.queries * η`. -/
theorem QuantumOracleCircuit.abs_acceptProb_sub_le {S W : Type*} [Fintype S] [Fintype W]
    (C : QuantumOracleCircuit S W) (acc : Finset (S × OracleMode × W))
    {U V : EuclideanSpace ℂ S ≃ₗᵢ[ℂ] EuclideanSpace ℂ S} {η : ℝ} (hη : 0 ≤ η)
    (hUV : ∀ φ : EuclideanSpace ℂ S, ‖U φ - V φ‖ ≤ η * ‖φ‖) :
    |C.acceptProb acc U - C.acceptProb acc V| ≤ (C.queries : ℝ) * η :=
  (Cslib.Quantum.abs_measureProb_sub_le_norm_sub (C.norm_run U) (C.norm_run V) acc).trans
    (C.norm_run_sub_le hη hUV)

/-! ### Circuit Combinators: Classical Sampling, Deferred Measurement, and Replication -/

/-- A 0-query quantum circuit sampling from any finite distribution `p : PMF R`. -/
noncomputable def QuantumOracleCircuit.ofPMF {S R : Type*} [Fintype S] [DecidableEq S]
    [Fintype R] [DecidableEq R] (s₀ : S) (p : PMF R) :
    QuantumOracleCircuit S R where
  queries := 0
  init := ∑ r : R, ((Real.sqrt (p r).toReal : ℝ) : ℂ) • ket (s₀, OracleMode.id, r)
  init_norm := by
    have hcoord : ∀ s m r,
        (∑ r' : R, ((Real.sqrt (p r').toReal : ℝ) : ℂ) •
          ket (s₀, OracleMode.id, r')).ofLp (s, m, r) =
        if s = s₀ ∧ m = OracleMode.id then ((Real.sqrt (p r).toReal : ℝ) : ℂ) else 0 := by
      intro s m r
      rw [ofLp_sum, Finset.sum_eq_single r]
      · simp only [ofLp_smul, ket_apply, Prod.mk.injEq, and_true]
        by_cases h : s = s₀ ∧ m = OracleMode.id <;> simp [h]
      · intro r' _ hr'
        simp [ket_apply, hr'.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [EuclideanSpace.norm_eq]
    have hsum : ∑ x : S × OracleMode × R,
        ‖(∑ r' : R, ((Real.sqrt (p r').toReal : ℝ) : ℂ) •
          ket (s₀, OracleMode.id, r')).ofLp x‖ ^ 2 = 1 := by
      rw [Fintype.sum_prod_type, Finset.sum_eq_single s₀]
      · rw [Fintype.sum_prod_type, Finset.sum_eq_single OracleMode.id]
        · calc ∑ r : R, ‖(∑ r' : R, ((Real.sqrt (p r').toReal : ℝ) : ℂ) •
                ket (s₀, OracleMode.id, r')).ofLp (s₀, OracleMode.id, r)‖ ^ 2
              = ∑ r : R, (p r).toReal := by
                refine Finset.sum_congr rfl fun r _ ↦ ?_
                rw [hcoord]
                simp [Real.sq_sqrt ENNReal.toReal_nonneg]
            _ = 1 := Cslib.Probability.PMF.sum_toReal p
        · intro m _ hm
          apply Finset.sum_eq_zero
          intro r _; rw [hcoord]; simp [hm]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro s _ hs
        apply Finset.sum_eq_zero
        intro p' _; rw [hcoord]; simp [hs]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum, Real.sqrt_one]
  step := fun k ↦ k.elim0
  final := LinearIsometryEquiv.refl ℂ _

/-- `QuantumOracleCircuit.ofPMF s₀ p` uses 0 oracle queries. -/
theorem QuantumOracleCircuit.queries_ofPMF {S R : Type*} [Fintype S] [DecidableEq S]
    [Fintype R] [DecidableEq R] (s₀ : S) (p : PMF R) :
    (QuantumOracleCircuit.ofPMF s₀ p).queries = 0 := by
  rfl

/-- Pointwise output distribution formula for `QuantumOracleCircuit.ofPMF s₀ p`. -/
theorem QuantumOracleCircuit.outputDist_ofPMF_apply {S R : Type*} [Fintype S] [DecidableEq S]
    [Fintype R] [DecidableEq R] (s₀ : S) (p : PMF R)
    (U : EuclideanSpace ℂ S ≃ₗᵢ[ℂ] EuclideanSpace ℂ S) (s : S) (m : OracleMode) (r : R) :
    (QuantumOracleCircuit.ofPMF s₀ p).outputDist U (s, m, r) =
      if s = s₀ ∧ m = OracleMode.id then p r else 0 := by
  have hrun : (QuantumOracleCircuit.ofPMF s₀ p).run U =
      ∑ r' : R, ((Real.sqrt (p r').toReal : ℝ) : ℂ) • ket (s₀, OracleMode.id, r') := rfl
  have hcoord : ((QuantumOracleCircuit.ofPMF s₀ p).run U).ofLp (s, m, r) =
      if s = s₀ ∧ m = OracleMode.id then ((Real.sqrt (p r).toReal : ℝ) : ℂ) else 0 := by
    rw [hrun, ofLp_sum, Finset.sum_eq_single r]
    · simp only [ofLp_smul, ket_apply, Prod.mk.injEq, and_true]
      by_cases h : s = s₀ ∧ m = OracleMode.id <;> simp [h]
    · intro r' _ hr'; simp [ket_apply, hr'.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [QuantumOracleCircuit.outputDist_apply, hcoord]
  by_cases h : s = s₀ ∧ m = OracleMode.id
  · simp [h, Real.sq_sqrt ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (PMF.apply_ne_top p r)]
  · simp [h]

/-- The output distribution of `QuantumOracleCircuit.ofPMF s₀ p` projected onto `R` equals `p`. -/
theorem QuantumOracleCircuit.outputDist_ofPMF {S R : Type*} [Fintype S] [DecidableEq S]
    [Fintype R] [DecidableEq R] (s₀ : S) (p : PMF R)
    (U : EuclideanSpace ℂ S ≃ₗᵢ[ℂ] EuclideanSpace ℂ S) :
    ((QuantumOracleCircuit.ofPMF s₀ p).outputDist U).map (fun x ↦ x.2.2) = p := by
  classical
  ext r
  rw [PMF.map_apply, tsum_fintype]
  have hrun : (QuantumOracleCircuit.ofPMF s₀ p).run U =
      ∑ r' : R, ((Real.sqrt (p r').toReal : ℝ) : ℂ) • ket (s₀, OracleMode.id, r') := rfl
  have hcoord : ∀ s m r',
      ((QuantumOracleCircuit.ofPMF s₀ p).run U).ofLp (s, m, r') =
      if s = s₀ ∧ m = OracleMode.id then ((Real.sqrt (p r').toReal : ℝ) : ℂ) else 0 := by
    intro s m r'
    rw [hrun, ofLp_sum, Finset.sum_eq_single r']
    · simp only [ofLp_smul, ket_apply, Prod.mk.injEq, and_true]
      by_cases h : s = s₀ ∧ m = OracleMode.id <;> simp [h]
    · intro r'' _ hr''
      simp [ket_apply, hr''.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [Fintype.sum_prod_type, Finset.sum_eq_single s₀]
  · rw [Fintype.sum_prod_type, Finset.sum_eq_single OracleMode.id]
    · rw [Finset.sum_eq_single r]
      · simp [QuantumOracleCircuit.outputDist, Cslib.Quantum.measure_apply, hcoord,
          Real.sq_sqrt ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (PMF.apply_ne_top p r)]
      · intro r' _ hr'; simp [hr'.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro m _ hm
      apply Finset.sum_eq_zero
      intro r' _
      by_cases hr : r = r'
      · simp [hr, QuantumOracleCircuit.outputDist, Cslib.Quantum.measure_apply, hcoord, hm]
      · simp [hr]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro s _ hs
    apply Finset.sum_eq_zero
    intro x _
    by_cases hr : r = x.2
    · simp [hr, QuantumOracleCircuit.outputDist, Cslib.Quantum.measure_apply, hcoord, hs]
    · simp [hr]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **Principle of Deferred Measurement (Sequential Composition)**:
given a circuit `C₁` (using `T₁` queries) and a family of circuits `C₂ x₁` (each using `T₂`
queries) indexed by the measurement outcome `x₁` of `C₁`, there exists a single coherent
`QuantumOracleCircuit` using `T₁ + T₂` queries whose joint output distribution equals
measuring `C₁` to get `x₁` and then running `C₂ x₁`. -/
theorem QuantumOracleCircuit.exists_seq {S W₁ W₂ : Type*}
    [Fintype S] [Fintype W₁] [Fintype W₂] [Nonempty S] [Nonempty W₂]
    (C₁ : QuantumOracleCircuit S W₁) (T₂ : ℕ)
    (C₂ : (S × OracleMode × W₁) → QuantumOracleCircuit S W₂)
    (hT₂ : ∀ x₁, (C₂ x₁).queries = T₂) :
    ∃ (C : QuantumOracleCircuit S (W₁ × (S × OracleMode × W₂)))
      (out : S × OracleMode × (W₁ × (S × OracleMode × W₂)) →
        (S × OracleMode × W₁) × (S × OracleMode × W₂)),
      C.queries = C₁.queries + T₂ ∧
      ∀ U : EuclideanSpace ℂ S ≃ₗᵢ[ℂ] EuclideanSpace ℂ S,
        (C.outputDist U).map out =
          (C₁.outputDist U).bind fun x₁ ↦ ((C₂ x₁).outputDist U).map fun x₂ ↦ (x₁, x₂) := by
  classical
  let A := S × OracleMode × W₁
  let B := S × OracleMode × W₂
  let Wseq := W₁ × B
  let eA : (S × OracleMode × Wseq) ≃ (A × B) :=
    { toFun := fun ⟨s, m, w₁, b⟩ ↦ ((s, m, w₁), b)
      invFun := fun ⟨⟨s, m, w₁⟩, b⟩ ↦ (s, m, w₁, b)
      left_inv := fun ⟨_, _, _, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _, _⟩, _⟩ ↦ rfl }
  let eSwap : (S × OracleMode × Wseq) ≃ (A × B) :=
    { toFun := fun ⟨s, m, w₁, s', m', w₂⟩ ↦ ((s', m', w₁), (s, m, w₂))
      invFun := fun ⟨⟨s', m', w₁⟩, ⟨s, m, w₂⟩⟩ ↦ (s, m, w₁, s', m', w₂)
      left_inv := fun ⟨_, _, _, _, _, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _, _⟩, ⟨_, _, _⟩⟩ ↦ rfl }
  let b₀ : B := (Classical.arbitrary S, OracleMode.id, Classical.arbitrary W₂)
  have hprep : ∀ x₁ : A, ∃ P : EuclideanSpace ℂ B ≃ₗᵢ[ℂ] EuclideanSpace ℂ B,
      P (ket b₀) = (C₂ x₁).init :=
    fun x₁ ↦ exists_unitary_map_unit (ket b₀) (C₂ x₁).init (norm_ket b₀) (C₂ x₁).init_norm
  choose prep hprep using hprep
  let liftA (V : EuclideanSpace ℂ A ≃ₗᵢ[ℂ] EuclideanSpace ℂ A) :
      EuclideanSpace ℂ (S × OracleMode × Wseq) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (S × OracleMode × Wseq) :=
    (reindexUnitary eA).trans
      ((tensorUnitary V (LinearIsometryEquiv.refl ℂ _)).trans (reindexUnitary eA.symm))
  let liftB (V : A → (EuclideanSpace ℂ B ≃ₗᵢ[ℂ] EuclideanSpace ℂ B)) :
      EuclideanSpace ℂ (S × OracleMode × Wseq) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (S × OracleMode × Wseq) :=
    (reindexUnitary eSwap).trans ((ctrlUnitary V).trans (reindexUnitary eSwap.symm))
  let Vmid : EuclideanSpace ℂ (S × OracleMode × Wseq) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ (S × OracleMode × Wseq) :=
    (liftA C₁.final).trans
      ((reindexUnitary eA).trans
        ((ctrlUnitary prep).trans (reindexUnitary eSwap.symm)))
  let stepFn : Fin (C₁.queries + T₂) →
      (EuclideanSpace ℂ (S × OracleMode × Wseq) ≃ₗᵢ[ℂ]
        EuclideanSpace ℂ (S × OracleMode × Wseq)) := fun k ↦
    if h : k.1 < C₁.queries then
      liftA (C₁.step ⟨k.1, h⟩)
    else
      let j : ℕ := k.1 - C₁.queries
      have hj : j < T₂ := by omega
      let Vj : EuclideanSpace ℂ (S × OracleMode × Wseq) ≃ₗᵢ[ℂ]
          EuclideanSpace ℂ (S × OracleMode × Wseq) :=
        liftB fun x₁ ↦ (C₂ x₁).step ⟨j, (hT₂ x₁).symm ▸ hj⟩
      if k.1 = C₁.queries then Vmid.trans Vj else Vj
  let finalFn : EuclideanSpace ℂ (S × OracleMode × Wseq) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ (S × OracleMode × Wseq) :=
    if T₂ = 0 then
      Vmid.trans (liftB fun x₁ ↦ (C₂ x₁).final)
    else
      liftB fun x₁ ↦ (C₂ x₁).final
  let C : QuantumOracleCircuit S Wseq :=
    { queries := C₁.queries + T₂
      init := reindexUnitary eA.symm (prodState C₁.init (ket b₀))
      init_norm := by
        rw [LinearIsometryEquiv.norm_map, norm_prodState, C₁.init_norm, norm_ket, mul_one]
      step := stepFn
      final := finalFn }
  refine ⟨C, eSwap, rfl, fun U ↦ ?_⟩
  have horacleA : ∀ ψ : EuclideanSpace ℂ A, ∀ φ : EuclideanSpace ℂ B,
      oracleCall U (reindexUnitary eA.symm (prodState ψ φ)) =
        reindexUnitary eA.symm (prodState (oracleCall U ψ) φ) := by
    intro ψ φ
    have hbasis : ∀ (s : S) (m : OracleMode) (w₁ : W₁) (b : B),
        oracleCall U (reindexUnitary eA.symm (prodState (ket (s, m, w₁)) (ket b))) =
          reindexUnitary eA.symm (prodState (oracleCall U (ket (s, m, w₁))) (ket b)) := by
      intro s m w₁ b
      have hL : reindexUnitary eA.symm (prodState (ket (s, m, w₁)) (ket b)) =
          prodState (ket s) (ket (m, (w₁, b))) := by
        rw [prodState_ket, reindexUnitary_ket, prodState_ket]; rfl
      have hR1 : ket (s, m, w₁) = prodState (ket s) (ket (m, w₁)) := (prodState_ket _ _).symm
      rw [hL, oracleCall_prodState_ket, hR1, oracleCall_prodState_ket]
      ext ⟨s', m', w₁', b'⟩
      simp only [reindexUnitary_apply, prodState_apply, ket_apply, eA, Equiv.symm_symm,
        Equiv.coe_fn_mk, A, B, Wseq, Prod.mk.injEq]
      by_cases hb : b' = b <;> by_cases hw : w₁' = w₁ <;> by_cases hm : m' = m <;>
        simp [hb, hw, hm]
    calc oracleCall U (reindexUnitary eA.symm (prodState ψ φ))
        = oracleCall U (reindexUnitary eA.symm
            (prodState (∑ p : A, ψ.ofLp p • ket p) (∑ b : B, φ.ofLp b • ket b))) := by
          rw [sum_smul_ket ψ, sum_smul_ket φ]
      _ = ∑ p : A, ψ.ofLp p • ∑ b : B, φ.ofLp b •
            oracleCall U (reindexUnitary eA.symm (prodState (ket p) (ket b))) := by
          rw [prodState_sum_left]
          simp only [prodState_sum_right, prodState_smul_left, prodState_smul_right,
            map_sum, map_smul, Finset.smul_sum]
          refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
          exact smul_comm (φ.ofLp b) (ψ.ofLp p) _
      _ = ∑ p : A, ψ.ofLp p • ∑ b : B, φ.ofLp b •
            reindexUnitary eA.symm (prodState (oracleCall U (ket p)) (ket b)) := by
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          congr 1
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          congr 1
          exact hbasis p.1 p.2.1 p.2.2 b
      _ = reindexUnitary eA.symm
            (prodState (oracleCall U (∑ p : A, ψ.ofLp p • ket p)) (∑ b : B, φ.ofLp b • ket b)) := by
          rw [map_sum, prodState_sum_left]
          simp only [map_smul, prodState_sum_right, prodState_smul_left, prodState_smul_right,
            map_sum, Finset.smul_sum]
          refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
          exact smul_comm (ψ.ofLp p) (φ.ofLp b) _
      _ = reindexUnitary eA.symm (prodState (oracleCall U ψ) φ) := by
          rw [sum_smul_ket ψ, sum_smul_ket φ]
  have horacleB : ∀ (x₁ : A) (φ : EuclideanSpace ℂ B),
      oracleCall U (reindexUnitary eSwap.symm (prodState (ket x₁) φ)) =
        reindexUnitary eSwap.symm (prodState (ket x₁) (oracleCall U φ)) := by
    intro ⟨s', m', w₁⟩ φ
    have hbasis : ∀ (s : S) (m : OracleMode) (w₂ : W₂),
        oracleCall U (reindexUnitary eSwap.symm (prodState (ket (s', m', w₁)) (ket (s, m, w₂)))) =
          reindexUnitary eSwap.symm
            (prodState (ket (s', m', w₁)) (oracleCall U (ket (s, m, w₂)))) := by
      intro s m w₂
      have hL : reindexUnitary eSwap.symm (prodState (ket (s', m', w₁)) (ket (s, m, w₂))) =
          prodState (ket s) (ket (m, (w₁, s', m', w₂))) := by
        rw [prodState_ket, reindexUnitary_ket, prodState_ket]; rfl
      have hR1 : ket (s, m, w₂) = prodState (ket s) (ket (m, w₂)) := (prodState_ket _ _).symm
      rw [hL, oracleCall_prodState_ket, hR1, oracleCall_prodState_ket]
      ext ⟨s₁, m₁, w₁', s'₁, m'₁, w₂'⟩
      simp only [reindexUnitary_apply, prodState_apply, ket_apply, eSwap, Equiv.symm_symm,
        Equiv.coe_fn_mk, A, B, Wseq, Prod.mk.injEq]
      by_cases h1 : s'₁ = s' <;> by_cases h2 : m'₁ = m' <;> by_cases h3 : w₁' = w₁ <;>
        by_cases h4 : m₁ = m <;> by_cases h5 : w₂' = w₂ <;> simp [h1, h2, h3, h4, h5]
    rw [← sum_smul_ket φ]
    simp only [prodState_sum_right, prodState_smul_right, map_sum, map_smul]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    congr 1
    exact hbasis p.1 p.2.1 p.2.2
  have hliftB_apply : ∀ (V : A → (EuclideanSpace ℂ B ≃ₗᵢ[ℂ] EuclideanSpace ℂ B)) (x₁ : A)
      (φ : EuclideanSpace ℂ B),
      liftB V (reindexUnitary eSwap.symm (prodState (ket x₁) φ)) =
        reindexUnitary eSwap.symm (prodState (ket x₁) (V x₁ φ)) := by
    intro V x₁ φ
    simp only [liftB, LinearIsometryEquiv.trans_apply]
    have hinv : reindexUnitary eSwap (reindexUnitary eSwap.symm (prodState (ket x₁) φ)) =
        prodState (ket x₁) φ := by
      ext p; simp [reindexUnitary_apply]
    rw [hinv, ctrlUnitary_prodState_ket]
  have hstage1 : ∀ (t : ℕ) (ht : t ≤ C₁.queries),
      C.runPrefix U t (ht.trans (Nat.le_add_right _ _)) =
        reindexUnitary eA.symm (prodState (C₁.runPrefix U t ht) (ket b₀)) := by
    intro t
    induction t with
    | zero => intro _; rfl
    | succ t ih =>
      intro ht
      simp only [QuantumOracleCircuit.runPrefix]
      rw [ih (Nat.le_of_succ_le ht)]
      have hlt : t < C₁.queries := ht
      have hstep : C.step ⟨t, ht.trans (Nat.le_add_right _ _)⟩ = liftA (C₁.step ⟨t, hlt⟩) := by
        simp [C, stepFn, hlt]
      rw [hstep]
      have hinv : reindexUnitary eA
          (reindexUnitary eA.symm (prodState (C₁.runPrefix U t (Nat.le_of_succ_le ht)) (ket b₀))) =
          prodState (C₁.runPrefix U t (Nat.le_of_succ_le ht)) (ket b₀) := by
        ext p; simp [reindexUnitary_apply]
      have hlift : liftA (C₁.step ⟨t, hlt⟩)
          (reindexUnitary eA.symm (prodState (C₁.runPrefix U t (Nat.le_of_succ_le ht)) (ket b₀))) =
          reindexUnitary eA.symm
            (prodState (C₁.step ⟨t, hlt⟩ (C₁.runPrefix U t (Nat.le_of_succ_le ht))) (ket b₀)) := by
        simp only [liftA, LinearIsometryEquiv.trans_apply, hinv, tensorUnitary_prodState,
          LinearIsometryEquiv.coe_refl, id_eq]
      rw [hlift, horacleA]
  have hmid : Vmid (C.runPrefix U C₁.queries (Nat.le_add_right _ _)) =
      ∑ x₁ : A, (C₁.run U).ofLp x₁ •
        reindexUnitary eSwap.symm (prodState (ket x₁) (C₂ x₁).init) := by
    rw [hstage1 C₁.queries le_rfl]
    have hinv1 : reindexUnitary eA
        (reindexUnitary eA.symm (prodState (C₁.runPrefix U C₁.queries le_rfl) (ket b₀))) =
        prodState (C₁.runPrefix U C₁.queries le_rfl) (ket b₀) := by
      ext p; simp [reindexUnitary_apply]
    have hinv2 : reindexUnitary eA
        (reindexUnitary eA.symm (prodState (C₁.run U) (ket b₀))) =
        prodState (C₁.run U) (ket b₀) := by
      ext p; simp [reindexUnitary_apply]
    simp only [Vmid, liftA, LinearIsometryEquiv.trans_apply, hinv1, tensorUnitary_prodState,
      LinearIsometryEquiv.coe_refl, id_eq]
    change reindexUnitary eSwap.symm (ctrlUnitary prep
      (reindexUnitary eA (reindexUnitary eA.symm (prodState (C₁.run U) (ket b₀))))) = _
    rw [hinv2]
    conv_lhs => rw [← sum_smul_ket (C₁.run U)]
    simp only [prodState_sum_left, prodState_smul_left, map_sum, map_smul,
      ctrlUnitary_prodState_ket, hprep]
    rfl
  have hstage2 : ∀ (j : ℕ) (hj : j ≤ T₂), 1 ≤ j →
      C.runPrefix U (C₁.queries + j) (Nat.add_le_add_left hj C₁.queries) =
        ∑ x₁ : A, (C₁.run U).ofLp x₁ •
          reindexUnitary eSwap.symm
            (prodState (ket x₁) ((C₂ x₁).runPrefix U j ((hT₂ x₁).symm ▸ hj))) := by
    intro j
    induction j with
    | zero => intro _ h; omega
    | succ j ih =>
      intro hj _
      simp only [QuantumOracleCircuit.runPrefix]
      have hadd : ∀ a b : ℕ, a.add b = a + b := fun _ _ ↦ rfl
      simp only [hadd]
      by_cases hj0 : j = 0
      · subst hj0
        simp only [Nat.add_zero]
        have hstep : C.step ⟨C₁.queries, Nat.add_le_add_left hj C₁.queries⟩ =
            Vmid.trans (liftB fun x₁ ↦ (C₂ x₁).step ⟨0, (hT₂ x₁).symm ▸ hj⟩) := by
          simp [C, stepFn]
        rw [hstep, LinearIsometryEquiv.trans_apply, hmid]
        simp only [map_sum, map_smul, hliftB_apply, horacleB]
        rfl
      · have hj1 : 1 ≤ j := Nat.pos_of_ne_zero hj0
        rw [ih (Nat.le_of_succ_le hj) hj1]
        have hstep : C.step ⟨C₁.queries + j, Nat.add_le_add_left hj C₁.queries⟩ =
            liftB fun x₁ ↦ (C₂ x₁).step ⟨j, (hT₂ x₁).symm ▸ hj⟩ := by
          have hnotlt : ¬ (C₁.queries + j < C₁.queries) := by omega
          have hsub : C₁.queries + j - C₁.queries = j := by omega
          simp [C, stepFn, hnotlt, hsub, hj0]
        rw [hstep]
        simp only [map_sum, map_smul, hliftB_apply, horacleB]
  have hfinal : C.run U =
      ∑ x₁ : A, (C₁.run U).ofLp x₁ •
        reindexUnitary eSwap.symm (prodState (ket x₁) ((C₂ x₁).run U)) := by
    by_cases hT : T₂ = 0
    · subst hT
      have hfin : C.final = Vmid.trans (liftB fun x₁ ↦ (C₂ x₁).final) := by simp [C, finalFn]
      simp only [QuantumOracleCircuit.run, hfin, LinearIsometryEquiv.trans_apply]
      have hq : C.runPrefix U C.queries le_rfl = C.runPrefix U C₁.queries (Nat.le_add_right _ _) :=
        C.runPrefix_congr U (by simp [C]) _ _
      rw [hq, hmid]
      simp only [map_sum, map_smul, hliftB_apply]
      refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
      congr 3
      congr 1
      exact (C₂ x₁).runPrefix_congr U (hT₂ x₁).symm (Nat.zero_le _) le_rfl
    · have hfin : C.final = liftB fun x₁ ↦ (C₂ x₁).final := by simp [C, finalFn, hT]
      simp only [QuantumOracleCircuit.run, hfin]
      have h1 : 1 ≤ T₂ := Nat.pos_of_ne_zero hT
      rw [hstage2 T₂ le_rfl h1]
      simp only [map_sum, map_smul, hliftB_apply]
      refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
      congr 3
      congr 1
      exact (C₂ x₁).runPrefix_congr U (hT₂ x₁).symm ((hT₂ x₁).symm ▸ le_rfl) le_rfl
  ext ⟨x₁, x₂⟩
  rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single (eSwap.symm (x₁, x₂))]
  · simp only [Equiv.apply_symm_apply, ite_true, QuantumOracleCircuit.outputDist,
      Cslib.Quantum.measure_apply, PMF.bind_apply, tsum_fintype]
    rw [Finset.sum_eq_single x₁]
    · rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single x₂]
      · simp only [ite_true, Cslib.Quantum.measure_apply]
        have hcoord : (C.run U).ofLp (eSwap.symm (x₁, x₂)) =
            (C₁.run U).ofLp x₁ * ((C₂ x₁).run U).ofLp x₂ := by
          rw [hfinal, ofLp_sum, Finset.sum_eq_single x₁]
          · simp [reindexUnitary_apply, prodState_apply, ket_apply]
          · intro y _ hy
            simp [reindexUnitary_apply, prodState_apply, ket_apply, hy.symm]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hcoord, norm_mul, mul_pow, ENNReal.ofReal_mul (sq_nonneg _)]
      · intro y₂ _ hy₂; simp [hy₂.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro y₁ _ hy₁
      have hz : ((Cslib.Quantum.measure ((C₂ y₁).run U) ((C₂ y₁).norm_run U)).map
          fun x ↦ (y₁, x)) (x₁, x₂) = 0 := by
        rw [PMF.map_apply, tsum_fintype]
        apply Finset.sum_eq_zero
        intro z _
        simp [hy₁.symm]
      rw [hz, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro z _ hz
    have hne : (x₁, x₂) ≠ eSwap z := by
      intro h; apply hz; rw [h, Equiv.symm_apply_apply]
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- I.i.d. replication of a `QuantumOracleCircuit`: running `C` independently `k` times uses
`k * C.queries` queries and produces the product distribution `iid (C.outputDist U) k`. -/
theorem QuantumOracleCircuit.exists_replicate {S W : Type}
    [Fintype S] [Fintype W] [Nonempty S]
    (C : QuantumOracleCircuit S W) (k : ℕ) :
    ∃ (W' : Type) (_ : Fintype W') (Ck : QuantumOracleCircuit S W')
      (out : S × OracleMode × W' → (Fin k → S × OracleMode × W)),
      Ck.queries = k * C.queries ∧
      ∀ U : EuclideanSpace ℂ S ≃ₗᵢ[ℂ] EuclideanSpace ℂ S,
        (Ck.outputDist U).map out = Cslib.Probability.PMF.iid (C.outputDist U) k := by
  classical
  induction k with
  | zero =>
    refine ⟨Unit, inferInstance,
      QuantumOracleCircuit.ofPMF (Classical.arbitrary S) (PMF.pure ()),
      fun _ i ↦ i.elim0, by simp [QuantumOracleCircuit.ofPMF], fun U ↦ ?_⟩
    ext f
    have hf : f = fun i : Fin 0 ↦ i.elim0 := funext fun i ↦ i.elim0
    subst hf
    rw [Cslib.Probability.PMF.iid_apply, Fin.prod_univ_zero, PMF.map_apply, tsum_fintype]
    simp only [ite_true]
    simpa [tsum_fintype] using
      ((QuantumOracleCircuit.ofPMF (Classical.arbitrary S) (PMF.pure ())).outputDist U).tsum_coe
  | succ k ih =>
    rcases ih with ⟨W', hF', Ck, outk, hqk, houtk⟩
    let _ : Fintype W' := hF'
    have hne' : Nonempty W' := by
      by_contra h
      have h0 : ‖Ck.init‖ = 0 := by
        rw [EuclideanSpace.norm_eq]
        have : IsEmpty (S × OracleMode × W') := ⟨fun ⟨_, _, w⟩ ↦ h ⟨w⟩⟩
        simp
      linarith [Ck.init_norm]
    obtain ⟨Csucc, outsucc, hqsucc, houtsucc⟩ :=
      QuantumOracleCircuit.exists_seq C (k * C.queries) (fun _ ↦ Ck) (fun _ ↦ hqk)
    refine ⟨W × (S × OracleMode × W'), inferInstance, Csucc,
      fun z ↦ (Fin.cons (outsucc z).1 (outk (outsucc z).2) : Fin (k + 1) → S × OracleMode × W),
      by rw [hqsucc]; ring, fun U ↦ ?_⟩
    have hmap : (Csucc.outputDist U).map
          (fun z ↦ (Fin.cons (outsucc z).1 (outk (outsucc z).2) :
            Fin (k + 1) → S × OracleMode × W)) =
        ((Csucc.outputDist U).map outsucc).map
          (fun p ↦ (Fin.cons p.1 (outk p.2) : Fin (k + 1) → S × OracleMode × W)) := by
      rw [PMF.map_comp]; rfl
    rw [hmap, houtsucc U, PMF.map_bind]
    ext f
    simp only [PMF.bind_apply, PMF.map_comp, PMF.map_apply, Function.comp_apply, tsum_fintype]
    rw [Cslib.Probability.PMF.iid_apply]
    have hsplit : ∏ i : Fin (k + 1), C.outputDist U (f i) =
        C.outputDist U (f 0) * ∏ i : Fin k, C.outputDist U (f i.succ) := Fin.prod_univ_succ _
    rw [hsplit, Finset.sum_eq_single (f 0)]
    · congr 1
      have htail := congrArg (fun μ : PMF (Fin k → S × OracleMode × W) ↦ μ (Fin.tail f)) (houtk U)
      rw [Cslib.Probability.PMF.iid_apply] at htail
      rw [show (∏ i : Fin k, C.outputDist U (f i.succ)) = ∏ i : Fin k, C.outputDist U (Fin.tail f i)
        from rfl, ← htail, PMF.map_apply, tsum_fintype]
      refine Finset.sum_congr rfl fun x₂ _ ↦ ?_
      have hiff : f = Fin.cons (f 0) (outk x₂) ↔ Fin.tail f = outk x₂ := by
        constructor
        · intro h; funext i; have := congrFun h i.succ; simpa [Fin.tail] using this
        · intro h; funext i; refine Fin.cases ?_ ?_ i
          · simp
          · intro j; have := congrFun h j; simpa [Fin.tail] using this
      by_cases h1 : f = Fin.cons (f 0) (outk x₂)
      · have h2 : Fin.tail f = outk x₂ := hiff.mp h1
        simp only [eq_true h1, eq_true h2, ite_true]
      · have h2 : Fin.tail f ≠ outk x₂ := fun hc ↦ h1 (hiff.mpr hc)
        simp only [eq_false h1, eq_false h2, ite_false]
    · intro x₁ _ hx₁
      rw [Finset.sum_eq_zero, mul_zero]
      intro x₂ _
      have hne : f ≠ Fin.cons x₁ (outk x₂) := by
        intro h; apply hx₁; have := congrFun h 0; simpa using this.symm
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h

/-! ### Decision Problem Interfaces (Query, Sampling, and Uniformity Testing) -/

/-- A quantum query-access tester for $\gamma$-similar means with proximity parameter $\epsilon$:
accepts with probability $\ge 2/3$ on every collection with $\gamma$-similar means and rejects
with probability $\ge 2/3$ (accepts with probability $\le 1/3$) on every collection $\epsilon$-far
from $\gamma$-similar means, for every valid quantum query access oracle $O_A$. -/
def IsQuantumQueryTester {m n : ℕ} {G W : Type*} [Fintype G] [DecidableEq G]
    [Fintype W] (γ ε : ℝ) (g₀ : G)
    (C : QuantumOracleCircuit (Fin m × Fin (n + 1) × G) W)
    (acc : Finset ((Fin m × Fin (n + 1) × G) × OracleMode × W)) : Prop :=
  (∀ (𝒟 : Fin m → PMF (Fin (n + 1))) (O_A : _),
    IsQuantumQueryAccess 𝒟 g₀ O_A → HasSimilarMeans γ 𝒟 → (2 / 3 : ℝ) ≤ C.acceptProb acc O_A) ∧
  (∀ (𝒟 : Fin m → PMF (Fin (n + 1))) (O_A : _),
    IsQuantumQueryAccess 𝒟 g₀ O_A → IsFarFromSimilarMeans γ ε 𝒟 →
      C.acceptProb acc O_A ≤ (1 / 3 : ℝ))

/-- A quantum sampling-access tester for $\gamma$-similar means with proximity parameter $\epsilon$:
accepts with probability $\ge 2/3$ on every collection with $\gamma$-similar means and accepts
with probability $\le 1/3$ on every collection $\epsilon$-far from $\gamma$-similar means, for
every valid quantum sampling access oracle $O_B$. -/
def IsQuantumSamplingTester {m n : ℕ} {G W : Type*} [Fintype G] [DecidableEq G]
    [Fintype W] (γ ε : ℝ) (i₀ : Fin m) (g₀ : G)
    (C : QuantumOracleCircuit (Fin m × Fin (n + 1) × G) W)
    (acc : Finset ((Fin m × Fin (n + 1) × G) × OracleMode × W)) : Prop :=
  (∀ (𝒟 : Fin m → PMF (Fin (n + 1))) (O_B : _),
    IsQuantumSamplingAccess 𝒟 i₀ g₀ O_B → HasSimilarMeans γ 𝒟 →
      (2 / 3 : ℝ) ≤ C.acceptProb acc O_B) ∧
  (∀ (𝒟 : Fin m → PMF (Fin (n + 1))) (O_B : _),
    IsQuantumSamplingAccess 𝒟 i₀ g₀ O_B → IsFarFromSimilarMeans γ ε 𝒟 →
      C.acceptProb acc O_B ≤ (1 / 3 : ℝ))

/-- A purified quantum uniformity tester over `Fin n` with $\ell_1$ proximity parameter $\epsilon$
(Lemma 4.3, `chen2025listlemma`, of `arXiv:2608.00741`). -/
def IsPurifiedUniformityTester {n : ℕ} [NeZero n] {G W : Type*} [Fintype G] [DecidableEq G]
    [Fintype W] (ε : ℝ) (init : Fin n × G)
    (C : QuantumOracleCircuit (Fin n × G) W)
    (acc : Finset ((Fin n × G) × OracleMode × W)) : Prop :=
  (∀ U, IsPurifiedOracle (uniformOfFintype (Fin n)) init U → (2 / 3 : ℝ) ≤ C.acceptProb acc U) ∧
  (∀ (p : PMF (Fin n)) U, IsPurifiedOracle p init U →
    (∑ j : Fin n, |(p j).toReal - (uniformOfFintype (Fin n) j).toReal|) ≥ ε →
    C.acceptProb acc U ≤ (1 / 3 : ℝ))

/-- Unfolded characterization of `IsQuantumQueryTester`. -/
theorem isQuantumQueryTester_iff {m n : ℕ} {G W : Type*} [Fintype G] [DecidableEq G]
    [Fintype W] {γ ε : ℝ} {g₀ : G}
    {C : QuantumOracleCircuit (Fin m × Fin (n + 1) × G) W}
    {acc : Finset ((Fin m × Fin (n + 1) × G) × OracleMode × W)} :
    IsQuantumQueryTester γ ε g₀ C acc ↔
      (∀ (𝒟 : Fin m → PMF (Fin (n + 1))) (O_A : _),
        IsQuantumQueryAccess 𝒟 g₀ O_A → HasSimilarMeans γ 𝒟 → (2 / 3 : ℝ) ≤ C.acceptProb acc O_A) ∧
      (∀ (𝒟 : Fin m → PMF (Fin (n + 1))) (O_A : _),
        IsQuantumQueryAccess 𝒟 g₀ O_A → IsFarFromSimilarMeans γ ε 𝒟 →
          C.acceptProb acc O_A ≤ (1 / 3 : ℝ)) := by
  rfl

/-- Unfolded characterization of `IsQuantumSamplingTester`. -/
theorem isQuantumSamplingTester_iff {m n : ℕ} {G W : Type*} [Fintype G] [DecidableEq G]
    [Fintype W] {γ ε : ℝ} {i₀ : Fin m} {g₀ : G}
    {C : QuantumOracleCircuit (Fin m × Fin (n + 1) × G) W}
    {acc : Finset ((Fin m × Fin (n + 1) × G) × OracleMode × W)} :
    IsQuantumSamplingTester γ ε i₀ g₀ C acc ↔
      (∀ (𝒟 : Fin m → PMF (Fin (n + 1))) (O_B : _),
        IsQuantumSamplingAccess 𝒟 i₀ g₀ O_B → HasSimilarMeans γ 𝒟 →
          (2 / 3 : ℝ) ≤ C.acceptProb acc O_B) ∧
      (∀ (𝒟 : Fin m → PMF (Fin (n + 1))) (O_B : _),
        IsQuantumSamplingAccess 𝒟 i₀ g₀ O_B → IsFarFromSimilarMeans γ ε 𝒟 →
          C.acceptProb acc O_B ≤ (1 / 3 : ℝ)) := by
  rfl

/-- Unfolded characterization of `IsPurifiedUniformityTester`. -/
theorem isPurifiedUniformityTester_iff {n : ℕ} [NeZero n] {G W : Type*} [Fintype G] [DecidableEq G]
    [Fintype W] {ε : ℝ} {init : Fin n × G}
    {C : QuantumOracleCircuit (Fin n × G) W}
    {acc : Finset ((Fin n × G) × OracleMode × W)} :
    IsPurifiedUniformityTester ε init C acc ↔
      (∀ U, IsPurifiedOracle (uniformOfFintype (Fin n)) init U →
        (2 / 3 : ℝ) ≤ C.acceptProb acc U) ∧
      (∀ (p : PMF (Fin n)) U, IsPurifiedOracle p init U →
        (∑ j : Fin n, |(p j).toReal - (uniformOfFintype (Fin n) j).toReal|) ≥ ε →
        C.acceptProb acc U ≤ (1 / 3 : ℝ)) := by
  rfl

end Papers.arxiv_2608_00741
