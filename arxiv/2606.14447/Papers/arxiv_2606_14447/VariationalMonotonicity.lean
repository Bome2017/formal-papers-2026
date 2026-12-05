module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mithilesh Kumar, Yusuf Tahir, "Dealing with
   locality in QAOA", arXiv:2606.14447, https://arxiv.org/abs/2606.14447. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_14447.QAOA

import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.Compact

/-!
# Variational Monotonicity Under Mixer-Edge Augmentation

This module formalizes Section 4 of Mithilesh Kumar and Yusuf Tahir,
*"Dealing with locality in QAOA"* (`arXiv:2606.14447`, `main.tex:543-575`): adding shortcut
transport edges to the commuting-`XX` mixer enlarges the variational state family and therefore
cannot decrease the best achievable MaxCut objective value at fixed depth `p`.

We prove both general supremum monotonicity for arbitrary parameter domains containing `0` and
exact attainment of the maximum over unconstrained real parameters (via `2π`-periodicity and
compactness).

## Main definitions

* `maxCutObjective`: real-valued MaxCut expectation `Re ⟨ψ | C | ψ⟩`.
* `xxVariationalFamily`: the depth-`p` commuting-`XX` variational state family `ℱ_p(G_M)` for
  specified parameter domains.
* `xxUnconstrainedFamily`: the unconstrained real-parameter depth-`p` family `ℱ_p(G_M)`.

## Main results

* `stateExpectation_maxCutHamiltonian_eq_sum`: explicit computational-basis formula showing
  `⟨ψ | C | ψ⟩` is real and lies in `[0, |E|]` for every unit state `ψ`.
* `xxVariationalFamily_mono`: `G_M ≤ G_M' → ℱ_p(G_M) ⊆ ℱ_p(G_M')` when `0` lies in the added-edge
  parameter domains.
* `monotonic_improvement_mixer_augmentation`: `sSup` monotonicity of `⟨ψ | C | ψ⟩` under
  `G_M ≤ G_M'` (`main.tex:548-575`).
* `exists_max_xxUnconstrainedFamily`, `monotonic_improvement_mixer_augmentation_max`: exact
  maximum attainment and monotonicity over unconstrained real parameters.
-/

public section

noncomputable section

open Complex Finset Matrix SimpleGraph
open scoped BigOperators ComplexConjugate

namespace Papers.arxiv_2606_14447

section ObjectiveBounds

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Real-valued MaxCut objective `⟨ψ | C | ψ⟩` (taking the real part, which equals the full
complex expectation because `C` is Hermitian). -/
def maxCutObjective (G : SimpleGraph V) (ψ : QubitSpace V) : ℝ :=
  (stateExpectation ψ (maxCutHamiltonian G)).re

/-- Computational-basis diagonal evaluation of `edgeCost u v`. -/
theorem edgeCost_apply (u v : V) (σ τ : V → Bool) :
    edgeCost u v σ τ = if σ = τ then (if σ u = σ v then 0 else 1) else 0 := by
  rw [edgeCost_eq, pauliZZ_eq, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply,
    Matrix.mul_apply]
  by_cases hστ : σ = τ
  · subst hστ
    rw [Finset.sum_eq_single σ]
    · simp only [pauliZAt_apply, implies_true, ↓reduceIte, Cslib.Quantum.pauliZ_apply,
        smul_eq_mul]
      cases σ u <;> cases σ v <;> norm_num
    · intro ρ _ hne
      rw [pauliZAt_apply]
      split_ifs with h
      · rw [Cslib.Quantum.pauliZ_apply]
        have hne_u : σ u ≠ ρ u := fun heq ↦ hne (funext fun w ↦
          if hw : w = u then hw ▸ heq.symm else (h w hw).symm)
        simp [hne_u]
      · simp
    · simp
  · have hsum : ∑ ρ : V → Bool, pauliZAt u σ ρ * pauliZAt v ρ τ = 0 := by
      refine Finset.sum_eq_zero fun ρ _ ↦ ?_
      by_cases hρσ : σ = ρ
      · subst hρσ
        rw [pauliZAt_apply v]
        split_ifs with h
        · rw [Cslib.Quantum.pauliZ_apply]
          have hne_v : σ v ≠ τ v := fun heq ↦ hστ (funext fun w ↦
            if hw : w = v then hw ▸ heq else h w hw)
          simp [hne_v]
        · simp
      · rw [pauliZAt_apply u]
        split_ifs with h
        · rw [Cslib.Quantum.pauliZ_apply]
          have hne_u : σ u ≠ ρ u := fun heq ↦ hρσ (funext fun w ↦
            if hw : w = u then hw ▸ heq else h w hw)
          simp [hne_u]
        · simp
    simp [hστ, hsum]

/-- Cut indicator on a single unordered edge `e : Sym2 V` for a bitstring `σ : V → Bool`. -/
def edgeCutIndicator (e : Sym2 V) (σ : V → Bool) : ℝ :=
  Sym2.lift ⟨fun u v ↦ if σ u = σ v then (0 : ℝ) else 1, fun u v ↦ by
    by_cases h : σ u = σ v <;> simp [h, eq_comm]⟩ e

/-- Evaluation of `sym2EdgeCost` in the computational basis. -/
theorem sym2EdgeCost_apply (e : Sym2 V) (σ τ : V → Bool) :
    sym2EdgeCost e σ τ = if σ = τ then (edgeCutIndicator e σ : ℂ) else 0 := by
  induction e using Sym2.ind with
  | _ u v =>
    rw [sym2EdgeCost_mk, edgeCost_apply]
    by_cases h1 : σ = τ
    · subst h1
      by_cases h2 : σ u = σ v <;> simp [edgeCutIndicator, h2]
    · simp [h1]

/-- Expectation of `maxCutHamiltonian G` in any state `ψ` equals the cut-weighted sum of squared
computational-basis amplitudes. -/
theorem stateExpectation_maxCutHamiltonian_eq_sum (G : SimpleGraph V) (ψ : QubitSpace V) :
    stateExpectation ψ (maxCutHamiltonian G) =
      ((∑ σ : V → Bool,
          (∑ e ∈ graphEdgeFinset G, edgeCutIndicator e σ) * ‖ψ.ofLp σ‖ ^ 2 : ℝ) : ℂ) := by
  rw [stateExpectation_eq_sum]
  push_cast
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [Finset.sum_eq_single σ]
  · simp only [maxCutHamiltonian_eq, Matrix.sum_apply, sym2EdgeCost_apply, ↓reduceIte]
    have hconj : conj (ψ.ofLp σ) * ψ.ofLp σ = ((‖ψ.ofLp σ‖ : ℂ) ^ 2) :=
      Complex.conj_mul' (ψ.ofLp σ)
    calc
      conj (ψ.ofLp σ) * (∑ e ∈ graphEdgeFinset G, (edgeCutIndicator e σ : ℂ)) * ψ.ofLp σ
        = (∑ e ∈ graphEdgeFinset G, (edgeCutIndicator e σ : ℂ)) * (conj (ψ.ofLp σ) * ψ.ofLp σ) :=
          by ring
      _ = (∑ e ∈ graphEdgeFinset G, (edgeCutIndicator e σ : ℂ)) * ((‖ψ.ofLp σ‖ : ℂ) ^ 2) :=
          by rw [hconj]
  · intro τ _ hne
    have hzero : maxCutHamiltonian G σ τ = 0 := by
      simp only [maxCutHamiltonian_eq, Matrix.sum_apply, sym2EdgeCost_apply]
      exact Finset.sum_eq_zero fun e _ ↦ by simp [hne.symm]
    simp [hzero]
  · simp

/-- `maxCutObjective G ψ` equals the cut-weighted sum of squared amplitudes. -/
theorem maxCutObjective_eq_sum (G : SimpleGraph V) (ψ : QubitSpace V) :
    maxCutObjective G ψ =
      ∑ σ : V → Bool, (∑ e ∈ graphEdgeFinset G, edgeCutIndicator e σ) * ‖ψ.ofLp σ‖ ^ 2 := by
  rw [maxCutObjective, stateExpectation_maxCutHamiltonian_eq_sum, Complex.ofReal_re]

/-- For every unit state `ψ`, `maxCutObjective G ψ ≤ |E(G)|`. -/
theorem maxCutObjective_le_card_edges (G : SimpleGraph V) {ψ : QubitSpace V} (hψ : ‖ψ‖ = 1) :
    maxCutObjective G ψ ≤ ((graphEdgeFinset G).card : ℝ) := by
  rw [maxCutObjective_eq_sum]
  have hcut : ∀ σ : V → Bool,
      ∑ e ∈ graphEdgeFinset G, edgeCutIndicator e σ ≤ ((graphEdgeFinset G).card : ℝ) := by
    intro σ
    calc
      ∑ e ∈ graphEdgeFinset G, edgeCutIndicator e σ
        ≤ ∑ _e ∈ graphEdgeFinset G, (1 : ℝ) := by
            refine Finset.sum_le_sum fun e _ ↦ ?_
            induction e using Sym2.ind with
            | _ u v => dsimp [edgeCutIndicator]; split_ifs <;> norm_num
      _ = ((graphEdgeFinset G).card : ℝ) := by simp
  calc
    ∑ σ : V → Bool, (∑ e ∈ graphEdgeFinset G, edgeCutIndicator e σ) * ‖ψ.ofLp σ‖ ^ 2
      ≤ ∑ σ : V → Bool, ((graphEdgeFinset G).card : ℝ) * ‖ψ.ofLp σ‖ ^ 2 := by
          refine Finset.sum_le_sum fun σ _ ↦ ?_
          exact mul_le_mul_of_nonneg_right (hcut σ) (sq_nonneg _)
    _ = ((graphEdgeFinset G).card : ℝ) * ∑ σ : V → Bool, ‖ψ.ofLp σ‖ ^ 2 := by
          rw [← Finset.mul_sum]
    _ = ((graphEdgeFinset G).card : ℝ) * ‖ψ‖ ^ 2 := by rw [EuclideanSpace.norm_sq_eq]
    _ = ((graphEdgeFinset G).card : ℝ) := by rw [hψ]; ring

/-- Applying any unitary matrix preserves the Euclidean norm of a qubit state. -/
theorem norm_unitary_mulVec {U : QubitOp V} (hU : U ∈ unitaryGroup (V → Bool) ℂ)
    (ψ : QubitSpace V) :
    ‖WithLp.toLp 2 (U *ᵥ ψ.ofLp)‖ = ‖ψ‖ := by
  have hsq : ‖WithLp.toLp 2 (U *ᵥ ψ.ofLp)‖ ^ 2 = ‖ψ‖ ^ 2 := by
    have hinner : inner ℂ (WithLp.toLp 2 (U *ᵥ ψ.ofLp)) (WithLp.toLp 2 (U *ᵥ ψ.ofLp)) =
        inner ℂ ψ ψ := by
      have hUU : Uᴴ * U = 1 := (Matrix.mem_unitaryGroup_iff').1 hU
      simp only [EuclideanSpace.inner_eq_star_dotProduct]
      rw [dotProduct_comm, Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
        hUU, Matrix.vecMul_one, dotProduct_comm]
    have hre := congrArg Complex.re hinner
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at hre
    have hsq_re : ∀ r : ℝ, ((algebraMap ℝ ℂ r) ^ 2).re = r ^ 2 := fun r ↦ by
      rw [← map_pow]
      exact Complex.ofReal_re (r ^ 2)
    rwa [hsq_re, hsq_re] at hre
  nlinarith [norm_nonneg (WithLp.toLp 2 (U *ᵥ ψ.ofLp)), norm_nonneg ψ]

/-- Every commuting-`XX` QAOA state is a unit vector. -/
theorem norm_xxQAOAState (G G_M : SimpleGraph V) (p : ℕ) (γ : Fin p → ℝ)
    (β : Fin p → XXMixerParams V) :
    ‖xxQAOAState G G_M p γ β‖ = 1 := by
  rw [xxQAOAState_eq, norm_unitary_mulVec (xxQAOAUnitary_mem_unitaryGroup G G_M p γ β),
    norm_uniformState]

end ObjectiveBounds

section VariationalMonotonicity

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The depth-`p` commuting-`XX` variational state family `ℱ_p(G_M)` for given parameter domains
(`main.tex:550-554`). -/
def xxVariationalFamily (G G_M : SimpleGraph V) (p : ℕ)
    (γDom : Fin p → Set ℝ) (β0Dom : Fin p → Set ℝ) (βeDom : Fin p → Sym2 V → Set ℝ) :
    Set (QubitSpace V) :=
  { ψ | ∃ (γ : Fin p → ℝ) (β : Fin p → XXMixerParams V),
      (∀ l, γ l ∈ γDom l) ∧
      (∀ l, (β l).singleAngle ∈ β0Dom l) ∧
      (∀ l e, e ∈ G_M.edgeSet → (β l).edgeAngle e ∈ βeDom l e) ∧
      ψ = xxQAOAState G G_M p γ β }

/-- The unconstrained real-parameter depth-`p` commuting-`XX` variational family `ℱ_p(G_M)`. -/
def xxUnconstrainedFamily (G G_M : SimpleGraph V) (p : ℕ) : Set (QubitSpace V) :=
  xxVariationalFamily G G_M p (fun _ ↦ Set.univ) (fun _ ↦ Set.univ) (fun _ _ ↦ Set.univ)

/-- Every state in `xxVariationalFamily` is a unit vector, so its MaxCut objective is bounded
above by `|E(G)|`. -/
theorem bddAbove_maxCutObjective_xxVariationalFamily (G G_M : SimpleGraph V) (p : ℕ)
    (γDom : Fin p → Set ℝ) (β0Dom : Fin p → Set ℝ) (βeDom : Fin p → Sym2 V → Set ℝ) :
    BddAbove (maxCutObjective G '' xxVariationalFamily G G_M p γDom β0Dom βeDom) := by
  refine ⟨((graphEdgeFinset G).card : ℝ), ?_⟩
  rintro _ ⟨ψ, ⟨γ, β, _, _, _, rfl⟩, rfl⟩
  exact maxCutObjective_le_card_edges G (norm_xxQAOAState G G_M p γ β)

/-- When the parameter domains are nonempty, the variational family is nonempty. -/
theorem xxVariationalFamily_nonempty (G G_M : SimpleGraph V) (p : ℕ)
    {γDom : Fin p → Set ℝ} {β0Dom : Fin p → Set ℝ} {βeDom : Fin p → Sym2 V → Set ℝ}
    (hγ : ∀ l, (γDom l).Nonempty) (hβ0 : ∀ l, (β0Dom l).Nonempty)
    (hβe : ∀ l e, (βeDom l e).Nonempty) :
    (xxVariationalFamily G G_M p γDom β0Dom βeDom).Nonempty := by
  choose γ hγ_mem using hγ
  choose β0 hβ0_mem using hβ0
  choose βe hβe_mem using fun l e ↦ hβe l e
  exact ⟨xxQAOAState G G_M p γ (fun l ↦ ⟨β0 l, βe l⟩),
    ⟨γ, fun l ↦ ⟨β0 l, βe l⟩, hγ_mem, hβ0_mem, fun l e _ ↦ hβe_mem l e, rfl⟩⟩

/-- Enlarging the mixer graph `G_M ≤ G_M'` enlarges the variational family whenever the allowed
mixer-edge parameter domains contain `0` (`main.tex:570-572`). -/
theorem xxVariationalFamily_mono {G G_M G_M' : SimpleGraph V} (hle : G_M ≤ G_M') (p : ℕ)
    {γDom : Fin p → Set ℝ} {β0Dom : Fin p → Set ℝ} {βeDom : Fin p → Sym2 V → Set ℝ}
    (hzero : ∀ l e, (0 : ℝ) ∈ βeDom l e) :
    xxVariationalFamily G G_M p γDom β0Dom βeDom ⊆
      xxVariationalFamily G G_M' p γDom β0Dom βeDom := by
  classical
  rintro ψ ⟨γ, β, hγ, hβ0, hβe, rfl⟩
  let β' : Fin p → XXMixerParams V :=
    fun l ↦ ⟨(β l).singleAngle, fun e ↦ if e ∈ G_M.edgeSet then (β l).edgeAngle e else 0⟩
  have hham : ∀ l : Fin p, xxMixerHamiltonian G_M' (β' l) = xxMixerHamiltonian G_M (β l) := by
    intro l
    rw [xxMixerHamiltonian_eq, xxMixerHamiltonian_eq]
    congr 1
    have hsub : graphEdgeFinset G_M ⊆ graphEdgeFinset G_M' := by
      intro e he
      exact mem_graphEdgeFinset.2 (SimpleGraph.edgeSet_mono hle (mem_graphEdgeFinset.1 he))
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun e he ↦ ?_
      have he' : e ∈ G_M.edgeSet := mem_graphEdgeFinset.1 he
      simp [β', he']
    · intro e _ he_not
      have he' : e ∉ G_M.edgeSet := fun h ↦ he_not (mem_graphEdgeFinset.2 h)
      simp [β', he']
  have hU_eq : xxQAOAUnitary G G_M' p γ β' = xxQAOAUnitary G G_M p γ β := by
    have hgen : ∀ (k : ℕ) (γk : Fin k → ℝ) (βk βk' : Fin k → XXMixerParams V),
        (∀ i, xxMixerHamiltonian G_M' (βk' i) = xxMixerHamiltonian G_M (βk i)) →
        xxQAOAUnitary G G_M' k γk βk' = xxQAOAUnitary G G_M k γk βk := by
      intro k
      induction k with
      | zero =>
        intro γk βk βk' _
        rw [xxQAOAUnitary_zero, xxQAOAUnitary_zero]
      | succ m ih =>
        intro γk βk βk' h
        rw [xxQAOAUnitary_succ, xxQAOAUnitary_succ, xxMixerUnitary_eq, xxMixerUnitary_eq]
        rw [h (Fin.last m), ih _ _ _ (fun i ↦ h i.castSucc)]
    exact hgen p γ β β' hham
  refine ⟨γ, β', hγ, hβ0, ?_, ?_⟩
  · intro l e _
    dsimp [β']
    split_ifs with he
    · exact hβe l e he
    · exact hzero l e
  · simp [xxQAOAState_eq, hU_eq]

/-- **Proposition (Monotonic improvement under mixer-edge augmentation)** (`main.tex:548-575`):
for any `G_M ≤ G_M'` and nonempty parameter domains containing `0` on mixer edges,
`sup_{ψ ∈ ℱ_p(G_M')} ⟨ψ | C | ψ⟩ ≥ sup_{ψ ∈ ℱ_p(G_M)} ⟨ψ | C | ψ⟩`. -/
theorem monotonic_improvement_mixer_augmentation {G G_M G_M' : SimpleGraph V} (hle : G_M ≤ G_M')
    (p : ℕ) {γDom : Fin p → Set ℝ} {β0Dom : Fin p → Set ℝ} {βeDom : Fin p → Sym2 V → Set ℝ}
    (hγ : ∀ l, (γDom l).Nonempty) (hβ0 : ∀ l, (β0Dom l).Nonempty)
    (hzero : ∀ l e, (0 : ℝ) ∈ βeDom l e) :
    sSup (maxCutObjective G '' xxVariationalFamily G G_M p γDom β0Dom βeDom) ≤
      sSup (maxCutObjective G '' xxVariationalFamily G G_M' p γDom β0Dom βeDom) := by
  have hne : (maxCutObjective G '' xxVariationalFamily G G_M p γDom β0Dom βeDom).Nonempty :=
    (xxVariationalFamily_nonempty G G_M p hγ hβ0 (fun l e ↦ ⟨0, hzero l e⟩)).image _
  have hbdd : BddAbove (maxCutObjective G '' xxVariationalFamily G G_M' p γDom β0Dom βeDom) :=
    bddAbove_maxCutObjective_xxVariationalFamily G G_M' p γDom β0Dom βeDom
  exact csSup_le_csSup hbdd hne (Set.image_mono (xxVariationalFamily_mono hle p hzero))

/-- Reducing a real angle modulo `2π` into `[0, 2π]` preserves a `2π`-periodic function. -/
private theorem exists_mem_Icc_two_pi_eq {α : Type*} {f : ℝ → α}
    (hper : ∀ x : ℝ, f (x + 2 * Real.pi) = f x) (x : ℝ) :
    ∃ y ∈ Set.Icc (0 : ℝ) (2 * Real.pi), f y = f x := by
  have hpos : 0 < 2 * Real.pi := by positivity
  let k : ℤ := ⌊x / (2 * Real.pi)⌋
  let y : ℝ := x - (k : ℝ) * (2 * Real.pi)
  have hy0 : 0 ≤ y := by
    have hk : (k : ℝ) ≤ x / (2 * Real.pi) := Int.floor_le _
    have hmul : (k : ℝ) * (2 * Real.pi) ≤ x := (le_div_iff₀ hpos).1 hk
    linarith
  have hy1 : y ≤ 2 * Real.pi := by
    have hk : x / (2 * Real.pi) < (k : ℝ) + 1 := Int.lt_floor_add_one _
    have hmul : x < ((k : ℝ) + 1) * (2 * Real.pi) := (div_lt_iff₀ hpos).1 hk
    linarith
  have hshift : ∀ n : ℤ, f (y + (n : ℝ) * (2 * Real.pi)) = f y := by
    intro n
    induction n with
    | zero => simp
    | succ m ih =>
      have hstep : y + (((m : ℤ) + 1 : ℤ) : ℝ) * (2 * Real.pi) =
          (y + ((m : ℤ) : ℝ) * (2 * Real.pi)) + 2 * Real.pi := by push_cast; ring
      change f (y + (((m : ℤ) + 1 : ℤ) : ℝ) * (2 * Real.pi)) = f y
      rw [hstep, hper, ih]
    | pred m ih =>
      have hback : (y + ((-(m : ℤ) - 1 : ℤ) : ℝ) * (2 * Real.pi)) + 2 * Real.pi =
          y + ((-(m : ℤ) : ℤ) : ℝ) * (2 * Real.pi) := by push_cast; ring
      change f (y + ((-(m : ℤ) - 1 : ℤ) : ℝ) * (2 * Real.pi)) = f y
      rw [← hper, hback, ih]
  refine ⟨y, ⟨hy0, hy1⟩, ?_⟩
  have hxy : y + (k : ℝ) * (2 * Real.pi) = x := by dsimp [y]; ring
  rw [← hshift k, hxy]

/-- Continuity of a finite sum of continuously varying functions. -/
private theorem continuous_sum_finset {ι X M : Type*} [TopologicalSpace X] [TopologicalSpace M]
    [AddCommMonoid M] [ContinuousAdd M] (s : Finset ι) (f : ι → X → M)
    (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun x ↦ ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty]
    exact continuous_const
  | @insert a t ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Continuity of a commuting finite product of continuously varying matrices. -/
private theorem continuous_noncommProd {ι X M : Type*} [TopologicalSpace X] [TopologicalSpace M]
    [Monoid M] [ContinuousMul M] (s : Finset ι) (f : X → ι → M)
    (hcomm : ∀ x, (s : Set ι).Pairwise (Function.onFun Commute (f x)))
    (hcf : ∀ i ∈ s, Continuous fun x ↦ f x i) :
    Continuous fun x ↦ s.noncommProd (f x) (hcomm x) := by
  classical
  induction s using Finset.induction with
  | empty =>
    have heq : (fun x ↦ (∅ : Finset ι).noncommProd (f x) (hcomm x)) = fun _ ↦ 1 :=
      funext fun x ↦ Finset.noncommProd_empty _ _
    rw [heq]
    exact continuous_const
  | @insert a t ha ih =>
    have heq : (fun x ↦ (insert a t).noncommProd (f x) (hcomm x)) =
        fun x ↦ f x a * t.noncommProd (f x) ((hcomm x).mono (Finset.subset_insert a t)) :=
      funext fun x ↦ Finset.noncommProd_insert_of_notMem t a (f x) (hcomm x) ha
    rw [heq]
    exact (hcf a (Finset.mem_insert_self a t)).mul
      (ih (fun x ↦ (hcomm x).mono (Finset.subset_insert a t))
        (fun i hi ↦ hcf i (Finset.mem_insert_of_mem hi)))

/-- Compactness and maximum attainment for the unconstrained commuting-`XX` QAOA family
(`main.tex:556-562`): the supremum of `⟨ψ | C | ψ⟩` over `ℱ_p(G_M)` is attained as a genuine
maximum. -/
theorem exists_max_xxUnconstrainedFamily (G G_M : SimpleGraph V) (p : ℕ) :
    ∃ ψ ∈ xxUnconstrainedFamily G G_M p,
      IsGreatest (maxCutObjective G '' xxUnconstrainedFamily G G_M p) (maxCutObjective G ψ) := by
  let Box := Set.pi Set.univ (fun _ : Fin p ↦ Set.Icc (0 : ℝ) (2 * Real.pi)) ×ˢ
    (Set.pi Set.univ (fun _ : Fin p ↦ Set.Icc (0 : ℝ) (2 * Real.pi)) ×ˢ
     Set.pi Set.univ (fun _ : Fin p × Sym2 V ↦ Set.Icc (0 : ℝ) (2 * Real.pi)))
  let mkState :
      (Fin p → ℝ) × ((Fin p → ℝ) × (Fin p × Sym2 V → ℝ)) → QubitSpace V :=
    fun t ↦ xxQAOAState G G_M p t.1 (fun l ↦ ⟨t.2.1 l, fun e ↦ t.2.2 (l, e)⟩)
  have hBox_compact : IsCompact Box :=
    (isCompact_univ_pi fun _ ↦ isCompact_Icc).prod
      ((isCompact_univ_pi fun _ ↦ isCompact_Icc).prod
        (isCompact_univ_pi fun _ ↦ isCompact_Icc))
  have hBox_nonempty : Box.Nonempty := by
    have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := ⟨le_refl 0, by positivity⟩
    exact ⟨(fun _ ↦ 0, (fun _ ↦ 0, fun _ ↦ 0)),
      ⟨fun _ _ ↦ h0, fun _ _ ↦ h0, fun _ _ ↦ h0⟩⟩
  have hcont_cost : Continuous (fun γ : ℝ ↦ costUnitary G γ) := by
    simp_rw [costUnitary_eq_noncommProd]
    refine continuous_noncommProd (graphEdgeFinset G) (fun γ e ↦ costEdgeGate e γ) _ fun e _ ↦ ?_
    simp_rw [costEdgeGate_eq, exp_smul_of_mul_self_eq_self (sym2EdgeCost_mul_self e)]
    exact continuous_const.add
      (((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).sub
        continuous_const).smul continuous_const)
  have hcont_std : Continuous (fun β₀ : ℝ ↦ standardMixerUnitary (V := V) β₀) := by
    simp_rw [standardMixerUnitary_eq_noncommProd]
    refine continuous_noncommProd Finset.univ (fun β₀ v ↦ singleXGate v β₀) _ fun v _ ↦ ?_
    simp_rw [singleXGate_eq, exp_neg_I_mul_of_mul_self_eq_one (pauliXAt_mul_self v)]
    exact ((Complex.continuous_cos.comp Complex.continuous_ofReal).smul continuous_const).sub
      ((continuous_const.mul (Complex.continuous_sin.comp Complex.continuous_ofReal)).smul
        continuous_const)
  have hcont_mix : Continuous (fun (q : ℝ × (Sym2 V → ℝ)) ↦
      xxMixerUnitary G_M ⟨q.1, q.2⟩) := by
    simp_rw [xxMixerUnitary_eq_prod]
    refine (hcont_std.comp continuous_fst).mul ?_
    refine continuous_noncommProd (graphEdgeFinset G_M)
      (fun (q : ℝ × (Sym2 V → ℝ)) e ↦ xxEdgeGate e (q.2 e)) _ fun e _ ↦ ?_
    simp_rw [xxEdgeGate_eq, exp_neg_I_mul_of_mul_self_eq_one (sym2PauliXX_mul_self e)]
    have hθ : Continuous fun q : ℝ × (Sym2 V → ℝ) ↦ ((q.2 e : ℝ) : ℂ) :=
      Complex.continuous_ofReal.comp ((continuous_apply e).comp continuous_snd)
    exact ((Complex.continuous_cos.comp hθ).smul continuous_const).sub
      ((continuous_const.mul (Complex.continuous_sin.comp hθ)).smul continuous_const)
  have hcont_U : ∀ k : ℕ,
      Continuous (fun t : (Fin k → ℝ) × ((Fin k → ℝ) × (Fin k × Sym2 V → ℝ)) ↦
        xxQAOAUnitary G G_M k t.1 (fun l ↦ ⟨t.2.1 l, fun e ↦ t.2.2 (l, e)⟩)) := by
    intro k
    induction k with
    | zero =>
      simp_rw [xxQAOAUnitary_zero]
      exact continuous_const
    | succ m ih =>
      simp_rw [xxQAOAUnitary_succ]
      refine Continuous.mul (Continuous.mul ?_ ?_) ?_
      · have hpair : Continuous
            (fun t : (Fin (m + 1) → ℝ) × ((Fin (m + 1) → ℝ) × (Fin (m + 1) × Sym2 V → ℝ)) ↦
              (t.2.1 (Fin.last m), fun e ↦ t.2.2 (Fin.last m, e))) :=
          Continuous.prodMk
            ((continuous_apply (Fin.last m)).comp (continuous_fst.comp continuous_snd))
            (continuous_pi fun e ↦ (continuous_apply (Fin.last m, e)).comp
              (continuous_snd.comp continuous_snd))
        exact hcont_mix.comp hpair
      · exact hcont_cost.comp ((continuous_apply (Fin.last m)).comp continuous_fst)
      · have hproj : Continuous
            (fun t : (Fin (m + 1) → ℝ) × ((Fin (m + 1) → ℝ) × (Fin (m + 1) × Sym2 V → ℝ)) ↦
              ((fun i : Fin m ↦ t.1 i.castSucc),
               ((fun i : Fin m ↦ t.2.1 i.castSucc),
                (fun p : Fin m × Sym2 V ↦ t.2.2 (p.1.castSucc, p.2))))) :=
          Continuous.prodMk
            (continuous_pi fun i ↦ (continuous_apply i.castSucc).comp continuous_fst)
            (Continuous.prodMk
              (continuous_pi fun i ↦
                (continuous_apply i.castSucc).comp (continuous_fst.comp continuous_snd))
              (continuous_pi fun p ↦
                (continuous_apply (p.1.castSucc, p.2)).comp (continuous_snd.comp continuous_snd)))
        exact ih.comp hproj
  have hcont_comp : Continuous (maxCutObjective G ∘ mkState) := by
    have heq : maxCutObjective G ∘ mkState = fun t ↦
        ∑ σ : V → Bool, (∑ e ∈ graphEdgeFinset G, edgeCutIndicator e σ) *
          ‖(xxQAOAUnitary G G_M p t.1 (fun l ↦ ⟨t.2.1 l, fun e ↦ t.2.2 (l, e)⟩) *ᵥ
            (uniformState V).ofLp) σ‖ ^ 2 := by
      funext t
      change maxCutObjective G (mkState t) = _
      rw [maxCutObjective_eq_sum]
      simp only [mkState, xxQAOAState_eq, WithLp.ofLp_toLp]
    rw [heq]
    refine continuous_sum_finset _ _ fun σ _ ↦ continuous_const.mul ?_
    refine Continuous.pow (Continuous.norm ?_) 2
    simp only [Matrix.mulVec, dotProduct]
    refine continuous_sum_finset _ _ fun τ _ ↦ ?_
    exact ((continuous_apply τ).comp ((continuous_apply σ).comp (hcont_U p))).mul continuous_const
  have himg_eq : mkState '' Box = xxUnconstrainedFamily G G_M p := by
    apply Set.Subset.antisymm
    · rintro _ ⟨t, _, rfl⟩
      exact ⟨t.1, fun l ↦ ⟨t.2.1 l, fun e ↦ t.2.2 (l, e)⟩,
        fun _ ↦ trivial, fun _ ↦ trivial, fun _ _ _ ↦ trivial, rfl⟩
    · rintro ψ ⟨γ, β, _, _, _, rfl⟩
      have hγ' : ∀ l, ∃ y ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
          costUnitary G y = costUnitary G (γ l) :=
        fun l ↦ exists_mem_Icc_two_pi_eq (costUnitary_periodic G) (γ l)
      have hβ0' : ∀ l, ∃ y ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
          standardMixerUnitary (V := V) y = standardMixerUnitary (β l).singleAngle :=
        fun l ↦ exists_mem_Icc_two_pi_eq (standardMixerUnitary_periodic (V := V)) (β l).singleAngle
      have hβe' : ∀ (q : Fin p × Sym2 V), ∃ y ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
          xxEdgeGate q.2 y = xxEdgeGate q.2 ((β q.1).edgeAngle q.2) :=
        fun q ↦ exists_mem_Icc_two_pi_eq (xxEdgeGate_periodic q.2) ((β q.1).edgeAngle q.2)
      choose γ' hγ'_mem hγ'_eq using hγ'
      choose β0' hβ0'_mem hβ0'_eq using hβ0'
      choose βe' hβe'_mem hβe'_eq using hβe'
      refine ⟨(γ', (β0', βe')), ⟨fun l _ ↦ hγ'_mem l, fun l _ ↦ hβ0'_mem l,
        fun q _ ↦ hβe'_mem q⟩, ?_⟩
      have hmix_eq : ∀ l : Fin p,
          xxMixerUnitary G_M ⟨β0' l, fun e ↦ βe' (l, e)⟩ = xxMixerUnitary G_M (β l) := by
        intro l
        rw [xxMixerUnitary_eq_prod, xxMixerUnitary_eq_prod, hβ0'_eq l]
        congr 1
        exact Finset.noncommProd_congr rfl (fun e _ ↦ hβe'_eq (l, e)) _
      have hU_eq : xxQAOAUnitary G G_M p γ' (fun l ↦ ⟨β0' l, fun e ↦ βe' (l, e)⟩) =
          xxQAOAUnitary G G_M p γ β := by
        have hgen : ∀ (k : ℕ) (γ₁ γ₂ : Fin k → ℝ) (β₁ β₂ : Fin k → XXMixerParams V),
            (∀ i, costUnitary G (γ₁ i) = costUnitary G (γ₂ i)) →
            (∀ i, xxMixerUnitary G_M (β₁ i) = xxMixerUnitary G_M (β₂ i)) →
            xxQAOAUnitary G G_M k γ₁ β₁ = xxQAOAUnitary G G_M k γ₂ β₂ := by
          intro k
          induction k with
          | zero =>
            intro _ _ _ _ _ _
            rw [xxQAOAUnitary_zero, xxQAOAUnitary_zero]
          | succ m ih =>
            intro γ₁ γ₂ β₁ β₂ hc hm
            rw [xxQAOAUnitary_succ, xxQAOAUnitary_succ, hc (Fin.last m), hm (Fin.last m),
              ih _ _ _ _ (fun i ↦ hc i.castSucc) (fun i ↦ hm i.castSucc)]
        exact hgen p _ _ _ _ hγ'_eq hmix_eq
      simp [mkState, xxQAOAState_eq, hU_eq]
  have hcomp_obj : IsCompact (maxCutObjective G '' xxUnconstrainedFamily G G_M p) := by
    rw [← himg_eq, ← Set.image_comp]
    exact hBox_compact.image hcont_comp
  have hne_obj : (maxCutObjective G '' xxUnconstrainedFamily G G_M p).Nonempty := by
    rw [← himg_eq, ← Set.image_comp]
    exact hBox_nonempty.image _
  obtain ⟨val, hval_mem, hval_max⟩ := hcomp_obj.exists_isGreatest hne_obj
  obtain ⟨ψ, hψ_mem, rfl⟩ := hval_mem
  exact ⟨ψ, hψ_mem, ⟨⟨ψ, hψ_mem, rfl⟩, hval_max⟩⟩

/-- **Proposition (Monotonic improvement under mixer-edge augmentation, attained maxima)**
(`main.tex:548-575`): for any `G_M ≤ G_M'`, the maximum achieved over `ℱ_p(G_M')` is at least the
maximum achieved over `ℱ_p(G_M)`. -/
theorem monotonic_improvement_mixer_augmentation_max {G G_M G_M' : SimpleGraph V} (hle : G_M ≤ G_M')
    (p : ℕ) :
    ∃ ψ ∈ xxUnconstrainedFamily G G_M p, ∃ ψ' ∈ xxUnconstrainedFamily G G_M' p,
      IsGreatest (maxCutObjective G '' xxUnconstrainedFamily G G_M p) (maxCutObjective G ψ) ∧
      IsGreatest (maxCutObjective G '' xxUnconstrainedFamily G G_M' p) (maxCutObjective G ψ') ∧
      maxCutObjective G ψ ≤ maxCutObjective G ψ' := by
  obtain ⟨ψ, hψ_mem, hψ_max⟩ := exists_max_xxUnconstrainedFamily G G_M p
  obtain ⟨ψ', hψ'_mem, hψ'_max⟩ := exists_max_xxUnconstrainedFamily G G_M' p
  have hle_val : maxCutObjective G ψ ≤ maxCutObjective G ψ' := by
    rw [← hψ_max.csSup_eq, ← hψ'_max.csSup_eq]
    exact monotonic_improvement_mixer_augmentation hle p (fun _ ↦ ⟨0, trivial⟩)
      (fun _ ↦ ⟨0, trivial⟩) (fun _ _ ↦ trivial)
  exact ⟨ψ, hψ_mem, ψ', hψ'_mem, hψ_max, hψ'_max, hle_val⟩

end VariationalMonotonicity

end Papers.arxiv_2606_14447
