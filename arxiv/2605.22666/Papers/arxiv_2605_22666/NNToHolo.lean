module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Balázs Szegedy,
"Holographic functions and neural networks", arXiv:2605.22666 (v1),
https://arxiv.org/abs/2605.22666. Original paper copyright (c) 2026 Balázs Szegedy,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2605_22666.AffineSampling
public import Papers.arxiv_2605_22666.Defs

/-!
# Sampling Bounded-Lipschitz Neural Networks and Holography

Dimension-free coordinate-sampling reconstruction for bounded-Lipschitz directed acyclic neural
networks (`NeuralDAG`) and the resulting implication from the `(K, ε)`-bounded neural-network
property to `(k, 3 * ε)`-holography for fuzzy Boolean functions.

## Main declarations

- **Recursive sample-count bounds (`NeuralNetwork`)**:
  - `NeuralNetwork.vertexSampleCount`, `NeuralNetwork.vertexSampleCount_eq`,
    `NeuralNetwork.vertexSampleCount_zero`, `NeuralNetwork.vertexSampleCount_mono`: recursive
    coordinate-sample budget along a topological ordering of non-input vertices and its
    monotonicity in the vertex index.
  - `NeuralNetwork.sampleNetworkBound`, `NeuralNetwork.sampleNetworkBound_def`,
    `NeuralNetwork.one_le_sampleNetworkBound`: dimension-free coordinate-sample bound for networks
    of complexity at most `K` at accuracy and failure tolerance `δ`.
- **Sampling a bounded-Lipschitz network (`NeuralNetwork`)**:
  - `NeuralNetwork.NeuralDAG.HasComplexityLe.exists_sampling_reconstruction`: explicit-bound
    coordinate-sampling reconstruction of `net.eval` using `sampleNetworkBound K δ` independent
    coordinate queries.
  - `NeuralNetwork.exists_network_sampling_reconstruction`: existential dimension-free network
    sampling reconstruction for every complexity bound `K` and `δ ∈ (0, 1)`.
- **From bounded neural networks to holography (`BooleanFunction`)**:
  - `BooleanFunction.HasBoundedNNProperty.isHolographic`: any function on `{0, 1}^n` (`0 < n`)
    with the `(K, ε)`-bounded neural-network property (`ε ∈ (0, 1)`) is
    `(sampleNetworkBound K ε, 3 * ε)`-holographic.
  - `BooleanFunction.exists_isHolographic_of_hasBoundedNNProperty`: existential dimension-free
    formulation of the neural-network-to-holography implication.
  - `BooleanFunction.qualitativelyImplies_hasBoundedNNProperty_isHolographic`: qualitative
    implication `QualitativelyImplies HasBoundedNNProperty IsHolographic`.
- **Concrete non-vacuity witness (`BooleanFunction`)**:
  - `BooleanFunction.exists_two_neuron_network_holographic_witness_four`: explicit 2-neuron
    (`1` nonlinear hidden neuron with `clipSq` activation and `1` output neuron with skip
    connections and mixed-sign weights) `NeuralDAG` of complexity `2` on `Fin 4` witnessing
    non-constancy, network sampling reconstruction, and holography.

## Source correspondence

- `holoarxiv.tex` (`arXiv:2605.22666v1`), Section 5
  (`From neural networks to holography`, lines 588–666):
  - Lemma 5.2 (`\label{lem:sample-network}`, lines 588–649):
    `NeuralNetwork.vertexSampleCount`, `NeuralNetwork.sampleNetworkBound`,
    `NeuralNetwork.NeuralDAG.HasComplexityLe.exists_sampling_reconstruction`,
    `NeuralNetwork.exists_network_sampling_reconstruction`.
  - Proposition 5.3 (`\label{prop:nn-holo}`, lines 651–665) and Theorem 1.8(c)
    (`\label{thm:main}`, line 219):
    `BooleanFunction.HasBoundedNNProperty.isHolographic`,
    `BooleanFunction.exists_isHolographic_of_hasBoundedNNProperty`,
    `BooleanFunction.qualitativelyImplies_hasBoundedNNProperty_isHolographic`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators NNReal

namespace NeuralNetwork

/-! ### 1. Recursive Sample-Count Bounds -/

/-- Recursive coordinate-sample budget at topological step `j` for a `NeuralDAG` of complexity at
most `K` at target accuracy `τ` and failure tolerance `ρ`. -/
noncomputable def vertexSampleCount (K j : ℕ) (τ ρ : ℝ) : ℕ :=
  ProbabilityTheory.affineSampleCount (K : ℝ) (τ / (2 * (K : ℝ))) (ρ / 2) +
    ∑ h : Fin j, vertexSampleCount K h.1 (τ / (2 * (K : ℝ) ^ 2)) (ρ / (2 * (K : ℝ)))
termination_by j
decreasing_by exact h.2

/-- Unfolding equation for `vertexSampleCount`. -/
theorem vertexSampleCount_eq (K j : ℕ) (τ ρ : ℝ) :
    vertexSampleCount K j τ ρ =
      ProbabilityTheory.affineSampleCount (K : ℝ) (τ / (2 * (K : ℝ))) (ρ / 2) +
        ∑ h : Fin j, vertexSampleCount K h.1 (τ / (2 * (K : ℝ) ^ 2)) (ρ / (2 * (K : ℝ))) := by
  rw [vertexSampleCount]

@[simp]
theorem vertexSampleCount_zero (K : ℕ) (τ ρ : ℝ) :
    vertexSampleCount K 0 τ ρ =
      ProbabilityTheory.affineSampleCount (K : ℝ) (τ / (2 * (K : ℝ))) (ρ / 2) := by
  rw [vertexSampleCount_eq]
  simp

/-- Monotonicity of `vertexSampleCount K j τ ρ` in the topological index `j`. -/
theorem vertexSampleCount_mono (K : ℕ) {j₁ j₂ : ℕ} (hj : j₁ ≤ j₂) (τ ρ : ℝ) :
    vertexSampleCount K j₁ τ ρ ≤ vertexSampleCount K j₂ τ ρ := by
  rw [vertexSampleCount_eq K j₁, vertexSampleCount_eq K j₂]
  gcongr
  let emb : Fin j₁ ↪ Fin j₂ := (Fin.castLEEmb hj)
  have hmap : (∑ h : Fin j₁,
        vertexSampleCount K h.1 (τ / (2 * (K : ℝ) ^ 2)) (ρ / (2 * (K : ℝ)))) =
      ∑ h ∈ Finset.univ.map emb,
        vertexSampleCount K h.1 (τ / (2 * (K : ℝ) ^ 2)) (ρ / (2 * (K : ℝ))) := by
    rw [Finset.sum_map]
    rfl
  rw [hmap]
  exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _

/-- Dimension-free upper bound on the number of coordinate samples required to reconstruct any
`NeuralDAG` of complexity at most `K` to additive error `δ` with failure probability at most
`δ`. -/
noncomputable def sampleNetworkBound (K : ℕ) (δ : ℝ) : ℕ :=
  max 1 (vertexSampleCount K (K - 1) δ δ)

/-- Unfolding formula for `sampleNetworkBound`. -/
theorem sampleNetworkBound_def (K : ℕ) (δ : ℝ) :
    sampleNetworkBound K δ = max 1 (vertexSampleCount K (K - 1) δ δ) := by
  rw [sampleNetworkBound]

/-- `sampleNetworkBound K δ` is always at least `1`. -/
theorem one_le_sampleNetworkBound (K : ℕ) (δ : ℝ) : 1 ≤ sampleNetworkBound K δ :=
  le_max_left 1 _

/-! ### 2. Independent Finite Product-Measure Concatenation and Padding -/

private def finAddArrowEquiv (a b : ℕ) (α : Type*) :
    (Fin (a + b) → α) ≃ (Fin a → α) × (Fin b → α) where
  toFun s := (s ∘ Fin.castAdd b, s ∘ Fin.natAdd a)
  invFun p := Fin.addCases p.1 p.2
  left_inv s := by
    ext k
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k <;> simp
  right_inv p := by
    ext i <;> simp

private lemma isProbabilityMeasure_fin_addCases {a b n : ℕ}
    (ν₁ : Fin a → MeasureTheory.Measure (Fin n))
    (ν₂ : Fin b → MeasureTheory.Measure (Fin n))
    (hν₁ : ∀ i, MeasureTheory.IsProbabilityMeasure (ν₁ i))
    (hν₂ : ∀ j, MeasureTheory.IsProbabilityMeasure (ν₂ j)) :
    ∀ k : Fin (a + b), MeasureTheory.IsProbabilityMeasure (Fin.addCases ν₁ ν₂ k) := by
  intro k
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
  · simpa only [Fin.addCases_left] using hν₁ i
  · simpa only [Fin.addCases_right] using hν₂ j

private lemma measureReal_pi_fin_addCases {a b n : ℕ}
    (ν₁ : Fin a → MeasureTheory.Measure (Fin n))
    (ν₂ : Fin b → MeasureTheory.Measure (Fin n))
    (hν₁ : ∀ i, MeasureTheory.IsProbabilityMeasure (ν₁ i))
    (hν₂ : ∀ j, MeasureTheory.IsProbabilityMeasure (ν₂ j))
    (E₁ : Set (Fin a → Fin n)) (E₂ : Set (Fin b → Fin n)) :
    (MeasureTheory.Measure.pi (Fin.addCases ν₁ ν₂)).real
        {s : Fin (a + b) → Fin n | (s ∘ Fin.castAdd b) ∈ E₁ ∧ (s ∘ Fin.natAdd a) ∈ E₂} =
      (MeasureTheory.Measure.pi ν₁).real E₁ * (MeasureTheory.Measure.pi ν₂).real E₂ := by
  classical
  let ν₁₂ : Fin (a + b) → MeasureTheory.Measure (Fin n) := Fin.addCases ν₁ ν₂
  have h1 : ∀ i, MeasureTheory.IsProbabilityMeasure (ν₁ i) := hν₁
  have h2 : ∀ j, MeasureTheory.IsProbabilityMeasure (ν₂ j) := hν₂
  have h12 : ∀ k, MeasureTheory.IsProbabilityMeasure (ν₁₂ k) :=
    isProbabilityMeasure_fin_addCases ν₁ ν₂ hν₁ hν₂
  let g₁ : (Fin a → Fin n) → ℝ :=
    E₁.indicator fun s₁ ↦ ∏ i : Fin a, (ν₁ i).real {s₁ i}
  let g₂ : (Fin b → Fin n) → ℝ :=
    E₂.indicator fun s₂ ↦ ∏ j : Fin b, (ν₂ j).real {s₂ j}
  change (MeasureTheory.Measure.pi ν₁₂).real
      {s : Fin (a + b) → Fin n | (s ∘ Fin.castAdd b) ∈ E₁ ∧ (s ∘ Fin.natAdd a) ∈ E₂} =
    (MeasureTheory.Measure.pi ν₁).real E₁ * (MeasureTheory.Measure.pi ν₂).real E₂
  rw [BooleanFunction.measureReal_pi_eq_sum, BooleanFunction.measureReal_pi_eq_sum,
    BooleanFunction.measureReal_pi_eq_sum]
  have hterm : ∀ s : Fin (a + b) → Fin n,
      {s' : Fin (a + b) → Fin n |
        (s' ∘ Fin.castAdd b) ∈ E₁ ∧ (s' ∘ Fin.natAdd a) ∈ E₂}.indicator
          (fun s' ↦ ∏ k : Fin (a + b), (ν₁₂ k).real {s' k}) s =
        g₁ (s ∘ Fin.castAdd b) * g₂ (s ∘ Fin.natAdd a) := by
    intro s
    by_cases hs₁ : (s ∘ Fin.castAdd b) ∈ E₁
    · by_cases hs₂ : (s ∘ Fin.natAdd a) ∈ E₂
      · have hs : s ∈ {s' : Fin (a + b) → Fin n |
            (s' ∘ Fin.castAdd b) ∈ E₁ ∧ (s' ∘ Fin.natAdd a) ∈ E₂} := ⟨hs₁, hs₂⟩
        simp only [Set.indicator_of_mem hs, g₁, g₂, Set.indicator_of_mem hs₁,
          Set.indicator_of_mem hs₂, Function.comp_apply]
        rw [Fin.prod_univ_add]
        simp only [ν₁₂, Fin.addCases_left, Fin.addCases_right]
      · have hs : s ∉ {s' : Fin (a + b) → Fin n |
            (s' ∘ Fin.castAdd b) ∈ E₁ ∧ (s' ∘ Fin.natAdd a) ∈ E₂} := fun h ↦ hs₂ h.2
        simp only [Set.indicator_of_notMem hs, g₂, Set.indicator_of_notMem hs₂, mul_zero]
    · have hs : s ∉ {s' : Fin (a + b) → Fin n |
          (s' ∘ Fin.castAdd b) ∈ E₁ ∧ (s' ∘ Fin.natAdd a) ∈ E₂} := fun h ↦ hs₁ h.1
      simp only [Set.indicator_of_notMem hs, g₁, Set.indicator_of_notMem hs₁, zero_mul]
  simp_rw [hterm]
  rw [← Equiv.sum_comp (finAddArrowEquiv a b (Fin n)).symm]
  have hcomp : ∀ p : (Fin a → Fin n) × (Fin b → Fin n),
      g₁ ((finAddArrowEquiv a b (Fin n)).symm p ∘ Fin.castAdd b) *
        g₂ ((finAddArrowEquiv a b (Fin n)).symm p ∘ Fin.natAdd a) =
      g₁ p.1 * g₂ p.2 := by
    intro p
    have hp := (finAddArrowEquiv a b (Fin n)).apply_symm_apply p
    have hp₁ : (finAddArrowEquiv a b (Fin n)).symm p ∘ Fin.castAdd b = p.1 :=
      congrArg Prod.fst hp
    have hp₂ : (finAddArrowEquiv a b (Fin n)).symm p ∘ Fin.natAdd a = p.2 :=
      congrArg Prod.snd hp
    rw [hp₁, hp₂]
  simp_rw [hcomp]
  rw [Fintype.sum_prod_type, ← Finset.sum_mul_sum]

private lemma one_sub_add_le_measureReal_pi_fin_addCases {a b n : ℕ}
    (ν₁ : Fin a → MeasureTheory.Measure (Fin n))
    (ν₂ : Fin b → MeasureTheory.Measure (Fin n))
    (hν₁ : ∀ i, MeasureTheory.IsProbabilityMeasure (ν₁ i))
    (hν₂ : ∀ j, MeasureTheory.IsProbabilityMeasure (ν₂ j))
    {ρ₁ ρ₂ : ℝ} {E₁ : Set (Fin a → Fin n)} {E₂ : Set (Fin b → Fin n)}
    (hE₁ : 1 - ρ₁ ≤ (MeasureTheory.Measure.pi ν₁).real E₁)
    (hE₂ : 1 - ρ₂ ≤ (MeasureTheory.Measure.pi ν₂).real E₂) :
    1 - (ρ₁ + ρ₂) ≤
      (MeasureTheory.Measure.pi (Fin.addCases ν₁ ν₂)).real
        {s : Fin (a + b) → Fin n | (s ∘ Fin.castAdd b) ∈ E₁ ∧ (s ∘ Fin.natAdd a) ∈ E₂} := by
  have h1 : ∀ i, MeasureTheory.IsProbabilityMeasure (ν₁ i) := hν₁
  have h2 : ∀ j, MeasureTheory.IsProbabilityMeasure (ν₂ j) := hν₂
  rw [measureReal_pi_fin_addCases ν₁ ν₂ hν₁ hν₂ E₁ E₂]
  have hp₁ : (MeasureTheory.Measure.pi ν₁).real E₁ ≤ 1 :=
    (MeasureTheory.measureReal_mono (Set.subset_univ E₁)).trans_eq MeasureTheory.probReal_univ
  have hp₂ : (MeasureTheory.Measure.pi ν₂).real E₂ ≤ 1 :=
    (MeasureTheory.measureReal_mono (Set.subset_univ E₂)).trans_eq MeasureTheory.probReal_univ
  nlinarith

private lemma measureReal_pi_cast {a b n : ℕ} (heq : a = b)
    (ν : Fin a → MeasureTheory.Measure (Fin n))
    (E : Set (Fin a → Fin n)) :
    (MeasureTheory.Measure.pi (fun k : Fin b ↦ ν (Fin.cast heq.symm k))).real
        {s : Fin b → Fin n | (s ∘ Fin.cast heq) ∈ E} =
      (MeasureTheory.Measure.pi ν).real E := by
  subst heq
  simp

private lemma exists_block_sampling_concat {m n : ℕ} (c : Fin m → ℕ)
    (ν : ∀ h : Fin m, Fin (c h) → MeasureTheory.Measure (Fin n))
    (hν : ∀ h l, MeasureTheory.IsProbabilityMeasure (ν h l)) :
    ∃ (ν_tot : Fin (∑ h : Fin m, c h) → MeasureTheory.Measure (Fin n))
      (_ : ∀ k, MeasureTheory.IsProbabilityMeasure (ν_tot k))
      (idx : ∀ h : Fin m, Fin (c h) → Fin (∑ i : Fin m, c i)),
      ∀ (ρ : Fin m → ℝ) (E : ∀ h : Fin m, Set (Fin (c h) → Fin n)),
        (∀ h : Fin m, 1 - ρ h ≤ (MeasureTheory.Measure.pi (ν h)).real (E h)) →
        1 - ∑ h : Fin m, ρ h ≤
          (MeasureTheory.Measure.pi ν_tot).real
            {s : Fin (∑ i : Fin m, c i) → Fin n | ∀ h : Fin m, (s ∘ idx h) ∈ E h} := by
  induction m with
  | zero =>
    have hsum0 : (∑ h : Fin 0, c h) = 0 := Finset.sum_empty
    let ν_tot : Fin (∑ h : Fin 0, c h) → MeasureTheory.Measure (Fin n) :=
      fun k ↦ Fin.elim0 (Fin.cast hsum0 k)
    have hν_tot : ∀ k, MeasureTheory.IsProbabilityMeasure (ν_tot k) :=
      fun k ↦ Fin.elim0 (Fin.cast hsum0 k)
    refine ⟨ν_tot, hν_tot, fun h ↦ h.elim0, fun ρ E _ ↦ ?_⟩
    have huniv : {s : Fin (∑ i : Fin 0, c i) → Fin n |
        ∀ h : Fin 0, (s ∘ h.elim0) ∈ E h} = Set.univ := by
      ext s
      simp
    rw [huniv, MeasureTheory.probReal_univ]
    simp
  | succ m ih =>
    let c' : Fin m → ℕ := fun h ↦ c (Fin.castSucc h)
    obtain ⟨ν_init, hν_init, idx_init, h_init⟩ :=
      ih c' (fun h ↦ ν (Fin.castSucc h)) (fun h l ↦ hν (Fin.castSucc h) l)
    let A : ℕ := ∑ h : Fin m, c' h
    let B : ℕ := c (Fin.last m)
    have heq : A + B = ∑ h : Fin (m + 1), c h := (Fin.sum_univ_castSucc c).symm
    let ν_pair : Fin (A + B) → MeasureTheory.Measure (Fin n) :=
      Fin.addCases ν_init (ν (Fin.last m))
    have hν_pair : ∀ k, MeasureTheory.IsProbabilityMeasure (ν_pair k) :=
      isProbabilityMeasure_fin_addCases ν_init (ν (Fin.last m)) hν_init (hν (Fin.last m))
    let ν_tot : Fin (∑ h : Fin (m + 1), c h) → MeasureTheory.Measure (Fin n) :=
      fun k ↦ ν_pair (Fin.cast heq.symm k)
    have hν_tot : ∀ k, MeasureTheory.IsProbabilityMeasure (ν_tot k) :=
      fun k ↦ hν_pair (Fin.cast heq.symm k)
    let idx : ∀ h : Fin (m + 1), Fin (c h) → Fin (∑ i : Fin (m + 1), c i) :=
      Fin.lastCases
        (fun l ↦ Fin.cast heq (Fin.natAdd A l))
        (fun h₀ l ↦ Fin.cast heq (Fin.castAdd B (idx_init h₀ l)))
    refine ⟨ν_tot, hν_tot, idx, fun ρ E hE ↦ ?_⟩
    let E₁ : Set (Fin A → Fin n) :=
      {s₁ : Fin A → Fin n | ∀ h₀ : Fin m, (s₁ ∘ idx_init h₀) ∈ E (Fin.castSucc h₀)}
    let E₂ : Set (Fin B → Fin n) := E (Fin.last m)
    have hE₁ : 1 - ∑ h₀ : Fin m, ρ (Fin.castSucc h₀) ≤
        (MeasureTheory.Measure.pi ν_init).real E₁ :=
      h_init (fun h₀ ↦ ρ (Fin.castSucc h₀)) (fun h₀ ↦ E (Fin.castSucc h₀))
        (fun h₀ ↦ hE (Fin.castSucc h₀))
    have hE₂ : 1 - ρ (Fin.last m) ≤ (MeasureTheory.Measure.pi (ν (Fin.last m))).real E₂ :=
      hE (Fin.last m)
    have hcomb := one_sub_add_le_measureReal_pi_fin_addCases ν_init (ν (Fin.last m))
      hν_init (hν (Fin.last m)) hE₁ hE₂
    have hset : {s : Fin (∑ i : Fin (m + 1), c i) → Fin n |
          ∀ h : Fin (m + 1), (s ∘ idx h) ∈ E h} =
        {s : Fin (∑ i : Fin (m + 1), c i) → Fin n |
          (s ∘ Fin.cast heq) ∈
            {s' : Fin (A + B) → Fin n |
              (s' ∘ Fin.castAdd B) ∈ E₁ ∧ (s' ∘ Fin.natAdd A) ∈ E₂}} := by
      ext s
      simp only [Set.mem_ofPred_eq, Fin.forall_fin_succ', E₁, E₂]
      have hlast : (s ∘ idx (Fin.last m)) = (s ∘ Fin.cast heq) ∘ Fin.natAdd A := by
        ext l
        simp [idx]
      have hcast : ∀ h₀ : Fin m,
          (s ∘ idx (Fin.castSucc h₀)) = ((s ∘ Fin.cast heq) ∘ Fin.castAdd B) ∘ idx_init h₀ := by
        intro h₀
        ext l
        simp [idx]
      simp_rw [hlast, hcast]
    rw [Fin.sum_univ_castSucc, hset, measureReal_pi_cast heq ν_pair]
    exact hcomb

private lemma exists_padded_sampling_estimator {a b n : ℕ} [NeZero n] (hab : a ≤ b)
    (ν : Fin a → MeasureTheory.Measure (Fin n))
    (hν : ∀ i, MeasureTheory.IsProbabilityMeasure (ν i))
    (Φ : (Fin a → Fin n) → (Fin a → Bool) → ℝ)
    (hΦ_range : ∀ s α, Φ s α ∈ Set.Icc (0 : ℝ) 1) :
    ∃ (ν_pad : Fin b → MeasureTheory.Measure (Fin n))
      (_ : ∀ j, MeasureTheory.IsProbabilityMeasure (ν_pad j))
      (Φ_pad : (Fin b → Fin n) → (Fin b → Bool) → ℝ),
      (∀ s α, Φ_pad s α ∈ Set.Icc (0 : ℝ) 1) ∧
        ∀ (x : Fin n → Bool) (y δ : ℝ),
          (MeasureTheory.Measure.pi ν_pad).real
              {s : Fin b → Fin n | |Φ_pad s (x ∘ s) - y| ≤ δ} =
            (MeasureTheory.Measure.pi ν).real
              {s₀ : Fin a → Fin n | |Φ s₀ (x ∘ s₀) - y| ≤ δ} := by
  have heq : a + (b - a) = b := Nat.add_sub_of_le hab
  let ν₂ : Fin (b - a) → MeasureTheory.Measure (Fin n) :=
    fun _ ↦ MeasureTheory.Measure.dirac 0
  have hν₂ : ∀ j, MeasureTheory.IsProbabilityMeasure (ν₂ j) :=
    fun _ ↦ MeasureTheory.Measure.dirac.isProbabilityMeasure
  let ν_pair : Fin (a + (b - a)) → MeasureTheory.Measure (Fin n) := Fin.addCases ν ν₂
  have hν_pair : ∀ k, MeasureTheory.IsProbabilityMeasure (ν_pair k) :=
    isProbabilityMeasure_fin_addCases ν ν₂ hν hν₂
  let ν_pad : Fin b → MeasureTheory.Measure (Fin n) := fun k ↦ ν_pair (Fin.cast heq.symm k)
  have hν_pad : ∀ k, MeasureTheory.IsProbabilityMeasure (ν_pad k) :=
    fun k ↦ hν_pair (Fin.cast heq.symm k)
  let proj : ∀ {α : Type}, (Fin b → α) → (Fin a → α) :=
    fun s ↦ (s ∘ Fin.cast heq) ∘ Fin.castAdd (b - a)
  refine ⟨ν_pad, hν_pad, fun s α ↦ Φ (proj s) (proj α), fun s α ↦ hΦ_range _ _, fun x y δ ↦ ?_⟩
  let E₁ : Set (Fin a → Fin n) := {s₀ : Fin a → Fin n | |Φ s₀ (x ∘ s₀) - y| ≤ δ}
  have hset : {s : Fin b → Fin n | |Φ (proj s) (proj (x ∘ s)) - y| ≤ δ} =
      {s : Fin b → Fin n |
        (s ∘ Fin.cast heq) ∈
          {s' : Fin (a + (b - a)) → Fin n |
            (s' ∘ Fin.castAdd (b - a)) ∈ E₁ ∧
              (s' ∘ Fin.natAdd a) ∈ (Set.univ : Set (Fin (b - a) → Fin n))}} := by
    ext s
    simp [proj, E₁, Function.comp_def]
  rw [hset, measureReal_pi_cast heq ν_pair,
    measureReal_pi_fin_addCases ν ν₂ hν hν₂ E₁ Set.univ,
    MeasureTheory.probReal_univ, mul_one]

/-! ### 3. Topological Decomposition and Sampling a Bounded-Lipschitz Network -/

private lemma sum_preds_eq_add_sum_fin {n : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (net : NeuralDAG n V) (e : Fin (Fintype.card V) ≃ V)
    (he_lt : ∀ i j : Fin (Fintype.card V), Sum.inr (e i) ∈ net.preds (e j) → i < j)
    {m : ℕ} (hm : m < Fintype.card V) (g : Fin n ⊕ V → ℝ) :
    ∑ u ∈ net.preds (e ⟨m, hm⟩), g u =
      (∑ i : Fin n, if Sum.inl i ∈ net.preds (e ⟨m, hm⟩) then g (Sum.inl i) else 0) +
        ∑ h : Fin m,
          if Sum.inr (e ⟨h.1, h.2.trans hm⟩) ∈ net.preds (e ⟨m, hm⟩) then
            g (Sum.inr (e ⟨h.1, h.2.trans hm⟩))
          else 0 := by
  classical
  let v : V := e ⟨m, hm⟩
  have huniv : ∑ u ∈ net.preds v, g u =
      ∑ u : Fin n ⊕ V, if u ∈ net.preds v then g u else 0 := by
    rw [← Finset.sum_filter, Finset.filter_univ_mem]
  rw [huniv, Fintype.sum_sum_type]
  congr 1
  rw [← Equiv.sum_comp e]
  let emb : Fin m ↪ Fin (Fintype.card V) := Fin.castLEEmb hm.le
  have hmap : (∑ h : Fin m,
        if Sum.inr (e ⟨h.1, h.2.trans hm⟩) ∈ net.preds v then
          g (Sum.inr (e ⟨h.1, h.2.trans hm⟩))
        else 0) =
      ∑ idx ∈ Finset.univ.map emb,
        if Sum.inr (e idx) ∈ net.preds v then g (Sum.inr (e idx)) else 0 := by
    rw [Finset.sum_map]
    rfl
  rw [hmap]
  refine (Finset.sum_subset (Finset.subset_univ _) fun idx _ hnotMem ↦ ?_).symm
  have hnot_pred : Sum.inr (e idx) ∉ net.preds v := by
    intro hmem
    have hlt : idx < ⟨m, hm⟩ := he_lt idx ⟨m, hm⟩ hmem
    apply hnotMem
    rw [Finset.mem_map]
    exact ⟨⟨idx.1, hlt⟩, Finset.mem_univ _, rfl⟩
  simp [hnot_pred]

private lemma abs_act_est_sub_le {m K : ℕ} (hK_pos : (0 : ℝ) < (K : ℝ))
    {σ : ℝ → ℝ} (hlip : LipschitzWith (K : NNReal) σ)
    {w : Fin m → ℝ} (hw : ∑ h : Fin m, |w h| ≤ (K : ℝ))
    {τ est_dir L_dir : ℝ} (hτ_pos : 0 < τ)
    {est_sub val_sub : Fin m → ℝ}
    (h1 : |est_dir - L_dir| ≤ τ / (2 * (K : ℝ)))
    (h2 : ∀ h : Fin m, |est_sub h - val_sub h| ≤ τ / (2 * (K : ℝ) ^ 2)) :
    |σ (est_dir + ∑ h : Fin m, w h * est_sub h) -
      σ (L_dir + ∑ h : Fin m, w h * val_sub h)| ≤ τ := by
  let γ : ℝ := τ / (2 * (K : ℝ))
  let τ_sub : ℝ := τ / (2 * (K : ℝ) ^ 2)
  have hτ_sub_nonneg : 0 ≤ τ_sub := div_nonneg hτ_pos.le (by positivity)
  let L_hat : ℝ := est_dir + ∑ h : Fin m, w h * est_sub h
  let L_exact : ℝ := L_dir + ∑ h : Fin m, w h * val_sub h
  have hdiff_eq : L_hat - L_exact =
      (est_dir - L_dir) + ∑ h : Fin m, w h * (est_sub h - val_sub h) := by
    dsimp only [L_hat, L_exact]
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib]
    ring
  have hsub_err : |∑ h : Fin m, w h * (est_sub h - val_sub h)| ≤ (K : ℝ) * τ_sub := by
    calc |∑ h : Fin m, w h * (est_sub h - val_sub h)|
        ≤ ∑ h : Fin m, |w h * (est_sub h - val_sub h)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ h : Fin m, |w h| * |est_sub h - val_sub h| :=
          Finset.sum_congr rfl fun h _ ↦ abs_mul _ _
      _ ≤ ∑ h : Fin m, |w h| * τ_sub :=
          Finset.sum_le_sum fun h _ ↦ mul_le_mul_of_nonneg_left (h2 h) (abs_nonneg _)
      _ = (∑ h : Fin m, |w h|) * τ_sub := (Finset.sum_mul _ _ _).symm
      _ ≤ (K : ℝ) * τ_sub := mul_le_mul_of_nonneg_right hw hτ_sub_nonneg
  have hL_err : |L_hat - L_exact| ≤ γ + (K : ℝ) * τ_sub := by
    rw [hdiff_eq]
    exact (abs_add_le _ _).trans (add_le_add h1 hsub_err)
  have hact_lip : |σ L_hat - σ L_exact| ≤ (K : ℝ) * |L_hat - L_exact| := by
    simpa only [Real.dist_eq, NNReal.coe_natCast] using hlip.dist_le_mul L_hat L_exact
  have hK_cancel : (K : ℝ) * (γ + (K : ℝ) * τ_sub) = τ := by
    dsimp only [γ, τ_sub]
    field_simp [hK_pos.ne']
    ring
  calc |σ L_hat - σ L_exact|
      ≤ (K : ℝ) * |L_hat - L_exact| := hact_lip
    _ ≤ (K : ℝ) * (γ + (K : ℝ) * τ_sub) := mul_le_mul_of_nonneg_left hL_err hK_pos.le
    _ = τ := hK_cancel

private lemma exists_vertex_sampling_reconstruction
    {n K : ℕ} [NeZero n] {V : Type*} [Fintype V] {net : NeuralDAG n V}
    (hK : net.HasComplexityLe K) (e : Fin (Fintype.card V) ≃ V)
    (he_lt : ∀ i j : Fin (Fintype.card V), Sum.inr (e i) ∈ net.preds (e j) → i < j)
    (m : ℕ) (hm : m < Fintype.card V) {τ ρ : ℝ}
    (hτ : τ ∈ Set.Ioo (0 : ℝ) 1) (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ (ν : Fin (vertexSampleCount K m τ ρ) → MeasureTheory.Measure (Fin n))
      (_ : ∀ l, MeasureTheory.IsProbabilityMeasure (ν l))
      (Φ : (Fin (vertexSampleCount K m τ ρ) → Fin n) →
        (Fin (vertexSampleCount K m τ ρ) → Bool) → ℝ),
      (∀ s α, Φ s α ∈ Set.Icc (0 : ℝ) 1) ∧
        ∀ x : Fin n → Bool,
          1 - ρ ≤ (MeasureTheory.Measure.pi ν).real
            {s | |Φ s (x ∘ s) -
              net.evalVertex (fun i ↦ BooleanFunction.boolToReal (x i))
                (Sum.inr (e ⟨m, hm⟩))| ≤ τ} := by
  classical
  have hK_pos : 0 < K := hK.pos
  have hK_one : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK_pos
  have hK_real_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK_pos
  have hK_parts := hK
  rw [NeuralDAG.hasComplexityLe_def] at hK_parts
  rcases hK_parts with ⟨hacyc, hcard, hrange, hweight, hlip⟩
  induction m using Nat.strong_induction_on generalizing τ ρ with
  | ind m ih =>
    let v : V := e ⟨m, hm⟩
    let γ : ℝ := τ / (2 * (K : ℝ))
    let τ_sub : ℝ := τ / (2 * (K : ℝ) ^ 2)
    let ρ_sub : ℝ := ρ / (2 * (K : ℝ))
    have hγ : γ ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨div_pos hτ.1 (by positivity),
        (div_lt_one (by positivity)).mpr (by linarith [hτ.2, hK_one])⟩
    have hρ_dir : ρ / 2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hρ.1], by linarith [hρ.2]⟩
    have hτ_sub : τ_sub ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨div_pos hτ.1 (by positivity),
        (div_lt_one (by positivity)).mpr (by nlinarith [hτ.2, hK_one])⟩
    have hρ_sub : ρ_sub ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨div_pos hρ.1 (by positivity),
        (div_lt_one (by positivity)).mpr (by linarith [hρ.2, hK_one])⟩
    let c : ℝ := net.bias v
    let w_in : Fin n → ℝ :=
      fun i ↦ if Sum.inl i ∈ net.preds v then net.weight v (Sum.inl i) else 0
    let w_sub : Fin m → ℝ := fun h ↦
      if Sum.inr (e ⟨h.1, h.2.trans hm⟩) ∈ net.preds v then
        net.weight v (Sum.inr (e ⟨h.1, h.2.trans hm⟩))
      else 0
    have hw_split : ∑ u ∈ net.preds v, |net.weight v u| =
        (∑ i : Fin n, |w_in i|) + ∑ h : Fin m, |w_sub h| := by
      rw [sum_preds_eq_add_sum_fin net e he_lt hm (fun u ↦ |net.weight v u|)]
      congr 1
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        dsimp only [w_in, v]; split_ifs <;> simp
      · refine Finset.sum_congr rfl fun h _ ↦ ?_
        dsimp only [w_sub, v]; split_ifs <;> simp
    have hw_in_nonneg : 0 ≤ ∑ i : Fin n, |w_in i| :=
      Finset.sum_nonneg fun i _ ↦ abs_nonneg _
    have hw_sub_nonneg : 0 ≤ ∑ h : Fin m, |w_sub h| :=
      Finset.sum_nonneg fun h _ ↦ abs_nonneg _
    have hw_in_le : |c| + ∑ i : Fin n, |w_in i| ≤ (K : ℝ) := by
      have htot := hweight v; rw [hw_split] at htot; linarith [abs_nonneg c]
    have hw_sub_le : ∑ h : Fin m, |w_sub h| ≤ (K : ℝ) := by
      have htot := hweight v; rw [hw_split] at htot; linarith [abs_nonneg c]
    obtain ⟨ν_dir, hν_dir, est_dir, hest_dir⟩ :=
      ProbabilityTheory.exists_fixed_affine_sampling_estimator hK_one hγ hρ_dir c w_in
    choose ν_sub hν_sub Φ_sub _ hΦ_sub_prob using
      fun h : Fin m ↦ ih h.1 h.2 (h.2.trans hm) hτ_sub hρ_sub
    let r_dir : ℕ := ProbabilityTheory.affineSampleCount (K : ℝ) γ (ρ / 2)
    let c_sub : Fin m → ℕ := fun h ↦ vertexSampleCount K h.1 τ_sub ρ_sub
    obtain ⟨ν_allSub, hν_allSub, idx_sub, h_allSub⟩ :=
      exists_block_sampling_concat c_sub ν_sub hν_sub
    have heq_len : r_dir + ∑ h : Fin m, c_sub h = vertexSampleCount K m τ ρ :=
      (vertexSampleCount_eq K m τ ρ).symm
    let ν_pair : Fin (r_dir + ∑ h : Fin m, c_sub h) → MeasureTheory.Measure (Fin n) :=
      Fin.addCases ν_dir ν_allSub
    have hν_pair : ∀ k, MeasureTheory.IsProbabilityMeasure (ν_pair k) :=
      isProbabilityMeasure_fin_addCases ν_dir ν_allSub hν_dir hν_allSub
    let ν_tot : Fin (vertexSampleCount K m τ ρ) → MeasureTheory.Measure (Fin n) :=
      fun k ↦ ν_pair (Fin.cast heq_len.symm k)
    let Φ_tot : (Fin (vertexSampleCount K m τ ρ) → Fin n) →
        (Fin (vertexSampleCount K m τ ρ) → Bool) → ℝ := fun s α ↦
      let s' := s ∘ Fin.cast heq_len
      let α' := α ∘ Fin.cast heq_len
      net.act v (est_dir (s' ∘ Fin.castAdd (∑ h : Fin m, c_sub h))
          (fun l ↦ BooleanFunction.boolToReal ((α' ∘ Fin.castAdd (∑ h : Fin m, c_sub h)) l)) +
        ∑ h : Fin m, w_sub h *
          Φ_sub h ((s' ∘ Fin.natAdd r_dir) ∘ idx_sub h) ((α' ∘ Fin.natAdd r_dir) ∘ idx_sub h))
    refine ⟨ν_tot, fun k ↦ hν_pair (Fin.cast heq_len.symm k), Φ_tot,
      fun _ _ ↦ hrange v _, fun x ↦ ?_⟩
    let z : Fin n → ℝ := fun i ↦ BooleanFunction.boolToReal (x i)
    let E_dir : Set (Fin r_dir → Fin n) :=
      {I : Fin r_dir → Fin n | |est_dir I (z ∘ I) - (c + ∑ i : Fin n, w_in i * z i)| ≤ γ}
    let E_sub : ∀ h : Fin m, Set (Fin (c_sub h) → Fin n) := fun h ↦
      {s_h : Fin (c_sub h) → Fin n |
        |Φ_sub h s_h (x ∘ s_h) - net.evalVertex z (Sum.inr (e ⟨h.1, h.2.trans hm⟩))| ≤ τ_sub}
    let E_rest : Set (Fin (∑ h : Fin m, c_sub h) → Fin n) :=
      {s_rest | ∀ h : Fin m, (s_rest ∘ idx_sub h) ∈ E_sub h}
    have hprob_joint := one_sub_add_le_measureReal_pi_fin_addCases ν_dir ν_allSub hν_dir hν_allSub
      (hest_dir z (fun i ↦ BooleanFunction.boolToReal_mem_Icc (x i)) hw_in_le)
      (h_allSub (fun _ ↦ ρ_sub) E_sub (fun h ↦ hΦ_sub_prob h x))
    let Joint : Set (Fin (vertexSampleCount K m τ ρ) → Fin n) :=
      {s | (s ∘ Fin.cast heq_len) ∈
        {s' : Fin (r_dir + ∑ h : Fin m, c_sub h) → Fin n |
          (s' ∘ Fin.castAdd (∑ h : Fin m, c_sub h)) ∈ E_dir ∧ (s' ∘ Fin.natAdd r_dir) ∈ E_rest}}
    have hJoint_meas : 1 - (ρ / 2 + ∑ _h : Fin m, ρ_sub) ≤
        (MeasureTheory.Measure.pi ν_tot).real Joint := by
      dsimp only [Joint, ν_tot]
      rw [measureReal_pi_cast heq_len ν_pair]
      exact hprob_joint
    have hρ_sum_le : ρ / 2 + ∑ _h : Fin m, ρ_sub ≤ ρ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hm_le_K : (m : ℝ) ≤ (K : ℝ) := Nat.cast_le.mpr (hm.le.trans hcard)
      have hmul_le : (m : ℝ) * ρ_sub ≤ (K : ℝ) * ρ_sub :=
        mul_le_mul_of_nonneg_right hm_le_K hρ_sub.1.le
      have hK_ρ : (K : ℝ) * ρ_sub = ρ / 2 := by dsimp only [ρ_sub]; field_simp [hK_real_pos.ne']
      linarith
    have hL_decomp : net.bias v + ∑ u ∈ net.preds v, net.weight v u * net.evalVertex z u =
        (c + ∑ i : Fin n, w_in i * z i) +
          ∑ h : Fin m, w_sub h * net.evalVertex z (Sum.inr (e ⟨h.1, h.2.trans hm⟩)) := by
      rw [sum_preds_eq_add_sum_fin net e he_lt hm (fun u ↦ net.weight v u * net.evalVertex z u),
        ← add_assoc]
      congr 1
      · congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        dsimp only [w_in, v]; split_ifs <;> simp [z]
      · refine Finset.sum_congr rfl fun h _ ↦ ?_
        dsimp only [w_sub, v]; split_ifs <;> ring
    have hsub_good : Joint ⊆ {s | |Φ_tot s (x ∘ s) - net.evalVertex z (Sum.inr v)| ≤ τ} := by
      rintro s ⟨hs_dir, hs_rest⟩
      rw [Set.mem_ofPred_eq, hacyc.evalVertex_inr z v, hL_decomp]
      exact abs_act_est_sub_le hK_real_pos (hlip v) hw_sub_le hτ.1 hs_dir hs_rest
    calc 1 - ρ ≤ 1 - (ρ / 2 + ∑ _h : Fin m, ρ_sub) := by linarith
      _ ≤ (MeasureTheory.Measure.pi ν_tot).real Joint := hJoint_meas
      _ ≤ (MeasureTheory.Measure.pi ν_tot).real
            {s | |Φ_tot s (x ∘ s) - net.evalVertex z (Sum.inr v)| ≤ τ} :=
          MeasureTheory.measureReal_mono hsub_good

/-- Explicit-bound coordinate-sampling reconstruction for any `NeuralDAG` of complexity at most
`K` on `n > 0` Boolean inputs: `sampleNetworkBound K δ` independent coordinate samples suffice to
reconstruct `net.eval x` within `δ` with probability at least `1 - δ`. -/
theorem NeuralDAG.HasComplexityLe.exists_sampling_reconstruction
    {n K : ℕ} (hn : 0 < n) {V : Type*} [Fintype V] {net : NeuralDAG n V}
    (hK : net.HasComplexityLe K) {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ (ν : Fin (sampleNetworkBound K δ) → MeasureTheory.Measure (Fin n))
      (_ : ∀ j, MeasureTheory.IsProbabilityMeasure (ν j))
      (Φ : (Fin (sampleNetworkBound K δ) → Fin n) →
        (Fin (sampleNetworkBound K δ) → Bool) → ℝ),
      (∀ s α, Φ s α ∈ Set.Icc (0 : ℝ) 1) ∧
        ∀ x : Fin n → Bool,
          1 - δ ≤ (MeasureTheory.Measure.pi ν).real
            {s : Fin (sampleNetworkBound K δ) → Fin n | |Φ s (x ∘ s) - net.eval x| ≤ δ} := by
  have : NeZero n := ⟨hn.ne'⟩
  have hK_parts := hK
  rw [NeuralDAG.hasComplexityLe_def] at hK_parts
  rcases hK_parts with ⟨hacyc, hcard, -, -, -⟩
  obtain ⟨e, he_lt⟩ := hacyc.exists_equiv_fin_lt
  let j_out : Fin (Fintype.card V) := e.symm net.output
  obtain ⟨ν₀, hν₀, Φ₀, hΦ₀_range, hΦ₀_prob⟩ :=
    exists_vertex_sampling_reconstruction hK e he_lt j_out.1 j_out.2 hδ hδ
  have hj_le : j_out.1 ≤ K - 1 := by
    have hj_lt : j_out.1 < K := j_out.2.trans_le hcard
    omega
  have hr_le : vertexSampleCount K j_out.1 δ δ ≤ sampleNetworkBound K δ :=
    (vertexSampleCount_mono K hj_le δ δ).trans (le_max_right 1 _)
  obtain ⟨ν_pad, hν_pad, Φ_pad, hΦ_pad_range, hΦ_pad_eq⟩ :=
    exists_padded_sampling_estimator hr_le ν₀ hν₀ Φ₀ hΦ₀_range
  refine ⟨ν_pad, hν_pad, Φ_pad, hΦ_pad_range, fun x ↦ ?_⟩
  rw [hΦ_pad_eq]
  have hout : e ⟨j_out.1, j_out.2⟩ = net.output := e.apply_symm_apply net.output
  have heval : net.eval x =
      net.evalVertex (fun i ↦ BooleanFunction.boolToReal (x i))
        (Sum.inr (e ⟨j_out.1, j_out.2⟩)) := by
    rw [NeuralDAG.eval_def, NeuralDAG.evalReal_def, hout]
  rw [heval]
  exact hΦ₀_prob x

/-- **Sampling a bounded-Lipschitz neural network**: for every complexity bound `K : ℕ` and
`δ ∈ (0, 1)`, there exists a dimension-free sample count `r ≥ 1` such that for every input
dimension `n > 0` and every `NeuralDAG` on `n` inputs of complexity at most `K`, there exist `r`
coordinate-sampling probability measures `ν` on `Fin n` and `[0, 1]`-valued deterministic
reconstructions `Φ` recovering `net.eval x` within `δ` with probability at least `1 - δ`. -/
theorem exists_network_sampling_reconstruction
    (K : ℕ) {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ r : ℕ, 1 ≤ r ∧
      ∀ {n : ℕ}, 0 < n →
        ∀ {V : Type*} [Fintype V] (net : NeuralDAG n V),
          net.HasComplexityLe K →
          ∃ (ν : Fin r → MeasureTheory.Measure (Fin n))
            (_ : ∀ j, MeasureTheory.IsProbabilityMeasure (ν j))
            (Φ : (Fin r → Fin n) → (Fin r → Bool) → ℝ),
            (∀ s α, Φ s α ∈ Set.Icc (0 : ℝ) 1) ∧
              ∀ x : Fin n → Bool,
                1 - δ ≤ (MeasureTheory.Measure.pi ν).real
                  {s : Fin r → Fin n | |Φ s (x ∘ s) - net.eval x| ≤ δ} := by
  refine ⟨sampleNetworkBound K δ, one_le_sampleNetworkBound K δ, ?_⟩
  intro n hn V _ net hK
  exact hK.exists_sampling_reconstruction hn hδ

end NeuralNetwork

namespace BooleanFunction

open NeuralNetwork

/-! ### 4. From Bounded Neural Networks to Holography -/

/-- **Neural representation implies holography (explicit bound)**: for `0 < n` and `ε ∈ (0, 1)`,
every function `f : (Fin n → Bool) → ℝ` with the `(K, ε)`-bounded neural-network property is
`(sampleNetworkBound K ε, 3 * ε)`-holographic. -/
theorem HasBoundedNNProperty.isHolographic
    {n K : ℕ} {ε : ℝ} {f : (Fin n → Bool) → ℝ}
    (hn : 0 < n) (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    (hnn : HasBoundedNNProperty K ε f) :
    IsHolographic (sampleNetworkBound K ε) (3 * ε) f := by
  rw [hasBoundedNNProperty_def] at hnn
  obtain ⟨V, _, net, hK, happ⟩ := hnn
  obtain ⟨ν, hν, Φ, hΦ_range, hΦ_prob⟩ := hK.exists_sampling_reconstruction hn hε
  rw [isHolographic_def]
  refine ⟨ν, hν, Φ, hΦ_range, fun x ↦ ?_⟩
  have hsub : {s : Fin (sampleNetworkBound K ε) → Fin n | |Φ s (x ∘ s) - net.eval x| ≤ ε} ⊆
      {s : Fin (sampleNetworkBound K ε) → Fin n | |f x - Φ s (x ∘ s)| ≤ 3 * ε} := by
    intro s hs
    rw [Set.mem_ofPred_eq] at hs ⊢
    have hfx := happ x
    have htri : |f x - Φ s (x ∘ s)| ≤ |f x - net.eval x| + |net.eval x - Φ s (x ∘ s)| :=
      abs_sub_le (f x) (net.eval x) (Φ s (x ∘ s))
    rw [abs_sub_comm (net.eval x) (Φ s (x ∘ s))] at htri
    linarith [hε.1]
  calc 1 - 3 * ε ≤ 1 - ε := by linarith [hε.1]
    _ ≤ (MeasureTheory.Measure.pi ν).real
          {s : Fin (sampleNetworkBound K ε) → Fin n | |Φ s (x ∘ s) - net.eval x| ≤ ε} :=
        hΦ_prob x
    _ ≤ (MeasureTheory.Measure.pi ν).real
          {s : Fin (sampleNetworkBound K ε) → Fin n | |f x - Φ s (x ∘ s)| ≤ 3 * ε} :=
        MeasureTheory.measureReal_mono hsub

/-- **Neural representation implies holography**: for every complexity bound `K : ℕ` and
`ε ∈ (0, 1)`, there exists `k : ℕ` depending only on `K` and `ε` such that in every positive input
dimension `n > 0`, every function with the `(K, ε)`-bounded neural-network property is
`(k, 3 * ε)`-holographic. -/
theorem exists_isHolographic_of_hasBoundedNNProperty
    (K : ℕ) {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ k : ℕ, ∀ {n : ℕ}, 0 < n → ∀ {f : (Fin n → Bool) → ℝ},
      HasBoundedNNProperty K ε f → IsHolographic k (3 * ε) f := by
  refine ⟨sampleNetworkBound K ε, ?_⟩
  intro n hn f hnn
  exact hnn.isHolographic hn hε

/-- The bounded neural-network property qualitatively implies the holographic property on fuzzy
Boolean functions. -/
theorem qualitativelyImplies_hasBoundedNNProperty_isHolographic :
    QualitativelyImplies HasBoundedNNProperty IsHolographic := by
  rw [qualitativelyImplies_def]
  intro ε hε
  let δ : ℝ := min (ε / 3) (1 / 2)
  have hδ_pos : 0 < δ := lt_min (by linarith) (by norm_num)
  have hδ_lt_one : δ < 1 := (min_le_right (ε / 3) (1 / 2)).trans_lt (by norm_num)
  have h3δ_le : 3 * δ ≤ ε := by
    have hle : δ ≤ ε / 3 := min_le_left (ε / 3) (1 / 2)
    linarith
  refine ⟨δ, hδ_pos, fun K ↦ ⟨sampleNetworkBound K δ, ?_⟩⟩
  intro n hn f _ hnn
  exact (hnn.isHolographic hn ⟨hδ_pos, hδ_lt_one⟩).mono_eps h3δ_le

/-! ### 5. Concrete Non-Vacuity Witness on a Two-Neuron `NeuralDAG` on `Fin 4` -/

private noncomputable def twoNeuronWitnessDAG : NeuralDAG 4 (Fin 2) where
  preds v := if v = 0 then {Sum.inl 0, Sum.inl 1} else {Sum.inr 0, Sum.inl 2, Sum.inl 3}
  bias v := if v = 0 then 0 else 1 / 4
  weight v u :=
    if v = 0 then
      match u with
      | Sum.inl 0 => 1 / 2
      | Sum.inl 1 => 1 / 2
      | _ => 0
    else
      match u with
      | Sum.inr 0 => 1 / 2
      | Sum.inl 2 => 1 / 4
      | Sum.inl 3 => -1 / 4
      | _ => 0
  act v := if v = 0 then clipSq else clipIcc
  output := 1

private lemma twoNeuronWitnessDAG_isAcyclic : twoNeuronWitnessDAG.IsAcyclic := by
  rw [NeuralDAG.isAcyclic_iff_nonInput]
  have hstep : ∀ u v : Fin 2, twoNeuronWitnessDAG.NonInputEdge u v → u < v := by
    intro u v huv
    rw [NeuralDAG.nonInputEdge_iff] at huv
    fin_cases u <;> fin_cases v <;> simp [twoNeuronWitnessDAG] at huv ⊢
  have htrans : ∀ u v : Fin 2, Relation.TransGen twoNeuronWitnessDAG.NonInputEdge u v → u < v := by
    intro u v h
    induction h with
    | single hs => exact hstep _ _ hs
    | tail _ hs ih => exact ih.trans (hstep _ _ hs)
  exact fun v hv ↦ lt_irrefl v (htrans v v hv)

private lemma twoNeuronWitnessDAG_hasComplexityLe : twoNeuronWitnessDAG.HasComplexityLe 2 := by
  rw [NeuralDAG.hasComplexityLe_def]
  refine ⟨twoNeuronWitnessDAG_isAcyclic, by simp, ?_, ?_, ?_⟩
  · intro v t
    fin_cases v
    · exact clipSq_mem_Icc t
    · exact clipIcc_mem_Icc t
  · intro v
    fin_cases v
    · dsimp
      have h0 : twoNeuronWitnessDAG.preds 0 = {Sum.inl 0, Sum.inl 1} := rfl
      rw [h0]
      norm_num [twoNeuronWitnessDAG]
    · dsimp
      have h1 : twoNeuronWitnessDAG.preds 1 = {Sum.inr 0, Sum.inl 2, Sum.inl 3} := rfl
      rw [h1]
      norm_num [twoNeuronWitnessDAG]
  · intro v
    fin_cases v
    · simpa [twoNeuronWitnessDAG] using lipschitzWith_clipSq
    · simpa [twoNeuronWitnessDAG] using
        lipschitzWith_clipIcc.weaken (by norm_num : (1 : NNReal) ≤ 2)

/-- Concrete non-vacuity witness on `Fin 4`: a 1-hidden-layer, 2-neuron `NeuralDAG` (with
nonlinear `clipSq` hidden activation, skip connections, and mixed-sign weights) of complexity at
most `2` computes a non-constant fuzzy Boolean function that satisfies
`HasBoundedNNProperty 2 (1 / 8)` and is `(sampleNetworkBound 2 (1 / 8), 3 / 8)`-holographic. -/
theorem exists_two_neuron_network_holographic_witness_four :
    ∃ net : NeuralDAG 4 (Fin 2),
      net.HasComplexityLe 2 ∧
        net.eval (fun _ ↦ false) = 1 / 4 ∧
        net.eval ![true, true, true, false] = 1 ∧
        HasBoundedNNProperty 2 (1 / 8) net.eval ∧
        IsHolographic (sampleNetworkBound 2 (1 / 8)) (3 / 8) net.eval := by
  refine ⟨twoNeuronWitnessDAG, twoNeuronWitnessDAG_hasComplexityLe, ?_, ?_, ?_, ?_⟩
  · rw [NeuralDAG.eval_def, NeuralDAG.evalReal_def]
    have hout : twoNeuronWitnessDAG.output = 1 := rfl
    rw [hout, twoNeuronWitnessDAG_isAcyclic.evalVertex_inr]
    have hv0 : twoNeuronWitnessDAG.evalVertex
        (fun _ : Fin 4 ↦ (0 : ℝ)) (Sum.inr 0) = 0 := by
      rw [twoNeuronWitnessDAG_isAcyclic.evalVertex_inr]
      have hp0 : twoNeuronWitnessDAG.preds 0 = {Sum.inl 0, Sum.inl 1} := rfl
      have hb0 : twoNeuronWitnessDAG.bias 0 = 0 := rfl
      have ha0 : twoNeuronWitnessDAG.act 0 = clipSq := rfl
      rw [hp0, hb0, ha0]
      simp [clipSq_of_mem_Icc]
    have hp1 : twoNeuronWitnessDAG.preds 1 = {Sum.inr 0, Sum.inl 2, Sum.inl 3} := rfl
    have hb1 : twoNeuronWitnessDAG.bias 1 = 1 / 4 := rfl
    have ha1 : twoNeuronWitnessDAG.act 1 = clipIcc := rfl
    rw [hp1, hb1, ha1]
    simp only [Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, Sum.inl.injEq,
      Fin.reduceEq, or_self, not_false_eq_true, Finset.sum_insert, Finset.sum_singleton,
      NeuralDAG.evalVertex_inl, boolToReal_false, mul_zero, add_zero]
    rw [hv0, mul_zero, add_zero]
    exact clipIcc_of_mem_Icc ⟨by norm_num, by norm_num⟩
  · rw [NeuralDAG.eval_def, NeuralDAG.evalReal_def]
    have hout : twoNeuronWitnessDAG.output = 1 := rfl
    rw [hout, twoNeuronWitnessDAG_isAcyclic.evalVertex_inr]
    let x₁ : Fin 4 → Bool := ![true, true, true, false]
    let z₁ : Fin 4 → ℝ := fun i ↦ boolToReal (x₁ i)
    have hv0 : twoNeuronWitnessDAG.evalVertex z₁ (Sum.inr 0) = 1 := by
      rw [twoNeuronWitnessDAG_isAcyclic.evalVertex_inr]
      have hp0 : twoNeuronWitnessDAG.preds 0 = {Sum.inl 0, Sum.inl 1} := rfl
      have hb0 : twoNeuronWitnessDAG.bias 0 = 0 := rfl
      have ha0 : twoNeuronWitnessDAG.act 0 = clipSq := rfl
      have hw00 : twoNeuronWitnessDAG.weight 0 (Sum.inl 0) = 1 / 2 := rfl
      have hw01 : twoNeuronWitnessDAG.weight 0 (Sum.inl 1) = 1 / 2 := rfl
      rw [hp0, hb0, ha0]
      simp only [Finset.mem_singleton, Sum.inl.injEq, Fin.reduceEq, not_false_eq_true,
        Finset.sum_insert, Finset.sum_singleton, NeuralDAG.evalVertex_inl, hw00, hw01]
      have hz0 : z₁ 0 = 1 := rfl
      have hz1 : z₁ 1 = 1 := rfl
      rw [hz0, hz1]
      norm_num [clipSq_of_mem_Icc]
    have hp1 : twoNeuronWitnessDAG.preds 1 = {Sum.inr 0, Sum.inl 2, Sum.inl 3} := rfl
    have hb1 : twoNeuronWitnessDAG.bias 1 = 1 / 4 := rfl
    have ha1 : twoNeuronWitnessDAG.act 1 = clipIcc := rfl
    have hw10 : twoNeuronWitnessDAG.weight 1 (Sum.inr 0) = 1 / 2 := rfl
    have hw12 : twoNeuronWitnessDAG.weight 1 (Sum.inl 2) = 1 / 4 := rfl
    have hw13 : twoNeuronWitnessDAG.weight 1 (Sum.inl 3) = -1 / 4 := rfl
    rw [hp1, hb1, ha1]
    simp only [Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, Sum.inl.injEq,
      Fin.reduceEq, or_self, not_false_eq_true, Finset.sum_insert, Finset.sum_singleton,
      NeuralDAG.evalVertex_inl]
    change clipIcc (1 / 4 + (twoNeuronWitnessDAG.weight 1 (Sum.inr 0) *
      twoNeuronWitnessDAG.evalVertex z₁ (Sum.inr 0) +
      (twoNeuronWitnessDAG.weight 1 (Sum.inl 2) * z₁ 2 +
        twoNeuronWitnessDAG.weight 1 (Sum.inl 3) * z₁ 3))) = 1
    have hz2 : z₁ 2 = 1 := rfl
    have hz3 : z₁ 3 = 0 := rfl
    rw [hv0, hw10, hw12, hw13, hz2, hz3]
    norm_num [clipIcc_of_mem_Icc]
  · rw [hasBoundedNNProperty_def]
    exact ⟨Fin 2, inferInstance, twoNeuronWitnessDAG, twoNeuronWitnessDAG_hasComplexityLe,
      fun x ↦ by norm_num⟩
  · have hnn : HasBoundedNNProperty 2 (1 / 8) twoNeuronWitnessDAG.eval := by
      rw [hasBoundedNNProperty_def]
      exact ⟨Fin 2, inferInstance, twoNeuronWitnessDAG, twoNeuronWitnessDAG_hasComplexityLe,
        fun x ↦ by norm_num⟩
    have hholo := hnn.isHolographic (by norm_num : 0 < 4)
      (⟨by norm_num, by norm_num⟩ : (1 / 8 : ℝ) ∈ Set.Ioo (0 : ℝ) 1)
    have h3 : (3 : ℝ) * (1 / 8) = 3 / 8 := by norm_num
    rwa [h3] at hholo

end BooleanFunction
