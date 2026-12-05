module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinpai Zhao, Nishant Panda, Yen Ting Lin,
   Eirik Valseth, Diane Oyen, Clint Dawson, "HyCOP: Hybrid Composition Operators for
   Interpretable Learning of PDEs", arXiv:2605.00820 (v1), https://arxiv.org/abs/2605.00820.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.GibbsMeasuresAs.LogSumExp
public import PaperLib.Analysis.Matrix.DissipativeExponential
public import PaperLib.Analysis.Sobolev.PeriodicBox.Basic
public import PaperLib.Optimization.FeedbackLinearization.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.VectorField
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Foundations for Compositional Operator Flows (`arXiv:2605.00820v1`)

Core definitions, canonical periodic Sobolev carriers, composite operator flows, splitting
strategies, policy parameterization (`Finset.softmax`, `Real.softplus`), surrogate loss, Lie
bracket commutator identity (`VectorField.lieBracket`, `Dynamics.lieDeriv`), and PDE stability /
regularity / approximation predicates for Zhao–Panda–Lin–Valseth–Oyen–Dawson,
*HyCOP: Hybrid Composition Operators for Interpretable Learning of PDEs* (`arXiv:2605.00820v1`).

## Main declarations

- Function spaces (§A.1): `unitLengths`, `TorusL2`, `TorusSobolev`, `sobolevEmbed`,
  `toL2Iso`, `toL2Embed`.
- Composite flows (Def. A.2 / §3.2): `FlowStep`, `composeFlow`, `CompositeFlowClassK`,
  `CompositeFlowClass`, `lieTrotterStepProg`, `iteratedLieTrotterProg`, `iteratedStepProg`.
- Splitting strategies, policy parameterization, and loss (`def:strategy`, `def:loss`,
  `eq:hycop_comp`, `eq:objective`): `SplitStrategy`, `strategyRelaxEmbed`,
  `decodeSoftmaxPolicy`, `exists_rawLogits_decodeSoftmaxPolicy`, `evalHycop`, `surrogateLoss`,
  `expectedRisk`.
- Lie derivative commutator (§A.4): `lieDeriv_lieBracket_eq`.
- PDE flow, regularity, and approximation predicates (`def:stable_split`, `ass:regularity`,
  `ass:approx`): `IsSubflowOf`, `HasCommutatorBound`, `nestedLieBracket`,
  `HasHigherCommutatorBound`, `HasExactGrowth`, `HasL2LipschitzStability`,
  `HasPrimitiveAccuracy`, `HasSobolevLipschitzStability`.

## Source correspondence

- `main.tex`: §A.1 (`1761–1779`), `def:stable_split` (`1786–1809`),
  `ass:regularity` (`1815–1837`), `ass:approx` (`1845–1852`), finite composite flows (`1864–1872`),
  `def:strategy` (`1902–1912`), `def:loss` (`1920–1927`), Lie formalism (`1930–1984`).
- `hycop_method_new.tex`: `eq:hycop_comp` (`71–76`),
  `eq:objective` (`83–88`), policy logits/softplus (`92–96`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2605_00820

open Filter MeasureTheory Metric Set Topology
open scoped BigOperators ENNReal InnerProductSpace

/-! ### 1. Periodic Torus Function Spaces and Continuous Embeddings (§A.1) -/

section FunctionSpaces

/-- Unit period side-length vector `L = (1, ..., 1)` for the `d`-dimensional torus
`(ℝ / ℤ)^d` modeled on `(0, 1)^d` with periodic boundary conditions. -/
def unitLengths (d : ℕ) : Fin d → ℝ := fun _ ↦ 1

lemma unitLengths_def (d : ℕ) : unitLengths d = fun _ : Fin d ↦ (1 : ℝ) := rfl

@[simp]
lemma unitLengths_apply (d : ℕ) (j : Fin d) : unitLengths d j = 1 := rfl

/-- Canonical `L²(Ω)` space on the unit `d`-torus `(0, 1)^d`. -/
abbrev TorusL2 (d : ℕ) : Type :=
  Lp ℂ 2 (volume.restrict (PeriodicBox.boxDomain (fun _ : Fin d ↦ (0 : ℝ)) (unitLengths d)))

/-- Canonical periodic Sobolev Hilbert space `Hˢ(Ω)` of real order `s : ℝ` on the unit
`d`-torus, reusing `PeriodicBox.PeriodicBoxSobolev`. -/
abbrev TorusSobolev (d : ℕ) (s : ℝ) : Type :=
  PeriodicBox.PeriodicBoxSobolev (unitLengths d) s

/-- Continuous Sobolev embedding `Hˢ(Ω) ↪ H^{s'}(Ω)` for `s' ≤ s`. -/
def sobolevEmbed (d : ℕ) {s s' : ℝ} (h : s' ≤ s) :
    TorusSobolev d s →L[ℂ] TorusSobolev d s' :=
  PeriodicBox.inclusion h

lemma sobolevEmbed_def (d : ℕ) {s s' : ℝ} (h : s' ≤ s) :
    sobolevEmbed d h = PeriodicBox.inclusion h := rfl

@[simp]
lemma sobolevEmbed_coeff {d : ℕ} {s s' : ℝ} (h : s' ≤ s) (u : TorusSobolev d s)
    (k : Fin d → ℤ) : (sobolevEmbed d h u).coeff k = u.coeff k :=
  PeriodicBox.inclusion_coeff h u k

lemma norm_sobolevEmbed_le {d : ℕ} {s s' : ℝ} (h : s' ≤ s) (u : TorusSobolev d s) :
    ‖sobolevEmbed d h u‖ ≤ ‖u‖ :=
  PeriodicBox.norm_inclusion_le h u

lemma sobolevEmbed_injective {d : ℕ} {s s' : ℝ} (h : s' ≤ s) :
    Function.Injective (sobolevEmbed d h) :=
  PeriodicBox.inclusion_injective h

/-- Isometric identification between `H⁰(Ω)` and `L²(Ω)`. -/
def toL2Iso (d : ℕ) : TorusSobolev d 0 ≃ₗᵢ[ℂ] TorusL2 d :=
  cast
    (congrArg (fun L : Fin d → ℝ ↦ PeriodicBox.PeriodicBoxSobolev L 0 ≃ₗᵢ[ℂ] TorusL2 d)
      (funext fun _ ↦ sub_zero 1))
    (PeriodicBox.toL2 (fun _ : Fin d ↦ (0 : ℝ)) (unitLengths d) (fun _ ↦ zero_lt_one))

lemma norm_toL2Iso {d : ℕ} (u : TorusSobolev d 0) : ‖toL2Iso d u‖ = ‖u‖ :=
  (toL2Iso d).norm_map u

/-- Continuous embedding `Hˢ(Ω) →L[ℂ] L²(Ω)` for `0 ≤ s`. -/
def toL2Embed {d : ℕ} {s : ℝ} (hs : 0 ≤ s) : TorusSobolev d s →L[ℂ] TorusL2 d :=
  (toL2Iso d).toContinuousLinearEquiv.toContinuousLinearMap.comp (sobolevEmbed d hs)

lemma toL2Embed_def {d : ℕ} {s : ℝ} (hs : 0 ≤ s) :
    toL2Embed hs =
      (toL2Iso d).toContinuousLinearEquiv.toContinuousLinearMap.comp (sobolevEmbed d hs) :=
  rfl

@[simp]
lemma toL2Embed_apply {d : ℕ} {s : ℝ} (hs : 0 ≤ s) (u : TorusSobolev d s) :
    toL2Embed hs u = toL2Iso d (sobolevEmbed d hs u) := rfl

lemma norm_toL2Embed_eq {d : ℕ} {s : ℝ} (hs : 0 ≤ s) (u : TorusSobolev d s) :
    ‖toL2Embed hs u‖ = ‖sobolevEmbed d hs u‖ := by
  simp

lemma norm_toL2Embed_le {d : ℕ} {s : ℝ} (hs : 0 ≤ s) (u : TorusSobolev d s) :
    ‖toL2Embed hs u‖ ≤ ‖u‖ := by
  rw [norm_toL2Embed_eq]
  exact norm_sobolevEmbed_le hs u

lemma toL2Embed_injective {d : ℕ} {s : ℝ} (hs : 0 ≤ s) :
    Function.Injective (toL2Embed (d := d) hs) :=
  (toL2Iso d).injective.comp (sobolevEmbed_injective hs)

lemma toL2Embed_trans {d : ℕ} {s₁ s₂ : ℝ} (h₁ : 0 ≤ s₁) (h₁₂ : s₁ ≤ s₂)
    (u : TorusSobolev d s₂) :
    toL2Embed (h₁.trans h₁₂) u = toL2Embed h₁ (sobolevEmbed d h₁₂ u) := by
  rw [toL2Embed_apply, toL2Embed_apply]
  congr 1
  exact (PeriodicBox.inclusion_comp h₁ h₁₂ u).symm

end FunctionSpaces

/-! ### 2. Finite Composite Flows and Splitting Strategies -/

section CompositeFlows

/-- Single primitive step `(j, τ)` selecting primitive `j : Fin n` for duration `τ : ℝ`. -/
@[ext]
structure FlowStep (n : ℕ) where
  /-- Index of the primitive operator in the dictionary `{0, ..., n - 1}`. -/
  opIdx : Fin n
  /-- Integration duration `τ ∈ ℝ`. -/
  duration : ℝ

/-- Sequential composition `Φ^{(j_k)}_{τ_k} ∘ ⋯ ∘ Φ^{(j_1)}_{τ_1}(u)` over a step list. -/
def composeFlow {n : ℕ} {P X : Type*} (Φ : Fin n → P → ℝ → X → X) (μ : P)
    (prog : List (FlowStep n)) (u : X) : X :=
  prog.foldl (fun state step ↦ Φ step.opIdx μ step.duration state) u

lemma composeFlow_def {n : ℕ} {P X : Type*} (Φ : Fin n → P → ℝ → X → X) (μ : P)
    (prog : List (FlowStep n)) (u : X) :
    composeFlow Φ μ prog u =
      prog.foldl (fun state step ↦ Φ step.opIdx μ step.duration state) u := rfl

@[simp]
lemma composeFlow_nil {n : ℕ} {P X : Type*} (Φ : Fin n → P → ℝ → X → X) (μ : P) (u : X) :
    composeFlow Φ μ [] u = u := rfl

@[simp]
lemma composeFlow_cons {n : ℕ} {P X : Type*} (Φ : Fin n → P → ℝ → X → X) (μ : P)
    (step : FlowStep n) (prog : List (FlowStep n)) (u : X) :
    composeFlow Φ μ (step :: prog) u =
      composeFlow Φ μ prog (Φ step.opIdx μ step.duration u) := rfl

@[simp]
lemma composeFlow_singleton {n : ℕ} {P X : Type*} (Φ : Fin n → P → ℝ → X → X) (μ : P)
    (step : FlowStep n) (u : X) :
    composeFlow Φ μ [step] u = Φ step.opIdx μ step.duration u := rfl

lemma composeFlow_append {n : ℕ} {P X : Type*} (Φ : Fin n → P → ℝ → X → X) (μ : P)
    (prog₁ prog₂ : List (FlowStep n)) (u : X) :
    composeFlow Φ μ (prog₁ ++ prog₂) u =
      composeFlow Φ μ prog₂ (composeFlow Φ μ prog₁ u) := by
  induction prog₁ generalizing u with
  | nil => simp
  | cons step rest ih => simp [ih]

lemma composeFlow_concat {n : ℕ} {P X : Type*} (Φ : Fin n → P → ℝ → X → X) (μ : P)
    (prog : List (FlowStep n)) (step : FlowStep n) (u : X) :
    composeFlow Φ μ (prog ++ [step]) u =
      Φ step.opIdx μ step.duration (composeFlow Φ μ prog u) := by
  rw [composeFlow_append, composeFlow_singleton]

/-- Class `C_k` of `k`-step composite flows built from primitives `Φ`. -/
def CompositeFlowClassK {n : ℕ} {P X : Type*} (Φ : Fin n → P → ℝ → X → X) (μ : P) (k : ℕ) :
    Set (X → X) :=
  {f | ∃ prog : List (FlowStep n), prog.length = k ∧ f = composeFlow Φ μ prog}

/-- Class `C = ⋃_{k ≥ 0} C_k` of all finite composite flows built from primitives `Φ`. -/
def CompositeFlowClass {n : ℕ} {P X : Type*} (Φ : Fin n → P → ℝ → X → X) (μ : P) :
    Set (X → X) :=
  ⋃ k : ℕ, CompositeFlowClassK Φ μ k

lemma mem_compositeFlowClassK_iff {n : ℕ} {P X : Type*} {Φ : Fin n → P → ℝ → X → X}
    {μ : P} {k : ℕ} {f : X → X} :
    f ∈ CompositeFlowClassK Φ μ k ↔
      ∃ prog : List (FlowStep n), prog.length = k ∧ f = composeFlow Φ μ prog := Iff.rfl

lemma mem_compositeFlowClass_iff {n : ℕ} {P X : Type*} {Φ : Fin n → P → ℝ → X → X}
    {μ : P} {f : X → X} :
    f ∈ CompositeFlowClass Φ μ ↔
      ∃ prog : List (FlowStep n), f = composeFlow Φ μ prog := by
  simp only [CompositeFlowClass, Set.mem_iUnion, mem_compositeFlowClassK_iff]
  exact ⟨fun ⟨_, prog, _, h⟩ ↦ ⟨prog, h⟩, fun ⟨prog, h⟩ ↦ ⟨prog.length, prog, rfl, h⟩⟩

lemma composeFlow_mem_compositeFlowClass {n : ℕ} {P X : Type*} (Φ : Fin n → P → ℝ → X → X)
    (μ : P) (prog : List (FlowStep n)) :
    composeFlow Φ μ prog ∈ CompositeFlowClass Φ μ :=
  mem_compositeFlowClass_iff.2 ⟨prog, rfl⟩

/-- Single Lie–Trotter macro-step `(0, h), ..., (n - 1, h)` across `n` primitives. -/
def lieTrotterStepProg (n : ℕ) (h : ℝ) : List (FlowStep n) :=
  (List.finRange n).map fun i ↦ ⟨i, h⟩

lemma lieTrotterStepProg_def (n : ℕ) (h : ℝ) :
    lieTrotterStepProg n h = (List.finRange n).map fun i ↦ ⟨i, h⟩ := rfl

@[simp]
lemma length_lieTrotterStepProg (n : ℕ) (h : ℝ) :
    (lieTrotterStepProg n h).length = n := by
  simp [lieTrotterStepProg_def]

/-- `N`-fold iterated Lie–Trotter program of step `h`. -/
def iteratedLieTrotterProg (n N : ℕ) (h : ℝ) : List (FlowStep n) :=
  (List.replicate N (lieTrotterStepProg n h)).flatten

lemma iteratedLieTrotterProg_def (n N : ℕ) (h : ℝ) :
    iteratedLieTrotterProg n N h = (List.replicate N (lieTrotterStepProg n h)).flatten := rfl

@[simp]
lemma length_iteratedLieTrotterProg (n N : ℕ) (h : ℝ) :
    (iteratedLieTrotterProg n N h).length = N * n := by
  simp [iteratedLieTrotterProg_def]

lemma composeFlow_iteratedLieTrotterProg {n : ℕ} {P X : Type*} (Φ : Fin n → P → ℝ → X → X)
    (μ : P) (N : ℕ) (h : ℝ) (u : X) :
    composeFlow Φ μ (iteratedLieTrotterProg n N h) u =
      (composeFlow Φ μ (lieTrotterStepProg n h))^[N] u := by
  induction N generalizing u with
  | zero => simp [iteratedLieTrotterProg_def]
  | succ N ih =>
    rw [iteratedLieTrotterProg_def, List.replicate_succ, List.flatten_cons,
      composeFlow_append, ← iteratedLieTrotterProg_def, ih, Function.iterate_succ_apply]

/-- `N`-fold iterated macro-step splitting program built from a one-step template `stepProg`. -/
def iteratedStepProg {n : ℕ} (stepProg : ℝ → List (FlowStep n)) (N : ℕ) (h : ℝ) :
    List (FlowStep n) :=
  (List.replicate N (stepProg h)).flatten

lemma iteratedStepProg_def {n : ℕ} (stepProg : ℝ → List (FlowStep n)) (N : ℕ) (h : ℝ) :
    iteratedStepProg stepProg N h = (List.replicate N (stepProg h)).flatten := rfl

lemma iteratedLieTrotterProg_eq_iteratedStepProg (n N : ℕ) (h : ℝ) :
    iteratedLieTrotterProg n N h = iteratedStepProg (lieTrotterStepProg n) N h := rfl

lemma composeFlow_iteratedStepProg {n : ℕ} {P X : Type*} (Φ : Fin n → P → ℝ → X → X)
    (μ : P) (stepProg : ℝ → List (FlowStep n)) (N : ℕ) (h : ℝ) (u : X) :
    composeFlow Φ μ (iteratedStepProg stepProg N h) u =
      (composeFlow Φ μ (stepProg h))^[N] u := by
  induction N generalizing u with
  | zero => simp [iteratedStepProg_def]
  | succ N ih =>
    rw [iteratedStepProg_def, List.replicate_succ, List.flatten_cons,
      composeFlow_append, ← iteratedStepProg_def, ih, Function.iterate_succ_apply]

/-- Splitting strategy of maximum depth `Kmax`: active length `len ≤ Kmax`, primitive indices
`opSeq`, and positive integration durations `taus`. -/
@[ext]
structure SplitStrategy (n Kmax : ℕ) where
  /-- Active composition length `k ≤ Kmax`. -/
  len : ℕ
  /-- Upper bound on the composition length. -/
  len_le : len ≤ Kmax
  /-- Sequence of primitive indices `i_1, ..., i_k`. -/
  opSeq : Fin len → Fin n
  /-- Sequence of time durations `τ_1, ..., τ_k`. -/
  taus : Fin len → ℝ
  /-- Positivity of every active duration `τ_r > 0`. -/
  taus_pos : ∀ r : Fin len, 0 < taus r

namespace SplitStrategy

/-- Convert a `SplitStrategy` into the list of `FlowStep`s executed sequentially. -/
def toFlowSteps {n Kmax : ℕ} (θ : SplitStrategy n Kmax) : List (FlowStep n) :=
  (List.finRange θ.len).map fun r ↦ ⟨θ.opSeq r, θ.taus r⟩

lemma toFlowSteps_def {n Kmax : ℕ} (θ : SplitStrategy n Kmax) :
    θ.toFlowSteps = (List.finRange θ.len).map fun r ↦ ⟨θ.opSeq r, θ.taus r⟩ := rfl

@[simp]
lemma length_toFlowSteps {n Kmax : ℕ} (θ : SplitStrategy n Kmax) :
    θ.toFlowSteps.length = θ.len := by
  simp [toFlowSteps_def]

/-- Total integration time `∑_{r=1}^k τ_r` of a splitting strategy. -/
def totalTime {n Kmax : ℕ} (θ : SplitStrategy n Kmax) : ℝ :=
  ∑ r : Fin θ.len, θ.taus r

lemma totalTime_def {n Kmax : ℕ} (θ : SplitStrategy n Kmax) :
    θ.totalTime = ∑ r : Fin θ.len, θ.taus r := rfl

lemma totalTime_nonneg {n Kmax : ℕ} (θ : SplitStrategy n Kmax) : 0 ≤ θ.totalTime :=
  Finset.sum_nonneg fun r _ ↦ (θ.taus_pos r).le

end SplitStrategy

/-- Continuous relaxation embedding `ι : Θ → ℝ^{Kmax (n + 1) + 1}` mapping `θ` to
`(k, {σ_j}_{j=1}^{Kmax}, {τ_j}_{j=1}^{Kmax})`, with one-hot probabilities on active slots and
zeros on inactive slots. -/
def strategyRelaxEmbed (n Kmax : ℕ) (θ : SplitStrategy n Kmax) :
    EuclideanSpace ℝ (Fin (1 + Kmax * n + Kmax)) :=
  WithLp.toLp 2 fun idx ↦
    if idx.1 = 0 then (θ.len : ℝ)
    else if idx.1 - 1 < Kmax * n then
      let j := (idx.1 - 1) / n
      let l := (idx.1 - 1) % n
      if hj : j < θ.len then
        if (θ.opSeq ⟨j, hj⟩).1 = l then 1 else 0
      else 0
    else
      let j := idx.1 - 1 - Kmax * n
      if hj : j < θ.len then θ.taus ⟨j, hj⟩ else 0

lemma strategyRelaxEmbed_zero {n Kmax : ℕ} (θ : SplitStrategy n Kmax) :
    strategyRelaxEmbed n Kmax θ ⟨0, by omega⟩ = (θ.len : ℝ) := by
  simp [strategyRelaxEmbed]

lemma strategyRelaxEmbed_apply {n Kmax : ℕ} (θ : SplitStrategy n Kmax)
    (idx : Fin (1 + Kmax * n + Kmax)) :
    strategyRelaxEmbed n Kmax θ idx =
      if idx.1 = 0 then (θ.len : ℝ)
      else if idx.1 - 1 < Kmax * n then
        let j := (idx.1 - 1) / n
        let l := (idx.1 - 1) % n
        if hj : j < θ.len then
          if (θ.opSeq ⟨j, hj⟩).1 = l then 1 else 0
        else 0
      else
        let j := idx.1 - 1 - Kmax * n
        if hj : j < θ.len then θ.taus ⟨j, hj⟩ else 0 :=
  rfl

lemma strategyRelaxEmbed_tau {n Kmax : ℕ} (θ : SplitStrategy n Kmax)
    {r : ℕ} (hr : r < θ.len) :
    strategyRelaxEmbed n Kmax θ ⟨1 + Kmax * n + r, by have := hr.trans_le θ.len_le; omega⟩ =
      θ.taus ⟨r, hr⟩ := by
  have hnot : ¬ (1 + Kmax * n + r - 1 < Kmax * n) := by omega
  have hsub : 1 + Kmax * n + r - 1 - Kmax * n = r := by omega
  simp [strategyRelaxEmbed_apply, hnot, hsub, hr]

lemma strategyRelaxEmbed_injective {n Kmax : ℕ} (hn : 0 < n) :
    Function.Injective (strategyRelaxEmbed n Kmax) := by
  intro θ₁ θ₂ h
  have hlen : θ₁.len = θ₂.len := by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin (1 + Kmax * n + Kmax)) ↦
      v ⟨0, by omega⟩) h
    simp only [strategyRelaxEmbed_zero] at h0
    exact Nat.cast_injective h0
  rcases θ₁ with ⟨k₁, hk₁, op₁, tau₁, hpos₁⟩
  rcases θ₂ with ⟨k₂, hk₂, op₂, tau₂, hpos₂⟩
  dsimp only at hlen
  subst hlen
  have hop : op₁ = op₂ := by
    funext r
    have hr1 : r.1 < Kmax := r.2.trans_le hk₁
    have hbd : 1 + r.1 * n + (op₁ r).1 < 1 + Kmax * n + Kmax := by
      have := (op₁ r).2
      nlinarith
    have hne : (1 + r.1 * n + (op₁ r).1 : ℕ) ≠ 0 := by omega
    have hlt : 1 + r.1 * n + (op₁ r).1 - 1 < Kmax * n := by
      have : r.1 * n + (op₁ r).1 < (r.1 + 1) * n := by
        have := (op₁ r).2; nlinarith
      have : (r.1 + 1) * n ≤ Kmax * n := Nat.mul_le_mul_right n hr1
      omega
    have hdiv : (1 + r.1 * n + (op₁ r).1 - 1) / n = r.1 := by
      rw [show 1 + r.1 * n + (op₁ r).1 - 1 = (op₁ r).1 + n * r.1 by
        rw [add_assoc, add_comm 1, Nat.add_sub_cancel, add_comm, mul_comm]]
      rw [Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt (op₁ r).2, zero_add]
    have hmod : (1 + r.1 * n + (op₁ r).1 - 1) % n = (op₁ r).1 := by
      rw [show 1 + r.1 * n + (op₁ r).1 - 1 = (op₁ r).1 + n * r.1 by
        rw [add_assoc, add_comm 1, Nat.add_sub_cancel, add_comm, mul_comm]]
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (op₁ r).2]
    have hx := congrArg (fun v : EuclideanSpace ℝ (Fin (1 + Kmax * n + Kmax)) ↦
      v ⟨1 + r.1 * n + (op₁ r).1, hbd⟩) h
    simp only [strategyRelaxEmbed, hne, ↓reduceIte, hlt, hdiv, hmod, r.2, ↓reduceDIte] at hx
    split_ifs at hx with hmatch
    · exact Fin.ext hmatch.symm
    · norm_num at hx
  have htau : tau₁ = tau₂ := by
    funext r
    have hr1 : r.1 < Kmax := r.2.trans_le hk₁
    have hidx : 1 + Kmax * n + r.1 < 1 + Kmax * n + Kmax := by omega
    have hx := congrArg (fun v : EuclideanSpace ℝ (Fin (1 + Kmax * n + Kmax)) ↦
      v ⟨1 + Kmax * n + r.1, hidx⟩) h
    have hne : (1 + Kmax * n + r.1 : ℕ) ≠ 0 := by omega
    have hnot : ¬ (1 + Kmax * n + r.1 - 1 < Kmax * n) := by omega
    have hsub : 1 + Kmax * n + r.1 - 1 - Kmax * n = r.1 := by omega
    simp only [strategyRelaxEmbed, hne, ↓reduceIte, hnot, hsub, r.2, ↓reduceDIte] at hx
    exact hx
  subst hop htau
  rfl

/-- Decode raw policy network outputs `(k, z, a)` using `Finset.softmax` operator weights and
`Real.softplus` positive durations (`hycop_method_new.tex:93–96`). -/
def decodeSoftmaxPolicy (n Kmax : ℕ) (hn : 0 < n) (k : ℕ) (hk : k ≤ Kmax)
    (z : Fin k → Fin n → ℝ) (a : Fin k → ℝ) : SplitStrategy n Kmax where
  len := k
  len_le := hk
  opSeq r :=
    Classical.choose <|
      Finset.exists_max_image (Finset.univ : Finset (Fin n))
        (Finset.softmax Finset.univ (z r))
        (⟨⟨0, hn⟩, Finset.mem_univ _⟩ : (Finset.univ : Finset (Fin n)).Nonempty)
  taus r := Real.softplus (a r)
  taus_pos r := Real.softplus_pos (a r)

@[simp]
lemma decodeSoftmaxPolicy_len (n Kmax : ℕ) (hn : 0 < n) (k : ℕ) (hk : k ≤ Kmax)
    (z : Fin k → Fin n → ℝ) (a : Fin k → ℝ) :
    (decodeSoftmaxPolicy n Kmax hn k hk z a).len = k := rfl

@[simp]
lemma decodeSoftmaxPolicy_taus (n Kmax : ℕ) (hn : 0 < n) (k : ℕ) (hk : k ≤ Kmax)
    (z : Fin k → Fin n → ℝ) (a : Fin k → ℝ) (r : Fin k) :
    (decodeSoftmaxPolicy n Kmax hn k hk z a).taus r = Real.softplus (a r) := rfl

/-- Every discrete `SplitStrategy n Kmax` (`0 < n`) is realized by raw logits `(z, a)` via
`Finset.softmax` operator selection and `Real.softplus` durations (`hycop_method_new.tex:93–96`). -/
theorem exists_rawLogits_decodeSoftmaxPolicy {n Kmax : ℕ} (hn : 0 < n)
    (θ : SplitStrategy n Kmax) :
    ∃ (z : Fin θ.len → Fin n → ℝ) (a : Fin θ.len → ℝ),
      decodeSoftmaxPolicy n Kmax hn θ.len θ.len_le z a = θ := by
  let z : Fin θ.len → Fin n → ℝ := fun r l ↦ if l = θ.opSeq r then 1 else 0
  have ha : ∀ r : Fin θ.len, ∃ ar : ℝ, Real.softplus ar = θ.taus r := fun r ↦
    Real.range_softplus.ge (Set.mem_Ioi.2 (θ.taus_pos r))
  let a : Fin θ.len → ℝ := fun r ↦ Classical.choose (ha r)
  refine ⟨z, a, ?_⟩
  ext1
  · rfl
  · refine heq_of_eq ?_
    funext r
    let hne_univ : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    let idx := (decodeSoftmaxPolicy n Kmax hn θ.len θ.len_le z a).opSeq r
    change idx = θ.opSeq r
    have hmax := Classical.choose_spec
      (Finset.exists_max_image (Finset.univ : Finset (Fin n))
        (Finset.softmax Finset.univ (z r)) hne_univ)
    change idx ∈ Finset.univ ∧
      ∀ x' ∈ Finset.univ,
        Finset.softmax Finset.univ (z r) x' ≤ Finset.softmax Finset.univ (z r) idx at hmax
    have hge := hmax.2 (θ.opSeq r) (Finset.mem_univ _)
    by_contra hne
    have hden_pos : 0 < ∑ j : Fin n, Real.exp (z r j) :=
      Finset.sum_pos (fun j _ ↦ Real.exp_pos (z r j)) hne_univ
    have hlt : Finset.softmax Finset.univ (z r) idx <
        Finset.softmax Finset.univ (z r) (θ.opSeq r) := by
      simp only [Finset.softmax_apply]
      refine div_lt_div_of_pos_right ?_ hden_pos
      apply Real.exp_lt_exp.2
      have hz1 : z r idx = 0 := by
        dsimp only [z]
        split_ifs with h1
        · exact False.elim (hne h1)
        · rfl
      have hz2 : z r (θ.opSeq r) = 1 := by
        dsimp only [z]
        split_ifs with h2
        · rfl
        · exact False.elim (h2 rfl)
      rw [hz1, hz2]
      exact (zero_lt_one : (0 : ℝ) < 1)
    exact hlt.not_ge hge
  · refine heq_of_eq ?_
    funext r
    exact Classical.choose_spec (ha r)

end CompositeFlows

/-! ### 3. Surrogate Evaluation, Loss, and Expected Risk (§3.2, `def:loss`) -/

section LossAndRisk

/-- Evaluation `Ψ_θ(x) = Φ^{(i_k)}_{τ_k} ∘ ⋯ ∘ Φ^{(i_1)}_{τ_1}(u_0)` (`eq:hycop_comp`). -/
def evalHycop {P X : Type*} {n Kmax : ℕ} (Φ : Fin n → P → ℝ → X → X) (μ : P)
    (θ : SplitStrategy n Kmax) (u₀ : X) : X :=
  composeFlow Φ μ θ.toFlowSteps u₀

lemma evalHycop_def {P X : Type*} {n Kmax : ℕ} (Φ : Fin n → P → ℝ → X → X) (μ : P)
    (θ : SplitStrategy n Kmax) (u₀ : X) :
    evalHycop Φ μ θ u₀ = composeFlow Φ μ θ.toFlowSteps u₀ := rfl

/-- `L²` prediction loss `‖u_ref - û‖_{L²}` (`def:loss`, `eq:objective`). -/
def surrogateLoss {d : ℕ} (u_ref u_pred : TorusL2 d) : ℝ :=
  ‖u_ref - u_pred‖

lemma surrogateLoss_def {d : ℕ} (u_ref u_pred : TorusL2 d) :
    surrogateLoss u_ref u_pred = ‖u_ref - u_pred‖ := rfl

@[simp]
lemma surrogateLoss_nonneg {d : ℕ} (u_ref u_pred : TorusL2 d) :
    0 ≤ surrogateLoss u_ref u_pred :=
  norm_nonneg _

@[simp]
lemma surrogateLoss_self {d : ℕ} (u : TorusL2 d) : surrogateLoss u u = 0 := by
  simp [surrogateLoss_def]

lemma surrogateLoss_sub_le {d : ℕ} (u₁ u₂ v₁ v₂ : TorusL2 d) :
    |surrogateLoss u₁ v₁ - surrogateLoss u₂ v₂| ≤ ‖u₁ - u₂‖ + ‖v₁ - v₂‖ := by
  rw [surrogateLoss_def, surrogateLoss_def]
  calc
    |‖u₁ - v₁‖ - ‖u₂ - v₂‖| ≤ ‖(u₁ - v₁) - (u₂ - v₂)‖ := abs_norm_sub_norm_le _ _
    _ = ‖(u₁ - u₂) - (v₁ - v₂)‖ := by rw [sub_sub_sub_comm]
    _ ≤ ‖u₁ - u₂‖ + ‖v₁ - v₂‖ := norm_sub_le _ _

/-- Expected risk functional `J(θ) = ∫ L(x; θ) dρ(x)` (`eq:objective`). -/
def expectedRisk {X : Type*} [MeasurableSpace X] (ρ : Measure X) (L : X → ℝ) : ℝ :=
  ∫ x, L x ∂ρ

lemma expectedRisk_def {X : Type*} [MeasurableSpace X] (ρ : Measure X) (L : X → ℝ) :
    expectedRisk ρ L = ∫ x, L x ∂ρ := rfl

end LossAndRisk

/-! ### 4. Lie Derivative Commutator Identity (§A.4) -/

section LieFormalism

/-- Fundamental Lie bracket identity `L_{[F, G]} g = L_F (L_G g) - L_G (L_F g)` for `C²`
observables `g : X → ℝ` and differentiable vector fields `F, G : X → X` (`main.tex:1976`),
stated on `Dynamics.lieDeriv` and `VectorField.lieBracket ℝ`. -/
theorem lieDeriv_lieBracket_eq {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {F G : X → X} {g : X → ℝ} {u : X}
    (hg : ContDiffAt ℝ 2 g u) (hF : DifferentiableAt ℝ F u) (hG : DifferentiableAt ℝ G u) :
    Dynamics.lieDeriv (VectorField.lieBracket ℝ F G) g u =
      Dynamics.lieDeriv F (Dynamics.lieDeriv G g) u -
        Dynamics.lieDeriv G (Dynamics.lieDeriv F g) u := by
  have hvb := VectorField.fderiv_apply_lieBracket_of_isSymmSndFDerivAt hg
    (hg.isSymmSndFDerivAt (by norm_num)) hF hG
  have hF_eq : (fun x ↦ fderiv ℝ g x (F x)) = Dynamics.lieDeriv F g :=
    funext fun x ↦ (Dynamics.lieDeriv_def F g x).symm
  have hG_eq : (fun x ↦ fderiv ℝ g x (G x)) = Dynamics.lieDeriv G g :=
    funext fun x ↦ (Dynamics.lieDeriv_def G g x).symm
  rw [hG_eq, hF_eq] at hvb
  simpa only [Dynamics.lieDeriv_def] using hvb

end LieFormalism

/-! ### 5. Subflow, Regularity, Stability, and Approximation Predicates -/

section FlowPredicates

/-- Exact sub-problem flow on `[0, T]`: `Φ 0 v = v`, `t ↦ Φ t v` is continuous in `Hˢ(Ω)`, and
`t ↦ toL2Embed hs (Φ t v)` solves `d/dt Φ_t(v) = F (Φ_t(v))` on `[0, T]` (`def:stable_split`
(A2)-(A3)). -/
def IsSubflowOf {d : ℕ} {s : ℝ} (hs : 0 ≤ s)
    (F : TorusSobolev d s → TorusL2 d)
    (Φ : ℝ → TorusSobolev d s → TorusSobolev d s) (T : ℝ) : Prop :=
  ∀ v : TorusSobolev d s,
    Φ 0 v = v ∧
    ContinuousOn (fun t ↦ Φ t v) (Set.Icc 0 T) ∧
    ∀ t ∈ Set.Icc 0 T,
      HasDerivWithinAt (fun τ ↦ toL2Embed hs (Φ τ v)) (F (Φ t v)) (Set.Icc 0 T) t

/-- Commutator bound `(R1)` (`ass:regularity`, `main.tex:1819–1823`):
`‖[F_i, F_j](u)‖_{L²} ≤ C_{ij} ‖u‖_{Hˢ}` for all `i, j` and `u : TorusSobolev d s`. -/
def HasCommutatorBound {d n : ℕ} {s : ℝ} (hs : 0 ≤ s)
    (F : Fin n → TorusSobolev d s → TorusSobolev d s) (C : Fin n → Fin n → ℝ) : Prop :=
  ∀ i j : Fin n, ∀ u : TorusSobolev d s,
    ‖toL2Embed hs (VectorField.lieBracket ℝ (F i) (F j) u)‖ ≤ C i j * ‖u‖

/-- Nested Lie bracket `[F_{i_1}, [F_{i_2}, ..., F_{i_m}]]` built via `VectorField.lieBracket ℝ`. -/
def nestedLieBracket {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {n : ℕ}
    (F : Fin n → X → X) : List (Fin n) → X → X
  | [] => fun _ ↦ 0
  | [i] => F i
  | i :: j :: rest => VectorField.lieBracket ℝ (F i) (nestedLieBracket F (j :: rest))

/-- Higher-order nested commutator bound `(R3)` (`ass:regularity`, `main.tex:1829`):
nested commutators up to depth `p` map `H^{s_p} → L²` boundedly. -/
def HasHigherCommutatorBound {d n : ℕ} {s_p : ℝ} (hs : 0 ≤ s_p)
    (F : Fin n → TorusSobolev d s_p → TorusSobolev d s_p) (p : ℕ)
    (C : List (Fin n) → ℝ) : Prop :=
  ∀ idx : List (Fin n), 1 ≤ idx.length → idx.length ≤ p →
    ∀ u : TorusSobolev d s_p,
      ‖toL2Embed hs (nestedLieBracket F idx u)‖ ≤ C idx * ‖u‖

/-- Growth-bound predicate `(R2)` as written in `ass:regularity`:
`‖Φ_t(u)‖_{Hˢ} ≤ exp(ω |t|) ‖u‖_{Hˢ}` for `|t| ≤ T`. -/
def HasExactGrowth {d : ℕ} (s : ℝ)
    (Φ : ℝ → TorusSobolev d s → TorusSobolev d s) (T ω : ℝ) : Prop :=
  ∀ t ∈ Set.Icc (-T) T, ∀ u : TorusSobolev d s,
    ‖Φ t u‖ ≤ Real.exp (ω * |t|) * ‖u‖

/-- Repaired `L²`-Lipschitz stability of an exact flow (`README.md#formalization-notes` for
`ass:regularity` (R2)):
`‖Φ_t(u) - Φ_t(v)‖_{L²} ≤ exp(ω |t|) ‖u - v‖_{L²}` for `|t| ≤ T`. -/
def HasL2LipschitzStability {d : ℕ} {s : ℝ} (hs : 0 ≤ s)
    (Φ : ℝ → TorusSobolev d s → TorusSobolev d s) (T ω : ℝ) : Prop :=
  ∀ t ∈ Set.Icc (-T) T, ∀ u v : TorusSobolev d s,
    ‖toL2Embed hs (Φ t u) - toL2Embed hs (Φ t v)‖ ≤
      Real.exp (ω * |t|) * ‖toL2Embed hs u - toL2Embed hs v‖

/-- Local accuracy `(S1)` (`ass:approx`) of an implemented primitive `Φhat`:
`‖Φhat_h(v) - Φ_h(v)‖_{L²} ≤ δ h^{q + 1} ‖v‖_{Hˢ}` for `h ∈ [0, T]`. -/
def HasPrimitiveAccuracy {d : ℕ} {s : ℝ} (hs : 0 ≤ s)
    (Φ Φhat : ℝ → TorusSobolev d s → TorusSobolev d s) (δ q T : ℝ) : Prop :=
  ∀ h ∈ Set.Icc 0 T, ∀ v : TorusSobolev d s,
    ‖toL2Embed hs (Φhat h v) - toL2Embed hs (Φ h v)‖ ≤ δ * h ^ (q + 1) * ‖v‖

/-- Sobolev `Hˢ`-Lipschitz stability `(S2)` (`ass:approx`) of an implemented primitive `Φhat`:
`‖Φhat_t(u) - Φhat_t(v)‖_{Hˢ} ≤ exp(ωtilde |t|) ‖u - v‖_{Hˢ}` for `|t| ≤ T`. -/
def HasSobolevLipschitzStability {d : ℕ} (s : ℝ)
    (Φhat : ℝ → TorusSobolev d s → TorusSobolev d s) (T ωtilde : ℝ) : Prop :=
  ∀ t ∈ Set.Icc (-T) T, ∀ u v : TorusSobolev d s,
    ‖Φhat t u - Φhat t v‖ ≤ Real.exp (ωtilde * |t|) * ‖u - v‖

@[simp]
lemma isSubflowOf_iff {d : ℕ} {s : ℝ} {hs : 0 ≤ s}
    {F : TorusSobolev d s → TorusL2 d}
    {Φ : ℝ → TorusSobolev d s → TorusSobolev d s} {T : ℝ} :
    IsSubflowOf hs F Φ T ↔
      ∀ v : TorusSobolev d s,
        Φ 0 v = v ∧
        ContinuousOn (fun t ↦ Φ t v) (Set.Icc 0 T) ∧
        ∀ t ∈ Set.Icc 0 T,
          HasDerivWithinAt (fun τ ↦ toL2Embed hs (Φ τ v)) (F (Φ t v)) (Set.Icc 0 T) t :=
  Iff.rfl

@[simp]
lemma hasCommutatorBound_iff {d n : ℕ} {s : ℝ} {hs : 0 ≤ s}
    {F : Fin n → TorusSobolev d s → TorusSobolev d s} {C : Fin n → Fin n → ℝ} :
    HasCommutatorBound hs F C ↔
      ∀ i j : Fin n, ∀ u : TorusSobolev d s,
        ‖toL2Embed hs (VectorField.lieBracket ℝ (F i) (F j) u)‖ ≤ C i j * ‖u‖ :=
  Iff.rfl

@[simp]
lemma nestedLieBracket_nil {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {n : ℕ}
    (F : Fin n → X → X) : nestedLieBracket F [] = fun _ ↦ 0 := rfl

@[simp]
lemma nestedLieBracket_singleton {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {n : ℕ}
    (F : Fin n → X → X) (i : Fin n) : nestedLieBracket F [i] = F i := rfl

@[simp]
lemma nestedLieBracket_cons₂ {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {n : ℕ}
    (F : Fin n → X → X) (i j : Fin n) (rest : List (Fin n)) :
    nestedLieBracket F (i :: j :: rest) =
      VectorField.lieBracket ℝ (F i) (nestedLieBracket F (j :: rest)) := rfl

@[simp]
lemma hasHigherCommutatorBound_iff {d n : ℕ} {s_p : ℝ} {hs : 0 ≤ s_p}
    {F : Fin n → TorusSobolev d s_p → TorusSobolev d s_p} {p : ℕ}
    {C : List (Fin n) → ℝ} :
    HasHigherCommutatorBound hs F p C ↔
      ∀ idx : List (Fin n), 1 ≤ idx.length → idx.length ≤ p →
        ∀ u : TorusSobolev d s_p,
          ‖toL2Embed hs (nestedLieBracket F idx u)‖ ≤ C idx * ‖u‖ :=
  Iff.rfl

@[simp]
lemma hasExactGrowth_iff {d : ℕ} {s : ℝ}
    {Φ : ℝ → TorusSobolev d s → TorusSobolev d s} {T ω : ℝ} :
    HasExactGrowth s Φ T ω ↔
      ∀ t ∈ Set.Icc (-T) T, ∀ u : TorusSobolev d s,
        ‖Φ t u‖ ≤ Real.exp (ω * |t|) * ‖u‖ :=
  Iff.rfl

@[simp]
lemma hasL2LipschitzStability_iff {d : ℕ} {s : ℝ} {hs : 0 ≤ s}
    {Φ : ℝ → TorusSobolev d s → TorusSobolev d s} {T ω : ℝ} :
    HasL2LipschitzStability hs Φ T ω ↔
      ∀ t ∈ Set.Icc (-T) T, ∀ u v : TorusSobolev d s,
        ‖toL2Embed hs (Φ t u) - toL2Embed hs (Φ t v)‖ ≤
          Real.exp (ω * |t|) * ‖toL2Embed hs u - toL2Embed hs v‖ :=
  Iff.rfl

@[simp]
lemma hasPrimitiveAccuracy_iff {d : ℕ} {s : ℝ} {hs : 0 ≤ s}
    {Φ Φhat : ℝ → TorusSobolev d s → TorusSobolev d s} {δ q T : ℝ} :
    HasPrimitiveAccuracy hs Φ Φhat δ q T ↔
      ∀ h ∈ Set.Icc 0 T, ∀ v : TorusSobolev d s,
        ‖toL2Embed hs (Φhat h v) - toL2Embed hs (Φ h v)‖ ≤ δ * h ^ (q + 1) * ‖v‖ :=
  Iff.rfl

@[simp]
lemma hasSobolevLipschitzStability_iff {d : ℕ} {s : ℝ}
    {Φhat : ℝ → TorusSobolev d s → TorusSobolev d s} {T ωtilde : ℝ} :
    HasSobolevLipschitzStability s Φhat T ωtilde ↔
      ∀ t ∈ Set.Icc (-T) T, ∀ u v : TorusSobolev d s,
        ‖Φhat t u - Φhat t v‖ ≤ Real.exp (ωtilde * |t|) * ‖u - v‖ :=
  Iff.rfl

end FlowPredicates

end Papers.arxiv_2605_00820
end
