module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vedat Levi Alev, Uriya A. First,
   "Hypergraph Samplers: Typical and Worst Case Behavior", arXiv:2601.20039,
   https://arxiv.org/abs/2601.20039. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_20039.TypicalCase

import PaperLib.Probability.Distributions.HypergeometricBinomialLower

/-!
# Two-Sided Hypergeometric–Binomial TV Bounds and Complexity-Theoretic Confiner Models

Formalization of the two-sided normalized Ehm–Künsch total-variation theorem (`\label{thm:binhyp}`,
§2.1) and the complexity-theoretic models, bridges, and general worst-case bounds from §1.3 of
Vedat Levi Alev and Uriya A. First, *Hypergraph Samplers: Typical and Worst Case Behavior*
(`arXiv:2601.20039`):

1. Normalized two-sided total-variation bounds between `Hyp(n, m, k)` and `Bin(k, p)` under the
   sample-variance condition `1 ≤ k p (1 - p)` (`distTV_hypergeometric_binomial_ge`,
   `distTV_hypergeometric_binomial_bounds`).
2. Pseudorandom seed samplers (`SeedSampler`), one-sided randomized decision algorithms
   (`OneSidedAlg`), seed-amplified repetition (`OneSidedAlg.amplify`), exact equivalence with
   hypergraph confinement (`errorProb_amplify_eq_confinementProb`,
   `isConfiner_toHypergraph_of_amplify_error_le`), and `\label{CR:random_algs}`(i)
   (`random_algs_error_lower_bound`).
3. Boolean functional dispersers (`funcDisperserHypergraph`, `IsFuncDisperser.isConfiner`) and
   `\label{TH:disp-lower-bound-show}`(i) (`funcDisperser_error_ge`).
4. Exact `(= K, B)`-vertex expanders (`IsExactVertexExpander`, `IsExactVertexExpander.isConfiner`)
   and Vertex Expander Corollary part (i) (`vertexExpander_edge_touch_le_part1`).

## Main declarations

- `distTV_hypergeometric_binomial_ge`, `distTV_hypergeometric_binomial_bounds`
- `SeedSampler`, `SeedSampler.ofHypergraph`, `SeedSampler.toHypergraph`, `SeedSampler.avgSeeds`,
  `SeedSampler.randomComplexity`, `SeedSampler.randomComplexity_eq_add_sparsity`
- `OneSidedAlg`, `OneSidedAlg.badSeeds`, `OneSidedAlg.errorProb`, `OneSidedAlg.HasErrorBound`,
  `OneSidedAlg.amplify`, `errorProb_amplify_eq_confinementProb`,
  `isConfiner_toHypergraph_of_amplify_error_le`, `random_algs_error_lower_bound`
- `funcDisperserHypergraph`, `degree_funcDisperserHypergraph_le`,
  `avgDegree_funcDisperserHypergraph_le`, `avgUniformity_funcDisperserHypergraph_le`,
  `IsFuncDisperser.isConfiner`, `funcDisperser_error_ge`
- `IsExactVertexExpander`, `IsExactVertexExpander.isConfiner`,
  `vertexExpander_edge_touch_le_part1`

## Source correspondence

`main.tex` (`arXiv:2601.20039`):
- `\label{thm:binhyp}` (§2.1): `distTV_hypergeometric_binomial_ge`,
  `distTV_hypergeometric_binomial_bounds`.
- `\label{CR:random_algs}`(i) (§1.2, §1.3.1): `SeedSampler`, `OneSidedAlg`, `OneSidedAlg.amplify`,
  `errorProb_amplify_eq_confinementProb`, `isConfiner_toHypergraph_of_amplify_error_le`,
  `random_algs_error_lower_bound`.
- `\label{TH:disp-lower-bound-show}`(i) (§1.3.3): `funcDisperserHypergraph`,
  `IsFuncDisperser.isConfiner`, `funcDisperser_error_ge`.
- §1.3.3 (Vertex Expander Corollary, part (i)): `IsExactVertexExpander`,
  `IsExactVertexExpander.isConfiner`, `vertexExpander_edge_touch_le_part1`.

## Formalization notes

In `\label{thm:binhyp}` of `arXiv:2601.20039` (`main.tex:2306`), the Ehm–Künsch lower bound is
quoted under the population-variance condition `n p q ≥ 1` rather than the sample-variance condition
`k p q ≥ 1` (at `(n, m, k, p) = (120, 2, 2, 1 / 60)`, `n p q = 118 / 60 ≥ 1`, whereas
`distTV = 59 / 214200 < 1 / 3332 = (1 / 28) * (k - 1) / (n - 1)`). In addition, in the proof of
`\label{TH:disp-lower-bound-show}`, distinct seeds `s₁ ≠ s₂` may collide under `F(w, ·)`, so vertex
degrees in `funcDisperserHypergraph F` are bounded above by `2^d` (rather than equal to `2^d`),
which suffices for part (i) by monotonicity of `(1 - 1 / U)^x - 2 x / N` and covers `u = n` directly
by singleton image counting. See `Papers/arxiv_2601_20039/README.md`.
-/

public section

namespace Papers.arxiv_2601_20039

open MeasureTheory ProbabilityTheory
open scoped Finset

noncomputable section

/-! ### Section 1: Two-sided normalized Ehm–Künsch total-variation bounds (`thm:binhyp`) -/

section HypergeometricBinomialTV

/-- **Normalized Ehm–Künsch Lower Bound** (`thm:binhyp`, lower inequality, repaired with sample
variance `1 ≤ k p (1 - p)`): for `1 ≤ k ≤ n`, `m ≤ n`, `2 ≤ n`, and `p = m / n` satisfying
`1 ≤ k * p * (1 - p)`,
`(1 / 28) * (k - 1) / (n - 1) ≤ distTV (hypergeometricMeasure n m k) (binomial k p)`. -/
theorem distTV_hypergeometric_binomial_ge {n m k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (hmn : m ≤ n) (hn2 : 2 ≤ n) (p : unitInterval) (hp : (p : ℝ) = (m : ℝ) / (n : ℝ))
    (hvar : 1 ≤ (k : ℝ) * (p : ℝ) * (1 - (p : ℝ))) :
    (1 / 28 : ℝ) * ((k : ℝ) - 1) / ((n : ℝ) - 1) ≤
      distTV (TauCeti.Probability.hypergeometricMeasure n m k)
        (ProbabilityTheory.binomial k p) := by
  rw [distTV_def]
  have h := PaperLib.ProbabilityTheory.tvDist_hypergeometricMeasure_binomial_ge
    hk hkn hmn hn2 p hp hvar
  have heq : (1 / 28 : ℝ) * ((k : ℝ) - 1) / ((n : ℝ) - 1) =
      (1 / 2 : ℝ) * ((1 / 14 : ℝ) * ((k : ℝ) - 1) / ((n : ℝ) - 1)) := by ring
  exact heq.le.trans (mul_le_mul_of_nonneg_left h (by norm_num))

/-- **Two-Sided Normalized Ehm–Künsch Bounds** (`thm:binhyp`, repaired with `1 ≤ k p (1 - p)`):
under `1 ≤ k ≤ n`, `m ≤ n`, `2 ≤ n`, `p = m / n`, and `1 ≤ k * p * (1 - p)`, `distTV` between
`Hyp(n, m, k)` and `Bin(k, p)` lies in `[(1 / 28) * (k - 1) / (n - 1), (k - 1) / (n - 1)]`. -/
theorem distTV_hypergeometric_binomial_bounds {n m k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (hmn : m ≤ n) (hn2 : 2 ≤ n) (p : unitInterval) (hp : (p : ℝ) = (m : ℝ) / (n : ℝ))
    (hvar : 1 ≤ (k : ℝ) * (p : ℝ) * (1 - (p : ℝ))) :
    (1 / 28 : ℝ) * ((k : ℝ) - 1) / ((n : ℝ) - 1) ≤
        distTV (TauCeti.Probability.hypergeometricMeasure n m k)
          (ProbabilityTheory.binomial k p) ∧
      distTV (TauCeti.Probability.hypergeometricMeasure n m k)
          (ProbabilityTheory.binomial k p) ≤
        ((k : ℝ) - 1) / ((n : ℝ) - 1) :=
  ⟨distTV_hypergeometric_binomial_ge hk hkn hmn hn2 p hp hvar,
    distTV_hypergeometric_binomial_le hk hkn hmn hn2 p hp⟩

end HypergeometricBinomialTV

/-! ### Section 2: Pseudorandom seed samplers and one-sided error reduction (`CR:random_algs`) -/

section SeedReduction

/-- A pseudorandom seed generator `𝒜` mapping each random coin string `ω : Ω` to a finite subset of
seeds in `V`. -/
@[ext]
structure SeedSampler (V Ω : Type*) where
  /-- The finite subset of seeds produced on random coin string `ω`. -/
  sample : Ω → Finset V

/-- Canonical `SeedSampler` induced by the incidence map of a multi-hypergraph `H`. -/
def SeedSampler.ofHypergraph {V Ω : Type*} (H : MultiHypergraph V Ω) : SeedSampler V Ω :=
  ⟨H.inc⟩

lemma SeedSampler.ofHypergraph_def {V Ω : Type*} (H : MultiHypergraph V Ω) :
    SeedSampler.ofHypergraph H = ⟨H.inc⟩ := by rfl

@[simp]
lemma SeedSampler.ofHypergraph_sample {V Ω : Type*} (H : MultiHypergraph V Ω) (ω : Ω) :
    (SeedSampler.ofHypergraph H).sample ω = H.inc ω := by rfl

/-- The multi-hypergraph on vertex set `V` and edge-index set `Ω` whose hyperedges are the seed sets
`𝒜.sample ω`. -/
def SeedSampler.toHypergraph {V Ω : Type*} [Fintype V] [Fintype Ω] (𝒜 : SeedSampler V Ω) :
    MultiHypergraph V Ω where
  verts := Finset.univ
  edges := Finset.univ
  inc := 𝒜.sample
  inc_subset_verts _ _ := Finset.subset_univ _
  inc_eq_empty_of_notMem _ h := (h (Finset.mem_univ _)).elim

lemma SeedSampler.toHypergraph_def {V Ω : Type*} [Fintype V] [Fintype Ω] (𝒜 : SeedSampler V Ω) :
    𝒜.toHypergraph =
      ⟨Finset.univ, Finset.univ, 𝒜.sample, fun _ _ ↦ Finset.subset_univ _,
        fun _ h ↦ (h (Finset.mem_univ _)).elim⟩ := by rfl

@[simp]
lemma SeedSampler.toHypergraph_verts {V Ω : Type*} [Fintype V] [Fintype Ω] (𝒜 : SeedSampler V Ω) :
    𝒜.toHypergraph.verts = Finset.univ := by rfl

@[simp]
lemma SeedSampler.toHypergraph_edges {V Ω : Type*} [Fintype V] [Fintype Ω] (𝒜 : SeedSampler V Ω) :
    𝒜.toHypergraph.edges = Finset.univ := by rfl

@[simp]
lemma SeedSampler.toHypergraph_inc {V Ω : Type*} [Fintype V] [Fintype Ω] (𝒜 : SeedSampler V Ω)
    (ω : Ω) : 𝒜.toHypergraph.inc ω = 𝒜.sample ω := by rfl

/-- Vertex count of `𝒜.toHypergraph` equals `Fintype.card V`. -/
lemma SeedSampler.card_toHypergraph_verts {V Ω : Type*} [Fintype V] [Fintype Ω]
    (𝒜 : SeedSampler V Ω) : #𝒜.toHypergraph.verts = Fintype.card V :=
  Finset.card_univ

/-- Edge count of `𝒜.toHypergraph` equals `Fintype.card Ω`. -/
lemma SeedSampler.card_toHypergraph_edges {V Ω : Type*} [Fintype V] [Fintype Ω]
    (𝒜 : SeedSampler V Ω) : #𝒜.toHypergraph.edges = Fintype.card Ω :=
  Finset.card_univ

@[simp]
lemma SeedSampler.sparsity_toHypergraph {V Ω : Type*} [Fintype V] [Fintype Ω]
    (𝒜 : SeedSampler V Ω) :
    sparsity 𝒜.toHypergraph = (Fintype.card Ω : ℝ) / (Fintype.card V : ℝ) := by
  simp [sparsity_def]

/-- Round-trip identity: if `H : MultiHypergraph V Ω` has `verts = univ` and `edges = univ`, then
`(SeedSampler.ofHypergraph H).toHypergraph = H`. -/
lemma SeedSampler.toHypergraph_ofHypergraph {V Ω : Type*} [Fintype V] [Fintype Ω]
    {H : MultiHypergraph V Ω} (hV : H.verts = Finset.univ) (hE : H.edges = Finset.univ) :
    (SeedSampler.ofHypergraph H).toHypergraph = H := by
  ext <;> simp [hV, hE]

/-- Average number of seeds `|Ω|⁻¹ ∑_{ω} |𝒜.sample ω|` generated by `𝒜`, equal to
`avgUniformity 𝒜.toHypergraph`. -/
def SeedSampler.avgSeeds {V Ω : Type*} [Fintype V] [Fintype Ω] (𝒜 : SeedSampler V Ω) : ℝ :=
  avgUniformity 𝒜.toHypergraph

lemma SeedSampler.avgSeeds_def {V Ω : Type*} [Fintype V] [Fintype Ω] (𝒜 : SeedSampler V Ω) :
    𝒜.avgSeeds = avgUniformity 𝒜.toHypergraph := by rfl

/-- Explicit sum characterization of `𝒜.avgSeeds`. -/
lemma SeedSampler.avgSeeds_eq_sum_div {V Ω : Type*} [Fintype V] [Fintype Ω]
    (𝒜 : SeedSampler V Ω) :
    𝒜.avgSeeds = (∑ ω : Ω, (#(𝒜.sample ω) : ℝ)) / (Fintype.card Ω : ℝ) := by
  simp [SeedSampler.avgSeeds, avgUniformity_def]

/-- Randomness complexity `log₂ |Ω|` (in bits) of a seed sampler `𝒜 : SeedSampler V Ω`. -/
def SeedSampler.randomComplexity {V Ω : Type*} [Fintype Ω] : SeedSampler V Ω → ℝ :=
  fun _ ↦ Real.log (Fintype.card Ω : ℝ) / Real.log 2

lemma SeedSampler.randomComplexity_def {V Ω : Type*} [Fintype Ω] (𝒜 : SeedSampler V Ω) :
    𝒜.randomComplexity = Real.log (Fintype.card Ω : ℝ) / Real.log 2 := by rfl

/-- Decomposition of randomness complexity into seed-space entropy plus log-sparsity:
`randomComplexity 𝒜 = log₂ |V| + log₂ (sparsity 𝒜.toHypergraph)`. -/
theorem SeedSampler.randomComplexity_eq_add_sparsity {V Ω : Type*} [Fintype V] [Nonempty V]
    [Fintype Ω] [Nonempty Ω] (𝒜 : SeedSampler V Ω) :
    𝒜.randomComplexity =
      Real.log (Fintype.card V : ℝ) / Real.log 2 +
        Real.log (sparsity 𝒜.toHypergraph) / Real.log 2 := by
  have hV : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hΩ : (0 : ℝ) < (Fintype.card Ω : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [SeedSampler.randomComplexity_def, SeedSampler.sparsity_toHypergraph, ← add_div,
    ← Real.log_mul hV.ne' (div_pos hΩ hV).ne', mul_div_cancel₀ _ hV.ne']

/-- A randomized decision algorithm `𝒜'` on input type `X` and seed space `V` with one-sided error
(zero false positives outside `lang`). -/
@[ext]
structure OneSidedAlg (X V : Type*) where
  /-- The target decision language `L ⊆ X`. -/
  lang : Set X
  /-- Boolean acceptance predicate `accept x v` on input `x` and random seed `v`. -/
  accept : X → V → Bool
  /-- Soundness on no-instances: whenever `x ∉ lang`, `accept x v = false` for every seed `v`. -/
  sound : ∀ x ∉ lang, ∀ v : V, accept x v = false

/-- The finite set `{v : V | 𝒜'.accept x v = false}` of seeds on which `𝒜'` rejects `x`. -/
def OneSidedAlg.badSeeds {X V : Type*} [Fintype V] (𝒜' : OneSidedAlg X V) (x : X) : Finset V :=
  Finset.univ.filter (fun v ↦ 𝒜'.accept x v = false)

lemma OneSidedAlg.badSeeds_def {X V : Type*} [Fintype V] (𝒜' : OneSidedAlg X V) (x : X) :
    𝒜'.badSeeds x = Finset.univ.filter (fun v ↦ 𝒜'.accept x v = false) := by rfl

@[simp]
lemma OneSidedAlg.mem_badSeeds {X V : Type*} [Fintype V] {𝒜' : OneSidedAlg X V} {x : X} {v : V} :
    v ∈ 𝒜'.badSeeds x ↔ 𝒜'.accept x v = false := by
  simp [OneSidedAlg.badSeeds]

/-- Rejection probability `|badSeeds x| / |V|` of `𝒜'` on input `x` under a uniform seed in `V`
(representing the false-negative error probability when `x ∈ 𝒜'.lang`). -/
def OneSidedAlg.errorProb {X V : Type*} [Fintype V] (𝒜' : OneSidedAlg X V) (x : X) : ℝ :=
  (#(𝒜'.badSeeds x) : ℝ) / (Fintype.card V : ℝ)

lemma OneSidedAlg.errorProb_def {X V : Type*} [Fintype V] (𝒜' : OneSidedAlg X V) (x : X) :
    𝒜'.errorProb x = (#(𝒜'.badSeeds x) : ℝ) / (Fintype.card V : ℝ) := by rfl

/-- `𝒜'` has one-sided error probability at most `p` if every yes-instance `x ∈ 𝒜'.lang` is rejected
with probability at most `p`. -/
def OneSidedAlg.HasErrorBound {X V : Type*} [Fintype V] (𝒜' : OneSidedAlg X V) (p : ℝ) : Prop :=
  ∀ x ∈ 𝒜'.lang, 𝒜'.errorProb x ≤ p

lemma OneSidedAlg.hasErrorBound_iff {X V : Type*} [Fintype V] {𝒜' : OneSidedAlg X V} {p : ℝ} :
    𝒜'.HasErrorBound p ↔ ∀ x ∈ 𝒜'.lang, 𝒜'.errorProb x ≤ p := by rfl

/-- The seed-amplified one-sided algorithm `𝒜'[𝒜]` that samples a seed set `𝒜.sample ω ⊆ V` and
accepts `x` iff `𝒜'` accepts `x` on at least one seed `v ∈ 𝒜.sample ω`. -/
def OneSidedAlg.amplify {X V Ω : Type*} (𝒜' : OneSidedAlg X V) (𝒜 : SeedSampler V Ω) :
    OneSidedAlg X Ω where
  lang := 𝒜'.lang
  accept x ω := decide (∃ v ∈ 𝒜.sample ω, 𝒜'.accept x v = true)
  sound x hx ω := decide_eq_false_iff_not.mpr fun ⟨v, _, hv⟩ ↦ by simp [𝒜'.sound x hx v] at hv

lemma OneSidedAlg.amplify_def {X V Ω : Type*} (𝒜' : OneSidedAlg X V) (𝒜 : SeedSampler V Ω) :
    𝒜'.amplify 𝒜 =
      ⟨𝒜'.lang, fun x ω ↦ decide (∃ v ∈ 𝒜.sample ω, 𝒜'.accept x v = true),
        fun x hx ω ↦ decide_eq_false_iff_not.mpr fun ⟨v, _, hv⟩ ↦ by
          simp [𝒜'.sound x hx v] at hv⟩ := by rfl

@[simp]
lemma OneSidedAlg.amplify_lang {X V Ω : Type*} (𝒜' : OneSidedAlg X V) (𝒜 : SeedSampler V Ω) :
    (𝒜'.amplify 𝒜).lang = 𝒜'.lang := by rfl

@[simp]
lemma OneSidedAlg.amplify_accept_eq_true_iff {X V Ω : Type*} (𝒜' : OneSidedAlg X V)
    (𝒜 : SeedSampler V Ω) (x : X) (ω : Ω) :
    (𝒜'.amplify 𝒜).accept x ω = true ↔ ∃ v ∈ 𝒜.sample ω, 𝒜'.accept x v = true :=
  decide_eq_true_iff

@[simp]
lemma OneSidedAlg.amplify_accept_eq_false_iff {X V Ω : Type*} (𝒜' : OneSidedAlg X V)
    (𝒜 : SeedSampler V Ω) (x : X) (ω : Ω) :
    (𝒜'.amplify 𝒜).accept x ω = false ↔ ∀ v ∈ 𝒜.sample ω, 𝒜'.accept x v = false := by
  simp only [OneSidedAlg.amplify, decide_eq_false_iff_not, not_exists, not_and,
    Bool.not_eq_true]

/-- **Amplified Error–Confinement Identity**: on every input `x : X`, the rejection probability of
`𝒜'.amplify 𝒜` equals the confinement probability of `𝒜'.badSeeds x` in `𝒜.toHypergraph`. -/
theorem errorProb_amplify_eq_confinementProb {X V Ω : Type*} [Fintype V] [DecidableEq V]
    [Fintype Ω] (𝒜' : OneSidedAlg X V) (𝒜 : SeedSampler V Ω) (x : X) :
    (𝒜'.amplify 𝒜).errorProb x = confinementProb 𝒜.toHypergraph (𝒜'.badSeeds x) := by
  have hbad : (𝒜'.amplify 𝒜).badSeeds x = confinedEdges 𝒜.toHypergraph (𝒜'.badSeeds x) := by
    ext ω
    simp [OneSidedAlg.mem_badSeeds, mem_confinedEdges, Finset.subset_iff]
  simp [OneSidedAlg.errorProb_def, confinementProb_def, hbad]

private def subsetOneSidedAlg (X : Type*) {V : Type*} [DecidableEq V] (A : Finset V) :
    OneSidedAlg X V where
  lang := Set.univ
  accept _ v := decide (v ∉ A)
  sound _ hx := (hx (Set.mem_univ _)).elim

private lemma badSeeds_subsetOneSidedAlg {X V : Type*} [Fintype V] [DecidableEq V]
    (A : Finset V) (x : X) :
    (subsetOneSidedAlg X A).badSeeds x = A := by
  ext v
  simp [OneSidedAlg.mem_badSeeds, subsetOneSidedAlg]

/-- **Converse Reduction from Error Amplification to Confiners**: if `𝒜` reduces the one-sided error
of every `p`-bounded decision algorithm on a nonempty input domain `X` to at most `ε` (`0 ≤ p`),
then `𝒜.toHypergraph` is an `(ε, p)`-confiner. -/
theorem isConfiner_toHypergraph_of_amplify_error_le (X : Type*) [Nonempty X] {V Ω : Type*}
    [Fintype V] [Nonempty V] [DecidableEq V] [Fintype Ω] (𝒜 : SeedSampler V Ω) {ε p : ℝ}
    (hp0 : 0 ≤ p)
    (hamp : ∀ 𝒜' : OneSidedAlg X V, 𝒜'.HasErrorBound p →
      ∀ x ∈ 𝒜'.lang, (𝒜'.amplify 𝒜).errorProb x ≤ ε) :
    IsConfiner 𝒜.toHypergraph ε p := by
  have hV_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  intro A _ hAcard
  rw [SeedSampler.card_toHypergraph_verts] at hAcard
  let 𝒜' : OneSidedAlg X V := subsetOneSidedAlg X A
  have herr : 𝒜'.HasErrorBound p := fun x _ ↦ by
    rw [OneSidedAlg.errorProb_def, badSeeds_subsetOneSidedAlg, hAcard, div_le_iff₀ hV_pos]
    exact Nat.floor_le (mul_nonneg hp0 hV_pos.le)
  let x₀ : X := Classical.arbitrary X
  have hle := hamp 𝒜' herr x₀ (Set.mem_univ x₀)
  rwa [errorProb_amplify_eq_confinementProb, badSeeds_subsetOneSidedAlg] at hle

/-- **Pseudorandom Seed Amplification Lower Bound** (`CR:random_algs`(i)): for any seed sampler
`𝒜 : SeedSampler V Ω` on nonempty `V`, `Ω` with `|V| ≥ 1 / (p (1 - p))` (`0 < p < 1`) and any
nonempty input type `X`, there exist a `p`-bounded one-sided algorithm `𝒜' : OneSidedAlg X V` and a
yes-instance `x ∈ 𝒜'.lang` on which `𝒜'.amplify 𝒜` errs with probability at least
`p ^ 𝒜.avgSeeds - 2 * 𝒜.avgSeeds / |V|`. -/
theorem random_algs_error_lower_bound (X : Type*) [Nonempty X] {V Ω : Type*}
    [Fintype V] [Nonempty V] [Fintype Ω] [Nonempty Ω]
    (𝒜 : SeedSampler V Ω) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hn : 1 / (p * (1 - p)) ≤ (Fintype.card V : ℝ)) :
    ∃ (𝒜' : OneSidedAlg X V) (x : X),
      x ∈ 𝒜'.lang ∧
      𝒜'.HasErrorBound p ∧
      p ^ 𝒜.avgSeeds - 2 * 𝒜.avgSeeds / (Fintype.card V : ℝ) ≤ (𝒜'.amplify 𝒜).errorProb x := by
  classical
  have hV_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hE : 𝒜.toHypergraph.edges.Nonempty := Finset.univ_nonempty
  have hn' : 1 / (p * (1 - p)) ≤ (#𝒜.toHypergraph.verts : ℝ) := by
    simpa [SeedSampler.card_toHypergraph_verts] using hn
  obtain ⟨A, hA_mem, hA_ge⟩ := exists_subset_confinementProb_ge_general hE hp0 hp1 hn'
  rw [Finset.mem_powersetCard, SeedSampler.card_toHypergraph_verts] at hA_mem
  let 𝒜' : OneSidedAlg X V := subsetOneSidedAlg X A
  let x₀ : X := Classical.arbitrary X
  refine ⟨𝒜', x₀, Set.mem_univ x₀, fun x _ ↦ ?_, ?_⟩
  · rw [OneSidedAlg.errorProb_def, badSeeds_subsetOneSidedAlg, hA_mem.2, div_le_iff₀ hV_pos]
    exact Nat.floor_le (mul_nonneg hp0.le hV_pos.le)
  · rw [errorProb_amplify_eq_confinementProb, badSeeds_subsetOneSidedAlg]
    simpa [SeedSampler.avgSeeds_def, SeedSampler.card_toHypergraph_verts] using hA_ge

end SeedReduction

/-! ### Section 3: Functional dispersers and `TH:disp-lower-bound-show` part (i) -/

section FunctionalDispersers

/-- The incidence multi-hypergraph on `{0, 1}^n` and `{0, 1}^m` associated to a Boolean disperser
function `F : {0, 1}^n × {0, 1}^d → {0, 1}^m`, where `w ∈ inc(y)` iff `∃ s, F(w, s) = y`. -/
def funcDisperserHypergraph {n d m : ℕ}
    (F : (Fin n → Bool) × (Fin d → Bool) → (Fin m → Bool)) :
    MultiHypergraph (Fin n → Bool) (Fin m → Bool) where
  verts := Finset.univ
  edges := Finset.univ
  inc y := Finset.univ.filter (fun w ↦ ∃ s : Fin d → Bool, F (w, s) = y)
  inc_subset_verts _ _ := Finset.filter_subset _ _
  inc_eq_empty_of_notMem _ h := (h (Finset.mem_univ _)).elim

lemma funcDisperserHypergraph_def {n d m : ℕ}
    (F : (Fin n → Bool) × (Fin d → Bool) → (Fin m → Bool)) :
    funcDisperserHypergraph F =
      ⟨Finset.univ, Finset.univ,
        fun y ↦ Finset.univ.filter (fun w ↦ ∃ s : Fin d → Bool, F (w, s) = y),
        fun _ _ ↦ Finset.filter_subset _ _, fun _ h ↦ (h (Finset.mem_univ _)).elim⟩ := by rfl

@[simp]
lemma verts_funcDisperserHypergraph {n d m : ℕ}
    (F : (Fin n → Bool) × (Fin d → Bool) → (Fin m → Bool)) :
    (funcDisperserHypergraph F).verts = Finset.univ := by rfl

@[simp]
lemma edges_funcDisperserHypergraph {n d m : ℕ}
    (F : (Fin n → Bool) × (Fin d → Bool) → (Fin m → Bool)) :
    (funcDisperserHypergraph F).edges = Finset.univ := by rfl

@[simp]
lemma mem_inc_funcDisperserHypergraph {n d m : ℕ}
    {F : (Fin n → Bool) × (Fin d → Bool) → (Fin m → Bool)}
    {y : Fin m → Bool} {w : Fin n → Bool} :
    w ∈ (funcDisperserHypergraph F).inc y ↔ ∃ s : Fin d → Bool, F (w, s) = y := by
  simp [funcDisperserHypergraph]

/-- `funcDisperserHypergraph F` has `2^n` vertices. -/
lemma card_verts_funcDisperserHypergraph {n d m : ℕ}
    (F : (Fin n → Bool) × (Fin d → Bool) → (Fin m → Bool)) :
    #(funcDisperserHypergraph F).verts = 2 ^ n := by
  simp

/-- `funcDisperserHypergraph F` has `2^m` hyperedges. -/
lemma card_edges_funcDisperserHypergraph {n d m : ℕ}
    (F : (Fin n → Bool) × (Fin d → Bool) → (Fin m → Bool)) :
    #(funcDisperserHypergraph F).edges = 2 ^ m := by
  simp

@[simp]
lemma sparsity_funcDisperserHypergraph {n d m : ℕ}
    (F : (Fin n → Bool) × (Fin d → Bool) → (Fin m → Bool)) :
    sparsity (funcDisperserHypergraph F) = (2 : ℝ) ^ m / (2 : ℝ) ^ n := by
  simp [sparsity_def]

/-- Every vertex `w : {0, 1}^n` has degree at most `2^d` in `funcDisperserHypergraph F`. -/
theorem degree_funcDisperserHypergraph_le {n d m : ℕ}
    (F : (Fin n → Bool) × (Fin d → Bool) → (Fin m → Bool)) (w : Fin n → Bool) :
    (funcDisperserHypergraph F).degree w ≤ 2 ^ d := by
  have heq : (funcDisperserHypergraph F).incEdges w =
      (Finset.univ : Finset (Fin d → Bool)).image (fun s ↦ F (w, s)) := by
    ext y
    simp [MultiHypergraph.mem_incEdges_iff]
  rw [MultiHypergraph.degree_def, heq]
  exact Finset.card_image_le.trans_eq (by simp)

/-- The average vertex degree of `funcDisperserHypergraph F` is at most `2^d`. -/
theorem avgDegree_funcDisperserHypergraph_le {n d m : ℕ}
    (F : (Fin n → Bool) × (Fin d → Bool) → (Fin m → Bool)) :
    avgDegree (funcDisperserHypergraph F) ≤ (2 : ℝ) ^ d := by
  refine (avgDegree_le_maxDegree _).trans ?_
  have hsup : maxDegree (funcDisperserHypergraph F) ≤ 2 ^ d := by
    rw [maxDegree_def]
    exact Finset.sup_le fun w _ ↦ degree_funcDisperserHypergraph_le F w
  exact_mod_cast hsup

/-- The average uniformity of `funcDisperserHypergraph F` is at most `2^(n + d - m)`. -/
theorem avgUniformity_funcDisperserHypergraph_le {n d m : ℕ}
    (F : (Fin n → Bool) × (Fin d → Bool) → (Fin m → Bool)) :
    avgUniformity (funcDisperserHypergraph F) ≤ (2 : ℝ) ^ ((n : ℤ) + (d : ℤ) - (m : ℤ)) := by
  have hV : (funcDisperserHypergraph F).verts.Nonempty := Finset.univ_nonempty
  have hE : (funcDisperserHypergraph F).edges.Nonempty := Finset.univ_nonempty
  have hdeg := avgDegree_funcDisperserHypergraph_le F
  rw [avgDegree_eq_sparsity_mul_avgUniformity hV hE, sparsity_funcDisperserHypergraph] at hdeg
  have h2n : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have h2m : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have h1 := mul_le_mul_of_nonneg_left hdeg (show 0 ≤ (2 : ℝ) ^ n / (2 : ℝ) ^ m by positivity)
  have hlhs : ((2 : ℝ) ^ n / (2 : ℝ) ^ m) *
      (((2 : ℝ) ^ m / (2 : ℝ) ^ n) * avgUniformity (funcDisperserHypergraph F)) =
      avgUniformity (funcDisperserHypergraph F) := by
    field_simp [h2n.ne', h2m.ne']
  have hrhs : ((2 : ℝ) ^ n / (2 : ℝ) ^ m) * (2 : ℝ) ^ d =
      (2 : ℝ) ^ ((n : ℤ) + (d : ℤ) - (m : ℤ)) := by
    rw [zpow_sub₀ two_ne_zero, zpow_add₀ two_ne_zero, zpow_natCast, zpow_natCast, zpow_natCast]
    ring
  rwa [hlhs, hrhs] at h1

/-- Every `(n - u, ε)`-functional disperser (`u ≤ n`) induces an `(ε, 1 - 2^(-u))`-confiner via
`funcDisperserHypergraph`. -/
theorem IsFuncDisperser.isConfiner {n d m u : ℕ}
    {F : (Fin n → Bool) × (Fin d → Bool) → (Fin m → Bool)} {ε : ℝ}
    (hu : u ≤ n) (hdisp : IsFuncDisperser F (n - u) ε) :
    IsConfiner (funcDisperserHypergraph F) ε (1 - 1 / (2 : ℝ) ^ u) := by
  have h2u_pos : (0 : ℝ) < (2 : ℝ) ^ u := by positivity
  have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have hpow_le : 2 ^ (n - u) ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (Nat.sub_le n u)
  have hfl : ⌊(1 - 1 / (2 : ℝ) ^ u) * (2 : ℝ) ^ n⌋₊ = 2 ^ n - 2 ^ (n - u) := by
    have heq : (1 - 1 / (2 : ℝ) ^ u) * (2 : ℝ) ^ n = ((2 ^ n - 2 ^ (n - u) : ℕ) : ℝ) := by
      rw [Nat.cast_sub hpow_le, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, sub_mul, one_mul]
      have hsplit : (2 : ℝ) ^ n = (2 : ℝ) ^ (n - u) * (2 : ℝ) ^ u := by
        rw [← pow_add, Nat.sub_add_cancel hu]
      rw [hsplit]
      field_simp [h2u_pos.ne']
    rw [heq, Nat.floor_natCast]
  intro B _ hBcard
  rw [card_verts_funcDisperserHypergraph, Nat.cast_pow, Nat.cast_ofNat, hfl] at hBcard
  let A : Finset (Fin n → Bool) := Finset.univ \ B
  have hAcard : #A = 2 ^ (n - u) := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ B), hBcard]
    have huniv : #(Finset.univ : Finset (Fin n → Bool)) = 2 ^ n := by simp
    rw [huniv]
    exact Nat.sub_sub_self hpow_le
  have himg_ge := hdisp A hAcard
  have hdisj : Disjoint
      ((A ×ˢ (Finset.univ : Finset (Fin d → Bool))).image F)
      (confinedEdges (funcDisperserHypergraph F) B) := by
    rw [Finset.disjoint_left]
    intro y hy_img hy_conf
    rcases Finset.mem_image.mp hy_img with ⟨⟨w, s⟩, hws, rfl⟩
    have hwA : w ∈ A := (Finset.mem_product.mp hws).1
    have hwB : w ∈ B :=
      (mem_confinedEdges.mp hy_conf).2 (mem_inc_funcDisperserHypergraph.mpr ⟨s, rfl⟩)
    exact (Finset.mem_sdiff.mp hwA).2 hwB
  have hcard_sum :
      #((A ×ˢ (Finset.univ : Finset (Fin d → Bool))).image F) +
        #(confinedEdges (funcDisperserHypergraph F) B) ≤ 2 ^ m := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact (Finset.card_le_card (Finset.subset_univ _)).trans_eq (by simp)
  have hcard_r :
      (#((A ×ˢ (Finset.univ : Finset (Fin d → Bool))).image F) : ℝ) +
        (#(confinedEdges (funcDisperserHypergraph F) B) : ℝ) ≤ (2 : ℝ) ^ m := by
    exact_mod_cast hcard_sum
  rw [confinementProb_def, card_edges_funcDisperserHypergraph, Nat.cast_pow, Nat.cast_ofNat,
    div_le_iff₀ h2m_pos]
  linarith

/-- **Functional Disperser Error Lower Bound** (`TH:disp-lower-bound-show`(i)): if
`F : {0, 1}^n × {0, 1}^d → {0, 1}^m` is an `(n - u, ε)`-disperser (`1 ≤ u ≤ n`) with entropy loss
`ℓ = n - u + d - m`, `L = 2^ℓ`, `U = 2^u`, and `N = 2^n`, then
`(1 - 1 / U)^(L * U) - 2 * (L * U) / N ≤ ε`. -/
theorem funcDisperser_error_ge {n d m u : ℕ}
    {F : (Fin n → Bool) × (Fin d → Bool) → (Fin m → Bool)} {ε : ℝ}
    (hu1 : 1 ≤ u) (hun : u ≤ n) (hdisp : IsFuncDisperser F (n - u) ε) :
    let ℓ : ℤ := (n : ℤ) - (u : ℤ) + (d : ℤ) - (m : ℤ)
    let L : ℝ := (2 : ℝ) ^ ℓ
    let U : ℝ := (2 : ℝ) ^ u
    let N : ℝ := (2 : ℝ) ^ n
    (1 - 1 / U) ^ (L * U) - 2 * (L * U) / N ≤ ε := by
  intro ℓ L U N
  have hU_ge2 : (2 : ℝ) ≤ U := by
    simpa [U] using (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hu1)
  have hU_pos : 0 < U := by linarith
  have hN_pos : 0 < N := by positivity
  have hLU_eq : L * U = (2 : ℝ) ^ ((n : ℤ) + (d : ℤ) - (m : ℤ)) := by
    dsimp only [L, U, ℓ]
    rw [← zpow_natCast (2 : ℝ) u, ← zpow_add₀ two_ne_zero]
    congr 1; ring
  have hLU_nn : 0 ≤ L * U := by positivity
  set p : ℝ := 1 - 1 / U
  have hp_ge_half : (1 / 2 : ℝ) ≤ p := by
    have : 1 / U ≤ 1 / 2 := one_div_le_one_div_of_le two_pos hU_ge2
    dsimp only [p]; linarith
  have hp0 : 0 < p := by linarith
  have hp1 : p < 1 := by
    have : 0 < 1 / U := div_pos one_pos hU_pos
    dsimp only [p]; linarith
  rcases eq_or_lt_of_le hun with rfl | hlt
  · let A₀ : Finset (Fin u → Bool) := {fun _ ↦ false}
    have hA₀ : #A₀ = 2 ^ (u - u) := by simp [A₀]
    have himg := hdisp A₀ hA₀
    have himg_le : (#((A₀ ×ˢ (Finset.univ : Finset (Fin d → Bool))).image F) : ℝ) ≤
        (2 : ℝ) ^ d := by
      have hnat : #((A₀ ×ˢ (Finset.univ : Finset (Fin d → Bool))).image F) ≤ 2 ^ d :=
        Finset.card_image_le.trans_eq (by simp [A₀])
      exact_mod_cast hnat
    have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    have h1_sub_ε : 1 - ε ≤ (L * U) / N := by
      have h1 : 1 - ε ≤ (2 : ℝ) ^ d / (2 : ℝ) ^ m :=
        (le_div_iff₀ h2m_pos).mpr (by linarith)
      refine h1.trans_eq ?_
      rw [hLU_eq, zpow_sub₀ two_ne_zero, zpow_add₀ two_ne_zero, zpow_natCast, zpow_natCast,
        zpow_natCast]
      dsimp only [N]
      field_simp [hN_pos.ne', h2m_pos.ne']
    have hrpow_le1 : p ^ (L * U) ≤ 1 := Real.rpow_le_one hp0.le hp1.le hLU_nn
    have hdiv_nn : 0 ≤ (L * U) / N := div_nonneg hLU_nn hN_pos.le
    have hmul_div : 2 * (L * U) / N = 2 * ((L * U) / N) := mul_div_assoc _ _ _
    linarith
  · have hu1_le_n : u + 1 ≤ n := hlt
    have hn_cond : 1 / (p * (1 - p)) ≤ (#(funcDisperserHypergraph F).verts : ℝ) := by
      rw [card_verts_funcDisperserHypergraph, Nat.cast_pow, Nat.cast_ofNat]
      have h1_sub_p : 1 - p = 1 / U := by dsimp only [p]; ring
      have hpq_ge : 1 / (2 * U) ≤ p * (1 - p) := by
        rw [h1_sub_p]
        have := mul_le_mul_of_nonneg_right hp_ge_half (div_nonneg zero_le_one hU_pos.le)
        exact (by field_simp [hU_pos.ne'] : 1 / (2 * U) = (1 / 2) * (1 / U)).le.trans this
      have hinv_le : 1 / (p * (1 - p)) ≤ 2 * U :=
        (one_div_le_one_div (mul_pos hp0 (sub_pos.mpr hp1)) (by positivity)).mpr hpq_ge |>.trans_eq
          (one_div_one_div _)
      have h2U_le : 2 * U ≤ (2 : ℝ) ^ n := by
        have hstep : 2 * U = (2 : ℝ) ^ (u + 1) := by dsimp only [U]; ring
        rw [hstep]
        exact pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hu1_le_n
      exact hinv_le.trans h2U_le
    have hconf := hdisp.isConfiner hun
    have hE : (funcDisperserHypergraph F).edges.Nonempty := Finset.univ_nonempty
    have hlb := isConfiner_lower_bound_general hE hp0 hp1 hn_cond hconf
    rw [card_verts_funcDisperserHypergraph, Nat.cast_pow, Nat.cast_ofNat] at hlb
    have hk_le : avgUniformity (funcDisperserHypergraph F) ≤ L * U :=
      (avgUniformity_funcDisperserHypergraph_le F).trans_eq hLU_eq.symm
    have hrpow_mono : p ^ (L * U) ≤ p ^ avgUniformity (funcDisperserHypergraph F) :=
      Real.rpow_le_rpow_of_exponent_ge hp0 hp1.le hk_le
    have hlin_mono :
        2 * avgUniformity (funcDisperserHypergraph F) / N ≤ 2 * (L * U) / N :=
      div_le_div_of_nonneg_right (by linarith) hN_pos.le
    dsimp only [N] at hlin_mono ⊢
    linarith

end FunctionalDispersers

/-! ### Section 4: Exact vertex expanders and Vertex Expander Corollary part (i) -/

section VertexExpanders

variable {V E : Type*}

private lemma sub_floor_eq_ceil_one_sub' {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    n - Nat.floor (p * (n : ℝ)) = Nat.ceil ((1 - p) * (n : ℝ)) := by
  have hle : Nat.floor (p * (n : ℝ)) ≤ n :=
    Nat.floor_le_of_le (by nlinarith [Nat.cast_nonneg (α := ℝ) n])
  refine le_antisymm (Nat.sub_le_iff_le_add.mpr ?_) ?_
  · have hlt : (n : ℝ) < (Nat.ceil ((1 - p) * (n : ℝ)) : ℝ) +
        (Nat.floor (p * (n : ℝ)) : ℝ) + 1 := by
      linarith [Nat.lt_floor_add_one (p * (n : ℝ)), Nat.le_ceil ((1 - p) * (n : ℝ))]
    have hnat : n < Nat.ceil ((1 - p) * (n : ℝ)) + Nat.floor (p * (n : ℝ)) + 1 := by
      exact_mod_cast hlt
    omega
  · rw [Nat.ceil_le, Nat.cast_sub hle]
    linarith [Nat.floor_le (mul_nonneg hp0 (Nat.cast_nonneg n))]

private lemma card_touching_sdiff_add_confined [DecidableEq V] (H : MultiHypergraph V E)
    (A : Finset V) :
    #(H.edges.filter (fun e ↦ (H.inc e ∩ (H.verts \ A)).Nonempty)) + #(confinedEdges H A) =
      #H.edges := by
  have hcompl : confinedEdges H A =
      H.edges.filter (fun e ↦ ¬ (H.inc e ∩ (H.verts \ A)).Nonempty) := by
    ext e
    simp only [mem_confinedEdges, Finset.mem_filter, Finset.subset_iff,
      Finset.not_nonempty_iff_eq_empty, Finset.eq_empty_iff_forall_notMem, Finset.mem_inter,
      Finset.mem_sdiff]
    refine and_congr_right fun he ↦ ⟨fun h v hv ↦ ?_, fun h v hv ↦ ?_⟩
    · rcases hv with ⟨hve, _, hvnA⟩
      exact hvnA (h hve)
    · by_contra hvA
      exact h v ⟨hv, H.inc_subset_verts he hv, hvA⟩
  rw [hcompl]
  exact Finset.card_filter_add_card_filter_not
    (s := H.edges) (p := fun e ↦ (H.inc e ∩ (H.verts \ A)).Nonempty)

/-- A multi-hypergraph `H` is an exact `(= K, B)`-vertex expander (with edge-touching bound `B`) if
every `K`-element subset `S ⊆ H.verts` meets at least `B` hyperedges of `H`. -/
def IsExactVertexExpander [DecidableEq V] (H : MultiHypergraph V E) (K : ℕ) (B : ℝ) : Prop :=
  ∀ S : Finset V, S ⊆ H.verts → #S = K →
    B ≤ (#(H.edges.filter (fun e ↦ (H.inc e ∩ S).Nonempty)) : ℝ)

lemma isExactVertexExpander_iff [DecidableEq V] {H : MultiHypergraph V E} {K : ℕ} {B : ℝ} :
    IsExactVertexExpander H K B ↔
      ∀ S : Finset V, S ⊆ H.verts → #S = K →
        B ≤ (#(H.edges.filter (fun e ↦ (H.inc e ∩ S).Nonempty)) : ℝ) := by rfl

/-- Complementarity bridge: if every `⌈δ |V|⌉`-element vertex subset of `H` meets at least
`⌈ε_touch |E|⌉` hyperedges (`δ ∈ (0, 1)`, `H.edges.Nonempty`), then `H` is a
`(1 - ε_touch, 1 - δ)`-confiner. -/
theorem IsExactVertexExpander.isConfiner [DecidableEq V] {H : MultiHypergraph V E}
    {δ ε_touch : ℝ} (hE : H.edges.Nonempty) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    (hexp : IsExactVertexExpander H ⌈δ * (#H.verts : ℝ)⌉₊ (⌈ε_touch * (#H.edges : ℝ)⌉₊ : ℝ)) :
    IsConfiner H (1 - ε_touch) (1 - δ) := by
  have hE_pos : (0 : ℝ) < (#H.edges : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hE)
  intro A hAsub hAcard
  have hScard : #(H.verts \ A) = ⌈δ * (#H.verts : ℝ)⌉₊ := by
    rw [Finset.card_sdiff_of_subset hAsub, hAcard,
      sub_floor_eq_ceil_one_sub' (sub_nonneg.mpr hδ.2.le) (by linarith [hδ.1]),
      sub_sub_cancel]
  have htouch : ε_touch * (#H.edges : ℝ) ≤
      (#(H.edges.filter (fun e ↦ (H.inc e ∩ (H.verts \ A)).Nonempty)) : ℝ) :=
    (Nat.le_ceil _).trans (hexp (H.verts \ A) Finset.sdiff_subset hScard)
  have hsum :
      (#(H.edges.filter (fun e ↦ (H.inc e ∩ (H.verts \ A)).Nonempty)) : ℝ) +
        (#(confinedEdges H A) : ℝ) = (#H.edges : ℝ) := by
    exact_mod_cast card_touching_sdiff_add_confined H A
  rw [confinementProb_def, div_le_iff₀ hE_pos]
  linarith

/-- **Vertex Expander Edge-Touching Upper Bound** (§1.3.3, Vertex Expander Corollary part (i)): if
`δ ∈ (0, 1)`, `|V| ≥ 1 / (δ (1 - δ))`, `H.edges.Nonempty`, and every `⌈δ |V|⌉`-element vertex subset
meets at least `⌈ε_touch |E|⌉` hyperedges, then
`ε_touch ≤ 1 - (1 - δ)^(avgUniformity H) + 2 * avgUniformity H / |V|`. -/
theorem vertexExpander_edge_touch_le_part1 [DecidableEq V] {H : MultiHypergraph V E}
    {δ ε_touch : ℝ} (hE : H.edges.Nonempty) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    (hn : 1 / (δ * (1 - δ)) ≤ (#H.verts : ℝ))
    (hexp : IsExactVertexExpander H ⌈δ * (#H.verts : ℝ)⌉₊ (⌈ε_touch * (#H.edges : ℝ)⌉₊ : ℝ)) :
    ε_touch ≤ 1 - (1 - δ) ^ avgUniformity H + 2 * avgUniformity H / (#H.verts : ℝ) := by
  have hconf := hexp.isConfiner hE hδ
  have hn_p : 1 / ((1 - δ) * (1 - (1 - δ))) ≤ (#H.verts : ℝ) := by
    simpa [sub_sub_cancel, mul_comm] using hn
  have hlb := isConfiner_lower_bound_general hE (sub_pos.mpr hδ.2) (by linarith [hδ.1]) hn_p hconf
  linarith

end VertexExpanders

end

end Papers.arxiv_2601_20039
