module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vanessa Dan, "On the degree distribution of
   large tentacular Bienaymé-Galton-Watson trees", arXiv:2607.14792,
   https://arxiv.org/abs/2607.14792v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.BranchingProcess.LukasiewiczWalk
public import PaperLib.Probability.BranchingProcess.Semigroup
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.ProductMeasure

/-!
# Standing Regime, Canonical BGW Space, and Transformed Step Laws

This module defines the standing sublinear-leaf regime, the canonical Ulam–Harris probability
space and conditioned laws for Bienaymé–Galton–Watson (BGW) trees, vertex outdegree statistics,
and the transformed random-walk step distributions for `arXiv:2607.14792v1`:

1. **Sublinear-leaf regime**: `Papers.arxiv_2607_14792.SublinearLeafRegime` and
   `Papers.arxiv_2607_14792.HasPosBinaryOffspring`, together with basic asymptotic and mass
   consequences (`μ.real {0} < 1`, `1 ≤ k n`, `2 * k n ≤ n`, `n - k n → ∞`, `k n / (n - k n) → 0`).
2. **Canonical $\mu$-BGW probability space and conditioned laws**:
   `Papers.arxiv_2607_14792.BGWSpace`, `Papers.arxiv_2607_14792.bgwMeasure`,
   `Papers.arxiv_2607_14792.bgwTree`, `Papers.arxiv_2607_14792.treesOfSize`,
   `Papers.arxiv_2607_14792.treesOfSizeLeaves`, `Papers.arxiv_2607_14792.bgwSizeEvent`,
   `Papers.arxiv_2607_14792.bgwSizeLeavesEvent`, `Papers.arxiv_2607_14792.condBGWMeasure`,
   measurability of size/leaf events, exact Galton–Watson cylinder weights, and measurable tree
   statistics `Papers.arxiv_2607_14792.treePhi` and `Papers.arxiv_2607_14792.treeDegMax`.
3. **Transformed step distributions and non-vacuity**:
   the Łukasiewicz step law `Papers.arxiv_2607_14792.stepLaw` on $\mathbb{Z}$, the conditioned
   positive-offspring step law `Papers.arxiv_2607_14792.nonnegStepLaw` on $\mathbb{N}$, the
   $d$-truncated step law `Papers.arxiv_2607_14792.truncStepLaw` on $\mathbb{N}$, and an
   explicit non-vacuity witness using `ProbabilityTheory.binaryOffspringMeasure`.

## Main declarations

- `Papers.arxiv_2607_14792.SublinearLeafRegime`,
  `Papers.arxiv_2607_14792.HasPosBinaryOffspring`: standing offspring and leaf-asymptotic regime.
- `Papers.arxiv_2607_14792.BGWSpace`, `Papers.arxiv_2607_14792.bgwMeasure`,
  `Papers.arxiv_2607_14792.bgwTree`, `Papers.arxiv_2607_14792.treesOfSize`,
  `Papers.arxiv_2607_14792.treesOfSizeLeaves`, `Papers.arxiv_2607_14792.bgwSizeEvent`,
  `Papers.arxiv_2607_14792.bgwSizeLeavesEvent`, `Papers.arxiv_2607_14792.condBGWMeasure`:
  canonical $\mu$-BGW product probability space and conditioned measures.
- `Papers.arxiv_2607_14792.bgwMeasure_real_aliveSet_eq_gwTreeWeight`,
  `Papers.arxiv_2607_14792.treePhi`, `Papers.arxiv_2607_14792.treeDegMax`: cylinder weights and
  measurable vertex-degree counts.
- `Papers.arxiv_2607_14792.stepLaw`, `Papers.arxiv_2607_14792.nonnegStepLaw`,
  `Papers.arxiv_2607_14792.truncStepLaw`: shifted, non-negative, and truncated step laws.

## Source correspondence

- `main.tex` (`arXiv:2607.14792v1`):
  - Section 1 & Section 3: `SublinearLeafRegime`, `HasPosBinaryOffspring`,
    `treesOfSize`, `treesOfSizeLeaves`, `treePhi`, `treeDegMax`.
  - Section 2.2 (BGW trees and random walks): `BGWSpace`, `bgwMeasure`, `bgwTree`, `bgwSizeEvent`,
    `bgwSizeLeavesEvent`, `condBGWMeasure`, `bgwMeasure_real_aliveSet_eq_gwTreeWeight`, `stepLaw`,
    `nonnegStepLaw`.
  - Section 4.1.2: `truncStepLaw`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_14792

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal Finset

/-! ### 1. Standing sublinear-leaf regime -/

section SublinearRegime

/-- Standing paper regime for an offspring measure $\mu$ on $\mathbb{N}$ and a leaf-count sequence
$k : \mathbb{N} \to \mathbb{N}$: $\mu$ is a probability measure with $\mu(\{0\}) > 0$ and
$\mu(\{1\}) > 0$, while $k_n = o(n)$ and $k_n \to \infty$ as $n \to \infty$. -/
structure SublinearLeafRegime (μ : Measure ℕ) (k : ℕ → ℕ) : Prop where
  /-- $\mu$ is a probability measure on $\mathbb{N}$. -/
  isProb : IsProbabilityMeasure μ
  /-- Offspring count $0$ has strictly positive probability. -/
  zero_pos : 0 < μ.real {0}
  /-- Offspring count $1$ has strictly positive probability. -/
  one_pos : 0 < μ.real {1}
  /-- The leaf fraction $k_n / n$ tends to $0$ as $n \to \infty$. -/
  sublinear : Tendsto (fun n ↦ (k n : ℝ) / (n : ℝ)) atTop (𝓝 0)
  /-- The leaf count $k_n$ diverges to $\infty$ as $n \to \infty$. -/
  tendsto_atTop : Tendsto k atTop atTop

/-- Positivity condition $\mu_{\mathbb{R}}(\{2\}) > 0$ on binary offspring. -/
def HasPosBinaryOffspring (μ : Measure ℕ) : Prop :=
  0 < μ.real {2}

/-- Definitional unfolding of `Papers.arxiv_2607_14792.HasPosBinaryOffspring`. -/
theorem hasPosBinaryOffspring_def (μ : Measure ℕ) :
    HasPosBinaryOffspring μ = (0 < μ.real {2}) := by rfl

/-- Characterization of `Papers.arxiv_2607_14792.HasPosBinaryOffspring`. -/
@[simp, grind =]
theorem hasPosBinaryOffspring_iff (μ : Measure ℕ) :
    HasPosBinaryOffspring μ ↔ 0 < μ.real {2} := by rfl

/-- Under `Papers.arxiv_2607_14792.SublinearLeafRegime`, $\mu_{\mathbb{R}}(\{0\}) < 1$. -/
theorem SublinearLeafRegime.measure_real_zero_lt_one {μ : Measure ℕ} {k : ℕ → ℕ}
    (h : SublinearLeafRegime μ k) : μ.real {0} < 1 := by
  have := h.isProb
  have hdisj : Disjoint ({0} : Set ℕ) {1} := by simp
  have hle : μ.real ({0} ∪ {1}) ≤ 1 := by
    simp
  rw [measureReal_union hdisj (measurableSet_singleton 1)] at hle
  linarith [h.one_pos]

/-- Under `Papers.arxiv_2607_14792.SublinearLeafRegime`, $1 - \mu_{\mathbb{R}}(\{0\}) > 0$. -/
theorem SublinearLeafRegime.one_sub_zero_pos {μ : Measure ℕ} {k : ℕ → ℕ}
    (h : SublinearLeafRegime μ k) : 0 < 1 - μ.real {0} :=
  sub_pos.mpr h.measure_real_zero_lt_one

/-- Under `Papers.arxiv_2607_14792.SublinearLeafRegime`, eventually $1 \le k_n$. -/
theorem SublinearLeafRegime.eventually_one_le_k {μ : Measure ℕ} {k : ℕ → ℕ}
    (h : SublinearLeafRegime μ k) : ∀ᶠ n in atTop, 1 ≤ k n :=
  h.tendsto_atTop.eventually (eventually_ge_atTop 1)

/-- Under `Papers.arxiv_2607_14792.SublinearLeafRegime`, eventually $2 k_n \le n$. -/
theorem SublinearLeafRegime.eventually_two_mul_k_le_n {μ : Measure ℕ} {k : ℕ → ℕ}
    (h : SublinearLeafRegime μ k) : ∀ᶠ n in atTop, 2 * k n ≤ n := by
  have hlt : ∀ᶠ n in atTop, (k n : ℝ) / (n : ℝ) < 1 / 2 :=
    h.sublinear.eventually (Iio_mem_nhds (by norm_num))
  filter_upwards [hlt, eventually_ge_atTop 1] with n hn hn1
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [div_lt_iff₀ hnpos] at hn
  have hcast : ((2 * k n : ℕ) : ℝ) ≤ (n : ℝ) := by push_cast; linarith
  exact Nat.cast_le.mp hcast

/-- Under `Papers.arxiv_2607_14792.SublinearLeafRegime`, eventually $k_n < n$. -/
theorem SublinearLeafRegime.eventually_k_lt_n {μ : Measure ℕ} {k : ℕ → ℕ}
    (h : SublinearLeafRegime μ k) : ∀ᶠ n in atTop, k n < n := by
  filter_upwards [h.eventually_one_le_k, h.eventually_two_mul_k_le_n] with n hk1 hk2
  omega

/-- Under `Papers.arxiv_2607_14792.SublinearLeafRegime`, $n - k_n \to \infty$ as
$n \to \infty$. -/
theorem SublinearLeafRegime.tendsto_sub_k_atTop {μ : Measure ℕ} {k : ℕ → ℕ}
    (h : SublinearLeafRegime μ k) : Tendsto (fun n ↦ n - k n) atTop atTop := by
  refine tendsto_atTop_atTop.mpr fun b ↦ ?_
  obtain ⟨N, hN⟩ := eventually_atTop.mp h.eventually_two_mul_k_le_n
  refine ⟨max N (2 * b), fun n hn ↦ ?_⟩
  have h1 := hN n ((le_max_left _ _).trans hn)
  have h2 : 2 * b ≤ n := (le_max_right _ _).trans hn
  omega

/-- Under `Papers.arxiv_2607_14792.SublinearLeafRegime`, $k_n / (n - k_n) \to 0$ as
$n \to \infty$. -/
theorem SublinearLeafRegime.tendsto_k_div_sub_k {μ : Measure ℕ} {k : ℕ → ℕ}
    (h : SublinearLeafRegime μ k) :
    Tendsto (fun n ↦ (k n : ℝ) / ((n - k n : ℕ) : ℝ)) atTop (𝓝 0) := by
  have h2 : Tendsto (fun n ↦ 2 * ((k n : ℝ) / (n : ℝ))) atTop (𝓝 0) := by
    simpa using h.sublinear.const_mul 2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2
    (Eventually.of_forall fun _ ↦ by positivity) ?_
  filter_upwards [h.eventually_two_mul_k_le_n, eventually_ge_atTop 1] with n hkn hn1
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsub_pos : (0 : ℝ) < ((n - k n : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsub_ge : (n : ℝ) ≤ 2 * ((n - k n : ℕ) : ℝ) := by
    have : n ≤ 2 * (n - k n) := by omega
    exact_mod_cast this
  rw [mul_div_assoc', div_le_div_iff₀ hsub_pos hnpos]
  nlinarith [Nat.cast_nonneg (α := ℝ) (k n)]

end SublinearRegime

/-! ### 2. Canonical $\mu$-BGW probability space and conditioned laws -/

section BGWProbabilitySpace

/-- Canonical Ulam–Harris configuration space $\mathbb{N}^{\mathcal{U}}$ indexed by
$\mathrm{List}\;\mathbb{N}$. -/
abbrev BGWSpace := List ℕ → ℕ

/-- The $\mu$-Bienaymé–Galton–Watson product probability measure $\bigotimes_{u \in \mathcal{U}}
\mu$ on `Papers.arxiv_2607_14792.BGWSpace`. -/
noncomputable def bgwMeasure (μ : Measure ℕ) : Measure BGWSpace :=
  Measure.infinitePi (fun _ : List ℕ ↦ μ)

/-- Definitional unfolding of `Papers.arxiv_2607_14792.bgwMeasure`. -/
theorem bgwMeasure_def (μ : Measure ℕ) :
    bgwMeasure μ = Measure.infinitePi (fun _ : List ℕ ↦ μ) := by rfl

/-- When $\mu$ is a probability measure on $\mathbb{N}$, `Papers.arxiv_2607_14792.bgwMeasure`
$\mu$ is a probability measure on `Papers.arxiv_2607_14792.BGWSpace`. -/
instance instIsProbabilityMeasureBGWMeasure (μ : Measure ℕ) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (bgwMeasure μ) := by
  rw [bgwMeasure_def]; infer_instance

/-- The random rooted planar tree $T(\omega) \subseteq \mathrm{List}\;\mathbb{N}$ realized by an
offspring configuration $\omega \in \mathrm{BGWSpace}$. -/
def bgwTree (ω : BGWSpace) : Set (List ℕ) :=
  ulamHarrisAliveSet ω

/-- Definitional unfolding of `Papers.arxiv_2607_14792.bgwTree`. -/
theorem bgwTree_def (ω : BGWSpace) :
    bgwTree ω = ulamHarrisAliveSet ω := by rfl

/-- Membership characterization for `Papers.arxiv_2607_14792.bgwTree`. -/
@[simp, grind =]
theorem mem_bgwTree_iff {ω : BGWSpace} {u : List ℕ} :
    u ∈ bgwTree ω ↔ ulamHarrisAlive ω u = true := by rfl

/-- The root word $[]$ always belongs to `Papers.arxiv_2607_14792.bgwTree` $\omega$. -/
theorem nil_mem_bgwTree (ω : BGWSpace) : [] ∈ bgwTree ω :=
  nil_mem_ulamHarrisAliveSet ω

/-- The set $\mathbb{T}_n$ of finite rooted ordered trees with $n$ vertices. -/
def treesOfSize (n : ℕ) : Set (Finset (List ℕ)) :=
  {V | IsRootedOrderedTree V ∧ V.card = n}

/-- Definitional unfolding of `Papers.arxiv_2607_14792.treesOfSize`. -/
theorem treesOfSize_def (n : ℕ) :
    treesOfSize n = {V | IsRootedOrderedTree V ∧ V.card = n} := by rfl

/-- Membership characterization for `Papers.arxiv_2607_14792.treesOfSize`. -/
@[simp, grind =]
theorem mem_treesOfSize_iff {n : ℕ} {V : Finset (List ℕ)} :
    V ∈ treesOfSize n ↔ IsRootedOrderedTree V ∧ V.card = n := by rfl

/-- The set $\mathbb{T}_n^m$ of finite rooted ordered trees with $n$ vertices and $m$ leaves. -/
def treesOfSizeLeaves (n m : ℕ) : Set (Finset (List ℕ)) :=
  {V | IsRootedOrderedTree V ∧ V.card = n ∧ #{u ∈ V | treeOffspringCount V u = 0} = m}

/-- Definitional unfolding of `Papers.arxiv_2607_14792.treesOfSizeLeaves`. -/
theorem treesOfSizeLeaves_def (n m : ℕ) :
    treesOfSizeLeaves n m =
      {V | IsRootedOrderedTree V ∧ V.card = n ∧ #{u ∈ V | treeOffspringCount V u = 0} = m} := by
  rfl

/-- Membership characterization for `Papers.arxiv_2607_14792.treesOfSizeLeaves`. -/
@[simp, grind =]
theorem mem_treesOfSizeLeaves_iff {n m : ℕ} {V : Finset (List ℕ)} :
    V ∈ treesOfSizeLeaves n m ↔
      IsRootedOrderedTree V ∧ V.card = n ∧ #{u ∈ V | treeOffspringCount V u = 0} = m := by rfl

/-- The event $\{T \in \mathbb{T}_n\} \subseteq \mathrm{BGWSpace}$ that the BGW tree has $n$
vertices. -/
def bgwSizeEvent (n : ℕ) : Set BGWSpace :=
  {ω | ∃ V : Finset (List ℕ), V ∈ treesOfSize n ∧ bgwTree ω = (V : Set (List ℕ))}

/-- Definitional unfolding of `Papers.arxiv_2607_14792.bgwSizeEvent`. -/
theorem bgwSizeEvent_def (n : ℕ) :
    bgwSizeEvent n =
      {ω | ∃ V : Finset (List ℕ), V ∈ treesOfSize n ∧ bgwTree ω = (V : Set (List ℕ))} := by rfl

/-- Membership characterization for `Papers.arxiv_2607_14792.bgwSizeEvent`. -/
@[simp, grind =]
theorem mem_bgwSizeEvent_iff {n : ℕ} {ω : BGWSpace} :
    ω ∈ bgwSizeEvent n ↔
      ∃ V : Finset (List ℕ), V ∈ treesOfSize n ∧ bgwTree ω = (V : Set (List ℕ)) := by rfl

/-- The event $\{T \in \mathbb{T}_n^m\} \subseteq \mathrm{BGWSpace}$ that the BGW tree has $n$
vertices and $m$ leaves. -/
def bgwSizeLeavesEvent (n m : ℕ) : Set BGWSpace :=
  {ω | ∃ V : Finset (List ℕ), V ∈ treesOfSizeLeaves n m ∧ bgwTree ω = (V : Set (List ℕ))}

/-- Definitional unfolding of `Papers.arxiv_2607_14792.bgwSizeLeavesEvent`. -/
theorem bgwSizeLeavesEvent_def (n m : ℕ) :
    bgwSizeLeavesEvent n m =
      {ω | ∃ V : Finset (List ℕ), V ∈ treesOfSizeLeaves n m ∧ bgwTree ω = (V : Set (List ℕ))} :=
  by rfl

/-- Membership characterization for `Papers.arxiv_2607_14792.bgwSizeLeavesEvent`. -/
@[simp, grind =]
theorem mem_bgwSizeLeavesEvent_iff {n m : ℕ} {ω : BGWSpace} :
    ω ∈ bgwSizeLeavesEvent n m ↔
      ∃ V : Finset (List ℕ), V ∈ treesOfSizeLeaves n m ∧ bgwTree ω = (V : Set (List ℕ)) :=
  by rfl

/-- The conditioned $\mu$-BGW law $\mathbb{P}(\cdot \mid T \in \mathbb{T}_n^m)$ on
`Papers.arxiv_2607_14792.BGWSpace`. -/
noncomputable def condBGWMeasure (μ : Measure ℕ) (n m : ℕ) : Measure BGWSpace :=
  (bgwMeasure μ)[|bgwSizeLeavesEvent n m]

/-- Definitional unfolding of `Papers.arxiv_2607_14792.condBGWMeasure`. -/
theorem condBGWMeasure_def (μ : Measure ℕ) (n m : ℕ) :
    condBGWMeasure μ n m = (bgwMeasure μ)[|bgwSizeLeavesEvent n m] := by rfl

private lemma isRootedOrderedTree_of_bgwTree_eq {V : Finset (List ℕ)} {ω : BGWSpace}
    (hω : bgwTree ω = (V : Set (List ℕ))) : IsRootedOrderedTree V := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← Finset.mem_coe, ← hω]; exact nil_mem_bgwTree ω
  · intro u v huv hv
    rw [← Finset.mem_coe, ← hω] at hv ⊢
    exact mem_ulamHarrisAliveSet_of_prefix huv hv
  · intro u i j hj hij
    rw [← Finset.mem_coe, ← hω] at hj ⊢
    rw [mem_bgwTree_iff, ulamHarrisAlive_snoc, Bool.and_eq_true, decide_eq_true_eq] at hj ⊢
    exact ⟨hj.1, hij.trans hj.2⟩

private lemma aliveSet_eq_coe_eq_pi {V : Finset (List ℕ)} (hV : IsRootedOrderedTree V) :
    {ω : BGWSpace | bgwTree ω = (V : Set (List ℕ))} =
      Set.pi (V : Set (List ℕ)) (fun u ↦ {treeOffspringCount V u}) := by
  ext ω
  simp only [Set.mem_ofPred_eq, bgwTree_def, hV.ulamHarrisAliveSet_eq_coe_iff, Set.mem_pi,
    Finset.mem_coe, Set.mem_singleton_iff]

/-- For every finite word set $V \subseteq \mathrm{List}\;\mathbb{N}$, the cylinder event
$\{\omega \mid T(\omega) = V\}$ is measurable in the product $\sigma$-algebra on
`Papers.arxiv_2607_14792.BGWSpace`. -/
theorem measurableSet_bgwTree_eq (V : Finset (List ℕ)) :
    MeasurableSet {ω : BGWSpace | bgwTree ω = (V : Set (List ℕ))} := by
  by_cases hV : IsRootedOrderedTree V
  · rw [aliveSet_eq_coe_eq_pi hV]
    exact MeasurableSet.pi V.countable_toSet fun _ _ ↦ measurableSet_singleton _
  · have hemp : {ω : BGWSpace | bgwTree ω = (V : Set (List ℕ))} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      exact fun hω ↦ hV (isRootedOrderedTree_of_bgwTree_eq hω)
    rw [hemp]
    exact MeasurableSet.empty

/-- Measurability of `Papers.arxiv_2607_14792.bgwSizeEvent` $n$ on
`Papers.arxiv_2607_14792.BGWSpace`. -/
theorem measurableSet_bgwSizeEvent (n : ℕ) :
    MeasurableSet (bgwSizeEvent n) := by
  have heq : bgwSizeEvent n =
      ⋃ V ∈ treesOfSize n, {ω : BGWSpace | bgwTree ω = (V : Set (List ℕ))} := by
    ext ω; simp [bgwSizeEvent]
  rw [heq]
  exact MeasurableSet.biUnion (Set.to_countable _) fun V _ ↦ measurableSet_bgwTree_eq V

/-- Measurability of `Papers.arxiv_2607_14792.bgwSizeLeavesEvent` $n\;m$ on
`Papers.arxiv_2607_14792.BGWSpace`. -/
theorem measurableSet_bgwSizeLeavesEvent (n m : ℕ) :
    MeasurableSet (bgwSizeLeavesEvent n m) := by
  have heq : bgwSizeLeavesEvent n m =
      ⋃ V ∈ treesOfSizeLeaves n m, {ω : BGWSpace | bgwTree ω = (V : Set (List ℕ))} := by
    ext ω; simp [bgwSizeLeavesEvent]
  rw [heq]
  exact MeasurableSet.biUnion (Set.to_countable _) fun V _ ↦ measurableSet_bgwTree_eq V

/-- Exact Galton–Watson cylinder probability $\mathbb{P}_\mu(T(\omega) = V) = W_\mu(V)$ for any
finite rooted ordered tree $V$. -/
theorem bgwMeasure_real_aliveSet_eq_gwTreeWeight (μ : Measure ℕ) [IsProbabilityMeasure μ]
    {V : Finset (List ℕ)} (hV : IsRootedOrderedTree V) :
    (bgwMeasure μ).real {ω : BGWSpace | bgwTree ω = (V : Set (List ℕ))} = gwTreeWeight μ V := by
  rw [aliveSet_eq_coe_eq_pi hV, Measure.real, bgwMeasure_def,
    Measure.infinitePi_pi _ (fun _ _ ↦ measurableSet_singleton _),
    ENNReal.toReal_prod, gwTreeWeight_apply]
  rfl

/-- The number $\phi_i(T(\omega))$ of vertices in $T(\omega)$ having exactly $i$ children when
$T(\omega)$ is a finite rooted ordered tree, and $0$ otherwise. -/
noncomputable def treePhi (i : ℕ) (ω : BGWSpace) : ℕ := by
  classical
  exact if h : ∃ V : Finset (List ℕ), IsRootedOrderedTree V ∧ bgwTree ω = (V : Set (List ℕ)) then
    #{u ∈ h.choose | treeOffspringCount h.choose u = i}
  else 0

/-- Evaluation of `Papers.arxiv_2607_14792.treePhi` when $T(\omega)$ equals a finite rooted
ordered tree $V$. -/
theorem treePhi_eq_of_aliveSet (i : ℕ) {ω : BGWSpace} {V : Finset (List ℕ)}
    (hV : IsRootedOrderedTree V) (hω : bgwTree ω = (V : Set (List ℕ))) :
    treePhi i ω = #{u ∈ V | treeOffspringCount V u = i} := by
  classical
  simp only [treePhi]
  split_ifs with h
  · have hcoe : (h.choose : Set (List ℕ)) = (V : Set (List ℕ)) :=
      h.choose_spec.2.symm.trans hω
    rw [Finset.coe_injective hcoe]
  · exact absurd ⟨V, hV, hω⟩ h

private lemma treePhi_eq_zero_of_not_finite_tree (i : ℕ) {ω : BGWSpace}
    (h : ¬ ∃ V : Finset (List ℕ), IsRootedOrderedTree V ∧ bgwTree ω = (V : Set (List ℕ))) :
    treePhi i ω = 0 := by
  classical
  simp only [treePhi]
  split_ifs
  rfl

private lemma measurableSet_treePhi_singleton_of_ne_zero (i : ℕ) {c : ℕ} (hc : c ≠ 0) :
    MeasurableSet (treePhi i ⁻¹' {c}) := by
  have hfib : treePhi i ⁻¹' {c} =
      ⋃ (V : Finset (List ℕ))
        (_ : IsRootedOrderedTree V ∧ #{u ∈ V | treeOffspringCount V u = i} = c),
        {ω : BGWSpace | bgwTree ω = (V : Set (List ℕ))} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion]
    refine ⟨fun h ↦ ?_, ?_⟩
    · by_cases hex : ∃ V : Finset (List ℕ), IsRootedOrderedTree V ∧ bgwTree ω = (V : Set (List ℕ))
      · rcases hex with ⟨V, hV, hω⟩
        exact ⟨V, ⟨hV, (treePhi_eq_of_aliveSet i hV hω).symm.trans h⟩, hω⟩
      · exact absurd ((treePhi_eq_zero_of_not_finite_tree i hex).symm.trans h) (Ne.symm hc)
    · rintro ⟨V, ⟨hV, hcard⟩, hω⟩
      exact (treePhi_eq_of_aliveSet i hV hω).trans hcard
  rw [hfib]
  exact MeasurableSet.biUnion (Set.to_countable _) fun V _ ↦ measurableSet_bgwTree_eq V

/-- Product measurability of `Papers.arxiv_2607_14792.treePhi` $i$ on
`Papers.arxiv_2607_14792.BGWSpace`. -/
@[fun_prop]
theorem measurable_treePhi (i : ℕ) : Measurable (treePhi i) := by
  refine measurable_to_countable' fun c ↦ ?_
  by_cases hc : c = 0
  · subst hc
    have hcomp : treePhi i ⁻¹' {0} =
        (⋃ (d : ℕ) (_ : d ≠ 0), treePhi i ⁻¹' {d})ᶜ := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_compl_iff, Set.mem_iUnion,
        not_exists]
      exact ⟨fun h0 d hd h ↦ hd (h.symm.trans h0),
        fun h ↦ by_contra fun h0 ↦ h _ h0 rfl⟩
    rw [hcomp]
    exact MeasurableSet.compl (MeasurableSet.biUnion (Set.to_countable _)
      fun d hd ↦ measurableSet_treePhi_singleton_of_ne_zero i hd)
  · exact measurableSet_treePhi_singleton_of_ne_zero i hc

/-- The maximal child count $\Delta^+(T(\omega)) = \max_{u \in T(\omega)} c_u(T(\omega))$ when
$T(\omega)$ is a finite rooted ordered tree, and $0$ otherwise. -/
noncomputable def treeDegMax (ω : BGWSpace) : ℕ := by
  classical
  exact if h : ∃ V : Finset (List ℕ), IsRootedOrderedTree V ∧ bgwTree ω = (V : Set (List ℕ)) then
    h.choose.sup (treeOffspringCount h.choose)
  else 0

/-- Evaluation of `Papers.arxiv_2607_14792.treeDegMax` when $T(\omega)$ equals a finite rooted
ordered tree $V$. -/
theorem treeDegMax_eq_of_aliveSet {ω : BGWSpace} {V : Finset (List ℕ)}
    (hV : IsRootedOrderedTree V) (hω : bgwTree ω = (V : Set (List ℕ))) :
    treeDegMax ω = V.sup (treeOffspringCount V) := by
  classical
  simp only [treeDegMax]
  split_ifs with h
  · have hcoe : (h.choose : Set (List ℕ)) = (V : Set (List ℕ)) :=
      h.choose_spec.2.symm.trans hω
    rw [Finset.coe_injective hcoe]
  · exact absurd ⟨V, hV, hω⟩ h

private lemma treeDegMax_eq_zero_of_not_finite_tree {ω : BGWSpace}
    (h : ¬ ∃ V : Finset (List ℕ), IsRootedOrderedTree V ∧ bgwTree ω = (V : Set (List ℕ))) :
    treeDegMax ω = 0 := by
  classical
  simp only [treeDegMax]
  split_ifs
  rfl

private lemma measurableSet_treeDegMax_singleton_of_ne_zero {c : ℕ} (hc : c ≠ 0) :
    MeasurableSet (treeDegMax ⁻¹' {c}) := by
  have hfib : treeDegMax ⁻¹' {c} =
      ⋃ (V : Finset (List ℕ))
        (_ : IsRootedOrderedTree V ∧ V.sup (treeOffspringCount V) = c),
        {ω : BGWSpace | bgwTree ω = (V : Set (List ℕ))} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion]
    refine ⟨fun h ↦ ?_, ?_⟩
    · by_cases hex : ∃ V : Finset (List ℕ), IsRootedOrderedTree V ∧ bgwTree ω = (V : Set (List ℕ))
      · rcases hex with ⟨V, hV, hω⟩
        exact ⟨V, ⟨hV, (treeDegMax_eq_of_aliveSet hV hω).symm.trans h⟩, hω⟩
      · exact absurd ((treeDegMax_eq_zero_of_not_finite_tree hex).symm.trans h) (Ne.symm hc)
    · rintro ⟨V, ⟨hV, hsup⟩, hω⟩
      exact (treeDegMax_eq_of_aliveSet hV hω).trans hsup
  rw [hfib]
  exact MeasurableSet.biUnion (Set.to_countable _) fun V _ ↦ measurableSet_bgwTree_eq V

/-- Product measurability of `Papers.arxiv_2607_14792.treeDegMax` on
`Papers.arxiv_2607_14792.BGWSpace`. -/
@[fun_prop]
theorem measurable_treeDegMax : Measurable treeDegMax := by
  refine measurable_to_countable' fun c ↦ ?_
  by_cases hc : c = 0
  · subst hc
    have hcomp : treeDegMax ⁻¹' {0} =
        (⋃ (d : ℕ) (_ : d ≠ 0), treeDegMax ⁻¹' {d})ᶜ := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_compl_iff, Set.mem_iUnion,
        not_exists]
      exact ⟨fun h0 d hd h ↦ hd (h.symm.trans h0),
        fun h ↦ by_contra fun h0 ↦ h _ h0 rfl⟩
    rw [hcomp]
    exact MeasurableSet.compl (MeasurableSet.biUnion (Set.to_countable _)
      fun d hd ↦ measurableSet_treeDegMax_singleton_of_ne_zero hd)
  · exact measurableSet_treeDegMax_singleton_of_ne_zero hc

end BGWProbabilitySpace

/-! ### 3. Transformed step laws and non-vacuity witness -/

section TransformedStepLaws

/-- The shifted Łukasiewicz step distribution $\nu(i) = \mu(i + 1)$ ($i \ge -1$) on $\mathbb{Z}$,
defined as the pushforward of $\mu$ along $j \mapsto j - 1$. -/
noncomputable def stepLaw (μ : Measure ℕ) : Measure ℤ :=
  μ.map (fun j : ℕ ↦ (j : ℤ) - 1)

/-- Definitional unfolding of `Papers.arxiv_2607_14792.stepLaw`. -/
theorem stepLaw_def (μ : Measure ℕ) :
    stepLaw μ = μ.map (fun j : ℕ ↦ (j : ℤ) - 1) := by rfl

/-- When $\mu$ is a probability measure on $\mathbb{N}$, `Papers.arxiv_2607_14792.stepLaw` $\mu$
is a probability measure on $\mathbb{Z}$. -/
instance instIsProbabilityMeasureStepLaw (μ : Measure ℕ) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (stepLaw μ) where
  measure_univ := by
    rw [stepLaw_def, Measure.map_apply (measurable_of_countable _) MeasurableSet.univ,
      Set.preimage_univ, measure_univ]

/-- Singleton evaluation of `Papers.arxiv_2607_14792.stepLaw` $\mu$. -/
@[simp, grind =]
theorem stepLaw_singleton (μ : Measure ℕ) (i : ℤ) :
    stepLaw μ {i} = if -1 ≤ i then μ {(i + 1).toNat} else 0 := by
  rw [stepLaw_def, Measure.map_apply (measurable_of_countable _) (measurableSet_singleton i)]
  split_ifs with hi
  · congr 1
    ext j
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    omega
  · have hemp : (fun j : ℕ ↦ (j : ℤ) - 1) ⁻¹' {i} = ∅ := by
      ext j
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
      omega
    rw [hemp, measure_empty]

/-- Real singleton evaluation of `Papers.arxiv_2607_14792.stepLaw` $\mu$. -/
@[simp, grind =]
theorem stepLaw_real_singleton (μ : Measure ℕ) (i : ℤ) :
    (stepLaw μ).real {i} = if -1 ≤ i then μ.real {(i + 1).toNat} else 0 := by
  simp only [Measure.real, stepLaw_singleton]
  split_ifs <;> simp

/-- `Papers.arxiv_2607_14792.stepLaw` $\mu$ assigns zero mass to $(-\infty, -1) \subset
\mathbb{Z}$. -/
@[simp, grind =]
theorem stepLaw_Iio_neg_one (μ : Measure ℕ) :
    stepLaw μ (Set.Iio (-1)) = 0 := by
  rw [stepLaw_def, Measure.map_apply (measurable_of_countable _) measurableSet_Iio]
  have hemp : (fun j : ℕ ↦ (j : ℤ) - 1) ⁻¹' Set.Iio (-1) = ∅ := by
    ext j
    simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_empty_iff_false, iff_false]
    omega
  rw [hemp, measure_empty]

/-- The conditioned positive-offspring step distribution $\xi(i) = \mu(i + 1) / (1 - \mu(0))$ on
$\mathbb{N}$. -/
noncomputable def nonnegStepLaw (μ : Measure ℕ) : Measure ℕ :=
  Measure.sum fun i : ℕ ↦ ENNReal.ofReal (μ.real {i + 1} / (1 - μ.real {0})) • Measure.dirac i

/-- Definitional unfolding of `Papers.arxiv_2607_14792.nonnegStepLaw`. -/
theorem nonnegStepLaw_def (μ : Measure ℕ) :
    nonnegStepLaw μ =
      Measure.sum fun i : ℕ ↦
        ENNReal.ofReal (μ.real {i + 1} / (1 - μ.real {0})) • Measure.dirac i := by rfl

/-- Singleton evaluation of `Papers.arxiv_2607_14792.nonnegStepLaw` $\mu$. -/
@[simp, grind =]
theorem nonnegStepLaw_singleton (μ : Measure ℕ) (i : ℕ) :
    nonnegStepLaw μ {i} = ENNReal.ofReal (μ.real {i + 1} / (1 - μ.real {0})) := by
  rw [nonnegStepLaw_def, Measure.sum_apply _ (measurableSet_singleton i), tsum_eq_single i]
  · simp [Measure.dirac_apply_of_mem (Set.mem_singleton i)]
  · intro j hji
    simp [Measure.dirac_apply' _ (measurableSet_singleton i), Ne.symm hji]

/-- Real singleton evaluation of `Papers.arxiv_2607_14792.nonnegStepLaw` $\mu$ for any probability
measure $\mu$ on $\mathbb{N}$. -/
@[simp, grind =]
theorem nonnegStepLaw_real_singleton (μ : Measure ℕ) [IsProbabilityMeasure μ] (i : ℕ) :
    (nonnegStepLaw μ).real {i} = μ.real {i + 1} / (1 - μ.real {0}) := by
  have hle : μ.real {0} ≤ 1 := by simp
  have hnonneg : 0 ≤ μ.real {i + 1} / (1 - μ.real {0}) :=
    div_nonneg measureReal_nonneg (sub_nonneg.mpr hle)
  rw [Measure.real, nonnegStepLaw_singleton, ENNReal.toReal_ofReal hnonneg]

/-- When $\mu$ is a probability measure on $\mathbb{N}$ with $\mu_{\mathbb{R}}(\{0\}) < 1$,
`Papers.arxiv_2607_14792.nonnegStepLaw` $\mu$ is a probability measure on $\mathbb{N}$. -/
theorem isProbabilityMeasure_nonnegStepLaw (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (h0 : μ.real {0} < 1) :
    IsProbabilityMeasure (nonnegStepLaw μ) where
  measure_univ := by
    rw [nonnegStepLaw_def, Measure.sum_apply _ MeasurableSet.univ]
    simp only [smul_apply, measure_univ, smul_eq_mul, mul_one]
    have h1sub : 0 < 1 - μ.real {0} := sub_pos.mpr h0
    have hterm : ∀ i : ℕ,
        ENNReal.ofReal (μ.real {i + 1} / (1 - μ.real {0})) =
          μ {i + 1} * (ENNReal.ofReal (1 - μ.real {0}))⁻¹ := fun i ↦ by
      rw [ENNReal.ofReal_div_of_pos h1sub, Measure.real,
        ENNReal.ofReal_toReal (measure_ne_top _ _), div_eq_mul_inv]
    simp_rw [hterm, ENNReal.tsum_mul_right]
    have hIci : ∑' i : ℕ, μ {i + 1} = μ (Set.Ici 1) := by
      have hunion : Set.Ici (1 : ℕ) = ⋃ i : ℕ, {i + 1} := by
        ext j; simp only [Set.mem_Ici, Set.mem_iUnion, Set.mem_singleton_iff]
        exact ⟨fun hj ↦ ⟨j - 1, by omega⟩, fun ⟨i, hi⟩ ↦ by omega⟩
      rw [hunion, measure_iUnion]
      · intro i j hij; simp [hij]
      · intro i; exact measurableSet_singleton _
    have hsum : μ (Set.Ici 1) + μ {0} = 1 := by
      have hunion : Set.Ici (1 : ℕ) ∪ {0} = Set.univ := by
        ext j; simp only [Set.mem_union, Set.mem_Ici, Set.mem_singleton_iff, Set.mem_univ, iff_true]
        omega
      have hdisj : Disjoint (Set.Ici (1 : ℕ)) {0} := by simp
      rw [← measure_union hdisj (measurableSet_singleton 0), hunion, measure_univ]
    have hμ0 : μ {0} = ENNReal.ofReal (μ.real {0}) :=
      (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
    have hIci_eq : μ (Set.Ici 1) = ENNReal.ofReal (1 - μ.real {0}) := by
      rw [ENNReal.ofReal_sub 1 measureReal_nonneg, ENNReal.ofReal_one, ← hμ0]
      exact ENNReal.eq_sub_of_add_eq (measure_ne_top _ _) hsum
    rw [hIci, hIci_eq,
      ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr h1sub).ne' ENNReal.ofReal_lt_top.ne]

private lemma finset_sum_measure_apply {α : Type*} [MeasurableSpace α] {ι : Type*}
    (s : Finset ι) (f : ι → Measure α) (A : Set α) :
    (∑ i ∈ s, f i) A = ∑ i ∈ s, f i A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, ih]

/-- The $d$-truncated step distribution $\xi_d(i) = \mu(i + 1) / \sum_{j=0}^{d-1} \mu(j + 1)$ for
$0 \le i < d$ and $0$ for $i \ge d$ on $\mathbb{N}$. -/
noncomputable def truncStepLaw (μ : Measure ℕ) (d : ℕ) : Measure ℕ :=
  ∑ i ∈ Finset.range d,
    ENNReal.ofReal (μ.real {i + 1} / ∑ j ∈ Finset.range d, μ.real {j + 1}) • Measure.dirac i

/-- Definitional unfolding of `Papers.arxiv_2607_14792.truncStepLaw`. -/
theorem truncStepLaw_def (μ : Measure ℕ) (d : ℕ) :
    truncStepLaw μ d =
      ∑ i ∈ Finset.range d,
        ENNReal.ofReal (μ.real {i + 1} / ∑ j ∈ Finset.range d, μ.real {j + 1}) • Measure.dirac i :=
  by rfl

/-- Singleton evaluation of `Papers.arxiv_2607_14792.truncStepLaw` $\mu\;d$. -/
@[simp, grind =]
theorem truncStepLaw_singleton (μ : Measure ℕ) (d i : ℕ) :
    truncStepLaw μ d {i} =
      if i < d then ENNReal.ofReal (μ.real {i + 1} / ∑ j ∈ Finset.range d, μ.real {j + 1})
      else 0 := by
  rw [truncStepLaw_def, finset_sum_measure_apply]
  simp only [smul_apply, smul_eq_mul]
  split_ifs with hi
  · rw [Finset.sum_eq_single i]
    · simp [Measure.dirac_apply_of_mem (Set.mem_singleton i)]
    · intro k _ hki
      simp [Measure.dirac_apply' _ (measurableSet_singleton i), Ne.symm hki]
    · intro hnot
      exact absurd (Finset.mem_range.mpr hi) hnot
  · refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hne : i ≠ k := fun h ↦ hi (h ▸ Finset.mem_range.mp hk)
    simp [Measure.dirac_apply' _ (measurableSet_singleton i), hne]

/-- Real singleton evaluation of `Papers.arxiv_2607_14792.truncStepLaw` $\mu\;d$. -/
@[simp, grind =]
theorem truncStepLaw_real_singleton (μ : Measure ℕ) (d i : ℕ) :
    (truncStepLaw μ d).real {i} =
      if i < d then μ.real {i + 1} / ∑ j ∈ Finset.range d, μ.real {j + 1} else 0 := by
  simp only [Measure.real, truncStepLaw_singleton]
  split_ifs with hi
  · have hnonneg : 0 ≤ μ.real {i + 1} / ∑ j ∈ Finset.range d, μ.real {j + 1} :=
      div_nonneg measureReal_nonneg (Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg)
    exact ENNReal.toReal_ofReal hnonneg
  · simp

private lemma sum_measureReal_succ_pos {μ : Measure ℕ} {d : ℕ} (hd : 2 ≤ d)
    (h1 : 0 < μ.real {1}) :
    0 < ∑ j ∈ Finset.range d, μ.real {j + 1} := by
  have hmem : 0 ∈ Finset.range d := Finset.mem_range.mpr (by omega)
  have hle : μ.real {1} ≤ ∑ j ∈ Finset.range d, μ.real {j + 1} :=
    Finset.single_le_sum (f := fun j ↦ μ.real {j + 1}) (fun _ _ ↦ measureReal_nonneg) hmem
  exact lt_of_lt_of_le h1 hle

/-- When $d \ge 2$, $\mu_{\mathbb{R}}(\{1\}) > 0$, and $\mu_{\mathbb{R}}(\{2\}) > 0$,
`Papers.arxiv_2607_14792.truncStepLaw` $\mu\;d$ is a probability measure on $\mathbb{N}$. -/
theorem isProbabilityMeasure_truncStepLaw (μ : Measure ℕ) {d : ℕ} (hd : 2 ≤ d)
    (h1 : 0 < μ.real {1}) (_h2 : 0 < μ.real {2}) :
    IsProbabilityMeasure (truncStepLaw μ d) where
  measure_univ := by
    rw [truncStepLaw_def, finset_sum_measure_apply]
    simp only [smul_apply, measure_univ, smul_eq_mul, mul_one]
    have hS : 0 < ∑ j ∈ Finset.range d, μ.real {j + 1} := sum_measureReal_succ_pos hd h1
    have hnonneg : ∀ i ∈ Finset.range d,
        0 ≤ μ.real {i + 1} / ∑ j ∈ Finset.range d, μ.real {j + 1} := fun _ _ ↦
      div_nonneg measureReal_nonneg hS.le
    rw [← ENNReal.ofReal_sum_of_nonneg hnonneg, ← Finset.sum_div, div_self hS.ne',
      ENNReal.ofReal_one]

/-- When $d \ge 2$, $\mu_{\mathbb{R}}(\{1\}) > 0$, and $\mu_{\mathbb{R}}(\{2\}) > 0$, the
$d$-truncated step law assigns strictly positive probability to $0$ and $1$. -/
theorem truncStepLaw_real_zero_and_one_pos (μ : Measure ℕ) {d : ℕ} (hd : 2 ≤ d)
    (h1 : 0 < μ.real {1}) (h2 : 0 < μ.real {2}) :
    0 < (truncStepLaw μ d).real {0} ∧ 0 < (truncStepLaw μ d).real {1} := by
  have hS : 0 < ∑ j ∈ Finset.range d, μ.real {j + 1} := sum_measureReal_succ_pos hd h1
  simp only [truncStepLaw_real_singleton, show 0 < d by omega, show 1 < d by omega, ↓reduceIte]
  exact ⟨div_pos h1 hS, div_pos h2 hS⟩

/-- Non-vacuity witness for `Papers.arxiv_2607_14792.SublinearLeafRegime` and
`Papers.arxiv_2607_14792.HasPosBinaryOffspring`: the ternary offspring law
$\frac{1}{4}\delta_0 + \frac{1}{2}\delta_1 + \frac{1}{4}\delta_2$ paired with
$k_n = \lfloor \sqrt{n} \rfloor$. -/
theorem sublinearLeafRegime_binaryOffspring_sqrt :
    SublinearLeafRegime (binaryOffspringMeasure (1 / 4) (1 / 2) (1 / 4)) Nat.sqrt ∧
      HasPosBinaryOffspring (binaryOffspringMeasure (1 / 4) (1 / 2) (1 / 4)) := by
  let μ := binaryOffspringMeasure (1 / 4 : ℝ) (1 / 2 : ℝ) (1 / 4 : ℝ)
  have hprob : IsProbabilityMeasure μ :=
    isProbabilityMeasure_binaryOffspringMeasure (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
  have h0 : μ.real {0} = 1 / 4 := by
    simp [μ, Measure.real, binaryOffspringMeasure_apply]
  have h1 : μ.real {1} = 1 / 2 := by
    simp [μ, Measure.real, binaryOffspringMeasure_apply]
  have h2 : μ.real {2} = 1 / 4 := by
    simp [μ, Measure.real, binaryOffspringMeasure_apply]
  have hsqrt_top : Tendsto Nat.sqrt atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b * b, fun n hn ↦ Nat.le_sqrt.mpr hn⟩
  have hsub : Tendsto (fun n : ℕ ↦ (Nat.sqrt n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
    have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have hsq : Tendsto (fun n : ℕ ↦ ((Nat.sqrt n : ℝ) / (n : ℝ)) ^ 2) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hinv
        (Eventually.of_forall fun _ ↦ sq_nonneg _) ?_
      filter_upwards [eventually_ge_atTop 1] with n hn1
      have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hle : ((Nat.sqrt n : ℝ)) ^ 2 ≤ (n : ℝ) := by
        rw [sq]
        exact_mod_cast Nat.sqrt_le n
      calc ((Nat.sqrt n : ℝ) / (n : ℝ)) ^ 2
          = ((Nat.sqrt n : ℝ)) ^ 2 / ((n : ℝ) * (n : ℝ)) := by ring
        _ ≤ (n : ℝ) / ((n : ℝ) * (n : ℝ)) :=
            div_le_div_of_nonneg_right hle (mul_nonneg hnpos.le hnpos.le)
        _ = ((n : ℝ))⁻¹ := by field_simp [hnpos.ne']
    have habs : Tendsto (fun n : ℕ ↦ |(Nat.sqrt n : ℝ) / (n : ℝ)|) atTop (𝓝 0) := by
      have hcomp := (Real.continuous_sqrt.tendsto 0).comp hsq
      simp only [Function.comp_def, Real.sqrt_sq_eq_abs, Real.sqrt_zero] at hcomp
      exact hcomp
    exact (tendsto_zero_iff_abs_tendsto_zero _).mpr habs
  exact ⟨⟨hprob, by linarith, by linarith, hsub, hsqrt_top⟩,
    by rw [hasPosBinaryOffspring_iff]; linarith⟩

end TransformedStepLaws

end Papers.arxiv_2607_14792
