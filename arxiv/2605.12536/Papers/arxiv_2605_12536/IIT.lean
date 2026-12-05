module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Kearney, "Information as
   Maximum-Caliber Deviation: A bridge between Integrated Information Theory and the Free Energy
   Principle", arXiv:2605.12536 (v1), https://arxiv.org/abs/2605.12536v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_12536.Basic

/-!
# Integrated Information Theory 3.0 Repertoires, Metrics, and Mechanisms

Formalization of Chapter 2 (`2-IIT/2_IIT.tex`, Sections 2.1–2.3 and Section 2.4.1 inter-mechanism
distances) of `arXiv:2605.12536v1`:

1. **Finite discrete-time product systems and metrics (Section 2.1)**:
   full product state spaces `FullSpace`, subsystem state spaces `SubsystemSpace`, product
   `MetricSpace` instances on `FullSpace Ω` and `SubsystemSpace Ω S`, distribution metrics
   `ProbDistMetric` instantiated by `l1ProbDistMetric`, projection and splicing operators
   `restrictSubsystem`, `spliceSubsystem`, canonical splitting equivalence `subsystemSplitEquiv`,
   and cardinality multiplicativity `card_subsystemSpace_eq_mul_sdiff`.
2. **Unconstrained/conditional repertoires and cause/effect functions (Section 2.2)**:
   unconstrained cause repertoire `unconstrainedCauseRepertoire` and MaxEnt optimality, transition
   marginals `subMatrixMarginal`, forward/backward conditional repertoires `condEffectDist` and
   `condCauseDist` (with explicit reachability guard `HasReachableCause`), unconstrained effect
   repertoires `unconstrainedEffectRepertoire` and `pureUnconstrainedEffectRepertoire`, and the
   three-rule cause and effect functions `causeFunction` ($\zeta$) and `effectFunction`
   ($\mathrm{eff}$) with normalization proofs.
3. **First-order and higher-order mechanisms (Section 2.3,
   `\label{2.6}`–`\label{2.10}`, Section 2.4.1)**:
   single-element repertoires (`elemCauseRepertoire`, `elemEffectRepertoire`), cause/effect/
   cause-effect information (`elemCauseInfo`, `elemEffectInfo`, `elemCauseEffectInfo`),
   first-order mechanisms `IsFirstOrderMechanism`, inter-mechanism cause/effect distances and
   non-trivial pair characterization `nontrivialSubPairs_nonempty_iff`, and higher-order
   mechanism integrated cause, effect, and total information (`mechIntegratedCauseInfo`,
   `mechIntegratedEffectInfo`, `mechIntegratedInfo`). See `IITSystems.lean` for Section 2.4
   core causes/effects, concepts, constellations, edge-cutting $\Phi$, and core complexes.

## Main declarations

- `Papers.arxiv_2605_12536.FullSpace`, `Papers.arxiv_2605_12536.SubsystemSpace`,
  `Papers.arxiv_2605_12536.ProbDistMetric`, `Papers.arxiv_2605_12536.l1ProbDistMetric`,
  `Papers.arxiv_2605_12536.restrictSubsystem`, `Papers.arxiv_2605_12536.spliceSubsystem`:
  finite product state spaces, product metrics, distribution metrics, and subsystem operators.
- `Papers.arxiv_2605_12536.unconstrainedCauseRepertoire`,
  `Papers.arxiv_2605_12536.condEffectDist`,
  `Papers.arxiv_2605_12536.unconstrainedEffectRepertoire`,
  `Papers.arxiv_2605_12536.pureUnconstrainedEffectRepertoire`,
  `Papers.arxiv_2605_12536.HasReachableCause`, `Papers.arxiv_2605_12536.condCauseDist`,
  `Papers.arxiv_2605_12536.causeFunction`, `Papers.arxiv_2605_12536.effectFunction`:
  IIT 3.0 cause and effect repertoires and partitioned cause/effect functions.
- `Papers.arxiv_2605_12536.elemCauseInfo`, `Papers.arxiv_2605_12536.elemEffectInfo`,
  `Papers.arxiv_2605_12536.elemCauseEffectInfo`,
  `Papers.arxiv_2605_12536.IsFirstOrderMechanism`,
  `Papers.arxiv_2605_12536.interCausePartDist`, `Papers.arxiv_2605_12536.interEffectPartDist`,
  `Papers.arxiv_2605_12536.interCauseInfo`, `Papers.arxiv_2605_12536.interEffectInfo`,
  `Papers.arxiv_2605_12536.mechIntegratedCauseInfo`,
  `Papers.arxiv_2605_12536.mechIntegratedEffectInfo`,
  `Papers.arxiv_2605_12536.mechIntegratedInfo`:
  first-order and higher-order mechanism cause, effect, and integrated information.

## Source correspondence

Corresponds to Chapter 2 (`2-IIT/2_IIT.tex`) of `arXiv:2605.12536v1`:
Sections 2.1–2.3 and 2.4.1.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped BigOperators
open Finset InformationTheory ProbabilityTheory

namespace Papers.arxiv_2605_12536

/-! ### Chapter 2: Integrated Information Theory 3.0 in Finite Discrete-Time Systems -/

section Chapter2Subsystems

variable {ι : Type*} (Ω : ι → Type*)

/-- The full product state space $\Omega_{\bm{X}} = \prod_{i \in \iota} \Omega_i$ of a system
$\bm{X} = (X_i)_{i \in \iota}$ (Definition 2.1). -/
def FullSpace : Type _ := ∀ i : ι, Ω i

/-- The product state space $\Omega_{\bm{S}} = \prod_{i \in \bm{S}} \Omega_i$ of a subsystem
$\bm{S} \subseteq \iota$ (Definition 2.2). -/
def SubsystemSpace (S : Finset ι) : Type _ := ∀ i : ↥S, Ω i.1

variable {Ω}

instance instFintypeFullSpace [Fintype ι] [DecidableEq ι] [∀ i, Fintype (Ω i)] :
    Fintype (FullSpace Ω) :=
  Pi.instFintype

instance instFintypeSubsystemSpace [DecidableEq ι] [∀ i, Fintype (Ω i)] (S : Finset ι) :
    Fintype (SubsystemSpace Ω S) :=
  Pi.instFintype

instance instNonemptyFullSpace [∀ i, Nonempty (Ω i)] :
    Nonempty (FullSpace Ω) :=
  Pi.instNonempty

instance instNonemptySubsystemSpace [∀ i, Nonempty (Ω i)] (S : Finset ι) :
    Nonempty (SubsystemSpace Ω S) :=
  Pi.instNonempty

instance instDecidableEqFullSpace [Fintype ι] [∀ i, DecidableEq (Ω i)] :
    DecidableEq (FullSpace Ω) :=
  Fintype.decidablePiFintype

instance instDecidableEqSubsystemSpace (S : Finset ι) [∀ i, DecidableEq (Ω i)] :
    DecidableEq (SubsystemSpace Ω S) :=
  Fintype.decidablePiFintype

/-- Product metric space $(\Omega_{\bm{X}}, d)$ induced by component metric spaces
$(\Omega_i, d_i)$ (Definition 2.1). -/
instance instMetricSpaceFullSpace [Fintype ι] [∀ i, MetricSpace (Ω i)] :
    MetricSpace (FullSpace Ω) :=
  inferInstanceAs (MetricSpace (∀ i : ι, Ω i))

/-- Product metric space $(\Omega_{\bm{S}}, d)$ on a subsystem $\bm{S} \subseteq \iota$ induced by
component metric spaces $(\Omega_i, d_i)$ (Definitions 2.1–2.2). -/
instance instMetricSpaceSubsystemSpace [∀ i, MetricSpace (Ω i)] (S : Finset ι) :
    MetricSpace (SubsystemSpace Ω S) :=
  inferInstanceAs (MetricSpace (∀ i : ↥S, Ω i.1))

/-- Metric $d$ on real-valued functions (used over `IsProbDist`) satisfying nonnegativity,
reflexivity, symmetry, the triangle inequality, and definiteness on probability distributions
(Definitions 2.7–2.12). -/
structure ProbDistMetric (α : Type*) [Fintype α] where
  /-- Distance function between two distributions on `α`. -/
  toFun : (α → ℝ) → (α → ℝ) → ℝ
  /-- Nonnegativity of `toFun`. -/
  nonneg : ∀ p q, 0 ≤ toFun p q
  /-- Reflexivity of `toFun`. -/
  self_eq_zero : ∀ p, toFun p p = 0
  /-- Symmetry of `toFun`. -/
  symm : ∀ p q, toFun p q = toFun q p
  /-- Triangle inequality for `toFun`. -/
  triangle : ∀ p q r, toFun p r ≤ toFun p q + toFun q r
  /-- Definiteness on probability distributions. -/
  eq_of_zero : ∀ {p q}, IsProbDist p → IsProbDist q → toFun p q = 0 → p = q

instance instCoeFunProbDistMetric {α : Type*} [Fintype α] :
    CoeFun (ProbDistMetric α) (fun _ ↦ (α → ℝ) → (α → ℝ) → ℝ) where
  coe d := d.toFun

/-- Canonical $L^1$ (discrete Earth Mover / total-variation) metric
$d_{L^1}(p, q) = \sum_{s \in \alpha} |p(s) - q(s)|$ on finite probability distributions. -/
def l1ProbDistMetric (α : Type*) [Fintype α] : ProbDistMetric α where
  toFun p q := ∑ s : α, |p s - q s|
  nonneg p q := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  self_eq_zero p := by simp
  symm p q := Finset.sum_congr rfl fun s _ ↦ abs_sub_comm (p s) (q s)
  triangle p q r :=
    (Finset.sum_le_sum fun s _ ↦ abs_sub_le (p s) (q s) (r s)).trans_eq Finset.sum_add_distrib
  eq_of_zero {p q} _ _ h0 := by
    have hall : ∀ s ∈ (Finset.univ : Finset α), |p s - q s| = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun s _ ↦ abs_nonneg _).mp h0
    ext s
    exact sub_eq_zero.mp (abs_eq_zero.mp (hall s (Finset.mem_univ s)))

@[simp, grind =]
lemma l1ProbDistMetric_apply (α : Type*) [Fintype α] (p q : α → ℝ) :
    l1ProbDistMetric α p q = ∑ s : α, |p s - q s| := rfl

@[ext]
lemma FullSpace.ext {x y : FullSpace Ω} (h : ∀ i, x i = y i) : x = y :=
  funext h

@[ext]
lemma SubsystemSpace.ext {S : Finset ι} {u v : SubsystemSpace Ω S}
    (h : ∀ i : ↥S, u i = v i) : u = v :=
  funext h

instance instUniqueSubsystemSpaceEmpty : Unique (SubsystemSpace Ω ∅) where
  default i := (Finset.notMem_empty i.1 i.2).elim
  uniq f := by ext i; exact (Finset.notMem_empty i.1 i.2).elim

/-- Projection (restriction) $\bm{x}|_{\bm{S}} \in \Omega_{\bm{S}}$ of a full system state
$\bm{x} \in \Omega_{\bm{X}}$ to a subsystem $\bm{S} \subseteq \iota$. -/
def restrictSubsystem (S : Finset ι) (x : FullSpace Ω) : SubsystemSpace Ω S :=
  fun i ↦ x i.1

/-- Unfolding lemma for `restrictSubsystem`. -/
lemma restrictSubsystem_def (S : Finset ι) (x : FullSpace Ω) :
    restrictSubsystem S x = fun (i : ↥S) ↦ x i.1 := rfl

@[simp, grind =]
lemma restrictSubsystem_apply (S : Finset ι) (x : FullSpace Ω) (i : ↥S) :
    restrictSubsystem S x i = x i.1 := rfl

/-- Splicing a subsystem configuration $u \in \Omega_{\bm{S}}$ with a background configuration
$v \in \Omega_{\bm{X}}$ (taking $u$ on $\bm{S}$ and $v$ on $\bm{S}_{\bot} = \bm{S}^c$). -/
def spliceSubsystem [DecidableEq ι] (S : Finset ι) (u : SubsystemSpace Ω S)
    (v : FullSpace Ω) : FullSpace Ω :=
  fun i ↦ if h : i ∈ S then u ⟨i, h⟩ else v i

/-- Unfolding lemma for `spliceSubsystem`. -/
lemma spliceSubsystem_def [DecidableEq ι] (S : Finset ι) (u : SubsystemSpace Ω S)
    (v : FullSpace Ω) :
    spliceSubsystem S u v = fun i ↦ if h : i ∈ S then u ⟨i, h⟩ else v i := rfl

@[simp, grind =]
lemma spliceSubsystem_apply_of_mem [DecidableEq ι] (S : Finset ι) (u : SubsystemSpace Ω S)
    (v : FullSpace Ω) {i : ι} (hi : i ∈ S) :
    spliceSubsystem S u v i = u ⟨i, hi⟩ := by
  simp [spliceSubsystem, hi]

@[simp, grind =]
lemma spliceSubsystem_apply_of_not_mem [DecidableEq ι] (S : Finset ι) (u : SubsystemSpace Ω S)
    (v : FullSpace Ω) {i : ι} (hi : i ∉ S) :
    spliceSubsystem S u v i = v i := by
  simp [spliceSubsystem, hi]

@[simp, grind =]
theorem restrictSubsystem_spliceSubsystem_self [DecidableEq ι] (S : Finset ι)
    (u : SubsystemSpace Ω S) (v : FullSpace Ω) :
    restrictSubsystem S (spliceSubsystem S u v) = u := by
  ext ⟨i, hi⟩
  simp [hi]

@[simp, grind =]
theorem restrictSubsystem_compl_spliceSubsystem [Fintype ι] [DecidableEq ι] (S : Finset ι)
    (u : SubsystemSpace Ω S) (v : FullSpace Ω) :
    restrictSubsystem Sᶜ (spliceSubsystem S u v) = restrictSubsystem Sᶜ v := by
  ext ⟨i, hi⟩
  have hnot : i ∉ S := Finset.mem_compl.mp hi
  simp [hnot]

@[simp, grind =]
theorem spliceSubsystem_restrictSubsystem [DecidableEq ι] (S : Finset ι) (x : FullSpace Ω) :
    spliceSubsystem S (restrictSubsystem S x) x = x := by
  ext i
  by_cases hi : i ∈ S <;> simp [hi]

/-- Splicing over the empty subsystem leaves the background state unchanged. -/
@[simp, grind =]
theorem spliceSubsystem_empty [DecidableEq ι] (u : SubsystemSpace Ω ∅) (v : FullSpace Ω) :
    spliceSubsystem ∅ u v = v := by
  ext i
  simp

/-- Canonical equivalence between `FullSpace Ω` and `SubsystemSpace Ω Finset.univ`. -/
def fullSpaceEquivUniv [Fintype ι] : FullSpace Ω ≃ SubsystemSpace Ω Finset.univ where
  toFun := restrictSubsystem Finset.univ
  invFun u i := u ⟨i, Finset.mem_univ i⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Canonical decomposition of a subsystem state space $\Omega_{\bm{V}}$ across a subset
$\bm{U} \subseteq \bm{V}$ and its relative complement
$\bm{U}_{\bot \mid \bm{V}} = \bm{V} \setminus \bm{U}$. -/
def subsystemSplitEquiv [DecidableEq ι] {V U : Finset ι} (hUV : U ⊆ V) :
    SubsystemSpace Ω V ≃ SubsystemSpace Ω U × SubsystemSpace Ω (V \ U) where
  toFun v :=
    (fun i ↦ v ⟨i.1, hUV i.2⟩,
     fun i ↦ v ⟨i.1, (Finset.mem_sdiff.mp i.2).1⟩)
  invFun p i :=
    if h : i.1 ∈ U then p.1 ⟨i.1, h⟩
    else p.2 ⟨i.1, Finset.mem_sdiff.mpr ⟨i.2, h⟩⟩
  left_inv v := by
    ext ⟨i, hi⟩
    change (if h : i ∈ U then v ⟨i, hUV h⟩ else v ⟨i, _⟩) = v ⟨i, hi⟩
    split_ifs <;> rfl
  right_inv := fun ⟨u, w⟩ ↦ by
    refine Prod.ext ?_ ?_
    · ext ⟨i, hi⟩
      dsimp
      simp [hi]
    · ext ⟨i, hi⟩
      have hnot : i ∉ U := (Finset.mem_sdiff.mp hi).2
      dsimp
      simp [hnot]

/-- Cardinality of a subsystem state space:
$|\Omega_{\bm{S}}| = \prod_{i \in \bm{S}} |\Omega_i|$. -/
theorem card_subsystemSpace [DecidableEq ι] [∀ i, Fintype (Ω i)] (S : Finset ι) :
    Fintype.card (SubsystemSpace Ω S) = ∏ i ∈ S, Fintype.card (Ω i) :=
  (Fintype.card_pi).trans (Finset.prod_coe_sort S fun i ↦ Fintype.card (Ω i))

/-- The empty subsystem state space $\Omega_{\emptyset}$ has cardinality $1$. -/
theorem card_subsystemSpace_empty [DecidableEq ι] [∀ i, Fintype (Ω i)] :
    Fintype.card (SubsystemSpace Ω ∅) = 1 :=
  Fintype.card_unique

/-- Multiplicative cardinality decomposition $|\Omega_{\bm{V}}| = |\Omega_{\bm{U}}| \cdot
|\Omega_{\bm{V} \setminus \bm{U}}|$ for $\bm{U} \subseteq \bm{V}$. -/
theorem card_subsystemSpace_eq_mul_sdiff [DecidableEq ι] [∀ i, Fintype (Ω i)]
    {V U : Finset ι} (hUV : U ⊆ V) :
    Fintype.card (SubsystemSpace Ω V) =
      Fintype.card (SubsystemSpace Ω U) * Fintype.card (SubsystemSpace Ω (V \ U)) := by
  rw [Fintype.card_congr (subsystemSplitEquiv hUV), Fintype.card_prod]

end Chapter2Subsystems

section Chapter2Repertoires

variable {ι : Type*} {Ω : ι → Type*}

/-- **Unconstrained Cause Repertoire** $\mathbb{P}^{\mathrm{uc}}(\bm{V}^{-1})$ (Definition 2.3):
the uniform probability distribution over $\Omega_{\bm{V}}$, assigning mass $|\Omega_{\bm{V}}|^{-1}$
to every state (and value $1$ on the unique state of $\Omega_{\emptyset}$ when
$\bm{V} = \emptyset$). -/
def unconstrainedCauseRepertoire (Ω : ι → Type*) [DecidableEq ι] [∀ i, Fintype (Ω i)]
    (V : Finset ι) : SubsystemSpace Ω V → ℝ :=
  fun _ ↦ (Fintype.card (SubsystemSpace Ω V) : ℝ)⁻¹

/-- Unfolding lemma for `unconstrainedCauseRepertoire`. -/
lemma unconstrainedCauseRepertoire_def (Ω : ι → Type*) [DecidableEq ι] [∀ i, Fintype (Ω i)]
    (V : Finset ι) :
    unconstrainedCauseRepertoire Ω V = fun _ ↦ (Fintype.card (SubsystemSpace Ω V) : ℝ)⁻¹ := rfl

@[simp, grind =]
lemma unconstrainedCauseRepertoire_apply [DecidableEq ι] [∀ i, Fintype (Ω i)] (V : Finset ι)
    (v : SubsystemSpace Ω V) :
    unconstrainedCauseRepertoire Ω V v = (Fintype.card (SubsystemSpace Ω V) : ℝ)⁻¹ := rfl

/-- On the empty subsystem $\emptyset$, the unconstrained cause repertoire evaluates to $1$
($\mathbb{P}^{\mathrm{uc}}(\emptyset) = 1$, Definition 2.3). -/
theorem unconstrainedCauseRepertoire_empty [DecidableEq ι] [∀ i, Fintype (Ω i)]
    (v : SubsystemSpace Ω ∅) :
    unconstrainedCauseRepertoire Ω ∅ v = 1 := by
  simp [unconstrainedCauseRepertoire_apply]

/-- The unconstrained cause repertoire is a valid probability distribution on $\Omega_{\bm{V}}$. -/
theorem isProbDist_unconstrainedCauseRepertoire [DecidableEq ι] [∀ i, Fintype (Ω i)]
    [∀ i, Nonempty (Ω i)] (V : Finset ι) :
    IsProbDist (unconstrainedCauseRepertoire Ω V) := by
  rw [isProbDist_iff]
  refine ⟨fun _ ↦ inv_nonneg.mpr (Nat.cast_nonneg _), ?_⟩
  simp only [unconstrainedCauseRepertoire_apply, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

/-- The Shannon entropy of the unconstrained cause repertoire is $\log |\Omega_{\bm{V}}|$. -/
theorem finiteShannonEntropy_unconstrainedCauseRepertoire [DecidableEq ι] [∀ i, Fintype (Ω i)]
    [∀ i, Nonempty (Ω i)] (V : Finset ι) :
    finiteShannonEntropy (unconstrainedCauseRepertoire Ω V) =
      Real.log (Fintype.card (SubsystemSpace Ω V)) :=
  (finiteShannonEntropy_eq_log_card_iff (isProbDist_unconstrainedCauseRepertoire V)).mpr
    fun _ ↦ rfl

/-- The unconstrained cause repertoire maximizes Shannon entropy over all probability distributions
on $\Omega_{\bm{V}}$. -/
theorem finiteShannonEntropy_le_unconstrainedCauseRepertoire [DecidableEq ι] [∀ i, Fintype (Ω i)]
    [∀ i, Nonempty (Ω i)] (V : Finset ι) {p : SubsystemSpace Ω V → ℝ} (hp : IsProbDist p) :
    finiteShannonEntropy p ≤ finiteShannonEntropy (unconstrainedCauseRepertoire Ω V) := by
  rw [finiteShannonEntropy_unconstrainedCauseRepertoire]
  exact finiteShannonEntropy_le_log_card hp

/-- Marginal probability $\mathbb{P}(\bm{U}^{t+1} = u \mid \bm{X}^t = x)$ of a target subsystem
$\bm{U}$ at the next time step under transition matrix $\bm{P}$. -/
def subMatrixMarginal [Fintype ι] [DecidableEq ι] [∀ i, Fintype (Ω i)] [∀ i, DecidableEq (Ω i)]
    (P : Matrix (FullSpace Ω) (FullSpace Ω) ℝ) (U : Finset ι)
    (x : FullSpace Ω) (u : SubsystemSpace Ω U) : ℝ :=
  ∑ x' : FullSpace Ω, if restrictSubsystem U x' = u then P x x' else 0

/-- Unfolding lemma for `subMatrixMarginal`. -/
lemma subMatrixMarginal_def [Fintype ι] [DecidableEq ι] [∀ i, Fintype (Ω i)]
    [∀ i, DecidableEq (Ω i)] (P : Matrix (FullSpace Ω) (FullSpace Ω) ℝ) (U : Finset ι)
    (x : FullSpace Ω) (u : SubsystemSpace Ω U) :
    subMatrixMarginal P U x u =
      ∑ x' : FullSpace Ω, if restrictSubsystem U x' = u then P x x' else 0 := rfl

/-- If $\bm{P}$ is row-stochastic, then `subMatrixMarginal P U x` is a probability distribution
on $\Omega_{\bm{U}}$ for every input state $x$. -/
theorem isProbDist_subMatrixMarginal [Fintype ι] [DecidableEq ι] [∀ i, Fintype (Ω i)]
    [∀ i, DecidableEq (Ω i)] {P : Matrix (FullSpace Ω) (FullSpace Ω) ℝ}
    (hP : IsStochasticMatrix P) (U : Finset ι) (x : FullSpace Ω) :
    IsProbDist (subMatrixMarginal P U x) := by
  rw [isProbDist_iff]
  refine ⟨fun u ↦ Finset.sum_nonneg fun x' _ ↦
    by split_ifs <;> [exact hP.nonneg x x'; exact le_rfl], ?_⟩
  simp_rw [subMatrixMarginal_def]
  rw [Finset.sum_comm]
  have hinner : ∀ x' : FullSpace Ω,
      (∑ u : SubsystemSpace Ω U, if restrictSubsystem U x' = u then P x x' else 0) = P x x' :=
    fun x' ↦ by simp
  simp_rw [hinner]
  exact hP.row_sum x

/-- On the empty target subsystem $\emptyset$, `subMatrixMarginal` of a row-stochastic matrix
evaluates to $1$. -/
theorem subMatrixMarginal_empty [Fintype ι] [DecidableEq ι] [∀ i, Fintype (Ω i)]
    [∀ i, DecidableEq (Ω i)] {P : Matrix (FullSpace Ω) (FullSpace Ω) ℝ}
    (hP : IsStochasticMatrix P) (x : FullSpace Ω) (u : SubsystemSpace Ω ∅) :
    subMatrixMarginal P ∅ x u = 1 := by
  have h1 : ∀ x' : FullSpace Ω, restrictSubsystem ∅ x' = u := fun x' ↦ Subsingleton.elim _ _
  simp [subMatrixMarginal_def, h1, hP.row_sum x]

/-- Forward conditional effect distribution
$\mathbb{P}(\bm{U}^1 = u \mid \bm{Z}^0 = \bm{x}^0|_{\bm{Z}},
\bm{Y}_{\bot}^0 = \bm{x}^0|_{\bm{Y}_{\bot}})$ with $\bm{Y} \setminus \bm{Z}$ uniformly
perturbed (Definitions 2.5–2.6). -/
def condEffectDist [Fintype ι] [DecidableEq ι] [∀ i, Fintype (Ω i)] [∀ i, DecidableEq (Ω i)]
    (P : Matrix (FullSpace Ω) (FullSpace Ω) ℝ) (Y Z U : Finset ι)
    (x0 : FullSpace Ω) (u : SubsystemSpace Ω U) : ℝ :=
  (Fintype.card (SubsystemSpace Ω (Y \ Z)) : ℝ)⁻¹ *
    ∑ w : SubsystemSpace Ω (Y \ Z),
      subMatrixMarginal P U (spliceSubsystem (Y \ Z) w x0) u

/-- Unfolding lemma for `condEffectDist`. -/
lemma condEffectDist_def [Fintype ι] [DecidableEq ι] [∀ i, Fintype (Ω i)] [∀ i, DecidableEq (Ω i)]
    (P : Matrix (FullSpace Ω) (FullSpace Ω) ℝ) (Y Z U : Finset ι)
    (x0 : FullSpace Ω) (u : SubsystemSpace Ω U) :
    condEffectDist P Y Z U x0 u =
      (Fintype.card (SubsystemSpace Ω (Y \ Z)) : ℝ)⁻¹ *
        ∑ w : SubsystemSpace Ω (Y \ Z),
          subMatrixMarginal P U (spliceSubsystem (Y \ Z) w x0) u := rfl

/-- When $\bm{Z} = \bm{Y}$, no nodes in $\bm{Y}$ are perturbed, so `condEffectDist P Y Y U x0`
reduces to `subMatrixMarginal P U x0`. -/
@[simp, grind =]
theorem condEffectDist_self [Fintype ι] [DecidableEq ι] [∀ i, Fintype (Ω i)]
    [∀ i, DecidableEq (Ω i)] (P : Matrix (FullSpace Ω) (FullSpace Ω) ℝ) (Y U : Finset ι)
    (x0 : FullSpace Ω) (u : SubsystemSpace Ω U) :
    condEffectDist P Y Y U x0 u = subMatrixMarginal P U x0 u := by
  rw [condEffectDist_def]
  have h1 : ∀ w : SubsystemSpace Ω (Y \ Y), spliceSubsystem (Y \ Y) w x0 = x0 := fun w ↦ by
    ext i; simp
  simp_rw [h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcard : (Fintype.card (SubsystemSpace Ω (Y \ Y)) : ℝ) ≠ 0 := by
    rw [Finset.sdiff_self, card_subsystemSpace_empty]
    norm_num
  exact inv_mul_cancel_left₀ hcard _

/-- For a row-stochastic matrix $\bm{P}$, `condEffectDist P Y Z U x0` is a valid probability
distribution on $\Omega_{\bm{U}}$. -/
theorem isProbDist_condEffectDist [Fintype ι] [DecidableEq ι] [∀ i, Fintype (Ω i)]
    [∀ i, Nonempty (Ω i)] [∀ i, DecidableEq (Ω i)] {P : Matrix (FullSpace Ω) (FullSpace Ω) ℝ}
    (hP : IsStochasticMatrix P) (Y Z U : Finset ι) (x0 : FullSpace Ω) :
    IsProbDist (condEffectDist P Y Z U x0) := by
  rw [isProbDist_iff]
  refine ⟨fun u ↦ mul_nonneg (by positivity) (Finset.sum_nonneg fun w _ ↦
    (isProbDist_subMatrixMarginal hP U (spliceSubsystem (Y \ Z) w x0)).nonneg u), ?_⟩
  simp_rw [condEffectDist_def, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [(isProbDist_subMatrixMarginal hP U _).sum_eq_one, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one]
  exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

/-- On the empty target subsystem $\emptyset$, `condEffectDist` of a row-stochastic matrix
evaluates to $1$. -/
theorem condEffectDist_empty_right [Fintype ι] [DecidableEq ι] [∀ i, Fintype (Ω i)]
    [∀ i, Nonempty (Ω i)] [∀ i, DecidableEq (Ω i)] {P : Matrix (FullSpace Ω) (FullSpace Ω) ℝ}
    (hP : IsStochasticMatrix P) (Y Z : Finset ι) (x0 : FullSpace Ω)
    (u : SubsystemSpace Ω ∅) :
    condEffectDist P Y Z ∅ x0 u = 1 := by
  have hprob := isProbDist_condEffectDist hP Y Z ∅ x0
  have hsum := hprob.sum_eq_one
  rwa [Fintype.sum_unique] at hsum

/-- **Unconstrained Effect Repertoire**
$\mathbb{P}^{\mathrm{uc}}(\bm{V}^1 \mid \bm{Y}_{\bot}^0 = \bm{y}_{\bot}^0)$ of $\bm{V}$ with respect
to $\bm{Y}$ (Definition 2.5): the distribution of $\bm{V}^1$ when $\bm{Y}^0$ is uniformly
distributed and $\bm{Y}_{\bot}^0 = \bm{x}^0|_{\bm{Y}_{\bot}}$. -/
def unconstrainedEffectRepertoire [Fintype ι] [DecidableEq ι] [∀ i, Fintype (Ω i)]
    [∀ i, DecidableEq (Ω i)] (P : Matrix (FullSpace Ω) (FullSpace Ω) ℝ) (Y V : Finset ι)
    (x0 : FullSpace Ω) : SubsystemSpace Ω V → ℝ :=
  condEffectDist P Y ∅ V x0

/-- Unfolding lemma for `unconstrainedEffectRepertoire`. -/
lemma unconstrainedEffectRepertoire_def [Fintype ι] [DecidableEq ι] [∀ i, Fintype (Ω i)]
    [∀ i, DecidableEq (Ω i)] (P : Matrix (FullSpace Ω) (FullSpace Ω) ℝ) (Y V : Finset ι)
    (x0 : FullSpace Ω) :
    unconstrainedEffectRepertoire P Y V x0 = condEffectDist P Y ∅ V x0 := rfl

/-- The unconstrained effect repertoire is a valid probability distribution on $\Omega_{\bm{V}}$. -/
theorem isProbDist_unconstrainedEffectRepertoire [Fintype ι] [DecidableEq ι]
    [∀ i, Fintype (Ω i)] [∀ i, Nonempty (Ω i)] [∀ i, DecidableEq (Ω i)]
    {P : Matrix (FullSpace Ω) (FullSpace Ω) ℝ} (hP : IsStochasticMatrix P) (Y V : Finset ι)
    (x0 : FullSpace Ω) :
    IsProbDist (unconstrainedEffectRepertoire P Y V x0) :=
  isProbDist_condEffectDist hP Y ∅ V x0

/-- **Pure Unconstrained Effect Repertoire** $\mathbb{P}^{\mathrm{uc}}(\bm{V}^1)$ (Definition 2.5):
the probability distribution of $\bm{V}^1$ conditioned on the full present state $\bm{X}^0$ being
uniformly distributed over $\Omega_{\bm{X}}$. -/
def pureUnconstrainedEffectRepertoire [Fintype ι] [DecidableEq ι] [∀ i, Fintype (Ω i)]
    [∀ i, DecidableEq (Ω i)] (P : Matrix (FullSpace Ω) (FullSpace Ω) ℝ) (V : Finset ι)
    (v : SubsystemSpace Ω V) : ℝ :=
  (Fintype.card (FullSpace Ω) : ℝ)⁻¹ * ∑ x : FullSpace Ω, subMatrixMarginal P V x v

/-- Unfolding lemma for `pureUnconstrainedEffectRepertoire`. -/
lemma pureUnconstrainedEffectRepertoire_def [Fintype ι] [DecidableEq ι] [∀ i, Fintype (Ω i)]
    [∀ i, DecidableEq (Ω i)] (P : Matrix (FullSpace Ω) (FullSpace Ω) ℝ) (V : Finset ι) :
    pureUnconstrainedEffectRepertoire P V =
      fun v ↦ (Fintype.card (FullSpace Ω) : ℝ)⁻¹ *
        ∑ x : FullSpace Ω, subMatrixMarginal P V x v := rfl

/-- When $\bm{Y} = \bm{X}$ (`Finset.univ`), `unconstrainedEffectRepertoire P Finset.univ V x0`
is independent of `x0` and coincides with `pureUnconstrainedEffectRepertoire P V`. -/
theorem unconstrainedEffectRepertoire_univ_eq_pure [Fintype ι] [DecidableEq ι]
    [∀ i, Fintype (Ω i)] [∀ i, DecidableEq (Ω i)]
    (P : Matrix (FullSpace Ω) (FullSpace Ω) ℝ) (V : Finset ι) (x0 : FullSpace Ω) :
    unconstrainedEffectRepertoire P Finset.univ V x0 =
      pureUnconstrainedEffectRepertoire P V := by
  ext v
  rw [unconstrainedEffectRepertoire_def, condEffectDist_def, Finset.sdiff_empty,
    pureUnconstrainedEffectRepertoire_def]
  have hcard : Fintype.card (SubsystemSpace Ω (Finset.univ : Finset ι)) =
      Fintype.card (FullSpace Ω) :=
    Fintype.card_congr fullSpaceEquivUniv.symm
  rw [hcard]
  congr 1
  have hsplice : ∀ w : SubsystemSpace Ω (Finset.univ : Finset ι),
      spliceSubsystem (Finset.univ : Finset ι) w x0 = fullSpaceEquivUniv.symm w := fun w ↦ by
    ext i
    rw [spliceSubsystem_apply_of_mem _ _ _ (Finset.mem_univ i)]
    rfl
  simp_rw [hsplice]
  exact Equiv.sum_comp fullSpaceEquivUniv.symm (fun x ↦ subMatrixMarginal P V x v)

/-- The pure unconstrained effect repertoire is a valid probability distribution on
$\Omega_{\bm{V}}$. -/
theorem isProbDist_pureUnconstrainedEffectRepertoire [Fintype ι] [DecidableEq ι]
    [∀ i, Fintype (Ω i)] [∀ i, Nonempty (Ω i)] [∀ i, DecidableEq (Ω i)]
    {P : Matrix (FullSpace Ω) (FullSpace Ω) ℝ} (hP : IsStochasticMatrix P) (V : Finset ι) :
    IsProbDist (pureUnconstrainedEffectRepertoire P V) := by
  have x0 : FullSpace Ω := fun i ↦ Classical.arbitrary (Ω i)
  rw [← unconstrainedEffectRepertoire_univ_eq_pure P V x0]
  exact isProbDist_unconstrainedEffectRepertoire hP Finset.univ V x0

/-- Unnormalized backward cause likelihood of $\bm{U}^{-1} = u$ and $\bm{Z}^0 = \bm{x}^0|_{\bm{Z}}$
given background $\bm{V}_{\bot}^{-1} = \bm{x}^{-1}|_{\bm{V}_{\bot}}$ under uniform prior on
$\bm{V}^{-1}$. -/
def causeUnnormLikelihood [Fintype ι] [DecidableEq ι] [∀ i, Fintype (Ω i)] [∀ i, DecidableEq (Ω i)]
    (P : Matrix (FullSpace Ω) (FullSpace Ω) ℝ) (V U Z : Finset ι)
    (xPrev x0 : FullSpace Ω) (u : SubsystemSpace Ω U) : ℝ :=
  ∑ w : SubsystemSpace Ω (V \ U),
    subMatrixMarginal P Z
      (spliceSubsystem U u (spliceSubsystem (V \ U) w xPrev))
      (restrictSubsystem Z x0)

/-- Unfolding lemma for `causeUnnormLikelihood`. -/
lemma causeUnnormLikelihood_def [Fintype ι] [DecidableEq ι] [∀ i, Fintype (Ω i)]
    [∀ i, DecidableEq (Ω i)] (P : Matrix (FullSpace Ω) (FullSpace Ω) ℝ) (V U Z : Finset ι)
    (xPrev x0 : FullSpace Ω) (u : SubsystemSpace Ω U) :
    causeUnnormLikelihood P V U Z xPrev x0 u =
      ∑ w : SubsystemSpace Ω (V \ U),
        subMatrixMarginal P Z
          (spliceSubsystem U u (spliceSubsystem (V \ U) w xPrev))
          (restrictSubsystem Z x0) := rfl

/-- Backward Bayesian cause distribution
$\mathbb{P}(\bm{U}^{-1} = u \mid \bm{Z}^0 = \bm{x}^0|_{\bm{Z}},
\bm{V}_{\bot}^{-1} = \bm{x}^{-1}|_{\bm{V}_{\bot}})$ under uniform prior on $\bm{V}^{-1}$
(totalized to `0` on unreachable rows when the denominator vanishes; normalized under
`HasReachableCause`). -/
def condCauseDist [Fintype ι] [DecidableEq ι] [∀ i, Fintype (Ω i)] [∀ i, DecidableEq (Ω i)]
    (P : Matrix (FullSpace Ω) (FullSpace Ω) ℝ) (V U Z : Finset ι)
    (xPrev x0 : FullSpace Ω) (u : SubsystemSpace Ω U) : ℝ :=
  causeUnnormLikelihood P V U Z xPrev x0 u /
    ∑ u' : SubsystemSpace Ω U, causeUnnormLikelihood P V U Z xPrev x0 u'

/-- Unfolding lemma for `condCauseDist`. -/
lemma condCauseDist_def [Fintype ι] [DecidableEq ι] [∀ i, Fintype (Ω i)] [∀ i, DecidableEq (Ω i)]
    (P : Matrix (FullSpace Ω) (FullSpace Ω) ℝ) (V U Z : Finset ι)
    (xPrev x0 : FullSpace Ω) (u : SubsystemSpace Ω U) :
    condCauseDist P V U Z xPrev x0 u =
      causeUnnormLikelihood P V U Z xPrev x0 u /
        ∑ u' : SubsystemSpace Ω U, causeUnnormLikelihood P V U Z xPrev x0 u' := rfl

/-- Reachability guard for Bayesian cause repertoires: the observed present configuration
$\bm{Z}^0 = \bm{x}^0|_{\bm{Z}}$ has strictly positive total backward likelihood under uniform past
perturbations on $\bm{V}^{-1}$ (preventing division by zero in `condCauseDist`). -/
def HasReachableCause [Fintype ι] [DecidableEq ι] [∀ i, Fintype (Ω i)] [∀ i, DecidableEq (Ω i)]
    (P : Matrix (FullSpace Ω) (FullSpace Ω) ℝ) (V U Z : Finset ι)
    (xPrev x0 : FullSpace Ω) : Prop :=
  0 < ∑ u' : SubsystemSpace Ω U, causeUnnormLikelihood P V U Z xPrev x0 u'

/-- Definitional unfolding of `HasReachableCause`. -/
theorem hasReachableCause_iff [Fintype ι] [DecidableEq ι] [∀ i, Fintype (Ω i)]
    [∀ i, DecidableEq (Ω i)] (P : Matrix (FullSpace Ω) (FullSpace Ω) ℝ) (V U Z : Finset ι)
    (xPrev x0 : FullSpace Ω) :
    HasReachableCause P V U Z xPrev x0 ↔
      0 < ∑ u' : SubsystemSpace Ω U, causeUnnormLikelihood P V U Z xPrev x0 u' := Iff.rfl

/-- Under `HasReachableCause`, `condCauseDist` satisfies the exact Bayesian likelihood ratio with
strictly positive denominator. -/
theorem condCauseDist_eq_div_of_hasReachableCause [Fintype ι] [DecidableEq ι]
    [∀ i, Fintype (Ω i)] [∀ i, DecidableEq (Ω i)]
    {P : Matrix (FullSpace Ω) (FullSpace Ω) ℝ} {V U Z : Finset ι} {xPrev x0 : FullSpace Ω}
    (_hreach : HasReachableCause P V U Z xPrev x0) (u : SubsystemSpace Ω U) :
    condCauseDist P V U Z xPrev x0 u =
      causeUnnormLikelihood P V U Z xPrev x0 u /
        ∑ u' : SubsystemSpace Ω U, causeUnnormLikelihood P V U Z xPrev x0 u' := rfl

/-- Whenever $\bm{P}$ is nonnegative and the realized transition $\bm{x}^{-1} \to \bm{x}^0$ has
$\bm{P}(\bm{x}^{-1}, \bm{x}^0) > 0$, `HasReachableCause` holds for all $\bm{V}, \bm{U}, \bm{Z}$. -/
theorem hasReachableCause_of_pos [Fintype ι] [DecidableEq ι] [∀ i, Fintype (Ω i)]
    [∀ i, DecidableEq (Ω i)] {P : Matrix (FullSpace Ω) (FullSpace Ω) ℝ}
    (hP_nn : ∀ x y, 0 ≤ P x y) (V U Z : Finset ι)
    {xPrev x0 : FullSpace Ω} (hpos : 0 < P xPrev x0) :
    HasReachableCause P V U Z xPrev x0 := by
  let u₀ : SubsystemSpace Ω U := restrictSubsystem U xPrev
  let w₀ : SubsystemSpace Ω (V \ U) := restrictSubsystem (V \ U) xPrev
  have hsp : spliceSubsystem U u₀ (spliceSubsystem (V \ U) w₀ xPrev) = xPrev := by
    ext i
    by_cases hiU : i ∈ U
    · simp [u₀, hiU]
    · by_cases hiVU : i ∈ V \ U
      · simp [w₀, hiU]
      · simp [hiU, hiVU]
  have hmarg_nn : ∀ x : FullSpace Ω, 0 ≤ subMatrixMarginal P Z x (restrictSubsystem Z x0) :=
    fun x ↦ by
      rw [subMatrixMarginal_def]
      exact Finset.sum_nonneg fun x' _ ↦ by split_ifs <;> [exact hP_nn x x'; exact le_rfl]
  have hterm_pos : 0 < subMatrixMarginal P Z
      (spliceSubsystem U u₀ (spliceSubsystem (V \ U) w₀ xPrev)) (restrictSubsystem Z x0) := by
    rw [hsp, subMatrixMarginal_def]
    have hle : P xPrev x0 ≤ ∑ x' : FullSpace Ω,
        if restrictSubsystem Z x' = restrictSubsystem Z x0 then P xPrev x' else 0 := by
      simpa using Finset.single_le_sum (f := fun x' ↦
          if restrictSubsystem Z x' = restrictSubsystem Z x0 then P xPrev x' else 0)
        (fun x' _ ↦ by split_ifs <;> [exact hP_nn xPrev x'; exact le_rfl])
        (Finset.mem_univ x0)
    exact lt_of_lt_of_le hpos hle
  have hlik_nn : ∀ u : SubsystemSpace Ω U, 0 ≤ causeUnnormLikelihood P V U Z xPrev x0 u :=
    fun u ↦ Finset.sum_nonneg fun w _ ↦ hmarg_nn _
  have hlik_pos : 0 < causeUnnormLikelihood P V U Z xPrev x0 u₀ := by
    rw [causeUnnormLikelihood_def]
    exact lt_of_lt_of_le hterm_pos (Finset.single_le_sum
      (f := fun w ↦ subMatrixMarginal P Z
        (spliceSubsystem U u₀ (spliceSubsystem (V \ U) w xPrev)) (restrictSubsystem Z x0))
      (fun w _ ↦ hmarg_nn _) (Finset.mem_univ w₀))
  exact lt_of_lt_of_le hlik_pos (Finset.single_le_sum
    (f := fun u ↦ causeUnnormLikelihood P V U Z xPrev x0 u)
    (fun u _ ↦ hlik_nn u) (Finset.mem_univ u₀))

/-- When $\bm{P}$ is row-stochastic and `HasReachableCause P V U Z xPrev x0` holds,
`condCauseDist P V U Z xPrev x0` is a valid probability distribution on $\Omega_{\bm{U}}$. -/
theorem isProbDist_condCauseDist [Fintype ι] [DecidableEq ι] [∀ i, Fintype (Ω i)]
    [∀ i, DecidableEq (Ω i)] {P : Matrix (FullSpace Ω) (FullSpace Ω) ℝ}
    (hP : IsStochasticMatrix P) (V U Z : Finset ι) (xPrev x0 : FullSpace Ω)
    (hreach : HasReachableCause P V U Z xPrev x0) :
    IsProbDist (condCauseDist P V U Z xPrev x0) := by
  have hnum_nn : ∀ u, 0 ≤ causeUnnormLikelihood P V U Z xPrev x0 u := fun u ↦
    Finset.sum_nonneg fun w _ ↦ (isProbDist_subMatrixMarginal hP Z _).nonneg _
  have hden_pos : 0 < ∑ u' : SubsystemSpace Ω U, causeUnnormLikelihood P V U Z xPrev x0 u' :=
    hreach
  rw [isProbDist_iff]
  refine ⟨fun u ↦ div_nonneg (hnum_nn u) hden_pos.le, ?_⟩
  simp_rw [condCauseDist_def, ← Finset.sum_div]
  exact div_self hden_pos.ne'

/-- When $\bm{V} = \bm{X}$ (`Finset.univ`) and $\bm{U} = \bm{X}$ (`Finset.univ`),
`condCauseDist P Finset.univ Finset.univ Z xPrev x0` is independent of the past state `xPrev`. -/
theorem condCauseDist_univ_indep_xPrev [Fintype ι] [DecidableEq ι] [∀ i, Fintype (Ω i)]
    [∀ i, DecidableEq (Ω i)] (P : Matrix (FullSpace Ω) (FullSpace Ω) ℝ) (Z : Finset ι)
    (xPrev₁ xPrev₂ x0 : FullSpace Ω) :
    condCauseDist P Finset.univ Finset.univ Z xPrev₁ x0 =
      condCauseDist P Finset.univ Finset.univ Z xPrev₂ x0 := by
  have hlik : ∀ u, causeUnnormLikelihood P Finset.univ Finset.univ Z xPrev₁ x0 u =
      causeUnnormLikelihood P Finset.univ Finset.univ Z xPrev₂ x0 u := fun u ↦ by
    dsimp [causeUnnormLikelihood]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    have hsp : spliceSubsystem (Finset.univ : Finset ι) u
        (spliceSubsystem (Finset.univ \ Finset.univ) w xPrev₁) =
        spliceSubsystem (Finset.univ : Finset ι) u
        (spliceSubsystem (Finset.univ \ Finset.univ) w xPrev₂) := by
      ext i; simp
    rw [hsp]
  ext u
  simp only [condCauseDist_def, hlik]

/-- **Cause Function** $\zeta_{\bm{V}, \bm{Y}}(\bm{U}, \bm{Z} \mid \bm{x}^{-1}, \bm{x}^0)$
(Definition 2.4): assigns to each pair of subsystems $(\bm{U}, \bm{Z})$ a probability distribution
on $\Omega_{\bm{V}}$ governed by rules (1), (2), and (3). -/
def causeFunction [Fintype ι] [DecidableEq ι] [∀ i, Fintype (Ω i)] [∀ i, DecidableEq (Ω i)]
    (P : Matrix (FullSpace Ω) (FullSpace Ω) ℝ) (V Y U Z : Finset ι)
    (xPrev x0 : FullSpace Ω) (v : SubsystemSpace Ω V) : ℝ :=
  if U = V then
    condCauseDist P V V Z xPrev x0 v
  else if Z = Y then
    condCauseDist P V U Y xPrev x0 (restrictSubsystem U (spliceSubsystem V v xPrev)) *
      unconstrainedCauseRepertoire Ω (V \ U)
        (restrictSubsystem (V \ U) (spliceSubsystem V v xPrev))
  else
    condCauseDist P V U Z xPrev x0 (restrictSubsystem U (spliceSubsystem V v xPrev)) *
      condCauseDist P V (V \ U) (Y \ Z) xPrev x0
        (restrictSubsystem (V \ U) (spliceSubsystem V v xPrev))

/-- Unfolding lemma for `causeFunction`. -/
lemma causeFunction_def [Fintype ι] [DecidableEq ι] [∀ i, Fintype (Ω i)] [∀ i, DecidableEq (Ω i)]
    (P : Matrix (FullSpace Ω) (FullSpace Ω) ℝ) (V Y U Z : Finset ι)
    (xPrev x0 : FullSpace Ω) (v : SubsystemSpace Ω V) :
    causeFunction P V Y U Z xPrev x0 v =
      if U = V then
        condCauseDist P V V Z xPrev x0 v
      else if Z = Y then
        condCauseDist P V U Y xPrev x0 (restrictSubsystem U (spliceSubsystem V v xPrev)) *
          unconstrainedCauseRepertoire Ω (V \ U)
            (restrictSubsystem (V \ U) (spliceSubsystem V v xPrev))
      else
        condCauseDist P V U Z xPrev x0 (restrictSubsystem U (spliceSubsystem V v xPrev)) *
          condCauseDist P V (V \ U) (Y \ Z) xPrev x0
            (restrictSubsystem (V \ U) (spliceSubsystem V v xPrev)) := rfl

/-- **Cause Function Rule (1)** (Definition 2.4(1)):
$\zeta_{\bm{V}, \bm{Y}}(\bm{V}, \bm{Z} \mid \bm{x}^{-1}, \bm{x}^0) =
\zeta_{\bm{V}, \bm{Z}}(\bm{V}, \bm{Z} \mid \bm{x}^{-1}, \bm{x}^0) =
\mathbb{P}(\bm{V}^{-1} \mid \bm{Z}^0 = \bm{z}^0, \bm{V}_{\bot}^{-1} = \bm{v}_{\bot}^{-1})$. -/
@[simp, grind =]
theorem causeFunction_left_self [Fintype ι] [DecidableEq ι] [∀ i, Fintype (Ω i)]
    [∀ i, DecidableEq (Ω i)] (P : Matrix (FullSpace Ω) (FullSpace Ω) ℝ) (V Y Z : Finset ι)
    (xPrev x0 : FullSpace Ω) :
    causeFunction P V Y V Z xPrev x0 = condCauseDist P V V Z xPrev x0 := by
  ext v; simp [causeFunction_def]

theorem causeFunction_rule_one [Fintype ι] [DecidableEq ι] [∀ i, Fintype (Ω i)]
    [∀ i, DecidableEq (Ω i)] (P : Matrix (FullSpace Ω) (FullSpace Ω) ℝ) (V Y Z : Finset ι)
    (xPrev x0 : FullSpace Ω) :
    causeFunction P V Y V Z xPrev x0 = causeFunction P V Z V Z xPrev x0 := by
  simp

/-- **Cause Function Rule (2)** (Definition 2.4(2)):
$\zeta_{\bm{V}, \bm{Y}}(\bm{U}, \bm{Y} \mid \bm{x}^{-1}, \bm{x}^0) =
\mathbb{P}(\bm{U}^{-1} \mid \bm{Y}^0 = \bm{y}^0, \bm{V}_{\bot}^{-1} = \bm{v}_{\bot}^{-1}) \cdot
\mathbb{P}^{\mathrm{uc}}(\bm{U}_{\bot \mid \bm{V}}^{-1})$. -/
theorem causeFunction_right_self [Fintype ι] [DecidableEq ι] [∀ i, Fintype (Ω i)]
    [∀ i, DecidableEq (Ω i)] (P : Matrix (FullSpace Ω) (FullSpace Ω) ℝ) (V Y U : Finset ι)
    (xPrev x0 : FullSpace Ω) (v : SubsystemSpace Ω V) :
    causeFunction P V Y U Y xPrev x0 v =
      condCauseDist P V U Y xPrev x0 (restrictSubsystem U (spliceSubsystem V v xPrev)) *
        unconstrainedCauseRepertoire Ω (V \ U)
          (restrictSubsystem (V \ U) (spliceSubsystem V v xPrev)) := by
  by_cases hU : U = V
  · subst hU
    simp [causeFunction_def]
  · simp [causeFunction_def, hU]

/-- **Cause Function Rule (3)** (Definition 2.4(3)): when $\bm{U} \ne \bm{V}$ and
$\bm{Z} \ne \bm{Y}$, $\zeta_{\bm{V}, \bm{Y}}(\bm{U}, \bm{Z} \mid \bm{x}^{-1}, \bm{x}^0)$ factors
into the product of conditional cause distributions of $\bm{U}^{-1} \mid \bm{Z}^0$ and
$\bm{U}_{\bot \mid \bm{V}}^{-1} \mid \bm{Z}_{\bot \mid \bm{Y}}^0$. -/
theorem causeFunction_of_ne [Fintype ι] [DecidableEq ι] [∀ i, Fintype (Ω i)]
    [∀ i, DecidableEq (Ω i)] (P : Matrix (FullSpace Ω) (FullSpace Ω) ℝ) (V Y U Z : Finset ι)
    (hU : U ≠ V) (hZ : Z ≠ Y) (xPrev x0 : FullSpace Ω) (v : SubsystemSpace Ω V) :
    causeFunction P V Y U Z xPrev x0 v =
      condCauseDist P V U Z xPrev x0 (restrictSubsystem U (spliceSubsystem V v xPrev)) *
        condCauseDist P V (V \ U) (Y \ Z) xPrev x0
          (restrictSubsystem (V \ U) (spliceSubsystem V v xPrev)) := by
  simp [causeFunction_def, hU, hZ]

/-- Helper lemma: product of probability distributions on $\Omega_{\bm{U}}$ and
$\Omega_{\bm{V} \setminus \bm{U}}$ for $\bm{U} \subseteq \bm{V}$ forms a probability distribution
on $\Omega_{\bm{V}}$. -/
private theorem isProbDist_prod_subsystem [DecidableEq ι] [∀ i, Fintype (Ω i)]
    {V U : Finset ι} (hUV : U ⊆ V) {p1 : SubsystemSpace Ω U → ℝ}
    {p2 : SubsystemSpace Ω (V \ U) → ℝ} (hp1 : IsProbDist p1) (hp2 : IsProbDist p2)
    (x : FullSpace Ω) :
    IsProbDist (fun v : SubsystemSpace Ω V ↦
      p1 (restrictSubsystem U (spliceSubsystem V v x)) *
        p2 (restrictSubsystem (V \ U) (spliceSubsystem V v x))) := by
  rw [isProbDist_iff]
  refine ⟨fun v ↦ mul_nonneg (hp1.nonneg _) (hp2.nonneg _), ?_⟩
  have hbij : ∀ v : SubsystemSpace Ω V,
      p1 (restrictSubsystem U (spliceSubsystem V v x)) *
        p2 (restrictSubsystem (V \ U) (spliceSubsystem V v x)) =
      (fun q : SubsystemSpace Ω U × SubsystemSpace Ω (V \ U) ↦ p1 q.1 * p2 q.2)
        (subsystemSplitEquiv hUV v) := fun v ↦ by
    dsimp
    congr 1
    · congr 1
      ext ⟨i, hi⟩
      rw [restrictSubsystem_apply, spliceSubsystem_apply_of_mem V v x (hUV hi)]
      rfl
    · congr 1
      ext ⟨i, hi⟩
      have hiV := (Finset.mem_sdiff.mp hi).1
      rw [restrictSubsystem_apply, spliceSubsystem_apply_of_mem V v x hiV]
      rfl
  simp_rw [hbij]
  rw [Equiv.sum_comp (subsystemSplitEquiv hUV)
    (fun q : SubsystemSpace Ω U × SubsystemSpace Ω (V \ U) ↦ p1 q.1 * p2 q.2),
    Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum, hp2.sum_eq_one, mul_one, hp1.sum_eq_one]

/-- Whenever $\bm{P}$ is row-stochastic, $\bm{U} \subseteq \bm{V}$, and the cause repertoires in the
active rule are reachable (`HasReachableCause`), `causeFunction P V Y U Z xPrev x0` is a valid
probability distribution on $\Omega_{\bm{V}}$. -/
theorem isProbDist_causeFunction [Fintype ι] [DecidableEq ι] [∀ i, Fintype (Ω i)]
    [∀ i, Nonempty (Ω i)] [∀ i, DecidableEq (Ω i)] {P : Matrix (FullSpace Ω) (FullSpace Ω) ℝ}
    (hP : IsStochasticMatrix P) {V Y U Z : Finset ι} (hUV : U ⊆ V)
    (xPrev x0 : FullSpace Ω)
    (hreach1 : HasReachableCause P V U Z xPrev x0)
    (hreach2 : U ≠ V → Z ≠ Y → HasReachableCause P V (V \ U) (Y \ Z) xPrev x0) :
    IsProbDist (causeFunction P V Y U Z xPrev x0) := by
  by_cases h1 : U = V
  · subst h1
    rw [causeFunction_left_self]
    exact isProbDist_condCauseDist hP U U Z xPrev x0 hreach1
  · by_cases h2 : Z = Y
    · subst h2
      have hfn : causeFunction P V Z U Z xPrev x0 = fun v ↦
          condCauseDist P V U Z xPrev x0 (restrictSubsystem U (spliceSubsystem V v xPrev)) *
            unconstrainedCauseRepertoire Ω (V \ U)
              (restrictSubsystem (V \ U) (spliceSubsystem V v xPrev)) := by
        ext v; exact causeFunction_right_self P V Z U xPrev x0 v
      rw [hfn]
      exact isProbDist_prod_subsystem hUV (isProbDist_condCauseDist hP V U Z xPrev x0 hreach1)
        (isProbDist_unconstrainedCauseRepertoire (V \ U)) xPrev
    · have hfn : causeFunction P V Y U Z xPrev x0 = fun v ↦
          condCauseDist P V U Z xPrev x0 (restrictSubsystem U (spliceSubsystem V v xPrev)) *
            condCauseDist P V (V \ U) (Y \ Z) xPrev x0
              (restrictSubsystem (V \ U) (spliceSubsystem V v xPrev)) := by
        ext v; exact causeFunction_of_ne P V Y U Z h1 h2 xPrev x0 v
      rw [hfn]
      exact isProbDist_prod_subsystem hUV (isProbDist_condCauseDist hP V U Z xPrev x0 hreach1)
        (isProbDist_condCauseDist hP V (V \ U) (Y \ Z) xPrev x0 (hreach2 h1 h2)) xPrev

/-- **Effect Function** $\mathrm{eff}_{\bm{Y}, \bm{V}}(\bm{Z}, \bm{U} \mid \bm{x}^0)$
(Definition 2.6): assigns to each pair of subsystems $(\bm{Z}, \bm{U})$ a probability distribution
on $\Omega_{\bm{V}}$ governed by rules (1), (2), and (3). -/
def effectFunction [Fintype ι] [DecidableEq ι] [∀ i, Fintype (Ω i)] [∀ i, DecidableEq (Ω i)]
    (P : Matrix (FullSpace Ω) (FullSpace Ω) ℝ) (Y V Z U : Finset ι)
    (x0 : FullSpace Ω) (v : SubsystemSpace Ω V) : ℝ :=
  if U = V then
    condEffectDist P Y Z V x0 v
  else
    condEffectDist P Y Z U x0 (restrictSubsystem U (spliceSubsystem V v x0)) *
      condEffectDist P Y (Y \ Z) (V \ U) x0
        (restrictSubsystem (V \ U) (spliceSubsystem V v x0))

/-- Unfolding lemma for `effectFunction`. -/
lemma effectFunction_def [Fintype ι] [DecidableEq ι] [∀ i, Fintype (Ω i)] [∀ i, DecidableEq (Ω i)]
    (P : Matrix (FullSpace Ω) (FullSpace Ω) ℝ) (Y V Z U : Finset ι)
    (x0 : FullSpace Ω) (v : SubsystemSpace Ω V) :
    effectFunction P Y V Z U x0 v =
      if U = V then
        condEffectDist P Y Z V x0 v
      else
        condEffectDist P Y Z U x0 (restrictSubsystem U (spliceSubsystem V v x0)) *
          condEffectDist P Y (Y \ Z) (V \ U) x0
            (restrictSubsystem (V \ U) (spliceSubsystem V v x0)) := rfl

/-- **Effect Function Rule (1)** (Definition 2.6(1)): when $\bm{Z} = \bm{Y}$ and
$\bm{U} \ne \bm{V}$, $\mathrm{eff}_{\bm{Y}, \bm{V}}(\bm{Y}, \bm{U} \mid \bm{x}^0) =
\mathbb{P}(\bm{U}^1 \mid \bm{Y}^0 = \bm{y}^0, \bm{Y}_{\bot}^0 = \bm{y}_{\bot}^0) \cdot
\mathbb{P}^{\mathrm{uc}}(\bm{U}_{\bot \mid \bm{V}}^1 \mid \bm{Y}_{\bot}^0 = \bm{y}_{\bot}^0)$. -/
theorem effectFunction_left_self [Fintype ι] [DecidableEq ι] [∀ i, Fintype (Ω i)]
    [∀ i, DecidableEq (Ω i)] (P : Matrix (FullSpace Ω) (FullSpace Ω) ℝ) (Y V U : Finset ι)
    (hU : U ≠ V) (x0 : FullSpace Ω) (v : SubsystemSpace Ω V) :
    effectFunction P Y V Y U x0 v =
      condEffectDist P Y Y U x0 (restrictSubsystem U (spliceSubsystem V v x0)) *
        unconstrainedEffectRepertoire P Y (V \ U) x0
          (restrictSubsystem (V \ U) (spliceSubsystem V v x0)) := by
  simp [effectFunction_def, hU, unconstrainedEffectRepertoire_def]

/-- **Effect Function Rule (2)** (Definition 2.6(2)):
$\mathrm{eff}_{\bm{Y}, \bm{V}}(\bm{Z}, \bm{V} \mid \bm{x}^0) =
\mathbb{P}(\bm{V}^1 \mid \bm{Z}^0 = \bm{z}^0, \bm{Y}_{\bot}^0 = \bm{y}_{\bot}^0)$. -/
@[simp, grind =]
theorem effectFunction_right_self [Fintype ι] [DecidableEq ι] [∀ i, Fintype (Ω i)]
    [∀ i, DecidableEq (Ω i)] (P : Matrix (FullSpace Ω) (FullSpace Ω) ℝ) (Y V Z : Finset ι)
    (x0 : FullSpace Ω) :
    effectFunction P Y V Z V x0 = condEffectDist P Y Z V x0 := by
  ext v; simp [effectFunction_def]

/-- **Effect Function Rule (3)** (Definition 2.6(3)): when $\bm{U} \ne \bm{V}$,
$\mathrm{eff}_{\bm{Y}, \bm{V}}(\bm{Z}, \bm{U} \mid \bm{x}^0)$ factors into the product of
$\mathbb{P}(\bm{U}^1 \mid \bm{Z}^0 = \bm{z}^0, \bm{Y}_{\bot}^0 = \bm{y}_{\bot}^0)$ and
$\mathbb{P}(\bm{U}_{\bot \mid \bm{V}}^1 \mid \bm{Z}_{\bot \mid \bm{Y}}^0 =
\bm{z}_{\bot \mid \bm{Y}}^0, \bm{Y}_{\bot}^0 = \bm{y}_{\bot}^0)$. -/
theorem effectFunction_of_ne [Fintype ι] [DecidableEq ι] [∀ i, Fintype (Ω i)]
    [∀ i, DecidableEq (Ω i)] (P : Matrix (FullSpace Ω) (FullSpace Ω) ℝ) (Y V Z U : Finset ι)
    (hU : U ≠ V) (x0 : FullSpace Ω) (v : SubsystemSpace Ω V) :
    effectFunction P Y V Z U x0 v =
      condEffectDist P Y Z U x0 (restrictSubsystem U (spliceSubsystem V v x0)) *
        condEffectDist P Y (Y \ Z) (V \ U) x0
          (restrictSubsystem (V \ U) (spliceSubsystem V v x0)) := by
  simp [effectFunction_def, hU]

/-- Whenever $\bm{P}$ is row-stochastic and $\bm{U} \subseteq \bm{V}$,
`effectFunction P Y V Z U x0` is a valid probability distribution on $\Omega_{\bm{V}}$. -/
theorem isProbDist_effectFunction [Fintype ι] [DecidableEq ι] [∀ i, Fintype (Ω i)]
    [∀ i, Nonempty (Ω i)] [∀ i, DecidableEq (Ω i)] {P : Matrix (FullSpace Ω) (FullSpace Ω) ℝ}
    (hP : IsStochasticMatrix P) {Y V Z U : Finset ι} (hUV : U ⊆ V)
    (x0 : FullSpace Ω) :
    IsProbDist (effectFunction P Y V Z U x0) := by
  by_cases h1 : U = V
  · subst h1
    rw [effectFunction_right_self]
    exact isProbDist_condEffectDist hP Y Z U x0
  · have hfn : effectFunction P Y V Z U x0 = fun v ↦
        condEffectDist P Y Z U x0 (restrictSubsystem U (spliceSubsystem V v x0)) *
          condEffectDist P Y (Y \ Z) (V \ U) x0
            (restrictSubsystem (V \ U) (spliceSubsystem V v x0)) := by
      ext v; exact effectFunction_of_ne P Y V Z U h1 x0 v
    rw [hfn]
    exact isProbDist_prod_subsystem hUV (isProbDist_condEffectDist hP Y Z U x0)
      (isProbDist_condEffectDist hP Y (Y \ Z) (V \ U) x0) x0

end Chapter2Repertoires

section Chapter2MechanismsAndIntegration

variable {ι : Type*} {Ω : ι → Type*}

/-- Transport a distribution on `SubsystemSpace Ω Finset.univ` to `FullSpace Ω`. -/
def univToFullSpace [Fintype ι] (p : SubsystemSpace Ω Finset.univ → ℝ) : FullSpace Ω → ℝ :=
  fun x ↦ p (restrictSubsystem Finset.univ x)

private lemma isProbDist_univToFullSpace [Fintype ι] [DecidableEq ι] [∀ i, Fintype (Ω i)]
    {p : SubsystemSpace Ω Finset.univ → ℝ} (hp : IsProbDist p) :
    IsProbDist (univToFullSpace p) := by
  rw [isProbDist_iff]
  refine ⟨fun x ↦ hp.nonneg _, ?_⟩
  change (∑ x : FullSpace Ω, p (fullSpaceEquivUniv x)) = 1
  rw [Equiv.sum_comp fullSpaceEquivUniv p, hp.sum_eq_one]

/-- Single-element cause repertoire $\zeta_k(X_k \mid \bm{x}^0) =
\zeta_{\bm{X}, \{X_k\}}(\bm{X}, \{X_k\} \mid \bm{x}^{-1}, \bm{x}^0) =
\mathbb{P}(\bm{X}^{-1} \mid X_k^0 = x_k^0)$. -/
def elemCauseRepertoire [Fintype ι] [DecidableEq ι] [∀ i, Fintype (Ω i)]
    [∀ i, DecidableEq (Ω i)] (P : Matrix (FullSpace Ω) (FullSpace Ω) ℝ)
    (k : ι) (x0 : FullSpace Ω) : FullSpace Ω → ℝ :=
  univToFullSpace (causeFunction P Finset.univ {k} Finset.univ {k} x0 x0)

/-- Single-element cause repertoire reduction:
$\zeta_{\bm{X}, \{X_k\}}(\bm{X}, \{X_k\} \mid \bm{x}^{-1}, \bm{x}^0)$ is independent of
$\bm{x}^{-1}$ and equals `elemCauseRepertoire P k x0`. -/
theorem causeFunction_univ_singleton_eq_elemCauseRepertoire [Fintype ι] [DecidableEq ι]
    [∀ i, Fintype (Ω i)] [∀ i, DecidableEq (Ω i)] (P : Matrix (FullSpace Ω) (FullSpace Ω) ℝ)
    (k : ι) (xPrev x0 : FullSpace Ω) :
    univToFullSpace (causeFunction P Finset.univ {k} Finset.univ {k} xPrev x0) =
      elemCauseRepertoire P k x0 := by
  ext x; simp [univToFullSpace, elemCauseRepertoire, condCauseDist_univ_indep_xPrev P {k} xPrev x0]

/-- When $\bm{P}$ is row-stochastic and `HasReachableCause P Finset.univ Finset.univ {k} x0 x0`
holds, `elemCauseRepertoire P k x0` is a valid probability distribution on `FullSpace Ω`. -/
theorem isProbDist_elemCauseRepertoire [Fintype ι] [DecidableEq ι] [∀ i, Fintype (Ω i)]
    [∀ i, DecidableEq (Ω i)] {P : Matrix (FullSpace Ω) (FullSpace Ω) ℝ}
    (hP : IsStochasticMatrix P) (k : ι) (x0 : FullSpace Ω)
    (hreach : HasReachableCause P Finset.univ Finset.univ {k} x0 x0) :
    IsProbDist (elemCauseRepertoire P k x0) := by
  rw [elemCauseRepertoire, causeFunction_left_self]
  exact isProbDist_univToFullSpace
    (isProbDist_condCauseDist hP Finset.univ Finset.univ {k} x0 x0 hreach)

/-- Single-element effect repertoire $\mathrm{eff}_k(X_k \mid \bm{x}^0) =
\mathrm{eff}_{\bm{X}, \bm{X}}(\{X_k\}, \bm{X} \mid \bm{x}^0) =
\mathbb{P}(\bm{X}^1 \mid X_k^0 = x_k^0)$ (Eq 2.2). -/
def elemEffectRepertoire [Fintype ι] [DecidableEq ι] [∀ i, Fintype (Ω i)]
    [∀ i, DecidableEq (Ω i)] (P : Matrix (FullSpace Ω) (FullSpace Ω) ℝ)
    (k : ι) (x0 : FullSpace Ω) : FullSpace Ω → ℝ :=
  univToFullSpace (effectFunction P Finset.univ Finset.univ {k} Finset.univ x0)

/-- Single-element effect repertoire reduction (Eq 2.2). -/
@[simp, grind =]
theorem elemEffectRepertoire_eq_condEffectDist [Fintype ι] [DecidableEq ι] [∀ i, Fintype (Ω i)]
    [∀ i, DecidableEq (Ω i)] (P : Matrix (FullSpace Ω) (FullSpace Ω) ℝ) (k : ι)
    (x0 : FullSpace Ω) :
    elemEffectRepertoire P k x0 =
      univToFullSpace (condEffectDist P Finset.univ {k} Finset.univ x0) := by
  simp [elemEffectRepertoire]

/-- When $\bm{P}$ is row-stochastic, `elemEffectRepertoire P k x0` is a valid probability
distribution on `FullSpace Ω`. -/
theorem isProbDist_elemEffectRepertoire [Fintype ι] [DecidableEq ι] [∀ i, Fintype (Ω i)]
    [∀ i, Nonempty (Ω i)] [∀ i, DecidableEq (Ω i)] {P : Matrix (FullSpace Ω) (FullSpace Ω) ℝ}
    (hP : IsStochasticMatrix P) (k : ι) (x0 : FullSpace Ω) :
    IsProbDist (elemEffectRepertoire P k x0) :=
  isProbDist_univToFullSpace (isProbDist_effectFunction hP (Finset.Subset.refl Finset.univ) x0)

/-- Full-system unconstrained cause repertoire $\mathbb{P}^{\mathrm{uc}}(\bm{X}^{-1})$ on
`FullSpace Ω`. -/
def fullUnconstrainedCauseRepertoire (Ω : ι → Type*) [Fintype ι] [DecidableEq ι]
    [∀ i, Fintype (Ω i)] : FullSpace Ω → ℝ :=
  fun _ ↦ (Fintype.card (FullSpace Ω) : ℝ)⁻¹

/-- The full-system unconstrained cause repertoire is a valid probability distribution on
`FullSpace Ω`. -/
theorem isProbDist_fullUnconstrainedCauseRepertoire [Fintype ι] [DecidableEq ι]
    [∀ i, Fintype (Ω i)] [∀ i, Nonempty (Ω i)] :
    IsProbDist (fullUnconstrainedCauseRepertoire Ω) := by
  rw [isProbDist_iff]
  refine ⟨fun _ ↦ inv_nonneg.mpr (Nat.cast_nonneg _), ?_⟩
  simp only [fullUnconstrainedCauseRepertoire, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

/-- Full-system pure unconstrained effect repertoire $\mathbb{P}^{\mathrm{uc}}(\bm{X}^1)$ on
`FullSpace Ω`. -/
def fullUnconstrainedEffectRepertoire [Fintype ι] [DecidableEq ι] [∀ i, Fintype (Ω i)]
    [∀ i, DecidableEq (Ω i)] (P : Matrix (FullSpace Ω) (FullSpace Ω) ℝ) :
    FullSpace Ω → ℝ :=
  univToFullSpace (pureUnconstrainedEffectRepertoire P Finset.univ)

/-- The full-system pure unconstrained effect repertoire is a valid probability distribution on
`FullSpace Ω` when `P` is row-stochastic. -/
theorem isProbDist_fullUnconstrainedEffectRepertoire [Fintype ι] [DecidableEq ι]
    [∀ i, Fintype (Ω i)] [∀ i, Nonempty (Ω i)] [∀ i, DecidableEq (Ω i)]
    {P : Matrix (FullSpace Ω) (FullSpace Ω) ℝ} (hP : IsStochasticMatrix P) :
    IsProbDist (fullUnconstrainedEffectRepertoire P) :=
  isProbDist_univToFullSpace (isProbDist_pureUnconstrainedEffectRepertoire hP Finset.univ)

/-- The full-system pure unconstrained effect repertoire equals the output marginal
`outputMarginal (fullUnconstrainedCauseRepertoire Ω) P` of the uniform input distribution. -/
theorem fullUnconstrainedEffectRepertoire_eq_outputMarginal [Fintype ι] [DecidableEq ι]
    [∀ i, Fintype (Ω i)] [∀ i, DecidableEq (Ω i)]
    (P : Matrix (FullSpace Ω) (FullSpace Ω) ℝ) :
    fullUnconstrainedEffectRepertoire P =
      outputMarginal (fullUnconstrainedCauseRepertoire Ω) P := by
  ext y
  rw [fullUnconstrainedEffectRepertoire, univToFullSpace, pureUnconstrainedEffectRepertoire,
    outputMarginal_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [fullUnconstrainedCauseRepertoire]; congr 1
  rw [subMatrixMarginal_def, Fintype.sum_eq_single y]
  · simp
  · intro x' hx'
    have hne : restrictSubsystem Finset.univ x' ≠ restrictSubsystem Finset.univ y := fun h ↦
      hx' (FullSpace.ext fun i ↦ congrFun h ⟨i, Finset.mem_univ i⟩)
    simp [hne]

/-- **Single-element Cause Information** $\mathrm{ci}(X_k \mid \bm{x}^0) =
d(\zeta_k(X_k \mid \bm{x}^0) \parallel \mathbb{P}^{\mathrm{uc}}(\bm{X}^{-1}))$
(Definition 2.7). -/
def elemCauseInfo [Fintype ι] [DecidableEq ι] [∀ i, Fintype (Ω i)] [∀ i, DecidableEq (Ω i)]
    (d : ProbDistMetric (FullSpace Ω)) (P : Matrix (FullSpace Ω) (FullSpace Ω) ℝ) (k : ι)
    (x0 : FullSpace Ω) : ℝ :=
  d (elemCauseRepertoire P k x0) (fullUnconstrainedCauseRepertoire Ω)

/-- Unfolding lemma for `elemCauseInfo`. -/
lemma elemCauseInfo_def [Fintype ι] [DecidableEq ι] [∀ i, Fintype (Ω i)] [∀ i, DecidableEq (Ω i)]
    (d : ProbDistMetric (FullSpace Ω)) (P : Matrix (FullSpace Ω) (FullSpace Ω) ℝ) (k : ι)
    (x0 : FullSpace Ω) :
    elemCauseInfo d P k x0 =
      d (elemCauseRepertoire P k x0) (fullUnconstrainedCauseRepertoire Ω) := rfl

/-- Single-element cause information is nonnegative for any `ProbDistMetric`. -/
theorem elemCauseInfo_nonneg [Fintype ι] [DecidableEq ι] [∀ i, Fintype (Ω i)]
    [∀ i, DecidableEq (Ω i)] (d : ProbDistMetric (FullSpace Ω))
    (P : Matrix (FullSpace Ω) (FullSpace Ω) ℝ) (k : ι) (x0 : FullSpace Ω) :
    0 ≤ elemCauseInfo d P k x0 := d.nonneg _ _

/-- For reachable state `x0` and row-stochastic `P`, `elemCauseInfo d P k x0 = 0` iff the cause
repertoire equals the unconstrained uniform cause repertoire. -/
theorem elemCauseInfo_eq_zero_iff [Fintype ι] [DecidableEq ι] [∀ i, Fintype (Ω i)]
    [∀ i, Nonempty (Ω i)] [∀ i, DecidableEq (Ω i)] (d : ProbDistMetric (FullSpace Ω))
    {P : Matrix (FullSpace Ω) (FullSpace Ω) ℝ} (hP : IsStochasticMatrix P) (k : ι)
    (x0 : FullSpace Ω) (hreach : HasReachableCause P Finset.univ Finset.univ {k} x0 x0) :
    elemCauseInfo d P k x0 = 0 ↔
      elemCauseRepertoire P k x0 = fullUnconstrainedCauseRepertoire Ω :=
  ⟨d.eq_of_zero (isProbDist_elemCauseRepertoire hP k x0 hreach)
      isProbDist_fullUnconstrainedCauseRepertoire,
    fun h ↦ by rw [elemCauseInfo_def, h, d.self_eq_zero]⟩

/-- **Single-element Effect Information** $\mathrm{ei}(X_k \mid \bm{x}^0) =
d(\mathrm{eff}_k(X_k \mid \bm{x}^0) \parallel \mathbb{P}^{\mathrm{uc}}(\bm{X}^1))$
(Definition 2.8). -/
def elemEffectInfo [Fintype ι] [DecidableEq ι] [∀ i, Fintype (Ω i)] [∀ i, DecidableEq (Ω i)]
    (d : ProbDistMetric (FullSpace Ω)) (P : Matrix (FullSpace Ω) (FullSpace Ω) ℝ) (k : ι)
    (x0 : FullSpace Ω) : ℝ :=
  d (elemEffectRepertoire P k x0) (fullUnconstrainedEffectRepertoire P)

/-- Unfolding lemma for `elemEffectInfo`. -/
lemma elemEffectInfo_def [Fintype ι] [DecidableEq ι] [∀ i, Fintype (Ω i)] [∀ i, DecidableEq (Ω i)]
    (d : ProbDistMetric (FullSpace Ω)) (P : Matrix (FullSpace Ω) (FullSpace Ω) ℝ) (k : ι)
    (x0 : FullSpace Ω) :
    elemEffectInfo d P k x0 =
      d (elemEffectRepertoire P k x0) (fullUnconstrainedEffectRepertoire P) := rfl

/-- Single-element effect information is nonnegative for any `ProbDistMetric`. -/
theorem elemEffectInfo_nonneg [Fintype ι] [DecidableEq ι] [∀ i, Fintype (Ω i)]
    [∀ i, DecidableEq (Ω i)] (d : ProbDistMetric (FullSpace Ω))
    (P : Matrix (FullSpace Ω) (FullSpace Ω) ℝ) (k : ι) (x0 : FullSpace Ω) :
    0 ≤ elemEffectInfo d P k x0 := d.nonneg _ _

/-- For row-stochastic `P`, `elemEffectInfo d P k x0 = 0` iff the single-element effect
repertoire equals `fullUnconstrainedEffectRepertoire P`. -/
theorem elemEffectInfo_eq_zero_iff [Fintype ι] [DecidableEq ι] [∀ i, Fintype (Ω i)]
    [∀ i, Nonempty (Ω i)] [∀ i, DecidableEq (Ω i)] (d : ProbDistMetric (FullSpace Ω))
    {P : Matrix (FullSpace Ω) (FullSpace Ω) ℝ} (hP : IsStochasticMatrix P) (k : ι)
    (x0 : FullSpace Ω) :
    elemEffectInfo d P k x0 = 0 ↔
      elemEffectRepertoire P k x0 = fullUnconstrainedEffectRepertoire P :=
  ⟨d.eq_of_zero (isProbDist_elemEffectRepertoire hP k x0)
      (isProbDist_fullUnconstrainedEffectRepertoire hP),
    fun h ↦ by rw [elemEffectInfo_def, h, d.self_eq_zero]⟩

/-- **Single-element Cause-Effect Information**
$\mathrm{cei}(X_k \mid \bm{x}^0) = \min\{\mathrm{ci}(X_k \mid \bm{x}^0),
\mathrm{ei}(X_k \mid \bm{x}^0)\}$ (Definition 2.9). -/
def elemCauseEffectInfo [Fintype ι] [DecidableEq ι] [∀ i, Fintype (Ω i)] [∀ i, DecidableEq (Ω i)]
    (d : ProbDistMetric (FullSpace Ω)) (P : Matrix (FullSpace Ω) (FullSpace Ω) ℝ) (k : ι)
    (x0 : FullSpace Ω) : ℝ :=
  min (elemCauseInfo d P k x0) (elemEffectInfo d P k x0)

/-- Unfolding lemma for `elemCauseEffectInfo`. -/
lemma elemCauseEffectInfo_def [Fintype ι] [DecidableEq ι] [∀ i, Fintype (Ω i)]
    [∀ i, DecidableEq (Ω i)] (d : ProbDistMetric (FullSpace Ω))
    (P : Matrix (FullSpace Ω) (FullSpace Ω) ℝ) (k : ι) (x0 : FullSpace Ω) :
    elemCauseEffectInfo d P k x0 = min (elemCauseInfo d P k x0) (elemEffectInfo d P k x0) := rfl

/-- Single-element cause-effect information is nonnegative for any `ProbDistMetric`. -/
theorem elemCauseEffectInfo_nonneg [Fintype ι] [DecidableEq ι] [∀ i, Fintype (Ω i)]
    [∀ i, DecidableEq (Ω i)] (d : ProbDistMetric (FullSpace Ω))
    (P : Matrix (FullSpace Ω) (FullSpace Ω) ℝ) (k : ι) (x0 : FullSpace Ω) :
    0 ≤ elemCauseEffectInfo d P k x0 :=
  le_min (elemCauseInfo_nonneg d P k x0) (elemEffectInfo_nonneg d P k x0)

/-- **First-Order Mechanism** (Definition 2.10): a single-element subsystem $X_k$ is a first-order
mechanism in state $\bm{x}^0$ iff $\bm{x}^0|_{\{k\}}$ is reachable (`HasReachableCause`) and
$\mathrm{cei}(X_k \mid \bm{x}^0) > 0$. -/
def IsFirstOrderMechanism [Fintype ι] [DecidableEq ι] [∀ i, Fintype (Ω i)]
    [∀ i, DecidableEq (Ω i)] (d : ProbDistMetric (FullSpace Ω))
    (P : Matrix (FullSpace Ω) (FullSpace Ω) ℝ) (k : ι) (x0 : FullSpace Ω) : Prop :=
  HasReachableCause P Finset.univ Finset.univ {k} x0 x0 ∧ 0 < elemCauseEffectInfo d P k x0

/-- A single-element subsystem $X_k$ is a first-order mechanism iff `x0|_{\{k\}}` is reachable and
both its cause information and its effect information are strictly positive. -/
@[simp, grind =]
theorem isFirstOrderMechanism_iff [Fintype ι] [DecidableEq ι] [∀ i, Fintype (Ω i)]
    [∀ i, DecidableEq (Ω i)] (d : ProbDistMetric (FullSpace Ω))
    (P : Matrix (FullSpace Ω) (FullSpace Ω) ℝ) (k : ι) (x0 : FullSpace Ω) :
    IsFirstOrderMechanism d P k x0 ↔
      HasReachableCause P Finset.univ Finset.univ {k} x0 x0 ∧
        0 < elemCauseInfo d P k x0 ∧ 0 < elemEffectInfo d P k x0 := by
  simp [IsFirstOrderMechanism, elemCauseEffectInfo_def, lt_min_iff]

/-- Inter-mechanism partitioned cause distance
$\phi^{\mathrm{cause}}_{\bm{V}, \bm{M}}(\bm{U}, \bm{N} \mid \bm{x}^{-1}, \bm{x}^0) =
d(\zeta_{\bm{V}, \bm{M}}(\bm{V}, \bm{M} \mid \bm{x}^{-1}, \bm{x}^0) \parallel
\zeta_{\bm{V}, \bm{M}}(\bm{U}, \bm{N} \mid \bm{x}^{-1}, \bm{x}^0))$ (Section 2.4.1, Eq 2.6). -/
def interCausePartDist [Fintype ι] [DecidableEq ι] [∀ i, Fintype (Ω i)] [∀ i, DecidableEq (Ω i)]
    (V : Finset ι) (d : ProbDistMetric (SubsystemSpace Ω V))
    (P : Matrix (FullSpace Ω) (FullSpace Ω) ℝ) (M U N : Finset ι) (xPrev x0 : FullSpace Ω) : ℝ :=
  d (causeFunction P V M V M xPrev x0) (causeFunction P V M U N xPrev x0)

/-- Unfolding lemma for `interCausePartDist`. -/
lemma interCausePartDist_def [Fintype ι] [DecidableEq ι] [∀ i, Fintype (Ω i)]
    [∀ i, DecidableEq (Ω i)] (V : Finset ι) (d : ProbDistMetric (SubsystemSpace Ω V))
    (P : Matrix (FullSpace Ω) (FullSpace Ω) ℝ) (M U N : Finset ι) (xPrev x0 : FullSpace Ω) :
    interCausePartDist V d P M U N xPrev x0 =
      d (causeFunction P V M V M xPrev x0) (causeFunction P V M U N xPrev x0) := rfl

/-- `interCausePartDist` is nonnegative for any `ProbDistMetric`. -/
theorem interCausePartDist_nonneg [Fintype ι] [DecidableEq ι] [∀ i, Fintype (Ω i)]
    [∀ i, DecidableEq (Ω i)] (V : Finset ι) (d : ProbDistMetric (SubsystemSpace Ω V))
    (P : Matrix (FullSpace Ω) (FullSpace Ω) ℝ) (M U N : Finset ι) (xPrev x0 : FullSpace Ω) :
    0 ≤ interCausePartDist V d P M U N xPrev x0 := d.nonneg _ _

/-- Under row-stochasticity, `U ⊆ V`, and cause reachability, `interCausePartDist = 0` iff the
whole and partitioned cause functions coincide. -/
theorem interCausePartDist_eq_zero_iff [Fintype ι] [DecidableEq ι] [∀ i, Fintype (Ω i)]
    [∀ i, Nonempty (Ω i)] [∀ i, DecidableEq (Ω i)] (V : Finset ι)
    (d : ProbDistMetric (SubsystemSpace Ω V)) {P : Matrix (FullSpace Ω) (FullSpace Ω) ℝ}
    (hP : IsStochasticMatrix P) {M U N : Finset ι} (hUV : U ⊆ V) (xPrev x0 : FullSpace Ω)
    (hreachV : HasReachableCause P V V M xPrev x0) (hreach1 : HasReachableCause P V U N xPrev x0)
    (hreach2 : U ≠ V → N ≠ M → HasReachableCause P V (V \ U) (M \ N) xPrev x0) :
    interCausePartDist V d P M U N xPrev x0 = 0 ↔
      causeFunction P V M V M xPrev x0 = causeFunction P V M U N xPrev x0 :=
  ⟨d.eq_of_zero
      (isProbDist_causeFunction hP (Finset.Subset.refl V) xPrev x0 hreachV (fun h _ ↦ absurd rfl h))
      (isProbDist_causeFunction hP hUV xPrev x0 hreach1 hreach2),
    fun h ↦ by rw [interCausePartDist_def, h, d.self_eq_zero]⟩

/-- Inter-mechanism partitioned effect distance
$\phi^{\mathrm{eff}}_{\bm{M}, \bm{V}}(\bm{N}, \bm{U} \mid \bm{x}^0) =
d(\mathrm{eff}_{\bm{M}, \bm{V}}(\bm{M}, \bm{V} \mid \bm{x}^0) \parallel
\mathrm{eff}_{\bm{M}, \bm{V}}(\bm{N}, \bm{U} \mid \bm{x}^0))$ (Section 2.4.1, Eq 2.8). -/
def interEffectPartDist [Fintype ι] [DecidableEq ι] [∀ i, Fintype (Ω i)] [∀ i, DecidableEq (Ω i)]
    (M V : Finset ι) (d : ProbDistMetric (SubsystemSpace Ω V))
    (P : Matrix (FullSpace Ω) (FullSpace Ω) ℝ) (N U : Finset ι) (x0 : FullSpace Ω) : ℝ :=
  d (effectFunction P M V M V x0) (effectFunction P M V N U x0)

/-- Unfolding lemma for `interEffectPartDist`. -/
lemma interEffectPartDist_def [Fintype ι] [DecidableEq ι] [∀ i, Fintype (Ω i)]
    [∀ i, DecidableEq (Ω i)] (M V : Finset ι) (d : ProbDistMetric (SubsystemSpace Ω V))
    (P : Matrix (FullSpace Ω) (FullSpace Ω) ℝ) (N U : Finset ι) (x0 : FullSpace Ω) :
    interEffectPartDist M V d P N U x0 =
      d (effectFunction P M V M V x0) (effectFunction P M V N U x0) := rfl

/-- `interEffectPartDist` is nonnegative for any `ProbDistMetric`. -/
theorem interEffectPartDist_nonneg [Fintype ι] [DecidableEq ι] [∀ i, Fintype (Ω i)]
    [∀ i, DecidableEq (Ω i)] (M V : Finset ι) (d : ProbDistMetric (SubsystemSpace Ω V))
    (P : Matrix (FullSpace Ω) (FullSpace Ω) ℝ) (N U : Finset ι) (x0 : FullSpace Ω) :
    0 ≤ interEffectPartDist M V d P N U x0 := d.nonneg _ _

/-- Under row-stochasticity and `U ⊆ V`, `interEffectPartDist = 0` iff the whole and partitioned
effect functions coincide. -/
theorem interEffectPartDist_eq_zero_iff [Fintype ι] [DecidableEq ι] [∀ i, Fintype (Ω i)]
    [∀ i, Nonempty (Ω i)] [∀ i, DecidableEq (Ω i)] (M V : Finset ι)
    (d : ProbDistMetric (SubsystemSpace Ω V)) {P : Matrix (FullSpace Ω) (FullSpace Ω) ℝ}
    (hP : IsStochasticMatrix P) {N U : Finset ι} (hUV : U ⊆ V) (x0 : FullSpace Ω) :
    interEffectPartDist M V d P N U x0 = 0 ↔
      effectFunction P M V M V x0 = effectFunction P M V N U x0 :=
  ⟨d.eq_of_zero (isProbDist_effectFunction hP (Finset.Subset.refl V) x0)
      (isProbDist_effectFunction hP hUV x0),
    fun h ↦ by rw [interEffectPartDist_def, h, d.self_eq_zero]⟩

/-- The finite set $\mathcal{P}^*(\bm{A}) \times \mathcal{P}^*(\bm{B}) \setminus \{(\bm{A},
\bm{B})\}$ of nontrivial nonempty sub-pairs of $(\bm{A}, \bm{B})$. -/
def nontrivialSubPairs [DecidableEq ι] (A B : Finset ι) : Finset (Finset ι × Finset ι) :=
  ((A.powerset.erase ∅) ×ˢ (B.powerset.erase ∅)).erase (A, B)

@[simp, grind =]
theorem mem_nontrivialSubPairs [DecidableEq ι] {A B : Finset ι} {p : Finset ι × Finset ι} :
    p ∈ nontrivialSubPairs A B ↔
      p ≠ (A, B) ∧ p.1.Nonempty ∧ p.1 ⊆ A ∧ p.2.Nonempty ∧ p.2 ⊆ B := by
  simp [nontrivialSubPairs, Finset.nonempty_iff_ne_empty, and_assoc]

/-- Inter-mechanism integrated cause information
$\phi^{\mathrm{cause}}(\bm{V}^{-1}, \bm{M}^0 \mid \bm{x}^{-1}, \bm{x}^0) =
\min_{(\bm{U}, \bm{N}) \in \mathcal{P}^*(\bm{V}) \times \mathcal{P}^*(\bm{M}) \setminus
\{(\bm{V}, \bm{M})\}} \phi^{\mathrm{cause}}_{\bm{V}, \bm{M}}(\bm{U}, \bm{N} \mid
\bm{x}^{-1}, \bm{x}^0)$ (Section 2.4.1; `0` when `nontrivialSubPairs V M = ∅`). -/
def interCauseInfo [Fintype ι] [DecidableEq ι] [∀ i, Fintype (Ω i)] [∀ i, DecidableEq (Ω i)]
    (V : Finset ι) (d : ProbDistMetric (SubsystemSpace Ω V))
    (P : Matrix (FullSpace Ω) (FullSpace Ω) ℝ) (M : Finset ι) (xPrev x0 : FullSpace Ω) : ℝ :=
  if h : (nontrivialSubPairs V M).Nonempty then
    ((nontrivialSubPairs V M).image
      (fun UN ↦ interCausePartDist V d P M UN.1 UN.2 xPrev x0)).min'
      (Finset.Nonempty.image h _)
  else 0

/-- Unfolding lemma for `interCauseInfo`. -/
lemma interCauseInfo_def [Fintype ι] [DecidableEq ι] [∀ i, Fintype (Ω i)] [∀ i, DecidableEq (Ω i)]
    (V : Finset ι) (d : ProbDistMetric (SubsystemSpace Ω V))
    (P : Matrix (FullSpace Ω) (FullSpace Ω) ℝ) (M : Finset ι) (xPrev x0 : FullSpace Ω) :
    interCauseInfo V d P M xPrev x0 =
      if h : (nontrivialSubPairs V M).Nonempty then
        ((nontrivialSubPairs V M).image
          (fun UN ↦ interCausePartDist V d P M UN.1 UN.2 xPrev x0)).min'
          (Finset.Nonempty.image h _)
      else 0 := rfl

/-- Exact minimum formula for `interCauseInfo` whenever `(nontrivialSubPairs V M).Nonempty`. -/
theorem interCauseInfo_eq_min' [Fintype ι] [DecidableEq ι] [∀ i, Fintype (Ω i)]
    [∀ i, DecidableEq (Ω i)] (V : Finset ι) (d : ProbDistMetric (SubsystemSpace Ω V))
    (P : Matrix (FullSpace Ω) (FullSpace Ω) ℝ) (M : Finset ι) (xPrev x0 : FullSpace Ω)
    (hne : (nontrivialSubPairs V M).Nonempty) :
    interCauseInfo V d P M xPrev x0 =
      ((nontrivialSubPairs V M).image
        (fun UN ↦ interCausePartDist V d P M UN.1 UN.2 xPrev x0)).min'
        (Finset.Nonempty.image hne _) := by
  rw [interCauseInfo_def, dite_eq_left hne]

/-- Attainment of the minimum in `interCauseInfo` when `(nontrivialSubPairs V M).Nonempty`. -/
theorem exists_mem_nontrivialSubPairs_interCauseInfo_eq [Fintype ι] [DecidableEq ι]
    [∀ i, Fintype (Ω i)] [∀ i, DecidableEq (Ω i)] (V : Finset ι)
    (d : ProbDistMetric (SubsystemSpace Ω V)) (P : Matrix (FullSpace Ω) (FullSpace Ω) ℝ)
    (M : Finset ι) (xPrev x0 : FullSpace Ω) (hne : (nontrivialSubPairs V M).Nonempty) :
    ∃ UN ∈ nontrivialSubPairs V M,
      interCauseInfo V d P M xPrev x0 = interCausePartDist V d P M UN.1 UN.2 xPrev x0 := by
  obtain ⟨UN, hUN, hmin⟩ := (nontrivialSubPairs V M).exists_min_image
    (fun UN ↦ interCausePartDist V d P M UN.1 UN.2 xPrev x0) hne
  rw [interCauseInfo_eq_min' V d P M xPrev x0 hne]
  refine ⟨UN, hUN, le_antisymm (Finset.min'_le _ _ (Finset.mem_image_of_mem _ hUN)) ?_⟩
  rw [Finset.le_min'_iff]
  rintro _ hy; rcases Finset.mem_image.mp hy with ⟨UN', hUN', rfl⟩; exact hmin UN' hUN'

/-- `interCauseInfo` vanishes whenever both `V` and `M` have cardinality at most `1`. -/
theorem interCauseInfo_eq_zero_of_card_le_one [Fintype ι] [DecidableEq ι]
    [∀ i, Fintype (Ω i)] [∀ i, DecidableEq (Ω i)] (V : Finset ι)
    (d : ProbDistMetric (SubsystemSpace Ω V)) (P : Matrix (FullSpace Ω) (FullSpace Ω) ℝ)
    (M : Finset ι) (hV : V.card ≤ 1) (hM : M.card ≤ 1) (xPrev x0 : FullSpace Ω) :
    interCauseInfo V d P M xPrev x0 = 0 := by
  have hem : ¬ (nontrivialSubPairs V M).Nonempty := by
    rintro ⟨⟨U, N⟩, hUN⟩
    rcases mem_nontrivialSubPairs.mp hUN with ⟨hne, hU, hUV, hN, hNM⟩
    exact hne (Prod.ext (Finset.eq_of_subset_of_card_le hUV (hV.trans hU.card_pos))
      (Finset.eq_of_subset_of_card_le hNM (hM.trans hN.card_pos)))
  rw [interCauseInfo_def, dite_eq_right hem]

/-- Strictly positive `interCauseInfo` implies `(nontrivialSubPairs V M).Nonempty`. -/
theorem interCauseInfo_pos_imp_nontrivial [Fintype ι] [DecidableEq ι] [∀ i, Fintype (Ω i)]
    [∀ i, DecidableEq (Ω i)] {V : Finset ι} {d : ProbDistMetric (SubsystemSpace Ω V)}
    {P : Matrix (FullSpace Ω) (FullSpace Ω) ℝ} {M : Finset ι} {xPrev x0 : FullSpace Ω}
    (hpos : 0 < interCauseInfo V d P M xPrev x0) : (nontrivialSubPairs V M).Nonempty := by
  by_contra hem; rw [interCauseInfo_def, dite_eq_right hem] at hpos; exact lt_irrefl 0 hpos

/-- Inter-mechanism integrated effect information
$\phi^{\mathrm{eff}}(\bm{M}^0, \bm{V}^1 \mid \bm{x}^0) =
\min_{(\bm{N}, \bm{U}) \in \mathcal{P}^*(\bm{M}) \times \mathcal{P}^*(\bm{V}) \setminus
\{(\bm{M}, \bm{V})\}} \phi^{\mathrm{eff}}_{\bm{M}, \bm{V}}(\bm{N}, \bm{U} \mid \bm{x}^0)$
(Section 2.4.1, Eq 2.9; `0` when `nontrivialSubPairs M V = ∅`). -/
def interEffectInfo [Fintype ι] [DecidableEq ι] [∀ i, Fintype (Ω i)] [∀ i, DecidableEq (Ω i)]
    (M V : Finset ι) (d : ProbDistMetric (SubsystemSpace Ω V))
    (P : Matrix (FullSpace Ω) (FullSpace Ω) ℝ) (x0 : FullSpace Ω) : ℝ :=
  if h : (nontrivialSubPairs M V).Nonempty then
    ((nontrivialSubPairs M V).image
      (fun NU ↦ interEffectPartDist M V d P NU.1 NU.2 x0)).min'
      (Finset.Nonempty.image h _)
  else 0

/-- Unfolding lemma for `interEffectInfo`. -/
lemma interEffectInfo_def [Fintype ι] [DecidableEq ι] [∀ i, Fintype (Ω i)]
    [∀ i, DecidableEq (Ω i)] (M V : Finset ι) (d : ProbDistMetric (SubsystemSpace Ω V))
    (P : Matrix (FullSpace Ω) (FullSpace Ω) ℝ) (x0 : FullSpace Ω) :
    interEffectInfo M V d P x0 =
      if h : (nontrivialSubPairs M V).Nonempty then
        ((nontrivialSubPairs M V).image
          (fun NU ↦ interEffectPartDist M V d P NU.1 NU.2 x0)).min'
          (Finset.Nonempty.image h _)
      else 0 := rfl

/-- Exact minimum formula for `interEffectInfo` whenever `(nontrivialSubPairs M V).Nonempty`. -/
theorem interEffectInfo_eq_min' [Fintype ι] [DecidableEq ι] [∀ i, Fintype (Ω i)]
    [∀ i, DecidableEq (Ω i)] (M V : Finset ι) (d : ProbDistMetric (SubsystemSpace Ω V))
    (P : Matrix (FullSpace Ω) (FullSpace Ω) ℝ) (x0 : FullSpace Ω)
    (hne : (nontrivialSubPairs M V).Nonempty) :
    interEffectInfo M V d P x0 =
      ((nontrivialSubPairs M V).image
        (fun NU ↦ interEffectPartDist M V d P NU.1 NU.2 x0)).min'
        (Finset.Nonempty.image hne _) := by
  rw [interEffectInfo_def, dite_eq_left hne]

/-- Attainment of the minimum in `interEffectInfo` when `(nontrivialSubPairs M V).Nonempty`. -/
theorem exists_mem_nontrivialSubPairs_interEffectInfo_eq [Fintype ι] [DecidableEq ι]
    [∀ i, Fintype (Ω i)] [∀ i, DecidableEq (Ω i)] (M V : Finset ι)
    (d : ProbDistMetric (SubsystemSpace Ω V)) (P : Matrix (FullSpace Ω) (FullSpace Ω) ℝ)
    (x0 : FullSpace Ω) (hne : (nontrivialSubPairs M V).Nonempty) :
    ∃ NU ∈ nontrivialSubPairs M V,
      interEffectInfo M V d P x0 = interEffectPartDist M V d P NU.1 NU.2 x0 := by
  obtain ⟨NU, hNU, hmin⟩ := (nontrivialSubPairs M V).exists_min_image
    (fun NU ↦ interEffectPartDist M V d P NU.1 NU.2 x0) hne
  rw [interEffectInfo_eq_min' M V d P x0 hne]
  refine ⟨NU, hNU, le_antisymm (Finset.min'_le _ _ (Finset.mem_image_of_mem _ hNU)) ?_⟩
  rw [Finset.le_min'_iff]
  rintro _ hy; rcases Finset.mem_image.mp hy with ⟨NU', hNU', rfl⟩; exact hmin NU' hNU'

/-- `interEffectInfo` vanishes whenever both `M` and `V` have cardinality at most `1`. -/
theorem interEffectInfo_eq_zero_of_card_le_one [Fintype ι] [DecidableEq ι] [∀ i, Fintype (Ω i)]
    [∀ i, DecidableEq (Ω i)] (M V : Finset ι) (d : ProbDistMetric (SubsystemSpace Ω V))
    (P : Matrix (FullSpace Ω) (FullSpace Ω) ℝ) (hM : M.card ≤ 1) (hV : V.card ≤ 1)
    (x0 : FullSpace Ω) :
    interEffectInfo M V d P x0 = 0 := by
  have hem : ¬ (nontrivialSubPairs M V).Nonempty := by
    rintro ⟨⟨N, U⟩, hNU⟩
    rcases mem_nontrivialSubPairs.mp hNU with ⟨hne, hN, hNM, hU, hUV⟩
    exact hne (Prod.ext (Finset.eq_of_subset_of_card_le hNM (hM.trans hN.card_pos))
      (Finset.eq_of_subset_of_card_le hUV (hV.trans hU.card_pos)))
  rw [interEffectInfo_def, dite_eq_right hem]

/-- Strictly positive `interEffectInfo` implies `(nontrivialSubPairs M V).Nonempty`. -/
theorem interEffectInfo_pos_imp_nontrivial [Fintype ι] [DecidableEq ι] [∀ i, Fintype (Ω i)]
    [∀ i, DecidableEq (Ω i)] {M V : Finset ι} {d : ProbDistMetric (SubsystemSpace Ω V)}
    {P : Matrix (FullSpace Ω) (FullSpace Ω) ℝ} {x0 : FullSpace Ω}
    (hpos : 0 < interEffectInfo M V d P x0) : (nontrivialSubPairs M V).Nonempty := by
  by_contra hem; rw [interEffectInfo_def, dite_eq_right hem] at hpos; exact lt_irrefl 0 hpos

/-- `interCauseInfo` is a lower bound on `interCausePartDist` for every nontrivial sub-pair
$(\bm{U}, \bm{N}) \in \mathcal{P}^*(\bm{V}) \times \mathcal{P}^*(\bm{M}) \setminus
\{(\bm{V}, \bm{M})\}$. -/
theorem interCauseInfo_le_of_mem [Fintype ι] [DecidableEq ι] [∀ i, Fintype (Ω i)]
    [∀ i, DecidableEq (Ω i)] (V : Finset ι) (d : ProbDistMetric (SubsystemSpace Ω V))
    (P : Matrix (FullSpace Ω) (FullSpace Ω) ℝ) {M U N : Finset ι}
    (hUN : (U, N) ∈ nontrivialSubPairs V M) (xPrev x0 : FullSpace Ω) :
    interCauseInfo V d P M xPrev x0 ≤ interCausePartDist V d P M U N xPrev x0 := by
  have hne : (nontrivialSubPairs V M).Nonempty := ⟨(U, N), hUN⟩
  rw [interCauseInfo_eq_min' V d P M xPrev x0 hne]
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hUN)

/-- `interEffectInfo` is a lower bound on `interEffectPartDist` for every nontrivial sub-pair
$(\bm{N}, \bm{U}) \in \mathcal{P}^*(\bm{M}) \times \mathcal{P}^*(\bm{V}) \setminus
\{(\bm{M}, \bm{V})\}$. -/
theorem interEffectInfo_le_of_mem [Fintype ι] [DecidableEq ι] [∀ i, Fintype (Ω i)]
    [∀ i, DecidableEq (Ω i)] (M V : Finset ι) (d : ProbDistMetric (SubsystemSpace Ω V))
    (P : Matrix (FullSpace Ω) (FullSpace Ω) ℝ) {N U : Finset ι}
    (hNU : (N, U) ∈ nontrivialSubPairs M V) (x0 : FullSpace Ω) :
    interEffectInfo M V d P x0 ≤ interEffectPartDist M V d P N U x0 := by
  have hne : (nontrivialSubPairs M V).Nonempty := ⟨(N, U), hNU⟩
  rw [interEffectInfo_eq_min' M V d P x0 hne]
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hNU)

/-- **Integrated Cause Information of a Mechanism**
$\phi^{\mathrm{cause}}_{\bm{Y}}(\bm{y}^0)$ (Definition 2.11). -/
def mechIntegratedCauseInfo [Fintype ι] [DecidableEq ι] [∀ i, Fintype (Ω i)]
    [∀ i, DecidableEq (Ω i)] (Y : Finset ι) (d : ProbDistMetric (SubsystemSpace Ω Y))
    (P : Matrix (FullSpace Ω) (FullSpace Ω) ℝ) (xPrev x0 : FullSpace Ω) : ℝ :=
  interCauseInfo Y d P Y xPrev x0

/-- **Integrated Effect Information of a Mechanism**
$\phi^{\mathrm{eff}}_{\bm{Y}}(\bm{y}^0)$ (Definition 2.12). -/
def mechIntegratedEffectInfo [Fintype ι] [DecidableEq ι] [∀ i, Fintype (Ω i)]
    [∀ i, DecidableEq (Ω i)] (Y : Finset ι) (d : ProbDistMetric (SubsystemSpace Ω Y))
    (P : Matrix (FullSpace Ω) (FullSpace Ω) ℝ) (x0 : FullSpace Ω) : ℝ :=
  interEffectInfo Y Y d P x0

/-- **Integrated Information of a Mechanism**
$\phi_{\bm{Y}}(\bm{y}^0) = \min\{\phi^{\mathrm{cause}}_{\bm{Y}}(\bm{y}^0),
\phi^{\mathrm{eff}}_{\bm{Y}}(\bm{y}^0)\}$ (Definition 2.13). -/
def mechIntegratedInfo [Fintype ι] [DecidableEq ι] [∀ i, Fintype (Ω i)] [∀ i, DecidableEq (Ω i)]
    (Y : Finset ι) (d : ProbDistMetric (SubsystemSpace Ω Y))
    (P : Matrix (FullSpace Ω) (FullSpace Ω) ℝ) (xPrev x0 : FullSpace Ω) : ℝ :=
  min (mechIntegratedCauseInfo Y d P xPrev x0) (mechIntegratedEffectInfo Y d P x0)

/-- `nontrivialSubPairs A B` is nonempty iff both `A` and `B` are nonempty and at least one of
`A` or `B` has cardinality at least `2`. -/
theorem nontrivialSubPairs_nonempty_iff [DecidableEq ι] {A B : Finset ι} :
    (nontrivialSubPairs A B).Nonempty ↔ A.Nonempty ∧ B.Nonempty ∧ (2 ≤ A.card ∨ 2 ≤ B.card) := by
  constructor
  · rintro ⟨⟨U, N⟩, hUN⟩
    rcases mem_nontrivialSubPairs.mp hUN with ⟨hne, hU, hUA, hN, hNB⟩
    refine ⟨hU.mono hUA, hN.mono hNB, ?_⟩
    by_contra hlt; push Not at hlt
    exact hne (Prod.ext (Finset.eq_of_subset_of_card_le hUA
        (Nat.le_trans (Nat.lt_succ_iff.mp hlt.1) hU.card_pos))
      (Finset.eq_of_subset_of_card_le hNB
        (Nat.le_trans (Nat.lt_succ_iff.mp hlt.2) hN.card_pos)))
  · rintro ⟨hA, hB, h2 | h2⟩
    · obtain ⟨a, ha⟩ := hA
      refine ⟨({a}, B), mem_nontrivialSubPairs.mpr ⟨?_, Finset.singleton_nonempty a,
        Finset.singleton_subset_iff.mpr ha, hB, Finset.Subset.refl B⟩⟩
      intro heq; have hcard := congrArg (fun p : Finset ι × Finset ι ↦ p.1.card) heq
      simp only [Finset.card_singleton] at hcard; omega
    · obtain ⟨b, hb⟩ := hB
      refine ⟨(A, {b}), mem_nontrivialSubPairs.mpr ⟨?_, hA, Finset.Subset.refl A,
        Finset.singleton_nonempty b, Finset.singleton_subset_iff.mpr hb⟩⟩
      intro heq; have hcard := congrArg (fun p : Finset ι × Finset ι ↦ p.2.card) heq
      simp only [Finset.card_singleton] at hcard; omega

/-- Inter-mechanism integrated cause information is nonnegative for any `ProbDistMetric`. -/
theorem interCauseInfo_nonneg [Fintype ι] [DecidableEq ι] [∀ i, Fintype (Ω i)]
    [∀ i, DecidableEq (Ω i)] (V : Finset ι) (d : ProbDistMetric (SubsystemSpace Ω V))
    (P : Matrix (FullSpace Ω) (FullSpace Ω) ℝ) (M : Finset ι) (xPrev x0 : FullSpace Ω) :
    0 ≤ interCauseInfo V d P M xPrev x0 := by
  by_cases h : (nontrivialSubPairs V M).Nonempty
  · rw [interCauseInfo_def, dite_eq_left h, Finset.le_min'_iff]
    rintro _ hy; rcases Finset.mem_image.mp hy with ⟨_, _, rfl⟩; exact d.nonneg _ _
  · rw [interCauseInfo_def, dite_eq_right h]

/-- Inter-mechanism integrated effect information is nonnegative for any `ProbDistMetric`. -/
theorem interEffectInfo_nonneg [Fintype ι] [DecidableEq ι] [∀ i, Fintype (Ω i)]
    [∀ i, DecidableEq (Ω i)] (M V : Finset ι) (d : ProbDistMetric (SubsystemSpace Ω V))
    (P : Matrix (FullSpace Ω) (FullSpace Ω) ℝ) (x0 : FullSpace Ω) :
    0 ≤ interEffectInfo M V d P x0 := by
  by_cases h : (nontrivialSubPairs M V).Nonempty
  · rw [interEffectInfo_def, dite_eq_left h, Finset.le_min'_iff]
    rintro _ hy; rcases Finset.mem_image.mp hy with ⟨_, _, rfl⟩; exact d.nonneg _ _
  · rw [interEffectInfo_def, dite_eq_right h]

/-- Higher-order mechanism integrated cause information is nonnegative for any `ProbDistMetric`. -/
theorem mechIntegratedCauseInfo_nonneg [Fintype ι] [DecidableEq ι] [∀ i, Fintype (Ω i)]
    [∀ i, DecidableEq (Ω i)] (Y : Finset ι) (d : ProbDistMetric (SubsystemSpace Ω Y))
    (P : Matrix (FullSpace Ω) (FullSpace Ω) ℝ) (xPrev x0 : FullSpace Ω) :
    0 ≤ mechIntegratedCauseInfo Y d P xPrev x0 :=
  interCauseInfo_nonneg Y d P Y xPrev x0

/-- Higher-order mechanism integrated effect information is nonnegative for any
`ProbDistMetric`. -/
theorem mechIntegratedEffectInfo_nonneg [Fintype ι] [DecidableEq ι] [∀ i, Fintype (Ω i)]
    [∀ i, DecidableEq (Ω i)] (Y : Finset ι) (d : ProbDistMetric (SubsystemSpace Ω Y))
    (P : Matrix (FullSpace Ω) (FullSpace Ω) ℝ) (x0 : FullSpace Ω) :
    0 ≤ mechIntegratedEffectInfo Y d P x0 :=
  interEffectInfo_nonneg Y Y d P x0

/-- Higher-order mechanism integrated information $\phi_{\bm{Y}}(\bm{y}^0)$ is nonnegative for any
`ProbDistMetric`. -/
theorem mechIntegratedInfo_nonneg [Fintype ι] [DecidableEq ι] [∀ i, Fintype (Ω i)]
    [∀ i, DecidableEq (Ω i)] (Y : Finset ι) (d : ProbDistMetric (SubsystemSpace Ω Y))
    (P : Matrix (FullSpace Ω) (FullSpace Ω) ℝ) (xPrev x0 : FullSpace Ω) :
    0 ≤ mechIntegratedInfo Y d P xPrev x0 :=
  le_min (mechIntegratedCauseInfo_nonneg Y d P xPrev x0)
    (mechIntegratedEffectInfo_nonneg Y d P x0)

end Chapter2MechanismsAndIntegration

end Papers.arxiv_2605_12536

end
