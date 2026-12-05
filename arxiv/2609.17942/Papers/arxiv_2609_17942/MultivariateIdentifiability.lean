module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sambit Mishra, Urbashi Mitra, "On the
   Identifiability of Mixed Ordinal and Exponential Family Causal DAGs under Linear Parametric
   Models", arXiv:2609.17942 (v1), https://arxiv.org/abs/2609.17942v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.ArcReversal
public import PaperLib.Probability.GraphicalModel.BayesianNetwork
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
public import Papers.arxiv_2609_17942.TwoCategoryDichotomy

/-!
# Multivariate Mixed Ordinal-Exponential LPMs and Single-Edge Identifiability

This module formalizes multivariate mixed ordinal and regular one-parameter exponential-family
Linear Parametric Models (LPMs), their embedding into `LinearParametricModel` (Definition 1),
multivariate edge direction identifiability (Definition 3) together with its exact two-node
equivalence to bivariate identifiability (Definition 2), and single-edge distributional
identifiability in arbitrary $d$-node causal DAGs (Theorem 4 & Appendix A.8) from
`arXiv:2609.17942v1` under standard Lean axioms:

1. **Multivariate ordinal-exponential LPM specification and Definition 1 bridge**:
   `natCategory`, `ordMassOnReal`, `MultivariateNodeFamily`, `MultivariateLPM` (with normalized
   categorical and exponential-family root distributions), `MultivariateLPM.toLinearParametricModel`
   (`toLinearParametricModel_jointDist`), and `multivariateModelSet`.
2. **Multivariate edge direction identifiability and two-node reduction**:
   `IsMultivariateEdgeIdentifiable`, `isMultivariateEdgeIdentifiable_iff_forall_lpm`, the canonical
   two-node DAG `bivarForwardDAGFin2` and node family `bivarNodeFamily` on `Fin 2`, and the exact
   equivalence `isMultivariateEdgeIdentifiable_fin2_iff_isBivarIdentifiable`.
3. **Single-edge distributional identifiability in general $d$-node causal DAGs**:
   `shiftedExpFamily`, `shiftedCutpoints`, ancestral sink-peeling reduction, and
   `isMultivariateEdgeIdentifiable_of_three_le` (plus `encard` / `ncard` variants).

## Main declarations

- `Papers.arxiv_2609_17942.natCategory`,
  `Papers.arxiv_2609_17942.ordMassOnReal`,
  `Papers.arxiv_2609_17942.MultivariateNodeFamily`,
  `Papers.arxiv_2609_17942.MultivariateLPM`,
  `Papers.arxiv_2609_17942.MultivariateLPM.toLinearParametricModel`,
  `Papers.arxiv_2609_17942.multivariateModelSet`
- `Papers.arxiv_2609_17942.IsMultivariateEdgeIdentifiable`,
  `Papers.arxiv_2609_17942.bivarForwardDAGFin2`,
  `Papers.arxiv_2609_17942.bivarNodeFamily`,
  `Papers.arxiv_2609_17942.isMultivariateEdgeIdentifiable_fin2_iff_isBivarIdentifiable`
- `Papers.arxiv_2609_17942.shiftedExpFamily`,
  `Papers.arxiv_2609_17942.shiftedCutpoints`,
  `Papers.arxiv_2609_17942.isMultivariateEdgeIdentifiable_of_three_le`,
  `Papers.arxiv_2609_17942.isMultivariateEdgeIdentifiable_of_three_le_encard`,
  `Papers.arxiv_2609_17942.isMultivariateEdgeIdentifiable_of_three_le_ncard`

## Source correspondence

- `bare_jrnl_0.tex` (`arXiv:2609.17942v1`):
  - Section 2.1–2.3:
    `MultivariateNodeFamily`, `MultivariateLPM`, `MultivariateLPM.toLinearParametricModel`,
    `multivariateModelSet`.
  - Section 3.3, Definition 3, and the two-node reduction remark (line 731):
    `IsMultivariateEdgeIdentifiable`, `isMultivariateEdgeIdentifiable_fin2_iff_isBivarIdentifiable`.
  - Section 3.3, Theorem 4, and Appendix A.8
    (`\label{app:proof_multivariate_id}`, Figure 4 `\label{fig:mvreduction}`,
    `\label{eq:p_eq_jnt_mv}`–`\label{eq:p_eq_aux_eq_mv}`):
    `shiftedExpFamily`, `shiftedCutpoints`, `isMultivariateEdgeIdentifiable_of_three_le`.

## Formalization Notes

None.
-/

@[expose] public section

open Function MeasureTheory Relation
open scoped BigOperators ENNReal

namespace Papers.arxiv_2609_17942

/-! ### 1. Multivariate Mixed Ordinal-Exponential LPM Specification -/

section MultivariateLPMSpec
variable {V : Type*}

/-- Natural-number category decoding on $\mathbb{R}$, defined as the left inverse of
$(\mathrm{Nat.cast} : \mathbb{N} \to \mathbb{R})$ so that `natCategory (m : ℝ) = m`. -/
noncomputable def natCategory (r : ℝ) : ℕ := Function.invFun (Nat.cast : ℕ → ℝ) r

/-- Definitional unfolding of `natCategory`. -/
lemma natCategory_def (r : ℝ) : natCategory r = Function.invFun (Nat.cast : ℕ → ℝ) r := rfl

/-- Left-inverse identity `natCategory (m : ℝ) = m` on natural-number casts. -/
@[simp, grind =] theorem natCategory_natCast (m : ℕ) : natCategory (m : ℝ) = m :=
  Function.leftInverse_invFun Nat.cast_injective m

/-- At `1 : ℝ`, `natCategory 1 = 1`. -/
@[simp] theorem natCategory_one : natCategory (1 : ℝ) = 1 := by simpa using natCategory_natCast 1

/-- At numeric literals `ofNat(m)`, `natCategory (ofNat(m) : ℝ) = m`. -/
@[simp] theorem natCategory_ofNat (m : ℕ) [m.AtLeastTwo] : natCategory (ofNat(m) : ℝ) = m :=
  natCategory_natCast m

/-- Measurable real-line extension of a categorical probability mass function $p : \mathbb{N} \to
\mathbb{R}$ supported on $\{1, \dots, s\} \subseteq \mathbb{R}$: evaluates to $p(m)$ at $r = m$ for
$m \in \{1, \dots, s\}$ and $0$ elsewhere. -/
noncomputable def ordMassOnReal (s : ℕ) (p : ℕ → ℝ) (r : ℝ) : ℝ :=
  ∑ m ∈ Finset.Icc 1 s, Set.indicator {(m : ℝ)} (fun _ ↦ p m) r

/-- Definitional unfolding of `ordMassOnReal`. -/
lemma ordMassOnReal_def (s : ℕ) (p : ℕ → ℝ) (r : ℝ) :
    ordMassOnReal s p r = ∑ m ∈ Finset.Icc 1 s, Set.indicator {(m : ℝ)} (fun _ ↦ p m) r := rfl

/-- Evaluation of `ordMassOnReal s p` at `(m : ℝ)` for $m \in \{1, \dots, s\}$. -/
@[simp] theorem ordMassOnReal_natCast {s : ℕ} (p : ℕ → ℝ) {m : ℕ} (hm : m ∈ Finset.Icc 1 s) :
    ordMassOnReal s p (m : ℝ) = p m := by
  rw [ordMassOnReal_def, Finset.sum_eq_single m]
  · simp
  · intro m' _ hm'
    exact Set.indicator_of_notMem (by simp [Nat.cast_injective.ne hm'.symm]) _
  · intro hm_abs; exact (hm_abs hm).elim

/-- Measurability of `ordMassOnReal s p`. -/
theorem measurable_ordMassOnReal (s : ℕ) (p : ℕ → ℝ) : Measurable (ordMassOnReal s p) :=
  Finset.measurable_sum (Finset.Icc 1 s) fun m _ ↦
    measurable_const.indicator (measurableSet_singleton (m : ℝ))

/-- Whenever `IsCategoricalDist s p` holds, `ordMassOnReal s p` is a normalized probability density
with respect to `Measure.count` on $\{1, \dots, s\} \subseteq \mathbb{R}$. -/
theorem isProbDensityOn_ordMassOnReal {s : ℕ} {p : ℕ → ℝ} (hp : IsCategoricalDist s p) :
    IsProbDensityOn (↑((Finset.Icc 1 s).image (Nat.cast : ℕ → ℝ))) Measure.count
      (ordMassOnReal s p) := by
  refine ⟨measurable_ordMassOnReal s p, ?_, ?_⟩
  · intro r hr
    rcases Finset.mem_image.mp hr with ⟨m, hm, rfl⟩
    rw [ordMassOnReal_natCast p hm]
    exact hp.pos hm
  · rw [lintegral_finset, Finset.sum_image fun _ _ _ _ h ↦ Nat.cast_injective h]
    have hterm :
        ∀ m ∈ Finset.Icc 1 s,
          ENNReal.ofReal (ordMassOnReal s p (m : ℝ)) * Measure.count {(m : ℝ)} =
            ENNReal.ofReal (p m) := by
      intro m hm
      rw [ordMassOnReal_natCast p hm, Measure.count_singleton, mul_one]
    rw [Finset.sum_congr rfl hterm, ← ENNReal.ofReal_sum_of_nonneg fun m hm ↦ (hp.pos hm).le,
      hp.sum_eq_one, ENNReal.ofReal_one]

/-- Specification of node distributional families in a mixed ordinal and regular one-parameter
exponential-family causal DAG on vertex set `V`. -/
structure MultivariateNodeFamily (V : Type*) where
  /-- Boolean indicator specifying whether node $k \in \mathcal{V}$ is ordinal (`true`) or
  exponential-family (`false`). -/
  isOrdinal : V → Bool
  /-- Number of ordered categories $s_k$ for an ordinal node $k \in \mathcal{V}_{\mathrm{ord}}$. -/
  numCategories : V → ℕ
  /-- Every ordinal node has at least two ordered categories ($s_k \ge 2$). -/
  two_le_numCategories : ∀ k : V, isOrdinal k = true → 2 ≤ numCategories k
  /-- The regular one-parameter exponential-family distribution $(H_k, T_k, \eta_k, a_k)$ for
  $k \in \mathcal{V}_{\mathrm{exp}}$. -/
  expFamily : V → OneParamExpFamily

namespace MultivariateNodeFamily

/-- The support $\mathcal{X}_k \subseteq \mathbb{R}$ of node $k$: the finite integer cast set
$\{1, \dots, s_k\}$ when $k$ is ordinal, and `(F.expFamily k).support` otherwise. -/
noncomputable def nodeSupport (F : MultivariateNodeFamily V) (k : V) : Set ℝ :=
  if F.isOrdinal k = true then ↑((Finset.Icc 1 (F.numCategories k)).image (Nat.cast : ℕ → ℝ))
  else (F.expFamily k).support

/-- Definitional unfolding of `MultivariateNodeFamily.nodeSupport`. -/
lemma nodeSupport_def (F : MultivariateNodeFamily V) (k : V) :
    F.nodeSupport k =
      if F.isOrdinal k = true then ↑((Finset.Icc 1 (F.numCategories k)).image (Nat.cast : ℕ → ℝ))
      else (F.expFamily k).support := rfl

/-- The dominating measure $\mu_k$ on $\mathbb{R}$ for node $k$: counting measure `Measure.count`
when $k$ is ordinal, and `(F.expFamily k).domMeasure` otherwise. -/
noncomputable def nodeDomMeasure (F : MultivariateNodeFamily V) (k : V) : Measure ℝ :=
  if F.isOrdinal k = true then Measure.count else (F.expFamily k).domMeasure

/-- Definitional unfolding of `MultivariateNodeFamily.nodeDomMeasure`. -/
lemma nodeDomMeasure_def (F : MultivariateNodeFamily V) (k : V) :
    F.nodeDomMeasure k =
      if F.isOrdinal k = true then Measure.count else (F.expFamily k).domMeasure := rfl

/-- Support of an ordinal node `k` (`F.isOrdinal k = true`). -/
theorem nodeSupport_of_isOrdinal (F : MultivariateNodeFamily V) {k : V}
    (hk : F.isOrdinal k = true) :
    F.nodeSupport k = ↑((Finset.Icc 1 (F.numCategories k)).image (Nat.cast : ℕ → ℝ)) := by
  rw [nodeSupport_def, hk]; rfl

/-- Support of an exponential-family node `k` (`F.isOrdinal k = false`). -/
theorem nodeSupport_of_not_isOrdinal (F : MultivariateNodeFamily V) {k : V}
    (hk : F.isOrdinal k = false) : F.nodeSupport k = (F.expFamily k).support := by
  rw [nodeSupport_def, hk]; rfl

/-- Membership in `F.nodeSupport k` for an ordinal node `k`. -/
theorem mem_nodeSupport_of_isOrdinal (F : MultivariateNodeFamily V) {k : V}
    (hk : F.isOrdinal k = true) {r : ℝ} :
    r ∈ F.nodeSupport k ↔ ∃ m ∈ Finset.Icc 1 (F.numCategories k), (m : ℝ) = r := by
  rw [F.nodeSupport_of_isOrdinal hk, Finset.mem_coe, Finset.mem_image]

/-- For an ordinal node `k` and $m \in \{1, \dots, s_k\}$, `(m : ℝ) ∈ F.nodeSupport k`. -/
theorem natCast_mem_nodeSupport_of_isOrdinal (F : MultivariateNodeFamily V) {k : V}
    (hk : F.isOrdinal k = true) {m : ℕ} (hm : m ∈ Finset.Icc 1 (F.numCategories k)) :
    (m : ℝ) ∈ F.nodeSupport k :=
  (F.mem_nodeSupport_of_isOrdinal hk).mpr ⟨m, hm, rfl⟩

/-- For an ordinal node `k` and $r \in F.\mathrm{nodeSupport}\ k$, `natCategory r` belongs to
$\{1, \dots, s_k\}$ and casts back to $r$. -/
theorem natCategory_mem_Icc_of_mem_nodeSupport (F : MultivariateNodeFamily V) {k : V}
    (hk : F.isOrdinal k = true) {r : ℝ} (hr : r ∈ F.nodeSupport k) :
    natCategory r ∈ Finset.Icc 1 (F.numCategories k) ∧ (natCategory r : ℝ) = r := by
  rcases (F.mem_nodeSupport_of_isOrdinal hk).mp hr with ⟨m, hm, rfl⟩
  rw [natCategory_natCast]; exact ⟨hm, rfl⟩

/-- Every node $k \in \mathcal{V}$ has at least two distinct points in `F.nodeSupport k`. -/
theorem two_distinct_mem_nodeSupport (F : MultivariateNodeFamily V) (k : V) :
    ∃ v₁ ∈ F.nodeSupport k, ∃ v₂ ∈ F.nodeSupport k, v₁ ≠ v₂ := by
  cases hk : F.isOrdinal k
  · rw [F.nodeSupport_of_not_isOrdinal hk]
    rcases (F.expFamily k).suffStat_nonconst with ⟨v₁, hv₁, v₂, hv₂, hne⟩
    exact ⟨v₁, hv₁, v₂, hv₂, fun h ↦ hne (h ▸ rfl)⟩
  · have hs : 2 ≤ F.numCategories k := F.two_le_numCategories k hk
    have h1 : (1 : ℝ) ∈ F.nodeSupport k := by
      simpa using F.natCast_mem_nodeSupport_of_isOrdinal hk (m := 1)
        (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
    have h2 : (2 : ℝ) ∈ F.nodeSupport k := by
      simpa using F.natCast_mem_nodeSupport_of_isOrdinal hk (m := 2)
        (Finset.mem_Icc.mpr ⟨by omega, hs⟩)
    exact ⟨1, h1, 2, h2, by norm_num⟩

/-- Every node support `F.nodeSupport k` is nonempty. -/
theorem nonempty_nodeSupport (F : MultivariateNodeFamily V) (k : V) :
    (F.nodeSupport k).Nonempty := by
  rcases F.two_distinct_mem_nodeSupport k with ⟨v₁, hv₁, -⟩; exact ⟨v₁, hv₁⟩

/-- The Cartesian-product joint support $\prod_{k \in \mathcal{V}} \mathcal{X}_k$. -/
def jointSupport (F : MultivariateNodeFamily V) : Set (V → ℝ) :=
  {x | ∀ k : V, x k ∈ F.nodeSupport k}

/-- Definitional unfolding of `MultivariateNodeFamily.jointSupport`. -/
lemma jointSupport_def (F : MultivariateNodeFamily V) :
    F.jointSupport = {x | ∀ k : V, x k ∈ F.nodeSupport k} := rfl

/-- Membership characterization for `MultivariateNodeFamily.jointSupport`. -/
@[simp, grind =] theorem mem_jointSupport_iff {F : MultivariateNodeFamily V} {x : V → ℝ} :
    x ∈ F.jointSupport ↔ ∀ k : V, x k ∈ F.nodeSupport k := .rfl

/-- The joint support `F.jointSupport` is always nonempty. -/
theorem nonempty_jointSupport (F : MultivariateNodeFamily V) : F.jointSupport.Nonempty :=
  ⟨fun k ↦ (F.nonempty_nodeSupport k).some, fun k ↦ (F.nonempty_nodeSupport k).some_mem⟩

/-- Updating $x \in F.\mathrm{jointSupport}$ at coordinate `k` with
$v \in F.\mathrm{nodeSupport}\ k$ preserves membership in `F.jointSupport`. -/
theorem update_mem_jointSupport [DecidableEq V] (F : MultivariateNodeFamily V)
    {x : V → ℝ} (hx : x ∈ F.jointSupport) (k : V) {v : ℝ} (hv : v ∈ F.nodeSupport k) :
    Function.update x k v ∈ F.jointSupport := by
  intro m; by_cases hmk : m = k
  · subst hmk; simpa using hv
  · simpa [Function.update_of_ne hmk] using hx m

end MultivariateNodeFamily

/-- A multivariate mixed ordinal and regular one-parameter exponential-family Linear Parametric
Model (LPM) on a finite causal DAG `D` with node family specification `F`. -/
structure MultivariateLPM [Fintype V] (F : MultivariateNodeFamily V) (D : Digraph V) where
  /-- Directed acyclicity of the causal graph `D`. -/
  isAcyclic : D.IsAcyclic
  /-- The deterministic weighted adjacency matrix $\mathbf{W}_{\mathcal{G}}$. -/
  weight : V → V → ℝ
  /-- Compatibility of `weight` with the edge set of `D`. -/
  isWeightedAdj : IsWeightedAdjMatrix D weight
  /-- Categorical root probability distributions $\pi_{k, x}$ for root ordinal nodes. -/
  ordRootDist : V → ℕ → ℝ
  /-- Strict positivity and normalization of `ordRootDist k` on $\{1, \dots, s_k\}$ for every root
  ordinal node `k`. -/
  isCategorical_ordRootDist :
    ∀ k : V, F.isOrdinal k = true → D.inNeighborSet k = ∅ →
      IsCategoricalDist (F.numCategories k) (ordRootDist k)
  /-- Strictly ordered cutpoint sequences $\gamma_{k, 1} < \dots < \gamma_{k, s_k - 1}$ for
  non-root ordinal nodes. -/
  ordCutpoints : V → ℕ → ℝ
  /-- Strict ordering of `ordCutpoints k` for every non-root ordinal node `k`. -/
  isOrdered_ordCutpoints :
    ∀ k : V, F.isOrdinal k = true → (D.inNeighborSet k).Nonempty →
      IsOrderedCutpoints (F.numCategories k) (ordCutpoints k)
  /-- Normalized strictly positive root marginal densities or probability mass functions
  $p_{X_k}(y)$ for root exponential-family nodes. -/
  expRootDist : V → ℝ → ℝ
  /-- Measurability, strict positivity on `(F.expFamily k).support`, and unit normalization with
  respect to `(F.expFamily k).domMeasure` of `expRootDist k` for every root exponential-family node
  `k`. -/
  isProbDensity_expRootDist :
    ∀ k : V, F.isOrdinal k = false → D.inNeighborSet k = ∅ →
      IsProbDensityOn (F.expFamily k).support (F.expFamily k).domMeasure (expRootDist k)

/-- Congruence of `linearPredictor D W k` when two configurations agree on `D.inNeighborSet k`. -/
theorem linearPredictor_congr [Fintype V] {D : Digraph V} {W : V → V → ℝ} {k : V}
    {x y : V → ℝ} (hpa : ∀ p ∈ D.inNeighborSet k, x p = y p) :
    linearPredictor D W k x = linearPredictor D W k y := by
  classical
  rw [linearPredictor_def, linearPredictor_def]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  split_ifs with hp <;> [rw [hpa p hp]; rfl]

namespace MultivariateLPM
variable [Fintype V] {F : MultivariateNodeFamily V} {D : Digraph V}

/-- Strict positivity of `M.expRootDist k` on `(F.expFamily k).support` for a root
exponential-family node `k`. -/
theorem expRootDist_pos (M : MultivariateLPM F D) {k : V}
    (hk : F.isOrdinal k = false) (hpa : D.inNeighborSet k = ∅)
    {y : ℝ} (hy : y ∈ (F.expFamily k).support) :
    0 < M.expRootDist k y :=
  (M.isProbDensity_expRootDist k hk hpa).pos hy

/-- The per-node conditional distribution $p(X_k = x_k \mid \mathbf{x}_{\mathcal{P}(k)})$ at node
`k` in a multivariate mixed ordinal-exponential LPM `M`. -/
noncomputable def nodeCond (M : MultivariateLPM F D) (k : V) (x : V → ℝ) : ℝ := by
  classical
  exact if F.isOrdinal k = true then
    if D.inNeighborSet k = ∅ then M.ordRootDist k (natCategory (x k))
    else orderedLogitProb (F.numCategories k) (M.ordCutpoints k)
      (linearPredictor D M.weight k x) (natCategory (x k))
  else
    if D.inNeighborSet k = ∅ then M.expRootDist k (x k)
    else (F.expFamily k).condDensity (linearPredictor D M.weight k x) (x k)

/-- Definitional unfolding of `MultivariateLPM.nodeCond`. -/
lemma nodeCond_def (M : MultivariateLPM F D) (k : V) (x : V → ℝ) :
    M.nodeCond k x =
      if F.isOrdinal k = true then
        @ite ℝ (D.inNeighborSet k = ∅) (Classical.propDecidable _)
          (M.ordRootDist k (natCategory (x k)))
          (orderedLogitProb (F.numCategories k) (M.ordCutpoints k)
            (linearPredictor D M.weight k x) (natCategory (x k)))
      else
        @ite ℝ (D.inNeighborSet k = ∅) (Classical.propDecidable _)
          (M.expRootDist k (x k))
          ((F.expFamily k).condDensity (linearPredictor D M.weight k x) (x k)) := rfl

/-- Evaluation of `M.nodeCond k x` at a root ordinal node `k`. -/
theorem nodeCond_of_isOrdinal_of_inNeighborSet_eq_empty (M : MultivariateLPM F D) {k : V}
    (hk : F.isOrdinal k = true) (hpa : D.inNeighborSet k = ∅) (x : V → ℝ) :
    M.nodeCond k x = M.ordRootDist k (natCategory (x k)) := by
  classical dsimp only [nodeCond]; split_ifs; rfl

/-- Evaluation of `M.nodeCond k x` at a non-root ordinal node `k`. -/
theorem nodeCond_of_isOrdinal_of_inNeighborSet_nonempty (M : MultivariateLPM F D) {k : V}
    (hk : F.isOrdinal k = true) (hpa : (D.inNeighborSet k).Nonempty) (x : V → ℝ) :
    M.nodeCond k x = orderedLogitProb (F.numCategories k) (M.ordCutpoints k)
      (linearPredictor D M.weight k x) (natCategory (x k)) := by
  classical
  have hne_emp : D.inNeighborSet k ≠ ∅ := hpa.ne_empty
  dsimp only [nodeCond]; split_ifs; rfl

/-- Evaluation of `M.nodeCond k x` at a root exponential-family node `k`. -/
theorem nodeCond_of_not_isOrdinal_of_inNeighborSet_eq_empty (M : MultivariateLPM F D) {k : V}
    (hk : F.isOrdinal k = false) (hpa : D.inNeighborSet k = ∅) (x : V → ℝ) :
    M.nodeCond k x = M.expRootDist k (x k) := by
  classical
  have hnot_ord : ¬ (F.isOrdinal k = true) := by simp [hk]
  dsimp only [nodeCond]; split_ifs; rfl

/-- Evaluation of `M.nodeCond k x` at a non-root exponential-family node `k`. -/
theorem nodeCond_of_not_isOrdinal_of_inNeighborSet_nonempty (M : MultivariateLPM F D) {k : V}
    (hk : F.isOrdinal k = false) (hpa : (D.inNeighborSet k).Nonempty) (x : V → ℝ) :
    M.nodeCond k x = (F.expFamily k).condDensity (linearPredictor D M.weight k x) (x k) := by
  classical
  have hnot_ord : ¬ (F.isOrdinal k = true) := by simp [hk]
  have hne_emp : D.inNeighborSet k ≠ ∅ := hpa.ne_empty
  dsimp only [nodeCond]; split_ifs; rfl

/-- The node conditional `M.nodeCond k x` depends on `x` only through `x k` and parent values
`x p` for $p \in D.\mathrm{inNeighborSet}\ k$. -/
theorem nodeCond_congr (M : MultivariateLPM F D) (k : V) {x y : V → ℝ}
    (hk : x k = y k) (hpa : ∀ p ∈ D.inNeighborSet k, x p = y p) :
    M.nodeCond k x = M.nodeCond k y := by
  classical dsimp only [nodeCond]; rw [hk, linearPredictor_congr hpa]

/-- Strict positivity of `M.nodeCond k x` whenever $x_k \in F.\mathrm{nodeSupport}\ k$. -/
theorem nodeCond_pos (M : MultivariateLPM F D) (k : V) {x : V → ℝ}
    (hx : x k ∈ F.nodeSupport k) : 0 < M.nodeCond k x := by
  cases hk : F.isOrdinal k
  · rw [F.nodeSupport_of_not_isOrdinal hk] at hx
    rcases Set.eq_empty_or_nonempty (D.inNeighborSet k) with hpa | hpa
    · rw [M.nodeCond_of_not_isOrdinal_of_inNeighborSet_eq_empty hk hpa]
      exact M.expRootDist_pos hk hpa hx
    · rw [M.nodeCond_of_not_isOrdinal_of_inNeighborSet_nonempty hk hpa]
      exact (F.expFamily k).condDensity_pos _ hx
  · have hcat := (F.natCategory_mem_Icc_of_mem_nodeSupport hk hx).1
    rcases Set.eq_empty_or_nonempty (D.inNeighborSet k) with hpa | hpa
    · rw [M.nodeCond_of_isOrdinal_of_inNeighborSet_eq_empty hk hpa]
      exact (M.isCategorical_ordRootDist k hk hpa).pos hcat
    · rw [M.nodeCond_of_isOrdinal_of_inNeighborSet_nonempty hk hpa]
      exact orderedLogitProb_pos (M.isOrdered_ordCutpoints k hk hpa) _ hcat

/-- For an ordinal node `k`, $m \mapsto M.\mathrm{nodeCond}\ k\ (\mathrm{update}\ x\ k\ m)$
is a valid categorical probability distribution on $\{1, \dots, s_k\}$. -/
theorem isCategoricalDist_nodeCond_update [DecidableEq V] (M : MultivariateLPM F D) {k : V}
    (hk : F.isOrdinal k = true) (x : V → ℝ) :
    IsCategoricalDist (F.numCategories k)
      (fun m : ℕ ↦ M.nodeCond k (Function.update x k (m : ℝ))) := by
  have hlin : ∀ m : ℕ, linearPredictor D M.weight k (Function.update x k (m : ℝ)) =
      linearPredictor D M.weight k x := fun m ↦
    linearPredictor_congr fun p hp ↦ Function.update_of_ne
      (M.isAcyclic.isLoopless.ne_of_adj (Digraph.mem_inNeighborSet_iff.mp hp)) _ _
  rcases Set.eq_empty_or_nonempty (D.inNeighborSet k) with hpa | hpa
  · have heq : (fun m : ℕ ↦ M.nodeCond k (Function.update x k (m : ℝ))) = M.ordRootDist k := by
      ext m; rw [M.nodeCond_of_isOrdinal_of_inNeighborSet_eq_empty hk hpa, Function.update_self,
        natCategory_natCast]
    rw [heq]; exact M.isCategorical_ordRootDist k hk hpa
  · have heq : (fun m : ℕ ↦ M.nodeCond k (Function.update x k (m : ℝ))) =
        orderedLogitProb (F.numCategories k) (M.ordCutpoints k)
          (linearPredictor D M.weight k x) := by
      ext m; rw [M.nodeCond_of_isOrdinal_of_inNeighborSet_nonempty hk hpa, hlin m,
        Function.update_self, natCategory_natCast]
    rw [heq]; exact isCategoricalDist_orderedLogitProb (M.isOrdered_ordCutpoints k hk hpa) _

/-- For an ordinal node `k`, summing `M.nodeCond k (Function.update x k (m : ℝ))` over
$m \in \{1, \dots, s_k\}$ equals $1$. -/
theorem sum_nodeCond_update_eq_one [DecidableEq V] (M : MultivariateLPM F D) {k : V}
    (hk : F.isOrdinal k = true) (x : V → ℝ) :
    ∑ m ∈ Finset.Icc 1 (F.numCategories k), M.nodeCond k (Function.update x k (m : ℝ)) = 1 :=
  (M.isCategoricalDist_nodeCond_update hk x).sum_eq_one

/-- The Markov-factorized joint distribution
$p_{\mathcal{V}}(\mathbf{x}) = \prod_{k \in \mathcal{V}} p(X_k = x_k \mid
\mathbf{x}_{\mathcal{P}(k)})$ induced by a multivariate mixed LPM `M`. -/
noncomputable def jointDist (M : MultivariateLPM F D) (x : V → ℝ) : ℝ := ∏ k : V, M.nodeCond k x

/-- Definitional unfolding of `MultivariateLPM.jointDist`. -/
lemma jointDist_def (M : MultivariateLPM F D) (x : V → ℝ) :
    M.jointDist x = ∏ k : V, M.nodeCond k x := rfl

/-- Evaluation of `MultivariateLPM.jointDist`. -/
@[simp, grind =] theorem jointDist_apply (M : MultivariateLPM F D) (x : V → ℝ) :
    M.jointDist x = ∏ k : V, M.nodeCond k x := rfl

/-- Strict positivity of `M.jointDist x` for every $x \in F.\mathrm{jointSupport}$. -/
theorem jointDist_pos (M : MultivariateLPM F D) {x : V → ℝ} (hx : x ∈ F.jointSupport) :
    0 < M.jointDist x := Finset.prod_pos fun k _ ↦ M.nodeCond_pos k (hx k)

/-- Canonical realization of any `M : MultivariateLPM F D` as a `LinearParametricModel` with node
supports `F.nodeSupport`, dominating measures `F.nodeDomMeasure`, and scalar linear-predictor
parameter type `ℝ`. -/
noncomputable def toLinearParametricModel (M : MultivariateLPM F D) :
    LinearParametricModel V (fun _ ↦ ℝ) where
  graph := D
  isAcyclic := M.isAcyclic
  support := F.nodeSupport
  domMeasure := F.nodeDomMeasure
  weight := M.weight
  isWeightedAdj := M.isWeightedAdj
  paramLink _ := id
  condFamily k z := by
    classical
    exact if F.isOrdinal k = true then
      if D.inNeighborSet k = ∅ then ordMassOnReal (F.numCategories k) (M.ordRootDist k)
      else ordMassOnReal (F.numCategories k)
        (orderedLogitProb (F.numCategories k) (M.ordCutpoints k) z)
    else
      if D.inNeighborSet k = ∅ then M.expRootDist k
      else (F.expFamily k).condDensity z
  isProbDensity_condFamily k z := by
    classical
    cases hk : F.isOrdinal k
    · rw [F.nodeSupport_of_not_isOrdinal hk, F.nodeDomMeasure_def, hk]
      rcases Set.eq_empty_or_nonempty (D.inNeighborSet k) with hpa | hpa
      · simp only [Bool.false_eq_true, hpa, ↓reduceIte]
        exact M.isProbDensity_expRootDist k hk hpa
      · have hne_emp : D.inNeighborSet k ≠ ∅ := hpa.ne_empty
        simp only [Bool.false_eq_true, hne_emp, ↓reduceIte]
        exact (F.expFamily k).isProbDensityOn_condDensity z
    · rw [F.nodeSupport_of_isOrdinal hk, F.nodeDomMeasure_def, hk]
      rcases Set.eq_empty_or_nonempty (D.inNeighborSet k) with hpa | hpa
      · simp only [hpa, ↓reduceIte]
        exact isProbDensityOn_ordMassOnReal (M.isCategorical_ordRootDist k hk hpa)
      · have hne_emp : D.inNeighborSet k ≠ ∅ := hpa.ne_empty
        simp only [hne_emp, ↓reduceIte]
        exact isProbDensityOn_ordMassOnReal
          (isCategoricalDist_orderedLogitProb (M.isOrdered_ordCutpoints k hk hpa) z)

/-- The joint support of `M.toLinearParametricModel` coincides with `F.jointSupport`. -/
@[simp] theorem toLinearParametricModel_jointSupport (M : MultivariateLPM F D) :
    M.toLinearParametricModel.jointSupport = F.jointSupport := rfl

/-- On `F.jointSupport`, the Markov-factorized joint distribution of `M.toLinearParametricModel`
coincides with `M.jointDist`. -/
theorem toLinearParametricModel_jointDist (M : MultivariateLPM F D) {x : V → ℝ}
    (hx : x ∈ F.jointSupport) :
    M.toLinearParametricModel.jointDist x = M.jointDist x := by
  classical
  rw [LinearParametricModel.jointDist_def, M.jointDist_def]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [LinearParametricModel.nodeCond_apply]
  dsimp only [toLinearParametricModel, id_eq]
  cases hk : F.isOrdinal k
  · rcases Set.eq_empty_or_nonempty (D.inNeighborSet k) with hpa | hpa
    · rw [M.nodeCond_of_not_isOrdinal_of_inNeighborSet_eq_empty hk hpa]
      simp [hpa]
    · have hne_emp : D.inNeighborSet k ≠ ∅ := hpa.ne_empty
      rw [M.nodeCond_of_not_isOrdinal_of_inNeighborSet_nonempty hk hpa]
      simp [hne_emp]
  · obtain ⟨hcat, hcast⟩ := F.natCategory_mem_Icc_of_mem_nodeSupport hk (hx k)
    rcases Set.eq_empty_or_nonempty (D.inNeighborSet k) with hpa | hpa
    · rw [M.nodeCond_of_isOrdinal_of_inNeighborSet_eq_empty hk hpa]
      simp only [hpa, ↓reduceIte]
      rw [← hcast, ordMassOnReal_natCast _ hcat, natCategory_natCast]
    · have hne_emp : D.inNeighborSet k ≠ ∅ := hpa.ne_empty
      rw [M.nodeCond_of_isOrdinal_of_inNeighborSet_nonempty hk hpa]
      simp only [hne_emp, ↓reduceIte]
      rw [← hcast, ordMassOnReal_natCast _ hcat, natCategory_natCast]

end MultivariateLPM

/-- The class $\mathcal{M}(\mathcal{G})$ of joint distributions on `F.jointSupport` induced by
multivariate mixed ordinal-exponential LPMs on `D`. -/
def multivariateModelSet [Fintype V] (F : MultivariateNodeFamily V) (D : Digraph V) :
    Set ((V → ℝ) → ℝ) :=
  {P | ∃ M : MultivariateLPM F D, ∀ x ∈ F.jointSupport, P x = M.jointDist x}

/-- Definitional unfolding of `multivariateModelSet`. -/
lemma multivariateModelSet_def [Fintype V] (F : MultivariateNodeFamily V) (D : Digraph V) :
    multivariateModelSet F D =
      {P | ∃ M : MultivariateLPM F D, ∀ x ∈ F.jointSupport, P x = M.jointDist x} := rfl

/-- Membership characterization for `multivariateModelSet`. -/
@[simp, grind =] theorem mem_multivariateModelSet_iff [Fintype V] {F : MultivariateNodeFamily V}
    {D : Digraph V} {P : (V → ℝ) → ℝ} :
    P ∈ multivariateModelSet F D ↔
      ∃ M : MultivariateLPM F D, ∀ x ∈ F.jointSupport, P x = M.jointDist x := .rfl

/-- Every `M : MultivariateLPM F D` has `M.jointDist ∈ multivariateModelSet F D`. -/
theorem MultivariateLPM.jointDist_mem_multivariateModelSet [Fintype V]
    {F : MultivariateNodeFamily V} {D : Digraph V} (M : MultivariateLPM F D) :
    M.jointDist ∈ multivariateModelSet F D := ⟨M, fun _ _ ↦ rfl⟩

end MultivariateLPMSpec

/-! ### 2. Multivariate Edge Direction Identifiability and Two-Node Reduction -/

section MultivariateEdgeIdentifiability
variable {V : Type*} [Fintype V]

/-- Distributional identifiability between two directed graph structures `D₁` and `D₂` under the
node family specification `F`: no joint distribution $P \in \mathcal{M}(D_1)$ coincides on
`F.jointSupport` with any joint distribution $Q \in \mathcal{M}(D_2)$. -/
def IsMultivariateEdgeIdentifiable (F : MultivariateNodeFamily V) (D₁ D₂ : Digraph V) : Prop :=
  ∀ P ∈ multivariateModelSet F D₁, ∀ Q ∈ multivariateModelSet F D₂,
    ¬ (∀ x ∈ F.jointSupport, P x = Q x)

/-- Definitional unfolding of `IsMultivariateEdgeIdentifiable`. -/
lemma isMultivariateEdgeIdentifiable_def (F : MultivariateNodeFamily V) (D₁ D₂ : Digraph V) :
    IsMultivariateEdgeIdentifiable F D₁ D₂ =
      (∀ P ∈ multivariateModelSet F D₁, ∀ Q ∈ multivariateModelSet F D₂,
        ¬ (∀ x ∈ F.jointSupport, P x = Q x)) := rfl

/-- Characterization of `IsMultivariateEdgeIdentifiable`. -/
@[simp, grind =] theorem isMultivariateEdgeIdentifiable_iff {F : MultivariateNodeFamily V}
    {D₁ D₂ : Digraph V} :
    IsMultivariateEdgeIdentifiable F D₁ D₂ ↔
      ∀ P ∈ multivariateModelSet F D₁, ∀ Q ∈ multivariateModelSet F D₂,
        ¬ (∀ x ∈ F.jointSupport, P x = Q x) := .rfl

/-- Symmetry of `IsMultivariateEdgeIdentifiable` in `D₁` and `D₂`. -/
theorem IsMultivariateEdgeIdentifiable.symm {F : MultivariateNodeFamily V} {D₁ D₂ : Digraph V}
    (h : IsMultivariateEdgeIdentifiable F D₁ D₂) : IsMultivariateEdgeIdentifiable F D₂ D₁ :=
  fun Q hQ P hP hQP ↦ h P hP Q hQ fun x hx ↦ (hQP x hx).symm

/-- Model-level characterization of `IsMultivariateEdgeIdentifiable F D₁ D₂`: no
`M₁ : MultivariateLPM F D₁` and `M₂ : MultivariateLPM F D₂` induce identical joint distributions
on `F.jointSupport`. -/
theorem isMultivariateEdgeIdentifiable_iff_forall_lpm {F : MultivariateNodeFamily V}
    {D₁ D₂ : Digraph V} :
    IsMultivariateEdgeIdentifiable F D₁ D₂ ↔
      ∀ (M₁ : MultivariateLPM F D₁) (M₂ : MultivariateLPM F D₂),
        ¬ (∀ x ∈ F.jointSupport, M₁.jointDist x = M₂.jointDist x) := by
  refine ⟨fun h M₁ M₂ hJ ↦ h M₁.jointDist M₁.jointDist_mem_multivariateModelSet
    M₂.jointDist M₂.jointDist_mem_multivariateModelSet hJ, ?_⟩
  rintro h P ⟨M₁, hM₁⟩ Q ⟨M₂, hM₂⟩ hPQ
  exact h M₁ M₂ fun x hx ↦ (hM₁ x hx).symm.trans ((hPQ x hx).trans (hM₂ x hx))

/-- The canonical two-node forward DAG $0 \to 1$ on `Fin 2`. -/
def bivarForwardDAGFin2 : Digraph (Fin 2) where
  Adj u v := u = 0 ∧ v = 1

/-- Decidability of adjacency in `bivarForwardDAGFin2`. -/
instance instDecidableRelBivarForwardDAGFin2Adj : DecidableRel bivarForwardDAGFin2.Adj :=
  fun u v ↦ by change Decidable (u = 0 ∧ v = 1); infer_instance

/-- Acyclicity of `bivarForwardDAGFin2`. -/
theorem isAcyclic_bivarForwardDAGFin2 : bivarForwardDAGFin2.IsAcyclic :=
  Digraph.isAcyclic_iff_exists_equiv_fin.mpr ⟨Equiv.refl (Fin 2), by decide⟩

/-- Acyclicity of the reversed two-node DAG `bivarForwardDAGFin2.reverseArc 0 1` ($1 \to 0$). -/
theorem isAcyclic_reverseArc_bivarForwardDAGFin2 :
    (bivarForwardDAGFin2.reverseArc 0 1).IsAcyclic :=
  Digraph.isAcyclic_iff_exists_equiv_fin.mpr ⟨Equiv.swap (0 : Fin 2) 1, by
    intro u v huv
    rw [Digraph.reverseArc_adj] at huv
    revert u v huv; decide⟩

/-- Two-node `MultivariateNodeFamily` on `Fin 2` in which node `0` is an $s$-category ordinal node
and node `1` follows `E : OneParamExpFamily`. -/
def bivarNodeFamily (s : ℕ) (hs : 2 ≤ s) (E : OneParamExpFamily) :
    MultivariateNodeFamily (Fin 2) where
  isOrdinal := ![true, false]
  numCategories := ![s, 2]
  two_le_numCategories k hk := by fin_cases k <;> [exact hs; simp at hk]
  expFamily _ := E

/-- Exact equivalence of `IsMultivariateEdgeIdentifiable` and `IsBivarIdentifiable` on the
two-node graph $0 \to 1$ versus $1 \to 0$ on `Fin 2`. -/
theorem isMultivariateEdgeIdentifiable_fin2_iff_isBivarIdentifiable
    {s : ℕ} (hs : 2 ≤ s) (E : OneParamExpFamily) :
    IsMultivariateEdgeIdentifiable (bivarNodeFamily s hs E)
      bivarForwardDAGFin2 (bivarForwardDAGFin2.reverseArc 0 1) ↔
    IsBivarIdentifiable s E.support (forwardModelSet s E)
      (reverseModelSet s E.support E.domMeasure) := by
  let F := bivarNodeFamily s hs E
  let D₁ := bivarForwardDAGFin2
  let D₂ := bivarForwardDAGFin2.reverseArc 0 1
  have hadj₁ : D₁.Adj 0 1 := ⟨rfl, rfl⟩
  have hadj₂ : D₂.Adj 1 0 := (D₁.reverseArc_adj_right_left 0 1).mpr hadj₁
  have hpa₁_0 : D₁.inNeighborSet 0 = ∅ := by
    ext k; simp only [Digraph.mem_inNeighborSet_iff, Set.mem_empty_iff_false, iff_false]
    intro h; exact Fin.zero_ne_one h.2
  have hpa₁_1 : D₁.inNeighborSet 1 = {0} := by
    ext k; simp only [Digraph.mem_inNeighborSet_iff, Set.mem_singleton_iff]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, rfl⟩⟩
  have hpa₂_1 : D₂.inNeighborSet 1 = ∅ := by
    ext k; simp only [Digraph.mem_inNeighborSet_iff, Set.mem_empty_iff_false, iff_false]
    rw [Digraph.reverseArc_adj]
    rintro (⟨_, hk⟩ | ⟨hnot, hk⟩)
    · exact Fin.zero_ne_one hk.1.symm
    · exact hnot (.inl ⟨hk.1, rfl⟩)
  have hpa₂_0 : D₂.inNeighborSet 0 = {1} := by
    ext k; simp only [Digraph.mem_inNeighborSet_iff, Set.mem_singleton_iff]
    refine ⟨fun hk ↦ ?_, fun h ↦ h ▸ hadj₂⟩
    rw [Digraph.reverseArc_adj] at hk
    rcases hk with ⟨⟨_, h⟩ | ⟨hk1, _⟩, _⟩ | ⟨_, hk1⟩
    · exact (Fin.zero_ne_one h).elim
    · exact hk1
    · exact (Fin.zero_ne_one hk1.2).elim
  have hord0 : F.isOrdinal 0 = true := rfl
  have hord1 : F.isOrdinal 1 = false := rfl
  rw [isMultivariateEdgeIdentifiable_iff_forall_lpm]
  constructor
  · intro hmv P ⟨Mfwd, hP⟩ Q ⟨Mrev, hQ⟩ hPQ
    let W₁ : Fin 2 → Fin 2 → ℝ := fun u v ↦ if u = 0 ∧ v = 1 then Mfwd.weight else 0
    have hW₁ : IsWeightedAdjMatrix D₁ W₁ := fun u v ↦ by
      dsimp only [W₁, D₁, bivarForwardDAGFin2]
      split_ifs with h
      · exact ⟨fun hn ↦ (hn h).elim, fun _ ↦ Mfwd.weight_ne_zero⟩
      · exact ⟨fun _ ↦ rfl, fun hy ↦ (h hy).elim⟩
    let W₂ : Fin 2 → Fin 2 → ℝ := fun u v ↦ if u = 1 ∧ v = 0 then Mrev.weight else 0
    have hW₂ : IsWeightedAdjMatrix D₂ W₂ := fun u v ↦ by
      dsimp only [W₂]
      split_ifs with h
      · rcases h with ⟨rfl, rfl⟩
        exact ⟨fun hn ↦ (hn hadj₂).elim, fun _ ↦ Mrev.weight_ne_zero⟩
      · refine ⟨fun _ ↦ rfl, fun hy ↦ (h ?_).elim⟩
        rw [Digraph.reverseArc_adj] at hy
        rcases hy with ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, hy'⟩ | ⟨hnot, hy'⟩
        · exact (Fin.zero_ne_one hy'.2).elim
        · exact ⟨rfl, rfl⟩
        · exact (hnot (.inl hy')).elim
    let M₁ : MultivariateLPM F D₁ :=
      { isAcyclic := isAcyclic_bivarForwardDAGFin2
        weight := W₁
        isWeightedAdj := hW₁
        ordRootDist := fun _ ↦ Mfwd.marginalX
        isCategorical_ordRootDist := fun k hk _ ↦ by
          fin_cases k <;> [exact Mfwd.isCategorical_marginalX; simp [F, bivarNodeFamily] at hk]
        ordCutpoints := fun _ m ↦ (m : ℝ)
        isOrdered_ordCutpoints := fun k hk hne ↦ by
          fin_cases k
          · simp only [Fin.zero_eta] at hne; rw [hpa₁_0] at hne
            exact (Set.not_nonempty_empty hne).elim
          · simp [F, bivarNodeFamily] at hk
        expRootDist := fun _ ↦ E.condDensity 0
        isProbDensity_expRootDist := fun _ _ _ ↦ E.isProbDensityOn_condDensity 0 }
    let M₂ : MultivariateLPM F D₂ :=
      { isAcyclic := isAcyclic_reverseArc_bivarForwardDAGFin2
        weight := W₂
        isWeightedAdj := hW₂
        ordRootDist := fun _ _ ↦ 1 / 2
        isCategorical_ordRootDist := fun k hk h0 ↦ by
          fin_cases k
          · simp only [Fin.zero_eta] at h0; rw [hpa₂_0] at h0
            exact (Set.singleton_ne_empty (1 : Fin 2) h0).elim
          · simp [F, bivarNodeFamily] at hk
        ordCutpoints := fun _ ↦ Mrev.cutpoints
        isOrdered_ordCutpoints := fun k hk _ ↦ by
          fin_cases k <;> [exact Mrev.isOrdered_cutpoints; simp [F, bivarNodeFamily] at hk]
        expRootDist := fun _ ↦ Mrev.marginalY
        isProbDensity_expRootDist := fun _ _ _ ↦ Mrev.isProbDensity_marginalY }
    refine hmv M₁ M₂ fun x hx ↦ ?_
    obtain ⟨hu_mem, hu_cast⟩ := F.natCategory_mem_Icc_of_mem_nodeSupport hord0 (hx 0)
    have hy_mem : x 1 ∈ E.support := by
      have hx1 := hx 1; rwa [F.nodeSupport_of_not_isOrdinal hord1] at hx1
    have h1 : M₁.jointDist x = Mfwd.jointDist (natCategory (x 0)) (x 1) := by
      rw [M₁.jointDist_def, Fin.prod_univ_two,
        M₁.nodeCond_of_isOrdinal_of_inNeighborSet_eq_empty hord0 hpa₁_0,
        M₁.nodeCond_of_not_isOrdinal_of_inNeighborSet_nonempty hord1 (by rw [hpa₁_1]; simp),
        linearPredictor_eq_single_of_inNeighborSet_eq_singleton W₁ hpa₁_1 x]
      dsimp only [M₁, W₁, F, bivarNodeFamily]
      rw [ite_eq_left ⟨rfl, rfl⟩, ← hu_cast, natCategory_natCast, ← Mfwd.condY_def,
        ← Mfwd.jointDist_def]
    have h2 : M₂.jointDist x = Mrev.jointDist (natCategory (x 0)) (x 1) := by
      rw [M₂.jointDist_def, Fin.prod_univ_two,
        M₂.nodeCond_of_isOrdinal_of_inNeighborSet_nonempty hord0 (by rw [hpa₂_0]; simp),
        M₂.nodeCond_of_not_isOrdinal_of_inNeighborSet_eq_empty hord1 hpa₂_1,
        linearPredictor_eq_single_of_inNeighborSet_eq_singleton W₂ hpa₂_0 x]
      dsimp only [M₂, W₂, F, bivarNodeFamily]
      rw [Matrix.cons_val_zero, ite_eq_left ⟨rfl, rfl⟩, ← orderedLogitCondProb_def,
        ← Mrev.condX_def, mul_comm, ← Mrev.jointDist_def]
    rw [h1, h2, ← hP _ hu_mem _ hy_mem, ← hQ _ hu_mem _ hy_mem]
    exact hPQ _ hu_mem _ hy_mem
  · intro hbiv M₁ M₂ hJ
    let Mfwd : ForwardBivarModel s E :=
      { marginalX := M₁.ordRootDist 0
        isCategorical_marginalX := M₁.isCategorical_ordRootDist 0 hord0 hpa₁_0
        weight := M₁.weight 0 1
        weight_ne_zero := M₁.isWeightedAdj.ne_zero_of_adj hadj₁ }
    let Mrev : ReverseBivarModel s E.support E.domMeasure :=
      { marginalY := M₂.expRootDist 1
        isProbDensity_marginalY := M₂.isProbDensity_expRootDist 1 hord1 hpa₂_1
        cutpoints := M₂.ordCutpoints 0
        isOrdered_cutpoints := M₂.isOrdered_ordCutpoints 0 hord0 (by rw [hpa₂_0]; simp)
        weight := M₂.weight 1 0
        weight_ne_zero := M₂.isWeightedAdj.ne_zero_of_adj hadj₂ }
    refine hbiv Mfwd.jointDist Mfwd.jointDist_mem_forwardModelSet
      Mrev.jointDist Mrev.jointDist_mem_reverseModelSet fun u hu y hy ↦ ?_
    let x : Fin 2 → ℝ := ![(u : ℝ), y]
    have hx : x ∈ F.jointSupport := by
      intro k; fin_cases k
      · simp only [Fin.zero_eta, x, Matrix.cons_val_zero]
        exact F.natCast_mem_nodeSupport_of_isOrdinal hord0 hu
      · simp only [Fin.mk_one, x, Matrix.cons_val_one]
        rwa [F.nodeSupport_of_not_isOrdinal hord1]
    have hJx := hJ x hx
    rw [M₁.jointDist_def, M₂.jointDist_def, Fin.prod_univ_two, Fin.prod_univ_two,
      M₁.nodeCond_of_isOrdinal_of_inNeighborSet_eq_empty hord0 hpa₁_0,
      M₁.nodeCond_of_not_isOrdinal_of_inNeighborSet_nonempty hord1 (by rw [hpa₁_1]; simp),
      M₂.nodeCond_of_isOrdinal_of_inNeighborSet_nonempty hord0 (by rw [hpa₂_0]; simp),
      M₂.nodeCond_of_not_isOrdinal_of_inNeighborSet_eq_empty hord1 hpa₂_1,
      linearPredictor_eq_single_of_inNeighborSet_eq_singleton M₁.weight hpa₁_1 x,
      linearPredictor_eq_single_of_inNeighborSet_eq_singleton M₂.weight hpa₂_0 x] at hJx
    dsimp only [x, F, bivarNodeFamily] at hJx
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, natCategory_natCast] at hJx
    rw [Mfwd.jointDist_def, Mfwd.condY_def, Mrev.jointDist_def, Mrev.condX_def,
      orderedLogitCondProb_def]
    dsimp only [Mfwd, Mrev]
    linarith

end MultivariateEdgeIdentifiability

/-! ### 3. Single-Edge Distributional Identifiability in General $d$-Node Causal DAGs -/

section SingleEdgeMultivariateIdentifiability
variable {V : Type*}

/-- Shifting a strictly monotone link function $\eta$ by an additive offset $g \in \mathbb{R}$
($t \mapsto \eta(t + g)$) preserves `IsStrictlyMonotoneLink`. -/
theorem IsStrictlyMonotoneLink.comp_add_right {η : ℝ → ℝ} (hη : IsStrictlyMonotoneLink η)
    (g : ℝ) : IsStrictlyMonotoneLink (fun t ↦ η (t + g)) := by
  rcases hη with hmono | hanti
  · exact .inl fun _ _ hab ↦ hmono (by linarith)
  · exact .inr fun _ _ hab ↦ hanti (by linarith)

/-- The regular one-parameter exponential-family distribution obtained from `E : OneParamExpFamily`
by shifting its link function by $g_{\mathcal{B}} \in \mathbb{R}$:
$\tilde{\eta}(t) = \eta(t + g_{\mathcal{B}})$. -/
def shiftedExpFamily (E : OneParamExpFamily) (g : ℝ) : OneParamExpFamily where
  support := E.support
  measurableSet_support := E.measurableSet_support
  domMeasure := E.domMeasure
  baseMeasure := E.baseMeasure
  measurable_baseMeasure := E.measurable_baseMeasure
  baseMeasure_pos := E.baseMeasure_pos
  suffStat := E.suffStat
  measurable_suffStat := E.measurable_suffStat
  suffStat_nonconst := E.suffStat_nonconst
  link t := E.link (t + g)
  isStrictlyMonotone_link := E.isStrictlyMonotone_link.comp_add_right g
  logPartition := E.logPartition
  lintegral_condDensity_eq_one z := E.lintegral_condDensity_eq_one (z + g)

/-- Support of `shiftedExpFamily E g` equals `E.support`. -/
@[simp] theorem shiftedExpFamily_support (E : OneParamExpFamily) (g : ℝ) :
    (shiftedExpFamily E g).support = E.support := rfl

/-- Conditional density of `shiftedExpFamily E g` at linear predictor $t$ equals
`E.condDensity (t + g) y`. -/
@[grind =] theorem shiftedExpFamily_condDensity (E : OneParamExpFamily) (g t y : ℝ) :
    (shiftedExpFamily E g).condDensity t y = E.condDensity (t + g) y := rfl

/-- The cutpoint sequence $\tilde{\gamma}_k = \gamma_k - h_{\mathcal{A}}$ shifted by a parent
linear-predictor contribution $h_{\mathcal{A}} \in \mathbb{R}$. -/
def shiftedCutpoints (γ : ℕ → ℝ) (h : ℝ) (k : ℕ) : ℝ := γ k - h

/-- Definitional unfolding of `shiftedCutpoints`. -/
lemma shiftedCutpoints_def (γ : ℕ → ℝ) (h : ℝ) (k : ℕ) :
    shiftedCutpoints γ h k = γ k - h := rfl

/-- Shifting strictly ordered cutpoints $\gamma$ by $-h$ preserves `IsOrderedCutpoints`. -/
theorem IsOrderedCutpoints.shiftedCutpoints {s : ℕ} {γ : ℕ → ℝ} (hγ : IsOrderedCutpoints s γ)
    (h : ℝ) : IsOrderedCutpoints s (shiftedCutpoints γ h) :=
  ⟨hγ.two_le, fun _ ha _ hb hab ↦ sub_lt_sub_right (hγ.strictMonoOn ha hb hab) h⟩

/-- Cumulative probability under `shiftedCutpoints γ h` at linear predictor $z$ equals
`ordinalCumProb s γ (z + h)`. -/
@[simp] theorem ordinalCumProb_shiftedCutpoints (s : ℕ) (γ : ℕ → ℝ) (h z : ℝ) (k : ℕ) :
    ordinalCumProb s (shiftedCutpoints γ h) z k = ordinalCumProb s γ (z + h) k := by
  rw [ordinalCumProb_def, ordinalCumProb_def, shiftedCutpoints_def]
  split_ifs with hk0 hks
  · rfl
  · congr 1; ring
  · rfl

/-- Category probability under `shiftedCutpoints γ h` at linear predictor $z$ equals
`orderedLogitProb s γ (z + h)`. -/
@[simp] theorem orderedLogitProb_shiftedCutpoints (s : ℕ) (γ : ℕ → ℝ) (h z : ℝ) (x : ℕ) :
    orderedLogitProb s (shiftedCutpoints γ h) z x = orderedLogitProb s γ (z + h) x := by
  rw [orderedLogitProb_def, orderedLogitProb_def,
    ordinalCumProb_shiftedCutpoints, ordinalCumProb_shiftedCutpoints]

/-- Conditional probability `orderedLogitCondProb` under `shiftedCutpoints γ h` with weight $v$ and
observation $y$ equals `orderedLogitProb s γ (v * y + h)`. -/
theorem orderedLogitCondProb_shiftedCutpoints (s : ℕ) (γ : ℕ → ℝ) (h v y : ℝ) (x : ℕ) :
    orderedLogitCondProb s (shiftedCutpoints γ h) v y x = orderedLogitProb s γ (v * y + h) x :=
  orderedLogitProb_shiftedCutpoints s γ h (v * y) x

/-- Bivariate proportionality obstruction: when $3 \le s$, `IsOrderedCutpoints s γ`, $w \ne 0$,
$v \ne 0$, and $E.\mathrm{support}$ contains at least three distinct points, no positive weights
$d : \mathbb{N} \to \mathbb{R}$ on $\{1, \dots, s\}$ and $c : \mathbb{R} \to \mathbb{R}$ on
$E.\mathrm{support}$ can satisfy
$d(u) \cdot E.\mathrm{condDensity}(w u, y) = c(y) \cdot \mathrm{orderedLogitCondProb}(s, \gamma, v,
y, u)$ for all $u \in \{1, \dots, s\}$ and $y \in E.\mathrm{support}$. -/
theorem not_bivar_proportional_of_three_le {s : ℕ} {E : OneParamExpFamily} {γ : ℕ → ℝ}
    {w v : ℝ} (hs : 3 ≤ s) (hγ : IsOrderedCutpoints s γ) (hw : w ≠ 0) (hv : v ≠ 0)
    (hY : ∃ y₁ ∈ E.support, ∃ y₂ ∈ E.support, ∃ y₃ ∈ E.support,
      y₁ ≠ y₂ ∧ y₁ ≠ y₃ ∧ y₂ ≠ y₃)
    {d : ℕ → ℝ} (hd : ∀ u ∈ Finset.Icc 1 s, 0 < d u)
    {c : ℝ → ℝ}
    (heq : ∀ u ∈ Finset.Icc 1 s, ∀ y ∈ E.support,
      d u * E.condDensity (w * (u : ℝ)) y = c y * orderedLogitCondProb s γ v y u) : False := by
  let Sd : ℝ := ∑ u ∈ Finset.Icc 1 s, d u
  have hSd : 0 < Sd :=
    Finset.sum_pos (fun u hu ↦ hd u hu) ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
  have hπ : IsCategoricalDist s (fun u ↦ d u / Sd) := by
    refine ⟨by omega, fun u hu ↦ div_pos (hd u hu) hSd, ?_⟩
    simp only [div_eq_mul_inv, ← Finset.sum_mul]; exact mul_inv_cancel₀ hSd.ne'
  let Mfwd : ForwardBivarModel s E := ⟨fun u ↦ d u / Sd, hπ, w, hw⟩
  let Mrev : ReverseBivarModel s E.support E.domMeasure :=
    ⟨Mfwd.marginalY, Mfwd.isProbDensityOn_marginalY, γ, hγ, v, hv⟩
  have hmar : ∀ y ∈ E.support, Mfwd.marginalY y = c y / Sd := by
    intro y hy
    rw [Mfwd.marginalY_def]
    have hsum :
        ∑ u ∈ Finset.Icc 1 s, Mfwd.jointDist u y =
          ∑ u ∈ Finset.Icc 1 s, (c y / Sd) * orderedLogitCondProb s γ v y u := by
      refine Finset.sum_congr rfl fun u hu ↦ ?_
      rw [Mfwd.jointDist_def, Mfwd.condY_def]
      dsimp only [Mfwd]
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, heq u hu y hy]
    rw [hsum, ← Finset.mul_sum, sum_orderedLogitCondProb (by omega) γ v y, mul_one]
  have hJ : ∀ u ∈ Finset.Icc 1 s, ∀ y ∈ E.support, Mfwd.jointDist u y = Mrev.jointDist u y := by
    intro u hu y hy
    rw [Mfwd.jointDist_def, Mfwd.condY_def, Mrev.jointDist_def, Mrev.condX_def]
    dsimp only [Mfwd, Mrev]
    rw [hmar y hy, div_mul_eq_mul_div, div_mul_eq_mul_div, heq u hu y hy]
  exact isBivarIdentifiable_orderedLogit_expFamily hs hY
    Mfwd.jointDist Mfwd.jointDist_mem_forwardModelSet
    Mrev.jointDist Mrev.jointDist_mem_reverseModelSet hJ

/-- If two exponential-family conditional densities `E.condDensity z₁` and `E.condDensity z₂` are
proportional on `E.support` with positive proportionality constant $c > 0$, then their natural
parameters coincide (`E.link z₁ = E.link z₂`), the densities are equal everywhere, and $c = 1$. -/
theorem expFamily_condDensity_eq_of_proportional (E : OneParamExpFamily) {z₁ z₂ c : ℝ}
    (hc : 0 < c) (hprop : ∀ y ∈ E.support, E.condDensity z₁ y = c * E.condDensity z₂ y) :
    E.link z₁ = E.link z₂ ∧ (∀ y : ℝ, E.condDensity z₁ y = E.condDensity z₂ y) ∧ c = 1 := by
  rcases E.suffStat_nonconst with ⟨y₁, hy₁, y₂, hy₂, hTne⟩
  have h1 := hprop y₁ hy₁; have h2 := hprop y₂ hy₂
  have hpos1 : 0 < E.condDensity z₂ y₁ := E.condDensity_pos z₂ hy₁
  have hH1 : 0 < E.baseMeasure y₁ := E.baseMeasure_pos y₁ hy₁
  have hH2 : 0 < E.baseMeasure y₂ := E.baseMeasure_pos y₂ hy₂
  have hrat : E.condDensity z₁ y₁ / E.condDensity z₁ y₂ =
      E.condDensity z₂ y₁ / E.condDensity z₂ y₂ := by rw [h1, h2, mul_div_mul_left _ _ hc.ne']
  have hexp_rat : ∀ z : ℝ, E.condDensity z y₁ / E.condDensity z y₂ =
      (E.baseMeasure y₁ / E.baseMeasure y₂) *
        Real.exp (E.link z * (E.suffStat y₁ - E.suffStat y₂)) := fun z ↦ by
    rw [E.condDensity_def, E.condDensity_def, mul_div_mul_comm, ← Real.exp_sub]; congr 2; ring
  rw [hexp_rat z₁, hexp_rat z₂] at hrat
  have hexp_eq := mul_left_cancel₀ (div_pos hH1 hH2).ne' hrat
  have hlink_eq : E.link z₁ = E.link z₂ :=
    mul_right_cancel₀ (sub_ne_zero.mpr hTne) (Real.exp_injective hexp_eq)
  have hcond_eq : ∀ y : ℝ, E.condDensity z₁ y = E.condDensity z₂ y := fun y ↦ by
    rw [E.condDensity_def, E.condDensity_def, hlink_eq]
  have hc1 : c = 1 := by
    rw [hcond_eq y₁] at h1
    exact mul_right_cancel₀ hpos1.ne' (h1.symm.trans (one_mul _).symm)
  exact ⟨hlink_eq, hcond_eq, hc1⟩

/-- Away from `{i, j}`, `(D.reverseArc i j).inNeighborSet w` coincides with `D.inNeighborSet w`. -/
theorem inNeighborSet_reverseArc_of_ne {D : Digraph V} {i j w : V}
    (hwi : w ≠ i) (hwj : w ≠ j) :
    (D.reverseArc i j).inNeighborSet w = D.inNeighborSet w := by
  ext p; simp only [Digraph.mem_inNeighborSet_iff, Digraph.reverseArc_adj]
  have hnot : ¬ ((p = i ∧ w = j) ∨ (p = j ∧ w = i)) := by
    rintro (⟨_, rfl⟩ | ⟨_, rfl⟩) <;> contradiction
  simp [hnot]

/-- Single-sink peeling step for two LPMs `M₁ : MultivariateLPM F D₁` and
`M₂ : MultivariateLPM F (D₁.reverseArc i j)`: if the partial conditional products over `S` are
proportional by a positive constant $c > 0$ on configurations agreeing with $x_0$ outside $S$, and
$w \in S \setminus \{i, j\}$ has no outgoing arcs in $D_1$ to any vertex of $S$, then the partial
conditional products over $S \setminus \{w\}$ are proportional by a positive constant $c' > 0$ on
configurations agreeing with $x_0$ outside $S \setminus \{w\}$. -/
private lemma peel_sink_prod_nodeCond [Fintype V] {F : MultivariateNodeFamily V}
    {D₁ : Digraph V} {i j : V} (M₁ : MultivariateLPM F D₁)
    (M₂ : MultivariateLPM F (D₁.reverseArc i j)) {x₀ : V → ℝ}
    {S : Set V} [Fintype S] {w : V} (hwS : w ∈ S) (hwi : w ≠ i) (hwj : w ≠ j)
    (hsink : ∀ m ∈ S, ¬ D₁.Adj w m) {c : ℝ} (hc : 0 < c)
    (hprod : ∀ x ∈ F.jointSupport, (∀ k ∉ S, x k = x₀ k) →
      ∏ k ∈ S.toFinset, M₁.nodeCond k x = c * ∏ k ∈ S.toFinset, M₂.nodeCond k x) :
    ∃ c' > 0, ∀ x ∈ F.jointSupport, (∀ k ∉ S \ {w}, x k = x₀ k) →
      ∀ [Fintype ↑(S \ {w})],
        ∏ k ∈ (S \ {w}).toFinset, M₁.nodeCond k x =
          c' * ∏ k ∈ (S \ {w}).toFinset, M₂.nodeCond k x := by
  classical
  have hsink₂ : ∀ m ∈ S, ¬ (D₁.reverseArc i j).Adj w m := by
    intro m hm hadj; rw [Digraph.reverseArc_adj] at hadj
    rcases hadj with ⟨⟨rfl, _⟩ | ⟨rfl, _⟩, _⟩ | ⟨_, hadj₁⟩
    · exact hwi rfl
    · exact hwj rfl
    · exact hsink m hm hadj₁
  have hpa_w : (D₁.reverseArc i j).inNeighborSet w = D₁.inNeighborSet w :=
    inNeighborSet_reverseArc_of_ne hwi hwj
  have herase_eq : ∀ [Fintype ↑(S \ {w})], (S \ {w}).toFinset = S.toFinset.erase w := by
    intro _; ext k; simp [and_comm]
  have hw_mem_fin : w ∈ S.toFinset := Set.mem_toFinset.mpr hwS
  have hrest_indep : ∀ (x : V → ℝ) (v : ℝ),
      (∏ k ∈ S.toFinset.erase w, M₁.nodeCond k (Function.update x w v) =
        ∏ k ∈ S.toFinset.erase w, M₁.nodeCond k x) ∧
      (∏ k ∈ S.toFinset.erase w, M₂.nodeCond k (Function.update x w v) =
        ∏ k ∈ S.toFinset.erase w, M₂.nodeCond k x) := fun x v ↦ by
    refine ⟨Finset.prod_congr rfl fun k hk ↦ ?_, Finset.prod_congr rfl fun k hk ↦ ?_⟩
    · rcases Finset.mem_erase.mp hk with ⟨hkw, hkS⟩
      refine M₁.nodeCond_congr k (Function.update_of_ne hkw _ _) fun p hp ↦
        Function.update_of_ne ?_ _ _
      rintro rfl; exact hsink k (Set.mem_toFinset.mp hkS) (Digraph.mem_inNeighborSet_iff.mp hp)
    · rcases Finset.mem_erase.mp hk with ⟨hkw, hkS⟩
      refine M₂.nodeCond_congr k (Function.update_of_ne hkw _ _) fun p hp ↦
        Function.update_of_ne ?_ _ _
      rintro rfl; exact hsink₂ k (Set.mem_toFinset.mp hkS) (Digraph.mem_inNeighborSet_iff.mp hp)
  rcases Set.eq_empty_or_nonempty (D₁.inNeighborSet w) with hpa_emp | hpa_ne
  · have hpa₂_emp : (D₁.reverseArc i j).inNeighborSet w = ∅ := hpa_w.trans hpa_emp
    obtain ⟨v₀, hv₀⟩ := F.nonempty_nodeSupport w
    let z₀ : V → ℝ := Function.update x₀ w v₀
    have hz₀w : z₀ w ∈ F.nodeSupport w := by simpa [z₀] using hv₀
    have hM₁_pos : 0 < M₁.nodeCond w z₀ := M₁.nodeCond_pos w hz₀w
    have hM₂_pos : 0 < M₂.nodeCond w z₀ := M₂.nodeCond_pos w hz₀w
    refine ⟨c * (M₂.nodeCond w z₀ / M₁.nodeCond w z₀), mul_pos hc (div_pos hM₂_pos hM₁_pos),
      fun x hx hx_out _ ↦ ?_⟩
    rw [herase_eq]
    have hxv₀_out : ∀ k ∉ S, Function.update x w v₀ k = x₀ k := fun k hk ↦ by
      rw [Function.update_of_ne (fun h : k = w ↦ hk (h ▸ hwS))]; exact hx_out k fun h ↦ hk h.1
    have hprod_v₀ := hprod (Function.update x w v₀) (F.update_mem_jointSupport hx w hv₀) hxv₀_out
    rw [← Finset.mul_prod_erase S.toFinset _ hw_mem_fin,
      ← Finset.mul_prod_erase S.toFinset _ hw_mem_fin,
      (hrest_indep x v₀).1, (hrest_indep x v₀).2,
      M₁.nodeCond_congr w (y := z₀) (by simp [z₀]) (by rw [hpa_emp]; simp),
      M₂.nodeCond_congr w (y := z₀) (by simp [z₀]) (by rw [hpa₂_emp]; simp)] at hprod_v₀
    calc
      ∏ k ∈ S.toFinset.erase w, M₁.nodeCond k x
        = (M₁.nodeCond w z₀ * ∏ k ∈ S.toFinset.erase w, M₁.nodeCond k x) / M₁.nodeCond w z₀ :=
          (mul_div_cancel_left₀ _ hM₁_pos.ne').symm
      _ = (c * (M₂.nodeCond w z₀ * ∏ k ∈ S.toFinset.erase w, M₂.nodeCond k x)) /
            M₁.nodeCond w z₀ := by rw [hprod_v₀]
      _ = c * (M₂.nodeCond w z₀ / M₁.nodeCond w z₀) *
            ∏ k ∈ S.toFinset.erase w, M₂.nodeCond k x := by ring
  · have hpa₂_ne : ((D₁.reverseArc i j).inNeighborSet w).Nonempty := hpa_w.symm ▸ hpa_ne
    refine ⟨c, hc, fun x hx hx_out _ ↦ ?_⟩
    rw [herase_eq]
    let P₁ : ℝ := ∏ k ∈ S.toFinset.erase w, M₁.nodeCond k x
    let P₂ : ℝ := ∏ k ∈ S.toFinset.erase w, M₂.nodeCond k x
    have hP₁_pos : 0 < P₁ := Finset.prod_pos fun k _ ↦ M₁.nodeCond_pos k (hx k)
    have hP₂_pos : 0 < P₂ := Finset.prod_pos fun k _ ↦ M₂.nodeCond_pos k (hx k)
    have hforall_v : ∀ v ∈ F.nodeSupport w,
        M₁.nodeCond w (Function.update x w v) * P₁ =
          c * M₂.nodeCond w (Function.update x w v) * P₂ := fun v hv ↦ by
      have hxv_out : ∀ k ∉ S, Function.update x w v k = x₀ k := fun k hk ↦ by
        rw [Function.update_of_ne (fun h : k = w ↦ hk (h ▸ hwS))]; exact hx_out k fun h ↦ hk h.1
      have hprod_v := hprod (Function.update x w v) (F.update_mem_jointSupport hx w hv) hxv_out
      rw [← Finset.mul_prod_erase S.toFinset _ hw_mem_fin,
        ← Finset.mul_prod_erase S.toFinset _ hw_mem_fin,
        (hrest_indep x v).1, (hrest_indep x v).2] at hprod_v
      dsimp only [P₁, P₂]; linarith
    cases hord : F.isOrdinal w
    · rw [F.nodeSupport_of_not_isOrdinal hord] at hforall_v
      let z₁ : ℝ := linearPredictor D₁ M₁.weight w x
      let z₂ : ℝ := linearPredictor (D₁.reverseArc i j) M₂.weight w x
      have hcond_v : ∀ v ∈ (F.expFamily w).support,
          (F.expFamily w).condDensity z₁ v =
            (c * P₂ / P₁) * (F.expFamily w).condDensity z₂ v := fun v hv ↦ by
        have hv_eq := hforall_v v hv
        have hz₁_eq : linearPredictor D₁ M₁.weight w (Function.update x w v) = z₁ :=
          linearPredictor_congr fun p hp ↦ Function.update_of_ne
            (M₁.isAcyclic.isLoopless.ne_of_adj (Digraph.mem_inNeighborSet_iff.mp hp)) _ _
        have hz₂_eq :
            linearPredictor (D₁.reverseArc i j) M₂.weight w (Function.update x w v) = z₂ :=
          linearPredictor_congr fun p hp ↦ Function.update_of_ne
            (M₂.isAcyclic.isLoopless.ne_of_adj (Digraph.mem_inNeighborSet_iff.mp hp)) _ _
        rw [M₁.nodeCond_of_not_isOrdinal_of_inNeighborSet_nonempty hord hpa_ne,
          M₂.nodeCond_of_not_isOrdinal_of_inNeighborSet_nonempty hord hpa₂_ne,
          hz₁_eq, hz₂_eq, Function.update_self] at hv_eq
        rw [div_mul_eq_mul_div, eq_div_iff hP₁_pos.ne']; linarith
      have hratio_one := (expFamily_condDensity_eq_of_proportional (F.expFamily w)
        (div_pos (mul_pos hc hP₂_pos) hP₁_pos) hcond_v).2.2
      exact (div_eq_one_iff_eq hP₁_pos.ne').mp hratio_one |>.symm
    · have hsum₁ := M₁.sum_nodeCond_update_eq_one hord x
      have hsum₂ := M₂.sum_nodeCond_update_eq_one hord x
      have hsum_eq :
          (∑ m ∈ Finset.Icc 1 (F.numCategories w),
              M₁.nodeCond w (Function.update x w (m : ℝ))) * P₁ =
            c * (∑ m ∈ Finset.Icc 1 (F.numCategories w),
              M₂.nodeCond w (Function.update x w (m : ℝ))) * P₂ := by
        rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun m hm ↦
          hforall_v (m : ℝ) (F.natCast_mem_nodeSupport_of_isOrdinal hord hm)
      rw [hsum₁, hsum₂] at hsum_eq; linarith

/-- Induction peeling all sinks outside $U = D_1.\mathrm{ancestralClosure}\ \{i, j\}$: if
`M₁ : MultivariateLPM F D₁` and `M₂ : MultivariateLPM F (D₁.reverseArc i j)` induce the same joint
distribution on `F.jointSupport`, then for any base configuration $x_0 \in F.\mathrm{jointSupport}$
there exists $c > 0$ such that the partial conditional products over $U$ satisfy
$\prod_{k \in U} M_1.\mathrm{nodeCond}\ k\ x = c \cdot \prod_{k \in U} M_2.\mathrm{nodeCond}\ k\ x$
for all $x \in F.\mathrm{jointSupport}$ agreeing with $x_0$ outside $U$. -/
private lemma exists_ancestralClosure_prod_eq_of_jointDist_eq [Fintype V]
    {F : MultivariateNodeFamily V} {D₁ : Digraph V} {i j : V}
    (M₁ : MultivariateLPM F D₁) (M₂ : MultivariateLPM F (D₁.reverseArc i j))
    (hJ : ∀ x ∈ F.jointSupport, M₁.jointDist x = M₂.jointDist x) (x₀ : V → ℝ) :
    let U := D₁.ancestralClosure {i, j}
    ∀ [Fintype U], ∃ c > 0, ∀ x ∈ F.jointSupport, (∀ k ∉ U, x k = x₀ k) →
      ∏ k ∈ U.toFinset, M₁.nodeCond k x = c * ∏ k ∈ U.toFinset, M₂.nodeCond k x := by
  classical
  intro U _
  have hU_anc : D₁.IsAncestral U := D₁.isAncestral_ancestralClosure {i, j}
  have hiU : i ∈ U := D₁.subset_ancestralClosure {i, j} (by simp)
  have hjU : j ∈ U := D₁.subset_ancestralClosure {i, j} (by simp)
  have haux : ∀ (n : ℕ) (S : Set V) [Fintype S],
      U ⊆ S → D₁.IsAncestral S → (S \ U).toFinset.card = n →
      (∃ c > 0, ∀ x ∈ F.jointSupport, (∀ k ∉ S, x k = x₀ k) →
        ∏ k ∈ S.toFinset, M₁.nodeCond k x = c * ∏ k ∈ S.toFinset, M₂.nodeCond k x) →
      ∃ c > 0, ∀ x ∈ F.jointSupport, (∀ k ∉ U, x k = x₀ k) →
        ∏ k ∈ U.toFinset, M₁.nodeCond k x = c * ∏ k ∈ U.toFinset, M₂.nodeCond k x := by
    intro n; induction n with
    | zero =>
      intro S _ hUS _ hcard ⟨c, hc, hprod⟩
      have hSU : S = U := Set.Subset.antisymm (fun v hvS ↦ by_contra fun hvU ↦ by
        have hmem : v ∈ (S \ U).toFinset := Set.mem_toFinset.mpr ⟨hvS, hvU⟩
        rw [Finset.card_eq_zero.mp hcard] at hmem; exact Finset.notMem_empty v hmem) hUS
      subst hSU; exact ⟨c, hc, fun x hx hx_out ↦ by convert hprod x hx hx_out⟩
    | succ n ih =>
      intro S _ hUS hS_anc hcard ⟨c, hc, hprod⟩
      obtain ⟨w₀, hw₀⟩ := Finset.card_pos.mp (by omega : 0 < (S \ U).toFinset.card)
      have hne_SU : Nonempty ↑(S \ U) := ⟨⟨w₀, Set.mem_toFinset.mp hw₀⟩⟩
      obtain ⟨⟨w, hwS, hwU⟩, hsink_ind⟩ := (M₁.isAcyclic.induce (S \ U)).exists_isSink
      have hwi : w ≠ i := fun h ↦ hwU (h ▸ hiU)
      have hwj : w ≠ j := fun h ↦ hwU (h ▸ hjU)
      have hsink : ∀ m ∈ S, ¬ D₁.Adj w m := fun m hmS hwm ↦
        if hmU : m ∈ U then hwU (hU_anc hwm hmU)
        else hsink_ind.not_adj ⟨m, hmS, hmU⟩ (Digraph.induce_adj.mpr hwm)
      have hSw_sub : U ⊆ S \ {w} := fun v hvU ↦ ⟨hUS hvU, fun hvw ↦ hwU (hvw ▸ hvU)⟩
      have hSw_anc : D₁.IsAncestral (S \ {w}) := fun u v huv ⟨hvS, _⟩ ↦
        ⟨hS_anc huv hvS, fun huw ↦ hsink v hvS (huw ▸ huv)⟩
      have hcard_Sw : ((S \ {w}) \ U).toFinset.card = n := by
        have heq : ((S \ {w}) \ U).toFinset = (S \ U).toFinset.erase w := by
          ext v; simp [and_assoc, and_comm]
        rw [heq, Finset.card_erase_of_mem ((Set.mem_toFinset (s := S \ U)).mpr ⟨hwS, hwU⟩), hcard,
          Nat.add_sub_cancel]
      obtain ⟨c', hc', hprod'⟩ := peel_sink_prod_nodeCond M₁ M₂ hwS hwi hwj hsink hc hprod
      exact ih (S \ {w}) hSw_sub hSw_anc hcard_Sw ⟨c', hc', fun x hx hx_out ↦ hprod' x hx hx_out⟩
  refine haux (Set.univ \ U).toFinset.card Set.univ (Set.subset_univ U) D₁.isAncestral_univ rfl
    ⟨1, zero_lt_one, fun x hx _ ↦ ?_⟩
  rw [Set.toFinset_univ, one_mul, ← M₁.jointDist_def, ← M₂.jointDist_def, hJ x hx]

/-- Every directed path $u \to^* j$ in $D_1$ either passes through $i$ (giving $u \to^* i$ in
$D_1$) or avoids $i$ (giving $u \to^* j$ in $D_1.\mathrm{reverseArc}\ i\ j$). -/
private lemma reflTransGen_left_or_reverseArc {D₁ : Digraph V} {i j u : V}
    (huj : ReflTransGen D₁.Adj u j) :
    ReflTransGen D₁.Adj u i ∨ ReflTransGen (D₁.reverseArc i j).Adj u j := by
  induction huj using ReflTransGen.head_induction_on with
  | refl => exact .inr .refl
  | @head a b hab _ ih =>
    rcases ih with hbi | hbj
    · exact .inl (.head hab hbi)
    · by_cases hai : a = i
      · subst hai; exact .inl .refl
      · by_cases hbi' : b = i
        · subst hbi'; exact .inl (.single hab)
        · refine .inr (.head ((Digraph.reverseArc_adj D₁ i j a b).mpr (.inr ⟨?_, hab⟩)) hbj)
          rintro (⟨rfl, _⟩ | ⟨_, rfl⟩)
          · exact hai rfl
          · exact hbi' rfl

/-- If both $D_1$ and $D_2 = D_1.\mathrm{reverseArc}\ i\ j$ are acyclic and
$D_1.\mathrm{Adj}\ i\ j$, then no vertex
$k \in D_1.\mathrm{ancestralClosure}\ \{i, j\} \setminus \{i, j\}$ has $i$ or $j$ as a parent in
either $D_1$ or $D_2$. -/
private lemma not_adj_of_mem_ancestralClosure_sdiff {D₁ : Digraph V} {i j k : V}
    (hD₁ : D₁.IsAcyclic) (hD₂ : (D₁.reverseArc i j).IsAcyclic) (hadj : D₁.Adj i j)
    (hkU : k ∈ D₁.ancestralClosure {i, j}) (hki : k ≠ i) (hkj : k ≠ j) :
    ¬ D₁.Adj i k ∧ ¬ D₁.Adj j k ∧
      ¬ (D₁.reverseArc i j).Adj i k ∧ ¬ (D₁.reverseArc i j).Adj j k := by
  rcases hkU with ⟨s, hs, hks⟩
  have hkj_reach : ReflTransGen D₁.Adj k j := by
    rcases hs with rfl | rfl; exacts [hks.tail hadj, hks]
  have hnot_jk₁ : ¬ D₁.Adj j k := fun hjk ↦
    hD₁.not_transGen_self j (TransGen.head' hjk hkj_reach)
  have hnot_ik₁ : ¬ D₁.Adj i k := fun hik ↦ by
    rcases reflTransGen_left_or_reverseArc hkj_reach with hki_reach | hkj_rev
    · exact hD₁.not_transGen_self i (TransGen.head' hik hki_reach)
    · have hji₂ : (D₁.reverseArc i j).Adj j i := (D₁.reverseArc_adj_right_left i j).mpr hadj
      have hik₂ : (D₁.reverseArc i j).Adj i k := (Digraph.reverseArc_adj D₁ i j i k).mpr
        (.inr ⟨by rintro (⟨_, rfl⟩ | ⟨rfl, rfl⟩); exacts [hkj rfl, hki rfl], hik⟩)
      exact hD₂.not_transGen_self j (TransGen.head hji₂ (TransGen.head' hik₂ hkj_rev))
  have hnot_ik₂ : ¬ (D₁.reverseArc i j).Adj i k := by
    rw [Digraph.reverseArc_adj]; rintro (⟨⟨_, rfl⟩ | ⟨_, rfl⟩, _⟩ | ⟨_, hik⟩)
    exacts [hkj rfl, hki rfl, hnot_ik₁ hik]
  have hnot_jk₂ : ¬ (D₁.reverseArc i j).Adj j k := by
    rw [Digraph.reverseArc_adj]; rintro (⟨⟨rfl, rfl⟩ | ⟨_, rfl⟩, _⟩ | ⟨_, hjk⟩)
    exacts [hkj rfl, hki rfl, hnot_jk₁ hjk]
  exact ⟨hnot_ik₁, hnot_jk₁, hnot_ik₂, hnot_jk₂⟩

/-- Decomposition of the linear predictor at node `b` when updating configuration $x_0$ at a parent
$a$ and at $b$ itself:
`linearPredictor D W b (update (update x₀ a va) b vb) = W a b * va +
linearPredictor D W b (update x₀ a 0)`. -/
theorem linearPredictor_update_update [Fintype V] [DecidableEq V] {D : Digraph V}
    {W : V → V → ℝ} (hD : D.IsAcyclic) (hW : IsWeightedAdjMatrix D W) {a b : V}
    (x₀ : V → ℝ) (va vb : ℝ) :
    linearPredictor D W b (Function.update (Function.update x₀ a va) b vb) =
      W a b * va + linearPredictor D W b (Function.update x₀ a 0) := by
  have h1 : linearPredictor D W b (Function.update (Function.update x₀ a va) b vb) =
      linearPredictor D W b (Function.update x₀ a va) :=
    linearPredictor_congr fun p hp ↦
      Function.update_of_ne (hD.isLoopless.ne_of_adj (Digraph.mem_inNeighborSet_iff.mp hp)) _ _
  rw [h1, linearPredictor_eq_sum hW, linearPredictor_eq_sum hW,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a),
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a)]
  simp only [Function.update_self, mul_zero, zero_add]
  congr 1; refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hpa : p ≠ a := (Finset.mem_erase.mp hp).1
  rw [Function.update_of_ne hpa, Function.update_of_ne hpa]

/-- Evaluation of the endpoint conditionals `M₁.nodeCond i`, `M₁.nodeCond j`, `M₂.nodeCond j`, and
`M₂.nodeCond i` at `update (update x₀ i (u : ℝ)) j y` across a disagreeing mixed edge
(`D₁.Adj i j` and `D₂.Adj j i`). -/
theorem endpoint_nodeCond_eq [Fintype V] [DecidableEq V] {F : MultivariateNodeFamily V}
    {D₁ D₂ : Digraph V} {i j : V} (M₁ : MultivariateLPM F D₁) (M₂ : MultivariateLPM F D₂)
    (hadj₁ : D₁.Adj i j) (hadj₂ : D₂.Adj j i)
    (hi : F.isOrdinal i = true) (hj : F.isOrdinal j = false) (x₀ : V → ℝ) (u : ℕ) (y : ℝ) :
    let xPair := Function.update (Function.update x₀ i (u : ℝ)) j y
    let gB := linearPredictor D₁ M₁.weight j (Function.update x₀ i 0)
    let hA := linearPredictor D₂ M₂.weight i (Function.update x₀ j 0)
    M₁.nodeCond i xPair = M₁.nodeCond i (Function.update x₀ i (u : ℝ)) ∧
    M₁.nodeCond j xPair =
      (shiftedExpFamily (F.expFamily j) gB).condDensity (M₁.weight i j * (u : ℝ)) y ∧
    M₂.nodeCond j xPair = M₂.nodeCond j (Function.update x₀ j y) ∧
    M₂.nodeCond i xPair =
      orderedLogitCondProb (F.numCategories i) (shiftedCutpoints (M₂.ordCutpoints i) hA)
        (M₂.weight j i) y u := by
  have hij : i ≠ j := M₁.isAcyclic.isLoopless.ne_of_adj hadj₁
  have hnadj₁_ji : ¬ D₁.Adj j i := M₁.isAcyclic.isOriented.not_adj_symm hadj₁
  have hnadj₂_ij : ¬ D₂.Adj i j := M₂.isAcyclic.isOriented.not_adj_symm hadj₂
  have hpa_j₁ : (D₁.inNeighborSet j).Nonempty := ⟨i, Digraph.mem_inNeighborSet_iff.mpr hadj₁⟩
  have hpa_i₂ : (D₂.inNeighborSet i).Nonempty := ⟨j, Digraph.mem_inNeighborSet_iff.mpr hadj₂⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine M₁.nodeCond_congr i (Function.update_of_ne hij _ _) fun p hp ↦ ?_
    have hpj : p ≠ j := by rintro rfl; exact hnadj₁_ji (Digraph.mem_inNeighborSet_iff.mp hp)
    exact Function.update_of_ne hpj _ _
  · rw [M₁.nodeCond_of_not_isOrdinal_of_inNeighborSet_nonempty hj hpa_j₁,
      shiftedExpFamily_condDensity,
      linearPredictor_update_update M₁.isAcyclic M₁.isWeightedAdj x₀ (u : ℝ) y,
      Function.update_self]
  · refine M₂.nodeCond_congr j (by simp) fun p hp ↦ ?_
    by_cases hpj : p = j
    · subst hpj; simp
    · have hpi : p ≠ i := by rintro rfl; exact hnadj₂_ij (Digraph.mem_inNeighborSet_iff.mp hp)
      rw [Function.update_of_ne hpj, Function.update_of_ne hpj, Function.update_of_ne hpi]
  · have hswap : Function.update (Function.update x₀ i (u : ℝ)) j y =
        Function.update (Function.update x₀ j y) i (u : ℝ) :=
      Function.update_comm hij (u : ℝ) y x₀
    rw [M₂.nodeCond_of_isOrdinal_of_inNeighborSet_nonempty hi hpa_i₂, hswap,
      linearPredictor_update_update M₂.isAcyclic M₂.isWeightedAdj x₀ y (u : ℝ),
      Function.update_self, natCategory_natCast, orderedLogitCondProb_shiftedCutpoints]

/-- Single-edge distributional identifiability in a general $d$-node mixed ordinal and
exponential-family causal DAG: if `D₁` has directed edge `D₁.Adj i j` where `i` is an ordinal node
(`F.isOrdinal i = true`) with at least three categories (`3 ≤ F.numCategories i`) and `j` is an
exponential-family node (`F.isOrdinal j = false`) whose support `(F.expFamily j).support` contains
at least three distinct points, then the two orientations `D₁` and `D₁.reverseArc i j` induce
disjoint sets of joint distributions on `F.jointSupport`
(`IsMultivariateEdgeIdentifiable F D₁ (D₁.reverseArc i j)`). -/
theorem isMultivariateEdgeIdentifiable_of_three_le [Fintype V] (F : MultivariateNodeFamily V)
    (D₁ : Digraph V) {i j : V} (hadj : D₁.Adj i j)
    (hi : F.isOrdinal i = true) (hj : F.isOrdinal j = false)
    (hs : 3 ≤ F.numCategories i)
    (hY : ∃ y₁ ∈ (F.expFamily j).support, ∃ y₂ ∈ (F.expFamily j).support,
      ∃ y₃ ∈ (F.expFamily j).support, y₁ ≠ y₂ ∧ y₁ ≠ y₃ ∧ y₂ ≠ y₃) :
    IsMultivariateEdgeIdentifiable F D₁ (D₁.reverseArc i j) := by
  classical
  rw [isMultivariateEdgeIdentifiable_iff_forall_lpm]; intro M₁ M₂ hJ
  have hD₁ : D₁.IsAcyclic := M₁.isAcyclic
  have hD₂ : (D₁.reverseArc i j).IsAcyclic := M₂.isAcyclic
  have hij : i ≠ j := hD₁.isLoopless.ne_of_adj hadj
  have hadj₂ : (D₁.reverseArc i j).Adj j i := (D₁.reverseArc_adj_right_left i j).mpr hadj
  obtain ⟨x₀, hx₀⟩ := F.nonempty_jointSupport
  let U : Set V := D₁.ancestralClosure {i, j}
  obtain ⟨c, hc, hprodU⟩ := exists_ancestralClosure_prod_eq_of_jointDist_eq M₁ M₂ hJ x₀
  have hiU : i ∈ U.toFinset := Set.mem_toFinset.mpr (D₁.subset_ancestralClosure {i, j} (by simp))
  have hjU : j ∈ U.toFinset.erase i :=
    Finset.mem_erase.mpr ⟨hij.symm,
      Set.mem_toFinset.mpr (D₁.subset_ancestralClosure {i, j} (by simp))⟩
  let Rest : Finset V := (U.toFinset.erase i).erase j
  let xPair : ℕ → ℝ → V → ℝ := fun u y ↦ Function.update (Function.update x₀ i (u : ℝ)) j y
  have hxPair_mem : ∀ {u : ℕ}, u ∈ Finset.Icc 1 (F.numCategories i) →
      ∀ {y : ℝ}, y ∈ (F.expFamily j).support → xPair u y ∈ F.jointSupport :=
    fun {u} hu {y} hy ↦
      F.update_mem_jointSupport
        (F.update_mem_jointSupport hx₀ i (F.natCast_mem_nodeSupport_of_isOrdinal hi hu)) j
        (by rwa [F.nodeSupport_of_not_isOrdinal hj])
  have hxPair_out : ∀ (u : ℕ) (y : ℝ) (k : V), k ∉ U → xPair u y k = x₀ k := fun u y k hkU ↦ by
    dsimp only [xPair]
    rw [Function.update_of_ne
        (fun h : k = j ↦ hkU (h ▸ Set.mem_toFinset.mp (Finset.mem_erase.mp hjU).2)),
      Function.update_of_ne (fun h : k = i ↦ hkU (h ▸ Set.mem_toFinset.mp hiU))]
  have hRest_const : ∀ (u : ℕ) (y : ℝ),
      (∏ k ∈ Rest, M₁.nodeCond k (xPair u y) = ∏ k ∈ Rest, M₁.nodeCond k x₀) ∧
      (∏ k ∈ Rest, M₂.nodeCond k (xPair u y) = ∏ k ∈ Rest, M₂.nodeCond k x₀) := fun u y ↦ by
    refine ⟨Finset.prod_congr rfl fun k hk ↦ ?_, Finset.prod_congr rfl fun k hk ↦ ?_⟩
    · rcases Finset.mem_erase.mp hk with ⟨hkj, hk'⟩
      rcases Finset.mem_erase.mp hk' with ⟨hki, hkU⟩
      obtain ⟨hnot_ik₁, hnot_jk₁, _, _⟩ :=
        not_adj_of_mem_ancestralClosure_sdiff hD₁ hD₂ hadj (Set.mem_toFinset.mp hkU) hki hkj
      refine M₁.nodeCond_congr k ?_ fun p hp ↦ ?_
      · dsimp only [xPair]; rw [Function.update_of_ne hkj, Function.update_of_ne hki]
      · have hpi : p ≠ i := by rintro rfl; exact hnot_ik₁ (Digraph.mem_inNeighborSet_iff.mp hp)
        have hpj : p ≠ j := by rintro rfl; exact hnot_jk₁ (Digraph.mem_inNeighborSet_iff.mp hp)
        dsimp only [xPair]; rw [Function.update_of_ne hpj, Function.update_of_ne hpi]
    · rcases Finset.mem_erase.mp hk with ⟨hkj, hk'⟩
      rcases Finset.mem_erase.mp hk' with ⟨hki, hkU⟩
      obtain ⟨_, _, hnot_ik₂, hnot_jk₂⟩ :=
        not_adj_of_mem_ancestralClosure_sdiff hD₁ hD₂ hadj (Set.mem_toFinset.mp hkU) hki hkj
      refine M₂.nodeCond_congr k ?_ fun p hp ↦ ?_
      · dsimp only [xPair]; rw [Function.update_of_ne hkj, Function.update_of_ne hki]
      · have hpi : p ≠ i := by rintro rfl; exact hnot_ik₂ (Digraph.mem_inNeighborSet_iff.mp hp)
        have hpj : p ≠ j := by rintro rfl; exact hnot_jk₂ (Digraph.mem_inNeighborSet_iff.mp hp)
        dsimp only [xPair]; rw [Function.update_of_ne hpj, Function.update_of_ne hpi]
  let R₁ : ℝ := ∏ k ∈ Rest, M₁.nodeCond k x₀
  let R₂ : ℝ := ∏ k ∈ Rest, M₂.nodeCond k x₀
  have hR₁_pos : 0 < R₁ := Finset.prod_pos fun k _ ↦ M₁.nodeCond_pos k (hx₀ k)
  let c₀ : ℝ := c * R₂ / R₁
  let gB : ℝ := linearPredictor D₁ M₁.weight j (Function.update x₀ i 0)
  let E_tilde : OneParamExpFamily := shiftedExpFamily (F.expFamily j) gB
  let hA : ℝ := linearPredictor (D₁.reverseArc i j) M₂.weight i (Function.update x₀ j 0)
  let γ_tilde : ℕ → ℝ := shiftedCutpoints (M₂.ordCutpoints i) hA
  have hpa_i₂ : ((D₁.reverseArc i j).inNeighborSet i).Nonempty :=
    ⟨j, Digraph.mem_inNeighborSet_iff.mpr hadj₂⟩
  refine not_bivar_proportional_of_three_le (E := E_tilde) hs
    ((M₂.isOrdered_ordCutpoints i hi hpa_i₂).shiftedCutpoints hA)
    (M₁.isWeightedAdj.ne_zero_of_adj hadj) (M₂.isWeightedAdj.ne_zero_of_adj hadj₂) hY
    (d := fun u ↦ M₁.nodeCond i (Function.update x₀ i (u : ℝ)))
    (fun u hu ↦ (M₁.isCategoricalDist_nodeCond_update hi x₀).pos hu)
    (c := fun y ↦ c₀ * M₂.nodeCond j (Function.update x₀ j y))
    (fun u hu y hy ↦ ?_)
  have hU_eq := hprodU (xPair u y) (hxPair_mem hu hy) (hxPair_out u y)
  rw [← Finset.mul_prod_erase U.toFinset _ hiU,
    ← Finset.mul_prod_erase (U.toFinset.erase i) _ hjU,
    ← Finset.mul_prod_erase U.toFinset _ hiU,
    ← Finset.mul_prod_erase (U.toFinset.erase i) _ hjU] at hU_eq
  change M₁.nodeCond i (xPair u y) *
        (M₁.nodeCond j (xPair u y) * ∏ k ∈ Rest, M₁.nodeCond k (xPair u y)) =
      c * (M₂.nodeCond i (xPair u y) *
        (M₂.nodeCond j (xPair u y) * ∏ k ∈ Rest, M₂.nodeCond k (xPair u y))) at hU_eq
  obtain ⟨hcond_i₁, hcond_j₁, hcond_j₂, hcond_i₂⟩ :=
    endpoint_nodeCond_eq M₁ M₂ hadj hadj₂ hi hj x₀ u y
  rw [(hRest_const u y).1, (hRest_const u y).2, hcond_i₁, hcond_j₁, hcond_j₂, hcond_i₂] at hU_eq
  dsimp only [c₀, R₁, R₂, E_tilde, gB, γ_tilde, hA] at hU_eq ⊢
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, eq_div_iff hR₁_pos.ne']; linarith

/-- Variant of `isMultivariateEdgeIdentifiable_of_three_le` assuming
`3 ≤ (F.expFamily j).support.encard`. -/
theorem isMultivariateEdgeIdentifiable_of_three_le_encard [Fintype V]
    (F : MultivariateNodeFamily V) (D₁ : Digraph V) {i j : V} (hadj : D₁.Adj i j)
    (hi : F.isOrdinal i = true) (hj : F.isOrdinal j = false)
    (hs : 3 ≤ F.numCategories i) (hY : 3 ≤ (F.expFamily j).support.encard) :
    IsMultivariateEdgeIdentifiable F D₁ (D₁.reverseArc i j) := by
  obtain ⟨t, htY, ht3⟩ := Set.exists_subset_encard_eq hY
  obtain ⟨y₁, y₂, y₃, h12, h13, h23, rfl⟩ := Set.encard_eq_three.mp ht3
  exact isMultivariateEdgeIdentifiable_of_three_le F D₁ hadj hi hj hs
    ⟨y₁, htY (by simp), y₂, htY (by simp), y₃, htY (by simp), h12, h13, h23⟩

/-- Variant of `isMultivariateEdgeIdentifiable_of_three_le` assuming
`3 ≤ (F.expFamily j).support.ncard`. -/
theorem isMultivariateEdgeIdentifiable_of_three_le_ncard [Fintype V]
    (F : MultivariateNodeFamily V) (D₁ : Digraph V) {i j : V} (hadj : D₁.Adj i j)
    (hi : F.isOrdinal i = true) (hj : F.isOrdinal j = false)
    (hs : 3 ≤ F.numCategories i) (hY : 3 ≤ (F.expFamily j).support.ncard) :
    IsMultivariateEdgeIdentifiable F D₁ (D₁.reverseArc i j) := by
  have hfin : (F.expFamily j).support.Finite := Set.finite_of_ncard_pos (by omega)
  have hencard : (3 : ℕ∞) ≤ (F.expFamily j).support.encard := by
    rw [← hfin.cast_ncard_eq]; exact Nat.cast_le.mpr hY
  exact isMultivariateEdgeIdentifiable_of_three_le_encard F D₁ hadj hi hj hs hencard

end SingleEdgeMultivariateIdentifiability

end Papers.arxiv_2609_17942
