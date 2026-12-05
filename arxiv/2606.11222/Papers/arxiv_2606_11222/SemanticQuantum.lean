module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Dmitriy Kompaneets,
"A Geometric Profile of Semantic Information in Text: Frame-Conditional Uniqueness and a
Trade-Off Triangle for Scalar Summaries", arXiv:2606.11222 (v1),
https://arxiv.org/abs/2606.11222.
Original paper copyright (c) 2026 Dmitriy Kompaneets, licensed under Creative Commons
Attribution 4.0 International (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2606_11222.SemanticProfile

/-!
# The Semantic Quantum, Density, and Spectrum (`arXiv:2606.11222`, §5 & App. B.1–B.2)

Formalization of **Section 5.1** ("The Semantic Quantum", Definition 1
`\label{def:quantum}`, lines 148–167), **Appendix B.1** (Definition 2: quantum density and
$\tau$-saturation, lines 445–457), and **Appendix B.2** (Definition 3: quantum spectrum and
spectral statistics, lines 459–479) of Dmitriy Kompaneets, *"A Geometric Profile of Semantic
Information in Text: Frame-Conditional Uniqueness and a Trade-Off Triangle for Scalar Summaries"*
(`arXiv:2606.11222v1`), proved under standard Lean axioms.

Given a segment-embedding cloud $X_T = \{e_1, \dots, e_k\} \subset \mathbb{R}^n$ and cosine
similarity threshold $\tau \in (0, 1)$, threshold deduplication at cosine-distance scale $1 - \tau$
yields renormalized quantum centroids $Q_\tau(T) = \{c_1, \dots, c_m\}$ satisfying
$1 - \tau \le 1 - \cos(c_i, c_j)$ for $i \neq j$. This module formalizes the three quantum regimes
(sub-quantum $m_\tau \le 1$, single-quantum $m_\tau = 2$, multi-quantum $m_\tau \ge 3$), profile
coordinate reductions, quantum density $\rho_\tau = m_\tau / k \in (0, 1]$ and $\tau$-saturation
(Definition 2), the quantum spectrum $\Sigma_\tau$ and its statistics (Definition 3), and concrete
non-vacuity witnesses. Concatenation composition (Appendix B.3) and resolution-sweep behavior
(Appendix B.4) live in `Papers.arxiv_2606_11222.SemanticQuantumSweep`.
-/

public section

open scoped BigOperators RealInnerProductSpace

noncomputable section

namespace Papers.arxiv_2606_11222

/-! ### Section 5.1 (Definition 1): Deduplication Invariant, Clustering, and Quantum Regimes -/

/-- Deduplication invariant: distinct centroids have cosine distance at least $1 - \tau$. -/
def IsTauDeduplicated (τ : ℝ) {m n : ℕ} (c : Fin m → EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ i j : Fin m, i ≠ j → 1 - τ ≤ cosineDist (c i) (c j)

theorem isTauDeduplicated_def (τ : ℝ) {m n : ℕ} (c : Fin m → EuclideanSpace ℝ (Fin n)) :
    IsTauDeduplicated τ c ↔ ∀ i j : Fin m, i ≠ j → 1 - τ ≤ cosineDist (c i) (c j) := by rfl

/-- Equivalence between $1 - \tau \le 1 - \cos(c_i, c_j)$ and $\cos(c_i, c_j) \le \tau$. -/
theorem isTauDeduplicated_iff_cosineSim_le {τ : ℝ} {m n : ℕ}
    (c : Fin m → EuclideanSpace ℝ (Fin n)) :
    IsTauDeduplicated τ c ↔ ∀ i j : Fin m, i ≠ j → cosineSim (c i) (c j) ≤ τ := by
  rw [isTauDeduplicated_def]
  constructor <;> intro h i j hij <;> have hk := h i j hij <;> rw [cosineDist_def] at * <;> linarith

/-- Any sub-quantum centroid collection ($m \le 1$) vacuously satisfies `IsTauDeduplicated`. -/
@[simp]
theorem isTauDeduplicated_subsingleton (τ : ℝ) {m n : ℕ} (hm : m ≤ 1)
    (c : Fin m → EuclideanSpace ℝ (Fin n)) : IsTauDeduplicated τ c := by
  rw [isTauDeduplicated_def]; exact fun i j hij ↦ False.elim (hij (Fin.ext (by omega)))

/-- Monotonicity of `IsTauDeduplicated` in $\tau$. -/
theorem isTauDeduplicated_mono {τ₁ τ₂ : ℝ} (hτ : τ₁ ≤ τ₂) {m n : ℕ}
    {c : Fin m → EuclideanSpace ℝ (Fin n)} (h : IsTauDeduplicated τ₁ c) :
    IsTauDeduplicated τ₂ c := by
  rw [isTauDeduplicated_def] at h ⊢; exact fun i j hij ↦ by linarith [h i j hij]

/-- A subset $S \subseteq \mathrm{Fin}\, k$ is a maximal $(1 - \tau)$-separated representative set
when distinct elements have cosine distance $\ge 1 - \tau$ and every segment lies within $< 1 -
\tau$
of some $i \in S$. -/
def tauDistinctFinset (τ : ℝ) {k n : ℕ} (X : Fin k → EuclideanSpace ℝ (Fin n))
    (S : Finset (Fin k)) : Prop :=
  (∀ i ∈ S, ∀ j ∈ S, i ≠ j → 1 - τ ≤ cosineDist (X i) (X j)) ∧
    (∀ r : Fin k, ∃ i ∈ S, cosineDist (X r) (X i) < 1 - τ)

theorem tauDistinctFinset_def (τ : ℝ) {k n : ℕ} (X : Fin k → EuclideanSpace ℝ (Fin n))
    (S : Finset (Fin k)) :
    tauDistinctFinset τ X S ↔
      (∀ i ∈ S, ∀ j ∈ S, i ≠ j → 1 - τ ≤ cosineDist (X i) (X j)) ∧
        (∀ r : Fin k, ∃ i ∈ S, cosineDist (X r) (X i) < 1 - τ) := by rfl

/-- Every nonzero segment cloud admits a maximal $(1 - \tau)$-separated representative subset for
$\tau < 1$. -/
theorem exists_tauDistinctFinset {τ : ℝ} (hτ : τ < 1) {k n : ℕ}
    {X : Fin k → EuclideanSpace ℝ (Fin n)} (hX : ∀ r : Fin k, X r ≠ 0) :
    ∃ S : Finset (Fin k), tauDistinctFinset τ X S := by
  classical
  let sep : Finset (Finset (Fin k)) :=
    Finset.univ.filter fun S ↦ ∀ i ∈ S, ∀ j ∈ S, i ≠ j → 1 - τ ≤ cosineDist (X i) (X j)
  obtain ⟨S, hS_mem, hS_max⟩ := Finset.exists_max_image sep Finset.card ⟨∅, by simp [sep]⟩
  have hS_sep := (Finset.mem_filter.mp hS_mem).2
  refine ⟨S, hS_sep, fun r ↦ ?_⟩
  by_cases hr : r ∈ S
  · exact ⟨r, hr, by rw [cosineDist_self (hX r)]; linarith⟩
  · by_contra hno; push Not at hno
    have hins : insert r S ∈ sep := by
      rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, fun i hi j hj hij ↦ ?_⟩
      rcases Finset.mem_insert.mp hi with rfl | hiS <;>
        rcases Finset.mem_insert.mp hj with rfl | hjS
      · exact False.elim (hij rfl)
      · exact hno j hjS
      · rw [cosineDist_comm]; exact hno i hiS
      · exact hS_sep i hiS j hjS hij
    have hle := hS_max (insert r S) hins
    rw [Finset.card_insert_of_notMem hr] at hle; omega

/-- Indexing any `tauDistinctFinset` yields a $\tau$-deduplicated centroid tuple. -/
theorem isTauDeduplicated_of_tauDistinctFinset {τ : ℝ} {k n : ℕ}
    {X : Fin k → EuclideanSpace ℝ (Fin n)} {S : Finset (Fin k)} (hS : tauDistinctFinset τ X S) :
    IsTauDeduplicated τ (fun i : Fin S.card ↦ X (S.orderEmbOfFin rfl i)) :=
  fun i j hij ↦ hS.1 _ (Finset.orderEmbOfFin_mem S rfl i) _ (Finset.orderEmbOfFin_mem S rfl j)
    fun h ↦ hij ((S.orderEmbOfFin rfl).injective h)

/-- $L^2$-unit normalization $v \mapsto \|v\|^{-1} v$, returning `0` when $v = 0$. -/
def unitNormalize {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  (‖v‖)⁻¹ • v

theorem unitNormalize_def {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    unitNormalize v = (‖v‖)⁻¹ • v := by rfl

/-- Any nonzero vector has unit norm after `unitNormalize`. -/
theorem norm_unitNormalize_of_ne_zero {n : ℕ} {v : EuclideanSpace ℝ (Fin n)} (hv : v ≠ 0) :
    ‖unitNormalize v‖ = 1 := by
  have hpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  rw [unitNormalize_def, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hpos.le),
    inv_mul_cancel₀ hpos.ne']

/-- Cosine similarity is invariant under `unitNormalize` of a nonzero right argument. -/
theorem cosineSim_unitNormalize_right {n : ℕ} (u : EuclideanSpace ℝ (Fin n))
    {v : EuclideanSpace ℝ (Fin n)} (hv : v ≠ 0) :
    cosineSim u (unitNormalize v) = cosineSim u v :=
  cosineSim_smul_right (inv_pos.mpr (norm_pos_iff.mpr hv)) u v

/-- Cosine distance is invariant under `unitNormalize` of a nonzero right argument. -/
theorem cosineDist_unitNormalize_right {n : ℕ} (u : EuclideanSpace ℝ (Fin n))
    {v : EuclideanSpace ℝ (Fin n)} (hv : v ≠ 0) :
    cosineDist u (unitNormalize v) = cosineDist u v := by
  rw [cosineDist_def, cosineDist_def, cosineSim_unitNormalize_right u hv]

/-- Renormalized centroid of a segment cluster $C \subseteq \mathrm{Fin}\, k$. -/
def clusterCentroid {k n : ℕ} (X : Fin k → EuclideanSpace ℝ (Fin n)) (C : Finset (Fin k)) :
    EuclideanSpace ℝ (Fin n) :=
  unitNormalize (∑ r ∈ C, X r)

theorem clusterCentroid_def {k n : ℕ} (X : Fin k → EuclideanSpace ℝ (Fin n))
    (C : Finset (Fin k)) : clusterCentroid X C = unitNormalize (∑ r ∈ C, X r) := by rfl

/-- The renormalized centroid of a singleton cluster `{i}` equals `unitNormalize (X i)`. -/
@[simp, grind =]
theorem clusterCentroid_singleton {k n : ℕ} (X : Fin k → EuclideanSpace ℝ (Fin n)) (i : Fin k) :
    clusterCentroid X {i} = unitNormalize (X i) := by
  rw [clusterCentroid_def, Finset.sum_singleton]

/-- Threshold-clustering partition of a segment cloud $X : \mathrm{Fin}\, k \to \mathbb{R}^n$ at
resolution $\tau$ into $m_\tau$ nonempty clusters whose renormalized centroids satisfy
`IsTauDeduplicated τ` and lie within cosine distance $< 1 - \tau$ of each assigned segment. -/
@[ext]
structure TauQuantumClustering (τ : ℝ) {k n : ℕ}
    (X : Fin k → EuclideanSpace ℝ (Fin n)) where
  /-- Number of semantic quanta $m_\tau(T)$ (clusters). -/
  quantumCount : ℕ
  /-- Surjective assignment mapping each segment index to its cluster index. -/
  assign : Fin k → Fin quantumCount
  /-- Every cluster index receives at least one segment. -/
  assign_surjective : Function.Surjective assign
  /-- Distinct renormalized cluster centroids satisfy the $\tau$-deduplication invariant. -/
  deduplicated :
    IsTauDeduplicated τ (fun j ↦ clusterCentroid X (Finset.univ.filter fun r ↦ assign r = j))
  /-- Every segment lies within cosine distance $< 1 - \tau$ of its assigned cluster centroid. -/
  within_threshold :
    ∀ r : Fin k,
      cosineDist (X r) (clusterCentroid X (Finset.univ.filter fun r' ↦ assign r' = assign r)) <
        1 - τ

namespace TauQuantumClustering

/-- The segment index set belonging to cluster $j$ of `Q`. -/
def cluster {τ : ℝ} {k n : ℕ} {X : Fin k → EuclideanSpace ℝ (Fin n)}
    (Q : TauQuantumClustering τ X) (j : Fin Q.quantumCount) : Finset (Fin k) :=
  Finset.univ.filter fun r ↦ Q.assign r = j

/-- The renormalized centroid $c_j$ of cluster $j$ in `Q`. -/
def centroids {τ : ℝ} {k n : ℕ} {X : Fin k → EuclideanSpace ℝ (Fin n)}
    (Q : TauQuantumClustering τ X) (j : Fin Q.quantumCount) : EuclideanSpace ℝ (Fin n) :=
  clusterCentroid X (Q.cluster j)

theorem cluster_def {τ : ℝ} {k n : ℕ} {X : Fin k → EuclideanSpace ℝ (Fin n)}
    (Q : TauQuantumClustering τ X) (j : Fin Q.quantumCount) :
    Q.cluster j = Finset.univ.filter fun r ↦ Q.assign r = j := by rfl

theorem centroids_def {τ : ℝ} {k n : ℕ} {X : Fin k → EuclideanSpace ℝ (Fin n)}
    (Q : TauQuantumClustering τ X) (j : Fin Q.quantumCount) :
    Q.centroids j = clusterCentroid X (Q.cluster j) := by rfl

/-- Every cluster in a `TauQuantumClustering` is nonempty. -/
theorem cluster_nonempty {τ : ℝ} {k n : ℕ} {X : Fin k → EuclideanSpace ℝ (Fin n)}
    (Q : TauQuantumClustering τ X) (j : Fin Q.quantumCount) : (Q.cluster j).Nonempty := by
  obtain ⟨r, hr⟩ := Q.assign_surjective j
  exact ⟨r, by rw [cluster_def]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr⟩⟩

/-- The quantum count of any clustering cannot exceed the number of segments: $m_\tau \le k$. -/
theorem quantumCount_le_segments {τ : ℝ} {k n : ℕ} {X : Fin k → EuclideanSpace ℝ (Fin n)}
    (Q : TauQuantumClustering τ X) : Q.quantumCount ≤ k := by
  simpa using Fintype.card_le_of_surjective Q.assign Q.assign_surjective

/-- A nonempty segment cloud ($0 < k$) has at least one semantic quantum ($0 < m_\tau$). -/
theorem quantumCount_pos {τ : ℝ} {k n : ℕ} (hk : 0 < k)
    {X : Fin k → EuclideanSpace ℝ (Fin n)} (Q : TauQuantumClustering τ X) :
    0 < Q.quantumCount := Fin.pos (Q.assign ⟨0, hk⟩)

/-- The cluster centroids of `Q` satisfy the $\tau$-deduplication invariant. -/
theorem isTauDeduplicated_centroids {τ : ℝ} {k n : ℕ} {X : Fin k → EuclideanSpace ℝ (Fin n)}
    (Q : TauQuantumClustering τ X) : IsTauDeduplicated τ Q.centroids := Q.deduplicated

/-- Any $\tau$-deduplicated nonzero segment cloud (with $\tau < 1$) admits a saturated
singleton-cluster `TauQuantumClustering` with `quantumCount = k`. -/
def ofSaturated {τ : ℝ} (hτ : τ < 1) {k n : ℕ} {X : Fin k → EuclideanSpace ℝ (Fin n)}
    (hX : ∀ r : Fin k, X r ≠ 0) (hdedup : IsTauDeduplicated τ X) :
    TauQuantumClustering τ X where
  quantumCount := k
  assign := id
  assign_surjective := Function.surjective_id
  deduplicated := fun i j hij ↦ by
    have hfi : (Finset.univ.filter fun r : Fin k ↦ id r = i) = {i} := by ext r; simp
    have hfj : (Finset.univ.filter fun r : Fin k ↦ id r = j) = {j} := by ext r; simp
    change 1 - τ ≤ cosineDist (clusterCentroid X (Finset.univ.filter fun r : Fin k ↦ id r = i))
      (clusterCentroid X (Finset.univ.filter fun r : Fin k ↦ id r = j))
    rw [hfi, hfj, clusterCentroid_singleton, clusterCentroid_singleton, cosineDist_def,
      cosineSim_unitNormalize_right _ (hX j), cosineSim_comm,
      cosineSim_unitNormalize_right _ (hX i), cosineSim_comm, ← cosineDist_def]
    exact hdedup i j hij
  within_threshold := fun r ↦ by
    have hfr : (Finset.univ.filter fun r' : Fin k ↦ id r' = id r) = {r} := by ext r'; simp
    change cosineDist (X r)
      (clusterCentroid X (Finset.univ.filter fun r' : Fin k ↦ id r' = id r)) < 1 - τ
    rw [hfr, clusterCentroid_singleton, cosineDist_unitNormalize_right (X r) (hX r),
      cosineDist_self (hX r)]; linarith

@[simp, grind =]
theorem ofSaturated_quantumCount {τ : ℝ} (hτ : τ < 1) {k n : ℕ}
    {X : Fin k → EuclideanSpace ℝ (Fin n)} (hX : ∀ r : Fin k, X r ≠ 0)
    (hdedup : IsTauDeduplicated τ X) :
    (ofSaturated hτ hX hdedup).quantumCount = k := by rfl

end TauQuantumClustering

/-- Sub-quantum regime ($m_\tau \le 1$): at most one centroid in semantic space. -/
def IsSubQuantumRegime (m : ℕ) : Prop := m ≤ 1

/-- Single-quantum regime ($m_\tau = 2$): minimal two-centroid configuration. -/
def IsSingleQuantumRegime (m : ℕ) : Prop := m = 2

/-- Multi-quantum regime ($m_\tau \ge 3$): generic regime with independent breadth and
integration. -/
def IsMultiQuantumRegime (m : ℕ) : Prop := 3 ≤ m

theorem isSubQuantumRegime_def (m : ℕ) : IsSubQuantumRegime m ↔ m ≤ 1 := by rfl
theorem isSingleQuantumRegime_def (m : ℕ) : IsSingleQuantumRegime m ↔ m = 2 := by rfl
theorem isMultiQuantumRegime_def (m : ℕ) : IsMultiQuantumRegime m ↔ 3 ≤ m := by rfl

@[simp] theorem isSubQuantumRegime_zero : IsSubQuantumRegime 0 := Nat.zero_le 1
@[simp] theorem isSubQuantumRegime_one : IsSubQuantumRegime 1 := le_rfl
theorem isSingleQuantumRegime_two : IsSingleQuantumRegime 2 := by rfl
@[simp] theorem isMultiQuantumRegime_three : IsMultiQuantumRegime 3 := le_rfl

/-- The sub-quantum ($m \le 1$) and single-quantum ($m = 2$) regimes are mutually exclusive. -/
theorem not_isSingleQuantum_of_isSubQuantum {m : ℕ} (h : IsSubQuantumRegime m) :
    ¬IsSingleQuantumRegime m := by
  rw [isSubQuantumRegime_def] at h; rw [isSingleQuantumRegime_def]; omega

/-- The sub-quantum ($m \le 1$) and multi-quantum ($m \ge 3$) regimes are mutually exclusive. -/
theorem not_isMultiQuantum_of_isSubQuantum {m : ℕ} (h : IsSubQuantumRegime m) :
    ¬IsMultiQuantumRegime m := by
  rw [isSubQuantumRegime_def] at h; rw [isMultiQuantumRegime_def]; omega

/-- The single-quantum ($m = 2$) and multi-quantum ($m \ge 3$) regimes are mutually exclusive. -/
theorem not_isMultiQuantum_of_isSingleQuantum {m : ℕ} (h : IsSingleQuantumRegime m) :
    ¬IsMultiQuantumRegime m := by
  rw [isSingleQuantumRegime_def] at h; rw [isMultiQuantumRegime_def]; omega

/-- Exhaustive trichotomy of the three quantum regimes over `ℕ`. -/
theorem quantum_regime_trichotomy (m : ℕ) :
    IsSubQuantumRegime m ∨ IsSingleQuantumRegime m ∨ IsMultiQuantumRegime m := by
  rw [isSubQuantumRegime_def, isSingleQuantumRegime_def, isMultiQuantumRegime_def]; omega

/-- In the sub-quantum regime ($m \le 1$), radial cosine spread vanishes. -/
@[simp, grind =]
theorem radialCosineSpread_eq_zero_of_isSubQuantumRegime {m n : ℕ} (hm : IsSubQuantumRegime m)
    (c : Fin m → EuclideanSpace ℝ (Fin n)) : radialCosineSpread c = 0 :=
  radialCosineSpread_subsingleton hm c

/-- In the sub-quantum regime ($m \le 1$), semantic breadth vanishes. -/
@[simp, grind =]
theorem semanticBreadth_eq_zero_of_isSubQuantumRegime {d m n : ℕ} (hm : IsSubQuantumRegime m)
    (lam : Fin d → ℝ) (c : Fin m → EuclideanSpace ℝ (Fin n)) : semanticBreadth lam c = 0 :=
  semanticBreadth_subsingleton hm lam c

/-- In the sub-quantum regime ($m \le 1$), end-to-end cloud breadth vanishes. -/
@[simp, grind =]
theorem cloudBreadth_eq_zero_of_isSubQuantumRegime {m n : ℕ} (hm : IsSubQuantumRegime m)
    (c : Fin m → EuclideanSpace ℝ (Fin n)) : cloudBreadth c = 0 :=
  cloudBreadth_subsingleton hm c

/-- In the sub-quantum regime ($m \le 1$), 1-NN integration is conventionally `1`. -/
@[simp, grind =]
theorem firstNNIntegration_eq_one_of_isSubQuantumRegime {m n : ℕ} (hm : IsSubQuantumRegime m)
    (c : Fin m → EuclideanSpace ℝ (Fin n)) : firstNNIntegration c = 1 :=
  firstNNIntegration_subsingleton hm c

/-- In the sub-quantum regime ($m \le 1$), 2-NN integration is conventionally `1`. -/
@[simp, grind =]
theorem secondNNIntegration_eq_one_of_isSubQuantumRegime {m n : ℕ} (hm : IsSubQuantumRegime m)
    (c : Fin m → EuclideanSpace ℝ (Fin n)) : secondNNIntegration c = 1 :=
  secondNNIntegration_subsingleton hm c

/-- For any $\tau$-deduplicated centroid collection with $m \ge 2$, `firstNNIntegration c ≤ τ`. -/
theorem firstNNIntegration_le_of_isTauDeduplicated {τ : ℝ} {m n : ℕ} (hm : 2 ≤ m)
    {c : Fin m → EuclideanSpace ℝ (Fin n)} (h : IsTauDeduplicated τ c) :
    firstNNIntegration c ≤ τ := by
  have hnot : ¬(m ≤ 1) := by omega
  have hm_pos : 0 < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsim := (isTauDeduplicated_iff_cosineSim_le c).mp h
  have hnn : ∀ j : Fin m, firstNNCosine c j ≤ τ := fun j ↦ by
    have hne : (Finset.univ.erase j).Nonempty := by
      by_cases hj0 : j = ⟨0, by omega⟩
      · exact ⟨⟨1, by omega⟩,
          Finset.mem_erase.mpr ⟨by rw [hj0]; simp [Fin.ext_iff], Finset.mem_univ _⟩⟩
      · exact ⟨⟨0, by omega⟩, Finset.mem_erase.mpr ⟨fun h ↦ hj0 h.symm, Finset.mem_univ _⟩⟩
    rw [firstNNCosine_def]; split_ifs
    exact Finset.sup'_le _ _ fun l hl ↦ hsim j l (Finset.ne_of_mem_erase hl).symm
  rw [firstNNIntegration_def, ite_eq_right_iff.mpr fun hle ↦ False.elim (hnot hle)]
  calc (m : ℝ)⁻¹ * ∑ j : Fin m, firstNNCosine c j
      ≤ (m : ℝ)⁻¹ * ∑ _ : Fin m, τ :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ hnn j) (inv_nonneg.mpr hm_pos.le)
    _ = τ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          inv_mul_cancel_left₀ hm_pos.ne']

/-- For any $\tau$-deduplicated centroid collection with $m \ge 2$, `secondNNIntegration c ≤ τ`. -/
theorem secondNNIntegration_le_of_isTauDeduplicated {τ : ℝ} {m n : ℕ} (hm : 2 ≤ m)
    {c : Fin m → EuclideanSpace ℝ (Fin n)} (h : IsTauDeduplicated τ c) :
    secondNNIntegration c ≤ τ :=
  le_trans (secondNNIntegration_le_firstNNIntegration c)
    (firstNNIntegration_le_of_isTauDeduplicated hm h)

/-- In the single-quantum regime ($m = 2$), `firstNNIntegration c ≤ τ` for $\tau$-deduplicated
centroids. -/
theorem firstNNIntegration_fin_two_le_of_isTauDeduplicated {τ : ℝ} {n : ℕ}
    {c : Fin 2 → EuclideanSpace ℝ (Fin n)} (h : IsTauDeduplicated τ c) :
    firstNNIntegration c ≤ τ := by
  rw [firstNNIntegration_fin_two]
  exact (isTauDeduplicated_iff_cosineSim_le c).mp h 0 1 (by decide)

/-! ### Appendix B.1 (Definition 2): Quantum Density and $\tau$-Saturation -/

/-- Quantum density $\rho_\tau(T) = m_\tau(T) / k$ measuring informativeness per segment. -/
def quantumDensity (m k : ℕ) : ℝ := (m : ℝ) / (k : ℝ)

theorem quantumDensity_def (m k : ℕ) : quantumDensity m k = (m : ℝ) / (k : ℝ) := by rfl

/-- A text with $k$ segments and $m$ quanta is $\tau$-saturated when $\rho_\tau(T) = 1$. -/
def IsTauSaturated (m k : ℕ) : Prop := quantumDensity m k = 1

theorem isTauSaturated_def (m k : ℕ) : IsTauSaturated m k ↔ quantumDensity m k = 1 := by rfl

/-- A text with $k$ segments and $m$ quanta is $\tau$-redundant when $\rho_\tau(T) < 1$. -/
def IsTauRedundant (m k : ℕ) : Prop := quantumDensity m k < 1

theorem isTauRedundant_def (m k : ℕ) : IsTauRedundant m k ↔ quantumDensity m k < 1 := by rfl

/-- Quantum density is always nonnegative. -/
theorem quantumDensity_nonneg (m k : ℕ) : 0 ≤ quantumDensity m k :=
  div_nonneg (Nat.cast_nonneg m) (Nat.cast_nonneg k)

/-- For $m > 0$ quanta and $k > 0$ segments, $0 < \rho_\tau(T)$. -/
theorem quantumDensity_pos {m k : ℕ} (hm : 0 < m) (hk : 0 < k) : 0 < quantumDensity m k :=
  div_pos (Nat.cast_pos.mpr hm) (Nat.cast_pos.mpr hk)

/-- Whenever $m \le k$, quantum density is at most $1$. -/
theorem quantumDensity_le_one {m k : ℕ} (hmk : m ≤ k) : quantumDensity m k ≤ 1 := by
  rw [quantumDensity_def]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hm : m = 0 := by omega
    subst hm; norm_num
  · exact (div_le_one (Nat.cast_pos.mpr hk)).mpr (Nat.cast_le.mpr hmk)

/-- For $0 < m \le k$, quantum density lies in $(0, 1]$. -/
theorem quantumDensity_mem_Ioc {m k : ℕ} (hm : 0 < m) (hmk : m ≤ k) :
    quantumDensity m k ∈ Set.Ioc 0 1 :=
  ⟨quantumDensity_pos hm (lt_of_lt_of_le hm hmk), quantumDensity_le_one hmk⟩

/-- For $k > 0$ segments, $\tau$-saturation $\rho_\tau = 1$ holds iff $m = k$. -/
theorem isTauSaturated_iff_eq {m k : ℕ} (hk : 0 < k) : IsTauSaturated m k ↔ m = k := by
  rw [isTauSaturated_def, quantumDensity_def,
    div_eq_one_iff_eq (Nat.cast_pos.mpr hk).ne', Nat.cast_inj]

/-- For $k > 0$ segments, $\tau$-redundancy $\rho_\tau < 1$ holds iff $m < k$. -/
theorem isTauRedundant_iff_lt {m k : ℕ} (hk : 0 < k) : IsTauRedundant m k ↔ m < k := by
  rw [isTauRedundant_def, quantumDensity_def, div_lt_one (Nat.cast_pos.mpr hk), Nat.cast_lt]

/-- For $0 < k$ and $m \le k$, a text is either $\tau$-saturated or $\tau$-redundant. -/
theorem isTauSaturated_or_isTauRedundant {m k : ℕ} (hk : 0 < k) (hmk : m ≤ k) :
    IsTauSaturated m k ∨ IsTauRedundant m k := by
  rw [isTauSaturated_iff_eq hk, isTauRedundant_iff_lt hk]; omega

/-- $\tau$-saturation and $\tau$-redundancy are mutually exclusive. -/
theorem not_isTauSaturated_and_isTauRedundant (m k : ℕ) :
    ¬(IsTauSaturated m k ∧ IsTauRedundant m k) := by
  rintro ⟨hsat, hred⟩; rw [isTauSaturated_def] at hsat; rw [isTauRedundant_def] at hred; linarith

/-- Any `TauQuantumClustering` of a nonempty cloud ($0 < k$) has quantum density in $(0, 1]$. -/
theorem TauQuantumClustering.quantumDensity_mem_Ioc {τ : ℝ} {k n : ℕ} (hk : 0 < k)
    {X : Fin k → EuclideanSpace ℝ (Fin n)} (Q : TauQuantumClustering τ X) :
    quantumDensity Q.quantumCount k ∈ Set.Ioc 0 1 :=
  Papers.arxiv_2606_11222.quantumDensity_mem_Ioc (Q.quantumCount_pos hk)
    Q.quantumCount_le_segments

/-! ### Appendix B.2 (Definition 3): Quantum Spectrum and Spectral Statistics -/

/-- Upper-triangular index finset $\{(i, j) \in \mathrm{Fin}\, m \times \mathrm{Fin}\, m \mid
i < j\}$ of distinct ordered quantum pairs. -/
def quantumPairFinset (m : ℕ) : Finset (Fin m × Fin m) :=
  Finset.univ.filter fun p ↦ p.1 < p.2

theorem quantumPairFinset_def (m : ℕ) :
    quantumPairFinset m = Finset.univ.filter fun p : Fin m × Fin m ↦ p.1 < p.2 := by rfl

@[simp, grind =]
theorem mem_quantumPairFinset {m : ℕ} {p : Fin m × Fin m} :
    p ∈ quantumPairFinset m ↔ p.1 < p.2 := by rw [quantumPairFinset_def, Finset.mem_filter]; simp

/-- `quantumPairFinset m` is nonempty iff $2 \le m$. -/
theorem quantumPairFinset_nonempty_iff {m : ℕ} : (quantumPairFinset m).Nonempty ↔ 2 ≤ m := by
  constructor
  · rintro ⟨⟨i, j⟩, hp⟩; rw [mem_quantumPairFinset] at hp; have hij : i.val < j.val := hp; omega
  · intro hm; exact ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), mem_quantumPairFinset.mpr (by simp)⟩

/-- Cardinality of `quantumPairFinset m`: $\binom{m}{2} = m (m - 1) / 2$. -/
theorem quantumPairFinset_card (m : ℕ) : (quantumPairFinset m).card = m * (m - 1) / 2 := by
  let row (j : Fin m) : Finset (Fin m × Fin m) :=
    (Finset.univ.filter fun i : Fin m ↦ i < j).map
      ⟨fun i ↦ (i, j), fun _ _ h ↦ (Prod.ext_iff.mp h).1⟩
  have hbij : quantumPairFinset m = (Finset.univ : Finset (Fin m)).biUnion row := by
    ext ⟨i, j⟩
    simp only [row, mem_quantumPairFinset, Finset.mem_biUnion, Finset.mem_univ, true_and,
      Finset.mem_map, Finset.mem_filter]
    exact ⟨fun hij ↦ ⟨j, i, hij, rfl⟩, by rintro ⟨a, b, hb, h⟩; cases h; exact hb⟩
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin m)) row := by
    intro j₁ _ j₂ _ hne; rw [Function.onFun, Finset.disjoint_left]; intro p hp₁ hp₂
    simp only [row, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
    rcases hp₁ with ⟨i₁, _, rfl⟩; rcases hp₂ with ⟨i₂, _, hp₂⟩
    exact hne (Prod.ext_iff.mp hp₂).2.symm
  have hsub : ∀ j : Fin m, (row j).card = j.val := fun j ↦ by
    rw [Finset.card_map]; trans (Finset.range j.val).card
    · refine Finset.card_bij (fun i _ ↦ i.val) (fun i hi ↦ ?_) (fun _ _ _ _ h ↦ Fin.ext h)
        (fun a ha ↦ ⟨⟨a, lt_trans (Finset.mem_range.mp ha) j.isLt⟩, ?_, rfl⟩)
      · exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp ha⟩
    · exact Finset.card_range j.val
  rw [hbij, Finset.card_biUnion hdisj]; simp_rw [hsub]
  change ∑ j : Fin m, id j.val = m * (m - 1) / 2
  rw [Fin.sum_univ_eq_sum_range]; simpa using Finset.sum_range_id m

/-- Pairwise cosine distance $d_{ij} = 1 - \cos(c_i, c_j)$ for an ordered centroid pair. -/
def quantumPairDist {m n : ℕ} (c : Fin m → EuclideanSpace ℝ (Fin n)) (p : Fin m × Fin m) : ℝ :=
  cosineDist (c p.1) (c p.2)

theorem quantumPairDist_def {m n : ℕ} (c : Fin m → EuclideanSpace ℝ (Fin n))
    (p : Fin m × Fin m) : quantumPairDist c p = cosineDist (c p.1) (c p.2) := by rfl

/-- Every pairwise quantum distance is nonnegative. -/
theorem quantumPairDist_nonneg {m n : ℕ} (c : Fin m → EuclideanSpace ℝ (Fin n))
    (p : Fin m × Fin m) : 0 ≤ quantumPairDist c p := cosineDist_nonneg (c p.1) (c p.2)

/-- Every pairwise quantum distance is at most $2$. -/
theorem quantumPairDist_le_two {m n : ℕ} (c : Fin m → EuclideanSpace ℝ (Fin n))
    (p : Fin m × Fin m) : quantumPairDist c p ≤ 2 := cosineDist_le_two (c p.1) (c p.2)

/-- The quantum spectrum finset $\Sigma_\tau(T)$ of distinct pairwise cosine distances. -/
def quantumSpectrumFinset {m n : ℕ} (c : Fin m → EuclideanSpace ℝ (Fin n)) : Finset ℝ :=
  (quantumPairFinset m).image (quantumPairDist c)

theorem quantumSpectrumFinset_def {m n : ℕ} (c : Fin m → EuclideanSpace ℝ (Fin n)) :
    quantumSpectrumFinset c = (quantumPairFinset m).image (quantumPairDist c) := by rfl

/-- The quantum spectrum finset is nonempty iff $2 \le m$. -/
theorem quantumSpectrumFinset_nonempty_iff {m n : ℕ} (c : Fin m → EuclideanSpace ℝ (Fin n)) :
    (quantumSpectrumFinset c).Nonempty ↔ 2 ≤ m := by
  rw [quantumSpectrumFinset_def, Finset.image_nonempty, quantumPairFinset_nonempty_iff]

/-- The quantum spectrum multiset $\Sigma_\tau(T)$ preserving pairwise multiplicities. -/
def quantumSpectrumMultiset {m n : ℕ} (c : Fin m → EuclideanSpace ℝ (Fin n)) : Multiset ℝ :=
  (quantumPairFinset m).val.map (quantumPairDist c)

theorem quantumSpectrumMultiset_def {m n : ℕ} (c : Fin m → EuclideanSpace ℝ (Fin n)) :
    quantumSpectrumMultiset c = (quantumPairFinset m).val.map (quantumPairDist c) := by rfl

/-- Support of `quantumSpectrumMultiset` coincides with `quantumSpectrumFinset`. -/
theorem quantumSpectrumMultiset_toFinset {m n : ℕ} (c : Fin m → EuclideanSpace ℝ (Fin n)) :
    (quantumSpectrumMultiset c).toFinset = quantumSpectrumFinset c := by
  classical
  rw [quantumSpectrumMultiset_def, quantumSpectrumFinset_def, Multiset.toFinset_map,
    Finset.val_toFinset]

/-- Cardinality of `quantumSpectrumMultiset` equals $m(m - 1)/2$. -/
theorem quantumSpectrumMultiset_card {m n : ℕ} (c : Fin m → EuclideanSpace ℝ (Fin n)) :
    Multiset.card (quantumSpectrumMultiset c) = m * (m - 1) / 2 := by
  rw [quantumSpectrumMultiset_def, Multiset.card_map, ← Finset.card_def, quantumPairFinset_card]

/-- Minimum pairwise quantum distance $\min \Sigma_\tau$ when $2 \le m$, and `0` for $m \le 1$. -/
def quantumSpectrumMin {m n : ℕ} (c : Fin m → EuclideanSpace ℝ (Fin n)) : ℝ :=
  if h : (quantumSpectrumFinset c).Nonempty then (quantumSpectrumFinset c).min' h else 0

theorem quantumSpectrumMin_def {m n : ℕ} (c : Fin m → EuclideanSpace ℝ (Fin n)) :
    quantumSpectrumMin c =
      if h : (quantumSpectrumFinset c).Nonempty then (quantumSpectrumFinset c).min' h else 0 := by
  rfl

/-- Maximum pairwise quantum distance $\max \Sigma_\tau$ (semantic diameter) for $2 \le m$, and
`0` for $m \le 1$. -/
def quantumSpectrumMax {m n : ℕ} (c : Fin m → EuclideanSpace ℝ (Fin n)) : ℝ :=
  if h : (quantumSpectrumFinset c).Nonempty then (quantumSpectrumFinset c).max' h else 0

theorem quantumSpectrumMax_def {m n : ℕ} (c : Fin m → EuclideanSpace ℝ (Fin n)) :
    quantumSpectrumMax c =
      if h : (quantumSpectrumFinset c).Nonempty then (quantumSpectrumFinset c).max' h else 0 := by
  rfl

/-- Mean pairwise quantum distance $\mathrm{mean}\, \Sigma_\tau$ over ordered pairs $i < j$. -/
def quantumSpectrumMean {m n : ℕ} (c : Fin m → EuclideanSpace ℝ (Fin n)) : ℝ :=
  ((quantumPairFinset m).card : ℝ)⁻¹ * ∑ p ∈ quantumPairFinset m, quantumPairDist c p

theorem quantumSpectrumMean_def {m n : ℕ} (c : Fin m → EuclideanSpace ℝ (Fin n)) :
    quantumSpectrumMean c =
      ((quantumPairFinset m).card : ℝ)⁻¹ * ∑ p ∈ quantumPairFinset m, quantumPairDist c p := by
  rfl

/-- Spectral gap $\max \Sigma_\tau - \min \Sigma_\tau$. -/
def quantumSpectralGap {m n : ℕ} (c : Fin m → EuclideanSpace ℝ (Fin n)) : ℝ :=
  quantumSpectrumMax c - quantumSpectrumMin c

theorem quantumSpectralGap_def {m n : ℕ} (c : Fin m → EuclideanSpace ℝ (Fin n)) :
    quantumSpectralGap c = quantumSpectrumMax c - quantumSpectrumMin c := by rfl

@[simp, grind =]
theorem quantumSpectrumMin_eq_zero_of_subsingleton {m n : ℕ} (hm : m ≤ 1)
    (c : Fin m → EuclideanSpace ℝ (Fin n)) : quantumSpectrumMin c = 0 := by
  have hnot : ¬(quantumSpectrumFinset c).Nonempty := by
    rw [quantumSpectrumFinset_nonempty_iff]; omega
  rw [quantumSpectrumMin_def, dite_eq_right_iff.mpr fun h ↦ False.elim (hnot h)]

@[simp, grind =]
theorem quantumSpectrumMax_eq_zero_of_subsingleton {m n : ℕ} (hm : m ≤ 1)
    (c : Fin m → EuclideanSpace ℝ (Fin n)) : quantumSpectrumMax c = 0 := by
  have hnot : ¬(quantumSpectrumFinset c).Nonempty := by
    rw [quantumSpectrumFinset_nonempty_iff]; omega
  rw [quantumSpectrumMax_def, dite_eq_right_iff.mpr fun h ↦ False.elim (hnot h)]

@[simp, grind =]
theorem quantumSpectrumMean_eq_zero_of_subsingleton {m n : ℕ} (hm : m ≤ 1)
    (c : Fin m → EuclideanSpace ℝ (Fin n)) : quantumSpectrumMean c = 0 := by
  have hnot : ¬(quantumPairFinset m).Nonempty := by rw [quantumPairFinset_nonempty_iff]; omega
  rw [quantumSpectrumMean_def, Finset.not_nonempty_iff_eq_empty.mp hnot]; simp

@[simp, grind =]
theorem quantumSpectralGap_eq_zero_of_subsingleton {m n : ℕ} (hm : m ≤ 1)
    (c : Fin m → EuclideanSpace ℝ (Fin n)) : quantumSpectralGap c = 0 := by
  rw [quantumSpectralGap_def, quantumSpectrumMax_eq_zero_of_subsingleton hm,
    quantumSpectrumMin_eq_zero_of_subsingleton hm, sub_zero]

/-- For every ordered pair $p$, `quantumSpectrumMin c ≤ quantumPairDist c p`. -/
theorem quantumSpectrumMin_le_quantumPairDist {m n : ℕ} (c : Fin m → EuclideanSpace ℝ (Fin n))
    {p : Fin m × Fin m} (hp : p ∈ quantumPairFinset m) :
    quantumSpectrumMin c ≤ quantumPairDist c p := by
  have hne : (quantumSpectrumFinset c).Nonempty := ⟨_, Finset.mem_image_of_mem _ hp⟩
  rw [quantumSpectrumMin_def]; split_ifs
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hp)

/-- For every ordered pair $p$, `quantumPairDist c p ≤ quantumSpectrumMax c`. -/
theorem quantumPairDist_le_quantumSpectrumMax {m n : ℕ} (c : Fin m → EuclideanSpace ℝ (Fin n))
    {p : Fin m × Fin m} (hp : p ∈ quantumPairFinset m) :
    quantumPairDist c p ≤ quantumSpectrumMax c := by
  have hne : (quantumSpectrumFinset c).Nonempty := ⟨_, Finset.mem_image_of_mem _ hp⟩
  rw [quantumSpectrumMax_def]; split_ifs
  exact Finset.le_max' _ _ (Finset.mem_image_of_mem _ hp)

/-- Deduplication invariant: for $\tau$-deduplicated centroids with $m \ge 2$,
$1 - \tau \le \min \Sigma_\tau$. -/
theorem one_sub_tau_le_quantumSpectrumMin {τ : ℝ} {m n : ℕ} (hm : 2 ≤ m)
    {c : Fin m → EuclideanSpace ℝ (Fin n)} (hdedup : IsTauDeduplicated τ c) :
    1 - τ ≤ quantumSpectrumMin c := by
  have hne : (quantumSpectrumFinset c).Nonempty := (quantumSpectrumFinset_nonempty_iff c).mpr hm
  rw [quantumSpectrumMin_def]; split_ifs
  refine Finset.le_min' _ _ _ fun d hd ↦ ?_
  rw [quantumSpectrumFinset_def, Finset.mem_image] at hd; rcases hd with ⟨p, hp, rfl⟩
  exact hdedup p.1 p.2 (mem_quantumPairFinset.mp hp).ne

/-- Minimum pairwise distance $\min \Sigma_\tau$ is nonnegative. -/
theorem quantumSpectrumMin_nonneg {m n : ℕ} (c : Fin m → EuclideanSpace ℝ (Fin n)) :
    0 ≤ quantumSpectrumMin c := by
  rw [quantumSpectrumMin_def]; split_ifs
  · refine Finset.le_min' _ _ _ fun d hd ↦ ?_
    rw [quantumSpectrumFinset_def, Finset.mem_image] at hd; rcases hd with ⟨p, _, rfl⟩
    exact quantumPairDist_nonneg c p
  · exact le_rfl

/-- Semantic diameter $\max \Sigma_\tau$ is nonnegative. -/
theorem quantumSpectrumMax_nonneg {m n : ℕ} (c : Fin m → EuclideanSpace ℝ (Fin n)) :
    0 ≤ quantumSpectrumMax c := by
  rw [quantumSpectrumMax_def]; split_ifs with hne
  · rcases hne with ⟨d, hd⟩; rw [quantumSpectrumFinset_def, Finset.mem_image] at hd
    rcases hd with ⟨p, hp, rfl⟩
    exact le_trans (quantumPairDist_nonneg c p)
      (Finset.le_max' _ _ (Finset.mem_image_of_mem _ hp))
  · exact le_rfl

/-- Mean pairwise distance $\mathrm{mean}\, \Sigma_\tau$ is nonnegative. -/
theorem quantumSpectrumMean_nonneg {m n : ℕ} (c : Fin m → EuclideanSpace ℝ (Fin n)) :
    0 ≤ quantumSpectrumMean c :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun p _ ↦ quantumPairDist_nonneg c p)

/-- Semantic diameter $\max \Sigma_\tau$ is at most $2$. -/
theorem quantumSpectrumMax_le_two {m n : ℕ} (c : Fin m → EuclideanSpace ℝ (Fin n)) :
    quantumSpectrumMax c ≤ 2 := by
  rw [quantumSpectrumMax_def]; split_ifs
  · refine Finset.max'_le _ _ _ fun d hd ↦ ?_
    rw [quantumSpectrumFinset_def, Finset.mem_image] at hd; rcases hd with ⟨p, _, rfl⟩
    exact quantumPairDist_le_two c p
  · norm_num

/-- Minimum spectrum value never exceeds semantic diameter. -/
theorem quantumSpectrumMin_le_quantumSpectrumMax {m n : ℕ}
    (c : Fin m → EuclideanSpace ℝ (Fin n)) : quantumSpectrumMin c ≤ quantumSpectrumMax c := by
  rw [quantumSpectrumMin_def, quantumSpectrumMax_def]; split_ifs with hne
  · rcases hne with ⟨d, hd⟩; exact le_trans (Finset.min'_le _ d hd) (Finset.le_max' _ d hd)
  · exact le_rfl

/-- The spectral gap $\max \Sigma_\tau - \min \Sigma_\tau$ is nonnegative. -/
theorem quantumSpectralGap_nonneg {m n : ℕ} (c : Fin m → EuclideanSpace ℝ (Fin n)) :
    0 ≤ quantumSpectralGap c := sub_nonneg.mpr (quantumSpectrumMin_le_quantumSpectrumMax c)

/-- Minimum spectrum value is at most the spectrum mean. -/
theorem quantumSpectrumMin_le_quantumSpectrumMean {m n : ℕ}
    (c : Fin m → EuclideanSpace ℝ (Fin n)) : quantumSpectrumMin c ≤ quantumSpectrumMean c := by
  rcases le_or_gt 2 m with hm | hm
  · have hpos : (0 : ℝ) < (quantumPairFinset m).card :=
      Nat.cast_pos.mpr (Finset.card_pos.mpr ((quantumPairFinset_nonempty_iff).mpr hm))
    rw [quantumSpectrumMean_def]
    calc quantumSpectrumMin c
        = ((quantumPairFinset m).card : ℝ)⁻¹ * ∑ _ ∈ quantumPairFinset m, quantumSpectrumMin c :=
          by simp [hpos.ne']
      _ ≤ ((quantumPairFinset m).card : ℝ)⁻¹ * ∑ p ∈ quantumPairFinset m, quantumPairDist c p :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun p hp ↦ quantumSpectrumMin_le_quantumPairDist c hp)
            (inv_nonneg.mpr hpos.le)
  · have hm1 : m ≤ 1 := by omega
    rw [quantumSpectrumMin_eq_zero_of_subsingleton hm1,
      quantumSpectrumMean_eq_zero_of_subsingleton hm1]

/-- Spectrum mean never exceeds semantic diameter. -/
theorem quantumSpectrumMean_le_quantumSpectrumMax {m n : ℕ}
    (c : Fin m → EuclideanSpace ℝ (Fin n)) : quantumSpectrumMean c ≤ quantumSpectrumMax c := by
  rcases le_or_gt 2 m with hm | hm
  · have hpos : (0 : ℝ) < (quantumPairFinset m).card :=
      Nat.cast_pos.mpr (Finset.card_pos.mpr ((quantumPairFinset_nonempty_iff).mpr hm))
    rw [quantumSpectrumMean_def]
    calc ((quantumPairFinset m).card : ℝ)⁻¹ * ∑ p ∈ quantumPairFinset m, quantumPairDist c p
        ≤ ((quantumPairFinset m).card : ℝ)⁻¹ * ∑ _ ∈ quantumPairFinset m, quantumSpectrumMax c :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun p hp ↦ quantumPairDist_le_quantumSpectrumMax c hp)
            (inv_nonneg.mpr hpos.le)
      _ = quantumSpectrumMax c := by simp [hpos.ne']
  · have hm1 : m ≤ 1 := by omega
    rw [quantumSpectrumMean_eq_zero_of_subsingleton hm1,
      quantumSpectrumMax_eq_zero_of_subsingleton hm1]

/-- For $m \ge 2$, $\min \Sigma_\tau \le 1 - I_{1\text{-NN}}(T)$. -/
theorem quantumSpectrumMin_le_one_sub_firstNNIntegration {m n : ℕ} (hm : 2 ≤ m)
    (c : Fin m → EuclideanSpace ℝ (Fin n)) :
    quantumSpectrumMin c ≤ 1 - firstNNIntegration c := by
  have hnot : ¬(m ≤ 1) := by omega
  have hm_pos : 0 < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnn : ∀ j : Fin m, firstNNCosine c j ≤ 1 - quantumSpectrumMin c := fun j ↦ by
    have hne : (Finset.univ.erase j).Nonempty := by
      by_cases hj0 : j = ⟨0, by omega⟩
      · exact ⟨⟨1, by omega⟩,
          Finset.mem_erase.mpr ⟨by rw [hj0]; simp [Fin.ext_iff], Finset.mem_univ _⟩⟩
      · exact ⟨⟨0, by omega⟩, Finset.mem_erase.mpr ⟨fun h ↦ hj0 h.symm, Finset.mem_univ _⟩⟩
    rw [firstNNCosine_def]; split_ifs
    refine Finset.sup'_le _ _ fun l hl ↦ ?_
    have hmin_dist : quantumSpectrumMin c ≤ cosineDist (c j) (c l) := by
      rcases lt_or_gt_of_ne (Finset.ne_of_mem_erase hl).symm with hjl | hlj
      · exact quantumSpectrumMin_le_quantumPairDist c
          (mem_quantumPairFinset.mpr (show (j, l).1 < (j, l).2 from hjl))
      · rw [cosineDist_comm]
        exact quantumSpectrumMin_le_quantumPairDist c
          (mem_quantumPairFinset.mpr (show (l, j).1 < (l, j).2 from hlj))
    rw [cosineDist_def] at hmin_dist; linarith
  have hfirst : firstNNIntegration c ≤ 1 - quantumSpectrumMin c := by
    rw [firstNNIntegration_def, ite_eq_right_iff.mpr fun hle ↦ False.elim (hnot hle)]
    calc (m : ℝ)⁻¹ * ∑ j : Fin m, firstNNCosine c j
        ≤ (m : ℝ)⁻¹ * ∑ _ : Fin m, (1 - quantumSpectrumMin c) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ hnn j) (inv_nonneg.mpr hm_pos.le)
      _ = 1 - quantumSpectrumMin c := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            inv_mul_cancel_left₀ hm_pos.ne']
  linarith

@[simp, grind =]
theorem quantumSpectrumFinset_fin_two {n : ℕ} (c : Fin 2 → EuclideanSpace ℝ (Fin n)) :
    quantumSpectrumFinset c = {cosineDist (c 0) (c 1)} := by
  have hpair : quantumPairFinset 2 = {(0, 1)} := by decide
  rw [quantumSpectrumFinset_def, hpair, Finset.image_singleton, quantumPairDist_def]

/-- In the single-quantum regime ($m = 2$), $\min \Sigma_\tau = \mathrm{cosineDist}(c_0, c_1)$. -/
theorem quantumSpectrumMin_fin_two {n : ℕ} (c : Fin 2 → EuclideanSpace ℝ (Fin n)) :
    quantumSpectrumMin c = cosineDist (c 0) (c 1) := by
  have hne : (quantumSpectrumFinset c).Nonempty := (quantumSpectrumFinset_nonempty_iff c).mpr le_rfl
  rw [quantumSpectrumMin_def]; split_ifs; simp_rw [quantumSpectrumFinset_fin_two]
  exact Finset.min'_singleton _

/-- In the single-quantum regime ($m = 2$), $\max \Sigma_\tau = \mathrm{cosineDist}(c_0, c_1)$. -/
theorem quantumSpectrumMax_fin_two {n : ℕ} (c : Fin 2 → EuclideanSpace ℝ (Fin n)) :
    quantumSpectrumMax c = cosineDist (c 0) (c 1) := by
  have hne : (quantumSpectrumFinset c).Nonempty := (quantumSpectrumFinset_nonempty_iff c).mpr le_rfl
  rw [quantumSpectrumMax_def]; split_ifs; simp_rw [quantumSpectrumFinset_fin_two]
  exact Finset.max'_singleton _

/-- In the single-quantum regime ($m = 2$),
$\mathrm{mean}\, \Sigma_\tau = \mathrm{cosineDist}(c_0, c_1)$. -/
theorem quantumSpectrumMean_fin_two {n : ℕ} (c : Fin 2 → EuclideanSpace ℝ (Fin n)) :
    quantumSpectrumMean c = cosineDist (c 0) (c 1) := by
  have hpair : quantumPairFinset 2 = {(0, 1)} := by decide
  rw [quantumSpectrumMean_def, hpair, Finset.card_singleton, Finset.sum_singleton,
    quantumPairDist_def]; simp

@[simp, grind =]
theorem quantumSpectralGap_fin_two {n : ℕ} (c : Fin 2 → EuclideanSpace ℝ (Fin n)) :
    quantumSpectralGap c = 0 := by
  rw [quantumSpectralGap_def, quantumSpectrumMax_fin_two, quantumSpectrumMin_fin_two, sub_self]

/-- In the single-quantum regime ($m = 2$), $\min \Sigma_\tau = 1 - I_{1\text{-NN}}(T)$. -/
theorem quantumSpectrumMin_fin_two_eq_one_sub_firstNNIntegration {n : ℕ}
    (c : Fin 2 → EuclideanSpace ℝ (Fin n)) :
    quantumSpectrumMin c = 1 - firstNNIntegration c := by
  rw [quantumSpectrumMin_fin_two, cosineDist_def, firstNNIntegration_fin_two]

/-- For three quantum centroids ($m = 3$),
$\mathrm{mean}\, \Sigma_\tau = 1 - \frac{1}{2}(I_{1\text{-NN}}(c) + I_{2\text{-NN}}(c))$. -/
theorem quantumSpectrumMean_fin_three_eq {n : ℕ} (c : Fin 3 → EuclideanSpace ℝ (Fin n)) :
    quantumSpectrumMean c = 1 - (firstNNIntegration c + secondNNIntegration c) / 2 := by
  have hpair : quantumPairFinset 3 = {(0, 1), (0, 2), (1, 2)} := by decide
  have hcard : ({(0, 1), (0, 2), (1, 2)} : Finset (Fin 3 × Fin 3)).card = 3 := by decide
  rw [quantumSpectrumMean_def, hpair, hcard, Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [quantumPairDist_def, cosineDist_def]
  linarith [firstNNIntegration_add_secondNNIntegration_fin_three c]

/-! ### Concrete Non-Vacuity Witnesses -/

/-- Concrete $\tau$-saturated 3-segment orthogonal unit cloud in $\mathbb{R}^3$. -/
def orthoThreeCloud : Fin 3 → EuclideanSpace ℝ (Fin 3) :=
  fun i ↦ EuclideanSpace.single i (1 : ℝ)

theorem orthoThreeCloud_def (i : Fin 3) :
    orthoThreeCloud i = EuclideanSpace.single i (1 : ℝ) := by rfl

/-- Every segment of `orthoThreeCloud` is nonzero. -/
theorem orthoThreeCloud_ne_zero (i : Fin 3) : orthoThreeCloud i ≠ 0 := by
  intro h
  have hn : ‖orthoThreeCloud i‖ = 1 := by
    rw [orthoThreeCloud_def]; exact EuclideanSpace.orthonormal_single.1 i
  rw [h, norm_zero] at hn; norm_num at hn

/-- Pairwise cosine distance between distinct vectors in `orthoThreeCloud` equals `1`. -/
theorem cosineDist_orthoThreeCloud {i j : Fin 3} (hij : i ≠ j) :
    cosineDist (orthoThreeCloud i) (orthoThreeCloud j) = 1 := by
  rw [orthoThreeCloud_def, orthoThreeCloud_def,
    cosineDist_of_norm_eq_one (EuclideanSpace.orthonormal_single.1 i)
      (EuclideanSpace.orthonormal_single.1 j),
    EuclideanSpace.orthonormal_single.2 hij, sub_zero]

/-- `orthoThreeCloud` is $\tau$-deduplicated at $\tau = 7/10$. -/
theorem isTauDeduplicated_orthoThreeCloud : IsTauDeduplicated (7 / 10) orthoThreeCloud :=
  fun _ _ hij ↦ by rw [cosineDist_orthoThreeCloud hij]; norm_num

/-- Concrete `TauQuantumClustering` of `orthoThreeCloud` at $\tau = 7/10$, realizing the
$\tau$-saturated ($m_\tau = k = 3$) multi-quantum regime. -/
def orthoThreeClustering : TauQuantumClustering (7 / 10) orthoThreeCloud :=
  TauQuantumClustering.ofSaturated (by norm_num) orthoThreeCloud_ne_zero
    isTauDeduplicated_orthoThreeCloud

@[simp, grind =]
theorem orthoThreeClustering_quantumCount : orthoThreeClustering.quantumCount = 3 := by rfl

private lemma orthoThreeClustering_centroids_eq (i : Fin orthoThreeClustering.quantumCount) :
    orthoThreeClustering.centroids i =
      orthoThreeCloud ⟨i.val, Nat.lt_of_lt_of_eq i.isLt orthoThreeClustering_quantumCount⟩ := by
  let j : Fin 3 := ⟨i.val, Nat.lt_of_lt_of_eq i.isLt orthoThreeClustering_quantumCount⟩
  rw [TauQuantumClustering.centroids_def]
  have hf : orthoThreeClustering.cluster i = {j} := by
    ext r
    simp only [TauQuantumClustering.cluster_def, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton, Fin.ext_iff, j]; rfl
  have hn : ‖orthoThreeCloud j‖ = 1 := by
    rw [orthoThreeCloud_def]; exact EuclideanSpace.orthonormal_single.1 j
  rw [hf, clusterCentroid_singleton, unitNormalize_def, hn, inv_one, one_smul]

/-- `orthoThreeClustering` lies in the multi-quantum regime ($m_\tau = 3$) and is $\tau$-saturated
($\rho_{7/10} = 1$) with spectrum `{1}` and zero spectral gap. -/
theorem orthoThreeClustering_properties :
    IsMultiQuantumRegime orthoThreeClustering.quantumCount ∧
      IsTauSaturated orthoThreeClustering.quantumCount 3 ∧
      quantumSpectrumMin orthoThreeClustering.centroids = 1 ∧
      quantumSpectralGap orthoThreeClustering.centroids = 0 := by
  have hne : (quantumSpectrumFinset orthoThreeClustering.centroids).Nonempty :=
    (quantumSpectrumFinset_nonempty_iff _).mpr
      (by rw [orthoThreeClustering_quantumCount]; decide)
  have hset : quantumSpectrumFinset orthoThreeClustering.centroids = {1} := by
    ext x
    simp only [quantumSpectrumFinset_def, Finset.mem_image, mem_quantumPairFinset,
      Finset.mem_singleton, Prod.exists]
    constructor
    · rintro ⟨a, b, hab, rfl⟩
      rw [quantumPairDist_def, orthoThreeClustering_centroids_eq a,
        orthoThreeClustering_centroids_eq b]
      exact cosineDist_orthoThreeCloud fun h ↦ hab.ne (Fin.ext (congrArg Fin.val h))
    · rintro rfl
      refine ⟨⟨0, by rw [orthoThreeClustering_quantumCount]; decide⟩,
        ⟨1, by rw [orthoThreeClustering_quantumCount]; decide⟩, by decide, ?_⟩
      rw [quantumPairDist_def, orthoThreeClustering_centroids_eq _,
        orthoThreeClustering_centroids_eq _]
      exact cosineDist_orthoThreeCloud (by decide)
  refine ⟨by rw [orthoThreeClustering_quantumCount]; exact isMultiQuantumRegime_three,
    (isTauSaturated_iff_eq (by decide)).mpr orthoThreeClustering_quantumCount, ?_, ?_⟩
  · rw [quantumSpectrumMin_def]; split_ifs; simp_rw [hset]; exact Finset.min'_singleton _
  · rw [quantumSpectralGap_def, quantumSpectrumMax_def, quantumSpectrumMin_def]
    split_ifs; simp_rw [hset]; rw [Finset.max'_singleton, Finset.min'_singleton, sub_self]

/-- Concrete 4-segment redundant embedding cloud in $\mathbb{R}^3$ where segments `0` and `1`
merge into `(1, 0, 0)` at $\tau = 7/10$, while segments `2` and `3` remain distinct quanta. -/
def redundantMergeCloud : Fin 4 → EuclideanSpace ℝ (Fin 3) :=
  ![WithLp.toLp 2 ![(12 / 13 : ℝ), (5 / 13 : ℝ), 0],
    WithLp.toLp 2 ![(12 / 13 : ℝ), -(5 / 13 : ℝ), 0],
    WithLp.toLp 2 ![0, 1, 0], WithLp.toLp 2 ![0, 0, 1]]

theorem redundantMergeCloud_def :
    redundantMergeCloud =
      ![WithLp.toLp 2 ![(12 / 13 : ℝ), (5 / 13 : ℝ), 0],
        WithLp.toLp 2 ![(12 / 13 : ℝ), -(5 / 13 : ℝ), 0],
        WithLp.toLp 2 ![0, 1, 0], WithLp.toLp 2 ![0, 0, 1]] := by rfl

private lemma norm_toLp3 {x y z : ℝ} (hsq : x ^ 2 + y ^ 2 + z ^ 2 = 1) :
    ‖WithLp.toLp 2 ![x, y, z]‖ = 1 := by
  have h : ‖WithLp.toLp 2 ![x, y, z]‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]; simpa using hsq
  nlinarith [norm_nonneg (WithLp.toLp 2 ![x, y, z])]

private lemma cosineDist_toLp3 {x₁ y₁ z₁ x₂ y₂ z₂ : ℝ}
    (h₁ : x₁ ^ 2 + y₁ ^ 2 + z₁ ^ 2 = 1) (h₂ : x₂ ^ 2 + y₂ ^ 2 + z₂ ^ 2 = 1) :
    cosineDist (WithLp.toLp 2 ![x₁, y₁, z₁]) (WithLp.toLp 2 ![x₂, y₂, z₂]) =
      1 - (x₁ * x₂ + y₁ * y₂ + z₁ * z₂) := by
  rw [cosineDist_of_norm_eq_one (norm_toLp3 h₁) (norm_toLp3 h₂), EuclideanSpace.inner_toLp_toLp,
    dotProduct, Fin.sum_univ_three]
  simp only [star_trivial, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring

private lemma redundantMergeCentroid_eq (j : Fin 3) :
    clusterCentroid redundantMergeCloud
        (Finset.univ.filter fun r : Fin 4 ↦ (![0, 0, 1, 2] : Fin 4 → Fin 3) r = j) =
      (![WithLp.toLp 2 ![(1 : ℝ), 0, 0], WithLp.toLp 2 ![0, (1 : ℝ), 0],
        WithLp.toLp 2 ![0, 0, (1 : ℝ)]] : Fin 3 → EuclideanSpace ℝ (Fin 3)) j := by
  have hj : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> simp
  rcases hj with rfl | rfl | rfl
  · have hf : (Finset.univ.filter fun r : Fin 4 ↦ (![0, 0, 1, 2] : Fin 4 → Fin 3) r = 0) =
        {0, 1} := by decide
    have hsum :
        redundantMergeCloud 0 + redundantMergeCloud 1 = WithLp.toLp 2 ![(24 / 13 : ℝ), 0, 0] := by
      ext i; fin_cases i <;> simp [redundantMergeCloud]; norm_num
    have hsq : ‖WithLp.toLp 2 ![(24 / 13 : ℝ), 0, 0]‖ ^ 2 = (24 / 13) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]; norm_num
    have hnorm : ‖WithLp.toLp 2 ![(24 / 13 : ℝ), 0, 0]‖ = 24 / 13 := by
      nlinarith [norm_nonneg (WithLp.toLp 2 ![(24 / 13 : ℝ), 0, 0])]
    rw [hf, clusterCentroid_def, Finset.sum_pair (by decide), hsum, unitNormalize_def, hnorm]
    ext i; fin_cases i <;> simp
  · rw [show (Finset.univ.filter fun r : Fin 4 ↦ (![0, 0, 1, 2] : Fin 4 → Fin 3) r = 1) = {2}
        from by decide, clusterCentroid_singleton, unitNormalize_def]
    change (‖WithLp.toLp 2 ![0, (1 : ℝ), 0]‖)⁻¹ • WithLp.toLp 2 ![0, (1 : ℝ), 0] = _
    rw [norm_toLp3 (by norm_num), inv_one, one_smul]; rfl
  · rw [show (Finset.univ.filter fun r : Fin 4 ↦ (![0, 0, 1, 2] : Fin 4 → Fin 3) r = 2) = {3}
        from by decide, clusterCentroid_singleton, unitNormalize_def]
    change (‖WithLp.toLp 2 ![0, 0, (1 : ℝ)]‖)⁻¹ • WithLp.toLp 2 ![0, 0, (1 : ℝ)] = _
    rw [norm_toLp3 (by norm_num), inv_one, one_smul]; rfl

/-- Concrete `TauQuantumClustering` of `redundantMergeCloud` at $\tau = 7/10$, merging segments
`0` and `1` into `(1, 0, 0)` and leaving `3` quanta across `4` segments. -/
def redundantMergeClustering : TauQuantumClustering (7 / 10) redundantMergeCloud where
  quantumCount := 3
  assign := (![0, 0, 1, 2] : Fin 4 → Fin 3)
  assign_surjective j := by fin_cases j <;> [exact ⟨0, rfl⟩; exact ⟨2, rfl⟩; exact ⟨3, rfl⟩]
  deduplicated := fun i j hij ↦ by
    change 1 - 7 / 10 ≤ cosineDist (clusterCentroid redundantMergeCloud _)
      (clusterCentroid redundantMergeCloud _)
    rw [redundantMergeCentroid_eq i, redundantMergeCentroid_eq j]
    have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
    have hj : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> simp
    rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl <;>
      first | exact False.elim (hij rfl) |
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    all_goals rw [cosineDist_toLp3 (by norm_num) (by norm_num)]; norm_num
  within_threshold := fun r ↦ by
    rw [redundantMergeCentroid_eq ((![0, 0, 1, 2] : Fin 4 → Fin 3) r)]
    have hr : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by fin_cases r <;> simp
    rcases hr with rfl | rfl | rfl | rfl <;>
      dsimp only [redundantMergeCloud, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    all_goals rw [cosineDist_toLp3 (by norm_num) (by norm_num)]; norm_num

@[simp, grind =]
theorem redundantMergeClustering_quantumCount : redundantMergeClustering.quantumCount = 3 := by rfl

/-- `redundantMergeClustering` realizes a $\tau$-redundant ($3/4 < 1$) multi-quantum
($m_\tau = 3$) clustering with quantum density $3/4$. -/
theorem redundantMergeClustering_properties :
    IsMultiQuantumRegime redundantMergeClustering.quantumCount ∧
      IsTauRedundant redundantMergeClustering.quantumCount 4 ∧
      quantumDensity redundantMergeClustering.quantumCount 4 = 3 / 4 := by
  refine ⟨by rw [redundantMergeClustering_quantumCount]; exact isMultiQuantumRegime_three,
    (isTauRedundant_iff_lt (by decide)).mpr (by rw [redundantMergeClustering_quantumCount]; decide),
    ?_⟩
  rw [redundantMergeClustering_quantumCount, quantumDensity_def]; norm_num

end Papers.arxiv_2606_11222

end
