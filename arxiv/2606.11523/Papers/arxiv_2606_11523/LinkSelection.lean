module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammed Saif, Shahrokh Valaee, "Maximizing
   Connectivity of Uplink RIS-Assisted UAV Networks", arXiv:2606.11523 (v1),
   https://arxiv.org/abs/2606.11523. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_11523.NetworkModel

import Mathlib.Tactic.Positivity

/-!
# Perturbation Bounds and Greedy UE-RIS-UAV Link Selection

Formalization of Section IV-A (`\label{prep1}`, Proposition 1 and the perturbation greedy
link-selection algorithm) of Mohammed Saif and Shahrokh Valaee, *Maximizing Connectivity of Uplink
RIS-Assisted UAV Networks* (`arXiv:2606.11523v1`), proved under standard Lean axioms on top of
`Papers.arxiv_2606_11523.NetworkModel`:

1. **Proposition 1**: First-order upper bounds on $\lambda_2(\mathbf{L}')$
   after adding a single edge, a reliability-bounded RIS link with prefactor $\mathcal{R}_k$, or
   a star family of RIS links from a selected UE $m$ to UAVs $k \in S$.
2. **Perturbation greedy link selection**: Squared Fiedler distance $W_{mk} = (v_m - v_k)^2$,
   gain metric $\mathcal{R}_k W_{mk}$, greedy maximization over remaining feasible schedules,
   stepwise monotonicity and Proposition 1 upper bound, and iterative `greedyLinkSequence` up to
   $K_{\mathrm{RIS}}$ links respecting single-UE association and distinct UAVs.
3. **Concrete 5-node witness (`sampleUavNetwork`)**: Connectedness, strictly positive greedy gain
   metric, and Proposition 1 sandwich bounds on `sampleUavNetwork`.

## Source correspondence

Corresponds to `Globecom2027.tex`, Section IV-A (`\label{prep1}`,
lines 393–411).
-/

@[expose] public section

namespace Papers.arxiv_2606_11523

/-! ### 1. Fiedler Vector and Proposition 1 -/

section FiedlerPerturbation

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Unit mean-zero Fiedler eigenvector $\mathbf{v}$ associated with $\lambda_2(\mathbf{L})$ on
any nontrivial finite weighted network `N`. -/
noncomputable def fiedlerVector [Nontrivial V]
    (N : ElectricalNetwork.ResistorNetwork V) : V → ℝ :=
  Classical.choose N.exists_unit_eigenvector_algebraicConnectivity

/-- Definitional unfolding of `fiedlerVector`. -/
lemma fiedlerVector_def [Nontrivial V] (N : ElectricalNetwork.ResistorNetwork V) :
    fiedlerVector N = Classical.choose N.exists_unit_eigenvector_algebraicConnectivity := rfl

/-- Unit Euclidean norm $\|\mathbf{v}\|_2^2 = 1$ of `fiedlerVector N`. -/
theorem fiedlerVector_sum_sq [Nontrivial V] (N : ElectricalNetwork.ResistorNetwork V) :
    (∑ x : V, fiedlerVector N x ^ 2) = 1 :=
  (Classical.choose_spec N.exists_unit_eigenvector_algebraicConnectivity).1

/-- Zero-sum orthogonality $\mathbf{1}^T \mathbf{v} = 0$ of `fiedlerVector N`. -/
theorem fiedlerVector_sum [Nontrivial V] (N : ElectricalNetwork.ResistorNetwork V) :
    (∑ x : V, fiedlerVector N x) = 0 :=
  (Classical.choose_spec N.exists_unit_eigenvector_algebraicConnectivity).2.1

/-- Eigenvalue equation $\mathbf{L}\mathbf{v} = \lambda_2(\mathbf{L})\mathbf{v}$ for
`fiedlerVector N`. -/
theorem fiedlerVector_eig [Nontrivial V] (N : ElectricalNetwork.ResistorNetwork V) :
    N.laplacianMatrix.mulVec (fiedlerVector N) =
      N.algebraicConnectivity • fiedlerVector N :=
  (Classical.choose_spec N.exists_unit_eigenvector_algebraicConnectivity).2.2

/-- Rayleigh Dirichlet energy equality for `fiedlerVector N`. -/
theorem fiedlerVector_dirichletEnergy [Nontrivial V]
    (N : ElectricalNetwork.ResistorNetwork V) :
    (1 / 2 : ℝ) * ∑ x : V, ∑ y : V,
        N.conductance x y * (fiedlerVector N x - fiedlerVector N y) ^ 2 =
      N.algebraicConnectivity := by
  rw [← N.dotProduct_laplacianMatrix_mulVec_eq_half_sum_sq, fiedlerVector_eig,
    dotProduct_smul, smul_eq_mul]
  have hdot : fiedlerVector N ⬝ᵥ fiedlerVector N = 1 := by
    simpa [dotProduct, sq] using fiedlerVector_sum_sq N
  rw [hdot, mul_one]

/-- Proposition 1 (`\label{prep1}`, single-edge form): adding an undirected edge `(u, w)` of
nonnegative weight `w₀` increases the algebraic connectivity by at most `w₀ * (v u - v w) ^ 2`
for any unit mean-zero Fiedler vector `v` of `N`. -/
theorem fiedlerValue_add_singleEdge_le (N : ElectricalNetwork.ResistorNetwork V)
    {u w : V} (huw : u ≠ w) (w₀ : ℝ) (hw₀ : 0 ≤ w₀) {v : V → ℝ}
    (hv1 : (∑ x : V, v x ^ 2) = 1) (hv0 : (∑ x : V, v x) = 0)
    (hray : (1 / 2 : ℝ) * ∑ x : V, ∑ y : V, N.conductance x y * (v x - v y) ^ 2 =
      N.algebraicConnectivity) :
    (augmentNetwork N (ElectricalNetwork.singleEdgeNetwork V u w w₀ hw₀)).algebraicConnectivity ≤
      N.algebraicConnectivity + w₀ * (v u - v w) ^ 2 := by
  rw [augmentNetwork_def]
  exact N.algebraicConnectivity_add_singleEdge_le huw w₀ hw₀ hv1 hv0 hray

/-- Proposition 1 (`\label{prep1}`, eigenvector form): single-edge perturbation upper bound
expressed directly in terms of a unit mean-zero eigenvector `v` of `N.laplacianMatrix`. -/
theorem fiedlerValue_add_singleEdge_le_of_eigenvector (N : ElectricalNetwork.ResistorNetwork V)
    {u w : V} (huw : u ≠ w) (w₀ : ℝ) (hw₀ : 0 ≤ w₀) {v : V → ℝ}
    (hv1 : (∑ x : V, v x ^ 2) = 1) (hv0 : (∑ x : V, v x) = 0)
    (heig : N.laplacianMatrix.mulVec v = N.algebraicConnectivity • v) :
    (augmentNetwork N (ElectricalNetwork.singleEdgeNetwork V u w w₀ hw₀)).algebraicConnectivity ≤
      N.algebraicConnectivity + w₀ * (v u - v w) ^ 2 := by
  have hray : (1 / 2 : ℝ) * ∑ x : V, ∑ y : V, N.conductance x y * (v x - v y) ^ 2 =
      N.algebraicConnectivity := by
    rw [← N.dotProduct_laplacianMatrix_mulVec_eq_half_sum_sq, heig, dotProduct_smul, smul_eq_mul]
    have hdot : v ⬝ᵥ v = 1 := by simpa [dotProduct, sq] using hv1
    rw [hdot, mul_one]
  exact fiedlerValue_add_singleEdge_le N huw w₀ hw₀ hv1 hv0 hray

end FiedlerPerturbation

section RisLinks

/-- Proposition 1 (`\label{prep1}`, node-reliability form): for a UE `m` and UAV `k`, adding an
RIS link `(Sum.inl m, Sum.inr k)` of weight `w₀ ∈ [0, \mathcal{R}_k]` satisfies
$\lambda_2(\mathbf{L}') \le \lambda_2(\mathbf{L}) + \mathcal{R}_k (v_m - v_k)^2$. -/
theorem fiedlerValue_add_risLink_le_reliability {M K : ℕ}
    (N : ElectricalNetwork.ResistorNetwork (Fin M ⊕ Fin K))
    (m : Fin M) (k : Fin K) (w₀ : ℝ) (hw₀ : 0 ≤ w₀)
    (hw₀_le : w₀ ≤ nodeReliability N (Sum.inr k)) {v : Fin M ⊕ Fin K → ℝ}
    (hv1 : (∑ x : Fin M ⊕ Fin K, v x ^ 2) = 1)
    (hv0 : (∑ x : Fin M ⊕ Fin K, v x) = 0)
    (hray : (1 / 2 : ℝ) * ∑ x : Fin M ⊕ Fin K, ∑ y : Fin M ⊕ Fin K,
      N.conductance x y * (v x - v y) ^ 2 = N.algebraicConnectivity) :
    (augmentNetwork N (ElectricalNetwork.singleEdgeNetwork (Fin M ⊕ Fin K)
      (Sum.inl m) (Sum.inr k) w₀ hw₀)).algebraicConnectivity ≤
      N.algebraicConnectivity + nodeReliability N (Sum.inr k) *
        (v (Sum.inl m) - v (Sum.inr k)) ^ 2 := by
  have hbase := fiedlerValue_add_singleEdge_le N (Sum.inl_ne_inr : Sum.inl m ≠ Sum.inr k)
    w₀ hw₀ hv1 hv0 hray
  have hmul : w₀ * (v (Sum.inl m) - v (Sum.inr k)) ^ 2 ≤
      nodeReliability N (Sum.inr k) * (v (Sum.inl m) - v (Sum.inr k)) ^ 2 :=
    mul_le_mul_of_nonneg_right hw₀_le (sq_nonneg _)
  linarith

/-- Corollary of `fiedlerValue_add_risLink_le_reliability` when the added RIS link carries
exact weight $\mathcal{R}_k = \mathrm{nodeReliability}\ N\ (\mathrm{inr}\ k)$. -/
theorem fiedlerValue_add_risLink_reliabilityWeight_le {M K : ℕ}
    (N : ElectricalNetwork.ResistorNetwork (Fin M ⊕ Fin K))
    (m : Fin M) (k : Fin K) {v : Fin M ⊕ Fin K → ℝ}
    (hv1 : (∑ x : Fin M ⊕ Fin K, v x ^ 2) = 1)
    (hv0 : (∑ x : Fin M ⊕ Fin K, v x) = 0)
    (hray : (1 / 2 : ℝ) * ∑ x : Fin M ⊕ Fin K, ∑ y : Fin M ⊕ Fin K,
      N.conductance x y * (v x - v y) ^ 2 = N.algebraicConnectivity) :
    (augmentNetwork N (ElectricalNetwork.singleEdgeNetwork (Fin M ⊕ Fin K)
      (Sum.inl m) (Sum.inr k) (nodeReliability N (Sum.inr k))
      (nodeReliability_nonneg N (Sum.inr k)))).algebraicConnectivity ≤
      N.algebraicConnectivity + nodeReliability N (Sum.inr k) *
        (v (Sum.inl m) - v (Sum.inr k)) ^ 2 :=
  fiedlerValue_add_risLink_le_reliability N m k (nodeReliability N (Sum.inr k))
    (nodeReliability_nonneg N (Sum.inr k)) le_rfl hv1 hv0 hray

/-- Star network of RIS-assisted edges connecting selected UE `m` to every UAV `k ∈ S` with
nonnegative edge weights `w k`. -/
def risLinkStarNetwork {M K : ℕ} (m : Fin M) (S : Finset (Fin K))
    (w : Fin K → ℝ) (hw : ∀ k ∈ S, 0 ≤ w k) :
    ElectricalNetwork.ResistorNetwork (Fin M ⊕ Fin K) where
  conductance x y :=
    match x, y with
    | Sum.inl m', Sum.inr k => if h : m' = m ∧ k ∈ S then w k else 0
    | Sum.inr k, Sum.inl m' => if h : m' = m ∧ k ∈ S then w k else 0
    | _, _ => 0
  conductance_nonneg x y := by
    cases x <;> cases y <;> dsimp
    · exact le_rfl
    · split_ifs with h
      · exact hw _ h.2
      · exact le_rfl
    · split_ifs with h
      · exact hw _ h.2
      · exact le_rfl
    · exact le_rfl
  conductance_symm x y := by cases x <;> cases y <;> rfl
  conductance_self x := by cases x <;> rfl

@[simp, grind =]
lemma risLinkStarNetwork_conductance_inl_inl {M K : ℕ} (m : Fin M) (S : Finset (Fin K))
    (w : Fin K → ℝ) (hw : ∀ k ∈ S, 0 ≤ w k) (m₁ m₂ : Fin M) :
    (risLinkStarNetwork m S w hw).conductance (Sum.inl m₁) (Sum.inl m₂) = 0 := rfl

@[simp, grind =]
lemma risLinkStarNetwork_conductance_inr_inr {M K : ℕ} (m : Fin M) (S : Finset (Fin K))
    (w : Fin K → ℝ) (hw : ∀ k ∈ S, 0 ≤ w k) (k₁ k₂ : Fin K) :
    (risLinkStarNetwork m S w hw).conductance (Sum.inr k₁) (Sum.inr k₂) = 0 := rfl

@[simp, grind =]
lemma risLinkStarNetwork_conductance_inl_inr {M K : ℕ} (m : Fin M) (S : Finset (Fin K))
    (w : Fin K → ℝ) (hw : ∀ k ∈ S, 0 ≤ w k) (m' : Fin M) (k : Fin K) :
    (risLinkStarNetwork m S w hw).conductance (Sum.inl m') (Sum.inr k) =
      if m' = m ∧ k ∈ S then w k else 0 := rfl

@[simp, grind =]
lemma risLinkStarNetwork_conductance_inr_inl {M K : ℕ} (m : Fin M) (S : Finset (Fin K))
    (w : Fin K → ℝ) (hw : ∀ k ∈ S, 0 ≤ w k) (k : Fin K) (m' : Fin M) :
    (risLinkStarNetwork m S w hw).conductance (Sum.inr k) (Sum.inl m') =
      if m' = m ∧ k ∈ S then w k else 0 := rfl

/-- A singleton RIS star network `{k}` coincides with `ElectricalNetwork.singleEdgeNetwork`. -/
lemma risLinkStarNetwork_singleton {M K : ℕ} (m : Fin M) (k : Fin K)
    (w : Fin K → ℝ) (hw : ∀ k' ∈ ({k} : Finset (Fin K)), 0 ≤ w k') :
    risLinkStarNetwork m {k} w hw =
      ElectricalNetwork.singleEdgeNetwork (Fin M ⊕ Fin K) (Sum.inl m) (Sum.inr k)
        (w k) (hw k (Finset.mem_singleton_self k)) := by
  ext x y
  rcases x with m₁ | k₁ <;> rcases y with m₂ | k₂
  · simp [ElectricalNetwork.singleEdgeNetwork_conductance]
  · simp only [risLinkStarNetwork_conductance_inl_inr, Finset.mem_singleton,
      ElectricalNetwork.singleEdgeNetwork_conductance, Sum.inl_ne_inr, ite_false,
      Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, and_false, or_false]
    by_cases hm : m₁ = m <;> by_cases hk : k₂ = k <;> simp [hm, hk]
  · simp only [risLinkStarNetwork_conductance_inr_inl, Finset.mem_singleton,
      ElectricalNetwork.singleEdgeNetwork_conductance, Sum.inl_ne_inr, ite_false,
      Sum.inr.injEq, Sum.inl.injEq, reduceCtorEq, and_false, false_or]
    by_cases hm : m₂ = m <;> by_cases hk : k₁ = k <;> simp [hm, hk]
  · simp [ElectricalNetwork.singleEdgeNetwork_conductance]

/-- Dirichlet energy of `risLinkStarNetwork m S w hw` equals
$\sum_{k \in S} w_k (v_m - v_k)^2$. -/
theorem dirichletEnergy_risLinkStarNetwork {M K : ℕ} (m : Fin M) (S : Finset (Fin K))
    (w : Fin K → ℝ) (hw : ∀ k ∈ S, 0 ≤ w k) (v : Fin M ⊕ Fin K → ℝ) :
    (risLinkStarNetwork m S w hw).dirichletEnergy v =
      ∑ k ∈ S, w k * (v (Sum.inl m) - v (Sum.inr k)) ^ 2 := by
  rw [ElectricalNetwork.ResistorNetwork.dirichletEnergy_eq_half_sum_sq]
  have hrow_inl : ∀ m' : Fin M,
      (∑ y : Fin M ⊕ Fin K, (risLinkStarNetwork m S w hw).conductance (Sum.inl m') y *
        (v (Sum.inl m') - v y) ^ 2) =
      if m' = m then ∑ k ∈ S, w k * (v (Sum.inl m) - v (Sum.inr k)) ^ 2 else 0 := fun m' ↦ by
    rw [Fintype.sum_sum_type]
    simp only [risLinkStarNetwork_conductance_inl_inl, zero_mul, Finset.sum_const_zero, zero_add,
      risLinkStarNetwork_conductance_inl_inr]
    rcases eq_or_ne m' m with rfl | hm'
    · simp only [true_and, ite_true, ite_mul, zero_mul]
      rw [← Finset.sum_filter]
      exact Finset.sum_congr (by ext k; simp) fun _ _ ↦ rfl
    · simp [hm']
  have hrow_inr : ∀ k : Fin K,
      (∑ y : Fin M ⊕ Fin K, (risLinkStarNetwork m S w hw).conductance (Sum.inr k) y *
        (v (Sum.inr k) - v y) ^ 2) =
      if k ∈ S then w k * (v (Sum.inl m) - v (Sum.inr k)) ^ 2 else 0 := fun k ↦ by
    rw [Fintype.sum_sum_type]
    simp only [risLinkStarNetwork_conductance_inr_inr, zero_mul, Finset.sum_const_zero, add_zero,
      risLinkStarNetwork_conductance_inr_inl]
    by_cases hk : k ∈ S
    · simp only [hk, and_true, ite_true]
      rw [Finset.sum_eq_single m]
      · simp only [ite_true]; ring
      · intro m' _ hm'; simp [hm']
      · exact fun hm ↦ False.elim (hm (Finset.mem_univ m))
    · simp [hk]
  rw [Fintype.sum_sum_type]
  simp_rw [hrow_inl, hrow_inr]
  have h1 : (∑ m' : Fin M,
      if m' = m then ∑ k ∈ S, w k * (v (Sum.inl m) - v (Sum.inr k)) ^ 2 else 0) =
      ∑ k ∈ S, w k * (v (Sum.inl m) - v (Sum.inr k)) ^ 2 := by simp
  have h2 : (∑ k : Fin K, if k ∈ S then w k * (v (Sum.inl m) - v (Sum.inr k)) ^ 2 else 0) =
      ∑ k ∈ S, w k * (v (Sum.inl m) - v (Sum.inr k)) ^ 2 := by
    rw [← Finset.sum_filter]
    exact Finset.sum_congr (by ext k; simp) fun _ _ ↦ rfl
  rw [h1, h2]
  ring

/-- Multi-link extension of Proposition 1: adding a family of RIS-assisted
links from UE `m` to UAVs `k ∈ S` with weights `w k ≥ 0` satisfies
$\lambda_2(\mathbf{L}') \le \lambda_2(\mathbf{L}) + \sum_{k \in S} w_k (v_m - v_k)^2$. -/
theorem fiedlerValue_add_risLinks_le {M K : ℕ}
    (N : ElectricalNetwork.ResistorNetwork (Fin M ⊕ Fin K))
    (m : Fin M) (S : Finset (Fin K)) (w : Fin K → ℝ) (hw : ∀ k ∈ S, 0 ≤ w k)
    {v : Fin M ⊕ Fin K → ℝ}
    (hv1 : (∑ x : Fin M ⊕ Fin K, v x ^ 2) = 1)
    (hv0 : (∑ x : Fin M ⊕ Fin K, v x) = 0)
    (hray : (1 / 2 : ℝ) * ∑ x : Fin M ⊕ Fin K, ∑ y : Fin M ⊕ Fin K,
      N.conductance x y * (v x - v y) ^ 2 = N.algebraicConnectivity) :
    (augmentNetwork N (risLinkStarNetwork m S w hw)).algebraicConnectivity ≤
      N.algebraicConnectivity + ∑ k ∈ S, w k * (v (Sum.inl m) - v (Sum.inr k)) ^ 2 := by
  rw [augmentNetwork_def]
  have h := N.algebraicConnectivity_add_le (risLinkStarNetwork m S w hw) hv1 hv0 hray
  rwa [← ElectricalNetwork.ResistorNetwork.dirichletEnergy_eq_half_sum_sq,
    dirichletEnergy_risLinkStarNetwork] at h

/-- Multi-link node-reliability version of Proposition 1 when
`w k ≤ nodeReliability N (Sum.inr k)` for each `k ∈ S`. -/
theorem fiedlerValue_add_risLinks_le_reliability {M K : ℕ}
    (N : ElectricalNetwork.ResistorNetwork (Fin M ⊕ Fin K))
    (m : Fin M) (S : Finset (Fin K)) (w : Fin K → ℝ) (hw : ∀ k ∈ S, 0 ≤ w k)
    (hw_le : ∀ k ∈ S, w k ≤ nodeReliability N (Sum.inr k)) {v : Fin M ⊕ Fin K → ℝ}
    (hv1 : (∑ x : Fin M ⊕ Fin K, v x ^ 2) = 1)
    (hv0 : (∑ x : Fin M ⊕ Fin K, v x) = 0)
    (hray : (1 / 2 : ℝ) * ∑ x : Fin M ⊕ Fin K, ∑ y : Fin M ⊕ Fin K,
      N.conductance x y * (v x - v y) ^ 2 = N.algebraicConnectivity) :
    (augmentNetwork N (risLinkStarNetwork m S w hw)).algebraicConnectivity ≤
      N.algebraicConnectivity +
        ∑ k ∈ S, nodeReliability N (Sum.inr k) * (v (Sum.inl m) - v (Sum.inr k)) ^ 2 := by
  have h := fiedlerValue_add_risLinks_le N m S w hw hv1 hv0 hray
  have hsum : (∑ k ∈ S, w k * (v (Sum.inl m) - v (Sum.inr k)) ^ 2) ≤
      ∑ k ∈ S, nodeReliability N (Sum.inr k) * (v (Sum.inl m) - v (Sum.inr k)) ^ 2 :=
    Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_right (hw_le k hk) (sq_nonneg _)
  linarith

end RisLinks

/-! ### 2. Perturbation Greedy Link Selection Algorithm -/

section GreedySelection

/-- Squared Fiedler-vector distance $W_{mk} = (v_m - v_k)^2$ between $\mathrm{UE}_m$ and
$\mathrm{UAV}_k$. -/
def fiedlerDistanceSq {M K : ℕ} (v : Fin M ⊕ Fin K → ℝ) (m : Fin M) (k : Fin K) : ℝ :=
  (v (Sum.inl m) - v (Sum.inr k)) ^ 2

/-- Definitional unfolding of `fiedlerDistanceSq`. -/
lemma fiedlerDistanceSq_def {M K : ℕ} :
    (fiedlerDistanceSq (M := M) (K := K)) =
      fun v m k ↦ (v (Sum.inl m) - v (Sum.inr k)) ^ 2 := rfl

@[simp, grind =]
lemma fiedlerDistanceSq_apply {M K : ℕ} (v : Fin M ⊕ Fin K → ℝ) (m : Fin M) (k : Fin K) :
    fiedlerDistanceSq v m k = (v (Sum.inl m) - v (Sum.inr k)) ^ 2 := rfl

/-- Nonnegativity of $W_{mk}$. -/
lemma fiedlerDistanceSq_nonneg {M K : ℕ} (v : Fin M ⊕ Fin K → ℝ) (m : Fin M) (k : Fin K) :
    0 ≤ fiedlerDistanceSq v m k := sq_nonneg _

/-- Perturbation gain metric $\mathcal{R}_k W_{mk} = \mathcal{R}_k (v_m - v_k)^2$ ranking
candidate UE-RIS-UAV links in the greedy link-selection heuristic. -/
def perturbationGainMetric {M K : ℕ} (R : Fin K → ℝ) (v : Fin M ⊕ Fin K → ℝ)
    (m : Fin M) (k : Fin K) : ℝ :=
  R k * fiedlerDistanceSq v m k

/-- Definitional unfolding of `perturbationGainMetric`. -/
lemma perturbationGainMetric_def {M K : ℕ} :
    (perturbationGainMetric (M := M) (K := K)) =
      fun R v m k ↦ R k * fiedlerDistanceSq v m k := rfl

lemma perturbationGainMetric_eq_mul {M K : ℕ} (R : Fin K → ℝ) (v : Fin M ⊕ Fin K → ℝ)
    (m : Fin M) (k : Fin K) :
    perturbationGainMetric R v m k = R k * fiedlerDistanceSq v m k := rfl

@[simp, grind =]
lemma perturbationGainMetric_apply {M K : ℕ} (R : Fin K → ℝ) (v : Fin M ⊕ Fin K → ℝ)
    (m : Fin M) (k : Fin K) :
    perturbationGainMetric R v m k = R k * (v (Sum.inl m) - v (Sum.inr k)) ^ 2 := rfl

/-- Nonnegativity of the perturbation gain metric when `R k ≥ 0`. -/
lemma perturbationGainMetric_nonneg {M K : ℕ} {R : Fin K → ℝ} (hR : ∀ k, 0 ≤ R k)
    (v : Fin M ⊕ Fin K → ℝ) (m : Fin M) (k : Fin K) :
    0 ≤ perturbationGainMetric R v m k :=
  mul_nonneg (hR k) (fiedlerDistanceSq_nonneg v m k)

/-- Single-step greedy selector returning a feasible link `(m*, k*) ∈ cand` maximizing
`perturbationGainMetric R v m k` over `cand`. -/
noncomputable def greedySelectLink {M K : ℕ} (R : Fin K → ℝ) (v : Fin M ⊕ Fin K → ℝ)
    (cand : Finset (Fin M × Fin K)) (hcand : cand.Nonempty) : Fin M × Fin K :=
  Classical.choose (Finset.exists_max_image cand
    (fun p ↦ perturbationGainMetric R v p.1 p.2) hcand)

/-- Definitional unfolding of `greedySelectLink`. -/
lemma greedySelectLink_def {M K : ℕ} (R : Fin K → ℝ) (v : Fin M ⊕ Fin K → ℝ)
    (cand : Finset (Fin M × Fin K)) (hcand : cand.Nonempty) :
    greedySelectLink R v cand hcand =
      Classical.choose (Finset.exists_max_image cand
        (fun p ↦ perturbationGainMetric R v p.1 p.2) hcand) := rfl

/-- The link chosen by `greedySelectLink` belongs to `cand`. -/
theorem greedySelectLink_mem {M K : ℕ} (R : Fin K → ℝ) (v : Fin M ⊕ Fin K → ℝ)
    (cand : Finset (Fin M × Fin K)) (hcand : cand.Nonempty) :
    greedySelectLink R v cand hcand ∈ cand :=
  (Classical.choose_spec (Finset.exists_max_image cand
    (fun p ↦ perturbationGainMetric R v p.1 p.2) hcand)).1

/-- The link chosen by `greedySelectLink` maximizes `perturbationGainMetric` over `cand`. -/
theorem greedyStep_maximizes_metric {M K : ℕ} (R : Fin K → ℝ) (v : Fin M ⊕ Fin K → ℝ)
    {cand : Finset (Fin M × Fin K)} (hcand : cand.Nonempty)
    {p : Fin M × Fin K} (hp : p ∈ cand) :
    perturbationGainMetric R v p.1 p.2 ≤
      perturbationGainMetric R v (greedySelectLink R v cand hcand).1
        (greedySelectLink R v cand hcand).2 :=
  (Classical.choose_spec (Finset.exists_max_image cand
    (fun q ↦ perturbationGainMetric R v q.1 q.2) hcand)).2 p hp

/-- Nonemptiness of a UE-UAV schedule set witnesses `Nontrivial (Fin M ⊕ Fin K)`. -/
lemma nontrivial_sum_of_prod_nonempty {M K : ℕ}
    {cand : Finset (Fin M × Fin K)} (hcand : cand.Nonempty) :
    Nontrivial (Fin M ⊕ Fin K) := by
  obtain ⟨⟨m, k⟩, _⟩ := hcand
  exact ⟨⟨Sum.inl m, Sum.inr k, Sum.inl_ne_inr⟩⟩

/-- Unit mean-zero Fiedler vector of `N : ResistorNetwork (Fin M ⊕ Fin K)` witnessed by
nonemptiness of `cand`. -/
noncomputable def fiedlerVectorOfNonempty {M K : ℕ}
    (N : ElectricalNetwork.ResistorNetwork (Fin M ⊕ Fin K))
    {cand : Finset (Fin M × Fin K)} (hcand : cand.Nonempty) : Fin M ⊕ Fin K → ℝ :=
  @fiedlerVector (Fin M ⊕ Fin K) _ _ (nontrivial_sum_of_prod_nonempty hcand) N

/-- Whenever `Nontrivial (Fin M ⊕ Fin K)` is in scope, `fiedlerVectorOfNonempty` equals
`fiedlerVector`. -/
lemma fiedlerVectorOfNonempty_eq {M K : ℕ} [Nontrivial (Fin M ⊕ Fin K)]
    (N : ElectricalNetwork.ResistorNetwork (Fin M ⊕ Fin K))
    {cand : Finset (Fin M × Fin K)} (hcand : cand.Nonempty) :
    fiedlerVectorOfNonempty N hcand = fiedlerVector N := rfl

lemma fiedlerVectorOfNonempty_sum_sq {M K : ℕ}
    (N : ElectricalNetwork.ResistorNetwork (Fin M ⊕ Fin K))
    {cand : Finset (Fin M × Fin K)} (hcand : cand.Nonempty) :
    (∑ x : Fin M ⊕ Fin K, fiedlerVectorOfNonempty N hcand x ^ 2) = 1 :=
  @fiedlerVector_sum_sq (Fin M ⊕ Fin K) _ _ (nontrivial_sum_of_prod_nonempty hcand) N

lemma fiedlerVectorOfNonempty_sum {M K : ℕ}
    (N : ElectricalNetwork.ResistorNetwork (Fin M ⊕ Fin K))
    {cand : Finset (Fin M × Fin K)} (hcand : cand.Nonempty) :
    (∑ x : Fin M ⊕ Fin K, fiedlerVectorOfNonempty N hcand x) = 0 :=
  @fiedlerVector_sum (Fin M ⊕ Fin K) _ _ (nontrivial_sum_of_prod_nonempty hcand) N

lemma fiedlerVectorOfNonempty_dirichletEnergy {M K : ℕ}
    (N : ElectricalNetwork.ResistorNetwork (Fin M ⊕ Fin K))
    {cand : Finset (Fin M × Fin K)} (hcand : cand.Nonempty) :
    (1 / 2 : ℝ) * ∑ x : Fin M ⊕ Fin K, ∑ y : Fin M ⊕ Fin K,
        N.conductance x y * (fiedlerVectorOfNonempty N hcand x -
          fiedlerVectorOfNonempty N hcand y) ^ 2 =
      N.algebraicConnectivity :=
  @fiedlerVector_dirichletEnergy (Fin M ⊕ Fin K) _ _
    (nontrivial_sum_of_prod_nonempty hcand) N

/-- Single-step link chosen using the Fiedler vector of the current network `N`. -/
noncomputable def greedyStepLink {M K : ℕ} (R : Fin K → ℝ)
    (N : ElectricalNetwork.ResistorNetwork (Fin M ⊕ Fin K))
    {cand : Finset (Fin M × Fin K)} (hcand : cand.Nonempty) : Fin M × Fin K :=
  greedySelectLink R (fiedlerVectorOfNonempty N hcand) cand hcand

lemma greedyStepLink_def {M K : ℕ} (R : Fin K → ℝ)
    (N : ElectricalNetwork.ResistorNetwork (Fin M ⊕ Fin K))
    {cand : Finset (Fin M × Fin K)} (hcand : cand.Nonempty) :
    greedyStepLink R N hcand =
      greedySelectLink R (fiedlerVectorOfNonempty N hcand) cand hcand := rfl

theorem greedyStepLink_mem {M K : ℕ} (R : Fin K → ℝ)
    (N : ElectricalNetwork.ResistorNetwork (Fin M ⊕ Fin K))
    {cand : Finset (Fin M × Fin K)} (hcand : cand.Nonempty) :
    greedyStepLink R N hcand ∈ cand :=
  greedySelectLink_mem R (fiedlerVectorOfNonempty N hcand) cand hcand

theorem greedyStepLink_maximizes_metric {M K : ℕ} (R : Fin K → ℝ)
    (N : ElectricalNetwork.ResistorNetwork (Fin M ⊕ Fin K))
    {cand : Finset (Fin M × Fin K)} (hcand : cand.Nonempty)
    {p : Fin M × Fin K} (hp : p ∈ cand) :
    perturbationGainMetric R (fiedlerVectorOfNonempty N hcand) p.1 p.2 ≤
      perturbationGainMetric R (fiedlerVectorOfNonempty N hcand)
        (greedyStepLink R N hcand).1 (greedyStepLink R N hcand).2 :=
  greedyStep_maximizes_metric R (fiedlerVectorOfNonempty N hcand) hcand hp

/-- Augmented network produced by one greedy link-addition step on `(N, cand)`. -/
noncomputable def greedyStepNetwork {M K : ℕ} (R : Fin K → ℝ)
    (w : Fin M → Fin K → ℝ) (hw : ∀ m k, 0 ≤ w m k)
    (N : ElectricalNetwork.ResistorNetwork (Fin M ⊕ Fin K))
    {cand : Finset (Fin M × Fin K)} (hcand : cand.Nonempty) :
    ElectricalNetwork.ResistorNetwork (Fin M ⊕ Fin K) :=
  let link := greedyStepLink R N hcand
  augmentNetwork N (ElectricalNetwork.singleEdgeNetwork (Fin M ⊕ Fin K)
    (Sum.inl link.1) (Sum.inr link.2) (w link.1 link.2) (hw link.1 link.2))

lemma greedyStepNetwork_def {M K : ℕ} (R : Fin K → ℝ)
    (w : Fin M → Fin K → ℝ) (hw : ∀ m k, 0 ≤ w m k)
    (N : ElectricalNetwork.ResistorNetwork (Fin M ⊕ Fin K))
    {cand : Finset (Fin M × Fin K)} (hcand : cand.Nonempty) :
    greedyStepNetwork R w hw N hcand =
      augmentNetwork N (ElectricalNetwork.singleEdgeNetwork (Fin M ⊕ Fin K)
        (Sum.inl (greedyStepLink R N hcand).1) (Sum.inr (greedyStepLink R N hcand).2)
        (w (greedyStepLink R N hcand).1 (greedyStepLink R N hcand).2)
        (hw (greedyStepLink R N hcand).1 (greedyStepLink R N hcand).2)) := rfl

/-- Monotonicity: a single greedy link-addition step never decreases the Fiedler value. -/
theorem greedyStep_fiedlerValue_ge {M K : ℕ} (R : Fin K → ℝ)
    (w : Fin M → Fin K → ℝ) (hw : ∀ m k, 0 ≤ w m k)
    (N : ElectricalNetwork.ResistorNetwork (Fin M ⊕ Fin K))
    {cand : Finset (Fin M × Fin K)} (hcand : cand.Nonempty) :
    N.algebraicConnectivity ≤ (greedyStepNetwork R w hw N hcand).algebraicConnectivity := by
  rw [greedyStepNetwork_def]
  exact fiedlerValue_augmentNetwork_ge N _

/-- Proposition 1 upper bound at a greedy step using the current network's Fiedler vector. -/
theorem greedyStep_fiedlerValue_le {M K : ℕ} (R : Fin K → ℝ)
    (w : Fin M → Fin K → ℝ) (hw : ∀ m k, 0 ≤ w m k)
    (N : ElectricalNetwork.ResistorNetwork (Fin M ⊕ Fin K))
    {cand : Finset (Fin M × Fin K)} (hcand : cand.Nonempty) :
    (greedyStepNetwork R w hw N hcand).algebraicConnectivity ≤
      N.algebraicConnectivity +
        w (greedyStepLink R N hcand).1 (greedyStepLink R N hcand).2 *
          fiedlerDistanceSq (fiedlerVectorOfNonempty N hcand)
            (greedyStepLink R N hcand).1 (greedyStepLink R N hcand).2 := by
  rw [greedyStepNetwork_def, fiedlerDistanceSq_apply]
  exact @fiedlerValue_add_singleEdge_le (Fin M ⊕ Fin K) _ _ N
    (Sum.inl (greedyStepLink R N hcand).1) (Sum.inr (greedyStepLink R N hcand).2)
    Sum.inl_ne_inr _ (hw _ _) (fiedlerVectorOfNonempty N hcand)
    (fiedlerVectorOfNonempty_sum_sq N hcand) (fiedlerVectorOfNonempty_sum N hcand)
    (fiedlerVectorOfNonempty_dirichletEnergy N hcand)

/-- Reliability-bounded Proposition 1 upper bound at a greedy step when the added link weight
does not exceed `R link.2`. -/
theorem greedyStep_fiedlerValue_le_of_le {M K : ℕ} (R : Fin K → ℝ)
    (w : Fin M → Fin K → ℝ) (hw : ∀ m k, 0 ≤ w m k)
    (N : ElectricalNetwork.ResistorNetwork (Fin M ⊕ Fin K))
    {cand : Finset (Fin M × Fin K)} (hcand : cand.Nonempty)
    (hw_le : w (greedyStepLink R N hcand).1 (greedyStepLink R N hcand).2 ≤
      R (greedyStepLink R N hcand).2) :
    (greedyStepNetwork R w hw N hcand).algebraicConnectivity ≤
      N.algebraicConnectivity +
        perturbationGainMetric R (fiedlerVectorOfNonempty N hcand)
          (greedyStepLink R N hcand).1 (greedyStepLink R N hcand).2 := by
  have hbase := greedyStep_fiedlerValue_le R w hw N hcand
  have hmul : w (greedyStepLink R N hcand).1 (greedyStepLink R N hcand).2 *
      fiedlerDistanceSq (fiedlerVectorOfNonempty N hcand)
        (greedyStepLink R N hcand).1 (greedyStepLink R N hcand).2 ≤
      perturbationGainMetric R (fiedlerVectorOfNonempty N hcand)
        (greedyStepLink R N hcand).1 (greedyStepLink R N hcand).2 := by
    rw [perturbationGainMetric_eq_mul]
    exact mul_le_mul_of_nonneg_right hw_le (fiedlerDistanceSq_nonneg _ _ _)
  linarith

/-- Iterative greedy perturbation link-selection loop (`Globecom2027.tex`, lines 404–410): at each
step, selects `(m*, k*)` maximizing `R k * W_{mk}` using the current Fiedler vector, adds the
edge, restricts remaining candidates to UE `m*` with distinct UAVs `k ≠ k*`, and stops once
`steps` links are established or no feasible links remain. -/
noncomputable def greedyRun {M K : ℕ} (R : Fin K → ℝ)
    (w : Fin M → Fin K → ℝ) (hw : ∀ m k, 0 ≤ w m k) :
    ℕ → ElectricalNetwork.ResistorNetwork (Fin M ⊕ Fin K) →
      Finset (Fin M × Fin K) →
      List (Fin M × Fin K) × ElectricalNetwork.ResistorNetwork (Fin M ⊕ Fin K)
  | 0, N, _ => ([], N)
  | steps + 1, N, cand =>
    if h : cand.Nonempty then
      let link := greedyStepLink R N h
      let N' := greedyStepNetwork R w hw N h
      let cand' := cand.filter fun p ↦ p.1 = link.1 ∧ p.2 ≠ link.2
      let res := greedyRun R w hw steps N' cand'
      (link :: res.1, res.2)
    else
      ([], N)

/-- Ordered sequence of RIS-assisted UE-UAV links selected in at most `kRis` greedy steps. -/
noncomputable def greedyLinkSequence {M K : ℕ} (R : Fin K → ℝ)
    (w : Fin M → Fin K → ℝ) (hw : ∀ m k, 0 ≤ w m k) (kRis : ℕ)
    (N : ElectricalNetwork.ResistorNetwork (Fin M ⊕ Fin K))
    (cand : Finset (Fin M × Fin K)) : List (Fin M × Fin K) :=
  (greedyRun R w hw kRis N cand).1

lemma greedyLinkSequence_def {M K : ℕ} (R : Fin K → ℝ)
    (w : Fin M → Fin K → ℝ) (hw : ∀ m k, 0 ≤ w m k) (kRis : ℕ)
    (N : ElectricalNetwork.ResistorNetwork (Fin M ⊕ Fin K))
    (cand : Finset (Fin M × Fin K)) :
    greedyLinkSequence R w hw kRis N cand = (greedyRun R w hw kRis N cand).1 := rfl

/-- Final augmented network produced after `kRis` greedy link-selection steps. -/
noncomputable def greedyAugmentedNetwork {M K : ℕ} (R : Fin K → ℝ)
    (w : Fin M → Fin K → ℝ) (hw : ∀ m k, 0 ≤ w m k) (kRis : ℕ)
    (N : ElectricalNetwork.ResistorNetwork (Fin M ⊕ Fin K))
    (cand : Finset (Fin M × Fin K)) :
    ElectricalNetwork.ResistorNetwork (Fin M ⊕ Fin K) :=
  (greedyRun R w hw kRis N cand).2

lemma greedyAugmentedNetwork_def {M K : ℕ} (R : Fin K → ℝ)
    (w : Fin M → Fin K → ℝ) (hw : ∀ m k, 0 ≤ w m k) (kRis : ℕ)
    (N : ElectricalNetwork.ResistorNetwork (Fin M ⊕ Fin K))
    (cand : Finset (Fin M × Fin K)) :
    greedyAugmentedNetwork R w hw kRis N cand = (greedyRun R w hw kRis N cand).2 := rfl

@[simp]
lemma greedyLinkSequence_zero {M K : ℕ} (R : Fin K → ℝ)
    (w : Fin M → Fin K → ℝ) (hw : ∀ m k, 0 ≤ w m k)
    (N : ElectricalNetwork.ResistorNetwork (Fin M ⊕ Fin K))
    (cand : Finset (Fin M × Fin K)) :
    greedyLinkSequence R w hw 0 N cand = [] := rfl

lemma greedyLinkSequence_succ_of_nonempty {M K : ℕ} (R : Fin K → ℝ)
    (w : Fin M → Fin K → ℝ) (hw : ∀ m k, 0 ≤ w m k) (steps : ℕ)
    (N : ElectricalNetwork.ResistorNetwork (Fin M ⊕ Fin K))
    {cand : Finset (Fin M × Fin K)} (h : cand.Nonempty) :
    greedyLinkSequence R w hw (steps + 1) N cand =
      greedyStepLink R N h ::
        greedyLinkSequence R w hw steps (greedyStepNetwork R w hw N h)
          (cand.filter fun p ↦ p.1 = (greedyStepLink R N h).1 ∧
            p.2 ≠ (greedyStepLink R N h).2) := by
  rw [greedyLinkSequence, greedyRun, dite_eq_left h]
  rfl

/-- Number of links in `greedyLinkSequence` is at most `kRis`. -/
theorem greedyLinkSequence_length_le {M K : ℕ} (R : Fin K → ℝ)
    (w : Fin M → Fin K → ℝ) (hw : ∀ m k, 0 ≤ w m k) (kRis : ℕ)
    (N : ElectricalNetwork.ResistorNetwork (Fin M ⊕ Fin K))
    (cand : Finset (Fin M × Fin K)) :
    (greedyLinkSequence R w hw kRis N cand).length ≤ kRis := by
  induction kRis generalizing N cand with
  | zero => simp [greedyLinkSequence, greedyRun]
  | succ steps ih =>
    rw [greedyLinkSequence, greedyRun]
    split_ifs
    · simp only [List.length_cons]
      exact Nat.succ_le_succ (ih _ _)
    · simp

/-- Cardinality of distinct selected links is at most `kRis` ($K_{\mathrm{RIS}}$). -/
theorem greedyLinkSequence_card_le {M K : ℕ} (R : Fin K → ℝ)
    (w : Fin M → Fin K → ℝ) (hw : ∀ m k, 0 ≤ w m k) (kRis : ℕ)
    (N : ElectricalNetwork.ResistorNetwork (Fin M ⊕ Fin K))
    (cand : Finset (Fin M × Fin K)) :
    (greedyLinkSequence R w hw kRis N cand).toFinset.card ≤ kRis :=
  (List.toFinset_card_le _).trans (greedyLinkSequence_length_le R w hw kRis N cand)

/-- Every selected link belongs to the initial feasible candidate set `cand`. -/
theorem greedyLinkSequence_subset {M K : ℕ} (R : Fin K → ℝ)
    (w : Fin M → Fin K → ℝ) (hw : ∀ m k, 0 ≤ w m k) (kRis : ℕ)
    (N : ElectricalNetwork.ResistorNetwork (Fin M ⊕ Fin K))
    (cand : Finset (Fin M × Fin K)) :
    ∀ p ∈ greedyLinkSequence R w hw kRis N cand, p ∈ cand := by
  induction kRis generalizing N cand with
  | zero => simp [greedyLinkSequence, greedyRun]
  | succ steps ih =>
    intro p hp
    rw [greedyLinkSequence, greedyRun] at hp
    split_ifs at hp with h
    · simp only [List.mem_cons] at hp
      rcases hp with rfl | hp'
      · exact greedyStepLink_mem R N h
      · exact (Finset.mem_filter.mp (ih _ _ p hp')).1
    · simp at hp

/-- Single-UE association invariant: every link selected by `greedyLinkSequence` connects the
same UE $m^*$ to the RIS ($\sum_m x_m \le 1$ in `\eqref{P0}`). -/
theorem greedyLinkSequence_same_ue {M K : ℕ} (R : Fin K → ℝ)
    (w : Fin M → Fin K → ℝ) (hw : ∀ m k, 0 ≤ w m k) (kRis : ℕ)
    (N : ElectricalNetwork.ResistorNetwork (Fin M ⊕ Fin K))
    (cand : Finset (Fin M × Fin K)) :
    ∀ p ∈ greedyLinkSequence R w hw kRis N cand,
      ∀ q ∈ greedyLinkSequence R w hw kRis N cand, p.1 = q.1 := by
  induction kRis generalizing N cand with
  | zero => simp [greedyLinkSequence, greedyRun]
  | succ steps ih =>
    intro p hp q hq
    rw [greedyLinkSequence, greedyRun] at hp hq
    split_ifs at hp hq with h
    · simp only [List.mem_cons] at hp hq
      have hsub : ∀ r ∈ greedyLinkSequence R w hw steps (greedyStepNetwork R w hw N h)
          (cand.filter fun x ↦ x.1 = (greedyStepLink R N h).1 ∧
            x.2 ≠ (greedyStepLink R N h).2), r.1 = (greedyStepLink R N h).1 := fun r hr ↦
        (Finset.mem_filter.mp (greedyLinkSequence_subset R w hw steps _ _ r hr)).2.1
      rcases hp with rfl | hp' <;> rcases hq with rfl | hq'
      · rfl
      · exact (hsub q hq').symm
      · exact hsub p hp'
      · exact ih _ _ p hp' q hq'
    · simp at hp

/-- Distinct-UAV invariant: no UAV receives more than one RIS-assisted link in
`greedyLinkSequence`. -/
theorem greedyLinkSequence_uavs_nodup {M K : ℕ} (R : Fin K → ℝ)
    (w : Fin M → Fin K → ℝ) (hw : ∀ m k, 0 ≤ w m k) (kRis : ℕ)
    (N : ElectricalNetwork.ResistorNetwork (Fin M ⊕ Fin K))
    (cand : Finset (Fin M × Fin K)) :
    ((greedyLinkSequence R w hw kRis N cand).map Prod.snd).Nodup := by
  induction kRis generalizing N cand with
  | zero => simp [greedyLinkSequence, greedyRun]
  | succ steps ih =>
    rw [greedyLinkSequence, greedyRun]
    split_ifs with h
    · simp only [List.map_cons, List.nodup_cons]
      refine ⟨?_, ih _ _⟩
      intro hmem
      rw [List.mem_map] at hmem
      obtain ⟨r, hr_mem, hr_snd⟩ := hmem
      exact (Finset.mem_filter.mp
        (greedyLinkSequence_subset R w hw steps _ _ r hr_mem)).2.2 hr_snd
    · simp

/-- Algebraic connectivity never decreases across the full `greedyRun` loop. -/
theorem greedyAugmentedNetwork_fiedlerValue_ge {M K : ℕ} (R : Fin K → ℝ)
    (w : Fin M → Fin K → ℝ) (hw : ∀ m k, 0 ≤ w m k) (kRis : ℕ)
    (N : ElectricalNetwork.ResistorNetwork (Fin M ⊕ Fin K))
    (cand : Finset (Fin M × Fin K)) :
    N.algebraicConnectivity ≤
      (greedyAugmentedNetwork R w hw kRis N cand).algebraicConnectivity := by
  induction kRis generalizing N cand with
  | zero => simp [greedyAugmentedNetwork, greedyRun]
  | succ steps ih =>
    rw [greedyAugmentedNetwork, greedyRun]
    split_ifs with h
    · exact (greedyStep_fiedlerValue_ge R w hw N h).trans (ih _ _)
    · exact le_rfl

/-- Connection to `\eqref{P0}`: at most one UE and at most `kRis` UAVs are activated by
`greedyLinkSequence`. -/
theorem greedyLinkSequence_p0_budget {M K : ℕ} (R : Fin K → ℝ)
    (w : Fin M → Fin K → ℝ) (hw : ∀ m k, 0 ≤ w m k) (kRis : ℕ)
    (N : ElectricalNetwork.ResistorNetwork (Fin M ⊕ Fin K))
    (cand : Finset (Fin M × Fin K)) :
    (Finset.univ.filter fun m : Fin M ↦
        decide (∃ p ∈ greedyLinkSequence R w hw kRis N cand, p.1 = m)).card ≤ 1 ∧
      (Finset.univ.filter fun k : Fin K ↦
        decide (∃ p ∈ greedyLinkSequence R w hw kRis N cand, p.2 = k)).card ≤ kRis := by
  refine ⟨?_, ?_⟩
  · rw [Finset.card_le_one]
    intro m₁ hm₁ m₂ hm₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] at hm₁ hm₂
    obtain ⟨p₁, hp₁, rfl⟩ := hm₁
    obtain ⟨p₂, hp₂, rfl⟩ := hm₂
    exact greedyLinkSequence_same_ue R w hw kRis N cand p₁ hp₁ p₂ hp₂
  · have hsub : (Finset.univ.filter fun k : Fin K ↦
        decide (∃ p ∈ greedyLinkSequence R w hw kRis N cand, p.2 = k)) ⊆
        ((greedyLinkSequence R w hw kRis N cand).map Prod.snd).toFinset := by
      intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] at hk
      obtain ⟨p, hp, rfl⟩ := hk
      exact List.mem_toFinset.mpr (List.mem_map_of_mem hp)
    refine (Finset.card_le_card hsub).trans ?_
    calc ((greedyLinkSequence R w hw kRis N cand).map Prod.snd).toFinset.card
        ≤ ((greedyLinkSequence R w hw kRis N cand).map Prod.snd).length :=
          List.toFinset_card_le _
      _ = (greedyLinkSequence R w hw kRis N cand).length := List.length_map _
      _ ≤ kRis := greedyLinkSequence_length_le R w hw kRis N cand

private lemma greedyRun_snd_of_fst_eq_nil {M K : ℕ} (R : Fin K → ℝ)
    (w : Fin M → Fin K → ℝ) (hw : ∀ m k, 0 ≤ w m k) (steps : ℕ)
    (N : ElectricalNetwork.ResistorNetwork (Fin M ⊕ Fin K))
    (cand : Finset (Fin M × Fin K))
    (hnil : (greedyRun R w hw steps N cand).1 = []) :
    (greedyRun R w hw steps N cand).2 = N := by
  cases steps with
  | zero => rfl
  | succ s =>
    rw [greedyRun] at hnil ⊢
    split_ifs at hnil ⊢
    rfl

/-- When `greedyLinkSequence` selects `link :: rest`, `greedyAugmentedNetwork` equals
`augmentNetwork N (risLinkStarNetwork link.1 S (w link.1) ...)` over the selected UAVs `S`. -/
theorem greedyAugmentedNetwork_eq_augment_risLinkStarNetwork {M K : ℕ} (R : Fin K → ℝ)
    (w : Fin M → Fin K → ℝ) (hw : ∀ m k, 0 ≤ w m k) (kRis : ℕ)
    (N : ElectricalNetwork.ResistorNetwork (Fin M ⊕ Fin K))
    (cand : Finset (Fin M × Fin K)) (link : Fin M × Fin K) (rest : List (Fin M × Fin K))
    (hseq : greedyLinkSequence R w hw kRis N cand = link :: rest) :
    greedyAugmentedNetwork R w hw kRis N cand =
      augmentNetwork N (risLinkStarNetwork link.1
        (((link :: rest).map Prod.snd).toFinset) (w link.1) (fun k _ ↦ hw link.1 k)) := by
  induction kRis generalizing N cand link rest with
  | zero => simp [greedyLinkSequence, greedyRun] at hseq
  | succ steps ih =>
    rw [greedyLinkSequence, greedyRun] at hseq
    split_ifs at hseq with h
    simp only [List.cons.injEq] at hseq
    rcases hseq with ⟨rfl, hrest⟩
    rw [greedyAugmentedNetwork, greedyRun, dite_eq_left_of_eq_true (eq_true h)]
    cases hrest_cases : rest with
    | nil =>
      rw [hrest_cases] at hrest
      dsimp only
      rw [greedyRun_snd_of_fst_eq_nil R w hw steps _ _ hrest, greedyStepNetwork_def]
      ext x y
      simp only [augmentNetwork_conductance, List.map_cons, List.map_nil,
        List.toFinset_cons, List.toFinset_nil, insert_empty_eq]
      rw [← risLinkStarNetwork_singleton _ _ (w _) (fun k _ ↦ hw _ k)]
    | cons lk2 rest2 =>
      rw [hrest_cases] at hrest
      have ih' := ih _ _ lk2 rest2 hrest
      have hsame_ue : lk2.1 = (greedyStepLink R N h).1 := by
        have hmem : lk2 ∈ greedyLinkSequence R w hw steps (greedyStepNetwork R w hw N h)
            (cand.filter fun p ↦ p.1 = (greedyStepLink R N h).1 ∧
              p.2 ≠ (greedyStepLink R N h).2) := by
          rw [greedyLinkSequence_def, hrest]; exact List.mem_cons_self
        exact (Finset.mem_filter.mp
          (greedyLinkSequence_subset R w hw steps _ _ lk2 hmem)).2.1
      have hnot_mem : (greedyStepLink R N h).2 ∉ (rest.map Prod.snd).toFinset := by
        have hnodup := greedyLinkSequence_uavs_nodup R w hw (steps + 1) N cand
        rw [greedyLinkSequence, greedyRun, dite_eq_left_of_eq_true (eq_true h)] at hnodup
        simp only [List.map_cons, List.nodup_cons] at hnodup
        rw [hrest_cases, ← hrest, List.mem_toFinset]
        exact hnodup.1
      dsimp only
      rw [greedyAugmentedNetwork_def] at ih'
      rw [ih']
      ext x y
      simp only [greedyStepNetwork_def, augmentNetwork_conductance, add_assoc]
      congr 1
      rcases x with m₁ | k₁ <;> rcases y with m₂ | k₂
      · simp [ElectricalNetwork.singleEdgeNetwork_conductance]
      · simp only [ElectricalNetwork.singleEdgeNetwork_conductance, Sum.inl_ne_inr, ite_false,
          Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, and_false, or_false,
          risLinkStarNetwork_conductance_inl_inr, List.map_cons, List.toFinset_cons,
          Finset.mem_insert, ← hrest_cases, hsame_ue]
        by_cases hm : m₁ = (greedyStepLink R N h).1
        · by_cases hk2 : k₂ = (greedyStepLink R N h).2
          · simp [hm, hk2, hnot_mem]
          · simp [hm, hk2]
        · simp [hm]
      · simp only [ElectricalNetwork.singleEdgeNetwork_conductance, Sum.inl_ne_inr, ite_false,
          Sum.inr.injEq, Sum.inl.injEq, reduceCtorEq, and_false, false_or,
          risLinkStarNetwork_conductance_inr_inl, List.map_cons, List.toFinset_cons,
          Finset.mem_insert, ← hrest_cases, hsame_ue]
        by_cases hm : m₂ = (greedyStepLink R N h).1
        · by_cases hk1 : k₁ = (greedyStepLink R N h).2
          · simp [hm, hk1, hnot_mem]
          · simp [hm, hk1]
        · simp [hm]
      · simp [ElectricalNetwork.singleEdgeNetwork_conductance]

end GreedySelection

/-! ### 3. Non-Degenerate 5-Node Witness (`sampleUavNetwork`) -/

section ConcreteWitness

private lemma sampleUavNetwork_cond_inl_inl (m₁ m₂ : Fin 2) :
    sampleUavNetwork.conductance (Sum.inl m₁) (Sum.inl m₂) = 0 := rfl

private lemma sampleUavNetwork_cond_inl_inr (m : Fin 2) (k : Fin 3) :
    sampleUavNetwork.conductance (Sum.inl m) (Sum.inr k) =
      if (m = 0 ∧ k = 0) ∨ (m = 1 ∧ k = 1) then 2 else 0 := by
  have h : sampleUavNetwork.conductance (Sum.inl m) (Sum.inr k) =
      if (70 : ℝ) ≤ (if (m = 0 ∧ k = 0) ∨ (m = 1 ∧ k = 1) then 80 else 50)
      then 2 else 0 := rfl
  rw [h]
  by_cases hc : (m = 0 ∧ k = 0) ∨ (m = 1 ∧ k = 1) <;> simp [hc] <;> norm_num

private lemma sampleUavNetwork_cond_inr_inl (k : Fin 3) (m : Fin 2) :
    sampleUavNetwork.conductance (Sum.inr k) (Sum.inl m) =
      if (m = 0 ∧ k = 0) ∨ (m = 1 ∧ k = 1) then 2 else 0 := by
  rw [sampleUavNetwork.conductance_symm, sampleUavNetwork_cond_inl_inr]

private lemma sampleUavNetwork_cond_inr_inr (k₁ k₂ : Fin 3) :
    sampleUavNetwork.conductance (Sum.inr k₁) (Sum.inr k₂) =
      if k₁ = k₂ then 0 else 3 := by
  have h : sampleUavNetwork.conductance (Sum.inr k₁) (Sum.inr k₂) =
      if k₁ = k₂ then (0 : ℝ)
      else if (75 : ℝ) ≤ (if k₁ = k₂ then 0 else 80) then 3 else 0 := rfl
  rw [h]
  by_cases hk : k₁ = k₂ <;> simp [hk]; norm_num

/-- `sampleUavNetwork` (2 UEs, 3 UAVs) is connected. -/
theorem sampleUavNetwork_connected : sampleUavNetwork.Connected := by
  refine SimpleGraph.Connected.mk fun a b ↦ ?_
  have hwalk : ∀ x : Fin 2 ⊕ Fin 3,
      sampleUavNetwork.supportGraph.Reachable x (Sum.inr 0) := fun x ↦ by
    rcases x with m | k
    · fin_cases m
      · exact SimpleGraph.Adj.reachable (by
          rw [ElectricalNetwork.ResistorNetwork.supportGraph_adj, sampleUavNetwork_cond_inl_inr]
          norm_num)
      · have h1 : sampleUavNetwork.supportGraph.Adj (Sum.inl 1) (Sum.inr 1) := by
          rw [ElectricalNetwork.ResistorNetwork.supportGraph_adj, sampleUavNetwork_cond_inl_inr]
          norm_num
        have h2 : sampleUavNetwork.supportGraph.Adj (Sum.inr 1) (Sum.inr 0) := by
          rw [ElectricalNetwork.ResistorNetwork.supportGraph_adj, sampleUavNetwork_cond_inr_inr]
          norm_num
        exact h1.reachable.trans h2.reachable
    · fin_cases k
      · exact SimpleGraph.Reachable.refl _
      · exact SimpleGraph.Adj.reachable (by
          rw [ElectricalNetwork.ResistorNetwork.supportGraph_adj, sampleUavNetwork_cond_inr_inr]
          norm_num)
      · exact SimpleGraph.Adj.reachable (by
          rw [ElectricalNetwork.ResistorNetwork.supportGraph_adj, sampleUavNetwork_cond_inr_inr]
          norm_num)
  exact (hwalk a).trans (hwalk b).symm

/-- `sampleUavNetwork` has strictly positive Fiedler value $\lambda_2 > 0$. -/
theorem sampleUavNetwork_algebraicConnectivity_pos :
    0 < sampleUavNetwork.algebraicConnectivity :=
  (fiedlerValue_pos_iff_connected sampleUavNetwork).mpr sampleUavNetwork_connected

/-- Node reliability vector $\mathcal{R}_k$ on `sampleUavNetwork`. -/
noncomputable def sampleUavRel (k : Fin 3) : ℝ :=
  nodeReliability sampleUavNetwork (Sum.inr k)

lemma sampleUavRel_nonneg (k : Fin 3) : 0 ≤ sampleUavRel k :=
  nodeReliability_nonneg sampleUavNetwork (Sum.inr k)

theorem sampleUavRel_2_pos : 0 < sampleUavRel 2 :=
  sampleUavNetwork_reliability_uav2_pos

/-- Proposition 1 perturbation bound instantiated on `sampleUavNetwork` for adding edge `(m, k)`
with reliability weight `sampleUavRel k`. -/
theorem sampleUavNetwork_perturbation_bound (m : Fin 2) (k : Fin 3) :
    (augmentNetwork sampleUavNetwork (ElectricalNetwork.singleEdgeNetwork (Fin 2 ⊕ Fin 3)
      (Sum.inl m) (Sum.inr k) (sampleUavRel k) (sampleUavRel_nonneg k))).algebraicConnectivity ≤
      sampleUavNetwork.algebraicConnectivity +
        perturbationGainMetric sampleUavRel (fiedlerVector sampleUavNetwork) m k := by
  rw [perturbationGainMetric_apply]
  exact fiedlerValue_add_risLink_reliabilityWeight_le sampleUavNetwork m k
    (fiedlerVector_sum_sq sampleUavNetwork) (fiedlerVector_sum sampleUavNetwork)
    (fiedlerVector_dirichletEnergy sampleUavNetwork)

/-- On `sampleUavNetwork`, at least one UE `m` achieves a strictly positive perturbation gain
metric $\mathcal{R}_2 W_{m,2} > 0$ toward `UAV_2`. -/
theorem sampleUavNetwork_exists_pos_perturbationGain :
    ∃ m : Fin 2,
      0 < perturbationGainMetric sampleUavRel (fiedlerVector sampleUavNetwork) m 2 := by
  set v := fiedlerVector sampleUavNetwork
  set l := sampleUavNetwork.algebraicConnectivity
  have hl_pos : 0 < l := sampleUavNetwork_algebraicConnectivity_pos
  have heig := fiedlerVector_eig sampleUavNetwork
  by_contra hnot
  push Not at hnot
  have hv_eq : ∀ m : Fin 2, v (Sum.inl m) = v (Sum.inr 2) := fun m ↦ by
    have hle := hnot m
    rw [perturbationGainMetric_apply] at hle
    have hsq : (v (Sum.inl m) - v (Sum.inr 2)) ^ 2 ≤ 0 :=
      (mul_le_mul_iff_of_pos_left sampleUavRel_2_pos).mp (by simpa using hle)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _)))
  have hrow : ∀ i : Fin 2 ⊕ Fin 3,
      ∑ j : Fin 2 ⊕ Fin 3, sampleUavNetwork.conductance i j * (v i - v j) = l * v i := fun i ↦ by
    have hi := congrFun heig i
    rwa [ElectricalNetwork.ResistorNetwork.laplacianMatrix_mulVec_eq_netCurrent,
      ElectricalNetwork.ResistorNetwork.netCurrent_apply, Pi.smul_apply, smul_eq_mul] at hi
  have h0 := hrow (Sum.inl 0)
  have h1 := hrow (Sum.inl 1)
  have h2 := hrow (Sum.inr 2)
  rw [Fintype.sum_sum_type] at h0 h1 h2
  simp only [Fin.sum_univ_two, Fin.sum_univ_three, sampleUavNetwork_cond_inl_inl,
    sampleUavNetwork_cond_inl_inr, sampleUavNetwork_cond_inr_inl,
    sampleUavNetwork_cond_inr_inr] at h0 h1 h2
  norm_num [hv_eq 0, hv_eq 1] at h0 h1 h2
  have hc0 : v (Sum.inr 2) = 0 := by nlinarith
  have hv_inr0 : v (Sum.inr 0) = 0 := by linarith
  have hv_inr1 : v (Sum.inr 1) = 0 := by linarith
  have h_all_zero : ∀ x : Fin 2 ⊕ Fin 3, v x = 0 := fun x ↦ by
    rcases x with m | k
    · rw [hv_eq m, hc0]
    · fin_cases k
      · exact hv_inr0
      · exact hv_inr1
      · exact hc0
  have hsq1 := fiedlerVector_sum_sq sampleUavNetwork
  simp [v, h_all_zero] at hsq1

/-- Single greedy step bounds on `sampleUavNetwork` over `Finset.univ`: strictly positive
winning gain metric together with the monotonicity lower bound and Proposition 1 upper bound. -/
theorem sampleUavNetwork_greedyStep_bounds :
    let hcand : (Finset.univ : Finset (Fin 2 × Fin 3)).Nonempty := Finset.univ_nonempty
    let w : Fin 2 → Fin 3 → ℝ := fun _ k ↦ sampleUavRel k
    let hw : ∀ m k, 0 ≤ w m k := fun _ k ↦ sampleUavRel_nonneg k
    let link := greedyStepLink sampleUavRel sampleUavNetwork hcand
    let N' := greedyStepNetwork sampleUavRel w hw sampleUavNetwork hcand
    0 < perturbationGainMetric sampleUavRel (fiedlerVector sampleUavNetwork) link.1 link.2 ∧
      sampleUavNetwork.algebraicConnectivity ≤ N'.algebraicConnectivity ∧
      N'.algebraicConnectivity ≤ sampleUavNetwork.algebraicConnectivity +
        perturbationGainMetric sampleUavRel (fiedlerVector sampleUavNetwork) link.1 link.2 := by
  dsimp only
  obtain ⟨m₀, hm₀⟩ := sampleUavNetwork_exists_pos_perturbationGain
  have hmax := greedyStepLink_maximizes_metric sampleUavRel sampleUavNetwork
    (Finset.univ_nonempty : (Finset.univ : Finset (Fin 2 × Fin 3)).Nonempty)
    (Finset.mem_univ (m₀, (2 : Fin 3)))
  rw [fiedlerVectorOfNonempty_eq] at hmax
  refine ⟨lt_of_lt_of_le hm₀ hmax,
    greedyStep_fiedlerValue_ge sampleUavRel (fun _ k ↦ sampleUavRel k)
      (fun _ k ↦ sampleUavRel_nonneg k) sampleUavNetwork Finset.univ_nonempty, ?_⟩
  have hle := greedyStep_fiedlerValue_le_of_le sampleUavRel (fun _ k ↦ sampleUavRel k)
    (fun _ k ↦ sampleUavRel_nonneg k) sampleUavNetwork Finset.univ_nonempty le_rfl
  rwa [fiedlerVectorOfNonempty_eq] at hle

/-- Two-step greedy link selection on `sampleUavNetwork` terminates with `1` or `2` links and
does not decrease algebraic connectivity. -/
theorem sampleUavNetwork_greedyRun_summary :
    let w : Fin 2 → Fin 3 → ℝ := fun _ k ↦ sampleUavRel k
    let hw : ∀ m k, 0 ≤ w m k := fun _ k ↦ sampleUavRel_nonneg k
    let seq := greedyLinkSequence sampleUavRel w hw 2 sampleUavNetwork Finset.univ
    let N_final := greedyAugmentedNetwork sampleUavRel w hw 2 sampleUavNetwork Finset.univ
    1 ≤ seq.length ∧ seq.length ≤ 2 ∧
      sampleUavNetwork.algebraicConnectivity ≤ N_final.algebraicConnectivity := by
  dsimp only
  refine ⟨?_,
    greedyLinkSequence_length_le sampleUavRel (fun _ k ↦ sampleUavRel k)
      (fun _ k ↦ sampleUavRel_nonneg k) 2 sampleUavNetwork Finset.univ,
    greedyAugmentedNetwork_fiedlerValue_ge sampleUavRel (fun _ k ↦ sampleUavRel k)
      (fun _ k ↦ sampleUavRel_nonneg k) 2 sampleUavNetwork Finset.univ⟩
  rw [greedyLinkSequence, greedyRun,
    dite_eq_left_of_eq_true (eq_true (Finset.univ_nonempty :
      (Finset.univ : Finset (Fin 2 × Fin 3)).Nonempty))]
  simp

end ConcreteWitness

end Papers.arxiv_2606_11523
