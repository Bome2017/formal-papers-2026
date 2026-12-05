module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aida Abiad, Julian Golak, Arne Schulz,
   "Branch-and-Cut for Maximum $k$-Independent Sets with Spectral Bounds", arXiv:2611.20957,
   https://arxiv.org/abs/2611.20957. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.RatioIndependence
public import Papers.arxiv_2611_20957.Formulation

import Mathlib.Tactic

/-!
# Global Spectral Bounds and Numerical Certification for $k$-Independent Sets

This module formalizes Section 4.1 (`\label{sec:spectralboundskMIS}`) of Aida Abiad, Julian Golak,
and Arne Schulz, "Branch-and-Cut for Maximum $k$-Independent Sets with Spectral Bounds"
(`arXiv:2611.20957v1`).

Specifically, it provides:
1. **Isolated-vertex reduction on $G^k$**: `gkIsolatedVertices`, `gkNonisolatedSet`,
   `gkNonisolated`, and the decomposition $\alpha_k(G) = |I| + \alpha_1(G^k - I)$ together with
   positive minimum degree and non-edgelessness of `gkNonisolated G k` when $G^k \neq \bot$.
2. **The four global spectral upper bounds**: `haemersBound`, `godsilNewmanBound`,
   `harantRichterBound`, and `SimpleGraph.adjInertiaBound` (`thm:inertia_bound`,
   `thm:haemers_bound`, `thm:godsil_newman_bound`, `thm:harant_richter_bound`), plus the
   edgeless case $\alpha_k(G) = |V|$ when $G^k = \bot$.
3. **Regular-graph reduction to Hoffman's bound**: proof that on any nonempty $d$-regular
   graph ($d > 0$), $\lambda_1 = d$, $\mu_n = d - \lambda_n$, $\sigma_n = 1 - \lambda_n / d$,
   and Haemers, Godsil–Newman, and Harant–Richter all coincide with Hoffman's ratio bound
   $n(-\lambda_n) / (d - \lambda_n)$.
4. **Global upper bound $q_{\max}$** (`\eqref{eq:spectral-qmax}`): `spectralQMax`, validity
   $\alpha_k(G) \le q_{\max}$, $q_{\max} \le |V|$, and incorporation of additional upper bounds.
5. **Numerical certification** (`\eqref{eq:certified-inertia}`,
   `\eqref{eq:certified-ratio-bounds}`): interval-enclosure inertia certification
   `certifiedInertiaBound`, sign-tolerance inertia certification, outward-rounded ratio bounds,
   subset-omission validity, and the 1000-vertex matching counterexample (`matching1000`) showing
   that an uncertified additive guard $\lfloor \widehat{\beta} + 0.01 \rfloor$ can fail even with
   eigenvalue error $< 10^{-4}$.

## Main declarations

* **Isolated reduction**: `Arxiv261120957.gkIsolatedVertices`, `Arxiv261120957.gkNonisolatedSet`,
  `Arxiv261120957.gkNonisolated`,
  `Arxiv261120957.distIndepNum_eq_card_isolated_add_indepNum_gkNonisolated`.
* **Spectral bounds & regular Hoffman reduction**: `Arxiv261120957.adjEigenvalues`,
  `Arxiv261120957.maxAdjEigenvalue`, `Arxiv261120957.minAdjEigenvalue`,
  `Arxiv261120957.haemersBound`, `Arxiv261120957.godsilNewmanBound`,
  `Arxiv261120957.harantRichterBound`, `Arxiv261120957.indepNum_le_inertia_bound`,
  `Arxiv261120957.indepNum_le_haemersBound`, `Arxiv261120957.indepNum_le_godsilNewmanBound`,
  `Arxiv261120957.indepNum_le_harantRichterBound`, `Arxiv261120957.regular_bounds_eq_hoffman`.
* **Global $q_{\max}$**: `Arxiv261120957.spectralQMax`, `Arxiv261120957.spectralQMax_le_card`,
  `Arxiv261120957.distIndepNum_le_spectralQMax`,
  `Arxiv261120957.distIndepNum_le_min_spectralQMax_of_le`.
* **Numerical certification & counterexample**: `Arxiv261120957.certifiedInertiaBound`,
  `Arxiv261120957.indepNum_le_certifiedInertiaBound`,
  `Arxiv261120957.indepNum_le_certifiedInertiaBound_of_tol`,
  `Arxiv261120957.indepNum_le_floor_certifiedHaemers`,
  `Arxiv261120957.indepNum_le_floor_certifiedGodsilNewman`,
  `Arxiv261120957.indepNum_le_floor_certifiedHarantRichter`,
  `Arxiv261120957.indepNum_le_floor_inf'_certified`, `Arxiv261120957.matching1000`,
  `Arxiv261120957.matching1000_uncertified_counterexample`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2611.20957v1`), Section 4.1
(`lines 485–555`):

* `thm:inertia_bound`: `Arxiv261120957.indepNum_le_inertia_bound`.
* `thm:haemers_bound`: `Arxiv261120957.haemersBound`, `Arxiv261120957.indepNum_le_haemersBound`.
* `thm:godsil_newman_bound`: `Arxiv261120957.godsilNewmanBound`,
  `Arxiv261120957.indepNum_le_godsilNewmanBound`.
* `thm:harant_richter_bound`: `Arxiv261120957.harantRichterBound`,
  `Arxiv261120957.indepNum_le_harantRichterBound`.
* Regular-graph Hoffman reduction (`main.tex:518`): `Arxiv261120957.regular_bounds_eq_hoffman`.
* Isolated-vertex reduction (`main.tex:520`):
  `Arxiv261120957.distIndepNum_eq_card_isolated_add_indepNum_gkNonisolated`.
* `\label{eq:spectral-qmax}`: `Arxiv261120957.spectralQMax`,
  `Arxiv261120957.distIndepNum_le_spectralQMax`,
  `Arxiv261120957.distIndepNum_le_min_spectralQMax_of_le`.
* `\label{eq:certified-inertia}`: `Arxiv261120957.certifiedInertiaBound`,
  `Arxiv261120957.indepNum_le_certifiedInertiaBound`,
  `Arxiv261120957.indepNum_le_certifiedInertiaBound_of_tol`.
* `\label{eq:certified-ratio-bounds}`: `Arxiv261120957.indepNum_le_floor_certifiedHaemers`,
  `Arxiv261120957.indepNum_le_floor_certifiedGodsilNewman`,
  `Arxiv261120957.indepNum_le_floor_certifiedHarantRichter`,
  `Arxiv261120957.indepNum_le_floor_inf'_certified`.
* Matching-on-1000 counterexample (`main.tex:554`): `Arxiv261120957.matching1000`,
  `Arxiv261120957.matching1000_uncertified_counterexample`.

## Formalization notes

None.
-/

@[expose] public section

namespace Arxiv261120957

open scoped Finset Matrix

/-! ### 1. Isolated-Vertex Reduction on $G^k$ -/

section IsolatedReduction

variable {V : Type*} [Fintype V]

/-- The finset of isolated vertices of `G.graphPower k`. -/
noncomputable def gkIsolatedVertices (G : SimpleGraph V) (k : ℕ) : Finset V :=
  let _ := Classical.decRel (G.graphPower k).Adj
  (G.graphPower k).isolatedVertices

/-- Definitional unfolding of `Arxiv261120957.gkIsolatedVertices`. -/
theorem gkIsolatedVertices_def (G : SimpleGraph V) (k : ℕ) :
    gkIsolatedVertices G k =
      let _ := Classical.decRel (G.graphPower k).Adj
      (G.graphPower k).isolatedVertices :=
  rfl

/-- The set of non-isolated vertices of `G.graphPower k`. -/
def gkNonisolatedSet (G : SimpleGraph V) (k : ℕ) : Set V :=
  (G.graphPower k).support

omit [Fintype V] in
/-- Definitional unfolding of `Arxiv261120957.gkNonisolatedSet`. -/
theorem gkNonisolatedSet_def (G : SimpleGraph V) (k : ℕ) :
    gkNonisolatedSet G k = (G.graphPower k).support :=
  rfl

/-- Equivalence of `gkNonisolatedSet G k` with `(G.graphPower k).nonisolatedSet`. -/
theorem gkNonisolatedSet_eq_nonisolatedSet (G : SimpleGraph V) (k : ℕ)
    [DecidableRel (G.graphPower k).Adj] :
    gkNonisolatedSet G k = (G.graphPower k).nonisolatedSet :=
  ((G.graphPower k).nonisolatedSet_eq_support).symm

/-- Fintype instance on `gkNonisolatedSet G k`. -/
noncomputable instance instFintypeGkNonisolatedSet (G : SimpleGraph V) (k : ℕ) :
    Fintype (gkNonisolatedSet G k) :=
  Fintype.ofFinite _

/-- The induced subgraph of `G.graphPower k` on its non-isolated vertices `J = G^k - I`. -/
def gkNonisolated (G : SimpleGraph V) (k : ℕ) : SimpleGraph (gkNonisolatedSet G k) :=
  (G.graphPower k).induce (gkNonisolatedSet G k)

omit [Fintype V] in
/-- Definitional unfolding of `Arxiv261120957.gkNonisolated`. -/
theorem gkNonisolated_def (G : SimpleGraph V) (k : ℕ) :
    gkNonisolated G k = (G.graphPower k).induce (gkNonisolatedSet G k) :=
  rfl

/-- Isolated-vertex decomposition for `k`-independence (`main.tex:520`):
`α_k(G) = |I| + α_1(G^k - I)`. -/
theorem distIndepNum_eq_card_isolated_add_indepNum_gkNonisolated (G : SimpleGraph V) (k : ℕ) :
    G.distIndepNum k = (gkIsolatedVertices G k).card + (gkNonisolated G k).indepNum := by
  classical
  rw [distIndepNum_eq_indepNum_graphPower]
  have h1 := (G.graphPower k).indepNum_eq_card_isolated_add_indepNum_induce_nonisolated
  have hiso : (G.graphPower k).isolatedVertices = gkIsolatedVertices G k := by
    unfold gkIsolatedVertices; congr!
  have hset : (G.graphPower k).nonisolatedSet = gkNonisolatedSet G k :=
    (gkNonisolatedSet_eq_nonisolatedSet G k).symm
  let iso : (G.graphPower k).induce (G.graphPower k).nonisolatedSet ≃g gkNonisolated G k :=
    { toFun := fun x ↦ ⟨x.1, hset ▸ x.2⟩
      invFun := fun x ↦ ⟨x.1, hset.symm ▸ x.2⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl
      map_rel_iff' := Iff.rfl }
  have hind : ((G.graphPower k).induce (G.graphPower k).nonisolatedSet).indepNum =
      (gkNonisolated G k).indepNum := by
    apply le_antisymm
    · obtain ⟨s, hs⟩ :=
        ((G.graphPower k).induce (G.graphPower k).nonisolatedSet).exists_isNIndepSet_indepNum
      rw [← hs.card_eq]
      have himg_ind : (gkNonisolated G k).IsIndepSet ((s.image iso : Finset _) : Set _) := by
        intro _ hx _ hy hne hadj
        simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hx hy
        obtain ⟨a, ha, rfl⟩ := hx
        obtain ⟨b, hb, rfl⟩ := hy
        have hab : a ≠ b := fun h ↦ hne (congrArg iso h)
        exact hs.isIndepSet ha hb hab (iso.map_rel_iff.mp hadj)
      simpa [Finset.card_image_of_injective s iso.injective] using himg_ind.card_le_indepNum
    · obtain ⟨s, hs⟩ := (gkNonisolated G k).exists_isNIndepSet_indepNum
      rw [← hs.card_eq]
      have himg_ind : ((G.graphPower k).induce (G.graphPower k).nonisolatedSet).IsIndepSet
          ((s.image iso.symm : Finset _) : Set _) := by
        intro _ hx _ hy hne hadj
        simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hx hy
        obtain ⟨a, ha, rfl⟩ := hx
        obtain ⟨b, hb, rfl⟩ := hy
        have hab : a ≠ b := fun h ↦ hne (congrArg iso.symm h)
        exact hs.isIndepSet ha hb hab (iso.symm.map_rel_iff.mp hadj)
      simpa [Finset.card_image_of_injective s iso.symm.injective] using himg_ind.card_le_indepNum
  rw [hiso, hind] at h1
  exact h1

/-- When `G.graphPower k ≠ ⊥`, the reduced graph `gkNonisolated G k` has strictly positive
minimum degree. -/
theorem minDegree_gkNonisolated_pos_of_ne_bot {G : SimpleGraph V} {k : ℕ}
    (hgk : G.graphPower k ≠ ⊥) :
    let _ := Classical.decRel (gkNonisolated G k).Adj
    0 < (gkNonisolated G k).minDegree := by
  let d := Classical.decRel (gkNonisolated G k).Adj
  dsimp only
  change 0 < (gkNonisolated G k).minDegree
  have hadj_ex : ∃ u v, (G.graphPower k).Adj u v := by
    by_contra! hnone
    apply hgk
    ext u v
    exact iff_of_false (hnone u v) (by simp)
  obtain ⟨u, v, huv⟩ := hadj_ex
  have : Nonempty (gkNonisolatedSet G k) := ⟨⟨u, ⟨v, huv⟩⟩⟩
  obtain ⟨w, hw⟩ := (gkNonisolated G k).exists_minimal_degree_vertex
  rw [hw, ← (gkNonisolated G k).card_neighborFinset_eq_degree, Finset.card_pos]
  obtain ⟨x, hx⟩ := w.2
  exact ⟨⟨x, ⟨w.1, hx.symm⟩⟩, ((gkNonisolated G k).mem_neighborFinset _ _).mpr hx⟩

omit [Fintype V] in
/-- When `G.graphPower k ≠ ⊥`, the reduced graph `gkNonisolated G k` is non-edgeless. -/
theorem gkNonisolated_ne_bot_of_ne_bot {G : SimpleGraph V} {k : ℕ}
    (hgk : G.graphPower k ≠ ⊥) : gkNonisolated G k ≠ ⊥ := by
  have hadj_ex : ∃ u v, (G.graphPower k).Adj u v := by
    by_contra! hnone
    apply hgk
    ext u v
    exact iff_of_false (hnone u v) (by simp)
  obtain ⟨u, v, huv⟩ := hadj_ex
  intro hbot
  have hadj : (gkNonisolated G k).Adj ⟨u, ⟨v, huv⟩⟩ ⟨v, ⟨u, huv.symm⟩⟩ := huv
  rw [hbot] at hadj
  exact hadj

end IsolatedReduction

/-! ### 2. The Four Spectral Upper Bounds -/

section FourBounds

variable {W : Type*} [Fintype W]

/-- Eigenvalue family of the real adjacency matrix `J.adjMatrix ℝ`. -/
noncomputable def adjEigenvalues (J : SimpleGraph W) : W → ℝ := by
  classical
  exact (J.isSymm_adjMatrix (α := ℝ)).isHermitian.eigenvalues

/-- Definitional unfolding of `Arxiv261120957.adjEigenvalues`. -/
theorem adjEigenvalues_def [DecidableEq W] (J : SimpleGraph W) [DecidableRel J.Adj] :
    adjEigenvalues J = (J.isSymm_adjMatrix (α := ℝ)).isHermitian.eigenvalues := by
  unfold adjEigenvalues
  congr!

/-- Largest adjacency eigenvalue `λ₁(A(J))` (returning `0` on an empty vertex type). -/
noncomputable def maxAdjEigenvalue (J : SimpleGraph W) : ℝ := by
  classical
  exact if h : 0 < Fintype.card W then
    (J.isSymm_adjMatrix (α := ℝ)).isHermitian.eigenvalues₀ ⟨0, h⟩
  else 0

/-- Definitional unfolding of `Arxiv261120957.maxAdjEigenvalue`. -/
theorem maxAdjEigenvalue_def [DecidableEq W] (J : SimpleGraph W) [DecidableRel J.Adj] :
    maxAdjEigenvalue J =
      if h : 0 < Fintype.card W then
        (J.isSymm_adjMatrix (α := ℝ)).isHermitian.eigenvalues₀ ⟨0, h⟩
      else 0 := by
  unfold maxAdjEigenvalue
  split_ifs with h
  · congr!
  · rfl

/-- Least adjacency eigenvalue `λ_n(A(J))` (returning `0` on an empty vertex type). -/
noncomputable def minAdjEigenvalue (J : SimpleGraph W) : ℝ := by
  classical
  exact if h : 0 < Fintype.card W then
    (J.isSymm_adjMatrix (α := ℝ)).isHermitian.eigenvalues₀
      ⟨Fintype.card W - 1, Nat.sub_lt h one_pos⟩
  else 0

/-- Definitional unfolding of `Arxiv261120957.minAdjEigenvalue`. -/
theorem minAdjEigenvalue_def [DecidableEq W] (J : SimpleGraph W) [DecidableRel J.Adj] :
    minAdjEigenvalue J =
      if h : 0 < Fintype.card W then
        (J.isSymm_adjMatrix (α := ℝ)).isHermitian.eigenvalues₀
          ⟨Fintype.card W - 1, Nat.sub_lt h one_pos⟩
      else 0 := by
  unfold minAdjEigenvalue
  split_ifs with h
  · congr!
  · rfl

/-- Haemers's ratio bound expression `n * (-λ₁ * λ_n) / (δ ^ 2 - λ₁ * λ_n)` for a finite
simple graph `J` (returning `0` on an empty vertex type). -/
noncomputable def haemersBound (J : SimpleGraph W) : ℝ := by
  classical
  exact if 0 < Fintype.card W then
    let lam₁ := maxAdjEigenvalue J
    let lamN := minAdjEigenvalue J
    (Fintype.card W : ℝ) * (-lam₁ * lamN) / ((J.minDegree : ℝ) ^ 2 - lam₁ * lamN)
  else 0

/-- Definitional unfolding of `Arxiv261120957.haemersBound`. -/
theorem haemersBound_def (J : SimpleGraph W) [DecidableRel J.Adj] :
    haemersBound J =
      if 0 < Fintype.card W then
        let lam₁ := maxAdjEigenvalue J
        let lamN := minAdjEigenvalue J
        (Fintype.card W : ℝ) * (-lam₁ * lamN) / ((J.minDegree : ℝ) ^ 2 - lam₁ * lamN)
      else 0 := by
  unfold haemersBound
  split_ifs
  · simp only [SimpleGraph.minDegree, SimpleGraph.degree]
    congr!
  · rfl

/-- Godsil–Newman Laplacian ratio bound expression `n * (μ_n - δ) / μ_n` for a finite simple
graph `J`. -/
noncomputable def godsilNewmanBound (J : SimpleGraph W) : ℝ := by
  classical
  exact (Fintype.card W : ℝ) * (J.maxLapEigenvalue - (J.minDegree : ℝ)) / J.maxLapEigenvalue

/-- Definitional unfolding of `Arxiv261120957.godsilNewmanBound`. -/
theorem godsilNewmanBound_def (J : SimpleGraph W) [DecidableRel J.Adj] :
    godsilNewmanBound J =
      (Fintype.card W : ℝ) * (J.maxLapEigenvalue - (J.minDegree : ℝ)) / J.maxLapEigenvalue := by
  unfold godsilNewmanBound
  simp only [SimpleGraph.minDegree, SimpleGraph.degree]
  congr!

/-- Harant–Richter normalized Laplacian ratio bound expression
`(2 * m / δ) * ((σ_n - 1) / σ_n)` for a finite simple graph `J`. -/
noncomputable def harantRichterBound (J : SimpleGraph W) : ℝ := by
  classical
  exact (2 * (J.edgeFinset.card : ℝ) / (J.minDegree : ℝ)) *
    ((J.maxNormLapEigenvalue - 1) / J.maxNormLapEigenvalue)

/-- Definitional unfolding of `Arxiv261120957.harantRichterBound`. -/
theorem harantRichterBound_def (J : SimpleGraph W) [DecidableRel J.Adj] :
    harantRichterBound J =
      (2 * (J.edgeFinset.card : ℝ) / (J.minDegree : ℝ)) *
        ((J.maxNormLapEigenvalue - 1) / J.maxNormLapEigenvalue) := by
  unfold harantRichterBound
  simp only [SimpleGraph.minDegree, SimpleGraph.degree]
  congr!

/-- **Theorem (`thm:inertia_bound`)**: `α_1(J) ≤ J.adjInertiaBound` for every finite simple graph
`J`. -/
theorem indepNum_le_inertia_bound (J : SimpleGraph W) :
    J.indepNum ≤ J.adjInertiaBound :=
  J.indepNum_le_adjInertiaBound

/-- **Theorem (`thm:haemers_bound`)**: for `J ≠ ⊥`, `(J.indepNum : ℝ) ≤ haemersBound J`. -/
theorem indepNum_le_haemersBound {J : SimpleGraph W} (hJ : J ≠ ⊥) :
    (J.indepNum : ℝ) ≤ haemersBound J := by
  classical
  have : Nonempty W := SimpleGraph.nonempty_of_ne_bot hJ
  have hpos : 0 < Fintype.card W := Fintype.card_pos
  rw [haemersBound_def]
  simp only [hpos, ↓reduceIte, maxAdjEigenvalue_def, minAdjEigenvalue_def]
  exact (J.indepNum_le_haemers_bound_of_ne_bot hJ).2.2.2

/-- **Theorem (`thm:godsil_newman_bound`)**: for `J ≠ ⊥`,
`(J.indepNum : ℝ) ≤ godsilNewmanBound J`. -/
theorem indepNum_le_godsilNewmanBound {J : SimpleGraph W} (hJ : J ≠ ⊥) :
    (J.indepNum : ℝ) ≤ godsilNewmanBound J := by
  classical
  rw [godsilNewmanBound_def]
  exact (J.indepNum_le_godsil_newman_bound hJ).2

/-- **Theorem (`thm:harant_richter_bound`)**: when `0 < J.minDegree`,
`(J.indepNum : ℝ) ≤ harantRichterBound J`. -/
theorem indepNum_le_harantRichterBound {J : SimpleGraph W}
    (hδ : let _ := Classical.decRel J.Adj; 0 < J.minDegree) :
    (J.indepNum : ℝ) ≤ harantRichterBound J := by
  classical
  rw [harantRichterBound_def]
  exact (J.indepNum_le_harant_richter_bound (by convert hδ)).2

/-- Edgeless graphs satisfy `α_1(J) = |V(J)|` (`main.tex:518`). -/
theorem indepNum_eq_card_of_eq_bot {J : SimpleGraph W} (hJ : J = ⊥) :
    J.indepNum = Fintype.card W := by
  subst hJ
  apply le_antisymm
  · obtain ⟨s, hs⟩ := (⊥ : SimpleGraph W).exists_isNIndepSet_indepNum
    exact hs.card_eq ▸ s.card_le_univ
  · have huniv : (⊥ : SimpleGraph W).IsIndepSet (Finset.univ : Finset W) := by
      intro _ _ _ _ _ hadj; exact hadj
    simpa using huniv.card_le_indepNum

/-- When `G.graphPower k = ⊥`, `α_k(G) = |V|` (`main.tex:518, 525`). -/
theorem distIndepNum_eq_card_of_graphPower_eq_bot {V : Type*} [Fintype V]
    {G : SimpleGraph V} {k : ℕ} (hgk : G.graphPower k = ⊥) :
    G.distIndepNum k = Fintype.card V := by
  rw [distIndepNum_eq_indepNum_graphPower]
  exact indepNum_eq_card_of_eq_bot hgk

/-- When `G.graphPower k = ⊥`, `α_k(G) ≤ |V|`. -/
theorem distIndepNum_le_card_of_graphPower_eq_bot {V : Type*} [Fintype V]
    {G : SimpleGraph V} {k : ℕ} (hgk : G.graphPower k = ⊥) :
    G.distIndepNum k ≤ Fintype.card V :=
  (distIndepNum_eq_card_of_graphPower_eq_bot hgk).le

end FourBounds

/-! ### 3. Regular-Graph Reduction to Hoffman's Bound -/

section RegularHoffmanReduction

variable {W : Type*} [Fintype W] [Nonempty W]

private lemma adjMatrix_eigenvalues₀_zero_of_regular [DecidableEq W] {J : SimpleGraph W}
    [DecidableRel J.Adj] {d : ℕ} (hreg : J.IsRegularOfDegree d) :
    (J.isSymm_adjMatrix (α := ℝ)).isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ = d := by
  let hA := (J.isSymm_adjMatrix (α := ℝ)).isHermitian
  let lam₁ := hA.eigenvalues₀ ⟨0, Fintype.card_pos⟩
  have hge : (d : ℝ) ≤ lam₁ := by
    let ones : W → ℝ := Function.const W 1
    have hpos : 0 < ones ⬝ᵥ ones := by
      simp [ones, dotProduct, Fintype.card_pos]
    have hray := SimpleGraph.dotProduct_mulVec_le_eigenvalues₀_zero J.isSymm_adjMatrix ones
    have hA1 : J.adjMatrix ℝ *ᵥ ones = Function.const W (d : ℝ) := by
      ext v
      simpa [ones] using J.adjMatrix_mulVec_const_apply_of_regular (a := (1 : ℝ)) hreg (v := v)
    rw [hA1] at hray
    have hdot : ones ⬝ᵥ Function.const W (d : ℝ) = (d : ℝ) * (ones ⬝ᵥ ones) := by
      simp [ones, dotProduct, Finset.sum_const, nsmul_eq_mul, mul_comm]
    rw [hdot] at hray
    exact le_of_mul_le_mul_right hray hpos
  have hle : lam₁ ≤ (d : ℝ) := by
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card W))
    let i₀ : W := e ⟨0, Fintype.card_pos⟩
    let x : W → ℝ := ⇑(hA.eigenvectorBasis i₀)
    have hx1 : x ⬝ᵥ x = 1 := by
      have hnorm : ‖hA.eigenvectorBasis i₀‖ ^ 2 = 1 := by
        rw [hA.eigenvectorBasis.orthonormal.1 i₀, one_pow]
      rw [EuclideanSpace.norm_sq_eq] at hnorm
      simpa [dotProduct, sq, x, Real.norm_eq_abs, sq_abs] using hnorm
    have hlam : x ⬝ᵥ (J.adjMatrix ℝ *ᵥ x) = lam₁ := by
      rw [hA.mulVec_eigenvectorBasis i₀, dotProduct_smul, smul_eq_mul, hx1, mul_one]
      simp [Matrix.IsHermitian.eigenvalues, i₀, e, lam₁]
    have hL_nonneg : 0 ≤ x ⬝ᵥ (J.lapMatrix ℝ *ᵥ x) :=
      (J.posSemidef_lapMatrix ℝ).dotProduct_mulVec_nonneg x
    have hL_eq : J.lapMatrix ℝ = (d : ℝ) • (1 : Matrix W W ℝ) - J.adjMatrix ℝ := by
      rw [SimpleGraph.lapMatrix, hreg.degMatrix_eq ℝ]
      ext u v
      by_cases huv : u = v <;> simp [huv, Matrix.natCast_apply]
    rw [hL_eq, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul, hx1, mul_one, hlam] at hL_nonneg
    linarith
  exact le_antisymm hle hge

private lemma maxLapEigenvalue_eq_of_regular [DecidableEq W] {J : SimpleGraph W}
    [DecidableRel J.Adj] {d : ℕ} (hreg : J.IsRegularOfDegree d) :
    J.maxLapEigenvalue =
      (d : ℝ) -
        (J.isSymm_adjMatrix (α := ℝ)).isHermitian.eigenvalues₀
          ⟨Fintype.card W - 1, Nat.sub_lt Fintype.card_pos one_pos⟩ := by
  let hL := J.isHermitian_lapMatrix ℝ
  let hA := (J.isSymm_adjMatrix (α := ℝ)).isHermitian
  have hquad : ∀ x : W → ℝ,
      x ⬝ᵥ (J.lapMatrix ℝ *ᵥ x) =
        (d : ℝ) * (x ⬝ᵥ x) - x ⬝ᵥ (J.adjMatrix ℝ *ᵥ x) := fun x ↦ by
    have hL_eq : J.lapMatrix ℝ = (d : ℝ) • (1 : Matrix W W ℝ) - J.adjMatrix ℝ := by
      rw [SimpleGraph.lapMatrix, hreg.degMatrix_eq ℝ]
      ext u v
      by_cases huv : u = v <;> simp [huv, Matrix.natCast_apply]
    rw [hL_eq, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul]
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card W))
  have hle : J.maxLapEigenvalue ≤
      (d : ℝ) -
        hA.eigenvalues₀ ⟨Fintype.card W - 1, Nat.sub_lt Fintype.card_pos one_pos⟩ := by
    let i₀ : W := e ⟨0, Fintype.card_pos⟩
    let x : W → ℝ := ⇑(hL.eigenvectorBasis i₀)
    have hx1 : x ⬝ᵥ x = 1 := by
      have hnorm : ‖hL.eigenvectorBasis i₀‖ ^ 2 = 1 := by
        rw [hL.eigenvectorBasis.orthonormal.1 i₀, one_pow]
      rw [EuclideanSpace.norm_sq_eq] at hnorm
      simpa [dotProduct, sq, x, Real.norm_eq_abs, sq_abs] using hnorm
    have hLx : x ⬝ᵥ (J.lapMatrix ℝ *ᵥ x) = J.maxLapEigenvalue := by
      rw [hL.mulVec_eigenvectorBasis i₀, dotProduct_smul, smul_eq_mul, hx1, mul_one,
        J.maxLapEigenvalue_def]
      simp [Fintype.card_pos, Matrix.IsHermitian.eigenvalues, i₀, e]
    have hlow := SimpleGraph.eigenvalues₀_last_le_dotProduct_mulVec J.isSymm_adjMatrix x
    rw [hx1, mul_one] at hlow
    have hqx := hquad x
    rw [hx1, mul_one, hLx] at hqx
    linarith
  have hge :
      (d : ℝ) -
          hA.eigenvalues₀ ⟨Fintype.card W - 1, Nat.sub_lt Fintype.card_pos one_pos⟩ ≤
        J.maxLapEigenvalue := by
    let i₁ : W := e ⟨Fintype.card W - 1, Nat.sub_lt Fintype.card_pos one_pos⟩
    let y : W → ℝ := ⇑(hA.eigenvectorBasis i₁)
    have hy1 : y ⬝ᵥ y = 1 := by
      have hnorm : ‖hA.eigenvectorBasis i₁‖ ^ 2 = 1 := by
        rw [hA.eigenvectorBasis.orthonormal.1 i₁, one_pow]
      rw [EuclideanSpace.norm_sq_eq] at hnorm
      simpa [dotProduct, sq, y, Real.norm_eq_abs, sq_abs] using hnorm
    have hAy : y ⬝ᵥ (J.adjMatrix ℝ *ᵥ y) =
        hA.eigenvalues₀ ⟨Fintype.card W - 1, Nat.sub_lt Fintype.card_pos one_pos⟩ := by
      rw [hA.mulVec_eigenvectorBasis i₁, dotProduct_smul, smul_eq_mul, hy1, mul_one]
      simp [Matrix.IsHermitian.eigenvalues, i₁, e]
    have hup := J.dotProduct_lapMatrix_mulVec_le_maxLapEigenvalue y
    rw [hy1, mul_one] at hup
    have hqy := hquad y
    rw [hy1, mul_one, hAy] at hqy
    linarith
  exact le_antisymm hle hge

private lemma maxNormLapEigenvalue_eq_of_regular [DecidableEq W] {J : SimpleGraph W}
    [DecidableRel J.Adj] {d : ℕ} (hreg : J.IsRegularOfDegree d) (hd : 0 < d) :
    J.maxNormLapEigenvalue =
      1 -
        (J.isSymm_adjMatrix (α := ℝ)).isHermitian.eigenvalues₀
            ⟨Fintype.card W - 1, Nat.sub_lt Fintype.card_pos one_pos⟩ /
          (d : ℝ) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hN_eq : J.normLapMatrix = (1 : Matrix W W ℝ) - (d : ℝ)⁻¹ • J.adjMatrix ℝ := by
    ext u v
    by_cases huv : u = v
    · subst huv
      have hdu : 0 < J.degree u := (hreg.degree_eq u).symm ▸ hd
      rw [J.normLapMatrix_apply_self_of_degree_pos hdu]
      simp [SimpleGraph.adjMatrix_apply]
    · by_cases hadj : J.Adj u v
      · have hdu : J.degree u = d := hreg.degree_eq u
        have hdv : J.degree v = d := hreg.degree_eq v
        rw [J.normLapMatrix_apply_of_adj hadj, hdu, hdv]
        simp [huv, hadj, SimpleGraph.adjMatrix_apply, ← sq, Real.sqrt_sq hd_pos.le]
      · simp [huv, hadj, SimpleGraph.adjMatrix_apply]
  have hquad : ∀ x : W → ℝ,
      x ⬝ᵥ (J.normLapMatrix *ᵥ x) =
        (x ⬝ᵥ x) - (d : ℝ)⁻¹ * (x ⬝ᵥ (J.adjMatrix ℝ *ᵥ x)) := fun x ↦ by
    rw [hN_eq, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul]
  let hN := J.isHermitian_normLapMatrix
  let hA := (J.isSymm_adjMatrix (α := ℝ)).isHermitian
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card W))
  have hle : J.maxNormLapEigenvalue ≤
      1 - hA.eigenvalues₀ ⟨Fintype.card W - 1, Nat.sub_lt Fintype.card_pos one_pos⟩ / d := by
    let i₀ : W := e ⟨0, Fintype.card_pos⟩
    let x : W → ℝ := ⇑(hN.eigenvectorBasis i₀)
    have hx1 : x ⬝ᵥ x = 1 := by
      have hnorm : ‖hN.eigenvectorBasis i₀‖ ^ 2 = 1 := by
        rw [hN.eigenvectorBasis.orthonormal.1 i₀, one_pow]
      rw [EuclideanSpace.norm_sq_eq] at hnorm
      simpa [dotProduct, sq, x, Real.norm_eq_abs, sq_abs] using hnorm
    have hNx : x ⬝ᵥ (J.normLapMatrix *ᵥ x) = J.maxNormLapEigenvalue := by
      rw [hN.mulVec_eigenvectorBasis i₀, dotProduct_smul, smul_eq_mul, hx1, mul_one,
        J.maxNormLapEigenvalue_def]
      simp [Fintype.card_pos, Matrix.IsHermitian.eigenvalues, i₀, e]
    have hlow := SimpleGraph.eigenvalues₀_last_le_dotProduct_mulVec J.isSymm_adjMatrix x
    rw [hx1, mul_one] at hlow
    have hqx := hquad x
    rw [hx1, hNx] at hqx
    have hmul : (d : ℝ)⁻¹ *
        hA.eigenvalues₀ ⟨Fintype.card W - 1, Nat.sub_lt Fintype.card_pos one_pos⟩ ≤
        (d : ℝ)⁻¹ * (x ⬝ᵥ (J.adjMatrix ℝ *ᵥ x)) :=
      mul_le_mul_of_nonneg_left hlow (inv_nonneg.mpr hd_pos.le)
    rw [div_eq_mul_inv, mul_comm _ (d : ℝ)⁻¹]
    linarith
  have hge :
      1 - hA.eigenvalues₀ ⟨Fintype.card W - 1, Nat.sub_lt Fintype.card_pos one_pos⟩ / d ≤
        J.maxNormLapEigenvalue := by
    let i₁ : W := e ⟨Fintype.card W - 1, Nat.sub_lt Fintype.card_pos one_pos⟩
    let y : W → ℝ := ⇑(hA.eigenvectorBasis i₁)
    have hy1 : y ⬝ᵥ y = 1 := by
      have hnorm : ‖hA.eigenvectorBasis i₁‖ ^ 2 = 1 := by
        rw [hA.eigenvectorBasis.orthonormal.1 i₁, one_pow]
      rw [EuclideanSpace.norm_sq_eq] at hnorm
      simpa [dotProduct, sq, y, Real.norm_eq_abs, sq_abs] using hnorm
    have hAy : y ⬝ᵥ (J.adjMatrix ℝ *ᵥ y) =
        hA.eigenvalues₀ ⟨Fintype.card W - 1, Nat.sub_lt Fintype.card_pos one_pos⟩ := by
      rw [hA.mulVec_eigenvectorBasis i₁, dotProduct_smul, smul_eq_mul, hy1, mul_one]
      simp [Matrix.IsHermitian.eigenvalues, i₁, e]
    have hup := J.dotProduct_normLapMatrix_mulVec_le_maxNormLapEigenvalue y
    rw [hy1, mul_one] at hup
    have hqy := hquad y
    rw [hy1, hAy] at hqy
    rw [div_eq_mul_inv, mul_comm _ (d : ℝ)⁻¹]
    linarith
  exact le_antisymm hle hge

/-- **Regular-graph reduction to Hoffman's bound (`main.tex:518`)**: if `J` is `d`-regular with
`0 < d`, then `λ₁ = d`, `μ_n = d - λ_n`, `σ_n = 1 - λ_n / d`, and Haemers, Godsil–Newman,
and Harant–Richter all reduce algebraically to Hoffman's bound `n * (-λ_n) / (d - λ_n)`. -/
theorem regular_bounds_eq_hoffman {J : SimpleGraph W} [DecidableRel J.Adj] {d : ℕ}
    (hreg : J.IsRegularOfDegree d) (hd : 0 < d) :
    let lam₁ := maxAdjEigenvalue J
    let lamN := minAdjEigenvalue J
    let hoffman := (Fintype.card W : ℝ) * (-lamN) / ((d : ℝ) - lamN)
    lam₁ = d ∧
      J.maxLapEigenvalue = (d : ℝ) - lamN ∧
      J.maxNormLapEigenvalue = 1 - lamN / (d : ℝ) ∧
      haemersBound J = hoffman ∧
      godsilNewmanBound J = hoffman ∧
      harantRichterBound J = hoffman := by
  classical
  dsimp only
  have hpos : 0 < Fintype.card W := Fintype.card_pos
  have hlam₁ : maxAdjEigenvalue J = d := by
    rw [maxAdjEigenvalue_def, dite_eq_left_of_eq_true (eq_true hpos)]
    exact adjMatrix_eigenvalues₀_zero_of_regular hreg
  have hminN_eq : minAdjEigenvalue J =
      (J.isSymm_adjMatrix (α := ℝ)).isHermitian.eigenvalues₀
        ⟨Fintype.card W - 1, Nat.sub_lt hpos one_pos⟩ := by
    rw [minAdjEigenvalue_def, dite_eq_left_of_eq_true (eq_true hpos)]
  have hmuN : J.maxLapEigenvalue = (d : ℝ) - minAdjEigenvalue J := by
    rw [hminN_eq]
    exact maxLapEigenvalue_eq_of_regular hreg
  have hsigN : J.maxNormLapEigenvalue = 1 - minAdjEigenvalue J / (d : ℝ) := by
    rw [hminN_eq]
    exact maxNormLapEigenvalue_eq_of_regular hreg hd
  have hmin : J.minDegree = d := hreg.minDegree_eq
  have hlamN_lt : minAdjEigenvalue J < 0 := by
    rw [hminN_eq]
    exact J.eigenvalues₀_last_adjMatrix_lt_zero hreg hd
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hd_lamN : (d : ℝ) - minAdjEigenvalue J ≠ 0 := by linarith
  have hsig_ne : (1 : ℝ) - minAdjEigenvalue J / (d : ℝ) ≠ 0 := by
    have hlt : 0 < (1 : ℝ) - minAdjEigenvalue J / (d : ℝ) := by
      have : minAdjEigenvalue J / (d : ℝ) < 0 := div_neg_of_neg_of_pos hlamN_lt hd_pos
      linarith
    exact hlt.ne'
  have hedge : 2 * (J.edgeFinset.card : ℝ) = (Fintype.card W : ℝ) * (d : ℝ) := by
    have hsum : ∑ v : W, J.degree v = 2 * J.edgeFinset.card := J.sum_degrees_eq_twice_card_edges
    have hdeg : Fintype.card W * d = 2 * J.edgeFinset.card := by
      have hconst : ∑ v : W, J.degree v = Fintype.card W * d := by
        simp [hreg.degree_eq]
      exact hconst ▸ hsum
    exact_mod_cast hdeg.symm
  refine ⟨hlam₁, hmuN, hsigN, ?_, ?_, ?_⟩
  · rw [haemersBound_def]
    simp only [hpos, ↓reduceIte, hlam₁, hmin]
    field_simp [hd_pos.ne', hd_lamN]
  · rw [godsilNewmanBound_def, hmuN, hmin]
    ring
  · rw [harantRichterBound_def, hsigN, hmin, hedge]
    field_simp [hd_pos.ne', hd_lamN, hsig_ne]
    ring

end RegularHoffmanReduction

/-! ### 4. Global Upper Bound $q_{\max}$ -/

section GlobalQMax

variable {V : Type*} [Fintype V]

/-- Global spectral upper bound `q_max` (`\eqref{eq:spectral-qmax}`) on `α_k(G)`, computed on the
non-isolated induced subgraph `J = G^k - I` when `G^k ≠ ⊥`, and defaulting to `|V|` when
`G^k = ⊥`. -/
noncomputable def spectralQMax (G : SimpleGraph V) (k : ℕ) : ℕ := by
  classical
  exact if G.graphPower k = ⊥ then Fintype.card V
  else
    let J := gkNonisolated G k
    let B₁ : ℝ := (J.adjInertiaBound : ℝ)
    let B₂ : ℝ := haemersBound J
    let B₃ : ℝ := godsilNewmanBound J
    let B₄ : ℝ := harantRichterBound J
    min (Fintype.card V)
      ((gkIsolatedVertices G k).card + Nat.floor (min B₁ (min B₂ (min B₃ B₄))))

/-- Definitional unfolding of `Arxiv261120957.spectralQMax`. -/
theorem spectralQMax_def (G : SimpleGraph V) (k : ℕ) :
    spectralQMax G k =
      (by
        classical
        exact if G.graphPower k = ⊥ then Fintype.card V
        else
          let J := gkNonisolated G k
          let B₁ : ℝ := (J.adjInertiaBound : ℝ)
          let B₂ : ℝ := haemersBound J
          let B₃ : ℝ := godsilNewmanBound J
          let B₄ : ℝ := harantRichterBound J
          min (Fintype.card V)
            ((gkIsolatedVertices G k).card + Nat.floor (min B₁ (min B₂ (min B₃ B₄))))) :=
  rfl

/-- `spectralQMax G k` never exceeds the vertex cardinality `|V|`. -/
theorem spectralQMax_le_card (G : SimpleGraph V) (k : ℕ) :
    spectralQMax G k ≤ Fintype.card V := by
  classical
  rw [spectralQMax_def]
  split_ifs
  · exact le_rfl
  · exact min_le_left _ _

/-- Validity of `spectralQMax` (`\eqref{eq:spectral-qmax}`): `α_k(G) ≤ spectralQMax G k`. -/
theorem distIndepNum_le_spectralQMax (G : SimpleGraph V) (k : ℕ) :
    G.distIndepNum k ≤ spectralQMax G k := by
  classical
  rw [spectralQMax_def]
  split_ifs with hgk
  · exact distIndepNum_le_card_of_graphPower_eq_bot hgk
  · have hcard : G.distIndepNum k ≤ Fintype.card V := by
      rw [distIndepNum_eq_indepNum_graphPower]
      obtain ⟨s, hs⟩ := (G.graphPower k).exists_isNIndepSet_indepNum
      exact hs.card_eq ▸ s.card_le_univ
    refine le_min hcard ?_
    rw [distIndepNum_eq_card_isolated_add_indepNum_gkNonisolated]
    refine Nat.add_le_add_left ?_ _
    let J := gkNonisolated G k
    have hJ_ne : J ≠ ⊥ := gkNonisolated_ne_bot_of_ne_bot hgk
    have hJ_δ : 0 < J.minDegree := minDegree_gkNonisolated_pos_of_ne_bot hgk
    have h1 : (J.indepNum : ℝ) ≤ (J.adjInertiaBound : ℝ) :=
      Nat.cast_le.mpr (indepNum_le_inertia_bound J)
    have h2 : (J.indepNum : ℝ) ≤ haemersBound J := indepNum_le_haemersBound hJ_ne
    have h3 : (J.indepNum : ℝ) ≤ godsilNewmanBound J := indepNum_le_godsilNewmanBound hJ_ne
    have h4 : (J.indepNum : ℝ) ≤ harantRichterBound J := indepNum_le_harantRichterBound hJ_δ
    exact Nat.le_floor (le_min h1 (le_min h2 (le_min h3 h4)))

/-- Incorporating any additional certified upper bound `b ≥ α_k(G)` (`main.tex:529`) preserves
validity: `α_k(G) ≤ min (spectralQMax G k) b`. -/
theorem distIndepNum_le_min_spectralQMax_of_le (G : SimpleGraph V) (k b : ℕ)
    (hb : G.distIndepNum k ≤ b) :
    G.distIndepNum k ≤ min (spectralQMax G k) b :=
  le_min (distIndepNum_le_spectralQMax G k) hb

end GlobalQMax

/-! ### 5. Numerical Certification and Matching Counterexample -/

section NumericalCertification

variable {W : Type*} [Fintype W]

/-- Conservative interval-enclosure inertia upper bound `B_in^+` (`\eqref{eq:certified-inertia}`):
`min #{i | 0 ≤ b i} #{i | a i ≤ 0}`. -/
noncomputable def certifiedInertiaBound (a b : W → ℝ) : ℕ := by
  classical
  exact min #{i : W | 0 ≤ b i} #{i : W | a i ≤ 0}

/-- Definitional unfolding of `Arxiv261120957.certifiedInertiaBound`. -/
theorem certifiedInertiaBound_def (a b : W → ℝ) :
    certifiedInertiaBound a b =
      (by
        classical
        exact min #{i : W | 0 ≤ b i} #{i : W | a i ≤ 0}) :=
  rfl

/-- **Interval-enclosure certification (`\eqref{eq:certified-inertia}`)**: whenever `[a i, b i]`
encloses the adjacency eigenvalues of `J`, `J.indepNum ≤ J.adjInertiaBound ≤
certifiedInertiaBound a b`. -/
theorem indepNum_le_certifiedInertiaBound (J : SimpleGraph W) {a b : W → ℝ}
    (ha : ∀ i, a i ≤ adjEigenvalues J i)
    (hb : ∀ i, adjEigenvalues J i ≤ b i) :
    J.indepNum ≤ J.adjInertiaBound ∧ J.adjInertiaBound ≤ certifiedInertiaBound a b := by
  classical
  refine ⟨J.indepNum_le_adjInertiaBound, ?_⟩
  rw [J.adjInertiaBound_def, certifiedInertiaBound_def]
  rw [adjEigenvalues_def] at ha hb
  exact (J.isSymm_adjMatrix (α := ℝ)).isHermitian.minInertiaCount_le_of_bounds ha hb

/-- **Sign-tolerance inertia rule (`main.tex:539`)**: if `ε ≥ 0` is a certified error bound
`|lamHat i - λ_i(A(J))| ≤ ε` for every `i`, then
`J.indepNum ≤ certifiedInertiaBound (fun i ↦ lamHat i - ε) (fun i ↦ lamHat i + ε)`. -/
theorem indepNum_le_certifiedInertiaBound_of_tol (J : SimpleGraph W) {lamHat : W → ℝ} {ε : ℝ}
    (herr : ∀ i, |lamHat i - adjEigenvalues J i| ≤ ε) :
    J.indepNum ≤ certifiedInertiaBound (fun i ↦ lamHat i - ε) (fun i ↦ lamHat i + ε) := by
  have ha : ∀ i, lamHat i - ε ≤ adjEigenvalues J i := fun i ↦ by
    have h := abs_sub_le_iff.mp (herr i)
    linarith
  have hb : ∀ i, adjEigenvalues J i ≤ lamHat i + ε := fun i ↦ by
    have h := abs_sub_le_iff.mp (herr i)
    linarith
  have hcert := indepNum_le_certifiedInertiaBound J ha hb
  exact hcert.1.trans hcert.2

/-- **Certified Haemers ratio bound (`\eqref{eq:certified-ratio-bounds}`, first expression)**:
if `J ≠ ⊥`, `0 < u`, `0 < v`, `λ₁ ≤ u`, `-λ_n ≤ v`, and `B_hat` upper-bounds
`|W| * (u * v) / (δ ^ 2 + u * v)`, then `J.indepNum ≤ Nat.floor B_hat`. -/
theorem indepNum_le_floor_certifiedHaemers {J : SimpleGraph W} (hJ : J ≠ ⊥)
    {u v B_hat : ℝ} (hu : 0 < u) (hv : 0 < v)
    (hlam₁ : maxAdjEigenvalue J ≤ u)
    (hlamN : -minAdjEigenvalue J ≤ v)
    (hB : let _ := Classical.decRel J.Adj
      (Fintype.card W : ℝ) * (u * v) / ((J.minDegree : ℝ) ^ 2 + u * v) ≤ B_hat) :
    J.indepNum ≤ Nat.floor B_hat := by
  classical
  have : Nonempty W := SimpleGraph.nonempty_of_ne_bot hJ
  have hpos : 0 < Fintype.card W := Fintype.card_pos
  rw [maxAdjEigenvalue_def, dite_eq_left_of_eq_true (eq_true hpos)] at hlam₁
  rw [minAdjEigenvalue_def, dite_eq_left_of_eq_true (eq_true hpos)] at hlamN
  have h1 := J.indepNum_le_haemers_bound_of_bounds hJ hu hv hlam₁ hlamN
  have hB' : (Fintype.card W : ℝ) * (u * v) / ((J.minDegree : ℝ) ^ 2 + u * v) ≤ B_hat := by
    convert hB
  exact Nat.le_floor (h1.trans hB')

/-- **Certified Godsil–Newman ratio bound (`\eqref{eq:certified-ratio-bounds}`, second
expression)**: if `J ≠ ⊥`, `μ_n ≤ M`, and `B_hat` upper-bounds `|W| * (1 - δ / M)`, then
`J.indepNum ≤ Nat.floor B_hat`. -/
theorem indepNum_le_floor_certifiedGodsilNewman {J : SimpleGraph W} (hJ : J ≠ ⊥)
    {M B_hat : ℝ} (hM : J.maxLapEigenvalue ≤ M)
    (hB : let _ := Classical.decRel J.Adj
      (Fintype.card W : ℝ) * (1 - (J.minDegree : ℝ) / M) ≤ B_hat) :
    J.indepNum ≤ Nat.floor B_hat := by
  classical
  have hpos : 0 < J.maxLapEigenvalue := SimpleGraph.maxLapEigenvalue_pos_of_ne_bot hJ
  have hM_ne : M ≠ 0 := (hpos.trans_le hM).ne'
  have h1 := J.indepNum_le_godsil_newman_bound_of_le hJ hM
  have heq : (Fintype.card W : ℝ) * (M - (J.minDegree : ℝ)) / M =
      (Fintype.card W : ℝ) * (1 - (J.minDegree : ℝ) / M) := by
    field_simp [hM_ne]
  rw [heq] at h1
  have hB' : (Fintype.card W : ℝ) * (1 - (J.minDegree : ℝ) / M) ≤ B_hat := by convert hB
  exact Nat.le_floor (h1.trans hB')

/-- **Certified Harant–Richter ratio bound (`\eqref{eq:certified-ratio-bounds}`, third
expression)**: if `0 < J.minDegree`, `σ_n ≤ S`, and `B_hat` upper-bounds
`(2 * |E| / δ) * (1 - 1 / S)`, then `J.indepNum ≤ Nat.floor B_hat`. -/
theorem indepNum_le_floor_certifiedHarantRichter {J : SimpleGraph W}
    (hδ : let _ := Classical.decRel J.Adj; 0 < J.minDegree)
    {S B_hat : ℝ} (hS : J.maxNormLapEigenvalue ≤ S)
    (hB : let _ := Classical.decRel J.Adj
      (2 * (J.edgeFinset.card : ℝ) / (J.minDegree : ℝ)) * (1 - 1 / S) ≤ B_hat) :
    J.indepNum ≤ Nat.floor B_hat := by
  classical
  have hδ' : 0 < J.minDegree := by convert hδ
  have hS_pos : 0 < S :=
    (zero_lt_one.trans_le (J.one_le_maxNormLapEigenvalue_of_minDegree_pos hδ')).trans_le hS
  have h1 := J.indepNum_le_harant_richter_bound_of_le hδ' hS
  have heq : (S - 1) / S = 1 - 1 / S := by
    field_simp [hS_pos.ne']
  rw [heq] at h1
  have hB' : (2 * (J.edgeFinset.card : ℝ) / (J.minDegree : ℝ)) * (1 - 1 / S) ≤ B_hat := by
    convert hB
  exact Nat.le_floor (h1.trans hB')

omit [Fintype W] in
/-- **Subset omission preserves validity (`main.tex:552`)**: taking the minimum over any nonempty
subset of certified real upper bounds `B` on `(J.indepNum : ℝ)` and flooring preserves
`J.indepNum ≤ ⌊min⌋`. -/
theorem indepNum_le_floor_inf'_certified (J : SimpleGraph W) {ι : Type*} (T : Finset ι)
    (hT : T.Nonempty) (B : ι → ℝ) (hB : ∀ j ∈ T, (J.indepNum : ℝ) ≤ B j) :
    J.indepNum ≤ Nat.floor (T.inf' hT B) :=
  Nat.le_floor ((Finset.le_inf'_iff hT B).mpr hB)

end NumericalCertification

section MatchingCounterexample

/-- The matching graph on `1000` vertices (`main.tex:554`): vertices `u, v : Fin 1000` are
adjacent iff `u.val / 2 = v.val / 2` and `u ≠ v`. -/
def matching1000 : SimpleGraph (Fin 1000) where
  Adj u v := u.val / 2 = v.val / 2 ∧ u ≠ v
  symm := ⟨fun _ _ ⟨h1, h2⟩ ↦ ⟨h1.symm, h2.symm⟩⟩
  loopless := ⟨fun _ ⟨_, hne⟩ ↦ hne rfl⟩

/-- Definitional unfolding of `Arxiv261120957.matching1000`. -/
theorem matching1000_def (u v : Fin 1000) :
    matching1000.Adj u v = (u.val / 2 = v.val / 2 ∧ u ≠ v) :=
  rfl

instance instDecidableRelMatching1000Adj : DecidableRel matching1000.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u.val / 2 = v.val / 2 ∧ u ≠ v))

private def matchingPartner (u : Fin 1000) : Fin 1000 :=
  if h : u.val % 2 = 0 then ⟨u.val + 1, by have := u.isLt; omega⟩
  else ⟨u.val - 1, by have := u.isLt; omega⟩

private lemma matchingPartner_adj (u : Fin 1000) : matching1000.Adj u (matchingPartner u) := by
  dsimp [matchingPartner, matching1000]
  have hu : u.val < 1000 := u.isLt
  by_cases h : u.val % 2 = 0
  · simp only [h, ↓reduceDIte, Fin.ext_iff]
    exact ⟨by omega, by omega⟩
  · simp only [h, ↓reduceDIte, Fin.ext_iff]
    exact ⟨by omega, by omega⟩

private lemma matching1000_adj_iff_eq_partner (u v : Fin 1000) :
    matching1000.Adj u v ↔ v = matchingPartner u := by
  constructor
  · intro ⟨hdiv, hne⟩
    ext
    dsimp [matchingPartner]
    have hne' : u.val ≠ v.val := Fin.val_ne_of_ne hne
    split_ifs with h <;> dsimp <;> omega
  · rintro rfl
    exact matchingPartner_adj u

private lemma matching1000_degree (u : Fin 1000) : matching1000.degree u = 1 := by
  rw [← matching1000.card_neighborFinset_eq_degree]
  have hnf : matching1000.neighborFinset u = {matchingPartner u} := by
    ext v
    rw [matching1000.mem_neighborFinset, Finset.mem_singleton, matching1000_adj_iff_eq_partner]
  rw [hnf, Finset.card_singleton]

private lemma matching1000_minDegree : matching1000.minDegree = 1 := by
  have hreg : matching1000.IsRegularOfDegree 1 := matching1000_degree
  exact hreg.minDegree_eq

private lemma matching1000_edgeFinset_card : matching1000.edgeFinset.card = 500 := by
  have hsum := matching1000.sum_degrees_eq_twice_card_edges
  simp [matching1000_degree] at hsum
  omega

private lemma matching1000_indepNum : matching1000.indepNum = 500 := by
  apply le_antisymm
  · obtain ⟨S, hS⟩ := matching1000.exists_isNIndepSet_indepNum
    rw [← hS.card_eq]
    let f : Fin 1000 → Fin 500 := fun u ↦ ⟨u.val / 2, by omega⟩
    have hinj : Set.InjOn f (S : Set (Fin 1000)) := by
      intro u hu v hv huv
      by_contra hne
      have hdiv : u.val / 2 = v.val / 2 := Fin.val_eq_of_eq huv
      exact hS.isIndepSet hu hv hne ⟨hdiv, hne⟩
    calc S.card
        = (S.image f).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ Fintype.card (Fin 500) := Finset.card_le_univ _
      _ = 500 := Fintype.card_fin 500
  · let E : Finset (Fin 1000) := Finset.univ.filter fun u : Fin 1000 ↦ u.val % 2 = 0
    have hE_ind : matching1000.IsIndepSet (E : Set (Fin 1000)) := by
      intro u hu v hv hne ⟨hdiv, _⟩
      simp only [Finset.mem_coe, E, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
      have huval : u.val = v.val := by omega
      exact hne (Fin.ext huval)
    have hE_card : E.card = 500 := by
      let f : Fin 500 → Fin 1000 := fun i ↦ ⟨2 * i.val, by omega⟩
      have hf_inj : Function.Injective f := fun a b h ↦ by
        have h1 : 2 * a.val = 2 * b.val := congrArg Fin.val h
        exact Fin.ext (by omega)
      let g : Fin 500 ↪ Fin 1000 := ⟨f, hf_inj⟩
      have himg : Finset.univ.map g = E := by
        ext u
        simp only [Finset.mem_map, Finset.mem_univ, true_and, g, E, Finset.mem_filter]
        constructor
        · rintro ⟨i, rfl⟩
          change (2 * i.val) % 2 = 0
          omega
        · intro hu
          refine ⟨⟨u.val / 2, by omega⟩, Fin.ext ?_⟩
          change 2 * (u.val / 2) = u.val
          omega
      rw [← himg, Finset.card_map, Finset.card_univ, Fintype.card_fin]
    exact hE_card ▸ hE_ind.card_le_indepNum

private lemma matching1000_maxNormLapEigenvalue : matching1000.maxNormLapEigenvalue = 2 := by
  apply le_antisymm (SimpleGraph.maxNormLapEigenvalue_le_two matching1000)
  let x : Fin 1000 → ℝ := fun u ↦ if u.val % 2 = 0 then 1 else -1
  have hxx : x ⬝ᵥ x = 1000 := by
    have hpt : ∀ u : Fin 1000, x u * x u = 1 := fun u ↦ by
      dsimp [x]
      split_ifs <;> norm_num
    simp [dotProduct, hpt]
  have hquad : x ⬝ᵥ (matching1000.normLapMatrix *ᵥ x) = 2 * 1000 := by
    rw [matching1000.dotProduct_normLapMatrix_mulVec_eq_half_sum]
    have hterm : ∀ u v : Fin 1000,
        (if matching1000.Adj u v then
            (x u / Real.sqrt (matching1000.degree u) -
              x v / Real.sqrt (matching1000.degree v)) ^ 2
          else 0) = if v = matchingPartner u then 4 else 0 := fun u v ↦ by
      by_cases hadj : matching1000.Adj u v
      · have hv : v = matchingPartner u := (matching1000_adj_iff_eq_partner u v).mp hadj
        subst hv
        simp only [hadj, ↓reduceIte]
        rw [matching1000_degree u, matching1000_degree (matchingPartner u)]
        simp only [Nat.cast_one, Real.sqrt_one, div_one, x, matchingPartner]
        by_cases h0 : u.val % 2 = 0
        · have hmod : (u.val + 1) % 2 ≠ 0 := by omega
          simp [h0, hmod]
          norm_num
        · have hmod : (u.val - 1) % 2 = 0 := by omega
          simp [h0, hmod]
          norm_num
      · have hv : v ≠ matchingPartner u :=
          fun h ↦ hadj ((matching1000_adj_iff_eq_partner u v).mpr h)
        simp only [hadj, hv, ↓reduceIte]
    have hsum : (∑ u : Fin 1000, ∑ v : Fin 1000,
        if matching1000.Adj u v then
          (x u / Real.sqrt (matching1000.degree u) -
            x v / Real.sqrt (matching1000.degree v)) ^ 2
        else 0) = 4 * 1000 := by
      have h1 : (∑ u : Fin 1000, ∑ v : Fin 1000,
          if matching1000.Adj u v then
            (x u / Real.sqrt (matching1000.degree u) -
              x v / Real.sqrt (matching1000.degree v)) ^ 2
          else 0) = ∑ u : Fin 1000, ∑ v : Fin 1000,
            if v = matchingPartner u then (4 : ℝ) else 0 :=
        Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ hterm u v
      have h2 : (∑ u : Fin 1000, ∑ v : Fin 1000,
          if v = matchingPartner u then (4 : ℝ) else 0) = ∑ _u : Fin 1000, (4 : ℝ) :=
        Finset.sum_congr rfl fun u _ ↦ by simp
      rw [h1, h2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    rw [hsum]
    ring
  have hray := matching1000.dotProduct_normLapMatrix_mulVec_le_maxNormLapEigenvalue x
  rw [hxx, hquad] at hray
  linarith

/-- **Matching-on-1000 uncertified-guard counterexample (`main.tex:554`)**:
`matching1000` has `α_1 = 500`, `δ = 1`, `|E| = 500`, and `σ_n = 2`. Substituting
`σ_hat = 1.99991` (error `< 10⁻⁴`) into Theorem `thm:harant_richter_bound` and applying
`⌊β_hat + 0.01⌋` yields `499 < 500 = α_1(matching1000)`. -/
theorem matching1000_uncertified_counterexample :
    let σ_hat : ℝ := (199991 : ℝ) / 100000
    let β_hat : ℝ :=
      (2 * (matching1000.edgeFinset.card : ℝ) / (matching1000.minDegree : ℝ)) *
        ((σ_hat - 1) / σ_hat)
    matching1000.indepNum = 500 ∧
      matching1000.minDegree = 1 ∧
      matching1000.edgeFinset.card = 500 ∧
      matching1000.maxNormLapEigenvalue = 2 ∧
      |σ_hat - matching1000.maxNormLapEigenvalue| < (10 : ℝ) ^ (-4 : ℤ) ∧
      Nat.floor (β_hat + (1 : ℝ) / 100) = 499 ∧
      Nat.floor (β_hat + (1 : ℝ) / 100) < matching1000.indepNum := by
  intro σ_hat β_hat
  have hind := matching1000_indepNum
  have hmin := matching1000_minDegree
  have hedge := matching1000_edgeFinset_card
  have hsig := matching1000_maxNormLapEigenvalue
  have hfloor : Nat.floor (β_hat + (1 : ℝ) / 100) = 499 := by
    have hval : β_hat + (1 : ℝ) / 100 =
        (2 * (500 : ℝ) / 1) * (((199991 : ℝ) / 100000 - 1) / ((199991 : ℝ) / 100000)) +
          1 / 100 := by
      dsimp [β_hat, σ_hat]
      rw [hedge, hmin]
      norm_num
    rw [hval]
    rw [Nat.floor_eq_iff (by norm_num)]
    norm_num
  refine ⟨hind, hmin, hedge, hsig, ?_, hfloor, ?_⟩
  · rw [hsig]
    dsimp [σ_hat]
    norm_num
  · omega

end MatchingCounterexample

end Arxiv261120957
