module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lihua Feng, Lu Lu, Tingzeng Wu, "Spectral
   extremal hypergraphs without long Berge cycles", arXiv:2609.25030,
   https://arxiv.org/abs/2609.25030. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2609_25030/README.md.
-/

public import PaperLib.Combinatorics.Hypergraph.BergeCycleBound
public import PaperLib.Combinatorics.Hypergraph.LinearBerge
public import PaperLib.Combinatorics.Hypergraph.SpectralSubhypergraph
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import PaperLib.LinearAlgebra.NonnegativeTensor.PerronFrobenius
import Mathlib.Data.Fintype.Powerset
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Definitions and Extremal Candidates for Berge-Cycle-Free Spectral Extremal Hypergraphs

This module formalizes the foundational definitions, spectral quantities, link/cone constructions,
and extremal candidate hypergraphs from Sections 1, 2, and 4 of Lihua Feng, Lu Lu, and Tingzeng Wu,
*Spectral extremal hypergraphs without long Berge cycles* (`arXiv:2609.25030v1`), under standard
Lean axioms on canonical `TauCeti.UniformHypergraph`, `SimpleGraph`, `Hypergraph`, and
`Hypermatrix` carriers.

## Main declarations

- `Papers.arxiv_2609_25030.IsBergeLongCycleFree`: absence of Berge cycles of length at least `k`.
- `Papers.arxiv_2609_25030.polyEval`, `Papers.arxiv_2609_25030.adjSpectralRadius`,
  `Papers.arxiv_2609_25030.spex`, `Papers.arxiv_2609_25030.asympConst`: homogeneous adjacency
  form $P_{\mathcal{H}}(x)$, adjacency-tensor spectral radius $\rho(\mathcal{H})$, extremal
  spectral function $\mathrm{spex}_r(n, k)$, and asymptotic constant $L_{r,s}$.
- `Papers.arxiv_2609_25030.oddCandidateOn`, `Papers.arxiv_2609_25030.oddCandidate`,
  `Papers.arxiv_2609_25030.evenCandidateOn`, `Papers.arxiv_2609_25030.evenCandidate`: odd and
  even extremal candidate `r`-uniform hypergraphs $\mathcal{S}_{n,s}^{(r)}$ and
  $\mathcal{S}_{n,s}^{(r),+}$, together with isomorphism invariance across choices of core `s`-sets
  and outside pairs.
- `Papers.arxiv_2609_25030.restrictedLink`, `Papers.arxiv_2609_25030.vertProd`,
  `Papers.arxiv_2609_25030.elemSymm`, `Papers.arxiv_2609_25030.elemSymmFin`,
  `Papers.arxiv_2609_25030.edgeSupport`, `Papers.arxiv_2609_25030.vertexCone`: restricted
  vertex links $L_U(v)$, vertex-subset monomials $x_A$, elementary symmetric sums $e_j$, hyperedge
  support $\mathrm{supp}(\mathcal{L})$, and vertex cones $y * \mathcal{L}$.
- `Papers.arxiv_2609_25030.goodVerts`, `Papers.arxiv_2609_25030.badVerts`: good and bad outside
  vertex sets relative to a core set `S`.

## Source correspondence

- Section 1 (`SpectraForbiddenLong0819.tex`, lines 82–91): Berge cycles and `IsBergeLongCycleFree`.
- Section 1, Eq. (2) (`SpectraForbiddenLong0819.tex`, lines 116–129): `polyEval`,
  `adjSpectralRadius`, `adjSpectralRadius_eq_sSup`.
- Section 1, Eqs. (3)–(4) (`SpectraForbiddenLong0819.tex`, lines 172–214): `spex`, `asympConst`,
  `coreFin`, `oddCandidateOn`, `oddCandidate`, `evenCandidateOn`, `evenCandidate`,
  `oddCandidateOnIso`, `evenCandidateOnIso`.
- Section 2, Eq. (5) (`SpectraForbiddenLong0819.tex`, lines 310–354, 514–517): 2-shadow projection
  `containsBerge_cycleGraph_primalGraph`, `restrictedLink`, `vertProd`, `elemSymm`, `elemSymmFin`,
  `edgeSupport`, `vertexCone`.
- Section 4 (`SpectraForbiddenLong0819.tex`, lines 979–1032): `goodVerts`, `badVerts`.
-/

public section

namespace Papers.arxiv_2609_25030

open Finset SimpleGraph TauCeti

/-! ### Berge cycles and Berge-$C_{\ge k}$-freeness -/

section BergeCycles

variable {r : ℕ} {V U : Type*}

/-- An `r`-uniform hypergraph `H` is *Berge-$C_{\ge k}$-free* if it contains no Berge copy of
`SimpleGraph.cycleGraph ℓ` for any cycle length `ℓ ≥ 3` with `k ≤ ℓ`. -/
def IsBergeLongCycleFree (k : ℕ) (H : UniformHypergraph r V) : Prop :=
  ∀ ℓ : ℕ, 3 ≤ ℓ → k ≤ ℓ → H.IsBergeFree (cycleGraph ℓ)

lemma isBergeLongCycleFree_def (k : ℕ) (H : UniformHypergraph r V) :
    IsBergeLongCycleFree k H = ∀ ℓ : ℕ, 3 ≤ ℓ → k ≤ ℓ → H.IsBergeFree (cycleGraph ℓ) := by rfl

@[simp, grind =]
lemma isBergeLongCycleFree_iff {k : ℕ} {H : UniformHypergraph r V} :
    IsBergeLongCycleFree k H ↔ ∀ ℓ : ℕ, 3 ≤ ℓ → k ≤ ℓ → H.IsBergeFree (cycleGraph ℓ) := by
  rfl

/-- For `3 ≤ k`, `IsBergeLongCycleFree k H` is equivalent to `H.IsBergeFree (cycleGraph ℓ)` for all
`ℓ ≥ k`. -/
lemma isBergeLongCycleFree_iff_of_three_le {k : ℕ} (hk : 3 ≤ k) {H : UniformHypergraph r V} :
    IsBergeLongCycleFree k H ↔ ∀ ℓ : ℕ, k ≤ ℓ → H.IsBergeFree (cycleGraph ℓ) := by
  rw [isBergeLongCycleFree_iff]
  exact ⟨fun h ℓ hℓ ↦ h ℓ (hk.trans hℓ) hℓ, fun h ℓ _ hℓ ↦ h ℓ hℓ⟩

lemma IsBergeLongCycleFree.mono_k {k k' : ℕ} {H : UniformHypergraph r V}
    (h : IsBergeLongCycleFree k H) (hkk' : k ≤ k') : IsBergeLongCycleFree k' H := by
  rw [isBergeLongCycleFree_iff] at h ⊢
  exact fun ℓ h3 hℓ ↦ h ℓ h3 (hkk'.trans hℓ)

lemma IsBergeLongCycleFree.anti_edges {k : ℕ} {H H' : UniformHypergraph r V}
    (h : IsBergeLongCycleFree k H') (hsub : H.edges ⊆ H'.edges) : IsBergeLongCycleFree k H := by
  rw [isBergeLongCycleFree_iff] at h ⊢
  exact fun ℓ h3 hℓ ↦ (h ℓ h3 hℓ).anti_edges hsub

lemma IsBergeLongCycleFree.induce [DecidableEq V] {k : ℕ} {H : UniformHypergraph r V}
    (h : IsBergeLongCycleFree k H) (S : Finset V) : IsBergeLongCycleFree k (H.induce S) :=
  h.anti_edges (by rw [UniformHypergraph.edges_induce]; exact filter_subset _ _)

lemma IsBergeLongCycleFree.restrictSubtype [DecidableEq V] {k : ℕ} {H : UniformHypergraph r V}
    (h : IsBergeLongCycleFree k H) (S : Finset V) :
    IsBergeLongCycleFree k (H.restrictSubtype S) := by
  rw [isBergeLongCycleFree_iff] at h ⊢
  exact fun ℓ h3 hℓ ↦ (h ℓ h3 hℓ).restrictSubtype S

lemma isBergeLongCycleFree_of_mapEmb_edges_subset {k : ℕ} {H' : UniformHypergraph r U}
    {H : UniformHypergraph r V} {f : U ↪ V} (hsub : (H'.mapEmb f).edges ⊆ H.edges)
    (hfree : IsBergeLongCycleFree k H) : IsBergeLongCycleFree k H' := by
  rw [isBergeLongCycleFree_iff] at hfree ⊢
  exact fun ℓ h3 hℓ ↦ UniformHypergraph.isBergeFree_of_mapEmb_edges_subset hsub (hfree ℓ h3 hℓ)

/-- Isomorphic uniform hypergraphs have the same Berge-$C_{\ge k}$-freeness. -/
theorem isBergeLongCycleFree_iso_iff {k : ℕ} {H₁ : UniformHypergraph r U}
    {H₂ : UniformHypergraph r V} (φ : H₁.Iso H₂) :
    IsBergeLongCycleFree k H₁ ↔ IsBergeLongCycleFree k H₂ := by
  simp only [isBergeLongCycleFree_iff, φ.isBergeFree_iff]

/-- The edgeless `r`-uniform hypergraph is Berge-$C_{\ge k}$-free for every `k`. -/
theorem isBergeLongCycleFree_empty (r k : ℕ) (V : Type*) :
    IsBergeLongCycleFree k (UniformHypergraph.empty r V) := by
  rw [isBergeLongCycleFree_iff]
  intro ℓ h3 _
  refine UniformHypergraph.isBergeFree_empty_of_ne_bot fun hbot ↦ ?_
  obtain ⟨m, rfl⟩ : ∃ m, ℓ = m + 3 := ⟨ℓ - 3, by omega⟩
  have hadj : (cycleGraph (m + 3)).Adj 0 1 := TauCeti.cycleGraph_adj_add_one (by omega) 0
  rw [hbot] at hadj
  exact hadj

/-- Every Berge copy of `cycleGraph ℓ` (`3 ≤ ℓ`) in `H` projects to an ordinary cycle of length `ℓ`
on the same base vertices in the 2-shadow `H.primalGraph`. -/
theorem containsBerge_cycleGraph_primalGraph {H : UniformHypergraph r V} {ℓ : ℕ} (hℓ : 3 ≤ ℓ)
    (hc : H.ContainsBerge (cycleGraph ℓ)) :
    ∃ v : Fin ℓ ↪ V, ∀ i : Fin ℓ, H.primalGraph.Adj (v i) (v (finRotate ℓ i)) := by
  obtain ⟨v, e, hinc⟩ := (UniformHypergraph.containsBerge_cycleGraph_iff_finRotate hℓ).mp hc
  refine ⟨v, fun i ↦ UniformHypergraph.primalGraph_adj.mpr ⟨fun hEq ↦ ?_, (e i).1, (e i).2, hinc i⟩⟩
  have hrot : finRotate ℓ i = i := v.injective hEq.symm
  obtain ⟨m, rfl⟩ : ∃ m, ℓ = m + 3 := ⟨ℓ - 3, by omega⟩
  rw [finRotate_apply] at hrot
  have hval := congrArg Fin.val (add_left_cancel (a := i) (hrot.trans (add_zero i).symm))
  rw [Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < m + 3), Fin.val_zero] at hval
  omega

/-- For `[Nonempty V]`, `H.toHypergraph.IsConnected` is equivalent to connectedness of the 2-shadow
`H.primalGraph`. -/
theorem toHypergraph_isConnected_iff_primalGraph_connected [Nonempty V]
    (H : UniformHypergraph r V) :
    H.toHypergraph.IsConnected ↔ H.primalGraph.Connected := by
  rw [UniformHypergraph.primalGraph_def]
  constructor
  · rintro ⟨_, hreach⟩
    refine ⟨fun u v ↦ ?_⟩
    have hv := hreach (H.toHypergraph_vertexSet.symm ▸ Set.mem_univ u)
      (H.toHypergraph_vertexSet.symm ▸ Set.mem_univ v)
    have hind := (Hypergraph.primalGraph_induce_reachable_iff (H := H.toHypergraph)
      (u := ⟨u, H.toHypergraph_vertexSet.symm ▸ Set.mem_univ u⟩)
      (v := ⟨v, H.toHypergraph_vertexSet.symm ▸ Set.mem_univ v⟩)).mpr hv
    exact hind.map (SimpleGraph.Embedding.induce _).toHom
  · intro hconn
    obtain ⟨v₀⟩ := ‹Nonempty V›
    refine ⟨⟨v₀, H.toHypergraph_vertexSet.symm ▸ Set.mem_univ v₀⟩, fun u hu v hv ↦ ?_⟩
    have hreach : H.toHypergraph.primalGraph.Reachable u v := hconn.preconnected u v
    rw [SimpleGraph.reachable_iff_reflTransGen] at hreach
    refine ⟨hu, hv, ?_⟩
    clear hv
    induction hreach with
    | refl => exact .refl
    | tail _ hadj ih => exact ih.tail (Hypergraph.primalGraph_adj.mp hadj).2

end BergeCycles

/-! ### Homogeneous form, spectral radius, isomorphism invariance, and $\mathrm{spex}_r(n, k)$ -/

section SpectralQuantities

/-- The homogeneous degree-`r` form $P_{\mathcal{H}}(x) = r \sum_{e \in E(\mathcal{H})}
\prod_{v \in e} x_v$ of an `r`-uniform hypergraph `H`. -/
def polyEval {r : ℕ} {V : Type*} (H : UniformHypergraph r V) (x : V → ℝ) : ℝ :=
  (r : ℝ) * ∑ e ∈ H.edges, ∏ v ∈ e, x v

lemma polyEval_def {r : ℕ} {V : Type*} (H : UniformHypergraph r V) :
    polyEval H = fun x ↦ (r : ℝ) * ∑ e ∈ H.edges, ∏ v ∈ e, x v := by rfl

@[simp, grind =]
lemma polyEval_apply {r : ℕ} {V : Type*} (H : UniformHypergraph r V) (x : V → ℝ) :
    polyEval H x = (r : ℝ) * ∑ e ∈ H.edges, ∏ v ∈ e, x v := by rfl

/-- For `1 ≤ r` on a finite vertex type, `polyEval H x` agrees with `Hypermatrix.eval` of the
adjacency tensor `H.toHypergraph.adjTensor r`. -/
lemma eval_adjTensor_eq_polyEval {r : ℕ} (hr : 1 ≤ r) {V : Type*} [Fintype V]
    (H : UniformHypergraph r V) (x : V → ℝ) :
    Hypermatrix.eval (H.toHypergraph.adjTensor r) x = polyEval H x := by
  rw [polyEval_apply, H.eval_adjTensor_eq hr x]

/-- Adjacency-tensor spectral radius $\rho(\mathcal{H})$ of a finite `r`-uniform hypergraph `H`,
defined via the canonical `Hypergraph.spectralRadius r H.toHypergraph`. -/
noncomputable def adjSpectralRadius {r : ℕ} {V : Type*} [Fintype V]
    (H : UniformHypergraph r V) : ℝ :=
  H.toHypergraph.spectralRadius r

lemma adjSpectralRadius_def {r : ℕ} {V : Type*} [Fintype V] :
    (adjSpectralRadius : UniformHypergraph r V → ℝ) =
      fun H ↦ H.toHypergraph.spectralRadius r := by rfl

@[simp, grind =]
lemma adjSpectralRadius_apply {r : ℕ} {V : Type*} [Fintype V] (H : UniformHypergraph r V) :
    adjSpectralRadius H = H.toHypergraph.spectralRadius r := by rfl

lemma adjSpectralRadius_nonneg {r : ℕ} {V : Type*} [Fintype V] (H : UniformHypergraph r V) :
    0 ≤ adjSpectralRadius H := by
  rw [adjSpectralRadius_apply]
  exact H.toHypergraph.spectralRadius_nonneg r

/-- Variational formula for $\rho(\mathcal{H})$: for `2 ≤ r` and `[Nonempty V]`,
`adjSpectralRadius H` is the supremum of `polyEval H x` over the nonnegative `ℓ_r` unit sphere. -/
theorem adjSpectralRadius_eq_sSup {r : ℕ} (hr : 2 ≤ r) {V : Type*} [Fintype V] [Nonempty V]
    (H : UniformHypergraph r V) :
    adjSpectralRadius H = sSup (polyEval H '' Hypermatrix.unitSphereNonneg r V) := by
  have heq : Hypermatrix.eval (H.toHypergraph.adjTensor r) = polyEval H :=
    funext (eval_adjTensor_eq_polyEval (by omega) H)
  rw [adjSpectralRadius_apply, Hypergraph.spectralRadius_def,
    Hypermatrix.spectralRadius_eq_sSup_eval_unitSphereNonneg hr
      (H.toHypergraph.isSymmetric_adjTensor r) (H.toHypergraph.isNonneg_adjTensor r), heq]

/-- For `2 ≤ r` and `[Nonempty V]`, `adjSpectralRadius H` is the attained maximum of `polyEval H`
on `Hypermatrix.unitSphereNonneg r V`. -/
theorem isGreatest_polyEval_unitSphereNonneg {r : ℕ} (hr : 2 ≤ r) {V : Type*} [Fintype V]
    [Nonempty V] (H : UniformHypergraph r V) :
    IsGreatest (polyEval H '' Hypermatrix.unitSphereNonneg r V) (adjSpectralRadius H) := by
  have heq : Hypermatrix.eval (H.toHypergraph.adjTensor r) = polyEval H :=
    funext (eval_adjTensor_eq_polyEval (by omega) H)
  rw [adjSpectralRadius_apply, Hypergraph.spectralRadius_def, ← heq]
  exact Hypermatrix.isGreatest_eval_unitSphereNonneg hr
    (H.toHypergraph.isSymmetric_adjTensor r) (H.toHypergraph.isNonneg_adjTensor r)

/-- Rayleigh upper bound `polyEval H x ≤ adjSpectralRadius H` on the nonnegative `ℓ_r` unit
sphere. -/
theorem polyEval_le_adjSpectralRadius {r : ℕ} (hr : 2 ≤ r) {V : Type*} [Fintype V] [Nonempty V]
    (H : UniformHypergraph r V) {x : V → ℝ} (hx : x ∈ Hypermatrix.unitSphereNonneg r V) :
    polyEval H x ≤ adjSpectralRadius H :=
  (isGreatest_polyEval_unitSphereNonneg hr H).2 ⟨x, hx, rfl⟩

/-- Monotonicity of `adjSpectralRadius` with respect to edge inclusion. -/
theorem adjSpectralRadius_mono {r : ℕ} (hr : 2 ≤ r) {V : Type*} [Fintype V] [Nonempty V]
    {H₁ H₂ : UniformHypergraph r V} (hsub : H₁.edges ⊆ H₂.edges) :
    adjSpectralRadius H₁ ≤ adjSpectralRadius H₂ := by
  classical
  rw [adjSpectralRadius_apply, adjSpectralRadius_apply, Hypergraph.spectralRadius_def,
    Hypergraph.spectralRadius_def]
  refine Hypermatrix.spectralRadius_mono hr (H₁.toHypergraph.isSymmetric_adjTensor r)
    (H₁.toHypergraph.isNonneg_adjTensor r) (H₂.toHypergraph.isSymmetric_adjTensor r) fun m ↦ ?_
  rw [Hypergraph.adjTensor_apply, Hypergraph.adjTensor_apply]
  split_ifs with h1 h2 h2
  · exact le_rfl
  · rcases (UniformHypergraph.toHypergraph_edgeSet H₁ ▸ h1) with ⟨f, hf, hfm⟩
    exact absurd (UniformHypergraph.toHypergraph_edgeSet H₂ ▸ ⟨f, hsub hf, hfm⟩) h2
  · positivity
  · exact le_rfl

/-- Isomorphic finite `r`-uniform hypergraphs (`2 ≤ r`) have equal `adjSpectralRadius`. -/
theorem adjSpectralRadius_iso_eq {r : ℕ} (hr : 2 ≤ r) {U V : Type*} [Fintype U] [Fintype V]
    {H₁ : UniformHypergraph r U} {H₂ : UniformHypergraph r V} (φ : H₁.Iso H₂) :
    adjSpectralRadius H₁ = adjSpectralRadius H₂ := by
  have hmap : H₁.mapEmb φ.toEquiv.toEmbedding = H₂ := by
    ext e
    simp only [UniformHypergraph.mem_mapEmb_edges_iff]
    constructor
    · rintro ⟨f, hf, rfl⟩
      exact φ.map_mem_edges_iff.mpr hf
    · intro he
      refine ⟨e.map φ.toEquiv.symm.toEmbedding, ?_, ?_⟩
      · have himg : (e.map φ.toEquiv.symm.toEmbedding).map φ.toEquiv.toEmbedding = e := by
          ext v; simp
        exact φ.map_mem_edges_iff.mp (himg.symm ▸ he)
      · ext v; simp
  rw [adjSpectralRadius_apply, adjSpectralRadius_apply, ← hmap,
    UniformHypergraph.spectralRadius_mapEmb hr]

/-- The spectral extremal function $\mathrm{spex}_r(n, k)$: the maximum of $\rho(\mathcal{H})$
over all `n`-vertex Berge-$C_{\ge k}$-free `r`-uniform hypergraphs on `Fin n`. -/
noncomputable def spex (r n k : ℕ) : ℝ :=
  sSup {t : ℝ | ∃ H : UniformHypergraph r (Fin n),
    IsBergeLongCycleFree k H ∧ t = adjSpectralRadius H}

lemma spex_def (r n k : ℕ) :
    spex r n k = sSup {t : ℝ | ∃ H : UniformHypergraph r (Fin n),
      IsBergeLongCycleFree k H ∧ t = adjSpectralRadius H} := by rfl

private noncomputable instance instFintypeUniformHypergraph (r : ℕ) (V : Type*) [Fintype V]
    [DecidableEq V] : Fintype (UniformHypergraph r V) :=
  Fintype.ofEquiv {E : Finset (Finset V) // ∀ e ∈ E, #e = r}
    { toFun := fun ⟨E, hE⟩ ↦ ⟨E, hE⟩
      invFun := fun H ↦ ⟨H.edges, H.edge_card⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }

/-- For every `r, n, k : ℕ`, `spex r n k` is attained by a Berge-$C_{\ge k}$-free `r`-uniform
hypergraph on `Fin n`. -/
theorem isGreatest_spex (r n k : ℕ) :
    IsGreatest {t : ℝ | ∃ H : UniformHypergraph r (Fin n),
      IsBergeLongCycleFree k H ∧ t = adjSpectralRadius H} (spex r n k) := by
  classical
  let S : Finset (UniformHypergraph r (Fin n)) :=
    univ.filter (fun H ↦ IsBergeLongCycleFree k H)
  have hSne : S.Nonempty := ⟨UniformHypergraph.empty r (Fin n),
    mem_filter.mpr ⟨mem_univ _, isBergeLongCycleFree_empty r k (Fin n)⟩⟩
  let T : Finset ℝ := S.image adjSpectralRadius
  have hTne : T.Nonempty := hSne.image adjSpectralRadius
  have himg : (T : Set ℝ) =
      {t : ℝ | ∃ H : UniformHypergraph r (Fin n),
        IsBergeLongCycleFree k H ∧ t = adjSpectralRadius H} := by
    ext t
    simp only [T, coe_image, Set.mem_image, mem_coe, mem_filter, mem_univ, true_and, S]
    exact ⟨fun ⟨H, hH, ht⟩ ↦ ⟨H, hH, ht.symm⟩, fun ⟨H, hH, ht⟩ ↦ ⟨H, hH, ht.symm⟩⟩
  have hgr : IsGreatest (T : Set ℝ) (T.max' hTne) := isGreatest_max' T hTne
  have hsup : sSup (T : Set ℝ) = T.max' hTne := hgr.csSup_eq
  rw [spex_def, ← himg, hsup]
  exact hgr

/-- Every `n`-vertex Berge-$C_{\ge k}$-free `r`-uniform hypergraph `H` satisfies
`adjSpectralRadius H ≤ spex r n k` (`2 ≤ r`). -/
theorem adjSpectralRadius_le_spex {r n k : ℕ} (hr : 2 ≤ r) {V : Type*} [Fintype V]
    (hcard : Fintype.card V = n) {H : UniformHypergraph r V} (hfree : IsBergeLongCycleFree k H) :
    adjSpectralRadius H ≤ spex r n k := by
  let e : V ≃ Fin n := Fintype.equivFinOfCardEq hcard
  let H' : UniformHypergraph r (Fin n) := H.mapEquiv e
  have φ : H.Iso H' := UniformHypergraph.isoMapEquiv e H
  have hfree' : IsBergeLongCycleFree k H' := (isBergeLongCycleFree_iso_iff φ).mp hfree
  have heq : adjSpectralRadius H = adjSpectralRadius H' := adjSpectralRadius_iso_eq hr φ
  rw [heq]
  exact (isGreatest_spex r n k).2 ⟨H', hfree', rfl⟩

/-- The asymptotic constant $L_{r,s} = \binom{s}{r-1} \left(\frac{r-1}{s}\right)^{(r-1)/r}$. -/
noncomputable def asympConst (r s : ℕ) : ℝ :=
  (s.choose (r - 1) : ℝ) * (((r - 1 : ℕ) : ℝ) / (s : ℝ)) ^ (((r - 1 : ℕ) : ℝ) / (r : ℝ))

lemma asympConst_def (r s : ℕ) :
    asympConst r s =
      (s.choose (r - 1) : ℝ) * (((r - 1 : ℕ) : ℝ) / (s : ℝ)) ^ (((r - 1 : ℕ) : ℝ) / (r : ℝ)) := by
  rfl

@[simp]
lemma asympConst_apply (r s : ℕ) :
    asympConst r s =
      (s.choose (r - 1) : ℝ) * (((r - 1 : ℕ) : ℝ) / (s : ℝ)) ^ (((r - 1 : ℕ) : ℝ) / (r : ℝ)) := by
  rfl

lemma asympConst_pos {r s : ℕ} (hr : 2 ≤ r) (hs : r - 1 ≤ s) : 0 < asympConst r s := by
  rw [asympConst_apply]
  have hch : 0 < s.choose (r - 1) := Nat.choose_pos hs
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
  have hq_pos : (0 : ℝ) < ((r - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < r - 1)
  positivity

end SpectralQuantities

/-! ### Restricted links, vertex monomials, elementary symmetric sums, supports, and cones -/

section LinksAndCones

variable {r q : ℕ} {V : Type*}

/-- The restricted link $L_U(v) = \{F \in \binom{U \setminus \{v\}}{r - 1} : F \cup \{v\} \in
E(\mathcal{H})\}$ of a vertex `v` inside a subset `U`, packaged as an `(r - 1)`-uniform hypergraph
on `V`. -/
def restrictedLink [DecidableEq V] (H : UniformHypergraph r V) (U : Finset V) (v : V) :
    UniformHypergraph (r - 1) V where
  edges := ((U.erase v).powersetCard (r - 1)).filter fun F ↦ insert v F ∈ H.edges
  edge_card _ he := (mem_powersetCard.mp (mem_filter.mp he).1).2

lemma restrictedLink_def [DecidableEq V] (H : UniformHypergraph r V) (U : Finset V) (v : V) :
    (restrictedLink H U v).edges =
      ((U.erase v).powersetCard (r - 1)).filter fun F ↦ insert v F ∈ H.edges := by rfl

@[simp, grind =]
lemma mem_restrictedLink_edges_iff [DecidableEq V] {H : UniformHypergraph r V} {U : Finset V}
    {v : V} {F : Finset V} :
    F ∈ (restrictedLink H U v).edges ↔
      F ⊆ U.erase v ∧ #F = r - 1 ∧ insert v F ∈ H.edges := by
  rw [restrictedLink_def, mem_filter, mem_powersetCard, and_assoc]

/-- When `v ∉ U`, `F ∈ (restrictedLink H U v).edges` iff `F ∈ U.powersetCard (r - 1)` and
`insert v F ∈ H.edges`. -/
lemma mem_restrictedLink_edges_iff_of_notMem [DecidableEq V] {H : UniformHypergraph r V}
    {U : Finset V} {v : V} (hv : v ∉ U) {F : Finset V} :
    F ∈ (restrictedLink H U v).edges ↔
      F ∈ U.powersetCard (r - 1) ∧ insert v F ∈ H.edges := by
  rw [mem_restrictedLink_edges_iff, erase_eq_of_notMem hv, mem_powersetCard, and_assoc]

/-- Monomial $x_A = \prod_{v \in A} x_v$ attached to a finite vertex subset `A`. -/
def vertProd (x : V → ℝ) (A : Finset V) : ℝ :=
  ∏ v ∈ A, x v

lemma vertProd_def (x : V → ℝ) : vertProd x = fun A ↦ ∏ v ∈ A, x v := by rfl

@[simp, grind =]
lemma vertProd_apply (x : V → ℝ) (A : Finset V) : vertProd x A = ∏ v ∈ A, x v := by rfl

/-- Elementary symmetric sum $e_j(x \mid S) = \sum_{F \in \binom{S}{j}} \prod_{v \in F} x_v$ of
degree `j` evaluated on `x` restricted to a finset `S`. -/
def elemSymm (j : ℕ) (S : Finset V) (x : V → ℝ) : ℝ :=
  ∑ F ∈ S.powersetCard j, ∏ v ∈ F, x v

lemma elemSymm_def (j : ℕ) (S : Finset V) :
    elemSymm j S = fun x ↦ ∑ F ∈ S.powersetCard j, ∏ v ∈ F, x v := by rfl

@[simp, grind =]
lemma elemSymm_apply (j : ℕ) (S : Finset V) (x : V → ℝ) :
    elemSymm j S x = ∑ F ∈ S.powersetCard j, ∏ v ∈ F, x v := by rfl

/-- Elementary symmetric polynomial $e_j(z_1, \dots, z_m)$ on `m` real variables `z : Fin m → ℝ`. -/
def elemSymmFin {m : ℕ} (j : ℕ) (z : Fin m → ℝ) : ℝ :=
  elemSymm j univ z

lemma elemSymmFin_def {m : ℕ} (j : ℕ) :
    (elemSymmFin j : (Fin m → ℝ) → ℝ) = elemSymm j univ := by rfl

@[simp, grind =]
lemma elemSymmFin_apply {m : ℕ} (j : ℕ) (z : Fin m → ℝ) :
    elemSymmFin j z = ∑ F ∈ (univ : Finset (Fin m)).powersetCard j, ∏ i ∈ F, z i := by
  rw [elemSymmFin_def, elemSymm_apply]

/-- Support $\mathrm{supp}(\mathcal{L}) = \bigcup_{e \in E(\mathcal{L})} e$ of a `q`-uniform
hypergraph `L`. -/
def edgeSupport [DecidableEq V] (L : UniformHypergraph q V) : Finset V :=
  L.edges.biUnion id

lemma edgeSupport_def [DecidableEq V] (L : UniformHypergraph q V) :
    edgeSupport L = L.edges.biUnion id := by rfl

@[simp, grind =]
lemma mem_edgeSupport_iff [DecidableEq V] {L : UniformHypergraph q V} {v : V} :
    v ∈ edgeSupport L ↔ ∃ e ∈ L.edges, v ∈ e := by
  simp [edgeSupport_def]

/-- Cone $y * \mathcal{L} = \{\{y\} \cup e : e \in E(\mathcal{L})\}$ of a vertex `y ∉
\mathrm{supp}(\mathcal{L})` over a `q`-uniform hypergraph `L`, packaged as a `(q + 1)`-uniform
hypergraph on `V`. -/
def vertexCone [DecidableEq V] (L : UniformHypergraph q V) (y : V) (hy : y ∉ edgeSupport L) :
    UniformHypergraph (q + 1) V where
  edges := L.edges.image (insert y)
  edge_card f hf := by
    rcases mem_image.mp hf with ⟨e, he, rfl⟩
    have hye : y ∉ e := fun h ↦ hy (mem_edgeSupport_iff.mpr ⟨e, he, h⟩)
    rw [card_insert_of_notMem hye, L.edge_card e he]

lemma vertexCone_def [DecidableEq V] (L : UniformHypergraph q V) (y : V) (hy : y ∉ edgeSupport L) :
    (vertexCone L y hy).edges = L.edges.image (insert y) := by rfl

@[simp, grind =]
lemma mem_vertexCone_edges_iff [DecidableEq V] {L : UniformHypergraph q V} {y : V}
    {hy : y ∉ edgeSupport L} {f : Finset V} :
    f ∈ (vertexCone L y hy).edges ↔ ∃ e ∈ L.edges, insert y e = f := by
  rw [vertexCone_def, mem_image]

end LinksAndCones

/-! ### Extremal candidate hypergraphs $\mathcal{S}_{n,s}^{(r)}$ and $\mathcal{S}_{n,s}^{(r),+}$ -/

section Candidates

/-- Canonical `s`-element core subset $\{0, \dots, s - 1\}$ in `Fin n` (for `s ≤ n`). -/
def coreFin (n s : ℕ) : Finset (Fin n) :=
  univ.filter fun i : Fin n ↦ i.val < s

lemma coreFin_def (n s : ℕ) : coreFin n s = univ.filter fun i : Fin n ↦ i.val < s := by rfl

@[simp, grind =]
lemma mem_coreFin_iff {n s : ℕ} {i : Fin n} : i ∈ coreFin n s ↔ i.val < s := by
  simp [coreFin_def]

@[simp]
lemma card_coreFin {n s : ℕ} (hsn : s ≤ n) : #(coreFin n s) = s := by
  have hbij : #(coreFin n s) = Fintype.card (Fin s) := by
    refine (card_bij (fun (j : Fin s) _ ↦ (⟨j.val, j.isLt.trans_le hsn⟩ : Fin n)) ?_ ?_ ?_).symm
    · intro j _; exact mem_coreFin_iff.mpr j.isLt
    · intro j₁ _ j₂ _ h; exact Fin.ext (Fin.mk.inj h)
    · intro i hi; exact ⟨⟨i.val, mem_coreFin_iff.mp hi⟩, mem_univ _, rfl⟩
  exact hbij.trans (Fintype.card_fin s)

/-- The odd-case extremal candidate hypergraph on a finite vertex set `V` with core `S`: all
`r`-subsets of `V` containing at most one vertex outside `S`. -/
def oddCandidateOn (r : ℕ) {V : Type*} [Fintype V] [DecidableEq V] (S : Finset V) :
    UniformHypergraph r V where
  edges := (univ.powersetCard r).filter fun e ↦ #(e \ S) ≤ 1
  edge_card _ he := (mem_powersetCard.mp (mem_filter.mp he).1).2

lemma oddCandidateOn_def (r : ℕ) {V : Type*} [Fintype V] [DecidableEq V] (S : Finset V) :
    (oddCandidateOn r S).edges = (univ.powersetCard r).filter fun e ↦ #(e \ S) ≤ 1 := by rfl

@[simp, grind =]
lemma mem_oddCandidateOn_edges_iff {r : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {S e : Finset V} :
    e ∈ (oddCandidateOn r S).edges ↔ #e = r ∧ #(e \ S) ≤ 1 := by
  simp [oddCandidateOn_def, mem_powersetCard]

/-- Decomposition of `(oddCandidateOn r S).edges` into $\binom{S}{r} \cup \{\{y\} \cup F :
y \in V \setminus S,\ F \in \binom{S}{r - 1}\}$ (`1 ≤ r`). -/
theorem oddCandidateOn_edges_eq_union {r : ℕ} (hr : 1 ≤ r) {V : Type*} [Fintype V] [DecidableEq V]
    (S : Finset V) :
    (oddCandidateOn r S).edges =
      S.powersetCard r ∪
        ((univ \ S).biUnion fun y ↦ (S.powersetCard (r - 1)).image (insert y)) := by
  ext e
  simp only [mem_oddCandidateOn_edges_iff, mem_union, mem_powersetCard, mem_biUnion, mem_sdiff,
    mem_univ, true_and, mem_image]
  constructor
  · rintro ⟨hcard, hsdiff⟩
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hsdiff with h0 | h1
    · rw [card_eq_zero, sdiff_eq_empty_iff_subset] at h0
      exact Or.inl ⟨h0, hcard⟩
    · obtain ⟨y, hy⟩ := card_eq_one.mp h1
      have hye : y ∈ e := (mem_sdiff.mp (hy ▸ mem_singleton_self y)).1
      have hyS : y ∉ S := (mem_sdiff.mp (hy ▸ mem_singleton_self y)).2
      refine Or.inr ⟨y, hyS, e.erase y, ⟨fun z hz ↦ ?_, ?_⟩, insert_erase hye⟩
      · rw [mem_erase] at hz
        by_contra hzS
        have hz_mem : z ∈ e \ S := mem_sdiff.mpr ⟨hz.2, hzS⟩
        rw [hy, mem_singleton] at hz_mem
        exact hz.1 hz_mem
      · rw [card_erase_of_mem hye, hcard]
  · rintro (⟨hsub, hcard⟩ | ⟨y, hyS, F, ⟨hFS, hFcard⟩, rfl⟩)
    · refine ⟨hcard, ?_⟩
      rw [sdiff_eq_empty_iff_subset.mpr hsub, card_empty]
      exact Nat.zero_le 1
    · have hyF : y ∉ F := fun h ↦ hyS (hFS h)
      have hsdiff : insert y F \ S = {y} := by
        ext z
        simp only [mem_sdiff, mem_insert, mem_singleton]
        exact ⟨fun ⟨hz, hzS⟩ ↦ hz.resolve_right fun hFz ↦ hzS (hFS hFz),
          fun hzy ↦ ⟨Or.inl hzy, hzy ▸ hyS⟩⟩
      rw [card_insert_of_notMem hyF, hFcard, Nat.sub_add_cancel hr, hsdiff, card_singleton]
      exact ⟨rfl, le_rfl⟩

/-- Canonical odd-case candidate $\mathcal{S}_{n,s}^{(r)}$ on `Fin n`. -/
def oddCandidate (r n s : ℕ) : UniformHypergraph r (Fin n) :=
  oddCandidateOn r (coreFin n s)

lemma oddCandidate_def (r n s : ℕ) :
    oddCandidate r n s = oddCandidateOn r (coreFin n s) := by rfl

@[simp, grind =]
lemma mem_oddCandidate_edges_iff {r n s : ℕ} {e : Finset (Fin n)} :
    e ∈ (oddCandidate r n s).edges ↔ #e = r ∧ #(e \ coreFin n s) ≤ 1 := by
  rw [oddCandidate_def, mem_oddCandidateOn_edges_iff]

/-- The even-case extremal candidate hypergraph on `V` with core `S` and distinguished outside
pair `u ≠ v` (`u ∉ S`, `v ∉ S`, `2 ≤ r`). -/
def evenCandidateOn (r : ℕ) {V : Type*} [Fintype V] [DecidableEq V] (hr : 2 ≤ r) (S : Finset V)
    {u v : V} (hu : u ∉ S) (hv : v ∉ S) (huv : u ≠ v) : UniformHypergraph r V where
  edges := (oddCandidateOn r S).edges ∪
    (S.powersetCard (r - 2)).image (fun R ↦ insert u (insert v R))
  edge_card e he := by
    rcases mem_union.mp he with hodd | heven
    · exact (oddCandidateOn r S).edge_card e hodd
    · rcases mem_image.mp heven with ⟨R, hR, rfl⟩
      rcases mem_powersetCard.mp hR with ⟨hRS, hRcard⟩
      have hvR : v ∉ R := fun h ↦ hv (hRS h)
      have huR : u ∉ insert v R := by
        rw [mem_insert, not_or]; exact ⟨huv, fun h ↦ hu (hRS h)⟩
      rw [card_insert_of_notMem huR, card_insert_of_notMem hvR, hRcard]
      omega

lemma evenCandidateOn_def (r : ℕ) {V : Type*} [Fintype V] [DecidableEq V] (hr : 2 ≤ r)
    (S : Finset V) {u v : V} (hu : u ∉ S) (hv : v ∉ S) (huv : u ≠ v) :
    (evenCandidateOn r hr S hu hv huv).edges =
      (oddCandidateOn r S).edges ∪
        (S.powersetCard (r - 2)).image (fun R ↦ insert u (insert v R)) := by rfl

@[simp, grind =]
lemma mem_evenCandidateOn_edges_iff {r : ℕ} {V : Type*} [Fintype V] [DecidableEq V] {hr : 2 ≤ r}
    {S : Finset V} {u v : V} {hu : u ∉ S} {hv : v ∉ S} {huv : u ≠ v} {e : Finset V} :
    e ∈ (evenCandidateOn r hr S hu hv huv).edges ↔
      (#e = r ∧ #(e \ S) ≤ 1) ∨
        ∃ R ∈ S.powersetCard (r - 2), insert u (insert v R) = e := by
  simp [evenCandidateOn_def]

/-- Characterization of `(evenCandidateOn r hr S hu hv huv).edges` by outside intersection
`e \ S`: an `r`-subset `e` belongs to `evenCandidateOn` iff `#(e \ S) ≤ 1` or `e \ S = {u, v}`. -/
theorem mem_evenCandidateOn_edges_iff_sdiff {r : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {hr : 2 ≤ r} {S : Finset V} {u v : V} {hu : u ∉ S} {hv : v ∉ S} {huv : u ≠ v}
    {e : Finset V} :
    e ∈ (evenCandidateOn r hr S hu hv huv).edges ↔
      #e = r ∧ (#(e \ S) ≤ 1 ∨ e \ S = {u, v}) := by
  rw [mem_evenCandidateOn_edges_iff]
  constructor
  · rintro (⟨hc, hle⟩ | ⟨R, hR, rfl⟩)
    · exact ⟨hc, Or.inl hle⟩
    · rcases mem_powersetCard.mp hR with ⟨hRS, hRcard⟩
      have hvR : v ∉ R := fun h ↦ hv (hRS h)
      have huR : u ∉ insert v R := by
        rw [mem_insert, not_or]; exact ⟨huv, fun h ↦ hu (hRS h)⟩
      have hcard : #(insert u (insert v R)) = r := by
        rw [card_insert_of_notMem huR, card_insert_of_notMem hvR, hRcard]; omega
      refine ⟨hcard, Or.inr ?_⟩
      ext z
      simp only [mem_sdiff, mem_insert, mem_singleton]
      exact ⟨fun ⟨hz, hzS⟩ ↦ hz.imp id fun h2 ↦ h2.resolve_right fun hRz ↦ hzS (hRS hRz),
        fun hz ↦ by
          rcases hz with rfl | rfl
          · exact ⟨Or.inl rfl, hu⟩
          · exact ⟨Or.inr (Or.inl rfl), hv⟩⟩
  · rintro ⟨hc, hle | hsdiff⟩
    · exact Or.inl ⟨hc, hle⟩
    · refine Or.inr ⟨e ∩ S, mem_powersetCard.mpr ⟨inter_subset_right, ?_⟩, ?_⟩
      · have htot := card_sdiff_add_card_inter e S
        rw [hsdiff, card_pair huv, hc] at htot
        omega
      · have hu_e : u ∈ e := (mem_sdiff.mp (hsdiff ▸ mem_insert_self u {v})).1
        have hv_e : v ∈ e :=
          (mem_sdiff.mp (hsdiff ▸ mem_insert_of_mem (mem_singleton_self v))).1
        ext z
        simp only [mem_insert, mem_inter]
        constructor
        · rintro (rfl | rfl | ⟨hz, _⟩) <;> assumption
        · intro hz
          by_cases hzS : z ∈ S
          · exact Or.inr (Or.inr ⟨hz, hzS⟩)
          · have hz_uv : z ∈ ({u, v} : Finset V) := hsdiff ▸ mem_sdiff.mpr ⟨hz, hzS⟩
            rcases mem_insert.mp hz_uv with rfl | hzv
            · exact Or.inl rfl
            · exact Or.inr (Or.inl (mem_singleton.mp hzv))

/-- Canonical even-case candidate $\mathcal{S}_{n,s}^{(r),+}$ on `Fin n` (using core `coreFin n s`
and distinguished pair `⟨s, _⟩`, `⟨s + 1, _⟩` when `2 ≤ r` and `s + 2 ≤ n`). -/
def evenCandidate (r n s : ℕ) : UniformHypergraph r (Fin n) :=
  if h : 2 ≤ r ∧ s + 2 ≤ n then
    evenCandidateOn r h.1 (coreFin n s)
      (u := ⟨s, by omega⟩) (v := ⟨s + 1, by omega⟩)
      (by simp) (by simp) (fun hEq ↦ by have := Fin.mk.inj hEq; omega)
  else
    oddCandidate r n s

lemma evenCandidate_def (r n s : ℕ) :
    evenCandidate r n s =
      if h : 2 ≤ r ∧ s + 2 ≤ n then
        evenCandidateOn r h.1 (coreFin n s)
          (u := ⟨s, by omega⟩) (v := ⟨s + 1, by omega⟩)
          (by simp) (by simp) (fun hEq ↦ by have := Fin.mk.inj hEq; omega)
      else
        oddCandidate r n s := by rfl

lemma evenCandidate_eq_evenCandidateOn {r n s : ℕ} (hr : 2 ≤ r) (hsn : s + 2 ≤ n) :
    evenCandidate r n s =
      evenCandidateOn r hr (coreFin n s)
        (u := ⟨s, by omega⟩) (v := ⟨s + 1, by omega⟩)
        (by simp) (by simp) (fun hEq ↦ by have := Fin.mk.inj hEq; omega) := by
  rw [evenCandidate_def]
  split_ifs with h
  · rfl
  · exact (h ⟨hr, hsn⟩).elim

@[simp]
lemma oddCandidate_edges_subset_evenCandidate (r n s : ℕ) :
    (oddCandidate r n s).edges ⊆ (evenCandidate r n s).edges := by
  rw [evenCandidate_def]
  split_ifs with h
  · rw [oddCandidate_def, evenCandidateOn_def]
    exact subset_union_left
  · exact Subset.rfl

/-- Any bijection between two finite vertex sets carrying one core finset to another induces an
isomorphism between the corresponding `oddCandidateOn` hypergraphs. -/
def oddCandidateOnIsoOfEquiv {r : ℕ} {U V : Type*} [Fintype U] [DecidableEq U] [Fintype V]
    [DecidableEq V] {S₁ : Finset U} {S₂ : Finset V} (e : U ≃ V)
    (hS : S₁.map e.toEmbedding = S₂) :
    (oddCandidateOn r S₁).Iso (oddCandidateOn r S₂) where
  toEquiv := e
  mem_edges_iff {f} _ := by
    rw [mem_oddCandidateOn_edges_iff, mem_oddCandidateOn_edges_iff]
    have hsdiff_eq : f.map e.toEmbedding \ S₂ = (f \ S₁).map e.toEmbedding := by
      ext v
      simp only [mem_sdiff, mem_map, Equiv.coe_toEmbedding]
      constructor
      · rintro ⟨⟨u, huf, rfl⟩, hvS₂⟩
        refine ⟨u, ⟨huf, fun huS₁ ↦ hvS₂ ?_⟩, rfl⟩
        rw [← hS, mem_map]; exact ⟨u, huS₁, rfl⟩
      · rintro ⟨u, ⟨huf, huS₁⟩, rfl⟩
        refine ⟨⟨u, huf, rfl⟩, fun hvS₂ ↦ huS₁ ?_⟩
        rw [← hS, mem_map] at hvS₂
        rcases hvS₂ with ⟨u', hu', hEq⟩
        exact e.injective hEq ▸ hu'
    rw [hsdiff_eq, card_map, card_map]

/-- Isomorphism between `oddCandidateOn r S` (`#S = s`, `Fintype.card V = n`) and the canonical
model `oddCandidate r n s`. -/
noncomputable def oddCandidateOnIso {r n s : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (hcard : Fintype.card V = n) (S : Finset V) (hS : #S = s) :
    (oddCandidateOn r S).Iso (oddCandidate r n s) := by
  have hsn : s ≤ n := by rw [← hS, ← hcard, ← card_univ]; exact card_le_univ S
  have hcard_S : Fintype.card S = Fintype.card (coreFin n s) := by
    rw [Fintype.card_coe, Fintype.card_coe, hS, card_coreFin hsn]
  have hcard_Y : Fintype.card {x : V // x ∉ S} = Fintype.card {i : Fin n // i ∉ coreFin n s} := by
    have h1 := Fintype.card_subtype_compl (fun x : V ↦ x ∈ S)
    have h2 := Fintype.card_subtype_compl (fun i : Fin n ↦ i ∈ coreFin n s)
    have hc1 : Fintype.card {x : V // x ∈ S} = s := (Fintype.card_coe S).trans hS
    have hc2 : Fintype.card {i : Fin n // i ∈ coreFin n s} = s :=
      (Fintype.card_coe (coreFin n s)).trans (card_coreFin hsn)
    rw [h1, h2, hcard, Fintype.card_fin, hc1, hc2]
  let eS : S ≃ coreFin n s := Fintype.equivOfCardEq hcard_S
  let eY : {x : V // x ∉ S} ≃ {i : Fin n // i ∉ coreFin n s} := Fintype.equivOfCardEq hcard_Y
  let e : V ≃ Fin n :=
    (Equiv.sumCompl (· ∈ S)).symm.trans ((Equiv.sumCongr eS eY).trans
      (Equiv.sumCompl (· ∈ coreFin n s)))
  have hmap : S.map e.toEmbedding = coreFin n s := by
    ext i
    simp only [mem_map, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨v, hvS, rfl⟩
      have hev : e v = (eS ⟨v, hvS⟩).1 := by
        simp [e, Equiv.sumCompl_symm_apply_of_pos hvS]
      rw [hev]
      exact (eS ⟨v, hvS⟩).2
    · intro hi
      obtain ⟨⟨v, hvS⟩, hv_eq⟩ := eS.surjective ⟨i, hi⟩
      refine ⟨v, hvS, ?_⟩
      simp [e, Equiv.sumCompl_symm_apply_of_pos hvS, hv_eq]
  rw [oddCandidate_def]
  exact oddCandidateOnIsoOfEquiv e hmap

/-- Any bijection `e : U ≃ V` mapping `S₁` to `S₂` and `{u₁, v₁}` to `{u₂, v₂}` induces an
isomorphism between the corresponding `evenCandidateOn` hypergraphs. -/
def evenCandidateOnIsoOfEquiv {r : ℕ} {U V : Type*} [Fintype U] [DecidableEq U] [Fintype V]
    [DecidableEq V] {hr : 2 ≤ r} {S₁ : Finset U} {S₂ : Finset V} {u₁ v₁ : U} {u₂ v₂ : V}
    {hu₁ : u₁ ∉ S₁} {hv₁ : v₁ ∉ S₁} {huv₁ : u₁ ≠ v₁}
    {hu₂ : u₂ ∉ S₂} {hv₂ : v₂ ∉ S₂} {huv₂ : u₂ ≠ v₂}
    (e : U ≃ V) (hS : S₁.map e.toEmbedding = S₂)
    (hpair : ({e u₁, e v₁} : Finset V) = {u₂, v₂}) :
    (evenCandidateOn r hr S₁ hu₁ hv₁ huv₁).Iso (evenCandidateOn r hr S₂ hu₂ hv₂ huv₂) where
  toEquiv := e
  mem_edges_iff {f} _ := by
    rw [mem_evenCandidateOn_edges_iff_sdiff, mem_evenCandidateOn_edges_iff_sdiff]
    have hsdiff_eq : f.map e.toEmbedding \ S₂ = (f \ S₁).map e.toEmbedding := by
      ext x
      simp only [mem_sdiff, mem_map, Equiv.coe_toEmbedding]
      constructor
      · rintro ⟨⟨w, hwf, rfl⟩, hxS₂⟩
        refine ⟨w, ⟨hwf, fun hwS₁ ↦ hxS₂ ?_⟩, rfl⟩
        rw [← hS, mem_map]; exact ⟨w, hwS₁, rfl⟩
      · rintro ⟨w, ⟨hwf, hwS₁⟩, rfl⟩
        refine ⟨⟨w, hwf, rfl⟩, fun hxS₂ ↦ hwS₁ ?_⟩
        rw [← hS, mem_map] at hxS₂
        rcases hxS₂ with ⟨w', hw', hEq⟩
        exact e.injective hEq ▸ hw'
    have hpair_iff : f.map e.toEmbedding \ S₂ = {u₂, v₂} ↔ f \ S₁ = {u₁, v₁} := by
      rw [hsdiff_eq, ← hpair]
      have hmap_pair : ({u₁, v₁} : Finset U).map e.toEmbedding = {e u₁, e v₁} := by
        ext z; simp
      rw [← hmap_pair]
      exact ⟨fun h ↦ map_injective e.toEmbedding h, fun h ↦ congrArg (·.map e.toEmbedding) h⟩
    rw [hpair_iff, hsdiff_eq, card_map, card_map]

/-- Isomorphism between any `evenCandidateOn r hr S hu hv huv` (`#S = s`, `Fintype.card V = n`) and
the canonical model `evenCandidate r n s`. -/
noncomputable def evenCandidateOnIso {r n s : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (hcard : Fintype.card V = n) {hr : 2 ≤ r} (S : Finset V) (hS : #S = s) {u v : V}
    (hu : u ∉ S) (hv : v ∉ S) (huv : u ≠ v) :
    (evenCandidateOn r hr S hu hv huv).Iso (evenCandidate r n s) := by
  have hdisj : Disjoint S {u, v} := by simp [hu, hv]
  have hsn : s + 2 ≤ n := by
    calc s + 2 = #S + #{u, v} := by rw [hS, card_pair huv]
      _ = #(S ∪ {u, v}) := (card_union_of_disjoint hdisj).symm
      _ ≤ #univ := card_le_univ _
      _ = n := by rw [card_univ, hcard]
  let u₀ : Fin n := ⟨s, by omega⟩
  let v₀ : Fin n := ⟨s + 1, by omega⟩
  have hu₀ : u₀ ∉ coreFin n s := by simp [u₀]
  have hv₀ : v₀ ∉ coreFin n s := by simp [v₀]
  have huv₀ : u₀ ≠ v₀ := fun h ↦ by have := Fin.mk.inj h; omega
  let R₁ : Finset V := univ \ (S ∪ {u, v})
  let R₂ : Finset (Fin n) := univ \ (coreFin n s ∪ {u₀, v₀})
  have hcard_S : Fintype.card S = Fintype.card (coreFin n s) := by
    rw [Fintype.card_coe, Fintype.card_coe, hS, card_coreFin (by omega)]
  have hcard_R : Fintype.card R₁ = Fintype.card R₂ := by
    have hdisj₂ : Disjoint (coreFin n s) {u₀, v₀} := by simp [hu₀, hv₀]
    have hc1 : #(S ∪ {u, v}) = s + 2 := by
      rw [card_union_of_disjoint hdisj, hS, card_pair huv]
    have hc2 : #(coreFin n s ∪ {u₀, v₀}) = s + 2 := by
      rw [card_union_of_disjoint hdisj₂, card_coreFin (by omega), card_pair huv₀]
    rw [Fintype.card_coe, Fintype.card_coe, card_sdiff, card_sdiff,
      inter_univ, inter_univ, card_univ, card_univ, hcard, Fintype.card_fin, hc1, hc2]
  let eS : S ≃ coreFin n s := Fintype.equivOfCardEq hcard_S
  let eR : R₁ ≃ R₂ := Fintype.equivOfCardEq hcard_R
  have hmemR₁ : ∀ {x : V}, x ∉ S → x ≠ u → x ≠ v → x ∈ R₁ := fun hxS hxu hxv ↦ by
    simp [R₁, hxS, hxu, hxv]
  have hmemR₂ : ∀ {i : Fin n}, i ∉ coreFin n s → i ≠ u₀ → i ≠ v₀ → i ∈ R₂ :=
    fun hiS hiu₀ hiv₀ ↦ by simp [R₂, hiS, hiu₀, hiv₀]
  let toFun : V → Fin n := fun x ↦
    if hxS : x ∈ S then (eS ⟨x, hxS⟩).1
    else if hxu : x = u then u₀
    else if hxv : x = v then v₀
    else (eR ⟨x, hmemR₁ hxS hxu hxv⟩).1
  let invFun : Fin n → V := fun i ↦
    if hiS : i ∈ coreFin n s then (eS.symm ⟨i, hiS⟩).1
    else if hiu₀ : i = u₀ then u
    else if hiv₀ : i = v₀ then v
    else (eR.symm ⟨i, hmemR₂ hiS hiu₀ hiv₀⟩).1
  have htoS : ∀ {x : V} (hxS : x ∈ S), toFun x = (eS ⟨x, hxS⟩).1 := fun hxS ↦ by
    simp [toFun, hxS]
  have htou : toFun u = u₀ := by simp [toFun, hu]
  have htov : toFun v = v₀ := by simp [toFun, hv, huv.symm]
  have htoR : ∀ {x : V} (hxS : x ∉ S) (hxu : x ≠ u) (hxv : x ≠ v),
      toFun x = (eR ⟨x, hmemR₁ hxS hxu hxv⟩).1 := fun hxS hxu hxv ↦ by
    simp [toFun, hxS, hxu, hxv]
  have hinvS : ∀ {i : Fin n} (hiS : i ∈ coreFin n s), invFun i = (eS.symm ⟨i, hiS⟩).1 :=
    fun hiS ↦ by simp only [invFun, hiS, ↓reduceDIte]
  have hinvu₀ : invFun u₀ = u := by simp only [invFun, hu₀, ↓reduceDIte]
  have hinvv₀ : invFun v₀ = v := by simp only [invFun, hv₀, huv₀.symm, ↓reduceDIte]
  have hinvR : ∀ {i : Fin n} (hiS : i ∉ coreFin n s) (hiu₀ : i ≠ u₀) (hiv₀ : i ≠ v₀),
      invFun i = (eR.symm ⟨i, hmemR₂ hiS hiu₀ hiv₀⟩).1 := fun hiS hiu₀ hiv₀ ↦ by
    simp only [invFun, hiS, hiu₀, hiv₀, ↓reduceDIte]
  have hleft : Function.LeftInverse invFun toFun := fun x ↦ by
    by_cases hxS : x ∈ S
    · rw [htoS hxS, hinvS (eS ⟨x, hxS⟩).2]; simp
    · by_cases hxu : x = u
      · subst hxu; rw [htou, hinvu₀]
      · by_cases hxv : x = v
        · subst hxv; rw [htov, hinvv₀]
        · rw [htoR hxS hxu hxv]
          have hR₂ := (eR ⟨x, hmemR₁ hxS hxu hxv⟩).2
          rcases mem_sdiff.mp hR₂ with ⟨_, hnot⟩
          simp only [mem_union, mem_insert, mem_singleton, not_or] at hnot
          rw [hinvR hnot.1 hnot.2.1 hnot.2.2]; simp
  have hright : Function.RightInverse invFun toFun := fun i ↦ by
    by_cases hiS : i ∈ coreFin n s
    · rw [hinvS hiS, htoS (eS.symm ⟨i, hiS⟩).2]; simp
    · by_cases hiu₀ : i = u₀
      · subst hiu₀; rw [hinvu₀, htou]
      · by_cases hiv₀ : i = v₀
        · subst hiv₀; rw [hinvv₀, htov]
        · rw [hinvR hiS hiu₀ hiv₀]
          have hR₁ := (eR.symm ⟨i, hmemR₂ hiS hiu₀ hiv₀⟩).2
          rcases mem_sdiff.mp hR₁ with ⟨_, hnot⟩
          simp only [mem_union, mem_insert, mem_singleton, not_or] at hnot
          rw [htoR hnot.1 hnot.2.1 hnot.2.2]; simp
  let e : V ≃ Fin n := ⟨toFun, invFun, hleft, hright⟩
  have hmapS : S.map e.toEmbedding = coreFin n s := by
    ext i
    simp only [mem_map, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨x, hxS, rfl⟩
      change toFun x ∈ coreFin n s
      rw [htoS hxS]
      exact (eS ⟨x, hxS⟩).2
    · intro hi
      obtain ⟨⟨x, hxS⟩, hx_eq⟩ := eS.surjective ⟨i, hi⟩
      refine ⟨x, hxS, ?_⟩
      change toFun x = i
      rw [htoS hxS, hx_eq]
  have hpair : ({e u, e v} : Finset (Fin n)) = {u₀, v₀} := by
    change ({toFun u, toFun v} : Finset (Fin n)) = {u₀, v₀}
    rw [htou, htov]
  rw [evenCandidate_eq_evenCandidateOn hr hsn]
  exact evenCandidateOnIsoOfEquiv e hmapS hpair

end Candidates

/-! ### Good and bad outside vertex sets for exact structure analysis -/

section GoodAndBadVertices

/-- The set of *good* outside vertices $G = \{g \in V \setminus S : L_S(g) = \binom{S}{r - 1}\}$
relative to a core set `S`. -/
def goodVerts {r : ℕ} {V : Type*} [Fintype V] [DecidableEq V] (H : UniformHypergraph r V)
    (S : Finset V) : Finset V :=
  (univ \ S).filter fun g ↦ (restrictedLink H S g).edges = S.powersetCard (r - 1)

lemma goodVerts_def {r : ℕ} {V : Type*} [Fintype V] [DecidableEq V] (H : UniformHypergraph r V)
    (S : Finset V) :
    goodVerts H S =
      (univ \ S).filter fun g ↦ (restrictedLink H S g).edges = S.powersetCard (r - 1) := by rfl

@[simp, grind =]
lemma mem_goodVerts_iff {r : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph r V} {S : Finset V} {g : V} :
    g ∈ goodVerts H S ↔ g ∉ S ∧ (restrictedLink H S g).edges = S.powersetCard (r - 1) := by
  simp [goodVerts_def]

/-- The set of *bad* outside vertices $B = V \setminus (S \cup G)$ relative to a core set `S`. -/
def badVerts {r : ℕ} {V : Type*} [Fintype V] [DecidableEq V] (H : UniformHypergraph r V)
    (S : Finset V) : Finset V :=
  univ \ (S ∪ goodVerts H S)

lemma badVerts_def {r : ℕ} {V : Type*} [Fintype V] [DecidableEq V] (H : UniformHypergraph r V)
    (S : Finset V) :
    badVerts H S = univ \ (S ∪ goodVerts H S) := by rfl

@[simp, grind =]
lemma mem_badVerts_iff {r : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph r V} {S : Finset V} {b : V} :
    b ∈ badVerts H S ↔ b ∉ S ∧ (restrictedLink H S b).edges ≠ S.powersetCard (r - 1) := by
  simp only [badVerts_def, mem_sdiff, mem_univ, true_and, mem_union, mem_goodVerts_iff]
  tauto

/-- Every bad vertex `b ∈ badVerts H S` misses at least one `(r - 1)`-subset `F` of `S`. -/
lemma exists_missing_core_edge_of_mem_badVerts {r : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph r V} {S : Finset V} {b : V} (hb : b ∈ badVerts H S) :
    ∃ F ∈ S.powersetCard (r - 1), insert b F ∉ H.edges := by
  rcases mem_badVerts_iff.mp hb with ⟨hbS, hne⟩
  have hsub : (restrictedLink H S b).edges ⊆ S.powersetCard (r - 1) := fun F hF ↦
    (mem_restrictedLink_edges_iff_of_notMem hbS |>.mp hF).1
  obtain ⟨F, hFS, hFnot⟩ := exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩)
  refine ⟨F, hFS, fun hmem ↦ hFnot ?_⟩
  exact (mem_restrictedLink_edges_iff_of_notMem hbS).mpr ⟨hFS, hmem⟩

end GoodAndBadVertices

end Papers.arxiv_2609_25030
