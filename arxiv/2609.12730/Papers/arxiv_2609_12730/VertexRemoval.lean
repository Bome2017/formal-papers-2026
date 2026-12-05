module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paramhans Kushwaha, "On the Hilbert Series
   and Multiplicity of Generalized Binomial Edge Ideals", arXiv:2609.12730,
   https://arxiv.org/abs/2609.12730. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_12730.Defs
public import Papers.arxiv_2609_12730.Decomposition
public import Papers.arxiv_2609_12730.CutSets
public import Papers.arxiv_2609_12730.HilbertSeries
public import Papers.arxiv_2609_12730.PrimaryMultiplicity
public import Papers.arxiv_2609_12730.DeterminantalHilbert

import Mathlib.Algebra.Order.Floor.Semiring

/-!
# Free-Clique Vertex Removal, Doubly Whiskered Graphs, and Multiplicity Reductions

Under standard Lean axioms, this module formalizes Section 4 (`arx-corrected.tex` lines 446–560)
on preserving Hilbert coefficients and multiplicity under internal-vertex removal:

* **Theorem 4.2** (`arx-corrected.tex` lines 446–477): when $v \in \mathrm{iv}(G)$, $m \ge 2$, and
  $\mathrm{fcdeg}_G(v) \ge \lceil (t + 2)/(m - 1) \rceil + 1$, the height gap
  $\mathrm{ht}(\langle x_{iv} \rangle + J_{m, G \setminus v}) + t < \mathrm{ht}(J_{m, G_v})$
  implies $e_j(S/J_{m, G}) = e_j(S/J_{m, G \setminus v})$ for all $j \le t$ and
  $\dim(S/J_{m, G}) = \dim(S/J_{m, G \setminus v})$.
* **Corollary 4.3** (`arx-corrected.tex` lines 480–493): iterative vertex removal on doubly
  whiskered graphs $W^2(G)$ for $m \ge 3$ reduces $e_j(S/J_{m, W^2(G)})$ ($j \le m - 3$) to the
  edgeless whisker graph $\perp$ on $V \times \mathrm{Fin}\ 2$, yielding
  $e_0(S/J_{m, W^2(G)}) = 1$ and (for $m \ge 4$) $e_j(S/J_{m, W^2(G)}) = 0$ for
  $1 \le j \le m - 3$.
* **Example 4.4 / Figure 3** (`arx-corrected.tex` lines 495–560): two-step vertex-removal
  evaluation on `figVertexDeleteGraph` giving $e_0(S/J_{m, G}) = m^3$ for $m \ge 3$.

## Main declarations

* `Papers.«arxiv-2609.12730».height_varIdeal_singleton_sup_liftDeleteVertexIdeal`
* `Papers.«arxiv-2609.12730».krullDimQuotient_cliqueCompletion_add_lt_deleteVertex`
  (height-gap companion:
  `height_varIdeal_singleton_sup_liftDeleteVertexIdeal_add_lt_cliqueCompletion`)
* `Papers.«arxiv-2609.12730».krullDimQuotient_genBinomEdgeIdeal_eq_deleteVertex`
* `Papers.«arxiv-2609.12730».hilbertCoeff_genBinomEdgeIdeal_eq_deleteVertex`
* `Papers.«arxiv-2609.12730».hilbertCoeff_genBinomEdgeIdeal_iso`
* `Papers.«arxiv-2609.12730».hilbertCoeff_doublyWhiskered_eq_bot`
* `Papers.«arxiv-2609.12730».krullDimQuotient_doublyWhiskered`
* `Papers.«arxiv-2609.12730».hilbertCoeff_doublyWhiskered`
* `Papers.«arxiv-2609.12730».hilbertCoeff_zero_doublyWhiskered`
* `Papers.«arxiv-2609.12730».hilbertCoeff_doublyWhiskered_eq_zero`
* `Papers.«arxiv-2609.12730».hilbertCoeff_figVertexDeleteGraph_eq_delete_zero`
* `Papers.«arxiv-2609.12730».hilbertCoeff_delete_zero_figVertexDeleteGraph_eq_delete_four`
* `Papers.«arxiv-2609.12730».hilbertCoeff_zero_figVertexDeleteGraph`

## Source correspondence

* Section 4, Theorem 4.2 (`arx-corrected.tex` lines 446–477):
  `height_varIdeal_singleton_sup_liftDeleteVertexIdeal_add_lt_cliqueCompletion`,
  `krullDimQuotient_cliqueCompletion_add_lt_deleteVertex`,
  `krullDimQuotient_genBinomEdgeIdeal_eq_deleteVertex`,
  `hilbertCoeff_genBinomEdgeIdeal_eq_deleteVertex`.
* Section 4, Corollary 4.3 (`arx-corrected.tex` lines 480–493):
  `hilbertCoeff_doublyWhiskered_eq_bot`, `krullDimQuotient_doublyWhiskered`,
  `hilbertCoeff_doublyWhiskered`, `hilbertCoeff_zero_doublyWhiskered`,
  `hilbertCoeff_doublyWhiskered_eq_zero`.
* Section 4, Example 4.4 / Figure 3 (`arx-corrected.tex` lines 495–560):
  `hilbertCoeff_figVertexDeleteGraph_eq_delete_zero`,
  `hilbertCoeff_delete_zero_figVertexDeleteGraph_eq_delete_four`,
  `hilbertCoeff_zero_figVertexDeleteGraph`.
-/

public section

namespace Papers.arxiv_2609_12730

attribute [local instance] MvPolynomial.gradedAlgebra

/-! ### Theorem 4.2: Free-clique degree vertex-removal condition -/

section Theorem42

private lemma varIdeal_singleton_sup_liftDeleteVertexIdeal_ne_top (K : Type*) [Field K]
    (m : ℕ) {V : Type*} (G : SimpleGraph V) (v : V) :
    varIdeal K m {v} ⊔ liftDeleteVertexIdeal K m G v ≠ ⊤ := by
  have hsub : (Subtype.val : {u : V // u ≠ v} → V) ⁻¹' ({v} : Set V) = ∅ := by
    ext u
    simp [u.2]
  have hcut : primeIdealCut K m G {v} = varIdeal K m {v} ⊔
      (primeIdealCut K m (deleteVertex G v) ∅).map
        (MvPolynomial.rename (Prod.map id Subtype.val)).toRingHom := by
    simpa [hsub] using
      primeIdealCut_eq_varIdeal_singleton_sup_map_deleteVertex K m G (Set.mem_singleton v)
  have hle : varIdeal K m {v} ⊔ liftDeleteVertexIdeal K m G v ≤ primeIdealCut K m G {v} := by
    rw [hcut, liftDeleteVertexIdeal_def]
    exact sup_le_sup_left
      (Ideal.map_mono (genBinomEdgeIdeal_le_primeIdealCut K m (deleteVertex G v) ∅)) _
  intro htop
  exact (isPrime_primeIdealCut K m G {v}).ne_top (top_unique (htop ▸ hle))

private lemma ne_top_genBinomEdgeIdeal_local (K : Type*) [Field K] (m : ℕ) {V : Type*}
    (G : SimpleGraph V) : genBinomEdgeIdeal K m G ≠ ⊤ :=
  Ideal.Quotient.nontrivial_iff.mp (instNontrivialQuotientGenBinomEdgeIdeal K m G)

private lemma card_subtype_ne {V : Type*} [Fintype V] [DecidableEq V] (v : V) :
    Fintype.card {u : V // u ≠ v} = Fintype.card V - 1 := by
  have hsum : Fintype.card {u : V // u = v} + Fintype.card {u : V // u ≠ v} = Fintype.card V := by
    rw [← Fintype.card_sum]
    exact Fintype.card_congr (Equiv.sumCompl (· = v))
  rw [Fintype.card_unique] at hsum
  omega

/-- The height of $\langle x_{iv} : i \in \mathrm{Fin}\ m \rangle + J_{m, G \setminus v}$
inside $K[\mathrm{Fin}\ m \times V]$ equals $m + \mathrm{ht}(J_{m, G \setminus v})$. -/
theorem height_varIdeal_singleton_sup_liftDeleteVertexIdeal (K : Type*) [Field K] (m : ℕ)
    {V : Type*} [Finite V] (G : SimpleGraph V) (v : V) :
    (varIdeal K m {v} ⊔ liftDeleteVertexIdeal K m G v).height =
      (m : ℕ∞) + (genBinomEdgeIdeal K m (deleteVertex G v)).height := by
  classical
  let _ := Fintype.ofFinite V
  have hsup_ne := varIdeal_singleton_sup_liftDeleteVertexIdeal_ne_top K m G v
  have hdel_ne := ne_top_genBinomEdgeIdeal_local K m (deleteVertex G v)
  rw [height_eq_natCast_sub_krullDimQuotient K hsup_ne,
    height_eq_natCast_sub_krullDimQuotient K hdel_ne,
    krullDimQuotient_varIdeal_singleton_sup_liftDeleteVertexIdeal]
  have hcard_del : Fintype.card {u : V // u ≠ v} = Fintype.card V - 1 := card_subtype_ne v
  have hcard_prod : Nat.card (Fin m × V) = m + Nat.card (Fin m × {u : V // u ≠ v}) := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_prod,
      Fintype.card_fin, hcard_del]
    have hV : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
    have hm_eq : m * Fintype.card V = m * (1 + (Fintype.card V - 1)) := by
      congr 1; omega
    rw [hm_eq, mul_add, mul_one]
  have hdim_le : krullDimQuotient K (genBinomEdgeIdeal K m (deleteVertex G v)) ≤
      Nat.card (Fin m × {u : V // u ≠ v}) := by
    have hsum := height_toNat_add_krullDimQuotient_eq K hdel_ne
    omega
  rw [← Nat.cast_add]
  congr 1
  omega

private lemma compCount_le_sub_card {V : Type*} [Fintype V] (G : SimpleGraph V) (T : Finset V) :
    compCount G (T : Set V) ≤ Fintype.card V - T.card := by
  classical
  let H := deleteVertices G (T : Set V)
  let _ := Fintype.ofFinite H.ConnectedComponent
  have hsurj : Function.Surjective H.connectedComponentMk := fun c ↦ c.ind fun x ↦ ⟨x, rfl⟩
  have hle : Fintype.card H.ConnectedComponent ≤ Fintype.card {u : V // u ∉ (T : Set V)} :=
    Fintype.card_le_of_surjective H.connectedComponentMk hsurj
  have hcomp : compCount G (T : Set V) = Fintype.card H.ConnectedComponent := by
    rw [compCount_eq_numComponents, numComponents_eq_fintype_card]
  have hsum : Fintype.card {u : V // u ∈ (T : Set V)} +
      Fintype.card {u : V // u ∉ (T : Set V)} = Fintype.card V := by
    rw [← Fintype.card_sum]
    exact Fintype.card_congr (Equiv.Set.sumCompl (T : Set V))
  have hT : Fintype.card {u : V // u ∈ (T : Set V)} = T.card := Fintype.card_coe T
  omega

private def deleteVerticesDeleteVertexInsertIso {V : Type*} (G : SimpleGraph V) {v : V}
    {W : Finset V} (T' : Finset {u : V // u ≠ v})
    (hT' : ∀ u : {u : V // u ≠ v}, u ∈ T' ↔ u.1 ∈ W) :
    deleteVertices (deleteVertex G v) (T' : Set {u : V // u ≠ v}) ≃g
      deleteVertices G (insert v (W : Set V)) where
  toEquiv :=
    { toFun := fun x ↦ ⟨x.1.1, by
        intro hmem
        rcases Set.mem_insert_iff.mp hmem with hxv | hxW
        · exact x.1.2 hxv
        · exact x.2 (Finset.mem_coe.mpr ((hT' x.1).mpr hxW))⟩
      invFun := fun y ↦ ⟨⟨y.1, fun h ↦ y.2 (Set.mem_insert_iff.mpr (Or.inl h))⟩, by
        intro hu
        exact y.2 (Set.mem_insert_of_mem v ((hT' _).mp (Finset.mem_coe.mp hu)))⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  map_rel_iff' := by simp

/-- Height-gap inequality for Theorem 4.2: under `v ∈ iv G`, `2 ≤ m`, and
`Nat.ceil ((t + 2 : ℚ) / (m - 1 : ℚ)) + 1 ≤ fcdeg G v`,
`ht(varIdeal K m {v} ⊔ liftDeleteVertexIdeal K m G v) + t < ht(J_{m, G_v})`. -/
theorem height_varIdeal_singleton_sup_liftDeleteVertexIdeal_add_lt_cliqueCompletion
    (K : Type*) [Field K] {m : ℕ} (hm : 2 ≤ m) {V : Type*} [Fintype V]
    (G : SimpleGraph V) {v : V} (hv : v ∈ iv G) (t : ℕ)
    (hfc : Nat.ceil (((t + 2 : ℕ) : ℚ) / ((m - 1 : ℕ) : ℚ)) + 1 ≤ fcdeg G v) :
    (varIdeal K m {v} ⊔ liftDeleteVertexIdeal K m G v).height + t <
      (genBinomEdgeIdeal K m (cliqueCompletion G v)).height := by
  classical
  let q : ℕ := Nat.ceil (((t + 2 : ℕ) : ℚ) / ((m - 1 : ℕ) : ℚ))
  let k : ℕ := q + 1
  have hm1_pos : (0 : ℚ) < ((m - 1 : ℕ) : ℚ) := Nat.cast_pos.mpr (by omega)
  have hq_pos : 0 < q := by
    refine Nat.ceil_pos.mpr (div_pos (Nat.cast_pos.mpr (by omega)) hm1_pos)
  have hceil_mul : t + 2 ≤ (m - 1) * q := by
    have hle : ((t + 2 : ℕ) : ℚ) / ((m - 1 : ℕ) : ℚ) ≤ (q : ℚ) := Nat.le_ceil _
    have hmul_q : ((t + 2 : ℕ) : ℚ) ≤ (q : ℚ) * ((m - 1 : ℕ) : ℚ) := (div_le_iff₀ hm1_pos).mp hle
    have hmul_nat : t + 2 ≤ q * (m - 1) := by exact_mod_cast hmul_q
    simpa [Nat.mul_comm] using hmul_nat
  have hmt_lt : m + t < (m - 1) * k := by
    have hmk : (m - 1) * k = (m - 1) * q + (m - 1) := by
      dsimp [k]; rw [Nat.mul_add, mul_one]
    omega
  let Gv := cliqueCompletion G v
  have hne_cut : (cutSets Gv).Nonempty := ⟨∅, empty_mem_cutSets Gv⟩
  let htFun : Finset V → ℕ := fun W ↦
    (m - 1) * (Fintype.card V - compCount Gv (W : Set V)) + W.card
  obtain ⟨W, hW_cut, hW_min⟩ := (cutSets Gv).exists_mem_eq_inf' hne_cut htFun
  have hht_Gv : (genBinomEdgeIdeal K m Gv).height = (htFun W : ℕ∞) := by
    rw [height_genBinomEdgeIdeal K (by omega : 1 ≤ m) Gv, ← hW_min]
  have hvW : v ∉ W := notMem_cutSets_cliqueCompletion_self hW_cut
  have hcomp_fc : compCount Gv (W : Set V) + fcdeg G v - 1 ≤
      compCount G (insert v (W : Set V)) :=
    compCount_cliqueCompletion_add_fcdeg_sub_one_le hv hW_cut
  let T' : Finset {u : V // u ≠ v} := Finset.univ.filter fun u ↦ u.1 ∈ W
  have hT'_mem : ∀ u : {u : V // u ≠ v}, u ∈ T' ↔ u.1 ∈ W := fun u ↦ by
    simp [T']
  have hT'_card : T'.card = W.card := by
    have hmap : T'.map ⟨Subtype.val, Subtype.val_injective⟩ = W := by
      ext x
      simp only [Finset.mem_map, Function.Embedding.coeFn_mk, Subtype.exists]
      refine ⟨?_, fun hxW ↦ ⟨x, fun hxv ↦ hvW (hxv ▸ hxW), by simp [T', hxW]⟩⟩
      rintro ⟨u, hu, huT, rfl⟩
      exact (hT'_mem ⟨u, hu⟩).mp huT
    rw [← hmap, Finset.card_map]
  have hcomp_del : compCount (deleteVertex G v) (T' : Set {u : V // u ≠ v}) =
      compCount G (insert v (W : Set V)) := by
    rw [compCount_eq_numComponents, compCount_eq_numComponents]
    exact numComponents_iso (deleteVerticesDeleteVertexInsertIso G T' hT'_mem)
  have hdel_le : (genBinomEdgeIdeal K m (deleteVertex G v)).height ≤
      (((m - 1) * ((Fintype.card V - 1) - compCount G (insert v (W : Set V))) +
        W.card : ℕ) : ℕ∞) := by
    calc (genBinomEdgeIdeal K m (deleteVertex G v)).height
        ≤ (primeIdealCut K m (deleteVertex G v) (T' : Set {u : V // u ≠ v})).height :=
          Ideal.height_mono (genBinomEdgeIdeal_le_primeIdealCut K m (deleteVertex G v) _)
      _ = (((m - 1) * (Fintype.card {u : V // u ≠ v} -
            compCount (deleteVertex G v) (T' : Set {u : V // u ≠ v})) + T'.card : ℕ) : ℕ∞) :=
          height_primeIdealCut_finset K (by omega : 1 ≤ m) (deleteVertex G v) T'
      _ = (((m - 1) * ((Fintype.card V - 1) - compCount G (insert v (W : Set V))) +
            W.card : ℕ) : ℕ∞) := by
          rw [card_subtype_ne v, hcomp_del, hT'_card]
  have hc₁_le : compCount Gv (W : Set V) ≤ Fintype.card V :=
    (compCount_le_sub_card Gv W).trans (Nat.sub_le _ _)
  have hc₂_le : compCount G (insert v (W : Set V)) ≤ Fintype.card V - 1 := by
    rw [← hcomp_del, ← card_subtype_ne v]
    exact (compCount_le_sub_card (deleteVertex G v) T').trans (Nat.sub_le _ _)
  have hV_pos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
  have hmul_comp : (m - 1) * (Fintype.card V - 1 - compCount G (insert v (W : Set V))) +
      (m - 1) * k ≤ (m - 1) * (Fintype.card V - compCount Gv (W : Set V)) := by
    rw [← Nat.mul_add]
    exact Nat.mul_le_mul_left (m - 1) (by omega)
  have hnat_lt : m + ((m - 1) * (Fintype.card V - 1 - compCount G (insert v (W : Set V))) +
      W.card) + t < htFun W := by
    dsimp [htFun]; omega
  rw [height_varIdeal_singleton_sup_liftDeleteVertexIdeal K m G v, hht_Gv]
  have hsum_le : (m : ℕ∞) + (genBinomEdgeIdeal K m (deleteVertex G v)).height + t ≤
      ((m + ((m - 1) * (Fintype.card V - 1 - compCount G (insert v (W : Set V))) +
        W.card) + t : ℕ) : ℕ∞) := by
    calc (m : ℕ∞) + (genBinomEdgeIdeal K m (deleteVertex G v)).height + t
        ≤ (m : ℕ∞) + (((m - 1) * (Fintype.card V - 1 -
            compCount G (insert v (W : Set V))) + W.card : ℕ) : ℕ∞) + t :=
          add_le_add (add_le_add le_rfl hdel_le) le_rfl
      _ = ((m + ((m - 1) * (Fintype.card V - 1 - compCount G (insert v (W : Set V))) +
            W.card) + t : ℕ) : ℕ∞) := by
          simp only [Nat.cast_add]
  exact lt_of_le_of_lt hsum_le (Nat.cast_lt.mpr hnat_lt)

/-- Krull-dimension gap corresponding to
`height_varIdeal_singleton_sup_liftDeleteVertexIdeal_add_lt_cliqueCompletion`. -/
theorem krullDimQuotient_cliqueCompletion_add_lt_deleteVertex
    (K : Type*) [Field K] {m : ℕ} (hm : 2 ≤ m) {V : Type*} [Fintype V]
    (G : SimpleGraph V) {v : V} (hv : v ∈ iv G) (t : ℕ)
    (hfc : Nat.ceil (((t + 2 : ℕ) : ℚ) / ((m - 1 : ℕ) : ℚ)) + 1 ≤ fcdeg G v) :
    krullDimQuotient K (genBinomEdgeIdeal K m (cliqueCompletion G v)) + t <
      krullDimQuotient K (varIdeal K m {v} ⊔ liftDeleteVertexIdeal K m G v) := by
  have hgap :=
    height_varIdeal_singleton_sup_liftDeleteVertexIdeal_add_lt_cliqueCompletion K hm G hv t hfc
  exact (height_lt_iff_krullDimQuotient_lt K
    (varIdeal_singleton_sup_liftDeleteVertexIdeal_ne_top K m G v)
    (ne_top_genBinomEdgeIdeal_local K m (cliqueCompletion G v)) t).mp hgap

/-- **Theorem 4.2 (Krull dimension invariance)** (`arx-corrected.tex` lines 446–477): if `v ∈ iv G`,
`2 ≤ m`, and `Nat.ceil ((t + 2 : ℚ) / (m - 1 : ℚ)) + 1 ≤ fcdeg G v`, then
`dim(S / J_{m, G}) = dim(S / J_{m, G \ v})`. -/
theorem krullDimQuotient_genBinomEdgeIdeal_eq_deleteVertex (K : Type*) [Field K] {m : ℕ}
    (hm : 2 ≤ m) {V : Type*} [Fintype V] (G : SimpleGraph V) {v : V} (hv : v ∈ iv G) (t : ℕ)
    (hfc : Nat.ceil (((t + 2 : ℕ) : ℚ) / ((m - 1 : ℕ) : ℚ)) + 1 ≤ fcdeg G v) :
    krullDimQuotient K (genBinomEdgeIdeal K m G) =
      krullDimQuotient K (genBinomEdgeIdeal K m (deleteVertex G v)) := by
  have hgap :=
    height_varIdeal_singleton_sup_liftDeleteVertexIdeal_add_lt_cliqueCompletion K hm G hv t hfc
  have hres := hilbertCoeff_inf_eq_right_of_height_lt K
    (isHomogeneous_genBinomEdgeIdeal K m (cliqueCompletion G v))
    ((isHomogeneous_varIdeal K m {v}).sup (isHomogeneous_liftDeleteVertexIdeal K m G v))
    (varIdeal_singleton_sup_liftDeleteVertexIdeal_ne_top K m G v) hgap
  rw [genBinomEdgeIdeal_eq_inf_cliqueCompletion K m G v, hres.1,
    krullDimQuotient_varIdeal_singleton_sup_liftDeleteVertexIdeal]

/-- **Theorem 4.2 (Free-clique degree vertex-removal condition)** (`arx-corrected.tex`
lines 446–477): if `v ∈ iv G`, `2 ≤ m`, and
`Nat.ceil ((t + 2 : ℚ) / (m - 1 : ℚ)) + 1 ≤ fcdeg G v`, then
`e_j(S / J_{m, G}) = e_j(S / J_{m, G \ v})` for all `j ≤ t`. -/
theorem hilbertCoeff_genBinomEdgeIdeal_eq_deleteVertex (K : Type*) [Field K] {m : ℕ}
    (hm : 2 ≤ m) {V : Type*} [Fintype V] (G : SimpleGraph V) {v : V} (hv : v ∈ iv G) (t : ℕ)
    (hfc : Nat.ceil (((t + 2 : ℕ) : ℚ) / ((m - 1 : ℕ) : ℚ)) + 1 ≤ fcdeg G v)
    (j : ℕ) (hj : j ≤ t) :
    hilbertCoeff K (genBinomEdgeIdeal K m G) j =
      hilbertCoeff K (genBinomEdgeIdeal K m (deleteVertex G v)) j := by
  have hgap :=
    height_varIdeal_singleton_sup_liftDeleteVertexIdeal_add_lt_cliqueCompletion K hm G hv t hfc
  have hres := hilbertCoeff_inf_eq_right_of_height_lt K
    (isHomogeneous_genBinomEdgeIdeal K m (cliqueCompletion G v))
    ((isHomogeneous_varIdeal K m {v}).sup (isHomogeneous_liftDeleteVertexIdeal K m G v))
    (varIdeal_singleton_sup_liftDeleteVertexIdeal_ne_top K m G v) hgap
  rw [genBinomEdgeIdeal_eq_inf_cliqueCompletion K m G v, hres.2 j hj,
    hilbertCoeff_varIdeal_singleton_sup_liftDeleteVertexIdeal]

end Theorem42

/-! ### Corollary 4.3: Doubly whiskered graphs $W^2(G)$ -/

section Corollary43

/-- Invariance of `hilbertCoeff` of `genBinomEdgeIdeal` under a graph isomorphism `e : G ≃g G'`.
-/
theorem hilbertCoeff_genBinomEdgeIdeal_iso (K : Type*) [Field K] (m : ℕ) {V V' : Type*}
    [Finite V] [Finite V'] {G : SimpleGraph V} {G' : SimpleGraph V'} (e : G ≃g G') (j : ℕ) :
    hilbertCoeff K (genBinomEdgeIdeal K m G) j =
      hilbertCoeff K (genBinomEdgeIdeal K m G') j := by
  have hmul := hilbertSeries_mul_one_sub_pow_hilbertNumerator K
    (isHomogeneous_genBinomEdgeIdeal K m G) (ne_top_genBinomEdgeIdeal_local K m G)
  rw [hilbertSeries_genBinomEdgeIdeal_iso K m e, krullDimQuotient_genBinomEdgeIdeal_iso K m e]
    at hmul
  have hpos : (hilbertNumerator K (genBinomEdgeIdeal K m G)).eval 1 ≠ 0 := by
    have h1 := one_le_eval_one_hilbertNumerator K (isHomogeneous_genBinomEdgeIdeal K m G)
      (ne_top_genBinomEdgeIdeal_local K m G)
    omega
  have hnum := (krullDimQuotient_and_hilbertNumerator_eq_of_mul_eq K
    (isHomogeneous_genBinomEdgeIdeal K m G') (ne_top_genBinomEdgeIdeal_local K m G') hmul hpos).2
  rw [hilbertCoeff_def, hilbertCoeff_def, hnum]

private lemma ceil_sub_three_add_two_div_sub_one {m : ℕ} (hm : 3 ≤ m) :
    Nat.ceil (((m - 3 + 2 : ℕ) : ℚ) / ((m - 1 : ℕ) : ℚ)) + 1 = 2 := by
  have hnum : m - 3 + 2 = m - 1 := by omega
  have hne : ((m - 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [hnum, div_self hne, Nat.ceil_one]

private def inducedDoublyWhiskeredCongrIso {V : Type*} (G : SimpleGraph V) {S₁ S₂ : Set V}
    (h : S₁ = S₂) :
    inducedDoublyWhiskered G S₁ ≃g inducedDoublyWhiskered G S₂ where
  toEquiv :=
    { toFun := fun x ↦ ⟨x.1, h ▸ x.2⟩
      invFun := fun x ↦ ⟨x.1, h ▸ x.2⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  map_rel_iff' := by simp

private lemma krullDimQuotient_and_hilbertCoeff_inducedDoublyWhiskered (K : Type*) [Field K]
    {m : ℕ} (hm : 3 ≤ m) {V : Type*} [Finite V] (G : SimpleGraph V) :
    ∀ S : Finset V,
      krullDimQuotient K (genBinomEdgeIdeal K m (inducedDoublyWhiskered G (S : Set V))) =
          krullDimQuotient K (genBinomEdgeIdeal K m (⊥ : SimpleGraph (V × Fin 2))) ∧
        ∀ j ≤ m - 3,
          hilbertCoeff K (genBinomEdgeIdeal K m (inducedDoublyWhiskered G (S : Set V))) j =
            hilbertCoeff K (genBinomEdgeIdeal K m (⊥ : SimpleGraph (V × Fin 2))) j := by
  classical
  let _ := Fintype.ofFinite V
  intro S
  induction S using Finset.induction_on with
  | empty =>
    have hIso : inducedDoublyWhiskered G ((∅ : Finset V) : Set V) ≃g
        (⊥ : SimpleGraph (V × Fin 2)) :=
      (inducedDoublyWhiskeredCongrIso G Finset.coe_empty).trans (inducedDoublyWhiskeredEmptyIso G)
    refine ⟨krullDimQuotient_genBinomEdgeIdeal_iso K m hIso, fun j _ ↦ ?_⟩
    exact hilbertCoeff_genBinomEdgeIdeal_iso K m hIso j
  | @insert a s ha ih =>
    have ha_mem : a ∈ ((insert a s : Finset V) : Set V) :=
      Finset.mem_coe.mpr (Finset.mem_insert_self a s)
    let vS : {x : V ⊕ (V × Fin 2) // ∀ u, x = .inl u → u ∈ ((insert a s : Finset V) : Set V)} :=
      ⟨.inl a, fun _ h ↦ Sum.inl.inj h ▸ ha_mem⟩
    have hiv : vS ∈ iv (inducedDoublyWhiskered G ((insert a s : Finset V) : Set V)) :=
      mem_iv_inducedDoublyWhiskered G ((insert a s : Finset V) : Set V) ha_mem
    have hfc : Nat.ceil (((m - 3 + 2 : ℕ) : ℚ) / ((m - 1 : ℕ) : ℚ)) + 1 ≤
        fcdeg (inducedDoublyWhiskered G ((insert a s : Finset V) : Set V)) vS := by
      rw [ceil_sub_three_add_two_div_sub_one hm]
      exact two_le_fcdeg_inducedDoublyWhiskered G ((insert a s : Finset V) : Set V) ha_mem
    have hdiff : ((insert a s : Finset V) : Set V) \ {a} = (s : Set V) := by
      simp [ha]
    have hIso : deleteVertex (inducedDoublyWhiskered G ((insert a s : Finset V) : Set V)) vS ≃g
        inducedDoublyWhiskered G (s : Set V) :=
      (deleteVertexInducedDoublyWhiskeredIso G ha_mem).trans
        (inducedDoublyWhiskeredCongrIso G hdiff)
    refine ⟨?_, fun j hj ↦ ?_⟩
    · rw [krullDimQuotient_genBinomEdgeIdeal_eq_deleteVertex K (by omega : 2 ≤ m) _ hiv
          (m - 3) hfc,
        krullDimQuotient_genBinomEdgeIdeal_iso K m hIso, ih.1]
    · rw [hilbertCoeff_genBinomEdgeIdeal_eq_deleteVertex K (by omega : 2 ≤ m) _ hiv (m - 3) hfc
        j hj, hilbertCoeff_genBinomEdgeIdeal_iso K m hIso, ih.2 j hj]

/-- **Corollary 4.3 (reduction to edgeless whiskers)**: for `3 ≤ m` and any `j ≤ m - 3`, every
Hilbert coefficient `e_j(S / J_{m, W^2(G)})` equals that of the edgeless graph on `V × Fin 2`. -/
theorem hilbertCoeff_doublyWhiskered_eq_bot (K : Type*) [Field K] {m : ℕ} (hm : 3 ≤ m)
    {V : Type*} [Finite V] (G : SimpleGraph V) (j : ℕ) (hj : j ≤ m - 3) :
    hilbertCoeff K (genBinomEdgeIdeal K m (doublyWhiskered G)) j =
      hilbertCoeff K (genBinomEdgeIdeal K m (⊥ : SimpleGraph (V × Fin 2))) j := by
  classical
  let _ := Fintype.ofFinite V
  have hIso : doublyWhiskered G ≃g inducedDoublyWhiskered G ((Finset.univ : Finset V) : Set V) :=
    (inducedDoublyWhiskeredUnivIso G).trans
      (inducedDoublyWhiskeredCongrIso G Finset.coe_univ.symm)
  rw [hilbertCoeff_genBinomEdgeIdeal_iso K m hIso]
  exact (krullDimQuotient_and_hilbertCoeff_inducedDoublyWhiskered K hm G Finset.univ).2 j hj

/-- **Corollary 4.3 (Krull dimension of $W^2(G)$)**: for `3 ≤ m`,
`dim(S / J_{m, W^2(G)}) = 2 * m * |V|`. -/
theorem krullDimQuotient_doublyWhiskered (K : Type*) [Field K] {m : ℕ} (hm : 3 ≤ m)
    {V : Type*} [Fintype V] (G : SimpleGraph V) :
    krullDimQuotient K (genBinomEdgeIdeal K m (doublyWhiskered G)) = 2 * m * Fintype.card V := by
  classical
  have hIso : doublyWhiskered G ≃g inducedDoublyWhiskered G ((Finset.univ : Finset V) : Set V) :=
    (inducedDoublyWhiskeredUnivIso G).trans
      (inducedDoublyWhiskeredCongrIso G Finset.coe_univ.symm)
  rw [krullDimQuotient_genBinomEdgeIdeal_iso K m hIso,
    (krullDimQuotient_and_hilbertCoeff_inducedDoublyWhiskered K hm G Finset.univ).1,
    genBinomEdgeIdeal_bot, krullDimQuotient_bot, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_prod, Fintype.card_fin]
  ring

/-- **Corollary 4.3 (combined formula)** (`arx-corrected.tex` lines 480–493): for `3 ≤ m` and
`j ≤ m - 3`, `e_j(S / J_{m, W^2(G)}) = if j = 0 then 1 else 0`. -/
theorem hilbertCoeff_doublyWhiskered (K : Type*) [Field K] {m : ℕ} (hm : 3 ≤ m)
    {V : Type*} [Finite V] (G : SimpleGraph V) (j : ℕ) (hj : j ≤ m - 3) :
    hilbertCoeff K (genBinomEdgeIdeal K m (doublyWhiskered G)) j = if j = 0 then 1 else 0 := by
  rw [hilbertCoeff_doublyWhiskered_eq_bot K hm G j hj, genBinomEdgeIdeal_bot, hilbertCoeff_bot]

/-- **Corollary 4.3 (multiplicity part)**: for `3 ≤ m`, `e_0(S / J_{m, W^2(G)}) = 1`. -/
theorem hilbertCoeff_zero_doublyWhiskered (K : Type*) [Field K] {m : ℕ} (hm : 3 ≤ m)
    {V : Type*} [Finite V] (G : SimpleGraph V) :
    hilbertCoeff K (genBinomEdgeIdeal K m (doublyWhiskered G)) 0 = 1 := by
  simp [hilbertCoeff_doublyWhiskered K hm G 0 (Nat.zero_le _)]

/-- **Corollary 4.3 (higher Hilbert coefficients)** (`arx-corrected.tex` lines 485–490): for
`4 ≤ m` and `1 ≤ j ≤ m - 3`, `e_j(S / J_{m, W^2(G)}) = 0`. -/
theorem hilbertCoeff_doublyWhiskered_eq_zero (K : Type*) [Field K] {m : ℕ} (hm : 4 ≤ m)
    {V : Type*} [Finite V] (G : SimpleGraph V) (j : ℕ) (hj1 : 1 ≤ j) (hj2 : j ≤ m - 3) :
    hilbertCoeff K (genBinomEdgeIdeal K m (doublyWhiskered G)) j = 0 := by
  rw [hilbertCoeff_doublyWhiskered K (by omega : 3 ≤ m) G j hj2,
    ite_eq_right_iff.mpr fun hj0 ↦ False.elim ((by omega : j ≠ 0) hj0)]

end Corollary43

/-! ### Example 4.4 / Figure 3: Two-step vertex removal on `figVertexDeleteGraph` -/

section Example44

private def deleteVertexDeleteVertexIso {V : Type*} (G : SimpleGraph V) {v w : V} (hvw : w ≠ v) :
    deleteVertex (deleteVertex G v) ⟨w, hvw⟩ ≃g deleteVertices G ({v, w} : Set V) where
  toEquiv :=
    { toFun := fun x ↦ ⟨x.1.1, by
        rintro (h | h)
        · exact x.1.2 h
        · exact x.2 (Subtype.ext h)⟩
      invFun := fun y ↦ ⟨⟨y.1, fun h ↦ y.2 (Or.inl h)⟩,
        fun h ↦ y.2 (Or.inr (congrArg Subtype.val h))⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  map_rel_iff' := by simp

/-- **Example 4.4, step 1** (`arx-corrected.tex` lines 495–560): since
`fcdeg figVertexDeleteGraph 0 = 3`, for `2 ≤ m` and `j ≤ 2 * m - 4`,
`e_j(S / J_{m, figVertexDeleteGraph}) = e_j(S / J_{m, deleteVertex figVertexDeleteGraph 0})`. -/
theorem hilbertCoeff_figVertexDeleteGraph_eq_delete_zero (K : Type*) [Field K] {m : ℕ}
    (hm : 2 ≤ m) (j : ℕ) (hj : j ≤ 2 * m - 4) :
    hilbertCoeff K (genBinomEdgeIdeal K m figVertexDeleteGraph) j =
      hilbertCoeff K (genBinomEdgeIdeal K m (deleteVertex figVertexDeleteGraph 0)) j := by
  have hfc : Nat.ceil (((2 * m - 4 + 2 : ℕ) : ℚ) / ((m - 1 : ℕ) : ℚ)) + 1 ≤
      fcdeg figVertexDeleteGraph 0 := by
    have hnum : 2 * m - 4 + 2 = 2 * (m - 1) := by omega
    have hne : ((m - 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [hnum, Nat.cast_mul, Nat.cast_ofNat, mul_div_cancel_right₀ _ hne,
      show (2 : ℚ) = ((2 : ℕ) : ℚ) by rfl, Nat.ceil_natCast, fcdeg_figVertexDeleteGraph_zero]
  exact hilbertCoeff_genBinomEdgeIdeal_eq_deleteVertex K hm figVertexDeleteGraph
    zero_mem_iv_figVertexDeleteGraph (2 * m - 4) hfc j hj

/-- **Example 4.4, step 2** (`arx-corrected.tex` lines 495–560): since
`fcdeg (deleteVertex figVertexDeleteGraph 0) ⟨4, by decide⟩ = 2`, for `3 ≤ m` and `j ≤ m - 3`,
`e_j(S / J_{m, G \ 0}) = e_j(S / J_{m, (G \ 0) \ 4})`. -/
theorem hilbertCoeff_delete_zero_figVertexDeleteGraph_eq_delete_four (K : Type*) [Field K] {m : ℕ}
    (hm : 3 ≤ m) (j : ℕ) (hj : j ≤ m - 3) :
    hilbertCoeff K (genBinomEdgeIdeal K m (deleteVertex figVertexDeleteGraph 0)) j =
      hilbertCoeff K (genBinomEdgeIdeal K m
        (deleteVertex (deleteVertex figVertexDeleteGraph 0) ⟨4, by decide⟩)) j := by
  have hfc : Nat.ceil (((m - 3 + 2 : ℕ) : ℚ) / ((m - 1 : ℕ) : ℚ)) + 1 ≤
      fcdeg (deleteVertex figVertexDeleteGraph 0) ⟨4, by decide⟩ := by
    rw [ceil_sub_three_add_two_div_sub_one hm, fcdeg_deleteVertex_figVertexDeleteGraph_zero_four]
  exact hilbertCoeff_genBinomEdgeIdeal_eq_deleteVertex K (by omega : 2 ≤ m)
    (deleteVertex figVertexDeleteGraph 0) four_mem_iv_deleteVertex_figVertexDeleteGraph_zero
    (m - 3) hfc j hj

/-- **Example 4.4 / Figure 3** (`arx-corrected.tex` lines 495–560): for every field `K` and
`3 ≤ m`, `e_0(S / J_{m, figVertexDeleteGraph}) = m ^ 3`. -/
theorem hilbertCoeff_zero_figVertexDeleteGraph (K : Type*) [Field K] {m : ℕ} (hm : 3 ≤ m) :
    hilbertCoeff K (genBinomEdgeIdeal K m figVertexDeleteGraph) 0 = (m : ℤ) ^ 3 := by
  have hm1 : 1 ≤ m := by omega
  have h1 :=
    hilbertCoeff_figVertexDeleteGraph_eq_delete_zero K (by omega : 2 ≤ m) 0 (Nat.zero_le _)
  have h2 := hilbertCoeff_delete_zero_figVertexDeleteGraph_eq_delete_four K hm 0 (Nat.zero_le _)
  have hIso : deleteVertex (deleteVertex figVertexDeleteGraph 0) ⟨4, by decide⟩ ≃g
      (((⊤ : SimpleGraph (Fin 2)) ⊕g (⊤ : SimpleGraph (Fin 2))) ⊕g
        (⊤ : SimpleGraph (Fin 2))) ⊕g (⊥ : SimpleGraph (Fin 2)) :=
    (deleteVertexDeleteVertexIso figVertexDeleteGraph (by decide : (4 : Fin 10) ≠ 0)).trans
      deleteVerticesFigIso
  have hK2 : hilbertCoeff K (genBinomEdgeIdeal K m (⊤ : SimpleGraph (Fin 2))) 0 = (m : ℤ) := by
    rw [hilbertCoeff_zero_genBinomEdgeIdeal_top_fin K hm1 (by omega : 1 ≤ 2),
      show m + 2 - 2 = m by omega, ← Nat.choose_symm (by omega : m - 1 ≤ m),
      show m - (m - 1) = 1 by omega, Nat.choose_one_right]
  rw [h1, h2, hilbertCoeff_genBinomEdgeIdeal_iso K m hIso,
    hilbertCoeff_zero_genBinomEdgeIdeal_sum, hilbertCoeff_zero_genBinomEdgeIdeal_sum,
    hilbertCoeff_zero_genBinomEdgeIdeal_sum, hK2, genBinomEdgeIdeal_bot, hilbertCoeff_bot]
  simp only [ite_true]
  ring

end Example44

end Papers.arxiv_2609_12730
