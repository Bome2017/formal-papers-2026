module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tapa Manna, Supriyo Dutta, Baby
   Bhattacharya, "Structural Characterizations and Algebraic Realizations of a Family of Regular
   Integral Graphs", arXiv:2609.25957, https://arxiv.org/abs/2609.25957. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.CanonicalGraphSpectra
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Papers.arxiv_2609_25957.SpectralPrelims

/-!
# Replicate Graph Operations, Matchings, and Connected-Component Decompositions

This module develops the combinatorial and spectral building blocks used in Sections 4–6 of
`arXiv:2609.25957` inside `namespace Papers.arxiv_2609_25957`:

1. **Replicate disjoint union `repSum r G`**: regularity, characteristic polynomial, and real
   spectrum multiset.
2. **Perfect matching graph `perfectMatchingGraph m` ($m K_2$)**: isomorphism with
   `repSum m ⊤`, complement duality with `SimpleGraph.cocktailPartyGraph m`, regularity, edge
   count, characteristic polynomial `(X^2 - 1)^m`, real spectrum, integrality, and the uniqueness
   theorem that every `1`-regular graph on `2 * m` vertices is isomorphic to
   `perfectMatchingGraph m`.
3. **Replicate complete join `repJoin r G`**: complement duality with `repSum r Gᶜ`, regularity,
   connectedness for `2 ≤ r`, characteristic polynomial, and real spectrum multiset.
4. **Disjoint-sum decomposition into connected components** via `SimpleGraph.subst` over `⊥`:
   factorization of characteristic polynomials and spectrum multisets over connected components,
   and preservation of regularity on each component.
5. **Independent-set helpers**: `isIndepSet_iff_forall_not_adj`, `iso_isIndepSet_image_iff`.

## Main declarations

- `Papers.arxiv_2609_25957.repSum`, `repSum_adj`, `isRegularOfDegree_repSum`,
  `charpoly_adjMatrix_repSum`, `spectrumMultiset_repSum`.
- `Papers.arxiv_2609_25957.perfectMatchingGraph`, `perfectMatchingGraph_adj`,
  `perfectMatchingGraphIsoRepSumTop`, `perfectMatchingGraphComplIsoCocktailParty`,
  `isRegularOfDegree_perfectMatchingGraph`, `card_edgeFinset_perfectMatchingGraph`,
  `charpoly_adjMatrix_perfectMatchingGraph`, `perfectMatchingGraph_spectrumMultiset`,
  `isIntegralGraph_perfectMatchingGraph`,
  `nonempty_iso_perfectMatchingGraph_of_isRegularOfDegree_one`.
- `Papers.arxiv_2609_25957.repJoin`, `repJoin_adj`, `adjMatrix_repJoin`,
  `complRepJoinIsoRepSumCompl`, `isRegularOfDegree_repJoin`, `connected_repJoin`,
  `charpoly_adjMatrix_repJoin`, `spectrumMultiset_repJoin_of_isRegularOfDegree`.
- `Papers.arxiv_2609_25957.charpoly_adjMatrix_subst_bot`,
  `spectrumMultiset_subst_bot`, `isoSubstBotConnectedComponent`,
  `spectrumMultiset_eq_sum_connectedComponent`,
  `isRegularOfDegree_induce_connectedComponent`.
- `Papers.arxiv_2609_25957.isIndepSet_iff_forall_not_adj`, `iso_isIndepSet_image_iff`.

## Source correspondence

`Integral_graph.tex`, Section 2 and Section 4 setup:
- Matchings `(h/2) K_2`, replicate sums `r G`, replicate joins `\bigvee_{i=1}^r G`, and
  complement duality with `SimpleGraph.cocktailPartyGraph`.
- Component-wise spectral decomposition used in Theorem `\label{thm:DS-Xhr}` (lines 398–425).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_25957

open SimpleGraph
open scoped Matrix Polynomial

/-! ### 1. Replicate Disjoint Union `repSum` -/

section RepSum

/-- The **replicate disjoint union** `repSum r G` ($r G$), consisting of `r` vertex-disjoint
copies of `G` on `Fin r × V`. -/
def repSum (r : ℕ) {V : Type*} (G : SimpleGraph V) : SimpleGraph (Fin r × V) where
  Adj x y := x.1 = y.1 ∧ G.Adj x.2 y.2
  symm.symm _ _ h := ⟨h.1.symm, G.adj_symm h.2⟩
  loopless.irrefl _ h := G.loopless.irrefl _ h.2

/-- Definitional expansion of `repSum`. -/
theorem repSum_def (r : ℕ) {V : Type*} (G : SimpleGraph V) :
    (repSum r G).Adj = fun x y ↦ x.1 = y.1 ∧ G.Adj x.2 y.2 :=
  rfl

/-- Adjacency characterization for `repSum`. -/
@[simp, grind =]
theorem repSum_adj (r : ℕ) {V : Type*} (G : SimpleGraph V) (x y : Fin r × V) :
    (repSum r G).Adj x y ↔ x.1 = y.1 ∧ G.Adj x.2 y.2 :=
  Iff.rfl

/-- Decidability of adjacency in `repSum`. -/
instance instDecidableRelRepSumAdj (r : ℕ) {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] :
    DecidableRel (repSum r G).Adj := fun x y ↦
  decidable_of_iff (x.1 = y.1 ∧ G.Adj x.2 y.2) (repSum_adj r G x y).symm

/-- Splitting `repSum (r + 1) G` as the disjoint sum `(repSum r G) ⊕g G`. -/
def repSumSuccIsoSum (r : ℕ) {V : Type*} (G : SimpleGraph V) :
    repSum (r + 1) G ≃g (repSum r G) ⊕g G where
  toFun p := if h : p.1.val < r then .inl (⟨p.1.val, h⟩, p.2) else .inr p.2
  invFun
    | .inl (j, v) => (j.castSucc, v)
    | .inr v => (Fin.last r, v)
  left_inv p := by
    rcases p with ⟨i, v⟩
    dsimp only
    split_ifs with h
    · ext <;> simp
    · have hi : i = Fin.last r := Fin.ext (by simp [Fin.val_last]; omega)
      simp [hi]
  right_inv q := by
    rcases q with ⟨j, v⟩ | v
    · simp [j.isLt]
    · simp
  map_rel_iff' {a b} := by
    rcases a with ⟨⟨i₁, hi₁⟩, v₁⟩
    rcases b with ⟨⟨i₂, hi₂⟩, v₂⟩
    simp only [Equiv.coe_fn_mk]
    split_ifs <;> simp [Fin.ext_iff] <;> omega

/-- Replicate disjoint union preserves `d`-regularity. -/
theorem isRegularOfDegree_repSum (r : ℕ) {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d : ℕ} (hreg : G.IsRegularOfDegree d) :
    (repSum r G).IsRegularOfDegree d := by
  intro ⟨i, u⟩
  rw [← card_neighborFinset_eq_degree, ← hreg u, ← card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun x _ ↦ x.2) ?_ ?_ ?_
  · intro x hx
    rw [mem_neighborFinset, repSum_adj] at hx
    simpa [mem_neighborFinset] using hx.2
  · intro x hx y hy hxy
    rw [mem_neighborFinset, repSum_adj] at hx hy
    exact Prod.ext (hx.1.symm.trans hy.1) hxy
  · intro v hv
    rw [mem_neighborFinset] at hv
    exact ⟨(i, v), by simp [mem_neighborFinset, hv], rfl⟩

/-- Characteristic polynomial of `repSum r G` over any commutative ring `R`:
`χ_{r G}(X) = χ_G(X) ^ r`. -/
theorem charpoly_adjMatrix_repSum (r : ℕ) {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (R : Type*) [CommRing R] :
    ((repSum r G).adjMatrix R).charpoly = (G.adjMatrix R).charpoly ^ r := by
  induction r with
  | zero =>
    rw [pow_zero]
    exact charpoly_adjMatrix_of_isEmpty (repSum 0 G) R
  | succ r ih =>
    rw [(repSumSuccIsoSum r G).charpoly_adjMatrix_eq R, charpoly_adjMatrix_sum, ih, pow_succ]

/-- Real spectrum multiset of `repSum r G`: `r • G.spectrumMultiset`. -/
theorem spectrumMultiset_repSum (r : ℕ) {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (repSum r G).spectrumMultiset = r • G.spectrumMultiset := by
  rw [spectrumMultiset_def, charpoly_adjMatrix_repSum, Polynomial.roots_pow, spectrumMultiset_def]

end RepSum

/-! ### 2. Perfect Matching Graphs `m K_2` and Cocktail Party Duality -/

section PerfectMatching

/-- The **perfect matching graph** $m K_2$ on `Fin m × Fin 2`, in which `(i, a)` and `(j, b)`
are adjacent if and only if `i = j` and `a ≠ b`. -/
def perfectMatchingGraph (m : ℕ) : SimpleGraph (Fin m × Fin 2) where
  Adj x y := x.1 = y.1 ∧ x.2 ≠ y.2
  symm.symm _ _ h := ⟨h.1.symm, h.2.symm⟩
  loopless.irrefl _ h := h.2 rfl

/-- Definitional expansion of `perfectMatchingGraph`. -/
theorem perfectMatchingGraph_def (m : ℕ) :
    (perfectMatchingGraph m).Adj = fun x y ↦ x.1 = y.1 ∧ x.2 ≠ y.2 :=
  rfl

/-- Adjacency characterization for `perfectMatchingGraph`. -/
@[simp, grind =]
theorem perfectMatchingGraph_adj (m : ℕ) (x y : Fin m × Fin 2) :
    (perfectMatchingGraph m).Adj x y ↔ x.1 = y.1 ∧ x.2 ≠ y.2 :=
  Iff.rfl

/-- Decidability of adjacency in `perfectMatchingGraph`. -/
instance instDecidableRelPerfectMatchingGraphAdj (m : ℕ) :
    DecidableRel (perfectMatchingGraph m).Adj := fun x y ↦
  decidable_of_iff (x.1 = y.1 ∧ x.2 ≠ y.2) (perfectMatchingGraph_adj m x y).symm

/-- Graph isomorphism identifying `perfectMatchingGraph m` with
`repSum m (⊤ : SimpleGraph (Fin 2))`. -/
def perfectMatchingGraphIsoRepSumTop (m : ℕ) :
    perfectMatchingGraph m ≃g repSum m (⊤ : SimpleGraph (Fin 2)) where
  toEquiv := Equiv.refl _
  map_rel_iff' := by simp

/-- Graph isomorphism identifying `(perfectMatchingGraph m)ᶜ` with
`SimpleGraph.cocktailPartyGraph m`. -/
def perfectMatchingGraphComplIsoCocktailParty (m : ℕ) :
    (perfectMatchingGraph m)ᶜ ≃g cocktailPartyGraph m where
  toFun p := (p.1, decide (p.2 = 0))
  invFun q := (q.1, if q.2 then 0 else 1)
  left_inv p := by
    rcases p with ⟨i, a⟩
    fin_cases a <;> rfl
  right_inv q := by
    rcases q with ⟨i, b⟩
    cases b <;> rfl
  map_rel_iff' {a b} := by
    rcases a with ⟨i, x⟩
    rcases b with ⟨j, y⟩
    fin_cases x <;> fin_cases y <;>
      simp [compl_adj, cocktailPartyGraph_adj, Prod.ext_iff]

/-- `perfectMatchingGraph m` is `1`-regular. -/
theorem isRegularOfDegree_perfectMatchingGraph (m : ℕ) :
    (perfectMatchingGraph m).IsRegularOfDegree 1 := by
  intro ⟨i, a⟩
  rw [← card_neighborFinset_eq_degree]
  have hnb : (perfectMatchingGraph m).neighborFinset (i, a) =
      {(i, if a = 0 then (1 : Fin 2) else 0)} := by
    ext ⟨j, b⟩
    simp only [mem_neighborFinset, perfectMatchingGraph_adj, Finset.mem_singleton, Prod.ext_iff]
    fin_cases a <;> fin_cases b <;> simp [and_comm, eq_comm]
  rw [hnb, Finset.card_singleton]

/-- `perfectMatchingGraph m` has exactly `m` edges. -/
theorem card_edgeFinset_perfectMatchingGraph (m : ℕ) :
    (perfectMatchingGraph m).edgeFinset.card = m := by
  have hsum := sum_degrees_eq_twice_card_edges (perfectMatchingGraph m)
  have hdeg : ∑ v : Fin m × Fin 2, (perfectMatchingGraph m).degree v = 2 * m := by
    simp [isRegularOfDegree_perfectMatchingGraph m _, mul_comm]
  omega

/-- Characteristic polynomial of `perfectMatchingGraph m` over any commutative ring `R`:
`χ_{m K_2}(X) = (X ^ 2 - 1) ^ m`. -/
theorem charpoly_adjMatrix_perfectMatchingGraph (m : ℕ) (R : Type*) [CommRing R] :
    ((perfectMatchingGraph m).adjMatrix R).charpoly = (Polynomial.X ^ 2 - 1) ^ m := by
  rw [(perfectMatchingGraphIsoRepSumTop m).charpoly_adjMatrix_eq R, charpoly_adjMatrix_repSum,
    charpoly_adjMatrix_top (V := Fin 2) R]
  simp only [Fintype.card_fin]
  congr 1
  norm_num
  ring

/-- Real spectrum multiset of `perfectMatchingGraph m`: `m` copies of `1` and `m` copies of `-1`. -/
theorem perfectMatchingGraph_spectrumMultiset (m : ℕ) :
    (perfectMatchingGraph m).spectrumMultiset =
      Multiset.replicate m (1 : ℝ) + Multiset.replicate m (-1 : ℝ) := by
  rw [spectrumMultiset_def, charpoly_adjMatrix_perfectMatchingGraph, Polynomial.roots_pow]
  have hfac : (Polynomial.X ^ 2 - 1 : ℝ[X]) =
      (Polynomial.X - Polynomial.C (1 : ℝ)) * (Polynomial.X - Polynomial.C (-1 : ℝ)) := by
    simp only [map_one, map_neg]
    ring
  rw [hfac, Polynomial.roots_mul, Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C,
    nsmul_add, Multiset.nsmul_singleton, Multiset.nsmul_singleton]
  exact mul_ne_zero (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _)

/-- Every perfect matching graph `perfectMatchingGraph m` is integral. -/
theorem isIntegralGraph_perfectMatchingGraph (m : ℕ) :
    IsIntegralGraph (perfectMatchingGraph m) := by
  intro μ hμ
  rw [perfectMatchingGraph_spectrumMultiset, Multiset.mem_add, Multiset.mem_replicate,
    Multiset.mem_replicate] at hμ
  rcases hμ with ⟨_, rfl⟩ | ⟨_, rfl⟩
  · exact ⟨1, by simp⟩
  · exact ⟨-1, by simp⟩

/-- Every `1`-regular finite simple graph on `2 * m` vertices is isomorphic to
`perfectMatchingGraph m`. -/
theorem nonempty_iso_perfectMatchingGraph_of_isRegularOfDegree_one {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 1) {m : ℕ}
    (hcard : Fintype.card V = 2 * m) :
    Nonempty (perfectMatchingGraph m ≃g G) := by
  classical
  have hex : ∀ v : V, ∃ w : V, G.neighborFinset v = {w} := fun v ↦
    Finset.card_eq_one.mp (by rw [G.card_neighborFinset_eq_degree, hreg v])
  let mate : V → V := fun v ↦ (hex v).choose
  have hmate_adj : ∀ v : V, G.Adj v (mate v) := fun v ↦ by
    have hmem : mate v ∈ G.neighborFinset v := by
      have hspec : G.neighborFinset v = {mate v} := (hex v).choose_spec
      rw [hspec]
      exact Finset.mem_singleton_self _
    exact (G.mem_neighborFinset v (mate v)).mp hmem
  have hmate_iff : ∀ u v : V, G.Adj u v ↔ v = mate u := fun u v ↦ by
    rw [← G.mem_neighborFinset, (hex u).choose_spec, Finset.mem_singleton]
  have hmate_invol : ∀ v : V, mate (mate v) = v := fun v ↦
    ((hmate_iff (mate v) v).mp (G.adj_symm (hmate_adj v))).symm
  have hmate_ne : ∀ v : V, mate v ≠ v := fun v ↦ (hmate_adj v).ne.symm
  have hwalk_eq : ∀ {u v : V}, G.Walk u v → u = v ∨ u = mate v := by
    intro u v w
    induction w with
    | nil => exact Or.inl rfl
    | @cons a b c hab _ ih =>
      rcases ih with rfl | rfl
      · exact Or.inr ((hmate_iff b a).mp (G.adj_symm hab))
      · have ha : a = mate (mate c) := (hmate_iff (mate c) a).mp (G.adj_symm hab)
        rw [hmate_invol] at ha
        exact Or.inl ha
  have hcc_iff : ∀ u v : V,
      G.connectedComponentMk u = G.connectedComponentMk v ↔ u = v ∨ u = mate v := by
    intro u v
    constructor
    · intro h
      have hreach : G.Reachable u v := ConnectedComponent.exact h
      exact hreach.elim hwalk_eq
    · rintro (rfl | rfl)
      · rfl
      · exact ConnectedComponent.sound (Adj.reachable (G.adj_symm (hmate_adj v)))
  let rep : G.ConnectedComponent → V := fun c ↦ c.exists_rep.choose
  have hrep_mk : ∀ c : G.ConnectedComponent, G.connectedComponentMk (rep c) = c :=
    fun c ↦ c.exists_rep.choose_spec
  have hcomp_card : ∀ c : G.ConnectedComponent,
      Fintype.card {v : V // G.connectedComponentMk v = c} = 2 := by
    intro c
    have heq : ({v : V // G.connectedComponentMk v = c}) ≃ Fin 2 :=
      { toFun := fun v ↦ if v.1 = rep c then 0 else 1
        invFun := fun i ↦ if i = 0 then ⟨rep c, hrep_mk c⟩ else
          ⟨mate (rep c), ((hcc_iff _ _).mpr (Or.inr rfl)).trans (hrep_mk c)⟩
        left_inv := fun ⟨v, hv⟩ ↦ by
          have hv' : v = rep c ∨ v = mate (rep c) :=
            (hcc_iff v (rep c)).mp (hv.trans (hrep_mk c).symm)
          rcases hv' with rfl | rfl
          · simp
          · simp [hmate_ne (rep c)]
        right_inv := fun i ↦ by
          fin_cases i
          · simp
          · simp [hmate_ne (rep c)] }
    rw [Fintype.card_congr heq, Fintype.card_fin]
  have htotal : Fintype.card V = ∑ c : G.ConnectedComponent,
      Fintype.card {v : V // G.connectedComponentMk v = c} := by
    have e : V ≃ Σ c : G.ConnectedComponent, {v : V // G.connectedComponentMk v = c} :=
      { toFun := fun v ↦ ⟨G.connectedComponentMk v, ⟨v, rfl⟩⟩
        invFun := fun p ↦ p.2.1
        left_inv := fun _ ↦ rfl
        right_inv := fun ⟨c, ⟨v, hv⟩⟩ ↦ by cases hv; rfl }
    rw [Fintype.card_congr e, Fintype.card_sigma]
  simp_rw [hcomp_card, Finset.sum_const, Finset.card_univ, smul_eq_mul] at htotal
  have hm_card : Fintype.card G.ConnectedComponent = m := by omega
  let eC : Fin m ≃ G.ConnectedComponent := Fintype.equivOfCardEq (by simp [hm_card])
  let f : Fin m × Fin 2 → V := fun (i, a) ↦ if a = 0 then rep (eC i) else mate (rep (eC i))
  have hf_mk : ∀ p : Fin m × Fin 2, G.connectedComponentMk (f p) = eC p.1 := by
    rintro ⟨i, a⟩
    dsimp [f]
    split_ifs
    · exact hrep_mk (eC i)
    · exact ((hcc_iff _ _).mpr (Or.inr rfl)).trans (hrep_mk (eC i))
  have hf_inj : Function.Injective f := by
    rintro ⟨i, a⟩ ⟨j, b⟩ hfg
    have hmk : eC i = eC j := by
      rw [← hf_mk (i, a), ← hf_mk (j, b), hfg]
    have hij : i = j := eC.injective hmk
    subst hij
    dsimp [f] at hfg
    fin_cases a <;> fin_cases b
    · rfl
    · exact absurd hfg (hmate_ne _).symm
    · exact absurd hfg (hmate_ne _)
    · rfl
  have hf_bij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, by simp [hcard, mul_comm]⟩
  refine ⟨{ toEquiv := Equiv.ofBijective f hf_bij, map_rel_iff' := ?_ }⟩
  rintro ⟨i, a⟩ ⟨j, b⟩
  change G.Adj (f (i, a)) (f (j, b)) ↔ i = j ∧ a ≠ b
  constructor
  · intro hadj
    have hmk : eC i = eC j := by
      rw [← hf_mk (i, a), ← hf_mk (j, b)]
      exact ConnectedComponent.sound (Adj.reachable hadj)
    refine ⟨eC.injective hmk, fun hab ↦ ?_⟩
    subst hab
    have heq : f (i, a) = f (j, a) := by rw [eC.injective hmk]
    exact hadj.ne heq
  · rintro ⟨rfl, hab⟩
    dsimp [f]
    fin_cases a <;> fin_cases b
    · exact absurd rfl hab
    · simpa using hmate_adj (rep (eC i))
    · simpa using G.adj_symm (hmate_adj (rep (eC i)))
    · exact absurd rfl hab

end PerfectMatching

/-! ### 3. Replicate Complete Join `repJoin` -/

section RepJoin

/-- The **replicate join** `repJoin r G` ($\bigvee_{i=1}^r G$), obtained by taking `r` copies of
`G` on `Fin r × V` and adding all edges between distinct copies. -/
def repJoin (r : ℕ) {V : Type*} (G : SimpleGraph V) : SimpleGraph (Fin r × V) where
  Adj x y := (x.1 = y.1 ∧ G.Adj x.2 y.2) ∨ x.1 ≠ y.1
  symm.symm _ _ h := h.elim (fun h1 ↦ Or.inl ⟨h1.1.symm, G.adj_symm h1.2⟩) (fun h2 ↦ Or.inr h2.symm)
  loopless.irrefl _ h := h.elim (fun h1 ↦ G.loopless.irrefl _ h1.2) (fun h2 ↦ h2 rfl)

/-- Definitional expansion of `repJoin`. -/
theorem repJoin_def (r : ℕ) {V : Type*} (G : SimpleGraph V) :
    (repJoin r G).Adj = fun x y ↦ (x.1 = y.1 ∧ G.Adj x.2 y.2) ∨ x.1 ≠ y.1 :=
  rfl

/-- Adjacency characterization for `repJoin`. -/
@[simp, grind =]
theorem repJoin_adj (r : ℕ) {V : Type*} (G : SimpleGraph V) (x y : Fin r × V) :
    (repJoin r G).Adj x y ↔ (x.1 = y.1 ∧ G.Adj x.2 y.2) ∨ x.1 ≠ y.1 :=
  Iff.rfl

/-- Decidability of adjacency in `repJoin`. -/
instance instDecidableRelRepJoinAdj (r : ℕ) {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] :
    DecidableRel (repJoin r G).Adj := fun x y ↦
  decidable_of_iff ((x.1 = y.1 ∧ G.Adj x.2 y.2) ∨ x.1 ≠ y.1) (repJoin_adj r G x y).symm

/-- Replicate join of `1` copy of `G` is isomorphic to `G`. -/
def repJoinOneIso {V : Type*} (G : SimpleGraph V) : repJoin 1 G ≃g G where
  toFun p := p.2
  invFun v := (0, v)
  left_inv p := by
    rcases p with ⟨i, v⟩
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    rfl
  right_inv _ := rfl
  map_rel_iff' {a b} := by
    have ha : a.1 = 0 := Subsingleton.elim _ _
    have hb : b.1 = 0 := Subsingleton.elim _ _
    simp [ha, hb]

/-- Splitting `repJoin (r + 1) G` as the complete join `(repJoin r G).join G`. -/
def repJoinSuccIsoJoin (r : ℕ) {V : Type*} (G : SimpleGraph V) :
    repJoin (r + 1) G ≃g (repJoin r G).join G where
  toFun p := if h : p.1.val < r then .inl (⟨p.1.val, h⟩, p.2) else .inr p.2
  invFun
    | .inl (j, v) => (j.castSucc, v)
    | .inr v => (Fin.last r, v)
  left_inv p := by
    rcases p with ⟨i, v⟩
    dsimp only
    split_ifs with h
    · ext <;> simp
    · have hi : i = Fin.last r := Fin.ext (by simp [Fin.val_last]; omega)
      simp [hi]
  right_inv q := by
    rcases q with ⟨j, v⟩ | v
    · simp [j.isLt]
    · simp
  map_rel_iff' {a b} := by
    rcases a with ⟨⟨i₁, hi₁⟩, v₁⟩
    rcases b with ⟨⟨i₂, hi₂⟩, v₂⟩
    simp only [Equiv.coe_fn_mk]
    split_ifs with h₁ h₂ h₂
    · simp [Fin.ext_iff]
    · simp [Fin.ext_iff, show i₁ ≠ i₂ by omega]
    · simp [Fin.ext_iff, show i₁ ≠ i₂ by omega]
    · simp [show i₁ = i₂ by omega]

/-- Entrywise formula for the adjacency matrix of `repJoin r G` over any semiring `R`. -/
theorem adjMatrix_repJoin (r : ℕ) {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (R : Type*) [Semiring R] :
    (repJoin r G).adjMatrix R =
      Matrix.of fun x y ↦ if x.1 = y.1 then G.adjMatrix R x.2 y.2 else 1 := by
  ext x y
  by_cases h : x.1 = y.1
  · by_cases hadj : G.Adj x.2 y.2 <;> simp [adjMatrix_apply, h, hadj]
  · simp [adjMatrix_apply, h]

/-- Equality identifying `(repJoin r G)ᶜ` with `repSum r Gᶜ`. -/
theorem compl_repJoin_eq_repSum_compl (r : ℕ) {V : Type*} (G : SimpleGraph V) :
    (repJoin r G)ᶜ = repSum r Gᶜ := by
  ext x y
  by_cases h : x.1 = y.1
  · simp [compl_adj, h, Prod.ext_iff]
  · simp [compl_adj, h]

/-- Graph isomorphism identifying `(repJoin r G)ᶜ` with `repSum r Gᶜ`. -/
def complRepJoinIsoRepSumCompl (r : ℕ) {V : Type*} (G : SimpleGraph V) :
    (repJoin r G)ᶜ ≃g repSum r Gᶜ where
  toEquiv := Equiv.refl _
  map_rel_iff' := by
    intro x y
    rw [compl_repJoin_eq_repSum_compl]
    rfl

/-- Replicate join of `r` copies of a `d`-regular finite graph is `((r - 1) * |V| + d)`-regular.
-/
theorem isRegularOfDegree_repJoin (r : ℕ) {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d : ℕ} (hreg : G.IsRegularOfDegree d) :
    (repJoin r G).IsRegularOfDegree ((r - 1) * Fintype.card V + d) := by
  classical
  intro ⟨i, u⟩
  rw [← card_neighborFinset_eq_degree]
  have hpart : (repJoin r G).neighborFinset (i, u) =
      ((Finset.univ.filter fun j : Fin r ↦ j = i) ×ˢ G.neighborFinset u) ∪
        ((Finset.univ.filter fun j : Fin r ↦ j ≠ i) ×ˢ (Finset.univ : Finset V)) := by
    ext ⟨j, v⟩
    simp only [mem_neighborFinset, repJoin_adj, Finset.mem_union, Finset.mem_product,
      Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hij : i = j <;> simp [hij, eq_comm]
  have hdisj :
      Disjoint ((Finset.univ.filter fun j : Fin r ↦ j = i) ×ˢ G.neighborFinset u)
        ((Finset.univ.filter fun j : Fin r ↦ j ≠ i) ×ˢ (Finset.univ : Finset V)) := by
    rw [Finset.disjoint_left]
    rintro ⟨j, v⟩ h1 h2
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact h2.1 h1.1
  rw [hpart, Finset.card_union_of_disjoint hdisj, Finset.card_product, Finset.card_product,
    card_neighborFinset_eq_degree, hreg u]
  have hfi : (Finset.univ.filter fun j : Fin r ↦ j = i).card = 1 := by
    simp [Finset.filter_eq']
  have hfne : (Finset.univ.filter fun j : Fin r ↦ j ≠ i).card = r - 1 := by
    have hsum : (Finset.univ.filter fun j : Fin r ↦ j = i).card +
        (Finset.univ.filter fun j : Fin r ↦ j ≠ i).card = r := by
      rw [Finset.card_filter_add_card_filter_not (p := fun j : Fin r ↦ j = i)]
      simp
    omega
  rw [hfi, hfne, one_mul, Finset.card_univ, add_comm]

/-- Replicate join of `r ≥ 2` copies of any graph on a nonempty vertex set is connected. -/
theorem connected_repJoin {r : ℕ} (hr : 2 ≤ r) {V : Type*} [Nonempty V] (G : SimpleGraph V) :
    (repJoin r G).Connected := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have hr0 : 0 < r := by omega
  refine { preconnected := fun ⟨i, u⟩ ⟨j, v⟩ ↦ ?_, nonempty := ⟨⟨⟨0, hr0⟩, v₀⟩⟩ }
  by_cases hij : i = j
  · subst hij
    have hex : ∃ k : Fin r, k ≠ i := by
      rcases eq_or_ne i ⟨0, hr0⟩ with rfl | hi0
      · exact ⟨⟨1, hr⟩, by simp [Fin.ext_iff]⟩
      · exact ⟨⟨0, hr0⟩, hi0.symm⟩
    obtain ⟨k, hki⟩ := hex
    have h1 : (repJoin r G).Adj (i, u) (k, v₀) := Or.inr hki.symm
    have h2 : (repJoin r G).Adj (k, v₀) (i, v) := Or.inr hki
    exact ⟨Walk.cons h1 (Walk.cons h2 Walk.nil)⟩
  · exact ⟨Walk.cons (Or.inr hij) Walk.nil⟩

/-- Exact characteristic polynomial of `repJoin r G` (`1 ≤ r`) over any commutative ring `R`
in terms of `χ_G(X)` and `Q(X) = (-1)^|V| * χ_{Gᶜ}(-X - 1)`. -/
theorem charpoly_adjMatrix_repJoin {r : ℕ} (hr : 1 ≤ r) {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (R : Type*) [CommRing R] :
    ((repJoin r G).adjMatrix R).charpoly =
      ((-1 : R[X]) ^ Fintype.card V * ((Gᶜ.adjMatrix R).charpoly).comp (-Polynomial.X - 1)) ^
          (r - 1) *
        ((r : R[X]) * (G.adjMatrix R).charpoly -
          ((r - 1 : ℕ) : R[X]) *
            ((-1 : R[X]) ^ Fintype.card V *
              ((Gᶜ.adjMatrix R).charpoly).comp (-Polynomial.X - 1))) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  clear hr
  let P : R[X] := (G.adjMatrix R).charpoly
  let Q : R[X] := (-1 : R[X]) ^ Fintype.card V *
    ((Gᶜ.adjMatrix R).charpoly).comp (-Polynomial.X - 1)
  change ((repJoin (m + 1) G).adjMatrix R).charpoly =
    Q ^ m * (((m + 1 : ℕ) : R[X]) * P - (m : R[X]) * Q)
  induction m with
  | zero =>
    simp only [pow_zero, one_mul, zero_add, Nat.cast_one, Nat.cast_zero, zero_mul, sub_zero]
    exact (repJoinOneIso G).charpoly_adjMatrix_eq R
  | succ m ih =>
    have hcompl :
        (-1 : R[X]) ^ Fintype.card (Fin (m + 1) × V) *
            (((repJoin (m + 1) G)ᶜ.adjMatrix R).charpoly).comp (-Polynomial.X - 1) =
          Q ^ (m + 1) := by
      have hc : ((repJoin (m + 1) G)ᶜ.adjMatrix R).charpoly =
          ((repSum (m + 1) Gᶜ).adjMatrix R).charpoly :=
        (complRepJoinIsoRepSumCompl (m + 1) G).charpoly_adjMatrix_eq R
      rw [hc, charpoly_adjMatrix_repSum, Fintype.card_prod, Fintype.card_fin, mul_comm (m + 1),
        pow_mul, Polynomial.pow_comp, ← mul_pow]
    rw [(repJoinSuccIsoJoin (m + 1) G).charpoly_adjMatrix_eq R, charpoly_adjMatrix_join, ih]
    have hterm1 :
        (-1 : R[X]) ^ Fintype.card V * (Q ^ m * (((m + 1 : ℕ) : R[X]) * P - (m : R[X]) * Q)) *
            ((Gᶜ.adjMatrix R).charpoly).comp (-Polynomial.X - 1) =
          Q * (Q ^ m * (((m + 1 : ℕ) : R[X]) * P - (m : R[X]) * Q)) := by
      dsimp only [Q]
      ring
    have hterm2 :
        (-1 : R[X]) ^ Fintype.card (Fin (m + 1) × V) * (G.adjMatrix R).charpoly *
            (((repJoin (m + 1) G)ᶜ.adjMatrix R).charpoly).comp (-Polynomial.X - 1) =
          P * Q ^ (m + 1) := by
      calc
        (-1 : R[X]) ^ Fintype.card (Fin (m + 1) × V) * (G.adjMatrix R).charpoly *
              (((repJoin (m + 1) G)ᶜ.adjMatrix R).charpoly).comp (-Polynomial.X - 1)
            = P * ((-1 : R[X]) ^ Fintype.card (Fin (m + 1) × V) *
                (((repJoin (m + 1) G)ᶜ.adjMatrix R).charpoly).comp (-Polynomial.X - 1)) := by
                  dsimp only [P]; ring
        _ = P * Q ^ (m + 1) := by rw [hcompl]
    have hterm3 :
        (-1 : R[X]) ^ (Fintype.card (Fin (m + 1) × V) + Fintype.card V) *
            (((repJoin (m + 1) G)ᶜ.adjMatrix R).charpoly).comp (-Polynomial.X - 1) *
            ((Gᶜ.adjMatrix R).charpoly).comp (-Polynomial.X - 1) =
          Q ^ (m + 1) * Q := by
      calc
        (-1 : R[X]) ^ (Fintype.card (Fin (m + 1) × V) + Fintype.card V) *
              (((repJoin (m + 1) G)ᶜ.adjMatrix R).charpoly).comp (-Polynomial.X - 1) *
              ((Gᶜ.adjMatrix R).charpoly).comp (-Polynomial.X - 1)
            = ((-1 : R[X]) ^ Fintype.card (Fin (m + 1) × V) *
                (((repJoin (m + 1) G)ᶜ.adjMatrix R).charpoly).comp (-Polynomial.X - 1)) *
                ((-1 : R[X]) ^ Fintype.card V *
                  ((Gᶜ.adjMatrix R).charpoly).comp (-Polynomial.X - 1)) := by
                    rw [pow_add]; ring
        _ = Q ^ (m + 1) * Q := by rw [hcompl]
    rw [hterm1, hterm2, hterm3]
    change Q * (Q ^ m * (((m + 1 : ℕ) : R[X]) * P - (m : R[X]) * Q)) + P * Q ^ (m + 1) -
        Q ^ (m + 1) * Q =
      Q ^ (m + 1) * (((m + 1 + 1 : ℕ) : R[X]) * P - ((m + 1 : ℕ) : R[X]) * Q)
    have hqp : Q ^ (m + 1) = Q * Q ^ m := pow_succ' Q m
    rw [hqp]
    push_cast
    ring

/-- Real spectrum multiset of `repJoin r G` for `1 ≤ r` and a `d`-regular graph `G` on a
nonempty vertex set:
`Λ(repJoin r G) = {((r : ℝ) - 1)|V| + d} + (r - 1) • {d - |V|} + r • (Λ(G).erase d)`. -/
theorem spectrumMultiset_repJoin_of_isRegularOfDegree {r : ℕ} (hr : 1 ≤ r) {V : Type*}
    [Fintype V] [DecidableEq V] [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}
    (hreg : G.IsRegularOfDegree d) :
    (repJoin r G).spectrumMultiset =
      {(((r : ℝ) - 1) * (Fintype.card V : ℝ) + (d : ℝ))} +
        (r - 1) • {((d : ℝ) - (Fintype.card V : ℝ))} +
        r • (G.spectrumMultiset.erase (d : ℝ)) := by
  let _ : Nonempty (Fin r × V) := ⟨⟨⟨0, hr⟩, Classical.arbitrary V⟩⟩
  let dc : ℕ := Fintype.card V - 1 - d
  have hcreg : Gᶜ.IsRegularOfDegree dc := hreg.compl
  have hsreg : (repSum r Gᶜ).IsRegularOfDegree dc := isRegularOfDegree_repSum r hcreg
  have hspec := spectrumMultiset_compl_of_isRegularOfDegree hsreg
  have hcc : (repSum r Gᶜ)ᶜ.spectrumMultiset = (repJoin r G).spectrumMultiset := by
    have hiso : (repSum r Gᶜ)ᶜ ≃g repJoin r G := by
      refine ⟨Equiv.refl _, fun {x y} ↦ ?_⟩
      rw [← compl_repJoin_eq_repSum_compl, compl_compl]
      rfl
    exact hiso.spectrumMultiset_eq
  rw [hcc, spectrumMultiset_repSum] at hspec
  have hGc_spec := spectrumMultiset_compl_eq_erase_map hreg
  have hdc_eq : (dc : ℝ) = (Fintype.card V : ℝ) - 1 - (d : ℝ) := by
    have hd_le : d ≤ Fintype.card V - 1 := isRegularOfDegree_le_card_sub_one hreg
    have hcard1 : 1 ≤ Fintype.card V := Fintype.card_pos
    simp only [dc, Nat.cast_sub hd_le, Nat.cast_sub hcard1, Nat.cast_one]
  have hcard_prod :
      ((Fintype.card (Fin r × V) : ℝ) - 1 - (dc : ℝ)) =
        ((r : ℝ) - 1) * (Fintype.card V : ℝ) + (d : ℝ) := by
    rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, hdc_eq]
    ring
  rw [hcard_prod] at hspec
  rw [hGc_spec, smul_add] at hspec
  have hmap_erase :
      (r • (G.spectrumMultiset.erase (d : ℝ)).map fun μ ↦ -1 - μ).map (fun μ ↦ -1 - μ) =
        r • G.spectrumMultiset.erase (d : ℝ) := by
    rw [Multiset.map_nsmul, Multiset.map_map]
    congr 1
    exact (Multiset.map_congr rfl fun μ _ ↦ by dsimp; ring).trans (Multiset.map_id _)
  have hmap_sing :
      (r • ({(Fintype.card V : ℝ) - 1 - (d : ℝ)} : Multiset ℝ)).map (fun μ ↦ -1 - μ) =
        r • {((d : ℝ) - (Fintype.card V : ℝ))} := by
    rw [Multiset.map_nsmul, Multiset.map_singleton]
    congr 2
    ring
  have hr_sub : r = (r - 1) + 1 := by omega
  have hr_split :
      r • ({((d : ℝ) - (Fintype.card V : ℝ))} : Multiset ℝ) =
        (r - 1) • {((d : ℝ) - (Fintype.card V : ℝ))} + {-1 - (dc : ℝ)} := by
    conv_lhs => rw [hr_sub, add_smul, one_smul]
    congr 1
    rw [hdc_eq]
    congr 1
    ring
  rw [Multiset.map_add, hmap_erase, hmap_sing, hr_split] at hspec
  have hspec' :
      (repJoin r G).spectrumMultiset + {-1 - (dc : ℝ)} =
        ({(((r : ℝ) - 1) * (Fintype.card V : ℝ) + (d : ℝ))} +
          (r - 1) • {((d : ℝ) - (Fintype.card V : ℝ))} +
          r • G.spectrumMultiset.erase (d : ℝ)) + {-1 - (dc : ℝ)} := by
    rw [hspec]
    ac_rfl
  exact add_right_cancel hspec'

end RepJoin

/-! ### 4. Component Decomposition and `SimpleGraph.subst` Disjoint-Sum Spectrum -/

section ComponentDecomposition

private def sumIsoSubstBotFinSucc (n : ℕ) {W : Fin (n + 1) → Type*}
    (H : ∀ i : Fin (n + 1), SimpleGraph (W i)) :
    ((⊥ : SimpleGraph (Fin n)).subst (fun i ↦ H i.castSucc)) ⊕g H (Fin.last n) ≃g
      (⊥ : SimpleGraph (Fin (n + 1))).subst H where
  toFun
    | .inl ⟨j, v⟩ => ⟨j.castSucc, v⟩
    | .inr v => ⟨Fin.last n, v⟩
  invFun p :=
    if h : p.1.val < n then
      .inl ⟨⟨p.1.val, h⟩, cast (congrArg W (Fin.ext rfl)) p.2⟩
    else
      .inr (cast (congrArg W (Fin.ext (by have := p.1.isLt; simp; omega))) p.2)
  left_inv q := by
    rcases q with ⟨⟨j, hj⟩, v⟩ | v
    · simp [hj]
    · simp
  right_inv p := by
    rcases p with ⟨⟨i, hi⟩, v⟩
    dsimp only
    split_ifs with h
    · rfl
    · have hi_eq : i = n := by omega
      subst hi_eq
      exact Sigma.ext (Fin.ext rfl) (by simp)
  map_rel_iff' {a b} := by
    rcases a with ⟨j₁, v₁⟩ | v₁ <;> rcases b with ⟨j₂, v₂⟩ | v₂
    · by_cases hj : j₁ = j₂
      · subst hj; simp [subst_adj_mk_same]
      · have hcast : j₁.castSucc ≠ j₂.castSucc := fun h ↦ hj (Fin.castSucc_inj.mp h)
        simp [subst_adj_mk_of_ne hj, subst_adj_mk_of_ne hcast]
    · have hne : j₁.castSucc ≠ Fin.last n := Fin.castSucc_ne_last j₁
      simp [subst_adj_mk_of_ne hne]
    · have hne : Fin.last n ≠ j₂.castSucc := (Fin.castSucc_ne_last j₂).symm
      dsimp only [Equiv.coe_fn_mk]
      refine ⟨fun hadj ↦ ?_, fun hadj ↦ ?_⟩
      · rw [subst_adj_mk_of_ne hne, bot_adj] at hadj
        exact hadj.elim
      · exact (SimpleGraph.not_adj_sum_inl_inr _ _ hadj.symm).elim
    · simp [subst_adj_mk_same]

private lemma charpoly_adjMatrix_subst_bot_fin (n : ℕ) {W : Fin n → Type*}
    [∀ i, Fintype (W i)] [∀ i, DecidableEq (W i)] (H : ∀ i : Fin n, SimpleGraph (W i))
    [∀ i, DecidableRel (H i).Adj] (R : Type*) [CommRing R] :
    (((⊥ : SimpleGraph (Fin n)).subst H).adjMatrix R).charpoly =
      ∏ i : Fin n, ((H i).adjMatrix R).charpoly := by
  induction n with
  | zero =>
    rw [Fin.prod_univ_zero]
    exact charpoly_adjMatrix_of_isEmpty _ R
  | succ n ih =>
    rw [← (sumIsoSubstBotFinSucc n H).charpoly_adjMatrix_eq R, charpoly_adjMatrix_sum, ih,
      Fin.prod_univ_castSucc]

/-- Characteristic polynomial of the disjoint union `(⊥ : SimpleGraph I).subst H` over any
commutative ring `R`: `∏ i : I, ((H i).adjMatrix R).charpoly`. -/
theorem charpoly_adjMatrix_subst_bot {I : Type*} [Fintype I] [DecidableEq I] {W : I → Type*}
    [∀ i, Fintype (W i)] [∀ i, DecidableEq (W i)] (H : ∀ i : I, SimpleGraph (W i))
    [∀ i, DecidableRel (H i).Adj] (R : Type*) [CommRing R] :
    (((⊥ : SimpleGraph I).subst H).adjMatrix R).charpoly =
      ∏ i : I, ((H i).adjMatrix R).charpoly := by
  let e : Fin (Fintype.card I) ≃ I := (Fintype.equivFin I).symm
  let iso : (⊥ : SimpleGraph (Fin (Fintype.card I))).subst (fun j ↦ H (e j)) ≃g
      (⊥ : SimpleGraph I).subst H :=
    { toFun := fun ⟨j, v⟩ ↦ ⟨e j, v⟩
      invFun := fun ⟨i, v⟩ ↦ ⟨e.symm i, cast (congrArg W (e.apply_symm_apply i).symm) v⟩
      left_inv := fun ⟨j, v⟩ ↦ by simp
      right_inv := fun ⟨i, v⟩ ↦ by
        have heq : e (e.symm i) = i := e.apply_symm_apply i
        simp [heq]
      map_rel_iff' := by
        rintro ⟨j₁, v₁⟩ ⟨j₂, v₂⟩
        by_cases hj : j₁ = j₂
        · subst hj; simp [subst_adj]
        · simp [subst_adj, hj, e.injective.ne hj] }
  rw [← iso.charpoly_adjMatrix_eq R, charpoly_adjMatrix_subst_bot_fin]
  exact Fintype.prod_equiv e _ _ fun _ ↦ rfl

/-- Real spectrum multiset of the disjoint union `(⊥ : SimpleGraph I).subst H`:
`∑ i : I, (H i).spectrumMultiset`. -/
theorem spectrumMultiset_subst_bot {I : Type*} [Fintype I] [DecidableEq I] {W : I → Type*}
    [∀ i, Fintype (W i)] [∀ i, DecidableEq (W i)] (H : ∀ i : I, SimpleGraph (W i))
    [∀ i, DecidableRel (H i).Adj] :
    ((⊥ : SimpleGraph I).subst H).spectrumMultiset = ∑ i : I, (H i).spectrumMultiset := by
  rw [spectrumMultiset_def, charpoly_adjMatrix_subst_bot H ℝ]
  have hprod : ∀ s : Finset I,
      (∏ i ∈ s, ((H i).adjMatrix ℝ).charpoly).roots = ∑ i ∈ s, (H i).spectrumMultiset := by
    intro s
    induction s using Finset.induction with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, Polynomial.roots_mul, ih,
        spectrumMultiset_def]
      exact mul_ne_zero (Matrix.charpoly_monic _).ne_zero
        (Finset.prod_ne_zero_iff.mpr fun i _ ↦ (Matrix.charpoly_monic _).ne_zero)
  exact hprod Finset.univ

/-- Graph isomorphism decomposing any simple graph `G` into the disjoint union of the subgraphs
induced on its connected components. -/
def isoSubstBotConnectedComponent {V : Type*} (G : SimpleGraph V) :
    G ≃g (⊥ : SimpleGraph G.ConnectedComponent).subst (fun c ↦ G.induce c.supp) where
  toFun v := ⟨G.connectedComponentMk v, ⟨v, rfl⟩⟩
  invFun p := p.2.1
  left_inv _ := rfl
  right_inv p := by
    rcases p with ⟨c, ⟨v, hv⟩⟩
    cases hv
    rfl
  map_rel_iff' {u v} := by
    dsimp only [Equiv.coe_fn_mk]
    by_cases h : G.connectedComponentMk u = G.connectedComponentMk v
    · rw [subst_adj]
      have hcast : ∀ {c₁ c₂ : G.ConnectedComponent} (p : c₁ = c₂) {w : V} (hw : w ∈ c₂.supp),
          ((p ▸ (⟨w, hw⟩ : c₂.supp) : c₁.supp) : V) = w := by
        intro c₁ c₂ p w hw
        cases p
        rfl
      refine ⟨?_, ?_⟩
      · rintro (⟨p, hadj⟩ | ⟨hne, _⟩)
        · dsimp only at p hadj
          change G.Adj u ((p ▸ (⟨v, rfl⟩ : (G.connectedComponentMk v).supp) :
            (G.connectedComponentMk u).supp) : V) at hadj
          rwa [hcast p rfl] at hadj
        · exact absurd h hne
      · intro hadj
        refine Or.inl ⟨h, ?_⟩
        change G.Adj u ((h ▸ (⟨v, rfl⟩ : (G.connectedComponentMk v).supp) :
          (G.connectedComponentMk u).supp) : V)
        rwa [hcast h rfl]
    · rw [subst_adj_mk_of_ne h, bot_adj, false_iff]
      exact fun hadj ↦ h (ConnectedComponent.sound (Adj.reachable hadj))

/-- Real spectrum multiset of any finite simple graph equals the sum of the spectrum multisets of
its connected components. -/
theorem spectrumMultiset_eq_sum_connectedComponent {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.spectrumMultiset =
      ∑ c : G.ConnectedComponent,
        (by
          let _ := Classical.decEq V
          let _ := Classical.decEq G.ConnectedComponent
          exact (G.induce c.supp).spectrumMultiset) := by
  classical
  rw [(isoSubstBotConnectedComponent G).spectrumMultiset_eq, spectrumMultiset_subst_bot]
  exact Finset.sum_congr rfl fun c _ ↦ by congr!

/-- Each connected component `G.induce c.supp` of a `k`-regular graph is `k`-regular. -/
theorem isRegularOfDegree_induce_connectedComponent {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} (hreg : G.IsRegularOfDegree k)
    (c : G.ConnectedComponent) :
    (G.induce c.supp).IsRegularOfDegree k := by
  classical
  intro ⟨u, hu⟩
  rw [← card_neighborFinset_eq_degree, ← hreg u, ← card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun x _ ↦ x.1) ?_ ?_ ?_
  · intro x hx
    simpa [mem_neighborFinset] using hx
  · intro _ _ _ _ h
    exact Subtype.ext h
  · intro v hv
    rw [mem_neighborFinset] at hv
    have hv_supp : v ∈ c.supp := by
      have hmk : G.connectedComponentMk v = c := by
        calc G.connectedComponentMk v = G.connectedComponentMk u :=
              ConnectedComponent.sound (Adj.reachable (G.adj_symm hv))
          _ = c := hu
      exact hmk
    exact ⟨⟨v, hv_supp⟩, by simp [mem_neighborFinset, hv], rfl⟩

/-- Every connected component `G.induce c.supp` is connected. -/
theorem connected_induce_connectedComponent {V : Type*} (G : SimpleGraph V)
    (c : G.ConnectedComponent) :
    (G.induce c.supp).Connected := by
  obtain ⟨v₀, rfl⟩ := c.exists_rep
  refine { preconnected := fun ⟨u, hu⟩ ⟨v, hv⟩ ↦ ?_, nonempty := ⟨⟨v₀, rfl⟩⟩ }
  refine (ConnectedComponent.exact (hu.trans hv.symm)).elim fun w ↦ ?_
  induction w with
  | nil => exact Reachable.refl _
  | @cons a b d hab w ih =>
    have hb : b ∈ (G.connectedComponentMk v₀).supp := by
      calc G.connectedComponentMk b = G.connectedComponentMk a :=
            ConnectedComponent.sound (Adj.reachable (G.adj_symm hab))
        _ = G.connectedComponentMk v₀ := hu
    exact (Adj.reachable (show (G.induce (G.connectedComponentMk v₀).supp).Adj ⟨a, hu⟩ ⟨b, hb⟩
      from hab)).trans (ih hb hv)

end ComponentDecomposition

/-! ### 5. Independent Sets -/

section IndepSet

/-- Convenience characterization of Mathlib's `SimpleGraph.IsIndepSet`: a set `s` is independent
if and only if no two vertices in `s` are adjacent. -/
theorem isIndepSet_iff_forall_not_adj {V : Type*} (G : SimpleGraph V) (s : Set V) :
    G.IsIndepSet s ↔ ∀ ⦃u v : V⦄, u ∈ s → v ∈ s → ¬ G.Adj u v := by
  refine ⟨fun hs u v hu hv hadj ↦ hs hu hv hadj.ne hadj, fun h u hu v hv _ ↦ h hu hv⟩

/-- Graph isomorphisms transport `SimpleGraph.IsIndepSet`. -/
theorem iso_isIndepSet_image_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (s : Set V) :
    H.IsIndepSet (e '' s) ↔ G.IsIndepSet s := by
  simp only [isIndepSet_iff_forall_not_adj, Set.mem_image, forall_exists_index, and_imp]
  refine ⟨fun h u v hu hv ↦ ?_, fun h x y u hu hux v hv hvy ↦ ?_⟩
  · simpa [e.map_adj_iff] using h u hu rfl v hv rfl
  · subst hux hvy
    simpa [e.map_adj_iff] using h hu hv

end IndepSet

end Papers.arxiv_2609_25957
