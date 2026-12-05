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

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Papers.arxiv_2609_25957.GraphOps

/-!
# The Integral Graph Family `XGraph h r` ($X_{h,r}$): Structure and Spectrum

This module formalizes the core structural and spectral results of Section 4 of
`arXiv:2609.25957` inside `namespace Papers.arxiv_2609_25957`:

1. **The graph family `XGraph h r`** ($X_{h,r} = \overline{K}_{h-1} \vee \bigvee_{i=1}^r
   \frac{h}{2} K_2$ on `XVertex h r`): adjacency characterization, decidability, and vertex count
   `(r + 1) * h - 1`.
2. **Basic structural properties**: connectedness, `r * h`-regularity,
   edge count, complement isomorphism with $K_{h-1} \dot\cup r(K_h - \frac{h}{2} K_2)$, and the
   special isomorphism $X_{2,r} \cong K_{2r+1}$.
3. **Cocktail party spectrum (`\label{cocktail_lemma}` and `h = 2` Note)**: exact spectrum
   multiset and integrality of `SimpleGraph.cocktailPartyGraph m`.
4. **Adjacency spectrum and integrality of `XGraph h r`**: exact
   spectrum multiset $\{[rh]^1, [1-h]^r, [1]^{r(h/2 - 1)}, [0]^{h-2}, [-1]^{rh/2}\}$,
   specialization at $h = 2$, and proof that every `XGraph h r` is integral.
5. **Independence number**: proof that `(XGraph h r).indepNum = h - 1`.

## Main declarations

- `Papers.arxiv_2609_25957.XVertex`, `XGraph`, `XGraph_def`, `XGraph_adj`,
  `instDecidableRelXGraphAdj`, `card_XVertex`.
- `Papers.arxiv_2609_25957.connected_join`, `connected_XGraph`,
  `isRegularOfDegree_XGraph`, `two_mul_card_edgeFinset_XGraph`, `card_edgeFinset_XGraph`,
  `xGraphComplIso`, `xGraphTwoIsoTop`.
- `Papers.arxiv_2609_25957.cocktailPartyGraph_spectrumMultiset`,
  `cocktailPartyGraph_one_spectrumMultiset`, `isIntegralGraph_cocktailPartyGraph`.
- `Papers.arxiv_2609_25957.spectrumMultiset_sum`, `spectrumMultiset_top_fin`,
  `xGraph_spectrumMultiset`, `xGraph_two_spectrumMultiset`, `isIntegralGraph_XGraph`.
- `Papers.arxiv_2609_25957.xGraph_left_isIndepSet`, `xGraph_exists_isIndepSet_card`,
  `xGraph_indepSet_card_le`, `xGraph_indepNum_eq`.

## Source correspondence

`Integral_graph.tex`, Section 4 (lines 237–347) and Appendix
independence number invariant (line 1112):
- Definition `\label{infinite_graph_family}` (lines 241–250): `XVertex`, `XGraph`.
- Lemma `\label{X_h_r_basic}` (lines 253–256): `card_XVertex`, `connected_XGraph`,
  `isRegularOfDegree_XGraph`, `two_mul_card_edgeFinset_XGraph`, `xGraphComplIso`.
- Lemma `\label{cocktail_lemma}` (lines 272–275) & Note (lines 300–302):
  `cocktailPartyGraph_spectrumMultiset`, `cocktailPartyGraph_one_spectrumMultiset`,
  `isIntegralGraph_cocktailPartyGraph`.
- Theorem `\label{Xhr_spectrum}` (lines 306–312) & $h=2$ remark (line 346):
  `xGraph_spectrumMultiset`, `xGraph_two_spectrumMultiset`, `isIntegralGraph_XGraph`,
  `xGraphTwoIsoTop`.
- Independence number $\alpha(X_{h,r}) = h - 1$ (Appendix lines 1064, 1112):
  `xGraph_indepSet_card_le`, `xGraph_indepNum_eq`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_25957

open SimpleGraph
open scoped Matrix Polynomial

/-! ### 1. Definition and Basic Invariants of `XGraph h r` -/

section BasicStructure

/-- Canonical vertex type of $X_{h,r}$: the disjoint sum of `Fin (h - 1)` (the independent part
$\overline{K}_{h-1}$) and `Fin r × (Fin (h / 2) × Fin 2)` ($r$ copies of $\frac{h}{2} K_2$). -/
abbrev XVertex (h r : ℕ) : Type := Fin (h - 1) ⊕ (Fin r × (Fin (h / 2) × Fin 2))

/-- The regular integral graph family
$X_{h,r} = \overline{K}_{h-1} \vee \left( \bigvee_{i=1}^r \left(\frac{h}{2}\right) K_2 \right)$
(Definition `\label{infinite_graph_family}`). -/
def XGraph (h r : ℕ) : SimpleGraph (XVertex h r) :=
  (⊥ : SimpleGraph (Fin (h - 1))).join (repJoin r (perfectMatchingGraph (h / 2)))

/-- Definitional expansion of `XGraph`. -/
theorem XGraph_def (h r : ℕ) :
    XGraph h r =
      (⊥ : SimpleGraph (Fin (h - 1))).join (repJoin r (perfectMatchingGraph (h / 2))) :=
  rfl

/-- Explicit adjacency characterization in `XGraph h r`. -/
@[simp, grind =]
theorem XGraph_adj (h r : ℕ) (x y : XVertex h r) :
    (XGraph h r).Adj x y ↔
      match x, y with
      | .inl _, .inl _ => False
      | .inl _, .inr _ => True
      | .inr _, .inl _ => True
      | .inr p, .inr q =>
          (p.1 = q.1 ∧ p.2.1 = q.2.1 ∧ p.2.2 ≠ q.2.2) ∨ p.1 ≠ q.1 := by
  cases x <;> cases y <;> simp [XGraph_def]

/-- Decidability of adjacency in `XGraph h r`. -/
instance instDecidableRelXGraphAdj (h r : ℕ) : DecidableRel (XGraph h r).Adj := by
  dsimp only [XGraph]
  infer_instance

/-- For even `h ≥ 2`, `XGraph h r` has `(r + 1) * h - 1` vertices. -/
theorem card_XVertex {h r : ℕ} (hh : 2 ≤ h) (he : Even h) :
    Fintype.card (XVertex h r) = (r + 1) * h - 1 := by
  obtain ⟨m, rfl⟩ := he
  have h2m : (m + m) / 2 = m := by omega
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, h2m]
  rw [show m * 2 = m + m by ring, show (r + 1) * (m + m) = (m + m) + r * (m + m) by ring]
  omega

/-- The complete join of any two graphs on nonempty vertex types is connected. -/
theorem connected_join {V W : Type*} [Nonempty V] [Nonempty W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    (G.join H).Connected := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  obtain ⟨w₀⟩ := ‹Nonempty W›
  refine { preconnected := fun x y ↦ ?_, nonempty := ⟨Sum.inl v₀⟩ }
  rcases x with u₁ | u₂ <;> rcases y with v₁ | v₂
  · exact ⟨Walk.cons (join_adj_inl_inr u₁ w₀) (Walk.cons (join_adj_inr_inl w₀ v₁) Walk.nil)⟩
  · exact ⟨Walk.cons (join_adj_inl_inr u₁ v₂) Walk.nil⟩
  · exact ⟨Walk.cons (join_adj_inr_inl u₂ v₁) Walk.nil⟩
  · exact ⟨Walk.cons (join_adj_inr_inl u₂ v₀) (Walk.cons (join_adj_inl_inr v₀ v₂) Walk.nil)⟩

/-- Lemma `\label{X_h_r_basic}` (connectedness): for even `h ≥ 2` and `r ≥ 1`, `XGraph h r` is
connected. -/
theorem connected_XGraph {h r : ℕ} (hh : 2 ≤ h) (he : Even h) (hr : 1 ≤ r) :
    (XGraph h r).Connected := by
  have : Nonempty (Fin (h - 1)) := Fin.pos_iff_nonempty.mp (by omega)
  have hm : 0 < h / 2 := by obtain ⟨m, rfl⟩ := he; omega
  have : Nonempty (Fin r × (Fin (h / 2) × Fin 2)) :=
    ⟨(⟨0, hr⟩, (⟨0, hm⟩, 0))⟩
  exact connected_join _ _

/-- Lemma `\label{X_h_r_basic}` (regularity): for even `h` and `r ≥ 1`, `XGraph h r` is
`(r * h)`-regular. -/
theorem isRegularOfDegree_XGraph {h r : ℕ} (he : Even h) (hr : 1 ≤ r) :
    (XGraph h r).IsRegularOfDegree (r * h) := by
  obtain ⟨m, rfl⟩ := he
  have h2m : (m + m) / 2 = m := by omega
  have hrep : (repJoin r (perfectMatchingGraph ((m + m) / 2))).IsRegularOfDegree
      ((r - 1) * (m + m) + 1) := by
    have h1 := isRegularOfDegree_repJoin r (isRegularOfDegree_perfectMatchingGraph ((m + m) / 2))
    simpa [Fintype.card_prod, Fintype.card_fin, h2m, show m * 2 = m + m by omega] using h1
  intro v
  rw [← card_neighborFinset_eq_degree]
  rcases v with u | p
  · have hnb : (XGraph (m + m) r).neighborFinset (Sum.inl u) =
        Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩ := by
      ext y
      rcases y with u' | q <;> simp [mem_neighborFinset]
    rw [hnb, Finset.card_map, Finset.card_univ, Fintype.card_prod, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, h2m, show m * 2 = m + m by ring]
  · have hpart : (XGraph (m + m) r).neighborFinset (Sum.inr p) =
        Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩ ∪
          ((repJoin r (perfectMatchingGraph ((m + m) / 2))).neighborFinset p).map
            ⟨Sum.inr, Sum.inr_injective⟩ := by
      ext y
      simp only [mem_neighborFinset, Finset.mem_union, Finset.mem_map,
        Function.Embedding.coeFn_mk]
      rcases y with u' | q
      · simp
      · simp [XGraph_def, repJoin_adj, perfectMatchingGraph_adj]
    have hdisj :
        Disjoint (Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩ : Finset (XVertex (m + m) r))
          (((repJoin r (perfectMatchingGraph ((m + m) / 2))).neighborFinset p).map
            ⟨Sum.inr, Sum.inr_injective⟩) := by
      rw [Finset.disjoint_left]
      intro y hy1 hy2
      simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hy1 hy2
      rcases hy1 with ⟨_, _, rfl⟩
      rcases hy2 with ⟨_, _, h⟩
      exact nomatch h
    rw [hpart, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map,
      Finset.card_univ, Fintype.card_fin, card_neighborFinset_eq_degree, hrep p]
    have hm1 : 1 ≤ m := by
      by_contra h0
      have hm0 : m = 0 := by omega
      subst hm0
      exact Fin.elim0 p.2.1
    calc
      m + m - 1 + ((r - 1) * (m + m) + 1)
          = (r - 1) * (m + m) + (m + m) := by omega
      _ = r * (m + m) := by
          obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
          simp [Nat.succ_mul]

/-- Handshaking edge-count identity `2 * |E(X_{h,r})| = r * h * ((r + 1) * h - 1)`. -/
theorem two_mul_card_edgeFinset_XGraph {h r : ℕ} (hh : 2 ≤ h) (he : Even h) (hr : 1 ≤ r) :
    2 * (XGraph h r).edgeFinset.card = r * h * ((r + 1) * h - 1) := by
  have hsum := sum_degrees_eq_twice_card_edges (XGraph h r)
  have hdeg : ∀ v : XVertex h r, (XGraph h r).degree v = r * h := isRegularOfDegree_XGraph he hr
  simp only [hdeg, Finset.sum_const, Finset.card_univ, smul_eq_mul, card_XVertex hh he] at hsum
  rw [← hsum, mul_comm]

/-- Exact edge count `|E(X_{h,r})| = r * h * ((r + 1) * h - 1) / 2`. -/
theorem card_edgeFinset_XGraph {h r : ℕ} (hh : 2 ≤ h) (he : Even h) (hr : 1 ≤ r) :
    (XGraph h r).edgeFinset.card = r * h * ((r + 1) * h - 1) / 2 := by
  rw [← two_mul_card_edgeFinset_XGraph hh he hr, Nat.mul_div_right _ (by decide)]

/-- Lemma `\label{X_h_r_basic}` (complement decomposition):
`(XGraph h r)ᶜ ≃g (⊤ : SimpleGraph (Fin (h - 1))) ⊕g repSum r (cocktailPartyGraph (h / 2))`. -/
def xGraphComplIso (h r : ℕ) :
    (XGraph h r)ᶜ ≃g
      (⊤ : SimpleGraph (Fin (h - 1))) ⊕g repSum r (cocktailPartyGraph (h / 2)) where
  toEquiv := Equiv.sumCongr (Equiv.refl _)
    ((Equiv.refl _).prodCongr (perfectMatchingGraphComplIsoCocktailParty (h / 2)).toEquiv)
  map_rel_iff' {a b} := by
    have hcp : ∀ u v : Fin (h / 2) × Fin 2,
        (cocktailPartyGraph (h / 2)).Adj
          (perfectMatchingGraphComplIsoCocktailParty (h / 2) u)
          (perfectMatchingGraphComplIsoCocktailParty (h / 2) v) ↔
          (perfectMatchingGraph (h / 2))ᶜ.Adj u v :=
      fun u v ↦ (perfectMatchingGraphComplIsoCocktailParty (h / 2)).map_rel_iff
    rcases a with u₁ | ⟨i₁, x₁⟩ <;> rcases b with u₂ | ⟨i₂, x₂⟩
    · simp [XGraph_def]
    · simp [XGraph_def]
    · simp [XGraph_def]
    · have hlhs :
          ((⊤ : SimpleGraph (Fin (h - 1))) ⊕g repSum r (cocktailPartyGraph (h / 2))).Adj
            (Sum.inr (i₁, perfectMatchingGraphComplIsoCocktailParty (h / 2) x₁))
            (Sum.inr (i₂, perfectMatchingGraphComplIsoCocktailParty (h / 2) x₂)) ↔
              i₁ = i₂ ∧ (perfectMatchingGraph (h / 2))ᶜ.Adj x₁ x₂ := by
        rw [sum_adj_inr, repSum_adj, hcp]
      change (((⊤ : SimpleGraph (Fin (h - 1))) ⊕g repSum r (cocktailPartyGraph (h / 2))).Adj
        (Sum.inr (i₁, perfectMatchingGraphComplIsoCocktailParty (h / 2) x₁))
        (Sum.inr (i₂, perfectMatchingGraphComplIsoCocktailParty (h / 2) x₂))) ↔
          (XGraph h r)ᶜ.Adj (.inr (i₁, x₁)) (.inr (i₂, x₂))
      rw [hlhs, compl_adj, compl_adj]
      by_cases hi : i₁ = i₂
      · subst hi
        simp [XGraph_adj, perfectMatchingGraph_adj]
      · simp [XGraph_adj, hi]

/-- At `h = 2`, `XGraph 2 r` is isomorphic to the complete graph on `2 * r + 1` vertices
(`K_{2r+1}`). -/
def xGraphTwoIsoTop (r : ℕ) : XGraph 2 r ≃g (⊤ : SimpleGraph (Fin (2 * r + 1))) where
  toFun
    | .inl _ => ⟨0, by omega⟩
    | .inr (i, _, a) => ⟨1 + 2 * i.val + a.val, by omega⟩
  invFun k :=
    if hk : k.val = 0 then .inl ⟨0, by omega⟩
    else .inr (⟨(k.val - 1) / 2, by omega⟩, (⟨0, by omega⟩, ⟨(k.val - 1) % 2, by omega⟩))
  left_inv x := by
    rcases x with ⟨u, hu⟩ | ⟨⟨i, hi⟩, ⟨k, hk⟩, a⟩
    · have hu0 : u = 0 := by omega
      subst hu0
      rfl
    · have hk0 : k = 0 := by omega
      subst hk0
      fin_cases a
      · simp only [add_zero, Nat.add_eq_zero_iff, one_ne_zero, false_and, ↓reduceDIte]
        exact congrArg Sum.inr (Prod.ext (Fin.ext (by dsimp only; omega))
          (Prod.ext (Fin.ext rfl) (Fin.ext (by simp))))
      · simp only [Nat.add_eq_zero_iff, one_ne_zero, false_and, ↓reduceDIte]
        exact congrArg Sum.inr (Prod.ext (Fin.ext (by dsimp only; omega))
          (Prod.ext (Fin.ext rfl) (Fin.ext (by simp))))
  right_inv k := by
    rcases k with ⟨v, hv⟩
    dsimp only
    split_ifs with hv0
    · exact Fin.ext hv0.symm
    · exact Fin.ext (by dsimp only; omega)
  map_rel_iff' {a b} := by
    dsimp only [Equiv.coe_fn_mk]
    rcases a with ⟨u₁, hu₁⟩ | ⟨⟨i₁, hi₁⟩, ⟨k₁, hk₁⟩, a₁⟩ <;>
      rcases b with ⟨u₂, hu₂⟩ | ⟨⟨i₂, hi₂⟩, ⟨k₂, hk₂⟩, a₂⟩
    · have : u₁ = u₂ := by omega
      subst this
      simp
    · rw [top_adj, ne_eq, Fin.ext_iff, XGraph_adj, iff_true]
      dsimp only
      intro h
      omega
    · rw [top_adj, ne_eq, Fin.ext_iff, XGraph_adj, iff_true]
      dsimp only
      intro h
      omega
    · have h1 : k₁ = 0 := by omega
      have h2 : k₂ = 0 := by omega
      subst h1 h2
      by_cases hi : i₁ = i₂
      · subst hi
        fin_cases a₁ <;> fin_cases a₂ <;> simp [Fin.ext_iff]
      · rw [top_adj, ne_eq, Fin.ext_iff, XGraph_adj]
        dsimp only
        have ha1 : a₁.val < 2 := a₁.isLt
        have ha2 : a₂.val < 2 := a₂.isLt
        have hne : i₁ ≠ i₂ := by omega
        constructor <;> intro _
        · exact Or.inr (Fin.ne_of_val_ne hne)
        · omega

end BasicStructure

/-! ### 2. Cocktail Party Spectrum and Adjacency Spectrum of `XGraph h r` -/

section Spectrum

/-- Spectrum multiset of a disjoint sum `G ⊕g H` equals `G.spectrumMultiset + H.spectrumMultiset`.
-/
theorem spectrumMultiset_sum {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel G.Adj] [DecidableRel H.Adj] :
    (G ⊕g H).spectrumMultiset = G.spectrumMultiset + H.spectrumMultiset := by
  rw [spectrumMultiset_def, charpoly_adjMatrix_sum, Polynomial.roots_mul,
    ← spectrumMultiset_def, ← spectrumMultiset_def]
  exact mul_ne_zero (Matrix.charpoly_monic _).ne_zero (Matrix.charpoly_monic _).ne_zero

/-- Spectrum multiset of the complete graph `(⊤ : SimpleGraph (Fin k))` for `k ≥ 1`. -/
theorem spectrumMultiset_top_fin {k : ℕ} (hk : 1 ≤ k) :
    (⊤ : SimpleGraph (Fin k)).spectrumMultiset =
      {((k - 1 : ℕ) : ℝ)} + Multiset.replicate (k - 1) (-1 : ℝ) := by
  let _ : Nonempty (Fin k) := Fin.pos_iff_nonempty.mp hk
  rw [spectrumMultiset_def, charpoly_adjMatrix_top (V := Fin k) ℝ, Fintype.card_fin]
  have hfac : (Polynomial.X + 1 : ℝ[X]) = Polynomial.X - Polynomial.C (-1 : ℝ) := by
    simp only [map_neg, map_one]; ring
  have hcast : ((k - 1 : ℕ) : ℝ[X]) = Polynomial.C ((k - 1 : ℕ) : ℝ) := by simp
  rw [hfac, hcast, Polynomial.roots_mul, Polynomial.roots_X_sub_C, Polynomial.roots_pow,
    Polynomial.roots_X_sub_C, Multiset.nsmul_singleton]
  exact mul_ne_zero (Polynomial.X_sub_C_ne_zero _)
    (pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _))

/-- Lemma `\label{cocktail_lemma}`: for `m ≥ 1` (`m = h / 2`), the cocktail party graph
`cocktailPartyGraph m` ($K_{2m} - m K_2$) has spectrum multiset
`{[2m - 2]^1, [0]^m, [-2]^(m - 1)}`. -/
theorem cocktailPartyGraph_spectrumMultiset {m : ℕ} (hm : 1 ≤ m) :
    (cocktailPartyGraph m).spectrumMultiset =
      {(2 * (m : ℝ) - 2)} + Multiset.replicate m (0 : ℝ) +
        Multiset.replicate (m - 1) (-2 : ℝ) := by
  let _ : Nonempty (Fin m × Fin 2) := ⟨(⟨0, hm⟩, 0)⟩
  rw [← (perfectMatchingGraphComplIsoCocktailParty m).spectrumMultiset_eq,
    spectrumMultiset_compl_eq_erase_map (isRegularOfDegree_perfectMatchingGraph m),
    perfectMatchingGraph_spectrumMultiset]
  have hrep1 : Multiset.replicate m (1 : ℝ) = (1 : ℝ) ::ₘ Multiset.replicate (m - 1) (1 : ℝ) := by
    rw [← Multiset.singleton_add, ← Multiset.replicate_one, ← Multiset.replicate_add,
      show 1 + (m - 1) = m by omega]
  have herase :
      (Multiset.replicate m (1 : ℝ) + Multiset.replicate m (-1 : ℝ)).erase ((1 : ℕ) : ℝ) =
        Multiset.replicate (m - 1) (1 : ℝ) + Multiset.replicate m (-1 : ℝ) := by
    rw [hrep1, Multiset.cons_add, Nat.cast_one, Multiset.erase_cons_head]
  have hmap1 : (Multiset.replicate (m - 1) (1 : ℝ)).map (fun μ ↦ -1 - μ) =
      Multiset.replicate (m - 1) (-2 : ℝ) := by
    rw [Multiset.map_replicate]
    congr 1
    ring
  have hmap2 : (Multiset.replicate m (-1 : ℝ)).map (fun μ ↦ -1 - μ) =
      Multiset.replicate m (0 : ℝ) := by
    rw [Multiset.map_replicate]
    congr 1
    ring
  have htop : (Fintype.card (Fin m × Fin 2) : ℝ) - 1 - (1 : ℕ) = 2 * (m : ℝ) - 2 := by
    simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    ring
  rw [herase, Multiset.map_add, hmap1, hmap2, htop]
  ac_rfl

/-- `h = 2` Note (`m = 1`): `cocktailPartyGraph 1` has spectrum `{[0]^2}`. -/
theorem cocktailPartyGraph_one_spectrumMultiset :
    (cocktailPartyGraph 1).spectrumMultiset = Multiset.replicate 2 (0 : ℝ) := by
  rw [cocktailPartyGraph_spectrumMultiset (by decide)]
  norm_num

/-- Lemma `\label{cocktail_lemma}` (integrality): `cocktailPartyGraph m` is integral for every
`m : ℕ`. -/
theorem isIntegralGraph_cocktailPartyGraph (m : ℕ) :
    IsIntegralGraph (cocktailPartyGraph m) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · intro μ hμ
    have hempty : (cocktailPartyGraph 0).spectrumMultiset = 0 := by
      simp [spectrumMultiset_def]
    rw [hempty] at hμ
    exact absurd hμ (Multiset.notMem_zero _)
  · intro μ hμ
    rw [cocktailPartyGraph_spectrumMultiset hm, Multiset.mem_add, Multiset.mem_add,
      Multiset.mem_singleton, Multiset.mem_replicate, Multiset.mem_replicate] at hμ
    rcases hμ with (rfl | ⟨_, rfl⟩) | ⟨_, rfl⟩
    · exact ⟨2 * (m : ℤ) - 2, by push_cast; ring⟩
    · exact ⟨0, by simp⟩
    · exact ⟨-2, by simp⟩

private lemma nsmul_replicate_eq {α : Type*} (r k : ℕ) (x : α) :
    r • Multiset.replicate k x = Multiset.replicate (r * k) x := by
  induction r with
  | zero => simp
  | succ r ih => rw [add_nsmul, one_nsmul, ih, ← Multiset.replicate_add, Nat.succ_mul]

/-- Theorem `\label{Xhr_spectrum}`: for even `h ≥ 2` and `r ≥ 1`, `XGraph h r` has exact spectrum
multiset `{[rh]^1, [1 - h]^r, [1]^{r(h/2 - 1)}, [0]^{h - 2}, [-1]^{rh/2}}`. -/
theorem xGraph_spectrumMultiset {h r : ℕ} (hh : 2 ≤ h) (he : Even h) (hr : 1 ≤ r) :
    (XGraph h r).spectrumMultiset =
      {((r * h : ℕ) : ℝ)} + Multiset.replicate r (1 - (h : ℝ)) +
        Multiset.replicate (r * (h / 2 - 1)) (1 : ℝ) +
        Multiset.replicate (h - 2) (0 : ℝ) +
        Multiset.replicate (r * h / 2) (-1 : ℝ) := by
  classical
  let _ : Nonempty (XVertex h r) := ⟨Sum.inl ⟨0, by omega⟩⟩
  have hm_pos : 1 ≤ h / 2 := by obtain ⟨m, rfl⟩ := he; omega
  have htwo_mul : 2 * ((h / 2 : ℕ) : ℝ) = (h : ℝ) := by
    obtain ⟨m, rfl⟩ := he
    have h2m : (m + m) / 2 = m := by omega
    rw [h2m]
    push_cast
    ring
  have hdeg_c := (isRegularOfDegree_XGraph he hr).compl
  have hcard := card_XVertex (r := r) hh he
  have hsub : Fintype.card (XVertex h r) - 1 - r * h = h - 2 := by
    rw [hcard]
    obtain ⟨m, rfl⟩ := he
    have h1 : (r + 1) * (m + m) = r * (m + m) + (m + m) := by ring
    omega
  rw [hsub] at hdeg_c
  have hcomp_eq := spectrumMultiset_compl_eq_erase_map hdeg_c
  have hcc_iso : (XGraph h r)ᶜᶜ ≃g XGraph h r :=
    { toEquiv := Equiv.refl _
      map_rel_iff' := fun {x y} ↦ by rw [compl_compl]; rfl }
  have hcomp_eq' :
      (XGraph h r).spectrumMultiset =
        ((XGraph h r)ᶜ.spectrumMultiset.erase ((h - 2 : ℕ) : ℝ)).map (fun μ ↦ -1 - μ) +
          {((Fintype.card (XVertex h r) : ℝ) - 1 - ((h - 2 : ℕ) : ℝ))} := by
    rw [← hcomp_eq]
    convert hcc_iso.symm.spectrumMultiset_eq
  have hXc_spec :
      (XGraph h r)ᶜ.spectrumMultiset =
        ((h - 2 : ℕ) : ℝ) ::ₘ
          (Multiset.replicate (h - 2) (-1 : ℝ) +
            (Multiset.replicate r ((h - 2 : ℕ) : ℝ) +
              Multiset.replicate (r * (h / 2)) (0 : ℝ) +
              Multiset.replicate (r * (h / 2 - 1)) (-2 : ℝ))) := by
    rw [(xGraphComplIso h r).spectrumMultiset_eq, spectrumMultiset_sum,
      spectrumMultiset_top_fin (by omega : 1 ≤ h - 1), spectrumMultiset_repSum,
      cocktailPartyGraph_spectrumMultiset hm_pos]
    have hsub1 : h - 1 - 1 = h - 2 := by omega
    have htop_c : 2 * ((h / 2 : ℕ) : ℝ) - 2 = ((h - 2 : ℕ) : ℝ) := by
      rw [htwo_mul, Nat.cast_sub hh, Nat.cast_ofNat]
    rw [hsub1, htop_c, smul_add, smul_add, Multiset.nsmul_singleton, nsmul_replicate_eq,
      nsmul_replicate_eq, Multiset.singleton_add, Multiset.cons_add]
  have hXc_spec' :
      (XGraph h r)ᶜ.spectrumMultiset.erase ((h - 2 : ℕ) : ℝ) =
        Multiset.replicate (h - 2) (-1 : ℝ) +
          (Multiset.replicate r ((h - 2 : ℕ) : ℝ) +
            Multiset.replicate (r * (h / 2)) (0 : ℝ) +
            Multiset.replicate (r * (h / 2 - 1)) (-2 : ℝ)) := by
    convert congrArg (fun M : Multiset ℝ ↦ M.erase ((h - 2 : ℕ) : ℝ)) hXc_spec
    exact (Multiset.erase_cons_head _ _).symm
  rw [hXc_spec'] at hcomp_eq'
  have hmap_all :
      (Multiset.replicate (h - 2) (-1 : ℝ) +
        (Multiset.replicate r ((h - 2 : ℕ) : ℝ) +
          Multiset.replicate (r * (h / 2)) (0 : ℝ) +
          Multiset.replicate (r * (h / 2 - 1)) (-2 : ℝ))).map (fun μ ↦ -1 - μ) =
        Multiset.replicate (h - 2) (0 : ℝ) +
          (Multiset.replicate r (1 - (h : ℝ)) +
            Multiset.replicate (r * (h / 2)) (-1 : ℝ) +
            Multiset.replicate (r * (h / 2 - 1)) (1 : ℝ)) := by
    simp only [Multiset.map_add, Multiset.map_replicate]
    congr 1
    · congr 1; ring
    · congr 1
      · congr 1
        · congr 1
          rw [Nat.cast_sub hh, Nat.cast_ofNat]
          ring
        · congr 1; ring
      · congr 1; ring
  have htop_eig : (Fintype.card (XVertex h r) : ℝ) - 1 - ((h - 2 : ℕ) : ℝ) =
      ((r * h : ℕ) : ℝ) := by
    rw [card_XVertex hh he]
    have hr1 : 1 ≤ (r + 1) * h := by nlinarith
    rw [Nat.cast_sub hr1, Nat.cast_sub hh]
    push_cast
    ring
  have hdiv : r * (h / 2) = r * h / 2 := by
    obtain ⟨m, rfl⟩ := he
    have h1 : (m + m) / 2 = m := by omega
    have h2 : r * (m + m) = 2 * (r * m) := by ring
    rw [h1, h2, Nat.mul_div_right _ (by decide)]
  rw [hmap_all, htop_eig, hdiv] at hcomp_eq'
  rw [hcomp_eq']
  ac_rfl

/-- Theorem `\label{Xhr_spectrum}` (`h = 2` remark): `XGraph 2 r` has spectrum
`{[2 * r]^1, [-1]^(2 * r)}`. -/
theorem xGraph_two_spectrumMultiset (r : ℕ) :
    (XGraph 2 r).spectrumMultiset =
      {((2 * r : ℕ) : ℝ)} + Multiset.replicate (2 * r) (-1 : ℝ) := by
  rw [(xGraphTwoIsoTop r).spectrumMultiset_eq, spectrumMultiset_top_fin (by omega : 1 ≤ 2 * r + 1)]
  simp only [Nat.add_sub_cancel, Nat.cast_mul, Nat.cast_ofNat]

/-- Theorem `\label{Xhr_spectrum}` (integrality): `XGraph h r` is an integral graph for all even
`h ≥ 2` and `r ≥ 1`. -/
theorem isIntegralGraph_XGraph {h r : ℕ} (hh : 2 ≤ h) (he : Even h) (hr : 1 ≤ r) :
    IsIntegralGraph (XGraph h r) := by
  intro μ hμ
  rw [xGraph_spectrumMultiset hh he hr, Multiset.mem_add, Multiset.mem_add, Multiset.mem_add,
    Multiset.mem_add, Multiset.mem_singleton, Multiset.mem_replicate, Multiset.mem_replicate,
    Multiset.mem_replicate, Multiset.mem_replicate] at hμ
  rcases hμ with (((rfl | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩
  · exact ⟨((r * h : ℕ) : ℤ), by simp⟩
  · exact ⟨1 - (h : ℤ), by push_cast; ring⟩
  · exact ⟨1, by simp⟩
  · exact ⟨0, by simp⟩
  · exact ⟨-1, by simp⟩

end Spectrum

/-! ### 3. Independence Number `α(X_{h,r}) = h - 1` -/

section IndependenceNumber

/-- The left independent part `Set.range Sum.inl` of `XGraph h r` is an independent set. -/
theorem xGraph_left_isIndepSet (h r : ℕ) :
    (XGraph h r).IsIndepSet (Set.range (Sum.inl : Fin (h - 1) → XVertex h r)) := by
  rw [isIndepSet_iff_forall_not_adj]
  rintro _ _ ⟨u, rfl⟩ ⟨v, rfl⟩
  simp

/-- `XGraph h r` admits an independent set of cardinality `h - 1`. -/
theorem xGraph_exists_isIndepSet_card (h r : ℕ) :
    ∃ s : Finset (XVertex h r),
      (XGraph h r).IsIndepSet (s : Set (XVertex h r)) ∧ s.card = h - 1 := by
  refine ⟨Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩, ?_, ?_⟩
  · rw [isIndepSet_iff_forall_not_adj]
    intro x y hx hy
    simp only [Finset.mem_coe, Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk,
      true_and] at hx hy
    rcases hx with ⟨u, rfl⟩
    rcases hy with ⟨v, rfl⟩
    simp
  · simp

/-- For even `h ≥ 2`, every independent set in `XGraph h r` has cardinality at most `h - 1`. -/
theorem xGraph_indepSet_card_le {h r : ℕ} (hh : 2 ≤ h) (he : Even h)
    {s : Finset (XVertex h r)} (hs : (XGraph h r).IsIndepSet (s : Set (XVertex h r))) :
    s.card ≤ h - 1 := by
  rw [isIndepSet_iff_forall_not_adj] at hs
  by_cases hleft : ∃ u : Fin (h - 1), Sum.inl u ∈ s
  · obtain ⟨u, hu⟩ := hleft
    have hsub : s ⊆ Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩ := by
      intro x hx
      rcases x with u' | q
      · simp
      · exfalso
        exact hs hu hx (by simp)
    exact (Finset.card_le_card hsub).trans (by simp)
  · push Not at hleft
    rcases s.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
    · simp
    · rcases x₀ with u₀ | ⟨i₀, k₀, a₀⟩
      · exact (hleft u₀ hx₀).elim
      · have hhalf : 0 < h / 2 := by obtain ⟨m, rfl⟩ := he; omega
        let kZero : Fin (h / 2) := ⟨0, hhalf⟩
        let proj : XVertex h r → Fin (h / 2) := fun x ↦
          match x with | .inl _ => kZero | .inr (_, k, _) => k
        have hproj_inj : ∀ x ∈ s, ∀ y ∈ s, proj x = proj y → x = y := by
          intro x hx y hy heqk
          rcases x with u | ⟨i₁, k₁, a₁⟩
          · exact (hleft u hx).elim
          · rcases y with v | ⟨i₂, k₂, a₂⟩
            · exact (hleft v hy).elim
            · have hi1 : i₁ = i₀ := by
                by_contra hne
                exact hs hx hx₀ (by simp [hne])
              have hi2 : i₂ = i₀ := by
                by_contra hne
                exact hs hy hx₀ (by simp [hne])
              subst hi1 hi2
              change k₁ = k₂ at heqk
              subst heqk
              by_cases ha : a₁ = a₂
              · subst ha; rfl
              · exfalso
                exact hs hx hy (by simp [ha])
        have hle_half : s.card ≤ h / 2 := by
          calc s.card
              ≤ (Finset.univ : Finset (Fin (h / 2))).card :=
                Finset.card_le_card_of_injOn proj (fun _ _ ↦ Finset.mem_univ _) hproj_inj
            _ = h / 2 := Fintype.card_fin _
        obtain ⟨m, rfl⟩ := he
        omega

/-- Independence number of `XGraph h r` equals `h - 1` for all even `h ≥ 2`. -/
theorem xGraph_indepNum_eq {h r : ℕ} (hh : 2 ≤ h) (he : Even h) :
    (XGraph h r).indepNum = h - 1 := by
  apply le_antisymm
  · obtain ⟨s, hs⟩ := (XGraph h r).exists_isNIndepSet_indepNum
    rw [← hs.2]
    exact xGraph_indepSet_card_le hh he hs.1
  · obtain ⟨s, hs, hcard⟩ := xGraph_exists_isIndepSet_card h r
    rw [← hcard]
    exact hs.card_le_indepNum

end IndependenceNumber

end Papers.arxiv_2609_25957
