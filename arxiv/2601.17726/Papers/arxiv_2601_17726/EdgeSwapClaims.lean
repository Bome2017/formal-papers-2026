module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zhe Wei, Zhenzhen Lou, Changxiang He, "Signless Laplacian spectral conditions: Forbidden 4-cycle
and star embeddings", arXiv:2601.17726 (v1), https://arxiv.org/abs/2601.17726. Original paper
copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2601_17726/README.md. -/

public import PaperLib.Combinatorics.SpectralGraph.SignlessLaplacianPerron
public import Papers.arxiv_2601_17726.Defs

/-!
# Edge-Swap Infrastructure, Connectedness, and Eigenvector Half-Bound

Formalizes the first part of Section 3 of Wei, Lou, and He (`arXiv:2601.17726v1`)
inside `Papers.arxiv_2601_17726`:

1. **$Q$-index maximality (`IsQMaximal`) and edge-swap machinery (`edgeSwap`)**: transfer of
   maximality across finite vertex types (`IsQMaximal.signlessLapSpectralRadius_le`,
   `IsQMaximal.signlessLapSpectralRadius_le_of_card_edgeFinset`) and degree, size, $C_4$-free,
   star-free, and Rayleigh-quotient preservation under edge rotation.
2. **Eigenvalue equation (`\eqref{eq-1}`) and Claim 1**: connectedness of
   $Q$-maximal graphs for `3 * k + 4 ≤ m` (`claim_1_connected`).
3. **Claim 6**: common-neighbor bound `d_A(u) ≤ 1` and strict Perron
   half-weight bound `x u < x uStar / 2` for `u ≠ uStar` (`claim_6_adj_A_and_eigenvector`).

## Main declarations

- `Papers.arxiv_2601_17726.IsQMaximal`, `Papers.arxiv_2601_17726.isQMaximal_def`,
  `Papers.arxiv_2601_17726.isQMaximal_iff`,
  `Papers.arxiv_2601_17726.IsQMaximal.signlessLapSpectralRadius_le`,
  `Papers.arxiv_2601_17726.IsQMaximal.signlessLapSpectralRadius_le_of_card_edgeFinset`.
- `Papers.arxiv_2601_17726.edgeSwap`, `Papers.arxiv_2601_17726.edgeSwap_adj`,
  `Papers.arxiv_2601_17726.instDecidableRelEdgeSwapAdj`,
  `Papers.arxiv_2601_17726.card_edgeFinset_edgeSwap`,
  `Papers.arxiv_2601_17726.free_starGraph_edgeSwap`,
  `Papers.arxiv_2601_17726.free_cycleGraph_four_edgeSwap`,
  `Papers.arxiv_2601_17726.dotProduct_signlessLapMatrix_edgeSwap`.
- `Papers.arxiv_2601_17726.signlessLap_eigenvalue_eq`.
- `Papers.arxiv_2601_17726.claim_1_connected`.
- `Papers.arxiv_2601_17726.degree_add_degree_le_card_edgeFinset_add_one`,
  `Papers.arxiv_2601_17726.claim_6_adj_A_and_eigenvector`.

## Source correspondence

Corresponds to Section 3 of
`The_Q-spectral_existation_of_C4-submittied-5.tex`
(`arXiv:2601.17726v1`): `\eqref{eq-1}`, and `\label{clm-6}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2601_17726

open SimpleGraph
open scoped Matrix

/-! ### 1. $Q$-Index Maximality and Edge-Swap Infrastructure -/

section QMaximal

/-- A finite simple graph `G` is *$Q$-maximal* for size `m` and parameter `k` if `G` is
isolated-free, has `m` edges, is `{C_4, K_{1, m - k}}`-free, and has signless Laplacian spectral
radius at least that of every isolated-free `{C_4, K_{1, m - k}}`-free graph of size `m` on any
`Fin n`. -/
def IsQMaximal {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (m k : ℕ) : Prop :=
  IsIsolatedFree G ∧ G.edgeFinset.card = m ∧ (cycleGraph 4).Free G ∧
    (starGraph (0 : Fin (m - k + 1))).Free G ∧
    ∀ (n : ℕ) (H : SimpleGraph (Fin n)) [DecidableRel H.Adj],
      IsIsolatedFree H → H.edgeFinset.card = m → (cycleGraph 4).Free H →
        (starGraph (0 : Fin (m - k + 1))).Free H →
          H.signlessLapSpectralRadius ≤ G.signlessLapSpectralRadius

/-- Definitional expansion of `IsQMaximal`. -/
theorem isQMaximal_def {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (m k : ℕ) :
    IsQMaximal G m k =
      (IsIsolatedFree G ∧ G.edgeFinset.card = m ∧ (cycleGraph 4).Free G ∧
        (starGraph (0 : Fin (m - k + 1))).Free G ∧
        ∀ (n : ℕ) (H : SimpleGraph (Fin n)) [DecidableRel H.Adj],
          IsIsolatedFree H → H.edgeFinset.card = m → (cycleGraph 4).Free H →
            (starGraph (0 : Fin (m - k + 1))).Free H →
              H.signlessLapSpectralRadius ≤ G.signlessLapSpectralRadius) := by
  unfold IsQMaximal
  rfl

/-- Characterization of `IsQMaximal`. -/
@[simp, grind =]
theorem isQMaximal_iff {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (m k : ℕ) :
    IsQMaximal G m k ↔
      IsIsolatedFree G ∧ G.edgeFinset.card = m ∧ (cycleGraph 4).Free G ∧
        (starGraph (0 : Fin (m - k + 1))).Free G ∧
        ∀ (n : ℕ) (H : SimpleGraph (Fin n)) [DecidableRel H.Adj],
          IsIsolatedFree H → H.edgeFinset.card = m → (cycleGraph 4).Free H →
            (starGraph (0 : Fin (m - k + 1))).Free H →
              H.signlessLapSpectralRadius ≤ G.signlessLapSpectralRadius := by
  rw [isQMaximal_def]

private lemma free_of_hom_injective {U V W : Type*} {F : SimpleGraph U} {H : SimpleGraph V}
    {G : SimpleGraph W} (f : H →g G) (hf : Function.Injective f) (hG : F.Free G) :
    F.Free H := fun ⟨c⟩ ↦ hG ⟨f.comp c.toHom, hf.comp c.injective⟩

/-- Any isolated-free `{C_4, K_{1, m - k}}`-free graph `H` of size `m` on an arbitrary finite
vertex type has signless Laplacian spectral radius at most that of a `$Q$-maximal` graph `G`. -/
theorem IsQMaximal.signlessLapSpectralRadius_le {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} [DecidableRel G.Adj] {m k : ℕ} (hmax : IsQMaximal G m k)
    {H : SimpleGraph W} [DecidableRel H.Adj] (hiso : IsIsolatedFree H)
    (hm : H.edgeFinset.card = m) (hC4 : (cycleGraph 4).Free H)
    (hstar : (starGraph (0 : Fin (m - k + 1))).Free H) :
    H.signlessLapSpectralRadius ≤ G.signlessLapSpectralRadius := by
  classical
  let n := Fintype.card W; let e := Fintype.equivFin W
  let H₀ : SimpleGraph (Fin n) := H.comap e.symm
  let iso : H₀ ≃g H := { toEquiv := e.symm, map_rel_iff' := Iff.rfl }
  have hdeg_sum : ∑ i : Fin n, H₀.degree i = ∑ w : W, H.degree w :=
    Fintype.sum_equiv iso.toEquiv _ _ fun i ↦ (iso.degree_eq i).symm
  have hm₀ : H₀.edgeFinset.card = m := by
    have h1 := H₀.sum_degrees_eq_twice_card_edges; have h2 := H.sum_degrees_eq_twice_card_edges
    omega
  rw [← iso.signlessLapSpectralRadius_eq]
  exact ((isQMaximal_iff G m k).mp hmax).2.2.2.2 n H₀
    ((isIsolatedFree_iff_of_iso iso).mpr hiso) hm₀
    (free_of_hom_injective iso.toHom iso.injective hC4)
    (free_of_hom_injective iso.toHom iso.injective hstar)

/-- Even without assuming `H` is isolated-free, any `{C_4, K_{1, m - k}}`-free graph `H` of size
`m` has signless Laplacian spectral radius at most that of a `$Q$-maximal` graph `G` (by passing to
`nonIsolatedSubgraph H`). -/
theorem IsQMaximal.signlessLapSpectralRadius_le_of_card_edgeFinset
    {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V} [DecidableRel G.Adj] {m k : ℕ}
    (hmax : IsQMaximal G m k) {H : SimpleGraph W} [DecidableRel H.Adj]
    (hm : H.edgeFinset.card = m) (hC4 : (cycleGraph 4).Free H)
    (hstar : (starGraph (0 : Fin (m - k + 1))).Free H) :
    H.signlessLapSpectralRadius ≤ G.signlessLapSpectralRadius := by
  classical
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · have hbot : H = ⊥ := H.edgeFinset_eq_empty.mp (Finset.card_eq_zero.mp hm)
    subst hbot; rw [signlessLapSpectralRadius_bot]; exact signlessLapSpectralRadius_nonneg G
  · let S : Set W := {w : W | 0 < H.degree w}
    have hH'_le_G := hmax.signlessLapSpectralRadius_le isIsolatedFree_induce_pos_degree
      (card_edgeFinset_induce_pos_degree.trans hm)
      (free_of_hom_injective (Embedding.induce S).toHom Subtype.val_injective hC4)
      (free_of_hom_injective (Embedding.induce S).toHom Subtype.val_injective hstar)
    obtain ⟨⟨a, b⟩, he⟩ := Finset.card_pos.mp (hm ▸ hm_pos)
    have hab := H.mem_edgeFinset.mp he; have : Nonempty W := ⟨a⟩
    obtain ⟨C, hC_conn, hC_q⟩ := exists_connectedComponent_signlessLapSpectralRadius_eq H
    have hq_pos : 0 < H.signlessLapSpectralRadius := by
      let δ : W → ℝ := Pi.single a 1
      have hδ_ne : δ ≠ 0 := fun h0 ↦ by simpa [δ] using congrFun h0 a
      have hδ1 : δ ⬝ᵥ δ = 1 := by simp [δ, dotProduct, Pi.single_apply]
      have hQδ : δ ⬝ᵥ (H.signlessLapMatrix ℝ *ᵥ δ) = (H.degree a : ℝ) := by
        simp [δ, dotProduct, Matrix.mulVec, Pi.single_apply]
      exact lt_of_lt_of_le (Nat.cast_pos.mpr ((H.degree_pos_iff_exists_adj a).mpr ⟨b, hab⟩))
        (H.le_signlessLapSpectralRadius_of_dotProduct_mulVec hδ_ne (by rw [hδ1, hQδ, mul_one]))
    have hC_sub : ∀ x : C.supp, x.1 ∈ S := fun x ↦ by
      by_contra hx0
      have hbot : H.induce C.supp = ⊥ := by
        ext u v; simp only [bot_adj, iff_false]; intro huv; obtain ⟨p⟩ := hC_conn x u
        cases p with
        | nil => exact hx0 ((H.degree_pos_iff_exists_adj x.1).mpr ⟨v.1, huv⟩)
        | cons hxz _ => exact hx0 ((H.degree_pos_iff_exists_adj x.1).mpr ⟨_, hxz⟩)
      have hC_iso : H.induce C.supp ≃g (⊥ : SimpleGraph C.supp) :=
        { toEquiv := Equiv.refl _, map_rel_iff' := by simp [hbot] }
      linarith [hC_q, hC_iso.signlessLapSpectralRadius_eq.trans signlessLapSpectralRadius_bot]
    let f : H.induce C.supp →g nonIsolatedSubgraph H := ⟨fun x ↦ ⟨x.1, hC_sub x⟩, id⟩
    exact (hC_q ▸ f.signlessLapSpectralRadius_le_of_injective fun _ _ h ↦
      Subtype.ext (congrArg (Subtype.val : S → W) h)).trans hH'_le_G

/-- Graph obtained from `G` by deleting edge `s(a, b)` and inserting edge `s(c, d)`. -/
def edgeSwap {V : Type*} (G : SimpleGraph V) (a b c d : V) : SimpleGraph V where
  Adj u v := (G.Adj u v ∧ ¬ ((u = a ∧ v = b) ∨ (u = b ∧ v = a))) ∨
    (u ≠ v ∧ ((u = c ∧ v = d) ∨ (u = d ∧ v = c)))
  symm := ⟨fun _ _ h ↦ h.elim (fun ⟨h1, h2⟩ ↦ Or.inl ⟨h1.symm, by tauto⟩)
    (fun ⟨h1, h2⟩ ↦ Or.inr ⟨h1.symm, by tauto⟩)⟩
  loopless := ⟨fun v h ↦ h.elim (fun ⟨h1, _⟩ ↦ G.loopless.irrefl v h1) (fun ⟨h1, _⟩ ↦ h1 rfl)⟩

/-- Adjacency characterization for `edgeSwap`. -/
@[simp, grind =]
lemma edgeSwap_adj {V : Type*} {G : SimpleGraph V} {a b c d u v : V} :
    (edgeSwap G a b c d).Adj u v ↔
      (G.Adj u v ∧ ¬ ((u = a ∧ v = b) ∨ (u = b ∧ v = a))) ∨
        (u ≠ v ∧ ((u = c ∧ v = d) ∨ (u = d ∧ v = c))) := by
  unfold edgeSwap
  rfl

/-- Decidable adjacency instance for `edgeSwap`. -/
instance instDecidableRelEdgeSwapAdj {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (a b c d : V) : DecidableRel (edgeSwap G a b c d).Adj := fun _ _ ↦
  decidable_of_iff' _ edgeSwap_adj

private lemma edgeSwap_symm_cd {V : Type*} (G : SimpleGraph V) (a b c d : V) :
    edgeSwap G a b c d = edgeSwap G a b d c := by ext u v; simp only [edgeSwap_adj]; tauto

/-- Deleting an existing edge `s(a, b)` and adding a non-edge `s(c, d)` preserves the total edge
count. -/
theorem card_edgeFinset_edgeSwap {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {a b c d : V}
    (hab : G.Adj a b) (hcd_ne : c ≠ d) (hcd_nadj : ¬ G.Adj c d) :
    (edgeSwap G a b c d).edgeFinset.card = G.edgeFinset.card := by
  have heq : (edgeSwap G a b c d).edgeFinset = insert s(c, d) (G.edgeFinset.erase s(a, b)) := by
    ext e; refine Sym2.ind (fun u v ↦ ?_) e
    simp only [mem_edgeFinset, mem_edgeSet, edgeSwap_adj, Finset.mem_insert, Finset.mem_erase,
      ne_eq, Sym2.eq_iff]
    refine ⟨fun h ↦ h.elim (fun ⟨h1, h2⟩ ↦ Or.inr ⟨h2, h1⟩) (fun ⟨_, h2⟩ ↦ Or.inl h2), ?_⟩
    rintro ((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨h1, h2⟩)
    exacts [Or.inr ⟨hcd_ne, Or.inl ⟨rfl, rfl⟩⟩, Or.inr ⟨hcd_ne.symm, Or.inr ⟨rfl, rfl⟩⟩,
      Or.inl ⟨h2, h1⟩]
  have hab_mem : s(a, b) ∈ G.edgeFinset := G.mem_edgeFinset.mpr hab
  have hcd_notMem : s(c, d) ∉ G.edgeFinset.erase s(a, b) := fun h ↦
    hcd_nadj (G.mem_edgeFinset.mp (Finset.mem_of_mem_erase h))
  have hpos : 1 ≤ G.edgeFinset.card := Finset.card_pos.mpr ⟨s(a, b), hab_mem⟩
  rw [heq, Finset.card_insert_of_notMem hcd_notMem, Finset.card_erase_of_mem hab_mem]; omega

private lemma degree_edgeSwap_left_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (a b c d : V) :
    (edgeSwap G a b c d).degree c ≤ G.degree c + 1 := by
  have hsub : (edgeSwap G a b c d).neighborFinset c ⊆ insert d (G.neighborFinset c) := by
    intro w hw; rw [mem_neighborFinset, edgeSwap_adj] at hw
    rcases hw with ⟨h1, _⟩ | ⟨h1, ⟨_, rfl⟩ | ⟨rfl, rfl⟩⟩
    exacts [Finset.mem_insert_of_mem ((G.mem_neighborFinset c w).mpr h1),
      Finset.mem_insert_self _ _, (h1 rfl).elim]
  simpa only [card_neighborFinset_eq_degree] using
    (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)

/-- An edge swap `edgeSwap G a b c d` preserves `K_{1, r}`-freeness when `deg_G(c) + 1 < r` and
`deg_G(d) + 1 < r`. -/
theorem free_starGraph_edgeSwap {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {a b c d : V} {r : ℕ} (hr : 1 ≤ r)
    (hstar : (starGraph (0 : Fin (r + 1))).Free G)
    (hc : G.degree c + 1 < r) (hd : G.degree d + 1 < r) :
    (starGraph (0 : Fin (r + 1))).Free (edgeSwap G a b c d) := by
  classical
  have hG_lt : ∀ v : V, G.degree v < r := by
    rwa [show (0 : Fin (r + 1)) = ⟨0, by omega⟩ from rfl,
      free_starGraph_iff_forall_degree_lt (by omega)] at hstar
  rw [show (0 : Fin (r + 1)) = ⟨0, by omega⟩ from rfl,
    free_starGraph_iff_forall_degree_lt (by omega)]
  intro v; by_cases hvc : v = c
  · subst hvc; exact lt_of_le_of_lt (degree_edgeSwap_left_le G a b v d) hc
  · by_cases hvd : v = d
    · subst hvd
      have hsymm : (edgeSwap G a b c v).degree v = (edgeSwap G a b v c).degree v := by
        simp only [← card_neighborFinset_eq_degree]; congr 1
        ext w; simp only [mem_neighborFinset, edgeSwap_adj]; tauto
      rw [hsymm]; exact lt_of_le_of_lt (degree_edgeSwap_left_le G a b v c) hd
    · have hsub : (edgeSwap G a b c d).neighborFinset v ⊆ G.neighborFinset v := fun w hw ↦ by
        rw [mem_neighborFinset, edgeSwap_adj] at hw
        rcases hw with ⟨h1, _⟩ | ⟨_, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩
        exacts [(G.mem_neighborFinset v w).mpr h1, (hvc rfl).elim, (hvd rfl).elim]
      have hle : (edgeSwap G a b c d).degree v ≤ G.degree v := by
        simpa only [card_neighborFinset_eq_degree] using Finset.card_le_card hsub
      exact lt_of_le_of_lt hle (hG_lt v)

private lemma edgeSwap_no_common_of_eq {V : Type*} {G : SimpleGraph V} {a b c d v z : V}
    (hnoP4 : ∀ x y : V, G.Adj c x → G.Adj x y → ¬ G.Adj y d) (hvc : v ≠ c) (hzd : z ≠ d)
    (hvd : (edgeSwap G a b c d).Adj v d) (hcz : (edgeSwap G a b c d).Adj c z)
    (hvz : (edgeSwap G a b c d).Adj v z) : False := by
  have hG_vd : G.Adj v d := by
    rw [edgeSwap_adj] at hvd
    rcases hvd with ⟨h1, _⟩ | ⟨h1, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩
    exacts [h1, (hvc rfl).elim, (h1 rfl).elim]
  have hG_cz : G.Adj c z := by
    rw [edgeSwap_adj] at hcz
    rcases hcz with ⟨h1, _⟩ | ⟨h1, ⟨_, rfl⟩ | ⟨rfl, rfl⟩⟩
    exacts [h1, (hzd rfl).elim, (h1 rfl).elim]
  have hG_vz : G.Adj v z := by
    rw [edgeSwap_adj] at hvz
    rcases hvz with ⟨h1, _⟩ | ⟨_, ⟨rfl, _⟩ | ⟨_, rfl⟩⟩
    exacts [h1, (hvc rfl).elim, (G.loopless.irrefl z hG_cz).elim]
  exact hnoP4 z v hG_cz hG_vz.symm hG_vd

/-- An edge swap `edgeSwap G a b c d` preserves $C_4$-freeness when `G` contains no 3-edge walk
from `c` to `d`. -/
theorem free_cycleGraph_four_edgeSwap {V : Type*} [Finite V] {G : SimpleGraph V}
    {a b c d : V} (hC4 : (cycleGraph 4).Free G)
    (hnoP4 : ∀ x y : V, G.Adj c x → G.Adj x y → ¬ G.Adj y d) :
    (cycleGraph 4).Free (edgeSwap G a b c d) := by
  cases nonempty_fintype V; classical
  have hnoP4_symm : ∀ x y : V, G.Adj d x → G.Adj x y → ¬ G.Adj y c :=
    fun x y h1 h2 h3 ↦ hnoP4 y x h3.symm h2.symm h1.symm
  have hsymm := edgeSwap_symm_cd G a b c d
  rw [free_cycleGraph_four_iff_card_commonNeighbors_le_one]
  intro u v huv; rw [Finset.card_le_one]; intro w₁ hw₁ w₂ hw₂; by_contra hw_ne
  have hw_ne' : w₁ ≠ w₂ := hw_ne
  rw [Finset.mem_inter, mem_neighborFinset, mem_neighborFinset] at hw₁ hw₂
  rcases hw₁, hw₂ with ⟨⟨huw₁, hvw₁⟩, ⟨huw₂, hvw₂⟩⟩
  have hboth : ∀ {p q v z : V}, ((p = c ∧ q = d) ∨ (p = d ∧ q = c)) → v ≠ p → z ≠ q →
      (edgeSwap G a b c d).Adj v q → (edgeSwap G a b c d).Adj p z →
      (edgeSwap G a b c d).Adj v z → False := by
    rintro p q v z (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) hvp hzq hvq hpz hvz
    · exact edgeSwap_no_common_of_eq hnoP4 hvp hzq hvq hpz hvz
    · rw [hsymm] at hvq hpz hvz
      exact edgeSwap_no_common_of_eq hnoP4_symm hvp hzq hvq hpz hvz
  have hnew_or_G : ∀ {x y : V}, (edgeSwap G a b c d).Adj x y →
      G.Adj x y ∨ ((x = c ∧ y = d) ∨ (x = d ∧ y = c)) := by
    intro x y hxy; rw [edgeSwap_adj] at hxy
    rcases hxy with ⟨h1, _⟩ | ⟨_, h2⟩; exacts [Or.inl h1, Or.inr h2]
  rcases hnew_or_G huw₁ with hGuw₁ | h1
  · rcases hnew_or_G hvw₁ with hGvw₁ | h2
    · rcases hnew_or_G huw₂ with hGuw₂ | h3
      · rcases hnew_or_G hvw₂ with hGvw₂ | h4
        · exact hw_ne' (Finset.card_le_one.mp
            (card_inter_neighborFinset_le_one_of_free_cycleGraph_four hC4 huv)
            w₁ (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset u w₁).mpr hGuw₁,
              (G.mem_neighborFinset v w₁).mpr hGvw₁⟩)
            w₂ (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset u w₂).mpr hGuw₂,
              (G.mem_neighborFinset v w₂).mpr hGvw₂⟩))
        · exact hboth h4 (by rcases h4 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact huv)
            (by rcases h4 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact hw_ne') huw₂ hvw₁ huw₁
      · exact hboth h3 (by rcases h3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact huv.symm)
          (by rcases h3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact hw_ne') hvw₂ huw₁ hvw₁
    · exact hboth h2 (by rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact huv)
        (by rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact hw_ne'.symm) huw₁ hvw₂ huw₂
  · exact hboth h1 (by rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact huv.symm)
      (by rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact hw_ne'.symm) hvw₁ huw₂ hvw₂

/-- Signless Laplacian quadratic-form shift under deleting edge `s(a, b)` and inserting non-edge
`s(c, d)`. -/
theorem dotProduct_signlessLapMatrix_edgeSwap {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {a b c d : V}
    (hab : G.Adj a b) (hcd_ne : c ≠ d) (hcd_nadj : ¬ G.Adj c d) (x : V → ℝ) :
    x ⬝ᵥ ((edgeSwap G a b c d).signlessLapMatrix ℝ *ᵥ x) =
      x ⬝ᵥ (G.signlessLapMatrix ℝ *ᵥ x) + (x c + x d) ^ 2 - (x a + x b) ^ 2 := by
  have hab_ne := G.ne_of_adj hab
  have hpair_sum : ∀ {p q : V}, p ≠ q →
      (∑ i : V, ∑ j : V,
        if (i = p ∧ j = q) ∨ (i = q ∧ j = p) then (x i + x j) ^ 2 else (0 : ℝ)) =
          2 * (x p + x q) ^ 2 := fun {p q} hpq ↦ by
    have hrow : ∀ i : V,
        (∑ j : V, if (i = p ∧ j = q) ∨ (i = q ∧ j = p) then (x i + x j) ^ 2 else (0 : ℝ)) =
          (if i = p then (x p + x q) ^ 2 else 0) + (if i = q then (x q + x p) ^ 2 else 0) :=
      fun i ↦ by
        by_cases hip : i = p
        · subst hip; simp [hpq]
        · by_cases hiq : i = q
          · subst hiq; simp [hpq.symm]
          · simp [hip, hiq]
    simp_rw [hrow]; rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte]; ring
  have hpointwise : ∀ i j : V,
      (if (edgeSwap G a b c d).Adj i j then (x i + x j) ^ 2 else (0 : ℝ)) =
        (if G.Adj i j then (x i + x j) ^ 2 else 0) +
          (if (i = c ∧ j = d) ∨ (i = d ∧ j = c) then (x i + x j) ^ 2 else 0) -
          (if (i = a ∧ j = b) ∨ (i = b ∧ j = a) then (x i + x j) ^ 2 else 0) := fun i j ↦ by
    have hdel : (i = a ∧ j = b) ∨ (i = b ∧ j = a) → G.Adj i j := by
      rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩); exacts [hab, hab.symm]
    have hadd : (i = c ∧ j = d) ∨ (i = d ∧ j = c) → i ≠ j ∧ ¬ G.Adj i j := by
      rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      exacts [⟨hcd_ne, hcd_nadj⟩, ⟨hcd_ne.symm, fun h ↦ hcd_nadj h.symm⟩]
    rw [if_congr edgeSwap_adj rfl rfl]
    by_cases h1 : (i = a ∧ j = b) ∨ (i = b ∧ j = a)
    · have hGij := hdel h1
      have hn2 : ¬ ((i = c ∧ j = d) ∨ (i = d ∧ j = c)) := fun h2 ↦ (hadd h2).2 hGij
      simp [h1, hGij, hn2]
    · by_cases h2 : (i = c ∧ j = d) ∨ (i = d ∧ j = c)
      · obtain ⟨hne, hnG⟩ := hadd h2; simp [h1, h2, hne, hnG]
      · by_cases hGij : G.Adj i j <;> simp [h1, h2, hGij]
  rw [(edgeSwap G a b c d).dotProduct_signlessLapMatrix_mulVec,
    G.dotProduct_signlessLapMatrix_mulVec]
  simp_rw [hpointwise, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    hpair_sum hcd_ne, hpair_sum hab_ne]; ring

end QMaximal

/-! ### 2. Signless Laplacian Eigenvalue Equation and Claim 1 (Connectedness) -/

section Connectedness

/-- Local signless Laplacian eigenvalue equation (`\eqref{eq-1}`): if `x` is an eigenvector of
`G.signlessLapMatrix ℝ` for eigenvalue `q`, then `(q - d(u)) * x u = ∑ v ∈ N(u), x v` at every
vertex `u`. -/
theorem signlessLap_eigenvalue_eq {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {x : V → ℝ} {q : ℝ}
    (heig : G.signlessLapMatrix ℝ *ᵥ x = q • x) (u : V) :
    (q - (G.degree u : ℝ)) * x u = ∑ v ∈ G.neighborFinset u, x v := by
  have h := congrFun heig u
  rw [signlessLapMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul] at h; linarith

private lemma exists_mem_supp_degree_le {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {m k : ℕ} (hm_edges : G.edgeFinset.card = m) (hm : 3 * k + 4 ≤ m)
    (C : G.ConnectedComponent) : ∃ u ∈ C.supp, G.degree u ≤ m - k - 2 := by
  classical
  by_contra h
  have hall : ∀ u ∈ C.supp, m - k - 1 ≤ G.degree u := fun u hu ↦ by
    by_contra hlt; exact h ⟨u, hu, by omega⟩
  obtain ⟨u₀, hu₀⟩ := C.nonempty_supp; let S : Finset V := Finset.univ.filter (· ∈ C.supp)
  have hsub : insert u₀ (G.neighborFinset u₀) ⊆ S := fun w hw ↦ by
    rcases Finset.mem_insert.mp hw with rfl | hw
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu₀⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ w,
        C.mem_supp_of_adj_mem_supp hu₀ ((G.mem_neighborFinset u₀ w).mp hw)⟩
  have hcardS : 4 ≤ S.card := by
    have hle := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem (G.notMem_neighborFinset_self u₀),
      card_neighborFinset_eq_degree] at hle
    have := hall u₀ hu₀; omega
  have hsumS : 4 * (m - k - 1) ≤ ∑ u ∈ S, G.degree u :=
    ((Nat.mul_le_mul_right _ hcardS).trans_eq (by rw [Finset.sum_const, smul_eq_mul])).trans
      (Finset.sum_le_sum fun u hu ↦ hall u (Finset.mem_filter.mp hu).2)
  have hsum_all : ∑ u ∈ S, G.degree u ≤ 2 * m :=
    (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _).trans_eq
      (by rw [G.sum_degrees_eq_twice_card_edges, hm_edges])
  omega

/-- **Claim 1**: if `G` is `$Q$-maximal` for `(m, k)` with `3 * k + 4 ≤ m`, then
`G` is connected. -/
theorem claim_1_connected {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {m k : ℕ} (hmax : IsQMaximal G m k) (hm : 3 * k + 4 ≤ m) : G.Connected := by
  classical
  obtain ⟨hiso, hm_edges, hC4, hstar, _⟩ := (isQMaximal_iff G m k).mp hmax
  obtain ⟨⟨a₀, _⟩, _⟩ := Finset.card_pos.mp (hm_edges ▸ show 0 < m by omega)
  have : Nonempty V := ⟨a₀⟩; by_contra hnot_conn
  obtain ⟨C, hC_conn, hC_q⟩ := exists_connectedComponent_signlessLapSpectralRadius_eq G
  have hex_out : ∃ v : V, v ∉ C.supp := by
    by_contra hall; exact hnot_conn ⟨fun x y ↦ ConnectedComponent.exact
      ((not_not.mp (hall ⟨x, ·⟩) : G.connectedComponentMk x = C).trans
        (not_not.mp (hall ⟨y, ·⟩) : G.connectedComponentMk y = C).symm)⟩
  obtain ⟨v₀, hv₀⟩ := hex_out; let C₂ := G.connectedComponentMk v₀
  have hdisj : ∀ x : V, x ∈ C₂.supp → x ∉ C.supp := fun x hx hxC ↦
    hv₀ (((hxC : G.connectedComponentMk x = C).symm.trans hx) ▸
      ConnectedComponent.connectedComponentMk_mem)
  obtain ⟨u₁, hu₁C, hdu₁⟩ := exists_mem_supp_degree_le hm_edges hm C
  obtain ⟨u₂, hu₂C₂, hdu₂⟩ := exists_mem_supp_degree_le hm_edges hm C₂
  have hu₂_notC : u₂ ∉ C.supp := hdisj u₂ hu₂C₂
  obtain ⟨v₂, hu₂v₂⟩ := (G.degree_pos_iff_exists_adj u₂).mp (hiso.degree_pos u₂)
  have hu₁₂_ne : u₁ ≠ u₂ := fun h ↦ hu₂_notC (h ▸ hu₁C)
  have hu₁₂_nadj : ¬ G.Adj u₁ u₂ := fun h ↦ hu₂_notC (C.mem_supp_of_adj_mem_supp hu₁C h)
  let G' := edgeSwap G u₂ v₂ u₁ u₂
  have hG'_le : G'.signlessLapSpectralRadius ≤ G.signlessLapSpectralRadius :=
    hmax.signlessLapSpectralRadius_le_of_card_edgeFinset
      ((card_edgeFinset_edgeSwap hu₂v₂ hu₁₂_ne hu₁₂_nadj).trans hm_edges)
      (free_cycleGraph_four_edgeSwap hC4 fun x y h1 h2 h3 ↦
        hu₂_notC (C.mem_supp_of_adj_mem_supp
          (C.mem_supp_of_adj_mem_supp (C.mem_supp_of_adj_mem_supp hu₁C h1) h2) h3))
      (free_starGraph_edgeSwap (by omega) hstar (by omega) (by omega))
  let S : Set V := insert u₂ C.supp
  let f : G.induce C.supp →g G'.induce S :=
    { toFun := fun x ↦ ⟨x.1, Set.mem_insert_of_mem u₂ x.2⟩
      map_rel' := fun {x y} hxy ↦ (edgeSwap_adj).mpr <| Or.inl ⟨hxy, fun hpair ↦ by
        rcases hpair with ⟨hx, _⟩ | ⟨_, hy⟩
        exacts [hu₂_notC (hx ▸ x.2), hu₂_notC (hy ▸ y.2)]⟩ }
  have hu₁u₂_G' : (G'.induce S).Adj ⟨u₁, Set.mem_insert_of_mem u₂ hu₁C⟩ ⟨u₂, Set.mem_insert _ _⟩ :=
    edgeSwap_adj.mpr <| Or.inr ⟨hu₁₂_ne, Or.inl ⟨rfl, rfl⟩⟩
  have hS_conn : (G'.induce S).Connected := by
    rw [connected_iff_exists_forall_reachable]; refine ⟨f ⟨u₁, hu₁C⟩, ?_⟩
    rintro ⟨w, rfl | hwC⟩; exacts [hu₁u₂_G'.reachable, (hC_conn ⟨u₁, hu₁C⟩ ⟨w, hwC⟩).map f]
  have : Nonempty C.supp := ⟨⟨u₁, hu₁C⟩⟩
  have hnot_iso : ¬ (Function.Bijective f ∧ ∀ a b, (G.induce C.supp).Adj a b ↔
      (G'.induce S).Adj (f a) (f b)) := by
    rintro ⟨⟨_, hsurj⟩, _⟩
    obtain ⟨⟨x, hxC⟩, hx_eq⟩ := hsurj ⟨u₂, Set.mem_insert u₂ C.supp⟩
    have hx_val : x = u₂ := congrArg (Subtype.val : S → V) hx_eq
    exact hu₂_notC (hx_val ▸ hxC)
  have hlt := (hC_q.symm.trans_lt (hS_conn.signlessLapSpectralRadius_lt_of_hom_injective_of_not_iso
    f (fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : S → V) h)) hnot_iso)).trans_le
    (G'.signlessLapSpectralRadius_induce_le S)
  linarith

end Connectedness

/-! ### 3. Claim 6 (Common Neighbors in $A$ and Eigenvector Half-Bound) -/

section Claim6

/-- For any two distinct vertices `a ≠ b` in a finite simple graph `G`,
`G.degree a + G.degree b ≤ G.edgeFinset.card + 1`. -/
theorem degree_add_degree_le_card_edgeFinset_add_one {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {a b : V} (hab : a ≠ b) :
    G.degree a + G.degree b ≤ G.edgeFinset.card + 1 := by
  classical
  let fa : V ↪ Sym2 V := ⟨fun v ↦ s(a, v), fun u v h ↦ by
    rcases Sym2.eq_iff.mp h with ⟨_, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl⟩
  let fb : V ↪ Sym2 V := ⟨fun v ↦ s(b, v), fun u v h ↦ by
    rcases Sym2.eq_iff.mp h with ⟨_, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl⟩
  let Ia := (G.neighborFinset a).map fa; let Ib := (G.neighborFinset b).map fb
  have hIa_sub : Ia ⊆ G.edgeFinset := fun e he ↦ by
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp he
    exact G.mem_edgeFinset.mpr ((G.mem_neighborFinset a v).mp hv)
  have hIb_sub : Ib ⊆ G.edgeFinset := fun e he ↦ by
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp he
    exact G.mem_edgeFinset.mpr ((G.mem_neighborFinset b v).mp hv)
  have hunion_le : (Ia ∪ Ib).card ≤ G.edgeFinset.card :=
    Finset.card_le_card (Finset.union_subset hIa_sub hIb_sub)
  have hinter_sub : Ia ∩ Ib ⊆ {s(a, b)} := fun e he ↦ by
    obtain ⟨heA, heB⟩ := Finset.mem_inter.mp he
    obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp heA; obtain ⟨v, _, hv_eq⟩ := Finset.mem_map.mp heB
    rcases Sym2.eq_iff.mp (hv_eq : s(b, v) = s(a, u)) with ⟨hba, _⟩ | ⟨rfl, rfl⟩
    exacts [(hab hba.symm).elim, Finset.mem_singleton_self _]
  have hinter_le : (Ia ∩ Ib).card ≤ 1 := (Finset.card_le_card hinter_sub).trans (by simp)
  have hcard := Finset.card_union_add_card_inter Ia Ib
  have hIa_card : Ia.card = G.degree a := by rw [Finset.card_map, card_neighborFinset_eq_degree]
  have hIb_card : Ib.card = G.degree b := by rw [Finset.card_map, card_neighborFinset_eq_degree]
  omega

/-- **Claim 6**: for every vertex `u ≠ uStar`, `u` has at most one neighbor in
`A = G.neighborFinset uStar` and satisfies `x u < x uStar / 2`. -/
theorem claim_6_adj_A_and_eigenvector {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {m k : ℕ} {x : V → ℝ} {q : ℝ} {uStar u : V}
    (hm_edges : G.edgeFinset.card = m) (hC4 : (cycleGraph 4).Free G) (hm : 7 * k + 31 ≤ m)
    (hq : (m : ℝ) - (k : ℝ) + 1 / (m : ℝ) ^ 2 < q) (hx_pos : ∀ v, 0 < x v)
    (heig : G.signlessLapMatrix ℝ *ᵥ x = q • x) (huStar : ∀ v, x v ≤ x uStar)
    (hu : u ≠ uStar) :
    (G.neighborFinset u ∩ G.neighborFinset uStar).card ≤ 1 ∧ x u < x uStar / 2 := by
  refine ⟨card_inter_neighborFinset_le_one_of_free_cycleGraph_four hC4 hu, ?_⟩
  by_contra hge; have hge' : x uStar / 2 ≤ x u := not_lt.mp hge
  have hxuStar_pos := hx_pos uStar
  have hmk_le : 7 * (k : ℝ) + 31 ≤ (m : ℝ) := by exact_mod_cast hm
  have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hpos_inv : (0 : ℝ) < 1 / (m : ℝ) ^ 2 := by positivity
  have hq_gt_mk : (m : ℝ) - (k : ℝ) < q := by linarith
  let W : Finset V := Finset.univ.filter fun v ↦ x uStar / 2 ≤ x v
  have huStar_W : uStar ∈ W := Finset.mem_filter.mpr ⟨Finset.mem_univ uStar, by linarith⟩
  have hu_W : u ∈ W := Finset.mem_filter.mpr ⟨Finset.mem_univ u, hge'⟩
  have hq_sub_nn : ∀ v : V, 0 ≤ q - (G.degree v : ℝ) := fun v ↦ nonneg_of_mul_nonneg_left
    ((signlessLap_eigenvalue_eq heig v).symm ▸ Finset.sum_nonneg fun w _ ↦ (hx_pos w).le)
    (hx_pos v)
  have hdeg_W : ∀ v ∈ W, q ≤ 3 * (G.degree v : ℝ) := fun v hv ↦ by
    have h1 := mul_le_mul_of_nonneg_left (Finset.mem_filter.mp hv).2 (hq_sub_nn v)
    have h2 : ∑ w ∈ G.neighborFinset v, x w ≤ (G.degree v : ℝ) * x uStar := by
      simpa only [Finset.sum_const, card_neighborFinset_eq_degree, nsmul_eq_mul] using
        Finset.sum_le_sum (s := G.neighborFinset v) fun w _ ↦ huStar w
    rw [signlessLap_eigenvalue_eq heig v] at h1; nlinarith
  have hW_card_le : W.card ≤ 6 := by
    have hsum : (W.card : ℝ) * q ≤ 6 * (m : ℝ) := by
      have hhand : (∑ v : V, (G.degree v : ℝ)) = 2 * (m : ℝ) := by
        exact_mod_cast G.sum_degrees_eq_twice_card_edges.trans (by rw [hm_edges])
      have hle1 : (W.card : ℝ) * q ≤ 3 * ∑ v ∈ W, (G.degree v : ℝ) := by
        simpa only [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum] using Finset.sum_le_sum hdeg_W
      have hle2 : ∑ v ∈ W, (G.degree v : ℝ) ≤ ∑ v : V, (G.degree v : ℝ) :=
        Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.cast_nonneg _
      linarith
    by_contra h7
    have h7' : (7 : ℝ) ≤ (W.card : ℝ) := by exact_mod_cast (show 7 ≤ W.card by omega)
    nlinarith
  have hnbr_sum_le : ∀ v ∈ W,
      ∑ w ∈ G.neighborFinset v, x w ≤ ((G.degree v : ℝ) + 5) / 2 * x uStar := fun v hv ↦ by
    let Nv := G.neighborFinset v; let N₁ := Nv.filter (· ∈ W); let N₂ := Nv.filter (· ∉ W)
    have hsplit := (Finset.sum_filter_add_sum_filter_not Nv (· ∈ W) x).symm
    have h1 : ∑ w ∈ N₁, x w ≤ (N₁.card : ℝ) * x uStar := by
      simpa only [Finset.sum_const, nsmul_eq_mul] using
        Finset.sum_le_sum (s := N₁) fun w _ ↦ huStar w
    have h2 : ∑ w ∈ N₂, x w ≤ (N₂.card : ℝ) * (x uStar / 2) := by
      have hle_sum : ∑ w ∈ N₂, x w ≤ ∑ _w ∈ N₂, (x uStar / 2) :=
        Finset.sum_le_sum fun w hw ↦ by
          have hw' := (Finset.mem_filter.mp hw).2
          simp only [W, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hw'; exact hw'.le
      simpa only [Finset.sum_const, nsmul_eq_mul] using hle_sum
    have hcard_partR : (N₁.card : ℝ) + (N₂.card : ℝ) = (G.degree v : ℝ) := by
      exact_mod_cast (Finset.card_filter_add_card_filter_not (s := Nv) (· ∈ W)).trans
        (G.card_neighborFinset_eq_degree v)
    have hsub_erase : N₁ ⊆ W.erase v := fun w hw ↦ by
      obtain ⟨hwN, hwW⟩ := Finset.mem_filter.mp hw
      refine Finset.mem_erase.mpr ⟨fun hwv ↦ ?_, hwW⟩
      rw [hwv] at hwN; exact G.notMem_neighborFinset_self v hwN
    have hinter_le5 : (N₁.card : ℝ) ≤ 5 := by
      have hle := Finset.card_le_card hsub_erase
      rw [Finset.card_erase_of_mem hv] at hle; exact_mod_cast (show N₁.card ≤ 5 by omega)
    rw [hsplit]; nlinarith
  have hduStar : 2 * q - 5 ≤ 3 * (G.degree uStar : ℝ) := by
    have h := (signlessLap_eigenvalue_eq heig uStar).trans_le (hnbr_sum_le uStar huStar_W)
    nlinarith
  have hdu : q - 5 ≤ 2 * (G.degree u : ℝ) := by
    have h0 := mul_le_mul_of_nonneg_left hge' (hq_sub_nn u)
    have h := (h0.trans_eq (signlessLap_eigenvalue_eq heig u)).trans (hnbr_sum_le u hu_W); nlinarith
  have hd_sum : (G.degree uStar : ℝ) + (G.degree u : ℝ) ≤ (m : ℝ) + 1 := by
    exact_mod_cast (degree_add_degree_le_card_edgeFinset_add_one (G := G) hu.symm).trans
      (by rw [hm_edges])
  linarith

end Claim6

end Papers.arxiv_2601_17726
