module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tapa Manna, Supriyo Dutta, Baby
   Bhattacharya, "Structural and Spectral Properties of Prime Order Element Graph of Finite
   Abelian Groups", arXiv:2603.19669, https://arxiv.org/abs/2603.19669v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_19669.Defs

/-!
# Prime Order Element Graphs of Cyclic $2$-Power Groups

Formalization of Section 5 of `arXiv:2603.19669v1` (*Structural and Spectral Properties of Prime
Order Element Graph of Finite Abelian Groups*) on `poeAddGraph (ZMod (2 ^ n))` (`2 ≤ n`, with
adjacency characterization for `1 ≤ n`):

- **Adjacency & isolated vertices**:
  `poeAddGraph_zmod_two_pow_adj_iff`, `poeAddGraph_zmod_two_pow_degree_eq_zero_iff`,
  `poeAddGraph_zmod_two_pow_isolated_iff` (`±(2 ^ (n - 2))`),
  `poeAddGraph_zmod_two_pow_degree_eq_one_iff`, `poeAddGraph_zmod_two_pow_adj_partner`.
- **Component decomposition & graph isomorphism**:
  `poeAddGraph_zmod_two_pow_component_isolated`, `poeAddGraph_zmod_two_pow_component_edge`,
  `copiesK2`, `zmodTwoPowFiberEquiv`, `zmodTwoPowComponentEquiv`, `poeAddGraphZModTwoPowIso`
  (`(2 ^ (n - 1) - 1)` copies of `K_2` and `2` isolated vertices), and
  `poeAddGraph_zmod_two_pow_card_components`.
- **Spectral theorem** (Section 5 Theorem, lines 1059–1061):
  `poeAddGraph_zmod_two_pow_charpoly`, `poeAddGraph_zmod_two_pow_spectrumMultiset`,
  `poeGraph_spectrumMultiset_of_mulEquiv_zmod_two_pow`, and exact `eigenvalueMultiplicity`
  formulas.
- **Concrete checks** (Figure 3): `fig3_zmod_four_structure`,
  `fig3_zmod_four_spectrum`, `fig3_zmod_eight_structure`, `fig3_zmod_eight_spectrum`.
- **Boundary case `n = 1` (`ZMod 2`)**: `poeAddGraph_zmod_two_eq_top`,
  `poeAddGraphZModTwoIsoTop`, `poeAddGraph_zmod_two_connected`,
  `poeAddGraph_zmod_two_charpoly`, `poeAddGraph_zmod_two_spectrumMultiset`, and
  `poeGraph_spectrumMultiset_of_mulEquiv_zmod_two`.

## Formalization Notes

- `POE_GROUP_WISE.tex`, Lemma `\label{order 2^n}` (lines 1036–1038) and the Section 5 Theorem
  (lines 1059–1061) omit the hypothesis `2 ≤ n` and fail at `n = 1`: `poeAddGraph (ZMod 2)` is
  the connected complete graph `K_2` with `0` isolated vertices and spectrum `{1, -1}` rather than
  `2` isolated vertices and spectrum `{0, 0}`. The repaired `n = 1` boundary characterization is
  proved in this module and the `n = 1` counterexample is proved in `ErrataCounterexamples.lean`.
-/

public section

namespace Papers.arxiv_2603_19669

open Polynomial
open scoped Papers.arxiv_2603_19669

private lemma ncard_components_of_filter_uniform_card {V : Type*} [Fintype V]
    {G : SimpleGraph V} (P : V → Prop) [DecidablePred P] (m : ℕ) (hm : 0 < m)
    (hclosed : ∀ u, P u → ∀ v, G.Adj u v → P v)
    (hcard : ∀ u, P u → Nat.card (G.connectedComponentMk u) = m) :
    m ∣ (Finset.univ.filter P).card ∧
      Nat.card {c : G.ConnectedComponent // ∃ u, P u ∧ G.connectedComponentMk u = c} =
        (Finset.univ.filter P).card / m := by
  let T := Finset.univ.filter P
  have hc := ncard_components_of_closed_uniform_card T m hm
    (fun u hu v hadj ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hclosed u (Finset.mem_filter.mp hu).2 v hadj⟩)
    (fun u hu ↦ hcard u (Finset.mem_filter.mp hu).2)
  have heq : {c : G.ConnectedComponent // ∃ u ∈ T, G.connectedComponentMk u = c} ≃
      {c : G.ConnectedComponent // ∃ u, P u ∧ G.connectedComponentMk u = c} :=
    { toFun := fun ⟨c, hc'⟩ ↦ ⟨c, by
        obtain ⟨u, hu, rfl⟩ := hc'; exact ⟨u, (Finset.mem_filter.mp hu).2, rfl⟩⟩
      invFun := fun ⟨c, hc'⟩ ↦ ⟨c, by
        obtain ⟨u, hu, rfl⟩ := hc'
        exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩, rfl⟩⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  exact ⟨hc.1, by rw [← Nat.card_congr heq, hc.2]⟩

/-! ### 1. Section 5: Structural and Spectral Properties of $\Gamma(\mathbb{Z}_{2^n})$ -/

section ZModTwoPow

/-- Adjacency characterization in `poeAddGraph (ZMod (2 ^ n))` for `1 ≤ n`: two distinct
elements `x` and `y` are adjacent iff `x + y = ((2 ^ (n - 1) : ℕ) : ZMod (2 ^ n))`. -/
theorem poeAddGraph_zmod_two_pow_adj_iff {n : ℕ} (hn : 1 ≤ n) (x y : ZMod (2 ^ n)) :
    (poeAddGraph (ZMod (2 ^ n))).Adj x y ↔
      x ≠ y ∧ x + y = ((2 ^ (n - 1) : ℕ) : ZMod (2 ^ n)) := by
  rw [poeAddGraph_adj]
  refine and_congr Iff.rfl ⟨fun hp ↦ ?_, fun hxy ↦ ?_⟩
  · have hdvd : addOrderOf (x + y) ∣ 2 ^ n := by
      simpa [ZMod.card] using addOrderOf_dvd_card (x := x + y)
    have h2 : addOrderOf (x + y) = 2 :=
      (Nat.prime_two.eq_one_or_self_of_dvd _ (hp.dvd_of_dvd_pow hdvd)).resolve_left hp.ne_one
    exact (addOrderOf_eq_two_zmod_two_pow_iff hn (x + y)).mp h2
  · rw [hxy, (addOrderOf_eq_two_zmod_two_pow_iff hn _).mpr rfl]
    exact Nat.prime_two

private lemma two_nsmul_zmod_two_pow_eq_iff {n : ℕ} (hn : 2 ≤ n) (x : ZMod (2 ^ n)) :
    2 • x = ((2 ^ (n - 1) : ℕ) : ZMod (2 ^ n)) ↔ addOrderOf x = 4 := by
  let c : ZMod (2 ^ n) := ((2 ^ (n - 1) : ℕ) : ZMod (2 ^ n))
  have hc_ord : addOrderOf c = 2 := (addOrderOf_eq_two_zmod_two_pow_iff (by omega) c).mpr rfl
  have hc_ne : c ≠ 0 := fun h0 ↦ by rw [h0, addOrderOf_zero] at hc_ord; omega
  have hc_two : 2 • c = 0 := addOrderOf_dvd_iff_nsmul_eq_zero.mp (by rw [hc_ord])
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · have h4 : (2 ^ 2) • x = 0 := by
      rw [show (2 ^ 2 : ℕ) = 2 * 2 by norm_num, mul_nsmul, hx]; exact hc_two
    obtain ⟨m, hm, hord⟩ :=
      (Nat.dvd_prime_pow Nat.prime_two).mp (addOrderOf_dvd_iff_nsmul_eq_zero.mpr h4)
    have hm2 : m = 2 := by
      by_contra hne
      have h2x : 2 • x = 0 := by
        rw [← addOrderOf_dvd_iff_nsmul_eq_zero, hord]
        exact Nat.pow_dvd_pow 2 (by omega : m ≤ 1)
      exact hc_ne (hx.symm.trans h2x)
    simpa [hm2] using hord
  · have h2ne : 2 • x ≠ 0 := fun h0 ↦ by
      have := addOrderOf_dvd_iff_nsmul_eq_zero.mpr h0; rw [hx] at this; omega
    have h4 : 2 • (2 • x) = 0 := by
      rw [← mul_nsmul, show 2 * 2 = 4 by norm_num, ← hx]; exact addOrderOf_nsmul_eq_zero x
    have hord : addOrderOf (2 • x) = 2 :=
      (Nat.prime_two.eq_one_or_self_of_dvd _
        (addOrderOf_dvd_iff_nsmul_eq_zero.mpr h4)).resolve_left
        (fun h1 ↦ h2ne (AddMonoid.addOrderOf_eq_one_iff.mp h1))
    exact (addOrderOf_eq_two_zmod_two_pow_iff (by omega) (2 • x)).mp hord

private lemma eq_sub_self_zmod_two_pow_iff {n : ℕ} (hn : 2 ≤ n) (x : ZMod (2 ^ n)) :
    x = ((2 ^ (n - 1) : ℕ) : ZMod (2 ^ n)) - x ↔ addOrderOf x = 4 := by
  rw [eq_sub_iff_add_eq, ← two_nsmul, two_nsmul_zmod_two_pow_eq_iff hn]

private lemma neighborFinset_zmod_two_pow_of_order_four {n : ℕ} (hn : 2 ≤ n) {x : ZMod (2 ^ n)}
    (hx : addOrderOf x = 4) :
    (poeAddGraph (ZMod (2 ^ n))).neighborFinset x = ∅ := by
  ext y
  rw [SimpleGraph.mem_neighborFinset, poeAddGraph_zmod_two_pow_adj_iff (by omega)]
  simp only [Finset.notMem_empty, iff_false, not_and]
  intro hne hsum
  have hy : y = x := by
    rw [eq_sub_of_add_eq' hsum, ← (eq_sub_self_zmod_two_pow_iff hn x).mpr hx]
  exact hne hy.symm

private lemma neighborFinset_zmod_two_pow_of_ne_four {n : ℕ} (hn : 2 ≤ n) {x : ZMod (2 ^ n)}
    (hx : addOrderOf x ≠ 4) :
    (poeAddGraph (ZMod (2 ^ n))).neighborFinset x =
      {((2 ^ (n - 1) : ℕ) : ZMod (2 ^ n)) - x} := by
  ext y
  rw [SimpleGraph.mem_neighborFinset, poeAddGraph_zmod_two_pow_adj_iff (by omega),
    Finset.mem_singleton]
  exact ⟨fun ⟨_, hsum⟩ ↦ eq_sub_of_add_eq' hsum,
    fun hy ↦ hy ▸ ⟨fun hs ↦ hx ((eq_sub_self_zmod_two_pow_iff hn x).mp hs), add_sub_cancel _ _⟩⟩

/-- In `poeAddGraph (ZMod (2 ^ n))` (`2 ≤ n`), a vertex is isolated (`degree = 0`) iff its
additive order is `4`. -/
theorem poeAddGraph_zmod_two_pow_degree_eq_zero_iff {n : ℕ} (hn : 2 ≤ n) (x : ZMod (2 ^ n)) :
    (poeAddGraph (ZMod (2 ^ n))).degree x = 0 ↔ addOrderOf x = 4 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  by_cases hx : addOrderOf x = 4
  · simp [neighborFinset_zmod_two_pow_of_order_four hn hx, hx]
  · simp [neighborFinset_zmod_two_pow_of_ne_four hn hx, hx]

/-- In `poeAddGraph (ZMod (2 ^ n))` (`2 ≤ n`), the isolated vertices are precisely
`±(2 ^ (n - 2))`. -/
theorem poeAddGraph_zmod_two_pow_isolated_iff {n : ℕ} (hn : 2 ≤ n) (x : ZMod (2 ^ n)) :
    (poeAddGraph (ZMod (2 ^ n))).degree x = 0 ↔
      x = ((2 ^ (n - 2) : ℕ) : ZMod (2 ^ n)) ∨
        x = -((2 ^ (n - 2) : ℕ) : ZMod (2 ^ n)) := by
  rw [poeAddGraph_zmod_two_pow_degree_eq_zero_iff hn, addOrderOf_eq_four_zmod_two_pow_iff hn]

/-- In `poeAddGraph (ZMod (2 ^ n))` (`2 ≤ n`), a vertex has degree `1` iff its additive order
is not `4`. -/
theorem poeAddGraph_zmod_two_pow_degree_eq_one_iff {n : ℕ} (hn : 2 ≤ n) (x : ZMod (2 ^ n)) :
    (poeAddGraph (ZMod (2 ^ n))).degree x = 1 ↔ addOrderOf x ≠ 4 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  by_cases hx : addOrderOf x = 4
  · simp [neighborFinset_zmod_two_pow_of_order_four hn hx, hx]
  · simp [neighborFinset_zmod_two_pow_of_ne_four hn hx, hx]

/-- Every vertex `x : ZMod (2 ^ n)` (`2 ≤ n`) of order `≠ 4` is adjacent to
`((2 ^ (n - 1) : ℕ) : ZMod (2 ^ n)) - x`. -/
theorem poeAddGraph_zmod_two_pow_adj_partner {n : ℕ} (hn : 2 ≤ n) {x : ZMod (2 ^ n)}
    (hx : addOrderOf x ≠ 4) :
    (poeAddGraph (ZMod (2 ^ n))).Adj x (((2 ^ (n - 1) : ℕ) : ZMod (2 ^ n)) - x) := by
  rw [poeAddGraph_zmod_two_pow_adj_iff (by omega)]
  exact ⟨fun h ↦ hx ((eq_sub_self_zmod_two_pow_iff hn x).mp h), add_sub_cancel _ _⟩

/-- For `2 ≤ n` and an element `x : ZMod (2 ^ n)` of order `4`, its connected component in
`poeAddGraph (ZMod (2 ^ n))` is the singleton `{x}` of cardinality `1`, isomorphic to the
single-vertex graph `⊥ : SimpleGraph Unit`. -/
theorem poeAddGraph_zmod_two_pow_component_isolated {n : ℕ} (hn : 2 ≤ n) {x : ZMod (2 ^ n)}
    (hx : addOrderOf x = 4) :
    ((poeAddGraph (ZMod (2 ^ n))).connectedComponentMk x).supp = {x} ∧
      Nat.card ((poeAddGraph (ZMod (2 ^ n))).connectedComponentMk x) = 1 ∧
        Nonempty (((poeAddGraph (ZMod (2 ^ n))).connectedComponentMk x).toSimpleGraph ≃g
          (⊥ : SimpleGraph Unit)) := by
  let G := poeAddGraph (ZMod (2 ^ n))
  have hclosed : ∀ ⦃u v : ZMod (2 ^ n)⦄, u ∈ ({x} : Set (ZMod (2 ^ n))) → G.Adj u v →
      v ∈ ({x} : Set (ZMod (2 ^ n))) := by
    intro u v hu hadj; subst hu
    have hmem : v ∈ G.neighborFinset u := (G.mem_neighborFinset u v).mpr hadj
    rw [neighborFinset_zmod_two_pow_of_order_four hn hx] at hmem
    exact absurd hmem (Finset.notMem_empty v)
  have hconn : (G.induce ({x} : Set (ZMod (2 ^ n)))).Connected :=
    ⟨fun ⟨_, hu⟩ ⟨_, hv⟩ ↦ by subst hu hv; exact SimpleGraph.Reachable.refl _⟩
  let eUnit : ({x} : Set (ZMod (2 ^ n))) ≃ Unit :=
    { toFun := fun _ ↦ (), invFun := fun _ ↦ ⟨x, rfl⟩
      left_inv := fun ⟨_, hu⟩ ↦ Subtype.ext hu.symm, right_inv := fun () ↦ rfl }
  have hiso : (G.connectedComponentMk x).toSimpleGraph ≃g (⊥ : SimpleGraph Unit) :=
    (connectedComponentToSimpleGraphIsoOfClosed hconn hclosed rfl).trans
      { toEquiv := eUnit
        map_rel_iff' := fun {u v} ↦ by
          rcases u with ⟨u, hu⟩; rcases v with ⟨v, hv⟩; subst hu hv
          simp [SimpleGraph.irrefl] }
  exact ⟨connectedComponent_supp_eq_of_closed hconn hclosed rfl,
    by rw [Nat.card_congr hiso.toEquiv, Nat.card_unique], ⟨hiso⟩⟩

/-- For `2 ≤ n` and an element `x : ZMod (2 ^ n)` of order `≠ 4`, its connected component in
`poeAddGraph (ZMod (2 ^ n))` is the `2`-element set `{x, 2 ^ (n - 1) - x}` isomorphic to
`SimpleGraph.pathGraph 2`. -/
theorem poeAddGraph_zmod_two_pow_component_edge {n : ℕ} (hn : 2 ≤ n) {x : ZMod (2 ^ n)}
    (hx : addOrderOf x ≠ 4) :
    ((poeAddGraph (ZMod (2 ^ n))).connectedComponentMk x).supp =
        {x, ((2 ^ (n - 1) : ℕ) : ZMod (2 ^ n)) - x} ∧
      Nat.card ((poeAddGraph (ZMod (2 ^ n))).connectedComponentMk x) = 2 ∧
        Nonempty (((poeAddGraph (ZMod (2 ^ n))).connectedComponentMk x).toSimpleGraph ≃g
          SimpleGraph.pathGraph 2) := by
  let G := poeAddGraph (ZMod (2 ^ n))
  let c : ZMod (2 ^ n) := ((2 ^ (n - 1) : ℕ) : ZMod (2 ^ n))
  let y : ZMod (2 ^ n) := c - x
  let S : Set (ZMod (2 ^ n)) := {x, y}
  have hne : x ≠ y := fun h ↦ hx ((eq_sub_self_zmod_two_pow_iff hn x).mp h)
  have hy_ord : addOrderOf y ≠ 4 := fun hy4 ↦ hne
    (((eq_sub_self_zmod_two_pow_iff hn y).mpr hy4).trans (sub_sub_cancel c x)).symm
  have hadj_xy : G.Adj x y := poeAddGraph_zmod_two_pow_adj_partner hn hx
  have hclosed : ∀ ⦃u v : ZMod (2 ^ n)⦄, u ∈ S → G.Adj u v → v ∈ S := by
    intro u v hu hadj
    have hv : v ∈ G.neighborFinset u := (G.mem_neighborFinset u v).mpr hadj
    rcases hu with rfl | rfl
    · rw [neighborFinset_zmod_two_pow_of_ne_four hn hx, Finset.mem_singleton] at hv
      exact Or.inr hv
    · rw [neighborFinset_zmod_two_pow_of_ne_four hn hy_ord, Finset.mem_singleton] at hv
      rw [sub_sub_cancel c x] at hv; exact Or.inl hv
  have hconn : (G.induce S).Connected := ⟨fun ⟨_, hu⟩ ⟨_, hv⟩ ↦ by
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact SimpleGraph.Reachable.refl _
    · exact SimpleGraph.Adj.reachable hadj_xy
    · exact SimpleGraph.Adj.reachable hadj_xy.symm
    · exact SimpleGraph.Reachable.refl _⟩
  let eS : S ≃ Fin 2 :=
    { toFun := fun u ↦ if u.1 = x then 0 else 1
      invFun := fun i ↦ if i = 0 then ⟨x, Or.inl rfl⟩ else ⟨y, Or.inr rfl⟩
      left_inv := fun ⟨_, hu⟩ ↦ by rcases hu with rfl | rfl <;> simp [hne.symm]
      right_inv := fun i ↦ by fin_cases i <;> simp [hne.symm] }
  have hiso : (G.connectedComponentMk x).toSimpleGraph ≃g SimpleGraph.pathGraph 2 := by
    refine (connectedComponentToSimpleGraphIsoOfClosed hconn hclosed (Or.inl rfl)).trans ⟨eS, ?_⟩
    intro ⟨_, hu⟩ ⟨_, hv⟩
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
      simp [eS, hne.symm, hadj_xy, hadj_xy.symm, SimpleGraph.pathGraph_adj]
  exact ⟨connectedComponent_supp_eq_of_closed hconn hclosed (Or.inl rfl),
    by rw [Nat.card_congr hiso.toEquiv, Nat.card_fin], ⟨hiso⟩⟩

private abbrev pairRep (n : ℕ) : Type :=
  {x : ZMod (2 ^ n) // x.val < (((2 ^ (n - 1) : ℕ) : ZMod (2 ^ n)) - x).val}

private def pairPartitionEquiv {n : ℕ} (hn : 2 ≤ n) :
    ZMod (2 ^ n) ≃ (pairRep n ⊕ pairRep n) ⊕ Fin 2 :=
  let c : ZMod (2 ^ n) := ((2 ^ (n - 1) : ℕ) : ZMod (2 ^ n))
  let a : ZMod (2 ^ n) := ((2 ^ (n - 2) : ℕ) : ZMod (2 ^ n))
  have ha_ord : addOrderOf a = 4 := (addOrderOf_eq_four_zmod_two_pow_iff hn a).mpr (Or.inl rfl)
  have hna_ord : addOrderOf (-a) = 4 := by simpa using ha_ord
  have ha_val : a.val = (c - a).val :=
    congrArg ZMod.val ((eq_sub_self_zmod_two_pow_iff hn a).mpr ha_ord)
  have hna_val : (-a).val = (c - -a).val :=
    congrArg ZMod.val ((eq_sub_self_zmod_two_pow_iff hn (-a)).mpr hna_ord)
  have hne_a : -a ≠ a := fun h ↦ by
    have h2 : 2 • a = 0 := by rw [two_nsmul]; exact eq_neg_iff_add_eq_zero.mp h.symm
    have hdvd : 4 ∣ 2 := ha_ord ▸ addOrderOf_dvd_iff_nsmul_eq_zero.mpr h2
    omega
  { toFun := fun x ↦
      if h1 : x.val < (c - x).val then .inl (.inl ⟨x, h1⟩)
      else if h2 : (c - x).val < x.val then .inl (.inr ⟨c - x, by simpa [c] using h2⟩)
      else .inr (if x = a then 0 else 1)
    invFun := fun
      | .inl (.inl p) => p.1
      | .inl (.inr p) => c - p.1
      | .inr 0 => a
      | .inr 1 => -a
    left_inv := fun x ↦ by
      by_cases h1 : x.val < (c - x).val
      · simp [h1]
      · by_cases h2 : (c - x).val < x.val
        · simp [h1, h2, sub_sub_cancel]
        · have hself : x = c - x := ZMod.val_injective (2 ^ n) (by omega)
          rcases (addOrderOf_eq_four_zmod_two_pow_iff hn x).mp
            ((eq_sub_self_zmod_two_pow_iff hn x).mp hself) with hxa | hxna
          · rw [show x = a from hxa]
            dsimp only
            simp only [show ¬ a.val < (c - a).val by omega,
              show ¬ (c - a).val < a.val by omega, ↓reduceDIte, ↓reduceIte]
          · rw [show x = -a from hxna]
            dsimp only
            simp only [show ¬ (-a).val < (c - -a).val by omega,
              show ¬ (c - -a).val < (-a).val by omega, ↓reduceDIte, hne_a, ↓reduceIte]
    right_inv := fun
      | .inl (.inl p) => by
        have hp : p.1.val < (c - p.1).val := p.2
        dsimp only; simp only [hp, ↓reduceDIte]
      | .inl (.inr p) => by
        have hp : p.1.val < (c - p.1).val := p.2
        have h1 : ¬ (c - p.1).val < (c - (c - p.1)).val := by rw [sub_sub_cancel]; omega
        have h2 : (c - (c - p.1)).val < (c - p.1).val := by rw [sub_sub_cancel]; exact hp
        dsimp only; simp only [h1, h2, ↓reduceDIte, Sum.inl.injEq, Sum.inr.injEq]
        exact Subtype.ext (sub_sub_cancel c p.1)
      | .inr 0 => by
        dsimp only
        simp only [show ¬ a.val < (c - a).val by omega,
          show ¬ (c - a).val < a.val by omega, ↓reduceDIte, ↓reduceIte]
      | .inr 1 => by
        dsimp only
        simp only [show ¬ (-a).val < (c - -a).val by omega,
          show ¬ (c - -a).val < (-a).val by omega, ↓reduceDIte, hne_a, ↓reduceIte] }

private lemma card_pairRep {n : ℕ} (hn : 2 ≤ n) :
    Fintype.card (pairRep n) = 2 ^ (n - 1) - 1 := by
  have hcard := Fintype.card_congr (pairPartitionEquiv hn)
  rw [ZMod.card, Fintype.card_sum, Fintype.card_sum, Fintype.card_fin] at hcard
  have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
    rw [mul_comm, ← pow_succ, Nat.sub_add_cancel (by omega)]
  omega

/-- Disjoint union of `m` copies of `K_2` on `Fin m × Fin 2`. -/
def copiesK2 (m : ℕ) : SimpleGraph (Fin m × Fin 2) where
  Adj u v := u.1 = v.1 ∧ u.2 ≠ v.2
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.2 rfl⟩

/-- Adjacency characterization in `copiesK2 m`. -/
@[simp, grind =]
theorem copiesK2_adj (m : ℕ) (u v : Fin m × Fin 2) :
    (copiesK2 m).Adj u v ↔ u.1 = v.1 ∧ u.2 ≠ v.2 := Iff.rfl

/-- Fiber types for the connected-component decomposition of `poeAddGraph (ZMod (2 ^ n))`:
`Fin 2` on the `2 ^ (n - 1) - 1` edge components and `Unit` on the `2` isolated vertices. -/
abbrev zmodTwoPowFiber (n : ℕ) : Fin (2 ^ (n - 1) - 1) ⊕ Fin 2 → Type
  | .inl _ => Fin 2
  | .inr _ => Unit

/-- `Fintype` instance for `zmodTwoPowFiber`. -/
scoped instance instFintypeZModTwoPowFiber (n : ℕ) :
    ∀ i : Fin (2 ^ (n - 1) - 1) ⊕ Fin 2, Fintype (zmodTwoPowFiber n i)
  | .inl _ => inferInstanceAs (Fintype (Fin 2))
  | .inr _ => inferInstanceAs (Fintype Unit)

/-- `DecidableEq` instance for `zmodTwoPowFiber`. -/
scoped instance instDecidableEqZModTwoPowFiber (n : ℕ) :
    ∀ i : Fin (2 ^ (n - 1) - 1) ⊕ Fin 2, DecidableEq (zmodTwoPowFiber n i)
  | .inl _ => inferInstanceAs (DecidableEq (Fin 2))
  | .inr _ => inferInstanceAs (DecidableEq Unit)

/-- Fiber graphs for `poeAddGraph (ZMod (2 ^ n))`: `SimpleGraph.pathGraph 2` on each `K_2`
fiber and `⊥ : SimpleGraph Unit` on each isolated fiber. -/
abbrev zmodTwoPowFiberGraph (n : ℕ) : ∀ i, SimpleGraph (zmodTwoPowFiber n i)
  | .inl _ => SimpleGraph.pathGraph 2
  | .inr _ => (⊥ : SimpleGraph Unit)

/-- `DecidableRel` instance for adjacency in `zmodTwoPowFiberGraph`. -/
scoped instance instDecidableRelZModTwoPowFiberGraphAdj (n : ℕ) :
    ∀ i : Fin (2 ^ (n - 1) - 1) ⊕ Fin 2, DecidableRel (zmodTwoPowFiberGraph n i).Adj
  | .inl _ => inferInstanceAs (DecidableRel (SimpleGraph.pathGraph 2).Adj)
  | .inr _ => inferInstanceAs (DecidableRel (⊥ : SimpleGraph Unit).Adj)

/-- Explicit component-decomposition fiber equivalence
`ZMod (2 ^ n) ≃ Σ i : Fin (2 ^ (n - 1) - 1) ⊕ Fin 2, zmodTwoPowFiber n i` for `2 ≤ n`. -/
noncomputable def zmodTwoPowFiberEquiv {n : ℕ} (hn : 2 ≤ n) :
    ZMod (2 ^ n) ≃ Σ i : Fin (2 ^ (n - 1) - 1) ⊕ Fin 2, zmodTwoPowFiber n i :=
  let ePair : pairRep n ≃ Fin (2 ^ (n - 1) - 1) := Fintype.equivFinOfCardEq (card_pairRep hn)
  let eMid : (pairRep n ⊕ pairRep n) ⊕ Fin 2 ≃
      Σ i : Fin (2 ^ (n - 1) - 1) ⊕ Fin 2, zmodTwoPowFiber n i :=
    { toFun := fun
        | .inl (.inl p) => ⟨.inl (ePair p), (0 : Fin 2)⟩
        | .inl (.inr p) => ⟨.inl (ePair p), (1 : Fin 2)⟩
        | .inr j => ⟨.inr j, ()⟩
      invFun := fun
        | ⟨.inl k, (a : Fin 2)⟩ =>
          if a = 0 then .inl (.inl (ePair.symm k)) else .inl (.inr (ePair.symm k))
        | ⟨.inr j, _⟩ => .inr j
      left_inv := fun
        | .inl (.inl _) => by simp
        | .inl (.inr _) => by simp
        | .inr _ => rfl
      right_inv := fun
        | ⟨.inl _, (a : Fin 2)⟩ => by fin_cases a <;> simp
        | ⟨.inr _, ()⟩ => rfl }
  (pairPartitionEquiv hn).trans eMid

/-- Explicit equivalence `ZMod (2 ^ n) ≃ (Fin (2 ^ (n - 1) - 1) × Fin 2) ⊕ (Fin 2 × Unit)`
for `2 ≤ n`. -/
noncomputable def zmodTwoPowComponentEquiv {n : ℕ} (hn : 2 ≤ n) :
    ZMod (2 ^ n) ≃ (Fin (2 ^ (n - 1) - 1) × Fin 2) ⊕ (Fin 2 × Unit) :=
  (zmodTwoPowFiberEquiv hn).trans
    { toFun := fun | ⟨.inl k, a⟩ => .inl (k, a) | ⟨.inr j, u⟩ => .inr (j, u)
      invFun := fun | .inl (k, a) => ⟨.inl k, a⟩ | .inr (j, u) => ⟨.inr j, u⟩
      left_inv := fun | ⟨.inl _, _⟩ => rfl | ⟨.inr _, _⟩ => rfl
      right_inv := fun | .inl (_, _) => rfl | .inr (_, _) => rfl }

private lemma zmodTwoPowFiberEquiv_within {n : ℕ} (hn : 2 ≤ n) {u v : ZMod (2 ^ n)}
    (huv : (poeAddGraph (ZMod (2 ^ n))).Adj u v) :
    (zmodTwoPowFiberEquiv hn u).1 = (zmodTwoPowFiberEquiv hn v).1 := by
  obtain ⟨hne, hsum⟩ := (poeAddGraph_zmod_two_pow_adj_iff (by omega) u v).mp huv
  have hv_eq : v = ((2 ^ (n - 1) : ℕ) : ZMod (2 ^ n)) - u := eq_sub_of_add_eq' hsum
  have hu_eq : u = ((2 ^ (n - 1) : ℕ) : ZMod (2 ^ n)) - v := eq_sub_of_add_eq hsum
  have hval_ne : u.val ≠ v.val := fun h ↦ hne (ZMod.val_injective (2 ^ n) h)
  rcases lt_or_gt_of_ne hval_ne with hlt | hgt
  · have h1 : u.val < (((2 ^ (n - 1) : ℕ) : ZMod (2 ^ n)) - u).val := by simpa [hv_eq] using hlt
    have h2 : ¬ v.val < (((2 ^ (n - 1) : ℕ) : ZMod (2 ^ n)) - v).val := by rw [← hu_eq]; omega
    have h3 : (((2 ^ (n - 1) : ℕ) : ZMod (2 ^ n)) - v).val < v.val := by rw [← hu_eq]; exact hlt
    dsimp [zmodTwoPowFiberEquiv, pairPartitionEquiv]
    simp only [h1, h2, h3, ↓reduceDIte]; congr 2; exact Subtype.ext hu_eq
  · have h1 : ¬ u.val < (((2 ^ (n - 1) : ℕ) : ZMod (2 ^ n)) - u).val := by rw [← hv_eq]; omega
    have h2 : (((2 ^ (n - 1) : ℕ) : ZMod (2 ^ n)) - u).val < u.val := by rw [← hv_eq]; exact hgt
    have h3 : v.val < (((2 ^ (n - 1) : ℕ) : ZMod (2 ^ n)) - v).val := by simpa [hu_eq] using hgt
    dsimp [zmodTwoPowFiberEquiv, pairPartitionEquiv]
    simp only [h1, h2, h3, ↓reduceDIte]; congr 2; exact Subtype.ext hv_eq.symm

private lemma zmodTwoPowFiberEquiv_within' {n : ℕ} (hn : 2 ≤ n)
    (i : Fin (2 ^ (n - 1) - 1) ⊕ Fin 2) (w₁ w₂ : zmodTwoPowFiber n i) :
    (poeAddGraph (ZMod (2 ^ n))).Adj
      ((zmodTwoPowFiberEquiv hn).symm ⟨i, w₁⟩)
      ((zmodTwoPowFiberEquiv hn).symm ⟨i, w₂⟩) ↔
        (zmodTwoPowFiberGraph n i).Adj w₁ w₂ := by
  rcases i with k | j
  · let ePair : pairRep n ≃ Fin (2 ^ (n - 1) - 1) := Fintype.equivFinOfCardEq (card_pairRep hn)
    let p : pairRep n := ePair.symm k
    let c : ZMod (2 ^ n) := ((2 ^ (n - 1) : ℕ) : ZMod (2 ^ n))
    have hne : p.1 ≠ c - p.1 := fun h ↦ by
      have hp : p.1.val < (c - p.1).val := p.2
      have hv : p.1.val = (c - p.1).val := congrArg ZMod.val h
      omega
    have hadj01 : (poeAddGraph (ZMod (2 ^ n))).Adj p.1 (c - p.1) := by
      rw [poeAddGraph_zmod_two_pow_adj_iff (by omega)]; exact ⟨hne, add_sub_cancel _ _⟩
    have hs (a : Fin 2) :
        (zmodTwoPowFiberEquiv hn).symm ⟨.inl k, a⟩ = if a = 0 then p.1 else c - p.1 := by
      fin_cases a <;> simp [zmodTwoPowFiberEquiv, pairPartitionEquiv, ePair, p, c]
    rw [hs w₁, hs w₂]
    fin_cases w₁ <;> fin_cases w₂ <;> simp only [Fin.isValue]
    · exact iff_of_false ((poeAddGraph _).irrefl) (by simp)
    · exact iff_of_true hadj01 (by simp [SimpleGraph.pathGraph_adj])
    · exact iff_of_true hadj01.symm (by simp [SimpleGraph.pathGraph_adj])
    · exact iff_of_false ((poeAddGraph _).irrefl) (by simp)
  · cases w₁; cases w₂; simp [SimpleGraph.irrefl]

/-- Graph isomorphism realizing `poeAddGraph (ZMod (2 ^ n))` (`2 ≤ n`) as the disjoint union of
`2 ^ (n - 1) - 1` copies of `K_2` and `2` isolated vertices. -/
noncomputable def poeAddGraphZModTwoPowIso {n : ℕ} (hn : 2 ≤ n) :
    poeAddGraph (ZMod (2 ^ n)) ≃g
      copiesK2 (2 ^ (n - 1) - 1) ⊕g (⊥ : SimpleGraph (Fin 2)) where
  toEquiv := (zmodTwoPowComponentEquiv hn).trans
    (Equiv.sumCongr (Equiv.refl _) (Equiv.prodUnique (Fin 2) Unit))
  map_rel_iff' {u v} := by
    let e := zmodTwoPowFiberEquiv hn
    have hmap : ∀ x : ZMod (2 ^ n),
        ((zmodTwoPowComponentEquiv hn).trans
          (Equiv.sumCongr (Equiv.refl _) (Equiv.prodUnique (Fin 2) Unit))) x =
        match e x with
        | ⟨.inl k, a⟩ => .inl (k, a)
        | ⟨.inr j, _⟩ => .inr j := fun x ↦ by
      dsimp [zmodTwoPowComponentEquiv, e]; cases e x with | mk f _ => cases f <;> rfl
    rw [hmap u, hmap v]
    have hu : u = e.symm (e u) := (e.symm_apply_apply u).symm
    have hv : v = e.symm (e v) := (e.symm_apply_apply v).symm
    rcases heu : e u with ⟨iu | ju, wu⟩ <;> rcases hev : e v with ⟨iv | jv, wv⟩
    · simp only [SimpleGraph.sum_adj_inl, copiesK2_adj]
      constructor
      · rintro ⟨rfl, hne⟩
        rw [hu, hv, heu, hev]
        refine (zmodTwoPowFiberEquiv_within' hn (.inl iu) wu wv).mpr ?_
        fin_cases wu <;> fin_cases wv <;> simp_all [SimpleGraph.pathGraph_adj]
      · intro hadj
        have hfst := zmodTwoPowFiberEquiv_within hn hadj
        rw [heu, hev] at hfst
        obtain rfl : iu = iv := Sum.inl.inj hfst
        rw [hu, hv, heu, hev] at hadj
        have hadj' := (zmodTwoPowFiberEquiv_within' hn (.inl iu) wu wv).mp hadj
        refine ⟨rfl, ?_⟩
        fin_cases wu <;> fin_cases wv <;> simp_all [SimpleGraph.pathGraph_adj]
    · refine ⟨fun h ↦ False.elim (SimpleGraph.not_adj_sum_inl_inr _ _ h), fun hadj ↦ ?_⟩
      have hfst := zmodTwoPowFiberEquiv_within hn hadj; rw [heu, hev] at hfst
      exact absurd hfst (by simp)
    · refine ⟨fun h ↦ False.elim (SimpleGraph.not_adj_sum_inl_inr _ _ h.symm), fun hadj ↦ ?_⟩
      have hfst := zmodTwoPowFiberEquiv_within hn hadj; rw [heu, hev] at hfst
      exact absurd hfst (by simp)
    · refine ⟨fun h ↦ by simp at h, fun hadj ↦ ?_⟩
      have hfst := zmodTwoPowFiberEquiv_within hn hadj; rw [heu, hev] at hfst
      obtain rfl : ju = jv := Sum.inr.inj hfst
      rw [hu, hv, heu, hev] at hadj
      exact ((zmodTwoPowFiberEquiv_within' hn (.inr ju) wu wv).mp hadj).elim

/-- Component counts for `poeAddGraph (ZMod (2 ^ n))` (`2 ≤ n`):
`2 ^ (n - 1) - 1 = (2 ^ n - 2) / 2` components of cardinality `2` (`K_2`) and `2` isolated
components of cardinality `1`. -/
theorem poeAddGraph_zmod_two_pow_card_components {n : ℕ} (hn : 2 ≤ n) :
    2 ^ (n - 1) - 1 = (2 ^ n - 2) / 2 ∧
      Nat.card {c : (poeAddGraph (ZMod (2 ^ n))).ConnectedComponent // Nat.card c = 2} =
        2 ^ (n - 1) - 1 ∧
      Nat.card {c : (poeAddGraph (ZMod (2 ^ n))).ConnectedComponent // Nat.card c = 1} = 2 := by
  classical
  have hdiv : 2 ^ (n - 1) - 1 = (2 ^ n - 2) / 2 := by
    have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
      rw [mul_comm, ← pow_succ, Nat.sub_add_cancel (by omega)]
    omega
  let T1 := Finset.univ.filter fun x : ZMod (2 ^ n) ↦ addOrderOf x = 4
  let T2 := Finset.univ.filter fun x : ZMod (2 ^ n) ↦ addOrderOf x ≠ 4
  have hT1_card : T1.card = 2 := by
    have h1 : T1 = {((2 ^ (n - 2) : ℕ) : ZMod (2 ^ n)), -((2 ^ (n - 2) : ℕ) : ZMod (2 ^ n))} := by
      ext x; simp [T1, addOrderOf_eq_four_zmod_two_pow_iff hn]
    have hne :
        ((2 ^ (n - 2) : ℕ) : ZMod (2 ^ n)) ≠ -((2 ^ (n - 2) : ℕ) : ZMod (2 ^ n)) := fun heq ↦ by
      have h2 : 2 • ((2 ^ (n - 2) : ℕ) : ZMod (2 ^ n)) = 0 := by
        rw [two_nsmul]; exact eq_neg_iff_add_eq_zero.mp heq
      have h4 := (addOrderOf_eq_four_zmod_two_pow_iff hn ((2 ^ (n - 2) : ℕ) : ZMod (2 ^ n))).mpr
        (Or.inl rfl)
      have : 4 ∣ 2 := h4 ▸ addOrderOf_dvd_iff_nsmul_eq_zero.mpr h2; omega
    rw [h1, Finset.card_pair hne]
  have hT2_card : T2.card = 2 ^ n - 2 := by
    have hadd : T2.card + T1.card = Fintype.card (ZMod (2 ^ n)) := by
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h1 h2),
        show T2 ∪ T1 = Finset.univ by ext x; simp [T2, T1, em'], Finset.card_univ]
    rw [ZMod.card, hT1_card] at hadd; omega
  have hcl2 : ∀ u, addOrderOf u ≠ 4 → ∀ v, (poeAddGraph (ZMod (2 ^ n))).Adj u v →
      addOrderOf v ≠ 4 := fun u hu' v hadj hv4 ↦ by
    have hv_supp := SimpleGraph.ConnectedComponent.mem_supp_of_adj_mem_supp _
      ((SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mpr rfl) hadj
    rw [(poeAddGraph_zmod_two_pow_component_edge hn hu').1] at hv_supp
    rcases hv_supp with rfl | rfl
    · exact hu' hv4
    · have hself := (eq_sub_self_zmod_two_pow_iff hn _).mpr hv4
      rw [sub_sub_cancel] at hself; exact hu' ((eq_sub_self_zmod_two_pow_iff hn u).mp hself.symm)
  have hcl1 : ∀ u, addOrderOf u = 4 → ∀ v, (poeAddGraph (ZMod (2 ^ n))).Adj u v →
      addOrderOf v = 4 := fun u hu' v hadj ↦ by
    have hmem : v ∈ (poeAddGraph (ZMod (2 ^ n))).neighborFinset u :=
      ((poeAddGraph (ZMod (2 ^ n))).mem_neighborFinset u v).mpr hadj
    rw [neighborFinset_zmod_two_pow_of_order_four hn hu'] at hmem
    exact absurd hmem (Finset.notMem_empty v)
  have hc2 := ncard_components_of_filter_uniform_card (fun x : ZMod (2 ^ n) ↦ addOrderOf x ≠ 4)
    2 (by omega) hcl2 fun u hu ↦ (poeAddGraph_zmod_two_pow_component_edge hn hu).2.1
  have hc1 := ncard_components_of_filter_uniform_card (fun x : ZMod (2 ^ n) ↦ addOrderOf x = 4)
    1 (by omega) hcl1 fun u hu ↦ (poeAddGraph_zmod_two_pow_component_isolated hn hu).2.1
  have hsub2 : {c : (poeAddGraph (ZMod (2 ^ n))).ConnectedComponent // Nat.card c = 2} ≃
      {c : (poeAddGraph (ZMod (2 ^ n))).ConnectedComponent //
        ∃ u, addOrderOf u ≠ 4 ∧ (poeAddGraph (ZMod (2 ^ n))).connectedComponentMk u = c} :=
    { toFun := fun ⟨c, hc⟩ ↦ ⟨c, by obtain ⟨u, rfl⟩ := c.exists_rep; exact ⟨u, fun hu4 ↦
        absurd (hc.symm.trans (poeAddGraph_zmod_two_pow_component_isolated hn hu4).2.1)
          (by decide), rfl⟩⟩
      invFun := fun ⟨c, hc⟩ ↦ ⟨c, by
        obtain ⟨u, hu, rfl⟩ := hc; exact (poeAddGraph_zmod_two_pow_component_edge hn hu).2.1⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun ⟨_, _⟩ ↦ rfl }
  have hsub1 : {c : (poeAddGraph (ZMod (2 ^ n))).ConnectedComponent // Nat.card c = 1} ≃
      {c : (poeAddGraph (ZMod (2 ^ n))).ConnectedComponent //
        ∃ u, addOrderOf u = 4 ∧ (poeAddGraph (ZMod (2 ^ n))).connectedComponentMk u = c} :=
    { toFun := fun ⟨c, hc⟩ ↦ ⟨c, by obtain ⟨u, rfl⟩ := c.exists_rep; exact ⟨u, by_contra fun hu4 ↦
        absurd (hc.symm.trans (poeAddGraph_zmod_two_pow_component_edge hn hu4).2.1)
          (by decide), rfl⟩⟩
      invFun := fun ⟨c, hc⟩ ↦ ⟨c, by
        obtain ⟨u, hu, rfl⟩ := hc; exact (poeAddGraph_zmod_two_pow_component_isolated hn hu).2.1⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun ⟨_, _⟩ ↦ rfl }
  refine ⟨hdiv, ?_, ?_⟩
  · rw [Nat.card_congr hsub2, hc2.2]; change T2.card / 2 = _; rw [hT2_card, ← hdiv]
  · rw [Nat.card_congr hsub1, hc1.2]; change T1.card / 1 = _; rw [hT1_card, Nat.div_one]

/-- Over any commutative ring `R`, the monic adjacency characteristic polynomial of
`poeAddGraph (ZMod (2 ^ n))` (`2 ≤ n`) is
`X ^ 2 * (X - 1) ^ (2 ^ (n - 1) - 1) * (X + 1) ^ (2 ^ (n - 1) - 1)`. -/
theorem poeAddGraph_zmod_two_pow_charpoly {n : ℕ} (hn : 2 ≤ n) (R : Type*) [CommRing R] :
    ((poeAddGraph (ZMod (2 ^ n))).adjMatrix R).charpoly =
      X ^ 2 * (X - 1) ^ (2 ^ (n - 1) - 1) * (X + 1) ^ (2 ^ (n - 1) - 1) := by
  rw [charpoly_adjMatrix_of_fiberIso (poeAddGraph (ZMod (2 ^ n))) (zmodTwoPowFiberGraph n)
    (zmodTwoPowFiberEquiv hn) (fun _ _ h ↦ zmodTwoPowFiberEquiv_within hn h)
    (zmodTwoPowFiberEquiv_within' hn), Fintype.prod_sum_type]
  have htermL : ∀ k : Fin (2 ^ (n - 1) - 1),
      ((zmodTwoPowFiberGraph n (.inl k)).adjMatrix R).charpoly = X ^ 2 - 1 := fun k ↦ by
    have hmat : (zmodTwoPowFiberGraph n (.inl k)).adjMatrix R =
        (SimpleGraph.pathGraph 2).adjMatrix R := by
      ext a b; simp [SimpleGraph.adjMatrix_apply]
    rw [hmat, SimpleGraph.charpoly_adjMatrix_pathGraph_two R]
  have hL : ∏ k : Fin (2 ^ (n - 1) - 1),
      ((zmodTwoPowFiberGraph n (.inl k)).adjMatrix R).charpoly =
        (X ^ 2 - 1) ^ (2 ^ (n - 1) - 1) := by
    simp [htermL]
  have hR : ∏ j : Fin 2, ((zmodTwoPowFiberGraph n (.inr j)).adjMatrix R).charpoly = X ^ 2 := by
    simp
  rw [hL, hR, show (X ^ 2 - 1 : R[X]) = (X - 1) * (X + 1) by ring, mul_pow]
  ring

/-- The real adjacency spectrum multiset of `poeAddGraph (ZMod (2 ^ n))` (`2 ≤ n`) consists of
`0` with multiplicity `2`, `1` with multiplicity `2 ^ (n - 1) - 1`, and `-1` with multiplicity
`2 ^ (n - 1) - 1`. -/
theorem poeAddGraph_zmod_two_pow_spectrumMultiset {n : ℕ} (hn : 2 ≤ n) :
    (poeAddGraph (ZMod (2 ^ n))).spectrumMultiset =
      Multiset.replicate 2 0 +
        Multiset.replicate (2 ^ (n - 1) - 1) 1 +
        Multiset.replicate (2 ^ (n - 1) - 1) (-1) := by
  rw [SimpleGraph.spectrumMultiset_def, poeAddGraph_zmod_two_pow_charpoly hn ℝ]
  have hne : (X : ℝ[X]) ^ 2 * (X - 1) ^ (2 ^ (n - 1) - 1) *
      (X + 1) ^ (2 ^ (n - 1) - 1) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero)
      (pow_ne_zero _ (by simpa using Polynomial.X_sub_C_ne_zero (1 : ℝ))))
      (pow_ne_zero _ (by simpa [sub_neg_eq_add] using Polynomial.X_sub_C_ne_zero (-1 : ℝ)))
  rw [Polynomial.roots_mul hne, Polynomial.roots_mul (left_ne_zero_of_mul hne),
    Polynomial.roots_pow, Polynomial.roots_pow, Polynomial.roots_pow, Polynomial.roots_X,
    show (X - 1 : ℝ[X]) = X - C 1 by simp, Polynomial.roots_X_sub_C,
    show (X + 1 : ℝ[X]) = X - C (-1) by simp [sub_neg_eq_add], Polynomial.roots_X_sub_C]
  simp [Multiset.nsmul_singleton]

/-- Real adjacency spectrum multiset of `poeGraph G` for any finite group
`G ≃* Multiplicative (ZMod (2 ^ n))` (`2 ≤ n`): `{[0]^2, [1]^(2^(n-1)-1), [-1]^(2^(n-1)-1)}`. -/
theorem poeGraph_spectrumMultiset_of_mulEquiv_zmod_two_pow
    {G : Type*} [Group G] [Fintype G] [DecidableEq G] {n : ℕ} (hn : 2 ≤ n)
    (e : G ≃* Multiplicative (ZMod (2 ^ n))) [DecidableRel (poeGraph G).Adj] :
    (poeGraph G).spectrumMultiset =
      Multiset.replicate 2 0 + Multiset.replicate (2 ^ (n - 1) - 1) 1 +
        Multiset.replicate (2 ^ (n - 1) - 1) (-1) := by
  let iso : poeGraph G ≃g poeAddGraph (ZMod (2 ^ n)) :=
    (poeGraphIsoOfMulEquiv e).trans (poeAddGraphIsoMultiplicative (ZMod (2 ^ n))).symm
  rw [iso.spectrumMultiset_eq, poeAddGraph_zmod_two_pow_spectrumMultiset hn]

/-- Multiplicity of `0` in the adjacency spectrum of `poeAddGraph (ZMod (2 ^ n))` (`2 ≤ n`). -/
theorem poeAddGraph_zmod_two_pow_eigenvalueMultiplicity_zero {n : ℕ} (hn : 2 ≤ n) :
    (poeAddGraph (ZMod (2 ^ n))).eigenvalueMultiplicity 0 = 2 := by
  rw [SimpleGraph.eigenvalueMultiplicity_def, poeAddGraph_zmod_two_pow_spectrumMultiset hn]
  simp only [Multiset.count_add, Multiset.count_replicate]; norm_num

/-- Multiplicity of `1` in the adjacency spectrum of `poeAddGraph (ZMod (2 ^ n))` (`2 ≤ n`). -/
theorem poeAddGraph_zmod_two_pow_eigenvalueMultiplicity_one {n : ℕ} (hn : 2 ≤ n) :
    (poeAddGraph (ZMod (2 ^ n))).eigenvalueMultiplicity 1 = 2 ^ (n - 1) - 1 := by
  rw [SimpleGraph.eigenvalueMultiplicity_def, poeAddGraph_zmod_two_pow_spectrumMultiset hn]
  simp only [Multiset.count_add, Multiset.count_replicate]; norm_num

/-- Multiplicity of `-1` in the adjacency spectrum of `poeAddGraph (ZMod (2 ^ n))` (`2 ≤ n`). -/
theorem poeAddGraph_zmod_two_pow_eigenvalueMultiplicity_neg_one {n : ℕ} (hn : 2 ≤ n) :
    (poeAddGraph (ZMod (2 ^ n))).eigenvalueMultiplicity (-1) = 2 ^ (n - 1) - 1 := by
  rw [SimpleGraph.eigenvalueMultiplicity_def, poeAddGraph_zmod_two_pow_spectrumMultiset hn]
  simp only [Multiset.count_add, Multiset.count_replicate]; norm_num

/-- All real numbers other than `0`, `1`, and `-1` have multiplicity `0` in the adjacency
spectrum of `poeAddGraph (ZMod (2 ^ n))` (`2 ≤ n`). -/
theorem poeAddGraph_zmod_two_pow_eigenvalueMultiplicity_ne {n : ℕ} (hn : 2 ≤ n) {θ : ℝ}
    (h0 : θ ≠ 0) (h1 : θ ≠ 1) (hn1 : θ ≠ -1) :
    (poeAddGraph (ZMod (2 ^ n))).eigenvalueMultiplicity θ = 0 := by
  rw [SimpleGraph.eigenvalueMultiplicity_def, poeAddGraph_zmod_two_pow_spectrumMultiset hn]
  simp only [Multiset.count_add, Multiset.count_replicate, h0.symm, h1.symm, hn1.symm, ↓reduceIte]

/-- Concrete check on `ZMod 4`: `0 ~ 2`, `1` and `3` are isolated, and `0` and `2` have degree
`1`. -/
theorem fig3_zmod_four_structure :
    (poeAddGraph (ZMod 4)).Adj 0 2 ∧
      (poeAddGraph (ZMod 4)).degree 1 = 0 ∧ (poeAddGraph (ZMod 4)).degree 3 = 0 ∧
      (poeAddGraph (ZMod 4)).degree 0 = 1 ∧ (poeAddGraph (ZMod 4)).degree 2 = 1 := by
  have h2 : (2 : ℕ) ≤ 2 := le_rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa using (poeAddGraph_zmod_two_pow_adj_iff (n := 2) (by omega) 0 2).mpr (by decide)
  · exact (poeAddGraph_zmod_two_pow_isolated_iff h2 1).mpr (Or.inl rfl)
  · exact (poeAddGraph_zmod_two_pow_isolated_iff h2 3).mpr (Or.inr (by decide))
  · exact (poeAddGraph_zmod_two_pow_degree_eq_one_iff h2 0).mpr fun h4 ↦ by
      rw [addOrderOf_eq_four_zmod_two_pow_iff h2] at h4; revert h4; decide
  · exact (poeAddGraph_zmod_two_pow_degree_eq_one_iff h2 2).mpr fun h4 ↦ by
      rw [addOrderOf_eq_four_zmod_two_pow_iff h2] at h4; revert h4; decide

/-- Concrete spectral check on `ZMod 4`: spectrum `{0, 0, 1, -1}`. -/
theorem fig3_zmod_four_spectrum :
    (poeAddGraph (ZMod 4)).spectrumMultiset = {0, 0, 1, -1} ∧
      (poeAddGraph (ZMod 4)).eigenvalueMultiplicity 0 = 2 ∧
      (poeAddGraph (ZMod 4)).eigenvalueMultiplicity 1 = 1 ∧
      (poeAddGraph (ZMod 4)).eigenvalueMultiplicity (-1) = 1 := by
  have h2 : (2 : ℕ) ≤ 2 := le_rfl
  refine ⟨?_, poeAddGraph_zmod_two_pow_eigenvalueMultiplicity_zero h2,
    by simpa using poeAddGraph_zmod_two_pow_eigenvalueMultiplicity_one h2,
    by simpa using poeAddGraph_zmod_two_pow_eigenvalueMultiplicity_neg_one h2⟩
  simpa [Multiset.replicate_succ, Multiset.replicate_zero, add_assoc] using
    poeAddGraph_zmod_two_pow_spectrumMultiset h2

/-- Concrete check on `ZMod 8`: edges `0 ~ 4`, `1 ~ 3`, `5 ~ 7`, and isolated vertices `2` and
`6`. -/
theorem fig3_zmod_eight_structure :
    (poeAddGraph (ZMod 8)).Adj 0 4 ∧ (poeAddGraph (ZMod 8)).Adj 1 3 ∧
      (poeAddGraph (ZMod 8)).Adj 5 7 ∧ (poeAddGraph (ZMod 8)).degree 2 = 0 ∧
      (poeAddGraph (ZMod 8)).degree 6 = 0 := by
  have h3 : (2 : ℕ) ≤ 3 := by omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa using (poeAddGraph_zmod_two_pow_adj_iff (n := 3) (by omega) 0 4).mpr (by decide)
  · simpa using (poeAddGraph_zmod_two_pow_adj_iff (n := 3) (by omega) 1 3).mpr (by decide)
  · simpa using (poeAddGraph_zmod_two_pow_adj_iff (n := 3) (by omega) 5 7).mpr (by decide)
  · exact (poeAddGraph_zmod_two_pow_isolated_iff h3 2).mpr (Or.inl rfl)
  · exact (poeAddGraph_zmod_two_pow_isolated_iff h3 6).mpr (Or.inr (by decide))

/-- Concrete spectral check on `ZMod 8`: spectrum `{[0]^2, [1]^3, [-1]^3}`. -/
theorem fig3_zmod_eight_spectrum :
    (poeAddGraph (ZMod 8)).spectrumMultiset =
        Multiset.replicate 2 0 + Multiset.replicate 3 1 + Multiset.replicate 3 (-1) ∧
      (poeAddGraph (ZMod 8)).eigenvalueMultiplicity 0 = 2 ∧
      (poeAddGraph (ZMod 8)).eigenvalueMultiplicity 1 = 3 ∧
      (poeAddGraph (ZMod 8)).eigenvalueMultiplicity (-1) = 3 := by
  have h3 : (2 : ℕ) ≤ 3 := by omega
  refine ⟨by simpa using poeAddGraph_zmod_two_pow_spectrumMultiset h3,
    poeAddGraph_zmod_two_pow_eigenvalueMultiplicity_zero h3,
    by simpa using poeAddGraph_zmod_two_pow_eigenvalueMultiplicity_one h3,
    by simpa using poeAddGraph_zmod_two_pow_eigenvalueMultiplicity_neg_one h3⟩

/-! ### 2. Boundary Case $n = 1$ ($\Gamma(\mathbb{Z}_2) \cong K_2$) -/

/-- In the boundary case `n = 1`, `poeAddGraph (ZMod 2)` is the complete graph `⊤` on `ZMod 2`. -/
theorem poeAddGraph_zmod_two_eq_top : poeAddGraph (ZMod 2) = ⊤ := by
  ext x y
  have h : (poeAddGraph (ZMod 2)).Adj x y ↔ x ≠ y ∧ x + y = (1 : ZMod 2) := by
    simpa using poeAddGraph_zmod_two_pow_adj_iff (n := 1) le_rfl x y
  rw [SimpleGraph.top_adj, h]
  clear h
  revert x y
  decide

/-- Graph isomorphism realizing `poeAddGraph (ZMod 2)` as the complete graph `K_2` on `Fin 2`. -/
def poeAddGraphZModTwoIsoTop : poeAddGraph (ZMod 2) ≃g (⊤ : SimpleGraph (Fin 2)) where
  toEquiv := (ZMod.finEquiv 2).symm.toEquiv
  map_rel_iff' {x y} := by
    rw [poeAddGraph_zmod_two_eq_top, SimpleGraph.top_adj, SimpleGraph.top_adj]
    exact (ZMod.finEquiv 2).symm.injective.ne_iff

/-- In the boundary case `n = 1`, `poeAddGraph (ZMod 2)` is connected (and therefore has no
isolated vertices). -/
theorem poeAddGraph_zmod_two_connected : (poeAddGraph (ZMod 2)).Connected := by
  rw [poeAddGraph_zmod_two_eq_top]
  exact SimpleGraph.connected_top

/-- Over any commutative ring `R`, the monic adjacency characteristic polynomial of
`poeAddGraph (ZMod 2)` is `(X - 1) * (X + 1)`. -/
theorem poeAddGraph_zmod_two_charpoly (R : Type*) [CommRing R] :
    ((poeAddGraph (ZMod 2)).adjMatrix R).charpoly = (X - 1) * (X + 1) := by
  let isoTopPath : (⊤ : SimpleGraph (Fin 2)) ≃g SimpleGraph.pathGraph 2 :=
    { toEquiv := Equiv.refl (Fin 2)
      map_rel_iff' := fun {a b} ↦ by
        fin_cases a <;> fin_cases b <;> simp [SimpleGraph.pathGraph_adj] }
  let iso : poeAddGraph (ZMod 2) ≃g SimpleGraph.pathGraph 2 :=
    poeAddGraphZModTwoIsoTop.trans isoTopPath
  rw [iso.charpoly_adjMatrix_eq R, SimpleGraph.charpoly_adjMatrix_pathGraph_two R]
  ring

/-- The real adjacency spectrum multiset of `poeAddGraph (ZMod 2)` is `{1, -1}`. -/
theorem poeAddGraph_zmod_two_spectrumMultiset :
    (poeAddGraph (ZMod 2)).spectrumMultiset = {1, -1} := by
  rw [SimpleGraph.spectrumMultiset_def, poeAddGraph_zmod_two_charpoly ℝ]
  have hne : ((X - 1 : ℝ[X]) * (X + 1)) ≠ 0 :=
    mul_ne_zero (by simpa using Polynomial.X_sub_C_ne_zero (1 : ℝ))
      (by simpa [sub_neg_eq_add] using Polynomial.X_sub_C_ne_zero (-1 : ℝ))
  rw [Polynomial.roots_mul hne, show (X - 1 : ℝ[X]) = X - C 1 by simp, Polynomial.roots_X_sub_C,
    show (X + 1 : ℝ[X]) = X - C (-1) by simp [sub_neg_eq_add], Polynomial.roots_X_sub_C]
  rfl

/-- Real adjacency spectrum multiset of `poeGraph G` for any finite group
`G ≃* Multiplicative (ZMod 2)`: `{1, -1}`. -/
theorem poeGraph_spectrumMultiset_of_mulEquiv_zmod_two
    {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (e : G ≃* Multiplicative (ZMod 2)) [DecidableRel (poeGraph G).Adj] :
    (poeGraph G).spectrumMultiset = {1, -1} := by
  let iso : poeGraph G ≃g poeAddGraph (ZMod 2) :=
    (poeGraphIsoOfMulEquiv e).trans (poeAddGraphIsoMultiplicative (ZMod 2)).symm
  rw [iso.spectrumMultiset_eq, poeAddGraph_zmod_two_spectrumMultiset]

end ZModTwoPow

end Papers.arxiv_2603_19669
