module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. D. Andoyo, "(a,b)-Fibonacci-Legendre
   Cordial Graphs and k-Pisano-Legendre Primes", arXiv:2601.10561,
   https://arxiv.org/abs/2601.10561, DOI: https://doi.org/10.62072/acm.2026.09011. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.FailedZeroForcing.Products
public import PaperLib.Combinatorics.GrundyDomination.Basic
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Prod
public import Papers.arxiv_2601_10561.Defs

/-!
# Graph Products of Cycle Graphs and `(a, b)`-Fibonacci-Legendre Cordiality

This module formalizes Theorem 3.4(i)–(iv) in Section 3 of J. D. Andoyo,
*`(a,b)`-Fibonacci-Legendre Cordial Graphs and `k`-Pisano-Legendre Primes* (`arXiv:2601.10561v1`),
under standard Lean axioms on canonical `Mathlib` and `PaperLib` graph-product carriers:

- The shared product bijection `cycleProductLabeling` sending $(u_j, v_i)$ to
  $j + (i - 1) q \pi_p(a, b)$ on $\mathrm{Fin}(q \pi_p(a, b)) \times V$, with exact induced
  edge-label counts $e_{f_p^*}(0)$ and $e_{f_p^*}(1)$ for `SimpleGraph.lexProd`,
  `SimpleGraph.boxProd` (`□`), `SimpleGraph.tensorProd`, and `SimpleGraph.strongProd` (`⊠`).
- `(a, b)`-FLC graph theorems for $(C_{q \pi_p(a, b)}).\mathrm{lexProd}\ G$,
  $C_{q \pi_p(a, b)} \square G$, and $C_{q \pi_p(a, b)} \boxtimes G$ when $p$ is a `0`-PL prime
  with $p \equiv \pm 1 \pmod{8}$.
- For the tensor product $(C_{q \pi_p(a, b)}).\mathrm{tensorProd}\ G$: unconditional existence of
  a bijective `(a, b)`-FLC labeling for every finite graph `G`
  (`exists_isFibLegendreCordialLabeling_cycleGraph_tensorProd`), Weichsel parity proof of
  disconnectedness for nonempty bipartite `G`
  (`not_connected_cycleGraph_tensorProd_of_isBipartite`), concrete counterexample on
  `SimpleGraph.pathGraph 2` at $(a, b) = (0, 1)$, $p = 11$, $q = 1$
  (`counterexample_cycleGraph_tensorProd_pathGraph_two`), exact connectedness characterization
  `connected_cycleGraph_tensorProd_iff_not_isBipartite`, and the sharp repaired theorem under
  `¬ G.IsBipartite` (`isFibLegendreCordialGraph_cycleGraph_tensorProd`).
- Simultaneous concrete instantiation of all four product theorems on `SimpleGraph.cycleGraph 3`
  with classical Fibonacci numbers $(a, b) = (0, 1)$ at $p = 31$, $q = 1$.

## Main declarations

- `Papers.arxiv_2601_10561.cycleProductLabeling`, `edgeLabelCount_lexProd`,
  `edgeLabelCount_boxProd`, `edgeLabelCount_tensorProd`, `edgeLabelCount_strongProd`: shared
  product bijection and exact induced edge-label counts.
- `Papers.arxiv_2601_10561.isFibLegendreCordialGraph_cycleGraph_lexProd`,
  `isFibLegendreCordialGraph_cycleGraph_boxProd`,
  `isFibLegendreCordialGraph_cycleGraph_strongProd`: lexicographic, Cartesian, and strong products
  with $G$.
- `Papers.arxiv_2601_10561.exists_isFibLegendreCordialLabeling_cycleGraph_tensorProd`,
  `not_connected_cycleGraph_tensorProd_of_isBipartite`,
  `counterexample_cycleGraph_tensorProd_pathGraph_two`,
  `connected_cycleGraph_tensorProd_of_not_isBipartite`,
  `connected_cycleGraph_tensorProd_iff_not_isBipartite`,
  `isFibLegendreCordialGraph_cycleGraph_tensorProd`:
  tensor-product labeling, bipartite counterexample, Weichsel equivalence, and repaired theorem.
- `Papers.arxiv_2601_10561.isFibLegendreCordialGraph_all_products_cycleGraph_three_thirty_one`:
  concrete joint witness on `cycleGraph 3` at $(a, b) = (0, 1)$, $p = 31$, $q = 1$.

## Source correspondence

Source file: `_a,b_-Fibonacci-Legendre_Cordial_Graphs.tex`
(`arXiv:2601.10561v1`), Section 3, Theorem 3.4 (`\label{thm4}`, L667–764):
- Vertex bijection (L679–682) and Figure `\label{Cqpi}` (L683–697): `cycleProductLabeling`.
- Congruence analysis (L699–729) and case edge counts (L731–763): `edgeLabelCount_lexProd`,
  `edgeLabelCount_boxProd`, `edgeLabelCount_tensorProd`, `edgeLabelCount_strongProd`.
- Theorem 3.4(i)–(iv) (L670–675, L731–764): `isFibLegendreCordialGraph_cycleGraph_lexProd`,
  `isFibLegendreCordialGraph_cycleGraph_boxProd`,
  `exists_isFibLegendreCordialLabeling_cycleGraph_tensorProd`,
  `isFibLegendreCordialGraph_cycleGraph_tensorProd`,
  `isFibLegendreCordialGraph_cycleGraph_strongProd`.
-/

public section

namespace Papers.arxiv_2601_10561

open scoped SimpleGraph

/-! ### 1. Shared Product Labeling and Parameterized Edge-Count Engine -/

/-- The explicit vertex bijection $f(u, v) = u + \mathrm{eV}(v) \cdot m$ on
$\mathrm{Fin}\ m \times V$ induced by a vertex enumeration `eV : V ≃ Fin (Fintype.card V)`. -/
def cycleProductLabeling {V : Type*} [Fintype V] (m : ℕ) (eV : V ≃ Fin (Fintype.card V)) :
    Fin m × V ≃ Fin (Fintype.card (Fin m × V)) :=
  ((Equiv.prodComm (Fin m) V).trans (eV.prodCongr (Equiv.refl (Fin m)))).trans
    (finProdFinEquiv.trans (finCongr (by rw [Fintype.card_prod, Fintype.card_fin, mul_comm])))

lemma cycleProductLabeling_def {V : Type*} [Fintype V] (m : ℕ) (eV : V ≃ Fin (Fintype.card V)) :
    cycleProductLabeling m eV =
      ((Equiv.prodComm (Fin m) V).trans (eV.prodCongr (Equiv.refl (Fin m)))).trans
        (finProdFinEquiv.trans
          (finCongr (by rw [Fintype.card_prod, Fintype.card_fin, mul_comm]))) := by
  rfl

@[simp]
lemma cycleProductLabeling_val {V : Type*} [Fintype V] (m : ℕ)
    (eV : V ≃ Fin (Fintype.card V)) (u : Fin m) (v : V) :
    (cycleProductLabeling m eV (u, v)).val = u.val + (eV v).val * m := by
  simp [cycleProductLabeling, mul_comm]

private lemma fin_add_one_val {m : ℕ} [NeZero m] (hm : 2 ≤ m) (u : Fin m) :
    (u + 1).val = if u.val + 1 < m then u.val + 1 else 0 := by
  rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < m)]; split_ifs with hlt
  · exact Nat.mod_eq_of_lt hlt
  · rw [show u.val + 1 = m by have := u.isLt; omega, Nat.mod_self]

private lemma fin_add_one_ne_self {m : ℕ} [NeZero m] (hm : 2 ≤ m) (u : Fin m) : u + 1 ≠ u := by
  intro h; have hv := congrArg Fin.val h; rw [fin_add_one_val hm] at hv; split_ifs at hv <;> omega

private lemma fin_add_one_ne_symm {m : ℕ} [NeZero m] (hm : 3 ≤ m) {u₁ u₂ : Fin m}
    (h : u₁ + 1 = u₂) : u₂ + 1 ≠ u₁ := by
  intro h'; have hv1 := congrArg Fin.val h; have hv2 := congrArg Fin.val h'
  rw [fin_add_one_val (by omega)] at hv1 hv2; split_ifs at hv1 hv2 <;> omega

private lemma eq_add_one_or_eq_add_one_of_cycleGraph_adj {m : ℕ} [NeZero m] {u v : Fin m}
    (h : (SimpleGraph.cycleGraph m).Adj u v) : v = u + 1 ∨ u = v + 1 := by
  rcases m with _ | _ | _ | k
  · exact Fin.elim0 u
  · exact Or.inl (Fin.ext (by have := u.isLt; have := v.isLt; omega))
  · have hne : u ≠ v := (SimpleGraph.cycleGraph 2).ne_of_adj h
    left
    apply Fin.ext
    change v.val = (u.val + (1 : Fin 2).val) % 2
    have h1 : (1 : Fin 2).val = 1 := rfl
    have hu : u.val < 2 := u.isLt
    have hv : v.val < 2 := v.isLt
    have hne' : u.val ≠ v.val := fun h' ↦ hne (Fin.ext h')
    omega
  · change u - v = 1 ∨ v - u = 1 at h
    rcases h with huv | hvu
    · exact Or.inr ((eq_add_of_sub_eq huv).trans (add_comm 1 v))
    · exact Or.inl ((eq_add_of_sub_eq hvu).trans (add_comm 1 u))

private lemma cycleGraph_adj_add_one {m : ℕ} [NeZero m] (hm : 3 ≤ m) (u : Fin m) :
    (SimpleGraph.cycleGraph m).Adj u (u + 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  change u - (u + 1) = 1 ∨ (u + 1) - u = 1
  exact Or.inr (add_sub_cancel_left u 1)

private lemma cycleGraph_adj_iff_eq_add_one {m : ℕ} [NeZero m] (hm : 3 ≤ m) (u₁ u₂ : Fin m) :
    (SimpleGraph.cycleGraph m).Adj u₁ u₂ ↔ u₂ = u₁ + 1 ∨ u₁ = u₂ + 1 := by
  refine ⟨eq_add_one_or_eq_add_one_of_cycleGraph_adj, ?_⟩
  rintro (rfl | rfl)
  · exact cycleGraph_adj_add_one hm u₁
  · exact (cycleGraph_adj_add_one hm u₂).symm

private def fiberEdgeEmb (m : ℕ) (V : Type*) : Fin m × Sym2 V ↪ Sym2 (Fin m × V) where
  toFun ue := ue.2.map fun v ↦ (ue.1, v)
  inj' := by
    rintro ⟨u₁, e₁⟩ ⟨u₂, e₂⟩ h
    induction e₁ using Sym2.ind with | _ v₁ w₁ =>
    induction e₂ using Sym2.ind with | _ v₂ w₂ =>
    change s((u₁, v₁), (u₁, w₁)) = s((u₂, v₂), (u₂, w₂)) at h
    rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩ <;> rcases Prod.mk.inj h2 with ⟨_, rfl⟩
    · rfl
    · exact Prod.ext rfl Sym2.eq_swap

private def stepEdgeEmb {m : ℕ} [NeZero m] (hm : 3 ≤ m) (V : Type*) :
    Fin m × (V × V) ↪ Sym2 (Fin m × V) where
  toFun up := s((up.1, up.2.1), (up.1 + 1, up.2.2))
  inj' := by
    rintro ⟨u₁, v₁, w₁⟩ ⟨u₂, v₂, w₂⟩ h; simp only [Sym2.eq_iff, Prod.mk.injEq] at h
    rcases h with ⟨⟨rfl, rfl⟩, ⟨_, rfl⟩⟩ | ⟨⟨h1, _⟩, ⟨h2, _⟩⟩
    · rfl
    · exact absurd h1.symm (fin_add_one_ne_symm hm h2)

private def fiberEdgeFinset {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (m : ℕ) (hasFiber : Bool) : Finset (Sym2 (Fin m × V)) :=
  if hasFiber then ((Finset.univ : Finset (Fin m)) ×ˢ G.edgeFinset).map (fiberEdgeEmb m V) else ∅

private def stepEdgeFinset {V : Type*} {m : ℕ} [NeZero m] (hm : 3 ≤ m) (P : Finset (V × V)) :
    Finset (Sym2 (Fin m × V)) :=
  ((Finset.univ : Finset (Fin m)) ×ˢ P).map (stepEdgeEmb hm V)

private lemma disjoint_fiberEdgeFinset_stepEdgeFinset {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {m : ℕ} [NeZero m] (hm : 3 ≤ m) (hasFiber : Bool)
    (P : Finset (V × V)) : Disjoint (fiberEdgeFinset G m hasFiber) (stepEdgeFinset hm P) := by
  unfold fiberEdgeFinset stepEdgeFinset; split_ifs with hfib
  · rw [Finset.disjoint_left]; intro e he1 he2
    rcases Finset.mem_map.mp he1 with ⟨⟨u, e₀⟩, _, rfl⟩
    rcases Finset.mem_map.mp he2 with ⟨⟨u', v₁, v₂⟩, _, heq⟩
    induction e₀ using Sym2.ind with | _ w₁ w₂ =>
    change s((u', v₁), (u' + 1, v₂)) = s((u, w₁), (u, w₂)) at heq
    rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      exact fin_add_one_ne_self (by omega) u' ((Prod.mk.inj h2).1.trans (Prod.mk.inj h1).1.symm)
  · exact Finset.disjoint_empty_left _

private lemma edgeFinset_eq_disjUnion_of_cycleProd {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {m : ℕ} [NeZero m] (hm : 3 ≤ m)
    (H : SimpleGraph (Fin m × V)) [DecidableRel H.Adj] (hasFiber : Bool) (P : Finset (V × V))
    (hPsym : ∀ v₁ v₂ : V, (v₁, v₂) ∈ P ↔ (v₂, v₁) ∈ P)
    (hAdj : ∀ x y : Fin m × V, H.Adj x y ↔
      (hasFiber = true ∧ x.1 = y.1 ∧ G.Adj x.2 y.2) ∨
        ((SimpleGraph.cycleGraph m).Adj x.1 y.1 ∧ (x.2, y.2) ∈ P)) :
    H.edgeFinset = (fiberEdgeFinset G m hasFiber).disjUnion (stepEdgeFinset hm P)
      (disjoint_fiberEdgeFinset_stepEdgeFinset G hm hasFiber P) := by
  ext e; induction e using Sym2.ind with | _ x y =>
  rcases x with ⟨u₁, v₁⟩; rcases y with ⟨u₂, v₂⟩
  rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, hAdj, Finset.mem_disjUnion]
  refine ⟨?_, ?_⟩
  · rintro (⟨hfb, rfl, hadj⟩ | ⟨hcadj, hmemP⟩)
    · left; simp only [fiberEdgeFinset, hfb, ↓reduceIte, Finset.mem_map]
      refine ⟨(u₁, s(v₁, v₂)), Finset.mem_product.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
      rwa [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
    · right; rcases (cycleGraph_adj_iff_eq_add_one hm u₁ u₂).mp hcadj with rfl | rfl
      · exact Finset.mem_map.mpr
          ⟨(u₁, (v₁, v₂)), Finset.mem_product.mpr ⟨Finset.mem_univ _, hmemP⟩, rfl⟩
      · exact Finset.mem_map.mpr
          ⟨(u₂, (v₂, v₁)), Finset.mem_product.mpr ⟨Finset.mem_univ _, (hPsym v₁ v₂).mp hmemP⟩,
            Sym2.eq_swap⟩
  · rintro (hfib | hstep)
    · left; unfold fiberEdgeFinset at hfib; split_ifs at hfib with hfb
      · rcases Finset.mem_map.mp hfib with ⟨⟨u, e₀⟩, hmem, heq⟩
        induction e₀ using Sym2.ind with | _ w₁ w₂ =>
        have hw : G.Adj w₁ w₂ := by
          simpa [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] using
            (Finset.mem_product.mp hmem).2
        change s((u, w₁), (u, w₂)) = s((u₁, v₁), (u₂, v₂)) at heq
        rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩ <;> rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
        · exact ⟨hfb, rfl, hw⟩
        · exact ⟨hfb, rfl, hw.symm⟩
      · exact absurd hfib (Finset.notMem_empty _)
    · right
      rcases Finset.mem_map.mp hstep with ⟨⟨u, w₁, w₂⟩, hmem, heq⟩
      have hwP : (w₁, w₂) ∈ P := (Finset.mem_product.mp hmem).2
      change s((u, w₁), (u + 1, w₂)) = s((u₁, v₁), (u₂, v₂)) at heq
      rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩ <;> rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
      · exact ⟨cycleGraph_adj_add_one hm u, hwP⟩
      · exact ⟨(cycleGraph_adj_add_one hm u).symm, (hPsym w₁ w₂).mp hwP⟩

private lemma abFib_cycleProductLabeling_mod (a b : ℤ) (p q : ℕ)
    {V : Type*} [Fintype V] (eV : V ≃ Fin (Fintype.card V))
    (u : Fin (q * Int.pisanoHoradam a b p)) (v : V) :
    abFib a b (cycleProductLabeling (q * Int.pisanoHoradam a b p) eV (u, v)).val % (p : ℤ) =
      abFib a b u.val % (p : ℤ) := by
  rw [cycleProductLabeling_val, show u.val + (eV v).val * (q * Int.pisanoHoradam a b p) =
      u.val + ((eV v).val * q) * Int.pisanoHoradam a b p by ring]
  exact Int.horadam_add_mul_pisanoHoradam_modEq a b p ((eV v).val * q) u.val

private lemma legendreSym_add_of_emod_eq (p : ℕ) [Fact p.Prime] {x₁ x₂ y₁ y₂ : ℤ}
    (h₁ : x₁ % (p : ℤ) = y₁ % (p : ℤ)) (h₂ : x₂ % (p : ℤ) = y₂ % (p : ℤ)) :
    legendreSym p (x₁ + x₂) = legendreSym p (y₁ + y₂) := by
  rw [legendreSym.mod p (x₁ + x₂), legendreSym.mod p (y₁ + y₂),
    Int.add_emod, h₁, h₂, ← Int.add_emod]

private lemma abFib_add_one_fin_mod (a b : ℤ) (p q : ℕ)
    [NeZero (q * Int.pisanoHoradam a b p)] (hm : 2 ≤ q * Int.pisanoHoradam a b p)
    (u : Fin (q * Int.pisanoHoradam a b p)) :
    abFib a b (u + 1).val % (p : ℤ) = abFib a b (u.val + 1) % (p : ℤ) := by
  rw [fin_add_one_val hm]; split_ifs with hlt
  · rfl
  · rw [show u.val + 1 = 0 + q * Int.pisanoHoradam a b p by have := u.isLt; omega]
    exact (Int.horadam_add_mul_pisanoHoradam_modEq a b p q 0).symm

private lemma legendreSym_fiberEdge (a b : ℤ) {p q : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (h8 : (p : ℤ) ≡ 1 [ZMOD 8] ∨ (p : ℤ) ≡ -1 [ZMOD 8])
    {V : Type*} [Fintype V] (eV : V ≃ Fin (Fintype.card V))
    (u : Fin (q * Int.pisanoHoradam a b p)) (e₀ : Sym2 V) :
    legendreSym p (edgeWeightSum a b
      (fun x ↦ (cycleProductLabeling (q * Int.pisanoHoradam a b p) eV x).val)
      (fiberEdgeEmb (q * Int.pisanoHoradam a b p) V (u, e₀))) =
      legendreSym p (abFib a b u.val) := by
  induction e₀ using Sym2.ind with | _ v₁ v₂ =>
  rw [show fiberEdgeEmb (q * Int.pisanoHoradam a b p) V (u, s(v₁, v₂)) =
      s((u, v₁), (u, v₂)) from rfl, edgeWeightSum_mk,
    legendreSym_add_of_emod_eq p (abFib_cycleProductLabeling_mod a b p q eV u v₁)
      (abFib_cycleProductLabeling_mod a b p q eV u v₂),
    ← two_mul, legendreSym_two_mul_of_modEq_eight hp2 h8]

private lemma legendreSym_stepEdge (a b : ℤ) {p q : ℕ} [Fact p.Prime]
    [NeZero (q * Int.pisanoHoradam a b p)] (hm : 3 ≤ q * Int.pisanoHoradam a b p)
    {V : Type*} [Fintype V] (eV : V ≃ Fin (Fintype.card V))
    (u : Fin (q * Int.pisanoHoradam a b p)) (pv : V × V) :
    legendreSym p (edgeWeightSum a b
      (fun x ↦ (cycleProductLabeling (q * Int.pisanoHoradam a b p) eV x).val)
      (stepEdgeEmb hm V (u, pv))) = legendreSym p (abFib a b (u.val + 2)) := by
  rcases pv with ⟨v₁, v₂⟩
  rw [show stepEdgeEmb hm V (u, (v₁, v₂)) = s((u, v₁), (u + 1, v₂)) from rfl, edgeWeightSum_mk]
  have h₂ := (abFib_cycleProductLabeling_mod a b p q eV (u + 1) v₂).trans
    (abFib_add_one_fin_mod a b p q (by omega) u)
  rw [legendreSym_add_of_emod_eq p (abFib_cycleProductLabeling_mod a b p q eV u v₁) h₂,
    ← abFib_add_two]

private lemma card_filter_map_prod_period {V α : Type*} (a b : ℤ) (p q s : ℕ) [Fact p.Prime]
    (S : Finset α) (emb : Fin (q * Int.pisanoHoradam a b p) × α ↪
      Sym2 (Fin (q * Int.pisanoHoradam a b p) × V))
    (pred : Sym2 (Fin (q * Int.pisanoHoradam a b p) × V) → Prop) [DecidablePred pred]
    (hpred : ∀ u : Fin (q * Int.pisanoHoradam a b p), ∀ x ∈ S,
      pred (emb (u, x)) ↔ legendreSym p (abFib a b (u.val + s)) = 1) :
    ((((Finset.univ : Finset (Fin (q * Int.pisanoHoradam a b p))) ×ˢ S).map emb).filter
        pred).card = S.card * q * (pisanoLegendreSet a b p 1).card := by
  classical
  rw [Finset.filter_map, Finset.card_map]
  have heq :
      (((Finset.univ : Finset (Fin (q * Int.pisanoHoradam a b p))) ×ˢ S).filter (pred ∘ emb)) =
        ((Finset.univ : Finset (Fin (q * Int.pisanoHoradam a b p))).filter
          fun u ↦ legendreSym p (abFib a b (u.val + s)) = 1) ×ˢ S := by
    ext ⟨u, x⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
      Function.comp_apply]
    exact ⟨fun ⟨hx, hp⟩ ↦ ⟨(hpred u x hx).mp hp, hx⟩, fun ⟨hu, hx⟩ ↦ ⟨hx, (hpred u x hx).mpr hu⟩⟩
  rw [heq, Finset.card_product, card_filter_legendreSym_horadam_mul_period]; ring

private lemma edgeLabelCount_cycleProd_eq {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {a b : ℤ} {p q : ℕ} [Fact p.Prime]
    (hpl : IsPisanoLegendrePrime a b p 0) (hq : 1 ≤ q) (eV : V ≃ Fin (Fintype.card V))
    (H : SimpleGraph (Fin (q * Int.pisanoHoradam a b p) × V))
    (hasFiber : Bool) (P : Finset (V × V))
    (hPsym : ∀ v₁ v₂ : V, (v₁, v₂) ∈ P ↔ (v₂, v₁) ∈ P)
    (h8 : hasFiber = true → ((p : ℤ) ≡ 1 [ZMOD 8] ∨ (p : ℤ) ≡ -1 [ZMOD 8]))
    (hAdj : ∀ x y : Fin (q * Int.pisanoHoradam a b p) × V, H.Adj x y ↔
      (hasFiber = true ∧ x.1 = y.1 ∧ G.Adj x.2 y.2) ∨
        ((SimpleGraph.cycleGraph (q * Int.pisanoHoradam a b p)).Adj x.1 y.1 ∧ (x.2, y.2) ∈ P)) :
    let f := fun x ↦ (cycleProductLabeling (q * Int.pisanoHoradam a b p) eV x).val
    let K := (if hasFiber then G.edgeFinset.card else 0) + P.card
    edgeLabelCount H a b p f 0 =
        K * q * ((pisanoLegendreSet a b p (-1)).card + (pisanoLegendreSet a b p 0).card) ∧
      edgeLabelCount H a b p f 1 = K * q * (pisanoLegendreSet a b p 1).card := by
  classical
  intro f K
  have hp2 : p ≠ 2 := hpl.ne_two
  have hpi4 : 4 ≤ Int.pisanoHoradam a b p := (even_and_four_le_pisanoHoradam_of_zero hpl).2
  have hm : 3 ≤ q * Int.pisanoHoradam a b p := by nlinarith
  have : NeZero (q * Int.pisanoHoradam a b p) := ⟨by omega⟩
  have hdecomp := edgeFinset_eq_disjUnion_of_cycleProd G hm H hasFiber P hPsym hAdj
  have hcardH : H.edgeFinset.card = K * q * Int.pisanoHoradam a b p := by
    rw [hdecomp, Finset.card_disjUnion]
    have hfib_card : (fiberEdgeFinset G (q * Int.pisanoHoradam a b p) hasFiber).card =
        (if hasFiber then G.edgeFinset.card else 0) * (q * Int.pisanoHoradam a b p) := by
      unfold fiberEdgeFinset; split_ifs <;> simp [mul_comm]
    have hstep_card : (stepEdgeFinset hm P).card = P.card * (q * Int.pisanoHoradam a b p) := by
      unfold stepEdgeFinset; simp [mul_comm]
    rw [hfib_card, hstep_card]; ring
  have hone : edgeLabelCount H a b p f 1 = K * q * (pisanoLegendreSet a b p 1).card := by
    rw [edgeLabelCount_eq_filter_card, hdecomp, Finset.filter_disjUnion, Finset.card_disjUnion]
    have hfib1 :
        ((fiberEdgeFinset G (q * Int.pisanoHoradam a b p) hasFiber).filter
            fun e ↦ inducedEdgeLabel a b p f e = 1).card =
          (if hasFiber then G.edgeFinset.card else 0) * q *
            (pisanoLegendreSet a b p 1).card := by
      unfold fiberEdgeFinset; split_ifs with hfb
      · exact card_filter_map_prod_period a b p q 0 G.edgeFinset
          (fiberEdgeEmb (q * Int.pisanoHoradam a b p) V) (fun e ↦ inducedEdgeLabel a b p f e = 1)
          (fun u e₀ _ ↦ by
            rw [inducedEdgeLabel_eq_one_iff a b hp2, add_zero]
            exact Iff.of_eq (congrArg (· = 1) (legendreSym_fiberEdge a b hp2 (h8 hfb) eV u e₀)))
      · simp
    have hstep1 :
        ((stepEdgeFinset hm P).filter fun e ↦ inducedEdgeLabel a b p f e = 1).card =
          P.card * q * (pisanoLegendreSet a b p 1).card := by
      unfold stepEdgeFinset
      exact card_filter_map_prod_period a b p q 2 P (stepEdgeEmb hm V)
        (fun e ↦ inducedEdgeLabel a b p f e = 1)
        (fun u pv _ ↦ by
          rw [inducedEdgeLabel_eq_one_iff a b hp2]
          exact Iff.of_eq (congrArg (· = 1) (legendreSym_stepEdge a b hm eV u pv)))
    rw [hfib1, hstep1]; ring
  have hzero_sum := edgeLabelCount_zero_add_one H a b hp2 f
  obtain ⟨hLsum, hLtwo⟩ := card_pisanoLegendreSet_one_of_zero hpl
  have htotal : H.edgeFinset.card = 2 * (K * q * (pisanoLegendreSet a b p 1).card) := by
    rw [hcardH, ← hLtwo]; ring
  have hzero1 : edgeLabelCount H a b p f 0 = K * q * (pisanoLegendreSet a b p 1).card := by omega
  refine ⟨?_, hone⟩; rw [hzero1, hLsum]

private lemma isFibLegendreCordialLabeling_of_equal_counts {W : Type*} [Fintype W]
    (H : SimpleGraph W) {a b : ℤ} {p : ℕ} (hpl : IsPisanoLegendrePrime a b p 0)
    (f : W ≃ Fin (Fintype.card W))
    (heq : @edgeLabelCount W _ H a b p ⟨hpl.prime⟩ (fun x ↦ (f x).val) 0 =
      @edgeLabelCount W _ H a b p ⟨hpl.prime⟩ (fun x ↦ (f x).val) 1) :
    IsFibLegendreCordialLabeling H a b p f := by
  have : Fact p.Prime := ⟨hpl.prime⟩
  rw [isFibLegendreCordialLabeling_iff_of_prime]
  refine ⟨hpl.ne_two, ?_⟩; rw [heq, sub_self, abs_zero]; exact zero_le_one

private lemma connected_cycleGraph_mul_pisano {a b : ℤ} {p q : ℕ}
    (hpl : IsPisanoLegendrePrime a b p 0) (hq : 1 ≤ q) :
    (SimpleGraph.cycleGraph (q * Int.pisanoHoradam a b p)).Connected := by
  have hpi4 : 4 ≤ Int.pisanoHoradam a b p := (even_and_four_le_pisanoHoradam_of_zero hpl).2
  have hpos : 1 ≤ q * Int.pisanoHoradam a b p := by nlinarith
  rw [show q * Int.pisanoHoradam a b p = (q * Int.pisanoHoradam a b p - 1) + 1 by omega]
  exact SimpleGraph.connected_cycleGraph_add_one

private lemma card_diag_finset {V : Type*} [Fintype V] [DecidablePred fun x : V × V ↦ x.1 = x.2] :
    ((Finset.univ : Finset (V × V)).filter fun x ↦ x.1 = x.2).card = Fintype.card V := by
  refine Finset.card_bij (fun x _ ↦ x.1) (fun _ _ ↦ Finset.mem_univ _)
    (fun x₁ hx₁ x₂ hx₂ h ↦ ?_) (fun v _ ↦ ⟨(v, v), by simp, rfl⟩)
  rw [Finset.mem_filter] at hx₁ hx₂
  exact Prod.ext h (hx₁.2.symm.trans (h.trans hx₂.2))

private lemma card_adj_finset {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    [DecidablePred fun x : V × V ↦ G.Adj x.1 x.2] :
    ((Finset.univ : Finset (V × V)).filter fun x ↦ G.Adj x.1 x.2).card = 2 * G.edgeFinset.card := by
  rw [SimpleGraph.two_mul_card_edgeFinset]; congr 1; ext ⟨x, y⟩; simp

private lemma card_diag_or_adj_finset {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    [DecidablePred fun x : V × V ↦ x.1 = x.2 ∨ G.Adj x.1 x.2] :
    ((Finset.univ : Finset (V × V)).filter fun x ↦ x.1 = x.2 ∨ G.Adj x.1 x.2).card =
      Fintype.card V + 2 * G.edgeFinset.card := by
  classical
  have hunion :
      ((Finset.univ : Finset (V × V)).filter fun x ↦ x.1 = x.2 ∨ G.Adj x.1 x.2) =
        ((Finset.univ : Finset (V × V)).filter fun x ↦ x.1 = x.2) ∪
          ((Finset.univ : Finset (V × V)).filter fun x ↦ G.Adj x.1 x.2) := by
    ext x; simp [Finset.mem_filter]
  have hdisj : Disjoint ((Finset.univ : Finset (V × V)).filter fun x ↦ x.1 = x.2)
      ((Finset.univ : Finset (V × V)).filter fun x ↦ G.Adj x.1 x.2) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    rw [Finset.mem_filter] at hx1 hx2; exact G.ne_of_adj hx2.2 hx1.2
  rw [hunion, Finset.card_union_of_disjoint hdisj, card_diag_finset, card_adj_finset]

private lemma card_edgeFinset_eq_natCard {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : G.edgeFinset.card = Nat.card G.edgeSet := by
  rw [SimpleGraph.edgeFinset_card, Nat.card_eq_fintype_card]

/-! ### 2. Exact Induced Edge-Label Counts for the Four Graph Products -/

/-- Exact induced edge-label counts $e_{f_p^*}(0)$ and $e_{f_p^*}(1)$ on the lexicographic product
$(C_{q \pi_p(a, b)}).\mathrm{lexProd}\ G$ under `cycleProductLabeling`. -/
theorem edgeLabelCount_lexProd {V : Type*} [Fintype V] (G : SimpleGraph V)
    {a b : ℤ} {p q : ℕ} [Fact p.Prime] (hpl : IsPisanoLegendrePrime a b p 0) (hq : 1 ≤ q)
    (h8 : (p : ℤ) ≡ 1 [ZMOD 8] ∨ (p : ℤ) ≡ -1 [ZMOD 8]) (eV : V ≃ Fin (Fintype.card V)) :
    let m := q * Int.pisanoHoradam a b p
    let f := fun x ↦ (cycleProductLabeling m eV x).val
    edgeLabelCount ((SimpleGraph.cycleGraph m).lexProd G) a b p f 0 =
        (Nat.card G.edgeSet * q + Fintype.card V ^ 2 * q) *
          ((pisanoLegendreSet a b p (-1)).card + (pisanoLegendreSet a b p 0).card) ∧
      edgeLabelCount ((SimpleGraph.cycleGraph m).lexProd G) a b p f 1 =
        (Nat.card G.edgeSet * q + Fintype.card V ^ 2 * q) *
          (pisanoLegendreSet a b p 1).card := by
  classical
  obtain ⟨h0, h1⟩ := edgeLabelCount_cycleProd_eq G hpl hq eV
    ((SimpleGraph.cycleGraph (q * Int.pisanoHoradam a b p)).lexProd G) true Finset.univ
    (fun _ _ ↦ by simp) (fun _ ↦ h8) (fun x y ↦ by simp [SimpleGraph.lexProd_adj, or_comm])
  have hK : ((if true = true then G.edgeFinset.card else 0) +
      (Finset.univ : Finset (V × V)).card) = Nat.card G.edgeSet + Fintype.card V ^ 2 := by
    change G.edgeFinset.card + (Finset.univ : Finset (V × V)).card = _
    rw [card_edgeFinset_eq_natCard, Finset.card_univ, Fintype.card_prod, sq]
  exact ⟨by rw [h0, hK]; ring, by rw [h1, hK]; ring⟩

/-- Exact induced edge-label counts $e_{f_p^*}(0)$ and $e_{f_p^*}(1)$ on the Cartesian product
$C_{q \pi_p(a, b)} \square G$ under `cycleProductLabeling`. -/
theorem edgeLabelCount_boxProd {V : Type*} [Fintype V] (G : SimpleGraph V)
    {a b : ℤ} {p q : ℕ} [Fact p.Prime] (hpl : IsPisanoLegendrePrime a b p 0) (hq : 1 ≤ q)
    (h8 : (p : ℤ) ≡ 1 [ZMOD 8] ∨ (p : ℤ) ≡ -1 [ZMOD 8]) (eV : V ≃ Fin (Fintype.card V)) :
    let m := q * Int.pisanoHoradam a b p
    let f := fun x ↦ (cycleProductLabeling m eV x).val
    edgeLabelCount (SimpleGraph.cycleGraph m □ G) a b p f 0 =
        (Nat.card G.edgeSet * q + Fintype.card V * q) *
          ((pisanoLegendreSet a b p (-1)).card + (pisanoLegendreSet a b p 0).card) ∧
      edgeLabelCount (SimpleGraph.cycleGraph m □ G) a b p f 1 =
        (Nat.card G.edgeSet * q + Fintype.card V * q) *
          (pisanoLegendreSet a b p 1).card := by
  classical
  obtain ⟨h0, h1⟩ := edgeLabelCount_cycleProd_eq G hpl hq eV
    (SimpleGraph.cycleGraph (q * Int.pisanoHoradam a b p) □ G) true
    ((Finset.univ : Finset (V × V)).filter fun x ↦ x.1 = x.2)
    (fun _ _ ↦ by simp [eq_comm]) (fun _ ↦ h8)
    (fun x y ↦ by simp [SimpleGraph.boxProd_adj, and_comm, or_comm])
  have hK : ((if true = true then G.edgeFinset.card else 0) +
      ((Finset.univ : Finset (V × V)).filter fun x ↦ x.1 = x.2).card) =
      Nat.card G.edgeSet + Fintype.card V := by
    change G.edgeFinset.card + _ = _; rw [card_diag_finset, card_edgeFinset_eq_natCard]
  exact ⟨by rw [h0, hK]; ring, by rw [h1, hK]; ring⟩

/-- Exact induced edge-label counts $e_{f_p^*}(0)$ and $e_{f_p^*}(1)$ on the tensor product
$(C_{q \pi_p(a, b)}).\mathrm{tensorProd}\ G$ under `cycleProductLabeling` (requiring no congruence
condition modulo `8`). -/
theorem edgeLabelCount_tensorProd {V : Type*} [Fintype V] (G : SimpleGraph V)
    {a b : ℤ} {p q : ℕ} [Fact p.Prime] (hpl : IsPisanoLegendrePrime a b p 0) (hq : 1 ≤ q)
    (eV : V ≃ Fin (Fintype.card V)) :
    let m := q * Int.pisanoHoradam a b p
    let f := fun x ↦ (cycleProductLabeling m eV x).val
    edgeLabelCount ((SimpleGraph.cycleGraph m).tensorProd G) a b p f 0 =
        2 * Nat.card G.edgeSet * q *
          ((pisanoLegendreSet a b p (-1)).card + (pisanoLegendreSet a b p 0).card) ∧
      edgeLabelCount ((SimpleGraph.cycleGraph m).tensorProd G) a b p f 1 =
        2 * Nat.card G.edgeSet * q * (pisanoLegendreSet a b p 1).card := by
  classical
  obtain ⟨h0, h1⟩ := edgeLabelCount_cycleProd_eq G hpl hq eV
    ((SimpleGraph.cycleGraph (q * Int.pisanoHoradam a b p)).tensorProd G) false
    ((Finset.univ : Finset (V × V)).filter fun x ↦ G.Adj x.1 x.2)
    (fun _ _ ↦ by simp [G.adj_comm]) (by simp) (fun x y ↦ by simp [SimpleGraph.tensorProd_adj])
  have hK : ((if false = true then G.edgeFinset.card else 0) +
      ((Finset.univ : Finset (V × V)).filter fun x ↦ G.Adj x.1 x.2).card) =
      2 * Nat.card G.edgeSet := by
    change 0 + _ = _; rw [zero_add, card_adj_finset, card_edgeFinset_eq_natCard]
  exact ⟨by rw [h0, hK], by rw [h1, hK]⟩

/-- Exact induced edge-label counts $e_{f_p^*}(0)$ and $e_{f_p^*}(1)$ on the strong product
$C_{q \pi_p(a, b)} \boxtimes G$ under `cycleProductLabeling`. -/
theorem edgeLabelCount_strongProd {V : Type*} [Fintype V] (G : SimpleGraph V)
    {a b : ℤ} {p q : ℕ} [Fact p.Prime] (hpl : IsPisanoLegendrePrime a b p 0) (hq : 1 ≤ q)
    (h8 : (p : ℤ) ≡ 1 [ZMOD 8] ∨ (p : ℤ) ≡ -1 [ZMOD 8]) (eV : V ≃ Fin (Fintype.card V)) :
    let m := q * Int.pisanoHoradam a b p
    let f := fun x ↦ (cycleProductLabeling m eV x).val
    edgeLabelCount (SimpleGraph.cycleGraph m ⊠ G) a b p f 0 =
        (3 * Nat.card G.edgeSet * q + Fintype.card V * q) *
          ((pisanoLegendreSet a b p (-1)).card + (pisanoLegendreSet a b p 0).card) ∧
      edgeLabelCount (SimpleGraph.cycleGraph m ⊠ G) a b p f 1 =
        (3 * Nat.card G.edgeSet * q + Fintype.card V * q) *
          (pisanoLegendreSet a b p 1).card := by
  classical
  obtain ⟨h0, h1⟩ := edgeLabelCount_cycleProd_eq G hpl hq eV
    (SimpleGraph.cycleGraph (q * Int.pisanoHoradam a b p) ⊠ G) true
    ((Finset.univ : Finset (V × V)).filter fun x ↦ x.1 = x.2 ∨ G.Adj x.1 x.2)
    (fun _ _ ↦ by simp [eq_comm, G.adj_comm]) (fun _ ↦ h8)
    (fun x y ↦ by
      rw [SimpleGraph.strongProd_adj_iff_three_cases]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]; tauto)
  have hK : ((if true = true then G.edgeFinset.card else 0) +
      ((Finset.univ : Finset (V × V)).filter fun x ↦ x.1 = x.2 ∨ G.Adj x.1 x.2).card) =
      3 * Nat.card G.edgeSet + Fintype.card V := by
    change G.edgeFinset.card + _ = _; rw [card_diag_or_adj_finset, card_edgeFinset_eq_natCard]; ring
  exact ⟨by rw [h0, hK]; ring, by rw [h1, hK]; ring⟩

/-! ### 3. Lexicographic, Cartesian, and Strong Product Cordiality -/

/-- For every finite connected graph `G`, integer `q ≥ 1`, and `0`-Pisano-Legendre prime `p`
relative to `(a, b)` satisfying `p ≡ ±1 (mod 8)`, the lexicographic product
$(C_{q \pi_p(a, b)}).\mathrm{lexProd}\ G$ is an `(a, b)`-FLC graph modulo `p`. -/
theorem isFibLegendreCordialGraph_cycleGraph_lexProd {V : Type*} [Fintype V] (G : SimpleGraph V)
    {a b : ℤ} {p q : ℕ} (hG : G.Connected) (hpl : IsPisanoLegendrePrime a b p 0)
    (hq : 1 ≤ q) (h8 : (p : ℤ) ≡ 1 [ZMOD 8] ∨ (p : ℤ) ≡ -1 [ZMOD 8]) :
    IsFibLegendreCordialGraph
      ((SimpleGraph.cycleGraph (q * Int.pisanoHoradam a b p)).lexProd G) a b p := by
  have : Fact p.Prime := ⟨hpl.prime⟩; rw [isFibLegendreCordialGraph_iff]
  refine ⟨SimpleGraph.Connected.lexProd (connected_cycleGraph_mul_pisano hpl hq) hG,
    ⟨cycleProductLabeling (q * Int.pisanoHoradam a b p) (Fintype.equivFin V), ?_⟩⟩
  obtain ⟨hc0, hc1⟩ := edgeLabelCount_lexProd G hpl hq h8 (Fintype.equivFin V)
  apply isFibLegendreCordialLabeling_of_equal_counts _ hpl
  rw [hc0, hc1, ← (card_pisanoLegendreSet_one_of_zero hpl).1]

/-- For every finite connected graph `G`, integer `q ≥ 1`, and `0`-Pisano-Legendre prime `p`
relative to `(a, b)` satisfying `p ≡ ±1 (mod 8)`, the Cartesian product
$C_{q \pi_p(a, b)} \square G$ is an `(a, b)`-FLC graph modulo `p`. -/
theorem isFibLegendreCordialGraph_cycleGraph_boxProd {V : Type*} [Fintype V] (G : SimpleGraph V)
    {a b : ℤ} {p q : ℕ} (hG : G.Connected) (hpl : IsPisanoLegendrePrime a b p 0)
    (hq : 1 ≤ q) (h8 : (p : ℤ) ≡ 1 [ZMOD 8] ∨ (p : ℤ) ≡ -1 [ZMOD 8]) :
    IsFibLegendreCordialGraph
      (SimpleGraph.cycleGraph (q * Int.pisanoHoradam a b p) □ G) a b p := by
  have : Fact p.Prime := ⟨hpl.prime⟩; rw [isFibLegendreCordialGraph_iff]
  refine ⟨SimpleGraph.Connected.boxProd (connected_cycleGraph_mul_pisano hpl hq) hG,
    ⟨cycleProductLabeling (q * Int.pisanoHoradam a b p) (Fintype.equivFin V), ?_⟩⟩
  obtain ⟨hc0, hc1⟩ := edgeLabelCount_boxProd G hpl hq h8 (Fintype.equivFin V)
  apply isFibLegendreCordialLabeling_of_equal_counts _ hpl
  rw [hc0, hc1, ← (card_pisanoLegendreSet_one_of_zero hpl).1]

/-- For every finite connected graph `G`, integer `q ≥ 1`, and `0`-Pisano-Legendre prime `p`
relative to `(a, b)` satisfying `p ≡ ±1 (mod 8)`, the strong product
$C_{q \pi_p(a, b)} \boxtimes G$ is an `(a, b)`-FLC graph modulo `p`. -/
theorem isFibLegendreCordialGraph_cycleGraph_strongProd {V : Type*} [Fintype V]
    (G : SimpleGraph V) {a b : ℤ} {p q : ℕ} (hG : G.Connected)
    (hpl : IsPisanoLegendrePrime a b p 0) (hq : 1 ≤ q)
    (h8 : (p : ℤ) ≡ 1 [ZMOD 8] ∨ (p : ℤ) ≡ -1 [ZMOD 8]) :
    IsFibLegendreCordialGraph
      (SimpleGraph.cycleGraph (q * Int.pisanoHoradam a b p) ⊠ G) a b p := by
  have : Fact p.Prime := ⟨hpl.prime⟩; rw [isFibLegendreCordialGraph_iff]
  refine ⟨SimpleGraph.Connected.strongProd (connected_cycleGraph_mul_pisano hpl hq) hG,
    ⟨cycleProductLabeling (q * Int.pisanoHoradam a b p) (Fintype.equivFin V), ?_⟩⟩
  obtain ⟨hc0, hc1⟩ := edgeLabelCount_strongProd G hpl hq h8 (Fintype.equivFin V)
  apply isFibLegendreCordialLabeling_of_equal_counts _ hpl
  rw [hc0, hc1, ← (card_pisanoLegendreSet_one_of_zero hpl).1]

/-! ### 4. Tensor Product: Unconditional Labeling, Bipartite Counterexample, and Weichsel Repair -/

/-- For every finite graph `G` (connected or disconnected), integer `q ≥ 1`, and
`0`-Pisano-Legendre prime `p` relative to `(a, b)` (without any modulo-`8` condition), the tensor
product $(C_{q \pi_p(a, b)}).\mathrm{tensorProd}\ G$ admits a bijective `(a, b)`-FLC labeling
modulo `p`. -/
theorem exists_isFibLegendreCordialLabeling_cycleGraph_tensorProd {V : Type*} [Fintype V]
    (G : SimpleGraph V) {a b : ℤ} {p q : ℕ} (hpl : IsPisanoLegendrePrime a b p 0) (hq : 1 ≤ q) :
    ∃ f : Fin (q * Int.pisanoHoradam a b p) × V ≃
        Fin (Fintype.card (Fin (q * Int.pisanoHoradam a b p) × V)),
      IsFibLegendreCordialLabeling
        ((SimpleGraph.cycleGraph (q * Int.pisanoHoradam a b p)).tensorProd G) a b p f := by
  have : Fact p.Prime := ⟨hpl.prime⟩
  refine ⟨cycleProductLabeling (q * Int.pisanoHoradam a b p) (Fintype.equivFin V), ?_⟩
  obtain ⟨hc0, hc1⟩ := edgeLabelCount_tensorProd G hpl hq (Fintype.equivFin V)
  apply isFibLegendreCordialLabeling_of_equal_counts _ hpl
  rw [hc0, hc1, ← (card_pisanoLegendreSet_one_of_zero hpl).1]

private lemma bne_eq_of_ne_of_ne {a₁ a₂ b₁ b₂ : Bool} (ha : a₁ ≠ a₂) (hb : b₁ ≠ b₂) :
    (a₁ != b₁) = (a₂ != b₂) := by
  cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;> simp_all

private lemma fin_two_decide_ne {x y : Fin 2} (h : x ≠ y) :
    decide (x = 1) ≠ decide (y = 1) := by fin_cases x <;> fin_cases y <;> simp_all

/-- The tensor product of an even cycle `cycleGraph m` (`3 ≤ m`, `Even m`) with any nonempty
bipartite graph `G` is disconnected: the joint parity coloring is invariant along every walk,
separating `(0, v₀)` from `(1, v₀)`. -/
theorem not_connected_even_cycleGraph_tensorProd_of_isBipartite {V : Type*} [Nonempty V]
    (G : SimpleGraph V) {m : ℕ} (hm : 3 ≤ m) (heven : Even m) (hBip : G.IsBipartite) :
    ¬ ((SimpleGraph.cycleGraph m).tensorProd G).Connected := by
  intro hconn; have : NeZero m := ⟨by omega⟩
  let c₁ : (SimpleGraph.cycleGraph m).Coloring Bool :=
    SimpleGraph.cycleGraph.bicoloring_of_even m heven
  obtain ⟨c₂⟩ := hBip
  let parity : Fin m × V → Bool := fun x ↦ c₁ x.1 != decide (c₂ x.2 = 1)
  have hwalk : ∀ {x y : Fin m × V},
      ((SimpleGraph.cycleGraph m).tensorProd G).Walk x y → parity x = parity y := by
    intro x y w; induction w with
    | nil => rfl
    | @cons x y z hadj _ ih =>
      rw [SimpleGraph.tensorProd_adj] at hadj
      exact (bne_eq_of_ne_of_ne (c₁.valid hadj.1) (fin_two_decide_ne (c₂.valid hadj.2))).trans ih
  let u₀ : Fin m := 0; let u₁ : Fin m := u₀ + 1; let v₀ : V := Classical.arbitrary V
  have hne01 : c₁ u₀ ≠ c₁ u₁ := c₁.valid (cycleGraph_adj_add_one hm u₀)
  obtain ⟨w⟩ := hconn.preconnected (u₀, v₀) (u₁, v₀)
  have heq : (c₁ u₀ != decide (c₂ v₀ = 1)) = (c₁ u₁ != decide (c₂ v₀ = 1)) := hwalk w
  have hc_eq : c₁ u₀ = c₁ u₁ := by
    cases hx : c₁ u₀ <;> cases hy : c₁ u₁ <;> cases hb : decide (c₂ v₀ = 1) <;> simp_all
  exact hne01 hc_eq

/-- For every `0`-Pisano-Legendre prime `p` relative to `(a, b)`, integer `q ≥ 1`, and nonempty
bipartite graph `G`, the tensor product $(C_{q \pi_p(a, b)}).\mathrm{tensorProd}\ G$ is
disconnected. -/
theorem not_connected_cycleGraph_tensorProd_of_isBipartite {V : Type*} [Nonempty V]
    (G : SimpleGraph V) {a b : ℤ} {p q : ℕ} (hpl : IsPisanoLegendrePrime a b p 0)
    (hq : 1 ≤ q) (hBip : G.IsBipartite) :
    ¬ ((SimpleGraph.cycleGraph (q * Int.pisanoHoradam a b p)).tensorProd G).Connected := by
  obtain ⟨heven, hpi4⟩ := even_and_four_le_pisanoHoradam_of_zero hpl
  exact not_connected_even_cycleGraph_tensorProd_of_isBipartite G
    (by nlinarith) (heven.mul_left q) hBip

/-- Concrete counterexample on `SimpleGraph.pathGraph 2` at `(a, b) = (0, 1)`, `p = 11`, and
`q = 1`: `pathGraph 2` is connected and `11` is a `0`-Pisano-Legendre prime relative to `(0, 1)`,
yet $(C_{1 \cdot \pi_{11}(0, 1)}).\mathrm{tensorProd}\ P_2$ is disconnected and therefore not a
`(0, 1)`-FLC graph modulo `11`. -/
theorem counterexample_cycleGraph_tensorProd_pathGraph_two :
    (SimpleGraph.pathGraph 2).Connected ∧
      IsPisanoLegendrePrime 0 1 11 0 ∧
      ¬ IsFibLegendreCordialGraph
        ((SimpleGraph.cycleGraph (1 * Int.pisanoHoradam 0 1 11)).tensorProd
          (SimpleGraph.pathGraph 2)) 0 1 11 := by
  refine ⟨SimpleGraph.connected_pathGraph_add_one 1, isPisanoLegendrePrime_zero_one_eleven, ?_⟩
  intro h; rw [isFibLegendreCordialGraph_iff] at h
  exact not_connected_cycleGraph_tensorProd_of_isBipartite (SimpleGraph.pathGraph 2)
    isPisanoLegendrePrime_zero_one_eleven (le_refl 1) (SimpleGraph.IsBipartite.pathGraph 2) h.1

private def altCyclePos {m : ℕ} [NeZero m] (u : Fin m) (b : Bool) : Fin m :=
  if b then u + 1 else u

private def flipParity : ℕ → Bool → Bool
  | 0, b => b
  | n + 1, b => flipParity n (!b)

private lemma flipParity_odd_false : ∀ k : ℕ, flipParity (2 * k + 1) false = true
  | 0 => rfl
  | k + 1 => by
    change flipParity ((2 * k + 1) + 2) false = true
    simp only [flipParity, Bool.not_not]; exact flipParity_odd_false k

private lemma altCyclePos_adj_not {m : ℕ} [NeZero m] (hm : 3 ≤ m) (u : Fin m) (b : Bool) :
    (SimpleGraph.cycleGraph m).Adj (altCyclePos u b) (altCyclePos u (!b)) := by
  cases b
  · exact cycleGraph_adj_add_one hm u
  · exact (cycleGraph_adj_add_one hm u).symm

private lemma tensorProd_reachable_alt {V : Type*} {G : SimpleGraph V} {m : ℕ} [NeZero m]
    (hm : 3 ≤ m) (u : Fin m) :
    ∀ {v₁ v₂ : V} (w : G.Walk v₁ v₂) (b : Bool),
      ((SimpleGraph.cycleGraph m).tensorProd G).Reachable
        (altCyclePos u b, v₁) (altCyclePos u (flipParity w.length b), v₂)
  | _, _, .nil, _ => SimpleGraph.Reachable.refl _
  | _, _, .cons hadj w', b =>
    (SimpleGraph.tensorProd_adj.mpr ⟨altCyclePos_adj_not hm u b, hadj⟩).reachable.trans
      (tensorProd_reachable_alt hm u w' (!b))

private def iterSucc {m : ℕ} [NeZero m] : ℕ → Fin m → Fin m
  | 0, u => u
  | n + 1, u => iterSucc n (u + 1)

private lemma iterSucc_add_one {m : ℕ} [NeZero m] :
    ∀ (n : ℕ) (u : Fin m), iterSucc n (u + 1) = iterSucc n u + 1
  | 0, _ => rfl
  | n + 1, u => iterSucc_add_one n (u + 1)

private lemma iterSucc_zero_val {m : ℕ} [NeZero m] (hm : 2 ≤ m) :
    ∀ n : ℕ, n < m → (iterSucc n (0 : Fin m)).val = n
  | 0, _ => rfl
  | n + 1, hlt => by
    rw [show iterSucc (n + 1) (0 : Fin m) = iterSucc n 0 + 1 from iterSucc_add_one n 0,
      fin_add_one_val hm, iterSucc_zero_val hm n (by omega)]
    simp only [hlt, ↓reduceIte]

private lemma tensorProd_reachable_forward {V : Type*} {G : SimpleGraph V} {m : ℕ} [NeZero m]
    (hm : 3 ≤ m) : ∀ {v₁ v₂ : V} (w : G.Walk v₁ v₂) (u : Fin m),
      ((SimpleGraph.cycleGraph m).tensorProd G).Reachable (u, v₁) (iterSucc w.length u, v₂)
  | _, _, .nil, _ => SimpleGraph.Reachable.refl _
  | _, _, .cons hadj w', u =>
    (SimpleGraph.tensorProd_adj.mpr ⟨cycleGraph_adj_add_one hm u, hadj⟩).reachable.trans
      (tensorProd_reachable_forward hm w' (u + 1))

/-- Weichsel forward sufficiency for cycle graphs: if `3 ≤ m` and `G` is connected and
non-bipartite, then $(C_m).\mathrm{tensorProd}\ G$ is connected. -/
theorem connected_cycleGraph_tensorProd_of_not_isBipartite {V : Type*} (G : SimpleGraph V)
    {m : ℕ} (hm : 3 ≤ m) (hG : G.Connected) (hnb : ¬ G.IsBipartite) :
    ((SimpleGraph.cycleGraph m).tensorProd G).Connected := by
  have : NeZero m := ⟨by omega⟩
  have hnot_even : ¬ ∀ v : V, ∀ w : G.Walk v v, Even w.length := by
    rwa [← SimpleGraph.isBipartite_iff_forall_walk_even_length]
  push Not at hnot_even; obtain ⟨v₀, w₀, hw₀⟩ := hnot_even
  obtain ⟨k, hk⟩ := hw₀
  have hshift : ∀ u : Fin m,
      ((SimpleGraph.cycleGraph m).tensorProd G).Reachable (u, v₀) (u + 1, v₀) := fun u ↦ by
    have halt := tensorProd_reachable_alt hm u w₀ false
    rw [hk, flipParity_odd_false] at halt; exact halt
  let u₀ : Fin m := 0
  have hbase_nat : ∀ n : ℕ,
      ((SimpleGraph.cycleGraph m).tensorProd G).Reachable (u₀, v₀) (iterSucc n u₀, v₀) := by
    intro n; induction n with
    | zero => exact SimpleGraph.Reachable.refl _
    | succ n ih =>
      rw [show iterSucc (n + 1) u₀ = iterSucc n u₀ + 1 from iterSucc_add_one n u₀]
      exact ih.trans (hshift (iterSucc n u₀))
  have hbase : ∀ u : Fin m,
      ((SimpleGraph.cycleGraph m).tensorProd G).Reachable (u₀, v₀) (u, v₀) := fun u ↦ by
    have hu : iterSucc u.val u₀ = u := Fin.ext (iterSucc_zero_val (by omega) u.val u.isLt)
    simpa [hu] using hbase_nat u.val
  have hreach : ∀ x : Fin m × V,
      ((SimpleGraph.cycleGraph m).tensorProd G).Reachable (u₀, v₀) x := by
    rintro ⟨u, v⟩; obtain ⟨w⟩ := hG.preconnected v v₀
    exact (hbase (iterSucc w.length u)).trans (tensorProd_reachable_forward hm w u).symm
  have : Nonempty (Fin m × V) := ⟨(u₀, v₀)⟩
  exact ⟨fun x y ↦ (hreach x).symm.trans (hreach y)⟩

/-- Exact Weichsel connectedness characterization for $(C_{q \pi_p(a, b)}).\mathrm{tensorProd}\ G$
when `G` is connected and `p` is a `0`-Pisano-Legendre prime relative to `(a, b)`: the tensor
product is connected if and only if `G` is not bipartite. -/
theorem connected_cycleGraph_tensorProd_iff_not_isBipartite {V : Type*} (G : SimpleGraph V)
    {a b : ℤ} {p q : ℕ} (hG : G.Connected) (hpl : IsPisanoLegendrePrime a b p 0) (hq : 1 ≤ q) :
    ((SimpleGraph.cycleGraph (q * Int.pisanoHoradam a b p)).tensorProd G).Connected ↔
      ¬ G.IsBipartite := by
  have : Nonempty V := hG.nonempty
  have hpi4 : 4 ≤ Int.pisanoHoradam a b p := (even_and_four_le_pisanoHoradam_of_zero hpl).2
  exact ⟨fun hconn hBip ↦ not_connected_cycleGraph_tensorProd_of_isBipartite G hpl hq hBip hconn,
    connected_cycleGraph_tensorProd_of_not_isBipartite G (by nlinarith) hG⟩

/-- Repaired tensor-product cordiality theorem: for every finite connected non-bipartite graph `G`,
integer `q ≥ 1`, and `0`-Pisano-Legendre prime `p` relative to `(a, b)`, the tensor product
$(C_{q \pi_p(a, b)}).\mathrm{tensorProd}\ G$ is an `(a, b)`-FLC graph modulo `p`. -/
theorem isFibLegendreCordialGraph_cycleGraph_tensorProd {V : Type*} [Fintype V]
    (G : SimpleGraph V) {a b : ℤ} {p q : ℕ} (hG : G.Connected) (hnb : ¬ G.IsBipartite)
    (hpl : IsPisanoLegendrePrime a b p 0) (hq : 1 ≤ q) :
    IsFibLegendreCordialGraph
      ((SimpleGraph.cycleGraph (q * Int.pisanoHoradam a b p)).tensorProd G) a b p := by
  rw [isFibLegendreCordialGraph_iff]
  exact ⟨(connected_cycleGraph_tensorProd_iff_not_isBipartite G hG hpl hq).mpr hnb,
    exists_isFibLegendreCordialLabeling_cycleGraph_tensorProd G hpl hq⟩

/-! ### 5. Concrete Joint Non-Vacuity Witness on `cycleGraph 3` at `p = 31` -/

/-- `SimpleGraph.cycleGraph 3` is not bipartite because its chromatic number is `3`. -/
theorem not_isBipartite_cycleGraph_three : ¬ (SimpleGraph.cycleGraph 3).IsBipartite := by
  rw [← SimpleGraph.chromaticNumber_le_two_iff_isBipartite,
    SimpleGraph.chromaticNumber_cycleGraph_of_odd 3 (by decide) (by decide)]; decide

/-- Concrete simultaneous instantiation of all four graph-product theorems (`lexProd`, `boxProd`,
`tensorProd`, and `strongProd`) on the connected non-bipartite graph `SimpleGraph.cycleGraph 3`
for the classical Fibonacci sequence `(a, b) = (0, 1)` at the `0`-Pisano-Legendre prime `p = 31`
(`31 ≡ -1 (mod 8)`, `π_31(0, 1) = 30`) and `q = 1`. -/
theorem isFibLegendreCordialGraph_all_products_cycleGraph_three_thirty_one :
    IsFibLegendreCordialGraph
      ((SimpleGraph.cycleGraph (1 * Int.pisanoHoradam 0 1 31)).lexProd (SimpleGraph.cycleGraph 3))
        0 1 31 ∧
    IsFibLegendreCordialGraph
      (SimpleGraph.cycleGraph (1 * Int.pisanoHoradam 0 1 31) □ SimpleGraph.cycleGraph 3)
        0 1 31 ∧
    IsFibLegendreCordialGraph
      ((SimpleGraph.cycleGraph (1 * Int.pisanoHoradam 0 1 31)).tensorProd
        (SimpleGraph.cycleGraph 3)) 0 1 31 ∧
    IsFibLegendreCordialGraph
      (SimpleGraph.cycleGraph (1 * Int.pisanoHoradam 0 1 31) ⊠ SimpleGraph.cycleGraph 3)
        0 1 31 := by
  have hconn : (SimpleGraph.cycleGraph 3).Connected := SimpleGraph.connected_cycleGraph_add_one
  have hpl : IsPisanoLegendrePrime 0 1 31 0 := isPisanoLegendrePrime_zero_one_thirty_one
  have h8 : ((31 : ℕ) : ℤ) ≡ 1 [ZMOD 8] ∨ ((31 : ℕ) : ℤ) ≡ -1 [ZMOD 8] := Or.inr (by decide)
  exact ⟨isFibLegendreCordialGraph_cycleGraph_lexProd (SimpleGraph.cycleGraph 3) hconn hpl
      (le_refl 1) h8,
    isFibLegendreCordialGraph_cycleGraph_boxProd (SimpleGraph.cycleGraph 3) hconn hpl
      (le_refl 1) h8,
    isFibLegendreCordialGraph_cycleGraph_tensorProd (SimpleGraph.cycleGraph 3) hconn
      not_isBipartite_cycleGraph_three hpl (le_refl 1),
    isFibLegendreCordialGraph_cycleGraph_strongProd (SimpleGraph.cycleGraph 3) hconn hpl
      (le_refl 1) h8⟩

end Papers.arxiv_2601_10561
