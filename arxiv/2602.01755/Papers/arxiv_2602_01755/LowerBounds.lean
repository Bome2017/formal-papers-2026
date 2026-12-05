module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luis M. B. Varona, "A polynomial-time
   algorithm for recognizing high-bandwidth graphs", arXiv:2602.01755,
   https://arxiv.org/abs/2602.01755. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Papers.arxiv_2602_01755.Defs

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith

/-!
# Bandwidth Lower Bounds `α(G)` and `γ(G)` (`arXiv:2602.01755`, Proposition 3.4(i) and (iii))

Formalizes parts (i) and (iii) of Proposition 3.4 from Luis M. B. Varona,
*"A polynomial-time algorithm for recognizing high-bandwidth graphs"* (`arXiv:2602.01755`,
`main.tex:334-353`):

* **Proposition 3.4(i)**: `alphaBound_le_graphBandwidth` (`α(G) ≤ β(G)`) and
  `gammaBound_le_graphBandwidth` (`γ(G) ≤ β(G)`), proved directly from first principles.
* **Proposition 3.4(iii)**: exact evaluations on the complete bipartite graphs `K_{n,n}`
  (`alphaBound_completeBipartiteGraph`, `gammaBound_completeBipartiteGraph`,
  `alphaBound_lt_gammaBound_completeBipartiteGraph` for all `n ≥ 2`) and the lollipop graphs
  `L_{n,n}` (`lollipopGraph`, `alphaBound_lollipopGraph`, `gammaBound_lollipopGraph`,
  `gammaBound_lt_alphaBound_lollipopGraph` for all `n ≥ 5`), establishing that neither bound
  consistently dominates the other.

Part (ii) (`O(mn)` time and `O(n)` auxiliary space computability on the word RAM) is proved in
`Papers/arxiv_2602_01755/WordRAMAlphaGamma.lean`.
-/

public section

namespace Papers.arxiv_2602_01755

open SimpleGraph

/-! ### Proposition 3.4(i): `α(G) ≤ β(G)` and `γ(G) ≤ β(G)` -/

private lemma natDist_triangle (a b c : ℕ) :
    Nat.dist a c ≤ Nat.dist a b + Nat.dist b c := by
  rw [Nat.dist, Nat.dist, Nat.dist]
  omega

private lemma natDist_le_walk_length_mul_layoutBandwidth {V : Type*} [Fintype V]
    {G : SimpleGraph V} (π : Layout V) {u v : V} (w : G.Walk u v) :
    Nat.dist (π u).val (π v).val ≤ w.length * layoutBandwidth G π := by
  induction w with
  | nil => simp
  | @cons a b c hadj w' ih =>
    have hstep : Nat.dist (π a).val (π b).val ≤ layoutBandwidth G π :=
      dist_le_layoutBandwidth hadj
    have htri := natDist_triangle (π a).val (π b).val (π c).val
    simp only [Walk.length_cons, Nat.add_mul, one_mul]
    omega

private lemma natDist_le_dist_mul_layoutBandwidth {V : Type*} [Fintype V]
    {G : SimpleGraph V} (π : Layout V) {u v : V} (h : G.Reachable u v) :
    Nat.dist (π u).val (π v).val ≤ G.dist u v * layoutBandwidth G π := by
  obtain ⟨w, hw⟩ := h.exists_walk_length_eq_dist
  rw [← hw]
  exact natDist_le_walk_length_mul_layoutBandwidth π w

/-- **Proposition 3.4(i) (`proposition:3.4`, `main.tex:339`)**: `α(G) ≤ β(G)` for every finite
graph `G`. -/
theorem alphaBound_le_graphBandwidth {V : Type*} [Fintype V] (G : SimpleGraph V) :
    alphaBound G ≤ graphBandwidth G := by
  classical
  obtain ⟨π, hπ⟩ := exists_layout_layoutBandwidth_eq G
  set b := graphBandwidth G
  rw [alphaBound_le_iff]
  intro v
  rw [alphaVertex_le_iff]
  intro k hk1 _
  rw [natCeilDiv_le_iff (by omega : 0 < 2 * k)]
  let f : {u : V // u ∈ kHopNeighborhood G v k} → Fin (k * b) ⊕ Fin (k * b) := fun u ↦
    have hu := mem_kHopNeighborhood_iff_dist.mp u.2
    have hdist : Nat.dist (π v).val (π u.1).val ≤ k * b := by
      have h1 := natDist_le_dist_mul_layoutBandwidth π hu.1
      rw [hπ] at h1
      exact h1.trans (Nat.mul_le_mul_right b hu.2.2)
    have hne : (π u.1).val ≠ (π v).val := by
      intro heq
      have huv : u.1 = v := π.injective (Fin.ext heq)
      rw [huv, SimpleGraph.dist_self] at hu
      omega
    if hlt : (π u.1).val < (π v).val then
      Sum.inl ⟨(π v).val - (π u.1).val - 1, by rw [Nat.dist] at hdist; omega⟩
    else
      Sum.inr ⟨(π u.1).val - (π v).val - 1, by rw [Nat.dist] at hdist; omega⟩
  have hfinj : Function.Injective f := by
    intro u₁ u₂ heq
    dsimp only [f] at heq
    have hne₁ : (π u₁.1).val ≠ (π v).val := fun h ↦ by
      have huv : u₁.1 = v := π.injective (Fin.ext h)
      have hu := mem_kHopNeighborhood_iff_dist.mp u₁.2
      rw [huv, SimpleGraph.dist_self] at hu
      omega
    have hne₂ : (π u₂.1).val ≠ (π v).val := fun h ↦ by
      have huv : u₂.1 = v := π.injective (Fin.ext h)
      have hu := mem_kHopNeighborhood_iff_dist.mp u₂.2
      rw [huv, SimpleGraph.dist_self] at hu
      omega
    split_ifs at heq with h₁ h₂ h₂
    · simp only [Sum.inl.injEq, Fin.ext_iff] at heq
      exact Subtype.ext (π.injective (Fin.ext (by omega)))
    · simp only [Sum.inr.injEq, Fin.ext_iff] at heq
      exact Subtype.ext (π.injective (Fin.ext (by omega)))
  have hcard : (kHopNeighborhood G v k).card ≤ Fintype.card (Fin (k * b) ⊕ Fin (k * b)) := by
    rw [← Fintype.card_coe]
    exact Fintype.card_le_of_injective f hfinj
  simp only [Fintype.card_sum, Fintype.card_fin] at hcard
  linarith

/-- **Proposition 3.4(i) (`proposition:3.4`, `main.tex:339`)**: `γ(G) ≤ β(G)` for every finite
graph `G`. -/
theorem gammaBound_le_graphBandwidth {V : Type*} [Fintype V] (G : SimpleGraph V) :
    gammaBound G ≤ graphBandwidth G := by
  classical
  by_cases hV : IsEmpty V
  · rw [gammaBound_eq_zero_of_isEmpty]
    exact Nat.zero_le _
  · rw [not_isEmpty_iff] at hV
    obtain ⟨π, hπ⟩ := exists_layout_layoutBandwidth_eq G
    set b := graphBandwidth G
    let v₀ : V := π.symm ⟨0, Fintype.card_pos⟩
    have hv₀ : (π v₀).val = 0 := by simp [v₀]
    refine (gammaBound_le_gammaVertex G v₀).trans ?_
    rw [gammaVertex_le_iff]
    intro k hk1 _
    rw [natCeilDiv_le_iff (by omega : 0 < k)]
    let f : {u : V // u ∈ kHopNeighborhood G v₀ k} → Fin (k * b) := fun u ↦
      have hu := mem_kHopNeighborhood_iff_dist.mp u.2
      have hdist : (π u.1).val ≤ k * b := by
        have h1 := natDist_le_dist_mul_layoutBandwidth π hu.1
        rw [hπ, hv₀, Nat.dist, Nat.zero_sub, Nat.sub_zero, Nat.zero_add] at h1
        exact h1.trans (Nat.mul_le_mul_right b hu.2.2)
      have hpos : 0 < (π u.1).val := by
        by_contra h0
        have heq : (π u.1).val = (π v₀).val := by omega
        have huv : u.1 = v₀ := π.injective (Fin.ext heq)
        rw [huv, SimpleGraph.dist_self] at hu
        omega
      ⟨(π u.1).val - 1, by omega⟩
    have hfinj : Function.Injective f := by
      intro u₁ u₂ heq
      have hval : (π u₁.1).val - 1 = (π u₂.1).val - 1 := congrArg Fin.val heq
      have hpos₁ : 0 < (π u₁.1).val := by
        by_contra h0
        have huv : u₁.1 = v₀ := π.injective (Fin.ext (by omega))
        have hu := mem_kHopNeighborhood_iff_dist.mp u₁.2
        rw [huv, SimpleGraph.dist_self] at hu
        omega
      have hpos₂ : 0 < (π u₂.1).val := by
        by_contra h0
        have huv : u₂.1 = v₀ := π.injective (Fin.ext (by omega))
        have hu := mem_kHopNeighborhood_iff_dist.mp u₂.2
        rw [huv, SimpleGraph.dist_self] at hu
        omega
      exact Subtype.ext (π.injective (Fin.ext (by omega)))
    have hcard : (kHopNeighborhood G v₀ k).card ≤ Fintype.card (Fin (k * b)) := by
      rw [← Fintype.card_coe]
      exact Fintype.card_le_of_injective f hfinj
    simpa [Fintype.card_fin] using hcard

/-! ### Proposition 3.4(iii), Part 1: Complete Bipartite Graphs `K_{n,n}` -/

private lemma completeBipartiteGraph_adj_iff_isLeft_ne {n : ℕ} (u v : Fin n ⊕ Fin n) :
    (completeBipartiteGraph (Fin n) (Fin n)).Adj u v ↔ u.isLeft ≠ v.isLeft := by
  rcases u with a | a <;> rcases v with b | b <;> simp [completeBipartiteGraph]

private lemma edist_completeBipartiteGraph {n : ℕ} (hn : 2 ≤ n)
    (u v : Fin n ⊕ Fin n) :
    (completeBipartiteGraph (Fin n) (Fin n)).edist u v =
      if u = v then 0
      else if u.isLeft ≠ v.isLeft then 1
      else 2 := by
  set G := completeBipartiteGraph (Fin n) (Fin n)
  by_cases huv : u = v
  · subst huv; simp
  · simp only [huv, ↓reduceIte]
    split_ifs with hside
    · exact SimpleGraph.edist_eq_one_iff_adj.mpr
        ((completeBipartiteGraph_adj_iff_isLeft_ne u v).mpr hside)
    · have hadj : ¬ G.Adj u v := mt (completeBipartiteGraph_adj_iff_isLeft_ne u v).mp hside
      refine le_antisymm ?_ ?_
      · rcases u with a | a <;> rcases v with b | b
        · have h1 : G.Adj (.inl a) (.inr ⟨0, by omega⟩) := Or.inl ⟨rfl, rfl⟩
          have h2 : G.Adj (.inr ⟨0, by omega⟩) (.inl b) := Or.inr ⟨rfl, rfl⟩
          exact SimpleGraph.edist_le (Walk.cons h1 (Walk.cons h2 Walk.nil))
        · exact False.elim (hside (by simp))
        · exact False.elim (hside (by simp))
        · have h1 : G.Adj (.inr a) (.inl ⟨0, by omega⟩) := Or.inr ⟨rfl, rfl⟩
          have h2 : G.Adj (.inl ⟨0, by omega⟩) (.inr b) := Or.inl ⟨rfl, rfl⟩
          exact SimpleGraph.edist_le (Walk.cons h1 (Walk.cons h2 Walk.nil))
      · by_contra hlt
        have hle1 : G.edist u v ≤ 1 := by
          cases hd : G.edist u v with
          | top => rw [hd] at hlt; simp at hlt
          | coe d =>
            rw [hd] at hlt
            have : d < 2 := Nat.cast_lt.mp (not_le.mp hlt)
            exact Nat.cast_le.mpr (by omega)
        rcases eq_or_lt_of_le hle1 with h1 | h0
        · exact hadj (SimpleGraph.edist_eq_one_iff_adj.mp h1)
        · have hd0 : G.edist u v = 0 := by
            cases hd : G.edist u v with
            | top => rw [hd] at h0; simp at h0
            | coe d =>
              rw [hd] at h0
              have : d < 1 := Nat.cast_lt.mp h0
              have : d = 0 := by omega
              subst this; rfl
          exact huv (SimpleGraph.edist_eq_zero_iff.mp hd0)

private lemma dist_completeBipartiteGraph {n : ℕ} (hn : 2 ≤ n)
    (u v : Fin n ⊕ Fin n) :
    (completeBipartiteGraph (Fin n) (Fin n)).dist u v =
      if u = v then 0
      else if u.isLeft ≠ v.isLeft then 1
      else 2 := by
  rw [SimpleGraph.dist, edist_completeBipartiteGraph hn u v]
  split_ifs <;> rfl

private lemma eccentricity_completeBipartiteGraph {n : ℕ} (hn : 2 ≤ n)
    (v : Fin n ⊕ Fin n) :
    eccentricity (completeBipartiteGraph (Fin n) (Fin n)) v = 2 := by
  refine le_antisymm ?_ ?_
  · rw [eccentricity_le_iff]
    intro u
    rw [dist_completeBipartiteGraph hn v u]
    split_ifs <;> omega
  · rcases v with a | a
    · let b : Fin n := if a.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
      have hab : a ≠ b := by
        dsimp [b]
        split_ifs with h0
        · exact Fin.ext_iff.ne.mpr (by dsimp; omega)
        · exact Fin.ext_iff.ne.mpr (by dsimp; omega)
      have hle := dist_le_eccentricity (completeBipartiteGraph (Fin n) (Fin n)) (.inl a) (.inl b)
      rw [dist_completeBipartiteGraph hn] at hle
      simpa [hab] using hle
    · let b : Fin n := if a.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
      have hab : a ≠ b := by
        dsimp [b]
        split_ifs with h0
        · exact Fin.ext_iff.ne.mpr (by dsimp; omega)
        · exact Fin.ext_iff.ne.mpr (by dsimp; omega)
      have hle := dist_le_eccentricity (completeBipartiteGraph (Fin n) (Fin n)) (.inr a) (.inr b)
      rw [dist_completeBipartiteGraph hn] at hle
      simpa [hab] using hle

private lemma card_kHopNeighborhood_completeBipartiteGraph_one {n : ℕ} (hn : 2 ≤ n)
    (v : Fin n ⊕ Fin n) :
    (kHopNeighborhood (completeBipartiteGraph (Fin n) (Fin n)) v 1).card = n := by
  classical
  have hmem : ∀ u : Fin n ⊕ Fin n,
      u ∈ kHopNeighborhood (completeBipartiteGraph (Fin n) (Fin n)) v 1 ↔
        v.isLeft ≠ u.isLeft := by
    intro u
    rw [mem_kHopNeighborhood, edist_completeBipartiteGraph hn v u]
    split_ifs with heq hside
    · subst heq; simp
    · simp [hside]
    · simp [hside]
  rcases v with a | a
  · have hbij : (kHopNeighborhood (completeBipartiteGraph (Fin n) (Fin n)) (.inl a) 1).card =
        Fintype.card (Fin n) := by
      refine (Finset.card_bij (fun (b : Fin n) _ ↦ Sum.inr b) ?_ ?_ ?_).symm
      · intro b _; rw [hmem]; simp
      · intro _ _ _ _ h; exact Sum.inr.inj h
      · intro u hu
        rw [hmem] at hu
        rcases u with b | b
        · simp at hu
        · exact ⟨b, Finset.mem_univ b, rfl⟩
    rw [hbij, Fintype.card_fin]
  · have hbij : (kHopNeighborhood (completeBipartiteGraph (Fin n) (Fin n)) (.inr a) 1).card =
        Fintype.card (Fin n) := by
      refine (Finset.card_bij (fun (b : Fin n) _ ↦ Sum.inl b) ?_ ?_ ?_).symm
      · intro b _; rw [hmem]; simp
      · intro _ _ _ _ h; exact Sum.inl.inj h
      · intro u hu
        rw [hmem] at hu
        rcases u with b | b
        · exact ⟨b, Finset.mem_univ b, rfl⟩
        · simp at hu
    rw [hbij, Fintype.card_fin]

private lemma card_kHopNeighborhood_completeBipartiteGraph_two {n : ℕ} (hn : 2 ≤ n)
    (v : Fin n ⊕ Fin n) :
    (kHopNeighborhood (completeBipartiteGraph (Fin n) (Fin n)) v 2).card = 2 * n - 1 := by
  classical
  have heq : kHopNeighborhood (completeBipartiteGraph (Fin n) (Fin n)) v 2 =
      Finset.univ.erase v := by
    ext u
    rw [mem_kHopNeighborhood, edist_completeBipartiteGraph hn v u, Finset.mem_erase]
    split_ifs with huv hside
    · subst huv; simp
    · simp [Ne.symm huv]
    · simp [Ne.symm huv]
  rw [heq, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_sum,
    Fintype.card_fin]
  omega

/-- **Proposition 3.4(iii) (`main.tex:349`)**: For `n ≥ 2`, `α(K_{n,n}) = ⌈n / 2⌉`. -/
theorem alphaBound_completeBipartiteGraph {n : ℕ} (hn : 2 ≤ n) :
    alphaBound (completeBipartiteGraph (Fin n) (Fin n)) = natCeilDiv n 2 := by
  set G := completeBipartiteGraph (Fin n) (Fin n)
  have hv : ∀ v : Fin n ⊕ Fin n, alphaVertex G v = natCeilDiv n 2 := by
    intro v
    have hecc := eccentricity_completeBipartiteGraph hn v
    refine le_antisymm ?_ ?_
    · rw [alphaVertex_le_iff]
      intro k hk1 hke
      rw [hecc] at hke
      have hcases : k = 1 ∨ k = 2 := by omega
      rcases hcases with rfl | rfl
      · rw [card_kHopNeighborhood_completeBipartiteGraph_one hn v, mul_one]
      · rw [card_kHopNeighborhood_completeBipartiteGraph_two hn v, natCeilDiv_le_iff (by omega)]
        have h1 : n ≤ 2 * natCeilDiv n 2 := (natCeilDiv_le_iff (by omega)).mp le_rfl
        omega
    · have hle := le_alphaVertex_of_mem (G := G) (v := v) (k := 1) le_rfl (hecc ▸ by decide)
      rwa [card_kHopNeighborhood_completeBipartiteGraph_one hn v, mul_one] at hle
  refine le_antisymm ?_ ?_
  · rw [alphaBound_le_iff]
    intro v
    exact (hv v).le
  · have hle := alphaVertex_le_alphaBound G (Sum.inl ⟨0, by omega⟩)
    rwa [hv] at hle

/-- **Proposition 3.4(iii) (`main.tex:349`)**: For `n ≥ 2`, `γ(K_{n,n}) = n`. -/
theorem gammaBound_completeBipartiteGraph {n : ℕ} (hn : 2 ≤ n) :
    gammaBound (completeBipartiteGraph (Fin n) (Fin n)) = n := by
  set G := completeBipartiteGraph (Fin n) (Fin n)
  have hv : ∀ v : Fin n ⊕ Fin n, gammaVertex G v = n := by
    intro v
    have hecc := eccentricity_completeBipartiteGraph hn v
    refine le_antisymm ?_ ?_
    · rw [gammaVertex_le_iff]
      intro k hk1 hke
      rw [hecc] at hke
      have hcases : k = 1 ∨ k = 2 := by omega
      rcases hcases with rfl | rfl
      · rw [card_kHopNeighborhood_completeBipartiteGraph_one hn v, natCeilDiv_le_iff (by omega)]
        omega
      · rw [card_kHopNeighborhood_completeBipartiteGraph_two hn v, natCeilDiv_le_iff (by omega)]
        omega
    · have hle := le_gammaVertex_of_mem (G := G) (v := v) (k := 1) le_rfl (hecc ▸ by decide)
      rw [card_kHopNeighborhood_completeBipartiteGraph_one hn v] at hle
      have h1 : natCeilDiv n 1 = n := by
        refine le_antisymm ((natCeilDiv_le_iff (by omega)).mpr (by omega)) ?_
        have h := (natCeilDiv_le_iff (by omega : 0 < 1)).mp (le_rfl : natCeilDiv n 1 ≤ _)
        omega
      rwa [h1] at hle
  have : Nonempty (Fin n ⊕ Fin n) := ⟨Sum.inl ⟨0, by omega⟩⟩
  rw [gammaBound_eq_inf']
  refine le_antisymm ?_ ?_
  · exact (Finset.inf'_le (f := gammaVertex G) (Finset.mem_univ (Sum.inl ⟨0, by omega⟩))).trans
      (hv _).le
  · refine Finset.le_inf' _ _ fun v _ ↦ (hv v).ge

/-- **Proposition 3.4(iii) (`main.tex:349`)**: For every `n ≥ 2`, `α(K_{n,n}) < γ(K_{n,n})`. -/
theorem alphaBound_lt_gammaBound_completeBipartiteGraph {n : ℕ} (hn : 2 ≤ n) :
    alphaBound (completeBipartiteGraph (Fin n) (Fin n)) <
      gammaBound (completeBipartiteGraph (Fin n) (Fin n)) := by
  rw [alphaBound_completeBipartiteGraph hn, gammaBound_completeBipartiteGraph hn]
  have h : natCeilDiv n 2 ≤ n - 1 := (natCeilDiv_le_iff (by omega)).mpr (by omega)
  omega

/-! ### Proposition 3.4(iii), Part 2: Lollipop Graphs `L_{n,n}` -/

/-- The lollipop graph `L_{r, s}` on `Fin r ⊕ Fin s`: a complete graph `K_r` on `Fin r` joined to
a path graph `P_s` on `Fin s` by a single bridge edge between clique vertex `r - 1` and path
vertex `0`. -/
def lollipopGraph (r s : ℕ) : SimpleGraph (Fin r ⊕ Fin s) where
  Adj u v :=
    match u, v with
    | .inl a, .inl b => a ≠ b
    | .inr i, .inr j => (pathGraph s).Adj i j
    | .inl a, .inr i => a.val + 1 = r ∧ i.val = 0
    | .inr i, .inl a => a.val + 1 = r ∧ i.val = 0
  symm := ⟨fun u v h ↦ by
    rcases u with a | i <;> rcases v with b | j <;> first | exact h.symm | exact h⟩
  loopless := ⟨fun u h ↦ by
    rcases u with a | i
    · exact h rfl
    · exact (pathGraph s).loopless.irrefl i h⟩

private def lollipopDist (r s : ℕ) : Fin r ⊕ Fin s → Fin r ⊕ Fin s → ℕ
  | .inl a, .inl b => if a = b then 0 else 1
  | .inr i, .inr j => Nat.dist i.val j.val
  | .inl a, .inr i => if a.val + 1 = r then i.val + 1 else i.val + 2
  | .inr i, .inl a => if a.val + 1 = r then i.val + 1 else i.val + 2

private lemma lollipopDist_step {r s : ℕ} {x y : Fin r ⊕ Fin s}
    (hadj : (lollipopGraph r s).Adj x y) (z : Fin r ⊕ Fin s) :
    lollipopDist r s x z ≤ lollipopDist r s y z + 1 := by
  rcases x with a | i <;> rcases y with b | j <;> rcases z with c | l <;>
    simp only [lollipopGraph, lollipopDist, pathGraph_adj, Nat.dist] at hadj ⊢
  · split_ifs <;> omega
  · split_ifs <;> omega
  · rcases hadj with ⟨ha, hj⟩
    split_ifs <;> omega
  · rcases hadj with ⟨ha, hj⟩
    split_ifs; omega
  · rcases hadj with ⟨hb, hi⟩
    by_cases hcr : c.val + 1 = r
    · simp only [hcr, ↓reduceIte]; split_ifs <;> omega
    · simp only [hcr, ↓reduceIte]
      have hbc : b ≠ c := fun h ↦ by subst h; exact hcr hb
      simp only [hbc, ↓reduceIte]; omega
  · rcases hadj with ⟨hb, hi⟩
    split_ifs; omega
  · split_ifs <;> omega
  · omega

private lemma lollipopDist_le_walk_length {r s : ℕ} {u v : Fin r ⊕ Fin s}
    (w : (lollipopGraph r s).Walk u v) :
    lollipopDist r s u v ≤ w.length := by
  induction w with
  | nil =>
    rename_i x
    rcases x with a | i <;> simp [lollipopDist]
  | @cons a b c hadj w' ih =>
    have hstep := lollipopDist_step hadj c
    simp only [Walk.length_cons]
    omega

private lemma exists_walk_lollipop_path {r s : ℕ} :
    ∀ (d : ℕ) (i j : Fin s), Nat.dist i.val j.val = d →
      ∃ w : (lollipopGraph r s).Walk (.inr i) (.inr j), w.length = d
  | 0, i, j, h => by
    have hij : i = j := Fin.ext (by rw [Nat.dist] at h; omega)
    subst hij
    exact ⟨.nil, rfl⟩
  | d + 1, i, j, h => by
    rw [Nat.dist] at h
    rcases lt_or_gt_of_ne (show i.val ≠ j.val by omega) with hlt | hgt
    · let i' : Fin s := ⟨i.val + 1, by have := j.isLt; omega⟩
      have hadj : (lollipopGraph r s).Adj (.inr i) (.inr i') := by
        change (pathGraph s).Adj i i'
        rw [pathGraph_adj]
        left; dsimp [i']
      obtain ⟨w', hw'⟩ := exists_walk_lollipop_path d i' j (by rw [Nat.dist]; dsimp [i']; omega)
      exact ⟨.cons hadj w', by simp [hw']⟩
    · let i' : Fin s := ⟨i.val - 1, by have := i.isLt; omega⟩
      have hadj : (lollipopGraph r s).Adj (.inr i) (.inr i') := by
        change (pathGraph s).Adj i i'
        rw [pathGraph_adj]
        right; dsimp [i']; omega
      obtain ⟨w', hw'⟩ := exists_walk_lollipop_path d i' j (by rw [Nat.dist]; dsimp [i']; omega)
      exact ⟨.cons hadj w', by simp [hw']⟩

private lemma exists_walk_lollipopDist {r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s)
    (u v : Fin r ⊕ Fin s) :
    ∃ w : (lollipopGraph r s).Walk u v, w.length = lollipopDist r s u v := by
  let tip : Fin r := ⟨r - 1, by omega⟩
  let head : Fin s := ⟨0, by omega⟩
  have hbridge : (lollipopGraph r s).Adj (.inl tip) (.inr head) := by
    change tip.val + 1 = r ∧ head.val = 0
    dsimp [tip, head]; omega
  rcases u with a | i <;> rcases v with b | j
  · dsimp [lollipopDist]
    by_cases hab : a = b
    · subst hab; simp only [↓reduceIte]; exact ⟨.nil, rfl⟩
    · simp only [hab, ↓reduceIte]
      have hadj : (lollipopGraph r s).Adj (.inl a) (.inl b) := hab
      exact ⟨.cons hadj .nil, rfl⟩
  · dsimp [lollipopDist]
    obtain ⟨wp, hwp⟩ := exists_walk_lollipop_path (r := r) j.val head j (by
      rw [Nat.dist]; dsimp [head]; omega)
    by_cases ha : a.val + 1 = r
    · simp only [ha, ↓reduceIte]
      have hat : a = tip := Fin.ext (by dsimp [tip]; omega)
      subst hat
      exact ⟨.cons hbridge wp, by simp [hwp]⟩
    · simp only [ha, ↓reduceIte]
      have hne : (lollipopGraph r s).Adj (.inl a) (.inl tip) :=
        Fin.ext_iff.ne.mpr (by dsimp [tip]; omega)
      exact ⟨.cons hne (.cons hbridge wp), by simp [hwp]⟩
  · dsimp [lollipopDist]
    obtain ⟨wp, hwp⟩ := exists_walk_lollipop_path (r := r) i.val i head (by
      rw [Nat.dist]; dsimp [head]; omega)
    by_cases ha : b.val + 1 = r
    · simp only [ha, ↓reduceIte]
      have hbt : b = tip := Fin.ext (by dsimp [tip]; omega)
      subst hbt
      exact ⟨wp.append (.cons hbridge.symm .nil), by simp [hwp]⟩
    · simp only [ha, ↓reduceIte]
      have hne : (lollipopGraph r s).Adj (.inl tip) (.inl b) :=
        Fin.ext_iff.ne.mpr (by dsimp [tip]; omega)
      exact ⟨wp.append (.cons hbridge.symm (.cons hne .nil)), by simp [hwp]⟩
  · exact exists_walk_lollipop_path (Nat.dist i.val j.val) i j rfl

private lemma edist_lollipopGraph {r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s)
    (u v : Fin r ⊕ Fin s) :
    (lollipopGraph r s).edist u v = (lollipopDist r s u v : ℕ∞) := by
  refine le_antisymm ?_ ?_
  · obtain ⟨w, hw⟩ := exists_walk_lollipopDist hr hs u v
    exact (SimpleGraph.edist_le w).trans_eq (by rw [hw])
  · rw [SimpleGraph.edist_eq_sInf]
    refine le_sInf ?_
    rintro _ ⟨w, rfl⟩
    exact Nat.cast_le.mpr (lollipopDist_le_walk_length w)

private lemma dist_lollipopGraph {r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s)
    (u v : Fin r ⊕ Fin s) :
    (lollipopGraph r s).dist u v = lollipopDist r s u v := by
  rw [SimpleGraph.dist, edist_lollipopGraph hr hs u v, ENat.toNat_natCast]

private lemma card_kHopNeighborhood_lollipop_tip_one {n : ℕ} (hn : 2 ≤ n) :
    (kHopNeighborhood (lollipopGraph n n) (.inl ⟨n - 1, by omega⟩) 1).card = n := by
  classical
  let tip : Fin n := ⟨n - 1, by omega⟩
  let head : Fin n := ⟨0, by omega⟩
  let s := kHopNeighborhood (lollipopGraph n n) (.inl tip) 1
  have hmem : ∀ u : Fin n ⊕ Fin n, u ∈ s ↔
      (∃ a : Fin n, u = .inl a ∧ a ≠ tip) ∨ u = .inr head := by
    intro u
    rw [mem_kHopNeighborhood, edist_lollipopGraph (by omega) (by omega)]
    have h1 : (1 : ℕ∞) = ((1 : ℕ) : ℕ∞) := rfl
    rw [h1, Nat.cast_le, Nat.cast_le]
    rcases u with a | i
    · dsimp [lollipopDist]
      split_ifs with h
      · subst h; simp
      · simp [Ne.symm h]
    · dsimp [lollipopDist, tip]
      have htip : n - 1 + 1 = n := by omega
      simp only [htip, ↓reduceIte, Sum.inr.injEq, Fin.ext_iff, head,
        reduceCtorEq, false_and, exists_false, false_or]
      omega
  have hbij : s.card = Fintype.card (Fin n) := by
    refine (Finset.card_bij
      (fun (a : Fin n) _ ↦ if a = tip then Sum.inr head else Sum.inl a) ?_ ?_ ?_).symm
    · intro a _
      rw [hmem]
      split_ifs with h
      · exact Or.inr rfl
      · exact Or.inl ⟨a, rfl, h⟩
    · intro a₁ _ a₂ _ heq
      split_ifs at heq with h₁ h₂ h₂
      · exact h₁.trans h₂.symm
      · exact Sum.inl.inj heq
    · intro u hu
      rw [hmem] at hu
      rcases hu with ⟨a, rfl, hne⟩ | rfl
      · exact ⟨a, Finset.mem_univ a, by simp [hne]⟩
      · exact ⟨tip, Finset.mem_univ tip, by simp⟩
  rw [hbij, Fintype.card_fin]

private lemma card_kHopNeighborhood_lollipop_le {n : ℕ} (hn : 2 ≤ n)
    (v : Fin n ⊕ Fin n) (k : ℕ) (hk : 1 ≤ k) :
    (kHopNeighborhood (lollipopGraph n n) v k).card ≤ 2 * k * natCeilDiv n 2 := by
  classical
  have hceil : n ≤ 2 * natCeilDiv n 2 := (natCeilDiv_le_iff (by decide : 0 < 2)).mp le_rfl
  set S := kHopNeighborhood (lollipopGraph n n) v k
  have hsub_le : S.card ≤ (Finset.univ.filter fun u : Fin n ⊕ Fin n ↦
      1 ≤ lollipopDist n n v u ∧ lollipopDist n n v u ≤ k).card := by
    refine Finset.card_le_card fun u hu ↦ ?_
    rw [mem_kHopNeighborhood, edist_lollipopGraph (by omega) (by omega)] at hu
    have h1 : (1 : ℕ∞) = ((1 : ℕ) : ℕ∞) := rfl
    rw [h1, Nat.cast_le, Nat.cast_le] at hu
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩
  have hsplit : (Finset.univ.filter fun u : Fin n ⊕ Fin n ↦
      1 ≤ lollipopDist n n v u ∧ lollipopDist n n v u ≤ k).card =
      (Finset.univ.filter fun a : Fin n ↦
        1 ≤ lollipopDist n n v (.inl a) ∧ lollipopDist n n v (.inl a) ≤ k).card +
      (Finset.univ.filter fun i : Fin n ↦
        1 ≤ lollipopDist n n v (.inr i) ∧ lollipopDist n n v (.inr i) ≤ k).card := by
    let sL := Finset.univ.filter fun a : Fin n ↦
      1 ≤ lollipopDist n n v (.inl a) ∧ lollipopDist n n v (.inl a) ≤ k
    let sR := Finset.univ.filter fun i : Fin n ↦
      1 ≤ lollipopDist n n v (.inr i) ∧ lollipopDist n n v (.inr i) ≤ k
    have hdisj : Disjoint (sL.image Sum.inl) (sR.image Sum.inr) := by
      rw [Finset.disjoint_left]
      intro x hxL hxR
      rcases Finset.mem_image.mp hxL with ⟨a, _, rfl⟩
      rcases Finset.mem_image.mp hxR with ⟨i, _, h⟩
      exact Sum.inl_ne_inr h.symm
    have hunion : (Finset.univ.filter fun u : Fin n ⊕ Fin n ↦
        1 ≤ lollipopDist n n v u ∧ lollipopDist n n v u ≤ k) =
        sL.image Sum.inl ∪ sR.image Sum.inr := by
      ext u
      rcases u with a | i <;> simp [sL, sR]
    rw [hunion, Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ Sum.inl_injective,
      Finset.card_image_of_injective _ Sum.inr_injective]
  refine hsub_le.trans ?_
  rw [hsplit]
  rcases v with a | i
  · have hL : (Finset.univ.filter fun b : Fin n ↦
        1 ≤ lollipopDist n n (.inl a) (.inl b) ∧ lollipopDist n n (.inl a) (.inl b) ≤ k).card ≤
        n - 1 := by
      have hsub : (Finset.univ.filter fun b : Fin n ↦
          1 ≤ lollipopDist n n (.inl a) (.inl b) ∧ lollipopDist n n (.inl a) (.inl b) ≤ k) ⊆
          Finset.univ.erase a := by
        intro b hb
        have h1 := (Finset.mem_filter.mp hb).2.1
        dsimp [lollipopDist] at h1
        refine Finset.mem_erase.mpr ⟨fun hba ↦ ?_, Finset.mem_univ b⟩
        subst hba; simp at h1
      calc _ ≤ (Finset.univ.erase a).card := Finset.card_le_card hsub
        _ = n - 1 := by rw [Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ,
            Fintype.card_fin]
    have hR : (Finset.univ.filter fun j : Fin n ↦
        1 ≤ lollipopDist n n (.inl a) (.inr j) ∧ lollipopDist n n (.inl a) (.inr j) ≤ k).card ≤
        k := by
      have hbij : (Finset.univ.filter fun j : Fin n ↦
          1 ≤ lollipopDist n n (.inl a) (.inr j) ∧ lollipopDist n n (.inl a) (.inr j) ≤ k).card ≤
          Fintype.card (Fin k) := by
        rw [← Fintype.card_coe]
        let g : {j : Fin n // j ∈ Finset.univ.filter fun j : Fin n ↦
            1 ≤ lollipopDist n n (.inl a) (.inr j) ∧ lollipopDist n n (.inl a) (.inr j) ≤ k} →
            Fin k := fun j ↦ ⟨j.1.val, by
          have h2 := (Finset.mem_filter.mp j.2).2.2
          dsimp [lollipopDist] at h2
          split_ifs at h2 <;> omega⟩
        refine Fintype.card_le_of_injective g fun j₁ j₂ heq ↦ ?_
        have hval : j₁.1.val = j₂.1.val := by simpa [g] using congrArg Fin.val heq
        exact Subtype.ext (Fin.ext hval)
      simpa [Fintype.card_fin] using hbij
    rcases eq_or_lt_of_le hk with rfl | hk2
    · omega
    · have h1 : n + k ≤ k * n + 1 := by nlinarith
      have h2 : k * n ≤ 2 * k * natCeilDiv n 2 := by nlinarith
      omega
  · let SR := Finset.univ.filter fun j : Fin n ↦
      1 ≤ lollipopDist n n (.inr i) (.inr j) ∧ lollipopDist n n (.inr i) (.inr j) ≤ k
    have hR : SR.card ≤ i.val + k := by
      have hbij : SR.card ≤ Fintype.card (Fin (i.val + k)) := by
        rw [← Fintype.card_coe]
        let g : {j : Fin n // j ∈ SR} → Fin (i.val + k) := fun j ↦
          have hj := (Finset.mem_filter.mp j.2).2
          have hne : j.1.val ≠ i.val := by
            dsimp [lollipopDist] at hj; rw [Nat.dist] at hj; omega
          if hlt : j.1.val < i.val then
            ⟨j.1.val, by omega⟩
          else
            ⟨j.1.val - 1, by dsimp [lollipopDist] at hj; rw [Nat.dist] at hj; omega⟩
        refine Fintype.card_le_of_injective g fun j₁ j₂ heq ↦ ?_
        have hj₁ := (Finset.mem_filter.mp j₁.2).2
        have hj₂ := (Finset.mem_filter.mp j₂.2).2
        have hne₁ : j₁.1.val ≠ i.val := by
          dsimp [lollipopDist] at hj₁; rw [Nat.dist] at hj₁; omega
        have hne₂ : j₂.1.val ≠ i.val := by
          dsimp [lollipopDist] at hj₂; rw [Nat.dist] at hj₂; omega
        have hval := congrArg Fin.val heq
        dsimp only [g] at hval
        split_ifs at hval with h₁ h₂ h₂ <;> dsimp only at hval
        · exact Subtype.ext (Fin.ext hval)
        · omega
        · omega
        · exact Subtype.ext (Fin.ext (by omega))
      simpa [Fintype.card_fin] using hbij
    have hR2 : SR.card ≤ 2 * k := by
      have hbij : SR.card ≤ Fintype.card (Fin k ⊕ Fin k) := by
        rw [← Fintype.card_coe]
        let g : {j : Fin n // j ∈ SR} → Fin k ⊕ Fin k := fun j ↦
          have hj := (Finset.mem_filter.mp j.2).2
          have hdist : Nat.dist i.val j.1.val ≤ k := hj.2
          have hne : j.1.val ≠ i.val := by
            dsimp [lollipopDist] at hj; rw [Nat.dist] at hj; omega
          if hlt : j.1.val < i.val then
            Sum.inl ⟨i.val - j.1.val - 1, by rw [Nat.dist] at hdist; omega⟩
          else
            Sum.inr ⟨j.1.val - i.val - 1, by rw [Nat.dist] at hdist; omega⟩
        refine Fintype.card_le_of_injective g fun j₁ j₂ heq ↦ ?_
        have hj₁ := (Finset.mem_filter.mp j₁.2).2
        have hj₂ := (Finset.mem_filter.mp j₂.2).2
        have hne₁ : j₁.1.val ≠ i.val := by
          dsimp [lollipopDist] at hj₁; rw [Nat.dist] at hj₁; omega
        have hne₂ : j₂.1.val ≠ i.val := by
          dsimp [lollipopDist] at hj₂; rw [Nat.dist] at hj₂; omega
        dsimp only [g] at heq
        split_ifs at heq with h₁ h₂ h₂
        · simp only [Sum.inl.injEq, Fin.ext_iff] at heq
          exact Subtype.ext (Fin.ext (by omega))
        · simp only [Sum.inr.injEq, Fin.ext_iff] at heq
          exact Subtype.ext (Fin.ext (by omega))
      have hkk : SR.card ≤ k + k := by simpa [Fintype.card_sum, Fintype.card_fin] using hbij
      omega
    change (Finset.univ.filter fun a : Fin n ↦
        1 ≤ lollipopDist n n (.inr i) (.inl a) ∧ lollipopDist n n (.inr i) (.inl a) ≤ k).card +
        SR.card ≤ 2 * k * natCeilDiv n 2
    by_cases hki : k ≤ i.val
    · have hL0 : (Finset.univ.filter fun a : Fin n ↦
          1 ≤ lollipopDist n n (.inr i) (.inl a) ∧ lollipopDist n n (.inr i) (.inl a) ≤ k).card =
          0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro a _ h
        dsimp [lollipopDist] at h
        split_ifs at h <;> omega
      rw [hL0, zero_add]
      have : 1 ≤ natCeilDiv n 2 := by omega
      nlinarith
    · by_cases hki1 : k = i.val + 1
      · have hL1 : (Finset.univ.filter fun a : Fin n ↦
            1 ≤ lollipopDist n n (.inr i) (.inl a) ∧ lollipopDist n n (.inr i) (.inl a) ≤ k).card ≤
            1 := by
          have hsub : (Finset.univ.filter fun a : Fin n ↦
              1 ≤ lollipopDist n n (.inr i) (.inl a) ∧
                lollipopDist n n (.inr i) (.inl a) ≤ k) ⊆ {⟨n - 1, by omega⟩} := by
            intro a ha
            have h2 := (Finset.mem_filter.mp ha).2.2
            dsimp [lollipopDist] at h2
            split_ifs at h2 with ht
            · exact Finset.mem_singleton.mpr (Fin.ext (by dsimp; omega))
            · omega
          exact (Finset.card_le_card hsub).trans (by simp)
        have : 1 ≤ natCeilDiv n 2 := by omega
        nlinarith
      · have hL : (Finset.univ.filter fun a : Fin n ↦
            1 ≤ lollipopDist n n (.inr i) (.inl a) ∧ lollipopDist n n (.inr i) (.inl a) ≤ k).card ≤
            n := by
          exact (Finset.card_filter_le _ _).trans (by simp)
        have hki2 : i.val + 2 ≤ k := by omega
        have h2k : n + (i.val + k) ≤ k * n := by nlinarith
        nlinarith

/-- **Proposition 3.4(iii) (`main.tex:351`)**: For `n ≥ 2` (and in particular `n ≥ 5`),
`α(L_{n,n}) = ⌈n / 2⌉`. -/
theorem alphaBound_lollipopGraph {n : ℕ} (hn : 2 ≤ n) :
    alphaBound (lollipopGraph n n) = natCeilDiv n 2 := by
  refine le_antisymm ?_ ?_
  · rw [alphaBound_le_iff]
    intro v
    rw [alphaVertex_le_iff]
    intro k hk1 _
    rw [natCeilDiv_le_iff (by omega : 0 < 2 * k)]
    exact card_kHopNeighborhood_lollipop_le hn v k hk1
  · let tip : Fin n := ⟨n - 1, by omega⟩
    have hecc : 1 ≤ eccentricity (lollipopGraph n n) (.inl tip) := by
      have h1 := dist_le_eccentricity (lollipopGraph n n) (.inl tip) (.inr ⟨0, by omega⟩)
      rw [dist_lollipopGraph (by omega) (by omega)] at h1
      dsimp [lollipopDist, tip] at h1
      have ht : n - 1 + 1 = n := by omega
      simp only [ht, ↓reduceIte] at h1
      omega
    have hle1 := le_alphaVertex_of_mem (G := lollipopGraph n n) (v := .inl tip) (k := 1) le_rfl hecc
    rw [card_kHopNeighborhood_lollipop_tip_one hn, mul_one] at hle1
    exact hle1.trans (alphaVertex_le_alphaBound (lollipopGraph n n) (.inl tip))

/-- **Proposition 3.4(iii) (`main.tex:351`)**: For `n ≥ 3` (and in particular `n ≥ 5`),
`γ(L_{n,n}) = 2`. -/
theorem gammaBound_lollipopGraph {n : ℕ} (hn : 3 ≤ n) :
    gammaBound (lollipopGraph n n) = 2 := by
  classical
  have : Nonempty (Fin n ⊕ Fin n) := ⟨Sum.inl ⟨0, by omega⟩⟩
  let tailEnd : Fin n := ⟨n - 1, by omega⟩
  have hdiam : ∀ v u : Fin n ⊕ Fin n, (lollipopGraph n n).dist v u ≤ n + 1 := by
    intro v u
    rw [dist_lollipopGraph (by omega) (by omega)]
    rcases v with a | i <;> rcases u with b | j <;> dsimp [lollipopDist]
    · split_ifs <;> omega
    · have := j.isLt; split_ifs <;> omega
    · have := i.isLt; split_ifs <;> omega
    · have := i.isLt; have := j.isLt; rw [Nat.dist]; omega
  refine le_antisymm ?_ ?_
  · refine (gammaBound_le_gammaVertex (lollipopGraph n n) (.inr tailEnd)).trans ?_
    rw [gammaVertex_le_iff]
    intro k hk1 _
    rw [natCeilDiv_le_iff (by omega : 0 < k)]
    rcases le_or_gt k n with hkn | hkn
    · have hcard : (kHopNeighborhood (lollipopGraph n n) (.inr tailEnd) k).card ≤ k := by
        have hbij : (kHopNeighborhood (lollipopGraph n n) (.inr tailEnd) k).card ≤
            Fintype.card (Fin k) := by
          rw [← Fintype.card_coe]
          refine Fintype.card_le_of_injective
            (fun u ↦
              have hu := mem_kHopNeighborhood_iff_dist.mp u.2
              have hd := hu.2
              ⟨(lollipopGraph n n).dist (.inr tailEnd) u.1 - 1, by omega⟩)
            (fun u₁ u₂ heq ↦ by
              have hval : (lollipopGraph n n).dist (.inr tailEnd) u₁.1 - 1 =
                  (lollipopGraph n n).dist (.inr tailEnd) u₂.1 - 1 := congrArg Fin.val heq
              have hu₁ := (mem_kHopNeighborhood_iff_dist.mp u₁.2).2
              have hu₂ := (mem_kHopNeighborhood_iff_dist.mp u₂.2).2
              have hdeq : (lollipopGraph n n).dist (.inr tailEnd) u₁.1 =
                  (lollipopGraph n n).dist (.inr tailEnd) u₂.1 := by omega
              simp only [dist_lollipopGraph (by omega : 1 ≤ n) (by omega : 1 ≤ n)] at hdeq hu₁ hu₂
              rcases u₁ with ⟨a₁ | i₁, _⟩ <;> rcases u₂ with ⟨a₂ | i₂, _⟩ <;>
                dsimp [lollipopDist, tailEnd] at hdeq hu₁ hu₂
              · split_ifs at hdeq hu₁ hu₂ with h₁ h₂ h₂
                · exact Subtype.ext (congrArg Sum.inl (Fin.ext (by omega)))
                · omega
                · omega
                · omega
              · split_ifs at hdeq hu₁ hu₂ with h₁ <;> simp only [Nat.dist] at hdeq hu₂ <;> omega
              · split_ifs at hdeq hu₁ hu₂ with h₂ <;> simp only [Nat.dist] at hdeq hu₁ <;> omega
              · simp only [Nat.dist] at hdeq hu₁ hu₂
                have := i₁.isLt; have := i₂.isLt
                exact Subtype.ext (congrArg Sum.inr (Fin.ext (by omega))))
        simpa [Fintype.card_fin] using hbij
      omega
    · have hcard : (kHopNeighborhood (lollipopGraph n n) (.inr tailEnd) k).card ≤ 2 * n := by
        exact (Finset.card_le_univ _).trans (by simp; omega)
      omega
  · rw [gammaBound_eq_inf']
    refine Finset.le_inf' _ _ fun v _ ↦ ?_
    have hecc_pos : 1 ≤ eccentricity (lollipopGraph n n) v := by
      rcases v with a | i
      · have h1 := dist_le_eccentricity (lollipopGraph n n) (.inl a) (.inr ⟨0, by omega⟩)
        rw [dist_lollipopGraph (by omega) (by omega)] at h1
        dsimp [lollipopDist] at h1
        split_ifs at h1 <;> omega
      · have h1 := dist_le_eccentricity (lollipopGraph n n) (.inr i) (.inl ⟨0, by omega⟩)
        rw [dist_lollipopGraph (by omega) (by omega)] at h1
        dsimp [lollipopDist] at h1
        split_ifs at h1 <;> omega
    have hecc_le : eccentricity (lollipopGraph n n) v ≤ n + 1 :=
      eccentricity_le_iff.mpr fun u ↦ hdiam v u
    set e := eccentricity (lollipopGraph n n) v
    have hle := le_gammaVertex_of_mem (G := lollipopGraph n n) (v := v) (k := e) hecc_pos le_rfl
    have hall : kHopNeighborhood (lollipopGraph n n) v e = Finset.univ.erase v := by
      ext u
      rw [mem_kHopNeighborhood, edist_lollipopGraph (by omega) (by omega), Finset.mem_erase]
      have h1 : (1 : ℕ∞) = ((1 : ℕ) : ℕ∞) := rfl
      rw [h1, Nat.cast_le, Nat.cast_le]
      have hdu : lollipopDist n n v u ≤ e := by
        rw [← dist_lollipopGraph (by omega) (by omega)]
        exact dist_le_eccentricity (lollipopGraph n n) v u
      constructor
      · rintro ⟨hpos, _⟩
        refine ⟨fun huv ↦ ?_, Finset.mem_univ u⟩
        subst huv
        rcases u with a | i <;> simp [lollipopDist] at hpos
      · rintro ⟨hne, _⟩
        refine ⟨?_, hdu⟩
        rcases v with a | i <;> rcases u with b | j <;> dsimp [lollipopDist]
        · have hab : a ≠ b := fun h ↦ hne (congrArg Sum.inl h.symm)
          simp [hab]
        · split_ifs <;> omega
        · split_ifs <;> omega
        · have hij : i ≠ j := fun h ↦ hne (congrArg Sum.inr h.symm)
          have hval : i.val ≠ j.val := fun h ↦ hij (Fin.ext h)
          rw [Nat.dist]; omega
    have hcard : (kHopNeighborhood (lollipopGraph n n) v e).card = 2 * n - 1 := by
      rw [hall, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_sum,
        Fintype.card_fin]
      omega
    have hgt1 : 1 < natCeilDiv (kHopNeighborhood (lollipopGraph n n) v e).card e := by
      rw [lt_natCeilDiv_iff (by omega : 0 < e), hcard]
      omega
    omega

/-- **Proposition 3.4(iii) (`main.tex:351`)**: For every `n ≥ 5`, `γ(L_{n,n}) < α(L_{n,n})`. -/
theorem gammaBound_lt_alphaBound_lollipopGraph {n : ℕ} (hn : 5 ≤ n) :
    gammaBound (lollipopGraph n n) < alphaBound (lollipopGraph n n) := by
  rw [gammaBound_lollipopGraph (by omega), alphaBound_lollipopGraph (by omega),
    lt_natCeilDiv_iff (by omega)]
  omega

/-- **Proposition 3.4(iii) (`proposition:3.4`, `main.tex:341`)**: Neither `α(G)` nor `γ(G)`
consistently dominates the other across finite graphs. -/
theorem proposition_3_4_non_dominance :
    (∃ (n : ℕ) (G : SimpleGraph (Fin n ⊕ Fin n)), alphaBound G < gammaBound G) ∧
    (∃ (n : ℕ) (G : SimpleGraph (Fin n ⊕ Fin n)), gammaBound G < alphaBound G) :=
  ⟨⟨2, completeBipartiteGraph (Fin 2) (Fin 2),
      alphaBound_lt_gammaBound_completeBipartiteGraph le_rfl⟩,
   ⟨5, lollipopGraph 5 5, gammaBound_lt_alphaBound_lollipopGraph le_rfl⟩⟩

end Papers.arxiv_2602_01755
