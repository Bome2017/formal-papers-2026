module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Zixiang Xu,
"A solution to a strengthened conjecture of Bukh, van Hintum and Keevash on additive bases",
arXiv:2605.10771 (v1), https://arxiv.org/abs/2605.10771. Original paper copyright (c) 2026
Zixiang Xu, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See Papers/arxiv_2605_10771/README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Diagonal Representation Forest and Quotient Coloring in $\mathbb{R}^n / 2\mathbb{Z}^n$

For finite subsets $A_0, B_0 \subseteq \mathbb{R}^n$ equipped with chosen diagonal representations
$a_{ii} + b_{ii} = 2 e_i$ ($1 \le i \le n$) and off-diagonal representations
$a_{ij} + b_{ij} = e_i + e_j$ ($1 \le i < j \le n$), this module constructs and analyzes the
bipartite potential $\varphi : A_0 \sqcup B_0 \to \mathbb{R}^n$, the diagonal subgraph on
$A_0 \sqcup B_0$, its acyclicity and connected-component count after contracting all $n$ diagonal
edges, and the well-defined coloring of contracted components in the quotient group
$\mathbb{R}^n / 2\mathbb{Z}^n$ together with the subgroup identification
$\mathbb{F}_2^n \simeq \mathbb{Z}^n / 2\mathbb{Z}^n$.

## Main declarations

- `AddSubgroup.twoIntLattice`, `AddSubgroup.intModTwoSubgroup`, `AddSubgroup.f2EquivIntModTwo`,
  `AddSubgroup.coe_f2EquivIntModTwo_single_add_single`: the lattice
  $2\mathbb{Z}^n \le \mathbb{R}^n$, the 2-torsion integer coset subgroup
  $\mathbb{Z}^n / 2\mathbb{Z}^n \le \mathbb{R}^n / 2\mathbb{Z}^n$, and the additive isomorphism
  $\mathbb{F}_2^n \simeq+ \mathbb{Z}^n / 2\mathbb{Z}^n$.
- `SimpleGraph.bipartitePotential`, `SimpleGraph.bipartitePotential_inl_sub_inr`: the vertex
  potential $\varphi : A_0 \sqcup B_0 \to \mathbb{R}^n$ sending left vertices $a \mapsto a$ and
  right vertices $b \mapsto -b$, satisfying $\varphi(a) - \varphi(b) = a + b$.
- `SimpleGraph.diagonalGraph`, `SimpleGraph.ncard_edgeSet_diagonalGraph`,
  `SimpleGraph.isAcyclic_diagonalGraph`: the graph on $A_0 \sqcup B_0$ formed by the $n$ diagonal
  edges $\{a_{ii}, b_{ii}\}$, its edge cardinality $n$, and proof that it is a forest.
- `SimpleGraph.card_connectedComponent_diagonalGraph_add`,
  `SimpleGraph.card_connectedComponent_diagonalGraph`: the contracted vertex count
  $|V(H)| = |A_0| + |B_0| - n$.
- `SimpleGraph.diagonalComponentColor`, `SimpleGraph.diagonalAllColors`,
  `SimpleGraph.diagonalLeftColors`, `SimpleGraph.encard_diagonalLeftColors_le`,
  `SimpleGraph.encard_diagonalAllColors_le`,
  `SimpleGraph.pairwiseSums_subset_diagonalLeftColors_sub_diagonalAllColors`: the induced coloring
  of connected components in $\mathbb{R}^n / 2\mathbb{Z}^n$, color-set cardinality bounds, and
  difference-set covering of $\{\pi(e_i + e_j) : 1 \le i < j \le n\}$ by
  $\mathcal{X} - \mathcal{C}$.

## Source correspondence

- `main.tex` (`arXiv:2605.10771v1`, Section 2):
  - Equation `\label{eq:fromPhiStrong}`: `SimpleGraph.bipartitePotential_inl_sub_inr`.
  - Claim `\label{claim:forest}`: `SimpleGraph.isAcyclic_diagonalGraph`.
  - Equation `\label{eq:fromForestStrong}`:
    `SimpleGraph.card_connectedComponent_diagonalGraph_add`,
    `SimpleGraph.card_connectedComponent_diagonalGraph`.
  - Equation `\label{eq:X-size}`: `SimpleGraph.encard_diagonalLeftColors_le`,
    `SimpleGraph.ncard_diagonalLeftColors_le`.
  - Equation `\label{eq:coverStrong}` and $\mathbb{Z}^n / 2\mathbb{Z}^n \cong \mathbb{F}_2^n$:
    `AddSubgroup.f2EquivIntModTwo`, `AddSubgroup.coe_f2EquivIntModTwo_single_add_single`,
    `SimpleGraph.quotientPairwiseSums_subset_diagonalLeftColors_sub_diagonalAllColors`,
    `SimpleGraph.pairwiseSums_subset_diagonalLeftColors_sub_diagonalAllColors`.
-/

@[expose] public section

open scoped Pointwise

namespace Papers.arxiv_2605_10771

namespace AddSubgroup

/-- The lattice $2\mathbb{Z}^n \le \mathbb{R}^n$ consisting of vectors every coordinate of which is
an even integer multiple of $1 \in \mathbb{R}$. -/
noncomputable def twoIntLattice (n : ℕ) : AddSubgroup (Fin n → ℝ) where
  carrier := {v | ∀ i, ∃ z : ℤ, v i = 2 * (z : ℝ)}
  zero_mem' _ := ⟨0, by simp⟩
  add_mem' {a b} ha hb i := by
    obtain ⟨za, hza⟩ := ha i
    obtain ⟨zb, hzb⟩ := hb i
    exact ⟨za + zb, by rw [Pi.add_apply, hza, hzb, Int.cast_add, mul_add]⟩
  neg_mem' {a} ha i := by
    obtain ⟨za, hza⟩ := ha i
    exact ⟨-za, by simp [hza]⟩

/-- Underlying carrier set of `AddSubgroup.twoIntLattice n`. -/
theorem twoIntLattice_def (n : ℕ) :
    (twoIntLattice n : Set (Fin n → ℝ)) = {v | ∀ i, ∃ z : ℤ, v i = 2 * (z : ℝ)} :=
  rfl

@[simp, grind =]
theorem mem_twoIntLattice {n : ℕ} {v : Fin n → ℝ} :
    v ∈ twoIntLattice n ↔ ∀ i, ∃ z : ℤ, v i = 2 * (z : ℝ) :=
  Iff.rfl

/-- The subgroup $\mathbb{Z}^n / 2\mathbb{Z}^n \le \mathbb{R}^n / 2\mathbb{Z}^n$ consisting of
cosets of integer coordinate vectors modulo $2\mathbb{Z}^n$. -/
noncomputable def intModTwoSubgroup (n : ℕ) :
    AddSubgroup ((Fin n → ℝ) ⧸ twoIntLattice n) where
  carrier := {γ | ∃ z : Fin n → ℤ, QuotientAddGroup.mk (fun i ↦ (z i : ℝ)) = γ}
  zero_mem' := ⟨0, by
    rw [← QuotientAddGroup.mk_zero]
    congr 1
    ext
    simp⟩
  add_mem' {x y} hx hy := by
    obtain ⟨zx, rfl⟩ := hx
    obtain ⟨zy, rfl⟩ := hy
    refine ⟨zx + zy, ?_⟩
    rw [← QuotientAddGroup.mk_add]
    congr 1
    ext i
    simp
  neg_mem' {x} hx := by
    obtain ⟨zx, rfl⟩ := hx
    refine ⟨-zx, ?_⟩
    rw [← QuotientAddGroup.mk_neg]
    congr 1
    ext i
    simp

/-- Underlying carrier set of `AddSubgroup.intModTwoSubgroup n`. -/
theorem intModTwoSubgroup_def (n : ℕ) :
    (intModTwoSubgroup n : Set ((Fin n → ℝ) ⧸ twoIntLattice n)) =
      {γ | ∃ z : Fin n → ℤ, QuotientAddGroup.mk (fun i ↦ (z i : ℝ)) = γ} :=
  rfl

@[simp, grind =]
theorem mem_intModTwoSubgroup {n : ℕ} {γ : (Fin n → ℝ) ⧸ twoIntLattice n} :
    γ ∈ intModTwoSubgroup n ↔
      ∃ z : Fin n → ℤ, QuotientAddGroup.mk (fun i ↦ (z i : ℝ)) = γ :=
  Iff.rfl

private lemma zmodTwo_val_add_sub (a b : ZMod 2) :
    ∃ z : ℤ, (((a + b).val : ℝ) - ((a.val : ℝ) + (b.val : ℝ))) = 2 * (z : ℝ) := by
  refine ⟨-(((a.val + b.val) / 2 : ℕ) : ℤ), ?_⟩
  have hab : (a + b).val = (a.val + b.val) % 2 := ZMod.val_add a b
  exact_mod_cast (by omega :
    ((a + b).val : ℤ) - ((a.val : ℤ) + (b.val : ℤ)) = 2 * -(((a.val + b.val) / 2 : ℕ) : ℤ))

private lemma mk_intCast_eq_mk_zmodVal (n : ℕ) (z : Fin n → ℤ) :
    (QuotientAddGroup.mk (fun i ↦ (z i : ℝ)) : (Fin n → ℝ) ⧸ twoIntLattice n) =
      QuotientAddGroup.mk (fun i ↦ (((z i : ZMod 2).val : ℝ))) := by
  rw [QuotientAddGroup.eq_iff_sub_mem, mem_twoIntLattice]
  intro i
  simp only [Pi.sub_apply]
  refine ⟨z i / 2, ?_⟩
  have hdiv : z i = 2 * (z i / 2) + z i % 2 := by omega
  rcases Int.emod_two_eq_zero_or_one (z i) with hm | hm
  · have hmZ : (z i : ZMod 2) = 0 := by
      conv_lhs => rw [hdiv, hm]
      push_cast
      change (0 : ZMod 2) * _ + 0 = 0
      simp
    rw [hmZ, ZMod.val_zero, Nat.cast_zero, sub_zero]
    exact_mod_cast (by omega : z i = 2 * (z i / 2))
  · have hmZ : (z i : ZMod 2) = 1 := by
      conv_lhs => rw [hdiv, hm]
      push_cast
      change (0 : ZMod 2) * _ + 1 = 1
      simp
    have hval : (1 : ZMod 2).val = 1 := ZMod.val_one 2
    rw [hmZ, hval, Nat.cast_one]
    exact_mod_cast (by omega : z i - 1 = 2 * (z i / 2))

/-- Canonical additive equivalence $\mathbb{F}_2^n \simeq+ \mathbb{Z}^n / 2\mathbb{Z}^n$ sending
$v \in (\mathbb{Z}/2\mathbb{Z})^n$ to the coset of $i \mapsto (v_i.\mathrm{val} : \mathbb{R})$ in
$\mathbb{R}^n / 2\mathbb{Z}^n$. -/
noncomputable def f2EquivIntModTwo (n : ℕ) :
    (Fin n → ZMod 2) ≃+ intModTwoSubgroup n :=
  AddEquiv.ofBijective
    ({ toFun := fun v ↦ ⟨QuotientAddGroup.mk (fun i ↦ ((v i).val : ℝ)),
        ⟨fun i ↦ ((v i).val : ℤ), by simp⟩⟩
       map_zero' := by
         ext1
         change (QuotientAddGroup.mk (fun i : Fin n ↦ (((0 : Fin n → ZMod 2) i).val : ℝ)) :
           (Fin n → ℝ) ⧸ twoIntLattice n) = 0
         rw [← QuotientAddGroup.mk_zero]
         congr 1
         ext
         simp
       map_add' := fun u v ↦ by
         ext1
         change QuotientAddGroup.mk (fun i ↦ (((u i + v i).val : ℝ))) =
           QuotientAddGroup.mk (fun i ↦ ((u i).val : ℝ)) +
             QuotientAddGroup.mk (fun i ↦ ((v i).val : ℝ))
         rw [← QuotientAddGroup.mk_add, QuotientAddGroup.eq_iff_sub_mem, mem_twoIntLattice]
         intro i
         exact zmodTwo_val_add_sub (u i) (v i) } :
      (Fin n → ZMod 2) →+ intModTwoSubgroup n)
    ⟨by
      intro u v huv
      have hq : (QuotientAddGroup.mk (fun i ↦ ((u i).val : ℝ)) :
          (Fin n → ℝ) ⧸ twoIntLattice n) =
          QuotientAddGroup.mk (fun i ↦ ((v i).val : ℝ)) := congrArg Subtype.val huv
      rw [QuotientAddGroup.eq_iff_sub_mem, mem_twoIntLattice] at hq
      ext i
      obtain ⟨z, hz⟩ := hq i
      simp only [Pi.sub_apply] at hz
      have hu : (u i).val < 2 := (u i).val_lt
      have hv' : (v i).val < 2 := (v i).val_lt
      have hz' : ((u i).val : ℤ) - ((v i).val : ℤ) = 2 * z := by exact_mod_cast hz
      exact ZMod.val_injective 2 (by omega),
    by
      rintro ⟨_, z, rfl⟩
      exact ⟨fun i ↦ (z i : ZMod 2), Subtype.ext (mk_intCast_eq_mk_zmodVal n z).symm⟩⟩

/-- Explicit subtype characterization of `AddSubgroup.f2EquivIntModTwo n`. -/
theorem f2EquivIntModTwo_def (n : ℕ) (v : Fin n → ZMod 2) :
    f2EquivIntModTwo n v =
      ⟨QuotientAddGroup.mk (fun i ↦ ((v i).val : ℝ)),
        ⟨fun i ↦ ((v i).val : ℤ), by simp⟩⟩ :=
  rfl

@[simp, grind =]
theorem coe_f2EquivIntModTwo_apply {n : ℕ} (v : Fin n → ZMod 2) :
    ((f2EquivIntModTwo n v : intModTwoSubgroup n) : (Fin n → ℝ) ⧸ twoIntLattice n) =
      QuotientAddGroup.mk (fun i ↦ ((v i).val : ℝ)) :=
  rfl

/-- Inverse evaluation of `AddSubgroup.f2EquivIntModTwo n` on an integer-vector coset reduces each
coordinate modulo $2$. -/
theorem f2EquivIntModTwo_symm_mk_intCast {n : ℕ} (z : Fin n → ℤ) :
    (f2EquivIntModTwo n).symm
      ⟨QuotientAddGroup.mk (fun i ↦ (z i : ℝ)), ⟨z, rfl⟩⟩ =
      fun i ↦ (z i : ZMod 2) := by
  rw [AddEquiv.symm_apply_eq]
  ext1
  exact mk_intCast_eq_mk_zmodVal n z

/-- Under `AddSubgroup.f2EquivIntModTwo n`, the $i$-th standard basis vector of $\mathbb{F}_2^n$
maps to the coset of the $i$-th standard basis vector of $\mathbb{R}^n$ modulo $2\mathbb{Z}^n$. -/
theorem coe_f2EquivIntModTwo_single {n : ℕ} (i : Fin n) :
    ((f2EquivIntModTwo n (Pi.single i 1) : intModTwoSubgroup n) :
      (Fin n → ℝ) ⧸ twoIntLattice n) =
      QuotientAddGroup.mk (Pi.single i (1 : ℝ)) := by
  rw [coe_f2EquivIntModTwo_apply]
  congr 1
  ext k
  by_cases hki : k = i
  · subst hki
    have h1 : (1 : ZMod 2).val = 1 := rfl
    simp [h1]
  · simp [Pi.single_eq_of_ne hki]

/-- Under `AddSubgroup.f2EquivIntModTwo n`, the sum $e_i + e_j$ in $\mathbb{F}_2^n$ maps to the
coset $\pi(e_i + e_j)$ in $\mathbb{R}^n / 2\mathbb{Z}^n$. -/
theorem coe_f2EquivIntModTwo_single_add_single {n : ℕ} (i j : Fin n) :
    ((f2EquivIntModTwo n (Pi.single i 1 + Pi.single j 1) : intModTwoSubgroup n) :
      (Fin n → ℝ) ⧸ twoIntLattice n) =
      QuotientAddGroup.mk (Pi.single i (1 : ℝ) + Pi.single j (1 : ℝ)) := by
  rw [map_add, AddSubgroup.coe_add, coe_f2EquivIntModTwo_single,
    coe_f2EquivIntModTwo_single, QuotientAddGroup.mk_add]

end AddSubgroup

namespace SimpleGraph

section BipartitePotential

/-- Vertex potential $\varphi : A_0 \sqcup B_0 \to \mathbb{R}^n$ on the disjoint union of finite
subsets $A_0, B_0 \subseteq \mathbb{R}^n$, defined by $\varphi(\mathrm{inl}\, a) = a$ and
$\varphi(\mathrm{inr}\, b) = -b$. -/
noncomputable def bipartitePotential {n : ℕ} (A₀ B₀ : Finset (Fin n → ℝ)) :
    A₀ ⊕ B₀ → Fin n → ℝ :=
  Sum.elim (fun a : A₀ ↦ (a : Fin n → ℝ)) (fun b : B₀ ↦ -(b : Fin n → ℝ))

/-- Unfolding identity for `SimpleGraph.bipartitePotential`. -/
theorem bipartitePotential_def {n : ℕ} (A₀ B₀ : Finset (Fin n → ℝ)) :
    bipartitePotential A₀ B₀ =
      Sum.elim (fun a : A₀ ↦ (a : Fin n → ℝ)) (fun b : B₀ ↦ -(b : Fin n → ℝ)) :=
  rfl

@[simp, grind =]
theorem bipartitePotential_inl {n : ℕ} (A₀ B₀ : Finset (Fin n → ℝ)) (a : A₀) :
    bipartitePotential A₀ B₀ (Sum.inl a) = (a : Fin n → ℝ) :=
  rfl

@[simp, grind =]
theorem bipartitePotential_inr {n : ℕ} (A₀ B₀ : Finset (Fin n → ℝ)) (b : B₀) :
    bipartitePotential A₀ B₀ (Sum.inr b) = -(b : Fin n → ℝ) :=
  rfl

/-- Potential difference identity $\varphi(\mathrm{inl}\, a) - \varphi(\mathrm{inr}\, b) = a + b$
between left and right vertices of $A_0 \sqcup B_0$. -/
theorem bipartitePotential_inl_sub_inr {n : ℕ} (A₀ B₀ : Finset (Fin n → ℝ))
    (a : A₀) (b : B₀) :
    bipartitePotential A₀ B₀ (Sum.inl a) - bipartitePotential A₀ B₀ (Sum.inr b) =
      (a : Fin n → ℝ) + (b : Fin n → ℝ) := by
  simp [sub_neg_eq_add]

end BipartitePotential

section DiagonalGraph

/-- The bipartite simple graph on $A_0 \sqcup B_0$ whose edges are the diagonal representation pairs
$\{\mathrm{inl}(a_i), \mathrm{inr}(b_i)\}$ for $i \in \mathrm{Fin}\, n$. -/
def diagonalGraph {n : ℕ} {A₀ B₀ : Finset (Fin n → ℝ)}
    (aDiag : Fin n → A₀) (bDiag : Fin n → B₀) : SimpleGraph (A₀ ⊕ B₀) :=
  SimpleGraph.fromEdgeSet (Set.range fun i : Fin n ↦ s(Sum.inl (aDiag i), Sum.inr (bDiag i)))

/-- Unfolding identity for `SimpleGraph.diagonalGraph`. -/
theorem diagonalGraph_def {n : ℕ} {A₀ B₀ : Finset (Fin n → ℝ)}
    (aDiag : Fin n → A₀) (bDiag : Fin n → B₀) :
    diagonalGraph aDiag bDiag =
      SimpleGraph.fromEdgeSet
        (Set.range fun i : Fin n ↦ s(Sum.inl (aDiag i), Sum.inr (bDiag i))) :=
  rfl

@[simp, grind =]
theorem diagonalGraph_adj {n : ℕ} {A₀ B₀ : Finset (Fin n → ℝ)}
    (aDiag : Fin n → A₀) (bDiag : Fin n → B₀) (u v : A₀ ⊕ B₀) :
    (diagonalGraph aDiag bDiag).Adj u v ↔
      ∃ i : Fin n,
        (u = Sum.inl (aDiag i) ∧ v = Sum.inr (bDiag i)) ∨
          (u = Sum.inr (bDiag i) ∧ v = Sum.inl (aDiag i)) := by
  rw [diagonalGraph_def, _root_.SimpleGraph.fromEdgeSet_adj, Set.mem_range]
  constructor
  · rintro ⟨⟨i, hi⟩, _⟩
    rw [Sym2.eq_iff] at hi
    rcases hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨i, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨i, Or.inr ⟨rfl, rfl⟩⟩
  · rintro ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact ⟨⟨i, rfl⟩, Sum.inl_ne_inr⟩
    · exact ⟨⟨i, Sym2.eq_swap⟩, Sum.inr_ne_inl⟩

/-- Edge set of `SimpleGraph.diagonalGraph` as the range of the diagonal edge map. -/
theorem edgeSet_diagonalGraph {n : ℕ} {A₀ B₀ : Finset (Fin n → ℝ)}
    (aDiag : Fin n → A₀) (bDiag : Fin n → B₀) :
    (diagonalGraph aDiag bDiag).edgeSet =
      Set.range fun i : Fin n ↦ s(Sum.inl (aDiag i), Sum.inr (bDiag i)) := by
  rw [diagonalGraph_def, _root_.SimpleGraph.edgeSet_fromEdgeSet, sdiff_eq_left, Set.disjoint_left]
  rintro _ ⟨i, rfl⟩
  simp

/-- When $a_i + b_i = 2 e_i$ for every $i \in \mathrm{Fin}\, n$, the $n$ diagonal edges
$s(\mathrm{inl}(a_i), \mathrm{inr}(b_i))$ are pairwise distinct. -/
theorem diagonalGraph_edge_injective {n : ℕ} {A₀ B₀ : Finset (Fin n → ℝ)}
    {aDiag : Fin n → A₀} {bDiag : Fin n → B₀}
    (hDiag : ∀ i : Fin n,
      (aDiag i : Fin n → ℝ) + (bDiag i : Fin n → ℝ) = Pi.single i 1 + Pi.single i 1) :
    Function.Injective
      (fun i : Fin n ↦ s(Sum.inl (aDiag i), (Sum.inr (bDiag i) : A₀ ⊕ B₀))) := by
  intro i k hik
  rw [Sym2.eq_iff] at hik
  rcases hik with ⟨ha, hb⟩ | ⟨ha, _⟩
  · injection ha with ha'
    injection hb with hb'
    have hsum : (aDiag i : Fin n → ℝ) + (bDiag i : Fin n → ℝ) =
        (aDiag k : Fin n → ℝ) + (bDiag k : Fin n → ℝ) := by rw [ha', hb']
    rw [hDiag i, hDiag k] at hsum
    by_contra hne
    have eval_i := congr_fun hsum i
    simp [Pi.single_eq_of_ne hne] at eval_i
  · exact absurd ha Sum.inl_ne_inr

/-- When $a_i + b_i = 2 e_i$ for every $i \in \mathrm{Fin}\, n$, `SimpleGraph.diagonalGraph` has
exactly $n$ edges. -/
theorem ncard_edgeSet_diagonalGraph {n : ℕ} {A₀ B₀ : Finset (Fin n → ℝ)}
    {aDiag : Fin n → A₀} {bDiag : Fin n → B₀}
    (hDiag : ∀ i : Fin n,
      (aDiag i : Fin n → ℝ) + (bDiag i : Fin n → ℝ) = Pi.single i 1 + Pi.single i 1) :
    (diagonalGraph aDiag bDiag).edgeSet.ncard = n := by
  rw [edgeSet_diagonalGraph, Set.ncard_range_of_injective (diagonalGraph_edge_injective hDiag),
    Nat.card_fin]

private lemma sum_map_darts_sub {V E : Type*} [AddCommGroup E] (G : SimpleGraph V) (φ : V → E)
    {u v : V} (w : G.Walk u v) :
    (w.darts.map fun d ↦ φ d.fst - φ d.snd).sum = φ u - φ v := by
  induction w with
  | nil => simp
  | @cons u u' v _ _ ih =>
    simp only [_root_.SimpleGraph.Walk.darts_cons, List.map_cons, List.sum_cons, ih]
    exact sub_add_sub_cancel (φ u) (φ u') (φ v)

private lemma dart_diagonalGraph_potential_sub {n : ℕ} {A₀ B₀ : Finset (Fin n → ℝ)}
    {aDiag : Fin n → A₀} {bDiag : Fin n → B₀}
    (hDiag : ∀ i : Fin n,
      (aDiag i : Fin n → ℝ) + (bDiag i : Fin n → ℝ) = Pi.single i 1 + Pi.single i 1)
    (d : (diagonalGraph aDiag bDiag).Dart) :
    ∃ i : Fin n,
      d.edge = s(Sum.inl (aDiag i), Sum.inr (bDiag i)) ∧
        (bipartitePotential A₀ B₀ d.fst - bipartitePotential A₀ B₀ d.snd =
            Pi.single i (1 : ℝ) + Pi.single i (1 : ℝ) ∨
          bipartitePotential A₀ B₀ d.fst - bipartitePotential A₀ B₀ d.snd =
            -(Pi.single i (1 : ℝ) + Pi.single i (1 : ℝ))) := by
  obtain ⟨i, ⟨hfst, hsnd⟩ | ⟨hfst, hsnd⟩⟩ :=
    (diagonalGraph_adj aDiag bDiag d.fst d.snd).mp d.adj
  · refine ⟨i, ?_, Or.inl ?_⟩
    · rw [_root_.SimpleGraph.Dart.edge, hfst, hsnd]
    · rw [hfst, hsnd, bipartitePotential_inl_sub_inr, hDiag i]
  · refine ⟨i, ?_, Or.inr ?_⟩
    · rw [_root_.SimpleGraph.Dart.edge, hfst, hsnd, Sym2.eq_swap]
    · rw [hfst, hsnd, ← neg_sub, bipartitePotential_inl_sub_inr, hDiag i]

/-- When $a_i + b_i = 2 e_i$ for every $i \in \mathrm{Fin}\, n$, the diagonal subgraph on
$A_0 \sqcup B_0$ with edges $\{a_i, b_i\}$ is acyclic (a forest). -/
theorem isAcyclic_diagonalGraph {n : ℕ} {A₀ B₀ : Finset (Fin n → ℝ)}
    {aDiag : Fin n → A₀} {bDiag : Fin n → B₀}
    (hDiag : ∀ i : Fin n,
      (aDiag i : Fin n → ℝ) + (bDiag i : Fin n → ℝ) = Pi.single i 1 + Pi.single i 1) :
    (diagonalGraph aDiag bDiag).IsAcyclic := by
  intro v c hc
  cases c with
  | nil => exact hc.ne_nil rfl
  | @cons _ w _ hadj c' =>
    let d₀ : (diagonalGraph aDiag bDiag).Dart := ⟨(v, w), hadj⟩
    obtain ⟨i₀, hd₀_edge, hd₀_diff⟩ := dart_diagonalGraph_potential_sub hDiag d₀
    have hnodup : (s(v, w) :: c'.darts.map _root_.SimpleGraph.Dart.edge).Nodup := by
      simpa [_root_.SimpleGraph.Walk.edges] using hc.edges_nodup
    have hne_edge : ∀ d ∈ c'.darts, d.edge ≠ d₀.edge := by
      intro d hd hEq
      have hEq' : d.edge = s(v, w) := hEq
      have hmem : s(v, w) ∈ c'.darts.map _root_.SimpleGraph.Dart.edge := by
        rw [← hEq']
        exact List.mem_map_of_mem hd
      exact (List.nodup_cons.mp hnodup).1 hmem
    have hzero_sum :
        ((_root_.SimpleGraph.Walk.cons hadj c').darts.map fun d ↦
          bipartitePotential A₀ B₀ d.fst i₀ - bipartitePotential A₀ B₀ d.snd i₀).sum = 0 := by
      have hsc := sum_map_darts_sub (diagonalGraph aDiag bDiag)
        (fun u ↦ bipartitePotential A₀ B₀ u i₀) (_root_.SimpleGraph.Walk.cons hadj c')
      simpa using hsc
    have htail_zero :
        (c'.darts.map fun d ↦
          bipartitePotential A₀ B₀ d.fst i₀ - bipartitePotential A₀ B₀ d.snd i₀).sum = 0 := by
      refine List.sum_eq_zero ?_
      rw [List.forall_mem_map]
      intro d hd
      obtain ⟨i, hd_edge, hd_diff⟩ := dart_diagonalGraph_potential_sub hDiag d
      have hii₀ : i ≠ i₀ := by
        rintro rfl
        exact hne_edge d hd (hd_edge.trans hd₀_edge.symm)
      have heval : (bipartitePotential A₀ B₀ d.fst - bipartitePotential A₀ B₀ d.snd) i₀ = 0 := by
        rcases hd_diff with hpos | hneg
        · rw [hpos]
          simp [Pi.single_eq_of_ne hii₀.symm]
        · rw [hneg]
          simp [Pi.single_eq_of_ne hii₀.symm]
      simpa using heval
    simp only [_root_.SimpleGraph.Walk.darts_cons, List.map_cons, List.sum_cons, htail_zero,
      add_zero] at hzero_sum
    have hd₀_zero :
        (bipartitePotential A₀ B₀ d₀.fst - bipartitePotential A₀ B₀ d₀.snd) i₀ = 0 := by
      simpa [d₀] using hzero_sum
    rcases hd₀_diff with hpos | hneg
    · rw [hpos] at hd₀_zero
      simp only [Pi.add_apply, Pi.single_eq_same, one_add_one_eq_two] at hd₀_zero
      exact two_ne_zero hd₀_zero
    · rw [hneg] at hd₀_zero
      simp only [Pi.neg_apply, Pi.add_apply, Pi.single_eq_same, one_add_one_eq_two,
        neg_eq_zero] at hd₀_zero
      exact two_ne_zero hd₀_zero

/-- Contracting the $n$ acyclic diagonal edges on $A_0 \sqcup B_0$ yields a component set satisfying
$|V(H)| + n = |A_0| + |B_0|$. -/
theorem card_connectedComponent_diagonalGraph_add {n : ℕ} {A₀ B₀ : Finset (Fin n → ℝ)}
    {aDiag : Fin n → A₀} {bDiag : Fin n → B₀}
    (hDiag : ∀ i : Fin n,
      (aDiag i : Fin n → ℝ) + (bDiag i : Fin n → ℝ) = Pi.single i 1 + Pi.single i 1) :
    Nat.card (diagonalGraph aDiag bDiag).ConnectedComponent + n = A₀.card + B₀.card := by
  have h := (isAcyclic_diagonalGraph hDiag).ncard_edgeSet_add_card_connectedComponent
  rw [ncard_edgeSet_diagonalGraph hDiag, Nat.card_sum] at h
  have hA : Nat.card ↥A₀ = A₀.card := by simp
  have hB : Nat.card ↥B₀ = B₀.card := by simp
  omega

/-- The existence of $n$ diagonal representations $a_i + b_i = 2 e_i$ forces
$n \le |A_0| + |B_0|$. -/
theorem le_card_add_card_of_diagonal {n : ℕ} {A₀ B₀ : Finset (Fin n → ℝ)}
    {aDiag : Fin n → A₀} {bDiag : Fin n → B₀}
    (hDiag : ∀ i : Fin n,
      (aDiag i : Fin n → ℝ) + (bDiag i : Fin n → ℝ) = Pi.single i 1 + Pi.single i 1) :
    n ≤ A₀.card + B₀.card := by
  have h := card_connectedComponent_diagonalGraph_add hDiag
  omega

/-- Contracting all $n$ diagonal edges of `SimpleGraph.diagonalGraph` leaves exactly
$|A_0| + |B_0| - n$ connected components. -/
theorem card_connectedComponent_diagonalGraph {n : ℕ} {A₀ B₀ : Finset (Fin n → ℝ)}
    {aDiag : Fin n → A₀} {bDiag : Fin n → B₀}
    (hDiag : ∀ i : Fin n,
      (aDiag i : Fin n → ℝ) + (bDiag i : Fin n → ℝ) = Pi.single i 1 + Pi.single i 1) :
    Nat.card (diagonalGraph aDiag bDiag).ConnectedComponent = A₀.card + B₀.card - n := by
  have h := card_connectedComponent_diagonalGraph_add hDiag
  omega

end DiagonalGraph

section QuotientColoring

/-- Two vertices in the same connected component of `SimpleGraph.diagonalGraph` have the same
potential coset modulo $2\mathbb{Z}^n$. -/
theorem quotient_bipartitePotential_eq_of_reachable_diagonalGraph
    {n : ℕ} {A₀ B₀ : Finset (Fin n → ℝ)}
    {aDiag : Fin n → A₀} {bDiag : Fin n → B₀}
    (hDiag : ∀ i : Fin n,
      (aDiag i : Fin n → ℝ) + (bDiag i : Fin n → ℝ) = Pi.single i 1 + Pi.single i 1)
    {u v : A₀ ⊕ B₀} (hreach : (diagonalGraph aDiag bDiag).Reachable u v) :
    (QuotientAddGroup.mk (bipartitePotential A₀ B₀ u) :
      (Fin n → ℝ) ⧸ AddSubgroup.twoIntLattice n) =
      QuotientAddGroup.mk (bipartitePotential A₀ B₀ v) := by
  obtain ⟨w⟩ := hreach
  induction w with
  | nil => rfl
  | @cons u u' v hadj _ ih =>
    refine Eq.trans ?_ ih
    rw [QuotientAddGroup.eq_iff_sub_mem, AddSubgroup.mem_twoIntLattice]
    obtain ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := (diagonalGraph_adj aDiag bDiag u u').mp hadj
    · rw [bipartitePotential_inl_sub_inr, hDiag i]
      intro k
      by_cases hki : k = i
      · subst hki
        exact ⟨1, by simp only [Pi.add_apply, Pi.single_eq_same, Int.cast_one, mul_one,
          one_add_one_eq_two]⟩
      · exact ⟨0, by simp [Pi.single_eq_of_ne hki]⟩
    · rw [← neg_sub, bipartitePotential_inl_sub_inr, hDiag i]
      intro k
      by_cases hki : k = i
      · subst hki
        exact ⟨-1, by simp only [Pi.neg_apply, Pi.add_apply, Pi.single_eq_same, Int.cast_neg,
          Int.cast_one, mul_neg, mul_one, one_add_one_eq_two]⟩
      · exact ⟨0, by simp [Pi.single_eq_of_ne hki]⟩

/-- Coloring of connected components of `SimpleGraph.diagonalGraph` by elements of
$\mathbb{R}^n / 2\mathbb{Z}^n$, induced by $\pi \circ \varphi$. -/
noncomputable def diagonalComponentColor {n : ℕ} {A₀ B₀ : Finset (Fin n → ℝ)}
    (aDiag : Fin n → A₀) (bDiag : Fin n → B₀)
    (hDiag : ∀ i : Fin n,
      (aDiag i : Fin n → ℝ) + (bDiag i : Fin n → ℝ) = Pi.single i 1 + Pi.single i 1) :
    (diagonalGraph aDiag bDiag).ConnectedComponent →
      (Fin n → ℝ) ⧸ AddSubgroup.twoIntLattice n :=
  _root_.SimpleGraph.ConnectedComponent.lift
    (fun u ↦ QuotientAddGroup.mk (bipartitePotential A₀ B₀ u))
    (fun _ _ p _ ↦
      quotient_bipartitePotential_eq_of_reachable_diagonalGraph hDiag p.reachable)

/-- Unfolding identity for `SimpleGraph.diagonalComponentColor`. -/
theorem diagonalComponentColor_def {n : ℕ} {A₀ B₀ : Finset (Fin n → ℝ)}
    (aDiag : Fin n → A₀) (bDiag : Fin n → B₀)
    (hDiag : ∀ i : Fin n,
      (aDiag i : Fin n → ℝ) + (bDiag i : Fin n → ℝ) = Pi.single i 1 + Pi.single i 1) :
    diagonalComponentColor aDiag bDiag hDiag =
      _root_.SimpleGraph.ConnectedComponent.lift
        (fun u ↦ QuotientAddGroup.mk (bipartitePotential A₀ B₀ u))
        (fun _ _ p _ ↦
          quotient_bipartitePotential_eq_of_reachable_diagonalGraph hDiag p.reachable) :=
  rfl

@[simp, grind =]
theorem diagonalComponentColor_mk {n : ℕ} {A₀ B₀ : Finset (Fin n → ℝ)}
    (aDiag : Fin n → A₀) (bDiag : Fin n → B₀)
    (hDiag : ∀ i : Fin n,
      (aDiag i : Fin n → ℝ) + (bDiag i : Fin n → ℝ) = Pi.single i 1 + Pi.single i 1)
    (u : A₀ ⊕ B₀) :
    diagonalComponentColor aDiag bDiag hDiag
        ((diagonalGraph aDiag bDiag).connectedComponentMk u) =
      QuotientAddGroup.mk (bipartitePotential A₀ B₀ u) :=
  rfl

/-- The set $\mathcal{C} \subseteq \mathbb{R}^n / 2\mathbb{Z}^n$ of all colors appearing on the
connected components of `SimpleGraph.diagonalGraph`. -/
noncomputable def diagonalAllColors {n : ℕ} {A₀ B₀ : Finset (Fin n → ℝ)}
    (aDiag : Fin n → A₀) (bDiag : Fin n → B₀)
    (hDiag : ∀ i : Fin n,
      (aDiag i : Fin n → ℝ) + (bDiag i : Fin n → ℝ) = Pi.single i 1 + Pi.single i 1) :
    Set ((Fin n → ℝ) ⧸ AddSubgroup.twoIntLattice n) :=
  Set.range (diagonalComponentColor aDiag bDiag hDiag)

/-- Unfolding identity for `SimpleGraph.diagonalAllColors`. -/
theorem diagonalAllColors_def {n : ℕ} {A₀ B₀ : Finset (Fin n → ℝ)}
    (aDiag : Fin n → A₀) (bDiag : Fin n → B₀)
    (hDiag : ∀ i : Fin n,
      (aDiag i : Fin n → ℝ) + (bDiag i : Fin n → ℝ) = Pi.single i 1 + Pi.single i 1) :
    diagonalAllColors aDiag bDiag hDiag =
      Set.range (diagonalComponentColor aDiag bDiag hDiag) :=
  rfl

@[simp, grind =]
theorem mem_diagonalAllColors {n : ℕ} {A₀ B₀ : Finset (Fin n → ℝ)}
    (aDiag : Fin n → A₀) (bDiag : Fin n → B₀)
    (hDiag : ∀ i : Fin n,
      (aDiag i : Fin n → ℝ) + (bDiag i : Fin n → ℝ) = Pi.single i 1 + Pi.single i 1)
    {γ : (Fin n → ℝ) ⧸ AddSubgroup.twoIntLattice n} :
    γ ∈ diagonalAllColors aDiag bDiag hDiag ↔
      ∃ c : (diagonalGraph aDiag bDiag).ConnectedComponent,
        diagonalComponentColor aDiag bDiag hDiag c = γ :=
  Iff.rfl

/-- The subset $\mathcal{X} \subseteq \mathcal{C}$ of colors of connected components of
`SimpleGraph.diagonalGraph` containing at least one left vertex from $A_0$. -/
noncomputable def diagonalLeftColors {n : ℕ} {A₀ B₀ : Finset (Fin n → ℝ)}
    (aDiag : Fin n → A₀) (bDiag : Fin n → B₀)
    (hDiag : ∀ i : Fin n,
      (aDiag i : Fin n → ℝ) + (bDiag i : Fin n → ℝ) = Pi.single i 1 + Pi.single i 1) :
    Set ((Fin n → ℝ) ⧸ AddSubgroup.twoIntLattice n) :=
  (fun a : A₀ ↦
    diagonalComponentColor aDiag bDiag hDiag
      ((diagonalGraph aDiag bDiag).connectedComponentMk (Sum.inl a))) '' Set.univ

/-- Unfolding identity for `SimpleGraph.diagonalLeftColors`. -/
theorem diagonalLeftColors_def {n : ℕ} {A₀ B₀ : Finset (Fin n → ℝ)}
    (aDiag : Fin n → A₀) (bDiag : Fin n → B₀)
    (hDiag : ∀ i : Fin n,
      (aDiag i : Fin n → ℝ) + (bDiag i : Fin n → ℝ) = Pi.single i 1 + Pi.single i 1) :
    diagonalLeftColors aDiag bDiag hDiag =
      (fun a : A₀ ↦
        diagonalComponentColor aDiag bDiag hDiag
          ((diagonalGraph aDiag bDiag).connectedComponentMk (Sum.inl a))) '' Set.univ :=
  rfl

@[simp, grind =]
theorem mem_diagonalLeftColors {n : ℕ} {A₀ B₀ : Finset (Fin n → ℝ)}
    (aDiag : Fin n → A₀) (bDiag : Fin n → B₀)
    (hDiag : ∀ i : Fin n,
      (aDiag i : Fin n → ℝ) + (bDiag i : Fin n → ℝ) = Pi.single i 1 + Pi.single i 1)
    {γ : (Fin n → ℝ) ⧸ AddSubgroup.twoIntLattice n} :
    γ ∈ diagonalLeftColors aDiag bDiag hDiag ↔
      ∃ a : A₀,
        (QuotientAddGroup.mk (a : Fin n → ℝ) :
          (Fin n → ℝ) ⧸ AddSubgroup.twoIntLattice n) = γ := by
  simp [diagonalLeftColors_def]

/-- Equivalence between `SimpleGraph.diagonalLeftColors` and the colors of connected components
containing at least one left vertex of $A_0 \sqcup B_0$. -/
theorem mem_diagonalLeftColors_iff_exists_connectedComponent
    {n : ℕ} {A₀ B₀ : Finset (Fin n → ℝ)}
    (aDiag : Fin n → A₀) (bDiag : Fin n → B₀)
    (hDiag : ∀ i : Fin n,
      (aDiag i : Fin n → ℝ) + (bDiag i : Fin n → ℝ) = Pi.single i 1 + Pi.single i 1)
    {γ : (Fin n → ℝ) ⧸ AddSubgroup.twoIntLattice n} :
    γ ∈ diagonalLeftColors aDiag bDiag hDiag ↔
      ∃ c : (diagonalGraph aDiag bDiag).ConnectedComponent,
        (∃ a : A₀, (diagonalGraph aDiag bDiag).connectedComponentMk (Sum.inl a) = c) ∧
          diagonalComponentColor aDiag bDiag hDiag c = γ := by
  rw [diagonalLeftColors_def]
  constructor
  · rintro ⟨a, -, rfl⟩
    exact ⟨(diagonalGraph aDiag bDiag).connectedComponentMk (Sum.inl a), ⟨a, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
    exact ⟨a, trivial, rfl⟩

/-- Every left-witnessed component color lies in the set of all component colors
($\mathcal{X} \subseteq \mathcal{C}$). -/
theorem diagonalLeftColors_subset_diagonalAllColors {n : ℕ} {A₀ B₀ : Finset (Fin n → ℝ)}
    {aDiag : Fin n → A₀} {bDiag : Fin n → B₀}
    (hDiag : ∀ i : Fin n,
      (aDiag i : Fin n → ℝ) + (bDiag i : Fin n → ℝ) = Pi.single i 1 + Pi.single i 1) :
    diagonalLeftColors aDiag bDiag hDiag ⊆ diagonalAllColors aDiag bDiag hDiag := by
  rintro _ ⟨a, -, rfl⟩
  exact ⟨(diagonalGraph aDiag bDiag).connectedComponentMk (Sum.inl a), rfl⟩

/-- The set $\mathcal{X}$ of left-witnessed component colors is finite. -/
theorem finite_diagonalLeftColors {n : ℕ} {A₀ B₀ : Finset (Fin n → ℝ)}
    {aDiag : Fin n → A₀} {bDiag : Fin n → B₀}
    (hDiag : ∀ i : Fin n,
      (aDiag i : Fin n → ℝ) + (bDiag i : Fin n → ℝ) = Pi.single i 1 + Pi.single i 1) :
    (diagonalLeftColors aDiag bDiag hDiag).Finite :=
  Set.finite_univ.image _

/-- The set $\mathcal{C}$ of all component colors is finite. -/
theorem finite_diagonalAllColors {n : ℕ} {A₀ B₀ : Finset (Fin n → ℝ)}
    {aDiag : Fin n → A₀} {bDiag : Fin n → B₀}
    (hDiag : ∀ i : Fin n,
      (aDiag i : Fin n → ℝ) + (bDiag i : Fin n → ℝ) = Pi.single i 1 + Pi.single i 1) :
    (diagonalAllColors aDiag bDiag hDiag).Finite :=
  Set.finite_range _

/-- Cardinality bound $|\mathcal{X}| \le |A_0|$ in `ℕ∞` for the left-witnessed component colors. -/
theorem encard_diagonalLeftColors_le {n : ℕ} {A₀ B₀ : Finset (Fin n → ℝ)}
    {aDiag : Fin n → A₀} {bDiag : Fin n → B₀}
    (hDiag : ∀ i : Fin n,
      (aDiag i : Fin n → ℝ) + (bDiag i : Fin n → ℝ) = Pi.single i 1 + Pi.single i 1) :
    (diagonalLeftColors aDiag bDiag hDiag).encard ≤ A₀.card := by
  calc
    (diagonalLeftColors aDiag bDiag hDiag).encard
      ≤ (Set.univ : Set A₀).encard := Set.encard_image_le _ _
    _ = ENat.card A₀ := Set.encard_univ _
    _ = A₀.card := by simp

/-- Cardinality bound $|\mathcal{X}| \le |A_0|$ in `ℕ` for the left-witnessed component colors. -/
theorem ncard_diagonalLeftColors_le {n : ℕ} {A₀ B₀ : Finset (Fin n → ℝ)}
    {aDiag : Fin n → A₀} {bDiag : Fin n → B₀}
    (hDiag : ∀ i : Fin n,
      (aDiag i : Fin n → ℝ) + (bDiag i : Fin n → ℝ) = Pi.single i 1 + Pi.single i 1) :
    (diagonalLeftColors aDiag bDiag hDiag).ncard ≤ A₀.card := by
  have h := encard_diagonalLeftColors_le hDiag
  rw [← (finite_diagonalLeftColors hDiag).cast_ncard_eq] at h
  exact_mod_cast h

/-- Cardinality bound $|\mathcal{C}| \le |V(H)|$ in `ℕ∞` for the set of all component colors. -/
theorem encard_diagonalAllColors_le {n : ℕ} {A₀ B₀ : Finset (Fin n → ℝ)}
    {aDiag : Fin n → A₀} {bDiag : Fin n → B₀}
    (hDiag : ∀ i : Fin n,
      (aDiag i : Fin n → ℝ) + (bDiag i : Fin n → ℝ) = Pi.single i 1 + Pi.single i 1) :
    (diagonalAllColors aDiag bDiag hDiag).encard ≤
      Nat.card (diagonalGraph aDiag bDiag).ConnectedComponent := by
  rw [diagonalAllColors_def, ← Set.image_univ]
  calc
    (diagonalComponentColor aDiag bDiag hDiag '' Set.univ).encard
      ≤ (Set.univ : Set (diagonalGraph aDiag bDiag).ConnectedComponent).encard :=
        Set.encard_image_le _ _
    _ = ENat.card (diagonalGraph aDiag bDiag).ConnectedComponent := Set.encard_univ _
    _ = Nat.card (diagonalGraph aDiag bDiag).ConnectedComponent := ENat.card_eq_coe_natCard _

/-- Cardinality bound $|\mathcal{C}| \le |V(H)|$ in `ℕ` for the set of all component colors. -/
theorem ncard_diagonalAllColors_le {n : ℕ} {A₀ B₀ : Finset (Fin n → ℝ)}
    {aDiag : Fin n → A₀} {bDiag : Fin n → B₀}
    (hDiag : ∀ i : Fin n,
      (aDiag i : Fin n → ℝ) + (bDiag i : Fin n → ℝ) = Pi.single i 1 + Pi.single i 1) :
    (diagonalAllColors aDiag bDiag hDiag).ncard ≤
      Nat.card (diagonalGraph aDiag bDiag).ConnectedComponent := by
  have h := encard_diagonalAllColors_le hDiag
  rw [← (finite_diagonalAllColors hDiag).cast_ncard_eq] at h
  exact_mod_cast h

/-- Off-diagonal representations $a_{ij} + b_{ij} = e_i + e_j$ ($i < j$) ensure that every quotient
coset $\pi(e_i + e_j)$ belongs to the difference set $\mathcal{X} - \mathcal{C}$. -/
theorem quotientPairwiseSums_subset_diagonalLeftColors_sub_diagonalAllColors
    {n : ℕ} {A₀ B₀ : Finset (Fin n → ℝ)}
    {aDiag : Fin n → A₀} {bDiag : Fin n → B₀}
    (hDiag : ∀ i : Fin n,
      (aDiag i : Fin n → ℝ) + (bDiag i : Fin n → ℝ) = Pi.single i 1 + Pi.single i 1)
    {aOff : Fin n → Fin n → A₀} {bOff : Fin n → Fin n → B₀}
    (hOff : ∀ i j : Fin n, i < j →
      (aOff i j : Fin n → ℝ) + (bOff i j : Fin n → ℝ) = Pi.single i 1 + Pi.single j 1) :
    {γ : (Fin n → ℝ) ⧸ AddSubgroup.twoIntLattice n | ∃ i j : Fin n, i < j ∧
      γ = QuotientAddGroup.mk (Pi.single i (1 : ℝ) + Pi.single j (1 : ℝ))} ⊆
      diagonalLeftColors aDiag bDiag hDiag - diagonalAllColors aDiag bDiag hDiag := by
  rintro _ ⟨i, j, hij, rfl⟩
  rw [Set.mem_sub]
  refine ⟨diagonalComponentColor aDiag bDiag hDiag
      ((diagonalGraph aDiag bDiag).connectedComponentMk (Sum.inl (aOff i j))),
    ⟨aOff i j, trivial, rfl⟩,
    diagonalComponentColor aDiag bDiag hDiag
      ((diagonalGraph aDiag bDiag).connectedComponentMk (Sum.inr (bOff i j))),
    ⟨(diagonalGraph aDiag bDiag).connectedComponentMk (Sum.inr (bOff i j)), rfl⟩, ?_⟩
  rw [diagonalComponentColor_mk, diagonalComponentColor_mk, ← QuotientAddGroup.mk_sub,
    bipartitePotential_inl_sub_inr, hOff i j hij]

/-- Off-diagonal representations $a_{ij} + b_{ij} = e_i + e_j$ ($i < j$) ensure that the image in
$\mathbb{R}^n / 2\mathbb{Z}^n$ of $\{e_i + e_j : i < j\} \subseteq \mathbb{F}_2^n$ under
`AddSubgroup.f2EquivIntModTwo` is contained in $\mathcal{X} - \mathcal{C}$. -/
theorem pairwiseSums_subset_diagonalLeftColors_sub_diagonalAllColors
    {n : ℕ} {A₀ B₀ : Finset (Fin n → ℝ)}
    {aDiag : Fin n → A₀} {bDiag : Fin n → B₀}
    (hDiag : ∀ i : Fin n,
      (aDiag i : Fin n → ℝ) + (bDiag i : Fin n → ℝ) = Pi.single i 1 + Pi.single i 1)
    {aOff : Fin n → Fin n → A₀} {bOff : Fin n → Fin n → B₀}
    (hOff : ∀ i j : Fin n, i < j →
      (aOff i j : Fin n → ℝ) + (bOff i j : Fin n → ℝ) = Pi.single i 1 + Pi.single j 1) :
    {γ : (Fin n → ℝ) ⧸ AddSubgroup.twoIntLattice n | ∃ i j : Fin n, i < j ∧
      γ = (AddSubgroup.f2EquivIntModTwo n (Pi.single i 1 + Pi.single j 1) :
        (Fin n → ℝ) ⧸ AddSubgroup.twoIntLattice n)} ⊆
      diagonalLeftColors aDiag bDiag hDiag - diagonalAllColors aDiag bDiag hDiag := by
  rintro _ ⟨i, j, hij, rfl⟩
  rw [AddSubgroup.coe_f2EquivIntModTwo_single_add_single]
  exact quotientPairwiseSums_subset_diagonalLeftColors_sub_diagonalAllColors hDiag hOff
    ⟨i, j, hij, rfl⟩

end QuotientColoring

end SimpleGraph

end Papers.arxiv_2605_10771
