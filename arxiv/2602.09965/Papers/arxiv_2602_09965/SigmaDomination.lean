module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Italo J. Dejter, "List and total colorings
   of multiset permutation graphs", arXiv:2602.09965, https://arxiv.org/abs/2602.09965. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.HammingGraph
public import Papers.arxiv_2602_09965.EfficientDecomp
public import Papers.arxiv_2602_09965.TotalColoring

/-!
# $\Sigma E$-Sets and Transversal Supergraphs of $ST_k^2$

Formalizes the first half of Section 7 (`\label{s3}`, lines 328–370) of Italo J. Dejter,
*"List and total colorings of multiset permutation graphs"* (`arXiv:2602.09965`, `te021026.tex`)
under standard Lean axioms:

- Edge color classes `sigmaEdgeColorClass` ($E_i^k$), disjointness from $\Sigma_i^k$ (Theorem 19
  `\label{t2}`), and explicit $ST_2^2$ classes (Example 20 `\label{abrazo}`).
- Transversal supergraphs `sigmaSupergraph`, $1$-perfect code partitions, fixed-extension
  impossibility (Theorem 21 `\label{illus}`), and $Q_3$ isomorphism and efficient `4`-total
  coloring refutation (Example 22 `\label{sigue}`).

## Formalization notes

- Lines 331, 341, 343, 354 of `te021026.tex` contain minor typos ($ST_\ell^2$, $v_{2kl-1}$,
  $V_k^\ell$, $v_{kl-1}$, $\Sigma_3^3$ for $ST_k^2$, $v_{2k-1}$, $V_k^2$, $\Sigma_3^2$).
- Theorem 21 (`\label{illus}`) and Example 22 (`\label{sigue}`) hold only when
  `starTotalColoringTwo` on $ST_k^2$ is kept fixed
  (`not_exists_totalColoring_extend_sigmaSupergraph`); recoloring $ST_2^2$ edges yields an
  efficient `4`-total coloring `qThreeEfficientColoring` of $Q_3$ with identical vertex classes
  (`exists_efficientTotalColoring_qThreeSupergraph`), and line 368 prints duplicate entries in
  $W_1, W_2$ instead of `{0011, 0101, 0110}` and `{1100, 1010, 1001}`.
-/

public section

namespace Papers.arxiv_2602_09965

open SimpleGraph

private lemma fin_succ_ne_zero {n : ℕ} (a : ℕ) (ha : a + 1 < n) (hn : 0 < n) :
    (⟨a + 1, ha⟩ : Fin n) ≠ ⟨0, hn⟩ := fun h ↦ by simp [Fin.ext_iff] at h

/-! ### 1. Edge Color Classes $E_i^k$, Disjointness from $\Sigma_i^k$, and `ST_2^2` -/

section SigmaEdgeColorClass

/-- For `0 < k`, `starTranspositionGraph k 2` is regular of degree `2 * k - 2`. -/
theorem isRegularOfDegree_starTranspositionTwo {k : ℕ} (hk : 0 < k) :
    (starTranspositionGraph k 2).IsRegularOfDegree (2 * k - 2) := by
  simpa [show (k - 1) * 2 = 2 * k - 2 by omega] using
    isRegularOfDegree_starTranspositionGraph hk two_pos

/-- Computable decidability of membership in `MultisetPerm.sigmaSet`. -/
instance instDecidableMemSigmaSet (k : ℕ) (hk : 0 < k) (i : Fin (2 * k)) :
    DecidablePred (· ∈ MultisetPerm.sigmaSet k hk i) := fun v ↦
  decidable_of_iff (v ⟨0, Nat.mul_pos hk two_pos⟩ = v (i.cast (Nat.mul_comm 2 k)))
    (MultisetPerm.mem_sigmaSet_iff k hk i v).symm

/-- Edge color class $E_i^k$ of `starTranspositionGraph k 2` at transposition index `i`. -/
def sigmaEdgeColorClass (k : ℕ) (hk : 0 < k) (i : Fin (2 * k)) :
    Set (Sym2 (MultisetPerm k 2)) :=
  {e : Sym2 (MultisetPerm k 2) | ∃ he : e ∈ (starTranspositionGraph k 2).edgeSet,
    starEdgePos hk two_pos ⟨e, he⟩ = i.cast (Nat.mul_comm 2 k)}

/-- Definitional unfolding of `sigmaEdgeColorClass`. -/
theorem sigmaEdgeColorClass_def (k : ℕ) (hk : 0 < k) (i : Fin (2 * k)) :
    sigmaEdgeColorClass k hk i =
      {e : Sym2 (MultisetPerm k 2) | ∃ he : e ∈ (starTranspositionGraph k 2).edgeSet,
        starEdgePos hk two_pos ⟨e, he⟩ = i.cast (Nat.mul_comm 2 k)} := by rfl

@[simp, grind =] theorem mem_sigmaEdgeColorClass_iff {k : ℕ} {hk : 0 < k} {i : Fin (2 * k)}
    {e : Sym2 (MultisetPerm k 2)} :
    e ∈ sigmaEdgeColorClass k hk i ↔
      ∃ he : e ∈ (starTranspositionGraph k 2).edgeSet,
        starEdgePos hk two_pos ⟨e, he⟩ = i.cast (Nat.mul_comm 2 k) := by rfl

/-- Computable decidability of membership in `sigmaEdgeColorClass`. -/
instance instDecidableMemSigmaEdgeColorClass (k : ℕ) (hk : 0 < k) (i : Fin (2 * k)) :
    DecidablePred (· ∈ sigmaEdgeColorClass k hk i) := fun e ↦
  if he : e ∈ (starTranspositionGraph k 2).edgeSet then
    decidable_of_iff (starEdgePos hk two_pos ⟨e, he⟩ = i.cast (Nat.mul_comm 2 k))
      ⟨fun h ↦ mem_sigmaEdgeColorClass_iff.mpr ⟨he, h⟩,
        fun h ↦ (mem_sigmaEdgeColorClass_iff.mp h).2⟩
  else isFalse fun h ↦ he (mem_sigmaEdgeColorClass_iff.mp h).1

/-- Edge color class `a` of `starTotalColoringTwo hk` equals `sigmaEdgeColorClass k hk (a+1)`. -/
theorem edgeColorClass_starTotalColoringTwo_eq {k : ℕ} (hk : 0 < k) (a : Fin (2 * k - 1)) :
    edgeColorClass (starTranspositionGraph k 2) (starTotalColoringTwo hk) a =
      sigmaEdgeColorClass k hk ⟨a.val + 1, by omega⟩ := by
  ext e; simp only [edgeColorClass_def, Set.mem_ofPred_eq, mem_sigmaEdgeColorClass_iff]
  refine exists_congr fun he ↦ ?_
  have hne0 : (starEdgePos hk two_pos ⟨e, he⟩).val ≠ 0 :=
    fun h ↦ starEdgePos_ne_zeroFin hk two_pos ⟨e, he⟩ (Fin.ext h)
  simp only [Fin.ext_iff, starTotalColoringTwo_inr_val, Fin.val_cast]; omega

/-- Vertex color class `a` of `starTotalColoringTwo hk` equals `MultisetPerm.sigmaSet`. -/
theorem colorClass_starTotalColoringTwo_eq {k : ℕ} (hk : 0 < k) (a : Fin (2 * k - 1)) :
    colorClass (starTranspositionGraph k 2) (starTotalColoringTwo hk) a =
      MultisetPerm.sigmaSet k hk ⟨a.val + 1, by omega⟩ := by
  rw [colorClass_def]; exact colorClass_starTotalColoringTwo_eq_sigmaSet hk a

/-- No edge of `sigmaEdgeColorClass k hk i` is incident to any vertex of `sigmaSet k hk i`. -/
theorem disjoint_sigmaEdgeColorClass_sigmaSet {k : ℕ} (hk : 0 < k) {i : Fin (2 * k)}
    {e : Sym2 (MultisetPerm k 2)} {v : MultisetPerm k 2}
    (he : e ∈ sigmaEdgeColorClass k hk i) (hv : v ∈ MultisetPerm.sigmaSet k hk i) :
    v ∉ e := fun hv_mem ↦ by
  obtain ⟨hedge, hpos⟩ := mem_sigmaEdgeColorClass_iff.mp he
  exact (hpos ▸ mem_starEdgePos_ne hk two_pos (e := ⟨e, hedge⟩) hv_mem) hv

/-- Characterization of `s(u, v) ∈ sigmaEdgeColorClass k hk i` via `swapZero`. -/
theorem mk'_mem_sigmaEdgeColorClass_iff {k : ℕ} (hk : 0 < k) {i : Fin (2 * k)}
    {u v : MultisetPerm k 2} :
    s(u, v) ∈ sigmaEdgeColorClass k hk i ↔
      u (MultisetPerm.zeroFin hk two_pos) ≠ u (i.cast (Nat.mul_comm 2 k)) ∧
        v = u.swapZero hk two_pos (i.cast (Nat.mul_comm 2 k)) := by
  let i' : Fin (k * 2) := i.cast (Nat.mul_comm 2 k)
  rw [mem_sigmaEdgeColorClass_iff]; refine ⟨fun ⟨he, hpos⟩ ↦ ?_, fun ⟨hne, h⟩ ↦ ?_⟩
  · have hs := swapZero_starEdgePos hk two_pos (he : (starTranspositionGraph k 2).Adj u v)
    have hn := mem_starEdgePos_ne hk two_pos (e := ⟨s(u, v), he⟩) (Sym2.mem_mk_left u v)
    rw [hpos] at hs hn; exact ⟨hn, hs.symm⟩
  · subst h; have ha := starTranspositionGraph_adj_swapZero hk two_pos u hne (i := i')
    exact ⟨ha, starEdgePos_mk_swapZero hk two_pos u i' ha⟩

/-- Explicit $\Sigma_1^2, \Sigma_2^2, \Sigma_3^2$ and $E_1^2, E_2^2, E_3^2$ on $ST_2^2$. -/
theorem example19_sigma_and_edges_two_two :
    let f := cycleSixToMultisetTwoTwo
    MultisetPerm.sigmaSet 2 (by decide) ⟨1, by decide⟩ = {f 0, f 3} ∧
    sigmaEdgeColorClass 2 (by decide) ⟨1, by decide⟩ = {s(f 2, f 1), s(f 4, f 5)} ∧
    MultisetPerm.sigmaSet 2 (by decide) ⟨2, by decide⟩ = {f 2, f 5} ∧
    sigmaEdgeColorClass 2 (by decide) ⟨2, by decide⟩ = {s(f 4, f 3), s(f 0, f 1)} ∧
    MultisetPerm.sigmaSet 2 (by decide) ⟨3, by decide⟩ = {f 4, f 1} ∧
    sigmaEdgeColorClass 2 (by decide) ⟨3, by decide⟩ = {s(f 0, f 5), s(f 2, f 3)} := by
  dsimp only
  have hinj : Function.Injective cycleSixToMultisetTwoTwo :=
    starTranspositionTwoTwoEquivCycleSix.injective
  have hsurj : Function.Surjective cycleSixToMultisetTwoTwo :=
    starTranspositionTwoTwoEquivCycleSix.surjective
  have hvert : ∀ (idx : Fin 4) (a b : Fin 6),
      (∀ x : Fin 6, (cycleSixToMultisetTwoTwo x ⟨0, by decide⟩ =
        cycleSixToMultisetTwoTwo x (idx.cast (Nat.mul_comm 2 2))) ↔ (x = a ∨ x = b)) →
      MultisetPerm.sigmaSet 2 (by decide) idx =
        {cycleSixToMultisetTwoTwo a, cycleSixToMultisetTwoTwo b} := fun idx a b hiff ↦ by
    ext v; obtain ⟨x, rfl⟩ := hsurj v
    simpa [MultisetPerm.mem_sigmaSet_iff, hinj.eq_iff] using hiff x
  have hedge : ∀ (idx : Fin 4) (a₁ b₁ a₂ b₂ : Fin 6),
      (∀ x y : Fin 6, (cycleSixToMultisetTwoTwo x (MultisetPerm.zeroFin (by decide) two_pos) ≠
          cycleSixToMultisetTwoTwo x (idx.cast (Nat.mul_comm 2 2)) ∧
        cycleSixToMultisetTwoTwo y = (cycleSixToMultisetTwoTwo x).swapZero (by decide) two_pos
          (idx.cast (Nat.mul_comm 2 2))) ↔
        ((x = a₁ ∧ y = b₁ ∨ x = b₁ ∧ y = a₁) ∨ (x = a₂ ∧ y = b₂ ∨ x = b₂ ∧ y = a₂))) →
      sigmaEdgeColorClass 2 (by decide) idx =
        {s(cycleSixToMultisetTwoTwo a₁, cycleSixToMultisetTwoTwo b₁),
         s(cycleSixToMultisetTwoTwo a₂, cycleSixToMultisetTwoTwo b₂)} :=
    fun idx a₁ b₁ a₂ b₂ hiff ↦ by
    ext e; induction e using Sym2.ind with | _ u v =>
    obtain ⟨x, rfl⟩ := hsurj u; obtain ⟨y, rfl⟩ := hsurj v
    simpa [mk'_mem_sigmaEdgeColorClass_iff (k := 2) (by decide), Sym2.eq_iff,
      hinj.eq_iff] using hiff x y
  exact ⟨hvert ⟨1, by decide⟩ 0 3 (by decide), hedge ⟨1, by decide⟩ 2 1 4 5 (by decide),
    hvert ⟨2, by decide⟩ 2 5 (by decide), hedge ⟨2, by decide⟩ 4 3 0 1 (by decide),
    hvert ⟨3, by decide⟩ 4 1 (by decide), hedge ⟨3, by decide⟩ 0 5 2 3 (by decide)⟩

end SigmaEdgeColorClass

/-! ### 2. Transversal Supergraphs and the $Q_3$ Coloring Refutation -/

section TransversalSupergraph

/-- Canonical embedding `G.totalGraph ↪g H.totalGraph` induced by `f : G ↪g H`. -/
def totalGraphEmb {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ↪g H) : G.totalGraph ↪g H.totalGraph where
  toFun | Sum.inl v => Sum.inl (f v) | Sum.inr e => Sum.inr (f.mapEdgeSet e)
  inj'
    | Sum.inl _, Sum.inl _, h => congrArg Sum.inl (f.injective (Sum.inl.inj h))
    | Sum.inr _, Sum.inr _, h => congrArg Sum.inr (f.mapEdgeSet.injective (Sum.inr.inj h))
    | Sum.inl _, Sum.inr _, h | Sum.inr _, Sum.inl _, h => by cases h
  map_rel_iff' := by
    have hmem : ∀ (v : V) (e : G.edgeSet), f v ∈ (e.1.map f : Sym2 W) ↔ v ∈ e.1 := fun v e ↦
      ⟨fun h ↦ by obtain ⟨u, hu, heq⟩ := Sym2.mem_map.mp h; exact f.injective heq ▸ hu,
       fun h ↦ Sym2.mem_map.mpr ⟨v, h, rfl⟩⟩
    rintro (v₁ | e₁) (v₂ | e₂)
    · exact f.map_rel_iff
    · change H.totalGraph.Adj (Sum.inl (f v₁)) (Sum.inr (f.mapEdgeSet e₂)) ↔ v₁ ∈ e₂.1
      rw [totalGraph_adj_inl_inr]; exact hmem v₁ e₂
    · change H.totalGraph.Adj (Sum.inr (f.mapEdgeSet e₁)) (Sum.inl (f v₂)) ↔ v₂ ∈ e₁.1
      rw [totalGraph_adj_inr_inl]; exact hmem v₂ e₁
    · simp only [totalGraph_adj_inr_inr, ne_eq]
      refine and_congr f.mapEdgeSet.injective.ne_iff ?_
      change (∃ w : W, w ∈ (e₁.1.map f : Sym2 W) ∧ w ∈ (e₂.1.map f : Sym2 W)) ↔
        (∃ v : V, v ∈ e₁.1 ∧ v ∈ e₂.1)
      simp only [Sym2.mem_map]; refine ⟨?_, fun ⟨v, h₁, h₂⟩ ↦ ⟨f v, ⟨v, h₁, rfl⟩, ⟨v, h₂, rfl⟩⟩⟩
      rintro ⟨_, ⟨u₁, h₁, rfl⟩, ⟨u₂, h₂, heq⟩⟩; exact ⟨u₁, h₁, f.injective heq ▸ h₂⟩

@[simp, grind =] theorem totalGraphEmb_inl {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ↪g H) (v : V) : totalGraphEmb f (Sum.inl v) = Sum.inl (f v) := by rfl

@[simp, grind =] theorem totalGraphEmb_inr {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ↪g H) (e : G.edgeSet) :
    totalGraphEmb f (Sum.inr e) = Sum.inr (f.mapEdgeSet e) := by rfl

/-- Transversal supergraph extending `starTranspositionGraph k 2` by `t` vertices (`Fin t`),
where `r : Fin t` is adjacent to `{(b a r).1 | a : Fin (2 * k - 1)}`. -/
def sigmaSupergraph (k : ℕ) (hk : 0 < k) {t : ℕ}
    (b : ∀ a : Fin (2 * k - 1), Fin t ≃ MultisetPerm.sigmaSet k hk ⟨a.val + 1, by omega⟩) :
    SimpleGraph (MultisetPerm k 2 ⊕ Fin t) where
  Adj
    | Sum.inl u, Sum.inl v => (starTranspositionGraph k 2).Adj u v
    | Sum.inl u, Sum.inr r | Sum.inr r, Sum.inl u => ∃ a : Fin (2 * k - 1), (b a r).1 = u
    | Sum.inr _, Sum.inr _ => False
  symm := ⟨by rintro (u | r₁) (v | r₂) h <;> [exact h.symm; exact h; exact h; exact h]⟩
  loopless := ⟨by rintro (u | r) h; exacts [(starTranspositionGraph k 2).loopless.irrefl u h, h]⟩

/-- Definitional characterization of adjacency in `sigmaSupergraph`. -/
theorem sigmaSupergraph_def (k : ℕ) (hk : 0 < k) {t : ℕ}
    (b : ∀ a : Fin (2 * k - 1), Fin t ≃ MultisetPerm.sigmaSet k hk ⟨a.val + 1, by omega⟩)
    (x y : MultisetPerm k 2 ⊕ Fin t) :
    (sigmaSupergraph k hk b).Adj x y ↔
      match x, y with
      | Sum.inl u, Sum.inl v => (starTranspositionGraph k 2).Adj u v
      | Sum.inl u, Sum.inr r | Sum.inr r, Sum.inl u => ∃ a : Fin (2 * k - 1), (b a r).1 = u
      | Sum.inr _, Sum.inr _ => False := by
  rcases x with u | r₁ <;> rcases y with v | r₂ <;> rfl

@[simp, grind =] theorem sigmaSupergraph_adj_inl_inl (k : ℕ) (hk : 0 < k) {t : ℕ}
    (b : ∀ a : Fin (2 * k - 1), Fin t ≃ MultisetPerm.sigmaSet k hk ⟨a.val + 1, by omega⟩)
    (u v : MultisetPerm k 2) : (sigmaSupergraph k hk b).Adj (Sum.inl u) (Sum.inl v) ↔
      (starTranspositionGraph k 2).Adj u v := by rfl

@[simp, grind =] theorem sigmaSupergraph_adj_inl_inr (k : ℕ) (hk : 0 < k) {t : ℕ}
    (b : ∀ a : Fin (2 * k - 1), Fin t ≃ MultisetPerm.sigmaSet k hk ⟨a.val + 1, by omega⟩)
    (u : MultisetPerm k 2) (r : Fin t) : (sigmaSupergraph k hk b).Adj (Sum.inl u) (Sum.inr r) ↔
      ∃ a : Fin (2 * k - 1), (b a r).1 = u := by rfl

@[simp, grind =] theorem sigmaSupergraph_adj_inr_inl (k : ℕ) (hk : 0 < k) {t : ℕ}
    (b : ∀ a : Fin (2 * k - 1), Fin t ≃ MultisetPerm.sigmaSet k hk ⟨a.val + 1, by omega⟩)
    (r : Fin t) (u : MultisetPerm k 2) : (sigmaSupergraph k hk b).Adj (Sum.inr r) (Sum.inl u) ↔
      ∃ a : Fin (2 * k - 1), (b a r).1 = u := by rfl

@[simp, grind =] theorem sigmaSupergraph_adj_inr_inr (k : ℕ) (hk : 0 < k) {t : ℕ}
    (b : ∀ a : Fin (2 * k - 1), Fin t ≃ MultisetPerm.sigmaSet k hk ⟨a.val + 1, by omega⟩)
    (r₁ r₂ : Fin t) : (sigmaSupergraph k hk b).Adj (Sum.inr r₁) (Sum.inr r₂) ↔ False := by rfl

/-- Computable decidability of adjacency in `sigmaSupergraph`. -/
instance instDecidableRelSigmaSupergraphAdj (k : ℕ) (hk : 0 < k) {t : ℕ}
    (b : ∀ a : Fin (2 * k - 1), Fin t ≃ MultisetPerm.sigmaSet k hk ⟨a.val + 1, by omega⟩) :
    DecidableRel (sigmaSupergraph k hk b).Adj
  | Sum.inl u, Sum.inl v => inferInstanceAs (Decidable ((starTranspositionGraph k 2).Adj u v))
  | Sum.inl u, Sum.inr r => decidable_of_iff (∃ a : Fin (2 * k - 1), (b a r).1 = u)
      (sigmaSupergraph_adj_inl_inr k hk b u r).symm
  | Sum.inr r, Sum.inl u => decidable_of_iff (∃ a : Fin (2 * k - 1), (b a r).1 = u)
      (sigmaSupergraph_adj_inr_inl k hk b r u).symm
  | Sum.inr _, Sum.inr _ => isFalse (sigmaSupergraph_adj_inr_inr k hk b _ _).mp

/-- Induced embedding of `starTranspositionGraph k 2` into `sigmaSupergraph k hk b`. -/
def sigmaSupergraphInlEmb (k : ℕ) (hk : 0 < k) {t : ℕ}
    (b : ∀ a : Fin (2 * k - 1), Fin t ≃ MultisetPerm.sigmaSet k hk ⟨a.val + 1, by omega⟩) :
    starTranspositionGraph k 2 ↪g sigmaSupergraph k hk b where
  toFun := Sum.inl; inj' := Sum.inl_injective; map_rel_iff' := Iff.rfl

@[simp, grind =] theorem sigmaSupergraphInlEmb_apply (k : ℕ) (hk : 0 < k) {t : ℕ}
    (b : ∀ a : Fin (2 * k - 1), Fin t ≃ MultisetPerm.sigmaSet k hk ⟨a.val + 1, by omega⟩)
    (u : MultisetPerm k 2) : sigmaSupergraphInlEmb k hk b u = Sum.inl u := by rfl

/-- A transversal bijection family `b` for `sigmaSupergraph` exists for every `0 < k`. -/
theorem exists_sigmaSupergraph_bijection (k : ℕ) (hk : 0 < k) :
    Nonempty (∀ a : Fin (2 * k - 1),
      Fin (Fintype.card (MultisetPerm k 2) / (2 * k - 1)) ≃
        MultisetPerm.sigmaSet k hk ⟨a.val + 1, by omega⟩) := by
  classical
  exact ⟨fun a ↦ (Finite.equivFinOfCardEq (MultisetPerm.card_sigmaSet k hk
    (fin_succ_ne_zero a.val (by omega) _))).symm⟩

private lemma sigmaSet_inj_of_mem {k : ℕ} {hk : 0 < k} {a₁ a₂ : Fin (2 * k - 1)}
    {u : MultisetPerm k 2}
    (h₁ : u ∈ MultisetPerm.sigmaSet k hk ⟨a₁.val + 1, by omega⟩)
    (h₂ : u ∈ MultisetPerm.sigmaSet k hk ⟨a₂.val + 1, by omega⟩) : a₁ = a₂ := by
  by_contra hne
  exact Set.disjoint_left.mp (MultisetPerm.pairwiseDisjoint_sigmaSet k hk
    (fin_succ_ne_zero a₁.val (by omega) _) (fin_succ_ne_zero a₂.val (by omega) _)
    (fun h ↦ hne (Fin.ext (by have hv := congrArg Fin.val h; simp at hv; omega)))) h₁ h₂

private lemma exists_sigmaSet_index {k : ℕ} (hk : 0 < k) (u : MultisetPerm k 2) :
    ∃ a : Fin (2 * k - 1), u ∈ MultisetPerm.sigmaSet k hk ⟨a.val + 1, by omega⟩ := by
  obtain ⟨i, ⟨hi0, hui⟩, _⟩ := MultisetPerm.existsUnique_eq_zero_of_two hk u
  have hi_pos : 0 < i.val := Nat.pos_of_ne_zero fun h ↦ hi0 (Fin.ext h)
  exact ⟨⟨i.val - 1, by omega⟩, by
    rwa [show (⟨(⟨i.val - 1, by omega⟩ : Fin (2 * k - 1)).val + 1, by omega⟩ : Fin (2 * k)) = i
      from Fin.ext (by dsimp; omega)]⟩

/-- `sigmaSupergraph k hk b` is regular of degree `2 * k - 1`. -/
theorem isRegularOfDegree_sigmaSupergraph (k : ℕ) (hk : 0 < k) {t : ℕ}
    (b : ∀ a : Fin (2 * k - 1), Fin t ≃ MultisetPerm.sigmaSet k hk ⟨a.val + 1, by omega⟩) :
    (sigmaSupergraph k hk b).IsRegularOfDegree (2 * k - 1) := by
  rintro (u | r)
  · obtain ⟨a₀, ha₀⟩ := exists_sigmaSet_index hk u; let r₀ : Fin t := (b a₀).symm ⟨u, ha₀⟩
    have hnf : (sigmaSupergraph k hk b).neighborFinset (Sum.inl u) = insert (Sum.inr r₀)
        (((starTranspositionGraph k 2).neighborFinset u).map ⟨Sum.inl, Sum.inl_injective⟩) := by
      ext (v | r); · simp [mem_neighborFinset]
      · simp only [mem_neighborFinset, sigmaSupergraph_adj_inl_inr, Finset.mem_insert,
          Sum.inr.injEq, Finset.mem_map, Function.Embedding.coeFn_mk, Sum.inl_ne_inr, and_false,
          exists_false, or_false]
        exact ⟨fun ⟨a, ha⟩ ↦ (b a₀).eq_symm_apply.mpr
          (Subtype.ext ((sigmaSet_inj_of_mem (ha ▸ (b a r).2) ha₀) ▸ ha)),
          fun h ↦ ⟨a₀, by simp [h, r₀]⟩⟩
    rw [← card_neighborFinset_eq_degree, hnf, Finset.card_insert_of_notMem (by simp),
      Finset.card_map, card_neighborFinset_eq_degree, isRegularOfDegree_starTranspositionTwo hk u]
    omega
  · have hnf : (sigmaSupergraph k hk b).neighborFinset (Sum.inr r) =
        (Finset.univ : Finset (Fin (2 * k - 1))).map ⟨fun a ↦ Sum.inl (b a r).1,
          fun a₁ a₂ h ↦ sigmaSet_inj_of_mem (b a₁ r).2 ((Sum.inl.inj h) ▸ (b a₂ r).2)⟩ := by
      ext (u | r')
      · simp only [mem_neighborFinset, sigmaSupergraph_adj_inr_inl, Finset.mem_map,
          Finset.mem_univ, true_and]
        exact exists_congr fun a ↦ ⟨fun h ↦ congrArg Sum.inl h, fun h ↦ Sum.inl.inj h⟩
      · simp [mem_neighborFinset]
    rw [← card_neighborFinset_eq_degree, hnf, Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-- Each lifted $\Sigma E$-set remains a `1`-perfect code of `sigmaSupergraph k hk b`. -/
theorem isPerfectCode_inl_sigmaSet (k : ℕ) (hk : 0 < k) {t : ℕ}
    (b : ∀ a : Fin (2 * k - 1), Fin t ≃ MultisetPerm.sigmaSet k hk ⟨a.val + 1, by omega⟩)
    (a : Fin (2 * k - 1)) :
    (sigmaSupergraph k hk b).IsPerfectCode
      (Sum.inl '' MultisetPerm.sigmaSet k hk ⟨a.val + 1, by omega⟩) := by
  have hPC := isPerfectCode_sigmaSet hk (fin_succ_ne_zero a.val (by omega) _)
  rw [isPerfectCode_iff]; refine ⟨?_, ?_⟩
  · rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ hne hadj
    exact hPC.isIndepSet hu hv (fun h ↦ hne (congrArg Sum.inl h)) hadj
  · rintro (v | r) hv_not
    · obtain ⟨c, ⟨hc, hadj⟩, huniq⟩ := hPC.existsUnique_adj (fun hv ↦ hv_not ⟨v, hv, rfl⟩)
      refine ⟨Sum.inl c, ⟨⟨c, hc, rfl⟩, hadj⟩, ?_⟩
      rintro (c' | r') ⟨⟨w, hw, hw_eq⟩, hadj'⟩
      · obtain rfl := Sum.inl.inj hw_eq; exact congrArg Sum.inl (huniq w ⟨hw, hadj'⟩)
      · cases hw_eq
    · refine ⟨Sum.inl (b a r).1, ⟨⟨(b a r).1, (b a r).2, rfl⟩, ⟨a, rfl⟩⟩, ?_⟩
      rintro (c' | r') ⟨⟨w, hw, hw_eq⟩, hadj'⟩
      · obtain rfl := Sum.inl.inj hw_eq
        obtain ⟨a', ha'⟩ := (sigmaSupergraph_adj_inr_inl k hk b r w).mp hadj'
        have ha_eq : a' = a := sigmaSet_inj_of_mem (b a' r).2 (ha'.symm ▸ hw)
        subst ha_eq; exact congrArg Sum.inl ha'.symm
      · cases hw_eq

/-- `Set.range Sum.inr` is a `1`-perfect code of `sigmaSupergraph k hk b`. -/
theorem isPerfectCode_range_inr_sigmaSupergraph (k : ℕ) (hk : 0 < k) {t : ℕ}
    (b : ∀ a : Fin (2 * k - 1), Fin t ≃ MultisetPerm.sigmaSet k hk ⟨a.val + 1, by omega⟩) :
    (sigmaSupergraph k hk b).IsPerfectCode
      (Set.range (Sum.inr : Fin t → MultisetPerm k 2 ⊕ Fin t)) := by
  rw [isPerfectCode_iff]; refine ⟨?_, ?_⟩
  · rintro _ ⟨r₁, rfl⟩ _ ⟨r₂, rfl⟩ _ hadj; exact (sigmaSupergraph_adj_inr_inr k hk b r₁ r₂).mp hadj
  · rintro (u | r) hx_not
    · obtain ⟨a₀, ha₀⟩ := exists_sigmaSet_index hk u; let r₀ : Fin t := (b a₀).symm ⟨u, ha₀⟩
      refine ⟨Sum.inr r₀, ⟨⟨r₀, rfl⟩, ⟨a₀, by simp [r₀]⟩⟩, ?_⟩
      rintro (v | r') ⟨⟨r'', hr''⟩, hadj'⟩
      · cases hr''
      · obtain ⟨a', ha'⟩ := (sigmaSupergraph_adj_inl_inr k hk b u r').mp hadj'
        exact congrArg Sum.inr ((b a₀).eq_symm_apply.mpr
          (Subtype.ext (sigmaSet_inj_of_mem (ha' ▸ (b a' r').2) ha₀ ▸ ha')))
    · exact False.elim (hx_not ⟨r, rfl⟩)

/-- The lifted $\Sigma E$-sets and `Set.range Sum.inr` partition `sigmaSupergraph k hk b` into
`2 * k` pairwise disjoint `1`-perfect codes. -/
theorem sigmaSupergraph_partition_perfectCodes (k : ℕ) (hk : 0 < k) {t : ℕ}
    (b : ∀ a : Fin (2 * k - 1), Fin t ≃ MultisetPerm.sigmaSet k hk ⟨a.val + 1, by omega⟩) :
    let part : Option (Fin (2 * k - 1)) → Set (MultisetPerm k 2 ⊕ Fin t)
      | none => Set.range Sum.inr
      | some a => Sum.inl '' MultisetPerm.sigmaSet k hk ⟨a.val + 1, by omega⟩
    (Set.univ : Set (Option (Fin (2 * k - 1)))).PairwiseDisjoint part ∧
      (⋃ x : Option (Fin (2 * k - 1)), part x) = Set.univ ∧
      ∀ x : Option (Fin (2 * k - 1)), (sigmaSupergraph k hk b).IsPerfectCode (part x) := by
  dsimp only; refine ⟨?_, ?_, ?_⟩
  · rintro (⟨⟩ | a₁) _ (⟨⟩ | a₂) _ hne
    · exact absurd rfl hne
    · rw [Function.onFun, Set.disjoint_left]; rintro _ ⟨_, rfl⟩ ⟨_, _, h⟩; cases h
    · rw [Function.onFun, Set.disjoint_left]; rintro _ ⟨_, _, rfl⟩ ⟨_, h⟩; cases h
    · rw [Function.onFun, Set.disjoint_left]; rintro _ ⟨u, hu₁, rfl⟩ ⟨v, hv₂, heq⟩
      cases Sum.inl.inj heq; exact hne (congrArg some (sigmaSet_inj_of_mem hu₁ hv₂))
  · ext (u | r)
    · obtain ⟨a₀, ha₀⟩ := exists_sigmaSet_index hk u
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true]; exact ⟨some a₀, ⟨u, ha₀, rfl⟩⟩
    · simp only [Set.mem_iUnion, Set.mem_univ, iff_true]; exact ⟨none, ⟨r, rfl⟩⟩
  · rintro (⟨⟩ | a)
    · exact isPerfectCode_range_inr_sigmaSupergraph k hk b
    · exact isPerfectCode_inl_sigmaSet k hk b a

/-- For `1 < k`, no `2 * k`-total coloring of `sigmaSupergraph k hk b` can extend
`starTotalColoringTwo` on all vertices and edges of `starTranspositionGraph k 2`. -/
theorem not_exists_totalColoring_extend_sigmaSupergraph {k : ℕ} (hk : 1 < k) {t : ℕ}
    (b : ∀ a : Fin (2 * k - 1),
      Fin t ≃ MultisetPerm.sigmaSet k (Nat.zero_lt_of_lt hk) ⟨a.val + 1, by omega⟩)
    (c' : (sigmaSupergraph k (Nat.zero_lt_of_lt hk) b).totalGraph.Coloring (Fin (2 * k)))
    (hv : ∀ v : MultisetPerm k 2, c' (Sum.inl (Sum.inl v)) =
      ((starTotalColoringTwo (Nat.zero_lt_of_lt hk) (Sum.inl v)).castAdd 1).cast (by omega))
    (he : ∀ e : (starTranspositionGraph k 2).edgeSet,
      c' (Sum.inr ((sigmaSupergraphInlEmb k (Nat.zero_lt_of_lt hk) b).mapEdgeSet e)) =
        ((starTotalColoringTwo (Nat.zero_lt_of_lt hk) (Sum.inr e)).castAdd 1).cast
          (by omega)) : False := by
  have hk0 : 0 < k := Nat.zero_lt_of_lt hk; let Gsup := sigmaSupergraph k hk0 b
  have ht_pos : 0 < t := by
    have hm := MultisetPerm.mul_card_sigmaSet k hk0 (fin_succ_ne_zero 0 (by omega) _)
    have hc := Nat.card_congr (b ⟨0, by omega⟩); rw [Nat.card_eq_fintype_card, Fintype.card_fin]
      at hc
    have : 0 < Fintype.card (MultisetPerm k 2) := Fintype.card_pos
    rw [← hc] at hm; by_contra ht0; rw [show t = 0 by omega, mul_zero] at hm; omega
  let r₀ : Fin t := ⟨0, ht_pos⟩
  have hedge_col : ∀ a : Fin (2 * k - 1),
      c' (Sum.inr ⟨s(Sum.inl (b a r₀).1, Sum.inr r₀), ⟨a, rfl⟩⟩) = ⟨2 * k - 1, by omega⟩ := by
    intro a; let u := (b a r₀).1
    let e_cross : Gsup.edgeSet := ⟨s(Sum.inl u, Sum.inr r₀), ⟨a, rfl⟩⟩
    by_contra hne; have hlt := (c' (Sum.inr e_cross)).isLt
    have hne_val : (c' (Sum.inr e_cross)).val ≠ 2 * k - 1 := fun h ↦ hne (Fin.ext h)
    let j : Fin (2 * k - 1) := ⟨(c' (Sum.inr e_cross)).val, by omega⟩
    have hj_eq : c' (Sum.inr e_cross) = (j.castAdd 1).cast (by omega) := Fin.ext rfl
    by_cases hja : j = a
    · have hu_col : starTotalColoringTwo hk0 (Sum.inl u) = a := by
        change u ∈ {v : MultisetPerm k 2 | starTotalColoringTwo hk0 (Sum.inl v) = a}
        rw [colorClass_starTotalColoringTwo_eq_sigmaSet hk0 a]; exact (b a r₀).2
      rw [hja] at hj_eq; exact c'.valid ((totalGraph_adj_inl_inr).mpr (Sym2.mem_mk_left _ _) :
        Gsup.totalGraph.Adj (Sum.inl (Sum.inl u)) (Sum.inr e_cross)) (by rw [hv u, hu_col, hj_eq])
    · let j' : Fin (k * 2) := ⟨j.val + 1, by omega⟩
      have hu_ne : u (MultisetPerm.zeroFin hk0 two_pos) ≠ u j' := fun heq ↦ hja <|
        sigmaSet_inj_of_mem ((MultisetPerm.mem_sigmaSet_iff _ _ _ _).mpr heq) (b a r₀).2
      let e_base : (starTranspositionGraph k 2).edgeSet :=
        ⟨s(u, u.swapZero hk0 two_pos j'), starTranspositionGraph_adj_swapZero hk0 two_pos u hu_ne⟩
      let e_lift : Gsup.edgeSet := (sigmaSupergraphInlEmb k hk0 b).mapEdgeSet e_base
      have hne_e : e_lift ≠ e_cross := fun h ↦ by
        have hm : Sum.inr r₀ ∈ (e_lift : Sym2 (MultisetPerm k 2 ⊕ Fin t)) :=
          (congrArg Subtype.val h) ▸ Sym2.mem_mk_right (Sum.inl u) (Sum.inr r₀)
        change Sum.inr r₀ ∈ s(Sum.inl u, Sum.inl _) at hm; simp at hm
      have hec : starTotalColoringTwo hk0 (Sum.inr e_base) = j :=
        Fin.ext (by rw [starTotalColoringTwo_inr_val, starEdgePos_mk_swapZero]; simp [j'])
      exact c'.valid ((totalGraph_adj_inr_inr).mpr ⟨hne_e, Sum.inl u,
        Sym2.mem_map.mpr ⟨u, Sym2.mem_mk_left _ _, rfl⟩, Sym2.mem_mk_left _ _⟩)
        (by rw [he e_base, hec, hj_eq])
  let a₀ : Fin (2 * k - 1) := ⟨0, by omega⟩; let a₁ : Fin (2 * k - 1) := ⟨1, by omega⟩
  have hu_ne : (b a₀ r₀).1 ≠ (b a₁ r₀).1 := fun heq ↦ by
    have hv := congrArg Fin.val (sigmaSet_inj_of_mem (b a₀ r₀).2 (heq ▸ (b a₁ r₀).2))
    simp [a₀, a₁] at hv
  let e₀ : Gsup.edgeSet := ⟨s(Sum.inl (b a₀ r₀).1, Sum.inr r₀), ⟨a₀, rfl⟩⟩
  let e₁ : Gsup.edgeSet := ⟨s(Sum.inl (b a₁ r₀).1, Sum.inr r₀), ⟨a₁, rfl⟩⟩
  have he_ne : e₀ ≠ e₁ := fun h ↦ by
    rcases (Sym2.eq_iff).mp (congrArg Subtype.val h) with ⟨hl, _⟩ | ⟨hl, _⟩
    · exact hu_ne (Sum.inl.inj hl)
    · cases hl
  exact c'.valid ((totalGraph_adj_inr_inr).mpr
    ⟨he_ne, Sum.inr r₀, Sym2.mem_mk_right _ _, Sym2.mem_mk_right _ _⟩)
    ((hedge_col a₀).trans (hedge_col a₁).symm)

private def qThreePairEquiv (i : Fin 4) (x y : Fin 6)
    (hset : MultisetPerm.sigmaSet 2 (by decide) i =
      {cycleSixToMultisetTwoTwo x, cycleSixToMultisetTwoTwo y})
    (hxy : x ≠ y) : Fin 2 ≃ MultisetPerm.sigmaSet 2 (by decide) i where
  toFun r := if r = 0 then ⟨cycleSixToMultisetTwoTwo x, hset ▸ Set.mem_insert _ _⟩
    else ⟨cycleSixToMultisetTwoTwo y, hset ▸ Set.mem_insert_of_mem _ (Set.mem_singleton _)⟩
  invFun v := if v.1 = cycleSixToMultisetTwoTwo x then 0 else 1
  left_inv r := by
    have hinj : Function.Injective cycleSixToMultisetTwoTwo :=
      starTranspositionTwoTwoEquivCycleSix.injective
    fin_cases r <;> simp [hinj.ne hxy.symm]
  right_inv v := by
    have hinj : Function.Injective cycleSixToMultisetTwoTwo :=
      starTranspositionTwoTwoEquivCycleSix.injective
    rcases Set.mem_insert_iff.mp (hset ▸ v.2 : v.1 ∈ ({cycleSixToMultisetTwoTwo x,
        cycleSixToMultisetTwoTwo y} : Set (MultisetPerm 2 2))) with h | h
    · exact Subtype.ext (by simp [h])
    · exact Subtype.ext (by simp [Set.mem_singleton_iff.mp h, hinj.ne hxy.symm])

/-- Explicit transversal bijection family on `ST_2^2` connecting new vertex `0` to
`{0011, 0101, 0110}` and new vertex `1` to `{1100, 1010, 1001}`. -/
def qThreeTransversal :
    ∀ a : Fin 3, Fin 2 ≃ MultisetPerm.sigmaSet 2 (by decide) ⟨a.val + 1, by omega⟩
  | ⟨0, _⟩ => qThreePairEquiv ⟨1, by decide⟩ 0 3 example19_sigma_and_edges_two_two.1 (by decide)
  | ⟨1, _⟩ => qThreePairEquiv ⟨2, by decide⟩ 2 5
      example19_sigma_and_edges_two_two.2.2.1 (by decide)
  | ⟨2, _⟩ => qThreePairEquiv ⟨3, by decide⟩ 4 1
      example19_sigma_and_edges_two_two.2.2.2.2.1 (by decide)

private lemma qThreeTransversal_exists_iff (a : Fin 6) (r : Fin 2) :
    (∃ idx : Fin 3, (qThreeTransversal idx r).1 = cycleSixToMultisetTwoTwo a) ↔
      (r = 0 ∧ (a = 0 ∨ a = 2 ∨ a = 4)) ∨ (r = 1 ∧ (a = 3 ∨ a = 5 ∨ a = 1)) := by
  have hinj : Function.Injective cycleSixToMultisetTwoTwo :=
    starTranspositionTwoTwoEquivCycleSix.injective
  have hval : ∀ idx : Fin 3, ∀ s : Fin 2, (qThreeTransversal idx s).1 =
      cycleSixToMultisetTwoTwo ((![ ![0, 3], ![2, 5], ![4, 1] ] : Fin 3 → Fin 2 → Fin 6) idx s) :=
    fun idx s ↦ by
    rcases (by decide : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2) idx with rfl | rfl | rfl <;>
      rcases (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) s with rfl | rfl <;> rfl
  simp_rw [hval, hinj.eq_iff]; revert a r; decide

/-- Auxiliary vertex coordinate map from `MultisetPerm 2 2 ⊕ Fin 2` to `Fin 6 ⊕ Fin 2`. -/
@[expose] def qThreeToFin : MultisetPerm 2 2 ⊕ Fin 2 → Fin 6 ⊕ Fin 2
  | Sum.inl v => Sum.inl (starTranspositionTwoTwoEquivCycleSix.symm v)
  | Sum.inr r => Sum.inr r

private lemma qThreeToFin_cycleSix (a : Fin 6) :
    qThreeToFin (Sum.inl (cycleSixToMultisetTwoTwo a)) = Sum.inl a :=
  congrArg Sum.inl (starTranspositionTwoTwoEquivCycleSix.symm_apply_apply a)

private lemma qThreeToFin_injective : Function.Injective qThreeToFin
  | Sum.inl _, Sum.inl _, h =>
      congrArg Sum.inl (starTranspositionTwoTwoEquivCycleSix.symm.injective (Sum.inl.inj h))
  | Sum.inr _, Sum.inr _, h => congrArg Sum.inr (Sum.inr.inj h)
  | Sum.inl _, Sum.inr _, h | Sum.inr _, Sum.inl _, h => by cases h

private lemma qThreeToFin_surjective : Function.Surjective qThreeToFin
  | Sum.inl a => ⟨Sum.inl (cycleSixToMultisetTwoTwo a), qThreeToFin_cycleSix a⟩
  | Sum.inr r => ⟨Sum.inr r, rfl⟩

private def qThreeAdjAux : Fin 6 ⊕ Fin 2 → Fin 6 ⊕ Fin 2 → Bool
  | Sum.inl a, Sum.inl b => decide ((cycleGraph 6).Adj a b)
  | Sum.inl a, Sum.inr r | Sum.inr r, Sum.inl a =>
    decide ((r = 0 ∧ (a = 0 ∨ a = 2 ∨ a = 4)) ∨ (r = 1 ∧ (a = 3 ∨ a = 5 ∨ a = 1)))
  | Sum.inr _, Sum.inr _ => false

private lemma sigmaSupergraph_qThree_adj_iff (x y : MultisetPerm 2 2 ⊕ Fin 2) :
    (sigmaSupergraph 2 (by decide) qThreeTransversal).Adj x y ↔
      qThreeAdjAux (qThreeToFin x) (qThreeToFin y) = true := by
  have hsurj : Function.Surjective cycleSixToMultisetTwoTwo :=
    starTranspositionTwoTwoEquivCycleSix.surjective
  rcases x with u | r₁ <;> rcases y with v | r₂
  · obtain ⟨a, rfl⟩ := hsurj u; obtain ⟨b, rfl⟩ := hsurj v
    rw [sigmaSupergraph_adj_inl_inl, qThreeToFin_cycleSix, qThreeToFin_cycleSix]
    change (starTranspositionGraph 2 2).Adj (starTranspositionTwoTwoEquivCycleSix a)
      (starTranspositionTwoTwoEquivCycleSix b) ↔ _
    rw [starTranspositionTwoTwoEquivCycleSix.map_rel_iff]; simp [qThreeAdjAux]
  · obtain ⟨a, rfl⟩ := hsurj u
    rw [sigmaSupergraph_adj_inl_inr, qThreeToFin_cycleSix]
    change _ ↔ qThreeAdjAux (Sum.inl a) (Sum.inr r₂) = true
    simpa [qThreeAdjAux] using qThreeTransversal_exists_iff a r₂
  · obtain ⟨b, rfl⟩ := hsurj v
    rw [sigmaSupergraph_adj_inr_inl, qThreeToFin_cycleSix]
    change _ ↔ qThreeAdjAux (Sum.inr r₁) (Sum.inl b) = true
    simpa [qThreeAdjAux] using qThreeTransversal_exists_iff b r₁
  · simp [sigmaSupergraph_adj_inr_inr, qThreeToFin, qThreeAdjAux]

private def finSixSumFinTwoToCube : Fin 6 ⊕ Fin 2 → (Fin 3 → Bool)
  | Sum.inl 0 => ![true, false, false] | Sum.inl 1 => ![true, true, false]
  | Sum.inl 2 => ![false, true, false] | Sum.inl 3 => ![false, true, true]
  | Sum.inl 4 => ![false, false, true] | Sum.inl 5 => ![true, false, true]
  | Sum.inr 0 => ![false, false, false] | Sum.inr 1 => ![true, true, true]

private def cubeToFinSixSumFinTwo (x : Fin 3 → Bool) : Fin 6 ⊕ Fin 2 :=
  match x 0, x 1, x 2 with
  | true, false, false => Sum.inl 0 | true, true, false => Sum.inl 1
  | false, true, false => Sum.inl 2 | false, true, true => Sum.inl 3
  | false, false, true => Sum.inl 4 | true, false, true => Sum.inl 5
  | false, false, false => Sum.inr 0 | true, true, true => Sum.inr 1

/-- Explicit graph isomorphism showing that `sigmaSupergraph 2 _ qThreeTransversal` is
isomorphic to `SimpleGraph.hypercubeGraph 3`. -/
def qThreeSupergraphIsoHypercube :
    sigmaSupergraph 2 (by decide) qThreeTransversal ≃g SimpleGraph.hypercubeGraph 3 where
  toFun x := finSixSumFinTwoToCube (qThreeToFin x)
  invFun y := match cubeToFinSixSumFinTwo y with
    | Sum.inl a => Sum.inl (cycleSixToMultisetTwoTwo a) | Sum.inr r => Sum.inr r
  left_inv x := by
    have hli : ∀ x : Fin 6 ⊕ Fin 2, cubeToFinSixSumFinTwo (finSixSumFinTwoToCube x) = x := by
      decide
    dsimp only; rw [hli]; rcases x with v | r
    · exact congrArg Sum.inl (starTranspositionTwoTwoEquivCycleSix.apply_symm_apply v)
    · rfl
  right_inv y := by
    have hri : ∀ x : Fin 3 → Bool, finSixSumFinTwoToCube (cubeToFinSixSumFinTwo x) = x :=
      fun x ↦ funext fun j ↦ by
      rcases hx0 : x 0 with _ | _ <;> rcases hx1 : x 1 with _ | _ <;>
        rcases hx2 : x 2 with _ | _ <;> fin_cases j <;>
        simp [cubeToFinSixSumFinTwo, finSixSumFinTwoToCube, hx0, hx1, hx2]
    have h := hri y; dsimp only
    cases hcx : cubeToFinSixSumFinTwo y with
    | inl a => rw [qThreeToFin_cycleSix, ← hcx, h]
    | inr r => change finSixSumFinTwoToCube (Sum.inr r) = y; rw [← hcx, h]
  map_rel_iff' {x y} := by
    change (hypercubeGraph 3).Adj (finSixSumFinTwoToCube (qThreeToFin x))
        (finSixSumFinTwoToCube (qThreeToFin y)) ↔
      (sigmaSupergraph 2 (by decide) qThreeTransversal).Adj x y
    rw [sigmaSupergraph_qThree_adj_iff]
    generalize qThreeToFin x = x'; generalize qThreeToFin y = y'; revert x' y'; decide

/-- Explicit vertex `4`-coloring on `Fin 6 ⊕ Fin 2` for the `Q_3` efficient total coloring. -/
@[expose] def qThreeVertexAux : Fin 6 ⊕ Fin 2 → Fin 4
  | Sum.inl 0 | Sum.inl 3 => 0 | Sum.inl 1 | Sum.inl 4 => 2
  | Sum.inl 2 | Sum.inl 5 => 1 | Sum.inr _ => 3

private def qThreeEdgeAux : Fin 6 ⊕ Fin 2 → Fin 6 ⊕ Fin 2 → Fin 4
  | Sum.inl a, Sum.inl b =>
    if b = a + 1 then (![1, 3, 2, 3, 0, 3] : Fin 6 → Fin 4) a
    else if a = b + 1 then (![1, 3, 2, 3, 0, 3] : Fin 6 → Fin 4) b else 0
  | Sum.inl a, Sum.inr 0 | Sum.inr 0, Sum.inl a => (![2, 0, 0, 0, 1, 0] : Fin 6 → Fin 4) a
  | Sum.inl a, Sum.inr 1 | Sum.inr 1, Sum.inl a => (![0, 0, 0, 1, 0, 2] : Fin 6 → Fin 4) a
  | _, _ => 0

/-- Explicit efficient `4`-total coloring of the `3`-cube `sigmaSupergraph 2 _ qThreeTransversal`,
keeping vertex classes `Sum.inl '' Σ_1^2`, `Σ_2^2`, `Σ_3^2`, and `Set.range Sum.inr`. -/
def qThreeEfficientColoring :
    (sigmaSupergraph 2 (by decide) qThreeTransversal).totalGraph.Coloring (Fin 4) :=
  let G := sigmaSupergraph 2 (by decide) qThreeTransversal
  let cV : G.Coloring (Fin 4) := Coloring.mk (fun x ↦ qThreeVertexAux (qThreeToFin x)) (by
    intro x y hadj hcol; rw [sigmaSupergraph_qThree_adj_iff] at hadj
    generalize qThreeToFin x = x' at hadj hcol; generalize qThreeToFin y = y' at hadj hcol
    revert x' y' hadj hcol; decide)
  let cE : G.EdgeLabeling (Fin 4) := EdgeLabeling.mk
    (fun x y _ ↦ qThreeEdgeAux (qThreeToFin x) (qThreeToFin y))
    (fun _ _ _ ↦ (by decide : ∀ a b, qThreeEdgeAux a b = qThreeEdgeAux b a) _ _)
  have hcE : G.IsProperEdgeColoring cE := by
    rw [isProperEdgeColoring_iff_forall_adj]; intro v w₁ w₂ h₁ h₂ hcol
    change qThreeEdgeAux (qThreeToFin v) (qThreeToFin w₁) =
      qThreeEdgeAux (qThreeToFin v) (qThreeToFin w₂) at hcol
    rw [sigmaSupergraph_qThree_adj_iff] at h₁ h₂; apply qThreeToFin_injective
    generalize qThreeToFin v = v' at h₁ h₂ hcol; generalize qThreeToFin w₁ = w₁' at h₁ hcol
    generalize qThreeToFin w₂ = w₂' at h₂ hcol; revert v' w₁' w₂' h₁ h₂ hcol; decide
  have hVE : ∀ v (e : G.edgeSet), v ∈ (e : Sym2 (MultisetPerm 2 2 ⊕ Fin 2)) → cV v ≠ cE e := by
    rintro v ⟨e, he⟩ hv; induction e using Sym2.ind with | _ a b =>
    have he' := (sigmaSupergraph_qThree_adj_iff a b).mp ((G.mem_edgeSet).mp he)
    change qThreeVertexAux (qThreeToFin v) ≠ qThreeEdgeAux (qThreeToFin a) (qThreeToFin b)
    rcases Sym2.mem_iff.mp hv with rfl | rfl
    · generalize qThreeToFin v = v' at he' ⊢; generalize qThreeToFin b = b' at he' ⊢
      revert v' b' he'; decide
    · generalize qThreeToFin a = a' at he' ⊢; generalize qThreeToFin v = v' at he' ⊢
      revert a' v' he'; decide
  totalColoringOfVertexAndEdge G cV cE hcE hVE

@[simp, grind =] theorem qThreeEfficientColoring_inl (x : MultisetPerm 2 2 ⊕ Fin 2) :
    qThreeEfficientColoring (Sum.inl x) = qThreeVertexAux (qThreeToFin x) := by rfl

/-- `qThreeEfficientColoring` is an efficient `4`-total coloring of `sigmaSupergraph`. -/
theorem isEfficientTotalColoring_qThreeEfficientColoring :
    IsEfficientTotalColoring
      (sigmaSupergraph 2 (by decide) qThreeTransversal) qThreeEfficientColoring := by
  intro v; refine ⟨fun _ _ ↦ Set.mem_univ _, fun w₁ hw₁ w₂ hw₂ heq ↦ ?_, fun a _ ↦ ?_⟩
  · rw [mem_closedNeighborSet, sigmaSupergraph_qThree_adj_iff] at hw₁ hw₂
    simp only [qThreeEfficientColoring_inl] at heq; apply qThreeToFin_injective
    have hw₁' : qThreeToFin v = qThreeToFin w₁ ∨
        qThreeAdjAux (qThreeToFin v) (qThreeToFin w₁) = true :=
      hw₁.imp (congrArg qThreeToFin ·.symm) id
    have hw₂' : qThreeToFin v = qThreeToFin w₂ ∨
        qThreeAdjAux (qThreeToFin v) (qThreeToFin w₂) = true :=
      hw₂.imp (congrArg qThreeToFin ·.symm) id
    generalize qThreeToFin v = v' at hw₁' hw₂'
    generalize qThreeToFin w₁ = w₁' at hw₁' heq; generalize qThreeToFin w₂ = w₂' at hw₂' heq
    revert v' w₁' w₂' hw₁' hw₂' heq; decide
  · have hex : ∀ v' : Fin 6 ⊕ Fin 2, ∀ col : Fin 4, ∃ w' : Fin 6 ⊕ Fin 2,
        (v' = w' ∨ qThreeAdjAux v' w' = true) ∧ qThreeVertexAux w' = col := by decide
    obtain ⟨w', hw'adj, hw'col⟩ := hex (qThreeToFin v) a
    obtain ⟨w, rfl⟩ := qThreeToFin_surjective w'
    refine ⟨w, ?_, hw'col⟩; rw [mem_closedNeighborSet, sigmaSupergraph_qThree_adj_iff]
    exact hw'adj.imp (fun h ↦ (qThreeToFin_injective h).symm) id

/-- The vertex color classes of `qThreeEfficientColoring` coincide with the four $\Sigma E$-sets.
-/
theorem qThreeEfficientColoring_colorClasses :
    let G := sigmaSupergraph 2 (by decide) qThreeTransversal
    colorClass G qThreeEfficientColoring 0 =
      Sum.inl '' MultisetPerm.sigmaSet 2 (by decide) ⟨1, by decide⟩ ∧
    colorClass G qThreeEfficientColoring 1 =
      Sum.inl '' MultisetPerm.sigmaSet 2 (by decide) ⟨2, by decide⟩ ∧
    colorClass G qThreeEfficientColoring 2 =
      Sum.inl '' MultisetPerm.sigmaSet 2 (by decide) ⟨3, by decide⟩ ∧
    colorClass G qThreeEfficientColoring 3 = Set.range Sum.inr := by
  dsimp only; have h := example19_sigma_and_edges_two_two
  have hinj : Function.Injective cycleSixToMultisetTwoTwo :=
    starTranspositionTwoTwoEquivCycleSix.injective
  have hsurj : Function.Surjective cycleSixToMultisetTwoTwo :=
    starTranspositionTwoTwoEquivCycleSix.surjective
  have hcheck : ∀ (col : Fin 4) (a b : Fin 6),
      (∀ x : Fin 6 ⊕ Fin 2, qThreeVertexAux x = col ↔ (x = Sum.inl a ∨ x = Sum.inl b)) →
      colorClass (sigmaSupergraph 2 (by decide) qThreeTransversal) qThreeEfficientColoring col =
        Sum.inl '' {cycleSixToMultisetTwoTwo a, cycleSixToMultisetTwoTwo b} :=
    fun col a b hiff ↦ by
    ext (v | r)
    · obtain ⟨x, rfl⟩ := hsurj v
      simp only [mem_colorClass_iff, qThreeEfficientColoring_inl, qThreeToFin_cycleSix,
        Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff, Sum.inl.injEq, hinj.eq_iff,
        exists_eq_right]
      have hx := hiff (Sum.inl x); simp only [Sum.inl.injEq] at hx; exact hx
    · simp only [mem_colorClass_iff, qThreeEfficientColoring_inl, qThreeToFin, Set.mem_image,
        Sum.inl_ne_inr, and_false, exists_false, iff_false]
      intro hc; rcases (hiff (Sum.inr r)).mp hc with hbad | hbad <;> cases hbad
  refine ⟨h.1 ▸ hcheck 0 0 3 (by decide), h.2.2.1 ▸ hcheck 1 2 5 (by decide),
    h.2.2.2.2.1 ▸ hcheck 2 4 1 (by decide), ?_⟩
  ext (v | r)
  · obtain ⟨x, rfl⟩ := hsurj v
    simp only [mem_colorClass_iff, qThreeEfficientColoring_inl, qThreeToFin_cycleSix,
      Set.mem_range, Sum.inr_ne_inl, exists_false, iff_false]
    fin_cases x <;> decide
  · simp [mem_colorClass_iff, qThreeEfficientColoring_inl, qThreeToFin, qThreeVertexAux]

/-- Direct refutation of Theorem `\label{illus}` and Example `\label{sigue}`: `Q_3` admits an
efficient `4`-total coloring whose vertex color classes are literally the four $\Sigma E$-sets. -/
theorem exists_efficientTotalColoring_qThreeSupergraph :
    ∃ c : (sigmaSupergraph 2 (by decide) qThreeTransversal).totalGraph.Coloring (Fin 4),
      IsEfficientTotalColoring (sigmaSupergraph 2 (by decide) qThreeTransversal) c ∧
      colorClass (sigmaSupergraph 2 (by decide) qThreeTransversal) c 0 =
        Sum.inl '' MultisetPerm.sigmaSet 2 (by decide) ⟨1, by decide⟩ ∧
      colorClass (sigmaSupergraph 2 (by decide) qThreeTransversal) c 1 =
        Sum.inl '' MultisetPerm.sigmaSet 2 (by decide) ⟨2, by decide⟩ ∧
      colorClass (sigmaSupergraph 2 (by decide) qThreeTransversal) c 2 =
        Sum.inl '' MultisetPerm.sigmaSet 2 (by decide) ⟨3, by decide⟩ ∧
      colorClass (sigmaSupergraph 2 (by decide) qThreeTransversal) c 3 = Set.range Sum.inr :=
  ⟨qThreeEfficientColoring, isEfficientTotalColoring_qThreeEfficientColoring,
    qThreeEfficientColoring_colorClasses⟩

end TransversalSupergraph


end Papers.arxiv_2602_09965
