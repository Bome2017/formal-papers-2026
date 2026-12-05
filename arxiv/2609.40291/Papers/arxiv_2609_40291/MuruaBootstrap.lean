module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas Brandhuber, Graham R. Brown,
   Sebastien MacDonald, Paolo Pichini, Gabriele Travaglini, Pablo Vives Matasan, "The classical
   limit of the Magnus expansion", arXiv:2609.40291 (v1), https://arxiv.org/abs/2609.40291.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_40291.TreeContraction

/-!
# Recursive Tree-Level Murua Bootstrap and Binary-Cube Uniqueness

This module formalizes the binary-cube parametrization of pure orientations, the 1D homogeneous
contraction-kernel argument, global recursive tree-level Murua uniqueness, global reversal
invariance, and worked 2- and 3-vertex bootstrap evaluations from Section 5.6 and Appendix G of
`arXiv:2609.40291v1`, proved under standard Lean axioms:

- Binary hypercube parametrization `orientationFlipEquiv` of pure orientations, single-edge toggle
  `orientationFlipEquiv_toggle`, and Hamming-weight identity `flipCount_orientationFlipEquiv`.
- Homogeneous 1D contraction-kernel lemma `homogeneous_contraction_kernel` and fixed-tree
  uniqueness `fixed_tree_murua_unique` from the linear-extension magic identity.
- Axiomatic tree-level Murua system `IsTreeMuruaSystem`, global recursive uniqueness
  `treeMurua_unique`, global reversal invariance `treeMurua_reverseOrientation`, tree verification
  for chains `isTree_undirectedChain`, and worked `2`- and `3`-vertex bootstrap evaluations
  (`treeMurua_two_vertex`, `chain3RL`, `chain3LR`, `chain3LL`, `treeMurua_three_vertex_bootstrap`).

## Main declarations

- `Papers.«arxiv-2609.40291».orientationFlipEquiv`,
  `Papers.«arxiv-2609.40291».orientationFlipEquiv_false`,
  `Papers.«arxiv-2609.40291».orientationFlipEquiv_toggle`,
  `Papers.«arxiv-2609.40291».flipCount_orientationFlipEquiv`.
- `Papers.«arxiv-2609.40291».homogeneous_contraction_kernel`,
  `Papers.«arxiv-2609.40291».fixed_tree_murua_unique`.
- `Papers.«arxiv-2609.40291».IsTreeMuruaSystem`,
  `Papers.«arxiv-2609.40291».treeMurua_unique`,
  `Papers.«arxiv-2609.40291».treeMurua_reverseOrientation`.
- `Papers.«arxiv-2609.40291».isTree_undirectedChain`,
  `Papers.«arxiv-2609.40291».treeMurua_two_vertex`,
  `Papers.«arxiv-2609.40291».chain3RL`,
  `Papers.«arxiv-2609.40291».chain3LR`,
  `Papers.«arxiv-2609.40291».chain3LL`,
  `Papers.«arxiv-2609.40291».treeMurua_three_vertex_bootstrap`.

## Source correspondence

- `arXiv:2609.40291v1`, Section 5.6 (`eq:magic-identity-from-linear-extensions`,
  `eq:edgecontraction`, `eq: exampleBootstrap1`, `eq: exampleBootstrap2`) and Appendix G
  (`app: recursionProof`, `eq:tree-contraction-system`, `eq:tree-homogeneous-mode`,
  `eq:tree-magic-identity`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2609_40291

open scoped BigOperators

/-! ### Binary-cube parametrization and recursive tree bootstrap uniqueness -/

private def flippedUpperSet {n : ℕ} {G : UndirectedMultigraph n}
    (b : upperEdgeFinset G → Bool) : Finset (Fin n × Fin n) :=
  (Finset.univ.filter fun e : upperEdgeFinset G ↦ b e = true).map
    ⟨Subtype.val, Subtype.val_injective⟩

@[simp]
private lemma mem_flippedUpperSet {n : ℕ} {G : UndirectedMultigraph n}
    (b : upperEdgeFinset G → Bool) (p : Fin n × Fin n) :
    p ∈ flippedUpperSet b ↔ ∃ hp : p ∈ upperEdgeFinset G, b ⟨p, hp⟩ = true := by
  simp [flippedUpperSet]

private def orientationFromBool {n : ℕ} (G : UndirectedMultigraph n) (g₀ : OrientedMultigraph n)
    (b : upperEdgeFinset G → Bool) : OrientedMultigraph n where
  dirMult i j :=
    if (i, j) ∈ flippedUpperSet b ∨ (j, i) ∈ flippedUpperSet b then g₀.dirMult j i
    else g₀.dirMult i j
  loopless i := by split_ifs <;> exact g₀.loopless i

@[simp]
private lemma orientationFromBool_dirMult {n : ℕ} (G : UndirectedMultigraph n)
    (g₀ : OrientedMultigraph n) (b : upperEdgeFinset G → Bool) (i j : Fin n) :
    (orientationFromBool G g₀ b).dirMult i j =
      if (i, j) ∈ flippedUpperSet b ∨ (j, i) ∈ flippedUpperSet b then g₀.dirMult j i
      else g₀.dirMult i j :=
  rfl

private lemma orientationFromBool_mem {n : ℕ} {G : UndirectedMultigraph n}
    {g₀ : OrientedMultigraph n} (hg₀ : g₀ ∈ orientationsOf G) (b : upperEdgeFinset G → Bool) :
    orientationFromBool G g₀ b ∈ orientationsOf G := by
  rw [mem_orientationsOf_iff, OrientedMultigraph.isOrientationOf_iff] at hg₀ ⊢
  refine ⟨?_, fun i j ↦ ?_⟩
  · ext i j
    have hu₀ : g₀.dirMult i j + g₀.dirMult j i = G.mult i j := by
      rw [← OrientedMultigraph.underlying_mult, hg₀.1]
    simp only [OrientedMultigraph.underlying_mult, orientationFromBool_dirMult]
    by_cases h : (i, j) ∈ flippedUpperSet b ∨ (j, i) ∈ flippedUpperSet b
    · simp only [h, h.symm, ite_true]; omega
    · have h' : ¬ ((j, i) ∈ flippedUpperSet b ∨ (i, j) ∈ flippedUpperSet b) := fun c ↦ h c.symm
      simp only [h, h', ite_false]; exact hu₀
  · simp only [orientationFromBool_dirMult]
    by_cases h : (i, j) ∈ flippedUpperSet b ∨ (j, i) ∈ flippedUpperSet b
    · simp only [h, h.symm, ite_true]; exact (hg₀.2 i j).symm
    · have h' : ¬ ((j, i) ∈ flippedUpperSet b ∨ (i, j) ∈ flippedUpperSet b) := fun c ↦ h c.symm
      simp only [h, h', ite_false]; exact hg₀.2 i j

/-- **Binary Hypercube Parametrization of Pure Orientations**: fixing a reference orientation
`g₀ ∈ orientationsOf G` induces a bijection `{0, 1}^E ≃ A(G)` sending `b` to `g_b`. -/
def orientationFlipEquiv {n : ℕ} (G : UndirectedMultigraph n) (g₀ : OrientedMultigraph n)
    (hg₀ : g₀ ∈ orientationsOf G) :
    (upperEdgeFinset G → Bool) ≃ {g : OrientedMultigraph n // g ∈ orientationsOf G} where
  toFun b := ⟨orientationFromBool G g₀ b, orientationFromBool_mem hg₀ b⟩
  invFun g := fun e ↦ decide (g.1.dirMult e.1.1 e.1.2 ≠ g₀.dirMult e.1.1 e.1.2)
  left_inv b := by
    funext ⟨⟨u, v⟩, he⟩
    have hm : 0 < G.mult u v := ((mem_upperEdgeFinset G (u, v)).mp he).2
    have hlt : u < v := ((mem_upperEdgeFinset G (u, v)).mp he).1
    have hnot_ji : (v, u) ∉ flippedUpperSet b := by
      rw [mem_flippedUpperSet]; rintro ⟨hvu, _⟩
      exact lt_asymm hlt ((mem_upperEdgeFinset G (v, u)).mp hvu).1
    rw [mem_orientationsOf_iff, OrientedMultigraph.isOrientationOf_iff] at hg₀
    have hu₀ : g₀.dirMult u v + g₀.dirMult v u = G.mult u v := by
      rw [← OrientedMultigraph.underlying_mult, hg₀.1]
    have hne₀ : g₀.dirMult v u ≠ g₀.dirMult u v := by rcases hg₀.2 u v with h0 | h0 <;> omega
    simp only [orientationFromBool_dirMult, hnot_ji, or_false, mem_flippedUpperSet]
    cases hb : b ⟨(u, v), he⟩
    · have hno : ¬ ∃ hp : (u, v) ∈ upperEdgeFinset G, b ⟨(u, v), hp⟩ = true := by
        rintro ⟨_, hbt⟩; exact Bool.false_ne_true (hb.symm.trans hbt)
      simp only [hno, ite_false]
      simp
    · have hyes : ∃ hp : (u, v) ∈ upperEdgeFinset G, b ⟨(u, v), hp⟩ = true := ⟨he, hb⟩
      simp only [hyes, ite_true]
      simp [hne₀]
  right_inv := fun ⟨g, hg⟩ ↦ by
    apply Subtype.ext; ext i j
    rw [mem_orientationsOf_iff, OrientedMultigraph.isOrientationOf_iff] at hg₀ hg
    have hu₀ : g₀.dirMult i j + g₀.dirMult j i = G.mult i j := by
      rw [← OrientedMultigraph.underlying_mult, hg₀.1]
    have hu : g.dirMult i j + g.dirMult j i = G.mult i j := by
      rw [← OrientedMultigraph.underlying_mult, hg.1]
    simp only [orientationFromBool_dirMult, mem_flippedUpperSet, decide_eq_true_eq]
    by_cases hm : G.mult i j = 0
    · have h1 : ¬ ∃ hp : (i, j) ∈ upperEdgeFinset G, g.dirMult i j ≠ g₀.dirMult i j := by
        rintro ⟨hp, _⟩; have := (mem_upperEdgeFinset G (i, j)).mp hp; dsimp at this; omega
      have h2 : ¬ ∃ hp : (j, i) ∈ upperEdgeFinset G, g.dirMult j i ≠ g₀.dirMult j i := by
        rintro ⟨hp, _⟩; have := (mem_upperEdgeFinset G (j, i)).mp hp; dsimp at this
        rw [G.symm] at hm; omega
      simp only [h1, h2, or_self, ite_false]; omega
    · have hne : i ≠ j := fun heq ↦ hm (heq ▸ G.loopless i)
      rcases lt_or_gt_of_ne hne with hij | hji
      · have hp : (i, j) ∈ upperEdgeFinset G :=
          (mem_upperEdgeFinset G (i, j)).mpr ⟨hij, Nat.pos_of_ne_zero hm⟩
        have hnot2 : ¬ ∃ hq : (j, i) ∈ upperEdgeFinset G, g.dirMult j i ≠ g₀.dirMult j i := by
          rintro ⟨hq, _⟩; exact lt_asymm hij ((mem_upperEdgeFinset G (j, i)).mp hq).1
        simp only [hnot2, or_false]
        by_cases hdiff : g.dirMult i j ≠ g₀.dirMult i j
        · have hyes : ∃ hp' : (i, j) ∈ upperEdgeFinset G, g.dirMult i j ≠ g₀.dirMult i j :=
            ⟨hp, hdiff⟩
          simp only [hyes, ite_true]
          rcases hg₀.2 i j with h0 | h0 <;> rcases hg.2 i j with h1 | h1 <;> omega
        · push Not at hdiff
          have hno : ¬ ∃ hp' : (i, j) ∈ upperEdgeFinset G, g.dirMult i j ≠ g₀.dirMult i j :=
            fun ⟨_, hd⟩ ↦ hd hdiff
          simp only [hno, ite_false]
          exact hdiff.symm
      · have hp : (j, i) ∈ upperEdgeFinset G := by
          rw [G.symm] at hm
          exact (mem_upperEdgeFinset G (j, i)).mpr ⟨hji, Nat.pos_of_ne_zero hm⟩
        have hnot1 : ¬ ∃ hq : (i, j) ∈ upperEdgeFinset G, g.dirMult i j ≠ g₀.dirMult i j := by
          rintro ⟨hq, _⟩; exact lt_asymm hji ((mem_upperEdgeFinset G (i, j)).mp hq).1
        simp only [hnot1, false_or]
        by_cases hdiff : g.dirMult j i ≠ g₀.dirMult j i
        · have hyes : ∃ hp' : (j, i) ∈ upperEdgeFinset G, g.dirMult j i ≠ g₀.dirMult j i :=
            ⟨hp, hdiff⟩
          simp only [hyes, ite_true]
          rcases hg₀.2 i j with h0 | h0 <;> rcases hg.2 i j with h1 | h1 <;> omega
        · push Not at hdiff
          have hno : ¬ ∃ hp' : (j, i) ∈ upperEdgeFinset G, g.dirMult j i ≠ g₀.dirMult j i :=
            fun ⟨_, hd⟩ ↦ hd hdiff
          simp only [hno, ite_false]
          omega

private lemma orientationFlipEquiv_coe {n : ℕ} (G : UndirectedMultigraph n)
    (g₀ : OrientedMultigraph n) (hg₀ : g₀ ∈ orientationsOf G) (b : upperEdgeFinset G → Bool) :
    (orientationFlipEquiv G g₀ hg₀ b).1 = orientationFromBool G g₀ b :=
  rfl

/-- Directed multiplicity of `(orientationFlipEquiv G g₀ hg₀ b).1`. -/
@[simp]
lemma orientationFlipEquiv_dirMult {n : ℕ} (G : UndirectedMultigraph n)
    (g₀ : OrientedMultigraph n) (hg₀ : g₀ ∈ orientationsOf G)
    (b : upperEdgeFinset G → Bool) (i j : Fin n) :
    (orientationFlipEquiv G g₀ hg₀ b).1.dirMult i j =
      if (∃ hp : (i, j) ∈ upperEdgeFinset G, b ⟨(i, j), hp⟩ = true) ∨
          (∃ hp : (j, i) ∈ upperEdgeFinset G, b ⟨(j, i), hp⟩ = true)
      then g₀.dirMult j i else g₀.dirMult i j := by
  simp [orientationFlipEquiv_coe]

/-- At the all-`false` vector `0`, `orientationFlipEquiv` returns `g₀`. -/
@[simp]
theorem orientationFlipEquiv_false {n : ℕ} (G : UndirectedMultigraph n)
    (g₀ : OrientedMultigraph n) (hg₀ : g₀ ∈ orientationsOf G) :
    (orientationFlipEquiv G g₀ hg₀ (fun _ ↦ false)).1 = g₀ := by
  ext i j; simp

/-- Toggling coordinate `e` in `b` (`b ⊕ ε_e`) reverses edge `e` via `flipEdge`. -/
theorem orientationFlipEquiv_toggle {n : ℕ} (G : UndirectedMultigraph n)
    (g₀ : OrientedMultigraph n) (hg₀ : g₀ ∈ orientationsOf G)
    (b : upperEdgeFinset G → Bool) (e : upperEdgeFinset G) :
    (orientationFlipEquiv G g₀ hg₀ (Function.update b e (!b e))).1 =
      flipEdge (orientationFlipEquiv G g₀ hg₀ b).1 e.1.1 e.1.2 := by
  classical
  ext i j
  rcases e with ⟨⟨u, v⟩, he⟩
  have huv : u < v := ((mem_upperEdgeFinset G (u, v)).mp he).1
  simp only [orientationFlipEquiv_dirMult, flipEdge_dirMult]
  by_cases hpair : (i = u ∧ j = v) ∨ (i = v ∧ j = u)
  · simp only [hpair, ite_true]
    have hnot_vu : ∀ c : upperEdgeFinset G → Bool,
        ¬ ∃ hp : (v, u) ∈ upperEdgeFinset G, c ⟨(v, u), hp⟩ = true := by
      rintro _ ⟨hp, _⟩; exact lt_asymm huv ((mem_upperEdgeFinset G (v, u)).mp hp).1
    have h_uv_true : ∀ c : upperEdgeFinset G → Bool,
        c ⟨(u, v), he⟩ = true → ∃ hp : (u, v) ∈ upperEdgeFinset G, c ⟨(u, v), hp⟩ = true :=
      fun c hc ↦ ⟨he, hc⟩
    have h_uv_false : ∀ c : upperEdgeFinset G → Bool,
        c ⟨(u, v), he⟩ = false →
        ¬ ∃ hp : (u, v) ∈ upperEdgeFinset G, c ⟨(u, v), hp⟩ = true :=
      fun c hc ⟨_, h⟩ ↦ Bool.false_ne_true (hc.symm.trans h)
    rcases hpair with ⟨hi, hj⟩ | ⟨hi, hj⟩
    · rw [hi, hj]
      cases hb : b ⟨(u, v), he⟩
      · have h1 : (∃ hp : (u, v) ∈ upperEdgeFinset G,
            Function.update b ⟨(u, v), he⟩ (!b ⟨(u, v), he⟩) ⟨(u, v), hp⟩ = true) ∨
            (∃ hp : (v, u) ∈ upperEdgeFinset G,
            Function.update b ⟨(u, v), he⟩ (!b ⟨(u, v), he⟩) ⟨(v, u), hp⟩ = true) :=
          Or.inl (h_uv_true _ (by simp [hb]))
        have h2 : ¬ ((∃ hp : (v, u) ∈ upperEdgeFinset G, b ⟨(v, u), hp⟩ = true) ∨
            (∃ hp : (u, v) ∈ upperEdgeFinset G, b ⟨(u, v), hp⟩ = true)) :=
          not_or.mpr ⟨hnot_vu b, h_uv_false b hb⟩
        rw [hb] at h1
        simp only [h1, h2, ite_true, ite_false]
      · have h1 : ¬ ((∃ hp : (u, v) ∈ upperEdgeFinset G,
            Function.update b ⟨(u, v), he⟩ (!b ⟨(u, v), he⟩) ⟨(u, v), hp⟩ = true) ∨
            (∃ hp : (v, u) ∈ upperEdgeFinset G,
            Function.update b ⟨(u, v), he⟩ (!b ⟨(u, v), he⟩) ⟨(v, u), hp⟩ = true)) :=
          not_or.mpr ⟨h_uv_false _ (by simp [hb]), hnot_vu _⟩
        have h2 : (∃ hp : (v, u) ∈ upperEdgeFinset G, b ⟨(v, u), hp⟩ = true) ∨
            (∃ hp : (u, v) ∈ upperEdgeFinset G, b ⟨(u, v), hp⟩ = true) :=
          Or.inr (h_uv_true b hb)
        rw [hb] at h1
        simp only [h1, h2, ite_true, ite_false]
    · rw [hi, hj]
      cases hb : b ⟨(u, v), he⟩
      · have h1 : (∃ hp : (v, u) ∈ upperEdgeFinset G,
            Function.update b ⟨(u, v), he⟩ (!b ⟨(u, v), he⟩) ⟨(v, u), hp⟩ = true) ∨
            (∃ hp : (u, v) ∈ upperEdgeFinset G,
            Function.update b ⟨(u, v), he⟩ (!b ⟨(u, v), he⟩) ⟨(u, v), hp⟩ = true) :=
          Or.inr (h_uv_true _ (by simp [hb]))
        have h2 : ¬ ((∃ hp : (u, v) ∈ upperEdgeFinset G, b ⟨(u, v), hp⟩ = true) ∨
            (∃ hp : (v, u) ∈ upperEdgeFinset G, b ⟨(v, u), hp⟩ = true)) :=
          not_or.mpr ⟨h_uv_false b hb, hnot_vu b⟩
        rw [hb] at h1
        simp only [h1, h2, ite_true, ite_false]
      · have h1 : ¬ ((∃ hp : (v, u) ∈ upperEdgeFinset G,
            Function.update b ⟨(u, v), he⟩ (!b ⟨(u, v), he⟩) ⟨(v, u), hp⟩ = true) ∨
            (∃ hp : (u, v) ∈ upperEdgeFinset G,
            Function.update b ⟨(u, v), he⟩ (!b ⟨(u, v), he⟩) ⟨(u, v), hp⟩ = true)) :=
          not_or.mpr ⟨hnot_vu _, h_uv_false _ (by simp [hb])⟩
        have h2 : (∃ hp : (u, v) ∈ upperEdgeFinset G, b ⟨(u, v), hp⟩ = true) ∨
            (∃ hp : (v, u) ∈ upperEdgeFinset G, b ⟨(v, u), hp⟩ = true) :=
          Or.inl (h_uv_true b hb)
        rw [hb] at h1
        simp only [h1, h2, ite_true, ite_false]
  · simp only [hpair, ite_false]
    have h1 : (∃ hp : (i, j) ∈ upperEdgeFinset G,
          Function.update b ⟨(u, v), he⟩ (!b ⟨(u, v), he⟩) ⟨(i, j), hp⟩ = true) ↔
        ∃ hp : (i, j) ∈ upperEdgeFinset G, b ⟨(i, j), hp⟩ = true :=
      exists_congr fun hp ↦ by
        rw [Function.update_of_ne fun hq ↦ hpair (Or.inl
          ⟨(Prod.mk.inj (Subtype.mk.inj hq)).1, (Prod.mk.inj (Subtype.mk.inj hq)).2⟩)]
    have h2 : (∃ hp : (j, i) ∈ upperEdgeFinset G,
          Function.update b ⟨(u, v), he⟩ (!b ⟨(u, v), he⟩) ⟨(j, i), hp⟩ = true) ↔
        ∃ hp : (j, i) ∈ upperEdgeFinset G, b ⟨(j, i), hp⟩ = true :=
      exists_congr fun hp ↦ by
        rw [Function.update_of_ne fun hq ↦ hpair (Or.inr
          ⟨(Prod.mk.inj (Subtype.mk.inj hq)).2, (Prod.mk.inj (Subtype.mk.inj hq)).1⟩)]
    simp only [h1, h2]

/-- On any simple undirected multigraph (`∀ i j, G.mult i j ≤ 1`), `flipCount g₀ g_b` equals the
Hamming weight `|b|` (`#{e | b e = true}`). -/
theorem flipCount_orientationFlipEquiv {n : ℕ} {G : UndirectedMultigraph n}
    (hSimple : ∀ i j, G.mult i j ≤ 1) {g₀ : OrientedMultigraph n} (hg₀ : g₀ ∈ orientationsOf G)
    (b : upperEdgeFinset G → Bool) :
    OrientedMultigraph.flipCount g₀ (orientationFlipEquiv G g₀ hg₀ b).1 =
      (Finset.univ.filter fun e : upperEdgeFinset G ↦ b e = true).card := by
  classical
  let gb := (orientationFlipEquiv G g₀ hg₀ b).1
  rw [mem_orientationsOf_iff, OrientedMultigraph.isOrientationOf_iff] at hg₀
  have hsum : OrientedMultigraph.flipCount g₀ gb =
      (Finset.univ.filter fun p : Fin n × Fin n ↦
        0 < g₀.dirMult p.1 p.2 ∧ 0 < gb.dirMult p.2 p.1).card := by
    rw [OrientedMultigraph.flipCount_def, ← Finset.sum_product', Finset.card_filter]
    change (∑ p ∈ (Finset.univ ×ˢ Finset.univ : Finset (Fin n × Fin n)),
        if 0 < g₀.dirMult p.1 p.2 then gb.dirMult p.2 p.1 else 0) = _
    rw [Finset.univ_product_univ]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rcases p with ⟨i, j⟩
    dsimp only
    have hu₀ : g₀.dirMult i j + g₀.dirMult j i = G.mult i j := by
      rw [← OrientedMultigraph.underlying_mult, hg₀.1]
    have hle := hSimple i j
    have hgb_le : gb.dirMult j i ≤ 1 := by
      dsimp only [gb]
      rw [orientationFlipEquiv_dirMult]
      split_ifs <;> omega
    split_ifs with h1 h2 h2'
    · omega
    · omega
    · exact absurd h2'.1 h1
    · rfl
  rw [hsum]
  symm
  refine Finset.card_bij (fun e _ ↦
    if 0 < g₀.dirMult e.1.1 e.1.2 then (e.1.1, e.1.2) else (e.1.2, e.1.1)) ?_ ?_ ?_
  · intro ⟨⟨u, v⟩, he⟩ hb_mem
    have hbe : b ⟨(u, v), he⟩ = true := (Finset.mem_filter.mp hb_mem).2
    have hm : 0 < G.mult u v := ((mem_upperEdgeFinset G (u, v)).mp he).2
    have hu₀ : g₀.dirMult u v + g₀.dirMult v u = G.mult u v := by
      rw [← OrientedMultigraph.underlying_mult, hg₀.1]
    have hyes : (∃ hp : (u, v) ∈ upperEdgeFinset G, b ⟨(u, v), hp⟩ = true) := ⟨he, hbe⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    split_ifs with h0
    · refine ⟨h0, ?_⟩
      dsimp only [gb]; rw [orientationFlipEquiv_dirMult]
      simp only [hyes, or_true, ite_true]; exact h0
    · have h0' : 0 < g₀.dirMult v u := by omega
      refine ⟨h0', ?_⟩
      dsimp only [gb]; rw [orientationFlipEquiv_dirMult]
      simp only [hyes, true_or, ite_true]; exact h0'
  · intro ⟨⟨u₁, v₁⟩, he₁⟩ _ ⟨⟨u₂, v₂⟩, he₂⟩ _ heq
    have hlt₁ : u₁ < v₁ := ((mem_upperEdgeFinset G (u₁, v₁)).mp he₁).1
    have hlt₂ : u₂ < v₂ := ((mem_upperEdgeFinset G (u₂, v₂)).mp he₂).1
    apply Subtype.ext; apply Prod.ext
    · split_ifs at heq with c1 c2 c2 <;>
        obtain ⟨h1, h2⟩ := Prod.mk.inj heq <;> subst h1 h2
      · rfl
      · exact (lt_asymm hlt₁ hlt₂).elim
      · exact (lt_asymm hlt₁ hlt₂).elim
      · rfl
    · split_ifs at heq with c1 c2 c2 <;>
        obtain ⟨h1, h2⟩ := Prod.mk.inj heq <;> subst h1 h2
      · rfl
      · exact (lt_asymm hlt₁ hlt₂).elim
      · exact (lt_asymm hlt₁ hlt₂).elim
      · rfl
  · intro ⟨i, j⟩ hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    have hu₀ : g₀.dirMult i j + g₀.dirMult j i = G.mult i j := by
      rw [← OrientedMultigraph.underlying_mult, hg₀.1]
    have hj0 : g₀.dirMult j i = 0 := by rcases hg₀.2 i j with h | h <;> omega
    have hne : i ≠ j := fun h ↦ by subst h; simp [g₀.loopless] at hp
    have hgb_pos := hp.2
    dsimp only [gb] at hgb_pos
    rw [orientationFlipEquiv_dirMult] at hgb_pos
    have hflipped : (∃ hq : (j, i) ∈ upperEdgeFinset G, b ⟨(j, i), hq⟩ = true) ∨
        ∃ hq : (i, j) ∈ upperEdgeFinset G, b ⟨(i, j), hq⟩ = true := by
      by_contra hnot
      simp only [hnot, ite_false] at hgb_pos
      omega
    rcases hflipped with ⟨hq, hbq⟩ | ⟨hq, hbq⟩
    · refine ⟨⟨(j, i), hq⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbq⟩, ?_⟩
      simp [hj0]
    · refine ⟨⟨(i, j), hq⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbq⟩, ?_⟩
      simp [hp.1]

/-- **Homogeneous 1D Contraction-Kernel Lemma**: on a simple undirected multigraph `G`, any function
`h : OrientedMultigraph n → ℝ` satisfying `h g + h (flipEdge g u v) = 0` on every edge of `G` has
the unique 1D form `h g = (-1)^{s(g₀, g)} h g₀`. -/
theorem homogeneous_contraction_kernel {n : ℕ} {G : UndirectedMultigraph n}
    (hSimple : ∀ i j, G.mult i j ≤ 1) {g₀ : OrientedMultigraph n} (hg₀ : g₀ ∈ orientationsOf G)
    {h : OrientedMultigraph n → ℝ}
    (hhom : ∀ g ∈ orientationsOf G, ∀ p ∈ upperEdgeFinset G, h g + h (flipEdge g p.1 p.2) = 0) :
    ∀ g ∈ orientationsOf G, h g = (-1 : ℝ) ^ OrientedMultigraph.flipCount g₀ g * h g₀ := by
  classical
  have hbool : ∀ (S : Finset (upperEdgeFinset G)) (b : upperEdgeFinset G → Bool),
      Finset.univ.filter (fun e ↦ b e = true) = S →
      h (orientationFlipEquiv G g₀ hg₀ b).1 = (-1 : ℝ) ^ S.card * h g₀ := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro b hb
      have hb0 : b = fun _ ↦ false := by
        funext e
        cases hbe : b e
        · rfl
        · exact absurd (hb ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ e, hbe⟩)
            (Finset.notMem_empty e)
      subst hb0; simp
    | @insert e S heS ih =>
      intro b hb
      let b' : upperEdgeFinset G → Bool := Function.update b e false
      have hb'S : Finset.univ.filter (fun x ↦ b' x = true) = S := by
        ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, b']
        by_cases hxe : x = e
        · subst hxe; simp [heS]
        · rw [Function.update_of_ne hxe]
          have hx_iff : (b x = true) ↔ x ∈ insert e S := by rw [← hb]; simp
          rw [hx_iff, Finset.mem_insert]; simp [hxe]
      have hbe : b e = true := by
        have := hb ▸ Finset.mem_insert_self e S
        simpa using this
      have hbtog : b = Function.update b' e (!b' e) := by
        funext x; by_cases hxe : x = e
        · subst hxe; simp [b', hbe]
        · simp [b', Function.update_of_ne hxe]
      have htog : (orientationFlipEquiv G g₀ hg₀ b).1 =
          flipEdge (orientationFlipEquiv G g₀ hg₀ b').1 e.1.1 e.1.2 := by
        conv_lhs => rw [hbtog]
        exact orientationFlipEquiv_toggle G g₀ hg₀ b' e
      have hstep := hhom (orientationFlipEquiv G g₀ hg₀ b').1
        (orientationFlipEquiv G g₀ hg₀ b').2 e.1 e.2
      have ih_b' := ih b' hb'S
      rw [htog, Finset.card_insert_of_notMem heS, pow_add, pow_one]
      linarith
  intro g hg
  let b := (orientationFlipEquiv G g₀ hg₀).symm ⟨g, hg⟩
  have hgb : (orientationFlipEquiv G g₀ hg₀ b).1 = g :=
    congr_arg Subtype.val ((orientationFlipEquiv G g₀ hg₀).apply_symm_apply ⟨g, hg⟩)
  have hcard := flipCount_orientationFlipEquiv hSimple hg₀ b
  have hb_eq := hbool (Finset.univ.filter fun e ↦ b e = true) b rfl
  rw [← hcard, hgb] at hb_eq
  exact hb_eq

/-- **Fixed-Tree Contraction and Magic-Identity Uniqueness Theorem**: on any simple undirected
multigraph `G`, two orientation functions `ω, ω'` sharing the same single-edge contraction sums and
both satisfying the linear-extension magic identity coincide on all `g ∈ orientationsOf G`. -/
theorem fixed_tree_murua_unique {n : ℕ} {G : UndirectedMultigraph n}
    (hSimple : ∀ i j, G.mult i j ≤ 1) {g₀ : OrientedMultigraph n} (hg₀ : g₀ ∈ orientationsOf G)
    {ω ω' : OrientedMultigraph n → ℝ}
    (hcontr : ∀ g ∈ orientationsOf G, ∀ p ∈ upperEdgeFinset G,
      ω g + ω (flipEdge g p.1 p.2) = ω' g + ω' (flipEdge g p.1 p.2))
    (hmagic : ∑ g ∈ orientationsOf G,
      (-1 : ℝ) ^ OrientedMultigraph.flipCount g₀ g *
        ((linearExtensionFinset g).card : ℝ) * ω g = 0)
    (hmagic' : ∑ g ∈ orientationsOf G,
      (-1 : ℝ) ^ OrientedMultigraph.flipCount g₀ g *
        ((linearExtensionFinset g).card : ℝ) * ω' g = 0) :
    ∀ g ∈ orientationsOf G, ω g = ω' g := by
  let h : OrientedMultigraph n → ℝ := fun g ↦ ω g - ω' g
  have hhom : ∀ g ∈ orientationsOf G, ∀ p ∈ upperEdgeFinset G,
      h g + h (flipEdge g p.1 p.2) = 0 := fun g hg p hp ↦ by
    have hc := hcontr g hg p hp; dsimp [h]; linarith
  have hmode := homogeneous_contraction_kernel hSimple hg₀ hhom
  have hdiff_magic : ∑ g ∈ orientationsOf G,
      (-1 : ℝ) ^ OrientedMultigraph.flipCount g₀ g *
        ((linearExtensionFinset g).card : ℝ) * h g = 0 := by
    have hsub_eq : (∑ g ∈ orientationsOf G,
        (-1 : ℝ) ^ OrientedMultigraph.flipCount g₀ g *
          ((linearExtensionFinset g).card : ℝ) * h g) =
      (∑ g ∈ orientationsOf G,
        (-1 : ℝ) ^ OrientedMultigraph.flipCount g₀ g *
          ((linearExtensionFinset g).card : ℝ) * ω g) -
      (∑ g ∈ orientationsOf G,
        (-1 : ℝ) ^ OrientedMultigraph.flipCount g₀ g *
          ((linearExtensionFinset g).card : ℝ) * ω' g) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun g _ ↦ by dsimp [h]; ring
    rw [hsub_eq, hmagic, hmagic', sub_self]
  have hsum_eq : (∑ g ∈ orientationsOf G,
      (-1 : ℝ) ^ OrientedMultigraph.flipCount g₀ g *
        ((linearExtensionFinset g).card : ℝ) * h g) =
      h g₀ * (n.factorial : ℝ) := by
    have hcongr : (∑ g ∈ orientationsOf G,
        (-1 : ℝ) ^ OrientedMultigraph.flipCount g₀ g *
          ((linearExtensionFinset g).card : ℝ) * h g) =
        ∑ g ∈ orientationsOf G, h g₀ * ((linearExtensionFinset g).card : ℝ) := by
      refine Finset.sum_congr rfl fun g hg ↦ ?_
      rw [hmode g hg]
      have hsq : (-1 : ℝ) ^ OrientedMultigraph.flipCount g₀ g *
          (-1 : ℝ) ^ OrientedMultigraph.flipCount g₀ g = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]; norm_num
      calc
        (-1 : ℝ) ^ OrientedMultigraph.flipCount g₀ g *
            ((linearExtensionFinset g).card : ℝ) *
            ((-1 : ℝ) ^ OrientedMultigraph.flipCount g₀ g * h g₀)
          = ((-1 : ℝ) ^ OrientedMultigraph.flipCount g₀ g *
              (-1 : ℝ) ^ OrientedMultigraph.flipCount g₀ g) *
              (h g₀ * ((linearExtensionFinset g).card : ℝ)) := by ring
        _ = h g₀ * ((linearExtensionFinset g).card : ℝ) := by rw [hsq, one_mul]
    rw [hcongr, ← Finset.mul_sum]
    have hfact : (∑ g ∈ orientationsOf G, ((linearExtensionFinset g).card : ℝ)) =
        (n.factorial : ℝ) := by exact_mod_cast sum_card_linearExtensionFinset G
    rw [hfact]
  rw [hsum_eq] at hdiff_magic
  have hfact_ne : (n.factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.factorial_pos n))
  have hg₀_zero : h g₀ = 0 := (mul_eq_zero.mp hdiff_magic).resolve_right hfact_ne
  intro g hg
  have hgz : h g = 0 := by rw [hmode g hg, hg₀_zero, mul_zero]
  dsimp [h] at hgz; linarith

/-- Axiomatic characterization of a tree-level Murua coefficient family
`ω : ∀ {n : ℕ}, OrientedMultigraph n → ℝ`:
(1) `ω = 1` on the single-vertex graph (`n = 1`),
(2) single-edge contraction `ω(g) + ω(flipEdge g u v) = ω(g / {u, v})` on simple trees, and
(3) the linear-extension magic identity `∑_{g ∈ A(G)} (-1)^{s(g₀, g)} φ(g) ω(g) = 0` for `n ≥ 2`. -/
def IsTreeMuruaSystem (ω : ∀ {n : ℕ}, OrientedMultigraph n → ℝ) : Prop :=
  (∀ g : OrientedMultigraph 1, ω g = 1) ∧
  (∀ {n : ℕ} {G : UndirectedMultigraph (n + 1)},
    G.toSimpleGraph.IsTree → (∀ i j, G.mult i j ≤ 1) →
    ∀ {g : OrientedMultigraph (n + 1)}, g ∈ orientationsOf G →
    ∀ {u v : Fin (n + 1)} (huv : u < v), G.mult u v = 1 →
    ω g + ω (flipEdge g u v) = ω (contractEdge g u v huv)) ∧
  (∀ {n : ℕ}, 2 ≤ n → ∀ {G : UndirectedMultigraph n},
    G.toSimpleGraph.IsTree → (∀ i j, G.mult i j ≤ 1) →
    ∀ {g₀ : OrientedMultigraph n}, g₀ ∈ orientationsOf G →
    ∑ g ∈ orientationsOf G,
      (-1 : ℝ) ^ OrientedMultigraph.flipCount g₀ g *
        ((linearExtensionFinset g).card : ℝ) * ω g = 0)

/-- Unfolding characterization of `IsTreeMuruaSystem`. -/
lemma isTreeMuruaSystem_def (ω : ∀ {n : ℕ}, OrientedMultigraph n → ℝ) :
    IsTreeMuruaSystem ω =
      ((∀ g : OrientedMultigraph 1, ω g = 1) ∧
      (∀ {n : ℕ} {G : UndirectedMultigraph (n + 1)},
        G.toSimpleGraph.IsTree → (∀ i j, G.mult i j ≤ 1) →
        ∀ {g : OrientedMultigraph (n + 1)}, g ∈ orientationsOf G →
        ∀ {u v : Fin (n + 1)} (huv : u < v), G.mult u v = 1 →
        ω g + ω (flipEdge g u v) = ω (contractEdge g u v huv)) ∧
      (∀ {n : ℕ}, 2 ≤ n → ∀ {G : UndirectedMultigraph n},
        G.toSimpleGraph.IsTree → (∀ i j, G.mult i j ≤ 1) →
        ∀ {g₀ : OrientedMultigraph n}, g₀ ∈ orientationsOf G →
        ∑ g ∈ orientationsOf G,
          (-1 : ℝ) ^ OrientedMultigraph.flipCount g₀ g *
            ((linearExtensionFinset g).card : ℝ) * ω g = 0)) := by
  rfl

/-- Characterization of `IsTreeMuruaSystem`. -/
@[simp]
lemma isTreeMuruaSystem_iff (ω : ∀ {n : ℕ}, OrientedMultigraph n → ℝ) :
    IsTreeMuruaSystem ω ↔
      (∀ g : OrientedMultigraph 1, ω g = 1) ∧
      (∀ {n : ℕ} {G : UndirectedMultigraph (n + 1)},
        G.toSimpleGraph.IsTree → (∀ i j, G.mult i j ≤ 1) →
        ∀ {g : OrientedMultigraph (n + 1)}, g ∈ orientationsOf G →
        ∀ {u v : Fin (n + 1)} (huv : u < v), G.mult u v = 1 →
        ω g + ω (flipEdge g u v) = ω (contractEdge g u v huv)) ∧
      (∀ {n : ℕ}, 2 ≤ n → ∀ {G : UndirectedMultigraph n},
        G.toSimpleGraph.IsTree → (∀ i j, G.mult i j ≤ 1) →
        ∀ {g₀ : OrientedMultigraph n}, g₀ ∈ orientationsOf G →
        ∑ g ∈ orientationsOf G,
          (-1 : ℝ) ^ OrientedMultigraph.flipCount g₀ g *
            ((linearExtensionFinset g).card : ℝ) * ω g = 0) := by
  rfl

/-- **Global Recursive Tree Bootstrap Uniqueness Theorem**: the single-vertex normalization, edge
contraction rule, and linear-extension magic identity uniquely fix all tree-level Murua
coefficients (`ω g = ω' g` for every pure orientation `g` of every simple undirected tree `G`). -/
theorem treeMurua_unique {ω ω' : ∀ {n : ℕ}, OrientedMultigraph n → ℝ}
    (hω : IsTreeMuruaSystem ω) (hω' : IsTreeMuruaSystem ω') :
    ∀ {n : ℕ} {G : UndirectedMultigraph n},
      G.toSimpleGraph.IsTree → (∀ i j, G.mult i j ≤ 1) →
      ∀ {g : OrientedMultigraph n}, g ∈ orientationsOf G → ω g = ω' g := by
  rw [isTreeMuruaSystem_iff] at hω hω'
  intro n
  induction n with
  | zero =>
    intro G hTree _ _ _
    exact Fin.elim0 hTree.connected.nonempty.some
  | succ m ih =>
    cases m with
    | zero =>
      intro _ _ _ g _
      rw [hω.1 g, hω'.1 g]
    | succ k =>
      intro G hTree hSimple g₀ hg₀
      refine fixed_tree_murua_unique hSimple hg₀ (fun g hg p hp ↦ ?_)
        (hω.2.2 (by omega) hTree hSimple hg₀)
        (hω'.2.2 (by omega) hTree hSimple hg₀) g₀ hg₀
      have hp_mem := (mem_upperEdgeFinset G p).mp hp
      have hm1 : G.mult p.1 p.2 = 1 := by have := hSimple p.1 p.2; omega
      have hg_under : g.underlying = G :=
        ((OrientedMultigraph.isOrientationOf_iff g G).mp ((mem_orientationsOf_iff).mp hg)).1
      have hTree_c := isTree_contractEdge hg_under hTree hp_mem.1 hp_mem.2
      have hpure_c := contractEdge_isPureOrientation_and_simple hg hTree hSimple hp_mem.1 hp_mem.2
      have hmem_c : contractEdge g p.1 p.2 hp_mem.1 ∈
          orientationsOf (contractEdge g p.1 p.2 hp_mem.1).underlying := by
        rw [mem_orientationsOf_iff, OrientedMultigraph.isOrientationOf_iff]
        exact ⟨rfl, (OrientedMultigraph.isPureOrientation_iff _).mp hpure_c.1⟩
      rw [hω.2.1 hTree hSimple hg hp_mem.1 hm1, hω'.2.1 hTree hSimple hg hp_mem.1 hm1]
      exact ih hTree_c hpure_c.2 hmem_c

private lemma flipCount_reverseOrientation {n : ℕ} (g₀ g : OrientedMultigraph n) :
    OrientedMultigraph.flipCount (reverseOrientation g₀) (reverseOrientation g) =
      OrientedMultigraph.flipCount g₀ g := by
  rw [OrientedMultigraph.flipCount_def, OrientedMultigraph.flipCount_def]
  simp only [reverseOrientation_dirMult]
  exact Finset.sum_comm

/-- **Global Reversal Invariance of Tree Murua Coefficients**: any `IsTreeMuruaSystem` is invariant
under reversing all arrows of an oriented tree (`ω(g^rev) = ω(g)`). -/
theorem treeMurua_reverseOrientation {ω : ∀ {n : ℕ}, OrientedMultigraph n → ℝ}
    (hω : IsTreeMuruaSystem ω) {n : ℕ} {G : UndirectedMultigraph n}
    (hTree : G.toSimpleGraph.IsTree) (hSimple : ∀ i j, G.mult i j ≤ 1)
    {g : OrientedMultigraph n} (hg : g ∈ orientationsOf G) :
    ω (reverseOrientation g) = ω g := by
  let ωRev : ∀ {m : ℕ}, OrientedMultigraph m → ℝ := fun h ↦ ω (reverseOrientation h)
  have hRev : IsTreeMuruaSystem ωRev := by
    rw [isTreeMuruaSystem_iff] at hω ⊢
    refine ⟨fun h ↦ hω.1 (reverseOrientation h), ?_, ?_⟩
    · intro m H hHTree hHSimple h hh u v huv hm1
      dsimp [ωRev]
      rw [reverseOrientation_flipEdge, reverseOrientation_contractEdge]
      exact hω.2.1 hHTree hHSimple (reverseOrientation_mem_orientationsOf hh) huv hm1
    · intro m hm2 H hHTree hHSimple g₀ hg₀
      dsimp [ωRev]
      have hbij : (∑ h ∈ orientationsOf H,
          (-1 : ℝ) ^ OrientedMultigraph.flipCount g₀ h *
            ((linearExtensionFinset h).card : ℝ) * ω (reverseOrientation h)) =
          ∑ h' ∈ orientationsOf H,
            (-1 : ℝ) ^ OrientedMultigraph.flipCount (reverseOrientation g₀) h' *
              ((linearExtensionFinset h').card : ℝ) * ω h' := by
        refine Finset.sum_bij (fun h _ ↦ reverseOrientation h)
          (fun h hh ↦ reverseOrientation_mem_orientationsOf hh) ?_ ?_ ?_
        · intro h₁ _ h₂ _ heq
          calc
            h₁ = reverseOrientation (reverseOrientation h₁) :=
              (reverseOrientation_involutive h₁).symm
            _ = reverseOrientation (reverseOrientation h₂) := by rw [heq]
            _ = h₂ := reverseOrientation_involutive h₂
        · intro h' hh'
          exact ⟨reverseOrientation h', reverseOrientation_mem_orientationsOf hh',
            reverseOrientation_involutive h'⟩
        · intro h _
          rw [flipCount_reverseOrientation, card_linearExtensionFinset_reverseOrientation]
      rw [hbij]
      exact hω.2.2 hm2 hHTree hHSimple (reverseOrientation_mem_orientationsOf hg₀)
  exact treeMurua_unique hRev hω hTree hSimple hg

/-! ### Worked 2-vertex and 3-vertex tree bootstrap evaluations -/

/-- The underlying simple graph of the `(n + 1)`-vertex chain `(directedChain n).underlying` is a
tree. -/
theorem isTree_undirectedChain (n : ℕ) :
    (directedChain n).underlying.toSimpleGraph.IsTree := by
  classical
  let H := (directedChain n).underlying.toSimpleGraph
  rw [SimpleGraph.isTree_iff_connected_and_card]
  have hreach : ∀ k : ℕ, (hk : k < n + 1) → H.Reachable 0 ⟨k, hk⟩ := by
    intro k; induction k with
    | zero => intro _; exact SimpleGraph.Reachable.refl 0
    | succ m ihm =>
      intro hm; refine (ihm (by omega)).trans (SimpleGraph.Adj.reachable ?_)
      rw [UndirectedMultigraph.toSimpleGraph_adj]
      simp [OrientedMultigraph.underlying_mult, directedChain_dirMult]
  refine ⟨⟨fun a b ↦ (hreach a.1 a.2).symm.trans (hreach b.1 b.2)⟩, ?_⟩
  have hcard : H.edgeFinset.card = n := by
    suffices h : H.edgeFinset.card = (Finset.univ : Finset (Fin n)).card by simpa using h
    symm
    refine Finset.card_bij (fun (k : Fin n) _ ↦ s(k.castSucc, k.succ)) ?_ ?_ ?_
    · intro k _
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
        UndirectedMultigraph.toSimpleGraph_adj]
      simp [OrientedMultigraph.underlying_mult, directedChain_dirMult]
    · intro k₁ _ k₂ _ heq
      rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, h2⟩
      · exact Fin.castSucc_injective n h1
      · have h1v := congr_arg Fin.val h1
        have h2v := congr_arg Fin.val h2
        simp at h1v h2v
        omega
    · intro e he
      induction e using Sym2.ind with
      | _ x y =>
        have hadj : 0 < (directedChain n).underlying.mult x y :=
          (UndirectedMultigraph.toSimpleGraph_adj _ x y).mp (SimpleGraph.mem_edgeFinset.mp he)
        simp only [OrientedMultigraph.underlying_mult, directedChain_dirMult] at hadj
        by_cases hxy : (x : ℕ) + 1 = (y : ℕ)
        · refine ⟨⟨x.1, by have := y.isLt; omega⟩, Finset.mem_univ _, ?_⟩
          have hx : (⟨x.1, by have := y.isLt; omega⟩ : Fin n).castSucc = x := by ext; rfl
          have hy : (⟨x.1, by have := y.isLt; omega⟩ : Fin n).succ = y := by ext; simp [hxy]
          rw [hx, hy]
        · have hyx : (y : ℕ) + 1 = (x : ℕ) := by by_contra hnot; simp [hxy, hnot] at hadj
          refine ⟨⟨y.1, by have := x.isLt; omega⟩, Finset.mem_univ _, ?_⟩
          have hy : (⟨y.1, by have := x.isLt; omega⟩ : Fin n).castSucc = y := by ext; rfl
          have hx : (⟨y.1, by have := x.isLt; omega⟩ : Fin n).succ = x := by ext; simp [hyx]
          rw [hy, hx]; exact Sym2.eq_swap
  rw [Nat.card_eq_fintype_card, SimpleGraph.card_edgeSet, Nat.card_eq_fintype_card,
    Fintype.card_fin, hcard]

private lemma simple_undirectedChain (n : ℕ) (i j : Fin (n + 1)) :
    (directedChain n).underlying.mult i j ≤ 1 := by
  simp only [OrientedMultigraph.underlying_mult, directedChain_dirMult]
  split_ifs with h1 h2 <;> omega

private lemma directedChain_mem_orientationsOf (n : ℕ) :
    directedChain n ∈ orientationsOf (directedChain n).underlying := by
  rw [mem_orientationsOf_iff, OrientedMultigraph.isOrientationOf_iff]
  refine ⟨rfl, fun i j ↦ ?_⟩
  simp only [directedChain_dirMult]
  split_ifs with h1 h2 <;> omega

/-- **Two-Vertex Tree Bootstrap**: for any `IsTreeMuruaSystem ω`, both orientations of the
2-vertex tree satisfy `ω(0 → 1) + ω(1 → 0) = 1` and `ω(0 → 1) = ω(1 → 0) = 1 / 2`. -/
theorem treeMurua_two_vertex {ω : ∀ {n : ℕ}, OrientedMultigraph n → ℝ}
    (hω : IsTreeMuruaSystem ω) :
    ω (directedChain 1) + ω (flipEdge (directedChain 1) 0 1) = 1 ∧
      ω (directedChain 1) = 1 / 2 ∧
      ω (flipEdge (directedChain 1) 0 1) = 1 / 2 := by
  have hTree := isTree_undirectedChain 1
  have hSimple := simple_undirectedChain 1
  have hmem := directedChain_mem_orientationsOf 1
  have hm1 : (directedChain 1).underlying.mult 0 1 = 1 := by
    simp [OrientedMultigraph.underlying_mult, directedChain_dirMult]
  have hsum : ω (directedChain 1) + ω (flipEdge (directedChain 1) 0 1) = 1 := by
    rw [(isTreeMuruaSystem_iff ω).mp hω |>.2.1 hTree hSimple hmem (by decide) hm1]
    exact (isTreeMuruaSystem_iff ω).mp hω |>.1 _
  have hflip_eq_rev : flipEdge (directedChain 1) 0 1 = reverseOrientation (directedChain 1) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hrev := treeMurua_reverseOrientation hω hTree hSimple hmem
  rw [← hflip_eq_rev] at hrev
  refine ⟨hsum, by linarith, by linarith⟩

/-- Three-vertex chain orientation `0 → 1 ← 2` (`chain3RL`). -/
def chain3RL : OrientedMultigraph 3 := flipEdge (directedChain 2) 1 2

/-- Unfolding characterization of `chain3RL`. -/
lemma chain3RL_def : chain3RL = flipEdge (directedChain 2) 1 2 := by rfl

/-- Three-vertex chain orientation `0 ← 1 → 2` (`chain3LR`). -/
def chain3LR : OrientedMultigraph 3 := flipEdge (directedChain 2) 0 1

/-- Unfolding characterization of `chain3LR`. -/
lemma chain3LR_def : chain3LR = flipEdge (directedChain 2) 0 1 := by rfl

/-- Three-vertex chain orientation `0 ← 1 ← 2` (`chain3LL`). -/
def chain3LL : OrientedMultigraph 3 := reverseOrientation (directedChain 2)

/-- Unfolding characterization of `chain3LL`. -/
lemma chain3LL_def : chain3LL = reverseOrientation (directedChain 2) := by rfl

/-- **Three-Vertex Bootstrap Linear System and Solution**: on the four orientations of the 3-vertex
chain (`directedChain 2`, `chain3RL`, `chain3LR`, `chain3LL`), any `IsTreeMuruaSystem ω` satisfies
the two contraction equations `ω(→→) + ω(→←) = 1 / 2` and `ω(→→) + ω(←→) = 1 / 2`, the magic
identity `ω(→→) - 2 ω(→←) - 2 ω(←→) + ω(←←) = 0`, and evaluates to `1 / 3, 1 / 6, 1 / 6, 1 / 3`. -/
theorem treeMurua_three_vertex_bootstrap {ω : ∀ {n : ℕ}, OrientedMultigraph n → ℝ}
    (hω : IsTreeMuruaSystem ω) :
    ω (directedChain 2) + ω chain3RL = 1 / 2 ∧
      ω (directedChain 2) + ω chain3LR = 1 / 2 ∧
      ω (directedChain 2) - 2 * ω chain3RL - 2 * ω chain3LR + ω chain3LL = 0 ∧
      ω (directedChain 2) = 1 / 3 ∧
      ω chain3RL = 1 / 6 ∧
      ω chain3LR = 1 / 6 ∧
      ω chain3LL = 1 / 3 := by
  have hTree := isTree_undirectedChain 2
  have hSimple := simple_undirectedChain 2
  have hmem := directedChain_mem_orientationsOf 2
  have htwo := treeMurua_two_vertex hω
  have hmap12 : contractVertexMap 1 2 (by decide) = ![0, 1, 1] := by
    ext x; fin_cases x <;> simp [contractVertexMap_def, contractMergedVertex_def]
  have hmap01 : contractVertexMap 0 1 (by decide) = ![0, 0, 1] := by
    ext x; fin_cases x <;> simp [contractVertexMap_def, contractMergedVertex_def]
  have hc12_eq : contractEdge (directedChain 2) 1 2 (by decide) = directedChain 1 := by
    ext a b
    simp only [contractEdge_dirMult, hmap12, directedChain_dirMult]
    fin_cases a <;> fin_cases b <;> decide
  have hc01_eq : contractEdge (directedChain 2) 0 1 (by decide) = directedChain 1 := by
    ext a b
    simp only [contractEdge_dirMult, hmap01, directedChain_dirMult]
    fin_cases a <;> fin_cases b <;> decide
  have hm12 : (directedChain 2).underlying.mult 1 2 = 1 := by simp
  have hm01 : (directedChain 2).underlying.mult 0 1 = 1 := by simp
  have heq1 : ω (directedChain 2) + ω chain3RL = 1 / 2 := by
    rw [chain3RL_def, (isTreeMuruaSystem_iff ω).mp hω |>.2.1 hTree hSimple hmem (by decide) hm12,
      hc12_eq, htwo.2.1]
  have heq2 : ω (directedChain 2) + ω chain3LR = 1 / 2 := by
    rw [chain3LR_def, (isTreeMuruaSystem_iff ω).mp hω |>.2.1 hTree hSimple hmem (by decide) hm01,
      hc01_eq, htwo.2.1]
  have hrev_ll : ω chain3LL = ω (directedChain 2) := by
    rw [chain3LL_def]; exact treeMurua_reverseOrientation hω hTree hSimple hmem
  have hupper : upperEdgeFinset (directedChain 2).underlying = {(0, 1), (1, 2)} := by
    ext ⟨i, j⟩
    rw [mem_upperEdgeFinset]
    fin_cases i <;> fin_cases j <;> simp
  have horient_set : orientationsOf (directedChain 2).underlying =
      {directedChain 2, chain3RL, chain3LR, chain3LL} := by
    rw [orientationsOf_def, hupper]
    ext g
    simp only [Finset.mem_image, Finset.mem_powerset, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨S, hS, rfl⟩
      by_cases h01 : ((0 : Fin 3), (1 : Fin 3)) ∈ S <;>
        by_cases h12 : ((1 : Fin 3), (2 : Fin 3)) ∈ S
      · left; ext i j; fin_cases i <;> fin_cases j <;> simp [h01, h12]
      · right; left; ext i j; fin_cases i <;> fin_cases j <;> simp [chain3RL_def, h01, h12]
      · right; right; left; ext i j; fin_cases i <;> fin_cases j <;> simp [chain3LR_def, h01, h12]
      · right; right; right; ext i j; fin_cases i <;> fin_cases j <;> simp [chain3LL_def, h01, h12]
    · rintro (rfl | rfl | rfl | rfl)
      · refine ⟨{(0, 1), (1, 2)}, by simp, ?_⟩
        ext i j; fin_cases i <;> fin_cases j <;> simp
      · refine ⟨{(0, 1)}, by simp, ?_⟩
        ext i j; fin_cases i <;> fin_cases j <;> simp [chain3RL_def]
      · refine ⟨{(1, 2)}, by simp, ?_⟩
        ext i j; fin_cases i <;> fin_cases j <;> simp [chain3LR_def]
      · refine ⟨∅, by simp, ?_⟩
        ext i j; fin_cases i <;> fin_cases j <;> simp [chain3LL_def]
  have hne1 : directedChain 2 ∉
      ({chain3RL, chain3LR, chain3LL} : Finset (OrientedMultigraph 3)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
    · have := congr_fun₂ (congr_arg OrientedMultigraph.dirMult h) 1 2; simp [chain3RL_def] at this
    · have := congr_fun₂ (congr_arg OrientedMultigraph.dirMult h) 0 1; simp [chain3LR_def] at this
    · have := congr_fun₂ (congr_arg OrientedMultigraph.dirMult h) 0 1; simp [chain3LL_def] at this
  have hne2 : chain3RL ∉ ({chain3LR, chain3LL} : Finset (OrientedMultigraph 3)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩ <;>
      have := congr_fun₂ (congr_arg OrientedMultigraph.dirMult h) 0 1 <;>
      simp [chain3RL_def, chain3LR_def, chain3LL_def] at this
  have hne3 : chain3LR ≠ chain3LL := fun h ↦ by
    have := congr_fun₂ (congr_arg OrientedMultigraph.dirMult h) 1 2
    simp [chain3LR_def, chain3LL_def] at this
  have hs0 : OrientedMultigraph.flipCount (directedChain 2) (directedChain 2) = 0 := by
    simp [OrientedMultigraph.flipCount_def, Fin.sum_univ_three]
  have hs1 : OrientedMultigraph.flipCount (directedChain 2) chain3RL = 1 := by
    simp [OrientedMultigraph.flipCount_def, chain3RL_def, Fin.sum_univ_three]
  have hs2 : OrientedMultigraph.flipCount (directedChain 2) chain3LR = 1 := by
    simp [OrientedMultigraph.flipCount_def, chain3LR_def, Fin.sum_univ_three]
  have hs3 : OrientedMultigraph.flipCount (directedChain 2) chain3LL = 2 := by
    simp [OrientedMultigraph.flipCount_def, chain3LL_def, Fin.sum_univ_three]
  have hle0 : (linearExtensionFinset (directedChain 2)).card = 1 :=
    card_linearExtensionFinset_directedChain 2
  have hle3 : (linearExtensionFinset chain3LL).card = 1 := by
    rw [chain3LL_def, card_linearExtensionFinset_reverseOrientation, hle0]
  have hle1_ge : 2 ≤ (linearExtensionFinset chain3RL).card := by
    have hsub : ({Equiv.swap 1 2, Equiv.swap 0 2 * Equiv.swap 1 2} :
        Finset (Equiv.Perm (Fin 3))) ⊆ linearExtensionFinset chain3RL := by
      intro σ hσ; rcases Finset.mem_insert.mp hσ with rfl | hσ'
      · rw [mem_linearExtensionFinset, isGraphLinearExtension_iff]
        intro i j hij; fin_cases i <;> fin_cases j <;>
          simp [OrientedMultigraph.hasArc_iff, chain3RL_def, Equiv.swap_apply_def] at hij ⊢
      · rw [Finset.mem_singleton.mp hσ', mem_linearExtensionFinset, isGraphLinearExtension_iff]
        intro i j hij; fin_cases i <;> fin_cases j <;>
          simp [OrientedMultigraph.hasArc_iff, chain3RL_def, Equiv.Perm.mul_apply,
            Equiv.swap_apply_def] at hij ⊢
    have hp : ({Equiv.swap 1 2, Equiv.swap 0 2 * Equiv.swap 1 2} :
        Finset (Equiv.Perm (Fin 3))).card = 2 :=
      Finset.card_pair fun h ↦ by
        have := congr_arg (fun σ : Equiv.Perm (Fin 3) ↦ σ 0) h
        simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_def] at this
        exact absurd this (by decide)
    exact hp ▸ Finset.card_le_card hsub
  have hle2_ge : 2 ≤ (linearExtensionFinset chain3LR).card := by
    have hsub : ({Equiv.swap 0 1, Equiv.swap 0 2 * Equiv.swap 0 1} :
        Finset (Equiv.Perm (Fin 3))) ⊆ linearExtensionFinset chain3LR := by
      intro σ hσ; rcases Finset.mem_insert.mp hσ with rfl | hσ'
      · rw [mem_linearExtensionFinset, isGraphLinearExtension_iff]
        intro i j hij; fin_cases i <;> fin_cases j <;>
          simp [OrientedMultigraph.hasArc_iff, chain3LR_def, Equiv.swap_apply_def] at hij ⊢
      · rw [Finset.mem_singleton.mp hσ', mem_linearExtensionFinset, isGraphLinearExtension_iff]
        intro i j hij; fin_cases i <;> fin_cases j <;>
          simp [OrientedMultigraph.hasArc_iff, chain3LR_def, Equiv.Perm.mul_apply,
            Equiv.swap_apply_def] at hij ⊢
    have hp : ({Equiv.swap 0 1, Equiv.swap 0 2 * Equiv.swap 0 1} :
        Finset (Equiv.Perm (Fin 3))).card = 2 :=
      Finset.card_pair fun h ↦ by
        have := congr_arg (fun σ : Equiv.Perm (Fin 3) ↦ σ 1) h
        simp [Equiv.Perm.mul_apply] at this
    exact hp ▸ Finset.card_le_card hsub
  have hle_12_sum : (linearExtensionFinset chain3RL).card +
      (linearExtensionFinset chain3LR).card = 4 := by
    have htot := sum_card_linearExtensionFinset (directedChain 2).underlying
    rw [horient_set, Finset.sum_insert hne1, Finset.sum_insert hne2, Finset.sum_pair hne3,
      hle0, hle3] at htot
    change 1 + ((linearExtensionFinset chain3RL).card +
      ((linearExtensionFinset chain3LR).card + 1)) = 6 at htot
    omega
  have hle1 : (linearExtensionFinset chain3RL).card = 2 := by omega
  have hle2 : (linearExtensionFinset chain3LR).card = 2 := by omega
  have hmagic_raw := (isTreeMuruaSystem_iff ω).mp hω |>.2.2 (by decide) hTree hSimple hmem
  rw [horient_set, Finset.sum_insert hne1, Finset.sum_insert hne2, Finset.sum_pair hne3,
    hs0, hs1, hs2, hs3, hle0, hle1, hle2, hle3] at hmagic_raw
  push_cast at hmagic_raw
  have heq3 : ω (directedChain 2) - 2 * ω chain3RL - 2 * ω chain3LR + ω chain3LL = 0 := by
    linarith
  refine ⟨heq1, heq2, heq3, by linarith, by linarith, by linarith, by linarith⟩

end Papers.arxiv_2609_40291
