module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yiting Cai, Hongying Lin, Bo Zhou,
   "Unbalanced signed bipartite graphs containing no negative $C_4$ with maximum spectral
   radius", arXiv:2604.14673, https://arxiv.org/abs/2604.14673. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_14673.ExtremalFormula
public import Papers.arxiv_2604_14673.Spectrum

/-!
# Extremal Structure of Unbalanced Negative-$C_4$-Free Signed Bipartite Maximizers

Structural classification of spectral-radius maximizers $\Gamma^* \in \mathbf{\Gamma}_{r,s}$
($3 \le r \le s$, $4 \le s$) admitting a nonnegative unit eigenvector with at most two zero
entries, connected underlying graph, and a unique negative edge $v_1 v_2$ lying on a shortest
chordless negative cycle $C$, for `arXiv:2604.14673` under standard Lean axioms:

* strict positivity of eigenvector entries outside $\{v_1, v_2\}$;
* reduction of the shortest negative cycle $C$ to length $6$;
* five-by-five neighborhood block decomposition $X = \{v_1, v_3, v_5\} \cup X_1 \cup X_2$ and
  $Y = \{v_2, v_4, v_6\} \cup Y_1 \cup Y_2$ and eigenvector constancy on $X_1, X_2, Y_1, Y_2$;
* cardinality inequalities $|Y_1| \le |Y_2|$ and $|X_1| \le |X_2|$, eigenvector inequalities
  $x(v_1) \le x(v_3)$ and $x(v_2) \le x(v_6)$, and vanishing $X_1 = \emptyset$, $Y_1 = \emptyset$.

## Main declarations

* **Unique-negative-edge perturbation criterion**:
  `inExtremalClass_addPosEdge_of_unique_negEdge`.
* **Eigenvector positivity and 6-cycle reduction**:
  `pos_outside_unique_negEdge`, `length_eq_six_of_unique_negEdge`.
* **Neighborhood block structure and Claim reductions**:
  `card_parts_le_of_unique_negEdge`, `eigenvector_endpoints_le_of_unique_negEdge`,
  `parts_eq_empty_of_unique_negEdge`.

## Source correspondence

Corresponds to `signedbi-8.tex`, Section 3 (lines 873–1135):
* Claim 3.9 (`\label{xi}`, lines 873–902): $x_i > 0$ for $i = 3, \dots, n$.
* Six-cycle reduction and Figure 2 (`\label{f3}`, lines 907–1021): $t = 6$, partition into
  $X_1, X_2, Y_1, Y_2$, cross-part adjacencies, and eigenvector constancy on each block.
* Claim 3.10 (`\label{l0l}`, lines 1025–1057): $|Y_1| \le |Y_2|$ and $|X_1| \le |X_2|$.
* Claim 3.11 (`\label{ll}`, lines 1059–1089): $x_3 \ge x_1$ and $x_6 \ge x_2$.
* Claim 3.12 (`\label{fin}`, lines 1092–1135): $|X_1| = |Y_1| = 0$.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2604_14673

/-! ### 1. Unique-Negative-Edge Helpers and Positive-Edge Addition -/

private lemma mem_support_of_sym2_mem_edges {V : Type*} {G : SimpleGraph V} {a b x y : V}
    {w : G.Walk a b} (h : s(x, y) ∈ w.edges) : x ∈ w.support ∧ y ∈ w.support :=
  ⟨w.mem_support_of_mem_edges h (Sym2.mem_mk_left x y),
    w.mem_support_of_mem_edges h (Sym2.mem_mk_right x y)⟩

private lemma isPosEdge_of_adj_sym2_ne {V : Type*} {Γ : SignedSimpleGraph V} {v₁ v₂ a b : V}
    (hneg_iff : ∀ x y : V, Γ.IsNegEdge x y ↔ s(x, y) = s(v₁, v₂))
    (hadj : Γ.graph.Adj a b) (hne : s(a, b) ≠ s(v₁, v₂)) : Γ.IsPosEdge a b :=
  (Γ.isPosEdge_iff_adj_and_not_isNegEdge a b).mpr ⟨hadj, mt (hneg_iff a b).mp hne⟩

private lemma adjMatrix_eq_one_of_adj_sym2_ne {V : Type*} {Γ : SignedSimpleGraph V} {v₁ v₂ a b : V}
    (hneg_iff : ∀ x y : V, Γ.IsNegEdge x y ↔ s(x, y) = s(v₁, v₂))
    (hadj : Γ.graph.Adj a b) (hne : s(a, b) ≠ s(v₁, v₂)) : Γ.adjMatrix a b = 1 :=
  Γ.adjMatrix_apply_of_isPosEdge (isPosEdge_of_adj_sym2_ne hneg_iff hadj hne)

private lemma isNegC4Free_of_unique_negEdge {V : Type*} {Γ' : SignedSimpleGraph V} {v₁ v₂ : V}
    (hneg' : ∀ a b : V, Γ'.IsNegEdge a b ↔ s(a, b) = s(v₁, v₂))
    (hno : ∀ w u : V, w ≠ v₂ → u ≠ v₁ →
      Γ'.graph.Adj v₁ w → Γ'.graph.Adj v₂ u → ¬ Γ'.graph.Adj w u) :
    Γ'.IsNegC4Free := by
  rw [SignedSimpleGraph.isNegC4Free_def, SignedSimpleGraph.hasNegCycleOfLength_four_iff]
  rintro ⟨x₀, x₁, x₂, x₃, h₀₁, h₁₂, h₂₃, h₃₀, hx₀₂, hx₁₃, hprod⟩
  have hhas_neg :
      Γ'.IsNegEdge x₀ x₁ ∨ Γ'.IsNegEdge x₁ x₂ ∨ Γ'.IsNegEdge x₂ x₃ ∨ Γ'.IsNegEdge x₃ x₀ := by
    by_contra hnone; push Not at hnone
    have hs₁ := ((Γ'.isPosEdge_iff_adj_and_not_isNegEdge x₀ x₁).mpr ⟨h₀₁, hnone.1⟩).2
    have hs₂ := ((Γ'.isPosEdge_iff_adj_and_not_isNegEdge x₁ x₂).mpr ⟨h₁₂, hnone.2.1⟩).2
    have hs₃ := ((Γ'.isPosEdge_iff_adj_and_not_isNegEdge x₂ x₃).mpr ⟨h₂₃, hnone.2.2.1⟩).2
    have hs₄ := ((Γ'.isPosEdge_iff_adj_and_not_isNegEdge x₃ x₀).mpr ⟨h₃₀, hnone.2.2.2⟩).2
    rw [hs₁, hs₂, hs₃, hs₄] at hprod; exact absurd hprod (by decide)
  have check_rot : ∀ {a b c d : V},
      Γ'.IsNegEdge a b → Γ'.graph.Adj b c → Γ'.graph.Adj c d → Γ'.graph.Adj d a →
      a ≠ c → b ≠ d → False := fun {a b c d} hab hbc hcd hda hac hbd ↦ by
    rcases Sym2.eq_iff.mp ((hneg' a b).mp hab) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [hno d c hbd.symm hac.symm hda.symm hbc hcd.symm,
      hno c d hac.symm hbd.symm hbc hda.symm hcd]
  rcases hhas_neg with h | h | h | h
  exacts [check_rot h h₁₂ h₂₃ h₃₀ hx₀₂ hx₁₃, check_rot h h₂₃ h₃₀ h₀₁ hx₁₃ hx₀₂.symm,
    check_rot h h₃₀ h₀₁ h₁₂ hx₀₂.symm hx₁₃.symm, check_rot h h₀₁ h₁₂ h₂₃ hx₁₃.symm hx₀₂]

private lemma not_adj_of_isNegC4Free_unique_negEdge {V : Type*} {Γ : SignedSimpleGraph V}
    {v₁ v₂ w u : V} (hc4 : Γ.IsNegC4Free) (h₁₂ : Γ.graph.Adj v₁ v₂)
    (hneg_iff : ∀ a b : V, Γ.IsNegEdge a b ↔ s(a, b) = s(v₁, v₂))
    (hw : w ≠ v₂) (hu : u ≠ v₁) (h₁w : Γ.graph.Adj v₁ w) (h₂u : Γ.graph.Adj v₂ u) :
    ¬ Γ.graph.Adj w u := by
  intro hwu
  have hneg₁₂ : Γ.IsNegEdge v₁ v₂ := (hneg_iff v₁ v₂).mpr rfl
  have hne₁w : v₁ ≠ w := Γ.graph.ne_of_adj h₁w
  have hne₂u : v₂ ≠ u := Γ.graph.ne_of_adj h₂u
  have hs₂u : Γ.edgeSign h₂u = 1 :=
    (isPosEdge_of_adj_sym2_ne hneg_iff h₂u (by simp [hne₂u.symm, hu])).edgeSign_eq h₂u
  have hsuw : Γ.edgeSign hwu.symm = 1 :=
    (isPosEdge_of_adj_sym2_ne hneg_iff hwu.symm
      (by simp [hu, hw, hne₂u.symm, hne₁w.symm])).edgeSign_eq hwu.symm
  have hsw₁ : Γ.edgeSign h₁w.symm = 1 :=
    (isPosEdge_of_adj_sym2_ne hneg_iff h₁w.symm
      (by simp [hw, hne₁w.symm, Γ.graph.ne_of_adj h₁₂])).edgeSign_eq h₁w.symm
  apply (SignedSimpleGraph.isNegC4Free_def Γ).mp hc4
  rw [SignedSimpleGraph.hasNegCycleOfLength_four_iff]
  refine ⟨v₁, v₂, u, w, h₁₂, h₂u, hwu.symm, h₁w.symm, hu.symm, hw.symm, ?_⟩
  rw [hneg₁₂.edgeSign_eq h₁₂, hs₂u, hsuw, hsw₁]; decide

private lemma sym2_eq_bipartite_same {V : Type*} {X Y : Finset V} (hdisj : Disjoint X Y)
    {a b c d : V} (ha : a ∈ X) (_ : b ∈ Y) (_ : c ∈ X) (hd : d ∈ Y)
    (h : s(a, b) = s(c, d)) : a = c ∧ b = d := by
  rcases Sym2.eq_iff.mp h with h1 | ⟨rfl, -⟩
  · exact h1
  · exact (Finset.disjoint_left.mp hdisj ha hd).elim

private lemma sym2_eq_bipartite_swap {V : Type*} {X Y : Finset V} (hdisj : Disjoint X Y)
    {a b c d : V} (ha : a ∈ X) (_ : b ∈ Y) (hc : c ∈ Y) (_ : d ∈ X)
    (h : s(a, b) = s(c, d)) : a = d ∧ b = c := by
  rcases Sym2.eq_iff.mp h with ⟨rfl, -⟩ | ⟨h1, h2⟩
  · exact (Finset.disjoint_left.mp hdisj ha hc).elim
  · exact ⟨h1, h2⟩

private lemma isUnbalanced_addPosEdges_of_cycle {V : Type*} {Γ : SignedSimpleGraph V}
    {E'' : Set (Sym2 V)} {u : V} {c : Γ.graph.Walk u u} (hc : Γ.IsNegCycle c) :
    (Γ.addPosEdges E'').IsUnbalanced := by
  let hom : Γ.graph →g (Γ.addPosEdges E'').graph :=
    ⟨id, fun h ↦ by rw [SignedSimpleGraph.graph_addPosEdges]; exact Or.inl h⟩
  have hsign : ∀ {a b : V} (q : Γ.graph.Walk a b),
      (q.map hom).sign (Γ.addPosEdges E'').sign = q.sign Γ.sign := by
    intro a b q
    induction q with
    | nil => rfl
    | @cons x y z hxy r ih =>
      rw [SimpleGraph.Walk.map_cons, SimpleGraph.Walk.sign_cons, SimpleGraph.Walk.sign_cons, ih]
      congr 1
      exact Γ.edgeSign_addPosEdges_of_adj E'' hxy (Or.inl hxy)
  exact ⟨u, c.map hom, ⟨hc.1.map Function.injective_id, (hsign c).trans hc.2⟩⟩

/-- When `s(v₁, v₂)` (`v₁ ∈ X, v₂ ∈ Y`) is the unique negative edge of `Γ ∈ InExtremalClass r s`,
adding a positive edge between non-adjacent `a ∈ X \ {v₁}` and `b ∈ Y \ {v₂}` preserves
`InExtremalClass r s` whenever `¬ (Γ.graph.Adj v₁ b ∧ Γ.graph.Adj a v₂)`. -/
theorem inExtremalClass_addPosEdge_of_unique_negEdge
    {V : Type*} {Γ : SignedSimpleGraph V} {r s : ℕ}
    (hcls : Γ.InExtremalClass r s)
    {X Y : Finset V} (hdisj : Disjoint X Y)
    (huniv : (X : Set V) ∪ (Y : Set V) = Set.univ)
    (hX : X.card = r) (hY : Y.card = s)
    (hbip : Γ.graph.IsBipartiteWith (X : Set V) (Y : Set V))
    {v₁ v₂ : V} (hv₁X : v₁ ∈ X) (hv₂Y : v₂ ∈ Y)
    (h₁₂ : Γ.graph.Adj v₁ v₂)
    (hneg_iff : ∀ x y : V, Γ.IsNegEdge x y ↔ s(x, y) = s(v₁, v₂))
    {a b : V} (haX : a ∈ X) (hbY : b ∈ Y) (ha₁ : a ≠ v₁) (hb₂ : b ≠ v₂)
    (hnadj : ¬ Γ.graph.Adj a b)
    (hno_k22 : ¬ (Γ.graph.Adj v₁ b ∧ Γ.graph.Adj a v₂)) :
    (Γ.addPosEdge a b).InExtremalClass r s := by
  rw [SignedSimpleGraph.inExtremalClass_def]
  obtain ⟨u₀, c₀, hc₀⟩ := hcls.isUnbalanced
  have hunb : (Γ.addPosEdge a b).IsUnbalanced := by
    rw [SignedSimpleGraph.addPosEdge_def]
    exact isUnbalanced_addPosEdges_of_cycle hc₀
  have hbip_ab : (Γ.addPosEdge a b).graph.IsBipartiteWith (X : Set V) (Y : Set V) := by
    refine ⟨hbip.disjoint, fun x y hxy ↦ ?_⟩
    rw [SignedSimpleGraph.graph_addPosEdge, SimpleGraph.sup_adj,
      SimpleGraph.fromEdgeSet_adj] at hxy
    rcases hxy with hG | ⟨hs, -⟩
    · exact hbip.mem_of_adj hG
    · rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨haX, hbY⟩
      · exact Or.inr ⟨hbY, haX⟩
  have hbip' : (Γ.addPosEdge a b).HasBipartiteSizes r s :=
    ⟨X, Y, hdisj, huniv, hX, hY, hbip_ab⟩
  have hc4' : (Γ.addPosEdge a b).IsNegC4Free := by
    have hneg' : ∀ x y : V, (Γ.addPosEdge a b).IsNegEdge x y ↔ s(x, y) = s(v₁, v₂) := fun x y ↦ by
      rw [SignedSimpleGraph.isNegEdge_addPosEdge_iff, hneg_iff]
    refine isNegC4Free_of_unique_negEdge hneg' fun w u hw₂ hu₁ h₁w h₂u hwu ↦ ?_
    have hwY : w ∈ Y := hbip_ab.mem_of_mem_adj hv₁X h₁w
    have huX : u ∈ X := hbip_ab.symm.mem_of_mem_adj hv₂Y h₂u
    rw [SignedSimpleGraph.graph_addPosEdge, SimpleGraph.sup_adj,
      SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff] at h₁w h₂u hwu
    have h₁w_G : Γ.graph.Adj v₁ w := h₁w.resolve_right fun ⟨hs, _⟩ ↦
      ha₁ (sym2_eq_bipartite_same hdisj hv₁X hwY haX hbY hs).1.symm
    have h₂u_G : Γ.graph.Adj v₂ u := h₂u.resolve_right fun ⟨hs, _⟩ ↦
      hb₂ (sym2_eq_bipartite_swap hdisj haX hbY hv₂Y huX hs.symm).2
    rcases hwu with hwu_G | ⟨hs, _⟩
    · exact not_adj_of_isNegC4Free_unique_negEdge hcls.isNegC4Free h₁₂ hneg_iff hw₂ hu₁
        h₁w_G h₂u_G hwu_G
    · obtain ⟨rfl, rfl⟩ := sym2_eq_bipartite_swap hdisj haX hbY hwY huX hs.symm
      exact hno_k22 ⟨h₁w_G, h₂u_G.symm⟩
  exact ⟨hunb, hbip', hc4'⟩

/-! ### 2. Strict Positivity Outside $\{v_1, v_2\}$ and Six-Cycle Reduction -/

/-- Every vertex outside the unique negative edge `{v₁, v₂}` has strictly positive entry in the
nonnegative unit eigenvector `x` of `Γstar`. -/
theorem pos_outside_unique_negEdge
    {V : Type*} [Fintype V] {Γstar : SignedSimpleGraph V} {r s : ℕ}
    (hcls : Γstar.InExtremalClass r s)
    (hmax : ∀ Γ' : SignedSimpleGraph V, Γ'.InExtremalClass r s → Γ'.index ≤ Γstar.index)
    {X Y : Finset V} (hdisj : Disjoint X Y)
    (huniv : (X : Set V) ∪ (Y : Set V) = Set.univ)
    (hX : X.card = r) (hY : Y.card = s)
    (hbip : Γstar.graph.IsBipartiteWith (X : Set V) (Y : Set V))
    {x : V → ℝ} (hx_nn : ∀ v, 0 ≤ x v) (hx1 : x ⬝ᵥ x = 1)
    (hx_eig : Γstar.adjMatrix *ᵥ x = Γstar.index • x)
    (hzero_three : ∀ a b c : V, x a = 0 → x b = 0 → x c = 0 → a = b ∨ a = c ∨ b = c)
    (hconn : Γstar.graph.Connected)
    {v₁ v₂ : V} (hv₁X : v₁ ∈ X) (hv₂Y : v₂ ∈ Y)
    {h₁₂ : Γstar.graph.Adj v₁ v₂} {p : Γstar.graph.Walk v₂ v₁}
    (hC_neg : Γstar.IsNegCycle (.cons h₁₂ p))
    (hC_chord : (SimpleGraph.Walk.cons h₁₂ p).IsChordless)
    (hneg_iff : ∀ a b : V, Γstar.IsNegEdge a b ↔ s(a, b) = s(v₁, v₂)) :
    ∀ v : V, v ≠ v₁ → v ≠ v₂ → 0 < x v := by
  intro vi hvi₁ hvi₂
  have hx_ne_zero : x ≠ 0 := fun h0 ↦ by simp [h0] at hx1
  by_contra hnot_pos
  have hx_vi : x vi = 0 := le_antisymm (not_lt.mp hnot_pos) (hx_nn vi)
  have hrow_vi : ∑ u : V, Γstar.adjMatrix vi u * x u = 0 := by
    have heq := congrFun hx_eig vi
    simpa [Matrix.mulVec, dotProduct, hx_vi] using heq
  have hterm_nn : ∀ u : V, 0 ≤ Γstar.adjMatrix vi u * x u := fun u ↦ by
    by_cases hadj : Γstar.graph.Adj vi u
    · have hs_ne : s(vi, u) ≠ s(v₁, v₂) := by
        rw [ne_eq, Sym2.eq_iff]; rintro (⟨rfl, -⟩ | ⟨rfl, -⟩); exacts [hvi₁ rfl, hvi₂ rfl]
      rw [adjMatrix_eq_one_of_adj_sym2_ne hneg_iff hadj hs_ne, one_mul]; exact hx_nn u
    · rw [Γstar.adjMatrix_apply_of_not_adj hadj, zero_mul]
  have hzero_of_adj : ∀ u : V, Γstar.graph.Adj vi u → x u = 0 := fun u hadj ↦ by
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun z _ ↦ hterm_nn z).mp hrow_vi u
      (Finset.mem_univ u)
    have hs_ne : s(vi, u) ≠ s(v₁, v₂) := by
      rw [ne_eq, Sym2.eq_iff]; rintro (⟨rfl, -⟩ | ⟨rfl, -⟩); exacts [hvi₁ rfl, hvi₂ rfl]
    rwa [adjMatrix_eq_one_of_adj_sym2_ne hneg_iff hadj hs_ne, one_mul] at h0
  obtain ⟨w, hw_adj⟩ : ∃ w : V, Γstar.graph.Adj vi w := by
    obtain ⟨q⟩ := hconn.preconnected vi v₁
    cases q with
    | nil => exact (hvi₁ rfl).elim
    | cons hw _ => exact ⟨_, hw⟩
  have hvi_ne_w : vi ≠ w := Γstar.graph.ne_of_adj hw_adj
  have hxw : x w = 0 := hzero_of_adj w hw_adj
  have hpos_other : ∀ u : V, u ≠ vi → u ≠ w → 0 < x u := fun u hu₁ hu₂ ↦ by
    refine lt_of_le_of_ne (hx_nn u) fun h0 ↦ ?_
    rcases hzero_three vi w u hx_vi hxw h0.symm with h | h | h
    · exact hvi_ne_w h
    · exact hu₁ h.symm
    · exact hu₂ h.symm
  have hnadj_other : ∀ u : V, u ≠ w → ¬ Γstar.graph.Adj vi u := fun u hu hadj ↦
    (hpos_other u (Γstar.graph.ne_of_adj hadj).symm hu).ne' (hzero_of_adj u hadj)
  have hge6 : 6 ≤ (SimpleGraph.Walk.cons h₁₂ p).length :=
    (SignedSimpleGraph.six_le_length_of_bipartite_negC4Free_isNegCycle
      hbip.isBipartite hcls.isNegC4Free hC_neg).2
  match p with
  | .nil => simp at hge6
  | .cons _ .nil => simp at hge6
  | .cons _ (.cons _ .nil) => simp at hge6
  | .cons _ (.cons _ (.cons _ .nil)) => simp at hge6
  | .cons h₂₃ (.cons h₃₄ (.cons h₄₅ (.cons h₅₆ q))) =>
    rename_i v₃ v₄ v₅ v₆
    have hnodup : (v₂ :: v₃ :: v₄ :: v₅ :: q.support).Nodup := hC_neg.1.support_nodup
    simp only [List.nodup_cons, List.mem_cons] at hnodup
    obtain ⟨hn₂, hn₃, hn₄, hn₅, -⟩ := hnodup
    have hv₁_mem_q : v₁ ∈ q.support := q.end_mem_support
    have hv₆_mem_q : v₆ ∈ q.support := q.start_mem_support
    have hv₃X : v₃ ∈ X := hbip.symm.mem_of_mem_adj hv₂Y h₂₃
    have hv₄Y : v₄ ∈ Y := hbip.mem_of_mem_adj hv₃X h₃₄
    have hv₅X : v₅ ∈ X := hbip.symm.mem_of_mem_adj hv₄Y h₄₅
    have hv₆Y : v₆ ∈ Y := hbip.mem_of_mem_adj hv₅X h₅₆
    have hv₃₁ : v₃ ≠ v₁ := fun h ↦ hn₃ (Or.inr (Or.inr (h ▸ hv₁_mem_q)))
    have hv₅₁ : v₅ ≠ v₁ := fun h ↦ hn₅ (h ▸ hv₁_mem_q)
    have hv₃₅ : v₃ ≠ v₅ := fun h ↦ hn₃ (Or.inr (Or.inl h))
    have hv₄₂ : v₄ ≠ v₂ := fun h ↦ hn₂ (Or.inr (Or.inl h.symm))
    have hv₆₂ : v₆ ≠ v₂ := fun h ↦ hn₂ (Or.inr (Or.inr (Or.inr (h ▸ hv₆_mem_q))))
    have hv₄₆ : v₄ ≠ v₆ := fun h ↦ hn₄ (Or.inr (h ▸ hv₆_mem_q))
    have hnadj_v₁_v₄ : ¬ Γstar.graph.Adj v₁ v₄ := fun hadj ↦ by
      have hmem := hC_chord.mem_edges (SimpleGraph.Walk.start_mem_support _) (by simp) hadj
      simp only [SimpleGraph.Walk.edges_cons, List.mem_cons] at hmem
      rcases hmem with h | h | h | h | h | hq
      · exact hv₄₂ (sym2_eq_bipartite_same hdisj hv₁X hv₄Y hv₁X hv₂Y h).2
      · exact hv₃₁ (sym2_eq_bipartite_swap hdisj hv₁X hv₄Y hv₂Y hv₃X h).1.symm
      · exact hv₃₁ (sym2_eq_bipartite_same hdisj hv₁X hv₄Y hv₃X hv₄Y h).1.symm
      · exact hv₅₁ (sym2_eq_bipartite_swap hdisj hv₁X hv₄Y hv₄Y hv₅X h).1.symm
      · exact hv₄₆ (sym2_eq_bipartite_same hdisj hv₁X hv₄Y hv₅X hv₆Y h).2
      · exact hn₄ (Or.inr (mem_support_of_sym2_mem_edges hq).2)
    have hnadj_v₅_v₂ : ¬ Γstar.graph.Adj v₅ v₂ := fun hadj ↦ by
      have hmem := hC_chord.mem_edges (by simp) (by simp) hadj
      simp only [SimpleGraph.Walk.edges_cons, List.mem_cons] at hmem
      rcases hmem with h | h | h | h | h | hq
      · exact hv₅₁ (sym2_eq_bipartite_same hdisj hv₅X hv₂Y hv₁X hv₂Y h).1
      · exact hv₃₅ (sym2_eq_bipartite_swap hdisj hv₅X hv₂Y hv₂Y hv₃X h).1.symm
      · exact hv₄₂ (sym2_eq_bipartite_same hdisj hv₅X hv₂Y hv₃X hv₄Y h).2.symm
      · exact hv₄₂ (sym2_eq_bipartite_swap hdisj hv₅X hv₂Y hv₄Y hv₅X h).2.symm
      · exact hv₆₂ (sym2_eq_bipartite_same hdisj hv₅X hv₂Y hv₅X hv₆Y h).2.symm
      · exact hn₅ (mem_support_of_sym2_mem_edges hq).1
    have contradict_edge : ∀ a b : V, a ∈ X → b ∈ Y → a ≠ v₁ → b ≠ v₂ →
        ¬ Γstar.graph.Adj a b → ¬ (Γstar.graph.Adj v₁ b ∧ Γstar.graph.Adj a v₂) →
        (x a ≠ 0 ∨ x b ≠ 0) → False := fun a b haX hbY ha₁ hb₂ hnadj hno hnz ↦ by
      have hcls' := inExtremalClass_addPosEdge_of_unique_negEdge hcls hdisj huniv hX hY hbip
        hv₁X hv₂Y h₁₂ hneg_iff haX hbY ha₁ hb₂ hnadj hno
      have hne_ab : a ≠ b := fun h ↦ Finset.disjoint_left.mp hdisj haX (h ▸ hbY)
      have hlt := Γstar.index_lt_addPosEdge hx_ne_zero hx_eig
        (mul_nonneg (hx_nn a) (hx_nn b)) hnz hne_ab hnadj
      linarith [hmax _ hcls']
    have hvi_XY : vi ∈ (X : Set V) ∪ (Y : Set V) := huniv ▸ Set.mem_univ vi
    rcases hvi_XY with hviX | hviY
    · by_cases hw₄ : w = v₄
      · subst hw₄
        have hpos₆ : 0 < x v₆ := hpos_other v₆
          (fun h ↦ Finset.disjoint_left.mp hdisj hviX (h ▸ hv₆Y)) hv₄₆.symm
        exact contradict_edge vi v₆ hviX hv₆Y hvi₁ hv₆₂ (hnadj_other v₆ hv₄₆.symm)
          (fun ⟨_, ha₂⟩ ↦ hnadj_other v₂ hv₄₂.symm ha₂) (Or.inr hpos₆.ne')
      · have hpos₄ : 0 < x v₄ := hpos_other v₄
          (fun h ↦ Finset.disjoint_left.mp hdisj hviX (h ▸ hv₄Y)) (Ne.symm hw₄)
        exact contradict_edge vi v₄ hviX hv₄Y hvi₁ hv₄₂ (hnadj_other v₄ (Ne.symm hw₄))
          (fun ⟨h₁₄, _⟩ ↦ hnadj_v₁_v₄ h₁₄) (Or.inr hpos₄.ne')
    · by_cases hw₅ : w = v₅
      · subst hw₅
        have hpos₃ : 0 < x v₃ := hpos_other v₃
          (fun h ↦ Finset.disjoint_left.mp hdisj hv₃X (h ▸ hviY)) hv₃₅
        exact contradict_edge v₃ vi hv₃X hviY hv₃₁ hvi₂
          (fun h ↦ hnadj_other v₃ hv₃₅ h.symm)
          (fun ⟨h₁i, _⟩ ↦ hnadj_other v₁ hv₅₁.symm h₁i.symm) (Or.inl hpos₃.ne')
      · have hpos₅ : 0 < x v₅ := hpos_other v₅
          (fun h ↦ Finset.disjoint_left.mp hdisj hv₅X (h ▸ hviY)) (Ne.symm hw₅)
        exact contradict_edge v₅ vi hv₅X hviY hv₅₁ hvi₂
          (fun h ↦ hnadj_other v₅ (Ne.symm hw₅) h.symm)
          (fun ⟨_, h₅₂⟩ ↦ hnadj_v₅_v₂ h₅₂) (Or.inl hpos₅.ne')

/-- The shortest chordless negative cycle `C` in `Γstar` has length `6`. -/
theorem length_eq_six_of_unique_negEdge
    {V : Type*} [Fintype V] {Γstar : SignedSimpleGraph V} {r s : ℕ}
    (hcls : Γstar.InExtremalClass r s)
    (hmax : ∀ Γ' : SignedSimpleGraph V, Γ'.InExtremalClass r s → Γ'.index ≤ Γstar.index)
    {X Y : Finset V} (hdisj : Disjoint X Y)
    (huniv : (X : Set V) ∪ (Y : Set V) = Set.univ)
    (hX : X.card = r) (hY : Y.card = s)
    (hbip : Γstar.graph.IsBipartiteWith (X : Set V) (Y : Set V))
    {x : V → ℝ} (hx_nn : ∀ v, 0 ≤ x v) (hx1 : x ⬝ᵥ x = 1)
    (hx_eig : Γstar.adjMatrix *ᵥ x = Γstar.index • x)
    (hzero_three : ∀ a b c : V, x a = 0 → x b = 0 → x c = 0 → a = b ∨ a = c ∨ b = c)
    (hconn : Γstar.graph.Connected)
    {v₁ v₂ : V} (hv₁X : v₁ ∈ X) (hv₂Y : v₂ ∈ Y)
    {h₁₂ : Γstar.graph.Adj v₁ v₂} {p : Γstar.graph.Walk v₂ v₁}
    (hC_neg : Γstar.IsNegCycle (.cons h₁₂ p))
    (hC_chord : (SimpleGraph.Walk.cons h₁₂ p).IsChordless)
    (hneg_iff : ∀ a b : V, Γstar.IsNegEdge a b ↔ s(a, b) = s(v₁, v₂)) :
    (SimpleGraph.Walk.cons h₁₂ p).length = 6 := by
  obtain ⟨⟨k, hk⟩, hge6⟩ := SignedSimpleGraph.six_le_length_of_bipartite_negC4Free_isNegCycle
    hbip.isBipartite hcls.isNegC4Free hC_neg
  by_contra hne6
  have hge8 : 8 ≤ (SimpleGraph.Walk.cons h₁₂ p).length := by omega
  have hpos := pos_outside_unique_negEdge hcls hmax hdisj huniv hX hY hbip hx_nn hx1 hx_eig
    hzero_three hconn hv₁X hv₂Y hC_neg hC_chord hneg_iff
  match p with
  | .nil => simp at hge8
  | .cons _ .nil => simp at hge8
  | .cons _ (.cons _ .nil) => simp at hge8
  | .cons _ (.cons _ (.cons _ .nil)) => simp at hge8
  | .cons _ (.cons _ (.cons _ (.cons _ .nil))) => simp at hge8
  | .cons _ (.cons _ (.cons _ (.cons _ (.cons _ .nil)))) => simp at hge8
  | .cons h₂₃ (.cons h₃₄ (.cons h₄₅ (.cons h₅₆ (.cons h₆₇ (.cons h₇₈ q'))))) =>
    rename_i v₃ v₄ v₅ v₆ v₇ v₈
    have hnodup : (v₂ :: v₃ :: v₄ :: v₅ :: v₆ :: v₇ :: q'.support).Nodup := hC_neg.1.support_nodup
    simp only [List.nodup_cons, List.mem_cons] at hnodup
    obtain ⟨hn₂, hn₃, hn₄, hn₅, hn₆, hn₇, -⟩ := hnodup
    have hv₁_mem : v₁ ∈ q'.support := q'.end_mem_support
    have hv₈_mem : v₈ ∈ q'.support := q'.start_mem_support
    have hv₃X : v₃ ∈ X := hbip.symm.mem_of_mem_adj hv₂Y h₂₃
    have hv₄Y : v₄ ∈ Y := hbip.mem_of_mem_adj hv₃X h₃₄
    have hv₅X : v₅ ∈ X := hbip.symm.mem_of_mem_adj hv₄Y h₄₅
    have hv₆Y : v₆ ∈ Y := hbip.mem_of_mem_adj hv₅X h₅₆
    have hv₇X : v₇ ∈ X := hbip.symm.mem_of_mem_adj hv₆Y h₆₇
    have hv₈Y : v₈ ∈ Y := hbip.mem_of_mem_adj hv₇X h₇₈
    have hv₃₁ : v₃ ≠ v₁ := fun h ↦ hn₃ (Or.inr (Or.inr (Or.inr (Or.inr (h ▸ hv₁_mem)))))
    have hv₆₂ : v₆ ≠ v₂ := fun h ↦ hn₂ (Or.inr (Or.inr (Or.inr (Or.inl h.symm))))
    have hv₆₄ : v₆ ≠ v₄ := fun h ↦ hn₄ (Or.inr (Or.inl h.symm))
    have hv₆₈ : v₆ ≠ v₈ := fun h ↦ hn₆ (Or.inr (h ▸ hv₈_mem))
    have not_adj_v₆ : ∀ a ∈ ({v₁, v₃} : Set V), ¬ Γstar.graph.Adj a v₆ := fun a ha hadj ↦ by
      have ha_supp : a ∈ (SimpleGraph.Walk.cons h₁₂ (.cons h₂₃ (.cons h₃₄ (.cons h₄₅
          (.cons h₅₆ (.cons h₆₇ (.cons h₇₈ q'))))))).support := by
        rcases ha with rfl | rfl <;> simp
      have hmem := hC_chord.mem_edges ha_supp (by simp) hadj
      simp only [SimpleGraph.Walk.edges_cons, List.mem_cons] at hmem
      have haX : a ∈ X := by rcases ha with rfl | rfl; exacts [hv₁X, hv₃X]
      have ha_ne₅ : a ≠ v₅ := by
        rcases ha with rfl | rfl
        · exact fun h ↦ hn₅ (Or.inr (Or.inr (h ▸ hv₁_mem)))
        · exact fun h ↦ hn₃ (Or.inr (Or.inl h))
      have ha_ne₇ : a ≠ v₇ := by
        rcases ha with rfl | rfl
        · exact fun h ↦ hn₇ (h ▸ hv₁_mem)
        · exact fun h ↦ hn₃ (Or.inr (Or.inr (Or.inr (Or.inl h))))
      rcases hmem with h | h | h | h | h | h | h | hq'
      · exact hv₆₂ (sym2_eq_bipartite_same hdisj haX hv₆Y hv₁X hv₂Y h).2
      · exact hv₆₂ (sym2_eq_bipartite_swap hdisj haX hv₆Y hv₂Y hv₃X h).2
      · exact hv₆₄ (sym2_eq_bipartite_same hdisj haX hv₆Y hv₃X hv₄Y h).2
      · exact hv₆₄ (sym2_eq_bipartite_swap hdisj haX hv₆Y hv₄Y hv₅X h).2
      · exact ha_ne₅ (sym2_eq_bipartite_same hdisj haX hv₆Y hv₅X hv₆Y h).1
      · exact ha_ne₇ (sym2_eq_bipartite_swap hdisj haX hv₆Y hv₆Y hv₇X h).1
      · exact hv₆₈ (sym2_eq_bipartite_same hdisj haX hv₆Y hv₇X hv₈Y h).2
      · exact hn₆ (Or.inr (mem_support_of_sym2_mem_edges hq').2)
    have hnadj₃₆ : ¬ Γstar.graph.Adj v₃ v₆ := not_adj_v₆ v₃ (Or.inr rfl)
    have hnadj₁₆ : ¬ Γstar.graph.Adj v₁ v₆ := not_adj_v₆ v₁ (Or.inl rfl)
    have hcls' := inExtremalClass_addPosEdge_of_unique_negEdge hcls hdisj huniv hX hY hbip
      hv₁X hv₂Y h₁₂ hneg_iff hv₃X hv₆Y hv₃₁ hv₆₂ hnadj₃₆ (fun ⟨h₁₆, _⟩ ↦ hnadj₁₆ h₁₆)
    have hx_ne : x ≠ 0 := fun h0 ↦ by simp [h0] at hx1
    have hpos₃ : 0 < x v₃ := hpos v₃ hv₃₁ (fun h ↦ Finset.disjoint_left.mp hdisj hv₃X (h ▸ hv₂Y))
    have hlt := Γstar.index_lt_addPosEdge hx_ne hx_eig
      (mul_nonneg (hx_nn v₃) (hx_nn v₆)) (Or.inl hpos₃.ne')
      (fun h ↦ Finset.disjoint_left.mp hdisj hv₃X (h ▸ hv₆Y)) hnadj₃₆
    linarith [hmax _ hcls']

/-! ### 3. Neighborhood Partition and Eigenvector Structure on a Six-Cycle -/

private lemma isNegCycle_six_of_unique_negEdge {V : Type*} {Γ : SignedSimpleGraph V}
    {X Y : Finset V} (hdisj : Disjoint X Y) {a₁ b₁ a₂ b₂ a₃ b₃ : V}
    (ha₁ : a₁ ∈ X) (ha₂ : a₂ ∈ X) (ha₃ : a₃ ∈ X)
    (hb₁ : b₁ ∈ Y) (hb₂ : b₂ ∈ Y) (hb₃ : b₃ ∈ Y)
    (ha₁₂ : a₁ ≠ a₂) (ha₁₃ : a₁ ≠ a₃) (ha₂₃ : a₂ ≠ a₃)
    (hb₁₂ : b₁ ≠ b₂) (hb₁₃ : b₁ ≠ b₃) (hb₂₃ : b₂ ≠ b₃)
    (h₁ : Γ.graph.Adj a₁ b₁) (h₂ : Γ.graph.Adj b₁ a₂) (h₃ : Γ.graph.Adj a₂ b₂)
    (h₄ : Γ.graph.Adj b₂ a₃) (h₅ : Γ.graph.Adj a₃ b₃) (h₆ : Γ.graph.Adj b₃ a₁)
    (hneg_iff : ∀ x y : V, Γ.IsNegEdge x y ↔ s(x, y) = s(a₁, b₁)) :
    Γ.IsNegCycle (.cons h₁ (.cons h₂ (.cons h₃ (.cons h₄ (.cons h₅ (.cons h₆ .nil)))))) := by
  have hXY : ∀ x ∈ X, ∀ y ∈ Y, x ≠ y :=
    fun x hx y hy h ↦ Finset.disjoint_left.mp hdisj hx (h ▸ hy)
  let q : Γ.graph.Walk b₁ a₁ := .cons h₂ (.cons h₃ (.cons h₄ (.cons h₅ (.cons h₆ .nil))))
  have hq_path : q.IsPath := by
    rw [SimpleGraph.Walk.isPath_def]
    simp only [q, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.nodup_cons,
      List.mem_cons, List.not_mem_nil, or_false]
    refine ⟨?_, ?_, ?_, ?_, ?_, not_false, List.nodup_nil⟩
    · rintro (h | h | h | h | h)
      · exact hXY a₂ ha₂ b₁ hb₁ h.symm
      · exact hb₁₂ h
      · exact hXY a₃ ha₃ b₁ hb₁ h.symm
      · exact hb₁₃ h
      · exact hXY a₁ ha₁ b₁ hb₁ h.symm
    · rintro (h | h | h | h)
      · exact hXY a₂ ha₂ b₂ hb₂ h
      · exact ha₂₃ h
      · exact hXY a₂ ha₂ b₃ hb₃ h
      · exact ha₁₂ h.symm
    · rintro (h | h | h)
      · exact hXY a₃ ha₃ b₂ hb₂ h.symm
      · exact hb₂₃ h
      · exact hXY a₁ ha₁ b₂ hb₂ h.symm
    · rintro (h | h)
      · exact hXY a₃ ha₃ b₃ hb₃ h
      · exact ha₁₃ h.symm
    · exact fun h ↦ hXY a₁ ha₁ b₃ hb₃ h.symm
  have hnot_mem : s(a₁, b₁) ∉ q.edges := by
    simp only [q, SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil, List.mem_cons,
      List.not_mem_nil, or_false]
    rintro (h | h | h | h | h)
    · exact ha₁₂ (sym2_eq_bipartite_swap hdisj ha₁ hb₁ hb₁ ha₂ h).1
    · exact ha₁₂ (sym2_eq_bipartite_same hdisj ha₁ hb₁ ha₂ hb₂ h).1
    · exact hb₁₂ (sym2_eq_bipartite_swap hdisj ha₁ hb₁ hb₂ ha₃ h).2
    · exact ha₁₃ (sym2_eq_bipartite_same hdisj ha₁ hb₁ ha₃ hb₃ h).1
    · exact hb₁₃ (sym2_eq_bipartite_swap hdisj ha₁ hb₁ hb₃ ha₁ h).2
  have hc_cyc : (SimpleGraph.Walk.cons h₁ q).IsCycle :=
    (q.cons_isCycle_iff h₁).mpr ⟨hq_path, hnot_mem⟩
  have hs₁ : Γ.edgeSign h₁ = -1 := ((hneg_iff a₁ b₁).mpr rfl).edgeSign_eq h₁
  have hs₂ : Γ.edgeSign h₂ = 1 := (isPosEdge_of_adj_sym2_ne hneg_iff h₂
    (fun h ↦ ha₁₂ (sym2_eq_bipartite_swap hdisj ha₁ hb₁ hb₁ ha₂ h.symm).1)).edgeSign_eq h₂
  have hs₃ : Γ.edgeSign h₃ = 1 := (isPosEdge_of_adj_sym2_ne hneg_iff h₃
    (fun h ↦ ha₁₂ (sym2_eq_bipartite_same hdisj ha₁ hb₁ ha₂ hb₂ h.symm).1)).edgeSign_eq h₃
  have hs₄ : Γ.edgeSign h₄ = 1 := (isPosEdge_of_adj_sym2_ne hneg_iff h₄
    (fun h ↦ hb₁₂ (sym2_eq_bipartite_swap hdisj ha₁ hb₁ hb₂ ha₃ h.symm).2)).edgeSign_eq h₄
  have hs₅ : Γ.edgeSign h₅ = 1 := (isPosEdge_of_adj_sym2_ne hneg_iff h₅
    (fun h ↦ ha₁₃ (sym2_eq_bipartite_same hdisj ha₁ hb₁ ha₃ hb₃ h.symm).1)).edgeSign_eq h₅
  have hs₆ : Γ.edgeSign h₆ = 1 := (isPosEdge_of_adj_sym2_ne hneg_iff h₆
    (fun h ↦ hb₁₃ (sym2_eq_bipartite_swap hdisj ha₁ hb₁ hb₃ ha₁ h.symm).2)).edgeSign_eq h₆
  have hc_sign : (SimpleGraph.Walk.cons h₁ q).sign Γ.sign = -1 := by
    simp only [q, SimpleGraph.Walk.sign_cons, SimpleGraph.Walk.sign_nil, mul_one,
      ← SignedSimpleGraph.edgeSign_def, hs₁, hs₂, hs₃, hs₄, hs₅, hs₆]
  exact ⟨hc_cyc, hc_sign⟩

private structure SixCycleData {V : Type*} [Fintype V] [DecidableEq V]
    (Γstar : SignedSimpleGraph V) [DecidableRel Γstar.graph.Adj]
    (X Y : Finset V) (x : V → ℝ) (v₁ v₂ v₃ v₄ v₅ v₆ : V) : Prop where
  hv₁X : v₁ ∈ X
  hv₃X : v₃ ∈ X
  hv₅X : v₅ ∈ X
  hv₂Y : v₂ ∈ Y
  hv₄Y : v₄ ∈ Y
  hv₆Y : v₆ ∈ Y
  hv₁₃ : v₁ ≠ v₃
  hv₁₅ : v₁ ≠ v₅
  hv₃₅ : v₃ ≠ v₅
  hv₂₄ : v₂ ≠ v₄
  hv₂₆ : v₂ ≠ v₆
  hv₄₆ : v₄ ≠ v₆
  hnadj₁₄ : ¬ Γstar.graph.Adj v₁ v₄
  hnadj₃₆ : ¬ Γstar.graph.Adj v₃ v₆
  hnadj₅₂ : ¬ Γstar.graph.Adj v₅ v₂
  index_pos : 0 < Γstar.index
  sub_X₁ : Γstar.graph.neighborFinset v₂ \ {v₁, v₃} ⊆ X \ {v₁, v₃, v₅}
  sub_X₂ : Γstar.graph.neighborFinset v₆ \ {v₁, v₅} ⊆ X \ {v₁, v₃, v₅}
  sub_Y₁ : Γstar.graph.neighborFinset v₁ \ {v₂, v₆} ⊆ Y \ {v₂, v₄, v₆}
  sub_Y₂ : Γstar.graph.neighborFinset v₃ \ {v₂, v₄} ⊆ Y \ {v₂, v₄, v₆}
  disj_X : Disjoint (Γstar.graph.neighborFinset v₂ \ {v₁, v₃})
    (Γstar.graph.neighborFinset v₆ \ {v₁, v₅})
  disj_Y : Disjoint (Γstar.graph.neighborFinset v₁ \ {v₂, v₆})
    (Γstar.graph.neighborFinset v₃ \ {v₂, v₄})
  eq_X : X = {v₁, v₃, v₅} ∪ (Γstar.graph.neighborFinset v₂ \ {v₁, v₃}) ∪
    (Γstar.graph.neighborFinset v₆ \ {v₁, v₅})
  eq_Y : Y = {v₂, v₄, v₆} ∪ (Γstar.graph.neighborFinset v₁ \ {v₂, v₆}) ∪
    (Γstar.graph.neighborFinset v₃ \ {v₂, v₄})
  nadj_X₁_v₆ : ∀ u ∈ Γstar.graph.neighborFinset v₂ \ {v₁, v₃}, ¬ Γstar.graph.Adj u v₆
  nadj_X₂_v₂ : ∀ u ∈ Γstar.graph.neighborFinset v₆ \ {v₁, v₅}, ¬ Γstar.graph.Adj u v₂
  nadj_v₃_Y₁ : ∀ w ∈ Γstar.graph.neighborFinset v₁ \ {v₂, v₆}, ¬ Γstar.graph.Adj v₃ w
  nadj_v₁_Y₂ : ∀ z ∈ Γstar.graph.neighborFinset v₃ \ {v₂, v₄}, ¬ Γstar.graph.Adj v₁ z
  nadj_X₁_Y₁ : ∀ u ∈ Γstar.graph.neighborFinset v₂ \ {v₁, v₃},
    ∀ w ∈ Γstar.graph.neighborFinset v₁ \ {v₂, v₆}, ¬ Γstar.graph.Adj u w
  adj_X₁_v₄ : ∀ u ∈ Γstar.graph.neighborFinset v₂ \ {v₁, v₃}, Γstar.graph.Adj u v₄
  adj_X₂_v₄ : ∀ u ∈ Γstar.graph.neighborFinset v₆ \ {v₁, v₅}, Γstar.graph.Adj u v₄
  adj_v₅_Y₁ : ∀ w ∈ Γstar.graph.neighborFinset v₁ \ {v₂, v₆}, Γstar.graph.Adj v₅ w
  adj_v₅_Y₂ : ∀ z ∈ Γstar.graph.neighborFinset v₃ \ {v₂, v₄}, Γstar.graph.Adj v₅ z
  adj_X₁_Y₂ : ∀ u ∈ Γstar.graph.neighborFinset v₂ \ {v₁, v₃},
    ∀ z ∈ Γstar.graph.neighborFinset v₃ \ {v₂, v₄}, Γstar.graph.Adj u z
  adj_X₂_Y₁ : ∀ u ∈ Γstar.graph.neighborFinset v₆ \ {v₁, v₅},
    ∀ w ∈ Γstar.graph.neighborFinset v₁ \ {v₂, v₆}, Γstar.graph.Adj u w
  adj_X₂_Y₂ : ∀ u ∈ Γstar.graph.neighborFinset v₆ \ {v₁, v₅},
    ∀ z ∈ Γstar.graph.neighborFinset v₃ \ {v₂, v₄}, Γstar.graph.Adj u z
  eq_x_X₁ : ∀ u ∈ Γstar.graph.neighborFinset v₂ \ {v₁, v₃}, x u = x v₃
  eq_x_X₂ : ∀ u ∈ Γstar.graph.neighborFinset v₆ \ {v₁, v₅}, x u = x v₅
  eq_x_Y₁ : ∀ w ∈ Γstar.graph.neighborFinset v₁ \ {v₂, v₆}, x w = x v₆
  eq_x_Y₂ : ∀ z ∈ Γstar.graph.neighborFinset v₃ \ {v₂, v₄}, x z = x v₄
  sum_x_Y : x v₂ + x v₆ = x v₄
  sum_x_X : x v₁ + x v₃ = x v₅

private lemma mk_sixCycleData
    {V : Type*} [Fintype V] [DecidableEq V]
    {Γstar : SignedSimpleGraph V} [DecidableRel Γstar.graph.Adj] {r s : ℕ}
    (hcls : Γstar.InExtremalClass r s)
    (hmax : ∀ Γ' : SignedSimpleGraph V, Γ'.InExtremalClass r s → Γ'.index ≤ Γstar.index)
    {X Y : Finset V} (hdisj : Disjoint X Y)
    (huniv : (X : Set V) ∪ (Y : Set V) = Set.univ)
    (hX : X.card = r) (hY : Y.card = s)
    (hbip : Γstar.graph.IsBipartiteWith (X : Set V) (Y : Set V))
    {x : V → ℝ} (hx_nn : ∀ v, 0 ≤ x v) (hx1 : x ⬝ᵥ x = 1)
    (hx_eig : Γstar.adjMatrix *ᵥ x = Γstar.index • x)
    {v₁ v₂ v₃ v₄ v₅ v₆ : V} (hv₁X : v₁ ∈ X) (hv₂Y : v₂ ∈ Y)
    {h₁₂ : Γstar.graph.Adj v₁ v₂} {h₂₃ : Γstar.graph.Adj v₂ v₃}
    {h₃₄ : Γstar.graph.Adj v₃ v₄} {h₄₅ : Γstar.graph.Adj v₄ v₅}
    {h₅₆ : Γstar.graph.Adj v₅ v₆} {h₆₁ : Γstar.graph.Adj v₆ v₁}
    (hC_neg : Γstar.IsNegCycle
      (.cons h₁₂ (.cons h₂₃ (.cons h₃₄ (.cons h₄₅ (.cons h₅₆ (.cons h₆₁ .nil)))))))
    (hC_chord : (SimpleGraph.Walk.cons h₁₂
      (.cons h₂₃ (.cons h₃₄ (.cons h₄₅ (.cons h₅₆ (.cons h₆₁ .nil)))))).IsChordless)
    (hneg_iff : ∀ a b : V, Γstar.IsNegEdge a b ↔ s(a, b) = s(v₁, v₂))
    (hpos_out : ∀ v : V, v ≠ v₁ → v ≠ v₂ → 0 < x v) :
    SixCycleData Γstar X Y x v₁ v₂ v₃ v₄ v₅ v₆ := by
  have hx_ne : x ≠ 0 := fun h0 ↦ by simp [h0] at hx1
  have hXY : ∀ a ∈ X, ∀ b ∈ Y, a ≠ b :=
    fun a ha b hb h ↦ Finset.disjoint_left.mp hdisj ha (h ▸ hb)
  have hnodup : [v₂, v₃, v₄, v₅, v₆, v₁].Nodup := hC_neg.1.support_nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false] at hnodup
  obtain ⟨hn₂, hn₃, hn₄, hn₅, hn₆, -⟩ := hnodup
  have hv₃X : v₃ ∈ X := hbip.symm.mem_of_mem_adj hv₂Y h₂₃
  have hv₄Y : v₄ ∈ Y := hbip.mem_of_mem_adj hv₃X h₃₄
  have hv₅X : v₅ ∈ X := hbip.symm.mem_of_mem_adj hv₄Y h₄₅
  have hv₆Y : v₆ ∈ Y := hbip.mem_of_mem_adj hv₅X h₅₆
  have hv₁₃ : v₁ ≠ v₃ := fun h ↦ hn₃ (Or.inr (Or.inr (Or.inr h.symm)))
  have hv₁₅ : v₁ ≠ v₅ := fun h ↦ hn₅ (Or.inr h.symm)
  have hv₃₅ : v₃ ≠ v₅ := fun h ↦ hn₃ (Or.inr (Or.inl h))
  have hv₂₄ : v₂ ≠ v₄ := fun h ↦ hn₂ (Or.inr (Or.inl h))
  have hv₂₆ : v₂ ≠ v₆ := fun h ↦ hn₂ (Or.inr (Or.inr (Or.inr (Or.inl h))))
  have hv₄₆ : v₄ ≠ v₆ := fun h ↦ hn₄ (Or.inr (Or.inl h))
  have check_chord : ∀ a b : V,
      a ∈ ({v₁, v₃, v₅} : Set V) → b ∈ ({v₂, v₄, v₆} : Set V) →
      s(a, b) ≠ s(v₁, v₂) → s(a, b) ≠ s(v₂, v₃) → s(a, b) ≠ s(v₃, v₄) →
      s(a, b) ≠ s(v₄, v₅) → s(a, b) ≠ s(v₅, v₆) → s(a, b) ≠ s(v₆, v₁) →
      ¬ Γstar.graph.Adj a b := fun a b ha hb e1 e2 e3 e4 e5 e6 hadj ↦ by
    have ha_s : a ∈ (SimpleGraph.Walk.cons h₁₂
        (.cons h₂₃ (.cons h₃₄ (.cons h₄₅ (.cons h₅₆ (.cons h₆₁ .nil)))))).support := by
      rcases ha with rfl | rfl | rfl <;> simp
    have hb_s : b ∈ (SimpleGraph.Walk.cons h₁₂
        (.cons h₂₃ (.cons h₃₄ (.cons h₄₅ (.cons h₅₆ (.cons h₆₁ .nil)))))).support := by
      rcases hb with rfl | rfl | rfl <;> simp
    have hm := hC_chord.mem_edges ha_s hb_s hadj
    simp only [SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hm
    rcases hm with h | h | h | h | h | h
    exacts [e1 h, e2 h, e3 h, e4 h, e5 h, e6 h]
  have hnadj₁₄ : ¬ Γstar.graph.Adj v₁ v₄ := check_chord v₁ v₄ (by simp) (by simp)
    (fun h ↦ hv₂₄ (sym2_eq_bipartite_same hdisj hv₁X hv₄Y hv₁X hv₂Y h).2.symm)
    (fun h ↦ hv₁₃ (sym2_eq_bipartite_swap hdisj hv₁X hv₄Y hv₂Y hv₃X h).1)
    (fun h ↦ hv₁₃ (sym2_eq_bipartite_same hdisj hv₁X hv₄Y hv₃X hv₄Y h).1)
    (fun h ↦ hv₁₅ (sym2_eq_bipartite_swap hdisj hv₁X hv₄Y hv₄Y hv₅X h).1)
    (fun h ↦ hv₁₅ (sym2_eq_bipartite_same hdisj hv₁X hv₄Y hv₅X hv₆Y h).1)
    (fun h ↦ hv₄₆ (sym2_eq_bipartite_swap hdisj hv₁X hv₄Y hv₆Y hv₁X h).2)
  have hnadj₃₆ : ¬ Γstar.graph.Adj v₃ v₆ := check_chord v₃ v₆ (by simp) (by simp)
    (fun h ↦ hv₁₃ (sym2_eq_bipartite_same hdisj hv₃X hv₆Y hv₁X hv₂Y h).1.symm)
    (fun h ↦ hv₂₆ (sym2_eq_bipartite_swap hdisj hv₃X hv₆Y hv₂Y hv₃X h).2.symm)
    (fun h ↦ hv₄₆ (sym2_eq_bipartite_same hdisj hv₃X hv₆Y hv₃X hv₄Y h).2.symm)
    (fun h ↦ hv₃₅ (sym2_eq_bipartite_swap hdisj hv₃X hv₆Y hv₄Y hv₅X h).1)
    (fun h ↦ hv₃₅ (sym2_eq_bipartite_same hdisj hv₃X hv₆Y hv₅X hv₆Y h).1)
    (fun h ↦ hv₁₃ (sym2_eq_bipartite_swap hdisj hv₃X hv₆Y hv₆Y hv₁X h).1.symm)
  have hnadj₅₂ : ¬ Γstar.graph.Adj v₅ v₂ := check_chord v₅ v₂ (by simp) (by simp)
    (fun h ↦ hv₁₅ (sym2_eq_bipartite_same hdisj hv₅X hv₂Y hv₁X hv₂Y h).1.symm)
    (fun h ↦ hv₃₅ (sym2_eq_bipartite_swap hdisj hv₅X hv₂Y hv₂Y hv₃X h).1.symm)
    (fun h ↦ hv₂₄ (sym2_eq_bipartite_same hdisj hv₅X hv₂Y hv₃X hv₄Y h).2)
    (fun h ↦ hv₂₄ (sym2_eq_bipartite_swap hdisj hv₅X hv₂Y hv₄Y hv₅X h).2)
    (fun h ↦ hv₂₆ (sym2_eq_bipartite_same hdisj hv₅X hv₂Y hv₅X hv₆Y h).2)
    (fun h ↦ hv₁₅ (sym2_eq_bipartite_swap hdisj hv₅X hv₂Y hv₆Y hv₁X h).1.symm)
  have adj_of_no_k22 : ∀ a b : V, a ∈ X → b ∈ Y → a ≠ v₁ → b ≠ v₂ →
      ¬ (Γstar.graph.Adj v₁ b ∧ Γstar.graph.Adj a v₂) → Γstar.graph.Adj a b := by
    intro a b haX hbY ha₁ hb₂ hno
    by_contra hnadj
    have hcls' := inExtremalClass_addPosEdge_of_unique_negEdge hcls hdisj huniv hX hY hbip
      hv₁X hv₂Y h₁₂ hneg_iff haX hbY ha₁ hb₂ hnadj hno
    have hpos_a : 0 < x a := hpos_out a ha₁ (hXY a haX v₂ hv₂Y)
    have hlt := Γstar.index_lt_addPosEdge hx_ne hx_eig
      (mul_nonneg (hx_nn a) (hx_nn b)) (Or.inl hpos_a.ne') (hXY a haX b hbY) hnadj
    linarith [hmax _ hcls']
  have index_pos : 0 < Γstar.index := by
    have hx₄_pos : 0 < x v₄ := hpos_out v₄ (hXY v₁ hv₁X v₄ hv₄Y).symm hv₂₄.symm
    have hx₃_pos : 0 < x v₃ := hpos_out v₃ hv₁₃.symm (hXY v₃ hv₃X v₂ hv₂Y)
    have hterm_nn : ∀ u : V, 0 ≤ Γstar.adjMatrix v₄ u * x u := fun u ↦ by
      by_cases hadj : Γstar.graph.Adj v₄ u
      · have hs : s(v₄, u) ≠ s(v₁, v₂) := by
          rw [ne_eq, Sym2.eq_iff]; rintro (⟨h41, -⟩ | ⟨h42, -⟩)
          exacts [hXY v₁ hv₁X v₄ hv₄Y h41.symm, hv₂₄ h42.symm]
        rw [adjMatrix_eq_one_of_adj_sym2_ne hneg_iff hadj hs, one_mul]; exact hx_nn u
      · rw [Γstar.adjMatrix_apply_of_not_adj hadj, zero_mul]
    have hv₄₃_one : Γstar.adjMatrix v₄ v₃ = 1 :=
      adjMatrix_eq_one_of_adj_sym2_ne hneg_iff h₃₄.symm
        (fun h ↦ hv₁₃ (sym2_eq_bipartite_swap hdisj hv₁X hv₂Y hv₄Y hv₃X h.symm).1)
    have hsum_pos : 0 < ∑ u : V, Γstar.adjMatrix v₄ u * x u :=
      lt_of_lt_of_le (by rw [hv₄₃_one, one_mul]; exact hx₃_pos)
        (Finset.single_le_sum (fun u _ ↦ hterm_nn u) (Finset.mem_univ v₃))
    have heig₄ : Γstar.index * x v₄ = ∑ u : V, Γstar.adjMatrix v₄ u * x u := by
      simpa [Matrix.mulVec, dotProduct] using (congrFun hx_eig v₄).symm
    nlinarith
  let X₁ := Γstar.graph.neighborFinset v₂ \ {v₁, v₃}
  let X₂ := Γstar.graph.neighborFinset v₆ \ {v₁, v₅}
  let Y₁ := Γstar.graph.neighborFinset v₁ \ {v₂, v₆}
  let Y₂ := Γstar.graph.neighborFinset v₃ \ {v₂, v₄}
  have mem_nf : ∀ {a b : V}, a ∈ Γstar.graph.neighborFinset b ↔ Γstar.graph.Adj b a := by
    simp [SimpleGraph.mem_neighborFinset]
  have sub_X₁ : X₁ ⊆ X \ {v₁, v₃, v₅} := fun u hu ↦ by
    obtain ⟨hu_adj, hu_ne⟩ := Finset.mem_sdiff.mp hu; rw [mem_nf] at hu_adj
    refine Finset.mem_sdiff.mpr ⟨hbip.symm.mem_of_mem_adj hv₂Y hu_adj, ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu_ne ⊢
    rintro (rfl | rfl | rfl); exacts [hu_ne (Or.inl rfl), hu_ne (Or.inr rfl), hnadj₅₂ hu_adj.symm]
  have sub_X₂ : X₂ ⊆ X \ {v₁, v₃, v₅} := fun u hu ↦ by
    obtain ⟨hu_adj, hu_ne⟩ := Finset.mem_sdiff.mp hu; rw [mem_nf] at hu_adj
    refine Finset.mem_sdiff.mpr ⟨hbip.symm.mem_of_mem_adj hv₆Y hu_adj, ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu_ne ⊢
    rintro (rfl | rfl | rfl); exacts [hu_ne (Or.inl rfl), hnadj₃₆ hu_adj.symm, hu_ne (Or.inr rfl)]
  have sub_Y₁ : Y₁ ⊆ Y \ {v₂, v₄, v₆} := fun w hw ↦ by
    obtain ⟨hw_adj, hw_ne⟩ := Finset.mem_sdiff.mp hw; rw [mem_nf] at hw_adj
    refine Finset.mem_sdiff.mpr ⟨hbip.mem_of_mem_adj hv₁X hw_adj, ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw_ne ⊢
    rintro (rfl | rfl | rfl); exacts [hw_ne (Or.inl rfl), hnadj₁₄ hw_adj, hw_ne (Or.inr rfl)]
  have sub_Y₂ : Y₂ ⊆ Y \ {v₂, v₄, v₆} := fun z hz ↦ by
    obtain ⟨hz_adj, hz_ne⟩ := Finset.mem_sdiff.mp hz; rw [mem_nf] at hz_adj
    refine Finset.mem_sdiff.mpr ⟨hbip.mem_of_mem_adj hv₃X hz_adj, ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz_ne ⊢
    rintro (rfl | rfl | rfl); exacts [hz_ne (Or.inl rfl), hz_ne (Or.inr rfl), hnadj₃₆ hz_adj]
  have disj_X : Disjoint X₁ X₂ := Finset.disjoint_left.mpr fun u hu₁ hu₂ ↦ by
    have hu₁_ne : u ≠ v₁ := by
      have hm := (Finset.mem_sdiff.mp (sub_X₁ hu₁)).2
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm; exact hm.1
    exact not_adj_of_isNegC4Free_unique_negEdge hcls.isNegC4Free h₁₂ hneg_iff hv₂₆.symm hu₁_ne
      h₆₁.symm (mem_nf.mp (Finset.mem_sdiff.mp hu₁).1) (mem_nf.mp (Finset.mem_sdiff.mp hu₂).1)
  have disj_Y : Disjoint Y₁ Y₂ := Finset.disjoint_left.mpr fun w hw₁ hw₂ ↦ by
    have hw₂_ne : w ≠ v₂ := by
      have hm := (Finset.mem_sdiff.mp (sub_Y₁ hw₁)).2
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm; exact hm.1
    exact not_adj_of_isNegC4Free_unique_negEdge hcls.isNegC4Free h₁₂ hneg_iff hw₂_ne hv₁₃.symm
      (mem_nf.mp (Finset.mem_sdiff.mp hw₁).1) h₂₃ (mem_nf.mp (Finset.mem_sdiff.mp hw₂).1).symm
  have eq_X : X = {v₁, v₃, v₅} ∪ X₁ ∪ X₂ := by
    refine Finset.Subset.antisymm (fun u huX ↦ ?_) ?_
    · by_cases hu_base : u ∈ ({v₁, v₃, v₅} : Finset V) ∪ X₁
      · exact Finset.mem_union_left _ hu_base
      · simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at hu_base
        obtain ⟨⟨hu₁, hu₃, hu₅⟩, huX₁⟩ := hu_base
        have hnadj_u₂ : ¬ Γstar.graph.Adj u v₂ := fun hadj ↦
          huX₁ (Finset.mem_sdiff.mpr ⟨mem_nf.mpr hadj.symm, by simp [hu₁, hu₃]⟩)
        have hadj_u₆ : Γstar.graph.Adj u v₆ :=
          adj_of_no_k22 u v₆ huX hv₆Y hu₁ hv₂₆.symm (fun ⟨_, h⟩ ↦ hnadj_u₂ h)
        exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr
          ⟨mem_nf.mpr hadj_u₆.symm, by simp [hu₁, hu₅]⟩)
    · rw [Finset.union_assoc]
      refine Finset.union_subset ?_ (Finset.union_subset
        ((sub_X₁).trans (Finset.sdiff_subset)) ((sub_X₂).trans (Finset.sdiff_subset)))
      intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl; exacts [hv₁X, hv₃X, hv₅X]
  have eq_Y : Y = {v₂, v₄, v₆} ∪ Y₁ ∪ Y₂ := by
    refine Finset.Subset.antisymm (fun w hwY ↦ ?_) ?_
    · by_cases hw_base : w ∈ ({v₂, v₄, v₆} : Finset V) ∪ Y₁
      · exact Finset.mem_union_left _ hw_base
      · simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at hw_base
        obtain ⟨⟨hw₂, hw₄, hw₆⟩, hwY₁⟩ := hw_base
        have hnadj_1w : ¬ Γstar.graph.Adj v₁ w := fun hadj ↦
          hwY₁ (Finset.mem_sdiff.mpr ⟨mem_nf.mpr hadj, by simp [hw₂, hw₆]⟩)
        have hadj_3w : Γstar.graph.Adj v₃ w :=
          adj_of_no_k22 v₃ w hv₃X hwY hv₁₃.symm hw₂ (fun ⟨h, _⟩ ↦ hnadj_1w h)
        exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr
          ⟨mem_nf.mpr hadj_3w, by simp [hw₂, hw₄]⟩)
    · rw [Finset.union_assoc]
      refine Finset.union_subset ?_ (Finset.union_subset
        ((sub_Y₁).trans (Finset.sdiff_subset)) ((sub_Y₂).trans (Finset.sdiff_subset)))
      intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl; exacts [hv₂Y, hv₄Y, hv₆Y]
  have nadj_X₁_v₆ : ∀ u ∈ X₁, ¬ Γstar.graph.Adj u v₆ := fun u hu hadj ↦ by
    have hm := (Finset.mem_sdiff.mp (sub_X₁ hu)).2
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
    exact Finset.disjoint_left.mp disj_X hu (Finset.mem_sdiff.mpr
      ⟨mem_nf.mpr hadj.symm, by simp [hm.1, hm.2.2]⟩)
  have nadj_X₂_v₂ : ∀ u ∈ X₂, ¬ Γstar.graph.Adj u v₂ := fun u hu hadj ↦ by
    have hm := (Finset.mem_sdiff.mp (sub_X₂ hu)).2
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
    exact Finset.disjoint_left.mp disj_X.symm hu (Finset.mem_sdiff.mpr
      ⟨mem_nf.mpr hadj.symm, by simp [hm.1, hm.2.1]⟩)
  have nadj_v₃_Y₁ : ∀ w ∈ Y₁, ¬ Γstar.graph.Adj v₃ w := fun w hw hadj ↦ by
    have hm := (Finset.mem_sdiff.mp (sub_Y₁ hw)).2
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
    exact Finset.disjoint_left.mp disj_Y hw (Finset.mem_sdiff.mpr
      ⟨mem_nf.mpr hadj, by simp [hm.1, hm.2.1]⟩)
  have nadj_v₁_Y₂ : ∀ z ∈ Y₂, ¬ Γstar.graph.Adj v₁ z := fun z hz hadj ↦ by
    have hm := (Finset.mem_sdiff.mp (sub_Y₂ hz)).2
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
    exact Finset.disjoint_left.mp disj_Y.symm hz (Finset.mem_sdiff.mpr
      ⟨mem_nf.mpr hadj, by simp [hm.1, hm.2.2]⟩)
  have X₁_ne₁ : ∀ u ∈ X₁, u ∈ X ∧ u ≠ v₁ := fun u hu ↦ by
    obtain ⟨huX, h⟩ := Finset.mem_sdiff.mp (sub_X₁ hu)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h; exact ⟨huX, h.1⟩
  have X₂_ne₁ : ∀ u ∈ X₂, u ∈ X ∧ u ≠ v₁ := fun u hu ↦ by
    obtain ⟨huX, h⟩ := Finset.mem_sdiff.mp (sub_X₂ hu)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h; exact ⟨huX, h.1⟩
  have Y₁_ne₂ : ∀ w ∈ Y₁, w ∈ Y ∧ w ≠ v₂ := fun w hw ↦ by
    obtain ⟨hwY, h⟩ := Finset.mem_sdiff.mp (sub_Y₁ hw)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h; exact ⟨hwY, h.1⟩
  have Y₂_ne₂ : ∀ z ∈ Y₂, z ∈ Y ∧ z ≠ v₂ := fun z hz ↦ by
    obtain ⟨hzY, h⟩ := Finset.mem_sdiff.mp (sub_Y₂ hz)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h; exact ⟨hzY, h.1⟩
  have nadj_X₁_Y₁ : ∀ u ∈ X₁, ∀ w ∈ Y₁, ¬ Γstar.graph.Adj u w := fun u hu w hw hadj ↦
    not_adj_of_isNegC4Free_unique_negEdge hcls.isNegC4Free h₁₂ hneg_iff (Y₁_ne₂ w hw).2
      (X₁_ne₁ u hu).2 (mem_nf.mp (Finset.mem_sdiff.mp hw).1)
      (mem_nf.mp (Finset.mem_sdiff.mp hu).1) hadj.symm
  have adj_X₁_v₄ : ∀ u ∈ X₁, Γstar.graph.Adj u v₄ := fun u hu ↦
    adj_of_no_k22 u v₄ (X₁_ne₁ u hu).1 hv₄Y (X₁_ne₁ u hu).2 hv₂₄.symm (fun ⟨h, _⟩ ↦ hnadj₁₄ h)
  have adj_X₂_v₄ : ∀ u ∈ X₂, Γstar.graph.Adj u v₄ := fun u hu ↦
    adj_of_no_k22 u v₄ (X₂_ne₁ u hu).1 hv₄Y (X₂_ne₁ u hu).2 hv₂₄.symm (fun ⟨h, _⟩ ↦ hnadj₁₄ h)
  have adj_v₅_Y₁ : ∀ w ∈ Y₁, Γstar.graph.Adj v₅ w := fun w hw ↦
    adj_of_no_k22 v₅ w hv₅X (Y₁_ne₂ w hw).1 hv₁₅.symm (Y₁_ne₂ w hw).2 (fun ⟨_, h⟩ ↦ hnadj₅₂ h)
  have adj_v₅_Y₂ : ∀ z ∈ Y₂, Γstar.graph.Adj v₅ z := fun z hz ↦
    adj_of_no_k22 v₅ z hv₅X (Y₂_ne₂ z hz).1 hv₁₅.symm (Y₂_ne₂ z hz).2 (fun ⟨_, h⟩ ↦ hnadj₅₂ h)
  have adj_X₁_Y₂ : ∀ u ∈ X₁, ∀ z ∈ Y₂, Γstar.graph.Adj u z := fun u hu z hz ↦
    adj_of_no_k22 u z (X₁_ne₁ u hu).1 (Y₂_ne₂ z hz).1 (X₁_ne₁ u hu).2 (Y₂_ne₂ z hz).2
      (fun ⟨h, _⟩ ↦ nadj_v₁_Y₂ z hz h)
  have adj_X₂_Y₁ : ∀ u ∈ X₂, ∀ w ∈ Y₁, Γstar.graph.Adj u w := fun u hu w hw ↦
    adj_of_no_k22 u w (X₂_ne₁ u hu).1 (Y₁_ne₂ w hw).1 (X₂_ne₁ u hu).2 (Y₁_ne₂ w hw).2
      (fun ⟨_, h⟩ ↦ nadj_X₂_v₂ u hu h)
  have adj_X₂_Y₂ : ∀ u ∈ X₂, ∀ z ∈ Y₂, Γstar.graph.Adj u z := fun u hu z hz ↦
    adj_of_no_k22 u z (X₂_ne₁ u hu).1 (Y₂_ne₂ z hz).1 (X₂_ne₁ u hu).2 (Y₂_ne₂ z hz).2
      (fun ⟨h, _⟩ ↦ nadj_v₁_Y₂ z hz h)
  have pos_entry_X : ∀ a ∈ X, ∀ b ∈ Y, a ≠ v₁ → Γstar.graph.Adj a b →
      Γstar.adjMatrix a b = 1 := fun a haX b hbY ha₁ hadj ↦
    adjMatrix_eq_one_of_adj_sym2_ne hneg_iff hadj
      (fun h ↦ ha₁ (sym2_eq_bipartite_same hdisj haX hbY hv₁X hv₂Y h).1)
  have pos_entry_Y : ∀ b ∈ Y, ∀ a ∈ X, b ≠ v₂ → Γstar.graph.Adj b a →
      Γstar.adjMatrix b a = 1 := fun b hbY a haX hb₂ hadj ↦
    adjMatrix_eq_one_of_adj_sym2_ne hneg_iff hadj
      (fun h ↦ hb₂ (sym2_eq_bipartite_swap hdisj hv₁X hv₂Y hbY haX h.symm).2.symm)
  have not_adj_XX : ∀ a₁ ∈ X, ∀ a₂ ∈ X, ¬ Γstar.graph.Adj a₁ a₂ := fun a₁ ha₁ a₂ ha₂ h ↦
    Finset.disjoint_left.mp hdisj ha₂ (hbip.mem_of_mem_adj ha₁ h)
  have not_adj_YY : ∀ b₁ ∈ Y, ∀ b₂ ∈ Y, ¬ Γstar.graph.Adj b₁ b₂ := fun b₁ hb₁ b₂ hb₂ h ↦
    Finset.disjoint_left.mp hdisj (hbip.symm.mem_of_mem_adj hb₁ h) hb₂
  have eig_eq_of_row_eq : ∀ u v : V, (∀ q : V, Γstar.adjMatrix u q = Γstar.adjMatrix v q) →
      x u = x v := fun u v hrow ↦ by
    have hu_eig : Γstar.index * x u = ∑ q : V, Γstar.adjMatrix u q * x q := by
      simpa [Matrix.mulVec, dotProduct] using (congrFun hx_eig u).symm
    have hv_eig : Γstar.index * x v = ∑ q : V, Γstar.adjMatrix v q * x q := by
      simpa [Matrix.mulVec, dotProduct] using (congrFun hx_eig v).symm
    have hsum : ∑ q : V, Γstar.adjMatrix u q * x q = ∑ q : V, Γstar.adjMatrix v q * x q :=
      Finset.sum_congr rfl fun q _ ↦ by rw [hrow q]
    exact mul_left_cancel₀ index_pos.ne' (hu_eig.trans (hsum.trans hv_eig.symm))
  have eq_x_X₁ : ∀ u ∈ X₁, x u = x v₃ := fun u hu ↦ by
    obtain ⟨huX, hu₁⟩ := X₁_ne₁ u hu
    refine eig_eq_of_row_eq u v₃ fun q ↦ ?_
    rcases huniv ▸ Set.mem_univ q with hqX | hqY
    · rw [Γstar.adjMatrix_apply_of_not_adj (not_adj_XX u huX q hqX),
        Γstar.adjMatrix_apply_of_not_adj (not_adj_XX v₃ hv₃X q hqX)]
    · change q ∈ Y at hqY; rw [eq_Y] at hqY
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hqY
      rcases hqY with ((hq2 | hq4 | hq6) | hqY₁) | hqY₂
      · rw [hq2, pos_entry_X u huX v₂ hv₂Y hu₁ (mem_nf.mp (Finset.mem_sdiff.mp hu).1).symm,
          pos_entry_X v₃ hv₃X v₂ hv₂Y hv₁₃.symm h₂₃.symm]
      · rw [hq4, pos_entry_X u huX v₄ hv₄Y hu₁ (adj_X₁_v₄ u hu),
          pos_entry_X v₃ hv₃X v₄ hv₄Y hv₁₃.symm h₃₄]
      · rw [hq6, Γstar.adjMatrix_apply_of_not_adj (nadj_X₁_v₆ u hu),
          Γstar.adjMatrix_apply_of_not_adj hnadj₃₆]
      · rw [Γstar.adjMatrix_apply_of_not_adj (nadj_X₁_Y₁ u hu q hqY₁),
          Γstar.adjMatrix_apply_of_not_adj (nadj_v₃_Y₁ q hqY₁)]
      · have hqY' : q ∈ Y := (Y₂_ne₂ q hqY₂).1
        rw [pos_entry_X u huX q hqY' hu₁ (adj_X₁_Y₂ u hu q hqY₂),
          pos_entry_X v₃ hv₃X q hqY' hv₁₃.symm (mem_nf.mp (Finset.mem_sdiff.mp hqY₂).1)]
  have eq_x_X₂ : ∀ u ∈ X₂, x u = x v₅ := fun u hu ↦ by
    obtain ⟨huX, hu₁⟩ := X₂_ne₁ u hu
    refine eig_eq_of_row_eq u v₅ fun q ↦ ?_
    rcases huniv ▸ Set.mem_univ q with hqX | hqY
    · rw [Γstar.adjMatrix_apply_of_not_adj (not_adj_XX u huX q hqX),
        Γstar.adjMatrix_apply_of_not_adj (not_adj_XX v₅ hv₅X q hqX)]
    · change q ∈ Y at hqY; rw [eq_Y] at hqY
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hqY
      rcases hqY with ((hq2 | hq4 | hq6) | hqY₁) | hqY₂
      · rw [hq2, Γstar.adjMatrix_apply_of_not_adj (nadj_X₂_v₂ u hu),
          Γstar.adjMatrix_apply_of_not_adj hnadj₅₂]
      · rw [hq4, pos_entry_X u huX v₄ hv₄Y hu₁ (adj_X₂_v₄ u hu),
          pos_entry_X v₅ hv₅X v₄ hv₄Y hv₁₅.symm h₄₅.symm]
      · rw [hq6, pos_entry_X u huX v₆ hv₆Y hu₁ (mem_nf.mp (Finset.mem_sdiff.mp hu).1).symm,
          pos_entry_X v₅ hv₅X v₆ hv₆Y hv₁₅.symm h₅₆]
      · have hqY' : q ∈ Y := (Y₁_ne₂ q hqY₁).1
        rw [pos_entry_X u huX q hqY' hu₁ (adj_X₂_Y₁ u hu q hqY₁),
          pos_entry_X v₅ hv₅X q hqY' hv₁₅.symm (adj_v₅_Y₁ q hqY₁)]
      · have hqY' : q ∈ Y := (Y₂_ne₂ q hqY₂).1
        rw [pos_entry_X u huX q hqY' hu₁ (adj_X₂_Y₂ u hu q hqY₂),
          pos_entry_X v₅ hv₅X q hqY' hv₁₅.symm (adj_v₅_Y₂ q hqY₂)]
  have eq_x_Y₁ : ∀ w ∈ Y₁, x w = x v₆ := fun w hw ↦ by
    obtain ⟨hwY, hw₂⟩ := Y₁_ne₂ w hw
    refine eig_eq_of_row_eq w v₆ fun q ↦ ?_
    rcases huniv ▸ Set.mem_univ q with hqX | hqY
    · change q ∈ X at hqX; rw [eq_X] at hqX
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hqX
      rcases hqX with ((hq1 | hq3 | hq5) | hqX₁) | hqX₂
      · rw [hq1, pos_entry_Y w hwY v₁ hv₁X hw₂ (mem_nf.mp (Finset.mem_sdiff.mp hw).1).symm,
          pos_entry_Y v₆ hv₆Y v₁ hv₁X hv₂₆.symm h₆₁]
      · rw [hq3, Γstar.adjMatrix_apply_of_not_adj (fun h ↦ nadj_v₃_Y₁ w hw h.symm),
          Γstar.adjMatrix_apply_of_not_adj (fun h ↦ hnadj₃₆ h.symm)]
      · rw [hq5, pos_entry_Y w hwY v₅ hv₅X hw₂ (adj_v₅_Y₁ w hw).symm,
          pos_entry_Y v₆ hv₆Y v₅ hv₅X hv₂₆.symm h₅₆.symm]
      · rw [Γstar.adjMatrix_apply_of_not_adj (fun h ↦ nadj_X₁_Y₁ q hqX₁ w hw h.symm),
          Γstar.adjMatrix_apply_of_not_adj (fun h ↦ nadj_X₁_v₆ q hqX₁ h.symm)]
      · have hqX' : q ∈ X := (X₂_ne₁ q hqX₂).1
        rw [pos_entry_Y w hwY q hqX' hw₂ (adj_X₂_Y₁ q hqX₂ w hw).symm,
          pos_entry_Y v₆ hv₆Y q hqX' hv₂₆.symm (mem_nf.mp (Finset.mem_sdiff.mp hqX₂).1)]
    · rw [Γstar.adjMatrix_apply_of_not_adj (not_adj_YY w hwY q hqY),
        Γstar.adjMatrix_apply_of_not_adj (not_adj_YY v₆ hv₆Y q hqY)]
  have eq_x_Y₂ : ∀ z ∈ Y₂, x z = x v₄ := fun z hz ↦ by
    obtain ⟨hzY, hz₂⟩ := Y₂_ne₂ z hz
    refine eig_eq_of_row_eq z v₄ fun q ↦ ?_
    rcases huniv ▸ Set.mem_univ q with hqX | hqY
    · change q ∈ X at hqX; rw [eq_X] at hqX
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hqX
      rcases hqX with ((hq1 | hq3 | hq5) | hqX₁) | hqX₂
      · rw [hq1, Γstar.adjMatrix_apply_of_not_adj (fun h ↦ nadj_v₁_Y₂ z hz h.symm),
          Γstar.adjMatrix_apply_of_not_adj (fun h ↦ hnadj₁₄ h.symm)]
      · rw [hq3, pos_entry_Y z hzY v₃ hv₃X hz₂ (mem_nf.mp (Finset.mem_sdiff.mp hz).1).symm,
          pos_entry_Y v₄ hv₄Y v₃ hv₃X hv₂₄.symm h₃₄.symm]
      · rw [hq5, pos_entry_Y z hzY v₅ hv₅X hz₂ (adj_v₅_Y₂ z hz).symm,
          pos_entry_Y v₄ hv₄Y v₅ hv₅X hv₂₄.symm h₄₅]
      · have hqX' : q ∈ X := (X₁_ne₁ q hqX₁).1
        rw [pos_entry_Y z hzY q hqX' hz₂ (adj_X₁_Y₂ q hqX₁ z hz).symm,
          pos_entry_Y v₄ hv₄Y q hqX' hv₂₄.symm (adj_X₁_v₄ q hqX₁).symm]
      · have hqX' : q ∈ X := (X₂_ne₁ q hqX₂).1
        rw [pos_entry_Y z hzY q hqX' hz₂ (adj_X₂_Y₂ q hqX₂ z hz).symm,
          pos_entry_Y v₄ hv₄Y q hqX' hv₂₄.symm (adj_X₂_v₄ q hqX₂).symm]
    · rw [Γstar.adjMatrix_apply_of_not_adj (not_adj_YY z hzY q hqY),
        Γstar.adjMatrix_apply_of_not_adj (not_adj_YY v₄ hv₄Y q hqY)]
  have sum_row_Y : ∀ q : V,
      Γstar.adjMatrix v₂ q + Γstar.adjMatrix v₆ q = Γstar.adjMatrix v₄ q := fun q ↦ by
    rcases huniv ▸ Set.mem_univ q with hqX | hqY
    · change q ∈ X at hqX; rw [eq_X] at hqX
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hqX
      rcases hqX with ((hq1 | hq3 | hq5) | hqX₁) | hqX₂
      · rw [hq1, Γstar.adjMatrix_apply_of_isNegEdge ((hneg_iff v₂ v₁).mpr Sym2.eq_swap),
          pos_entry_Y v₆ hv₆Y v₁ hv₁X hv₂₆.symm h₆₁,
          Γstar.adjMatrix_apply_of_not_adj (fun h ↦ hnadj₁₄ h.symm)]; ring
      · rw [hq3, adjMatrix_eq_one_of_adj_sym2_ne hneg_iff h₂₃
            (fun h ↦ hv₁₃ (sym2_eq_bipartite_swap hdisj hv₁X hv₂Y hv₂Y hv₃X h.symm).1),
          Γstar.adjMatrix_apply_of_not_adj (fun h ↦ hnadj₃₆ h.symm),
          pos_entry_Y v₄ hv₄Y v₃ hv₃X hv₂₄.symm h₃₄.symm]; ring
      · rw [hq5, Γstar.adjMatrix_apply_of_not_adj (fun h ↦ hnadj₅₂ h.symm),
          pos_entry_Y v₆ hv₆Y v₅ hv₅X hv₂₆.symm h₅₆.symm,
          pos_entry_Y v₄ hv₄Y v₅ hv₅X hv₂₄.symm h₄₅]; ring
      · obtain ⟨hqX', hq₁⟩ := X₁_ne₁ q hqX₁
        rw [adjMatrix_eq_one_of_adj_sym2_ne hneg_iff (mem_nf.mp (Finset.mem_sdiff.mp hqX₁).1)
            (fun h ↦ hq₁ (sym2_eq_bipartite_swap hdisj hv₁X hv₂Y hv₂Y hqX' h.symm).1.symm),
          Γstar.adjMatrix_apply_of_not_adj (fun h ↦ nadj_X₁_v₆ q hqX₁ h.symm),
          pos_entry_Y v₄ hv₄Y q hqX' hv₂₄.symm (adj_X₁_v₄ q hqX₁).symm]; ring
      · have hqX' : q ∈ X := (X₂_ne₁ q hqX₂).1
        rw [Γstar.adjMatrix_apply_of_not_adj (fun h ↦ nadj_X₂_v₂ q hqX₂ h.symm),
          pos_entry_Y v₆ hv₆Y q hqX' hv₂₆.symm (mem_nf.mp (Finset.mem_sdiff.mp hqX₂).1),
          pos_entry_Y v₄ hv₄Y q hqX' hv₂₄.symm (adj_X₂_v₄ q hqX₂).symm]; ring
    · rw [Γstar.adjMatrix_apply_of_not_adj (not_adj_YY v₂ hv₂Y q hqY),
        Γstar.adjMatrix_apply_of_not_adj (not_adj_YY v₆ hv₆Y q hqY),
        Γstar.adjMatrix_apply_of_not_adj (not_adj_YY v₄ hv₄Y q hqY), add_zero]
  have sum_x_Y : x v₂ + x v₆ = x v₄ := by
    have h₂ := congrFun hx_eig v₂; have h₆ := congrFun hx_eig v₆; have h₄ := congrFun hx_eig v₄
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at h₂ h₆ h₄
    have hsum : ∑ q : V, Γstar.adjMatrix v₂ q * x q + ∑ q : V, Γstar.adjMatrix v₆ q * x q =
        ∑ q : V, Γstar.adjMatrix v₄ q * x q := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun q _ ↦ by rw [← add_mul, sum_row_Y q]
    exact mul_left_cancel₀ index_pos.ne' (by linarith)
  have sum_row_X : ∀ q : V,
      Γstar.adjMatrix v₁ q + Γstar.adjMatrix v₃ q = Γstar.adjMatrix v₅ q := fun q ↦ by
    rcases huniv ▸ Set.mem_univ q with hqX | hqY
    · rw [Γstar.adjMatrix_apply_of_not_adj (not_adj_XX v₁ hv₁X q hqX),
        Γstar.adjMatrix_apply_of_not_adj (not_adj_XX v₃ hv₃X q hqX),
        Γstar.adjMatrix_apply_of_not_adj (not_adj_XX v₅ hv₅X q hqX), add_zero]
    · change q ∈ Y at hqY; rw [eq_Y] at hqY
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hqY
      rcases hqY with ((hq2 | hq4 | hq6) | hqY₁) | hqY₂
      · rw [hq2, Γstar.adjMatrix_apply_of_isNegEdge ((hneg_iff v₁ v₂).mpr rfl),
          pos_entry_X v₃ hv₃X v₂ hv₂Y hv₁₃.symm h₂₃.symm,
          Γstar.adjMatrix_apply_of_not_adj hnadj₅₂]; ring
      · rw [hq4, Γstar.adjMatrix_apply_of_not_adj hnadj₁₄,
          pos_entry_X v₃ hv₃X v₄ hv₄Y hv₁₃.symm h₃₄,
          pos_entry_X v₅ hv₅X v₄ hv₄Y hv₁₅.symm h₄₅.symm]; ring
      · rw [hq6, adjMatrix_eq_one_of_adj_sym2_ne hneg_iff h₆₁.symm
            (fun h ↦ hv₂₆ (sym2_eq_bipartite_same hdisj hv₁X hv₆Y hv₁X hv₂Y h).2.symm),
          Γstar.adjMatrix_apply_of_not_adj hnadj₃₆,
          pos_entry_X v₅ hv₅X v₆ hv₆Y hv₁₅.symm h₅₆]; ring
      · obtain ⟨hqY', hq₂⟩ := Y₁_ne₂ q hqY₁
        rw [adjMatrix_eq_one_of_adj_sym2_ne hneg_iff (mem_nf.mp (Finset.mem_sdiff.mp hqY₁).1)
            (fun h ↦ hq₂ (sym2_eq_bipartite_same hdisj hv₁X hqY' hv₁X hv₂Y h).2),
          Γstar.adjMatrix_apply_of_not_adj (nadj_v₃_Y₁ q hqY₁),
          pos_entry_X v₅ hv₅X q hqY' hv₁₅.symm (adj_v₅_Y₁ q hqY₁)]; ring
      · have hqY' : q ∈ Y := (Y₂_ne₂ q hqY₂).1
        rw [Γstar.adjMatrix_apply_of_not_adj (nadj_v₁_Y₂ q hqY₂),
          pos_entry_X v₃ hv₃X q hqY' hv₁₃.symm (mem_nf.mp (Finset.mem_sdiff.mp hqY₂).1),
          pos_entry_X v₅ hv₅X q hqY' hv₁₅.symm (adj_v₅_Y₂ q hqY₂)]; ring
  have sum_x_X : x v₁ + x v₃ = x v₅ := by
    have h₁ := congrFun hx_eig v₁; have h₃ := congrFun hx_eig v₃; have h₅ := congrFun hx_eig v₅
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at h₁ h₃ h₅
    have hsum : ∑ q : V, Γstar.adjMatrix v₁ q * x q + ∑ q : V, Γstar.adjMatrix v₃ q * x q =
        ∑ q : V, Γstar.adjMatrix v₅ q * x q := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun q _ ↦ by rw [← add_mul, sum_row_X q]
    exact mul_left_cancel₀ index_pos.ne' (by linarith)
  exact ⟨hv₁X, hv₃X, hv₅X, hv₂Y, hv₄Y, hv₆Y, hv₁₃, hv₁₅, hv₃₅, hv₂₄, hv₂₆, hv₄₆,
    hnadj₁₄, hnadj₃₆, hnadj₅₂, index_pos, sub_X₁, sub_X₂, sub_Y₁, sub_Y₂, disj_X, disj_Y,
    eq_X, eq_Y, nadj_X₁_v₆, nadj_X₂_v₂, nadj_v₃_Y₁, nadj_v₁_Y₂, nadj_X₁_Y₁,
    adj_X₁_v₄, adj_X₂_v₄, adj_v₅_Y₁, adj_v₅_Y₂, adj_X₁_Y₂, adj_X₂_Y₁, adj_X₂_Y₂,
    eq_x_X₁, eq_x_X₂, eq_x_Y₁, eq_x_Y₂, sum_x_Y, sum_x_X⟩

/-! ### 4. Neighborhood Cardinality Bounds, Endpoint Eigenvector Bounds, and Empty Parts -/

private lemma neighborFinset_v₁_sdiff_eq_empty
    {V : Type*} [Fintype V] [DecidableEq V]
    {Γstar : SignedSimpleGraph V} [DecidableRel Γstar.graph.Adj] {r s : ℕ}
    (hcls : Γstar.InExtremalClass r s)
    (hmax : ∀ Γ' : SignedSimpleGraph V, Γ'.InExtremalClass r s → Γ'.index ≤ Γstar.index)
    {X Y : Finset V} (hdisj : Disjoint X Y)
    (huniv : (X : Set V) ∪ (Y : Set V) = Set.univ)
    (hX : X.card = r) (hY : Y.card = s)
    (hbip : Γstar.graph.IsBipartiteWith (X : Set V) (Y : Set V))
    {x : V → ℝ} (hx_nn : ∀ v, 0 ≤ x v) (hx1 : x ⬝ᵥ x = 1)
    (hx_eig : Γstar.adjMatrix *ᵥ x = Γstar.index • x)
    {v₁ v₂ v₃ v₄ v₅ v₆ : V} (hv₁X : v₁ ∈ X) (hv₂Y : v₂ ∈ Y)
    {h₁₂ : Γstar.graph.Adj v₁ v₂} {h₂₃ : Γstar.graph.Adj v₂ v₃}
    {h₃₄ : Γstar.graph.Adj v₃ v₄} {h₄₅ : Γstar.graph.Adj v₄ v₅}
    {h₅₆ : Γstar.graph.Adj v₅ v₆} {h₆₁ : Γstar.graph.Adj v₆ v₁}
    (hC_neg : Γstar.IsNegCycle
      (.cons h₁₂ (.cons h₂₃ (.cons h₃₄ (.cons h₄₅ (.cons h₅₆ (.cons h₆₁ .nil)))))))
    (hC_chord : (SimpleGraph.Walk.cons h₁₂
      (.cons h₂₃ (.cons h₃₄ (.cons h₄₅ (.cons h₅₆ (.cons h₆₁ .nil)))))).IsChordless)
    (hneg_iff : ∀ a b : V, Γstar.IsNegEdge a b ↔ s(a, b) = s(v₁, v₂))
    (hpos_out : ∀ v : V, v ≠ v₁ → v ≠ v₂ → 0 < x v) :
    Γstar.graph.neighborFinset v₁ \ {v₂, v₆} = ∅ := by
  have D := mk_sixCycleData hcls hmax hdisj huniv hX hY hbip hx_nn hx1 hx_eig
    hv₁X hv₂Y hC_neg hC_chord hneg_iff hpos_out
  have hXY : ∀ a ∈ X, ∀ b ∈ Y, a ≠ b :=
    fun a ha b hb h ↦ Finset.disjoint_left.mp hdisj ha (h ▸ hb)
  have mem_nf : ∀ {a b : V}, a ∈ Γstar.graph.neighborFinset b ↔ Γstar.graph.Adj b a := by
    simp [SimpleGraph.mem_neighborFinset]
  by_contra hne_empty
  obtain ⟨w₀, hw₀⟩ := Finset.nonempty_iff_ne_empty.mpr hne_empty
  obtain ⟨hw₀Y, hw₀_ne⟩ := Finset.mem_sdiff.mp (D.sub_Y₁ hw₀)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw₀_ne
  let X₁ := Γstar.graph.neighborFinset v₂ \ {v₁, v₃}
  let S₁ : Finset V := insert v₃ X₁
  let E₁ : Set (Sym2 V) := {e | ∃ u ∈ S₁, e = s(u, v₆)}
  let Γ' : SignedSimpleGraph V := (Γstar.deleteEdge v₁ v₆).addPosEdges E₁
  have hS₁_props : ∀ u ∈ S₁, u ∈ X ∧ u ≠ v₁ ∧ ¬ Γstar.graph.Adj u v₆ := fun u hu ↦ by
    rcases Finset.mem_insert.mp hu with rfl | huX₁
    · exact ⟨D.hv₃X, D.hv₁₃.symm, D.hnadj₃₆⟩
    · obtain ⟨huX, hu_ne⟩ := Finset.mem_sdiff.mp (D.sub_X₁ huX₁)
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu_ne
      exact ⟨huX, hu_ne.1, D.nadj_X₁_v₆ u huX₁⟩
  have hv₁_not_S₁ : v₁ ∉ S₁ := fun hm ↦ (hS₁_props v₁ hm).2.1 rfl
  have hv₁₆_not_E₁ : s(v₁, v₆) ∉ E₁ := by
    rintro ⟨u, hu, hs⟩
    exact (hS₁_props u hu).2.1
      (sym2_eq_bipartite_same hdisj D.hv₁X D.hv₆Y (hS₁_props u hu).1 D.hv₆Y hs).1.symm
  have hbip_Γ' : Γ'.graph.IsBipartiteWith (X : Set V) (Y : Set V) := by
    refine ⟨hbip.disjoint, fun a b hab ↦ ?_⟩
    rw [SignedSimpleGraph.graph_addPosEdges, SimpleGraph.sup_adj,
      SignedSimpleGraph.graph_deleteEdge, SimpleGraph.deleteEdges_adj,
      SimpleGraph.fromEdgeSet_adj] at hab
    rcases hab with ⟨hG, -⟩ | ⟨⟨u, hu, hs⟩, -⟩
    · exact hbip.mem_of_adj hG
    · have hu_p := hS₁_props u hu
      rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [Or.inl ⟨hu_p.1, D.hv₆Y⟩, Or.inr ⟨D.hv₆Y, hu_p.1⟩]
  have hneg_Γ' : ∀ a b : V, Γ'.IsNegEdge a b ↔ s(a, b) = s(v₁, v₂) := fun a b ↦ by
    rw [SignedSimpleGraph.isNegEdge_addPosEdges_iff, SignedSimpleGraph.isNegEdge_deleteEdge_iff,
      hneg_iff]
    refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, ?_⟩⟩
    rw [h]; exact fun hs ↦ D.hv₂₆ (sym2_eq_bipartite_same hdisj D.hv₁X D.hv₂Y D.hv₁X D.hv₆Y hs).2
  have hunb_Γ' : Γ'.IsUnbalanced := by
    have del_adj : ∀ {a b : V}, Γstar.graph.Adj a b → s(a, b) ≠ s(v₁, v₆) → Γ'.graph.Adj a b :=
      fun hab hne ↦ Or.inl (SimpleGraph.deleteEdges_adj.mpr ⟨hab, by simp [hne]⟩)
    have h'₁₂ : Γ'.graph.Adj v₁ v₂ := del_adj h₁₂
      (fun h ↦ D.hv₂₆ (sym2_eq_bipartite_same hdisj D.hv₁X D.hv₂Y D.hv₁X D.hv₆Y h).2)
    have h'₂₃ : Γ'.graph.Adj v₂ v₃ := del_adj h₂₃
      (fun h ↦ D.hv₁₃ (sym2_eq_bipartite_swap hdisj D.hv₁X D.hv₆Y D.hv₂Y D.hv₃X h.symm).1)
    have h'₃₄ : Γ'.graph.Adj v₃ v₄ := del_adj h₃₄
      (fun h ↦ D.hv₁₃ (sym2_eq_bipartite_same hdisj D.hv₃X D.hv₄Y D.hv₁X D.hv₆Y h).1.symm)
    have h'₄₅ : Γ'.graph.Adj v₄ v₅ := del_adj h₄₅
      (fun h ↦ D.hv₁₅ (sym2_eq_bipartite_swap hdisj D.hv₁X D.hv₆Y D.hv₄Y D.hv₅X h.symm).1)
    have h'₅w : Γ'.graph.Adj v₅ w₀ := del_adj (D.adj_v₅_Y₁ w₀ hw₀)
      (fun h ↦ D.hv₁₅ (sym2_eq_bipartite_same hdisj D.hv₅X hw₀Y D.hv₁X D.hv₆Y h).1.symm)
    have h'w₁ : Γ'.graph.Adj w₀ v₁ := del_adj (mem_nf.mp (Finset.mem_sdiff.mp hw₀).1).symm
      (fun h ↦ hw₀_ne.2.2 (sym2_eq_bipartite_swap hdisj D.hv₁X D.hv₆Y hw₀Y D.hv₁X h.symm).2.symm)
    exact ⟨v₁, _, isNegCycle_six_of_unique_negEdge hdisj D.hv₁X D.hv₃X D.hv₅X D.hv₂Y D.hv₄Y hw₀Y
      D.hv₁₃ D.hv₁₅ D.hv₃₅ D.hv₂₄ (Ne.symm hw₀_ne.1) (Ne.symm hw₀_ne.2.1)
      h'₁₂ h'₂₃ h'₃₄ h'₄₅ h'₅w h'w₁ hneg_Γ'⟩
  have hc4_Γ' : Γ'.IsNegC4Free := by
    refine isNegC4Free_of_unique_negEdge hneg_Γ' fun w u hw₂ hu₁ h₁w h₂u hwu ↦ ?_
    have hwY : w ∈ Y := hbip_Γ'.mem_of_mem_adj D.hv₁X h₁w
    have huX : u ∈ X := hbip_Γ'.symm.mem_of_mem_adj D.hv₂Y h₂u
    rw [SignedSimpleGraph.graph_addPosEdges, SimpleGraph.sup_adj,
      SignedSimpleGraph.graph_deleteEdge, SimpleGraph.deleteEdges_adj,
      SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff] at h₁w h₂u hwu
    have h₁w_del : Γstar.graph.Adj v₁ w ∧ s(v₁, w) ≠ s(v₁, v₆) :=
      h₁w.resolve_right fun ⟨⟨z, hz, hs⟩, _⟩ ↦
        (hS₁_props z hz).2.1
          (sym2_eq_bipartite_same hdisj D.hv₁X hwY (hS₁_props z hz).1 D.hv₆Y hs).1.symm
    have hw_ne₆ : w ≠ v₆ := fun h ↦ h₁w_del.2 (by rw [h])
    have hw_Y₁ : w ∈ Γstar.graph.neighborFinset v₁ \ {v₂, v₆} :=
      Finset.mem_sdiff.mpr ⟨mem_nf.mpr h₁w_del.1, by simp [hw₂, hw_ne₆]⟩
    have h₂u_G : Γstar.graph.Adj v₂ u :=
      (h₂u.resolve_right fun ⟨⟨z, hz, hs⟩, _⟩ ↦
        D.hv₂₆ (sym2_eq_bipartite_swap hdisj (hS₁_props z hz).1 D.hv₆Y D.hv₂Y huX hs.symm).2.symm).1
    have hu_S₁ : u ∈ S₁ := by
      by_cases hu₃ : u = v₃
      · exact hu₃ ▸ Finset.mem_insert_self v₃ X₁
      · exact Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr
          ⟨mem_nf.mpr h₂u_G, by simp [hu₁, hu₃]⟩)
    rcases hwu with ⟨hwu_G, _⟩ | ⟨⟨z, hz, hs⟩, _⟩
    · rcases Finset.mem_insert.mp hu_S₁ with rfl | huX₁
      · exact D.nadj_v₃_Y₁ w hw_Y₁ hwu_G.symm
      · exact D.nadj_X₁_Y₁ u huX₁ w hw_Y₁ hwu_G.symm
    · exact hw_ne₆
        (sym2_eq_bipartite_swap hdisj (hS₁_props z hz).1 D.hv₆Y hwY huX hs.symm).2.symm
  have hcls_Γ' : Γ'.InExtremalClass r s := ⟨hunb_Γ', ⟨X, Y, hdisj, huniv, hX, hY, hbip_Γ'⟩, hc4_Γ'⟩
  have hΔ : ∀ a b : V,
      Γ'.adjMatrix a b - Γstar.adjMatrix a b =
        if s(a, b) = s(v₁, v₆) then -1 else if s(a, b) ∈ E₁ then 1 else 0 := fun a b ↦ by
    classical
    change ((Γstar.deleteEdges {s(v₁, v₆)}).addPosEdges E₁).adjMatrix a b - Γstar.adjMatrix a b = _
    rw [SignedSimpleGraph.adjMatrix_addPosEdges_apply,
      SignedSimpleGraph.adjMatrix_deleteEdges_apply]
    simp only [SignedSimpleGraph.graph_deleteEdges, SimpleGraph.deleteEdges_adj,
      Set.mem_singleton_iff]
    by_cases hs₁₆ : s(a, b) = s(v₁, v₆)
    · have hadj₁₆ : Γstar.graph.Adj a b := by
        rcases Sym2.eq_iff.mp hs₁₆ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [h₆₁.symm, h₆₁]
      have hpos₁₆ : Γstar.adjMatrix a b = 1 :=
        adjMatrix_eq_one_of_adj_sym2_ne hneg_iff hadj₁₆ (by
          rw [hs₁₆]; exact fun h ↦ D.hv₂₆
            (sym2_eq_bipartite_same hdisj D.hv₁X D.hv₆Y D.hv₁X D.hv₂Y h).2.symm)
      have hnE₁ : s(a, b) ∉ E₁ := hs₁₆ ▸ hv₁₆_not_E₁
      rw [ite_eq_left_of_eq_true _ _ (eq_true hs₁₆),
        ite_eq_right_of_eq_false _ _ (eq_false fun h ↦ h.2 hs₁₆),
        ite_eq_right_of_eq_false _ _ (eq_false fun h ↦ hnE₁ h.1),
        ite_eq_left_of_eq_true _ _ (eq_true hs₁₆), hpos₁₆]
      ring
    · by_cases he : s(a, b) ∈ E₁
      · obtain ⟨u, hu, hsu⟩ := he
        have hu_p := hS₁_props u hu
        have hnG : ¬ Γstar.graph.Adj a b := by
          rcases Sym2.eq_iff.mp hsu with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [h1, h2]; exact hu_p.2.2
          · rw [h1, h2]; exact fun h ↦ hu_p.2.2 h.symm
        have hab_ne : a ≠ b := by
          rcases Sym2.eq_iff.mp hsu with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [h1, h2]; exact hXY u hu_p.1 v₆ D.hv₆Y
          · rw [h1, h2]; exact (hXY u hu_p.1 v₆ D.hv₆Y).symm
        have he' : s(a, b) ∈ E₁ := ⟨u, hu, hsu⟩
        rw [Γstar.adjMatrix_apply_of_not_adj hnG]
        simp [hs₁₆, he', hnG, hab_ne]
      · by_cases hG : Γstar.graph.Adj a b <;> simp [hs₁₆, he, hG]
  have hd_v₁ : ((Γ'.adjMatrix - Γstar.adjMatrix) *ᵥ x) v₁ = -x v₆ := by
    simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply, hΔ]
    rw [Finset.sum_eq_single v₆]
    · simp
    · intro b _ hb₆
      have hs₁ : s(v₁, b) ≠ s(v₁, v₆) := by
        rw [ne_eq, Sym2.eq_iff]; rintro (⟨-, h2⟩ | ⟨h1, -⟩)
        exacts [hb₆ h2, hXY v₁ D.hv₁X v₆ D.hv₆Y h1]
      have hs₂ : s(v₁, b) ∉ E₁ := by
        rintro ⟨u, hu, hs⟩
        rcases Sym2.eq_iff.mp hs with ⟨h1, _⟩ | ⟨h1, _⟩
        exacts [(hS₁_props u hu).2.1 h1.symm, hXY v₁ D.hv₁X v₆ D.hv₆Y h1]
      simp [hs₁, hs₂]
    · exact fun h ↦ absurd (Finset.mem_univ v₆) h
  have hd_S₁ : ∀ a ∈ S₁, ((Γ'.adjMatrix - Γstar.adjMatrix) *ᵥ x) a = x v₆ := fun a ha ↦ by
    simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply, hΔ]
    rw [Finset.sum_eq_single v₆]
    · have hs₁ : s(a, v₆) ≠ s(v₁, v₆) := fun hs ↦
        (hS₁_props a ha).2.1
          (sym2_eq_bipartite_same hdisj (hS₁_props a ha).1 D.hv₆Y D.hv₁X D.hv₆Y hs).1
      have hs₂ : s(a, v₆) ∈ E₁ := ⟨a, ha, rfl⟩
      simp [hs₁, hs₂]
    · intro b _ hb₆
      have hs₁ : s(a, b) ≠ s(v₁, v₆) := by
        rw [ne_eq, Sym2.eq_iff]; rintro (⟨h1, -⟩ | ⟨h1, -⟩)
        exacts [hv₁_not_S₁ (h1 ▸ ha), hXY a (hS₁_props a ha).1 v₆ D.hv₆Y h1]
      have hs₂ : s(a, b) ∉ E₁ := by
        rintro ⟨u, hu, hs⟩
        rcases Sym2.eq_iff.mp hs with ⟨-, h2⟩ | ⟨h1, _⟩
        exacts [hb₆ h2, hXY a (hS₁_props a ha).1 v₆ D.hv₆Y h1]
      simp [hs₁, hs₂]
    · exact fun h ↦ absurd (Finset.mem_univ v₆) h
  have hd_v₆ : ((Γ'.adjMatrix - Γstar.adjMatrix) *ᵥ x) v₆ = (∑ u ∈ S₁, x u) - x v₁ := by
    simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply, hΔ]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v₁)]
    have hv₁_term : (if s(v₆, v₁) = s(v₁, v₆) then (-1 : ℝ)
        else if s(v₆, v₁) ∈ E₁ then 1 else 0) * x v₁ = -x v₁ := by simp [Sym2.eq_swap]
    have hS₁_sub : S₁ ⊆ Finset.univ.erase v₁ := fun u hu ↦
      Finset.mem_erase.mpr ⟨(hS₁_props u hu).2.1, Finset.mem_univ u⟩
    rw [hv₁_term, ← Finset.sum_sdiff hS₁_sub]
    have hzero_rest : ∑ b ∈ Finset.univ.erase v₁ \ S₁,
        (if s(v₆, b) = s(v₁, v₆) then (-1 : ℝ) else if s(v₆, b) ∈ E₁ then 1 else 0) * x b = 0 := by
      refine Finset.sum_eq_zero fun b hb ↦ ?_
      obtain ⟨hb₁, hbS₁⟩ := Finset.mem_sdiff.mp hb
      have hb_ne₁ : b ≠ v₁ := (Finset.mem_erase.mp hb₁).1
      have hs₁ : s(v₆, b) ≠ s(v₁, v₆) := by
        rw [ne_eq, Sym2.eq_iff]; rintro (⟨h1, -⟩ | ⟨-, h2⟩)
        exacts [hXY v₁ D.hv₁X v₆ D.hv₆Y h1.symm, hb_ne₁ h2]
      have hs₂ : s(v₆, b) ∉ E₁ := by
        rintro ⟨u, hu, hs⟩
        rcases Sym2.eq_iff.mp hs with ⟨h1, _⟩ | ⟨_, h2⟩
        exacts [hXY u (hS₁_props u hu).1 v₆ D.hv₆Y h1.symm, hbS₁ (h2 ▸ hu)]
      simp [hs₁, hs₂]
    have hS₁_sum : ∑ b ∈ S₁,
        (if s(v₆, b) = s(v₁, v₆) then (-1 : ℝ) else if s(v₆, b) ∈ E₁ then 1 else 0) * x b =
        ∑ u ∈ S₁, x u := by
      refine Finset.sum_congr rfl fun u hu ↦ ?_
      have hs₁ : s(v₆, u) ≠ s(v₁, v₆) := by
        rw [ne_eq, Sym2.eq_iff]; rintro (⟨h1, -⟩ | ⟨-, h2⟩)
        exacts [hXY v₁ D.hv₁X v₆ D.hv₆Y h1.symm, hv₁_not_S₁ (h2 ▸ hu)]
      have hs₂ : s(v₆, u) ∈ E₁ := ⟨u, hu, Sym2.eq_swap⟩
      simp [hs₁, hs₂]
    rw [hzero_rest, zero_add, hS₁_sum]; ring
  have hd_other : ∀ a : V, a ≠ v₁ → a ≠ v₆ → a ∉ S₁ →
      ((Γ'.adjMatrix - Γstar.adjMatrix) *ᵥ x) a = 0 := fun a ha₁ ha₆ haS₁ ↦ by
    simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply, hΔ]
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    have hs₁ : s(a, b) ≠ s(v₁, v₆) := by
      rw [ne_eq, Sym2.eq_iff]; rintro (⟨h1, -⟩ | ⟨h1, -⟩); exacts [ha₁ h1, ha₆ h1]
    have hs₂ : s(a, b) ∉ E₁ := by
      rintro ⟨u, hu, hs⟩
      rcases Sym2.eq_iff.mp hs with ⟨h1, _⟩ | ⟨h1, _⟩; exacts [haS₁ (h1 ▸ hu), ha₆ h1]
    simp [hs₁, hs₂]
  have hquad : x ⬝ᵥ ((Γ'.adjMatrix - Γstar.adjMatrix) *ᵥ x) =
      2 * x v₆ * ((∑ u ∈ S₁, x u) - x v₁) := by
    let A : Finset V := insert v₁ (insert v₆ S₁)
    have hv₆_not_S₁ : v₆ ∉ S₁ := fun hm ↦ hXY v₆ (hS₁_props v₆ hm).1 v₆ D.hv₆Y rfl
    have hv₁_not_6S₁ : v₁ ∉ insert v₆ S₁ := by simp [hXY v₁ D.hv₁X v₆ D.hv₆Y, hv₁_not_S₁]
    rw [dotProduct, ← Finset.sum_sdiff (Finset.subset_univ A)]
    have hzero_out : ∑ a ∈ Finset.univ \ A, x a * ((Γ'.adjMatrix - Γstar.adjMatrix) *ᵥ x) a = 0 :=
      Finset.sum_eq_zero fun a ha ↦ by
        have haA : a ∉ A := (Finset.mem_sdiff.mp ha).2
        simp only [A, Finset.mem_insert, not_or] at haA
        rw [hd_other a haA.1 haA.2.1 haA.2.2, mul_zero]
    rw [hzero_out, zero_add, Finset.sum_insert hv₁_not_6S₁, Finset.sum_insert hv₆_not_S₁,
      hd_v₁, hd_v₆]
    have hS₁_dot : ∑ u ∈ S₁, x u * ((Γ'.adjMatrix - Γstar.adjMatrix) *ᵥ x) u =
        (∑ u ∈ S₁, x u) * x v₆ := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun u hu ↦ by rw [hd_S₁ u hu]
    rw [hS₁_dot]; ring
  have hv₂_eig : (∑ u ∈ S₁, x u) - x v₁ = Γstar.index * x v₂ := by
    have hnb_v₂ : Γstar.graph.neighborFinset v₂ = insert v₁ S₁ := by
      ext u; simp only [S₁, X₁, Finset.mem_insert, Finset.mem_sdiff, Finset.mem_singleton]
      refine ⟨fun h ↦ ?_, ?_⟩
      · by_cases h₁ : u = v₁; · exact Or.inl h₁
        by_cases h₃ : u = v₃; · exact Or.inr (Or.inl h₃)
        exact Or.inr (Or.inr ⟨h, by simp [h₁, h₃]⟩)
      · rintro (rfl | rfl | ⟨h, -⟩); exacts [mem_nf.mpr h₁₂.symm, mem_nf.mpr h₂₃, h]
    have h₂ := (congrFun hx_eig v₂).symm
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at h₂
    rw [← Finset.sum_sdiff (Finset.subset_univ (insert v₁ S₁))] at h₂
    have hzero_nb : ∑ u ∈ Finset.univ \ insert v₁ S₁, Γstar.adjMatrix v₂ u * x u = 0 :=
      Finset.sum_eq_zero fun u hu ↦ by
        have hn : u ∉ Γstar.graph.neighborFinset v₂ := hnb_v₂.symm ▸ (Finset.mem_sdiff.mp hu).2
        rw [Γstar.adjMatrix_apply_of_not_adj (mem_nf.not.mp hn), zero_mul]
    rw [hzero_nb, zero_add, Finset.sum_insert hv₁_not_S₁,
      Γstar.adjMatrix_apply_of_isNegEdge ((hneg_iff v₂ v₁).mpr Sym2.eq_swap)] at h₂
    have hS₁_pos : ∑ u ∈ S₁, Γstar.adjMatrix v₂ u * x u = ∑ u ∈ S₁, x u :=
      Finset.sum_congr rfl fun u hu ↦ by
        have hadj : Γstar.graph.Adj v₂ u := mem_nf.mp (hnb_v₂ ▸ Finset.mem_insert_of_mem hu)
        rw [adjMatrix_eq_one_of_adj_sym2_ne hneg_iff hadj
          (fun h ↦ (hS₁_props u hu).2.1
            (sym2_eq_bipartite_swap hdisj D.hv₁X D.hv₂Y D.hv₂Y (hS₁_props u hu).1 h.symm).1.symm),
          one_mul]
    rw [hS₁_pos] at h₂; linarith
  have hdiff_nn : 0 ≤ x ⬝ᵥ ((Γ'.adjMatrix - Γstar.adjMatrix) *ᵥ x) := by
    rw [hquad, hv₂_eig]
    exact mul_nonneg (mul_nonneg (by norm_num) (hx_nn v₆)) (mul_nonneg D.index_pos.le (hx_nn v₂))
  obtain ⟨-, -, -, hvec0⟩ :=
    Γstar.rayleigh_eq_and_eigenvector_of_index_le hx1 hx_eig (hmax Γ' hcls_Γ') hdiff_nn
  have hv₁_vec0 : ((Γ'.adjMatrix - Γstar.adjMatrix) *ᵥ x) v₁ = 0 := congrFun hvec0 v₁
  have hx₆_zero : x v₆ = 0 := by linarith [hd_v₁, hv₁_vec0]
  exact (hpos_out v₆ (hXY v₁ D.hv₁X v₆ D.hv₆Y).symm D.hv₂₆.symm).ne' hx₆_zero

private lemma reverse_sixCycle_neg_chordless
    {V : Type*} {Γstar : SignedSimpleGraph V} {X Y : Finset V} (hdisj : Disjoint X Y)
    {v₁ v₂ v₃ v₄ v₅ v₆ : V}
    (hv₁X : v₁ ∈ X) (hv₃X : v₃ ∈ X) (hv₅X : v₅ ∈ X)
    (hv₂Y : v₂ ∈ Y) (hv₄Y : v₄ ∈ Y) (hv₆Y : v₆ ∈ Y)
    (hv₁₃ : v₁ ≠ v₃) (hv₁₅ : v₁ ≠ v₅) (hv₃₅ : v₃ ≠ v₅)
    (hv₂₄ : v₂ ≠ v₄) (hv₂₆ : v₂ ≠ v₆) (hv₄₆ : v₄ ≠ v₆)
    {h₁₂ : Γstar.graph.Adj v₁ v₂} {h₂₃ : Γstar.graph.Adj v₂ v₃}
    {h₃₄ : Γstar.graph.Adj v₃ v₄} {h₄₅ : Γstar.graph.Adj v₄ v₅}
    {h₅₆ : Γstar.graph.Adj v₅ v₆} {h₆₁ : Γstar.graph.Adj v₆ v₁}
    (hC_chord : (SimpleGraph.Walk.cons h₁₂
      (.cons h₂₃ (.cons h₃₄ (.cons h₄₅ (.cons h₅₆ (.cons h₆₁ .nil)))))).IsChordless)
    (hneg_iff : ∀ a b : V, Γstar.IsNegEdge a b ↔ s(a, b) = s(v₁, v₂)) :
    Γstar.IsNegCycle (.cons h₁₂.symm
      (.cons h₆₁.symm (.cons h₅₆.symm (.cons h₄₅.symm (.cons h₃₄.symm (.cons h₂₃.symm .nil)))))) ∧
    (SimpleGraph.Walk.cons h₁₂.symm
      (.cons h₆₁.symm (.cons h₅₆.symm
        (.cons h₄₅.symm (.cons h₃₄.symm (.cons h₂₃.symm .nil)))))).IsChordless := by
  have hneg_swap : ∀ a b : V, Γstar.IsNegEdge a b ↔ s(a, b) = s(v₂, v₁) := fun a b ↦ by
    rw [hneg_iff a b, Sym2.eq_swap (a := v₁) (b := v₂)]
  refine ⟨isNegCycle_six_of_unique_negEdge hdisj.symm hv₂Y hv₆Y hv₄Y hv₁X hv₅X hv₃X
    hv₂₆ hv₂₄ hv₄₆.symm hv₁₅ hv₁₃ hv₃₅.symm
    h₁₂.symm h₆₁.symm h₅₆.symm h₄₅.symm h₃₄.symm h₂₃.symm hneg_swap, ?_⟩
  rw [SimpleGraph.Walk.isChordless_iff_forall_mem_edges]
  intro a b ha hb hadj
  have ha' : a ∈ (SimpleGraph.Walk.cons h₁₂
      (.cons h₂₃ (.cons h₃₄ (.cons h₄₅ (.cons h₅₆ (.cons h₆₁ .nil)))))).support := by
    simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
      List.not_mem_nil, or_false] at ha ⊢; tauto
  have hb' : b ∈ (SimpleGraph.Walk.cons h₁₂
      (.cons h₂₃ (.cons h₃₄ (.cons h₄₅ (.cons h₅₆ (.cons h₆₁ .nil)))))).support := by
    simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hb ⊢; tauto
  have hm := hC_chord.mem_edges ha' hb' hadj
  simp only [SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil, List.mem_cons,
    List.not_mem_nil, or_false] at hm ⊢
  rcases hm with h | h | h | h | h | h
  · exact Or.inl (h.trans Sym2.eq_swap)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (h.trans Sym2.eq_swap)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (h.trans Sym2.eq_swap)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (h.trans Sym2.eq_swap))))
  · exact Or.inr (Or.inr (Or.inl (h.trans Sym2.eq_swap)))
  · exact Or.inr (Or.inl (h.trans Sym2.eq_swap))

/-- On a six-cycle `v₁ v₂ v₃ v₄ v₅ v₆ v₁` in `Γstar` with unique negative edge `v₁ v₂`, the
neighborhood parts `X₁ = N(v₂) \ {v₁, v₃}` and `Y₁ = N(v₁) \ {v₂, v₆}` are both empty. -/
theorem parts_eq_empty_of_unique_negEdge
    {V : Type*} [Fintype V] [DecidableEq V]
    {Γstar : SignedSimpleGraph V} [DecidableRel Γstar.graph.Adj] {r s : ℕ}
    (hcls : Γstar.InExtremalClass r s)
    (hmax : ∀ Γ' : SignedSimpleGraph V, Γ'.InExtremalClass r s → Γ'.index ≤ Γstar.index)
    {X Y : Finset V} (hdisj : Disjoint X Y)
    (huniv : (X : Set V) ∪ (Y : Set V) = Set.univ)
    (hX : X.card = r) (hY : Y.card = s)
    (hbip : Γstar.graph.IsBipartiteWith (X : Set V) (Y : Set V))
    {x : V → ℝ} (hx_nn : ∀ v, 0 ≤ x v) (hx1 : x ⬝ᵥ x = 1)
    (hx_eig : Γstar.adjMatrix *ᵥ x = Γstar.index • x)
    (hzero_three : ∀ a b c : V, x a = 0 → x b = 0 → x c = 0 → a = b ∨ a = c ∨ b = c)
    (hconn : Γstar.graph.Connected)
    {v₁ v₂ v₃ v₄ v₅ v₆ : V} (hv₁X : v₁ ∈ X) (hv₂Y : v₂ ∈ Y)
    {h₁₂ : Γstar.graph.Adj v₁ v₂} {h₂₃ : Γstar.graph.Adj v₂ v₃}
    {h₃₄ : Γstar.graph.Adj v₃ v₄} {h₄₅ : Γstar.graph.Adj v₄ v₅}
    {h₅₆ : Γstar.graph.Adj v₅ v₆} {h₆₁ : Γstar.graph.Adj v₆ v₁}
    (hC_neg : Γstar.IsNegCycle
      (.cons h₁₂ (.cons h₂₃ (.cons h₃₄ (.cons h₄₅ (.cons h₅₆ (.cons h₆₁ .nil)))))))
    (hC_chord : (SimpleGraph.Walk.cons h₁₂
      (.cons h₂₃ (.cons h₃₄ (.cons h₄₅ (.cons h₅₆ (.cons h₆₁ .nil)))))).IsChordless)
    (hneg_iff : ∀ a b : V, Γstar.IsNegEdge a b ↔ s(a, b) = s(v₁, v₂)) :
    Γstar.graph.neighborFinset v₂ \ {v₁, v₃} = ∅ ∧
      Γstar.graph.neighborFinset v₁ \ {v₂, v₆} = ∅ := by
  have hpos_out := pos_outside_unique_negEdge hcls hmax hdisj huniv hX hY hbip hx_nn hx1 hx_eig
    hzero_three hconn hv₁X hv₂Y hC_neg hC_chord hneg_iff
  have hY₁ := neighborFinset_v₁_sdiff_eq_empty hcls hmax hdisj huniv hX hY hbip hx_nn hx1 hx_eig
    hv₁X hv₂Y hC_neg hC_chord hneg_iff hpos_out
  have D := mk_sixCycleData hcls hmax hdisj huniv hX hY hbip hx_nn hx1 hx_eig
    hv₁X hv₂Y hC_neg hC_chord hneg_iff hpos_out
  obtain ⟨hC_neg', hC_chord'⟩ := reverse_sixCycle_neg_chordless hdisj D.hv₁X D.hv₃X D.hv₅X
    D.hv₂Y D.hv₄Y D.hv₆Y D.hv₁₃ D.hv₁₅ D.hv₃₅ D.hv₂₄ D.hv₂₆ D.hv₄₆ hC_chord hneg_iff
  have hX₁ := neighborFinset_v₁_sdiff_eq_empty hcls.symm
    (fun Γ' hΓ' ↦ hmax Γ' hΓ'.symm) hdisj.symm (Set.union_comm (Y : Set V) (X : Set V) ▸ huniv)
    hY hX hbip.symm hx_nn hx1 hx_eig hv₂Y hv₁X hC_neg' hC_chord'
    (fun a b ↦ by rw [hneg_iff a b, Sym2.eq_swap (a := v₁) (b := v₂)])
    (fun v h₂ h₁ ↦ hpos_out v h₁ h₂)
  exact ⟨hX₁, hY₁⟩

/-- On a six-cycle `v₁ v₂ v₃ v₄ v₅ v₆ v₁` in `Γstar` with unique negative edge `v₁ v₂`, the
neighborhood parts satisfy `|Y₁| ≤ |Y₂|` and `|X₁| ≤ |X₂|`. -/
theorem card_parts_le_of_unique_negEdge
    {V : Type*} [Fintype V] [DecidableEq V]
    {Γstar : SignedSimpleGraph V} [DecidableRel Γstar.graph.Adj] {r s : ℕ}
    (hcls : Γstar.InExtremalClass r s)
    (hmax : ∀ Γ' : SignedSimpleGraph V, Γ'.InExtremalClass r s → Γ'.index ≤ Γstar.index)
    {X Y : Finset V} (hdisj : Disjoint X Y)
    (huniv : (X : Set V) ∪ (Y : Set V) = Set.univ)
    (hX : X.card = r) (hY : Y.card = s)
    (hbip : Γstar.graph.IsBipartiteWith (X : Set V) (Y : Set V))
    {x : V → ℝ} (hx_nn : ∀ v, 0 ≤ x v) (hx1 : x ⬝ᵥ x = 1)
    (hx_eig : Γstar.adjMatrix *ᵥ x = Γstar.index • x)
    (hzero_three : ∀ a b c : V, x a = 0 → x b = 0 → x c = 0 → a = b ∨ a = c ∨ b = c)
    (hconn : Γstar.graph.Connected)
    {v₁ v₂ v₃ v₄ v₅ v₆ : V} (hv₁X : v₁ ∈ X) (hv₂Y : v₂ ∈ Y)
    {h₁₂ : Γstar.graph.Adj v₁ v₂} {h₂₃ : Γstar.graph.Adj v₂ v₃}
    {h₃₄ : Γstar.graph.Adj v₃ v₄} {h₄₅ : Γstar.graph.Adj v₄ v₅}
    {h₅₆ : Γstar.graph.Adj v₅ v₆} {h₆₁ : Γstar.graph.Adj v₆ v₁}
    (hC_neg : Γstar.IsNegCycle
      (.cons h₁₂ (.cons h₂₃ (.cons h₃₄ (.cons h₄₅ (.cons h₅₆ (.cons h₆₁ .nil)))))))
    (hC_chord : (SimpleGraph.Walk.cons h₁₂
      (.cons h₂₃ (.cons h₃₄ (.cons h₄₅ (.cons h₅₆ (.cons h₆₁ .nil)))))).IsChordless)
    (hneg_iff : ∀ a b : V, Γstar.IsNegEdge a b ↔ s(a, b) = s(v₁, v₂)) :
    (Γstar.graph.neighborFinset v₁ \ {v₂, v₆}).card ≤
      (Γstar.graph.neighborFinset v₃ \ {v₂, v₄}).card ∧
    (Γstar.graph.neighborFinset v₂ \ {v₁, v₃}).card ≤
      (Γstar.graph.neighborFinset v₆ \ {v₁, v₅}).card := by
  obtain ⟨hX₁, hY₁⟩ := parts_eq_empty_of_unique_negEdge hcls hmax hdisj huniv hX hY hbip
    hx_nn hx1 hx_eig hzero_three hconn hv₁X hv₂Y hC_neg hC_chord hneg_iff
  rw [hY₁, hX₁, Finset.card_empty]
  exact ⟨Nat.zero_le _, Nat.zero_le _⟩

private lemma x_v₁_le_x_v₃_aux
    {V : Type*} [Fintype V] [DecidableEq V]
    {Γstar : SignedSimpleGraph V} [DecidableRel Γstar.graph.Adj] {r s : ℕ}
    (hcls : Γstar.InExtremalClass r s)
    (hmax : ∀ Γ' : SignedSimpleGraph V, Γ'.InExtremalClass r s → Γ'.index ≤ Γstar.index)
    {X Y : Finset V} (hdisj : Disjoint X Y)
    (huniv : (X : Set V) ∪ (Y : Set V) = Set.univ)
    (hX : X.card = r) (hY : Y.card = s)
    (hbip : Γstar.graph.IsBipartiteWith (X : Set V) (Y : Set V))
    {x : V → ℝ} (hx_nn : ∀ v, 0 ≤ x v) (hx1 : x ⬝ᵥ x = 1)
    (hx_eig : Γstar.adjMatrix *ᵥ x = Γstar.index • x)
    {v₁ v₂ v₃ v₄ v₅ v₆ : V} (hv₁X : v₁ ∈ X) (hv₂Y : v₂ ∈ Y)
    {h₁₂ : Γstar.graph.Adj v₁ v₂} {h₂₃ : Γstar.graph.Adj v₂ v₃}
    {h₃₄ : Γstar.graph.Adj v₃ v₄} {h₄₅ : Γstar.graph.Adj v₄ v₅}
    {h₅₆ : Γstar.graph.Adj v₅ v₆} {h₆₁ : Γstar.graph.Adj v₆ v₁}
    (hC_neg : Γstar.IsNegCycle
      (.cons h₁₂ (.cons h₂₃ (.cons h₃₄ (.cons h₄₅ (.cons h₅₆ (.cons h₆₁ .nil)))))))
    (hC_chord : (SimpleGraph.Walk.cons h₁₂
      (.cons h₂₃ (.cons h₃₄ (.cons h₄₅ (.cons h₅₆ (.cons h₆₁ .nil)))))).IsChordless)
    (hneg_iff : ∀ a b : V, Γstar.IsNegEdge a b ↔ s(a, b) = s(v₁, v₂))
    (hpos_out : ∀ v : V, v ≠ v₁ → v ≠ v₂ → 0 < x v)
    (hY₁_empty : Γstar.graph.neighborFinset v₁ \ {v₂, v₆} = ∅) :
    x v₁ ≤ x v₃ := by
  have D := mk_sixCycleData hcls hmax hdisj huniv hX hY hbip hx_nn hx1 hx_eig
    hv₁X hv₂Y hC_neg hC_chord hneg_iff hpos_out
  have mem_nf : ∀ {a b : V}, a ∈ Γstar.graph.neighborFinset b ↔ Γstar.graph.Adj b a := by
    simp [SimpleGraph.mem_neighborFinset]
  let Y₂ := Γstar.graph.neighborFinset v₃ \ {v₂, v₄}
  have hnb₁ : Γstar.graph.neighborFinset v₁ = {v₂, v₆} := by
    refine Finset.Subset.antisymm (fun w hw ↦ ?_) fun w hw ↦ ?_
    · by_contra hnw
      have hm : w ∈ Γstar.graph.neighborFinset v₁ \ {v₂, v₆} := Finset.mem_sdiff.mpr ⟨hw, hnw⟩
      rw [hY₁_empty] at hm; exact Finset.notMem_empty w hm
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl; exacts [mem_nf.mpr h₁₂, mem_nf.mpr h₆₁.symm]
  have heig₁ : Γstar.index * x v₁ = -x v₂ + x v₆ := by
    have h₁ := (congrFun hx_eig v₁).symm
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at h₁
    rw [← Finset.sum_sdiff (Finset.subset_univ ({v₂, v₆} : Finset V))] at h₁
    have hzero₁ : ∑ w ∈ Finset.univ \ {v₂, v₆}, Γstar.adjMatrix v₁ w * x w = 0 :=
      Finset.sum_eq_zero fun w hw ↦ by
        have hn : w ∉ Γstar.graph.neighborFinset v₁ := hnb₁.symm ▸ (Finset.mem_sdiff.mp hw).2
        rw [Γstar.adjMatrix_apply_of_not_adj (mem_nf.not.mp hn), zero_mul]
    rw [hzero₁, zero_add, Finset.sum_pair D.hv₂₆,
      Γstar.adjMatrix_apply_of_isNegEdge ((hneg_iff v₁ v₂).mpr rfl),
      adjMatrix_eq_one_of_adj_sym2_ne hneg_iff h₆₁.symm
        (fun h ↦ D.hv₂₆ (sym2_eq_bipartite_same hdisj D.hv₁X D.hv₆Y D.hv₁X D.hv₂Y h).2.symm)] at h₁
    linarith
  have hnb₃ : Γstar.graph.neighborFinset v₃ = insert v₂ (insert v₄ Y₂) := by
    ext z; simp only [Y₂, Finset.mem_insert, Finset.mem_sdiff, Finset.mem_singleton]
    refine ⟨fun h ↦ ?_, ?_⟩
    · by_cases h₂ : z = v₂; · exact Or.inl h₂
      by_cases h₄ : z = v₄; · exact Or.inr (Or.inl h₄)
      exact Or.inr (Or.inr ⟨h, by simp [h₂, h₄]⟩)
    · rintro (rfl | rfl | ⟨h, -⟩); exacts [mem_nf.mpr h₂₃.symm, mem_nf.mpr h₃₄, h]
  have hv₄_not_Y₂ : v₄ ∉ Y₂ := fun hm ↦
    (Finset.mem_sdiff.mp hm).2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have hv₂_not_4Y₂ : v₂ ∉ insert v₄ Y₂ := by
    simp only [Finset.mem_insert, not_or]; refine ⟨D.hv₂₄, fun hm ↦ ?_⟩
    exact (Finset.mem_sdiff.mp hm).2 (Finset.mem_insert_self _ _)
  have heig₃ : Γstar.index * x v₃ = x v₂ + (Y₂.card + 1 : ℝ) * x v₄ := by
    have h₃ := (congrFun hx_eig v₃).symm
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at h₃
    rw [← Finset.sum_sdiff (Finset.subset_univ (insert v₂ (insert v₄ Y₂)))] at h₃
    have hzero₃ : ∑ z ∈ Finset.univ \ insert v₂ (insert v₄ Y₂), Γstar.adjMatrix v₃ z * x z = 0 :=
      Finset.sum_eq_zero fun z hz ↦ by
        have hn : z ∉ Γstar.graph.neighborFinset v₃ := hnb₃.symm ▸ (Finset.mem_sdiff.mp hz).2
        rw [Γstar.adjMatrix_apply_of_not_adj (mem_nf.not.mp hn), zero_mul]
    rw [hzero₃, zero_add, Finset.sum_insert hv₂_not_4Y₂, Finset.sum_insert hv₄_not_Y₂] at h₃
    have hpos_v₃ : ∀ z ∈ Γstar.graph.neighborFinset v₃, Γstar.adjMatrix v₃ z = 1 := fun z hz ↦ by
      have hadj : Γstar.graph.Adj v₃ z := mem_nf.mp hz
      have hzY : z ∈ Y := hbip.mem_of_mem_adj D.hv₃X hadj
      exact adjMatrix_eq_one_of_adj_sym2_ne hneg_iff hadj
        (fun h ↦ D.hv₁₃ (sym2_eq_bipartite_same hdisj D.hv₃X hzY D.hv₁X D.hv₂Y h).1.symm)
    rw [hpos_v₃ v₂ (mem_nf.mpr h₂₃.symm), hpos_v₃ v₄ (mem_nf.mpr h₃₄)] at h₃
    have hY₂_sum : ∑ z ∈ Y₂, Γstar.adjMatrix v₃ z * x z = (Y₂.card : ℝ) * x v₄ := by
      have hcongr : ∑ z ∈ Y₂, Γstar.adjMatrix v₃ z * x z = ∑ _ ∈ Y₂, x v₄ :=
        Finset.sum_congr rfl fun z hz ↦ by
          rw [hpos_v₃ z (hnb₃ ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hz)),
            one_mul, D.eq_x_Y₂ z hz]
      rw [hcongr, Finset.sum_const, nsmul_eq_mul]
    rw [hY₂_sum] at h₃; linarith
  have hdiff_eig : Γstar.index * (x v₃ - x v₁) = 3 * x v₂ + (Y₂.card : ℝ) * x v₄ := by
    linarith [heig₁, heig₃, D.sum_x_Y]
  have hrhs_nn : 0 ≤ 3 * x v₂ + (Y₂.card : ℝ) * x v₄ :=
    add_nonneg (mul_nonneg (by norm_num) (hx_nn v₂)) (mul_nonneg (Nat.cast_nonneg _) (hx_nn v₄))
  have hsub_nn : 0 ≤ x v₃ - x v₁ := by
    by_contra hneg
    have : Γstar.index * (x v₃ - x v₁) < 0 := mul_neg_of_pos_of_neg D.index_pos (not_le.mp hneg)
    linarith
  linarith

/-- On a six-cycle `v₁ v₂ v₃ v₄ v₅ v₆ v₁` in `Γstar` with unique negative edge `v₁ v₂`, the
eigenvector `x` satisfies `x v₁ ≤ x v₃` and `x v₂ ≤ x v₆`. -/
theorem eigenvector_endpoints_le_of_unique_negEdge
    {V : Type*} [Fintype V] {Γstar : SignedSimpleGraph V} {r s : ℕ}
    (hcls : Γstar.InExtremalClass r s)
    (hmax : ∀ Γ' : SignedSimpleGraph V, Γ'.InExtremalClass r s → Γ'.index ≤ Γstar.index)
    {X Y : Finset V} (hdisj : Disjoint X Y)
    (huniv : (X : Set V) ∪ (Y : Set V) = Set.univ)
    (hX : X.card = r) (hY : Y.card = s)
    (hbip : Γstar.graph.IsBipartiteWith (X : Set V) (Y : Set V))
    {x : V → ℝ} (hx_nn : ∀ v, 0 ≤ x v) (hx1 : x ⬝ᵥ x = 1)
    (hx_eig : Γstar.adjMatrix *ᵥ x = Γstar.index • x)
    (hzero_three : ∀ a b c : V, x a = 0 → x b = 0 → x c = 0 → a = b ∨ a = c ∨ b = c)
    (hconn : Γstar.graph.Connected)
    {v₁ v₂ v₃ v₄ v₅ v₆ : V} (hv₁X : v₁ ∈ X) (hv₂Y : v₂ ∈ Y)
    {h₁₂ : Γstar.graph.Adj v₁ v₂} {h₂₃ : Γstar.graph.Adj v₂ v₃}
    {h₃₄ : Γstar.graph.Adj v₃ v₄} {h₄₅ : Γstar.graph.Adj v₄ v₅}
    {h₅₆ : Γstar.graph.Adj v₅ v₆} {h₆₁ : Γstar.graph.Adj v₆ v₁}
    (hC_neg : Γstar.IsNegCycle
      (.cons h₁₂ (.cons h₂₃ (.cons h₃₄ (.cons h₄₅ (.cons h₅₆ (.cons h₆₁ .nil)))))))
    (hC_chord : (SimpleGraph.Walk.cons h₁₂
      (.cons h₂₃ (.cons h₃₄ (.cons h₄₅ (.cons h₅₆ (.cons h₆₁ .nil)))))).IsChordless)
    (hneg_iff : ∀ a b : V, Γstar.IsNegEdge a b ↔ s(a, b) = s(v₁, v₂)) :
    x v₁ ≤ x v₃ ∧ x v₂ ≤ x v₆ := by
  classical
  have hpos_out := pos_outside_unique_negEdge hcls hmax hdisj huniv hX hY hbip hx_nn hx1 hx_eig
    hzero_three hconn hv₁X hv₂Y hC_neg hC_chord hneg_iff
  obtain ⟨hX₁, hY₁⟩ := parts_eq_empty_of_unique_negEdge hcls hmax hdisj huniv hX hY hbip
    hx_nn hx1 hx_eig hzero_three hconn hv₁X hv₂Y hC_neg hC_chord hneg_iff
  have D := mk_sixCycleData hcls hmax hdisj huniv hX hY hbip hx_nn hx1 hx_eig
    hv₁X hv₂Y hC_neg hC_chord hneg_iff hpos_out
  obtain ⟨hC_neg', hC_chord'⟩ := reverse_sixCycle_neg_chordless hdisj D.hv₁X D.hv₃X D.hv₅X
    D.hv₂Y D.hv₄Y D.hv₆Y D.hv₁₃ D.hv₁₅ D.hv₃₅ D.hv₂₄ D.hv₂₆ D.hv₄₆ hC_chord hneg_iff
  have hC_neg_rev : ∀ a b : V, Γstar.IsNegEdge a b ↔ s(a, b) = s(v₂, v₁) := fun a b ↦ by
    rw [hneg_iff a b, Sym2.eq_swap (a := v₁) (b := v₂)]
  refine ⟨x_v₁_le_x_v₃_aux hcls hmax hdisj huniv hX hY hbip hx_nn hx1 hx_eig hv₁X hv₂Y
      hC_neg hC_chord hneg_iff hpos_out hY₁,
    x_v₁_le_x_v₃_aux hcls.symm (fun Γ' hΓ' ↦ hmax Γ' hΓ'.symm) hdisj.symm
      (Set.union_comm (Y : Set V) (X : Set V) ▸ huniv) hY hX hbip.symm hx_nn hx1 hx_eig
      hv₂Y hv₁X hC_neg' hC_chord' hC_neg_rev (fun v h₂ h₁ ↦ hpos_out v h₁ h₂) hX₁⟩

end Papers.arxiv_2604_14673
