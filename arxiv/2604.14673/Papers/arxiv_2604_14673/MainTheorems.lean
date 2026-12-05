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

public import Papers.arxiv_2604_14673.ExtremalStructure
public import Papers.arxiv_2604_14673.NoOutsideNegEdge

/-!
# Main Extremal Theorems for Unbalanced Negative-$C_4$-Free Signed Bipartite Graphs

Complete proofs of the main spectral Tur\'an theorems for unbalanced signed bipartite graphs
containing no negative $C_4$ in `arXiv:2604.14673`, under standard Lean axioms:

* exact isomorphism $\Gamma^* \cong \Gamma_{r,s}$ and switching isomorphism to $\Gamma_{r,s}$
  whenever $\Gamma^* \in \mathbf{\Gamma}_{r,s}$ ($3 \le r \le s$) maximizes the spectral radius
  with a nonnegative unit eigenvector, connected underlying graph, and unique negative edge on a
  shortest chordless negative cycle;
* **Theorem 1.1**: for every unbalanced signed $(r, s)$-bipartite graph $\Gamma$ ($3 \le r \le s$)
  containing no negative $C_4$, $\rho(\Gamma) \le f(r, s)$, with equality if and only if $\Gamma$
  is switching isomorphic to $\Gamma_{r,s}$;
* **Theorem 1.2**: for every unbalanced signed bipartite graph $\Gamma$ of order $n \ge 6$
  containing no negative $C_4$, $\rho(\Gamma) \le \mathrm{orderExtremalBound}(n)$, with equality
  if and only if $\Gamma$ is switching isomorphic to $\Gamma_{\lfloor n / 2 \rfloor, \lceil n / 2
  \rceil}$;
* non-vacuity and joint-consistency witnesses on canonical graphs $\Gamma_{r,s}$ for all
  $3 \le r \le s$ (including $r = s = 3$, $r = 3, s = 4$, balanced even/odd orders $n \ge 6$,
  and strict inequality at $r = 3, s = 5$).

## Main declarations

* `isIso_extremalGraph_of_unique_negEdge_maximizer`,
  `isSwitchingIso_extremalGraph_of_unique_negEdge_maximizer`: Claim 3.12 isomorphism with
  $\Gamma_{r,s}$.
* `spectralRadius_le_extremalBound`, `spectralRadius_eq_extremalBound_iff`: Theorem 1.1.
* `spectralRadius_le_orderExtremalBound`, `spectralRadius_eq_orderExtremalBound_iff`:
  Theorem 1.2.
* `nonvacuity_extremalClass_three_three`, `nonvacuity_extremalClass_three_four`,
  `nonvacuity_extremalClass_of_le`, `nonvacuity_orderExtremal_of_le`,
  `nonvacuity_strict_orderExtremal_three_five`: non-degenerate intended-domain witnesses.

## Source correspondence

Corresponds to `signedbi-8.tex`:
* Section 1, Theorem 1.1 (`\label{N1}`, lines 397–404): `spectralRadius_le_extremalBound`,
  `spectralRadius_eq_extremalBound_iff`.
* Section 1, Theorem 1.2 (`\label{N2}`, lines 408–417): `spectralRadius_le_orderExtremalBound`,
  `spectralRadius_eq_orderExtremalBound_iff`.
* Section 3, Claim 3.12 (`\label{fin}`, lines 1092–1143):
  `isIso_extremalGraph_of_unique_negEdge_maximizer`,
  `isSwitchingIso_extremalGraph_of_unique_negEdge_maximizer`.
* Section 4 (`\label{N2}`, lines 1146–1173): proof of Theorem 1.2 via Theorem 1.1 and Lemma 2.7.

## Formalization Notes

None.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2604_14673

/-! ### 1. Exact Isomorphism with $\Gamma_{r,s}$ (Claim 3.12) -/

private lemma card_sdiff_pair_eq {V : Type*} [DecidableEq V] {A B : Finset V} {a b c : V}
    (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hsub : B ⊆ A \ {a, b, c}) (hsub2 : (A \ {a, b, c}) ⊆ B) :
    B.card + 3 = A.card := by
  have hB : B = A \ {a, b, c} := Finset.Subset.antisymm hsub hsub2
  have hsub3 : ({a, b, c} : Finset V) ⊆ A := by
    intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl; exacts [ha, hb, hc]
  have hc3 : ({a, b, c} : Finset V).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc]
  have hle : 3 ≤ A.card := hc3 ▸ Finset.card_le_card hsub3
  rw [hB, Finset.card_sdiff_of_subset hsub3, hc3]
  omega

/-- A connected bipartite spectral-radius maximizer `Γstar` in `InExtremalClass r s` whose
nonnegative unit eigenvector vanishes on at most two vertices and whose unique negative edge lies
on a chordless 6-cycle is isomorphic as a signed graph to `extremalGraph r s`. -/
theorem isIso_extremalGraph_of_unique_negEdge_maximizer
    {V : Type*} [Fintype V]
    {Γstar : SignedSimpleGraph V} {r s : ℕ}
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
    Γstar.IsIso (extremalGraph r s) := by
  classical
  have hXY : ∀ a ∈ X, ∀ b ∈ Y, a ≠ b :=
    fun a ha b hb h ↦ Finset.disjoint_left.mp hdisj ha (h ▸ hb)
  have hnodup : [v₂, v₃, v₄, v₅, v₆, v₁].Nodup := hC_neg.1.support_nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false] at hnodup
  obtain ⟨hn₂, hn₃, hn₄, hn₅, -, -⟩ := hnodup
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
    rcases hm with h | h | h | h | h | h; exacts [e1 h, e2 h, e3 h, e4 h, e5 h, e6 h]
  have sym2_same : ∀ {a b c d : V}, a ∈ X → b ∈ Y → c ∈ X → d ∈ Y →
      s(a, b) = s(c, d) → a = c ∧ b = d := fun ha hb hc hd h ↦ by
    rcases Sym2.eq_iff.mp h with h1 | ⟨rfl, -⟩; exacts [h1, (hXY _ ha _ hd rfl).elim]
  have sym2_swap : ∀ {a b c d : V}, a ∈ X → b ∈ Y → c ∈ Y → d ∈ X →
      s(a, b) = s(c, d) → a = d ∧ b = c := fun ha hb hc hd h ↦ by
    rcases Sym2.eq_iff.mp h with ⟨rfl, -⟩ | h1; exacts [(hXY _ ha _ hc rfl).elim, h1]
  have hnadj₁₄ : ¬ Γstar.graph.Adj v₁ v₄ := check_chord v₁ v₄ (by simp) (by simp)
    (fun h ↦ hv₂₄ (sym2_same hv₁X hv₄Y hv₁X hv₂Y h).2.symm)
    (fun h ↦ hv₁₃ (sym2_swap hv₁X hv₄Y hv₂Y hv₃X h).1)
    (fun h ↦ hv₁₃ (sym2_same hv₁X hv₄Y hv₃X hv₄Y h).1)
    (fun h ↦ hv₁₅ (sym2_swap hv₁X hv₄Y hv₄Y hv₅X h).1)
    (fun h ↦ hv₁₅ (sym2_same hv₁X hv₄Y hv₅X hv₆Y h).1)
    (fun h ↦ hv₄₆ (sym2_swap hv₁X hv₄Y hv₆Y hv₁X h).2)
  have hnadj₃₆ : ¬ Γstar.graph.Adj v₃ v₆ := check_chord v₃ v₆ (by simp) (by simp)
    (fun h ↦ hv₁₃ (sym2_same hv₃X hv₆Y hv₁X hv₂Y h).1.symm)
    (fun h ↦ hv₂₆ (sym2_swap hv₃X hv₆Y hv₂Y hv₃X h).2.symm)
    (fun h ↦ hv₄₆ (sym2_same hv₃X hv₆Y hv₃X hv₄Y h).2.symm)
    (fun h ↦ hv₃₅ (sym2_swap hv₃X hv₆Y hv₄Y hv₅X h).1)
    (fun h ↦ hv₃₅ (sym2_same hv₃X hv₆Y hv₅X hv₆Y h).1)
    (fun h ↦ hv₁₃ (sym2_swap hv₃X hv₆Y hv₆Y hv₁X h).1.symm)
  have hnadj₅₂ : ¬ Γstar.graph.Adj v₅ v₂ := check_chord v₅ v₂ (by simp) (by simp)
    (fun h ↦ hv₁₅ (sym2_same hv₅X hv₂Y hv₁X hv₂Y h).1.symm)
    (fun h ↦ hv₃₅ (sym2_swap hv₅X hv₂Y hv₂Y hv₃X h).1.symm)
    (fun h ↦ hv₂₄ (sym2_same hv₅X hv₂Y hv₃X hv₄Y h).2)
    (fun h ↦ hv₂₄ (sym2_swap hv₅X hv₂Y hv₄Y hv₅X h).2)
    (fun h ↦ hv₂₆ (sym2_same hv₅X hv₂Y hv₅X hv₆Y h).2)
    (fun h ↦ hv₁₅ (sym2_swap hv₅X hv₂Y hv₆Y hv₁X h).1.symm)
  have hpos_out := pos_outside_unique_negEdge hcls hmax hdisj huniv hX hY hbip hx_nn hx1 hx_eig
    hzero_three hconn hv₁X hv₂Y hC_neg hC_chord hneg_iff
  obtain ⟨hX₁, hY₁⟩ := parts_eq_empty_of_unique_negEdge hcls hmax hdisj huniv hX hY hbip
    hx_nn hx1 hx_eig hzero_three hconn hv₁X hv₂Y hC_neg hC_chord hneg_iff
  have adj_of_no_k22 : ∀ a b : V, a ∈ X → b ∈ Y → a ≠ v₁ → b ≠ v₂ →
      ¬ (Γstar.graph.Adj v₁ b ∧ Γstar.graph.Adj a v₂) → Γstar.graph.Adj a b := by
    intro a b haX hbY ha₁ hb₂ hno
    by_contra hnadj
    have hcls' := inExtremalClass_addPosEdge_of_unique_negEdge hcls hdisj huniv hX hY hbip
      hv₁X hv₂Y h₁₂ hneg_iff haX hbY ha₁ hb₂ hnadj hno
    have hpos_a : 0 < x a := hpos_out a ha₁ (hXY a haX v₂ hv₂Y)
    have hlt := Γstar.index_lt_addPosEdge (fun h0 ↦ by simp [h0] at hx1) hx_eig
      (mul_nonneg (hx_nn a) (hx_nn b)) (Or.inl hpos_a.ne') (hXY a haX b hbY) hnadj
    linarith [hmax _ hcls']
  have mem_nf : ∀ {a b : V}, a ∈ Γstar.graph.neighborFinset b ↔ Γstar.graph.Adj b a := by
    simp [SimpleGraph.mem_neighborFinset]
  have hnb_v₂ : Γstar.graph.neighborFinset v₂ = {v₁, v₃} := by
    refine Finset.Subset.antisymm (fun u hu ↦ ?_) (fun u hu ↦ ?_)
    · by_contra hnu; exact Finset.notMem_empty u (hX₁ ▸ Finset.mem_sdiff.mpr ⟨hu, hnu⟩)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl; exacts [mem_nf.mpr h₁₂.symm, mem_nf.mpr h₂₃]
  have hnb_v₁ : Γstar.graph.neighborFinset v₁ = {v₂, v₆} := by
    refine Finset.Subset.antisymm (fun w hw ↦ ?_) (fun w hw ↦ ?_)
    · by_contra hnw; exact Finset.notMem_empty w (hY₁ ▸ Finset.mem_sdiff.mpr ⟨hw, hnw⟩)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl; exacts [mem_nf.mpr h₁₂, mem_nf.mpr h₆₁.symm]
  let X₂ := Γstar.graph.neighborFinset v₆ \ {v₁, v₅}
  let Y₂ := Γstar.graph.neighborFinset v₃ \ {v₂, v₄}
  have hX₂_sub : X₂ ⊆ X \ {v₁, v₃, v₅} := fun u hu ↦ by
    obtain ⟨hu_adj, hu_ne⟩ := Finset.mem_sdiff.mp hu; rw [mem_nf] at hu_adj
    refine Finset.mem_sdiff.mpr ⟨hbip.symm.mem_of_mem_adj hv₆Y hu_adj, ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu_ne ⊢
    rintro (rfl | rfl | rfl); exacts [hu_ne (Or.inl rfl), hnadj₃₆ hu_adj.symm, hu_ne (Or.inr rfl)]
  have hY₂_sub : Y₂ ⊆ Y \ {v₂, v₄, v₆} := fun z hz ↦ by
    obtain ⟨hz_adj, hz_ne⟩ := Finset.mem_sdiff.mp hz; rw [mem_nf] at hz_adj
    refine Finset.mem_sdiff.mpr ⟨hbip.mem_of_mem_adj hv₃X hz_adj, ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz_ne ⊢
    rintro (rfl | rfl | rfl); exacts [hz_ne (Or.inl rfl), hz_ne (Or.inr rfl), hnadj₃₆ hz_adj]
  have hX₂_sup : X \ {v₁, v₃, v₅} ⊆ X₂ := fun u hu ↦ by
    obtain ⟨huX, hu_ne⟩ := Finset.mem_sdiff.mp hu
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu_ne
    have hnadj_u₂ : ¬ Γstar.graph.Adj u v₂ := fun hadj ↦ by
      have hm : u ∈ ({v₁, v₃} : Finset V) := hnb_v₂ ▸ mem_nf.mpr hadj.symm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl; exacts [hu_ne.1 rfl, hu_ne.2.1 rfl]
    exact Finset.mem_sdiff.mpr ⟨mem_nf.mpr (adj_of_no_k22 u v₆ huX hv₆Y hu_ne.1 hv₂₆.symm
      (fun ⟨_, h⟩ ↦ hnadj_u₂ h)).symm, by simp [hu_ne.1, hu_ne.2.2]⟩
  have hY₂_sup : Y \ {v₂, v₄, v₆} ⊆ Y₂ := fun z hz ↦ by
    obtain ⟨hzY, hz_ne⟩ := Finset.mem_sdiff.mp hz
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz_ne
    have hnadj_1z : ¬ Γstar.graph.Adj v₁ z := fun hadj ↦ by
      have hm : z ∈ ({v₂, v₆} : Finset V) := hnb_v₁ ▸ mem_nf.mpr hadj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl; exacts [hz_ne.1 rfl, hz_ne.2.2 rfl]
    exact Finset.mem_sdiff.mpr ⟨mem_nf.mpr (adj_of_no_k22 v₃ z hv₃X hzY hv₁₃.symm hz_ne.1
      (fun ⟨h, _⟩ ↦ hnadj_1z h)), by simp [hz_ne.1, hz_ne.2.1]⟩
  have hX₂_eq : X₂ = X \ {v₁, v₃, v₅} := Finset.Subset.antisymm hX₂_sub hX₂_sup
  have hY₂_eq : Y₂ = Y \ {v₂, v₄, v₆} := Finset.Subset.antisymm hY₂_sub hY₂_sup
  have hX_3 : X₂.card + 3 = r := by
    rw [← hX]; exact card_sdiff_pair_eq hv₁X hv₃X hv₅X hv₁₃ hv₁₅ hv₃₅ hX₂_sub hX₂_sup
  have hY_3 : Y₂.card + 3 = s := by
    rw [← hY]; exact card_sdiff_pair_eq hv₂Y hv₄Y hv₆Y hv₂₄ hv₂₆ hv₄₆ hY₂_sub hY₂_sup
  have hX₂_fin : X₂.card = r - 3 := by omega
  have hY₂_fin : Y₂.card = s - 3 := by omega
  let eX₂ : X₂ ≃ Fin (r - 3) := Fintype.equivFinOfCardEq (by simp [hX₂_fin])
  let eY₂ : Y₂ ≃ Fin (s - 3) := Fintype.equivFinOfCardEq (by simp [hY₂_fin])
  have hr3 : 3 ≤ r := hcls.three_le_left
  have hs3 : 3 ≤ s := hcls.three_le_right
  let toX : V → Fin r := fun v ↦
    if v = v₁ then ⟨0, by omega⟩
    else if v = v₃ then ⟨1, by omega⟩
    else if v = v₅ then ⟨2, by omega⟩
    else if hv : v ∈ X₂ then ⟨(eX₂ ⟨v, hv⟩).val + 3, by omega⟩
    else ⟨0, by omega⟩
  let toY : V → Fin s := fun v ↦
    if v = v₂ then ⟨0, by omega⟩
    else if v = v₆ then ⟨1, by omega⟩
    else if v = v₄ then ⟨2, by omega⟩
    else if hv : v ∈ Y₂ then ⟨(eY₂ ⟨v, hv⟩).val + 3, by omega⟩
    else ⟨0, by omega⟩
  let invX : Fin r → V := fun i ↦
    if h0 : i.val = 0 then v₁
    else if h1 : i.val = 1 then v₃
    else if h2 : i.val = 2 then v₅
    else (eX₂.symm ⟨i.val - 3, by omega⟩).1
  let invY : Fin s → V := fun j ↦
    if h0 : j.val = 0 then v₂
    else if h1 : j.val = 1 then v₆
    else if h2 : j.val = 2 then v₄
    else (eY₂.symm ⟨j.val - 3, by omega⟩).1
  have invX_mem : ∀ i : Fin r, invX i ∈ X := fun i ↦ by
    dsimp only [invX]; split_ifs with h0 h1 h2
    · exact hv₁X
    · exact hv₃X
    · exact hv₅X
    · exact (Finset.mem_sdiff.mp (hX₂_sub (eX₂.symm ⟨i.val - 3, by omega⟩).2)).1
  have invY_mem : ∀ j : Fin s, invY j ∈ Y := fun j ↦ by
    dsimp only [invY]; split_ifs with h0 h1 h2
    · exact hv₂Y
    · exact hv₆Y
    · exact hv₄Y
    · exact (Finset.mem_sdiff.mp (hY₂_sub (eY₂.symm ⟨j.val - 3, by omega⟩).2)).1
  let f : V → Fin r ⊕ Fin s := fun v ↦ if v ∈ X then .inl (toX v) else .inr (toY v)
  let g : Fin r ⊕ Fin s → V | .inl i => invX i | .inr j => invY j
  have hgf : ∀ v : V, g (f v) = v := fun v ↦ by
    dsimp only [f]
    by_cases hvX : v ∈ X
    · simp only [hvX, ↓reduceIte]; dsimp only [g, toX, invX]
      by_cases h1 : v = v₁; · rw [h1]; simp
      by_cases h3 : v = v₃; · rw [h3]; simp [hv₁₃.symm]
      by_cases h5 : v = v₅; · rw [h5]; simp [hv₁₅.symm, hv₃₅.symm]
      have hvX₂ : v ∈ X₂ := hX₂_eq ▸ Finset.mem_sdiff.mpr ⟨hvX, by simp [h1, h3, h5]⟩
      simp only [h1, h3, h5, hvX₂, ↓reduceIte, ↓reduceDIte]
      have h0 : ¬ (eX₂ ⟨v, hvX₂⟩).val + 3 = 0 := by omega
      have h1' : ¬ (eX₂ ⟨v, hvX₂⟩).val + 3 = 1 := by omega
      have h2' : ¬ (eX₂ ⟨v, hvX₂⟩).val + 3 = 2 := by omega
      simp only [h0, h1', h2', ↓reduceDIte, Nat.add_sub_cancel]
      have hfin : (⟨(eX₂ ⟨v, hvX₂⟩).val, (eX₂ ⟨v, hvX₂⟩).isLt⟩ : Fin (r - 3)) =
          eX₂ ⟨v, hvX₂⟩ := Fin.ext rfl
      rw [hfin, eX₂.symm_apply_apply]
    · simp only [hvX, ↓reduceIte]
      have hvY : v ∈ Y := by
        rcases (Set.mem_union _ _ _).mp (huniv ▸ Set.mem_univ v) with h | h
        · exact absurd h hvX
        · exact h
      dsimp only [g, toY, invY]
      by_cases h2 : v = v₂; · rw [h2]; simp
      by_cases h6 : v = v₆; · rw [h6]; simp [hv₂₆.symm]
      by_cases h4 : v = v₄; · rw [h4]; simp [hv₂₄.symm, hv₄₆]
      have hvY₂ : v ∈ Y₂ := hY₂_eq ▸ Finset.mem_sdiff.mpr ⟨hvY, by simp [h2, h6, h4]⟩
      simp only [h2, h6, h4, hvY₂, ↓reduceIte, ↓reduceDIte]
      have h0 : ¬ (eY₂ ⟨v, hvY₂⟩).val + 3 = 0 := by omega
      have h1' : ¬ (eY₂ ⟨v, hvY₂⟩).val + 3 = 1 := by omega
      have h2' : ¬ (eY₂ ⟨v, hvY₂⟩).val + 3 = 2 := by omega
      simp only [h0, h1', h2', ↓reduceDIte, Nat.add_sub_cancel]
      have hfin : (⟨(eY₂ ⟨v, hvY₂⟩).val, (eY₂ ⟨v, hvY₂⟩).isLt⟩ : Fin (s - 3)) =
          eY₂ ⟨v, hvY₂⟩ := Fin.ext rfl
      rw [hfin, eY₂.symm_apply_apply]
  have hfg : ∀ z : Fin r ⊕ Fin s, f (g z) = z := fun z ↦ by
    cases z with
    | inl i =>
      dsimp only [g, f]; simp only [invX_mem i, ↓reduceIte]; congr 1
      by_cases h0 : i.val = 0
      · have hi0 : invX i = v₁ := by dsimp only [invX]; simp [h0]
        rw [hi0]; exact Fin.ext (by dsimp only [toX]; simp [h0])
      by_cases h1 : i.val = 1
      · have hi1 : invX i = v₃ := by dsimp only [invX]; simp [h1]
        rw [hi1]; exact Fin.ext (by dsimp only [toX]; simp [h1, hv₁₃.symm])
      by_cases h2 : i.val = 2
      · have hi2 : invX i = v₅ := by dsimp only [invX]; simp [h2]
        rw [hi2]; exact Fin.ext (by dsimp only [toX]; simp [h2, hv₁₅.symm, hv₃₅.symm])
      let u := eX₂.symm ⟨i.val - 3, by omega⟩
      have hi3 : invX i = u.1 := by dsimp only [invX, u]; simp [h0, h1, h2]
      have hu_mem := (Finset.mem_sdiff.mp (hX₂_sub u.2)).2
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu_mem
      have hto : toX u.1 = ⟨(eX₂ u).val + 3, by omega⟩ := by
        dsimp only [toX]; simp [hu_mem.1, hu_mem.2.1, hu_mem.2.2, u.2]
      have heq : (eX₂ u).val = i.val - 3 := by dsimp only [u]; rw [eX₂.apply_symm_apply]
      rw [hi3, hto]; exact Fin.ext (by dsimp; omega)
    | inr j =>
      dsimp only [g, f]
      have hny : invY j ∉ X := fun hx ↦ hXY _ hx _ (invY_mem j) rfl
      simp only [hny, ↓reduceIte]; congr 1
      by_cases h0 : j.val = 0
      · have hj0 : invY j = v₂ := by dsimp only [invY]; simp [h0]
        rw [hj0]; exact Fin.ext (by dsimp only [toY]; simp [h0])
      by_cases h1 : j.val = 1
      · have hj1 : invY j = v₆ := by dsimp only [invY]; simp [h1]
        rw [hj1]; exact Fin.ext (by dsimp only [toY]; simp [h1, hv₂₆.symm])
      by_cases h2 : j.val = 2
      · have hj2 : invY j = v₄ := by dsimp only [invY]; simp [h2]
        rw [hj2]; exact Fin.ext (by dsimp only [toY]; simp [h2, hv₂₄.symm, hv₄₆])
      let w := eY₂.symm ⟨j.val - 3, by omega⟩
      have hj3 : invY j = w.1 := by dsimp only [invY, w]; simp [h0, h1, h2]
      have hw_mem := (Finset.mem_sdiff.mp (hY₂_sub w.2)).2
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw_mem
      have hto : toY w.1 = ⟨(eY₂ w).val + 3, by omega⟩ := by
        dsimp only [toY]; simp [hw_mem.1, hw_mem.2.2, hw_mem.2.1, w.2]
      have heq : (eY₂ w).val = j.val - 3 := by dsimp only [w]; rw [eY₂.apply_symm_apply]
      rw [hj3, hto]; exact Fin.ext (by dsimp; omega)
  let e : V ≃ Fin r ⊕ Fin s := ⟨f, g, hgf, hfg⟩
  have hadj_ij : ∀ (i : Fin r) (j : Fin s),
      Γstar.graph.Adj (invX i) (invY j) ↔
        (extremalGraph r s).graph.Adj (.inl i) (.inr j) := fun i j ↦ by
    have hinvX_props : (i.val = 0 → invX i = v₁) ∧ (i.val = 1 → invX i = v₃) ∧
        (i.val = 2 → invX i = v₅) ∧
        (3 ≤ i.val → invX i ∈ X₂ ∧ invX i ∈ X ∧ invX i ≠ v₁ ∧ invX i ≠ v₃ ∧ invX i ≠ v₅) := by
      refine ⟨fun h ↦ by simp [invX, h], fun h ↦ by simp [invX, h], fun h ↦ by simp [invX, h],
        fun hi ↦ ?_⟩
      have h0 : ¬ i.val = 0 := by omega
      have h1 : ¬ i.val = 1 := by omega
      have h2 : ¬ i.val = 2 := by omega
      dsimp only [invX]; simp only [h0, h1, h2, ↓reduceDIte]
      have hm := (eX₂.symm ⟨i.val - 3, by omega⟩).2
      obtain ⟨hX', hn⟩ := Finset.mem_sdiff.mp (hX₂_sub hm)
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
      exact ⟨hm, hX', hn.1, hn.2.1, hn.2.2⟩
    have hinvY_props : (j.val = 0 → invY j = v₂) ∧ (j.val = 1 → invY j = v₆) ∧
        (j.val = 2 → invY j = v₄) ∧
        (3 ≤ j.val → invY j ∈ Y₂ ∧ invY j ∈ Y ∧ invY j ≠ v₂ ∧ invY j ≠ v₄ ∧ invY j ≠ v₆) := by
      refine ⟨fun h ↦ by simp [invY, h], fun h ↦ by simp [invY, h], fun h ↦ by simp [invY, h],
        fun hj ↦ ?_⟩
      have h0 : ¬ j.val = 0 := by omega
      have h1 : ¬ j.val = 1 := by omega
      have h2 : ¬ j.val = 2 := by omega
      dsimp only [invY]; simp only [h0, h1, h2, ↓reduceDIte]
      have hm := (eY₂.symm ⟨j.val - 3, by omega⟩).2
      obtain ⟨hY', hn⟩ := Finset.mem_sdiff.mp (hY₂_sub hm)
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
      exact ⟨hm, hY', hn.1, hn.2.1, hn.2.2⟩
    have hadj_of_ge3 : ∀ a ∈ X₂, Γstar.graph.Adj a v₄ := fun a ha ↦ by
      obtain ⟨haX, ha_ne⟩ := Finset.mem_sdiff.mp (hX₂_sub ha)
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha_ne
      exact adj_of_no_k22 a v₄ haX hv₄Y ha_ne.1 hv₂₄.symm (fun ⟨h, _⟩ ↦ hnadj₁₄ h)
    have hadj_v₅_ge3 : ∀ b ∈ Y₂, Γstar.graph.Adj v₅ b := fun b hb ↦ by
      obtain ⟨hbY, hb_ne⟩ := Finset.mem_sdiff.mp (hY₂_sub hb)
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hb_ne
      exact adj_of_no_k22 v₅ b hv₅X hbY hv₁₅.symm hb_ne.1 (fun ⟨_, h⟩ ↦ hnadj₅₂ h)
    have hadj_ge3_ge3 : ∀ a ∈ X₂, ∀ b ∈ Y₂, Γstar.graph.Adj a b := fun a ha b hb ↦ by
      obtain ⟨haX, ha_ne⟩ := Finset.mem_sdiff.mp (hX₂_sub ha)
      obtain ⟨hbY, hb_ne⟩ := Finset.mem_sdiff.mp (hY₂_sub hb)
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha_ne hb_ne
      have hnadj_1b : ¬ Γstar.graph.Adj v₁ b := fun hadj ↦ by
        have hm : b ∈ ({v₂, v₆} : Finset V) := hnb_v₁ ▸ mem_nf.mpr hadj
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl; exacts [hb_ne.1 rfl, hb_ne.2.2 rfl]
      exact adj_of_no_k22 a b haX hbY ha_ne.1 hb_ne.1 (fun ⟨h, _⟩ ↦ hnadj_1b h)
    rcases (by omega : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ 3 ≤ i.val) with h0 | h1 | h2 | hi3 <;>
      rcases (by omega : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 ∨ 3 ≤ j.val) with k0 | k1 | k2 | kj3
    · rw [hinvX_props.1 h0, hinvY_props.1 k0]; simp [h0, k0, h₁₂]
    · rw [hinvX_props.1 h0, hinvY_props.2.1 k1]; simp [h0, k1, h₆₁.symm]
    · rw [hinvX_props.1 h0, hinvY_props.2.2.1 k2]; simp [h0, k2, hnadj₁₄]
    · rw [hinvX_props.1 h0]
      have hy := (hinvY_props.2.2.2 kj3).2
      have hna : ¬ Γstar.graph.Adj v₁ (invY j) := fun hadj ↦ by
        have hm : invY j ∈ ({v₂, v₆} : Finset V) := hnb_v₁ ▸ mem_nf.mpr hadj
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h | h; exacts [hy.2.1 h, hy.2.2.2 h]
      simp only [adj_extremalGraph_inl_inr_iff, hna, false_iff, not_or, not_and]; omega
    · rw [hinvX_props.2.1 h1, hinvY_props.1 k0]; simp [h1, k0, h₂₃.symm]
    · rw [hinvX_props.2.1 h1, hinvY_props.2.1 k1]; simp [h1, k1, hnadj₃₆]
    · rw [hinvX_props.2.1 h1, hinvY_props.2.2.1 k2]; simp [h1, k2, h₃₄]
    · rw [hinvX_props.2.1 h1]
      have ha : Γstar.graph.Adj v₃ (invY j) :=
        mem_nf.mp (Finset.mem_sdiff.mp (hinvY_props.2.2.2 kj3).1).1
      simp only [adj_extremalGraph_inl_inr_iff, ha, true_iff]; left; omega
    · rw [hinvX_props.2.2.1 h2, hinvY_props.1 k0]; simp [h2, k0, hnadj₅₂]
    · rw [hinvX_props.2.2.1 h2, hinvY_props.2.1 k1]
      simp only [adj_extremalGraph_inl_inr_iff, h₅₆, true_iff]; left; omega
    · rw [hinvX_props.2.2.1 h2, hinvY_props.2.2.1 k2]
      simp only [adj_extremalGraph_inl_inr_iff, h₄₅.symm, true_iff]; left; omega
    · rw [hinvX_props.2.2.1 h2]
      have ha := hadj_v₅_ge3 (invY j) (hinvY_props.2.2.2 kj3).1
      simp only [adj_extremalGraph_inl_inr_iff, ha, true_iff]; left; omega
    · rw [hinvY_props.1 k0]
      have hx := (hinvX_props.2.2.2 hi3).2
      have hna : ¬ Γstar.graph.Adj (invX i) v₂ := fun hadj ↦ by
        have hm : invX i ∈ ({v₁, v₃} : Finset V) := hnb_v₂ ▸ mem_nf.mpr hadj.symm
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h | h; exacts [hx.2.1 h, hx.2.2.1 h]
      simp only [adj_extremalGraph_inl_inr_iff, hna, false_iff, not_or, not_and]; omega
    · rw [hinvY_props.2.1 k1]
      have ha := (mem_nf.mp (Finset.mem_sdiff.mp (hinvX_props.2.2.2 hi3).1).1).symm
      simp only [adj_extremalGraph_inl_inr_iff, ha, true_iff]; left; omega
    · rw [hinvY_props.2.2.1 k2]
      have ha := hadj_of_ge3 (invX i) (hinvX_props.2.2.2 hi3).1
      simp only [adj_extremalGraph_inl_inr_iff, ha, true_iff]; left; omega
    · have ha := hadj_ge3_ge3 (invX i) (hinvX_props.2.2.2 hi3).1 (invY j) (hinvY_props.2.2.2 kj3).1
      simp only [adj_extremalGraph_inl_inr_iff, ha, true_iff]; left; omega
  refine ⟨e, SignedSimpleGraph.ext_adj_isNegEdge (fun a b ↦ ?_) (fun a b ↦ ?_)⟩
  · rw [SignedSimpleGraph.adj_mapEquiv_iff]
    change Γstar.graph.Adj (g a) (g b) ↔ (extremalGraph r s).graph.Adj a b
    cases a with
    | inl i =>
      cases b with
      | inl i' =>
        simp only [g, not_adj_extremalGraph_inl_inl, iff_false]
        exact fun h ↦ hXY _ (invX_mem i') _ (hbip.mem_of_mem_adj (invX_mem i) h) rfl
      | inr j => exact hadj_ij i j
    | inr j =>
      cases b with
      | inl i =>
        rw [SimpleGraph.adj_comm, (extremalGraph r s).graph.adj_comm]; exact hadj_ij i j
      | inr j' =>
        simp only [g, not_adj_extremalGraph_inr_inr, iff_false]
        exact fun h ↦ hXY _ (hbip.symm.mem_of_mem_adj (invY_mem j) h) _ (invY_mem j') rfl
  · rw [SignedSimpleGraph.isNegEdge_mapEquiv_iff, hneg_iff, isNegEdge_extremalGraph_iff]
    change s(g a, g b) = s(v₁, v₂) ↔ _
    have hv₁_g : v₁ = g (.inl ⟨0, by omega⟩) := by simp [g, invX]
    have hv₂_g : v₂ = g (.inr ⟨0, by omega⟩) := by simp [g, invY]
    have hinj : Function.Injective g := Equiv.injective ⟨g, f, hfg, hgf⟩
    rw [hv₁_g, hv₂_g]
    change Sym2.map g s(a, b) = Sym2.map g s(.inl ⟨0, by omega⟩, .inr ⟨0, by omega⟩) ↔ _
    rw [(Sym2.map.injective hinj).eq_iff]
    cases a with
    | inl i =>
      cases b with
      | inl i' => simp
      | inr j =>
        constructor
        · intro h
          simp only [Sym2.eq_iff, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq,
            and_false, or_false, Fin.ext_iff] at h
          exact ⟨i, j, h.1, h.2, Or.inl ⟨rfl, rfl⟩⟩
        · rintro ⟨i', j', hi', hj', ⟨h1, h2⟩ | ⟨h1, _⟩⟩
          · cases h1; cases h2; simp [Fin.ext_iff, hi', hj']
          · cases h1
    | inr j =>
      cases b with
      | inl i =>
        constructor
        · intro h
          simp only [Sym2.eq_iff, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq,
            and_false, false_or, Fin.ext_iff] at h
          exact ⟨i, j, h.2, h.1, Or.inr ⟨rfl, rfl⟩⟩
        · rintro ⟨i', j', hi', hj', ⟨h1, _⟩ | ⟨h1, h2⟩⟩
          · cases h1
          · cases h1; cases h2; simp [Fin.ext_iff, hi', hj']
      | inr j' => simp

/-- A connected bipartite spectral-radius maximizer `Γstar` in `InExtremalClass r s` whose
nonnegative unit eigenvector vanishes on at most two vertices and whose unique negative edge lies
on a chordless 6-cycle is switching isomorphic to `extremalGraph r s`. -/
theorem isSwitchingIso_extremalGraph_of_unique_negEdge_maximizer
    {V : Type*} [Fintype V]
    {Γstar : SignedSimpleGraph V} {r s : ℕ}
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
    Γstar.IsSwitchingIso (extremalGraph r s) :=
  (isIso_extremalGraph_of_unique_negEdge_maximizer hcls hmax hdisj huniv hX hY hbip hx_nn hx1
    hx_eig hzero_three hconn hv₁X hv₂Y hC_neg hC_chord hneg_iff).isSwitchingIso

/-! ### 2. Maximizer Classification in $\mathbf{\Gamma}_{r,s}$ and Proof of Theorem 1.1 -/

private lemma exists_unique_negEdge_sixCycle_of_maximizer
    {V : Type*} [Fintype V] {Γstar : SignedSimpleGraph V} {r s : ℕ}
    (hrs : r ≤ s) (hs4 : 4 ≤ s)
    (hcls : Γstar.InExtremalClass r s)
    (hmax : ∀ Γ' : SignedSimpleGraph V, Γ'.InExtremalClass r s → Γ'.index ≤ Γstar.index)
    {X Y : Finset V} (hdisj : Disjoint X Y)
    (huniv : (X : Set V) ∪ (Y : Set V) = Set.univ)
    (hX : X.card = r) (hY : Y.card = s)
    (hbip : Γstar.graph.IsBipartiteWith (X : Set V) (Y : Set V))
    {x : V → ℝ} (hx_nn : ∀ v, 0 ≤ x v) (hx1 : x ⬝ᵥ x = 1)
    (hx_eig : Γstar.adjMatrix *ᵥ x = Γstar.index • x) :
    Γstar.IsSwitchingIso (extremalGraph r s) := by
  classical
  obtain ⟨hzero_three, hconn, v₁, v₂, hv₁X, hv₂Y, h₁₂, p, hC'_neg, hC'_chord, hneg_iff⟩ :=
    maximizer_unique_negEdge_on_shortest_cycle hrs hs4 hcls hmax hdisj huniv hX hY hbip
      hx_nn hx1 hx_eig
  have hlen6 : (SimpleGraph.Walk.cons h₁₂ p).length = 6 :=
    length_eq_six_of_unique_negEdge hcls hmax hdisj huniv hX hY hbip hx_nn hx1 hx_eig
      hzero_three hconn hv₁X hv₂Y hC'_neg hC'_chord hneg_iff
  match p with
  | .nil => simp at hlen6
  | .cons _ .nil => simp at hlen6
  | .cons _ (.cons _ .nil) => simp at hlen6
  | .cons _ (.cons _ (.cons _ .nil)) => simp at hlen6
  | .cons _ (.cons _ (.cons _ (.cons _ .nil))) => simp at hlen6
  | .cons _ (.cons _ (.cons _ (.cons _ (.cons _ .nil)))) =>
    exact isSwitchingIso_extremalGraph_of_unique_negEdge_maximizer hcls hmax hdisj huniv hX hY
      hbip hx_nn hx1 hx_eig hzero_three hconn hv₁X hv₂Y hC'_neg hC'_chord hneg_iff
  | .cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ _))))) =>
    simp only [SimpleGraph.Walk.length_cons] at hlen6; omega

private lemma maximizer_isSwitchingIso_extremalGraph
    {V : Type*} [Fintype V] {Γ : SignedSimpleGraph V} {r s : ℕ}
    (hrs : r ≤ s) (hs4 : 4 ≤ s) (hcls : Γ.InExtremalClass r s)
    (hmax : ∀ Γ' : SignedSimpleGraph V, Γ'.InExtremalClass r s → Γ'.index ≤ Γ.index) :
    Γ.IsSwitchingIso (extremalGraph r s) := by
  obtain ⟨X₀, -, -, -, hX₀, -, -⟩ := hcls.hasBipartiteSizes
  have hX₀_pos : 0 < X₀.card := by have hr := hcls.three_le_left; omega
  obtain ⟨x₀, -⟩ := Finset.card_pos.mp hX₀_pos
  have : Nonempty V := ⟨x₀⟩
  obtain ⟨Γstar, hsw, x, hx_nn, hx1, hx_eig⟩ := Γ.exists_isSwitchingEquiv_nonneg_unit_eigenvector
  have hcls_star : Γstar.InExtremalClass r s := (hsw.inExtremalClass_iff r s).mp hcls
  have hmax_star : ∀ Γ' : SignedSimpleGraph V,
      Γ'.InExtremalClass r s → Γ'.index ≤ Γstar.index :=
    fun Γ' hΓ' ↦ (hmax Γ' hΓ').trans_eq hsw.index_eq
  obtain ⟨X, Y, hdisj, huniv, hX, hY, hbip⟩ := hcls_star.hasBipartiteSizes
  exact hsw.isSwitchingIso.trans
    (exists_unique_negEdge_sixCycle_of_maximizer hrs hs4 hcls_star hmax_star
      hdisj huniv hX hY hbip hx_nn hx1 hx_eig)

/-- Spectral-radius upper bound for fixed bipartite sizes: for every finite unbalanced signed
`(r, s)`-bipartite graph `Γ` with `r ≤ s` containing no negative $C_4$,
`Γ.spectralRadius ≤ extremalBound r s`. -/
theorem spectralRadius_le_extremalBound {V : Type*} [Fintype V]
    {Γ : SignedSimpleGraph V} {r s : ℕ}
    (hrs : r ≤ s) (hunb : Γ.IsUnbalanced) (hbip : Γ.HasBipartiteSizes r s)
    (hc4 : Γ.IsNegC4Free) :
    Γ.spectralRadius ≤ extremalBound r s := by
  have hr : 3 ≤ r :=
    SignedSimpleGraph.three_le_left_of_unbalanced_bipartite_negC4Free hunb hbip hc4
  have hs : 3 ≤ s := le_trans hr hrs
  by_cases hs3 : s = 3
  · have hr3 : r = 3 := by omega
    subst hr3; subst hs3
    have hiso := isSwitchingIso_extremalGraph_three_three_of_unbalanced_negC4Free hunb hbip hc4
    rw [hiso.spectralRadius_eq, spectralRadius_extremalGraph_three_three,
      extremalBound_three_three]
  · have hs4 : 4 ≤ s := by omega
    have hcard : Fintype.card V = Fintype.card (Fin r ⊕ Fin s) := by
      rw [hbip.card_eq_add, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    let e : V ≃ Fin r ⊕ Fin s := Fintype.equivOfCardEq hcard
    have hiso_e : Γ.IsSwitchingIso (Γ.mapEquiv e) := SignedSimpleGraph.IsIso.isSwitchingIso ⟨e, rfl⟩
    obtain ⟨Γ₀, hΓ₀_cls, hΓ₀_max⟩ := exists_maximizer_inExtremalClass.{0} hr hs
    have hle_ρ : Γ.spectralRadius ≤ Γ₀.spectralRadius := by
      rw [hiso_e.spectralRadius_eq]
      exact (hΓ₀_max (Γ.mapEquiv e) ((hiso_e.inExtremalClass_iff r s).mp ⟨hunb, hbip, hc4⟩)).1
    have hmax₀ : ∀ Γ' : SignedSimpleGraph (Fin r ⊕ Fin s),
        Γ'.InExtremalClass r s → Γ'.index ≤ Γ₀.index := fun Γ' hΓ' ↦ (hΓ₀_max Γ' hΓ').2
    have hiso₀ := maximizer_isSwitchingIso_extremalGraph hrs hs4 hΓ₀_cls hmax₀
    rwa [hiso₀.spectralRadius_eq, spectralRadius_extremalGraph hr hs] at hle_ρ

/-- Equality characterization for fixed bipartite sizes: for every finite unbalanced signed
`(r, s)`-bipartite graph `Γ` with `r ≤ s` containing no negative $C_4$,
`Γ.spectralRadius = extremalBound r s` if and only if `Γ` is switching isomorphic to
`extremalGraph r s`. -/
theorem spectralRadius_eq_extremalBound_iff {V : Type*} [Fintype V]
    {Γ : SignedSimpleGraph V} {r s : ℕ}
    (hrs : r ≤ s) (hunb : Γ.IsUnbalanced) (hbip : Γ.HasBipartiteSizes r s)
    (hc4 : Γ.IsNegC4Free) :
    Γ.spectralRadius = extremalBound r s ↔ Γ.IsSwitchingIso (extremalGraph r s) := by
  have hr : 3 ≤ r :=
    SignedSimpleGraph.three_le_left_of_unbalanced_bipartite_negC4Free hunb hbip hc4
  have hs : 3 ≤ s := le_trans hr hrs
  constructor
  · intro heq
    by_cases hs3 : s = 3
    · have hr3 : r = 3 := by omega
      subst hr3; subst hs3
      exact isSwitchingIso_extremalGraph_three_three_of_unbalanced_negC4Free hunb hbip hc4
    · have hs4 : 4 ≤ s := by omega
      have hcls : Γ.InExtremalClass r s := ⟨hunb, hbip, hc4⟩
      have hmax : ∀ Γ' : SignedSimpleGraph V, Γ'.InExtremalClass r s → Γ'.index ≤ Γ.index := by
        intro Γ' hΓ'
        have hle := spectralRadius_le_extremalBound hrs hΓ'.1 hΓ'.2.1 hΓ'.2.2
        rwa [← hΓ'.spectralRadius_eq_index, ← hcls.spectralRadius_eq_index, heq]
      exact maximizer_isSwitchingIso_extremalGraph hrs hs4 hcls hmax
  · intro hiso
    rw [hiso.spectralRadius_eq, spectralRadius_extremalGraph hr hs]

/-! ### 3. Fixed-Order Extremal Theorem (Theorem 1.2) -/

/-- Spectral-radius upper bound for fixed order: for every finite unbalanced signed bipartite graph
`Γ` containing no negative $C_4$, `Γ.spectralRadius ≤ orderExtremalBound (Fintype.card V)`. -/
theorem spectralRadius_le_orderExtremalBound {V : Type*} [Fintype V]
    {Γ : SignedSimpleGraph V} (hunb : Γ.IsUnbalanced) (hbip : Γ.graph.IsBipartite)
    (hc4 : Γ.IsNegC4Free) :
    Γ.spectralRadius ≤ orderExtremalBound (Fintype.card V) := by
  have hn : 6 ≤ Fintype.card V :=
    SignedSimpleGraph.six_le_card_of_unbalanced_bipartite_negC4Free hunb hbip hc4
  obtain ⟨r, s, hrs, hsum, hsizes⟩ :=
    SignedSimpleGraph.exists_hasBipartiteSizes_of_isBipartite hbip
  have hr : 3 ≤ r :=
    SignedSimpleGraph.three_le_left_of_unbalanced_bipartite_negC4Free hunb hsizes hc4
  have hs_eq : s = Fintype.card V - r := by omega
  calc
    Γ.spectralRadius ≤ extremalBound r s :=
      spectralRadius_le_extremalBound hrs hunb hsizes hc4
    _ = extremalBound r (Fintype.card V - r) := by rw [hs_eq]
    _ ≤ orderExtremalBound (Fintype.card V) :=
      extremalBound_le_orderExtremalBound hn hr (by omega)

/-- Equality characterization for fixed order: for every finite unbalanced signed bipartite graph
`Γ` containing no negative $C_4$, `Γ.spectralRadius = orderExtremalBound (Fintype.card V)` if and
only if `Γ` is switching isomorphic to `extremalGraph (Fintype.card V / 2) ((Fintype.card V + 1) /
2)`. -/
theorem spectralRadius_eq_orderExtremalBound_iff {V : Type*} [Fintype V]
    {Γ : SignedSimpleGraph V} (hunb : Γ.IsUnbalanced) (hbip : Γ.graph.IsBipartite)
    (hc4 : Γ.IsNegC4Free) :
    Γ.spectralRadius = orderExtremalBound (Fintype.card V) ↔
      Γ.IsSwitchingIso (extremalGraph (Fintype.card V / 2) ((Fintype.card V + 1) / 2)) := by
  have hn : 6 ≤ Fintype.card V :=
    SignedSimpleGraph.six_le_card_of_unbalanced_bipartite_negC4Free hunb hbip hc4
  constructor
  · intro heq
    obtain ⟨r, s, hrs, hsum, hsizes⟩ :=
      SignedSimpleGraph.exists_hasBipartiteSizes_of_isBipartite hbip
    have hr : 3 ≤ r :=
      SignedSimpleGraph.three_le_left_of_unbalanced_bipartite_negC4Free hunb hsizes hc4
    have hs_eq : s = Fintype.card V - r := by omega
    have hle₁ : Γ.spectralRadius ≤ extremalBound r s :=
      spectralRadius_le_extremalBound hrs hunb hsizes hc4
    have hle₂ : extremalBound r (Fintype.card V - r) ≤ orderExtremalBound (Fintype.card V) :=
      extremalBound_le_orderExtremalBound hn hr (by omega)
    have h_eb : extremalBound r (Fintype.card V - r) = orderExtremalBound (Fintype.card V) :=
      le_antisymm hle₂ (by rw [← hs_eq, ← heq]; exact hle₁)
    have hr_half : r = Fintype.card V / 2 :=
      (extremalBound_eq_orderExtremalBound_iff hn hr (by omega)).mp h_eb
    have hs_half : s = (Fintype.card V + 1) / 2 := by omega
    have hρ_eb : Γ.spectralRadius = extremalBound r s := by rw [heq, ← h_eb, hs_eq]
    have hiso : Γ.IsSwitchingIso (extremalGraph r s) :=
      (spectralRadius_eq_extremalBound_iff hrs hunb hsizes hc4).mp hρ_eb
    have hrew : ∀ {a b c d : ℕ}, a = c → b = d →
        Γ.IsSwitchingIso (extremalGraph a b) → Γ.IsSwitchingIso (extremalGraph c d) := by
      rintro a b _ _ rfl rfl h; exact h
    exact hrew hr_half hs_half hiso
  · intro hiso
    rw [hiso.spectralRadius_eq, spectralRadius_extremalGraph_half hn]

/-! ### 4. Non-Vacuity and Intended-Domain Consistency Witnesses -/

/-- Joint non-vacuity and equality witness at `(r, s) = (3, 3)` (`n = 6`): `extremalGraph 3 3` is
unbalanced, `(3, 3)`-bipartite, negative-$C_4$-free, and attains
`spectralRadius = extremalBound 3 3 = orderExtremalBound 6 = Real.sqrt 3`. -/
theorem nonvacuity_extremalClass_three_three :
    let Γ := extremalGraph 3 3
    Γ.InExtremalClass 3 3 ∧ Γ.graph.IsBipartite ∧ Fintype.card (Fin 3 ⊕ Fin 3) = 6 ∧
      Γ.spectralRadius = extremalBound 3 3 ∧ Γ.spectralRadius = orderExtremalBound 6 ∧
      Γ.spectralRadius = Real.sqrt 3 := by
  refine ⟨inExtremalClass_extremalGraph (by omega) (by omega),
    (hasBipartiteSizes_extremalGraph 3 3).isBipartite, by simp,
    spectralRadius_extremalGraph (by omega) (by omega), ?_,
    spectralRadius_extremalGraph_three_three⟩
  rw [spectralRadius_extremalGraph (by omega) (by omega),
    orderExtremalBound_eq_extremalBound (by omega)]

/-- Joint non-vacuity and equality witness at `(r, s) = (3, 4)` (`n = 7`): `extremalGraph 3 4` is
unbalanced, `(3, 4)`-bipartite, negative-$C_4$-free, and attains
`spectralRadius = extremalBound 3 4 = orderExtremalBound 7`. -/
theorem nonvacuity_extremalClass_three_four :
    let Γ := extremalGraph 3 4
    Γ.InExtremalClass 3 4 ∧ Γ.graph.IsBipartite ∧ Fintype.card (Fin 3 ⊕ Fin 4) = 7 ∧
      Γ.spectralRadius = extremalBound 3 4 ∧ Γ.spectralRadius = orderExtremalBound 7 := by
  refine ⟨inExtremalClass_extremalGraph (by omega) (by omega),
    (hasBipartiteSizes_extremalGraph 3 4).isBipartite, by simp,
    spectralRadius_extremalGraph (by omega) (by omega), ?_⟩
  rw [spectralRadius_extremalGraph (by omega) (by omega),
    orderExtremalBound_eq_extremalBound (by omega)]

/-- Joint non-vacuity and equality witness for fixed bipartite sizes across all `3 ≤ r ≤ s`:
`extremalGraph r s` lies in `InExtremalClass r s` and achieves `extremalBound r s`. -/
theorem nonvacuity_extremalClass_of_le {r s : ℕ} (hr : 3 ≤ r) (hrs : r ≤ s) :
    let Γ := extremalGraph r s
    Γ.InExtremalClass r s ∧ Γ.graph.IsBipartite ∧ Γ.spectralRadius = extremalBound r s :=
  ⟨inExtremalClass_extremalGraph hr (le_trans hr hrs),
    (hasBipartiteSizes_extremalGraph r s).isBipartite,
    spectralRadius_extremalGraph hr (le_trans hr hrs)⟩

/-- Joint non-vacuity and equality witness for fixed order across all `6 ≤ n`:
`extremalGraph (n / 2) ((n + 1) / 2)` has `n` vertices, is unbalanced, bipartite, and
negative-$C_4$-free, and attains `orderExtremalBound n`. -/
theorem nonvacuity_orderExtremal_of_le {n : ℕ} (hn : 6 ≤ n) :
    let Γ := extremalGraph (n / 2) ((n + 1) / 2)
    Γ.IsUnbalanced ∧ Γ.graph.IsBipartite ∧ Γ.IsNegC4Free ∧
      Fintype.card (Fin (n / 2) ⊕ Fin ((n + 1) / 2)) = n ∧
      Γ.spectralRadius = orderExtremalBound n := by
  have hcls := inExtremalClass_extremalGraph (r := n / 2) (s := (n + 1) / 2) (by omega) (by omega)
  refine ⟨hcls.1, hcls.2.1.isBipartite, hcls.2.2, ?_, spectralRadius_extremalGraph_half hn⟩
  simp; omega

/-- Strict-inequality witness at `n = 8`: `extremalGraph 3 5` is unbalanced, bipartite, and
negative-$C_4$-free with `(extremalGraph 3 5).spectralRadius < orderExtremalBound 8`. -/
theorem nonvacuity_strict_orderExtremal_three_five :
    let Γ := extremalGraph 3 5
    Γ.IsUnbalanced ∧ Γ.graph.IsBipartite ∧ Γ.IsNegC4Free ∧
      Fintype.card (Fin 3 ⊕ Fin 5) = 8 ∧ Γ.spectralRadius < orderExtremalBound 8 := by
  have hcls := inExtremalClass_extremalGraph (r := 3) (s := 5) (by omega) (by omega)
  refine ⟨hcls.1, hcls.2.1.isBipartite, hcls.2.2, by simp, ?_⟩
  rw [spectralRadius_extremalGraph (by omega) (by omega)]
  exact extremalBound_lt_orderExtremalBound_of_lt (n := 8) (r := 3) (by omega) (by omega) (by omega)

end Papers.arxiv_2604_14673
