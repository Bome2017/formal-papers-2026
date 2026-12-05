module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sanjaye Ramgoolam, Michał Studziński,
   "Degeneracy graph determinants and higher-dimensional Young diagrams", arXiv:2610.20368 (v1),
   https://arxiv.org/abs/2610.20368v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Rename
public import Papers.arxiv_2610_20368.GraphNewton

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Lattice.Fold

/-!
# Final-Layer-Excised Degeneracy Graphs and Graph Newton Factorization

Formalizes final-layer-excised degeneracy graphs $\Gamma_{[d]}$, restriction identities for
survival sets $S^{(i)}$ and admissible child sets $R_i$, the bijection
$V_L \simeq \bigsqcup_{d=1}^{d_{\max}} S^{(L-1)}_{[d]}$, rank-data compatibility, factorization of
graph Newton polynomials $N_T$, and univariate sibling evaluation under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2610_20368.contSnoc`, `Papers.arxiv_2610_20368.contInit`,
  `Papers.arxiv_2610_20368.contLast`: right-end continuation-tuple combinators.
- `Papers.arxiv_2610_20368.DegeneracyGraph.nodeAncestor`: layer-to-layer ancestor map.
- `Papers.arxiv_2610_20368.DegeneracyGraph.penultimateSurvivingSet`,
  `Papers.arxiv_2610_20368.DegeneracyGraph.maxPenultimateChildren`: $S^{(L-1)}_{[d]}$, $d_{\max}$.
- `Papers.arxiv_2610_20368.DegeneracyGraph.excisedGraph`,
  `Papers.arxiv_2610_20368.DegeneracyGraph.excisedNodeEmb`,
  `Papers.arxiv_2610_20368.DegeneracyGraph.survivingSet_excisedGraph_map`,
  `Papers.arxiv_2610_20368.DegeneracyGraph.admissibleChildren_excisedGraph_map`: $\Gamma_{[d]}$
  and restriction of survival and admissible child sets.
- `Papers.arxiv_2610_20368.DegeneracyGraph.finalNodeEquivExcisedSigma`,
  `Papers.arxiv_2610_20368.DegeneracyGraph.graphNewtonPoly_eq_excised_mul`,
  `Papers.arxiv_2610_20368.DegeneracyGraph.evalAtNode_graphNewtonPoly_eq_eval_sibling`,
  `Papers.arxiv_2610_20368.DegeneracyGraph.newtonEvalMatrix_diag_eq_excised_mul`: final-node
  bijection, Newton polynomial factorization, sibling restriction, and diagonal factorization.

## Source correspondence

Formalizes `arXiv:2610.20368v1` (`Proof-Geom-ExtendedV6.tex`), Section `sec:evalNewton`:
`def:final-layer-excised`, `lem:restrict` (`eq:Srestrict`, `eq:Rrestrict`), and `cor:factor`
(`eq:Nfactor`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_20368

/-! ### Right-end continuation-tuple combinators (`contSnoc`, `contInit`, `contLast`) -/

section TupleSnoc
/-- Appends `last` at the right end of `d' : Fin ((L - 1) - m) → α` to form `Fin (L - m) → α`. -/
def contSnoc {L m : ℕ} {α : Type*} (d' : Fin ((L - 1) - m) → α) (last : α) : Fin (L - m) → α :=
  fun r ↦ if hr : r.1 < (L - 1) - m then d' ⟨r.1, hr⟩ else last
theorem contSnoc_def {L m : ℕ} {α : Type*} (d' : Fin ((L - 1) - m) → α) (last : α) :
    contSnoc d' last = fun r ↦ if hr : r.1 < (L - 1) - m then d' ⟨r.1, hr⟩ else last := by rfl
/-- Initial `(L - 1) - m` coordinates of `d : Fin (L - m) → α`. -/
def contInit {L m : ℕ} {α : Type*} (d : Fin (L - m) → α) : Fin ((L - 1) - m) → α :=
  fun r ↦ d ⟨r.1, by have := r.isLt; omega⟩
@[simp] theorem contInit_apply {L m : ℕ} {α : Type*} (d : Fin (L - m) → α)
    (r : Fin ((L - 1) - m)) : contInit d r = d ⟨r.1, by have := r.isLt; omega⟩ := by rfl
/-- Final coordinate of `d : Fin (L - m) → α` when `m < L`. -/
def contLast {L m : ℕ} {α : Type*} (hm : m < L) (d : Fin (L - m) → α) : α :=
  d ⟨(L - 1) - m, by omega⟩
theorem contLast_def {L m : ℕ} {α : Type*} (hm : m < L) (d : Fin (L - m) → α) :
    contLast hm d = d ⟨(L - 1) - m, by omega⟩ := by rfl
@[simp] theorem contSnoc_castLT {L m : ℕ} {α : Type*} (d' : Fin ((L - 1) - m) → α) (last : α)
    (r : Fin ((L - 1) - m)) (hr : r.1 < L - m) : contSnoc d' last ⟨r.1, hr⟩ = d' r := by
  simp [contSnoc, r.isLt]
@[simp] theorem contSnoc_last {L m : ℕ} {α : Type*} (d' : Fin ((L - 1) - m) → α) (last : α)
    (hr : (L - 1) - m < L - m) : contSnoc d' last ⟨(L - 1) - m, hr⟩ = last := by simp [contSnoc]
@[simp] theorem contInit_contSnoc {L m : ℕ} {α : Type*} (d' : Fin ((L - 1) - m) → α) (last : α) :
    contInit (contSnoc d' last) = d' := by ext r; simp [contInit, contSnoc, r.isLt]
@[simp] theorem contLast_contSnoc {L m : ℕ} {α : Type*} (hm : m < L) (d' : Fin ((L - 1) - m) → α)
    (last : α) : contLast hm (contSnoc d' last) = last := by simp [contLast, contSnoc]
@[simp] theorem contSnoc_contInit_last {L m : ℕ} {α : Type*} (hm : m < L) (d : Fin (L - m) → α) :
    contSnoc (contInit d) (contLast hm d) = d := by
  ext ⟨r, hr⟩; by_cases hlt : r < (L - 1) - m
  · simp [contSnoc, contInit, hlt]
  · rcases (show r = (L - 1) - m by omega) with rfl; simp [contSnoc, contLast]
@[simp] theorem contHead_contSnoc {L : ℕ} {α : Type*} (j : Fin (L - 1)) {hj : j.1 < L}
    (d' : Fin ((L - 1) - j.1) → α) (last : α) :
    contHead ⟨j.1, hj⟩ (contSnoc d' last) = contHead j d' := by
  rw [contHead_def, contHead_def]; simp [contSnoc, Nat.sub_pos_of_lt j.isLt]
/-- At the penultimate layer $L - 1$, `contHead` of `contSnoc d' last` equals `last`. -/
theorem contHead_contSnoc_penultimate {L : ℕ} {α : Type*} {hL1 : L - 1 < L}
    (d' : Fin ((L - 1) - (⟨L - 1, hL1⟩ : Fin L).castSucc.1) → α) (last : α) :
    contHead ⟨L - 1, hL1⟩ (contSnoc d' last) = last := by rw [contHead_def]; simp [contSnoc]
@[simp] theorem contTail_contSnoc {L : ℕ} {α : Type*} (j : Fin (L - 1)) {hj : j.1 < L}
    (d' : Fin ((L - 1) - j.1) → α) (last : α) :
    contTail ⟨j.1, hj⟩ (contSnoc d' last) = contSnoc (m := j.1 + 1) (contTail j d') last := by
  ext ⟨r, hr⟩; rw [contTail_apply]; have := j.isLt; simp only [Fin.val_succ] at hr ⊢
  by_cases hlt : r < (L - 1) - (j.1 + 1)
  · simp [contSnoc, hlt, show r + 1 < (L - 1) - j.1 by omega]
  · simp [contSnoc, hlt, show ¬(r + 1 < (L - 1) - j.1) by omega]
private theorem filter_lt_map_orderEmbedding {α β : Type*} [LinearOrder α] [LinearOrder β]
    (s : Finset α) (e : α ↪o β) (x : α) :
    (s.map e.toEmbedding).filter (· < e x) = (s.filter (· < x)).map e.toEmbedding := by
  ext y; simp only [Finset.mem_filter, Finset.mem_map, RelEmbedding.coe_toEmbedding]
  exact ⟨by rintro ⟨⟨a, ha, rfl⟩, h⟩; exact ⟨a, ⟨ha, e.lt_iff_lt.mp h⟩, rfl⟩,
    by rintro ⟨a, ⟨ha, h⟩, rfl⟩; exact ⟨⟨a, ha, rfl⟩, e.lt_iff_lt.mpr h⟩⟩
private theorem orderEmbOfFin_eq_of_eq_ordRank {α : Type*} [LinearOrder α] {s₁ s₂ : Finset α}
    (hs : s₁ = s₂) {c : ℕ} {hc : s₁.card = c} {x : α} (hx : x ∈ s₂) {k : Fin c}
    (hk : k.1 = ordRank s₂ x) : s₁.orderEmbOfFin hc k = x := by
  subst hs; subst hc; rw [show k = ⟨ordRank s₁ x, ordRank_lt_card hx⟩ from Fin.ext hk]
  exact orderEmbOfFin_ordRank hx
private theorem fin_heq_of_val_eq {n₁ n₂ : ℕ} (hn : n₁ = n₂) {a : Fin n₁} {b : Fin n₂}
    (hval : a.1 = b.1) : HEq a b := by subst hn; exact heq_of_eq (Fin.ext hval)
end TupleSnoc

namespace DegeneracyGraph
variable {L : ℕ} (Γ : DegeneracyGraph L)

/-! ### General layer-to-layer ancestor map `nodeAncestor` -/

/-- Layer-to-layer ancestor map iterating `Γ.parent` from layer $k$ down to layer $i \le k$. -/
def nodeAncestor {i k : Fin (L + 1)} (hik : i ≤ k) (w : Γ.Node k) : Γ.Node i :=
  Fin.induction
    (motive := fun m : Fin (L + 1) ↦ ∀ {i : Fin (L + 1)}, i ≤ m → Γ.Node m → Γ.Node i)
    (fun {_i} hi0 u ↦ Fin.cast (congrArg Γ.layerCard (Fin.le_zero_iff.mp hi0).symm) u)
    (fun j prev {i} hij u ↦ if h : i = j.succ then Fin.cast (congrArg Γ.layerCard h.symm) u
      else prev (Fin.le_castSucc_iff.mpr (lt_of_le_of_ne hij h)) (Γ.parent j u)) k hik w
@[simp] theorem nodeAncestor_refl {i : Fin (L + 1)} (hik : i ≤ i) (w : Γ.Node i) :
    Γ.nodeAncestor hik w = w := by cases i using Fin.cases <;> simp [nodeAncestor]
private theorem nodeAncestor_succ_of_ne {i : Fin (L + 1)} {j : Fin L} (hik : i ≤ j.succ)
    (hne : i ≠ j.succ) (w : Γ.Node j.succ) : Γ.nodeAncestor hik w =
      Γ.nodeAncestor (Fin.le_castSucc_iff.mpr (lt_of_le_of_ne hik hne)) (Γ.parent j w) := by
  simp [nodeAncestor, hne]
@[simp] theorem nodeAncestor_parent (j : Fin L) (hik : j.castSucc ≤ j.succ) (w : Γ.Node j.succ) :
    Γ.nodeAncestor hik w = Γ.parent j w := by
  have hne : j.castSucc ≠ j.succ := fun h ↦ by have hv := congrArg Fin.val h; simp at hv
  rw [nodeAncestor_succ_of_ne Γ hik hne, Γ.nodeAncestor_refl]
/-- Iterated `nodeAncestor` maps compose transitively across layers $i \le m \le k$. -/
theorem nodeAncestor_trans {i m k : Fin (L + 1)} (him : i ≤ m) (hmk : m ≤ k) (w : Γ.Node k) :
    Γ.nodeAncestor him (Γ.nodeAncestor hmk w) = Γ.nodeAncestor (him.trans hmk) w := by
  induction k using Fin.induction with
  | zero => obtain rfl := Fin.le_zero_iff.mp hmk; obtain rfl := Fin.le_zero_iff.mp him; simp
  | succ j ih =>
    by_cases hmj : m = j.succ
    · subst hmj; rw [Γ.nodeAncestor_refl]
    · have hij : i ≠ j.succ := fun hEq ↦ hmj (le_antisymm hmk (hEq ▸ him))
      rw [nodeAncestor_succ_of_ne Γ hmk hmj, ih]
      exact (nodeAncestor_succ_of_ne Γ (him.trans hmk) hij w).symm
/-- Applying `Γ.parent j` after `nodeAncestor` to layer $j + 1$ steps one layer further down. -/
theorem parent_nodeAncestor {j : Fin L} {k : Fin (L + 1)} (hjk : j.succ ≤ k) (w : Γ.Node k) :
    Γ.parent j (Γ.nodeAncestor hjk w) = Γ.nodeAncestor (j.castSucc_le_succ.trans hjk) w := by
  rw [← Γ.nodeAncestor_parent j j.castSucc_le_succ, Γ.nodeAncestor_trans]
@[simp] theorem nodeAncestor_ancestor {i k : Fin (L + 1)} (hik : i ≤ k) (T : Γ.FinalNode) :
    Γ.nodeAncestor hik (Γ.ancestor T k) = Γ.ancestor T i := by
  induction k using Fin.induction with
  | zero => obtain rfl := Fin.le_zero_iff.mp hik; simp
  | succ j ih =>
    by_cases hij : i = j.succ
    · subst hij; simp
    · rw [nodeAncestor_succ_of_ne Γ hik hij, ← Γ.ancestor_castSucc T j, ih]
/-- Every node's ancestor at layer $0$ is the unique root node `Γ.root`. -/
theorem nodeAncestor_zero {k : Fin (L + 1)} (hk : 0 ≤ k) (w : Γ.Node k) :
    Γ.nodeAncestor hk w = Γ.root := Γ.eq_root _
/-- Layer-to-layer ancestor maps preserve node order. -/
theorem nodeAncestor_mono {i k : Fin (L + 1)} (hik : i ≤ k) : Monotone (Γ.nodeAncestor hik) := by
  induction k using Fin.induction with
  | zero => obtain rfl := Fin.le_zero_iff.mp hik; intro u v _; simp
  | succ j ih =>
    by_cases hij : i = j.succ
    · subst hij; intro u v h; simpa using h
    · intro u v h; simp only [nodeAncestor_succ_of_ne Γ hik hij]; exact ih _ (Γ.parent_mono j h)

/-! ### Penultimate survival sets $S^{(L-1)}_{[d]}$ and maximum child count $d_{\max}$ -/

/-- Penultimate survival set $S^{(L-1)}_{[d]} = \{q \in V_{L-1} : |\mathrm{Ch}_L(q)| \ge d\}$. -/
def penultimateSurvivingSet (hL1 : 1 ≤ L) (d : ℕ+) : Finset (Γ.Node ⟨L - 1, by omega⟩) :=
  Finset.univ.filter fun q ↦ (d : ℕ) ≤ (Γ.children ⟨L - 1, by omega⟩ q).card
@[simp, grind =] theorem mem_penultimateSurvivingSet_iff {hL1 : 1 ≤ L} {d : ℕ+}
    {q : Γ.Node ⟨L - 1, by omega⟩} :
    q ∈ Γ.penultimateSurvivingSet hL1 d ↔ (d : ℕ) ≤ (Γ.children ⟨L - 1, by omega⟩ q).card := by
  simp [penultimateSurvivingSet]
private theorem survivingSet_penultimate_eq (hL1 : 1 ≤ L)
    (e : Fin (L - (⟨L - 1, by omega⟩ : Fin L).castSucc.1) → ℕ+) :
    Γ.survivingSet (⟨L - 1, by omega⟩ : Fin L).castSucc e =
      Γ.penultimateSurvivingSet hL1 (contHead ⟨L - 1, by omega⟩ e) := by
  ext q; rw [Γ.mem_survivingSet_penultimate (hL := hL1), mem_penultimateSurvivingSet_iff]; rfl
/-- `penultimateSurvivingSet` agrees with `survivingSet` at layer $L - 1$. -/
theorem penultimateSurvivingSet_eq_survivingSet (hL1 : 1 ≤ L) (d : ℕ+) :
    Γ.penultimateSurvivingSet hL1 d =
      Γ.survivingSet (⟨L - 1, by omega⟩ : Fin L).castSucc (fun _ ↦ d) := by
  rw [survivingSet_penultimate_eq Γ hL1, contHead_apply]
@[simp] theorem penultimateSurvivingSet_one (hL1 : 1 ≤ L) :
    Γ.penultimateSurvivingSet hL1 1 = .univ := by
  ext q; simp only [mem_penultimateSurvivingSet_iff, Finset.mem_univ, iff_true, PNat.val_ofNat]
  exact (Γ.children_nonempty ⟨L - 1, by omega⟩ q).card_pos
/-- Maximum child count $d_{\max} = \max_{q \in V_{L-1}} |\mathrm{Ch}_L(q)|$. -/
def maxPenultimateChildren (hL1 : 1 ≤ L) : ℕ :=
  Finset.univ.sup fun q : Γ.Node ⟨L - 1, by omega⟩ ↦ (Γ.children ⟨L - 1, by omega⟩ q).card
theorem maxPenultimateChildren_def (hL1 : 1 ≤ L) : Γ.maxPenultimateChildren hL1 =
    Finset.univ.sup fun q ↦ (Γ.children ⟨L - 1, by omega⟩ q).card := by rfl
/-- Every penultimate node has at most `maxPenultimateChildren` children in $V_L$. -/
theorem card_children_le_maxPenultimateChildren (hL1 : 1 ≤ L) (q : Γ.Node ⟨L - 1, by omega⟩) :
    (Γ.children ⟨L - 1, by omega⟩ q).card ≤ Γ.maxPenultimateChildren hL1 :=
  Finset.le_sup (f := fun u ↦ (Γ.children ⟨L - 1, by omega⟩ u).card) (Finset.mem_univ q)
/-- Every penultimate node has at least one child, so $1 \le d_{\max}$. -/
theorem one_le_maxPenultimateChildren (hL1 : 1 ≤ L) : 1 ≤ Γ.maxPenultimateChildren hL1 :=
  let q₀ : Γ.Node ⟨L - 1, by omega⟩ := ⟨0, Γ.layerCard_pos _⟩
  Nat.succ_le_of_lt (Γ.children_nonempty ⟨L - 1, by omega⟩ q₀).card_pos |>.trans
    (Γ.card_children_le_maxPenultimateChildren hL1 q₀)
/-- $S^{(L-1)}_{[d]}$ is non-empty if and only if $d \le d_{\max}$. -/
@[simp] theorem penultimateSurvivingSet_nonempty_iff {hL1 : 1 ≤ L} {d : ℕ+} :
    (Γ.penultimateSurvivingSet hL1 d).Nonempty ↔ (d : ℕ) ≤ Γ.maxPenultimateChildren hL1 := by
  refine ⟨fun ⟨q, hq⟩ ↦ (Γ.mem_penultimateSurvivingSet_iff.mp hq).trans
      (Γ.card_children_le_maxPenultimateChildren hL1 q), fun hd ↦ ?_⟩
  obtain ⟨q, _, hsup⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun u : Γ.Node ⟨L - 1, by omega⟩ ↦ (Γ.children ⟨L - 1, by omega⟩ u).card)
  exact ⟨q, Γ.mem_penultimateSurvivingSet_iff.mpr (hsup ▸ hd)⟩

/-! ### Final-layer-excised graph $\Gamma_{[d]}$ and survival restriction -/

/-- Nodes of $\Gamma_{[d]}$ at layer $i$: $u \in V_i$ having a descendant in $S^{(L-1)}_{[d]}$. -/
def excisedNodes (hL2 : 2 ≤ L) (d : ℕ+) (i : Fin ((L - 1) + 1)) :
    Finset (Γ.Node ⟨i.1, by omega⟩) :=
  Finset.univ.filter fun u ↦
    ∃ q : Γ.Node ⟨L - 1, Nat.sub_lt_succ L 1⟩, q ∈ Γ.penultimateSurvivingSet (by omega) d ∧
      Γ.nodeAncestor (i := ⟨i.1, by omega⟩) (k := ⟨L - 1, Nat.sub_lt_succ L 1⟩)
        (Fin.le_iff_val_le_val.mpr (by dsimp only; omega)) q = u
@[simp, grind =] theorem mem_excisedNodes_iff {hL2 : 2 ≤ L} {d : ℕ+} {i : Fin ((L - 1) + 1)}
    {u : Γ.Node ⟨i.1, by omega⟩} : u ∈ Γ.excisedNodes hL2 d i ↔
      ∃ q : Γ.Node ⟨L - 1, Nat.sub_lt_succ L 1⟩, q ∈ Γ.penultimateSurvivingSet (by omega) d ∧
        Γ.nodeAncestor (i := ⟨i.1, by omega⟩) (k := ⟨L - 1, Nat.sub_lt_succ L 1⟩)
          (Fin.le_iff_val_le_val.mpr (by dsimp only; omega)) q = u := by simp [excisedNodes]
@[simp] theorem excisedNodes_last (hL2 : 2 ≤ L) (d : ℕ+) :
    Γ.excisedNodes hL2 d (Fin.last (L - 1)) = Γ.penultimateSurvivingSet (by omega) d := by
  ext q; rw [mem_excisedNodes_iff]
  exact ⟨fun ⟨q', hq', hEq⟩ ↦ hEq ▸ (Γ.nodeAncestor_refl _ q').symm ▸ hq',
    fun hq ↦ ⟨q, hq, Γ.nodeAncestor_refl _ q⟩⟩
private theorem parent_mem_excisedNodes {hL2 : 2 ≤ L} {d : ℕ+} {j : Fin (L - 1)}
    {v : Γ.Node ⟨j.succ.1, _⟩} (hv : v ∈ Γ.excisedNodes hL2 d j.succ) :
    Γ.parent ⟨j.1, by omega⟩ v ∈ Γ.excisedNodes hL2 d j.castSucc := by
  obtain ⟨q, hq, rfl⟩ := Γ.mem_excisedNodes_iff.mp hv
  refine Γ.mem_excisedNodes_iff.mpr
    ⟨q, hq, (Γ.parent_nodeAncestor (j := ⟨j.1, by omega⟩) ?_ q).symm⟩
  exact Fin.le_iff_val_le_val.mpr (by have := j.isLt; simp only [Fin.val_succ]; omega)
private theorem exists_child_mem_excisedNodes {hL2 : 2 ≤ L} {d : ℕ+} {j : Fin (L - 1)}
    {u : Γ.Node ⟨j.castSucc.1, _⟩} (hu : u ∈ Γ.excisedNodes hL2 d j.castSucc) :
    ∃ v ∈ Γ.excisedNodes hL2 d j.succ, Γ.parent ⟨j.1, by omega⟩ v = u := by
  obtain ⟨q, hq, rfl⟩ := Γ.mem_excisedNodes_iff.mp hu
  have hjle : (⟨j.1, by omega⟩ : Fin L).succ ≤ ⟨L - 1, Nat.sub_lt_succ L 1⟩ :=
    Fin.le_iff_val_le_val.mpr (by have := j.isLt; simp only [Fin.val_succ]; omega)
  exact ⟨Γ.nodeAncestor hjle q, Γ.mem_excisedNodes_iff.mpr ⟨q, hq, rfl⟩,
    Γ.parent_nodeAncestor hjle q⟩
/-- `excisedNodes` equals `survivingSet` at continuation $(1, \dots, 1, d)$. -/
theorem excisedNodes_eq_survivingSet (hL2 : 2 ≤ L) (d : ℕ+) (i : Fin ((L - 1) + 1)) :
    Γ.excisedNodes hL2 d i = Γ.survivingSet ⟨i.1, by omega⟩ (contSnoc (fun _ ↦ 1) d) := by
  induction i using Fin.reverseInduction with
  | last =>
    rw [excisedNodes_last]
    change Γ.penultimateSurvivingSet (by omega) d =
      Γ.survivingSet (⟨L - 1, by omega⟩ : Fin L).castSucc (contSnoc (fun _ ↦ 1) d)
    rw [survivingSet_penultimate_eq Γ (by omega), contHead_contSnoc_penultimate]
  | cast j ih =>
    ext u; have hj : j.1 < L := by omega
    change u ∈ Γ.excisedNodes hL2 d j.castSucc ↔
      u ∈ Γ.survivingSet (⟨j.1, hj⟩ : Fin L).castSucc (contSnoc (fun _ ↦ 1) d)
    rw [Γ.mem_survivingSet_castSucc, contHead_contSnoc j, contHead_apply, contTail_contSnoc j]
    change u ∈ Γ.excisedNodes hL2 d j.castSucc ↔ 1 ≤ (Γ.children ⟨j.1, hj⟩ u ∩
      Γ.survivingSet (⟨j.1, hj⟩ : Fin L).succ (contSnoc (contTail j (fun _ ↦ 1)) d)).card
    have hS : Γ.survivingSet (⟨j.1, hj⟩ : Fin L).succ
        (contSnoc (contTail j (fun _ ↦ 1)) d) = Γ.excisedNodes hL2 d j.succ := by
      rw [ih]; exact congrArg (Γ.survivingSet _) (by ext ⟨r, hr⟩; simp [contSnoc_def])
    rw [hS, Nat.succ_le_iff, Finset.card_pos, Finset.Nonempty]; simp only [Finset.mem_inter]
    exact ⟨fun hu ↦ let ⟨v, hvE, hvP⟩ := exists_child_mem_excisedNodes Γ hu
        ⟨v, Γ.mem_children_iff.mpr hvP, hvE⟩,
      fun ⟨v, hvP, hvE⟩ ↦ (Γ.mem_children_iff.mp hvP) ▸ parent_mem_excisedNodes Γ hvE⟩
private theorem survivingSet_contSnoc_subset_excisedNodes (hL2 : 2 ≤ L) (d : ℕ+)
    (i : Fin ((L - 1) + 1)) (d' : Fin ((L - 1) - i.1) → ℕ+) :
    Γ.survivingSet ⟨i.1, by omega⟩ (contSnoc d' d) ⊆ Γ.excisedNodes hL2 d i := by
  rw [Γ.excisedNodes_eq_survivingSet hL2 d i]
  refine Γ.survivingSet_anti ⟨i.1, by omega⟩ fun ⟨r, hr⟩ ↦ ?_
  by_cases hlt : r < (L - 1) - i.1 <;> simp [contSnoc_def, hlt]

section ExcisedGraph
variable (hL2 : 2 ≤ L) (d : ℕ+) (hd : (d : ℕ) ≤ Γ.maxPenultimateChildren (by omega))
/-- The final-layer-excised degeneracy graph $\Gamma_{[d]}$ with $L - 1$ layers, keeping
$S^{(L-1)}_{[d]}$ at layer $L - 1$ and its ancestors at layers $i < L - 1$, relabelled in order. -/
def excisedGraph : DegeneracyGraph (L - 1) where
  layerCard i := (Γ.excisedNodes hL2 d i).card
  layerCard_zero := by
    obtain ⟨q, hq⟩ := (Γ.penultimateSurvivingSet_nonempty_iff (hL1 := by omega)).mpr hd
    have hpos : 0 < (Γ.excisedNodes hL2 d 0).card :=
      Finset.card_pos.mpr ⟨_, Γ.mem_excisedNodes_iff.mpr ⟨q, hq, rfl⟩⟩
    have hle : (Γ.excisedNodes hL2 d 0).card ≤ Γ.layerCard ⟨(0 : Fin ((L - 1) + 1)).1, by omega⟩ :=
      (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)
    have h1 : Γ.layerCard ⟨(0 : Fin ((L - 1) + 1)).1, by omega⟩ = 1 :=
      (congrArg Γ.layerCard (Fin.ext (by simp))).trans Γ.layerCard_zero
    omega
  parent j v :=
    let sPrev := Γ.excisedNodes hL2 d j.castSucc; let sCurr := Γ.excisedNodes hL2 d j.succ
    ⟨ordRank sPrev (Γ.parent ⟨j.1, by omega⟩ (sCurr.orderEmbOfFin rfl v)),
      ordRank_lt_card (parent_mem_excisedNodes Γ (Finset.orderEmbOfFin_mem sCurr rfl v))⟩
  parent_mono j v₁ v₂ hv := (ordRank_strictMonoOn (Γ.excisedNodes hL2 d j.castSucc)).monotoneOn
    (parent_mem_excisedNodes Γ (Finset.orderEmbOfFin_mem _ rfl v₁))
    (parent_mem_excisedNodes Γ (Finset.orderEmbOfFin_mem _ rfl v₂))
    (Γ.parent_mono ⟨j.1, by omega⟩ (((Γ.excisedNodes hL2 d j.succ).orderEmbOfFin rfl).monotone hv))
  parent_surjective j u := by
    obtain ⟨vΓ, hvΓ, hp⟩ := exists_child_mem_excisedNodes Γ
      (Finset.orderEmbOfFin_mem (Γ.excisedNodes hL2 d j.castSucc) rfl u)
    refine ⟨⟨ordRank (Γ.excisedNodes hL2 d j.succ) vΓ, ordRank_lt_card hvΓ⟩, Fin.ext ?_⟩
    dsimp only; rw [orderEmbOfFin_ordRank hvΓ, hp, ordRank_orderEmbOfFin]
@[simp] theorem excisedGraph_layerCard (i : Fin ((L - 1) + 1)) :
    (Γ.excisedGraph hL2 d hd).layerCard i = (Γ.excisedNodes hL2 d i).card := by rfl
/-- Order-preserving node inclusion $\Gamma_{[d]}.V_i \hookrightarrow \Gamma.V_i$. -/
def excisedNodeEmb (i : Fin ((L - 1) + 1)) :
    (Γ.excisedGraph hL2 d hd).Node i ↪o Γ.Node ⟨i.1, by omega⟩ :=
  (Γ.excisedNodes hL2 d i).orderEmbOfFin (Γ.excisedGraph_layerCard hL2 d hd i).symm
theorem excisedNodeEmb_def (i : Fin ((L - 1) + 1)) : Γ.excisedNodeEmb hL2 d hd i =
    (Γ.excisedNodes hL2 d i).orderEmbOfFin (Γ.excisedGraph_layerCard hL2 d hd i).symm := by rfl
/-- Every node in the image of `excisedNodeEmb` belongs to `excisedNodes`. -/
theorem excisedNodeEmb_mem_excisedNodes (i : Fin ((L - 1) + 1))
    (u : (Γ.excisedGraph hL2 d hd).Node i) :
    Γ.excisedNodeEmb hL2 d hd i u ∈ Γ.excisedNodes hL2 d i := Finset.orderEmbOfFin_mem _ _ u
@[simp] theorem map_univ_excisedNodeEmb (i : Fin ((L - 1) + 1)) :
    Finset.univ.map (Γ.excisedNodeEmb hL2 d hd i).toEmbedding = Γ.excisedNodes hL2 d i := by
  ext u; simp only [Finset.mem_map, Finset.mem_univ, true_and, RelEmbedding.coe_toEmbedding]
  exact ⟨fun ⟨v, hv⟩ ↦ hv ▸ Γ.excisedNodeEmb_mem_excisedNodes hL2 d hd i v,
    fun hu ↦ ⟨⟨ordRank _ u, ordRank_lt_card hu⟩, orderEmbOfFin_ordRank hu⟩⟩
private theorem mem_excisedNodes_iff_exists_emb (i : Fin ((L - 1) + 1)) (u : Γ.Node ⟨i.1, _⟩) :
    u ∈ Γ.excisedNodes hL2 d i ↔ ∃ v, Γ.excisedNodeEmb hL2 d hd i v = u := by
  rw [← Γ.map_univ_excisedNodeEmb hL2 d hd i]
  simp only [Finset.mem_map, Finset.mem_univ, true_and, RelEmbedding.coe_toEmbedding]
/-- `excisedNodeEmb` intertwines parent maps in $\Gamma_{[d]}$ and $\Gamma$. -/
theorem excisedNodeEmb_parent (j : Fin (L - 1)) (v : (Γ.excisedGraph hL2 d hd).Node j.succ) :
    Γ.excisedNodeEmb hL2 d hd j.castSucc ((Γ.excisedGraph hL2 d hd).parent j v) =
      Γ.parent ⟨j.1, by omega⟩ (Γ.excisedNodeEmb hL2 d hd j.succ v) := by
  dsimp only [excisedGraph, excisedNodeEmb]
  exact orderEmbOfFin_ordRank
    (parent_mem_excisedNodes Γ (Finset.orderEmbOfFin_mem (Γ.excisedNodes hL2 d j.succ) rfl v))
/-- Nodes in $\Gamma_{[d]}$ are siblings iff their images in $\Gamma$ are siblings. -/
theorem siblings_excisedGraph_iff (j : Fin (L - 1))
    (v w : (Γ.excisedGraph hL2 d hd).Node j.succ) : (Γ.excisedGraph hL2 d hd).Siblings j v w ↔
      Γ.Siblings ⟨j.1, by omega⟩ (Γ.excisedNodeEmb hL2 d hd j.succ v)
        (Γ.excisedNodeEmb hL2 d hd j.succ w) := by
  rw [siblings_iff, siblings_iff, ← Γ.excisedNodeEmb_parent hL2 d hd j v,
    ← Γ.excisedNodeEmb_parent hL2 d hd j w]
  exact (Γ.excisedNodeEmb hL2 d hd j.castSucc).injective.eq_iff.symm
/-- Children in $\Gamma_{[d]}$ map onto $\mathrm{Ch}_{j+1}(u) \cap \Gamma_{[d]}.V_{j+1}$. -/
theorem children_excisedGraph_map (j : Fin (L - 1))
    (u : (Γ.excisedGraph hL2 d hd).Node j.castSucc) :
    ((Γ.excisedGraph hL2 d hd).children j u).map (Γ.excisedNodeEmb hL2 d hd j.succ).toEmbedding =
      Γ.children ⟨j.1, by omega⟩ (Γ.excisedNodeEmb hL2 d hd j.castSucc u) ∩
        Γ.excisedNodes hL2 d j.succ := by
  ext w; simp only [Finset.mem_map, Finset.mem_inter, RelEmbedding.coe_toEmbedding]
  refine ⟨by rintro ⟨v, hv, rfl⟩; exact ⟨Γ.mem_children_iff.mpr
    (((Γ.excisedGraph hL2 d hd).mem_children_iff.mp hv) ▸
      (Γ.excisedNodeEmb_parent hL2 d hd j v).symm),
    Γ.excisedNodeEmb_mem_excisedNodes hL2 d hd j.succ v⟩, fun ⟨hp, hw⟩ ↦ ?_⟩
  obtain ⟨v, rfl⟩ := (mem_excisedNodes_iff_exists_emb Γ hL2 d hd j.succ w).mp hw
  exact ⟨v, (Γ.excisedGraph hL2 d hd).mem_children_iff.mpr ((Γ.excisedNodeEmb hL2 d hd j.castSucc
    ).injective ((Γ.excisedNodeEmb_parent hL2 d hd j v).trans (Γ.mem_children_iff.mp hp))), rfl⟩
@[simp] theorem excisedNodeEmb_nodeAncestor {i k : Fin ((L - 1) + 1)} (hik : i ≤ k)
    (w : (Γ.excisedGraph hL2 d hd).Node k) :
    Γ.excisedNodeEmb hL2 d hd i ((Γ.excisedGraph hL2 d hd).nodeAncestor hik w) =
      Γ.nodeAncestor (i := ⟨i.1, by omega⟩) (k := ⟨k.1, by omega⟩)
        (Fin.le_iff_val_le_val.mpr (Fin.le_iff_val_le_val.mp hik))
        (Γ.excisedNodeEmb hL2 d hd k w) := by
  induction k using Fin.induction with
  | zero =>
    obtain rfl := Fin.le_zero_iff.mp hik
    rw [(Γ.excisedGraph hL2 d hd).nodeAncestor_refl, Γ.nodeAncestor_refl]
  | succ j ih =>
    by_cases hij : i = j.succ
    · subst hij; rw [(Γ.excisedGraph hL2 d hd).nodeAncestor_refl, Γ.nodeAncestor_refl]
    · have hij' : (⟨i.1, by omega⟩ : Fin (L + 1)) ≠ (⟨j.1, by omega⟩ : Fin L).succ := fun hEq ↦
        hij (Fin.ext (by have hv := congrArg Fin.val hEq; simp_all [Fin.val_succ]))
      rw [nodeAncestor_succ_of_ne (Γ.excisedGraph hL2 d hd) hik hij, ih,
        Γ.excisedNodeEmb_parent hL2 d hd j w]
      exact (nodeAncestor_succ_of_ne Γ _ hij' _).symm
@[simp] theorem excisedNodeEmb_ancestor (q : (Γ.excisedGraph hL2 d hd).FinalNode)
    (i : Fin ((L - 1) + 1)) :
    Γ.excisedNodeEmb hL2 d hd i ((Γ.excisedGraph hL2 d hd).ancestor q i) =
      Γ.nodeAncestor (i := ⟨i.1, by omega⟩) (k := ⟨L - 1, by omega⟩)
        (Fin.le_iff_val_le_val.mpr (by dsimp only; omega))
        (Γ.excisedNodeEmb hL2 d hd (Fin.last (L - 1)) q) := by
  rw [← (Γ.excisedGraph hL2 d hd).nodeAncestor_ancestor (Fin.le_last i) q,
    (Γ.excisedGraph hL2 d hd).ancestor_last]
  exact Γ.excisedNodeEmb_nodeAncestor hL2 d hd (Fin.le_last i) q
private theorem admissibleChildren_excisedGraph_map_aux (j : Fin (L - 1))
    (v : (Γ.excisedGraph hL2 d hd).Node j.castSucc) (d' : Fin ((L - 1) - j.succ.1) → ℕ+)
    (hSurv : ((Γ.excisedGraph hL2 d hd).survivingSet j.succ d').map
      (Γ.excisedNodeEmb hL2 d hd j.succ).toEmbedding =
      Γ.survivingSet ⟨j.succ.1, by omega⟩ (contSnoc d' d)) :
    ((Γ.excisedGraph hL2 d hd).admissibleChildren j v d').map
        (Γ.excisedNodeEmb hL2 d hd j.succ).toEmbedding =
      Γ.admissibleChildren ⟨j.1, by omega⟩ (Γ.excisedNodeEmb hL2 d hd j.castSucc v)
        (contSnoc d' d) := by
  rw [admissibleChildren_def, Finset.map_inter, Γ.children_excisedGraph_map hL2 d hd j v, hSurv,
    admissibleChildren_def]
  have hsub := survivingSet_contSnoc_subset_excisedNodes Γ hL2 d j.succ d'
  ext w; simp only [Finset.mem_inter]
  exact ⟨fun ⟨⟨hc, _⟩, hs⟩ ↦ ⟨hc, hs⟩, fun ⟨hc, hs⟩ ↦ ⟨⟨hc, hsub hs⟩, hs⟩⟩
/-- Survival sets in $\Gamma_{[d]}$ map onto survival sets in $\Gamma$ with final parameter $d$. -/
theorem survivingSet_excisedGraph_map (i : Fin ((L - 1) + 1)) (d' : Fin ((L - 1) - i.1) → ℕ+) :
    ((Γ.excisedGraph hL2 d hd).survivingSet i d').map
        (Γ.excisedNodeEmb hL2 d hd i).toEmbedding =
      Γ.survivingSet ⟨i.1, by omega⟩ (contSnoc d' d) := by
  induction i using Fin.reverseInduction with
  | last =>
    rw [(Γ.excisedGraph hL2 d hd).survivingSet_last d', Γ.map_univ_excisedNodeEmb hL2 d hd,
      Γ.excisedNodes_last hL2 d]
    change Γ.penultimateSurvivingSet (by omega) d =
      Γ.survivingSet (⟨L - 1, by omega⟩ : Fin L).castSucc (contSnoc d' d)
    rw [survivingSet_penultimate_eq Γ (by omega), contHead_contSnoc_penultimate]
  | cast j ih =>
    ext uΓ; simp only [Finset.mem_map, RelEmbedding.coe_toEmbedding]; have hj : j.1 < L := by omega
    change (∃ v ∈ (Γ.excisedGraph hL2 d hd).survivingSet j.castSucc d',
        Γ.excisedNodeEmb hL2 d hd j.castSucc v = uΓ) ↔
      uΓ ∈ Γ.survivingSet (⟨j.1, hj⟩ : Fin L).castSucc (contSnoc d' d)
    have hiff : ∀ v, v ∈ (Γ.excisedGraph hL2 d hd).survivingSet j.castSucc d' ↔
        Γ.excisedNodeEmb hL2 d hd j.castSucc v ∈
          Γ.survivingSet (⟨j.1, hj⟩ : Fin L).castSucc (contSnoc d' d) := fun v ↦ by
      rw [mem_survivingSet_castSucc_iff_admissibleChildren,
        mem_survivingSet_castSucc_iff_admissibleChildren]
      have hadm := admissibleChildren_excisedGraph_map_aux Γ hL2 d hd j v
        (contTail j d') (ih (contTail j d'))
      rw [contHead_contSnoc j, contTail_contSnoc j, ← hadm, Finset.card_map]
    refine ⟨by rintro ⟨v, hv, rfl⟩; exact (hiff v).mp hv, fun huΓ ↦ ?_⟩
    obtain ⟨v, rfl⟩ := (mem_excisedNodes_iff_exists_emb Γ hL2 d hd j.castSucc uΓ).mp
      (survivingSet_contSnoc_subset_excisedNodes Γ hL2 d j.castSucc d' huΓ)
    exact ⟨v, (hiff v).mpr huΓ, rfl⟩
/-- Admissible child sets in $\Gamma_{[d]}$ map onto those in $\Gamma$ with final parameter $d$. -/
theorem admissibleChildren_excisedGraph_map (j : Fin (L - 1))
    (v : (Γ.excisedGraph hL2 d hd).Node j.castSucc) (d' : Fin ((L - 1) - j.succ.1) → ℕ+) :
    ((Γ.excisedGraph hL2 d hd).admissibleChildren j v d').map
        (Γ.excisedNodeEmb hL2 d hd j.succ).toEmbedding =
      Γ.admissibleChildren ⟨j.1, by omega⟩ (Γ.excisedNodeEmb hL2 d hd j.castSucc v)
        (contSnoc d' d) :=
  admissibleChildren_excisedGraph_map_aux Γ hL2 d hd j v d'
    (Γ.survivingSet_excisedGraph_map hL2 d hd j.succ d')
end ExcisedGraph

/-- Restriction of node eigenvalues $x$ from $\Gamma$ to $\Gamma_{[d]}$ along `excisedNodeEmb`. -/
def excisedEigenvalues {R : Type*} (hL2 : 2 ≤ L) (d : ℕ+)
    (hd : (d : ℕ) ≤ Γ.maxPenultimateChildren (by omega)) (x : Γ.Eigenvalues R) :
    (Γ.excisedGraph hL2 d hd).Eigenvalues R :=
  fun j v ↦ x ⟨j.1, by omega⟩ (Γ.excisedNodeEmb hL2 d hd j.succ v)
@[simp] theorem excisedEigenvalues_apply {R : Type*} (hL2 : 2 ≤ L) (d : ℕ+)
    (hd : (d : ℕ) ≤ Γ.maxPenultimateChildren (by omega)) (x : Γ.Eigenvalues R)
    (j : Fin (L - 1)) (v : (Γ.excisedGraph hL2 d hd).Node j.succ) :
    Γ.excisedEigenvalues hL2 d hd x j v =
      x ⟨j.1, by omega⟩ (Γ.excisedNodeEmb hL2 d hd j.succ v) := by rfl

/-! ### Graph Newton polynomial factorization and univariate sibling evaluation -/

private theorem val_ancestor_penultimate_succ (hL1 : 1 ≤ L) (T : Γ.FinalNode) :
    (Γ.ancestor T (⟨L - 1, by omega⟩ : Fin L).succ).1 = T.1 := by
  have hlast : (⟨L - 1, by omega⟩ : Fin L).succ = Fin.last L := by
    ext; simp only [Fin.val_succ, Fin.val_last]; omega
  have hcongr : ∀ {i k : Fin (L + 1)}, i = k → (Γ.ancestor T i).1 = (Γ.ancestor T k).1 :=
    fun h ↦ h ▸ rfl
  rw [hcongr hlast, Γ.ancestor_last]
/-- Earlier final-layer siblings $\{w \in \mathrm{Ch}_L(v_{L-1}(T)) : w < T\}$ of $T \in V_L$. -/
abbrev earlierFinalSiblings (hL1 : 1 ≤ L) (T : Γ.FinalNode) :
    Finset (Γ.Node (⟨L - 1, by omega⟩ : Fin L).succ) :=
  (Γ.children ⟨L - 1, by omega⟩ (Γ.ancestor T (⟨L - 1, by omega⟩ : Fin L).castSucc)).filter
    (· < Γ.ancestor T (⟨L - 1, by omega⟩ : Fin L).succ)
/-- One-based sibling position $d_L(T)$ of $T \in V_L$ among the children of $v_{L-1}(T)$. -/
def penultimateRank (hL1 : 1 ≤ L) (T : Γ.FinalNode) : ℕ+ :=
  (ordRank (Γ.children ⟨L - 1, by omega⟩ (Γ.ancestor T (⟨L - 1, by omega⟩ : Fin L).castSucc))
    (Γ.ancestor T (⟨L - 1, by omega⟩ : Fin L).succ)).succPNat
theorem penultimateRank_def (hL1 : 1 ≤ L) (T : Γ.FinalNode) : Γ.penultimateRank hL1 T =
    (ordRank (Γ.children ⟨L - 1, by omega⟩ (Γ.ancestor T (⟨L - 1, by omega⟩ : Fin L).castSucc))
      (Γ.ancestor T (⟨L - 1, by omega⟩ : Fin L).succ)).succPNat := by rfl
/-- The penultimate ancestor $v_{L-1}(T)$ belongs to $S^{(L-1)}_{[d_L(T)]}$. -/
theorem ancestor_mem_penultimateSurvivingSet (hL1 : 1 ≤ L) (T : Γ.FinalNode) :
    Γ.ancestor T (⟨L - 1, by omega⟩ : Fin L).castSucc ∈
      Γ.penultimateSurvivingSet hL1 (Γ.penultimateRank hL1 T) :=
  Γ.mem_penultimateSurvivingSet_iff.mpr
    (Nat.succ_le_of_lt (ordRank_lt_card (Γ.ancestor_succ_mem_children T ⟨L - 1, by omega⟩)))
/-- The sibling position $d_L(T)$ never exceeds `maxPenultimateChildren`. -/
theorem penultimateRank_le_maxPenultimateChildren (hL1 : 1 ≤ L) (T : Γ.FinalNode) :
    (Γ.penultimateRank hL1 T : ℕ) ≤ Γ.maxPenultimateChildren hL1 :=
  (Γ.mem_penultimateSurvivingSet_iff.mp (Γ.ancestor_mem_penultimateSurvivingSet hL1 T)).trans
    (Γ.card_children_le_maxPenultimateChildren hL1 _)
/-- For $L \ge 2$, `penultimateRank` agrees with the final entry of `(rankDataOfNode _ T).cont`. -/
theorem penultimateRank_eq_cont_last (hL2 : 2 ≤ L) (T : Γ.FinalNode) :
    Γ.penultimateRank (by omega) T = (Γ.rankDataOfNode (by omega) T).cont ⟨L - 2, by omega⟩ := by
  have hord := Γ.ordRank_ancestor_eq_expVec_rankDataOfNode (by omega) T ⟨L - 1, by omega⟩
  rw [Γ.admissibleChildren_last (hL := by omega)] at hord
  have hidx : (⟨L - 1, by omega⟩ : Fin L) =
      ⟨(⟨L - 2, by omega⟩ : Fin (L - 1)).1 + 1, by omega⟩ := Fin.ext (by dsimp; omega)
  rw [penultimateRank_def, hord, hidx, RankData.expVec_succ]; exact PNat.succPNat_natPred _
@[simp] theorem contLast_rankDataOfNode_cont (hL2 : 2 ≤ L) (T : Γ.FinalNode) :
    contLast (by omega) (Γ.rankDataOfNode (by omega) T).cont = Γ.penultimateRank (by omega) T := by
  rw [contLast_def, Γ.penultimateRank_eq_cont_last hL2 T]
  exact congrArg (Γ.rankDataOfNode (by omega) T).cont (Fin.ext (by dsimp; omega))
/-- Final node $q_{\mathrm{exc}}(T)$ of $\Gamma_{[d_L(T)]}$ corresponding to $v_{L-1}(T)$. -/
def excisedFinalOfNode (hL2 : 2 ≤ L) (T : Γ.FinalNode) :
    (Γ.excisedGraph hL2 (Γ.penultimateRank (by omega) T)
      (Γ.penultimateRank_le_maxPenultimateChildren (by omega) T)).FinalNode :=
  ⟨ordRank (Γ.excisedNodes hL2 (Γ.penultimateRank (by omega) T) (Fin.last (L - 1)))
      (Γ.ancestor T (⟨L - 1, by omega⟩ : Fin L).castSucc),
    ordRank_lt_card (by
      rw [Γ.excisedNodes_last hL2]; exact Γ.ancestor_mem_penultimateSurvivingSet (by omega) T)⟩
/-- `excisedFinalOfNode` embeds back to the penultimate ancestor $v_{L-1}(T)$. -/
theorem excisedNodeEmb_excisedFinalOfNode (hL2 : 2 ≤ L) (T : Γ.FinalNode) :
    Γ.excisedNodeEmb hL2 (Γ.penultimateRank (by omega) T)
        (Γ.penultimateRank_le_maxPenultimateChildren (by omega) T) (Fin.last (L - 1))
        (Γ.excisedFinalOfNode hL2 T) =
      Γ.ancestor T (⟨L - 1, by omega⟩ : Fin L).castSucc :=
  orderEmbOfFin_ordRank (by
    rw [Γ.excisedNodes_last hL2]; exact Γ.ancestor_mem_penultimateSurvivingSet (by omega) T)

section FinalNodeOfExcised
variable (hL2 : 2 ≤ L) (d : ℕ+) (hd : (d : ℕ) ≤ Γ.maxPenultimateChildren (by omega))
  (q : (Γ.excisedGraph hL2 d hd).FinalNode)
private theorem pred_lt_card_children_excised : (d : ℕ) - 1 <
    (Γ.children ⟨L - 1, by omega⟩ (Γ.excisedNodeEmb hL2 d hd (Fin.last (L - 1)) q)).card := by
  have hmem : Γ.excisedNodeEmb hL2 d hd (Fin.last (L - 1)) q ∈
      Γ.penultimateSurvivingSet (by omega) d := by
    rw [← Γ.excisedNodes_last hL2 d]; exact Γ.excisedNodeEmb_mem_excisedNodes hL2 d hd _ q
  have hle := Γ.mem_penultimateSurvivingSet_iff.mp hmem; have hdpos : 0 < (d : ℕ) := d.2; omega
/-- Reconstructs the $d$-th child in $V_L$ of the penultimate node corresponding to $q$. -/
def finalNodeOfExcised : Γ.FinalNode :=
  Fin.cast (congrArg Γ.layerCard (by ext; simp only [Fin.val_succ, Fin.val_last]; omega))
    ((Γ.children ⟨L - 1, by omega⟩
      (Γ.excisedNodeEmb hL2 d hd (Fin.last (L - 1)) q)).orderEmbOfFin rfl
      ⟨(d : ℕ) - 1, pred_lt_card_children_excised Γ hL2 d hd q⟩)
private theorem ancestor_penultimate_succ_finalNodeOfExcised :
    Γ.ancestor (Γ.finalNodeOfExcised hL2 d hd q) (⟨L - 1, by omega⟩ : Fin L).succ =
      (Γ.children ⟨L - 1, by omega⟩
        (Γ.excisedNodeEmb hL2 d hd (Fin.last (L - 1)) q)).orderEmbOfFin rfl
        ⟨(d : ℕ) - 1, pred_lt_card_children_excised Γ hL2 d hd q⟩ :=
  Fin.ext (val_ancestor_penultimate_succ Γ (by omega) _)
/-- The penultimate ancestor of `finalNodeOfExcised hL2 d hd q` is the node embedded from $q$. -/
theorem ancestor_penultimate_castSucc_finalNodeOfExcised :
    Γ.ancestor (Γ.finalNodeOfExcised hL2 d hd q) (⟨L - 1, by omega⟩ : Fin L).castSucc =
      Γ.excisedNodeEmb hL2 d hd (Fin.last (L - 1)) q := by
  rw [Γ.ancestor_castSucc, ancestor_penultimate_succ_finalNodeOfExcised]
  exact Γ.mem_children_iff.mp (Finset.orderEmbOfFin_mem _ rfl _)
@[simp] theorem penultimateRank_finalNodeOfExcised :
    Γ.penultimateRank (by omega) (Γ.finalNodeOfExcised hL2 d hd q) = d := by
  rw [penultimateRank_def, Γ.ancestor_penultimate_castSucc_finalNodeOfExcised,
    ancestor_penultimate_succ_finalNodeOfExcised, ordRank_orderEmbOfFin]
  exact PNat.succPNat_natPred d
end FinalNodeOfExcised

@[simp] theorem finalNodeOfExcised_excisedFinalOfNode (hL2 : 2 ≤ L) (T : Γ.FinalNode) :
    Γ.finalNodeOfExcised hL2 (Γ.penultimateRank (by omega) T)
        (Γ.penultimateRank_le_maxPenultimateChildren (by omega) T)
        (Γ.excisedFinalOfNode hL2 T) = T := by
  apply Fin.ext
  rw [← val_ancestor_penultimate_succ Γ (by omega), ← val_ancestor_penultimate_succ Γ (by omega) T]
  refine congrArg Fin.val ?_; rw [ancestor_penultimate_succ_finalNodeOfExcised]
  refine orderEmbOfFin_eq_of_eq_ordRank
    (congrArg (Γ.children ⟨L - 1, by omega⟩) (Γ.excisedNodeEmb_excisedFinalOfNode hL2 T))
    (Γ.ancestor_succ_mem_children T ⟨L - 1, by omega⟩) ?_
  dsimp only; rw [penultimateRank_def, Nat.succPNat_coe]; omega
/-- Final nodes $T \in V_L$ correspond bijectively to pairs $\langle d, q \rangle$ with
$1 \le d \le d_{\max}$ and $q \in \Gamma_{[d]}.V_{L-1}$. -/
def finalNodeEquivExcisedSigma (hL2 : 2 ≤ L) :
    Γ.FinalNode ≃ Σ d : {d : ℕ+ // (d : ℕ) ≤ Γ.maxPenultimateChildren (by omega)},
      (Γ.excisedGraph hL2 d.1 d.2).FinalNode where
  toFun T := ⟨⟨Γ.penultimateRank (by omega) T,
    Γ.penultimateRank_le_maxPenultimateChildren (by omega) T⟩, Γ.excisedFinalOfNode hL2 T⟩
  invFun p := Γ.finalNodeOfExcised hL2 p.1.1 p.1.2 p.2
  left_inv T := Γ.finalNodeOfExcised_excisedFinalOfNode hL2 T
  right_inv := by
    rintro ⟨⟨d, hd⟩, q⟩; have hdEq := Γ.penultimateRank_finalNodeOfExcised hL2 d hd q
    refine Sigma.ext (Subtype.ext hdEq) (fin_heq_of_val_eq (by simp [hdEq]) ?_)
    dsimp only [excisedFinalOfNode]; rw [hdEq, Γ.ancestor_penultimate_castSucc_finalNodeOfExcised]
    exact ordRank_orderEmbOfFin (Γ.excisedNodes hL2 d (Fin.last (L - 1))) q
@[simp] theorem finalNodeEquivExcisedSigma_apply (hL2 : 2 ≤ L) (T : Γ.FinalNode) :
    Γ.finalNodeEquivExcisedSigma hL2 T =
      ⟨⟨Γ.penultimateRank (by omega) T, Γ.penultimateRank_le_maxPenultimateChildren (by omega) T⟩,
        Γ.excisedFinalOfNode hL2 T⟩ := by rfl
@[simp] theorem finalNodeEquivExcisedSigma_symm_apply (hL2 : 2 ≤ L)
    (d : {d : ℕ+ // (d : ℕ) ≤ Γ.maxPenultimateChildren (by omega)})
    (q : (Γ.excisedGraph hL2 d.1 d.2).FinalNode) :
    (Γ.finalNodeEquivExcisedSigma hL2).symm ⟨d, q⟩ = Γ.finalNodeOfExcised hL2 d.1 d.2 q := by rfl
private theorem cont_eq_of_expVec_succ {L₁ L₂ : ℕ} {r₁ : RankData L₁} {r₂ : RankData L₂}
    {k₁ : Fin (L₁ - 1)} {k₂ : Fin (L₂ - 1)} {h₁ : k₁.1 + 1 < L₁} {h₂ : k₂.1 + 1 < L₂}
    (hexp : r₁.expVec ⟨k₁.1 + 1, h₁⟩ = r₂.expVec ⟨k₂.1 + 1, h₂⟩) : r₁.cont k₁ = r₂.cont k₂ := by
  rw [RankData.expVec_succ r₁ k₁, RankData.expVec_succ r₂ k₂] at hexp
  rw [← PNat.succPNat_natPred (r₁.cont k₁), ← PNat.succPNat_natPred (r₂.cont k₂)]
  exact congrArg Nat.succPNat hexp

section RankCompat
variable (hL2 : 2 ≤ L) {d : ℕ+} (hd : (d : ℕ) ≤ Γ.maxPenultimateChildren (by omega))
  {q : (Γ.excisedGraph hL2 d hd).FinalNode} {T : Γ.FinalNode}
  (hq : Γ.excisedNodeEmb hL2 d hd (Fin.last (L - 1)) q =
    Γ.ancestor T (⟨L - 1, by omega⟩ : Fin L).castSucc)
  (hdT : Γ.penultimateRank (by omega) T = d)
include hq hdT
private theorem expVec_and_earlierAdmissible_excisedGraph (j : Fin (L - 1)) :
    ((Γ.excisedGraph hL2 d hd).rankDataOfNode (by omega) q).expVec j =
      (Γ.rankDataOfNode (by omega) T).expVec ⟨j.1, by omega⟩ ∧
    ((Γ.excisedGraph hL2 d hd).earlierAdmissible (by omega) q j).map
        (Γ.excisedNodeEmb hL2 d hd j.succ).toEmbedding =
      Γ.earlierAdmissible (by omega) T ⟨j.1, by omega⟩ := by
  let Γ' := Γ.excisedGraph hL2 d hd
  have hAnc : ∀ i : Fin ((L - 1) + 1),
      Γ.excisedNodeEmb hL2 d hd i (Γ'.ancestor q i) = Γ.ancestor T ⟨i.1, by omega⟩ := fun i ↦ by
    rw [Γ.excisedNodeEmb_ancestor hL2 d hd q i, hq]
    exact Γ.nodeAncestor_ancestor (k := (⟨L - 1, by omega⟩ : Fin L).castSucc)
      (Fin.le_iff_val_le_val.mpr (by have := i.isLt; simp only [Fin.val_castSucc]; omega)) T
  suffices ∀ (m : ℕ) (k : Fin (L - 1)), (L - 1) - m ≤ k.1 →
      (Γ'.rankDataOfNode (by omega) q).expVec k =
        (Γ.rankDataOfNode (by omega) T).expVec ⟨k.1, by omega⟩ ∧
      (Γ'.earlierAdmissible (by omega) q k).map
          (Γ.excisedNodeEmb hL2 d hd k.succ).toEmbedding =
        Γ.earlierAdmissible (by omega) T ⟨k.1, by omega⟩ from this (L - 1) j (by simp)
  intro m; induction m with
  | zero => intro k hk; have := k.isLt; omega
  | succ m ih =>
    intro k hk; rcases eq_or_lt_of_le hk with _ | _
    · have htail : contSnoc ((Γ'.rankDataOfNode (by omega) q).tailFrom k) d =
          (Γ.rankDataOfNode (by omega) T).tailFrom ⟨k.1, by omega⟩ := by
        ext ⟨t, ht⟩; have := k.isLt; simp only [Fin.val_succ] at ht ⊢
        by_cases hlt : t < (L - 1) - (k.1 + 1)
        · rw [contSnoc_castLT _ _ ⟨t, hlt⟩ ht, RankData.tailFrom_apply, RankData.tailFrom_apply]
          exact cont_eq_of_expVec_succ (ih ⟨k.1 + t + 1, by omega⟩ (by dsimp only; omega)).1
        · obtain rfl : t = (L - 1) - (k.1 + 1) := by omega
          rw [contSnoc_last _ _ ht, RankData.tailFrom_apply, ← hdT,
            Γ.penultimateRank_eq_cont_last hL2 T]
          exact congrArg (Γ.rankDataOfNode (by omega) T).cont (Fin.ext (by dsimp; omega))
      have hearlier : (Γ'.earlierAdmissible (by omega) q k).map
            (Γ.excisedNodeEmb hL2 d hd k.succ).toEmbedding =
          Γ.earlierAdmissible (by omega) T ⟨k.1, by omega⟩ := by
        rw [earlierAdmissible_def, earlierAdmissible_def, ← filter_lt_map_orderEmbedding,
          Γ.admissibleChildren_excisedGraph_map hL2 d hd k, htail, hAnc k.castSucc, hAnc k.succ]
        rfl
      refine ⟨?_, hearlier⟩
      rw [← Γ'.card_earlierAdmissible (by omega) q k,
        ← Γ.card_earlierAdmissible (by omega) T ⟨k.1, by omega⟩, ← hearlier, Finset.card_map]
    · exact ih k (by omega)
/-- First-layer rank compatibility: $a_{\Gamma_{[d]}}(q) = a_\Gamma(T)$. -/
theorem rankDataOfNode_excisedGraph_a :
    ((Γ.excisedGraph hL2 d hd).rankDataOfNode (by omega) q).a =
      (Γ.rankDataOfNode (by omega) T).a := by
  have hexp := (expVec_and_earlierAdmissible_excisedGraph Γ hL2 hd hq hdT ⟨0, by omega⟩).1
  dsimp only at hexp; rwa [RankData.expVec_zero (by omega), RankData.expVec_zero (by omega)] at hexp
/-- Continuation-rank compatibility between `rankDataOfNode` on $\Gamma_{[d]}$ and $\Gamma$. -/
theorem rankDataOfNode_excisedGraph_cont :
    ((Γ.excisedGraph hL2 d hd).rankDataOfNode (by omega) q).cont =
      contInit (Γ.rankDataOfNode (by omega) T).cont := by
  ext ⟨k, hk⟩; rw [contInit_apply]
  exact cont_eq_of_expVec_succ
    (expVec_and_earlierAdmissible_excisedGraph Γ hL2 hd hq hdT ⟨k + 1, by omega⟩).1
/-- Earlier admissible siblings of $q$ in $\Gamma_{[d]}$ map onto those of $T$ in $\Gamma$. -/
theorem earlierAdmissible_excisedGraph_map (j : Fin (L - 1)) :
    ((Γ.excisedGraph hL2 d hd).earlierAdmissible (by omega) q j).map
        (Γ.excisedNodeEmb hL2 d hd j.succ).toEmbedding =
      Γ.earlierAdmissible (by omega) T ⟨j.1, by omega⟩ :=
  (expVec_and_earlierAdmissible_excisedGraph Γ hL2 hd hq hdT j).2
end RankCompat

/-- Eigenvalue tuple $(x^{(1)}_{v_1(q_0)}, \dots, x^{(L-1)}_{q_0})$ along $q_0 \in V_{L-1}$. -/
def penultimateEvalPoint {R : Type*} (x : Γ.Eigenvalues R)
    (q₀ : Γ.Node ⟨L - 1, Nat.sub_lt_succ L 1⟩) : Fin (L - 1) → R := fun k ↦ x ⟨k.1, by omega⟩
  (Γ.nodeAncestor (i := (⟨k.1, by omega⟩ : Fin L).succ) (k := ⟨L - 1, Nat.sub_lt_succ L 1⟩)
    (Fin.le_iff_val_le_val.mpr k.isLt) q₀)
@[simp] theorem penultimateEvalPoint_apply {R : Type*} (x : Γ.Eigenvalues R)
    (q₀ : Γ.Node ⟨L - 1, Nat.sub_lt_succ L 1⟩) (k : Fin (L - 1)) :
    Γ.penultimateEvalPoint x q₀ k = x ⟨k.1, by omega⟩
      (Γ.nodeAncestor (i := (⟨k.1, by omega⟩ : Fin L).succ)
        (k := ⟨L - 1, Nat.sub_lt_succ L 1⟩) (Fin.le_iff_val_le_val.mpr k.isLt) q₀) := by rfl
/-- At $v_{L-1}(T')$, `penultimateEvalPoint` restricts `evalPoint x T'` to layers $< L$. -/
theorem penultimateEvalPoint_ancestor {R : Type*} (hL1 : 1 ≤ L) (x : Γ.Eigenvalues R)
    (T' : Γ.FinalNode) :
    Γ.penultimateEvalPoint x (Γ.ancestor T' (⟨L - 1, by omega⟩ : Fin L).castSucc) =
      fun k : Fin (L - 1) ↦ Γ.evalPoint x T' (Fin.castLT k (by omega)) := by
  ext k; rw [penultimateEvalPoint_apply, evalPoint_apply,
    Γ.nodeAncestor_ancestor (i := (⟨k.1, by omega⟩ : Fin L).succ)
      (k := (⟨L - 1, by omega⟩ : Fin L).castSucc) (Fin.le_iff_val_le_val.mpr k.isLt) T']; rfl
/-- `penultimateEvalPoint` on an embedded node of $\Gamma_{[d]}$ equals `evalPoint` there. -/
theorem penultimateEvalPoint_excisedNodeEmb {R : Type*} (hL2 : 2 ≤ L) (d : ℕ+)
    (hd : (d : ℕ) ≤ Γ.maxPenultimateChildren (by omega)) (x : Γ.Eigenvalues R)
    (q₀ : (Γ.excisedGraph hL2 d hd).FinalNode) :
    Γ.penultimateEvalPoint x (Γ.excisedNodeEmb hL2 d hd (Fin.last (L - 1)) q₀) =
      (Γ.excisedGraph hL2 d hd).evalPoint (Γ.excisedEigenvalues hL2 d hd x) q₀ := by
  ext k; rw [penultimateEvalPoint_apply, evalPoint_apply, excisedEigenvalues_apply,
    Γ.excisedNodeEmb_ancestor hL2 d hd q₀ k.succ]
/-- Evaluating $N_q(\Gamma_{[d]})$ at `penultimateEvalPoint` yields `newtonEvalMatrix`. -/
theorem eval_penultimateEvalPoint_graphNewtonPoly_eq_newtonEvalMatrix {R : Type*} [CommRing R]
    (x : Γ.Eigenvalues R) (hL2 : 2 ≤ L) (d : ℕ+)
    (hd : (d : ℕ) ≤ Γ.maxPenultimateChildren (by omega))
    (q0_exc q : (Γ.excisedGraph hL2 d hd).FinalNode) :
    MvPolynomial.eval
        (Γ.penultimateEvalPoint x (Γ.excisedNodeEmb hL2 d hd (Fin.last (L - 1)) q0_exc))
        ((Γ.excisedGraph hL2 d hd).graphNewtonPoly (Γ.excisedEigenvalues hL2 d hd x) (by omega) q) =
      (Γ.excisedGraph hL2 d hd).newtonEvalMatrix
        (Γ.excisedEigenvalues hL2 d hd x) (by omega) q0_exc q := by
  rw [Γ.penultimateEvalPoint_excisedNodeEmb hL2 d hd x q0_exc, newtonEvalMatrix_apply,
    evalAtNode_def]
/-- Degree bound for the univariate sibling restriction polynomial: `natDegree ≤ d - 1`. -/
theorem natDegree_C_mul_siblingProd_le {R : Type*} [CommRing R] (x : Γ.Eigenvalues R)
    (hL1 : 1 ≤ L) {d : ℕ+} {T : Γ.FinalNode} (hdT : Γ.penultimateRank hL1 T = d) (c : R) :
    (Polynomial.C c * ∏ w ∈ Γ.earlierFinalSiblings hL1 T,
        (Polynomial.X - Polynomial.C (x ⟨L - 1, by omega⟩ w))).natDegree ≤ (d : ℕ) - 1 := by
  refine (Polynomial.natDegree_C_mul_le c _).trans ((Polynomial.natDegree_prod_le _ _).trans ?_)
  refine (Finset.sum_le_card_nsmul _ _ 1 fun w _ ↦ Polynomial.natDegree_X_sub_C_le _).trans_eq ?_
  rw [smul_eq_mul, mul_one, ← ordRank_def]
  have hval := congrArg (fun p : ℕ+ ↦ (p : ℕ)) hdT
  rw [penultimateRank_def, Nat.succPNat_coe] at hval; omega
/-- Coefficient of $X^{d - 1}$ in the univariate sibling restriction polynomial equals $c$. -/
theorem coeff_C_mul_siblingProd {R : Type*} [CommRing R] (x : Γ.Eigenvalues R)
    (hL1 : 1 ≤ L) {d : ℕ+} {T : Γ.FinalNode} (hdT : Γ.penultimateRank hL1 T = d) (c : R) :
    (Polynomial.C c * ∏ w ∈ Γ.earlierFinalSiblings hL1 T,
        (Polynomial.X - Polynomial.C (x ⟨L - 1, by omega⟩ w))).coeff ((d : ℕ) - 1) = c := by
  nontriviality R; rw [Polynomial.coeff_C_mul]
  let Q : Polynomial R := ∏ w ∈ Γ.earlierFinalSiblings hL1 T,
    (Polynomial.X - Polynomial.C (x ⟨L - 1, by omega⟩ w))
  have hmon : Q.Monic := Polynomial.monic_prod_of_monic _ _ fun w _ ↦ Polynomial.monic_X_sub_C _
  have hdeg : Q.natDegree = (d : ℕ) - 1 := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun w _ ↦ Polynomial.monic_X_sub_C _]
    simp_rw [Polynomial.natDegree_X_sub_C]; rw [Finset.sum_const, smul_eq_mul, mul_one]
    have hval := congrArg (fun p : ℕ+ ↦ (p : ℕ)) hdT
    rw [penultimateRank_def, Nat.succPNat_coe, ordRank_def] at hval
    dsimp only [earlierFinalSiblings]; omega
  change c * Q.coeff ((d : ℕ) - 1) = c
  rw [← hdeg, Polynomial.coeff_natDegree, hmon.leadingCoeff, mul_one]

section NewtonFactor
variable {R : Type*} [CommRing R] (x : Γ.Eigenvalues R)
  (hL2 : 2 ≤ L) {d : ℕ+} (hd : (d : ℕ) ≤ Γ.maxPenultimateChildren (by omega))
  {q : (Γ.excisedGraph hL2 d hd).FinalNode} {T : Γ.FinalNode}
  (hq : Γ.excisedNodeEmb hL2 d hd (Fin.last (L - 1)) q =
    Γ.ancestor T (⟨L - 1, by omega⟩ : Fin L).castSucc)
  (hdT : Γ.penultimateRank (by omega) T = d)
include hq hdT
/-- Graph Newton factorization $N_T = N_q(\Gamma_{[d]}) \prod_{w < T} (C_L - x^{(L)}_w)$. -/
theorem graphNewtonPoly_eq_excised_mul :
    Γ.graphNewtonPoly x (by omega) T =
      MvPolynomial.rename (Fin.castLT · (by omega)) ((Γ.excisedGraph hL2 d hd).graphNewtonPoly
        (Γ.excisedEigenvalues hL2 d hd x) (by omega) q) *
      ∏ w ∈ Γ.earlierFinalSiblings (by omega) T,
        (MvPolynomial.X ⟨L - 1, by omega⟩ - MvPolynomial.C (x ⟨L - 1, by omega⟩ w)) := by
  have hprod : ∀ f : Fin L → MvPolynomial (Fin L) R, (∏ j : Fin L, f j) =
      (∏ k : Fin (L - 1), f (Fin.castLT k (by omega))) * f ⟨L - 1, by omega⟩ := fun f ↦ by
    obtain ⟨m, _⟩ := Nat.exists_eq_add_of_le (show 1 ≤ L by omega)
    obtain rfl : L = m + 1 := by omega
    exact Fin.prod_univ_castSucc f
  rw [Γ.graphNewtonPoly_def x (by omega) T, hprod]; congr 1
  · rw [(Γ.excisedGraph hL2 d hd).graphNewtonPoly_def, map_prod]; symm
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [(Γ.excisedGraph hL2 d hd).graphNewtonLayerFactor_def, map_prod,
      Γ.graphNewtonLayerFactor_def]; dsimp only [Fin.castLT]
    rw [← Γ.earlierAdmissible_excisedGraph_map hL2 hd hq hdT k, Finset.prod_map]
    exact Finset.prod_congr rfl fun w _ ↦ by simp
  · rw [Γ.graphNewtonLayerFactor_def, Γ.earlierAdmissible_def,
      Γ.admissibleChildren_last (hL := by omega)]
/-- For any $q_0 \in V_{L-1}$ and child $T'$ of $q_0$, `evalAtNode x T' (N_T)` restricts to a
univariate product over earlier siblings of $T$. -/
theorem evalAtNode_graphNewtonPoly_eq_eval_sibling
    (q₀ : Γ.Node (⟨L - 1, by omega⟩ : Fin L).castSucc) {T' : Γ.FinalNode}
    (hT' : Γ.ancestor T' (⟨L - 1, by omega⟩ : Fin L).succ ∈ Γ.children ⟨L - 1, by omega⟩ q₀) :
    let c := MvPolynomial.eval (Γ.penultimateEvalPoint x q₀)
      ((Γ.excisedGraph hL2 d hd).graphNewtonPoly (Γ.excisedEigenvalues hL2 d hd x) (by omega) q)
    Γ.evalAtNode x T' (Γ.graphNewtonPoly x (by omega) T) =
      (Polynomial.C c * ∏ w ∈ Γ.earlierFinalSiblings (by omega) T,
          (Polynomial.X - Polynomial.C (x ⟨L - 1, by omega⟩ w))).eval
        (x ⟨L - 1, by omega⟩ (Γ.ancestor T' (⟨L - 1, by omega⟩ : Fin L).succ)) := by
  dsimp only
  have hq₀ : q₀ = Γ.ancestor T' (⟨L - 1, by omega⟩ : Fin L).castSucc := by
    rw [Γ.ancestor_castSucc, Γ.mem_children_iff.mp hT']
  rw [Γ.graphNewtonPoly_eq_excised_mul x hL2 hd hq hdT, evalAtNode_mul, evalAtNode_def,
    MvPolynomial.eval_rename, hq₀, Γ.penultimateEvalPoint_ancestor (by omega) x T',
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod, evalAtNode_prod]
  congr 1; exact Finset.prod_congr rfl fun w _ ↦ by simp
/-- Diagonal factorization of `newtonEvalMatrix` into $\Gamma_{[d]}$ and earlier siblings. -/
theorem newtonEvalMatrix_diag_eq_excised_mul :
    Γ.newtonEvalMatrix x (by omega) T T =
      (Γ.excisedGraph hL2 d hd).newtonEvalMatrix
          (Γ.excisedEigenvalues hL2 d hd x) (by omega) q q *
        ∏ w ∈ Γ.earlierFinalSiblings (by omega) T,
          (x ⟨L - 1, by omega⟩ (Γ.ancestor T (⟨L - 1, by omega⟩ : Fin L).succ) -
            x ⟨L - 1, by omega⟩ w) := by
  rw [newtonEvalMatrix_apply]
  have heval := Γ.evalAtNode_graphNewtonPoly_eq_eval_sibling x hL2 hd hq hdT
    (Γ.ancestor T (⟨L - 1, by omega⟩ : Fin L).castSucc)
    (Γ.ancestor_succ_mem_children T ⟨L - 1, by omega⟩)
  dsimp only at heval
  rw [heval, ← hq,
    Γ.eval_penultimateEvalPoint_graphNewtonPoly_eq_newtonEvalMatrix x hL2 d hd q q,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
  congr 1; exact Finset.prod_congr rfl fun w _ ↦ by simp
end NewtonFactor
end DegeneracyGraph
end Papers.arxiv_2610_20368
