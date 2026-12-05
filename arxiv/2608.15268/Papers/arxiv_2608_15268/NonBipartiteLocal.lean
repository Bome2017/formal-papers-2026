module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thanh Vu, "V-numbers of symbolic powers of
   cover ideals of graphs", arXiv:2608.15268, https://arxiv.org/abs/2608.15268. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Order.Int.ConditionallyCompleteOrder
public import Papers.arxiv_2608_15268.Criterion

/-!
# Local V-Numbers of Non-Bipartite Graphs, Odd Cycles, and $\gamma_{2,P}$

This module formalizes Section 2.4 of `vNumberSymbolic.tex` (`arXiv:2608.15268`), establishing the
decomposition lemma for $P$-almost $(t+2)$-covers (Lemma `lem_decomp`), the period-two
quasi-linearity theorem for local $v$-numbers of symbolic powers of cover ideals of arbitrary simple
graphs (Theorem `thm_local_nonbipartite`), the explicit global $v$-number formula for odd cycles
$C_{2m+1}$, and the combinatorial formula for $\gamma_{2,P}(G)$ in terms of $P$-admissible
independent sets (Lemma `lem_2_P`).

## Main declarations

* `Papers.«arxiv-2608.15268».exists_isPTightCover_two_isPAlmostCover` (Lemma `lem_decomp`):
  every $P$-almost $(t+2)$-cover ($t \ge 2$) decomposes as the sum of a $P$-almost $t$-cover and
  a $P$-tight $2$-cover.
* `Papers.«arxiv-2608.15268».localVNumber_minimalSymbolicPow_coverIdeal_add_two`
  (Theorem `thm_local_nonbipartite`): for every edge $P = \{i, j\}$ and $t \ge 2$,
  $v_P(J(G)^{(t+2)}) = v_P(J(G)^{(t)}) + \gamma_{2,P}(G)$.
* `Papers.«arxiv-2608.15268».localVNumber_minimalSymbolicPow_coverIdeal_add_two_mul`: iterated
  period-two formula $v_P(J(G)^{(t + 2q)}) = v_P(J(G)^{(t)}) + q \cdot \gamma_{2,P}(G)$.
* `Papers.«arxiv-2608.15268».vNumber_minimalSymbolicPow_coverIdeal_odd_cycleGraph`,
  `Papers.«arxiv-2608.15268».vNumber_minimalSymbolicPow_coverIdeal_odd_cycleGraph_even`,
  `Papers.«arxiv-2608.15268».vNumber_minimalSymbolicPow_coverIdeal_odd_cycleGraph_odd`:
  explicit formula for $v(J(C_{2m+1})^{(t)})$ ($m \ge 1, t \ge 1$).
* `Papers.«arxiv-2608.15268».isPAdmissible_empty`,
  `Papers.«arxiv-2608.15268».gamma_two_le_card`,
  `Papers.«arxiv-2608.15268».gamma_two_eq_card_sub_sSup_isPAdmissible` (Lemma `lem_2_P`):
  combinatorial formula $\gamma_{2,P}(G) = |V| - \max_A (|A| - |N_G(A)|)$ over $P$-admissible
  independent sets $A$.

## Source correspondence

* `vNumberSymbolic.tex:404-459` (Lemma `lem_decomp`):
  `exists_isPTightCover_two_isPAlmostCover`.
* `vNumberSymbolic.tex:155-158, 462-473` (Theorem `thm_local_nonbipartite`):
  `localVNumber_minimalSymbolicPow_coverIdeal_add_two`,
  `localVNumber_minimalSymbolicPow_coverIdeal_add_two_mul`.
* `vNumberSymbolic.tex:475-493` (Odd cycle corollary):
  `vNumber_minimalSymbolicPow_coverIdeal_odd_cycleGraph`,
  `vNumber_minimalSymbolicPow_coverIdeal_odd_cycleGraph_even`,
  `vNumber_minimalSymbolicPow_coverIdeal_odd_cycleGraph_odd`.
* `vNumberSymbolic.tex:501-527` (Lemma `lem_2_P`):
  `gamma_two_eq_card_sub_sSup_isPAdmissible`, `gamma_two_le_card`.
-/

public section

namespace Papers.arxiv_2608_15268

/-! ### 1. Decomposition of P-almost (t+2)-covers (Lemma lem_decomp) -/

section Decomp

private lemma exists_isPTightCover_two_isPAlmostCover_of_pos {V : Type*} {G : SimpleGraph V}
    {i j : V} {t : ℕ} (ht : 2 ≤ t) {c : V → ℕ}
    (hc : IsPAlmostCover G i j (t + 2) c) (hci : 0 < c i) (hcj : 0 < c j) :
    ∃ a b : V → ℕ, IsPTightCover G i j 2 b ∧ IsPAlmostCover G i j t a ∧ c = a + b := by
  classical
  rcases isPAlmostCover_iff.mp hc with ⟨hc1, hc2⟩
  have hcij : c i + c j = t + 1 := by omega
  let A : Set V := {u : V | c u = 0}
  let B : Set V := G.setNeighborSet A
  have hiA : i ∉ A := by simp [A, Nat.ne_of_gt hci]
  have hjA : j ∉ A := by simp [A, Nat.ne_of_gt hcj]
  have hB_ge : ∀ v ∈ B, t + 2 ≤ c v := by
    intro v hv
    rw [SimpleGraph.mem_setNeighborSet] at hv
    obtain ⟨u, huA, huv⟩ := hv
    have hu0 : c u = 0 := huA
    have hne : s(u, v) ≠ s(i, j) := by
      intro heq
      rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hiA huA
      · exact hjA huA
    have hge := hc2 huv hne
    omega
  have hiB : i ∉ B := fun hi ↦ by have := hB_ge i hi; omega
  have hjB : j ∉ B := fun hj ↦ by have := hB_ge j hj; omega
  have hdisj : Disjoint A B := Set.disjoint_left.mpr fun v hvA hvB ↦ by
    have hv0 : c v = 0 := hvA
    have hge := hB_ge v hvB
    omega
  let b : V → ℕ := fun v ↦ if v ∈ A then 0 else if v ∈ B then 2 else 1
  let a : V → ℕ := fun v ↦ c v - b v
  have hbc : ∀ v : V, b v ≤ c v := by
    intro v
    by_cases hvA : v ∈ A
    · have : b v = 0 := ite_eq_left hvA
      omega
    · by_cases hvB : v ∈ B
      · have hge := hB_ge v hvB
        have : b v = 2 := (ite_eq_right hvA).trans (ite_eq_left hvB)
        omega
      · have hv0 : c v ≠ 0 := hvA
        have : b v = 1 := (ite_eq_right hvA).trans (ite_eq_right hvB)
        omega
  refine ⟨a, b, isPTightCover_iff.mpr ⟨isTCover_iff.mpr fun u v huv ↦ ?_, ?_⟩,
    isPAlmostCover_iff.mpr ⟨?_, fun u v huv hne ↦ ?_⟩, ?_⟩
  · by_cases huA : u ∈ A
    · have hvB : v ∈ B := (SimpleGraph.mem_setNeighborSet G A v).mpr ⟨u, huA, huv⟩
      have hvA : v ∉ A := Set.disjoint_right.mp hdisj hvB
      have hbu : b u = 0 := ite_eq_left huA
      have hbv : b v = 2 := (ite_eq_right hvA).trans (ite_eq_left hvB)
      omega
    · by_cases hvA : v ∈ A
      · have huB : u ∈ B := (SimpleGraph.mem_setNeighborSet G A u).mpr ⟨v, hvA, huv.symm⟩
        have hbu : b u = 2 := (ite_eq_right huA).trans (ite_eq_left huB)
        have hbv : b v = 0 := ite_eq_left hvA
        omega
      · have hbu : 1 ≤ b u := by dsimp [b]; split_ifs; all_goals omega
        have hbv : 1 ≤ b v := by dsimp [b]; split_ifs; all_goals omega
        omega
  · have hbi : b i = 1 := (ite_eq_right hiA).trans (ite_eq_right hiB)
    have hbj : b j = 1 := (ite_eq_right hjA).trans (ite_eq_right hjB)
    omega
  · have hbi : b i = 1 := (ite_eq_right hiA).trans (ite_eq_right hiB)
    have hbj : b j = 1 := (ite_eq_right hjA).trans (ite_eq_right hjB)
    dsimp [a]
    omega
  · have hge := hc2 huv hne
    have hbu_le := hbc u
    have hbv_le := hbc v
    have hsum : t + (b u + b v) ≤ c u + c v := by
      by_cases huA : u ∈ A
      · have hvB : v ∈ B := (SimpleGraph.mem_setNeighborSet G A v).mpr ⟨u, huA, huv⟩
        have hvA : v ∉ A := Set.disjoint_right.mp hdisj hvB
        have hbu : b u = 0 := ite_eq_left huA
        have hbv : b v = 2 := (ite_eq_right hvA).trans (ite_eq_left hvB)
        omega
      · by_cases hvA : v ∈ A
        · have huB : u ∈ B := (SimpleGraph.mem_setNeighborSet G A u).mpr ⟨v, hvA, huv.symm⟩
          have hbu : b u = 2 := (ite_eq_right huA).trans (ite_eq_left huB)
          have hbv : b v = 0 := ite_eq_left hvA
          omega
        · by_cases huB : u ∈ B <;> by_cases hvB : v ∈ B
          · have hcu := hB_ge u huB
            have hcv := hB_ge v hvB
            have hbu : b u = 2 := (ite_eq_right huA).trans (ite_eq_left huB)
            have hbv : b v = 2 := (ite_eq_right hvA).trans (ite_eq_left hvB)
            omega
          · have hcu := hB_ge u huB
            have hbu : b u = 2 := (ite_eq_right huA).trans (ite_eq_left huB)
            have hbv : b v = 1 := (ite_eq_right hvA).trans (ite_eq_right hvB)
            have hcv : 1 ≤ c v := Nat.one_le_iff_ne_zero.mpr hvA
            omega
          · have hcv := hB_ge v hvB
            have hbu : b u = 1 := (ite_eq_right huA).trans (ite_eq_right huB)
            have hbv : b v = 2 := (ite_eq_right hvA).trans (ite_eq_left hvB)
            have hcu : 1 ≤ c u := Nat.one_le_iff_ne_zero.mpr huA
            omega
          · have hbu : b u = 1 := (ite_eq_right huA).trans (ite_eq_right huB)
            have hbv : b v = 1 := (ite_eq_right hvA).trans (ite_eq_right hvB)
            omega
    dsimp [a]
    omega
  · funext v
    have := hbc v
    dsimp [a]
    omega

private lemma exists_isPTightCover_two_isPAlmostCover_of_zero {V : Type*} {G : SimpleGraph V}
    {i j : V} (hij : G.Adj i j) {t : ℕ} (ht : 2 ≤ t) {c : V → ℕ}
    (hc : IsPAlmostCover G i j (t + 2) c) (hci : c i = 0) :
    ∃ a b : V → ℕ, IsPTightCover G i j 2 b ∧ IsPAlmostCover G i j t a ∧ c = a + b := by
  classical
  rcases isPAlmostCover_iff.mp hc with ⟨hc1, hc2⟩
  have hcj : c j = t + 1 := by omega
  let Y0 : Set V := {u : V | c u = 0}
  let X0 : Set V := G.setNeighborSet Y0
  let step : Set V × Set V → Set V × Set V := fun p ↦
    let Ynext := p.1 ∪ {y : V | ∃ x ∈ p.2, G.Adj x y ∧ c x + c y = t + 2}
    let Xnext := p.2 ∪ G.setNeighborSet Ynext
    ⟨Ynext, Xnext⟩
  let seq : ℕ → Set V × Set V := Nat.rec ⟨Y0, X0⟩ (fun _ p ↦ step p)
  let Yr : ℕ → Set V := fun r ↦ (seq r).1
  let Xr : ℕ → Set V := fun r ↦ (seq r).2
  have hY0 : Yr 0 = Y0 := rfl
  have hX0 : Xr 0 = G.setNeighborSet (Yr 0) := rfl
  have hY_succ : ∀ r : ℕ,
      Yr (r + 1) = Yr r ∪ {y : V | ∃ x ∈ Xr r, G.Adj x y ∧ c x + c y = t + 2} :=
    fun _ ↦ rfl
  have hX_succ : ∀ r : ℕ, Xr (r + 1) = Xr r ∪ G.setNeighborSet (Yr (r + 1)) :=
    fun _ ↦ rfl
  have hbound : ∀ r : ℕ, (∀ y ∈ Yr r, c y ≤ 1) ∧ (∀ x ∈ Xr r, t + 1 ≤ c x) := by
    intro r
    induction r with
    | zero =>
      refine ⟨fun y hy ↦ ?_, fun x hx ↦ ?_⟩
      · rw [hY0] at hy
        have hy0 : c y = 0 := hy
        omega
      · rw [hX0, SimpleGraph.mem_setNeighborSet] at hx
        obtain ⟨y, hy, hyx⟩ := hx
        rw [hY0] at hy
        have hy0 : c y = 0 := hy
        by_cases hpair : s(y, x) = s(i, j)
        · rcases Sym2.eq_iff.mp hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · omega
          · exact absurd hcj (by omega)
        · have hge := hc2 hyx hpair
          omega
    | succ r ih =>
      have hYr1 : ∀ y ∈ Yr (r + 1), c y ≤ 1 := by
        intro y hy
        rw [hY_succ] at hy
        rcases hy with hy | ⟨x, hx, _, hsum⟩
        · exact ih.1 y hy
        · have hx_ge := ih.2 x hx
          omega
      refine ⟨hYr1, fun x hx ↦ ?_⟩
      rw [hX_succ] at hx
      rcases hx with hx | hx
      · exact ih.2 x hx
      · rw [SimpleGraph.mem_setNeighborSet] at hx
        obtain ⟨y, hy, hyx⟩ := hx
        have hy_le := hYr1 y hy
        by_cases hpair : s(y, x) = s(i, j)
        · rcases Sym2.eq_iff.mp hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · omega
          · exfalso; omega
        · have hge := hc2 hyx hpair
          omega
  let Y : Set V := ⋃ r : ℕ, Yr r
  let X : Set V := ⋃ r : ℕ, Xr r
  have hY_le : ∀ y ∈ Y, c y ≤ 1 := fun y hy ↦ by
    obtain ⟨r, hr⟩ := Set.mem_iUnion.mp hy
    exact (hbound r).1 y hr
  have hX_ge : ∀ x ∈ X, t + 1 ≤ c x := fun x hx ↦ by
    obtain ⟨r, hr⟩ := Set.mem_iUnion.mp hx
    exact (hbound r).2 x hr
  have hdisj : Disjoint X Y := Set.disjoint_left.mpr fun v hvX hvY ↦ by
    have hv1 := hX_ge v hvX
    have hv2 := hY_le v hvY
    omega
  have hiY : i ∈ Y := Set.mem_iUnion.mpr ⟨0, by rw [hY0]; exact hci⟩
  have hjX : j ∈ X := Set.mem_iUnion.mpr ⟨0, by
    rw [hX0, SimpleGraph.mem_setNeighborSet]
    exact ⟨i, by rw [hY0]; exact hci, hij⟩⟩
  have hY_nbr : ∀ {y u : V}, y ∈ Y → G.Adj y u → u ∈ X := by
    intro y u hy hyu
    obtain ⟨r, hr⟩ := Set.mem_iUnion.mp hy
    refine Set.mem_iUnion.mpr ⟨r, ?_⟩
    cases r with
    | zero =>
      rw [hX0, SimpleGraph.mem_setNeighborSet]
      exact ⟨y, hr, hyu⟩
    | succ r =>
      rw [hX_succ]
      exact Or.inr ((SimpleGraph.mem_setNeighborSet G (Yr (r + 1)) u).mpr ⟨y, hr, hyu⟩)
  have hX_tight : ∀ {x y : V}, x ∈ X → G.Adj x y → c x + c y = t + 2 → y ∈ Y := by
    intro x y hx hxy hsum
    obtain ⟨r, hr⟩ := Set.mem_iUnion.mp hx
    refine Set.mem_iUnion.mpr ⟨r + 1, ?_⟩
    rw [hY_succ]
    exact Or.inr ⟨x, hr, hxy, hsum⟩
  have hnotY_pos : ∀ {v : V}, v ∉ Y → 1 ≤ c v := by
    intro v hv
    by_contra! hv0
    apply hv
    refine Set.mem_iUnion.mpr ⟨0, ?_⟩
    rw [hY0]
    change c v = 0
    omega
  let b : V → ℕ := fun v ↦ if v ∈ X then 2 else if v ∈ Y then 0 else 1
  let a : V → ℕ := fun v ↦ c v - b v
  have hbc : ∀ v : V, b v ≤ c v := by
    intro v
    by_cases hvX : v ∈ X
    · have := hX_ge v hvX
      have : b v = 2 := ite_eq_left hvX
      omega
    · by_cases hvY : v ∈ Y
      · have : b v = 0 := (ite_eq_right hvX).trans (ite_eq_left hvY)
        omega
      · have := hnotY_pos hvY
        have : b v = 1 := (ite_eq_right hvX).trans (ite_eq_right hvY)
        omega
  refine ⟨a, b, isPTightCover_iff.mpr ⟨isTCover_iff.mpr fun u v huv ↦ ?_, ?_⟩,
    isPAlmostCover_iff.mpr ⟨?_, fun u v huv hne ↦ ?_⟩, ?_⟩
  · by_cases huY : u ∈ Y
    · have huX : u ∉ X := Set.disjoint_right.mp hdisj huY
      have hvX : v ∈ X := hY_nbr huY huv
      have hbu : b u = 0 := (ite_eq_right huX).trans (ite_eq_left huY)
      have hbv : b v = 2 := ite_eq_left hvX
      omega
    · by_cases hvY : v ∈ Y
      · have hvX : v ∉ X := Set.disjoint_right.mp hdisj hvY
        have huX : u ∈ X := hY_nbr hvY huv.symm
        have hbu : b u = 2 := ite_eq_left huX
        have hbv : b v = 0 := (ite_eq_right hvX).trans (ite_eq_left hvY)
        omega
      · have hbu : 1 ≤ b u := by dsimp [b]; split_ifs; all_goals omega
        have hbv : 1 ≤ b v := by dsimp [b]; split_ifs; all_goals omega
        omega
  · have hiX : i ∉ X := Set.disjoint_right.mp hdisj hiY
    have hbi : b i = 0 := (ite_eq_right hiX).trans (ite_eq_left hiY)
    have hbj : b j = 2 := ite_eq_left hjX
    omega
  · have hiX : i ∉ X := Set.disjoint_right.mp hdisj hiY
    have hbi : b i = 0 := (ite_eq_right hiX).trans (ite_eq_left hiY)
    have hbj : b j = 2 := ite_eq_left hjX
    dsimp [a]
    omega
  · have hge := hc2 huv hne
    have hbu_le := hbc u
    have hbv_le := hbc v
    have hsum : t + (b u + b v) ≤ c u + c v := by
      by_cases huY : u ∈ Y
      · have huX : u ∉ X := Set.disjoint_right.mp hdisj huY
        have hvX : v ∈ X := hY_nbr huY huv
        have hbu : b u = 0 := (ite_eq_right huX).trans (ite_eq_left huY)
        have hbv : b v = 2 := ite_eq_left hvX
        omega
      · by_cases hvY : v ∈ Y
        · have hvX : v ∉ X := Set.disjoint_right.mp hdisj hvY
          have huX : u ∈ X := hY_nbr hvY huv.symm
          have hbu : b u = 2 := ite_eq_left huX
          have hbv : b v = 0 := (ite_eq_right hvX).trans (ite_eq_left hvY)
          omega
        · by_cases huX : u ∈ X <;> by_cases hvX : v ∈ X
          · have hcu := hX_ge u huX
            have hcv := hX_ge v hvX
            have hbu : b u = 2 := ite_eq_left huX
            have hbv : b v = 2 := ite_eq_left hvX
            omega
          · have hnot_eq : c u + c v ≠ t + 2 := fun heq ↦ hvY (hX_tight huX huv heq)
            have hbu : b u = 2 := ite_eq_left huX
            have hbv : b v = 1 := (ite_eq_right hvX).trans (ite_eq_right hvY)
            omega
          · have hnot_eq : c v + c u ≠ t + 2 := fun heq ↦ huY (hX_tight hvX huv.symm heq)
            have hbu : b u = 1 := (ite_eq_right huX).trans (ite_eq_right huY)
            have hbv : b v = 2 := ite_eq_left hvX
            omega
          · have hbu : b u = 1 := (ite_eq_right huX).trans (ite_eq_right huY)
            have hbv : b v = 1 := (ite_eq_right hvX).trans (ite_eq_right hvY)
            omega
    dsimp [a]
    omega
  · funext v
    have := hbc v
    dsimp [a]
    omega

/-- **Lemma `lem_decomp` (`vNumberSymbolic.tex:404-459`)**:
Let `G` be a simple graph, let `{i, j}` be an edge of `G`, and let `t ≥ 2`. Every $P$-almost
`(t + 2)`-cover `c` of `G` decomposes as `c = a + b`, where `b` is a $P$-tight `2`-cover and `a`
is a $P$-almost `t`-cover of `G`. -/
theorem exists_isPTightCover_two_isPAlmostCover {V : Type*} {G : SimpleGraph V} {i j : V}
    (hij : G.Adj i j) {t : ℕ} (ht : 2 ≤ t) {c : V → ℕ}
    (hc : IsPAlmostCover G i j (t + 2) c) :
    ∃ a b : V → ℕ, IsPTightCover G i j 2 b ∧ IsPAlmostCover G i j t a ∧ c = a + b := by
  by_cases hpos : 0 < c i ∧ 0 < c j
  · exact exists_isPTightCover_two_isPAlmostCover_of_pos ht hc hpos.1 hpos.2
  · rw [not_and_or, not_lt, Nat.le_zero, not_lt, Nat.le_zero] at hpos
    rcases hpos with hci | hcj
    · exact exists_isPTightCover_two_isPAlmostCover_of_zero hij ht hc hci
    · obtain ⟨a, b, hb, ha, hsum⟩ := exists_isPTightCover_two_isPAlmostCover_of_zero hij.symm ht
        (isPAlmostCover_comm.mp hc) hcj
      exact ⟨a, b, isPTightCover_comm.mpr hb, isPAlmostCover_comm.mpr ha, hsum⟩

end Decomp

/-! ### 2. Period-two quasi-linearity of local v-numbers (Theorem thm_local_nonbipartite) -/

section LocalNonBipartite

/-- **Theorem `thm_local_nonbipartite` (`vNumberSymbolic.tex:155-158, 462-473`)**:
For any simple graph `G` on a finite vertex type `V`, any edge `G.Adj i j` with prime
`P = coordVarIdeal k {i, j}`, and every `t ≥ 2`,
`v_P(J(G)^{(t + 2)}) = v_P(J(G)^{(t)}) + γ_{2, P}(G)`. -/
theorem localVNumber_minimalSymbolicPow_coverIdeal_add_two {V k : Type*} [Field k] [Fintype V]
    {G : SimpleGraph V} {i j : V} (hij : G.Adj i j) {t : ℕ} (ht : 2 ≤ t) :
    localVNumber ((G.coverIdeal k).minimalSymbolicPow (t + 2))
        (MvPolynomial.coordVarIdeal k ({i, j} : Set V)) =
      localVNumber ((G.coverIdeal k).minimalSymbolicPow t)
          (MvPolynomial.coordVarIdeal k ({i, j} : Set V)) +
        (gamma 2 G i j : ℕ∞) := by
  have ht1 : 1 ≤ t := by omega
  have ht2 : 1 ≤ t + 2 := by omega
  refine le_antisymm ?_ ?_
  · obtain ⟨b, hb, hbsum⟩ := exists_isPTightCover_sum_eq_gamma (G := G) hij.ne 2
    obtain ⟨a, ha, hasum⟩ :=
      exists_isPAlmostCover_sum_eq_localVNumber (k := k) G hij ht1
    have hab := localVNumber_coverIdeal_symbolicPow_le_of_isPAlmostCover (k := k) G hij ht2
      (ha.add_isPTightCover ht1 hb)
    have hsum : ((∑ v : V, (a + b) v : ℕ) : ℕ∞) =
        localVNumber ((G.coverIdeal k).minimalSymbolicPow t)
          (MvPolynomial.coordVarIdeal k ({i, j} : Set V)) + (gamma 2 G i j : ℕ∞) := by
      simp only [Pi.add_apply, Finset.sum_add_distrib, Nat.cast_add, hasum, hbsum]
    exact hab.trans_eq hsum
  · obtain ⟨c, hc, hcsum⟩ :=
      exists_isPAlmostCover_sum_eq_localVNumber (k := k) G hij ht2
    obtain ⟨a, b, hb, ha, rfl⟩ := exists_isPTightCover_two_isPAlmostCover hij ht hc
    have hla := localVNumber_coverIdeal_symbolicPow_le_of_isPAlmostCover (k := k) G hij ht1 ha
    have hgb : (gamma 2 G i j : ℕ∞) ≤ (∑ v : V, b v : ℕ) :=
      Nat.cast_le.mpr (gamma_le_of_isPTightCover hb)
    have hadd := add_le_add hla hgb
    rw [← Nat.cast_add, ← Finset.sum_add_distrib] at hadd
    simp only [Pi.add_apply] at hcsum
    exact hadd.trans_eq hcsum

/-- Iterated form of Theorem `thm_local_nonbipartite`: for any edge `G.Adj i j`, `t ≥ 2`, and
`q : ℕ`, `v_P(J(G)^{(t + 2 * q)}) = v_P(J(G)^{(t)}) + q * γ_{2, P}(G)`. -/
theorem localVNumber_minimalSymbolicPow_coverIdeal_add_two_mul {V k : Type*} [Field k] [Fintype V]
    {G : SimpleGraph V} {i j : V} (hij : G.Adj i j) {t : ℕ} (ht : 2 ≤ t) (q : ℕ) :
    localVNumber ((G.coverIdeal k).minimalSymbolicPow (t + 2 * q))
        (MvPolynomial.coordVarIdeal k ({i, j} : Set V)) =
      localVNumber ((G.coverIdeal k).minimalSymbolicPow t)
          (MvPolynomial.coordVarIdeal k ({i, j} : Set V)) +
        ((q * gamma 2 G i j : ℕ) : ℕ∞) := by
  induction q with
  | zero => simp
  | succ q ih =>
    have hstep : t + 2 * (q + 1) = (t + 2 * q) + 2 := by omega
    rw [hstep, localVNumber_minimalSymbolicPow_coverIdeal_add_two hij (by omega), ih, add_assoc]
    congr 1
    rw [← Nat.cast_add, Nat.succ_mul]

end LocalNonBipartite

/-! ### 3. Global v-numbers of odd cycles -/

section OddCycle

private lemma cycleGraph_adj_add_one {m : ℕ} (hm : 1 ≤ m) (u : Fin (2 * m + 1)) :
    (SimpleGraph.cycleGraph (2 * m + 1)).Adj u (u + 1) := by
  rw [SimpleGraph.cycleGraph_adj']
  refine Or.inr ?_
  rw [add_sub_cancel_left, Fin.val_one']
  exact Nat.mod_eq_of_lt (by omega)

private lemma cycleGraph_adj_iff_add_one {m : ℕ} (hm : 1 ≤ m) {u v : Fin (2 * m + 1)} :
    (SimpleGraph.cycleGraph (2 * m + 1)).Adj u v ↔ v = u + 1 ∨ u = v + 1 := by
  rw [SimpleGraph.cycleGraph_adj']
  have h1 : ((1 : Fin (2 * m + 1)) : ℕ) = 1 := by
    rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
  constructor
  · rintro (h | h)
    · right
      have heq : u - v = 1 := Fin.ext (h.trans h1.symm)
      rw [sub_eq_iff_eq_add] at heq
      exact heq.trans (add_comm 1 v)
    · left
      have heq : v - u = 1 := Fin.ext (h.trans h1.symm)
      rw [sub_eq_iff_eq_add] at heq
      exact heq.trans (add_comm 1 u)
  · rintro (rfl | rfl)
    · right; rw [add_sub_cancel_left, h1]
    · left; rw [add_sub_cancel_left, h1]

private lemma two_mul_sum_ge_of_isPAlmostCover_odd_cycleGraph {m : ℕ} (hm : 1 ≤ m)
    {i j : Fin (2 * m + 1)} (hij : (SimpleGraph.cycleGraph (2 * m + 1)).Adj i j)
    {t : ℕ} (ht : 1 ≤ t) {a : Fin (2 * m + 1) → ℕ}
    (ha : IsPAlmostCover (SimpleGraph.cycleGraph (2 * m + 1)) i j t a) :
    (2 * m + 1) * t - 1 ≤ 2 * ∑ v : Fin (2 * m + 1), a v := by
  rw [isPAlmostCover_iff] at ha
  obtain ⟨v₀, hv₀⟩ : ∃ v₀ : Fin (2 * m + 1), s(v₀, v₀ + 1) = s(i, j) := by
    rcases (cycleGraph_adj_iff_add_one hm).mp hij with rfl | rfl
    · exact ⟨i, rfl⟩
    · exact ⟨j, Sym2.eq_swap⟩
  have hsum_shift : ∑ v : Fin (2 * m + 1), a (v + 1) = ∑ v : Fin (2 * m + 1), a v :=
    Fintype.sum_equiv (Equiv.addRight (1 : Fin (2 * m + 1))) _ _ fun _ ↦ rfl
  have htwo : 2 * ∑ v : Fin (2 * m + 1), a v =
      ∑ v : Fin (2 * m + 1), (a v + a (v + 1)) := by
    rw [Finset.sum_add_distrib, hsum_shift, two_mul]
  have hsplit :=
    Finset.add_sum_erase Finset.univ (fun v : Fin (2 * m + 1) ↦ a v + a (v + 1))
      (Finset.mem_univ v₀)
  have hv₀_sum : a v₀ + a (v₀ + 1) = t - 1 := by
    rcases Sym2.eq_iff.mp hv₀ with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h2, h1]; exact ha.1
    · rw [h2, h1, add_comm]; exact ha.1
  have hother : ∀ v ∈ Finset.univ.erase v₀, t ≤ a v + a (v + 1) := by
    intro v hv
    have hne_v₀ : v ≠ v₀ := (Finset.mem_erase.mp hv).1
    have hne_pair : s(v, v + 1) ≠ s(i, j) := by
      intro hpair
      rw [← hv₀] at hpair
      rcases Sym2.eq_iff.mp hpair with ⟨h1, _⟩ | ⟨h1, h2⟩
      · exact hne_v₀ h1
      · have h1val : ((1 : Fin (2 * m + 1)) : ℕ) = 1 := by
          rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
        have h2val : ((2 : Fin (2 * m + 1)) : ℕ) = 2 := by
          change (Fin.ofNat (2 * m + 1) 2).val = 2
          rw [Fin.val_ofNat, Nat.mod_eq_of_lt (by omega)]
        have h11 : (1 : Fin (2 * m + 1)) + 1 = 2 := Fin.ext (by
          rw [Fin.val_add, h1val, h2val, Nat.mod_eq_of_lt (by omega)])
        have htwo_zero : (2 : Fin (2 * m + 1)) = 0 := by
          have hstep : v₀ = v₀ + 2 := by
            calc
              v₀ = v + 1 := h2.symm
              _ = (v₀ + 1) + 1 := by rw [h1]
              _ = v₀ + (1 + 1) := add_assoc _ _ _
              _ = v₀ + 2 := by rw [h11]
          calc
            (2 : Fin (2 * m + 1)) = (v₀ + 2) - v₀ := (add_sub_cancel_left v₀ 2).symm
            _ = v₀ - v₀ := by rw [← hstep]
            _ = 0 := sub_self v₀
        have hval := congrArg Fin.val htwo_zero
        rw [h2val, Fin.val_zero] at hval
        omega
    exact ha.2 (cycleGraph_adj_add_one hm v) hne_pair
  have hsum_erase : 2 * m * t ≤
      ∑ v ∈ Finset.univ.erase v₀, (a v + a (v + 1)) := by
    calc
      2 * m * t = (Finset.univ.erase v₀).card * t := by
        simp [Finset.card_erase_of_mem (Finset.mem_univ v₀)]
      _ = ∑ _v ∈ Finset.univ.erase v₀, t := (Finset.sum_const _).symm
      _ ≤ ∑ v ∈ Finset.univ.erase v₀, (a v + a (v + 1)) := Finset.sum_le_sum hother
  have hbound : (t - 1) + 2 * m * t ≤ 2 * ∑ v : Fin (2 * m + 1), a v := by
    rw [htwo, ← hsplit, hv₀_sum]
    exact Nat.add_le_add_left hsum_erase (t - 1)
  have hid : (2 * m + 1) * t - 1 = (t - 1) + 2 * m * t := by
    rw [add_mul, one_mul]
    omega
  omega

private lemma card_even_nonzero_fin (m : ℕ) :
    (∑ v : Fin (2 * m + 1), if v.val ≠ 0 ∧ v.val % 2 = 0 then 1 else 0) = m := by
  rw [Fin.sum_univ_eq_sum_range (fun x : ℕ ↦ if x ≠ 0 ∧ x % 2 = 0 then 1 else 0) (2 * m + 1)]
  induction m with
  | zero => simp
  | succ m ih =>
    have heq : 2 * (m + 1) + 1 = (2 * m + 1) + 2 := by omega
    rw [heq, Finset.sum_range_succ, Finset.sum_range_succ, ih]
    split_ifs <;> omega

private lemma odd_cycleGraph_le_vNumber_of_le {k : Type*} [Field k] {m : ℕ}
    {t : ℕ} (ht : 1 ≤ t) {c : ℕ}
    (hbound : ∀ a : Fin (2 * m + 1) → ℕ, ∀ i j : Fin (2 * m + 1),
      (SimpleGraph.cycleGraph (2 * m + 1)).Adj i j →
      IsPAlmostCover (SimpleGraph.cycleGraph (2 * m + 1)) i j t a →
      c ≤ ∑ v : Fin (2 * m + 1), a v) :
    (c : ℕ∞) ≤
      vNumber (((SimpleGraph.cycleGraph (2 * m + 1)).coverIdeal k).minimalSymbolicPow t) := by
  rw [le_vNumber_iff]
  intro P hP
  rw [associatedPrimes_minimalSymbolicPow_coverIdeal _ ht, associatedPrimes_coverIdeal] at hP
  obtain ⟨i, j, hij, rfl⟩ := hP
  obtain ⟨a, ha, hasum⟩ :=
    exists_isPAlmostCover_sum_eq_localVNumber (k := k) (SimpleGraph.cycleGraph (2 * m + 1)) hij ht
  rw [← hasum]
  exact Nat.cast_le.mpr (hbound a i j hij ha)

/-- Explicit global $v$-number of even symbolic powers of the cover ideal of an odd cycle
`C_{2m+1}` (`m ≥ 1`, `q ≥ 1`): `v(J(C_{2m+1})^{(2q)}) = (2m + 1) * q`. -/
theorem vNumber_minimalSymbolicPow_coverIdeal_odd_cycleGraph_even {k : Type*} [Field k]
    {m q : ℕ} (hm : 1 ≤ m) (hq : 1 ≤ q) :
    vNumber (((SimpleGraph.cycleGraph (2 * m + 1)).coverIdeal k).minimalSymbolicPow (2 * q)) =
      (((2 * m + 1) * q : ℕ) : ℕ∞) := by
  have ht : 1 ≤ 2 * q := by omega
  refine le_antisymm ?_ (odd_cycleGraph_le_vNumber_of_le ht fun a i j hij ha ↦ ?_)
  · let G := SimpleGraph.cycleGraph (2 * m + 1)
    let i₀ : Fin (2 * m + 1) := 0
    let j₀ : Fin (2 * m + 1) := 1
    have hj₀_val : j₀.val = 1 := by
      change ((1 : Fin (2 * m + 1)) : ℕ) = 1
      rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
    have hij₀ : G.Adj i₀ j₀ := by
      have : j₀ = i₀ + 1 := by simp [i₀, j₀]
      rw [this]
      exact cycleGraph_adj_add_one hm i₀
    let P₀ : Ideal (MvPolynomial (Fin (2 * m + 1)) k) :=
      MvPolynomial.coordVarIdeal k ({i₀, j₀} : Set (Fin (2 * m + 1)))
    have hP₀ : P₀ ∈ ((G.coverIdeal k).minimalSymbolicPow (2 * q)).associatedPrimes := by
      rw [associatedPrimes_minimalSymbolicPow_coverIdeal _ ht, associatedPrimes_coverIdeal]
      exact ⟨i₀, j₀, hij₀, rfl⟩
    let a : Fin (2 * m + 1) → ℕ :=
      fun v ↦ if v.val = 0 then q - 1 else if v.val = 2 * m then q + 1 else q
    have ha : IsPAlmostCover G i₀ j₀ (2 * q) a := by
      rw [isPAlmostCover_iff]
      refine ⟨?_, fun u v huv hne ↦ ?_⟩
      · have hi0 : i₀.val = 0 := rfl
        have h0 : a i₀ = q - 1 := by dsimp [a]; rw [ite_eq_left hi0]
        have hj1 : j₀.val ≠ 0 := by omega
        have hj2 : j₀.val ≠ 2 * m := by omega
        have h1 : a j₀ = q := by
          dsimp [a]
          rw [ite_eq_right hj1, ite_eq_right hj2]
        rw [h0, h1]
        omega
      · have hedge : ∀ w : Fin (2 * m + 1), s(w, w + 1) ≠ s(i₀, j₀) →
            2 * q ≤ a w + a (w + 1) := by
          intro w hw
          have hw0 : w.val ≠ 0 := by
            intro hval
            have hwz : w = i₀ := Fin.ext hval
            apply hw
            rw [hwz]
            simp [i₀, j₀]
          by_cases hwm : w.val = 2 * m
          · have hlast : w + 1 = i₀ := by
              ext
              rw [Fin.val_add, hwm, hj₀_val]
              change (2 * m + 1) % (2 * m + 1) = 0
              exact Nat.mod_self _
            rw [hlast]
            have haw : a w = q + 1 := by
              dsimp [a]
              rw [ite_eq_right hw0, ite_eq_left hwm]
            have hi0 : i₀.val = 0 := rfl
            have hai : a i₀ = q - 1 := by dsimp [a]; rw [ite_eq_left hi0]
            rw [haw, hai]
            omega
          · have hsucc_val : (w + 1).val = w.val + 1 := by
              rw [Fin.val_add, hj₀_val, Nat.mod_eq_of_lt (by omega)]
            have hw1 : q ≤ a w := by dsimp [a]; split_ifs; all_goals omega
            have hsucc0 : (w + 1).val ≠ 0 := by omega
            have hw2 : q ≤ a (w + 1) := by
              dsimp [a]
              rw [ite_eq_right hsucc0]
              split_ifs; all_goals omega
            omega
        rcases (cycleGraph_adj_iff_add_one hm).mp huv with rfl | rfl
        · exact hedge u hne
        · have hres := hedge v (by simpa [Sym2.eq_swap] using hne)
          omega
    have hsum : ∑ v : Fin (2 * m + 1), a v = (2 * m + 1) * q := by
      have hpt : ∀ v : Fin (2 * m + 1),
          a v + (if v.val = 0 then 1 else 0) = q + (if v.val = 2 * m then 1 else 0) := by
        intro v
        by_cases hv0 : v.val = 0
        · have hv2m : v.val ≠ 2 * m := by omega
          have hav : a v = q - 1 := by dsimp [a]; rw [ite_eq_left hv0]
          rw [hav, ite_eq_left hv0, ite_eq_right hv2m]
          omega
        · by_cases hv2m : v.val = 2 * m
          · have hav : a v = q + 1 := by
              dsimp [a]; rw [ite_eq_right hv0, ite_eq_left hv2m]
            rw [hav, ite_eq_right hv0, ite_eq_left hv2m]
          · have hav : a v = q := by
              dsimp [a]; rw [ite_eq_right hv0, ite_eq_right hv2m]
            rw [hav, ite_eq_right hv0, ite_eq_right hv2m]
      have htot := Finset.sum_congr (rfl : (Finset.univ : Finset (Fin (2 * m + 1))) = Finset.univ)
        fun v _ ↦ hpt v
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul] at htot
      have hc0 : (∑ v : Fin (2 * m + 1), if v.val = 0 then 1 else 0) = 1 := by
        rw [Finset.sum_eq_single (0 : Fin (2 * m + 1))]
        · simp
        · intro v _ hv
          have hv0 : v.val ≠ 0 := fun hval ↦ hv (Fin.ext hval)
          rw [ite_eq_right hv0]
        · intro h; exact (h (Finset.mem_univ 0)).elim
      have hc2m : (∑ v : Fin (2 * m + 1), if v.val = 2 * m then 1 else 0) = 1 := by
        rw [Finset.sum_eq_single ⟨2 * m, by omega⟩]
        · simp
        · intro v _ hv
          have hv2m : v.val ≠ 2 * m := fun hval ↦ hv (Fin.ext hval)
          rw [ite_eq_right hv2m]
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [hc0, hc2m] at htot
      omega
    have hvle := vNumber_le_localVNumber hP₀
    have hloc := localVNumber_coverIdeal_symbolicPow_le_of_isPAlmostCover (k := k) G hij₀ ht ha
    rw [hsum] at hloc
    exact hvle.trans hloc
  · have h2 := two_mul_sum_ge_of_isPAlmostCover_odd_cycleGraph hm hij ht ha
    have hmul : (2 * m + 1) * (2 * q) = 2 * ((2 * m + 1) * q) := by ring
    omega

/-- Explicit global $v$-number of odd symbolic powers of the cover ideal of an odd cycle
`C_{2m+1}` (`m ≥ 1`): `v(J(C_{2m+1})^{(2q + 1)}) = (2m + 1) * q + m`. -/
theorem vNumber_minimalSymbolicPow_coverIdeal_odd_cycleGraph_odd {k : Type*} [Field k]
    {m q : ℕ} (hm : 1 ≤ m) :
    vNumber (((SimpleGraph.cycleGraph (2 * m + 1)).coverIdeal k).minimalSymbolicPow (2 * q + 1)) =
      (((2 * m + 1) * q + m : ℕ) : ℕ∞) := by
  have ht : 1 ≤ 2 * q + 1 := by omega
  refine le_antisymm ?_ (odd_cycleGraph_le_vNumber_of_le ht fun a i j hij ha ↦ ?_)
  · let G := SimpleGraph.cycleGraph (2 * m + 1)
    let i₀ : Fin (2 * m + 1) := 0
    let j₀ : Fin (2 * m + 1) := 1
    have hj₀_val : j₀.val = 1 := by
      change ((1 : Fin (2 * m + 1)) : ℕ) = 1
      rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
    have hij₀ : G.Adj i₀ j₀ := by
      have : j₀ = i₀ + 1 := by simp [i₀, j₀]
      rw [this]
      exact cycleGraph_adj_add_one hm i₀
    let P₀ : Ideal (MvPolynomial (Fin (2 * m + 1)) k) :=
      MvPolynomial.coordVarIdeal k ({i₀, j₀} : Set (Fin (2 * m + 1)))
    have hP₀ : P₀ ∈ ((G.coverIdeal k).minimalSymbolicPow (2 * q + 1)).associatedPrimes := by
      rw [associatedPrimes_minimalSymbolicPow_coverIdeal _ ht, associatedPrimes_coverIdeal]
      exact ⟨i₀, j₀, hij₀, rfl⟩
    let a : Fin (2 * m + 1) → ℕ :=
      fun v ↦ if v.val ≠ 0 ∧ v.val % 2 = 0 then q + 1 else q
    have ha : IsPAlmostCover G i₀ j₀ (2 * q + 1) a := by
      rw [isPAlmostCover_iff]
      refine ⟨?_, fun u v huv hne ↦ ?_⟩
      · have h0 : a i₀ = q := by simp [a, i₀]
        have hjmod : j₀.val % 2 ≠ 0 := by omega
        have h1 : a j₀ = q := by
          dsimp [a]
          rw [ite_eq_right (fun h ↦ hjmod h.2)]
        rw [h0, h1]
        omega
      · have hedge : ∀ w : Fin (2 * m + 1), s(w, w + 1) ≠ s(i₀, j₀) →
            2 * q + 1 ≤ a w + a (w + 1) := by
          intro w hw
          have hw0 : w.val ≠ 0 := by
            intro hval
            have hwz : w = i₀ := Fin.ext hval
            apply hw
            rw [hwz]
            simp [i₀, j₀]
          by_cases hwm : w.val = 2 * m
          · have hw_even : w.val ≠ 0 ∧ w.val % 2 = 0 := ⟨hw0, by omega⟩
            have haw : a w = q + 1 := by dsimp [a]; rw [ite_eq_left hw_even]
            have hq2 : q ≤ a (w + 1) := by dsimp [a]; split_ifs; all_goals omega
            omega
          · have hsucc_val : (w + 1).val = w.val + 1 := by
              rw [Fin.val_add, hj₀_val, Nat.mod_eq_of_lt (by omega)]
            have hsucc0 : (w + 1).val ≠ 0 := by omega
            by_cases hwev : w.val % 2 = 0
            · have haw : a w = q + 1 := by
                dsimp [a]; rw [ite_eq_left ⟨hw0, hwev⟩]
              have hq2 : q ≤ a (w + 1) := by dsimp [a]; split_ifs; all_goals omega
              omega
            · have hsev : (w + 1).val % 2 = 0 := by omega
              have haw : q ≤ a w := by dsimp [a]; split_ifs; all_goals omega
              have has : a (w + 1) = q + 1 := by
                dsimp [a]; rw [ite_eq_left ⟨hsucc0, hsev⟩]
              omega
        rcases (cycleGraph_adj_iff_add_one hm).mp huv with rfl | rfl
        · exact hedge u hne
        · have hres := hedge v (by simpa [Sym2.eq_swap] using hne)
          omega
    have hsum : ∑ v : Fin (2 * m + 1), a v = (2 * m + 1) * q + m := by
      have hpt : ∀ v : Fin (2 * m + 1),
          a v = q + (if v.val ≠ 0 ∧ v.val % 2 = 0 then 1 else 0) := by
        intro v
        dsimp [a]
        split_ifs; all_goals omega
      simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul, card_even_nonzero_fin]
    have hvle := vNumber_le_localVNumber hP₀
    have hloc := localVNumber_coverIdeal_symbolicPow_le_of_isPAlmostCover (k := k) G hij₀ ht ha
    rw [hsum] at hloc
    exact hvle.trans hloc
  · have h2 := two_mul_sum_ge_of_isPAlmostCover_odd_cycleGraph hm hij ht ha
    have hmul : (2 * m + 1) * (2 * q + 1) - 1 = 2 * ((2 * m + 1) * q + m) := by
      rw [mul_add, mul_one, ← mul_assoc, mul_comm (2 * m + 1) 2, mul_assoc]
      omega
    omega

/-- **Odd cycle corollary (`vNumberSymbolic.tex:475-493`)**:
For any odd cycle `C_{2m+1}` (`m ≥ 1`) and `t ≥ 1`,
`v(J(C_{2m+1})^{(t)}) = (2m + 1) * q` if `t = 2q`, and `(2m + 1) * q + m` if `t = 2q + 1`. -/
theorem vNumber_minimalSymbolicPow_coverIdeal_odd_cycleGraph {k : Type*} [Field k]
    {m : ℕ} (hm : 1 ≤ m) {t : ℕ} (ht : 1 ≤ t) :
    vNumber (((SimpleGraph.cycleGraph (2 * m + 1)).coverIdeal k).minimalSymbolicPow t) =
      ((if t % 2 = 0 then (2 * m + 1) * (t / 2) else (2 * m + 1) * (t / 2) + m : ℕ) : ℕ∞) := by
  by_cases heven : t % 2 = 0
  · have hteq : t = 2 * (t / 2) := by omega
    have hq : 1 ≤ t / 2 := by omega
    rw [ite_eq_left heven]
    conv_lhs => rw [hteq]
    exact vNumber_minimalSymbolicPow_coverIdeal_odd_cycleGraph_even hm hq
  · have hteq : t = 2 * (t / 2) + 1 := by omega
    rw [ite_eq_right heven]
    conv_lhs => rw [hteq]
    exact vNumber_minimalSymbolicPow_coverIdeal_odd_cycleGraph_odd hm

end OddCycle

/-! ### 4. Combinatorial formula for gamma_{2, P} (Lemma lem_2_P) -/

section GammaTwo

/-- The empty set `∅` is $P$-admissible for every pair `{i, j}` in any simple graph `G`. -/
theorem isPAdmissible_empty {V : Type*} (G : SimpleGraph V) (i j : V) :
    IsPAdmissible G i j ∅ := by
  rw [isPAdmissible_def]
  refine ⟨by simp [SimpleGraph.IsIndepSet], Or.inr (Or.inr ⟨?_, ?_⟩)⟩ <;> simp

private lemma isPAdmissible_of_isPTightCover_two {V : Type*} {G : SimpleGraph V} {i j : V}
    {b : V → ℕ} (hb : IsPTightCover G i j 2 b) :
    IsPAdmissible G i j {v : V | b v = 0} := by
  rcases isPTightCover_iff.mp hb with ⟨hb1, _⟩
  rw [isTCover_iff] at hb1
  rw [isPAdmissible_def]
  refine ⟨fun u hu v hv _ hadj ↦ ?_, ?_⟩
  · have hbu : b u = 0 := hu
    have hbv : b v = 0 := hv
    have h2 := hb1 hadj
    omega
  · by_cases hbi : b i = 0
    · exact Or.inl hbi
    · by_cases hbj : b j = 0
      · exact Or.inr (Or.inl hbj)
      · refine Or.inr (Or.inr ⟨fun hi ↦ ?_, fun hj ↦ ?_⟩)
        · rcases hi with hi | hi
          · exact hbi hi
          · rw [SimpleGraph.mem_setNeighborSet] at hi
            obtain ⟨u, hu, hui⟩ := hi
            have hbu : b u = 0 := hu
            have h2 := hb1 hui
            omega
        · rcases hj with hj | hj
          · exact hbj hj
          · rw [SimpleGraph.mem_setNeighborSet] at hj
            obtain ⟨u, hu, huj⟩ := hj
            have hbu : b u = 0 := hu
            have h2 := hb1 huj
            omega

private lemma isPTightCover_two_of_isPAdmissible {V : Type*} {G : SimpleGraph V} {i j : V}
    (hij : G.Adj i j) {A : Set V} (hA : IsPAdmissible G i j A)
    [DecidablePred (· ∈ A)] [DecidablePred (· ∈ G.setNeighborSet A)] :
    IsPTightCover G i j 2
      (fun v ↦ if v ∈ A then 0 else if v ∈ G.setNeighborSet A then 2 else 1) := by
  rw [isPAdmissible_def] at hA
  have hdisj : Disjoint A (G.setNeighborSet A) := Set.disjoint_left.mpr fun v hvA hvN ↦ by
    rw [SimpleGraph.mem_setNeighborSet] at hvN
    obtain ⟨u, huA, huv⟩ := hvN
    exact hA.1 huA hvA huv.ne huv
  rw [isPTightCover_iff, isTCover_iff]
  refine ⟨fun u v huv ↦ ?_, ?_⟩
  · by_cases huA : u ∈ A
    · have hvN : v ∈ G.setNeighborSet A :=
        (SimpleGraph.mem_setNeighborSet G A v).mpr ⟨u, huA, huv⟩
      have hvA : v ∉ A := Set.disjoint_right.mp hdisj hvN
      rw [ite_eq_left huA, ite_eq_right hvA, ite_eq_left hvN]
    · by_cases hvA : v ∈ A
      · have huN : u ∈ G.setNeighborSet A :=
          (SimpleGraph.mem_setNeighborSet G A u).mpr ⟨v, hvA, huv.symm⟩
        rw [ite_eq_right huA, ite_eq_left huN, ite_eq_left hvA]
      · rw [ite_eq_right huA, ite_eq_right hvA]
        split_ifs; all_goals omega
  · rcases hA.2 with hiA | hjA | ⟨hi, hj⟩
    · have hjN : j ∈ G.setNeighborSet A :=
        (SimpleGraph.mem_setNeighborSet G A j).mpr ⟨i, hiA, hij⟩
      have hjA : j ∉ A := Set.disjoint_right.mp hdisj hjN
      rw [ite_eq_left hiA, ite_eq_right hjA, ite_eq_left hjN]
    · have hiN : i ∈ G.setNeighborSet A :=
        (SimpleGraph.mem_setNeighborSet G A i).mpr ⟨j, hjA, hij.symm⟩
      have hiA : i ∉ A := Set.disjoint_right.mp hdisj hiN
      rw [ite_eq_right hiA, ite_eq_left hiN, ite_eq_left hjA]
    · rw [Set.mem_union, not_or] at hi hj
      rw [ite_eq_right hi.1, ite_eq_right hi.2, ite_eq_right hj.1, ite_eq_right hj.2]

private lemma sum_indicator_eq_ncard {V : Type*} [Fintype V] (S : Set V)
    [DecidablePred (· ∈ S)] :
    (∑ v : V, if v ∈ S then 1 else 0) = S.ncard := by
  classical
  have hfin := S.toFinite
  rw [Set.ncard_eq_toFinset_card S hfin]
  have hcongr : ∀ v : V,
      (if v ∈ S then 1 else 0) = if v ∈ hfin.toFinset then 1 else 0 := by
    intro v
    by_cases hv : v ∈ S
    · have hv' : v ∈ hfin.toFinset := (Set.Finite.mem_toFinset hfin).mpr hv
      rw [ite_eq_left hv, ite_eq_left hv']
    · have hv' : v ∉ hfin.toFinset := fun h ↦ hv ((Set.Finite.mem_toFinset hfin).mp h)
      rw [ite_eq_right hv, ite_eq_right hv']
  rw [Finset.sum_congr rfl fun v _ ↦ hcongr v, Finset.sum_boole, Finset.filter_mem_eq_inter,
    Finset.univ_inter, Nat.cast_id]

private lemma sum_cover_of_isIndepSet {V : Type*} [Fintype V] {G : SimpleGraph V} {A : Set V}
    (hA : G.IsIndepSet A) [DecidablePred (· ∈ A)]
    [DecidablePred (· ∈ G.setNeighborSet A)] :
    ((∑ v : V, if v ∈ A then 0 else if v ∈ G.setNeighborSet A then 2 else 1 : ℕ) : ℤ) =
      (Fintype.card V : ℤ) - ((A.ncard : ℤ) - ((G.setNeighborSet A).ncard : ℤ)) := by
  have hdisj : Disjoint A (G.setNeighborSet A) := Set.disjoint_left.mpr fun v hvA hvN ↦ by
    rw [SimpleGraph.mem_setNeighborSet] at hvN
    obtain ⟨u, huA, huv⟩ := hvN
    exact hA huA hvA huv.ne huv
  have hpt : ∀ v : V,
      (if v ∈ A then 0 else if v ∈ G.setNeighborSet A then 2 else 1) +
        (if v ∈ A then 1 else 0) =
      1 + (if v ∈ G.setNeighborSet A then 1 else 0) := by
    intro v
    by_cases hvA : v ∈ A
    · have hvN : v ∉ G.setNeighborSet A := Set.disjoint_left.mp hdisj hvA
      rw [ite_eq_left hvA, ite_eq_left hvA, ite_eq_right hvN]
    · by_cases hvN : v ∈ G.setNeighborSet A
      · rw [ite_eq_right hvA, ite_eq_right hvA, ite_eq_left hvN, ite_eq_left hvN]
      · rw [ite_eq_right hvA, ite_eq_right hvA, ite_eq_right hvN, ite_eq_right hvN]
  have htot := Finset.sum_congr (rfl : (Finset.univ : Finset V) = Finset.univ) fun v _ ↦ hpt v
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one,
    sum_indicator_eq_ncard] at htot
  have htotZ :
      ((∑ v : V, if v ∈ A then 0 else if v ∈ G.setNeighborSet A then 2 else 1 : ℕ) : ℤ) +
        (A.ncard : ℤ) = (Fintype.card V : ℤ) + ((G.setNeighborSet A).ncard : ℤ) := by
    exact_mod_cast htot
  omega

/-- For any finite graph `G` and vertices `i, j`, `gamma 2 G i j ≤ Fintype.card V`. -/
theorem gamma_two_le_card {V : Type*} [Fintype V] (G : SimpleGraph V) (i j : V) :
    gamma 2 G i j ≤ Fintype.card V := by
  have hb : IsPTightCover G i j 2 (fun _ ↦ 1) := by
    rw [isPTightCover_iff, isTCover_iff]
    exact ⟨fun _ _ _ ↦ by omega, rfl⟩
  have hle := gamma_le_of_isPTightCover hb
  simpa using hle

/-- **Lemma `lem_2_P` (`vNumberSymbolic.tex:501-527`)**:
For any simple graph `G` on a finite vertex type `V` and any edge `G.Adj i j`,
$\gamma_{2, P}(G) = \lvert V \rvert - \max \{ \lvert A \rvert - \lvert N_G(A) \rvert \mid
A \text{ is } P\text{-admissible} \}$ (with the inner difference and supremum taken in `ℤ`). -/
theorem gamma_two_eq_card_sub_sSup_isPAdmissible {V : Type*} [Fintype V] {G : SimpleGraph V}
    {i j : V} (hij : G.Adj i j) :
    (gamma 2 G i j : ℤ) =
      (Fintype.card V : ℤ) -
        sSup { d : ℤ | ∃ A : Set V, IsPAdmissible G i j A ∧
          d = (A.ncard : ℤ) - ((G.setNeighborSet A).ncard : ℤ) } := by
  classical
  let S : Set ℤ := { d : ℤ | ∃ A : Set V, IsPAdmissible G i j A ∧
    d = (A.ncard : ℤ) - ((G.setNeighborSet A).ncard : ℤ) }
  have hS_ne : S.Nonempty := ⟨0, ∅, isPAdmissible_empty G i j, by simp⟩
  have hS_bdd : BddAbove S := by
    refine ⟨(Fintype.card V : ℤ), ?_⟩
    rintro d ⟨A, _, rfl⟩
    have hA_le : A.ncard ≤ Fintype.card V := by
      simpa [Nat.card_eq_fintype_card] using Set.ncard_le_card A
    omega
  refine le_antisymm ?_ ?_
  · have hle_all : ∀ d ∈ S, d ≤ (Fintype.card V : ℤ) - (gamma 2 G i j : ℤ) := by
      rintro d ⟨A, hA, rfl⟩
      have hb := isPTightCover_two_of_isPAdmissible hij hA
      have hAd := hA
      rw [isPAdmissible_def] at hAd
      have hgam : (gamma 2 G i j : ℤ) ≤
          ((∑ v : V, if v ∈ A then 0 else if v ∈ G.setNeighborSet A then 2 else 1 : ℕ) : ℤ) :=
        Int.ofNat_le.mpr (gamma_le_of_isPTightCover hb)
      rw [sum_cover_of_isIndepSet hAd.1] at hgam
      omega
    have hsup := csSup_le hS_ne hle_all
    dsimp only [S] at hsup
    omega
  · obtain ⟨b, hb, hbsum⟩ := exists_isPTightCover_sum_eq_gamma (G := G) hij.ne 2
    let A : Set V := {v : V | b v = 0}
    have hA : IsPAdmissible G i j A := isPAdmissible_of_isPTightCover_two hb
    have hAd := hA
    rw [isPAdmissible_def] at hAd
    have hmem : (A.ncard : ℤ) - ((G.setNeighborSet A).ncard : ℤ) ∈ S := ⟨A, hA, rfl⟩
    have hle_sup : (A.ncard : ℤ) - ((G.setNeighborSet A).ncard : ℤ) ≤ sSup S :=
      le_csSup hS_bdd hmem
    dsimp only [S] at hle_sup
    have hb_cov := isTCover_iff.mp (isPTightCover_iff.mp hb).1
    have hpt : ∀ v : V,
        (if v ∈ A then 0 else if v ∈ G.setNeighborSet A then 2 else 1) ≤ b v := by
      intro v
      by_cases hvA : v ∈ A
      · rw [ite_eq_left hvA]
        exact Nat.zero_le _
      · by_cases hvN : v ∈ G.setNeighborSet A
        · rw [SimpleGraph.mem_setNeighborSet] at hvN
          obtain ⟨u, huA, huv⟩ := hvN
          have hbu : b u = 0 := huA
          have h2 := hb_cov huv
          rw [ite_eq_right hvA, ite_eq_left ((SimpleGraph.mem_setNeighborSet G A v).mpr
            ⟨u, huA, huv⟩)]
          omega
        · have hv0 : b v ≠ 0 := hvA
          rw [ite_eq_right hvA, ite_eq_right hvN]
          omega
    have hsum_le :
        (∑ v : V, if v ∈ A then 0 else if v ∈ G.setNeighborSet A then 2 else 1) ≤
          gamma 2 G i j := by
      rw [← hbsum]
      exact Finset.sum_le_sum fun v _ ↦ hpt v
    have hsum_int :
        (Fintype.card V : ℤ) - ((A.ncard : ℤ) - ((G.setNeighborSet A).ncard : ℤ)) ≤
          (gamma 2 G i j : ℤ) := by
      rw [← sum_cover_of_isIndepSet hAd.1]
      exact Int.ofNat_le.mpr hsum_le
    omega

end GammaTwo

end Papers.arxiv_2608_15268

end
