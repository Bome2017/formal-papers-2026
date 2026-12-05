module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel-Alejandro Reyes Jiménez, "A
   Fibonacci theorem for Collatz trajectories via modular graph structure", arXiv:2606.02621,
   https://arxiv.org/abs/2606.02621. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_02621.ModularPaths
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Forced Descent, Vertex Indispensability, Flow Conservation, and Quantitative Cycle Bounds

This module formalizes the remaining structural results of Section 4 of the paper:
1. Alternating structure of paths in $\mathcal{H}_5 = G'[\{1, 2, 4\}]$ and forced descent when
   avoiding $\{4, 5\}$.
2. Indispensability of vertex $2$ in every positive cycle of $T$
   (`\label{thm:indispensabilidad}(ii)` and `\label{cor:visits-v2}`).
3. Flow conservation and exact vertex-count identities in the effective subgraph $G'$.
4. Quantitative lower bound $n_2 > \frac{m(1 - \log_3 2)}{2} \approx 0.1845\,m > 0.18\,m$ on
   visits to vertex $2$ along any positive cycle.

Every declaration in this module is proved under standard Lean axioms (zero `sorry`, zero
custom axioms).

## Main declarations

- `avoidsModularVertex`, `avoidsModularVertex_iff`,
  `effectiveGraph_walk_avoiding_five_alternating`,
  `modularLevel_two_eq_two_of_odd_of_avoids_five`,
  `modularLevel_eq_two_iff_even_of_avoids_five`,
  `modularLevel_eq_one_or_four_of_odd_of_avoids_five`,
  `effectiveGraph_walk_avoiding_four_five_alternating`,
  `effectiveGraph_closed_walk_avoiding_four_five`,
  `positive_iterate_eq_self_avoiding_four_five`,
  `positive_iterate_eq_self_odd_avoiding_four_five`:
  alternating $\{2\} \leftrightarrow \{1, 4\}$ structure in $\mathcal{H}_5$ and forced even-length
  $1 \leftrightarrow 2$ alternation when avoiding $\{4, 5\}$.
- `effectiveGraph_closed_walk_avoiding_two_eq_five`,
  `odd_and_lt_collatzInt_of_zmod_six_eq_five`,
  `lt_iterate_collatzInt_of_all_zmod_six_eq_five`,
  `modularLevel_mem_effectiveVertexSet_of_pos_iterate_eq_self`,
  `exists_modularLevel_eq_two_of_pos_iterate_eq_self`,
  `exists_modularLevel_eq_two_of_isPositiveCollatzCycle`,
  `not_all_modularLevel_mem_one_four_five_of_pos_iterate_eq_self`:
  confinement of positive cycles to $G'$ and indispensability of vertex $2$.
- `cycleVertexCount`, `cycleVertexCount_sum_eq_length`, `cycleVertexCount_two_eq_add`,
  `two_mul_cycleVertexCount_two_add_five_eq`, `hammingWeight_eq_cycleVertexCount_one_add_five`,
  `sub_hammingWeight_eq_cycleVertexCount_one_add_two_mul_four`,
  `cycleVertexCount_five_eq_sub`, `two_mul_cycleVertexCount_four_eq`,
  `two_mul_cycleVertexCount_two_eq`, `cycleVertexCount_four_rat_eq`,
  `cycleVertexCount_two_rat_eq`:
  flow conservation $n_2 = n_1 + n_4$ and determination of $(n_1, n_2, n_4, n_5)$ from
  $(m, s, n_1)$.
- `mul_one_sub_logb_div_two_lt_cycleVertexCount_two`,
  `numerical_lower_bound_cycleVertexCount_two`,
  `eighteen_percent_lower_bound_cycleVertexCount_two`:
  logarithmic and numerical $> 18.45\% > 18\%$ lower bounds on visits to vertex $2$.

## Source correspondence

- `sec4_block_structure.tex`:
  - `\label{cor:descent-forced-v5}`: `avoidsModularVertex`,
    `effectiveGraph_walk_avoiding_five_alternating`,
    `modularLevel_eq_two_iff_even_of_avoids_five`,
    `modularLevel_eq_one_or_four_of_odd_of_avoids_five`,
    `effectiveGraph_closed_walk_avoiding_four_five`,
    `positive_iterate_eq_self_avoiding_four_five`,
    `positive_iterate_eq_self_odd_avoiding_four_five`.
  - `\label{thm:indispensabilidad}(ii)` and `\label{cor:visits-v2}`:
    `effectiveGraph_closed_walk_avoiding_two_eq_five`,
    `odd_and_lt_collatzInt_of_zmod_six_eq_five`,
    `modularLevel_mem_effectiveVertexSet_of_pos_iterate_eq_self`,
    `exists_modularLevel_eq_two_of_pos_iterate_eq_self`,
    `exists_modularLevel_eq_two_of_isPositiveCollatzCycle`,
    `not_all_modularLevel_mem_one_four_five_of_pos_iterate_eq_self`.
  - `\label{prop:flow-conservation}`: `cycleVertexCount`, `cycleVertexCount_sum_eq_length`,
    `cycleVertexCount_two_eq_add`, `two_mul_cycleVertexCount_two_add_five_eq`,
    `hammingWeight_eq_cycleVertexCount_one_add_five`,
    `sub_hammingWeight_eq_cycleVertexCount_one_add_two_mul_four`,
    `cycleVertexCount_five_eq_sub`, `two_mul_cycleVertexCount_four_eq`,
    `two_mul_cycleVertexCount_two_eq`, `cycleVertexCount_four_rat_eq`,
    `cycleVertexCount_two_rat_eq`.
  - `\label{cor:quantitative}`: `mul_one_sub_logb_div_two_lt_cycleVertexCount_two`,
    `numerical_lower_bound_cycleVertexCount_two`,
    `eighteen_percent_lower_bound_cycleVertexCount_two`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2606_02621

/-! ### 1. Alternating Structure in $\mathcal{H}_5$ and Forced Descent Avoiding $\{4, 5\}$ -/

/-- Predicate stating that levels `2 ≤ i ≤ m` of the trajectory of `n` avoid residue `v`. -/
def avoidsModularVertex (v : ZMod 6) (m : ℕ) (n : ℤ) : Prop :=
  ∀ i : ℕ, 2 ≤ i → i ≤ m → modularLevel n i ≠ v

/-- Definitional equality for `avoidsModularVertex`. -/
lemma avoidsModularVertex_def (v : ZMod 6) (m : ℕ) (n : ℤ) :
    avoidsModularVertex v m n = (∀ i : ℕ, 2 ≤ i → i ≤ m → modularLevel n i ≠ v) :=
  rfl

/-- Unfolding characterization of `avoidsModularVertex`. -/
@[simp, grind =]
theorem avoidsModularVertex_iff (v : ZMod 6) (m : ℕ) (n : ℤ) :
    avoidsModularVertex v m n ↔ ∀ i : ℕ, 2 ≤ i → i ≤ m → modularLevel n i ≠ v :=
  Iff.rfl

private lemma zmod_two_eq_zero_or_one (b : ZMod 2) : b = 0 ∨ b = 1 := by
  fin_cases b <;> [exact Or.inl rfl; exact Or.inr rfl]

private lemma prop_flip_iff {P Q E U V : Prop}
    (hPQ : P ↔ Q) (hQ : Q ↔ (E ↔ U)) (hUV : U ↔ ¬ V) :
    P ↔ (¬ E ↔ V) := by
  by_cases hE : E <;> by_cases hV : V <;> simp_all

private lemma effectiveWalk_endpoints_and_step {u v : effectiveVertexSet}
    (p : TauCeti.ArrowWalk effectiveGraph.AdjHom u v) :
    (∃ h0 : 0 < p.vertices.length, p.vertices[0]'h0 = u) ∧
      (∃ hlast : p.length < p.vertices.length, p.vertices[p.length]'hlast = v) ∧
      ∀ (j : ℕ) (hj : j + 1 < p.vertices.length),
        effectiveGraph.Adj p.vertices[j] p.vertices[j + 1] := by
  have hne : p.vertices ≠ [] := @Quiver.Path.vertices_ne_nil _ ⟨effectiveGraph.AdjHom⟩ _ _ p
  have hlen : p.vertices.length = p.length + 1 :=
    @Quiver.Path.vertices_length _ ⟨effectiveGraph.AdjHom⟩ _ _ p
  have hhead : p.vertices.head? = some u :=
    @Quiver.Path.vertices_head? _ ⟨effectiveGraph.AdjHom⟩ _ _ p
  have hlast := p.vertices_getLast?
  rw [List.getLast?_eq_some_getLast hne, Option.some.injEq, List.getLast_eq_getElem] at hlast
  refine ⟨⟨List.length_pos_of_ne_nil hne, ?_⟩, ⟨by omega, by simpa [hlen] using hlast⟩,
    List.isChain_iff_getElem.mp (effectiveGraph.isChain_vertices p)⟩
  rw [List.head?_eq_some_iff] at hhead; rcases hhead with ⟨tl, hverts⟩; simp [hverts]

private lemma effectiveGraph_adj_avoiding_five_iff {a b : effectiveVertexSet}
    (hab : effectiveGraph.Adj a b) (ha5 : a.1 ≠ 5) (hb5 : b.1 ≠ 5) :
    (a.1 = 2 ↔ (b.1 = 1 ∨ b.1 = 4)) ∧ ((a.1 = 1 ∨ a.1 = 4) ↔ b.1 = 2) := by
  rw [effectiveGraph_adj] at hab
  rcases (mem_effectiveVertexSet_iff a.1).mp a.2 with ha | ha | ha | ha <;>
    rcases (mem_effectiveVertexSet_iff b.1).mp b.2 with hb | hb | hb | hb <;>
    simp only [ha, hb] at hab ha5 hb5 ⊢ <;> revert hab ha5 hb5 <;> decide

private lemma effectiveGraph_adj_avoiding_four_five_iff {a b : effectiveVertexSet}
    (hab : effectiveGraph.Adj a b) (ha4 : a.1 ≠ 4) (ha5 : a.1 ≠ 5)
    (hb4 : b.1 ≠ 4) (hb5 : b.1 ≠ 5) :
    (b.1 = 1 ↔ a.1 = 2) ∧ (b.1 = 2 ↔ a.1 = 1) ∧
      (a.1 = 1 ∨ a.1 = 2) ∧ (b.1 = 1 ∨ b.1 = 2) := by
  rw [effectiveGraph_adj] at hab
  rcases (mem_effectiveVertexSet_iff a.1).mp a.2 with ha | ha | ha | ha <;>
    rcases (mem_effectiveVertexSet_iff b.1).mp b.2 with hb | hb | hb | hb <;>
    simp only [ha, hb] at hab ha4 ha5 hb4 hb5 ⊢ <;>
    first
    | exact False.elim (by revert hab; decide)
    | exact False.elim (by revert ha4; decide)
    | exact False.elim (by revert ha5; decide)
    | exact False.elim (by revert hb4; decide)
    | exact False.elim (by revert hb5; decide)
    | simp only [or_true, true_or, and_self, and_true, true_and]; decide

/-- Every walk in `effectiveGraph` avoiding vertex `5` alternates between `{2}` and `{1, 4}`. -/
theorem effectiveGraph_walk_avoiding_five_alternating {u v : effectiveVertexSet}
    (p : TauCeti.ArrowWalk effectiveGraph.AdjHom u v) (hav5 : ∀ w ∈ p.vertices, w.1 ≠ 5) :
    ∀ (j : ℕ) (hj : j < p.vertices.length),
      (p.vertices[j].1 = 2 ↔ (Even j ↔ u.1 = 2)) ∧
        ((p.vertices[j].1 = 1 ∨ p.vertices[j].1 = 4) ↔ (Even j ↔ u.1 = 1 ∨ u.1 = 4)) := by
  obtain ⟨⟨_, hv0⟩, _, hstep⟩ := effectiveWalk_endpoints_and_step p
  have hu5 : u.1 ≠ 5 := hav5 u (@Quiver.Path.start_mem_vertices _ ⟨effectiveGraph.AdjHom⟩ _ _ p)
  have hu_xor14 : (u.1 = 1 ∨ u.1 = 4) ↔ ¬ u.1 = 2 := by
    rcases (mem_effectiveVertexSet_iff u.1).mp u.2 with h1 | h2 | h4 | h5 <;>
      [rw [h1]; rw [h2]; rw [h4]; exact False.elim (hu5 h5)] <;> decide
  have hu_xor2 : u.1 = 2 ↔ ¬ (u.1 = 1 ∨ u.1 = 4) := by rw [hu_xor14, not_not]
  intro j
  induction j with
  | zero => intro hj; simp [hv0]
  | succ j ih =>
    intro hj
    obtain ⟨ih2, ih14⟩ := ih (by omega)
    obtain ⟨h2_iff, h14_iff⟩ := effectiveGraph_adj_avoiding_five_iff (hstep j hj)
      (hav5 _ (List.getElem_mem _)) (hav5 _ (List.getElem_mem _))
    have hev : Even (j + 1) ↔ ¬ Even j := Nat.even_add_one
    exact ⟨by rw [hev]; exact prop_flip_iff h14_iff.symm ih14 hu_xor14,
      by rw [hev]; exact prop_flip_iff h2_iff.symm ih2 hu_xor2⟩

/-- For an odd integer `n` avoiding `5` on `2 ≤ i ≤ m` (`m ≥ 2`), the second modular level is `2`.
-/
theorem modularLevel_two_eq_two_of_odd_of_avoids_five {m : ℕ} (hm : 2 ≤ m) {n : ℤ}
    (hn : Odd n) (hav5 : avoidsModularVertex 5 m n) :
    modularLevel n 2 = 2 :=
  (modularLevel_two_of_odd hn).resolve_right (hav5 2 (le_refl 2) hm)

/-- Alternating characterization in $\mathcal{H}_5$: for odd `n` avoiding `5` on `2 ≤ i ≤ m`,
`modularLevel n i = 2` iff `i` is even. -/
theorem modularLevel_eq_two_iff_even_of_avoids_five {m : ℕ} (hm : 2 ≤ m) {n : ℤ}
    (hn : Odd n) (hav5 : avoidsModularVertex 5 m n) {i : ℕ} (hi2 : 2 ≤ i) (him : i ≤ m) :
    modularLevel n i = 2 ↔ Even i := by
  induction i, hi2 using Nat.le_induction with
  | base => simp [modularLevel_two_eq_two_of_odd_of_avoids_five hm hn hav5]
  | succ k hk ih =>
    have ih' := ih (by omega)
    have hadj : effectiveGraph.Adj
        ⟨modularLevel n k, modularLevel_mem_effectiveVertexSet_of_odd hn hk⟩
        ⟨modularLevel n (k + 1), modularLevel_mem_effectiveVertexSet_of_odd hn (by omega)⟩ := by
      rw [effectiveGraph_adj]; exact modularGraph_adj_modularLevel (by omega)
    obtain ⟨h2_iff, h14_iff⟩ := effectiveGraph_adj_avoiding_five_iff hadj
      (hav5 k hk (by omega)) (hav5 (k + 1) (by omega) him)
    dsimp only at h2_iff h14_iff
    have hev : Even (k + 1) ↔ ¬ Even k := Nat.even_add_one
    rcases (mem_effectiveVertexSet_iff (modularLevel n k)).mp
        (modularLevel_mem_effectiveVertexSet_of_odd hn hk) with hk1 | hk2 | hk4 | hk5
    · have hne2 : modularLevel n k ≠ 2 := by rw [hk1]; decide
      simp [h14_iff.mp (Or.inl hk1), hev.mpr (mt ih'.mpr hne2)]
    · have hsucc_ne2 : modularLevel n (k + 1) ≠ 2 := by
        rcases h2_iff.mp hk2 with h1 | h4 <;> [rw [h1]; rw [h4]] <;> decide
      simp [hsucc_ne2, hev, ih'.mp hk2]
    · have hne2 : modularLevel n k ≠ 2 := by rw [hk4]; decide
      simp [h14_iff.mp (Or.inr hk4), hev.mpr (mt ih'.mpr hne2)]
    · exact False.elim (hav5 k hk (by omega) hk5)

/-- Alternating characterization in $\mathcal{H}_5$ at odd indices: for odd `n` avoiding `5` on
`2 ≤ i ≤ m`, every odd level `3 ≤ i ≤ m` lies in `{1, 4}`. -/
theorem modularLevel_eq_one_or_four_of_odd_of_avoids_five {m : ℕ} (hm : 2 ≤ m) {n : ℤ}
    (hn : Odd n) (hav5 : avoidsModularVertex 5 m n) {i : ℕ} (hi3 : 3 ≤ i) (him : i ≤ m)
    (hodd : Odd i) :
    modularLevel n i = 1 ∨ modularLevel n i = 4 := by
  have hne2 : modularLevel n i ≠ 2 := by
    rw [ne_eq, modularLevel_eq_two_iff_even_of_avoids_five hm hn hav5 (by omega) him]
    exact Nat.not_even_iff_odd.mpr hodd
  rcases (mem_effectiveVertexSet_iff (modularLevel n i)).mp
      (modularLevel_mem_effectiveVertexSet_of_odd hn (by omega)) with h1 | h2 | h4 | h5
  · exact Or.inl h1
  · exact False.elim (hne2 h2)
  · exact Or.inr h4
  · exact False.elim (hav5 i (by omega) him h5)

/-- Every walk in `effectiveGraph` avoiding `{4, 5}` stays in `{1, 2}` and alternates between
`1` and `2`. -/
theorem effectiveGraph_walk_avoiding_four_five_alternating {u v : effectiveVertexSet}
    (p : TauCeti.ArrowWalk effectiveGraph.AdjHom u v)
    (hav : ∀ w ∈ p.vertices, w.1 ≠ 4 ∧ w.1 ≠ 5) :
    (u.1 = 1 ∨ u.1 = 2) ∧
      ∀ (j : ℕ) (hj : j < p.vertices.length),
        (p.vertices[j].1 = 1 ↔ (Even j ↔ u.1 = 1)) ∧
          (p.vertices[j].1 = 2 ↔ (Even j ↔ u.1 = 2)) := by
  obtain ⟨⟨_, hv0⟩, _, hstep⟩ := effectiveWalk_endpoints_and_step p
  have hu12 : u.1 = 1 ∨ u.1 = 2 := by
    obtain ⟨hu4, hu5⟩ := hav u (@Quiver.Path.start_mem_vertices _ ⟨effectiveGraph.AdjHom⟩ _ _ p)
    rcases (mem_effectiveVertexSet_iff u.1).mp u.2 with h1 | h2 | h4 | h5 <;>
      [exact Or.inl h1; exact Or.inr h2; exact False.elim (hu4 h4); exact False.elim (hu5 h5)]
  have hu_xor1 : u.1 = 1 ↔ ¬ u.1 = 2 := by
    rcases hu12 with hu1 | hu2 <;> [rw [hu1]; rw [hu2]] <;> decide
  have hu_xor2 : u.1 = 2 ↔ ¬ u.1 = 1 := by rw [hu_xor1, not_not]
  refine ⟨hu12, fun j ↦ ?_⟩
  induction j with
  | zero => intro hj; simp [hv0]
  | succ j ih =>
    intro hj
    obtain ⟨ih1, ih2⟩ := ih (by omega)
    obtain ⟨ha4, ha5⟩ := hav _ (List.getElem_mem _)
    obtain ⟨hb4, hb5⟩ := hav _ (List.getElem_mem _)
    obtain ⟨hb1_iff, hb2_iff, _, _⟩ :=
      effectiveGraph_adj_avoiding_four_five_iff (hstep j hj) ha4 ha5 hb4 hb5
    have hev : Even (j + 1) ↔ ¬ Even j := Nat.even_add_one
    exact ⟨by rw [hev]; exact prop_flip_iff hb1_iff ih2 hu_xor2,
      by rw [hev]; exact prop_flip_iff hb2_iff ih1 hu_xor1⟩

/-- Any closed walk in `effectiveGraph` avoiding `{4, 5}` has even length and alternates between
`1` and `2`. -/
theorem effectiveGraph_closed_walk_avoiding_four_five {u : effectiveVertexSet}
    (p : TauCeti.ArrowWalk effectiveGraph.AdjHom u u)
    (hav : ∀ w ∈ p.vertices, w.1 ≠ 4 ∧ w.1 ≠ 5) :
    Even p.length ∧ (u.1 = 1 ∨ u.1 = 2) ∧
      ∀ (j : ℕ) (hj : j < p.vertices.length),
        (p.vertices[j].1 = 1 ↔ (Even j ↔ u.1 = 1)) ∧
          (p.vertices[j].1 = 2 ↔ (Even j ↔ u.1 = 2)) := by
  obtain ⟨hu12, halt⟩ := effectiveGraph_walk_avoiding_four_five_alternating p hav
  obtain ⟨_, ⟨hlast, hvlast⟩, _⟩ := effectiveWalk_endpoints_and_step p
  obtain ⟨h1_end, _⟩ := halt p.length hlast
  rw [hvlast] at h1_end
  have hev_len : Even p.length := by
    rcases hu12 with hu1 | hu2
    · exact (h1_end.mp hu1).mpr hu1
    · have hne1 : u.1 ≠ 1 := by rw [hu2]; decide
      by_contra hodd; exact hne1 (h1_end.mpr (by tauto))
  exact ⟨hev_len, hu12, halt⟩

/-! ### 2. Confinement of Positive Cycles to $G'$ and Indispensability of Vertex $2$ -/

private lemma effectiveGraph_adj_snd_eq_five_of_ne_two {a b : effectiveVertexSet}
    (hab : effectiveGraph.Adj a b) (ha2 : a.1 ≠ 2) (hb2 : b.1 ≠ 2) :
    b.1 = 5 := by
  rw [effectiveGraph_adj] at hab
  rcases (mem_effectiveVertexSet_iff a.1).mp a.2 with ha | ha | ha | ha <;>
    rcases (mem_effectiveVertexSet_iff b.1).mp b.2 with hb | hb | hb | hb <;>
    simp only [ha, hb] at hab ha2 hb2 ⊢ <;> revert hab ha2 hb2 <;> decide

private lemma effectiveGraph_closed_walk_avoiding_two_eq_five_aux {u w : effectiveVertexSet}
    (huw : u = w) (p : TauCeti.ArrowWalk effectiveGraph.AdjHom u w) (hp : 1 ≤ p.length)
    (hav2 : ∀ w' ∈ p.vertices, w'.1 ≠ 2) :
    u.1 = 5 ∧ ∀ w' ∈ p.vertices, w'.1 = 5 := by
  subst huw
  obtain ⟨⟨_, hv0⟩, ⟨hlast, hvlast⟩, hstep⟩ := effectiveWalk_endpoints_and_step p
  have hpos_five : ∀ (j : ℕ) (hj1 : 1 ≤ j) (hj : j < p.vertices.length), p.vertices[j].1 = 5 := by
    intro j hj1 hj
    have hadj : effectiveGraph.Adj p.vertices[j - 1] p.vertices[j] := by
      have hidx : j - 1 + 1 = j := by omega
      simpa [hidx] using hstep (j - 1) (by omega)
    exact effectiveGraph_adj_snd_eq_five_of_ne_two hadj
      (hav2 _ (List.getElem_mem _)) (hav2 _ (List.getElem_mem _))
  have hu5 : u.1 = 5 := by rw [← hvlast]; exact hpos_five p.length hp hlast
  refine ⟨hu5, fun w hw ↦ ?_⟩
  rw [List.mem_iff_getElem] at hw; rcases hw with ⟨j, hj, rfl⟩
  rcases Nat.eq_zero_or_pos j with rfl | hj1
  · rw [hv0]; exact hu5
  · exact hpos_five j hj1 hj

/-- Any positive-length closed walk in `effectiveGraph` avoiding vertex `2` stays exclusively at
vertex `5`. -/
theorem effectiveGraph_closed_walk_avoiding_two_eq_five {u : effectiveVertexSet}
    (p : TauCeti.ArrowWalk effectiveGraph.AdjHom u u) (hp : 1 ≤ p.length)
    (hav2 : ∀ w ∈ p.vertices, w.1 ≠ 2) :
    u.1 = 5 ∧ ∀ w ∈ p.vertices, w.1 = 5 :=
  effectiveGraph_closed_walk_avoiding_two_eq_five_aux rfl p hp hav2

/-- A positive integer congruent to `5` modulo `6` is odd and strictly increases under
`collatzInt`. -/
theorem odd_and_lt_collatzInt_of_zmod_six_eq_five {n : ℤ} (hn : 0 < n) (h5 : (n : ZMod 6) = 5) :
    Odd n ∧ collatzInt n = (3 * n + 1) / 2 ∧ n < collatzInt n := by
  have hodd : Odd n := by
    have hpar : (n : ZMod 2) = 1 := by
      rw [← modSixParity_intCast, h5,
        show (5 : ZMod 6) = ((5 : ℕ) : ZMod 6) by rfl, modSixParity_natCast]; decide
    rcases Int.even_or_odd n with ⟨k, rfl⟩ | hodd
    · rw [show k + k = 2 * k by ring] at hpar; push_cast at hpar
      rw [show (2 : ZMod 2) = 0 from by decide, zero_mul] at hpar
      exact False.elim (by revert hpar; decide)
    · exact hodd
  have h2mul : 2 * collatzInt n = 3 * n + 1 := two_mul_collatzInt_of_odd hodd
  exact ⟨hodd, collatzInt_of_odd hodd, by omega⟩

/-- If `n > 0` and the first `k ≥ 1` iterates `n, T(n), ..., T^{k-1}(n)` are all congruent to `5`
modulo `6`, then `n < T^k(n)`. -/
theorem lt_iterate_collatzInt_of_all_zmod_six_eq_five {k : ℕ} (hk : 1 ≤ k) {n : ℤ}
    (hn : 0 < n) (hall5 : ∀ j : ℕ, j < k → (collatzInt^[j] n : ZMod 6) = 5) :
    n < collatzInt^[k] n := by
  induction k, hk using Nat.le_induction with
  | base =>
    rw [Function.iterate_one]
    exact (odd_and_lt_collatzInt_of_zmod_six_eq_five hn (hall5 0 (by omega))).2.2
  | succ r hr ih =>
    have hlt_r : n < collatzInt^[r] n := ih (fun j hj ↦ hall5 j (by omega))
    have hstep : collatzInt^[r] n < collatzInt (collatzInt^[r] n) :=
      (odd_and_lt_collatzInt_of_zmod_six_eq_five (by omega) (hall5 r (by omega))).2.2
    rw [Function.iterate_succ_apply']; omega

private lemma iterate_collatzInt_add_mul_eq {m : ℕ} {n : ℤ} (hcyc : collatzInt^[m] n = n)
    (a q : ℕ) :
    collatzInt^[a + q * m] n = collatzInt^[a] n := by
  induction q with
  | zero => simp
  | succ q ih =>
    have hidx : a + (q + 1) * m = m + (a + q * m) := by ring
    rw [hidx, Function.iterate_add_apply, ih, ← Function.iterate_add_apply, Nat.add_comm m a,
      Function.iterate_add_apply, hcyc]

/-- Every positive fixed point `T^m(n) = n` (`m ≥ 1`, `n > 0`) lies entirely in the effective
vertex set `{1, 2, 4, 5}` at every level `i ≥ 1`. -/
theorem modularLevel_mem_effectiveVertexSet_of_pos_iterate_eq_self {m : ℕ} {n : ℤ}
    (hm : 1 ≤ m) (hn : 0 < n) (hcyc : collatzInt^[m] n = n) {i : ℕ} (hi : 1 ≤ i) :
    modularLevel n i ∈ effectiveVertexSet := by
  obtain ⟨hs_pos, _⟩ := hammingWeight_pos_of_iterate_eq_self_of_pos hm hn hcyc
  have hex_odd : ∃ j₀ : Fin m, (binaryEncoding m n j₀).val ≠ 0 := by
    by_contra hnot; push Not at hnot
    have hs0 : hammingWeight (binaryEncoding m n) = 0 := by
      rw [hammingWeight_def]; exact Finset.sum_eq_zero fun j _ ↦ hnot j
    omega
  obtain ⟨j₀, hj₀⟩ := hex_odd
  have hodd_j₀ : Odd (collatzInt^[j₀.1] n) := by
    have hbit : (collatzInt^[j₀.1] n : ZMod 2) = 1 := by
      rcases zmod_two_eq_zero_or_one (collatzInt^[j₀.1] n : ZMod 2) with h0 | h1
      · exact False.elim (hj₀ (by rw [binaryEncoding_apply, collatzParityBit_def, h0]; rfl))
      · exact h1
    rcases Int.even_or_odd (collatzInt^[j₀.1] n) with ⟨k, hk⟩ | hodd
    · rw [hk, show k + k = 2 * k by ring] at hbit; push_cast at hbit
      rw [show (2 : ZMod 2) = 0 from by decide, zero_mul] at hbit
      exact False.elim (by revert hbit; decide)
    · exact hodd
  have hle_idx : j₀.1 + 1 ≤ (i - 1) + (j₀.1 + 2) * m := by
    have h1_le_i : 1 ≤ i := hi
    have hm1 : 1 ≤ (j₀.1 + 2) * m := Nat.mul_pos (by omega) hm
    nlinarith [j₀.2, h1_le_i]
  let r : ℕ := ((i - 1) + (j₀.1 + 2) * m - j₀.1) + 1
  have hidx_eq : j₀.1 + (r - 1) = (i - 1) + (j₀.1 + 2) * m := by omega
  have hlev_eq : modularLevel n i = modularLevel (collatzInt^[j₀.1] n) r := by
    rw [modularLevel_def, modularLevel_def, ← Function.iterate_add_apply,
      Nat.add_comm (r - 1) j₀.1, hidx_eq, iterate_collatzInt_add_mul_eq hcyc]
  rw [hlev_eq]
  exact modularLevel_mem_effectiveVertexSet_of_odd hodd_j₀ (by omega)

/-- Indispensability of vertex $2$ (`\label{thm:indispensabilidad}(ii)` and
`\label{cor:visits-v2}`): every positive fixed point `T^m(n) = n` (`m ≥ 1`, `n > 0`) visits
vertex `2` in its modular projection. -/
theorem exists_modularLevel_eq_two_of_pos_iterate_eq_self {m : ℕ} {n : ℤ}
    (hm : 1 ≤ m) (hn : 0 < n) (hcyc : collatzInt^[m] n = n) :
    ∃ i : ℕ, 1 ≤ i ∧ i ≤ m ∧ modularLevel n i = 2 := by
  by_contra hnot; push Not at hnot
  let v : Fin (m + 1) → effectiveVertexSet := fun j ↦
    ⟨modularLevel n (j.1 + 1),
      modularLevel_mem_effectiveVertexSet_of_pos_iterate_eq_self hm hn hcyc (by omega)⟩
  have hv_adj : ∀ j : Fin m, effectiveGraph.Adj (v j.castSucc) (v j.succ) := by
    intro j; rw [effectiveGraph_adj]
    simpa [v, Fin.val_castSucc, Fin.val_succ] using
      modularGraph_adj_modularLevel (n := n) (i := j.1 + 1) (by omega)
  have hv_end : v 0 = v (Fin.last m) := by
    ext; change modularLevel n 1 = modularLevel n (m + 1)
    rw [modularLevel_one, modularLevel_add_one, hcyc]
  let p := effectiveArrowWalkOfVertexChain m v hv_adj
  have hp_len : p.length = m := length_effectiveArrowWalkOfVertexChain m v hv_adj
  have hp_verts : p.vertices = List.ofFn v := vertices_effectiveArrowWalkOfVertexChain m v hv_adj
  have hav2 : ∀ w ∈ p.vertices, w.1 ≠ 2 := by
    intro w hw; rw [hp_verts, List.mem_ofFn] at hw; rcases hw with ⟨j, rfl⟩
    by_cases hjm : j.1 < m
    · exact hnot (j.1 + 1) (by omega) (by omega)
    · have hj_last : j = Fin.last m := Fin.ext (by simp; omega)
      rw [hj_last, ← hv_end]; exact hnot 1 (le_refl 1) hm
  obtain ⟨_, hall_verts⟩ :=
    effectiveGraph_closed_walk_avoiding_two_eq_five_aux hv_end p (by omega) hav2
  have hall5 : ∀ j : ℕ, j < m → (collatzInt^[j] n : ZMod 6) = 5 := by
    intro j hj
    have hmem : v ⟨j, by omega⟩ ∈ p.vertices := by
      rw [hp_verts, List.mem_ofFn]; exact ⟨⟨j, by omega⟩, rfl⟩
    simpa [v, modularLevel_add_one] using hall_verts _ hmem
  have hgt : n < collatzInt^[m] n := lt_iterate_collatzInt_of_all_zmod_six_eq_five hm hn hall5
  omega

/-- Every positive primitive Collatz cycle visits vertex `2` in its modular projection. -/
theorem exists_modularLevel_eq_two_of_isPositiveCollatzCycle {m : ℕ} {n : ℤ}
    (hcyc : IsPositiveCollatzCycle m n) :
    ∃ i : ℕ, 1 ≤ i ∧ i ≤ m ∧ modularLevel n i = 2 :=
  exists_modularLevel_eq_two_of_pos_iterate_eq_self hcyc.1.1 hcyc.2 hcyc.1.2.1

/-- Equivalently, no positive cycle can have all its modular levels confined to `{1, 4, 5}`. -/
theorem not_all_modularLevel_mem_one_four_five_of_pos_iterate_eq_self {m : ℕ} {n : ℤ}
    (hm : 1 ≤ m) (hn : 0 < n) (hcyc : collatzInt^[m] n = n) :
    ¬ ∀ i : ℕ, 1 ≤ i → i ≤ m →
      modularLevel n i = 1 ∨ modularLevel n i = 4 ∨ modularLevel n i = 5 := by
  intro hall
  obtain ⟨i, hi1, him, hi2⟩ := exists_modularLevel_eq_two_of_pos_iterate_eq_self hm hn hcyc
  rcases hall i hi1 him with h1 | h4 | h5 <;>
    [rw [hi2] at h1; rw [hi2] at h4; rw [hi2] at h5] <;> revert ‹_ = _› <;> decide

/-- Forced $1 \leftrightarrow 2$ alternation for positive cycles avoiding `{4, 5}`: any positive
fixed point avoiding `4` and `5` has even period
`m ≥ 2` and alternates strictly between `1` and `2`. -/
theorem positive_iterate_eq_self_avoiding_four_five {m : ℕ} {n : ℤ}
    (hm : 1 ≤ m) (hn : 0 < n) (hcyc : collatzInt^[m] n = n)
    (hav : ∀ i : ℕ, 1 ≤ i → i ≤ m → modularLevel n i ≠ 5 ∧ modularLevel n i ≠ 4) :
    Even m ∧ 2 ≤ m ∧
      ∀ i : ℕ, 1 ≤ i → i ≤ m →
        (modularLevel n i = 1 ∨ modularLevel n i = 2) ∧
          (modularLevel n i = modularLevel n 1 ↔ Odd i) := by
  have hv12 : ∀ i : ℕ, 1 ≤ i → i ≤ m → modularLevel n i = 1 ∨ modularLevel n i = 2 := by
    intro i hi1 him; obtain ⟨h5, h4⟩ := hav i hi1 him
    rcases (mem_effectiveVertexSet_iff (modularLevel n i)).mp
        (modularLevel_mem_effectiveVertexSet_of_pos_iterate_eq_self hm hn hcyc hi1) with
      h1 | h2 | h4' | h5' <;>
      [exact Or.inl h1; exact Or.inr h2; exact False.elim (h4 h4'); exact False.elim (h5 h5')]
  have hstep_ne : ∀ i : ℕ, 1 ≤ i → i < m → modularLevel n (i + 1) ≠ modularLevel n i := by
    intro i hi1 him
    have hadj : effectiveGraph.Adj
        ⟨modularLevel n i,
          modularLevel_mem_effectiveVertexSet_of_pos_iterate_eq_self hm hn hcyc hi1⟩
        ⟨modularLevel n (i + 1),
          modularLevel_mem_effectiveVertexSet_of_pos_iterate_eq_self hm hn hcyc (by omega)⟩ := by
      rw [effectiveGraph_adj]; exact modularGraph_adj_modularLevel hi1
    obtain ⟨h5a, h4a⟩ := hav i hi1 (by omega)
    obtain ⟨h5b, h4b⟩ := hav (i + 1) (by omega) (by omega)
    obtain ⟨hb1_iff, hb2_iff, _, _⟩ :=
      effectiveGraph_adj_avoiding_four_five_iff hadj h4a h5a h4b h5b
    dsimp only at hb1_iff hb2_iff
    rcases hv12 i hi1 (by omega) with hi_1 | hi_2
    · rw [hi_1, hb2_iff.mpr hi_1]; decide
    · rw [hi_2, hb1_iff.mpr hi_2]; decide
  have halt : ∀ i : ℕ, 1 ≤ i → i ≤ m → (modularLevel n i = modularLevel n 1 ↔ Odd i) := by
    intro i hi1 him
    induction i, hi1 using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      have ih' := ih (by omega)
      have hne := hstep_ne k hk (by omega)
      have hodd_step : Odd (k + 1) ↔ ¬ Odd k := Nat.odd_add_one
      rw [hodd_step]
      rcases hv12 1 (le_refl 1) hm with h1 | h2 <;>
        rcases hv12 k hk (by omega) with hk1 | hk2 <;>
        rcases hv12 (k + 1) (by omega) him with hsk1 | hsk2 <;>
        simp_all only [true_iff, ne_eq, not_true_eq_false] <;>
        exact mt ih'.mpr (by decide)
  have h1_last : modularLevel n m ≠ modularLevel n 1 := by
    have hadj : effectiveGraph.Adj
        ⟨modularLevel n m,
          modularLevel_mem_effectiveVertexSet_of_pos_iterate_eq_self hm hn hcyc hm⟩
        ⟨modularLevel n 1,
          modularLevel_mem_effectiveVertexSet_of_pos_iterate_eq_self hm hn hcyc (le_refl 1)⟩ := by
      rw [effectiveGraph_adj]
      have hstep := modularGraph_adj_modularLevel (n := n) hm
      rwa [modularLevel_add_one, hcyc, ← modularLevel_one] at hstep
    obtain ⟨h5m, h4m⟩ := hav m hm (le_refl m)
    obtain ⟨h51, h41⟩ := hav 1 (le_refl 1) hm
    obtain ⟨hb1_iff, hb2_iff, _, _⟩ :=
      effectiveGraph_adj_avoiding_four_five_iff hadj h4m h5m h41 h51
    dsimp only at hb1_iff hb2_iff
    rcases hv12 m hm (le_refl m) with hm1 | hm2
    · rw [hm1, hb2_iff.mpr hm1]; decide
    · rw [hm2, hb1_iff.mpr hm2]; decide
  have hev_m : Even m :=
    Nat.not_odd_iff_even.mp (mt (halt m hm (le_refl m)).mpr h1_last)
  have hm2 : 2 ≤ m := by rcases hev_m with ⟨k, hk⟩; omega
  exact ⟨hev_m, hm2, fun i hi1 him ↦ ⟨hv12 i hi1 him, halt i hi1 him⟩⟩

/-- Odd-start specialization of `positive_iterate_eq_self_avoiding_four_five`: when `Odd n`,
the levels alternate `1, 2, 1, 2, ...` with `modularLevel n 1 = 1` and `modularLevel n 2 = 2`. -/
theorem positive_iterate_eq_self_odd_avoiding_four_five {m : ℕ} {n : ℤ}
    (hm : 1 ≤ m) (hn : 0 < n) (hodd_n : Odd n) (hcyc : collatzInt^[m] n = n)
    (hav : ∀ i : ℕ, 1 ≤ i → i ≤ m → modularLevel n i ≠ 5 ∧ modularLevel n i ≠ 4) :
    Even m ∧ 2 ≤ m ∧ modularLevel n 1 = 1 ∧ modularLevel n 2 = 2 ∧
      ∀ i : ℕ, 1 ≤ i → i ≤ m →
        (modularLevel n i = 1 ↔ Odd i) ∧ (modularLevel n i = 2 ↔ Even i) := by
  obtain ⟨hev_m, hm2, hall⟩ := positive_iterate_eq_self_avoiding_four_five hm hn hcyc hav
  have h1 : modularLevel n 1 = 1 := by
    rcases (hall 1 (le_refl 1) hm).1 with h1 | h2
    · exact h1
    · have hpar : (n : ZMod 2) = 0 := by
        rw [← modSixParity_intCast, ← modularLevel_one, h2,
          show (2 : ZMod 6) = ((2 : ℕ) : ZMod 6) by rfl, modSixParity_natCast]; decide
      rcases hodd_n with ⟨k, rfl⟩; push_cast at hpar
      rw [show (2 : ZMod 2) = 0 from by decide, zero_mul, zero_add] at hpar
      exact False.elim (by revert hpar; decide)
  have h2 : modularLevel n 2 = 2 := by
    rcases (hall 2 (by omega) hm2).1 with h2_1 | h2_2
    · have hodd2 : Odd 2 := (hall 2 (by omega) hm2).2.mp (h2_1.trans h1.symm)
      exact False.elim (by revert hodd2; decide)
    · exact h2_2
  refine ⟨hev_m, hm2, h1, h2, fun i hi1 him ↦ ?_⟩
  obtain ⟨h12, h1_iff⟩ := hall i hi1 him
  rw [h1] at h1_iff
  refine ⟨h1_iff, ?_⟩
  rw [← Nat.not_odd_iff_even, ← h1_iff]
  rcases h12 with hi_1 | hi_2 <;> [rw [hi_1]; rw [hi_2]] <;> decide

/-! ### 3. Flow Conservation in $G'$ -/

/-- Number of indices `i ∈ {1, ..., m}` at which `modularLevel n i = v` (`n_v` in Proposition
`\label{prop:flow-conservation}`). -/
def cycleVertexCount (m : ℕ) (n : ℤ) (v : ZMod 6) : ℕ :=
  ((Finset.Icc 1 m).filter fun i ↦ modularLevel n i = v).card

/-- Definitional equality for `cycleVertexCount`. -/
lemma cycleVertexCount_def (m : ℕ) (n : ℤ) (v : ZMod 6) :
    cycleVertexCount m n v = ((Finset.Icc 1 m).filter fun i ↦ modularLevel n i = v).card :=
  rfl

/-- Cardinality characterization of `cycleVertexCount`. -/
@[simp, grind =]
theorem cycleVertexCount_eq_card (m : ℕ) (n : ℤ) (v : ZMod 6) :
    cycleVertexCount m n v = ((Finset.Icc 1 m).filter fun i ↦ modularLevel n i = v).card :=
  rfl

/-- Partition of `{1, ..., m}` over the effective vertices `{1, 2, 4, 5}` for any positive
fixed point `T^m(n) = n`: `n_1 + n_2 + n_4 + n_5 = m`. -/
theorem cycleVertexCount_sum_eq_length {m : ℕ} {n : ℤ}
    (hm : 1 ≤ m) (hn : 0 < n) (hcyc : collatzInt^[m] n = n) :
    cycleVertexCount m n 1 + cycleVertexCount m n 2 +
      cycleVertexCount m n 4 + cycleVertexCount m n 5 = m := by
  let S := Finset.Icc 1 m
  let T : Finset (ZMod 6) := {1, 2, 4, 5}
  have hfib := Finset.sum_card_fiberwise_eq_card_filter S T (fun i ↦ modularLevel n i)
  have hsum_T : ∑ v ∈ T, (S.filter fun i ↦ modularLevel n i = v).card =
      cycleVertexCount m n 1 + cycleVertexCount m n 2 +
        cycleVertexCount m n 4 + cycleVertexCount m n 5 := by
    simp only [T]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    simp only [cycleVertexCount_eq_card]; ring
  have hfilt_S : (S.filter fun i ↦ modularLevel n i ∈ T) = S := by
    ext i
    simp only [S, T, Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun h ↦ h.1, fun hi ↦ ⟨hi, (mem_effectiveVertexSet_iff _).mp
      (modularLevel_mem_effectiveVertexSet_of_pos_iterate_eq_self hm hn hcyc hi.1)⟩⟩
  have hcard_S : S.card = m := by simp [S]
  rw [hsum_T, hfilt_S, hcard_S] at hfib; exact hfib

private lemma effectiveGraph_adj_eq_two_iff_eq_one_or_four {a b : effectiveVertexSet}
    (hab : effectiveGraph.Adj a b) :
    a.1 = 2 ↔ (b.1 = 1 ∨ b.1 = 4) := by
  rw [effectiveGraph_adj] at hab
  rcases (mem_effectiveVertexSet_iff a.1).mp a.2 with ha | ha | ha | ha <;>
    rcases (mem_effectiveVertexSet_iff b.1).mp b.2 with hb | hb | hb | hb <;>
    simp only [ha, hb] at hab ⊢ <;> revert hab <;> decide

private lemma card_filter_shift_Icc {m : ℕ} (hm : 1 ≤ m) (P Q : ℕ → Prop)
    [DecidablePred P] [DecidablePred Q]
    (hPQ : ∀ i ∈ Finset.Icc 1 m, P i ↔ Q (if i < m then i + 1 else 1)) :
    ((Finset.Icc 1 m).filter P).card = ((Finset.Icc 1 m).filter Q).card := by
  let σ : ℕ → ℕ := fun i ↦ if i < m then i + 1 else 1
  refine Finset.card_bij (fun i _ ↦ σ i) ?_ ?_ ?_
  · intro i hi; simp only [Finset.mem_filter, Finset.mem_Icc] at hi ⊢
    exact ⟨⟨by dsimp only [σ]; split_ifs <;> omega, by dsimp only [σ]; split_ifs <;> omega⟩,
      (hPQ i (Finset.mem_Icc.mpr hi.1)).mp hi.2⟩
  · intro i₁ hi₁ i₂ hi₂ hσ_eq; simp only [Finset.mem_filter, Finset.mem_Icc] at hi₁ hi₂
    dsimp only [σ] at hσ_eq; split_ifs at hσ_eq <;> omega
  · intro j hj; simp only [Finset.mem_filter, Finset.mem_Icc] at hj
    obtain ⟨⟨hj1, hjm⟩, hjQ⟩ := hj
    by_cases hj_gt : 1 < j
    · refine ⟨j - 1, ?_, by dsimp only [σ]; split_ifs <;> omega⟩
      simp only [Finset.mem_filter, Finset.mem_Icc]
      have hσ_pred : (if j - 1 < m then j - 1 + 1 else 1) = j := by split_ifs <;> omega
      exact ⟨⟨by omega, by omega⟩,
        (hPQ (j - 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).mpr (by rw [hσ_pred]; exact hjQ)⟩
    · have hj_eq : j = 1 := by omega
      subst hj_eq
      refine ⟨m, ?_, by dsimp only [σ]; split_ifs <;> omega⟩
      simp only [Finset.mem_filter, Finset.mem_Icc]
      have hσ_m : (if m < m then m + 1 else 1) = 1 := by split_ifs <;> omega
      exact ⟨⟨hm, le_refl m⟩,
        (hPQ m (Finset.mem_Icc.mpr ⟨hm, le_refl m⟩)).mpr (by rw [hσ_m]; exact hjQ)⟩

/-- Flow conservation in $G'$ (`\label{prop:flow-conservation}(i)`): along any positive cycle,
the number of visits to vertex `2` equals the sum of visits to vertices `1` and `4`
(`n_2 = n_1 + n_4`). -/
theorem cycleVertexCount_two_eq_add {m : ℕ} {n : ℤ}
    (hm : 1 ≤ m) (hn : 0 < n) (hcyc : collatzInt^[m] n = n) :
    cycleVertexCount m n 2 = cycleVertexCount m n 1 + cycleVertexCount m n 4 := by
  classical
  let S := Finset.Icc 1 m
  have hshift := card_filter_shift_Icc hm (fun i ↦ modularLevel n i = 2)
    (fun j ↦ modularLevel n j = 1 ∨ modularLevel n j = 4) (fun i hi ↦ by
      obtain ⟨hi1, him⟩ := Finset.mem_Icc.mp hi
      have hlev : modularLevel n (if i < m then i + 1 else 1) = modularLevel n (i + 1) := by
        split_ifs with hlt
        · rfl
        · have him_eq : i = m := by omega
          subst him_eq; rw [modularLevel_one, modularLevel_add_one, hcyc]
      rw [hlev]
      have hadj : effectiveGraph.Adj
          ⟨modularLevel n i,
            modularLevel_mem_effectiveVertexSet_of_pos_iterate_eq_self hm hn hcyc hi1⟩
          ⟨modularLevel n (i + 1),
            modularLevel_mem_effectiveVertexSet_of_pos_iterate_eq_self hm hn hcyc (by omega)⟩ := by
        rw [effectiveGraph_adj]; exact modularGraph_adj_modularLevel hi1
      exact effectiveGraph_adj_eq_two_iff_eq_one_or_four hadj)
  have hfib := Finset.sum_card_fiberwise_eq_card_filter S ({1, 4} : Finset (ZMod 6))
    (fun j ↦ modularLevel n j)
  rw [Finset.sum_insert (by decide), Finset.sum_singleton] at hfib
  have hmem14 : (S.filter fun j ↦ modularLevel n j ∈ ({1, 4} : Finset (ZMod 6))) =
      (S.filter fun j ↦ modularLevel n j = 1 ∨ modularLevel n j = 4) := by ext j; simp
  rw [cycleVertexCount_eq_card, cycleVertexCount_eq_card, cycleVertexCount_eq_card,
    hshift, ← hmem14, ← hfib]

/-- Flow conservation (`\label{prop:flow-conservation}(ii.a)`): `2 * n_2 + n_5 = m`. -/
theorem two_mul_cycleVertexCount_two_add_five_eq {m : ℕ} {n : ℤ}
    (hm : 1 ≤ m) (hn : 0 < n) (hcyc : collatzInt^[m] n = n) :
    2 * cycleVertexCount m n 2 + cycleVertexCount m n 5 = m := by
  have hsum := cycleVertexCount_sum_eq_length hm hn hcyc
  have hn2 := cycleVertexCount_two_eq_add hm hn hcyc
  omega

/-- Flow conservation (`\label{prop:flow-conservation}(ii.b)`): the Hamming weight `s` of the
binary encoding equals `n_1 + n_5`. -/
theorem hammingWeight_eq_cycleVertexCount_one_add_five {m : ℕ} {n : ℤ}
    (hm : 1 ≤ m) (hn : 0 < n) (hcyc : collatzInt^[m] n = n) :
    hammingWeight (binaryEncoding m n) = cycleVertexCount m n 1 + cycleVertexCount m n 5 := by
  let S := Finset.Icc 1 m
  have hhw_card : hammingWeight (binaryEncoding m n) =
      ((Finset.univ : Finset (Fin m)).filter fun j ↦ binaryEncoding m n j = 1).card := by
    rw [hammingWeight_def, Finset.card_filter]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rcases zmod_two_eq_zero_or_one (binaryEncoding m n j) with h0 | h1 <;>
      [rw [h0]; rw [h1]] <;> rfl
  have hbij : ((Finset.univ : Finset (Fin m)).filter fun j ↦ binaryEncoding m n j = 1).card =
      (S.filter fun i ↦ modularLevel n i = 1 ∨ modularLevel n i = 5).card := by
    refine Finset.card_bij (fun j _ ↦ j.1 + 1) ?_ ?_ ?_
    · intro j hj
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Icc] at hj ⊢
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      have hpar : modSixParity (modularLevel n (j.1 + 1)) = 1 := by
        rw [← modularEncoding_apply_eq_modularLevel, modSixParity_modularEncoding, hj]
      rcases (mem_effectiveVertexSet_iff (modularLevel n (j.1 + 1))).mp
          (modularLevel_mem_effectiveVertexSet_of_pos_iterate_eq_self hm hn hcyc (by omega)) with
        h1 | h2 | h4 | h5
      · exact Or.inl h1
      · rw [h2, show (2 : ZMod 6) = ((2 : ℕ) : ZMod 6) by rfl, modSixParity_natCast] at hpar
        exact False.elim (by revert hpar; decide)
      · rw [h4, show (4 : ZMod 6) = ((4 : ℕ) : ZMod 6) by rfl, modSixParity_natCast] at hpar
        exact False.elim (by revert hpar; decide)
      · exact Or.inr h5
    · intro j₁ _ j₂ _ heq; exact Fin.ext (by omega)
    · intro i hi
      simp only [S, Finset.mem_filter, Finset.mem_Icc, Finset.mem_univ, true_and] at hi ⊢
      obtain ⟨⟨hi1, him⟩, hi15⟩ := hi
      refine ⟨⟨i - 1, by omega⟩, ?_, by dsimp; omega⟩
      have hi_eq : i - 1 + 1 = i := by omega
      rw [← modSixParity_modularEncoding, modularEncoding_apply_eq_modularLevel, hi_eq]
      rcases hi15 with h1 | h5
      · rw [h1, map_one]
      · rw [h5, show (5 : ZMod 6) = ((5 : ℕ) : ZMod 6) by rfl, modSixParity_natCast]; decide
  have hfib := Finset.sum_card_fiberwise_eq_card_filter S ({1, 5} : Finset (ZMod 6))
    (fun i ↦ modularLevel n i)
  rw [Finset.sum_insert (by decide), Finset.sum_singleton] at hfib
  have hmem15 : (S.filter fun i ↦ modularLevel n i ∈ ({1, 5} : Finset (ZMod 6))) =
      (S.filter fun i ↦ modularLevel n i = 1 ∨ modularLevel n i = 5) := by ext i; simp
  rw [hhw_card, hbij, ← hmem15, ← hfib]; rfl

/-- Flow conservation (`\label{prop:flow-conservation}(ii.c)`): `m - s = n_1 + 2 * n_4`. -/
theorem sub_hammingWeight_eq_cycleVertexCount_one_add_two_mul_four {m : ℕ} {n : ℤ}
    (hm : 1 ≤ m) (hn : 0 < n) (hcyc : collatzInt^[m] n = n) :
    m - hammingWeight (binaryEncoding m n) =
      cycleVertexCount m n 1 + 2 * cycleVertexCount m n 4 := by
  have hsum := cycleVertexCount_sum_eq_length hm hn hcyc
  have hn2 := cycleVertexCount_two_eq_add hm hn hcyc
  have hs := hammingWeight_eq_cycleVertexCount_one_add_five hm hn hcyc
  omega

/-- Determination from `(m, s, n_1)` (`\label{prop:flow-conservation}(iii.a)`): `n_5 = s - n_1`. -/
theorem cycleVertexCount_five_eq_sub {m : ℕ} {n : ℤ}
    (hm : 1 ≤ m) (hn : 0 < n) (hcyc : collatzInt^[m] n = n) :
    cycleVertexCount m n 5 = hammingWeight (binaryEncoding m n) - cycleVertexCount m n 1 := by
  have hs := hammingWeight_eq_cycleVertexCount_one_add_five hm hn hcyc
  omega

/-- Determination from `(m, s, n_1)` (`\label{prop:flow-conservation}(iii.b)`, integer form):
`2 * n_4 = m - s - n_1`. -/
theorem two_mul_cycleVertexCount_four_eq {m : ℕ} {n : ℤ}
    (hm : 1 ≤ m) (hn : 0 < n) (hcyc : collatzInt^[m] n = n) :
    2 * cycleVertexCount m n 4 =
      m - hammingWeight (binaryEncoding m n) - cycleVertexCount m n 1 := by
  have hms := sub_hammingWeight_eq_cycleVertexCount_one_add_two_mul_four hm hn hcyc
  omega

/-- Determination from `(m, s, n_1)` (`\label{prop:flow-conservation}(iii.c)`, integer form):
`2 * n_2 = m - s + n_1`. -/
theorem two_mul_cycleVertexCount_two_eq {m : ℕ} {n : ℤ}
    (hm : 1 ≤ m) (hn : 0 < n) (hcyc : collatzInt^[m] n = n) :
    2 * cycleVertexCount m n 2 =
      m - hammingWeight (binaryEncoding m n) + cycleVertexCount m n 1 := by
  have hn2 := cycleVertexCount_two_eq_add hm hn hcyc
  have hms := sub_hammingWeight_eq_cycleVertexCount_one_add_two_mul_four hm hn hcyc
  omega

/-- Rational division form of `\label{prop:flow-conservation}(iii)` for `n_4`:
`n_4 = (m - s - n_1) / 2`. -/
theorem cycleVertexCount_four_rat_eq {m : ℕ} {n : ℤ}
    (hm : 1 ≤ m) (hn : 0 < n) (hcyc : collatzInt^[m] n = n) :
    (cycleVertexCount m n 4 : ℚ) =
      ((m : ℚ) - (hammingWeight (binaryEncoding m n) : ℚ) -
        (cycleVertexCount m n 1 : ℚ)) / 2 := by
  have hms := sub_hammingWeight_eq_cycleVertexCount_one_add_two_mul_four hm hn hcyc
  have hs_le : hammingWeight (binaryEncoding m n) ≤ m := by
    have := hammingWeight_eq_cycleVertexCount_one_add_five hm hn hcyc
    have := cycleVertexCount_sum_eq_length hm hn hcyc
    omega
  have hq : (m : ℚ) - (hammingWeight (binaryEncoding m n) : ℚ) =
      (cycleVertexCount m n 1 : ℚ) + 2 * (cycleVertexCount m n 4 : ℚ) := by exact_mod_cast hms
  linarith

/-- Rational division form of `\label{prop:flow-conservation}(iii)` for `n_2`:
`n_2 = (m - s + n_1) / 2`. -/
theorem cycleVertexCount_two_rat_eq {m : ℕ} {n : ℤ}
    (hm : 1 ≤ m) (hn : 0 < n) (hcyc : collatzInt^[m] n = n) :
    (cycleVertexCount m n 2 : ℚ) =
      ((m : ℚ) - (hammingWeight (binaryEncoding m n) : ℚ) +
        (cycleVertexCount m n 1 : ℚ)) / 2 := by
  have h4 := cycleVertexCount_four_rat_eq hm hn hcyc
  have hn2 : (cycleVertexCount m n 2 : ℚ) =
      (cycleVertexCount m n 1 : ℚ) + (cycleVertexCount m n 4 : ℚ) := by
    exact_mod_cast cycleVertexCount_two_eq_add hm hn hcyc
  linarith

/-! ### 4. Quantitative Lower Bound on Visits to Vertex $2$ -/

private lemma two_pow_eighty_four_lt_three_pow_fifty_three : (2 : ℕ) ^ 84 < 3 ^ 53 := by
  have hchunk : (2 ^ 21) ^ 4 < (3 ^ 13) ^ 4 * 3 := by norm_num
  have h2 : (2 : ℕ) ^ 84 = (2 ^ 21) ^ 4 := by norm_num
  have h3 : (3 : ℕ) ^ 53 = (3 ^ 13) ^ 4 * 3 := by norm_num
  omega

private lemma lt_one_sub_logb_three_two_div_two :
    (1845 / 10000 : ℝ) < (1 - Real.logb 3 2) / 2 := by
  have hpow : ((2 : ℝ) ^ (84 : ℕ)) < (3 : ℝ) ^ (53 : ℕ) := by
    exact_mod_cast two_pow_eighty_four_lt_three_pow_fifty_three
  have hlog := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 3) (by positivity) hpow
  rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at hlog
  norm_num at hlog; linarith

/-- Quantitative logarithmic lower bound: every positive cycle of
length `m` satisfies `n_2 > m * (1 - log_3 2) / 2`. -/
theorem mul_one_sub_logb_div_two_lt_cycleVertexCount_two {m : ℕ} {n : ℤ}
    (hm : 1 ≤ m) (hn : 0 < n) (hcyc : collatzInt^[m] n = n) :
    (m : ℝ) * (1 - Real.logb 3 2) / 2 < (cycleVertexCount m n 2 : ℝ) := by
  obtain ⟨_, h3lt2⟩ := hammingWeight_pos_of_iterate_eq_self_of_pos hm hn hcyc
  have hpow : (3 : ℝ) ^ hammingWeight (binaryEncoding m n) < (2 : ℝ) ^ m := by exact_mod_cast h3lt2
  have hlog := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 3) (by positivity) hpow
  rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at hlog
  have h1 : (cycleVertexCount m n 1 : ℝ) + (cycleVertexCount m n 2 : ℝ) +
      (cycleVertexCount m n 4 : ℝ) + (cycleVertexCount m n 5 : ℝ) = (m : ℝ) := by
    exact_mod_cast cycleVertexCount_sum_eq_length hm hn hcyc
  have h2 : (cycleVertexCount m n 2 : ℝ) =
      (cycleVertexCount m n 1 : ℝ) + (cycleVertexCount m n 4 : ℝ) := by
    exact_mod_cast cycleVertexCount_two_eq_add hm hn hcyc
  have h3 : (hammingWeight (binaryEncoding m n) : ℝ) =
      (cycleVertexCount m n 1 : ℝ) + (cycleVertexCount m n 5 : ℝ) := by
    exact_mod_cast hammingWeight_eq_cycleVertexCount_one_add_five hm hn hcyc
  have hn1_nonneg : (0 : ℝ) ≤ (cycleVertexCount m n 1 : ℝ) := Nat.cast_nonneg _
  nlinarith

/-- Numerical lower bound: every positive cycle of length `m`
satisfies `n_2 > 0.1845 * m`. -/
theorem numerical_lower_bound_cycleVertexCount_two {m : ℕ} {n : ℤ}
    (hm : 1 ≤ m) (hn : 0 < n) (hcyc : collatzInt^[m] n = n) :
    (1845 / 10000 : ℝ) * (m : ℝ) < (cycleVertexCount m n 2 : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hconst := lt_one_sub_logb_three_two_div_two
  have hmain := mul_one_sub_logb_div_two_lt_cycleVertexCount_two hm hn hcyc
  nlinarith

/-- Quantitative $18\%$ lower bound: vertex `2` accounts for strictly
more than `18%` of all steps along any positive cycle of length `m`. -/
theorem eighteen_percent_lower_bound_cycleVertexCount_two {m : ℕ} {n : ℤ}
    (hm : 1 ≤ m) (hn : 0 < n) (hcyc : collatzInt^[m] n = n) :
    (18 / 100 : ℝ) * (m : ℝ) < (cycleVertexCount m n 2 : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnum := numerical_lower_bound_cycleVertexCount_two hm hn hcyc
  linarith

end Papers.arxiv_2606_02621
