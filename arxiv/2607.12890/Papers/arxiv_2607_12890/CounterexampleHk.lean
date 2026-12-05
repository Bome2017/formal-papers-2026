module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jorge Lozano, Shahla Nasserasr, Thomas
   Wall, "Claw-free cubic graphs and zero forcing", arXiv:2607.12890v1,
   https://arxiv.org/abs/2607.12890v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_12890.BasicBounds

/-!
# Counterexample Family $H_k$ for $Z(G) \leq \frac{3}{10}n$ (`arXiv:2607.12890v1`)

Formalization of the 7-vertex building block $F_2$ (Lemma 2.8) and the
infinite family $H_k$ ($k \ge 1$, Lemma 2.9) from Section 2.2 of
*Claw-free cubic graphs and zero forcing* (`arXiv:2607.12890v1`) by Jorge Lozano, Shahla Nasserasr,
and Thomas Wall, proving $Z(F_2) = 3$, $|V(H_k)| = 10k + 14$, and $Z(H_k) = 3k + 5 >
\frac{3}{10}|V(H_k)|$.

## Main declarations

- **Building block $F_2$**: `graphF2`, `graphF2_isClawFree`, `graphF2_degree_eq`,
  `graphF2_zeroForcingNumber_eq_three`.
- **Infinite family $H_k$ ($k \ge 1$)**: `graphHk`, `graphHk_card`, `graphHk_connected`,
  `graphHk_isClawFree`, `graphHk_isRegularOfDegree_three`, `graphHk_zeroForcingNumber`,
  `graphHk_counterexample_three_tenths`.

## Source correspondence

Corresponds to Section 2.2.2 (lines 953–1125) of
`ClawFreeCubic-Lozano-Nasserasr-Wall.tex`:
- Graph $F_2$ (`956–990`, Figure `\ref{fig:F2}`, Lemma `\ref{lem:F2}`): `graphF2`,
  `graphF2_zeroForcingNumber_eq_three`.
- Graph family $H_k$ (`993–1124`, Figure `\ref{fig:Hk}`, Lemma `\ref{lem:Hk}`): `graphHk`,
  `graphHk_zeroForcingNumber`, `graphHk_counterexample_three_tenths`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_12890

open SimpleGraph

section GraphF2

/-- Undirected edge list of the 7-vertex graph $F_2$ (`j : Fin 7` represents vertex `j + 11` in
Figure `\ref{fig:F2}`). -/
def adjF2Bool (u v : Fin 7) : Bool :=
  let a := min u.val v.val
  let b := max u.val v.val
  (a == 0 && b == 1) || (a == 0 && b == 2) || (a == 1 && b == 2) ||
  (a == 0 && b == 3) || (a == 1 && b == 5) ||
  (a == 3 && b == 4) || (a == 3 && b == 6) || (a == 4 && b == 5) ||
  (a == 4 && b == 6) || (a == 5 && b == 6)

/-- The 7-vertex graph $F_2$ from Figure 8, with `j : Fin 7` representing
vertex `j + 11` (`2` is the unique degree-`2` attachment vertex). -/
def graphF2 : SimpleGraph (Fin 7) where
  Adj u v := adjF2Bool u v = true
  symm := ⟨by
    intro u v h
    fin_cases u <;> fin_cases v <;> revert h <;> decide⟩
  loopless := ⟨by
    intro u h
    fin_cases u <;> revert h <;> decide⟩

/-- Decidable adjacency instance for `graphF2`. -/
instance instDecidableRelGraphF2 : DecidableRel graphF2.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (adjF2Bool u v = true))

/-- Adjacency characterization for `graphF2`. -/
@[simp, grind =]
lemma graphF2_adj (u v : Fin 7) : graphF2.Adj u v ↔ adjF2Bool u v = true := Iff.rfl

/-- `graphF2` is claw-free. -/
theorem graphF2_isClawFree : graphF2.IsClawFree := by
  have hcheck : (List.finRange 7).all (fun v ↦
      (List.finRange 7).all (fun a ↦
        (List.finRange 7).all (fun b ↦
          (List.finRange 7).all (fun c ↦
            !(adjF2Bool v a && adjF2Bool v b && adjF2Bool v c &&
              decide (a ≠ b) && decide (a ≠ c) && decide (b ≠ c)) ||
            (adjF2Bool a b || adjF2Bool a c || adjF2Bool b c))))) = true := by decide
  simp only [List.all_eq_true, List.mem_finRange, Bool.or_eq_true, Bool.not_eq_true',
    Bool.and_eq_false_iff, decide_eq_false_iff_not] at hcheck
  intro v s hs hind
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hind.2
  have hind' := hind.1
  have h1 := hcheck v trivial a trivial b trivial c trivial
  rcases h1 with (((((hva | hvb) | hvc) | h1) | h2) | h3) | ((hab' | hac') | hbc')
  · have hmem : graphF2.Adj v a := hs (by simp)
    rw [graphF2_adj, hva] at hmem
    cases hmem
  · have hmem : graphF2.Adj v b := hs (by simp)
    rw [graphF2_adj, hvb] at hmem
    cases hmem
  · have hmem : graphF2.Adj v c := hs (by simp)
    rw [graphF2_adj, hvc] at hmem
    cases hmem
  · exact absurd hab h1
  · exact absurd hac h2
  · exact absurd hbc h3
  · exact hind' (by simp) (by simp) hab hab'
  · exact hind' (by simp) (by simp) hac hac'
  · exact hind' (by simp) (by simp) hbc hbc'

/-- Degree characterization for `graphF2`: vertex `2` has degree `2`, and all other vertices
have degree `3`. -/
theorem graphF2_degree_eq (v : Fin 7) :
    graphF2.degree v = if v = 2 then 2 else 3 := by
  fin_cases v <;> decide

/-- Computable single zero forcing step on `Finset (Fin 7)` for `graphF2`. -/
def finZStepF2 (S : Finset (Fin 7)) : Finset (Fin 7) :=
  S ∪ (Finset.univ.filter fun v : Fin 7 ↦
    (List.finRange 7).any fun u ↦
      decide (u ∈ S) && decide (v ∉ S) && adjF2Bool u v &&
        ((List.finRange 7).countP (fun w ↦ adjF2Bool u w && decide (w ∉ S)) == 1))

private lemma list_eq_singleton_of_nodup_of_iff7 {α : Type*} {l : List α} {v : α}
    (hnd : l.Nodup) (hiff : ∀ x, x ∈ l ↔ x = v) : l = [v] := by
  cases l with
  | nil => exact absurd ((hiff v).mpr rfl) (by simp)
  | cons a tail =>
    have ha : a = v := (hiff a).mp List.mem_cons_self
    subst ha
    congr 1
    cases tail with
    | nil => rfl
    | cons b tail' =>
      exfalso
      have hb : b = a := (hiff b).mp (List.mem_cons_of_mem a List.mem_cons_self)
      exact (List.nodup_cons.mp hnd).1 (hb ▸ List.mem_cons_self)

private lemma finZStepF2_coe (S : Finset (Fin 7)) :
    (finZStepF2 S : Set (Fin 7)) = graphF2.zeroForcingStep (S : Set (Fin 7)) := by
  ext v
  simp only [finZStepF2, Finset.coe_union, Finset.coe_filter, Finset.mem_univ, true_and,
    Set.mem_union, Set.mem_ofPred_eq, List.any_eq_true, List.mem_finRange, Bool.and_eq_true,
    decide_eq_true_eq, beq_iff_eq, mem_zeroForcingStep, zeroForces_iff, graphF2_adj,
    Finset.mem_coe]
  refine or_congr Iff.rfl ⟨fun ⟨u, ⟨⟨⟨huS, hvS⟩, huv⟩, hcnt⟩⟩ ↦ ?_,
    fun ⟨u, huS, hvS, huv, huniq⟩ ↦ ?_⟩
  · refine ⟨u, huS, hvS, huv, fun w huw hwS ↦ ?_⟩
    by_contra hwv
    have hmem1 : w ∈ (List.finRange 7).filter (fun x ↦ adjF2Bool u x && decide (x ∉ S)) := by
      simp [huw, hwS]
    have hmem2 : v ∈ (List.finRange 7).filter (fun x ↦ adjF2Bool u x && decide (x ∉ S)) := by
      simp [huv, hvS]
    have hlen :
        ((List.finRange 7).filter (fun x ↦ adjF2Bool u x && decide (x ∉ S))).length = 1 := by
      rwa [← List.countP_eq_length_filter]
    obtain ⟨z, hz⟩ := List.length_eq_one_iff.mp hlen
    rw [hz, List.mem_singleton] at hmem1 hmem2
    exact hwv (hmem1.trans hmem2.symm)
  · refine ⟨u, ⟨⟨⟨huS, hvS⟩, huv⟩, ?_⟩⟩
    rw [List.countP_eq_length_filter]
    have heq : (List.finRange 7).filter (fun x ↦ adjF2Bool u x && decide (x ∉ S)) = [v] := by
      refine list_eq_singleton_of_nodup_of_iff7 ((List.nodup_finRange 7).filter _) fun x ↦ ?_
      simp only [List.mem_filter, List.mem_finRange, true_and, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨fun ⟨hux, hxS⟩ ↦ huniq x hux hxS, fun hx ↦ hx ▸ ⟨huv, hvS⟩⟩
    rw [heq, List.length_singleton]

private lemma finZStepF2_iterate_coe (S : Finset (Fin 7)) (n : ℕ) :
    ((finZStepF2)^[n] S : Set (Fin 7)) = (graphF2.zeroForcingStep)^[n] (S : Set (Fin 7)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', finZStepF2_coe, ih]

/-- **Lemma 2.8 (`\label{lem:F2}`, lines 956–962)**: the graph $F_2$ satisfies $Z(F_2) = 3$. -/
theorem graphF2_zeroForcingNumber_eq_three : graphF2.zeroForcingNumber = 3 := by
  refine le_antisymm ?_ ?_
  · let B0 : Finset (Fin 7) := {1, 2, 6}
    let cl := graphF2.zeroForcingClosure (B0 : Set (Fin 7))
    have hmem0 : ∀ b ∈ B0, b ∈ cl :=
      fun b hb ↦ graphF2.subset_zeroForcingClosure _ hb
    have hstep : ∀ (u v : Fin 7) (S : Finset (Fin 7)),
        u ∈ S → graphF2.Adj u v → (∀ w : Fin 7, graphF2.Adj u w → w ≠ v → w ∈ S) →
        (∀ w ∈ S, w ∈ cl) → v ∈ cl := by
      intro u v S huS huv hoth hS
      by_cases hv : v ∈ cl
      · exact hv
      · dsimp only [cl]
        rw [← graphF2.zeroForcingStep_zeroForcingClosure]
        exact Or.inr ⟨u, hS u huS, hv, huv,
          fun w haw hwC ↦ by_contra fun hne ↦ hwC (hS w (hoth w haw hne))⟩
    have c0 := hstep 2 0 {1, 2, 6} (by decide) (by decide) (by decide) hmem0
    have c3 := hstep 0 3 {0, 1, 2, 6} (by decide) (by decide) (by decide)
      (fun w hw ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl | rfl | rfl
        all_goals
          first | exact c0 | exact hmem0 _ (by decide))
    have c5 := hstep 1 5 {0, 1, 2, 3, 6} (by decide) (by decide) (by decide)
      (fun w hw ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl | rfl | rfl | rfl
        all_goals
          first | exact c3 | exact c0 | exact hmem0 _ (by decide))
    have c4 := hstep 3 4 {0, 1, 2, 3, 5, 6} (by decide) (by decide) (by decide)
      (fun w hw ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
        all_goals
          first | exact c5 | exact c3 | exact c0 | exact hmem0 _ (by decide))
    have hzf : graphF2.IsZeroForcingSet (B0 : Set (Fin 7)) := by
      rw [isZeroForcingSet_iff, Set.eq_univ_iff_forall]
      intro b
      fin_cases b
      all_goals
        first | exact c0 | exact c3 | exact c4 | exact c5 | exact hmem0 _ (by decide)
    have hB_card : (B0 : Set (Fin 7)).ncard = 3 := by
      rw [Set.ncard_coe_finset]
      decide
    exact (graphF2.zeroForcingNumber_le_of_isZeroForcingSet hzf).trans_eq hB_card
  · classical
    rw [le_zeroForcingNumber_iff]
    intro B hB
    by_contra hlt
    have hcard_le2 : B.ncard ≤ 2 := by omega
    have hB_fin : B.toFinset.card ≤ 2 := by
      rwa [← Set.ncard_coe_finset, Set.coe_toFinset]
    obtain ⟨a, b, hsub⟩ : ∃ a b : Fin 7, B.toFinset ⊆ {a, b} := by
      rcases Nat.le_succ_iff.mp hB_fin with hle1 | h2
      · rcases Finset.card_le_one_iff_subset_singleton.mp hle1 with ⟨a, ha⟩
        exact ⟨a, a, ha.trans (fun x hx ↦ by simp at hx; simp [hx])⟩
      · obtain ⟨a, b, _, heq⟩ := Finset.card_eq_two.mp h2
        exact ⟨a, b, by rw [heq]⟩
    have hzf_ab : graphF2.IsZeroForcingSet (({a, b} : Finset (Fin 7)) : Set (Fin 7)) :=
      hB.mono fun x hx ↦ Finset.mem_coe.mpr (hsub ((Set.mem_toFinset).mpr hx))
    rw [isZeroForcingSet_iff,
      ← graphF2.zeroForcingStep_iterate_natCard_eq_zeroForcingClosure,
      Nat.card_eq_fintype_card, Fintype.card_fin, ← finZStepF2_iterate_coe] at hzf_ab
    have h7 : ((finZStepF2)^[7] ({a, b} : Finset (Fin 7))).card = 7 := by
      rw [← Set.ncard_coe_finset, hzf_ab, Set.ncard_univ, Nat.card_eq_fintype_card,
        Fintype.card_fin]
    have hno7 : ∀ x ∈ List.finRange 7, ∀ y ∈ List.finRange 7,
        ((finZStepF2)^[7] ({x, y} : Finset (Fin 7))).card < 7 := by decide
    have := hno7 a (List.mem_finRange a) b (List.mem_finRange b)
    omega

end GraphF2

section GraphHk

/-- Vertex type of the counterexample family $H_k$: `k + 2` copies of $F_2$ together with a chain
of `k` triangles. -/
abbrev GraphHkVert (k : ℕ) := (Fin (k + 2) × Fin 7) ⊕ (Fin k × Fin 3)

/-- The counterexample graph $H_k$ on `(Fin (k + 2) × Fin 7) ⊕ (Fin k × Fin 3)` (`k ≥ 1`, Figure
`\ref{fig:Hk}`): `k + 2` copies of $F_2$ attached to a path of `k` triangles. -/
def graphHk (k : ℕ) : SimpleGraph (GraphHkVert k) where
  Adj
    | .inl u, .inl v => u.1 = v.1 ∧ graphF2.Adj u.2 v.2
    | .inr u, .inr v =>
      (u.1 = v.1 ∧ u.2 ≠ v.2) ∨
        (v.1.val = u.1.val + 1 ∧ u.2 = 1 ∧ v.2 = 0) ∨
        (u.1.val = v.1.val + 1 ∧ v.2 = 1 ∧ u.2 = 0)
    | .inl u, .inr v =>
      u.2 = 2 ∧
        ((u.1.val = 0 ∧ v.1.val = 0 ∧ v.2 = 0) ∨
          (u.1.val = v.1.val + 1 ∧ v.2 = 2) ∨
          (u.1.val = k + 1 ∧ v.1.val + 1 = k ∧ v.2 = 1))
    | .inr u, .inl v =>
      v.2 = 2 ∧
        ((v.1.val = 0 ∧ u.1.val = 0 ∧ u.2 = 0) ∨
          (v.1.val = u.1.val + 1 ∧ u.2 = 2) ∨
          (v.1.val = k + 1 ∧ u.1.val + 1 = k ∧ u.2 = 1))
  symm := ⟨by
    rintro (u | u) (v | v) h
    · exact ⟨h.1.symm, h.2.symm⟩
    · exact h
    · exact h
    · rcases h with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      · exact Or.inl ⟨h1.symm, h2.symm⟩
      · exact Or.inr (Or.inr ⟨h1, h2, h3⟩)
      · exact Or.inr (Or.inl ⟨h1, h2, h3⟩)⟩
  loopless := ⟨by
    rintro (u | u) h
    · exact graphF2.loopless.irrefl _ h.2
    · rcases h with ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
      · exact h2 rfl
      · omega
      · omega⟩

/-- Decidable adjacency instance for `graphHk k`. -/
instance instDecidableRelGraphHk (k : ℕ) : DecidableRel (graphHk k).Adj
  | .inl u, .inl v => inferInstanceAs (Decidable (u.1 = v.1 ∧ graphF2.Adj u.2 v.2))
  | .inr u, .inr v => inferInstanceAs (Decidable (
      (u.1 = v.1 ∧ u.2 ≠ v.2) ∨
        (v.1.val = u.1.val + 1 ∧ u.2 = 1 ∧ v.2 = 0) ∨
        (u.1.val = v.1.val + 1 ∧ v.2 = 1 ∧ u.2 = 0)))
  | .inl u, .inr v => inferInstanceAs (Decidable (
      u.2 = 2 ∧
        ((u.1.val = 0 ∧ v.1.val = 0 ∧ v.2 = 0) ∨
          (u.1.val = v.1.val + 1 ∧ v.2 = 2) ∨
          (u.1.val = k + 1 ∧ v.1.val + 1 = k ∧ v.2 = 1))))
  | .inr u, .inl v => inferInstanceAs (Decidable (
      v.2 = 2 ∧
        ((v.1.val = 0 ∧ u.1.val = 0 ∧ u.2 = 0) ∨
          (v.1.val = u.1.val + 1 ∧ u.2 = 2) ∨
          (v.1.val = k + 1 ∧ u.1.val + 1 = k ∧ u.2 = 1))))

/-- Adjacency characterization inside the $F_2$-copies of `graphHk k`. -/
@[simp, grind =]
lemma graphHk_adj_inl_inl (k : ℕ) (u v : Fin (k + 2) × Fin 7) :
    (graphHk k).Adj (.inl u) (.inl v) ↔ u.1 = v.1 ∧ graphF2.Adj u.2 v.2 := Iff.rfl

/-- Adjacency characterization from an $F_2$-copy to the triangle path in `graphHk k`. -/
@[simp, grind =]
lemma graphHk_adj_inl_inr (k : ℕ) (u : Fin (k + 2) × Fin 7) (v : Fin k × Fin 3) :
    (graphHk k).Adj (.inl u) (.inr v) ↔
      u.2 = 2 ∧
        ((u.1.val = 0 ∧ v.1.val = 0 ∧ v.2 = 0) ∨
          (u.1.val = v.1.val + 1 ∧ v.2 = 2) ∨
          (u.1.val = k + 1 ∧ v.1.val + 1 = k ∧ v.2 = 1)) := Iff.rfl

/-- Adjacency characterization from the triangle path to an $F_2$-copy in `graphHk k`. -/
@[simp, grind =]
lemma graphHk_adj_inr_inl (k : ℕ) (u : Fin k × Fin 3) (v : Fin (k + 2) × Fin 7) :
    (graphHk k).Adj (.inr u) (.inl v) ↔
      v.2 = 2 ∧
        ((v.1.val = 0 ∧ u.1.val = 0 ∧ u.2 = 0) ∨
          (v.1.val = u.1.val + 1 ∧ u.2 = 2) ∨
          (v.1.val = k + 1 ∧ u.1.val + 1 = k ∧ u.2 = 1)) := Iff.rfl

/-- Adjacency characterization along the triangle path in `graphHk k`. -/
@[simp, grind =]
lemma graphHk_adj_inr_inr (k : ℕ) (u v : Fin k × Fin 3) :
    (graphHk k).Adj (.inr u) (.inr v) ↔
      (u.1 = v.1 ∧ u.2 ≠ v.2) ∨
        (v.1.val = u.1.val + 1 ∧ u.2 = 1 ∧ v.2 = 0) ∨
        (u.1.val = v.1.val + 1 ∧ v.2 = 1 ∧ u.2 = 0) := Iff.rfl

/-- `graphHk k` has `10 * k + 14` vertices. -/
theorem graphHk_card (k : ℕ) : Fintype.card (GraphHkVert k) = 10 * k + 14 := by
  simp only [GraphHkVert, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  omega

/-- `graphHk k` is 3-regular for all `k ≥ 1`. -/
theorem graphHk_isRegularOfDegree_three {k : ℕ} (hk : 1 ≤ k) :
    (graphHk k).IsRegularOfDegree 3 := by
  have h_F2_internal : ∀ (c : Fin (k + 2)) (m : Fin 7), m ≠ 2 →
      ((graphHk k).neighborFinset (.inl (c, m))).card = 3 := by
    intro c m hm2
    let S : Finset (Fin 7) := graphF2.neighborFinset m
    have hnb : (graphHk k).neighborFinset (.inl (c, m)) =
        S.map ⟨fun b ↦ .inl (c, b), fun _ _ h ↦ (Prod.mk.inj (Sum.inl.inj h)).2⟩ := by
      ext (⟨c', b'⟩ | ⟨i', b'⟩)
      · simp only [mem_neighborFinset, graphHk_adj_inl_inl, Finset.mem_map, S]
        refine ⟨fun ⟨hc, hb⟩ ↦ ?_,
          fun ⟨b, hb, hpair⟩ ↦ ⟨(Prod.mk.inj (Sum.inl.inj hpair)).1,
            (Prod.mk.inj (Sum.inl.inj hpair)).2 ▸ hb⟩⟩
        subst hc
        exact ⟨b', hb, rfl⟩
      · simp [mem_neighborFinset, hm2]
    rw [hnb, Finset.card_map]
    dsimp only [S]
    rw [graphF2.card_neighborFinset_eq_degree, graphF2_degree_eq]
    simp [hm2]
  rintro (⟨c, j⟩ | ⟨i, j⟩)
  · rw [← (graphHk k).card_neighborFinset_eq_degree]
    by_cases hj2 : j = 2
    · subst hj2
      have hnb : (graphHk k).neighborFinset (.inl (c, 2)) =
          {.inl (c, 0), .inl (c, 1),
            if hc0 : c.val = 0 then .inr (⟨0, by omega⟩, 0)
            else if hck : c.val = k + 1 then .inr (⟨k - 1, by omega⟩, 1)
            else .inr (⟨c.val - 1, by omega⟩, 2)} := by
        ext (⟨c', j'⟩ | ⟨i', j'⟩)
        · simp only [mem_neighborFinset, graphHk_adj_inl_inl, Finset.mem_insert,
            Finset.mem_singleton, Sum.inl.injEq, Prod.mk.injEq]
          split_ifs <;>
            · simp only [or_false]
              refine ⟨fun ⟨hc, hj⟩ ↦ ?_, fun h ↦ ?_⟩
              · subst hc
                fin_cases j'
                all_goals first
                  | exact Or.inl ⟨rfl, rfl⟩
                  | exact Or.inr ⟨rfl, rfl⟩
                  | exact absurd hj (by decide)
              · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨rfl, by decide⟩
        · simp only [mem_neighborFinset, graphHk_adj_inl_inr, true_and, Finset.mem_insert,
            Finset.mem_singleton, reduceCtorEq, false_or]
          split_ifs with hc0 hck
          · simp only [Sum.inr.injEq, Prod.mk.injEq, Fin.ext_iff]
            refine ⟨fun h ↦ ?_, fun ⟨hi, hj⟩ ↦ Or.inl ⟨hc0, hi, hj⟩⟩
            rcases h with ⟨_, h1, h2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
            · exact ⟨h1, h2⟩
            · omega
            · omega
          · simp only [Sum.inr.injEq, Prod.mk.injEq, Fin.ext_iff]
            refine ⟨fun h ↦ ?_, fun ⟨hi, hj⟩ ↦ Or.inr (Or.inr ⟨hck, by omega, hj⟩)⟩
            rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h1, h2⟩
            · omega
            · omega
            · exact ⟨by omega, h2⟩
          · simp only [Sum.inr.injEq, Prod.mk.injEq, Fin.ext_iff]
            refine ⟨fun h ↦ ?_, fun ⟨hi, hj⟩ ↦ Or.inr (Or.inl ⟨by omega, hj⟩)⟩
            rcases h with ⟨h1, _⟩ | ⟨h1, h2⟩ | ⟨h1, _⟩
            · omega
            · exact ⟨by omega, h2⟩
            · omega
      rw [hnb, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · split_ifs <;> simp
      · split_ifs <;> simp
    · exact h_F2_internal c j hj2
  · rw [← (graphHk k).card_neighborFinset_eq_degree]
    by_cases hj0 : j = 0
    · subst hj0
      have hnb : (graphHk k).neighborFinset (.inr (i, 0)) =
          {.inr (i, 1), .inr (i, 2),
            if hi0 : i.val = 0 then .inl (⟨0, by omega⟩, 2)
            else .inr (⟨i.val - 1, by omega⟩, 1)} := by
        ext (⟨c', j'⟩ | ⟨i', j'⟩)
        · simp only [mem_neighborFinset, graphHk_adj_inr_inl, Finset.mem_insert,
            Finset.mem_singleton, reduceCtorEq, false_or]
          split_ifs with hi0
          · simp only [Sum.inl.injEq, Prod.mk.injEq, Fin.ext_iff]
            refine ⟨fun ⟨hj2, h⟩ ↦ ?_, fun ⟨hc, hj⟩ ↦ ⟨hj, Or.inl ⟨hc, hi0, trivial⟩⟩⟩
            rcases h with ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨_, _, h2⟩
            · exact ⟨h1, hj2⟩
            · cases h2
            · cases h2
          · rw [iff_false]
            rintro ⟨_, ⟨_, h1, _⟩ | ⟨_, h2⟩ | ⟨_, _, h2⟩⟩
            · exact hi0 h1
            · cases h2
            · cases h2
        · simp only [mem_neighborFinset, graphHk_adj_inr_inr, Finset.mem_insert,
            Finset.mem_singleton, Sum.inr.injEq, Prod.mk.injEq]
          split_ifs with hi0
          · simp only [or_false]
            refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
            · rcases h with ⟨rfl, hj⟩ | ⟨_, h2, _⟩ | ⟨h1, _⟩
              · fin_cases j'
                all_goals first
                  | exact absurd hj (by decide)
                  | exact Or.inl ⟨rfl, rfl⟩
                  | exact Or.inr ⟨rfl, rfl⟩
              · cases h2
              · omega
            · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact Or.inl ⟨rfl, by decide⟩
          · refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
            · rcases h with ⟨hi, hj⟩ | ⟨_, h2, _⟩ | ⟨h1, hj1, _⟩
              · subst hi
                fin_cases j'
                all_goals first
                  | exact absurd hj (by decide)
                  | exact Or.inl ⟨rfl, rfl⟩
                  | exact Or.inr (Or.inl ⟨rfl, rfl⟩)
              · cases h2
              · exact Or.inr
                  (Or.inr (congrArg Sum.inr (Prod.ext (Fin.ext (by simp only; omega)) hj1)))
            · rcases h with ⟨hi, hj⟩ | ⟨hi, hj⟩ | heq
              · subst hi; subst hj; exact Or.inl ⟨rfl, by decide⟩
              · subst hi; subst hj; exact Or.inl ⟨rfl, by decide⟩
              · cases heq; exact Or.inr (Or.inr ⟨by dsimp only; omega, rfl, trivial⟩)
      rw [hnb, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · split_ifs with hi0
        · simp
        · simp only [Finset.mem_singleton, Sum.inr.injEq, Prod.mk.injEq, Fin.ext_iff]
          rintro ⟨_, h⟩; nomatch h
      · split_ifs with hi0
        · simp
        · simp only [Finset.mem_insert, Finset.mem_singleton, Sum.inr.injEq, Prod.mk.injEq,
            Fin.ext_iff]
          rintro (⟨_, h⟩ | ⟨h, _⟩)
          · nomatch h
          · omega
    · by_cases hj1 : j = 1
      · subst hj1
        have hnb : (graphHk k).neighborFinset (.inr (i, 1)) =
            {.inr (i, 0), .inr (i, 2),
              if hik : i.val + 1 < k then .inr (⟨i.val + 1, hik⟩, 0)
              else .inl (⟨k + 1, by omega⟩, 2)} := by
          ext (⟨c', j'⟩ | ⟨i', j'⟩)
          · simp only [mem_neighborFinset, graphHk_adj_inr_inl, Finset.mem_insert,
              Finset.mem_singleton, reduceCtorEq, false_or]
            split_ifs with hik
            · rw [iff_false]
              rintro ⟨_, ⟨_, _, h2⟩ | ⟨_, h2⟩ | ⟨_, h1, _⟩⟩
              · cases h2
              · cases h2
              · have := i.isLt; omega
            · simp only [Sum.inl.injEq, Prod.mk.injEq, Fin.ext_iff]
              refine ⟨fun ⟨hj2, h⟩ ↦ ?_,
                fun ⟨hc, hj⟩ ↦ ⟨hj, Or.inr (Or.inr ⟨hc, by omega, trivial⟩)⟩⟩
              rcases h with ⟨_, _, h2⟩ | ⟨_, h2⟩ | ⟨h1, _, _⟩
              · cases h2
              · cases h2
              · exact ⟨h1, hj2⟩
          · simp only [mem_neighborFinset, graphHk_adj_inr_inr, Finset.mem_insert,
              Finset.mem_singleton, Sum.inr.injEq, Prod.mk.injEq]
            split_ifs with hik
            · refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
              · rcases h with ⟨hi, hj⟩ | ⟨h1, _, hj0⟩ | ⟨_, _, h3⟩
                · subst hi
                  fin_cases j'
                  all_goals first
                    | exact Or.inl ⟨rfl, rfl⟩
                    | exact absurd hj (by decide)
                    | exact Or.inr (Or.inl ⟨rfl, rfl⟩)
                · exact Or.inr (Or.inr (congrArg Sum.inr (Prod.ext (Fin.ext h1) hj0)))
                · cases h3
              · rcases h with ⟨hi, hj⟩ | ⟨hi, hj⟩ | heq
                · subst hi; subst hj; exact Or.inl ⟨rfl, by decide⟩
                · subst hi; subst hj; exact Or.inl ⟨rfl, by decide⟩
                · cases heq; exact Or.inr (Or.inl ⟨rfl, trivial, rfl⟩)
            · simp only [or_false]
              refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
              · rcases h with ⟨rfl, hj⟩ | ⟨h1, _, _⟩ | ⟨_, _, _⟩
                · fin_cases j'
                  all_goals first
                    | exact Or.inl ⟨rfl, rfl⟩
                    | exact absurd hj (by decide)
                    | exact Or.inr ⟨rfl, rfl⟩
                · have := i'.isLt; omega
                · have := i.isLt; omega
              · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact Or.inl ⟨rfl, by decide⟩
        rw [hnb, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · split_ifs with hik
          · simp only [Finset.mem_singleton, Sum.inr.injEq, Prod.mk.injEq, Fin.ext_iff]
            rintro ⟨_, h⟩; nomatch h
          · simp
        · split_ifs with hik
          · simp only [Finset.mem_insert, Finset.mem_singleton, Sum.inr.injEq, Prod.mk.injEq,
              Fin.ext_iff]
            rintro (⟨_, h⟩ | ⟨h, _⟩)
            · nomatch h
            · omega
          · simp
      · have hj2 : j = 2 := by fin_cases j <;> simp_all
        subst hj2
        have hnb : (graphHk k).neighborFinset (.inr (i, 2)) =
            {.inr (i, 0), .inr (i, 1), .inl (⟨i.val + 1, by omega⟩, 2)} := by
          ext (⟨c', j'⟩ | ⟨i', j'⟩)
          · simp only [mem_neighborFinset, graphHk_adj_inr_inl, Finset.mem_insert,
              Finset.mem_singleton, reduceCtorEq, false_or, Sum.inl.injEq, Prod.mk.injEq,
              Fin.ext_iff]
            refine ⟨fun ⟨hj2, h⟩ ↦ ?_, fun ⟨hc, hj⟩ ↦ ⟨hj, Or.inr (Or.inl ⟨hc, trivial⟩)⟩⟩
            rcases h with ⟨_, _, h2⟩ | ⟨h1, _⟩ | ⟨_, _, h2⟩
            · cases h2
            · exact ⟨h1, hj2⟩
            · cases h2
          · simp only [mem_neighborFinset, graphHk_adj_inr_inr, Finset.mem_insert,
              Finset.mem_singleton, Sum.inr.injEq, Prod.mk.injEq]
            refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
            · rcases h with ⟨rfl, hj⟩ | ⟨_, h2, _⟩ | ⟨_, _, h3⟩
              · fin_cases j'
                · exact Or.inl ⟨rfl, rfl⟩
                · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
                · exact absurd rfl hj
              · cases h2
              · cases h3
            · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | h
              · exact Or.inl ⟨rfl, by simp⟩
              · exact Or.inl ⟨rfl, by simp⟩
              · cases h
        rw [hnb, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp
        · simp

/-- `graphHk k` is connected for all `k ≥ 1`. -/
theorem graphHk_connected {k : ℕ} (hk : 1 ≤ k) : (graphHk k).Connected := by
  have : Nonempty (GraphHkVert k) := ⟨.inr (⟨0, by omega⟩, 0)⟩
  have hF2_conn : ∀ b : Fin 7, graphF2.Reachable 2 b := by
    intro b
    fin_cases b
    · exact Adj.reachable (by decide)
    · exact Adj.reachable (by decide)
    · exact Reachable.refl 2
    · exact (Adj.reachable (by decide : graphF2.Adj 2 0)).trans (Adj.reachable (by decide))
    · exact (Adj.reachable (by decide : graphF2.Adj 2 0)).trans
        ((Adj.reachable (by decide : graphF2.Adj 0 3)).trans (Adj.reachable (by decide)))
    · exact (Adj.reachable (by decide : graphF2.Adj 2 1)).trans (Adj.reachable (by decide))
    · exact (Adj.reachable (by decide : graphF2.Adj 2 0)).trans
        ((Adj.reachable (by decide : graphF2.Adj 0 3)).trans (Adj.reachable (by decide)))
  have walkLift : ∀ {c : Fin (k + 2)} {u v : Fin 7}, graphF2.Walk u v →
      (graphHk k).Reachable (.inl (c, u)) (.inl (c, v)) := by
    intro c u v p
    induction p with
    | nil => exact .refl _
    | @cons a b d hadj q ih =>
      exact (Adj.reachable (⟨rfl, hadj⟩ : (graphHk k).Adj (.inl (c, a)) (.inl (c, b)))).trans ih
  have hcopyF2 : ∀ (c : Fin (k + 2)) (b : Fin 7),
      (graphHk k).Reachable (.inl (c, 2)) (.inl (c, b)) := by
    intro c b
    obtain ⟨p⟩ := hF2_conn b
    exact walkLift p
  have htri : ∀ (i : Fin k) (j : Fin 3),
      (graphHk k).Reachable (.inr (i, 0)) (.inr (i, j)) := by
    intro i j
    fin_cases j
    · exact Reachable.refl _
    · exact Adj.reachable (Or.inl ⟨rfl, by simp⟩)
    · exact Adj.reachable (Or.inl ⟨rfl, by simp⟩)
  let root : GraphHkVert k := .inr (⟨0, by omega⟩, 0)
  have htri_path : ∀ n : ℕ, (hn : n < k) →
      (graphHk k).Reachable root (.inr (⟨n, hn⟩, 0)) := by
    intro n
    induction n with
    | zero => intro _; exact Reachable.refl _
    | succ n ih =>
      intro hn
      have h1 := (ih (by omega)).trans (htri ⟨n, by omega⟩ 1)
      exact h1.trans (Adj.reachable (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))
  have hall : ∀ v : GraphHkVert k, (graphHk k).Reachable root v := by
    rintro (⟨c, b⟩ | ⟨i, j⟩)
    · refine Reachable.trans ?_ (hcopyF2 c b)
      by_cases hc0 : c.val = 0
      · have hc_eq : c = ⟨0, by omega⟩ := Fin.ext hc0
        rw [hc_eq]
        exact Adj.reachable ⟨rfl, Or.inl ⟨rfl, rfl, rfl⟩⟩
      · by_cases hck : c.val = k + 1
        · have hc_eq : c = ⟨k + 1, by omega⟩ := Fin.ext hck
          rw [hc_eq]
          have hlast := (htri_path (k - 1) (by omega)).trans (htri ⟨k - 1, by omega⟩ 1)
          exact hlast.trans (Adj.reachable ⟨rfl, Or.inr (Or.inr ⟨rfl, by dsimp; omega, rfl⟩)⟩)
        · have hi_lt : c.val - 1 < k := by omega
          have hc_eq : c = ⟨(c.val - 1) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hc_eq]
          have hi2 := (htri_path (c.val - 1) hi_lt).trans (htri ⟨c.val - 1, hi_lt⟩ 2)
          exact hi2.trans (Adj.reachable ⟨rfl, Or.inr (Or.inl ⟨by dsimp, rfl⟩)⟩)
    · exact (htri_path i.val i.isLt).trans (htri i j)
  exact Connected.mk fun u v ↦ (hall u).symm.trans (hall v)

/-- `graphHk k` is claw-free for all `k ≥ 1`. -/
theorem graphHk_isClawFree {k : ℕ} (hk : 1 ≤ k) : (graphHk k).IsClawFree := by
  intro v s hs hind
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hind.2
  have ha : (graphHk k).Adj v a := hs (by simp)
  have hb : (graphHk k).Adj v b := hs (by simp)
  have hc : (graphHk k).Adj v c := hs (by simp)
  have hcl := hind.1
  rcases v with ⟨cv, jv⟩ | ⟨iv, jv⟩
  · have hout_F2 : ∀ x : GraphHkVert k, (graphHk k).Adj (.inl (cv, jv)) x →
        (∀ d : Fin (k + 2) × Fin 7, x ≠ .inl d) → jv = 2 := by
      rintro (d | w) h hnot
      · exact False.elim (hnot d rfl)
      · exact h.1
    have hout_uniq : ∀ x y : GraphHkVert k, (graphHk k).Adj (.inl (cv, jv)) x →
        (graphHk k).Adj (.inl (cv, jv)) y →
        (∀ d, x ≠ .inl d) → (∀ d, y ≠ .inl d) → x = y := by
      rintro (d | x) (e | y) hx hy hx_not hy_not
      · exact False.elim (hx_not d rfl)
      · exact False.elim (hx_not d rfl)
      · exact False.elim (hy_not e rfl)
      · simp only [graphHk_adj_inl_inr] at hx hy
        rcases hx.2 with ⟨hc0, hx1, hx2⟩ | ⟨hcx, hx2⟩ | ⟨hck, hx1, hx2⟩ <;>
          rcases hy.2 with ⟨_, hy1, hy2⟩ | ⟨hcy, hy2⟩ | ⟨_, hy1, hy2⟩
        · exact congrArg Sum.inr (Prod.ext (Fin.ext (hx1.trans hy1.symm)) (hx2.trans hy2.symm))
        · omega
        · omega
        · omega
        · exact congrArg Sum.inr (Prod.ext (Fin.ext (by omega)) (hx2.trans hy2.symm))
        · omega
        · omega
        · omega
        · exact congrArg Sum.inr (Prod.ext (Fin.ext (by omega)) (hx2.trans hy2.symm))
    have hadj2_F2 : ∀ x y : Fin 7, graphF2.Adj 2 x → graphF2.Adj 2 y → x ≠ y →
        graphF2.Adj x y := by decide
    rcases a with da | wa
    · rcases b with db | wb
      · rcases c with dc | wc
        · let t' : Finset (Fin 7) := {da.2, db.2, dc.2}
          have hdab : da.2 ≠ db.2 :=
            fun h ↦ hab (congrArg Sum.inl (Prod.ext (ha.1.symm.trans hb.1) h))
          have hdac : da.2 ≠ dc.2 :=
            fun h ↦ hac (congrArg Sum.inl (Prod.ext (ha.1.symm.trans hc.1) h))
          have hdbc : db.2 ≠ dc.2 :=
            fun h ↦ hbc (congrArg Sum.inl (Prod.ext (hb.1.symm.trans hc.1) h))
          have hsub' : (t' : Set (Fin 7)) ⊆ graphF2.neighborSet jv := by
            intro w hw
            simp only [t', Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
              Set.mem_singleton_iff] at hw
            rcases hw with rfl | rfl | rfl
            · exact ha.2
            · exact hb.2
            · exact hc.2
          have hind' : graphF2.IsNIndepSet 3 t' := by
            refine ⟨fun x hx y hy hxy hadj ↦ ?_, by simp [t', hdab, hdac, hdbc]⟩
            simp only [t', Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
              Set.mem_singleton_iff] at hx hy
            rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
            · exact hxy rfl
            · exact hcl (by simp) (by simp) hab ⟨ha.1.symm.trans hb.1, hadj⟩
            · exact hcl (by simp) (by simp) hac ⟨ha.1.symm.trans hc.1, hadj⟩
            · exact hcl (by simp) (by simp) hab.symm ⟨hb.1.symm.trans ha.1, hadj⟩
            · exact hxy rfl
            · exact hcl (by simp) (by simp) hbc ⟨hb.1.symm.trans hc.1, hadj⟩
            · exact hcl (by simp) (by simp) hac.symm ⟨hc.1.symm.trans ha.1, hadj⟩
            · exact hcl (by simp) (by simp) hbc.symm ⟨hc.1.symm.trans hb.1, hadj⟩
            · exact hxy rfl
          exact graphF2_isClawFree jv hsub' hind'
        · have hjv2 : jv = 2 := hout_F2 _ hc (fun _ h ↦ by cases h)
          subst hjv2
          have hdab : da.2 ≠ db.2 :=
            fun h ↦ hab (congrArg Sum.inl (Prod.ext (ha.1.symm.trans hb.1) h))
          exact hcl (by simp) (by simp) hab
            ⟨ha.1.symm.trans hb.1, hadj2_F2 _ _ ha.2 hb.2 hdab⟩
      · rcases c with dc | wc
        · have hjv2 : jv = 2 := hout_F2 _ hb (fun _ h ↦ by cases h)
          subst hjv2
          have hdac : da.2 ≠ dc.2 :=
            fun h ↦ hac (congrArg Sum.inl (Prod.ext (ha.1.symm.trans hc.1) h))
          exact hcl (by simp) (by simp) hac
            ⟨ha.1.symm.trans hc.1, hadj2_F2 _ _ ha.2 hc.2 hdac⟩
        · exact hbc (hout_uniq _ _ hb hc (fun _ h ↦ by cases h) (fun _ h ↦ by cases h))
    · rcases b with db | wb
      · rcases c with dc | wc
        · have hjv2 : jv = 2 := hout_F2 _ ha (fun _ h ↦ by cases h)
          subst hjv2
          have hdbc : db.2 ≠ dc.2 :=
            fun h ↦ hbc (congrArg Sum.inl (Prod.ext (hb.1.symm.trans hc.1) h))
          exact hcl (by simp) (by simp) hbc
            ⟨hb.1.symm.trans hc.1, hadj2_F2 _ _ hb.2 hc.2 hdbc⟩
        · exact hac (hout_uniq _ _ ha hc (fun _ h ↦ by cases h) (fun _ h ↦ by cases h))
      · exact hab (hout_uniq _ _ ha hb (fun _ h ↦ by cases h) (fun _ h ↦ by cases h))
  · have hout_tri : ∀ x : GraphHkVert k, (graphHk k).Adj (.inr (iv, jv)) x →
        x ≠ .inr (iv, 0) → x ≠ .inr (iv, 1) → x ≠ .inr (iv, 2) →
        ∀ y : GraphHkVert k, (graphHk k).Adj (.inr (iv, jv)) y →
        y ≠ .inr (iv, 0) → y ≠ .inr (iv, 1) → y ≠ .inr (iv, 2) → x = y := by
      intro x hx hx0 hx1 hx2 y hy hy0 hy1 hy2
      have huniq : ∀ z : GraphHkVert k, (graphHk k).Adj (.inr (iv, jv)) z →
          z ≠ .inr (iv, 0) → z ≠ .inr (iv, 1) → z ≠ .inr (iv, 2) →
          z = if jv = 0 then (if hi0 : iv.val = 0 then .inl (⟨0, by omega⟩, 2)
                else .inr (⟨iv.val - 1, by omega⟩, 1))
              else if jv = 1 then (if hik : iv.val + 1 < k then .inr (⟨iv.val + 1, hik⟩, 0)
                else .inl (⟨k + 1, by omega⟩, 2))
              else .inl (⟨iv.val + 1, by omega⟩, 2) := by
        rintro (d | w) hz hz0 hz1 hz2
        · simp only [graphHk_adj_inr_inl] at hz
          rcases hz.2 with ⟨hd1, hi0, hj0⟩ | ⟨hd1, hj2⟩ | ⟨hd1, hik, hj1⟩
          · subst hj0
            simp only [↓reduceIte, hi0, ↓reduceDIte]
            have hdeq : d = (⟨0, by omega⟩, 2) := Prod.ext (Fin.ext hd1) hz.1
            exact congrArg Sum.inl hdeq
          · subst hj2
            have hdeq : d = (⟨iv.val + 1, by omega⟩, 2) := Prod.ext (Fin.ext hd1) hz.1
            exact congrArg Sum.inl hdeq
          · have hnot : ¬ iv.val + 1 < k := by omega
            subst hj1
            simp only [↓reduceIte, hnot, ↓reduceDIte]
            have hdeq : d = (⟨k + 1, by omega⟩, 2) := Prod.ext (Fin.ext hd1) hz.1
            exact congrArg Sum.inl hdeq
        · simp only [graphHk_adj_inr_inr] at hz
          rcases hz with ⟨rfl, _⟩ | ⟨h1, hj1, hw0⟩ | ⟨h1, hw1, hj0⟩
          · obtain ⟨wi, wj⟩ := w
            fin_cases wj <;> simp_all
          · have hik : iv.val + 1 < k := by omega
            subst hj1
            simp only [↓reduceIte, hik, ↓reduceDIte]
            have hweq : w = (⟨iv.val + 1, hik⟩, 0) := Prod.ext (Fin.ext h1) hw0
            exact congrArg Sum.inr hweq
          · have hi0 : iv.val ≠ 0 := by omega
            subst hj0
            simp only [hi0, ↓reduceIte, ↓reduceDIte]
            have hweq : w = (⟨iv.val - 1, by omega⟩, 1) :=
              Prod.ext (Fin.ext (by simp only; omega)) hw1
            exact congrArg Sum.inr hweq
      exact (huniq x hx hx0 hx1 hx2).trans (huniq y hy hy0 hy1 hy2).symm
    have htri_in : ∀ x : GraphHkVert k, (graphHk k).Adj (.inr (iv, jv)) x →
        ¬ (x ≠ .inr (iv, 0) ∧ x ≠ .inr (iv, 1) ∧ x ≠ .inr (iv, 2)) →
        ∃ j : Fin 3, x = .inr (iv, j) ∧ j ≠ jv := by
      intro x hx hnot
      push Not at hnot
      by_cases hx0 : x = .inr (iv, 0)
      · subst hx0; exact ⟨0, rfl, fun h ↦ by subst h; exact (graphHk k).loopless.irrefl _ hx⟩
      · by_cases hx1 : x = .inr (iv, 1)
        · subst hx1; exact ⟨1, rfl, fun h ↦ by subst h; exact (graphHk k).loopless.irrefl _ hx⟩
        · have hx2 := hnot hx0 hx1
          subst hx2; exact ⟨2, rfl, fun h ↦ by subst h; exact (graphHk k).loopless.irrefl _ hx⟩
    by_cases ha_out : a ≠ .inr (iv, 0) ∧ a ≠ .inr (iv, 1) ∧ a ≠ .inr (iv, 2)
    · by_cases hb_out : b ≠ .inr (iv, 0) ∧ b ≠ .inr (iv, 1) ∧ b ≠ .inr (iv, 2)
      · exact hab (hout_tri a ha ha_out.1 ha_out.2.1 ha_out.2.2 b hb hb_out.1 hb_out.2.1 hb_out.2.2)
      · by_cases hc_out : c ≠ .inr (iv, 0) ∧ c ≠ .inr (iv, 1) ∧ c ≠ .inr (iv, 2)
        · exact hac
            (hout_tri a ha ha_out.1 ha_out.2.1 ha_out.2.2 c hc hc_out.1 hc_out.2.1 hc_out.2.2)
        · obtain ⟨jb, rfl, _⟩ := htri_in b hb hb_out
          obtain ⟨jc, rfl, _⟩ := htri_in c hc hc_out
          have hjbc : jb ≠ jc := fun h ↦ hbc (by rw [h])
          exact hcl (by simp) (by simp) hbc (Or.inl ⟨rfl, hjbc⟩)
    · by_cases hb_out : b ≠ .inr (iv, 0) ∧ b ≠ .inr (iv, 1) ∧ b ≠ .inr (iv, 2)
      · by_cases hc_out : c ≠ .inr (iv, 0) ∧ c ≠ .inr (iv, 1) ∧ c ≠ .inr (iv, 2)
        · exact hbc
            (hout_tri b hb hb_out.1 hb_out.2.1 hb_out.2.2 c hc hc_out.1 hc_out.2.1 hc_out.2.2)
        · obtain ⟨ja, rfl, _⟩ := htri_in a ha ha_out
          obtain ⟨jc, rfl, _⟩ := htri_in c hc hc_out
          have hjac : ja ≠ jc := fun h ↦ hac (by rw [h])
          exact hcl (by simp) (by simp) hac (Or.inl ⟨rfl, hjac⟩)
      · obtain ⟨ja, rfl, _⟩ := htri_in a ha ha_out
        obtain ⟨jb, rfl, _⟩ := htri_in b hb hb_out
        have hjab : ja ≠ jb := fun h ↦ hab (by rw [h])
        exact hcl (by simp) (by simp) hab (Or.inl ⟨rfl, hjab⟩)

private lemma mem_zeroForcingClosure_of_unique_Hk {k : ℕ} {B : Set (GraphHkVert k)}
    {u v : GraphHkVert k} (hu : u ∈ (graphHk k).zeroForcingClosure B) (hadj : (graphHk k).Adj u v)
    (hother : ∀ w : GraphHkVert k, (graphHk k).Adj u w → w ≠ v →
      w ∈ (graphHk k).zeroForcingClosure B) :
    v ∈ (graphHk k).zeroForcingClosure B := by
  by_cases hv : v ∈ (graphHk k).zeroForcingClosure B
  · exact hv
  · rw [← (graphHk k).zeroForcingStep_zeroForcingClosure B]
    exact Or.inr ⟨u, hu, hv, hadj, fun w haw hwC ↦ by_contra fun hne ↦ hwC (hother w haw hne)⟩

private lemma graphHk_copy_F2_from_126 {k : ℕ} {B : Set (GraphHkVert k)} (c : Fin (k + 2))
    (h1 : (.inl (c, 1) : GraphHkVert k) ∈ (graphHk k).zeroForcingClosure B)
    (h2 : (.inl (c, 2) : GraphHkVert k) ∈ (graphHk k).zeroForcingClosure B)
    (h6 : (.inl (c, 6) : GraphHkVert k) ∈ (graphHk k).zeroForcingClosure B)
    (hext : ∀ w : Fin k × Fin 3, (graphHk k).Adj (.inl (c, 2)) (.inr w) →
      (.inr w : GraphHkVert k) ∈ (graphHk k).zeroForcingClosure B) :
    ∀ j : Fin 7, (.inl (c, j) : GraphHkVert k) ∈ (graphHk k).zeroForcingClosure B := by
  have hstep : ∀ (u v : Fin 7) (S : Finset (Fin 7)),
      u ∈ S → graphF2.Adj u v → (∀ w : Fin 7, graphF2.Adj u w → w ≠ v → w ∈ S) →
      (∀ w ∈ S, (.inl (c, w) : GraphHkVert k) ∈ (graphHk k).zeroForcingClosure B) →
      (.inl (c, v) : GraphHkVert k) ∈ (graphHk k).zeroForcingClosure B := by
    intro u v S huS huv hoth hS
    refine mem_zeroForcingClosure_of_unique_Hk (hS u huS) ⟨rfl, huv⟩ ?_
    rintro (⟨c', w⟩ | w) hadj hne
    · have hc' : c' = c := hadj.1.symm
      subst hc'
      exact hS w (hoth w hadj.2 fun h ↦ hne (congrArg Sum.inl (Prod.ext rfl h)))
    · have hu2 : u = 2 := hadj.1
      subst hu2
      exact hext w hadj
  have c0 := hstep 2 0 {1, 2, 6} (by decide) (by decide) (by decide)
    (fun w hw ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl
      all_goals first | exact h1 | exact h2 | exact h6)
  have c3 := hstep 0 3 {0, 1, 2, 6} (by decide) (by decide) (by decide)
    (fun w hw ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl
      all_goals first | exact c0 | exact h1 | exact h2 | exact h6)
  have c5 := hstep 1 5 {0, 1, 2, 3, 6} (by decide) (by decide) (by decide)
    (fun w hw ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl
      all_goals first | exact c3 | exact c0 | exact h1 | exact h2 | exact h6)
  have c4 := hstep 3 4 {0, 1, 2, 3, 5, 6} (by decide) (by decide) (by decide)
    (fun w hw ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | exact c5 | exact c3 | exact c0 | exact h1 | exact h2 | exact h6)
  intro j
  fin_cases j
  all_goals first | exact c0 | exact h1 | exact h2 | exact c3 | exact c4 | exact c5 | exact h6

/-- **Lemma 2.9 (`\label{lem:Hk}`, lines 1116–1122)**: for every $k \ge 1$, $Z(H_k) = 3k + 5$. -/
theorem graphHk_zeroForcingNumber {k : ℕ} (hk : 1 ≤ k) :
    (graphHk k).zeroForcingNumber = 3 * k + 5 := by
  refine le_antisymm ?_ ?_
  · let fL : Fin (k + 2) × Fin 7 ↪ GraphHkVert k := ⟨Sum.inl, Sum.inl_injective⟩
    let fR : Fin k × Fin 3 ↪ GraphHkVert k := ⟨Sum.inr, Sum.inr_injective⟩
    let leftF2 : Finset (Fin (k + 2) × Fin 7) :=
      Finset.univ.filter fun u : Fin (k + 2) × Fin 7 ↦
        (u.1.val = 0 ∧ u.2 ∈ ({3, 5, 6} : Finset (Fin 7))) ∨
        (u.1.val ≠ 0 ∧ u.2 ∈ ({1, 6} : Finset (Fin 7)))
    let leftTri : Finset (Fin k × Fin 3) :=
      Finset.univ.filter fun u : Fin k × Fin 3 ↦ u.2 = 1
    let leftPart : Finset (GraphHkVert k) := leftF2.map fL ∪ leftTri.map fR
    have hzf : (graphHk k).IsZeroForcingSet (leftPart : Set (GraphHkVert k)) := by
      let cl := (graphHk k).zeroForcingClosure (leftPart : Set (GraphHkVert k))
      let c0 : Fin (k + 2) := ⟨0, by omega⟩
      have h0_3 : (.inl (c0, 3) : GraphHkVert k) ∈ cl :=
        (graphHk k).subset_zeroForcingClosure _
          (by simp [leftPart, leftF2, fL, c0])
      have h0_5 : (.inl (c0, 5) : GraphHkVert k) ∈ cl :=
        (graphHk k).subset_zeroForcingClosure _
          (by simp [leftPart, leftF2, fL, c0])
      have h0_6 : (.inl (c0, 6) : GraphHkVert k) ∈ cl :=
        (graphHk k).subset_zeroForcingClosure _
          (by simp [leftPart, leftF2, fL, c0])
      have h0_4 : (.inl (c0, 4) : GraphHkVert k) ∈ cl := by
        refine mem_zeroForcingClosure_of_unique_Hk h0_6 ⟨rfl, rfl⟩ ?_
        rintro (⟨c', w⟩ | w) hadj hne
        · rcases hadj with ⟨rfl, hw⟩
          have hiff : ∀ x : Fin 7, graphF2.Adj 6 x → x ≠ 4 → x = 3 ∨ x = 5 := by decide
          rcases hiff w hw (fun h ↦ hne (congrArg Sum.inl (Prod.ext rfl h))) with rfl | rfl
          · exact h0_3
          · exact h0_5
        · cases hadj.1
      have h0_0 : (.inl (c0, 0) : GraphHkVert k) ∈ cl := by
        refine mem_zeroForcingClosure_of_unique_Hk h0_3 ⟨rfl, rfl⟩ ?_
        rintro (⟨c', w⟩ | w) hadj hne
        · rcases hadj with ⟨rfl, hw⟩
          have hiff : ∀ x : Fin 7, graphF2.Adj 3 x → x ≠ 0 → x = 4 ∨ x = 6 := by decide
          rcases hiff w hw (fun h ↦ hne (congrArg Sum.inl (Prod.ext rfl h))) with rfl | rfl
          · exact h0_4
          · exact h0_6
        · cases hadj.1
      have h0_1 : (.inl (c0, 1) : GraphHkVert k) ∈ cl := by
        refine mem_zeroForcingClosure_of_unique_Hk h0_5 ⟨rfl, rfl⟩ ?_
        rintro (⟨c', w⟩ | w) hadj hne
        · rcases hadj with ⟨rfl, hw⟩
          have hiff : ∀ x : Fin 7, graphF2.Adj 5 x → x ≠ 1 → x = 4 ∨ x = 6 := by decide
          rcases hiff w hw (fun h ↦ hne (congrArg Sum.inl (Prod.ext rfl h))) with rfl | rfl
          · exact h0_4
          · exact h0_6
        · cases hadj.1
      have h0_2 : (.inl (c0, 2) : GraphHkVert k) ∈ cl := by
        refine mem_zeroForcingClosure_of_unique_Hk h0_0 ⟨rfl, rfl⟩ ?_
        rintro (⟨c', w⟩ | w) hadj hne
        · rcases hadj with ⟨rfl, hw⟩
          have hiff : ∀ x : Fin 7, graphF2.Adj 0 x → x ≠ 2 → x = 1 ∨ x = 3 := by decide
          rcases hiff w hw (fun h ↦ hne (congrArg Sum.inl (Prod.ext rfl h))) with rfl | rfl
          · exact h0_1
          · exact h0_3
        · cases hadj.1
      have h0_all : ∀ j : Fin 7, (.inl (c0, j) : GraphHkVert k) ∈ cl := by
        intro j; fin_cases j
        all_goals
          first | exact h0_0 | exact h0_1 | exact h0_2 | exact h0_3 |
            exact h0_4 | exact h0_5 | exact h0_6
      have htri_and_mid : ∀ n : ℕ, (hn : n < k) →
          (∀ j : Fin 3, (.inr (⟨n, hn⟩, j) : GraphHkVert k) ∈ cl) ∧
          (∀ j : Fin 7, (.inl (⟨n + 1, by omega⟩, j) : GraphHkVert k) ∈ cl) := by
        intro n
        induction n with
        | zero =>
          intro hn
          let i0 : Fin k := ⟨0, hn⟩
          have ha0 : (.inr (i0, 0) : GraphHkVert k) ∈ cl := by
            refine mem_zeroForcingClosure_of_unique_Hk h0_2
              ⟨rfl, Or.inl ⟨rfl, rfl, rfl⟩⟩ ?_
            rintro (⟨c', w⟩ | w) hadj hne
            · have hc' : c' = c0 := hadj.1.symm
              subst hc'
              exact h0_all w
            · simp only [graphHk_adj_inl_inr, true_and] at hadj
              rcases hadj with ⟨_, h1, h2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
              · have hw : w = (i0, 0) := Prod.ext (Fin.ext h1) h2
                subst hw
                exact absurd rfl hne
              · dsimp [c0] at h1; omega
              · dsimp [c0] at h1; omega
          have hb0 : (.inr (i0, 1) : GraphHkVert k) ∈ cl :=
            (graphHk k).subset_zeroForcingClosure _ (by simp [leftPart, leftTri, fR])
          have hc0 : (.inr (i0, 2) : GraphHkVert k) ∈ cl := by
            refine mem_zeroForcingClosure_of_unique_Hk ha0 (Or.inl ⟨rfl, by simp⟩) ?_
            rintro (⟨c', w⟩ | ⟨i', w⟩) hadj hne
            · simp only [graphHk_adj_inr_inl] at hadj
              rcases hadj with ⟨rfl, ⟨hc', _, _⟩ | ⟨_, h2⟩ | ⟨_, _, h2⟩⟩
              · have : c' = c0 := Fin.ext hc'; subst this; exact h0_2
              · cases h2
              · cases h2
            · simp only [graphHk_adj_inr_inr] at hadj
              rcases hadj with ⟨rfl, hw⟩ | ⟨_, h2, _⟩ | ⟨h1, _⟩
              · fin_cases w
                · exact absurd hw (by simp)
                · exact hb0
                · exact absurd rfl hne
              · cases h2
              · dsimp [i0] at h1; omega
          let c1 : Fin (k + 2) := ⟨1, by omega⟩
          have hc1_2 : (.inl (c1, 2) : GraphHkVert k) ∈ cl := by
            refine mem_zeroForcingClosure_of_unique_Hk hc0
              ⟨rfl, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩ ?_
            rintro (⟨c', w⟩ | ⟨i', w⟩) hadj hne
            · simp only [graphHk_adj_inr_inl] at hadj
              rcases hadj with ⟨rfl, ⟨_, _, h2⟩ | ⟨hc', _⟩ | ⟨_, _, h2⟩⟩
              · cases h2
              · have : c' = c1 := Fin.ext hc'; subst this; exact absurd rfl hne
              · cases h2
            · simp only [graphHk_adj_inr_inr] at hadj
              rcases hadj with ⟨rfl, hw⟩ | ⟨_, h2, _⟩ | ⟨_, _, h3⟩
              · fin_cases w
                · exact ha0
                · exact hb0
                · exact hc0
              · cases h2
              · cases h3
          have hc1_all : ∀ j : Fin 7, (.inl (c1, j) : GraphHkVert k) ∈ cl :=
            graphHk_copy_F2_from_126 c1
              ((graphHk k).subset_zeroForcingClosure _ (by simp [leftPart, leftF2, fL, c1]))
              hc1_2
              ((graphHk k).subset_zeroForcingClosure _ (by simp [leftPart, leftF2, fL, c1]))
              (fun w hadj ↦ by
                simp only [graphHk_adj_inl_inr, true_and] at hadj
                rcases hadj with ⟨h1, _, _⟩ | ⟨h1, hw2⟩ | ⟨h1, _, _⟩
                · simp only [c1] at h1; omega
                · have hi_eq : w.1 = i0 := Fin.ext (by simp only [c1, i0] at h1 ⊢; omega)
                  have hw_eq : w = (i0, 2) := Prod.ext hi_eq hw2
                  rw [hw_eq]; exact hc0
                · have := w.1.isLt; simp only [c1] at h1; omega)
          refine ⟨fun j ↦ ?_, hc1_all⟩
          fin_cases j
          all_goals first | exact ha0 | exact hb0 | exact hc0
        | succ n ih =>
          intro hn
          obtain ⟨htri_prev, _⟩ := ih (by omega)
          let iprev : Fin k := ⟨n, by omega⟩
          let icurr : Fin k := ⟨n + 1, hn⟩
          have ha_curr : (.inr (icurr, 0) : GraphHkVert k) ∈ cl := by
            refine mem_zeroForcingClosure_of_unique_Hk (htri_prev 1)
              (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) ?_
            rintro (⟨c', w⟩ | ⟨i', w⟩) hadj hne
            · simp only [graphHk_adj_inr_inl] at hadj
              rcases hadj with ⟨rfl, ⟨_, _, h2⟩ | ⟨_, h2⟩ | ⟨_, hik, _⟩⟩
              · cases h2
              · cases h2
              · change n + 1 = k at hik; omega
            · simp only [graphHk_adj_inr_inr] at hadj
              rcases hadj with ⟨rfl, hw⟩ | ⟨hi', _, hw0⟩ | ⟨_, _, h3⟩
              · fin_cases w
                · exact htri_prev 0
                · exact absurd hw (by simp)
                · exact htri_prev 2
              · have hi_eq : i' = icurr := Fin.ext (by simp only [icurr] at hi' ⊢; omega)
                subst hi_eq; subst hw0; exact absurd rfl hne
              · cases h3
          have hb_curr : (.inr (icurr, 1) : GraphHkVert k) ∈ cl :=
            (graphHk k).subset_zeroForcingClosure _ (by simp [leftPart, leftTri, fR])
          have hc_curr : (.inr (icurr, 2) : GraphHkVert k) ∈ cl := by
            refine mem_zeroForcingClosure_of_unique_Hk ha_curr (Or.inl ⟨rfl, by simp⟩) ?_
            rintro (⟨c', w⟩ | ⟨i', w⟩) hadj hne
            · simp only [graphHk_adj_inr_inl] at hadj
              rcases hadj with ⟨_, ⟨_, hi0, _⟩ | ⟨_, h2⟩ | ⟨_, _, h2⟩⟩
              · dsimp [icurr] at hi0; omega
              · cases h2
              · cases h2
            · simp only [graphHk_adj_inr_inr] at hadj
              rcases hadj with ⟨rfl, hw⟩ | ⟨_, h2, _⟩ | ⟨hi', hw1, _⟩
              · fin_cases w
                · exact absurd hw (by simp)
                · exact hb_curr
                · exact absurd rfl hne
              · cases h2
              · have : i' = iprev := Fin.ext (by dsimp [icurr, iprev] at hi' ⊢; omega)
                subst this; subst hw1; exact htri_prev 1
          let cnext : Fin (k + 2) := ⟨n + 2, by omega⟩
          have hcnext_2 : (.inl (cnext, 2) : GraphHkVert k) ∈ cl := by
            refine mem_zeroForcingClosure_of_unique_Hk hc_curr
              ⟨rfl, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩ ?_
            rintro (⟨c', w⟩ | ⟨i', w⟩) hadj hne
            · simp only [graphHk_adj_inr_inl] at hadj
              rcases hadj with ⟨rfl, ⟨_, _, h2⟩ | ⟨hc', _⟩ | ⟨_, _, h2⟩⟩
              · cases h2
              · have : c' = cnext := Fin.ext hc'; subst this; exact absurd rfl hne
              · cases h2
            · simp only [graphHk_adj_inr_inr] at hadj
              rcases hadj with ⟨rfl, hw⟩ | ⟨_, h2, _⟩ | ⟨_, _, h3⟩
              · fin_cases w
                · exact ha_curr
                · exact hb_curr
                · exact hc_curr
              · cases h2
              · cases h3
          have hcnext_all : ∀ j : Fin 7, (.inl (cnext, j) : GraphHkVert k) ∈ cl :=
            graphHk_copy_F2_from_126 cnext
              ((graphHk k).subset_zeroForcingClosure _ (by simp [leftPart, leftF2, fL, cnext]))
              hcnext_2
              ((graphHk k).subset_zeroForcingClosure _ (by simp [leftPart, leftF2, fL, cnext]))
              (fun w hadj ↦ by
                simp only [graphHk_adj_inl_inr, true_and] at hadj
                rcases hadj with ⟨h1, _, _⟩ | ⟨h1, hw2⟩ | ⟨h1, _, _⟩
                · simp only [cnext] at h1; omega
                · have hi_eq : w.1 = icurr := Fin.ext (by simp only [cnext, icurr] at h1 ⊢; omega)
                  have hw_eq : w = (icurr, 2) := Prod.ext hi_eq hw2
                  rw [hw_eq]; exact hc_curr
                · have := w.1.isLt; simp only [cnext] at h1; omega)
          refine ⟨fun j ↦ ?_, hcnext_all⟩
          fin_cases j
          all_goals first | exact ha_curr | exact hb_curr | exact hc_curr
      let clast : Fin (k + 2) := ⟨k + 1, by omega⟩
      obtain ⟨htri_last, _⟩ := htri_and_mid (k - 1) (by omega)
      have hclast_2 : (.inl (clast, 2) : GraphHkVert k) ∈ cl := by
        let ilast : Fin k := ⟨k - 1, by omega⟩
        refine mem_zeroForcingClosure_of_unique_Hk (htri_last 1)
          ⟨rfl, Or.inr (Or.inr ⟨rfl, by dsimp only; omega, rfl⟩)⟩ ?_
        rintro (⟨c', w⟩ | ⟨i', w⟩) hadj hne
        · simp only [graphHk_adj_inr_inl] at hadj
          rcases hadj with ⟨rfl, ⟨_, _, h2⟩ | ⟨_, h2⟩ | ⟨hc', _, _⟩⟩
          · cases h2
          · cases h2
          · have : c' = clast := Fin.ext hc'; subst this; exact absurd rfl hne
        · simp only [graphHk_adj_inr_inr] at hadj
          rcases hadj with ⟨rfl, hw⟩ | ⟨hi', _, _⟩ | ⟨_, _, h2⟩
          · fin_cases w
            · exact htri_last 0
            · exact absurd hw (by simp)
            · exact htri_last 2
          · omega
          · cases h2
      have hclast_all : ∀ j : Fin 7, (.inl (clast, j) : GraphHkVert k) ∈ cl :=
        graphHk_copy_F2_from_126 clast
          ((graphHk k).subset_zeroForcingClosure _ (by simp [leftPart, leftF2, fL, clast]))
          hclast_2
          ((graphHk k).subset_zeroForcingClosure _ (by simp [leftPart, leftF2, fL, clast]))
          (fun w hadj ↦ by
            simp only [graphHk_adj_inl_inr, true_and] at hadj
            rcases hadj with ⟨h1, _, _⟩ | ⟨h1, _⟩ | ⟨_, hi1, hw1⟩
            · simp only [clast] at h1; omega
            · simp only [clast] at h1; omega
            · have hi_eq : w.1 = ⟨k - 1, by omega⟩ := Fin.ext (by simp only at hi1 ⊢; omega)
              have hw_eq : w = (⟨k - 1, by omega⟩, 1) := Prod.ext hi_eq hw1
              rw [hw_eq]
              exact htri_last 1)
      rw [isZeroForcingSet_iff, Set.eq_univ_iff_forall]
      rintro (⟨c, j⟩ | ⟨i, j⟩)
      · by_cases hc0 : c.val = 0
        · have : c = c0 := Fin.ext hc0; subst this; exact h0_all j
        · by_cases hck : c.val = k + 1
          · have : c = clast := Fin.ext hck; subst this; exact hclast_all j
          · have : c = ⟨(c.val - 1) + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
            rw [this]; exact (htri_and_mid (c.val - 1) (by omega)).2 j
      · exact (htri_and_mid i.val i.isLt).1 j
    have hcard : leftPart.card = 3 * k + 5 := by
      have hpart : leftPart.card = leftF2.card + leftTri.card := by
        dsimp only [leftPart]
        rw [Finset.card_union_of_disjoint, Finset.card_map, Finset.card_map]
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        rcases Finset.mem_map.mp hx1 with ⟨u, _, rfl⟩
        rcases Finset.mem_map.mp hx2 with ⟨v, _, h⟩
        cases h
      rw [hpart]
      have hL_card : leftF2.card = 2 * (k + 2) + 1 := by
        simp only [leftF2, Finset.card_filter]
        rw [Fintype.sum_prod_type]
        have hrow : ∀ c : Fin (k + 2),
            (∑ j : Fin 7, if (c.val = 0 ∧ j ∈ ({3, 5, 6} : Finset (Fin 7))) ∨
              (c.val ≠ 0 ∧ j ∈ ({1, 6} : Finset (Fin 7))) then 1 else 0) =
              2 + if c.val = 0 then 1 else 0 := by
          intro c
          by_cases hc0 : c.val = 0
          · simp only [hc0, true_and, ne_eq, not_true_eq_false, false_and, or_false, ↓reduceIte]
            decide
          · simp only [hc0, false_and, ne_eq, not_false_eq_true, true_and, false_or, ↓reduceIte]
            decide
        simp_rw [hrow, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          smul_eq_mul, mul_comm _ 2]
        have h0 : (∑ c : Fin (k + 2), if c.val = 0 then 1 else 0) = 1 := by
          rw [Finset.sum_boole, Nat.cast_id]
          have hfilt : (Finset.univ.filter fun c : Fin (k + 2) ↦ c.val = 0) =
              {⟨0, by omega⟩} := by
            ext c
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
              Fin.ext_iff]
          rw [hfilt]
          exact Finset.card_singleton _
        omega
      have hR_card : leftTri.card = k := by
        simp only [leftTri, Finset.card_filter]
        rw [Fintype.sum_prod_type]
        have hrow : (∑ j : Fin 3, if j = 1 then 1 else 0) = 1 := by decide
        simp only [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
      rw [hL_card, hR_card]
      omega
    calc (graphHk k).zeroForcingNumber
        ≤ (leftPart : Set (GraphHkVert k)).ncard :=
          (graphHk k).zeroForcingNumber_le_of_isZeroForcingSet hzf
      _ = leftPart.card := Set.ncard_coe_finset leftPart
      _ = 3 * k + 5 := hcard
  · let f2Bridge (c : Fin (k + 2)) : Sym2 (GraphHkVert k) :=
      s(.inl (c, 2),
        if hc0 : c.val = 0 then .inr (⟨0, by omega⟩, 0)
        else if hck : c.val = k + 1 then .inr (⟨k - 1, by omega⟩, 1)
        else .inr (⟨c.val - 1, by omega⟩, 2))
    let triBridge (i : Fin k) : Sym2 (GraphHkVert k) :=
      if hik : i.val + 1 < k then s(.inr (i, 1), .inr (⟨i.val + 1, hik⟩, 0))
      else s(.inr (i, 1), .inr (i, 1))
    let bridges : Finset (Sym2 (GraphHkVert k)) :=
      Finset.univ.image f2Bridge ∪
        ((Finset.univ.filter fun i : Fin k ↦ i.val + 1 < k).image triBridge)
    have hdel_iso :
        ((graphHk k).deleteEdges (bridges : Set (Sym2 (GraphHkVert k)))) ≃g
          ((SimpleGraph.disjointUnion fun _ : Fin (k + 2) ↦ graphF2) ⊕g
            (SimpleGraph.disjointUnion fun _ : Fin k ↦ (⊤ : SimpleGraph (Fin 3)))) :=
      { toEquiv :=
          { toFun := Sum.map (fun u ↦ ⟨u.1, u.2⟩) (fun v ↦ ⟨v.1, v.2⟩)
            invFun := Sum.map (fun u ↦ (u.1, u.2)) (fun v ↦ (v.1, v.2))
            left_inv := fun u ↦ by cases u <;> rfl
            right_inv := fun u ↦ by cases u <;> rfl }
        map_rel_iff' := by
          rintro (⟨c₁, j₁⟩ | ⟨i₁, j₁⟩) (⟨c₂, j₂⟩ | ⟨i₂, j₂⟩)
          · simp only [Equiv.coe_fn_mk, Sum.map_inl, SimpleGraph.sum_adj_inl,
              SimpleGraph.disjointUnion_adj, deleteEdges_adj, graphHk_adj_inl_inl, Finset.mem_coe,
              Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter,
              bridges]
            refine ⟨fun ⟨hc, hj⟩ ↦ ⟨⟨hc, by subst hc; exact hj⟩, ?_⟩,
              fun ⟨⟨hc, hj⟩, _⟩ ↦ ⟨hc, by subst hc; exact hj⟩⟩
            subst hc
            rintro (⟨c, h⟩ | ⟨i, _, h⟩)
            · dsimp only [f2Bridge] at h
              split_ifs at h <;>
                · rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨_, h2⟩ <;> cases h2
            · dsimp only [triBridge] at h
              split_ifs at h
              rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> cases h1
          · simp only [Equiv.coe_fn_mk, Sum.map_inl, Sum.map_inr, deleteEdges_adj,
              graphHk_adj_inl_inr, Finset.mem_coe, Finset.mem_union, Finset.mem_image,
              Finset.mem_univ, true_and, Finset.mem_filter, bridges]
            refine ⟨(fun h ↦ by cases h), fun ⟨⟨hj2, hcase⟩, hnot⟩ ↦ ?_⟩
            exfalso
            apply hnot
            left
            refine ⟨c₁, ?_⟩
            subst hj2
            dsimp only [f2Bridge]
            rcases hcase with ⟨hc0, hi0, hj0⟩ | ⟨hc1, hj2'⟩ | ⟨hck, hik, hj1⟩
            · simp only [hc0, ↓reduceDIte]
              exact congrArg (fun p ↦ s(Sum.inl (c₁, 2), Sum.inr p))
                (Prod.ext (Fin.ext hi0.symm) hj0.symm)
            · have hc0 : c₁.val ≠ 0 := by omega
              have hck : c₁.val ≠ k + 1 := by omega
              simp only [hc0, hck, ↓reduceDIte]
              exact congrArg (fun p ↦ s(Sum.inl (c₁, 2), Sum.inr p))
                (Prod.ext (Fin.ext (by dsimp only; omega)) hj2'.symm)
            · have hc0 : c₁.val ≠ 0 := by omega
              simp only [hck, ↓reduceDIte]
              exact congrArg (fun p ↦ s(Sum.inl (c₁, 2), Sum.inr p))
                (Prod.ext (Fin.ext (by dsimp only; omega)) hj1.symm)
          · simp only [Equiv.coe_fn_mk, Sum.map_inr, Sum.map_inl, deleteEdges_adj,
              graphHk_adj_inr_inl, Finset.mem_coe, Finset.mem_union, Finset.mem_image,
              Finset.mem_univ, true_and, Finset.mem_filter, bridges]
            refine ⟨(fun h ↦ by cases h), fun ⟨⟨hj2, hcase⟩, hnot⟩ ↦ ?_⟩
            exfalso
            apply hnot
            left
            refine ⟨c₂, ?_⟩
            subst hj2
            conv_rhs => rw [Sym2.eq_swap]
            dsimp only [f2Bridge]
            rcases hcase with ⟨hc0, hi0, hj0⟩ | ⟨hc1, hj2'⟩ | ⟨hck, hik, hj1⟩
            · simp only [hc0, ↓reduceDIte]
              exact congrArg (fun p ↦ s(Sum.inl (c₂, 2), Sum.inr p))
                (Prod.ext (Fin.ext hi0.symm) hj0.symm)
            · have hc0 : c₂.val ≠ 0 := by omega
              have hck : c₂.val ≠ k + 1 := by omega
              simp only [hc0, hck, ↓reduceDIte]
              exact congrArg (fun p ↦ s(Sum.inl (c₂, 2), Sum.inr p))
                (Prod.ext (Fin.ext (by dsimp only; omega)) hj2'.symm)
            · have hc0 : c₂.val ≠ 0 := by omega
              simp only [hck, ↓reduceDIte]
              exact congrArg (fun p ↦ s(Sum.inl (c₂, 2), Sum.inr p))
                (Prod.ext (Fin.ext (by dsimp only; omega)) hj1.symm)
          · simp only [Equiv.coe_fn_mk, Sum.map_inr, SimpleGraph.sum_adj_inr,
              SimpleGraph.disjointUnion_adj, top_adj, ne_eq, deleteEdges_adj, graphHk_adj_inr_inr,
              Finset.mem_coe, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
              Finset.mem_filter, bridges]
            refine ⟨fun ⟨hi, hj⟩ ↦ ⟨Or.inl ⟨hi, by subst hi; exact hj⟩, ?_⟩,
              fun ⟨hadj, hnot⟩ ↦ ?_⟩
            · subst hi
              rintro (⟨c, h⟩ | ⟨i, _, h⟩)
              · dsimp only [f2Bridge] at h
                split_ifs at h <;>
                  · rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> cases h1
              · dsimp only [triBridge] at h
                split_ifs at h
                rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
                  (simp only [Sum.inr.injEq, Prod.mk.injEq, Fin.ext_iff] at h1 h2; omega)
            · rcases hadj with ⟨rfl, hj⟩ | ⟨hi2, rfl, rfl⟩ | ⟨hi1, rfl, rfl⟩
              · exact ⟨rfl, hj⟩
              · exfalso
                apply hnot
                right
                have hik : i₁.val + 1 < k := by omega
                refine ⟨i₁, hik, ?_⟩
                simp only [triBridge, hik, ↓reduceDIte]
                exact congrArg (fun p ↦ s(Sum.inr (i₁, 1), Sum.inr p))
                  (Prod.ext (Fin.ext hi2.symm) rfl)
              · exfalso
                apply hnot
                right
                have hik : i₂.val + 1 < k := by omega
                refine ⟨i₂, hik, ?_⟩
                simp only [triBridge, hik, ↓reduceDIte]
                conv_rhs => rw [Sym2.eq_swap]
                exact congrArg (fun p ↦ s(Sum.inr (i₂, 1), Sum.inr p))
                  (Prod.ext (Fin.ext hi1.symm) rfl) }
    have hdel_zf :
        ((graphHk k).deleteEdges (bridges : Set (Sym2 (GraphHkVert k)))).zeroForcingNumber =
          5 * k + 6 := by
      rw [hdel_iso.zeroForcingNumber_eq, zeroForcingNumber_sum_eq_add,
        zeroForcingNumber_disjointUnion, zeroForcingNumber_disjointUnion]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
        graphF2_zeroForcingNumber_eq_three, zeroForcingNumber_top, Nat.card_eq_fintype_card]
      omega
    have hfilt_card : (Finset.univ.filter fun i : Fin k ↦ i.val + 1 < k).card = k - 1 := by
      refine (Finset.card_bij (t := Finset.range (k - 1)) (fun i _ ↦ i.val)
        (fun i hi ↦ Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hi).2; omega))
        (fun _ _ _ _ h ↦ Fin.ext h)
        (fun m hm ↦ by
          have := Finset.mem_range.mp hm
          exact ⟨⟨m, by omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, rfl⟩)).trans
        (Finset.card_range (k - 1))
    have hbridges_le : bridges.card ≤ 2 * k + 1 := by
      calc bridges.card
          ≤ (Finset.univ.image f2Bridge).card +
              ((Finset.univ.filter fun i : Fin k ↦ i.val + 1 < k).image triBridge).card :=
            Finset.card_union_le _ _
        _ ≤ (Finset.univ : Finset (Fin (k + 2))).card +
              (Finset.univ.filter fun i : Fin k ↦ i.val + 1 < k).card :=
            Nat.add_le_add Finset.card_image_le Finset.card_image_le
        _ = (k + 2) + (k - 1) := by simp [hfilt_card]
        _ = 2 * k + 1 := by omega
    have hbound := zeroForcingNumber_deleteEdges_le_add_card (graphHk k) bridges
    rw [hdel_zf] at hbound
    omega

/-- **Counterexample to Question 3 (`\eqref{z<3/10n}`, lines 953–1125)**: for every $k \ge 1$,
$H_k$ is a connected claw-free cubic graph on $n = 10k + 14$ vertices satisfying
$Z(H_k) = 3k + 5 > \frac{3}{10}n$. -/
theorem graphHk_counterexample_three_tenths {k : ℕ} (hk : 1 ≤ k) :
    3 * Fintype.card (GraphHkVert k) < 10 * (graphHk k).zeroForcingNumber := by
  rw [graphHk_card, graphHk_zeroForcingNumber hk]
  omega

end GraphHk

end Papers.arxiv_2607_12890
