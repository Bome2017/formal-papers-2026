module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hritiz Gogoi, "Social Optimality Does Not
   Imply Coalitional Stability in Unweighted Max-k-Cut Games", arXiv:2610.04948,
   https://arxiv.org/abs/2610.04948. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_04948.AnchorRigidity
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
# Optimality Certificate, Main Theorem, and Disproof of Conjecture 1

This module formalizes Lemma 5, Theorem 2, and the refutation of Conjecture 1 of Gogoi
(`arXiv:2610.04948`).

## Main declarations

- `Papers.arxiv_2610_04948.monoEdgeCount_ge_24_of_allowed`:
  Lemma 5, proving via a three-group edge partition and
  the $5 \times 5$ lower-bound grid $L(x, y) \ge 24$ that every allowed core coloring has
  $M(\rho) \ge 24$.
- `Papers.arxiv_2610_04948.monoEdgeCount_ge_24`,
  `Papers.arxiv_2610_04948.isOptimalColoring_sigma`,
  `Papers.arxiv_2610_04948.isOptimalColoring_tau`,
  `Papers.arxiv_2610_04948.not_isStrongEquilibrium_sigma`,
  `Papers.arxiv_2610_04948.exists_optimal_not_strong`,
  `Papers.arxiv_2610_04948.exists_optimal_not_strong_preserving_welfare`,
  `Papers.arxiv_2610_04948.not_optimalColoringImpliesStrongEquilibrium`:
  lower bound $M(\rho) \ge 24$ for all $k$-colorings of $G_k$, social optimality of $\sigma$
  and $\tau$, Theorem 2, and the refutation of Conjecture 1.

## Source correspondence

- Section 2.3: Lemma 5.
- Section 1 & Section 2.3: Theorem 2 and the disproof of
  Conjecture 1.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_04948

open scoped Finset

section OptimalityCertificate

private def coreHasColorZero {k : ℕ} (hk : 3 ≤ k) (ρ : CounterexampleVertex k → Fin k)
    (g : CoreGroup) (i : Fin 4) : Prop :=
  ρ (Sum.inl (g, i)) = ⟨0, by omega⟩

private instance instDecidableCoreHasColorZero {k : ℕ} (hk : 3 ≤ k)
    (ρ : CounterexampleVertex k → Fin k) (g : CoreGroup) (i : Fin 4) :
    Decidable (coreHasColorZero hk ρ g i) :=
  inferInstanceAs (Decidable (_ = _))

private lemma not_coreHasColorZero_A {k : ℕ} (hk : 3 ≤ k) {i : Fin 4}
    {ρ : CounterexampleVertex k → Fin k} (hall : isAllowedColor hk (.A, i) (ρ (Sum.inl (.A, i)))) :
    ¬ coreHasColorZero hk ρ .A i ↔ ρ (Sum.inl (.A, i)) = ⟨2, by omega⟩ := by
  rcases (isAllowedColor_iff hk (.A, i) _).mp hall with h0 | h2
  · simp only [sigmaColoring_inl_A] at h0
    simp [coreHasColorZero, h0]
  · simp only [tauColoring_inl_A] at h2
    simp [coreHasColorZero, h2, Fin.ext_iff]

private lemma not_coreHasColorZero_B {k : ℕ} (hk : 3 ≤ k) {i : Fin 4}
    {ρ : CounterexampleVertex k → Fin k} (hall : isAllowedColor hk (.B, i) (ρ (Sum.inl (.B, i)))) :
    ¬ coreHasColorZero hk ρ .B i ↔ ρ (Sum.inl (.B, i)) = ⟨1, by omega⟩ := by
  rcases (isAllowedColor_iff hk (.B, i) _).mp hall with h1 | h0
  · simp only [sigmaColoring_inl_B] at h1
    simp [coreHasColorZero, h1, Fin.ext_iff]
  · simp only [tauColoring_inl_B] at h0
    simp [coreHasColorZero, h0]

private def isABEdge {k : ℕ} (e : Sym2 (CounterexampleVertex k)) : Prop :=
  ∃ i j : Fin 4, e = s(Sum.inl (.A, i), Sum.inl (.B, j))

private def isAAncEdge {k : ℕ} (e : Sym2 (CounterexampleVertex k)) : Prop :=
  ∃ (i : Fin 4) (y : AnchorVertex k), e = s(Sum.inl (.A, i), Sum.inr y)

private def isBAncEdge {k : ℕ} (e : Sym2 (CounterexampleVertex k)) : Prop :=
  ∃ (i : Fin 4) (y : AnchorVertex k), e = s(Sum.inl (.B, i), Sum.inr y)

private def isAncAncEdge {k : ℕ} (e : Sym2 (CounterexampleVertex k)) : Prop :=
  ∃ (x y : AnchorVertex k), e = s(Sum.inr x, Sum.inr y)

private def isCEdge {k : ℕ} (e : Sym2 (CounterexampleVertex k)) : Prop :=
  ∃ i : Fin 4, Sum.inl (.C, i) ∈ e

private def isDEdge {k : ℕ} (e : Sym2 (CounterexampleVertex k)) : Prop :=
  ∃ i : Fin 4, Sum.inl (.D, i) ∈ e

private noncomputable instance instDecidablePredIsABEdge {k : ℕ} : DecidablePred (@isABEdge k) :=
  Classical.decPred _

private noncomputable instance instDecidablePredIsAAncEdge {k : ℕ} :
    DecidablePred (@isAAncEdge k) :=
  Classical.decPred _

private noncomputable instance instDecidablePredIsBAncEdge {k : ℕ} :
    DecidablePred (@isBAncEdge k) :=
  Classical.decPred _

private noncomputable instance instDecidablePredIsAncAncEdge {k : ℕ} :
    DecidablePred (@isAncAncEdge k) :=
  Classical.decPred _

private noncomputable instance instDecidablePredIsCEdge {k : ℕ} : DecidablePred (@isCEdge k) :=
  Classical.decPred _

private noncomputable instance instDecidablePredIsDEdge {k : ℕ} : DecidablePred (@isDEdge k) :=
  Classical.decPred _

private lemma edgeFinset_partition {k : ℕ} (e : Sym2 (CounterexampleVertex k))
    (he : e ∈ (counterexampleGraph k).edgeFinset) :
    (isABEdge e ∨ isAAncEdge e ∨ isBAncEdge e ∨ isAncAncEdge e) ∨ (isCEdge e ∨ isDEdge e) := by
  induction e using Sym2.ind with
  | _ u w =>
    have hadj : (counterexampleGraph k).Adj u w := SimpleGraph.mem_edgeFinset.mp he
    rcases u with ⟨g₁, i₁⟩ | x <;> rcases w with ⟨g₂, i₂⟩ | y
    · cases g₁ <;> cases g₂ <;> simp at hadj
      · exact Or.inl (Or.inl ⟨i₁, i₂, rfl⟩)
      · exact Or.inr (Or.inl ⟨i₂, Sym2.mem_mk_right _ _⟩)
      · exact Or.inr (Or.inr ⟨i₂, Sym2.mem_mk_right _ _⟩)
      · exact Or.inl (Or.inl ⟨i₂, i₁, Sym2.eq_swap⟩)
      · exact Or.inr (Or.inl ⟨i₂, Sym2.mem_mk_right _ _⟩)
      · exact Or.inr (Or.inr ⟨i₂, Sym2.mem_mk_right _ _⟩)
      · exact Or.inr (Or.inl ⟨i₁, Sym2.mem_mk_left _ _⟩)
      · exact Or.inr (Or.inl ⟨i₁, Sym2.mem_mk_left _ _⟩)
      · exact Or.inr (Or.inr ⟨i₁, Sym2.mem_mk_left _ _⟩)
      · exact Or.inr (Or.inr ⟨i₁, Sym2.mem_mk_left _ _⟩)
    · cases g₁
      · exact Or.inl (Or.inr (Or.inl ⟨i₁, y, rfl⟩))
      · exact Or.inl (Or.inr (Or.inr (Or.inl ⟨i₁, y, rfl⟩)))
      · exact Or.inr (Or.inl ⟨i₁, Sym2.mem_mk_left _ _⟩)
      · exact Or.inr (Or.inr ⟨i₁, Sym2.mem_mk_left _ _⟩)
    · cases g₂
      · exact Or.inl (Or.inr (Or.inl ⟨i₂, x, Sym2.eq_swap⟩))
      · exact Or.inl (Or.inr (Or.inr (Or.inl ⟨i₂, x, Sym2.eq_swap⟩)))
      · exact Or.inr (Or.inl ⟨i₂, Sym2.mem_mk_right _ _⟩)
      · exact Or.inr (Or.inr ⟨i₂, Sym2.mem_mk_right _ _⟩)
    · exact Or.inl (Or.inr (Or.inr (Or.inr ⟨x, y, rfl⟩)))

private lemma not_isCEdge_and_isDEdge {k : ℕ} (e : Sym2 (CounterexampleVertex k))
    (he : e ∈ (counterexampleGraph k).edgeFinset) :
    ¬ (isCEdge e ∧ isDEdge e) := by
  rintro ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
  induction e using Sym2.ind with
  | _ u w =>
    have hadj : (counterexampleGraph k).Adj u w := SimpleGraph.mem_edgeFinset.mp he
    simp only [Sym2.mem_iff] at hi hj
    rcases hi with rfl | rfl <;> rcases hj with hj | hj <;> cases hj <;> simp at hadj

private lemma not_isCD_of_nonCD {k : ℕ} (e : Sym2 (CounterexampleVertex k))
    (h : isABEdge e ∨ isAAncEdge e ∨ isBAncEdge e ∨ isAncAncEdge e) :
    ¬ (isCEdge e ∨ isDEdge e) := by
  rintro (⟨i, hi⟩ | ⟨i, hi⟩) <;>
    rcases h with ⟨a, b, rfl⟩ | ⟨a, y, rfl⟩ | ⟨b, y, rfl⟩ | ⟨x, y, rfl⟩ <;>
    simp at hi

private lemma card_mono_AB {k : ℕ} (hk : 3 ≤ k) (ρ : CounterexampleVertex k → Fin k)
    (hall : ∀ v : CoreVertex, isAllowedColor hk v (ρ (Sum.inl v))) :
    #(((counterexampleGraph k).edgeFinset.filter
        (isMonochromaticEdge (counterexampleGraph k) ρ)).filter isABEdge) +
      #((Finset.univ : Finset (Fin 4)).filter fun i ↦
        coreHasColorZero hk ρ .A i ∧ coreHasColorZero hk ρ .B i) =
      #((Finset.univ : Finset (Fin 4)).filter (coreHasColorZero hk ρ .A)) *
        #((Finset.univ : Finset (Fin 4)).filter (coreHasColorZero hk ρ .B)) := by
  classical
  let E_AB := ((counterexampleGraph k).edgeFinset.filter
    (isMonochromaticEdge (counterexampleGraph k) ρ)).filter isABEdge
  let P := (Finset.univ.filter (coreHasColorZero hk ρ .A)) ×ˢ
    (Finset.univ.filter (coreHasColorZero hk ρ .B))
  have hbij_off : #E_AB = #(P.filter fun p : Fin 4 × Fin 4 ↦ p.1 ≠ p.2) := by
    symm
    refine Finset.card_bij (fun p _ ↦ s(Sum.inl (.A, p.1), Sum.inl (.B, p.2))) ?_ ?_ ?_
    · intro p hp
      obtain ⟨hpP, hne⟩ := Finset.mem_filter.mp hp
      obtain ⟨ha, hb⟩ := Finset.mem_product.mp hpP
      have ha0 : ρ (Sum.inl (.A, p.1)) = ⟨0, by omega⟩ := (Finset.mem_filter.mp ha).2
      have hb0 : ρ (Sum.inl (.B, p.2)) = ⟨0, by omega⟩ := (Finset.mem_filter.mp hb).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨?_, ?_⟩, ⟨p.1, p.2, rfl⟩⟩
      · exact SimpleGraph.mem_edgeFinset.mpr
          ((counterexampleGraph_adj_core_core k (.A, p.1) (.B, p.2)).mpr hne)
      · exact (isMonochromaticEdge_sdiff (counterexampleGraph k) ρ _ _).mpr (ha0.trans hb0.symm)
    · intro p₁ _ p₂ _ h
      rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, _⟩
      · exact Prod.ext (Prod.mk.inj (Sum.inl.inj h1)).2 (Prod.mk.inj (Sum.inl.inj h2)).2
      · cases (Prod.mk.inj (Sum.inl.inj h1)).1
    · intro e he
      obtain ⟨he', i, j, rfl⟩ := Finset.mem_filter.mp he
      obtain ⟨hedge, hmono⟩ := Finset.mem_filter.mp he'
      have hne : i ≠ j :=
        (counterexampleGraph_adj_core_core k (.A, i) (.B, j)).mp
          (SimpleGraph.mem_edgeFinset.mp hedge)
      have heq : ρ (Sum.inl (.A, i)) = ρ (Sum.inl (.B, j)) :=
        (isMonochromaticEdge_sdiff (counterexampleGraph k) ρ _ _).mp hmono
      have ha0 : coreHasColorZero hk ρ .A i := by
        rcases (isAllowedColor_iff hk (.A, i) _).mp (hall (.A, i)) with h0 | h2
        · simpa [coreHasColorZero] using h0
        · simp only [tauColoring_inl_A] at h2
          rcases (isAllowedColor_iff hk (.B, j) _).mp (hall (.B, j)) with h1 | h0
          · simp only [sigmaColoring_inl_B] at h1
            simp [h2, h1, Fin.ext_iff] at heq
          · simp only [tauColoring_inl_B] at h0
            simp [h2, h0, Fin.ext_iff] at heq
      have hb0 : coreHasColorZero hk ρ .B j := by
        rcases (isAllowedColor_iff hk (.B, j) _).mp (hall (.B, j)) with h1 | h0
        · simp only [sigmaColoring_inl_B] at h1
          have ha0' : ρ (Sum.inl (.A, i)) = ⟨0, by omega⟩ := ha0
          simp [ha0', h1, Fin.ext_iff] at heq
        · simpa [coreHasColorZero] using h0
      refine ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, hne⟩, rfl⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha0⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb0⟩
  have hbij_diag :
      #(P.filter fun p : Fin 4 × Fin 4 ↦ ¬ p.1 ≠ p.2) =
        #((Finset.univ : Finset (Fin 4)).filter fun i ↦
          coreHasColorZero hk ρ .A i ∧ coreHasColorZero hk ρ .B i) := by
    symm
    refine Finset.card_bij (fun i _ ↦ (i, i)) ?_ ?_ ?_
    · intro i hi
      obtain ⟨ha, hb⟩ := (Finset.mem_filter.mp hi).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, not_not.mpr rfl⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩
    · intro i₁ _ i₂ _ h
      exact (Prod.mk.inj h).1
    · intro p hp
      obtain ⟨hpP, heq⟩ := Finset.mem_filter.mp hp
      rw [not_not] at heq
      obtain ⟨ha, hb⟩ := Finset.mem_product.mp hpP
      have ha' := (Finset.mem_filter.mp ha).2
      have hb' := (Finset.mem_filter.mp hb).2
      rw [← heq] at hb'
      exact ⟨p.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha', hb'⟩, Prod.ext rfl heq⟩
  have hsum : #(P.filter fun p : Fin 4 × Fin 4 ↦ p.1 ≠ p.2) +
      #(P.filter fun p : Fin 4 × Fin 4 ↦ ¬ p.1 ≠ p.2) = #P := by
    simp only [Finset.card_filter, ← Finset.sum_add_distrib]
    have h1 : ∀ p ∈ P, (if p.1 ≠ p.2 then 1 else 0) + (if ¬ p.1 ≠ p.2 then 1 else 0) = 1 := by
      intro p _
      by_cases hp : p.1 ≠ p.2 <;> simp [hp]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one]
  rw [hbij_off, ← hbij_diag, hsum, Finset.card_product]

private lemma card_mono_AAnc {k : ℕ} (hk : 3 ≤ k) (ρ : CounterexampleVertex k → Fin k)
    (hanc : ∀ (j : Fin k) (m : Fin 25), ρ (Sum.inr (j, m)) = j)
    (hall : ∀ v : CoreVertex, isAllowedColor hk v (ρ (Sum.inl v))) :
    #(((counterexampleGraph k).edgeFinset.filter
        (isMonochromaticEdge (counterexampleGraph k) ρ)).filter isAAncEdge) =
      3 * #((Finset.univ : Finset (Fin 4)).filter fun i ↦ ¬ coreHasColorZero hk ρ .A i) := by
  classical
  have hk2 : 2 < k := by omega
  let S := ((Finset.univ : Finset (Fin 4)).filter fun i ↦ ¬ coreHasColorZero hk ρ .A i) ×ˢ
    ((Finset.univ : Finset (Fin 25)).filter fun m ↦ m.1 < 3)
  have hbij :
      #(((counterexampleGraph k).edgeFinset.filter
          (isMonochromaticEdge (counterexampleGraph k) ρ)).filter isAAncEdge) = #S := by
    symm
    refine Finset.card_bij
      (fun p _ ↦ s(Sum.inl (.A, p.1), Sum.inr (⟨2, hk2⟩, p.2))) ?_ ?_ ?_
    · intro p hp
      obtain ⟨hi, hm⟩ := Finset.mem_product.mp hp
      have ha2 : ρ (Sum.inl (.A, p.1)) = ⟨2, hk2⟩ :=
        (not_coreHasColorZero_A hk (hall (.A, p.1))).mp (Finset.mem_filter.mp hi).2
      have hm3 : p.2.1 < anchorThreshold .A ⟨2, hk2⟩ := by
        simpa using (Finset.mem_filter.mp hm).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨?_, ?_⟩, ⟨p.1, (⟨2, hk2⟩, p.2), rfl⟩⟩
      · exact SimpleGraph.mem_edgeFinset.mpr
          ((counterexampleGraph_adj_core_anchor k (.A, p.1) (⟨2, hk2⟩, p.2)).mpr hm3)
      · exact (isMonochromaticEdge_sdiff (counterexampleGraph k) ρ _ _).mpr
          (ha2.trans (hanc ⟨2, hk2⟩ p.2).symm)
    · intro p₁ _ p₂ _ h
      rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, _⟩
      · exact Prod.ext (Prod.mk.inj (Sum.inl.inj h1)).2 (Prod.mk.inj (Sum.inr.inj h2)).2
      · cases h1
    · intro e he
      obtain ⟨he', i, ⟨j, m⟩, rfl⟩ := Finset.mem_filter.mp he
      obtain ⟨hedge, hmono⟩ := Finset.mem_filter.mp he'
      have hadj : m.1 < anchorThreshold .A j :=
        (counterexampleGraph_adj_core_anchor k (.A, i) (j, m)).mp
          (SimpleGraph.mem_edgeFinset.mp hedge)
      have heq : ρ (Sum.inl (.A, i)) = j := by
        simpa [hanc j m] using (isMonochromaticEdge_sdiff (counterexampleGraph k) ρ _ _).mp hmono
      have hj : j = ⟨2, hk2⟩ := by
        rcases (isAllowedColor_iff hk (.A, i) _).mp (hall (.A, i)) with h0 | h2
        · simp only [sigmaColoring_inl_A] at h0
          rw [h0] at heq
          subst heq
          simp at hadj
        · simp only [tauColoring_inl_A] at h2
          exact heq.symm.trans h2
      have hna : ¬ coreHasColorZero hk ρ .A i :=
        (not_coreHasColorZero_A hk (hall (.A, i))).mpr (heq.trans hj)
      have hm3 : m.1 < 3 := by
        rw [hj] at hadj
        simpa using hadj
      refine ⟨(i, m), Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hna⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm3⟩
      · rw [hj]
  have h3 : #((Finset.univ : Finset (Fin 25)).filter fun m ↦ m.1 < 3) =
      #(Finset.univ : Finset (Fin 3)) := by
    refine Finset.card_bij (fun m hm ↦ (⟨m.1, (Finset.mem_filter.mp hm).2⟩ : Fin 3))
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
      (fun r _ ↦ ⟨⟨r.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, r.2⟩, rfl⟩)
  rw [hbij, Finset.card_product, h3, Finset.card_univ, Fintype.card_fin, mul_comm]

private lemma card_mono_BAnc {k : ℕ} (hk : 3 ≤ k) (ρ : CounterexampleVertex k → Fin k)
    (hanc : ∀ (j : Fin k) (m : Fin 25), ρ (Sum.inr (j, m)) = j)
    (hall : ∀ v : CoreVertex, isAllowedColor hk v (ρ (Sum.inl v))) :
    #(((counterexampleGraph k).edgeFinset.filter
        (isMonochromaticEdge (counterexampleGraph k) ρ)).filter isBAncEdge) =
      #((Finset.univ : Finset (Fin 4)).filter fun i ↦ ¬ coreHasColorZero hk ρ .B i) := by
  classical
  have hk1 : 1 < k := by omega
  let S := ((Finset.univ : Finset (Fin 4)).filter fun i ↦ ¬ coreHasColorZero hk ρ .B i) ×ˢ
    ((Finset.univ : Finset (Fin 25)).filter fun m ↦ m.1 < 1)
  have hbij :
      #(((counterexampleGraph k).edgeFinset.filter
          (isMonochromaticEdge (counterexampleGraph k) ρ)).filter isBAncEdge) = #S := by
    symm
    refine Finset.card_bij
      (fun p _ ↦ s(Sum.inl (.B, p.1), Sum.inr (⟨1, hk1⟩, p.2))) ?_ ?_ ?_
    · intro p hp
      obtain ⟨hi, hm⟩ := Finset.mem_product.mp hp
      have hb1 : ρ (Sum.inl (.B, p.1)) = ⟨1, hk1⟩ :=
        (not_coreHasColorZero_B hk (hall (.B, p.1))).mp (Finset.mem_filter.mp hi).2
      have hm1 : p.2.1 < anchorThreshold .B ⟨1, hk1⟩ := by
        simpa using (Finset.mem_filter.mp hm).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨?_, ?_⟩, ⟨p.1, (⟨1, hk1⟩, p.2), rfl⟩⟩
      · exact SimpleGraph.mem_edgeFinset.mpr
          ((counterexampleGraph_adj_core_anchor k (.B, p.1) (⟨1, hk1⟩, p.2)).mpr hm1)
      · exact (isMonochromaticEdge_sdiff (counterexampleGraph k) ρ _ _).mpr
          (hb1.trans (hanc ⟨1, hk1⟩ p.2).symm)
    · intro p₁ _ p₂ _ h
      rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, _⟩
      · exact Prod.ext (Prod.mk.inj (Sum.inl.inj h1)).2 (Prod.mk.inj (Sum.inr.inj h2)).2
      · cases h1
    · intro e he
      obtain ⟨he', i, ⟨j, m⟩, rfl⟩ := Finset.mem_filter.mp he
      obtain ⟨hedge, hmono⟩ := Finset.mem_filter.mp he'
      have hadj : m.1 < anchorThreshold .B j :=
        (counterexampleGraph_adj_core_anchor k (.B, i) (j, m)).mp
          (SimpleGraph.mem_edgeFinset.mp hedge)
      have heq : ρ (Sum.inl (.B, i)) = j := by
        simpa [hanc j m] using (isMonochromaticEdge_sdiff (counterexampleGraph k) ρ _ _).mp hmono
      have hj : j = ⟨1, hk1⟩ := by
        rcases (isAllowedColor_iff hk (.B, i) _).mp (hall (.B, i)) with h1 | h0
        · simp only [sigmaColoring_inl_B] at h1
          exact heq.symm.trans h1
        · simp only [tauColoring_inl_B] at h0
          rw [h0] at heq
          subst heq
          simp at hadj
      have hnb : ¬ coreHasColorZero hk ρ .B i :=
        (not_coreHasColorZero_B hk (hall (.B, i))).mpr (heq.trans hj)
      have hm1 : m.1 < 1 := by
        rw [hj] at hadj
        simpa using hadj
      refine ⟨(i, m), Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnb⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm1⟩
      · rw [hj]
  have h1 : #((Finset.univ : Finset (Fin 25)).filter fun m ↦ m.1 < 1) =
      #(Finset.univ : Finset (Fin 1)) := by
    refine Finset.card_bij (fun m hm ↦ (⟨m.1, (Finset.mem_filter.mp hm).2⟩ : Fin 1))
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
      (fun r _ ↦ ⟨⟨r.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, r.2⟩, rfl⟩)
  rw [hbij, Finset.card_product, h1, Finset.card_univ, Fintype.card_fin, mul_one]

private lemma card_mono_AncAnc {k : ℕ} (ρ : CounterexampleVertex k → Fin k)
    (hanc : ∀ (j : Fin k) (m : Fin 25), ρ (Sum.inr (j, m)) = j) :
    #(((counterexampleGraph k).edgeFinset.filter
        (isMonochromaticEdge (counterexampleGraph k) ρ)).filter isAncAncEdge) = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro e he hanc_e
  obtain ⟨hedge, hmono⟩ := Finset.mem_filter.mp he
  rcases hanc_e with ⟨x, y, rfl⟩
  have hadj : x.1 ≠ y.1 :=
    (counterexampleGraph_adj_anchor_anchor k x y).mp (SimpleGraph.mem_edgeFinset.mp hedge)
  have heq : x.1 = y.1 := by
    simpa [hanc] using (isMonochromaticEdge_sdiff (counterexampleGraph k) ρ _ _).mp hmono
  exact hadj heq

private lemma card_mono_C {k : ℕ} (ρ : CounterexampleVertex k → Fin k) :
    #(((counterexampleGraph k).edgeFinset.filter
        (isMonochromaticEdge (counterexampleGraph k) ρ)).filter isCEdge) =
      ∑ i : Fin 4, colorNeighborCount (counterexampleGraph k) ρ
        (Sum.inl (.C, i)) (ρ (Sum.inl (.C, i))) := by
  classical
  let E_C := ((counterexampleGraph k).edgeFinset.filter
    (isMonochromaticEdge (counterexampleGraph k) ρ)).filter isCEdge
  let S := (Finset.univ : Finset (Fin 4)).sigma fun i ↦
    ((counterexampleGraph k).neighborFinset (Sum.inl (.C, i))).filter fun w ↦
      ρ w = ρ (Sum.inl (.C, i))
  have hbij : #E_C = #S := by
    symm
    refine Finset.card_bij (fun p _ ↦ s(Sum.inl (.C, p.1), p.2)) ?_ ?_ ?_
    · intro p hp
      obtain ⟨_, hw⟩ := Finset.mem_sigma.mp hp
      obtain ⟨hadj, hcol⟩ := Finset.mem_filter.mp hw
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨?_, ?_⟩, ⟨p.1, Sym2.mem_mk_left _ _⟩⟩
      · exact SimpleGraph.mem_edgeFinset.mpr
          (((counterexampleGraph k).mem_neighborFinset (Sum.inl (.C, p.1)) p.2).mp hadj)
      · exact (isMonochromaticEdge_sdiff (counterexampleGraph k) ρ _ _).mpr hcol.symm
    · intro p₁ hp₁ p₂ hp₂ h
      have hadj₁ : (counterexampleGraph k).Adj (Sum.inl (.C, p₁.1)) p₁.2 :=
        ((counterexampleGraph k).mem_neighborFinset (Sum.inl (.C, p₁.1)) p₁.2).mp
          (Finset.mem_filter.mp (Finset.mem_sigma.mp hp₁).2).1
      rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨_, h2⟩
      · exact Sigma.ext (Prod.mk.inj (Sum.inl.inj h1)).2 (heq_of_eq h2)
      · rw [h2] at hadj₁
        simp at hadj₁
    · intro e he
      obtain ⟨he', i, hi⟩ := Finset.mem_filter.mp he
      obtain ⟨hedge, hmono⟩ := Finset.mem_filter.mp he'
      induction e using Sym2.ind with
      | _ u w =>
        have hadj : (counterexampleGraph k).Adj u w := SimpleGraph.mem_edgeFinset.mp hedge
        have heq : ρ u = ρ w := (isMonochromaticEdge_sdiff (counterexampleGraph k) ρ u w).mp hmono
        simp only [Sym2.mem_iff] at hi
        rcases hi with rfl | rfl
        · refine ⟨⟨i, w⟩,
            Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨?_, ?_⟩⟩, rfl⟩
          · exact ((counterexampleGraph k).mem_neighborFinset (Sum.inl (.C, i)) w).mpr hadj
          · exact heq.symm
        · refine ⟨⟨i, u⟩,
            Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨?_, ?_⟩⟩,
            Sym2.eq_swap⟩
          · exact ((counterexampleGraph k).mem_neighborFinset (Sum.inl (.C, i)) u).mpr hadj.symm
          · exact heq
  rw [hbij, Finset.card_sigma]
  rfl

private lemma card_mono_D {k : ℕ} (ρ : CounterexampleVertex k → Fin k) :
    #(((counterexampleGraph k).edgeFinset.filter
        (isMonochromaticEdge (counterexampleGraph k) ρ)).filter isDEdge) =
      ∑ i : Fin 4, colorNeighborCount (counterexampleGraph k) ρ
        (Sum.inl (.D, i)) (ρ (Sum.inl (.D, i))) := by
  classical
  let E_D := ((counterexampleGraph k).edgeFinset.filter
    (isMonochromaticEdge (counterexampleGraph k) ρ)).filter isDEdge
  let S := (Finset.univ : Finset (Fin 4)).sigma fun i ↦
    ((counterexampleGraph k).neighborFinset (Sum.inl (.D, i))).filter fun w ↦
      ρ w = ρ (Sum.inl (.D, i))
  have hbij : #E_D = #S := by
    symm
    refine Finset.card_bij (fun p _ ↦ s(Sum.inl (.D, p.1), p.2)) ?_ ?_ ?_
    · intro p hp
      obtain ⟨_, hw⟩ := Finset.mem_sigma.mp hp
      obtain ⟨hadj, hcol⟩ := Finset.mem_filter.mp hw
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨?_, ?_⟩, ⟨p.1, Sym2.mem_mk_left _ _⟩⟩
      · exact SimpleGraph.mem_edgeFinset.mpr
          (((counterexampleGraph k).mem_neighborFinset (Sum.inl (.D, p.1)) p.2).mp hadj)
      · exact (isMonochromaticEdge_sdiff (counterexampleGraph k) ρ _ _).mpr hcol.symm
    · intro p₁ hp₁ p₂ hp₂ h
      have hadj₁ : (counterexampleGraph k).Adj (Sum.inl (.D, p₁.1)) p₁.2 :=
        ((counterexampleGraph k).mem_neighborFinset (Sum.inl (.D, p₁.1)) p₁.2).mp
          (Finset.mem_filter.mp (Finset.mem_sigma.mp hp₁).2).1
      rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨_, h2⟩
      · exact Sigma.ext (Prod.mk.inj (Sum.inl.inj h1)).2 (heq_of_eq h2)
      · rw [h2] at hadj₁
        simp at hadj₁
    · intro e he
      obtain ⟨he', i, hi⟩ := Finset.mem_filter.mp he
      obtain ⟨hedge, hmono⟩ := Finset.mem_filter.mp he'
      induction e using Sym2.ind with
      | _ u w =>
        have hadj : (counterexampleGraph k).Adj u w := SimpleGraph.mem_edgeFinset.mp hedge
        have heq : ρ u = ρ w := (isMonochromaticEdge_sdiff (counterexampleGraph k) ρ u w).mp hmono
        simp only [Sym2.mem_iff] at hi
        rcases hi with rfl | rfl
        · refine ⟨⟨i, w⟩,
            Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨?_, ?_⟩⟩, rfl⟩
          · exact ((counterexampleGraph k).mem_neighborFinset (Sum.inl (.D, i)) w).mpr hadj
          · exact heq.symm
        · refine ⟨⟨i, u⟩,
            Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨?_, ?_⟩⟩,
            Sym2.eq_swap⟩
          · exact ((counterexampleGraph k).mem_neighborFinset (Sum.inl (.D, i)) u).mpr hadj.symm
          · exact heq
  rw [hbij, Finset.card_sigma]
  rfl

private lemma monoEdgeCount_eq_six_parts {k : ℕ} (ρ : CounterexampleVertex k → Fin k) :
    monoEdgeCount (counterexampleGraph k) ρ =
      #(((counterexampleGraph k).edgeFinset.filter
          (isMonochromaticEdge (counterexampleGraph k) ρ)).filter isABEdge) +
      #(((counterexampleGraph k).edgeFinset.filter
          (isMonochromaticEdge (counterexampleGraph k) ρ)).filter isAAncEdge) +
      #(((counterexampleGraph k).edgeFinset.filter
          (isMonochromaticEdge (counterexampleGraph k) ρ)).filter isBAncEdge) +
      #(((counterexampleGraph k).edgeFinset.filter
          (isMonochromaticEdge (counterexampleGraph k) ρ)).filter isAncAncEdge) +
      #(((counterexampleGraph k).edgeFinset.filter
          (isMonochromaticEdge (counterexampleGraph k) ρ)).filter isCEdge) +
      #(((counterexampleGraph k).edgeFinset.filter
          (isMonochromaticEdge (counterexampleGraph k) ρ)).filter isDEdge) := by
  classical
  let E := (counterexampleGraph k).edgeFinset.filter (isMonochromaticEdge (counterexampleGraph k) ρ)
  have h1 : E = (E.filter fun e ↦ isABEdge e ∨ isAAncEdge e ∨ isBAncEdge e ∨ isAncAncEdge e) ∪
      (E.filter fun e ↦ isCEdge e ∨ isDEdge e) := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_union]
    constructor
    · intro he
      rcases edgeFinset_partition e (Finset.mem_filter.mp he).1 with h | h
      · exact Or.inl ⟨he, h⟩
      · exact Or.inr ⟨he, h⟩
    · rintro (⟨he, _⟩ | ⟨he, _⟩) <;> exact he
  have hd1 : Disjoint
      (E.filter fun e ↦ isABEdge e ∨ isAAncEdge e ∨ isBAncEdge e ∨ isAncAncEdge e)
      (E.filter fun e ↦ isCEdge e ∨ isDEdge e) := by
    rw [Finset.disjoint_left]
    intro e he₁ he₂
    exact not_isCD_of_nonCD e (Finset.mem_filter.mp he₁).2 (Finset.mem_filter.mp he₂).2
  have hCD : (E.filter fun e ↦ isCEdge e ∨ isDEdge e) = E.filter isCEdge ∪ E.filter isDEdge := by
    ext e; simp only [Finset.mem_filter, Finset.mem_union]; tauto
  have hdCD : Disjoint (E.filter isCEdge) (E.filter isDEdge) := by
    rw [Finset.disjoint_left]
    intro e he₁ he₂
    have hedge : e ∈ (counterexampleGraph k).edgeFinset :=
      (Finset.mem_filter.mp (Finset.mem_filter.mp he₁).1).1
    exact not_isCEdge_and_isDEdge e hedge
      ⟨(Finset.mem_filter.mp he₁).2, (Finset.mem_filter.mp he₂).2⟩
  have hnonCD : (E.filter fun e ↦ isABEdge e ∨ isAAncEdge e ∨ isBAncEdge e ∨ isAncAncEdge e) =
      E.filter isABEdge ∪ E.filter isAAncEdge ∪ E.filter isBAncEdge ∪ E.filter isAncAncEdge := by
    ext e; simp only [Finset.mem_filter, Finset.mem_union]; tauto
  have hd_AB : Disjoint (E.filter isABEdge)
      (E.filter isAAncEdge ∪ E.filter isBAncEdge ∪ E.filter isAncAncEdge) := by
    rw [Finset.disjoint_left]
    intro e he₁ he₂
    rcases (Finset.mem_filter.mp he₁).2 with ⟨a, b, rfl⟩
    simp only [Finset.mem_union, Finset.mem_filter] at he₂
    rcases he₂ with (⟨_, a', y, h⟩ | ⟨_, b', y, h⟩) | ⟨_, x, y, h⟩
    · rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩
      · cases h2
      · cases h1
    · rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩
      · cases h2
      · cases h1
    · rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> cases h1
  have hd_AAnc : Disjoint (E.filter isAAncEdge) (E.filter isBAncEdge ∪ E.filter isAncAncEdge) := by
    rw [Finset.disjoint_left]
    intro e he₁ he₂
    rcases (Finset.mem_filter.mp he₁).2 with ⟨a, y, rfl⟩;
    simp only [Finset.mem_union, Finset.mem_filter] at he₂
    rcases he₂ with ⟨_, b', y', h⟩ | ⟨_, x, y', h⟩
    · rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> cases h1
    · rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> cases h1
  have hd_BAnc : Disjoint (E.filter isBAncEdge) (E.filter isAncAncEdge) := by
    rw [Finset.disjoint_left]
    intro e he₁ he₂
    rcases (Finset.mem_filter.mp he₁).2 with ⟨b, y, rfl⟩
    rcases (Finset.mem_filter.mp he₂).2 with ⟨x, y', h⟩
    rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> cases h1
  rw [monoEdgeCount_def]
  change #E = _
  rw [h1, Finset.card_union_of_disjoint hd1, hCD, Finset.card_union_of_disjoint hdCD, hnonCD]
  simp only [Finset.union_assoc] at hd_AB ⊢
  rw [Finset.card_union_of_disjoint hd_AB, Finset.card_union_of_disjoint hd_AAnc,
    Finset.card_union_of_disjoint hd_BAnc]
  ring

private lemma colorNeighborCount_C_color1 {k : ℕ} (hk : 3 ≤ k)
    (ρ : CounterexampleVertex k → Fin k)
    (hanc : ∀ (j : Fin k) (m : Fin 25), ρ (Sum.inr (j, m)) = j)
    (hall : ∀ v : CoreVertex, isAllowedColor hk v (ρ (Sum.inl v))) (i : Fin 4) :
    colorNeighborCount (counterexampleGraph k) ρ (Sum.inl (.C, i)) ⟨1, by omega⟩ =
      (if ¬ coreHasColorZero hk ρ .B i then 1 else 0) +
        (if ¬ coreHasColorZero hk ρ .B (corePerm i) then 1 else 0) := by
  rw [colorNeighborCount_inl_eq ρ hanc]
  have hanc0 : anchorThreshold .C (⟨1, by omega⟩ : Fin k) = 0 :=
    anchorThreshold_one .C _ rfl
  rw [hanc0, add_zero]
  have hsum : #(Finset.univ.filter fun y : CoreVertex ↦
      coreAdj (.C, i) y ∧ ρ (Sum.inl y) = ⟨1, by omega⟩) =
      #((Finset.univ : Finset (Fin 4)).filter fun j ↦
        coreAdj (.C, i) (.A, j) ∧ ρ (Sum.inl (.A, j)) = ⟨1, by omega⟩) +
      #((Finset.univ : Finset (Fin 4)).filter fun j ↦
        coreAdj (.C, i) (.B, j) ∧ ρ (Sum.inl (.B, j)) = ⟨1, by omega⟩) +
      #((Finset.univ : Finset (Fin 4)).filter fun j ↦
        coreAdj (.C, i) (.C, j) ∧ ρ (Sum.inl (.C, j)) = ⟨1, by omega⟩) +
      #((Finset.univ : Finset (Fin 4)).filter fun j ↦
        coreAdj (.C, i) (.D, j) ∧ ρ (Sum.inl (.D, j)) = ⟨1, by omega⟩) := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    change ∑ g ∈ ({.A, .B, .C, .D} : Finset CoreGroup), _ = _
    simp [Finset.card_filter]
  rw [hsum]
  have hA : #((Finset.univ : Finset (Fin 4)).filter fun j ↦
      coreAdj (.C, i) (.A, j) ∧ ρ (Sum.inl (.A, j)) = ⟨1, by omega⟩) = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro j _ ⟨_, hc⟩
    rcases (isAllowedColor_iff hk (.A, j) _).mp (hall (.A, j)) with h0 | h2
    · simp only [sigmaColoring_inl_A] at h0; simp [h0, Fin.ext_iff] at hc
    · simp only [tauColoring_inl_A] at h2; simp [h2, Fin.ext_iff] at hc
  have hC : #((Finset.univ : Finset (Fin 4)).filter fun j ↦
      coreAdj (.C, i) (.C, j) ∧ ρ (Sum.inl (.C, j)) = ⟨1, by omega⟩) = 0 := by simp
  have hD : #((Finset.univ : Finset (Fin 4)).filter fun j ↦
      coreAdj (.C, i) (.D, j) ∧ ρ (Sum.inl (.D, j)) = ⟨1, by omega⟩) = 0 := by simp
  have hB : #((Finset.univ : Finset (Fin 4)).filter fun j ↦
      coreAdj (.C, i) (.B, j) ∧ ρ (Sum.inl (.B, j)) = ⟨1, by omega⟩) =
      (if ¬ coreHasColorZero hk ρ .B i then 1 else 0) +
        (if ¬ coreHasColorZero hk ρ .B (corePerm i) then 1 else 0) := by
    have hfilt : ((Finset.univ : Finset (Fin 4)).filter fun j ↦
        coreAdj (.C, i) (.B, j) ∧ ρ (Sum.inl (.B, j)) = ⟨1, by omega⟩) =
        ({i, corePerm i} : Finset (Fin 4)).filter fun j ↦ ¬ coreHasColorZero hk ρ .B j := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, coreAdj_C_B, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro ⟨hj, hc⟩
        exact ⟨hj, (not_coreHasColorZero_B hk (hall (.B, j))).mpr hc⟩
      · rintro ⟨hj, hnb⟩
        exact ⟨hj, (not_coreHasColorZero_B hk (hall (.B, j))).mp hnb⟩
    rw [hfilt, Finset.filter_insert, Finset.filter_singleton]
    by_cases hi : ¬ coreHasColorZero hk ρ .B i <;>
      by_cases hpi : ¬ coreHasColorZero hk ρ .B (corePerm i) <;>
      simp [hi, hpi, (corePerm_ne i).symm]
  rw [hA, hB, hC, hD]
  omega

private lemma colorNeighborCount_C_color2 {k : ℕ} (hk : 3 ≤ k)
    (ρ : CounterexampleVertex k → Fin k)
    (hanc : ∀ (j : Fin k) (m : Fin 25), ρ (Sum.inr (j, m)) = j)
    (hall : ∀ v : CoreVertex, isAllowedColor hk v (ρ (Sum.inl v))) (i : Fin 4) :
    colorNeighborCount (counterexampleGraph k) ρ (Sum.inl (.C, i)) ⟨2, by omega⟩ =
      1 + (if ¬ coreHasColorZero hk ρ .A i then 1 else 0) := by
  rw [colorNeighborCount_inl_eq ρ hanc]
  have hanc1 : anchorThreshold .C (⟨2, by omega⟩ : Fin k) = 1 :=
    anchorThreshold_two .C _ rfl
  rw [hanc1, add_comm]
  congr 1
  have hsum : #(Finset.univ.filter fun y : CoreVertex ↦
      coreAdj (.C, i) y ∧ ρ (Sum.inl y) = ⟨2, by omega⟩) =
      #((Finset.univ : Finset (Fin 4)).filter fun j ↦
        coreAdj (.C, i) (.A, j) ∧ ρ (Sum.inl (.A, j)) = ⟨2, by omega⟩) +
      #((Finset.univ : Finset (Fin 4)).filter fun j ↦
        coreAdj (.C, i) (.B, j) ∧ ρ (Sum.inl (.B, j)) = ⟨2, by omega⟩) +
      #((Finset.univ : Finset (Fin 4)).filter fun j ↦
        coreAdj (.C, i) (.C, j) ∧ ρ (Sum.inl (.C, j)) = ⟨2, by omega⟩) +
      #((Finset.univ : Finset (Fin 4)).filter fun j ↦
        coreAdj (.C, i) (.D, j) ∧ ρ (Sum.inl (.D, j)) = ⟨2, by omega⟩) := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    change ∑ g ∈ ({.A, .B, .C, .D} : Finset CoreGroup), _ = _
    simp [Finset.card_filter]
  rw [hsum]
  have hB : #((Finset.univ : Finset (Fin 4)).filter fun j ↦
      coreAdj (.C, i) (.B, j) ∧ ρ (Sum.inl (.B, j)) = ⟨2, by omega⟩) = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro j _ ⟨_, hc⟩
    rcases (isAllowedColor_iff hk (.B, j) _).mp (hall (.B, j)) with h1 | h0
    · simp only [sigmaColoring_inl_B] at h1; simp [h1, Fin.ext_iff] at hc
    · simp only [tauColoring_inl_B] at h0; simp [h0, Fin.ext_iff] at hc
  have hC : #((Finset.univ : Finset (Fin 4)).filter fun j ↦
      coreAdj (.C, i) (.C, j) ∧ ρ (Sum.inl (.C, j)) = ⟨2, by omega⟩) = 0 := by simp
  have hD : #((Finset.univ : Finset (Fin 4)).filter fun j ↦
      coreAdj (.C, i) (.D, j) ∧ ρ (Sum.inl (.D, j)) = ⟨2, by omega⟩) = 0 := by simp
  have hA : #((Finset.univ : Finset (Fin 4)).filter fun j ↦
      coreAdj (.C, i) (.A, j) ∧ ρ (Sum.inl (.A, j)) = ⟨2, by omega⟩) =
      if ¬ coreHasColorZero hk ρ .A i then 1 else 0 := by
    have hfilt : ((Finset.univ : Finset (Fin 4)).filter fun j ↦
        coreAdj (.C, i) (.A, j) ∧ ρ (Sum.inl (.A, j)) = ⟨2, by omega⟩) =
        ({i} : Finset (Fin 4)).filter fun j ↦ ¬ coreHasColorZero hk ρ .A j := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, coreAdj_C_A, Finset.mem_singleton]
      constructor
      · rintro ⟨hij, hc⟩
        exact ⟨hij.symm, (not_coreHasColorZero_A hk (hall (.A, j))).mpr hc⟩
      · rintro ⟨hij, hna⟩
        exact ⟨hij.symm, (not_coreHasColorZero_A hk (hall (.A, j))).mp hna⟩
    rw [hfilt, Finset.filter_singleton]
    by_cases hi : ¬ coreHasColorZero hk ρ .A i <;> simp [hi]
  rw [hA, hB, hC, hD]
  omega

private lemma card_fin4_filter_not (P : Fin 4 → Prop) [DecidablePred P] :
    #((Finset.univ : Finset (Fin 4)).filter fun i ↦ ¬ P i) =
      4 - #((Finset.univ : Finset (Fin 4)).filter P) := by
  have h4 : #((Finset.univ : Finset (Fin 4)).filter P) +
      #((Finset.univ : Finset (Fin 4)).filter fun i ↦ ¬ P i) = 4 := by
    simp only [Finset.card_filter, ← Finset.sum_add_distrib]
    have h1 : ∀ i ∈ (Finset.univ : Finset (Fin 4)),
        (if P i then 1 else 0) + (if ¬ P i then 1 else 0) = 1 := by
      intro i _; by_cases hi : P i <;> simp [hi]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    rfl
  omega

private lemma mono_C_lower_bound {k : ℕ} (hk : 3 ≤ k)
    (ρ : CounterexampleVertex k → Fin k)
    (hanc : ∀ (j : Fin k) (m : Fin 25), ρ (Sum.inr (j, m)) = j)
    (hall : ∀ v : CoreVertex, isAllowedColor hk v (ρ (Sum.inl v))) :
    2 * (4 - #((Finset.univ : Finset (Fin 4)).filter (coreHasColorZero hk ρ .B))) ≤
      (#((Finset.univ : Finset (Fin 4)).filter (coreHasColorZero hk ρ .A)) -
        #((Finset.univ : Finset (Fin 4)).filter fun i ↦
          coreHasColorZero hk ρ .A i ∧ coreHasColorZero hk ρ .B i)) +
      ∑ i : Fin 4, colorNeighborCount (counterexampleGraph k) ρ
        (Sum.inl (.C, i)) (ρ (Sum.inl (.C, i))) := by
  classical
  have hpoint : ∀ i : Fin 4,
      (if ¬ coreHasColorZero hk ρ .B i then 1 else 0) +
        (if ¬ coreHasColorZero hk ρ .B (corePerm i) then 1 else 0) ≤
        (if coreHasColorZero hk ρ .A i ∧ ¬ coreHasColorZero hk ρ .B i then 1 else 0) +
          colorNeighborCount (counterexampleGraph k) ρ
            (Sum.inl (.C, i)) (ρ (Sum.inl (.C, i))) := by
    intro i
    rcases (isAllowedColor_iff hk (.C, i) _).mp (hall (.C, i)) with h2 | h1
    · simp only [sigmaColoring_inl_C] at h2
      rw [h2, colorNeighborCount_C_color2 hk ρ hanc hall i]
      by_cases ha : coreHasColorZero hk ρ .A i <;>
        by_cases hb : coreHasColorZero hk ρ .B i <;>
        by_cases hpb : coreHasColorZero hk ρ .B (corePerm i) <;>
        simp [ha, hb, hpb]
    · simp only [tauColoring_inl_C] at h1
      rw [h1, colorNeighborCount_C_color1 hk ρ hanc hall i]
      omega
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin 4))) ↦ hpoint i
  simp only [Finset.sum_add_distrib] at hsum
  have hperm : ∑ i : Fin 4, (if ¬ coreHasColorZero hk ρ .B (corePerm i) then 1 else 0) =
      ∑ i : Fin 4, (if ¬ coreHasColorZero hk ρ .B i then 1 else 0) := by
    refine Fintype.sum_bijective corePerm
      ⟨fun i j h ↦ by simpa using congrArg corePerm h, fun i ↦ ⟨corePerm i, corePerm_involutive i⟩⟩
      _ _ fun _ ↦ rfl
  have hnotB : ∑ i : Fin 4, (if ¬ coreHasColorZero hk ρ .B i then 1 else 0) =
      4 - #((Finset.univ : Finset (Fin 4)).filter (coreHasColorZero hk ρ .B)) := by
    rw [← Finset.card_filter]
    exact card_fin4_filter_not (coreHasColorZero hk ρ .B)
  have hdiff :
      ∑ i : Fin 4, (if coreHasColorZero hk ρ .A i ∧ ¬ coreHasColorZero hk ρ .B i then 1 else 0) =
        #((Finset.univ : Finset (Fin 4)).filter (coreHasColorZero hk ρ .A)) -
          #((Finset.univ : Finset (Fin 4)).filter fun i ↦
            coreHasColorZero hk ρ .A i ∧ coreHasColorZero hk ρ .B i) := by
    rw [← Finset.card_filter]
    have hpart : #((Finset.univ : Finset (Fin 4)).filter fun i ↦
          coreHasColorZero hk ρ .A i ∧ coreHasColorZero hk ρ .B i) +
        #((Finset.univ : Finset (Fin 4)).filter fun i ↦
          coreHasColorZero hk ρ .A i ∧ ¬ coreHasColorZero hk ρ .B i) =
        #((Finset.univ : Finset (Fin 4)).filter (coreHasColorZero hk ρ .A)) := by
      simp only [Finset.card_filter, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases ha : coreHasColorZero hk ρ .A i <;>
        by_cases hb : coreHasColorZero hk ρ .B i <;>
        simp [ha, hb]
    omega
  rw [hperm, hnotB, hdiff] at hsum
  omega

private lemma colorNeighborCount_D_color0 {k : ℕ} (hk : 3 ≤ k)
    (ρ : CounterexampleVertex k → Fin k)
    (hanc : ∀ (j : Fin k) (m : Fin 25), ρ (Sum.inr (j, m)) = j) (i : Fin 4) :
    colorNeighborCount (counterexampleGraph k) ρ (Sum.inl (.D, i)) ⟨0, by omega⟩ =
      #((Finset.univ : Finset (Fin 4)).filter (coreHasColorZero hk ρ .A)) +
        (#((Finset.univ : Finset (Fin 4)).filter (coreHasColorZero hk ρ .B)) -
          if coreHasColorZero hk ρ .B i then 1 else 0) := by
  rw [colorNeighborCount_inl_eq ρ hanc]
  have hanc0 : anchorThreshold .D (⟨0, by omega⟩ : Fin k) = 0 :=
    anchorThreshold_zero .D _ rfl
  rw [hanc0, add_zero]
  have hsum : #(Finset.univ.filter fun y : CoreVertex ↦
      coreAdj (.D, i) y ∧ ρ (Sum.inl y) = ⟨0, by omega⟩) =
      #((Finset.univ : Finset (Fin 4)).filter fun j ↦
        coreAdj (.D, i) (.A, j) ∧ ρ (Sum.inl (.A, j)) = ⟨0, by omega⟩) +
      #((Finset.univ : Finset (Fin 4)).filter fun j ↦
        coreAdj (.D, i) (.B, j) ∧ ρ (Sum.inl (.B, j)) = ⟨0, by omega⟩) +
      #((Finset.univ : Finset (Fin 4)).filter fun j ↦
        coreAdj (.D, i) (.C, j) ∧ ρ (Sum.inl (.C, j)) = ⟨0, by omega⟩) +
      #((Finset.univ : Finset (Fin 4)).filter fun j ↦
        coreAdj (.D, i) (.D, j) ∧ ρ (Sum.inl (.D, j)) = ⟨0, by omega⟩) := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    change ∑ g ∈ ({.A, .B, .C, .D} : Finset CoreGroup), _ = _
    simp [Finset.card_filter]
  rw [hsum]
  have hA : #((Finset.univ : Finset (Fin 4)).filter fun j ↦
      coreAdj (.D, i) (.A, j) ∧ ρ (Sum.inl (.A, j)) = ⟨0, by omega⟩) =
      #((Finset.univ : Finset (Fin 4)).filter (coreHasColorZero hk ρ .A)) := by
    congr 1
  have hC : #((Finset.univ : Finset (Fin 4)).filter fun j ↦
      coreAdj (.D, i) (.C, j) ∧ ρ (Sum.inl (.C, j)) = ⟨0, by omega⟩) = 0 := by simp
  have hD : #((Finset.univ : Finset (Fin 4)).filter fun j ↦
      coreAdj (.D, i) (.D, j) ∧ ρ (Sum.inl (.D, j)) = ⟨0, by omega⟩) = 0 := by simp
  have hB : #((Finset.univ : Finset (Fin 4)).filter fun j ↦
      coreAdj (.D, i) (.B, j) ∧ ρ (Sum.inl (.B, j)) = ⟨0, by omega⟩) =
      #((Finset.univ : Finset (Fin 4)).filter (coreHasColorZero hk ρ .B)) -
        if coreHasColorZero hk ρ .B i then 1 else 0 := by
    have hfilt : ((Finset.univ : Finset (Fin 4)).filter fun j ↦
        coreAdj (.D, i) (.B, j) ∧ ρ (Sum.inl (.B, j)) = ⟨0, by omega⟩) =
        ((Finset.univ : Finset (Fin 4)).filter (coreHasColorZero hk ρ .B)).erase i := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, coreAdj_D_B,
        Finset.mem_erase, coreHasColorZero]
      tauto
    rw [hfilt]
    by_cases hbi : coreHasColorZero hk ρ .B i
    · have hmem : i ∈ (Finset.univ : Finset (Fin 4)).filter (coreHasColorZero hk ρ .B) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ i, hbi⟩
      rw [Finset.card_erase_of_mem hmem]
      simp [hbi]
    · have hnmem : i ∉ (Finset.univ : Finset (Fin 4)).filter (coreHasColorZero hk ρ .B) := by
        simp [hbi]
      rw [Finset.erase_eq_of_notMem hnmem]
      simp [hbi]
  rw [hA, hB, hC, hD]
  omega

private lemma colorNeighborCount_D_color1 {k : ℕ} (hk : 3 ≤ k)
    (ρ : CounterexampleVertex k → Fin k)
    (hanc : ∀ (j : Fin k) (m : Fin 25), ρ (Sum.inr (j, m)) = j)
    (hall : ∀ v : CoreVertex, isAllowedColor hk v (ρ (Sum.inl v))) (i : Fin 4) :
    colorNeighborCount (counterexampleGraph k) ρ (Sum.inl (.D, i)) ⟨1, by omega⟩ =
      3 + (4 - #((Finset.univ : Finset (Fin 4)).filter (coreHasColorZero hk ρ .B)) -
        if ¬ coreHasColorZero hk ρ .B i then 1 else 0) := by
  rw [colorNeighborCount_inl_eq ρ hanc]
  have hanc1 : anchorThreshold .D (⟨1, by omega⟩ : Fin k) = 3 :=
    anchorThreshold_one .D _ rfl
  rw [hanc1, add_comm]
  congr 1
  have hsum : #(Finset.univ.filter fun y : CoreVertex ↦
      coreAdj (.D, i) y ∧ ρ (Sum.inl y) = ⟨1, by omega⟩) =
      #((Finset.univ : Finset (Fin 4)).filter fun j ↦
        coreAdj (.D, i) (.A, j) ∧ ρ (Sum.inl (.A, j)) = ⟨1, by omega⟩) +
      #((Finset.univ : Finset (Fin 4)).filter fun j ↦
        coreAdj (.D, i) (.B, j) ∧ ρ (Sum.inl (.B, j)) = ⟨1, by omega⟩) +
      #((Finset.univ : Finset (Fin 4)).filter fun j ↦
        coreAdj (.D, i) (.C, j) ∧ ρ (Sum.inl (.C, j)) = ⟨1, by omega⟩) +
      #((Finset.univ : Finset (Fin 4)).filter fun j ↦
        coreAdj (.D, i) (.D, j) ∧ ρ (Sum.inl (.D, j)) = ⟨1, by omega⟩) := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    change ∑ g ∈ ({.A, .B, .C, .D} : Finset CoreGroup), _ = _
    simp [Finset.card_filter]
  rw [hsum]
  have hA : #((Finset.univ : Finset (Fin 4)).filter fun j ↦
      coreAdj (.D, i) (.A, j) ∧ ρ (Sum.inl (.A, j)) = ⟨1, by omega⟩) = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro j _ ⟨_, hc⟩
    rcases (isAllowedColor_iff hk (.A, j) _).mp (hall (.A, j)) with h0 | h2
    · simp only [sigmaColoring_inl_A] at h0; simp [h0, Fin.ext_iff] at hc
    · simp only [tauColoring_inl_A] at h2; simp [h2, Fin.ext_iff] at hc
  have hC : #((Finset.univ : Finset (Fin 4)).filter fun j ↦
      coreAdj (.D, i) (.C, j) ∧ ρ (Sum.inl (.C, j)) = ⟨1, by omega⟩) = 0 := by simp
  have hD : #((Finset.univ : Finset (Fin 4)).filter fun j ↦
      coreAdj (.D, i) (.D, j) ∧ ρ (Sum.inl (.D, j)) = ⟨1, by omega⟩) = 0 := by simp
  have hB : #((Finset.univ : Finset (Fin 4)).filter fun j ↦
      coreAdj (.D, i) (.B, j) ∧ ρ (Sum.inl (.B, j)) = ⟨1, by omega⟩) =
      4 - #((Finset.univ : Finset (Fin 4)).filter (coreHasColorZero hk ρ .B)) -
        if ¬ coreHasColorZero hk ρ .B i then 1 else 0 := by
    classical
    have hnotB := card_fin4_filter_not (coreHasColorZero hk ρ .B)
    have hfilt : ((Finset.univ : Finset (Fin 4)).filter fun j ↦
        coreAdj (.D, i) (.B, j) ∧ ρ (Sum.inl (.B, j)) = ⟨1, by omega⟩) =
        ((Finset.univ : Finset (Fin 4)).filter fun j ↦ ¬ coreHasColorZero hk ρ .B j).erase i := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, coreAdj_D_B, Finset.mem_erase]
      constructor
      · rintro ⟨hij, hc⟩
        exact ⟨hij.symm, (not_coreHasColorZero_B hk (hall (.B, j))).mpr hc⟩
      · rintro ⟨hij, hnb⟩
        exact ⟨hij.symm, (not_coreHasColorZero_B hk (hall (.B, j))).mp hnb⟩
    rw [hfilt, ← hnotB]
    by_cases hnbi : ¬ coreHasColorZero hk ρ .B i
    · have hmem : i ∈ (Finset.univ : Finset (Fin 4)).filter fun j ↦
          ¬ coreHasColorZero hk ρ .B j :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ i, hnbi⟩
      rw [Finset.card_erase_of_mem hmem]
      simp [hnbi]
    · have hnmem : i ∉ (Finset.univ : Finset (Fin 4)).filter fun j ↦
          ¬ coreHasColorZero hk ρ .B j := by
        simp [hnbi]
      rw [Finset.erase_eq_of_notMem hnmem]
      simp [hnbi]
  rw [hA, hB, hC, hD]
  omega

private lemma mono_D_lower_bound {k : ℕ} (hk : 3 ≤ k)
    (ρ : CounterexampleVertex k → Fin k)
    (hanc : ∀ (j : Fin k) (m : Fin 25), ρ (Sum.inr (j, m)) = j)
    (hall : ∀ v : CoreVertex, isAllowedColor hk v (ρ (Sum.inl v))) :
    let x := #((Finset.univ : Finset (Fin 4)).filter (coreHasColorZero hk ρ .A))
    let y := #((Finset.univ : Finset (Fin 4)).filter (coreHasColorZero hk ρ .B))
    y * min (x + y - 1) (7 - y) + (4 - y) * min (x + y) (6 - y) ≤
      ∑ i : Fin 4, colorNeighborCount (counterexampleGraph k) ρ
        (Sum.inl (.D, i)) (ρ (Sum.inl (.D, i))) := by
  intro x y
  classical
  have hy4 : y ≤ 4 := le_trans (Finset.card_filter_le _ _) (by simp)
  have hpoint : ∀ i : Fin 4,
      (if coreHasColorZero hk ρ .B i then min (x + y - 1) (7 - y)
        else min (x + y) (6 - y)) ≤
        colorNeighborCount (counterexampleGraph k) ρ
          (Sum.inl (.D, i)) (ρ (Sum.inl (.D, i))) := by
    intro i
    rcases (isAllowedColor_iff hk (.D, i) _).mp (hall (.D, i)) with h0 | h1
    · simp only [sigmaColoring_inl_D] at h0
      rw [h0, colorNeighborCount_D_color0 hk ρ hanc i]
      by_cases hbi : coreHasColorZero hk ρ .B i
      · simp [hbi, x, y]; omega
      · simp [hbi, x, y]
    · simp only [tauColoring_inl_D] at h1
      rw [h1, colorNeighborCount_D_color1 hk ρ hanc hall i]
      by_cases hbi : coreHasColorZero hk ρ .B i
      · simp [hbi, x, y]; omega
      · simp [hbi, x, y]; omega
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin 4))) ↦ hpoint i
  have hsplit : ∑ i : Fin 4, (if coreHasColorZero hk ρ .B i then min (x + y - 1) (7 - y)
      else min (x + y) (6 - y)) =
      y * min (x + y - 1) (7 - y) + (4 - y) * min (x + y) (6 - y) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin 4))
      (coreHasColorZero hk ρ .B)]
    have hnot : #((Finset.univ : Finset (Fin 4)).filter fun i ↦ ¬ coreHasColorZero hk ρ .B i) =
        4 - y := card_fin4_filter_not (coreHasColorZero hk ρ .B)
    have hpos : ∑ i ∈ (Finset.univ : Finset (Fin 4)).filter (coreHasColorZero hk ρ .B),
        (if coreHasColorZero hk ρ .B i then min (x + y - 1) (7 - y) else min (x + y) (6 - y)) =
        y * min (x + y - 1) (7 - y) := by
      have hc : ∀ i ∈ (Finset.univ : Finset (Fin 4)).filter (coreHasColorZero hk ρ .B),
          (if coreHasColorZero hk ρ .B i then min (x + y - 1) (7 - y) else min (x + y) (6 - y)) =
            min (x + y - 1) (7 - y) := fun i hi ↦ ite_eq_left (Finset.mem_filter.mp hi).2
      rw [Finset.sum_congr rfl hc, Finset.sum_const, smul_eq_mul]
    have hneg : ∑ i ∈ (Finset.univ : Finset (Fin 4)).filter (fun i ↦ ¬ coreHasColorZero hk ρ .B i),
        (if coreHasColorZero hk ρ .B i then min (x + y - 1) (7 - y) else min (x + y) (6 - y)) =
        (4 - y) * min (x + y) (6 - y) := by
      have hc : ∀ i ∈ (Finset.univ : Finset (Fin 4)).filter (fun i ↦ ¬ coreHasColorZero hk ρ .B i),
          (if coreHasColorZero hk ρ .B i then min (x + y - 1) (7 - y) else min (x + y) (6 - y)) =
            min (x + y) (6 - y) := fun i hi ↦ ite_eq_right (Finset.mem_filter.mp hi).2
      rw [Finset.sum_congr rfl hc, Finset.sum_const, smul_eq_mul, hnot]
    rw [hpos, hneg]
  rw [hsplit] at hsum
  exact hsum

private lemma grid_bound_ge_24 (x y : ℕ) (hx : x ≤ 4) (hy : y ≤ 4) :
    24 ≤ (24 + (x : ℤ) * ((y : ℤ) - 4) - 3 * (y : ℤ) +
      (y : ℤ) * min ((x : ℤ) + (y : ℤ) - 1) (7 - (y : ℤ)) +
      (4 - (y : ℤ)) * min ((x : ℤ) + (y : ℤ)) (6 - (y : ℤ))) := by
  interval_cases x <;> interval_cases y <;> omega

/-- **Lemma 5**: if every anchor set `R_{j+1}` has color
`j` and every core vertex uses an allowed color, then `M(ρ) ≥ 24`. -/
theorem monoEdgeCount_ge_24_of_allowed {k : ℕ} (hk : 3 ≤ k)
    (ρ : CounterexampleVertex k → Fin k)
    (hanc : ∀ (j : Fin k) (m : Fin 25), ρ (Sum.inr (j, m)) = j)
    (hall : ∀ v : CoreVertex, isAllowedColor hk v (ρ (Sum.inl v))) :
    24 ≤ monoEdgeCount (counterexampleGraph k) ρ := by
  classical
  set x := #((Finset.univ : Finset (Fin 4)).filter (coreHasColorZero hk ρ .A))
  set y := #((Finset.univ : Finset (Fin 4)).filter (coreHasColorZero hk ρ .B))
  set z := #((Finset.univ : Finset (Fin 4)).filter fun i ↦
    coreHasColorZero hk ρ .A i ∧ coreHasColorZero hk ρ .B i)
  have hx4 : x ≤ 4 := le_trans (Finset.card_filter_le _ _) (by simp)
  have hy4 : y ≤ 4 := le_trans (Finset.card_filter_le _ _) (by simp)
  have hzx : z ≤ x := Finset.card_le_card fun i hi ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact hi.1
  have hzy : z ≤ y := Finset.card_le_card fun i hi ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact hi.2
  have hnotA : #((Finset.univ : Finset (Fin 4)).filter fun i ↦ ¬ coreHasColorZero hk ρ .A i) =
      4 - x := card_fin4_filter_not (coreHasColorZero hk ρ .A)
  have hnotB : #((Finset.univ : Finset (Fin 4)).filter fun i ↦ ¬ coreHasColorZero hk ρ .B i) =
      4 - y := card_fin4_filter_not (coreHasColorZero hk ρ .B)
  have hAB := card_mono_AB hk ρ hall
  have hAAnc := card_mono_AAnc hk ρ hanc hall
  have hBAnc := card_mono_BAnc hk ρ hanc hall
  have hAnc := card_mono_AncAnc ρ hanc
  have hC := mono_C_lower_bound hk ρ hanc hall
  have hD := mono_D_lower_bound hk ρ hanc hall
  have hpart := monoEdgeCount_eq_six_parts ρ
  rw [hAAnc, hBAnc, hAnc, card_mono_C ρ, card_mono_D ρ, hnotA, hnotB] at hpart
  have hgrid := grid_bound_ge_24 x y hx4 hy4
  have hyD1 : (y : ℤ) * min ((x + y - 1 : ℕ) : ℤ) ((7 - y : ℕ) : ℤ) =
      (y : ℤ) * min ((x : ℤ) + (y : ℤ) - 1) (7 - (y : ℤ)) := by
    by_cases hy0 : y = 0
    · simp [hy0]
    · congr 1
      omega
  have hmin2 : min ((x : ℤ) + (y : ℤ)) ((6 - y : ℕ) : ℤ) =
      min ((x : ℤ) + (y : ℤ)) (6 - (y : ℤ)) := by
    omega
  zify [hx4, hy4, hzx, hzy] at hAB hC hD hpart ⊢
  rw [Nat.cast_sub hy4, Nat.cast_sub hzx] at hC
  rw [Nat.cast_sub hy4] at hD
  push_cast at hC hD
  have hxy : (x : ℤ) * ((y : ℤ) - 4) = (x : ℤ) * (y : ℤ) - 4 * (x : ℤ) := by ring
  rw [hxy] at hgrid
  dsimp only [x, y, z] at hyD1 hmin2 hgrid hpart hC hD
  rw [hyD1, hmin2] at hD
  linarith

end OptimalityCertificate

section MainTheorems

/-- Every `k`-coloring of `G_k` (`k ≥ 3`) produces at least `24` monochromatic edges. -/
theorem monoEdgeCount_ge_24 {k : ℕ} (hk : 3 ≤ k)
    (ρ : CounterexampleVertex k → Fin k) :
    24 ≤ monoEdgeCount (counterexampleGraph k) ρ := by
  by_cases hlt : monoEdgeCount (counterexampleGraph k) ρ < 25
  · obtain ⟨π, hπ⟩ := anchor_equiv_of_monoEdgeCount_lt_25 ρ hlt
    let ρ₁ : CounterexampleVertex k → Fin k := fun v ↦ π.symm (ρ v)
    have hanc₁ : ∀ (j : Fin k) (m : Fin 25), ρ₁ (Sum.inr (j, m)) = j := by
      intro j m
      simp [ρ₁, hπ j m]
    have heq₁ : monoEdgeCount (counterexampleGraph k) ρ₁ =
        monoEdgeCount (counterexampleGraph k) ρ :=
      monoEdgeCount_comp_equiv (counterexampleGraph k) π.symm ρ
    obtain ⟨ρ₂, hanc₂, hall₂, hle₂⟩ := exists_all_allowed_monoEdgeCount_le hk ρ₁ hanc₁
    have h24 := monoEdgeCount_ge_24_of_allowed hk ρ₂ hanc₂ hall₂
    omega
  · omega

/-- The initial `k`-coloring `σ` of `G_k` (`k ≥ 3`) is an optimal `k`-coloring. -/
theorem isOptimalColoring_sigma {k : ℕ} (hk : 3 ≤ k) :
    IsOptimalColoring (counterexampleGraph k) k (sigmaColoring k hk) := by
  rw [isOptimalColoring_iff_forall_monoEdgeCount_le]
  intro ρ
  rw [monoEdgeCount_sigma hk]
  exact monoEdgeCount_ge_24 hk ρ

/-- The deviating `k`-coloring `τ` of `G_k` (`k ≥ 3`) is also an optimal `k`-coloring. -/
theorem isOptimalColoring_tau {k : ℕ} (hk : 3 ≤ k) :
    IsOptimalColoring (counterexampleGraph k) k (tauColoring k hk) := by
  rw [isOptimalColoring_iff_forall_monoEdgeCount_le]
  intro ρ
  rw [monoEdgeCount_tau hk]
  exact monoEdgeCount_ge_24 hk ρ

/-- The optimal `k`-coloring `σ` of `G_k` (`k ≥ 3`) is not a strong equilibrium. -/
theorem not_isStrongEquilibrium_sigma {k : ℕ} (hk : 3 ≤ k) :
    ¬ IsStrongEquilibrium (counterexampleGraph k) (sigmaColoring k hk) := by
  intro hse
  exact hse (coreCoalition k) (tauColoring k hk) (isStrongDeviation_sigma_coreCoalition_tau hk)

/-- **Theorem 2**: for every integer `k ≥ 3`, there exists a
finite, simple, connected, unweighted graph admitting an optimal `k`-coloring that is not a
strong equilibrium. -/
theorem exists_optimal_not_strong :
    ∀ k : ℕ, 3 ≤ k →
      ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (_ : DecidableRel G.Adj)
        (σ : V → Fin k),
        G.Connected ∧ IsOptimalColoring G k σ ∧ ¬ IsStrongEquilibrium G σ := by
  intro k hk
  exact ⟨CounterexampleVertex k, inferInstance, counterexampleGraph k, inferInstance,
    sigmaColoring k hk, connected_counterexampleGraph hk,
    isOptimalColoring_sigma hk, not_isStrongEquilibrium_sigma hk⟩

/-- Stronger witness form of Theorem 2: for every `k ≥ 3`, the deviating profile `τ` from the
optimal coloring `σ` is itself optimal and preserves both the cut value and total social
welfare while strictly increasing every coalition member's utility. -/
theorem exists_optimal_not_strong_preserving_welfare :
    ∀ k : ℕ, 3 ≤ k →
      ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (_ : DecidableRel G.Adj)
        (σ τ : V → Fin k) (S : Finset V),
        G.Connected ∧ IsOptimalColoring G k σ ∧ IsOptimalColoring G k τ ∧
          IsStrongDeviation G σ S τ ∧ cutValue G τ = cutValue G σ ∧
          ∑ v : V, playerUtility G τ v = ∑ v : V, playerUtility G σ v := by
  intro k hk
  refine ⟨CounterexampleVertex k, inferInstance, counterexampleGraph k, inferInstance,
    sigmaColoring k hk, tauColoring k hk, coreCoalition k,
    connected_counterexampleGraph hk, isOptimalColoring_sigma hk, isOptimalColoring_tau hk,
    isStrongDeviation_sigma_coreCoalition_tau hk, (cutValue_sigma_eq_tau hk).symm, ?_⟩
  rw [sum_playerUtility_eq_two_mul_cutValue, sum_playerUtility_eq_two_mul_cutValue,
    cutValue_sigma_eq_tau hk]

/-- **Refutation of Conjecture 1**: it is false that every
optimal `k`-coloring (`k ≥ 3`) of every finite simple unweighted graph is a strong equilibrium. -/
theorem not_optimalColoringImpliesStrongEquilibrium :
    ¬ OptimalColoringImpliesStrongEquilibrium := by
  intro hconj
  exact not_isStrongEquilibrium_sigma (le_refl 3)
    (hconj 3 (le_refl 3) (CounterexampleVertex 3) (counterexampleGraph 3)
      (sigmaColoring 3 (le_refl 3)) (isOptimalColoring_sigma (le_refl 3)))

end MainTheorems

end Papers.arxiv_2610_04948
