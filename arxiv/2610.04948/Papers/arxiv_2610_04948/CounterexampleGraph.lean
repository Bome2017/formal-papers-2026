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

public import Papers.arxiv_2610_04948.Defs
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Counterexample Graph $G_k$ and Profitable Coalitional Deviation

This module constructs the counterexample graph family $G_k$ ($k \ge 3$) together with the
sixteen-vertex coalition $Q$ and the two $k$-colorings $\sigma$ and $\tau$, proving that
$(Q, \tau)$ is a strong deviation from $\sigma$ while preserving the cut value and monochromatic
edge count.

## Main declarations

- `Papers.arxiv_2610_04948.CoreGroup`, `Papers.arxiv_2610_04948.CoreVertex`,
  `Papers.arxiv_2610_04948.AnchorVertex`, `Papers.arxiv_2610_04948.CounterexampleVertex`:
  vertex types for the sixteen core vertices ($A \cup B \cup C \cup D$) and the $k$ anchor sets
  ($R_1, \ldots, R_k$, each of size $25$).
- `Papers.arxiv_2610_04948.corePerm`, `Papers.arxiv_2610_04948.anchorThreshold`,
  `Papers.arxiv_2610_04948.coreAdj`, `Papers.arxiv_2610_04948.counterexampleGraph`:
  the permutation $p = (1\,2)(3\,4)$, the core-to-anchor connection thresholds, the core adjacency
  relation, and the counterexample simple graph $G_k$.
- `Papers.arxiv_2610_04948.card_counterexampleVertex`,
  `Papers.arxiv_2610_04948.connected_counterexampleGraph`,
  `Papers.arxiv_2610_04948.card_edgeFinset_counterexampleGraph_expanded`,
  `Papers.arxiv_2610_04948.card_edgeFinset_counterexampleGraph`:
  vertex count $|V(G_k)| = 16 + 25k$, connectivity of $G_k$, and edge count
  $|E(G_k)| = 52 + 128 + 96(k - 3) + 625\binom{k}{2} = 625\binom{k}{2} + 96k - 108$.
- `Papers.arxiv_2610_04948.coreCoalition`, `Papers.arxiv_2610_04948.sigmaColoring`,
  `Papers.arxiv_2610_04948.tauColoring`: the coalition $Q$ of size $16$ and the two colorings
  $\sigma$ and $\tau$.
- `Papers.arxiv_2610_04948.playerUtility_sigma_A`,
  `Papers.arxiv_2610_04948.playerUtility_sigma_B`,
  `Papers.arxiv_2610_04948.playerUtility_sigma_C`,
  `Papers.arxiv_2610_04948.playerUtility_sigma_D`,
  `Papers.arxiv_2610_04948.playerUtility_tau_A`,
  `Papers.arxiv_2610_04948.playerUtility_tau_B`,
  `Papers.arxiv_2610_04948.playerUtility_tau_C`,
  `Papers.arxiv_2610_04948.playerUtility_tau_D`,
  `Papers.arxiv_2610_04948.playerUtility_tau_sub_sigma_eq_one`,
  `Papers.arxiv_2610_04948.isStrongDeviation_sigma_coreCoalition_tau`:
  exact player utilities under $\sigma$ and $\tau$, unit utility gain
  $u_v(\tau) - u_v(\sigma) = 1$ for every $v \in Q$, and proof that $(Q, \tau)$ is a strong
  deviation from $\sigma$.
- `Papers.arxiv_2610_04948.inducedMonoEdgeCount_coreCoalition_sigma`,
  `Papers.arxiv_2610_04948.inducedMonoEdgeCount_coreCoalition_tau`,
  `Papers.arxiv_2610_04948.monoEdgeCount_sigma`,
  `Papers.arxiv_2610_04948.monoEdgeCount_tau`,
  `Papers.arxiv_2610_04948.cutValue_sigma_eq_tau`:
  monochromatic edge counts $M_Q(\sigma) = 16$, $M_Q(\tau) = 0$, $M(\sigma) = M(\tau) = 24$, and
  equality of cut values $\mathcal{C}(\sigma) = \mathcal{C}(\tau)$.

## Source correspondence

- Section 2.1 and Figure 1:
  definitions of core sets $A, B, C, D$, permutation $p$, anchor sets $R_1, \ldots, R_k$,
  core--anchor edge thresholds, vertex count $|V(G_k)| = 16 + 25k$, connectivity, and edge count
  formula.
- Section 2.2, Table 2, Table 3, and Table 4: definitions of $\sigma$ and $\tau$, utilities of
  coalition
  members, unit gain, strong deviation property, induced conflicts
  $M_Q(\sigma) = 16$ and $M_Q(\tau) = 0$, total conflicts $M(\sigma) = M(\tau) = 24$, and
  cut-value equality.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_04948

open scoped Finset

section GraphConstruction

/-- The four independent vertex groups `A`, `B`, `C`, `D` of the core graph. -/
inductive CoreGroup
  | A
  | B
  | C
  | D
  deriving DecidableEq

/-- Explicit `Fintype` instance on `CoreGroup`. -/
instance instFintypeCoreGroup : Fintype CoreGroup where
  elems := {.A, .B, .C, .D}
  complete := fun g ↦ by cases g <;> simp

@[simp]
theorem card_coreGroup : Fintype.card CoreGroup = 4 :=
  rfl

/-- A vertex `(g, i)` in the 16-vertex core graph `G_k[Q]`. -/
abbrev CoreVertex := CoreGroup × Fin 4

@[simp]
theorem card_coreVertex : Fintype.card CoreVertex = 16 :=
  rfl

/-- The involution `p` on `Fin 4` swapping `0 ↔ 1` and `2 ↔ 3`, matching `p(1)=2, p(2)=1, p(3)=4,
p(4)=3` in 1-based indexing. -/
@[expose]
def corePerm (i : Fin 4) : Fin 4 :=
  match i with
  | 0 => 1
  | 1 => 0
  | 2 => 3
  | 3 => 2

/-- Unfolding lemma for `corePerm`. -/
theorem corePerm_def (i : Fin 4) :
    corePerm i = match i with | 0 => 1 | 1 => 0 | 2 => 3 | 3 => 2 :=
  rfl

@[simp]
theorem corePerm_zero : corePerm 0 = 1 :=
  rfl

@[simp]
theorem corePerm_one : corePerm 1 = 0 :=
  rfl

@[simp]
theorem corePerm_two : corePerm 2 = 3 :=
  rfl

@[simp]
theorem corePerm_three : corePerm 3 = 2 :=
  rfl

@[simp]
theorem corePerm_involutive (i : Fin 4) : corePerm (corePerm i) = i := by
  fin_cases i <;> simp

@[simp]
theorem corePerm_ne (i : Fin 4) : corePerm i ≠ i := by
  fin_cases i <;> decide

theorem corePerm_eq_iff (i j : Fin 4) : corePerm i = j ↔ i = corePerm j := by
  fin_cases i <;> fin_cases j <;> decide

/-- A vertex `(j, m)` in the anchor graph, representing `r_{j+1, m+1} ∈ R_{j+1}`. -/
abbrev AnchorVertex (k : ℕ) := Fin k × Fin 25

theorem card_anchorVertex (k : ℕ) : Fintype.card (AnchorVertex k) = 25 * k := by simp [mul_comm]

/-- The vertex set `V(G_k) = Q ⊕ (R_1 ∪ ... ∪ R_k)` of the counterexample graph `G_k`. -/
abbrev CounterexampleVertex (k : ℕ) := CoreVertex ⊕ AnchorVertex k

/-- The number of initial vertices in anchor set `R_{j+1}` joined to each core vertex in group
`g`, given by the table in Figure 1 of the paper. -/
def anchorThreshold {k : ℕ} (g : CoreGroup) (j : Fin k) : ℕ :=
  match j.1, g with
  | 0, .A => 0
  | 0, .B => 0
  | 0, .C => 6
  | 0, .D => 0
  | 1, .A => 6
  | 1, .B => 1
  | 1, .C => 0
  | 1, .D => 3
  | 2, .A => 3
  | 2, .B => 6
  | 2, .C => 1
  | 2, .D => 6
  | _ + 3, _ => 6

@[simp]
theorem anchorThreshold_zero {k : ℕ} (g : CoreGroup) (j : Fin k) (hj : j.1 = 0) :
    anchorThreshold g j = match g with | .A => 0 | .B => 0 | .C => 6 | .D => 0 := by
  cases g <;> simp [anchorThreshold, hj]

@[simp]
theorem anchorThreshold_one {k : ℕ} (g : CoreGroup) (j : Fin k) (hj : j.1 = 1) :
    anchorThreshold g j = match g with | .A => 6 | .B => 1 | .C => 0 | .D => 3 := by
  cases g <;> simp [anchorThreshold, hj]

@[simp]
theorem anchorThreshold_two {k : ℕ} (g : CoreGroup) (j : Fin k) (hj : j.1 = 2) :
    anchorThreshold g j = match g with | .A => 3 | .B => 6 | .C => 1 | .D => 6 := by
  cases g <;> simp [anchorThreshold, hj]

@[simp]
theorem anchorThreshold_of_three_le {k : ℕ} (g : CoreGroup) (j : Fin k) (hj : 3 ≤ j.1) :
    anchorThreshold g j = 6 := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hj
  have hm' : j.1 = m + 3 := by omega
  cases g <;> simp [anchorThreshold, hm']

theorem anchorThreshold_le_six {k : ℕ} (g : CoreGroup) (j : Fin k) :
    anchorThreshold g j ≤ 6 := by
  rcases Nat.lt_trichotomy j.1 1 with h0 | h1 | hgt1
  · have hj : j.1 = 0 := by omega
    cases g <;> simp [hj]
  · cases g <;> simp [h1]
  · rcases Nat.lt_trichotomy j.1 2 with hlt2 | h2 | hgt2
    · omega
    · cases g <;> simp [h2]
    · have hj : 3 ≤ j.1 := by omega
      simp [hj]

/-- Adjacency relation of the 16-vertex core graph `G_k[Q]`. -/
@[expose]
def coreAdj (x y : CoreVertex) : Prop :=
  match x.1, y.1 with
  | .A, .D | .D, .A => True
  | .A, .B | .B, .A => x.2 ≠ y.2
  | .B, .D | .D, .B => x.2 ≠ y.2
  | .A, .C | .C, .A => x.2 = y.2
  | .B, .C | .C, .B => y.2 = x.2 ∨ y.2 = corePerm x.2
  | _, _ => False

theorem coreAdj_symm {x y : CoreVertex} (h : coreAdj x y) : coreAdj y x := by
  rcases x with ⟨g₁, i₁⟩
  rcases y with ⟨g₂, i₂⟩
  cases g₁ <;> cases g₂ <;> simp only [coreAdj] at h ⊢
  all_goals try exact h.symm
  · rcases h with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (corePerm_involutive i₁).symm
  · rcases h with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (corePerm_involutive i₁).symm

theorem coreAdj_irrefl (x : CoreVertex) : ¬ coreAdj x x := by
  rcases x with ⟨g, i⟩
  cases g <;> simp [coreAdj]

instance instDecidableRelCoreAdj : DecidableRel coreAdj := fun x y ↦
  match x, y with
  | (.A, _), (.D, _) | (.D, _), (.A, _) => isTrue trivial
  | (.A, i), (.B, j) | (.B, i), (.A, j) => inferInstanceAs (Decidable (i ≠ j))
  | (.B, i), (.D, j) | (.D, i), (.B, j) => inferInstanceAs (Decidable (i ≠ j))
  | (.A, i), (.C, j) | (.C, i), (.A, j) => inferInstanceAs (Decidable (i = j))
  | (.B, i), (.C, j) => inferInstanceAs (Decidable (j = i ∨ j = corePerm i))
  | (.C, i), (.B, j) => inferInstanceAs (Decidable (j = i ∨ j = corePerm i))
  | (.A, _), (.A, _) | (.B, _), (.B, _) | (.C, _), (.C, _) | (.D, _), (.D, _) => isFalse id
  | (.C, _), (.D, _) | (.D, _), (.C, _) => isFalse id

@[simp]
theorem coreAdj_A_A (i j : Fin 4) : coreAdj (.A, i) (.A, j) ↔ False := by
  unfold coreAdj; exact Iff.rfl

@[simp]
theorem coreAdj_A_B (i j : Fin 4) : coreAdj (.A, i) (.B, j) ↔ i ≠ j := by
  unfold coreAdj; exact Iff.rfl

@[simp]
theorem coreAdj_A_C (i j : Fin 4) : coreAdj (.A, i) (.C, j) ↔ i = j := by
  unfold coreAdj; exact Iff.rfl

@[simp]
theorem coreAdj_A_D (i j : Fin 4) : coreAdj (.A, i) (.D, j) ↔ True := by
  unfold coreAdj; exact Iff.rfl

@[simp]
theorem coreAdj_B_A (i j : Fin 4) : coreAdj (.B, i) (.A, j) ↔ i ≠ j := by
  unfold coreAdj; exact Iff.rfl

@[simp]
theorem coreAdj_B_B (i j : Fin 4) : coreAdj (.B, i) (.B, j) ↔ False := by
  unfold coreAdj; exact Iff.rfl

@[simp]
theorem coreAdj_B_C (i j : Fin 4) :
    coreAdj (.B, i) (.C, j) ↔ j = i ∨ j = corePerm i := by
  unfold coreAdj; exact Iff.rfl

@[simp]
theorem coreAdj_B_D (i j : Fin 4) : coreAdj (.B, i) (.D, j) ↔ i ≠ j := by
  unfold coreAdj; exact Iff.rfl

@[simp]
theorem coreAdj_C_A (i j : Fin 4) : coreAdj (.C, i) (.A, j) ↔ i = j := by
  unfold coreAdj; exact Iff.rfl

@[simp]
theorem coreAdj_C_B (i j : Fin 4) :
    coreAdj (.C, i) (.B, j) ↔ j = i ∨ j = corePerm i := by
  unfold coreAdj; exact Iff.rfl

@[simp]
theorem coreAdj_C_C (i j : Fin 4) : coreAdj (.C, i) (.C, j) ↔ False := by
  unfold coreAdj; exact Iff.rfl

@[simp]
theorem coreAdj_C_D (i j : Fin 4) : coreAdj (.C, i) (.D, j) ↔ False := by
  unfold coreAdj; exact Iff.rfl

@[simp]
theorem coreAdj_D_A (i j : Fin 4) : coreAdj (.D, i) (.A, j) ↔ True := by
  unfold coreAdj; exact Iff.rfl

@[simp]
theorem coreAdj_D_B (i j : Fin 4) : coreAdj (.D, i) (.B, j) ↔ i ≠ j := by
  unfold coreAdj; exact Iff.rfl

@[simp]
theorem coreAdj_D_C (i j : Fin 4) : coreAdj (.D, i) (.C, j) ↔ False := by
  unfold coreAdj; exact Iff.rfl

@[simp]
theorem coreAdj_D_D (i j : Fin 4) : coreAdj (.D, i) (.D, j) ↔ False := by
  unfold coreAdj; exact Iff.rfl

/-- The counterexample simple graph `G_k` on `16 + 25 * k` vertices. -/
def counterexampleGraph (k : ℕ) : SimpleGraph (CounterexampleVertex k) where
  Adj
    | Sum.inl x, Sum.inl y => coreAdj x y
    | Sum.inr x, Sum.inr y => x.1 ≠ y.1
    | Sum.inl x, Sum.inr y => y.2.1 < anchorThreshold x.1 y.1
    | Sum.inr x, Sum.inl y => x.2.1 < anchorThreshold y.1 x.1
  symm := ⟨by
    rintro (x | x) (y | y) h
    · exact coreAdj_symm h
    · exact h
    · exact h
    · exact h.symm⟩
  loopless := ⟨by
    rintro (x | x) h
    · exact coreAdj_irrefl x h
    · exact h rfl⟩

@[simp]
theorem counterexampleGraph_adj_core_core (k : ℕ) (x y : CoreVertex) :
    (counterexampleGraph k).Adj (Sum.inl x) (Sum.inl y) ↔ coreAdj x y := by
  unfold counterexampleGraph; exact Iff.rfl

@[simp]
theorem counterexampleGraph_adj_anchor_anchor (k : ℕ) (x y : AnchorVertex k) :
    (counterexampleGraph k).Adj (Sum.inr x) (Sum.inr y) ↔ x.1 ≠ y.1 := by
  unfold counterexampleGraph; exact Iff.rfl

@[simp]
theorem counterexampleGraph_adj_core_anchor (k : ℕ) (x : CoreVertex) (y : AnchorVertex k) :
    (counterexampleGraph k).Adj (Sum.inl x) (Sum.inr y) ↔
      y.2.1 < anchorThreshold x.1 y.1 := by
  unfold counterexampleGraph; exact Iff.rfl

@[simp]
theorem counterexampleGraph_adj_anchor_core (k : ℕ) (x : AnchorVertex k) (y : CoreVertex) :
    (counterexampleGraph k).Adj (Sum.inr x) (Sum.inl y) ↔
      x.2.1 < anchorThreshold y.1 x.1 := by
  unfold counterexampleGraph; exact Iff.rfl

/-- Decidability of adjacency in `counterexampleGraph k`. -/
instance instDecidableRelCounterexampleAdj (k : ℕ) :
    DecidableRel (counterexampleGraph k).Adj := fun u v ↦
  match u, v with
  | Sum.inl x, Sum.inl y =>
    decidable_of_iff (coreAdj x y) (counterexampleGraph_adj_core_core k x y).symm
  | Sum.inr x, Sum.inr y =>
    decidable_of_iff (x.1 ≠ y.1) (counterexampleGraph_adj_anchor_anchor k x y).symm
  | Sum.inl x, Sum.inr y =>
    decidable_of_iff (y.2.1 < anchorThreshold x.1 y.1)
      (counterexampleGraph_adj_core_anchor k x y).symm
  | Sum.inr x, Sum.inl y =>
    decidable_of_iff (x.2.1 < anchorThreshold y.1 x.1)
      (counterexampleGraph_adj_anchor_core k x y).symm

end GraphConstruction

section GraphSizeAndConnectivity

/-- The counterexample graph `G_k` has `16 + 25 * k` vertices. -/
theorem card_counterexampleVertex (k : ℕ) :
    Fintype.card (CounterexampleVertex k) = 16 + 25 * k := by
  simp [mul_comm]

/-- For every `k ≥ 3`, the graph `G_k` is connected. -/
theorem connected_counterexampleGraph {k : ℕ} (hk : 3 ≤ k) :
    (counterexampleGraph k).Connected := by
  have hne : Nonempty (CounterexampleVertex k) := ⟨Sum.inl (.A, 0)⟩
  refine SimpleGraph.Connected.mk (fun u v ↦ ?_)
  suffices h0 : ∀ w : CounterexampleVertex k,
      (counterexampleGraph k).Reachable (Sum.inl (.A, 0)) w from
    (h0 u).symm.trans (h0 v)
  have hAD : ∀ i j : Fin 4,
      (counterexampleGraph k).Reachable (Sum.inl (.A, i)) (Sum.inl (.D, j)) := fun i j ↦
    SimpleGraph.Adj.reachable (by simp)
  have hA0 : ∀ i : Fin 4,
      (counterexampleGraph k).Reachable (Sum.inl (.A, 0)) (Sum.inl (.A, i)) := fun i ↦
    (hAD 0 0).trans (hAD i 0).symm
  rintro (⟨g, i⟩ | ⟨j, m⟩)
  · cases g
    · exact hA0 i
    · by_cases hi : i = 0
      · subst hi
        refine (hA0 1).trans (SimpleGraph.Adj.reachable ?_)
        simp
      · refine (hAD 0 0).trans (SimpleGraph.Adj.reachable ?_)
        simp [Ne.symm hi]
    · refine (hA0 i).trans (SimpleGraph.Adj.reachable ?_)
      simp
    · exact hAD 0 i
  · let r₁ : CounterexampleVertex k := Sum.inr (⟨1, by omega⟩, ⟨0, by omega⟩)
    let r₂ : CounterexampleVertex k := Sum.inr (⟨2, by omega⟩, ⟨0, by omega⟩)
    have hr₁ : (counterexampleGraph k).Reachable (Sum.inl (.A, 0)) r₁ :=
      SimpleGraph.Adj.reachable (by simp [r₁])
    have hr₁r₂ : (counterexampleGraph k).Reachable r₁ r₂ :=
      SimpleGraph.Adj.reachable (by simp [r₁, r₂])
    by_cases hj : j.1 = 1
    · refine (hr₁.trans hr₁r₂).trans (SimpleGraph.Adj.reachable ?_)
      simp only [r₂, counterexampleGraph_adj_anchor_anchor, ne_eq, Fin.ext_iff]
      omega
    · refine hr₁.trans (SimpleGraph.Adj.reachable ?_)
      simp only [r₁, counterexampleGraph_adj_anchor_anchor, ne_eq, Fin.ext_iff]
      omega

private lemma card_fin_lt_three {k : ℕ} (hk : 3 ≤ k) :
    #((Finset.univ : Finset (Fin k)).filter fun j ↦ j.1 < 3) = 3 := by
  have hcard : #((Finset.univ : Finset (Fin k)).filter fun j ↦ j.1 < 3) =
      #(Finset.univ : Finset (Fin 3)) := by
    refine Finset.card_bij
      (fun j hj ↦ (⟨j.1, (Finset.mem_filter.mp hj).2⟩ : Fin 3))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
      (fun i _ ↦ ⟨⟨i.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩, rfl⟩)
  simpa using hcard

private lemma card_fin_three_le {k : ℕ} (hk : 3 ≤ k) :
    #((Finset.univ : Finset (Fin k)).filter fun j ↦ 3 ≤ j.1) = k - 3 := by
  classical
  have hpart : #((Finset.univ : Finset (Fin k)).filter fun j ↦ j.1 < 3) +
      #((Finset.univ : Finset (Fin k)).filter fun j ↦ ¬ j.1 < 3) =
      #(Finset.univ : Finset (Fin k)) := by
    simp only [Finset.card_filter, ← Finset.sum_add_distrib]
    have h1 : ∀ j ∈ (Finset.univ : Finset (Fin k)),
        (if j.1 < 3 then 1 else 0) + (if ¬ j.1 < 3 then 1 else 0) = 1 := by
      intro j _
      by_cases hj : j.1 < 3 <;> simp [hj]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one]
  have hnot : ((Finset.univ : Finset (Fin k)).filter fun j ↦ ¬ j.1 < 3) =
      ((Finset.univ : Finset (Fin k)).filter fun j ↦ 3 ≤ j.1) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
  rw [hnot, card_fin_lt_three hk, Finset.card_univ, Fintype.card_fin] at hpart
  omega

private lemma sum_fin_three {k : ℕ} (hk : 3 ≤ k) (f : Fin k → ℕ) :
    ∑ j : Fin k, f j =
      f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + f ⟨2, by omega⟩ +
        ∑ j ∈ (Finset.univ : Finset (Fin k)).filter (fun j ↦ 3 ≤ j.1), f j := by
  classical
  have hsplit : ∑ j : Fin k, f j =
      (∑ j ∈ (Finset.univ : Finset (Fin k)).filter (fun j ↦ j.1 < 3), f j) +
        ∑ j ∈ (Finset.univ : Finset (Fin k)).filter (fun j ↦ ¬ j.1 < 3), f j := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin k)) (fun j ↦ j.1 < 3) f]
  have hnot : ((Finset.univ : Finset (Fin k)).filter fun j ↦ ¬ j.1 < 3) =
      ((Finset.univ : Finset (Fin k)).filter fun j ↦ 3 ≤ j.1) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
  have hlt : ((Finset.univ : Finset (Fin k)).filter fun j ↦ j.1 < 3) =
      ({⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩} : Finset (Fin k)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, Fin.ext_iff]
    omega
  rw [hsplit, hnot, hlt, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
  · ring
  · simp [Fin.ext_iff]
  · simp [Fin.ext_iff]

private lemma card_fin25_lt (t : ℕ) (ht : t ≤ 25) :
    #((Finset.univ : Finset (Fin 25)).filter fun m ↦ m.1 < t) = t := by
  have hcard : #((Finset.univ : Finset (Fin 25)).filter fun m ↦ m.1 < t) =
      #(Finset.univ : Finset (Fin t)) := by
    refine Finset.card_bij
      (fun m hm ↦ (⟨m.1, (Finset.mem_filter.mp hm).2⟩ : Fin t))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
      (fun i _ ↦ ⟨⟨i.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩, rfl⟩)
  simpa using hcard

private lemma neighborFinset_inl (k : ℕ) (x : CoreVertex) :
    (counterexampleGraph k).neighborFinset (Sum.inl x) =
      ((Finset.univ.filter fun y : CoreVertex ↦ coreAdj x y).map Function.Embedding.inl).disjUnion
        ((Finset.univ.filter fun y : AnchorVertex k ↦
          y.2.1 < anchorThreshold x.1 y.1).map Function.Embedding.inr)
        (by
          rw [Finset.disjoint_left]
          simp) := by
  ext v
  rcases v with y | y <;> simp

private lemma neighborFinset_inr (k : ℕ) (x : AnchorVertex k) :
    (counterexampleGraph k).neighborFinset (Sum.inr x) =
      ((Finset.univ.filter fun y : CoreVertex ↦
        x.2.1 < anchorThreshold y.1 x.1).map Function.Embedding.inl).disjUnion
        ((Finset.univ.filter fun y : AnchorVertex k ↦ x.1 ≠ y.1).map Function.Embedding.inr)
        (by
          rw [Finset.disjoint_left]
          simp) := by
  ext v
  rcases v with y | y <;> simp

private lemma card_filter_neighborFinset_inl (k : ℕ) (x : CoreVertex)
    (P : CounterexampleVertex k → Prop) [DecidablePred P] :
    #(((counterexampleGraph k).neighborFinset (Sum.inl x)).filter P) =
      #(Finset.univ.filter fun y : CoreVertex ↦ coreAdj x y ∧ P (Sum.inl y)) +
        #(Finset.univ.filter fun y : AnchorVertex k ↦
          y.2.1 < anchorThreshold x.1 y.1 ∧ P (Sum.inr y)) := by
  rw [neighborFinset_inl, Finset.filter_disjUnion, Finset.card_disjUnion,
    Finset.filter_map, Finset.card_map, Finset.filter_filter,
    Finset.filter_map, Finset.card_map, Finset.filter_filter]
  rfl

private lemma card_filter_neighborFinset_inr (k : ℕ) (x : AnchorVertex k)
    (P : CounterexampleVertex k → Prop) [DecidablePred P] :
    #(((counterexampleGraph k).neighborFinset (Sum.inr x)).filter P) =
      #(Finset.univ.filter fun y : CoreVertex ↦
          x.2.1 < anchorThreshold y.1 x.1 ∧ P (Sum.inl y)) +
        #(Finset.univ.filter fun y : AnchorVertex k ↦ x.1 ≠ y.1 ∧ P (Sum.inr y)) := by
  rw [neighborFinset_inr, Finset.filter_disjUnion, Finset.card_disjUnion,
    Finset.filter_map, Finset.card_map, Finset.filter_filter,
    Finset.filter_map, Finset.card_map, Finset.filter_filter]
  rfl

private lemma card_anchor_prod_filter {k : ℕ} (P : Fin k → Fin 25 → Prop)
    [∀ j, DecidablePred (P j)] :
    #(Finset.univ.filter fun y : AnchorVertex k ↦ P y.1 y.2) =
      ∑ j : Fin k, #((Finset.univ : Finset (Fin 25)).filter (P j)) := by
  classical
  let emb (j : Fin k) : Fin 25 ↪ AnchorVertex k :=
    ⟨fun m ↦ (j, m), fun _ _ h ↦ (Prod.mk.inj h).2⟩
  have h1 : (Finset.univ.filter fun y : AnchorVertex k ↦ P y.1 y.2) =
      (Finset.univ : Finset (Fin k)).biUnion
        (fun j ↦ ((Finset.univ : Finset (Fin 25)).filter (P j)).map (emb j)) := by
    ext ⟨j, m⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_map]
    constructor
    · intro hp
      exact ⟨j, m, hp, rfl⟩
    · rintro ⟨j', m', hp, h⟩
      have h' : (j', m') = (j, m) := h
      cases Prod.mk.inj h' with
      | intro hj hm => subst hj; subst hm; exact hp
  rw [h1, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.card_map]
  · intro j₁ _ j₂ _ hne
    refine Finset.disjoint_left.mpr fun y hy₁ hy₂ ↦ ?_
    rcases Finset.mem_map.mp hy₁ with ⟨m₁, _, rfl⟩
    rcases Finset.mem_map.mp hy₂ with ⟨m₂, _, h2⟩
    exact hne (Prod.mk.inj h2).1.symm

private lemma sum_coreGroup (f : CoreGroup → ℕ) :
    ∑ g : CoreGroup, f g = f .A + f .B + f .C + f .D := by
  change ∑ g ∈ ({.A, .B, .C, .D} : Finset CoreGroup), f g = _
  simp [add_assoc]

private lemma card_fin4_filter (P : Fin 4 → Prop) [DecidablePred P] :
    #((Finset.univ : Finset (Fin 4)).filter P) =
      (if P 0 then 1 else 0) + (if P 1 then 1 else 0) +
      (if P 2 then 1 else 0) + (if P 3 then 1 else 0) := by
  have huniv : (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} := rfl
  rw [Finset.card_filter, huniv,
    Finset.sum_insert (by decide : (0 : Fin 4) ∉ ({1, 2, 3} : Finset (Fin 4))),
    Finset.sum_insert (by decide : (1 : Fin 4) ∉ ({2, 3} : Finset (Fin 4))),
    Finset.sum_insert (by decide : (2 : Fin 4) ∉ ({3} : Finset (Fin 4))),
    Finset.sum_singleton]
  ring

private lemma card_coreVertex_filter (P : CoreVertex → Prop) [DecidablePred P] :
    #(Finset.univ.filter P) =
      #((Finset.univ : Finset (Fin 4)).filter fun j ↦ P (.A, j)) +
      #((Finset.univ : Finset (Fin 4)).filter fun j ↦ P (.B, j)) +
      #((Finset.univ : Finset (Fin 4)).filter fun j ↦ P (.C, j)) +
      #((Finset.univ : Finset (Fin 4)).filter fun j ↦ P (.D, j)) := by
  rw [Finset.card_filter, Fintype.sum_prod_type, sum_coreGroup]
  simp only [Finset.card_filter]

private lemma core_degree_val (x : CoreVertex) :
    #(Finset.univ.filter fun y : CoreVertex ↦ coreAdj x y) =
      match x.1 with | .A => 8 | .B => 8 | .C => 3 | .D => 7 := by
  rcases x with ⟨g, i⟩
  rw [card_coreVertex_filter]
  simp only [card_fin4_filter]
  cases g <;> simp only [coreAdj_A_A, coreAdj_A_B, coreAdj_A_C, coreAdj_A_D,
    coreAdj_B_A, coreAdj_B_B, coreAdj_B_C, coreAdj_B_D,
    coreAdj_C_A, coreAdj_C_B, coreAdj_C_C, coreAdj_C_D,
    coreAdj_D_A, coreAdj_D_B, coreAdj_D_C, coreAdj_D_D] <;>
    fin_cases i <;> decide

private lemma anchor_degree_of_core {k : ℕ} (hk : 3 ≤ k) (g : CoreGroup) :
    #(Finset.univ.filter fun y : AnchorVertex k ↦ y.2.1 < anchorThreshold g y.1) =
      (match g with | .A => 9 | .B => 7 | .C => 7 | .D => 9) + 6 * (k - 3) := by
  have hprod := card_anchor_prod_filter (k := k) (fun j m ↦ m.1 < anchorThreshold g j)
  rw [hprod, sum_fin_three hk]
  have hrest : ∑ j ∈ (Finset.univ : Finset (Fin k)).filter (fun j ↦ 3 ≤ j.1),
      #((Finset.univ : Finset (Fin 25)).filter fun m ↦ m.1 < anchorThreshold g j) =
      6 * (k - 3) := by
    have hcongr : ∀ j ∈ (Finset.univ : Finset (Fin k)).filter (fun j ↦ 3 ≤ j.1),
        #((Finset.univ : Finset (Fin 25)).filter fun m ↦ m.1 < anchorThreshold g j) = 6 := by
      intro j hj
      rw [anchorThreshold_of_three_le g j (Finset.mem_filter.mp hj).2]
      exact card_fin25_lt 6 (by omega)
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, card_fin_three_le hk, smul_eq_mul, mul_comm]
  rw [hrest]
  cases g <;> simp only [anchorThreshold_zero, anchorThreshold_one, anchorThreshold_two,
    card_fin25_lt _ (by omega : 0 ≤ 25), card_fin25_lt _ (by omega : 1 ≤ 25),
    card_fin25_lt _ (by omega : 3 ≤ 25), card_fin25_lt _ (by omega : 6 ≤ 25)]

/-- Degree in `G_k` of a vertex in group `A`. -/
theorem degree_counterexampleGraph_A {k : ℕ} (hk : 3 ≤ k) (i : Fin 4) :
    (counterexampleGraph k).degree (Sum.inl (.A, i)) = 17 + 6 * (k - 3) := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have h := card_filter_neighborFinset_inl k (.A, i) (fun _ ↦ True)
  simp only [Finset.filter_true, and_true] at h
  rw [h, core_degree_val (.A, i), anchor_degree_of_core hk .A]
  dsimp
  omega

/-- Degree in `G_k` of a vertex in group `B`. -/
theorem degree_counterexampleGraph_B {k : ℕ} (hk : 3 ≤ k) (i : Fin 4) :
    (counterexampleGraph k).degree (Sum.inl (.B, i)) = 15 + 6 * (k - 3) := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have h := card_filter_neighborFinset_inl k (.B, i) (fun _ ↦ True)
  simp only [Finset.filter_true, and_true] at h
  rw [h, core_degree_val (.B, i), anchor_degree_of_core hk .B]
  dsimp
  omega

/-- Degree in `G_k` of a vertex in group `C`. -/
theorem degree_counterexampleGraph_C {k : ℕ} (hk : 3 ≤ k) (i : Fin 4) :
    (counterexampleGraph k).degree (Sum.inl (.C, i)) = 10 + 6 * (k - 3) := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have h := card_filter_neighborFinset_inl k (.C, i) (fun _ ↦ True)
  simp only [Finset.filter_true, and_true] at h
  rw [h, core_degree_val (.C, i), anchor_degree_of_core hk .C]
  dsimp
  omega

/-- Degree in `G_k` of a vertex in group `D`. -/
theorem degree_counterexampleGraph_D {k : ℕ} (hk : 3 ≤ k) (i : Fin 4) :
    (counterexampleGraph k).degree (Sum.inl (.D, i)) = 16 + 6 * (k - 3) := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have h := card_filter_neighborFinset_inl k (.D, i) (fun _ ↦ True)
  simp only [Finset.filter_true, and_true] at h
  rw [h, core_degree_val (.D, i), anchor_degree_of_core hk .D]
  dsimp
  omega

private lemma sum_degree_core {k : ℕ} (hk : 3 ≤ k) :
    ∑ x : CoreVertex, (counterexampleGraph k).degree (Sum.inl x) = 232 + 96 * (k - 3) := by
  rw [Fintype.sum_prod_type, sum_coreGroup]
  simp only [degree_counterexampleGraph_A hk, degree_counterexampleGraph_B hk,
    degree_counterexampleGraph_C hk, degree_counterexampleGraph_D hk,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  omega

private lemma degree_counterexampleGraph_inr {k : ℕ} (x : AnchorVertex k) :
    (counterexampleGraph k).degree (Sum.inr x) =
      #(Finset.univ.filter fun y : CoreVertex ↦ x.2.1 < anchorThreshold y.1 x.1) +
        25 * (k - 1) := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have h := card_filter_neighborFinset_inr k x (fun _ ↦ True)
  simp only [Finset.filter_true, and_true] at h
  rw [h, card_anchor_prod_filter (k := k) (fun j _ ↦ x.1 ≠ j)]
  congr 1
  have hsum : ∑ j : Fin k, #((Finset.univ : Finset (Fin 25)).filter fun _ ↦ x.1 ≠ j) =
      ∑ j : Fin k, (if x.1 ≠ j then 25 else 0) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : x.1 ≠ j <;> simp [hj]
  rw [hsum, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]
  congr 1
  have hfilt : ((Finset.univ : Finset (Fin k)).filter fun j ↦ x.1 ≠ j) =
      (Finset.univ : Finset (Fin k)).erase x.1 := by
    ext j
    simp [ne_comm]
  rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]

private lemma sum_degree_anchor {k : ℕ} (hk : 3 ≤ k) :
    ∑ x : AnchorVertex k, (counterexampleGraph k).degree (Sum.inr x) =
      128 + 96 * (k - 3) + 625 * (k * (k - 1)) := by
  simp_rw [degree_counterexampleGraph_inr, Finset.sum_add_distrib]
  have hswap : ∑ x : AnchorVertex k,
      #(Finset.univ.filter fun y : CoreVertex ↦ x.2.1 < anchorThreshold y.1 x.1) =
      ∑ y : CoreVertex,
        #(Finset.univ.filter fun x : AnchorVertex k ↦ x.2.1 < anchorThreshold y.1 x.1) := by
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
  rw [hswap, Fintype.sum_prod_type]
  have hcore : ∑ g : CoreGroup, ∑ i : Fin 4,
      #(Finset.univ.filter fun x : AnchorVertex k ↦ x.2.1 < anchorThreshold g x.1) =
      128 + 96 * (k - 3) := by
    simp_rw [anchor_degree_of_core hk, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul]
    rw [sum_coreGroup]
    dsimp
    omega
  rw [hcore, Finset.sum_const, Finset.card_univ, card_anchorVertex, smul_eq_mul]
  ring

/-- The expanded edge count of `G_k` for `k ≥ 3`: `52 + 128 + 96(k - 3) + 625 * choose k 2`. -/
theorem card_edgeFinset_counterexampleGraph_expanded {k : ℕ} (hk : 3 ≤ k) :
    #(counterexampleGraph k).edgeFinset = 52 + 128 + 96 * (k - 3) + 625 * k.choose 2 := by
  have hhand := (counterexampleGraph k).sum_degrees_eq_twice_card_edges
  rw [Fintype.sum_sum_type, sum_degree_core hk, sum_degree_anchor hk] at hhand
  have hchoose : 2 * k.choose 2 = k * (k - 1) := by
    rw [Nat.choose_two_right]
    exact Nat.mul_div_cancel' (Nat.even_mul_pred_self k).two_dvd
  omega

/-- The simplified edge count of `G_k` for `k ≥ 3`: `625 * choose k 2 + 96 * k - 108`. -/
theorem card_edgeFinset_counterexampleGraph {k : ℕ} (hk : 3 ≤ k) :
    #(counterexampleGraph k).edgeFinset = 625 * k.choose 2 + 96 * k - 108 := by
  rw [card_edgeFinset_counterexampleGraph_expanded hk]
  omega

end GraphSizeAndConnectivity

section CoalitionAndColorings

/-- The sixteen-vertex coalition `Q = A ∪ B ∪ C ∪ D` of core vertices. -/
def coreCoalition (k : ℕ) : Finset (CounterexampleVertex k) :=
  Finset.univ.image Sum.inl

/-- Unfolding lemma for `coreCoalition`. -/
theorem coreCoalition_def (k : ℕ) :
    coreCoalition k = Finset.univ.image Sum.inl := by
  unfold coreCoalition
  rfl

@[simp]
theorem inl_mem_coreCoalition (k : ℕ) (x : CoreVertex) :
    Sum.inl x ∈ coreCoalition k := by
  rw [coreCoalition_def]
  exact Finset.mem_image.mpr ⟨x, Finset.mem_univ x, rfl⟩

@[simp]
theorem not_inr_mem_coreCoalition (k : ℕ) (y : AnchorVertex k) :
    Sum.inr y ∉ coreCoalition k := by
  simp [coreCoalition_def]

theorem mem_coreCoalition_iff (k : ℕ) (v : CounterexampleVertex k) :
    v ∈ coreCoalition k ↔ ∃ x, v = Sum.inl x := by
  rcases v with x | y <;> simp

/-- The coalition `Q` has cardinality `16`. -/
theorem card_coreCoalition (k : ℕ) : #(coreCoalition k) = 16 := by
  rw [coreCoalition_def, Finset.card_image_of_injective _ Sum.inl_injective,
    Finset.card_univ, card_coreVertex]

/-- The initial `k`-coloring `σ`: anchor set `R_{j+1}` gets color `j`, while `A, B, C, D` get
colors `0, 1, 2, 0` (corresponding to `1, 2, 3, 1` in 1-based indexing). -/
def sigmaColoring (k : ℕ) (hk : 3 ≤ k) : CounterexampleVertex k → Fin k
  | Sum.inl (.A, _) => ⟨0, by omega⟩
  | Sum.inl (.B, _) => ⟨1, by omega⟩
  | Sum.inl (.C, _) => ⟨2, by omega⟩
  | Sum.inl (.D, _) => ⟨0, by omega⟩
  | Sum.inr (j, _) => j

@[simp]
theorem sigmaColoring_inl_A (k : ℕ) (hk : 3 ≤ k) (i : Fin 4) :
    sigmaColoring k hk (Sum.inl (.A, i)) = ⟨0, by omega⟩ := by
  unfold sigmaColoring
  rfl

@[simp]
theorem sigmaColoring_inl_B (k : ℕ) (hk : 3 ≤ k) (i : Fin 4) :
    sigmaColoring k hk (Sum.inl (.B, i)) = ⟨1, by omega⟩ := by
  unfold sigmaColoring
  rfl

@[simp]
theorem sigmaColoring_inl_C (k : ℕ) (hk : 3 ≤ k) (i : Fin 4) :
    sigmaColoring k hk (Sum.inl (.C, i)) = ⟨2, by omega⟩ := by
  unfold sigmaColoring
  rfl

@[simp]
theorem sigmaColoring_inl_D (k : ℕ) (hk : 3 ≤ k) (i : Fin 4) :
    sigmaColoring k hk (Sum.inl (.D, i)) = ⟨0, by omega⟩ := by
  unfold sigmaColoring
  rfl

@[simp]
theorem sigmaColoring_inr (k : ℕ) (hk : 3 ≤ k) (y : AnchorVertex k) :
    sigmaColoring k hk (Sum.inr y) = y.1 := by
  unfold sigmaColoring
  rfl

/-- The deviating `k`-coloring `τ`: anchor set `R_{j+1}` retains color `j`, while `A, B, C, D`
switch to colors `2, 0, 1, 1` (corresponding to `3, 1, 2, 2` in 1-based indexing). -/
def tauColoring (k : ℕ) (hk : 3 ≤ k) : CounterexampleVertex k → Fin k
  | Sum.inl (.A, _) => ⟨2, by omega⟩
  | Sum.inl (.B, _) => ⟨0, by omega⟩
  | Sum.inl (.C, _) => ⟨1, by omega⟩
  | Sum.inl (.D, _) => ⟨1, by omega⟩
  | Sum.inr (j, _) => j

@[simp]
theorem tauColoring_inl_A (k : ℕ) (hk : 3 ≤ k) (i : Fin 4) :
    tauColoring k hk (Sum.inl (.A, i)) = ⟨2, by omega⟩ := by
  unfold tauColoring
  rfl

@[simp]
theorem tauColoring_inl_B (k : ℕ) (hk : 3 ≤ k) (i : Fin 4) :
    tauColoring k hk (Sum.inl (.B, i)) = ⟨0, by omega⟩ := by
  unfold tauColoring
  rfl

@[simp]
theorem tauColoring_inl_C (k : ℕ) (hk : 3 ≤ k) (i : Fin 4) :
    tauColoring k hk (Sum.inl (.C, i)) = ⟨1, by omega⟩ := by
  unfold tauColoring
  rfl

@[simp]
theorem tauColoring_inl_D (k : ℕ) (hk : 3 ≤ k) (i : Fin 4) :
    tauColoring k hk (Sum.inl (.D, i)) = ⟨1, by omega⟩ := by
  unfold tauColoring
  rfl

@[simp]
theorem tauColoring_inr (k : ℕ) (hk : 3 ≤ k) (y : AnchorVertex k) :
    tauColoring k hk (Sum.inr y) = y.1 := by
  unfold tauColoring
  rfl

/-- Outside the coalition `Q`, `τ` agrees with `σ`. -/
theorem tauColoring_eq_sigmaColoring_of_not_mem {k : ℕ} (hk : 3 ≤ k)
    {v : CounterexampleVertex k} (hv : v ∉ coreCoalition k) :
    tauColoring k hk v = sigmaColoring k hk v := by
  rcases v with x | y
  · exact absurd (inl_mem_coreCoalition k x) hv
  · simp

/-- Every member of `Q` strictly changes its color from `σ` to `τ`. -/
theorem tauColoring_ne_sigmaColoring_of_mem {k : ℕ} (hk : 3 ≤ k)
    {v : CounterexampleVertex k} (hv : v ∈ coreCoalition k) :
    tauColoring k hk v ≠ sigmaColoring k hk v := by
  rcases (mem_coreCoalition_iff k v).mp hv with ⟨⟨g, i⟩, rfl⟩
  cases g <;> simp [Fin.ext_iff]

end CoalitionAndColorings

section UtilitiesAndConflicts

private lemma card_anchor_col_eq {k : ℕ} (g : CoreGroup) (j₀ : Fin k) (t : ℕ)
    (ht : anchorThreshold g j₀ = t) (ht25 : t ≤ 25) :
    #(Finset.univ.filter fun y : AnchorVertex k ↦
      y.2.1 < anchorThreshold g y.1 ∧ y.1 = j₀) = t := by
  have h1 : (Finset.univ.filter fun y : AnchorVertex k ↦
      y.2.1 < anchorThreshold g y.1 ∧ y.1 = j₀) =
      ((Finset.univ : Finset (Fin 25)).filter fun m ↦ m.1 < t).map
        ⟨fun m ↦ (j₀, m), fun _ _ h ↦ (Prod.mk.inj h).2⟩ := by
    ext ⟨j, m⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    constructor
    · rintro ⟨hm, rfl⟩
      exact ⟨m, ht ▸ hm, rfl⟩
    · rintro ⟨m', hm', h⟩
      cases Prod.mk.inj h with
      | intro hj hm => subst hj; subst hm; exact ⟨ht.symm ▸ hm', rfl⟩
  rw [h1, Finset.card_map]
  exact card_fin25_lt t ht25

private lemma card_coreAdj_group_filter (g : CoreGroup) (i : Fin 4) (P : CoreGroup → Bool) :
    #(Finset.univ.filter fun y : CoreVertex ↦ coreAdj (g, i) y ∧ P y.1 = true) =
      (if P .A = true then
        #((Finset.univ : Finset (Fin 4)).filter fun j ↦ coreAdj (g, i) (.A, j)) else 0) +
      (if P .B = true then
        #((Finset.univ : Finset (Fin 4)).filter fun j ↦ coreAdj (g, i) (.B, j)) else 0) +
      (if P .C = true then
        #((Finset.univ : Finset (Fin 4)).filter fun j ↦ coreAdj (g, i) (.C, j)) else 0) +
      (if P .D = true then
        #((Finset.univ : Finset (Fin 4)).filter fun j ↦ coreAdj (g, i) (.D, j)) else 0) := by
  rw [card_coreVertex_filter]
  congr 1
  · congr 1
    · congr 1
      · cases h : P .A <;> simp [h]
      · cases h : P .B <;> simp [h]
    · cases h : P .C <;> simp [h]
  · cases h : P .D <;> simp [h]

private lemma colorNeighborCount_sigma_A {k : ℕ} (hk : 3 ≤ k) (i : Fin 4) :
    colorNeighborCount (counterexampleGraph k) (sigmaColoring k hk)
      (Sum.inl (.A, i)) (sigmaColoring k hk (Sum.inl (.A, i))) = 4 := by
  rw [colorNeighborCount_def, card_filter_neighborFinset_inl]
  have hcore : #(Finset.univ.filter fun y : CoreVertex ↦
      coreAdj (.A, i) y ∧ sigmaColoring k hk (Sum.inl y) = ⟨0, by omega⟩) = 4 := by
    have hpred : ∀ y : CoreVertex,
        (coreAdj (.A, i) y ∧ sigmaColoring k hk (Sum.inl y) = ⟨0, by omega⟩) ↔
          (coreAdj (.A, i) y ∧ decide (y.1 = .A ∨ y.1 = .D) = true) := by
      rintro ⟨g, j⟩; cases g <;> simp
    simp_rw [hpred]
    rw [card_coreAdj_group_filter .A i (fun g ↦ decide (g = .A ∨ g = .D))]
    simp only [card_fin4_filter, coreAdj_A_A, coreAdj_A_B, coreAdj_A_C, coreAdj_A_D]
    fin_cases i <;> decide
  have hanc := card_anchor_col_eq .A (⟨0, by omega⟩ : Fin k) 0 (by simp) (by omega)
  simpa using congrArg₂ (· + ·) hcore hanc

private lemma colorNeighborCount_sigma_B {k : ℕ} (hk : 3 ≤ k) (i : Fin 4) :
    colorNeighborCount (counterexampleGraph k) (sigmaColoring k hk)
      (Sum.inl (.B, i)) (sigmaColoring k hk (Sum.inl (.B, i))) = 1 := by
  rw [colorNeighborCount_def, card_filter_neighborFinset_inl]
  have hcore : #(Finset.univ.filter fun y : CoreVertex ↦
      coreAdj (.B, i) y ∧ sigmaColoring k hk (Sum.inl y) = ⟨1, by omega⟩) = 0 := by
    have hpred : ∀ y : CoreVertex,
        (coreAdj (.B, i) y ∧ sigmaColoring k hk (Sum.inl y) = ⟨1, by omega⟩) ↔
          (coreAdj (.B, i) y ∧ decide (y.1 = .B) = true) := by
      rintro ⟨g, j⟩; cases g <;> simp
    simp_rw [hpred]
    rw [card_coreAdj_group_filter .B i (fun g ↦ decide (g = .B))]
    simp only [card_fin4_filter, coreAdj_B_A, coreAdj_B_B, coreAdj_B_C, coreAdj_B_D]
    fin_cases i <;> decide
  have hanc := card_anchor_col_eq .B (⟨1, by omega⟩ : Fin k) 1 (by simp) (by omega)
  simpa using congrArg₂ (· + ·) hcore hanc

private lemma colorNeighborCount_sigma_C {k : ℕ} (hk : 3 ≤ k) (i : Fin 4) :
    colorNeighborCount (counterexampleGraph k) (sigmaColoring k hk)
      (Sum.inl (.C, i)) (sigmaColoring k hk (Sum.inl (.C, i))) = 1 := by
  rw [colorNeighborCount_def, card_filter_neighborFinset_inl]
  have hcore : #(Finset.univ.filter fun y : CoreVertex ↦
      coreAdj (.C, i) y ∧ sigmaColoring k hk (Sum.inl y) = ⟨2, by omega⟩) = 0 := by
    have hpred : ∀ y : CoreVertex,
        (coreAdj (.C, i) y ∧ sigmaColoring k hk (Sum.inl y) = ⟨2, by omega⟩) ↔
          (coreAdj (.C, i) y ∧ decide (y.1 = .C) = true) := by
      rintro ⟨g, j⟩; cases g <;> simp
    simp_rw [hpred]
    rw [card_coreAdj_group_filter .C i (fun g ↦ decide (g = .C))]
    simp only [card_fin4_filter, coreAdj_C_A, coreAdj_C_B, coreAdj_C_C, coreAdj_C_D]
    fin_cases i <;> decide
  have hanc := card_anchor_col_eq .C (⟨2, by omega⟩ : Fin k) 1 (by simp) (by omega)
  simpa using congrArg₂ (· + ·) hcore hanc

private lemma colorNeighborCount_sigma_D {k : ℕ} (hk : 3 ≤ k) (i : Fin 4) :
    colorNeighborCount (counterexampleGraph k) (sigmaColoring k hk)
      (Sum.inl (.D, i)) (sigmaColoring k hk (Sum.inl (.D, i))) = 4 := by
  rw [colorNeighborCount_def, card_filter_neighborFinset_inl]
  have hcore : #(Finset.univ.filter fun y : CoreVertex ↦
      coreAdj (.D, i) y ∧ sigmaColoring k hk (Sum.inl y) = ⟨0, by omega⟩) = 4 := by
    have hpred : ∀ y : CoreVertex,
        (coreAdj (.D, i) y ∧ sigmaColoring k hk (Sum.inl y) = ⟨0, by omega⟩) ↔
          (coreAdj (.D, i) y ∧ decide (y.1 = .A ∨ y.1 = .D) = true) := by
      rintro ⟨g, j⟩; cases g <;> simp
    simp_rw [hpred]
    rw [card_coreAdj_group_filter .D i (fun g ↦ decide (g = .A ∨ g = .D))]
    simp only [card_fin4_filter, coreAdj_D_A, coreAdj_D_B, coreAdj_D_C, coreAdj_D_D]
    fin_cases i <;> decide
  have hanc := card_anchor_col_eq .D (⟨0, by omega⟩ : Fin k) 0 (by simp) (by omega)
  simpa using congrArg₂ (· + ·) hcore hanc

private lemma colorNeighborCount_tau_A {k : ℕ} (hk : 3 ≤ k) (i : Fin 4) :
    colorNeighborCount (counterexampleGraph k) (tauColoring k hk)
      (Sum.inl (.A, i)) (tauColoring k hk (Sum.inl (.A, i))) = 3 := by
  rw [colorNeighborCount_def, card_filter_neighborFinset_inl]
  have hcore : #(Finset.univ.filter fun y : CoreVertex ↦
      coreAdj (.A, i) y ∧ tauColoring k hk (Sum.inl y) = ⟨2, by omega⟩) = 0 := by
    have hpred : ∀ y : CoreVertex,
        (coreAdj (.A, i) y ∧ tauColoring k hk (Sum.inl y) = ⟨2, by omega⟩) ↔
          (coreAdj (.A, i) y ∧ decide (y.1 = .A) = true) := by
      rintro ⟨g, j⟩; cases g <;> simp
    simp_rw [hpred]
    rw [card_coreAdj_group_filter .A i (fun g ↦ decide (g = .A))]
    simp only [card_fin4_filter, coreAdj_A_A, coreAdj_A_B, coreAdj_A_C, coreAdj_A_D]
    fin_cases i <;> decide
  have hanc := card_anchor_col_eq .A (⟨2, by omega⟩ : Fin k) 3 (by simp) (by omega)
  simpa using congrArg₂ (· + ·) hcore hanc

private lemma colorNeighborCount_tau_B {k : ℕ} (hk : 3 ≤ k) (i : Fin 4) :
    colorNeighborCount (counterexampleGraph k) (tauColoring k hk)
      (Sum.inl (.B, i)) (tauColoring k hk (Sum.inl (.B, i))) = 0 := by
  rw [colorNeighborCount_def, card_filter_neighborFinset_inl]
  have hcore : #(Finset.univ.filter fun y : CoreVertex ↦
      coreAdj (.B, i) y ∧ tauColoring k hk (Sum.inl y) = ⟨0, by omega⟩) = 0 := by
    have hpred : ∀ y : CoreVertex,
        (coreAdj (.B, i) y ∧ tauColoring k hk (Sum.inl y) = ⟨0, by omega⟩) ↔
          (coreAdj (.B, i) y ∧ decide (y.1 = .B) = true) := by
      rintro ⟨g, j⟩; cases g <;> simp
    simp_rw [hpred]
    rw [card_coreAdj_group_filter .B i (fun g ↦ decide (g = .B))]
    simp only [card_fin4_filter, coreAdj_B_A, coreAdj_B_B, coreAdj_B_C, coreAdj_B_D]
    fin_cases i <;> decide
  have hanc := card_anchor_col_eq .B (⟨0, by omega⟩ : Fin k) 0 (by simp) (by omega)
  simpa using congrArg₂ (· + ·) hcore hanc

private lemma colorNeighborCount_tau_C {k : ℕ} (hk : 3 ≤ k) (i : Fin 4) :
    colorNeighborCount (counterexampleGraph k) (tauColoring k hk)
      (Sum.inl (.C, i)) (tauColoring k hk (Sum.inl (.C, i))) = 0 := by
  rw [colorNeighborCount_def, card_filter_neighborFinset_inl]
  have hcore : #(Finset.univ.filter fun y : CoreVertex ↦
      coreAdj (.C, i) y ∧ tauColoring k hk (Sum.inl y) = ⟨1, by omega⟩) = 0 := by
    have hpred : ∀ y : CoreVertex,
        (coreAdj (.C, i) y ∧ tauColoring k hk (Sum.inl y) = ⟨1, by omega⟩) ↔
          (coreAdj (.C, i) y ∧ decide (y.1 = .C ∨ y.1 = .D) = true) := by
      rintro ⟨g, j⟩; cases g <;> simp
    simp_rw [hpred]
    rw [card_coreAdj_group_filter .C i (fun g ↦ decide (g = .C ∨ g = .D))]
    simp only [card_fin4_filter, coreAdj_C_A, coreAdj_C_B, coreAdj_C_C, coreAdj_C_D]
    fin_cases i <;> decide
  have hanc := card_anchor_col_eq .C (⟨1, by omega⟩ : Fin k) 0 (by simp) (by omega)
  simpa using congrArg₂ (· + ·) hcore hanc

private lemma colorNeighborCount_tau_D {k : ℕ} (hk : 3 ≤ k) (i : Fin 4) :
    colorNeighborCount (counterexampleGraph k) (tauColoring k hk)
      (Sum.inl (.D, i)) (tauColoring k hk (Sum.inl (.D, i))) = 3 := by
  rw [colorNeighborCount_def, card_filter_neighborFinset_inl]
  have hcore : #(Finset.univ.filter fun y : CoreVertex ↦
      coreAdj (.D, i) y ∧ tauColoring k hk (Sum.inl y) = ⟨1, by omega⟩) = 0 := by
    have hpred : ∀ y : CoreVertex,
        (coreAdj (.D, i) y ∧ tauColoring k hk (Sum.inl y) = ⟨1, by omega⟩) ↔
          (coreAdj (.D, i) y ∧ decide (y.1 = .C ∨ y.1 = .D) = true) := by
      rintro ⟨g, j⟩; cases g <;> simp
    simp_rw [hpred]
    rw [card_coreAdj_group_filter .D i (fun g ↦ decide (g = .C ∨ g = .D))]
    simp only [card_fin4_filter, coreAdj_D_A, coreAdj_D_B, coreAdj_D_C, coreAdj_D_D]
    fin_cases i <;> decide
  have hanc := card_anchor_col_eq .D (⟨1, by omega⟩ : Fin k) 3 (by simp) (by omega)
  simpa using congrArg₂ (· + ·) hcore hanc

/-- Utility of each vertex in `A` under `σ`: `u_{a_i}(σ) = 13 + 6(k - 3)`. -/
theorem playerUtility_sigma_A {k : ℕ} (hk : 3 ≤ k) (i : Fin 4) :
    playerUtility (counterexampleGraph k) (sigmaColoring k hk) (Sum.inl (.A, i)) =
      13 + 6 * (k - 3) := by
  have h1 := playerUtility_add_colorNeighborCount (counterexampleGraph k) (sigmaColoring k hk)
    (Sum.inl (.A, i))
  rw [colorNeighborCount_sigma_A hk i, degree_counterexampleGraph_A hk i] at h1
  omega

/-- Utility of each vertex in `B` under `σ`: `u_{b_i}(σ) = 14 + 6(k - 3)`. -/
theorem playerUtility_sigma_B {k : ℕ} (hk : 3 ≤ k) (i : Fin 4) :
    playerUtility (counterexampleGraph k) (sigmaColoring k hk) (Sum.inl (.B, i)) =
      14 + 6 * (k - 3) := by
  have h1 := playerUtility_add_colorNeighborCount (counterexampleGraph k) (sigmaColoring k hk)
    (Sum.inl (.B, i))
  rw [colorNeighborCount_sigma_B hk i, degree_counterexampleGraph_B hk i] at h1
  omega

/-- Utility of each vertex in `C` under `σ`: `u_{c_i}(σ) = 9 + 6(k - 3)`. -/
theorem playerUtility_sigma_C {k : ℕ} (hk : 3 ≤ k) (i : Fin 4) :
    playerUtility (counterexampleGraph k) (sigmaColoring k hk) (Sum.inl (.C, i)) =
      9 + 6 * (k - 3) := by
  have h1 := playerUtility_add_colorNeighborCount (counterexampleGraph k) (sigmaColoring k hk)
    (Sum.inl (.C, i))
  rw [colorNeighborCount_sigma_C hk i, degree_counterexampleGraph_C hk i] at h1
  omega

/-- Utility of each vertex in `D` under `σ`: `u_{d_i}(σ) = 12 + 6(k - 3)`. -/
theorem playerUtility_sigma_D {k : ℕ} (hk : 3 ≤ k) (i : Fin 4) :
    playerUtility (counterexampleGraph k) (sigmaColoring k hk) (Sum.inl (.D, i)) =
      12 + 6 * (k - 3) := by
  have h1 := playerUtility_add_colorNeighborCount (counterexampleGraph k) (sigmaColoring k hk)
    (Sum.inl (.D, i))
  rw [colorNeighborCount_sigma_D hk i, degree_counterexampleGraph_D hk i] at h1
  omega

/-- Utility of each vertex in `A` under `τ`: `u_{a_i}(τ) = 14 + 6(k - 3)`. -/
theorem playerUtility_tau_A {k : ℕ} (hk : 3 ≤ k) (i : Fin 4) :
    playerUtility (counterexampleGraph k) (tauColoring k hk) (Sum.inl (.A, i)) =
      14 + 6 * (k - 3) := by
  have h1 := playerUtility_add_colorNeighborCount (counterexampleGraph k) (tauColoring k hk)
    (Sum.inl (.A, i))
  rw [colorNeighborCount_tau_A hk i, degree_counterexampleGraph_A hk i] at h1
  omega

/-- Utility of each vertex in `B` under `τ`: `u_{b_i}(τ) = 15 + 6(k - 3)`. -/
theorem playerUtility_tau_B {k : ℕ} (hk : 3 ≤ k) (i : Fin 4) :
    playerUtility (counterexampleGraph k) (tauColoring k hk) (Sum.inl (.B, i)) =
      15 + 6 * (k - 3) := by
  have h1 := playerUtility_add_colorNeighborCount (counterexampleGraph k) (tauColoring k hk)
    (Sum.inl (.B, i))
  rw [colorNeighborCount_tau_B hk i, degree_counterexampleGraph_B hk i] at h1
  omega

/-- Utility of each vertex in `C` under `τ`: `u_{c_i}(τ) = 10 + 6(k - 3)`. -/
theorem playerUtility_tau_C {k : ℕ} (hk : 3 ≤ k) (i : Fin 4) :
    playerUtility (counterexampleGraph k) (tauColoring k hk) (Sum.inl (.C, i)) =
      10 + 6 * (k - 3) := by
  have h1 := playerUtility_add_colorNeighborCount (counterexampleGraph k) (tauColoring k hk)
    (Sum.inl (.C, i))
  rw [colorNeighborCount_tau_C hk i, degree_counterexampleGraph_C hk i] at h1
  omega

/-- Utility of each vertex in `D` under `τ`: `u_{d_i}(τ) = 13 + 6(k - 3)`. -/
theorem playerUtility_tau_D {k : ℕ} (hk : 3 ≤ k) (i : Fin 4) :
    playerUtility (counterexampleGraph k) (tauColoring k hk) (Sum.inl (.D, i)) =
      13 + 6 * (k - 3) := by
  have h1 := playerUtility_add_colorNeighborCount (counterexampleGraph k) (tauColoring k hk)
    (Sum.inl (.D, i))
  rw [colorNeighborCount_tau_D hk i, degree_counterexampleGraph_D hk i] at h1
  omega

/-- Every member of the coalition `Q` gains exactly `1` unit of utility when deviating from `σ`
to `τ`. -/
theorem playerUtility_tau_sub_sigma_eq_one {k : ℕ} (hk : 3 ≤ k) :
    ∀ v ∈ coreCoalition k,
      playerUtility (counterexampleGraph k) (tauColoring k hk) v -
        playerUtility (counterexampleGraph k) (sigmaColoring k hk) v = 1 := by
  intro v hv
  rcases (mem_coreCoalition_iff k v).mp hv with ⟨⟨g, i⟩, rfl⟩
  cases g
  · rw [playerUtility_tau_A hk i, playerUtility_sigma_A hk i]; omega
  · rw [playerUtility_tau_B hk i, playerUtility_sigma_B hk i]; omega
  · rw [playerUtility_tau_C hk i, playerUtility_sigma_C hk i]; omega
  · rw [playerUtility_tau_D hk i, playerUtility_sigma_D hk i]; omega

/-- The pair `(Q, τ)` is a strong deviation from `σ` in `G_k`. -/
theorem isStrongDeviation_sigma_coreCoalition_tau {k : ℕ} (hk : 3 ≤ k) :
    IsStrongDeviation (counterexampleGraph k) (sigmaColoring k hk)
      (coreCoalition k) (tauColoring k hk) := by
  refine ⟨⟨Sum.inl (.A, 0), inl_mem_coreCoalition k _⟩, ?_, ?_⟩
  · intro v hv
    exact tauColoring_eq_sigmaColoring_of_not_mem hk hv
  · intro v hv
    refine ⟨tauColoring_ne_sigmaColoring_of_mem hk hv, ?_⟩
    have hgain := playerUtility_tau_sub_sigma_eq_one hk v hv
    omega

private def coreGraph : SimpleGraph CoreVertex where
  Adj := coreAdj
  symm := ⟨fun _ _ h ↦ coreAdj_symm h⟩
  loopless := ⟨coreAdj_irrefl⟩

private instance instDecidableRelCoreGraphAdj : DecidableRel coreGraph.Adj :=
  instDecidableRelCoreAdj

private def sigmaCoreColor : CoreVertex → Fin 3
  | (.A, _) => 0
  | (.B, _) => 1
  | (.C, _) => 2
  | (.D, _) => 0

private def tauCoreColor : CoreVertex → Fin 3
  | (.A, _) => 2
  | (.B, _) => 0
  | (.C, _) => 1
  | (.D, _) => 1

private lemma inducedMonoEdgeCount_coreCoalition_eq {k : ℕ} (σ : CounterexampleVertex k → Fin k)
    (σ₀ : CoreVertex → Fin 3)
    (hcol : ∀ x y : CoreVertex, σ (Sum.inl x) = σ (Sum.inl y) ↔ σ₀ x = σ₀ y) :
    inducedMonoEdgeCount (counterexampleGraph k) (coreCoalition k) σ =
      monoEdgeCount coreGraph σ₀ := by
  rw [inducedMonoEdgeCount_def, monoEdgeCount_def]
  symm
  refine Finset.card_bij
    (fun e _ ↦ (Sym2.map Sum.inl e : Sym2 (CounterexampleVertex k))) ?_ ?_ ?_
  · intro e he
    induction e using Sym2.ind with
    | _ x y =>
      have he' := Finset.mem_filter.mp he
      have hadj : coreAdj x y := SimpleGraph.mem_edgeFinset.mp he'.1
      have hmono : σ₀ x = σ₀ y := by
        simpa [isMonochromaticEdge_sdiff] using he'.2
      refine Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr hadj, ⟨?_, ?_⟩⟩
      · intro v hv
        change v ∈ s(Sum.inl x, Sum.inl y) at hv
        simp only [Sym2.mem_iff] at hv
        rcases hv with rfl | rfl <;> exact inl_mem_coreCoalition k _
      · change isMonochromaticEdge (counterexampleGraph k) σ s(Sum.inl x, Sum.inl y)
        rw [isMonochromaticEdge_sdiff]
        exact (hcol x y).mpr hmono
  · intro e₁ _ e₂ _ h
    exact Sym2.map.injective Sum.inl_injective h
  · intro e he
    induction e using Sym2.ind with
    | _ u v =>
      have he' := Finset.mem_filter.mp he
      rcases (mem_coreCoalition_iff k u).mp (he'.2.1 u (Sym2.mem_mk_left u v)) with ⟨x, rfl⟩
      rcases (mem_coreCoalition_iff k v).mp (he'.2.1 v (Sym2.mem_mk_right _ v)) with ⟨y, rfl⟩
      have hadj : coreAdj x y := SimpleGraph.mem_edgeFinset.mp he'.1
      have hmono : σ (Sum.inl x) = σ (Sum.inl y) := by
        simpa [isMonochromaticEdge_sdiff] using he'.2.2
      refine ⟨s(x, y), Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr hadj, ?_⟩, rfl⟩
      rw [isMonochromaticEdge_sdiff]
      exact (hcol x y).mp hmono

private lemma colorNeighborCount_coreGraph_eq (σ₀ : CoreVertex → Fin 3) (x : CoreVertex) :
    colorNeighborCount coreGraph σ₀ x (σ₀ x) =
      #(Finset.univ.filter fun y : CoreVertex ↦ coreAdj x y ∧ σ₀ y = σ₀ x) := by
  rw [colorNeighborCount_def]
  congr 1
  ext y
  simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset, Finset.mem_univ, true_and]
  rfl

private lemma coreGraph_group_mono_sum (σ₀ : CoreVertex → Fin 3) (g : CoreGroup)
    (P : CoreGroup → Bool)
    (hpred : ∀ (i : Fin 4) (y : CoreVertex),
      (coreAdj (g, i) y ∧ σ₀ y = σ₀ (g, i)) ↔ (coreAdj (g, i) y ∧ P y.1 = true)) :
    ∑ i : Fin 4, colorNeighborCount coreGraph σ₀ (g, i) (σ₀ (g, i)) =
      ∑ i : Fin 4,
        ((if P .A = true then
            #((Finset.univ : Finset (Fin 4)).filter fun j ↦ coreAdj (g, i) (.A, j)) else 0) +
         (if P .B = true then
            #((Finset.univ : Finset (Fin 4)).filter fun j ↦ coreAdj (g, i) (.B, j)) else 0) +
         (if P .C = true then
            #((Finset.univ : Finset (Fin 4)).filter fun j ↦ coreAdj (g, i) (.C, j)) else 0) +
         (if P .D = true then
            #((Finset.univ : Finset (Fin 4)).filter fun j ↦ coreAdj (g, i) (.D, j)) else 0)) := by
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [colorNeighborCount_coreGraph_eq]
  simp_rw [hpred i]
  exact card_coreAdj_group_filter g i P

/-- Under `σ`, the core coalition `Q` contains `16` internal monochromatic edges (the `16` edges
between `A` and `D`). -/
theorem inducedMonoEdgeCount_coreCoalition_sigma {k : ℕ} (hk : 3 ≤ k) :
    inducedMonoEdgeCount (counterexampleGraph k) (coreCoalition k) (sigmaColoring k hk) = 16 := by
  rw [inducedMonoEdgeCount_coreCoalition_eq (sigmaColoring k hk) sigmaCoreColor]
  · have hsum := sum_colorNeighborCount_self_eq_two_mul_monoEdgeCount coreGraph sigmaCoreColor
    rw [Fintype.sum_prod_type, sum_coreGroup] at hsum
    have hA : ∑ i : Fin 4, colorNeighborCount coreGraph sigmaCoreColor (.A, i)
        (sigmaCoreColor (.A, i)) = 16 := by
      rw [coreGraph_group_mono_sum sigmaCoreColor .A (fun g ↦ decide (g = .A ∨ g = .D))]
      · simp only [card_fin4_filter, coreAdj_A_A, coreAdj_A_B, coreAdj_A_C, coreAdj_A_D]
        decide
      · intro i ⟨g, j⟩; cases g <;> simp [sigmaCoreColor]
    have hB : ∑ i : Fin 4, colorNeighborCount coreGraph sigmaCoreColor (.B, i)
        (sigmaCoreColor (.B, i)) = 0 := by
      rw [coreGraph_group_mono_sum sigmaCoreColor .B (fun g ↦ decide (g = .B))]
      · simp only [card_fin4_filter, coreAdj_B_A, coreAdj_B_B, coreAdj_B_C, coreAdj_B_D]
        decide
      · intro i ⟨g, j⟩; cases g <;> simp [sigmaCoreColor]
    have hC : ∑ i : Fin 4, colorNeighborCount coreGraph sigmaCoreColor (.C, i)
        (sigmaCoreColor (.C, i)) = 0 := by
      rw [coreGraph_group_mono_sum sigmaCoreColor .C (fun g ↦ decide (g = .C))]
      · simp only [card_fin4_filter, coreAdj_C_A, coreAdj_C_B, coreAdj_C_C, coreAdj_C_D]
        decide
      · intro i ⟨g, j⟩; cases g <;> simp [sigmaCoreColor]
    have hD : ∑ i : Fin 4, colorNeighborCount coreGraph sigmaCoreColor (.D, i)
        (sigmaCoreColor (.D, i)) = 16 := by
      rw [coreGraph_group_mono_sum sigmaCoreColor .D (fun g ↦ decide (g = .A ∨ g = .D))]
      · simp only [card_fin4_filter, coreAdj_D_A, coreAdj_D_B, coreAdj_D_C, coreAdj_D_D]
        decide
      · intro i ⟨g, j⟩; cases g <;> simp [sigmaCoreColor]
    rw [hA, hB, hC, hD] at hsum
    omega
  · rintro ⟨g₁, i₁⟩ ⟨g₂, i₂⟩
    cases g₁ <;> cases g₂ <;> simp [sigmaCoreColor]

/-- Under `τ`, the core coalition `Q` contains `0` internal monochromatic edges. -/
theorem inducedMonoEdgeCount_coreCoalition_tau {k : ℕ} (hk : 3 ≤ k) :
    inducedMonoEdgeCount (counterexampleGraph k) (coreCoalition k) (tauColoring k hk) = 0 := by
  rw [inducedMonoEdgeCount_coreCoalition_eq (tauColoring k hk) tauCoreColor]
  · have hsum := sum_colorNeighborCount_self_eq_two_mul_monoEdgeCount coreGraph tauCoreColor
    rw [Fintype.sum_prod_type, sum_coreGroup] at hsum
    have hA : ∑ i : Fin 4, colorNeighborCount coreGraph tauCoreColor (.A, i)
        (tauCoreColor (.A, i)) = 0 := by
      rw [coreGraph_group_mono_sum tauCoreColor .A (fun g ↦ decide (g = .A))]
      · simp only [card_fin4_filter, coreAdj_A_A, coreAdj_A_B, coreAdj_A_C, coreAdj_A_D]
        decide
      · intro i ⟨g, j⟩; cases g <;> simp [tauCoreColor]
    have hB : ∑ i : Fin 4, colorNeighborCount coreGraph tauCoreColor (.B, i)
        (tauCoreColor (.B, i)) = 0 := by
      rw [coreGraph_group_mono_sum tauCoreColor .B (fun g ↦ decide (g = .B))]
      · simp only [card_fin4_filter, coreAdj_B_A, coreAdj_B_B, coreAdj_B_C, coreAdj_B_D]
        decide
      · intro i ⟨g, j⟩; cases g <;> simp [tauCoreColor]
    have hC : ∑ i : Fin 4, colorNeighborCount coreGraph tauCoreColor (.C, i)
        (tauCoreColor (.C, i)) = 0 := by
      rw [coreGraph_group_mono_sum tauCoreColor .C (fun g ↦ decide (g = .C ∨ g = .D))]
      · simp only [card_fin4_filter, coreAdj_C_A, coreAdj_C_B, coreAdj_C_C, coreAdj_C_D]
        decide
      · intro i ⟨g, j⟩; cases g <;> simp [tauCoreColor]
    have hD : ∑ i : Fin 4, colorNeighborCount coreGraph tauCoreColor (.D, i)
        (tauCoreColor (.D, i)) = 0 := by
      rw [coreGraph_group_mono_sum tauCoreColor .D (fun g ↦ decide (g = .C ∨ g = .D))]
      · simp only [card_fin4_filter, coreAdj_D_A, coreAdj_D_B, coreAdj_D_C, coreAdj_D_D]
        decide
      · intro i ⟨g, j⟩; cases g <;> simp [tauCoreColor]
    rw [hA, hB, hC, hD] at hsum
    omega
  · rintro ⟨g₁, i₁⟩ ⟨g₂, i₂⟩
    cases g₁ <;> cases g₂ <;> simp [tauCoreColor]

private lemma colorNeighborCount_sigma_inr {k : ℕ} (hk : 3 ≤ k) (x : AnchorVertex k) :
    colorNeighborCount (counterexampleGraph k) (sigmaColoring k hk)
      (Sum.inr x) (sigmaColoring k hk (Sum.inr x)) =
      #(Finset.univ.filter fun y : CoreVertex ↦
        x.2.1 < anchorThreshold y.1 x.1 ∧ sigmaColoring k hk (Sum.inl y) = x.1) := by
  rw [colorNeighborCount_def, card_filter_neighborFinset_inr]
  have hanc : #(Finset.univ.filter fun y : AnchorVertex k ↦ x.1 ≠ y.1 ∧ y.1 = x.1) = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro y _ h
    exact h.1 h.2.symm
  simpa using hanc

private lemma colorNeighborCount_tau_inr {k : ℕ} (hk : 3 ≤ k) (x : AnchorVertex k) :
    colorNeighborCount (counterexampleGraph k) (tauColoring k hk)
      (Sum.inr x) (tauColoring k hk (Sum.inr x)) =
      #(Finset.univ.filter fun y : CoreVertex ↦
        x.2.1 < anchorThreshold y.1 x.1 ∧ tauColoring k hk (Sum.inl y) = x.1) := by
  rw [colorNeighborCount_def, card_filter_neighborFinset_inr]
  have hanc : #(Finset.univ.filter fun y : AnchorVertex k ↦ x.1 ≠ y.1 ∧ y.1 = x.1) = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro y _ h
    exact h.1 h.2.symm
  simpa using hanc

/-- The total number of monochromatic edges of `G_k` under `σ` is `24`. -/
theorem monoEdgeCount_sigma {k : ℕ} (hk : 3 ≤ k) :
    monoEdgeCount (counterexampleGraph k) (sigmaColoring k hk) = 24 := by
  have hsum := sum_colorNeighborCount_self_eq_two_mul_monoEdgeCount
    (counterexampleGraph k) (sigmaColoring k hk)
  rw [Fintype.sum_sum_type] at hsum
  have hcore : ∑ x : CoreVertex, colorNeighborCount (counterexampleGraph k)
      (sigmaColoring k hk) (Sum.inl x) (sigmaColoring k hk (Sum.inl x)) = 40 := by
    rw [Fintype.sum_prod_type, sum_coreGroup]
    simp only [colorNeighborCount_sigma_A hk, colorNeighborCount_sigma_B hk,
      colorNeighborCount_sigma_C hk, colorNeighborCount_sigma_D hk,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hanc : ∑ x : AnchorVertex k, colorNeighborCount (counterexampleGraph k)
      (sigmaColoring k hk) (Sum.inr x) (sigmaColoring k hk (Sum.inr x)) = 8 := by
    simp_rw [colorNeighborCount_sigma_inr hk]
    rw [Fintype.sum_prod_type, sum_fin_three hk]
    have h0 : ∑ m : Fin 25, #(Finset.univ.filter fun y : CoreVertex ↦
        m.1 < anchorThreshold y.1 ⟨0, Nat.zero_lt_of_lt hk⟩ ∧
          sigmaColoring k hk (Sum.inl y) = ⟨0, Nat.zero_lt_of_lt hk⟩) = 0 := by
      refine Finset.sum_eq_zero fun m _ ↦ ?_
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      rintro ⟨g, i⟩ _ ⟨hm, hcol⟩
      have hval : (sigmaColoring k hk (Sum.inl (g, i))).1 = 0 := congrArg Fin.val hcol
      cases g <;> simp at hm hval
    have h1 : ∑ m : Fin 25, #(Finset.univ.filter fun y : CoreVertex ↦
        m.1 < anchorThreshold y.1 ⟨1, Nat.lt_of_lt_of_le (by decide : 1 < 3) hk⟩ ∧
          sigmaColoring k hk (Sum.inl y) = ⟨1, Nat.lt_of_lt_of_le (by decide : 1 < 3) hk⟩) = 4 := by
      have hterm : ∀ m : Fin 25, #(Finset.univ.filter fun y : CoreVertex ↦
          m.1 < anchorThreshold y.1 ⟨1, Nat.lt_of_lt_of_le (by decide : 1 < 3) hk⟩ ∧
            sigmaColoring k hk (Sum.inl y) =
              ⟨1, Nat.lt_of_lt_of_le (by decide : 1 < 3) hk⟩) =
          if m.1 < 1 then 4 else 0 := by
        intro m
        have hpred : ∀ y : CoreVertex,
            (m.1 < anchorThreshold y.1 ⟨1, Nat.lt_of_lt_of_le (by decide : 1 < 3) hk⟩ ∧
              sigmaColoring k hk (Sum.inl y) =
                ⟨1, Nat.lt_of_lt_of_le (by decide : 1 < 3) hk⟩) ↔
              (m.1 < 1 ∧ y.1 = .B) := by
          rintro ⟨g, i⟩
          cases g <;> simp
        simp_rw [hpred]
        by_cases hm : m.1 < 1
        · simp only [hm, true_and, ↓reduceIte]
          decide
        · simp [hm]
      simp_rw [hterm, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
      rw [card_fin25_lt 1 (by omega)]
    have h2 : ∑ m : Fin 25, #(Finset.univ.filter fun y : CoreVertex ↦
        m.1 < anchorThreshold y.1 ⟨2, Nat.lt_of_lt_of_le (by decide : 2 < 3) hk⟩ ∧
          sigmaColoring k hk (Sum.inl y) = ⟨2, Nat.lt_of_lt_of_le (by decide : 2 < 3) hk⟩) = 4 := by
      have hterm : ∀ m : Fin 25, #(Finset.univ.filter fun y : CoreVertex ↦
          m.1 < anchorThreshold y.1 ⟨2, Nat.lt_of_lt_of_le (by decide : 2 < 3) hk⟩ ∧
            sigmaColoring k hk (Sum.inl y) =
              ⟨2, Nat.lt_of_lt_of_le (by decide : 2 < 3) hk⟩) =
          if m.1 < 1 then 4 else 0 := by
        intro m
        have hpred : ∀ y : CoreVertex,
            (m.1 < anchorThreshold y.1 ⟨2, Nat.lt_of_lt_of_le (by decide : 2 < 3) hk⟩ ∧
              sigmaColoring k hk (Sum.inl y) =
                ⟨2, Nat.lt_of_lt_of_le (by decide : 2 < 3) hk⟩) ↔
              (m.1 < 1 ∧ y.1 = .C) := by
          rintro ⟨g, i⟩
          cases g <;> simp
        simp_rw [hpred]
        by_cases hm : m.1 < 1
        · simp only [hm, true_and, ↓reduceIte]
          decide
        · simp [hm]
      simp_rw [hterm, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
      rw [card_fin25_lt 1 (by omega)]
    have hrest : ∑ j ∈ (Finset.univ : Finset (Fin k)).filter (fun j ↦ 3 ≤ j.1),
        ∑ m : Fin 25, #(Finset.univ.filter fun y : CoreVertex ↦
          m.1 < anchorThreshold y.1 j ∧ sigmaColoring k hk (Sum.inl y) = j) = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ Finset.sum_eq_zero fun m _ ↦ ?_
      have hj3 : 3 ≤ j.1 := (Finset.mem_filter.mp hj).2
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      rintro ⟨g, i⟩ _ ⟨_, hcol⟩
      have hval : (sigmaColoring k hk (Sum.inl (g, i))).1 = j.1 := congrArg Fin.val hcol
      cases g <;> simp at hval <;> omega
    rw [h0, h1, h2, hrest]
  rw [hcore, hanc] at hsum
  omega

/-- The total number of monochromatic edges of `G_k` under `τ` is `24`. -/
theorem monoEdgeCount_tau {k : ℕ} (hk : 3 ≤ k) :
    monoEdgeCount (counterexampleGraph k) (tauColoring k hk) = 24 := by
  have hsum := sum_colorNeighborCount_self_eq_two_mul_monoEdgeCount
    (counterexampleGraph k) (tauColoring k hk)
  rw [Fintype.sum_sum_type] at hsum
  have hcore : ∑ x : CoreVertex, colorNeighborCount (counterexampleGraph k)
      (tauColoring k hk) (Sum.inl x) (tauColoring k hk (Sum.inl x)) = 24 := by
    rw [Fintype.sum_prod_type, sum_coreGroup]
    simp only [colorNeighborCount_tau_A hk, colorNeighborCount_tau_B hk,
      colorNeighborCount_tau_C hk, colorNeighborCount_tau_D hk,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hanc : ∑ x : AnchorVertex k, colorNeighborCount (counterexampleGraph k)
      (tauColoring k hk) (Sum.inr x) (tauColoring k hk (Sum.inr x)) = 24 := by
    simp_rw [colorNeighborCount_tau_inr hk]
    rw [Fintype.sum_prod_type, sum_fin_three hk]
    have h0 : ∑ m : Fin 25, #(Finset.univ.filter fun y : CoreVertex ↦
        m.1 < anchorThreshold y.1 ⟨0, Nat.zero_lt_of_lt hk⟩ ∧
          tauColoring k hk (Sum.inl y) = ⟨0, Nat.zero_lt_of_lt hk⟩) = 0 := by
      refine Finset.sum_eq_zero fun m _ ↦ ?_
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      rintro ⟨g, i⟩ _ ⟨hm, hcol⟩
      have hval : (tauColoring k hk (Sum.inl (g, i))).1 = 0 := congrArg Fin.val hcol
      cases g <;> simp at hm hval
    have h1 : ∑ m : Fin 25, #(Finset.univ.filter fun y : CoreVertex ↦
        m.1 < anchorThreshold y.1 ⟨1, Nat.lt_of_lt_of_le (by decide : 1 < 3) hk⟩ ∧
          tauColoring k hk (Sum.inl y) = ⟨1, Nat.lt_of_lt_of_le (by decide : 1 < 3) hk⟩) = 12 := by
      have hterm : ∀ m : Fin 25, #(Finset.univ.filter fun y : CoreVertex ↦
          m.1 < anchorThreshold y.1 ⟨1, Nat.lt_of_lt_of_le (by decide : 1 < 3) hk⟩ ∧
            tauColoring k hk (Sum.inl y) =
              ⟨1, Nat.lt_of_lt_of_le (by decide : 1 < 3) hk⟩) =
          if m.1 < 3 then 4 else 0 := by
        intro m
        have hpred : ∀ y : CoreVertex,
            (m.1 < anchorThreshold y.1 ⟨1, Nat.lt_of_lt_of_le (by decide : 1 < 3) hk⟩ ∧
              tauColoring k hk (Sum.inl y) =
                ⟨1, Nat.lt_of_lt_of_le (by decide : 1 < 3) hk⟩) ↔
              (m.1 < 3 ∧ y.1 = .D) := by
          rintro ⟨g, i⟩
          cases g <;> simp
        simp_rw [hpred]
        by_cases hm : m.1 < 3
        · simp only [hm, true_and, ↓reduceIte]
          decide
        · simp [hm]
      simp_rw [hterm, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
      rw [card_fin25_lt 3 (by omega)]
    have h2 : ∑ m : Fin 25, #(Finset.univ.filter fun y : CoreVertex ↦
        m.1 < anchorThreshold y.1 ⟨2, Nat.lt_of_lt_of_le (by decide : 2 < 3) hk⟩ ∧
          tauColoring k hk (Sum.inl y) = ⟨2, Nat.lt_of_lt_of_le (by decide : 2 < 3) hk⟩) = 12 := by
      have hterm : ∀ m : Fin 25, #(Finset.univ.filter fun y : CoreVertex ↦
          m.1 < anchorThreshold y.1 ⟨2, Nat.lt_of_lt_of_le (by decide : 2 < 3) hk⟩ ∧
            tauColoring k hk (Sum.inl y) =
              ⟨2, Nat.lt_of_lt_of_le (by decide : 2 < 3) hk⟩) =
          if m.1 < 3 then 4 else 0 := by
        intro m
        have hpred : ∀ y : CoreVertex,
            (m.1 < anchorThreshold y.1 ⟨2, Nat.lt_of_lt_of_le (by decide : 2 < 3) hk⟩ ∧
              tauColoring k hk (Sum.inl y) =
                ⟨2, Nat.lt_of_lt_of_le (by decide : 2 < 3) hk⟩) ↔
              (m.1 < 3 ∧ y.1 = .A) := by
          rintro ⟨g, i⟩
          cases g <;> simp
        simp_rw [hpred]
        by_cases hm : m.1 < 3
        · simp only [hm, true_and, ↓reduceIte]
          decide
        · simp [hm]
      simp_rw [hterm, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
      rw [card_fin25_lt 3 (by omega)]
    have hrest : ∑ j ∈ (Finset.univ : Finset (Fin k)).filter (fun j ↦ 3 ≤ j.1),
        ∑ m : Fin 25, #(Finset.univ.filter fun y : CoreVertex ↦
          m.1 < anchorThreshold y.1 j ∧ tauColoring k hk (Sum.inl y) = j) = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ Finset.sum_eq_zero fun m _ ↦ ?_
      have hj3 : 3 ≤ j.1 := (Finset.mem_filter.mp hj).2
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      rintro ⟨g, i⟩ _ ⟨_, hcol⟩
      have hval : (tauColoring k hk (Sum.inl (g, i))).1 = j.1 := congrArg Fin.val hcol
      cases g <;> simp at hval <;> omega
    rw [h0, h1, h2, hrest]
  rw [hcore, hanc] at hsum
  omega

/-- The colorings `σ` and `τ` achieve the same cut value on `G_k`. -/
theorem cutValue_sigma_eq_tau {k : ℕ} (hk : 3 ≤ k) :
    cutValue (counterexampleGraph k) (sigmaColoring k hk) =
      cutValue (counterexampleGraph k) (tauColoring k hk) := by
  rw [cutValue_eq_sub, cutValue_eq_sub, monoEdgeCount_sigma hk, monoEdgeCount_tau hk]

end UtilitiesAndConflicts

end Papers.arxiv_2610_04948
