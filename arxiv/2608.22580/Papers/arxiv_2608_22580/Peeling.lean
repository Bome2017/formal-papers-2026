module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmed Alkhozaae, Julio D. Rossi, Aelson
   Sobral, José Miguel Urbano, "The Monge--Ampère equation on graphs", arXiv:2608.22580,
   https://arxiv.org/abs/2608.22580. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Data.Fin.Tuple.Sort
public import Papers.arxiv_2608_22580.Homogeneous

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# 1-Degenerate Graphs, Peeling Barriers, Forest Characterization, and Woven Forests

This module formalizes Subsection 3.4 (Theorems 3.10 and Lemma 3.11) and Section 4 (Definitions 4.1
and 4.2, Remark 4.3, and the nearest-neighbor woven forest construction) of Alkhozaae, Rossi,
Sobral, and Urbano, *The Monge--Ampère equation on graphs* (`arXiv:2608.22580`).

## Main declarations

- `Papers.arxiv_2608_22580.peelingRemaining`, `Papers.arxiv_2608_22580.peelingLayer`, and
  `Papers.arxiv_2608_22580.peelingBarrier`: the iterative degree-1 peeling decomposition
  $S_0 = \mathcal{U}$, $A_k = \{x \in S_k : |\mathcal{N}_x \cap S_k| \le 1\}$,
  $S_{k+1} = S_k \setminus A_k$, and explicit barrier $b(x) = 2^{m+2} - 2^{m+1-k}$.
- `exists_barrier_iff_pluckingCondition`: Theorem 3.10, proving that a barrier solving
  `\eqref{eq:system}` exists
  if and only if the plucking condition `\eqref{eq:plucking-condition}` holds.
- `Papers.arxiv_2608_22580.existsUnique_mongeAmpere_solution_of_pluckingCondition`: existence
  and uniqueness of strictly graph-convex solutions to `\eqref{eq:M-A}` on 1-degenerate graphs.
- `pluckingCondition_iff_isAcyclic_induce`: Lemma 3.11, equivalence between
  `\eqref{eq:plucking-condition}` and
  acyclicity of the induced subgraph on $\mathcal{X} \setminus \mathcal{O}$.
- `Papers.arxiv_2608_22580.maxDegreeOn` and `Papers.arxiv_2608_22580.degreeDeficiency`:
  Definition 4.1 ($\Delta(\mathcal{F})$ and $\mathrm{def}_{\mathcal{F}}(x)$).
- `Papers.arxiv_2608_22580.IsWovenGraph` and `Papers.arxiv_2608_22580.IsWovenForest`:
  Definition 4.2 ($\mathcal{O}$-woven graphs and $\mathcal{O}$-woven forests).
- `Papers.arxiv_2608_22580.IsWovenForest.pluckingCondition` and
  `Papers.arxiv_2608_22580.IsWovenGraph.neighborFinset_card_eq_maxDegree`: Remark 4.3.
- `Papers.arxiv_2608_22580.euclideanWovenGraph`: nearest-neighbor Euclidean construction of an
  $\mathcal{O}$-woven graph/forest.

## Source correspondence

- Subsection 3.4: Theorem `\label{thm:plucking-condition}` (`\eqref{eq:system}`,
  `\eqref{eq:plucking-condition}`) and Lemma `\label{lem:plucking-forest}`.
- Section 4: Definition 4.1, Definition 4.2, Remark 4.3, and the Euclidean nearest-neighbor
  construction.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_22580

section PeelingDecomposition

variable {V : Type*}

/-- The finite set $\mathcal{U} = \mathcal{X} \setminus \mathcal{O}$ of unlabeled vertices. -/
noncomputable def unlabeledFinset [Fintype V] (O : Set V) : Finset V := by
  classical
  exact Finset.univ.filter (fun x ↦ x ∉ O)

@[simp]
theorem mem_unlabeledFinset [Fintype V] {O : Set V} {x : V} :
    x ∈ unlabeledFinset O ↔ x ∉ O := by
  unfold unlabeledFinset
  simp

/-- One peeling step $S \mapsto \{x \in S : 2 \le |\mathcal{N}_x \cap S|\}$. -/
def peelingStep [DecidableEq V] (G : SimpleGraph V)
    [∀ y, Fintype (G.neighborSet y)] (S : Finset V) : Finset V :=
  S.filter (fun x ↦ 2 ≤ (G.neighborFinset x ∩ S).card)

/-- The $k$-th remaining vertex set $S_k$ in the peeling sequence starting at
$S_0 = \mathcal{U}$. -/
noncomputable def peelingRemaining [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [∀ y, Fintype (G.neighborSet y)] (O : Set V) : ℕ → Finset V
  | 0 => unlabeledFinset O
  | k + 1 => peelingStep G (peelingRemaining G O k)

/-- The $k$-th peeled layer $A_k = \{x \in S_k : |\mathcal{N}_x \cap S_k| \le 1\}$. -/
noncomputable def peelingLayer [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [∀ y, Fintype (G.neighborSet y)] (O : Set V) (k : ℕ) : Finset V :=
  (peelingRemaining G O k).filter (fun x ↦ (G.neighborFinset x ∩ peelingRemaining G O k).card ≤ 1)

theorem peelingRemaining_succ_subset [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [∀ y, Fintype (G.neighborSet y)] (O : Set V) (k : ℕ) :
    peelingRemaining G O (k + 1) ⊆ peelingRemaining G O k :=
  Finset.filter_subset _ _

theorem peelingRemaining_subset_of_le [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [∀ y, Fintype (G.neighborSet y)] (O : Set V) {j k : ℕ} (hjk : j ≤ k) :
    peelingRemaining G O k ⊆ peelingRemaining G O j := by
  induction hjk with
  | refl => exact Finset.Subset.refl _
  | step _ ih => exact (peelingRemaining_succ_subset G O _).trans ih

theorem peelingRemaining_subset_unlabeled [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [∀ y, Fintype (G.neighborSet y)] (O : Set V) (k : ℕ) :
    peelingRemaining G O k ⊆ unlabeledFinset O :=
  peelingRemaining_subset_of_le G O (Nat.zero_le k)

theorem mem_peelingLayer_iff [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [∀ y, Fintype (G.neighborSet y)] (O : Set V) (k : ℕ) (x : V) :
    x ∈ peelingLayer G O k ↔
      x ∈ peelingRemaining G O k ∧ x ∉ peelingRemaining G O (k + 1) := by
  by_cases hxS : x ∈ peelingRemaining G O k
  · simp [peelingLayer, peelingRemaining, peelingStep, hxS]
  · simp [peelingLayer, peelingRemaining, peelingStep, hxS]

theorem peelingRemaining_succ_card_lt [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [∀ y, Fintype (G.neighborSet y)] (O : Set V)
    (hpluck : PluckingCondition G O) (k : ℕ)
    (hne : (peelingRemaining G O k).Nonempty) :
    (peelingRemaining G O (k + 1)).card < (peelingRemaining G O k).card := by
  have hsubO : ∀ x ∈ peelingRemaining G O k, x ∉ O := fun x hx ↦
    mem_unlabeledFinset.mp (peelingRemaining_subset_unlabeled G O k hx)
  obtain ⟨x₀, hx₀_mem, hx₀_deg⟩ := hpluck (peelingRemaining G O k) hne hsubO
  refine Finset.card_lt_card ⟨peelingRemaining_succ_subset G O k, ?_⟩
  intro hsub
  have hx₀_succ := hsub hx₀_mem
  simp only [peelingRemaining, peelingStep, Finset.mem_filter] at hx₀_succ
  omega

theorem peelingRemaining_card_add_le [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [∀ y, Fintype (G.neighborSet y)] (O : Set V)
    (hpluck : PluckingCondition G O) (k : ℕ)
    (hne : (peelingRemaining G O k).Nonempty) :
    (peelingRemaining G O k).card + k ≤ (unlabeledFinset O).card := by
  induction k with
  | zero => simp [peelingRemaining]
  | succ k ih =>
    have hne_k : (peelingRemaining G O k).Nonempty :=
      hne.mono (peelingRemaining_succ_subset G O k)
    have hlt := peelingRemaining_succ_card_lt G O hpluck k hne_k
    have ihk := ih hne_k
    omega

/-- After $m = |\mathcal{U}|$ peeling steps under `PluckingCondition`, $S_m = \emptyset$. -/
theorem peelingRemaining_card_eq_empty [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [∀ y, Fintype (G.neighborSet y)] (O : Set V)
    (hpluck : PluckingCondition G O) :
    peelingRemaining G O (unlabeledFinset O).card = ∅ := by
  by_contra! hne
  have hle := peelingRemaining_card_add_le G O hpluck (unlabeledFinset O).card hne
  have hpos : 0 < (peelingRemaining G O (unlabeledFinset O).card).card := Finset.card_pos.mpr hne
  omega

theorem exists_notMem_peelingRemaining_succ [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [∀ y, Fintype (G.neighborSet y)] (O : Set V)
    (hpluck : PluckingCondition G O) (x : V) :
    ∃ k : ℕ, x ∉ peelingRemaining G O (k + 1) := by
  refine ⟨(unlabeledFinset O).card, ?_⟩
  intro hx
  have hmem := peelingRemaining_succ_subset G O (unlabeledFinset O).card hx
  rw [peelingRemaining_card_eq_empty G O hpluck] at hmem
  exact Finset.notMem_empty x hmem

/-- The unique layer index $k \ge 0$ at which $x \in \mathcal{U}$ belongs to $A_k$. -/
noncomputable def peelingLayerIndex [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [∀ y, Fintype (G.neighborSet y)] (O : Set V)
    (hpluck : PluckingCondition G O) (x : V) : ℕ := by
  classical
  exact Nat.find (exists_notMem_peelingRemaining_succ G O hpluck x)

theorem peelingLayerIndex_lt_card [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [∀ y, Fintype (G.neighborSet y)] (O : Set V)
    (hpluck : PluckingCondition G O) {x : V} (hx : x ∈ unlabeledFinset O) :
    peelingLayerIndex G O hpluck x < (unlabeledFinset O).card := by
  classical
  have hpos : 0 < (unlabeledFinset O).card := Finset.card_pos.mpr ⟨x, hx⟩
  by_contra! hge
  have hlt : (unlabeledFinset O).card - 1 < peelingLayerIndex G O hpluck x := by omega
  have hmem := Nat.find_min (exists_notMem_peelingRemaining_succ G O hpluck x) hlt
  push Not at hmem
  have hidx : (unlabeledFinset O).card - 1 + 1 = (unlabeledFinset O).card := by omega
  rw [hidx, peelingRemaining_card_eq_empty G O hpluck] at hmem
  exact Finset.notMem_empty x hmem

theorem mem_peelingLayer_peelingLayerIndex [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [∀ y, Fintype (G.neighborSet y)] (O : Set V)
    (hpluck : PluckingCondition G O) {x : V} (hx : x ∈ unlabeledFinset O) :
    x ∈ peelingLayer G O (peelingLayerIndex G O hpluck x) := by
  classical
  rw [mem_peelingLayer_iff]
  refine ⟨?_, Nat.find_spec (exists_notMem_peelingRemaining_succ G O hpluck x)⟩
  cases hk : peelingLayerIndex G O hpluck x with
  | zero => simpa [peelingRemaining] using hx
  | succ j =>
    have hlt : j < peelingLayerIndex G O hpluck x := by omega
    have hmem := Nat.find_min (exists_notMem_peelingRemaining_succ G O hpluck x) hlt
    push Not at hmem
    exact hmem

theorem peelingLayerIndex_le_of_notMem [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [∀ y, Fintype (G.neighborSet y)] (O : Set V)
    (hpluck : PluckingCondition G O) {x : V} {k : ℕ}
    (hnot : x ∉ peelingRemaining G O (k + 1)) :
    peelingLayerIndex G O hpluck x ≤ k := by
  classical
  exact Nat.find_min' (exists_notMem_peelingRemaining_succ G O hpluck x) hnot

/-- Layer barrier value $B_k = 2^{m+2} - 2^{m+1-k}$ used in Theorem 3.10. -/
noncomputable def layerWeight (m k : ℕ) : ℝ :=
  (2 : ℝ) ^ (m + 2) - (2 : ℝ) ^ (m + 1 - k)

theorem layerWeight_mono {m j k : ℕ} (hjk : j ≤ k) :
    layerWeight m j ≤ layerWeight m k := by
  unfold layerWeight
  have hexp : m + 1 - k ≤ m + 1 - j := by omega
  have hpow : (2 : ℝ) ^ (m + 1 - k) ≤ (2 : ℝ) ^ (m + 1 - j) :=
    pow_le_pow_right₀ (by norm_num) hexp
  linarith

theorem layerWeight_nonneg {m k : ℕ} : 0 ≤ layerWeight m k := by
  unfold layerWeight
  have hpow : (2 : ℝ) ^ (m + 1 - k) ≤ (2 : ℝ) ^ (m + 2) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  linarith

theorem one_le_layerWeight_of_lt {m k : ℕ} (hk : k < m) : 1 ≤ layerWeight m k := by
  unfold layerWeight
  have hpow : (2 : ℝ) ^ (m + 1 - k) ≤ (2 : ℝ) ^ (m + 1) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have h2m : (1 : ℝ) ≤ (2 : ℝ) ^ (m + 1) := one_le_pow₀ (by norm_num)
  have hsplit : (2 : ℝ) ^ (m + 2) = 2 * (2 : ℝ) ^ (m + 1) := by
    rw [show m + 2 = (m + 1) + 1 by omega, pow_succ']
  linarith

theorem layerWeight_zero_eq (m : ℕ) :
    (layerWeight m m + 0) / 2 + 1 = layerWeight m 0 := by
  unfold layerWeight
  have hm1 : m + 1 - m = 1 := by omega
  have hm0 : m + 1 - 0 = m + 1 := by omega
  have hsplit : (2 : ℝ) ^ (m + 2) = 2 * (2 : ℝ) ^ (m + 1) := by
    rw [show m + 2 = (m + 1) + 1 by omega, pow_succ']
  rw [hm1, hm0, pow_one, hsplit]
  ring

theorem layerWeight_succ_eq {m k : ℕ} (hk1 : 1 ≤ k) (hkm : k < m) :
    (layerWeight m m + layerWeight m (k - 1)) / 2 + 1 = layerWeight m k := by
  unfold layerWeight
  have hm1 : m + 1 - m = 1 := by omega
  have hpow_step : (2 : ℝ) ^ (m + 1 - (k - 1)) = 2 * (2 : ℝ) ^ (m + 1 - k) := by
    rw [show m + 1 - (k - 1) = (m + 1 - k) + 1 by omega, pow_succ']
  rw [hm1, pow_one, hpow_step]
  ring

/-- The explicit peeling barrier $b : \mathcal{X} \to \mathbb{R}$ vanishing on $\mathcal{O}$
and taking value $B_k$ on each peeling layer $A_k$. -/
noncomputable def peelingBarrier [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [∀ y, Fintype (G.neighborSet y)] (O : Set V)
    (hpluck : PluckingCondition G O) (x : V) : ℝ := by
  classical
  exact if hx : x ∈ unlabeledFinset O then
    layerWeight (unlabeledFinset O).card (peelingLayerIndex G O hpluck x)
  else 0

theorem peelingBarrier_eq_zero_of_mem [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [∀ y, Fintype (G.neighborSet y)] (O : Set V)
    (hpluck : PluckingCondition G O) {x : V} (hx : x ∈ O) :
    peelingBarrier G O hpluck x = 0 := by
  unfold peelingBarrier
  have hnot : x ∉ unlabeledFinset O := by simp [hx]
  simp only [hnot, ↓reduceDIte]

theorem one_le_peelingBarrier_of_notMem [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [∀ y, Fintype (G.neighborSet y)] (O : Set V)
    (hpluck : PluckingCondition G O) {x : V} (hx : x ∉ O) :
    1 ≤ peelingBarrier G O hpluck x := by
  unfold peelingBarrier
  have hmem : x ∈ unlabeledFinset O := mem_unlabeledFinset.mpr hx
  simp only [hmem, ↓reduceDIte]
  exact one_le_layerWeight_of_lt (peelingLayerIndex_lt_card G O hpluck hmem)

theorem peelingBarrier_le_top [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [∀ y, Fintype (G.neighborSet y)] (O : Set V)
    (hpluck : PluckingCondition G O) (y : V) :
    peelingBarrier G O hpluck y ≤
      layerWeight (unlabeledFinset O).card (unlabeledFinset O).card := by
  unfold peelingBarrier
  split_ifs with hy
  · exact layerWeight_mono (peelingLayerIndex_lt_card G O hpluck hy).le
  · exact layerWeight_nonneg

theorem peelingBarrier_le_prev_of_notMem_remaining [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [∀ y, Fintype (G.neighborSet y)] (O : Set V)
    (hpluck : PluckingCondition G O) {k : ℕ} {y : V}
    (hy : y ∉ peelingRemaining G O k) :
    peelingBarrier G O hpluck y ≤
      if k = 0 then 0 else layerWeight (unlabeledFinset O).card (k - 1) := by
  unfold peelingBarrier
  by_cases hyU : y ∈ unlabeledFinset O
  · simp only [hyU, ↓reduceDIte]
    have hk_ne : k ≠ 0 := by
      rintro rfl
      exact hy hyU
    simp only [hk_ne, ↓reduceIte]
    have hidx_le : peelingLayerIndex G O hpluck y ≤ k - 1 := by
      refine peelingLayerIndex_le_of_notMem G O hpluck ?_
      have hidx : k - 1 + 1 = k := by omega
      rwa [hidx]
    exact layerWeight_mono hidx_le
  · simp only [hyU, ↓reduceDIte]
    split_ifs
    · exact le_rfl
    · exact layerWeight_nonneg

theorem peelingBarrier_pairAvgMax_add_one_le [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [∀ y, Fintype (G.neighborSet y)] (O : Set V)
    (hpluck : PluckingCondition G O) {x : V} (hx : x ∉ O)
    (hdeg : 2 ≤ (G.neighborFinset x).card) :
    pairAvgMax (peelingBarrier G O hpluck) (G.neighborFinset x) hdeg + 1 ≤
      peelingBarrier G O hpluck x := by
  have hxU : x ∈ unlabeledFinset O := mem_unlabeledFinset.mpr hx
  set m : ℕ := (unlabeledFinset O).card
  set k : ℕ := peelingLayerIndex G O hpluck x
  have hkm : k < m := peelingLayerIndex_lt_card G O hpluck hxU
  have hx_layer : x ∈ peelingLayer G O k := mem_peelingLayer_peelingLayerIndex G O hpluck hxU
  have hx_deg_le1 : (G.neighborFinset x ∩ peelingRemaining G O k).card ≤ 1 :=
    (Finset.mem_filter.mp hx_layer).2
  have hx_val : peelingBarrier G O hpluck x = layerWeight m k := by
    unfold peelingBarrier
    simp only [hxU, ↓reduceDIte]
    rfl
  rw [hx_val, ← le_sub_iff_add_le]
  refine pairAvgMax_le hdeg fun y₁ hy₁ y₂ hy₂ hy₁₂ ↦ ?_
  have hnot_both : y₁ ∉ peelingRemaining G O k ∨ y₂ ∉ peelingRemaining G O k := by
    by_contra! hboth
    have hsub : ({y₁, y₂} : Finset V) ⊆ G.neighborFinset x ∩ peelingRemaining G O k := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact Finset.mem_inter.mpr ⟨hy₁, hboth.1⟩
      · exact Finset.mem_inter.mpr ⟨hy₂, hboth.2⟩
    have hcard2 : 2 ≤ (G.neighborFinset x ∩ peelingRemaining G O k).card := by
      calc
        2 = ({y₁, y₂} : Finset V).card := (Finset.card_pair hy₁₂).symm
        _ ≤ (G.neighborFinset x ∩ peelingRemaining G O k).card := Finset.card_le_card hsub
    omega
  have hbound :
      (peelingBarrier G O hpluck y₁ + peelingBarrier G O hpluck y₂) / 2 + 1 ≤
        layerWeight m k := by
    rcases hnot_both with hy₁_out | hy₂_out
    · have h1 := peelingBarrier_le_prev_of_notMem_remaining G O hpluck hy₁_out
      have h2 := peelingBarrier_le_top G O hpluck y₂
      by_cases hk0 : k = 0
      · rw [hk0] at h1 ⊢
        simp only [↓reduceIte] at h1
        have hstep := layerWeight_zero_eq m
        linarith
      · simp only [hk0, ↓reduceIte] at h1
        have hstep := layerWeight_succ_eq (by omega : 1 ≤ k) hkm
        linarith
    · have h1 := peelingBarrier_le_top G O hpluck y₁
      have h2 := peelingBarrier_le_prev_of_notMem_remaining G O hpluck hy₂_out
      by_cases hk0 : k = 0
      · rw [hk0] at h2 ⊢
        simp only [↓reduceIte] at h2
        have hstep := layerWeight_zero_eq m
        linarith
      · simp only [hk0, ↓reduceIte] at h2
        have hstep := layerWeight_succ_eq (by omega : 1 ≤ k) hkm
        linarith
  linarith

/-- Theorem 3.10: on a finite simple graph where every
vertex in $\mathcal{X} \setminus \mathcal{O}$ has at least two neighbors, there exists a
barrier $b : \mathcal{X} \to \mathbb{R}$ solving `\eqref{eq:system}` if and only if the
plucking condition `\eqref{eq:plucking-condition}` holds. -/
theorem exists_barrier_iff_pluckingCondition [Finite V] [DecidableEq V] (G : SimpleGraph V)
    [∀ y, Fintype (G.neighborSet y)] (O : Set V)
    (hdeg2 : ∀ x ∉ O, 2 ≤ (G.neighborFinset x).card) :
    (∃ b : V → ℝ,
      (∀ x (hx : x ∉ O), pairAvgMax b (G.neighborFinset x) (hdeg2 x hx) + 1 ≤ b x) ∧
      (∀ x ∈ O, 0 ≤ b x)) ↔
    PluckingCondition G O := by
  let _ := Fintype.ofFinite V
  constructor
  · rintro ⟨b, hb_int, _⟩ S hSne hSO
    obtain ⟨x₀, hx₀_mem, hx₀_min⟩ := Finset.exists_mem_eq_inf' hSne b
    have hx₀_O : x₀ ∉ O := hSO x₀ hx₀_mem
    refine ⟨x₀, hx₀_mem, ?_⟩
    by_contra! hge2
    obtain ⟨z₁, hz₁, z₂, hz₂, hz₁₂⟩ := Finset.one_lt_card.mp hge2
    rw [Finset.mem_inter] at hz₁ hz₂
    have hbz₁ : b x₀ ≤ b z₁ := by
      have := Finset.inf'_le b hz₁.2
      linarith
    have hbz₂ : b x₀ ≤ b z₂ := by
      have := Finset.inf'_le b hz₂.2
      linarith
    have hle_max : (b z₁ + b z₂) / 2 ≤ pairAvgMax b (G.neighborFinset x₀) (hdeg2 x₀ hx₀_O) :=
      le_pairAvgMax (hdeg2 x₀ hx₀_O) hz₁.1 hz₂.1 hz₁₂
    linarith [hb_int x₀ hx₀_O]
  · intro hpluck
    refine ⟨peelingBarrier G O hpluck, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · exact peelingBarrier_pairAvgMax_add_one_le G O hpluck hx (hdeg2 x hx)
    · exact (peelingBarrier_eq_zero_of_mem G O hpluck hx).ge

/-- Combined existence and uniqueness theorem (Theorems 3.7 and 3.10 + Remark 3.8):
under `PluckingCondition G O` and uniform even interior degree $2d$ ($d \ge 1$), for any
$f > 0$ on $\mathcal{X} \setminus \mathcal{O}$ and boundary datum $g$ on $\mathcal{O}$,
there exists a unique strictly graph-convex solution to the inhomogeneous graph Monge–Ampère
Dirichlet problem `\eqref{eq:M-A}`. -/
theorem existsUnique_mongeAmpere_solution_of_pluckingCondition [Finite V] [DecidableEq V]
    (G : SimpleGraph V) [∀ y, Fintype (G.neighborSet y)] (O : Set V)
    {d : ℕ} (hd : 1 ≤ d) (hdeg : ∀ x ∉ O, (G.neighborFinset x).card = 2 * d)
    (f : V → ℝ) (hf : ∀ x ∉ O, 0 < f x) (g : O → ℝ)
    (hpluck : PluckingCondition G O) :
    ∃! u : V → ℝ,
      IsStrictlyGraphConvexOn G Oᶜ u ∧
      (∀ x (hx : x ∉ O), graphMongeAmpere G d x (hdeg x hx) u = f x) ∧
      (∀ x (hx : x ∈ O), u x = g ⟨x, hx⟩) := by
  let _ := Fintype.ofFinite V
  classical
  have hdeg2 : ∀ x ∉ O, 2 ≤ (G.neighborFinset x).card := fun x hx ↦ by
    have := hdeg x hx; omega
  let UFin : Finset V := unlabeledFinset O
  let OFin : Finset V := Finset.univ.filter (· ∈ O)
  let lam : ℝ := if hU : UFin.Nonempty then UFin.sup' hU (fun x ↦ f x ^ ((1 : ℝ) / d)) else 0
  have hlam_nonneg : 0 ≤ lam := by
    dsimp [lam]
    split_ifs with hU
    · obtain ⟨x₀, hx₀⟩ := hU
      exact (Real.rpow_nonneg (hf x₀ (mem_unlabeledFinset.mp hx₀)).le _).trans
        (Finset.le_sup' (fun x ↦ f x ^ ((1 : ℝ) / d)) hx₀)
    · exact le_rfl
  have hlam_ge : ∀ x ∉ O, f x ^ ((1 : ℝ) / d) ≤ lam := by
    intro x hx
    have hxU : x ∈ UFin := mem_unlabeledFinset.mpr hx
    have hneU : UFin.Nonempty := ⟨x, hxU⟩
    dsimp [lam]
    simp only [hneU, ↓reduceDIte]
    exact Finset.le_sup' (fun y ↦ f y ^ ((1 : ℝ) / d)) hxU
  let gAbs : V → ℝ := fun x ↦ if hx : x ∈ O then |g ⟨x, hx⟩| else 0
  let M : ℝ := if hO : OFin.Nonempty then OFin.sup' hO gAbs else 0
  have hM_ge : ∀ x (hx : x ∈ O), |g ⟨x, hx⟩| ≤ M := by
    intro x hx
    have hxO : x ∈ OFin := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩
    have hneO : OFin.Nonempty := ⟨x, hxO⟩
    dsimp [M]
    simp only [hneO, ↓reduceDIte]
    have hle := Finset.le_sup' gAbs hxO
    dsimp [gAbs] at hle
    simp only [hx, ↓reduceDIte] at hle
    exact hle
  let b := peelingBarrier G O hpluck
  have hb_int : ∀ x (hx : x ∉ O), orderStatAvg G d hd x (hdeg x hx).ge b + 1 ≤ b x := by
    intro x hx
    rw [orderStatAvg_top_eq_pairAvgMax G hd x (hdeg x hx) b]
    exact peelingBarrier_pairAvgMax_add_one_le G O hpluck hx (hdeg2 x hx)
  have hb_bdry : ∀ x ∈ O, 0 ≤ b x := fun x hx ↦
    (peelingBarrier_eq_zero_of_mem G O hpluck hx).ge
  obtain ⟨hw₁_int, hw₁_bdry⟩ :=
    extremal_subsolution_of_barrier G O hd hdeg f g hb_int hb_bdry hlam_nonneg hlam_ge hM_ge
  have hne : (subsolutionsMA G O hdeg f g).Nonempty :=
    ⟨_, mem_subsolutionsMA_of_extremal_sub G O hd hdeg f (fun x hx ↦ (hf x hx).le) g
      hw₁_int hw₁_bdry⟩
  have hbdd : ∀ x : V, ∃ C : ℝ, ∀ v ∈ subsolutionsMA G O hdeg f g, v x ≤ C := by
    refine fun x ↦ ⟨M, fun v hv ↦ ?_⟩
    refine le_const_of_mem_subsolutionsMA G O hd hdeg f hf g (fun y hy ↦ ?_) hv x
    exact (le_abs_self _).trans (hM_ge y hy)
  obtain ⟨hu_int, hu_bdry, _⟩ :=
    perron_sup_is_unique_bellman_solution G O hd hdeg f hf g hne hbdd
  set u := perronSup (subsolutionsMA G O hdeg f g)
  obtain ⟨hu_conv, hu_ma⟩ :=
    (bellmanOp_fixed_iff_isStrictlyGraphConvexOn_and_graphMongeAmpere_eq
      G O hd hdeg f hf u).mp hu_int
  refine ⟨u, ⟨hu_conv, hu_ma, hu_bdry⟩, ?_⟩
  rintro v ⟨hv_conv, hv_ma, hv_bdry⟩
  exact unique_strictlyGraphConvex_mongeAmpere_solution G O hd hdeg f hf g
    hv_conv hv_ma hv_bdry hu_conv hu_ma hu_bdry

end PeelingDecomposition

section ForestCharacterization

variable {V : Type*}

private lemma walk_isCycle_two_neighbors_in_support {H : SimpleGraph V}
    {v : V} {c : H.Walk v v} (hc : c.IsCycle) {w : V} (hw : w ∈ c.support) :
    ∃ y₁ ∈ c.support, ∃ y₂ ∈ c.support, y₁ ≠ y₂ ∧ H.Adj w y₁ ∧ H.Adj w y₂ := by
  classical
  let c' : H.Walk w w := c.rotate w hw
  have hc' : c'.IsCycle := hc.rotate hw
  have hrot : c'.support.tail.Perm c.support.tail := (SimpleGraph.Walk.support_rotate c w hw).perm
  have hmem_c : ∀ z ∈ c'.support, z ∈ c.support := by
    intro z hz
    cases hwalk : c' with
    | nil => exact absurd hwalk hc'.ne_nil
    | cons hadj' p' =>
      rw [hwalk, SimpleGraph.Walk.support_cons, List.mem_cons] at hz
      rcases hz with rfl | hztail
      · exact hw
      · refine List.mem_of_mem_tail (hrot.mem_iff.mp ?_)
        rw [hwalk, SimpleGraph.Walk.support_cons]
        exact hztail
  refine ⟨c'.snd, hmem_c _ (SimpleGraph.Walk.getVert_mem_support c' 1),
    c'.penultimate, hmem_c _ (SimpleGraph.Walk.getVert_mem_support c' (c'.length - 1)),
    hc'.snd_ne_penultimate, c'.adj_snd hc'.not_nil, (c'.adj_penultimate hc'.not_nil).symm⟩

/-- Lemma 3.11: the plucking condition
`\eqref{eq:plucking-condition}` holds if and only if the subgraph induced by
$\mathcal{X} \setminus \mathcal{O}$ is acyclic (a forest). -/
theorem pluckingCondition_iff_isAcyclic_induce [Finite V] [DecidableEq V] (G : SimpleGraph V)
    [∀ y, Fintype (G.neighborSet y)] (O : Set V) :
    PluckingCondition G O ↔ (G.induce Oᶜ).IsAcyclic := by
  let _ := Fintype.ofFinite V
  constructor
  · intro hpluck
    rw [SimpleGraph.isAcyclic_iff_forall_not_isCycle]
    intro v c hc
    let S : Finset V := c.support.toFinset.image Subtype.val
    have hSne : S.Nonempty :=
      ⟨v.1, Finset.mem_image.mpr ⟨v, List.mem_toFinset.mpr (SimpleGraph.Walk.start_mem_support c),
        rfl⟩⟩
    have hSO : ∀ x ∈ S, x ∉ O := by
      intro x hx
      obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hx
      exact w.2
    obtain ⟨x₀, hx₀_mem, hcard_le⟩ := hpluck S hSne hSO
    obtain ⟨w₀, hw₀_sup, rfl⟩ := Finset.mem_image.mp hx₀_mem
    rw [List.mem_toFinset] at hw₀_sup
    obtain ⟨y₁, hy₁_sup, y₂, hy₂_sup, hy₁₂, hadj₁, hadj₂⟩ :=
      walk_isCycle_two_neighbors_in_support hc hw₀_sup
    have hy₁_inter : y₁.1 ∈ G.neighborFinset w₀.1 ∩ S :=
      Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hadj₁,
        Finset.mem_image.mpr ⟨y₁, List.mem_toFinset.mpr hy₁_sup, rfl⟩⟩
    have hy₂_inter : y₂.1 ∈ G.neighborFinset w₀.1 ∩ S :=
      Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hadj₂,
        Finset.mem_image.mpr ⟨y₂, List.mem_toFinset.mpr hy₂_sup, rfl⟩⟩
    have hne_val : y₁.1 ≠ y₂.1 := Subtype.val_injective.ne hy₁₂
    have hcard_ge : 2 ≤ (G.neighborFinset w₀.1 ∩ S).card :=
      Finset.one_lt_card.mpr ⟨y₁.1, hy₁_inter, y₂.1, hy₂_inter, hne_val⟩
    omega
  · intro hacyc S hSne hSO
    let H : SimpleGraph ↑Oᶜ := G.induce Oᶜ
    let S' : Set ↑Oᶜ := {w : ↑Oᶜ | w.1 ∈ S}
    have hS'ne : S'.Nonempty := by
      obtain ⟨x₀, hx₀⟩ := hSne
      exact ⟨⟨x₀, hSO x₀ hx₀⟩, hx₀⟩
    let F : SimpleGraph S' := H.induce S'
    have hF_acyc : F.IsAcyclic := hacyc.induce S'
    obtain ⟨w₀, hw₀⟩ := hS'ne
    let u₀ : S' := ⟨w₀, hw₀⟩
    let C : F.ConnectedComponent := F.connectedComponentMk u₀
    have hC_tree : C.toSimpleGraph.IsTree := hF_acyc.isTree_connectedComponent C
    by_cases hsub : Subsingleton C
    · refine ⟨w₀.1, hw₀, ?_⟩
      have hemp : G.neighborFinset w₀.1 ∩ S = ∅ := by
        ext y
        simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.notMem_empty,
          iff_false, not_and]
        intro hadj hyS
        let wy : S' := ⟨⟨y, hSO y hyS⟩, hyS⟩
        have hadjF : F.Adj u₀ wy := hadj
        have hmemC : wy ∈ C.supp := (C.mem_supp_iff wy).mpr
          (SimpleGraph.ConnectedComponent.eq.mpr hadjF.reachable.symm)
        have heq : (⟨u₀, (C.mem_supp_iff u₀).mpr rfl⟩ : C) = ⟨wy, hmemC⟩ := Subsingleton.elim _ _
        have hy_eq : w₀.1 = y := congrArg (fun z : C ↦ z.1.1.1) heq
        exact G.loopless.irrefl y (hy_eq ▸ hadj)
      simp [hemp]
    · have hnt : Nontrivial C := not_subsingleton_iff_nontrivial.mp hsub
      classical
      obtain ⟨u, hdeg_u⟩ := hC_tree.exists_vert_degree_one_of_nontrivial
      refine ⟨u.1.1.1, u.1.2, ?_⟩
      have hinj : ∀ y ∈ G.neighborFinset u.1.1.1 ∩ S,
          ∃ z ∈ C.toSimpleGraph.neighborFinset u, z.1.1.1 = y := by
        intro y hy
        rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hy
        let wy : S' := ⟨⟨y, hSO y hy.2⟩, hy.2⟩
        have hadjF : F.Adj u.1 wy := hy.1
        have hmemC : wy ∈ C.supp := (C.mem_supp_iff wy).mpr
          ((SimpleGraph.ConnectedComponent.eq.mpr hadjF.reachable.symm).trans
            ((C.mem_supp_iff u.1).mp u.2))
        refine ⟨⟨wy, hmemC⟩, ?_, rfl⟩
        rw [SimpleGraph.mem_neighborFinset]
        exact hadjF
      let emb : V → C := fun y ↦
        if hy : y ∈ G.neighborFinset u.1.1.1 ∩ S then Classical.choose (hinj y hy) else u
      have hcard_le : (G.neighborFinset u.1.1.1 ∩ S).card ≤
          (C.toSimpleGraph.neighborFinset u).card := by
        refine Finset.card_le_card_of_injOn emb
          (fun y hy ↦ by
            have hy' : y ∈ G.neighborFinset u.1.1.1 ∩ S := Finset.mem_coe.mp hy
            dsimp [emb]
            simp only [hy', ↓reduceDIte]
            exact (Classical.choose_spec (hinj y hy')).1)
          (fun y₁ hy₁ y₂ hy₂ heq ↦ by
            have hy₁' : y₁ ∈ G.neighborFinset u.1.1.1 ∩ S := Finset.mem_coe.mp hy₁
            have hy₂' : y₂ ∈ G.neighborFinset u.1.1.1 ∩ S := Finset.mem_coe.mp hy₂
            dsimp [emb] at heq
            simp only [hy₁', hy₂', ↓reduceDIte] at heq
            have h1 := (Classical.choose_spec (hinj y₁ hy₁')).2
            have h2 := (Classical.choose_spec (hinj y₂ hy₂')).2
            rw [← h1, ← h2, heq])
      rw [SimpleGraph.card_neighborFinset_eq_degree, hdeg_u] at hcard_le
      exact hcard_le

end ForestCharacterization

section WovenForests

variable {V : Type*}

/-- Definition 4.1 (Maximum degree on `U`): $\Delta(\mathcal{F}) = \max_{z \in \mathcal{U}}
\mathrm{deg}_{\mathcal{F}}(z)$ (defaulting to `0` if `U` is empty). -/
def maxDegreeOn (G : SimpleGraph V)
    [∀ y, Fintype (G.neighborSet y)] (U : Finset V) : ℕ :=
  if hU : U.Nonempty then U.sup' hU (fun z ↦ (G.neighborFinset z).card) else 0

/-- Definition 4.1 (Degree deficiency):
$\mathrm{def}_{\mathcal{F}}(x) = \Delta(\mathcal{F}) -
\mathrm{deg}_{\mathcal{F}}(x)$. -/
def degreeDeficiency (G : SimpleGraph V)
    [∀ y, Fintype (G.neighborSet y)] (U : Finset V) (x : V) : ℕ :=
  maxDegreeOn G U - (G.neighborFinset x).card

/-- Definition 4.2 ($\mathcal{O}$-woven graph over $\mathcal{F}$): `G` on `V` induces `F` on
`Oᶜ` and connects each $x \in \mathcal{U} = \mathcal{O}^c$ to exactly
$\min\{\mathrm{def}_{\mathcal{F}}(x), |\mathcal{O}|\}$ vertices of $\mathcal{O}$. -/
def IsWovenGraph [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [∀ y, Fintype (G.neighborSet y)] (O : Set V)
    (F : SimpleGraph ↑Oᶜ) [∀ y, Fintype (F.neighborSet y)] : Prop := by
  classical
  exact (G.induce Oᶜ = F) ∧
    ∀ x : ↑Oᶜ,
      (G.neighborFinset x.1 ∩ Finset.univ.filter (· ∈ O)).card =
        min (degreeDeficiency F Finset.univ x) (Finset.univ.filter (· ∈ O)).card

/-- Definition 4.2 ($\mathcal{O}$-woven forest over $\mathcal{F}$): an $\mathcal{O}$-woven graph
over an acyclic graph (forest) $\mathcal{F}$. -/
def IsWovenForest [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [∀ y, Fintype (G.neighborSet y)] (O : Set V)
    (F : SimpleGraph ↑Oᶜ) [∀ y, Fintype (F.neighborSet y)] : Prop :=
  IsWovenGraph G O F ∧ F.IsAcyclic

/-- Remark 4.3 (first part): every $\mathcal{O}$-woven forest satisfies the plucking condition
`\eqref{eq:plucking-condition}`. -/
theorem IsWovenForest.pluckingCondition [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [∀ y, Fintype (G.neighborSet y)] {O : Set V}
    {F : SimpleGraph ↑Oᶜ} [∀ y, Fintype (F.neighborSet y)]
    (hwoven : IsWovenForest G O F) :
    PluckingCondition G O := by
  rw [pluckingCondition_iff_isAcyclic_induce G O, hwoven.1.1]
  exact hwoven.2

/-- Remark 4.3 (second part): if $|\mathcal{O}| \ge \max_{x \in \mathcal{U}}
\mathrm{def}_{\mathcal{F}}(x)$, then every unlabeled vertex $x \in \mathcal{U}$ has
degree $\Delta(\mathcal{F})$ in an $\mathcal{O}$-woven graph $\mathcal{G}$. -/
theorem IsWovenGraph.neighborFinset_card_eq_maxDegree [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [∀ y, Fintype (G.neighborSet y)] {O : Set V}
    {F : SimpleGraph ↑Oᶜ} [∀ y, Fintype (F.neighborSet y)]
    (hwoven : IsWovenGraph G O F)
    (hO : ∀ x : ↑Oᶜ,
      let _ : DecidablePred (· ∈ O) := Classical.decPred _
      degreeDeficiency F Finset.univ x ≤ (Finset.univ.filter (· ∈ O)).card)
    {x : V} (hx : x ∉ O) :
    let _ : DecidablePred (· ∈ O) := Classical.decPred _
    (G.neighborFinset x).card = maxDegreeOn F Finset.univ := by
  classical
  let OFin : Finset V := Finset.univ.filter (· ∈ O)
  let UFin : Finset V := Finset.univ.filter (· ∉ O)
  have hsplit : G.neighborFinset x =
      (G.neighborFinset x ∩ UFin) ∪ (G.neighborFinset x ∩ OFin) := by
    ext y
    simp only [Finset.mem_union, Finset.mem_inter, UFin, OFin, Finset.mem_filter,
      Finset.mem_univ, true_and]
    by_cases hyO : y ∈ O <;> simp [hyO]
  have hdisj : Disjoint (G.neighborFinset x ∩ UFin) (G.neighborFinset x ∩ OFin) := by
    rw [Finset.disjoint_left]
    intro y hyU hyO
    simp only [Finset.mem_inter, UFin, OFin, Finset.mem_filter,
      Finset.mem_univ, true_and] at hyU hyO
    exact hyU.2 hyO.2
  have hcard_sum : (G.neighborFinset x).card =
      (G.neighborFinset x ∩ UFin).card + (G.neighborFinset x ∩ OFin).card := by
    conv_lhs => rw [hsplit]
    exact Finset.card_union_of_disjoint hdisj
  have hU_card : (G.neighborFinset x ∩ UFin).card = (F.neighborFinset ⟨x, hx⟩).card := by
    refine Finset.card_bij (fun y hy ↦ (⟨y, by
      simp only [Finset.mem_inter, UFin, Finset.mem_filter, Finset.mem_univ, true_and] at hy
      exact hy.2⟩ : ↑Oᶜ)) ?_ ?_ ?_
    · intro y hy
      simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, UFin, Finset.mem_filter,
        Finset.mem_univ, true_and] at hy ⊢
      have hadj_ind : (G.induce Oᶜ).Adj ⟨x, hx⟩ ⟨y, hy.2⟩ := hy.1
      rwa [hwoven.1] at hadj_ind
    · intro y₁ _ y₂ _ h
      exact congrArg Subtype.val h
    · intro z hz
      rw [SimpleGraph.mem_neighborFinset, ← hwoven.1] at hz
      refine ⟨z.1, Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hz,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, z.2⟩⟩, rfl⟩
  have hO_card : (G.neighborFinset x ∩ OFin).card = degreeDeficiency F Finset.univ ⟨x, hx⟩ := by
    have h1 : (G.neighborFinset x ∩ OFin).card =
        min (degreeDeficiency F Finset.univ ⟨x, hx⟩) OFin.card := by
      convert hwoven.2 ⟨x, hx⟩ using 2
    have h2 : degreeDeficiency F Finset.univ ⟨x, hx⟩ ≤ OFin.card := by
      convert hO ⟨x, hx⟩ using 2
    omega
  have hle_max : (F.neighborFinset ⟨x, hx⟩).card ≤ maxDegreeOn F Finset.univ := by
    unfold maxDegreeOn
    have hne : (Finset.univ : Finset ↑Oᶜ).Nonempty := ⟨⟨x, hx⟩, Finset.mem_univ _⟩
    simp only [hne, ↓reduceDIte]
    exact Finset.le_sup' (fun z : ↑Oᶜ ↦ (F.neighborFinset z).card) (Finset.mem_univ _)
  rw [hcard_sum, hU_card, hO_card]
  unfold degreeDeficiency
  omega

/-- Canonical equivalence identifying `α` with the complement of `Set.range Sum.inr` in `α ⊕ β`. -/
def sumLeftEquivComplRangeInr {α β : Type*} :
    α ≃ ↑(Set.range (Sum.inr : β → α ⊕ β))ᶜ where
  toFun a := ⟨Sum.inl a, by simp⟩
  invFun x := match x with
    | ⟨Sum.inl a, _⟩ => a
    | ⟨Sum.inr b, hx⟩ => absurd ⟨b, rfl⟩ hx
  left_inv _ := rfl
  right_inv x := by
    rcases x with ⟨a | b, hx⟩
    · rfl
    · exact absurd ⟨b, rfl⟩ hx

/-- Nearest-neighbor woven graph construction in $\mathbb{R}^{\mathrm{dim}}$ (Section 4):
given finite sets $\mathcal{U}, \mathcal{O} \subset \mathbb{R}^{\mathrm{dim}}$ and a graph
$\mathcal{F}$ on $\mathcal{U}$, connect each $x \in \mathcal{U}$ to its
$\min\{\mathrm{def}_{\mathcal{F}}(x), |\mathcal{O}|\}$ nearest neighbors in
$\mathcal{O}$ (breaking ties by index). -/
noncomputable def euclideanWovenGraph {dim : ℕ}
    (U O : Finset (EuclideanSpace ℝ (Fin dim)))
    (F : SimpleGraph U) [∀ x, Fintype (F.neighborSet x)] :
    SimpleGraph (U ⊕ O) :=
  SimpleGraph.fromEdgeSet
    ({e | ∃ (u₁ u₂ : U), F.Adj u₁ u₂ ∧ e = s(Sum.inl u₁, Sum.inl u₂)} ∪
     {e | ∃ (u : U) (j : Fin O.card),
       j.1 < degreeDeficiency F Finset.univ u ∧
       let eO : Fin O.card ≃ O := (O.equivFin).symm
       let σ : Equiv.Perm (Fin O.card) :=
         Tuple.sort (fun k : Fin O.card ↦ dist u.1 (eO k).1)
       e = s(Sum.inl u, Sum.inr (eO (σ j)))})

/-- The Section 4 Euclidean nearest-neighbor construction produces an $\mathcal{O}$-woven graph
over the copy of $\mathcal{F}$ on $\mathcal{U}$. -/
theorem euclideanWovenGraph_isWovenGraph {dim : ℕ}
    (U O : Finset (EuclideanSpace ℝ (Fin dim)))
    (F : SimpleGraph U) [∀ x, Fintype (F.neighborSet x)]
    [∀ y, Fintype ((euclideanWovenGraph U O F).neighborSet y)]
    (instF' : ∀ z, Fintype ((F.comap sumLeftEquivComplRangeInr.symm).neighborSet z)) :
    @IsWovenGraph _ _ _ (euclideanWovenGraph U O F) _ (Set.range (Sum.inr : O → U ⊕ O))
      (F.comap sumLeftEquivComplRangeInr.symm) instF' := by
  classical
  let OSet : Set (U ⊕ O) := Set.range (Sum.inr : O → U ⊕ O)
  let F' : SimpleGraph ↑OSetᶜ := F.comap sumLeftEquivComplRangeInr.symm
  refine ⟨?_, ?_⟩
  · ext x y
    rcases x with ⟨u₁ | o₁, hx⟩ <;> rcases y with ⟨u₂ | o₂, hy⟩
    · simp only [SimpleGraph.comap_adj, Function.Embedding.coe_subtype,
        euclideanWovenGraph, SimpleGraph.fromEdgeSet_adj, Set.mem_union, Set.mem_ofPred_eq,
        ne_eq, Sum.inl.injEq]
      constructor
      · rintro ⟨⟨a, b, hadj, he⟩ | ⟨u, j, _, he⟩, _⟩
        · rw [Sym2.eq_iff] at he
          change F.Adj u₁ u₂
          rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [Sum.inl.inj h1, Sum.inl.inj h2]; exact hadj
          · rw [Sum.inl.inj h1, Sum.inl.inj h2]; exact hadj.symm
        · rw [Sym2.eq_iff] at he
          rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · injection h2
          · injection h1
      · intro hadj
        refine ⟨Or.inl ⟨u₁, u₂, hadj, rfl⟩, fun h ↦ F.loopless.irrefl u₁ (h ▸ hadj)⟩
    · exact absurd ⟨o₂, rfl⟩ hy
    · exact absurd ⟨o₁, rfl⟩ hx
    · exact absurd ⟨o₁, rfl⟩ hx
  · intro x
    rcases x with ⟨u | o, hx⟩
    · let eO : Fin O.card ≃ O := (O.equivFin).symm
      let σ : Equiv.Perm (Fin O.card) :=
        Tuple.sort (fun k : Fin O.card ↦ dist u.1 (eO k).1)
      let k : ℕ := degreeDeficiency F Finset.univ u
      have hk_eq : degreeDeficiency F' Finset.univ ⟨Sum.inl u, hx⟩ = k := by
        unfold degreeDeficiency maxDegreeOn
        have hdeg_pt : (F'.neighborFinset ⟨Sum.inl u, hx⟩).card = (F.neighborFinset u).card := by
          refine Finset.card_bij (fun z _ ↦ sumLeftEquivComplRangeInr.symm z) ?_ ?_ ?_
          · intro z hz
            rw [SimpleGraph.mem_neighborFinset] at hz ⊢
            exact hz
          · intro z₁ _ z₂ _ h
            exact sumLeftEquivComplRangeInr.symm.injective h
          · intro w hw
            rw [SimpleGraph.mem_neighborFinset] at hw
            refine ⟨sumLeftEquivComplRangeInr w, ?_, sumLeftEquivComplRangeInr.symm_apply_apply w⟩
            rw [SimpleGraph.mem_neighborFinset]
            exact hw
        have hmax_eq :
            (if hU : (Finset.univ : Finset ↑OSetᶜ).Nonempty then
              (Finset.univ : Finset ↑OSetᶜ).sup' hU (fun z ↦ (F'.neighborFinset z).card)
            else 0) =
            (if hU : (Finset.univ : Finset U).Nonempty then
              (Finset.univ : Finset U).sup' hU (fun z ↦ (F.neighborFinset z).card)
            else 0) := by
          have hne₁ : (Finset.univ : Finset ↑OSetᶜ).Nonempty := ⟨⟨Sum.inl u, hx⟩, Finset.mem_univ _⟩
          have hne₂ : (Finset.univ : Finset U).Nonempty := ⟨u, Finset.mem_univ u⟩
          simp only [hne₁, hne₂, ↓reduceDIte]
          refine le_antisymm ?_ ?_
          · refine Finset.sup'_le _ _ fun z _ ↦ ?_
            obtain ⟨w, rfl⟩ := sumLeftEquivComplRangeInr.surjective z
            have hcard_w : (F'.neighborFinset (sumLeftEquivComplRangeInr w)).card =
                (F.neighborFinset w).card := by
              refine Finset.card_bij (fun q _ ↦ sumLeftEquivComplRangeInr.symm q)
                (fun q hq ↦ by
                  rw [SimpleGraph.mem_neighborFinset] at hq ⊢
                  exact hq)
                (fun q₁ _ q₂ _ h ↦ sumLeftEquivComplRangeInr.symm.injective h)
                (fun v hv ↦ ⟨sumLeftEquivComplRangeInr v, by
                  rw [SimpleGraph.mem_neighborFinset] at hv ⊢
                  exact hv, sumLeftEquivComplRangeInr.symm_apply_apply v⟩)
            rw [hcard_w]
            exact Finset.le_sup' (fun a : U ↦ (F.neighborFinset a).card) (Finset.mem_univ w)
          · refine Finset.sup'_le _ _ fun w _ ↦ ?_
            have hcard_w : (F.neighborFinset w).card =
                (F'.neighborFinset (sumLeftEquivComplRangeInr w)).card := by
              refine Finset.card_bij (fun v _ ↦ sumLeftEquivComplRangeInr v)
                (fun v hv ↦ by
                  rw [SimpleGraph.mem_neighborFinset] at hv ⊢
                  exact hv)
                (fun v₁ _ v₂ _ h ↦ sumLeftEquivComplRangeInr.injective h)
                (fun q hq ↦ ⟨sumLeftEquivComplRangeInr.symm q, by
                  rw [SimpleGraph.mem_neighborFinset] at hq ⊢
                  exact hq, sumLeftEquivComplRangeInr.apply_symm_apply q⟩)
            rw [hcard_w]
            exact Finset.le_sup' (fun z : ↑OSetᶜ ↦ (F'.neighborFinset z).card) (Finset.mem_univ _)
        change (if hU : (Finset.univ : Finset ↑OSetᶜ).Nonempty then
            (Finset.univ : Finset ↑OSetᶜ).sup' hU (fun z ↦ (F'.neighborFinset z).card)
          else 0) - (F'.neighborFinset ⟨Sum.inl u, hx⟩).card =
          (if hU : (Finset.univ : Finset U).Nonempty then
            (Finset.univ : Finset U).sup' hU (fun z ↦ (F.neighborFinset z).card)
          else 0) - (F.neighborFinset u).card
        rw [hmax_eq, hdeg_pt]
      have hO_card : (Finset.univ.filter (· ∈ OSet)).card = (Finset.univ : Finset O).card := by
        refine Finset.card_bij (fun y hy ↦ match y with
          | Sum.inl u' => absurd (Finset.mem_filter.mp hy).2 (by simp [OSet])
          | Sum.inr o' => o') ?_ ?_ ?_
        · intro y hy
          rcases y with u' | o'
          · exact absurd (Finset.mem_filter.mp hy).2 (by simp [OSet])
          · exact Finset.mem_univ o'
        · intro y₁ hy₁ y₂ hy₂ heq
          rcases y₁ with u₁ | o₁
          · exact absurd (Finset.mem_filter.mp hy₁).2 (by simp [OSet])
          · rcases y₂ with u₂ | o₂
            · exact absurd (Finset.mem_filter.mp hy₂).2 (by simp [OSet])
            · exact congrArg Sum.inr heq
        · intro o' _
          exact ⟨Sum.inr o', Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨o', rfl⟩⟩, rfl⟩
      rw [Finset.card_univ, Fintype.card_coe] at hO_card
      change ((euclideanWovenGraph U O F).neighborFinset (Sum.inl u) ∩
        Finset.univ.filter (· ∈ OSet)).card =
        min (degreeDeficiency F' Finset.univ ⟨Sum.inl u, hx⟩) (Finset.univ.filter (· ∈ OSet)).card
      rw [hk_eq, hO_card]
      refine (Finset.card_bij
        (fun i (_ : i ∈ Finset.univ.filter (fun i : Fin (min k O.card) ↦ True)) ↦
          Sum.inr (eO (σ ⟨i.1, lt_of_lt_of_le i.2 (Nat.min_le_right _ _)⟩))) ?_ ?_ ?_).symm.trans
        (by simp)
      · intro i _
        let j : Fin O.card := ⟨i.1, lt_of_lt_of_le i.2 (Nat.min_le_right _ _)⟩
        have hj : j.1 < k := lt_of_lt_of_le i.2 (Nat.min_le_left _ _)
        refine Finset.mem_inter.mpr ⟨?_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨_, rfl⟩⟩⟩
        rw [SimpleGraph.mem_neighborFinset]
        refine ⟨Or.inr ⟨u, j, hj, rfl⟩, by simp⟩
      · intro i₁ _ i₂ _ heq
        have h1 := Sum.inr.inj heq
        have h2 := eO.injective h1
        have h3 := σ.injective h2
        exact Fin.ext (Fin.mk.inj h3)
      · intro y hy
        rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hy
        rcases y with u' | o'
        · simp [OSet] at hy
        · obtain ⟨⟨a, b, _, he⟩ | ⟨u', j, hj, he⟩, _⟩ := hy.1
          · rw [Sym2.eq_iff] at he
            rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> injection h2
          · rw [Sym2.eq_iff] at he
            rcases he with ⟨hu', ho'⟩ | ⟨ho', hu'⟩
            · have hu_eq : u' = u := (Sum.inl.inj hu').symm
              have hj' : j.1 < k := by dsimp [k]; rw [← hu_eq]; exact hj
              have ho_eq : eO (σ j) = o' := by
                dsimp [eO, σ]; rw [← hu_eq]; exact (Sum.inr.inj ho').symm
              refine ⟨⟨j.1, lt_min hj' j.2⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, trivial⟩, by simp [ho_eq]⟩
            · injection ho'
    · exact absurd ⟨o, rfl⟩ hx

/-- If the underlying graph $\mathcal{F}$ on $\mathcal{U}$ is acyclic (a forest), then the
Euclidean nearest-neighbor construction produces an $\mathcal{O}$-woven forest. -/
theorem euclideanWovenGraph_isWovenForest {dim : ℕ}
    (U O : Finset (EuclideanSpace ℝ (Fin dim)))
    (F : SimpleGraph U) [∀ x, Fintype (F.neighborSet x)]
    [∀ y, Fintype ((euclideanWovenGraph U O F).neighborSet y)]
    (instF' : ∀ z, Fintype ((F.comap sumLeftEquivComplRangeInr.symm).neighborSet z))
    (hF : F.IsAcyclic) :
    @IsWovenForest _ _ _ (euclideanWovenGraph U O F) _ (Set.range (Sum.inr : O → U ⊕ O))
      (F.comap sumLeftEquivComplRangeInr.symm) instF' := by
  refine ⟨euclideanWovenGraph_isWovenGraph U O F instF', ?_⟩
  rw [SimpleGraph.isAcyclic_iff_forall_not_isCycle]
  intro v c hc
  let emb : F.comap (sumLeftEquivComplRangeInr (α := U) (β := O)).symm ↪g F :=
    { toFun := sumLeftEquivComplRangeInr.symm
      inj' := sumLeftEquivComplRangeInr.symm.injective
      map_rel_iff' := Iff.rfl }
  have hmap : (c.map emb.toHom).IsCycle := hc.map emb.injective
  exact hF _ hmap

end WovenForests

end Papers.arxiv_2608_22580
