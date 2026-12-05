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

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Discrete Hessian Eigenvalues, Graph Convexity, and the Graph Monge–Ampère Operator

This module formalizes Section 2 and the operator definitions of Section 3 of Alkhozaae, Rossi,
Sobral, and Urbano, *The Monge--Ampère equation on graphs* (`arXiv:2608.22580`).

## Main declarations

- `Papers.arxiv_2608_22580.graphLaplacian`: the random-walk normalized graph Laplacian
  $\mathcal{L}[u](x) = \frac{1}{|\mathcal{N}_x|} \sum_{y \in \mathcal{N}_x} u(y) - u(x)$.
- `Papers.arxiv_2608_22580.orderStatAvg`: the $k$-th order-statistic neighborhood average
  $H_k[u](x) = \min_{S \subseteq \mathcal{N}_x,\, |S| = 2k}
  \max_{y, z \in S,\, y \ne z} \frac{u(y) + u(z)}{2}$.
- `Papers.arxiv_2608_22580.discreteEigenvalue`: the $k$-th discrete Hessian eigenvalue
  $\lambda_k[u](x) = H_k[u](x) - u(x)$.
- `Papers.arxiv_2608_22580.discreteEigenvalue_eq_of_monotone`: order-statistic formula
  $\lambda_{i+1}[u](x) = \frac{1}{2}(u(y_{2i}) + u(y_{2i+1})) - u(x)$ for sorted neighbors.
- `Papers.arxiv_2608_22580.graphLaplacian_eq_two_div_card_sum_discreteEigenvalue`: trace identity
  $\mathcal{L}[u](x) = \frac{2}{n} \sum_{i=1}^{n/2} \lambda_i[u](x)$.
- `Papers.arxiv_2608_22580.IsGraphConvexOn`,
  `Papers.arxiv_2608_22580.IsStrictlyGraphConvexOn`: graph convexity and strict graph convexity
  on a vertex subset, together with their discrete-eigenvalue characterizations.
- `Papers.arxiv_2608_22580.graphMongeAmpere`: the discrete Monge–Ampère operator
  $\mathcal{M}[u](x) = \prod_{i=1}^{n/2} \lambda_i[u](x)$.

## Source correspondence

- Section 2: Definition of $\lambda_i[u](x)$, Lemma
  `\label{lemma:eigen-expression}`, Proposition on
  $\mathcal{L}[u](x) = \frac{2}{n}\sum_{i=1}^{n/2}\lambda_i[u](x)$, and Definition of graph
  convexity and strict graph convexity.
- Section 3: Definitions of $\mathcal{M}[u](x)$ and $H_i[u](x)$ (`\eqref{eq:M-A}`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_22580

section GraphOperators

variable {V : Type*}

/-- The random-walk normalized graph Laplacian of `u : V → ℝ` at `x : V` on a simple graph `G`:
$\mathcal{L}[u](x) = \frac{1}{|\mathcal{N}_x|} \sum_{y \in \mathcal{N}_x} u(y) - u(x)$. -/
noncomputable def graphLaplacian (G : SimpleGraph V) (u : V → ℝ) (x : V)
    [Fintype (G.neighborSet x)] : ℝ :=
  (∑ y ∈ G.neighborFinset x, u y) / (G.neighborFinset x).card - u x

/-- Definitional unfolding of `graphLaplacian`. -/
theorem graphLaplacian_def (G : SimpleGraph V) (u : V → ℝ) (x : V)
    [Fintype (G.neighborSet x)] :
    graphLaplacian G u x =
      (∑ y ∈ G.neighborFinset x, u y) / (G.neighborFinset x).card - u x :=
  rfl

/-- Auxiliary maximum of pairwise averages `(u y + u z) / 2` over distinct vertices `y ≠ z` in a
finset `S` of cardinality at least `2`. -/
noncomputable def pairAvgMax (u : V → ℝ) (S : Finset V) (hS : 2 ≤ S.card) : ℝ :=
  have hne : (S.offDiag).Nonempty := by
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hS
    exact ⟨(a, b), Finset.mem_offDiag.mpr ⟨ha, hb, hab⟩⟩
  (S.offDiag).sup' hne fun p ↦ (u p.1 + u p.2) / 2

/-- Upper bound on `pairAvgMax S` from a uniform upper bound on distinct pairs in `S`. -/
lemma pairAvgMax_le {u : V → ℝ} {S : Finset V} (hS : 2 ≤ S.card) {c : ℝ}
    (h : ∀ y ∈ S, ∀ z ∈ S, y ≠ z → (u y + u z) / 2 ≤ c) :
    pairAvgMax u S hS ≤ c := by
  unfold pairAvgMax
  refine Finset.sup'_le _ _ fun p hp ↦ ?_
  rw [Finset.mem_offDiag] at hp
  exact h p.1 hp.1 p.2 hp.2.1 hp.2.2

/-- Lower bound on `pairAvgMax S` by the average `(u y + u z) / 2` for any distinct `y, z ∈ S`. -/
lemma le_pairAvgMax {u : V → ℝ} {S : Finset V} (hS : 2 ≤ S.card)
    {y z : V} (hy : y ∈ S) (hz : z ∈ S) (hyz : y ≠ z) :
    (u y + u z) / 2 ≤ pairAvgMax u S hS := by
  unfold pairAvgMax
  have hmem : (y, z) ∈ S.offDiag := Finset.mem_offDiag.mpr ⟨hy, hz, hyz⟩
  exact Finset.le_sup' (fun p : V × V ↦ (u p.1 + u p.2) / 2) hmem

/-- Attainment of `pairAvgMax S` at a pair of distinct vertices `y, z ∈ S`. -/
lemma exists_pair_pairAvgMax_eq {u : V → ℝ} {S : Finset V} (hS : 2 ≤ S.card) :
    ∃ y ∈ S, ∃ z ∈ S, y ≠ z ∧ pairAvgMax u S hS = (u y + u z) / 2 := by
  unfold pairAvgMax
  set hne : (S.offDiag).Nonempty := by
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hS
    exact ⟨(a, b), Finset.mem_offDiag.mpr ⟨ha, hb, hab⟩⟩
  obtain ⟨⟨y, z⟩, hp, hmax⟩ := Finset.exists_mem_eq_sup' hne (fun p : V × V ↦ (u p.1 + u p.2) / 2)
  rw [Finset.mem_offDiag] at hp
  exact ⟨y, hp.1, z, hp.2.1, hp.2.2, hmax⟩

/-- Monotonicity of `pairAvgMax S` with respect to pointwise inequalities on `S`. -/
lemma pairAvgMax_mono {u v : V → ℝ} {S : Finset V} (hS : 2 ≤ S.card)
    (huv : ∀ y ∈ S, u y ≤ v y) :
    pairAvgMax u S hS ≤ pairAvgMax v S hS := by
  refine pairAvgMax_le hS fun y hy z hz hyz ↦ ?_
  have h1 : (u y + u z) / 2 ≤ (v y + v z) / 2 := by linarith [huv y hy, huv z hz]
  exact h1.trans (le_pairAvgMax hS hy hz hyz)

/-- Translation equivariance of `pairAvgMax S`. -/
lemma pairAvgMax_add_const {u : V → ℝ} {S : Finset V} (hS : 2 ≤ S.card) (c : ℝ) :
    pairAvgMax (fun y ↦ u y + c) S hS = pairAvgMax u S hS + c := by
  apply le_antisymm
  · refine pairAvgMax_le hS fun y hy z hz hyz ↦ ?_
    have h1 := le_pairAvgMax (u := u) hS hy hz hyz
    linarith
  · obtain ⟨y, hy, z, hz, hyz, hmax⟩ := exists_pair_pairAvgMax_eq (u := u) hS
    have h2 := le_pairAvgMax (u := fun w ↦ u w + c) hS hy hz hyz
    linarith

/-- Congruence of `pairAvgMax S` when `u` and `v` agree on `S`. -/
lemma pairAvgMax_congr {u v : V → ℝ} {S : Finset V} (hS : 2 ≤ S.card)
    (huv : ∀ y ∈ S, u y = v y) :
    pairAvgMax u S hS = pairAvgMax v S hS :=
  le_antisymm (pairAvgMax_mono hS fun y hy ↦ (huv y hy).le)
    (pairAvgMax_mono hS fun y hy ↦ (huv y hy).ge)

/-- The $k$-th order-statistic neighborhood average $H_k[u](x)$ at vertex `x` for `1 ≤ k` and
`2 * k ≤ (G.neighborFinset x).card`:
$$H_k[u](x) = \min_{\substack{S \subseteq \mathcal{N}_x \\ |S| = 2k}}
\max_{\substack{y, z \in S \\ y \ne z}} \frac{u(y) + u(z)}{2}.$$ -/
noncomputable def orderStatAvg (G : SimpleGraph V)
    (k : ℕ) (hk₁ : 1 ≤ k) (x : V) [Fintype (G.neighborSet x)]
    (hk₂ : 2 * k ≤ (G.neighborFinset x).card) (u : V → ℝ) : ℝ :=
  have h2k : 2 ≤ 2 * k := by omega
  have hne : ((G.neighborFinset x).powersetCard (2 * k)).Nonempty :=
    Finset.powersetCard_nonempty.mpr hk₂
  ((G.neighborFinset x).powersetCard (2 * k)).inf' hne fun S ↦
    if hS : 2 ≤ S.card then pairAvgMax u S hS else 0

/-- The $k$-th discrete Hessian eigenvalue of `u` at `x`:
$\lambda_k[u](x) = H_k[u](x) - u(x)$. -/
noncomputable def discreteEigenvalue (G : SimpleGraph V)
    (k : ℕ) (hk₁ : 1 ≤ k) (x : V) [Fintype (G.neighborSet x)]
    (hk₂ : 2 * k ≤ (G.neighborFinset x).card) (u : V → ℝ) : ℝ :=
  orderStatAvg G k hk₁ x hk₂ u - u x

/-- Definitional identity $\lambda_k[u](x) = H_k[u](x) - u(x)$. -/
theorem discreteEigenvalue_eq_sub (G : SimpleGraph V)
    (k : ℕ) (hk₁ : 1 ≤ k) (x : V) [Fintype (G.neighborSet x)]
    (hk₂ : 2 * k ≤ (G.neighborFinset x).card) (u : V → ℝ) :
    discreteEigenvalue G k hk₁ x hk₂ u = orderStatAvg G k hk₁ x hk₂ u - u x :=
  rfl

/-- Upper bound on `orderStatAvg` by the pairwise maximum on any `2k`-subset of
`G.neighborFinset x`. -/
theorem orderStatAvg_le_pairAvgMax (G : SimpleGraph V)
    {k : ℕ} (hk₁ : 1 ≤ k) (x : V) [Fintype (G.neighborSet x)]
    (hk₂ : 2 * k ≤ (G.neighborFinset x).card) (u : V → ℝ)
    {S : Finset V} (hSub : S ⊆ G.neighborFinset x) (hCard : S.card = 2 * k) :
    orderStatAvg G k hk₁ x hk₂ u ≤ pairAvgMax u S (by omega) := by
  unfold orderStatAvg
  have hmem : S ∈ (G.neighborFinset x).powersetCard (2 * k) :=
    Finset.mem_powersetCard.mpr ⟨hSub, hCard⟩
  have h2 : 2 ≤ S.card := by omega
  calc
    ((G.neighborFinset x).powersetCard (2 * k)).inf' _ _
        ≤ (if hS : 2 ≤ S.card then pairAvgMax u S hS else 0) :=
      Finset.inf'_le _ hmem
    _ = pairAvgMax u S h2 := by split_ifs; rfl

/-- Lower bound on `orderStatAvg` from a uniform lower bound across all `2k`-subsets of
`G.neighborFinset x`. -/
theorem le_orderStatAvg (G : SimpleGraph V)
    {k : ℕ} (hk₁ : 1 ≤ k) (x : V) [Fintype (G.neighborSet x)]
    (hk₂ : 2 * k ≤ (G.neighborFinset x).card) (u : V → ℝ) {c : ℝ}
    (hc : ∀ S ⊆ G.neighborFinset x, ∀ (hCard : S.card = 2 * k),
      c ≤ pairAvgMax u S (by omega)) :
    c ≤ orderStatAvg G k hk₁ x hk₂ u := by
  unfold orderStatAvg
  refine Finset.le_inf' _ _ fun S hS ↦ ?_
  rw [Finset.mem_powersetCard] at hS
  have h2 : 2 ≤ S.card := by omega
  split_ifs
  exact hc S hS.1 hS.2

/-- Attainment of `orderStatAvg` on some `2k`-subset of `G.neighborFinset x`. -/
theorem exists_subset_orderStatAvg_eq (G : SimpleGraph V)
    {k : ℕ} (hk₁ : 1 ≤ k) (x : V) [Fintype (G.neighborSet x)]
    (hk₂ : 2 * k ≤ (G.neighborFinset x).card) (u : V → ℝ) :
    ∃ (S : Finset V) (_hSub : S ⊆ G.neighborFinset x) (hCard : S.card = 2 * k),
      orderStatAvg G k hk₁ x hk₂ u = pairAvgMax u S (by omega) := by
  unfold orderStatAvg
  set hne : ((G.neighborFinset x).powersetCard (2 * k)).Nonempty :=
    Finset.powersetCard_nonempty.mpr hk₂
  obtain ⟨S, hS, heq⟩ := Finset.exists_mem_eq_inf' hne
    (fun S ↦ if hS : 2 ≤ S.card then pairAvgMax u S hS else 0)
  rw [Finset.mem_powersetCard] at hS
  have h2 : 2 ≤ S.card := by omega
  refine ⟨S, hS.1, hS.2, ?_⟩
  rw [heq]
  split_ifs
  rfl

/-- `orderStatAvg` is invariant under changing `u` outside `G.neighborFinset x`. -/
theorem orderStatAvg_congr (G : SimpleGraph V)
    {k : ℕ} (hk₁ : 1 ≤ k) (x : V) [Fintype (G.neighborSet x)]
    (hk₂ : 2 * k ≤ (G.neighborFinset x).card) {u v : V → ℝ}
    (huv : ∀ y ∈ G.neighborFinset x, u y = v y) :
    orderStatAvg G k hk₁ x hk₂ u = orderStatAvg G k hk₁ x hk₂ v := by
  apply le_antisymm
  · refine le_orderStatAvg G hk₁ x hk₂ v fun S hSub hCard ↦ ?_
    calc
      orderStatAvg G k hk₁ x hk₂ u ≤ pairAvgMax u S (by omega) :=
        orderStatAvg_le_pairAvgMax G hk₁ x hk₂ u hSub hCard
      _ = pairAvgMax v S (by omega) :=
        pairAvgMax_congr (by omega) fun y hy ↦ huv y (hSub hy)
  · refine le_orderStatAvg G hk₁ x hk₂ u fun S hSub hCard ↦ ?_
    calc
      orderStatAvg G k hk₁ x hk₂ v ≤ pairAvgMax v S (by omega) :=
        orderStatAvg_le_pairAvgMax G hk₁ x hk₂ v hSub hCard
      _ = pairAvgMax u S (by omega) :=
        pairAvgMax_congr (by omega) fun y hy ↦ (huv y (hSub hy)).symm

/-- `orderStatAvg` is monotone with respect to pointwise inequalities on `G.neighborFinset x`. -/
theorem orderStatAvg_mono (G : SimpleGraph V)
    {k : ℕ} (hk₁ : 1 ≤ k) (x : V) [Fintype (G.neighborSet x)]
    (hk₂ : 2 * k ≤ (G.neighborFinset x).card) {u v : V → ℝ}
    (huv : ∀ y ∈ G.neighborFinset x, u y ≤ v y) :
    orderStatAvg G k hk₁ x hk₂ u ≤ orderStatAvg G k hk₁ x hk₂ v := by
  refine le_orderStatAvg G hk₁ x hk₂ v fun S hSub hCard ↦ ?_
  calc
    orderStatAvg G k hk₁ x hk₂ u ≤ pairAvgMax u S (by omega) :=
      orderStatAvg_le_pairAvgMax G hk₁ x hk₂ u hSub hCard
    _ ≤ pairAvgMax v S (by omega) :=
      pairAvgMax_mono (by omega) fun y hy ↦ huv y (hSub hy)

/-- Translation equivariance of `orderStatAvg`: $H_k[u + c](x) = H_k[u](x) + c$. -/
@[simp]
theorem orderStatAvg_add_const (G : SimpleGraph V)
    {k : ℕ} (hk₁ : 1 ≤ k) (x : V) [Fintype (G.neighborSet x)]
    (hk₂ : 2 * k ≤ (G.neighborFinset x).card) (u : V → ℝ) (c : ℝ) :
    orderStatAvg G k hk₁ x hk₂ (fun y ↦ u y + c) = orderStatAvg G k hk₁ x hk₂ u + c := by
  apply le_antisymm
  · obtain ⟨S, hSub, hCard, hEq⟩ := exists_subset_orderStatAvg_eq G hk₁ x hk₂ u
    calc
      orderStatAvg G k hk₁ x hk₂ (fun y ↦ u y + c)
          ≤ pairAvgMax (fun y ↦ u y + c) S (by omega) :=
        orderStatAvg_le_pairAvgMax G hk₁ x hk₂ _ hSub hCard
      _ = pairAvgMax u S (by omega) + c := pairAvgMax_add_const (by omega) c
      _ = orderStatAvg G k hk₁ x hk₂ u + c := by rw [hEq]
  · obtain ⟨S, hSub, hCard, hEq⟩ :=
      exists_subset_orderStatAvg_eq G hk₁ x hk₂ (fun y ↦ u y + c)
    have hle := orderStatAvg_le_pairAvgMax G hk₁ x hk₂ u hSub hCard
    rw [pairAvgMax_add_const] at hEq
    linarith

/-- Translation invariance of `discreteEigenvalue`: $\lambda_k[u + c](x) = \lambda_k[u](x)$. -/
@[simp]
theorem discreteEigenvalue_add_const (G : SimpleGraph V)
    {k : ℕ} (hk₁ : 1 ≤ k) (x : V) [Fintype (G.neighborSet x)]
    (hk₂ : 2 * k ≤ (G.neighborFinset x).card) (u : V → ℝ) (c : ℝ) :
    discreteEigenvalue G k hk₁ x hk₂ (fun y ↦ u y + c) = discreteEigenvalue G k hk₁ x hk₂ u := by
  simp only [discreteEigenvalue, orderStatAvg_add_const]
  ring

/-- Monotonicity of `orderStatAvg` in the index $k$: $H_{k_1}[u](x) \le H_{k_2}[u](x)$ for
$k_1 \le k_2$. -/
theorem orderStatAvg_mono_index (G : SimpleGraph V)
    {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk₁₂ : k₁ ≤ k₂) (x : V) [Fintype (G.neighborSet x)]
    (hk₂ : 2 * k₂ ≤ (G.neighborFinset x).card) (u : V → ℝ) :
    orderStatAvg G k₁ hk₁ x (by omega) u ≤ orderStatAvg G k₂ (by omega) x hk₂ u := by
  refine le_orderStatAvg G (by omega) x hk₂ u fun S hSub hCard ↦ ?_
  obtain ⟨T, hTSub, hTCard⟩ := Finset.exists_subset_card_eq (s := S) (n := 2 * k₁) (by omega)
  calc
    orderStatAvg G k₁ hk₁ x (by omega) u
        ≤ pairAvgMax u T (by omega) :=
      orderStatAvg_le_pairAvgMax G hk₁ x (by omega) u (hTSub.trans hSub) hTCard
    _ ≤ pairAvgMax u S (by omega) := by
      refine pairAvgMax_le (by omega) fun y hy z hz hyz ↦ ?_
      exact le_pairAvgMax (by omega) (hTSub hy) (hTSub hz) hyz

/-- Monotonicity of `discreteEigenvalue` in the index $k$:
$\lambda_{k_1}[u](x) \le \lambda_{k_2}[u](x)$ for $k_1 \le k_2$. -/
theorem discreteEigenvalue_mono_index (G : SimpleGraph V)
    {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk₁₂ : k₁ ≤ k₂) (x : V) [Fintype (G.neighborSet x)]
    (hk₂ : 2 * k₂ ≤ (G.neighborFinset x).card) (u : V → ℝ) :
    discreteEigenvalue G k₁ hk₁ x (by omega) u ≤ discreteEigenvalue G k₂ (by omega) x hk₂ u := by
  simp only [discreteEigenvalue]
  linarith [orderStatAvg_mono_index G hk₁ hk₁₂ x hk₂ u]

/-- For any two distinct neighbors `y, z ∈ G.neighborFinset x`,
$H_1[u](x) \le \frac{u(y) + u(z)}{2}$. -/
theorem orderStatAvg_one_le_avg (G : SimpleGraph V) (x : V)
    [Fintype (G.neighborSet x)] (hdeg : 2 ≤ (G.neighborFinset x).card) (u : V → ℝ)
    {y z : V} (hy : y ∈ G.neighborFinset x) (hz : z ∈ G.neighborFinset x) (hyz : y ≠ z) :
    orderStatAvg G 1 le_rfl x hdeg u ≤ (u y + u z) / 2 := by
  classical
  have hSub : ({y, z} : Finset V) ⊆ G.neighborFinset x := by
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl
    · exact hy
    · exact hz
  have hCard : ({y, z} : Finset V).card = 2 * 1 := Finset.card_pair hyz
  calc
    orderStatAvg G 1 le_rfl x hdeg u ≤ pairAvgMax u {y, z} (by omega) :=
      orderStatAvg_le_pairAvgMax G le_rfl x hdeg u hSub hCard
    _ ≤ (u y + u z) / 2 := by
      refine pairAvgMax_le (by omega) fun a ha b hb hab ↦ ?_
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact (hab rfl).elim
      · exact le_rfl
      · linarith
      · exact (hab rfl).elim

/-- Attainment of $H_1[u](x)$ at a pair of distinct neighbors `y, z ∈ G.neighborFinset x`. -/
theorem exists_pair_orderStatAvg_one_eq (G : SimpleGraph V) (x : V)
    [Fintype (G.neighborSet x)] (hdeg : 2 ≤ (G.neighborFinset x).card) (u : V → ℝ) :
    ∃ y ∈ G.neighborFinset x, ∃ z ∈ G.neighborFinset x, y ≠ z ∧
      orderStatAvg G 1 le_rfl x hdeg u = (u y + u z) / 2 := by
  obtain ⟨S, hSub, hCard, hEq⟩ := exists_subset_orderStatAvg_eq G le_rfl x hdeg u
  obtain ⟨y, hy, z, hz, hyz, hMax⟩ := exists_pair_pairAvgMax_eq (u := u) (by omega : 2 ≤ S.card)
  exact ⟨y, hSub hy, z, hSub hz, hyz, hEq.trans hMax⟩

/-- Order-statistic representation of $H_{i+1}[u](x)$: if the `2 * d` neighbors of `x` are ordered
by `y : Fin (2 * d) ↪ V` with `u (y 0) ≤ u (y 1) ≤ ... ≤ u (y (2*d - 1))`, then
$H_{i+1}[u](x) = \frac{u(y_{2i}) + u(y_{2i+1})}{2}$. -/
theorem orderStatAvg_eq_of_monotone (G : SimpleGraph V)
    {d : ℕ} (x : V) [Fintype (G.neighborSet x)] (hdeg : (G.neighborFinset x).card = 2 * d)
    (u : V → ℝ) (y : Fin (2 * d) ↪ V) (hySet : Finset.univ.map y = G.neighborFinset x)
    (hmono : Monotone (u ∘ y)) (i : Fin d) :
    orderStatAvg G (i.1 + 1) (by omega) x (by omega) u =
      (u (y ⟨2 * i.1, by omega⟩) + u (y ⟨2 * i.1 + 1, by omega⟩)) / 2 := by
  classical
  have hi : i.1 < d := i.2
  apply le_antisymm
  · let I₀ : Finset (Fin (2 * d)) := Finset.univ.filter fun j ↦ j.1 < 2 * (i.1 + 1)
    have hI₀Card : I₀.card = 2 * (i.1 + 1) := by
      have hbij : I₀.card = (Finset.range (2 * (i.1 + 1))).card := by
        refine Finset.card_bij (fun j _ ↦ j.1) ?_ ?_ ?_
        · intro j hj
          simp only [I₀, Finset.mem_filter, Finset.mem_univ, true_and] at hj
          exact Finset.mem_range.mpr hj
        · intro j₁ _ j₂ _ h
          exact Fin.ext h
        · intro m hm
          rw [Finset.mem_range] at hm
          refine ⟨⟨m, by omega⟩, ?_, rfl⟩
          simp [I₀, hm]
      simpa using hbij
    let S₀ : Finset V := I₀.map y
    have hS₀Sub : S₀ ⊆ G.neighborFinset x := by
      rw [← hySet]
      exact Finset.map_subset_map.mpr (Finset.subset_univ I₀)
    have hS₀Card : S₀.card = 2 * (i.1 + 1) := by
      rw [Finset.card_map, hI₀Card]
    calc
      orderStatAvg G (i.1 + 1) (by omega) x (by omega) u
          ≤ pairAvgMax u S₀ (by omega) :=
        orderStatAvg_le_pairAvgMax G (by omega) x (by omega) u hS₀Sub hS₀Card
      _ ≤ (u (y ⟨2 * i.1, by omega⟩) + u (y ⟨2 * i.1 + 1, by omega⟩)) / 2 := by
        refine pairAvgMax_le (by omega) fun a ha b hb hab ↦ ?_
        simp only [S₀, I₀, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
        obtain ⟨ja, hja, rfl⟩ := ha
        obtain ⟨jb, hjb, rfl⟩ := hb
        have hjab : ja.1 ≠ jb.1 := fun h ↦ hab (congrArg y (Fin.ext h))
        by_cases hlt : ja.1 < jb.1
        · have ha_le : ja.1 ≤ 2 * i.1 := by omega
          have hb_le : jb.1 ≤ 2 * i.1 + 1 := by omega
          have hua : u (y ja) ≤ u (y ⟨2 * i.1, by omega⟩) :=
            hmono (Fin.mk_le_mk.mpr ha_le)
          have hub : u (y jb) ≤ u (y ⟨2 * i.1 + 1, by omega⟩) :=
            hmono (Fin.mk_le_mk.mpr hb_le)
          linarith
        · have hb_le : jb.1 ≤ 2 * i.1 := by omega
          have ha_le : ja.1 ≤ 2 * i.1 + 1 := by omega
          have hub : u (y jb) ≤ u (y ⟨2 * i.1, by omega⟩) :=
            hmono (Fin.mk_le_mk.mpr hb_le)
          have hua : u (y ja) ≤ u (y ⟨2 * i.1 + 1, by omega⟩) :=
            hmono (Fin.mk_le_mk.mpr ha_le)
          linarith
  · refine le_orderStatAvg G (by omega) x (by omega) u fun S hSub hCard ↦ ?_
    let I : Finset (Fin (2 * d)) := Finset.univ.filter fun j ↦ y j ∈ S
    have hICard : I.card = 2 * (i.1 + 1) := by
      rw [← hCard]
      refine Finset.card_bij (fun j _ ↦ y j) ?_ ?_ ?_
      · intro j hj
        simpa [I] using hj
      · intro j₁ _ j₂ _ h
        exact y.injective h
      · intro v hv
        have hvN : v ∈ Finset.univ.map y := hySet ▸ hSub hv
        obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hvN
        exact ⟨j, by simpa [I] using hv, rfl⟩
    let emb : Fin (2 * (i.1 + 1)) ↪o Fin (2 * d) := I.orderEmbOfFin hICard
    have hemb_ge : ∀ m : Fin (2 * (i.1 + 1)), m.1 ≤ (emb m).1 := by
      intro m
      induction m using Fin.induction with
      | zero => exact Nat.zero_le _
      | succ m ih =>
        have hlt : emb m.castSucc < emb m.succ := emb.strictMono Fin.castSucc_lt_succ
        exact Nat.succ_le_of_lt (lt_of_le_of_lt ih hlt)
    let m₁ : Fin (2 * (i.1 + 1)) := ⟨2 * i.1, by omega⟩
    let m₂ : Fin (2 * (i.1 + 1)) := ⟨2 * i.1 + 1, by omega⟩
    have hm₁_mem : y (emb m₁) ∈ S := by
      have : emb m₁ ∈ I := Finset.orderEmbOfFin_mem I hICard m₁
      simpa [I] using this
    have hm₂_mem : y (emb m₂) ∈ S := by
      have : emb m₂ ∈ I := Finset.orderEmbOfFin_mem I hICard m₂
      simpa [I] using this
    have hm₁₂_ne : y (emb m₁) ≠ y (emb m₂) := by
      intro heq
      have hfin : emb m₁ = emb m₂ := y.injective heq
      have : m₁ = m₂ := emb.injective hfin
      exact absurd (congrArg Fin.val this) (by simp [m₁, m₂])
    have hu₁ : u (y ⟨2 * i.1, by omega⟩) ≤ u (y (emb m₁)) :=
      hmono (Fin.mk_le_mk.mpr (hemb_ge m₁))
    have hu₂ : u (y ⟨2 * i.1 + 1, by omega⟩) ≤ u (y (emb m₂)) :=
      hmono (Fin.mk_le_mk.mpr (hemb_ge m₂))
    calc
      (u (y ⟨2 * i.1, by omega⟩) + u (y ⟨2 * i.1 + 1, by omega⟩)) / 2
          ≤ (u (y (emb m₁)) + u (y (emb m₂))) / 2 := by linarith
      _ ≤ pairAvgMax u S (by omega) :=
        le_pairAvgMax (by omega) hm₁_mem hm₂_mem hm₁₂_ne

/-- Lemma 2.2: if the `2 * d` neighbors of `x` are ordered by
`y : Fin (2 * d) ↪ V` so that `u (y 0) ≤ u (y 1) ≤ ... ≤ u (y (2*d - 1))`, then
$$\lambda_{i+1}[u](x) = \frac{1}{2}\bigl(u(y_{2i}) + u(y_{2i+1})\bigr) - u(x).$$ -/
theorem discreteEigenvalue_eq_of_monotone (G : SimpleGraph V)
    {d : ℕ} (x : V) [Fintype (G.neighborSet x)] (hdeg : (G.neighborFinset x).card = 2 * d)
    (u : V → ℝ) (y : Fin (2 * d) ↪ V) (hySet : Finset.univ.map y = G.neighborFinset x)
    (hmono : Monotone (u ∘ y)) (i : Fin d) :
    discreteEigenvalue G (i.1 + 1) (by omega) x (by omega) u =
      (u (y ⟨2 * i.1, by omega⟩) + u (y ⟨2 * i.1 + 1, by omega⟩)) / 2 - u x := by
  rw [discreteEigenvalue_eq_sub, orderStatAvg_eq_of_monotone G x hdeg u y hySet hmono i]

/-- When `(G.neighborFinset x).card = 2 * d` with `1 ≤ d`, the top order-statistic average
$H_d[u](x)$ equals the maximum pairwise neighbor average over the full neighborhood. -/
theorem orderStatAvg_top_eq_pairAvgMax (G : SimpleGraph V)
    {d : ℕ} (hd : 1 ≤ d) (x : V) [Fintype (G.neighborSet x)]
    (hdeg : (G.neighborFinset x).card = 2 * d) (u : V → ℝ) :
    orderStatAvg G d hd x (by omega) u = pairAvgMax u (G.neighborFinset x) (by omega) := by
  apply le_antisymm
  · exact orderStatAvg_le_pairAvgMax G hd x (by omega) u (Finset.Subset.refl _) hdeg
  · refine le_orderStatAvg G hd x (by omega) u fun S hSub hCard ↦ ?_
    have hEq : S = G.neighborFinset x := Finset.eq_of_subset_of_card_le hSub (by omega)
    subst hEq
    exact le_rfl

/-- Existence of a nondecreasing neighbor enumeration on `G.neighborFinset x`. -/
lemma exists_monotone_neighbor_enum (G : SimpleGraph V)
    {d : ℕ} (x : V) [Fintype (G.neighborSet x)] (hdeg : (G.neighborFinset x).card = 2 * d)
    (u : V → ℝ) :
    ∃ y : Fin (2 * d) ↪ V, Finset.univ.map y = G.neighborFinset x ∧ Monotone (u ∘ y) := by
  let e : Fin (2 * d) ≃ G.neighborFinset x := ((G.neighborFinset x).equivFinOfCardEq hdeg).symm
  let f : Fin (2 * d) → ℝ := fun j ↦ u (e j).1
  let σ : Equiv.Perm (Fin (2 * d)) := Tuple.sort f
  let y : Fin (2 * d) ↪ V :=
    ⟨fun j ↦ (e (σ j)).1, fun i j h ↦ σ.injective (e.injective (Subtype.ext h))⟩
  refine ⟨y, ?_, Tuple.monotone_sort f⟩
  ext v
  simp only [Finset.mem_map, Finset.mem_univ, true_and, y]
  constructor
  · rintro ⟨j, rfl⟩
    exact (e (σ j)).2
  · intro hv
    refine ⟨σ.symm (e.symm ⟨v, hv⟩), ?_⟩
    change (e (σ (σ.symm (e.symm ⟨v, hv⟩)))).1 = v
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]

private def sumEquivTwoMul (d : ℕ) : Fin d ⊕ Fin d ≃ Fin (2 * d) where
  toFun := Sum.elim (fun i ↦ ⟨2 * i.1, by omega⟩) (fun i ↦ ⟨2 * i.1 + 1, by omega⟩)
  invFun j := if j.1 % 2 = 0 then Sum.inl ⟨j.1 / 2, by omega⟩ else Sum.inr ⟨j.1 / 2, by omega⟩
  left_inv x := by
    rcases x with i | i
    · simp
    · simp only [Sum.elim_inr, Nat.mul_add_mod_self_left, Nat.mod_succ, one_ne_zero, ↓reduceIte,
        Sum.inr.injEq]
      ext; dsimp; omega
  right_inv j := by
    dsimp
    split_ifs with h
    · ext; dsimp; omega
    · ext; dsimp; omega

private lemma sum_fin_two_mul {d : ℕ} (f : Fin (2 * d) → ℝ) :
    ∑ j : Fin (2 * d), f j = ∑ i : Fin d, (f ⟨2 * i.1, by omega⟩ + f ⟨2 * i.1 + 1, by omega⟩) := by
  rw [← Equiv.sum_comp (sumEquivTwoMul d) f, Fintype.sum_sum_type, Finset.sum_add_distrib]
  rfl

/-- Proposition 2.3: the random-walk normalized graph Laplacian equals the average of the
discrete Hessian eigenvalues:
$$\mathcal{L}[u](x) = \frac{2}{n} \sum_{i=1}^{n/2} \lambda_i[u](x)
= \frac{1}{d} \sum_{i=0}^{d-1} \lambda_{i+1}[u](x).$$ -/
theorem graphLaplacian_eq_two_div_card_sum_discreteEigenvalue (G : SimpleGraph V)
    {d : ℕ} (hd : 1 ≤ d) (x : V) [Fintype (G.neighborSet x)]
    (hdeg : (G.neighborFinset x).card = 2 * d) (u : V → ℝ) :
    graphLaplacian G u x =
      (2 / ((G.neighborFinset x).card : ℝ)) *
        ∑ i : Fin d, discreteEigenvalue G (i.1 + 1) (by omega) x (by omega) u := by
  obtain ⟨y, hySet, hmono⟩ := exists_monotone_neighbor_enum G x hdeg u
  have hsum_neighbors :
      ∑ v ∈ G.neighborFinset x, u v =
        ∑ i : Fin d, (u (y ⟨2 * i.1, by omega⟩) + u (y ⟨2 * i.1 + 1, by omega⟩)) := by
    rw [← hySet, Finset.sum_map]
    exact sum_fin_two_mul fun j ↦ u (y j)
  have hsum_eig :
      ∑ i : Fin d, discreteEigenvalue G (i.1 + 1) (by omega) x (by omega) u =
        ∑ i : Fin d, ((u (y ⟨2 * i.1, by omega⟩) + u (y ⟨2 * i.1 + 1, by omega⟩)) / 2 - u x) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact discreteEigenvalue_eq_of_monotone G x hdeg u y hySet hmono i
  rw [graphLaplacian_def, hsum_neighbors, hsum_eig, hdeg]
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
  rw [show (∑ i : Fin d, (u (y ⟨2 * i.1, by omega⟩) + u (y ⟨2 * i.1 + 1, by omega⟩)) / 2) =
      (∑ i : Fin d, (u (y ⟨2 * i.1, by omega⟩) + u (y ⟨2 * i.1 + 1, by omega⟩))) / 2 by
    simp only [div_eq_mul_inv, ← Finset.sum_mul]]
  field_simp [hd_ne]

/-- Definition 2.4 (Graph convexity): `u : V → ℝ` is graph convex on `A : Set V` if
$\frac{u(y) + u(z)}{2} \ge u(x)$ for every $x \in A$ and every pair of distinct neighbors
$y, z \in \mathcal{N}_x$. -/
def IsGraphConvexOn (G : SimpleGraph V) [∀ x, Fintype (G.neighborSet x)]
    (A : Set V) (u : V → ℝ) : Prop :=
  ∀ x ∈ A, ∀ y ∈ G.neighborFinset x, ∀ z ∈ G.neighborFinset x, y ≠ z → u x ≤ (u y + u z) / 2

/-- Definition 2.4 (Strict graph convexity): `u : V → ℝ` is strictly graph convex on `A : Set V`
if $\frac{u(y) + u(z)}{2} > u(x)$ for every $x \in A$ and every pair of distinct neighbors
$y, z \in \mathcal{N}_x$. -/
def IsStrictlyGraphConvexOn (G : SimpleGraph V) [∀ x, Fintype (G.neighborSet x)]
    (A : Set V) (u : V → ℝ) : Prop :=
  ∀ x ∈ A, ∀ y ∈ G.neighborFinset x, ∀ z ∈ G.neighborFinset x, y ≠ z → u x < (u y + u z) / 2

/-- Graph convexity on `A` is equivalent to nonnegativity of the smallest discrete eigenvalue
$\lambda_1[u](x) \ge 0$ on `A` (when every vertex in `A` has at least two neighbors). -/
theorem isGraphConvexOn_iff_discreteEigenvalue_one_nonneg
    (G : SimpleGraph V) [∀ x, Fintype (G.neighborSet x)]
    (A : Set V) (hdeg : ∀ x ∈ A, 2 ≤ (G.neighborFinset x).card) (u : V → ℝ) :
    IsGraphConvexOn G A u ↔
      ∀ x (hx : x ∈ A), 0 ≤ discreteEigenvalue G 1 le_rfl x (hdeg x hx) u := by
  constructor
  · intro hconv x hx
    obtain ⟨y, hy, z, hz, hyz, hEq⟩ := exists_pair_orderStatAvg_one_eq G x (hdeg x hx) u
    rw [discreteEigenvalue_eq_sub, hEq]
    linarith [hconv x hx y hy z hz hyz]
  · intro hpos x hx y hy z hz hyz
    have h1 := hpos x hx
    rw [discreteEigenvalue_eq_sub] at h1
    linarith [orderStatAvg_one_le_avg G x (hdeg x hx) u hy hz hyz]

/-- Strict graph convexity on `A` is equivalent to positivity of the smallest discrete eigenvalue
$\lambda_1[u](x) > 0$ on `A` (when every vertex in `A` has at least two neighbors). -/
theorem isStrictlyGraphConvexOn_iff_discreteEigenvalue_one_pos
    (G : SimpleGraph V) [∀ x, Fintype (G.neighborSet x)]
    (A : Set V) (hdeg : ∀ x ∈ A, 2 ≤ (G.neighborFinset x).card) (u : V → ℝ) :
    IsStrictlyGraphConvexOn G A u ↔
      ∀ x (hx : x ∈ A), 0 < discreteEigenvalue G 1 le_rfl x (hdeg x hx) u := by
  constructor
  · intro hconv x hx
    obtain ⟨y, hy, z, hz, hyz, hEq⟩ := exists_pair_orderStatAvg_one_eq G x (hdeg x hx) u
    rw [discreteEigenvalue_eq_sub, hEq]
    linarith [hconv x hx y hy z hz hyz]
  · intro hpos x hx y hy z hz hyz
    have h1 := hpos x hx
    rw [discreteEigenvalue_eq_sub] at h1
    linarith [orderStatAvg_one_le_avg G x (hdeg x hx) u hy hz hyz]

/-- Graph convexity on `A` is equivalent to nonnegativity of all discrete eigenvalues
$\lambda_{i+1}[u](x) \ge 0$ on `A`. -/
theorem isGraphConvexOn_iff_forall_discreteEigenvalue_nonneg
    (G : SimpleGraph V) [∀ x, Fintype (G.neighborSet x)]
    (A : Set V) {d : ℕ} (hd : 1 ≤ d) (hdeg : ∀ x ∈ A, (G.neighborFinset x).card = 2 * d)
    (u : V → ℝ) :
    IsGraphConvexOn G A u ↔
      ∀ x (hx : x ∈ A) (i : Fin d),
        0 ≤ discreteEigenvalue G (i.1 + 1) (by omega) x
          (by have := hdeg x hx; omega) u := by
  have h2 : ∀ x ∈ A, 2 ≤ (G.neighborFinset x).card := fun x hx ↦ by
    have := hdeg x hx; omega
  rw [isGraphConvexOn_iff_discreteEigenvalue_one_nonneg G A h2 u]
  constructor
  · intro h1 x hx i
    have hle := discreteEigenvalue_mono_index G (k₁ := 1) (k₂ := i.1 + 1) le_rfl
      (by omega) x (by have := hdeg x hx; omega) u
    exact (h1 x hx).trans hle
  · intro hall x hx
    exact hall x hx ⟨0, by omega⟩

/-- Strict graph convexity on `A` is equivalent to positivity of all discrete eigenvalues
$\lambda_{i+1}[u](x) > 0$ on `A`. -/
theorem isStrictlyGraphConvexOn_iff_forall_discreteEigenvalue_pos
    (G : SimpleGraph V) [∀ x, Fintype (G.neighborSet x)]
    (A : Set V) {d : ℕ} (hd : 1 ≤ d)
    (hdeg : ∀ x ∈ A, (G.neighborFinset x).card = 2 * d) (u : V → ℝ) :
    IsStrictlyGraphConvexOn G A u ↔
      ∀ x (hx : x ∈ A) (i : Fin d),
        0 < discreteEigenvalue G (i.1 + 1) (by omega) x
          (by have := hdeg x hx; omega) u := by
  have h2 : ∀ x ∈ A, 2 ≤ (G.neighborFinset x).card := fun x hx ↦ by
    have := hdeg x hx; omega
  rw [isStrictlyGraphConvexOn_iff_discreteEigenvalue_one_pos G A h2 u]
  constructor
  · intro h1 x hx i
    have hle := discreteEigenvalue_mono_index G (k₁ := 1) (k₂ := i.1 + 1) le_rfl
      (by omega) x (by have := hdeg x hx; omega) u
    exact lt_of_lt_of_le (h1 x hx) hle
  · intro hall x hx
    exact hall x hx ⟨0, by omega⟩

/-- The discrete Monge–Ampère operator at vertex `x` with `2 * d` neighbors:
$$\mathcal{M}[u](x) = \prod_{i=0}^{d-1} \lambda_{i+1}[u](x).$$ -/
noncomputable def graphMongeAmpere (G : SimpleGraph V)
    (d : ℕ) (x : V) [Fintype (G.neighborSet x)]
    (hdeg : (G.neighborFinset x).card = 2 * d) (u : V → ℝ) : ℝ :=
  ∏ i : Fin d, discreteEigenvalue G (i.1 + 1) (by omega) x (by omega) u

/-- Definitional unfolding of `graphMongeAmpere`. -/
theorem graphMongeAmpere_def (G : SimpleGraph V)
    (d : ℕ) (x : V) [Fintype (G.neighborSet x)]
    (hdeg : (G.neighborFinset x).card = 2 * d) (u : V → ℝ) :
    graphMongeAmpere G d x hdeg u =
      ∏ i : Fin d, discreteEigenvalue G (i.1 + 1) (by omega) x (by omega) u :=
  rfl

/-- `graphMongeAmpere` is strictly positive at `x` for any strictly graph-convex function. -/
theorem graphMongeAmpere_pos_of_isStrictlyGraphConvexOn (G : SimpleGraph V)
    [∀ y, Fintype (G.neighborSet y)] {A : Set V} {d : ℕ} (hd : 1 ≤ d)
    (hdeg : ∀ y ∈ A, (G.neighborFinset y).card = 2 * d)
    {u : V → ℝ} (hconv : IsStrictlyGraphConvexOn G A u) {x : V} (hx : x ∈ A) :
    0 < graphMongeAmpere G d x (hdeg x hx) u := by
  unfold graphMongeAmpere
  refine Finset.prod_pos fun i _ ↦ ?_
  exact (isStrictlyGraphConvexOn_iff_forall_discreteEigenvalue_pos G A hd hdeg u).mp hconv x hx i

end GraphOperators

end Papers.arxiv_2608_22580
