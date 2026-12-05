module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrey Shapiro, "A linear upper bound on
   zero-sum Ramsey numbers of $d$-degenerate graphs in $\mathbb{Z}_p$", arXiv:2604.10864,
   https://arxiv.org/abs/2604.10864. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_10864.Defs
public import Mathlib.Data.ZMod.Defs
public import Mathlib.Data.Nat.Prime.Defs

import Mathlib.Data.List.Sort
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Process 1: Embedding Dichotomy, Remaining Bound, and Regularity (`arXiv:2604.10864`)

This module formalizes the first half of the proof of the main embedding lemma
(`\ref{lem:embedding}`, Section 3.2, lines 369–447) from Andrey Shapiro's paper *"A linear upper
bound on zero-sum Ramsey numbers of $d$-degenerate graphs in $\mathbb{Z}_p$"* (`arXiv:2604.10864`,
`main.tex`) under standard Lean axioms:

1. **Claim 3.3** (`processOne_remaining_card_ge`, lines 400–428): at any stopping index
   $\tau \le t'$ of Process 1 with $k' = k_\tau - 1$, the remaining vertex set satisfies
   $|R(\tau)| \ge n + p + (2 + 3d) k'$.
2. **Remark 3.4** (`remark_color_diff_eq`, `\ref{rem:C-C}`, lines 432–434): if
   $w \mapsto c(wu) + \mathcal{C}_i(w)$ is constant on $R(\tau) \setminus L_u$ for all $i \in I_u$,
   then $\mathcal{C}_i(w) - \mathcal{C}_i(w') = \mathcal{C}_j(w) - \mathcal{C}_j(w')$ for all
   $i, j \in I_u$ and $w, w' \in R(\tau) \setminus L_u$.
3. **Claim 3.5** (`exists_regular_index_set_of_blocked`, lines 437–447): whenever $u \in R(\tau)$ is
   blocked for $k_\tau$ disjoint color-distinct pairs, there exist $I_u \subseteq [k]$ and
   $L_u \subseteq R(\tau)$ with $u \in L_u$, $|L_u| = k_\tau$, $|I_u| > k/2$, and
   $w \mapsto c(wu) + \mathcal{C}_i(w)$ constant on $R(\tau) \setminus L_u$ for all $i \in I_u$.
4. **Process 1 Dichotomy** (`processOne_dichotomy`, lines 371–447): either Process 1 produces the
   desired injections $f : V(G) \setminus J \hookrightarrow R$ and $h, h' : J \hookrightarrow R$
   with at least $p$ color-distinct vertices in $J$, or it stops at some $\tau$ yielding
   $R(\tau)$, $k \in [1, 2p]$, $k' < p$, vertex colorings $\mathcal{C}_i$, and regular index sets
   $I_u$ and exception sets $L_u$ for every $u \in R(\tau)$.

## Main declarations

- `Papers.arxiv_2604_10864.processOne_remaining_card_ge`
- `Papers.arxiv_2604_10864.remark_color_diff_eq`
- `Papers.arxiv_2604_10864.exists_regular_index_set_of_blocked`
- `Papers.arxiv_2604_10864.processOne_dichotomy`

## Source correspondence

- `main.tex` (`arXiv:2604.10864`):
  - Section 3.2, Claim 3.3 (lines 400–428): `processOne_remaining_card_ge`.
  - Section 3.2, Remark 3.4 `\ref{rem:C-C}` (lines 432–434): `remark_color_diff_eq`.
  - Section 3.2, Claim 3.5 (lines 437–447): `exists_regular_index_set_of_blocked`.
  - Section 3.2, Process 1 (lines 371–447): `processOne_dichotomy`.

## Formalization Notes

None in this module; see `Papers/arxiv_2604_10864/Errata.lean` for the `\ref{lem:mono}` boundary
counterexample.
-/

public section

namespace Papers.arxiv_2604_10864

open SimpleGraph
open scoped Finset

/-! ### Private Finset and Injectivity Glue Helpers -/

section GlueHelpers

/-- Updating an injective map on `A` at a fresh point `a ∉ A` with a fresh value `b ∉ U`
preserves injectivity on `insert a A`. -/
private theorem injOn_update_of_notMem {α β : Type*} [DecidableEq α]
    {A : Finset α} {U : Finset β} {f : α → β} {a : α} {b : β}
    (ha : a ∉ A) (hf : Set.InjOn f A) (hfU : ∀ x ∈ A, f x ∈ U) (hb : b ∉ U) :
    Set.InjOn (Function.update f a b) (insert a A : Finset α) := by
  intro x hx y hy hEq; rw [Finset.mem_coe, Finset.mem_insert] at hx hy
  rcases hx with rfl | hx <;> rcases hy with rfl | hy
  · rfl
  · rw [Function.update_self, Function.update_of_ne (fun h ↦ ha (h ▸ hy) : y ≠ x)] at hEq
    exact False.elim (hb (hEq ▸ hfU y hy))
  · rw [Function.update_self, Function.update_of_ne (fun h ↦ ha (h ▸ hx) : x ≠ y)] at hEq
    exact False.elim (hb (hEq.symm ▸ hfU x hx))
  · rw [Function.update_of_ne (fun h ↦ ha (h ▸ hx) : x ≠ a),
      Function.update_of_ne (fun h ↦ ha (h ▸ hy) : y ≠ a)] at hEq
    exact hf hx hy hEq

/-- Gluing two injective maps `f` on `A` (into `U`) and `g` on `B` (disjoint from `U`) produces an
injective map on `A ∪ B`. -/
private theorem injOn_dite_union {α β : Type*} [DecidableEq α]
    {A B : Finset α} {U : Finset β} {f : α → β} {g : (x : α) → x ∈ B → β}
    (hAB : Disjoint A B) (hf : Set.InjOn f A)
    (hg : ∀ x (hx : x ∈ B) y (hy : y ∈ B), g x hx = g y hy → x = y)
    (hfU : ∀ x ∈ A, f x ∈ U) (hgU : ∀ x (hx : x ∈ B), g x hx ∉ U) :
    Set.InjOn (fun x ↦ if hx : x ∈ B then g x hx else f x) (A ∪ B : Finset α) := by
  intro x hx y hy hEq; rw [Finset.mem_coe, Finset.mem_union] at hx hy
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · have h1 := Finset.disjoint_left.mp hAB hx; have h2 := Finset.disjoint_left.mp hAB hy
    simp only [h1, h2, ↓reduceDIte] at hEq; exact hf hx hy hEq
  · have h1 := Finset.disjoint_left.mp hAB hx
    simp only [h1, hy, ↓reduceDIte] at hEq; exact False.elim (hgU y hy (hEq ▸ hfU x hx))
  · have h2 := Finset.disjoint_left.mp hAB hy
    simp only [hx, h2, ↓reduceDIte] at hEq; exact False.elim (hgU x hx (hEq.symm ▸ hfU y hy))
  · simp only [hx, hy, ↓reduceDIte] at hEq; exact hg x hx y hy hEq

/-- Gluing two injective maps on `B` (into `U`) and its complement (outside `U`) yields a global
injection. -/
private theorem injective_dite_mem {α β : Type*}
    {B : Finset α} {U : Finset β} {f : (x : α) → x ∈ B → β} {g : (x : α) → x ∉ B → β}
    [DecidablePred (· ∈ B)]
    (hf : ∀ x (hx : x ∈ B) y (hy : y ∈ B), f x hx = f y hy → x = y)
    (hg : ∀ x (hx : x ∉ B) y (hy : y ∉ B), g x hx = g y hy → x = y)
    (hfU : ∀ x (hx : x ∈ B), f x hx ∈ U) (hgU : ∀ x (hx : x ∉ B), g x hx ∉ U) :
    Function.Injective (fun x ↦ if hx : x ∈ B then f x hx else g x hx) := by
  intro x y hEq; by_cases hx : x ∈ B <;> by_cases hy : y ∈ B
  · simp only [hx, hy, ↓reduceDIte] at hEq; exact hf x hx y hy hEq
  · simp only [hx, hy, ↓reduceDIte] at hEq; exact False.elim (hgU y hy (hEq ▸ hfU x hx))
  · simp only [hx, hy, ↓reduceDIte] at hEq; exact False.elim (hgU x hx (hEq.symm ▸ hfU y hy))
  · simp only [hx, hy, ↓reduceDIte] at hEq; exact hg x hx y hy hEq

/-- Splitting a prefix sum `∑ j ≤ x, f j` into `(∑ j < x, f j) + f x`. -/
private theorem sum_filter_le_eq_add {t : ℕ} (f : Fin t → ℕ) (x : Fin t) :
    (∑ j ∈ Finset.univ.filter (· ≤ x), f j) =
      (∑ j ∈ Finset.univ.filter (· < x), f j) + f x := by
  have hfilt : Finset.univ.filter (· ≤ x) = insert x (Finset.univ.filter (· < x)) := by
    ext j; simp [le_iff_lt_or_eq, or_comm]
  rw [hfilt, Finset.sum_insert (by simp), add_comm]

/-- Cardinality of `{j : Fin t | j < τ}` equals `τ.1`. -/
private theorem card_filter_lt_fin {t : ℕ} (τ : Fin t) :
    #(Finset.univ.filter (· < τ)) = τ.1 := by
  have hbij : #(Finset.univ.filter (· < τ)) = #(Finset.range τ.1) := by
    refine Finset.card_bij (fun j _ ↦ j.1)
      (fun _ hj ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hj).2) (fun _ _ _ _ h ↦ Fin.ext h)
      fun m hm ↦ ⟨⟨m, by have := Finset.mem_range.mp hm; omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hm⟩, rfl⟩
  rw [hbij, Finset.card_range]

/-- Cardinality of `{j : Fin t | j ≤ τ}` equals `τ.1 + 1`. -/
private theorem card_filter_le_fin {t : ℕ} (τ : Fin t) :
    #(Finset.univ.filter (· ≤ τ)) = τ.1 + 1 := by
  have hfilt : Finset.univ.filter (· ≤ τ) = insert τ (Finset.univ.filter (· < τ)) := by
    ext j; simp [le_iff_lt_or_eq, or_comm]
  rw [hfilt, Finset.card_insert_of_notMem (by simp), card_filter_lt_fin]

end GlueHelpers

/-! ### Arithmetic Helpers and Remaining-Set Cardinality Bound -/

section ClaimRemaining

/-- Key integer inequality for the `r ≥ 2` remaining-set bound:
`4 * d * p ≤ r * ((3 * d - 1) * (p - k') + 3)`. -/
private theorem mul_bound_of_two_le {d p r k' : ℕ}
    (hd : 1 ≤ d) (h2d : 2 * d < p) (hr2 : 2 ≤ r) (hrp : r ≤ 2 * p)
    (hk' : k' + 1 ≤ (r + 1) / 2) :
    4 * d * p ≤ r * ((3 * d - 1) * (p - k') + 3) := by
  have h3d1 : 1 ≤ 3 * d := by omega
  rcases Nat.even_or_odd r with ⟨a, rfl⟩ | ⟨a, rfl⟩
  · have ha1 : 1 ≤ a := by omega
    have hap : a ≤ p := by omega
    have hk'a : k' + 1 ≤ a := by omega
    have hstep : 2 * d * p ≤ a * ((3 * d - 1) * (p - a + 1)) := by
      zify [h3d1, hap]
      have hid : (a : ℤ) * ((3 * (d : ℤ) - 1) * ((p : ℤ) - (a : ℤ) + 1)) -
          2 * (d : ℤ) * (p : ℤ) =
          (3 * (d : ℤ) - 1) * ((a : ℤ) - 1) * ((p : ℤ) - (a : ℤ)) +
          ((d : ℤ) - 1) * (p : ℤ) := by ring
      have h1 : (0 : ℤ) ≤ (3 * (d : ℤ) - 1) * ((a : ℤ) - 1) * ((p : ℤ) - (a : ℤ)) :=
        mul_nonneg (mul_nonneg (by omega) (by omega)) (by omega)
      have h2 : (0 : ℤ) ≤ ((d : ℤ) - 1) * (p : ℤ) := mul_nonneg (by omega) (by omega)
      linarith
    have hmono : a * ((3 * d - 1) * (p - a + 1)) ≤ a * ((3 * d - 1) * (p - k') + 3) :=
      Nat.mul_le_mul_left a (le_trans (Nat.mul_le_mul_left _ (by omega)) (Nat.le_add_right _ 3))
    have h2a : (a + a) * ((3 * d - 1) * (p - k') + 3) =
        2 * (a * ((3 * d - 1) * (p - k') + 3)) := by ring
    have h4dp : 4 * d * p = 2 * (2 * d * p) := by ring
    omega
  · have ha1 : 1 ≤ a := by omega
    have hap : a ≤ p - 1 := by omega
    have hk'a : k' ≤ a := by omega
    have hstep : 4 * d * p ≤ (2 * a + 1) * ((3 * d - 1) * (p - a) + 1) := by
      zify [h3d1, show a ≤ p by omega]
      set dz : ℤ := (d : ℤ); set pz : ℤ := (p : ℤ); set az : ℤ := (a : ℤ)
      have hdz : 1 ≤ dz := by omega
      have hpz : 2 * dz + 1 ≤ pz := by omega
      have hf1 : 0 ≤ (5 * dz - 3) * pz - 9 * dz + 6 := by nlinarith only [hdz, hpz]
      have hf2 : 0 ≤ 2 * dz * pz - 3 * dz := by nlinarith only [hdz, hpz]
      have hquad : 0 ≤ 2 * (3 * dz - 1) * (pz - 2) * (az - 1) * (pz - 1 - az) :=
        mul_nonneg (mul_nonneg (mul_nonneg (by omega) (by omega)) (by omega)) (by omega)
      have hid : (pz - 2) * ((2 * az + 1) * ((3 * dz - 1) * (pz - az) + 1) - 4 * dz * pz) =
          (pz - 1 - az) * ((5 * dz - 3) * pz - 9 * dz + 6) + (az - 1) * (2 * dz * pz - 3 * dz) +
          2 * (3 * dz - 1) * (pz - 2) * (az - 1) * (pz - 1 - az) := by ring
      have hprod : 0 ≤ (pz - 2) *
          ((2 * az + 1) * ((3 * dz - 1) * (pz - az) + 1) - 4 * dz * pz) := by
        rw [hid]
        have := mul_nonneg (show 0 ≤ pz - 1 - az by omega) hf1
        have := mul_nonneg (show 0 ≤ az - 1 by omega) hf2; linarith
      have hp2 : 0 < pz - 2 := by omega
      nlinarith only [hprod, hp2]
    refine le_trans hstep (Nat.mul_le_mul_left _ ?_)
    have := Nat.mul_le_mul_left (3 * d - 1) (show p - a ≤ p - k' by omega); omega

/-- Every block `ω(j) = {v ∈ J : ℓ(v) = j}` has size at most `relDegree G (u j) J`. -/
private theorem card_lastBlock_le_relDegree
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {J : Finset V} {t : ℕ} (u : Fin t → V) (ℓ : J → Fin t)
    (hℓ_adj : ∀ v : J, G.Adj v.1 (u (ℓ v))) (j : Fin t) :
    #(Finset.univ.filter fun v : J ↦ ℓ v = j) ≤ relDegree G (u j) J := by
  rw [relDegree_def, ← Finset.card_image_of_injective _
    (Subtype.val_injective : Function.Injective (Subtype.val : J → V))]
  refine Finset.card_le_card fun x hx ↦ ?_
  rcases Finset.mem_image.mp hx with ⟨v, hv, rfl⟩
  exact Finset.mem_inter.mpr
    ⟨(G.mem_neighborFinset (u j) v.1).mpr ((Finset.mem_filter.mp hv).2 ▸ hℓ_adj v).symm, v.2⟩

/-- Double-counting bound on relative degrees between an indexed subset `S` of `U` and a subset `K`
of `J`: `∑ j ∈ S, relDegree G (u j) (K.image Subtype.val) ≤ 2 * d * #K`. -/
private theorem sum_relDegree_le_two_mul_deg
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {d t : ℕ} {J : Finset V} (hJ_deg : ∀ v ∈ J, 1 ≤ G.degree v ∧ G.degree v ≤ 2 * d)
    (u : Fin t → V) (hu_inj : Function.Injective u)
    (hu_mem : ∀ j : Fin t, u j ∈ J.biUnion (fun v ↦ G.neighborFinset v))
    (S : Finset (Fin t)) (K : Finset J) :
    ∑ j ∈ S, relDegree G (u j) (K.image Subtype.val) ≤ 2 * d * #K := by
  set U := J.biUnion (fun v ↦ G.neighborFinset v)
  have hsub : S.image u ⊆ U := fun x hx ↦ by
    rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩; exact hu_mem j
  calc ∑ j ∈ S, relDegree G (u j) (K.image Subtype.val)
      = ∑ x ∈ S.image u, relDegree G x (K.image Subtype.val) := by
          rw [Finset.sum_image (fun _ _ _ _ h ↦ hu_inj h)]
    _ ≤ ∑ x ∈ U, relDegree G x (K.image Subtype.val) := Finset.sum_le_sum_of_subset hsub
    _ = ∑ v ∈ K.image Subtype.val, relDegree G v U := sum_relDegree_comm G U (K.image Subtype.val)
    _ ≤ ∑ _v ∈ K.image Subtype.val, 2 * d := Finset.sum_le_sum fun v hv ↦ by
          rcases Finset.mem_image.mp hv with ⟨w, _, rfl⟩
          exact le_trans (relDegree_le_degree G w.1 U) (hJ_deg w.1 w.2).2
    _ = #(K.image Subtype.val) * (2 * d) := Finset.sum_const_nat fun _ _ ↦ rfl
    _ = 2 * d * #K := by rw [Finset.card_image_of_injective _ Subtype.val_injective, mul_comm]

/-- Degree-one branch of the remaining-set bound: `#Y + #J_before + ψ(τ) ≤ (2 + 3 * d) * p`. -/
private theorem removed_bound_case_one
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {d p t : ℕ} (hd : 1 ≤ d) {J : Finset V} (hJ_card : #J = 2 * p)
    (hJ_deg : ∀ v ∈ J, 1 ≤ G.degree v ∧ G.degree v ≤ 2 * d)
    (u : Fin t → V) (hu_inj : Function.Injective u)
    (hu_mem : ∀ j : Fin t, u j ∈ J.biUnion (fun v ↦ G.neighborFinset v))
    (hu_anti : ∀ j₁ j₂ : Fin t, j₁ ≤ j₂ → relDegree G (u j₂) J ≤ relDegree G (u j₁) J)
    (ℓ : J → Fin t)
    (hℓ_adj : ∀ v : J, G.Adj v.1 (u (ℓ v)))
    (hℓ_max : ∀ (v : J) (j : Fin t), G.Adj v.1 (u j) → j ≤ ℓ v)
    (t' τ : Fin t) (hτ_le : τ ≤ t')
    (ht'_lt : (∑ j ∈ Finset.univ.filter (· < t'),
      (#(Finset.univ.filter fun v : J ↦ ℓ v = j) + 1) / 2) < p)
    (ht'_ge : p ≤ ∑ j ∈ Finset.univ.filter (· ≤ t'),
      (#(Finset.univ.filter fun v : J ↦ ℓ v = j) + 1) / 2)
    (hr1 : relDegree G (u τ) J = 1) :
    #(Finset.univ.filter fun j : Fin t ↦ j < τ ∧ ∃ v : J, ℓ v ≤ t' ∧ G.Adj v.1 (u j)) +
    #(Finset.univ.filter fun v : J ↦ ℓ v < τ) +
    (∑ j ∈ Finset.univ.filter (· < τ),
      (#(Finset.univ.filter fun v : J ↦ ℓ v = j) + 1) / 2) ≤ (2 + 3 * d) * p := by
  let ω : Fin t → Finset J := fun j ↦ Finset.univ.filter fun v : J ↦ ℓ v = j
  let Y : Finset (Fin t) :=
    Finset.univ.filter fun j : Fin t ↦ j < τ ∧ ∃ v : J, ℓ v ≤ t' ∧ G.Adj v.1 (u j)
  change (∑ j ∈ Finset.univ.filter (· < t'), (#(ω j) + 1) / 2) < p at ht'_lt
  change p ≤ ∑ j ∈ Finset.univ.filter (· ≤ t'), (#(ω j) + 1) / 2 at ht'_ge
  have hcardJ : #(Finset.univ : Finset J) = 2 * p := by
    rw [Finset.card_univ, Fintype.card_coe, hJ_card]
  have ht'_split := sum_filter_le_eq_add (fun j ↦ (#(ω j) + 1) / 2) t'
  have hωt'_le1 : #(ω t') ≤ 1 := by
    have h1 : #(ω t') ≤ relDegree G (u t') J := card_lastBlock_le_relDegree u ℓ hℓ_adj t'
    have h2 := hu_anti τ t' hτ_le; omega
  have hpsi_t'_eq_p : ∑ j ∈ Finset.univ.filter (· ≤ t'), (#(ω j) + 1) / 2 = p := by omega
  let Z1 : Finset J := Finset.univ.filter fun v : J ↦ ℓ v ≤ t' ∧ #(ω (ℓ v)) = 1
  let Z2 : Finset J := Finset.univ.filter fun v : J ↦ ℓ v ≤ t' ∧ 2 ≤ #(ω (ℓ v))
  let Z1' : Finset J := Finset.univ.filter fun v : J ↦ t' < ℓ v
  have hdisj12 : Disjoint Z1 Z2 := Finset.disjoint_left.mpr fun v h1 h2 ↦ by
    simp only [Z1, Z2, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
  have hdisj12_1' : Disjoint (Z1 ∪ Z2) Z1' := Finset.disjoint_left.mpr fun v h12 h1' ↦ by
    simp only [Z1, Z2, Z1', Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and] at h12 h1'
    rcases h12 with ⟨h, _⟩ | ⟨h, _⟩ <;> exact (not_lt_of_ge h) h1'
  have hunion_J : Z1 ∪ Z2 ∪ Z1' = Finset.univ := by
    ext v; simp only [Z1, Z2, Z1', Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and, iff_true]
    by_cases hv : ℓ v ≤ t'
    · have hpos : 1 ≤ #(ω (ℓ v)) := Finset.card_pos.mpr ⟨v, by simp [ω]⟩
      by_cases h1 : #(ω (ℓ v)) = 1
      · exact Or.inl (Or.inl ⟨hv, h1⟩)
      · exact Or.inl (Or.inr ⟨hv, by omega⟩)
    · exact Or.inr (lt_of_not_ge hv)
  have hcard_Z : #Z1 + #Z2 + #Z1' = 2 * p := by
    rw [← Finset.card_union_of_disjoint hdisj12, ← Finset.card_union_of_disjoint hdisj12_1',
      hunion_J, hcardJ]
  have h2Z1_Z2 : 2 * #Z1 + #Z2 ≤ 2 * p := by
    let S1 := Finset.univ.filter fun j : Fin t ↦ j ≤ t' ∧ #(ω j) = 1
    let S2 := Finset.univ.filter fun j : Fin t ↦ j ≤ t' ∧ 2 ≤ #(ω j)
    have hω_pw : ∀ S : Finset (Fin t), (S : Set (Fin t)).PairwiseDisjoint ω :=
      fun _ _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun _ h1 h2 ↦
        hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    have hZ1_eq : Z1 = S1.biUnion ω := by
      ext v; simp only [Z1, S1, ω, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
      exact ⟨fun h ↦ ⟨ℓ v, h, rfl⟩, fun ⟨_, h, he⟩ ↦ he ▸ h⟩
    have hZ2_eq : Z2 = S2.biUnion ω := by
      ext v; simp only [Z2, S2, ω, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
      exact ⟨fun h ↦ ⟨ℓ v, h, rfl⟩, fun ⟨_, h, he⟩ ↦ he ▸ h⟩
    have hdisjS : Disjoint S1 S2 := Finset.disjoint_left.mpr fun j h1 h2 ↦ by
      simp only [S1, S2, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
    have hsubS : S1 ∪ S2 ⊆ Finset.univ.filter (· ≤ t') := fun j hj ↦ by
      simp only [S1, S2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      rcases hj with ⟨h, _⟩ | ⟨h, _⟩ <;> exact h
    rw [hZ1_eq, hZ2_eq, Finset.card_biUnion (hω_pw S1), Finset.card_biUnion (hω_pw S2),
      Finset.mul_sum]
    calc (∑ j ∈ S1, 2 * #(ω j)) + ∑ j ∈ S2, #(ω j)
        ≤ (∑ j ∈ S1, 2 * ((#(ω j) + 1) / 2)) + ∑ j ∈ S2, 2 * ((#(ω j) + 1) / 2) :=
            add_le_add (Finset.sum_le_sum fun j hj ↦ by
              have : #(ω j) = 1 := (Finset.mem_filter.mp hj).2.2; omega)
              (Finset.sum_le_sum fun _ _ ↦ by omega)
      _ = ∑ j ∈ S1 ∪ S2, 2 * ((#(ω j) + 1) / 2) := (Finset.sum_union hdisjS).symm
      _ ≤ ∑ j ∈ Finset.univ.filter (· ≤ t'), 2 * ((#(ω j) + 1) / 2) :=
            Finset.sum_le_sum_of_subset hsubS
      _ = 2 * ∑ j ∈ Finset.univ.filter (· ≤ t'), (#(ω j) + 1) / 2 := (Finset.mul_sum ..).symm
      _ = 2 * p := by rw [hpsi_t'_eq_p]
  let Y1 : Finset (Fin t) := Y.filter fun j ↦ ∃ v ∈ Z1, G.Adj v.1 (u j)
  let Y2 : Finset (Fin t) := Y.filter fun j ↦ ¬ ∃ v ∈ Z1, G.Adj v.1 (u j)
  have hY_card : #Y = #Y1 + #Y2 := (Finset.card_filter_add_card_filter_not _).symm
  have hY1_le : #Y1 ≤ 2 * d * #Z1 := calc
    #Y1 = ∑ _j ∈ Y1, 1 := by simp
    _ ≤ ∑ j ∈ Y1, relDegree G (u j) (Z1.image Subtype.val) := Finset.sum_le_sum fun j hj ↦ by
          rcases (Finset.mem_filter.mp hj).2 with ⟨v, hvZ1, hadj⟩; rw [relDegree_def]
          exact Finset.card_pos.mpr ⟨v.1, Finset.mem_inter.mpr
            ⟨(G.mem_neighborFinset (u j) v.1).mpr hadj.symm, Finset.mem_image.mpr ⟨v, hvZ1, rfl⟩⟩⟩
    _ ≤ 2 * d * #Z1 := sum_relDegree_le_two_mul_deg hJ_deg u hu_inj hu_mem Y1 Z1
  have h2Y2_le : 2 * #Y2 ≤ 2 * (d * (#Z2 + #Z1')) := by
    have hdisj2_1' : Disjoint Z2 Z1' := Finset.disjoint_left.mpr fun v h2 h1' ↦ by
      simp only [Z2, Z1', Finset.mem_filter, Finset.mem_univ, true_and] at h2 h1'
      exact (not_lt_of_ge h2.1) h1'
    calc 2 * #Y2 = ∑ _j ∈ Y2, 2 := by simp [mul_comm]
      _ ≤ ∑ j ∈ Y2, relDegree G (u j) ((Z2 ∪ Z1').image Subtype.val) :=
            Finset.sum_le_sum fun j hj ↦ by
              have hnoZ1 : ¬ ∃ v ∈ Z1, G.Adj v.1 (u j) := (Finset.mem_filter.mp hj).2
              rcases (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2.2 with ⟨v, hvt', hadj⟩
              have hv_pos : 1 ≤ #(ω (ℓ v)) := Finset.card_pos.mpr ⟨v, by simp [ω]⟩
              have hv_ne1 : #(ω (ℓ v)) ≠ 1 := fun h1 ↦
                hnoZ1 ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvt', h1⟩, hadj⟩
              have hdegJ : 2 ≤ relDegree G (u j) J := by
                have h1 : #(ω (ℓ v)) ≤ relDegree G (u (ℓ v)) J :=
                  card_lastBlock_le_relDegree u ℓ hℓ_adj (ℓ v)
                have h2 := hu_anti j (ℓ v) (hℓ_max v j hadj); omega
              have hsub : G.neighborFinset (u j) ∩ J ⊆
                  G.neighborFinset (u j) ∩ (Z2 ∪ Z1').image Subtype.val := fun x hx ↦ by
                rcases Finset.mem_inter.mp hx with ⟨hxN, hxJ⟩; refine Finset.mem_inter.mpr ⟨hxN, ?_⟩
                have hx_notZ1 : (⟨x, hxJ⟩ : J) ∉ Z1 := fun hm ↦
                  hnoZ1 ⟨⟨x, hxJ⟩, hm, ((G.mem_neighborFinset (u j) x).mp hxN).symm⟩
                have hall : (⟨x, hxJ⟩ : J) ∈ Z1 ∪ Z2 ∪ Z1' := by rw [hunion_J]; simp
                simp only [Finset.mem_union] at hall
                exact Finset.mem_image.mpr ⟨⟨x, hxJ⟩, Finset.mem_union.mpr (by tauto), rfl⟩
              rw [relDegree_def] at hdegJ ⊢; exact le_trans hdegJ (Finset.card_le_card hsub)
      _ ≤ 2 * d * #(Z2 ∪ Z1') := sum_relDegree_le_two_mul_deg hJ_deg u hu_inj hu_mem Y2 (Z2 ∪ Z1')
      _ = 2 * (d * (#Z2 + #Z1')) := by rw [Finset.card_union_of_disjoint hdisj2_1', mul_assoc]
  have hY_le : #Y ≤ 2 * d * p + d * #Z1 := by
    have hY2_le : #Y2 ≤ d * (#Z2 + #Z1') := Nat.le_of_mul_le_mul_left h2Y2_le (by omega)
    have hY1_eq : 2 * d * #Z1 = d * #Z1 + d * #Z1 := by ring
    have hmul : d * (#Z2 + #Z1') + d * #Z1 = 2 * d * p := by
      have hsum : #Z1 + (#Z2 + #Z1') = 2 * p := by omega
      calc d * (#Z2 + #Z1') + d * #Z1 = d * (#Z1 + (#Z2 + #Z1')) := by ring
        _ = d * (2 * p) := by rw [hsum]
        _ = 2 * d * p := by ring
    omega
  have hJbefore_le : #(Finset.univ.filter fun v : J ↦ ℓ v < τ) ≤ #Z1 + #Z2 := by
    rw [← Finset.card_union_of_disjoint hdisj12]
    refine Finset.card_le_card fun v hv ↦
      (Finset.mem_union.mp (by rw [hunion_J]; simp)).resolve_right ?_
    simp only [Z1', Finset.mem_filter, Finset.mem_univ, true_and]
    exact not_lt_of_ge (le_of_lt (lt_of_lt_of_le (Finset.mem_filter.mp hv).2 hτ_le))
  have hpsi_le : (∑ j ∈ Finset.univ.filter (· < τ), (#(ω j) + 1) / 2) ≤ p :=
    le_trans (Finset.sum_le_sum_of_subset fun j hj ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_lt_of_le (Finset.mem_filter.mp hj).2 hτ_le⟩)
      (le_of_lt ht'_lt)
  have hdmul : (d - 1) * #Z1 ≤ (d - 1) * p := Nat.mul_le_mul_left (d - 1) (by omega)
  have hcomb : (d + 1) * #Z1 + #Z2 ≤ (d + 1) * p := by
    have h1 : (d + 1) * #Z1 = (d - 1) * #Z1 + 2 * #Z1 := by zify [hd]; ring
    have h2 : (d + 1) * p = (d - 1) * p + 2 * p := by zify [hd]; ring
    omega
  have htotal_eq : (2 * d * p + d * #Z1) + (#Z1 + #Z2) + p =
      (2 * d + 1) * p + ((d + 1) * #Z1 + #Z2) := by ring
  have hrhs_eq : (2 + 3 * d) * p = (2 * d + 1) * p + (d + 1) * p := by ring
  change #Y + #(Finset.univ.filter fun v : J ↦ ℓ v < τ) +
    (∑ j ∈ Finset.univ.filter (· < τ), (#(ω j) + 1) / 2) ≤ (2 + 3 * d) * p
  omega

/-- At any stopping index `τ ≤ t'` of Process 1 with nonempty last-neighbor block `ω(τ)`, the set
`R_tau` of remaining vertices satisfies `Fintype.card V + p + (2 + 3 * d) * (k_tau - 1) ≤ #R_tau`.
-/
theorem processOne_remaining_card_ge
    {V R : Type*} [Fintype V] [Fintype R] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {d p t : ℕ} (h2d : 2 * d < p)
    {J : Finset V} (hJ_card : #J = 2 * p)
    (hJ_deg : ∀ v ∈ J, 1 ≤ G.degree v ∧ G.degree v ≤ 2 * d)
    (hR_card : Fintype.card V + (3 + 3 * d) * p ≤ Fintype.card R)
    (u : Fin t → V) (hu_inj : Function.Injective u)
    (hu_mem : ∀ j : Fin t, u j ∈ J.biUnion (fun v ↦ G.neighborFinset v))
    (hu_anti : ∀ j₁ j₂ : Fin t, j₁ ≤ j₂ → relDegree G (u j₂) J ≤ relDegree G (u j₁) J)
    (ℓ : J → Fin t)
    (hℓ_adj : ∀ v : J, G.Adj v.1 (u (ℓ v)))
    (hℓ_max : ∀ (v : J) (j : Fin t), G.Adj v.1 (u j) → j ≤ ℓ v)
    (t' τ : Fin t) (hτ_le : τ ≤ t')
    (ht'_lt : (∑ j ∈ Finset.univ.filter (· < t'),
      (#(Finset.univ.filter fun v : J ↦ ℓ v = j) + 1) / 2) < p)
    (ht'_ge : p ≤ ∑ j ∈ Finset.univ.filter (· ≤ t'),
      (#(Finset.univ.filter fun v : J ↦ ℓ v = j) + 1) / 2)
    (hω_ne : (Finset.univ.filter fun v : J ↦ ℓ v = τ).Nonempty)
    {k_tau : ℕ}
    (hk_tau : k_tau = if τ < t' then (#(Finset.univ.filter fun v : J ↦ ℓ v = τ) + 1) / 2
      else p - ∑ j ∈ Finset.univ.filter (· < t'),
        (#(Finset.univ.filter fun v : J ↦ ℓ v = j) + 1) / 2)
    {R_tau : Finset R}
    (hR_tau : Fintype.card R ≤ #R_tau +
      (#(Finset.univ.filter fun j : Fin t ↦ j < τ ∧ ∃ v : J, ℓ v ≤ t' ∧ G.Adj v.1 (u j)) +
       #(Finset.univ.filter fun v : J ↦ ℓ v < τ) +
       ∑ j ∈ Finset.univ.filter (· < τ),
         (#(Finset.univ.filter fun v : J ↦ ℓ v = j) + 1) / 2)) :
    Fintype.card V + p + (2 + 3 * d) * (k_tau - 1) ≤ #R_tau := by
  let ω : Fin t → Finset J := fun j ↦ Finset.univ.filter fun v : J ↦ ℓ v = j
  let Y : Finset (Fin t) :=
    Finset.univ.filter fun j : Fin t ↦ j < τ ∧ ∃ v : J, ℓ v ≤ t' ∧ G.Adj v.1 (u j)
  let J_before : Finset J := Finset.univ.filter fun v : J ↦ ℓ v < τ
  let ψ_tau : ℕ := ∑ j ∈ Finset.univ.filter (· < τ), (#(ω j) + 1) / 2
  change (∑ j ∈ Finset.univ.filter (· < t'), (#(ω j) + 1) / 2) < p at ht'_lt
  change p ≤ ∑ j ∈ Finset.univ.filter (· ≤ t'), (#(ω j) + 1) / 2 at ht'_ge
  change (ω τ).Nonempty at hω_ne
  change k_tau = if τ < t' then (#(ω τ) + 1) / 2
    else p - ∑ j ∈ Finset.univ.filter (· < t'), (#(ω j) + 1) / 2 at hk_tau
  change Fintype.card R ≤ #R_tau + (#Y + #J_before + ψ_tau) at hR_tau
  have hd : 1 ≤ d := by
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < #J)
    have hdv := hJ_deg v hv; omega
  have hcardJ : #(Finset.univ : Finset J) = 2 * p := by
    rw [Finset.card_univ, Fintype.card_coe, hJ_card]
  set r := relDegree G (u τ) J; set k := #(ω τ)
  have hk_pos : 1 ≤ k := Finset.card_pos.mpr hω_ne
  have hk_le_r : k ≤ r := card_lastBlock_le_relDegree u ℓ hℓ_adj τ
  have hr_le_2p : r ≤ 2 * p := hJ_card ▸ relDegree_le_card G (u τ) J
  have ht'_split := sum_filter_le_eq_add (fun j ↦ (#(ω j) + 1) / 2) t'
  have hk_tau_pos : 1 ≤ k_tau := by rw [hk_tau]; split_ifs <;> omega
  have hk_tau_le_half : k_tau ≤ (k + 1) / 2 := by
    rw [hk_tau]; split_ifs with hlt
    · exact le_rfl
    · have : k = #(ω t') := congrArg (fun x ↦ #(ω x)) (le_antisymm hτ_le (not_lt.mp hlt)); omega
  have hpsi_add : ψ_tau + k_tau ≤ p := by
    rw [hk_tau]; split_ifs with hlt
    · have hsub : insert τ (Finset.univ.filter (· < τ)) ⊆ Finset.univ.filter (· < t') :=
        fun j hj ↦ by
          simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
          exact hj.elim (fun h ↦ h ▸ hlt) fun h ↦ lt_trans h hlt
      have hle : ψ_tau + (#(ω τ) + 1) / 2 ≤
          ∑ j ∈ Finset.univ.filter (· < t'), (#(ω j) + 1) / 2 := calc
        ψ_tau + (#(ω τ) + 1) / 2
          = ∑ j ∈ insert τ (Finset.univ.filter (· < τ)), (#(ω j) + 1) / 2 := by
              rw [Finset.sum_insert (by simp), add_comm]
        _ ≤ ∑ j ∈ Finset.univ.filter (· < t'), (#(ω j) + 1) / 2 := Finset.sum_le_sum_of_subset hsub
      omega
    · have hψ_eq : ψ_tau = ∑ j ∈ Finset.univ.filter (· < t'), (#(ω j) + 1) / 2 := by
        simp [ψ_tau, le_antisymm hτ_le (not_lt.mp hlt)]
      omega
  set k' := k_tau - 1
  have hsplit_p : (3 + 3 * d) * p = p + (2 + 3 * d) * p := by ring
  by_cases hr1 : r = 1
  · have hk'0 : k' = 0 := by omega
    rw [hk'0, mul_zero, add_zero]
    have hrem : #Y + #J_before + ψ_tau ≤ (2 + 3 * d) * p :=
      removed_bound_case_one hd hJ_card hJ_deg u hu_inj hu_mem hu_anti ℓ hℓ_adj hℓ_max
        t' τ hτ_le ht'_lt ht'_ge hr1
    omega
  · have hr2 : 2 ≤ r := by omega
    let S_le : Finset (Fin t) := Finset.univ.filter (· ≤ τ)
    have hJ_img : (Finset.univ : Finset J).image Subtype.val = J := by ext x; simp
    have htau_r_le : (τ.1 + 1) * r ≤ 4 * d * p := calc
      (τ.1 + 1) * r = ∑ _j ∈ S_le, r := by rw [Finset.sum_const, smul_eq_mul, card_filter_le_fin]
      _ ≤ ∑ j ∈ S_le, relDegree G (u j) J :=
            Finset.sum_le_sum fun j hj ↦ hu_anti j τ (Finset.mem_filter.mp hj).2
      _ = ∑ j ∈ S_le, relDegree G (u j) ((Finset.univ : Finset J).image Subtype.val) := by
            rw [hJ_img]
      _ ≤ 2 * d * #(Finset.univ : Finset J) :=
            sum_relDegree_le_two_mul_deg hJ_deg u hu_inj hu_mem S_le Finset.univ
      _ = 4 * d * p := by rw [hcardJ]; ring
    have hY_le_tau : #Y ≤ τ.1 :=
      le_trans (Finset.card_le_card fun j hj ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2.1⟩)
        (le_of_eq (card_filter_lt_fin τ))
    have hJbefore_add_k : #J_before + k ≤ 2 * p := by
      have hdisj : Disjoint J_before (ω τ) := Finset.disjoint_left.mpr fun v h1 h2 ↦
        (ne_of_lt (Finset.mem_filter.mp h1).2) (Finset.mem_filter.mp h2).2
      rw [← Finset.card_union_of_disjoint hdisj, ← hcardJ]; exact Finset.card_le_univ _
    have hmul_ineq := mul_bound_of_two_le hd h2d hr2 hr_le_2p (by omega : k' + 1 ≤ (r + 1) / 2)
    have htau1_le : τ.1 + 1 ≤ (3 * d - 1) * (p - k') + 3 :=
      Nat.le_of_mul_le_mul_left (by rw [mul_comm]; exact le_trans htau_r_le hmul_ineq) (by omega)
    have hk'_lt_p : k' < p := by omega
    have h3d1 : 1 ≤ 3 * d := by omega
    have hrem_bound : #Y + #J_before + ψ_tau + (2 + 3 * d) * k' ≤ (2 + 3 * d) * p := by
      have hsum1 : #Y + #J_before + ψ_tau + 3 * k' + 3 ≤ (τ.1 + 1) + 3 * p := by omega
      zify [h3d1, le_of_lt hk'_lt_p] at htau1_le hsum1 ⊢
      have hid : (3 * (d : ℤ) - 1) * ((p : ℤ) - (k' : ℤ)) + 3 * (p : ℤ) - 3 * (k' : ℤ) =
          (2 + 3 * (d : ℤ)) * (p : ℤ) - (2 + 3 * (d : ℤ)) * (k' : ℤ) := by ring
      linarith
    omega

end ClaimRemaining

/-! ### Remark 3.4 (`\ref{rem:C-C}`) and Claim 3.5 (`|I_u| > k / 2`) -/

section Regularity

/-- If for each `i ∈ I_u` the map `w ↦ edgeColor c w u + C i w` is constant on `R_tau \ L_u`, then
`C i w - C i w' = C j w - C j w'` for all `i, j ∈ I_u` and `w, w' ∈ R_tau \ L_u`. -/
theorem remark_color_diff_eq
    {R : Type*} [DecidableEq R] {p k : ℕ}
    (c : TopEdgeLabeling R (ZMod p)) (u : R) (R_tau L_u : Finset R)
    (C : Fin k → R → ZMod p) (I_u : Finset (Fin k))
    (hconst : ∀ i ∈ I_u, ∀ w ∈ R_tau \ L_u, ∀ w' ∈ R_tau \ L_u,
      edgeColor c w u + C i w = edgeColor c w' u + C i w')
    {i j : Fin k} (hi : i ∈ I_u) (hj : j ∈ I_u)
    {w w' : R} (hw : w ∈ R_tau \ L_u) (hw' : w' ∈ R_tau \ L_u) :
    C i w - C i w' = C j w - C j w' := by
  have hdiff : ∀ q ∈ I_u, C q w - C q w' = edgeColor c w' u - edgeColor c w u := fun q hq ↦ by
    rw [eq_sub_iff_add_eq]
    calc C q w - C q w' + edgeColor c w u = (edgeColor c w u + C q w) - C q w' := by abel
      _ = (edgeColor c w' u + C q w') - C q w' := by rw [hconst q hq w hw w' hw']
      _ = edgeColor c w' u := by abel
  rw [hdiff i hi, hdiff j hj]

/-- Greedy distinct-representatives lemma: if every `a ∈ S` has at least `#S` available choices in
`F a`, then there is an injective selector `f : S → β` with `f a ∈ F a.1`. -/
private theorem exists_inj_mem_of_card_ge {α β : Type*}
    (S : Finset α) (F : α → Finset β) (hF : ∀ a ∈ S, #S ≤ #(F a)) :
    ∃ f : S → β, Function.Injective f ∧ ∀ a : S, f a ∈ F a.1 := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨(fun x : ↥(∅ : Finset α) ↦ nomatch x.2),
      (fun x ↦ nomatch x.2), (fun x ↦ nomatch x.2)⟩
  | @insert a S' ha ih =>
      obtain ⟨f', hf'_inj, hf'_mem⟩ := ih fun x hx ↦ le_trans (Nat.le_succ _)
        (by simpa [Finset.card_insert_of_notMem ha] using hF x (Finset.mem_insert_of_mem hx))
      let used : Finset β := Finset.univ.image f'
      have hused_le : #used ≤ #S' :=
        le_trans Finset.card_image_le (by rw [Finset.card_univ, Fintype.card_coe])
      have hFa : #S' + 1 ≤ #(F a) := by
        simpa [Finset.card_insert_of_notMem ha] using hF a (Finset.mem_insert_self a S')
      obtain ⟨b, hb⟩ := Finset.card_pos.mp
        (by have := Finset.le_card_sdiff used (F a); omega : 0 < #(F a \ used))
      rcases Finset.mem_sdiff.mp hb with ⟨hbFa, hbNotUsed⟩
      let f : ↥(insert a S') → β := fun x ↦
        if hx : x.1 = a then b else f' ⟨x.1, (Finset.mem_insert.mp x.2).resolve_left hx⟩
      refine ⟨f, fun x y hxy ↦ ?_, fun x ↦ ?_⟩
      · by_cases hx : x.1 = a <;> by_cases hy : y.1 = a <;>
          simp only [f, hx, hy, ↓reduceDIte] at hxy
        · exact Subtype.ext (hx.trans hy.symm)
        · exact False.elim (hbNotUsed (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, hxy.symm⟩))
        · exact False.elim (hbNotUsed (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, hxy⟩))
        · exact Subtype.ext (congrArg (Subtype.val : S' → α) (hf'_inj hxy))
      · by_cases hx : x.1 = a <;> simp only [f, hx, ↓reduceDIte]
        · exact hx ▸ hbFa
        · exact hf'_mem ⟨x.1, (Finset.mem_insert.mp x.2).resolve_left hx⟩

/-- If `u ∈ R_tau` admits no `k_tau` pairwise-disjoint color-distinct pairs in `R_tau \ {u}`, then
there exist `I_u : Finset (Fin k)` and `L_u : Finset R` with `L_u ⊆ R_tau`, `u ∈ L_u`,
`#L_u = k_tau`, `k < 2 * #I_u`, and `w ↦ edgeColor c w u + C i w` constant on `R_tau \ L_u` for
every `i ∈ I_u`. -/
theorem exists_regular_index_set_of_blocked
    {R : Type*} [DecidableEq R] {p k k_tau : ℕ}
    (c : TopEdgeLabeling R (ZMod p)) (R_tau : Finset R) {u : R} (hu : u ∈ R_tau)
    (C : Fin k → R → ZMod p)
    (hk : 1 ≤ k) (hk_tau : 1 ≤ k_tau) (hk_tau_le : k_tau ≤ (k + 1) / 2)
    (hR_4k : 4 * k ≤ #R_tau) (hR_ktau : k_tau ≤ #R_tau)
    (hblocked : ¬ ∃ (S : Finset (Fin k)) (w w' : S → R),
      #S = k_tau ∧
      (∀ i : S, w i ∈ R_tau \ {u} ∧ w' i ∈ R_tau \ {u}) ∧
      Function.Injective w ∧ Function.Injective w' ∧
      (∀ i j : S, w i ≠ w' j) ∧
      ∀ i : S, edgeColor c u (w i) + C i.1 (w i) ≠
        edgeColor c u (w' i) + C i.1 (w' i)) :
    ∃ (I_u : Finset (Fin k)) (L_u : Finset R),
      L_u ⊆ R_tau ∧ u ∈ L_u ∧ #L_u = k_tau ∧ k < 2 * #I_u ∧
      ∀ i ∈ I_u, ∀ w ∈ R_tau \ L_u, ∀ w' ∈ R_tau \ L_u,
        edgeColor c w u + C i w = edgeColor c w' u + C i w' := by
  classical
  let A : Finset R := R_tau \ {u}
  have hA_card : #A = #R_tau - 1 := by
    simp [A, Finset.sdiff_singleton_eq_erase, Finset.card_erase_of_mem hu]
  have hA_ne : A.Nonempty := Finset.card_pos.mp (by omega)
  let g : Fin k → R → ZMod p := fun i w ↦ edgeColor c w u + C i w
  let fiber : Fin k → ZMod p → Finset R := fun i val ↦ A.filter fun w ↦ g i w = val
  let alpha : Fin k → ZMod p → Finset R := fun i val ↦ A.filter fun w ↦ g i w ≠ val
  have hγ_ex : ∀ i : Fin k, ∃ γ : ZMod p, ∀ val : ZMod p, #(fiber i val) ≤ #(fiber i γ) := by
    intro i
    obtain ⟨γ, _, hγ_max⟩ :=
      Finset.exists_max_image (A.image (g i)) (fun val ↦ #(fiber i val)) (hA_ne.image _)
    refine ⟨γ, fun val ↦ ?_⟩
    by_cases hmem : val ∈ A.image (g i)
    · exact hγ_max val hmem
    · have hempty : fiber i val = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun w hw ↦
        hmem (Finset.mem_image.mpr ⟨w, (Finset.mem_filter.mp hw).1, (Finset.mem_filter.mp hw).2⟩)
      simp [hempty]
  let γ : Fin k → ZMod p := fun i ↦ (hγ_ex i).choose
  have halpha_ge : ∀ (i : Fin k) (val : ZMod p), val ≠ γ i → 2 * k ≤ #(alpha i val) := by
    intro i val hne
    have hdisj : Disjoint (fiber i val) (fiber i (γ i)) := Finset.disjoint_left.mpr fun w h1 h2 ↦
      hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    have hsum_le : #(fiber i val) + #(fiber i (γ i)) ≤ #A := by
      rw [← Finset.card_union_of_disjoint hdisj]
      exact Finset.card_le_card
        (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
    have hpart : #(fiber i val) + #(alpha i val) = #A := Finset.card_filter_add_card_filter_not _
    have hmax : #(fiber i val) ≤ #(fiber i (γ i)) := (hγ_ex i).choose_spec val
    omega
  have hgreedy : ∀ m : ℕ, m ≤ k →
      ∃ (Q : Finset R) (I : Finset (Fin k)) (w' : Fin k → R),
        Q ⊆ A ∧ I ⊆ Finset.univ.filter (fun i : Fin k ↦ i.1 < m) ∧ #Q + #I = m ∧
        (∀ i ∈ I, alpha i (γ i) ⊆ Q) ∧
        (∀ i : Fin k, i.1 < m → i ∉ I → w' i ∈ Q ∧ g i (w' i) ≠ γ i) ∧
        Set.InjOn w' ((Finset.univ.filter (fun i : Fin k ↦ i.1 < m)) \ I : Finset (Fin k)) := by
    intro m; induction m with
    | zero =>
        intro _
        exact ⟨∅, ∅, fun _ ↦ u, Finset.empty_subset _, Finset.empty_subset _, by simp,
          by simp, (fun _ hi _ ↦ nomatch hi), (fun _ hi ↦ by simp at hi)⟩
    | succ m ih =>
        intro hmk
        obtain ⟨Q, I, w', hQA, hIsub, hcard, halphaQ, hw'_prop, hw'_inj⟩ := ih (by omega)
        let idx : Fin k := ⟨m, hmk⟩
        have hidx_notI : idx ∉ I := fun hm ↦ (lt_irrefl m) (Finset.mem_filter.mp (hIsub hm)).2
        let S_prev : Finset (Fin k) := (Finset.univ.filter fun i : Fin k ↦ i.1 < m) \ I
        by_cases hne : (alpha idx (γ idx) \ Q).Nonempty
        · obtain ⟨x, hx⟩ := hne
          rcases Finset.mem_sdiff.mp hx with ⟨hx_alpha, hx_notQ⟩
          have hS_succ : (Finset.univ.filter (fun i : Fin k ↦ i.1 < m + 1)) \ I =
              insert idx S_prev := by
            ext i; simp only [S_prev, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ,
              true_and, Finset.mem_insert, idx, Fin.ext_iff]
            exact ⟨fun ⟨hlt, hiI⟩ ↦ if hEq : i.1 = m then Or.inl hEq else Or.inr ⟨by omega, hiI⟩,
              fun h ↦ h.elim (fun hEq ↦ ⟨by omega, (Fin.ext hEq : i = idx) ▸ hidx_notI⟩)
                (fun ⟨hlt, hiI⟩ ↦ ⟨Nat.lt_succ_of_lt hlt, hiI⟩)⟩
          refine ⟨insert x Q, I, Function.update w' idx x,
            Finset.insert_subset_iff.mpr ⟨(Finset.mem_filter.mp hx_alpha).1, hQA⟩,
            fun i hi ↦ Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, Nat.lt_succ_of_lt (Finset.mem_filter.mp (hIsub hi)).2⟩,
            by rw [Finset.card_insert_of_notMem hx_notQ]; omega,
            fun i hi ↦ (halphaQ i hi).trans (Finset.subset_insert x Q), fun i hilt hiNotI ↦ ?_,
            hS_succ ▸ injOn_update_of_notMem (by simp [S_prev, idx]) hw'_inj
              (fun i hi ↦ (hw'_prop i (Finset.mem_filter.mp (Finset.mem_sdiff.mp hi).1).2
                (Finset.mem_sdiff.mp hi).2).1) hx_notQ⟩
          by_cases hEq : i = idx
          · subst hEq; simp [Function.update_self, (Finset.mem_filter.mp hx_alpha).2]
          · have hlt : i.1 < m := by have : i.1 ≠ m := fun h ↦ hEq (Fin.ext h); omega
            rw [Function.update_of_ne hEq]
            exact ⟨Finset.mem_insert_of_mem (hw'_prop i hlt hiNotI).1, (hw'_prop i hlt hiNotI).2⟩
        · have hsub_alpha : alpha idx (γ idx) ⊆ Q :=
            Finset.sdiff_eq_empty_iff_subset.mp (Finset.not_nonempty_iff_eq_empty.mp hne)
          have hS_eq : (Finset.univ.filter (fun i : Fin k ↦ i.1 < m + 1)) \ insert idx I =
              S_prev := by
            ext i; simp only [S_prev, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ,
              true_and, Finset.mem_insert, not_or, idx, Fin.ext_iff]
            exact ⟨fun ⟨hlt, hne, hi⟩ ↦ ⟨by omega, hi⟩,
              fun ⟨hlt, hi⟩ ↦ ⟨Nat.lt_succ_of_lt hlt, by omega, hi⟩⟩
          refine ⟨Q, insert idx I, w', hQA,
            fun i hi ↦ (Finset.mem_insert.mp hi).elim
              (fun h ↦ h ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_succ_self m⟩)
              (fun hiI ↦ Finset.mem_filter.mpr
                ⟨Finset.mem_univ _, Nat.lt_succ_of_lt (Finset.mem_filter.mp (hIsub hiI)).2⟩),
            by rw [Finset.card_insert_of_notMem hidx_notI]; omega,
            fun i hi ↦ (Finset.mem_insert.mp hi).elim (fun h ↦ h ▸ hsub_alpha) (halphaQ i),
            fun i hilt hiNotI ↦ hw'_prop i (by
              have : i.1 ≠ m := fun h ↦
                hiNotI ((Fin.ext h : i = idx) ▸ Finset.mem_insert_self idx I); omega)
              (fun h ↦ hiNotI (Finset.mem_insert_of_mem h)), hS_eq ▸ hw'_inj⟩
  obtain ⟨Q, I, w', hQA, _, hcard, halphaQ, hw'_prop, hw'_inj⟩ := hgreedy k le_rfl
  by_cases hQ_lt : #Q < k_tau
  · have hu_notQ : u ∉ Q := fun hm ↦
      (Finset.mem_sdiff.mp (hQA hm)).2 (Finset.mem_singleton_self u)
    have hQ_sub_R : insert u Q ⊆ R_tau :=
      Finset.insert_subset_iff.mpr ⟨hu, hQA.trans Finset.sdiff_subset⟩
    have hins_card : #(insert u Q) = #Q + 1 := Finset.card_insert_of_notMem hu_notQ
    obtain ⟨E, hE_sub, hE_card⟩ := Finset.exists_subset_card_eq
      (by rw [Finset.card_sdiff_of_subset hQ_sub_R, hins_card]; omega :
        k_tau - (#Q + 1) ≤ #(R_tau \ insert u Q))
    refine ⟨I, insert u Q ∪ E,
      Finset.union_subset hQ_sub_R (hE_sub.trans Finset.sdiff_subset),
      Finset.mem_union_left _ (Finset.mem_insert_self u Q),
      by rw [Finset.card_union_of_disjoint (Finset.disjoint_sdiff.mono_right hE_sub), hins_card,
        hE_card]; omega, by omega, fun i hi w hw w'₀ hw'₀ ↦ ?_⟩
    have hval : ∀ x ∈ R_tau \ (insert u Q ∪ E), g i x = γ i := fun x hx ↦ by
      by_contra hne
      have hxA : x ∈ A := Finset.mem_sdiff.mpr
        ⟨(Finset.mem_sdiff.mp hx).1, fun hxu ↦ (Finset.mem_sdiff.mp hx).2
          (Finset.mem_union_left _ (Finset.mem_singleton.mp hxu ▸ Finset.mem_insert_self u Q))⟩
      exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_union_left _
        (Finset.mem_insert_of_mem (halphaQ i hi (Finset.mem_filter.mpr ⟨hxA, hne⟩))))
    exact (hval w hw).trans (hval w'₀ hw'₀).symm
  · exfalso
    have hfilt_eq : Finset.univ.filter (fun i : Fin k ↦ i.1 < k) = Finset.univ := by ext i; simp
    rw [hfilt_eq] at hw'_inj
    have hsdiff_card : #(Finset.univ \ I) = #Q := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ I), Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨S, hS_sub, hS_card⟩ :=
      Finset.exists_subset_card_eq (by omega : k_tau ≤ #(Finset.univ \ I))
    obtain ⟨w, hw_inj, hw_mem⟩ := exists_inj_mem_of_card_ge S
      (fun i ↦ alpha i (g i (w' i)) \ Q) fun i hiS ↦ by
        have h2k := halpha_ge i (g i (w' i)) (hw'_prop i i.2 (Finset.mem_sdiff.mp (hS_sub hiS)).2).2
        have := Finset.le_card_sdiff Q (alpha i (g i (w' i))); omega
    refine hblocked ⟨S, w, fun i ↦ w' i.1, hS_card,
      fun i ↦ ⟨(Finset.mem_filter.mp (Finset.mem_sdiff.mp (hw_mem i)).1).1,
        hQA (hw'_prop i.1 i.1.2 (Finset.mem_sdiff.mp (hS_sub i.2)).2).1⟩,
      hw_inj, fun i j heq ↦ Subtype.ext (hw'_inj (Finset.mem_coe.mpr (hS_sub i.2))
        (Finset.mem_coe.mpr (hS_sub j.2)) heq),
      fun i j heq ↦ (Finset.mem_sdiff.mp (hw_mem i)).2
        (heq ▸ (hw'_prop j.1 j.1.2 (Finset.mem_sdiff.mp (hS_sub j.2)).2).1), fun i ↦ ?_⟩
    simpa only [g, edgeColor_comm c u (w i), edgeColor_comm c u (w' i.1)] using
      (Finset.mem_filter.mp (Finset.mem_sdiff.mp (hw_mem i)).1).2

end Regularity

/-! ### Ordering, Threshold Index, and Process 1 Dichotomy -/

section ProcessOne

/-- Any finite set `U` can be enumerated in descending order of `score : V → ℕ`. -/
private theorem exists_desc_ordering {V : Type*} [DecidableEq V] (U : Finset V) (score : V → ℕ) :
    ∃ u : Fin #U → V,
      Function.Injective u ∧ Finset.univ.image u = U ∧
      ∀ j₁ j₂ : Fin #U, j₁ ≤ j₂ → score (u j₂) ≤ score (u j₁) := by
  let r : V → V → Bool := fun x y ↦ decide (score y ≤ score x)
  let L : List V := U.toList.mergeSort r
  have hperm : L.Perm U.toList := List.mergeSort_perm U.toList r
  have hnodup : L.Nodup := hperm.nodup_iff.mpr (Finset.nodup_toList U)
  have hlen : L.length = #U := hperm.length_eq.trans (Finset.length_toList U)
  have hpair : L.Pairwise (fun x y ↦ r x y = true) :=
    List.pairwise_mergeSort (le := r)
      (fun _ _ _ hab hbc ↦ by simp only [r, decide_eq_true_eq] at hab hbc ⊢; exact le_trans hbc hab)
      (fun a b ↦ by simp only [r, Bool.or_eq_true, decide_eq_true_eq]; exact le_total _ _)
      U.toList
  let u : Fin #U → V := fun j ↦ L[j.1]'(by omega)
  refine ⟨u, fun j₁ j₂ hEq ↦ Fin.ext ((hnodup.getElem_inj_iff).mp hEq), ?_, fun j₁ j₂ hle ↦ ?_⟩
  · ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and]
    refine ⟨fun ⟨j, hj⟩ ↦ hj ▸ Finset.mem_toList.mp (hperm.subset (List.getElem_mem (by omega))),
      fun hx ↦ ?_⟩
    rcases List.getElem_of_mem (hperm.symm.subset (Finset.mem_toList.mpr hx)) with ⟨i, hi, rfl⟩
    exact ⟨⟨i, by omega⟩, rfl⟩
  · rcases eq_or_lt_of_le hle with rfl | hlt
    · exact le_rfl
    · have hr := (List.pairwise_iff_getElem.mp hpair) j₁.1 j₂.1 (by omega) (by omega) hlt
      simpa [r, u] using hr

/-- Existence of a minimal prefix threshold `t' : Fin t` with `ψ(t') < p ≤ ψ(t' + 1)`. -/
private theorem exists_threshold_index {t p : ℕ} (hp : 1 ≤ p) (f : Fin t → ℕ)
    (hsum : p ≤ ∑ j : Fin t, f j) :
    ∃ t' : Fin t,
      (∑ j ∈ Finset.univ.filter (· < t'), f j) < p ∧
      p ≤ ∑ j ∈ Finset.univ.filter (· ≤ t'), f j := by
  classical
  let P : ℕ → Prop := fun m ↦ p ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin t ↦ j.1 < m), f j
  have hPt : P t := by
    have hfilt : Finset.univ.filter (fun j : Fin t ↦ j.1 < t) = Finset.univ := by ext j; simp
    simpa [P, hfilt] using hsum
  have hex : ∃ m, P m := ⟨t, hPt⟩
  let m := Nat.find hex
  have hm_spec : P m := Nat.find_spec hex
  have hm_pos : 1 ≤ m := by
    by_contra hm0; have hP0 : P 0 := (show m = 0 by omega) ▸ hm_spec; simp [P] at hP0; omega
  have hm_le_t : m ≤ t := Nat.find_min' hex hPt
  let t' : Fin t := ⟨m - 1, by omega⟩
  have hlt_eq : Finset.univ.filter (· < t') = Finset.univ.filter (fun j : Fin t ↦ j.1 < m - 1) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, t']; exact Fin.lt_def
  have hle_eq : Finset.univ.filter (· ≤ t') = Finset.univ.filter (fun j : Fin t ↦ j.1 < m) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, t', Fin.le_def]; omega
  exact ⟨t', hlt_eq ▸ lt_of_not_ge (Nat.find_min hex (by omega : m - 1 < m)), hle_eq ▸ hm_spec⟩

/-- Extending disjoint injections `w, w' : S → R_tau \ {u_star}` on `S ⊆ Fin k` of size `k_tau`
to full injections `Fin k → R_tau \ {u_star}` agreeing outside `S`, given `1 + k + k_tau ≤ #R_tau`.
-/
private theorem extend_step3_pair {R : Type*} [DecidableEq R] {k k_tau : ℕ}
    {R_tau : Finset R} {u_star : R} {S : Finset (Fin k)} {w w' : S → R}
    (hS_card : #S = k_tau) (hktau_le : k_tau ≤ k) (hR_ge : 1 + k + k_tau ≤ #R_tau)
    (hww'_mem : ∀ i : S, w i ∈ R_tau \ {u_star} ∧ w' i ∈ R_tau \ {u_star})
    (hw_inj : Function.Injective w) (hw'_inj : Function.Injective w')
    (hww'_disj : ∀ i₁ i₂ : S, w i₁ ≠ w' i₂) :
    ∃ (wFull wFull' : Fin k → R),
      (∀ i : S, wFull i.1 = w i ∧ wFull' i.1 = w' i) ∧
      (∀ i : Fin k, i ∉ S → wFull' i = wFull i) ∧
      (∀ i : Fin k, wFull i ∈ R_tau ∧ wFull i ≠ u_star ∧ wFull' i ∈ R_tau ∧ wFull' i ≠ u_star) ∧
      Function.Injective wFull ∧ Function.Injective wFull' ∧
      (∀ i₁ i₂ : Fin k, i₁ ≠ i₂ → wFull i₁ ≠ wFull' i₂) := by
  classical
  let taken : Finset R := insert u_star (Finset.univ.image w ∪ Finset.univ.image w')
  have htaken_card : #taken ≤ 1 + 2 * k_tau := by
    have h1 : #(Finset.univ.image w) ≤ k_tau :=
      le_trans Finset.card_image_le (by rw [Finset.card_univ, Fintype.card_coe, hS_card])
    have h2 : #(Finset.univ.image w') ≤ k_tau :=
      le_trans Finset.card_image_le (by rw [Finset.card_univ, Fintype.card_coe, hS_card])
    have h3 : #taken ≤ #(Finset.univ.image w ∪ Finset.univ.image w') + 1 :=
      Finset.card_insert_le u_star _
    have h4 := Finset.card_union_le (Finset.univ.image w) (Finset.univ.image w'); omega
  obtain ⟨E, hE_sub, hE_card⟩ := Finset.exists_subset_card_eq (by
    have h1 : #(Finset.univ \ S) = k - k_tau := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ,
        Fintype.card_fin, hS_card]
    have := Finset.le_card_sdiff taken R_tau; omega : #(Finset.univ \ S) ≤ #(R_tau \ taken))
  let eE : ↥(Finset.univ \ S : Finset (Fin k)) ≃ ↥E :=
    Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, hE_card])
  let pad : (i : Fin k) → i ∉ S → R :=
    fun i hi ↦ (eE ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi⟩⟩).1
  let wFull : Fin k → R := fun i ↦ if hi : i ∈ S then w ⟨i, hi⟩ else pad i hi
  let wFull' : Fin k → R := fun i ↦ if hi : i ∈ S then w' ⟨i, hi⟩ else pad i hi
  have hpad_not : ∀ i (hi : i ∉ S), pad i hi ∉ taken :=
    fun i hi ↦ (Finset.mem_sdiff.mp (hE_sub (eE _).2)).2
  have hw_in : ∀ i (hi : i ∈ S), w ⟨i, hi⟩ ∈ taken := fun i hi ↦ Finset.mem_insert_of_mem
    (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨⟨i, hi⟩, Finset.mem_univ _, rfl⟩))
  have hw'_in : ∀ i (hi : i ∈ S), w' ⟨i, hi⟩ ∈ taken := fun i hi ↦ Finset.mem_insert_of_mem
    (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨⟨i, hi⟩, Finset.mem_univ _, rfl⟩))
  have hpad_inj : ∀ i₁ (h1 : i₁ ∉ S) i₂ (h2 : i₂ ∉ S), pad i₁ h1 = pad i₂ h2 → i₁ = i₂ :=
    fun _ _ _ _ hEq ↦ congrArg Subtype.val (eE.injective (Subtype.ext hEq))
  refine ⟨wFull, wFull', fun i ↦ by simp [wFull, wFull', i.2],
    fun i hi ↦ by simp [wFull, wFull', hi], fun i ↦ ?_,
    injective_dite_mem (fun _ _ _ _ h ↦ congrArg Subtype.val (hw_inj h)) hpad_inj hw_in hpad_not,
    injective_dite_mem (fun _ _ _ _ h ↦ congrArg Subtype.val (hw'_inj h)) hpad_inj hw'_in hpad_not,
    fun i₁ i₂ hne hEq ↦ ?_⟩
  · by_cases hi : i ∈ S <;> simp only [wFull, wFull', hi, ↓reduceDIte]
    · have h1 := Finset.mem_sdiff.mp (hww'_mem ⟨i, hi⟩).1
      have h2 := Finset.mem_sdiff.mp (hww'_mem ⟨i, hi⟩).2
      exact ⟨h1.1, Finset.notMem_singleton.mp h1.2, h2.1, Finset.notMem_singleton.mp h2.2⟩
    · have hm := Finset.mem_sdiff.mp
        (hE_sub (eE ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi⟩⟩).2)
      have hne : pad i hi ≠ u_star := fun h ↦ hpad_not i hi (h ▸ Finset.mem_insert_self u_star _)
      exact ⟨hm.1, hne, hm.1, hne⟩
  · by_cases h1 : i₁ ∈ S <;> by_cases h2 : i₂ ∈ S <;>
      simp only [wFull, wFull', h1, h2, ↓reduceDIte] at hEq
    · exact hww'_disj ⟨i₁, h1⟩ ⟨i₂, h2⟩ hEq
    · exact hpad_not i₂ h2 (hEq ▸ hw_in i₁ h1)
    · exact hpad_not i₁ h1 (hEq.symm ▸ hw'_in i₂ h2)
    · exact hne (hpad_inj i₁ h1 i₂ h2 hEq)

/-- Extending a completed partial embedding to full injections `f : {u : V // u ∉ J} ↪ R` and
`h, h' : J ↪ R`. -/
private theorem extend_processOne_final
    {V R : Type*} [Fintype V] [Fintype R] [DecidableEq V] [DecidableEq R]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {p t : ℕ} {J : Finset V} (hJ_card : #J = 2 * p)
    (hR_le : Fintype.card V + p ≤ Fintype.card R) (c : TopEdgeLabeling R (ZMod p))
    (u : Fin t → V) (hu_inj : Function.Injective u)
    (hu_img : Finset.univ.image u = J.biUnion (fun v ↦ G.neighborFinset v))
    (hu_notJ : ∀ j : Fin t, u j ∉ J)
    (ℓ : J → Fin t) (hℓ_max : ∀ (v : J) (j : Fin t), G.Adj v.1 (u j) → j ≤ ℓ v)
    (t' : Fin t) (used : Finset R) (fMap : Fin t → R) (hMap hMap' : J → R)
    (goodJ : Finset J) (domU : Finset (Fin t)) (domJ : Finset J)
    (hdomU_eq : domU = Finset.univ.filter fun j : Fin t ↦
      j ≤ t' ∧ ∃ v : J, ℓ v ≤ t' ∧ G.Adj v.1 (u j))
    (hdomJ_eq : domJ = Finset.univ.filter fun v : J ↦ ℓ v ≤ t')
    (hf_inj : Set.InjOn fMap domU) (hh_inj : Set.InjOn hMap domJ) (hh'_inj : Set.InjOn hMap' domJ)
    (hf_mem : ∀ j ∈ domU, fMap j ∈ used) (hh_mem : ∀ v ∈ domJ, hMap v ∈ used ∧ hMap' v ∈ used)
    (hdisj_fh : ∀ j ∈ domU, ∀ v ∈ domJ, fMap j ≠ hMap v ∧ fMap j ≠ hMap' v)
    (hdisj_hh' : ∀ v ∈ domJ, ∀ v' ∈ domJ, v ≠ v' → hMap v ≠ hMap' v')
    (hused_card : #used ≤ #domU + #domJ + p)
    (hgood_sub : goodJ ⊆ domJ) (hgood_card : #goodJ = p)
    (hgood_spec : ∀ v ∈ goodJ,
      (∑ i ∈ Finset.univ.filter (fun i : Fin t ↦ G.Adj v.1 (u i)),
        edgeColor c (hMap v) (fMap i)) ≠
      (∑ i ∈ Finset.univ.filter (fun i : Fin t ↦ G.Adj v.1 (u i)),
        edgeColor c (hMap' v) (fMap i))) :
    ∃ (f : {u : V // u ∉ J} ↪ R) (h h' : J ↪ R),
      (∀ u : {u : V // u ∉ J}, ∀ v : J, f u ≠ h v ∧ f u ≠ h' v) ∧
      (∀ v v' : J, v ≠ v' → h v ≠ h' v') ∧
      p ≤ #(Finset.univ.filter fun v : J ↦
        starColorSum c (h v) (neighborImage G J f v.1) ≠
          starColorSum c (h' v) (neighborImage G J f v.1)) := by
  classical
  have hcardJ : #(Finset.univ : Finset J) = 2 * p := by
    rw [Finset.card_univ, Fintype.card_coe, hJ_card]
  have hu_sub_inj : Function.Injective (fun j : Fin t ↦ (⟨u j, hu_notJ j⟩ : {x : V // x ∉ J})) :=
    fun _ _ h ↦ hu_inj (congrArg Subtype.val h)
  let U_emb : Finset {x : V // x ∉ J} := domU.image fun j ↦ ⟨u j, hu_notJ j⟩
  let restV : Finset {x : V // x ∉ J} := Finset.univ \ U_emb
  let restJ : Finset J := Finset.univ \ domJ
  let R_rem : Finset R := Finset.univ \ used
  have hR_rem_ge : #restV + #restJ ≤ #R_rem := by
    have hcard_notJ : Fintype.card {x : V // x ∉ J} = Fintype.card V - 2 * p := by
      have h1 : Fintype.card {x : V // x ∉ J} = #(Finset.univ \ J) := by
        rw [← Fintype.card_coe]
        exact Fintype.card_congr ⟨fun x ↦ ⟨x.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, x.2⟩⟩,
          fun x ↦ ⟨x.1, (Finset.mem_sdiff.mp x.2).2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
      rw [h1, Finset.card_sdiff_of_subset (Finset.subset_univ J), Finset.card_univ, hJ_card]
    have hU_card : #U_emb = #domU := Finset.card_image_of_injective _ hu_sub_inj
    have h1 : #restV = Fintype.card V - 2 * p - #domU := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ U_emb), Finset.card_univ, hcard_notJ,
        hU_card]
    have h2 : #restJ = 2 * p - #domJ := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), hcardJ]
    have h3 : #R_rem = Fintype.card R - #used := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ used), Finset.card_univ]
    have hdomU_le : #domU ≤ Fintype.card V - 2 * p := by
      rw [← hU_card, ← hcard_notJ]; exact Finset.card_le_univ _
    have hdomJ_le : #domJ ≤ 2 * p := hcardJ ▸ Finset.card_le_univ _
    have h2p_le : 2 * p ≤ Fintype.card V := hJ_card ▸ Finset.card_le_univ J
    omega
  obtain ⟨Z_star, hZ_sub, hZ_card⟩ := Finset.exists_subset_card_eq (by omega : #restV ≤ #R_rem)
  obtain ⟨J_star, hJ_sub, hJ_star_card⟩ := Finset.exists_subset_card_eq
    (by rw [Finset.card_sdiff_of_subset hZ_sub, hZ_card]; omega : #restJ ≤ #(R_rem \ Z_star))
  let eZ : ↥restV ≃ ↥Z_star := Fintype.equivOfCardEq (by simp [hZ_card])
  let eJ : ↥restJ ≃ ↥J_star := Fintype.equivOfCardEq (by simp [hJ_star_card])
  let fFn : {x : V // x ∉ J} → R := fun x ↦ if hx : x ∈ U_emb then
    fMap (Finset.mem_image.mp hx).choose
    else (eZ ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx⟩⟩).1
  let hFn : J → R := fun v ↦
    if hv : v ∈ domJ then hMap v else (eJ ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hv⟩⟩).1
  let hFn' : J → R := fun v ↦
    if hv : v ∈ domJ then hMap' v else (eJ ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hv⟩⟩).1
  have hZ_not : ∀ x (hx : x ∉ U_emb),
      (eZ ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx⟩⟩).1 ∉ used :=
    fun _ _ ↦ (Finset.mem_sdiff.mp (hZ_sub (eZ _).2)).2
  have hJ_not : ∀ v (hv : v ∉ domJ),
      (eJ ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hv⟩⟩).1 ∉ used :=
    fun _ _ ↦ (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (hJ_sub (eJ _).2)).1).2
  let fEmb : {x : V // x ∉ J} ↪ R := ⟨fFn, injective_dite_mem
    (fun _ h1 _ h2 hEq ↦ by
      have hs1 := (Finset.mem_image.mp h1).choose_spec
      have hs2 := (Finset.mem_image.mp h2).choose_spec
      rw [← hs1.2, ← hs2.2, hf_inj hs1.1 hs2.1 hEq])
    (fun _ _ _ _ hEq ↦ congrArg Subtype.val (eZ.injective (Subtype.ext hEq)))
    (fun _ hx ↦ hf_mem _ (Finset.mem_image.mp hx).choose_spec.1) hZ_not⟩
  let hEmb : J ↪ R := ⟨hFn, injective_dite_mem (fun _ h1 _ h2 h ↦ hh_inj h1 h2 h)
    (fun _ _ _ _ hEq ↦ congrArg Subtype.val (eJ.injective (Subtype.ext hEq)))
    (fun v hv ↦ (hh_mem v hv).1) hJ_not⟩
  let hEmb' : J ↪ R := ⟨hFn', injective_dite_mem (fun _ h1 _ h2 h ↦ hh'_inj h1 h2 h)
    (fun _ _ _ _ hEq ↦ congrArg Subtype.val (eJ.injective (Subtype.ext hEq)))
    (fun v hv ↦ (hh_mem v hv).2) hJ_not⟩
  refine ⟨fEmb, hEmb, hEmb', fun x v ↦ ?_, fun v₁ v₂ hne ↦ ?_, ?_⟩
  · by_cases hx : x ∈ U_emb <;> by_cases hv : v ∈ domJ <;>
      simp only [fEmb, hEmb, hEmb', Function.Embedding.coeFn_mk, fFn, hFn, hFn', hx, hv,
        ↓reduceDIte]
    · exact hdisj_fh _ (Finset.mem_image.mp hx).choose_spec.1 v hv
    · have hf_in := hf_mem _ (Finset.mem_image.mp hx).choose_spec.1
      exact ⟨fun h ↦ hJ_not v hv (h ▸ hf_in), fun h ↦ hJ_not v hv (h ▸ hf_in)⟩
    · exact ⟨fun h ↦ hZ_not x hx (h.symm ▸ (hh_mem v hv).1),
        fun h ↦ hZ_not x hx (h.symm ▸ (hh_mem v hv).2)⟩
    · have hdisj : (eZ ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx⟩⟩).1 ≠
          (eJ ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hv⟩⟩).1 := fun hEq ↦
        (Finset.mem_sdiff.mp (hJ_sub (eJ _).2)).2 (hEq ▸ (eZ _).2)
      exact ⟨hdisj, hdisj⟩
  · by_cases h1 : v₁ ∈ domJ <;> by_cases h2 : v₂ ∈ domJ <;>
      simp only [hEmb, hEmb', Function.Embedding.coeFn_mk, hFn, hFn', h1, h2, ↓reduceDIte]
    · exact hdisj_hh' v₁ h1 v₂ h2 hne
    · exact fun h ↦ hJ_not v₂ h2 (h ▸ (hh_mem v₁ h1).1)
    · exact fun h ↦ hJ_not v₁ h1 (h.symm ▸ (hh_mem v₂ h2).2)
    · exact fun hEq ↦ hne (congrArg Subtype.val (eJ.injective (Subtype.ext hEq)))
  · have hfFn_domU : ∀ j ∈ domU, fFn ⟨u j, hu_notJ j⟩ = fMap j := fun j hj ↦ by
      have hx : (⟨u j, hu_notJ j⟩ : {x : V // x ∉ J}) ∈ U_emb := Finset.mem_image.mpr ⟨j, hj, rfl⟩
      simp only [fFn, hx, ↓reduceDIte]
      exact congrArg fMap (hu_sub_inj (Finset.mem_image.mp hx).choose_spec.2)
    refine le_trans (le_of_eq hgood_card.symm) (Finset.card_le_card fun v hv ↦ ?_)
    have hv_dom : v ∈ domJ := hgood_sub hv
    have hlv_le : ℓ v ≤ t' := (Finset.mem_filter.mp (hdomJ_eq ▸ hv_dom :
      v ∈ Finset.univ.filter fun v : J ↦ ℓ v ≤ t')).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have hsum_eq : ∀ y : R, starColorSum c y (neighborImage G J fEmb v.1) =
        ∑ i ∈ Finset.univ.filter (fun i : Fin t ↦ G.Adj v.1 (u i)), edgeColor c y (fMap i) := by
      intro y; rw [starColorSum_neighborImage]; symm
      refine Finset.sum_bij (fun i _ ↦ ⟨u i, hu_notJ i⟩)
        (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩)
        (fun _ _ _ _ hEq ↦ hu_inj (congrArg Subtype.val hEq)) (fun x hx ↦ ?_) (fun i hi ↦ ?_)
      · have hadj : G.Adj v.1 x.1 := (Finset.mem_filter.mp hx).2
        rcases Finset.mem_image.mp (hu_img.symm ▸ Finset.mem_biUnion.mpr
          ⟨v.1, v.2, (G.mem_neighborFinset v.1 x.1).mpr hadj⟩) with ⟨i, _, hiEq⟩
        exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiEq ▸ hadj⟩, Subtype.ext hiEq⟩
      · have hadj : G.Adj v.1 (u i) := (Finset.mem_filter.mp hi).2
        exact congrArg (edgeColor c y) (hfFn_domU i (hdomU_eq ▸ Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, le_trans (hℓ_max v i hadj) hlv_le, ⟨v, hlv_le, hadj⟩⟩)).symm
    simp only [hEmb, hEmb', Function.Embedding.coeFn_mk, hFn, hFn', hv_dom, ↓reduceDIte]
    rw [hsum_eq (hMap v), hsum_eq (hMap' v)]; exact hgood_spec v hv

/-- Core inductive loop of Process 1 parameterized by an explicit ordering length `t`. -/
private theorem processOne_dichotomy_aux
    {V R : Type*} [Fintype V] [Fintype R] [DecidableEq V] [DecidableEq R]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {d p t : ℕ} (hd : 1 ≤ d) (h2d : 2 * d < p)
    (hn : 2 * (d + 1) ^ 2 * p ≤ Fintype.card V)
    {J : Finset V} (hJ_card : #J = 2 * p)
    (hJ_deg : ∀ v ∈ J, 1 ≤ G.degree v ∧ G.degree v ≤ 2 * d)
    (hR_card : Fintype.card V + (3 + 3 * d) * p ≤ Fintype.card R)
    (c : TopEdgeLabeling R (ZMod p))
    (u : Fin t → V) (hu_inj : Function.Injective u)
    (hu_img : Finset.univ.image u = J.biUnion (fun v ↦ G.neighborFinset v))
    (hu_notJ : ∀ j : Fin t, u j ∉ J)
    (hu_anti : ∀ j₁ j₂ : Fin t, j₁ ≤ j₂ → relDegree G (u j₂) J ≤ relDegree G (u j₁) J)
    (ℓ : J → Fin t)
    (hℓ_adj : ∀ v : J, G.Adj v.1 (u (ℓ v)))
    (hℓ_max : ∀ (v : J) (j : Fin t), G.Adj v.1 (u j) → j ≤ ℓ v)
    (t' : Fin t)
    (ht'_lt : (∑ j ∈ Finset.univ.filter (· < t'),
      (#(Finset.univ.filter fun v : J ↦ ℓ v = j) + 1) / 2) < p)
    (ht'_ge : p ≤ ∑ j ∈ Finset.univ.filter (· ≤ t'),
      (#(Finset.univ.filter fun v : J ↦ ℓ v = j) + 1) / 2) :
    (∃ (f : {u : V // u ∉ J} ↪ R) (h h' : J ↪ R),
      (∀ u : {u : V // u ∉ J}, ∀ v : J, f u ≠ h v ∧ f u ≠ h' v) ∧
      (∀ v v' : J, v ≠ v' → h v ≠ h' v') ∧
      p ≤ #(Finset.univ.filter fun v : J ↦
        starColorSum c (h v) (neighborImage G J f v.1) ≠
          starColorSum c (h' v) (neighborImage G J f v.1))) ∨
    (∃ (R_tau : Finset R) (k k' : ℕ) (C : Fin k → R → ZMod p)
      (I_u : R → Finset (Fin k)) (L_u : R → Finset R),
      1 ≤ k ∧ k ≤ 2 * p ∧ k' < p ∧ Fintype.card V + p + (2 + 3 * d) * k' ≤ #R_tau ∧
      (∀ u ∈ R_tau, L_u u ⊆ R_tau ∧ u ∈ L_u u ∧ #(L_u u) = k' + 1 ∧ k < 2 * #(I_u u) ∧
        ∀ i ∈ I_u u, ∀ w ∈ R_tau \ L_u u, ∀ w' ∈ R_tau \ L_u u,
          edgeColor c w u + C i w = edgeColor c w' u + C i w')) := by
  classical
  have hu_mem : ∀ j : Fin t, u j ∈ J.biUnion (fun v ↦ G.neighborFinset v) := fun j ↦
    hu_img ▸ Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩
  have hcardJ : #(Finset.univ : Finset J) = 2 * p := by
    rw [Finset.card_univ, Fintype.card_coe, hJ_card]
  have hR_pos : 0 < Fintype.card R := by
    have h1 : 0 < (3 + 3 * d) * p := Nat.mul_pos (by omega) (by omega); omega
  obtain ⟨r0⟩ := Fintype.card_pos_iff.mp hR_pos
  let ω : Fin t → Finset J := fun j ↦ Finset.univ.filter fun v : J ↦ ℓ v = j
  change (∑ j ∈ Finset.univ.filter (· < t'), (#(ω j) + 1) / 2) < p at ht'_lt
  change p ≤ ∑ j ∈ Finset.univ.filter (· ≤ t'), (#(ω j) + 1) / 2 at ht'_ge
  have ht'_split := sum_filter_le_eq_add (fun j ↦ (#(ω j) + 1) / 2) t'
  have hωt'_ne : (ω t').Nonempty := Finset.card_pos.mp (by omega)
  let k_of : Fin t → ℕ := fun j ↦
    if j < t' then (#(ω j) + 1) / 2
    else p - ∑ i ∈ Finset.univ.filter (· < t'), (#(ω i) + 1) / 2
  let active : Fin t → Prop := fun j ↦ ∃ v : J, ℓ v ≤ t' ∧ G.Adj v.1 (u j)
  let domU : ℕ → Finset (Fin t) := fun m ↦ Finset.univ.filter fun j : Fin t ↦ j.1 < m ∧ active j
  let domJ : ℕ → Finset J := fun m ↦ Finset.univ.filter fun v : J ↦ (ℓ v).1 < m
  let quotaSum : ℕ → ℕ := fun m ↦ ∑ j ∈ Finset.univ.filter (fun j : Fin t ↦ j.1 < m), k_of j
  have hquota_lt : ∀ m ≤ t'.1,
      quotaSum m = ∑ j ∈ Finset.univ.filter (fun j : Fin t ↦ j.1 < m), (#(ω j) + 1) / 2 :=
    fun m hm ↦ Finset.sum_congr rfl fun j hj ↦ by
      have hjlt : j < t' := Fin.lt_def.mpr (lt_of_lt_of_le (Finset.mem_filter.mp hj).2 hm)
      simp only [k_of, hjlt, ↓reduceIte]
  have hquota_succ : ∀ m (hm : m < t), quotaSum (m + 1) = quotaSum m + k_of ⟨m, hm⟩ := by
    intro m hm
    let j : Fin t := ⟨m, hm⟩
    have hfilt : Finset.univ.filter (fun i : Fin t ↦ i.1 < m + 1) =
        insert j (Finset.univ.filter (fun i : Fin t ↦ i.1 < m)) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, j,
        Fin.ext_iff]; omega
    have hnot : j ∉ Finset.univ.filter (fun i : Fin t ↦ i.1 < m) := by simp [j]
    simp only [quotaSum, hfilt, Finset.sum_insert hnot, add_comm]; rfl
  have hquota_total : quotaSum (t'.1 + 1) = p := by
    rw [hquota_succ t'.1 t'.2, hquota_lt t'.1 le_rfl]
    have hfilt : Finset.univ.filter (fun j : Fin t ↦ j.1 < t'.1) = Finset.univ.filter (· < t') := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact Fin.lt_def
    rw [hfilt, show (⟨t'.1, t'.2⟩ : Fin t) = t' from rfl]; simp only [k_of, lt_irrefl, ↓reduceIte]
    omega
  have hquota_le_p : ∀ m ≤ t'.1 + 1, quotaSum m ≤ p := fun m hm ↦ by
    rw [← hquota_total]
    exact Finset.sum_le_sum_of_subset fun j hj ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have := (Finset.mem_filter.mp hj).2; omega⟩
  have hcongr_upd : ∀ {m : ℕ} {j : Fin t} (hj : j.1 = m) {fMap : Fin t → R} {u_star x : R}
      {v : J} (hv : v ∈ domJ m),
      (∑ i ∈ Finset.univ.filter (fun i : Fin t ↦ G.Adj v.1 (u i)),
        edgeColor c x (Function.update fMap j u_star i)) =
      (∑ i ∈ Finset.univ.filter (fun i : Fin t ↦ G.Adj v.1 (u i)),
        edgeColor c x (fMap i)) := fun {m j} hj {fMap u_star x v} hv ↦
    Finset.sum_congr rfl fun i hi ↦ by
      have hne : i ≠ j := fun hEq ↦ by
        have h1 : i.1 ≤ (ℓ v).1 := hℓ_max v i (Finset.mem_filter.mp hi).2
        have h2 : (ℓ v).1 < m := (Finset.mem_filter.mp hv).2
        have h3 : i.1 = m := (congrArg Fin.val hEq).trans hj; omega
      rw [Function.update_of_ne hne]
  let BadCase : Prop :=
    ∃ (R_tau : Finset R) (k k' : ℕ) (C : Fin k → R → ZMod p)
      (I_u : R → Finset (Fin k)) (L_u : R → Finset R),
      1 ≤ k ∧ k ≤ 2 * p ∧ k' < p ∧ Fintype.card V + p + (2 + 3 * d) * k' ≤ #R_tau ∧
      (∀ u ∈ R_tau, L_u u ⊆ R_tau ∧ u ∈ L_u u ∧ #(L_u u) = k' + 1 ∧ k < 2 * #(I_u u) ∧
        ∀ i ∈ I_u u, ∀ w ∈ R_tau \ L_u u, ∀ w' ∈ R_tau \ L_u u,
          edgeColor c w u + C i w = edgeColor c w' u + C i w')
  have hloop : ∀ m : ℕ, m ≤ t'.1 + 1 →
      (∃ (used : Finset R) (fMap : Fin t → R) (hMap hMap' : J → R) (goodJ : Finset J),
        Set.InjOn fMap (domU m) ∧ Set.InjOn hMap (domJ m) ∧ Set.InjOn hMap' (domJ m) ∧
        (∀ j ∈ domU m, fMap j ∈ used) ∧
        (∀ v ∈ domJ m, hMap v ∈ used ∧ hMap' v ∈ used) ∧
        (∀ j ∈ domU m, ∀ v ∈ domJ m, fMap j ≠ hMap v ∧ fMap j ≠ hMap' v) ∧
        (∀ v ∈ domJ m, ∀ v' ∈ domJ m, v ≠ v' → hMap v ≠ hMap' v') ∧
        #used ≤ #(domU m) + #(domJ m) + quotaSum m ∧
        goodJ ⊆ domJ m ∧ #goodJ = quotaSum m ∧
        (∀ v ∈ goodJ,
          (∑ i ∈ Finset.univ.filter (fun i : Fin t ↦ G.Adj v.1 (u i)),
            edgeColor c (hMap v) (fMap i)) ≠
          (∑ i ∈ Finset.univ.filter (fun i : Fin t ↦ G.Adj v.1 (u i)),
            edgeColor c (hMap' v) (fMap i)))) ∨ BadCase := by
    intro m
    induction m with
    | zero =>
        intro _; left
        exact ⟨∅, fun _ ↦ r0, fun _ ↦ r0, fun _ ↦ r0, ∅,
          fun _ h ↦ by simp [domU] at h, fun _ h ↦ by simp [domJ] at h,
          fun _ h ↦ by simp [domJ] at h, fun _ h ↦ by simp [domU] at h,
          fun _ h ↦ by simp [domJ] at h, fun _ h ↦ by simp [domU] at h,
          fun _ h ↦ by simp [domJ] at h, by simp [quotaSum], Finset.empty_subset _,
          by simp [quotaSum], fun _ h ↦ by simp at h⟩
    | succ m ih =>
        intro hm_le
        rcases ih (by omega) with
          ⟨used, fMap, hMap, hMap', goodJ, hf_inj, hh_inj, hh'_inj, hf_mem, hh_mem,
            hdisj_fh, hdisj_hh', hused_card, hgood_sub, hgood_card, hgood_spec⟩ | hbad
        · let j : Fin t := ⟨m, by omega⟩
          have hj_le_t' : j ≤ t' := Fin.le_def.mpr (by omega : m ≤ t'.1)
          have hq_succ_j : quotaSum (m + 1) = quotaSum m + k_of j := hquota_succ m j.2
          have hdomJ_succ : domJ (m + 1) = domJ m ∪ ω j := by
            ext v; simp only [domJ, ω, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
              true_and, j, Fin.ext_iff]; omega
          have hdisj_domJ_ω : Disjoint (domJ m) (ω j) := Finset.disjoint_left.mpr fun v h1 h2 ↦ by
            have ha : (ℓ v).1 < m := (Finset.mem_filter.mp h1).2
            have hb : (ℓ v).1 = m := congrArg Fin.val (Finset.mem_filter.mp h2).2; omega
          have hdomJ_card : #(domJ (m + 1)) = #(domJ m) + #(ω j) := by
            rw [hdomJ_succ, Finset.card_union_of_disjoint hdisj_domJ_ω]
          have hj_not_domU : j ∉ domU m := by simp [domU, j]
          by_cases hact : active j
          · have hdomU_succ : domU (m + 1) = insert j (domU m) := by
              ext i; simp only [domU, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ,
                true_and, j, Fin.ext_iff]
              exact ⟨fun ⟨hlt, hi⟩ ↦ if hEq : i.1 = m then Or.inl hEq else Or.inr ⟨by omega, hi⟩,
                fun h ↦ h.elim (fun hEq ↦ ⟨by omega, (Fin.ext hEq : i = j) ▸ hact⟩)
                  (fun ⟨hlt, hi⟩ ↦ ⟨Nat.lt_succ_of_lt hlt, hi⟩)⟩
            have hdomU_card : #(domU (m + 1)) = #(domU m) + 1 := by
              rw [hdomU_succ, Finset.card_insert_of_notMem hj_not_domU]
            have hused_next_le : #used + 1 + #(ω j) + k_of j ≤ Fintype.card V + p := by
              have hdomU_bound : #(domU (m + 1)) ≤ Fintype.card V - 2 * p := by
                have h1 := Finset.card_le_card (fun x hx ↦ by
                  rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
                  exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hu_notJ i⟩ :
                    (domU (m + 1)).image u ⊆ Finset.univ \ J)
                rw [Finset.card_image_of_injective _ hu_inj,
                  Finset.card_sdiff_of_subset (Finset.subset_univ J), Finset.card_univ,
                  hJ_card] at h1
                exact h1
              have hdomJ_bound : #(domJ (m + 1)) ≤ 2 * p := hcardJ ▸ Finset.card_le_univ _
              have hqp := hquota_le_p (m + 1) hm_le
              have h2p_le : 2 * p ≤ Fintype.card V := hJ_card ▸ Finset.card_le_univ J
              omega
            by_cases hω_ne : (ω j).Nonempty
            · let R_tau : Finset R := Finset.univ \ used
              have hR_tau_card : #R_tau = Fintype.card R - #used := by
                rw [Finset.card_sdiff_of_subset (Finset.subset_univ used), Finset.card_univ]
              let k := #(ω j); let k_tau := k_of j
              let e_ω : Fin k ≃ ω j :=
                (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe])).symm
              let C : Fin k → R → ZMod p := fun i w ↦
                ∑ idx ∈ (Finset.univ.filter fun idx : Fin t ↦
                  G.Adj (e_ω i).1.1 (u idx)).erase j, edgeColor c w (fMap idx)
              have hk_tau_le_half : k_tau ≤ (k + 1) / 2 := by
                simp only [k_tau, k_of]; split_ifs with hlt
                · exact le_rfl
                · have : k = #(ω t') :=
                    congrArg (fun x ↦ #(ω x)) (le_antisymm hj_le_t' (not_lt.mp hlt)); omega
              by_cases hunblocked : ∃ u_star ∈ R_tau,
                  ∃ (S : Finset (Fin k)) (w w' : S → R),
                    #S = k_tau ∧
                    (∀ i : S, w i ∈ R_tau \ {u_star} ∧ w' i ∈ R_tau \ {u_star}) ∧
                    Function.Injective w ∧ Function.Injective w' ∧
                    (∀ i₁ i₂ : S, w i₁ ≠ w' i₂) ∧
                    ∀ i : S, edgeColor c u_star (w i) + C i.1 (w i) ≠
                      edgeColor c u_star (w' i) + C i.1 (w' i)
              · left
                obtain ⟨u_star, hu_star_mem, S, w, w', hS_card, hww'_mem, hw_inj, hw'_inj,
                  hww'_disj, hww'_ne⟩ := hunblocked
                have hR_ge : 1 + k + k_tau ≤ #R_tau := by
                  have h1 : p ≤ (3 + 3 * d) * p := by nlinarith only [hd, h2d]
                  omega
                obtain ⟨wFull, wFull', hw_S, hw_notS, hw_R, hwFull_inj, hwFull'_inj, hwFull_disj⟩ :=
                  extend_step3_pair hS_card (by omega) hR_ge hww'_mem hw_inj hw'_inj hww'_disj
                let used' : Finset R :=
                  used ∪ insert u_star (Finset.univ.image wFull ∪ S.image wFull')
                let hMap_new : J → R := fun v ↦
                  if hv : v ∈ ω j then wFull (e_ω.symm ⟨v, hv⟩) else hMap v
                let hMap'_new : J → R := fun v ↦
                  if hv : v ∈ ω j then wFull' (e_ω.symm ⟨v, hv⟩) else hMap' v
                have hu_not : u_star ∉ used := (Finset.mem_sdiff.mp hu_star_mem).2
                have hw_not : ∀ i, wFull i ∉ used := fun i ↦ (Finset.mem_sdiff.mp (hw_R i).1).2
                have hw'_not : ∀ i, wFull' i ∉ used :=
                  fun i ↦ (Finset.mem_sdiff.mp (hw_R i).2.2.1).2
                refine ⟨used', Function.update fMap j u_star, hMap_new, hMap'_new,
                  goodJ ∪ S.image (fun i ↦ (e_ω i).1),
                  hdomU_succ ▸ injOn_update_of_notMem hj_not_domU hf_inj hf_mem hu_not,
                  hdomJ_succ ▸ injOn_dite_union hdisj_domJ_ω hh_inj
                    (fun _ _ _ _ h ↦ congrArg Subtype.val (e_ω.symm.injective (hwFull_inj h)))
                    (fun v hv ↦ (hh_mem v hv).1) (fun _ _ ↦ hw_not _),
                  hdomJ_succ ▸ injOn_dite_union hdisj_domJ_ω hh'_inj
                    (fun _ _ _ _ h ↦ congrArg Subtype.val (e_ω.symm.injective (hwFull'_inj h)))
                    (fun v hv ↦ (hh_mem v hv).2) (fun _ _ ↦ hw'_not _),
                  ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
                · intro i hi; rw [hdomU_succ, Finset.mem_insert] at hi
                  rcases hi with rfl | hi
                  · simp [used']
                  · rw [Function.update_of_ne (fun h ↦ hj_not_domU (h ▸ hi) : i ≠ j)]
                    exact Finset.mem_union_left _ (hf_mem i hi)
                · intro v hv; rw [hdomJ_succ, Finset.mem_union] at hv
                  rcases hv with hv | hv
                  · have hn : v ∉ ω j := Finset.disjoint_left.mp hdisj_domJ_ω hv
                    simp only [hMap_new, hMap'_new, hn, ↓reduceDIte]
                    exact ⟨Finset.mem_union_left _ (hh_mem v hv).1,
                      Finset.mem_union_left _ (hh_mem v hv).2⟩
                  · simp only [hMap_new, hMap'_new, hv, ↓reduceDIte]
                    have hwIn : ∀ i, wFull i ∈ used' := fun i ↦
                      Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_union_left _
                        (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)))
                    refine ⟨hwIn _, ?_⟩
                    by_cases hiS : e_ω.symm ⟨v, hv⟩ ∈ S
                    · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem
                        (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_, hiS, rfl⟩)))
                    · rw [hw_notS _ hiS]; exact hwIn _
                · intro i hi v hv
                  rw [hdomU_succ, Finset.mem_insert] at hi; rw [hdomJ_succ, Finset.mem_union] at hv
                  rcases hi with rfl | hi <;> rcases hv with hv | hv
                  · have hn : v ∉ ω j := Finset.disjoint_left.mp hdisj_domJ_ω hv
                    simp only [Function.update_self, hMap_new, hMap'_new, hn, ↓reduceDIte]
                    exact ⟨fun h ↦ hu_not (h ▸ (hh_mem v hv).1),
                      fun h ↦ hu_not (h ▸ (hh_mem v hv).2)⟩
                  · simp only [Function.update_self, hMap_new, hMap'_new, hv, ↓reduceDIte]
                    exact ⟨(hw_R _).2.1.symm, (hw_R _).2.2.2.symm⟩
                  · have hn : v ∉ ω j := Finset.disjoint_left.mp hdisj_domJ_ω hv
                    simp only [Function.update_of_ne (fun h ↦ hj_not_domU (h ▸ hi) : i ≠ j),
                      hMap_new, hMap'_new, hn, ↓reduceDIte]
                    exact hdisj_fh i hi v hv
                  · simp only [Function.update_of_ne (fun h ↦ hj_not_domU (h ▸ hi) : i ≠ j),
                      hMap_new, hMap'_new, hv, ↓reduceDIte]
                    exact ⟨fun h ↦ hw_not _ (h ▸ hf_mem i hi), fun h ↦ hw'_not _ (h ▸ hf_mem i hi)⟩
                · intro v hv v' hv' hne; rw [hdomJ_succ, Finset.mem_union] at hv hv'
                  rcases hv with hv | hv <;> rcases hv' with hv' | hv'
                  · have hn1 : v ∉ ω j := Finset.disjoint_left.mp hdisj_domJ_ω hv
                    have hn2 : v' ∉ ω j := Finset.disjoint_left.mp hdisj_domJ_ω hv'
                    simp only [hMap_new, hMap'_new, hn1, hn2, ↓reduceDIte]
                    exact hdisj_hh' v hv v' hv' hne
                  · have hn1 : v ∉ ω j := Finset.disjoint_left.mp hdisj_domJ_ω hv
                    simp only [hMap_new, hMap'_new, hn1, hv', ↓reduceDIte]
                    exact fun h ↦ hw'_not _ (h ▸ (hh_mem v hv).1)
                  · have hn2 : v' ∉ ω j := Finset.disjoint_left.mp hdisj_domJ_ω hv'
                    simp only [hMap_new, hMap'_new, hv, hn2, ↓reduceDIte]
                    exact fun h ↦ hw_not _ (h.symm ▸ (hh_mem v' hv').2)
                  · simp only [hMap_new, hMap'_new, hv, hv', ↓reduceDIte]
                    exact hwFull_disj _ _ fun h ↦ hne (congrArg Subtype.val (e_ω.symm.injective h))
                · have h1 : #used' ≤ #used +
                      #(insert u_star (Finset.univ.image wFull ∪ S.image wFull')) :=
                    Finset.card_union_le _ _
                  have h2 := Finset.card_insert_le u_star (Finset.univ.image wFull ∪ S.image wFull')
                  have h3 := Finset.card_union_le (Finset.univ.image wFull) (S.image wFull')
                  have h4 : #(Finset.univ.image wFull) ≤ k :=
                    le_trans Finset.card_image_le (by simp)
                  have h5 : #(S.image wFull') ≤ k_tau :=
                    le_trans Finset.card_image_le (le_of_eq hS_card)
                  rw [hdomU_card, hdomJ_card, hq_succ_j]; omega
                · rw [hdomJ_succ]
                  refine Finset.union_subset (hgood_sub.trans Finset.subset_union_left)
                    fun v hv ↦ ?_
                  rcases Finset.mem_image.mp hv with ⟨i, _, rfl⟩
                  exact Finset.mem_union_right _ (e_ω i).2
                · have hdisj_good : Disjoint goodJ (S.image fun i ↦ (e_ω i).1) :=
                    hdisj_domJ_ω.mono hgood_sub fun v hv ↦ by
                      rcases Finset.mem_image.mp hv with ⟨i, _, rfl⟩; exact (e_ω i).2
                  have hinj_e : Function.Injective (fun i : Fin k ↦ (e_ω i).1) :=
                    Subtype.val_injective.comp e_ω.injective
                  rw [Finset.card_union_of_disjoint hdisj_good,
                    Finset.card_image_of_injective S hinj_e, hgood_card, hS_card, hq_succ_j]
                · intro v hv; rcases Finset.mem_union.mp hv with hv_old | hv_new
                  · have hv_dom : v ∈ domJ m := hgood_sub hv_old
                    have hvn : v ∉ ω j := Finset.disjoint_left.mp hdisj_domJ_ω hv_dom
                    simp only [hMap_new, hMap'_new, hvn, ↓reduceDIte]
                    rw [hcongr_upd rfl hv_dom, hcongr_upd rfl hv_dom]; exact hgood_spec v hv_old
                  · rcases Finset.mem_image.mp hv_new with ⟨i, hiS, rfl⟩
                    have hv_mem : (e_ω i).1 ∈ ω j := (e_ω i).2
                    have hsymm : e_ω.symm ⟨(e_ω i).1, hv_mem⟩ = i := by simp
                    simp only [hMap_new, hMap'_new, hv_mem, hsymm, ↓reduceDIte]
                    rw [(hw_S ⟨i, hiS⟩).1, (hw_S ⟨i, hiS⟩).2]
                    have hj_in : j ∈ Finset.univ.filter
                        (fun idx : Fin t ↦ G.Adj (e_ω i).1.1 (u idx)) := by
                      have hadj := hℓ_adj (e_ω i).1; rw [(Finset.mem_filter.mp hv_mem).2] at hadj
                      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩
                    have hsum_eq : ∀ x : R,
                        (∑ idx ∈ Finset.univ.filter (fun idx : Fin t ↦
                          G.Adj (e_ω i).1.1 (u idx)),
                          edgeColor c x (Function.update fMap j u_star idx)) =
                        edgeColor c u_star x + C i x := fun x ↦ by
                      rw [← Finset.add_sum_erase _ _ hj_in, Function.update_self,
                        edgeColor_comm c x u_star]
                      exact congrArg _ (Finset.sum_congr rfl fun idx hidx ↦ by
                        rw [Function.update_of_ne (Finset.ne_of_mem_erase hidx)])
                    rw [hsum_eq (w ⟨i, hiS⟩), hsum_eq (w' ⟨i, hiS⟩)]; exact hww'_ne ⟨i, hiS⟩
              · right
                have hR_tau_ge : Fintype.card V + p + (2 + 3 * d) * (k_tau - 1) ≤ #R_tau := by
                  have hpsi_eq :
                      (∑ idx ∈ Finset.univ.filter (· < j), (#(ω idx) + 1) / 2) = quotaSum m :=
                    (hquota_lt m (by omega)).symm
                  refine processOne_remaining_card_ge h2d hJ_card hJ_deg hR_card u hu_inj hu_mem
                    hu_anti ℓ hℓ_adj hℓ_max t' j hj_le_t' ht'_lt ht'_ge hω_ne rfl ?_
                  change Fintype.card R ≤ #R_tau + (#(domU m) + #(domJ m) +
                    ∑ idx ∈ Finset.univ.filter (· < j), (#(ω idx) + 1) / 2)
                  rw [hpsi_eq, hR_tau_card]
                  have := Finset.card_le_univ used; omega
                have hk_pos : 1 ≤ k := Finset.card_pos.mpr hω_ne
                have hk_le_2p : k ≤ 2 * p := hcardJ ▸ Finset.card_le_univ _
                have hk_tau_pos : 1 ≤ k_tau := by simp only [k_tau, k_of]; split_ifs <;> omega
                have hk'_lt_p : k_tau - 1 < p := by have := hquota_le_p (m + 1) hm_le; omega
                have h4k_le : 4 * k ≤ #R_tau := by
                  have hsq : 4 ≤ (d + 1) ^ 2 := by nlinarith only [hd]
                  have h8p : 8 * p ≤ 2 * (d + 1) ^ 2 * p := by nlinarith only [hsq]
                  omega
                have hreg : ∀ u_star ∈ R_tau,
                    ∃ (I_u : Finset (Fin k)) (L_u : Finset R),
                      L_u ⊆ R_tau ∧ u_star ∈ L_u ∧ #L_u = k_tau ∧ k < 2 * #I_u ∧
                      ∀ i ∈ I_u, ∀ w ∈ R_tau \ L_u, ∀ w' ∈ R_tau \ L_u,
                        edgeColor c w u_star + C i w = edgeColor c w' u_star + C i w' :=
                  fun u_star hu_star ↦ exists_regular_index_set_of_blocked c R_tau hu_star C hk_pos
                    hk_tau_pos hk_tau_le_half h4k_le (by omega)
                    (fun hblock ↦ hunblocked ⟨u_star, hu_star, hblock⟩)
                refine ⟨R_tau, k, k_tau - 1, C,
                  fun x ↦ if hx : x ∈ R_tau then (hreg x hx).choose else ∅,
                  fun x ↦ if hx : x ∈ R_tau then (hreg x hx).choose_spec.choose else ∅,
                  hk_pos, hk_le_2p, hk'_lt_p, hR_tau_ge, fun x hx ↦ ?_⟩
                have hspec := (hreg x hx).choose_spec.choose_spec
                simp only [hx, ↓reduceDIte]
                exact ⟨hspec.1, hspec.2.1, by omega, hspec.2.2.2.1, hspec.2.2.2.2⟩
            · left
              have hω_empty : ω j = ∅ := Finset.not_nonempty_iff_eq_empty.mp hω_ne
              have hj_lt_t' : j < t' := lt_of_le_of_ne hj_le_t' fun hEq ↦ hω_ne (hEq ▸ hωt'_ne)
              have hkj0 : k_of j = 0 := by simp [k_of, hj_lt_t', hω_empty]
              have hrem_pos : 0 < #(Finset.univ \ used) := by
                rw [Finset.card_sdiff_of_subset (Finset.subset_univ used), Finset.card_univ]
                have h1 : p ≤ (3 + 3 * d) * p := by nlinarith only [hd, h2d]
                omega
              obtain ⟨u_star, hu_star⟩ := Finset.card_pos.mp hrem_pos
              have hu_not : u_star ∉ used := (Finset.mem_sdiff.mp hu_star).2
              have hdomJ_eq : domJ (m + 1) = domJ m := by simp [hdomJ_succ, hω_empty]
              refine ⟨insert u_star used, Function.update fMap j u_star, hMap, hMap', goodJ,
                hdomU_succ ▸ injOn_update_of_notMem hj_not_domU hf_inj hf_mem hu_not,
                hdomJ_eq ▸ hh_inj, hdomJ_eq ▸ hh'_inj, ?_,
                fun v hv ↦ ⟨Finset.mem_insert_of_mem (hh_mem v (hdomJ_eq ▸ hv)).1,
                  Finset.mem_insert_of_mem (hh_mem v (hdomJ_eq ▸ hv)).2⟩, ?_,
                hdomJ_eq ▸ hdisj_hh',
                by rw [Finset.card_insert_of_notMem hu_not, hdomU_card, hdomJ_eq, hq_succ_j,
                  hkj0, add_zero]; omega,
                hdomJ_eq ▸ hgood_sub, by rw [hq_succ_j, hkj0, add_zero]; exact hgood_card,
                fun v hv ↦ by
                  rw [hcongr_upd rfl (hgood_sub hv), hcongr_upd rfl (hgood_sub hv)]
                  exact hgood_spec v hv⟩
              · intro i hi; rw [hdomU_succ, Finset.mem_insert] at hi
                rcases hi with rfl | hi
                · simp
                · rw [Function.update_of_ne (fun h ↦ hj_not_domU (h ▸ hi) : i ≠ j)]
                  exact Finset.mem_insert_of_mem (hf_mem i hi)
              · intro i hi v hv; rw [hdomU_succ, Finset.mem_insert] at hi; rw [hdomJ_eq] at hv
                rcases hi with rfl | hi
                · simp only [Function.update_self]
                  exact ⟨fun h ↦ hu_not (h ▸ (hh_mem v hv).1),
                    fun h ↦ hu_not (h ▸ (hh_mem v hv).2)⟩
                · rw [Function.update_of_ne (fun h ↦ hj_not_domU (h ▸ hi) : i ≠ j)]
                  exact hdisj_fh i hi v hv
          · left
            have hω_empty : ω j = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun v hv ↦
              hact ⟨v, (Finset.mem_filter.mp hv).2 ▸ hj_le_t',
                (Finset.mem_filter.mp hv).2 ▸ hℓ_adj v⟩
            have hj_lt_t' : j < t' := lt_of_le_of_ne hj_le_t' fun hEq ↦ by
              obtain ⟨v, hv⟩ := hωt'_ne
              exact hact ⟨v, le_of_eq (Finset.mem_filter.mp hv).2,
                hEq ▸ (Finset.mem_filter.mp hv).2 ▸ hℓ_adj v⟩
            have hkj0 : k_of j = 0 := by simp [k_of, hj_lt_t', hω_empty]
            have hdomU_eq : domU (m + 1) = domU m := by
              ext i; simp only [domU, Finset.mem_filter, Finset.mem_univ, true_and]
              refine ⟨fun ⟨hlt, ha⟩ ↦ ⟨?_, ha⟩, fun ⟨hlt, ha⟩ ↦ ⟨Nat.lt_succ_of_lt hlt, ha⟩⟩
              have : i.1 ≠ m := fun h ↦ hact ((Fin.ext h : i = j) ▸ ha); omega
            have hdomJ_eq : domJ (m + 1) = domJ m := by simp [hdomJ_succ, hω_empty]
            have hq_eq : quotaSum (m + 1) = quotaSum m := by rw [hq_succ_j, hkj0, add_zero]
            exact ⟨used, fMap, hMap, hMap', goodJ, hdomU_eq ▸ hf_inj, hdomJ_eq ▸ hh_inj,
              hdomJ_eq ▸ hh'_inj, hdomU_eq ▸ hf_mem, hdomJ_eq ▸ hh_mem,
              hdomU_eq ▸ hdomJ_eq ▸ hdisj_fh, hdomJ_eq ▸ hdisj_hh',
              hdomU_eq ▸ hdomJ_eq ▸ hq_eq ▸ hused_card, hdomJ_eq ▸ hgood_sub,
              hq_eq ▸ hgood_card, hgood_spec⟩
        · exact Or.inr hbad
  rcases hloop (t'.1 + 1) le_rfl with
    ⟨used, fMap, hMap, hMap', goodJ, hf_inj, hh_inj, hh'_inj, hf_mem, hh_mem,
      hdisj_fh, hdisj_hh', hused_card, hgood_sub, hgood_card, hgood_spec⟩ | hbad
  · left
    have hdomU_eq : domU (t'.1 + 1) = Finset.univ.filter fun j : Fin t ↦
        j ≤ t' ∧ ∃ v : J, ℓ v ≤ t' ∧ G.Adj v.1 (u j) := by
      ext j; simp only [domU, active, Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def]
      exact and_congr_left fun _ ↦ Nat.lt_succ_iff
    have hdomJ_eq : domJ (t'.1 + 1) = Finset.univ.filter fun v : J ↦ ℓ v ≤ t' := by
      ext v; simp only [domJ, Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def]; omega
    have hR_le : Fintype.card V + p ≤ Fintype.card R := by
      have : p ≤ (3 + 3 * d) * p := by nlinarith only [hd, h2d]
      omega
    exact extend_processOne_final hJ_card hR_le c u hu_inj hu_img hu_notJ ℓ hℓ_max t'
      used fMap hMap hMap' goodJ (domU (t'.1 + 1)) (domJ (t'.1 + 1)) hdomU_eq hdomJ_eq
      hf_inj hh_inj hh'_inj hf_mem hh_mem hdisj_fh hdisj_hh' (hquota_total ▸ hused_card)
      hgood_sub (hquota_total ▸ hgood_card) hgood_spec
  · exact Or.inr hbad

/-- Process 1 embedding dichotomy: either the greedy ordering embedding completes and produces
embeddings `f : {u : V // u ∉ J} ↪ R` and `h, h' : J ↪ R` with disjoint ranges, `h v ≠ h' v'` for
`v ≠ v'`, and at least `p` vertices `v ∈ J` whose star color sums differ under `h` and `h'`, or it
terminates early with a remaining set `R_tau` of cardinality at least
`Fintype.card V + p + (2 + 3 * d) * k'`, vertex colorings `C : Fin k → R → ZMod p`, and for every
`u ∈ R_tau` an exception set `L_u u` of cardinality `k' + 1` containing `u` and a regular index set
`I_u u` with `k < 2 * #(I_u u)`. -/
theorem processOne_dichotomy
    {V R : Type*} [Fintype V] [Fintype R] [DecidableEq V] [DecidableEq R]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {d p : ℕ} (hp : p.Prime) (h2d : 2 * d < p)
    (hn : 2 * (d + 1) ^ 2 * p ≤ Fintype.card V)
    {J : Finset V} (hJ_ind : G.IsIndepSet (J : Set V)) (hJ_card : #J = 2 * p)
    (hJ_deg : ∀ v ∈ J, 1 ≤ G.degree v ∧ G.degree v ≤ 2 * d)
    (hR_card : Fintype.card V + (3 + 3 * d) * p ≤ Fintype.card R)
    (c : TopEdgeLabeling R (ZMod p)) :
    (∃ (f : {u : V // u ∉ J} ↪ R) (h h' : J ↪ R),
      (∀ u : {u : V // u ∉ J}, ∀ v : J, f u ≠ h v ∧ f u ≠ h' v) ∧
      (∀ v v' : J, v ≠ v' → h v ≠ h' v') ∧
      p ≤ #(Finset.univ.filter fun v : J ↦
        starColorSum c (h v) (neighborImage G J f v.1) ≠
          starColorSum c (h' v) (neighborImage G J f v.1))) ∨
    (∃ (R_tau : Finset R) (k k' : ℕ) (C : Fin k → R → ZMod p)
      (I_u : R → Finset (Fin k)) (L_u : R → Finset R),
      1 ≤ k ∧
      k ≤ 2 * p ∧
      k' < p ∧
      Fintype.card V + p + (2 + 3 * d) * k' ≤ #R_tau ∧
      (∀ u ∈ R_tau,
        L_u u ⊆ R_tau ∧
        u ∈ L_u u ∧
        #(L_u u) = k' + 1 ∧
        k < 2 * #(I_u u) ∧
        ∀ i ∈ I_u u, ∀ w ∈ R_tau \ L_u u, ∀ w' ∈ R_tau \ L_u u,
          edgeColor c w u + C i w = edgeColor c w' u + C i w')) := by
  classical
  have hp2 : 2 ≤ p := hp.two_le
  have hd : 1 ≤ d := by
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < #J)
    have hdv := hJ_deg v hv; omega
  let U : Finset V := J.biUnion (fun v ↦ G.neighborFinset v)
  have hU_disj_J : ∀ x ∈ U, x ∉ J := fun x hx hxJ ↦ by
    rcases Finset.mem_biUnion.mp hx with ⟨v, hvJ, hxv⟩
    have hadj : G.Adj v x := (G.mem_neighborFinset v x).mp hxv
    exact G.isIndepSet_iff.mp hJ_ind hvJ hxJ (G.ne_of_adj hadj) hadj
  obtain ⟨u, hu_inj, hu_img, hu_anti⟩ := exists_desc_ordering U (fun x ↦ relDegree G x J)
  have hu_notJ : ∀ j : Fin #U, u j ∉ J := fun j ↦
    hU_disj_J (u j) (hu_img ▸ Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩)
  have hSv_ne : ∀ v : J, (Finset.univ.filter fun j : Fin #U ↦ G.Adj v.1 (u j)).Nonempty := by
    intro v
    have hdeg_pos : 0 < #(G.neighborFinset v.1) := by
      rw [G.card_neighborFinset_eq_degree]; exact lt_of_lt_of_le Nat.zero_lt_one (hJ_deg v.1 v.2).1
    obtain ⟨x, hx⟩ := Finset.card_pos.mp hdeg_pos
    have hxU : x ∈ Finset.univ.image u := hu_img.symm ▸ Finset.mem_biUnion.mpr ⟨v.1, v.2, hx⟩
    rcases Finset.mem_image.mp hxU with ⟨j, _, rfl⟩
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, (G.mem_neighborFinset v.1 (u j)).mp hx⟩⟩
  let ℓ : J → Fin #U := fun v ↦
    (Finset.univ.filter fun j : Fin #U ↦ G.Adj v.1 (u j)).max' (hSv_ne v)
  have hℓ_adj : ∀ v : J, G.Adj v.1 (u (ℓ v)) := fun v ↦
    (Finset.mem_filter.mp (Finset.max'_mem _ (hSv_ne v))).2
  have hℓ_max : ∀ (v : J) (j : Fin #U), G.Adj v.1 (u j) → j ≤ ℓ v := fun v j hadj ↦
    Finset.le_max' _ j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hadj⟩)
  let ω : Fin #U → Finset J := fun j ↦ Finset.univ.filter fun v : J ↦ ℓ v = j
  have hsum_ω : ∑ j : Fin #U, #(ω j) = 2 * p := by
    have hdisj : ((Finset.univ : Finset (Fin #U)) : Set (Fin #U)).PairwiseDisjoint ω :=
      fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun _ h1 h2 ↦
        hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    have hbi : (Finset.univ : Finset (Fin #U)).biUnion ω = Finset.univ := by ext v; simp [ω]
    rw [← Finset.card_biUnion hdisj, hbi, Finset.card_univ, Fintype.card_coe, hJ_card]
  have hsum_half : p ≤ ∑ j : Fin #U, (#(ω j) + 1) / 2 := by
    have : 2 * p ≤ 2 * ∑ j : Fin #U, (#(ω j) + 1) / 2 := by
      rw [← hsum_ω, Finset.mul_sum]; exact Finset.sum_le_sum fun _ _ ↦ by omega
    omega
  obtain ⟨t', ht'_lt, ht'_ge⟩ :=
    exists_threshold_index (by omega : 1 ≤ p) (fun j : Fin #U ↦ (#(ω j) + 1) / 2) hsum_half
  exact processOne_dichotomy_aux hd h2d hn hJ_card hJ_deg hR_card c u hu_inj hu_img hu_notJ
    hu_anti ℓ hℓ_adj hℓ_max t' ht'_lt ht'_ge

end ProcessOne

end Papers.arxiv_2604_10864
