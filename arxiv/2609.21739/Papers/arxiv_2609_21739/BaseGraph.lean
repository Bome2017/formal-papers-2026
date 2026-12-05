module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mihir Neve, Alexey Pokrovskiy, Andrey
   Shapiro, "Range of Clique Counts in Graphs", arXiv:2609.21739,
   https://arxiv.org/abs/2609.21739. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.Interval.Finset.Nat
public import Papers.arxiv_2609_21739.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.BitIndices
import Mathlib.Data.Nat.Bitwise
import Mathlib.Logic.Equiv.Set
import Mathlib.Tactic.Ring

/-!
# Base Graphs and Controlled Clique-Count Arithmetic

This module constructs the base graphs $H_x$ on $m + 2\ell$ vertices and proves their exact
clique-count decomposition for *Range of Clique Counts in Graphs* by Neve, Pokrovskiy, and Shapiro
(`arXiv:2609.21739`), formalized under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2609_21739.coreCliqueSet`, `Papers.arxiv_2609_21739.satelliteVertex`,
  `Papers.arxiv_2609_21739.satellitePart`: canonical partition of `Fin (m + 2 * ℓ)` into the
  $m$-vertex core $M_0$ and $\ell$ two-vertex satellite parts $M_1, \dots, M_\ell$.
* `Papers.arxiv_2609_21739.partA`, `Papers.arxiv_2609_21739.partB`,
  `Papers.arxiv_2609_21739.partBHalf`, `Papers.arxiv_2609_21739.partD`,
  `Papers.arxiv_2609_21739.partE`, `Papers.arxiv_2609_21739.psi`,
  `Papers.arxiv_2609_21739.partDEquiv`: explicit pairwise-disjoint vertex blocks inside $M_0$ and
  the binary indexing bijection $\psi : \{0, 1\}^\ell \to [1, 2^\ell]$.
* `Papers.arxiv_2609_21739.baseGraph`: the simple graph $H_x$ on `Fin (m + 2 * ℓ)` combining the
  core $m$-clique $M_0$, the complete $\ell$-partite satellite graph on $M_1, \dots, M_\ell$, and
  the binary-controlled cross edges between satellites and $A \sqcup B \sqcup D \sqcup E$.
* `Papers.arxiv_2609_21739.baseGraph_adj_core_core`,
  `Papers.arxiv_2609_21739.baseGraph_isClique_core`,
  `Papers.arxiv_2609_21739.baseGraph_adj_satellite_satellite`,
  `Papers.arxiv_2609_21739.baseGraph_adj_satellite_of_mem_core_iff`: core clique property,
  complete $\ell$-partite satellite adjacency, and core-satellite neighborhood API (the exact
  clique-count evaluation $\gamma(H_x)$ is proved in `BaseGraphCount.lean`).

## Source correspondence

* Section 3 (Constructing the Base Graphs, lines 146–307): vertex partition
  $V(H_x) = M_0 \sqcup M_1 \sqcup \dots \sqcup M_\ell$, core blocks $A, B_p, D, E_p \subseteq M_0$,
  bijection $\psi$ and binary decomposition (1), and core-satellite adjacencies from Figure 1.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_21739

open scoped Finset

/-! ### 1. Canonical Vertex Partition of `Fin (m + 2 * ℓ)` -/

/-- The $m$-vertex core subset $M_0 = \{0, \dots, m - 1\}$ inside `Fin (m + 2 * ℓ)`. -/
def coreCliqueSet (m ℓ : ℕ) : Set (Fin (m + 2 * ℓ)) :=
  {v | v.1 < m}

lemma coreCliqueSet_def (m ℓ : ℕ) :
    coreCliqueSet m ℓ = {v : Fin (m + 2 * ℓ) | v.1 < m} := by rfl

@[simp, grind =]
theorem mem_coreCliqueSet_iff {m ℓ : ℕ} {v : Fin (m + 2 * ℓ)} :
    v ∈ coreCliqueSet m ℓ ↔ v.1 < m := by rfl

instance instDecidableMemCoreCliqueSet (m ℓ : ℕ) : DecidablePred (· ∈ coreCliqueSet m ℓ) :=
  fun v ↦ decidable_of_iff (v.1 < m) mem_coreCliqueSet_iff.symm

/-- Canonical equivalence between `Fin m` and `coreCliqueSet m ℓ`. -/
def coreCliqueEquiv (m ℓ : ℕ) : Fin m ≃ coreCliqueSet m ℓ where
  toFun i := ⟨Fin.castAdd (2 * ℓ) i, i.2⟩
  invFun v := ⟨v.1.1, v.2⟩
  left_inv _ := Fin.ext rfl
  right_inv _ := Subtype.ext (Fin.ext rfl)

@[simp, grind =]
lemma coreCliqueEquiv_apply_val (m ℓ : ℕ) (i : Fin m) :
    ((coreCliqueEquiv m ℓ i).1 : Fin (m + 2 * ℓ)).1 = i.1 := by rfl

/-- The core subset `coreCliqueSet m ℓ` has cardinality $m$. -/
theorem card_coreCliqueSet (m ℓ : ℕ) : Fintype.card (coreCliqueSet m ℓ) = m := by
  rw [← Fintype.card_congr (coreCliqueEquiv m ℓ), Fintype.card_fin]

/-- `Set.ncard` companion to `card_coreCliqueSet`. -/
@[simp]
theorem ncard_coreCliqueSet (m ℓ : ℕ) : (coreCliqueSet m ℓ).ncard = m := by
  rw [Set.ncard_eq_toFinset_card', Set.toFinset_card, card_coreCliqueSet]

/-- The $k$-th vertex ($k \in \{0, 1\}$) of the $r$-th satellite part $M_r$, located at index
$m + 2r + k$ inside `Fin (m + 2 * ℓ)`. -/
def satelliteVertex (m ℓ : ℕ) (r : Fin ℓ) (k : Fin 2) : Fin (m + 2 * ℓ) :=
  ⟨m + 2 * r.1 + k.1, by omega⟩

@[simp, grind =]
lemma satelliteVertex_val (m ℓ : ℕ) (r : Fin ℓ) (k : Fin 2) :
    (satelliteVertex m ℓ r k).1 = m + 2 * r.1 + k.1 := by rfl

theorem satelliteVertex_notMem_coreCliqueSet (m ℓ : ℕ) (r : Fin ℓ) (k : Fin 2) :
    satelliteVertex m ℓ r k ∉ coreCliqueSet m ℓ := by
  simp only [mem_coreCliqueSet_iff, satelliteVertex_val]
  omega

/-- Satellite coordinates $(r, k) \in \mathrm{Fin}\,\ell \times \mathrm{Fin}\,2$ inject into
`Fin (m + 2 * ℓ)`. -/
theorem satelliteVertex_injective (m ℓ : ℕ) :
    Function.Injective (fun p : Fin ℓ × Fin 2 ↦ satelliteVertex m ℓ p.1 p.2) := by
  rintro ⟨r₁, k₁⟩ ⟨r₂, k₂⟩ h
  have hval : m + 2 * r₁.1 + k₁.1 = m + 2 * r₂.1 + k₂.1 := congrArg Fin.val h
  have hr : r₁.1 = r₂.1 := by omega
  have hk : k₁.1 = k₂.1 := by omega
  exact Prod.ext (Fin.ext hr) (Fin.ext hk)

@[simp]
theorem satelliteVertex_eq_iff {m ℓ : ℕ} {r₁ r₂ : Fin ℓ} {k₁ k₂ : Fin 2} :
    satelliteVertex m ℓ r₁ k₁ = satelliteVertex m ℓ r₂ k₂ ↔ r₁ = r₂ ∧ k₁ = k₂ :=
  ⟨fun h ↦ Prod.mk.inj (satelliteVertex_injective m ℓ h), fun ⟨hr, hk⟩ ↦ hr ▸ hk ▸ rfl⟩

/-- The $r$-th two-element satellite part $M_r = \{m + 2r, m + 2r + 1\}$ inside
`Fin (m + 2 * ℓ)`. -/
def satellitePart (m ℓ : ℕ) (r : Fin ℓ) : Set (Fin (m + 2 * ℓ)) :=
  {v | v.1 = m + 2 * r.1 ∨ v.1 = m + 2 * r.1 + 1}

lemma satellitePart_def (m ℓ : ℕ) (r : Fin ℓ) :
    satellitePart m ℓ r = {v : Fin (m + 2 * ℓ) | v.1 = m + 2 * r.1 ∨ v.1 = m + 2 * r.1 + 1} := by
  rfl

theorem mem_satellitePart_val_iff {m ℓ : ℕ} {r : Fin ℓ} {v : Fin (m + 2 * ℓ)} :
    v ∈ satellitePart m ℓ r ↔ v.1 = m + 2 * r.1 ∨ v.1 = m + 2 * r.1 + 1 := by rfl

instance instDecidableMemSatellitePart (m ℓ : ℕ) (r : Fin ℓ) :
    DecidablePred (· ∈ satellitePart m ℓ r) :=
  fun v ↦ decidable_of_iff (v.1 = m + 2 * r.1 ∨ v.1 = m + 2 * r.1 + 1)
    mem_satellitePart_val_iff.symm

@[simp, grind =]
theorem mem_satellitePart_iff {m ℓ : ℕ} {r : Fin ℓ} {v : Fin (m + 2 * ℓ)} :
    v ∈ satellitePart m ℓ r ↔ ∃ k : Fin 2, v = satelliteVertex m ℓ r k := by
  simp only [satellitePart, Set.mem_ofPred_eq]
  refine ⟨?_, ?_⟩
  · rintro (h0 | h1)
    · exact ⟨0, Fin.ext (by simpa using h0)⟩
    · exact ⟨1, Fin.ext (by simpa using h1)⟩
  · rintro ⟨⟨_ | _ | _, hk⟩, rfl⟩
    · simp
    · simp
    · omega

theorem satelliteVertex_mem_satellitePart (m ℓ : ℕ) (r : Fin ℓ) (k : Fin 2) :
    satelliteVertex m ℓ r k ∈ satellitePart m ℓ r :=
  mem_satellitePart_iff.mpr ⟨k, rfl⟩

/-- Explicit equivalence `Fin 2 ≃ satellitePart m ℓ r` sending $k$ to $s_r(k)$. -/
def satellitePartEquiv (m ℓ : ℕ) (r : Fin ℓ) : Fin 2 ≃ satellitePart m ℓ r where
  toFun k := ⟨satelliteVertex m ℓ r k, satelliteVertex_mem_satellitePart m ℓ r k⟩
  invFun v := ⟨v.1.1 - (m + 2 * r.1), by
    rcases mem_satellitePart_val_iff.mp v.2 with h0 | h1 <;> omega⟩
  left_inv k := by
    ext
    simp only [satelliteVertex_val]
    omega
  right_inv v := by
    apply Subtype.ext
    apply Fin.ext
    simp only [satelliteVertex_val]
    rcases mem_satellitePart_val_iff.mp v.2 with h0 | h1 <;> omega

@[simp, grind =]
lemma satellitePartEquiv_apply_coe (m ℓ : ℕ) (r : Fin ℓ) (k : Fin 2) :
    (satellitePartEquiv m ℓ r k : Fin (m + 2 * ℓ)) = satelliteVertex m ℓ r k := by rfl

/-- Each satellite part $M_r$ has cardinality $2$. -/
theorem card_satellitePart (m ℓ : ℕ) (r : Fin ℓ) :
    Fintype.card (satellitePart m ℓ r) = 2 := by
  rw [← Fintype.card_congr (satellitePartEquiv m ℓ r), Fintype.card_fin]

/-- `Set.ncard` companion to `card_satellitePart`. -/
@[simp]
theorem ncard_satellitePart (m ℓ : ℕ) (r : Fin ℓ) :
    (satellitePart m ℓ r).ncard = 2 := by
  rw [Set.ncard_eq_toFinset_card', Set.toFinset_card, card_satellitePart]

/-- The core set $M_0$ is disjoint from every satellite part $M_r$. -/
theorem disjoint_coreCliqueSet_satellitePart (m ℓ : ℕ) (r : Fin ℓ) :
    Disjoint (coreCliqueSet m ℓ) (satellitePart m ℓ r) := by
  rw [Set.disjoint_left]
  intro v hv hs
  obtain ⟨k, rfl⟩ := mem_satellitePart_iff.mp hs
  exact satelliteVertex_notMem_coreCliqueSet m ℓ r k hv

/-- Distinct satellite parts $M_{r_1}$ and $M_{r_2}$ are disjoint. -/
theorem pairwise_disjoint_satellitePart (m ℓ : ℕ) :
    Pairwise fun r₁ r₂ : Fin ℓ ↦ Disjoint (satellitePart m ℓ r₁) (satellitePart m ℓ r₂) := by
  intro r₁ r₂ hne
  rw [Set.disjoint_left]
  intro v hs₁ hs₂
  obtain ⟨k₁, rfl⟩ := mem_satellitePart_iff.mp hs₁
  obtain ⟨k₂, heq⟩ := mem_satellitePart_iff.mp hs₂
  exact hne (satelliteVertex_eq_iff.mp heq).1

/-- Every vertex of `Fin (m + 2 * ℓ)` lies either in `coreCliqueSet m ℓ` or in a unique satellite
part as `satelliteVertex m ℓ r k`. -/
theorem mem_coreCliqueSet_or_eq_satelliteVertex {m ℓ : ℕ} (v : Fin (m + 2 * ℓ)) :
    v ∈ coreCliqueSet m ℓ ∨ ∃ (r : Fin ℓ) (k : Fin 2), v = satelliteVertex m ℓ r k := by
  by_cases hv : v.1 < m
  · exact Or.inl hv
  · refine Or.inr ⟨⟨(v.1 - m) / 2, by omega⟩, ⟨(v.1 - m) % 2, by omega⟩, ?_⟩
    apply Fin.ext
    simp only [satelliteVertex_val]
    omega

/-! ### 2. Binary Indexing Bijection $\psi$ and Core Blocks $A, B, D, E \subseteq M_0$ -/

private def binaryVal {ℓ : ℕ} (v : Fin ℓ → Fin 2) : ℕ :=
  ∑ p : Fin ℓ, (v p).1 * 2 ^ p.1

private lemma binaryVal_lt_two_pow {ℓ : ℕ} (v : Fin ℓ → Fin 2) : binaryVal v < 2 ^ ℓ := by
  induction ℓ with
  | zero => simp [binaryVal]
  | succ ℓ ih =>
    unfold binaryVal
    rw [Fin.sum_univ_castSucc]
    have hpref : ∑ i : Fin ℓ, (v i.castSucc).1 * 2 ^ (i.castSucc).1 < 2 ^ ℓ := ih (v ∘ Fin.castSucc)
    have hlast : (v (Fin.last ℓ)).1 ≤ 1 := by omega
    have hmul : (v (Fin.last ℓ)).1 * 2 ^ (Fin.last ℓ).1 ≤ 2 ^ ℓ := by
      simpa [Fin.val_last] using Nat.mul_le_mul_right (2 ^ ℓ) hlast
    rw [pow_succ]
    omega

private lemma binaryVal_injective {ℓ : ℕ} : Function.Injective (binaryVal (ℓ := ℓ)) := by
  induction ℓ with
  | zero =>
    intro v₁ v₂ _
    funext i
    exact Fin.elim0 i
  | succ ℓ ih =>
    intro v₁ v₂ hEq
    unfold binaryVal at hEq
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc] at hEq
    simp only [Fin.val_castSucc, Fin.val_last] at hEq
    have hs₁ : binaryVal (v₁ ∘ Fin.castSucc) < 2 ^ ℓ := binaryVal_lt_two_pow _
    have hs₂ : binaryVal (v₂ ∘ Fin.castSucc) < 2 ^ ℓ := binaryVal_lt_two_pow _
    change binaryVal (v₁ ∘ Fin.castSucc) + (v₁ (Fin.last ℓ)).1 * 2 ^ ℓ =
      binaryVal (v₂ ∘ Fin.castSucc) + (v₂ (Fin.last ℓ)).1 * 2 ^ ℓ at hEq
    have hb₁ : (v₁ (Fin.last ℓ)).1 ≤ 1 := by omega
    have hb₂ : (v₂ (Fin.last ℓ)).1 ≤ 1 := by omega
    have hlast_val : (v₁ (Fin.last ℓ)).1 = (v₂ (Fin.last ℓ)).1 ∧
        binaryVal (v₁ ∘ Fin.castSucc) = binaryVal (v₂ ∘ Fin.castSucc) := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hb₁ with h10 | h11 <;>
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hb₂ with h20 | h21 <;>
        simp_all; omega
    have hpref := ih hlast_val.2
    funext i
    refine i.lastCases ?_ (fun j ↦ ?_)
    · exact Fin.ext hlast_val.1
    · exact congrFun hpref j

private noncomputable def binaryValEquiv (ℓ : ℕ) : (Fin ℓ → Fin 2) ≃ Fin (2 ^ ℓ) :=
  Equiv.ofBijective (fun v ↦ ⟨binaryVal v, binaryVal_lt_two_pow v⟩) <| by
    have hinj : Function.Injective (fun v : Fin ℓ → Fin 2 ↦
        (⟨binaryVal v, binaryVal_lt_two_pow v⟩ : Fin (2 ^ ℓ))) :=
      fun _ _ h ↦ binaryVal_injective (congrArg Fin.val h)
    refine ⟨hinj, (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, ?_⟩ |>.2⟩
    simp

@[simp]
private lemma binaryValEquiv_apply_val {ℓ : ℕ} (v : Fin ℓ → Fin 2) :
    (binaryValEquiv ℓ v).1 = binaryVal v := by rfl

/-- The $1$-indexed binary valuation $\psi(\mathbf{v}) = 1 + \sum_{p=0}^{\ell-1} v_p 2^p$ mapping
`Fin ℓ → Fin 2` onto $\{1, \dots, 2^\ell\}$. -/
def psi {ℓ : ℕ} (v : Fin ℓ → Fin 2) : ℕ :=
  1 + ∑ p : Fin ℓ, (v p).1 * 2 ^ p.1

lemma psi_def {ℓ : ℕ} (v : Fin ℓ → Fin 2) :
    psi v = 1 + ∑ p : Fin ℓ, (v p).1 * 2 ^ p.1 := by rfl

@[simp, grind =]
theorem psi_sub_one {ℓ : ℕ} (v : Fin ℓ → Fin 2) :
    psi v - 1 = ∑ p : Fin ℓ, (v p).1 * 2 ^ p.1 := by
  simp [psi]

theorem psi_mem_Icc {ℓ : ℕ} (v : Fin ℓ → Fin 2) : psi v ∈ Set.Icc 1 (2 ^ ℓ) := by
  have hlt := binaryVal_lt_two_pow v
  rw [psi_def]
  change 1 + binaryVal v ∈ Set.Icc 1 (2 ^ ℓ)
  simp only [Set.mem_Icc]
  omega

theorem psi_injective (ℓ : ℕ) : Function.Injective (psi (ℓ := ℓ)) := by
  intro v₁ v₂ h
  apply binaryVal_injective
  have : 1 + binaryVal v₁ = 1 + binaryVal v₂ := h
  omega

/-- Explicit equivalence `(Fin ℓ → Fin 2) ≃ Set.Icc 1 (2 ^ ℓ)` induced by `psi`. -/
noncomputable def psiEquivIcc (ℓ : ℕ) : (Fin ℓ → Fin 2) ≃ Set.Icc 1 (2 ^ ℓ) where
  toFun v := ⟨psi v, psi_mem_Icc v⟩
  invFun j := (binaryValEquiv ℓ).symm ⟨j.1 - 1, by
    have hj := j.2; simp only [Set.mem_Icc] at hj; omega⟩
  left_inv v := by
    have hlt := binaryVal_lt_two_pow v
    have hval : (⟨psi v - 1, by rw [psi_sub_one]; exact hlt⟩ : Fin (2 ^ ℓ)) =
        binaryValEquiv ℓ v := by
      ext; simp [psi, binaryVal]
    exact (congrArg (binaryValEquiv ℓ).symm hval).trans ((binaryValEquiv ℓ).symm_apply_apply v)
  right_inv j := by
    apply Subtype.ext
    have hj : 1 ≤ j.1 ∧ j.1 ≤ 2 ^ ℓ := Set.mem_Icc.mp j.2
    have hlt : j.1 - 1 < 2 ^ ℓ := by omega
    have hval := congrArg Fin.val ((binaryValEquiv ℓ).apply_symm_apply ⟨j.1 - 1, hlt⟩)
    simp only [binaryValEquiv_apply_val] at hval
    dsimp only
    change 1 + binaryVal ((binaryValEquiv ℓ).symm ⟨j.1 - 1, hlt⟩) = j.1
    omega

/-- `psi` maps `Set.univ` bijectively onto `Set.Icc 1 (2 ^ ℓ)`. -/
theorem bijOn_psi (ℓ : ℕ) : Set.BijOn (psi (ℓ := ℓ)) Set.univ (Set.Icc 1 (2 ^ ℓ)) := by
  refine ⟨fun v _ ↦ psi_mem_Icc v, fun v₁ _ v₂ _ h ↦ psi_injective ℓ h, fun y hy ↦ ?_⟩
  refine ⟨(psiEquivIcc ℓ).symm ⟨y, hy⟩, Set.mem_univ _, ?_⟩
  exact congrArg Subtype.val ((psiEquivIcc ℓ).apply_symm_apply ⟨y, hy⟩)

/-- Exact identity $\sum_{p=0}^{\ell-1} 2^{p+1} + 2 = 2^{\ell+1}$ used to bound $|B|$. -/
theorem sum_two_pow_succ_add_two (ℓ : ℕ) :
    (∑ p : Fin ℓ, 2 ^ (p.1 + 1)) + 2 = 2 ^ (ℓ + 1) := by
  induction ℓ with
  | zero => simp
  | succ ℓ ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    have hpow : 2 ^ (ℓ + 1 + 1) = 2 ^ (ℓ + 1) + 2 ^ (ℓ + 1) := by ring
    omega

/-- Strict size bound $|A| + |B| + |D| + |E| < a + (\ell + 3) 2^\ell \le m$ ensuring that the core
blocks fit disjointly inside `Fin m`. -/
theorem core_blocks_size_lt (a ℓ : ℕ) :
    a + (∑ p : Fin ℓ, 2 ^ (p.1 + 1)) + (ℓ + 1) * 2 ^ ℓ < a + (ℓ + 3) * 2 ^ ℓ := by
  have hB := sum_two_pow_succ_add_two ℓ
  have hpow : 2 ^ (ℓ + 1) = 2 * 2 ^ ℓ := by ring
  have hlin : (ℓ + 3) * 2 ^ ℓ = 2 * 2 ^ ℓ + (ℓ + 1) * 2 ^ ℓ := by ring
  omega

private def offsetB (a r : ℕ) : ℕ :=
  a + (2 ^ (r + 1) - 2)

private def offsetD (a ℓ : ℕ) : ℕ :=
  a + (2 ^ (ℓ + 1) - 2)

private def offsetE (a ℓ r : ℕ) : ℕ :=
  offsetD a ℓ + 2 ^ ℓ + r * 2 ^ ℓ

private lemma offsetE_end_lt {a ℓ m : ℕ} (haℓm : a + (ℓ + 3) * 2 ^ ℓ ≤ m) :
    offsetD a ℓ + (ℓ + 1) * 2 ^ ℓ < m := by
  have h1 : 2 ≤ 2 ^ (ℓ + 1) := by
    have : 2 ^ 1 ≤ 2 ^ (ℓ + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    simpa using this
  have hpow : 2 ^ (ℓ + 1) = 2 * 2 ^ ℓ := by ring
  have hlin : (ℓ + 3) * 2 ^ ℓ = 2 * 2 ^ ℓ + (ℓ + 1) * 2 ^ ℓ := by ring
  unfold offsetD
  omega

/-- Block $A \subseteq \mathrm{Fin}\, m$ of size $a$. -/
def finPartA (a m : ℕ) : Set (Fin m) :=
  {u | u.1 < a}

/-- Block $B_r \subseteq \mathrm{Fin}\, m$ of size $2^{r+1}$ for $r \in \mathrm{Fin}\, \ell$. -/
def finPartB (a ℓ m : ℕ) (r : Fin ℓ) : Set (Fin m) :=
  {u | offsetB a r.1 ≤ u.1 ∧ u.1 < offsetB a r.1 + 2 ^ (r.1 + 1)}

/-- Half-block $B_{r,k} \subseteq B_r \subseteq \mathrm{Fin}\, m$ of size $2^r$ for
$k \in \mathrm{Fin}\, 2$. -/
def finPartBHalf (a ℓ m : ℕ) (r : Fin ℓ) (k : Fin 2) : Set (Fin m) :=
  {u | offsetB a r.1 + k.1 * 2 ^ r.1 ≤ u.1 ∧ u.1 < offsetB a r.1 + (k.1 + 1) * 2 ^ r.1}

/-- Block $D \subseteq \mathrm{Fin}\, m$ of size $2^\ell$ indexed by binary vectors in
`Fin ℓ → Fin 2`. -/
def finPartD (a ℓ m : ℕ) : Set (Fin m) :=
  {u | offsetD a ℓ ≤ u.1 ∧ u.1 < offsetD a ℓ + 2 ^ ℓ}

/-- Block $E_r \subseteq \mathrm{Fin}\, m$ of size $2^\ell$ for $r \in \mathrm{Fin}\, \ell$. -/
def finPartE (a ℓ m : ℕ) (r : Fin ℓ) : Set (Fin m) :=
  {u | offsetE a ℓ r.1 ≤ u.1 ∧ u.1 < offsetE a ℓ r.1 + 2 ^ ℓ}

/-- Core block $A \subseteq M_0 \subseteq \mathrm{Fin}\,(m + 2\ell)$ of size $a$. -/
def partA (a ℓ m : ℕ) : Set (Fin (m + 2 * ℓ)) :=
  {u | u.1 < a ∧ u.1 < m}

/-- Core block $B_r \subseteq M_0 \subseteq \mathrm{Fin}\,(m + 2\ell)$ of size $2^{r+1}$. -/
def partB (a ℓ m : ℕ) (r : Fin ℓ) : Set (Fin (m + 2 * ℓ)) :=
  {u | offsetB a r.1 ≤ u.1 ∧ u.1 < offsetB a r.1 + 2 ^ (r.1 + 1) ∧ u.1 < m}

/-- Half-block $B_{r,k} \subseteq B_r$ of size $2^r$ for $k \in \mathrm{Fin}\, 2$; satellite
$s_r(1)$ is adjacent to `partBHalf a ℓ m r 0` and $s_r(0)$ has no neighbours in `partB a ℓ m r`. -/
def partBHalf (a ℓ m : ℕ) (r : Fin ℓ) (k : Fin 2) : Set (Fin (m + 2 * ℓ)) :=
  {u | offsetB a r.1 + k.1 * 2 ^ r.1 ≤ u.1 ∧ u.1 < offsetB a r.1 + (k.1 + 1) * 2 ^ r.1 ∧ u.1 < m}

/-- Core block $D \subseteq M_0 \subseteq \mathrm{Fin}\,(m + 2\ell)$ of size $2^\ell$. -/
def partD (a ℓ m : ℕ) : Set (Fin (m + 2 * ℓ)) :=
  {u | offsetD a ℓ ≤ u.1 ∧ u.1 < offsetD a ℓ + 2 ^ ℓ ∧ u.1 < m}

/-- Core block $E_r \subseteq M_0 \subseteq \mathrm{Fin}\,(m + 2\ell)$ of size $2^\ell$. -/
def partE (a ℓ m : ℕ) (r : Fin ℓ) : Set (Fin (m + 2 * ℓ)) :=
  {u | offsetE a ℓ r.1 ≤ u.1 ∧ u.1 < offsetE a ℓ r.1 + 2 ^ ℓ ∧ u.1 < m}

@[simp, grind =]
theorem mem_partA_iff {a ℓ m : ℕ} {u : Fin (m + 2 * ℓ)} :
    u ∈ partA a ℓ m ↔ u.1 < a ∧ u.1 < m := by rfl

theorem mem_partB_iff {a ℓ m : ℕ} {r : Fin ℓ} {u : Fin (m + 2 * ℓ)} :
    u ∈ partB a ℓ m r ↔
      a + (2 ^ (r.1 + 1) - 2) ≤ u.1 ∧
        u.1 < a + (2 ^ (r.1 + 1) - 2) + 2 ^ (r.1 + 1) ∧ u.1 < m := by
  rfl

theorem mem_partBHalf_iff {a ℓ m : ℕ} {r : Fin ℓ} {k : Fin 2} {u : Fin (m + 2 * ℓ)} :
    u ∈ partBHalf a ℓ m r k ↔
      a + (2 ^ (r.1 + 1) - 2) + k.1 * 2 ^ r.1 ≤ u.1 ∧
        u.1 < a + (2 ^ (r.1 + 1) - 2) + (k.1 + 1) * 2 ^ r.1 ∧ u.1 < m := by rfl

theorem mem_partD_iff {a ℓ m : ℕ} {u : Fin (m + 2 * ℓ)} :
    u ∈ partD a ℓ m ↔
      a + (2 ^ (ℓ + 1) - 2) ≤ u.1 ∧ u.1 < a + (2 ^ (ℓ + 1) - 2) + 2 ^ ℓ ∧ u.1 < m := by rfl

theorem mem_partE_iff {a ℓ m : ℕ} {r : Fin ℓ} {u : Fin (m + 2 * ℓ)} :
    u ∈ partE a ℓ m r ↔
      a + (2 ^ (ℓ + 1) - 2) + 2 ^ ℓ + r.1 * 2 ^ ℓ ≤ u.1 ∧
        u.1 < a + (2 ^ (ℓ + 1) - 2) + 2 ^ ℓ + r.1 * 2 ^ ℓ + 2 ^ ℓ ∧ u.1 < m := by rfl

instance instDecidableMemPartA (a ℓ m : ℕ) : DecidablePred (· ∈ partA a ℓ m) :=
  fun _ ↦ decidable_of_iff _ mem_partA_iff.symm

instance instDecidableMemPartB (a ℓ m : ℕ) (r : Fin ℓ) : DecidablePred (· ∈ partB a ℓ m r) :=
  fun _ ↦ decidable_of_iff _ mem_partB_iff.symm

instance instDecidableMemPartBHalf (a ℓ m : ℕ) (r : Fin ℓ) (k : Fin 2) :
    DecidablePred (· ∈ partBHalf a ℓ m r k) :=
  fun _ ↦ decidable_of_iff _ mem_partBHalf_iff.symm

instance instDecidableMemPartD (a ℓ m : ℕ) : DecidablePred (· ∈ partD a ℓ m) :=
  fun _ ↦ decidable_of_iff _ mem_partD_iff.symm

instance instDecidableMemPartE (a ℓ m : ℕ) (r : Fin ℓ) : DecidablePred (· ∈ partE a ℓ m r) :=
  fun _ ↦ decidable_of_iff _ mem_partE_iff.symm

theorem partA_subset_coreCliqueSet (a ℓ m : ℕ) : partA a ℓ m ⊆ coreCliqueSet m ℓ :=
  fun _ h ↦ h.2

theorem partB_subset_coreCliqueSet (a ℓ m : ℕ) (r : Fin ℓ) : partB a ℓ m r ⊆ coreCliqueSet m ℓ :=
  fun _ h ↦ h.2.2

theorem partBHalf_subset_partB (a ℓ m : ℕ) (r : Fin ℓ) (k : Fin 2) :
    partBHalf a ℓ m r k ⊆ partB a ℓ m r := by
  intro u ⟨hlo, hhi, hm⟩
  have hk : k.1 + 1 ≤ 2 := by omega
  have hmul : (k.1 + 1) * 2 ^ r.1 ≤ 2 ^ (r.1 + 1) := by
    rw [pow_succ']
    exact Nat.mul_le_mul_right (2 ^ r.1) hk
  exact ⟨by omega, by omega, hm⟩

theorem partB_eq_union_partBHalf (a ℓ m : ℕ) (r : Fin ℓ) :
    partB a ℓ m r = partBHalf a ℓ m r 0 ∪ partBHalf a ℓ m r 1 := by
  ext u
  simp only [partB, partBHalf, Set.mem_union, Set.mem_ofPred_eq, Fin.val_zero, zero_mul, add_zero,
    zero_add, one_mul, Fin.val_one]
  have hpow : 2 ^ (r.1 + 1) = (1 + 1) * 2 ^ r.1 := by ring
  omega

theorem disjoint_partBHalf (a ℓ m : ℕ) (r : Fin ℓ) :
    Disjoint (partBHalf a ℓ m r 0) (partBHalf a ℓ m r 1) := by
  rw [Set.disjoint_left]
  intro u h0 h1
  simp only [partBHalf, Set.mem_ofPred_eq, Fin.val_zero, zero_mul, add_zero, zero_add, one_mul,
    Fin.val_one] at h0 h1
  omega

theorem partD_subset_coreCliqueSet (a ℓ m : ℕ) : partD a ℓ m ⊆ coreCliqueSet m ℓ :=
  fun _ h ↦ h.2.2

theorem partE_subset_coreCliqueSet (a ℓ m : ℕ) (r : Fin ℓ) : partE a ℓ m r ⊆ coreCliqueSet m ℓ :=
  fun _ h ↦ h.2.2

theorem partA_eq_image_finPartA (a ℓ m : ℕ) :
    partA a ℓ m = Fin.castAdd (2 * ℓ) '' finPartA a m := by
  ext u
  simp only [partA, finPartA, Set.mem_ofPred_eq, Set.mem_image]
  refine ⟨fun ⟨ha, hm⟩ ↦ ⟨⟨u.1, hm⟩, ha, Fin.ext rfl⟩, ?_⟩
  rintro ⟨i, hi, rfl⟩
  exact ⟨hi, i.2⟩

private def intervalPartEquiv {N s len : ℕ} {S : Set (Fin N)} (h : s + len ≤ N)
    (hS : ∀ u : Fin N, u ∈ S ↔ s ≤ u.1 ∧ u.1 < s + len) :
    Fin len ≃ S where
  toFun i := ⟨⟨s + i.1, by omega⟩, (hS _).mpr ⟨by simp, by simp⟩⟩
  invFun u := ⟨u.1.1 - s, by have hu := (hS u.1).mp u.2; omega⟩
  left_inv i := Fin.ext (by simp)
  right_inv u := Subtype.ext (Fin.ext (by have hu := (hS u.1).mp u.2; simp; omega))

private lemma offsetB_end_le_offsetD {a ℓ : ℕ} (r : Fin ℓ) :
    offsetB a r.1 + 2 ^ (r.1 + 1) ≤ offsetD a ℓ := by
  unfold offsetB offsetD
  have h1 : 2 ≤ 2 ^ (r.1 + 1) := by
    have : 2 ^ 1 ≤ 2 ^ (r.1 + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    simpa using this
  have h2 : 2 ^ (r.1 + 2) ≤ 2 ^ (ℓ + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hdouble : 2 ^ (r.1 + 1) + 2 ^ (r.1 + 1) = 2 ^ (r.1 + 2) := by ring
  omega

private lemma offsetE_end_le_m {a ℓ m : ℕ} (haℓm : a + (ℓ + 3) * 2 ^ ℓ ≤ m) (r : Fin ℓ) :
    offsetE a ℓ r.1 + 2 ^ ℓ ≤ m := by
  have hr : (r.1 + 1) * 2 ^ ℓ ≤ ℓ * 2 ^ ℓ := Nat.mul_le_mul_right (2 ^ ℓ) (by omega)
  have hlt := offsetE_end_lt haℓm
  unfold offsetE
  have hlin : r.1 * 2 ^ ℓ + 2 ^ ℓ = (r.1 + 1) * 2 ^ ℓ := by ring
  have hlin2 : 2 ^ ℓ + ℓ * 2 ^ ℓ = (ℓ + 1) * 2 ^ ℓ := by ring
  omega

/-- Under $a + (\ell + 3) 2^\ell \le m$, `partA a ℓ m` has cardinality $a$. -/
theorem card_partA {a ℓ m : ℕ} (haℓm : a + (ℓ + 3) * 2 ^ ℓ ≤ m) :
    Fintype.card (partA a ℓ m) = a := by
  have ham : a ≤ m := by omega
  have heq : Fin a ≃ partA a ℓ m :=
    intervalPartEquiv (s := 0) (len := a) (by omega) fun u ↦ by
      simp only [partA, Set.mem_ofPred_eq, zero_le, zero_add, true_and]; omega
  rw [← Fintype.card_congr heq, Fintype.card_fin]

/-- Under $a + (\ell + 3) 2^\ell \le m$, `partB a ℓ m r` has cardinality $2^{r+1}$. -/
theorem card_partB {a ℓ m : ℕ} (haℓm : a + (ℓ + 3) * 2 ^ ℓ ≤ m) (r : Fin ℓ) :
    Fintype.card (partB a ℓ m r) = 2 ^ (r.1 + 1) := by
  have hle1 := offsetB_end_le_offsetD r (a := a)
  have hle2 := offsetE_end_lt haℓm
  have hbm : offsetB a r.1 + 2 ^ (r.1 + 1) ≤ m := by omega
  have heq : Fin (2 ^ (r.1 + 1)) ≃ partB a ℓ m r :=
    intervalPartEquiv (s := offsetB a r.1) (by omega) fun u ↦ by
      simp only [partB, Set.mem_ofPred_eq]; omega
  rw [← Fintype.card_congr heq, Fintype.card_fin]

/-- Under $a + (\ell + 3) 2^\ell \le m$, `partBHalf a ℓ m r k` has cardinality $2^r$. -/
theorem card_partBHalf {a ℓ m : ℕ} (haℓm : a + (ℓ + 3) * 2 ^ ℓ ≤ m) (r : Fin ℓ) (k : Fin 2) :
    Fintype.card (partBHalf a ℓ m r k) = 2 ^ r.1 := by
  have hle1 := offsetB_end_le_offsetD r (a := a)
  have hle2 := offsetE_end_lt haℓm
  have hk : (k.1 + 1) * 2 ^ r.1 ≤ 2 ^ (r.1 + 1) := by
    rw [pow_succ']; exact Nat.mul_le_mul_right (2 ^ r.1) (by omega)
  have hbm : offsetB a r.1 + (k.1 + 1) * 2 ^ r.1 ≤ m := by omega
  have heq : Fin (2 ^ r.1) ≃ partBHalf a ℓ m r k :=
    intervalPartEquiv (s := offsetB a r.1 + k.1 * 2 ^ r.1) (len := 2 ^ r.1)
      (by have : (k.1 + 1) * 2 ^ r.1 = k.1 * 2 ^ r.1 + 2 ^ r.1 := by ring
          omega)
      fun u ↦ by
        simp only [partBHalf, Set.mem_ofPred_eq]
        have : (k.1 + 1) * 2 ^ r.1 = k.1 * 2 ^ r.1 + 2 ^ r.1 := by ring
        omega
  rw [← Fintype.card_congr heq, Fintype.card_fin]

/-- Explicit equivalence `(Fin ℓ → Fin 2) ≃ partD a ℓ m` indexing vertices of $D$ by binary
vectors via `offsetD a ℓ + (psi v - 1)`. -/
noncomputable def partDEquiv {a ℓ m : ℕ} (haℓm : a + (ℓ + 3) * 2 ^ ℓ ≤ m) :
    (Fin ℓ → Fin 2) ≃ partD a ℓ m :=
  have hdm : offsetD a ℓ + 2 ^ ℓ ≤ m := by
    have hlt := offsetE_end_lt haℓm
    have hmul : 2 ^ ℓ ≤ (ℓ + 1) * 2 ^ ℓ := Nat.le_mul_of_pos_left (2 ^ ℓ) (by omega)
    omega
  (binaryValEquiv ℓ).trans <|
    intervalPartEquiv (N := m + 2 * ℓ) (s := offsetD a ℓ) (len := 2 ^ ℓ) (by omega) fun u ↦ by
      simp only [partD, Set.mem_ofPred_eq]; omega

@[simp, grind =]
lemma partDEquiv_apply_val {a ℓ m : ℕ} (haℓm : a + (ℓ + 3) * 2 ^ ℓ ≤ m) (v : Fin ℓ → Fin 2) :
    ((partDEquiv haℓm v : partD a ℓ m) : Fin (m + 2 * ℓ)).1 =
      a + (2 ^ (ℓ + 1) - 2) + (psi v - 1) := by
  simp [partDEquiv, intervalPartEquiv, binaryVal, offsetD]

/-- Under $a + (\ell + 3) 2^\ell \le m$, `partD a ℓ m` has cardinality $2^\ell$. -/
theorem card_partD {a ℓ m : ℕ} (haℓm : a + (ℓ + 3) * 2 ^ ℓ ≤ m) :
    Fintype.card (partD a ℓ m) = 2 ^ ℓ := by
  rw [← Fintype.card_congr (partDEquiv haℓm)]
  simp

/-- Under $a + (\ell + 3) 2^\ell \le m$, `partE a ℓ m r` has cardinality $2^\ell$. -/
theorem card_partE {a ℓ m : ℕ} (haℓm : a + (ℓ + 3) * 2 ^ ℓ ≤ m) (r : Fin ℓ) :
    Fintype.card (partE a ℓ m r) = 2 ^ ℓ := by
  have hem := offsetE_end_le_m haℓm r
  have heq : Fin (2 ^ ℓ) ≃ partE a ℓ m r :=
    intervalPartEquiv (s := offsetE a ℓ r.1) (by omega) fun u ↦ by
      simp only [partE, Set.mem_ofPred_eq]; omega
  rw [← Fintype.card_congr heq, Fintype.card_fin]

/-- Pairwise disjointness of the $B_r$ blocks for $r \in \mathrm{Fin}\,\ell$. -/
theorem pairwise_disjoint_partB (a ℓ m : ℕ) :
    Pairwise fun r₁ r₂ : Fin ℓ ↦ Disjoint (partB a ℓ m r₁) (partB a ℓ m r₂) := by
  intro r₁ r₂ hne
  rw [Set.disjoint_left]
  intro u hu₁ hu₂
  simp only [partB, Set.mem_ofPred_eq] at hu₁ hu₂
  rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · have hpow : 2 ^ (r₁.1 + 2) ≤ 2 ^ (r₂.1 + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have h1 : 2 ≤ 2 ^ (r₁.1 + 1) := by
      have : 2 ^ 1 ≤ 2 ^ (r₁.1 + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      simpa using this
    have hd : 2 ^ (r₁.1 + 1) + 2 ^ (r₁.1 + 1) = 2 ^ (r₁.1 + 2) := by ring
    unfold offsetB at hu₁ hu₂
    omega
  · have hpow : 2 ^ (r₂.1 + 2) ≤ 2 ^ (r₁.1 + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have h1 : 2 ≤ 2 ^ (r₂.1 + 1) := by
      have : 2 ^ 1 ≤ 2 ^ (r₂.1 + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      simpa using this
    have hd : 2 ^ (r₂.1 + 1) + 2 ^ (r₂.1 + 1) = 2 ^ (r₂.1 + 2) := by ring
    unfold offsetB at hu₁ hu₂
    omega

/-- Pairwise disjointness of the $E_r$ blocks for $r \in \mathrm{Fin}\,\ell$. -/
theorem pairwise_disjoint_partE (a ℓ m : ℕ) :
    Pairwise fun r₁ r₂ : Fin ℓ ↦ Disjoint (partE a ℓ m r₁) (partE a ℓ m r₂) := by
  intro r₁ r₂ hne
  rw [Set.disjoint_left]
  intro u hu₁ hu₂
  simp only [partE, Set.mem_ofPred_eq, offsetE] at hu₁ hu₂
  rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · have hm : (r₁.1 + 1) * 2 ^ ℓ ≤ r₂.1 * 2 ^ ℓ := Nat.mul_le_mul_right (2 ^ ℓ) (by omega)
    have hl : r₁.1 * 2 ^ ℓ + 2 ^ ℓ = (r₁.1 + 1) * 2 ^ ℓ := by ring
    omega
  · have hm : (r₂.1 + 1) * 2 ^ ℓ ≤ r₁.1 * 2 ^ ℓ := Nat.mul_le_mul_right (2 ^ ℓ) (by omega)
    have hl : r₂.1 * 2 ^ ℓ + 2 ^ ℓ = (r₂.1 + 1) * 2 ^ ℓ := by ring
    omega

theorem disjoint_partA_partB (a ℓ m : ℕ) (r : Fin ℓ) :
    Disjoint (partA a ℓ m) (partB a ℓ m r) := by
  rw [Set.disjoint_left]; intro u ha hb
  simp only [partA, partB, Set.mem_ofPred_eq, offsetB] at ha hb; omega

theorem disjoint_partA_partD (a ℓ m : ℕ) :
    Disjoint (partA a ℓ m) (partD a ℓ m) := by
  rw [Set.disjoint_left]; intro u ha hd
  simp only [partA, partD, Set.mem_ofPred_eq, offsetD] at ha hd; omega

theorem disjoint_partA_partE (a ℓ m : ℕ) (r : Fin ℓ) :
    Disjoint (partA a ℓ m) (partE a ℓ m r) := by
  rw [Set.disjoint_left]; intro u ha he
  simp only [partA, partE, Set.mem_ofPred_eq, offsetE, offsetD] at ha he; omega

theorem disjoint_partB_partD (a ℓ m : ℕ) (r : Fin ℓ) :
    Disjoint (partB a ℓ m r) (partD a ℓ m) := by
  rw [Set.disjoint_left]; intro u hb hd
  have hbd := offsetB_end_le_offsetD r (a := a)
  simp only [partB, partD, Set.mem_ofPred_eq] at hb hd; omega

theorem disjoint_partB_partE (a ℓ m : ℕ) (r₁ r₂ : Fin ℓ) :
    Disjoint (partB a ℓ m r₁) (partE a ℓ m r₂) := by
  rw [Set.disjoint_left]; intro u hb he
  have hbd := offsetB_end_le_offsetD r₁ (a := a)
  simp only [partB, partE, Set.mem_ofPred_eq, offsetE] at hb he; omega

theorem disjoint_partD_partE (a ℓ m : ℕ) (r : Fin ℓ) :
    Disjoint (partD a ℓ m) (partE a ℓ m r) := by
  rw [Set.disjoint_left]; intro u hd he
  simp only [partD, partE, Set.mem_ofPred_eq, offsetE] at hd he; omega

/-! ### 3. Binary Decomposition Set $I_x$ and Active Vectors $D_x$ -/

/-- The $1$-indexed bit-support set
$I_x = \{j \in [1, 2^\ell] : \mathrm{testBit}\,(x - 1)\,(j - 1)\}$ of $x - 1$. -/
def bitIndexSet (ℓ x : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (2 ^ ℓ)).filter fun j ↦ Nat.testBit (x - 1) (j - 1)

/-- The set $D_x \subseteq \{0, 1\}^\ell$ of binary vectors whose $\psi$-index belongs to $I_x$. -/
def activeVectors (ℓ x : ℕ) : Finset (Fin ℓ → Fin 2) :=
  Finset.univ.filter fun v ↦ Nat.testBit (x - 1) (psi v - 1)

@[simp, grind =]
theorem mem_activeVectors_iff {ℓ x : ℕ} {v : Fin ℓ → Fin 2} :
    v ∈ activeVectors ℓ x ↔ Nat.testBit (x - 1) (psi v - 1) = true := by
  simp [activeVectors]

theorem mem_activeVectors_iff_psi_mem_bitIndexSet {ℓ x : ℕ} {v : Fin ℓ → Fin 2} :
    v ∈ activeVectors ℓ x ↔ psi v ∈ bitIndexSet ℓ x := by
  have hmem : psi v ∈ Finset.Icc 1 (2 ^ ℓ) := Finset.mem_Icc.mpr (psi_mem_Icc v)
  simp [activeVectors, bitIndexSet, hmem]

/-- Binary sum identity $x - 1 = \sum_{j \in I_x} 2^{j - 1}$ for $x \in [1, 2^{2^\ell}]$. -/
theorem sub_one_eq_sum_bitIndexSet {ℓ x : ℕ} (hx : x ∈ Set.Icc 1 (2 ^ 2 ^ ℓ)) :
    x - 1 = ∑ j ∈ bitIndexSet ℓ x, 2 ^ (j - 1) := by
  have hx1 : x - 1 < 2 ^ 2 ^ ℓ := by
    simp only [Set.mem_Icc] at hx; omega
  have hbits : (Finset.range (2 ^ ℓ)).filter (fun i ↦ Nat.testBit (x - 1) i) =
      (x - 1).bitIndices.toFinset := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, List.mem_toFinset, Nat.mem_bitIndices]
    refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
    by_contra hge
    have hpow : 2 ^ (2 ^ ℓ) ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
    have hle : 2 ^ i ≤ x - 1 := Nat.two_pow_le_of_mem_bitIndices (Nat.mem_bitIndices.mpr h)
    omega
  have hsum0 : ∑ i ∈ (Finset.range (2 ^ ℓ)).filter (fun i ↦ Nat.testBit (x - 1) i), 2 ^ i =
      x - 1 := by
    rw [hbits, List.sum_toFinset _ Nat.bitIndices_nodup]
    exact Nat.sum_map_two_pow_bitIndices (x - 1)
  rw [← hsum0]
  refine Finset.sum_bij (fun i _ ↦ i + 1) ?_ ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_range] at hi
    simp only [bitIndexSet, Finset.mem_filter, Finset.mem_Icc, add_tsub_cancel_right]
    exact ⟨⟨by omega, by omega⟩, hi.2⟩
  · intro i₁ _ i₂ _ h; omega
  · intro j hj
    simp only [bitIndexSet, Finset.mem_filter, Finset.mem_Icc] at hj
    refine ⟨j - 1, ?_, by omega⟩
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, hj.2⟩
  · intro i _; simp

/-- Binary sum identity over active vectors $D_x$:
$x - 1 = \sum_{\mathbf{v} \in D_x} 2^{\sum_p v_p 2^p}$ for $x \in [1, 2^{2^\ell}]$. -/
theorem sub_one_eq_sum_activeVectors {ℓ x : ℕ} (hx : x ∈ Set.Icc 1 (2 ^ 2 ^ ℓ)) :
    x - 1 = ∑ v ∈ activeVectors ℓ x, 2 ^ (∑ p : Fin ℓ, (v p).1 * 2 ^ p.1) := by
  rw [sub_one_eq_sum_bitIndexSet hx]
  symm
  refine Finset.sum_bij (fun v _ ↦ psi v) ?_ ?_ ?_ ?_
  · intro v hv
    exact mem_activeVectors_iff_psi_mem_bitIndexSet.mp hv
  · intro v₁ _ v₂ _ h
    exact psi_injective ℓ h
  · intro j hj
    have hjIcc : j ∈ Set.Icc 1 (2 ^ ℓ) := Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1
    obtain ⟨v, _, rfl⟩ := (bijOn_psi ℓ).surjOn hjIcc
    exact ⟨v, mem_activeVectors_iff_psi_mem_bitIndexSet.mpr hj, rfl⟩
  · intro v _
    rw [psi_sub_one]

/-! ### 4. Construction and Adjacency API of the Base Graph `baseGraph` ($H_x$) -/

/-- Predicate characterizing when the satellite vertex $s_r(k)$ is adjacent to a core vertex
$u \in M_0$ in the base graph $H_x$. -/
def satelliteCoreAdjPred {a ℓ m : ℕ} (haℓm : a + (ℓ + 3) * 2 ^ ℓ ≤ m) (x : ℕ)
    (r : Fin ℓ) (k : Fin 2) (u : Fin (m + 2 * ℓ)) : Prop :=
  u ∈ partA a ℓ m ∨
  (∃ p : Fin ℓ, p ≠ r ∧ u ∈ partB a ℓ m p) ∨
  (k = 1 ∧ u ∈ partBHalf a ℓ m r 0) ∨
  (∃ p : Fin ℓ, p ≠ r ∧ u ∈ partE a ℓ m p) ∨
  (∃ v : Fin ℓ → Fin 2, u = (partDEquiv haℓm v).1 ∧ v r = k ∧ Nat.testBit (x - 1) (psi v - 1))

lemma satelliteCoreAdjPred_iff {a ℓ m : ℕ} {haℓm : a + (ℓ + 3) * 2 ^ ℓ ≤ m} {x : ℕ}
    {r : Fin ℓ} {k : Fin 2} {u : Fin (m + 2 * ℓ)} :
    satelliteCoreAdjPred haℓm x r k u ↔
      u ∈ partA a ℓ m ∨
      (∃ p : Fin ℓ, p ≠ r ∧ u ∈ partB a ℓ m p) ∨
      (k = 1 ∧ u ∈ partBHalf a ℓ m r 0) ∨
      (∃ p : Fin ℓ, p ≠ r ∧ u ∈ partE a ℓ m p) ∨
      (∃ v : Fin ℓ → Fin 2,
        u = (partDEquiv haℓm v).1 ∧ v r = k ∧ Nat.testBit (x - 1) (psi v - 1)) := by
  rfl

private lemma satelliteCoreAdjPred_mem_core {a ℓ m : ℕ} {haℓm : a + (ℓ + 3) * 2 ^ ℓ ≤ m} {x : ℕ}
    {r : Fin ℓ} {k : Fin 2} {u : Fin (m + 2 * ℓ)}
    (h : satelliteCoreAdjPred haℓm x r k u) : u ∈ coreCliqueSet m ℓ := by
  rcases h with hA | ⟨p, _, hB⟩ | ⟨_, hBh⟩ | ⟨p, _, hE⟩ | ⟨v, rfl, _, _⟩
  · exact partA_subset_coreCliqueSet a ℓ m hA
  · exact partB_subset_coreCliqueSet a ℓ m p hB
  · exact partB_subset_coreCliqueSet a ℓ m r (partBHalf_subset_partB a ℓ m r 0 hBh)
  · exact partE_subset_coreCliqueSet a ℓ m p hE
  · exact partD_subset_coreCliqueSet a ℓ m (partDEquiv haℓm v).2

/-- Symmetric adjacency relation on `Fin (m + 2 * ℓ)` defining the base graph $H_x$. -/
private def baseGraphAdj {a ℓ m : ℕ} (haℓm : a + (ℓ + 3) * 2 ^ ℓ ≤ m) (x : ℕ)
    (u w : Fin (m + 2 * ℓ)) : Prop :=
  (u ∈ coreCliqueSet m ℓ ∧ w ∈ coreCliqueSet m ℓ ∧ u ≠ w) ∨
  (∃ (r₁ r₂ : Fin ℓ) (k₁ k₂ : Fin 2),
    r₁ ≠ r₂ ∧ u = satelliteVertex m ℓ r₁ k₁ ∧ w = satelliteVertex m ℓ r₂ k₂) ∨
  (∃ (r : Fin ℓ) (k : Fin 2),
    u = satelliteVertex m ℓ r k ∧ satelliteCoreAdjPred haℓm x r k w) ∨
  (∃ (r : Fin ℓ) (k : Fin 2),
    w = satelliteVertex m ℓ r k ∧ satelliteCoreAdjPred haℓm x r k u)

/-- The base graph $H_x$ on `Fin (m + 2 * ℓ)`: `coreCliqueSet m ℓ` is an $m$-clique, the satellites
$M_1, \dots, M_\ell$ form a complete $\ell$-partite graph, and edges between $M_r$ and $M_0$ are
governed by `satelliteCoreAdjPred`. -/
def baseGraph (a ℓ m : ℕ) (haℓm : a + (ℓ + 3) * 2 ^ ℓ ≤ m) (x : ℕ) :
    SimpleGraph (Fin (m + 2 * ℓ)) where
  Adj := baseGraphAdj haℓm x
  symm := ⟨by
    intro u w h
    rcases h with ⟨hu, hw, hne⟩ | ⟨r₁, r₂, k₁, k₂, hne, rfl, rfl⟩ |
      ⟨r, k, rfl, hw⟩ | ⟨r, k, rfl, hu⟩
    · exact Or.inl ⟨hw, hu, hne.symm⟩
    · exact Or.inr (Or.inl ⟨r₂, r₁, k₂, k₁, hne.symm, rfl, rfl⟩)
    · exact Or.inr (Or.inr (Or.inr ⟨r, k, rfl, hw⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨r, k, rfl, hu⟩))⟩
  loopless := ⟨by
    intro u h
    rcases h with ⟨_, _, hne⟩ | ⟨r₁, r₂, k₁, k₂, hne, rfl, heq⟩ |
      ⟨r, k, rfl, hu⟩ | ⟨r, k, rfl, hu⟩
    · exact hne rfl
    · exact hne (satelliteVertex_eq_iff.mp heq).1
    · exact satelliteVertex_notMem_coreCliqueSet m ℓ r k (satelliteCoreAdjPred_mem_core hu)
    · exact satelliteVertex_notMem_coreCliqueSet m ℓ r k (satelliteCoreAdjPred_mem_core hu)⟩

/-- Any two distinct vertices of `coreCliqueSet m ℓ` are adjacent in `baseGraph`. -/
theorem baseGraph_adj_core_core {a ℓ m : ℕ} (haℓm : a + (ℓ + 3) * 2 ^ ℓ ≤ m) (x : ℕ)
    {u w : Fin (m + 2 * ℓ)} (hu : u ∈ coreCliqueSet m ℓ) (hw : w ∈ coreCliqueSet m ℓ) :
    (baseGraph a ℓ m haℓm x).Adj u w ↔ u ≠ w := by
  refine ⟨fun h ↦ (baseGraph a ℓ m haℓm x).ne_of_adj h, fun hne ↦ Or.inl ⟨hu, hw, hne⟩⟩

/-- The core subset `coreCliqueSet m ℓ` forms a clique in `baseGraph a ℓ m haℓm x`. -/
theorem baseGraph_isClique_core (a ℓ m : ℕ) (haℓm : a + (ℓ + 3) * 2 ^ ℓ ≤ m) (x : ℕ) :
    (baseGraph a ℓ m haℓm x).IsClique (coreCliqueSet m ℓ) :=
  fun _ hu _ hw hne ↦ (baseGraph_adj_core_core haℓm x hu hw).mpr hne

/-- Two satellite vertices $s_{r_1}(k_1)$ and $s_{r_2}(k_2)$ are adjacent in `baseGraph` if and
only if they belong to distinct parts ($r_1 \ne r_2$). -/
@[simp, grind =]
theorem baseGraph_adj_satellite_satellite {a ℓ m : ℕ} (haℓm : a + (ℓ + 3) * 2 ^ ℓ ≤ m) (x : ℕ)
    (r₁ r₂ : Fin ℓ) (k₁ k₂ : Fin 2) :
    (baseGraph a ℓ m haℓm x).Adj (satelliteVertex m ℓ r₁ k₁) (satelliteVertex m ℓ r₂ k₂) ↔
      r₁ ≠ r₂ := by
  refine ⟨fun h ↦ ?_, fun hne ↦ Or.inr (Or.inl ⟨r₁, r₂, k₁, k₂, hne, rfl, rfl⟩)⟩
  rcases h with ⟨hu, _, _⟩ | ⟨r₁', r₂', k₁', k₂', hne, h1, h2⟩ | ⟨r, k, _, hw⟩ | ⟨r, k, _, hu⟩
  · exact False.elim (satelliteVertex_notMem_coreCliqueSet m ℓ r₁ k₁ hu)
  · obtain ⟨rfl, _⟩ := satelliteVertex_eq_iff.mp h1
    obtain ⟨rfl, _⟩ := satelliteVertex_eq_iff.mp h2
    exact hne
  · exact False.elim
      (satelliteVertex_notMem_coreCliqueSet m ℓ r₂ k₂ (satelliteCoreAdjPred_mem_core hw))
  · exact False.elim
      (satelliteVertex_notMem_coreCliqueSet m ℓ r₁ k₁ (satelliteCoreAdjPred_mem_core hu))

/-- Exact characterization of adjacency between a satellite vertex $s_r(k)$ and a core vertex
$u \in M_0$ in `baseGraph`. -/
theorem baseGraph_adj_satellite_core_iff {a ℓ m : ℕ} (haℓm : a + (ℓ + 3) * 2 ^ ℓ ≤ m) (x : ℕ)
    (r : Fin ℓ) (k : Fin 2) {u : Fin (m + 2 * ℓ)} :
    (baseGraph a ℓ m haℓm x).Adj (satelliteVertex m ℓ r k) u ↔
      (u ∈ coreCliqueSet m ℓ → False) ∧
        (∃ (r₂ : Fin ℓ) (k₂ : Fin 2), r ≠ r₂ ∧ u = satelliteVertex m ℓ r₂ k₂) ∨
      satelliteCoreAdjPred haℓm x r k u := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases h with ⟨hs, _, _⟩ | ⟨r₁, r₂, k₁, k₂, hne, hs, rfl⟩ |
      ⟨r', k', hs, hu⟩ | ⟨r', k', rfl, hs⟩
    · exact False.elim (satelliteVertex_notMem_coreCliqueSet m ℓ r k hs)
    · obtain ⟨rfl, rfl⟩ := satelliteVertex_eq_iff.mp hs
      exact Or.inl ⟨satelliteVertex_notMem_coreCliqueSet m ℓ r₂ k₂, ⟨r₂, k₂, hne, rfl⟩⟩
    · obtain ⟨rfl, rfl⟩ := satelliteVertex_eq_iff.mp hs
      exact Or.inr hu
    · exact False.elim
        (satelliteVertex_notMem_coreCliqueSet m ℓ r k (satelliteCoreAdjPred_mem_core hs))
  · rcases h with ⟨_, r₂, k₂, hne, rfl⟩ | hu
    · exact Or.inr (Or.inl ⟨r, r₂, k, k₂, hne, rfl, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨r, k, rfl, hu⟩))

/-- Simplified characterization of adjacency between $s_r(k)$ and a core vertex
$u \in \mathrm{coreCliqueSet}\, m\, \ell$. -/
@[simp]
theorem baseGraph_adj_satellite_of_mem_core_iff {a ℓ m : ℕ} (haℓm : a + (ℓ + 3) * 2 ^ ℓ ≤ m)
    (x : ℕ) (r : Fin ℓ) (k : Fin 2) {u : Fin (m + 2 * ℓ)} (hu : u ∈ coreCliqueSet m ℓ) :
    (baseGraph a ℓ m haℓm x).Adj (satelliteVertex m ℓ r k) u ↔
      satelliteCoreAdjPred haℓm x r k u := by
  rw [baseGraph_adj_satellite_core_iff]
  simp [hu]

end Papers.arxiv_2609_21739
