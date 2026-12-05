module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinying Tang, Wenqian Zhang, "Spectral
   radius and maximum matching covered graphs with bounded matching number", arXiv:2606.06157
   (v1), https://arxiv.org/abs/2606.06157v1. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ExtremalGraphTheory.CliqueJoin
public import PaperLib.Combinatorics.SimpleGraph.MatchingNumber
public import PaperLib.Combinatorics.SpectralGraph.SpectralRadius
public import PaperLib.Combinatorics.SpectralGraph.BipartiteSpectrum
public import PaperLib.LinearAlgebra.Matrix.EquitablePartition
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Extremal Graphs, Family `G_{n,k}`, and Quotient Spectra for `arXiv:2606.06157`

This module defines the extremal graphs $G_0 = K_{(n-k)/2} \vee \frac{n+k}{2} K_1$,
$H_b = K_b \vee (K_{n-k-2b+1} \cup (k+b-1) K_1)$, and $H_0 = H_2$ on canonical `CliqueJoin` and
`Modular` `SimpleGraph` carriers, formalizes $\mathcal{G}_{n,k}$ from Section 3 of Tang–Zhang
(`arXiv:2606.06157`), computes exact vertex counts and matching numbers, establishes equitable
partitions and characteristic polynomials `phiHb`, `phiG0`, `phiH0` of `quotientMatHb` and
`quotientMatG0`, derives $\rho(G_0)$ and $\rho(H_0) > n - k - 2$, under standard Lean axioms.

## Main declarations

- `G0Graph`, `HbGraph`, `H0Graph`, `HbGraphTopIsoG0Graph`, `card_G0Graph`, `card_HbGraph`,
  `card_H0Graph`, `connected_G0Graph`, `connected_HbGraph`, `connected_H0Graph`
- `InFamilyG`, `Iso.inFamilyG_iff`, `matchingNumber_G0Graph`, `matchingNumber_HbGraph`,
  `G0Graph_mem_inFamilyG`, `HbGraph_mem_inFamilyG`, `H0Graph_mem_inFamilyG`
- `quotientMatHb`, `phiHb`, `charpoly_quotientMatHb`, `isGreatest_isRoot_phiHb_adjSpectralRadius`,
  `adjSpectralRadius_lt_of_phiHb_pos`
- `quotientMatG0`, `phiG0`, `charpoly_quotientMatG0`, `isGreatest_isRoot_phiG0_adjSpectralRadius`,
  `eval_phiG0_nonneg_of_ge_adjSpectralRadius`, `adjSpectralRadius_G0Graph_eq`
- `adjSpectralRadius_H0Graph_gt`, `phiH0`, `eval_phiH0_nonneg_of_ge_adjSpectralRadius`
-/

public section

namespace Papers.arxiv_2606_06157

open SimpleGraph Matrix Polynomial

/-! ### 1. Extremal Graph Families `G_0`, `H_b`, and `H_0` -/

section ExtremalGraphs

/-- The extremal join graph $G_0 = K_{(n-k)/2} \vee \frac{n+k}{2} K_1$
(`arXiv:2606.06157`, §3). -/
def G0Graph (n k : ℕ) : SimpleGraph (Fin ((n - k) / 2) ⊕ Fin ((n + k) / 2)) :=
  (⊤ : SimpleGraph (Fin ((n - k) / 2))).join (⊥ : SimpleGraph (Fin ((n + k) / 2)))
/-- Definitional unfolding of `G0Graph`. -/
theorem G0Graph_def (n k : ℕ) :
    G0Graph n k =
      (⊤ : SimpleGraph (Fin ((n - k) / 2))).join (⊥ : SimpleGraph (Fin ((n + k) / 2))) := by rfl
/-- Pointwise adjacency equivalence for `G0Graph`. -/
theorem G0Graph_adj {n k : ℕ} {x y : Fin ((n - k) / 2) ⊕ Fin ((n + k) / 2)} :
    ((⊤ : SimpleGraph (Fin ((n - k) / 2))).join (⊥ : SimpleGraph (Fin ((n + k) / 2)))).Adj
        x y ↔ (G0Graph n k).Adj x y := by rfl
/-- Decidability of adjacency in `G0Graph`. -/
instance instDecidableRelG0GraphAdj (n k : ℕ) : DecidableRel (G0Graph n k).Adj :=
  fun _ _ ↦ decidable_of_iff _ G0Graph_adj

@[simp] theorem G0Graph_adj_inl {n k : ℕ} {u v : Fin ((n - k) / 2)} :
    (G0Graph n k).Adj (.inl u) (.inl v) ↔ u ≠ v := by
  rw [G0Graph_def, SimpleGraph.join_adj_inl, SimpleGraph.top_adj]
@[simp] theorem G0Graph_adj_inr {n k : ℕ} (u v : Fin ((n + k) / 2)) :
    ¬ (G0Graph n k).Adj (.inr u) (.inr v) := by
  rw [G0Graph_def, SimpleGraph.join_adj_inr, SimpleGraph.bot_adj]; exact id
@[simp] theorem G0Graph_adj_inl_inr {n k : ℕ} (u : Fin ((n - k) / 2)) (v : Fin ((n + k) / 2)) :
    (G0Graph n k).Adj (.inl u) (.inr v) := by rw [G0Graph_def]; trivial
@[simp] theorem G0Graph_adj_inr_inl {n k : ℕ} (v : Fin ((n + k) / 2)) (u : Fin ((n - k) / 2)) :
    (G0Graph n k).Adj (.inr v) (.inl u) := by rw [G0Graph_def]; trivial

/-- `G0Graph n k` is connected whenever `k + 2 ≤ n`. -/
theorem connected_G0Graph {n k : ℕ} (hn : k + 2 ≤ n) : (G0Graph n k).Connected := by
  have : Nonempty (Fin ((n - k) / 2)) := ⟨⟨0, by omega⟩⟩
  rw [G0Graph_def]; exact SimpleGraph.connected_join_of_left SimpleGraph.connected_top

/-- Under `k ≤ n` and `2 ∣ n - k`, `G0Graph n k` has order `n`. -/
theorem card_G0Graph {n k : ℕ} (hk : k ≤ n) (hpar : 2 ∣ n - k) :
    Fintype.card (Fin ((n - k) / 2) ⊕ Fin ((n + k) / 2)) = n := by
  rcases hpar with ⟨q, hq⟩; simp only [Fintype.card_sum, Fintype.card_fin]; omega

/-- The intermediate clique-join family $H_b = K_b \vee (K_{n-k-2b+1} \cup (k+b-1) K_1)$,
realized on `SimpleGraph.extremalJoinClique`. -/
def HbGraph (n k b : ℕ) :
    SimpleGraph (Fin b ⊕ (Fin (n - k - 2 * b + 1) ⊕ Σ _ : Fin (k + b - 1), Fin 1)) :=
  SimpleGraph.extremalJoinClique b (n - k - 2 * b + 1) (k + b - 1) 1
/-- Definitional unfolding of `HbGraph`. -/
theorem HbGraph_def (n k b : ℕ) :
    HbGraph n k b = SimpleGraph.extremalJoinClique b (n - k - 2 * b + 1) (k + b - 1) 1 := by rfl
/-- Pointwise adjacency equivalence for `HbGraph`. -/
theorem HbGraph_adj {n k b : ℕ}
    {x y : Fin b ⊕ (Fin (n - k - 2 * b + 1) ⊕ Σ _ : Fin (k + b - 1), Fin 1)} :
    (SimpleGraph.extremalJoinClique b (n - k - 2 * b + 1) (k + b - 1) 1).Adj x y ↔
      (HbGraph n k b).Adj x y := by rfl
/-- Decidability of adjacency in `HbGraph`. -/
instance instDecidableRelHbGraphAdj (n k b : ℕ) : DecidableRel (HbGraph n k b).Adj :=
  fun _ _ ↦ decidable_of_iff _ HbGraph_adj

@[simp] theorem HbGraph_adj_inl {n k b : ℕ} {u v : Fin b} :
    (HbGraph n k b).Adj (.inl u) (.inl v) ↔ u ≠ v := by
  rw [HbGraph_def]; exact SimpleGraph.extremalJoinClique_adj_inl
@[simp] theorem HbGraph_adj_inl_inr {n k b : ℕ}
    (u : Fin b) (v : Fin (n - k - 2 * b + 1) ⊕ Σ _ : Fin (k + b - 1), Fin 1) :
    (HbGraph n k b).Adj (.inl u) (.inr v) := by
  rw [HbGraph_def]; exact SimpleGraph.extremalJoinClique_adj_inl_inr u v
@[simp] theorem HbGraph_adj_inr_inl {n k b : ℕ}
    (v : Fin (n - k - 2 * b + 1) ⊕ Σ _ : Fin (k + b - 1), Fin 1) (u : Fin b) :
    (HbGraph n k b).Adj (.inr v) (.inl u) := by
  rw [HbGraph_def]; exact SimpleGraph.extremalJoinClique_adj_inr_inl v u
@[simp] theorem HbGraph_adj_inr_inl_inr_inl {n k b : ℕ} {u v : Fin (n - k - 2 * b + 1)} :
    (HbGraph n k b).Adj (.inr (.inl u)) (.inr (.inl v)) ↔ u ≠ v := by
  rw [HbGraph_def]; exact SimpleGraph.extremalJoinClique_adj_inr_inl_inr_inl
@[simp] theorem HbGraph_adj_inr_inr_inr_inr {n k b : ℕ} {u v : Σ _ : Fin (k + b - 1), Fin 1} :
    ¬ (HbGraph n k b).Adj (.inr (.inr u)) (.inr (.inr v)) := by
  rw [HbGraph_def, SimpleGraph.extremalJoinClique_adj_inr_inr_inr_inr]
  rintro ⟨hne, heq⟩; rcases u with ⟨i, x⟩; rcases v with ⟨j, y⟩; dsimp only at heq; subst heq
  exact hne (congrArg (Sigma.mk i) (Subsingleton.elim x y))
@[simp] theorem not_HbGraph_adj_inr_inl_inr_inr {n k b : ℕ}
    (u : Fin (n - k - 2 * b + 1)) (v : Σ _ : Fin (k + b - 1), Fin 1) :
    ¬ (HbGraph n k b).Adj (.inr (.inl u)) (.inr (.inr v)) := by
  rw [HbGraph_def]; exact SimpleGraph.not_extremalJoinClique_adj_inr_inl_inr_inr u v
@[simp] theorem not_HbGraph_adj_inr_inr_inr_inl {n k b : ℕ}
    (u : Σ _ : Fin (k + b - 1), Fin 1) (v : Fin (n - k - 2 * b + 1)) :
    ¬ (HbGraph n k b).Adj (.inr (.inr u)) (.inr (.inl v)) := by
  rw [HbGraph_def]; exact SimpleGraph.not_extremalJoinClique_adj_inr_inr_inr_inl u v

/-- The extremal graph $H_0 = H_2 = K_2 \vee (K_{n-k-3} \cup (k+1) K_1)$. -/
def H0Graph (n k : ℕ) :
    SimpleGraph (Fin 2 ⊕ (Fin (n - k - 2 * 2 + 1) ⊕ Σ _ : Fin (k + 2 - 1), Fin 1)) :=
  HbGraph n k 2
/-- Definitional unfolding of `H0Graph`. -/
theorem H0Graph_def (n k : ℕ) : H0Graph n k = HbGraph n k 2 := by rfl
/-- Pointwise adjacency equivalence for `H0Graph`. -/
theorem H0Graph_adj {n k : ℕ}
    {x y : Fin 2 ⊕ (Fin (n - k - 2 * 2 + 1) ⊕ Σ _ : Fin (k + 2 - 1), Fin 1)} :
    (HbGraph n k 2).Adj x y ↔ (H0Graph n k).Adj x y := by rfl
/-- Decidability of adjacency in `H0Graph`. -/
instance instDecidableRelH0GraphAdj (n k : ℕ) : DecidableRel (H0Graph n k).Adj :=
  fun _ _ ↦ decidable_of_iff _ H0Graph_adj

/-- `H0Graph n k` has the same adjacency spectral radius as `HbGraph n k 2`. -/
theorem adjSpectralRadius_H0Graph_eq (n k : ℕ) :
    (H0Graph n k).adjSpectralRadius = (HbGraph n k 2).adjSpectralRadius :=
  SimpleGraph.Iso.adjSpectralRadius_eq ⟨Equiv.refl _, fun {_ _} ↦ Iff.rfl⟩

/-- `HbGraph n k b` is connected whenever `1 ≤ b`. -/
theorem connected_HbGraph {n k b : ℕ} (hb : 1 ≤ b) : (HbGraph n k b).Connected := by
  rw [HbGraph_def]; exact SimpleGraph.connected_extremalJoinClique hb _ _ _

/-- `H0Graph n k` is always connected. -/
theorem connected_H0Graph (n k : ℕ) : (H0Graph n k).Connected :=
  connected_HbGraph (by decide : 1 ≤ 2)

/-- Under `1 ≤ k`, `1 ≤ b`, and `2 * b + k ≤ n`, `HbGraph n k b` has order `n`. -/
theorem card_HbGraph {n k b : ℕ} (hk : 1 ≤ k) (hb : 1 ≤ b) (hbn : 2 * b + k ≤ n) :
    Fintype.card (Fin b ⊕ (Fin (n - k - 2 * b + 1) ⊕ Σ _ : Fin (k + b - 1), Fin 1)) = n := by
  rw [SimpleGraph.card_extremalJoinClique_verts]; omega

/-- Under `k + 4 ≤ n`, `H0Graph n k` has order `n`. -/
theorem card_H0Graph {n k : ℕ} (hn : k + 4 ≤ n) :
    Fintype.card (Fin 2 ⊕ (Fin (n - k - 2 * 2 + 1) ⊕ Σ _ : Fin (k + 2 - 1), Fin 1)) = n := by
  rw [SimpleGraph.card_extremalJoinClique_verts]; omega

/-- Canonical graph isomorphism identifying $H_{(n-k)/2}$ with $G_0$. -/
def HbGraphTopIsoG0Graph {n k : ℕ} (hk : 1 ≤ k) (hn : k + 4 ≤ n) (hpar : 2 ∣ n - k) :
    HbGraph n k ((n - k) / 2) ≃g G0Graph n k := by
  have h2a : 2 * ((n - k) / 2) = n - k := Nat.mul_div_cancel' hpar
  have hpar2 : 2 ∣ n + k := by
    have heq : n + k = (n - k) + 2 * k := by omega
    rw [heq]; exact Nat.dvd_add hpar (dvd_mul_right 2 k)
  have h2b : 2 * ((n + k) / 2) = n + k := Nat.mul_div_cancel' hpar2
  let toFunR :
      (Fin (n - k - 2 * ((n - k) / 2) + 1) ⊕ Σ _ : Fin (k + (n - k) / 2 - 1), Fin 1) →
        Fin ((n + k) / 2)
    | .inl _ => ⟨0, by omega⟩ | .inr ⟨j, _⟩ => ⟨j.1 + 1, by omega⟩
  let invFunR : Fin ((n + k) / 2) →
      (Fin (n - k - 2 * ((n - k) / 2) + 1) ⊕ Σ _ : Fin (k + (n - k) / 2 - 1), Fin 1)
    | ⟨0, _⟩ => .inl ⟨0, by omega⟩ | ⟨i + 1, hi⟩ => .inr ⟨⟨i, by omega⟩, ⟨0, by decide⟩⟩
  have hleftR : Function.LeftInverse invFunR toFunR := by
    rintro (x | ⟨j, y⟩)
    · simp only [toFunR, invFunR, Sum.inl.injEq]; exact Fin.ext (by omega)
    · simp only [toFunR, invFunR, Sum.inr.injEq]
      exact Sigma.ext rfl (heq_of_eq (Fin.ext (by omega)))
  let isoR :
      ((⊤ : SimpleGraph (Fin (n - k - 2 * ((n - k) / 2) + 1))) ⊕g
          SimpleGraph.cliqueUnion (fun _ : Fin (k + (n - k) / 2 - 1) ↦ 1)) ≃g
        (⊥ : SimpleGraph (Fin ((n + k) / 2))) :=
    { toEquiv := ⟨toFunR, invFunR, hleftR, fun ⟨i, _⟩ ↦ by cases i <;> rfl⟩
      map_rel_iff' := fun {u v} ↦ by
        simp only [Equiv.coe_fn_mk, SimpleGraph.bot_adj, false_iff]
        rcases u with x | ⟨i, y⟩ <;> rcases v with x' | ⟨i', y'⟩
        · simp only [SimpleGraph.sum_adj_inl, SimpleGraph.top_adj, ne_eq, Fin.ext_iff]; omega
        · simp
        · simp
        · simp only [SimpleGraph.sum_adj_inr, SimpleGraph.cliqueUnion_adj]
          rintro ⟨hne, rfl⟩; exact hne (congrArg (Sigma.mk _) (Subsingleton.elim y y')) }
  rw [HbGraph_def, SimpleGraph.extremalJoinClique_def, G0Graph_def]
  exact SimpleGraph.Iso.joinCongr SimpleGraph.Iso.refl isoR

/-- Under `1 ≤ k`, `k + 4 ≤ n`, and `2 ∣ n - k`, `HbGraph n k ((n - k) / 2)` and `G0Graph n k`
have equal adjacency spectral radii. -/
theorem adjSpectralRadius_HbGraph_top_eq {n k : ℕ} (hk : 1 ≤ k) (hn : k + 4 ≤ n)
    (hpar : 2 ∣ n - k) :
    (HbGraph n k ((n - k) / 2)).adjSpectralRadius = (G0Graph n k).adjSpectralRadius :=
  (HbGraphTopIsoG0Graph hk hn hpar).adjSpectralRadius_eq

end ExtremalGraphs

/-! ### 2. The Graph Family `\mathcal{G}_{n,k}` -/

section FamilyG

/-- The graph family $\mathcal{G}_{n,k}$ (`paper.tex:188`): finite simple graphs `G` of order `n`
with matching number at most `(n - k) / 2` admitting a vertex subset `S` with `2 ≤ S.card` and
`S.card + k ≤ c(G - S)`. -/
def InFamilyG {V : Type*} [Fintype V] (G : SimpleGraph V) (n k : ℕ) : Prop :=
  Fintype.card V = n ∧ G.matchingNumber ≤ (n - k) / 2 ∧
    ∃ S : Finset V, 2 ≤ S.card ∧
      S.card + k ≤ Nat.card (G.induce ((S : Set V)ᶜ)).ConnectedComponent
/-- Definitional unfolding of `InFamilyG`. -/
theorem inFamilyG_def {V : Type*} [Fintype V] (G : SimpleGraph V) (n k : ℕ) :
    InFamilyG G n k = (Fintype.card V = n ∧ G.matchingNumber ≤ (n - k) / 2 ∧
      ∃ S : Finset V, 2 ≤ S.card ∧
        S.card + k ≤ Nat.card (G.induce ((S : Set V)ᶜ)).ConnectedComponent) := by rfl
/-- Equivalence unfolding `InFamilyG`. -/
@[simp] theorem inFamilyG_iff {V : Type*} [Fintype V] {G : SimpleGraph V} {n k : ℕ} :
    InFamilyG G n k ↔
      Fintype.card V = n ∧ G.matchingNumber ≤ (n - k) / 2 ∧
        ∃ S : Finset V, 2 ≤ S.card ∧
          S.card + k ≤ Nat.card (G.induce ((S : Set V)ᶜ)).ConnectedComponent := by exact Iff.rfl

private lemma inFamilyG_of_iso {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) {n k : ℕ}
    (hG : InFamilyG G n k) : InFamilyG H n k := by
  rcases hG with ⟨hcard, hmatch, S, hS2, hcomp⟩
  let S' : Finset W := S.map e.toEquiv.toEmbedding
  refine ⟨(Fintype.card_congr e.toEquiv).symm.trans hcard,
    e.matchingNumber_eq ▸ hmatch, S', by simpa [S'] using hS2, ?_⟩
  have hmem : ∀ v : V, e v ∈ ((S' : Set W)ᶜ) ↔ v ∈ ((S : Set V)ᶜ) := fun v ↦ by simp [S']
  let eInd : G.induce ((S : Set V)ᶜ) ≃g H.induce ((S' : Set W)ᶜ) :=
    { toFun := fun v ↦ ⟨e v.1, (hmem v.1).mpr v.2⟩
      invFun := fun w ↦ ⟨e.symm w.1, by
        have hw := w.2; rw [← hmem (e.symm w.1), e.apply_symm_apply]; exact hw⟩
      left_inv := fun v ↦ Subtype.ext (e.symm_apply_apply v.1)
      right_inv := fun w ↦ Subtype.ext (e.apply_symm_apply w.1)
      map_rel_iff' := fun {_ _} ↦ e.map_rel_iff }
  simpa [S', Nat.card_congr eInd.connectedComponentEquiv] using hcomp

/-- Membership in `InFamilyG` is invariant under graph isomorphism. -/
theorem Iso.inFamilyG_iff {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (n k : ℕ) :
    InFamilyG G n k ↔ InFamilyG H n k := ⟨inFamilyG_of_iso e, inFamilyG_of_iso e.symm⟩

end FamilyG

/-! ### 3. Matching Numbers and Membership in `\mathcal{G}_{n,k}` -/

section MatchingAndMembership

/-- Under `1 ≤ k`, `k ≤ n`, and `2 ∣ n - k`, `(G0Graph n k).matchingNumber = (n - k) / 2`. -/
theorem matchingNumber_G0Graph {n k : ℕ} (hk : 1 ≤ k) (hn : k ≤ n) (hpar : 2 ∣ n - k) :
    (G0Graph n k).matchingNumber = (n - k) / 2 := by
  classical
  rcases hpar with ⟨q, hq⟩; have hq_eq : (n - k) / 2 = q := by omega
  refine le_antisymm ?_ ?_
  · refine SimpleGraph.matchingNumber_le_iff.mpr fun j hj ↦ ?_
    rcases SimpleGraph.cliqueUnion_two_isContained_iff.mp hj with ⟨f, g, hf, hg, hfg, hadj⟩
    have hex : ∀ i : Fin j, ∃ u : Fin ((n - k) / 2), f i = .inl u ∨ g i = .inl u := fun i ↦ by
      rcases hx : f i with x | x
      · exact ⟨x, Or.inl rfl⟩
      · rcases hy : g i with y | y
        · exact ⟨y, Or.inr rfl⟩
        · exact False.elim (G0Graph_adj_inr x y (hx ▸ hy ▸ hadj i))
    choose φ hφ using hex
    have hφ_inj : Function.Injective φ := fun i₁ i₂ heq ↦ by
      rcases hφ i₁ with h1 | h1 <;> rcases hφ i₂ with h2 | h2
      · exact hf (h1.trans ((congrArg Sum.inl heq).trans h2.symm))
      · exact absurd (h1.trans ((congrArg Sum.inl heq).trans h2.symm)) (hfg i₁ i₂)
      · exact absurd (h2.trans ((congrArg Sum.inl heq.symm).trans h1.symm)) (hfg i₂ i₁)
      · exact hg (h1.trans ((congrArg Sum.inl heq).trans h2.symm))
    simpa using Fintype.card_le_of_injective φ hφ_inj
  · refine SimpleGraph.le_matchingNumber_iff.mpr
      (SimpleGraph.cliqueUnion_two_isContained_iff.mpr ?_)
    refine ⟨fun i ↦ .inl i, fun i ↦ .inr ⟨i.1, by omega⟩, Sum.inl_injective, ?_,
      fun _ _ ↦ Sum.inl_ne_inr, fun _ ↦ G0Graph_adj_inl_inr _ _⟩
    intro i j hij; dsimp only at hij; injection hij with hij'
    exact Fin.ext (congrArg (Fin.val : Fin ((n + k) / 2) → ℕ) hij')

/-- Under `1 ≤ k`, `2 ≤ b`, `2 * b + k ≤ n`, and `2 ∣ n - k`,
`(HbGraph n k b).matchingNumber = (n - k) / 2`. -/
theorem matchingNumber_HbGraph {n k b : ℕ} (hk : 1 ≤ k) (hb : 2 ≤ b) (hbn : 2 * b + k ≤ n)
    (hpar : 2 ∣ n - k) : (HbGraph n k b).matchingNumber = (n - k) / 2 := by
  classical
  rcases hpar with ⟨q, hq⟩; have hq_eq : (n - k) / 2 = q := by omega
  rw [hq_eq]; refine le_antisymm ?_ ?_
  · refine SimpleGraph.matchingNumber_le_iff.mpr fun j hj ↦ ?_
    rcases SimpleGraph.cliqueUnion_two_isContained_iff.mp hj with ⟨f, g, hf, hg, hfg, hadj⟩
    let J₁ := Finset.univ.filter fun i : Fin j ↦ (∃ u, f i = .inl u) ∨ (∃ u, g i = .inl u)
    let J₂ := Finset.univ \ J₁
    have hJ₁_le : J₁.card ≤ b := by
      have hleft : ∀ i : J₁, ∃ u : Fin b, f i.1 = .inl u ∨ g i.1 = .inl u := fun i ↦ by
        rcases (Finset.mem_filter.mp i.2).2 with ⟨u, hu⟩ | ⟨u, hu⟩ <;>
          [exact ⟨u, Or.inl hu⟩; exact ⟨u, Or.inr hu⟩]
      choose ψ hψ using hleft
      have hψ_inj : Function.Injective ψ := fun i₁ i₂ heq ↦ by
        rcases hψ i₁ with h1 | h1 <;> rcases hψ i₂ with h2 | h2
        · exact Subtype.ext (hf (h1.trans ((congrArg Sum.inl heq).trans h2.symm)))
        · exact absurd (h1.trans ((congrArg Sum.inl heq).trans h2.symm)) (hfg i₁.1 i₂.1)
        · exact absurd (h2.trans ((congrArg Sum.inl heq.symm).trans h1.symm)) (hfg i₂.1 i₁.1)
        · exact Subtype.ext (hg (h1.trans ((congrArg Sum.inl heq).trans h2.symm)))
      simpa using Fintype.card_le_of_injective ψ hψ_inj
    have hJ₂_sub : ∀ i : J₂, ∃ x y : Fin (n - k - 2 * b + 1),
        f i.1 = .inr (.inl x) ∧ g i.1 = .inr (.inl y) := fun i ↦ by
      have hnotin : i.1 ∉ J₁ := (Finset.mem_sdiff.mp i.2).2
      simp only [J₁, Finset.mem_filter, Finset.mem_univ, true_and, not_or, not_exists] at hnotin
      rcases hf_eq : f i.1 with u | (x | x)
      · exact False.elim (hnotin.1 u hf_eq)
      · rcases hg_eq : g i.1 with v | (y | y)
        · exact False.elim (hnotin.2 v hg_eq)
        · exact ⟨x, y, rfl, rfl⟩
        · exact False.elim (not_HbGraph_adj_inr_inl_inr_inr x y (hf_eq ▸ hg_eq ▸ hadj i.1))
      · rcases hg_eq : g i.1 with v | (y | y)
        · exact False.elim (hnotin.2 v hg_eq)
        · exact False.elim (not_HbGraph_adj_inr_inr_inr_inl x y (hf_eq ▸ hg_eq ▸ hadj i.1))
        · exact False.elim (HbGraph_adj_inr_inr_inr_inr (hf_eq ▸ hg_eq ▸ hadj i.1))
    choose px py hpxy using hJ₂_sub
    let χ : Fin 2 × J₂ → Fin (n - k - 2 * b + 1) := fun ⟨c, i⟩ ↦ if c = 0 then px i else py i
    have hχ_inj : Function.Injective χ := by
      rintro ⟨c₁, i₁⟩ ⟨c₂, i₂⟩ heq; dsimp only [χ] at heq
      fin_cases c₁ <;> fin_cases c₂ <;> simp only [Fin.isValue] at heq
      · exact congrArg (Prod.mk 0) (Subtype.ext (hf ((hpxy i₁).1.trans
          ((congrArg (Sum.inr ∘ Sum.inl) heq).trans (hpxy i₂).1.symm))))
      · exact absurd ((hpxy i₁).1.trans
          ((congrArg (Sum.inr ∘ Sum.inl) heq).trans (hpxy i₂).2.symm)) (hfg i₁.1 i₂.1)
      · exact absurd ((hpxy i₂).1.trans
          ((congrArg (Sum.inr ∘ Sum.inl) heq.symm).trans (hpxy i₁).2.symm)) (hfg i₂.1 i₁.1)
      · exact congrArg (Prod.mk 1) (Subtype.ext (hg ((hpxy i₁).2.trans
          ((congrArg (Sum.inr ∘ Sum.inl) heq).trans (hpxy i₂).2.symm))))
    have hJ₂_le : 2 * J₂.card ≤ n - k - 2 * b + 1 := by
      simpa [Fintype.card_prod] using Fintype.card_le_of_injective χ hχ_inj
    have hsplit : j = J₁.card + J₂.card := by
      have h := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin j)) J₁
      rw [Finset.inter_eq_right.mpr (Finset.subset_univ J₁)] at h
      simpa [J₂, add_comm] using h.symm
    omega
  · refine SimpleGraph.le_matchingNumber_iff.mpr
      (SimpleGraph.cliqueUnion_two_isContained_iff.mpr ?_)
    let V := Fin b ⊕ (Fin (n - k - 2 * b + 1) ⊕ Σ _ : Fin (k + b - 1), Fin 1)
    let f : Fin q → V := fun i ↦
      if hi : i.1 < b then .inl ⟨i.1, hi⟩ else .inr (.inl ⟨2 * (i.1 - b), by omega⟩)
    let g : Fin q → V := fun i ↦
      if hi : i.1 < b then .inr (.inr ⟨⟨i.1, by omega⟩, ⟨0, by decide⟩⟩)
      else .inr (.inl ⟨2 * (i.1 - b) + 1, by omega⟩)
    refine ⟨f, g, ?_, ?_, ?_, fun i ↦ ?_⟩
    · intro i₁ i₂ heq; dsimp only [f] at heq
      by_cases h1 : i₁.1 < b <;> by_cases h2 : i₂.1 < b <;>
        simp only [h1, h2, ↓reduceDIte, Sum.inl.injEq, Sum.inr.injEq, Fin.ext_iff] at heq <;>
        first | exact Fin.ext heq | cases heq | exact Fin.ext (by omega)
    · intro i₁ i₂ heq; dsimp only [g] at heq
      by_cases h1 : i₁.1 < b <;> by_cases h2 : i₂.1 < b <;> simp only [h1, h2, ↓reduceDIte,
          Sum.inr.injEq, Sigma.mk.inj_iff, Sum.inl.injEq, Fin.ext_iff] at heq <;>
        first | exact Fin.ext heq.1 | cases heq | exact Fin.ext (by omega)
    · intro i₁ i₂ heq; dsimp only [f, g] at heq
      by_cases h1 : i₁.1 < b <;> by_cases h2 : i₂.1 < b <;>
        simp only [h1, h2, ↓reduceDIte, Sum.inr.injEq, Sum.inl.injEq, Fin.ext_iff] at heq <;>
        first | cases heq | omega
    · dsimp only [f, g]; by_cases hi : i.1 < b
      · simp only [hi, ↓reduceDIte]; exact HbGraph_adj_inl_inr _ _
      · simp only [hi, ↓reduceDIte, HbGraph_adj_inr_inl_inr_inl, ne_eq, Fin.ext_iff]; omega

/-- `H0Graph n k` has matching number `(n - k) / 2` under `1 ≤ k`, `k + 4 ≤ n`, `2 ∣ n - k`. -/
theorem matchingNumber_H0Graph {n k : ℕ} (hk : 1 ≤ k) (hn : k + 4 ≤ n) (hpar : 2 ∣ n - k) :
    (H0Graph n k).matchingNumber = (n - k) / 2 :=
  matchingNumber_HbGraph hk (by decide) (by omega) hpar

private lemma reachable_eq_of_isolated {V : Type*} {G : SimpleGraph V} {u v : V}
    (hiso : ∀ w, ¬ G.Adj u w) (hr : G.Reachable u v) : u = v := by
  obtain ⟨w⟩ := hr
  cases w with | nil => rfl | cons hadj _ => exact False.elim (hiso _ hadj)

/-- Under `1 ≤ k`, `k + 4 ≤ n`, and `2 ∣ n - k`, `G0Graph n k` belongs to `InFamilyG · n k`. -/
theorem G0Graph_mem_inFamilyG {n k : ℕ} (hk : 1 ≤ k) (hn : k + 4 ≤ n) (hpar : 2 ∣ n - k) :
    InFamilyG (G0Graph n k) n k := by
  rcases hpar with ⟨q, hq⟩
  refine ⟨card_G0Graph (by omega) ⟨q, hq⟩, (matchingNumber_G0Graph hk (by omega) ⟨q, hq⟩).le, ?_⟩
  let S : Finset (Fin ((n - k) / 2) ⊕ Fin ((n + k) / 2)) :=
    Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩
  have hS_card : S.card = q := by simp [S]; omega
  refine ⟨S, by omega, ?_⟩
  let φ : Fin ((n + k) / 2) → ((G0Graph n k).induce ((S : Set _)ᶜ)).ConnectedComponent :=
    fun y ↦ ((G0Graph n k).induce ((S : Set _)ᶜ)).connectedComponentMk ⟨.inr y, by simp [S]⟩
  have hφ_inj : Function.Injective φ := fun y₁ y₂ heq ↦ by
    have hiso : ∀ w, ¬ ((G0Graph n k).induce ((S : Set _)ᶜ)).Adj ⟨.inr y₁, by simp [S]⟩ w := by
      rintro ⟨u | z, hz⟩ <;> [simp [S] at hz; exact G0Graph_adj_inr y₁ z]
    exact Sum.inr_injective (congrArg Subtype.val
      (reachable_eq_of_isolated hiso (SimpleGraph.ConnectedComponent.exact heq)))
  have hle := Nat.card_le_card_of_injective φ hφ_inj
  simp only [Nat.card_eq_fintype_card, Fintype.card_fin] at hle ⊢; omega

/-- Under `1 ≤ k`, `2 ≤ b`, `2 * b + k ≤ n`, and `2 ∣ n - k`, `HbGraph n k b` belongs to
`InFamilyG · n k`. -/
theorem HbGraph_mem_inFamilyG {n k b : ℕ} (hk : 1 ≤ k) (hb : 2 ≤ b) (hbn : 2 * b + k ≤ n)
    (hpar : 2 ∣ n - k) : InFamilyG (HbGraph n k b) n k := by
  refine ⟨card_HbGraph hk (by omega) hbn, (matchingNumber_HbGraph hk hb hbn hpar).le, ?_⟩
  let V := Fin b ⊕ (Fin (n - k - 2 * b + 1) ⊕ Σ _ : Fin (k + b - 1), Fin 1)
  let S : Finset V := Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩
  have hS_card : S.card = b := by simp [S]
  refine ⟨S, by omega, ?_⟩
  let φ : Option (Fin (k + b - 1)) → ((HbGraph n k b).induce ((S : Set V)ᶜ)).ConnectedComponent
    | none => ((HbGraph n k b).induce ((S : Set V)ᶜ)).connectedComponentMk
        ⟨.inr (.inl ⟨0, by omega⟩), by simp [S]⟩
    | some j => ((HbGraph n k b).induce ((S : Set V)ᶜ)).connectedComponentMk
        ⟨.inr (.inr ⟨j, ⟨0, by decide⟩⟩), by simp [S]⟩
  have hiso : ∀ (j : Fin (k + b - 1)) (w : ↥((S : Set V)ᶜ)),
      ¬ ((HbGraph n k b).induce ((S : Set V)ᶜ)).Adj
        ⟨.inr (.inr ⟨j, ⟨0, by decide⟩⟩), by simp [S]⟩ w := by
    intro j ⟨w, hw⟩; rcases w with u | (x | ⟨j', y'⟩)
    · simp [S] at hw
    · exact not_HbGraph_adj_inr_inr_inr_inl ⟨j, ⟨0, by decide⟩⟩ x
    · exact HbGraph_adj_inr_inr_inr_inr (n := n)
  have hφ_inj : Function.Injective φ := fun a₁ a₂ heq ↦ by
    rcases a₁ with _ | j₁ <;> rcases a₂ with _ | j₂
    · rfl
    · have hval := congrArg Subtype.val
        (reachable_eq_of_isolated (hiso j₂) (SimpleGraph.ConnectedComponent.exact heq).symm)
      cases hval
    · have hval := congrArg Subtype.val
        (reachable_eq_of_isolated (hiso j₁) (SimpleGraph.ConnectedComponent.exact heq))
      cases hval
    · have hval := congrArg Subtype.val
        (reachable_eq_of_isolated (hiso j₁) (SimpleGraph.ConnectedComponent.exact heq))
      exact congrArg some (congrArg Sigma.fst (Sum.inr_injective (Sum.inr_injective hval)))
  have hle := Nat.card_le_card_of_injective φ hφ_inj
  simp only [Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_fin] at hle ⊢; omega

/-- Under `1 ≤ k`, `k + 4 ≤ n`, and `2 ∣ n - k`, `H0Graph n k` belongs to `InFamilyG · n k`. -/
theorem H0Graph_mem_inFamilyG {n k : ℕ} (hk : 1 ≤ k) (hn : k + 4 ≤ n) (hpar : 2 ∣ n - k) :
    InFamilyG (H0Graph n k) n k := HbGraph_mem_inFamilyG hk (by decide) (by omega) hpar

end MatchingAndMembership

/-! ### 4. Quotient Matrices, Characteristic Polynomials, and Spectral Radius Bounds -/

section QuotientSpectra

/-- The $3 \times 3$ quotient matrix $M_{H_b}$ (`paper.tex:234-239`) of the equitable partition
$\{V(K_b), V(K_{n-k-2b+1}), V((k+b-1) K_1)\}$ of $H_b$. -/
noncomputable def quotientMatHb (n k b : ℕ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => (b : ℝ) - 1 | 0, 1 => (n : ℝ) - (k : ℝ) - 2 * (b : ℝ) + 1
    | 0, 2 => (k : ℝ) + (b : ℝ) - 1 | 1, 0 => (b : ℝ)
    | 1, 1 => (n : ℝ) - (k : ℝ) - 2 * (b : ℝ) | 2, 0 => (b : ℝ) | _, _ => 0
/-- Definitional unfolding of `quotientMatHb`. -/
theorem quotientMatHb_def (n k b : ℕ) :
    quotientMatHb n k b = Matrix.of (fun i j : Fin 3 ↦ match i, j with
      | 0, 0 => (b : ℝ) - 1 | 0, 1 => (n : ℝ) - (k : ℝ) - 2 * (b : ℝ) + 1
      | 0, 2 => (k : ℝ) + (b : ℝ) - 1 | 1, 0 => (b : ℝ)
      | 1, 1 => (n : ℝ) - (k : ℝ) - 2 * (b : ℝ) | 2, 0 => (b : ℝ) | _, _ => 0) := by rfl
@[simp] theorem quotientMatHb_apply (n k b : ℕ) (i j : Fin 3) :
    quotientMatHb n k b i j = match i, j with
      | 0, 0 => (b : ℝ) - 1 | 0, 1 => (n : ℝ) - (k : ℝ) - 2 * (b : ℝ) + 1
      | 0, 2 => (k : ℝ) + (b : ℝ) - 1 | 1, 0 => (b : ℝ)
      | 1, 1 => (n : ℝ) - (k : ℝ) - 2 * (b : ℝ) | 2, 0 => (b : ℝ) | _, _ => 0 := by rfl

/-- The characteristic polynomial $\Phi_{H_b}(x)$ (`paper.tex:242`). -/
noncomputable def phiHb (n k b : ℕ) : Polynomial ℝ :=
  X ^ 3 + C ((b : ℝ) - (n : ℝ) + (k : ℝ) + 1) * X ^ 2 +
    C (-((b : ℝ) ^ 2) - (b : ℝ) * (k : ℝ) + 2 * (b : ℝ) - (n : ℝ) + (k : ℝ)) * X +
    C ((b : ℝ) * ((b : ℝ) + (k : ℝ) - 1) * ((n : ℝ) - 2 * (b : ℝ) - (k : ℝ)))
/-- Definitional unfolding of `phiHb`. -/
theorem phiHb_def (n k b : ℕ) :
    phiHb n k b =
      X ^ 3 + C ((b : ℝ) - (n : ℝ) + (k : ℝ) + 1) * X ^ 2 +
        C (-((b : ℝ) ^ 2) - (b : ℝ) * (k : ℝ) + 2 * (b : ℝ) - (n : ℝ) + (k : ℝ)) * X +
        C ((b : ℝ) * ((b : ℝ) + (k : ℝ) - 1) * ((n : ℝ) - 2 * (b : ℝ) - (k : ℝ))) := by rfl
@[simp] theorem eval_phiHb (n k b : ℕ) (x : ℝ) :
    (phiHb n k b).eval x =
      x ^ 3 + ((b : ℝ) - (n : ℝ) + (k : ℝ) + 1) * x ^ 2 +
        (-((b : ℝ) ^ 2) - (b : ℝ) * (k : ℝ) + 2 * (b : ℝ) - (n : ℝ) + (k : ℝ)) * x +
        (b : ℝ) * ((b : ℝ) + (k : ℝ) - 1) * ((n : ℝ) - 2 * (b : ℝ) - (k : ℝ)) := by simp [phiHb]

/-- The characteristic polynomial of `quotientMatHb n k b` is `phiHb n k b`. -/
theorem charpoly_quotientMatHb (n k b : ℕ) : (quotientMatHb n k b).charpoly = phiHb n k b := by
  rw [Matrix.charpoly, Matrix.det_fin_three]
  simp only [Matrix.charmatrix_apply_eq, Matrix.charmatrix_apply_ne, ne_eq, Fin.reduceEq,
    not_false_eq_true, quotientMatHb_apply, phiHb]
  simp only [map_zero, map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_ofNat]
  ring

private lemma sum_ne_indicator {m : ℕ} (hm : 1 ≤ m) (u : Fin m) :
    (∑ v : Fin m, if u ≠ v then (1 : ℝ) else 0) = (m : ℝ) - 1 := by
  have hs := (Finset.add_sum_erase Finset.univ
    (fun v : Fin m ↦ if u ≠ v then (1 : ℝ) else 0) (Finset.mem_univ u)).symm
  have heq : (∑ v ∈ Finset.univ.erase u, if u ≠ v then (1 : ℝ) else 0) =
      ∑ _v ∈ Finset.univ.erase u, (1 : ℝ) :=
    Finset.sum_congr rfl fun v hv ↦ by simp [(Finset.mem_erase.mp hv).1.symm]
  rw [heq, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_sub hm, Nat.cast_one] at hs
  simp only [ne_eq, not_true_eq_false, ↓reduceIte, zero_add] at hs; linarith

private def hbPart (n k b : ℕ) :
    Fin b ⊕ (Fin (n - k - 2 * b + 1) ⊕ Σ _ : Fin (k + b - 1), Fin 1) → Fin 3
  | .inl _ => 0 | .inr (.inl _) => 1 | .inr (.inr _) => 2
private lemma hbPart_surjective {n k b : ℕ} (hk : 1 ≤ k) (hb : 1 ≤ b) :
    Function.Surjective (hbPart n k b) := fun c ↦ by
  fin_cases c <;> [exact ⟨.inl ⟨0, hb⟩, rfl⟩;
    exact ⟨.inr (.inl ⟨0, Nat.succ_pos _⟩), rfl⟩;
    exact ⟨.inr (.inr ⟨⟨0, by omega⟩, ⟨0, by decide⟩⟩), rfl⟩]
private lemma hbPart_sum_zero {n k b : ℕ}
    (f : Fin b ⊕ (Fin (n - k - 2 * b + 1) ⊕ Σ _ : Fin (k + b - 1), Fin 1) → ℝ) :
    ∑ j ∈ Finset.univ.filter (fun j ↦ hbPart n k b j = 0), f j = ∑ u : Fin b, f (.inl u) := by
  rw [Finset.sum_filter, Fintype.sum_sum_type, Fintype.sum_sum_type]; simp [hbPart]
private lemma hbPart_sum_one {n k b : ℕ}
    (f : Fin b ⊕ (Fin (n - k - 2 * b + 1) ⊕ Σ _ : Fin (k + b - 1), Fin 1) → ℝ) :
    ∑ j ∈ Finset.univ.filter (fun j ↦ hbPart n k b j = 1), f j =
      ∑ u : Fin (n - k - 2 * b + 1), f (.inr (.inl u)) := by
  rw [Finset.sum_filter, Fintype.sum_sum_type, Fintype.sum_sum_type]; simp [hbPart]
private lemma hbPart_sum_two {n k b : ℕ}
    (f : Fin b ⊕ (Fin (n - k - 2 * b + 1) ⊕ Σ _ : Fin (k + b - 1), Fin 1) → ℝ) :
    ∑ j ∈ Finset.univ.filter (fun j ↦ hbPart n k b j = 2), f j =
      ∑ u : Σ _ : Fin (k + b - 1), Fin 1, f (.inr (.inr u)) := by
  rw [Finset.sum_filter, Fintype.sum_sum_type, Fintype.sum_sum_type]; simp [hbPart]

private lemma isEquitablePartition_hbPart {n k b : ℕ} (hk : 1 ≤ k) (hb : 1 ≤ b)
    (hbn : 2 * b + k ≤ n) :
    Matrix.IsEquitablePartition (hbPart n k b) (quotientMatHb n k b)
      ((HbGraph n k b).adjMatrix ℝ) := by
  have ha1 : 1 ≤ n - k - 2 * b + 1 := by omega
  have hkb : 1 ≤ k + b := by omega
  intro i c; simp only [SimpleGraph.adjMatrix_apply]
  rcases i with u | (u | u) <;>
    rcases (by fin_cases c <;> simp : c = 0 ∨ c = 1 ∨ c = 2) with rfl | rfl | rfl
  · rw [hbPart_sum_zero]; simp only [HbGraph_adj_inl, ne_eq, hbPart, quotientMatHb_apply]
    exact sum_ne_indicator hb u
  · rw [hbPart_sum_one]; simp only [HbGraph_adj_inl_inr, ↓reduceIte, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, hbPart, quotientMatHb_apply]
    rw [Nat.cast_add, Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_mul]
    push_cast; ring
  · rw [hbPart_sum_two]; simp only [HbGraph_adj_inl_inr, ↓reduceIte, Finset.sum_const,
      Finset.card_univ, Fintype.card_sigma, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_id,
      hbPart, quotientMatHb_apply]
    rw [Nat.cast_sub hkb, Nat.cast_add, Nat.cast_one]
  · rw [hbPart_sum_zero]; simp [hbPart]
  · rw [hbPart_sum_one]
    simp only [HbGraph_adj_inr_inl_inr_inl, ne_eq, hbPart, quotientMatHb_apply]
    rw [sum_ne_indicator ha1 u, Nat.cast_add, Nat.cast_sub (by omega), Nat.cast_sub (by omega),
      Nat.cast_mul]; push_cast; ring
  · rw [hbPart_sum_two]; simp [hbPart]
  · rw [hbPart_sum_zero]; simp [hbPart]
  · rw [hbPart_sum_one]; simp [hbPart]
  · rw [hbPart_sum_two]; simp [hbPart]

/-- Under `1 ≤ k`, `1 ≤ b`, and `2 * b + k ≤ n`, `(HbGraph n k b).adjSpectralRadius` is the
greatest real root of `phiHb n k b`. -/
theorem isGreatest_isRoot_phiHb_adjSpectralRadius {n k b : ℕ}
    (hk : 1 ≤ k) (hb : 1 ≤ b) (hbn : 2 * b + k ≤ n) :
    IsGreatest {μ : ℝ | (phiHb n k b).IsRoot μ} (HbGraph n k b).adjSpectralRadius := by
  have : Nonempty (Fin b ⊕ (Fin (n - k - 2 * b + 1) ⊕ Σ _ : Fin (k + b - 1), Fin 1)) :=
    ⟨.inl ⟨0, hb⟩⟩
  have hnn : ∀ i j, 0 ≤ (HbGraph n k b).adjMatrix ℝ i j := fun i j ↦ by
    simp only [SimpleGraph.adjMatrix_apply]; split_ifs <;> norm_num
  have hg := (isEquitablePartition_hbPart hk hb hbn).isGreatest_isRoot_charpoly_maxEigenvalue
    (hbPart_surjective hk hb) (HbGraph n k b).isHermitian_adjMatrix_real hnn
  rw [charpoly_quotientMatHb] at hg; rwa [SimpleGraph.adjSpectralRadius_eq_maxEigenvalue]

/-- If `phiHb n k b` is strictly positive on `[r, ∞)`, then `(HbGraph n k b).adjSpectralRadius`
is strictly less than `r`. -/
theorem adjSpectralRadius_lt_of_phiHb_pos {n k b : ℕ} {r : ℝ}
    (hk : 1 ≤ k) (hb : 1 ≤ b) (hbn : 2 * b + k ≤ n)
    (hpos : ∀ x ≥ r, 0 < (phiHb n k b).eval x) :
    (HbGraph n k b).adjSpectralRadius < r := by
  have hroot : (phiHb n k b).eval (HbGraph n k b).adjSpectralRadius = 0 :=
    (isGreatest_isRoot_phiHb_adjSpectralRadius hk hb hbn).1.eq_zero
  by_contra! hle; linarith [hpos _ hle]

/-- The $2 \times 2$ quotient matrix $M_{G_0}$ (`paper.tex:260-265`) of the equitable partition
$\{V(K_{(n-k)/2}), V(\frac{n+k}{2} K_1)\}$ of $G_0$. -/
noncomputable def quotientMatG0 (n k : ℕ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => ((n : ℝ) - (k : ℝ) - 2) / 2 | 0, 1 => ((n : ℝ) + (k : ℝ)) / 2
    | 1, 0 => ((n : ℝ) - (k : ℝ)) / 2 | _, _ => 0
/-- Definitional unfolding of `quotientMatG0`. -/
theorem quotientMatG0_def (n k : ℕ) :
    quotientMatG0 n k = Matrix.of (fun i j : Fin 2 ↦ match i, j with
      | 0, 0 => ((n : ℝ) - (k : ℝ) - 2) / 2 | 0, 1 => ((n : ℝ) + (k : ℝ)) / 2
      | 1, 0 => ((n : ℝ) - (k : ℝ)) / 2 | _, _ => 0) := by rfl
@[simp] theorem quotientMatG0_apply (n k : ℕ) (i j : Fin 2) :
    quotientMatG0 n k i j = match i, j with
      | 0, 0 => ((n : ℝ) - (k : ℝ) - 2) / 2 | 0, 1 => ((n : ℝ) + (k : ℝ)) / 2
      | 1, 0 => ((n : ℝ) - (k : ℝ)) / 2 | _, _ => 0 := by rfl

/-- The characteristic polynomial $\Phi_{G_0}(x)$ (`paper.tex:268`). -/
noncomputable def phiG0 (n k : ℕ) : Polynomial ℝ :=
  X ^ 2 - C (((n : ℝ) - (k : ℝ) - 2) / 2) * X - C (((n : ℝ) ^ 2 - (k : ℝ) ^ 2) / 4)
/-- Definitional unfolding of `phiG0`. -/
theorem phiG0_def (n k : ℕ) :
    phiG0 n k =
      X ^ 2 - C (((n : ℝ) - (k : ℝ) - 2) / 2) * X - C (((n : ℝ) ^ 2 - (k : ℝ) ^ 2) / 4) := by rfl
@[simp] theorem eval_phiG0 (n k : ℕ) (x : ℝ) :
    (phiG0 n k).eval x =
      x ^ 2 - (((n : ℝ) - (k : ℝ) - 2) / 2) * x - (((n : ℝ) ^ 2 - (k : ℝ) ^ 2) / 4) := by
  simp [phiG0]

/-- The characteristic polynomial of `quotientMatG0 n k` is `phiG0 n k`. -/
theorem charpoly_quotientMatG0 (n k : ℕ) : (quotientMatG0 n k).charpoly = phiG0 n k := by
  rw [Matrix.charpoly, Matrix.det_fin_two]
  simp only [Matrix.charmatrix_apply_eq, Matrix.charmatrix_apply_ne, ne_eq, Fin.reduceEq,
    not_false_eq_true, quotientMatG0_apply, phiG0]
  have hmul : (-C (((n : ℝ) + (k : ℝ)) / 2)) * (-C (((n : ℝ) - (k : ℝ)) / 2)) =
      C (((n : ℝ) ^ 2 - (k : ℝ) ^ 2) / 4) := by
    rw [neg_mul_neg, ← Polynomial.C_mul]; congr 1; ring
  simp only [map_zero, sub_zero]; rw [hmul]; ring

private def g0Part (n k : ℕ) : Fin ((n - k) / 2) ⊕ Fin ((n + k) / 2) → Fin 2
  | .inl _ => 0 | .inr _ => 1
private lemma g0Part_surjective {n k : ℕ} (hn : k + 2 ≤ n) :
    Function.Surjective (g0Part n k) := fun c ↦ by
  fin_cases c <;> [exact ⟨.inl ⟨0, by omega⟩, rfl⟩; exact ⟨.inr ⟨0, by omega⟩, rfl⟩]
private lemma g0Part_sum_zero {n k : ℕ} (f : Fin ((n - k) / 2) ⊕ Fin ((n + k) / 2) → ℝ) :
    ∑ j ∈ Finset.univ.filter (fun j ↦ g0Part n k j = 0), f j =
      ∑ u : Fin ((n - k) / 2), f (.inl u) := by
  rw [Finset.sum_filter, Fintype.sum_sum_type]; simp [g0Part]
private lemma g0Part_sum_one {n k : ℕ} (f : Fin ((n - k) / 2) ⊕ Fin ((n + k) / 2) → ℝ) :
    ∑ j ∈ Finset.univ.filter (fun j ↦ g0Part n k j = 1), f j =
      ∑ u : Fin ((n + k) / 2), f (.inr u) := by
  rw [Finset.sum_filter, Fintype.sum_sum_type]; simp [g0Part]

private lemma isEquitablePartition_g0Part {n k : ℕ} (hn : k + 2 ≤ n) (hpar : 2 ∣ n - k) :
    Matrix.IsEquitablePartition (g0Part n k) (quotientMatG0 n k)
      ((G0Graph n k).adjMatrix ℝ) := by
  rcases hpar with ⟨q, hq⟩
  have h1 : (n - k) / 2 = q := by omega
  have h2 : (n + k) / 2 = q + k := by omega
  have hn_eq : (n : ℝ) = 2 * (q : ℝ) + (k : ℝ) := by exact_mod_cast (by omega : n = 2 * q + k)
  intro i c; simp only [SimpleGraph.adjMatrix_apply]
  rcases i with u | u <;> rcases (by fin_cases c <;> simp : c = 0 ∨ c = 1) with rfl | rfl
  · rw [g0Part_sum_zero]; simp only [G0Graph_adj_inl, ne_eq, g0Part, quotientMatG0_apply]
    rw [sum_ne_indicator (by omega) u, h1, hn_eq]; ring
  · rw [g0Part_sum_one]; simp only [G0Graph_adj_inl_inr, ↓reduceIte, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, g0Part, quotientMatG0_apply]
    rw [h2, hn_eq]; push_cast; ring
  · rw [g0Part_sum_zero]; simp only [G0Graph_adj_inr_inl, ↓reduceIte, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, g0Part, quotientMatG0_apply]
    rw [h1, hn_eq]; ring
  · rw [g0Part_sum_one]; simp [g0Part]

/-- Under `k + 2 ≤ n` and `2 ∣ n - k`, `(G0Graph n k).adjSpectralRadius` is the greatest real
root of `phiG0 n k`. -/
theorem isGreatest_isRoot_phiG0_adjSpectralRadius {n k : ℕ} (hn : k + 2 ≤ n) (hpar : 2 ∣ n - k) :
    IsGreatest {μ : ℝ | (phiG0 n k).IsRoot μ} (G0Graph n k).adjSpectralRadius := by
  have : Nonempty (Fin ((n - k) / 2) ⊕ Fin ((n + k) / 2)) := ⟨.inl ⟨0, by omega⟩⟩
  have hnn : ∀ i j, 0 ≤ (G0Graph n k).adjMatrix ℝ i j := fun i j ↦ by
    simp only [SimpleGraph.adjMatrix_apply]; split_ifs <;> norm_num
  have hg := (isEquitablePartition_g0Part hn hpar).isGreatest_isRoot_charpoly_maxEigenvalue
    (g0Part_surjective hn) (G0Graph n k).isHermitian_adjMatrix_real hnn
  rw [charpoly_quotientMatG0] at hg; rwa [SimpleGraph.adjSpectralRadius_eq_maxEigenvalue]

private lemma phiG0_factorization {n k : ℕ} (hn : k + 2 ≤ n) (x : ℝ) :
    let D : ℝ := ((n : ℝ) - (k : ℝ) - 2) ^ 2 + 4 * ((n : ℝ) ^ 2 - (k : ℝ) ^ 2)
    let rPos : ℝ := (((n : ℝ) - (k : ℝ) - 2) + Real.sqrt D) / 4
    let rNeg : ℝ := (((n : ℝ) - (k : ℝ) - 2) - Real.sqrt D) / 4
    0 ≤ D ∧ rNeg ≤ rPos ∧ (phiG0 n k).eval x = (x - rPos) * (x - rNeg) := by
  intro D rPos rNeg
  have hkn : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : k ≤ n)
  have hnk_sq : 0 ≤ (n : ℝ) ^ 2 - (k : ℝ) ^ 2 := by nlinarith
  have hD : 0 ≤ D := by positivity
  refine ⟨hD, ?_, ?_⟩
  · have := Real.sqrt_nonneg D; dsimp only [rNeg, rPos]; linarith
  · rw [eval_phiG0]; dsimp only [rPos, rNeg]; linear_combination Real.sq_sqrt hD / 16

/-- Closed-form formula for the adjacency spectral radius of `G0Graph n k` (`paper.tex:272`). -/
theorem adjSpectralRadius_G0Graph_eq {n k : ℕ} (hn : k + 2 ≤ n) (hpar : 2 ∣ n - k) :
    (G0Graph n k).adjSpectralRadius =
      (((n : ℝ) - (k : ℝ) - 2) +
        Real.sqrt (((n : ℝ) - (k : ℝ) - 2) ^ 2 + 4 * ((n : ℝ) ^ 2 - (k : ℝ) ^ 2))) / 4 := by
  set D : ℝ := ((n : ℝ) - (k : ℝ) - 2) ^ 2 + 4 * ((n : ℝ) ^ 2 - (k : ℝ) ^ 2)
  set rPos : ℝ := (((n : ℝ) - (k : ℝ) - 2) + Real.sqrt D) / 4
  have hr : IsGreatest {μ : ℝ | (phiG0 n k).IsRoot μ} rPos := by
    obtain ⟨_, hle, hfac⟩ := phiG0_factorization hn rPos
    refine ⟨by change (phiG0 n k).eval rPos = 0; rw [hfac, sub_self, zero_mul], fun μ hμ ↦ ?_⟩
    obtain ⟨_, _, hfacμ⟩ := phiG0_factorization hn μ
    have h0 : (phiG0 n k).eval μ = 0 := hμ.eq_zero
    rw [hfacμ, mul_eq_zero, sub_eq_zero, sub_eq_zero] at h0
    rcases h0 with rfl | rfl <;> [exact le_rfl; exact hle]
  exact (isGreatest_isRoot_phiG0_adjSpectralRadius hn hpar).unique hr

/-- For all `x ≥ (G0Graph n k).adjSpectralRadius`, `(phiG0 n k).eval x ≥ 0`. -/
theorem eval_phiG0_nonneg_of_ge_adjSpectralRadius {n k : ℕ} (hn : k + 2 ≤ n) (hpar : 2 ∣ n - k)
    {x : ℝ} (hx : (G0Graph n k).adjSpectralRadius ≤ x) : 0 ≤ (phiG0 n k).eval x := by
  rw [adjSpectralRadius_G0Graph_eq hn hpar] at hx
  obtain ⟨_, hle, hfac⟩ := phiG0_factorization hn x
  rw [hfac]; exact mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr (hle.trans hx))

/-- Strict lower bound `(n : ℝ) - k - 2 < (H0Graph n k).adjSpectralRadius` (`paper.tex:368`). -/
theorem adjSpectralRadius_H0Graph_gt {n k : ℕ} (hk : 1 ≤ k) (hn : k + 4 ≤ n) :
    (n : ℝ) - (k : ℝ) - 2 < (H0Graph n k).adjSpectralRadius := by
  have : Nonempty (Fin (n - k - 1)) := ⟨⟨0, by omega⟩⟩
  let fFun : Fin (n - k - 1) →
      Fin 2 ⊕ (Fin (n - k - 2 * 2 + 1) ⊕ Σ _ : Fin (k + 2 - 1), Fin 1) := fun i ↦
    if hi : i.1 < 2 then .inl ⟨i.1, hi⟩ else .inr (.inl ⟨i.1 - 2, by omega⟩)
  have hf_inj : Function.Injective fFun := fun i j heq ↦ by
    dsimp only [fFun] at heq
    by_cases hi : i.1 < 2 <;> by_cases hj : j.1 < 2 <;>
      simp only [hi, hj, ↓reduceDIte, Sum.inl.injEq, Sum.inr.injEq, Fin.ext_iff] at heq <;>
      first | exact Fin.ext heq | cases heq | exact Fin.ext (by omega)
  let f : (⊤ : SimpleGraph (Fin (n - k - 1))) →g H0Graph n k :=
    { toFun := fFun
      map_rel' := fun {i j} hij ↦ by
        have hne : i ≠ j := hij; dsimp only [fFun]
        by_cases hi : i.1 < 2 <;> by_cases hj : j.1 < 2
        · simp only [hi, hj, ↓reduceDIte, H0Graph_def, HbGraph_adj_inl, ne_eq, Fin.ext_iff]
          exact Fin.val_ne_of_ne hne
        · simp only [hi, hj, ↓reduceDIte, H0Graph_def]; exact HbGraph_adj_inl_inr _ _
        · simp only [hi, hj, ↓reduceDIte, H0Graph_def]; exact HbGraph_adj_inr_inl _ _
        · simp only [hi, hj, ↓reduceDIte, H0Graph_def, HbGraph_adj_inr_inl_inr_inl, ne_eq,
            Fin.ext_iff]; omega }
  have hnot : ¬ (Function.Bijective f ∧ ∀ u v : Fin (n - k - 1),
      (⊤ : SimpleGraph (Fin (n - k - 1))).Adj u v ↔ (H0Graph n k).Adj (f u) (f v)) := by
    rintro ⟨hbij, -⟩; obtain ⟨i, hi⟩ := hbij.2 (.inr (.inr ⟨⟨0, by omega⟩, ⟨0, by decide⟩⟩))
    change fFun i = _ at hi; dsimp only [fFun] at hi; split_ifs at hi; simp at hi
  have hlt :=
    (connected_H0Graph n k).adjSpectralRadius_lt_of_hom_injective_of_not_iso f hf_inj hnot
  rw [SimpleGraph.adjSpectralRadius_top, Fintype.card_fin] at hlt
  have hcast : ((n - k - 1 : ℕ) : ℝ) - 1 = (n : ℝ) - (k : ℝ) - 2 := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
  rwa [hcast] at hlt

/-- The characteristic polynomial $\Phi_{H_0}(x) = \Phi_{H_2}(x)$ (`paper.tex:364`). -/
noncomputable def phiH0 (n k : ℕ) : Polynomial ℝ := phiHb n k 2
/-- Definitional unfolding of `phiH0`. -/
theorem phiH0_def (n k : ℕ) : phiH0 n k = phiHb n k 2 := by rfl
@[simp] theorem eval_phiH0 (n k : ℕ) (x : ℝ) :
    (phiH0 n k).eval x =
      x ^ 3 - ((n : ℝ) - (k : ℝ) - 3) * x ^ 2 - ((n : ℝ) + (k : ℝ)) * x +
        2 * ((k : ℝ) + 1) * ((n : ℝ) - (k : ℝ) - 4) := by
  rw [phiH0_def, eval_phiHb]; push_cast; ring

private lemma cubic_pos_of_large (a b c M : ℝ) (hM1 : 1 ≤ M)
    (hM2 : 1 ≤ M - (|a| + |b| + |c|)) : 0 < M ^ 3 + a * M ^ 2 + b * M + c := by
  have hM2_le : 1 ≤ M ^ 2 := by nlinarith
  have ha : -(|a| * M ^ 2) ≤ a * M ^ 2 := by nlinarith [neg_abs_le a]
  have hb : -(|b| * M ^ 2) ≤ b * M := by
    have := mul_le_mul_of_nonneg_right (neg_abs_le b) (by linarith : 0 ≤ M)
    have := mul_le_mul_of_nonneg_left (by nlinarith : M ≤ M ^ 2) (abs_nonneg b); linarith
  have hc : -(|c| * M ^ 2) ≤ c := by
    have := neg_abs_le c; have := le_mul_of_one_le_right (abs_nonneg c) hM2_le; linarith
  have : 1 ≤ (M - (|a| + |b| + |c|)) * M ^ 2 := by nlinarith
  linarith

/-- For all `x ≥ (H0Graph n k).adjSpectralRadius`, `(phiH0 n k).eval x ≥ 0`. -/
theorem eval_phiH0_nonneg_of_ge_adjSpectralRadius {n k : ℕ} (hk : 1 ≤ k) (hn : k + 4 ≤ n)
    {x : ℝ} (hx : (H0Graph n k).adjSpectralRadius ≤ x) : 0 ≤ (phiH0 n k).eval x := by
  have hr : IsGreatest {μ : ℝ | (phiH0 n k).IsRoot μ} (H0Graph n k).adjSpectralRadius := by
    rw [phiH0_def, adjSpectralRadius_H0Graph_eq]
    exact isGreatest_isRoot_phiHb_adjSpectralRadius hk (by decide) (by omega)
  by_contra! hneg
  set a := -((n : ℝ) - (k : ℝ) - 3); set b := -((n : ℝ) + (k : ℝ))
  set c := 2 * ((k : ℝ) + 1) * ((n : ℝ) - (k : ℝ) - 4)
  set M := 1 + |a| + |b| + |c| + max x 0
  have hnn : 0 ≤ |a| ∧ 0 ≤ |b| ∧ 0 ≤ |c| := ⟨abs_nonneg a, abs_nonneg b, abs_nonneg c⟩
  have hM_gt : x < M := by linarith [le_max_left x 0, hnn.1, hnn.2.1, hnn.2.2]
  have hM_pos : 0 < (phiH0 n k).eval M := by
    have hform : (phiH0 n k).eval M = M ^ 3 + a * M ^ 2 + b * M + c := by
      rw [eval_phiH0]; dsimp only [a, b, c]; ring
    rw [hform]; have := le_max_right x 0; have := hnn.1; have := hnn.2.1; have := hnn.2.2
    exact cubic_pos_of_large a b c M (by linarith) (by linarith)
  obtain ⟨y, hy_mem, hy_root⟩ := intermediate_value_Icc hM_gt.le
    (phiH0 n k).continuous.continuousOn ⟨hneg.le, hM_pos.le⟩
  have hne : x ≠ (H0Graph n k).adjSpectralRadius := by rintro rfl; linarith [hr.1.eq_zero]
  linarith [hy_mem.1, hr.2 (by simpa [Polynomial.IsRoot] using hy_root),
    lt_of_le_of_ne hx hne.symm]

end QuotientSpectra

end Papers.arxiv_2606_06157
