module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fahimeh Khosh-Ahang Ghasr, "Bounds for
   (strong) Roman k-dominations", arXiv:2604.06818, https://arxiv.org/abs/2604.06818, DOI:
   https://doi.org/10.1016/j.disc.2026.115168. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_06818.BranchBounds
public import Papers.arxiv_2604_06818.Corona
public import Papers.arxiv_2604_06818.TreeBounds

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Extremal Characterizations for Roman $k$-Domination

Sharp extremal characterizations for Roman $k$-domination: `{P_4}`-branch trees
characterize equality in Theorem `\label{3.3}` for all `k ≥ 2`, `{P_4}`-branch graphs characterize
equality in Corollary `\label{3.5}` for all connected graphs when `k ≥ 4`, and the 8-vertex corona
`C_4 ∘ K_1` provides an explicit non-`{P_4}`-branch connected counterexample at `k ∈ {2, 3}`.

## Main declarations

- **Extremal trees (`2 ≤ k`)**: `romanDominationNumber_eq_iff_isP4BranchTree`,
  `romanDominationNumber_rat_eq_iff_isP4BranchTree`.
- **Extremal connected graphs (`4 ≤ k`)**: `romanDominationNumber_eq_iff_isP4BranchGraph`,
  `romanDominationNumber_rat_eq_iff_isP4BranchGraph`.
- **Standing-hypothesis witness and literal refutation (`k ∈ {2, 3}`)**:
  `nonvacuity_standing_hypotheses_roman`, `not_romanDominationNumber_eq_iff_isP4BranchGraph`,
  `romanDominationNumber_cycleGraph_four_corona_bot_counterexample`.

## Source correspondence

Anchored to `manuscript.tex`:
- `\label{3.9}` (lines 763–773): characterization of graphs achieving `γ_k(G) = A_k n`.

## Formalization Notes

See `Papers/arxiv_2604_06818/README.md` (`## Formalization Notes` and `## Refuted Key Results`)
for the `C_4 ∘ K_1` counterexamples refuting the non-tree `→` direction of `\label{3.9}` when
`k ∈ {2, 3}`.
-/

public section

namespace Papers.arxiv_2604_06818

open SimpleGraph

/-! ### 1. Reversed `P_4` Branch Assignment and Rooted-Product Override Helpers -/

section Helpers

private def p4RevBranchFun (k : ℕ) : Fin 4 → ℕ :=
  fun x ↦ p4BranchFun k (TauCeti.pathGraphRevIso 4 x)

private theorem p4RevBranchFun_apply (k : ℕ) (x : Fin 4) :
    p4RevBranchFun k x = if x = 3 then (k + 1) / 2 else if x = 1 then k else 0 := by
  fin_cases x <;> simp [p4RevBranchFun]

private theorem sum_p4RevBranchFun (k : ℕ) : ∑ x : Fin 4, p4RevBranchFun k x = (3 * k + 1) / 2 :=
  (Fintype.sum_equiv (TauCeti.pathGraphRevIso 4).toEquiv _ _ fun _ ↦ rfl).trans (sum_p4BranchFun k)

private theorem isRomanDomFunc_p4RevBranchFun (k : ℕ) :
    (pathGraph 4).IsRomanDomFunc k (p4RevBranchFun k) :=
  (TauCeti.pathGraphRevIso 4).isRomanDomFunc_comp_iff.mpr (isRomanDomFunc_p4BranchFun k)

private def p4TargetFun (k : ℕ) (y : Fin 4) : Fin 4 → ℕ :=
  if y = 1 then p4RevBranchFun k else p4BranchFun k

private theorem isRomanDomFunc_p4TargetFun (k : ℕ) (y : Fin 4) :
    (pathGraph 4).IsRomanDomFunc k (p4TargetFun k y) := by
  dsimp [p4TargetFun]; split_ifs
  · exact isRomanDomFunc_p4RevBranchFun k
  · exact isRomanDomFunc_p4BranchFun k

private theorem sum_p4TargetFun (k : ℕ) (y : Fin 4) :
    ∑ x : Fin 4, p4TargetFun k y x = (3 * k + 1) / 2 := by
  dsimp [p4TargetFun]; split_ifs
  · exact sum_p4RevBranchFun k
  · exact sum_p4BranchFun k

private theorem p4TargetFun_at (k : ℕ) {y : Fin 4} (hy : y = 1 ∨ y = 2) :
    p4TargetFun k y y = k := by
  rcases hy with rfl | rfl <;> simp [p4TargetFun, p4RevBranchFun_apply]

private theorem dom_single {I : Type*} {V : I → Type*} {G : SimpleGraph ((i : I) × V i)}
    (f : (i : I) × V i → ℕ) (k c : ℕ) {p q : (i : I) × V i} (hadj : G.Adj p q)
    (hsum : k ≤ c + f q) : ∃ T : Finset ((i : I) × V i), (∀ w ∈ T, G.Adj p w) ∧
      k ≤ c + ∑ w ∈ T, f w :=
  ⟨{q}, fun _ hw ↦ Finset.mem_singleton.mp hw ▸ hadj, by simpa using hsum⟩

private theorem dom_pair_same {m : ℕ} {G : SimpleGraph ((_ : Fin m) × Fin 4)}
    (f : (_ : Fin m) × Fin 4 → ℕ) (k c : ℕ) {p : (_ : Fin m) × Fin 4} (i : Fin m) {a b : Fin 4}
    (hab : a ≠ b) (h1 : G.Adj p ⟨i, a⟩) (h2 : G.Adj p ⟨i, b⟩)
    (hsum : k ≤ c + f ⟨i, a⟩ + f ⟨i, b⟩) :
    ∃ T : Finset ((_ : Fin m) × Fin 4), (∀ w ∈ T, G.Adj p w) ∧ k ≤ c + ∑ w ∈ T, f w :=
  ⟨{⟨i, a⟩, ⟨i, b⟩}, fun _ hw ↦ (Finset.mem_insert.mp hw).elim (fun h ↦ h ▸ h1)
    (fun h ↦ Finset.mem_singleton.mp h ▸ h2),
    by rw [Finset.sum_pair fun h ↦ hab (by simpa using h)]; omega⟩

private theorem dom_pair_diff {m : ℕ} {G : SimpleGraph ((_ : Fin m) × Fin 4)}
    (f : (_ : Fin m) × Fin 4 → ℕ) (k c : ℕ) {p : (_ : Fin m) × Fin 4} {i j : Fin m}
    (hij : i ≠ j) (a b : Fin 4) (h1 : G.Adj p ⟨i, a⟩) (h2 : G.Adj p ⟨j, b⟩)
    (hsum : k ≤ c + f ⟨i, a⟩ + f ⟨j, b⟩) :
    ∃ T : Finset ((_ : Fin m) × Fin 4), (∀ w ∈ T, G.Adj p w) ∧ k ≤ c + ∑ w ∈ T, f w :=
  ⟨{⟨i, a⟩, ⟨j, b⟩}, fun _ hw ↦ (Finset.mem_insert.mp hw).elim (fun h ↦ h ▸ h1)
    (fun h ↦ Finset.mem_singleton.mp h ▸ h2),
    by rw [Finset.sum_pair fun h ↦ hij (congrArg Sigma.fst h)]; omega⟩

private theorem exists_adj_ne_of_connected {m : ℕ} {H : SimpleGraph (Fin m)} (hH : H.Connected)
    (hm : 2 ≤ m) (i : Fin m) : ∃ j : Fin m, j ≠ i ∧ H.Adj i j := by
  obtain ⟨z, hz⟩ : ∃ z : Fin m, z ≠ i :=
    if hi : i.val = 0 then ⟨⟨1, by omega⟩, fun h ↦ by simp [Fin.ext_iff, hi] at h⟩
    else ⟨⟨0, by omega⟩, fun h ↦ hi (by simp [← h])⟩
  obtain ⟨p⟩ := hH i z
  have hp : ¬ p.Nil := Walk.not_nil_of_ne hz.symm
  exact ⟨p.snd, (p.adj_snd hp).ne.symm, p.adj_snd hp⟩

private theorem sum_erase_const_p4 {m : ℕ} (i₀ : Fin m) (w : ℕ) {F : Fin m → ℕ}
    (hF : ∀ i, i ≠ i₀ → F i = w) : ∑ i : Fin m, F i = F i₀ + (m - 1) * w := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]; congr 1
  rw [Finset.sum_congr rfl fun i hi ↦ hF i (Finset.ne_of_mem_erase hi), Finset.sum_const,
    Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin, smul_eq_mul]

private abbrev rpP4 {m : ℕ} (H : SimpleGraph (Fin m)) : SimpleGraph ((_ : Fin m) × Fin 4) :=
  rootedProduct H (fun _ ↦ pathGraph 4) (fun _ ↦ 1)

private theorem rpP4_fiber_adj {m : ℕ} {H : SimpleGraph (Fin m)}
    {G : SimpleGraph ((_ : Fin m) × Fin 4)} (hsub : rpP4 H ≤ G) (i : Fin m) (a b : Fin 4)
    (hab : (pathGraph 4).Adj a b) : G.Adj ⟨i, a⟩ ⟨i, b⟩ :=
  hsub (rootedProduct_adj_mk_same.mpr hab)

/-- Contradiction when overriding fibers in `S` on `rpP4 H ≤ G` while assigning
`p4TargetFun k (ys i)` elsewhere yields total weight `< m * ((3 * k + 1) / 2)`. -/
private theorem override_lt {m k : ℕ} {H : SimpleGraph (Fin m)}
    {G : SimpleGraph ((_ : Fin m) × Fin 4)} (hsub : rpP4 H ≤ G)
    (hG : G.romanKDominationNumber k = m * ((3 * k + 1) / 2)) (S : Finset (Fin m))
    (f : (_ : Fin m) × Fin 4 → ℕ) (ys : Fin m → Fin 4)
    (hrest : ∀ i, i ∉ S → ∀ x, f ⟨i, x⟩ = p4TargetFun k (ys i) x)
    (hle : ∀ i ∈ S, ∀ x, f ⟨i, x⟩ ≤ k)
    (htot : ∑ p : (_ : Fin m) × Fin 4, f p < m * ((3 * k + 1) / 2))
    (hdom : ∀ i ∈ S, ∀ x, 2 * f ⟨i, x⟩ < k → ∃ T : Finset ((_ : Fin m) × Fin 4),
      (∀ w ∈ T, G.Adj ⟨i, x⟩ w) ∧ k ≤ f ⟨i, x⟩ + ∑ w ∈ T, f w) : False := by
  have hf : G.IsRomanDomFunc k f := isRomanDomFunc_of_le_rootedProduct_override hsub S
    (fun i hi ↦ by rw [funext (hrest i hi)]; exact isRomanDomFunc_p4TargetFun k (ys i)) hle hdom
  have := romanKDominationNumber_le_of_isRomanDomFunc hf; omega

private theorem override_single_lt {m k : ℕ} {H : SimpleGraph (Fin m)}
    {G : SimpleGraph ((_ : Fin m) × Fin 4)} (hsub : rpP4 H ≤ G)
    (hG : G.romanKDominationNumber k = m * ((3 * k + 1) / 2)) (i₀ : Fin m) (g₀ : Fin 4 → ℕ)
    (ys : Fin m → Fin 4) (hle : ∀ x, g₀ x ≤ k) (hsum : ∑ x : Fin 4, g₀ x < (3 * k + 1) / 2)
    (hdom : ∀ x : Fin 4, 2 * g₀ x < k → ∃ T : Finset ((_ : Fin m) × Fin 4),
      (∀ w ∈ T, G.Adj ⟨i₀, x⟩ w) ∧
        k ≤ g₀ x + ∑ w ∈ T, (if w.1 = i₀ then g₀ w.2 else p4TargetFun k (ys w.1) w.2)) :
    False := by
  let f : (_ : Fin m) × Fin 4 → ℕ := fun p ↦
    if p.1 = i₀ then g₀ p.2 else p4TargetFun k (ys p.1) p.2
  refine override_lt hsub hG {i₀} f ys
    (fun i hi x ↦ by simp only [f, Finset.notMem_singleton.mp hi, ↓reduceIte])
    (fun i hi x ↦ by simp only [f, Finset.mem_singleton.mp hi, ↓reduceIte]; exact hle x) ?_
    (fun i hi x hx ↦ by
      obtain rfl := Finset.mem_singleton.mp hi
      simp only [f, ↓reduceIte] at hx ⊢; exact hdom x hx)
  rw [Fintype.sum_sigma, sum_erase_const_p4 i₀ ((3 * k + 1) / 2) fun i hi ↦ by
    rw [funext fun x ↦ (by simp only [f, hi, ↓reduceIte] : f ⟨i, x⟩ = p4TargetFun k (ys i) x)]
    exact sum_p4TargetFun k (ys i)]
  simp only [f, ↓reduceIte]; have hm1 : 1 ≤ m := Fin.pos i₀
  have : m * ((3 * k + 1) / 2) = (3 * k + 1) / 2 + (m - 1) * ((3 * k + 1) / 2) := by
    conv_lhs => rw [show m = 1 + (m - 1) by omega, Nat.add_mul, one_mul]
  omega

private theorem override_two_lt {m k : ℕ} {H : SimpleGraph (Fin m)}
    {G : SimpleGraph ((_ : Fin m) × Fin 4)} (hsub : rpP4 H ≤ G)
    (hG : G.romanKDominationNumber k = m * ((3 * k + 1) / 2)) {i₀ i₁ : Fin m} (hne : i₀ ≠ i₁)
    (g₀ g₁ : Fin 4 → ℕ) (hle₀ : ∀ x, g₀ x ≤ k) (hle₁ : ∀ x, g₁ x ≤ k)
    (hsum : (∑ x : Fin 4, g₀ x) + ∑ x : Fin 4, g₁ x < 2 * ((3 * k + 1) / 2))
    (hdom₀ : ∀ x : Fin 4, 2 * g₀ x < k → ∃ T : Finset ((_ : Fin m) × Fin 4),
      (∀ w ∈ T, G.Adj ⟨i₀, x⟩ w) ∧ k ≤ g₀ x + ∑ w ∈ T,
        (if w.1 = i₀ then g₀ w.2 else if w.1 = i₁ then g₁ w.2 else p4BranchFun k w.2))
    (hdom₁ : ∀ x : Fin 4, 2 * g₁ x < k → ∃ T : Finset ((_ : Fin m) × Fin 4),
      (∀ w ∈ T, G.Adj ⟨i₁, x⟩ w) ∧ k ≤ g₁ x + ∑ w ∈ T,
        (if w.1 = i₀ then g₀ w.2 else if w.1 = i₁ then g₁ w.2 else p4BranchFun k w.2)) :
    False := by
  let f : (_ : Fin m) × Fin 4 → ℕ := fun p ↦
    if p.1 = i₀ then g₀ p.2 else if p.1 = i₁ then g₁ p.2 else p4BranchFun k p.2
  refine override_lt hsub hG {i₀, i₁} f (fun _ ↦ 2)
    (fun i hi x ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      simp [f, hi.1, hi.2, p4TargetFun])
    (fun i hi x ↦ by
      rcases Finset.mem_insert.mp hi with rfl | hi₁
      · simp only [f, ↓reduceIte]; exact hle₀ x
      · simp only [f, Finset.mem_singleton.mp hi₁, hne.symm, ↓reduceIte]; exact hle₁ x) ?_
    (fun i hi x hx ↦ by
      rcases Finset.mem_insert.mp hi with rfl | hi₁
      · simp only [f, ↓reduceIte] at hx ⊢; exact hdom₀ x hx
      · obtain rfl := Finset.mem_singleton.mp hi₁
        simp only [f, hne.symm, ↓reduceIte] at hx ⊢; exact hdom₁ x hx)
  have hmem₀ : i₀ ∈ (Finset.univ : Finset (Fin m)) := Finset.mem_univ i₀
  have hmem₁ : i₁ ∈ Finset.univ.erase i₀ := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ i₁⟩
  rw [Fintype.sum_sigma, ← Finset.add_sum_erase _ _ hmem₀, ← Finset.add_sum_erase _ _ hmem₁]
  have hcongr : ∑ i ∈ (Finset.univ.erase i₀).erase i₁, ∑ x : Fin 4, f ⟨i, x⟩ =
      ∑ _i ∈ (Finset.univ.erase i₀).erase i₁, (3 * k + 1) / 2 :=
    Finset.sum_congr rfl fun i hi ↦ by
      have hi1 := (Finset.mem_erase.mp hi).1
      have hi0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
      rw [funext fun x ↦ (by simp only [f, hi0, hi1, ↓reduceIte] : f ⟨i, x⟩ = p4BranchFun k x)]
      exact sum_p4BranchFun k
  rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem hmem₁,
    Finset.card_erase_of_mem hmem₀, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hm2 : 2 ≤ m := by
    by_contra hlt; exact hne ((Fin.subsingleton_iff_le_one.mpr (by omega)).elim _ _)
  have : m * ((3 * k + 1) / 2) = 2 * ((3 * k + 1) / 2) + (m - 1 - 1) * ((3 * k + 1) / 2) := by
    conv_lhs => rw [show m = 2 + (m - 1 - 1) by omega, Nat.add_mul]
  simp only [f, hne.symm, ↓reduceIte]; omega

/-- Per-fiber `P_4` assignment of weight `2 * ((k + 1) / 2)` needing external domination only at
`x₀ ∈ {0, 3}` (where value is `0`). -/
private def p4LeafDrop (k : ℕ) (x : Fin 4) : Fin 4 → ℕ :=
  if x = 0 then ![0, (k + 1) / 2, 0, (k + 1) / 2] else ![(k + 1) / 2, 0, (k + 1) / 2, 0]

private theorem p4LeafDrop_le {k : ℕ} (hk : 2 ≤ k) (x z : Fin 4) : p4LeafDrop k x z ≤ k := by
  dsimp [p4LeafDrop]; split_ifs <;> fin_cases z <;> simp <;> omega

private theorem sum_p4LeafDrop {k : ℕ} (x : Fin 4) :
    ∑ z : Fin 4, p4LeafDrop k x z = 2 * ((k + 1) / 2) := by
  dsimp [p4LeafDrop]; split_ifs <;> (rw [Fin.sum_univ_four]; simp; omega)

private theorem p4LeafDrop_dom {m k : ℕ} {H : SimpleGraph (Fin m)}
    {G : SimpleGraph ((_ : Fin m) × Fin 4)} (hsub : rpP4 H ≤ G) (i : Fin m) {x : Fin 4}
    (hx : x = 0 ∨ x = 3) (f : (_ : Fin m) × Fin 4 → ℕ)
    (hfi : ∀ z, f ⟨i, z⟩ = p4LeafDrop k x z) {z : Fin 4} (hz : 2 * p4LeafDrop k x z < k) :
    z = x ∨ ∃ T : Finset ((_ : Fin m) × Fin 4), (∀ w ∈ T, G.Adj ⟨i, z⟩ w) ∧
      k ≤ p4LeafDrop k x z + ∑ w ∈ T, f w := by
  have hp4 := rpP4_fiber_adj hsub i
  rcases hx with rfl | rfl
  · fin_cases z <;> simp [p4LeafDrop] at hz <;> try omega
    · exact Or.inl rfl
    · exact Or.inr (dom_pair_same f k _ i (by decide) (hp4 2 1 (by decide)) (hp4 2 3 (by decide))
        (by simp [hfi, p4LeafDrop]; omega))
  · fin_cases z <;> simp [p4LeafDrop] at hz <;> try omega
    · exact Or.inr (dom_pair_same f k _ i (by decide) (hp4 1 0 (by decide)) (hp4 1 2 (by decide))
        (by simp [hfi, p4LeafDrop]; omega))
    · exact Or.inl rfl

end Helpers

/-! ### 2. Tree Characterization for All `2 ≤ k` -/

section TreeExtremal

private def extendBaseGraph {m : ℕ} (H : SimpleGraph (Fin m)) (o : Option (Fin m)) :
    SimpleGraph (Fin (m + 1)) :=
  SimpleGraph.fromRel fun a b ↦
    (∃ (ha : a ≠ Fin.last m) (hb : b ≠ Fin.last m), H.Adj (a.castPred ha) (b.castPred hb)) ∨
    (∃ i₀, o = some i₀ ∧ a = Fin.castSucc i₀ ∧ b = Fin.last m)

private theorem extendBaseGraph_adj_castSucc {m : ℕ} (H : SimpleGraph (Fin m))
    (o : Option (Fin m)) (a b : Fin m) :
    (extendBaseGraph H o).Adj (Fin.castSucc a) (Fin.castSucc b) ↔ H.Adj a b := by
  simpa [extendBaseGraph, Fin.castSucc_ne_last, H.adj_comm] using fun h ↦ H.ne_of_adj h

private theorem extendBaseGraph_adj_last_castSucc {m : ℕ} (H : SimpleGraph (Fin m))
    (i₀ j : Fin m) : (extendBaseGraph H (some i₀)).Adj (Fin.last m) (Fin.castSucc j) ↔ j = i₀ := by
  simp [extendBaseGraph, Fin.castSucc_ne_last, (Fin.castSucc_ne_last _).symm, eq_comm]

private theorem connected_extendBaseGraph {m : ℕ} {H : SimpleGraph (Fin m)} (hH : H.Connected)
    (i₀ : Fin m) : (extendBaseGraph H (some i₀)).Connected := by
  let emb : H ↪g extendBaseGraph H (some i₀) :=
    ⟨Fin.castSuccEmb, extendBaseGraph_adj_castSucc H (some i₀) _ _⟩
  have hlast : (extendBaseGraph H (some i₀)).Adj (Fin.last m) (Fin.castSucc i₀) :=
    (extendBaseGraph_adj_last_castSucc H i₀ i₀).mpr rfl
  have hto_i₀ : ∀ x : Fin (m + 1), (extendBaseGraph H (some i₀)).Reachable x (Fin.castSucc i₀) :=
    Fin.lastCases hlast.reachable fun j ↦ ⟨(hH j i₀).some.map emb.toHom⟩
  exact ⟨fun x y ↦ (hto_i₀ x).trans (hto_i₀ y).symm⟩

private theorem treeParent_mem_compl_sector {W : Type*} {T : SimpleGraph W} (hT : T.IsTree)
    {r u : W} (hur : u ≠ r) : hT.treeParent r u ∈ ((hT.sector r u)ᶜ : Set W) :=
  hT.notMem_sector_of_isChild (hT.isChild_treeParent hur)

private noncomputable def attachBranchEquiv {W : Type*} {T : SimpleGraph W} (hT : T.IsTree)
    (r u : W) (e₁ : T.induce (hT.sector r u) ≃g pathGraph 4) {m : ℕ} {H : SimpleGraph (Fin m)}
    (e₂ : T.induce ((hT.sector r u)ᶜ : Set W) ≃g rpP4 H) : W ≃ (_ : Fin (m + 1)) × Fin 4 where
  toFun v :=
    have := Classical.propDecidable (v ∈ hT.sector r u)
    if hv : v ∈ hT.sector r u then ⟨Fin.last m, e₁ ⟨v, hv⟩⟩
    else ⟨Fin.castSucc (e₂ ⟨v, hv⟩).1, (e₂ ⟨v, hv⟩).2⟩
  invFun q :=
    if hlast : q.1 = Fin.last m then (e₁.symm q.2).1 else (e₂.symm ⟨q.1.castPred hlast, q.2⟩).1
  left_inv v := by classical by_cases hv : v ∈ hT.sector r u <;> simp [hv, Fin.castSucc_ne_last]
  right_inv := fun ⟨i, x⟩ ↦ Fin.lastCases (by classical simp)
    (fun j ↦ by
      classical
      have hnot : (e₂.symm ⟨j, x⟩).1 ∉ hT.sector r u := (e₂.symm ⟨j, x⟩).2
      simp [Fin.castSucc_ne_last, hnot]) i

private noncomputable def attachBranchIso {W : Type*} {T : SimpleGraph W} (hT : T.IsTree)
    {r u : W} (hur : u ≠ r) (e₁ : T.induce (hT.sector r u) ≃g pathGraph 4)
    (he₁ : e₁ ⟨u, hT.self_mem_sector r u⟩ = 1) {m : ℕ} (H : SimpleGraph (Fin m)) (i₀ : Fin m)
    (e₂ : T.induce ((hT.sector r u)ᶜ : Set W) ≃g rpP4 H)
    (he₂ : e₂ ⟨hT.treeParent r u, treeParent_mem_compl_sector hT hur⟩ = ⟨i₀, 1⟩) :
    T ≃g rpP4 (extendBaseGraph H (some i₀)) := by
  classical
  let S := hT.sector r u
  refine { toEquiv := attachBranchEquiv hT r u e₁ e₂, map_rel_iff' := fun {a b} ↦ ?_ }
  have hcross : ∀ {x y : W} (hx : x ∈ S) (hy : y ∉ S),
      (rpP4 (extendBaseGraph H (some i₀))).Adj ⟨Fin.last m, e₁ ⟨x, hx⟩⟩
        ⟨Fin.castSucc (e₂ ⟨y, hy⟩).1, (e₂ ⟨y, hy⟩).2⟩ ↔ T.Adj x y := fun {x y} hx hy ↦ by
    rw [rootedProduct_adj_of_fst_ne _ _ _ (Fin.castSucc_ne_last _).symm,
      extendBaseGraph_adj_last_castSucc, sector_compl_adj_iff hT hur hx hy]
    refine ⟨fun ⟨hi₀, hx₁, hy₁⟩ ↦ ?_, fun ⟨hx_eq, hy_eq⟩ ↦ ?_⟩
    · have hy_eq' : e₂ ⟨y, hy⟩ = ⟨i₀, 1⟩ := Sigma.ext hi₀ (heq_of_eq hy₁)
      exact ⟨congrArg Subtype.val (e₁.injective (hx₁.trans he₁.symm)),
        congrArg Subtype.val (e₂.injective (hy_eq'.trans he₂.symm))⟩
    · subst hx_eq hy_eq; exact ⟨by rw [he₂], he₁, by rw [he₂]⟩
  change (rpP4 (extendBaseGraph H (some i₀))).Adj (attachBranchEquiv hT r u e₁ e₂ a)
    (attachBranchEquiv hT r u e₁ e₂ b) ↔ T.Adj a b
  by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;>
    simp only [attachBranchEquiv, Equiv.coe_fn_mk, ha, hb, ↓reduceDIte, S]
  · rw [rootedProduct_adj_mk_same]; exact e₁.map_adj_iff (v := ⟨a, ha⟩) (w := ⟨b, hb⟩)
  · exact hcross ha hb
  · rw [adj_comm, hcross hb ha, adj_comm]
  · have hiff_Sc : (T.induce (Sᶜ : Set W)).Adj ⟨a, ha⟩ ⟨b, hb⟩ ↔ T.Adj a b := Iff.rfl
    rw [← hiff_Sc, ← e₂.map_adj_iff]
    rcases e₂ ⟨a, ha⟩ with ⟨i, x⟩; rcases e₂ ⟨b, hb⟩ with ⟨j, y⟩
    by_cases hij : i = j
    · subst hij; simp only [rootedProduct_adj_mk_same]
    · rw [rootedProduct_adj_of_fst_ne _ _ _ ((Fin.castSucc_injective m).ne hij),
        rootedProduct_adj_of_fst_ne _ _ _ hij, extendBaseGraph_adj_castSucc]

private theorem isP4BranchTree_of_eq_aux.{u} :
    ∀ (n : ℕ) (W : Type u) [Fintype W] (T : SimpleGraph W), T.IsTree →
      Fintype.card W = n → 3 ≤ n → ∀ {k : ℕ}, 2 ≤ k →
        8 * T.romanKDominationNumber k = romanUpperNum k * Fintype.card W → T.IsP4BranchTree := by
  intro n
  refine Nat.strong_induction_on n fun n ih W _ T hT hn h3n k hk heq ↦ ?_
  classical
  rcases romanDominationNumber_eq_tree_decomp hT (hn ▸ h3n) hk heq with ⟨⟨e⟩⟩ | ⟨r, u, hur, hstep⟩
  · exact e.symm.isP4BranchTree_iff.mp isP4BranchTree_pathGraph_four
  · obtain ⟨h3Sc, hltSc, heqSc, e₁, he₁⟩ := hstep
    let S := hT.sector r u
    have ihSc := ih (Fintype.card (Sᶜ : Set W)) (hn ▸ hltSc) (Sᶜ : Set W)
      (T.induce (Sᶜ : Set W)) (isTree_induce_compl_sector hT r u hur) rfl h3Sc hk heqSc
    obtain ⟨m, H'', hH'', ⟨e₂⟩⟩ := (isP4BranchGraph_iff _).mp ihSc.2
    let p := hT.treeParent r u
    have hp : p ∈ (Sᶜ : Set W) := treeParent_mem_compl_sector hT hur
    rcases he₂_p : e₂ ⟨p, hp⟩ with ⟨i₀, x₀⟩
    let h := (k + 1) / 2
    have hh : k ≤ 2 * h ∧ h ≤ k ∧ 2 * h < (3 * k + 1) / 2 := by dsimp [h]; omega
    have hcontra : ∀ (g₀ : Fin 4 → ℕ) (ys : Fin m → Fin 4),
        (∀ z, g₀ z ≤ k) → ∑ z : Fin 4, g₀ z < (3 * k + 1) / 2 →
        (∀ z : Fin 4, 2 * g₀ z < k → z = x₀ ∨ ∃ S₀ : Finset ((_ : Fin m) × Fin 4),
          (∀ w ∈ S₀, (rpP4 H'').Adj ⟨i₀, z⟩ w) ∧
            k ≤ g₀ z + ∑ w ∈ S₀, (if w.1 = i₀ then g₀ w.2 else p4TargetFun k (ys w.1) w.2)) →
        False := fun g₀ ys hg₀_le hg₀_sum hg₀_dom ↦ by
      let eqv := attachBranchEquiv hT r u e₁ e₂
      let T' : SimpleGraph ((_ : Fin (m + 1)) × Fin 4) := T.comap eqv.symm
      have eT : T ≃g T' := { toEquiv := eqv, map_rel_iff' := fun {a b} ↦ by simp [T'] }
      have hsub : rpP4 (extendBaseGraph H'' none) ≤ T' := fun ⟨a, x⟩ ⟨b, y⟩ hab ↦ by
        change T.Adj (eqv.symm ⟨a, x⟩) (eqv.symm ⟨b, y⟩)
        by_cases hij : a = b
        · subst hij; rw [rootedProduct_adj_mk_same] at hab
          refine Fin.lastCases ?_ (fun j ↦ ?_) a
          · simp only [eqv, attachBranchEquiv, Equiv.coe_fn_symm_mk, ↓reduceDIte]
            exact e₁.symm.map_adj_iff.mpr hab
          · simp only [eqv, attachBranchEquiv, Equiv.coe_fn_symm_mk, Fin.castSucc_ne_last,
              ↓reduceDIte, Fin.castPred_castSucc]
            exact e₂.symm.map_adj_iff.mpr (rpP4_fiber_adj le_rfl j x y hab)
        · obtain ⟨hHb, rfl, rfl⟩ := (rootedProduct_adj_of_fst_ne _ _ _ hij).mp hab
          rcases hHb.2 with (⟨ha, hb, hAdj⟩ | ⟨_, ⟨⟩, _⟩) | (⟨hb, ha, hAdj⟩ | ⟨_, ⟨⟩, _⟩)
          · simp only [eqv, attachBranchEquiv, Equiv.coe_fn_symm_mk, ha, hb, ↓reduceDIte]
            exact e₂.symm.map_adj_iff.mpr ((rootedProduct_adj_roots _ _ _ _ _).mpr hAdj)
          · simp only [eqv, attachBranchEquiv, Equiv.coe_fn_symm_mk, ha, hb, ↓reduceDIte]
            exact e₂.symm.map_adj_iff.mpr ((rootedProduct_adj_roots _ _ _ _ _).mpr hAdj.symm)
      have hcardW : Fintype.card W = 4 * (m + 1) := by
        rw [Fintype.card_congr eqv, Fintype.card_sigma, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, Fintype.card_fin, smul_eq_mul, mul_comm]
      have hT'_dom : T'.romanKDominationNumber k = (m + 1) * ((3 * k + 1) / 2) := by
        have h1 := eT.symm.romanKDominationNumber_eq k
        have h2 := two_mul_add_one_div_two_eq_romanUpperNum k
        rw [hcardW] at heq; nlinarith
      let ys' : Fin (m + 1) → Fin 4 := Fin.lastCases 1 ys
      refine override_single_lt hsub hT'_dom (Fin.castSucc i₀) g₀ ys' hg₀_le hg₀_sum fun z hz ↦ ?_
      rcases hg₀_dom z hz with rfl | ⟨S₀, hS₀_adj, hS₀_sum⟩
      · have hadj_up : T'.Adj ⟨Fin.castSucc i₀, z⟩ ⟨Fin.last m, 1⟩ := by
          have hp_eq : e₂.symm ⟨i₀, z⟩ = ⟨p, hp⟩ := e₂.symm_apply_eq.mpr he₂_p.symm
          have hu_eq : e₁.symm 1 = ⟨u, hT.self_mem_sector r u⟩ := e₁.symm_apply_eq.mpr he₁.symm
          change T.Adj (eqv.symm ⟨Fin.castSucc i₀, z⟩) (eqv.symm ⟨Fin.last m, 1⟩)
          simp only [eqv, attachBranchEquiv, Equiv.coe_fn_symm_mk, Fin.castSucc_ne_last,
            ↓reduceDIte, Fin.castPred_castSucc, hp_eq, hu_eq]
          exact hT.adj_treeParent hur
        exact dom_single _ _ _ hadj_up
          (by simp [ys', (Fin.castSucc_ne_last i₀).symm, p4TargetFun_at k (Or.inl rfl)])
      · let emb : (_ : Fin m) × Fin 4 ↪ (_ : Fin (m + 1)) × Fin 4 :=
          ⟨fun w ↦ ⟨Fin.castSucc w.1, w.2⟩, fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by simpa using h⟩
        refine ⟨S₀.map emb, fun w' hw' ↦ ?_, ?_⟩
        · obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hw'
          change T.Adj (eqv.symm ⟨Fin.castSucc i₀, z⟩) (eqv.symm ⟨Fin.castSucc w.1, w.2⟩)
          simp only [eqv, attachBranchEquiv, Equiv.coe_fn_symm_mk, Fin.castSucc_ne_last,
            ↓reduceDIte, Fin.castPred_castSucc]
          exact e₂.symm.map_adj_iff.mpr (hS₀_adj w hw)
        · rw [Finset.sum_map]
          have hcongr : (∑ w ∈ S₀, if (emb w).1 = Fin.castSucc i₀ then g₀ (emb w).2
              else p4TargetFun k (ys' (emb w).1) (emb w).2) =
              ∑ w ∈ S₀, if w.1 = i₀ then g₀ w.2 else p4TargetFun k (ys w.1) w.2 :=
            Finset.sum_congr rfl fun w _ ↦ by
              change (if Fin.castSucc w.1 = Fin.castSucc i₀ then g₀ w.2
                else p4TargetFun k (ys' (Fin.castSucc w.1)) w.2) = _
              simp [ys', Fin.castSucc_injective m |>.eq_iff]
          rw [hcongr]; exact hS₀_sum
    fin_cases x₀
    · exact (hcontra (p4LeafDrop k 0) (fun _ ↦ 2) (p4LeafDrop_le hk 0)
        (by rw [sum_p4LeafDrop]; omega) fun x hlt ↦
          p4LeafDrop_dom le_rfl i₀ (Or.inl rfl) _ (fun _ ↦ by simp) hlt).elim
    · exact ⟨hT, (isP4BranchGraph_iff T).mpr ⟨m + 1, extendBaseGraph H'' (some i₀),
        connected_extendBaseGraph hH'' i₀, ⟨attachBranchIso hT hur e₁ he₁ H'' i₀ e₂ he₂_p⟩⟩⟩
    · by_cases hm_eq : m = 1
      · subst hm_eq; obtain rfl : i₀ = 0 := Subsingleton.elim _ _
        let revIso : rpP4 H'' ≃g rpP4 H'' :=
          { toEquiv := Equiv.sigmaCongrRight fun _ ↦ (TauCeti.pathGraphRevIso 4).toEquiv
            map_rel_iff' := fun {p₁ p₂} ↦ by
              rcases p₁ with ⟨a, x⟩; rcases p₂ with ⟨b, y⟩
              obtain rfl : a = b := Subsingleton.elim a b
              simpa [rootedProduct_adj_mk_same] using (TauCeti.pathGraphRevIso 4).map_adj_iff }
        have he₂' : (e₂.trans revIso) ⟨p, hp⟩ = ⟨0, 1⟩ := by simp [revIso, he₂_p]
        exact ⟨hT, (isP4BranchGraph_iff T).mpr ⟨2, extendBaseGraph H'' (some 0),
          connected_extendBaseGraph hH'' 0,
          ⟨attachBranchIso hT hur e₁ he₁ H'' 0 (e₂.trans revIso) he₂'⟩⟩⟩
      · have hm1 : 1 ≤ m := Fin.pos i₀
        obtain ⟨i₁, hi10, hadj01⟩ := exists_adj_ne_of_connected hH'' (by omega) i₀
        let ys : Fin m → Fin 4 := fun i ↦ if i = i₁ then 1 else 2
        refine (hcontra ![h, 0, 0, h] ys (fun y ↦ by fin_cases y <;> simp [hh.2.1])
          (by rw [Fin.sum_univ_four]; simp; omega) fun x hlt ↦ ?_).elim
        fin_cases x <;> simp at hlt
        · omega
        · exact Or.inr (dom_single _ _ _
            ((rootedProduct_adj_roots H'' (fun _ ↦ pathGraph 4) (fun _ ↦ 1) i₀ i₁).mpr hadj01)
            (by simp [hi10, ys, p4TargetFun_at k (Or.inl rfl)]))
        · exact Or.inl rfl
        · omega
    · exact (hcontra (p4LeafDrop k 3) (fun _ ↦ 2) (p4LeafDrop_le hk 3)
        (by rw [sum_p4LeafDrop]; omega) fun x hlt ↦
          p4LeafDrop_dom le_rfl i₀ (Or.inr rfl) _ (fun _ ↦ by simp) hlt).elim

/-- Theorem `\label{3.9}` on trees: for every tree `T` of order `n ≥ 3` and every `k ≥ 2`,
`8 * T.romanKDominationNumber k = romanUpperNum k * n` if and only if `T` is a `{P_4}`-branch
tree. -/
theorem romanDominationNumber_eq_iff_isP4BranchTree {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (hcard : 3 ≤ Fintype.card V) {k : ℕ} (hk : 2 ≤ k) :
    8 * T.romanKDominationNumber k = romanUpperNum k * Fintype.card V ↔ T.IsP4BranchTree :=
  ⟨isP4BranchTree_of_eq_aux (Fintype.card V) V T hT rfl hcard hk,
    fun hB ↦ romanDominationNumber_eq_of_isP4BranchGraph hB.2 k⟩

/-- Rational form of `romanDominationNumber_eq_iff_isP4BranchTree`. -/
theorem romanDominationNumber_rat_eq_iff_isP4BranchTree {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) (hcard : 3 ≤ Fintype.card V) {k : ℕ} (hk : 2 ≤ k) :
    (T.romanKDominationNumber k : ℚ) = romanUpperCoeff k * Fintype.card V ↔ T.IsP4BranchTree :=
  eq_romanUpperCoeff_mul_iff.trans (romanDominationNumber_eq_iff_isP4BranchTree hT hcard hk)

end TreeExtremal

/-! ### 3. Connected Graph Characterization for All `4 ≤ k` and `k ∈ {2, 3}` Counterexamples -/

section ConnectedExtremal

private theorem no_fiber_chord {m k : ℕ} (hk : 2 ≤ k) {H : SimpleGraph (Fin m)}
    {G : SimpleGraph ((_ : Fin m) × Fin 4)} (hsub : rpP4 H ≤ G)
    (hG : G.romanKDominationNumber k = m * ((3 * k + 1) / 2)) (i₀ : Fin m) (x y : Fin 4)
    (hadj : G.Adj ⟨i₀, x⟩ ⟨i₀, y⟩) : (pathGraph 4).Adj x y := by
  by_contra hnot
  have hxy_ne : x ≠ y := fun h ↦ G.loopless.irrefl _ (h ▸ hadj)
  wlog hlt : x < y generalizing x y
  · exact this y x hadj.symm (fun h ↦ hnot h.symm) hxy_ne.symm
      (lt_of_le_of_ne (not_lt.mp hlt) hxy_ne.symm)
  let h := (k + 1) / 2
  have hh : k ≤ 2 * h ∧ h ≤ k ∧ 2 * h < (3 * k + 1) / 2 := by dsimp [h]; omega
  have hp4 := rpP4_fiber_adj hsub i₀
  fin_cases x <;> fin_cases y <;> try ( revert hlt hnot; decide )
  · refine override_single_lt hsub hG i₀ ![0, 0, k, 0] (fun _ ↦ 2)
      (fun z ↦ by fin_cases z <;> simp) (by rw [Fin.sum_univ_four]; simp; omega) fun z hz ↦ ?_
    fin_cases z <;> simp at hz <;> try omega
    · exact dom_single _ _ _ hadj (by simp)
    · exact dom_single _ _ _ (hp4 1 2 (by decide)) (by simp)
    · exact dom_single _ _ _ (hp4 3 2 (by decide)) (by simp)
  · refine override_single_lt hsub hG i₀ ![h, 0, h, 0] (fun _ ↦ 2)
      (fun z ↦ by fin_cases z <;> simp [hh.2.1])
      (by rw [Fin.sum_univ_four]; simp; omega) fun z hz ↦ ?_
    fin_cases z <;> simp at hz <;> try omega
    · exact dom_pair_same _ _ _ i₀ (by decide) (hp4 1 0 (by decide)) (hp4 1 2 (by decide))
        (by simp; omega)
    · exact dom_pair_same _ _ _ i₀ (by decide) hadj.symm (hp4 3 2 (by decide)) (by simp; omega)
  · refine override_single_lt hsub hG i₀ ![0, k, 0, 0] (fun _ ↦ 2)
      (fun z ↦ by fin_cases z <;> simp) (by rw [Fin.sum_univ_four]; simp; omega) fun z hz ↦ ?_
    fin_cases z <;> simp at hz <;> try omega
    · exact dom_single _ _ _ (hp4 0 1 (by decide)) (by simp)
    · exact dom_single _ _ _ (hp4 2 1 (by decide)) (by simp)
    · exact dom_single _ _ _ hadj.symm (by simp)

private theorem no_interbranch_leaf_edge {m k : ℕ} (hk : 2 ≤ k) {H : SimpleGraph (Fin m)}
    {G : SimpleGraph ((_ : Fin m) × Fin 4)} (hsub : rpP4 H ≤ G)
    (hG : G.romanKDominationNumber k = m * ((3 * k + 1) / 2)) {i₀ i₁ : Fin m} (hne : i₀ ≠ i₁)
    {x y : Fin 4} (hx : x = 0 ∨ x = 3) (hadj : G.Adj ⟨i₀, x⟩ ⟨i₁, y⟩) : False := by
  let h := (k + 1) / 2
  have hh : k ≤ 2 * h ∧ h ≤ k ∧ 2 * h < (3 * k + 1) / 2 := by dsimp [h]; omega
  have hp4 := rpP4_fiber_adj hsub
  by_cases hy : y = 1 ∨ y = 2
  · let ys : Fin m → Fin 4 := fun i ↦ if i = i₁ then y else 2
    refine override_single_lt hsub hG i₀ (p4LeafDrop k x) ys (p4LeafDrop_le hk x)
      (by rw [sum_p4LeafDrop]; omega) fun z hz ↦ ?_
    let f₁ : (_ : Fin m) × Fin 4 → ℕ := fun w ↦
      if w.1 = i₀ then p4LeafDrop k x w.2 else p4TargetFun k (ys w.1) w.2
    exact (p4LeafDrop_dom hsub i₀ hx f₁ (fun _ ↦ by simp [f₁]) hz).elim
      (fun hzx ↦ by
        subst hzx
        exact dom_single f₁ k _ hadj (by simp [f₁, hne.symm, ys, p4TargetFun_at k hy])) id
  · have hy03 : y = 0 ∨ y = 3 := by fin_cases y <;> simp at hy ⊢
    let g₀ : Fin 4 → ℕ := if x = 0 then ![h, 0, h, k - h] else ![k - h, h, 0, h]
    have hsum_lt : (2 * h + (k - h)) + 2 * h < 2 * ((3 * k + 1) / 2) := by
      have h2 := two_mul_add_one_div_two_eq_romanUpperNum k
      rcases Nat.even_or_odd' k with ⟨q, rfl | rfl⟩
      · rw [romanUpperNum_of_even (even_two_mul q)] at h2; dsimp [h]; omega
      · rw [romanUpperNum_of_odd (odd_two_mul_add_one q)] at h2; dsimp [h]; omega
    refine override_two_lt hsub hG hne g₀ (p4LeafDrop k y)
      (fun z ↦ by rcases hx with rfl | rfl <;> fin_cases z <;> simp [g₀] <;> omega)
      (p4LeafDrop_le hk y) (by
        have hs0 : ∑ z : Fin 4, g₀ z = 2 * h + (k - h) := by
          rcases hx with rfl | rfl <;> (rw [Fin.sum_univ_four]; simp [g₀]; omega)
        rw [hs0, sum_p4LeafDrop]; exact hsum_lt) (fun z hz ↦ ?_) (fun z hz ↦ ?_)
    · rcases hx with rfl | rfl <;> (fin_cases z <;> simp [g₀] at hz <;> try omega)
      · exact dom_pair_same _ _ _ i₀ (by decide) (hp4 i₀ 1 0 (by decide))
          (hp4 i₀ 1 2 (by decide)) (by simp [g₀]; omega)
      · exact dom_single _ _ _ (hp4 i₀ 3 2 (by decide)) (by simp [g₀]; omega)
      · exact dom_single _ _ _ (hp4 i₀ 0 1 (by decide)) (by simp [g₀]; omega)
      · exact dom_pair_same _ _ _ i₀ (by decide) (hp4 i₀ 2 1 (by decide))
          (hp4 i₀ 2 3 (by decide)) (by simp [g₀]; omega)
    · let f₂ : (_ : Fin m) × Fin 4 → ℕ := fun w ↦
        if w.1 = i₀ then g₀ w.2 else if w.1 = i₁ then p4LeafDrop k y w.2 else p4BranchFun k w.2
      rcases p4LeafDrop_dom hsub i₁ hy03 f₂ (fun _ ↦ by simp [f₂, hne.symm]) hz with rfl | hdom
      · have hgx : g₀ x = h := by rcases hx with rfl | rfl <;> simp [g₀]
        rcases hy03 with rfl | rfl
        · exact dom_pair_diff _ _ _ hne x 1 hadj.symm (hp4 i₁ 0 1 (by decide))
            (by simp [hne.symm, p4LeafDrop, hgx]; omega)
        · exact dom_pair_diff _ _ _ hne x 2 hadj.symm (hp4 i₁ 3 2 (by decide))
            (by simp [hne.symm, p4LeafDrop, hgx]; omega)
      · exact hdom

private theorem interbranch_roots_only {m k : ℕ} (hk : 4 ≤ k) {H : SimpleGraph (Fin m)}
    (hH : H.Connected) {G : SimpleGraph ((_ : Fin m) × Fin 4)} (hsub : rpP4 H ≤ G)
    (hG : G.romanKDominationNumber k = m * ((3 * k + 1) / 2)) {a d : Fin m} (had : a ≠ d)
    {x y : Fin 4} (hadj : G.Adj ⟨a, x⟩ ⟨d, y⟩) : x = 1 ∧ y = 1 := by
  by_contra hnot
  wlog hx1 : x ≠ 1 generalizing a d x y
  · exact this had.symm hadj.symm (fun h ↦ hnot ⟨h.2, h.1⟩) fun hy1 ↦
      hnot ⟨not_ne_iff.mp hx1, hy1⟩
  have hk2 : 2 ≤ k := by omega
  have hx03 : ¬ (x = 0 ∨ x = 3) := fun hx ↦ no_interbranch_leaf_edge hk2 hsub hG had hx hadj
  have hy03 : ¬ (y = 0 ∨ y = 3) := fun hy ↦
    no_interbranch_leaf_edge hk2 hsub hG had.symm hy hadj.symm
  have hx2 : x = 2 := by fin_cases x <;> simp at hx1 hx03 ⊢
  subst hx2
  have hy12 : y = 1 ∨ y = 2 := by fin_cases y <;> simp at hy03 ⊢
  have hm2 : 2 ≤ m := by
    by_contra hlt; exact had ((Fin.subsingleton_iff_le_one.mpr (by omega)).elim a d)
  obtain ⟨b, hba, hab_H⟩ := exists_adj_ne_of_connected hH hm2 a
  have hab_G : G.Adj ⟨a, 1⟩ ⟨b, 1⟩ :=
    hsub ((rootedProduct_adj_roots H (fun _ ↦ pathGraph 4) (fun _ ↦ 1) a b).mpr hab_H)
  have hp4 := rpP4_fiber_adj hsub
  let h := (k + 1) / 2
  have hh : k ≤ 2 * h ∧ h ≤ k ∧ 2 * h < (3 * k + 1) / 2 := by dsimp [h]; omega
  by_cases hbd_y : b = d ∧ y = 2
  · obtain ⟨rfl, rfl⟩ := hbd_y
    let r₁ := (k - h + 1) / 2; let r₂ := (k - h) / 2
    have hr : r₁ + r₂ = k - h ∧ k ≤ h + r₁ + r₂ ∧ k ≤ h + 2 * r₁ := by dsimp [r₁, r₂, h]; omega
    have hsum_lt : (2 * h + r₁ + r₂) + (2 * h + r₁) < 2 * ((3 * k + 1) / 2) := by
      have h2 := two_mul_add_one_div_two_eq_romanUpperNum k
      rcases Nat.even_or_odd' k with ⟨q, rfl | rfl⟩
      · rw [romanUpperNum_of_even (even_two_mul q)] at h2; dsimp [r₁, r₂, h]; omega
      · rw [romanUpperNum_of_odd (odd_two_mul_add_one q)] at h2; dsimp [r₁, r₂, h]; omega
    refine override_two_lt hsub hG had ![h, r₁, r₂, h] ![h, 0, r₁, h]
      (fun z ↦ by fin_cases z <;> simp <;> omega) (fun z ↦ by fin_cases z <;> simp <;> omega)
      (by rw [Fin.sum_univ_four, Fin.sum_univ_four]; simp; omega) (fun z hz ↦ ?_) (fun z hz ↦ ?_)
    · fin_cases z <;> simp at hz <;> try omega
      · exact dom_pair_same _ _ _ a (by decide) (hp4 a 1 0 (by decide)) (hp4 a 1 2 (by decide))
          (by simp; omega)
      · exact dom_pair_same _ _ _ a (by decide) (hp4 a 2 1 (by decide)) (hp4 a 2 3 (by decide))
          (by simp; omega)
    · fin_cases z <;> simp at hz <;> try omega
      · refine ⟨{⟨a, 1⟩, ⟨b, 0⟩, ⟨b, 2⟩}, fun w hw ↦ ?_, ?_⟩
        · rcases Finset.mem_insert.mp hw with rfl | hw'
          · exact hab_G.symm
          · exact (Finset.mem_insert.mp hw').elim (fun h' ↦ h' ▸ hp4 b 1 0 (by decide))
              (fun h' ↦ Finset.mem_singleton.mp h' ▸ hp4 b 1 2 (by decide))
        · have hnot1 : (⟨a, 1⟩ : (_ : Fin m) × Fin 4) ∉ ({⟨b, 0⟩, ⟨b, 2⟩} : Finset _) := by
            simp [had]
          rw [Finset.sum_insert hnot1, Finset.sum_pair fun h' ↦ by simp at h']
          simp [had.symm]; omega
      · exact dom_pair_diff _ _ _ had 2 3 hadj.symm (hp4 b 2 3 (by decide))
          (by simp [had.symm]; omega)
  · let ys : Fin m → Fin 4 := fun i ↦ if i = b then 1 else if i = d then y else 2
    refine override_single_lt hsub hG a ![h, 0, 0, h] ys
      (fun z ↦ by fin_cases z <;> simp [hh.2.1])
      (by rw [Fin.sum_univ_four]; simp; omega) fun z hz ↦ ?_
    have hys_d : p4TargetFun k (ys d) y = k := by
      by_cases hbd : b = d
      · subst hbd; rcases hy12 with rfl | rfl
        · simp [ys, p4TargetFun_at k (Or.inl rfl)]
        · exact absurd ⟨rfl, rfl⟩ hbd_y
      · simp [ys, Ne.symm hbd, p4TargetFun_at k hy12]
    fin_cases z <;> simp at hz <;> try omega
    · exact dom_single _ _ _ hab_G (by simp [hba, ys, p4TargetFun_at k (Or.inl rfl)])
    · exact dom_single _ _ _ hadj (by simp [had.symm, hys_d])

/-- Theorem `\label{3.9}` for connected graphs (`4 ≤ k`): for every connected graph `G` of order
`n ≥ 3` and every `k ≥ 4`, `8 * G.romanKDominationNumber k = romanUpperNum k * n` if and only if
`G` is a `{P_4}`-branch graph. -/
theorem romanDominationNumber_eq_iff_isP4BranchGraph {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) (hcard : 3 ≤ Fintype.card V) {k : ℕ} (hk : 4 ≤ k) :
    8 * G.romanKDominationNumber k = romanUpperNum k * Fintype.card V ↔ G.IsP4BranchGraph := by
  refine ⟨fun heq ↦ ?_, fun hB ↦ romanDominationNumber_eq_of_isP4BranchGraph hB k⟩
  have hk2 : 2 ≤ k := by omega
  obtain ⟨T, hTG, hT⟩ := hG.exists_isTree_le
  have hle_GT := romanKDominationNumber_anti hTG k
  have hle_T := romanDominationNumber_le_of_isTree hT hcard hk2
  have hTB : T.IsP4BranchTree :=
    (romanDominationNumber_eq_iff_isP4BranchTree hT hcard hk2).mp (by omega)
  obtain ⟨m, H, hH, ⟨e⟩⟩ := (isP4BranchGraph_iff T).mp hTB.2
  let G' : SimpleGraph ((_ : Fin m) × Fin 4) := G.comap e.symm.toEquiv
  have eG : G ≃g G' := { toEquiv := e.toEquiv, map_rel_iff' := fun {a b} ↦ by simp [G'] }
  have hsub : rpP4 H ≤ G' := fun a b hab ↦ hTG (e.symm.map_adj_iff.mpr hab)
  have hcard_m : Fintype.card V = 4 * m := by
    rw [Fintype.card_congr e.toEquiv, Fintype.card_sigma, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, Fintype.card_fin, smul_eq_mul, mul_comm]
  have hG'_dom : G'.romanKDominationNumber k = m * ((3 * k + 1) / 2) := by
    have h1 := eG.symm.romanKDominationNumber_eq k
    have h2 := two_mul_add_one_div_two_eq_romanUpperNum k
    rw [hcard_m] at heq; nlinarith
  let HG : SimpleGraph (Fin m) :=
    { Adj := fun i j ↦ G'.Adj ⟨i, 1⟩ ⟨j, 1⟩, symm := ⟨fun _ _ h ↦ h.symm⟩
      loopless := ⟨fun i h ↦ G'.loopless.irrefl ⟨i, 1⟩ h⟩ }
  have hHG_conn : HG.Connected := hH.mono fun i j hij ↦
    hsub ((rootedProduct_adj_roots H (fun _ ↦ pathGraph 4) (fun _ ↦ 1) i j).mpr hij)
  have hG'_eq : G' = rpP4 HG := by
    ext ⟨i, x⟩ ⟨j, y⟩
    by_cases hij : i = j
    · subst hij; rw [rootedProduct_adj_mk_same]
      exact ⟨no_fiber_chord hk2 hsub hG'_dom i x y, rpP4_fiber_adj hsub i x y⟩
    · rw [rootedProduct_adj_of_fst_ne _ _ _ hij]
      exact ⟨fun hadj ↦ by
          obtain ⟨rfl, rfl⟩ := interbranch_roots_only hk hH hsub hG'_dom hij hadj
          exact ⟨hadj, rfl, rfl⟩,
        fun ⟨hij_HG, (hx : x = 1), (hy : y = 1)⟩ ↦ by subst hx hy; exact hij_HG⟩
  have hIsoHG : G' ≃g rpP4 HG :=
    ⟨Equiv.refl _, fun {a b} ↦ Iff.of_eq (congrFun₂ (congrArg Adj hG'_eq) a b).symm⟩
  exact eG.isP4BranchGraph_iff.mpr ((isP4BranchGraph_iff G').mpr ⟨m, HG, hHG_conn, ⟨hIsoHG⟩⟩)

/-- Rational form of `romanDominationNumber_eq_iff_isP4BranchGraph` (`4 ≤ k`). -/
theorem romanDominationNumber_rat_eq_iff_isP4BranchGraph {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hG : G.Connected) (hcard : 3 ≤ Fintype.card V) {k : ℕ} (hk : 4 ≤ k) :
    (G.romanKDominationNumber k : ℚ) = romanUpperCoeff k * Fintype.card V ↔ G.IsP4BranchGraph :=
  eq_romanUpperCoeff_mul_iff.trans (romanDominationNumber_eq_iff_isP4BranchGraph hG hcard hk)

/-- Explicit counterexample at `k ∈ {2, 3}`: the connected 8-vertex corona `C_4 ∘ K_1` achieves
`8 * γ_k(C_4 ∘ K_1) = romanUpperNum k * 8` (`γ_k(C_4 ∘ K_1) = romanUpperCoeff k * 8`) yet is not a
`{P_4}`-branch graph. -/
theorem romanDominationNumber_cycleGraph_four_corona_bot_counterexample {k : ℕ}
    (hk : k = 2 ∨ k = 3) :
    let G := (cycleGraph 4).corona (⊥ : SimpleGraph Unit)
    G.Connected ∧ Fintype.card (Fin 4 ⊕ (Fin 4 × Unit)) = 8 ∧
      8 * G.romanKDominationNumber k = romanUpperNum k * Fintype.card (Fin 4 ⊕ (Fin 4 × Unit)) ∧
      (G.romanKDominationNumber k : ℚ) =
        romanUpperCoeff k * Fintype.card (Fin 4 ⊕ (Fin 4 × Unit)) ∧
      ¬ G.IsP4BranchGraph := by
  dsimp only
  have hcard : Fintype.card (Fin 4 ⊕ (Fin 4 × Unit)) = 8 := by decide
  have heq : 8 * ((cycleGraph 4).corona (⊥ : SimpleGraph Unit)).romanKDominationNumber k =
      romanUpperNum k * Fintype.card (Fin 4 ⊕ (Fin 4 × Unit)) := by
    rw [hcard]; rcases hk with rfl | rfl
    · rw [romanDominationNumber_cycleGraph_four_corona_bot_two, romanUpperNum_of_even (by decide)]
    · rw [romanDominationNumber_cycleGraph_four_corona_bot_three, romanUpperNum_of_odd (by decide)]
  exact ⟨connected_cycleGraph_four_corona_bot, hcard, heq,
    eq_romanUpperCoeff_mul_iff.mpr heq, not_isP4BranchGraph_cycleGraph_four_corona_bot⟩

/-- Non-vacuity witness for the standing and local hypotheses of Theorem `\label{3.9}` (`2 ≤ k`,
connected graph `G` of order `n ≥ 3`): witnessed positively by `P_4` (order `4 ≥ 3`) and
negatively (for `k ∈ {2, 3}`) by `C_4 ∘ K_1` (order `8 ≥ 3`). -/
theorem nonvacuity_standing_hypotheses_roman {k : ℕ} (hk : 2 ≤ k) :
    (∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
      2 ≤ k ∧ G.Connected ∧ 3 ≤ Fintype.card V ∧ G.IsP4BranchGraph ∧
      (G.romanKDominationNumber k : ℚ) = romanUpperCoeff k * Fintype.card V) ∧
    ((cycleGraph 4).corona (⊥ : SimpleGraph Unit)).Connected ∧
      3 ≤ Fintype.card (Fin 4 ⊕ (Fin 4 × Unit)) := by
  refine ⟨⟨Fin 4, inferInstance, pathGraph 4, hk, isP4BranchTree_pathGraph_four.1.connected,
    by decide, isP4BranchTree_pathGraph_four.2, ?_⟩,
    connected_cycleGraph_four_corona_bot, by decide⟩
  exact eq_romanUpperCoeff_mul_iff.mpr
    (romanDominationNumber_eq_of_isP4BranchGraph isP4BranchTree_pathGraph_four.2 k)

/-- Literal refutation of the non-tree `→` direction of Theorem `\label{3.9}`
(`manuscript.tex:763–765`, `arXiv:2604.06818`): for `k ∈ {2, 3}`, there exists a finite connected
simple graph of order `n ≥ 3` (`C_4 ∘ K_1`, order `8`) satisfying
`(G.romanKDominationNumber k : ℚ) = romanUpperCoeff k * Fintype.card V` that is not a
`{P_4}`-branch graph. -/
theorem not_romanDominationNumber_eq_iff_isP4BranchGraph {k : ℕ} (hk : k = 2 ∨ k = 3) :
    ¬ (∀ {V : Type} [Fintype V] (G : SimpleGraph V), G.Connected → 3 ≤ Fintype.card V →
      ((G.romanKDominationNumber k : ℚ) = romanUpperCoeff k * Fintype.card V ↔
        G.IsP4BranchGraph)) := by
  intro h
  have hce := romanDominationNumber_cycleGraph_four_corona_bot_counterexample hk
  have hiff := (h ((cycleGraph 4).corona (⊥ : SimpleGraph Unit)) hce.1
    (by rw [hce.2.1]; decide)).mp hce.2.2.2.1
  exact hce.2.2.2.2 hiff

end ConnectedExtremal

end Papers.arxiv_2604_06818
