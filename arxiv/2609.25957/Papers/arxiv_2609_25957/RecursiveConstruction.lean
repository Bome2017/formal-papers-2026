module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tapa Manna, Supriyo Dutta, Baby
   Bhattacharya, "Structural Characterizations and Algebraic Realizations of a Family of Regular
   Integral Graphs", arXiv:2609.25957, https://arxiv.org/abs/2609.25957. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_25957.IntegralFamily

/-!
# Recursive Constructions, Two-Directional Commutativity, and Appendix Tables

This module formalizes the graph-theoretic recursive constructions of Section 6, the illustrative
figures (`\label{recursive_example}` and `\label{all-scalable-family}`), and the Appendix
structural and spectral tables of `arXiv:2609.25957` inside `namespace Papers.arxiv_2609_25957`:

1. **Vertical doubling recursion (`h ↦ 2 * h`)**: defines `DoubleHVertex`, `doubleHGraph`
   implementing Procedure `\label{construction_procedure}`, induced recovery of `XGraph h r`,
   the graph isomorphism `doubleHGraphIso : doubleHGraph h r ≃g XGraph (2 * h) r`, the vertex
   and edge increments of Remark (lines 906–908), and non-isomorphism across `{X_{2^k, r}}`.
2. **Horizontal parameter recursion (`r ↦ r + 1`)**: defines `SuccRVertex` and `succRGraph`
   implementing Procedure `\label{proc:r-recursion}`, the graph isomorphism
   `succRGraphIso : succRGraph h r ≃g XGraph h (r + 1)` (Theorem `\label{thm:r-recursion}`),
   and the corresponding vertex and edge increments.
3. **Two-directional commuting square and figure witnesses**: proves commutativity of vertical
   and horizontal recursions (Remark lines 946–970), the explicit TikZ witness
   `\label{recursive_example}` on `(h, r) ∈ {(4, 1), (4, 2), (8, 1), (8, 2)}`, and the 16-graph
   grid summary `\label{all-scalable-family}` (`h ∈ {2, 4, 8, 16}`, `r ∈ {1, 2, 3, 4}`).
4. **Appendix tables (`r = 3`, `n = 3..8`)**: proves exact vertex counts, edge counts,
   independence numbers, and adjacency spectrum multisets for `XGraph (2 ^ (n - 2)) 3`
   matching the Appendix tables (lines 1051–1110).

## Main declarations

- `Papers.arxiv_2609_25957.DoubleHVertex`, `doubleHGraph`, `doubleHGraph_def`,
  `doubleHGraph_adj`, `doubleHGraphInduceInlIso`, `doubleHGraphIso`, `nonempty_doubleHGraphIso`,
  `card_DoubleHVertex_sub_XVertex`, `card_XVertex_two_mul_sub`,
  `two_mul_card_edgeFinset_XGraph_two_mul_sub`, `card_edgeFinset_XGraph_two_mul_sub`,
  `card_edgeFinset_doubleHGraph_sub`, `vertical_family_properties`, `vertical_family_nonIso`.
- `Papers.arxiv_2609_25957.SuccRVertex`, `succRGraph`, `succRGraph_def`, `succRGraph_adj`,
  `succRGraphInduceInlIso`, `succRGraphIso`, `nonempty_succRGraphIso`,
  `card_SuccRVertex_sub_XVertex`, `card_XVertex_succ_r_sub`,
  `card_edgeFinset_XGraph_succ_r_sub`, `card_edgeFinset_succRGraph_sub`.
- `Papers.arxiv_2609_25957.doubleHSuccIsoSuccRDoubleH`, `recursion_commutes`,
  `recursive_example_invariants`, `recursive_example_arrows`, `scalable_family_grid`.
- `Papers.arxiv_2609_25957.appendix_r3_formula`, `appendix_table_r3_invariants`,
  `appendix_table_r3_spectra`.

## Source correspondence

`Integral_graph.tex`:
- Section 6.1, Procedure `\label{construction_procedure}`, Theorem, Remark (lines 855–908).
- Procedure `\label{proc:r-recursion}`, Theorem `\label{thm:r-recursion}` (lines 910–944).
- Two-directional recursive structure Remark (lines 946–970).
- Figure `\label{recursive_example}` (lines 1369–1698) and Figure `\label{all-scalable-family}`
  (lines 2203–2354).
- Appendix structural and spectral tables for `r = 3`, `3 ≤ n ≤ 8` (lines 1051–1110).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_25957

open SimpleGraph

/-! ### 1. Vertical Doubling Recursion (`h ↦ 2 * h`) -/

section VerticalRecursion

/-- Vertex type for the vertical doubling construction `\label{construction_procedure}`:
preserves `XVertex h r` (`V_0^{(h)} ∪ ⋃_{i=1}^r V_i^{(h)}`) on `Sum.inl` and adjoins
`B_0 ≅ Fin h` and `B_1, ..., B_r` (`r` copies of `Fin (h / 2) × Fin 2`) on `Sum.inr`. -/
abbrev DoubleHVertex (h r : ℕ) : Type :=
  XVertex h r ⊕ (Fin h ⊕ (Fin r × (Fin (h / 2) × Fin 2)))

/-- Graph `doubleHGraph h r` produced from `XGraph h r` by Procedure
`\label{construction_procedure}`: no edges inside `V_0' = V_0 ∪ B_0`, `perfectMatchingGraph (h/2)`
on each old `V_i` and new `B_i` with no edges between `V_i` and `B_i`, and complete joins
between distinct parts `V_i'` and `V_j'` (`0 ≤ i ≠ j ≤ r`). -/
def doubleHGraph (h r : ℕ) : SimpleGraph (DoubleHVertex h r) where
  Adj x y :=
    match x, y with
    | .inl u, .inl v => (XGraph h r).Adj u v
    | .inl (.inl _), .inr (.inl _) => False
    | .inl (.inl _), .inr (.inr _) => True
    | .inl (.inr _), .inr (.inl _) => True
    | .inl (.inr p), .inr (.inr q) => p.1 ≠ q.1
    | .inr (.inl _), .inl (.inl _) => False
    | .inr (.inl _), .inl (.inr _) => True
    | .inr (.inr _), .inl (.inl _) => True
    | .inr (.inr p), .inl (.inr q) => p.1 ≠ q.1
    | .inr (.inl _), .inr (.inl _) => False
    | .inr (.inl _), .inr (.inr _) => True
    | .inr (.inr _), .inr (.inl _) => True
    | .inr (.inr p), .inr (.inr q) =>
        (p.1 = q.1 ∧ p.2.1 = q.2.1 ∧ p.2.2 ≠ q.2.2) ∨ p.1 ≠ q.1
  symm := ⟨fun x y hxy ↦ by
    rcases x with ((u | p) | (b | p)) <;> rcases y with ((v | q) | (b' | q))
    · exact (XGraph h r).adj_symm hxy
    · exact (XGraph h r).adj_symm hxy
    · exact hxy
    · exact hxy
    · exact (XGraph h r).adj_symm hxy
    · exact (XGraph h r).adj_symm hxy
    · exact hxy
    · exact Ne.symm hxy
    · exact hxy
    · exact hxy
    · exact hxy
    · exact hxy
    · exact hxy
    · exact Ne.symm hxy
    · exact hxy
    · rcases hxy with ⟨h1, h2, h3⟩ | h1
      · exact Or.inl ⟨h1.symm, h2.symm, h3.symm⟩
      · exact Or.inr h1.symm⟩
  loopless := ⟨fun x hx ↦ by
    rcases x with ((u | p) | (b | p))
    · exact (XGraph h r).loopless.irrefl (.inl u) hx
    · exact (XGraph h r).loopless.irrefl (.inr p) hx
    · exact hx
    · rcases hx with ⟨_, _, hne⟩ | hne <;> exact hne rfl⟩

/-- Definitional expansion of `(doubleHGraph h r).Adj`. -/
theorem doubleHGraph_def (h r : ℕ) :
    (doubleHGraph h r).Adj = fun x y ↦
      match x, y with
      | .inl u, .inl v => (XGraph h r).Adj u v
      | .inl (.inl _), .inr (.inl _) => False
      | .inl (.inl _), .inr (.inr _) => True
      | .inl (.inr _), .inr (.inl _) => True
      | .inl (.inr p), .inr (.inr q) => p.1 ≠ q.1
      | .inr (.inl _), .inl (.inl _) => False
      | .inr (.inl _), .inl (.inr _) => True
      | .inr (.inr _), .inl (.inl _) => True
      | .inr (.inr p), .inl (.inr q) => p.1 ≠ q.1
      | .inr (.inl _), .inr (.inl _) => False
      | .inr (.inl _), .inr (.inr _) => True
      | .inr (.inr _), .inr (.inl _) => True
      | .inr (.inr p), .inr (.inr q) =>
          (p.1 = q.1 ∧ p.2.1 = q.2.1 ∧ p.2.2 ≠ q.2.2) ∨ p.1 ≠ q.1 :=
  rfl

/-- Explicit adjacency characterization for `doubleHGraph`. -/
@[simp, grind =]
theorem doubleHGraph_adj (h r : ℕ) (x y : DoubleHVertex h r) :
    (doubleHGraph h r).Adj x y ↔
      match x, y with
      | .inl u, .inl v => (XGraph h r).Adj u v
      | .inl (.inl _), .inr (.inl _) => False
      | .inl (.inl _), .inr (.inr _) => True
      | .inl (.inr _), .inr (.inl _) => True
      | .inl (.inr p), .inr (.inr q) => p.1 ≠ q.1
      | .inr (.inl _), .inl (.inl _) => False
      | .inr (.inl _), .inl (.inr _) => True
      | .inr (.inr _), .inl (.inl _) => True
      | .inr (.inr p), .inl (.inr q) => p.1 ≠ q.1
      | .inr (.inl _), .inr (.inl _) => False
      | .inr (.inl _), .inr (.inr _) => True
      | .inr (.inr _), .inr (.inl _) => True
      | .inr (.inr p), .inr (.inr q) =>
          (p.1 = q.1 ∧ p.2.1 = q.2.1 ∧ p.2.2 ≠ q.2.2) ∨ p.1 ≠ q.1 :=
  Iff.rfl

/-- Decidability of adjacency in `doubleHGraph`. -/
instance instDecidableRelDoubleHGraphAdj (h r : ℕ) : DecidableRel (doubleHGraph h r).Adj := by
  intro x y
  rcases x with ((u | p) | (b | p)) <;> rcases y with ((v | q) | (b' | q)) <;>
    simp only [doubleHGraph_adj] <;> infer_instance

/-- The induced subgraph of `doubleHGraph h r` on the original vertices `Set.range Sum.inl` is
isomorphic to `XGraph h r`. -/
def doubleHGraphInduceInlIso (h r : ℕ) :
    (doubleHGraph h r).induce (Set.range (Sum.inl : XVertex h r → DoubleHVertex h r)) ≃g
      XGraph h r where
  toFun x :=
    match hx : x.1 with
    | .inl u => u
    | .inr _ => False.elim (by obtain ⟨u, hu⟩ := x.2; rw [hx] at hu; cases hu)
  invFun u := ⟨.inl u, u, rfl⟩
  left_inv x := by
    rcases x with ⟨_, u, rfl⟩
    rfl
  right_inv _ := rfl
  map_rel_iff' {x y} := by
    rcases x with ⟨_, u, rfl⟩
    rcases y with ⟨_, v, rfl⟩
    simp [doubleHGraph_adj]

/-- Cardinality of `DoubleHVertex h r` equals `Fintype.card (XVertex h r) + (r + 1) * h` for
even `h`. -/
theorem card_DoubleHVertex_eq_add {h r : ℕ} (he : Even h) :
    Fintype.card (DoubleHVertex h r) = Fintype.card (XVertex h r) + (r + 1) * h := by
  obtain ⟨m, rfl⟩ := he
  have h2m : (m + m) / 2 = m := by omega
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, h2m]
  ring

/-- For even `h ≥ 2`, `DoubleHVertex h r` has `(r + 1) * (2 * h) - 1` vertices. -/
theorem card_DoubleHVertex {h r : ℕ} (hh : 2 ≤ h) (he : Even h) :
    Fintype.card (DoubleHVertex h r) = (r + 1) * (2 * h) - 1 := by
  rw [card_DoubleHVertex_eq_add he, card_XVertex hh he]
  have h1 : 1 ≤ (r + 1) * h := by nlinarith
  have hmul : (r + 1) * (2 * h) = 2 * ((r + 1) * h) := by ring
  omega

/-- Main vertical recursion theorem (lines 880–903): for even `h ≥ 2`, `doubleHGraph h r` is
isomorphic to `XGraph (2 * h) r`. -/
def doubleHGraphIso {h r : ℕ} (hh : 2 ≤ h) (he : Even h) :
    doubleHGraph h r ≃g XGraph (2 * h) r where
  toFun
    | .inl (.inl u) => .inl ⟨u.val, by omega⟩
    | .inr (.inl b) => .inl ⟨(h - 1) + b.val, by omega⟩
    | .inl (.inr (i, k, a)) => .inr (i, ⟨k.val, by omega⟩, a)
    | .inr (.inr (i, k, a)) =>
        .inr (i, ⟨h / 2 + k.val, by obtain ⟨m, rfl⟩ := he; omega⟩, a)
  invFun
    | .inl w =>
        if hw : w.val < h - 1 then .inl (.inl ⟨w.val, hw⟩)
        else .inr (.inl ⟨w.val - (h - 1), by omega⟩)
    | .inr (i, k, a) =>
        if hk : k.val < h / 2 then .inl (.inr (i, ⟨k.val, hk⟩, a))
        else .inr (.inr (i, ⟨k.val - h / 2, by obtain ⟨m, rfl⟩ := he; omega⟩, a))
  left_inv x := by
    rcases x with ((⟨u, hu⟩ | ⟨i, ⟨k, hk⟩, a⟩) | (⟨b, hb⟩ | ⟨i, ⟨k, hk⟩, a⟩))
    · simp [hu]
    · simp [hk]
    · have hnot : ¬ (h - 1 + b < h - 1) := by omega
      simp [hnot]
    · have hnot : ¬ (h / 2 + k < h / 2) := by omega
      simp [hnot]
  right_inv y := by
    rcases y with ⟨w, hw⟩ | ⟨i, ⟨k, hk⟩, a⟩
    · dsimp only
      split_ifs with hlt
      · exact congrArg Sum.inl (Fin.ext rfl)
      · exact congrArg Sum.inl (Fin.ext (by dsimp only; omega))
    · dsimp only
      split_ifs with hlt
      · rfl
      · exact congrArg Sum.inr (Prod.ext rfl (Prod.ext (Fin.ext (by dsimp only; omega)) rfl))
  map_rel_iff' {x y} := by
    have h2div : (2 * h) / 2 = h := by omega
    have hhalf : 2 * (h / 2) = h := by obtain ⟨m, rfl⟩ := he; omega
    rcases x with ((⟨u₁, hu₁⟩ | ⟨i₁, ⟨k₁, hk₁⟩, a₁⟩) | (⟨b₁, hb₁⟩ | ⟨i₁, ⟨k₁, hk₁⟩, a₁⟩)) <;>
      rcases y with ((⟨u₂, hu₂⟩ | ⟨i₂, ⟨k₂, hk₂⟩, a₂⟩) | (⟨b₂, hb₂⟩ | ⟨i₂, ⟨k₂, hk₂⟩, a₂⟩)) <;>
      simp only [Equiv.coe_fn_mk, XGraph_adj, doubleHGraph_adj, Fin.ext_iff] <;>
      omega

/-- Existence of the vertical recursion isomorphism `doubleHGraph h r ≃g XGraph (2 * h) r`. -/
theorem nonempty_doubleHGraphIso {h r : ℕ} (hh : 2 ≤ h) (he : Even h) :
    Nonempty (doubleHGraph h r ≃g XGraph (2 * h) r) :=
  ⟨doubleHGraphIso hh he⟩

/-- Remark (lines 906–908, vertices): `DoubleHVertex h r` adds `(r + 1) * h` vertices to
`XVertex h r`. -/
theorem card_DoubleHVertex_sub_XVertex {h r : ℕ} (he : Even h) :
    Fintype.card (DoubleHVertex h r) - Fintype.card (XVertex h r) = (r + 1) * h := by
  rw [card_DoubleHVertex_eq_add he]
  omega

/-- Remark (lines 906–908, vertices in `XVertex`): passing from `XGraph h r` to `XGraph (2 * h) r`
adds `(r + 1) * h` vertices. -/
theorem card_XVertex_two_mul_sub {h r : ℕ} (hh : 2 ≤ h) (he : Even h) :
    Fintype.card (XVertex (2 * h) r) - Fintype.card (XVertex h r) = (r + 1) * h := by
  rw [card_XVertex (by omega : 2 ≤ 2 * h) (he.mul_left 2), card_XVertex hh he]
  have h1 : 1 ≤ (r + 1) * h := by nlinarith
  have hmul : (r + 1) * (2 * h) = 2 * ((r + 1) * h) := by ring
  omega

/-- Remark (lines 906–908, doubled edge increment):
`2 * (|E(X_{2h, r})| - |E(X_{h, r})|) = r * h * (3 * (r + 1) * h - 1)`. -/
theorem two_mul_card_edgeFinset_XGraph_two_mul_sub {h r : ℕ} (hh : 2 ≤ h) (he : Even h)
    (hr : 1 ≤ r) :
    2 * ((XGraph (2 * h) r).edgeFinset.card - (XGraph h r).edgeFinset.card) =
      r * h * (3 * (r + 1) * h - 1) := by
  have h1 := two_mul_card_edgeFinset_XGraph hh he hr
  have h2 := two_mul_card_edgeFinset_XGraph (by omega : 2 ≤ 2 * h) (he.mul_left 2) hr
  have hle_two : 2 * (XGraph h r).edgeFinset.card ≤ 2 * (XGraph (2 * h) r).edgeFinset.card := by
    rw [h1, h2]
    have ha1 : 1 ≤ (r + 1) * h := by nlinarith
    have h2mul : (r + 1) * (2 * h) = 2 * ((r + 1) * h) := by ring
    have hmul : (r + 1) * h - 1 ≤ 2 * ((r + 1) * (2 * h) - 1) := by omega
    calc
      r * h * ((r + 1) * h - 1)
          ≤ r * h * (2 * ((r + 1) * (2 * h) - 1)) := Nat.mul_le_mul_left _ hmul
      _ = r * (2 * h) * ((r + 1) * (2 * h) - 1) := by ring
  have hle : (XGraph h r).edgeFinset.card ≤ (XGraph (2 * h) r).edgeFinset.card := by omega
  have hsub1 : 1 ≤ (r + 1) * h := by nlinarith
  have hsub2 : 1 ≤ (r + 1) * (2 * h) := by nlinarith
  have hsub3 : 1 ≤ 3 * (r + 1) * h := by nlinarith
  zify [hle, hsub1, hsub2, hsub3] at h1 h2 ⊢
  linarith [h1, h2]

/-- Remark (lines 906–908, edge increment): passing from `XGraph h r` to `XGraph (2 * h) r` adds
`r * h * (3 * (r + 1) * h - 1) / 2` edges. -/
theorem card_edgeFinset_XGraph_two_mul_sub {h r : ℕ} (hh : 2 ≤ h) (he : Even h) (hr : 1 ≤ r) :
    (XGraph (2 * h) r).edgeFinset.card - (XGraph h r).edgeFinset.card =
      r * h * (3 * (r + 1) * h - 1) / 2 := by
  have h := two_mul_card_edgeFinset_XGraph_two_mul_sub hh he hr
  omega

/-- Remark (lines 906–908, edge increment for `doubleHGraph`): `doubleHGraph h r` adds
`r * h * (3 * (r + 1) * h - 1) / 2` edges to `XGraph h r`. -/
theorem card_edgeFinset_doubleHGraph_sub {h r : ℕ} (hh : 2 ≤ h) (he : Even h) (hr : 1 ≤ r) :
    (doubleHGraph h r).edgeFinset.card - (XGraph h r).edgeFinset.card =
      r * h * (3 * (r + 1) * h - 1) / 2 := by
  rw [(doubleHGraphIso hh he).card_edgeFinset_eq]
  exact card_edgeFinset_XGraph_two_mul_sub hh he hr

/-- Remark (lines 906–908): for each `r ≥ 1`, iterating the vertical doubling yields an infinite
sequence `{X_{2,r}, X_{4,r}, ...}` of connected `(r * 2^(t+1))`-regular integral graphs. -/
theorem vertical_family_properties {r : ℕ} (hr : 1 ≤ r) (t : ℕ) :
    (XGraph (2 ^ (t + 1)) r).Connected ∧
      (XGraph (2 ^ (t + 1)) r).IsRegularOfDegree (r * 2 ^ (t + 1)) ∧
      IsIntegralGraph (XGraph (2 ^ (t + 1)) r) := by
  have hh : 2 ≤ 2 ^ (t + 1) := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (t + 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have he : Even (2 ^ (t + 1)) := by
    rw [pow_succ']
    exact even_two.mul_right _
  exact ⟨connected_XGraph hh he hr, isRegularOfDegree_XGraph he hr,
    isIntegralGraph_XGraph hh he hr⟩

/-- Distinct members `XGraph (2 ^ (t₁ + 1)) r` and `XGraph (2 ^ (t₂ + 1)) r` in the vertical
doubling sequence are pairwise non-isomorphic. -/
theorem vertical_family_nonIso (r : ℕ) {t₁ t₂ : ℕ} (hne : t₁ ≠ t₂) :
    IsEmpty (XGraph (2 ^ (t₁ + 1)) r ≃g XGraph (2 ^ (t₂ + 1)) r) := by
  refine ⟨fun e ↦ ?_⟩
  have h1 : 2 ≤ 2 ^ (t₁ + 1) := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (t₁ + 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have h2 : 2 ≤ 2 ^ (t₂ + 1) := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (t₂ + 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have he1 : Even (2 ^ (t₁ + 1)) := by rw [pow_succ']; exact even_two.mul_right _
  have he2 : Even (2 ^ (t₂ + 1)) := by rw [pow_succ']; exact even_two.mul_right _
  have hcard : Fintype.card (XVertex (2 ^ (t₁ + 1)) r) =
      Fintype.card (XVertex (2 ^ (t₂ + 1)) r) := Fintype.card_congr e.toEquiv
  rw [card_XVertex h1 he1, card_XVertex h2 he2] at hcard
  have ha : 1 ≤ (r + 1) * 2 ^ (t₁ + 1) := by nlinarith [h1]
  have hb : 1 ≤ (r + 1) * 2 ^ (t₂ + 1) := by nlinarith [h2]
  have hmul : (r + 1) * 2 ^ (t₁ + 1) = (r + 1) * 2 ^ (t₂ + 1) := by omega
  have hpow : 2 ^ (t₁ + 1) = 2 ^ (t₂ + 1) := Nat.mul_left_cancel (by omega : 0 < r + 1) hmul
  rcases lt_trichotomy t₁ t₂ with hlt | rfl | hlt
  · have hlt_pow : 2 ^ (t₁ + 1) < 2 ^ (t₂ + 1) := Nat.pow_lt_pow_right (by decide) (by omega)
    omega
  · exact hne rfl
  · have hlt_pow : 2 ^ (t₂ + 1) < 2 ^ (t₁ + 1) := Nat.pow_lt_pow_right (by decide) (by omega)
    omega

end VerticalRecursion

/-! ### 2. Horizontal Extension Recursion (`r ↦ r + 1`) -/

section HorizontalRecursion

/-- Vertex type for the horizontal extension construction `\label{proc:r-recursion}`:
preserves `XVertex h r` on `Sum.inl` and adjoins `h` new vertices `V_{r+1} = Fin (h / 2) × Fin 2`
on `Sum.inr`. -/
abbrev SuccRVertex (h r : ℕ) : Type :=
  XVertex h r ⊕ (Fin (h / 2) × Fin 2)

/-- Graph `succRGraph h r` produced from `XGraph h r` by Procedure `\label{proc:r-recursion}`:
complete join of `XGraph h r` with `perfectMatchingGraph (h / 2)`. -/
def succRGraph (h r : ℕ) : SimpleGraph (SuccRVertex h r) :=
  (XGraph h r).join (perfectMatchingGraph (h / 2))

/-- Definitional expansion of `succRGraph`. -/
theorem succRGraph_def (h r : ℕ) :
    succRGraph h r = (XGraph h r).join (perfectMatchingGraph (h / 2)) :=
  rfl

/-- Explicit adjacency characterization in `succRGraph h r`. -/
@[simp, grind =]
theorem succRGraph_adj (h r : ℕ) (x y : SuccRVertex h r) :
    (succRGraph h r).Adj x y ↔
      match x, y with
      | .inl u, .inl v => (XGraph h r).Adj u v
      | .inl _, .inr _ => True
      | .inr _, .inl _ => True
      | .inr p, .inr q => p.1 = q.1 ∧ p.2 ≠ q.2 := by
  rcases x with u | p <;> rcases y with v | q <;> simp [succRGraph_def]

/-- Decidability of adjacency in `succRGraph h r`. -/
instance instDecidableRelSuccRGraphAdj (h r : ℕ) : DecidableRel (succRGraph h r).Adj := by
  dsimp only [succRGraph]
  infer_instance

/-- The induced subgraph of `succRGraph h r` on the original vertices `Set.range Sum.inl` is
isomorphic to `XGraph h r`. -/
def succRGraphInduceInlIso (h r : ℕ) :
    (succRGraph h r).induce (Set.range (Sum.inl : XVertex h r → SuccRVertex h r)) ≃g
      XGraph h r where
  toFun x :=
    match hx : x.1 with
    | .inl u => u
    | .inr _ => False.elim (by obtain ⟨u, hu⟩ := x.2; rw [hx] at hu; cases hu)
  invFun u := ⟨.inl u, u, rfl⟩
  left_inv x := by
    rcases x with ⟨_, u, rfl⟩
    rfl
  right_inv _ := rfl
  map_rel_iff' {x y} := by
    rcases x with ⟨_, u, rfl⟩
    rcases y with ⟨_, v, rfl⟩
    simp [succRGraph_adj]

/-- Theorem `\label{thm:r-recursion}`: `succRGraph h r` is isomorphic to `XGraph h (r + 1)`. -/
def succRGraphIso (h r : ℕ) : succRGraph h r ≃g XGraph h (r + 1) where
  toFun
    | .inl (.inl u) => .inl u
    | .inl (.inr (i, p)) => .inr (i.castSucc, p)
    | .inr p => .inr (Fin.last r, p)
  invFun
    | .inl u => .inl (.inl u)
    | .inr (j, p) =>
        if hj : j.val < r then .inl (.inr (⟨j.val, hj⟩, p)) else .inr p
  left_inv x := by
    rcases x with (u | ⟨i, p⟩) | p
    · rfl
    · simp [i.isLt]
    · simp
  right_inv y := by
    rcases y with u | ⟨⟨j, hj⟩, p⟩
    · rfl
    · dsimp only
      split_ifs with hlt
      · rfl
      · exact congrArg Sum.inr (Prod.ext (Fin.ext (by simp [Fin.val_last]; omega)) rfl)
  map_rel_iff' {x y} := by
    rcases x with (u₁ | ⟨i₁, k₁, a₁⟩) | ⟨k₁, a₁⟩ <;>
      rcases y with (u₂ | ⟨i₂, k₂, a₂⟩) | ⟨k₂, a₂⟩ <;>
      simp only [Equiv.coe_fn_mk, XGraph_adj, succRGraph_adj, Fin.castSucc_inj, ne_eq]
    · exact iff_of_true (Or.inr (Fin.castSucc_ne_last i₁)) trivial
    · exact iff_of_true (Or.inr (Fin.castSucc_ne_last i₂).symm) trivial
    · simp only [true_and, not_true_eq_false, or_false]

/-- Existence of the horizontal recursion isomorphism `succRGraph h r ≃g XGraph h (r + 1)`. -/
theorem nonempty_succRGraphIso (h r : ℕ) :
    Nonempty (succRGraph h r ≃g XGraph h (r + 1)) :=
  ⟨succRGraphIso h r⟩

/-- Horizontal vertex increment: `SuccRVertex h r` adds `h` vertices to `XVertex h r` for
even `h`. -/
theorem card_SuccRVertex_sub_XVertex {h r : ℕ} (he : Even h) :
    Fintype.card (SuccRVertex h r) - Fintype.card (XVertex h r) = h := by
  obtain ⟨m, rfl⟩ := he
  have h2m : (m + m) / 2 = m := by omega
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, h2m]
  omega

/-- Horizontal vertex increment in `XVertex`: `XVertex h (r + 1)` has `h` more vertices than
`XVertex h r`. -/
theorem card_XVertex_succ_r_sub {h r : ℕ} (hh : 2 ≤ h) (he : Even h) :
    Fintype.card (XVertex h (r + 1)) - Fintype.card (XVertex h r) = h := by
  rw [card_XVertex hh he, card_XVertex hh he]
  have h1 : 1 ≤ (r + 1) * h := by nlinarith
  have h2 : (r + 1 + 1) * h = (r + 1) * h + h := by ring
  omega

/-- Horizontal edge increment: passing from `XGraph h r` to `XGraph h (r + 1)` adds
`h / 2 + h * ((r + 1) * h - 1)` edges. -/
theorem card_edgeFinset_XGraph_succ_r_sub {h r : ℕ} (hh : 2 ≤ h) (he : Even h) (hr : 1 ≤ r) :
    (XGraph h (r + 1)).edgeFinset.card - (XGraph h r).edgeFinset.card =
      h / 2 + h * ((r + 1) * h - 1) := by
  have h1 := two_mul_card_edgeFinset_XGraph hh he hr
  have h2 := two_mul_card_edgeFinset_XGraph hh he (by omega : 1 ≤ r + 1)
  have hle_two : 2 * (XGraph h r).edgeFinset.card ≤ 2 * (XGraph h (r + 1)).edgeFinset.card := by
    rw [h1, h2]
    have ha1 : (r + 1) * h - 1 ≤ (r + 1 + 1) * h - 1 := by
      have : (r + 1) * h ≤ (r + 1 + 1) * h := Nat.mul_le_mul_right h (by omega)
      omega
    have hr1 : r * h ≤ (r + 1) * h := Nat.mul_le_mul_right h (by omega)
    exact Nat.mul_le_mul hr1 ha1
  have hle : (XGraph h r).edgeFinset.card ≤ (XGraph h (r + 1)).edgeFinset.card := by omega
  have h2m : 2 * (h / 2) = h := by obtain ⟨m, rfl⟩ := he; omega
  have hsub1 : 1 ≤ (r + 1) * h := by nlinarith
  have hsub2 : 1 ≤ (r + 1 + 1) * h := by nlinarith
  have hdiff :
      2 * ((XGraph h (r + 1)).edgeFinset.card - (XGraph h r).edgeFinset.card) =
        2 * (h / 2 + h * ((r + 1) * h - 1)) := by
    zify [hle, hsub1, hsub2] at h1 h2 ⊢
    have h2mZ : 2 * ((h / 2 : ℕ) : ℤ) = (h : ℤ) := by exact_mod_cast h2m
    linarith [h1, h2, h2mZ]
  omega

/-- Horizontal edge increment for `succRGraph`: `succRGraph h r` adds
`h / 2 + h * ((r + 1) * h - 1)` edges to `XGraph h r`. -/
theorem card_edgeFinset_succRGraph_sub {h r : ℕ} (hh : 2 ≤ h) (he : Even h) (hr : 1 ≤ r) :
    (succRGraph h r).edgeFinset.card - (XGraph h r).edgeFinset.card =
      h / 2 + h * ((r + 1) * h - 1) := by
  rw [(succRGraphIso h r).card_edgeFinset_eq]
  exact card_edgeFinset_XGraph_succ_r_sub hh he hr

end HorizontalRecursion

/-! ### 3. Two-Directional Commutativity and Figure Witnesses -/

section CommutingSquareAndFigures

/-- Explicit isomorphism witnessing the commuting square of Remark (lines 946–970):
vertical doubling after horizontal extension is isomorphic to horizontal extension after
vertical doubling. -/
def doubleHSuccIsoSuccRDoubleH {h : ℕ} (hh : 2 ≤ h) (he : Even h) (r : ℕ) :
    doubleHGraph h (r + 1) ≃g succRGraph (2 * h) r :=
  (doubleHGraphIso hh he).trans (succRGraphIso (2 * h) r).symm

/-- Two-directional recursive commutativity (Remark lines 946–970): for even `h ≥ 2`,
`doubleHGraph h (r + 1)` and `succRGraph (2 * h) r` are isomorphic to each other and both are
isomorphic to `XGraph (2 * h) (r + 1)`. -/
theorem recursion_commutes {h : ℕ} (hh : 2 ≤ h) (he : Even h) (r : ℕ) :
    Nonempty (doubleHGraph h (r + 1) ≃g succRGraph (2 * h) r) ∧
      Nonempty (doubleHGraph h (r + 1) ≃g XGraph (2 * h) (r + 1)) ∧
      Nonempty (succRGraph (2 * h) r ≃g XGraph (2 * h) (r + 1)) :=
  ⟨⟨doubleHSuccIsoSuccRDoubleH hh he r⟩, ⟨doubleHGraphIso hh he⟩, ⟨succRGraphIso (2 * h) r⟩⟩

/-- Quantitative invariants of the four graphs in Figure `\label{recursive_example}`
(`(h, r) ∈ {(4, 1), (4, 2), (8, 1), (8, 2)}`): vertex counts `(7, 11, 15, 23)`, edge counts
`(14, 44, 60, 184)`, and regular degrees `(4, 8, 8, 16)`. -/
theorem recursive_example_invariants :
    (Fintype.card (XVertex 4 1) = 7 ∧ (XGraph 4 1).edgeFinset.card = 14 ∧
        (XGraph 4 1).IsRegularOfDegree 4) ∧
      (Fintype.card (XVertex 4 2) = 11 ∧ (XGraph 4 2).edgeFinset.card = 44 ∧
        (XGraph 4 2).IsRegularOfDegree 8) ∧
      (Fintype.card (XVertex 8 1) = 15 ∧ (XGraph 8 1).edgeFinset.card = 60 ∧
        (XGraph 8 1).IsRegularOfDegree 8) ∧
      (Fintype.card (XVertex 8 2) = 23 ∧ (XGraph 8 2).edgeFinset.card = 184 ∧
        (XGraph 8 2).IsRegularOfDegree 16) := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · rw [card_XVertex (by decide) (by decide)]
  · rw [card_edgeFinset_XGraph (by decide) (by decide) (by decide)]
  · simpa using isRegularOfDegree_XGraph (h := 4) (r := 1) (by decide) (by decide)
  · rw [card_XVertex (by decide) (by decide)]
  · rw [card_edgeFinset_XGraph (by decide) (by decide) (by decide)]
  · simpa using isRegularOfDegree_XGraph (h := 4) (r := 2) (by decide) (by decide)
  · rw [card_XVertex (by decide) (by decide)]
  · rw [card_edgeFinset_XGraph (by decide) (by decide) (by decide)]
  · simpa using isRegularOfDegree_XGraph (h := 8) (r := 1) (by decide) (by decide)
  · rw [card_XVertex (by decide) (by decide)]
  · rw [card_edgeFinset_XGraph (by decide) (by decide) (by decide)]
  · simpa using isRegularOfDegree_XGraph (h := 8) (r := 2) (by decide) (by decide)

/-- The four connecting recursion arrows (and commuting square diagonal) of Figure
`\label{recursive_example}`: `r : 1 ↦ 2` and `h : 4 ↦ 8`. -/
theorem recursive_example_arrows :
    Nonempty (succRGraph 4 1 ≃g XGraph 4 2) ∧
      Nonempty (doubleHGraph 4 1 ≃g XGraph 8 1) ∧
      Nonempty (doubleHGraph 4 2 ≃g XGraph 8 2) ∧
      Nonempty (succRGraph 8 1 ≃g XGraph 8 2) ∧
      Nonempty (doubleHGraph 4 2 ≃g succRGraph 8 1) :=
  ⟨⟨succRGraphIso 4 1⟩, ⟨doubleHGraphIso (by decide) (by decide)⟩,
    ⟨doubleHGraphIso (by decide) (by decide)⟩, ⟨succRGraphIso 8 1⟩,
    ⟨doubleHSuccIsoSuccRDoubleH (by decide) (by decide) 1⟩⟩

/-- Scalable family grid summary (Figure `\label{all-scalable-family}`, lines 2203–2354):
for all `h ∈ {2, 4, 8, 16}` and `r ∈ {1, 2, 3, 4}`, `XGraph h r` has `(r + 1) * h - 1` vertices,
`r * h * ((r + 1) * h - 1) / 2` edges, is connected, `(r * h)`-regular, integral, and has
independence number `h - 1`. -/
theorem scalable_family_grid {h r : ℕ}
    (hh : h ∈ ({2, 4, 8, 16} : Finset ℕ)) (hr : r ∈ ({1, 2, 3, 4} : Finset ℕ)) :
    Fintype.card (XVertex h r) = (r + 1) * h - 1 ∧
      (XGraph h r).edgeFinset.card = r * h * ((r + 1) * h - 1) / 2 ∧
      (XGraph h r).Connected ∧
      (XGraph h r).IsRegularOfDegree (r * h) ∧
      IsIntegralGraph (XGraph h r) ∧
      (XGraph h r).indepNum = h - 1 := by
  have hh2 : 2 ≤ h := by
    fin_cases hh <;> decide
  have he : Even h := by
    fin_cases hh <;> decide
  have hr1 : 1 ≤ r := by
    fin_cases hr <;> decide
  exact ⟨card_XVertex hh2 he, card_edgeFinset_XGraph hh2 he hr1,
    connected_XGraph hh2 he hr1, isRegularOfDegree_XGraph he hr1,
    isIntegralGraph_XGraph hh2 he hr1, xGraph_indepNum_eq hh2 he⟩

end CommutingSquareAndFigures

/-! ### 4. Appendix Graph-Theoretic and Spectral Tables (`r = 3`, `n = 3..8`) -/

section AppendixTables

/-- Closed-form invariants for the Appendix column `r = 3`, `n ≥ 3`, and `h = 2 ^ (n - 2)`:
`|V(X_{h,3})| = 2^n - 1`, `|E(X_{h,3})| = 3 * 2^(n-2) * (2^n - 1) / 2`, and
`α(X_{h,3}) = 2^(n-2) - 1`. -/
theorem appendix_r3_formula {n : ℕ} (hn : 3 ≤ n) :
    Fintype.card (XVertex (2 ^ (n - 2)) 3) = 2 ^ n - 1 ∧
      (XGraph (2 ^ (n - 2)) 3).edgeFinset.card = 3 * 2 ^ (n - 2) * (2 ^ n - 1) / 2 ∧
      (XGraph (2 ^ (n - 2)) 3).indepNum = 2 ^ (n - 2) - 1 := by
  have hh : 2 ≤ 2 ^ (n - 2) := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (n - 2) := Nat.pow_le_pow_right (by decide) (by omega)
  have he : Even (2 ^ (n - 2)) := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ n - 2)
    rw [hk, pow_succ']
    exact even_two.mul_right _
  have hmul4 : (3 + 1) * 2 ^ (n - 2) = 2 ^ n := by
    calc (3 + 1) * 2 ^ (n - 2) = 2 ^ 2 * 2 ^ (n - 2) := by norm_num
      _ = 2 ^ (2 + (n - 2)) := (pow_add 2 2 (n - 2)).symm
      _ = 2 ^ n := by rw [Nat.add_sub_of_le (by omega)]
  refine ⟨?_, ?_, ?_⟩
  · rw [card_XVertex hh he, hmul4]
  · rw [card_edgeFinset_XGraph hh he (by decide), hmul4]
  · exact xGraph_indepNum_eq hh he

/-- First Appendix table (lines 1051–1073) for `r = 3` and `n = 3..8`
(`h = 2^(n-2) ∈ {2, 4, 8, 16, 32, 64}`): exact vertex counts `(7, 15, 31, 63, 127, 255)`,
edge counts `(21, 90, 372, 1512, 6096, 24480)`, and independence numbers `(1, 3, 7, 15, 31, 63)`.
-/
theorem appendix_table_r3_invariants :
    (Fintype.card (XVertex 2 3) = 7 ∧ (XGraph 2 3).edgeFinset.card = 21 ∧
        (XGraph 2 3).indepNum = 1) ∧
      (Fintype.card (XVertex 4 3) = 15 ∧ (XGraph 4 3).edgeFinset.card = 90 ∧
        (XGraph 4 3).indepNum = 3) ∧
      (Fintype.card (XVertex 8 3) = 31 ∧ (XGraph 8 3).edgeFinset.card = 372 ∧
        (XGraph 8 3).indepNum = 7) ∧
      (Fintype.card (XVertex 16 3) = 63 ∧ (XGraph 16 3).edgeFinset.card = 1512 ∧
        (XGraph 16 3).indepNum = 15) ∧
      (Fintype.card (XVertex 32 3) = 127 ∧ (XGraph 32 3).edgeFinset.card = 6096 ∧
        (XGraph 32 3).indepNum = 31) ∧
      (Fintype.card (XVertex 64 3) = 255 ∧ (XGraph 64 3).edgeFinset.card = 24480 ∧
        (XGraph 64 3).indepNum = 63) := by
  have row (h : ℕ) (hh : 2 ≤ h) (he : Even h) :
      Fintype.card (XVertex h 3) = (3 + 1) * h - 1 ∧
        (XGraph h 3).edgeFinset.card = 3 * h * ((3 + 1) * h - 1) / 2 ∧
        (XGraph h 3).indepNum = h - 1 :=
    ⟨card_XVertex hh he, card_edgeFinset_XGraph hh he (by decide), xGraph_indepNum_eq hh he⟩
  refine ⟨row 2 (by decide) (by decide), row 4 (by decide) (by decide),
    row 8 (by decide) (by decide), row 16 (by decide) (by decide),
    row 32 (by decide) (by decide), row 64 (by decide) (by decide)⟩

private lemma xGraph_r3_spec_eval {h : ℕ} (hh : 2 ≤ h) (he : Even h)
    {a : ℕ} {bval : ℝ} {c d e : ℕ}
    (ha : 3 * h = a) (hb : 1 - (h : ℝ) = bval)
    (hc : 3 * (h / 2 - 1) = c) (hd : h - 2 = d) (he_eq : 3 * h / 2 = e) :
    (XGraph h 3).spectrumMultiset =
      {(a : ℝ)} + Multiset.replicate 3 bval + Multiset.replicate c (1 : ℝ) +
        Multiset.replicate d (0 : ℝ) + Multiset.replicate e (-1 : ℝ) := by
  rw [xGraph_spectrumMultiset hh he (by decide), he_eq, ha, hb, hc, hd]

/-- Second Appendix table (lines 1084–1107): exact adjacency spectrum multisets of
`XGraph h 3` for `h ∈ {2, 4, 8, 16, 32, 64}`. -/
theorem appendix_table_r3_spectra :
    (XGraph 2 3).spectrumMultiset =
        {(6 : ℝ)} + Multiset.replicate 6 (-1 : ℝ) ∧
      (XGraph 4 3).spectrumMultiset =
        {(12 : ℝ)} + Multiset.replicate 3 (-3 : ℝ) + Multiset.replicate 3 (1 : ℝ) +
          Multiset.replicate 2 (0 : ℝ) + Multiset.replicate 6 (-1 : ℝ) ∧
      (XGraph 8 3).spectrumMultiset =
        {(24 : ℝ)} + Multiset.replicate 3 (-7 : ℝ) + Multiset.replicate 9 (1 : ℝ) +
          Multiset.replicate 6 (0 : ℝ) + Multiset.replicate 12 (-1 : ℝ) ∧
      (XGraph 16 3).spectrumMultiset =
        {(48 : ℝ)} + Multiset.replicate 3 (-15 : ℝ) + Multiset.replicate 21 (1 : ℝ) +
          Multiset.replicate 14 (0 : ℝ) + Multiset.replicate 24 (-1 : ℝ) ∧
      (XGraph 32 3).spectrumMultiset =
        {(96 : ℝ)} + Multiset.replicate 3 (-31 : ℝ) + Multiset.replicate 45 (1 : ℝ) +
          Multiset.replicate 30 (0 : ℝ) + Multiset.replicate 48 (-1 : ℝ) ∧
      (XGraph 64 3).spectrumMultiset =
        {(192 : ℝ)} + Multiset.replicate 3 (-63 : ℝ) + Multiset.replicate 93 (1 : ℝ) +
          Multiset.replicate 62 (0 : ℝ) + Multiset.replicate 96 (-1 : ℝ) := by
  refine ⟨?_,
    xGraph_r3_spec_eval (by decide) (by decide) rfl (by norm_num) rfl rfl rfl,
    xGraph_r3_spec_eval (by decide) (by decide) rfl (by norm_num) rfl rfl rfl,
    xGraph_r3_spec_eval (by decide) (by decide) rfl (by norm_num) rfl rfl rfl,
    xGraph_r3_spec_eval (by decide) (by decide) rfl (by norm_num) rfl rfl rfl,
    xGraph_r3_spec_eval (by decide) (by decide) rfl (by norm_num) rfl rfl rfl⟩
  rw [xGraph_two_spectrumMultiset 3]
  norm_num

end AppendixTables

end Papers.arxiv_2609_25957
