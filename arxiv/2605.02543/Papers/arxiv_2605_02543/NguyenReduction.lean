module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Achintya Raya Polavarapu, "Proof of Thomassen's Conjecture on Highly connected subgraphs with
large chromatic number", arXiv:2605.02543 (v1), https://arxiv.org/abs/2605.02543v1. Original paper
copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2605_02543/README.md. -/

public import Papers.arxiv_2605_02543.Connectivity
public import Papers.arxiv_2605_02543.Lemma45

import Mathlib.Data.Finset.Max

/-!
# Nguyen's Residual Reduction Package

This module proves Nguyen's reduction machinery (Lemma `\ref{lem:nguyen-reduction-package}`
of Section 4 in `main.tex`) directly and unconditionally from
`Template`, `Connectivity`, and `Lemma45` using only standard Lean axioms. Claims 4.8 and 4.10
are proved in `ResidualClaims`.

## Main declarations

- `Papers.arxiv_2605_02543.ResidualReduction`,
  `Papers.arxiv_2605_02543.ResidualReduction.mem_c3UsedOutside_iff`,
  `Papers.arxiv_2605_02543.ResidualReduction.c3_X_diff_Y_image_card_le`: structure bundling
  the outputs `q_i, t_i, P'_i, X_i, P_{ij}, c_1, x_i, I_0, I_1, I_2, I, c_2, Y_i, c_3, y_i, L_i,`
  and `s_1` of Lemma 4.5 and the greedy reduction of Nguyen (2024) on a minimal
  `(C, k)`-inextensible graph with a good template and a fixed proper `χ`-coloring (vertex
  partition into `χ` stable sets), including partwise minimality of `Y_i`, `≤ t_i` colors on
  `X_i \ Y_i`, and exact characterization of `c₃(S³ \ S_i)`.
- `Papers.arxiv_2605_02543.exists_residualReduction`,
  `Papers.arxiv_2605_02543.exists_residualReduction_complete_fin4`: unconditional proof of Lemma
  `\ref{lem:nguyen-reduction-package}` via sequential prefix application of `nguyen_lemma45_single`,
  greedy selection of `I₂`, and iterative light-piece extension to `c₃`, plus concrete `K₄`
  instantiation.

## Source correspondence

- `main.tex`:
  - Section 4, Lemma `\ref{lem:nguyen-reduction-package}`: `ResidualReduction`,
    `ResidualReduction.mem_c3UsedOutside_iff`,
    `ResidualReduction.c3_X_diff_Y_image_card_le`, `exists_residualReduction`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2605_02543

section ReductionPackage

/-- The full output of Nguyen's residual reduction for a graph `H` with a good `k`-template `T`
and a partition `V(H) = S_1 ∪ ... ∪ S_χ` into `χ` stable sets. -/
structure ResidualReduction {V : Type*} (H : SimpleGraph V) (C : Type*) [Fintype C]
    [DecidableEq V] [DecidableEq C] (k : ℕ) (T : Template H C) (χ : ℕ) (S : Fin χ → Finset V) where
  /-- The color classes `S_i` are pairwise disjoint. -/
  S_disj : Pairwise fun i j ↦ Disjoint (S i) (S j)
  /-- The color classes `S_i` cover `V(H)`. -/
  S_cov : ∀ v : V, ∃ i, v ∈ S i
  /-- Each color class `S_i` is an independent (stable) set in `H`. -/
  S_ind : ∀ i, H.IsIndepSet (S i : Set V)
  /-- `P_i = S_i \ T.S`. -/
  P : Fin χ → Finset V
  /-- `P_i` definition. -/
  P_eq : ∀ i, P i = S i \ T.S
  /-- `p_i = ⌊w(P_i) / k⌋`. -/
  pVal : Fin χ → ℕ
  /-- `p_i` definition. -/
  pVal_eq : ∀ i, pVal i = T.forbiddenWeight (P i) / k
  /-- `p = ∑_i p_i`. -/
  p : ℕ
  /-- `p` definition. -/
  p_eq : p = ∑ i, pVal i
  /-- `t = 2k - |T.S|`. -/
  t : ℕ
  /-- `t` definition. -/
  t_eq : t = 2 * k - T.S.card
  /-- `t' = t - p`. -/
  t' : ℕ
  /-- `t'` definition. -/
  t'_eq : t' = t - p
  /-- `t' ≥ 1`. -/
  t'_pos : 1 ≤ t'
  /-- `|T.S| + p + t' = 2k`. -/
  S_add_p_add_t' : T.S.card + p + t' = 2 * k
  /-- Parameter `q_i` (`0 ≤ q_i ≤ p_i`). -/
  qVal : Fin χ → ℕ
  /-- Parameter `t_i` (`p_i = q_i + t_i`). -/
  tVal : Fin χ → ℕ
  /-- `q_i + t_i = p_i`. -/
  q_add_t : ∀ i, qVal i + tVal i = pVal i
  /-- Colored subset `P'_i ⊆ P_i`. -/
  P' : Fin χ → Finset V
  /-- `P'_i ⊆ P_i`. -/
  P'_sub : ∀ i, P' i ⊆ P i
  /-- Residual subset `X_i = P_i \ P'_i`. -/
  X : Fin χ → Finset V
  /-- `X_i = P_i \ P'_i`. -/
  X_eq : ∀ i, X i = P i \ P' i
  /-- Partition of `X_i` into `t_i + 1` light stable pieces `P_{ij}`. -/
  parts : ∀ i : Fin χ, Fin (tVal i + 1) → Finset V
  /-- Parts of `X_i` are pairwise disjoint. -/
  parts_disjoint : ∀ i, Pairwise (fun j₁ j₂ ↦ Disjoint (parts i j₁) (parts i j₂))
  /-- Every vertex of `X_i` lies in some part `P_{ij}`. -/
  parts_cover : ∀ i, ∀ v ∈ X i, ∃ j, v ∈ parts i j
  /-- Each part `P_{ij}` is a subset of `X_i`. -/
  parts_sub : ∀ i j, parts i j ⊆ X i
  /-- Lightness: `w(P_{ij}) < k`. -/
  parts_light : ∀ i j, T.forbiddenWeight (parts i j) < k
  /-- Intermediate domain `S¹ = T.S ∪ ⋃_i P'_i`. -/
  S1 : Finset V
  /-- `S¹` definition. -/
  S1_eq : S1 = T.S ∪ Finset.univ.biUnion P'
  /-- Proper respecting `C`-coloring `c₁` of `H[S¹]`. -/
  c1 : (H.induce (S1 : Set V)).Coloring C
  /-- `c₁` agrees with `T.c` on `T.S`. -/
  c1_S : ∀ v (hv : v ∈ T.S) (hv1 : v ∈ S1), c1 ⟨v, hv1⟩ = T.c ⟨v, hv⟩
  /-- `c₁` avoids `T.F` outside `T.S`. -/
  c1_avoids : ∀ v (hv1 : v ∈ S1), v ∉ T.S → c1 ⟨v, hv1⟩ ∉ T.F v
  /-- Colors used by `c₁` on `P'_i`. -/
  usedP' : Fin χ → Finset C
  /-- At most `q_i` colors used on `P'_i`. -/
  usedP'_card : ∀ i, (usedP' i).card ≤ qVal i
  /-- Every vertex of `P'_i` receives a color in `usedP' i`. -/
  c1_P'_mem : ∀ i, ∀ v ∈ P' i, ∀ hv1 : v ∈ S1, c1 ⟨v, hv1⟩ ∈ usedP' i
  /-- Excess weight `x_i = w(X_i) - t_i k`. -/
  x : Fin χ → ℕ
  /-- `w(X_i) = x_i + t_i k`. -/
  x_spec : ∀ i, T.forbiddenWeight (X i) = x i + tVal i * k
  /-- `x_i < k`. -/
  x_lt : ∀ i, x i < k
  /-- Global cost bound `∑ x_i < k * t'`. -/
  sum_x_lt : ∑ i : Fin χ, x i < k * t'
  /-- `I₀ = {i : t_i = 0}`. -/
  I0 : Finset (Fin χ)
  /-- `I₀` specification. -/
  I0_eq : I0 = Finset.univ.filter (fun i ↦ tVal i = 0)
  /-- Greedily selected index set `I₂ ⊆ [χ] \ I₀`. -/
  I2 : Finset (Fin χ)
  /-- `I₂` is disjoint from `I₀`. -/
  I2_disj : Disjoint I2 I0
  /-- `I₁ = [χ] \ (I₀ ∪ I₂)`. -/
  I1 : Finset (Fin χ)
  /-- `I₁` specification. -/
  I1_eq : I1 = Finset.univ \ (I0 ∪ I2)
  /-- `I = I₀ ∪ I₁`. -/
  I : Finset (Fin χ)
  /-- `I` specification. -/
  I_eq : I = I0 ∪ I1
  /-- Intermediate domain `S² = S¹ ∪ ⋃_{i ∈ I₂} X_i`. -/
  S2 : Finset V
  /-- `S²` specification. -/
  S2_eq : S2 = S1 ∪ I2.biUnion X
  /-- Proper respecting `C`-coloring `c₂` of `H[S²]` extending `c₁`. -/
  c2 : (H.induce (S2 : Set V)).Coloring C
  /-- `c₂` extends `c₁`. -/
  c2_ext : ∀ v (hv1 : v ∈ S1) (hv2 : v ∈ S2), c2 ⟨v, hv2⟩ = c1 ⟨v, hv1⟩
  /-- `c₂` avoids `T.F` outside `T.S`. -/
  c2_avoids : ∀ v (hv2 : v ∈ S2), v ∉ T.S → c2 ⟨v, hv2⟩ ∉ T.F v
  /-- Colors used by `c₂` on `⋃_{i ∈ I₂} X_i`. -/
  used2 : Finset C
  /-- `|used₂| ≤ ∑_{i ∈ I₂} t_i`. -/
  used2_card : used2.card ≤ ∑ i ∈ I2, tVal i
  /-- Every vertex in `⋃_{i ∈ I₂} X_i` has color in `used₂`. -/
  c2_X_mem : ∀ i ∈ I2, ∀ v ∈ X i, ∀ hv2 : v ∈ S2, c2 ⟨v, hv2⟩ ∈ used2
  /-- Greedy maximality of `I₂`: for `i ∈ I₁`, `X_i` cannot be colored using `≤ t_i` colors from
  `C \ c₂(S² \ S_i)` avoiding `T.F`. -/
  I2_greedy : ∀ i ∈ I1, ∀ (D : Finset C) (f : V → C), D.card ≤ tVal i →
    (∀ v ∈ X i, f v ∈ D ∧ f v ∉ T.F v ∧
      ∀ w (hw2 : w ∈ S2), w ∉ S i → f v ≠ c2 ⟨w, hw2⟩) → False
  /-- Minimum-weight residual piece `Y_i` for `i ∈ Fin χ`. -/
  Y : Fin χ → Finset V
  /-- For `i ∈ I₁`, `Y_i` is a minimum-weight part among `parts i j` (and hence satisfies
  `(t_i + 1) * w(Y_i) ≤ w(X_i)`). -/
  Y_min_I1 : ∀ i ∈ I1, ∃ j₀ : Fin (tVal i + 1), Y i = parts i j₀ ∧
    (∀ j : Fin (tVal i + 1), T.forbiddenWeight (Y i) ≤ T.forbiddenWeight (parts i j)) ∧
    (tVal i + 1) * T.forbiddenWeight (Y i) ≤ T.forbiddenWeight (X i)
  /-- For `i ∈ I₀`, `Y_i = X_i`. -/
  Y_I0 : ∀ i ∈ I0, Y i = X i
  /-- Each `Y_i` is a subset of `S_i \ T.S`. -/
  Y_sub_P : ∀ i, Y i ⊆ P i
  /-- Weight `y_i = w(Y_i)`. -/
  y : Fin χ → ℕ
  /-- `y_i` specification. -/
  y_eq : ∀ i, y i = T.forbiddenWeight (Y i)
  /-- Lightness `y_i < k` for `i ∈ I`. -/
  y_lt : ∀ i ∈ I, y i < k
  /-- For `i ∈ I₀`, `x_i = y_i`. -/
  x_eq_y_I0 : ∀ i ∈ I0, x i = y i
  /-- Final partial domain `S³ = S² ∪ ⋃_{i ∈ I₁} (X_i \ Y_i)`. -/
  S3 : Finset V
  /-- `S³` specification. -/
  S3_eq : S3 = S2 ∪ I1.biUnion (fun i ↦ X i \ Y i)
  /-- Proper respecting `C`-coloring `c₃` of `H[S³]` extending `c₂`. -/
  c3 : (H.induce (S3 : Set V)).Coloring C
  /-- `c₃` extends `c₂`. -/
  c3_ext : ∀ v (hv2 : v ∈ S2) (hv3 : v ∈ S3), c3 ⟨v, hv3⟩ = c2 ⟨v, hv2⟩
  /-- `c₃` agrees with `T.c` on `T.S`. -/
  c3_S : ∀ v (hv : v ∈ T.S) (hv3 : v ∈ S3), c3 ⟨v, hv3⟩ = T.c ⟨v, hv⟩
  /-- `c₃` avoids `T.F` outside `T.S`. -/
  c3_avoids : ∀ v (hv3 : v ∈ S3), v ∉ T.S → c3 ⟨v, hv3⟩ ∉ T.F v
  /-- Uncolored vertices are precisely `⋃_{i ∈ I} Y_i`. -/
  S3_compl : ∀ v : V, v ∉ S3 ↔ ∃ i ∈ I, v ∈ Y i
  /-- Colors used by `c₃` on `X_i \ Y_i` for `i ∈ I₁`. -/
  used3 : Fin χ → Finset C
  /-- At most `t_i` colors are used by `c₃` on `X_i \ Y_i` for `i ∈ I₁`. -/
  used3_card : ∀ i ∈ I1, (used3 i).card ≤ tVal i
  /-- Every vertex of `X_i \ Y_i` (`i ∈ I₁`) receives a color in `used3 i`. -/
  c3_X_diff_Y_mem : ∀ i ∈ I1, ∀ v ∈ X i \ Y i, ∀ hv3 : v ∈ S3, c3 ⟨v, hv3⟩ ∈ used3 i
  /-- Colors used by `c₃` on `S³ \ S_i`. -/
  c3UsedOutside : Fin χ → Finset C
  /-- Exact containment of colors used by `c₃` on `S³ \ S_i`. -/
  c3UsedOutside_mem : ∀ i, ∀ w (hw3 : w ∈ S3), w ∉ S i → c3 ⟨w, hw3⟩ ∈ c3UsedOutside i
  /-- Every color in `c3UsedOutside i` is used by `c₃` on some vertex of `S³ \ S_i`. -/
  c3UsedOutside_sub : ∀ i, ∀ c ∈ c3UsedOutside i,
    ∃ w, ∃ hw3 : w ∈ S3, w ∉ S i ∧ c3 ⟨w, hw3⟩ = c
  /-- Nguyen's upper bound `|c₃(S³ \ S_i)| ≤ 2k - t' - |S ∩ S_i| - p_i` for `i ∈ I`. -/
  c3UsedOutside_card : ∀ i ∈ I,
    (c3UsedOutside i).card ≤ 2 * k - t' - (T.S ∩ S i).card - pVal i
  /-- Residual available color list `L_i = C \ (c₃(S³ \ S_i) ∪ ⋃_{v ∈ Y_i} F(v))`. -/
  L : Fin χ → Finset C
  /-- `L_i` specification. -/
  L_eq : ∀ i, L i = Finset.univ \ (c3UsedOutside i ∪ (Y i).biUnion T.F)
  /-- `s₁ = ∑_{i ∈ I₁} t_i`. -/
  s1 : ℕ
  /-- `s₁` specification. -/
  s1_eq : s1 = ∑ i ∈ I1, tVal i

/-- Exact characterization of `R.c3UsedOutside i` as the image `c₃(S³ \ S_i)`. -/
theorem ResidualReduction.mem_c3UsedOutside_iff {V C : Type*} [Fintype C]
    [DecidableEq V] [DecidableEq C] {H : SimpleGraph V} {k : ℕ}
    {T : Template H C} {χ : ℕ} {S : Fin χ → Finset V}
    (R : ResidualReduction H C k T χ S) (i : Fin χ) (c : C) :
    c ∈ R.c3UsedOutside i ↔ ∃ w, ∃ hw3 : w ∈ R.S3, w ∉ S i ∧ R.c3 ⟨w, hw3⟩ = c :=
  ⟨fun hc ↦ R.c3UsedOutside_sub i c hc,
    fun ⟨w, hw3, hwSi, heq⟩ ↦ heq ▸ R.c3UsedOutside_mem i w hw3 hwSi⟩

/-- On `X_i \ Y_i` (`i ∈ I₁`), `c₃` uses at most `t_i` distinct colors. -/
theorem ResidualReduction.c3_X_diff_Y_image_card_le {V C : Type*} [Fintype C]
    [DecidableEq V] [DecidableEq C] {H : SimpleGraph V} {k : ℕ}
    {T : Template H C} {χ : ℕ} {S : Fin χ → Finset V}
    (R : ResidualReduction H C k T χ S) {i : Fin χ} (hi1 : i ∈ R.I1) :
    ((R.X i \ R.Y i).attach.image (fun v ↦ R.c3 ⟨v.1,
      R.S3_eq ▸ Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨i, hi1, v.2⟩)⟩)).card ≤ R.tVal i := by
  refine (Finset.card_le_card ?_).trans (R.used3_card i hi1)
  intro c hc
  rcases Finset.mem_image.mp hc with ⟨v, -, rfl⟩
  exact R.c3_X_diff_Y_mem i hi1 v.1 v.2 _

private lemma exists_prefix_lemma45 {V C : Type*} [Fintype V]
    [DecidableEq V] {H : SimpleGraph V} {k : ℕ} (hk : 1 ≤ k)
    (T : Template H C) (hT : T.IsGood k) (χ : ℕ) (P : Fin χ → Finset V)
    (hP_disj_S : ∀ i, Disjoint (P i) T.S) (C' : Finset C)
    (hC'_ge : k + (∑ i : Fin χ, T.forbiddenWeight (P i) / k) ≤ C'.card) :
    ∀ n : ℕ, n ≤ χ →
      ∃ (qVal tVal : Fin χ → ℕ) (P' X : Fin χ → Finset V)
        (parts : ∀ i : Fin χ, Fin (tVal i + 1) → Finset V)
        (colP' : Fin χ → V → C) (usedP' : Fin χ → Finset C),
        ∀ i : Fin χ, i.1 < n →
          qVal i + tVal i = T.forbiddenWeight (P i) / k ∧
          P' i ⊆ P i ∧ X i = P i \ P' i ∧
          Pairwise (fun j₁ j₂ ↦ Disjoint (parts i j₁) (parts i j₂)) ∧
          (∀ v ∈ X i, ∃ j, v ∈ parts i j) ∧
          (∀ j, parts i j ⊆ X i) ∧
          (∀ j, T.forbiddenWeight (parts i j) < k) ∧
          usedP' i ⊆ C' ∧
          (usedP' i).card ≤ qVal i ∧
          (∀ v ∈ P' i, colP' i v ∈ usedP' i ∧ colP' i v ∉ T.F v) ∧
          (∀ j : Fin χ, j.1 < n → j ≠ i → Disjoint (usedP' j) (usedP' i)) ∧
          qVal i * k ≤ T.forbiddenWeight (P' i) ∧
          tVal i * k ≤ T.forbiddenWeight (X i) := by
  classical
  intro n
  induction n with
  | zero =>
    intro _
    have hC_ne : Nonempty C := by
      have hpos : 0 < C'.card :=
        lt_of_lt_of_le hk (hC'_ge.trans' (Nat.le_add_right _ _))
      obtain ⟨c, _⟩ := Finset.card_pos.mp hpos
      exact ⟨c⟩
    refine ⟨fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ ∅, fun _ ↦ ∅, fun _ _ ↦ ∅,
      fun _ _ ↦ Classical.arbitrary C, fun _ ↦ ∅, fun i hi ↦ absurd hi (Nat.not_lt_zero _)⟩
  | succ n ih =>
    intro hn_le
    obtain ⟨qVal, tVal, P', X, parts, colP', usedP', hpref⟩ :=
      ih (Nat.le_of_succ_le hn_le)
    let i₀ : Fin χ := ⟨n, hn_le⟩
    let prevIdx : Finset (Fin χ) := Finset.univ.filter (fun j : Fin χ ↦ j.1 < n)
    let usedPrev : Finset C := prevIdx.biUnion usedP'
    let pVal : Fin χ → ℕ := fun i ↦ T.forbiddenWeight (P i) / k
    have husedPrev_sub : usedPrev ⊆ C' := by
      intro c hc
      rcases Finset.mem_biUnion.mp hc with ⟨j, hj, hcj⟩
      exact (hpref j (Finset.mem_filter.mp hj).2).2.2.2.2.2.2.2.1 hcj
    have husedPrev_card : usedPrev.card ≤ ∑ j ∈ prevIdx, pVal j := by
      calc
        usedPrev.card ≤ ∑ j ∈ prevIdx, (usedP' j).card := Finset.card_biUnion_le
        _ ≤ ∑ j ∈ prevIdx, qVal j := Finset.sum_le_sum fun j hj ↦
              (hpref j (Finset.mem_filter.mp hj).2).2.2.2.2.2.2.2.2.1
        _ ≤ ∑ j ∈ prevIdx, pVal j := Finset.sum_le_sum fun j hj ↦ by
              have hqt := (hpref j (Finset.mem_filter.mp hj).2).1
              dsimp only [pVal]
              omega
    have hi₀_not : i₀ ∉ prevIdx := by
      simp [prevIdx, i₀]
    have hsum_prev_add : (∑ j ∈ prevIdx, pVal j) + pVal i₀ ≤ ∑ j : Fin χ, pVal j := by
      have hsub : insert i₀ prevIdx ⊆ Finset.univ := Finset.subset_univ _
      rw [Nat.add_comm, ← Finset.sum_insert hi₀_not]
      exact Finset.sum_le_sum_of_subset hsub
    have hC''_ge : k + (∑ v ∈ P i₀, (T.F v).card) / k ≤ (C' \ usedPrev).card := by
      have hp₀ : (∑ v ∈ P i₀, (T.F v).card) / k = pVal i₀ := by
        dsimp only [pVal]
        rw [Template.forbiddenWeight_eq_sum_of_disjoint T (hP_disj_S i₀)]
      have hcard_sdiff : (C' \ usedPrev).card = C'.card - usedPrev.card :=
        Finset.card_sdiff_of_subset husedPrev_sub
      have hp_sum_le : ∑ j : Fin χ, pVal j = ∑ i : Fin χ, T.forbiddenWeight (P i) / k := rfl
      omega
    have hF_P : ∀ v, (if v ∈ P i₀ then T.F v else ∅).card ≤ k - 1 := fun v ↦ by
      split_ifs with hv
      · exact hT.2.1 v (Finset.disjoint_left.mp (hP_disj_S i₀) hv)
      · simp
    have hC''_ge' : k + (∑ v ∈ P i₀, (if v ∈ P i₀ then T.F v else ∅).card) / k ≤
        (C' \ usedPrev).card := by
      have hcongr : ∑ v ∈ P i₀, (if v ∈ P i₀ then T.F v else ∅).card =
          ∑ v ∈ P i₀, (T.F v).card :=
        Finset.sum_congr rfl fun v hv ↦ by simp [hv]
      rwa [hcongr]
    obtain ⟨q₀, t₀, P'₀, X₀, parts₀, col₀, hqt₀, hP'₀sub, hX₀eq, hdisj₀, hcov₀, hsub₀,
      hlight₀, hcol₀, him₀, hwkP'₀, hwkX₀⟩ :=
      nguyen_lemma45_single hk (fun v ↦ if v ∈ P i₀ then T.F v else ∅) hF_P
        (C' \ usedPrev) (P i₀) hC''_ge'
    let used₀ : Finset C := P'₀.image col₀
    let qVal' : Fin χ → ℕ := fun i ↦ if i = i₀ then q₀ else qVal i
    let tVal' : Fin χ → ℕ := fun i ↦ if i = i₀ then t₀ else tVal i
    let P'' : Fin χ → Finset V := fun i ↦ if i = i₀ then P'₀ else P' i
    let X' : Fin χ → Finset V := fun i ↦ if i = i₀ then X₀ else X i
    let parts' : ∀ i : Fin χ, Fin (tVal' i + 1) → Finset V := fun i ↦
      if hi : i = i₀ then fun a ↦ parts₀ (Fin.cast (by simp [tVal', hi]) a)
      else fun a ↦ parts i (Fin.cast (by simp [tVal', hi]) a)
    let colP'' : Fin χ → V → C := fun i ↦ if i = i₀ then col₀ else colP' i
    let usedP'' : Fin χ → Finset C := fun i ↦ if i = i₀ then used₀ else usedP' i
    refine ⟨qVal', tVal', P'', X', parts', colP'', usedP'', fun i hi ↦ ?_⟩
    have hsum_P₀ : ∑ v ∈ P i₀, (if v ∈ P i₀ then T.F v else ∅).card =
        T.forbiddenWeight (P i₀) := by
      rw [Template.forbiddenWeight_eq_sum_of_disjoint T (hP_disj_S i₀)]
      exact Finset.sum_congr rfl fun v hv ↦ by simp [hv]
    have hsum_P'₀ : ∑ v ∈ P'₀, (if v ∈ P i₀ then T.F v else ∅).card =
        T.forbiddenWeight P'₀ := by
      rw [Template.forbiddenWeight_eq_sum_of_disjoint T ((hP_disj_S i₀).mono_left hP'₀sub)]
      exact Finset.sum_congr rfl fun v hv ↦ by simp [hP'₀sub hv]
    have hsum_X₀ : ∑ v ∈ X₀, (if v ∈ P i₀ then T.F v else ∅).card =
        T.forbiddenWeight X₀ := by
      have hX₀sub : X₀ ⊆ P i₀ := hX₀eq ▸ Finset.sdiff_subset
      rw [Template.forbiddenWeight_eq_sum_of_disjoint T ((hP_disj_S i₀).mono_left hX₀sub)]
      exact Finset.sum_congr rfl fun v hv ↦ by simp [hX₀sub hv]
    have hdisj_other : ∀ j : Fin χ, j.1 < n + 1 → j ≠ i → Disjoint (usedP'' j) (usedP'' i) := by
      intro j hj hji
      by_cases hj₀ : j = i₀ <;> by_cases hi₀ : i = i₀
      · exact absurd (hj₀.trans hi₀.symm) hji
      · have hi_lt : i.1 < n := by
          have hne : i.1 ≠ n := fun h ↦ hi₀ (Fin.ext h)
          omega
        simp only [usedP'', hj₀, ↓reduceIte, hi₀]
        refine Finset.disjoint_left.mpr fun c hc₀ hci ↦ ?_
        rcases Finset.mem_image.mp hc₀ with ⟨v, hv, rfl⟩
        have hnot : col₀ v ∉ usedPrev := (Finset.mem_sdiff.mp (hcol₀ v hv).1).2
        exact hnot (Finset.mem_biUnion.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi_lt⟩,
          hci⟩)
      · have hj_lt : j.1 < n := by
          have hne : j.1 ≠ n := fun h ↦ hj₀ (Fin.ext h)
          omega
        simp only [usedP'', hj₀, ↓reduceIte, hi₀]
        refine Finset.disjoint_right.mpr fun c hc₀ hcj ↦ ?_
        rcases Finset.mem_image.mp hc₀ with ⟨v, hv, rfl⟩
        have hnot : col₀ v ∉ usedPrev := (Finset.mem_sdiff.mp (hcol₀ v hv).1).2
        exact hnot (Finset.mem_biUnion.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj_lt⟩,
          hcj⟩)
      · have hi_lt : i.1 < n := by
          have hne : i.1 ≠ n := fun h ↦ hi₀ (Fin.ext h)
          omega
        have hj_lt : j.1 < n := by
          have hne : j.1 ≠ n := fun h ↦ hj₀ (Fin.ext h)
          omega
        simp only [usedP'', hj₀, ↓reduceIte, hi₀]
        exact (hpref i hi_lt).2.2.2.2.2.2.2.2.2.2.1 j hj_lt hji
    by_cases hi₀ : i = i₀
    · subst hi₀
      have hqt_eq : q₀ + t₀ = T.forbiddenWeight (P i₀) / k := by
        simpa [hsum_P₀] using hqt₀
      have hdisj_eq : Pairwise (fun j₁ j₂ : Fin (tVal' i₀ + 1) ↦
          Disjoint (parts' i₀ j₁) (parts' i₀ j₂)) := fun j₁ j₂ hjne ↦ by
        simp only [parts', ↓reduceDIte]
        exact hdisj₀ (fun heq ↦ hjne (Fin.cast_injective _ heq))
      have hcov_eq : ∀ v ∈ X' i₀, ∃ j : Fin (tVal' i₀ + 1), v ∈ parts' i₀ j := fun v hv ↦ by
        simp only [X', ↓reduceIte] at hv
        obtain ⟨j, hj⟩ := hcov₀ v hv
        refine ⟨Fin.cast (by simp [tVal']) j, ?_⟩
        simp only [parts', ↓reduceDIte]
        simpa using hj
      have hcov_eq' : ∀ v ∈ X₀, ∃ j : Fin ((if i₀ = i₀ then t₀ else tVal i₀) + 1),
          v ∈ parts' i₀ j := by
        simpa [X', tVal'] using hcov_eq
      have hsub_eq : ∀ j : Fin (tVal' i₀ + 1), parts' i₀ j ⊆ X' i₀ := fun j ↦ by
        simp only [parts', X', ↓reduceDIte, ↓reduceIte]
        exact hsub₀ _
      have hsub_eq' : ∀ j : Fin ((if i₀ = i₀ then t₀ else tVal i₀) + 1),
          parts' i₀ j ⊆ X₀ := by
        simpa [X', tVal'] using hsub_eq
      have hlight_eq : ∀ j : Fin (tVal' i₀ + 1), T.forbiddenWeight (parts' i₀ j) < k := fun j ↦ by
        simp only [parts', ↓reduceDIte]
        have hsubP : parts₀ (Fin.cast (by simp [tVal']) j) ⊆ P i₀ :=
          (hsub₀ _).trans (hX₀eq ▸ Finset.sdiff_subset)
        rw [Template.forbiddenWeight_eq_sum_of_disjoint T ((hP_disj_S i₀).mono_left hsubP)]
        have hcongr : ∑ v ∈ parts₀ (Fin.cast (by simp [tVal']) j), (T.F v).card =
            ∑ v ∈ parts₀ (Fin.cast (by simp [tVal']) j), (if v ∈ P i₀ then T.F v else ∅).card :=
          Finset.sum_congr rfl fun v hv ↦ by simp [hsubP hv]
        rw [hcongr]
        exact hlight₀ _
      have hused_sub : usedP'' i₀ ⊆ C' := fun c hc ↦ by
        simp only [usedP'', ↓reduceIte] at hc
        rcases Finset.mem_image.mp hc with ⟨v, hv, rfl⟩
        exact Finset.sdiff_subset (hcol₀ v hv).1
      have hcol_eq : ∀ v ∈ P'' i₀, colP'' i₀ v ∈ usedP'' i₀ ∧ colP'' i₀ v ∉ T.F v := fun v hv ↦ by
        simp only [P'', colP'', usedP'', ↓reduceIte] at hv ⊢
        refine ⟨Finset.mem_image_of_mem _ hv, ?_⟩
        have h1 := (hcol₀ v hv).2
        simpa [hP'₀sub hv] using h1
      have hwkP'_eq : qVal' i₀ * k ≤ T.forbiddenWeight (P'' i₀) := by
        simp only [qVal', P'', ↓reduceIte]
        simpa [hsum_P'₀] using hwkP'₀
      have hwkX_eq : tVal' i₀ * k ≤ T.forbiddenWeight (X' i₀) := by
        simp only [tVal', X', ↓reduceIte]
        simpa [hsum_X₀] using hwkX₀
      have hcol_eq' : ∀ v ∈ P'₀, colP'' i₀ v ∈ used₀ ∧ colP'' i₀ v ∉ T.F v := by
        simpa [P'', usedP''] using hcol_eq
      have hdisj_other' : ∀ (j : Fin χ), j.1 < n + 1 → j ≠ i₀ →
          Disjoint (if j = i₀ then used₀ else usedP' j) used₀ := by
        simpa [usedP''] using hdisj_other
      have hwkP'_eq' : q₀ * k ≤ T.forbiddenWeight P'₀ := by
        simpa [qVal', P''] using hwkP'_eq
      have hwkX_eq' : t₀ * k ≤ T.forbiddenWeight X₀ := by
        simpa [tVal', X'] using hwkX_eq
      simp only [qVal', tVal', P'', X', usedP'', ↓reduceIte] at hused_sub ⊢
      exact ⟨hqt_eq, hP'₀sub, hX₀eq, hdisj_eq, hcov_eq', hsub_eq', hlight_eq, hused_sub, him₀,
        hcol_eq', hdisj_other', hwkP'_eq', hwkX_eq'⟩
    · have hi_lt : i.1 < n := by
        have hne : i.1 ≠ n := fun h ↦ hi₀ (Fin.ext h)
        omega
      have hpr := hpref i hi_lt
      have hdisj_eq : Pairwise (fun j₁ j₂ : Fin (tVal' i + 1) ↦
          Disjoint (parts' i j₁) (parts' i j₂)) := fun j₁ j₂ hjne ↦ by
        simp only [parts', hi₀, ↓reduceDIte]
        exact hpr.2.2.2.1 (fun heq ↦ hjne (Fin.cast_injective _ heq))
      have hcov_eq : ∀ v ∈ X' i, ∃ j : Fin (tVal' i + 1), v ∈ parts' i j := fun v hv ↦ by
        simp only [X', hi₀, ↓reduceIte] at hv
        obtain ⟨j, hj⟩ := hpr.2.2.2.2.1 v hv
        refine ⟨Fin.cast (by simp [tVal', hi₀]) j, ?_⟩
        simp only [parts', hi₀, ↓reduceDIte]
        simpa using hj
      have hcov_eq' : ∀ v ∈ X i, ∃ j : Fin (tVal' i + 1), v ∈ parts' i j := by
        simpa [X', hi₀] using hcov_eq
      have hsub_eq : ∀ j : Fin (tVal' i + 1), parts' i j ⊆ X' i := fun j ↦ by
        simp only [parts', X', hi₀, ↓reduceDIte, ↓reduceIte]
        exact hpr.2.2.2.2.2.1 _
      have hsub_eq' : ∀ j : Fin (tVal' i + 1), parts' i j ⊆ X i := by
        simpa [X', hi₀] using hsub_eq
      have hlight_eq : ∀ j : Fin (tVal' i + 1), T.forbiddenWeight (parts' i j) < k := fun j ↦ by
        simp only [parts', hi₀, ↓reduceDIte]
        exact hpr.2.2.2.2.2.2.1 _
      simp only [qVal', tVal', P'', X', colP'', usedP'', hi₀, ↓reduceIte]
      exact ⟨hpr.1, hpr.2.1, hpr.2.2.1, hdisj_eq, hcov_eq', hsub_eq', hlight_eq,
        hpr.2.2.2.2.2.2.2.1, hpr.2.2.2.2.2.2.2.2.1, hpr.2.2.2.2.2.2.2.2.2.1,
        by simpa [usedP'', hi₀] using hdisj_other,
        hpr.2.2.2.2.2.2.2.2.2.2.2.1, hpr.2.2.2.2.2.2.2.2.2.2.2.2⟩

private lemma exists_greedy_I2 {V C : Type*} [DecidableEq V]
    {H : SimpleGraph V} (T : Template H C) {χ : ℕ} (S : Fin χ → Finset V)
    (hS_disj : Pairwise fun i j ↦ Disjoint (S i) (S j))
    (hS_ind : ∀ i, H.IsIndepSet (S i : Set V))
    (tVal : Fin χ → ℕ) (X : Fin χ → Finset V) (hX_sub : ∀ i, X i ⊆ S i \ T.S)
    (S1 : Finset V) (hS1_disj_X : ∀ i, Disjoint S1 (X i))
    (c1 : (H.induce (S1 : Set V)).Coloring C)
    (hc1_av : ∀ v (hv1 : v ∈ S1), v ∉ T.S → c1 ⟨v, hv1⟩ ∉ T.F v)
    (I0 : Finset (Fin χ)) :
    ∃ (I2 : Finset (Fin χ))
      (c2 : (H.induce ((S1 ∪ I2.biUnion X : Finset V) : Set V)).Coloring C)
      (used2 : Finset C),
      Disjoint I2 I0 ∧
      (∀ v (hv1 : v ∈ S1) (hv2 : v ∈ S1 ∪ I2.biUnion X), c2 ⟨v, hv2⟩ = c1 ⟨v, hv1⟩) ∧
      (∀ v (hv2 : v ∈ S1 ∪ I2.biUnion X), v ∉ T.S → c2 ⟨v, hv2⟩ ∉ T.F v) ∧
      used2.card ≤ ∑ i ∈ I2, tVal i ∧
      (∀ i ∈ I2, ∀ v ∈ X i, ∀ hv2 : v ∈ S1 ∪ I2.biUnion X, c2 ⟨v, hv2⟩ ∈ used2) ∧
      (∀ i ∈ Finset.univ \ (I0 ∪ I2), ∀ (D : Finset C) (f : V → C), D.card ≤ tVal i →
        (∀ v ∈ X i, f v ∈ D ∧ f v ∉ T.F v ∧
          ∀ w (hw2 : w ∈ S1 ∪ I2.biUnion X), w ∉ S i → f v ≠ c2 ⟨w, hw2⟩) → False) := by
  classical
  let IsValid : Finset (Fin χ) → Prop := fun J ↦
    Disjoint J I0 ∧
    ∃ (cJ : (H.induce ((S1 ∪ J.biUnion X : Finset V) : Set V)).Coloring C) (usedJ : Finset C),
      (∀ v (hv1 : v ∈ S1) (hvJ : v ∈ S1 ∪ J.biUnion X), cJ ⟨v, hvJ⟩ = c1 ⟨v, hv1⟩) ∧
      (∀ v (hvJ : v ∈ S1 ∪ J.biUnion X), v ∉ T.S → cJ ⟨v, hvJ⟩ ∉ T.F v) ∧
      usedJ.card ≤ ∑ i ∈ J, tVal i ∧
      (∀ i ∈ J, ∀ v ∈ X i, ∀ hvJ : v ∈ S1 ∪ J.biUnion X, cJ ⟨v, hvJ⟩ ∈ usedJ)
  let cands : Finset (Finset (Fin χ)) := Finset.univ.filter IsValid
  have hne : cands.Nonempty := by
    refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.disjoint_empty_left _, ?_⟩⟩
    refine ⟨c1.comp ⟨fun x ↦ ⟨x.1, by simpa using x.2⟩, fun hadj ↦ hadj⟩, ∅, ?_, ?_, ?_, ?_⟩
    · intro v hv1 hvJ; rfl
    · intro v hvJ hvS
      exact hc1_av v (by simpa using hvJ) hvS
    · simp
    · intro i hi; exact absurd hi (Finset.notMem_empty _)
  obtain ⟨I2, hI2_mem, hI2_max⟩ := Finset.exists_max_image cands Finset.card hne
  obtain ⟨hI2_disj, c2, used2, hc2_ext, hc2_av, hused2_card, hc2_X⟩ :=
    (Finset.mem_filter.mp hI2_mem).2
  refine ⟨I2, c2, used2, hI2_disj, hc2_ext, hc2_av, hused2_card, hc2_X, ?_⟩
  intro i hi D f hD_card hf_prop
  have hi_not_I0 : i ∉ I0 := fun h ↦ (Finset.mem_sdiff.mp hi).2 (Finset.mem_union_left _ h)
  have hi_not_I2 : i ∉ I2 := fun h ↦ (Finset.mem_sdiff.mp hi).2 (Finset.mem_union_right _ h)
  let S2 : Finset V := S1 ∪ I2.biUnion X
  let J' : Finset (Fin χ) := insert i I2
  let SJ' : Finset V := S1 ∪ J'.biUnion X
  have hSJ'_eq : ∀ v : V, v ∈ SJ' ↔ v ∈ S2 ∨ v ∈ X i := fun v ↦ by
    simp only [SJ', S2, J', Finset.mem_union, Finset.mem_biUnion, Finset.mem_insert]
    constructor
    · rintro (hv1 | ⟨j, rfl | hj, hvj⟩)
      · exact Or.inl (Or.inl hv1)
      · exact Or.inr hvj
      · exact Or.inl (Or.inr ⟨j, hj, hvj⟩)
    · rintro ((hv1 | ⟨j, hj, hvj⟩) | hvi)
      · exact Or.inl hv1
      · exact Or.inr ⟨j, Or.inr hj, hvj⟩
      · exact Or.inr ⟨i, Or.inl rfl, hvi⟩
  have hX_disj_S2 : Disjoint (X i) S2 := by
    refine Finset.disjoint_left.mpr fun v hvi hvS2 ↦ ?_
    rcases Finset.mem_union.mp hvS2 with hv1 | hvU
    · exact Finset.disjoint_right.mp (hS1_disj_X i) hvi hv1
    · rcases Finset.mem_biUnion.mp hvU with ⟨j, hj, hvj⟩
      have hji : j ≠ i := fun heq ↦ hi_not_I2 (heq ▸ hj)
      have hvSi : v ∈ S i := (Finset.mem_sdiff.mp (hX_sub i hvi)).1
      have hvSj : v ∈ S j := (Finset.mem_sdiff.mp (hX_sub j hvj)).1
      exact Finset.disjoint_left.mp (hS_disj hji) hvSj hvSi
  let fJ' : ↥(SJ' : Set V) → C := fun x ↦
    if hx : x.1 ∈ S2 then c2 ⟨x.1, hx⟩ else f x.1
  have hfJ'_valid : ∀ {x y : ↥(SJ' : Set V)}, (H.induce (SJ' : Set V)).Adj x y →
      fJ' x ≠ fJ' y := by
    intro x y hadj
    by_cases hx2 : x.1 ∈ S2 <;> by_cases hy2 : y.1 ∈ S2
    · dsimp only [fJ']
      split_ifs
      exact c2.valid (v := ⟨x.1, hx2⟩) (w := ⟨y.1, hy2⟩) hadj
    · have hyX : y.1 ∈ X i :=
        (hSJ'_eq y.1).mp (Finset.mem_coe.mp y.2) |>.resolve_left hy2
      have hx_not_Si : x.1 ∉ S i := fun hxSi ↦
        hS_ind i hxSi ((Finset.mem_sdiff.mp (hX_sub i hyX)).1)
          (fun heq ↦ hadj.ne (Subtype.ext heq)) hadj
      dsimp only [fJ']
      split_ifs
      exact ((hf_prop y.1 hyX).2.2 x.1 hx2 hx_not_Si).symm
    · have hxX : x.1 ∈ X i :=
        (hSJ'_eq x.1).mp (Finset.mem_coe.mp x.2) |>.resolve_left hx2
      have hy_not_Si : y.1 ∉ S i := fun hySi ↦
        hS_ind i ((Finset.mem_sdiff.mp (hX_sub i hxX)).1) hySi
          (fun heq ↦ hadj.ne (Subtype.ext heq)) hadj
      dsimp only [fJ']
      split_ifs
      exact (hf_prop x.1 hxX).2.2 y.1 hy2 hy_not_Si
    · have hxX : x.1 ∈ X i :=
        (hSJ'_eq x.1).mp (Finset.mem_coe.mp x.2) |>.resolve_left hx2
      have hyX : y.1 ∈ X i :=
        (hSJ'_eq y.1).mp (Finset.mem_coe.mp y.2) |>.resolve_left hy2
      exact absurd hadj (hS_ind i ((Finset.mem_sdiff.mp (hX_sub i hxX)).1)
        ((Finset.mem_sdiff.mp (hX_sub i hyX)).1) (fun heq ↦ hadj.ne (Subtype.ext heq)))
  have hJ'_valid : J' ∈ cands := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      Finset.disjoint_insert_left.mpr ⟨hi_not_I0, hI2_disj⟩,
      SimpleGraph.Coloring.mk (V := (SJ' : Set V)) fJ' hfJ'_valid, used2 ∪ D, ?_, ?_, ?_, ?_⟩
    · intro v hv1 hvJ
      have hv2 : v ∈ S2 := Finset.mem_union_left _ hv1
      change (if hx : v ∈ S2 then c2 ⟨v, hx⟩ else f v) = c1 ⟨v, hv1⟩
      split_ifs
      exact hc2_ext v hv1 hv2
    · intro v hvJ hvS
      change (if hx : v ∈ S2 then c2 ⟨v, hx⟩ else f v) ∉ T.F v
      split_ifs with hv2
      · exact hc2_av v hv2 hvS
      · have hvX : v ∈ X i := (hSJ'_eq v).mp hvJ |>.resolve_left hv2
        exact (hf_prop v hvX).2.1
    · calc
        (used2 ∪ D).card ≤ used2.card + D.card := Finset.card_union_le _ _
        _ ≤ (∑ j ∈ I2, tVal j) + tVal i := Nat.add_le_add hused2_card hD_card
        _ = ∑ j ∈ J', tVal j := by rw [Finset.sum_insert hi_not_I2, Nat.add_comm]
    · intro j hj v hvj hvJ
      change (if hx : v ∈ S2 then c2 ⟨v, hx⟩ else f v) ∈ used2 ∪ D
      rcases Finset.mem_insert.mp hj with rfl | hj2
      · have hv_not2 : v ∉ S2 := Finset.disjoint_left.mp hX_disj_S2 hvj
        split_ifs
        exact Finset.mem_union_right _ (hf_prop v hvj).1
      · have hv2 : v ∈ S2 := Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j, hj2, hvj⟩)
        split_ifs
        exact Finset.mem_union_left _ (hc2_X j hj2 v hvj hv2)
  have hle_card := hI2_max J' hJ'_valid
  rw [Finset.card_insert_of_notMem hi_not_I2] at hle_card
  omega

private lemma exists_single_X_diff_Y_coloring {V C : Type*} [Fintype C] [DecidableEq V]
    {H : SimpleGraph V} (T : Template H C) {k : ℕ}
    (hC : 3 * k - 1 ≤ Fintype.card C) (t_i : ℕ) (parts_i : Fin (t_i + 1) → Finset V)
    (X_i : Finset V) (hparts_disj : Pairwise (fun j₁ j₂ ↦ Disjoint (parts_i j₁) (parts_i j₂)))
    (hparts_cov : ∀ v ∈ X_i, ∃ j, v ∈ parts_i j)
    (hparts_sub : ∀ j, parts_i j ⊆ X_i)
    (hparts_light : ∀ j, T.forbiddenWeight (parts_i j) < k)
    (hX_disj_S : Disjoint X_i T.S)
    (j₀ : Fin (t_i + 1)) (usedOutside : Finset C)
    (hused_card : usedOutside.card + t_i ≤ 2 * k - 1) :
    ∃ (f : V → C) (used_i : Finset C),
      used_i.card ≤ t_i ∧
      ∀ v ∈ X_i \ parts_i j₀,
        f v ∈ used_i ∧ f v ∉ usedOutside ∧ f v ∉ T.F v := by
  classical
  let idx := (Finset.univ.erase j₀ : Finset (Fin (t_i + 1)))
  have hidx_card : idx.card = t_i := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
    omega
  have hrec : ∀ K : Finset (Fin (t_i + 1)), K ⊆ idx →
      ∃ (fK : V → C) (usedK : Finset C),
        usedK.card ≤ K.card ∧
        ∀ j ∈ K, ∀ v ∈ parts_i j,
          fK v ∈ usedK ∧ fK v ∉ usedOutside ∧ fK v ∉ T.F v := by
    intro K
    induction K using Finset.induction_on with
    | empty =>
      intro _
      have hC_ne : Nonempty C := by
        have hk : 0 < Fintype.card C := by
          have hk0 : 1 ≤ k := by
            have hlt := hparts_light j₀
            omega
          omega
        exact Fintype.card_pos_iff.mp hk
      exact ⟨fun _ ↦ Classical.arbitrary C, ∅, by simp,
        fun j hj ↦ absurd hj (Finset.notMem_empty _)⟩
    | insert a K ha ih =>
      intro hKa
      have hK_sub : K ⊆ idx := (Finset.subset_insert a K).trans hKa
      obtain ⟨fK, usedK, husedK_card, hfK⟩ := ih hK_sub
      have hK_lt : K.card < t_i := by
        calc
          K.card < (insert a K).card := by rw [Finset.card_insert_of_notMem ha]; omega
          _ ≤ idx.card := Finset.card_le_card hKa
          _ = t_i := hidx_card
      let forb : Finset C := usedOutside ∪ usedK ∪ (parts_i a).biUnion T.F
      have hforb_lt : forb.card < Fintype.card C := by
        have hbi : ((parts_i a).biUnion T.F).card ≤ T.forbiddenWeight (parts_i a) := by
          rw [Template.forbiddenWeight_eq_sum_of_disjoint T
            (hX_disj_S.mono_left (hparts_sub a))]
          exact Finset.card_biUnion_le
        have hlight := hparts_light a
        calc
          forb.card ≤ (usedOutside ∪ usedK).card + ((parts_i a).biUnion T.F).card :=
            Finset.card_union_le _ _
          _ ≤ usedOutside.card + usedK.card + ((parts_i a).biUnion T.F).card :=
            Nat.add_le_add_right (Finset.card_union_le _ _) _
          _ ≤ usedOutside.card + (t_i - 1) + (k - 1) := by omega
          _ < 3 * k - 1 := by omega
          _ ≤ Fintype.card C := hC
      have hex : ∃ α : C, α ∉ forb := by
        by_contra hnone
        push Not at hnone
        have hsub : Finset.univ ⊆ forb := fun c _ ↦ hnone c
        have hle := Finset.card_le_card hsub
        rw [Finset.card_univ] at hle
        omega
      obtain ⟨α, hα⟩ := hex
      have hα_out : α ∉ usedOutside := fun h ↦
        hα (Finset.mem_union_left _ (Finset.mem_union_left _ h))
      have hα_F : ∀ v ∈ parts_i a, α ∉ T.F v := fun v hv hF ↦
        hα (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨v, hv, hF⟩))
      let fK' : V → C := fun v ↦ if v ∈ parts_i a then α else fK v
      refine ⟨fK', insert α usedK, ?_, fun j hj v hv ↦ ?_⟩
      · calc
          (insert α usedK).card ≤ usedK.card + 1 := Finset.card_insert_le _ _
          _ ≤ K.card + 1 := Nat.add_le_add_right husedK_card 1
          _ = (insert a K).card := (Finset.card_insert_of_notMem ha).symm
      · rcases Finset.mem_insert.mp hj with rfl | hjK
        · simp only [fK', hv, ↓reduceIte]
          exact ⟨Finset.mem_insert_self _ _, hα_out, hα_F v hv⟩
        · have hne : j ≠ a := fun heq ↦ ha (heq ▸ hjK)
          have hv_not : v ∉ parts_i a := Finset.disjoint_left.mp (hparts_disj hne) hv
          simp only [fK', hv_not, ↓reduceIte]
          have h1 := hfK j hjK v hv
          exact ⟨Finset.mem_insert_of_mem h1.1, h1.2.1, h1.2.2⟩
  obtain ⟨f, used_i, hused_card_i, hf_all⟩ := hrec idx Finset.Subset.rfl
  refine ⟨f, used_i, hused_card_i.trans_eq hidx_card, fun v hv ↦ ?_⟩
  rcases Finset.mem_sdiff.mp hv with ⟨hvX, hv_not⟩
  obtain ⟨j, hj⟩ := hparts_cov v hvX
  have hj_ne : j ≠ j₀ := fun heq ↦ hv_not (heq ▸ hj)
  exact hf_all j (Finset.mem_erase.mpr ⟨hj_ne, Finset.mem_univ _⟩) v hj

private lemma exists_c3_extension {V C : Type*} [Fintype C] [DecidableEq V]
    {H : SimpleGraph V} {k : ℕ} (hC : 3 * k - 1 ≤ Fintype.card C)
    (T : Template H C) {χ : ℕ} (S : Fin χ → Finset V)
    (hS_disj : Pairwise fun i j ↦ Disjoint (S i) (S j))
    (hS_ind : ∀ i, H.IsIndepSet (S i : Set V))
    (tVal : Fin χ → ℕ) (X : Fin χ → Finset V)
    (parts : ∀ i : Fin χ, Fin (tVal i + 1) → Finset V)
    (hparts_disj : ∀ i, Pairwise (fun j₁ j₂ ↦ Disjoint (parts i j₁) (parts i j₂)))
    (hparts_cov : ∀ i, ∀ v ∈ X i, ∃ j, v ∈ parts i j)
    (hparts_sub : ∀ i j, parts i j ⊆ X i)
    (hparts_light : ∀ i j, T.forbiddenWeight (parts i j) < k)
    (hX_sub : ∀ i, X i ⊆ S i \ T.S)
    (S1 : Finset V) (hS1_disj_X : ∀ i, Disjoint S1 (X i))
    (I2 I1 : Finset (Fin χ)) (hI12_disj : Disjoint I1 I2)
    (S2 : Finset V) (hS2_eq : S2 = S1 ∪ I2.biUnion X)
    (c2 : (H.induce (S2 : Set V)).Coloring C)
    (hc2_av : ∀ v (hv2 : v ∈ S2), v ∉ T.S → c2 ⟨v, hv2⟩ ∉ T.F v)
    (usedS2 : Finset C)
    (husedS2_sub : ∀ v (hv2 : v ∈ S2), c2 ⟨v, hv2⟩ ∈ usedS2)
    (husedS2_card : usedS2.card + ∑ i ∈ I1, tVal i ≤ 2 * k - 1)
    (j₀ : ∀ i : Fin χ, Fin (tVal i + 1))
    (Y : Fin χ → Finset V) (hY_eq : ∀ i ∈ I1, Y i = parts i (j₀ i)) :
    ∀ K : Finset (Fin χ), K ⊆ I1 →
      ∃ (cK : (H.induce ((S2 ∪ K.biUnion (fun i ↦ X i \ Y i) : Finset V) : Set V)).Coloring C)
        (usedK : Fin χ → Finset C),
        (∀ v (hv2 : v ∈ S2) (hvK : v ∈ S2 ∪ K.biUnion (fun i ↦ X i \ Y i)),
          cK ⟨v, hvK⟩ = c2 ⟨v, hv2⟩) ∧
        (∀ v (hvK : v ∈ S2 ∪ K.biUnion (fun i ↦ X i \ Y i)), v ∉ T.S → cK ⟨v, hvK⟩ ∉ T.F v) ∧
        (∀ i ∈ K, (usedK i).card ≤ tVal i) ∧
        (∀ i ∈ K, ∀ v ∈ X i \ Y i, ∀ hvK : v ∈ S2 ∪ K.biUnion (fun i ↦ X i \ Y i),
          cK ⟨v, hvK⟩ ∈ usedK i) := by
  classical
  intro K
  induction K using Finset.induction_on with
  | empty =>
    intro _
    refine ⟨c2.comp ⟨fun x ↦ ⟨x.1, by simpa using x.2⟩, fun hadj ↦ hadj⟩, fun _ ↦ ∅,
      ?_, ?_, ?_, ?_⟩
    · intro v hv2 hvK; rfl
    · intro v hvK hvS; exact hc2_av v (by simpa using hvK) hvS
    · intro i hi; exact absurd hi (Finset.notMem_empty _)
    · intro i hi; exact absurd hi (Finset.notMem_empty _)
  | insert i₀ K hi₀ ih =>
    intro hKi₀
    have hK_sub : K ⊆ I1 := (Finset.subset_insert i₀ K).trans hKi₀
    obtain ⟨cK, usedK, hcK_ext, hcK_av, husedK_card, hcK_mem⟩ := ih hK_sub
    have hi₀_I1 : i₀ ∈ I1 := hKi₀ (Finset.mem_insert_self _ _)
    let usedOut : Finset C := usedS2 ∪ K.biUnion usedK
    have husedOut_card : usedOut.card + tVal i₀ ≤ 2 * k - 1 := by
      have hK_disj : i₀ ∉ K := hi₀
      have hsum_K : (∑ i ∈ K, tVal i) + tVal i₀ ≤ ∑ i ∈ I1, tVal i := by
        rw [Nat.add_comm, ← Finset.sum_insert hK_disj]
        exact Finset.sum_le_sum_of_subset hKi₀
      calc
        usedOut.card + tVal i₀
            ≤ usedS2.card + (K.biUnion usedK).card + tVal i₀ :=
              Nat.add_le_add_right (Finset.card_union_le _ _) _
        _ ≤ usedS2.card + (∑ i ∈ K, (usedK i).card) + tVal i₀ :=
              Nat.add_le_add_right (Nat.add_le_add_left Finset.card_biUnion_le _) _
        _ ≤ usedS2.card + (∑ i ∈ K, tVal i) + tVal i₀ :=
              Nat.add_le_add_right (Nat.add_le_add_left (Finset.sum_le_sum husedK_card) _) _
        _ ≤ usedS2.card + ∑ i ∈ I1, tVal i := by omega
        _ ≤ 2 * k - 1 := husedS2_card
    have hX_disj_S : Disjoint (X i₀) T.S := Finset.disjoint_left.mpr fun v hv hS ↦
      (Finset.mem_sdiff.mp (hX_sub i₀ hv)).2 hS
    obtain ⟨f, used_i₀, hused_i₀_card, hf_prop⟩ :=
      exists_single_X_diff_Y_coloring T hC (tVal i₀) (parts i₀) (X i₀)
        (hparts_disj i₀) (hparts_cov i₀) (hparts_sub i₀) (hparts_light i₀)
        hX_disj_S (j₀ i₀) usedOut husedOut_card
    let SK : Finset V := S2 ∪ K.biUnion (fun i ↦ X i \ Y i)
    let SK' : Finset V := S2 ∪ (insert i₀ K).biUnion (fun i ↦ X i \ Y i)
    have hSK'_eq : ∀ v : V, v ∈ SK' ↔ v ∈ SK ∨ v ∈ X i₀ \ Y i₀ := fun v ↦ by
      simp only [SK', SK, Finset.mem_union, Finset.mem_biUnion, Finset.mem_insert]
      constructor
      · rintro (hv2 | ⟨i, rfl | hi, hvi⟩)
        · exact Or.inl (Or.inl hv2)
        · exact Or.inr hvi
        · exact Or.inl (Or.inr ⟨i, hi, hvi⟩)
      · rintro ((hv2 | ⟨i, hi, hvi⟩) | hvi₀)
        · exact Or.inl hv2
        · exact Or.inr ⟨i, Or.inr hi, hvi⟩
        · exact Or.inr ⟨i₀, Or.inl rfl, hvi₀⟩
    have hX_disj_SK : Disjoint (X i₀ \ Y i₀) SK := by
      refine Finset.disjoint_left.mpr fun v hv hvSK ↦ ?_
      have hvX : v ∈ X i₀ := (Finset.mem_sdiff.mp hv).1
      have hvSi₀ : v ∈ S i₀ := (Finset.mem_sdiff.mp (hX_sub i₀ hvX)).1
      rcases Finset.mem_union.mp hvSK with hvS2 | hvU
      · rw [hS2_eq] at hvS2
        rcases Finset.mem_union.mp hvS2 with hv1 | hv2
        · exact Finset.disjoint_right.mp (hS1_disj_X i₀) hvX hv1
        · rcases Finset.mem_biUnion.mp hv2 with ⟨j, hj2, hvj⟩
          have hne : j ≠ i₀ := fun heq ↦
            Finset.disjoint_left.mp hI12_disj hi₀_I1 (heq ▸ hj2)
          have hvSj : v ∈ S j := (Finset.mem_sdiff.mp (hX_sub j hvj)).1
          exact Finset.disjoint_left.mp (hS_disj hne) hvSj hvSi₀
      · rcases Finset.mem_biUnion.mp hvU with ⟨j, hjK, hvj⟩
        have hne : j ≠ i₀ := fun heq ↦ hi₀ (heq ▸ hjK)
        have hvSj : v ∈ S j := (Finset.mem_sdiff.mp (hX_sub j (Finset.mem_sdiff.mp hvj).1)).1
        exact Finset.disjoint_left.mp (hS_disj hne) hvSj hvSi₀
    have hcK_in_usedOut : ∀ v (hvK : v ∈ SK), cK ⟨v, hvK⟩ ∈ usedOut := fun v hvK ↦ by
      by_cases hv2 : v ∈ S2
      · rw [hcK_ext v hv2 hvK]
        exact Finset.mem_union_left _ (husedS2_sub v hv2)
      · have hvU : v ∈ K.biUnion (fun i ↦ X i \ Y i) :=
          (Finset.mem_union.mp hvK).resolve_left hv2
        rcases Finset.mem_biUnion.mp hvU with ⟨j, hjK, hvj⟩
        exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j, hjK, hcK_mem j hjK v hvj hvK⟩)
    let fSK' : ↥(SK' : Set V) → C := fun x ↦
      if hx : x.1 ∈ SK then cK ⟨x.1, hx⟩ else f x.1
    have hfSK'_valid : ∀ {x y : ↥(SK' : Set V)}, (H.induce (SK' : Set V)).Adj x y →
        fSK' x ≠ fSK' y := by
      intro x y hadj
      by_cases hxK : x.1 ∈ SK <;> by_cases hyK : y.1 ∈ SK
      · dsimp only [fSK']
        split_ifs
        exact cK.valid (v := ⟨x.1, hxK⟩) (w := ⟨y.1, hyK⟩) hadj
      · have hyD : y.1 ∈ X i₀ \ Y i₀ :=
          (hSK'_eq y.1).mp (Finset.mem_coe.mp y.2) |>.resolve_left hyK
        have hyD' : y.1 ∈ X i₀ \ parts i₀ (j₀ i₀) := by rwa [← hY_eq i₀ hi₀_I1]
        dsimp only [fSK']
        split_ifs
        intro heq
        exact (hf_prop y.1 hyD').2.1 (heq ▸ hcK_in_usedOut x.1 hxK)
      · have hxD : x.1 ∈ X i₀ \ Y i₀ :=
          (hSK'_eq x.1).mp (Finset.mem_coe.mp x.2) |>.resolve_left hxK
        have hxD' : x.1 ∈ X i₀ \ parts i₀ (j₀ i₀) := by rwa [← hY_eq i₀ hi₀_I1]
        dsimp only [fSK']
        split_ifs
        intro heq
        exact (hf_prop x.1 hxD').2.1 (heq.symm ▸ hcK_in_usedOut y.1 hyK)
      · have hxD : x.1 ∈ X i₀ \ Y i₀ :=
          (hSK'_eq x.1).mp (Finset.mem_coe.mp x.2) |>.resolve_left hxK
        have hyD : y.1 ∈ X i₀ \ Y i₀ :=
          (hSK'_eq y.1).mp (Finset.mem_coe.mp y.2) |>.resolve_left hyK
        have hxSi₀ : x.1 ∈ S i₀ := (Finset.mem_sdiff.mp (hX_sub i₀ (Finset.mem_sdiff.mp hxD).1)).1
        have hySi₀ : y.1 ∈ S i₀ := (Finset.mem_sdiff.mp (hX_sub i₀ (Finset.mem_sdiff.mp hyD).1)).1
        exact absurd hadj (hS_ind i₀ hxSi₀ hySi₀ (fun heq ↦ hadj.ne (Subtype.ext heq)))
    let usedK' : Fin χ → Finset C := fun i ↦ if i = i₀ then used_i₀ else usedK i
    refine ⟨SimpleGraph.Coloring.mk (V := (SK' : Set V)) fSK' hfSK'_valid, usedK',
      ?_, ?_, ?_, ?_⟩
    · intro v hv2 hvK'
      have hvK : v ∈ SK := Finset.mem_union_left _ hv2
      change (if hx : v ∈ SK then cK ⟨v, hx⟩ else f v) = c2 ⟨v, hv2⟩
      split_ifs
      exact hcK_ext v hv2 hvK
    · intro v hvK' hvS
      change (if hx : v ∈ SK then cK ⟨v, hx⟩ else f v) ∉ T.F v
      split_ifs with hvK
      · exact hcK_av v hvK hvS
      · have hvD : v ∈ X i₀ \ Y i₀ := (hSK'_eq v).mp hvK' |>.resolve_left hvK
        have hvD' : v ∈ X i₀ \ parts i₀ (j₀ i₀) := by rwa [← hY_eq i₀ hi₀_I1]
        exact (hf_prop v hvD').2.2
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hiK
      · simpa [usedK'] using hused_i₀_card
      · have hne : i ≠ i₀ := fun heq ↦ hi₀ (heq ▸ hiK)
        simpa [usedK', hne] using husedK_card i hiK
    · intro i hi v hvi hvK'
      change (if hx : v ∈ SK then cK ⟨v, hx⟩ else f v) ∈ usedK' i
      rcases Finset.mem_insert.mp hi with hi_eq | hiK
      · have hv_notK : v ∉ SK := Finset.disjoint_left.mp hX_disj_SK (hi_eq ▸ hvi)
        have hvi' : v ∈ X i₀ \ parts i₀ (j₀ i₀) := by
          have hvi₀ : v ∈ X i₀ \ Y i₀ := hi_eq ▸ hvi
          rwa [← hY_eq i₀ hi₀_I1]
        split_ifs
        · simp only [usedK', hi_eq, ↓reduceIte]
          exact (hf_prop v hvi').1
      · have hvK : v ∈ SK := Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, hiK, hvi⟩)
        have hne : i ≠ i₀ := fun heq ↦ hi₀ (heq ▸ hiK)
        split_ifs
        simp only [usedK', hne, ↓reduceIte]
        exact hcK_mem i hiK v hvi hvK

/-- **Residual reduction construction**: given a finite graph `H`, palette `C` with
`|C| ≥ 3k - 1` (`k ≥ 1`), a good template `T`, and a partition of `V(H)` into `χ` pairwise
disjoint stable sets `S_1, ..., S_χ`, there exists a `ResidualReduction` realizing the
single-class partitions, partial colorings `c₁, c₂, c₃`, greedy set `I₂`, minimum-weight
residual pieces `Y_i`, and residual list bounds. -/
theorem exists_residualReduction {V C : Type*} [Fintype V] [Fintype C]
    [DecidableEq V] [DecidableEq C]
    (H : SimpleGraph V) (k : ℕ) (hk : 1 ≤ k) (hC : 3 * k - 1 ≤ Fintype.card C)
    (T : Template H C) (hT : T.IsGood k) (χ : ℕ) (S : Fin χ → Finset V)
    (hS_disj : Pairwise fun i j ↦ Disjoint (S i) (S j))
    (hS_cov : ∀ v : V, ∃ i, v ∈ S i)
    (hS_ind : ∀ i, H.IsIndepSet (S i : Set V)) :
    Nonempty (ResidualReduction H C k T χ S) := by
  classical
  have hC_ne : Nonempty C := Fintype.card_pos_iff.mp (by omega)
  let P : Fin χ → Finset V := fun i ↦ S i \ T.S
  have hP_disj : Pairwise fun i j ↦ Disjoint (P i) (P j) := fun i j hij ↦
    (hS_disj hij).mono Finset.sdiff_subset Finset.sdiff_subset
  have hP_disj_S : ∀ i, Disjoint (P i) T.S := fun i ↦
    Finset.disjoint_left.mpr fun _ hv hS ↦ (Finset.mem_sdiff.mp hv).2 hS
  have hP_union : Finset.univ \ T.S = Finset.univ.biUnion P := by
    ext v
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_biUnion]
    constructor
    · intro hv
      obtain ⟨i, hi⟩ := hS_cov v
      exact ⟨i, Finset.mem_sdiff.mpr ⟨hi, hv⟩⟩
    · rintro ⟨i, hi⟩
      exact (Finset.mem_sdiff.mp hi).2
  have hw_univ : T.forbiddenWeight Finset.univ = ∑ i : Fin χ, T.forbiddenWeight (P i) := by
    rw [Template.forbiddenWeight_def, hP_union, Finset.sum_biUnion (fun i _ j _ hij ↦ hP_disj hij)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Template.forbiddenWeight_eq_sum_of_disjoint T (hP_disj_S i)]
  let pVal : Fin χ → ℕ := fun i ↦ T.forbiddenWeight (P i) / k
  let p : ℕ := ∑ i : Fin χ, pVal i
  have hpk_le : p * k ≤ T.forbiddenWeight Finset.univ := by
    rw [hw_univ]
    calc
      p * k = ∑ i : Fin χ, pVal i * k := Finset.sum_mul _ _ _
      _ ≤ ∑ i : Fin χ, T.forbiddenWeight (P i) :=
            Finset.sum_le_sum (fun i _ ↦ Nat.div_mul_le_self _ k)
  have hSp_lt : T.S.card + p < 2 * k := by
    have hmul : k * (T.S.card + p) < k * (2 * k) := by
      calc
        k * (T.S.card + p) = k * T.S.card + p * k := by rw [Nat.mul_add, Nat.mul_comm p k]
        _ ≤ k * T.S.card + T.forbiddenWeight Finset.univ := Nat.add_le_add_left hpk_le _
        _ = T.cost k := rfl
        _ < 2 * k ^ 2 := hT.1
        _ = k * (2 * k) := by rw [sq, Nat.mul_left_comm]
    exact (Nat.mul_lt_mul_left hk).mp hmul
  let t : ℕ := 2 * k - T.S.card
  let t' : ℕ := t - p
  have ht'_pos : 1 ≤ t' := by omega
  have hSpt' : T.S.card + p + t' = 2 * k := by omega
  let usedS : Finset C := Finset.univ.image (fun s : T.S ↦ T.c s)
  let C' : Finset C := Finset.univ \ usedS
  have husedS_card : usedS.card ≤ T.S.card :=
    Finset.card_image_le.trans (by simp)
  have hC'_ge_all : k + p ≤ C'.card := by
    have h1 : C'.card = Fintype.card C - usedS.card := by
      rw [← Finset.card_univ]
      exact Finset.card_sdiff_of_subset (Finset.subset_univ _)
    omega
  obtain ⟨qVal, tVal, P', X, parts, colP', usedP', hfull⟩ :=
    exists_prefix_lemma45 hk T hT χ P hP_disj_S C' hC'_ge_all χ le_rfl
  have hprop : ∀ i : Fin χ,
      qVal i + tVal i = pVal i ∧
      P' i ⊆ P i ∧ X i = P i \ P' i ∧
      Pairwise (fun j₁ j₂ ↦ Disjoint (parts i j₁) (parts i j₂)) ∧
      (∀ v ∈ X i, ∃ j, v ∈ parts i j) ∧
      (∀ j, parts i j ⊆ X i) ∧
      (∀ j, T.forbiddenWeight (parts i j) < k) ∧
      usedP' i ⊆ C' ∧
      (usedP' i).card ≤ qVal i ∧
      (∀ v ∈ P' i, colP' i v ∈ usedP' i ∧ colP' i v ∉ T.F v) ∧
      (∀ j : Fin χ, j ≠ i → Disjoint (usedP' j) (usedP' i)) ∧
      qVal i * k ≤ T.forbiddenWeight (P' i) ∧
      tVal i * k ≤ T.forbiddenWeight (X i) := fun i ↦ by
    have h := hfull i i.isLt
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
      h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1,
      h.2.2.2.2.2.2.2.2.2.1, fun j hij ↦ h.2.2.2.2.2.2.2.2.2.2.1 j j.isLt hij,
      h.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2⟩
  have hP'_disj : Pairwise fun i j ↦ Disjoint (P' i) (P' j) := fun i j hij ↦
    (hP_disj hij).mono (hprop i).2.1 (hprop j).2.1
  have hX_sub : ∀ i, X i ⊆ S i \ T.S := fun i ↦
    ((hprop i).2.2.1 ▸ Finset.sdiff_subset)
  let S1 : Finset V := T.S ∪ Finset.univ.biUnion P'
  have hS1_disj_X : ∀ i, Disjoint S1 (X i) := fun i ↦ by
    refine Finset.disjoint_left.mpr fun v hv1 hvX ↦ ?_
    have hvPi : v ∈ P i := (hX_sub i hvX)
    have hv_notS : v ∉ T.S := (Finset.mem_sdiff.mp hvPi).2
    have hv_notP' : v ∉ P' i := by
      rw [(hprop i).2.2.1] at hvX
      exact (Finset.mem_sdiff.mp hvX).2
    rcases Finset.mem_union.mp hv1 with hvS | hvU
    · exact hv_notS hvS
    · rcases Finset.mem_biUnion.mp hvU with ⟨j, -, hvP'j⟩
      by_cases hji : j = i
      · exact hv_notP' (hji ▸ hvP'j)
      · exact Finset.disjoint_left.mp (hP_disj hji) ((hprop j).2.1 hvP'j) hvPi
  have hS1_unique : ∀ {v : V}, v ∈ Finset.univ.biUnion P' →
      ∃! i : Fin χ, v ∈ P' i := fun {v} hv ↦ by
    obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.mp hv
    refine ⟨i, hi, fun j hj ↦ ?_⟩
    by_contra hne
    exact Finset.disjoint_left.mp (hP'_disj hne) hj hi
  let c1fun : V → C := fun v ↦
    if hvS : v ∈ T.S then T.c ⟨v, hvS⟩
    else if hvU : v ∈ Finset.univ.biUnion P' then colP' (hS1_unique hvU).choose v
    else Classical.arbitrary C
  have hc1_valid : ∀ {x y : V}, x ∈ S1 → y ∈ S1 → H.Adj x y → c1fun x ≠ c1fun y := by
    intro x y hx hy hadj
    by_cases hxS : x ∈ T.S <;> by_cases hyS : y ∈ T.S
    · simp only [c1fun, hxS, ↓reduceDIte, hyS]
      exact T.c.valid (by exact hadj)
    · have hyU : y ∈ Finset.univ.biUnion P' := (Finset.mem_union.mp hy).resolve_left hyS
      simp only [c1fun, hxS, ↓reduceDIte, hyS, hyU]
      intro heq
      have hy_spec := (hS1_unique hyU).choose_spec.1
      have hmemC' : colP' (hS1_unique hyU).choose y ∈ C' :=
        (hprop _).2.2.2.2.2.2.2.1 ((hprop _).2.2.2.2.2.2.2.2.2.1 y hy_spec).1
      exact (Finset.mem_sdiff.mp hmemC').2
        (Finset.mem_image.mpr ⟨⟨x, hxS⟩, Finset.mem_univ _, heq⟩)
    · have hxU : x ∈ Finset.univ.biUnion P' := (Finset.mem_union.mp hx).resolve_left hxS
      simp only [c1fun, hxS, ↓reduceDIte, hxU, hyS]
      intro heq
      have hx_spec := (hS1_unique hxU).choose_spec.1
      have hmemC' : colP' (hS1_unique hxU).choose x ∈ C' :=
        (hprop _).2.2.2.2.2.2.2.1 ((hprop _).2.2.2.2.2.2.2.2.2.1 x hx_spec).1
      exact (Finset.mem_sdiff.mp hmemC').2
        (Finset.mem_image.mpr ⟨⟨y, hyS⟩, Finset.mem_univ _, heq.symm⟩)
    · have hxU : x ∈ Finset.univ.biUnion P' := (Finset.mem_union.mp hx).resolve_left hxS
      have hyU : y ∈ Finset.univ.biUnion P' := (Finset.mem_union.mp hy).resolve_left hyS
      let ix := (hS1_unique hxU).choose
      let iy := (hS1_unique hyU).choose
      have hx_P' : x ∈ P' ix := (hS1_unique hxU).choose_spec.1
      have hy_P' : y ∈ P' iy := (hS1_unique hyU).choose_spec.1
      have hne : ix ≠ iy := fun heq ↦ by
        have hxS' : x ∈ S ix := (Finset.mem_sdiff.mp ((hprop ix).2.1 hx_P')).1
        have hyS' : y ∈ S ix := (Finset.mem_sdiff.mp ((hprop iy).2.1 hy_P')).1 |> fun h ↦ heq ▸ h
        exact hS_ind ix hxS' hyS' hadj.ne hadj
      simp only [c1fun, hxS, ↓reduceDIte, hxU, hyS, hyU]
      intro heq
      have hmem_ix := ((hprop ix).2.2.2.2.2.2.2.2.2.1 x hx_P').1
      have hmem_iy := ((hprop iy).2.2.2.2.2.2.2.2.2.1 y hy_P').1
      have hdisj_u := (hprop iy).2.2.2.2.2.2.2.2.2.2.1 ix hne
      exact Finset.disjoint_left.mp hdisj_u hmem_ix (heq ▸ hmem_iy)
  let c1 : (H.induce (S1 : Set V)).Coloring C :=
    SimpleGraph.Coloring.mk (fun v ↦ c1fun v.1) (fun {x y} hadj ↦
      hc1_valid (Finset.mem_coe.mp x.2) (Finset.mem_coe.mp y.2) hadj)
  have hc1_S : ∀ v (hv : v ∈ T.S) (hv1 : v ∈ S1), c1 ⟨v, hv1⟩ = T.c ⟨v, hv⟩ := fun v hv hv1 ↦ by
    change c1fun v = T.c ⟨v, hv⟩
    simp [c1fun, hv]
  have hc1_av : ∀ v (hv1 : v ∈ S1), v ∉ T.S → c1 ⟨v, hv1⟩ ∉ T.F v := fun v hv1 hvS ↦ by
    have hvU : v ∈ Finset.univ.biUnion P' := (Finset.mem_union.mp hv1).resolve_left hvS
    change c1fun v ∉ T.F v
    simp only [c1fun, hvS, ↓reduceDIte, hvU]
    exact ((hprop _).2.2.2.2.2.2.2.2.2.1 v (hS1_unique hvU).choose_spec.1).2
  have hc1_P' : ∀ i, ∀ v ∈ P' i, ∀ hv1 : v ∈ S1, c1 ⟨v, hv1⟩ ∈ usedP' i := fun i v hvP hv1 ↦ by
    have hvS : v ∉ T.S := (Finset.mem_sdiff.mp ((hprop i).2.1 hvP)).2
    have hvU : v ∈ Finset.univ.biUnion P' :=
      Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hvP⟩
    have hcho : (hS1_unique hvU).choose = i :=
      ((hS1_unique hvU).choose_spec.2 i hvP).symm
    change c1fun v ∈ usedP' i
    simp only [c1fun, hvS, ↓reduceDIte, hvU, hcho]
    exact ((hprop i).2.2.2.2.2.2.2.2.2.1 v hvP).1
  let x : Fin χ → ℕ := fun i ↦ T.forbiddenWeight (X i) - tVal i * k
  have hx_spec : ∀ i, T.forbiddenWeight (X i) = x i + tVal i * k := fun i ↦ by
    have hle := (hprop i).2.2.2.2.2.2.2.2.2.2.2.2
    dsimp only [x]
    omega
  have hx_lt : ∀ i, x i < k := fun i ↦ by
    have hsplit : T.forbiddenWeight (P i) =
        T.forbiddenWeight (P' i) + T.forbiddenWeight (X i) := by
      have hdisj : Disjoint (P' i) (X i) := by
        rw [(hprop i).2.2.1]
        exact Finset.disjoint_left.mpr fun v hv hx ↦ (Finset.mem_sdiff.mp hx).2 hv
      have hunion : P' i ∪ X i = P i := by
        rw [(hprop i).2.2.1]
        exact Finset.union_sdiff_of_subset (hprop i).2.1
      rw [← hunion, Template.forbiddenWeight_union_of_disjoint T hdisj]
    have hP_lt : T.forbiddenWeight (P i) < (pVal i + 1) * k := by
      simpa only [pVal, Nat.add_mul, Nat.one_mul] using
        Nat.lt_div_mul_add hk (a := T.forbiddenWeight (P i))
    have hq := (hprop i).2.2.2.2.2.2.2.2.2.2.2.1
    have hqt := (hprop i).1
    have hx := hx_spec i
    have hmul : qVal i * k + tVal i * k + k = (pVal i + 1) * k := by
      rw [← Nat.add_mul, hqt, Nat.add_mul, Nat.one_mul]
    omega
  have hsum_x_lt : ∑ i : Fin χ, x i < k * t' := by
    have hle_sum' : (∑ i : Fin χ, T.forbiddenWeight (X i)) + ∑ i : Fin χ, qVal i * k ≤
        T.forbiddenWeight Finset.univ := by
      have hP_sum : ∀ i, T.forbiddenWeight (P' i) + T.forbiddenWeight (X i) =
          T.forbiddenWeight (P i) := fun i ↦ by
        have hdisj : Disjoint (P' i) (X i) := by
          rw [(hprop i).2.2.1]
          exact Finset.disjoint_left.mpr fun v hv hx ↦ (Finset.mem_sdiff.mp hx).2 hv
        have hunion : P' i ∪ X i = P i := by
          rw [(hprop i).2.2.1]
          exact Finset.union_sdiff_of_subset (hprop i).2.1
        rw [← Template.forbiddenWeight_union_of_disjoint T hdisj, hunion]
      have h1 : (∑ i : Fin χ, T.forbiddenWeight (P' i)) +
          ∑ i : Fin χ, T.forbiddenWeight (X i) = T.forbiddenWeight Finset.univ := by
        rw [← Finset.sum_add_distrib, hw_univ]
        exact Finset.sum_congr rfl fun i _ ↦ hP_sum i
      have h2 : ∑ i : Fin χ, qVal i * k ≤ ∑ i : Fin χ, T.forbiddenWeight (P' i) :=
        Finset.sum_le_sum fun i _ ↦ (hprop i).2.2.2.2.2.2.2.2.2.2.2.1
      omega
    have hsum_x_eq : (∑ i : Fin χ, x i) + (∑ i : Fin χ, tVal i * k) =
        ∑ i : Fin χ, T.forbiddenWeight (X i) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ (hx_spec i).symm
    have hsum_qt : (∑ i : Fin χ, qVal i * k) + ∑ i : Fin χ, tVal i * k = p * k := by
      rw [← Finset.sum_add_distrib]
      have hcongr : ∑ i : Fin χ, (qVal i * k + tVal i * k) = ∑ i : Fin χ, pVal i * k := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Nat.add_mul, (hprop i).1]
      rw [hcongr, ← Finset.sum_mul]
    have hcost_lt : k * T.S.card + T.forbiddenWeight Finset.univ < 2 * (k * k) := by
      have h1 : T.cost k < 2 * k ^ 2 := hT.1
      rw [Template.cost_def, sq] at h1
      exact h1
    have hmul_eq : k * T.S.card + p * k + k * t' = 2 * (k * k) := by
      calc
        k * T.S.card + p * k + k * t'
            = k * (T.S.card + p + t') := by
              rw [Nat.mul_comm p k, Nat.mul_add, Nat.mul_add]
        _ = k * (2 * k) := by rw [hSpt']
        _ = 2 * (k * k) := by rw [Nat.mul_left_comm]
    omega
  let I0 : Finset (Fin χ) := Finset.univ.filter (fun i ↦ tVal i = 0)
  obtain ⟨I2, c2, used2, hI2_disj, hc2_ext, hc2_av, hused2_card, hc2_X, hI2_greedy⟩ :=
    exists_greedy_I2 T S hS_disj hS_ind tVal X hX_sub S1 hS1_disj_X c1 hc1_av I0
  let I1 : Finset (Fin χ) := Finset.univ \ (I0 ∪ I2)
  let I : Finset (Fin χ) := I0 ∪ I1
  let S2 : Finset V := S1 ∪ I2.biUnion X
  let c2' : (H.induce (S2 : Set V)).Coloring C :=
    c2.comp ⟨fun v ↦ ⟨v.1, by simpa [S2] using v.2⟩, fun hadj ↦ hadj⟩
  have hc2'_ext : ∀ v (hv1 : v ∈ S1) (hv2 : v ∈ S2), c2' ⟨v, hv2⟩ = c1 ⟨v, hv1⟩ :=
    fun v hv1 hv2 ↦ hc2_ext v hv1 (by simpa [S2] using hv2)
  have hc2'_av : ∀ v (hv2 : v ∈ S2), v ∉ T.S → c2' ⟨v, hv2⟩ ∉ T.F v :=
    fun v hv2 hvS ↦ hc2_av v (by simpa [S2] using hv2) hvS
  have hc2'_X : ∀ i ∈ I2, ∀ v ∈ X i, ∀ hv2 : v ∈ S2, c2' ⟨v, hv2⟩ ∈ used2 :=
    fun i hi v hv hv2 ↦ hc2_X i hi v hv (by simpa [S2] using hv2)
  have hI12_disj : Disjoint I1 I2 := Finset.disjoint_left.mpr fun i hi hi2 ↦
    (Finset.mem_sdiff.mp hi).2 (Finset.mem_union_right _ hi2)
  have hY_choice : ∀ i : Fin χ, ∃ j₀ : Fin (tVal i + 1),
      (∀ j : Fin (tVal i + 1),
        T.forbiddenWeight (parts i j₀) ≤ T.forbiddenWeight (parts i j)) ∧
      (tVal i + 1) * T.forbiddenWeight (parts i j₀) ≤ T.forbiddenWeight (X i) := fun i ↦ by
    obtain ⟨j₀, -, hj₀_min⟩ :=
      Finset.exists_min_image (Finset.univ : Finset (Fin (tVal i + 1)))
        (fun j ↦ T.forbiddenWeight (parts i j)) ⟨0, Finset.mem_univ _⟩
    have hX_eq_parts : X i = (Finset.univ : Finset (Fin (tVal i + 1))).biUnion (parts i) := by
      ext v
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
      exact ⟨(hprop i).2.2.2.2.1 v, fun ⟨j, hj⟩ ↦ (hprop i).2.2.2.2.2.1 j hj⟩
    have hsum_parts : ∑ j : Fin (tVal i + 1), T.forbiddenWeight (parts i j) =
        T.forbiddenWeight (X i) := by
      have hsub_disj : ∀ j, Disjoint (parts i j) T.S := fun j ↦
        (hP_disj_S i).mono_left
          (((hprop i).2.2.2.2.2.1 j).trans ((hprop i).2.2.1 ▸ Finset.sdiff_subset))
      have hX_disj : Disjoint (X i) T.S :=
        (hP_disj_S i).mono_left ((hprop i).2.2.1 ▸ Finset.sdiff_subset)
      rw [Template.forbiddenWeight_eq_sum_of_disjoint T hX_disj]
      conv_rhs => rw [hX_eq_parts, Finset.sum_biUnion (fun a _ b _ hab ↦ (hprop i).2.2.2.1 hab)]
      exact Finset.sum_congr rfl fun j _ ↦
        Template.forbiddenWeight_eq_sum_of_disjoint T (hsub_disj j)
    refine ⟨j₀, fun j ↦ hj₀_min j (Finset.mem_univ j), ?_⟩
    calc
      (tVal i + 1) * T.forbiddenWeight (parts i j₀)
          = ∑ _j : Fin (tVal i + 1), T.forbiddenWeight (parts i j₀) := by simp
      _ ≤ ∑ j : Fin (tVal i + 1), T.forbiddenWeight (parts i j) :=
            Finset.sum_le_sum fun j _ ↦ hj₀_min j (Finset.mem_univ j)
      _ = T.forbiddenWeight (X i) := hsum_parts
  choose j₀ hj₀_min using hY_choice
  let Y : Fin χ → Finset V := fun i ↦ if i ∈ I1 then parts i (j₀ i) else X i
  have hY_sub_X : ∀ i, Y i ⊆ X i := fun i ↦ by
    dsimp only [Y]
    split_ifs
    · exact (hprop i).2.2.2.2.2.1 _
    · exact Finset.Subset.rfl
  have hY_sub_P : ∀ i, Y i ⊆ P i := fun i ↦
    (hY_sub_X i).trans ((hprop i).2.2.1 ▸ Finset.sdiff_subset)
  let usedS2 : Finset C := usedS ∪ Finset.univ.biUnion usedP' ∪ used2
  have husedS2_sub : ∀ v (hv2 : v ∈ S2), c2' ⟨v, hv2⟩ ∈ usedS2 := fun v hv2 ↦ by
    have hv2' : v ∈ S1 ∪ I2.biUnion X := hv2
    rcases Finset.mem_union.mp hv2' with hv1 | hvX
    · rw [hc2'_ext v hv1 hv2]
      rcases Finset.mem_union.mp hv1 with hvS | hvU
      · rw [hc1_S v hvS hv1]
        exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨⟨v, hvS⟩, Finset.mem_univ _, rfl⟩))
      · rcases Finset.mem_biUnion.mp hvU with ⟨i, -, hvi⟩
        exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hc1_P' i v hvi hv1⟩))
    · rcases Finset.mem_biUnion.mp hvX with ⟨i, hi2, hvi⟩
      exact Finset.mem_union_right _ (hc2'_X i hi2 v hvi hv2)
  have husedS2_card : usedS2.card + ∑ i ∈ I1, tVal i ≤ 2 * k - 1 := by
    have hsum_P' : (Finset.univ.biUnion usedP').card ≤ ∑ i : Fin χ, qVal i :=
      Finset.card_biUnion_le.trans (Finset.sum_le_sum fun i _ ↦ (hprop i).2.2.2.2.2.2.2.2.1)
    have hsum_t_le : (∑ i ∈ I2, tVal i) + ∑ i ∈ I1, tVal i ≤ ∑ i : Fin χ, tVal i := by
      rw [← Finset.sum_union hI12_disj.symm]
      exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    have hsum_qt : (∑ i : Fin χ, qVal i) + ∑ i : Fin χ, tVal i = p := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ (hprop i).1
    have hcard_le : usedS2.card ≤ usedS.card + (Finset.univ.biUnion usedP').card + used2.card :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
    omega
  obtain ⟨c3, used3, hc3_ext, hc3_av, hused3_card, hc3_mem⟩ :=
    exists_c3_extension hC T S hS_disj hS_ind tVal X parts
      (fun i ↦ (hprop i).2.2.2.1) (fun i ↦ (hprop i).2.2.2.2.1) (fun i ↦ (hprop i).2.2.2.2.2.1)
      (fun i ↦ (hprop i).2.2.2.2.2.2.1) hX_sub S1 hS1_disj_X I2 I1 hI12_disj S2 rfl c2' hc2'_av
      usedS2 husedS2_sub husedS2_card j₀ Y (fun i hi ↦ by simp [Y, hi]) I1 Finset.Subset.rfl
  let S3 : Finset V := S2 ∪ I1.biUnion (fun i ↦ X i \ Y i)
  let c3' : (H.induce (S3 : Set V)).Coloring C :=
    c3.comp ⟨fun v ↦ ⟨v.1, by simpa [S3] using v.2⟩, fun hadj ↦ hadj⟩
  have hc3'_ext : ∀ v (hv2 : v ∈ S2) (hv3 : v ∈ S3), c3' ⟨v, hv3⟩ = c2' ⟨v, hv2⟩ :=
    fun v hv2 hv3 ↦ hc3_ext v hv2 (by simpa [S3] using hv3)
  have hc3'_av : ∀ v (hv3 : v ∈ S3), v ∉ T.S → c3' ⟨v, hv3⟩ ∉ T.F v :=
    fun v hv3 hvS ↦ hc3_av v (by simpa [S3] using hv3) hvS
  have hc3_S : ∀ v (hv : v ∈ T.S) (hv3 : v ∈ S3), c3' ⟨v, hv3⟩ = T.c ⟨v, hv⟩ := fun v hv hv3 ↦ by
    have hv1 : v ∈ S1 := Finset.mem_union_left _ hv
    have hv2 : v ∈ S2 := Finset.mem_union_left _ hv1
    rw [hc3'_ext v hv2 hv3, hc2'_ext v hv1 hv2, hc1_S v hv hv1]
  have hS3_compl : ∀ v : V, v ∉ S3 ↔ ∃ i ∈ I, v ∈ Y i := fun v ↦ by
    constructor
    · intro hv_not
      obtain ⟨i, hiS⟩ := hS_cov v
      have hv_notS : v ∉ T.S := fun hvS ↦ hv_not (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_left _ hvS)))
      have hvP : v ∈ P i := Finset.mem_sdiff.mpr ⟨hiS, hv_notS⟩
      have hv_notP' : v ∉ P' i := fun hvP' ↦ hv_not (Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hvP'⟩))))
      have hvX : v ∈ X i := (hprop i).2.2.1 ▸ Finset.mem_sdiff.mpr ⟨hvP, hv_notP'⟩
      have hi_notI2 : i ∉ I2 := fun hi2 ↦ hv_not (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨i, hi2, hvX⟩)))
      by_cases hi0 : i ∈ I0
      · refine ⟨i, Finset.mem_union_left _ hi0, ?_⟩
        have hi1 : i ∉ I1 := fun h1 ↦ (Finset.mem_sdiff.mp h1).2 (Finset.mem_union_left _ hi0)
        simpa [Y, hi1] using hvX
      · have hi1 : i ∈ I1 := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by
          simp only [Finset.mem_union, not_or]; exact ⟨hi0, hi_notI2⟩⟩
        have hv_not_diff : v ∉ X i \ Y i := fun hvd ↦ hv_not (Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨i, hi1, hvd⟩))
        have hvY : v ∈ Y i := by
          by_contra hv_nY
          exact hv_not_diff (Finset.mem_sdiff.mpr ⟨hvX, hv_nY⟩)
        exact ⟨i, Finset.mem_union_right _ hi1, hvY⟩
    · rintro ⟨i, hiI, hvY⟩ hv3
      have hvX : v ∈ X i := hY_sub_X i hvY
      have hvP : v ∈ P i := hY_sub_P i hvY
      have hvSi : v ∈ S i := (Finset.mem_sdiff.mp hvP).1
      rcases Finset.mem_union.mp hv3 with hv2 | hvU
      · rcases Finset.mem_union.mp hv2 with hv1 | hvX2
        · exact Finset.disjoint_left.mp (hS1_disj_X i) hv1 hvX
        · rcases Finset.mem_biUnion.mp hvX2 with ⟨j, hj2, hvXj⟩
          have hji : j ≠ i := fun heq ↦ by
            rcases Finset.mem_union.mp hiI with hi0 | hi1
            · exact Finset.disjoint_left.mp hI2_disj (heq ▸ hj2) hi0
            · exact Finset.disjoint_left.mp hI12_disj hi1 (heq ▸ hj2)
          exact Finset.disjoint_left.mp (hS_disj hji) (Finset.mem_sdiff.mp (hX_sub j hvXj)).1 hvSi
      · rcases Finset.mem_biUnion.mp hvU with ⟨j, _, hvj⟩
        by_cases hji : j = i
        · subst hji
          exact (Finset.mem_sdiff.mp hvj).2 hvY
        · exact Finset.disjoint_left.mp (hS_disj hji)
            (Finset.mem_sdiff.mp (hX_sub j (Finset.mem_sdiff.mp hvj).1)).1 hvSi
  let c3UsedOutsideSup : Fin χ → Finset C := fun i ↦
    (T.S \ S i).image (fun s ↦ c1fun s) ∪
      (Finset.univ.erase i).biUnion usedP' ∪ used2 ∪ (I1.erase i).biUnion used3
  have hc3_outside_sup_mem : ∀ i, ∀ w (hw3 : w ∈ S3), w ∉ S i →
      c3' ⟨w, hw3⟩ ∈ c3UsedOutsideSup i := fun i w hw3 hw_notSi ↦ by
    rcases Finset.mem_union.mp hw3 with hw2 | hwU
    · rw [hc3'_ext w hw2 hw3]
      rcases Finset.mem_union.mp hw2 with hw1 | hwX2
      · rw [hc2'_ext w hw1 hw2]
        rcases Finset.mem_union.mp hw1 with hwS | hwP'
        · refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ ?_))
          have hc_eq : c1 ⟨w, hw1⟩ = c1fun w := rfl
          rw [hc_eq]
          exact Finset.mem_image.mpr ⟨w, Finset.mem_sdiff.mpr ⟨hwS, hw_notSi⟩, rfl⟩
        · rcases Finset.mem_biUnion.mp hwP' with ⟨j, -, hwP'j⟩
          have hji : j ≠ i := fun heq ↦
            hw_notSi (heq ▸ (Finset.mem_sdiff.mp ((hprop j).2.1 hwP'j)).1)
          refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ ?_))
          exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_erase.mpr ⟨hji, Finset.mem_univ _⟩,
            hc1_P' j w hwP'j hw1⟩
      · rcases Finset.mem_biUnion.mp hwX2 with ⟨j, hj2, hwXj⟩
        exact Finset.mem_union_left _ (Finset.mem_union_right _ (hc2'_X j hj2 w hwXj hw2))
    · rcases Finset.mem_biUnion.mp hwU with ⟨j, hj1, hwj⟩
      have hji : j ≠ i := fun heq ↦
        hw_notSi (heq ▸ (Finset.mem_sdiff.mp (hX_sub j (Finset.mem_sdiff.mp hwj).1)).1)
      exact Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨j, Finset.mem_erase.mpr ⟨hji, hj1⟩,
          hc3_mem j hj1 w hwj (by simpa [S3] using hw3)⟩)
  let c3UsedOutside : Fin χ → Finset C := fun i ↦
    (S3 \ S i).attach.image (fun w ↦ c3' ⟨w.1, (Finset.mem_sdiff.mp w.2).1⟩)
  have hc3_outside_mem : ∀ i, ∀ w (hw3 : w ∈ S3), w ∉ S i →
      c3' ⟨w, hw3⟩ ∈ c3UsedOutside i := fun i w hw3 hw_notSi ↦
    Finset.mem_image.mpr
      ⟨⟨w, Finset.mem_sdiff.mpr ⟨hw3, hw_notSi⟩⟩, Finset.mem_attach _ _, rfl⟩
  have hc3_outside_sub : ∀ i, ∀ c ∈ c3UsedOutside i,
      ∃ w, ∃ hw3 : w ∈ S3, w ∉ S i ∧ c3' ⟨w, hw3⟩ = c := fun i c hc ↦ by
    rcases Finset.mem_image.mp hc with ⟨w, -, rfl⟩
    have hw := Finset.mem_sdiff.mp w.2
    exact ⟨w.1, hw.1, hw.2, rfl⟩
  have hc3_outside_card : ∀ i ∈ I,
      (c3UsedOutside i).card ≤ 2 * k - t' - (T.S ∩ S i).card - pVal i := fun i hiI ↦ by
    have hsub_sup : c3UsedOutside i ⊆ c3UsedOutsideSup i := by
      intro c hc
      obtain ⟨w, hw3, hw_notSi, rfl⟩ := hc3_outside_sub i c hc
      exact hc3_outside_sup_mem i w hw3 hw_notSi
    let partA := (T.S \ S i).image (fun s ↦ c1fun s)
    let partB := (Finset.univ.erase i).biUnion usedP'
    let partC := used2
    let partD := (I1.erase i).biUnion used3
    have hcard_un : (c3UsedOutside i).card ≤
        partA.card + partB.card + partC.card + partD.card := by
      calc
        (c3UsedOutside i).card ≤ (c3UsedOutsideSup i).card := Finset.card_le_card hsub_sup
        _ ≤ (partA ∪ partB ∪ partC).card + partD.card := Finset.card_union_le _ _
        _ ≤ (partA ∪ partB).card + partC.card + partD.card :=
              Nat.add_le_add_right (Finset.card_union_le _ _) _
        _ ≤ partA.card + partB.card + partC.card + partD.card :=
              Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_union_le _ _) _) _
    have h1_le : partA.card ≤ T.S.card - (T.S ∩ S i).card := by
      have hcard_sdiff : (T.S \ S i).card = T.S.card - (T.S ∩ S i).card := by
        have h1 : (T.S \ S i).card + (T.S ∩ S i).card = T.S.card :=
          Finset.card_sdiff_add_card_inter T.S (S i)
        omega
      exact Finset.card_image_le.trans_eq hcard_sdiff
    have h2_le : partB.card ≤ ∑ j ∈ Finset.univ.erase i, qVal j :=
      Finset.card_biUnion_le.trans (Finset.sum_le_sum fun j _ ↦ (hprop j).2.2.2.2.2.2.2.2.1)
    have h3_le : partC.card ≤ ∑ j ∈ I2, tVal j := hused2_card
    have h4_le : partD.card ≤ ∑ j ∈ I1.erase i, tVal j :=
      Finset.card_biUnion_le.trans (Finset.sum_le_sum fun j hj ↦
        hused3_card j (Finset.mem_erase.mp hj).2)
    have hsum_q_eq : (∑ j ∈ Finset.univ.erase i, qVal j) + qVal i = ∑ j : Fin χ, qVal j := by
      rw [Nat.add_comm]
      exact Finset.add_sum_erase Finset.univ qVal (Finset.mem_univ i)
    have hsum_t_le : (∑ j ∈ I2, tVal j) + (∑ j ∈ I1.erase i, tVal j) + tVal i ≤
        ∑ j : Fin χ, tVal j := by
      by_cases hi1 : i ∈ I1
      · have hi_not2 : i ∉ I2 := Finset.disjoint_left.mp hI12_disj hi1
        have hsub : insert i (I2 ∪ I1.erase i) ⊆ Finset.univ := Finset.subset_univ _
        have hdisj_er : Disjoint I2 (I1.erase i) :=
          hI12_disj.symm.mono_right (Finset.erase_subset i I1)
        have hi_not_er : i ∉ I2 ∪ I1.erase i := by
          simp [hi_not2]
        have hsplit : tVal i + ((∑ j ∈ I2, tVal j) + ∑ j ∈ I1.erase i, tVal j) ≤
            ∑ j : Fin χ, tVal j := by
          rw [← Finset.sum_union hdisj_er, ← Finset.sum_insert hi_not_er]
          exact Finset.sum_le_sum_of_subset hsub
        omega
      · have hi0 : i ∈ I0 := (Finset.mem_union.mp hiI).resolve_right hi1
        have hti : tVal i = 0 := (Finset.mem_filter.mp hi0).2
        have her : I1.erase i = I1 := Finset.erase_eq_of_notMem hi1
        rw [hti, Nat.add_zero, her, ← Finset.sum_union hI12_disj.symm]
        exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    have hsum_qt : (∑ j : Fin χ, qVal j) + ∑ j : Fin χ, tVal j = p := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ (hprop j).1
    have hqt_i : qVal i + tVal i = pVal i := (hprop i).1
    have hpi_le : pVal i ≤ p :=
      Finset.single_le_sum (f := pVal) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    have hSi_le : (T.S ∩ S i).card ≤ T.S.card := Finset.card_le_card Finset.inter_subset_left
    omega
  have hy_lt : ∀ i ∈ I, T.forbiddenWeight (Y i) < k := fun i hiI ↦ by
    by_cases hi1 : i ∈ I1
    · simp only [Y, hi1, ↓reduceIte]
      exact (hprop i).2.2.2.2.2.2.1 _
    · have hi0 : i ∈ I0 := (Finset.mem_union.mp hiI).resolve_right hi1
      have hti : tVal i = 0 := (Finset.mem_filter.mp hi0).2
      simp only [Y, hi1, ↓reduceIte]
      rw [hx_spec i, hti, Nat.zero_mul, Nat.add_zero]
      exact hx_lt i
  have hx_eq_y : ∀ i ∈ I0, x i = T.forbiddenWeight (Y i) := fun i hi0 ↦ by
    have hti : tVal i = 0 := (Finset.mem_filter.mp hi0).2
    have hi1 : i ∉ I1 := fun h1 ↦ (Finset.mem_sdiff.mp h1).2 (Finset.mem_union_left _ hi0)
    simp only [Y, hi1, ↓reduceIte]
    have h := hx_spec i
    rw [hti, Nat.zero_mul, Nat.add_zero] at h
    exact h.symm
  exact ⟨{
    S_disj := hS_disj
    S_cov := hS_cov
    S_ind := hS_ind
    P := P
    P_eq := fun _ ↦ rfl
    pVal := pVal
    pVal_eq := fun _ ↦ rfl
    p := p
    p_eq := rfl
    t := t
    t_eq := rfl
    t' := t'
    t'_eq := rfl
    t'_pos := ht'_pos
    S_add_p_add_t' := hSpt'
    qVal := qVal
    tVal := tVal
    q_add_t := fun i ↦ (hprop i).1
    P' := P'
    P'_sub := fun i ↦ (hprop i).2.1
    X := X
    X_eq := fun i ↦ (hprop i).2.2.1
    parts := parts
    parts_disjoint := fun i ↦ (hprop i).2.2.2.1
    parts_cover := fun i ↦ (hprop i).2.2.2.2.1
    parts_sub := fun i ↦ (hprop i).2.2.2.2.2.1
    parts_light := fun i ↦ (hprop i).2.2.2.2.2.2.1
    S1 := S1
    S1_eq := rfl
    c1 := c1
    c1_S := hc1_S
    c1_avoids := hc1_av
    usedP' := usedP'
    usedP'_card := fun i ↦ (hprop i).2.2.2.2.2.2.2.2.1
    c1_P'_mem := hc1_P'
    x := x
    x_spec := hx_spec
    x_lt := hx_lt
    sum_x_lt := hsum_x_lt
    I0 := I0
    I0_eq := rfl
    I2 := I2
    I2_disj := hI2_disj
    I1 := I1
    I1_eq := rfl
    I := I
    I_eq := rfl
    S2 := S2
    S2_eq := rfl
    c2 := c2'
    c2_ext := hc2'_ext
    c2_avoids := hc2'_av
    used2 := used2
    used2_card := hused2_card
    c2_X_mem := hc2'_X
    I2_greedy := fun i hi D f hDc hfp ↦ hI2_greedy i hi D f hDc (fun v hv ↦ by
      have hv_prop := hfp v hv
      refine ⟨hv_prop.1, hv_prop.2.1, fun w hw2 hwSi ↦ ?_⟩
      exact hv_prop.2.2 w hw2 hwSi)
    Y := Y
    Y_min_I1 := fun i hi1 ↦
      ⟨j₀ i, by simp [Y, hi1], fun j ↦ by simpa [Y, hi1] using (hj₀_min i).1 j,
        by simpa [Y, hi1] using (hj₀_min i).2⟩
    Y_I0 := fun i hi0 ↦ by
      have hi1 : i ∉ I1 := fun h1 ↦ (Finset.mem_sdiff.mp h1).2 (Finset.mem_union_left _ hi0)
      simp [Y, hi1]
    Y_sub_P := hY_sub_P
    y := fun i ↦ T.forbiddenWeight (Y i)
    y_eq := fun _ ↦ rfl
    y_lt := hy_lt
    x_eq_y_I0 := hx_eq_y
    S3 := S3
    S3_eq := rfl
    c3 := c3'
    c3_ext := hc3'_ext
    c3_S := hc3_S
    c3_avoids := hc3'_av
    S3_compl := hS3_compl
    used3 := used3
    used3_card := hused3_card
    c3_X_diff_Y_mem := fun i hi1 v hv hv3 ↦ hc3_mem i hi1 v hv (by simpa [S3] using hv3)
    c3UsedOutside := c3UsedOutside
    c3UsedOutside_mem := hc3_outside_mem
    c3UsedOutside_sub := hc3_outside_sub
    c3UsedOutside_card := hc3_outside_card
    L := fun i ↦ Finset.univ \ (c3UsedOutside i ∪ (Y i).biUnion T.F)
    L_eq := fun _ ↦ rfl
    s1 := ∑ i ∈ I1, tVal i
    s1_eq := rfl
  }⟩

/-- Concrete non-degenerate instantiation of `ResidualReduction` on `K₄` (`k = 1`, `C = Fin 3`,
`χ = 4`) partitioned into the four singleton stable color classes `S i = {i}`. -/
theorem exists_residualReduction_complete_fin4 :
    let H : SimpleGraph (Fin 4) := ⊤
    ∃ T : Template H (Fin 3), T.IsGood 1 ∧
      Nonempty (ResidualReduction H (Fin 3) 1 T 4 (fun i ↦ ({i} : Finset (Fin 4)))) := by
  intro H
  have hnc : ¬ H.Colorable (Fintype.card (Fin 3)) := by
    rw [Fintype.card_fin]
    rintro ⟨col⟩
    have hinj : Function.Injective col := fun {a b} hab ↦ by
      by_contra hne
      exact col.valid hne hab
    have hle := Fintype.card_le_of_injective col hinj
    simp at hle
  obtain ⟨T, hT⟩ := exists_isGood_of_isInextensible le_rfl (by simp)
    (isInextensible_of_not_colorable le_rfl hnc)
  let S : Fin 4 → Finset (Fin 4) := fun i ↦ {i}
  have hS_disj : Pairwise fun i j ↦ Disjoint (S i) (S j) := fun i j hij ↦ by
    simp [S, hij]
  have hS_cov : ∀ v : Fin 4, ∃ i, v ∈ S i := fun v ↦ ⟨v, Finset.mem_singleton_self v⟩
  have hS_ind : ∀ i, H.IsIndepSet (S i : Set (Fin 4)) := fun i x hx y hy hne _ ↦ by
    have hx' : x = i := Finset.mem_singleton.mp hx
    have hy' : y = i := Finset.mem_singleton.mp hy
    exact hne (hx'.trans hy'.symm)
  exact ⟨T, hT,
    exists_residualReduction H 1 le_rfl (by simp) T hT 4 S hS_disj hS_cov hS_ind⟩

end ReductionPackage

end Papers.arxiv_2605_02543
