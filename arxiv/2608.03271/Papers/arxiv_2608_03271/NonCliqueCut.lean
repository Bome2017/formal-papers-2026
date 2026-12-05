module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leyou Xu, Bo Zhou, "Proving a conjecture
   concerning chromatic number, size and least eigenvalue", arXiv:2608.03271,
   https://arxiv.org/abs/2608.03271. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_03271.AlgebraicReduction
public import Papers.arxiv_2608_03271.Defs
public import Papers.arxiv_2608_03271.Preliminaries
import PaperLib.Combinatorics.SimpleGraph.DiracCritical.LeafBlock

/-!
# Cut-Deficiency and Vertex-Critical Estimates for `arXiv:2608.03271`

This module formalizes Claims 2 and 3 in Section 3 (Case 2.2: `χ ≥ 4` and `ω < χ`) of
`proofte.tex` (`arXiv:2608.03271`).

## Main declarations

- `cutDeficiencyB_le_edgeFinset_induce_add`: for any finite simple graph `G` with `χ(G) ≥ 4` and
  `ω(G) < χ(G)` and any vertex subset `X`, `B_χ ≤ |E(G[X])| + |E(G[Xᶜ])|`.
- `Papers.arxiv_2608_03271.cutDeficiencyB_le_card_sub_between`:
  equivalent cut-deficiency form `B_χ ≤ |E(G)| - |E(G[X, Xᶜ])|`.
- `Papers.arxiv_2608_03271.exists_critical_estimates`:
  existence of `a ≥ 2` such that `(χ - 1)a + (χ - 3) ≤ 2(|E(G)| - C(χ, 2))` and
  `χ - 1 + (χ - 3) / (χ + a) ≤ λ₁(G)`.

## Source correspondence

Corresponds to `proofte.tex` (`arXiv:2608.03271`), Section 3,
Case 2.2:
- `\label{lem:maxcut-deficiency}`: `cutDeficiencyB_le_edgeFinset_induce_add`,
  `cutDeficiencyB_le_card_sub_between`.
- `\label{lem:critical-estimates}`: `exists_critical_estimates`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_03271

section Helpers

private lemma sym2_map_subtype_val_injective {V : Type*} (S : Set V) :
    Function.Injective (Sym2.map (Subtype.val : S → V)) := fun a b hab ↦ by
  induction a using Sym2.ind with | _ x₁ x₂ => induction b using Sym2.ind with | _ y₁ y₂ =>
    simp only [Sym2.map_mk, Sym2.eq_iff] at hab
    rcases hab with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [Subtype.ext h1, Subtype.ext h2, Sym2.eq_swap]

private lemma card_edgeFinset_induce_le {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Set V) [Fintype S] [DecidableRel (G.induce S).Adj] :
    (G.induce S).edgeFinset.card ≤ G.edgeFinset.card := by
  rw [← Finset.card_map ⟨Sym2.map Subtype.val, sym2_map_subtype_val_injective S⟩]
  refine Finset.card_le_card fun e he ↦ ?_
  obtain ⟨e', he', rfl⟩ := Finset.mem_map.mp he
  induction e' using Sym2.ind with | _ a b =>
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.induce_adj] at he'
    exact SimpleGraph.mem_edgeFinset.mpr (show s(a.1, b.1) ∈ G.edgeSet from he')

end Helpers

section ClaimTwo

private lemma chromaticNumber_toNat_le_add_of_cover {V : Type*} [Finite V]
    (G : SimpleGraph V) {A B : Finset V} (hAB : ∀ v : V, v ∈ A ∨ v ∈ B) :
    G.chromaticNumber.toNat ≤
      (G.induce (A : Set V)).chromaticNumber.toNat +
        (G.induce (B : Set V)).chromaticNumber.toNat := by
  classical
  have := Fintype.ofFinite V
  set a : ℕ := (G.induce (A : Set V)).chromaticNumber.toNat
  set b : ℕ := (G.induce (B : Set V)).chromaticNumber.toNat
  have ha : (G.induce (A : Set V)).chromaticNumber = (a : ℕ∞) :=
    (chromaticNumber_eq_cast_toNat (G.induce (A : Set V))).symm
  have hb : (G.induce (B : Set V)).chromaticNumber = (b : ℕ∞) :=
    (chromaticNumber_eq_cast_toNat (G.induce (B : Set V))).symm
  obtain ⟨cA⟩ := SimpleGraph.chromaticNumber_le_iff_colorable.mp ha.le
  obtain ⟨cB⟩ := SimpleGraph.chromaticNumber_le_iff_colorable.mp hb.le
  have hmemB : ∀ {v : V}, v ∉ A → v ∈ B := fun {v} hvA ↦ (hAB v).resolve_left hvA
  let c : V → Fin a ⊕ Fin b := fun v ↦
    if hv : v ∈ A then Sum.inl (cA ⟨v, hv⟩) else Sum.inr (cB ⟨v, hmemB hv⟩)
  have hvalid : ∀ {u v : V}, G.Adj u v → c u ≠ c v := fun {u v} huv ↦ by
    by_cases hu : u ∈ A <;> by_cases hv : v ∈ A
    · simp only [c, hu, hv, ↓reduceDIte, ne_eq, Sum.inl.injEq]
      exact cA.valid huv
    · simp [c, hu, hv]
    · simp [c, hu, hv]
    · simp only [c, hu, hv, ↓reduceDIte, ne_eq, Sum.inr.injEq]
      exact cB.valid huv
  have hcard : Fintype.card (Fin a ⊕ Fin b) = a + b := by simp
  have hle : G.chromaticNumber ≤ ((a + b : ℕ) : ℕ∞) :=
    (hcard ▸ (SimpleGraph.Coloring.mk c hvalid).colorable).chromaticNumber_le
  rw [← chromaticNumber_eq_cast_toNat G] at hle
  exact Nat.cast_le.mp hle

private lemma two_mul_choose_two_int (n : ℕ) :
    2 * (n.choose 2 : ℤ) = (n : ℤ) * ((n : ℤ) - 1) := by
  rcases n with _ | n
  · simp
  · have hnat : 2 * (n + 1).choose 2 = (n + 1) * n := by
      rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self (n + 1)).two_dvd]
      simp
    have hz : ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) := by omega
    rw [hz]
    exact_mod_cast hnat

private lemma four_mul_choose_two_add_choose_two_int (a b : ℕ) :
    4 * ((a.choose 2 : ℤ) + (b.choose 2 : ℤ)) =
      ((a : ℤ) + (b : ℤ) - 1) ^ 2 + ((b : ℤ) - (a : ℤ)) ^ 2 - 1 := by
  have ha := two_mul_choose_two_int a
  have hb := two_mul_choose_two_int b
  linarith [show 2 * ((a : ℤ) * ((a : ℤ) - 1) + (b : ℤ) * ((b : ℤ) - 1)) =
    ((a : ℤ) + (b : ℤ) - 1) ^ 2 + ((b : ℤ) - (a : ℤ)) ^ 2 - 1 by ring]

private lemma cutDeficiencyB_even {h : ℕ} (hh : 1 ≤ h) :
    cutDeficiencyB (2 * h) = h ^ 2 - 1 := by
  rw [cutDeficiencyB_def]
  have hnum : (2 * h - 1) ^ 2 = 4 * (h ^ 2 - h) + 1 := by
    zify [show 1 ≤ 2 * h by omega, show h ≤ h ^ 2 by nlinarith]; ring
  rw [hnum, Nat.mul_add_div (by positivity : 0 < 4)]
  have hdiv : 1 / 4 = 0 := by decide
  have hhalf : 2 * h / 2 = h := by omega
  have hle : h ≤ h ^ 2 := by nlinarith
  omega

private lemma cutDeficiencyB_odd (h : ℕ) :
    cutDeficiencyB (2 * h + 1) = h ^ 2 + h - 1 := by
  rw [cutDeficiencyB_def]
  have hnum : (2 * h + 1 - 1) ^ 2 = 4 * h ^ 2 := by
    rw [show 2 * h + 1 - 1 = 2 * h by omega]; ring
  rw [hnum, Nat.mul_div_right _ (by positivity : 0 < 4)]
  omega

private lemma cutDeficiencyB_arithmetic {χ a b β : ℕ} (hχ : 4 ≤ χ) (hsum : χ ≤ a + b)
    (hab : a ≤ b) (hβ : a.choose 2 + b.choose 2 ≤ β) (hlt : β < cutDeficiencyB χ) :
    a + b = χ ∧ 2 ≤ a ∧ β ≤ a.choose 2 + b.choose 2 + a - 2 := by
  have h4 := four_mul_choose_two_add_choose_two_int a b
  have hβ_int : (a.choose 2 : ℤ) + (b.choose 2 : ℤ) ≤ (β : ℤ) := by exact_mod_cast hβ
  have hab_int : (a : ℤ) ≤ (b : ℤ) := by exact_mod_cast hab
  rcases Nat.even_or_odd' χ with ⟨h, rfl | rfl⟩
  · have hh : 2 ≤ h := by omega
    have hB : cutDeficiencyB (2 * h) = h ^ 2 - 1 := cutDeficiencyB_even (by omega)
    have hβ_le : (β : ℤ) ≤ (h : ℤ) ^ 2 - 2 := by
      have h1 : β + 1 ≤ h ^ 2 - 1 := by omega
      have hsq1 : 1 ≤ h ^ 2 := by nlinarith
      zify [hsq1] at h1
      linarith only [h1]
    have hsum_eq : a + b = 2 * h := by
      by_contra hne
      have hge : 2 * (h : ℤ) ≤ (a : ℤ) + (b : ℤ) - 1 := by omega
      have hsq : 4 * (h : ℤ) ^ 2 ≤ ((a : ℤ) + (b : ℤ) - 1) ^ 2 := by nlinarith
      have hdsq : 0 ≤ ((b : ℤ) - (a : ℤ)) ^ 2 := sq_nonneg _
      linarith only [h4, hβ_int, hβ_le, hsq, hdsq]
    have ha_le_h : (a : ℤ) ≤ (h : ℤ) := by
      have hsum_int : (a : ℤ) + (b : ℤ) = 2 * (h : ℤ) := by exact_mod_cast hsum_eq
      linarith only [hab_int, hsum_int]
    have hba : (b : ℤ) - (a : ℤ) = 2 * ((h : ℤ) - (a : ℤ)) := by
      have hsum_int : (a : ℤ) + (b : ℤ) = 2 * (h : ℤ) := by exact_mod_cast hsum_eq
      linarith only [hsum_int]
    have hch_eq :
        (a.choose 2 : ℤ) + (b.choose 2 : ℤ) =
          (h : ℤ) ^ 2 - (h : ℤ) + ((h : ℤ) - (a : ℤ)) ^ 2 := by
      have hsum_int : (a : ℤ) + (b : ℤ) = 2 * (h : ℤ) := by exact_mod_cast hsum_eq
      rw [hsum_int, hba] at h4
      linarith only [h4]
    have hr_le_sq : (h : ℤ) - (a : ℤ) ≤ ((h : ℤ) - (a : ℤ)) ^ 2 := by
      have hr_nn : 0 ≤ (h : ℤ) - (a : ℤ) := sub_nonneg.mpr ha_le_h
      rcases eq_or_lt_of_le hr_nn with hr0 | hr1
      · rw [← hr0]; norm_num
      · nlinarith only [hr1]
    have hdiff_le : (β : ℤ) - (a.choose 2 : ℤ) - (b.choose 2 : ℤ) ≤ (a : ℤ) - 2 := by
      linarith only [hβ_le, hch_eq, hr_le_sq]
    have ha2 : 2 ≤ a := by omega
    exact ⟨hsum_eq, ha2, by omega⟩
  · have hh : 2 ≤ h := by omega
    have hB : cutDeficiencyB (2 * h + 1) = h ^ 2 + h - 1 := cutDeficiencyB_odd h
    have hβ_le : (β : ℤ) ≤ (h : ℤ) ^ 2 + (h : ℤ) - 2 := by
      have h1 : β + 1 ≤ h ^ 2 + h - 1 := by omega
      have hsq1 : 1 ≤ h ^ 2 + h := by nlinarith
      zify [hsq1] at h1
      linarith only [h1]
    have hsum_eq : a + b = 2 * h + 1 := by
      by_contra hne
      have hge : 2 * (h : ℤ) + 1 ≤ (a : ℤ) + (b : ℤ) - 1 := by omega
      have hsq : (2 * (h : ℤ) + 1) ^ 2 ≤ ((a : ℤ) + (b : ℤ) - 1) ^ 2 := by nlinarith
      have hdsq : 0 ≤ ((b : ℤ) - (a : ℤ)) ^ 2 := sq_nonneg _
      linarith only [h4, hβ_int, hβ_le, hsq, hdsq]
    have ha_le_h : (a : ℤ) ≤ (h : ℤ) := by
      have hsum_int : (a : ℤ) + (b : ℤ) = 2 * (h : ℤ) + 1 := by exact_mod_cast hsum_eq
      have : 2 * a ≤ 2 * h + 1 := by omega
      omega
    have hba : (b : ℤ) - (a : ℤ) = 2 * ((h : ℤ) - (a : ℤ)) + 1 := by
      have hsum_int : (a : ℤ) + (b : ℤ) = 2 * (h : ℤ) + 1 := by exact_mod_cast hsum_eq
      linarith only [hsum_int]
    have hch_eq :
        (a.choose 2 : ℤ) + (b.choose 2 : ℤ) =
          (h : ℤ) ^ 2 + ((h : ℤ) - (a : ℤ)) ^ 2 + ((h : ℤ) - (a : ℤ)) := by
      have hsum_int : (a : ℤ) + (b : ℤ) = 2 * (h : ℤ) + 1 := by exact_mod_cast hsum_eq
      rw [hsum_int, hba] at h4
      linarith only [h4]
    have hdsq : 0 ≤ ((h : ℤ) - (a : ℤ)) ^ 2 := sq_nonneg _
    have hdiff_le : (β : ℤ) - (a.choose 2 : ℤ) - (b.choose 2 : ℤ) ≤ (a : ℤ) - 2 := by
      linarith only [hβ_le, hch_eq, hdsq]
    have ha2 : 2 ≤ a := by omega
    exact ⟨hsum_eq, ha2, by omega⟩

private lemma cutDeficiencyB_le_edgeFinset_induce_pair {V : Type*} [Finite V]
    (G : SimpleGraph V) (hχ : 4 ≤ G.chromaticNumber.toNat)
    (hω : G.cliqueNum < G.chromaticNumber.toNat) (A B : Finset V)
    (hCover : ∀ v : V, v ∈ A ∨ v ∈ B) (hDisj : Disjoint A B)
    (hle : (G.induce (A : Set V)).chromaticNumber.toNat ≤
      (G.induce (B : Set V)).chromaticNumber.toNat) :
    let _ := Classical.propDecidable
    cutDeficiencyB G.chromaticNumber.toNat ≤
      (G.induce (A : Set V)).edgeFinset.card + (G.induce (B : Set V)).edgeFinset.card := by
  classical
  have := Fintype.ofFinite V
  dsimp only
  by_contra! hlt
  set χ : ℕ := G.chromaticNumber.toNat
  set a : ℕ := (G.induce (A : Set V)).chromaticNumber.toNat
  set b : ℕ := (G.induce (B : Set V)).chromaticNumber.toNat
  have hsum : χ ≤ a + b := chromaticNumber_toNat_le_add_of_cover G hCover
  have ha_edge : a.choose 2 ≤ (G.induce (A : Set V)).edgeFinset.card :=
    choose_two_le_card_edgeFinset (G.induce (A : Set V))
  have hb_edge : b.choose 2 ≤ (G.induce (B : Set V)).edgeFinset.card :=
    choose_two_le_card_edgeFinset (G.induce (B : Set V))
  obtain ⟨hsum_eq, ha2, hβ_le⟩ :=
    cutDeficiencyB_arithmetic hχ hsum hle (Nat.add_le_add ha_edge hb_edge) hlt
  have hb2 : 2 ≤ b := ha2.trans hle
  have hmA : (G.induce (A : Set V)).edgeFinset.card ≤ a.choose 2 + a - 2 := by omega
  have hmB : (G.induce (B : Set V)).edgeFinset.card ≤ b.choose 2 + b - 2 := by omega
  obtain ⟨A₀, hA₀, hcA⟩ := exists_critical_clique_of_small_size ha2 rfl hmA
  obtain ⟨B₀, hB₀, hcB⟩ := exists_critical_clique_of_small_size hb2 rfl hmB
  let embA : (A : Set V) ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  let embB : (B : Set V) ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  let A' : Finset V := A₀.map embA
  let B' : Finset V := B₀.map embB
  have hA'_sub : A' ⊆ A := fun x hx ↦ by
    obtain ⟨x₀, _, rfl⟩ := Finset.mem_map.mp hx; exact x₀.2
  have hB'_sub : B' ⊆ B := fun y hy ↦ by
    obtain ⟨y₀, _, rfl⟩ := Finset.mem_map.mp hy; exact y₀.2
  have hDisj' : Disjoint A' B' := hDisj.mono hA'_sub hB'_sub
  have hA'_clique : G.IsClique (A' : Set V) := fun x hx y hy hxy ↦ by
    obtain ⟨x₀, hx₀, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨y₀, hy₀, rfl⟩ := Finset.mem_map.mp hy
    exact SimpleGraph.induce_adj.mp (hA₀.isClique hx₀ hy₀ (ne_of_apply_ne Subtype.val hxy))
  have hB'_clique : G.IsClique (B' : Set V) := fun x hx y hy hxy ↦ by
    obtain ⟨x₀, hx₀, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨y₀, hy₀, rfl⟩ := Finset.mem_map.mp hy
    exact SimpleGraph.induce_adj.mp (hB₀.isClique hx₀ hy₀ (ne_of_apply_ne Subtype.val hxy))
  have hcardU : (A' ∪ B').card = χ := by
    rw [Finset.card_union_of_disjoint hDisj', Finset.card_map, Finset.card_map, hA₀.card_eq,
      hB₀.card_eq, hsum_eq]
  have hnot_clique : ¬ G.IsClique ((A' ∪ B' : Finset V) : Set V) := fun hcl ↦ by
    have hle_ω : (A' ∪ B').card ≤ G.cliqueNum := hcl.card_le_cliqueNum
    omega
  obtain ⟨u, v, hu, hv, hnot_adj⟩ :
      ∃ u v : V, u ∈ A' ∧ v ∈ B' ∧ ¬ G.Adj u v := by
    simp only [SimpleGraph.IsClique, Set.Pairwise, Finset.mem_coe, Finset.mem_union]
      at hnot_clique
    push Not at hnot_clique
    obtain ⟨x, hx, y, hy, hxy_ne, hxy_nadj⟩ := hnot_clique
    rcases hx with hxA | hxB <;> rcases hy with hyA | hyB
    · exact absurd (hA'_clique hxA hyA hxy_ne) hxy_nadj
    · exact ⟨x, y, hxA, hyB, hxy_nadj⟩
    · exact ⟨y, x, hyA, hxB, fun h ↦ hxy_nadj h.symm⟩
    · exact absurd (hB'_clique hxB hyB hxy_ne) hxy_nadj
  obtain ⟨u₀, hu₀, hu₀_val⟩ := Finset.mem_map.mp hu
  obtain ⟨v₀, hv₀, hv₀_val⟩ := Finset.mem_map.mp hv
  obtain ⟨colA⟩ := hcA u₀ hu₀
  obtain ⟨colB⟩ := hcB v₀ hv₀
  have hmemB : ∀ {w : V}, w ∉ A → w ∈ B := fun {w} hwA ↦ (hCover w).resolve_left hwA
  let col : V → Fin (a - 1) ⊕ Fin (b - 1) ⊕ Unit := fun w ↦
    if hw : w = u ∨ w = v then Sum.inr (Sum.inr ())
    else if hwA : w ∈ A then
      Sum.inl (colA ⟨⟨w, hwA⟩, fun h ↦ hw (Or.inl (hu₀_val ▸ congrArg Subtype.val h))⟩)
    else
      Sum.inr (Sum.inl
        (colB ⟨⟨w, hmemB hwA⟩, fun h ↦ hw (Or.inr (hv₀_val ▸ congrArg Subtype.val h))⟩))
  have hvalid : ∀ {x y : V}, G.Adj x y → col x ≠ col y := fun {x y} hxy ↦ by
    by_cases hx : x = u ∨ x = v <;> by_cases hy : y = u ∨ y = v
    · rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact absurd hxy (G.loopless.irrefl _)
      · exact absurd hxy hnot_adj
      · exact absurd hxy.symm hnot_adj
      · exact absurd hxy (G.loopless.irrefl _)
    · simp [col, hx, hy]; split_ifs <;> simp
    · simp [col, hx, hy]; split_ifs <;> simp
    · by_cases hxA : x ∈ A <;> by_cases hyA : y ∈ A
      · simp only [col, hx, hy, ↓reduceDIte, hxA, hyA, ne_eq, Sum.inl.injEq]
        exact colA.valid hxy
      · simp [col, hx, hy, hxA, hyA]
      · simp [col, hx, hy, hxA, hyA]
      · simp only [col, hx, hy, ↓reduceDIte, hxA, hyA, ne_eq, Sum.inr.injEq, Sum.inl.injEq]
        exact colB.valid hxy
  have hcard_col : Fintype.card (Fin (a - 1) ⊕ Fin (b - 1) ⊕ Unit) = χ - 1 := by
    simp [Fintype.card_sum, Fintype.card_fin]; omega
  have hchi_le : G.chromaticNumber ≤ ((χ - 1 : ℕ) : ℕ∞) :=
    (hcard_col ▸ (SimpleGraph.Coloring.mk col hvalid).colorable).chromaticNumber_le
  rw [← chromaticNumber_eq_cast_toNat G] at hchi_le
  have hnat_le : χ ≤ χ - 1 := Nat.cast_le.mp hchi_le
  omega

/-- **Claim 2**: for any finite simple graph `G` with `χ ≥ 4`,
`ω < χ`, and any vertex subset `X`, the cut deficiency satisfies
`B_χ ≤ |E(G[X])| + |E(G[Xᶜ])|`. -/
theorem cutDeficiencyB_le_edgeFinset_induce_add {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hχ : 4 ≤ G.chromaticNumber.toNat)
    (hω : G.cliqueNum < G.chromaticNumber.toNat) (X : Finset V)
    [DecidableRel (G.induce (X : Set V)).Adj]
    [DecidableRel (G.induce ((Xᶜ : Finset V) : Set V)).Adj] :
    cutDeficiencyB G.chromaticNumber.toNat ≤
      (G.induce (X : Set V)).edgeFinset.card +
        (G.induce ((Xᶜ : Finset V) : Set V)).edgeFinset.card := by
  have hcov₁ : ∀ v : V, v ∈ X ∨ v ∈ Xᶜ := fun v ↦ by
    by_cases hv : v ∈ X <;> simp [hv]
  have hcov₂ : ∀ v : V, v ∈ Xᶜ ∨ v ∈ X := fun v ↦ (hcov₁ v).symm
  rcases le_total (G.induce (X : Set V)).chromaticNumber.toNat
      (G.induce ((Xᶜ : Finset V) : Set V)).chromaticNumber.toNat with hab | hba
  · convert cutDeficiencyB_le_edgeFinset_induce_pair G hχ hω X Xᶜ hcov₁ disjoint_compl_right hab
  · rw [add_comm]
    convert cutDeficiencyB_le_edgeFinset_induce_pair G hχ hω Xᶜ X hcov₂ disjoint_compl_left hba

/-- **Claim 2 (`\label{lem:maxcut-deficiency}`, edge-subtraction form)**: for any finite simple
graph `G` with `χ ≥ 4`, `ω < χ`, and any vertex subset `X`,
`B_χ ≤ |E(G)| - |E(G[X, Xᶜ])|`. -/
theorem cutDeficiencyB_le_card_sub_between {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hχ : 4 ≤ G.chromaticNumber.toNat)
    (hω : G.cliqueNum < G.chromaticNumber.toNat) (X : Finset V)
    [DecidableRel (G.between (X : Set V) (X : Set V)ᶜ).Adj] :
    cutDeficiencyB G.chromaticNumber.toNat ≤
      G.edgeFinset.card - (G.between (X : Set V) (X : Set V)ᶜ).edgeFinset.card := by
  have hpart := @card_edgeFinset_eq_between_add_induce_compl V _ (Classical.decEq V) G _ X _
    (Classical.decRel _) (Classical.decRel _)
  have hle := @cutDeficiencyB_le_edgeFinset_induce_add V _ (Classical.decEq V) G hχ hω X
    (Classical.decRel _) (Classical.decRel _)
  omega

end ClaimTwo

section ClaimThree

/-- **Claim 3**: for any finite simple graph `G` with `χ ≥ 4`
and `ω < χ`, there exists an integer `a ≥ 2` such that
`(χ - 1) * a + (χ - 3) ≤ 2 * (|E(G)| - C(χ, 2))` and
`χ - 1 + (χ - 3) / (χ + a) ≤ λ₁(G)`. -/
theorem exists_critical_estimates {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hχ : 4 ≤ G.chromaticNumber.toNat)
    (hω : G.cliqueNum < G.chromaticNumber.toNat) :
    ∃ a : ℕ, 2 ≤ a ∧
      (G.chromaticNumber.toNat - 1) * a + (G.chromaticNumber.toNat - 3) ≤
        2 * (G.edgeFinset.card - G.chromaticNumber.toNat.choose 2) ∧
      ((G.chromaticNumber.toNat : ℝ) - 1 +
        ((G.chromaticNumber.toNat : ℝ) - 3) / ((G.chromaticNumber.toNat : ℝ) + (a : ℝ)) ≤
        G.adjSpectralRadius) := by
  classical
  set χ : ℕ := G.chromaticNumber.toNat
  have hchi_eq : G.chromaticNumber = (χ : ℕ∞) := (chromaticNumber_eq_cast_toNat G).symm
  obtain ⟨S, hS⟩ :=
    SimpleGraph.exists_induce_isVertexCritical_of_le_chromaticNumber hchi_eq.symm.le
  have hne : G.induce S ≠ ⊤ := by
    intro htop
    have hS_chi : (G.induce S).chromaticNumber = (χ : ℕ∞) := hS.chromaticNumber_eq
    rw [htop, SimpleGraph.chromaticNumber_top] at hS_chi
    have hcardS : Fintype.card S = χ := Nat.cast_injective hS_chi
    have hcl : G.IsClique (S.toFinset : Set V) := fun x hx y hy hxy ↦ by
      rw [Finset.mem_coe, Set.mem_toFinset] at hx hy
      have hadj : (G.induce S).Adj ⟨x, hx⟩ ⟨y, hy⟩ := by
        rw [htop]; exact ne_of_apply_ne Subtype.val hxy
      exact SimpleGraph.induce_adj.mp hadj
    have hle_ω : S.toFinset.card ≤ G.cliqueNum := hcl.card_le_cliqueNum
    have hfin_card : S.toFinset.card = χ := by simpa using hcardS
    omega
  have hcard_ge : χ + 2 ≤ Fintype.card S :=
    card_ge_add_two_of_isVertexCritical hS (by omega) hne
  refine ⟨Fintype.card S - χ, by omega, ?_, ?_⟩
  · have hdirac := dirac_size_bound hS hχ hne
    have hedge := card_edgeFinset_induce_le G S
    have hchoose_le : χ.choose 2 ≤ G.edgeFinset.card := choose_two_le_card_edgeFinset G
    have htwo_choose : 2 * χ.choose 2 = χ * (χ - 1) := by
      rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self χ).two_dvd]
    have hcard_eq : Fintype.card S = χ + (Fintype.card S - χ) := by omega
    rw [hcard_eq, mul_add, mul_comm (χ - 1) χ, ← htwo_choose] at hdirac
    omega
  · have : Nonempty S := Fintype.card_pos_iff.mp (by omega)
    have hdirac := dirac_size_bound hS hχ hne
    have havg := two_mul_card_edgeFinset_div_card_le_adjSpectralRadius (G.induce S)
    have hsub := adjSpectralRadius_induce_le G S
    have hS_pos : (0 : ℝ) < (Fintype.card S : ℝ) := Nat.cast_pos.mpr (by omega)
    have hS_cast : (Fintype.card S : ℝ) = (χ : ℝ) + ((Fintype.card S - χ : ℕ) : ℝ) := by
      exact_mod_cast (by omega : Fintype.card S = χ + (Fintype.card S - χ))
    have hdirac_real :
        ((χ : ℝ) - 1) * (Fintype.card S : ℝ) + ((χ : ℝ) - 3) ≤
          2 * ((G.induce S).edgeFinset.card : ℝ) := by
      have h1 : 1 ≤ χ := by omega
      have h3 : 3 ≤ χ := by omega
      have hreal : (((χ - 1) * Fintype.card S + (χ - 3) : ℕ) : ℝ) ≤
          ((2 * (G.induce S).edgeFinset.card : ℕ) : ℝ) := by exact_mod_cast hdirac
      push_cast [Nat.cast_sub h1, Nat.cast_sub h3] at hreal
      exact hreal
    have hdiv : (χ : ℝ) - 1 + ((χ : ℝ) - 3) / ((χ : ℝ) + ((Fintype.card S - χ : ℕ) : ℝ)) ≤
        2 * ((G.induce S).edgeFinset.card : ℝ) / (Fintype.card S : ℝ) := by
      rw [← hS_cast, le_div_iff₀ hS_pos, add_mul, div_mul_cancel₀ _ hS_pos.ne']
      exact hdirac_real
    exact hdiv.trans (havg.trans hsub)

end ClaimThree

end Papers.arxiv_2608_03271
