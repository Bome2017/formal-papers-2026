module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mindaugas Bloznelis, "On the strength of
   connectedness of unions of random graphs", arXiv:2602.02166,
   https://arxiv.org/abs/2602.02166. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_02166.Expansion.BasicSubgraphs

import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Fintype.Perm

/-!
# Uniform-Permutation Cut Expansion Bounds

This module proves the uniform-permutation cut-connection lower bounds for basic graphs and
arbitrary finite simple graphs on `Fin n` via Bonferroni second-moment inclusion-exclusion.

## Main declarations

* **Basic graph and arbitrary graph cut bounds**: `probReal_connectsSets_basicGraph`,
  `probReal_connectsSets_of_ge_two`, `probReal_connectsSets_of_minDeg_pos`,
  `probReal_connectsSets_clipped`, `probReal_connectsSets_ge_singleEdge`.

## Source correspondence

Source file: `connect_general_2026-02-11.tex`

* Section 3.2 (`Lemma \ref{basic}`, `Lemma \ref{2025-11-20+8}`, and deterministic permutation
  reduction): `probReal_connectsSets_basicGraph`, `probReal_connectsSets_of_ge_two`,
  `probReal_connectsSets_of_minDeg_pos`, `probReal_connectsSets_clipped`,
  `probReal_connectsSets_ge_singleEdge`.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped Finset

namespace Papers.arxiv_2602_02166

/-! ### 3. Random Basic Subgraphs, Lemma `basic`, and Corollary `r_basic` -/

section ExpansionInequalities

private def isEdgeCross {V : Type*} (S : Finset V) (g : Fin 2 ↪ V) : Prop :=
  (g 0 ∈ S ∧ g 1 ∉ S) ∨ (g 1 ∈ S ∧ g 0 ∉ S)

private def isCherryCross {V : Type*} (S : Finset V) (g : Fin 3 ↪ V) : Prop :=
  ¬ (∀ t, g t ∈ S) ∧ ¬ (∀ t, g t ∉ S)

private lemma card_isEdgeCross {V : Type*} [Fintype V] (S : Finset V) :
    Nat.card {g : Fin 2 ↪ V | isEdgeCross S g} =
      2 * S.card * (Fintype.card V - S.card) := by
  classical
  let e : {g : Fin 2 ↪ V | isEdgeCross S g} ≃
      (S × {x : V // x ∉ S}) ⊕ ({x : V // x ∉ S} × S) :=
    { toFun := fun ⟨g, hg⟩ ↦
        if h0 : g 0 ∈ S then
          Sum.inl (⟨g 0, h0⟩, ⟨g 1, by
            rcases hg with ⟨_, h1⟩ | ⟨_, h0'⟩
            · exact h1
            · exact (h0' h0).elim⟩)
        else
          Sum.inr (⟨g 0, h0⟩, ⟨g 1, by
            rcases hg with ⟨h0', _⟩ | ⟨h1, _⟩
            · exact (h0 h0').elim
            · exact h1⟩)
      invFun := Sum.elim
        (fun ⟨u, v⟩ ↦ ⟨⟨![u.1, v.1], fun a b hab ↦ by
          have hne : u.1 ≠ v.1 := fun h ↦ v.2 (h ▸ u.2)
          fin_cases a <;> fin_cases b
          · exact rfl
          · exact absurd hab hne
          · exact absurd hab.symm hne
          · exact rfl⟩, Or.inl ⟨u.2, v.2⟩⟩)
        (fun ⟨u, v⟩ ↦ ⟨⟨![u.1, v.1], fun a b hab ↦ by
          have hne : u.1 ≠ v.1 := fun h ↦ u.2 (h.symm ▸ v.2)
          fin_cases a <;> fin_cases b
          · exact rfl
          · exact absurd hab hne
          · exact absurd hab.symm hne
          · exact rfl⟩, Or.inr ⟨v.2, u.2⟩⟩)
      left_inv := fun ⟨g, _⟩ ↦ by
        by_cases h0 : g 0 ∈ S <;>
          · simp only [h0, ↓reduceDIte, Sum.elim_inl, Sum.elim_inr]
            apply Subtype.ext; ext i; fin_cases i <;> rfl
      right_inv := fun x ↦ by
        rcases x with ⟨u, v⟩ | ⟨u, v⟩
        · dsimp; split_ifs with h0
          · rfl
          · exact (h0 u.2).elim
        · dsimp; split_ifs with h0
          · exact (u.2 h0).elim
          · rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_prod,
    Fintype.card_prod, Fintype.card_subtype_compl, Fintype.card_coe]; ring

private lemma descFactorial_three_cast (x : ℕ) :
    (x.descFactorial 3 : ℤ) = (x : ℤ) * ((x : ℤ) - 1) * ((x : ℤ) - 2) := by
  rcases x with _ | _ | _ | x
  · simp
  · simp
  · simp
  · simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, mul_one, Nat.sub_zero]
    zify [show 2 ≤ x + 3 by omega, show 1 ≤ x + 3 by omega]; ring

private lemma card_isCherryCross {V : Type*} [Fintype V] (S : Finset V)
    (hV : 2 ≤ Fintype.card V) :
    Nat.card {g : Fin 3 ↪ V | isCherryCross S g} =
      3 * S.card * (Fintype.card V - S.card) * (Fintype.card V - 2) := by
  classical
  let allIn : Finset (Fin 3 ↪ V) := Finset.univ.filter fun g ↦ ∀ t, g t ∈ S
  let allOut : Finset (Fin 3 ↪ V) := Finset.univ.filter fun g ↦ ∀ t, g t ∉ S
  have hdisj : Disjoint allIn allOut := Finset.disjoint_left.mpr fun g h1 h2 ↦
    (Finset.mem_filter.mp h2).2 0 ((Finset.mem_filter.mp h1).2 0)
  have hallIn : allIn.card = S.card.descFactorial 3 := by
    let e : allIn ≃ (Fin 3 ↪ S) :=
      { toFun := fun ⟨g, hg⟩ ↦ ⟨fun t ↦ ⟨g t, (Finset.mem_filter.mp hg).2 t⟩,
          fun _ _ h ↦ g.injective (congrArg Subtype.val h)⟩
        invFun := fun g ↦ ⟨g.trans (Function.Embedding.subtype _),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun t ↦ (g t).2⟩⟩
        left_inv := fun ⟨_, _⟩ ↦ Subtype.ext (by ext _; rfl)
        right_inv := fun _ ↦ by ext _; rfl }
    rw [← Fintype.card_coe, Fintype.card_congr e, Fintype.card_embedding_eq, Fintype.card_coe,
      Fintype.card_fin]
  have hallOut : allOut.card = (Fintype.card V - S.card).descFactorial 3 := by
    let e : allOut ≃ (Fin 3 ↪ {x : V // x ∉ S}) :=
      { toFun := fun ⟨g, hg⟩ ↦ ⟨fun t ↦ ⟨g t, (Finset.mem_filter.mp hg).2 t⟩,
          fun _ _ h ↦ g.injective (congrArg Subtype.val h)⟩
        invFun := fun g ↦ ⟨g.trans (Function.Embedding.subtype _),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun t ↦ (g t).2⟩⟩
        left_inv := fun ⟨_, _⟩ ↦ Subtype.ext (by ext _; rfl)
        right_inv := fun _ ↦ by ext _; rfl }
    rw [← Fintype.card_coe, Fintype.card_congr e, Fintype.card_embedding_eq,
      Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_fin]
  have hfilt : Finset.univ.filter (isCherryCross S) = Finset.univ \ (allIn ∪ allOut) := by
    ext g; simp [isCherryCross, allIn, allOut]
  have hcard_eq : Nat.card {g : Fin 3 ↪ V | isCherryCross S g} =
      (Fintype.card V).descFactorial 3 -
        (S.card.descFactorial 3 + (Fintype.card V - S.card).descFactorial 3) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    change (Finset.univ.filter (isCherryCross S)).card = _
    rw [hfilt, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Fintype.card_embedding_eq, Fintype.card_fin, Finset.card_union_of_disjoint hdisj,
      hallIn, hallOut]
  have hle : S.card.descFactorial 3 + (Fintype.card V - S.card).descFactorial 3 ≤
      (Fintype.card V).descFactorial 3 := by
    rw [← hallIn, ← hallOut, ← Finset.card_union_of_disjoint hdisj]
    simpa [Fintype.card_embedding_eq] using (allIn ∪ allOut).card_le_univ
  have hS : S.card ≤ Fintype.card V := S.card_le_univ
  rw [hcard_eq]
  zify [hle, hS, hV]
  rw [descFactorial_three_cast, descFactorial_three_cast, descFactorial_three_cast,
    Nat.cast_sub hS]
  ring

private lemma card_emb_add_pair {a b n : ℕ} (P₁ : (Fin a ↪ Fin n) → Prop)
    (P₂ : (Fin b ↪ Fin n) → Prop) (M : ℝ)
    (hfib : ∀ g₁ : Fin a ↪ Fin n, P₁ g₁ →
      let U : Finset (Fin n) := Finset.univ.image g₁
      (Nat.card {g₂ : Fin b ↪ {x : Fin n // x ∉ U} |
        P₂ (g₂.trans (Function.Embedding.subtype _))} : ℝ) ≤ M) :
    (Nat.card {g : Fin (a + b) ↪ Fin n |
      P₁ ((Fin.castAddEmb b).trans g) ∧ P₂ ((Fin.natAddEmb a).trans g)} : ℝ) ≤
      (Nat.card {g₁ : Fin a ↪ Fin n | P₁ g₁} : ℝ) * M := by
  classical
  let Φ : (Fin (a + b) ↪ Fin n) → (Fin a ↪ Fin n) := fun g ↦ (Fin.castAddEmb b).trans g
  let S : Finset (Fin (a + b) ↪ Fin n) :=
    Finset.univ.filter fun g ↦ P₁ (Φ g) ∧ P₂ ((Fin.natAddEmb a).trans g)
  let T : Finset (Fin a ↪ Fin n) := Finset.univ.filter P₁
  have hS : (Nat.card {g : Fin (a + b) ↪ Fin n |
      P₁ ((Fin.castAddEmb b).trans g) ∧ P₂ ((Fin.natAddEmb a).trans g)} : ℝ) = S.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]; rfl
  have hT : (Nat.card {g₁ : Fin a ↪ Fin n | P₁ g₁} : ℝ) = T.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]; rfl
  rw [hS, hT, Finset.card_eq_sum_card_fiberwise (f := Φ) (t := T)
    (fun g hg ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hg).2.1⟩),
    Nat.cast_sum]
  calc ∑ g₁ ∈ T, ((S.filter fun g ↦ Φ g = g₁).card : ℝ)
      ≤ ∑ _ ∈ T, M := by
        refine Finset.sum_le_sum fun g₁ hg₁ ↦ ?_
        let U : Finset (Fin n) := Finset.univ.image g₁
        let e : (S.filter fun g ↦ Φ g = g₁) ≃
            {g₂ : Fin b ↪ {x : Fin n // x ∉ U} |
              P₂ (g₂.trans (Function.Embedding.subtype _))} :=
          { toFun := fun ⟨g, hg⟩ ↦
              have hg' := Finset.mem_filter.mp hg
              let g₂ : Fin b ↪ {x : Fin n // x ∉ U} :=
                ⟨fun j ↦ ⟨g (Fin.natAdd a j), fun hx ↦ by
                    simp only [U, Finset.mem_image, Finset.mem_univ, true_and] at hx
                    obtain ⟨i, hi⟩ := hx
                    have h1 : g (Fin.castAdd b i) = g₁ i := DFunLike.congr_fun hg'.2 i
                    have hv := congrArg Fin.val (g.injective (h1.trans hi).symm)
                    simp at hv; omega⟩,
                  fun _ _ h ↦ Fin.ext (by
                    have := congrArg Fin.val (g.injective (congrArg Subtype.val h))
                    simp at this; omega)⟩
              ⟨g₂, (Finset.mem_filter.mp hg'.1).2.2⟩
            invFun := fun ⟨g₂, hg₂⟩ ↦
              let g' : Fin (a + b) ↪ Fin n :=
                ⟨Fin.addCases g₁ (fun j ↦ (g₂ j).1), fun x y hxy ↦ by
                  refine Fin.addCases (m := a) (n := b)
                    (fun i ↦ Fin.addCases (m := a) (n := b)
                      (fun i' h ↦ congrArg (Fin.castAdd b) (g₁.injective (by simpa using h)))
                      (fun j' h ↦ False.elim ((g₂ j').2 (Finset.mem_image.mpr
                        ⟨i, Finset.mem_univ _, by
                          simpa only [Fin.addCases_left, Fin.addCases_right] using h⟩))) y)
                    (fun j ↦ Fin.addCases (m := a) (n := b)
                      (fun i' h ↦ False.elim ((g₂ j).2 (Finset.mem_image.mpr
                        ⟨i', Finset.mem_univ _, by
                          simpa only [Fin.addCases_right, Fin.addCases_left] using h.symm⟩)))
                      (fun j' h ↦ congrArg (Fin.natAdd a) (g₂.injective (Subtype.ext
                        (by simpa only [Fin.addCases_right] using h)))) y) x hxy⟩
              have hl : (Fin.castAddEmb b).trans g' = g₁ := by
                apply Function.Embedding.ext; intro i
                change Fin.addCases (⇑g₁) (fun j ↦ (g₂ j).1) (Fin.castAdd b i) = g₁ i
                exact Fin.addCases_left i
              have hr : (Fin.natAddEmb a).trans g' = g₂.trans (Function.Embedding.subtype _) := by
                apply Function.Embedding.ext; intro j
                change Fin.addCases (⇑g₁) (fun j ↦ (g₂ j).1) (Fin.natAdd a j) = (g₂ j).1
                exact Fin.addCases_right j
              ⟨g', Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                ⟨by rw [show Φ g' = g₁ from hl]; exact (Finset.mem_filter.mp hg₁).2,
                  by rw [hr]; exact hg₂⟩⟩, hl⟩⟩
            left_inv := fun ⟨g, hg⟩ ↦ by
              apply Subtype.ext; apply Function.Embedding.ext; intro k
              dsimp only
              refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
              · have hΦ : (Fin.castAddEmb b).trans g = g₁ := (Finset.mem_filter.mp hg).2
                change Fin.addCases (⇑g₁) (fun j ↦ g (Fin.natAdd a j)) (Fin.castAdd b i) =
                  g (Fin.castAdd b i)
                rw [Fin.addCases_left]; exact (DFunLike.congr_fun hΦ i).symm
              · change Fin.addCases (⇑g₁) (fun j ↦ g (Fin.natAdd a j)) (Fin.natAdd a j) =
                  g (Fin.natAdd a j)
                exact Fin.addCases_right j
            right_inv := fun ⟨g₂, _⟩ ↦ by
              apply Subtype.ext; apply Function.Embedding.ext; intro j; apply Subtype.ext
              change Fin.addCases (⇑g₁) (fun j ↦ (g₂ j).1) (Fin.natAdd a j) = (g₂ j).1
              exact Fin.addCases_right j }
        rw [← Fintype.card_coe, Fintype.card_congr e, ← Nat.card_eq_fintype_card]
        exact hfib g₁ (Finset.mem_filter.mp hg₁).2
    _ = (T.card : ℝ) * M := by rw [Finset.sum_const, nsmul_eq_mul]

private lemma bonf_union_probReal {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (E : ι → Set α) (hE : ∀ i, MeasurableSet (E i)) :
    μ.real (⋃ i, E i) ≥
      (∑ i, μ.real (E i)) - (1 / 2 : ℝ) * ∑ i, ∑ j ∈ Finset.univ.erase i, μ.real (E i ∩ E j) := by
  let fUnion : α → ℝ := (⋃ i, E i).indicator (fun _ ↦ 1)
  let fSingle : α → ℝ := fun x ↦ ∑ i, (E i).indicator (fun _ ↦ 1) x
  let fPair : α → ℝ := fun x ↦ (1 / 2 : ℝ) * ∑ i, ∑ j ∈ Finset.univ.erase i,
    (E i ∩ E j).indicator (fun _ ↦ 1) x
  have hpt : ∀ x, fSingle x - fPair x ≤ fUnion x := fun x ↦ by
    classical
    let s := Finset.univ.filter fun i ↦ x ∈ E i
    have hfS : fSingle x = (s.card : ℝ) := by simp [fSingle, s, Set.indicator_apply]
    have hsum : (∑ i : ι, ∑ j ∈ Finset.univ.erase i, (E i ∩ E j).indicator (fun _ ↦ (1 : ℝ)) x) =
        (s.card : ℝ) * ((s.card : ℝ) - 1) := by
      have h1 : ∀ i : ι, (∑ j ∈ Finset.univ.erase i,
            (E i ∩ E j).indicator (fun _ ↦ (1 : ℝ)) x) =
          if i ∈ s then ((s.erase i).card : ℝ) else 0 := fun i ↦ by
        by_cases hi : x ∈ E i
        · have his : i ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
          simp only [his, ↓reduceIte]
          have heq : Finset.sum (Finset.univ.erase i)
              (fun j ↦ (E i ∩ E j).indicator (fun _ ↦ (1 : ℝ)) x) =
              ∑ j ∈ Finset.univ.erase i, if x ∈ E j then (1 : ℝ) else 0 :=
            Finset.sum_congr rfl fun j _ ↦ by by_cases hj : x ∈ E j <;> simp [hi, hj]
          rw [heq, ← Finset.sum_filter]
          have hfilt : (Finset.univ.erase i).filter (fun j ↦ x ∈ E j) = s.erase i := by
            ext j; simp only [s, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and]
            tauto
          rw [hfilt, Finset.sum_const, nsmul_eq_mul, mul_one]
        · have his : i ∉ s := by simp [s, hi]
          simp only [his, ↓reduceIte]
          exact Finset.sum_eq_zero fun j _ ↦ by simp [hi]
      simp_rw [h1, ← Finset.sum_filter]
      rw [show Finset.univ.filter (fun i ↦ i ∈ s) = s from by ext i; simp]
      have hconst : ∑ i ∈ s, ((s.erase i).card : ℝ) = ∑ _ ∈ s, ((s.card : ℝ) - 1) :=
        Finset.sum_congr rfl fun i hi ↦ by
          rw [Finset.card_erase_of_mem hi, Nat.cast_sub (Finset.card_pos.mpr ⟨i, hi⟩), Nat.cast_one]
      rw [hconst, Finset.sum_const, nsmul_eq_mul]
    have hfP : fPair x = (1 / 2 : ℝ) * (s.card : ℝ) * ((s.card : ℝ) - 1) := by
      dsimp only [fPair]; rw [hsum]; ring
    have hfU : fUnion x = if 0 < s.card then 1 else 0 := by
      by_cases hx : ∃ i, x ∈ E i
      · have hpos : 0 < s.card := Finset.card_pos.mpr
          ⟨hx.choose, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx.choose_spec⟩⟩
        simp [fUnion, hx, hpos]
      · have h0 : s.card = 0 := Finset.card_eq_zero.mpr
          (Finset.filter_eq_empty_iff.mpr fun i _ hi ↦ hx ⟨i, hi⟩)
        simp [fUnion, hx, h0]
    rw [hfS, hfP, hfU]
    rcases s.card with _ | _ | m
    · norm_num
    · norm_num
    · simp only [Nat.zero_lt_succ, ↓reduceIte]
      have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      push_cast; nlinarith
  have hiU : Integrable fUnion μ := (integrable_const (1 : ℝ)).indicator (MeasurableSet.iUnion hE)
  have hiS : Integrable fSingle μ := integrable_finsetSum _ fun i _ ↦
    (integrable_const (1 : ℝ)).indicator (hE i)
  have hiP : Integrable fPair μ :=
    (integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
      (integrable_const (1 : ℝ)).indicator ((hE i).inter (hE j))).const_mul _
  have hle := integral_mono (hiS.sub hiP) hiU hpt
  change ∫ x, (fSingle x - fPair x) ∂μ ≤ _ at hle
  rw [integral_sub hiS hiP] at hle
  have hIU : ∫ x, fUnion x ∂μ = μ.real (⋃ i, E i) := by
    rw [integral_indicator (MeasurableSet.iUnion hE), setIntegral_const, smul_eq_mul, mul_one]
  have hIS : ∫ x, fSingle x ∂μ = ∑ i, μ.real (E i) := by
    rw [integral_finsetSum _ fun i _ ↦ (integrable_const (1 : ℝ)).indicator (hE i)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_indicator (hE i), setIntegral_const, smul_eq_mul, mul_one]
  have hIP : ∫ x, fPair x ∂μ =
      (1 / 2 : ℝ) * ∑ i, ∑ j ∈ Finset.univ.erase i, μ.real (E i ∩ E j) := by
    rw [integral_const_mul, integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
      (integrable_const (1 : ℝ)).indicator ((hE i).inter (hE j))]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum _ fun j _ ↦ (integrable_const (1 : ℝ)).indicator ((hE i).inter (hE j))]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_indicator ((hE i).inter (hE j)), setIntegral_const, smul_eq_mul, mul_one]
  linarith

private lemma pair_ratio_le_one {n r k₁ : ℕ} (hn : 6 * r ≤ n) (hr : 3 ≤ r)
    (hk₁ : k₁ = 1 ∨ k₁ = 2) :
    ((r - k₁ : ℕ) : ℝ) * ((n - r - (3 - k₁) : ℕ) : ℝ) / (((n - 3 : ℕ) : ℝ) * ((n - 4 : ℕ) : ℝ)) ≤
      (r : ℝ) * ((n : ℝ) - r) / ((n : ℝ) * ((n : ℝ) - 1)) := by
  have hn18 : 18 ≤ n := by omega
  have hnR : (18 : ℝ) ≤ n := by exact_mod_cast hn18
  have hrR : (3 : ℝ) ≤ r := by exact_mod_cast hr
  have hden1 : (0 : ℝ) < ((n - 3 : ℕ) : ℝ) * ((n - 4 : ℕ) : ℝ) := by
    push_cast [Nat.cast_sub (by omega : 3 ≤ n), Nat.cast_sub (by omega : 4 ≤ n)]
    exact mul_pos (by linarith) (by linarith)
  have hden2 : (0 : ℝ) < (n : ℝ) * ((n : ℝ) - 1) := mul_pos (by linarith) (by linarith)
  rw [div_le_div_iff₀ hden1 hden2]
  push_cast [Nat.cast_sub (by omega : k₁ ≤ r), Nat.cast_sub (by omega : 3 - k₁ ≤ n - r),
    Nat.cast_sub (by omega : r ≤ n), Nat.cast_sub (by omega : 3 ≤ n),
    Nat.cast_sub (by omega : 4 ≤ n)]
  have h6r : (0 : ℝ) ≤ (n : ℝ) - 6 * r := by
    have : 6 * (r : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hnr : (0 : ℝ) ≤ (n : ℝ) - r := by linarith
  have hn1 : (0 : ℝ) ≤ (n : ℝ) - 1 := by linarith
  rcases hk₁ with rfl | rfl
  · norm_num
    have hdiff : (r : ℝ) * ((n : ℝ) - r) * (((n : ℝ) - 3) * ((n : ℝ) - 4)) -
        ((r : ℝ) - 1) * ((n : ℝ) - r - 2) * ((n : ℝ) * ((n : ℝ) - 1)) =
        ((n : ℝ) - r) * (((n : ℝ) - 6 * r) * ((n : ℝ) - 1) + 6 * r) +
          2 * ((r : ℝ) - 1) * (n : ℝ) * ((n : ℝ) - 1) := by ring
    have hnonneg : 0 ≤ ((n : ℝ) - r) * (((n : ℝ) - 6 * r) * ((n : ℝ) - 1) + 6 * r) +
        2 * ((r : ℝ) - 1) * (n : ℝ) * ((n : ℝ) - 1) := by
      have hp1 : 0 ≤ ((n : ℝ) - 6 * r) * ((n : ℝ) - 1) + 6 * r :=
        add_nonneg (mul_nonneg h6r hn1) (by linarith)
      have hp2 : 0 ≤ 2 * ((r : ℝ) - 1) * (n : ℝ) * ((n : ℝ) - 1) := by
        exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by linarith)) hn1
      exact add_nonneg (mul_nonneg hnr hp1) hp2
    linarith
  · norm_num
    have h3r : (0 : ℝ) ≤ (n : ℝ) - 3 * r := by linarith
    have hdiff : (r : ℝ) * ((n : ℝ) - r) * (((n : ℝ) - 3) * ((n : ℝ) - 4)) -
        ((r : ℝ) - 2) * ((n : ℝ) - r - 1) * ((n : ℝ) * ((n : ℝ) - 1)) =
        ((n : ℝ) - r) * (2 * (((n : ℝ) - 3 * r) * ((n : ℝ) - 1) + 3 * r)) +
          ((r : ℝ) - 2) * (n : ℝ) * ((n : ℝ) - 1) := by ring
    have hnonneg : 0 ≤ ((n : ℝ) - r) * (2 * (((n : ℝ) - 3 * r) * ((n : ℝ) - 1) + 3 * r)) +
        ((r : ℝ) - 2) * (n : ℝ) * ((n : ℝ) - 1) := by
      have hp1 : 0 ≤ 2 * (((n : ℝ) - 3 * r) * ((n : ℝ) - 1) + 3 * r) :=
        mul_nonneg (by norm_num) (add_nonneg (mul_nonneg h3r hn1) (by linarith))
      have hp2 : 0 ≤ ((r : ℝ) - 2) * (n : ℝ) * ((n : ℝ) - 1) :=
        mul_nonneg (mul_nonneg (by linarith) (by linarith)) hn1
      exact add_nonneg (mul_nonneg hnr hp1) hp2
    linarith

private lemma pair_edge_ratio_le_one {n r : ℕ} (hn : 4 * r ≤ n) (hr : 3 ≤ r) :
    ((r - 1 : ℕ) : ℝ) * ((n - r - 1 : ℕ) : ℝ) / (((n - 2 : ℕ) : ℝ) * ((n - 3 : ℕ) : ℝ)) ≤
      (r : ℝ) * ((n : ℝ) - r) / ((n : ℝ) * ((n : ℝ) - 1)) := by
  have hn12 : 12 ≤ n := by omega
  have hnR : (12 : ℝ) ≤ n := by exact_mod_cast hn12
  have hrR : (3 : ℝ) ≤ r := by exact_mod_cast hr
  have hden1 : (0 : ℝ) < ((n - 2 : ℕ) : ℝ) * ((n - 3 : ℕ) : ℝ) := by
    push_cast [Nat.cast_sub (by omega : 2 ≤ n), Nat.cast_sub (by omega : 3 ≤ n)]
    exact mul_pos (by linarith) (by linarith)
  have hden2 : (0 : ℝ) < (n : ℝ) * ((n : ℝ) - 1) := mul_pos (by linarith) (by linarith)
  rw [div_le_div_iff₀ hden1 hden2]
  push_cast [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_sub (by omega : 1 ≤ n - r),
    Nat.cast_sub (by omega : r ≤ n), Nat.cast_sub (by omega : 2 ≤ n),
    Nat.cast_sub (by omega : 3 ≤ n)]
  have h4r : (0 : ℝ) ≤ (n : ℝ) - 4 * r := by
    have : 4 * (r : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hdiff : (r : ℝ) * ((n : ℝ) - r) * (((n : ℝ) - 2) * ((n : ℝ) - 3)) -
      ((r : ℝ) - 1) * ((n : ℝ) - r - 1) * ((n : ℝ) * ((n : ℝ) - 1)) =
      ((n : ℝ) - r) * (((n : ℝ) - 4 * r) * ((n : ℝ) - 1) + 2 * r) +
        ((r : ℝ) - 1) * (n : ℝ) * ((n : ℝ) - 1) := by ring
  have hnonneg : 0 ≤ ((n : ℝ) - r) * (((n : ℝ) - 4 * r) * ((n : ℝ) - 1) + 2 * r) +
      ((r : ℝ) - 1) * (n : ℝ) * ((n : ℝ) - 1) := by
    have hnr : (0 : ℝ) ≤ (n : ℝ) - r := by linarith
    have hn1 : (0 : ℝ) ≤ (n : ℝ) - 1 := by linarith
    have hp1 : 0 ≤ ((n : ℝ) - 4 * r) * ((n : ℝ) - 1) + 2 * r :=
      add_nonneg (mul_nonneg h4r hn1) (by linarith)
    have hp2 : 0 ≤ ((r : ℝ) - 1) * (n : ℝ) * ((n : ℝ) - 1) :=
      mul_nonneg (mul_nonneg (by linarith) (by linarith)) hn1
    exact add_nonneg (mul_nonneg hnr hp1) hp2
  linarith

private lemma card_subtype_notMem_inter_eq {V : Type*} [DecidableEq V]
    (S U : Finset V) :
    (S.subtype (· ∉ U)).card = S.card - (S ∩ U).card := by
  have hc : (S.subtype (· ∉ U)).card + (S ∩ U).card = S.card := by
    rw [← Finset.card_sdiff_add_card_inter S U]; congr 1
    exact Finset.card_bij (fun x _ ↦ x.1)
      (fun x hx ↦ Finset.mem_sdiff.mpr ⟨Finset.mem_subtype.mp hx, x.2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun x hx ↦ ⟨⟨x, (Finset.mem_sdiff.mp hx).2⟩,
        Finset.mem_subtype.mpr (Finset.mem_sdiff.mp hx).1, rfl⟩)
  omega

private lemma cherry_inter_card_eq_one_or_two {n : ℕ} {S : Finset (Fin n)} {g : Fin 3 ↪ Fin n}
    (hg : isCherryCross S g) :
    (S ∩ Finset.univ.image g).card = 1 ∨ (S ∩ Finset.univ.image g).card = 2 := by
  have hU : (Finset.univ.image g).card = 3 := by
    rw [Finset.card_image_of_injective _ g.injective, Finset.card_univ, Fintype.card_fin]
  have hle3 : (S ∩ Finset.univ.image g).card ≤ 3 :=
    (Finset.card_le_card Finset.inter_subset_right).trans_eq hU
  have hpos : 0 < (S ∩ Finset.univ.image g).card := by
    rcases hg with ⟨_, hNone⟩; push Not at hNone; obtain ⟨t, ht⟩ := hNone
    exact Finset.card_pos.mpr ⟨g t, Finset.mem_inter.mpr
      ⟨ht, Finset.mem_image.mpr ⟨t, Finset.mem_univ _, rfl⟩⟩⟩
  have hne3 : (S ∩ Finset.univ.image g).card ≠ 3 := fun h3 ↦ by
    have heq : S ∩ Finset.univ.image g = Finset.univ.image g :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
    exact hg.1 fun t ↦ (Finset.mem_inter.mp
      (heq ▸ Finset.mem_image.mpr ⟨t, Finset.mem_univ _, rfl⟩)).1
  omega

private def embEdge {k l n : ℕ} (e : (Fin k × Fin 2 ⊕ Fin l × Fin 3) ↪ Fin n) (i : Fin k) :
    Fin 2 ↪ Fin n :=
  ⟨fun a ↦ e (Sum.inl (i, a)), fun _ _ h ↦ by
    have h' := e.injective h; injection h' with hq; exact congrArg Prod.snd hq⟩

private def embCherry {k l n : ℕ} (e : (Fin k × Fin 2 ⊕ Fin l × Fin 3) ↪ Fin n) (j : Fin l) :
    Fin 3 ↪ Fin n :=
  ⟨fun b ↦ e (Sum.inr (j, b)), fun _ _ h ↦ by
    have h' := e.injective h; injection h' with hq; exact congrArg Prod.snd hq⟩

private lemma connectsSets_canonBasicGraph_iff {k l n : ℕ}
    (e : (Fin k × Fin 2 ⊕ Fin l × Fin 3) ↪ Fin n) (π : Equiv.Perm (Fin n))
    (S : Finset (Fin n)) :
    ConnectsSets (((canonBasicGraph k l).map e).comap π) (S : Set (Fin n)) (S : Set (Fin n))ᶜ ↔
      (∃ i : Fin k, isEdgeCross S ((embEdge e i).trans π.symm.toEmbedding)) ∨
        (∃ j : Fin l, isCherryCross S ((embCherry e j).trans π.symm.toEmbedding)) := by
  rw [connectsSets_iff]
  constructor
  · rintro ⟨u, hu, v, hv, huv⟩
    simp only [SimpleGraph.comap_adj, SimpleGraph.map_adj] at huv
    obtain ⟨x, y, hxy, hxu, hyv⟩ := huv
    have hxS : π.symm (e x) ∈ S := by rw [hxu]; simpa using hu
    have hyS : π.symm (e y) ∉ S := by rw [hyv]; simpa using hv
    cases x with
    | inl p => cases y with
      | inl q =>
        rcases p with ⟨i₁, a₁⟩; rcases q with ⟨i₂, a₂⟩
        rw [canonBasicGraph_adj] at hxy; rcases hxy with ⟨rfl, hne⟩
        refine Or.inl ⟨i₁, ?_⟩
        fin_cases a₁ <;> fin_cases a₂
        · exact absurd rfl hne
        · exact Or.inl ⟨hxS, hyS⟩
        · exact Or.inr ⟨hxS, hyS⟩
        · exact absurd rfl hne
      | inr _ => simp [canonBasicGraph_adj] at hxy
    | inr p => cases y with
      | inl _ => simp [canonBasicGraph_adj] at hxy
      | inr q =>
        rcases p with ⟨j₁, b₁⟩; rcases q with ⟨j₂, b₂⟩
        rw [canonBasicGraph_adj] at hxy; rcases hxy with ⟨rfl, _⟩
        exact Or.inr ⟨j₁, fun hAll ↦ hyS (hAll b₂), fun hNone ↦ hNone b₁ hxS⟩
  · rintro (⟨i, hi⟩ | ⟨j, hj⟩)
    · rcases hi with ⟨h0, h1⟩ | ⟨h1, h0⟩
      · refine ⟨_, h0, _, h1, ?_⟩
        simp only [SimpleGraph.comap_adj, SimpleGraph.map_adj, Function.Embedding.trans_apply,
          Equiv.toEmbedding_apply, embEdge, π.apply_symm_apply]
        exact ⟨Sum.inl (i, 0), Sum.inl (i, 1), by rw [canonBasicGraph_adj]; simp, rfl, rfl⟩
      · refine ⟨_, h1, _, h0, ?_⟩
        simp only [SimpleGraph.comap_adj, SimpleGraph.map_adj, Function.Embedding.trans_apply,
          Equiv.toEmbedding_apply, embEdge, π.apply_symm_apply]
        exact ⟨Sum.inl (i, 1), Sum.inl (i, 0), by rw [canonBasicGraph_adj]; simp, rfl, rfl⟩
    · rcases hj with ⟨hNotAll, hNotNone⟩
      push Not at hNotAll hNotNone
      by_cases h1 : π.symm (e (Sum.inr (j, 1))) ∈ S
      · obtain ⟨b, hb⟩ := hNotAll
        have hb1 : b ≠ 1 := fun h ↦ hb (h ▸ h1)
        refine ⟨_, h1, _, hb, ?_⟩
        simp only [SimpleGraph.comap_adj, SimpleGraph.map_adj, Function.Embedding.trans_apply,
          Equiv.toEmbedding_apply, embCherry, π.apply_symm_apply]
        refine ⟨Sum.inr (j, 1), Sum.inr (j, b), ?_, rfl, rfl⟩
        rw [canonBasicGraph_adj]; refine ⟨rfl, ?_⟩; fin_cases b <;> simp_all
      · obtain ⟨b, hb⟩ := hNotNone
        have hb1 : b ≠ 1 := fun h ↦ h1 (h ▸ hb)
        refine ⟨_, hb, _, h1, ?_⟩
        simp only [SimpleGraph.comap_adj, SimpleGraph.map_adj, Function.Embedding.trans_apply,
          Equiv.toEmbedding_apply, embCherry, π.apply_symm_apply]
        refine ⟨Sum.inr (j, b), Sum.inr (j, 1), ?_, rfl, rfl⟩
        rw [canonBasicGraph_adj]; refine ⟨rfl, ?_⟩; fin_cases b <;> simp_all

private lemma probReal_perm_edge_edge_le {n r : ℕ} (hr3 : 3 ≤ r) (hrn : 10 * r ≤ n)
    {S : Finset (Fin n)} (hS : S.card = r) {f₁ f₂ : Fin 2 ↪ Fin n}
    (hdisj : ∀ a b : Fin 2, f₁ a ≠ f₂ b) :
    let pL : ℝ := 2 * (r : ℝ) * ((n : ℝ) - r) / ((n : ℝ) * ((n : ℝ) - 1))
    (permUniformMeasure n).real
      ({π | isEdgeCross S (f₁.trans π.symm.toEmbedding)} ∩
        {π | isEdgeCross S (f₂.trans π.symm.toEmbedding)}) ≤ pL * pL := by
  intro pL
  let f : Fin (2 + 2) ↪ Fin n :=
    ⟨Fin.addCases f₁ f₂, fun x y hxy ↦ by
      refine Fin.addCases (m := 2) (n := 2)
        (fun a ↦ Fin.addCases (m := 2) (n := 2)
          (fun a' h ↦ congrArg (Fin.castAdd 2) (f₁.injective (by simpa using h)))
          (fun b' h ↦ by
            simp only [Fin.addCases_left, Fin.addCases_right] at h; exact (hdisj a b' h).elim) y)
        (fun b ↦ Fin.addCases (m := 2) (n := 2)
          (fun a' h ↦ by
            simp only [Fin.addCases_right, Fin.addCases_left] at h; exact (hdisj a' b h.symm).elim)
          (fun b' h ↦ congrArg (Fin.natAdd 2) (f₂.injective
            (by simpa only [Fin.addCases_right] using h))) y) x hxy⟩
  have hleft : (Fin.castAddEmb 2).trans f = f₁ :=
    Function.Embedding.ext fun a ↦ by
      change Fin.addCases f₁ f₂ (Fin.castAdd 2 a) = f₁ a; exact Fin.addCases_left a
  have hright : (Fin.natAddEmb 2).trans f = f₂ :=
    Function.Embedding.ext fun b ↦ by
      change Fin.addCases f₁ f₂ (Fin.natAdd 2 b) = f₂ b; exact Fin.addCases_right b
  have hset : ({π : Equiv.Perm (Fin n) | isEdgeCross S (f₁.trans π.symm.toEmbedding)} ∩
      {π | isEdgeCross S (f₂.trans π.symm.toEmbedding)}) =
      {π | isEdgeCross S ((Fin.castAddEmb 2).trans (f.trans π.symm.toEmbedding)) ∧
        isEdgeCross S ((Fin.natAddEmb 2).trans (f.trans π.symm.toEmbedding))} := by
    ext π; simp [← hleft, ← hright, Function.Embedding.trans_assoc]
  rw [hset, probReal_perm_comp_emb (by omega : 4 ≤ n) f
    (fun h ↦ isEdgeCross S ((Fin.castAddEmb 2).trans h) ∧
      isEdgeCross S ((Fin.natAddEmb 2).trans h))]
  have hbound := card_emb_add_pair (isEdgeCross S) (isEdgeCross S)
    (((n - 2 : ℕ) : ℝ) * ((n - 3 : ℕ) : ℝ) * pL) (fun g₁ hg₁ ↦ by
      let U : Finset (Fin n) := Finset.univ.image g₁
      change (Nat.card {g₂ : Fin 2 ↪ {x : Fin n // x ∉ U} |
        isEdgeCross S (g₂.trans (Function.Embedding.subtype _))} : ℝ) ≤ _
      have hU_card : U.card = 2 := by
        rw [Finset.card_image_of_injective _ g₁.injective, Finset.card_univ, Fintype.card_fin]
      have hSU : (S ∩ U).card = 1 := by
        have hsub : S ∩ U = {if g₁ 0 ∈ S then g₁ 0 else g₁ 1} := by
          ext x; simp only [Finset.mem_inter, U, Finset.mem_image, Finset.mem_univ, true_and,
            Finset.mem_singleton]
          rcases hg₁ with ⟨h0, h1⟩ | ⟨h1, h0⟩
          · simp only [h0, ↓reduceIte]
            exact ⟨fun ⟨hxS, a, ha⟩ ↦ by
              fin_cases a
              · exact ha.symm
              · exact (h1 (ha ▸ hxS)).elim,
              fun hx ↦ ⟨hx ▸ h0, 0, hx.symm⟩⟩
          · simp only [h0, ↓reduceIte]
            exact ⟨fun ⟨hxS, a, ha⟩ ↦ by
              fin_cases a
              · exact (h0 (ha ▸ hxS)).elim
              · exact ha.symm,
              fun hx ↦ ⟨hx ▸ h1, 1, hx.symm⟩⟩
        rw [hsub, Finset.card_singleton]
      have hS'_card : (S.subtype (· ∉ U)).card = r - 1 := by
        rw [card_subtype_notMem_inter_eq, hS, hSU]
      have heq : {g₂ : Fin 2 ↪ {x : Fin n // x ∉ U} |
          isEdgeCross S (g₂.trans (Function.Embedding.subtype _))} =
          {g₂ : Fin 2 ↪ {x : Fin n // x ∉ U} | isEdgeCross (S.subtype (· ∉ U)) g₂} := by
        ext g₂; simp [isEdgeCross]
      rw [heq, card_isEdgeCross, Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe,
        hU_card, hS'_card, show n - 2 - (r - 1) = n - r - 1 by omega]
      have hpr := pair_edge_ratio_le_one (by omega : 4 * r ≤ n) hr3
      have hden : (0 : ℝ) < ((n - 2 : ℕ) : ℝ) * ((n - 3 : ℕ) : ℝ) := by
        push_cast [Nat.cast_sub (by omega : 2 ≤ n), Nat.cast_sub (by omega : 3 ≤ n)]
        have : (10 : ℝ) ≤ n := by exact_mod_cast (by omega : 10 ≤ n)
        exact mul_pos (by linarith) (by linarith)
      rw [div_le_iff₀ hden] at hpr; push_cast
      calc 2 * ((r - 1 : ℕ) : ℝ) * ((n - r - 1 : ℕ) : ℝ)
          ≤ 2 * (((r : ℝ) * ((n : ℝ) - r) / ((n : ℝ) * ((n : ℝ) - 1))) *
            (((n - 2 : ℕ) : ℝ) * ((n - 3 : ℕ) : ℝ))) := by nlinarith
        _ = ((n - 2 : ℕ) : ℝ) * ((n - 3 : ℕ) : ℝ) * pL := by dsimp [pL]; ring)
  have hden : (0 : ℝ) < (n.descFactorial 4 : ℝ) := by
    exact_mod_cast Nat.descFactorial_pos.mpr (by omega : 4 ≤ n)
  have hsplit : (n.descFactorial 4 : ℝ) =
      (n : ℝ) * ((n : ℝ) - 1) * (((n - 2 : ℕ) : ℝ) * ((n - 3 : ℕ) : ℝ)) := by
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_succ,
      Nat.descFactorial_one]
    push_cast [Nat.cast_sub (by omega : 3 ≤ n), Nat.cast_sub (by omega : 2 ≤ n),
      Nat.cast_sub (by omega : 1 ≤ n)]; ring
  have hcard1 : (Nat.card {g₁ : Fin 2 ↪ Fin n | isEdgeCross S g₁} : ℝ) /
      ((n : ℝ) * ((n : ℝ) - 1)) = pL := by
    rw [card_isEdgeCross, Fintype.card_fin, hS]
    push_cast [Nat.cast_sub (by omega : r ≤ n)]; dsimp [pL]
  rw [div_le_iff₀ hden]
  calc (Nat.card _ : ℝ) ≤ (Nat.card {g₁ : Fin 2 ↪ Fin n | isEdgeCross S g₁} : ℝ) *
        (((n - 2 : ℕ) : ℝ) * ((n - 3 : ℕ) : ℝ) * pL) := hbound
    _ = (pL * pL) * (n.descFactorial 4 : ℝ) := by
        rw [hsplit, ← hcard1]
        have hnR : (2 : ℝ) ≤ n := by exact_mod_cast (by omega : 2 ≤ n)
        have hn0 : (n : ℝ) ≠ 0 := by linarith
        have hn1 : (n : ℝ) - 1 ≠ 0 := by linarith
        field_simp [hn0, hn1]

private lemma probReal_perm_cherry_edge_le {n r : ℕ} (hr3 : 3 ≤ r) (hrn : 10 * r ≤ n)
    {S : Finset (Fin n)} (hS : S.card = r) (g₁ : Fin 3 ↪ Fin n) (g₂ : Fin 2 ↪ Fin n)
    (hdisj : ∀ a : Fin 3, ∀ b : Fin 2, g₁ a ≠ g₂ b) :
    let pL : ℝ := 2 * (r : ℝ) * ((n : ℝ) - r) / ((n : ℝ) * ((n : ℝ) - 1))
    let pT : ℝ := 3 * (r : ℝ) * ((n : ℝ) - r) / ((n : ℝ) * ((n : ℝ) - 1))
    (permUniformMeasure n).real
      ({π | isEdgeCross S (g₂.trans π.symm.toEmbedding)} ∩
        {π | isCherryCross S (g₁.trans π.symm.toEmbedding)}) ≤ pL * pT := by
  intro pL pT
  let f : Fin (3 + 2) ↪ Fin n :=
    ⟨Fin.addCases g₁ g₂, fun x y hxy ↦ by
      refine Fin.addCases (m := 3) (n := 2)
        (fun a ↦ Fin.addCases (m := 3) (n := 2)
          (fun a' h ↦ congrArg (Fin.castAdd 2) (g₁.injective (by simpa using h)))
          (fun b' h ↦ by
            simp only [Fin.addCases_left, Fin.addCases_right] at h; exact (hdisj a b' h).elim) y)
        (fun b ↦ Fin.addCases (m := 3) (n := 2)
          (fun a' h ↦ by
            simp only [Fin.addCases_right, Fin.addCases_left] at h; exact (hdisj a' b h.symm).elim)
          (fun b' h ↦ congrArg (Fin.natAdd 3) (g₂.injective
            (by simpa only [Fin.addCases_right] using h))) y) x hxy⟩
  have hleft : (Fin.castAddEmb 2).trans f = g₁ :=
    Function.Embedding.ext fun a ↦ by
      change Fin.addCases g₁ g₂ (Fin.castAdd 2 a) = g₁ a; exact Fin.addCases_left a
  have hright : (Fin.natAddEmb 3).trans f = g₂ :=
    Function.Embedding.ext fun b ↦ by
      change Fin.addCases g₁ g₂ (Fin.natAdd 3 b) = g₂ b; exact Fin.addCases_right b
  have hset : ({π : Equiv.Perm (Fin n) | isEdgeCross S (g₂.trans π.symm.toEmbedding)} ∩
      {π | isCherryCross S (g₁.trans π.symm.toEmbedding)}) =
      {π | isCherryCross S ((Fin.castAddEmb 2).trans (f.trans π.symm.toEmbedding)) ∧
        isEdgeCross S ((Fin.natAddEmb 3).trans (f.trans π.symm.toEmbedding))} := by
    ext π; simp [← hleft, ← hright, Function.Embedding.trans_assoc, and_comm]
  rw [hset, probReal_perm_comp_emb (by omega : 5 ≤ n) f
    (fun h ↦ isCherryCross S ((Fin.castAddEmb 2).trans h) ∧
      isEdgeCross S ((Fin.natAddEmb 3).trans h))]
  have hbound := card_emb_add_pair (isCherryCross S) (isEdgeCross S)
    (((n - 3 : ℕ) : ℝ) * ((n - 4 : ℕ) : ℝ) * pL) (fun f₁ hf₁ ↦ by
      let U : Finset (Fin n) := Finset.univ.image f₁
      change (Nat.card {f₂ : Fin 2 ↪ {x : Fin n // x ∉ U} |
        isEdgeCross S (f₂.trans (Function.Embedding.subtype _))} : ℝ) ≤ _
      have hU_card : U.card = 3 := by
        rw [Finset.card_image_of_injective _ f₁.injective, Finset.card_univ, Fintype.card_fin]
      have hk₁ := cherry_inter_card_eq_one_or_two hf₁
      have hSU_le : (S ∩ U).card ≤ 2 := by
        rcases hk₁ with h | h <;> dsimp [U] at * <;> omega
      have hS'_card : (S.subtype (· ∉ U)).card = r - (S ∩ U).card := by
        rw [card_subtype_notMem_inter_eq, hS]
      have heq : {f₂ : Fin 2 ↪ {x : Fin n // x ∉ U} |
          isEdgeCross S (f₂.trans (Function.Embedding.subtype _))} =
          {f₂ : Fin 2 ↪ {x : Fin n // x ∉ U} | isEdgeCross (S.subtype (· ∉ U)) f₂} := by
        ext f₂; simp [isEdgeCross]
      rw [heq, card_isEdgeCross, Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe,
        hU_card, hS'_card, show n - 3 - (r - (S ∩ U).card) = n - r - (3 - (S ∩ U).card) by omega]
      have hpr := pair_ratio_le_one (by omega : 6 * r ≤ n) hr3 hk₁
      have hden : (0 : ℝ) < ((n - 3 : ℕ) : ℝ) * ((n - 4 : ℕ) : ℝ) := by
        push_cast [Nat.cast_sub (by omega : 3 ≤ n), Nat.cast_sub (by omega : 4 ≤ n)]
        have : (10 : ℝ) ≤ n := by exact_mod_cast (by omega : 10 ≤ n)
        exact mul_pos (by linarith) (by linarith)
      rw [div_le_iff₀ hden] at hpr; push_cast
      calc 2 * ((r - (S ∩ U).card : ℕ) : ℝ) * ((n - r - (3 - (S ∩ U).card) : ℕ) : ℝ)
          ≤ 2 * (((r : ℝ) * ((n : ℝ) - r) / ((n : ℝ) * ((n : ℝ) - 1))) *
            (((n - 3 : ℕ) : ℝ) * ((n - 4 : ℕ) : ℝ))) := by nlinarith
        _ = ((n - 3 : ℕ) : ℝ) * ((n - 4 : ℕ) : ℝ) * pL := by dsimp [pL]; ring)
  have hden : (0 : ℝ) < (n.descFactorial 5 : ℝ) := by
    exact_mod_cast Nat.descFactorial_pos.mpr (by omega : 5 ≤ n)
  have hsplit : (n.descFactorial 5 : ℝ) =
      (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) *
        (((n - 3 : ℕ) : ℝ) * ((n - 4 : ℕ) : ℝ)) := by
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_succ,
      Nat.descFactorial_succ, Nat.descFactorial_one]
    push_cast [Nat.cast_sub (by omega : 4 ≤ n), Nat.cast_sub (by omega : 3 ≤ n),
      Nat.cast_sub (by omega : 2 ≤ n), Nat.cast_sub (by omega : 1 ≤ n)]; ring
  have hcard1 : (Nat.card {f₁ : Fin 3 ↪ Fin n | isCherryCross S f₁} : ℝ) /
      ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2)) = pT := by
    rw [card_isCherryCross S (by simp; omega), Fintype.card_fin, hS]
    have hne2 : (n : ℝ) - 2 ≠ 0 := by
      have : (3 : ℝ) ≤ n := by exact_mod_cast (by omega : 3 ≤ n)
      linarith
    push_cast [Nat.cast_sub (by omega : r ≤ n), Nat.cast_sub (by omega : 2 ≤ n)]
    dsimp [pT]; field_simp [hne2]
  rw [div_le_iff₀ hden]
  calc (Nat.card _ : ℝ) ≤ (Nat.card {f₁ : Fin 3 ↪ Fin n | isCherryCross S f₁} : ℝ) *
        (((n - 3 : ℕ) : ℝ) * ((n - 4 : ℕ) : ℝ) * pL) := hbound
    _ = (pL * pT) * (n.descFactorial 5 : ℝ) := by
        rw [hsplit, ← hcard1]
        have hnR : (3 : ℝ) ≤ n := by exact_mod_cast (by omega : 3 ≤ n)
        have hn0 : (n : ℝ) ≠ 0 := by linarith
        have hn1 : (n : ℝ) - 1 ≠ 0 := by linarith
        have hn2 : (n : ℝ) - 2 ≠ 0 := by linarith
        field_simp [hn0, hn1, hn2]

private lemma probReal_perm_cherry_cherry_le {n r : ℕ} (hr3 : 3 ≤ r) (hrn : 10 * r ≤ n)
    {S : Finset (Fin n)} (hS : S.card = r) (g₁ g₂ : Fin 3 ↪ Fin n)
    (hdisj : ∀ a b : Fin 3, g₁ a ≠ g₂ b) :
    let pT : ℝ := 3 * (r : ℝ) * ((n : ℝ) - r) / ((n : ℝ) * ((n : ℝ) - 1))
    (permUniformMeasure n).real
      ({π | isCherryCross S (g₁.trans π.symm.toEmbedding)} ∩
        {π | isCherryCross S (g₂.trans π.symm.toEmbedding)}) ≤ pT * pT := by
  intro pT
  let f : Fin (3 + 3) ↪ Fin n :=
    ⟨Fin.addCases g₁ g₂, fun x y hxy ↦ by
      refine Fin.addCases (m := 3) (n := 3)
        (fun a ↦ Fin.addCases (m := 3) (n := 3)
          (fun a' h ↦ congrArg (Fin.castAdd 3) (g₁.injective (by simpa using h)))
          (fun b' h ↦ by
            simp only [Fin.addCases_left, Fin.addCases_right] at h; exact (hdisj a b' h).elim) y)
        (fun b ↦ Fin.addCases (m := 3) (n := 3)
          (fun a' h ↦ by
            simp only [Fin.addCases_right, Fin.addCases_left] at h; exact (hdisj a' b h.symm).elim)
          (fun b' h ↦ congrArg (Fin.natAdd 3) (g₂.injective
            (by simpa only [Fin.addCases_right] using h))) y) x hxy⟩
  have hleft : (Fin.castAddEmb 3).trans f = g₁ :=
    Function.Embedding.ext fun a ↦ by
      change Fin.addCases g₁ g₂ (Fin.castAdd 3 a) = g₁ a; exact Fin.addCases_left a
  have hright : (Fin.natAddEmb 3).trans f = g₂ :=
    Function.Embedding.ext fun b ↦ by
      change Fin.addCases g₁ g₂ (Fin.natAdd 3 b) = g₂ b; exact Fin.addCases_right b
  have hset : ({π : Equiv.Perm (Fin n) | isCherryCross S (g₁.trans π.symm.toEmbedding)} ∩
      {π | isCherryCross S (g₂.trans π.symm.toEmbedding)}) =
      {π | isCherryCross S ((Fin.castAddEmb 3).trans (f.trans π.symm.toEmbedding)) ∧
        isCherryCross S ((Fin.natAddEmb 3).trans (f.trans π.symm.toEmbedding))} := by
    ext π; simp [← hleft, ← hright, Function.Embedding.trans_assoc]
  rw [hset, probReal_perm_comp_emb (by omega : 6 ≤ n) f
    (fun h ↦ isCherryCross S ((Fin.castAddEmb 3).trans h) ∧
      isCherryCross S ((Fin.natAddEmb 3).trans h))]
  have hbound := card_emb_add_pair (isCherryCross S) (isCherryCross S)
    (((n - 3 : ℕ) : ℝ) * ((n - 4 : ℕ) : ℝ) * ((n - 5 : ℕ) : ℝ) * pT) (fun f₁ hf₁ ↦ by
      let U : Finset (Fin n) := Finset.univ.image f₁
      change (Nat.card {f₂ : Fin 3 ↪ {x : Fin n // x ∉ U} |
        isCherryCross S (f₂.trans (Function.Embedding.subtype _))} : ℝ) ≤ _
      have hU_card : U.card = 3 := by
        rw [Finset.card_image_of_injective _ f₁.injective, Finset.card_univ, Fintype.card_fin]
      have hk₁ := cherry_inter_card_eq_one_or_two hf₁
      have hSU_le : (S ∩ U).card ≤ 2 := by
        rcases hk₁ with h | h <;> dsimp [U] at * <;> omega
      have hS'_card : (S.subtype (· ∉ U)).card = r - (S ∩ U).card := by
        rw [card_subtype_notMem_inter_eq, hS]
      have heq : {f₂ : Fin 3 ↪ {x : Fin n // x ∉ U} |
          isCherryCross S (f₂.trans (Function.Embedding.subtype _))} =
          {f₂ : Fin 3 ↪ {x : Fin n // x ∉ U} | isCherryCross (S.subtype (· ∉ U)) f₂} := by
        ext f₂; simp [isCherryCross]
      have hcV : 2 ≤ Fintype.card {x : Fin n // x ∉ U} := by
        rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, hU_card]; omega
      rw [heq, card_isCherryCross _ hcV, Fintype.card_subtype_compl, Fintype.card_fin,
        Fintype.card_coe, hU_card, hS'_card,
        show n - 3 - (r - (S ∩ U).card) = n - r - (3 - (S ∩ U).card) by omega,
        show n - 3 - 2 = n - 5 by omega]
      have hpr := pair_ratio_le_one (by omega : 6 * r ≤ n) hr3 hk₁
      have hden : (0 : ℝ) < ((n - 3 : ℕ) : ℝ) * ((n - 4 : ℕ) : ℝ) := by
        push_cast [Nat.cast_sub (by omega : 3 ≤ n), Nat.cast_sub (by omega : 4 ≤ n)]
        have : (10 : ℝ) ≤ n := by exact_mod_cast (by omega : 10 ≤ n)
        exact mul_pos (by linarith) (by linarith)
      rw [div_le_iff₀ hden] at hpr
      have h5nonneg : (0 : ℝ) ≤ ((n - 5 : ℕ) : ℝ) := Nat.cast_nonneg _
      push_cast
      calc 3 * ((r - (S ∩ U).card : ℕ) : ℝ) * ((n - r - (3 - (S ∩ U).card) : ℕ) : ℝ) *
            ((n - 5 : ℕ) : ℝ)
          ≤ 3 * (((r : ℝ) * ((n : ℝ) - r) / ((n : ℝ) * ((n : ℝ) - 1))) *
            (((n - 3 : ℕ) : ℝ) * ((n - 4 : ℕ) : ℝ))) * ((n - 5 : ℕ) : ℝ) := by
              have hmul : ((r - (S ∩ U).card : ℕ) : ℝ) *
                  ((n - r - (3 - (S ∩ U).card) : ℕ) : ℝ) ≤
                  ((r : ℝ) * ((n : ℝ) - r) / ((n : ℝ) * ((n : ℝ) - 1))) *
                    (((n - 3 : ℕ) : ℝ) * ((n - 4 : ℕ) : ℝ)) := hpr
              nlinarith
        _ = ((n - 3 : ℕ) : ℝ) * ((n - 4 : ℕ) : ℝ) * ((n - 5 : ℕ) : ℝ) * pT := by
              dsimp [pT]; ring)
  have hden : (0 : ℝ) < (n.descFactorial 6 : ℝ) := by
    exact_mod_cast Nat.descFactorial_pos.mpr (by omega : 6 ≤ n)
  have hsplit : (n.descFactorial 6 : ℝ) =
      (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) *
        (((n - 3 : ℕ) : ℝ) * ((n - 4 : ℕ) : ℝ) * ((n - 5 : ℕ) : ℝ)) := by
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_succ,
      Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_one]
    push_cast [Nat.cast_sub (by omega : 5 ≤ n), Nat.cast_sub (by omega : 4 ≤ n),
      Nat.cast_sub (by omega : 3 ≤ n), Nat.cast_sub (by omega : 2 ≤ n),
      Nat.cast_sub (by omega : 1 ≤ n)]; ring
  have hcard1 : (Nat.card {f₁ : Fin 3 ↪ Fin n | isCherryCross S f₁} : ℝ) /
      ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2)) = pT := by
    rw [card_isCherryCross S (by simp; omega), Fintype.card_fin, hS]
    have hne2 : (n : ℝ) - 2 ≠ 0 := by
      have : (3 : ℝ) ≤ n := by exact_mod_cast (by omega : 3 ≤ n)
      linarith
    push_cast [Nat.cast_sub (by omega : r ≤ n), Nat.cast_sub (by omega : 2 ≤ n)]
    dsimp [pT]; field_simp [hne2]
  rw [div_le_iff₀ hden]
  calc (Nat.card _ : ℝ) ≤ (Nat.card {f₁ : Fin 3 ↪ Fin n | isCherryCross S f₁} : ℝ) *
        (((n - 3 : ℕ) : ℝ) * ((n - 4 : ℕ) : ℝ) * ((n - 5 : ℕ) : ℝ) * pT) := hbound
    _ = (pT * pT) * (n.descFactorial 6 : ℝ) := by
        rw [hsplit, ← hcard1]
        have hnR : (3 : ℝ) ≤ n := by exact_mod_cast (by omega : 3 ≤ n)
        have hn0 : (n : ℝ) ≠ 0 := by linarith
        have hn1 : (n : ℝ) - 1 ≠ 0 := by linarith
        have hn2 : (n : ℝ) - 2 ≠ 0 := by linarith
        field_simp [hn0, hn1, hn2]

/-- Uniform-permutation expansion lower bound for a basic graph with `k` disjoint edges and `l`
disjoint 2-paths (`v = 2 * k + 3 * l`). -/
theorem probReal_connectsSets_basicGraph {n r k l : ℕ} (hr1 : 1 ≤ r) (hrn : 10 * r ≤ n)
    {F : SimpleGraph (Fin n)} (hF : IsBasicDecomposition F k l) {S : Finset (Fin n)}
    (hS : S.card = r) :
    (permUniformMeasure n).real
        {π | ConnectsSets (F.comap π) (S : Set (Fin n)) (S : Set (Fin n))ᶜ} ≥
      ((2 * k + 3 * l : ℕ) : ℝ) * ((r : ℝ) / n) * (1 - (r : ℝ) / n) -
        (1 / 2 : ℝ) * ((2 * k + 3 * l : ℕ) : ℝ) ^ 2 * ((r : ℝ) / n) ^ 2 := by
  classical
  obtain ⟨e, rfl⟩ := isBasicDecomposition_iff.mp hF
  let v : ℕ := 2 * k + 3 * l
  have hvn : v ≤ n := by
    have hc := Fintype.card_le_of_injective e e.injective
    simpa [v, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, mul_comm, add_comm] using hc
  have hn10 : 10 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  let _ : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
  let _ : IsProbabilityMeasure (permUniformMeasure n) := permUniformMeasure_isProb n
  rcases Nat.eq_or_lt_of_le hr1 with rfl | hr2'
  · obtain ⟨s, hs⟩ := Finset.card_eq_one.mp hS
    let U : Finset (Fin n) := Finset.univ.image e
    have hU : U.card = v := by
      rw [Finset.card_image_of_injective _ e.injective, Finset.card_univ, Fintype.card_sum,
        Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
        Fintype.card_fin, Fintype.card_fin]; dsimp only [v]; ring
    have heq : {π : Equiv.Perm (Fin n) |
        ConnectsSets (((canonBasicGraph k l).map e).comap π) (S : Set (Fin n)) (S : Set (Fin n))ᶜ} =
        {π : Equiv.Perm (Fin n) | π s ∈ U} := by
      ext π; simp only [Set.mem_ofPred_eq, hs, Finset.coe_singleton, connectsSets_iff,
        Set.mem_singleton_iff, Set.mem_compl_iff, SimpleGraph.comap_adj, SimpleGraph.map_adj,
        U, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨_, rfl, _, _, x, _, _, hx, _⟩; exact ⟨x, hx⟩
      · rintro ⟨x, hx⟩
        cases x with
        | inl p =>
          rcases p with ⟨i, a⟩
          have hne : π.symm (e (Sum.inl (i, 1 - a))) ≠ s := fun h ↦ by
            have := congrArg π h; rw [π.apply_symm_apply, ← hx] at this
            have h2 := e.injective this; injection h2 with hp
            have := congrArg Prod.snd hp; fin_cases a <;> simp at this
          refine ⟨s, rfl, π.symm (e (Sum.inl (i, 1 - a))), hne, Sum.inl (i, a),
            Sum.inl (i, 1 - a), ?_, hx, (π.apply_symm_apply _).symm⟩
          rw [canonBasicGraph_adj]; refine ⟨rfl, ?_⟩; fin_cases a <;> decide
        | inr q =>
          rcases q with ⟨j, b⟩
          let b' : Fin 3 := if b = 1 then 0 else 1
          have hbb' : b ≠ b' := by fin_cases b <;> decide
          have hne : π.symm (e (Sum.inr (j, b'))) ≠ s := fun h ↦ by
            have := congrArg π h; rw [π.apply_symm_apply, ← hx] at this
            have h2 := e.injective this; injection h2 with hp
            exact hbb' (congrArg Prod.snd hp).symm
          refine ⟨s, rfl, π.symm (e (Sum.inr (j, b'))), hne, Sum.inr (j, b),
            Sum.inr (j, b'), ?_, hx, (π.apply_symm_apply _).symm⟩
          rw [canonBasicGraph_adj]; refine ⟨rfl, ?_⟩; fin_cases b <;> simp [b']
    rw [heq, probReal_perm_inv_eq]
    let f1 : Fin 1 ↪ Fin n := ⟨fun _ ↦ s, fun a b _ ↦ Subsingleton.elim a b⟩
    have hprob := probReal_perm_comp_emb (by omega : 1 ≤ n) f1 (fun g ↦ g 0 ∈ U)
    have hset : {π : Equiv.Perm (Fin n) | π.symm s ∈ U} =
        {π : Equiv.Perm (Fin n) | f1.trans π.symm.toEmbedding 0 ∈ U} := rfl
    rw [hset, hprob]
    have hcardU : Nat.card {g : Fin 1 ↪ Fin n | g 0 ∈ U} = U.card := by
      let e1 : {g : Fin 1 ↪ Fin n | g 0 ∈ U} ≃ U :=
        { toFun := fun ⟨g, hg⟩ ↦ ⟨g 0, hg⟩
          invFun := fun u ↦ ⟨⟨fun _ ↦ u.1, fun a b _ ↦ Subsingleton.elim a b⟩, u.2⟩
          left_inv := fun ⟨g, _⟩ ↦ Subtype.ext (by ext i; rw [Subsingleton.elim i 0]; rfl)
          right_inv := fun ⟨_, _⟩ ↦ rfl }
      rw [Nat.card_congr e1, Nat.card_eq_fintype_card, Fintype.card_coe]
    rw [hcardU, hU, Nat.descFactorial_one]
    have hv_cast : ((2 * k + 3 * l : ℕ) : ℝ) = (v : ℝ) := rfl
    rw [hv_cast]; push_cast
    have hvn' : (v : ℝ) ≤ n := by exact_mod_cast hvn
    have hdiff : (v : ℝ) / n - ((v : ℝ) * (1 / n) * (1 - 1 / n) -
        1 / 2 * (v : ℝ) ^ 2 * (1 / n) ^ 2) =
        (v : ℝ) * (1 / n) ^ 2 * (1 + 1 / 2 * (v : ℝ)) := by ring
    have hnonneg : 0 ≤ (v : ℝ) * (1 / n) ^ 2 * (1 + 1 / 2 * (v : ℝ)) := by positivity
    linarith
  · rcases Nat.eq_or_lt_of_le hr2' with rfl | hr3
    · have hn20 : 20 ≤ n := by omega
      let U : Finset (Fin n) := Finset.univ.image e
      have hU : U.card = v := by
        rw [Finset.card_image_of_injective _ e.injective, Finset.card_univ, Fintype.card_sum,
          Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
          Fintype.card_fin, Fintype.card_fin]; dsimp only [v]; ring
      let A := {π : Equiv.Perm (Fin n) |
        ConnectsSets (((canonBasicGraph k l).map e).comap π) (S : Set (Fin n)) (S : Set (Fin n))ᶜ}
      have hcompl : (permUniformMeasure n).real A = 1 - (permUniformMeasure n).real Aᶜ := by
        rw [measureReal_compl (show MeasurableSet A from trivial), probReal_univ]; ring
      have hAc : Aᶜ ⊆ (⋃ i : Fin k, {π : Equiv.Perm (Fin n) |
            π.symm (e (Sum.inl (i, 0))) ∈ S ∧ π.symm (e (Sum.inl (i, 1))) ∈ S}) ∪
          {π : Equiv.Perm (Fin n) | ∀ u ∈ S, π u ∉ U} := by
        intro π hπ
        simp only [A, Set.mem_compl_iff, Set.mem_ofPred_eq, connectsSets_canonBasicGraph_iff,
          not_or, not_exists] at hπ
        by_cases hAll : ∀ u ∈ S, π u ∉ U
        · exact Or.inr hAll
        · push Not at hAll; obtain ⟨u, huS, huU⟩ := hAll
          simp only [U, Finset.mem_image, Finset.mem_univ, true_and] at huU
          obtain ⟨x, hx⟩ := huU; have hπx : π.symm (e x) = u := by rw [hx, π.symm_apply_apply]
          cases x with
          | inl p =>
            rcases p with ⟨i, a⟩
            have hnot := hπ.1 i
            simp only [isEdgeCross, Function.Embedding.trans_apply, Equiv.toEmbedding_apply,
              embEdge, not_or, not_and, not_not] at hnot
            refine Or.inl (Set.mem_iUnion.mpr ⟨i, ?_⟩)
            fin_cases a
            · have h0 : π.symm (e (Sum.inl (i, 0))) ∈ S := hπx ▸ huS; exact ⟨h0, hnot.1 h0⟩
            · have h1 : π.symm (e (Sum.inl (i, 1))) ∈ S := hπx ▸ huS; exact ⟨hnot.2 h1, h1⟩
          | inr q =>
            rcases q with ⟨j, b⟩; exfalso
            have hnot := hπ.2 j
            simp only [isCherryCross, Function.Embedding.trans_apply, Equiv.toEmbedding_apply,
              embCherry, not_and_or, not_not] at hnot
            have hmem : ∀ t : Fin 3, π.symm (e (Sum.inr (j, t))) ∈ S := by
              rcases hnot with hmem | hnone
              · exact hmem
              · exact absurd (hπx ▸ huS) (hnone b)
            let img : Finset (Fin n) := Finset.univ.image fun t : Fin 3 ↦
              π.symm (e (Sum.inr (j, t)))
            have hsub_img : img ⊆ S := Finset.image_subset_iff.mpr fun t _ ↦ hmem t
            have hle3 := Finset.card_le_card hsub_img
            rw [Finset.card_image_of_injective _ (fun _ _ ht ↦ by
                have ht' := e.injective (π.symm.injective ht)
                injection ht' with hp; exact congrArg Prod.snd hp), Finset.card_univ,
                Fintype.card_fin] at hle3; omega
      have hAc_le : (permUniformMeasure n).real Aᶜ ≤
          (∑ i : Fin k, (permUniformMeasure n).real {π : Equiv.Perm (Fin n) |
            π.symm (e (Sum.inl (i, 0))) ∈ S ∧ π.symm (e (Sum.inl (i, 1))) ∈ S}) +
          (permUniformMeasure n).real {π : Equiv.Perm (Fin n) | ∀ u ∈ S, π u ∉ U} := by
        have h1 := measureReal_mono (μ := permUniformMeasure n) hAc (measure_ne_top _ _)
        have h2 := measureReal_union_le
          (⋃ i : Fin k, {π : Equiv.Perm (Fin n) |
            π.symm (e (Sum.inl (i, 0))) ∈ S ∧ π.symm (e (Sum.inl (i, 1))) ∈ S})
          {π : Equiv.Perm (Fin n) | ∀ u ∈ S, π u ∉ U}
          (μ := permUniformMeasure n)
        have h3 := measureReal_iUnion_fintype_le (μ := permUniformMeasure n)
          (fun i : Fin k ↦ {π : Equiv.Perm (Fin n) |
            π.symm (e (Sum.inl (i, 0))) ∈ S ∧ π.symm (e (Sum.inl (i, 1))) ∈ S})
        linarith
      have hterm_edge : ∀ i : Fin k,
          (permUniformMeasure n).real {π : Equiv.Perm (Fin n) |
            π.symm (e (Sum.inl (i, 0))) ∈ S ∧ π.symm (e (Sum.inl (i, 1))) ∈ S} =
            2 / ((n : ℝ) * ((n : ℝ) - 1)) := fun i ↦ by
        change (permUniformMeasure n).real
          {π | (embEdge e i).trans π.symm.toEmbedding 0 ∈ S ∧
            (embEdge e i).trans π.symm.toEmbedding 1 ∈ S} = _
        rw [probReal_perm_comp_emb (by omega : 2 ≤ n) (embEdge e i) (fun g ↦ g 0 ∈ S ∧ g 1 ∈ S)]
        let eS : {g : Fin 2 ↪ Fin n | g 0 ∈ S ∧ g 1 ∈ S} ≃ {g : Fin 2 ↪ S | True} :=
          { toFun := fun ⟨g, h0, h1⟩ ↦ ⟨⟨fun a ↦ ⟨g a, by fin_cases a <;> assumption⟩,
              fun _ _ h ↦ g.injective (congrArg Subtype.val h)⟩, trivial⟩
            invFun := fun ⟨g, _⟩ ↦ ⟨g.trans (Function.Embedding.subtype _), (g 0).2, (g 1).2⟩
            left_inv := fun ⟨_, _⟩ ↦ Subtype.ext (by ext _; rfl)
            right_inv := fun ⟨_, _⟩ ↦ Subtype.ext (by ext _; rfl) }
        have hc : Nat.card {g : Fin 2 ↪ Fin n | g 0 ∈ S ∧ g 1 ∈ S} = 2 := by
          rw [Nat.card_congr eS, Nat.card_eq_fintype_card, Fintype.card_subtype]
          simp [Fintype.card_embedding_eq, Fintype.card_coe, hS]
        rw [hc, Nat.descFactorial_succ, Nat.descFactorial_one]
        push_cast [Nat.cast_sub (by omega : 1 ≤ n)]; ring
      have hterm_out : (permUniformMeasure n).real {π : Equiv.Perm (Fin n) | ∀ u ∈ S, π u ∉ U} =
          ((n : ℝ) - v) * ((n : ℝ) - v - 1) / ((n : ℝ) * ((n : ℝ) - 1)) := by
        let eSFin : S ≃ Fin 2 :=
          Fintype.equivFinOfCardEq (show Fintype.card S = 2 from (Fintype.card_coe S).trans hS)
        let e2 : Fin 2 ↪ Fin n :=
          eSFin.symm.toEmbedding.trans (Function.Embedding.subtype _)
        rw [probReal_perm_inv_eq]
        have hset : {π : Equiv.Perm (Fin n) | ∀ u ∈ S, π.symm u ∉ U} =
            {π : Equiv.Perm (Fin n) | ∀ a : Fin 2, e2.trans π.symm.toEmbedding a ∉ U} := by
          ext π; simp only [Set.mem_ofPred_eq, Function.Embedding.trans_apply,
            Equiv.toEmbedding_apply]
          exact ⟨fun h a ↦ h _ (eSFin.symm a).2,
            fun h u hu ↦ by
              have ha := h (eSFin ⟨u, hu⟩)
              simpa [e2] using ha⟩
        rw [hset, probReal_perm_comp_emb (by omega : 2 ≤ n) e2 (fun g ↦ ∀ a : Fin 2, g a ∉ U)]
        let eOut : {g : Fin 2 ↪ Fin n | ∀ a, g a ∉ U} ≃ (Fin 2 ↪ {x : Fin n // x ∉ U}) :=
          { toFun := fun ⟨g, hg⟩ ↦ ⟨fun a ↦ ⟨g a, hg a⟩,
              fun _ _ h ↦ g.injective (congrArg Subtype.val h)⟩
            invFun := fun g ↦ ⟨g.trans (Function.Embedding.subtype _), fun a ↦ (g a).2⟩
            left_inv := fun ⟨_, _⟩ ↦ Subtype.ext (by ext _; rfl)
            right_inv := fun _ ↦ by ext _; rfl }
        have hc : Nat.card {g : Fin 2 ↪ Fin n | ∀ a, g a ∉ U} = (n - v).descFactorial 2 := by
          rw [Nat.card_congr eOut, Nat.card_eq_fintype_card, Fintype.card_embedding_eq,
            Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_fin, Fintype.card_coe, hU]
        rw [hc]
        have hnum : ((n - v).descFactorial 2 : ℝ) = ((n : ℝ) - v) * ((n : ℝ) - v - 1) := by
          rcases hnvc : n - v with _ | _ | m
          · have hnv : (n : ℝ) - v = 0 := by rw [← Nat.cast_sub hvn, hnvc]; simp
            simp [hnv]
          · have hnv : (n : ℝ) - v = 1 := by rw [← Nat.cast_sub hvn, hnvc]; simp
            simp [hnv]
          · rw [Nat.descFactorial_succ, Nat.descFactorial_one, ← Nat.cast_sub hvn, hnvc]
            push_cast; ring
        rw [hnum, Nat.descFactorial_succ, Nat.descFactorial_one]
        push_cast [Nat.cast_sub (by omega : 1 ≤ n)]; ring
      have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast (by omega : 2 ≤ n)
      have hAc_bound : (permUniformMeasure n).real Aᶜ ≤
          ((v : ℝ) + ((n : ℝ) - v) * ((n : ℝ) - v - 1)) / ((n : ℝ) * ((n : ℝ) - 1)) := by
        have h2kv : (2 : ℝ) * k ≤ v := by exact_mod_cast (by dsimp [v]; omega : 2 * k ≤ v)
        have hden0 : 0 ≤ (n : ℝ) * ((n : ℝ) - 1) := mul_nonneg hn_pos.le (by linarith)
        calc (permUniformMeasure n).real Aᶜ
            ≤ (k : ℝ) * (2 / ((n : ℝ) * ((n : ℝ) - 1))) +
              ((n : ℝ) - v) * ((n : ℝ) - v - 1) / ((n : ℝ) * ((n : ℝ) - 1)) := by
                simpa [hterm_edge, hterm_out, Finset.sum_const, nsmul_eq_mul] using hAc_le
          _ = (2 * (k : ℝ) + ((n : ℝ) - v) * ((n : ℝ) - v - 1)) /
              ((n : ℝ) * ((n : ℝ) - 1)) := by ring
          _ ≤ ((v : ℝ) + ((n : ℝ) - v) * ((n : ℝ) - v - 1)) /
              ((n : ℝ) * ((n : ℝ) - 1)) :=
              div_le_div_of_nonneg_right (add_le_add h2kv le_rfl) hden0
      have hsub := hcompl ▸ sub_le_sub_left hAc_bound 1
      have hpoly : 1 - ((v : ℝ) + ((n : ℝ) - v) * ((n : ℝ) - v - 1)) /
          ((n : ℝ) * ((n : ℝ) - 1)) ≥
          (v : ℝ) * ((2 : ℝ) / n) * (1 - (2 : ℝ) / n) -
            (1 / 2 : ℝ) * (v : ℝ) ^ 2 * ((2 : ℝ) / n) ^ 2 := by
        have hv0 : (0 : ℝ) ≤ v := Nat.cast_nonneg v
        have hmul_pos : (0 : ℝ) < (n : ℝ) ^ 2 * ((n : ℝ) - 1) :=
          mul_pos (pow_pos hn_pos 2) (by linarith)
        have hdiff : ((1 - ((v : ℝ) + ((n : ℝ) - v) * ((n : ℝ) - v - 1)) /
              ((n : ℝ) * ((n : ℝ) - 1))) -
            ((v : ℝ) * ((2 : ℝ) / n) * (1 - (2 : ℝ) / n) -
              (1 / 2 : ℝ) * (v : ℝ) ^ 2 * ((2 : ℝ) / n) ^ 2)) *
            ((n : ℝ) ^ 2 * ((n : ℝ) - 1)) =
            (v : ℝ) ^ 2 * ((n : ℝ) - 2) + 4 * (v : ℝ) * ((n : ℝ) - 1) := by
          field_simp [hn_pos.ne', (show (n : ℝ) - 1 ≠ 0 by linarith)]; ring
        have hge : 0 ≤ 1 - ((v : ℝ) + ((n : ℝ) - v) * ((n : ℝ) - v - 1)) /
              ((n : ℝ) * ((n : ℝ) - 1)) -
            ((v : ℝ) * ((2 : ℝ) / n) * (1 - (2 : ℝ) / n) -
              (1 / 2 : ℝ) * (v : ℝ) ^ 2 * ((2 : ℝ) / n) ^ 2) :=
          nonneg_of_mul_nonneg_left (by nlinarith [sq_nonneg (v : ℝ)]) hmul_pos
        linarith
      dsimp only [A] at hsub
      exact hpoly.trans (by simpa [v] using hsub)
    · let E : Fin k ⊕ Fin l → Set (Equiv.Perm (Fin n)) := Sum.elim
        (fun i ↦ {π | isEdgeCross S ((embEdge e i).trans π.symm.toEmbedding)})
        (fun j ↦ {π | isCherryCross S ((embCherry e j).trans π.symm.toEmbedding)})
      have hEq : {π : Equiv.Perm (Fin n) |
          ConnectsSets (((canonBasicGraph k l).map e).comap π)
            (S : Set (Fin n)) (S : Set (Fin n))ᶜ} = ⋃ a, E a := by
        ext π; simp only [Set.mem_ofPred_eq, connectsSets_canonBasicGraph_iff, Set.mem_iUnion, E]
        exact ⟨fun h ↦ h.elim (fun ⟨i, hi⟩ ↦ ⟨Sum.inl i, hi⟩) (fun ⟨j, hj⟩ ↦ ⟨Sum.inr j, hj⟩),
          fun ⟨a, ha⟩ ↦ by
            cases a with | inl i => exact Or.inl ⟨i, ha⟩ | inr j => exact Or.inr ⟨j, ha⟩⟩
      let pL : ℝ := 2 * (r : ℝ) * ((n : ℝ) - r) / ((n : ℝ) * ((n : ℝ) - 1))
      let pT : ℝ := 3 * (r : ℝ) * ((n : ℝ) - r) / ((n : ℝ) * ((n : ℝ) - 1))
      have hpL0 : 0 ≤ pL := by
        have : (r : ℝ) ≤ n := by exact_mod_cast (by omega : r ≤ n)
        have : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
        dsimp [pL]; positivity
      have hpT0 : 0 ≤ pT := by
        have : (r : ℝ) ≤ n := by exact_mod_cast (by omega : r ≤ n)
        have : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
        dsimp [pT]; positivity
      have hpL_eq : ∀ i : Fin k, (permUniformMeasure n).real (E (Sum.inl i)) = pL := fun i ↦ by
        change (permUniformMeasure n).real
          {π | isEdgeCross S ((embEdge e i).trans π.symm.toEmbedding)} = pL
        rw [probReal_perm_comp_emb (by omega : 2 ≤ n) (embEdge e i) (isEdgeCross S),
          card_isEdgeCross, Fintype.card_fin, hS, Nat.descFactorial_succ, Nat.descFactorial_one]
        push_cast [Nat.cast_sub (by omega : r ≤ n), Nat.cast_sub (by omega : 1 ≤ n)]
        dsimp [pL]; ring
      have hpT_eq : ∀ j : Fin l, (permUniformMeasure n).real (E (Sum.inr j)) = pT := fun j ↦ by
        change (permUniformMeasure n).real
          {π | isCherryCross S ((embCherry e j).trans π.symm.toEmbedding)} = pT
        rw [probReal_perm_comp_emb (by omega : 3 ≤ n) (embCherry e j) (isCherryCross S),
          card_isCherryCross S (by simp; omega), Fintype.card_fin, hS,
          Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_one]
        have hne : ((n : ℝ) - 2) ≠ 0 := by
          have : (3 : ℝ) ≤ n := by exact_mod_cast (by omega : 3 ≤ n)
          linarith
        push_cast [Nat.cast_sub (by omega : r ≤ n), Nat.cast_sub (by omega : 2 ≤ n),
          Nat.cast_sub (by omega : 1 ≤ n)]
        dsimp [pT]; field_simp [hne]
      have hbonf := bonf_union_probReal (permUniformMeasure n) E (fun _ ↦ trivial)
      rw [← hEq] at hbonf
      have hsum1 : ∑ a : Fin k ⊕ Fin l, (permUniformMeasure n).real (E a) =
          (k : ℝ) * pL + (l : ℝ) * pT := by
        rw [Fintype.sum_sum_type]
        simp_rw [hpL_eq, hpT_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
      have hsum2 : ∑ a : Fin k ⊕ Fin l, ∑ b ∈ Finset.univ.erase a,
          (permUniformMeasure n).real (E a ∩ E b) ≤ ((k : ℝ) * pL + (l : ℝ) * pT) ^ 2 := by
        let q : Fin k ⊕ Fin l → ℝ := Sum.elim (fun _ ↦ pL) (fun _ ↦ pT)
        have hterm_le : ∀ a : Fin k ⊕ Fin l, ∀ b ∈ Finset.univ.erase a,
            (permUniformMeasure n).real (E a ∩ E b) ≤ q a * q b := fun a b hb ↦ by
          have hne : a ≠ b := (Finset.mem_erase.mp hb).1.symm
          cases a with
          | inl i => cases b with
            | inl i' =>
              exact probReal_perm_edge_edge_le hr3 hrn hS fun _ _ h ↦ by
                have h' := e.injective h; injection h' with hq
                exact hne (congrArg Sum.inl (congrArg Prod.fst hq))
            | inr j =>
              exact probReal_perm_cherry_edge_le hr3 hrn hS _ _ fun _ _ h ↦ by
                have h' := e.injective h; simp at h'
          | inr j => cases b with
            | inl i =>
              rw [Set.inter_comm]
              have hle := probReal_perm_cherry_edge_le hr3 hrn hS (embCherry e j) (embEdge e i)
                fun _ _ h ↦ by have h' := e.injective h; simp at h'
              exact hle.trans_eq (by dsimp [q]; ring)
            | inr j' =>
              exact probReal_perm_cherry_cherry_le hr3 hrn hS _ _ fun _ _ h ↦ by
                have h' := e.injective h; injection h' with hq
                exact hne (congrArg Sum.inr (congrArg Prod.fst hq))
        have hq0 : ∀ a, 0 ≤ q a := fun a ↦ by cases a <;> simp [q, hpL0, hpT0]
        have hsum_q : ∑ a : Fin k ⊕ Fin l, q a = (k : ℝ) * pL + (l : ℝ) * pT := by
          rw [Fintype.sum_sum_type]; simp [q, Finset.sum_const, nsmul_eq_mul]
        calc ∑ a, ∑ b ∈ Finset.univ.erase a, (permUniformMeasure n).real (E a ∩ E b)
            ≤ ∑ a, ∑ b ∈ Finset.univ.erase a, q a * q b :=
              Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b hb ↦ hterm_le a b hb
          _ ≤ ∑ a, ∑ b : Fin k ⊕ Fin l, q a * q b :=
              Finset.sum_le_sum fun a _ ↦ Finset.sum_le_univ_sum_of_nonneg fun b ↦
                mul_nonneg (hq0 a) (hq0 b)
          _ = (∑ a, q a) * (∑ b, q b) := by simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
          _ = ((k : ℝ) * pL + (l : ℝ) * pT) ^ 2 := by rw [hsum_q, sq]
      have hpr_bound : (r : ℝ) / n * (1 - (r : ℝ) / n) ≤
          (r : ℝ) * ((n : ℝ) - r) / ((n : ℝ) * ((n : ℝ) - 1)) := by
        have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast (by omega : 2 ≤ n)
        have hrn' : (r : ℝ) ≤ n := by exact_mod_cast (by omega : r ≤ n)
        have heq1 : (r : ℝ) / n * (1 - (r : ℝ) / n) =
            (r : ℝ) * ((n : ℝ) - r) / ((n : ℝ) * (n : ℝ)) := by
          field_simp [hn_pos.ne']
        rw [heq1]
        have hnum : 0 ≤ (r : ℝ) * ((n : ℝ) - r) := mul_nonneg (Nat.cast_nonneg _) (by linarith)
        have hden : 0 < (n : ℝ) * ((n : ℝ) - 1) := mul_pos hn_pos (by linarith)
        exact div_le_div_of_nonneg_left hnum hden (by nlinarith)
      have hpr_up : (r : ℝ) * ((n : ℝ) - r) / ((n : ℝ) * ((n : ℝ) - 1)) ≤ (r : ℝ) / n := by
        have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast (by omega : 2 ≤ n)
        have hr1R : (1 : ℝ) ≤ r := by exact_mod_cast hr1
        have hden : 0 < (n : ℝ) * ((n : ℝ) - 1) := mul_pos hn_pos (by linarith)
        rw [div_le_div_iff₀ hden hn_pos]
        have hdiff : (r : ℝ) * ((n : ℝ) - r) * (n : ℝ) - (r : ℝ) * ((n : ℝ) * ((n : ℝ) - 1)) =
            -(r : ℝ) * (n : ℝ) * ((r : ℝ) - 1) := by ring
        have hprod : 0 ≤ (r : ℝ) * (n : ℝ) * ((r : ℝ) - 1) :=
          mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hn_pos.le) (by linarith)
        linarith
      have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
      have hS_lower : ((2 * k + 3 * l : ℕ) : ℝ) * ((r : ℝ) / n) * (1 - (r : ℝ) / n) ≤
          (k : ℝ) * pL + (l : ℝ) * pT := by
        have h1 : 2 * (k : ℝ) * ((r : ℝ) / n * (1 - (r : ℝ) / n)) ≤ (k : ℝ) * pL := by
          rw [show (k : ℝ) * pL =
              2 * (k : ℝ) * ((r : ℝ) * ((n : ℝ) - r) / ((n : ℝ) * ((n : ℝ) - 1)))
            from by dsimp [pL]; ring]
          exact mul_le_mul_of_nonneg_left hpr_bound (by positivity)
        have h2 : 3 * (l : ℝ) * ((r : ℝ) / n * (1 - (r : ℝ) / n)) ≤ (l : ℝ) * pT := by
          rw [show (l : ℝ) * pT =
              3 * (l : ℝ) * ((r : ℝ) * ((n : ℝ) - r) / ((n : ℝ) * ((n : ℝ) - 1)))
            from by dsimp [pT]; ring]
          exact mul_le_mul_of_nonneg_left hpr_bound (by positivity)
        push_cast; linarith
      have hS_upper : (k : ℝ) * pL + (l : ℝ) * pT ≤ ((2 * k + 3 * l : ℕ) : ℝ) * ((r : ℝ) / n) := by
        have h1 : (k : ℝ) * pL ≤ 2 * (k : ℝ) * ((r : ℝ) / n) := by
          rw [show (k : ℝ) * pL =
              2 * (k : ℝ) * ((r : ℝ) * ((n : ℝ) - r) / ((n : ℝ) * ((n : ℝ) - 1)))
            from by dsimp [pL]; ring]
          exact mul_le_mul_of_nonneg_left hpr_up (by positivity)
        have h2 : (l : ℝ) * pT ≤ 3 * (l : ℝ) * ((r : ℝ) / n) := by
          rw [show (l : ℝ) * pT =
              3 * (l : ℝ) * ((r : ℝ) * ((n : ℝ) - r) / ((n : ℝ) * ((n : ℝ) - 1)))
            from by dsimp [pT]; ring]
          exact mul_le_mul_of_nonneg_left hpr_up (by positivity)
        push_cast; linarith
      have hsq_upper : ((k : ℝ) * pL + (l : ℝ) * pT) ^ 2 ≤
          ((2 * k + 3 * l : ℕ) : ℝ) ^ 2 * ((r : ℝ) / n) ^ 2 := by
        have hnonneg : 0 ≤ (k : ℝ) * pL + (l : ℝ) * pT :=
          add_nonneg (mul_nonneg hk0 hpL0) (mul_nonneg hl0 hpT0)
        simpa [mul_pow] using pow_le_pow_left₀ hnonneg hS_upper 2
      set Sprob := (k : ℝ) * pL + (l : ℝ) * pT
      rw [hsum1] at hbonf
      nlinarith

/-- Uniform-permutation expansion lower bound for any graph `F` on `Fin n` with `x`
non-isolated vertices. -/
theorem probReal_connectsSets_of_ge_two {n r x : ℕ} (hr1 : 1 ≤ r) (hrn : 10 * r ≤ n)
    {F : SimpleGraph (Fin n)} (hFx : nonIsolatedCount F = x)
    {S : Finset (Fin n)} (hS : S.card = r) :
    (permUniformMeasure n).real
        {π | ConnectsSets (F.comap π) (S : Set (Fin n)) (S : Set (Fin n))ᶜ} ≥
      (x : ℝ) * ((r : ℝ) / n) * (1 - (r : ℝ) / n) -
        (1 / 2 : ℝ) * (x : ℝ) ^ 2 * ((r : ℝ) / n) ^ 2 := by
  obtain ⟨k, l, hkl, F_B, hsub, hdecomp⟩ := exists_basicSubgraph_componentClique F
  have hklx : 2 * k + 3 * l = x := hkl.trans hFx
  have hmono : {π : Equiv.Perm (Fin n) |
      ConnectsSets (F_B.comap π) (S : Set (Fin n)) (S : Set (Fin n))ᶜ} ⊆
      {π : Equiv.Perm (Fin n) |
      ConnectsSets (F.comap π) (S : Set (Fin n)) (S : Set (Fin n))ᶜ} := fun π hπ ↦ by
    have h1 : ConnectsSets ((componentClique F).comap π) (S : Set (Fin n)) (S : Set (Fin n))ᶜ :=
      connectsSets_mono
        (SimpleGraph.comap_monotone π.toEmbedding (isBasicSubgraph_iff.mp hsub).1) hπ
    dsimp only [Set.mem_ofPred_eq]
    rw [connectsSets_comap_compl] at h1 ⊢
    exact (connectsSets_componentClique_compl_iff F _).mp h1
  let _ : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
  let _ : IsProbabilityMeasure (permUniformMeasure n) := permUniformMeasure_isProb n
  have hmeas := measureReal_mono (μ := permUniformMeasure n) hmono (measure_ne_top _ _)
  have hbase := probReal_connectsSets_basicGraph hr1 hrn hdecomp hS
  rw [hklx] at hbase; exact hbase.trans hmeas

/-- Uniform-permutation expansion lower bound for an embedded graph `F₀` on `Fin x` with
positive minimum degree (`1 ≤ minDeg F₀`). -/
theorem probReal_connectsSets_of_minDeg_pos {n r x : ℕ} (hr1 : 1 ≤ r) (hrn : 10 * r ≤ n)
    {F₀ : SimpleGraph (Fin x)} (hmin : 1 ≤ minDeg F₀)
    (e : Fin x ↪ Fin n) {S : Finset (Fin n)} (hS : S.card = r) :
    (permUniformMeasure n).real {π |
        ConnectsSets ((F₀.map e).comap π) (S : Set (Fin n)) (S : Set (Fin n))ᶜ} ≥
      (x : ℝ) * ((r : ℝ) / n) * (1 - (r : ℝ) / n) -
        (1 / 2 : ℝ) * (x : ℝ) ^ 2 * ((r : ℝ) / n) ^ 2 := by
  have hFx : nonIsolatedCount (F₀.map e) = x := by
    classical
    have himg : nonIsolatedVerts (F₀.map e) = Finset.univ.image e := by
      ext v
      simp only [mem_nonIsolatedVerts, vertDeg_pos_iff, SimpleGraph.map_adj, Finset.mem_image,
        Finset.mem_univ, true_and]
      constructor
      · rintro ⟨_, a, _, _, rfl, _⟩; exact ⟨a, rfl⟩
      · rintro ⟨a, rfl⟩
        obtain ⟨b, hab⟩ := vertDeg_pos_iff.mp (lt_of_lt_of_le Nat.zero_lt_one
          (hmin.trans (minDeg_le_vertDeg F₀ a)))
        exact ⟨e b, a, b, hab, rfl, rfl⟩
    rw [nonIsolatedCount_def, himg, Finset.card_image_of_injective _ e.injective,
      Finset.card_univ, Fintype.card_fin]
  exact probReal_connectsSets_of_ge_two hr1 hrn hFx hS

/-- Clipped uniform-permutation expansion lower bound valid for every `F : SimpleGraph (Fin n)`. -/
theorem probReal_connectsSets_clipped {n r : ℕ} (hr1 : 1 ≤ r) (hrn : 10 * r ≤ n)
    (F : SimpleGraph (Fin n)) {S : Finset (Fin n)} (hS : S.card = r) :
    (permUniformMeasure n).real
        {π | ConnectsSets (F.comap π) (S : Set (Fin n)) (S : Set (Fin n))ᶜ} ≥
      ((r : ℝ) / n) * (nonIsolatedCount F : ℝ) *
        (1 - min 1 ((3 / 2 : ℝ) * ((r : ℝ) / n) * (nonIsolatedCount F : ℝ))) := by
  rcases Nat.eq_zero_or_pos (nonIsolatedCount F) with h0 | hpos
  · simp [h0]
  · have hx2 : 2 ≤ nonIsolatedCount F := two_le_nonIsolatedCount_of_pos hpos
    by_cases hclip : 1 ≤ (3 / 2 : ℝ) * ((r : ℝ) / n) * (nonIsolatedCount F : ℝ)
    · rw [min_eq_left hclip, sub_self, mul_zero]; exact measureReal_nonneg
    · push Not at hclip; rw [min_eq_right hclip.le]
      have hbase := probReal_connectsSets_of_ge_two hr1 hrn (F := F) rfl hS
      have hX1 : (0 : ℝ) ≤ (nonIsolatedCount F : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (nonIsolatedCount F : ℝ) := by exact_mod_cast hx2
        linarith
      have hX0 : (0 : ℝ) ≤ (nonIsolatedCount F : ℝ) := Nat.cast_nonneg _
      have hdiff : ((nonIsolatedCount F : ℝ) * ((r : ℝ) / n) * (1 - (r : ℝ) / n) -
          (1 / 2 : ℝ) * (nonIsolatedCount F : ℝ) ^ 2 * ((r : ℝ) / n) ^ 2) -
          ((r : ℝ) / n) * (nonIsolatedCount F : ℝ) *
            (1 - (3 / 2 : ℝ) * ((r : ℝ) / n) * (nonIsolatedCount F : ℝ)) =
          (nonIsolatedCount F : ℝ) * ((r : ℝ) / n) ^ 2 *
            ((nonIsolatedCount F : ℝ) - 1) := by ring
      have hpos_diff : 0 ≤ (nonIsolatedCount F : ℝ) * ((r : ℝ) / n) ^ 2 *
          ((nonIsolatedCount F : ℝ) - 1) :=
        mul_nonneg (mul_nonneg hX0 (sq_nonneg _)) hX1
      linarith

/-- Pointwise single-edge lower bound for uniform permutation relabelings. -/
theorem probReal_connectsSets_ge_singleEdge {n r : ℕ} (hn : 2 ≤ n) (hrn : r ≤ n)
    (F : SimpleGraph (Fin n)) {S : Finset (Fin n)} (hS : S.card = r) :
    (permUniformMeasure n).real
        {π | ConnectsSets (F.comap π) (S : Set (Fin n)) (S : Set (Fin n))ᶜ} ≥
      if 0 < nonIsolatedCount F then
        2 * ((r : ℝ) * ((n : ℝ) - r) / ((n : ℝ) * ((n : ℝ) - 1)))
      else 0 := by
  split_ifs with hpos
  · obtain ⟨u, v, huv⟩ := nonIsolatedCount_pos_iff.mp hpos
    have hne : u ≠ v := F.ne_of_adj huv
    let e0 : Fin 2 ↪ Fin n := ⟨![u, v], fun a b hab ↦ by
      fin_cases a <;> fin_cases b
      · exact rfl
      · exact absurd hab hne
      · exact absurd hab.symm hne
      · exact rfl⟩
    have hsub : {π : Equiv.Perm (Fin n) | isEdgeCross S (e0.trans π.symm.toEmbedding)} ⊆
        {π : Equiv.Perm (Fin n) |
          ConnectsSets (F.comap π) (S : Set (Fin n)) (S : Set (Fin n))ᶜ} := by
      intro π hπ; rw [Set.mem_ofPred_eq, connectsSets_iff]
      rcases hπ with ⟨h0, h1⟩ | ⟨h1, h0⟩
      · exact ⟨_, h0, _, h1, by
          simp only [SimpleGraph.comap_adj, Function.Embedding.trans_apply,
            Equiv.toEmbedding_apply, e0, π.apply_symm_apply]; exact huv⟩
      · exact ⟨_, h1, _, h0, by
          simp only [SimpleGraph.comap_adj, Function.Embedding.trans_apply,
            Equiv.toEmbedding_apply, e0, π.apply_symm_apply]; exact huv.symm⟩
    have hprob : (permUniformMeasure n).real
        {π | isEdgeCross S (e0.trans π.symm.toEmbedding)} =
        2 * ((r : ℝ) * ((n : ℝ) - r) / ((n : ℝ) * ((n : ℝ) - 1))) := by
      rw [probReal_perm_comp_emb hn e0 (isEdgeCross S), card_isEdgeCross, Fintype.card_fin, hS,
        Nat.descFactorial_succ, Nat.descFactorial_one]
      push_cast [Nat.cast_sub hrn, Nat.cast_sub (by omega : 1 ≤ n)]; ring
    let _ : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
    let _ : IsProbabilityMeasure (permUniformMeasure n) := permUniformMeasure_isProb n
    have hmeas := measureReal_mono (μ := permUniformMeasure n) hsub (measure_ne_top _ _)
    linarith
  · exact measureReal_nonneg

end ExpansionInequalities

end Papers.arxiv_2602_02166

end
