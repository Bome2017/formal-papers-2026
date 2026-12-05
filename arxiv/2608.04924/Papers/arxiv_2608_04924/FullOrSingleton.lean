module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Draisma, Linda Hoyer, Irem Portakal,
   "On the dimensions of correlated equilibrium polytopes of generic games", arXiv:2608.04924,
   https://arxiv.org/abs/2608.04924. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_04924.Basic
public import Papers.arxiv_2608_04924.Subgames
public import Papers.arxiv_2608_04924.Genericity
public import Papers.arxiv_2608_04924.Balancing
public import Papers.arxiv_2608_04924.SliceRank
public import Papers.arxiv_2608_04924.SubgameAdd
public import Papers.arxiv_2608_04924.NotAllNash

import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Dichotomy for Generic Games Admitting a Point with All Slices Nonzero

Formalizes `TheoremFullOrSingleton` from Section 3 of Jan Draisma, Linda Hoyer, and Irem Portakal,
*"On the dimensions of correlated equilibrium polytopes of generic games"* (`arXiv:2608.04924`,
CC BY 4.0): if a generic game admits a correlated equilibrium whose slices in all directions are
nonzero, then its correlated equilibrium polytope is either full-dimensional or a singleton.

## Main declarations

- `Papers.arxiv_2608_04924.theoremFullOrSingleton`:
  if `X` is generic and `correlatedPolytope X` contains a point with every slice nonzero, then
  either `IsFullDimCorrelatedPolytope X` or `(correlatedPolytope X).Subsingleton`.

## Source correspondence

In `arXiv_version.tex`:
- Section 3 (`\label{TheoremFullOrSingleton}`, lines 567–683): `theoremFullOrSingleton`.

## Formalization Notes

- Minor internal proof typo in `arXiv_version.tex` line 668 (`k > d_k^{(1)}` means
  `k > d_1^{(1)}`, handled directly via `k ∉ T i₀`).
-/

public section

namespace Papers.arxiv_2608_04924

open scoped BigOperators Matrix

section FullOrSingleton

private lemma exists_small_convex_pos {α : Type*} [Finite α] (P : α → Prop)
    (f g : α → ℝ) (hf : ∀ c, P c → 0 < f c) :
    ∃ ε ∈ Set.Ioo (0 : ℝ) (1 / 2 : ℝ), ∀ c, P c → 0 < (1 - ε) * f c + ε * g c := by
  classical
  have : Fintype α := Fintype.ofFinite α
  let S_sum : ℝ := ∑ c : α, if h : P c then |g c| / f c else 0
  have hS_nn : 0 ≤ S_sum := Finset.sum_nonneg fun c _ ↦ by
    split_ifs with h <;> [exact div_nonneg (abs_nonneg _) (hf c h).le; exact le_rfl]
  let B : ℝ := 1 + S_sum
  let ε : ℝ := (2 + 2 * B)⁻¹
  have hε_pos : 0 < ε := by positivity
  have hε_lt : ε < 1 / 2 := by
    dsimp [ε]
    rw [one_div, inv_lt_inv₀ (by linarith) zero_lt_two]
    linarith
  refine ⟨ε, ⟨hε_pos, hε_lt⟩, fun c hc ↦ ?_⟩
  have hle : |g c| / f c ≤ S_sum := by
    have hs := Finset.single_le_sum (f := fun c : α ↦ if h : P c then |g c| / f c else 0)
      (fun x _ ↦ by
        split_ifs with hx <;> [exact div_nonneg (abs_nonneg _) (hf x hx).le; exact le_rfl])
      (Finset.mem_univ c)
    rwa [dite_eq_left hc] at hs
  have hlt : |g c| / f c < 1 + B := by dsimp [B]; linarith
  have hmul := (div_lt_iff₀ (hf c hc)).mp hlt
  have hεg : ε * |g c| < f c / 2 := by
    dsimp [ε]
    rw [inv_mul_lt_iff₀ (by linarith)]
    linarith
  nlinarith [neg_abs_le (g c), hf c hc]

private lemma isFullDim_of_sameSignPattern {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : ι → Type*} [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
    {X Y : ι → (∀ j, S j) → ℝ} (hXY : SameSignPattern X Y) (hY : IsFullDimCorrelatedPolytope Y) :
    IsFullDimCorrelatedPolytope X := by
  rw [isFullDimCorrelatedPolytope_def] at hY
  rw [isFullDimCorrelatedPolytope_def, (remarkGenericness_one hXY).2]
  exact hY

private lemma linearIndependent_pair_of_det2_ne_zero {α : Type*} {u v : α → ℝ} {a₁ a₂ : α}
    (hdet : u a₁ * v a₂ - u a₂ * v a₁ ≠ 0) : LinearIndependent ℝ ![u, v] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg j
  have hg1 := congr_fun hg a₁
  have hg2 := congr_fun hg a₂
  simp only [Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, Pi.zero_apply] at hg1 hg2
  have hg0 : g 0 = 0 := (mul_eq_zero.mp (by
    calc (u a₁ * v a₂ - u a₂ * v a₁) * g 0
        = v a₂ * (g 0 * u a₁ + g 1 * v a₁) - v a₁ * (g 0 * u a₂ + g 1 * v a₂) := by ring
      _ = 0 := by rw [hg1, hg2]; ring)).resolve_left hdet
  have hg1' : g 1 = 0 := (mul_eq_zero.mp (by
    calc (u a₁ * v a₂ - u a₂ * v a₁) * g 1
        = u a₁ * (g 0 * u a₂ + g 1 * v a₂) - u a₂ * (g 0 * u a₁ + g 1 * v a₁) := by ring
      _ = 0 := by rw [hg1, hg2]; ring)).resolve_left hdet
  fin_cases j <;> assumption

private lemma linearIndependent_pair_of_sliceCond_ne {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : ι → Type*} [∀ i, Fintype (S i)] {p : (∀ j, S j) → ℝ} (hp : ∀ a, 0 ≤ p a)
    {i : ι} {k l : S i} (hk : tensorSlice p i k ≠ 0) (hl : tensorSlice p i l ≠ 0)
    (hne : sliceCond p i k ≠ sliceCond p i l) :
    LinearIndependent ℝ ![tensorSlice p i k, tensorSlice p i l] := by
  have hsk := (sum_tensorSlice_pos_iff hp i k).mpr hk
  have hsl := (sum_tensorSlice_pos_iff hp i l).mpr hl
  rw [Fintype.linearIndependent_iff]
  intro g hg j
  have hsum : g 0 * ∑ a, tensorSlice p i k a + g 1 * ∑ a, tensorSlice p i l a = 0 := by
    have hs := congr_arg (Finset.sum Finset.univ) hg
    simpa only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_add_distrib, ← Finset.mul_sum, Pi.zero_apply, Finset.sum_const_zero] using hs
  by_cases hg0 : g 0 = 0
  · rw [hg0, zero_mul, zero_add] at hsum
    have hg1 := (mul_eq_zero.mp hsum).resolve_right hsl.ne'
    fin_cases j <;> assumption
  · exfalso
    have hc_pos : 0 < -(g 1 / g 0) := by
      have heq : -(g 1 / g 0) = (∑ a, tensorSlice p i k a) / ∑ a, tensorSlice p i l a := by
        rw [← neg_div]
        field_simp [hg0, hsl.ne']
        linarith
      rw [heq]
      exact div_pos hsk hsl
    refine hne ((sliceCond_eq_iff_exists_pos_smul hp hk hl).mpr ⟨-(g 1 / g 0), hc_pos, ?_⟩)
    ext a
    have ha := congr_fun hg a
    simp only [Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Pi.zero_apply] at ha
    simp only [Pi.smul_apply, smul_eq_mul]
    field_simp [hg0]
    linarith

private lemma sliceCond_ne_of_linearIndependent {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : ι → Type*} [∀ i, Fintype (S i)] {p : (∀ j, S j) → ℝ} (hp : ∀ a, 0 ≤ p a)
    {i : ι} {k l : S i} (hl : tensorSlice p i l ≠ 0)
    (hli : LinearIndependent ℝ ![tensorSlice p i k, tensorSlice p i l]) :
    sliceCond p i k ≠ sliceCond p i l := by
  intro heq
  have hsl := (sum_tensorSlice_pos_iff hp i l).mpr hl
  let sk := ∑ a : OtherStrategies S i, tensorSlice p i k a
  let sl := ∑ a : OtherStrategies S i, tensorSlice p i l a
  have hcomb : ∑ j : Fin 2, (![sl, -sk] j) • ![tensorSlice p i k, tensorSlice p i l] j = 0 := by
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, neg_smul]
    rw [← sum_slice_smul_sliceCond hp i k, ← sum_slice_smul_sliceCond hp i l, heq,
      smul_smul, smul_smul, mul_comm sl sk, add_neg_cancel]
  have h0 : sl = 0 := by simpa using (Fintype.linearIndependent_iff.mp hli) ![sl, -sk] hcomb 0
  exact hsl.ne' h0

private lemma tensorSlice_ne_zero_of_forall_pos {ι : Type*} [DecidableEq ι] {S : ι → Type*}
    [∀ i, Nonempty (S i)] {p : (∀ j, S j) → ℝ} (hp : ∀ a, 0 < p a) (i : ι) (k : S i) :
    tensorSlice p i k ≠ 0 := by
  classical
  intro h0
  let b₀ : OtherStrategies S i := fun j ↦ Classical.arbitrary (S j.1)
  have hz := congr_fun h0 b₀
  rw [tensorSlice_apply, Pi.zero_apply] at hz
  linarith [hp (combineAction i k b₀)]

private lemma exists_notMem_sliceFiber {ι : Type*} [Fintype ι] [DecidableEq ι] {S : ι → Type*}
    [∀ i, Fintype (S i)] {p : (∀ j, S j) → ℝ} {j : ι}
    (hj : 1 < (nonzeroSliceRange p j).card) (w : OtherStrategies S j → ℝ) :
    ∃ k : S j, k ∉ sliceFiber p j w := by
  obtain ⟨w₁, hw₁, w₂, hw₂, hne⟩ := Finset.one_lt_card.mp hj
  by_cases h1 : w₁ = w
  · obtain ⟨k, _, hk⟩ := mem_nonzeroSliceRange_iff.mp hw₂
    exact ⟨k, fun hkT ↦ hne (h1.trans ((mem_sliceFiber_iff.mp hkT).symm.trans hk))⟩
  · obtain ⟨k, _, hk⟩ := mem_nonzeroSliceRange_iff.mp hw₁
    exact ⟨k, fun hkT ↦ h1 (hk.symm.trans (mem_sliceFiber_iff.mp hkT))⟩

private lemma exists_two_players_multi_slice {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : ι → Type*} [∀ i, Fintype (S i)] {p : (∀ j, S j) → ℝ}
    (hp : p ∈ simplexWeights (∀ j, S j)) (hrk : Fintype.card ι < sliceRank p) :
    ∃ j₁ j₂ : ι, j₁ ≠ j₂ ∧
      1 < (nonzeroSliceRange p j₁).card ∧ 1 < (nonzeroSliceRange p j₂).card := by
  classical
  have hp_mem := mem_simplexWeights_iff.mp hp
  have hge1 : ∀ i : ι, 1 ≤ (nonzeroSliceRange p i).card := fun i ↦ by
    obtain ⟨k, hk⟩ := exists_nonzero_slice_of_mem_simplexWeights hp i
    exact Finset.card_pos.mpr ⟨sliceCond p i k, mem_nonzeroSliceRange_iff.mpr ⟨k, hk, rfl⟩⟩
  obtain ⟨j₁, hj₁⟩ := exists_multi_slice_of_card_lt_sliceRank hrk
  by_contra hno
  push Not at hno
  have hj_eq1 : ∀ j : ι, j ≠ j₁ → (nonzeroSliceRange p j).card = 1 := fun j hj ↦
    le_antisymm (hno j₁ j hj.symm hj₁) (hge1 j)
  have hw_ex : ∀ j : {j : ι // j ≠ j₁}, ∃ w : OtherStrategies S j.1 → ℝ,
      ∀ k : S j.1, tensorSlice p j.1 k ≠ 0 → sliceCond p j.1 k = w := fun j ↦ by
    obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp (hj_eq1 j.1 j.2)
    exact ⟨w, fun k hk ↦
      Finset.mem_singleton.mp (hw_eq ▸ mem_nonzeroSliceRange_iff.mpr ⟨k, hk, rfl⟩)⟩
  choose w hw using hw_ex
  let x : ∀ j, S j → ℝ := fun j k ↦ ∑ b : OtherStrategies S j, tensorSlice p j k b
  have hx1 : ∀ j, ∑ k : S j, x j k = 1 := fun j ↦ by
    simpa [x] using (sum_univ_sum_tensorSlice p j).trans hp_mem.2
  let u₀ : OtherStrategies S j₁ → ℝ := fun b ↦ ∏ j : {j : ι // j ≠ j₁}, x j.1 (b j)
  have hu₀_sum : ∑ b : OtherStrategies S j₁, u₀ b = 1 := by
    rw [← Fintype.prod_sum (fun (j : {j : ι // j ≠ j₁}) (s : S j.1) ↦ x j.1 s)]
    exact Finset.prod_eq_one fun j _ ↦ hx1 j.1
  have hslice_eq : ∀ (j : {j : ι // j ≠ j₁}) (k : S j.1),
      tensorSlice p j.1 k = x j.1 k • w j := fun j k ↦ by
    by_cases hk : tensorSlice p j.1 k = 0
    · have hxk : x j.1 k = 0 := by dsimp [x]; simp_rw [hk]; simp
      simp [hk, hxk]
    · have hs := (sum_slice_smul_sliceCond hp_mem.1 j.1 k).symm
      rwa [hw j k hk] at hs
  have hslice_j1 : ∀ k : S j₁, tensorSlice p j₁ k ≠ 0 → sliceCond p j₁ k = u₀ := by
    intro k hk
    have hex_b : ∃ b₀ : OtherStrategies S j₁, 0 < p (combineAction j₁ k b₀) := by
      by_contra hall
      push Not at hall
      apply hk
      ext b
      rw [tensorSlice_apply, Pi.zero_apply]
      exact le_antisymm (hall b) (hp_mem.1 _)
    obtain ⟨b₀, hb₀_pos⟩ := hex_b
    let c₀ : ∀ j, S j := combineAction j₁ k b₀
    have hx_pos : ∀ j : ι, 0 < x j (c₀ j) := fun j ↦ by
      have hcomb : combineAction j (c₀ j) (fun r ↦ c₀ r.1) = c₀ := by
        ext r
        by_cases hrj : r = j
        · subst r; simp
        · simp [hrj]
      exact Finset.sum_pos' (fun b _ ↦ tensorSlice_nonneg hp_mem.1 j (c₀ j) b)
        ⟨fun r ↦ c₀ r.1, Finset.mem_univ _, by rwa [tensorSlice_apply, hcomb]⟩
    have hrel : ∀ (b : OtherStrategies S j₁) (s : Finset ι), s ⊆ Finset.univ.erase j₁ →
        let a : ∀ j, S j := combineAction j₁ k b
        let mix : ∀ j, S j := fun j ↦ if j ∈ s then a j else c₀ j
        (∏ j ∈ s, x j (c₀ j)) * p mix = (∏ j ∈ s, x j (a j)) * p c₀ := by
      intro b s
      induction s using Finset.induction_on with
      | empty => intro _; simp
      | @insert j s hj ih =>
        intro hs_sub
        have hji : j ≠ j₁ := (Finset.mem_erase.mp (hs_sub (Finset.mem_insert_self j s))).1
        have ih' := ih (Finset.Subset.trans (Finset.subset_insert j s) hs_sub)
        dsimp only at ih' ⊢
        let a : ∀ r, S r := combineAction j₁ k b
        let mix₁ : ∀ r, S r := fun r ↦ if r ∈ s then a r else c₀ r
        let mix₂ : ∀ r, S r := fun r ↦ if r ∈ insert j s then a r else c₀ r
        let rest : OtherStrategies S j := fun r ↦ mix₁ r.1
        have hm1 : combineAction j (c₀ j) rest = mix₁ := by
          ext r
          by_cases hrj : r = j
          · subst r; simp [mix₁, hj]
          · simp [hrj, rest]
        have hm2 : combineAction j (a j) rest = mix₂ := by
          ext r
          by_cases hrj : r = j
          · subst r; simp [mix₂]
          · simp [hrj, mix₁, mix₂, rest]
        have hp1 : p mix₁ = x j (c₀ j) * w ⟨j, hji⟩ rest := by
          simpa [tensorSlice_apply, hm1, Pi.smul_apply, smul_eq_mul] using
            congr_fun (hslice_eq ⟨j, hji⟩ (c₀ j)) rest
        have hp2 : p mix₂ = x j (a j) * w ⟨j, hji⟩ rest := by
          simpa [tensorSlice_apply, hm2, Pi.smul_apply, smul_eq_mul] using
            congr_fun (hslice_eq ⟨j, hji⟩ (a j)) rest
        rw [Finset.prod_insert hj, Finset.prod_insert hj]
        calc (x j (c₀ j) * ∏ r ∈ s, x r (c₀ r)) * p mix₂
            = (∏ r ∈ s, x r (c₀ r)) * (x j (c₀ j) * p mix₂) := by ring
          _ = (∏ r ∈ s, x r (c₀ r)) * (x j (a j) * p mix₁) := by rw [hp1, hp2]; ring_nf
          _ = x j (a j) * ((∏ r ∈ s, x r (c₀ r)) * p mix₁) := by ring
          _ = (x j (a j) * ∏ r ∈ s, x r (a r)) * p c₀ := by rw [ih']; ring
    let C₀ : ℝ := ∏ j ∈ Finset.univ.erase j₁, x j (c₀ j)
    have hC₀_pos : 0 < C₀ := Finset.prod_pos fun j _ ↦ hx_pos j
    have hslice_prod : ∀ b : OtherStrategies S j₁, C₀ * tensorSlice p j₁ k b = u₀ b * p c₀ := by
      intro b
      have hr := hrel b (Finset.univ.erase j₁) (Finset.Subset.refl _)
      dsimp only at hr
      have hmix : (fun j ↦ if j ∈ Finset.univ.erase j₁ then combineAction j₁ k b j else c₀ j) =
          combineAction j₁ k b := by
        ext j
        by_cases hjj : j = j₁
        · subst j; simp [c₀]
        · simp [hjj]
      have hu_eq : ∏ j ∈ Finset.univ.erase j₁, x j (combineAction j₁ k b j) = u₀ b := by
        dsimp only [u₀]
        refine Finset.prod_bij (fun j hj ↦ ⟨j, (Finset.mem_erase.mp hj).1⟩)
          (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
          (fun j _ ↦ ⟨j.1, Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩, rfl⟩)
          (fun j hj ↦ by rw [combineAction_ne j₁ k b (Finset.mem_erase.mp hj).1])
      rwa [hmix, hu_eq, ← tensorSlice_apply p j₁ k b] at hr
    have ht_eq : tensorSlice p j₁ k = (p c₀ / C₀) • u₀ := funext fun b ↦ by
      rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hC₀_pos.ne']
      linarith [hslice_prod b]
    have hsum_k : ∑ b : OtherStrategies S j₁, tensorSlice p j₁ k b = p c₀ / C₀ := by
      simp_rw [ht_eq, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hu₀_sum, mul_one]
    rw [sliceCond_of_slice_ne_zero hp_mem.1 hk, hsum_k, ht_eq, smul_smul,
      inv_mul_cancel₀ (div_pos hb₀_pos hC₀_pos).ne', one_smul]
  have hsub_u0 : nonzeroSliceRange p j₁ ⊆ {u₀} := fun w' hw' ↦ by
    obtain ⟨k, hk, rfl⟩ := mem_nonzeroSliceRange_iff.mp hw'
    rw [Finset.mem_singleton, hslice_j1 k hk]
  linarith [(Finset.card_le_card hsub_u0).trans (Finset.card_singleton u₀).le]

private lemma exists_strict_inc_rank_of_ne {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : ι → Type*} [∀ i, Fintype (S i)] [∀ i, Nonempty (S i)]
    {Y : ι → (∀ j, S j) → ℝ} {p₁ : (∀ j, S j) → ℝ}
    (hp₁_Y : p₁ ∈ correlatedPolytope Y) (hp₁_bal : IsBalanced Y p₁) (hp₁_pos : ∀ a, 0 < p₁ a)
    (w : ∀ i, OtherStrategies S i → ℝ) (hw : ∀ i, w i ∈ nonzeroSliceRange p₁ i)
    (j₁ j₂ : ι) (hj₁₂ : j₁ ≠ j₂)
    (hj₁ : 1 < (nonzeroSliceRange p₁ j₁).card) (hj₂ : 1 < (nonzeroSliceRange p₁ j₂).card)
    (x : ∀ i, ↥(sliceFiber p₁ i (w i)) → ℝ)
    (hx_mem : ∀ i, x i ∈ simplexWeights ↥(sliceFiber p₁ i (w i)))
    (u : ∀ i, OtherStrategies S i → ℝ) (hu_pos : ∀ i b, 0 < u i b)
    (hslice_eq : ∀ i (k : ↥(sliceFiber p₁ i (w i))), tensorSlice p₁ i k.1 = x i k • u i)
    {y : ∀ i, ↥(sliceFiber p₁ i (w i)) → ℝ}
    (hy_mem : ∀ i, y i ∈ simplexWeights ↥(sliceFiber p₁ i (w i)))
    (hq_sub : productTensor y ∈
      correlatedPolytope (subgamePayoff (fun i ↦ sliceFiber p₁ i (w i)) Y))
    (hneq : ∃ i, y i ≠ x i) :
    ∃ p' ∈ correlatedPolytope Y, (∀ a, 0 < p' a) ∧ sliceRank p₁ < sliceRank p' := by
  classical
  let T := fun i ↦ sliceFiber p₁ i (w i)
  have hp₁_mem := mem_correlatedPolytope_iff.mp hp₁_Y
  have hp₁_nn : ∀ a, 0 ≤ p₁ a := fun a ↦ (hp₁_pos a).le
  have hslice_nz := tensorSlice_ne_zero_of_forall_pos hp₁_pos
  obtain ⟨i, hi_ne⟩ := hneq
  obtain ⟨jstar, hj_ne, hj_card⟩ :
      ∃ jstar : ι, jstar ≠ i ∧ 1 < (nonzeroSliceRange p₁ jstar).card :=
    if h1 : j₁ = i then ⟨j₂, h1 ▸ hj₁₂.symm, hj₂⟩ else ⟨j₁, h1, hj₁⟩
  obtain ⟨kstar, hk_notT⟩ := exists_notMem_sliceFiber hj_card (w jstar)
  let v_i : OtherStrategies S i → ℝ := fun b ↦
    if hb : ∀ j : {j : ι // j ≠ i}, b j ∈ T j.1 then ∏ j, y j.1 ⟨b j, hb j⟩ else 0
  have hv_nn : ∀ b, 0 ≤ v_i b := fun b ↦ by
    dsimp only [v_i]
    split_ifs
    · exact Finset.prod_nonneg fun j _ ↦ (mem_simplexWeights_iff.mp (hy_mem j.1)).1 _
    · exact le_rfl
  have hv_sum : ∑ b : OtherStrategies S i, v_i b = 1 := by
    rw [← Finset.sum_subset (Finset.subset_univ
      (Finset.univ.filter fun b : OtherStrategies S i ↦ ∀ j, b j ∈ T j.1))]
    · refine (Finset.sum_nbij (s := Finset.univ)
        (t := Finset.univ.filter fun b : OtherStrategies S i ↦ ∀ j, b j ∈ T j.1)
        (f := fun b : OtherStrategies (fun r ↦ ↥(T r)) i ↦ ∏ j, y j.1 (b j))
        (g := v_i) (fun b j ↦ (b j).1) ?_ ?_ ?_ ?_).symm.trans ?_
      · intro b _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j ↦ (b j).2⟩
      · intro b₁ _ b₂ _ heq; ext j; exact congr_fun heq j
      · intro b hb; exact ⟨fun j ↦ ⟨b j, (Finset.mem_filter.mp hb).2 j⟩, Finset.mem_univ _, rfl⟩
      · intro b _; dsimp only [v_i]; rw [dite_eq_left (fun j ↦ (b j).2)]
      · rw [← Fintype.prod_sum (fun (j : {j : ι // j ≠ i}) (s : ↥(T j.1)) ↦ y j.1 s)]
        exact Finset.prod_eq_one fun j _ ↦ (mem_simplexWeights_iff.mp (hy_mem j.1)).2
    · intro b _ hb
      dsimp only [v_i]
      exact dite_eq_right fun h ↦ hb (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  have ha₀_ex : ∃ a₀ : OtherStrategies S i, 0 < v_i a₀ := by
    by_contra hall
    push Not at hall
    have h0 : ∀ b, v_i b = 0 := fun b ↦ le_antisymm (hall b) (hv_nn b)
    simp [h0] at hv_sum
  obtain ⟨a₀, ha₀_pos⟩ := ha₀_ex
  let a₁ : OtherStrategies S i := fun j ↦
    if h : j.1 = jstar then h ▸ kstar else Classical.arbitrary (S j.1)
  have ha₁_zero : v_i a₁ = 0 := by
    have hnot : ¬ ∀ j : {j : ι // j ≠ i}, a₁ j ∈ T j.1 := fun hall ↦
      hk_notT ((by simp [a₁] : a₁ ⟨jstar, hj_ne⟩ = kstar) ▸ hall ⟨jstar, hj_ne⟩)
    dsimp only [v_i]
    exact dite_eq_right hnot
  have hkl_ex : ∃ k l : ↥(T i), y i k * x i l - x i k * y i l ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hi_ne
    ext k
    have hs : y i k * ∑ l, x i l - x i k * ∑ l, y i l = 0 := by
      simpa [Finset.sum_sub_distrib, ← Finset.mul_sum] using
        Finset.sum_congr rfl fun l (_ : l ∈ Finset.univ) ↦ hall k l
    rw [(mem_simplexWeights_iff.mp (hx_mem i)).2, (mem_simplexWeights_iff.mp (hy_mem i)).2,
      mul_one, mul_one, sub_eq_zero] at hs
    exact hs
  obtain ⟨k, l, hdet_kl⟩ := hkl_ex
  let q_sub := productTensor y
  let q := extendSubgameWeights T q_sub
  have hq_mem : q ∈ simplexWeights (∀ j, S j) :=
    (extendSubgameWeights_mem_simplexWeights_iff T).mpr (mem_correlatedPolytope_iff.mp hq_sub).1
  have hq_nn : ∀ a, 0 ≤ q a := (mem_simplexWeights_iff.mp hq_mem).1
  obtain ⟨δ₁, hδ₁_pos, hδ₁_le, hδ₁⟩ := lemmaSubgameAdd_Ioo hp₁_bal w hw hq_sub
  obtain ⟨δ₂, hδ₂_pos, _, hδ₂⟩ := remarkR_three hp₁_mem.1 hq_mem
  let ε : ℝ := min δ₁ δ₂ / 2
  have hε_pos : 0 < ε := by positivity
  have hε_lt1 : ε < δ₁ := by dsimp [ε]; linarith [min_le_left δ₁ δ₂]
  have hε_lt2 : ε < δ₂ := by dsimp [ε]; linarith [min_le_right δ₁ δ₂]
  have hε_lt_one : ε < 1 := lt_of_lt_of_le hε_lt1 hδ₁_le
  let p' : (∀ j, S j) → ℝ := (1 - ε) • p₁ + ε • q
  have hp'_Y : p' ∈ correlatedPolytope Y := hδ₁ ε ⟨hε_pos, hε_lt1⟩
  have hlin := (hδ₂ ε ⟨hε_pos, hε_lt2⟩).1
  have hp'_pos : ∀ a, 0 < p' a := fun a ↦ by
    simp only [p', Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    nlinarith [sub_pos.mpr hε_lt_one, hp₁_pos a, hq_nn a]
  have hp'_nn : ∀ a, 0 ≤ p' a := fun a ↦ (hp'_pos a).le
  have hp'_nz := tensorSlice_ne_zero_of_forall_pos hp'_pos
  have hq_slice (r : ↥(T i)) (b : OtherStrategies S i) : tensorSlice q i r.1 b = y i r * v_i b := by
    by_cases hb : ∀ j : {j : ι // j ≠ i}, b j ∈ T j.1
    · have hcomb : ∀ j : ι, combineAction i r.1 b j ∈ T j := fun j ↦ by
        by_cases hji : j = i
        · rcases hji with rfl; rw [combineAction_self]; exact r.2
        · rw [combineAction_ne _ _ _ hji]; exact hb ⟨j, hji⟩
      rw [tensorSlice_apply]
      change extendSubgameWeights T q_sub (combineAction i r.1 b) = _
      rw [extendSubgameWeights_apply_mem T q_sub hcomb]
      dsimp only [q_sub, v_i]
      rw [dite_eq_left hb, productTensor_apply,
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      rw [show (⟨combineAction i r.1 b i, hcomb i⟩ : ↥(T i)) = r from Subtype.ext (by simp)]
      congr 1
      refine Finset.prod_bij (fun j hj ↦ ⟨j, (Finset.mem_erase.mp hj).1⟩)
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
        (fun j _ ↦ ⟨j.1, Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩, rfl⟩)
        (fun j hj ↦ congrArg (y j) (Subtype.ext
          (combineAction_ne i r.1 b (Finset.mem_erase.mp hj).1)))
    · have hnot : ¬ ∀ j : ι, combineAction i r.1 b j ∈ T j := fun hall ↦
        hb fun j ↦ by have := hall j.1; rwa [combineAction_ne i r.1 b j.2] at this
      rw [tensorSlice_apply]
      change extendSubgameWeights T q_sub (combineAction i r.1 b) = _
      rw [extendSubgameWeights_apply_not_mem T q_sub hnot]
      dsimp only [v_i]
      rw [dite_eq_right hb, mul_zero]
  have hp'_eval (r : ↥(T i)) (b : OtherStrategies S i) :
      tensorSlice p' i r.1 b = (1 - ε) * (x i r * u i b) + ε * (y i r * v_i b) := by
    simp only [p', tensorSlice_add, tensorSlice_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [hslice_eq i r, hq_slice r b, Pi.smul_apply, smul_eq_mul]
  have hp'_det_ne : tensorSlice p' i k.1 a₀ * tensorSlice p' i l.1 a₁ -
      tensorSlice p' i k.1 a₁ * tensorSlice p' i l.1 a₀ ≠ 0 := by
    have heq : tensorSlice p' i k.1 a₀ * tensorSlice p' i l.1 a₁ -
        tensorSlice p' i k.1 a₁ * tensorSlice p' i l.1 a₀ =
        ε * (1 - ε) * v_i a₀ * u i a₁ * (y i k * x i l - x i k * y i l) := by
      rw [hp'_eval k a₀, hp'_eval k a₁, hp'_eval l a₀, hp'_eval l a₁, ha₁_zero]
      ring
    rw [heq]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hε_pos.ne'
      (sub_ne_zero.mpr hε_lt_one.ne')) ha₀_pos.ne') (hu_pos i a₁).ne') hdet_kl
  have hcond_kl : sliceCond p' i k.1 ≠ sliceCond p' i l.1 :=
    sliceCond_ne_of_linearIndependent hp'_nn (hp'_nz i l.1)
      (linearIndependent_pair_of_det2_ne_zero hp'_det_ne)
  let rep (i' : ι) (w' : OtherStrategies S i' → ℝ) : S i' :=
    if hw' : w' ∈ nonzeroSliceRange p₁ i' then (mem_nonzeroSliceRange_iff.mp hw').choose
    else Classical.arbitrary (S i')
  have hrep (i' : ι) {w' : OtherStrategies S i' → ℝ} (hw' : w' ∈ nonzeroSliceRange p₁ i') :
      sliceCond p₁ i' (rep i' w') = w' := by
    dsimp only [rep]
    rw [dite_eq_left hw']
    exact (mem_nonzeroSliceRange_iff.mp hw').choose_spec.2
  have hinj_pert (i' : ι) (s_fn : (OtherStrategies S i' → ℝ) → S i')
      (hs : ∀ w' ∈ nonzeroSliceRange p₁ i', sliceCond p₁ i' (s_fn w') = w') :
      Set.InjOn (fun w' ↦ sliceCond p' i' (s_fn w')) (nonzeroSliceRange p₁ i') := by
    intro w₁ hw₁ w₂ hw₂ heq
    by_contra hne
    have hli1 := linearIndependent_pair_of_sliceCond_ne hp₁_nn (hslice_nz i' (s_fn w₁))
      (hslice_nz i' (s_fn w₂))
      (by rw [hs w₁ (Finset.mem_coe.mp hw₁), hs w₂ (Finset.mem_coe.mp hw₂)]; exact hne)
    exact sliceCond_ne_of_linearIndependent hp'_nn (hp'_nz i' (s_fn w₂))
      (hlin i' (s_fn w₁) (s_fn w₂) hli1) heq
  have hcard_le (i' : ι) : (nonzeroSliceRange p₁ i').card ≤ (nonzeroSliceRange p' i').card :=
    Finset.card_le_card_of_injOn (fun w' ↦ sliceCond p' i' (rep i' w'))
      (fun w' _ ↦ Finset.mem_coe.mpr (mem_nonzeroSliceRange_iff.mpr ⟨rep i' w', hp'_nz i' _, rfl⟩))
      (hinj_pert i' (rep i') fun _ hw' ↦ hrep i' hw')
  have hcard_lt : (nonzeroSliceRange p₁ i).card < (nonzeroSliceRange p' i).card := by
    let s_fn (w' : OtherStrategies S i → ℝ) : S i := if w' = w i then k.1 else rep i w'
    have hs_cond : ∀ w' ∈ nonzeroSliceRange p₁ i, sliceCond p₁ i (s_fn w') = w' := fun w' hw' ↦ by
      dsimp only [s_fn]
      split_ifs with heqw
      · exact (mem_sliceFiber_iff.mp k.2).trans heqw.symm
      · exact hrep i hw'
    have hle_erase : (nonzeroSliceRange p₁ i).card ≤
        ((nonzeroSliceRange p' i).erase (sliceCond p' i l.1)).card := by
      refine Finset.card_le_card_of_injOn (fun w' ↦ sliceCond p' i (s_fn w')) (fun w' hw' ↦ ?_)
        (hinj_pert i s_fn hs_cond)
      have hw'' : w' ∈ nonzeroSliceRange p₁ i := Finset.mem_coe.mp hw'
      simp only [Finset.mem_coe, Finset.mem_erase, mem_nonzeroSliceRange_iff]
      refine ⟨?_, s_fn w', hp'_nz i _, rfl⟩
      by_cases heqw : w' = w i
      · dsimp only [s_fn]
        simp only [heqw, ↓reduceIte]
        exact hcond_kl
      · have hli1 := linearIndependent_pair_of_sliceCond_ne hp₁_nn (hslice_nz i (s_fn w'))
          (hslice_nz i l.1) (by rw [hs_cond w' hw'', mem_sliceFiber_iff.mp l.2]; exact heqw)
        exact sliceCond_ne_of_linearIndependent hp'_nn (hp'_nz i l.1) (hlin i (s_fn w') l.1 hli1)
    have hcard_er := Finset.card_erase_add_one
      (mem_nonzeroSliceRange_iff.mpr ⟨l.1, hp'_nz i l.1, rfl⟩ :
        sliceCond p' i l.1 ∈ nonzeroSliceRange p' i)
    omega
  refine ⟨p', hp'_Y, hp'_pos, ?_⟩
  rw [sliceRank_def, sliceRank_def]
  exact Finset.sum_lt_sum (fun i' _ ↦ hcard_le i') ⟨i, Finset.mem_univ i, hcard_lt⟩

/-- **Theorem (`TheoremFullOrSingleton`)**: if `X` is generic and admits a correlated equilibrium
with all slices nonzero, then `correlatedPolytope X` is either full-dimensional or a singleton. -/
theorem theoremFullOrSingleton {ι : Type*} [Fintype ι] [DecidableEq ι] {S : ι → Type*}
    [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)] {X : ι → (∀ j, S j) → ℝ}
    (hX : IsGeneric X)
    (hslice : ∃ p ∈ correlatedPolytope X, ∀ i (k : S i), tensorSlice p i k ≠ 0) :
    IsFullDimCorrelatedPolytope X ∨ (correlatedPolytope X).Subsingleton := by
  classical
  by_cases hsub : (correlatedPolytope X).Subsingleton
  · exact Or.inr hsub
  · left
    obtain ⟨hι_ne, hS_ne⟩ := nonempty_of_not_subsingleton_correlatedPolytope hsub
    obtain ⟨p_s, hp_s, hslice_s⟩ := hslice
    obtain ⟨p_n, hp_n, hp_not_nash⟩ := prop_NotAllNash hX hsub
    have hp_n_rk : Fintype.card ι < sliceRank p_n := lt_of_le_of_ne
      (remarkR_two_bounds (mem_correlatedPolytope_iff.mp hp_n).1).1
      (Ne.symm fun heq ↦ hp_not_nash ((remarkR_two_nash_iff hp_n).mp heq))
    obtain ⟨δ₀, hδ₀_pos, hδ₀_le, hδ₀⟩ := remarkR_three
      (mem_correlatedPolytope_iff.mp hp_n).1 (mem_correlatedPolytope_iff.mp hp_s).1
    let δ : ℝ := δ₀ / 2
    have hδ_pos : 0 < δ := by positivity
    have hδ_lt : δ < δ₀ := by dsimp [δ]; linarith
    have hδ_lt1 : δ < 1 := lt_of_lt_of_le hδ_lt hδ₀_le
    let p₀ : (∀ j, S j) → ℝ := (1 - δ) • p_n + δ • p_s
    have hp₀_X : p₀ ∈ correlatedPolytope X :=
      (convex_correlatedPolytope X) hp_n hp_s (sub_nonneg.mpr hδ_lt1.le) hδ_pos.le (by ring)
    have hp₀_rk : Fintype.card ι < sliceRank p₀ :=
      lt_of_lt_of_le hp_n_rk (hδ₀ δ ⟨hδ_pos, hδ_lt⟩).2
    have hp₀_slice : ∀ i (k : S i), tensorSlice p₀ i k ≠ 0 := fun i k ↦
      tensorSlice_convex_ne_zero
        (mem_simplexWeights_iff.mp (mem_correlatedPolytope_iff.mp hp_n).1).1
        (mem_simplexWeights_iff.mp (mem_correlatedPolytope_iff.mp hp_s).1).1
        hδ_pos hδ_lt1 (hslice_s i k)
    have hind : ∀ m : ℕ, ∀ (X' : ι → (∀ j, S j) → ℝ) (p : (∀ j, S j) → ℝ),
        IsGeneric X' → p ∈ correlatedPolytope X' → (∀ i (k : S i), tensorSlice p i k ≠ 0) →
        Fintype.card ι < sliceRank p → (∑ i : ι, Fintype.card (S i)) - sliceRank p = m →
        IsFullDimCorrelatedPolytope X' := by
      intro m
      induction m using Nat.strong_induction_on with
      | ind m ih =>
        intro X' p hX' hp hslice' hrk_gt hm
        obtain ⟨ε_gen, hε_pos, hε_gen⟩ :=
          Metric.eventually_nhds_iff.mp (eventually_sameSignPattern_of_isGeneric hX')
        obtain ⟨X₀, hX₀_dist, p₁, hp₁_0, hp₁_pos, hrk_p₁⟩ :=
          corollaryNonZero X' hp hslice' (by positivity : 0 < ε_gen / 2)
        obtain ⟨X₁, hX₁_dist, hp₁, hp₁_bal⟩ :=
          propositionBalancing X₀ hp₁_0 (by positivity : 0 < ε_gen / 2)
        have hXX₁ : SameSignPattern X' X₁ :=
          (hε_gen (lt_of_le_of_lt (dist_triangle X₁ X₀ X') (by linarith))).2
        have hX₁_gen : IsGeneric X₁ := (SameSignPattern.isGeneric_iff hXX₁).mp hX'
        have hrk_p₁' : Fintype.card ι < sliceRank p₁ := lt_of_lt_of_le hrk_gt hrk_p₁
        have hle_sum : sliceRank p₁ ≤ ∑ i : ι, Fintype.card (S i) :=
          (remarkR_two_bounds (mem_correlatedPolytope_iff.mp hp₁).1).2
        have hp₁_slice := tensorSlice_ne_zero_of_forall_pos hp₁_pos
        have him_eq (i : ι) : Finset.univ.image (sliceCond p₁ i) = nonzeroSliceRange p₁ i := by
          ext w'
          simp only [Finset.mem_image, Finset.mem_univ, true_and, mem_nonzeroSliceRange_iff]
          exact ⟨fun ⟨s, hs⟩ ↦ ⟨s, hp₁_slice i s, hs⟩, fun ⟨s, _, hs⟩ ↦ ⟨s, hs⟩⟩
        have hcard_le_S (i : ι) : (nonzeroSliceRange p₁ i).card ≤ Fintype.card (S i) := by
          rw [← him_eq i]
          exact Finset.card_image_le.trans (by simp)
        rcases Nat.eq_or_lt_of_le hle_sum with hfull_rk | hlt_sum
        · have hcard_all (i : ι) : (nonzeroSliceRange p₁ i).card = Fintype.card (S i) := by
            by_contra hne
            have hsum_lt : ∑ j : ι, (nonzeroSliceRange p₁ j).card < ∑ j : ι, Fintype.card (S j) :=
              Finset.sum_lt_sum (fun j _ ↦ hcard_le_S j)
                ⟨i, Finset.mem_univ i, lt_of_le_of_ne (hcard_le_S i) hne⟩
            rw [← sliceRank_def] at hsum_lt
            omega
          have hcond_inj (i : ι) : Function.Injective (sliceCond p₁ i) := fun k l heq ↦
            Finset.injOn_of_card_image_eq (by rw [him_eq i, hcard_all i, Finset.card_univ])
              (Finset.mem_univ k) (Finset.mem_univ l) heq
          exact isFullDim_of_sameSignPattern hXX₁
            (isFullDim_of_strict_interior hp₁ hp₁_pos fun i k l hkl ↦
              (isBalanced_iff_incentive_pos hp₁).mp hp₁_bal i k l (hp₁_slice i k)
                (fun heq ↦ hkl (hcond_inj i heq)))
        · by_cases hrk_inc : sliceRank p < sliceRank p₁
          · exact isFullDim_of_sameSignPattern hXX₁
              (ih _ (by omega) X₁ p₁ hX₁_gen hp₁ hp₁_slice hrk_p₁' rfl)
          · obtain ⟨i₀, hi₀_lt⟩ :
                ∃ i₀ : ι, (nonzeroSliceRange p₁ i₀).card < Fintype.card (S i₀) := by
              by_contra hall
              push Not at hall
              have hge_sum : ∑ i : ι, Fintype.card (S i) ≤ sliceRank p₁ := by
                rw [sliceRank_def]
                exact Finset.sum_le_sum fun i _ ↦ hall i
              omega
            have hcard_lt₀ : (Finset.univ.image (sliceCond p₁ i₀)).card <
                (Finset.univ : Finset (S i₀)).card := by simpa [him_eq i₀] using hi₀_lt
            obtain ⟨k₁, _, k₂, _, hk₁₂, hcond₁₂⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
              (f := sliceCond p₁ i₀) hcard_lt₀
              (fun s _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ s))
            let w : ∀ i, OtherStrategies S i → ℝ := fun i ↦
              if h : i = i₀ then h ▸ sliceCond p₁ i₀ k₁
              else sliceCond p₁ i (Classical.arbitrary (S i))
            have hw_i0 : w i₀ = sliceCond p₁ i₀ k₁ := by simp [w]
            have hw : ∀ i, w i ∈ nonzeroSliceRange p₁ i := fun i ↦ by
              by_cases hi : i = i₀
              · subst i; rw [hw_i0]; exact mem_nonzeroSliceRange_iff.mpr ⟨k₁, hp₁_slice i₀ k₁, rfl⟩
              · dsimp only [w]
                rw [dite_eq_right hi]
                exact mem_nonzeroSliceRange_iff.mpr ⟨Classical.arbitrary (S i), hp₁_slice i _, rfl⟩
            let T := fun i ↦ sliceFiber p₁ i (w i)
            have hk₁_T : k₁ ∈ T i₀ := by simp only [T, mem_sliceFiber_iff, hw_i0]
            have hk₂_T : k₂ ∈ T i₀ := by simp only [T, mem_sliceFiber_iff, hw_i0, hcond₁₂.symm]
            have hT_ne : ∀ i, (T i).Nonempty := fun i ↦ by
              obtain ⟨k, _, hk⟩ := mem_nonzeroSliceRange_iff.mp (hw i)
              exact ⟨k, mem_sliceFiber_iff.mpr hk⟩
            have : ∀ i, Nonempty ↥(T i) := fun i ↦ ⟨⟨(hT_ne i).choose, (hT_ne i).choose_spec⟩⟩
            obtain ⟨j₁, j₂, hj₁₂, hj₁_card, hj₂_card⟩ :=
              exists_two_players_multi_slice (mem_correlatedPolytope_iff.mp hp₁).1 hrk_p₁'
            let D (i : ι) : ℝ := ∑ l : ↥(T i), ∑ b : OtherStrategies S i, tensorSlice p₁ i l.1 b
            have hp₁_nn : ∀ a, 0 ≤ p₁ a := fun a ↦ (hp₁_pos a).le
            have hD_pos (i : ι) : 0 < D i := by
              obtain ⟨l₀, hl₀⟩ := hT_ne i
              exact Finset.sum_pos'
                (fun l _ ↦ Finset.sum_nonneg fun b _ ↦ tensorSlice_nonneg hp₁_nn i l.1 b)
                ⟨⟨l₀, hl₀⟩, Finset.mem_univ _,
                  (sum_tensorSlice_pos_iff hp₁_nn i l₀).mpr (hp₁_slice i l₀)⟩
            let x : ∀ i, ↥(T i) → ℝ := fun i k ↦
              (∑ b : OtherStrategies S i, tensorSlice p₁ i k.1 b) / D i
            have hx_mem : ∀ i, x i ∈ simplexWeights ↥(T i) := fun i ↦ by
              rw [mem_simplexWeights_iff]
              refine ⟨fun k ↦ div_nonneg (Finset.sum_nonneg fun b _ ↦
                tensorSlice_nonneg hp₁_nn i k.1 b) (hD_pos i).le, ?_⟩
              simp only [x, ← Finset.sum_div]
              exact div_self (hD_pos i).ne'
            let u : ∀ i, OtherStrategies S i → ℝ := fun i b ↦ ∑ l : ↥(T i), tensorSlice p₁ i l.1 b
            have hu_pos : ∀ i b, 0 < u i b := fun i b ↦ by
              obtain ⟨l₀, hl₀⟩ := hT_ne i
              exact Finset.sum_pos' (fun l _ ↦ tensorSlice_nonneg hp₁_nn i l.1 b)
                ⟨⟨l₀, hl₀⟩, Finset.mem_univ _, by rw [tensorSlice_apply]; exact hp₁_pos _⟩
            have hslice_xu : ∀ i (k : ↥(T i)), tensorSlice p₁ i k.1 = x i k • u i := fun i k ↦ by
              have hsum_u (b) : u i b = D i * w i b := by
                dsimp only [u, D]
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun l _ ↦ ?_
                have hs := congr_fun (sum_slice_smul_sliceCond hp₁_nn i l.1) b
                rwa [mem_sliceFiber_iff.mp l.2, Pi.smul_apply, smul_eq_mul, eq_comm] at hs
              ext b
              rw [Pi.smul_apply, smul_eq_mul, hsum_u b]
              have hs := congr_fun (sum_slice_smul_sliceCond hp₁_nn i k.1) b
              rw [mem_sliceFiber_iff.mp k.2, Pi.smul_apply, smul_eq_mul] at hs
              dsimp only [x]
              rw [← hs]
              field_simp [(hD_pos i).ne']
            have hfinish {Z : ι → (∀ j, S j) → ℝ} (hXZ : SameSignPattern X' Z)
                (hZ_gen : IsGeneric Z) (hp₁_Z : p₁ ∈ correlatedPolytope Z)
                (hp₁_balZ : IsBalanced Z p₁) {y : ∀ i, ↥(T i) → ℝ}
                (hy_mem : ∀ i, y i ∈ simplexWeights ↥(T i))
                (hq_sub : productTensor y ∈ correlatedPolytope (subgamePayoff T Z))
                (hneq : ∃ i, y i ≠ x i) : IsFullDimCorrelatedPolytope X' := by
              obtain ⟨p₂, hp₂_Z, hp₂_pos, hrk_p₂⟩ := exists_strict_inc_rank_of_ne hp₁_Z hp₁_balZ
                hp₁_pos w hw j₁ j₂ hj₁₂ hj₁_card hj₂_card x hx_mem u hu_pos hslice_xu
                hy_mem hq_sub hneq
              exact isFullDim_of_sameSignPattern hXZ (ih _ (by omega) Z p₂ hZ_gen hp₂_Z
                (tensorSlice_ne_zero_of_forall_pos hp₂_pos) (lt_trans hrk_p₁' hrk_p₂) rfl)
            obtain ⟨σ, hσ_nash⟩ := GameTheory.exists_isMixedNashEquilibrium (subgamePayoff T X₁)
            let y : ∀ i, ↥(T i) → ℝ := fun i k ↦ (σ i).weights k
            have hy_mem : ∀ i, y i ∈ simplexWeights ↥(T i) := fun i ↦
              simplexWeights_def ↥(T i) ▸ ⟨σ i, rfl⟩
            have hq_sub : productTensor y ∈ correlatedPolytope (subgamePayoff T X₁) :=
              isMixedNashEquilibrium_iff_productTensor_mem_correlatedPolytope.mp hσ_nash
            by_cases hne_xy : ∃ i, y i ≠ x i
            · exact hfinish hXX₁ hX₁_gen hp₁ hp₁_bal hy_mem hq_sub hne_xy
            · push Not at hne_xy
              have hq_x : productTensor x ∈ correlatedPolytope (subgamePayoff T X₁) :=
                (funext hne_xy : y = x) ▸ hq_sub
              obtain ⟨j₂', hj₂'_ne, hj₂'_card⟩ :
                  ∃ j₂' : ι, j₂' ≠ i₀ ∧ 1 < (nonzeroSliceRange p₁ j₂').card :=
                if h : j₁ = i₀ then ⟨j₂, h ▸ hj₁₂.symm, hj₂_card⟩ else ⟨j₁, h, hj₁_card⟩
              obtain ⟨kstar, hk_notT⟩ := exists_notMem_sliceFiber hj₂'_card (w j₂')
              let q := extendSubgameWeights T (productTensor x)
              let a₀ : OtherStrategies S i₀ := fun j ↦ (hT_ne j.1).choose
              have ha₀_T (j : {j : ι // j ≠ i₀}) : a₀ j ∈ T j.1 := (hT_ne j.1).choose_spec
              have hx_pos_all (i : ι) (k : ↥(T i)) : 0 < x i k :=
                div_pos ((sum_tensorSlice_pos_iff hp₁_nn i k.1).mpr (hp₁_slice i k.1)) (hD_pos i)
              have hqa₀_pos : 0 < tensorSlice q i₀ k₁ a₀ := by
                have hcomb (j : ι) : combineAction i₀ k₁ a₀ j ∈ T j := by
                  by_cases hji : j = i₀
                  · rcases hji with rfl; simpa using hk₁_T
                  · simpa [combineAction_ne, hji] using ha₀_T ⟨j, hji⟩
                rw [tensorSlice_apply]
                change extendSubgameWeights T (productTensor x) (combineAction i₀ k₁ a₀) > 0
                rw [extendSubgameWeights_apply_mem T (productTensor x) hcomb, productTensor_apply]
                exact Finset.prod_pos fun j _ ↦ hx_pos_all j _
              let a₁ : OtherStrategies S i₀ := fun j ↦
                if h : j.1 = j₂' then h ▸ kstar else Classical.arbitrary (S j.1)
              have ha₁_zero : tensorSlice q i₀ k₁ a₁ = 0 := by
                have hnot : ¬ ∀ j : ι, combineAction i₀ k₁ a₁ j ∈ T j := fun hall ↦
                  hk_notT (by have hm := hall j₂'; rwa [combineAction_ne i₀ k₁ a₁ hj₂'_ne,
                    (by simp [a₁] : a₁ ⟨j₂', hj₂'_ne⟩ = kstar)] at hm)
                rw [tensorSlice_apply]
                exact extendSubgameWeights_apply_not_mem T (productTensor x) hnot
              let h_fn : OtherStrategies S i₀ → ℝ := fun a ↦
                (if a = a₀ then -(tensorSlice p₁ i₀ k₁ a₁) else 0) +
                  (if a = a₁ then tensorSlice p₁ i₀ k₁ a₀ else 0)
              have hsum_h (f : OtherStrategies S i₀ → ℝ) : ∑ a, h_fn a * f a =
                  -(tensorSlice p₁ i₀ k₁ a₁) * f a₀ + tensorSlice p₁ i₀ k₁ a₀ * f a₁ := by
                simp only [h_fn, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib,
                  Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
              have hh_p1 : ∑ a, h_fn a * tensorSlice p₁ i₀ k₁ a = 0 := by rw [hsum_h]; ring
              have hh_T (k : S i₀) (hk : k ∈ T i₀) : ∑ a, h_fn a * tensorSlice p₁ i₀ k a = 0 := by
                obtain ⟨c, _, hc⟩ := (sliceCond_eq_iff_exists_pos_smul hp₁_nn (hp₁_slice i₀ k)
                  (hp₁_slice i₀ k₁)).mp ((mem_sliceFiber_iff.mp hk).trans
                    (mem_sliceFiber_iff.mp hk₁_T).symm)
                have heq : ∑ a, h_fn a * tensorSlice p₁ i₀ k a =
                    c * ∑ a, h_fn a * tensorSlice p₁ i₀ k₁ a := by
                  rw [Finset.mul_sum]
                  exact Finset.sum_congr rfl fun a _ ↦ by rw [hc, Pi.smul_apply, smul_eq_mul]; ring
                rw [heq, hh_p1, mul_zero]
              have hh_q : ∑ a, h_fn a * tensorSlice q i₀ k₁ a < 0 := by
                rw [hsum_h, ha₁_zero, mul_zero, add_zero]
                have hpos_p1 : 0 < tensorSlice p₁ i₀ k₁ a₁ := by
                  rw [tensorSlice_apply]
                  exact hp₁_pos _
                nlinarith [hpos_p1]
              obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ :=
                Metric.eventually_nhds_iff.mp (eventually_sameSignPattern_of_isGeneric hX₁_gen)
              have hbal_pos (k : S i₀) (hk : k ∉ T i₀) :
                  0 < incentiveForm X₁ i₀ k k₁ (tensorSlice p₁ i₀ k) :=
                (isBalanced_iff_incentive_pos hp₁).mp hp₁_bal i₀ k k₁ (hp₁_slice i₀ k)
                  fun heq ↦ hk (mem_sliceFiber_iff.mpr (heq.trans (mem_sliceFiber_iff.mp hk₁_T)))
              obtain ⟨ε, hε_mem, hε_prop⟩ := exists_small_convex_pos
                (fun k : S i₀ ↦ k ∉ T i₀)
                (fun k ↦ incentiveForm X₁ i₀ k k₁ (tensorSlice p₁ i₀ k))
                (fun k ↦ incentiveForm X₁ i₀ k k₁ (tensorSlice p₁ i₀ k) -
                  (δ₁ / 4) * ∑ a, h_fn a * tensorSlice p₁ i₀ k a) hbal_pos
              let δ' : ℝ := ε * (δ₁ / 4)
              have hδ'_pos : 0 < δ' := mul_pos hε_mem.1 (by positivity)
              have hp₁_le1 (a : ∀ j, S j) : p₁ a ≤ 1 := by
                rw [← (mem_simplexWeights_iff.mp (mem_correlatedPolytope_iff.mp hp₁).1).2]
                exact Finset.single_le_sum (fun b _ ↦ hp₁_nn b) (Finset.mem_univ a)
              have hh_abs_le2 (a : OtherStrategies S i₀) : |h_fn a| ≤ 2 := by
                dsimp only [h_fn]
                have h1 : |if a = a₀ then -(tensorSlice p₁ i₀ k₁ a₁) else 0| ≤ 1 := by
                  split_ifs <;> simp [abs_of_pos (hp₁_pos _), hp₁_le1 _]
                have h2 : |if a = a₁ then tensorSlice p₁ i₀ k₁ a₀ else 0| ≤ 1 := by
                  split_ifs <;> simp [abs_of_pos (hp₁_pos _), hp₁_le1 _]
                linarith [abs_add_le (if a = a₀ then -(tensorSlice p₁ i₀ k₁ a₁) else 0)
                  (if a = a₁ then tensorSlice p₁ i₀ k₁ a₀ else 0)]
              let Y : ι → (∀ j, S j) → ℝ := fun i a ↦
                if i = i₀ then (if a i₀ = k₁ then X₁ i a + δ' * h_fn (fun j ↦ a j.1) else X₁ i a)
                else X₁ i a
              have hY_dist : dist Y X₁ < δ₁ := by
                rw [dist_pi_lt_iff hδ₁_pos]; intro i'; rw [dist_pi_lt_iff hδ₁_pos]; intro a
                rw [Real.dist_eq]; dsimp only [Y]; split_ifs
                · rw [add_sub_cancel_left, abs_mul, abs_of_pos hδ'_pos]
                  have hmul : δ' * |h_fn (fun j ↦ a j.1)| ≤ δ' * 2 :=
                    mul_le_mul_of_nonneg_left (hh_abs_le2 _) hδ'_pos.le
                  dsimp [δ'] at hmul ⊢
                  nlinarith [hε_mem.2, hδ₁_pos]
                · simpa using hδ₁_pos
                · simpa using hδ₁_pos
              obtain ⟨hY_gen, hX₁Y⟩ := hδ₁ hY_dist
              have hY_k1 (l' : S i₀) (hlk : l' ≠ k₁) (f : OtherStrategies S i₀ → ℝ) :
                  incentiveForm Y i₀ k₁ l' f =
                    incentiveForm X₁ i₀ k₁ l' f + δ' * ∑ a, h_fn a * f a := by
                have ha_eq (a : OtherStrategies S i₀) :
                    (fun j : {j : ι // j ≠ i₀} ↦ combineAction i₀ k₁ a j.1) = a :=
                  funext fun j ↦ combineAction_ne i₀ k₁ a j.2
                have hdiff (a : OtherStrategies S i₀) :
                    Y i₀ (combineAction i₀ k₁ a) - Y i₀ (combineAction i₀ l' a) =
                      (X₁ i₀ (combineAction i₀ k₁ a) - X₁ i₀ (combineAction i₀ l' a)) +
                        δ' * h_fn a := by
                  simp only [Y, ↓reduceIte, combineAction_self, hlk, ha_eq]; ring
                simp only [incentiveForm_apply, hdiff, add_mul, Finset.sum_add_distrib,
                  mul_assoc, ← Finset.mul_sum]
              have hinc_Y (i' : ι) (k' l' : S i') :
                  0 ≤ incentiveForm Y i' k' l' (tensorSlice p₁ i' k') ∧
                    (sliceCond p₁ i' k' ≠ sliceCond p₁ i' l' →
                      0 < incentiveForm Y i' k' l' (tensorSlice p₁ i' k')) := by
                have hp₁_X1 := mem_correlatedPolytope_iff.mp hp₁
                have heq_case {i'' : ι} {k'' l'' : S i''}
                    (heq : incentiveForm Y i'' k'' l'' (tensorSlice p₁ i'' k'') =
                      incentiveForm X₁ i'' k'' l'' (tensorSlice p₁ i'' k'')) :
                    0 ≤ incentiveForm Y i'' k'' l'' (tensorSlice p₁ i'' k'') ∧
                      (sliceCond p₁ i'' k'' ≠ sliceCond p₁ i'' l'' →
                        0 < incentiveForm Y i'' k'' l'' (tensorSlice p₁ i'' k'')) := by
                  rw [heq]; exact ⟨hp₁_X1.2 i'' k'' l'', fun hne ↦
                    (isBalanced_iff_incentive_pos hp₁).mp hp₁_bal i'' k'' l''
                      (hp₁_slice i'' k'') hne⟩
                by_cases hi : i' = i₀
                · subst i'; by_cases hkk : k' = k₁
                  · subst k'; refine heq_case ?_
                    by_cases hlk : l' = k₁
                    · subst l'; simp
                    · rw [hY_k1 l' hlk, hh_p1, mul_zero, add_zero]
                  · by_cases hlk : l' = k₁
                    · subst l'
                      have heq : incentiveForm Y i₀ k' k₁ (tensorSlice p₁ i₀ k') =
                          incentiveForm X₁ i₀ k' k₁ (tensorSlice p₁ i₀ k') -
                            δ' * ∑ a, h_fn a * tensorSlice p₁ i₀ k' a := by
                        rw [incentiveForm_neg Y i₀ k₁ k', hY_k1 k' hkk,
                          incentiveForm_neg X₁ i₀ k₁ k']
                        ring
                      rw [heq]
                      by_cases hkT : k' ∈ T i₀
                      · rw [hh_T k' hkT, mul_zero, sub_zero]
                        exact ⟨hp₁_X1.2 i₀ k' k₁, fun hne ↦
                          (isBalanced_iff_incentive_pos hp₁).mp hp₁_bal i₀ k' k₁
                            (hp₁_slice i₀ k') hne⟩
                      · have hpos_diff : 0 < incentiveForm X₁ i₀ k' k₁ (tensorSlice p₁ i₀ k') -
                            δ' * ∑ a, h_fn a * tensorSlice p₁ i₀ k' a := by
                          have heq_lin :
                              (1 - ε) * incentiveForm X₁ i₀ k' k₁ (tensorSlice p₁ i₀ k') +
                                ε * (incentiveForm X₁ i₀ k' k₁ (tensorSlice p₁ i₀ k') -
                                  (δ₁ / 4) * ∑ a, h_fn a * tensorSlice p₁ i₀ k' a) =
                              incentiveForm X₁ i₀ k' k₁ (tensorSlice p₁ i₀ k') -
                                δ' * ∑ a, h_fn a * tensorSlice p₁ i₀ k' a := by
                            dsimp [δ']; ring
                          exact heq_lin ▸ hε_prop k' hkT
                        exact ⟨hpos_diff.le, fun _ ↦ hpos_diff⟩
                    · exact heq_case (by
                        simp only [incentiveForm_apply, Y, ↓reduceIte, combineAction_self,
                          hkk, hlk])
                · exact heq_case (by simp only [incentiveForm_apply, Y, hi, ↓reduceIte])
              have hp₁_Y : p₁ ∈ correlatedPolytope Y :=
                mem_correlatedPolytope_iff.mpr ⟨(mem_correlatedPolytope_iff.mp hp₁).1,
                  fun i k l ↦ (hinc_Y i k l).1⟩
              have hp₁_bal_Y : IsBalanced Y p₁ :=
                (isBalanced_iff_incentive_pos hp₁_Y).mpr fun i k l _ hne ↦ (hinc_Y i k l).2 hne
              have hq_not_Y : productTensor x ∉ correlatedPolytope (subgamePayoff T Y) := by
                intro hmem
                have hx1 : ∀ j, ∑ r : ↥(T j), x j r = 1 := fun j ↦
                  (mem_simplexWeights_iff.mp (hx_mem j)).2
                have hcol : ∃ c : ℝ, tensorSlice (productTensor x) i₀ ⟨k₁, hk₁_T⟩ =
                    c • tensorSlice (productTensor x) i₀ ⟨k₂, hk₂_T⟩ :=
                  ⟨x i₀ ⟨k₁, hk₁_T⟩ / x i₀ ⟨k₂, hk₂_T⟩, by
                    ext a; simp only [tensorSlice_productTensor, Pi.smul_apply, smul_eq_mul]
                    field_simp [(hx_pos_all i₀ ⟨k₂, hk₂_T⟩).ne']⟩
                have hzero_ext : incentiveForm X₁ i₀ k₁ k₂ (tensorSlice q i₀ k₁) = 0 := by
                  dsimp only [q]
                  rw [incentiveForm_extendSubgameWeights_mem T X₁ (productTensor x)
                    (k := ⟨k₁, hk₁_T⟩) (l := ⟨k₂, hk₂_T⟩)]
                  exact (remark_incConsEq hq_x (tensorSlice_productTensor_ne_zero hx1
                    (hx_pos_all i₀ ⟨k₁, hk₁_T⟩)) (tensorSlice_productTensor_ne_zero hx1
                    (hx_pos_all i₀ ⟨k₂, hk₂_T⟩)) hcol).1
                have hneg_ext : incentiveForm Y i₀ k₁ k₂ (tensorSlice q i₀ k₁) < 0 := by
                  rw [hY_k1 k₂ hk₁₂.symm, hzero_ext, zero_add]
                  exact mul_neg_of_pos_of_neg hδ'_pos hh_q
                have hge := (mem_correlatedPolytope_iff.mp hmem).2 i₀ ⟨k₁, hk₁_T⟩ ⟨k₂, hk₂_T⟩
                dsimp only [q] at hneg_ext
                rw [incentiveForm_extendSubgameWeights_mem T Y (productTensor x)
                  (k := ⟨k₁, hk₁_T⟩) (l := ⟨k₂, hk₂_T⟩)] at hneg_ext
                linarith
              obtain ⟨σ', hσ'_nash⟩ := GameTheory.exists_isMixedNashEquilibrium (subgamePayoff T Y)
              let y' : ∀ i, ↥(T i) → ℝ := fun i k ↦ (σ' i).weights k
              have hy'_mem : ∀ i, y' i ∈ simplexWeights ↥(T i) := fun i ↦
                simplexWeights_def ↥(T i) ▸ ⟨σ' i, rfl⟩
              have hq'_sub : productTensor y' ∈ correlatedPolytope (subgamePayoff T Y) :=
                isMixedNashEquilibrium_iff_productTensor_mem_correlatedPolytope.mp hσ'_nash
              have hne_xy' : ∃ i, y' i ≠ x i := by
                by_contra hall
                push Not at hall
                exact hq_not_Y ((funext hall : y' = x) ▸ hq'_sub)
              exact hfinish (hXX₁.trans hX₁Y) hY_gen hp₁_Y hp₁_bal_Y hy'_mem hq'_sub hne_xy'
    exact hind ((∑ i : ι, Fintype.card (S i)) - sliceRank p₀) X p₀ hX hp₀_X hp₀_slice
      hp₀_rk rfl

end FullOrSingleton

end Papers.arxiv_2608_04924

end
