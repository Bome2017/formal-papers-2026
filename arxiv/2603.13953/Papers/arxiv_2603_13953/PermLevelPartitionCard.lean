module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Damjana Kokol Bukovšek, Blaž Mojškerc,
   Nik Stopar, "Random discrete copulas", arXiv:2603.13953, https://arxiv.org/abs/2603.13953,
   DOI: https://doi.org/10.1016/j.fss.2026.110101. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_13953.PermLevelPartition

/-!
# Cardinality Formulas for the Five-Part Level Set Partition

This module proves the exact binomial-product cardinality formulas, natural-number ratio identities
relative to `|L_{ij\ell}|`, and simplified real factorial ratios for all five partition subsets
`L_{ij\ell}^1, \dots, L_{ij\ell}^5` of `permLevelSet k i j ℓ` (`i, j < k`), proved under standard
Lean axioms.

## Main declarations

* `Papers.«arxiv-2603.13953».card_permLevelPart1_eq_choose`, ...,
  `Papers.«arxiv-2603.13953».card_permLevelPart5_eq_choose`: binomial-product cardinalities.
* `Papers.«arxiv-2603.13953».card_permLevelPart1_mul_sub`, ...,
  `Papers.«arxiv-2603.13953».card_permLevelPart5_mul_sub`: natural-number ratios
  `(k - i) (k - j) |L_{ij\ell}^r| = num_r |L_{ij\ell}|`.
* `Papers.«arxiv-2603.13953».cast_card_permLevelPart1`, ...,
  `Papers.«arxiv-2603.13953».cast_card_permLevelPart5`: simplified real factorial ratios.

## Source correspondence

* Section 5 (`Random_discrete_copulas_revision_2.tex`, `arXiv:2603.13953v3`):
  counting arguments and exact cardinality formulas for `L_{ij\ell}^1 .. L^5`.
-/

public section

noncomputable section

namespace Papers.arxiv_2603_13953

open Finset Function

/-! ### 1. Generalized Block-Equivalence Counting and One- and Two-Element Erasure Bijections -/

section FivePartitionCard

private lemma choose_mul_fac_loc {n r m : ℕ} (hr : r ≤ n) (hm : n - r = m) :
    n.choose r * r.factorial * m.factorial = n.factorial :=
  hm ▸ Nat.choose_mul_factorial_mul_factorial hr

private lemma nat_mul_pred_choose_eq {n r : ℕ} (h : r < n) :
    n * (n - 1).choose r = n.choose r * (n - r) := by
  rw [← Nat.mul_right_cancel_iff (Nat.factorial_pos r),
    ← Nat.mul_right_cancel_iff (Nat.factorial_pos (n - r - 1))]
  have h1 : (n - 1).choose r * r.factorial * (n - 1 - r).factorial = (n - 1).factorial :=
    choose_mul_fac_loc (by omega) rfl
  have h2 : n.choose r * r.factorial * (n - r).factorial = n.factorial :=
    choose_mul_fac_loc (by omega) rfl
  calc ((n * (n - 1).choose r) * r.factorial) * (n - r - 1).factorial
      = n * ((n - 1).choose r * r.factorial * (n - 1 - r).factorial) := by
        rw [show n - 1 - r = n - r - 1 by omega]; ring
    _ = n * (n - 1).factorial := by rw [h1]
    _ = n.factorial := Nat.mul_factorial_pred (by omega)
    _ = n.choose r * r.factorial * (n - r).factorial := h2.symm
    _ = n.choose r * r.factorial * ((n - r) * (n - r - 1).factorial) := by
        rw [Nat.mul_factorial_pred (by omega)]
    _ = ((n.choose r * (n - r)) * r.factorial) * (n - r - 1).factorial := by ring

private lemma card_equiv_of_card_eq_loc {α β : Type*} [Finite α] [Finite β] {n : ℕ}
    (hα : Nat.card α = n) (hβ : Nat.card β = n) : Nat.card (α ≃ β) = n.factorial := by
  rw [Nat.card_congr (Equiv.equivCongr (Finite.equivFinOfCardEq hα) (Finite.equivFinOfCardEq hβ)),
    Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]

private lemma card_subtype_notMem_loc {γ : Type*} [Fintype γ] (T : Finset γ) :
    Nat.card {x : γ // x ∉ T} = Fintype.card γ - T.card := by
  classical
  rw [Nat.card_congr (Equiv.subtypeEquivRight fun x ↦
      ⟨fun hx ↦ Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩,
        fun hx ↦ (Finset.mem_sdiff.mp hx).2⟩), Nat.card_eq_fintype_card, Fintype.card_coe,
    Finset.card_sdiff_of_subset (Finset.subset_univ T), Finset.card_univ]

private lemma equiv_block_quadrant_cards {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq β] (hcard : Fintype.card α = Fintype.card β) (I : Finset α) (J : Finset β)
    (e : α ≃ β) {ℓ : ℕ} (hℓ : (I.filter fun a ↦ e a ∈ J).card = ℓ) :
    ℓ ≤ I.card ∧ ℓ ≤ J.card ∧ I.card + J.card ≤ Fintype.card α + ℓ := by
  classical
  have h1 : ℓ ≤ I.card := hℓ ▸ Finset.card_filter_le _ _
  have h2 : ℓ ≤ J.card := by
    rw [← hℓ]
    calc (I.filter fun a ↦ e a ∈ J).card
        = ((I.filter fun a ↦ e a ∈ J).map e.toEmbedding).card := (Finset.card_map _).symm
      _ ≤ J.card := Finset.card_le_card fun b hb ↦ by
          obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hb
          exact (Finset.mem_filter.mp ha).2
  have hIc : (I.filter fun a ↦ e a ∉ J).card = I.card - ℓ := by
    have hs := Finset.card_filter_add_card_filter_not (s := I) (fun a ↦ e a ∈ J)
    omega
  have hsub : (I.filter fun a ↦ e a ∉ J).card ≤ (Finset.univ \ J).card := by
    rw [← Finset.card_map e.toEmbedding]
    refine Finset.card_le_card fun b hb ↦ ?_
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hb
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ha).2⟩
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ J), Finset.card_univ, ← hcard] at hsub
  have hJle : J.card ≤ Fintype.card α := by rw [hcard]; exact Finset.card_le_univ J
  omega

private def restrictEquivLoc {X Y : Type*} {p : X → Prop} {q : Y → Prop} (f : X ≃ Y)
    (hf : ∀ x, q (f x) ↔ p x) : {x : X // p x} ≃ {y : Y // q y} :=
  ⟨fun x ↦ ⟨f x.1, (hf x.1).mpr x.2⟩, fun y ↦ ⟨f.symm y.1, (hf _).mp (by simpa using y.2)⟩,
    fun x ↦ by ext; simp, fun y ↦ by ext; simp⟩

private def equivSplitPredLoc {X Y : Type*} (p : X → Prop) (q : Y → Prop)
    [DecidablePred p] [DecidablePred q] :
    {f : X ≃ Y // ∀ x, q (f x) ↔ p x} ≃
      ({x : X // p x} ≃ {y : Y // q y}) × ({x : X // ¬p x} ≃ {y : Y // ¬q y}) :=
  ⟨fun f ↦ (restrictEquivLoc f.1 f.2, restrictEquivLoc f.1 fun x ↦ not_congr (f.2 x)),
    fun e ↦ ⟨(Equiv.sumCompl p).symm.trans ((Equiv.sumCongr e.1 e.2).trans (Equiv.sumCompl q)),
      fun x ↦ by by_cases hp : p x <;> [simp [hp, (e.1 ⟨x, hp⟩).2]; simp [hp, (e.2 ⟨x, hp⟩).2]]⟩,
    fun f ↦ by ext x; by_cases hp : p x <;> simp [restrictEquivLoc, hp],
    fun e ↦ by refine Prod.ext ?_ ?_ <;> (ext x; simp [restrictEquivLoc])⟩

private lemma card_perm_equiv_block {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    (hcard : Fintype.card α = Fintype.card β) (I : Finset α) (J : Finset β) (ℓ : ℕ) :
    (Finset.univ.filter fun e : α ≃ β ↦ (I.filter fun a ↦ e a ∈ J).card = ℓ).card =
      I.card.choose ℓ * J.card.choose ℓ * ℓ.factorial *
        (Fintype.card β - J.card).choose (I.card - ℓ) * (I.card - ℓ).factorial *
        (Fintype.card α - I.card).choose (J.card - ℓ) * (J.card - ℓ).factorial *
        (Fintype.card α + ℓ - I.card - J.card).factorial := by
  classical
  let k := Fintype.card α
  let S := Finset.univ.filter fun e : α ≃ β ↦ (I.filter fun a ↦ e a ∈ J).card = ℓ
  by_cases hb : ℓ ≤ I.card ∧ ℓ ≤ J.card ∧ I.card + J.card ≤ k + ℓ
  · obtain ⟨hℓI, hℓJ, hIJ⟩ := hb
    let P := J.powersetCard ℓ ×ˢ (Finset.univ \ J).powersetCard (I.card - ℓ)
    let U (e : α ≃ β) := I.map e.toEmbedding
    let g (e : α ≃ β) := (U e ∩ J, U e \ J)
    have hUcard (e : α ≃ β) : (U e ∩ J).card = (I.filter (e · ∈ J)).card := by
      rw [← Finset.card_map e.symm.toEmbedding]; congr 1; ext x; simp [U]
    have hmaps : ∀ e ∈ S, g e ∈ P := fun e he ↦ by
      have hc : (U e ∩ J).card = ℓ := (hUcard e).trans (Finset.mem_filter.mp he).2
      have hs := Finset.card_inter_add_card_sdiff (U e) J; rw [Finset.card_map] at hs
      exact Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, hc⟩,
        Finset.mem_powersetCard.mpr ⟨fun x hx ↦ Finset.mem_sdiff.mpr ⟨Finset.mem_univ x,
          (Finset.mem_sdiff.mp hx).2⟩, by dsimp only [g]; omega⟩⟩
    have hfib : ∀ p ∈ P, (S.filter fun e ↦ g e = p).card =
        I.card.factorial * (k - I.card).factorial := by
      rintro ⟨B, C⟩ hp; obtain ⟨hB, hC⟩ := Finset.mem_product.mp hp
      obtain ⟨hBJ, hBc⟩ := Finset.mem_powersetCard.mp hB
      obtain ⟨hCJ, hCc⟩ := Finset.mem_powersetCard.mp hC
      have hdJ := Finset.disjoint_left.mpr fun x hxB hxC ↦
        (Finset.mem_sdiff.mp (hCJ hxC)).2 (hBJ hxB)
      have hBCcard : (B ∪ C).card = I.card := by
        rw [Finset.card_union_of_disjoint hdJ, hBc, hCc]; omega
      have hfeq : (S.filter fun e ↦ g e = (B, C)) =
          Finset.univ.filter fun e : α ≃ β ↦ ∀ x, e x ∈ B ∪ C ↔ x ∈ I := by
        ext e; simp only [S, g, Finset.mem_filter, Finset.mem_univ, true_and, ← hUcard]
        refine ⟨fun ⟨_, h⟩ x ↦ ?_, fun hBC ↦ ?_⟩
        · have hu : B ∪ C = U e := Finset.ext fun y ↦ by
            rw [← (Prod.mk.inj h).1, ← (Prod.mk.inj h).2]
            simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
          simp [hu, U]
        · have hu : U e = B ∪ C := Finset.ext fun y ↦ ⟨fun hy ↦ by
            rcases Finset.mem_map.mp hy with ⟨x, hx, rfl⟩; exact (hBC x).mpr hx,
            fun hy ↦ Finset.mem_map.mpr ⟨e.symm y, (hBC _).mp (by simpa using hy), by simp⟩⟩
          have h1 : U e ∩ J = B := by
            rw [hu]; ext y; simp only [Finset.mem_inter, Finset.mem_union]
            exact ⟨fun ⟨h, hyJ⟩ ↦ h.resolve_right fun hyC ↦ (Finset.mem_sdiff.mp (hCJ hyC)).2 hyJ,
              fun hyB ↦ ⟨Or.inl hyB, hBJ hyB⟩⟩
          have h2 : U e \ J = C := by
            rw [hu]; ext y; simp only [Finset.mem_sdiff, Finset.mem_union]
            exact ⟨fun ⟨h, hyJ⟩ ↦ h.resolve_left fun hyB ↦ hyJ (hBJ hyB),
              fun hyC ↦ ⟨Or.inr hyC, (Finset.mem_sdiff.mp (hCJ hyC)).2⟩⟩
          exact ⟨h1.symm ▸ hBc, Prod.ext h1 h2⟩
      rw [hfeq, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card,
        Nat.card_congr (equivSplitPredLoc (· ∈ I) (· ∈ B ∪ C)), Nat.card_prod,
        card_equiv_of_card_eq_loc (by rw [Nat.card_eq_fintype_card, Fintype.card_coe])
          (by rw [Nat.card_eq_fintype_card, Fintype.card_coe, hBCcard]),
        card_equiv_of_card_eq_loc (card_subtype_notMem_loc I)
          (by rw [card_subtype_notMem_loc (B ∪ C), hBCcard, ← hcard])]
    change S.card = _; rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to hmaps]
    simp_rw [← Finset.card_eq_sum_ones]; rw [Finset.sum_congr rfl hfib, Finset.sum_const]
    simp only [smul_eq_mul, P, Finset.card_product, Finset.card_powersetCard,
      Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, ← hcard]
    rw [← Nat.choose_mul_factorial_mul_factorial hℓI,
      ← choose_mul_fac_loc (n := k - I.card) (r := J.card - ℓ)
        (m := k + ℓ - I.card - J.card) (by omega) (by omega)]; ring
  · have hemp : S = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun e he ↦
      let q := equiv_block_quadrant_cards hcard I J e (Finset.mem_filter.mp he).2
      hb ⟨q.1, q.2.1, q.2.2⟩
    have hJk : J.card ≤ Fintype.card β := Finset.card_le_univ J
    change S.card = _; rw [hemp, Finset.card_empty]
    by_cases h1 : ℓ ≤ I.card; swap; · simp [Nat.choose_eq_zero_of_lt (not_le.mp h1)]
    by_cases h2 : ℓ ≤ J.card; swap; · simp [Nat.choose_eq_zero_of_lt (not_le.mp h2)]
    simp [Nat.choose_eq_zero_of_lt (show Fintype.card β - J.card < I.card - ℓ by omega)]

private def permEraseTwoEquiv {k : ℕ} (i a j b : Fin k) (hai : a ≠ i) (hbj : b ≠ j) :
    {π : Equiv.Perm (Fin k) // π i = b ∧ π a = j} ≃
      ({x : Fin k // x ≠ i ∧ x ≠ a} ≃ {y : Fin k // y ≠ j ∧ y ≠ b}) where
  toFun π :=
    { toFun := fun x ↦ ⟨π.1 x.1,
        fun hy ↦ x.2.2 (π.1.injective (hy.trans π.2.2.symm)),
        fun hy ↦ x.2.1 (π.1.injective (hy.trans π.2.1.symm))⟩
      invFun := fun y ↦ ⟨π.1.symm y.1,
        fun hx ↦ y.2.2 (by rw [← π.1.apply_symm_apply y.1, hx, π.2.1]),
        fun hx ↦ y.2.1 (by rw [← π.1.apply_symm_apply y.1, hx, π.2.2])⟩
      left_inv := fun x ↦ Subtype.ext (π.1.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (π.1.apply_symm_apply y.1) }
  invFun e :=
    ⟨{ toFun := fun x ↦ if hx : x = i then b else if hxa : x = a then j else (e ⟨x, hx, hxa⟩).1
       invFun := fun y ↦
         if hy : y = b then i else if hyj : y = j then a else (e.symm ⟨y, hyj, hy⟩).1
       left_inv := fun x ↦ by
         by_cases hx : x = i
         · subst hx; simp
         · by_cases hxa : x = a
           · subst hxa; simp [hai, hbj.symm]
           · have h1 := (e ⟨x, hx, hxa⟩).2.1
             have h2 := (e ⟨x, hx, hxa⟩).2.2
             simp [hx, hxa, h1, h2]
       right_inv := fun y ↦ by
         by_cases hy : y = b
         · subst hy; simp
         · by_cases hyj : y = j
           · subst hyj; simp [hy, hai]
           · have h1 := (e.symm ⟨y, hyj, hy⟩).2.1
             have h2 := (e.symm ⟨y, hyj, hy⟩).2.2
             simp [hy, hyj, h1, h2] },
     ⟨by simp, by simp [hai]⟩⟩
  left_inv π := by
    ext x
    by_cases hx : x = i
    · subst hx; simp [π.2.1]
    · by_cases hxa : x = a
      · subst hxa; simp [hai, π.2.2]
      · simp [hx, hxa]
  right_inv e := by ext x; simp [x.2.1, x.2.2]

private def permEraseOneEquiv {k : ℕ} (i j : Fin k) :
    {π : Equiv.Perm (Fin k) // π i = j} ≃ ({x : Fin k // x ≠ i} ≃ {y : Fin k // y ≠ j}) where
  toFun π :=
    { toFun := fun x ↦ ⟨π.1 x.1, fun hy ↦ x.2 (π.1.injective (hy.trans π.2.symm))⟩
      invFun := fun y ↦ ⟨π.1.symm y.1,
        fun hx ↦ y.2 (by rw [← π.1.apply_symm_apply y.1, hx, π.2])⟩
      left_inv := fun x ↦ Subtype.ext (π.1.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (π.1.apply_symm_apply y.1) }
  invFun e :=
    ⟨{ toFun := fun x ↦ if hx : x = i then j else (e ⟨x, hx⟩).1
       invFun := fun y ↦ if hy : y = j then i else (e.symm ⟨y, hy⟩).1
       left_inv := fun x ↦ by
         by_cases hx : x = i
         · subst hx; simp
         · simp [hx, (e ⟨x, hx⟩).2]
       right_inv := fun y ↦ by
         by_cases hy : y = j
         · subst hy; simp
         · simp [hy, (e.symm ⟨y, hy⟩).2] }, by simp⟩
  left_inv π := by
    ext x
    by_cases hx : x = i
    · subst hx; simp [π.2]
    · simp [hx]
  right_inv e := by ext x; simp [x.2]

private lemma card_subtype_ne_two {k : ℕ} {i a : Fin k} (hai : a ≠ i) :
    Fintype.card {x : Fin k // x ≠ i ∧ x ≠ a} = k - 2 := by
  have hk : 2 ≤ k := by
    have hlt : 1 < Fintype.card (Fin k) := Fintype.one_lt_card_iff.mpr ⟨a, i, hai⟩
    rw [Fintype.card_fin] at hlt; omega
  have hdiff : ({x : Fin k // x ≠ i ∧ x ≠ a} : Type _) ≃
      ↥(Finset.univ \ ({i, a} : Finset (Fin k))) :=
    Equiv.subtypeEquivRight fun x ↦ by simp
  rw [Fintype.card_congr hdiff, Fintype.card_coe,
    Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
    Finset.card_pair hai.symm]

private lemma card_subtype_ne_one {k : ℕ} (i : Fin k) :
    Fintype.card {x : Fin k // x ≠ i} = k - 1 := by
  have hdiff : ({x : Fin k // x ≠ i} : Type _) ≃ ↥(Finset.univ \ ({i} : Finset (Fin k))) :=
    Equiv.subtypeEquivRight fun x ↦ by simp
  rw [Fintype.card_congr hdiff, Fintype.card_coe,
    Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
    Finset.card_singleton]

private lemma card_filter_lt_fin' {k : ℕ} (i : Fin k) :
    (Finset.univ.filter fun x : Fin k ↦ (x : ℕ) < i).card = i := by
  refine Eq.trans (Finset.card_bij (s := Finset.univ.filter fun x : Fin k ↦ (x : ℕ) < i)
    (t := Finset.range (i : ℕ)) (fun x _ ↦ (x : ℕ))
    (fun _ hx ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hx).2)
    (fun _ _ _ _ h ↦ Fin.val_injective h) ?_) (Finset.card_range _)
  intro n hn
  exact ⟨⟨n, (Finset.mem_range.mp hn).trans i.isLt⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hn⟩, rfl⟩

private lemma card_filter_gt_fin' {k : ℕ} (i : Fin k) :
    (Finset.univ.filter fun x : Fin k ↦ (i : ℕ) < x).card = k - i - 1 := by
  have hs := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin k))) (fun x ↦ (x : ℕ) < i)
  have hsplit : (Finset.univ.filter fun x : Fin k ↦ ¬ (x : ℕ) < i) =
      insert i (Finset.univ.filter fun x : Fin k ↦ (i : ℕ) < x) := by
    ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, not_lt]
    exact ⟨fun hx ↦ (eq_or_lt_of_le hx).imp (fun h ↦ Fin.ext h.symm) id,
      fun h ↦ by rcases h with rfl | h <;> omega⟩
  rw [hsplit, Finset.card_insert_of_notMem (by simp), card_filter_lt_fin',
    Finset.card_univ, Fintype.card_fin] at hs; omega

private lemma card_filter_lt_ne_two {k : ℕ} (i a : Fin k) :
    (Finset.univ.filter fun x : {x : Fin k // x ≠ i ∧ x ≠ a} ↦ (x.1 : ℕ) < i).card =
      if (a : ℕ) < i then (i : ℕ) - 1 else (i : ℕ) := by
  have hbij : (Finset.univ.filter fun x : {x : Fin k // x ≠ i ∧ x ≠ a} ↦ (x.1 : ℕ) < i).card =
      ((Finset.univ.filter fun x : Fin k ↦ (x : ℕ) < i).erase a).card := by
    refine Finset.card_bij (fun x _ ↦ x.1)
      (fun x hx ↦ Finset.mem_erase.mpr ⟨x.2.2, Finset.mem_filter.mpr
        ⟨Finset.mem_univ x.1, (Finset.mem_filter.mp hx).2⟩⟩)
      (fun x _ y _ h ↦ Subtype.ext h) ?_
    intro x hx
    obtain ⟨hxa, hxf⟩ := Finset.mem_erase.mp hx
    have hxi : (x : ℕ) < i := (Finset.mem_filter.mp hxf).2
    exact ⟨⟨x, fun h ↦ by subst h; exact Nat.lt_irrefl _ hxi, hxa⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxi⟩, rfl⟩
  rw [hbij]
  split_ifs with ha
  · rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩),
      card_filter_lt_fin']
  · have her : (Finset.univ.filter fun x : Fin k ↦ (x : ℕ) < i).erase a =
        Finset.univ.filter fun x : Fin k ↦ (x : ℕ) < i :=
      Finset.erase_eq_self.mpr fun h ↦ ha (Finset.mem_filter.mp h).2
    rw [her, card_filter_lt_fin']

private lemma card_filter_lt_ne_one {k : ℕ} (i : Fin k) :
    (Finset.univ.filter fun x : {x : Fin k // x ≠ i} ↦ (x.1 : ℕ) < i).card = i := by
  refine Eq.trans ?_ (card_filter_lt_fin' i)
  refine Finset.card_bij (t := Finset.univ.filter fun x : Fin k ↦ (x : ℕ) < i)
    (fun x _ ↦ x.1)
    (fun _ hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h) ?_
  intro x hx
  have hxi : (x : ℕ) < i := (Finset.mem_filter.mp hx).2
  exact ⟨⟨x, fun h ↦ by subst h; exact Nat.lt_irrefl _ hxi⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxi⟩, rfl⟩

private lemma card_sub_filter_lt_j_eq {k : ℕ} (i j : Fin k) (π : Equiv.Perm (Fin k)) :
    (Finset.univ.filter fun x : Fin k ↦ (x : ℕ) < i ∧ (π x : ℕ) < j).card =
      (Finset.univ.filter fun x : {x : Fin k // x ≠ i ∧ x ≠ π.symm j} ↦
        (x.1 : ℕ) < i ∧ (π x.1 : ℕ) < j).card := by
  refine Finset.card_bij
    (fun x hx ↦ ⟨x, fun h ↦ by subst h; exact Nat.lt_irrefl _ (Finset.mem_filter.mp hx).2.1,
      fun h ↦ by
        have hpxj := (Finset.mem_filter.mp hx).2.2
        rw [h, π.apply_symm_apply] at hpxj; exact Nat.lt_irrefl _ hpxj⟩)
    (fun _ hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩)
    (fun _ _ _ _ h ↦ congrArg Subtype.val h)
    (fun x hx ↦ ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩, rfl⟩)

private lemma card_permLevelPart_two_step {k : ℕ} (i j : Fin k) (ℓ : ℕ)
    (P : Fin k → Prop) [DecidablePred P] (Q : Fin k → Prop) [DecidablePred Q]
    (hPi : ¬ P i) (hQj : ¬ Q j) (Ilen Jlen : ℕ)
    (hIlen : ∀ a, P a →
      (Finset.univ.filter fun x : {x : Fin k // x ≠ i ∧ x ≠ a} ↦ (x.1 : ℕ) < i).card = Ilen)
    (hJlen : ∀ b, Q b →
      (Finset.univ.filter fun y : {y : Fin k // y ≠ j ∧ y ≠ b} ↦ (y.1 : ℕ) < j).card = Jlen) :
    (Finset.univ.filter fun π : Equiv.Perm (Fin k) ↦
        π ∈ permLevelSet k i j ℓ ∧ Q (π i) ∧ P (π.symm j)).card =
      (Finset.univ.filter P).card * (Finset.univ.filter Q).card *
        (Ilen.choose ℓ * Jlen.choose ℓ * ℓ.factorial *
          ((k - 2) - Jlen).choose (Ilen - ℓ) * (Ilen - ℓ).factorial *
          ((k - 2) - Ilen).choose (Jlen - ℓ) * (Jlen - ℓ).factorial *
          ((k - 2) + ℓ - Ilen - Jlen).factorial) := by
  let S := Finset.univ.filter fun π : Equiv.Perm (Fin k) ↦
    π ∈ permLevelSet k i j ℓ ∧ Q (π i) ∧ P (π.symm j)
  let A := Finset.univ.filter P
  let B := Finset.univ.filter Q
  have hmaps : ∀ π ∈ S, (π.symm j, π i) ∈ A ×ˢ B := fun π hπ ↦ by
    obtain ⟨_, hQ, hP⟩ := (Finset.mem_filter.mp hπ).2
    exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hQ⟩⟩
  have hfib : ∀ ab ∈ A ×ˢ B,
      (S.filter fun π ↦ (π.symm j, π i) = ab).card =
        Ilen.choose ℓ * Jlen.choose ℓ * ℓ.factorial *
          ((k - 2) - Jlen).choose (Ilen - ℓ) * (Ilen - ℓ).factorial *
          ((k - 2) - Ilen).choose (Jlen - ℓ) * (Jlen - ℓ).factorial *
          ((k - 2) + ℓ - Ilen - Jlen).factorial := by
    rintro ⟨a, b⟩ hab
    obtain ⟨haA, hbB⟩ := Finset.mem_product.mp hab
    have haP : P a := (Finset.mem_filter.mp haA).2
    have hbQ : Q b := (Finset.mem_filter.mp hbB).2
    have hai : a ≠ i := fun h ↦ hPi (h ▸ haP)
    have hbj : b ≠ j := fun h ↦ hQj (h ▸ hbQ)
    let α := {x : Fin k // x ≠ i ∧ x ≠ a}
    let β := {y : Fin k // y ≠ j ∧ y ≠ b}
    let I : Finset α := Finset.univ.filter fun x : α ↦ (x.1 : ℕ) < i
    let J : Finset β := Finset.univ.filter fun y : β ↦ (y.1 : ℕ) < j
    have hcardα : Fintype.card α = k - 2 := card_subtype_ne_two hai
    have hcardβ : Fintype.card β = k - 2 := card_subtype_ne_two hbj
    let Φ := permEraseTwoEquiv i a j b hai hbj
    have hsub_eq (π : Equiv.Perm (Fin k)) (hpi : π i = b) (hpa : π a = j) :
        (Finset.univ.filter fun x : Fin k ↦ (x : ℕ) < i ∧ (π x : ℕ) < j).card =
          (I.filter fun x ↦ (Φ ⟨π, hpi, hpa⟩ x) ∈ J).card := by
      have hsym : π.symm j = a := π.injective (by simp [hpa.symm])
      rw [card_sub_filter_lt_j_eq i j π, hsym]
      refine Finset.card_bij (fun x _ ↦ x)
        (fun _ hx ↦ let ⟨_, hxi, hpxj⟩ := Finset.mem_filter.mp hx
          Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxi⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpxj⟩⟩)
        (fun _ _ _ _ h ↦ h)
        (fun x hx ↦ let ⟨hxI, hxJ⟩ := Finset.mem_filter.mp hx
          ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (Finset.mem_filter.mp hxI).2, (Finset.mem_filter.mp hxJ).2⟩, rfl⟩)
    have hpred : (S.filter fun π ↦ (π.symm j, π i) = (a, b)).card =
        (Finset.univ.filter fun e : α ≃ β ↦ (I.filter fun x ↦ e x ∈ J).card = ℓ).card := by
      refine Finset.card_bij
        (fun π hπ ↦ Φ ⟨π, (Prod.mk.inj (Finset.mem_filter.mp hπ).2).2,
          by simp [← (Prod.mk.inj (Finset.mem_filter.mp hπ).2).1]⟩) ?_
        (fun _ _ _ _ heq ↦ congrArg Subtype.val (Φ.injective heq)) ?_
      · intro π hπ; obtain ⟨hπS, heq⟩ := Finset.mem_filter.mp hπ
        have hpi : π i = b := (Prod.mk.inj heq).2
        have hpa : π a = j := by simp [← (Prod.mk.inj heq).1]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (hsub_eq π hpi hpa).symm.trans (mem_permLevelSet_iff.mp (Finset.mem_filter.mp hπS).2.1)⟩
      · intro e he; have he_eq := Φ.apply_symm_apply e; set πs := Φ.symm e
        have hsym : πs.1.symm j = a := πs.1.injective (by simp [πs.2.2.symm])
        have hL : πs.1 ∈ permLevelSet k i j ℓ := by
          rw [mem_permLevelSet_iff, hsub_eq πs.1 πs.2.1 πs.2.2]
          exact he_eq ▸ (Finset.mem_filter.mp he).2
        have hQb : Q (πs.1 i) := by rw [πs.2.1]; exact hbQ
        have hPa : P (πs.1.symm j) := by rw [hsym]; exact haP
        exact ⟨πs.1, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hL, hQb, hPa⟩, Prod.ext hsym πs.2.1⟩, he_eq⟩
    rw [hpred, card_perm_equiv_block (hcardα.trans hcardβ.symm) I J ℓ, hIlen a haP,
      hJlen b hbQ, hcardα, hcardβ]
  change S.card = _; rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to hmaps]
  simp_rw [← Finset.card_eq_sum_ones]; rw [Finset.sum_congr rfl hfib, Finset.sum_const,
    smul_eq_mul, Finset.card_product]

/-! ### 2. Binomial-Product Cardinalities of `L_{ij\ell}^1 .. L_{ij\ell}^5` -/

/-- Binomial-product cardinality formula for `permLevelPart1 k i j ℓ`. -/
theorem card_permLevelPart1_eq_choose (k : ℕ) (i j : Fin k) (ℓ : ℕ) :
    (permLevelPart1 k i j ℓ).card =
      (i : ℕ).choose ℓ * (j : ℕ).choose ℓ * ℓ.factorial * ((i : ℕ) - ℓ) *
        (k - j - 1).choose ((i : ℕ) - ℓ - 1) * ((i : ℕ) - ℓ - 1).factorial * ((j : ℕ) - ℓ) *
        (k - i - 1).choose ((j : ℕ) - ℓ - 1) * ((j : ℕ) - ℓ - 1).factorial *
        (k + ℓ - i - j).factorial := by
  have heq : permLevelPart1 k i j ℓ = Finset.univ.filter fun π : Equiv.Perm (Fin k) ↦
      π ∈ permLevelSet k i j ℓ ∧ (π i : ℕ) < j ∧ (π.symm j : ℕ) < i := by
    ext π; simp [permLevelPart1_def]
  rw [heq, card_permLevelPart_two_step i j ℓ (fun a ↦ (a : ℕ) < i) (fun b ↦ (b : ℕ) < j)
    (Nat.lt_irrefl _) (Nat.lt_irrefl _) ((i : ℕ) - 1) ((j : ℕ) - 1)
    (fun a ha ↦ by rw [card_filter_lt_ne_two]; split_ifs; omega)
    (fun b hb ↦ by rw [card_filter_lt_ne_two]; split_ifs; omega),
    card_filter_lt_fin', card_filter_lt_fin']
  by_cases hb : ℓ < (i : ℕ) ∧ ℓ < (j : ℕ) ∧ (i : ℕ) + j ≤ k + ℓ
  · obtain ⟨hiℓ, hjℓ, hij⟩ := hb
    have hci := nat_mul_pred_choose_eq hiℓ
    have hcj := nat_mul_pred_choose_eq hjℓ
    rw [show k - 2 - ((j : ℕ) - 1) = k - j - 1 by omega,
      show k - 2 - ((i : ℕ) - 1) = k - i - 1 by omega,
      show (i : ℕ) - 1 - ℓ = (i : ℕ) - ℓ - 1 by omega,
      show (j : ℕ) - 1 - ℓ = (j : ℕ) - ℓ - 1 by omega,
      show k - 2 + ℓ - ((i : ℕ) - 1) - ((j : ℕ) - 1) = k + ℓ - i - j by omega]
    calc (i : ℕ) * j *
          (((i : ℕ) - 1).choose ℓ * ((j : ℕ) - 1).choose ℓ * ℓ.factorial *
            (k - j - 1).choose ((i : ℕ) - ℓ - 1) * ((i : ℕ) - ℓ - 1).factorial *
            (k - i - 1).choose ((j : ℕ) - ℓ - 1) * ((j : ℕ) - ℓ - 1).factorial *
            (k + ℓ - i - j).factorial)
        = ((i : ℕ) * ((i : ℕ) - 1).choose ℓ) * ((j : ℕ) * ((j : ℕ) - 1).choose ℓ) *
            (ℓ.factorial * (k - j - 1).choose ((i : ℕ) - ℓ - 1) *
              ((i : ℕ) - ℓ - 1).factorial * (k - i - 1).choose ((j : ℕ) - ℓ - 1) *
              ((j : ℕ) - ℓ - 1).factorial * (k + ℓ - i - j).factorial) := by ring
      _ = _ := by rw [hci, hcj]; ring
  · by_cases hi0 : (i : ℕ) = 0; · simp [hi0]
    by_cases hj0 : (j : ℕ) = 0; · simp [hj0]
    by_cases hiℓ : ℓ < (i : ℕ); swap
    · have h1 : (i : ℕ) - 1 < ℓ := by omega
      rcases eq_or_lt_of_le (not_lt.mp hiℓ) with rfl | hlt
      · simp [Nat.choose_eq_zero_of_lt h1]
      · simp [Nat.choose_eq_zero_of_lt h1, Nat.choose_eq_zero_of_lt hlt]
    by_cases hjℓ : ℓ < (j : ℕ); swap
    · have h1 : (j : ℕ) - 1 < ℓ := by omega
      rcases eq_or_lt_of_le (not_lt.mp hjℓ) with rfl | hlt
      · simp [Nat.choose_eq_zero_of_lt h1]
      · simp [Nat.choose_eq_zero_of_lt h1, Nat.choose_eq_zero_of_lt hlt]
    have hlt1 : k - 2 - ((j : ℕ) - 1) < (i : ℕ) - 1 - ℓ := by have := j.isLt; omega
    have hlt2 : k - j - 1 < (i : ℕ) - ℓ - 1 := by have := j.isLt; omega
    simp [Nat.choose_eq_zero_of_lt hlt1, Nat.choose_eq_zero_of_lt hlt2]

/-- Binomial-product cardinality formula for `permLevelPart2 k i j ℓ`. -/
theorem card_permLevelPart2_eq_choose (k : ℕ) (i j : Fin k) (ℓ : ℕ) :
    (permLevelPart2 k i j ℓ).card =
      (i : ℕ).choose ℓ * (j : ℕ).choose ℓ * ℓ.factorial *
        (k - j - 1).choose ((i : ℕ) - ℓ) * ((i : ℕ) - ℓ).factorial * ((j : ℕ) - ℓ) *
        (k - i - 1).choose ((j : ℕ) - ℓ - 1) * ((j : ℕ) - ℓ - 1).factorial *
        (k + ℓ - i - j).factorial := by
  have heq : permLevelPart2 k i j ℓ = Finset.univ.filter fun π : Equiv.Perm (Fin k) ↦
      π ∈ permLevelSet k i j ℓ ∧ (π i : ℕ) < j ∧ (i : ℕ) < π.symm j := by
    ext π; simp [permLevelPart2_def]
  rw [heq, card_permLevelPart_two_step i j ℓ (fun a ↦ (i : ℕ) < a) (fun b ↦ (b : ℕ) < j)
    (Nat.lt_irrefl _) (Nat.lt_irrefl _) (i : ℕ) ((j : ℕ) - 1)
    (fun a ha ↦ by rw [card_filter_lt_ne_two]; split_ifs; all_goals omega)
    (fun b hb ↦ by rw [card_filter_lt_ne_two]; split_ifs; omega),
    card_filter_gt_fin', card_filter_lt_fin']
  by_cases hb : ℓ ≤ (i : ℕ) ∧ ℓ < (j : ℕ) ∧ (i : ℕ) + j + 1 ≤ k + ℓ
  · obtain ⟨hiℓ, hjℓ, hij⟩ := hb
    have hcj := nat_mul_pred_choose_eq hjℓ
    have hck := nat_mul_pred_choose_eq (show (j : ℕ) - ℓ - 1 < k - i - 1 by omega)
    rw [show k - i - 1 - 1 = k - 2 - i by omega,
      show k - i - 1 - ((j : ℕ) - ℓ - 1) = k + ℓ - i - j by omega] at hck
    rw [show k - 2 - ((j : ℕ) - 1) = k - j - 1 by omega,
      show (j : ℕ) - 1 - ℓ = (j : ℕ) - ℓ - 1 by omega,
      show k - 2 + ℓ - i - ((j : ℕ) - 1) = k + ℓ - i - j - 1 by omega]
    calc (k - i - 1) * j *
          ((i : ℕ).choose ℓ * ((j : ℕ) - 1).choose ℓ * ℓ.factorial *
            (k - j - 1).choose ((i : ℕ) - ℓ) * ((i : ℕ) - ℓ).factorial *
            (k - 2 - i).choose ((j : ℕ) - ℓ - 1) * ((j : ℕ) - ℓ - 1).factorial *
            (k + ℓ - i - j - 1).factorial)
        = (i : ℕ).choose ℓ * (j * ((j : ℕ) - 1).choose ℓ) * ℓ.factorial *
            (k - j - 1).choose ((i : ℕ) - ℓ) * ((i : ℕ) - ℓ).factorial *
            ((k - i - 1) * (k - 2 - i).choose ((j : ℕ) - ℓ - 1)) *
            ((j : ℕ) - ℓ - 1).factorial * (k + ℓ - i - j - 1).factorial := by ring
      _ = _ := by
          rw [hcj, hck, ← Nat.mul_factorial_pred (show k + ℓ - i - j ≠ 0 by omega)]; ring
  · by_cases hj0 : (j : ℕ) = 0; · simp [hj0]
    by_cases hiℓ : ℓ ≤ (i : ℕ); swap; · simp [Nat.choose_eq_zero_of_lt (not_le.mp hiℓ)]
    by_cases hjℓ : ℓ < (j : ℕ); swap
    · have h1 : (j : ℕ) - 1 < ℓ := by omega
      rcases eq_or_lt_of_le (not_lt.mp hjℓ) with rfl | hlt
      · simp [Nat.choose_eq_zero_of_lt h1]
      · simp [Nat.choose_eq_zero_of_lt h1, Nat.choose_eq_zero_of_lt hlt]
    have hj_lt := j.isLt
    simp [Nat.choose_eq_zero_of_lt (show k - 2 - ((j : ℕ) - 1) < (i : ℕ) - ℓ by omega),
      Nat.choose_eq_zero_of_lt (show k - j - 1 < (i : ℕ) - ℓ by omega)]

/-- Binomial-product cardinality formula for `permLevelPart3 k i j ℓ`. -/
theorem card_permLevelPart3_eq_choose (k : ℕ) (i j : Fin k) (ℓ : ℕ) :
    (permLevelPart3 k i j ℓ).card =
      (i : ℕ).choose ℓ * (j : ℕ).choose ℓ * ℓ.factorial * ((i : ℕ) - ℓ) *
        (k - j - 1).choose ((i : ℕ) - ℓ - 1) * ((i : ℕ) - ℓ - 1).factorial *
        (k - i - 1).choose ((j : ℕ) - ℓ) * ((j : ℕ) - ℓ).factorial *
        (k + ℓ - i - j).factorial := by
  have heq : permLevelPart3 k i j ℓ = Finset.univ.filter fun π : Equiv.Perm (Fin k) ↦
      π ∈ permLevelSet k i j ℓ ∧ (j : ℕ) < π i ∧ (π.symm j : ℕ) < i := by
    ext π; simp [permLevelPart3_def]
  rw [heq, card_permLevelPart_two_step i j ℓ (fun a ↦ (a : ℕ) < i) (fun b ↦ (j : ℕ) < b)
    (Nat.lt_irrefl _) (Nat.lt_irrefl _) ((i : ℕ) - 1) (j : ℕ)
    (fun a ha ↦ by rw [card_filter_lt_ne_two]; split_ifs; omega)
    (fun b hb ↦ by rw [card_filter_lt_ne_two]; split_ifs; all_goals omega),
    card_filter_lt_fin', card_filter_gt_fin']
  by_cases hb : ℓ < (i : ℕ) ∧ ℓ ≤ (j : ℕ) ∧ (i : ℕ) + j + 1 ≤ k + ℓ
  · obtain ⟨hiℓ, hjℓ, hij⟩ := hb
    have hci := nat_mul_pred_choose_eq hiℓ
    have hck := nat_mul_pred_choose_eq (show (i : ℕ) - ℓ - 1 < k - j - 1 by omega)
    rw [show k - j - 1 - 1 = k - 2 - j by omega,
      show k - j - 1 - ((i : ℕ) - ℓ - 1) = k + ℓ - i - j by omega] at hck
    rw [show k - 2 - ((i : ℕ) - 1) = k - i - 1 by omega,
      show (i : ℕ) - 1 - ℓ = (i : ℕ) - ℓ - 1 by omega,
      show k - 2 + ℓ - ((i : ℕ) - 1) - j = k + ℓ - i - j - 1 by omega]
    calc (i : ℕ) * (k - j - 1) *
          (((i : ℕ) - 1).choose ℓ * (j : ℕ).choose ℓ * ℓ.factorial *
            (k - 2 - j).choose ((i : ℕ) - ℓ - 1) * ((i : ℕ) - ℓ - 1).factorial *
            (k - i - 1).choose ((j : ℕ) - ℓ) * ((j : ℕ) - ℓ).factorial *
            (k + ℓ - i - j - 1).factorial)
        = ((i : ℕ) * ((i : ℕ) - 1).choose ℓ) * (j : ℕ).choose ℓ * ℓ.factorial *
            ((k - j - 1) * (k - 2 - j).choose ((i : ℕ) - ℓ - 1)) *
            ((i : ℕ) - ℓ - 1).factorial * (k - i - 1).choose ((j : ℕ) - ℓ) *
            ((j : ℕ) - ℓ).factorial * (k + ℓ - i - j - 1).factorial := by ring
      _ = _ := by
          rw [hci, hck, ← Nat.mul_factorial_pred (show k + ℓ - i - j ≠ 0 by omega)]; ring
  · by_cases hi0 : (i : ℕ) = 0; · simp [hi0]
    by_cases hjℓ : ℓ ≤ (j : ℕ); swap; · simp [Nat.choose_eq_zero_of_lt (not_le.mp hjℓ)]
    by_cases hiℓ : ℓ < (i : ℕ); swap
    · have h1 : (i : ℕ) - 1 < ℓ := by omega
      rcases eq_or_lt_of_le (not_lt.mp hiℓ) with rfl | hlt
      · simp [Nat.choose_eq_zero_of_lt h1]
      · simp [Nat.choose_eq_zero_of_lt h1, Nat.choose_eq_zero_of_lt hlt]
    have hi_lt := i.isLt
    have hij : k + ℓ ≤ (i : ℕ) + j := by omega
    simp [Nat.choose_eq_zero_of_lt (show k - 2 - ((i : ℕ) - 1) < (j : ℕ) - ℓ by omega),
      Nat.choose_eq_zero_of_lt (show k - i - 1 < (j : ℕ) - ℓ by omega)]

/-- Binomial-product cardinality formula for `permLevelPart4 k i j ℓ`. -/
theorem card_permLevelPart4_eq_choose (k : ℕ) (i j : Fin k) (ℓ : ℕ) :
    (permLevelPart4 k i j ℓ).card =
      (i : ℕ).choose ℓ * (j : ℕ).choose ℓ * ℓ.factorial *
        (k - j - 1).choose ((i : ℕ) - ℓ) * ((i : ℕ) - ℓ).factorial *
        (k - i - 1).choose ((j : ℕ) - ℓ) * ((j : ℕ) - ℓ).factorial *
        (k + ℓ - i - j - 1) ^ 2 * (k + ℓ - i - j - 2).factorial := by
  have heq : permLevelPart4 k i j ℓ = Finset.univ.filter fun π : Equiv.Perm (Fin k) ↦
      π ∈ permLevelSet k i j ℓ ∧ (j : ℕ) < π i ∧ (i : ℕ) < π.symm j := by
    ext π; simp [permLevelPart4_def]
  rw [heq, card_permLevelPart_two_step i j ℓ (fun a ↦ (i : ℕ) < a) (fun b ↦ (j : ℕ) < b)
    (Nat.lt_irrefl _) (Nat.lt_irrefl _) (i : ℕ) (j : ℕ)
    (fun a ha ↦ by rw [card_filter_lt_ne_two]; split_ifs; all_goals omega)
    (fun b hb ↦ by rw [card_filter_lt_ne_two]; split_ifs; all_goals omega),
    card_filter_gt_fin', card_filter_gt_fin']
  by_cases hb : ℓ ≤ (i : ℕ) ∧ ℓ ≤ (j : ℕ) ∧ (i : ℕ) + j + 2 ≤ k + ℓ
  · obtain ⟨hiℓ, hjℓ, hij⟩ := hb
    have hci := nat_mul_pred_choose_eq (show (i : ℕ) - ℓ < k - j - 1 by omega)
    have hcj := nat_mul_pred_choose_eq (show (j : ℕ) - ℓ < k - i - 1 by omega)
    rw [show k - j - 1 - 1 = k - 2 - j by omega,
      show k - j - 1 - ((i : ℕ) - ℓ) = k + ℓ - i - j - 1 by omega] at hci
    rw [show k - i - 1 - 1 = k - 2 - i by omega,
      show k - i - 1 - ((j : ℕ) - ℓ) = k + ℓ - i - j - 1 by omega] at hcj
    rw [show k - 2 + ℓ - i - j = k + ℓ - i - j - 2 by omega]
    calc (k - i - 1) * (k - j - 1) *
          ((i : ℕ).choose ℓ * (j : ℕ).choose ℓ * ℓ.factorial *
            (k - 2 - j).choose ((i : ℕ) - ℓ) * ((i : ℕ) - ℓ).factorial *
            (k - 2 - i).choose ((j : ℕ) - ℓ) * ((j : ℕ) - ℓ).factorial *
            (k + ℓ - i - j - 2).factorial)
        = (i : ℕ).choose ℓ * (j : ℕ).choose ℓ * ℓ.factorial *
            ((k - j - 1) * (k - 2 - j).choose ((i : ℕ) - ℓ)) * ((i : ℕ) - ℓ).factorial *
            ((k - i - 1) * (k - 2 - i).choose ((j : ℕ) - ℓ)) * ((j : ℕ) - ℓ).factorial *
            (k + ℓ - i - j - 2).factorial := by ring
      _ = _ := by rw [hci, hcj]; ring
  · by_cases hiℓ : ℓ ≤ (i : ℕ); swap; · simp [Nat.choose_eq_zero_of_lt (not_le.mp hiℓ)]
    by_cases hjℓ : ℓ ≤ (j : ℕ); swap; · simp [Nat.choose_eq_zero_of_lt (not_le.mp hjℓ)]
    rcases eq_or_lt_of_le (show k + ℓ ≤ (i : ℕ) + j + 1 by omega) with heq1 | hlt1
    · have hk0 : k + ℓ - i - j - 1 = 0 := by omega
      by_cases hki : k - i - 1 = 0
      · simp [hk0, hki]
      · by_cases hkj : k - j - 1 = 0
        · simp [hk0, hkj]
        · have hi_lt := i.isLt
          have hj_lt := j.isLt
          have h1 : k - 2 - (j : ℕ) < (i : ℕ) - ℓ := by omega
          simp [hk0, Nat.choose_eq_zero_of_lt h1]
    · have hj_lt := j.isLt
      simp [Nat.choose_eq_zero_of_lt (show k - 2 - (j : ℕ) < (i : ℕ) - ℓ by omega),
        Nat.choose_eq_zero_of_lt (show k - j - 1 < (i : ℕ) - ℓ by omega)]

/-- Binomial-product cardinality formula for `permLevelPart5 k i j ℓ`. -/
theorem card_permLevelPart5_eq_choose (k : ℕ) (i j : Fin k) (ℓ : ℕ) :
    (permLevelPart5 k i j ℓ).card =
      (i : ℕ).choose ℓ * (j : ℕ).choose ℓ * ℓ.factorial *
        (k - j - 1).choose ((i : ℕ) - ℓ) * ((i : ℕ) - ℓ).factorial *
        (k - i - 1).choose ((j : ℕ) - ℓ) * ((j : ℕ) - ℓ).factorial *
        (k + ℓ - i - j - 1).factorial := by
  let α := {x : Fin k // x ≠ i}
  let β := {y : Fin k // y ≠ j}
  let I : Finset α := Finset.univ.filter fun x : α ↦ (x.1 : ℕ) < i
  let J : Finset β := Finset.univ.filter fun y : β ↦ (y.1 : ℕ) < j
  let Φ := permEraseOneEquiv i j
  have hsub_eq (π : Equiv.Perm (Fin k)) (hp : π i = j) :
      (Finset.univ.filter fun a : Fin k ↦ (a : ℕ) < i ∧ (π a : ℕ) < j).card =
        (I.filter fun x ↦ (Φ ⟨π, hp⟩ x) ∈ J).card :=
    Finset.card_bij
      (fun a ha ↦ ⟨a, fun h ↦ by subst h; exact Nat.lt_irrefl _ (Finset.mem_filter.mp ha).2.1⟩)
      (fun _ ha ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ha).2.1⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ha).2.2⟩⟩)
      (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun x hx ↦ ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2,
        (Finset.mem_filter.mp (Finset.mem_filter.mp hx).2).2⟩, rfl⟩)
  have hbij : (permLevelPart5 k i j ℓ).card =
      (Finset.univ.filter fun e : α ≃ β ↦ (I.filter fun x ↦ e x ∈ J).card = ℓ).card := by
    refine Finset.card_bij (fun π hπ ↦ Φ ⟨π, (mem_permLevelPart5_iff.mp hπ).2⟩) ?_
      (fun _ _ _ _ heq ↦ congrArg Subtype.val (Φ.injective heq)) ?_
    · intro π hπ; obtain ⟨hL, hp⟩ := mem_permLevelPart5_iff.mp hπ
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (hsub_eq π hp).symm.trans (mem_permLevelSet_iff.mp hL)⟩
    · intro e he; have he_eq := Φ.apply_symm_apply e; set πs := Φ.symm e
      have hL : πs.1 ∈ permLevelSet k i j ℓ := by
        rw [mem_permLevelSet_iff, hsub_eq πs.1 πs.2]; exact he_eq ▸ (Finset.mem_filter.mp he).2
      exact ⟨πs.1, mem_permLevelPart5_iff.mpr ⟨hL, πs.2⟩, he_eq⟩
  have hca : Fintype.card α = k - 1 := card_subtype_ne_one i
  have hcb : Fintype.card β = k - 1 := card_subtype_ne_one j
  rw [hbij, card_perm_equiv_block (hca.trans hcb.symm) I J ℓ, hca, hcb,
    card_filter_lt_ne_one, card_filter_lt_ne_one]
  rw [show k - 1 - (j : ℕ) = k - j - 1 by omega, show k - 1 - (i : ℕ) = k - i - 1 by omega,
    show k - 1 + ℓ - (i : ℕ) - (j : ℕ) = k + ℓ - i - j - 1 by omega]

/-! ### 3. Natural-Number Ratio Identities and Simplified Factorial Ratios -/

private lemma nat_mul_sub_of_denom {A L C D D_L N M : ℕ}
    (hAD : A * D = N) (hCD : C * D = D_L) (hL : L * D_L = N * M) (hD : 0 < D) :
    A * M = L * C := by
  rw [← Nat.mul_right_cancel_iff hD]
  calc (A * M) * D = (A * D) * M := by ring
    _ = N * M := by rw [hAD]
    _ = L * D_L := hL.symm
    _ = (L * C) * D := by rw [← hCD]; ring

private lemma cast_card_of_ratios {A L C D D_L N M : ℕ}
    (h1 : A * M = L * C) (h2 : L * D_L = N * M) (h3 : C * D = D_L) (hM : 0 < M) (hD : 0 < D) :
    (A : ℝ) = (N : ℝ) / (D : ℝ) := by
  rw [eq_div_iff (by positivity)]
  have hrel : (A * D) * M = N * M := calc
    (A * D) * M = (A * M) * D := by ring
    _ = L * (C * D) := by rw [h1]; ring
    _ = L * D_L := by rw [h3]
    _ = N * M := h2
  exact_mod_cast Nat.eq_of_mul_eq_mul_right hM hrel

private lemma permLevelSet_denom_split {k : ℕ} (i j : Fin k) {ℓ : ℕ}
    (hℓi : ℓ ≤ i) (hℓj : ℓ ≤ j) (hij : (i : ℕ) + j ≤ k + ℓ) :
    (permLevelSet k i j ℓ).card * (((i : ℕ) - ℓ).factorial * ((j : ℕ) - ℓ).factorial *
        (k + ℓ - i - j).factorial * ℓ.factorial) =
      ((i : ℕ).factorial * (j : ℕ).factorial * (k - i - 1).factorial * (k - j - 1).factorial) *
        ((k - i) * (k - j)) := by
  have hL := card_permLevelSet_mul_denominators (Nat.le_of_lt i.isLt) (Nat.le_of_lt j.isLt)
    hℓi hℓj hij
  rw [hL, ← Nat.mul_factorial_pred (show k - (i : ℕ) ≠ 0 by have := i.isLt; omega),
    ← Nat.mul_factorial_pred (show k - (j : ℕ) ≠ 0 by have := j.isLt; omega)]
  ring

/-- Natural-number ratio `(k - i)(k - j)|L^1| = (i - ℓ)(j - ℓ)|L|` within support bounds. -/
theorem card_permLevelPart1_mul_sub {k : ℕ} (i j : Fin k) {ℓ : ℕ}
    (hℓi : ℓ ≤ i) (hℓj : ℓ ≤ j) (hij : (i : ℕ) + j ≤ k + ℓ) :
    (permLevelPart1 k i j ℓ).card * ((k - i) * (k - j)) =
      (permLevelSet k i j ℓ).card * (((i : ℕ) - ℓ) * ((j : ℕ) - ℓ)) := by
  by_cases hb : ℓ < (i : ℕ) ∧ ℓ < (j : ℕ)
  · obtain ⟨hiℓ, hjℓ⟩ := hb
    have hdi : 0 < (i : ℕ) - ℓ := Nat.sub_pos_of_lt hiℓ
    have hdj : 0 < (j : ℕ) - ℓ := Nat.sub_pos_of_lt hjℓ
    refine nat_mul_sub_of_denom
      (D := ((i : ℕ) - ℓ - 1).factorial * ((j : ℕ) - ℓ - 1).factorial *
        (k + ℓ - i - j).factorial * ℓ.factorial)
      ?_ ?_ (permLevelSet_denom_split i j hℓi hℓj hij)
      (Nat.pos_of_ne_zero (by positivity))
    · rw [card_permLevelPart1_eq_choose]
      calc ((i : ℕ).choose ℓ * (j : ℕ).choose ℓ * ℓ.factorial * ((i : ℕ) - ℓ) *
              (k - j - 1).choose ((i : ℕ) - ℓ - 1) * ((i : ℕ) - ℓ - 1).factorial *
              ((j : ℕ) - ℓ) * (k - i - 1).choose ((j : ℕ) - ℓ - 1) *
              ((j : ℕ) - ℓ - 1).factorial * (k + ℓ - i - j).factorial) *
            (((i : ℕ) - ℓ - 1).factorial * ((j : ℕ) - ℓ - 1).factorial *
              (k + ℓ - i - j).factorial * ℓ.factorial)
          = ((i : ℕ).choose ℓ * ℓ.factorial * (((i : ℕ) - ℓ) * ((i : ℕ) - ℓ - 1).factorial)) *
              ((j : ℕ).choose ℓ * ℓ.factorial * (((j : ℕ) - ℓ) * ((j : ℕ) - ℓ - 1).factorial)) *
              ((k - i - 1).choose ((j : ℕ) - ℓ - 1) * ((j : ℕ) - ℓ - 1).factorial *
                (k + ℓ - i - j).factorial) *
              ((k - j - 1).choose ((i : ℕ) - ℓ - 1) * ((i : ℕ) - ℓ - 1).factorial *
                (k + ℓ - i - j).factorial) := by ring
        _ = _ := by
            rw [Nat.mul_factorial_pred hdi.ne', Nat.mul_factorial_pred hdj.ne',
              choose_mul_fac_loc hℓi rfl, choose_mul_fac_loc hℓj rfl,
              choose_mul_fac_loc (n := k - i - 1) (r := (j : ℕ) - ℓ - 1)
                (m := k + ℓ - i - j) (by omega) (by omega),
              choose_mul_fac_loc (n := k - j - 1) (r := (i : ℕ) - ℓ - 1)
                (m := k + ℓ - i - j) (by omega) (by omega)]
    · calc (((i : ℕ) - ℓ) * ((j : ℕ) - ℓ)) *
            (((i : ℕ) - ℓ - 1).factorial * ((j : ℕ) - ℓ - 1).factorial *
              (k + ℓ - i - j).factorial * ℓ.factorial)
          = (((i : ℕ) - ℓ) * ((i : ℕ) - ℓ - 1).factorial) *
              (((j : ℕ) - ℓ) * ((j : ℕ) - ℓ - 1).factorial) *
              (k + ℓ - i - j).factorial * ℓ.factorial := by ring
        _ = _ := by rw [Nat.mul_factorial_pred hdi.ne', Nat.mul_factorial_pred hdj.ne']
  · rcases not_and_or.mp hb with h | h
    · simp [card_permLevelPart1_eq_choose, show (i : ℕ) - ℓ = 0 by omega]
    · simp [card_permLevelPart1_eq_choose, show (j : ℕ) - ℓ = 0 by omega]

/-- Natural-number ratio `(k - i)(k - j)|L^2| = (j - ℓ)(k + ℓ - i - j)|L|` within bounds. -/
theorem card_permLevelPart2_mul_sub {k : ℕ} (i j : Fin k) {ℓ : ℕ}
    (hℓi : ℓ ≤ i) (hℓj : ℓ ≤ j) (hij : (i : ℕ) + j ≤ k + ℓ) :
    (permLevelPart2 k i j ℓ).card * ((k - i) * (k - j)) =
      (permLevelSet k i j ℓ).card * (((j : ℕ) - ℓ) * (k + ℓ - i - j)) := by
  by_cases hb : ℓ < (j : ℕ) ∧ (i : ℕ) + j + 1 ≤ k + ℓ
  · obtain ⟨hjℓ, hij1⟩ := hb
    have hdj : 0 < (j : ℕ) - ℓ := Nat.sub_pos_of_lt hjℓ
    have hdk : 0 < k + ℓ - (i : ℕ) - j := by omega
    refine nat_mul_sub_of_denom
      (D := ((i : ℕ) - ℓ).factorial * ((j : ℕ) - ℓ - 1).factorial *
        (k + ℓ - i - j - 1).factorial * ℓ.factorial)
      ?_ ?_ (permLevelSet_denom_split i j hℓi hℓj hij)
      (Nat.pos_of_ne_zero (by positivity))
    · rw [card_permLevelPart2_eq_choose]
      calc ((i : ℕ).choose ℓ * (j : ℕ).choose ℓ * ℓ.factorial *
              (k - j - 1).choose ((i : ℕ) - ℓ) * ((i : ℕ) - ℓ).factorial * ((j : ℕ) - ℓ) *
              (k - i - 1).choose ((j : ℕ) - ℓ - 1) * ((j : ℕ) - ℓ - 1).factorial *
              (k + ℓ - i - j).factorial) *
            (((i : ℕ) - ℓ).factorial * ((j : ℕ) - ℓ - 1).factorial *
              (k + ℓ - i - j - 1).factorial * ℓ.factorial)
          = ((i : ℕ).choose ℓ * ℓ.factorial * ((i : ℕ) - ℓ).factorial) *
              ((j : ℕ).choose ℓ * ℓ.factorial * (((j : ℕ) - ℓ) * ((j : ℕ) - ℓ - 1).factorial)) *
              ((k - i - 1).choose ((j : ℕ) - ℓ - 1) * ((j : ℕ) - ℓ - 1).factorial *
                (k + ℓ - i - j).factorial) *
              ((k - j - 1).choose ((i : ℕ) - ℓ) * ((i : ℕ) - ℓ).factorial *
                (k + ℓ - i - j - 1).factorial) := by ring
        _ = _ := by
            rw [Nat.mul_factorial_pred hdj.ne', choose_mul_fac_loc hℓi rfl,
              choose_mul_fac_loc hℓj rfl,
              choose_mul_fac_loc (n := k - i - 1) (r := (j : ℕ) - ℓ - 1)
                (m := k + ℓ - i - j) (by omega) (by omega),
              choose_mul_fac_loc (n := k - j - 1) (r := (i : ℕ) - ℓ)
                (m := k + ℓ - i - j - 1) (by omega) (by omega)]
    · calc (((j : ℕ) - ℓ) * (k + ℓ - i - j)) *
            (((i : ℕ) - ℓ).factorial * ((j : ℕ) - ℓ - 1).factorial *
              (k + ℓ - i - j - 1).factorial * ℓ.factorial)
          = ((i : ℕ) - ℓ).factorial * (((j : ℕ) - ℓ) * ((j : ℕ) - ℓ - 1).factorial) *
              ((k + ℓ - i - j) * (k + ℓ - i - j - 1).factorial) * ℓ.factorial := by ring
        _ = _ := by rw [Nat.mul_factorial_pred hdj.ne', Nat.mul_factorial_pred hdk.ne']
  · rcases not_and_or.mp hb with h | h
    · simp [card_permLevelPart2_eq_choose, show (j : ℕ) - ℓ = 0 by omega]
    · have hk0 : k + ℓ - i - j = 0 := by omega
      have hlt : k - j - 1 < (i : ℕ) - ℓ := by have := j.isLt; omega
      simp [card_permLevelPart2_eq_choose, hk0, Nat.choose_eq_zero_of_lt hlt]

/-- Natural-number ratio `(k - i)(k - j)|L^3| = (i - ℓ)(k + ℓ - i - j)|L|` within bounds. -/
theorem card_permLevelPart3_mul_sub {k : ℕ} (i j : Fin k) {ℓ : ℕ}
    (hℓi : ℓ ≤ i) (hℓj : ℓ ≤ j) (hij : (i : ℕ) + j ≤ k + ℓ) :
    (permLevelPart3 k i j ℓ).card * ((k - i) * (k - j)) =
      (permLevelSet k i j ℓ).card * (((i : ℕ) - ℓ) * (k + ℓ - i - j)) := by
  by_cases hb : ℓ < (i : ℕ) ∧ (i : ℕ) + j + 1 ≤ k + ℓ
  · obtain ⟨hiℓ, hij1⟩ := hb
    have hdi : 0 < (i : ℕ) - ℓ := Nat.sub_pos_of_lt hiℓ
    have hdk : 0 < k + ℓ - (i : ℕ) - j := by omega
    refine nat_mul_sub_of_denom
      (D := ((i : ℕ) - ℓ - 1).factorial * ((j : ℕ) - ℓ).factorial *
        (k + ℓ - i - j - 1).factorial * ℓ.factorial)
      ?_ ?_ (permLevelSet_denom_split i j hℓi hℓj hij)
      (Nat.pos_of_ne_zero (by positivity))
    · rw [card_permLevelPart3_eq_choose]
      calc ((i : ℕ).choose ℓ * (j : ℕ).choose ℓ * ℓ.factorial * ((i : ℕ) - ℓ) *
              (k - j - 1).choose ((i : ℕ) - ℓ - 1) * ((i : ℕ) - ℓ - 1).factorial *
              (k - i - 1).choose ((j : ℕ) - ℓ) * ((j : ℕ) - ℓ).factorial *
              (k + ℓ - i - j).factorial) *
            (((i : ℕ) - ℓ - 1).factorial * ((j : ℕ) - ℓ).factorial *
              (k + ℓ - i - j - 1).factorial * ℓ.factorial)
          = ((i : ℕ).choose ℓ * ℓ.factorial * (((i : ℕ) - ℓ) * ((i : ℕ) - ℓ - 1).factorial)) *
              ((j : ℕ).choose ℓ * ℓ.factorial * ((j : ℕ) - ℓ).factorial) *
              ((k - i - 1).choose ((j : ℕ) - ℓ) * ((j : ℕ) - ℓ).factorial *
                (k + ℓ - i - j - 1).factorial) *
              ((k - j - 1).choose ((i : ℕ) - ℓ - 1) * ((i : ℕ) - ℓ - 1).factorial *
                (k + ℓ - i - j).factorial) := by ring
        _ = _ := by
            rw [Nat.mul_factorial_pred hdi.ne', choose_mul_fac_loc hℓi rfl,
              choose_mul_fac_loc hℓj rfl,
              choose_mul_fac_loc (n := k - i - 1) (r := (j : ℕ) - ℓ)
                (m := k + ℓ - i - j - 1) (by omega) (by omega),
              choose_mul_fac_loc (n := k - j - 1) (r := (i : ℕ) - ℓ - 1)
                (m := k + ℓ - i - j) (by omega) (by omega)]
    · calc (((i : ℕ) - ℓ) * (k + ℓ - i - j)) *
            (((i : ℕ) - ℓ - 1).factorial * ((j : ℕ) - ℓ).factorial *
              (k + ℓ - i - j - 1).factorial * ℓ.factorial)
          = (((i : ℕ) - ℓ) * ((i : ℕ) - ℓ - 1).factorial) * ((j : ℕ) - ℓ).factorial *
              ((k + ℓ - i - j) * (k + ℓ - i - j - 1).factorial) * ℓ.factorial := by ring
        _ = _ := by rw [Nat.mul_factorial_pred hdi.ne', Nat.mul_factorial_pred hdk.ne']
  · rcases not_and_or.mp hb with h | h
    · simp [card_permLevelPart3_eq_choose, show (i : ℕ) - ℓ = 0 by omega]
    · have hk0 : k + ℓ - i - j = 0 := by omega
      have hlt : k - i - 1 < (j : ℕ) - ℓ := by have := i.isLt; omega
      simp [card_permLevelPart3_eq_choose, hk0, Nat.choose_eq_zero_of_lt hlt]

/-- Natural-number ratio `(k - i)(k - j)|L^4| = (k + ℓ - i - j)(k + ℓ - i - j - 1)|L|`. -/
theorem card_permLevelPart4_mul_sub {k : ℕ} (i j : Fin k) {ℓ : ℕ}
    (hℓi : ℓ ≤ i) (hℓj : ℓ ≤ j) (hij : (i : ℕ) + j ≤ k + ℓ) :
    (permLevelPart4 k i j ℓ).card * ((k - i) * (k - j)) =
      (permLevelSet k i j ℓ).card * ((k + ℓ - i - j) * (k + ℓ - i - j - 1)) := by
  by_cases hb : (i : ℕ) + j + 2 ≤ k + ℓ
  · have hdk : 0 < k + ℓ - (i : ℕ) - j := by omega
    have hdk1 : 0 < k + ℓ - (i : ℕ) - j - 1 := by omega
    refine nat_mul_sub_of_denom
      (D := ((i : ℕ) - ℓ).factorial * ((j : ℕ) - ℓ).factorial *
        (k + ℓ - i - j - 2).factorial * ℓ.factorial)
      ?_ ?_ (permLevelSet_denom_split i j hℓi hℓj hij)
      (Nat.pos_of_ne_zero (by positivity))
    · rw [card_permLevelPart4_eq_choose]
      calc ((i : ℕ).choose ℓ * (j : ℕ).choose ℓ * ℓ.factorial *
              (k - j - 1).choose ((i : ℕ) - ℓ) * ((i : ℕ) - ℓ).factorial *
              (k - i - 1).choose ((j : ℕ) - ℓ) * ((j : ℕ) - ℓ).factorial *
              (k + ℓ - i - j - 1) ^ 2 * (k + ℓ - i - j - 2).factorial) *
            (((i : ℕ) - ℓ).factorial * ((j : ℕ) - ℓ).factorial *
              (k + ℓ - i - j - 2).factorial * ℓ.factorial)
          = ((i : ℕ).choose ℓ * ℓ.factorial * ((i : ℕ) - ℓ).factorial) *
              ((j : ℕ).choose ℓ * ℓ.factorial * ((j : ℕ) - ℓ).factorial) *
              ((k - i - 1).choose ((j : ℕ) - ℓ) * ((j : ℕ) - ℓ).factorial *
                ((k + ℓ - i - j - 1) * (k + ℓ - i - j - 2).factorial)) *
              ((k - j - 1).choose ((i : ℕ) - ℓ) * ((i : ℕ) - ℓ).factorial *
                ((k + ℓ - i - j - 1) * (k + ℓ - i - j - 2).factorial)) := by ring
        _ = _ := by
            rw [show (k + ℓ - i - j - 2 : ℕ) = k + ℓ - i - j - 1 - 1 by omega,
              Nat.mul_factorial_pred hdk1.ne', choose_mul_fac_loc hℓi rfl,
              choose_mul_fac_loc hℓj rfl,
              choose_mul_fac_loc (n := k - i - 1) (r := (j : ℕ) - ℓ)
                (m := k + ℓ - i - j - 1) (by omega) (by omega),
              choose_mul_fac_loc (n := k - j - 1) (r := (i : ℕ) - ℓ)
                (m := k + ℓ - i - j - 1) (by omega) (by omega)]
    · calc ((k + ℓ - i - j) * (k + ℓ - i - j - 1)) *
            (((i : ℕ) - ℓ).factorial * ((j : ℕ) - ℓ).factorial *
              (k + ℓ - i - j - 2).factorial * ℓ.factorial)
          = ((i : ℕ) - ℓ).factorial * ((j : ℕ) - ℓ).factorial *
              ((k + ℓ - i - j) * ((k + ℓ - i - j - 1) * (k + ℓ - i - j - 2).factorial)) *
              ℓ.factorial := by ring
        _ = _ := by
            rw [show (k + ℓ - i - j - 2 : ℕ) = k + ℓ - i - j - 1 - 1 by omega,
              Nat.mul_factorial_pred hdk1.ne', Nat.mul_factorial_pred hdk.ne']
  · rcases eq_or_lt_of_le (show k + ℓ ≤ (i : ℕ) + j + 1 by omega) with heq1 | hlt1
    · simp [card_permLevelPart4_eq_choose, show k + ℓ - i - j - 1 = 0 by omega]
    · have hk0 : k + ℓ - i - j = 0 := by omega
      have hlt : k - j - 1 < (i : ℕ) - ℓ := by have := j.isLt; omega
      simp [card_permLevelPart4_eq_choose, hk0, Nat.choose_eq_zero_of_lt hlt]

/-- Natural-number ratio `(k - i)(k - j)|L^5| = (k + ℓ - i - j)|L|` within support bounds. -/
theorem card_permLevelPart5_mul_sub {k : ℕ} (i j : Fin k) {ℓ : ℕ}
    (hℓi : ℓ ≤ i) (hℓj : ℓ ≤ j) (hij : (i : ℕ) + j ≤ k + ℓ) :
    (permLevelPart5 k i j ℓ).card * ((k - i) * (k - j)) =
      (permLevelSet k i j ℓ).card * (k + ℓ - i - j) := by
  by_cases hij1 : (i : ℕ) + j + 1 ≤ k + ℓ
  · have hdk : 0 < k + ℓ - (i : ℕ) - j := by omega
    refine nat_mul_sub_of_denom
      (D := ((i : ℕ) - ℓ).factorial * ((j : ℕ) - ℓ).factorial *
        (k + ℓ - i - j - 1).factorial * ℓ.factorial)
      ?_ ?_ (permLevelSet_denom_split i j hℓi hℓj hij)
      (Nat.pos_of_ne_zero (by positivity))
    · rw [card_permLevelPart5_eq_choose]
      calc ((i : ℕ).choose ℓ * (j : ℕ).choose ℓ * ℓ.factorial *
              (k - j - 1).choose ((i : ℕ) - ℓ) * ((i : ℕ) - ℓ).factorial *
              (k - i - 1).choose ((j : ℕ) - ℓ) * ((j : ℕ) - ℓ).factorial *
              (k + ℓ - i - j - 1).factorial) *
            (((i : ℕ) - ℓ).factorial * ((j : ℕ) - ℓ).factorial *
              (k + ℓ - i - j - 1).factorial * ℓ.factorial)
          = ((i : ℕ).choose ℓ * ℓ.factorial * ((i : ℕ) - ℓ).factorial) *
              ((j : ℕ).choose ℓ * ℓ.factorial * ((j : ℕ) - ℓ).factorial) *
              ((k - i - 1).choose ((j : ℕ) - ℓ) * ((j : ℕ) - ℓ).factorial *
                (k + ℓ - i - j - 1).factorial) *
              ((k - j - 1).choose ((i : ℕ) - ℓ) * ((i : ℕ) - ℓ).factorial *
                (k + ℓ - i - j - 1).factorial) := by ring
        _ = _ := by
            rw [choose_mul_fac_loc hℓi rfl, choose_mul_fac_loc hℓj rfl,
              choose_mul_fac_loc (n := k - i - 1) (r := (j : ℕ) - ℓ)
                (m := k + ℓ - i - j - 1) (by omega) (by omega),
              choose_mul_fac_loc (n := k - j - 1) (r := (i : ℕ) - ℓ)
                (m := k + ℓ - i - j - 1) (by omega) (by omega)]
    · calc (k + ℓ - i - j) *
            (((i : ℕ) - ℓ).factorial * ((j : ℕ) - ℓ).factorial *
              (k + ℓ - i - j - 1).factorial * ℓ.factorial)
          = ((i : ℕ) - ℓ).factorial * ((j : ℕ) - ℓ).factorial *
              ((k + ℓ - i - j) * (k + ℓ - i - j - 1).factorial) * ℓ.factorial := by ring
        _ = _ := by rw [Nat.mul_factorial_pred hdk.ne']
  · have hk0 : k + ℓ - i - j = 0 := by omega
    have hlt : k - j - 1 < (i : ℕ) - ℓ := by have := j.isLt; omega
    simp [card_permLevelPart5_eq_choose, hk0, Nat.choose_eq_zero_of_lt hlt]

/-- Real simplified factorial ratio for `(permLevelPart1 k i j ℓ).card` (`main.tex` line 556)
when `ℓ < i`, `ℓ < j`, and `i + j ≤ k + ℓ`. -/
theorem cast_card_permLevelPart1 {k : ℕ} (i j : Fin k) {ℓ : ℕ}
    (hℓi : ℓ < i) (hℓj : ℓ < j) (hij : (i : ℕ) + j ≤ k + ℓ) :
    ((permLevelPart1 k i j ℓ).card : ℝ) =
      ((i : ℕ).factorial * (j : ℕ).factorial *
          (k - i - 1).factorial * (k - j - 1).factorial : ℝ) /
        (((i : ℕ) - ℓ - 1).factorial * ((j : ℕ) - ℓ - 1).factorial *
          (k + ℓ - i - j).factorial * ℓ.factorial : ℝ) := by
  have h1 : 0 < (k : ℕ) - i := Nat.sub_pos_of_lt i.isLt
  have h2 : 0 < (k : ℕ) - j := Nat.sub_pos_of_lt j.isLt
  have h3 : 0 < (i : ℕ) - ℓ := Nat.sub_pos_of_lt hℓi
  have h4 : 0 < (j : ℕ) - ℓ := Nat.sub_pos_of_lt hℓj
  exact_mod_cast cast_card_of_ratios
    (card_permLevelPart1_mul_sub i j hℓi.le hℓj.le hij)
    (permLevelSet_denom_split i j hℓi.le hℓj.le hij)
    (by
      calc (((i : ℕ) - ℓ) * ((j : ℕ) - ℓ)) * (((i : ℕ) - ℓ - 1).factorial *
              ((j : ℕ) - ℓ - 1).factorial * (k + ℓ - i - j).factorial * ℓ.factorial)
          = (((i : ℕ) - ℓ) * ((i : ℕ) - ℓ - 1).factorial) *
              (((j : ℕ) - ℓ) * ((j : ℕ) - ℓ - 1).factorial) *
              (k + ℓ - i - j).factorial * ℓ.factorial := by ring
        _ = _ := by rw [Nat.mul_factorial_pred h3.ne', Nat.mul_factorial_pred h4.ne'])
    (Nat.mul_pos h1 h2) (Nat.pos_of_ne_zero (by positivity))

/-- Real simplified factorial ratio for `(permLevelPart2 k i j ℓ).card` (`main.tex` line 561)
when `ℓ ≤ i`, `ℓ < j`, and `i + j + 1 ≤ k + ℓ`. -/
theorem cast_card_permLevelPart2 {k : ℕ} (i j : Fin k) {ℓ : ℕ}
    (hℓi : ℓ ≤ i) (hℓj : ℓ < j) (hij : (i : ℕ) + j + 1 ≤ k + ℓ) :
    ((permLevelPart2 k i j ℓ).card : ℝ) =
      ((i : ℕ).factorial * (j : ℕ).factorial *
          (k - i - 1).factorial * (k - j - 1).factorial : ℝ) /
        (((i : ℕ) - ℓ).factorial * ((j : ℕ) - ℓ - 1).factorial *
          (k + ℓ - i - j - 1).factorial * ℓ.factorial : ℝ) := by
  have h1 : 0 < (k : ℕ) - i := Nat.sub_pos_of_lt i.isLt
  have h2 : 0 < (k : ℕ) - j := Nat.sub_pos_of_lt j.isLt
  have h4 : 0 < (j : ℕ) - ℓ := Nat.sub_pos_of_lt hℓj
  have h5 : 0 < k + ℓ - (i : ℕ) - j := by omega
  exact_mod_cast cast_card_of_ratios
    (card_permLevelPart2_mul_sub i j hℓi hℓj.le (by omega))
    (permLevelSet_denom_split i j hℓi hℓj.le (by omega))
    (by
      calc (((j : ℕ) - ℓ) * (k + ℓ - i - j)) * (((i : ℕ) - ℓ).factorial *
              ((j : ℕ) - ℓ - 1).factorial * (k + ℓ - i - j - 1).factorial * ℓ.factorial)
          = ((i : ℕ) - ℓ).factorial * (((j : ℕ) - ℓ) * ((j : ℕ) - ℓ - 1).factorial) *
              ((k + ℓ - i - j) * (k + ℓ - i - j - 1).factorial) * ℓ.factorial := by ring
        _ = _ := by rw [Nat.mul_factorial_pred h4.ne', Nat.mul_factorial_pred h5.ne'])
    (Nat.mul_pos h1 h2) (Nat.pos_of_ne_zero (by positivity))

/-- Real simplified factorial ratio for `(permLevelPart3 k i j ℓ).card` (`main.tex` line 563)
when `ℓ < i`, `ℓ ≤ j`, and `i + j + 1 ≤ k + ℓ`. -/
theorem cast_card_permLevelPart3 {k : ℕ} (i j : Fin k) {ℓ : ℕ}
    (hℓi : ℓ < i) (hℓj : ℓ ≤ j) (hij : (i : ℕ) + j + 1 ≤ k + ℓ) :
    ((permLevelPart3 k i j ℓ).card : ℝ) =
      ((i : ℕ).factorial * (j : ℕ).factorial *
          (k - i - 1).factorial * (k - j - 1).factorial : ℝ) /
        (((i : ℕ) - ℓ - 1).factorial * ((j : ℕ) - ℓ).factorial *
          (k + ℓ - i - j - 1).factorial * ℓ.factorial : ℝ) := by
  have h1 : 0 < (k : ℕ) - i := Nat.sub_pos_of_lt i.isLt
  have h2 : 0 < (k : ℕ) - j := Nat.sub_pos_of_lt j.isLt
  have h3 : 0 < (i : ℕ) - ℓ := Nat.sub_pos_of_lt hℓi
  have h5 : 0 < k + ℓ - (i : ℕ) - j := by omega
  exact_mod_cast cast_card_of_ratios
    (card_permLevelPart3_mul_sub i j hℓi.le hℓj (by omega))
    (permLevelSet_denom_split i j hℓi.le hℓj (by omega))
    (by
      calc (((i : ℕ) - ℓ) * (k + ℓ - i - j)) * (((i : ℕ) - ℓ - 1).factorial *
              ((j : ℕ) - ℓ).factorial * (k + ℓ - i - j - 1).factorial * ℓ.factorial)
          = (((i : ℕ) - ℓ) * ((i : ℕ) - ℓ - 1).factorial) * ((j : ℕ) - ℓ).factorial *
              ((k + ℓ - i - j) * (k + ℓ - i - j - 1).factorial) * ℓ.factorial := by ring
        _ = _ := by rw [Nat.mul_factorial_pred h3.ne', Nat.mul_factorial_pred h5.ne'])
    (Nat.mul_pos h1 h2) (Nat.pos_of_ne_zero (by positivity))

/-- Real simplified factorial ratio for `(permLevelPart4 k i j ℓ).card` (`main.tex` line 565)
when `ℓ ≤ i`, `ℓ ≤ j`, and `i + j + 2 ≤ k + ℓ`. -/
theorem cast_card_permLevelPart4 {k : ℕ} (i j : Fin k) {ℓ : ℕ}
    (hℓi : ℓ ≤ i) (hℓj : ℓ ≤ j) (hij : (i : ℕ) + j + 2 ≤ k + ℓ) :
    ((permLevelPart4 k i j ℓ).card : ℝ) =
      ((i : ℕ).factorial * (j : ℕ).factorial *
          (k - i - 1).factorial * (k - j - 1).factorial : ℝ) /
        (((i : ℕ) - ℓ).factorial * ((j : ℕ) - ℓ).factorial *
          (k + ℓ - i - j - 2).factorial * ℓ.factorial : ℝ) := by
  have h1 : 0 < (k : ℕ) - i := Nat.sub_pos_of_lt i.isLt
  have h2 : 0 < (k : ℕ) - j := Nat.sub_pos_of_lt j.isLt
  have h5 : 0 < k + ℓ - (i : ℕ) - j := by omega
  have h6 : 0 < k + ℓ - (i : ℕ) - j - 1 := by omega
  exact_mod_cast cast_card_of_ratios
    (card_permLevelPart4_mul_sub i j hℓi hℓj (by omega))
    (permLevelSet_denom_split i j hℓi hℓj (by omega))
    (by
      calc ((k + ℓ - i - j) * (k + ℓ - i - j - 1)) * (((i : ℕ) - ℓ).factorial *
              ((j : ℕ) - ℓ).factorial * (k + ℓ - i - j - 2).factorial * ℓ.factorial)
          = ((i : ℕ) - ℓ).factorial * ((j : ℕ) - ℓ).factorial * ((k + ℓ - i - j) *
              ((k + ℓ - i - j - 1) * (k + ℓ - i - j - 2).factorial)) * ℓ.factorial := by ring
        _ = _ := by
            rw [show (k + ℓ - i - j - 2 : ℕ) = k + ℓ - i - j - 1 - 1 by omega,
              Nat.mul_factorial_pred h6.ne', Nat.mul_factorial_pred h5.ne'])
    (Nat.mul_pos h1 h2) (Nat.pos_of_ne_zero (by positivity))

/-- Real simplified factorial ratio for `(permLevelPart5 k i j ℓ).card` (`main.tex` line 567)
when `ℓ ≤ i`, `ℓ ≤ j`, and `i + j + 1 ≤ k + ℓ`. -/
theorem cast_card_permLevelPart5 {k : ℕ} (i j : Fin k) {ℓ : ℕ}
    (hℓi : ℓ ≤ i) (hℓj : ℓ ≤ j) (hij : (i : ℕ) + j + 1 ≤ k + ℓ) :
    ((permLevelPart5 k i j ℓ).card : ℝ) =
      ((i : ℕ).factorial * (j : ℕ).factorial *
          (k - i - 1).factorial * (k - j - 1).factorial : ℝ) /
        (((i : ℕ) - ℓ).factorial * ((j : ℕ) - ℓ).factorial *
          (k + ℓ - i - j - 1).factorial * ℓ.factorial : ℝ) := by
  have h1 : 0 < (k : ℕ) - i := Nat.sub_pos_of_lt i.isLt
  have h2 : 0 < (k : ℕ) - j := Nat.sub_pos_of_lt j.isLt
  have h5 : 0 < k + ℓ - (i : ℕ) - j := by omega
  exact_mod_cast cast_card_of_ratios
    (card_permLevelPart5_mul_sub i j hℓi hℓj (by omega))
    (permLevelSet_denom_split i j hℓi hℓj (by omega))
    (by
      calc (k + ℓ - i - j) * (((i : ℕ) - ℓ).factorial * ((j : ℕ) - ℓ).factorial *
              (k + ℓ - i - j - 1).factorial * ℓ.factorial)
          = ((i : ℕ) - ℓ).factorial * ((j : ℕ) - ℓ).factorial *
              ((k + ℓ - i - j) * (k + ℓ - i - j - 1).factorial) * ℓ.factorial := by ring
        _ = _ := by rw [Nat.mul_factorial_pred h5.ne'])
    (Nat.mul_pos h1 h2) (Nat.pos_of_ne_zero (by positivity))

end FivePartitionCard

end Papers.arxiv_2603_13953
