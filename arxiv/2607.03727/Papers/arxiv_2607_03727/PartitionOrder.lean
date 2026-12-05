module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diego Arcis, "A note on the submonoids of
   the tied-symmetric monoid containing the symmetric group", arXiv:2607.03727,
   https://arxiv.org/abs/2607.03727. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_03727.Defs

/-!
# Characterization and Partial-Order Structure of $\preceq$ on $\mathrm{Par}_n$ and
  $\mathrm{Par}_n^*$

Complete proof of the Orellana–Saliola–Schilling–Zabrocki characterization (`[OrSaSchZa25]`,
Theorem 3.4, Equation (1)  in `main.tex`) of the product-generated relation
$\lambda \preceq \lambda'$ on $\mathrm{Par}_n^*$:
$$
  \lambda \preceq \lambda' \iff \lambda \text{ is coarser than } \lambda'
  \text{ and } \varsigma(\lambda) \ge \varsigma(\lambda'),
$$
together with the `PartialOrder` instances on `n.Partition` and `ProperPartition n`
(`[OrSaSchZa25]`, Proposition 3.3).

## Main declarations

- `partitionProdLE_isCoarser`, `partitionProdLE_minNonOnePart`,
  `partitionProdLE_iff_isCoarser_and_minNonOnePart`.
- `instPartialOrderPartition`, `instPartialOrderProperPartition`.

## Source correspondence

- `main.tex`:
  - Section  (line 102): partial order $\preceq$ on $\mathrm{Par}_n$ and
    $\mathrm{Par}_n^*$ (`[OrSaSchZa25, Proposition 3.3]`).
  - Subsection  (line 161, Equation ): equivalence
    $\lambda \preceq \lambda' \iff \lambda \text{ is coarser than } \lambda' \text{ and }
    \varsigma(\lambda) \ge \varsigma(\lambda')$ (`[OrSaSchZa25, Theorem 3.4]`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_03727

open scoped Setoid

/-! ### 1. Forward Necessity: Coarsening and Smallest Non-1 Part Monotonicity -/

/-- If $\lambda \preceq \lambda'$, then $\lambda$ is coarser than $\lambda'$. -/
theorem partitionProdLE_isCoarser {n : ℕ} {μ μ' : n.Partition} (h : PartitionProdLE μ μ') :
    μ.IsCoarser μ' := by
  obtain ⟨l, hl_ne, hl_type, hl_prod⟩ := h
  obtain ⟨d₀, hd₀⟩ := List.exists_mem_of_ne_nil l hl_ne
  have hle : d₀.toSup ≤ l.prod.toSup := Semigroup.SupMonoid.le_toSup_list_prod_of_mem hd₀
  rw [← hl_prod, ← hl_type d₀ hd₀]
  exact Setoid.isCoarser_finBlockPartition_of_le hle

private lemma list_prod_toSup_le {n : ℕ} (m : List (PartitionMonoid n)) (r : Setoid (Fin n))
    (hm : ∀ d ∈ m, d.toSup ≤ r) : m.prod.toSup ≤ r := by
  induction m with
  | nil => exact bot_le
  | cons a tl ih =>
    rw [List.prod_cons, Semigroup.SupMonoid.toSup_mul]
    exact sup_le (hm a List.mem_cons_self) (ih fun d hd ↦ hm d (List.mem_cons_of_mem a hd))

private lemma exists_block_card_ge_two_of_list_sup {n : ℕ} (l : List (PartitionMonoid n))
    {B : Finset (Fin n)} (hB : B ∈ (Setoid.finpartitionOrderIso l.prod.toSup).parts)
    (hB2 : 2 ≤ B.card) :
    ∃ d ∈ l, ∃ x ∈ B, 2 ≤ ((Setoid.finpartitionOrderIso d.toSup).part x).card := by
  classical
  by_contra hnot
  push Not at hnot
  let rSplit : Setoid (Fin n) :=
    { r := fun x y ↦ l.prod.toSup x y ∧ (x ∈ B → x = y)
      iseqv :=
        { refl := fun x ↦ ⟨l.prod.toSup.refl x, fun _ ↦ rfl⟩
          symm := @fun x y ⟨hxy, hBxy⟩ ↦
            ⟨l.prod.toSup.symm hxy, fun hyB ↦ by
              have hpart : (Setoid.finpartitionOrderIso l.prod.toSup).part y = B :=
                (Setoid.finpartitionOrderIso l.prod.toSup).part_eq_of_mem hB hyB
              have hxB : x ∈ B := by
                rw [← hpart, Setoid.mem_part_finpartitionOrderIso_iff]
                exact l.prod.toSup.symm hxy
              exact (hBxy hxB).symm⟩
          trans := @fun x y z ⟨hxy, hBxy⟩ ⟨hyz, hByz⟩ ↦
            ⟨l.prod.toSup.trans hxy hyz, fun hxB ↦ by
              have heq := hBxy hxB
              exact heq.trans (hByz (heq ▸ hxB))⟩ } }
  have hd_le : ∀ d ∈ l, d.toSup ≤ rSplit := by
    intro d hd x y hdxy
    refine ⟨Semigroup.SupMonoid.le_toSup_list_prod_of_mem hd hdxy, fun hxB ↦ ?_⟩
    by_contra hne
    have hlt := hnot d hd x hxB
    have hxC : x ∈ (Setoid.finpartitionOrderIso d.toSup).part x :=
      Setoid.mem_part_finpartitionOrderIso_iff.mpr (d.toSup.refl x)
    have hyC : y ∈ (Setoid.finpartitionOrderIso d.toSup).part x :=
      Setoid.mem_part_finpartitionOrderIso_iff.mpr hdxy
    have hsub : ({x, y} : Finset (Fin n)) ⊆ (Setoid.finpartitionOrderIso d.toSup).part x := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz'
      · exact hxC
      · rw [Finset.mem_singleton.mp hz']
        exact hyC
    have hcard2 : 2 ≤ ((Setoid.finpartitionOrderIso d.toSup).part x).card := by
      simpa only [Finset.card_pair hne] using Finset.card_le_card hsub
    omega
  have hprod_le : l.prod.toSup ≤ rSplit := list_prod_toSup_le l rSplit hd_le
  obtain ⟨x, hxB, y, hyB, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < B.card)
  have hpartx : (Setoid.finpartitionOrderIso l.prod.toSup).part x = B :=
    (Setoid.finpartitionOrderIso l.prod.toSup).part_eq_of_mem hB hxB
  have hrel : l.prod.toSup x y :=
    Setoid.mem_part_finpartitionOrderIso_iff.mp (hpartx.symm ▸ hyB)
  exact hne ((hprod_le hrel).2 hxB)

/-- If $\lambda \preceq \lambda'$, then $\varsigma(\lambda') \le \varsigma(\lambda)$ (i.e.
$\varsigma(\lambda) \ge \varsigma(\lambda')$). -/
theorem partitionProdLE_minNonOnePart {n : ℕ} {μ μ' : n.Partition} (h : PartitionProdLE μ μ') :
    minNonOnePart μ' ≤ minNonOnePart μ := by
  classical
  refine le_minNonOnePart fun p hp hp1 ↦ ?_
  obtain ⟨l, _, hl_type, hl_prod⟩ := h
  rw [← hl_prod, partitionType_def, Setoid.mem_parts_finBlockPartition_iff] at hp
  obtain ⟨B, hB, rfl⟩ := hp
  have hB_pos : 0 < B.card :=
    Finset.card_pos.mpr ((Setoid.finpartitionOrderIso l.prod.toSup).nonempty_of_mem_parts hB)
  have hB2 : 2 ≤ B.card := by omega
  obtain ⟨d, hd, x, hxB, hC2⟩ := exists_block_card_ge_two_of_list_sup l hB hB2
  have hC_ne_one : ((Setoid.finpartitionOrderIso d.toSup).part x).card ≠ 1 := by omega
  let C := (Setoid.finpartitionOrderIso d.toSup).part x
  have hC_mem : C ∈ (Setoid.finpartitionOrderIso d.toSup).parts :=
    (Setoid.finpartitionOrderIso d.toSup).part_mem.2 (Finset.mem_univ x)
  have hC_part : C.card ∈ μ'.parts := by
    rw [← hl_type d hd, partitionType_def, Setoid.mem_parts_finBlockPartition_iff]
    exact ⟨C, hC_mem, rfl⟩
  have hCB : C ⊆ B := by
    have hle : d.toSup ≤ l.prod.toSup := Semigroup.SupMonoid.le_toSup_list_prod_of_mem hd
    have hpartB : (Setoid.finpartitionOrderIso l.prod.toSup).part x = B :=
      (Setoid.finpartitionOrderIso l.prod.toSup).part_eq_of_mem hB hxB
    rw [← hpartB]
    intro z hz
    rw [Setoid.mem_part_finpartitionOrderIso_iff] at hz ⊢
    exact hle hz
  exact (minNonOnePart_le_of_mem hC_part hC_ne_one).trans
    (WithTop.coe_le_coe.mpr (Finset.card_le_card hCB))

/-! ### 2. Backward Sufficiency: Constructing Coarsening Factors via Conjugation -/

private lemma exists_perm_list_sup_eq_on_block {n : ℕ} (r : Setoid (Fin n))
    {B : Finset (Fin n)} (hB_closed : ∀ x ∈ B, ∀ y, r x y → y ∈ B)
    {x₀ : Fin n} (hx₀B : x₀ ∈ B)
    (hC2 : 2 ≤ ((Setoid.finpartitionOrderIso r).part x₀).card) :
    ∃ L : List (Equiv.Perm (Fin n)), L ≠ [] ∧
      (∀ σ ∈ L, ∀ z, z ∉ B → σ z = z) ∧
      ∀ x ∈ B, ∀ y ∈ B, (L.map (fun σ ↦ Semigroup.SupMonoid.ofSup (σ • r))).prod.toSup x y := by
  classical
  have hC₀_sub : (Setoid.finpartitionOrderIso r).part x₀ ⊆ B := fun z hz ↦
    hB_closed x₀ hx₀B z (Setoid.mem_part_finpartitionOrderIso_iff.mp hz)
  obtain ⟨a, haC₀, b, hbC₀, hab⟩ := Finset.one_lt_card.mp (by omega : 1 <
    ((Setoid.finpartitionOrderIso r).part x₀).card)
  have haB : a ∈ B := hC₀_sub haC₀
  have hbB : b ∈ B := hC₀_sub hbC₀
  have hrab : r a b := by
    have hra : r x₀ a := Setoid.mem_part_finpartitionOrderIso_iff.mp haC₀
    have hrb : r x₀ b := Setoid.mem_part_finpartitionOrderIso_iff.mp hbC₀
    exact r.trans (r.symm hra) hrb
  let L : List (Equiv.Perm (Fin n)) := (1 : Equiv.Perm (Fin n)) :: B.toList.map (Equiv.swap a)
  refine ⟨L, List.cons_ne_nil _ _, ?_, ?_⟩
  · intro σ hσ z hzB
    rcases List.mem_cons.mp hσ with rfl | hσ'
    · rfl
    · obtain ⟨y, hy_list, rfl⟩ := List.mem_map.mp hσ'
      have hyB : y ∈ B := Finset.mem_toList.mp hy_list
      exact Equiv.swap_apply_of_ne_of_ne (fun hza ↦ hzB (hza ▸ haB))
        (fun hzy ↦ hzB (hzy ▸ hyB))
  · let R : Setoid (Fin n) := (L.map (fun σ ↦ Semigroup.SupMonoid.ofSup (σ • r))).prod.toSup
    have hle_R : ∀ σ ∈ L, σ • r ≤ R := by
      intro σ hσ
      exact Semigroup.SupMonoid.le_toSup_list_prod_of_mem
        (a := Semigroup.SupMonoid.ofSup (σ • r))
        (List.mem_map.mpr ⟨σ, hσ, rfl⟩)
    have h1_le : r ≤ R := by
      simpa only [one_smul] using hle_R 1 List.mem_cons_self
    have hR_ay : ∀ y ∈ B, R a y := by
      intro y hyB
      by_cases hya : y = a
      · subst hya; exact R.refl y
      · by_cases hyb : y = b
        · subst hyb; exact h1_le hrab
        · have hswap_mem : Equiv.swap a y ∈ L :=
            List.mem_cons_of_mem _ (List.mem_map.mpr ⟨y, Finset.mem_toList.mpr hyB, rfl⟩)
          have hswap_rel : (Equiv.swap a y • r) y b := by
            rw [Setoid.smul_rel_iff, Equiv.symm_swap, Equiv.swap_apply_right,
              Equiv.swap_apply_of_ne_of_ne (Ne.symm hab) (Ne.symm hyb)]
            exact hrab
          exact R.trans (h1_le hrab) (R.symm (hle_R _ hswap_mem hswap_rel))
    intro x hxB y hyB
    exact R.trans (R.symm (hR_ay x hxB)) (hR_ay y hyB)

private lemma exists_setoid_le_with_ge_two_in_block {n : ℕ} {μ μ' : ProperPartition n}
    (hcoarser : μ.1.IsCoarser μ'.1) (hmin : minNonOnePart μ'.1 ≤ minNonOnePart μ.1)
    {B : Finset (Fin n)}
    (hB : B ∈ (Setoid.finpartitionOrderIso μ.1.canonicalSetoid).parts)
    (hB2 : 2 ≤ B.card) :
    ∃ d : Setoid (Fin n), d ≤ μ.1.canonicalSetoid ∧ d.finBlockPartition = μ'.1 ∧
      ∃ x₀ ∈ B, 2 ≤ ((Setoid.finpartitionOrderIso d).part x₀).card := by
  classical
  let e := μ.1.canonicalSetoid
  obtain ⟨d₀, hd₀_le, hd₀_part⟩ :=
    Nat.Partition.exists_setoid_le_of_isCoarser hcoarser
      (Nat.Partition.finBlockPartition_canonicalSetoid μ.1)
  by_cases hex : ∃ x₀ ∈ B, 2 ≤ ((Setoid.finpartitionOrderIso d₀).part x₀).card
  · exact ⟨d₀, hd₀_le, hd₀_part, hex⟩
  · push Not at hex
    have hB_part : B.card ∈ μ.1.parts := by
      rw [← Nat.Partition.finBlockPartition_canonicalSetoid μ.1,
        Setoid.mem_parts_finBlockPartition_iff]
      exact ⟨B, hB, rfl⟩
    have hB_ne_one : B.card ≠ 1 := by omega
    have hmin_le_B : minNonOnePart μ'.1 ≤ (B.card : WithTop ℕ) :=
      hmin.trans (minNonOnePart_le_of_mem hB_part hB_ne_one)
    have hmin_ne_top : minNonOnePart μ'.1 ≠ ⊤ :=
      fun htop ↦ μ'.2 (minNonOnePart_eq_top_iff.mp htop)
    obtain ⟨s, hs_eq⟩ := WithTop.ne_top_iff_exists.mp hmin_ne_top
    have hs2 : 2 ≤ s := by
      have h2 := two_le_minNonOnePart μ'
      rw [← hs_eq] at h2
      exact WithTop.coe_le_coe.mp h2
    have hs_le_B : s ≤ B.card := by
      rw [← hs_eq] at hmin_le_B
      exact WithTop.coe_le_coe.mp hmin_le_B
    have hs_mem_parts : s ∈ μ'.1.parts := by
      have hnonempty : (μ'.1.parts.filter (· ≠ 1)) ≠ 0 := by
        intro hnil
        rw [minNonOnePart_def, hnil, Multiset.map_zero, Multiset.inf_zero] at hs_eq
        exact WithTop.coe_ne_top hs_eq
      obtain ⟨p, hp⟩ := Multiset.exists_mem_of_ne_zero hnonempty
      have hfin : ((μ'.1.parts.filter (· ≠ 1)).toFinset).Nonempty :=
        ⟨p, Multiset.mem_toFinset.mpr hp⟩
      let m := ((μ'.1.parts.filter (· ≠ 1)).toFinset).min' hfin
      have hm_mem : m ∈ μ'.1.parts.filter (· ≠ 1) :=
        Multiset.mem_toFinset.mp (Finset.min'_mem _ hfin)
      have hm_eq_s : (m : WithTop ℕ) = (s : WithTop ℕ) := by
        have hs_eq' : (s : WithTop ℕ) = minNonOnePart μ'.1 := hs_eq
        rw [hs_eq']
        refine le_antisymm ?_ ?_
        · exact le_minNonOnePart fun q hq hq1 ↦
            WithTop.coe_le_coe.mpr (Finset.min'_le _ q
              (Multiset.mem_toFinset.mpr (Multiset.mem_filter.mpr ⟨hq, hq1⟩)))
        · exact Multiset.inf_le (Multiset.mem_map.mpr ⟨m, hm_mem, rfl⟩)
      have hms : m = s := WithTop.coe_inj.mp hm_eq_s
      exact hms ▸ (Multiset.mem_filter.mp hm_mem).1
    have hex_B' : ∃ C' ∈ (Setoid.finpartitionOrderIso d₀).parts, C'.card = s := by
      rw [← hd₀_part, Setoid.mem_parts_finBlockPartition_iff] at hs_mem_parts
      exact hs_mem_parts
    obtain ⟨C', hC'_mem, hC'_card⟩ := hex_B'
    obtain ⟨y', hy'C'⟩ := (Setoid.finpartitionOrderIso d₀).nonempty_of_mem_parts hC'_mem
    let B' := (Setoid.finpartitionOrderIso e).part y'
    have hC'_sub_B' : C' ⊆ B' := by
      rw [← (Setoid.finpartitionOrderIso d₀).part_eq_of_mem hC'_mem hy'C']
      intro z hz
      rw [Setoid.mem_part_finpartitionOrderIso_iff] at hz ⊢
      exact hd₀_le hz
    have hB_ne_B' : B ≠ B' := by
      intro hBB'
      have hy'B : y' ∈ B := hBB' ▸ hC'_sub_B' hy'C'
      have hlt := hex y' hy'B
      rw [(Setoid.finpartitionOrderIso d₀).part_eq_of_mem hC'_mem hy'C', hC'_card] at hlt
      omega
    obtain ⟨S_B, hS_B_sub, hS_B_card⟩ := Finset.exists_subset_card_eq hs_le_B
    have hdisj : Disjoint S_B C' := by
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      have hzB : z ∈ B := hS_B_sub hz1
      have hzB' : z ∈ B' := hC'_sub_B' hz2
      have hpart_eq : B = B' := by
        have h1 : (Setoid.finpartitionOrderIso e).part z = B :=
          (Setoid.finpartitionOrderIso e).part_eq_of_mem hB hzB
        have h2 : (Setoid.finpartitionOrderIso e).part z = B' :=
          (Setoid.finpartitionOrderIso e).part_eq_of_mem
            ((Setoid.finpartitionOrderIso e).part_mem.2 (Finset.mem_univ y')) hzB'
        exact h1.symm.trans h2
      exact hB_ne_B' hpart_eq
    let f : S_B ≃ C' := Fintype.equivOfCardEq (by simp [hS_B_card, hC'_card])
    let d : Setoid (Fin n) :=
      { r := fun x y ↦
          (x ∈ S_B ∧ y ∈ S_B) ∨
          (x ∉ S_B ∧ y ∉ S_B ∧ x ∉ C' ∧ y ∉ C' ∧ d₀ x y) ∨
          (x = y)
        iseqv :=
          { refl := fun _ ↦ Or.inr (Or.inr rfl)
            symm := by
              rintro x y (⟨hx, hy⟩ | ⟨hx1, hy1, hx2, hy2, hxy⟩ | rfl)
              · exact Or.inl ⟨hy, hx⟩
              · exact Or.inr (Or.inl ⟨hy1, hx1, hy2, hx2, d₀.symm hxy⟩)
              · exact Or.inr (Or.inr rfl)
            trans := by
              rintro x y z
                (⟨hx, hy⟩ | ⟨hx1, hy1, hx2, hy2, hxy⟩ | rfl)
                (⟨hy', hz⟩ | ⟨hy1', hz1, hy2', hz2, hyz⟩ | rfl)
              · exact Or.inl ⟨hx, hz⟩
              · exact absurd hy hy1'
              · exact Or.inl ⟨hx, hy⟩
              · exact absurd hy' hy1
              · exact Or.inr (Or.inl ⟨hx1, hz1, hx2, hz2, d₀.trans hxy hyz⟩)
              · exact Or.inr (Or.inl ⟨hx1, hy1, hx2, hy2, hxy⟩)
              · exact Or.inl ⟨hy', hz⟩
              · exact Or.inr (Or.inl ⟨hy1', hz1, hy2', hz2, hyz⟩)
              · exact Or.inr (Or.inr rfl) } }
    have hd_le_e : d ≤ e := by
      rintro x y (⟨hx, hy⟩ | ⟨_, _, _, _, hxy⟩ | rfl)
      · have hxB : x ∈ B := hS_B_sub hx
        have hyB : y ∈ B := hS_B_sub hy
        have hpart : (Setoid.finpartitionOrderIso e).part x = B :=
          (Setoid.finpartitionOrderIso e).part_eq_of_mem hB hxB
        exact Setoid.mem_part_finpartitionOrderIso_iff.mp (hpart.symm ▸ hyB)
      · exact hd₀_le hxy
      · exact e.refl x
    have hd_part : d.finBlockPartition = μ'.1 := by
      rw [← hd₀_part]
      ext1
      rw [Setoid.parts_finBlockPartition, Setoid.parts_finBlockPartition]
      let τ : Equiv.Perm (Fin n) :=
        { toFun := fun x ↦
            if hx : x ∈ S_B then (f ⟨x, hx⟩).1
            else if hy : x ∈ C' then (f.symm ⟨x, hy⟩).1
            else x
          invFun := fun x ↦
            if hx : x ∈ S_B then (f ⟨x, hx⟩).1
            else if hy : x ∈ C' then (f.symm ⟨x, hy⟩).1
            else x
          left_inv := fun x ↦ by
            by_cases hx : x ∈ S_B
            · have hfx_C' : (f ⟨x, hx⟩).1 ∈ C' := (f ⟨x, hx⟩).2
              have hfx_not_S : (f ⟨x, hx⟩).1 ∉ S_B := Finset.disjoint_right.mp hdisj hfx_C'
              simp [hx, hfx_not_S, hfx_C']
            · by_cases hy : x ∈ C'
              · have hfy_S : (f.symm ⟨x, hy⟩).1 ∈ S_B := (f.symm ⟨x, hy⟩).2
                simp [hx, hy, hfy_S]
              · simp [hx, hy]
          right_inv := fun x ↦ by
            by_cases hx : x ∈ S_B
            · have hfx_C' : (f ⟨x, hx⟩).1 ∈ C' := (f ⟨x, hx⟩).2
              have hfx_not_S : (f ⟨x, hx⟩).1 ∉ S_B := Finset.disjoint_right.mp hdisj hfx_C'
              simp [hx, hfx_not_S, hfx_C']
            · by_cases hy : x ∈ C'
              · have hfy_S : (f.symm ⟨x, hy⟩).1 ∈ S_B := (f.symm ⟨x, hy⟩).2
                simp [hx, hy, hfy_S]
              · simp [hx, hy] }
      have hτ_eq : τ • d₀ = d := by
        ext x y
        rw [Setoid.smul_rel_iff]
        have hτ_symm : ∀ z : Fin n, τ.symm z = τ z := fun _ ↦ rfl
        rw [hτ_symm, hτ_symm]
        by_cases hxS : x ∈ S_B <;> by_cases hyS : y ∈ S_B
        · have hfx : τ x ∈ C' := by dsimp [τ]; simp [hxS]
          have hfy : τ y ∈ C' := by dsimp [τ]; simp [hyS]
          have hrel_d₀ : d₀ (τ x) (τ y) := by
            rw [← (Setoid.finpartitionOrderIso d₀).part_eq_of_mem hC'_mem hfx,
              Setoid.mem_part_finpartitionOrderIso_iff] at hfy
            exact hfy
          exact ⟨fun _ ↦ Or.inl ⟨hxS, hyS⟩, fun _ ↦ hrel_d₀⟩
        · have hfx : τ x ∈ C' := by dsimp [τ]; simp [hxS]
          have hfy_not_C' : τ y ∉ C' := by
            dsimp [τ]
            by_cases hyC : y ∈ C'
            · simp only [hyS, hyC, ↓reduceDIte]
              exact Finset.disjoint_left.mp hdisj (f.symm ⟨y, hyC⟩).2
            · simp [hyS, hyC]
          have hnot_d₀ : ¬ d₀ (τ x) (τ y) := by
            intro hrel
            have hpart : (Setoid.finpartitionOrderIso d₀).part (τ x) = C' :=
              (Setoid.finpartitionOrderIso d₀).part_eq_of_mem hC'_mem hfx
            exact hfy_not_C' (hpart ▸ Setoid.mem_part_finpartitionOrderIso_iff.mpr hrel)
          refine ⟨fun h ↦ absurd h hnot_d₀, ?_⟩
          rintro (⟨_, hy⟩ | ⟨hx1, _, _, _, _⟩ | hxy_eq)
          · exact absurd hy hyS
          · exact absurd hxS hx1
          · exact absurd (hxy_eq ▸ hxS) hyS
        · have hfy : τ y ∈ C' := by dsimp [τ]; simp [hyS]
          have hfx_not_C' : τ x ∉ C' := by
            dsimp [τ]
            by_cases hxC : x ∈ C'
            · simp only [hxS, hxC, ↓reduceDIte]
              exact Finset.disjoint_left.mp hdisj (f.symm ⟨x, hxC⟩).2
            · simp [hxS, hxC]
          have hnot_d₀ : ¬ d₀ (τ x) (τ y) := by
            intro hrel
            have hpart : (Setoid.finpartitionOrderIso d₀).part (τ y) = C' :=
              (Setoid.finpartitionOrderIso d₀).part_eq_of_mem hC'_mem hfy
            exact hfx_not_C' (hpart ▸ Setoid.mem_part_finpartitionOrderIso_iff.mpr (d₀.symm hrel))
          refine ⟨fun h ↦ absurd h hnot_d₀, ?_⟩
          rintro (⟨hx, _⟩ | ⟨_, hy1, _, _, _⟩ | hxy_eq)
          · exact absurd hx hxS
          · exact absurd hyS hy1
          · exact absurd (hxy_eq.symm ▸ hyS) hxS
        · by_cases hxC : x ∈ C' <;> by_cases hyC : y ∈ C'
          · have hfxS : τ x ∈ S_B := by dsimp [τ]; simp [hxS, hxC]
            have hfyS : τ y ∈ S_B := by dsimp [τ]; simp [hyS, hyC]
            have hfxB : τ x ∈ B := hS_B_sub hfxS
            refine ⟨fun hrel ↦ ?_, ?_⟩
            · by_cases heq : τ x = τ y
              · exact Or.inr (Or.inr (τ.injective heq))
              · exfalso
                have hlt := hex (τ x) hfxB
                have hsub : ({τ x, τ y} : Finset (Fin n)) ⊆
                    (Setoid.finpartitionOrderIso d₀).part (τ x) := by
                  intro z hz
                  rcases Finset.mem_insert.mp hz with rfl | hz'
                  · exact Setoid.mem_part_finpartitionOrderIso_iff.mpr (d₀.refl _)
                  · rw [Finset.mem_singleton.mp hz']
                    exact Setoid.mem_part_finpartitionOrderIso_iff.mpr hrel
                have h2 : 2 ≤ ((Setoid.finpartitionOrderIso d₀).part (τ x)).card := by
                  simpa only [Finset.card_pair heq] using Finset.card_le_card hsub
                omega
            · rintro (⟨hx, _⟩ | ⟨_, _, hx2, _, _⟩ | rfl)
              · exact absurd hx hxS
              · exact absurd hxC hx2
              · exact d₀.refl _
          · have hfxS : τ x ∈ S_B := by dsimp [τ]; simp [hxS, hxC]
            have hfxB : τ x ∈ B := hS_B_sub hfxS
            have hfy_eq : τ y = y := by dsimp [τ]; simp [hyS, hyC]
            have hnot_d₀ : ¬ d₀ (τ x) (τ y) := by
              intro hrel
              rw [hfy_eq] at hrel
              by_cases heq : τ x = y
              · exact hyS (heq ▸ hfxS)
              · have hlt := hex (τ x) hfxB
                have hsub : ({τ x, y} : Finset (Fin n)) ⊆
                    (Setoid.finpartitionOrderIso d₀).part (τ x) := by
                  intro z hz
                  rcases Finset.mem_insert.mp hz with rfl | hz'
                  · exact Setoid.mem_part_finpartitionOrderIso_iff.mpr (d₀.refl _)
                  · rw [Finset.mem_singleton.mp hz']
                    exact Setoid.mem_part_finpartitionOrderIso_iff.mpr hrel
                have h2 : 2 ≤ ((Setoid.finpartitionOrderIso d₀).part (τ x)).card := by
                  simpa only [Finset.card_pair heq] using Finset.card_le_card hsub
                omega
            refine ⟨fun h ↦ absurd h hnot_d₀, ?_⟩
            rintro (⟨hx, _⟩ | ⟨_, _, hx2, _, _⟩ | rfl)
            · exact absurd hx hxS
            · exact absurd hxC hx2
            · exact absurd hxC hyC
          · have hfyS : τ y ∈ S_B := by dsimp [τ]; simp [hyS, hyC]
            have hfyB : τ y ∈ B := hS_B_sub hfyS
            have hfx_eq : τ x = x := by dsimp [τ]; simp [hxS, hxC]
            have hnot_d₀ : ¬ d₀ (τ x) (τ y) := by
              intro hrel
              rw [hfx_eq] at hrel
              by_cases heq : τ y = x
              · exact hxS (heq ▸ hfyS)
              · have hlt := hex (τ y) hfyB
                have hsub : ({τ y, x} : Finset (Fin n)) ⊆
                    (Setoid.finpartitionOrderIso d₀).part (τ y) := by
                  intro z hz
                  rcases Finset.mem_insert.mp hz with rfl | hz'
                  · exact Setoid.mem_part_finpartitionOrderIso_iff.mpr (d₀.refl _)
                  · rw [Finset.mem_singleton.mp hz']
                    exact Setoid.mem_part_finpartitionOrderIso_iff.mpr (d₀.symm hrel)
                have h2 : 2 ≤ ((Setoid.finpartitionOrderIso d₀).part (τ y)).card := by
                  simpa only [Finset.card_pair heq] using Finset.card_le_card hsub
                omega
            refine ⟨fun h ↦ absurd h hnot_d₀, ?_⟩
            rintro (⟨hx, _⟩ | ⟨_, _, _, hy2, _⟩ | rfl)
            · exact absurd hx hxS
            · exact absurd hyC hy2
            · exact absurd hyC hxC
          · have hfx_eq : τ x = x := by dsimp [τ]; simp [hxS, hxC]
            have hfy_eq : τ y = y := by dsimp [τ]; simp [hyS, hyC]
            rw [hfx_eq, hfy_eq]
            refine ⟨fun h ↦ Or.inr (Or.inl ⟨hxS, hyS, hxC, hyC, h⟩), ?_⟩
            rintro (⟨hx, _⟩ | ⟨_, _, _, _, h⟩ | rfl)
            · exact absurd hx hxS
            · exact h
            · exact d₀.refl x
      have hblock_eq := Setoid.finBlockPartition_smul τ d₀
      rw [hτ_eq] at hblock_eq
      exact congrArg Nat.Partition.parts hblock_eq
    obtain ⟨x₀, hx₀S⟩ := Finset.card_pos.mp (by omega : 0 < S_B.card)
    refine ⟨d, hd_le_e, hd_part, x₀, hS_B_sub hx₀S, ?_⟩
    have hS_sub_part : S_B ⊆ (Setoid.finpartitionOrderIso d).part x₀ := by
      intro z hz
      rw [Setoid.mem_part_finpartitionOrderIso_iff]
      exact Or.inl ⟨hx₀S, hz⟩
    calc
      2 ≤ s := hs2
      _ = S_B.card := hS_B_card.symm
      _ ≤ ((Setoid.finpartitionOrderIso d).part x₀).card := Finset.card_le_card hS_sub_part

/-- Converse of Equation (1) (`[OrSaSchZa25, Theorem 3.4]`): if
$\lambda, \lambda' \in \mathrm{Par}_n^*$ with $\lambda$ coarser than $\lambda'$ and
$\varsigma(\lambda) \ge \varsigma(\lambda')$, then $\lambda \preceq \lambda'$. -/
theorem isCoarser_and_minNonOnePart_imp_partitionProdLE {n : ℕ} {μ μ' : ProperPartition n}
    (hcoarser : μ.1.IsCoarser μ'.1) (hmin : minNonOnePart μ'.1 ≤ minNonOnePart μ.1) :
    PartitionProdLE μ.1 μ'.1 := by
  classical
  let e := μ.1.canonicalSetoid
  obtain ⟨d₀, hd₀_le, hd₀_part⟩ :=
    Nat.Partition.exists_setoid_le_of_isCoarser hcoarser
      (Nat.Partition.finBlockPartition_canonicalSetoid μ.1)
  have hblock_list : ∀ B ∈ (Setoid.finpartitionOrderIso e).parts,
      ∃ l_B : List (PartitionMonoid n),
        (∀ d ∈ l_B, partitionType d = μ'.1 ∧ d.toSup ≤ e) ∧
        ∀ x ∈ B, ∀ y ∈ B, l_B.prod.toSup x y := by
    intro B hB
    by_cases hB2 : 2 ≤ B.card
    · obtain ⟨d, hd_le, hd_part, x₀, hx₀B, hC2⟩ :=
        exists_setoid_le_with_ge_two_in_block hcoarser hmin hB hB2
      have hB_closed : ∀ x ∈ B, ∀ y, d x y → y ∈ B := by
        intro x hxB y hdxy
        have hpart : (Setoid.finpartitionOrderIso e).part x = B :=
          (Setoid.finpartitionOrderIso e).part_eq_of_mem hB hxB
        rw [← hpart, Setoid.mem_part_finpartitionOrderIso_iff]
        exact hd_le hdxy
      obtain ⟨L, _, hL_fix, hL_join⟩ := exists_perm_list_sup_eq_on_block d hB_closed hx₀B hC2
      refine ⟨L.map (fun σ ↦ Semigroup.SupMonoid.ofSup (σ • d)), ?_, hL_join⟩
      intro p hp
      obtain ⟨σ, hσ, rfl⟩ := List.mem_map.mp hp
      refine ⟨?_, ?_⟩
      · rw [partitionType_ofSup, Setoid.finBlockPartition_smul, hd_part]
      · intro x y hrel
        rw [Setoid.smul_rel_iff] at hrel
        have he_rel : e (σ.symm x) (σ.symm y) := hd_le hrel
        by_cases hxB : x ∈ B
        · have hσxB : σ.symm x ∈ B := by
            by_contra hx_not
            have hfix_x := hL_fix σ hσ (σ.symm x) hx_not
            rw [Equiv.apply_symm_apply] at hfix_x
            exact hx_not (hfix_x ▸ hxB)
          have hpart_σx : (Setoid.finpartitionOrderIso e).part (σ.symm x) = B :=
            (Setoid.finpartitionOrderIso e).part_eq_of_mem hB hσxB
          have hσyB : σ.symm y ∈ B :=
            hpart_σx ▸ Setoid.mem_part_finpartitionOrderIso_iff.mpr he_rel
          have hyB : y ∈ B := by
            by_contra hy_not
            have hfix_y := hL_fix σ hσ y hy_not
            have hsymm_y : σ.symm y = y := (Equiv.symm_apply_eq σ).mpr hfix_y.symm
            exact hy_not (hsymm_y ▸ hσyB)
          have hpart_x : (Setoid.finpartitionOrderIso e).part x = B :=
            (Setoid.finpartitionOrderIso e).part_eq_of_mem hB hxB
          exact Setoid.mem_part_finpartitionOrderIso_iff.mp (hpart_x.symm ▸ hyB)
        · have hsymm_x : σ.symm x = x := (Equiv.symm_apply_eq σ).mpr (hL_fix σ hσ x hxB).symm
          rw [hsymm_x] at he_rel
          have hy_not : y ∉ B := by
            intro hyB
            have hpart_y : (Setoid.finpartitionOrderIso e).part y = B :=
              (Setoid.finpartitionOrderIso e).part_eq_of_mem hB hyB
            have hσyB : σ.symm y ∈ B := by
              by_contra hσy_not
              have hfix_y := hL_fix σ hσ (σ.symm y) hσy_not
              rw [Equiv.apply_symm_apply] at hfix_y
              exact hσy_not (hfix_y ▸ hyB)
            have hrel_yx : e (σ.symm y) x := e.iseqv.symm he_rel
            have hpart_σy : (Setoid.finpartitionOrderIso e).part (σ.symm y) = B :=
              (Setoid.finpartitionOrderIso e).part_eq_of_mem hB hσyB
            exact hxB (hpart_σy ▸ Setoid.mem_part_finpartitionOrderIso_iff.mpr hrel_yx)
          have hsymm_y : σ.symm y = y := (Equiv.symm_apply_eq σ).mpr (hL_fix σ hσ y hy_not).symm
          rwa [hsymm_y] at he_rel
    · refine ⟨[Semigroup.SupMonoid.ofSup d₀], ?_, ?_⟩
      · intro p hp
        rcases List.mem_singleton.mp hp with rfl
        exact ⟨hd₀_part, hd₀_le⟩
      · intro x hxB y hyB
        have hB_pos : 0 < B.card :=
          Finset.card_pos.mpr ((Setoid.finpartitionOrderIso e).nonempty_of_mem_parts hB)
        have hB1 : B.card = 1 := by omega
        obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hB1
        rw [ha, Finset.mem_singleton] at hxB hyB
        subst hxB; subst hyB
        exact ([Semigroup.SupMonoid.ofSup d₀].prod.toSup).refl _
  choose l_B hl_B_prop hl_B_join using hblock_list
  let L_all : List (PartitionMonoid n) :=
    Semigroup.SupMonoid.ofSup d₀ ::
      (Setoid.finpartitionOrderIso e).parts.attach.toList.flatMap fun B ↦ l_B B.1 B.2
  refine ⟨L_all, List.cons_ne_nil _ _, ?_, ?_⟩
  · intro d hd
    rcases List.mem_cons.mp hd with rfl | hd'
    · exact hd₀_part
    · obtain ⟨B, _, hdB⟩ := List.mem_flatMap.mp hd'
      exact (hl_B_prop B.1 B.2 d hdB).1
  · have hsup_eq_e : L_all.prod.toSup = e := by
      refine le_antisymm ?_ ?_
      · refine list_prod_toSup_le L_all e fun d hd ↦ ?_
        rcases List.mem_cons.mp hd with rfl | hd'
        · exact hd₀_le
        · obtain ⟨B, _, hdB⟩ := List.mem_flatMap.mp hd'
          exact (hl_B_prop B.1 B.2 d hdB).2
      · intro x y hexy
        let B := (Setoid.finpartitionOrderIso e).part x
        have hB : B ∈ (Setoid.finpartitionOrderIso e).parts :=
          (Setoid.finpartitionOrderIso e).part_mem.2 (Finset.mem_univ x)
        have hxB : x ∈ B := Setoid.mem_part_finpartitionOrderIso_iff.mpr (e.refl x)
        have hyB : y ∈ B := Setoid.mem_part_finpartitionOrderIso_iff.mpr hexy
        have hjoin := hl_B_join B hB x hxB y hyB
        have hle_prod : (l_B B hB).prod.toSup ≤ L_all.prod.toSup := by
          refine list_prod_toSup_le (l_B B hB) L_all.prod.toSup fun d hd ↦ ?_
          refine Semigroup.SupMonoid.le_toSup_list_prod_of_mem (List.mem_cons_of_mem _ ?_)
          exact List.mem_flatMap.mpr
            ⟨⟨B, hB⟩, Finset.mem_toList.mpr (Finset.mem_attach _ _), hd⟩
        exact hle_prod hjoin
    rw [partitionType_def, hsup_eq_e, Nat.Partition.finBlockPartition_canonicalSetoid]

/-- Orellana–Saliola–Schilling–Zabrocki (`[OrSaSchZa25, Theorem 3.4]`, Equation ):
for proper partitions $\lambda, \lambda' \in \mathrm{Par}_n^*$, $\lambda \preceq \lambda'$ holds
iff $\lambda$ is coarser than $\lambda'$ and $\varsigma(\lambda) \ge \varsigma(\lambda')$. -/
theorem partitionProdLE_iff_isCoarser_and_minNonOnePart {n : ℕ} {μ μ' : ProperPartition n} :
    PartitionProdLE μ.1 μ'.1 ↔ μ.1.IsCoarser μ'.1 ∧ minNonOnePart μ'.1 ≤ minNonOnePart μ.1 :=
  ⟨fun h ↦ ⟨partitionProdLE_isCoarser h, partitionProdLE_minNonOnePart h⟩,
    fun ⟨hc, hm⟩ ↦ isCoarser_and_minNonOnePart_imp_partitionProdLE hc hm⟩

/-! ### 3. Partial Order Instances on $\mathrm{Par}_n$ and $\mathrm{Par}_n^*$ -/

/-- Antisymmetry of `PartitionProdLE` on `n.Partition`. -/
theorem PartitionProdLE.antisymm {n : ℕ} {μ μ' : n.Partition}
    (h₁ : PartitionProdLE μ μ') (h₂ : PartitionProdLE μ' μ) : μ = μ' :=
  (partitionProdLE_isCoarser h₁).antisymm (partitionProdLE_isCoarser h₂)

/-- `PartialOrder` instance on `n.Partition` induced by `PartitionProdLE` (`[OrSaSchZa25]`,
Proposition 3.3). -/
scoped instance instPartialOrderPartition (n : ℕ) :
    PartialOrder n.Partition where
  le := PartitionProdLE
  le_refl := PartitionProdLE.refl
  le_trans _ _ _ := PartitionProdLE.trans
  le_antisymm _ _ := PartitionProdLE.antisymm

/-- `PartialOrder` instance on `ProperPartition n` ($\mathrm{Par}_n^*$). -/
scoped instance instPartialOrderProperPartition (n : ℕ) :
    PartialOrder (ProperPartition n) where
  le a b := PartitionProdLE a.1 b.1
  le_refl a := PartitionProdLE.refl a.1
  le_trans _ _ _ := PartitionProdLE.trans
  le_antisymm _ _ h₁ h₂ := Subtype.ext (PartitionProdLE.antisymm h₁ h₂)

end Papers.arxiv_2607_03727
