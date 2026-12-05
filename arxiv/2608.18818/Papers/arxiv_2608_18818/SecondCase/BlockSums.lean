module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiyu Hu, "Lonely Runners over Function
   Fields: Quantized Phase--Riesz product", arXiv:2608.18818, https://arxiv.org/abs/2608.18818.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_18818.SecondCase.LargeSunflowers
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite-Field Overlap and Block-Sum Covering Bounds for $k = 2$

This module combines the Chow--Rimanić greedy kernel ordering (`exists_chow_rimanic_ordering`) with
the quantized integer-multiplicity subspace union bounds (`subspace_union_ncard_ge_of_injective` and
`subspace_sunflower_union_ncard_ge_of_injective`) under standard Lean axioms to derive finite-$q$
lower bounds on the normalized $k = 2$ covering excess $\frac{|\mathcal{F}| - q^2}{q}$ when the
maximum codimension-four sunflower has size $r \le q$:

1. **Initial-cube bound (`excess_ge_initial_cube_of_sunflower_le`)**: for $r \le q$,
   $\frac{(r - 1)^3}{q^3} - \frac{1}{q} \le \frac{|\mathcal{F}| - q^2}{q}$.
2. **Degenerate sunflower bound (`excess_ge_one_sub_inv_of_sunflower_eq_one`)**: for $r = 1$,
   $1 - \frac{1}{q} \le \frac{|\mathcal{F}| - q^2}{q}$.
3. **Block-sum Riemann minorants (`excess_ge_block_sum_of_two_le_sunflower_lt`)**: for
   $2 \le r < q$, explicit discrete Riemann sums of $\widetilde{a}(k / q)$ and
   $\max(\widetilde{a}(k / q), \widetilde{b}_{r / q}(k / q))$ lower-bound
   $\frac{|\mathcal{F}| - q^2}{q}$.

## Main declarations

* `Papers.arxiv_2608_18818.excess_ge_initial_cube_of_sunflower_le`
* `Papers.arxiv_2608_18818.excess_ge_one_sub_inv_of_sunflower_eq_one`
* `Papers.arxiv_2608_18818.excess_ge_block_sum_of_two_le_sunflower_lt`

## Source correspondence

In `Lonely_Runners_Function_Fields_Xiyu_Hu_v6.tex`:

* Section 6.3 (, ,
  , lines 1467–1546):
  `excess_ge_initial_cube_of_sunflower_le`, `excess_ge_one_sub_inv_of_sunflower_eq_one`,
  `excess_ge_block_sum_of_two_le_sunflower_lt`.

## Formalization Notes

None.
-/

public section

open scoped Polynomial

namespace Papers.arxiv_2608_18818

open scoped Papers.arxiv_2608_18818

/-! ### Finite-$q$ covering excess and block-sum bounds (`r ≤ q`) -/

section FiniteFieldExcess

private lemma ordered_union_partition_sum {F : Type*} [Field F] [Fintype F]
    {D R : ℕ} (K : Fin R → Submodule F (Polynomial.degreeLT F (D + 2)))
    (hK_dim : ∀ m, Module.finrank F (K m) = D)
    (hcov : (⋃ m : Fin R, (K m : Set (Polynomial.degreeLT F (D + 2)))) = Set.univ)
    {m₀ : ℕ} (hm₀ : m₀ ≤ R) :
    (Fintype.card F : ℝ) ^ (D + 2) =
      (∑ m : Fin m₀,
        (((K (Fin.castLE hm₀ m) : Set (Polynomial.degreeLT F (D + 2))) \
          ⋃ (i : Fin R) (_ : i.1 < m.1),
            (K i : Set (Polynomial.degreeLT F (D + 2)))).ncard : ℝ)) +
      ∑ m ∈ Finset.Ico m₀ R,
        ((Fintype.card F : ℝ) ^ D -
          (if hm : m < R then
            (((K ⟨m, hm⟩ : Set (Polynomial.degreeLT F (D + 2))) ∩
              ⋃ (i : Fin R) (_ : i.1 < m),
                (K i : Set (Polynomial.degreeLT F (D + 2)))).ncard : ℝ)
           else 0)) := by
  classical
  let stepSet : Fin R → Set (Polynomial.degreeLT F (D + 2)) := fun m ↦
    (K m : Set (Polynomial.degreeLT F (D + 2))) \
      ⋃ (i : Fin R) (_ : i.1 < m.1), (K i : Set (Polynomial.degreeLT F (D + 2)))
  have hdisj : Pairwise fun m₁ m₂ ↦ Disjoint (stepSet m₁) (stepSet m₂) := by
    intro m₁ m₂ hne
    rw [Set.disjoint_left]
    intro x hx1 hx2
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact hx2.2 (Set.mem_iUnion₂.mpr ⟨m₁, hlt, hx1.1⟩)
    · exact hx1.2 (Set.mem_iUnion₂.mpr ⟨m₂, hgt, hx2.1⟩)
  have hunion_step : (⋃ m : Fin R, stepSet m) = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    have hx_univ : x ∈ ⋃ m : Fin R, (K m : Set (Polynomial.degreeLT F (D + 2))) :=
      hcov ▸ Set.mem_univ x
    let Sx : Finset (Fin R) := Finset.univ.filter fun m ↦ x ∈ K m
    have hSx_ne : Sx.Nonempty := by
      obtain ⟨m, hxm⟩ := Set.mem_iUnion.mp hx_univ
      exact ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxm⟩⟩
    let mmin := Sx.min' hSx_ne
    refine ⟨mmin, (Finset.mem_filter.mp (Sx.min'_mem hSx_ne)).2, ?_⟩
    intro hprev
    obtain ⟨i, hi_lt, hxi⟩ := Set.mem_iUnion₂.mp hprev
    have hle : mmin ≤ i := Sx.min'_le i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxi⟩)
    exact absurd hi_lt (not_lt_of_ge hle)
  have huniv_sum : (Fintype.card F : ℝ) ^ (D + 2) = ∑ m : Fin R, ((stepSet m).ncard : ℝ) := by
    have heq_f : (Finset.univ : Finset (Polynomial.degreeLT F (D + 2))) =
        Finset.univ.biUnion fun m : Fin R ↦ (stepSet m).toFinset := by
      ext x
      simp only [Finset.mem_univ, Finset.mem_biUnion, Set.mem_toFinset, true_and, true_iff]
      exact Set.mem_iUnion.mp (hunion_step ▸ Set.mem_univ x)
    have hd_f : ((Finset.univ : Finset (Fin R)) : Set (Fin R)).PairwiseDisjoint
        fun m ↦ (stepSet m).toFinset := by
      intro m₁ _ m₂ _ hne
      change Disjoint (stepSet m₁).toFinset (stepSet m₂).toFinset
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      exact Set.disjoint_left.mp (hdisj hne) (Set.mem_toFinset.mp hx1) (Set.mem_toFinset.mp hx2)
    have hcard_u : Fintype.card (Polynomial.degreeLT F (D + 2)) =
        ∑ m : Fin R, (stepSet m).ncard := by
      rw [← Finset.card_univ, heq_f, Finset.card_biUnion hd_f]
      exact Finset.sum_congr rfl fun m _ ↦ (Set.ncard_eq_toFinset_card' (stepSet m)).symm
    rw [card_degreeLT] at hcard_u
    exact_mod_cast hcard_u
  rw [huniv_sum]
  have hsplit : ∑ m : Fin R, ((stepSet m).ncard : ℝ) =
      (∑ m ∈ Finset.univ.filter (fun m : Fin R ↦ m.1 < m₀), ((stepSet m).ncard : ℝ)) +
      (∑ m ∈ Finset.univ.filter (fun m : Fin R ↦ ¬ m.1 < m₀), ((stepSet m).ncard : ℝ)) := by
    rw [Finset.sum_filter_add_sum_filter_not]
  rw [hsplit]
  congr 1
  · refine Finset.sum_bij (fun (m : Fin R) hm ↦ (⟨m.1, (Finset.mem_filter.mp hm).2⟩ : Fin m₀))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun m₁ _ m₂ _ heq ↦ Fin.ext (Fin.mk.inj_iff.mp heq))
      (fun j _ ↦ ⟨Fin.castLE hm₀ j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, rfl⟩)
      (fun m _ ↦ rfl)
  · refine Finset.sum_bij (fun (m : Fin R) _ ↦ m.1)
      (fun m hm ↦ Finset.mem_Ico.mpr ⟨not_lt.mp (Finset.mem_filter.mp hm).2, m.2⟩)
      (fun m₁ _ m₂ _ heq ↦ Fin.ext heq)
      (fun k hk ↦ ⟨⟨k, (Finset.mem_Ico.mp hk).2⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_lt.mpr (Finset.mem_Ico.mp hk).1⟩, rfl⟩)
      (fun m _ ↦ ?_)
    simp only [m.2, dite_true]
    let Km : Set (Polynomial.degreeLT F (D + 2)) := K m
    let Um : Set (Polynomial.degreeLT F (D + 2)) :=
      ⋃ (i : Fin R) (_ : i.1 < m.1), (K i : Set (Polynomial.degreeLT F (D + 2)))
    have hadd := Set.ncard_inter_add_ncard_sdiff_eq_ncard Km Um (Set.toFinite _)
    have hKm : (Km.ncard : ℝ) = (Fintype.card F : ℝ) ^ D := by
      dsimp [Km]; rw [ncard_submodule_eq_pow, hK_dim m, zpow_natCast]
    have hadd_r : ((Km ∩ Um).ncard : ℝ) + ((Km \ Um).ncard : ℝ) = (Km.ncard : ℝ) := by
      exact_mod_cast hadd
    change ((Km \ Um).ncard : ℝ) = (Fintype.card F : ℝ) ^ D - ((Km ∩ Um).ncard : ℝ)
    linarith

private lemma excess_ge_initial_and_tail {F : Type*} [Field F] [Fintype F]
    {D : ℕ} {cF : Finset F[X]}
    (hne : ∀ f ∈ cF, f ≠ 0) (hdeg : ∀ f ∈ cF, f.natDegree ≤ D)
    (hlt : loneliness F cF < (Fintype.card F : ℝ) ^ (-2 : ℤ))
    (hr_le : maxCodimFourSunflower F D cF ≤ Fintype.card F) :
    let q := Fintype.card F
    let r := maxCodimFourSunflower F D cF
    ∃ (e : Fin cF.card ≃ cF) (mChange : ℕ),
      let K : Fin cF.card → Submodule F (Polynomial.degreeLT F (D + 2)) :=
        fun m ↦ circulantKernel F D 2 (e m).1
      3 ≤ D ∧ 1 ≤ r ∧ r ≤ mChange ∧ mChange ≤ cF.card ∧ 1 + r * (r - 1) ≤ cF.card ∧
      ((r : ℝ) - 1) ^ 3 / (q : ℝ) ^ 3 - 1 / (q : ℝ) +
        (1 / (q : ℝ) ^ 2) * ∑ m ∈ Finset.Ico (1 + r * (r - 1)) cF.card,
          (if hm : m < cF.card then
            (((K ⟨m, hm⟩ : Set (Polynomial.degreeLT F (D + 2))) ∩
              ⋃ (i : Fin cF.card) (_ : i.1 < m),
                (K i : Set (Polynomial.degreeLT F (D + 2)))).ncard : ℝ) /
              (q : ℝ) ^ (D - 1)
           else 0) ≤
        ((cF.card : ℝ) - (q : ℝ) ^ 2) / (q : ℝ) ∧
      (∀ (m : Fin cF.card), r ≤ m.1 → m.1 < mChange →
        let V : Fin m.1 → Submodule F (Polynomial.degreeLT F (D + 2)) :=
          fun i ↦ K ⟨i.1, i.2.trans m.2⟩ ⊓ K m
        (∀ t : ℕ, (t - 1) * (r - 1) < m.1 →
          t ≤ (by classical exact (Finset.univ.image V).card)) ∧
        (∀ i : Fin m.1, (Nat.card (V i) : ℝ) = (q : ℝ) ^ ((D : ℤ) - 2)) ∧
        (∀ i j : Fin m.1, V i ≠ V j →
          (Nat.card ↥(V i ⊓ V j) : ℝ) ≤ (q : ℝ) ^ ((D : ℤ) - 3)) ∧
        (∃ (idx : Fin r → Fin m.1) (L : Submodule F (Polynomial.degreeLT F (D + 2))),
          Function.Injective (fun a ↦ V (idx a)) ∧
          IsSubspaceSunflower (fun a ↦ V (idx a)) L ∧
          (Nat.card L : ℝ) ≤ (q : ℝ) ^ ((D : ℤ) - 3))) ∧
      (∀ (m : Fin cF.card), mChange ≤ m.1 →
        (q : ℝ) ^ (D - 1) ≤
          (((K m : Set (Polynomial.degreeLT F (D + 2))) ∩
            ⋃ (i : Fin cF.card) (_ : i.1 < m.1),
              (K i : Set (Polynomial.degreeLT F (D + 2)))).ncard : ℝ)) := by
  classical
  obtain ⟨hD3, hr1⟩ := three_le_of_covering_of_maxCodimFourSunflower_le hne hdeg hlt hr_le
  obtain ⟨e, mChange, _, hrmc, hmcR, hminit, hinit_le, hpre, hsun, hpost⟩ :=
    exists_chow_rimanic_ordering hne hdeg hlt hr_le
  let q := Fintype.card F
  let r := maxCodimFourSunflower F D cF
  let K : Fin cF.card → Submodule F (Polynomial.degreeLT F (D + 2)) :=
    fun m ↦ circulantKernel F D 2 (e m).1
  have hK_dim : ∀ m, Module.finrank F (K m) = D := fun m ↦
    finrank_circulantKernel F (hne _ (e m).2) (hdeg _ (e m).2)
  have hcov : (⋃ m : Fin cF.card, (K m : Set (Polynomial.degreeLT F (D + 2)))) = Set.univ := by
    have hc := (loneliness_lt_iff_biUnion_circulantKernel_eq_univ F hdeg).mp hlt
    ext x; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    obtain ⟨f, hf, hxf⟩ := Set.mem_iUnion₂.mp (hc ▸ Set.mem_univ x)
    exact ⟨e.symm ⟨f, hf⟩, by simpa [K] using hxf⟩
  have hpart := ordered_union_partition_sum K hK_dim hcov hminit
  have hq_pos : (0 : ℝ) < q := card_field_pos_real F
  have hq2 : 2 ≤ q := two_le_card_field F
  have hSinit : initialCoveringBound q D r ≤
      ((1 + r * (r - 1) : ℕ) : ℝ) * (q : ℝ) ^ D -
        ((r : ℝ) - 1) ^ 3 * (q : ℝ) ^ (D - 2) + (q : ℝ) ^ (D - 2) := by
    rw [initialCoveringBound_def]
    have hzD2 : (q : ℝ) ^ ((D : ℤ) - 2) = (q : ℝ) ^ (D - 2) := by
      rw [← zpow_natCast]; congr 1; omega
    have hzD3 : (q : ℝ) ^ ((D : ℤ) - 3) = (q : ℝ) ^ (D - 3) := by
      rw [← zpow_natCast]; congr 1; omega
    have hpD : (q : ℝ) ^ D = (q : ℝ) ^ 3 * (q : ℝ) ^ (D - 3) := by
      rw [← pow_add, show 3 + (D - 3) = D by omega]
    have hpD2 : (q : ℝ) ^ (D - 2) = (q : ℝ) * (q : ℝ) ^ (D - 3) := by
      rw [← pow_succ', show D - 3 + 1 = D - 2 by omega]
    rw [hzD2, hzD3, hpD, hpD2]
    have hr_le_r : (r : ℝ) ≤ q := by exact_mod_cast hr_le
    have hm_cast : ((1 + r * (r - 1) : ℕ) : ℝ) = 1 + (r : ℝ) * ((r : ℝ) - 1) := by
      rw [Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_sub hr1, Nat.cast_one]
    rw [hm_cast]
    have hp3_pos : (0 : ℝ) < (q : ℝ) ^ (D - 3) := pow_pos hq_pos _
    have hdiff_id :
        ((1 + (r : ℝ) * ((r : ℝ) - 1)) * ((q : ℝ) ^ 3 * (q : ℝ) ^ (D - 3)) -
          ((r : ℝ) - 1) ^ 3 * ((q : ℝ) * (q : ℝ) ^ (D - 3)) + (q : ℝ) * (q : ℝ) ^ (D - 3)) -
        ((q : ℝ) ^ 3 * (q : ℝ) ^ (D - 3) +
          ((r : ℝ) - 1) * ((q : ℝ) ^ 3 * (q : ℝ) ^ (D - 3) - (q : ℝ) * (q : ℝ) ^ (D - 3)) +
          ((r : ℝ) - 1) ^ 2 *
            ((q : ℝ) ^ 3 * (q : ℝ) ^ (D - 3) - (r : ℝ) * ((q : ℝ) * (q : ℝ) ^ (D - 3)) +
              ((r : ℝ) - 1) * (q : ℝ) ^ (D - 3))) =
        (((r : ℝ) - 1) ^ 2 * (q : ℝ) + (r : ℝ) * (q : ℝ) - ((r : ℝ) - 1) ^ 3) *
          (q : ℝ) ^ (D - 3) := by ring
    have hbr_nn :
        0 ≤ ((r : ℝ) - 1) ^ 2 * (q : ℝ) + (r : ℝ) * (q : ℝ) - ((r : ℝ) - 1) ^ 3 := by
      have h1 : ((r : ℝ) - 1) ^ 3 = ((r : ℝ) - 1) ^ 2 * ((r : ℝ) - 1) := by ring
      have h2 : ((r : ℝ) - 1) ^ 2 * ((r : ℝ) - 1) ≤ ((r : ℝ) - 1) ^ 2 * (q : ℝ) :=
        mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
      have h3 : 0 ≤ (r : ℝ) * (q : ℝ) := by positivity
      linarith
    have hprod_nn := mul_nonneg hbr_nn hp3_pos.le
    linarith
  let delta : ℕ → ℝ := fun m ↦
    if hm : m < cF.card then
      (((K ⟨m, hm⟩ : Set (Polynomial.degreeLT F (D + 2))) ∩
        ⋃ (i : Fin cF.card) (_ : i.1 < m),
          (K i : Set (Polynomial.degreeLT F (D + 2)))).ncard : ℝ) / (q : ℝ) ^ (D - 1)
    else 0
  have htail_eq : ∑ m ∈ Finset.Ico (1 + r * (r - 1)) cF.card,
      ((q : ℝ) ^ D -
        (if hm : m < cF.card then
          (((K ⟨m, hm⟩ : Set (Polynomial.degreeLT F (D + 2))) ∩
            ⋃ (i : Fin cF.card) (_ : i.1 < m),
              (K i : Set (Polynomial.degreeLT F (D + 2)))).ncard : ℝ)
         else 0)) =
      ((cF.card - (1 + r * (r - 1)) : ℕ) : ℝ) * (q : ℝ) ^ D -
        (q : ℝ) ^ (D - 1) * ∑ m ∈ Finset.Ico (1 + r * (r - 1)) cF.card, delta m := by
    have hterm : ∀ m ∈ Finset.Ico (1 + r * (r - 1)) cF.card,
        ((q : ℝ) ^ D -
          (if hm : m < cF.card then
            (((K ⟨m, hm⟩ : Set (Polynomial.degreeLT F (D + 2))) ∩
              ⋃ (i : Fin cF.card) (_ : i.1 < m),
                (K i : Set (Polynomial.degreeLT F (D + 2)))).ncard : ℝ)
           else 0)) =
        (q : ℝ) ^ D - (q : ℝ) ^ (D - 1) * delta m := by
      intro m hm
      have hlt_m : m < cF.card := (Finset.mem_Ico.mp hm).2
      simp only [delta, hlt_m, dite_true]
      have hp_ne : (q : ℝ) ^ (D - 1) ≠ 0 := pow_ne_zero _ hq_pos.ne'
      field_simp [hp_ne]
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_const,
      Nat.card_Ico, nsmul_eq_mul, ← Finset.mul_sum]
  have hcomb : (q : ℝ) ^ (D + 2) ≤
      (cF.card : ℝ) * (q : ℝ) ^ D -
        ((r : ℝ) - 1) ^ 3 * (q : ℝ) ^ (D - 2) + (q : ℝ) ^ (D - 2) -
        (q : ℝ) ^ (D - 1) * ∑ m ∈ Finset.Ico (1 + r * (r - 1)) cF.card, delta m := by
    have hinit_le' : (∑ m : Fin (1 + r * (r - 1)),
        (((K (Fin.castLE hminit m) : Set (Polynomial.degreeLT F (D + 2))) \
          ⋃ (i : Fin cF.card) (_ : i.1 < m.1),
            (K i : Set (Polynomial.degreeLT F (D + 2)))).ncard : ℝ)) ≤
        initialCoveringBound q D r := hinit_le
    have h1 := hinit_le'.trans hSinit
    have hsub_c : ((cF.card - (1 + r * (r - 1)) : ℕ) : ℝ) =
        (cF.card : ℝ) - ((1 + r * (r - 1) : ℕ) : ℝ) := Nat.cast_sub hminit
    change (q : ℝ) ^ (D + 2) = _ + _ at hpart
    rw [htail_eq, hsub_c, sub_mul] at hpart
    linarith
  have hexcess : ((r : ℝ) - 1) ^ 3 / (q : ℝ) ^ 3 - 1 / (q : ℝ) +
      (1 / (q : ℝ) ^ 2) * ∑ m ∈ Finset.Ico (1 + r * (r - 1)) cF.card, delta m ≤
      ((cF.card : ℝ) - (q : ℝ) ^ 2) / (q : ℝ) := by
    have hpD : (q : ℝ) ^ D = (q : ℝ) ^ 2 * (q : ℝ) ^ (D - 2) := by
      rw [← pow_add, show 2 + (D - 2) = D by omega]
    have hpD1 : (q : ℝ) ^ (D - 1) = (q : ℝ) * (q : ℝ) ^ (D - 2) := by
      rw [← pow_succ', show D - 2 + 1 = D - 1 by omega]
    have hpD4 : (q : ℝ) ^ (D + 2) = (q : ℝ) ^ 4 * (q : ℝ) ^ (D - 2) := by
      rw [← pow_add, show 4 + (D - 2) = D + 2 by omega]
    rw [hpD4, hpD, hpD1] at hcomb
    have hp2_pos : (0 : ℝ) < (q : ℝ) ^ (D - 2) := pow_pos hq_pos _
    set Ssum := ∑ m ∈ Finset.Ico (1 + r * (r - 1)) cF.card, delta m
    have hfact :
        ((q : ℝ) ^ 4 + ((r : ℝ) - 1) ^ 3 - 1 + (q : ℝ) * Ssum) * (q : ℝ) ^ (D - 2) ≤
        ((cF.card : ℝ) * (q : ℝ) ^ 2) * (q : ℝ) ^ (D - 2) := by
      have hid : (cF.card : ℝ) * ((q : ℝ) ^ 2 * (q : ℝ) ^ (D - 2)) -
          ((r : ℝ) - 1) ^ 3 * (q : ℝ) ^ (D - 2) + (q : ℝ) ^ (D - 2) -
          (q : ℝ) * (q : ℝ) ^ (D - 2) * Ssum =
          ((cF.card : ℝ) * (q : ℝ) ^ 2 - ((r : ℝ) - 1) ^ 3 + 1 - (q : ℝ) * Ssum) *
            (q : ℝ) ^ (D - 2) := by ring
      linarith
    have hdiv1 := le_of_mul_le_mul_right hfact hp2_pos
    have hq3_pos : (0 : ℝ) < (q : ℝ) ^ 3 := pow_pos hq_pos 3
    have hmul_q3 :
        (((r : ℝ) - 1) ^ 3 / (q : ℝ) ^ 3 - 1 / (q : ℝ) + (1 / (q : ℝ) ^ 2) * Ssum) *
          (q : ℝ) ^ 3 ≤
        (((cF.card : ℝ) - (q : ℝ) ^ 2) / (q : ℝ)) * (q : ℝ) ^ 3 := by
      have hq_ne : (q : ℝ) ≠ 0 := hq_pos.ne'
      have hl : (((r : ℝ) - 1) ^ 3 / (q : ℝ) ^ 3 - 1 / (q : ℝ) + (1 / (q : ℝ) ^ 2) * Ssum) *
          (q : ℝ) ^ 3 = ((r : ℝ) - 1) ^ 3 - (q : ℝ) ^ 2 + (q : ℝ) * Ssum := by
        field_simp [hq_ne]
      have hr' : (((cF.card : ℝ) - (q : ℝ) ^ 2) / (q : ℝ)) * (q : ℝ) ^ 3 =
          (cF.card : ℝ) * (q : ℝ) ^ 2 - (q : ℝ) ^ 4 := by
        field_simp [hq_ne]
      have hq2_ge1 : (1 : ℝ) ≤ (q : ℝ) ^ 2 := by
        have : (2 : ℝ) ≤ q := by exact_mod_cast hq2
        nlinarith
      linarith
    exact le_of_mul_le_mul_right hmul_q3 hq3_pos
  refine ⟨e, mChange, hD3, hr1, hrmc, hmcR, hminit, hexcess, fun m hrm hmc ↦ ?_, hpost⟩
  obtain ⟨h1, h2, h3⟩ := hpre m hrm hmc
  refine ⟨fun t ht ↦ ?_, h2, h3, hsun m hrm hmc⟩
  convert h1 t ht

/-- Initial-phase cubic lower bound on the normalized $k = 2$ covering excess when the maximum
codimension-four sunflower has size $r \le q$:
$$\frac{(r - 1)^3}{q^3} - \frac{1}{q} \le \frac{|\mathcal{F}| - q^2}{q}.$$ -/
theorem excess_ge_initial_cube_of_sunflower_le {F : Type*} [Field F] [Fintype F]
    {D : ℕ} {cF : Finset F[X]} (hne : ∀ f ∈ cF, f ≠ 0) (hdeg : ∀ f ∈ cF, f.natDegree ≤ D)
    (hlt : loneliness F cF < (Fintype.card F : ℝ) ^ (-2 : ℤ))
    (hr_le : maxCodimFourSunflower F D cF ≤ Fintype.card F) :
    ((maxCodimFourSunflower F D cF : ℝ) - 1) ^ 3 / (Fintype.card F : ℝ) ^ 3 -
      1 / (Fintype.card F : ℝ) ≤
      ((cF.card : ℝ) - (Fintype.card F : ℝ) ^ 2) / (Fintype.card F : ℝ) := by
  obtain ⟨e, _, _, _, _, _, _, hexcess, _, _⟩ := excess_ge_initial_and_tail hne hdeg hlt hr_le
  have hsum_nn : 0 ≤ (1 / (Fintype.card F : ℝ) ^ 2) *
      ∑ m ∈ Finset.Ico (1 + maxCodimFourSunflower F D cF *
        (maxCodimFourSunflower F D cF - 1)) cF.card,
        (if hm : m < cF.card then
          (((circulantKernel F D 2 (e ⟨m, hm⟩).1 : Set (Polynomial.degreeLT F (D + 2))) ∩
            ⋃ (i : Fin cF.card) (_ : i.1 < m),
              (circulantKernel F D 2 (e i).1 : Set (Polynomial.degreeLT F (D + 2)))).ncard : ℝ) /
            (Fintype.card F : ℝ) ^ (D - 1)
         else 0) :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun m _ ↦ by split_ifs <;> positivity)
  linarith

/-- Normalized $k = 2$ covering excess lower bound $1 - \frac{1}{q} \le \frac{|\mathcal{F}| - q^2}
{q}$ in the degenerate case $r = 1$. -/
theorem excess_ge_one_sub_inv_of_sunflower_eq_one {F : Type*} [Field F] [Fintype F]
    {D : ℕ} {cF : Finset F[X]} (hne : ∀ f ∈ cF, f ≠ 0) (hdeg : ∀ f ∈ cF, f.natDegree ≤ D)
    (hlt : loneliness F cF < (Fintype.card F : ℝ) ^ (-2 : ℤ))
    (hr1 : maxCodimFourSunflower F D cF = 1) :
    1 - 1 / (Fintype.card F : ℝ) ≤
      ((cF.card : ℝ) - (Fintype.card F : ℝ) ^ 2) / (Fintype.card F : ℝ) := by
  classical
  have hq2 : 2 ≤ Fintype.card F := two_le_card_field F
  have hq_pos : (0 : ℝ) < Fintype.card F := card_field_pos_real F
  have hr_le : maxCodimFourSunflower F D cF ≤ Fintype.card F := by omega
  obtain ⟨e, mChange, _, _, hrmc, _, _, hexcess, hpre, hpost⟩ :=
    excess_ge_initial_and_tail hne hdeg hlt hr_le
  dsimp only at hexcess hpre hpost
  have hcard_gt : Fintype.card F ^ 2 < cF.card :=
    card_gt_pow_of_covering F (by decide : 1 ≤ 2) hne hdeg hlt
  have hmc_eq1 : mChange = 1 := by
    by_contra hne1
    have hrmc1 : 1 ≤ mChange := hr1 ▸ hrmc
    have hgt1 : 1 < mChange := by omega
    have h4 : 4 ≤ Fintype.card F ^ 2 := by
      calc 4 = 2 ^ 2 := rfl
        _ ≤ Fintype.card F ^ 2 := Nat.pow_le_pow_left hq2 2
    have h1_lt_R : 1 < cF.card := by omega
    obtain ⟨ht_le, _, _, _⟩ := hpre ⟨1, h1_lt_R⟩ hr1.le hgt1
    have h2_le := (ht_le 2 (by simp [hr1])).trans Finset.card_image_le
    rw [Finset.card_univ, Fintype.card_fin] at h2_le
    change 2 ≤ 1 at h2_le; omega
  simp only [hr1, Nat.sub_self, mul_zero, add_zero, Nat.cast_one, sub_self] at hexcess
  have hsum_ge : (Fintype.card F : ℝ) ^ 2 ≤ ∑ m ∈ Finset.Ico 1 cF.card,
      (if hm : m < cF.card then
        (((circulantKernel F D 2 (e ⟨m, hm⟩).1 : Set (Polynomial.degreeLT F (D + 2))) ∩
          ⋃ (i : Fin cF.card) (_ : i.1 < m),
            (circulantKernel F D 2 (e i).1 : Set (Polynomial.degreeLT F (D + 2)))).ncard : ℝ) /
          (Fintype.card F : ℝ) ^ (D - 1)
       else 0) := by
    calc (Fintype.card F : ℝ) ^ 2
      _ ≤ ((cF.card - 1 : ℕ) : ℝ) := by
        have : Fintype.card F ^ 2 ≤ cF.card - 1 := by omega
        exact_mod_cast this
      _ = ∑ _ ∈ Finset.Ico 1 cF.card, (1 : ℝ) := by
        rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]
      _ ≤ _ := Finset.sum_le_sum fun m hm ↦ by
        obtain ⟨hm1, hmR⟩ := Finset.mem_Ico.mp hm
        simp only [hmR, dite_true, one_le_div (pow_pos hq_pos _)]
        exact hpost ⟨m, hmR⟩ (hmc_eq1.trans_le hm1)
  have h1_le := mul_le_mul_of_nonneg_left hsum_ge (by positivity : 0 ≤ 1 / (Fintype.card F : ℝ) ^ 2)
  have hid : (1 / (Fintype.card F : ℝ) ^ 2) * (Fintype.card F : ℝ) ^ 2 = 1 := by
    field_simp [hq_pos.ne']
  have h03 : (0 : ℝ) ^ 3 / (Fintype.card F : ℝ) ^ 3 = 0 := by norm_num
  linarith

private lemma per_step_overlap_bounds_of_two_le_lt {F : Type*} [Field F] [Fintype F]
    {D R mChange : ℕ} (hD3 : 3 ≤ D)
    {r : ℕ} (hr2 : 2 ≤ r) (hr_lt : r < Fintype.card F)
    (K : Fin R → Submodule F (Polynomial.degreeLT F (D + 2)))
    (hpre : ∀ (m : Fin R), r ≤ m.1 → m.1 < mChange →
      let V : Fin m.1 → Submodule F (Polynomial.degreeLT F (D + 2)) :=
        fun i ↦ K ⟨i.1, i.2.trans m.2⟩ ⊓ K m
      (∀ t : ℕ, (t - 1) * (r - 1) < m.1 →
        t ≤ (by classical exact (Finset.univ.image V).card)) ∧
      (∀ i : Fin m.1, (Nat.card (V i) : ℝ) = (Fintype.card F : ℝ) ^ ((D : ℤ) - 2)) ∧
      (∀ i j : Fin m.1, V i ≠ V j →
        (Nat.card ↥(V i ⊓ V j) : ℝ) ≤ (Fintype.card F : ℝ) ^ ((D : ℤ) - 3)) ∧
      (∃ (idx : Fin r → Fin m.1) (L : Submodule F (Polynomial.degreeLT F (D + 2))),
        Function.Injective (fun a ↦ V (idx a)) ∧
        IsSubspaceSunflower (fun a ↦ V (idx a)) L ∧
        (Nat.card L : ℝ) ≤ (Fintype.card F : ℝ) ^ ((D : ℤ) - 3)))
    (hpost : ∀ (m : Fin R), mChange ≤ m.1 →
      (Fintype.card F : ℝ) ^ (D - 1) ≤
        (((K m : Set (Polynomial.degreeLT F (D + 2))) ∩
          ⋃ (i : Fin R) (_ : i.1 < m.1),
            (K i : Set (Polynomial.degreeLT F (D + 2)))).ncard : ℝ))
    {m : ℕ} (hm_ge : 1 + r * (r - 1) ≤ m) (hm_lt : m < R) :
    let qR := (Fintype.card F : ℝ)
    let k := (m - 1) / (r - 1)
    let u := (k : ℝ) / qR
    let lamR := (r : ℝ) / qR
    let delta_m := (((K ⟨m, hm_lt⟩ : Set (Polynomial.degreeLT F (D + 2))) ∩
      ⋃ (i : Fin R) (_ : i.1 < m),
        (K i : Set (Polynomial.degreeLT F (D + 2)))).ncard : ℝ) / qR ^ (D - 1)
    aTilde u ≤ delta_m ∧ max (aTilde u) (bTilde lamR u) - 1 / qR ≤ delta_m := by
  classical
  let q := Fintype.card F
  let qR : ℝ := (Fintype.card F : ℝ)
  have hq_pos : 0 < qR := card_field_pos_real F
  have hq2 : 2 ≤ q := two_le_card_field F
  have hr_lt_r : (r : ℝ) < qR := Nat.cast_lt.mpr hr_lt
  let k : ℕ := (m - 1) / (r - 1)
  let u : ℝ := (k : ℝ) / qR
  let lamR : ℝ := (r : ℝ) / qR
  let mFin : Fin R := ⟨m, hm_lt⟩
  let Im : Set (Polynomial.degreeLT F (D + 2)) :=
    (K mFin : Set (Polynomial.degreeLT F (D + 2))) ∩
      ⋃ (i : Fin R) (_ : i.1 < m), (K i : Set (Polynomial.degreeLT F (D + 2)))
  let delta_m : ℝ := (Im.ncard : ℝ) / qR ^ (D - 1)
  have hk_ge_r : r ≤ k := by
    dsimp [k]
    exact (Nat.le_div_iff_mul_le (by omega : 0 < r - 1)).mpr (by omega)
  have hu_nn : 0 ≤ u := div_nonneg (Nat.cast_nonneg k) hq_pos.le
  have hlam0 : 0 ≤ lamR := div_nonneg (Nat.cast_nonneg r) hq_pos.le
  have hlam1 : lamR < 1 := (div_lt_one hq_pos).mpr hr_lt_r
  have hlam_le_u : lamR ≤ u :=
    div_le_div_of_nonneg_right (by exact_mod_cast hk_ge_r) hq_pos.le
  by_cases hmc : mChange ≤ m
  · have hge1 : 1 ≤ delta_m := by
      dsimp [delta_m]
      rw [one_le_div (pow_pos hq_pos _)]
      exact hpost mFin hmc
    have ha_le1 : aTilde u ≤ 1 := aTilde_le_one hu_nn
    have hb_le1 : bTilde lamR u ≤ 1 := bTilde_le_one hlam0 hlam1 hlam_le_u
    have hmax_le1 : max (aTilde u) (bTilde lamR u) ≤ 1 := max_le ha_le1 hb_le1
    have hinv_nn : 0 ≤ 1 / qR := by positivity
    exact ⟨ha_le1.trans hge1, by linarith⟩
  push Not at hmc
  have hr_le_m : r ≤ m := by
    have : r * 1 ≤ r * (r - 1) := Nat.mul_le_mul_left r (by omega)
    omega
  obtain ⟨ht_le, hV_card, hV_inter, idx, L, hidx_inj, hsun, hL_card⟩ := hpre mFin hr_le_m hmc
  let V : Fin m → Submodule F (Polynomial.degreeLT F (D + 2)) :=
    fun i ↦ K ⟨i.1, i.2.trans hm_lt⟩ ⊓ K mFin
  let t : ℕ := k + 1
  have hrt : r < t := by omega
  have ht_cond : (t - 1) * (r - 1) < m := by
    dsimp [t, k]
    have hmul := Nat.div_mul_le_self (m - 1) (r - 1)
    omega
  have ht_card : t ≤ (Finset.univ.image V).card := by convert ht_le t ht_cond
  let imgV : Finset (Submodule F (Polynomial.degreeLT F (D + 2))) := Finset.univ.image V
  let sunSet : Finset (Submodule F (Polynomial.degreeLT F (D + 2))) :=
    Finset.univ.image (fun a : Fin r ↦ V (idx a))
  have hsun_sub : sunSet ⊆ imgV := by
    intro U hU
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hU
    exact Finset.mem_image_of_mem V (Finset.mem_univ (idx a))
  have hsun_card : sunSet.card = r := by
    rw [Finset.card_image_of_injective _ hidx_inj, Finset.card_univ, Fintype.card_fin]
  have hsdiff_ge : t - r ≤ (imgV \ sunSet).card := by
    have htc : t ≤ imgV.card := ht_card
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsun_sub, hsun_card]
    omega
  obtain ⟨extra, hextra_sub, hextra_card⟩ := Finset.exists_subset_card_eq hsdiff_ge
  let eExtra : Fin (t - r) ≃ extra :=
    (Fintype.equivFinOfCardEq ((Fintype.card_coe extra).trans hextra_card)).symm
  let W : Fin t → Submodule F (Polynomial.degreeLT F (D + 2)) := fun j ↦
    if hj : j.1 < r then V (idx ⟨j.1, hj⟩) else (eExtra ⟨j.1 - r, by omega⟩).1
  have hW_mem_img : ∀ j : Fin t, W j ∈ imgV := by
    intro j; dsimp [W]
    split_ifs with hj
    · exact Finset.mem_image_of_mem V (Finset.mem_univ _)
    · exact (Finset.mem_sdiff.mp (hextra_sub (eExtra ⟨j.1 - r, by omega⟩).2)).1
  have hW_inj : Function.Injective W := by
    intro j₁ j₂ heq
    dsimp [W] at heq
    by_cases h1 : j₁.1 < r <;> by_cases h2 : j₂.1 < r
    · simp only [h1, h2, dite_true] at heq
      have hidx_eq := hidx_inj heq
      exact Fin.ext (Fin.mk.inj_iff.mp hidx_eq)
    · simp only [h1, h2, dite_true, dite_false] at heq
      have hmem_s : V (idx ⟨j₁.1, h1⟩) ∈ sunSet :=
        Finset.mem_image_of_mem _ (Finset.mem_univ _)
      have hnot_s : (eExtra ⟨j₂.1 - r, by omega⟩).1 ∉ sunSet :=
        (Finset.mem_sdiff.mp (hextra_sub (eExtra ⟨j₂.1 - r, by omega⟩).2)).2
      exact absurd (heq ▸ hmem_s) hnot_s
    · simp only [h1, h2, dite_true, dite_false] at heq
      have hmem_s : V (idx ⟨j₂.1, h2⟩) ∈ sunSet :=
        Finset.mem_image_of_mem _ (Finset.mem_univ _)
      have hnot_s : (eExtra ⟨j₁.1 - r, by omega⟩).1 ∉ sunSet :=
        (Finset.mem_sdiff.mp (hextra_sub (eExtra ⟨j₁.1 - r, by omega⟩).2)).2
      exact absurd (heq.symm ▸ hmem_s) hnot_s
    · simp only [h1, h2, dite_false] at heq
      have he_eq := eExtra.injective (Subtype.ext heq)
      have hsub_eq : j₁.1 - r = j₂.1 - r := Fin.mk.inj_iff.mp he_eq
      exact Fin.ext (by omega)
  have hW_card : ∀ j : Fin t, (Nat.card (W j) : ℝ) = qR ^ ((D : ℤ) - 2) := by
    intro j
    obtain ⟨i, -, hi_eq⟩ := Finset.mem_image.mp (hW_mem_img j)
    rw [← hi_eq]; exact hV_card i
  have hW_inter : ∀ j₁ j₂ : Fin t, W j₁ ≠ W j₂ →
      (Nat.card ↥(W j₁ ⊓ W j₂) : ℝ) ≤ qR ^ ((D : ℤ) - 3) := by
    intro j₁ j₂ hne
    obtain ⟨i₁, -, hi₁⟩ := Finset.mem_image.mp (hW_mem_img j₁)
    obtain ⟨i₂, -, hi₂⟩ := Finset.mem_image.mp (hW_mem_img j₂)
    rw [← hi₁, ← hi₂]
    exact hV_inter i₁ i₂ fun h ↦ hne (by rw [← hi₁, ← hi₂]; exact h)
  have hW_sun : IsSubspaceSunflower (fun a : Fin r ↦ W (Fin.castLE hrt.le a)) L := by
    have hfun : (fun a : Fin r ↦ W (Fin.castLE hrt.le a)) = (fun a : Fin r ↦ V (idx a)) := by
      ext a; dsimp [W]; simp [a.2]
    rwa [hfun]
  have hW_sub_Im : (⋃ j : Fin t, (W j : Set (Polynomial.degreeLT F (D + 2)))) ⊆ Im := by
    intro x hx
    obtain ⟨j, hxj⟩ := Set.mem_iUnion.mp hx
    obtain ⟨i, -, hi_eq⟩ := Finset.mem_image.mp (hW_mem_img j)
    have hxi : x ∈ V i := hi_eq ▸ hxj
    exact ⟨hxi.2, Set.mem_iUnion₂.mpr ⟨⟨i.1, i.2.trans hm_lt⟩, i.2, hxi.1⟩⟩
  have hW_ncard_le :
      ((⋃ j : Fin t, (W j : Set (Polynomial.degreeLT F (D + 2)))).ncard : ℝ) ≤ (Im.ncard : ℝ) := by
    exact_mod_cast Set.ncard_le_ncard hW_sub_Im (Set.toFinite _)
  have hbasic := (subspace_union_ncard_ge_of_injective W hW_inj hW_card hW_inter).trans hW_ncard_le
  have hzD2 : qR ^ ((D : ℤ) - 2) = qR ^ (D - 2) := by rw [← zpow_natCast]; congr 1; omega
  have hzD3 : qR ^ ((D : ℤ) - 3) = qR ^ (D - 3) := by rw [← zpow_natCast]; congr 1; omega
  have hpD1_D2 : qR ^ (D - 1) = qR * qR ^ (D - 2) := by
    rw [← pow_succ', show D - 2 + 1 = D - 1 by omega]
  have hpD1_D3 : qR ^ (D - 1) = qR ^ 2 * qR ^ (D - 3) := by
    rw [← pow_add, show 2 + (D - 3) = D - 1 by omega]
  have ht_sub1 : (t : ℝ) - 1 = (k : ℝ) := by dsimp [t]; push_cast; ring
  have ha_le_delta : aTilde u ≤ delta_m := by
    change _ ≤ _ at hbasic
    rw [hzD2, ht_sub1] at hbasic
    dsimp [delta_m, u]
    rw [aTilde_def, le_div_iff₀ (pow_pos hq_pos _), hpD1_D2]
    have hkt : (k : ℝ) ≤ (t : ℝ) := by dsimp [t]; push_cast; linarith
    have hv_nn : 0 ≤ vartheta ((k : ℝ) / qR) := vartheta_nonneg hu_nn
    have h1 : (k : ℝ) / qR * vartheta ((k : ℝ) / qR) * (qR * qR ^ (D - 2)) =
        (k : ℝ) * qR ^ (D - 2) * vartheta ((k : ℝ) / qR) := by
      field_simp [hq_pos.ne']
    rw [h1]
    have h2 : (k : ℝ) * qR ^ (D - 2) * vartheta ((k : ℝ) / qR) ≤
        (t : ℝ) * qR ^ (D - 2) * vartheta ((k : ℝ) / qR) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hkt (pow_nonneg hq_pos.le _)) hv_nn
    exact h2.trans hbasic
  have hsun_bd := (subspace_sunflower_union_ncard_ge_of_injective (by omega : 1 ≤ r) hr_lt.le
    hrt.le W L hW_inj hW_card hW_inter hW_sun hL_card).trans hW_ncard_le
  have hnot_or : ¬ (t = r ∨ r = Fintype.card F) := by omega
  simp only [hnot_or, ite_false] at hsun_bd
  change (r : ℝ) * qR ^ ((D : ℤ) - 2) - ((r : ℝ) - 1) * qR ^ ((D : ℤ) - 3) +
      ((t : ℝ) - (r : ℝ)) * (qR - (r : ℝ)) * qR ^ ((D : ℤ) - 3) *
      vartheta (((t : ℝ) - (r : ℝ) - 1) / (qR - (r : ℝ))) ≤ (Im.ncard : ℝ) at hsun_bd
  rw [hzD2, hzD3] at hsun_bd
  have hb_le_delta : bTilde lamR u - 1 / qR ≤ delta_m := by
    dsimp [delta_m, u, lamR]
    rw [bTilde_def, le_div_iff₀ (pow_pos hq_pos _), hpD1_D3]
    have hpD2_D3 : qR ^ (D - 2) = qR * qR ^ (D - 3) := by
      rw [← pow_succ', show D - 3 + 1 = D - 2 by omega]
    rw [hpD2_D3] at hsun_bd
    have hq_ne : qR ≠ 0 := hq_pos.ne'
    have hqr_pos : 0 < qR - (r : ℝ) := by linarith
    have harg_eq : ((k : ℝ) / qR - (r : ℝ) / qR) / (1 - (r : ℝ) / qR) =
        ((t : ℝ) - (r : ℝ) - 1) / (qR - (r : ℝ)) := by
      have ht_c : (t : ℝ) = (k : ℝ) + 1 := by dsimp [t]; push_cast; rfl
      rw [ht_c]
      field_simp [hq_ne, hqr_pos.ne']
      ring
    rw [harg_eq]
    set θ := vartheta (((t : ℝ) - (r : ℝ) - 1) / (qR - (r : ℝ)))
    have hθ_nn : 0 ≤ θ := vartheta_nonneg (div_nonneg (by
      have : (r : ℝ) + 1 ≤ (t : ℝ) := by exact_mod_cast hrt
      linarith) hqr_pos.le)
    have hl_id : ((r : ℝ) / qR + ((k : ℝ) / qR - (r : ℝ) / qR) * (1 - (r : ℝ) / qR) * θ -
        1 / qR) * (qR ^ 2 * qR ^ (D - 3)) =
        ((r : ℝ) * qR - qR + ((k : ℝ) - (r : ℝ)) * (qR - (r : ℝ)) * θ) * qR ^ (D - 3) := by
      field_simp [hq_ne]; ring
    rw [hl_id]
    have hcomp :
        ((r : ℝ) * qR - qR + ((k : ℝ) - (r : ℝ)) * (qR - (r : ℝ)) * θ) * qR ^ (D - 3) ≤
        (r : ℝ) * (qR * qR ^ (D - 3)) - ((r : ℝ) - 1) * qR ^ (D - 3) +
          ((t : ℝ) - (r : ℝ)) * (qR - (r : ℝ)) * qR ^ (D - 3) * θ := by
      have hid_diff :
          ((r : ℝ) * (qR * qR ^ (D - 3)) - ((r : ℝ) - 1) * qR ^ (D - 3) +
            ((t : ℝ) - (r : ℝ)) * (qR - (r : ℝ)) * qR ^ (D - 3) * θ) -
          (((r : ℝ) * qR - qR + ((k : ℝ) - (r : ℝ)) * (qR - (r : ℝ)) * θ) * qR ^ (D - 3)) =
          ((qR - ((r : ℝ) - 1)) + ((t : ℝ) - (k : ℝ)) * (qR - (r : ℝ)) * θ) * qR ^ (D - 3) := by
        ring
      have htk1 : (0 : ℝ) ≤ (t : ℝ) - (k : ℝ) := by dsimp [t]; push_cast; linarith
      have h1 : 0 ≤ (qR - ((r : ℝ) - 1)) + ((t : ℝ) - (k : ℝ)) * (qR - (r : ℝ)) * θ :=
        add_nonneg (by linarith) (mul_nonneg (mul_nonneg htk1 hqr_pos.le) hθ_nn)
      have h2 := mul_nonneg h1 (pow_nonneg hq_pos.le (D - 3))
      linarith
    exact hcomp.trans hsun_bd
  refine ⟨ha_le_delta, ?_⟩
  rcases max_choice (aTilde u) (bTilde lamR u) with hmax | hmax <;> rw [hmax]
  · have : 0 ≤ 1 / qR := by positivity
    linarith
  · exact hb_le_delta

private lemma block_sum_le_tail_sum {R r k₀ k₁ : ℕ} (hr2 : 2 ≤ r)
    (hk₀ : r ≤ k₀) (hk₀₁ : k₀ ≤ k₁) (hk₁R : 1 + k₁ * (r - 1) ≤ R)
    (delta : ℕ → ℝ) (hdelta_nn : ∀ m, 0 ≤ delta m)
    (g : ℕ → ℝ) (hg_nn : ∀ k ∈ Finset.Ico k₀ k₁, 0 ≤ g k)
    (hstep : ∀ m ∈ Finset.Ico (1 + k₀ * (r - 1)) (1 + k₁ * (r - 1)),
      g ((m - 1) / (r - 1)) ≤ delta m) :
    ((r - 1 : ℕ) : ℝ) * ∑ k ∈ Finset.Ico k₀ k₁, g k ≤
      ∑ m ∈ Finset.Ico (1 + r * (r - 1)) R, delta m := by
  have hsub_Ico : Finset.Ico (1 + k₀ * (r - 1)) (1 + k₁ * (r - 1)) ⊆
      Finset.Ico (1 + r * (r - 1)) R := by
    intro m hm
    obtain ⟨hm1, hm2⟩ := Finset.mem_Ico.mp hm
    have hmul : r * (r - 1) ≤ k₀ * (r - 1) := Nat.mul_le_mul_right (r - 1) hk₀
    exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  have hle_sub : ∑ m ∈ Finset.Ico (1 + k₀ * (r - 1)) (1 + k₁ * (r - 1)), delta m ≤
      ∑ m ∈ Finset.Ico (1 + r * (r - 1)) R, delta m :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub_Ico fun m _ _ ↦ hdelta_nn m
  refine le_trans ?_ hle_sub
  refine le_trans ?_ (Finset.sum_le_sum hstep)
  clear hstep hle_sub hsub_Ico hk₁R
  induction k₁, hk₀₁ using Nat.le_induction with
  | base => simp
  | succ k hk_ge ih =>
    have hg_sub : ∀ j ∈ Finset.Ico k₀ k, 0 ≤ g j := fun j hj ↦
      hg_nn j (Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hj).1,
        lt_of_lt_of_le (Finset.mem_Ico.mp hj).2 k.le_succ⟩)
    have h1 : 1 + k₀ * (r - 1) ≤ 1 + k * (r - 1) :=
      Nat.add_le_add_left (Nat.mul_le_mul_right _ hk_ge) 1
    have h2 : 1 + k * (r - 1) ≤ 1 + (k + 1) * (r - 1) :=
      Nat.add_le_add_left (Nat.mul_le_mul_right _ k.le_succ) 1
    have hunion : Finset.Ico (1 + k₀ * (r - 1)) (1 + (k + 1) * (r - 1)) =
        Finset.Ico (1 + k₀ * (r - 1)) (1 + k * (r - 1)) ∪
          Finset.Ico (1 + k * (r - 1)) (1 + (k + 1) * (r - 1)) :=
      (Finset.Ico_union_Ico_eq_Ico h1 h2).symm
    have hdisj : Disjoint (Finset.Ico (1 + k₀ * (r - 1)) (1 + k * (r - 1)))
        (Finset.Ico (1 + k * (r - 1)) (1 + (k + 1) * (r - 1))) :=
      Finset.Ico_disjoint_Ico_consecutive _ _ _
    rw [Finset.sum_Ico_succ_top hk_ge, mul_add, hunion, Finset.sum_union hdisj]
    refine add_le_add (ih hg_sub) ?_
    have hblock : ∀ m ∈ Finset.Ico (1 + k * (r - 1)) (1 + (k + 1) * (r - 1)),
        g ((m - 1) / (r - 1)) = g k := by
      intro m hm
      obtain ⟨hm_lo, hm_hi⟩ := Finset.mem_Ico.mp hm
      congr 1
      have hdiv : m - 1 = (m - 1 - k * (r - 1)) + k * (r - 1) := by omega
      rw [hdiv, Nat.add_mul_div_right _ _ (by omega : 0 < r - 1),
        Nat.div_eq_of_lt (by ring_nf at hm_hi; omega), zero_add]
    rw [Finset.sum_congr rfl hblock, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
    have hlen : 1 + (k + 1) * (r - 1) - (1 + k * (r - 1)) = r - 1 := by ring_nf; omega
    rw [hlen]

/-- Discrete Riemann block-sum lower bounds on $\frac{|\mathcal{F}| - q^2}{q}$ when $2 \le r < q$
and $r \le k_0 \le k_1$ with $1 + k_1(r - 1) \le q^2$: both the basic $\widetilde{a}$-block sum
and the sunflower-refined $\max(\widetilde{a}, \widetilde{b}_{r / q})$-block sum lower-bound the
normalized covering excess up to $O(1 / q)$. -/
theorem excess_ge_block_sum_of_two_le_sunflower_lt {F : Type*} [Field F] [Fintype F]
    {D : ℕ} {cF : Finset F[X]} (hne : ∀ f ∈ cF, f ≠ 0) (hdeg : ∀ f ∈ cF, f.natDegree ≤ D)
    (hlt : loneliness F cF < (Fintype.card F : ℝ) ^ (-2 : ℤ))
    (hr2 : 2 ≤ maxCodimFourSunflower F D cF)
    (hr_lt : maxCodimFourSunflower F D cF < Fintype.card F)
    {k₀ k₁ : ℕ} (hk₀ : maxCodimFourSunflower F D cF ≤ k₀) (hk₀₁ : k₀ ≤ k₁)
    (hk₁_le : 1 + k₁ * (maxCodimFourSunflower F D cF - 1) ≤ Fintype.card F ^ 2) :
    let q := Fintype.card F
    let r := maxCodimFourSunflower F D cF
    (((r : ℝ) - 1) ^ 3 / (q : ℝ) ^ 3 - 1 / (q : ℝ) +
      ((r - 1 : ℕ) : ℝ) / (q : ℝ) ^ 2 *
        ∑ k ∈ Finset.Ico k₀ k₁, aTilde ((k : ℝ) / (q : ℝ)) ≤
      ((cF.card : ℝ) - (q : ℝ) ^ 2) / (q : ℝ)) ∧
    (((r : ℝ) - 1) ^ 3 / (q : ℝ) ^ 3 - 2 / (q : ℝ) +
      ((r - 1 : ℕ) : ℝ) / (q : ℝ) ^ 2 *
        ∑ k ∈ Finset.Ico k₀ k₁,
          max (aTilde ((k : ℝ) / (q : ℝ))) (bTilde ((r : ℝ) / (q : ℝ)) ((k : ℝ) / (q : ℝ))) ≤
      ((cF.card : ℝ) - (q : ℝ) ^ 2) / (q : ℝ)) := by
  have hq_pos : (0 : ℝ) < Fintype.card F := card_field_pos_real F
  have hcard_gt : Fintype.card F ^ 2 < cF.card :=
    card_gt_pow_of_covering F (by decide : 1 ≤ 2) hne hdeg hlt
  have hk₁R : 1 + k₁ * (maxCodimFourSunflower F D cF - 1) ≤ cF.card := by omega
  obtain ⟨e, mChange, hD3, _, _, _, _, hexcess, hpre, hpost⟩ :=
    excess_ge_initial_and_tail hne hdeg hlt hr_lt.le
  dsimp only at hexcess hpre hpost ⊢
  set q := Fintype.card F
  set r := maxCodimFourSunflower F D cF
  let K : Fin cF.card → Submodule F (Polynomial.degreeLT F (D + 2)) :=
    fun m ↦ circulantKernel F D 2 (e m).1
  let delta : ℕ → ℝ := fun m ↦
    if hm : m < cF.card then
      (((K ⟨m, hm⟩ : Set (Polynomial.degreeLT F (D + 2))) ∩
        ⋃ (i : Fin cF.card) (_ : i.1 < m),
          (K i : Set (Polynomial.degreeLT F (D + 2)))).ncard : ℝ) / (q : ℝ) ^ (D - 1)
    else 0
  have hdelta_nn : ∀ m, 0 ≤ delta m := fun m ↦ by dsimp [delta]; split_ifs <;> positivity
  constructor
  · have hblk := block_sum_le_tail_sum hr2 hk₀ hk₀₁ hk₁R delta hdelta_nn
      (fun k ↦ aTilde ((k : ℝ) / (q : ℝ)))
      (fun k _ ↦ aTilde_nonneg (by positivity))
      (fun m hm ↦ by
        obtain ⟨hm1, hm2⟩ := Finset.mem_Ico.mp hm
        have hmR : m < cF.card := by omega
        have hm_init : 1 + r * (r - 1) ≤ m := by
          have : r * (r - 1) ≤ k₀ * (r - 1) := Nat.mul_le_mul_right _ hk₀; omega
        simp only [delta, hmR, dite_true]
        exact (per_step_overlap_bounds_of_two_le_lt hD3 hr2 hr_lt K hpre hpost hm_init hmR).1)
    have hmul_blk := mul_le_mul_of_nonneg_left hblk (by positivity : 0 ≤ 1 / (q : ℝ) ^ 2)
    dsimp only [delta, K] at hmul_blk
    have hrew : (1 / (q : ℝ) ^ 2) * (((r - 1 : ℕ) : ℝ) *
        ∑ k ∈ Finset.Ico k₀ k₁, aTilde ((k : ℝ) / (q : ℝ))) =
        ((r - 1 : ℕ) : ℝ) / (q : ℝ) ^ 2 *
          ∑ k ∈ Finset.Ico k₀ k₁, aTilde ((k : ℝ) / (q : ℝ)) := by ring
    linarith
  · let gPos : ℕ → ℝ := fun k ↦
      max (0 : ℝ)
        (max (aTilde ((k : ℝ) / (q : ℝ))) (bTilde ((r : ℝ) / (q : ℝ)) ((k : ℝ) / (q : ℝ))) -
          1 / (q : ℝ))
    have hblk := block_sum_le_tail_sum hr2 hk₀ hk₀₁ hk₁R delta hdelta_nn gPos
      (fun _ _ ↦ le_max_left 0 _)
      (fun m hm ↦ by
        obtain ⟨hm1, hm2⟩ := Finset.mem_Ico.mp hm
        have hmR : m < cF.card := by omega
        have hm_init : 1 + r * (r - 1) ≤ m := by
          have : r * (r - 1) ≤ k₀ * (r - 1) := Nat.mul_le_mul_right _ hk₀; omega
        dsimp [gPos]
        refine max_le (hdelta_nn m) ?_
        simp only [delta, hmR, dite_true]
        exact (per_step_overlap_bounds_of_two_le_lt hD3 hr2 hr_lt K hpre hpost hm_init hmR).2)
    have hg_ge : ∑ k ∈ Finset.Ico k₀ k₁,
        (max (aTilde ((k : ℝ) / (q : ℝ))) (bTilde ((r : ℝ) / (q : ℝ)) ((k : ℝ) / (q : ℝ))) -
          1 / (q : ℝ)) ≤ ∑ k ∈ Finset.Ico k₀ k₁, gPos k :=
      Finset.sum_le_sum fun k _ ↦ le_max_right 0 _
    rw [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul] at hg_ge
    have hpen_le : ((r - 1 : ℕ) : ℝ) / (q : ℝ) ^ 2 * (((k₁ - k₀ : ℕ) : ℝ) * (1 / (q : ℝ))) ≤
        1 / (q : ℝ) := by
      have hprod_nat : (r - 1) * (k₁ - k₀) ≤ q ^ 2 := by
        have h1 : (r - 1) * (k₁ - k₀) ≤ k₁ * (r - 1) := by
          rw [mul_comm]; exact Nat.mul_le_mul_right _ (Nat.sub_le k₁ k₀)
        omega
      have hprod_r : ((r - 1 : ℕ) : ℝ) * ((k₁ - k₀ : ℕ) : ℝ) ≤ (q : ℝ) ^ 2 := by
        exact_mod_cast hprod_nat
      have hrew_p : ((r - 1 : ℕ) : ℝ) / (q : ℝ) ^ 2 * (((k₁ - k₀ : ℕ) : ℝ) * (1 / (q : ℝ))) =
          (((r - 1 : ℕ) : ℝ) * ((k₁ - k₀ : ℕ) : ℝ)) / (q : ℝ) ^ 2 * (1 / (q : ℝ)) := by ring
      rw [hrew_p]
      have hle1 : (((r - 1 : ℕ) : ℝ) * ((k₁ - k₀ : ℕ) : ℝ)) / (q : ℝ) ^ 2 ≤ 1 :=
        (div_le_one (pow_pos hq_pos 2)).mpr hprod_r
      have := mul_le_mul_of_nonneg_right hle1 (by positivity : 0 ≤ 1 / (q : ℝ))
      linarith
    have hmul_g := mul_le_mul_of_nonneg_left hg_ge
      (by positivity : 0 ≤ ((r - 1 : ℕ) : ℝ) / (q : ℝ) ^ 2)
    rw [mul_sub] at hmul_g
    have hmul_tail : ((r - 1 : ℕ) : ℝ) / (q : ℝ) ^ 2 * ∑ k ∈ Finset.Ico k₀ k₁, gPos k ≤
        (1 / (q : ℝ) ^ 2) * ∑ m ∈ Finset.Ico (1 + r * (r - 1)) cF.card, delta m := by
      have := mul_le_mul_of_nonneg_left hblk (by positivity : 0 ≤ 1 / (q : ℝ) ^ 2)
      linarith [show (1 / (q : ℝ) ^ 2) * (((r - 1 : ℕ) : ℝ) * ∑ k ∈ Finset.Ico k₀ k₁, gPos k) =
        ((r - 1 : ℕ) : ℝ) / (q : ℝ) ^ 2 * ∑ k ∈ Finset.Ico k₀ k₁, gPos k by ring]
    dsimp only [delta, K] at hmul_tail
    linarith [show 2 / (q : ℝ) = 1 / (q : ℝ) + 1 / (q : ℝ) by ring]

end FiniteFieldExcess

end Papers.arxiv_2608_18818
