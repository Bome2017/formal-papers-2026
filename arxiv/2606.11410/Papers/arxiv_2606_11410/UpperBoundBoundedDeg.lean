module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shagnik Das, Bruce Reed, Jozef Skokan, "On
   Balance, To What Degree is Burr's Conjecture True?", arXiv:2606.11410,
   https://arxiv.org/abs/2606.11410. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_11410.UpperBoundBoundedDegCenter
public import Papers.arxiv_2606_11410.UpperBoundBoundedDegNoCenter

/-!
# Upper Bound for Bounded-Degree Unbalanced Trees (Proposition 3.2)

Combined formalization of `Proposition \ref{mainlem3}` (`lines 244–245` and `lines 525–622`) in
Shagnik Das, Bruce Reed, and Jozef Skokan,
*On Balance, To What Degree is Burr's Conjecture True?* (`arXiv:2606.11410`).

## Main declarations

- `exists_copy_compl_case_light`: Case 2, Step 5A (`lines 577–607`), embedding `T` into `Gᶜ` via
  inductive finite-trajectory Hoeffding concentration on light leaf-parents in `I₁`.
- `exists_monochromatic_copy_of_no_center_bounded_deg`: Case 2 combined (`lines 550–622`),
  yielding `T ⊑ G ∨ T ⊑ Gᶜ` when `T` has no center.
- `exists_monochromatic_copy_of_bounded_deg_of_approxExtremalPartition`:
  combined conclusion `T ⊑ G ∨ T ⊑ Gᶜ` for `Proposition \ref{mainlem3}` from an approximate
  extremal partition.

## Source correspondence

- `RamseyUnbalancedTrees.tex`:
  - Proposition `\ref{mainlem3}` (`lines 244–245`, `lines 525–622`).

## Formalization Notes

See `UpperBoundBoundedDegNoCenter.lean` for prose errata on `lines 620–621`.

## Axioms

Only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

@[expose] public section

open scoped Finset

namespace Papers.arxiv_2606_11410

open SimpleGraph

/-! ### 1. Step 5A: Light Leaf-Parents via Finite-Trajectory Concentration (`lines 577–607`) -/

section BoundedDegLight

private lemma sum_exp_cand_le {n : ℕ} (Cand Good : Finset (Fin n))
    (hbad : 10 * (Cand \ Good).card ≤ Cand.card) {t : ℝ} (ht : 0 ≤ t) :
    ∑ u ∈ Cand, Real.exp (if u ∈ Good then -t else 0) ≤
      (Cand.card : ℝ) * Real.exp (-(9 / 10 : ℝ) * t + (9 / 20 : ℝ) * t ^ 2) := by
  classical
  have hexp_le : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hsplit : Cand ∩ Good ∪ Cand \ Good = Cand := by
    ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
  have hdisj : Disjoint (Cand ∩ Good) (Cand \ Good) :=
    Finset.disjoint_left.mpr fun _ h1 h2 ↦ (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
  have hcard : (Cand ∩ Good).card + (Cand \ Good).card = Cand.card := by
    rw [← Finset.card_union_of_disjoint hdisj, hsplit]
  have hsum_eq : ∑ u ∈ Cand, Real.exp (if u ∈ Good then -t else 0) =
      ((Cand ∩ Good).card : ℝ) * Real.exp (-t) + ((Cand \ Good).card : ℝ) := by
    conv_lhs => rw [← hsplit]
    rw [Finset.sum_union hdisj]
    have h1 : ∑ u ∈ Cand ∩ Good, Real.exp (if u ∈ Good then -t else 0) =
        ((Cand ∩ Good).card : ℝ) * Real.exp (-t) := by
      have hconst : ∀ u ∈ Cand ∩ Good, Real.exp (if u ∈ Good then -t else 0) = Real.exp (-t) :=
        fun u hu ↦ by simp only [(Finset.mem_inter.mp hu).2, ↓reduceIte]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    have h2 : ∑ u ∈ Cand \ Good, Real.exp (if u ∈ Good then -t else 0) =
        ((Cand \ Good).card : ℝ) := by
      have hconst : ∀ u ∈ Cand \ Good, Real.exp (if u ∈ Good then -t else 0) = 1 :=
        fun u hu ↦ by simp only [(Finset.mem_sdiff.mp hu).2, ↓reduceIte, Real.exp_zero]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [h1, h2]
  have hcard_r : ((Cand ∩ Good).card : ℝ) = (Cand.card : ℝ) - ((Cand \ Good).card : ℝ) := by
    have hnat : ((Cand ∩ Good).card : ℝ) + ((Cand \ Good).card : ℝ) = (Cand.card : ℝ) := by
      exact_mod_cast hcard
    linarith
  have hbad_r : ((Cand \ Good).card : ℝ) ≤ (1 / 10 : ℝ) * (Cand.card : ℝ) := by
    have h10 : (10 : ℝ) * ((Cand \ Good).card : ℝ) ≤ (Cand.card : ℝ) := by exact_mod_cast hbad
    linarith
  have h1d := one_tenth_add_nine_tenths_exp_neg_le ht
  have hcand_nn : (0 : ℝ) ≤ (Cand.card : ℝ) := Nat.cast_nonneg _
  calc ∑ u ∈ Cand, Real.exp (if u ∈ Good then -t else 0)
      = (Cand.card : ℝ) * Real.exp (-t) +
          ((Cand \ Good).card : ℝ) * (1 - Real.exp (-t)) := by rw [hsum_eq, hcard_r]; ring
    _ ≤ (Cand.card : ℝ) * Real.exp (-t) +
          ((1 / 10 : ℝ) * (Cand.card : ℝ)) * (1 - Real.exp (-t)) := by nlinarith
    _ = (Cand.card : ℝ) * ((1 / 10 : ℝ) + (9 / 10 : ℝ) * Real.exp (-t)) := by ring
    _ ≤ (Cand.card : ℝ) * Real.exp (-(9 / 10 : ℝ) * t + (9 / 20 : ℝ) * t ^ 2) :=
        mul_le_mul_of_nonneg_left h1d hcand_nn

/-- **Proposition 3.2, Case 2, Step 5A (`lines 577–607`)**: when light leaf-parents `P ⊆ I₁`
(with at most `t₂ / (8 log t₂)` leaves in `L₂`) carry at least `t₂ / 2` leaves of `L₂`,
inductive finite-trajectory concentration yields an embedding of `T - L₂` satisfying the Hall
criterion, hence `T ⊑ Gᶜ`. -/
theorem exists_copy_compl_case_light {W : Type*} [Finite W]
    {T : SimpleGraph W} {t₁ t₂ n : ℕ} (hT : IsUnbalancedTree T t₁ t₂)
    (ht₁ : 1 ≤ t₁) (h500 : 500 * t₁ ≤ t₂) (ht₂_big : 150000 ≤ t₂)
    {I₁ I₂ : Set W} (hBip : T.IsBipartiteWith I₁ I₂) (hcov : I₁ ∪ I₂ = Set.univ)
    (hc₁ : I₁.ncard = t₁) (hc₂ : I₂.ncard = t₂)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {C D : Finset (Fin n)} (hpart : IsApproxExtremalPartition G t₁ C D)
    (hCD_sum : C.card + D.card = 2 * t₂ - 1)
    {Δ : ℕ} (hΔ_le : Δ ≤ t₁) (hD_ge : t₂ ≤ D.card) (hC_ge : t₂ - Δ ≤ C.card)
    (hC_cross : ∀ x ∈ C, (G.neighborFinset x ∩ D).card ≤ Δ)
    (hD_cross : ∀ y ∈ D, (G.neighborFinset y ∩ C).card ≤ Δ)
    (P : Finset W) (hP : ∀ p, p ∈ P ↔ p ∈ I₁ ∧
      ((T.neighborSet p ∩ treeLeavesInPart₂ T I₂).ncard : ℝ) ≤
        (t₂ : ℝ) / (8 * Real.log (t₂ : ℝ)))
    (hlight : (t₂ : ℝ) / 2 ≤
      ∑ p ∈ P, ((T.neighborSet p ∩ treeLeavesInPart₂ T I₂).ncard : ℝ)) :
    T ⊑ Gᶜ := by
  classical
  have := Fintype.ofFinite W
  let L₂ := treeLeavesInPart₂ T I₂
  let S_full := (L₂ᶜ : Set W)
  have hI₁_sub : I₁ ⊆ S_full := fun w hw hwL ↦ Set.disjoint_left.mp hBip.disjoint hw hwL.2
  have hS_full_card : S_full.ncard ≤ 2 * t₁ - 1 :=
    ncard_compl_treeLeavesInPart₂_le hT.isTree hBip hcov hc₁ hc₂ ht₁ hT.pos_right
  have hP_ne : P.Nonempty := by
    by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
    rw [hempty, Finset.sum_empty] at hlight
    have : (150000 : ℝ) ≤ (t₂ : ℝ) := by exact_mod_cast ht₂_big
    linarith
  obtain ⟨r₀, hr₀_P⟩ := hP_ne
  have hr₀_I₁ : r₀ ∈ I₁ := (hP r₀).mp hr₀_P |>.1
  have hr₀_S : r₀ ∈ S_full := hI₁_sub hr₀_I₁
  have hS_full_tree : (T.induce S_full).IsTree :=
    IsTree.induce_compl_of_subset_leafSet hT.isTree (treeLeavesInPart₂_subset_leafSet T I₂)
      ⟨r₀, hr₀_S⟩
  obtain ⟨S, hS0, hSm, _, hSk_step⟩ := IsTree.exists_subtree_growth_chain hT.isTree
    (isTree_singleton hT.isTree r₀) hS_full_tree (Set.singleton_subset_iff.mpr hr₀_S)
  let m : ℕ := S_full.ncard - ({r₀} : Set W).ncard
  have hm_eq : m = S_full.ncard - 1 := by simp [m, Set.ncard_singleton]
  let wOf : ℕ → W := fun k ↦ if hk : k < m then (hSk_step k hk).2.choose else r₀
  let pOf : ℕ → W := fun k ↦
    if hk : k < m then (hSk_step k hk).2.choose_spec.2.2.choose else r₀
  have hw_not : ∀ k (hk : k < m), wOf k ∉ S k := fun k hk ↦ by
    dsimp only [wOf]; simp only [hk, ↓reduceDIte]; exact (hSk_step k hk).2.choose_spec.1
  have hSk_succ : ∀ k (hk : k < m), S (k + 1) = insert (wOf k) (S k) := fun k hk ↦ by
    dsimp only [wOf]; simp only [hk, ↓reduceDIte]; exact (hSk_step k hk).2.choose_spec.2.1
  have hp_mem : ∀ k (hk : k < m), pOf k ∈ S k := fun k hk ↦ by
    dsimp only [pOf]; simp only [hk, ↓reduceDIte]
    exact (hSk_step k hk).2.choose_spec.2.2.choose_spec.1.1
  have hp_adj : ∀ k (hk : k < m), T.Adj (pOf k) (wOf k) := fun k hk ↦ by
    dsimp only [wOf, pOf]; simp only [hk, ↓reduceDIte]
    exact (hSk_step k hk).2.choose_spec.2.2.choose_spec.1.2
  have hp_uniq : ∀ k (hk : k < m), ∀ q ∈ S k, T.Adj q (wOf k) → q = pOf k := fun k hk q hq hqa ↦ by
    dsimp only [wOf, pOf] at hqa ⊢; simp only [hk, ↓reduceDIte] at hqa ⊢
    exact (hSk_step k hk).2.choose_spec.2.2.choose_spec.2 q ⟨hq, hqa⟩
  have hSk_sub : ∀ k ≤ m, S k ⊆ S_full := fun k hk ↦ by
    induction hd : m - k generalizing k with
    | zero => rw [show k = m by omega, hSm]
    | succ d ih => exact (hSk_step k (by omega)).1.trans (ih (k + 1) (by omega) (by omega))
  have hn_pos : 0 < n := by
    have h1 : D.card ≤ Fintype.card (Fin n) := Finset.card_le_univ D
    rw [Fintype.card_fin] at h1; omega
  let c_def : Fin n := ⟨0, hn_pos⟩
  let M_step : ℕ := t₂ - 4 * t₁
  have hM_pos : 1 ≤ M_step := by dsimp only [M_step]; omega
  have h10Δ_le_M : 10 * Δ ≤ M_step := by dsimp only [M_step]; omega
  have h10Δ_le_C : 10 * Δ ≤ C.card := by omega
  have hC_pos : 0 < C.card := by omega
  let side : W → Finset (Fin n) := fun z ↦ if z ∈ I₁ then C else D
  let Avail : ℕ → (W → Fin n) → Finset (Fin n) := fun k f ↦
    (Gᶜ.neighborFinset (f (pOf k)) ∩ side (wOf k)) \ ((S k).toFinset.image f)
  let Cand : ℕ → (W → Fin n) → Finset (Fin n) := fun k f ↦
    if hM : M_step ≤ (Avail k f).card ∧ wOf k ∈ P then
      (Finset.exists_subset_card_eq hM.1).choose
    else if hne : (Avail k f).Nonempty then {hne.choose} else ∅
  let step𝒜 : ℕ → Finset (W → Fin n) → Finset (W → Fin n) := fun k A ↦
    if k < m then A.biUnion fun f ↦ (Cand k f).image (fun u ↦ Function.update f (wOf k) u) else A
  let 𝒜₀ : Finset (W → Fin n) := C.image (fun u ↦ Function.update (fun _ ↦ c_def) r₀ u)
  let 𝒜 : ℕ → Finset (W → Fin n) := Nat.rec 𝒜₀ step𝒜
  let GoodF : ℕ → (W → Fin n) → Prop := fun k f ↦
    (∀ x ∈ S k, f x ∈ side x) ∧ Set.InjOn f (S k) ∧
      (∀ x ∈ S k, ∀ y ∈ S k, T.Adj x y → Gᶜ.Adj (f x) (f y)) ∧ (∀ x ∉ S k, f x = c_def)
  have hAvail_ge : ∀ k (hk : k < m), ∀ f, GoodF k f → M_step ≤ (Avail k f).card := by
    intro k hk f ⟨hf_side, _, _, _⟩
    have hpS := hp_mem k hk
    have hpw := hp_adj k hk
    have hfp := hf_side (pOf k) hpS
    have hnbr_ge : t₂ - 2 * Δ ≤ (Gᶜ.neighborFinset (f (pOf k)) ∩ side (wOf k)).card := by
      by_cases hw1 : wOf k ∈ I₁
      · have hp2 : pOf k ∈ I₂ := hBip.mem_of_mem_adj hw1 hpw.symm
        have hp_not1 : pOf k ∉ I₁ := Set.disjoint_right.mp hBip.disjoint hp2
        have hfpD : f (pOf k) ∈ D := by simpa [side, hp_not1] using hfp
        have hsplit := bdeg_card_compl_inter_add G hpart.1.symm hfpD
        have hcr := hD_cross (f (pOf k)) hfpD
        simp only [side, hw1, ↓reduceIte]; omega
      · have hw2 : wOf k ∈ I₂ := (Set.eq_univ_iff_forall.mp hcov (wOf k)).resolve_left hw1
        have hp1 : pOf k ∈ I₁ := hBip.symm.mem_of_mem_adj hw2 hpw.symm
        have hfpC : f (pOf k) ∈ C := by simpa [side, hp1] using hfp
        have hsplit := bdeg_card_compl_inter_add G hpart.1 hfpC
        have hcr := hC_cross (f (pOf k)) hfpC
        simp only [side, hw1, ↓reduceIte]; omega
    have himg_le : ((S k).toFinset.image f).card ≤ 2 * t₁ - 2 := by
      have h1 : ((S k).toFinset.image f).card ≤ (S k).toFinset.card := Finset.card_image_le
      have h2 : (S k).ncard + 1 ≤ S_full.ncard := by
        have hsub1 : insert (wOf k) (S k) ⊆ S_full :=
          (hSk_succ k hk).symm ▸ hSk_sub (k + 1) hk
        have hnc := Set.ncard_le_ncard hsub1 (Set.toFinite S_full)
        rwa [Set.ncard_insert_of_notMem (hw_not k hk) (Set.toFinite _)] at hnc
      rw [← Set.ncard_eq_toFinset_card' (S k)] at h1; omega
    have hsdiff := Finset.card_sdiff_add_card_inter
      (Gᶜ.neighborFinset (f (pOf k)) ∩ side (wOf k)) ((S k).toFinset.image f)
    have hinter := Finset.card_le_card (Finset.inter_subset_right
      (s₁ := Gᶜ.neighborFinset (f (pOf k)) ∩ side (wOf k)) (s₂ := (S k).toFinset.image f))
    dsimp only [Avail, M_step]; omega
  have hCand_sub : ∀ k (hk : k < m), ∀ f, GoodF k f → Cand k f ⊆ Avail k f := by
    intro k hk f hgf
    have hAv := hAvail_ge k hk f hgf
    have hne : (Avail k f).Nonempty := Finset.card_pos.mp (by omega)
    dsimp only [Cand]; split_ifs with hM
    · exact (Finset.exists_subset_card_eq hM.1).choose_spec.1
    · exact Finset.singleton_subset_iff.mpr hne.choose_spec
  let stepSize : ℕ → ℕ := fun k ↦ if wOf k ∈ P then M_step else 1
  have hCand_card : ∀ k (hk : k < m), ∀ f, GoodF k f → (Cand k f).card = stepSize k := by
    intro k hk f hgf
    have hAv := hAvail_ge k hk f hgf
    have hne : (Avail k f).Nonempty := Finset.card_pos.mp (by omega)
    by_cases hwP : wOf k ∈ P
    · have hs : stepSize k = M_step := ite_eq_left_iff.mpr fun h ↦ absurd hwP h
      rw [hs]; dsimp only [Cand]; split_ifs with hM
      · exact (Finset.exists_subset_card_eq hM.1).choose_spec.2
      · exact False.elim (hM ⟨hAv, hwP⟩)
    · have hs : stepSize k = 1 := ite_eq_right_iff.mpr fun h ↦ absurd h hwP
      rw [hs]; dsimp only [Cand]; split_ifs with hM
      · exact False.elim (hwP hM.2)
      · exact Finset.card_singleton _
  have hGood_step : ∀ k (hk : k < m), ∀ f, GoodF k f →
      ∀ u ∈ Cand k f, GoodF (k + 1) (Function.update f (wOf k) u) := by
    intro k hk f ⟨hf_side, hf_inj, hf_adj, hf_out⟩ u hu
    have hu_av := hCand_sub k hk f ⟨hf_side, hf_inj, hf_adj, hf_out⟩ hu
    obtain ⟨hu_nbr, hu_not_img⟩ := Finset.mem_sdiff.mp hu_av
    obtain ⟨hu_adj, hu_side⟩ := Finset.mem_inter.mp hu_nbr
    have hwk := hw_not k hk
    have hsk1 := hSk_succ k hk
    have hpS := hp_mem k hk
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x hx
      rw [hsk1, Set.mem_insert_iff] at hx
      rcases hx with rfl | hxS
      · simpa using hu_side
      · have hne : x ≠ wOf k := fun h ↦ hwk (h ▸ hxS)
        rw [Function.update_of_ne hne]; exact hf_side x hxS
    · intro x hx y hy heq
      rw [hsk1, Set.mem_insert_iff] at hx hy
      rcases hx with rfl | hxS <;> rcases hy with rfl | hyS
      · rfl
      · have hne : y ≠ wOf k := fun h ↦ hwk (h ▸ hyS)
        simp only [Function.update_self, Function.update_of_ne hne] at heq
        exact False.elim (hu_not_img (Finset.mem_image.mpr ⟨y, Set.mem_toFinset.mpr hyS, heq.symm⟩))
      · have hne : x ≠ wOf k := fun h ↦ hwk (h ▸ hxS)
        simp only [Function.update_self, Function.update_of_ne hne] at heq
        exact False.elim (hu_not_img (Finset.mem_image.mpr ⟨x, Set.mem_toFinset.mpr hxS, heq⟩))
      · have hne_x : x ≠ wOf k := fun h ↦ hwk (h ▸ hxS)
        have hne_y : y ≠ wOf k := fun h ↦ hwk (h ▸ hyS)
        simp only [Function.update_of_ne hne_x, Function.update_of_ne hne_y] at heq
        exact hf_inj hxS hyS heq
    · intro x hx y hy hxy
      rw [hsk1, Set.mem_insert_iff] at hx hy
      rcases hx with rfl | hxS <;> rcases hy with rfl | hyS
      · exact False.elim (T.loopless.irrefl _ hxy)
      · have hne : y ≠ wOf k := fun h ↦ hwk (h ▸ hyS)
        have hpy : y = pOf k := hp_uniq k hk y hyS hxy.symm
        subst hpy
        simp only [Function.update_self, Function.update_of_ne hne]
        exact ((Gᶜ.mem_neighborFinset _ _).mp hu_adj).symm
      · have hne : x ≠ wOf k := fun h ↦ hwk (h ▸ hxS)
        have hpx : x = pOf k := hp_uniq k hk x hxS hxy
        subst hpx
        simp only [Function.update_self, Function.update_of_ne hne]
        exact (Gᶜ.mem_neighborFinset _ _).mp hu_adj
      · have hne_x : x ≠ wOf k := fun h ↦ hwk (h ▸ hxS)
        have hne_y : y ≠ wOf k := fun h ↦ hwk (h ▸ hyS)
        rw [Function.update_of_ne hne_x, Function.update_of_ne hne_y]
        exact hf_adj x hxS y hyS hxy
    · intro x hx
      rw [hsk1, Set.mem_insert_iff] at hx
      push Not at hx
      rw [Function.update_of_ne hx.1]
      exact hf_out x hx.2
  have h𝒜_good : ∀ k ≤ m, ∀ f ∈ 𝒜 k, GoodF k f := by
    intro k hk; induction k with
    | zero =>
      intro f hf
      change f ∈ 𝒜₀ at hf
      obtain ⟨u, huC, rfl⟩ := Finset.mem_image.mp hf
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro x hx
        have hxr : x = r₀ := by simpa [hS0] using hx
        subst hxr; simpa [side, hr₀_I₁] using huC
      · intro x hx y hy _
        have hxr : x = r₀ := by simpa [hS0] using hx
        have hyr : y = r₀ := by simpa [hS0] using hy
        exact hxr.trans hyr.symm
      · intro x hx y hy hxy
        have hxr : x = r₀ := by simpa [hS0] using hx
        have hyr : y = r₀ := by simpa [hS0] using hy
        rw [hxr, hyr] at hxy; exact False.elim (T.loopless.irrefl r₀ hxy)
      · intro x hx
        have hxr : x ≠ r₀ := fun h ↦ hx (hS0 ▸ h ▸ Set.mem_singleton r₀)
        exact Function.update_of_ne hxr _ _
    | succ k ih =>
      intro f hf
      change f ∈ step𝒜 k (𝒜 k) at hf
      have hkm : k < m := by omega
      simp only [step𝒜, hkm, ↓reduceIte, Finset.mem_biUnion, Finset.mem_image] at hf
      obtain ⟨g, hg, u, hu, rfl⟩ := hf
      exact hGood_step k hkm g (ih (by omega) g hg) u hu
  have hpair_inj : ∀ k (hk : k < m), ∀ f₁ ∈ 𝒜 k, ∀ f₂ ∈ 𝒜 k, ∀ u₁ u₂,
      Function.update f₁ (wOf k) u₁ = Function.update f₂ (wOf k) u₂ → f₁ = f₂ ∧ u₁ = u₂ := by
    intro k hk f₁ hf₁ f₂ hf₂ u₁ u₂ heq
    have hu : u₁ = u₂ := by
      have h := congrFun heq (wOf k)
      simpa only [Function.update_self] using h
    refine ⟨?_, hu⟩
    funext x
    by_cases hxw : x = wOf k
    · subst hxw
      have h1 := (h𝒜_good k hk.le f₁ hf₁).2.2.2 (wOf k) (hw_not k hk)
      have h2 := (h𝒜_good k hk.le f₂ hf₂).2.2.2 (wOf k) (hw_not k hk)
      exact h1.trans h2.symm
    · have h := congrFun heq x
      simpa only [Function.update_of_ne hxw] using h
  have hdisj_step : ∀ k (hk : k < m), Set.PairwiseDisjoint (SetLike.coe (𝒜 k))
      (fun f ↦ (Cand k f).image (fun u ↦ Function.update f (wOf k) u)) := by
    intro k hk f₁ hf₁ f₂ hf₂ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    rintro g hg₁ hg₂
    obtain ⟨u₁, _, rfl⟩ := Finset.mem_image.mp hg₁
    obtain ⟨u₂, _, heq⟩ := Finset.mem_image.mp hg₂
    exact hne ((hpair_inj k hk f₁ hf₁ f₂ hf₂ u₁ u₂ heq.symm).1)
  have hupd_inj : ∀ f : W → Fin n, ∀ w : W,
      Function.Injective (fun u : Fin n ↦ Function.update f w u) := fun f w u₁ u₂ heq ↦ by
    have h := congrFun heq w
    simpa only [Function.update_self] using h
  let B_prod : ℕ → ℝ := Nat.rec (C.card : ℝ) (fun k x ↦ (stepSize k : ℝ) * x)
  have h𝒜_card : ∀ k ≤ m, ((𝒜 k).card : ℝ) = B_prod k := by
    intro k hk; induction k with
    | zero =>
      change ((𝒜₀.card : ℝ)) = (C.card : ℝ)
      rw [Finset.card_image_of_injective C (hupd_inj _ r₀)]
    | succ k ih =>
      have hkm : k < m := by omega
      have hstep_eq : 𝒜 (k + 1) = (𝒜 k).biUnion fun f ↦
          (Cand k f).image (fun u ↦ Function.update f (wOf k) u) := by
        change step𝒜 k (𝒜 k) = _; simp only [step𝒜, hkm, ↓reduceIte]
      have hcard_nat : (𝒜 (k + 1)).card = stepSize k * (𝒜 k).card := by
        rw [hstep_eq, Finset.card_biUnion (hdisj_step k hkm)]
        calc ∑ f ∈ 𝒜 k, ((Cand k f).image (fun u ↦ Function.update f (wOf k) u)).card
            = ∑ f ∈ 𝒜 k, (Cand k f).card :=
              Finset.sum_congr rfl fun f _ ↦ Finset.card_image_of_injective _ (hupd_inj f (wOf k))
          _ = ∑ _f ∈ 𝒜 k, stepSize k := Finset.sum_congr rfl fun f hf ↦
              hCand_card k hkm f (h𝒜_good k hkm.le f hf)
          _ = stepSize k * (𝒜 k).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      change ((𝒜 (k + 1)).card : ℝ) = (stepSize k : ℝ) * B_prod k
      rw [hcard_nat]; push_cast; rw [ih hkm.le]
  have hB_pos : ∀ k ≤ m, 0 < B_prod k := fun k hk ↦ by
    induction k with
    | zero => exact Nat.cast_pos.mpr hC_pos
    | succ k ih =>
      change 0 < (stepSize k : ℝ) * B_prod k
      have hs : 0 < (stepSize k : ℝ) := by
        dsimp only [stepSize]; split_ifs <;> positivity
      exact mul_pos hs (ih (by omega))
  let ℓ : W → ℕ := fun p ↦ (T.neighborSet p ∩ L₂).ncard
  have ht₂r : (150000 : ℝ) ≤ (t₂ : ℝ) := by exact_mod_cast ht₂_big
  have ht₁r : (1 : ℝ) ≤ (t₁ : ℝ) := by exact_mod_cast ht₁
  have h500r : 500 * (t₁ : ℝ) ≤ (t₂ : ℝ) := by exact_mod_cast h500
  have hlog_pos : 0 < Real.log (t₂ : ℝ) := Real.log_pos (by linarith)
  let b : ℝ := (t₂ : ℝ) / (8 * Real.log (t₂ : ℝ))
  have hb_pos : 0 < b := by dsimp only [b]; positivity
  let L : ℝ := ∑ p ∈ P, (ℓ p : ℝ)
  have hL_ge : (t₂ : ℝ) / 2 ≤ L := hlight
  have hL_pos : 0 < L := by linarith
  let y : ℝ := (9 / 10 : ℝ) * L - (t₁ : ℝ)
  have hy_ge : (4 / 5 : ℝ) * L < y := by dsimp only [y]; linarith
  have hy_pos : 0 < y := by linarith
  let lam : ℝ := y / ((9 / 10 : ℝ) * b * L)
  have hlam_pos : 0 < lam := by dsimp only [lam]; positivity
  let factor : W → ℝ := fun p ↦
    Real.exp (-(9 / 10 : ℝ) * (lam * (ℓ p : ℝ)) + (9 / 20 : ℝ) * (lam * (ℓ p : ℝ)) ^ 2)
  let exp_prod : ℕ → ℝ :=
    Nat.rec (factor r₀) (fun k x ↦ (if wOf k ∈ P then factor (wOf k) else 1) * x)
  let score : Fin n → ℕ → (W → Fin n) → ℝ := fun v k f ↦
    ∑ p ∈ (S k).toFinset ∩ P, if f p ∈ Gᶜ.neighborFinset v ∩ C then (ℓ p : ℝ) else 0
  have hMGF : ∀ v ∈ D, ∀ k ≤ m,
      ∑ f ∈ 𝒜 k, Real.exp (-lam * score v k f) ≤ B_prod k * exp_prod k := by
    intro v hvD k hk
    let Good : Finset (Fin n) := Gᶜ.neighborFinset v ∩ C
    have hC_bad : 10 * (C \ Good).card ≤ C.card := by
      have hsub_eq : C \ Good = G.neighborFinset v ∩ C := by
        have h1 : C \ Good = C \ Gᶜ.neighborFinset v := by
          ext z; simp only [Finset.mem_sdiff, Finset.mem_inter, Good]; tauto
        rw [h1, bdeg_sdiff_compl_inter G hpart.1.symm hvD]
      rw [hsub_eq]; exact (Nat.mul_le_mul_left 10 (hD_cross v hvD)).trans h10Δ_le_C
    induction k with
    | zero =>
      have hS0_P : (S 0).toFinset ∩ P = {r₀} := by
        ext p; simp only [hS0, Set.toFinset_singleton, Finset.mem_inter, Finset.mem_singleton]
        exact ⟨And.left, fun h ↦ ⟨h, h ▸ hr₀_P⟩⟩
      have hsum_eq : ∑ f ∈ 𝒜 0, Real.exp (-lam * score v 0 f) =
          ∑ u ∈ C, Real.exp (if u ∈ Good then -(lam * (ℓ r₀ : ℝ)) else 0) := by
        change ∑ f ∈ 𝒜₀, _ = _
        rw [Finset.sum_image (fun u₁ _ u₂ _ h ↦ hupd_inj _ r₀ h)]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        dsimp only [score]; rw [hS0_P, Finset.sum_singleton, Function.update_self]
        split_ifs <;> ring
      rw [hsum_eq]
      exact sum_exp_cand_le C Good hC_bad (by positivity)
    | succ k ih =>
      have hkm : k < m := by omega
      have hstep_eq : 𝒜 (k + 1) = (𝒜 k).biUnion fun f ↦
          (Cand k f).image (fun u ↦ Function.update f (wOf k) u) := by
        change step𝒜 k (𝒜 k) = _; simp only [step𝒜, hkm, ↓reduceIte]
      rw [hstep_eq, Finset.sum_biUnion (hdisj_step k hkm)]
      have hwk := hw_not k hkm
      have hsk1 := hSk_succ k hkm
      have hscore_step : ∀ f : W → Fin n, ∀ u : Fin n,
          score v (k + 1) (Function.update f (wOf k) u) =
            score v k f +
              (if wOf k ∈ P then if u ∈ Good then (ℓ (wOf k) : ℝ) else 0 else 0) := by
        intro f u
        have hkeep : ∀ p ∈ (S k).toFinset ∩ P,
            (if Function.update f (wOf k) u p ∈ Gᶜ.neighborFinset v ∩ C then (ℓ p : ℝ) else 0) =
              (if f p ∈ Gᶜ.neighborFinset v ∩ C then (ℓ p : ℝ) else 0) := fun p hp ↦ by
          have hpS : p ∈ S k := Set.mem_toFinset.mp (Finset.mem_inter.mp hp).1
          have hne : p ≠ wOf k := fun h ↦ hwk (h ▸ hpS)
          rw [Function.update_of_ne hne]
        by_cases hwP : wOf k ∈ P
        · have hset : (S (k + 1)).toFinset ∩ P = insert (wOf k) ((S k).toFinset ∩ P) := by
            ext p; simp only [hsk1, Set.toFinset_insert, Finset.mem_inter, Finset.mem_insert]
            exact ⟨fun ⟨hp, hpP⟩ ↦ hp.elim Or.inl fun hpS ↦ Or.inr ⟨hpS, hpP⟩,
              fun h ↦ h.elim (fun h ↦ ⟨Or.inl h, h ▸ hwP⟩) fun ⟨hpS, hpP⟩ ↦ ⟨Or.inr hpS, hpP⟩⟩
          have hnot : wOf k ∉ (S k).toFinset ∩ P := fun h ↦
            hwk (Set.mem_toFinset.mp (Finset.mem_inter.mp h).1)
          dsimp only [score]; rw [hset, Finset.sum_insert hnot, Function.update_self]
          simp only [hwP, ↓reduceIte, Good]
          rw [Finset.sum_congr rfl hkeep]; ring
        · have hset : (S (k + 1)).toFinset ∩ P = (S k).toFinset ∩ P := by
            ext p; simp only [hsk1, Set.toFinset_insert, Finset.mem_inter, Finset.mem_insert]
            exact ⟨fun ⟨hp, hpP⟩ ↦ ⟨hp.resolve_left (fun h ↦ hwP (h ▸ hpP)), hpP⟩,
              fun ⟨hpS, hpP⟩ ↦ ⟨Or.inr hpS, hpP⟩⟩
          dsimp only [score]; rw [hset, Finset.sum_congr rfl hkeep]
          simp only [hwP, ↓reduceIte, add_zero]
      have heach : ∀ f ∈ 𝒜 k,
          (∑ g ∈ (Cand k f).image (fun u ↦ Function.update f (wOf k) u),
            Real.exp (-lam * score v (k + 1) g)) ≤
            ((stepSize k : ℝ) * (if wOf k ∈ P then factor (wOf k) else 1)) *
              Real.exp (-lam * score v k f) := by
        intro f hf
        have hgf := h𝒜_good k hkm.le f hf
        rw [Finset.sum_image (fun u₁ _ u₂ _ h ↦ hupd_inj f (wOf k) h)]
        by_cases hwP : wOf k ∈ P
        · have hsum_split :
              ∑ u ∈ Cand k f, Real.exp (-lam * score v (k + 1) (Function.update f (wOf k) u)) =
                Real.exp (-lam * score v k f) *
                  ∑ u ∈ Cand k f,
                    Real.exp (if u ∈ Good then -(lam * (ℓ (wOf k) : ℝ)) else 0) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun u _ ↦ ?_
            rw [hscore_step f u]; simp only [hwP, ↓reduceIte]
            rw [mul_add, ← Real.exp_add]
            congr 1; split_ifs <;> ring
          have hbad_cand : 10 * ((Cand k f) \ Good).card ≤ (Cand k f).card := by
            have hsub_C : Cand k f ⊆ C := fun u hu ↦ by
              have hu_av := hCand_sub k hkm f hgf hu
              have hu_in := (Finset.mem_sdiff.mp hu_av).1
              have hside := (Finset.mem_inter.mp hu_in).2
              simpa [side, (hP (wOf k)).mp hwP |>.1] using hside
            have hsub_bad : (Cand k f) \ Good ⊆ C \ Good :=
              Finset.sdiff_subset_sdiff hsub_C Finset.Subset.rfl
            have hsub_eq : C \ Good = G.neighborFinset v ∩ C := by
              have h1 : C \ Good = C \ Gᶜ.neighborFinset v := by
                ext z; simp only [Finset.mem_sdiff, Finset.mem_inter, Good]; tauto
              rw [h1, bdeg_sdiff_compl_inter G hpart.1.symm hvD]
            have hle_Δ : ((Cand k f) \ Good).card ≤ Δ :=
              (Finset.card_le_card hsub_bad).trans (hsub_eq ▸ hD_cross v hvD)
            have hcard_M : (Cand k f).card = M_step := by
              rw [hCand_card k hkm f hgf]; simp [stepSize, hwP]
            rw [hcard_M]; exact (Nat.mul_le_mul_left 10 hle_Δ).trans h10Δ_le_M
          have hcand_le := sum_exp_cand_le (Cand k f) Good hbad_cand
            (t := lam * (ℓ (wOf k) : ℝ)) (by positivity)
          have hcard_M : (Cand k f).card = stepSize k := hCand_card k hkm f hgf
          rw [hcard_M] at hcand_le
          rw [hsum_split]
          simp only [hwP, ↓reduceIte]
          calc Real.exp (-lam * score v k f) *
                ∑ u ∈ Cand k f, Real.exp (if u ∈ Good then -(lam * (ℓ (wOf k) : ℝ)) else 0)
              ≤ Real.exp (-lam * score v k f) * ((stepSize k : ℝ) * factor (wOf k)) :=
                mul_le_mul_of_nonneg_left hcand_le (Real.exp_pos _).le
            _ = ((stepSize k : ℝ) * factor (wOf k)) * Real.exp (-lam * score v k f) := by ring
        · have hcard_1 : (Cand k f).card = stepSize k := hCand_card k hkm f hgf
          have hsum_eq :
              ∑ u ∈ Cand k f, Real.exp (-lam * score v (k + 1) (Function.update f (wOf k) u)) =
                (stepSize k : ℝ) * Real.exp (-lam * score v k f) := by
            have hconst : ∀ u ∈ Cand k f,
                Real.exp (-lam * score v (k + 1) (Function.update f (wOf k) u)) =
                  Real.exp (-lam * score v k f) := fun u _ ↦ by
              rw [hscore_step f u]; simp only [hwP, ↓reduceIte, add_zero]
            rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, hcard_1]
          rw [hsum_eq]; simp only [hwP, ↓reduceIte, mul_one, le_refl]
      calc ∑ f ∈ 𝒜 k, ∑ g ∈ (Cand k f).image (fun u ↦ Function.update f (wOf k) u),
              Real.exp (-lam * score v (k + 1) g)
          ≤ ∑ f ∈ 𝒜 k, ((stepSize k : ℝ) * (if wOf k ∈ P then factor (wOf k) else 1)) *
              Real.exp (-lam * score v k f) := Finset.sum_le_sum heach
        _ = ((stepSize k : ℝ) * (if wOf k ∈ P then factor (wOf k) else 1)) *
              ∑ f ∈ 𝒜 k, Real.exp (-lam * score v k f) := (Finset.mul_sum _ _ _).symm
        _ ≤ ((stepSize k : ℝ) * (if wOf k ∈ P then factor (wOf k) else 1)) *
              (B_prod k * exp_prod k) := by
            refine mul_le_mul_of_nonneg_left (ih hkm.le) ?_
            have h1 : (0 : ℝ) ≤ (stepSize k : ℝ) := Nat.cast_nonneg _
            have h2 : 0 ≤ (if wOf k ∈ P then factor (wOf k) else 1) := by
              split_ifs <;> positivity
            exact mul_nonneg h1 h2
        _ = B_prod (k + 1) * exp_prod (k + 1) := by
            change _ = ((stepSize k : ℝ) * B_prod k) *
              ((if wOf k ∈ P then factor (wOf k) else 1) * exp_prod k)
            ring
  have hexp_prod_eq : ∀ k ≤ m, exp_prod k = ∏ p ∈ (S k).toFinset ∩ P, factor p := by
    intro k hk; induction k with
    | zero =>
      have hS0_P : (S 0).toFinset ∩ P = {r₀} := by
        ext p; simp only [hS0, Set.toFinset_singleton, Finset.mem_inter, Finset.mem_singleton]
        exact ⟨And.left, fun h ↦ ⟨h, h ▸ hr₀_P⟩⟩
      rw [hS0_P, Finset.prod_singleton]; rfl
    | succ k ih =>
      have hkm : k < m := by omega
      have hwk := hw_not k hkm
      have hsk1 := hSk_succ k hkm
      change (if wOf k ∈ P then factor (wOf k) else 1) * exp_prod k = _
      rw [ih hkm.le]
      by_cases hwP : wOf k ∈ P
      · have hset : (S (k + 1)).toFinset ∩ P = insert (wOf k) ((S k).toFinset ∩ P) := by
          ext p; simp only [hsk1, Set.toFinset_insert, Finset.mem_inter, Finset.mem_insert]
          exact ⟨fun ⟨hp, hpP⟩ ↦ hp.elim Or.inl fun hpS ↦ Or.inr ⟨hpS, hpP⟩,
            fun h ↦ h.elim (fun h ↦ ⟨Or.inl h, h ▸ hwP⟩) fun ⟨hpS, hpP⟩ ↦ ⟨Or.inr hpS, hpP⟩⟩
        have hnot : wOf k ∉ (S k).toFinset ∩ P := fun h ↦
          hwk (Set.mem_toFinset.mp (Finset.mem_inter.mp h).1)
        rw [hset, Finset.prod_insert hnot]
        simp only [hwP, ↓reduceIte]
      · have hset : (S (k + 1)).toFinset ∩ P = (S k).toFinset ∩ P := by
          ext p; simp only [hsk1, Set.toFinset_insert, Finset.mem_inter, Finset.mem_insert]
          exact ⟨fun ⟨hp, hpP⟩ ↦ ⟨hp.resolve_left (fun h ↦ hwP (h ▸ hpP)), hpP⟩,
            fun ⟨hpS, hpP⟩ ↦ ⟨Or.inr hpS, hpP⟩⟩
        rw [hset]; simp only [hwP, ↓reduceIte, one_mul]
  have hSm_P : (S m).toFinset ∩ P = P := by
    have hm_set : S m = S_full := hSm
    rw [hm_set]
    ext p; simp only [Finset.mem_inter, Set.mem_toFinset]
    exact ⟨And.right, fun hpP ↦ ⟨hI₁_sub ((hP p).mp hpP |>.1), hpP⟩⟩
  have hℓ_le : ∀ p ∈ P, (ℓ p : ℝ) ≤ b := fun p hp ↦ ((hP p).mp hp).2
  have hexp_m_le : exp_prod m ≤
      Real.exp (-lam * ((9 / 10 : ℝ) * L) + (9 / 20 : ℝ) * lam ^ 2 * b * L) := by
    rw [hexp_prod_eq m le_rfl, hSm_P]
    have heach : ∀ p ∈ P, factor p ≤
        Real.exp (-(9 / 10 : ℝ) * lam * (ℓ p : ℝ) + (9 / 20 : ℝ) * lam ^ 2 * b * (ℓ p : ℝ)) := by
      intro p hp
      refine Real.exp_le_exp.mpr ?_
      have hℓp := hℓ_le p hp
      have hsq : (lam * (ℓ p : ℝ)) ^ 2 ≤ lam ^ 2 * b * (ℓ p : ℝ) := by
        calc (lam * (ℓ p : ℝ)) ^ 2 = (lam ^ 2 * (ℓ p : ℝ)) * (ℓ p : ℝ) := by ring
          _ ≤ (lam ^ 2 * (ℓ p : ℝ)) * b :=
              mul_le_mul_of_nonneg_left hℓp (by positivity)
          _ = lam ^ 2 * b * (ℓ p : ℝ) := by ring
      linarith
    calc ∏ p ∈ P, factor p
        ≤ ∏ p ∈ P, Real.exp (-(9 / 10 : ℝ) * lam * (ℓ p : ℝ) +
            (9 / 20 : ℝ) * lam ^ 2 * b * (ℓ p : ℝ)) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ (Real.exp_pos _).le) heach
      _ = Real.exp (-lam * ((9 / 10 : ℝ) * L) + (9 / 20 : ℝ) * lam ^ 2 * b * L) := by
          rw [← Real.exp_sum]
          congr 1; simp only [L, Finset.sum_add_distrib, ← Finset.mul_sum]; ring
  have hquad : -lam * ((9 / 10 : ℝ) * L) + (9 / 20 : ℝ) * lam ^ 2 * b * L + lam * (t₁ : ℝ) =
      -(5 / 9 : ℝ) * y ^ 2 / (b * L) := by
    dsimp only [lam, y]; field_simp; ring
  have hexp_bound : (6 / 5 : ℝ) * Real.log (t₂ : ℝ) ≤ (5 / 9 : ℝ) * y ^ 2 / (b * L) := by
    have hb_le : b ≤ (1 / (4 * Real.log (t₂ : ℝ))) * L := by
      dsimp only [b]
      rw [div_le_iff₀ (by positivity)]
      have h8 : (1 / (4 * Real.log (t₂ : ℝ)) * L) * (8 * Real.log (t₂ : ℝ)) = 2 * L := by
        field_simp; ring
      rw [h8]; linarith only [hL_ge]
    have hdenom : b * L ≤ (1 / (4 * Real.log (t₂ : ℝ))) * L ^ 2 := by
      calc b * L ≤ ((1 / (4 * Real.log (t₂ : ℝ))) * L) * L :=
            mul_le_mul_of_nonneg_right hb_le hL_pos.le
        _ = (1 / (4 * Real.log (t₂ : ℝ))) * L ^ 2 := by ring
    have hy2 : ((4 / 5 : ℝ) * L) ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ (by positivity) hy_ge.le 2
    rw [le_div_iff₀ (by positivity)]
    calc (6 / 5 : ℝ) * Real.log (t₂ : ℝ) * (b * L)
        ≤ (6 / 5 : ℝ) * Real.log (t₂ : ℝ) * ((1 / (4 * Real.log (t₂ : ℝ))) * L ^ 2) :=
          mul_le_mul_of_nonneg_left hdenom (by positivity)
      _ = (3 / 10 : ℝ) * L ^ 2 := by field_simp; ring
      _ ≤ (5 / 9 : ℝ) * (((4 / 5 : ℝ) * L) ^ 2) := by
          have hsqL : 0 ≤ L ^ 2 := sq_nonneg L
          linarith only [hsqL]
      _ ≤ (5 / 9 : ℝ) * y ^ 2 := mul_le_mul_of_nonneg_left hy2 (by positivity)
  have ht₂_lt_exp : 2 * (t₂ : ℝ) < Real.exp ((6 / 5 : ℝ) * Real.log (t₂ : ℝ)) := by
    have hpow : (2 * (t₂ : ℝ)) ^ 5 < (Real.exp ((6 / 5 : ℝ) * Real.log (t₂ : ℝ))) ^ 5 := by
      rw [← Real.exp_nat_mul]
      have h6 : (5 : ℕ) * ((6 / 5 : ℝ) * Real.log (t₂ : ℝ)) = (6 : ℕ) * Real.log (t₂ : ℝ) := by
        push_cast; ring
      rw [h6, Real.exp_nat_mul, Real.exp_log (by linarith only [ht₂r])]
      have h1 : (2 * (t₂ : ℝ)) ^ 5 = 32 * (t₂ : ℝ) ^ 5 := by ring
      have h2 : (t₂ : ℝ) ^ 6 = (t₂ : ℝ) * (t₂ : ℝ) ^ 5 := by ring
      rw [h1, h2]
      have h32 : (32 : ℝ) < (t₂ : ℝ) := by linarith only [ht₂r]
      exact mul_lt_mul_of_pos_right h32 (by positivity)
    exact lt_of_pow_lt_pow_left₀ 5 (Real.exp_pos _).le hpow
  let Bad : Fin n → Finset (W → Fin n) := fun v ↦
    (𝒜 m).filter fun f ↦ score v m f < (t₁ : ℝ)
  have h𝒜_pos : 0 < ((𝒜 m).card : ℝ) := by rw [h𝒜_card m le_rfl]; exact hB_pos m le_rfl
  have hbad_lt : ∀ v ∈ D, ((Bad v).card : ℝ) * (2 * (t₂ : ℝ)) < ((𝒜 m).card : ℝ) := by
    intro v hvD
    have hmarkov : ((Bad v).card : ℝ) * Real.exp (-lam * (t₁ : ℝ)) ≤
        ∑ f ∈ 𝒜 m, Real.exp (-lam * score v m f) := by
      calc ((Bad v).card : ℝ) * Real.exp (-lam * (t₁ : ℝ))
          = ∑ _f ∈ Bad v, Real.exp (-lam * (t₁ : ℝ)) := by simp
        _ ≤ ∑ f ∈ Bad v, Real.exp (-lam * score v m f) := by
            refine Finset.sum_le_sum fun f hf ↦ Real.exp_le_exp.mpr ?_
            have hlt : score v m f < (t₁ : ℝ) := (Finset.mem_filter.mp hf).2
            nlinarith only [hlt, hlam_pos]
        _ ≤ ∑ f ∈ 𝒜 m, Real.exp (-lam * score v m f) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              fun _ _ _ ↦ (Real.exp_pos _).le
    have hmgf_v := (hmarkov.trans (hMGF v hvD m le_rfl)).trans
      (mul_le_mul_of_nonneg_left hexp_m_le (hB_pos m le_rfl).le)
    rw [← h𝒜_card m le_rfl] at hmgf_v
    have hbad_r : ((Bad v).card : ℝ) ≤
        ((𝒜 m).card : ℝ) * Real.exp (-(6 / 5 : ℝ) * Real.log (t₂ : ℝ)) := by
      have h2 : ((Bad v).card : ℝ) = (((Bad v).card : ℝ) * Real.exp (-lam * (t₁ : ℝ))) *
          Real.exp (lam * (t₁ : ℝ)) := by
        rw [mul_assoc, ← Real.exp_add]
        have hzero : -lam * (t₁ : ℝ) + lam * (t₁ : ℝ) = 0 := by ring
        rw [hzero, Real.exp_zero, mul_one]
      have h1 : ((Bad v).card : ℝ) ≤ ((𝒜 m).card : ℝ) *
          Real.exp (-lam * ((9 / 10 : ℝ) * L) + (9 / 20 : ℝ) * lam ^ 2 * b * L +
            lam * (t₁ : ℝ)) := by
        rw [h2]
        calc (((Bad v).card : ℝ) * Real.exp (-lam * (t₁ : ℝ))) * Real.exp (lam * (t₁ : ℝ))
            ≤ (((𝒜 m).card : ℝ) * Real.exp (-lam * ((9 / 10 : ℝ) * L) +
                (9 / 20 : ℝ) * lam ^ 2 * b * L)) * Real.exp (lam * (t₁ : ℝ)) :=
              mul_le_mul_of_nonneg_right hmgf_v (Real.exp_pos _).le
          _ = ((𝒜 m).card : ℝ) * Real.exp (-lam * ((9 / 10 : ℝ) * L) +
                (9 / 20 : ℝ) * lam ^ 2 * b * L + lam * (t₁ : ℝ)) := by
              rw [mul_assoc, ← Real.exp_add]
      have hexp_le : -lam * ((9 / 10 : ℝ) * L) + (9 / 20 : ℝ) * lam ^ 2 * b * L +
          lam * (t₁ : ℝ) ≤ -(6 / 5 : ℝ) * Real.log (t₂ : ℝ) := by
        have hsub_eq : -lam * ((9 / 10 : ℝ) * L) + (9 / 20 : ℝ) * lam ^ 2 * b * L +
            lam * (t₁ : ℝ) = -((5 / 9 : ℝ) * y ^ 2 / (b * L)) := by
          rw [hquad]; ring
        linarith only [hsub_eq, hexp_bound]
      exact h1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) (by positivity))
    calc ((Bad v).card : ℝ) * (2 * (t₂ : ℝ))
        < (((𝒜 m).card : ℝ) * Real.exp (-(6 / 5 : ℝ) * Real.log (t₂ : ℝ))) *
            Real.exp ((6 / 5 : ℝ) * Real.log (t₂ : ℝ)) :=
          mul_lt_mul_of_nonneg_of_pos' hbad_r ht₂_lt_exp (by positivity)
            (mul_pos h𝒜_pos (Real.exp_pos _))
      _ = ((𝒜 m).card : ℝ) := by
          rw [mul_assoc, ← Real.exp_add]
          have hzero : -(6 / 5 : ℝ) * Real.log (t₂ : ℝ) +
              (6 / 5 : ℝ) * Real.log (t₂ : ℝ) = 0 := by ring
          rw [hzero, Real.exp_zero, mul_one]
  have hD_ne : D.Nonempty := Finset.card_pos.mp (by omega)
  have hunion_lt : (D.biUnion Bad).card < (𝒜 m).card := by
    have hmul_lt : ((D.biUnion Bad).card : ℝ) * (2 * (t₂ : ℝ)) <
        ((𝒜 m).card : ℝ) * (2 * (t₂ : ℝ)) := by
      have hcard_le : (D.biUnion Bad).card ≤ ∑ v ∈ D, (Bad v).card := Finset.card_biUnion_le
      have hcard_r : ((D.biUnion Bad).card : ℝ) ≤ ∑ v ∈ D, ((Bad v).card : ℝ) := by
        exact_mod_cast hcard_le
      have hsum_lt : ∑ v ∈ D, ((Bad v).card : ℝ) * (2 * (t₂ : ℝ)) <
          ∑ _v ∈ D, ((𝒜 m).card : ℝ) :=
        Finset.sum_lt_sum_of_nonempty hD_ne fun v hv ↦ hbad_lt v hv
      have hD_lt : (D.card : ℝ) ≤ 2 * (t₂ : ℝ) := by
        have h1 : D.card ≤ 2 * t₂ := by omega
        exact_mod_cast h1
      calc ((D.biUnion Bad).card : ℝ) * (2 * (t₂ : ℝ))
          ≤ (∑ v ∈ D, ((Bad v).card : ℝ)) * (2 * (t₂ : ℝ)) :=
            mul_le_mul_of_nonneg_right hcard_r (by positivity)
        _ = ∑ v ∈ D, ((Bad v).card : ℝ) * (2 * (t₂ : ℝ)) := Finset.sum_mul _ _ _
        _ < ∑ _v ∈ D, ((𝒜 m).card : ℝ) := hsum_lt
        _ = (D.card : ℝ) * ((𝒜 m).card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (2 * (t₂ : ℝ)) * ((𝒜 m).card : ℝ) :=
            mul_le_mul_of_nonneg_right hD_lt (by positivity)
        _ = ((𝒜 m).card : ℝ) * (2 * (t₂ : ℝ)) := by ring
    exact_mod_cast lt_of_mul_lt_mul_right hmul_lt (by positivity)
  obtain ⟨f, hf_𝒜, hf_not_bad⟩ := Finset.not_subset.mp fun hsub : 𝒜 m ⊆ D.biUnion Bad ↦ by
    have := Finset.card_le_card hsub; omega
  have hf_good := h𝒜_good m le_rfl f hf_𝒜
  have hxS : ∀ z : S_full, z.1 ∈ S m := fun z ↦ by
    have hm_set : S m = S_full := hSm
    rw [hm_set]; exact z.2
  let φ : (T.induce S_full).Copy Gᶜ :=
    ⟨⟨fun x ↦ f x.1, fun {x y} hxy ↦ hf_good.2.2.1 x.1 (hxS x) y.1 (hxS y) hxy⟩,
      fun x y heq ↦ Subtype.ext (hf_good.2.1 (hxS x) (hxS y) heq)⟩
  have hφ₁ : ∀ x : S_full, x.1 ∈ I₁ → φ x ∈ C := fun x hx₁ ↦ by
    have hside := hf_good.1 x.1 (hxS x)
    change f x.1 ∈ C
    simpa [side, hx₁] using hside
  refine exists_copy_compl_of_hall_leaf_parents hBip hcov hc₂ G hpart.1 hpart.2.1 hD_ge hC_cross
    φ hφ₁ fun v hvD ↦ ?_
  let Pv : Finset W := P.filter fun p ↦ f p ∈ Gᶜ.neighborFinset v ∩ C
  refine ⟨Pv, fun p hp ↦ ?_, ?_⟩
  · obtain ⟨hpP, hp_nbr⟩ := Finset.mem_filter.mp hp
    have hpI₁ : p ∈ I₁ := ((hP p).mp hpP).1
    exact ⟨hpI₁, hI₁_sub hpI₁, hp_nbr⟩
  · have hf_ge : (t₁ : ℝ) ≤ score v m f := by
      by_contra hlt; push Not at hlt
      exact hf_not_bad (Finset.mem_biUnion.mpr ⟨v, hvD, Finset.mem_filter.mpr ⟨hf_𝒜, hlt⟩⟩)
    have hscore_eq : score v m f = ∑ p ∈ Pv, (ℓ p : ℝ) := by
      dsimp only [score, Pv]; rw [hSm_P, Finset.sum_filter]
    rw [hscore_eq] at hf_ge
    have hnat : t₁ ≤ ∑ p ∈ Pv, ℓ p := by exact_mod_cast hf_ge
    exact hΔ_le.trans hnat

end BoundedDegLight

/-! ### 2. Case 2 Combined: `T` Has No Center (`lines 550–622`) -/

section BoundedDegNoCenterCombined

private lemma neighborFinset_compl_add_self {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] [DecidableRel Gᶜ.Adj] {A : Finset (Fin n)} {x : Fin n} (hx : x ∈ A) :
    (G.neighborFinset x ∩ A).card + (Gᶜ.neighborFinset x ∩ A).card + 1 = A.card := by
  have hdisj : Disjoint (G.neighborFinset x ∩ A) (Gᶜ.neighborFinset x ∩ A) :=
    Finset.disjoint_left.mpr fun z h1 h2 ↦
      ((Gᶜ.mem_neighborFinset x z).mp (Finset.mem_inter.mp h2).1).2
        ((G.mem_neighborFinset x z).mp (Finset.mem_inter.mp h1).1)
  have hunion : (G.neighborFinset x ∩ A) ∪ (Gᶜ.neighborFinset x ∩ A) = A.erase x := by
    ext z; simp only [Finset.mem_union, Finset.mem_inter, mem_neighborFinset, compl_adj,
      Finset.mem_erase]
    constructor
    · rintro (⟨hG, hz⟩ | ⟨⟨hne, _⟩, hz⟩)
      exacts [⟨hG.ne.symm, hz⟩, ⟨hne.symm, hz⟩]
    · rintro ⟨hne, hz⟩
      by_cases hG : G.Adj x z
      exacts [Or.inl ⟨hG, hz⟩, Or.inr ⟨⟨hne.symm, hG⟩, hz⟩]
  rw [← Finset.card_union_of_disjoint hdisj, hunion]
  exact Finset.card_erase_add_one hx

private lemma sum_neighborSet_bridgeReachSet_inter {W : Type*} [Finite W] {T : SimpleGraph W}
    (hT : T.IsTree) (s : W) [Fintype ↑(T.neighborSet s)] (A : Set W) :
    ∑ y ∈ (T.neighborSet s).toFinset, (T.bridgeReachSet y s ∩ A).ncard = (A \ {s}).ncard := by
  classical
  have := Fintype.ofFinite W
  let f : W → Finset W := fun y ↦ (T.bridgeReachSet y s ∩ A).toFinset
  have hdisj : Set.PairwiseDisjoint ((T.neighborSet s).toFinset : Set W) f :=
    fun y₁ hy₁ y₂ hy₂ hne ↦ by
      dsimp only [Function.onFun, f]; rw [Set.disjoint_toFinset]
      exact (hT.pairwise_disjoint_bridgeReachSet_neighborSet s
        (i := ⟨y₁, Set.mem_toFinset.mp hy₁⟩) (j := ⟨y₂, Set.mem_toFinset.mp hy₂⟩)
        (fun h ↦ hne (Subtype.mk.inj h))).mono Set.inter_subset_left Set.inter_subset_left
  have hbi : (T.neighborSet s).toFinset.biUnion f = (A \ {s}).toFinset := by
    ext v; simp only [Finset.mem_biUnion, Set.mem_toFinset, mem_neighborSet,
      Set.mem_inter_iff, Set.mem_sdiff, Set.mem_singleton_iff, f]
    constructor
    · rintro ⟨y, hy, hvy, hvA⟩
      exact ⟨hvA, fun hvs ↦ (hT.isBridge_of_adj hy).notMem_bridgeReachSet_swap (hvs ▸ hvy)⟩
    · rintro ⟨hvA, hvs⟩
      have hvc : v ∈ ({s}ᶜ : Set W) := hvs
      rw [← hT.biUnion_bridgeReachSet_neighborSet s] at hvc
      simp only [Set.mem_iUnion, mem_neighborSet] at hvc
      obtain ⟨y, hy, hvy⟩ := hvc
      exact ⟨y, hy, hvy, hvA⟩
  rw [Set.ncard_eq_toFinset_card' (A \ {s}), ← hbi, Finset.card_biUnion hdisj]
  exact Finset.sum_congr rfl fun y _ ↦ Set.ncard_eq_toFinset_card' (T.bridgeReachSet y s ∩ A)

private lemma antitone_subset_sum_le_prefix {m q : ℕ} (hqm : q ≤ m) (f : Fin m → ℕ)
    (hf : Antitone f) {S : Finset (Fin m)} (hSq : S.card ≤ q) :
    ∑ i ∈ S, f i ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ i.1 < q), f i := by
  let P : Finset (Fin m) := Finset.univ.filter (fun i : Fin m ↦ i.1 < q)
  change ∑ i ∈ S, f i ≤ ∑ i ∈ P, f i
  have hPcard : P.card = q := by
    have hbij : P.card = (Finset.range q).card :=
      Finset.card_bij (fun i _ ↦ i.1)
        (fun i hi ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
        (fun _ _ _ _ h ↦ Fin.ext h)
        (fun x hx ↦ ⟨⟨x, (Finset.mem_range.mp hx).trans_le hqm⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hx⟩, rfl⟩)
    rwa [Finset.card_range] at hbij
  have hS_split : ∑ i ∈ S, f i = ∑ i ∈ S ∩ P, f i + ∑ i ∈ S \ P, f i := by
    rw [← Finset.sum_union (Finset.disjoint_left.mpr fun _ h1 h2 ↦
      (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2)]
    congr 1; ext i; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
  have hP_split : ∑ i ∈ P, f i = ∑ i ∈ S ∩ P, f i + ∑ i ∈ P \ S, f i := by
    rw [← Finset.sum_union (Finset.disjoint_left.mpr fun _ h1 h2 ↦
      (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).1)]
    congr 1; ext i; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
  have hcard_le : (S \ P).card ≤ (P \ S).card := by
    have h1 := Finset.card_sdiff_add_card_inter S P
    have h2 := Finset.card_sdiff_add_card_inter P S
    rw [Finset.inter_comm P S] at h2; omega
  by_cases hSP : (S \ P).card = 0
  · rw [Finset.card_eq_zero.mp hSP, Finset.sum_empty] at hS_split; omega
  · have hPS_pos : 0 < (P \ S).card := by omega
    have hmul : (P \ S).card * ∑ j ∈ S \ P, f j ≤ (S \ P).card * ∑ i ∈ P \ S, f i := by
      calc (P \ S).card * ∑ j ∈ S \ P, f j
          = ∑ _i ∈ P \ S, ∑ j ∈ S \ P, f j := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ i ∈ P \ S, ∑ _j ∈ S \ P, f i := Finset.sum_le_sum fun i hi ↦
            Finset.sum_le_sum fun j hj ↦ by
              have hiq : i.1 < q := (Finset.mem_filter.mp (Finset.sdiff_subset hi)).2
              have hjq : q ≤ j.1 := by
                by_contra hlt; push Not at hlt
                exact (Finset.mem_sdiff.mp hj).2
                  (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
              exact hf (Fin.le_def.mpr (hiq.le.trans hjq))
        _ = ∑ i ∈ P \ S, (S \ P).card * f i := Finset.sum_congr rfl fun i _ ↦ by
            rw [Finset.sum_const, smul_eq_mul]
        _ = (S \ P).card * ∑ i ∈ P \ S, f i := (Finset.mul_sum (P \ S) f _).symm
    have hle_sum : ∑ j ∈ S \ P, f j ≤ ∑ i ∈ P \ S, f i := by
      have h1 : (P \ S).card * ∑ j ∈ S \ P, f j ≤ (P \ S).card * ∑ i ∈ P \ S, f i :=
        hmul.trans (Nat.mul_le_mul_right _ hcard_le)
      exact Nat.le_of_mul_le_mul_left h1 hPS_pos
    omega

/-- **Proposition 3.2, Case 2 (`lines 550–622`)**: when `T` is a `(t₁, t₂)`-tree (`1 ≤ t₁`,
`500 * t₁ ≤ t₂`) with no center, `n = 2 * t₂ - 1`, and `(C, D)` is an approximate extremal
partition for `G` with `C.card ≤ D.card`, `T ⊑ G ∨ T ⊑ Gᶜ`. -/
theorem exists_monochromatic_copy_of_no_center_bounded_deg {W : Type*} [Finite W]
    {T : SimpleGraph W} {t₁ t₂ n : ℕ} (hT : IsUnbalancedTree T t₁ t₂)
    (ht₁ : 1 ≤ t₁) (h500 : 500 * t₁ ≤ t₂)
    {I₁ I₂ : Set W} (hBip : T.IsBipartiteWith I₁ I₂) (hcov : I₁ ∪ I₂ = Set.univ)
    (hc₁ : I₁.ncard = t₁) (hc₂ : I₂.ncard = t₂)
    (hno_center : ∀ c : W, ¬ IsTreeCenter T I₂ t₂ c)
    (hn : n = 2 * t₂ - 1) (G : SimpleGraph (Fin n))
    {C D : Finset (Fin n)} (hpart : IsApproxExtremalPartition G t₁ C D)
    (hCD_le : C.card ≤ D.card) :
    T ⊑ G ∨ T ⊑ Gᶜ := by
  classical
  have := Fintype.ofFinite W
  obtain ⟨hsum, hD_ge, hC_ge_base, _, hD_part⟩ := bdeg_part_degrees hpart hCD_le ht₁ h500 hn
  have hC_ne : C.Nonempty := Finset.card_pos.mp (by omega)
  have hD_ne : D.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨x₀, hx₀, hx₀_max⟩ := Finset.exists_max_image C
    (fun x ↦ (G.neighborFinset x ∩ D).card) hC_ne
  obtain ⟨y₀, hy₀, hy₀_max⟩ := Finset.exists_max_image D
    (fun y ↦ (G.neighborFinset y ∩ C).card) hD_ne
  let Δ : ℕ := max (G.neighborFinset x₀ ∩ D).card (G.neighborFinset y₀ ∩ C).card
  have hC_cross : ∀ x ∈ C, (G.neighborFinset x ∩ D).card ≤ Δ := fun x hx ↦
    (hx₀_max x hx).trans (le_max_left _ _)
  have hD_cross : ∀ y ∈ D, (G.neighborFinset y ∩ C).card ≤ Δ := fun y hy ↦
    (hy₀_max y hy).trans (le_max_right _ _)
  have hΔ_le : Δ ≤ t₁ := by
    rw [isApproxExtremalPartition_iff] at hpart
    exact max_le (hpart.2.2.1 x₀ hx₀).2.1 (hpart.2.2.2 y₀ hy₀).2.1
  have hex_v : (∃ v ∈ C, Δ ≤ (G.neighborFinset v ∩ D).card) ∨
      (∃ v ∈ D, Δ ≤ (G.neighborFinset v ∩ C).card) := by
    rcases le_total (G.neighborFinset x₀ ∩ D).card (G.neighborFinset y₀ ∩ C).card with h | h
    · exact Or.inr ⟨y₀, hy₀, by simp [Δ, h]⟩
    · exact Or.inl ⟨x₀, hx₀, by simp [Δ, h]⟩
  by_cases hD_big : t₂ + Δ ≤ D.card
  · refine Or.inr ?_
    obtain ⟨φ, _, _⟩ := exists_copy_into_bipartite (G := Gᶜ) hBip hT.isTree hcov hpart.1 hC_ne
      (fun x hx ↦ by
        have h1 := bdeg_card_compl_inter_add G hpart.1 hx
        have h2 := hC_cross x hx
        rw [hc₂]; omega)
      (fun y hy ↦ by
        have h1 := (hD_part y hy).1
        rw [hc₁]; omega)
    exact ⟨φ⟩
  · push Not at hD_big
    have hC_ge : t₂ - Δ ≤ C.card := by omega
    have hΔ_pos : 1 ≤ Δ := by
      by_contra h0; have hΔ0 : Δ = 0 := by omega
      omega
    have hC_red : ∀ x ∈ C, t₂ - 2 * Δ ≤ (Gᶜ.neighborFinset x ∩ D).card := fun x hx ↦ by
      have h1 := bdeg_card_compl_inter_add G hpart.1 hx
      have h2 := hC_cross x hx; omega
    have hD_red : ∀ y ∈ D, t₂ - 2 * Δ ≤ (Gᶜ.neighborFinset y ∩ C).card := fun y hy ↦ by
      have h1 := bdeg_card_compl_inter_add G hpart.1.symm hy
      have h2 := hD_cross y hy; omega
    obtain ⟨s, hs_diff⟩ := hT.exists_centroid_component_le_half
    let q : ℕ := (Δ + 149) / 150
    let nbr : Finset W := (T.neighborSet s).toFinset
    let 𝒞_ns : Finset W := nbr.filter fun y ↦ 2 ≤ (T.bridgeReachSet y s).ncard
    let 𝒮_s : Finset W := nbr.filter fun y ↦ ¬ 2 ≤ (T.bridgeReachSet y s).ncard
    have h𝒞_ns_card : 𝒞_ns.card ≤ t₁ :=
      nonsingleton_bridge_card_le hT.isTree hBip hc₁ s fun y hy ↦ by
        have h1 := Finset.mem_filter.mp hy
        exact ⟨Set.mem_toFinset.mp h1.1, h1.2⟩
    have hns_I₂ : (3 * t₂ + 3) / 4 ≤ ∑ y ∈ 𝒞_ns, (T.bridgeReachSet y s ∩ I₂).ncard := by
      have hsplit : ∑ y ∈ 𝒞_ns, (T.bridgeReachSet y s ∩ I₂).ncard +
          ∑ y ∈ 𝒮_s, (T.bridgeReachSet y s ∩ I₂).ncard = (I₂ \ {s}).ncard := by
        rw [← sum_neighborSet_bridgeReachSet_inter hT.isTree s I₂]
        exact Finset.sum_filter_add_sum_filter_not nbr
          (fun y ↦ 2 ≤ (T.bridgeReachSet y s).ncard)
          (fun y ↦ (T.bridgeReachSet y s ∩ I₂).ncard)
      have h𝒮_one : ∀ y ∈ 𝒮_s, (T.bridgeReachSet y s).ncard = 1 := fun y hy ↦ by
        have h1 := (Finset.mem_filter.mp hy).2
        have h2 := (Set.ncard_pos (Set.toFinite _)).mpr ⟨y, T.self_mem_bridgeReachSet y s⟩
        omega
      have h𝒮_sing : ∀ y ∈ 𝒮_s, T.bridgeReachSet y s = {y} := fun y hy ↦ by
        obtain ⟨x, hx⟩ := Set.ncard_eq_one.mp (h𝒮_one y hy)
        exact (Set.mem_singleton_iff.mp (hx ▸ T.self_mem_bridgeReachSet y s)) ▸ hx
      have h𝒮_leaf : ∀ y ∈ 𝒮_s, y ∈ I₂ →
          y ∈ T.neighborSet s ∩ treeLeavesInPart₂ T I₂ := fun y hy hy₂ ↦ by
        have hsy : T.Adj s y := Set.mem_toFinset.mp (Finset.mem_filter.mp hy).1
        refine ⟨hsy, ⟨s, hsy.symm, fun z hyz ↦ ?_⟩, hy₂⟩
        by_contra hzs
        have hzmem : z ∈ T.bridgeReachSet y s := by
          rw [mem_bridgeReachSet]; refine Adj.reachable (deleteEdges_adj.mpr ⟨hyz, fun heq ↦ ?_⟩)
          rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp heq) with ⟨_, h1⟩ | ⟨_, h2⟩
          exacts [hzs h1, hyz.ne h2.symm]
        rw [h𝒮_sing y hy, Set.mem_singleton_iff] at hzmem
        exact hyz.ne hzmem.symm
      have h𝒮_sum_le : ∑ y ∈ 𝒮_s, (T.bridgeReachSet y s ∩ I₂).ncard ≤
          (T.neighborSet s ∩ treeLeavesInPart₂ T I₂).ncard := by
        let L_s := (T.neighborSet s ∩ treeLeavesInPart₂ T I₂).toFinset
        have hzero : ∑ y ∈ 𝒮_s.filter (· ∉ L_s), (T.bridgeReachSet y s ∩ I₂).ncard = 0 :=
          Finset.sum_eq_zero fun y hy ↦ by
            obtain ⟨hy𝒮, hynot⟩ := Finset.mem_filter.mp hy
            have hy_not2 : y ∉ I₂ := fun hy₂ ↦ hynot (Set.mem_toFinset.mpr (h𝒮_leaf y hy𝒮 hy₂))
            have hemp : T.bridgeReachSet y s ∩ I₂ = ∅ := by
              rw [h𝒮_sing y hy𝒮]
              exact Set.eq_empty_iff_forall_notMem.mpr fun z ⟨hz, hz₂⟩ ↦ hy_not2 (hz ▸ hz₂)
            rw [hemp, Set.ncard_empty]
        have hsplitL := (Finset.sum_filter_add_sum_filter_not 𝒮_s (· ∈ L_s)
          fun y ↦ (T.bridgeReachSet y s ∩ I₂).ncard).symm
        rw [hzero, add_zero] at hsplitL
        have hle1 : ∀ y ∈ 𝒮_s, (T.bridgeReachSet y s ∩ I₂).ncard ≤ 1 := fun y hy ↦
          (Set.ncard_le_ncard Set.inter_subset_left (Set.toFinite _)).trans (h𝒮_one y hy).le
        calc ∑ y ∈ 𝒮_s, (T.bridgeReachSet y s ∩ I₂).ncard
            = ∑ y ∈ 𝒮_s.filter (· ∈ L_s), (T.bridgeReachSet y s ∩ I₂).ncard := hsplitL
          _ ≤ ∑ _y ∈ 𝒮_s.filter (· ∈ L_s), 1 :=
              Finset.sum_le_sum fun y hy ↦ hle1 y (Finset.mem_filter.mp hy).1
          _ = (𝒮_s.filter (· ∈ L_s)).card := by simp
          _ ≤ L_s.card := Finset.card_le_card
              ((Finset.filter_subset_filter _ (Finset.subset_univ _)).trans
                (by rw [Finset.filter_mem_eq_inter, Finset.univ_inter]))
          _ = (T.neighborSet s ∩ treeLeavesInPart₂ T I₂).ncard :=
              (Set.ncard_eq_toFinset_card' _).symm
      by_cases hs₂ : s ∈ I₂
      · have h𝒮_zero : ∑ y ∈ 𝒮_s, (T.bridgeReachSet y s ∩ I₂).ncard = 0 :=
          Finset.sum_eq_zero fun y hy ↦ by
            have hsy : T.Adj s y := Set.mem_toFinset.mp (Finset.mem_filter.mp hy).1
            have hy_not2 : y ∉ I₂ := Set.disjoint_left.mp hBip.disjoint
              (hBip.symm.mem_of_mem_adj hs₂ hsy)
            have hemp : T.bridgeReachSet y s ∩ I₂ = ∅ := by
              rw [h𝒮_sing y hy]
              exact Set.eq_empty_iff_forall_notMem.mpr fun z ⟨hz, hz₂⟩ ↦ hy_not2 (hz ▸ hz₂)
            rw [hemp, Set.ncard_empty]
        have hsdiff := bdeg_ncard_sdiff_singleton hs₂; rw [hc₂] at hsdiff
        omega
      · rw [Set.sdiff_singleton_eq_self hs₂, hc₂] at hsplit
        have hno_s : ((T.neighborSet s ∩ treeLeavesInPart₂ T I₂).ncard : ℝ) ≤ (t₂ : ℝ) / 4 := by
          have := hno_center s; rw [isTreeCenter_iff] at this; exact le_of_not_gt this
        have hL_nat : (T.neighborSet s ∩ treeLeavesInPart₂ T I₂).ncard ≤ t₂ / 4 := by
          have h4 : 4 * ((T.neighborSet s ∩ treeLeavesInPart₂ T I₂).ncard : ℝ) ≤ (t₂ : ℝ) := by
            linarith
          have h4n : 4 * (T.neighborSet s ∩ treeLeavesInPart₂ T I₂).ncard ≤ t₂ := by
            exact_mod_cast h4
          omega
        omega
    let 𝒞_pos : Finset W := 𝒞_ns.filter fun y ↦
      (T.bridgeReachSet y s ∩ I₁).ncard ≤ (T.bridgeReachSet y s ∩ I₂).ncard
    have h𝒞_pos_sum : 300 * t₁ ≤ ∑ y ∈ 𝒞_pos,
        ((T.bridgeReachSet y s ∩ I₂).ncard - (T.bridgeReachSet y s ∩ I₁).ncard) := by
      have hI₁_tot : ∑ y ∈ 𝒞_ns, (T.bridgeReachSet y s ∩ I₁).ncard ≤ t₁ := by
        have hle1 : ∑ y ∈ 𝒞_ns, (T.bridgeReachSet y s ∩ I₁).ncard ≤
            ∑ y ∈ nbr, (T.bridgeReachSet y s ∩ I₁).ncard :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
        rw [sum_neighborSet_bridgeReachSet_inter hT.isTree s I₁] at hle1
        exact hle1.trans ((Set.ncard_le_ncard Set.sdiff_subset (Set.toFinite I₁)).trans hc₁.le)
      have hsplit2 := (Finset.sum_filter_add_sum_filter_not 𝒞_ns
        (fun y ↦ (T.bridgeReachSet y s ∩ I₁).ncard ≤ (T.bridgeReachSet y s ∩ I₂).ncard)
        (fun y ↦ (T.bridgeReachSet y s ∩ I₂).ncard)).symm
      have hsplit1 := (Finset.sum_filter_add_sum_filter_not 𝒞_ns
        (fun y ↦ (T.bridgeReachSet y s ∩ I₁).ncard ≤ (T.bridgeReachSet y s ∩ I₂).ncard)
        (fun y ↦ (T.bridgeReachSet y s ∩ I₁).ncard)).symm
      have hpos_eq : ∑ y ∈ 𝒞_pos,
            ((T.bridgeReachSet y s ∩ I₂).ncard - (T.bridgeReachSet y s ∩ I₁).ncard) +
          ∑ y ∈ 𝒞_pos, (T.bridgeReachSet y s ∩ I₁).ncard =
          ∑ y ∈ 𝒞_pos, (T.bridgeReachSet y s ∩ I₂).ncard := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun y hy ↦ by
          have := (Finset.mem_filter.mp hy).2; omega
      have hneg_le : ∑ y ∈ 𝒞_ns.filter (fun y ↦
            ¬ (T.bridgeReachSet y s ∩ I₁).ncard ≤ (T.bridgeReachSet y s ∩ I₂).ncard),
            (T.bridgeReachSet y s ∩ I₂).ncard ≤
          ∑ y ∈ 𝒞_ns.filter (fun y ↦
            ¬ (T.bridgeReachSet y s ∩ I₁).ncard ≤ (T.bridgeReachSet y s ∩ I₂).ncard),
            (T.bridgeReachSet y s ∩ I₁).ncard :=
        Finset.sum_le_sum fun y hy ↦ by have := (Finset.mem_filter.mp hy).2; omega
      change _ = ∑ y ∈ 𝒞_pos, (T.bridgeReachSet y s ∩ I₂).ncard + _ at hsplit2
      change _ = ∑ y ∈ 𝒞_pos, (T.bridgeReachSet y s ∩ I₁).ncard + _ at hsplit1
      omega
    by_cases huC : ∃ u ∈ C, q ≤ (Gᶜ.neighborFinset u ∩ C).card
    · obtain ⟨u, huC, hu_red⟩ := huC
      exact Or.inr (exists_copy_compl_of_red_same_side hT ht₁ h500 hBip hcov hc₁ hc₂ hno_center
        G hpart.1 hΔ_le hC_red hD_red huC hu_red s hs_diff 𝒞_pos
        (fun y hy ↦ Set.mem_toFinset.mp (Finset.filter_subset _ _ (Finset.filter_subset _ _ hy)))
        ((Finset.card_le_card (Finset.filter_subset _ _)).trans h𝒞_ns_card)
        (fun y hy ↦ (Finset.mem_filter.mp hy).2) h𝒞_pos_sum)
    · by_cases huD : ∃ u ∈ D, q ≤ (Gᶜ.neighborFinset u ∩ D).card
      · obtain ⟨u, huD, hu_red⟩ := huD
        exact Or.inr (exists_copy_compl_of_red_same_side hT ht₁ h500 hBip hcov hc₁ hc₂ hno_center
          G hpart.1.symm hΔ_le hD_red hC_red huD hu_red s hs_diff 𝒞_pos
          (fun y hy ↦ Set.mem_toFinset.mp (Finset.filter_subset _ _ (Finset.filter_subset _ _ hy)))
          ((Finset.card_le_card (Finset.filter_subset _ _)).trans h𝒞_ns_card)
          (fun y hy ↦ (Finset.mem_filter.mp hy).2) h𝒞_pos_sum)
      · push Not at huC huD
        have hGC_deg : ∀ x ∈ C, t₂ - Δ - q ≤ (G.neighborFinset x ∩ C).card := fun x hx ↦ by
          have h1 := neighborFinset_compl_add_self G hx
          have h2 := huC x hx; omega
        have hGD_deg : ∀ y ∈ D, t₂ - Δ - q ≤ (G.neighborFinset y ∩ D).card := fun y hy ↦ by
          have h1 := neighborFinset_compl_add_self G hy
          have h2 := huD y hy; omega
        let sizeOf : W → ℕ := fun y ↦ (T.bridgeReachSet y s).ncard
        let m_n : ℕ := nbr.card
        obtain ⟨σ_n, hσ_n⟩ := bdeg_exists_antitone_fin_equiv
          (fun i : Fin m_n ↦ sizeOf ((Finset.equivFin nbr).symm i).1)
        let e_n : Fin m_n ≃ nbr := σ_n.trans (Finset.equivFin nbr).symm
        let q_n : ℕ := min Δ m_n
        let 𝒞_top : Finset W :=
          (Finset.univ.filter fun i : Fin m_n ↦ i.1 < q_n).image (fun i ↦ (e_n i).1)
        have h𝒞_top_sub : ∀ y ∈ 𝒞_top, T.Adj s y := fun y hy ↦ by
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
          exact Set.mem_toFinset.mp (e_n i).2
        have h𝒞_top_card : 𝒞_top.card ≤ Δ := by
          refine Finset.card_image_le.trans ?_
          have hbij : (Finset.univ.filter fun i : Fin m_n ↦ i.1 < q_n).card ≤
              (Finset.range Δ).card := by
            refine Finset.card_le_card_of_injOn (fun i ↦ i.1)
              (fun i hi ↦ Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_filter.mp hi).2
                (min_le_left Δ m_n)))
              (fun _ _ _ _ h ↦ Fin.ext h)
          rwa [Finset.card_range] at hbij
        by_cases htop_ge : t₁ + Δ + q ≤ ∑ y ∈ 𝒞_top, sizeOf y
        · rcases hex_v with ⟨v, hvC, hv_cross⟩ | ⟨v, hvD, hv_cross⟩
          · exact Or.inl (exists_copy_of_blue_large_union hT ht₁ h500 hBip hcov hc₁ hc₂
              hno_center G hpart.1 hΔ_le hGC_deg hGD_deg hvC hv_cross s hs_diff
              𝒞_top h𝒞_top_sub h𝒞_top_card htop_ge)
          · exact Or.inl (exists_copy_of_blue_large_union hT ht₁ h500 hBip hcov hc₁ hc₂
              hno_center G hpart.1.symm hΔ_le hGD_deg hGC_deg hvD hv_cross s hs_diff
              𝒞_top h𝒞_top_sub h𝒞_top_card htop_ge)
        · push Not at htop_ge
          have hsum_top_ub : ∀ 𝒮 : Finset W, (∀ y ∈ 𝒮, T.Adj s y) → 𝒮.card ≤ Δ →
              ∑ y ∈ 𝒮, sizeOf y < t₁ + Δ + q := by
            intro 𝒮 h𝒮_adj h𝒮_card
            have h𝒮_sub : 𝒮 ⊆ nbr := fun y hy ↦ Set.mem_toFinset.mpr (h𝒮_adj y hy)
            by_cases hmΔ : m_n ≤ Δ
            · have hq_eq : q_n = m_n := min_eq_right hmΔ
              have h𝒞_eq : 𝒞_top = nbr := by
                ext y; simp only [𝒞_top, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
                  true_and, hq_eq]
                exact ⟨fun ⟨i, _, hi⟩ ↦ hi ▸ (e_n i).2,
                  fun hy ↦ ⟨e_n.symm ⟨y, hy⟩, (e_n.symm ⟨y, hy⟩).2, by simp⟩⟩
              have h1 := Finset.sum_le_sum_of_subset (f := sizeOf) h𝒮_sub
              rw [← h𝒞_eq] at h1; exact lt_of_le_of_lt h1 htop_ge
            · have hqm : Δ ≤ m_n := by omega
              have hq_eq : q_n = Δ := min_eq_left hqm
              let 𝒮' : Finset (Fin m_n) := 𝒮.attach.image fun y ↦ e_n.symm ⟨y.1, h𝒮_sub y.2⟩
              have h𝒮'_card : 𝒮'.card ≤ Δ := by
                refine Finset.card_image_le.trans ?_
                rw [Finset.card_attach]; exact h𝒮_card
              have h𝒮_eq : ∑ y ∈ 𝒮, sizeOf y = ∑ i ∈ 𝒮', sizeOf (e_n i).1 := by
                rw [← Finset.sum_attach 𝒮 sizeOf]
                symm
                rw [Finset.sum_image (f := fun i ↦ sizeOf (e_n i).1)]
                · exact Finset.sum_congr rfl fun y _ ↦ by simp
                · intro a _ b _ h
                  exact Subtype.ext (congrArg (Subtype.val : nbr → W) (e_n.symm.injective h))
              have h𝒞_eq : ∑ y ∈ 𝒞_top, sizeOf y =
                  ∑ i ∈ Finset.univ.filter (fun i : Fin m_n ↦ i.1 < Δ), sizeOf (e_n i).1 := by
                dsimp only [𝒞_top]; simp only [hq_eq]
                exact Finset.sum_image fun a _ b _ h ↦ e_n.injective (Subtype.ext h)
              have hpre := antitone_subset_sum_le_prefix hqm (fun i : Fin m_n ↦ sizeOf (e_n i).1)
                hσ_n h𝒮'_card
              omega
          have hs_all_ge : (3 * t₂ + 3) / 4 ≤ ∑ y ∈ 𝒞_ns, sizeOf y :=
            hns_I₂.trans (Finset.sum_le_sum fun y _ ↦
              Set.ncard_le_ncard Set.inter_subset_left (Set.toFinite _))
          have hq_le_t₁ : q ≤ t₁ := by dsimp only [q]; omega
          have hΔ_lt_cns : Δ < 𝒞_ns.card := by
            by_contra hle; push Not at hle
            have h1 := hsum_top_ub 𝒞_ns
              (fun y hy ↦ Set.mem_toFinset.mp (Finset.filter_subset _ _ hy)) hle
            omega
          let c_ns : ℕ := 𝒞_ns.card
          obtain ⟨σ_ns, hσ_ns⟩ := bdeg_exists_antitone_fin_equiv
            (fun i : Fin c_ns ↦ sizeOf ((Finset.equivFin 𝒞_ns).symm i).1)
          let e_ns : Fin c_ns ≃ 𝒞_ns := σ_ns.trans (Finset.equivFin 𝒞_ns).symm
          let 𝒞_ns_top : Finset W :=
            (Finset.univ.filter fun i : Fin c_ns ↦ i.1 < Δ).image (fun i ↦ (e_ns i).1)
          have h𝒞_ns_top_sub : ∀ y ∈ 𝒞_ns_top, T.Adj s y := fun y hy ↦ by
            obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
            exact Set.mem_toFinset.mp (Finset.filter_subset _ _ (e_ns i).2)
          have h𝒞_ns_top_card : 𝒞_ns_top.card ≤ Δ := by
            refine Finset.card_image_le.trans ?_
            have hbij : (Finset.univ.filter fun i : Fin c_ns ↦ i.1 < Δ).card ≤
                (Finset.range Δ).card := by
              refine Finset.card_le_card_of_injOn (fun i ↦ i.1)
                (fun i hi ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
                (fun _ _ _ _ h ↦ Fin.ext h)
            rwa [Finset.card_range] at hbij
          have htop_ub : ∑ y ∈ 𝒞_ns_top, sizeOf y ≤ t₁ + Δ + q - 1 := by
            have h1 := hsum_top_ub 𝒞_ns_top h𝒞_ns_top_sub h𝒞_ns_top_card
            omega
          have hsum_top_eq : ∑ y ∈ 𝒞_ns_top, sizeOf y =
              ∑ i ∈ Finset.univ.filter (fun i : Fin c_ns ↦ i.1 < Δ), sizeOf (e_ns i).1 := by
            dsimp only [𝒞_ns_top]
            exact Finset.sum_image fun a _ b _ h ↦ e_ns.injective (Subtype.ext h)
          have htot_eq : ∑ i : Fin c_ns, sizeOf (e_ns i).1 = ∑ y ∈ 𝒞_ns, sizeOf y :=
            (Equiv.sum_comp e_ns (fun y : 𝒞_ns ↦ sizeOf y.1)).trans
              (Finset.sum_coe_sort 𝒞_ns sizeOf)
          have hmul := antitone_prefix_sum_mul_ge hΔ_lt_cns.le
            (fun i : Fin c_ns ↦ sizeOf (e_ns i).1) hσ_ns
          rw [← hsum_top_eq, htot_eq] at hmul
          have ht₁_ge_300 : 300 ≤ t₁ := t₁_ge_300_of_prefix_bound ht₁ hΔ_pos h𝒞_ns_card hΔ_le
            h500 hs_all_ge htop_ub hmul
          have ht₂_big : 150000 ≤ t₂ := by omega
          have hsmall : ∀ 𝒮 : Finset W, (∀ y ∈ 𝒮, T.Adj s y) → 𝒮.card ≤ Δ →
              ∑ y ∈ 𝒮, (T.bridgeReachSet y s).ncard < 3 * t₁ := fun 𝒮 h𝒮₁ h𝒮₂ ↦ by
            have h1 := hsum_top_ub 𝒮 h𝒮₁ h𝒮₂
            dsimp only [sizeOf] at h1; omega
          let P : Finset W := I₁.toFinset.filter fun p ↦
            ((T.neighborSet p ∩ treeLeavesInPart₂ T I₂).ncard : ℝ) ≤
              (t₂ : ℝ) / (8 * Real.log (t₂ : ℝ))
          have hP_iff : ∀ p, p ∈ P ↔ p ∈ I₁ ∧
              ((T.neighborSet p ∩ treeLeavesInPart₂ T I₂).ncard : ℝ) ≤
                (t₂ : ℝ) / (8 * Real.log (t₂ : ℝ)) := fun p ↦ by
            simp only [P, Finset.mem_filter, Set.mem_toFinset]
          by_cases hlight : (t₂ : ℝ) / 2 ≤
              ∑ p ∈ P, ((T.neighborSet p ∩ treeLeavesInPart₂ T I₂).ncard : ℝ)
          · exact Or.inr (exists_copy_compl_case_light hT ht₁ h500 ht₂_big hBip hcov hc₁ hc₂ G
              hpart hsum hΔ_le hD_ge hC_ge hC_cross hD_cross P hP_iff hlight)
          · push Not at hlight
            exact Or.inr (exists_copy_compl_case_heavy hT ht₁ h500 ht₂_big hBip hcov hc₁ hc₂
              hno_center G hpart hΔ_le hD_ge hC_ge hC_cross hD_cross s hs_diff hsmall P hP_iff
              hlight)

end BoundedDegNoCenterCombined

/-! ### 3. Proposition 3.2 Combined (`lines 244–245`, `lines 525–622`) -/

section BoundedDegMain

/-- **Proposition 3.2 (`Proposition \ref{mainlem3}`, lines 244–245 and lines 525–622)**:
for `1 ≤ t₁`, `500 * t₁ ≤ t₂`, `n = 2 * t₂ - 1`, `Δ(T) ≤ t₂ - t₁`, `Gᶜ.maxDegree < t₂` whenever
`T` has a center, and an approximate extremal partition `(C, D)` for `G`, every `(t₁, t₂)`-tree `T`
embeds into `G` or `Gᶜ`. -/
theorem exists_monochromatic_copy_of_bounded_deg_of_approxExtremalPartition
    {W : Type*} [Fintype W] {T : SimpleGraph W} {t₁ t₂ n : ℕ}
    (hT : IsUnbalancedTree T t₁ t₂) (ht₁ : 1 ≤ t₁) (h500 : 500 * t₁ ≤ t₂)
    {I₁ I₂ : Set W} (hBip : T.IsBipartiteWith I₁ I₂) (hcov : I₁ ∪ I₂ = Set.univ)
    (hc₁ : I₁.ncard = t₁) (hc₂ : I₂.ncard = t₂) (hn : n = 2 * t₂ - 1)
    (hmaxT : ∀ [DecidableRel T.Adj], T.maxDegree ≤ t₂ - t₁)
    (G : SimpleGraph (Fin n))
    (hmax : (∃ c : W, IsTreeCenter T I₂ t₂ c) → ∀ [DecidableRel Gᶜ.Adj], Gᶜ.maxDegree < t₂)
    {C D : Finset (Fin n)} (hpart : IsApproxExtremalPartition G t₁ C D) :
    T ⊑ G ∨ T ⊑ Gᶜ := by
  by_cases hex_c : ∃ c : W, IsTreeCenter T I₂ t₂ c
  · obtain ⟨c, hc_center⟩ := hex_c
    have hmax' : ∀ [DecidableRel Gᶜ.Adj], Gᶜ.maxDegree < t₂ := fun {_} ↦ hmax ⟨c, hc_center⟩
    rcases le_total C.card D.card with hCD | hDC
    · exact exists_monochromatic_copy_of_center_bounded_deg hT ht₁ h500 hBip hcov hc₁ hc₂
        hc_center hn hmaxT G hmax' hpart hCD
    · exact exists_monochromatic_copy_of_center_bounded_deg hT ht₁ h500 hBip hcov hc₁ hc₂
        hc_center hn hmaxT G hmax' hpart.symm hDC
  · push Not at hex_c
    rcases le_total C.card D.card with hCD | hDC
    · exact exists_monochromatic_copy_of_no_center_bounded_deg hT ht₁ h500 hBip hcov hc₁ hc₂
        hex_c hn G hpart hCD
    · exact exists_monochromatic_copy_of_no_center_bounded_deg hT ht₁ h500 hBip hcov hc₁ hc₂
        hex_c hn G hpart.symm hDC

end BoundedDegMain

end Papers.arxiv_2606_11410
