module

/- Source paper attribution (adapted work):
   Adapted from: Rafał Filipów, Adam Kwela, and Paolo Leonetti,
   "Sets of Ramsey-limit points and IP-limit points", arXiv:2601.12187 (v1),
   https://arxiv.org/abs/2601.12187 (DOI: https://doi.org/10.1090/proc/17799).
   Copyright (c) 2026 Rafał Filipów, Adam Kwela, and Paolo Leonetti. Licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode); provided without warranties
   (Section 5). Modifications: AI-generated Lean 4 formalization adapted from the source
   preprint; no endorsement by the original authors is implied.
-/

public import Papers.arxiv_2601_12187.AnalyticSouslin
public import Papers.arxiv_2601_12187.Hindman
public import Papers.arxiv_2601_12187.Ramsey
public import Papers.arxiv_2601_12187.SparseEncoding

import Mathlib.Data.Finset.Sort
import Papers.arxiv_2601_12187.RamseyMain

/-!
# Sets of IP-Limit Points and Joint Characterization of Limit-Point Families

This module completes the descriptive set-theoretic characterization of sets of `FS`-limit points
(`IP`-limit points) and Hindman-ideal limit points in Polish spaces, and combines it with the
Ramsey-limit point characterization to establish the joint five-way identity with analytic sets
under standard Lean axioms:

1. **Prefix-chain sum sets and one-step refinement**: defines
   `Papers.arxiv_2601_12187.hindmanChainSet` (`A_s`) over the very sparse set
   `Papers.arxiv_2601_12187.fourPowSet` of powers of `4`, characterizes membership via
   `Papers.arxiv_2601_12187.fourPowSupport` in
   `Papers.arxiv_2601_12187.mem_hindmanChainSet_iff`, proves antitonicity and disjointness under
   one-element prefix extensions, and establishes the one-step chain refinement lemma
   `Papers.arxiv_2601_12187.exists_sdiff_finiteSums_subset_hindmanChainSet_succ`.
2. **Characterization of IP-limit and Hindman-limit point sets in Polish spaces**: shows that in
   any Polish space `X` (without requiring uncountability of `X`) every nonempty analytic subset
   `C ⊆ X` is simultaneously realized as `finiteSumsFun.limitPoints y` and
   `hindmanIdeal.limitPoints y` for a single sequence `y : ℕ → X`. Consequently,
   `finiteSumsFun.limitPointsFamily X = hindmanIdeal.limitPointsFamily X` coincides with the class
   of analytic subsets of `X`.
3. **Combined five-way limit-point family equality**: combines the finite-sums and Ramsey results
   to obtain simultaneous sequence realizations and the equality chain equating
   `finiteSumsFun.limitPointsFamily X`, `hindmanIdeal.limitPointsFamily X`,
   `ramseyPairsFun.limitPointsFamily X`, and `ramseyIdeal.limitPointsFamily X` with the class of
   analytic subsets of `X`.
4. **Concrete realization on `ℝ`**: verifies that `0 : ℝ` is an accumulation point of `Set.univ`
   and realizes the dense, non-closed subset `Set.range ((↑) : ℚ → ℝ)` simultaneously as
   `finiteSumsFun.limitPoints y` and `hindmanIdeal.limitPoints y` for a sequence `y : ℕ → ℝ`,
   witnessing both non-closedness of `finiteSumsFun.limitPoints y` and
   `finiteSumsFun.limitPoints y ≠ finiteSumsFun.clusterPoints y` on `ℝ`.

## Main declarations

- `Papers.arxiv_2601_12187.hindmanChainSet`,
  `Papers.arxiv_2601_12187.mem_hindmanChainSet_iff`,
  `Papers.arxiv_2601_12187.hindmanChainSet_subset_finiteSums`,
  `Papers.arxiv_2601_12187.hindmanChainSet_anti_prefix`,
  `Papers.arxiv_2601_12187.disjoint_hindmanChainSet_append_singleton`,
  `Papers.arxiv_2601_12187.exists_sdiff_finiteSums_subset_hindmanChainSet_succ`
- `Papers.arxiv_2601_12187.exists_hindmanLimitPoints_eq_of_analyticSet`,
  `Papers.arxiv_2601_12187.finiteSumsFun_limitPointsFamily_eq_analyticSet`,
  `Papers.arxiv_2601_12187.hindmanIdeal_limitPointsFamily_eq_analyticSet`,
  `Papers.arxiv_2601_12187.hindmanLimitPointsFamily_eq_hindmanIdeal_and_analyticSet`
- `Papers.arxiv_2601_12187.exists_hindman_and_ramsey_limitPoints_eq_of_analyticSet`,
  `Papers.arxiv_2601_12187.limitPointsFamily_finiteSums_hindman_ramsey_eq_analyticSet`
- `Papers.arxiv_2601_12187.exists_real_hindmanLimitPoints_eq_ratCast_range`

## Source correspondence

- : `Papers.arxiv_2601_12187.hindmanChainSet`,
  `Papers.arxiv_2601_12187.mem_hindmanChainSet_iff`,
  `Papers.arxiv_2601_12187.hindmanChainSet_subset_finiteSums`,
  `Papers.arxiv_2601_12187.hindmanChainSet_anti_prefix`,
  `Papers.arxiv_2601_12187.disjoint_hindmanChainSet_append_singleton`,
  `Papers.arxiv_2601_12187.exists_sdiff_finiteSums_subset_hindmanChainSet_succ`
- , , :
  `Papers.arxiv_2601_12187.exists_hindmanLimitPoints_eq_of_analyticSet`,
  `Papers.arxiv_2601_12187.finiteSumsFun_limitPointsFamily_eq_analyticSet`,
  `Papers.arxiv_2601_12187.hindmanIdeal_limitPointsFamily_eq_analyticSet`,
  `Papers.arxiv_2601_12187.hindmanLimitPointsFamily_eq_hindmanIdeal_and_analyticSet`
-  (joint main goal and five-way limit-point family equality):
  `Papers.arxiv_2601_12187.exists_hindman_and_ramsey_limitPoints_eq_of_analyticSet`,
  `Papers.arxiv_2601_12187.limitPointsFamily_finiteSums_hindman_ramsey_eq_analyticSet`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2601_12187

open Topology

/-! ### Prefix-chain sum sets and one-step refinement -/

/-- Set `A_s` of nonempty finite sums `∑ i : Fin (m + 1), (k i : ℕ)` of strictly increasing tuples
`k 0 < ⋯ < k m` in `fourPowSet` forming a prefix chain `s <+: f (k 0) <+: ⋯ <+: f (k m)` with
respect to a bijection `f : fourPowSet ≃ List ℕ`. -/
def hindmanChainSet (f : fourPowSet ≃ List ℕ) (s : List ℕ) : Set ℕ :=
  {a : ℕ | ∃ (m : ℕ) (k : Fin (m + 1) → fourPowSet),
    StrictMono k ∧ s <+: f (k 0) ∧ (∀ i : Fin m, f (k i.castSucc) <+: f (k i.succ)) ∧
      ∑ i : Fin (m + 1), (k i : ℕ) = a}

theorem hindmanChainSet_def (f : fourPowSet ≃ List ℕ) (s : List ℕ) :
    hindmanChainSet f s =
      {a : ℕ | ∃ (m : ℕ) (k : Fin (m + 1) → fourPowSet),
        StrictMono k ∧ s <+: f (k 0) ∧ (∀ i : Fin m, f (k i.castSucc) <+: f (k i.succ)) ∧
          ∑ i : Fin (m + 1), (k i : ℕ) = a} := by rfl

private lemma fin_chain_prefix_of_le {m : ℕ} {f : fourPowSet ≃ List ℕ}
    {k : Fin (m + 1) → fourPowSet} (hstep : ∀ i : Fin m, f (k i.castSucc) <+: f (k i.succ))
    {i j : Fin (m + 1)} (hij : i ≤ j) : f (k i) <+: f (k j) := by
  obtain ⟨p, hp⟩ := i
  obtain ⟨q, hq⟩ := j
  change p ≤ q at hij
  induction q with
  | zero =>
    obtain rfl : p = 0 := Nat.le_zero.mp hij
    exact List.prefix_rfl
  | succ q ih =>
    rcases Nat.le_succ_iff.mp hij with hle | rfl
    · let j' : Fin m := ⟨q, Nat.lt_of_succ_lt_succ hq⟩
      exact (ih (Nat.lt_of_succ_lt hq) hle).trans (hstep j')
    · exact List.prefix_rfl

/-- Characterization of `hindmanChainSet f s` in terms of `fourPowSupport`: `a` belongs to
`hindmanChainSet f s` iff `a ∈ fourPowSet.finiteSums`, `s` is a prefix of `f u` for every `u`
in `fourPowSupport a`, and `f` preserves `<+:` along the natural order on `fourPowSupport a`. -/
@[simp, grind =]
theorem mem_hindmanChainSet_iff {f : fourPowSet ≃ List ℕ} {s : List ℕ} {a : ℕ} :
    a ∈ hindmanChainSet f s ↔
      a ∈ fourPowSet.finiteSums ∧
        (∀ u : fourPowSet, u.1 ∈ fourPowSupport a → s <+: f u) ∧
        (∀ u v : fourPowSet, u.1 ∈ fourPowSupport a → v.1 ∈ fourPowSupport a →
          u.1 ≤ v.1 → f u <+: f v) := by
  rw [hindmanChainSet_def]
  refine ⟨?_, ?_⟩
  · rintro ⟨m, k, hk_strict, hs0, hstep, hsum⟩
    let g : Fin (m + 1) → ℕ := fun i ↦ (k i : ℕ)
    have hg_inj : Function.Injective g := Subtype.val_injective.comp hk_strict.injective
    let α : Finset ℕ := Finset.univ.image g
    have hα_ne : α.Nonempty := Finset.univ_nonempty.image g
    have hα_sub : (α : Set ℕ) ⊆ fourPowSet := by
      rintro x hx
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
      exact (k i).2
    have hα_sum : ∑ x ∈ α, x = a := by
      rw [Finset.sum_image (fun _ _ _ _ h ↦ hg_inj h)]
      exact hsum
    have haFS : a ∈ fourPowSet.finiteSums :=
      Set.mem_finiteSums_iff.mpr ⟨α, hα_sub, hα_ne, hα_sum⟩
    have hα_eq : α = fourPowSupport a := eq_fourPowSupport_of_sum_eq hα_ne hα_sub hα_sum
    have hmem_idx : ∀ u : fourPowSet, u.1 ∈ fourPowSupport a → ∃ i : Fin (m + 1), k i = u := by
      intro u hu
      rw [← hα_eq] at hu
      obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hu
      exact ⟨i, Subtype.ext hi⟩
    refine ⟨haFS, fun u hu ↦ ?_, fun u v hu hv huv ↦ ?_⟩
    · obtain ⟨i, rfl⟩ := hmem_idx u hu
      exact hs0.trans (fin_chain_prefix_of_le hstep (Fin.zero_le i))
    · obtain ⟨i, rfl⟩ := hmem_idx u hu
      obtain ⟨j, rfl⟩ := hmem_idx v hv
      have hij : i ≤ j := hk_strict.le_iff_le.mp huv
      exact fin_chain_prefix_of_le hstep hij
  · rintro ⟨haFS, hs_pre, huv_pre⟩
    obtain ⟨hne, hsub, hsum⟩ := fourPowSupport_spec haFS
    let liftEmb : {x : ℕ // x ∈ fourPowSupport a} ↪ fourPowSet :=
      ⟨fun x ↦ ⟨x.1, hsub x.2⟩, fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)⟩
    let β : Finset fourPowSet := (fourPowSupport a).attach.map liftEmb
    have hmem_β : ∀ u : fourPowSet, u ∈ β ↔ u.1 ∈ fourPowSupport a := by
      intro u
      simp only [β, liftEmb, Finset.mem_map, Finset.mem_attach, true_and, Subtype.exists]
      exact ⟨fun ⟨x, hx, heq⟩ ↦ by subst heq; exact hx, fun hu ↦ ⟨u.1, hu, rfl⟩⟩
    have himg_β : β.image (fun u : fourPowSet ↦ (u : ℕ)) = fourPowSupport a := by
      ext x
      simp only [Finset.mem_image, hmem_β]
      exact ⟨fun ⟨u, hu, heq⟩ ↦ heq ▸ hu, fun hx ↦ ⟨⟨x, hsub hx⟩, hx, rfl⟩⟩
    obtain ⟨x₀, hx₀⟩ := hne
    have hβ_ne : β.Nonempty := ⟨⟨x₀, hsub hx₀⟩, (hmem_β _).mpr hx₀⟩
    have hβ_pos : 0 < β.card := Finset.card_pos.mpr hβ_ne
    let m : ℕ := β.card - 1
    have hcard : β.card = m + 1 := (Nat.sub_add_cancel hβ_pos).symm
    let emb := β.orderEmbOfFin hcard
    let k : Fin (m + 1) → fourPowSet := emb
    have hk_mem : ∀ i : Fin (m + 1), (k i).1 ∈ fourPowSupport a := fun i ↦
      (hmem_β (k i)).mp (Finset.orderEmbOfFin_mem β hcard i)
    have himg_k : Finset.univ.image k = β := by
      ext u
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      change u ∈ Set.range emb ↔ u ∈ (β : Set fourPowSet)
      rw [Finset.range_orderEmbOfFin]
    refine ⟨m, k, emb.strictMono, hs_pre (k 0) (hk_mem 0), fun i ↦ ?_, ?_⟩
    · exact huv_pre (k i.castSucc) (k i.succ) (hk_mem i.castSucc) (hk_mem i.succ)
        (emb.monotone (Fin.castSucc_le_succ i))
    · calc
        ∑ i : Fin (m + 1), (k i : ℕ)
            = ∑ u ∈ Finset.univ.image k, (u : ℕ) :=
          (Finset.sum_image (fun _ _ _ _ h ↦ emb.injective h)).symm
        _ = ∑ u ∈ β, (u : ℕ) := by rw [himg_k]
        _ = ∑ x ∈ β.image (fun u : fourPowSet ↦ (u : ℕ)), x :=
          (Finset.sum_image (f := fun x : ℕ ↦ x) (fun _ _ _ _ h ↦ Subtype.val_injective h)).symm
        _ = ∑ x ∈ fourPowSupport a, x := by rw [himg_β]
        _ = a := hsum

/-- Every `hindmanChainSet f s` is contained in `fourPowSet.finiteSums`. -/
lemma hindmanChainSet_subset_finiteSums (f : fourPowSet ≃ List ℕ) (s : List ℕ) :
    hindmanChainSet f s ⊆ fourPowSet.finiteSums :=
  fun _ ha ↦ (mem_hindmanChainSet_iff.mp ha).1

/-- `hindmanChainSet f` is antitone with respect to the list prefix order `<+:`. -/
lemma hindmanChainSet_anti_prefix {f : fourPowSet ≃ List ℕ} {s t : List ℕ} (hst : s <+: t) :
    hindmanChainSet f t ⊆ hindmanChainSet f s := by
  intro a ha
  obtain ⟨haFS, ht, hchain⟩ := mem_hindmanChainSet_iff.mp ha
  exact mem_hindmanChainSet_iff.mpr ⟨haFS, fun u hu ↦ hst.trans (ht u hu), hchain⟩

/-- Appending distinct elements `n ≠ k` to `s` yields disjoint chain sum sets. -/
lemma disjoint_hindmanChainSet_append_singleton {f : fourPowSet ≃ List ℕ} {s : List ℕ}
    {n k : ℕ} (hnk : n ≠ k) :
    Disjoint (hindmanChainSet f (s ++ [n])) (hindmanChainSet f (s ++ [k])) := by
  refine Set.disjoint_left.mpr fun a han hak ↦ ?_
  obtain ⟨haFS, hn_pre, -⟩ := mem_hindmanChainSet_iff.mp han
  obtain ⟨-, hk_pre, -⟩ := mem_hindmanChainSet_iff.mp hak
  obtain ⟨⟨x, hx⟩, hsub, -⟩ := fourPowSupport_spec haFS
  let u : fourPowSet := ⟨x, hsub hx⟩
  obtain ⟨r₁, hr₁⟩ := hn_pre u hx
  obtain ⟨r₂, hr₂⟩ := hk_pre u hx
  have heq : s ++ (n :: r₁) = s ++ (k :: r₂) := by
    simpa [List.append_assoc] using hr₁.trans hr₂.symm
  exact hnk (List.cons.inj (List.append_cancel_left heq)).1

private lemma fourPowSupport_sum_eq_biUnion {D : Set ℕ}
    (hFS : D.finiteSums ⊆ fourPowSet.finiteSums)
    {α : Finset ℕ} (hα_ne : α.Nonempty) (hα_sub : (α : Set ℕ) ⊆ D) :
    fourPowSupport (∑ a ∈ α, a) = α.biUnion fourPowSupport := by
  classical
  have hdisj_pair : ∀ ⦃a b : ℕ⦄, a ∈ D → b ∈ D → a ≠ b →
      Disjoint (fourPowSupport a) (fourPowSupport b) := by
    intro a b ha hb hab
    have ha_FS : a ∈ fourPowSet.finiteSums := hFS (Set.mem_finiteSums_of_mem ha)
    have hb_FS : b ∈ fourPowSet.finiteSums := hFS (Set.mem_finiteSums_of_mem hb)
    have hab_FS : a + b ∈ fourPowSet.finiteSums := hFS (Set.add_mem_finiteSums ha hb hab)
    exact disjoint_fourPowSupport_of_add_mem ha_FS hb_FS hab_FS
  induction α using Finset.induction_on with
  | empty => exact False.elim (Finset.not_nonempty_empty hα_ne)
  | @insert a β haβ ih =>
    have haD : a ∈ D := hα_sub (Finset.mem_insert_self a β)
    have hβ_sub : (β : Set ℕ) ⊆ D :=
      (Finset.coe_subset.mpr (Finset.subset_insert a β)).trans hα_sub
    rcases β.eq_empty_or_nonempty with rfl | hβ_ne
    · simp
    · have ih_β : fourPowSupport (∑ b ∈ β, b) = β.biUnion fourPowSupport := ih hβ_ne hβ_sub
      have ha_FS : a ∈ fourPowSet.finiteSums := hFS (Set.mem_finiteSums_of_mem haD)
      have hB_FS : ∑ b ∈ β, b ∈ fourPowSet.finiteSums :=
        hFS (Set.mem_finiteSums_iff.mpr ⟨β, hβ_sub, hβ_ne, rfl⟩)
      obtain ⟨ha_ne, ha_four, ha_sum⟩ := fourPowSupport_spec ha_FS
      obtain ⟨hB_ne, hB_four, hB_sum⟩ := fourPowSupport_spec hB_FS
      have hdisj : Disjoint (fourPowSupport a) (fourPowSupport (∑ b ∈ β, b)) := by
        rw [ih_β, Finset.disjoint_biUnion_right]
        intro b hb
        exact hdisj_pair haD (hβ_sub hb) (fun heq ↦ haβ (heq ▸ hb))
      calc
        fourPowSupport (∑ x ∈ insert a β, x)
            = fourPowSupport (a + ∑ b ∈ β, b) := by rw [Finset.sum_insert haβ]
        _ = fourPowSupport ((∑ x ∈ fourPowSupport a, x) + ∑ x ∈ fourPowSupport (∑ b ∈ β, b), x) :=
          by rw [ha_sum, hB_sum]
        _ = fourPowSupport a ∪ fourPowSupport (∑ b ∈ β, b) :=
          fourPowSupport_union_of_disjoint ha_ne hB_ne ha_four hB_four hdisj
        _ = (insert a β).biUnion fourPowSupport := by rw [ih_β, Finset.biUnion_insert]

/-- If `(F : Set ℕ).finiteSums ⊆ hindmanChainSet f s` for an infinite subset `F ⊆ ℕ`, then after
removing a finite set `K` all finite sums in `(F.sdiffFinset K : Set ℕ).finiteSums` lie in
`hindmanChainSet f (s ++ [n])` for some `n : ℕ`. -/
theorem exists_sdiff_finiteSums_subset_hindmanChainSet_succ (f : fourPowSet ≃ List ℕ)
    (s : List ℕ) (F : InfiniteSubset ℕ)
    (hF : (F : Set ℕ).finiteSums ⊆ hindmanChainSet f s) :
    ∃ (n : ℕ) (K : Finset ℕ),
      (F.sdiffFinset K : Set ℕ).finiteSums ⊆ hindmanChainSet f (s ++ [n]) := by
  classical
  have hF_FS : (F : Set ℕ).finiteSums ⊆ fourPowSet.finiteSums :=
    hF.trans (hindmanChainSet_subset_finiteSums f s)
  let S₀ : Set ℕ := {a ∈ (F : Set ℕ) | (f.symm s : ℕ) ∈ fourPowSupport a}
  have hS₀_sub : S₀.Subsingleton := by
    intro a ha b hb
    by_contra hab
    have ha_FS : a ∈ fourPowSet.finiteSums := hF_FS (Set.mem_finiteSums_of_mem ha.1)
    have hb_FS : b ∈ fourPowSet.finiteSums := hF_FS (Set.mem_finiteSums_of_mem hb.1)
    have hab_FS : a + b ∈ fourPowSet.finiteSums := hF_FS (Set.add_mem_finiteSums ha.1 hb.1 hab)
    exact Finset.disjoint_left.mp (disjoint_fourPowSupport_of_add_mem ha_FS hb_FS hab_FS) ha.2 hb.2
  let K : Finset ℕ := hS₀_sub.finite.toFinset
  let F' : InfiniteSubset ℕ := F.sdiffFinset K
  have hF'_sub : (F' : Set ℕ).finiteSums ⊆ hindmanChainSet f s :=
    (Set.finiteSums_mono (F.sdiffFinset_subset K)).trans hF
  have hF'_FS : (F' : Set ℕ).finiteSums ⊆ fourPowSet.finiteSums :=
    hF'_sub.trans (hindmanChainSet_subset_finiteSums f s)
  obtain ⟨c₀, hc₀⟩ := F'.nonempty
  obtain ⟨⟨x₀, hx₀⟩, hc₀_sub, -⟩ :=
    fourPowSupport_spec (hF'_FS (Set.mem_finiteSums_of_mem hc₀))
  have hex : ∃ L : ℕ, ∃ (c : ℕ) (u : fourPowSet),
      c ∈ F' ∧ u.1 ∈ fourPowSupport c ∧ (f u).length = L :=
    ⟨(f ⟨x₀, hc₀_sub hx₀⟩).length, c₀, ⟨x₀, hc₀_sub hx₀⟩, hc₀, hx₀, rfl⟩
  obtain ⟨c, e, hcF', he_supp, he_len⟩ := Nat.find_spec hex
  have he_min : ∀ ⦃a : ℕ⦄, a ∈ F' → ∀ ⦃u : fourPowSet⦄,
      u.1 ∈ fourPowSupport a → (f e).length ≤ (f u).length := fun _ ha _ hu ↦
    he_len ▸ Nat.find_min' hex ⟨_, _, ha, hu, rfl⟩
  have hc_chain : c ∈ hindmanChainSet f s := hF'_sub (Set.mem_finiteSums_of_mem hcF')
  obtain ⟨t, ht⟩ : s <+: f e := (mem_hindmanChainSet_iff.mp hc_chain).2.1 e he_supp
  cases t with
  | nil =>
    have hse : s = f e := by simpa using ht
    have hes : e = f.symm s := by rw [hse, f.symm_apply_apply]
    obtain ⟨hcF, hc_notK⟩ := InfiniteSubset.mem_sdiffFinset.mp hcF'
    have hcS₀ : c ∈ S₀ := ⟨hcF, hes ▸ he_supp⟩
    exact False.elim (hc_notK (hS₀_sub.finite.mem_toFinset.mpr hcS₀))
  | cons n t' =>
    have hsn_fe : s ++ [n] <+: f e := ⟨t', by simpa [List.append_assoc] using ht⟩
    refine ⟨n, K, fun m hm ↦ ?_⟩
    obtain ⟨hmFS, -, hm_chain⟩ := mem_hindmanChainSet_iff.mp (hF'_sub hm)
    obtain ⟨α, hα_sub, hα_ne, rfl⟩ := Set.mem_finiteSums_iff.mp hm
    let α' : Finset ℕ := insert c α
    have hα'_ne : α'.Nonempty := Finset.insert_nonempty c α
    have hα'_sub : (α' : Set ℕ) ⊆ F' := by
      rw [Finset.coe_insert, Set.insert_subset_iff]
      exact ⟨hcF', hα_sub⟩
    let M : ℕ := ∑ a ∈ α', a
    have hM_chain : M ∈ hindmanChainSet f s :=
      hF'_sub (Set.mem_finiteSums_iff.mpr ⟨α', hα'_sub, hα'_ne, rfl⟩)
    have hM_pre := (mem_hindmanChainSet_iff.mp hM_chain).2.2
    have hsupp_m : fourPowSupport (∑ a ∈ α, a) = α.biUnion fourPowSupport :=
      fourPowSupport_sum_eq_biUnion hF'_FS hα_ne hα_sub
    have hsupp_M : fourPowSupport M = α'.biUnion fourPowSupport :=
      fourPowSupport_sum_eq_biUnion hF'_FS hα'_ne hα'_sub
    have he_M : e.1 ∈ fourPowSupport M := by
      rw [hsupp_M, Finset.mem_biUnion]
      exact ⟨c, Finset.mem_insert_self c α, he_supp⟩
    refine mem_hindmanChainSet_iff.mpr ⟨hmFS, fun u hu ↦ ?_, hm_chain⟩
    have hu_bi : u.1 ∈ α.biUnion fourPowSupport := hsupp_m ▸ hu
    obtain ⟨a, haα, hu_a⟩ := Finset.mem_biUnion.mp hu_bi
    have hu_M : u.1 ∈ fourPowSupport M := by
      rw [hsupp_M, Finset.mem_biUnion]
      exact ⟨a, Finset.mem_insert_of_mem haα, hu_a⟩
    have hfe_fu : f e <+: f u := by
      rcases le_total e.1 u.1 with heu | hue
      · exact hM_pre e u he_M hu_M heu
      · obtain ⟨w, hw⟩ := hM_pre u e hu_M he_M hue
        have hlen_le : (f e).length ≤ (f u).length := he_min (hα_sub haα) hu_a
        have hlen_eq := congrArg List.length hw
        simp only [List.length_append] at hlen_eq
        rw [List.eq_nil_of_length_eq_zero (by omega : w.length = 0), List.append_nil] at hw
        exact hw.symm ▸ List.prefix_rfl
    exact hsn_fe.trans hfe_fu

/-! ### Characterization of IP-limit and Hindman-limit point sets in Polish spaces -/

section HindmanMain

private noncomputable def hindmanMaxElem {i : ℕ} (hi : i ∈ fourPowSet.finiteSums) :
    fourPowSet :=
  ⟨(fourPowSupport i).max' (fourPowSupport_spec hi).1,
    (fourPowSupport_spec hi).2.1 ((fourPowSupport i).max'_mem (fourPowSupport_spec hi).1)⟩

private lemma hindmanMaxElem_mem_fourPowSupport {i : ℕ} (hi : i ∈ fourPowSet.finiteSums) :
    (hindmanMaxElem hi : ℕ) ∈ fourPowSupport i :=
  (fourPowSupport i).max'_mem (fourPowSupport_spec hi).1

private lemma le_hindmanMaxElem {i y : ℕ} (hi : i ∈ fourPowSet.finiteSums)
    (hy : y ∈ fourPowSupport i) : y ≤ (hindmanMaxElem hi : ℕ) :=
  Finset.le_max' (fourPowSupport i) y hy

private noncomputable def hindmanSouslinSeq {X : Type*} (branchPt : (ℕ → ℕ) → X) (i : ℕ) : X := by
  classical
  exact if hi : i ∈ hindmanChainSet (infSetEquivListNat fourPowSet_infinite) [] then
    branchPt (bairePadZero (infSetEquivListNat fourPowSet_infinite
      (hindmanMaxElem (hindmanChainSet_subset_finiteSums _ _ hi))))
  else
    branchPt (bairePadZero [])

private lemma hindmanSouslinSeq_of_mem {X : Type*} (branchPt : (ℕ → ℕ) → X) {i : ℕ}
    (hi : i ∈ hindmanChainSet (infSetEquivListNat fourPowSet_infinite) []) :
    hindmanSouslinSeq branchPt i =
      branchPt (bairePadZero (infSetEquivListNat fourPowSet_infinite
        (hindmanMaxElem (hindmanChainSet_subset_finiteSums _ _ hi)))) := by
  classical
  unfold hindmanSouslinSeq
  simp only [hi, ↓reduceDIte]

private lemma hindmanSouslinSeq_of_notMem {X : Type*} (branchPt : (ℕ → ℕ) → X) {i : ℕ}
    (hi : i ∉ hindmanChainSet (infSetEquivListNat fourPowSet_infinite) []) :
    hindmanSouslinSeq branchPt i = branchPt (bairePadZero []) := by
  classical
  unfold hindmanSouslinSeq
  simp only [hi, ↓reduceDIte]

private lemma subset_limitPoints_hindmanIdeal_hindmanSouslinSeq
    {X : Type*} [TopologicalSpace X] {C : Set X} {scheme : List ℕ → Set X}
    {branchPt : (ℕ → ℕ) → X} (hanti : ∀ ⦃s t : List ℕ⦄, s <+: t → scheme t ⊆ scheme s)
    (hrange : Set.range branchPt = C) (hpad : ∀ s : List ℕ, branchPt (bairePadZero s) ∈ scheme s)
    (hnhds : ∀ (x : ℕ → ℕ) (U : Set X), U ∈ 𝓝 (branchPt x) →
      ∃ n : ℕ, scheme (baireInit x n) ⊆ U) :
    C ⊆ hindmanIdeal.limitPoints (hindmanSouslinSeq branchPt) := by
  classical
  let f : fourPowSet ≃ List ℕ := infSetEquivListNat fourPowSet_infinite
  intro c hc
  obtain ⟨x, rfl⟩ := hrange ▸ hc
  let idx : ℕ → fourPowSet := fun n ↦ f.symm (baireInit x n)
  have hidx_strict : StrictMono idx := strictMono_nat_of_lt_succ fun n ↦
    infSetEquivListNat_symm_strictMono_prefix fourPowSet_infinite
      (baireInit_prefix_of_le x (Nat.le_succ n))
      (fun heq ↦ (Nat.ne_of_lt (Nat.lt_succ_self n)) (baireInit_inj_length heq))
  have hidx_val_strict : StrictMono (fun n : ℕ ↦ (idx n : ℕ)) := fun _ _ h ↦ hidx_strict h
  have hidx_apply : ∀ n : ℕ, f (idx n) = baireInit x n := fun n ↦
    f.apply_symm_apply (baireInit x n)
  let F : Set ℕ := Set.range (fun n : ℕ ↦ (idx n : ℕ))
  have hF_inf : F.Infinite := Set.infinite_range_of_injective hidx_val_strict.injective
  have hF_sub : F ⊆ fourPowSet := by rintro _ ⟨n, rfl⟩; exact (idx n).2
  rw [SetIdeal.mem_limitPoints_iff]
  refine ⟨F.finiteSums, notMem_hindmanIdeal_iff.mpr (isIPSet_iff.mpr ⟨F, hF_inf, le_rfl⟩),
    fun U hU ↦ ?_⟩
  obtain ⟨n, hn⟩ := hnhds x U hU
  let initFinset : Finset ℕ := (Finset.range (n + 1)).image (fun m : ℕ ↦ (idx m : ℕ))
  let G : Finset ℕ := Finset.range ((∑ y ∈ initFinset, y) + 1)
  refine ⟨G, fun i ⟨hiF, hiG⟩ ↦ ?_⟩
  obtain ⟨α, hα_F, hα_ne, hα_sum⟩ := Set.mem_finiteSums_iff.mp hiF
  have hα_D : (α : Set ℕ) ⊆ fourPowSet := hα_F.trans hF_sub
  have hi_FS : i ∈ fourPowSet.finiteSums :=
    Set.mem_finiteSums_iff.mpr ⟨α, hα_D, hα_ne, hα_sum⟩
  have hα_eq : α = fourPowSupport i := eq_fourPowSupport_of_sum_eq hα_ne hα_D hα_sum
  have hi_chain : i ∈ hindmanChainSet f [] := by
    refine mem_hindmanChainSet_iff.mpr ⟨hi_FS, fun _ _ ↦ List.nil_prefix, fun u v hu hv huv ↦ ?_⟩
    obtain ⟨j₁, hj₁⟩ := hα_F (hα_eq.symm ▸ hu)
    obtain ⟨j₂, hj₂⟩ := hα_F (hα_eq.symm ▸ hv)
    have hu_eq : u = idx j₁ := Subtype.ext hj₁.symm
    have hv_eq : v = idx j₂ := Subtype.ext hj₂.symm
    have hj₁₂ : j₁ ≤ j₂ := hidx_val_strict.le_iff_le.mp (by simpa [hj₁, hj₂] using huv)
    rw [hu_eq, hv_eq, hidx_apply, hidx_apply]
    exact baireInit_prefix_of_le x hj₁₂
  let hi_sub := hindmanChainSet_subset_finiteSums f [] hi_chain
  let uMax : fourPowSet := hindmanMaxElem hi_sub
  have huMax_mem : (uMax : ℕ) ∈ α := hα_eq.symm ▸ hindmanMaxElem_mem_fourPowSupport hi_sub
  obtain ⟨k, hk⟩ := hα_F huMax_mem
  have huMax_eq : uMax = idx k := Subtype.ext hk.symm
  have hnk : n < k := by
    by_contra! hkn
    apply hiG
    rw [Finset.mem_coe, Finset.mem_range]
    have hsub_init : α ⊆ initFinset := by
      intro y hy
      obtain ⟨m, rfl⟩ := hα_F hy
      have hmk : m ≤ k := hidx_val_strict.le_iff_le.mp
        ((le_hindmanMaxElem hi_sub (hα_eq ▸ hy)).trans_eq hk.symm)
      exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega))
    have hsum_le : i ≤ ∑ y ∈ initFinset, y :=
      hα_sum ▸ Finset.sum_le_sum_of_subset hsub_init
    omega
  rw [hindmanSouslinSeq_of_mem branchPt hi_chain]
  change branchPt (bairePadZero (f uMax)) ∈ U
  rw [huMax_eq, hidx_apply]
  exact hn (hanti (baireInit_prefix_of_le x hnk.le) (hpad (baireInit x k)))

private lemma limitPoints_finiteSumsFun_hindmanSouslinSeq_subset
    {X : Type*} [TopologicalSpace X] [T2Space X] {C : Set X} {scheme : List ℕ → Set X}
    {branchPt : (ℕ → ℕ) → X} (hclosed : ∀ s : List ℕ, (scheme s).Nonempty ∧ IsClosed (scheme s))
    (hanti : ∀ ⦃s t : List ℕ⦄, s <+: t → scheme t ⊆ scheme s)
    (hinter : ∀ x : ℕ → ℕ, (⋂ n : ℕ, scheme (baireInit x n)) = {branchPt x})
    (hrange : Set.range branchPt = C) (hpad : ∀ s : List ℕ, branchPt (bairePadZero s) ∈ scheme s) :
    finiteSumsFun.limitPoints (hindmanSouslinSeq branchPt) ⊆ C := by
  classical
  let f : fourPowSet ≃ List ℕ := infSetEquivListNat fourPowSet_infinite
  intro z hz
  obtain ⟨F_dom, hF_conv⟩ := PartitionRegularFun.mem_limitPoints_iff.mp hz
  let F : InfiniteSubset ℕ := F_dom.1
  have hconv : ∀ U ∈ 𝓝 z, ∃ K : Finset ℕ,
      ∀ i ∈ (F.sdiffFinset K : Set ℕ).finiteSums, hindmanSouslinSeq branchPt i ∈ U := fun U hU ↦ by
    obtain ⟨K, hK⟩ := finiteSumsFun.tendstoSubseq_iff.mp hF_conv U hU
    exact ⟨K, fun i hi ↦ hK i (by rwa [toFun_finiteSumsFun, PartitionRegularFun.coe_sdiffSub,
      ← SetLike.mem_coe, coe_finiteSumsSetInf])⟩
  by_cases hcase : ∃ K₀ : Finset ℕ,
      (F.sdiffFinset K₀ : Set ℕ).finiteSums ⊆ hindmanChainSet f []
  · let State := {s : List ℕ //
      ∃ K : Finset ℕ, (F.sdiffFinset K : Set ℕ).finiteSums ⊆ hindmanChainSet f s}
    let stepEx : ∀ st : State, ∃ (d : ℕ) (K' : Finset ℕ),
        ((F.sdiffFinset st.2.choose).sdiffFinset K' : Set ℕ).finiteSums ⊆
          hindmanChainSet f (st.1 ++ [d]) := fun st ↦
      exists_sdiff_finiteSums_subset_hindmanChainSet_succ
        f st.1 (F.sdiffFinset st.2.choose) st.2.choose_spec
    let stepDigit : State → ℕ := fun st ↦ (stepEx st).choose
    let nextState : State → State := fun st ↦ ⟨st.1 ++ [stepDigit st], by
      obtain ⟨K', hK'⟩ := (stepEx st).choose_spec
      rw [InfiniteSubset.sdiffFinset_sdiffFinset] at hK'
      exact ⟨st.2.choose ∪ K', hK'⟩⟩
    let chain : ℕ → State := Nat.rec ⟨[], hcase⟩ (fun _ st ↦ nextState st)
    let x : ℕ → ℕ := fun k ↦ stepDigit (chain k)
    have hbaire : ∀ k : ℕ, baireInit x k = (chain k).1 := fun k ↦ by
      induction k with
      | zero => rw [baireInit_zero]; rfl
      | succ k ih => rw [baireInit_succ, ih]
    have hKn : ∀ n : ℕ, ∃ K_n : Finset ℕ,
        (F.sdiffFinset K_n : Set ℕ).finiteSums ⊆ hindmanChainSet f (baireInit x n) :=
      fun n ↦ hbaire n ▸ (chain n).2
    have hzx : z = branchPt x := by
      by_contra hne_zx
      have hz_not_inter : z ∉ ⋂ n : ℕ, scheme (baireInit x n) := by
        rw [hinter x, Set.mem_singleton_iff]
        exact hne_zx
      rw [Set.mem_iInter] at hz_not_inter
      push Not at hz_not_inter
      obtain ⟨n, hzn⟩ := hz_not_inter
      obtain ⟨K, hK⟩ := hconv (scheme (baireInit x n))ᶜ
        ((hclosed (baireInit x n)).2.isOpen_compl.mem_nhds hzn)
      obtain ⟨K_n, hK_n⟩ := hKn n
      obtain ⟨i, hi_tail⟩ := (finiteSums_infinite (F.sdiffFinset (K ∪ K_n)).infinite).nonempty
      have hiK : i ∈ (F.sdiffFinset K : Set ℕ).finiteSums :=
        Set.finiteSums_mono (F.sdiffFinset_anti_right Finset.subset_union_left) hi_tail
      have hiKn : i ∈ hindmanChainSet f (baireInit x n) :=
        hK_n (Set.finiteSums_mono (F.sdiffFinset_anti_right Finset.subset_union_right) hi_tail)
      have hi_nil : i ∈ hindmanChainSet f [] :=
        hindmanChainSet_anti_prefix List.nil_prefix hiKn
      let uMax : fourPowSet := hindmanMaxElem (hindmanChainSet_subset_finiteSums f [] hi_nil)
      have hpre_max : baireInit x n <+: f uMax :=
        (mem_hindmanChainSet_iff.mp hiKn).2.1 uMax
          (hindmanMaxElem_mem_fourPowSupport (hindmanChainSet_subset_finiteSums _ _ hi_nil))
      have hy_mem : hindmanSouslinSeq branchPt i ∈ scheme (baireInit x n) := by
        rw [hindmanSouslinSeq_of_mem branchPt hi_nil]
        exact hanti hpre_max (hpad (f uMax))
      exact (hK i hiK) hy_mem
    exact hrange ▸ ⟨x, hzx.symm⟩
  · push Not at hcase
    have hz0 : z = branchPt (bairePadZero []) := by
      by_contra hne_z0
      obtain ⟨K, hK⟩ := hconv {branchPt (bairePadZero [])}ᶜ
        (isOpen_compl_singleton.mem_nhds hne_z0)
      obtain ⟨i, hiF, hi_not⟩ := Set.not_subset.mp (hcase K)
      exact (hK i hiF) (hindmanSouslinSeq_of_notMem branchPt hi_not)
    exact hrange ▸ ⟨bairePadZero [], hz0.symm⟩

/-- Every nonempty analytic subset `C` of a Polish space `X` is realized simultaneously as
`finiteSumsFun.limitPoints y` and `hindmanIdeal.limitPoints y` for a single sequence
`y : ℕ → X`. -/
theorem exists_hindmanLimitPoints_eq_of_analyticSet {X : Type*} [TopologicalSpace X]
    [PolishSpace X] {C : Set X} (hC : MeasureTheory.AnalyticSet C) (hne : C.Nonempty) :
    ∃ y : ℕ → X, C = finiteSumsFun.limitPoints y ∧ C = hindmanIdeal.limitPoints y := by
  obtain ⟨scheme, branchPt, hclosed, hanti, hinter, -, hrange, hpad, hnhds⟩ :=
    exists_souslinScheme_of_analyticSet hC hne
  let y : ℕ → X := hindmanSouslinSeq branchPt
  have h1 : C ⊆ hindmanIdeal.limitPoints y :=
    subset_limitPoints_hindmanIdeal_hindmanSouslinSeq hanti hrange hpad hnhds
  have h2 : hindmanIdeal.limitPoints y ⊆ finiteSumsFun.limitPoints y :=
    hindmanIdeal_def ▸ finiteSumsFun.idealLimitPoints_subset_limitPoints y
  have h3 : finiteSumsFun.limitPoints y ⊆ C :=
    limitPoints_finiteSumsFun_hindmanSouslinSeq_subset hclosed hanti hinter hrange hpad
  exact ⟨y, Set.Subset.antisymm (h1.trans h2) h3, Set.Subset.antisymm h1 (h2.trans h3)⟩

/-- In any Polish space `X`, the family `finiteSumsFun.limitPointsFamily X` coincides with the
class of analytic subsets of `X`. -/
theorem finiteSumsFun_limitPointsFamily_eq_analyticSet {X : Type*} [TopologicalSpace X]
    [PolishSpace X] :
    finiteSumsFun.limitPointsFamily X = {A : Set X | MeasureTheory.AnalyticSet A} := by
  refine Set.Subset.antisymm ?_ fun C hC ↦ ?_
  · exact finiteSumsFun.limitPointsFamily_subset_analyticSet
      analyticSet_domain_finiteSumsFun measurable_toFun_finiteSumsFun
  · rcases C.eq_empty_or_nonempty with rfl | hne
    · exact finiteSumsFun.empty_mem_limitPointsFamily
    · obtain ⟨y, hy, -⟩ := exists_hindmanLimitPoints_eq_of_analyticSet hC hne
      exact PartitionRegularFun.mem_limitPointsFamily_iff.mpr (Or.inl ⟨y, hy⟩)

/-- In any Polish space `X`, the family `hindmanIdeal.limitPointsFamily X` coincides with the class
of analytic subsets of `X`. -/
theorem hindmanIdeal_limitPointsFamily_eq_analyticSet {X : Type*} [TopologicalSpace X]
    [PolishSpace X] :
    hindmanIdeal.limitPointsFamily X = {A : Set X | MeasureTheory.AnalyticSet A} := by
  refine Set.Subset.antisymm ?_ fun C hC ↦ ?_
  · rw [SetIdeal.limitPointsFamily_def]
    exact hindmanIdeal.toPartitionRegularFun.limitPointsFamily_subset_analyticSet
      (hindmanIdeal.domain_toPartitionRegularFun ▸ analyticSet_coideal_hindmanIdeal)
      hindmanIdeal.measurable_toFun_toPartitionRegularFun
  · rcases C.eq_empty_or_nonempty with rfl | hne
    · exact SetIdeal.mem_limitPointsFamily_iff.mpr (Or.inr rfl)
    · obtain ⟨y, -, hy⟩ := exists_hindmanLimitPoints_eq_of_analyticSet hC hne
      exact SetIdeal.mem_limitPointsFamily_iff.mpr (Or.inl ⟨y, hy⟩)

/-- In any Polish space `X`, both `finiteSumsFun.limitPointsFamily X` and
`hindmanIdeal.limitPointsFamily X` coincide with the class of analytic subsets of `X`. -/
theorem hindmanLimitPointsFamily_eq_hindmanIdeal_and_analyticSet {X : Type*} [TopologicalSpace X]
    [PolishSpace X] :
    finiteSumsFun.limitPointsFamily X = hindmanIdeal.limitPointsFamily X ∧
      hindmanIdeal.limitPointsFamily X = {A : Set X | MeasureTheory.AnalyticSet A} :=
  ⟨finiteSumsFun_limitPointsFamily_eq_analyticSet.trans
    hindmanIdeal_limitPointsFamily_eq_analyticSet.symm,
    hindmanIdeal_limitPointsFamily_eq_analyticSet⟩

/-- Every nonempty analytic subset `C` of a Polish space `X` admits sequences `x : ℕ → X` and
`y : NatPair → X` simultaneously realizing `C` as `finiteSumsFun.limitPoints x`,
`hindmanIdeal.limitPoints x`, `ramseyPairsFun.limitPoints y`, and `ramseyIdeal.limitPoints y`. -/
theorem exists_hindman_and_ramsey_limitPoints_eq_of_analyticSet {X : Type*} [TopologicalSpace X]
    [PolishSpace X] {C : Set X} (hC : MeasureTheory.AnalyticSet C) (hne : C.Nonempty) :
    (∃ x : ℕ → X, C = finiteSumsFun.limitPoints x ∧ C = hindmanIdeal.limitPoints x) ∧
      (∃ y : NatPair → X, C = ramseyPairsFun.limitPoints y ∧ C = ramseyIdeal.limitPoints y) :=
  ⟨exists_hindmanLimitPoints_eq_of_analyticSet hC hne,
    exists_ramseyLimitPoints_eq_of_analyticSet hC hne⟩

/-- In any Polish space `X`, the four attainable limit-point families
`finiteSumsFun.limitPointsFamily X`, `hindmanIdeal.limitPointsFamily X`,
`ramseyPairsFun.limitPointsFamily X`, and `ramseyIdeal.limitPointsFamily X` all coincide with the
class `{A : Set X | MeasureTheory.AnalyticSet A}` of analytic subsets of `X`. -/
theorem limitPointsFamily_finiteSums_hindman_ramsey_eq_analyticSet {X : Type*}
    [TopologicalSpace X] [PolishSpace X] :
    finiteSumsFun.limitPointsFamily X = hindmanIdeal.limitPointsFamily X ∧
      hindmanIdeal.limitPointsFamily X = ramseyPairsFun.limitPointsFamily X ∧
      ramseyPairsFun.limitPointsFamily X = ramseyIdeal.limitPointsFamily X ∧
      ramseyIdeal.limitPointsFamily X = {A : Set X | MeasureTheory.AnalyticSet A} :=
  ⟨finiteSumsFun_limitPointsFamily_eq_analyticSet.trans
      hindmanIdeal_limitPointsFamily_eq_analyticSet.symm,
    hindmanIdeal_limitPointsFamily_eq_analyticSet.trans
      ramseyPairsFun_limitPointsFamily_eq_analyticSet.symm,
    ramseyPairsFun_limitPointsFamily_eq_analyticSet.trans
      ramseyIdeal_limitPointsFamily_eq_analyticSet.symm,
    ramseyIdeal_limitPointsFamily_eq_analyticSet⟩

end HindmanMain

/-! ### Concrete intended-domain realization on `ℝ` -/

section RealBenchmark

/-- Concrete realization on the locally compact, uncountable Polish metric space `ℝ`: `0 : ℝ` is an
accumulation point of `Set.univ`, and the dense, non-closed subset `Set.range ((↑) : ℚ → ℝ)` is
simultaneously realized as `finiteSumsFun.limitPoints y` and `hindmanIdeal.limitPoints y` for a
single sequence `y : ℕ → ℝ`, witnessing both non-closedness of `finiteSumsFun.limitPoints y` and
`finiteSumsFun.limitPoints y ≠ finiteSumsFun.clusterPoints y`. -/
theorem exists_real_hindmanLimitPoints_eq_ratCast_range :
    AccPt (0 : ℝ) (Filter.principal Set.univ) ∧
      ¬ IsClosed (Set.range ((↑) : ℚ → ℝ)) ∧
      ∃ y : ℕ → ℝ,
        Set.range ((↑) : ℚ → ℝ) = finiteSumsFun.limitPoints y ∧
          Set.range ((↑) : ℚ → ℝ) = hindmanIdeal.limitPoints y ∧
          ¬ IsClosed (finiteSumsFun.limitPoints y) ∧
          finiteSumsFun.limitPoints y ≠ finiteSumsFun.clusterPoints y := by
  obtain ⟨hacc, hnot_cl_rat, -⟩ := exists_real_ramseyLimitPoints_eq_ratCast_range
  have hC : MeasureTheory.AnalyticSet (Set.range ((↑) : ℚ → ℝ)) :=
    (Set.countable_range ((↑) : ℚ → ℝ)).measurableSet.analyticSet
  have hne : (Set.range ((↑) : ℚ → ℝ)).Nonempty := ⟨0, 0, Rat.cast_zero⟩
  obtain ⟨y, hy_FS, hy_H⟩ := exists_hindmanLimitPoints_eq_of_analyticSet hC hne
  have hnot_cl : ¬ IsClosed (finiteSumsFun.limitPoints y) := hy_FS ▸ hnot_cl_rat
  have hne_cl : finiteSumsFun.limitPoints y ≠ finiteSumsFun.clusterPoints y := fun heq ↦
    hnot_cl (heq ▸ finiteSumsFun.isClosed_clusterPoints y)
  exact ⟨hacc, hnot_cl_rat, y, hy_FS, hy_H, hnot_cl, hne_cl⟩

end RealBenchmark

end Papers.arxiv_2601_12187
