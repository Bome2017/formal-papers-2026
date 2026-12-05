module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kimon Boehmer, "Submodular Max-Min
   Allocation under Identical Valuations", arXiv:2604.12417v1, https://arxiv.org/abs/2604.12417v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_12417.ConfigLP
public import Mathlib.Combinatorics.Matroid.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 4.3: Configuration LP Integrality Gap under Downward-Closed & Matroid Constraints

This module formalizes Theorem 1.5 (`th:8`, `main.tex:200-202` & `762-792`) of Kimon Boehmer,
*Submodular Max-Min Allocation under Identical Valuations* (`arXiv:2604.12417`):

- `removeMarginal_subadditivity_counterexample`: concrete counterexample witnessing that the
  backward-marginal subadditivity inequality at `main.tex:782` fails for monotone submodular
  valuations;
- `theorem_integrality_gap_five_downward_closed`: repaired proof via a forward-telescoping dual
  (using `sub_sdiff_le_sum_forwardMarginal`) showing `optLPConstrained ≤ 5 * optMinConstrained`
  for every nonempty downward-closed set system `ℱ`;
- `matroidIntersectionFeasible` and `theorem_integrality_gap_five_matroids`: specialization to
  the intersection of `k` Mathlib `Matroid`s (`M : Fin k → Matroid J`).
-/

public section

namespace Papers.arxiv_2604_12417

open Cslib.Algorithms.Lean.Submodular

section IntegralityGapFive

/-- Counterexample witnessing that the backward-marginal subadditivity step at `main.tex:782`
(`Δ_{\overline{f}}(-C | A_p) ≤ ∑_{j ∈ A_p ∩ C} Δ_{\overline{f}}(-j | A_p)`) fails for monotone
submodular functions: for `f S = min |S| 1` on `Fin 2` with `A_p = C = {0, 1}`, the LHS is `1`
while the RHS is `0`. -/
theorem removeMarginal_subadditivity_counterexample :
    ∃ (f : Finset (Fin 2) → ℝ) (A C : Finset (Fin 2)),
      IsSubmodular f ∧ Monotone f ∧ f ∅ = 0 ∧
      ∑ j ∈ A ∩ C, removeMarginal f j A < f A - f (A \ C) := by
  let f : Finset (Fin 2) → ℝ := fun S ↦ min (modularSum (fun _ : Fin 2 ↦ (1 : ℝ)) S) 1
  have hbase_mono : Monotone (modularSum (fun _ : Fin 2 ↦ (1 : ℝ))) :=
    monotone_modularSum (fun _ : Fin 2 ↦ (zero_le_one : (0 : ℝ) ≤ 1))
  have hf_sub : IsSubmodular f := (isSubmodular_modularSum _).min_const hbase_mono 1
  have hf_mono : Monotone f := monotone_min_const hbase_mono 1
  have hf_0 : f ∅ = 0 := by simp [f]
  refine ⟨f, Finset.univ, Finset.univ, hf_sub, hf_mono, hf_0, ?_⟩
  have h0 : removeMarginal f 0 Finset.univ = 0 := by
    have h1 : (Finset.univ.erase (0 : Fin 2)) = {1} := by decide
    rw [removeMarginal_eq_marginalGain (Finset.mem_univ _), marginalGain, h1]
    simp [f, modularSum]
  have h1 : removeMarginal f 1 Finset.univ = 0 := by
    have h2 : (Finset.univ.erase (1 : Fin 2)) = {0} := by decide
    rw [removeMarginal_eq_marginalGain (Finset.mem_univ _), marginalGain, h2]
    simp [f, modularSum]
  have hLHS : ∑ j ∈ (Finset.univ : Finset (Fin 2)) ∩ Finset.univ, removeMarginal f j Finset.univ =
      0 := by
    simp [Fin.sum_univ_two, h0, h1]
  have hRHS : f Finset.univ - f (Finset.univ \ Finset.univ) = 1 := by
    simp [f, modularSum]
  linarith

/-- Partitioning lemma (`main.tex:773`): if `f` is monotone submodular (`f ∅ = 0`), every element
`x ∈ D` has `f {x} ≤ 1`, and `5 < f D`, then `D` splits into disjoint subsets `D₁, D₂ ⊆ D` with
`2 < f D₁` and `2 < f D₂`. -/
private theorem exists_partition_gt_two {J : Type*} [DecidableEq J] {f : Finset J → ℝ}
    (hf : IsSubmodular f) (hmono : Monotone f) (h0 : f ∅ = 0) {D : Finset J}
    (hsmall : ∀ x ∈ D, f {x} ≤ 1) (hD : 5 < f D) :
    ∃ D₁ D₂ : Finset J, Disjoint D₁ D₂ ∧ D₁ ∪ D₂ = D ∧ 2 < f D₁ ∧ 2 < f D₂ := by
  classical
  obtain ⟨l, _, hl_eq⟩ := D.exists_list_nodup_eq
  have hex_k : ∃ k ≤ l.length, 2 < f (l.take k).toFinset :=
    ⟨l.length, le_rfl, by rw [List.take_length, hl_eq]; linarith⟩
  let k := Nat.find hex_k
  have hk_spec : k ≤ l.length ∧ 2 < f (l.take k).toFinset := Nat.find_spec hex_k
  have hk_pos : 0 < k := by
    by_contra hk0
    have : k = 0 := by omega
    have hgt := hk_spec.2
    rw [this, List.take_zero, List.toFinset_nil, h0] at hgt
    linarith
  have hk_prev : f (l.take (k - 1)).toFinset ≤ 2 := by
    by_contra hgt
    have hmin := Nat.find_min hex_k (by omega : k - 1 < k)
    exact hmin ⟨by omega, lt_of_not_ge hgt⟩
  let D₁ := (l.take k).toFinset
  let D₂ := D \ D₁
  have hD₁_sub : D₁ ⊆ D := by
    intro x hx
    rw [← hl_eq, List.mem_toFinset]
    exact List.mem_of_mem_take (List.mem_toFinset.mp hx)
  have hlt : k - 1 < l.length := by omega
  have htake_eq : l.take k = l.take (k - 1) ++ [l[k - 1]] := by
    have hk_eq : k = (k - 1) + 1 := by omega
    conv_lhs => rw [hk_eq]
    exact List.take_succ_eq_append_getElem hlt
  have hD₁_le3 : f D₁ ≤ 3 := by
    have hD₁_eq : D₁ = (l.take (k - 1)).toFinset ∪ {l[k - 1]} := by
      change (l.take k).toFinset = (l.take (k - 1)).toFinset ∪ {l[k - 1]}
      rw [htake_eq, List.toFinset_append, List.toFinset_cons, List.toFinset_nil]
      rfl
    have hx_mem : l[k - 1] ∈ D := by
      rw [← hl_eq, List.mem_toFinset]
      exact List.getElem_mem hlt
    have hadd := val_union_le_add hf hmono h0 (l.take (k - 1)).toFinset {l[k - 1]}
    rw [← hD₁_eq] at hadd
    linarith [hsmall l[k - 1] hx_mem]
  have hD₂_gt2 : 2 < f D₂ := by
    have hunion : D₁ ∪ D₂ = D := Finset.union_sdiff_of_subset hD₁_sub
    have hadd := val_union_le_add hf hmono h0 D₁ D₂
    rw [hunion] at hadd
    linarith
  exact ⟨D₁, D₂, Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hD₁_sub, hk_spec.2, hD₂_gt2⟩

private theorem optLPConstrained_le_five_of_optMin_le_one_aux.{u, v} :
    ∀ (m : ℕ) {P : Type u} {J : Type v} [Fintype P] [Nonempty P] [Fintype J] [DecidableEq J]
      (_hm : Fintype.card P = m) {f : Finset J → ℝ} {ℱ : Finset J → Prop},
      IsSubmodular f → Monotone f → f ∅ = 0 →
      ℱ ∅ → (∀ S T : Finset J, S ⊆ T → ℱ T → ℱ S) →
      optMinConstrained P J f ℱ ≤ 1 → optLPConstrained P J f ℱ ≤ 5 := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro P J _ _ _ _ hm f ℱ hf hmono h0 hℱ0 hdown hopt1
    classical
    by_cases hbig : ∃ j₀ : J, ℱ {j₀} ∧ 1 < f {j₀}
    · obtain ⟨j₀, hℱj₀, hj₀⟩ := hbig
      obtain ⟨p₀⟩ := ‹Nonempty P›
      have hstrict : optMinConstrained P J f ℱ < f {j₀} := lt_of_le_of_lt hopt1 hj₀
      obtain ⟨hne', hred⟩ := lem_no_big_integral_constrained hmono hℱ0 p₀ hℱj₀ hstrict
      obtain ⟨hopt', hlp'⟩ := hred hne'
      have hcard' : Fintype.card {p : P // p ≠ p₀} < m := by
        have hsub : Fintype.card {p : P // ¬ p = p₀} =
            Fintype.card P - Fintype.card {p : P // p = p₀} :=
          Fintype.card_subtype_compl (fun p : P ↦ p = p₀)
        rw [Fintype.card_unique (α := {p : P // p = p₀})] at hsub
        have hpos : 0 < Fintype.card P := Fintype.card_pos
        change Fintype.card {p : P // ¬ p = p₀} < m
        omega
      let J' := Finset.univ.erase j₀
      let ℱ' : Finset {j : J // j ∈ J'} → Prop := fun S ↦ ℱ (S.image Subtype.val)
      have hℱ'0 : ℱ' ∅ := by simpa [ℱ'] using hℱ0
      have hdown' : ∀ S T : Finset {j : J // j ∈ J'}, S ⊆ T → ℱ' T → ℱ' S := fun S T hST hT ↦
        hdown _ _ (Finset.image_subset_image hST) hT
      have hle5 : optLPConstrained {p : P // p ≠ p₀} {j : J // j ∈ J'} (restrictVal f J') ℱ' ≤ 5 :=
        ih (Fintype.card {p : P // p ≠ p₀}) hcard' rfl
          (isSubmodular_restrictVal hf _) (monotone_restrictVal hmono _)
          (restrictVal_empty h0 _) hℱ'0 hdown' (hopt'.trans hopt1)
      exact hlp'.trans hle5
    · push Not at hbig
      let fBar : Finset J → ℝ := fun S ↦ min (f S) 2
      have hfBar_sub : IsSubmodular fBar := hf.min_const hmono 2
      have hfBar_mono : Monotone fBar := monotone_min_const hmono 2
      have hfBar_0 : fBar ∅ = 0 := by simp [fBar, h0]
      have hfBar_le2 : ∀ S : Finset J, fBar S ≤ 2 := fun S ↦ min_le_right (f S) 2
      have hAlloc_fin : Finite (PartialAllocation P J) := PartialAllocation.instFinite
      have _ : Fintype (PartialAllocation P J) := Fintype.ofFinite (PartialAllocation P J)
      let feasAllocs : Finset (PartialAllocation P J) :=
        Finset.univ.filter fun B ↦ ∀ p : P, ℱ (B.bundle p)
      have hfeas_ne : feasAllocs.Nonempty :=
        ⟨PartialAllocation.empty, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ ↦ hℱ0⟩⟩
      obtain ⟨A, hA_mem, hAmax⟩ := Finset.exists_max_image feasAllocs
        (fun B : PartialAllocation P J ↦ B.fSum fBar) hfeas_ne
      have hA_feas : ∀ p : P, ℱ (A.bundle p) := (Finset.mem_filter.mp hA_mem).2
      obtain ⟨q, hq_min⟩ := A.exists_min_player f
      have hfq_le1 : f (A.bundle q) ≤ 1 := by
        rw [hq_min]
        exact (fMin_le_optMinConstrained f hA_feas).trans hopt1
      have hfBar_q : fBar (A.bundle q) ≤ 1 := (min_le_left _ 2).trans hfq_le1
      -- Forward-telescoping dual `y` along a `Nodup` listing `l p` of each `A.bundle p` (`p ≠ q`).
      let l : P → List J := fun p ↦ (A.bundle p).exists_list_nodup_eq.choose
      have hl_nodup : ∀ p : P, (l p).Nodup := fun p ↦
        (A.bundle p).exists_list_nodup_eq.choose_spec.1
      have hl_eq : ∀ p : P, (l p).toFinset = A.bundle p := fun p ↦
        (A.bundle p).exists_list_nodup_eq.choose_spec.2
      let fwdGain : P → J → ℝ := fun p j ↦
        if h : ∃ i : Fin (l p).length, (l p)[i.1] = j then
          marginalGain fBar ((l p).take h.choose.1).toFinset j / 2
        else 0
      have hfwd_getElem : ∀ (p : P) (i : Fin (l p).length),
          fwdGain p (l p)[i.1] = marginalGain fBar ((l p).take i.1).toFinset (l p)[i.1] / 2 := by
        intro p i
        have hex : ∃ k : Fin (l p).length, (l p)[k.1] = (l p)[i.1] := ⟨i, rfl⟩
        dsimp only [fwdGain]
        rw [dite_eq_left_of_eq_true (eq_true hex)]
        have hkeq : hex.choose.1 = i.1 :=
          (List.Nodup.getElem_inj_iff (hl_nodup p) (hi := hex.choose.2) (hj := i.2)).mp
            hex.choose_spec
        rw [hkeq]
      have hfwd_nonneg : ∀ p j, 0 ≤ fwdGain p j := by
        intro p j
        dsimp only [fwdGain]
        split_ifs
        · exact div_nonneg (marginalGain_nonneg_of_monotone hfBar_mono _ _) (by norm_num)
        · exact le_rfl
      have hfwd_sum : ∀ p : P, ∑ j ∈ A.bundle p, fwdGain p j = fBar (A.bundle p) / 2 := by
        intro p
        have htel := setMarginal_toFinset_eq_sum fBar (l p) ∅
        rw [hl_eq p] at htel
        have hset0 : setMarginal fBar (A.bundle p) ∅ = fBar (A.bundle p) := by
          have := val_union_eq_add_setMarginal fBar ∅ (A.bundle p)
          rw [Finset.empty_union, hfBar_0, zero_add] at this
          exact this.symm
        rw [hset0] at htel
        have hsum_fin : ∑ j ∈ A.bundle p, fwdGain p j =
            ∑ i : Fin (l p).length, fwdGain p (l p)[i.1] := by
          conv_lhs => rw [← hl_eq p]
          have hnodup := hl_nodup p
          have : ∀ (ls : List J), ls.Nodup →
              ∑ j ∈ ls.toFinset, fwdGain p j = ∑ i : Fin ls.length, fwdGain p ls[i.1] := by
            intro ls
            induction ls with
            | nil => intro _; simp
            | cons a rest ihls =>
              intro hnd
              rw [List.nodup_cons] at hnd
              rw [List.toFinset_cons, Finset.sum_insert (by simpa using hnd.1), ihls hnd.2]
              change fwdGain p a + ∑ i : Fin rest.length, fwdGain p rest[i.1] =
                ∑ i : Fin (rest.length + 1), fwdGain p (a :: rest)[i.1]
              rw [Fin.sum_univ_succ]
              simp only [Fin.val_zero, List.getElem_cons_zero, Fin.val_succ,
                List.getElem_cons_succ]
          exact this (l p) hnodup
        rw [hsum_fin, htel, Finset.sum_div]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hfwd_getElem p i, Finset.empty_union]
      have hfwd_sdiff : ∀ (p : P) (C : Finset J),
          fBar (A.bundle p) - fBar (A.bundle p \ C) ≤
            2 * ∑ j ∈ A.bundle p ∩ C, fwdGain p j := by
        intro p C
        have h1 := sub_sdiff_le_sum_forwardMarginal hfBar_sub hfBar_mono (l p) C
        rw [hl_eq p] at h1
        have hsum_inter : ∑ j ∈ A.bundle p ∩ C, fwdGain p j =
            ∑ i : Fin (l p).length,
              if (l p)[i.1] ∈ C then fwdGain p (l p)[i.1] else 0 := by
          have hfilt : A.bundle p ∩ C = (A.bundle p).filter (fun j ↦ j ∈ C) := by
            ext j; simp
          rw [hfilt, Finset.sum_filter]
          conv_lhs => rw [← hl_eq p]
          have hnodup := hl_nodup p
          have : ∀ (ls : List J), ls.Nodup →
              ∑ j ∈ ls.toFinset, (if j ∈ C then fwdGain p j else 0) =
                ∑ i : Fin ls.length, (if ls[i.1] ∈ C then fwdGain p ls[i.1] else 0) := by
            intro ls
            induction ls with
            | nil => intro _; simp
            | cons a rest ihls =>
              intro hnd
              rw [List.nodup_cons] at hnd
              rw [List.toFinset_cons, Finset.sum_insert (by simpa using hnd.1), ihls hnd.2]
              change (if a ∈ C then fwdGain p a else 0) +
                  ∑ i : Fin rest.length, (if rest[i.1] ∈ C then fwdGain p rest[i.1] else 0) =
                ∑ i : Fin (rest.length + 1),
                  (if (a :: rest)[i.1] ∈ C then fwdGain p (a :: rest)[i.1] else 0)
              rw [Fin.sum_univ_succ]
              simp only [Fin.val_zero, List.getElem_cons_zero, Fin.val_succ,
                List.getElem_cons_succ]
              congr 1
          exact this (l p) hnodup
        rw [hsum_inter, Finset.mul_sum]
        refine h1.trans (le_of_eq ?_)
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases hmem : (l p)[i.1] ∈ C
        · simp only [hmem, ↓reduceIte, hfwd_getElem p i]
          ring
        · simp [hmem]
      let y : J → ℝ := fun j ↦
        if h : ∃ p : P, j ∈ A.bundle p then
          if h.choose = q then 0 else fwdGain h.choose j
        else 0
      have hy_of_mem : ∀ {p : P} {j : J}, j ∈ A.bundle p →
          y j = if p = q then 0 else fwdGain p j := by
        intro p j hj
        have hex : ∃ r : P, j ∈ A.bundle r := ⟨p, hj⟩
        dsimp only [y]
        rw [dite_eq_left_of_eq_true (eq_true hex)]
        have hpeq : hex.choose = p := A.eq_of_mem_bundle hex.choose_spec hj
        rw [hpeq]
      have hy_of_notMem : ∀ {j : J}, j ∉ A.allocated → y j = 0 := by
        intro j hj
        have hnot : ¬ ∃ r : P, j ∈ A.bundle r := fun ⟨r, hr⟩ ↦
          hj (PartialAllocation.mem_allocated.mpr ⟨r, hr⟩)
        dsimp only [y]
        exact dite_eq_right_of_eq_false (eq_false hnot)
      have hy0 : ∀ j : J, 0 ≤ y j := by
        intro j
        by_cases hj : j ∈ A.allocated
        · obtain ⟨p, hp⟩ := PartialAllocation.mem_allocated.mp hj
          rw [hy_of_mem hp]
          split_ifs
          · exact le_rfl
          · exact hfwd_nonneg p j
        · rw [hy_of_notMem hj]
      have hysum_lt : ∑ j : J, y j < (Fintype.card P : ℝ) := by
        have hsplit : ∑ j : J, y j = ∑ j ∈ A.allocated, y j :=
          (Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ hy_of_notMem hj).symm
        rw [hsplit, A.sum_allocated, ← Finset.add_sum_erase _ _ (Finset.mem_univ q)]
        have hq0 : ∑ j ∈ A.bundle q, y j = 0 :=
          Finset.sum_eq_zero fun j hj ↦ by rw [hy_of_mem hj, ite_eq_left rfl]
        rw [hq0, zero_add]
        have hrest : ∑ p ∈ Finset.univ.erase q, ∑ j ∈ A.bundle p, y j ≤
            ((Finset.univ.erase q).card : ℝ) := by
          calc ∑ p ∈ Finset.univ.erase q, ∑ j ∈ A.bundle p, y j
              = ∑ p ∈ Finset.univ.erase q, ∑ j ∈ A.bundle p, fwdGain p j :=
                Finset.sum_congr rfl fun p hp ↦
                  Finset.sum_congr rfl fun j hj ↦ by
                    rw [hy_of_mem hj, ite_eq_right (Finset.mem_erase.mp hp).1]
            _ = ∑ p ∈ Finset.univ.erase q, fBar (A.bundle p) / 2 :=
                Finset.sum_congr rfl fun p _ ↦ hfwd_sum p
            _ ≤ ∑ _p ∈ Finset.univ.erase q, (1 : ℝ) :=
                Finset.sum_le_sum fun p _ ↦ by linarith [hfBar_le2 (A.bundle p)]
            _ = ((Finset.univ.erase q).card : ℝ) := by simp
        have hcard_lt : ((Finset.univ.erase q).card : ℝ) < (Fintype.card P : ℝ) := by
          have : (Finset.univ.erase q).card < Fintype.card P := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ q), Finset.card_univ]
            have hpos := Fintype.card_pos (α := P)
            omega
          exact_mod_cast this
        linarith
      refine prop_framework hℱ0 fun T hT5 ↦ ⟨y, hy0, hysum_lt, fun D hℱD hTD ↦ ?_⟩
      by_contra hlt1
      have hyD : ∑ j ∈ D, y j < 1 := lt_of_not_ge hlt1
      have hD_small : ∀ x ∈ D, f {x} ≤ 1 := fun x hx ↦
        hbig x (hdown {x} D (Finset.singleton_subset_iff.mpr hx) hℱD)
      obtain ⟨D₁, D₂, hdisj, hunion, hD₁, hD₂⟩ :=
        exists_partition_gt_two hf hmono h0 hD_small (by linarith)
      have hysplit : ∑ j ∈ D₁, y j + ∑ j ∈ D₂, y j = ∑ j ∈ D, y j := by
        rw [← Finset.sum_union hdisj, hunion]
      have hexC : ∃ C : Finset J, C ⊆ D ∧ 2 < f C ∧ ∑ j ∈ C, y j < 1 / 2 := by
        by_cases hle : ∑ j ∈ D₁, y j ≤ ∑ j ∈ D₂, y j
        · exact ⟨D₁, hunion ▸ Finset.subset_union_left, hD₁, by linarith⟩
        · exact ⟨D₂, hunion ▸ Finset.subset_union_right, hD₂, by linarith⟩
      obtain ⟨C, hCD, hC_gt2, hyC_lt⟩ := hexC
      have hℱC : ℱ C := hdown C D hCD hℱD
      let A' := A.replaceBundle q C
      have hA'_feas : A' ∈ feasAllocs := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun r ↦ ?_⟩
        by_cases hrq : r = q
        · subst hrq; rw [A.replaceBundle_self]; exact hℱC
        · rw [A.replaceBundle_of_ne C hrq]
          exact hdown _ _ Finset.sdiff_subset (hA_feas r)
      have hmax_le : A'.fSum fBar ≤ A.fSum fBar := hAmax A' hA'_feas
      have hfBar_C : fBar C = 2 := min_eq_right hC_gt2.le
      have hgain_q : 1 ≤ fBar (A'.bundle q) - fBar (A.bundle q) := by
        rw [A.replaceBundle_self, hfBar_C]
        linarith
      have hloss_others : ∑ p ∈ Finset.univ.erase q, (fBar (A.bundle p) - fBar (A'.bundle p)) ≤
          2 * ∑ j ∈ C, y j := by
        have hstep1 : ∑ p ∈ Finset.univ.erase q, (fBar (A.bundle p) - fBar (A'.bundle p)) ≤
            2 * ∑ p ∈ Finset.univ.erase q, ∑ j ∈ A.bundle p ∩ C, y j := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun p hp ↦ ?_
          have hpq : p ≠ q := (Finset.mem_erase.mp hp).1
          rw [A.replaceBundle_of_ne C hpq]
          have hcong : ∑ j ∈ A.bundle p ∩ C, y j = ∑ j ∈ A.bundle p ∩ C, fwdGain p j :=
            Finset.sum_congr rfl fun j hj ↦ by
              rw [hy_of_mem (Finset.mem_inter.mp hj).1, ite_eq_right hpq]
          rw [hcong]
          exact hfwd_sdiff p C
        have hstep2 : ∑ p ∈ Finset.univ.erase q, ∑ j ∈ A.bundle p ∩ C, y j ≤ ∑ j ∈ C, y j := by
          rw [← Finset.sum_biUnion]
          · refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun j _ _ ↦ hy0 j)
            intro j hj
            obtain ⟨_, _, hjC⟩ := Finset.mem_biUnion.mp hj
            exact (Finset.mem_inter.mp hjC).2
          · intro p₁ _ p₂ _ hne
            exact Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left
              (A.pairwiseDisjoint hne)
        linarith
      have hsum_diff : A'.fSum fBar - A.fSum fBar =
          (fBar (A'.bundle q) - fBar (A.bundle q)) -
            ∑ p ∈ Finset.univ.erase q, (fBar (A.bundle p) - fBar (A'.bundle p)) := by
        have h := A.fSum_replaceBundle fBar q C
        rw [A.replaceBundle_self]
        have hcong : ∑ p ∈ Finset.univ.erase q, (fBar (A.bundle p) - fBar (A'.bundle p)) =
            ∑ p ∈ Finset.univ.erase q, (fBar (A.bundle p) - fBar (A.bundle p \ C)) :=
          Finset.sum_congr rfl fun p hp ↦ by
            rw [A.replaceBundle_of_ne C (Finset.mem_erase.mp hp).1]
        rw [hcong]
        exact h
      linarith

/-- Theorem 1.5 (`th:8`, `main.tex:200-202` & `762-792`), downward-closed set system form: for any
nonempty downward-closed constraint family `ℱ` and identical monotone submodular valuations
(`f ∅ = 0`), the integrality gap of the constrained configuration LP is at most `5`, i.e.,
`optLPConstrained P J f ℱ ≤ 5 * optMinConstrained P J f ℱ`. -/
theorem theorem_integrality_gap_five_downward_closed {P J : Type*} [Fintype P] [Nonempty P]
    [Fintype J] [DecidableEq J] {f : Finset J → ℝ} (hf : IsSubmodular f) (hmono : Monotone f)
    (h0 : f ∅ = 0) {ℱ : Finset J → Prop} (hℱ0 : ℱ ∅)
    (hdown : ∀ S T : Finset J, S ⊆ T → ℱ T → ℱ S) :
    optLPConstrained P J f ℱ ≤ 5 * optMinConstrained P J f ℱ := by
  have hopt_nonneg : 0 ≤ optMinConstrained P J f ℱ := optMinConstrained_nonneg hmono h0 hℱ0
  rcases hopt_nonneg.eq_or_lt with hzero | hpos
  · have hle0 := optLPConstrained_le_zero_of_optMinConstrained_eq_zero hf h0 hℱ0 hdown
      hzero.symm
    rw [← hzero, mul_zero]
    exact hle0
  · let c : ℝ := (optMinConstrained P J f ℱ)⁻¹
    have hc_pos : 0 < c := inv_pos.mpr hpos
    let g : Finset J → ℝ := fun S ↦ c * f S
    have hg_sub : IsSubmodular g := fun A B ↦ by
      dsimp only [g]
      have := mul_le_mul_of_nonneg_left (hf A B) hc_pos.le
      linarith
    have hg_mono : Monotone g := fun A B hAB ↦ mul_le_mul_of_nonneg_left (hmono hAB) hc_pos.le
    have hg_0 : g ∅ = 0 := by simp [g, h0]
    have hg_opt : optMinConstrained P J g ℱ = 1 := by
      rw [optMinConstrained_smul hℱ0 hc_pos]
      exact inv_mul_cancel₀ hpos.ne'
    have hg_lp : optLPConstrained P J g ℱ ≤ 5 :=
      optLPConstrained_le_five_of_optMin_le_one_aux (Fintype.card P) rfl hg_sub hg_mono hg_0
        hℱ0 hdown hg_opt.le
    have hscale : optLPConstrained P J g ℱ = c * optLPConstrained P J f ℱ :=
      optLPConstrained_smul hmono hℱ0 hc_pos
    rw [hscale] at hg_lp
    have hmul := mul_le_mul_of_nonneg_left hg_lp hpos.le
    rw [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul] at hmul
    linarith

/-- Bundle feasibility predicate for the intersection of `k` Mathlib matroids
`M : Fin k → Matroid J` (`main.tex:763`): a bundle `S : Finset J` is feasible iff `(S : Set J)`
is independent in every `M i`. -/
@[expose] def matroidIntersectionFeasible {J : Type*} {k : ℕ} (M : Fin k → Matroid J)
    (S : Finset J) : Prop :=
  ∀ i : Fin k, (M i).Indep (S : Set J)

/-- Theorem 1.5 (`th:8`, `main.tex:200-202` & `762-792`), matroid-intersection form: for identical
monotone submodular valuations (`f ∅ = 0`) subject to `k` matroid constraints
`M : Fin k → Matroid J`, the integrality gap of the configuration LP is at most `5`. -/
theorem theorem_integrality_gap_five_matroids {P J : Type*} [Fintype P] [Nonempty P] [Fintype J]
    [DecidableEq J] {f : Finset J → ℝ} (hf : IsSubmodular f) (hmono : Monotone f) (h0 : f ∅ = 0)
    {k : ℕ} (M : Fin k → Matroid J) :
    optLPConstrained P J f (matroidIntersectionFeasible M) ≤
      5 * optMinConstrained P J f (matroidIntersectionFeasible M) := by
  refine theorem_integrality_gap_five_downward_closed hf hmono h0 ?_ ?_
  · intro i
    simp
  · intro S T hST hT i
    exact (hT i).subset (Finset.coe_subset.mpr hST)

end IntegralityGapFive

end Papers.arxiv_2604_12417
