module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jae Oh Woo, "Rényi stability of $B_h$ sets:
   a two-order phase diagram and sharp deletion principles", arXiv:2609.23922,
   https://arxiv.org/abs/2609.23922. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Additive.ThickHigherSidon
public import Papers.arxiv_2609_23922.CoarseningFibre

import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Data.Finset.Sym

/-!
# Separated-Block Template and Block Constants from Thick $B_{h-1}$ Sets

This module formalizes the thin-$B_h[g]$ counting and asymptotic bounds, the Bose–Chowla block
sequence, the finite block constants $\mathcal{R}^{[g]}_{\alpha,h}(F)$, $\Lambda^{[g]}_h(F)$, and
$\gamma_{h,g}(F)$, their coarsening lower bounds and positivity characterizations, and the
separated-block template $Y^{(q)}_{F,N}$ on $\mathbb{Z}$ from Jae Oh Woo's paper *"Rényi
stability of $B_h$ sets: a two-order phase diagram and sharp deletion principles"*
(`arXiv:2609.23922`).

## Main declarations

* `Papers.arxiv_2609_23922.choose_le_and_card_le_of_isAddSidonOfOrder_Icc`,
  `Papers.arxiv_2609_23922.isLittleO_maxSidonSubcard_of_isLittleO_pow`:
  bounded-interval $B_h[g]$-subset size bounds and $o(|F_i|)$ vanishing density.
* `Papers.arxiv_2609_23922.boseChowla_block_seq_spec`,
  `Papers.arxiv_2609_23922.exists_finite_block_boseChowla`:
  thick $B_{h-1}$ integer sequences with $O_{h,g}(|F_i|^{-1/h})$ vanishing $B_h[g]$-density and
  existence of finite $B_{h-1}$ sets in $\mathbb{Z}_{>0}$ that are not $B_h[g]$.
* `Papers.arxiv_2609_23922.blockMultisetWeight`,
  `Papers.arxiv_2609_23922.splitMomentDeficit`,
  `Papers.arxiv_2609_23922.splitShannonDeficit`,
  `Papers.arxiv_2609_23922.blockDeletionFrac`:
  finite block constants $\mathcal{R}^{[g]}_{\alpha,h}(F)$, $\Lambda^{[g]}_h(F)$, and
  $\gamma_{h,g}(F)$, together with uniform-law identities (`powerSumLoss_uniformFinsetPMF_eq`,
  `listSidonDeficit_one_uniformFinsetPMF_eq`) and coarsening lower bounds and $B_h[g]$ positivity
  equivalences (`excessFibrePowerSum_le_splitMomentDeficit`,
  `excessFibrePowerSum_le_splitShannonDeficit`, `splitMomentDeficit_pos_iff`,
  `splitShannonDeficit_pos_iff`).
* `Papers.arxiv_2609_23922.blockAtom`, `Papers.arxiv_2609_23922.separatedBlockSet`,
  `Papers.arxiv_2609_23922.heavyBlockAtom`, `Papers.arxiv_2609_23922.separatedBlockEmbed`,
  `Papers.arxiv_2609_23922.separatedBlockBasePMF`,
  `Papers.arxiv_2609_23922.separatedBlockPMF`:
  the separated-block set $A_{F,N}$, heavy atom $y = B^{2N+1}$, base-$B$ radix uniqueness
  `eq_of_block_radix_sum_eq`, and template distribution $Y^{(q)}_{F,N}$.

## Source correspondence

* `\label{eq:Rg}`, and `\label{eq:gamma}` of
  `arXiv:2609.23922`.

## Formalization Notes

None.
-/

public section

open Filter Set
open scoped BigOperators ENNReal Topology

namespace Papers.arxiv_2609_23922

/-! ### Thin $B_h[g]$ Subsets and the Bose–Chowla Sequence -/

section ThinSubsetsAndBoseChowla

/-- Counting and root upper bounds for $B_h[g]$ subsets of a finite set
$F \subseteq \{1, \dots, M\} \subset \mathbb{Z}$. -/
theorem choose_le_and_card_le_of_isAddSidonOfOrder_Icc {h g M : ℕ} (hh : 1 ≤ h)
    {F S : Finset ℤ} (hF : ∀ x ∈ F, (1 : ℤ) ≤ x ∧ x ≤ M) (hSF : S ⊆ F)
    (hSidon : Set.IsAddSidonOfOrder (S : Set ℤ) h g) :
    Nat.choose (S.card + h - 1) h ≤ g * h * M ∧
      (S.card : ℝ) ≤ ((g * h * h.factorial * M : ℕ) : ℝ) ^ (1 / (h : ℝ)) :=
  ⟨Finset.choose_add_sub_one_le_of_isAddSidonOfOrder_Icc hh (fun x hx ↦ hF x (hSF hx)) hSidon,
    Finset.card_le_rpow_of_isAddSidonOfOrder_Icc hh (fun x hx ↦ hF x (hSF hx)) hSidon⟩

/-- If $F_i \subseteq \{1, \dots, M_i\} \subset \mathbb{Z}$ satisfies $M_i = o(|F_i|^h)$, then
for every $h \ge 2$ and $g \ge 1$ the largest $B_h[g]$ subset of $F_i$ has size $o(|F_i|)$. -/
theorem isLittleO_maxSidonSubcard_of_isLittleO_pow {h g : ℕ} (hh : 2 ≤ h) (hg : 1 ≤ g)
    {F : ℕ → Finset ℤ} {M : ℕ → ℕ}
    (hFM : ∀ i, ∀ x ∈ F i, (1 : ℤ) ≤ x ∧ x ≤ M i)
    (ho : (fun i ↦ (M i : ℝ)) =o[Filter.atTop] (fun i ↦ ((F i).card : ℝ) ^ h)) :
    (fun i ↦ (maxSidonSubcard h g (F i) : ℝ)) =o[Filter.atTop] (fun i ↦ ((F i).card : ℝ)) := by
  rw [Asymptotics.isLittleO_iff]; intro c hc
  let K : ℝ := ((g * h * h.factorial : ℕ) : ℝ)
  have hK_pos : 0 < K :=
    Nat.cast_pos.mpr (Nat.mul_pos (Nat.mul_pos hg (by omega)) (Nat.factorial_pos h))
  filter_upwards [ho.bound (div_pos (pow_pos hc h) hK_pos)] with i hi
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (pow_nonneg (Nat.cast_nonneg _) h)] at hi
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
  obtain ⟨S, hSF, hSidon, hScard⟩ := exists_subset_isAddSidonOfOrder_card_eq h hg (F i)
  have hpow_nat := Finset.card_pow_le_of_isAddSidonOfOrder_Icc (by omega : 1 ≤ h)
    (fun x hx ↦ hFM i x (hSF hx)) hSidon
  rw [hScard] at hpow_nat
  have hpow_real : ((maxSidonSubcard h g (F i) : ℝ)) ^ h ≤ K * (M i : ℝ) := by
    dsimp only [K]; exact_mod_cast hpow_nat
  have hpow_le : ((maxSidonSubcard h g (F i) : ℝ)) ^ h ≤ (c * ((F i).card : ℝ)) ^ h :=
    hpow_real.trans ((mul_le_mul_of_nonneg_left hi hK_pos.le).trans_eq
      (by rw [← mul_assoc, mul_div_cancel₀ _ hK_pos.ne', mul_pow]))
  exact (pow_le_pow_iff_left₀ (Nat.cast_nonneg _) (by positivity) (by omega : h ≠ 0)).mp hpow_le

/-- Explicit $O_{h,g}(|F^{(h)}_i|^{-1/h})$ bound on the $B_h[g]$-density along
`Int.boseChowlaSeq h`. -/
theorem maxSidonSubcard_div_card_boseChowlaSeq_le {h g : ℕ} (hh : 2 ≤ h) (hg : 1 ≤ g) :
    ∃ C > (0 : ℝ), ∀ i : ℕ,
      (maxSidonSubcard h g (Int.boseChowlaSeq h i) : ℝ) /
          ((Int.boseChowlaSeq h i).card : ℝ) ≤
        C * ((Int.boseChowlaSeq h i).card : ℝ) ^ (-(1 / (h : ℝ))) := by
  let C : ℝ := ((g * h * h.factorial : ℕ) : ℝ) ^ (1 / (h : ℝ))
  have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast (by omega : 0 < h)
  have hC_pos : 0 < C := Real.rpow_pos_of_pos
    (Nat.cast_pos.mpr (Nat.mul_pos (Nat.mul_pos hg (by omega)) (Nat.factorial_pos h))) _
  refine ⟨C, hC_pos, fun i ↦ ?_⟩
  let N : ℕ := (Int.boseChowlaSeq h i).card
  rcases Nat.eq_zero_or_pos N with hN0 | hN_pos
  · have hN_real : ((Int.boseChowlaSeq h i).card : ℝ) = 0 := by exact_mod_cast hN0
    rw [hN_real, div_zero, Real.zero_rpow (neg_ne_zero.mpr (one_div_ne_zero hh_pos.ne')), mul_zero]
  · obtain ⟨S, hSF, hSidon, hScard⟩ :=
      exists_subset_isAddSidonOfOrder_card_eq h hg (Int.boseChowlaSeq h i)
    obtain ⟨M, hM_le, hIcc⟩ := Int.mem_boseChowlaSeq_Icc hh i
    have hbound := Finset.card_le_rpow_of_isAddSidonOfOrder_Icc (by omega : 1 ≤ h)
      (fun x hx ↦ hIcc x (hSF hx)) hSidon
    rw [hScard] at hbound
    have hNr_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
    have hM_rpow : ((g * h * h.factorial * M : ℕ) : ℝ) ^ (1 / (h : ℝ)) ≤
        C * (N : ℝ) ^ (((h - 1 : ℕ) : ℝ) * (1 / (h : ℝ))) := by
      have hmul_real : ((g * h * h.factorial * M : ℕ) : ℝ) ≤
          ((g * h * h.factorial : ℕ) : ℝ) * (N : ℝ) ^ ((h - 1 : ℕ) : ℝ) := by
        have h1 : ((g * h * h.factorial * M : ℕ) : ℝ) ≤
            ((g * h * h.factorial * N ^ (h - 1) : ℕ) : ℝ) :=
          Nat.cast_le.mpr (Nat.mul_le_mul_left _ hM_le)
        simpa [Real.rpow_natCast] using h1
      have hr1 := Real.rpow_le_rpow (by positivity) hmul_real (by positivity : (0 : ℝ) ≤ 1 / h)
      rwa [Real.mul_rpow (Nat.cast_nonneg _) (by positivity),
        ← Real.rpow_mul (Nat.cast_nonneg _)] at hr1
    have hexp : (N : ℝ) ^ (((h - 1 : ℕ) : ℝ) * (1 / (h : ℝ))) / (N : ℝ) =
        (N : ℝ) ^ (-(1 / (h : ℝ))) := by
      conv_lhs => arg 2; rw [← Real.rpow_one (N : ℝ)]
      rw [← Real.rpow_sub hNr_pos, Nat.cast_sub (by omega : 1 ≤ h), Nat.cast_one]
      congr 1; field_simp [hh_pos.ne']; ring
    rw [← hexp, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (hbound.trans hM_rpow) hNr_pos.le

/-- Vanishing $B_h[g]$-density `b_{h,g}(F^{(h)}_i) / |F^{(h)}_i| → 0` along
`Int.boseChowlaSeq h`. -/
theorem tendsto_maxSidonSubcard_div_card_boseChowlaSeq {h g : ℕ} (hh : 2 ≤ h) (hg : 1 ≤ g) :
    Filter.Tendsto
      (fun i ↦ (maxSidonSubcard h g (Int.boseChowlaSeq h i) : ℝ) /
        ((Int.boseChowlaSeq h i).card : ℝ))
      Filter.atTop (nhds 0) :=
  Int.tendsto_subcard_div_card_boseChowlaSeq hh hg
    (fun i ↦ maxSidonSubcard h g (Int.boseChowlaSeq h i))
    (fun i ↦ exists_subset_isAddSidonOfOrder_card_eq h hg (Int.boseChowlaSeq h i))

/-- Existence of a finite subset $F \subset \mathbb{Z}_{>0}$ bounded by $M$ that is an additive
$B_{h-1}$ set but not an additive $B_h[g]$ set. -/
theorem exists_finite_block_boseChowla {h g : ℕ} (hh : 2 ≤ h) (hg : 1 ≤ g) :
    ∃ (F : Finset ℤ) (M : ℕ),
      F.Nonempty ∧ (∀ x ∈ F, (1 : ℤ) ≤ x ∧ x ≤ M) ∧
      Set.IsAddSidonOfOrder (F : Set ℤ) (h - 1) 1 ∧
      ¬ Set.IsAddSidonOfOrder (F : Set ℤ) h g := by
  obtain ⟨i, hnot⟩ := Int.exists_not_isAddSidonOfOrder_boseChowlaSeq hh hg
  obtain ⟨M, _, hIcc⟩ := Int.mem_boseChowlaSeq_Icc hh i
  have hne : (Int.boseChowlaSeq h i).Nonempty := Finset.nonempty_iff_ne_empty.mpr fun h_emp ↦
    hnot (by rw [h_emp, Finset.coe_empty]; exact Set.isAddSidonOfOrder_empty (by omega : 1 ≤ h))
  exact ⟨Int.boseChowlaSeq h i, M, hne, hIcc, Int.isAddSidonOfOrder_boseChowlaSeq hh i, hnot⟩

/-- Complete Bose–Chowla block-sequence package: positive integer support, $B_{h-1}$ property,
diverging size, polynomial diameter $M_i \le |F_i|^{h-1}$, explicit $O_{h,g}(|F_i|^{-1/h})$ rate,
and vanishing $B_h[g]$-density. -/
theorem boseChowla_block_seq_spec {h g : ℕ} (hh : 2 ≤ h) (hg : 1 ≤ g) :
    (∀ i x, x ∈ Int.boseChowlaSeq h i → (1 : ℤ) ≤ x) ∧
    (∀ i, Set.IsAddSidonOfOrder (Int.boseChowlaSeq h i : Set ℤ) (h - 1) 1) ∧
    Filter.Tendsto (fun i ↦ (Int.boseChowlaSeq h i).card) Filter.atTop Filter.atTop ∧
    (∀ i, ∃ M : ℕ, M ≤ (Int.boseChowlaSeq h i).card ^ (h - 1) ∧
      ∀ x ∈ Int.boseChowlaSeq h i, (1 : ℤ) ≤ x ∧ x ≤ M) ∧
    (∃ C > (0 : ℝ), ∀ i : ℕ,
      (maxSidonSubcard h g (Int.boseChowlaSeq h i) : ℝ) /
          ((Int.boseChowlaSeq h i).card : ℝ) ≤
        C * ((Int.boseChowlaSeq h i).card : ℝ) ^ (-(1 / (h : ℝ)))) ∧
    Filter.Tendsto
      (fun i ↦ (maxSidonSubcard h g (Int.boseChowlaSeq h i) : ℝ) /
        ((Int.boseChowlaSeq h i).card : ℝ))
      Filter.atTop (nhds 0) :=
  ⟨fun i x hx ↦ by obtain ⟨_, _, hIcc⟩ := Int.mem_boseChowlaSeq_Icc hh i; exact (hIcc x hx).1,
    Int.isAddSidonOfOrder_boseChowlaSeq hh, Int.tendsto_card_boseChowlaSeq hh,
    Int.mem_boseChowlaSeq_Icc hh, maxSidonSubcard_div_card_boseChowlaSeq_le hh hg,
    tendsto_maxSidonSubcard_div_card_boseChowlaSeq hh hg⟩

end ThinSubsetsAndBoseChowla

/-! ### Finite Block Constants and Coarsening Lower Bounds -/

section BlockConstants

/-- Unnormalized ordered-realization weight $\nu_u \mathbf{1}_{u \subseteq F}$ on `Sym G h`
attached to a finite subset `F : Finset G`. -/
noncomputable def blockMultisetWeight (h : ℕ) {G : Type*} (F : Finset G) : Sym G h → ℝ :=
  Set.indicator { u : Sym G h | ∀ a ∈ u, a ∈ F } (fun u ↦ (tupleMultiplicity u : ℝ))

/-- Definitional unfolding of `blockMultisetWeight`. -/
theorem blockMultisetWeight_def (h : ℕ) {G : Type*} (F : Finset G) :
    blockMultisetWeight h F =
      Set.indicator { u : Sym G h | ∀ a ∈ u, a ∈ F } (fun u ↦ (tupleMultiplicity u : ℝ)) := by rfl

@[simp, grind =]
theorem blockMultisetWeight_apply (h : ℕ) {G : Type*} (F : Finset G) (u : Sym G h) :
    blockMultisetWeight h F u =
      Set.indicator { u : Sym G h | ∀ a ∈ u, a ∈ F } (fun u ↦ (tupleMultiplicity u : ℝ)) u := by
  rfl

theorem blockMultisetWeight_eq_ite {G : Type*} [DecidableEq G] (h : ℕ) (F : Finset G) :
    blockMultisetWeight h F =
      fun u : Sym G h ↦ if u ∈ F.sym h then (tupleMultiplicity u : ℝ) else 0 := by
  ext u; rw [blockMultisetWeight_apply]
  by_cases hu : u ∈ F.sym h
  · rw [ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot hu),
      Set.indicator_of_mem (Finset.mem_sym_iff.mp hu)]
  · rw [ite_eq_right_iff.mpr fun hm ↦ False.elim (hu hm),
      Set.indicator_of_notMem fun hall ↦ hu (Finset.mem_sym_iff.mpr hall)]

/-- The $g$-split moment deficit $\mathcal{R}^{[g]}_{\alpha,h}(F)$ of a finite set `F : Finset G`:
$$\inf_{\chi : \mathrm{Sym}\,G\,h \to \mathrm{Fin}\,g}
  \Bigl|\sum_{u \in \mathcal{U}_h(F)} \nu_u^\alpha -
    \sum_{(z, c)} \Bigl(\sum_{\substack{u \in \mathcal{U}_h(F) \\ s(u)=z,\ \chi(u)=c}}
      \nu_u\Bigr)^\alpha\Bigr|.$$ -/
noncomputable def splitMomentDeficit (g : ℕ) (α : ℝ) (h : ℕ) {G : Type*} [AddCommMonoid G]
    (F : Finset G) : ℝ := by
  classical
  exact sInf { r : ℝ | ∃ χ : Sym G h → Fin g,
    r = |(∑ u ∈ F.sym h, (tupleMultiplicity u : ℝ) ^ α) -
      ∑ zc ∈ (F.sym h).image (fun u ↦ (symSum h u, χ u)),
        (∑ u ∈ F.sym h with symSum h u = zc.1 ∧ χ u = zc.2,
          (tupleMultiplicity u : ℝ)) ^ α| }

/-- Explicit finite-sum representation of `splitMomentDeficit`. -/
theorem splitMomentDeficit_def {G : Type*} [AddCommMonoid G] [DecidableEq G]
    (g : ℕ) (α : ℝ) (h : ℕ) (F : Finset G) :
    splitMomentDeficit g α h F =
      sInf { r : ℝ | ∃ χ : Sym G h → Fin g,
        r = |(∑ u ∈ F.sym h, (tupleMultiplicity u : ℝ) ^ α) -
          ∑ zc ∈ (F.sym h).image (fun u ↦ (symSum h u, χ u)),
            (∑ u ∈ F.sym h with symSum h u = zc.1 ∧ χ u = zc.2,
              (tupleMultiplicity u : ℝ)) ^ α| } := by
  unfold splitMomentDeficit
  obtain rfl : ‹DecidableEq G› = Classical.decEq G := Subsingleton.elim _ _; rfl

/-- The $g$-split Shannon deficit $\Lambda^{[g]}_h(F)$ of a finite set `F : Finset G`:
$$\inf_{\chi : \mathrm{Sym}\,G\,h \to \mathrm{Fin}\,g}
  \sum_{u \in \mathcal{U}_h(F)} \nu_u \log \frac{\nu_{s(u),\chi(u)}}{\nu_u}.$$ -/
noncomputable def splitShannonDeficit (g h : ℕ) {G : Type*} [AddCommMonoid G]
    (F : Finset G) : ℝ := by
  classical
  exact sInf { r : ℝ | ∃ χ : Sym G h → Fin g,
    r = ∑ u ∈ F.sym h, (tupleMultiplicity u : ℝ) *
      Real.log ((∑ u' ∈ F.sym h with symSum h u' = symSum h u ∧ χ u' = χ u,
        (tupleMultiplicity u' : ℝ)) / (tupleMultiplicity u : ℝ)) }

/-- Explicit finite-sum representation of `splitShannonDeficit`. -/
theorem splitShannonDeficit_def {G : Type*} [AddCommMonoid G] [DecidableEq G]
    (g h : ℕ) (F : Finset G) :
    splitShannonDeficit g h F =
      sInf { r : ℝ | ∃ χ : Sym G h → Fin g,
        r = ∑ u ∈ F.sym h, (tupleMultiplicity u : ℝ) *
          Real.log ((∑ u' ∈ F.sym h with symSum h u' = symSum h u ∧ χ u' = χ u,
            (tupleMultiplicity u' : ℝ)) / (tupleMultiplicity u : ℝ)) } := by
  unfold splitShannonDeficit
  obtain rfl : ‹DecidableEq G› = Classical.decEq G := Subsingleton.elim _ _; rfl

/-- The finite-block $B_h[g]$-deletion fraction $\gamma_{h,g}(F) = 1 - b_{h,g}(F) / |F|$. -/
noncomputable def blockDeletionFrac (h g : ℕ) {G : Type*} [AddCommMonoid G] (F : Finset G) :
    ℝ :=
  1 - (maxSidonSubcard h g F : ℝ) / F.card

/-- Definitional unfolding of `blockDeletionFrac`. -/
theorem blockDeletionFrac_def (h g : ℕ) {G : Type*} [AddCommMonoid G] (F : Finset G) :
    blockDeletionFrac h g F = 1 - (maxSidonSubcard h g F : ℝ) / F.card := by rfl

@[simp]
theorem sidonDeletionCost_uniformFinsetPMF_eq_blockDeletionFrac (g h : ℕ)
    {G : Type*} [AddCommMonoid G] (F : Finset G) (hF : F.Nonempty) :
    sidonDeletionCost g h (uniformFinsetPMF F hF) = blockDeletionFrac h g F :=
  sidonDeletionCost_uniformFinsetPMF g h F hF

theorem blockDeletionFrac_nonneg (h g : ℕ) {G : Type*} [AddCommMonoid G] (F : Finset G) :
    0 ≤ blockDeletionFrac h g F := by
  rw [blockDeletionFrac_def]; rcases F.eq_empty_or_nonempty with rfl | hF
  · simp
  · exact sub_nonneg.mpr ((div_le_one (Nat.cast_pos.mpr hF.card_pos)).mpr
      (Nat.cast_le.mpr (maxSidonSubcard_le_card h g F)))

theorem blockDeletionFrac_le_one (h g : ℕ) {G : Type*} [AddCommMonoid G] (F : Finset G) :
    blockDeletionFrac h g F ≤ 1 := by
  rw [blockDeletionFrac_def, sub_le_self_iff]; positivity

theorem blockDeletionFrac_pos_iff_not_isAddSidonOfOrder {h g : ℕ} (hg : 1 ≤ g)
    {G : Type*} [AddCommMonoid G] {F : Finset G} (hF : F.Nonempty) :
    0 < blockDeletionFrac h g F ↔ ¬ Set.IsAddSidonOfOrder (F : Set G) h g := by
  rw [blockDeletionFrac_def, sub_pos, div_lt_one (Nat.cast_pos.mpr hF.card_pos), Nat.cast_lt]
  refine ⟨fun hlt hSidon ↦ hlt.not_ge (le_maxSidonSubcard Finset.Subset.rfl hSidon), fun hnot ↦ ?_⟩
  refine lt_of_le_of_ne (maxSidonSubcard_le_card h g F) fun heq ↦ hnot ?_
  obtain ⟨B, hBF, hBSidon, hBcard⟩ := exists_subset_isAddSidonOfOrder_card_eq h hg F
  obtain rfl : B = F := Finset.eq_of_subset_of_card_le hBF (by omega)
  exact hBSidon

private lemma splitShannonTerm_nonneg {G : Type*} [AddCommMonoid G] [DecidableEq G]
    {g h : ℕ} (F : Finset G) (χ : Sym G h → Fin g) {u : Sym G h} (hu : u ∈ F.sym h)
    {z : G} (hz : symSum h u = z) :
    0 ≤ (tupleMultiplicity u : ℝ) *
      Real.log ((∑ u' ∈ F.sym h with symSum h u' = z ∧ χ u' = χ u,
        (tupleMultiplicity u' : ℝ)) / (tupleMultiplicity u : ℝ)) := by
  refine mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg ?_)
  rw [one_le_div (Nat.cast_pos.mpr (tupleMultiplicity_pos u))]
  exact Finset.single_le_sum (f := fun u' ↦ (tupleMultiplicity u' : ℝ))
    (fun _ _ ↦ Nat.cast_nonneg _) (Finset.mem_filter.mpr ⟨hu, hz, rfl⟩)

private lemma mul_sInf_image_of_nonneg {ι : Type*} (c : ℝ) (hc : 0 ≤ c) (f : ι → ℝ)
    (hf : ∀ i, 0 ≤ f i) :
    c * sInf { r : ℝ | ∃ i, r = f i } = sInf { r : ℝ | ∃ i, r = c * f i } := by
  by_cases hne : Nonempty ι
  · obtain ⟨i₀⟩ := hne
    rcases eq_or_lt_of_le hc with rfl | hc_pos
    · simp only [zero_mul]; symm
      exact le_antisymm
        (csInf_le ⟨0, by rintro _ ⟨_, rfl⟩; exact le_rfl⟩ ⟨i₀, rfl⟩)
        (le_csInf ⟨0, i₀, rfl⟩ (by rintro _ ⟨_, rfl⟩; exact le_rfl))
    · refine le_antisymm ?_ ?_
      · refine le_csInf ⟨c * f i₀, i₀, rfl⟩ ?_
        rintro _ ⟨i, rfl⟩
        exact mul_le_mul_of_nonneg_left
          (csInf_le ⟨0, by rintro _ ⟨j, rfl⟩; exact hf j⟩ ⟨i, rfl⟩) hc_pos.le
      · rw [← div_le_iff₀' hc_pos]
        refine le_csInf ⟨f i₀, i₀, rfl⟩ ?_
        rintro _ ⟨i, rfl⟩
        rw [div_le_iff₀' hc_pos]
        exact csInf_le ⟨0, by rintro _ ⟨j, rfl⟩; exact mul_nonneg hc_pos.le (hf j)⟩ ⟨i, rfl⟩
  · have : IsEmpty ι := not_nonempty_iff.mp hne
    have h1 : { r : ℝ | ∃ i : ι, r = f i } = ∅ :=
      Set.eq_empty_of_forall_notMem fun _ ⟨i, _⟩ ↦ IsEmpty.false i
    have h2 : { r : ℝ | ∃ i : ι, r = c * f i } = ∅ :=
      Set.eq_empty_of_forall_notMem fun _ ⟨i, _⟩ ↦ IsEmpty.false i
    rw [h1, h2, Real.sInf_empty, mul_zero]

private lemma multisetLaw_uniformFinsetPMF_toReal {G : Type*} [DecidableEq G]
    (F : Finset G) (hF : F.Nonempty) (h : ℕ) (u : Sym G h) :
    (multisetLaw (uniformFinsetPMF F hF) h u).toReal =
      if u ∈ F.sym h then (tupleMultiplicity u : ℝ) / (F.card : ℝ) ^ h else 0 := by
  rw [multisetLaw_apply]; by_cases hu : u ∈ F.sym h
  · rw [ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot hu)]
    have hmap : (u : Multiset G).map (uniformFinsetPMF F hF) =
        Multiset.replicate h (F.card : ℝ≥0∞)⁻¹ := by
      have hconst : ∀ a ∈ (u : Multiset G),
          uniformFinsetPMF F hF a = (F.card : ℝ≥0∞)⁻¹ := fun a ha ↦ by
        rw [uniformFinsetPMF_apply, Set.indicator_of_mem]
        exact Finset.mem_coe.mpr (Finset.mem_sym_iff.mp hu a (Sym.mem_coe.mp ha))
      rw [Multiset.map_congr rfl hconst, Multiset.map_const', Sym.card_coe]
    rw [hmap, Multiset.prod_replicate, ENNReal.toReal_mul, ENNReal.toReal_natCast,
      ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_natCast, inv_pow, div_eq_mul_inv]
  · rw [ite_eq_right_iff.mpr fun hm ↦ False.elim (hu hm)]
    have hnot : ¬ ∀ a ∈ u, a ∈ F := fun hall ↦ hu (Finset.mem_sym_iff.mpr hall)
    push Not at hnot; obtain ⟨a, hau, haF⟩ := hnot
    have hprod0 : ((u : Multiset G).map (uniformFinsetPMF F hF)).prod = 0 :=
      Multiset.prod_eq_zero (Multiset.mem_map.mpr ⟨a, Sym.mem_coe.mpr hau, by
        rw [uniformFinsetPMF_apply, Set.indicator_of_notMem (Finset.mem_coe.not.mpr haF)]⟩)
    rw [hprod0, mul_zero, ENNReal.toReal_zero]

private lemma map_multisetLaw_uniformFinsetPMF_toReal {G Z : Type*} [DecidableEq G]
    [DecidableEq Z] (F : Finset G) (hF : F.Nonempty) (h : ℕ) (π : Sym G h → Z) (z : Z) :
    (((multisetLaw (uniformFinsetPMF F hF) h).map π) z).toReal =
      (∑ u ∈ F.sym h with π u = z, (tupleMultiplicity u : ℝ)) / (F.card : ℝ) ^ h := by
  have hmap_eq : ((multisetLaw (uniformFinsetPMF F hF) h).map π) z =
      ∑ u ∈ F.sym h with π u = z, multisetLaw (uniformFinsetPMF F hF) h u := by
    rw [PMF.map_apply]
    refine (tsum_eq_sum (s := (F.sym h).filter fun u ↦ π u = z) fun u hu ↦ ?_).trans
      (Finset.sum_congr rfl fun u hu ↦ ?_)
    · rw [Finset.mem_filter] at hu
      split_ifs with hπ
      · have huF : u ∉ F.sym h := fun hm ↦ hu ⟨hm, hπ.symm⟩
        have hnot : u ∉ (multisetLaw (uniformFinsetPMF F hF) h).support := by
          rw [mem_support_multisetLaw_iff, support_uniformFinsetPMF]
          exact fun hall ↦ huF (Finset.mem_sym_iff.mpr fun a ha ↦ Finset.mem_coe.mp (hall a ha))
        exact (PMF.apply_eq_zero_iff _ u).mpr hnot
      · rfl
    · split_ifs with hπ
      · rfl
      · exact False.elim (hπ (Finset.mem_filter.mp hu).2.symm)
  rw [hmap_eq, ENNReal.toReal_sum fun u _ ↦ (multisetLaw _ h).apply_ne_top u, Finset.sum_div]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  rw [multisetLaw_uniformFinsetPMF_toReal F hF h u,
    ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot (Finset.mem_filter.mp hu).1)]

/-- Exact scaling relation between `splitMomentDeficit` and `powerSumLoss` of the uniform
distribution on a nonempty finite set `F`. -/
theorem splitMomentDeficit_eq_mul_powerSumLoss (g : ℕ) {α : ℝ} (hα : 0 < α) (h : ℕ)
    {G : Type*} [AddCommMonoid G] (F : Finset G) (hF : F.Nonempty) :
    splitMomentDeficit g α h F =
      (F.card : ℝ) ^ ((h : ℝ) * α) *
        powerSumLoss g α (symSum h) (uniformFinsetPMF F hF) := by
  classical
  let X := uniformFinsetPMF F hF
  have hn_pos : (0 : ℝ) < F.card := Nat.cast_pos.mpr hF.card_pos
  have hscale_pos : 0 < (F.card : ℝ) ^ ((h : ℝ) * α) := Real.rpow_pos_of_pos hn_pos _
  have hpow_n : ((F.card : ℝ) ^ h) ^ α = (F.card : ℝ) ^ ((h : ℝ) * α) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]
  have hM_U : realRenyiMoment α (multisetLaw X h) =
      (∑ u ∈ F.sym h, (tupleMultiplicity u : ℝ) ^ α) / (F.card : ℝ) ^ ((h : ℝ) * α) := by
    have hmom_eq : renyiMoment α (multisetLaw X h) =
        ∑ u ∈ F.sym h, multisetLaw X h u ^ α := by
      rw [renyiMoment_def]; refine tsum_eq_sum fun u hu ↦ ?_
      have h0 : multisetLaw X h u = 0 := ((ENNReal.toReal_eq_zero_iff _).mp
        (by rw [multisetLaw_uniformFinsetPMF_toReal F hF h u,
          ite_eq_right_iff.mpr fun hm ↦ False.elim (hu hm)])).resolve_right
        ((multisetLaw X h).apply_ne_top u)
      rw [h0, ENNReal.zero_rpow_of_pos hα]
    rw [realRenyiMoment_def, hmom_eq,
      ENNReal.toReal_sum fun u _ ↦ ENNReal.rpow_ne_top_of_nonneg hα.le
        ((multisetLaw X h).apply_ne_top u), Finset.sum_div]
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    rw [← ENNReal.toReal_rpow, multisetLaw_uniformFinsetPMF_toReal F hF h u,
      ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot hu),
      Real.div_rpow (Nat.cast_nonneg _) (pow_nonneg hn_pos.le h), hpow_n]
  have hM_map : ∀ χ : Sym G h → Fin g,
      realRenyiMoment α ((multisetLaw X h).map (fun u ↦ (symSum h u, χ u))) =
        (∑ zc ∈ (F.sym h).image (fun u ↦ (symSum h u, χ u)),
          (∑ u ∈ F.sym h with symSum h u = zc.1 ∧ χ u = zc.2,
            (tupleMultiplicity u : ℝ)) ^ α) / (F.card : ℝ) ^ ((h : ℝ) * α) := by
    intro χ; let π : Sym G h → G × Fin g := fun u ↦ (symSum h u, χ u)
    have hmom_eq : renyiMoment α ((multisetLaw X h).map π) =
        ∑ zc ∈ (F.sym h).image π, ((multisetLaw X h).map π zc) ^ α := by
      rw [renyiMoment_def]; refine tsum_eq_sum fun zc hzc ↦ ?_
      have htr0 : (((multisetLaw X h).map π) zc).toReal = 0 := by
        rw [map_multisetLaw_uniformFinsetPMF_toReal F hF h π zc,
          Finset.sum_eq_zero fun u hu ↦ False.elim (hzc (Finset.mem_image.mpr
            ⟨u, (Finset.mem_filter.mp hu).1, (Finset.mem_filter.mp hu).2⟩)), zero_div]
      have h0 : ((multisetLaw X h).map π zc) = 0 :=
        ((ENNReal.toReal_eq_zero_iff _).mp htr0).resolve_right
          (((multisetLaw X h).map π).apply_ne_top zc)
      rw [h0, ENNReal.zero_rpow_of_pos hα]
    rw [realRenyiMoment_def, hmom_eq,
      ENNReal.toReal_sum fun zc _ ↦ ENNReal.rpow_ne_top_of_nonneg hα.le
        (((multisetLaw X h).map π).apply_ne_top zc), Finset.sum_div]
    refine Finset.sum_congr rfl fun zc _ ↦ ?_
    rw [← ENNReal.toReal_rpow, map_multisetLaw_uniformFinsetPMF_toReal F hF h π zc,
      Real.div_rpow (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _) (pow_nonneg hn_pos.le h),
      hpow_n]
    simp only [π, Prod.ext_iff]
  rw [powerSumLoss_def, mul_sInf_image_of_nonneg _ hscale_pos.le _ (fun _ ↦ abs_nonneg _),
    splitMomentDeficit_def]
  congr 1; ext r; refine exists_congr fun χ ↦ ?_
  rw [hM_U, hM_map χ, ← sub_div, abs_div, abs_of_pos hscale_pos, mul_div_cancel₀ _ hscale_pos.ne']

/-- Uniform-law `powerSumLoss` expressed via `splitMomentDeficit`. -/
theorem powerSumLoss_uniformFinsetPMF_eq (g : ℕ) {α : ℝ} (hα : 0 < α) (h : ℕ)
    {G : Type*} [AddCommMonoid G] (F : Finset G) (hF : F.Nonempty) :
    powerSumLoss g α (symSum h) (uniformFinsetPMF F hF) =
      splitMomentDeficit g α h F / (F.card : ℝ) ^ ((h : ℝ) * α) := by
  have hscale_ne : ((F.card : ℝ) ^ ((h : ℝ) * α)) ≠ 0 :=
    (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hF.card_pos) _).ne'
  rw [splitMomentDeficit_eq_mul_powerSumLoss g hα h F hF, mul_div_cancel_left₀ _ hscale_ne]

/-- Uniform-law Shannon $g$-list deficit `listSidonDeficit g 1 h` expressed via
`splitShannonDeficit`. -/
theorem listSidonDeficit_one_uniformFinsetPMF_eq (g h : ℕ)
    {G : Type*} [AddCommMonoid G] (F : Finset G) (hF : F.Nonempty) :
    listSidonDeficit g 1 h (uniformFinsetPMF F hF) =
      splitShannonDeficit g h F / (F.card : ℝ) ^ h := by
  classical
  let X := uniformFinsetPMF F hF
  let q := multisetLaw X h
  have hnh_pos : (0 : ℝ) < (F.card : ℝ) ^ h := pow_pos (Nat.cast_pos.mpr hF.card_pos) h
  have hX_ent_ne_top : InformationTheory.pmfShannonEntropy X ≠ ⊤ := by
    have hfin : InformationTheory.pmfShannonEntropy X =
        ∑ a ∈ F, ENNReal.ofReal (-(X a).toReal * Real.log (X a).toReal) := by
      rw [InformationTheory.pmfShannonEntropy_def]; refine tsum_eq_sum fun a ha ↦ ?_
      have h0 : X a = 0 := by
        rw [uniformFinsetPMF_apply, Set.indicator_of_notMem (Finset.mem_coe.not.mpr ha)]
      simp [h0]
    rw [hfin]; exact ENNReal.sum_ne_top.mpr fun _ _ ↦ ENNReal.ofReal_ne_top
  have hq_ent_ne_top : InformationTheory.pmfShannonEntropy q ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top h) hX_ent_ne_top)
      (pmfShannonEntropy_multisetLaw_le_mul X h)
  have hdef_χ : ∀ χ : Sym G h → Fin g,
      renyiDeficit 1 (fun u ↦ (symSum h u, χ u)) X =
        ((F.card : ℝ) ^ h)⁻¹ *
          ∑ u ∈ F.sym h, (tupleMultiplicity u : ℝ) *
            Real.log ((∑ u' ∈ F.sym h with symSum h u' = symSum h u ∧ χ u' = χ u,
              (tupleMultiplicity u' : ℝ)) / (tupleMultiplicity u : ℝ)) := by
    intro χ; let π : Sym G h → G × Fin g := fun u ↦ (symSum h u, χ u)
    have hmap_ne_top : InformationTheory.pmfShannonEntropy (q.map π) ≠ ⊤ :=
      ne_top_of_le_ne_top hq_ent_ne_top (pmfShannonEntropy_map_le q π)
    have hchain := pmfShannonEntropy_eq_add_cond q π
    have hcond_fin : (∑' u : Sym G h,
        ENNReal.ofReal ((q u).toReal * Real.log (((q.map π) (π u)).toReal / (q u).toReal))) =
        ENNReal.ofReal (∑ u ∈ F.sym h,
          (q u).toReal * Real.log (((q.map π) (π u)).toReal / (q u).toReal)) := by
      refine (tsum_eq_sum fun u hu ↦ ?_).trans
        (ENNReal.ofReal_sum_of_nonneg fun u _ ↦ condEntropyTerm_nonneg q π u).symm
      have hqu0 : (q u).toReal = 0 := by
        rw [multisetLaw_uniformFinsetPMF_toReal F hF h u,
          ite_eq_right_iff.mpr fun hm ↦ False.elim (hu hm)]
      simp [hqu0]
    rw [hcond_fin] at hchain
    have htoReal := congrArg ENNReal.toReal hchain
    rw [ENNReal.toReal_add hmap_ne_top ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (Finset.sum_nonneg fun u _ ↦ condEntropyTerm_nonneg q π u)] at htoReal
    have hsub : renyiDeficit 1 π X =
        ∑ u ∈ F.sym h, (q u).toReal * Real.log (((q.map π) (π u)).toReal / (q u).toReal) := by
      rw [renyiDeficit_def, renyiEntropy_one, renyiEntropy_one]
      change (InformationTheory.pmfShannonEntropy q).toReal -
        (InformationTheory.pmfShannonEntropy (q.map π)).toReal = _; linarith
    rw [hsub, Finset.mul_sum]; refine Finset.sum_congr rfl fun u hu ↦ ?_
    rw [multisetLaw_uniformFinsetPMF_toReal F hF h u,
      ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot hu),
      map_multisetLaw_uniformFinsetPMF_toReal F hF h π (π u),
      div_div_div_cancel_right₀ hnh_pos.ne']
    simp only [π, Prod.ext_iff, div_eq_mul_inv]; ring
  rw [listSidonDeficit_def, listDeficit_def, splitShannonDeficit_def, div_eq_inv_mul,
    mul_sInf_image_of_nonneg _ (inv_nonneg.mpr hnh_pos.le) _
      (fun χ ↦ Finset.sum_nonneg fun u hu ↦ splitShannonTerm_nonneg F χ hu rfl)]
  congr 1; ext r; exact exists_congr fun χ ↦ by rw [hdef_χ χ]

private def symMemEquiv {G : Type*} [DecidableEq G] (h : ℕ) (F : Finset G) :
    { u : Sym G h // ∀ a ∈ u, a ∈ F } ≃ F.sym h where
  toFun u := ⟨u.1, Finset.mem_sym_iff.mpr u.2⟩
  invFun u := ⟨u.1, Finset.mem_sym_iff.mp u.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private lemma fibreOrderStat_blockMultisetWeight_eq {G : Type*} [AddCommMonoid G]
    (h : ℕ) (F : Finset G) (z : G) (k : ℕ) :
    fibreOrderStat (blockMultisetWeight h F) (symSum h) z k =
      fibreOrderStat (fun u : { u : Sym G h // ∀ a ∈ u, a ∈ F } ↦ (tupleMultiplicity u.1 : ℝ))
        (fun u ↦ symSum h u.1) z k := by
  classical
  let W := { u : Sym G h // ∀ a ∈ u, a ∈ F }
  rw [fibreOrderStat_def, fibreOrderStat_def]; congr 1; ext m
  refine and_congr_right fun hm0 ↦ ⟨fun ⟨s, hs_card, hs_ub⟩ ↦ ?_, fun ⟨sW, hsW_card, hsW_ub⟩ ↦ ?_⟩
  · let s_filt := s.filter fun u ↦ ∀ a ∈ u.1, a ∈ F
    let sW : Finset { u : W // symSum h u.1 = z } :=
      s_filt.attach.image fun u ↦ ⟨⟨u.1.1, (Finset.mem_filter.mp u.2).2⟩, u.1.2⟩
    refine ⟨sW, Finset.card_image_le.trans (s_filt.card_attach.trans_le
      ((Finset.card_filter_le s _).trans hs_card)), fun u hu ↦ ?_⟩
    have hu_not : (⟨u.1.1, u.2⟩ : { v : Sym G h // symSum h v = z }) ∉ s := fun hmem ↦
      hu (Finset.mem_image.mpr
        ⟨⟨⟨u.1.1, u.2⟩, Finset.mem_filter.mpr ⟨hmem, u.1.2⟩⟩, Finset.mem_attach _ _, rfl⟩)
    have hub := hs_ub ⟨u.1.1, u.2⟩ hu_not
    rwa [blockMultisetWeight_apply, Set.indicator_of_mem u.1.2] at hub
  · let s : Finset { v : Sym G h // symSum h v = z } := sW.image fun u ↦ ⟨u.1.1, u.2⟩
    refine ⟨s, Finset.card_image_le.trans hsW_card, fun v hv ↦ ?_⟩
    by_cases hvF : ∀ a ∈ v.1, a ∈ F
    · rw [blockMultisetWeight_apply, Set.indicator_of_mem hvF]
      exact hsW_ub ⟨⟨v.1, hvF⟩, v.2⟩ fun hmem ↦
        hv (Finset.mem_image.mpr ⟨⟨⟨v.1, hvF⟩, v.2⟩, hmem, rfl⟩)
    · rw [blockMultisetWeight_apply, Set.indicator_of_notMem hvF]; exact hm0

private lemma excessFibrePowerSum_blockMultisetWeight_eq {G : Type*} [AddCommMonoid G]
    (h : ℕ) (F : Finset G) (α : ℝ) (g : ℕ) :
    excessFibrePowerSum (blockMultisetWeight h F) (symSum h) α g =
      excessFibrePowerSum
        (fun u : { u : Sym G h // ∀ a ∈ u, a ∈ F } ↦ (tupleMultiplicity u.1 : ℝ))
        (fun u ↦ symSum h u.1) α g := by
  rw [excessFibrePowerSum_def, excessFibrePowerSum_def]
  exact tsum_congr fun z ↦ tsum_congr fun j ↦ by rw [fibreOrderStat_blockMultisetWeight_eq h F z j]

private lemma fibreOrderStat_eq_zero_of_notMem_image {G : Type*} [AddCommMonoid G] [DecidableEq G]
    (h : ℕ) (F : Finset G) {z : G} (hz : z ∉ (F.sym h).image (symSum h)) (j : ℕ) :
    fibreOrderStat (blockMultisetWeight h F) (symSum h) z j = 0 := by
  refine le_antisymm ?_ (fibreOrderStat_nonneg _ _ z j)
  rw [fibreOrderStat_blockMultisetWeight_eq, fibreOrderStat_def]
  exact csInf_le ⟨0, fun _ hm ↦ hm.1⟩ ⟨le_rfl, ∅, Nat.zero_le j, fun u _ ↦
    False.elim (hz (Finset.mem_image.mpr ⟨u.1.1, Finset.mem_sym_iff.mpr u.1.2, u.2⟩))⟩

/-- Nonnegativity of `splitMomentDeficit`. -/
theorem splitMomentDeficit_nonneg (g : ℕ) (α : ℝ) (h : ℕ) {G : Type*} [AddCommMonoid G]
    (F : Finset G) : 0 ≤ splitMomentDeficit g α h F := by
  classical
  rw [splitMomentDeficit_def]; exact Real.sInf_nonneg fun _ ⟨_, hr⟩ ↦ hr ▸ abs_nonneg _

/-- Nonnegativity of `splitShannonDeficit`. -/
theorem splitShannonDeficit_nonneg (g h : ℕ) {G : Type*} [AddCommMonoid G] (F : Finset G) :
    0 ≤ splitShannonDeficit g h F := by
  classical
  rw [splitShannonDeficit_def]
  exact Real.sInf_nonneg fun _ ⟨χ, hr⟩ ↦
    hr ▸ Finset.sum_nonneg fun u hu ↦ splitShannonTerm_nonneg F χ hu rfl

/-- Coarsening lower bound on `splitMomentDeficit`:
$|2 - 2^\alpha| \sum_z \sum_{j \ge g} \nu_{z,j}^\alpha \le \mathcal{R}^{[g]}_{\alpha,h}(F)$. -/
theorem excessFibrePowerSum_le_splitMomentDeficit {g : ℕ} (hg : 1 ≤ g) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α ≠ 1) (h : ℕ) {G : Type*} [AddCommMonoid G] (F : Finset G) :
    |(2 : ℝ) - (2 : ℝ) ^ α| *
        excessFibrePowerSum (blockMultisetWeight h F) (symSum h) α g ≤
      splitMomentDeficit g α h F := by
  classical
  let W := { u : Sym G h // ∀ a ∈ u, a ∈ F }
  let eW := symMemEquiv h F
  have : Fintype W := Fintype.ofEquiv (F.sym h) eW.symm
  let wW : W → ℝ := fun u ↦ (tupleMultiplicity u.1 : ℝ)
  let πW : W → G := fun u ↦ symSum h u.1
  rw [excessFibrePowerSum_blockMultisetWeight_eq, splitMomentDeficit_def]
  refine le_csInf ⟨_, fun _ ↦ ⟨0, hg⟩, rfl⟩ fun r ⟨χ, hr⟩ ↦ ?_
  rw [hr]
  refine (coarse_ineq_of_nonneg wW (fun _ ↦ Nat.cast_nonneg _) (hasSum_fintype wW).summable πW
    hα0 hα1 (hasSum_fintype fun u ↦ wW u ^ α).summable (fun u : W ↦ χ u.1)).trans_eq ?_
  congr 1; congr 1
  · rw [tsum_fintype, ← Finset.sum_coe_sort (F.sym h)]
    exact Fintype.sum_equiv eW (fun i : W ↦ wW i ^ α)
      (fun u : F.sym h ↦ (tupleMultiplicity u.1 : ℝ) ^ α) fun _ ↦ rfl
  · refine (tsum_eq_sum (s := (F.sym h).image (fun u ↦ (symSum h u, χ u))) fun zc hzc ↦ ?_).trans
      (Finset.sum_congr rfl fun zc _ ↦ ?_)
    · have hemp : IsEmpty { u : W // πW u = zc.1 ∧ χ u.1 = zc.2 } :=
        ⟨fun ⟨u, hu1, hu2⟩ ↦ hzc (Finset.mem_image.mpr
          ⟨u.1, Finset.mem_sym_iff.mpr u.2, Prod.ext hu1 hu2⟩)⟩
      rw [tsum_empty, Real.zero_rpow hα0.ne']
    · congr 1
      refine ((tsum_subtype { u : W | πW u = zc.1 ∧ χ u.1 = zc.2 } wW).trans
        (tsum_fintype _)).trans ?_
      rw [Finset.sum_filter, ← Finset.sum_coe_sort (F.sym h)]
      exact Fintype.sum_equiv eW
        (fun u : W ↦ Set.indicator { u : W | πW u = zc.1 ∧ χ u.1 = zc.2 } wW u)
        (fun u : F.sym h ↦
          if symSum h u.1 = zc.1 ∧ χ u.1 = zc.2 then (tupleMultiplicity u.1 : ℝ) else 0)
        fun u ↦ by simp [eW, symMemEquiv, πW, wW, Set.indicator_apply]

/-- Coarsening lower bound on `splitMomentDeficit` written directly with `F.sym h` under
`[DecidableEq G]`. -/
theorem excessFibrePowerSum_sym_le_splitMomentDeficit {G : Type*} [AddCommMonoid G]
    [DecidableEq G] {g : ℕ} (hg : 1 ≤ g) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≠ 1) (h : ℕ)
    (F : Finset G) :
    |(2 : ℝ) - (2 : ℝ) ^ α| *
        excessFibrePowerSum
          (fun u : Sym G h ↦ if u ∈ F.sym h then (tupleMultiplicity u : ℝ) else 0)
          (symSum h) α g ≤
      splitMomentDeficit g α h F := by
  rw [← blockMultisetWeight_eq_ite]; exact excessFibrePowerSum_le_splitMomentDeficit hg hα0 hα1 h F

/-- Shannon coarsening lower bound on `splitShannonDeficit`:
$(\log 2) \sum_z \sum_{j \ge g} \nu_{z,j} \le \Lambda^{[g]}_h(F)$. -/
theorem excessFibrePowerSum_le_splitShannonDeficit {g : ℕ} (hg : 1 ≤ g) (h : ℕ)
    {G : Type*} [AddCommMonoid G] (F : Finset G) :
    Real.log 2 * excessFibrePowerSum (blockMultisetWeight h F) (symSum h) 1 g ≤
      splitShannonDeficit g h F := by
  classical
  let W := { u : Sym G h // ∀ a ∈ u, a ∈ F }
  let eW := symMemEquiv h F
  have : Fintype W := Fintype.ofEquiv (F.sym h) eW.symm
  let wW : W → ℝ := fun u ↦ (tupleMultiplicity u.1 : ℝ)
  let πW : W → G := fun u ↦ symSum h u.1
  have hwW_nn : ∀ u : W, 0 ≤ wW u := fun _ ↦ Nat.cast_nonneg _
  have hwW_sum : Summable wW := (hasSum_fintype wW).summable
  rw [splitShannonDeficit_def]
  refine le_csInf ⟨_, fun _ ↦ ⟨0, hg⟩, rfl⟩ fun r ⟨χ, hr⟩ ↦ ?_
  rw [hr]
  have hexcess_fin : excessFibrePowerSum (blockMultisetWeight h F) (symSum h) 1 g =
      ∑ z ∈ (F.sym h).image (symSum h),
        ∑' j : ℕ, if g ≤ j then fibreOrderStat wW πW z j ^ (1 : ℝ) else 0 := by
    rw [excessFibrePowerSum_def]
    refine (tsum_eq_sum fun z hz ↦ (tsum_congr fun j ↦ ?_).trans tsum_zero).trans
      (Finset.sum_congr rfl fun z _ ↦ tsum_congr fun j ↦ by
        rw [fibreOrderStat_blockMultisetWeight_eq h F z j])
    split_ifs
    · rw [fibreOrderStat_eq_zero_of_notMem_image h F hz j, Real.zero_rpow one_ne_zero]
    · rfl
  have hpart : (∑ u ∈ F.sym h, (tupleMultiplicity u : ℝ) *
      Real.log ((∑ u' ∈ F.sym h with symSum h u' = symSum h u ∧ χ u' = χ u,
        (tupleMultiplicity u' : ℝ)) / (tupleMultiplicity u : ℝ))) =
      ∑ z ∈ (F.sym h).image (symSum h),
        ∑ u ∈ F.sym h with symSum h u = z, (tupleMultiplicity u : ℝ) *
          Real.log ((∑ u' ∈ F.sym h with symSum h u' = z ∧ χ u' = χ u,
            (tupleMultiplicity u' : ℝ)) / (tupleMultiplicity u : ℝ)) := by
    rw [← Finset.sum_fiberwise_of_maps_to (fun u hu ↦ Finset.mem_image_of_mem (symSum h) hu)]
    exact Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun u hu ↦ by
      rw [(Finset.mem_filter.mp hu).2]
  rw [hexcess_fin, Finset.mul_sum, hpart]
  refine Finset.sum_le_sum fun z _ ↦ ?_
  let Fz := (F.sym h).filter fun u ↦ symSum h u = z
  let C_ne : Finset (Fin g) := Finset.univ.filter fun c ↦ (Fz.filter fun u ↦ χ u = c).Nonempty
  have hc_max : ∀ c : C_ne, ∃ μ ∈ Fz.filter (fun u ↦ χ u = c.1),
      ∀ u ∈ Fz.filter (fun u ↦ χ u = c.1), tupleMultiplicity u ≤ tupleMultiplicity μ :=
    fun c ↦ Finset.exists_max_image _ tupleMultiplicity (Finset.mem_filter.mp c.2).2
  let M : Finset (Sym G h) := C_ne.attach.image fun c ↦ (hc_max c).choose
  have hM_sub : M ⊆ Fz := fun u hu ↦ by
    obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hu
    exact (Finset.mem_filter.mp (hc_max c).choose_spec.1).1
  have hM_card : M.card ≤ g := Finset.card_image_le.trans (C_ne.card_attach.trans_le
    ((Finset.card_filter_le Finset.univ _).trans_eq (Finset.card_fin g)))
  have hlog2_le : Real.log 2 * (∑ u ∈ Fz \ M, (tupleMultiplicity u : ℝ)) ≤
      ∑ u ∈ Fz, (tupleMultiplicity u : ℝ) *
        Real.log ((∑ u' ∈ F.sym h with symSum h u' = z ∧ χ u' = χ u,
          (tupleMultiplicity u' : ℝ)) / (tupleMultiplicity u : ℝ)) := by
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum fun u hu ↦ ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun u hu _ ↦
        splitShannonTerm_nonneg F χ (Finset.mem_filter.mp hu).1 (Finset.mem_filter.mp hu).2)
    obtain ⟨huFz, hu_notM⟩ := Finset.mem_sdiff.mp hu
    let c' : C_ne := ⟨χ u, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, ⟨u, Finset.mem_filter.mpr ⟨huFz, rfl⟩⟩⟩⟩
    let μ := (hc_max c').choose
    have hμ_spec := (hc_max c').choose_spec
    have hu_ne_μ : u ≠ μ := fun heq ↦ hu_notM (heq ▸
      Finset.mem_image.mpr ⟨c', Finset.mem_attach _ _, rfl⟩)
    have hle_μ : (tupleMultiplicity u : ℝ) ≤ tupleMultiplicity μ :=
      Nat.cast_le.mpr (hμ_spec.2 u (Finset.mem_filter.mpr ⟨huFz, rfl⟩))
    have hpair_sub : ({u, μ} : Finset (Sym G h)) ⊆
        (F.sym h).filter (fun u' ↦ symSum h u' = z ∧ χ u' = χ u) := by
      intro v hv; rcases Finset.mem_insert.mp hv with rfl | hv'
      · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp huFz).1,
          (Finset.mem_filter.mp huFz).2, rfl⟩
      · obtain rfl := Finset.mem_singleton.mp hv'
        have hμF := Finset.mem_filter.mp (Finset.mem_filter.mp hμ_spec.1).1
        exact Finset.mem_filter.mpr ⟨hμF.1, hμF.2, (Finset.mem_filter.mp hμ_spec.1).2⟩
    have hsum_ge : 2 * (tupleMultiplicity u : ℝ) ≤
        ∑ u' ∈ F.sym h with symSum h u' = z ∧ χ u' = χ u, (tupleMultiplicity u' : ℝ) := by
      calc 2 * (tupleMultiplicity u : ℝ)
          ≤ (tupleMultiplicity u : ℝ) + (tupleMultiplicity μ : ℝ) := by linarith
        _ = ∑ v ∈ ({u, μ} : Finset (Sym G h)), (tupleMultiplicity v : ℝ) :=
            (Finset.sum_pair (f := fun v ↦ (tupleMultiplicity v : ℝ)) hu_ne_μ).symm
        _ ≤ ∑ u' ∈ F.sym h with symSum h u' = z ∧ χ u' = χ u, (tupleMultiplicity u' : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hpair_sub fun _ _ _ ↦ Nat.cast_nonneg _
    have hpos_u : (0 : ℝ) < tupleMultiplicity u := Nat.cast_pos.mpr (tupleMultiplicity_pos u)
    rw [mul_comm (Real.log 2)]
    exact mul_le_mul_of_nonneg_left
      (Real.log_le_log zero_lt_two ((le_div_iff₀ hpos_u).mpr hsum_ge)) hpos_u.le
  let P := { u : W // πW u = z ∧ 0 < wW u }
  obtain ⟨rP, hrP⟩ := Countable.exists_injective_nat P
  have hfinP : ∀ x : P, { y : P | wW x.1 ≤ wW y.1 }.Finite := fun _ ↦ Set.toFinite _
  let MW : Finset { u : W // πW u = z } := M.attach.image fun u ↦
    ⟨⟨u.1, Finset.mem_sym_iff.mp (Finset.mem_filter.mp (hM_sub u.2)).1⟩,
      (Finset.mem_filter.mp (hM_sub u.2)).2⟩
  have hMW_sum : ∑ u ∈ MW, wW u.1 ^ (1 : ℝ) = ∑ u ∈ M, (tupleMultiplicity u : ℝ) := by
    rw [Finset.sum_image (fun _ _ _ _ h ↦ Subtype.ext (Subtype.mk.inj (Subtype.mk.inj h))),
      ← M.sum_attach]
    exact Finset.sum_congr rfl fun u _ ↦ Real.rpow_one _
  have hMW_le := sum_finset_rpow_le_sum_range_fibreOrderStat hwW_nn hwW_sum πW z zero_lt_one
    MW (Finset.card_image_le.trans (M.card_attach.trans_le hM_card))
  rw [hMW_sum] at hMW_le
  have hFz_decomp : (∑ u ∈ Fz, (tupleMultiplicity u : ℝ)) =
      (∑ j ∈ Finset.range g, fibreOrderStat wW πW z j ^ (1 : ℝ)) +
        ∑' j : ℕ, if g ≤ j then fibreOrderStat wW πW z j ^ (1 : ℝ) else 0 := by
    rw [← tsum_excess_fibreOrderStat_eq hwW_nn hwW_sum πW z zero_lt_one g rP hrP]
    let Top := { x : P // weightDescRank (fun y : P ↦ wW y.1) rP x < g }
    let φ : Top → Fin g := fun x ↦ ⟨weightDescRank (fun y : P ↦ wW y.1) rP x.1, x.2⟩
    have hφ_inj : Function.Injective φ :=
      fun x₁ x₂ h ↦ Subtype.ext (weightDescRank_injective hfinP hrP (Fin.mk.inj h))
    have hTop_eq : (∑ x : Top, wW x.1.1 ^ (1 : ℝ)) =
        ∑ j ∈ Finset.range g, fibreOrderStat wW πW z j ^ (1 : ℝ) := by
      rw [← Finset.sum_coe_sort (Finset.range g)]
      let eR : Fin g ≃ Finset.range g :=
        ⟨fun j ↦ ⟨j.1, Finset.mem_range.mpr j.2⟩, fun j ↦ ⟨j.1, Finset.mem_range.mp j.2⟩,
          fun _ ↦ rfl, fun _ ↦ rfl⟩
      rw [← Fintype.sum_equiv eR (fun j : Fin g ↦ fibreOrderStat wW πW z j.1 ^ (1 : ℝ))
        (fun j : Finset.range g ↦ fibreOrderStat wW πW z j.1 ^ (1 : ℝ)) fun _ ↦ rfl]
      refine Fintype.sum_of_injective φ hφ_inj _ _ (fun j hj ↦ ?_) (fun x ↦ ?_)
      · have hlt_all : ∀ u : P, weightDescRank (fun y : P ↦ wW y.1) rP u < j.1 := fun u ↦ by
          by_contra! hju; rcases eq_or_lt_of_le hju with heq | hlt
          · exact hj ⟨⟨u, heq ▸ j.2⟩, Fin.ext heq.symm⟩
          · obtain ⟨y, _, hyj⟩ := exists_weightDescRank_eq_of_lt hfinP hrP u hlt
            exact hj ⟨⟨y, hyj ▸ j.2⟩, Fin.ext hyj⟩
        rw [(fibreOrderStat_eq_of_rank hwW_nn hwW_sum πW z hrP j.1).2 hlt_all,
          Real.zero_rpow one_ne_zero]
      · dsimp only [φ]; rw [(fibreOrderStat_eq_of_rank hwW_nn hwW_sum πW z hrP _).1 x.1 rfl]
    rw [← hTop_eq, tsum_fintype]
    let ePFz : P ≃ Fz :=
      ⟨fun x ↦ ⟨x.1.1, Finset.mem_filter.mpr ⟨Finset.mem_sym_iff.mpr x.1.2, x.2.1⟩⟩,
        fun u ↦ ⟨⟨u.1, Finset.mem_sym_iff.mp (Finset.mem_filter.mp u.2).1⟩,
          (Finset.mem_filter.mp u.2).2, Nat.cast_pos.mpr (tupleMultiplicity_pos u.1)⟩,
        fun _ ↦ rfl, fun _ ↦ rfl⟩
    have hsumP : ∑ x : P, wW x.1 ^ (1 : ℝ) = ∑ u ∈ Fz, (tupleMultiplicity u : ℝ) := by
      rw [← Finset.sum_coe_sort Fz]
      exact Fintype.sum_equiv ePFz (fun x : P ↦ wW x.1 ^ (1 : ℝ))
        (fun u : Fz ↦ (tupleMultiplicity u.1 : ℝ)) fun _ ↦ Real.rpow_one _
    rw [← hsumP]
    refine (Fintype.sum_subtype_add_sum_subtype
      (fun x : P ↦ weightDescRank (fun y : P ↦ wW y.1) rP x < g)
      (fun x : P ↦ wW x.1 ^ (1 : ℝ))).symm.trans (congrArg₂ (· + ·) rfl ?_)
    let eGE : { x : P // ¬ weightDescRank (fun y : P ↦ wW y.1) rP x < g } ≃
        { x : P // g ≤ weightDescRank (fun y : P ↦ wW y.1) rP x } :=
      ⟨fun x ↦ ⟨x.1, not_lt.mp x.2⟩, fun x ↦ ⟨x.1, not_lt.mpr x.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    exact Fintype.sum_equiv eGE _ _ fun _ ↦ rfl
  have hsdiff_eq := Finset.sum_sdiff_eq_sub (f := fun u ↦ (tupleMultiplicity u : ℝ)) hM_sub
  have hexcess_le : (∑' j : ℕ, if g ≤ j then fibreOrderStat wW πW z j ^ (1 : ℝ) else 0) ≤
      ∑ u ∈ Fz \ M, (tupleMultiplicity u : ℝ) := by linarith
  exact (mul_le_mul_of_nonneg_left hexcess_le (Real.log_nonneg one_le_two)).trans hlog2_le

/-- Shannon coarsening lower bound on `splitShannonDeficit` written directly with `F.sym h`
under `[DecidableEq G]`. -/
theorem excessFibrePowerSum_sym_le_splitShannonDeficit {G : Type*} [AddCommMonoid G]
    [DecidableEq G] {g : ℕ} (hg : 1 ≤ g) (h : ℕ) (F : Finset G) :
    Real.log 2 *
        excessFibrePowerSum
          (fun u : Sym G h ↦ if u ∈ F.sym h then (tupleMultiplicity u : ℝ) else 0)
          (symSum h) 1 g ≤
      splitShannonDeficit g h F := by
  rw [← blockMultisetWeight_eq_ite]; exact excessFibrePowerSum_le_splitShannonDeficit hg h F

private lemma exists_injOn_colouring_of_isAddSidonOfOrder {G : Type*} [AddCommMonoid G]
    [DecidableEq G] {h g : ℕ} (hg : 1 ≤ g) {F : Finset G}
    (hSidon : Set.IsAddSidonOfOrder (F : Set G) h g) :
    ∃ χ : Sym G h → Fin g,
      ∀ u₁ ∈ F.sym h, ∀ u₂ ∈ F.sym h,
        symSum h u₁ = symSum h u₂ → χ u₁ = χ u₂ → u₁ = u₂ := by
  let fib : G → Finset (Sym G h) := fun z ↦ (F.sym h).filter fun u ↦ symSum h u = z
  have hfib_le : ∀ z : G, (fib z).card ≤ g := fun z ↦ hSidon z (fib z) fun u hu ↦ by
    obtain ⟨huF, huz⟩ := Finset.mem_filter.mp hu
    exact ⟨fun a ha ↦ Finset.mem_coe.mpr (Finset.mem_sym_iff.mp huF a ha), huz⟩
  let χ : Sym G h → Fin g := fun u ↦
    if hu : u ∈ fib (symSum h u)
    then Fin.castLE (hfib_le (symSum h u)) ((fib (symSum h u)).equivFin ⟨u, hu⟩)
    else ⟨0, hg⟩
  have hχ_eval (z : G) (u : Sym G h) (hz : symSum h u = z) (hu : u ∈ fib z) :
      χ u = Fin.castLE (hfib_le z) ((fib z).equivFin ⟨u, hu⟩) := by
    subst hz; simp [χ, hu]
  refine ⟨χ, fun u₁ hu₁ u₂ hu₂ hsum hχ ↦ ?_⟩
  have hu₁' : u₁ ∈ fib (symSum h u₁) := Finset.mem_filter.mpr ⟨hu₁, rfl⟩
  have hu₂' : u₂ ∈ fib (symSum h u₁) := Finset.mem_filter.mpr ⟨hu₂, hsum.symm⟩
  rw [hχ_eval _ u₁ rfl hu₁', hχ_eval _ u₂ hsum.symm hu₂'] at hχ
  exact Subtype.mk.inj ((fib (symSum h u₁)).equivFin.injective
    (Fin.castLE_injective (hfib_le (symSum h u₁)) hχ))

private lemma excessFibrePowerSum_blockMultisetWeight_pos_of_not_sidon
    {G : Type*} [AddCommMonoid G] {h g : ℕ} {α : ℝ} (hα0 : 0 < α) {F : Finset G}
    (hnot : ¬ Set.IsAddSidonOfOrder (F : Set G) h g) :
    0 < excessFibrePowerSum (blockMultisetWeight h F) (symSum h) α g := by
  classical
  rw [Set.isAddSidonOfOrder_coe_iff_card_filter_le] at hnot; push Not at hnot
  obtain ⟨z, _, hcard_gt⟩ := hnot
  let Fz := (F.sym h).filter fun u : Sym G h ↦ (u : Multiset G).sum = z
  have huz : ∀ u : { x // x ∈ Fz }, symSum h u.1 = z :=
    fun u ↦ by rw [symSum_def]; exact (Finset.mem_filter.mp u.2).2
  have hstat_ge : 1 ≤ fibreOrderStat (blockMultisetWeight h F) (symSum h) z g := by
    rw [fibreOrderStat_def]
    have hne : { m : ℝ | 0 ≤ m ∧ ∃ s : Finset { u : Sym G h // symSum h u = z },
        s.card ≤ g ∧ ∀ u ∉ s, blockMultisetWeight h F u.1 ≤ m }.Nonempty :=
      ⟨(h.factorial : ℝ), Nat.cast_nonneg _, ∅, Nat.zero_le g, fun u _ ↦ by
        rw [blockMultisetWeight_apply]; by_cases hu : ∀ a ∈ u.1, a ∈ F
        · rw [Set.indicator_of_mem hu]; exact Nat.cast_le.mpr (tupleMultiplicity_le_factorial u.1)
        · rw [Set.indicator_of_notMem hu]; exact Nat.cast_nonneg _⟩
    refine le_csInf hne fun m ⟨_, s, hs_card, hs_ub⟩ ↦ ?_
    let Fz' : Finset { u : Sym G h // symSum h u = z } := Fz.attach.image fun u ↦ ⟨u.1, huz u⟩
    have hFz'_card : s.card < Fz'.card := by
      rw [Finset.card_image_of_injOn (fun _ _ _ _ h ↦ Subtype.ext (Subtype.mk.inj h)),
        Fz.card_attach]
      exact hs_card.trans_lt hcard_gt
    obtain ⟨u, huFz', hus⟩ := Finset.exists_mem_notMem_of_card_lt_card hFz'_card
    obtain ⟨u_att, _, rfl⟩ := Finset.mem_image.mp huFz'
    have h1 : (1 : ℝ) ≤ blockMultisetWeight h F u_att.1 := by
      rw [blockMultisetWeight_apply,
        Set.indicator_of_mem (Finset.mem_sym_iff.mp (Finset.mem_filter.mp u_att.2).1)]
      exact_mod_cast tupleMultiplicity_pos u_att.1
    exact h1.trans (hs_ub ⟨u_att.1, huz u_att⟩ hus)
  have h1_le_pow : (1 : ℝ) ≤ fibreOrderStat (blockMultisetWeight h F) (symSum h) z g ^ α := by
    simpa using Real.rpow_le_rpow zero_le_one hstat_ge hα0.le
  let W := { u : Sym G h // ∀ a ∈ u, a ∈ F }
  have : Fintype W := Fintype.ofEquiv (F.sym h) (symMemEquiv h F).symm
  let πW : W → G := fun u ↦ symSum h u.1
  have hsum_j : Summable (fun j : ℕ ↦
      if g ≤ j then fibreOrderStat (blockMultisetWeight h F) (symSum h) z j ^ α else 0) := by
    refine summable_of_ne_finset_zero (s := Finset.range Fz.card) fun j hj ↦ ?_
    have hj_ge : Fz.card ≤ j := not_lt.mp (Finset.mem_range.not.mp hj)
    split_ifs
    · have h0 : fibreOrderStat (blockMultisetWeight h F) (symSum h) z j = 0 := by
        refine le_antisymm ?_ (fibreOrderStat_nonneg _ _ z j)
        rw [fibreOrderStat_blockMultisetWeight_eq, fibreOrderStat_def]
        have hs_all : (Finset.univ : Finset { u : W // πW u = z }).card ≤ j :=
          (Finset.card_le_card_of_injOn (fun u : { u : W // πW u = z } ↦ u.1.1)
            (fun u _ ↦ Finset.mem_filter.mpr
              ⟨Finset.mem_sym_iff.mpr u.1.2, by rw [← symSum_def]; exact u.2⟩)
            (fun _ _ _ _ h ↦ Subtype.ext (Subtype.ext h))).trans hj_ge
        exact csInf_le ⟨0, fun _ hm ↦ hm.1⟩ ⟨le_rfl, Finset.univ, hs_all,
          fun u hu ↦ False.elim (hu (Finset.mem_univ u))⟩
      rw [h0, Real.zero_rpow hα0.ne']
    · rfl
  have hz_pos : 0 < ∑' j : ℕ,
      if g ≤ j then fibreOrderStat (blockMultisetWeight h F) (symSum h) z j ^ α else 0 := by
    have hle_j := hsum_j.le_tsum g fun j _ ↦ by
      split_ifs <;> [exact Real.rpow_nonneg (fibreOrderStat_nonneg _ _ z j) α; exact le_rfl]
    rw [ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot le_rfl)] at hle_j
    exact zero_lt_one.trans_le (h1_le_pow.trans hle_j)
  have hsum_z : Summable (fun z' : G ↦ ∑' j : ℕ,
      if g ≤ j then fibreOrderStat (blockMultisetWeight h F) (symSum h) z' j ^ α else 0) := by
    refine summable_of_ne_finset_zero (s := (F.sym h).image (symSum h)) fun z' hz' ↦
      (tsum_congr fun j ↦ ?_).trans tsum_zero
    split_ifs
    · rw [fibreOrderStat_eq_zero_of_notMem_image h F hz' j, Real.zero_rpow hα0.ne']
    · rfl
  rw [excessFibrePowerSum_def]
  exact hz_pos.trans_le (hsum_z.le_tsum z fun z' _ ↦ tsum_nonneg fun j ↦ by
    split_ifs <;> [exact Real.rpow_nonneg (fibreOrderStat_nonneg _ _ z' j) α; exact le_rfl])

/-- Strict positivity characterization for `splitMomentDeficit`: for $g \ge 1$, $\alpha > 0$,
$\alpha \ne 1$, $\mathcal{R}^{[g]}_{\alpha,h}(F) > 0$ if and only if $F$ is not $B_h[g]$. -/
theorem splitMomentDeficit_pos_iff {g : ℕ} (hg : 1 ≤ g) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≠ 1)
    (h : ℕ) {G : Type*} [AddCommMonoid G] (F : Finset G) :
    0 < splitMomentDeficit g α h F ↔ ¬ Set.IsAddSidonOfOrder (F : Set G) h g := by
  classical
  refine ⟨fun hpos hSidon ↦ ?_, fun hnot ↦ ?_⟩
  · obtain ⟨χ, hχ⟩ := exists_injOn_colouring_of_isAddSidonOfOrder hg hSidon
    have hle : splitMomentDeficit g α h F ≤ 0 := by
      rw [splitMomentDeficit_def]
      refine le_trans (csInf_le ⟨0, fun _ hr ↦ by rcases hr with ⟨_, rfl⟩; exact abs_nonneg _⟩
        ⟨χ, rfl⟩) (le_of_eq ?_)
      rw [Finset.sum_image (fun u₁ hu₁ u₂ hu₂ hp ↦
        hχ u₁ hu₁ u₂ hu₂ (Prod.mk.inj hp).1 (Prod.mk.inj hp).2)]
      have hcongr : (∑ u ∈ F.sym h,
          (∑ u' ∈ F.sym h with symSum h u' = symSum h u ∧ χ u' = χ u,
            (tupleMultiplicity u' : ℝ)) ^ α) =
          ∑ u ∈ F.sym h, (tupleMultiplicity u : ℝ) ^ α :=
        Finset.sum_congr rfl fun u hu ↦ by
          have hfilt : ((F.sym h).filter fun u' ↦ symSum h u' = symSum h u ∧ χ u' = χ u) = {u} := by
            ext u'; simp only [Finset.mem_filter, Finset.mem_singleton]
            exact ⟨fun ⟨hu'F, hs, hc⟩ ↦ hχ u' hu'F u hu hs hc, by rintro rfl; exact ⟨hu, rfl, rfl⟩⟩
          rw [hfilt, Finset.sum_singleton]
      rw [hcongr, sub_self, abs_zero]
    exact hpos.not_ge hle
  · have hd_pos : (0 : ℝ) < |(2 : ℝ) - (2 : ℝ) ^ α| :=
      abs_pos.mpr (sub_ne_zero.mpr fun heq ↦ hα1 (by
        have h2 : (2 : ℝ) ^ α = (2 : ℝ) ^ (1 : ℝ) := by simpa using heq.symm
        exact (Real.rpow_right_inj zero_lt_two one_lt_two.ne').mp h2))
    exact (mul_pos hd_pos (excessFibrePowerSum_blockMultisetWeight_pos_of_not_sidon hα0 hnot))
      |>.trans_le (excessFibrePowerSum_le_splitMomentDeficit hg hα0 hα1 h F)

/-- Zero characterization for `splitMomentDeficit`: for $g \ge 1$, $\alpha > 0$, $\alpha \ne 1$,
$\mathcal{R}^{[g]}_{\alpha,h}(F) = 0$ if and only if $F$ is $B_h[g]$. -/
theorem splitMomentDeficit_eq_zero_iff {g : ℕ} (hg : 1 ≤ g) {α : ℝ} (hα0 : 0 < α)
    (hα1 : α ≠ 1) (h : ℕ) {G : Type*} [AddCommMonoid G] (F : Finset G) :
    splitMomentDeficit g α h F = 0 ↔ Set.IsAddSidonOfOrder (F : Set G) h g := by
  have hnn := splitMomentDeficit_nonneg g α h F
  have hpos := splitMomentDeficit_pos_iff hg hα0 hα1 h F
  exact ⟨fun h0 ↦ not_not.mp fun hn ↦ (hpos.mpr hn).ne' h0,
    fun hs ↦ le_antisymm (not_lt.mp fun hp ↦ (hpos.mp hp) hs) hnn⟩

/-- Strict positivity characterization for `splitShannonDeficit`: for $g \ge 1$,
$\Lambda^{[g]}_h(F) > 0$ if and only if $F$ is not $B_h[g]$. -/
theorem splitShannonDeficit_pos_iff {g : ℕ} (hg : 1 ≤ g) (h : ℕ)
    {G : Type*} [AddCommMonoid G] (F : Finset G) :
    0 < splitShannonDeficit g h F ↔ ¬ Set.IsAddSidonOfOrder (F : Set G) h g := by
  classical
  refine ⟨fun hpos hSidon ↦ ?_, fun hnot ↦ ?_⟩
  · obtain ⟨χ, hχ⟩ := exists_injOn_colouring_of_isAddSidonOfOrder hg hSidon
    have hle : splitShannonDeficit g h F ≤ 0 := by
      rw [splitShannonDeficit_def]
      refine le_trans (csInf_le ⟨0, fun _ hr ↦ by
        rcases hr with ⟨χ', rfl⟩
        exact Finset.sum_nonneg fun u hu ↦ splitShannonTerm_nonneg F χ' hu rfl⟩ ⟨χ, rfl⟩)
        (le_of_eq (Finset.sum_eq_zero fun u hu ↦ ?_))
      have hfilt : ((F.sym h).filter fun u' ↦ symSum h u' = symSum h u ∧ χ u' = χ u) = {u} := by
        ext u'; simp only [Finset.mem_filter, Finset.mem_singleton]
        exact ⟨fun ⟨hu'F, hs, hc⟩ ↦ hχ u' hu'F u hu hs hc, by rintro rfl; exact ⟨hu, rfl, rfl⟩⟩
      have hpos_u : (0 : ℝ) < tupleMultiplicity u := Nat.cast_pos.mpr (tupleMultiplicity_pos u)
      rw [hfilt, Finset.sum_singleton, div_self hpos_u.ne', Real.log_one, mul_zero]
    exact hpos.not_ge hle
  · exact (mul_pos (Real.log_pos one_lt_two)
      (excessFibrePowerSum_blockMultisetWeight_pos_of_not_sidon zero_lt_one hnot))
      |>.trans_le (excessFibrePowerSum_le_splitShannonDeficit hg h F)

/-- Zero characterization for `splitShannonDeficit`: for $g \ge 1$,
$\Lambda^{[g]}_h(F) = 0$ if and only if $F$ is $B_h[g]$. -/
theorem splitShannonDeficit_eq_zero_iff {g : ℕ} (hg : 1 ≤ g) (h : ℕ)
    {G : Type*} [AddCommMonoid G] (F : Finset G) :
    splitShannonDeficit g h F = 0 ↔ Set.IsAddSidonOfOrder (F : Set G) h g := by
  have hnn := splitShannonDeficit_nonneg g h F
  have hpos := splitShannonDeficit_pos_iff hg h F
  exact ⟨fun h0 ↦ not_not.mp fun hn ↦ (hpos.mpr hn).ne' h0,
    fun hs ↦ le_antisymm (not_lt.mp fun hp ↦ (hpos.mp hp) hs) hnn⟩

end BlockConstants

/-! ### Separated-Blocks Template and Base-$B$ Radix Uniqueness -/

section SeparatedBlocksTemplate

/-- Block atom $a B^k + B^{N+k} \in \mathbb{Z}$ at block index `k` and parameter `a`. -/
def blockAtom (B : ℤ) (N k : ℕ) (a : ℤ) : ℤ := a * B ^ k + B ^ (N + k)

/-- Definitional unfolding of `blockAtom`. -/
theorem blockAtom_def (B : ℤ) (N k : ℕ) (a : ℤ) :
    blockAtom B N k a = a * B ^ k + B ^ (N + k) := by rfl

/-- The separated-block finite set
$A_{F,N} = \{ a B^k + B^{N+k} : a \in F,\ 0 \le k < N \} \subset \mathbb{Z}$. -/
def separatedBlockSet (F : Finset ℤ) (B : ℤ) (N : ℕ) : Finset ℤ :=
  (F ×ˢ Finset.range N).image fun ak ↦ blockAtom B N ak.2 ak.1

/-- Definitional unfolding of `separatedBlockSet`. -/
theorem separatedBlockSet_def (F : Finset ℤ) (B : ℤ) (N : ℕ) :
    separatedBlockSet F B N =
      (F ×ˢ Finset.range N).image fun ak ↦ blockAtom B N ak.2 ak.1 := by rfl

@[simp, grind =]
theorem mem_separatedBlockSet_iff {F : Finset ℤ} {B : ℤ} {N : ℕ} {x : ℤ} :
    x ∈ separatedBlockSet F B N ↔ ∃ a ∈ F, ∃ k < N, blockAtom B N k a = x := by
  simp only [separatedBlockSet_def, Finset.mem_image, Finset.mem_product, Finset.mem_range,
    Prod.exists]
  exact ⟨fun ⟨a, k, ⟨ha, hk⟩, heq⟩ ↦ ⟨a, ha, k, hk, heq⟩,
    fun ⟨a, ha, k, hk, heq⟩ ↦ ⟨a, k, ⟨ha, hk⟩, heq⟩⟩

theorem blockAtom_mem_separatedBlockSet {F : Finset ℤ} {B : ℤ} {N : ℕ}
    (k : Fin N) {a : ℤ} (ha : a ∈ F) :
    blockAtom B N k a ∈ separatedBlockSet F B N :=
  mem_separatedBlockSet_iff.mpr ⟨a, ha, k.1, k.2, rfl⟩

/-- The heavy atom $y = B^{2N+1} \in \mathbb{Z}$ of the separated-block template. -/
def heavyBlockAtom (B : ℤ) (N : ℕ) : ℤ := B ^ (2 * N + 1)

/-- Definitional unfolding of `heavyBlockAtom`. -/
theorem heavyBlockAtom_def (B : ℤ) (N : ℕ) : heavyBlockAtom B N = B ^ (2 * N + 1) := by rfl

/-- Base-$B$ no-carry digit extraction across the separated-block positions
$0, \dots, N-1$, $N, \dots, 2N-1$, and $2N+1$. -/
theorem eq_of_block_radix_sum_eq {B : ℤ} {N : ℕ} (hB : (2 : ℤ) ≤ B)
    {cVal₁ cVal₂ cCnt₁ cCnt₂ : Fin N → ℕ} {cY₁ cY₂ : ℕ}
    (hVal₁ : ∀ k, (cVal₁ k : ℤ) < B) (hVal₂ : ∀ k, (cVal₂ k : ℤ) < B)
    (hCnt₁ : ∀ k, (cCnt₁ k : ℤ) < B) (hCnt₂ : ∀ k, (cCnt₂ k : ℤ) < B)
    (hY₁ : (cY₁ : ℤ) < B) (hY₂ : (cY₂ : ℤ) < B)
    (hsum : (∑ k : Fin N, (cVal₁ k : ℤ) * B ^ k.1) +
        (∑ k : Fin N, (cCnt₁ k : ℤ) * B ^ (N + k.1)) + (cY₁ : ℤ) * B ^ (2 * N + 1) =
      (∑ k : Fin N, (cVal₂ k : ℤ) * B ^ k.1) +
        (∑ k : Fin N, (cCnt₂ k : ℤ) * B ^ (N + k.1)) + (cY₂ : ℤ) * B ^ (2 * N + 1)) :
    cVal₁ = cVal₂ ∧ cCnt₁ = cCnt₂ ∧ cY₁ = cY₂ := by
  let b : ℕ := B.toNat
  have hb_coe : (b : ℤ) = B := Int.toNat_of_nonneg (by omega)
  have hb2 : 2 ≤ b := by omega
  let digit (cVal cCnt : Fin N → ℕ) (cY : ℕ) (j : ℕ) : ℕ :=
    if hj1 : j < N then cVal ⟨j, hj1⟩
    else if hj2 : j < 2 * N then cCnt ⟨j - N, by omega⟩
    else if j = 2 * N + 1 then cY else 0
  have hdigit_lt : ∀ (cVal cCnt : Fin N → ℕ) (cY : ℕ),
      (∀ k, (cVal k : ℤ) < B) → (∀ k, (cCnt k : ℤ) < B) → (cY : ℤ) < B →
      ∀ j < 2 * N + 2, digit cVal cCnt cY j < b := by
    intro cVal cCnt cY hV hC hY j _; dsimp only [digit]
    split_ifs with h1 h2 h3
    · exact Int.ofNat_lt.mp (hb_coe ▸ hV ⟨j, h1⟩)
    · exact Int.ofNat_lt.mp (hb_coe ▸ hC ⟨j - N, by omega⟩)
    · exact Int.ofNat_lt.mp (hb_coe ▸ hY)
    · omega
  have hpack : ∀ (cVal cCnt : Fin N → ℕ) (cY : ℕ),
      ((∑ j ∈ Finset.range (2 * N + 2), digit cVal cCnt cY j * b ^ j : ℕ) : ℤ) =
        (∑ k : Fin N, (cVal k : ℤ) * B ^ k.1) +
          (∑ k : Fin N, (cCnt k : ℤ) * B ^ (N + k.1)) + (cY : ℤ) * B ^ (2 * N + 1) := by
    intro cVal cCnt cY
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have hsplit : Finset.range (2 * N) = Finset.range (N + N) := by rw [two_mul]
    rw [hsplit, Finset.sum_range_add]
    have h1 : (∑ x ∈ Finset.range N, digit cVal cCnt cY x * b ^ x) =
        ∑ k : Fin N, cVal k * b ^ k.1 := by
      rw [← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun k _ ↦ by simp [digit, k.2]
    have h2 : (∑ x ∈ Finset.range N, digit cVal cCnt cY (N + x) * b ^ (N + x)) =
        ∑ k : Fin N, cCnt k * b ^ (N + k.1) := by
      rw [← Fin.sum_univ_eq_sum_range]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [digit, show ¬ (N + k.1 < N) by omega, show N + k.1 < 2 * N by omega,
        show N + k.1 - N = k.1 by omega]
    have h3 : digit cVal cCnt cY (2 * N) = 0 := by
      simp [digit, show ¬ (2 * N < N) by omega]
    have h4 : digit cVal cCnt cY (2 * N + 1) = cY := by
      simp [digit, show ¬ (2 * N + 1 < N) by omega, show ¬ (2 * N + 1 < 2 * N) by omega]
    rw [h1, h2, h3, zero_mul, add_zero, h4]; push_cast; simp only [hb_coe]
  have hnat_eq : ∑ j ∈ Finset.range (2 * N + 2), digit cVal₁ cCnt₁ cY₁ j * b ^ j =
      ∑ j ∈ Finset.range (2 * N + 2), digit cVal₂ cCnt₂ cY₂ j * b ^ j :=
    Int.ofNat_inj.mp (by rw [hpack, hpack, hsum])
  have hall := Nat.eq_of_sum_range_mul_pow_eq hb2
    (hdigit_lt cVal₁ cCnt₁ cY₁ hVal₁ hCnt₁ hY₁)
    (hdigit_lt cVal₂ cCnt₂ cY₂ hVal₂ hCnt₂ hY₂) hnat_eq
  refine ⟨funext fun k ↦ by simpa [digit, k.2] using hall k.1 (by omega),
    funext fun k ↦ ?_, ?_⟩
  · simpa [digit, show ¬ (N + k.1 < N) by omega, show N + k.1 < 2 * N by omega,
      show N + k.1 - N = k.1 by omega] using hall (N + k.1) (by omega)
  · simpa [digit, show ¬ (2 * N + 1 < N) by omega, show ¬ (2 * N + 1 < 2 * N) by omega]
      using hall (2 * N + 1) (by omega)

/-- Embedding of `Option (↥F × Fin N)` into `ℤ` sending `none` to `heavyBlockAtom B N` and
`some (a, k)` to `blockAtom B N k.1 a.1`. -/
def separatedBlockEmbed (F : Finset ℤ) (B : ℤ) (N : ℕ) : Option (↥F × Fin N) → ℤ
  | none => heavyBlockAtom B N
  | some ak => blockAtom B N ak.2.1 ak.1.1

/-- Definitional unfolding of `separatedBlockEmbed`. -/
theorem separatedBlockEmbed_def (F : Finset ℤ) (B : ℤ) (N : ℕ)
    (x : Option (↥F × Fin N)) :
    separatedBlockEmbed F B N x = match x with
      | none => heavyBlockAtom B N
      | some ak => blockAtom B N ak.2.1 ak.1.1 := by cases x <;> rfl

@[simp]
theorem separatedBlockEmbed_none (F : Finset ℤ) (B : ℤ) (N : ℕ) :
    separatedBlockEmbed F B N none = heavyBlockAtom B N := by rfl

@[simp]
theorem separatedBlockEmbed_some (F : Finset ℤ) (B : ℤ) (N : ℕ) (ak : ↥F × Fin N) :
    separatedBlockEmbed F B N (some ak) = blockAtom B N ak.2.1 ak.1.1 := by rfl

/-- Injectivity of `separatedBlockEmbed` whenever $F \subseteq \{1, \dots, M\}$, $h \ge 2$, and
$B > h M$. -/
theorem separatedBlockEmbed_injective {h M : ℕ} (hh : 2 ≤ h) {F : Finset ℤ}
    (hFM : ∀ a ∈ F, (1 : ℤ) ≤ a ∧ a ≤ M) {B : ℤ} (hB : (h * M : ℤ) < B) (N : ℕ) :
    Function.Injective (separatedBlockEmbed F B N) := by
  rcases F.eq_empty_or_nonempty with rfl | ⟨a₀, ha₀⟩
  · intro x₁ x₂ _; rcases x₁ with _ | ⟨⟨a, ha⟩, _⟩ <;> rcases x₂ with _ | ⟨⟨b, hb⟩, _⟩
    · rfl
    · exact False.elim (Finset.notMem_empty b hb)
    · exact False.elim (Finset.notMem_empty a ha)
    · exact False.elim (Finset.notMem_empty a ha)
  · have hM1 : (1 : ℤ) ≤ M := (hFM a₀ ha₀).1.trans (hFM a₀ ha₀).2
    have hh2 : (2 : ℤ) ≤ h := by exact_mod_cast hh
    have hB2 : (2 : ℤ) ≤ B := by nlinarith
    have hMB : (M : ℤ) < B := by nlinarith
    have hB0 : ((0 : ℕ) : ℤ) < B := by simpa using (by linarith : (0 : ℤ) < B)
    have h1B : ((1 : ℕ) : ℤ) < B := by simpa using (by linarith : (1 : ℤ) < B)
    have hatom_sum : ∀ (a : ↥F) (k : Fin N),
        blockAtom B N k.1 a.1 =
          (∑ j : Fin N, ((if j = k then a.1.toNat else 0 : ℕ) : ℤ) * B ^ j.1) +
            (∑ j : Fin N, ((if j = k then 1 else 0 : ℕ) : ℤ) * B ^ (N + j.1)) +
            ((0 : ℕ) : ℤ) * B ^ (2 * N + 1) := by
      intro a k
      have ha_coe : (a.1.toNat : ℤ) = a.1 := Int.toNat_of_nonneg (by linarith [(hFM a.1 a.2).1])
      have hs1 : (∑ j : Fin N, ((if j = k then a.1.toNat else 0 : ℕ) : ℤ) * B ^ j.1) =
          a.1 * B ^ k.1 :=
        (Finset.sum_eq_single k (fun j _ hjk ↦ by simp [hjk])
          (fun hk ↦ False.elim (hk (Finset.mem_univ k)))).trans (by simp [ha_coe])
      have hs2 : (∑ j : Fin N, ((if j = k then 1 else 0 : ℕ) : ℤ) * B ^ (N + j.1)) =
          B ^ (N + k.1) :=
        (Finset.sum_eq_single k (fun j _ hjk ↦ by simp [hjk])
          (fun hk ↦ False.elim (hk (Finset.mem_univ k)))).trans (by simp)
      rw [hs1, hs2, Nat.cast_zero, zero_mul, add_zero, blockAtom_def]
    have hheavy_sum : heavyBlockAtom B N =
        (∑ j : Fin N, ((0 : ℕ) : ℤ) * B ^ j.1) +
          (∑ j : Fin N, ((0 : ℕ) : ℤ) * B ^ (N + j.1)) + ((1 : ℕ) : ℤ) * B ^ (2 * N + 1) := by
      simp [heavyBlockAtom_def]
    have hval_lt : ∀ (a : ↥F) (k j : Fin N),
        ((if j = k then a.1.toNat else 0 : ℕ) : ℤ) < B := by
      intro a k j; split_ifs
      · rw [Int.toNat_of_nonneg (by linarith [(hFM a.1 a.2).1])]
        exact (hFM a.1 a.2).2.trans_lt hMB
      · exact hB0
    have hcnt_lt : ∀ k j : Fin N, ((if j = k then 1 else 0 : ℕ) : ℤ) < B := by
      intro k j; split_ifs <;> [exact h1B; exact hB0]
    intro x₁ x₂ heq
    rcases x₁ with _ | ⟨a₁, k₁⟩ <;> rcases x₂ with _ | ⟨a₂, k₂⟩
    · rfl
    · simp only [separatedBlockEmbed_none, separatedBlockEmbed_some] at heq
      rw [hheavy_sum, hatom_sum a₂ k₂] at heq
      have h := (eq_of_block_radix_sum_eq hB2 (fun _ ↦ hB0) (hval_lt a₂ k₂)
        (fun _ ↦ hB0) (hcnt_lt k₂) h1B hB0 heq).2.2
      omega
    · simp only [separatedBlockEmbed_none, separatedBlockEmbed_some] at heq
      rw [hatom_sum a₁ k₁, hheavy_sum] at heq
      have h := (eq_of_block_radix_sum_eq hB2 (hval_lt a₁ k₁) (fun _ ↦ hB0)
        (hcnt_lt k₁) (fun _ ↦ hB0) hB0 h1B heq).2.2
      omega
    · simp only [separatedBlockEmbed_some] at heq
      rw [hatom_sum a₁ k₁, hatom_sum a₂ k₂] at heq
      obtain ⟨hval, hcnt, _⟩ := eq_of_block_radix_sum_eq hB2
        (hval_lt a₁ k₁) (hval_lt a₂ k₂) (hcnt_lt k₁) (hcnt_lt k₂) hB0 hB0 heq
      have hk : k₁ = k₂ := by
        have hk1 := congrFun hcnt k₁; simp only [ite_true] at hk1
        by_contra hne; simp [hne] at hk1
      subst hk
      have ha1 := congrFun hval k₁; simp only [ite_true] at ha1
      have h1_coe : (a₁.1.toNat : ℤ) = a₁.1 :=
        Int.toNat_of_nonneg (by linarith [(hFM a₁.1 a₁.2).1])
      have h2_coe : (a₂.1.toNat : ℤ) = a₂.1 :=
        Int.toNat_of_nonneg (by linarith [(hFM a₂.1 a₂.2).1])
      have ha : a₁ = a₂ := Subtype.ext (by rw [← h1_coe, ← h2_coe, ha1])
      rw [ha]

/-- Injectivity of `(a, k) ↦ blockAtom B N k a` on `F × Fin N`. -/
theorem blockAtom_injOn {h M : ℕ} (hh : 2 ≤ h) {F : Finset ℤ}
    (hFM : ∀ a ∈ F, (1 : ℤ) ≤ a ∧ a ≤ M) {B : ℤ} (hB : (h * M : ℤ) < B) {N : ℕ}
    {a₁ a₂ : ℤ} (ha₁ : a₁ ∈ F) (ha₂ : a₂ ∈ F) {k₁ k₂ : ℕ} (hk₁ : k₁ < N) (hk₂ : k₂ < N)
    (heq : blockAtom B N k₁ a₁ = blockAtom B N k₂ a₂) :
    a₁ = a₂ ∧ k₁ = k₂ := by
  have hinj := @separatedBlockEmbed_injective h M hh F hFM B hB N
    (some (⟨a₁, ha₁⟩, ⟨k₁, hk₁⟩)) (some (⟨a₂, ha₂⟩, ⟨k₂, hk₂⟩)) heq
  injection hinj with hpair
  exact ⟨congrArg Subtype.val (Prod.mk.inj hpair).1, congrArg Fin.val (Prod.mk.inj hpair).2⟩

/-- Exact cardinality $|A_{F,N}| = |F| N$ when $F \subseteq \{1, \dots, M\}$, $h \ge 2$, and
$B > h M$. -/
theorem card_separatedBlockSet {h M : ℕ} (hh : 2 ≤ h) {F : Finset ℤ}
    (hFM : ∀ a ∈ F, (1 : ℤ) ≤ a ∧ a ≤ M) {B : ℤ} (hB : (h * M : ℤ) < B) (N : ℕ) :
    (separatedBlockSet F B N).card = F.card * N := by
  rw [separatedBlockSet_def, Finset.card_image_of_injOn, Finset.card_product, Finset.card_range]
  intro ⟨a₁, k₁⟩ h₁ ⟨a₂, k₂⟩ h₂ heq
  obtain ⟨ha, hk⟩ := blockAtom_injOn hh hFM hB (Finset.mem_product.mp h₁).1
    (Finset.mem_product.mp h₂).1 (Finset.mem_range.mp (Finset.mem_product.mp h₁).2)
    (Finset.mem_range.mp (Finset.mem_product.mp h₂).2) heq
  exact Prod.ext ha hk

/-- The heavy atom $y = B^{2N+1}$ does not belong to $A_{F,N}$. -/
theorem heavyBlockAtom_notMem_separatedBlockSet {h M : ℕ} (hh : 2 ≤ h) {F : Finset ℤ}
    (hFM : ∀ a ∈ F, (1 : ℤ) ≤ a ∧ a ≤ M) {B : ℤ} (hB : (h * M : ℤ) < B) (N : ℕ) :
    heavyBlockAtom B N ∉ separatedBlockSet F B N := by
  rw [mem_separatedBlockSet_iff]
  rintro ⟨a, ha, k, hk, heq⟩
  have hinj := @separatedBlockEmbed_injective h M hh F hFM B hB N
    (some (⟨a, ha⟩, ⟨k, hk⟩)) none heq
  cases hinj

/-- Base distribution on `Option (↥F × Fin N)` giving probability $1 - q$ to `none` and
probability $q / (|F| N)$ to each `some (a, k)`. -/
noncomputable def separatedBlockBasePMF (F : Finset ℤ) (hF : F.Nonempty) {N : ℕ} (hN : 1 ≤ N)
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) : PMF (Option (↥F × Fin N)) :=
  PMF.ofFintype
    (fun x ↦ match x with
      | none => ENNReal.ofReal (1 - q)
      | some _ => ENNReal.ofReal (q / (F.card * N)))
    (by
      rw [Fintype.sum_option, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
        Fintype.card_coe, Fintype.card_fin, nsmul_eq_mul]
      have hFN_pos : (0 : ℝ) < (F.card : ℝ) * (N : ℝ) :=
        mul_pos (Nat.cast_pos.mpr hF.card_pos) (Nat.cast_pos.mpr (by omega))
      have hcast : ((F.card * N : ℕ) : ℝ≥0∞) = ENNReal.ofReal ((F.card : ℝ) * (N : ℝ)) := by
        rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
          ENNReal.ofReal_natCast, Nat.cast_mul]
      rw [hcast, ← ENNReal.ofReal_mul hFN_pos.le, mul_div_cancel₀ _ hFN_pos.ne',
        ← ENNReal.ofReal_add (sub_nonneg.mpr hq1) hq0, sub_add_cancel, ENNReal.ofReal_one])

/-- Definitional unfolding of `separatedBlockBasePMF` at a point. -/
theorem separatedBlockBasePMF_def (F : Finset ℤ) (hF : F.Nonempty) {N : ℕ} (hN : 1 ≤ N)
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (x : Option (↥F × Fin N)) :
    separatedBlockBasePMF F hF hN hq0 hq1 x = match x with
      | none => ENNReal.ofReal (1 - q)
      | some _ => ENNReal.ofReal (q / (F.card * N)) := by
  rcases x with _ | _ <;> simp [separatedBlockBasePMF]

@[simp]
theorem separatedBlockBasePMF_apply_none (F : Finset ℤ) (hF : F.Nonempty) {N : ℕ} (hN : 1 ≤ N)
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    separatedBlockBasePMF F hF hN hq0 hq1 none = ENNReal.ofReal (1 - q) :=
  separatedBlockBasePMF_def F hF hN hq0 hq1 none

@[simp]
theorem separatedBlockBasePMF_apply_some (F : Finset ℤ) (hF : F.Nonempty) {N : ℕ} (hN : 1 ≤ N)
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (ak : ↥F × Fin N) :
    separatedBlockBasePMF F hF hN hq0 hq1 (some ak) = ENNReal.ofReal (q / (F.card * N)) :=
  separatedBlockBasePMF_def F hF hN hq0 hq1 (some ak)

theorem support_separatedBlockBasePMF (F : Finset ℤ) (hF : F.Nonempty) {N : ℕ} (hN : 1 ≤ N)
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    (separatedBlockBasePMF F hF hN hq0.le hq1.le).support = Set.univ := by
  ext x; simp only [PMF.mem_support_iff, Set.mem_univ, iff_true]
  rcases x with _ | ak
  · rw [separatedBlockBasePMF_apply_none]; exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hq1)).ne'
  · rw [separatedBlockBasePMF_apply_some]
    have hFN_pos : (0 : ℝ) < (F.card : ℝ) * (N : ℝ) :=
      mul_pos (Nat.cast_pos.mpr hF.card_pos) (Nat.cast_pos.mpr (by omega))
    exact (ENNReal.ofReal_pos.mpr (div_pos hq0 hFN_pos)).ne'

/-- The separated-block template distribution $Y^{(q)}_{F,N}$ on $\mathbb{Z}$, assigning mass
$1 - q$ to the heavy atom $y = B^{2N+1}$ and mass $q / (|F| N)$ to each block atom in $A_{F,N}$. -/
noncomputable def separatedBlockPMF (F : Finset ℤ) (hF : F.Nonempty) (B : ℤ) {N : ℕ}
    (hN : 1 ≤ N) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) : PMF ℤ :=
  (separatedBlockBasePMF F hF hN hq0 hq1).map (separatedBlockEmbed F B N)

/-- Definitional unfolding of `separatedBlockPMF`. -/
theorem separatedBlockPMF_def (F : Finset ℤ) (hF : F.Nonempty) (B : ℤ) {N : ℕ}
    (hN : 1 ≤ N) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    separatedBlockPMF F hF B hN hq0 hq1 =
      (separatedBlockBasePMF F hF hN hq0 hq1).map (separatedBlockEmbed F B N) := by rfl

/-- Mass of `separatedBlockPMF` at `heavyBlockAtom B N`. -/
theorem separatedBlockPMF_apply_heavyBlockAtom {h M : ℕ} (hh : 2 ≤ h) {F : Finset ℤ}
    (hF : F.Nonempty) (hFM : ∀ a ∈ F, (1 : ℤ) ≤ a ∧ a ≤ M) {B : ℤ} (hB : (h * M : ℤ) < B)
    {N : ℕ} (hN : 1 ≤ N) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    separatedBlockPMF F hF B hN hq0 hq1 (heavyBlockAtom B N) = ENNReal.ofReal (1 - q) := by
  have hinj := separatedBlockEmbed_injective hh hFM hB N
  rw [separatedBlockPMF_def, PMF.map_apply]
  refine (tsum_eq_single none fun x hx ↦ ?_).trans ?_
  · split_ifs with heq
    · exact False.elim (hx (hinj (heq.symm.trans (separatedBlockEmbed_none F B N))))
    · rfl
  · split_ifs with heq
    · exact separatedBlockBasePMF_apply_none F hF hN hq0 hq1
    · exact False.elim (heq (separatedBlockEmbed_none F B N).symm)

/-- Mass of `separatedBlockPMF` at each block atom `blockAtom B N k a`. -/
theorem separatedBlockPMF_apply_blockAtom {h M : ℕ} (hh : 2 ≤ h) {F : Finset ℤ}
    (hF : F.Nonempty) (hFM : ∀ a ∈ F, (1 : ℤ) ≤ a ∧ a ≤ M) {B : ℤ} (hB : (h * M : ℤ) < B)
    {N : ℕ} (hN : 1 ≤ N) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {k : ℕ} (hk : k < N) {a : ℤ} (ha : a ∈ F) :
    separatedBlockPMF F hF B hN hq0 hq1 (blockAtom B N k a) =
      ENNReal.ofReal (q / (F.card * N)) := by
  have hinj := separatedBlockEmbed_injective hh hFM hB N
  let ak : ↥F × Fin N := (⟨a, ha⟩, ⟨k, hk⟩)
  rw [separatedBlockPMF_def, PMF.map_apply]
  refine (tsum_eq_single (some ak) fun x hx ↦ ?_).trans ?_
  · split_ifs with heq
    · exact False.elim (hx (hinj (heq.symm.trans (separatedBlockEmbed_some F B N ak))))
    · rfl
  · split_ifs with heq
    · exact separatedBlockBasePMF_apply_some F hF hN hq0 hq1 ak
    · exact False.elim (heq (separatedBlockEmbed_some F B N ak).symm)

/-- Support characterization of `separatedBlockPMF` when $0 < q < 1$:
$\mathrm{supp}\, Y^{(q)}_{F,N} = A_{F,N} \cup \{y\}$. -/
theorem support_separatedBlockPMF (F : Finset ℤ) (hF : F.Nonempty) (B : ℤ) {N : ℕ}
    (hN : 1 ≤ N) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    (separatedBlockPMF F hF B hN hq0.le hq1.le).support =
      ((separatedBlockSet F B N ∪ {heavyBlockAtom B N} : Finset ℤ) : Set ℤ) := by
  rw [separatedBlockPMF_def, PMF.support_map, support_separatedBlockBasePMF F hF hN hq0 hq1,
    Set.image_univ]
  ext z
  simp only [Set.mem_range, Finset.coe_union, Finset.coe_singleton, Set.mem_union,
    Finset.mem_coe, mem_separatedBlockSet_iff, Set.mem_singleton_iff]
  constructor
  · rintro (⟨_ | ⟨⟨a, ha⟩, ⟨k, hk⟩⟩, rfl⟩)
    · exact Or.inr rfl
    · exact Or.inl ⟨a, ha, k, hk, rfl⟩
  · rintro (⟨a, ha, k, hk, rfl⟩ | rfl)
    · exact ⟨some (⟨a, ha⟩, ⟨k, hk⟩), rfl⟩
    · exact ⟨none, rfl⟩

end SeparatedBlocksTemplate

end Papers.arxiv_2609_23922
end
