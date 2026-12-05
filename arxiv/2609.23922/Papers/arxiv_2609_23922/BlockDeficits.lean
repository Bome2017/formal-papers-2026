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

public import Papers.arxiv_2609_23922.BlockInvariants

import Mathlib.Data.Finset.Sym
import Mathlib.Data.Fintype.Lattice

/-!
# Exact Rényi and Shannon Deficits of the Separated-Block Template

Exact power-sum loss, pure-block moment additivity, and Rényi/Shannon list deficits for the
separated-block template $Y^{(q)}_{F,N}$ on $\mathbb{Z}$ and its pure-block support $A_{F,N}$
from Jae Oh Woo, *"Rényi stability of $B_h$ sets: a two-order phase diagram and sharp deletion
principles"* (`arXiv:2609.23922`).

## Main declarations

* `Papers.arxiv_2609_23922.powerSumLoss_separatedBlockPMF`:
  exact $\alpha$-power-sum loss $\mathcal{L}_{\alpha,g}(s) = N r^{h\alpha}
  \mathcal{R}^{[g]}_{\alpha,h}(F)$.
* `Papers.arxiv_2609_23922.splitMomentDeficit_separatedBlockSet`:
  pure-block moment additivity $\mathcal{R}^{[g]}_{\alpha,h}(A_{F,N}) = N
  \mathcal{R}^{[g]}_{\alpha,h}(F)$.
* `Papers.arxiv_2609_23922.listSidonDeficit_separatedBlockPMF_denom_pos`,
  `Papers.arxiv_2609_23922.listSidonDeficit_separatedBlockPMF`:
  exact Rényi list deficit for $\alpha > 0$, $\alpha \ne 1$.
* `Papers.arxiv_2609_23922.listSidonDeficit_one_separatedBlockPMF`,
  `Papers.arxiv_2609_23922.listSidonDeficit_one_separatedBlockPMF_eq_div`:
  exact Shannon list deficit $\Delta^{[g]}_{1,h}(Y^{(q)}_{F,N}) = N \Lambda^{[g]}_h(F) r^h$.

## Source correspondence

* `\label{lem:blocks}` Parts 4–5 and `\label{prop:momentsharp}` of `arXiv:2609.23922`.

## Formalization Notes

None.
-/

public section

open Set
open scoped BigOperators ENNReal

namespace Papers.arxiv_2609_23922

section Deficits

private def blockSym (F : Finset ℤ) (B : ℤ) (N h : ℕ) (k : Fin N) : Finset (Sym ℤ h) :=
  (F.sym h).image (Sym.map (blockAtom B N k.1))

private lemma blockSym_subset_union (F : Finset ℤ) (B : ℤ) (N h : ℕ) (k : Fin N) :
    blockSym F B N h k ⊆ (separatedBlockSet F B N ∪ {heavyBlockAtom B N}).sym h := by
  intro u hu; obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hu
  rw [Finset.mem_sym_iff]; intro x hx; obtain ⟨a, ha, rfl⟩ := Sym.mem_map.mp hx
  exact Finset.mem_union.mpr (Or.inl
    (blockAtom_mem_separatedBlockSet k (Finset.mem_sym_iff.mp hT a ha)))

private lemma pairwiseDisjoint_blockSym {h M : ℕ} (hh : 2 ≤ h) {F : Finset ℤ}
    (hFM : ∀ a ∈ F, (1 : ℤ) ≤ a ∧ a ≤ M) {B : ℤ} (hB : (h * M : ℤ) < B) (N : ℕ) :
    ((Finset.univ : Finset (Fin N)) : Set (Fin N)).PairwiseDisjoint (blockSym F B N h) := by
  intro k₁ _ k₂ _ hne; refine Finset.disjoint_left.mpr fun u hu₁ hu₂ ↦ hne ?_
  obtain ⟨T₁, hT₁, rfl⟩ := Finset.mem_image.mp hu₁
  obtain ⟨T₂, hT₂, heq⟩ := Finset.mem_image.mp hu₂
  exact (blockSym_eq_iff hh hFM hB hT₁ hT₂ heq.symm).1

private lemma symSum_eq_imp_same_block {h M : ℕ} (hh : 2 ≤ h) {F : Finset ℤ} (hF : F.Nonempty)
    (hFM : ∀ a ∈ F, (1 : ℤ) ≤ a ∧ a ≤ M) (hFh1 : Set.IsAddSidonOfOrder (F : Set ℤ) (h - 1) 1)
    {B : ℤ} (hB : (h * M : ℤ) < B) {N : ℕ} {k : Fin N} {u u' : Sym ℤ h}
    (hu : u ∈ blockSym F B N h k)
    (hu' : u' ∈ (separatedBlockSet F B N ∪ {heavyBlockAtom B N}).sym h)
    (hsum : symSum h u' = symSum h u) : u' ∈ blockSym F B N h k := by
  by_cases heq : u' = u
  · exact heq ▸ hu
  · obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨k', T', T₀, hT', hT₀, _, _, rfl, heq_u⟩ :=
      (symSum_eq_on_separatedBlock_union_iff hh hF hFM hFh1 hB hu'
        (blockSym_subset_union F B N h k hu)).mp ⟨heq, hsum⟩
    obtain ⟨rfl, _⟩ := blockSym_eq_iff hh hFM hB hT hT₀ heq_u
    exact Finset.mem_image_of_mem _ hT'

private lemma symSum_inj_outside_blocks {h M : ℕ} (hh : 2 ≤ h) {F : Finset ℤ} (hF : F.Nonempty)
    (hFM : ∀ a ∈ F, (1 : ℤ) ≤ a ∧ a ≤ M) (hFh1 : Set.IsAddSidonOfOrder (F : Set ℤ) (h - 1) 1)
    {B : ℤ} (hB : (h * M : ℤ) < B) {N : ℕ} {u u' : Sym ℤ h}
    (hu : u ∈ (separatedBlockSet F B N ∪ {heavyBlockAtom B N}).sym h \
      Finset.univ.biUnion (blockSym F B N h))
    (hu' : u' ∈ (separatedBlockSet F B N ∪ {heavyBlockAtom B N}).sym h)
    (hsum : symSum h u' = symSum h u) : u' = u := by
  by_contra hne
  obtain ⟨k, _, T₂, _, hT₂, _, _, _, rfl⟩ :=
    (symSum_eq_on_separatedBlock_union_iff hh hF hFM hFh1 hB hu' (Finset.mem_sdiff.mp hu).1).mp
      ⟨hne, hsum⟩
  exact (Finset.mem_sdiff.mp hu).2
    (Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, Finset.mem_image_of_mem _ hT₂⟩)

private lemma multisetLaw_separatedBlockPMF_eq_zero_outside {F : Finset ℤ} (hF : F.Nonempty)
    {B : ℤ} {N h : ℕ} (hN : 1 ≤ N) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {u : Sym ℤ h}
    (hu : u ∉ (separatedBlockSet F B N ∪ {heavyBlockAtom B N}).sym h) :
    multisetLaw (separatedBlockPMF F hF B hN hq0 hq1) h u = 0 := by
  refine (PMF.apply_eq_zero_iff _ u).mpr fun hsupp ↦ hu (Finset.mem_sym_iff.mpr fun z hz ↦ ?_)
  have hz_supp := (mem_support_multisetLaw_iff _ h u).mp hsupp z hz
  rw [separatedBlockPMF_def, PMF.support_map] at hz_supp
  obtain ⟨x, _, rfl⟩ := hz_supp; exact mem_union_heavy_iff_exists_embed.mpr ⟨x, rfl⟩

private lemma map_multisetLaw_separatedBlockPMF_toReal {F : Finset ℤ} (hF : F.Nonempty) {B : ℤ}
    {N h : ℕ} (hN : 1 ≤ N) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {Z : Type*} [DecidableEq Z]
    (π : Sym ℤ h → Z) (z : Z) :
    (((multisetLaw (separatedBlockPMF F hF B hN hq0 hq1) h).map π) z).toReal =
      ∑ u ∈ (separatedBlockSet F B N ∪ {heavyBlockAtom B N}).sym h with π u = z,
        (multisetLaw (separatedBlockPMF F hF B hN hq0 hq1) h u).toReal := by
  let qY := multisetLaw (separatedBlockPMF F hF B hN hq0 hq1) h
  let U := (separatedBlockSet F B N ∪ {heavyBlockAtom B N}).sym h
  have hmap_eq : (qY.map π) z = ∑ u ∈ U with π u = z, qY u := by
    rw [PMF.map_apply]
    refine (tsum_eq_sum (s := U.filter fun u ↦ π u = z) fun u hu ↦ ?_).trans
      (Finset.sum_congr rfl fun u hu ↦ ?_)
    · rw [Finset.mem_filter] at hu; split_ifs with hπ
      · exact multisetLaw_separatedBlockPMF_eq_zero_outside hF hN hq0 hq1 fun hm ↦ hu ⟨hm, hπ.symm⟩
      · rfl
    · split_ifs with hπ
      · rfl
      · exact False.elim (hπ (Finset.mem_filter.mp hu).2.symm)
  rw [hmap_eq, ENNReal.toReal_sum fun u _ ↦ qY.apply_ne_top u]

private lemma map_pi_outside_blocks_toReal {h g M : ℕ} (hh : 2 ≤ h) {F : Finset ℤ}
    (hF : F.Nonempty) (hFM : ∀ a ∈ F, (1 : ℤ) ≤ a ∧ a ≤ M)
    (hFh1 : Set.IsAddSidonOfOrder (F : Set ℤ) (h - 1) 1) {B : ℤ} (hB : (h * M : ℤ) < B)
    {N : ℕ} (hN : 1 ≤ N) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (χ : Sym ℤ h → Fin g) {u : Sym ℤ h}
    (hu : u ∈ (separatedBlockSet F B N ∪ {heavyBlockAtom B N}).sym h \
      Finset.univ.biUnion (blockSym F B N h)) :
    (((multisetLaw (separatedBlockPMF F hF B hN hq0 hq1) h).map
      (fun v ↦ (symSum h v, χ v))) (symSum h u, χ u)).toReal =
      (multisetLaw (separatedBlockPMF F hF B hN hq0 hq1) h u).toReal := by
  classical
  let U := (separatedBlockSet F B N ∪ {heavyBlockAtom B N}).sym h
  rw [map_multisetLaw_separatedBlockPMF_toReal hF hN hq0 hq1 (fun v ↦ (symSum h v, χ v))]
  have hfilt : (U.filter fun u' ↦ (symSum h u', χ u') = (symSum h u, χ u)) = {u} := by
    ext u'; simp only [Finset.mem_filter, Finset.mem_singleton]
    exact ⟨fun ⟨hu'U, hp⟩ ↦ symSum_inj_outside_blocks hh hF hFM hFh1 hB hu hu'U (Prod.mk.inj hp).1,
      by rintro rfl; exact ⟨(Finset.mem_sdiff.mp hu).1, rfl⟩⟩
  rw [hfilt, Finset.sum_singleton]

private lemma map_pi_block_toReal {h g M : ℕ} (hh : 2 ≤ h) {F : Finset ℤ} (hF : F.Nonempty)
    (hFM : ∀ a ∈ F, (1 : ℤ) ≤ a ∧ a ≤ M) (hFh1 : Set.IsAddSidonOfOrder (F : Set ℤ) (h - 1) 1)
    {B : ℤ} (hB : (h * M : ℤ) < B) {N : ℕ} (hN : 1 ≤ N) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (χ : Sym ℤ h → Fin g) (k : Fin N) {w : ℤ} {c : Fin g}
    (hwc : ∃ T₀ ∈ F.sym h, symSum h T₀ = w ∧ χ (T₀.map (blockAtom B N k.1)) = c) :
    (((multisetLaw (separatedBlockPMF F hF B hN hq0 hq1) h).map
      (fun u ↦ (symSum h u, χ u))) (w * B ^ k.1 + (h : ℤ) * B ^ (N + k.1), c)).toReal =
      (q / (F.card * N)) ^ h *
        ∑ T ∈ F.sym h with symSum h T = w ∧ χ (T.map (blockAtom B N k.1)) = c,
          (tupleMultiplicity T : ℝ) := by
  classical
  obtain ⟨a₀, ha₀⟩ := hF
  have hM1 : (1 : ℤ) ≤ M := (hFM a₀ ha₀).1.trans (hFM a₀ ha₀).2
  have hh2 : (2 : ℤ) ≤ h := by exact_mod_cast hh
  have hB_ne : (B : ℤ) ^ k.1 ≠ 0 := pow_ne_zero k.1 (by nlinarith)
  obtain ⟨T₀, hT₀, hw₀, _⟩ := hwc
  rw [map_multisetLaw_separatedBlockPMF_toReal ⟨a₀, ha₀⟩ hN hq0 hq1 (fun u ↦ (symSum h u, χ u))]
  have hfilt : (((separatedBlockSet F B N ∪ {heavyBlockAtom B N}).sym h).filter fun u ↦
      (symSum h u, χ u) = (w * B ^ k.1 + (h : ℤ) * B ^ (N + k.1), c)) =
      ((F.sym h).filter fun T ↦ symSum h T = w ∧ χ (T.map (blockAtom B N k.1)) = c).image
        (Sym.map (blockAtom B N k.1)) := by
    ext u; simp only [Finset.mem_filter, Finset.mem_image]
    refine ⟨fun ⟨huU, hp⟩ ↦ ?_, by
      rintro ⟨T, ⟨hT, hTs, hTc⟩, rfl⟩
      exact ⟨blockSym_subset_union F B N h k (Finset.mem_image_of_mem _ hT),
        Prod.ext ((symSum_map_blockAtom B N k.1 h T).trans (by rw [hTs])) hTc⟩⟩
    have hu_sum : symSum h u = symSum h (T₀.map (blockAtom B N k.1)) := by
      rw [symSum_map_blockAtom, hw₀]; exact (Prod.mk.inj hp).1
    obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp (symSum_eq_imp_same_block hh ⟨a₀, ha₀⟩ hFM hFh1 hB
      (Finset.mem_image_of_mem _ hT₀) huU hu_sum)
    have hs := (Prod.mk.inj hp).1; rw [symSum_map_blockAtom] at hs
    exact ⟨T, ⟨hT, mul_right_cancel₀ hB_ne (add_right_cancel hs), (Prod.mk.inj hp).2⟩, rfl⟩
  rw [hfilt, Finset.sum_image fun T₁ h1 T₂ h2 heq ↦
    (blockSym_eq_iff hh hFM hB (Finset.mem_filter.mp h1).1 (Finset.mem_filter.mp h2).1 heq).2,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun T hT ↦ ?_
  rw [multisetLaw_separatedBlockPMF_map_blockAtom hh ⟨a₀, ha₀⟩ hFM hB hN hq0 hq1 k
    (Finset.mem_filter.mp hT).1, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal (pow_nonneg (div_nonneg hq0 (by positivity)) h), mul_comm]

private lemma signed_block_moment_defect {G : Type*} [AddCommMonoid G] [DecidableEq G]
    {g h : ℕ} {α : ℝ} (hα0 : 0 < α) (hα1 : α ≠ 1) (F : Finset G) (χ : Sym G h → Fin g) :
    (if α < 1 then (1 : ℝ) else -1) *
        ((∑ u ∈ F.sym h, (tupleMultiplicity u : ℝ) ^ α) -
          ∑ zc ∈ (F.sym h).image (fun u ↦ (symSum h u, χ u)),
            (∑ u ∈ F.sym h with symSum h u = zc.1 ∧ χ u = zc.2, (tupleMultiplicity u : ℝ)) ^ α) =
      |(∑ u ∈ F.sym h, (tupleMultiplicity u : ℝ) ^ α) -
        ∑ zc ∈ (F.sym h).image (fun u ↦ (symSum h u, χ u)),
          (∑ u ∈ F.sym h with symSum h u = zc.1 ∧ χ u = zc.2, (tupleMultiplicity u : ℝ)) ^ α| := by
  let π (u : Sym G h) : G × Fin g := (symSum h u, χ u)
  have hpart : (∑ u ∈ F.sym h, (tupleMultiplicity u : ℝ) ^ α) =
      ∑ zc ∈ (F.sym h).image π,
        ∑ u ∈ F.sym h with symSum h u = zc.1 ∧ χ u = zc.2, (tupleMultiplicity u : ℝ) ^ α := by
    rw [← Finset.sum_fiberwise_of_maps_to (fun u hu ↦ Finset.mem_image_of_mem π hu)]
    exact Finset.sum_congr rfl fun zc _ ↦ by simp only [π, Prod.ext_iff]
  have hofReal_pow (S : Finset (Sym G h)) :
      ENNReal.ofReal ((∑ u ∈ S, (tupleMultiplicity u : ℝ)) ^ α) =
        (∑ u ∈ S, ENNReal.ofReal (tupleMultiplicity u : ℝ)) ^ α ∧
      ENNReal.ofReal (∑ u ∈ S, (tupleMultiplicity u : ℝ) ^ α) =
        ∑ u ∈ S, ENNReal.ofReal (tupleMultiplicity u : ℝ) ^ α :=
    ⟨by rw [← ENNReal.ofReal_rpow_of_nonneg (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _) hα0.le,
          ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ Nat.cast_nonneg _],
     by rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) α]
        exact Finset.sum_congr rfl fun _ _ ↦
          (ENNReal.ofReal_rpow_of_nonneg (Nat.cast_nonneg _) hα0.le).symm⟩
  rcases lt_or_gt_of_ne hα1 with hlt | hgt
  · have hle : (∑ zc ∈ (F.sym h).image π,
        (∑ u ∈ F.sym h with symSum h u = zc.1 ∧ χ u = zc.2, (tupleMultiplicity u : ℝ)) ^ α) ≤
        ∑ u ∈ F.sym h, (tupleMultiplicity u : ℝ) ^ α := by
      rw [hpart]; refine Finset.sum_le_sum fun zc _ ↦ ?_
      let S := (F.sym h).filter fun u ↦ symSum h u = zc.1 ∧ χ u = zc.2
      refine (ENNReal.ofReal_le_ofReal_iff
        (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) α)).mp ?_
      rw [(hofReal_pow S).1, (hofReal_pow S).2]; exact rpow_sum_le_sum_rpow _ hα0 hlt.le S
    rw [ite_eq_left_iff.mpr fun hn ↦ False.elim (hn hlt), one_mul,
      abs_of_nonneg (sub_nonneg.mpr hle)]
  · have hle : (∑ u ∈ F.sym h, (tupleMultiplicity u : ℝ) ^ α) ≤
        ∑ zc ∈ (F.sym h).image π,
          (∑ u ∈ F.sym h with symSum h u = zc.1 ∧ χ u = zc.2, (tupleMultiplicity u : ℝ)) ^ α := by
      rw [hpart]; refine Finset.sum_le_sum fun zc _ ↦ ?_
      let S := (F.sym h).filter fun u ↦ symSum h u = zc.1 ∧ χ u = zc.2
      refine (ENNReal.ofReal_le_ofReal_iff
        (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _) α)).mp ?_
      rw [(hofReal_pow S).1, (hofReal_pow S).2]; exact sum_rpow_le_rpow_sum _ hgt.le S
    rw [ite_eq_right_iff.mpr fun hlt' ↦ False.elim (lt_asymm hgt hlt'),
      abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]; ring

private def extendSymLab {G : Type*} [DecidableEq G] {g h : ℕ} (hg : 1 ≤ g) (F : Finset G)
    (φ : { u // u ∈ F.sym h } → Fin g) (u : Sym G h) : Fin g :=
  if hu : u ∈ F.sym h then φ ⟨u, hu⟩ else ⟨0, hg⟩

private lemma extendSymLab_mem {G : Type*} [DecidableEq G] {g h : ℕ} (hg : 1 ≤ g) (F : Finset G)
    (φ : { u // u ∈ F.sym h } → Fin g) {u : Sym G h} (hu : u ∈ F.sym h) :
    extendSymLab hg F φ u = φ ⟨u, hu⟩ := by unfold extendSymLab; split_ifs; rfl

private lemma exists_csInf_eq_on_sym_labelling {G : Type*} [DecidableEq G] {g h : ℕ}
    (hg : 1 ≤ g) (F : Finset G) (obj : (Sym G h → Fin g) → ℝ) (hnn : ∀ χ, 0 ≤ obj χ)
    (hcong : ∀ χ₁ χ₂ : Sym G h → Fin g, (∀ u ∈ F.sym h, χ₁ u = χ₂ u) → obj χ₁ = obj χ₂) :
    ∃ ψ : Sym G h → Fin g, sInf { r : ℝ | ∃ χ : Sym G h → Fin g, r = obj χ } = obj ψ := by
  classical
  have : Nonempty ({ u // u ∈ F.sym h } → Fin g) := ⟨fun _ ↦ ⟨0, hg⟩⟩
  have : Finite ({ u // u ∈ F.sym h } → Fin g) := Finite.of_fintype _
  obtain ⟨φ₀, hmin⟩ := Finite.exists_min (fun φ : { u // u ∈ F.sym h } → Fin g ↦
    obj (extendSymLab hg F φ))
  refine ⟨extendSymLab hg F φ₀, le_antisymm
    (csInf_le ⟨0, by rintro _ ⟨χ, rfl⟩; exact hnn χ⟩
      (Set.mem_ofPred.mpr ⟨extendSymLab hg F φ₀, rfl⟩))
    (le_csInf ⟨_, extendSymLab hg F φ₀, rfl⟩ ?_)⟩
  rintro _ ⟨χ, rfl⟩
  rw [← hcong (extendSymLab hg F (fun v ↦ χ v.1)) χ
    (fun u hu ↦ extendSymLab_mem hg F (fun v ↦ χ v.1) hu)]
  exact hmin (fun v ↦ χ v.1)

private lemma shannonLabObj_nonneg {G : Type*} [AddCommMonoid G] [DecidableEq G] {g h : ℕ}
    (F : Finset G) (χ : Sym G h → Fin g) :
    0 ≤ ∑ u ∈ F.sym h, (tupleMultiplicity u : ℝ) *
      Real.log ((∑ u' ∈ F.sym h with symSum h u' = symSum h u ∧ χ u' = χ u,
        (tupleMultiplicity u' : ℝ)) / (tupleMultiplicity u : ℝ)) :=
  Finset.sum_nonneg fun u hu ↦ mul_nonneg (Nat.cast_nonneg _)
    (Real.log_nonneg ((one_le_div (Nat.cast_pos.mpr (tupleMultiplicity_pos u))).mpr
      (Finset.single_le_sum (f := fun u' ↦ (tupleMultiplicity u' : ℝ))
        (fun _ _ ↦ Nat.cast_nonneg _) (Finset.mem_filter.mpr ⟨hu, rfl, rfl⟩))))

private lemma exists_attained_splitMomentDeficit {g h : ℕ} (hg : 1 ≤ g) (α : ℝ)
    {G : Type*} [AddCommMonoid G] [DecidableEq G] (F : Finset G) :
    ∃ ψ : Sym G h → Fin g, splitMomentDeficit g α h F =
      |(∑ u ∈ F.sym h, (tupleMultiplicity u : ℝ) ^ α) -
        ∑ zc ∈ (F.sym h).image (fun u ↦ (symSum h u, ψ u)),
          (∑ u ∈ F.sym h with symSum h u = zc.1 ∧ ψ u = zc.2, (tupleMultiplicity u : ℝ)) ^ α| := by
  rw [splitMomentDeficit_def]
  refine exists_csInf_eq_on_sym_labelling hg F _ (fun _ ↦ abs_nonneg _) fun χ₁ χ₂ h12 ↦ ?_
  have himg : (F.sym h).image (fun u ↦ (symSum h u, χ₁ u)) =
      (F.sym h).image (fun u ↦ (symSum h u, χ₂ u)) :=
    Finset.image_congr fun u hu ↦ Prod.ext rfl (h12 u (Finset.mem_coe.mp hu))
  rw [himg]; congr 2; refine Finset.sum_congr rfl fun zc _ ↦ ?_
  congr 1; refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext u; simp only [Finset.mem_filter]; exact and_congr_right fun hu ↦ by rw [h12 u hu]

private lemma exists_attained_splitShannonDeficit {g h : ℕ} (hg : 1 ≤ g)
    {G : Type*} [AddCommMonoid G] [DecidableEq G] (F : Finset G) :
    ∃ ψ : Sym G h → Fin g, splitShannonDeficit g h F =
      ∑ u ∈ F.sym h, (tupleMultiplicity u : ℝ) *
        Real.log ((∑ u' ∈ F.sym h with symSum h u' = symSum h u ∧ ψ u' = ψ u,
          (tupleMultiplicity u' : ℝ)) / (tupleMultiplicity u : ℝ)) := by
  rw [splitShannonDeficit_def]
  refine exists_csInf_eq_on_sym_labelling hg F _ (shannonLabObj_nonneg F)
    fun χ₁ χ₂ h12 ↦ Finset.sum_congr rfl fun u hu ↦ ?_
  congr 3; refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext u'; simp only [Finset.mem_filter]
  exact and_congr_right fun hu' ↦ by rw [h12 u' hu', h12 u hu]

private lemma exists_uniform_block_labelling {h M : ℕ} (hh : 2 ≤ h) {g : ℕ} (hg : 1 ≤ g)
    {F : Finset ℤ} (hFM : ∀ a ∈ F, (1 : ℤ) ≤ a ∧ a ≤ M) {B : ℤ} (hB : (h * M : ℤ) < B)
    (N : ℕ) (ψ : Sym ℤ h → Fin g) :
    ∃ χ : Sym ℤ h → Fin g, ∀ (k : Fin N) (T : Sym ℤ h),
      T ∈ F.sym h → χ (T.map (blockAtom B N k.1)) = ψ T := by
  classical
  let χ (u : Sym ℤ h) : Fin g :=
    if hex : ∃ (k : Fin N) (T : Sym ℤ h), T ∈ F.sym h ∧ u = T.map (blockAtom B N k.1)
    then ψ hex.choose_spec.choose else ⟨0, hg⟩
  refine ⟨χ, fun k T hT ↦ ?_⟩
  have hex : ∃ (k' : Fin N) (T' : Sym ℤ h),
      T' ∈ F.sym h ∧ T.map (blockAtom B N k.1) = T'.map (blockAtom B N k'.1) := ⟨k, T, hT, rfl⟩
  have hχ_eq : χ (T.map (blockAtom B N k.1)) = ψ hex.choose_spec.choose := by
    dsimp only [χ]; split_ifs; rfl
  rw [hχ_eq, ← (blockSym_eq_iff hh hFM hB hT hex.choose_spec.choose_spec.1
    hex.choose_spec.choose_spec.2).2]

private lemma renyiMoment_defect_separatedBlockPMF_eq {h g M : ℕ} (hh : 2 ≤ h) {F : Finset ℤ}
    (hF : F.Nonempty) (hFM : ∀ a ∈ F, (1 : ℤ) ≤ a ∧ a ≤ M)
    (hFh1 : Set.IsAddSidonOfOrder (F : Set ℤ) (h - 1) 1) {B : ℤ} (hB : (h * M : ℤ) < B)
    {N : ℕ} (hN : 1 ≤ N) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≠ 1)
    (χ : Sym ℤ h → Fin g) :
    realRenyiMoment α (multisetLaw (separatedBlockPMF F hF B hN hq0 hq1) h) -
        realRenyiMoment α ((multisetLaw (separatedBlockPMF F hF B hN hq0 hq1) h).map
          (fun u ↦ (symSum h u, χ u))) =
      (if α < 1 then (1 : ℝ) else -1) * (q / (F.card * N)) ^ ((h : ℝ) * α) *
        ∑ k : Fin N, |(∑ T ∈ F.sym h, (tupleMultiplicity T : ℝ) ^ α) -
          ∑ wc ∈ (F.sym h).image (fun T ↦ (symSum h T, χ (T.map (blockAtom B N k.1)))),
            (∑ T ∈ F.sym h with symSum h T = wc.1 ∧ χ (T.map (blockAtom B N k.1)) = wc.2,
              (tupleMultiplicity T : ℝ)) ^ α| := by
  classical
  let qY := multisetLaw (separatedBlockPMF F hF B hN hq0 hq1) h
  let π (u : Sym ℤ h) : ℤ × Fin g := (symSum h u, χ u)
  let U := (separatedBlockSet F B N ∪ {heavyBlockAtom B N}).sym h
  let Blk := Finset.univ.biUnion (blockSym F B N h)
  let Mix := U \ Blk
  let r : ℝ := q / (F.card * N)
  have hr_nn : 0 ≤ r := div_nonneg hq0 (by positivity)
  have hB_ne (k : ℕ) : (B : ℤ) ^ k ≠ 0 := by
    obtain ⟨a₀, ha₀⟩ := hF
    have hM1 : (1 : ℤ) ≤ M := (hFM a₀ ha₀).1.trans (hFM a₀ ha₀).2
    have hh2 : (2 : ℤ) ≤ h := by exact_mod_cast hh
    exact pow_ne_zero k (by nlinarith)
  have hBlk_sub : Blk ⊆ U := Finset.biUnion_subset.mpr fun k _ ↦ blockSym_subset_union F B N h k
  have hMU : realRenyiMoment α qY = ∑ u ∈ U, (qY u).toReal ^ α := by
    have hmom : renyiMoment α qY = ∑ u ∈ U, qY u ^ α := by
      rw [renyiMoment_def]; refine tsum_eq_sum fun u hu ↦ ?_
      rw [multisetLaw_separatedBlockPMF_eq_zero_outside hF hN hq0 hq1 hu,
        ENNReal.zero_rpow_of_pos hα0]
    rw [realRenyiMoment_def, hmom,
      ENNReal.toReal_sum fun u _ ↦ ENNReal.rpow_ne_top_of_nonneg hα0.le (qY.apply_ne_top u)]
    exact Finset.sum_congr rfl fun u _ ↦ (ENNReal.toReal_rpow (qY u) α).symm
  have hMmap : realRenyiMoment α (qY.map π) = ∑ zc ∈ U.image π, ((qY.map π) zc).toReal ^ α := by
    have hmom : renyiMoment α (qY.map π) = ∑ zc ∈ U.image π, ((qY.map π) zc) ^ α := by
      rw [renyiMoment_def]; refine tsum_eq_sum fun zc hzc ↦ ?_
      have htr0 : ((qY.map π) zc).toReal = 0 := by
        rw [map_multisetLaw_separatedBlockPMF_toReal hF hN hq0 hq1 π zc]
        exact Finset.sum_eq_zero fun u hu ↦ False.elim (hzc (Finset.mem_image.mpr
          ⟨u, (Finset.mem_filter.mp hu).1, (Finset.mem_filter.mp hu).2⟩))
      rw [((ENNReal.toReal_eq_zero_iff _).mp htr0).resolve_right ((qY.map π).apply_ne_top zc),
        ENNReal.zero_rpow_of_pos hα0]
    rw [realRenyiMoment_def, hmom, ENNReal.toReal_sum fun zc _ ↦
      ENNReal.rpow_ne_top_of_nonneg hα0.le ((qY.map π).apply_ne_top zc)]
    exact Finset.sum_congr rfl fun zc _ ↦ (ENNReal.toReal_rpow ((qY.map π) zc) α).symm
  have hU_split : ∑ u ∈ U, (qY u).toReal ^ α =
      (∑ k : Fin N, ∑ u ∈ blockSym F B N h k, (qY u).toReal ^ α) +
        ∑ u ∈ Mix, (qY u).toReal ^ α := by
    rw [← Finset.sum_biUnion (pairwiseDisjoint_blockSym hh hFM hB N), add_comm,
      Finset.sum_sdiff hBlk_sub]
  have hdisj_img_blk : ((Finset.univ : Finset (Fin N)) : Set (Fin N)).PairwiseDisjoint
      (fun k ↦ (blockSym F B N h k).image π) := by
    intro k₁ _ k₂ _ hne; refine Finset.disjoint_left.mpr fun zc h1 h2 ↦ hne ?_
    obtain ⟨u₁, hu₁, heq₁⟩ := Finset.mem_image.mp h1
    obtain ⟨u₂, hu₂, heq₂⟩ := Finset.mem_image.mp h2
    have hu₂_in1 := symSum_eq_imp_same_block hh hF hFM hFh1 hB hu₁
      (blockSym_subset_union F B N h k₂ hu₂) (Prod.mk.inj (heq₂.trans heq₁.symm)).1
    exact by_contra fun hk ↦ Finset.disjoint_left.mp
      (pairwiseDisjoint_blockSym hh hFM hB N (Finset.mem_univ k₁) (Finset.mem_univ k₂) hk)
      hu₂_in1 hu₂
  have hdisj_blk_mix : Disjoint (Blk.image π) (Mix.image π) := by
    refine Finset.disjoint_left.mpr fun zc hb hm ↦ ?_
    obtain ⟨u₁, hu₁, heq₁⟩ := Finset.mem_image.mp hb
    obtain ⟨u₂, hu₂, heq₂⟩ := Finset.mem_image.mp hm
    exact (Finset.mem_sdiff.mp hu₂).2
      (symSum_inj_outside_blocks hh hF hFM hFh1 hB hu₂ (hBlk_sub hu₁)
        (Prod.mk.inj (heq₁.trans heq₂.symm)).1 ▸ hu₁)
  have himg_blk : Blk.image π = Finset.univ.biUnion (fun k ↦ (blockSym F B N h k).image π) := by
    ext zc; simp only [Blk, Finset.mem_image, Finset.mem_biUnion, Finset.mem_univ, true_and]
    exact ⟨fun ⟨u, ⟨k, hu⟩, hπ⟩ ↦ ⟨k, u, hu, hπ⟩, fun ⟨k, u, hu, hπ⟩ ↦ ⟨u, ⟨k, hu⟩, hπ⟩⟩
  have himg_split : ∑ zc ∈ U.image π, ((qY.map π) zc).toReal ^ α =
      (∑ k : Fin N, ∑ zc ∈ (blockSym F B N h k).image π, ((qY.map π) zc).toReal ^ α) +
        ∑ zc ∈ Mix.image π, ((qY.map π) zc).toReal ^ α := by
    rw [(Finset.union_sdiff_of_subset hBlk_sub).symm, Finset.image_union,
      Finset.sum_union hdisj_blk_mix, himg_blk, Finset.sum_biUnion hdisj_img_blk]
  have hMix_eq : ∑ zc ∈ Mix.image π, ((qY.map π) zc).toReal ^ α =
      ∑ u ∈ Mix, (qY u).toReal ^ α := by
    rw [Finset.sum_image fun u₁ hu₁ u₂ hu₂ hp ↦ symSum_inj_outside_blocks hh hF hFM hFh1 hB hu₂
      (Finset.mem_sdiff.mp hu₁).1 (Prod.mk.inj hp).1]
    exact Finset.sum_congr rfl fun u hu ↦
      congrArg (· ^ α) (map_pi_outside_blocks_toReal hh hF hFM hFh1 hB hN hq0 hq1 χ hu)
  have hr_pow : (r ^ h) ^ α = r ^ ((h : ℝ) * α) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr_nn]
  have hinj_atom (k : Fin N) : Set.InjOn (Sym.map (blockAtom B N k.1)) (F.sym h) :=
    fun T₁ hT₁ T₂ hT₂ heq ↦ (blockSym_eq_iff hh hFM hB hT₁ hT₂ heq).2
  have hblk_U (k : Fin N) : ∑ u ∈ blockSym F B N h k, (qY u).toReal ^ α =
      r ^ ((h : ℝ) * α) * ∑ T ∈ F.sym h, (tupleMultiplicity T : ℝ) ^ α := by
    rw [blockSym, Finset.sum_image (hinj_atom k), Finset.mul_sum]
    refine Finset.sum_congr rfl fun T hT ↦ ?_
    rw [multisetLaw_separatedBlockPMF_map_blockAtom hh hF hFM hB hN hq0 hq1 k hT,
      ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal (pow_nonneg hr_nn h),
      Real.mul_rpow (Nat.cast_nonneg _) (pow_nonneg hr_nn h), hr_pow, mul_comm]
  have hblk_map (k : Fin N) :
      ∑ zc ∈ (blockSym F B N h k).image π, ((qY.map π) zc).toReal ^ α = r ^ ((h : ℝ) * α) *
        ∑ wc ∈ (F.sym h).image (fun T ↦ (symSum h T, χ (T.map (blockAtom B N k.1)))),
          (∑ T ∈ F.sym h with symSum h T = wc.1 ∧ χ (T.map (blockAtom B N k.1)) = wc.2,
            (tupleMultiplicity T : ℝ)) ^ α := by
    let ψ_k (wc : ℤ × Fin g) : ℤ × Fin g := (wc.1 * B ^ k.1 + (h : ℤ) * B ^ (N + k.1), wc.2)
    have himg_eq : (blockSym F B N h k).image π =
        ((F.sym h).image (fun T ↦ (symSum h T, χ (T.map (blockAtom B N k.1))))).image ψ_k := by
      rw [blockSym, Finset.image_image, Finset.image_image]
      exact Finset.image_congr fun T _ ↦ Prod.ext (symSum_map_blockAtom B N k.1 h T) rfl
    rw [himg_eq, Finset.sum_image fun wc₁ _ wc₂ _ h12 ↦
      Prod.ext (mul_right_cancel₀ (hB_ne k.1) (add_right_cancel (Prod.mk.inj h12).1))
        (Prod.mk.inj h12).2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun wc hwc ↦ ?_
    obtain ⟨T₀, hT₀, hwc₀⟩ := Finset.mem_image.mp hwc
    rw [map_pi_block_toReal hh hF hFM hFh1 hB hN hq0 hq1 χ k
      ⟨T₀, hT₀, (Prod.mk.inj hwc₀).1, (Prod.mk.inj hwc₀).2⟩,
      Real.mul_rpow (pow_nonneg hr_nn h) (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _), hr_pow]
  rw [hMU, hMmap, hU_split, himg_split, hMix_eq, add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]
  let ς : ℝ := if α < 1 then 1 else -1
  have hς_sq : ς * ς = 1 := by dsimp [ς]; split_ifs <;> norm_num
  have hstep (k : Fin N) :
      (∑ u ∈ blockSym F B N h k, (qY u).toReal ^ α) -
        ∑ zc ∈ (blockSym F B N h k).image π, ((qY.map π) zc).toReal ^ α =
      ς * r ^ ((h : ℝ) * α) * |(∑ T ∈ F.sym h, (tupleMultiplicity T : ℝ) ^ α) -
        ∑ wc ∈ (F.sym h).image (fun T ↦ (symSum h T, χ (T.map (blockAtom B N k.1)))),
          (∑ T ∈ F.sym h with symSum h T = wc.1 ∧ χ (T.map (blockAtom B N k.1)) = wc.2,
            (tupleMultiplicity T : ℝ)) ^ α| := by
    rw [hblk_U k, hblk_map k, ← mul_sub,
      ← signed_block_moment_defect hα0 hα1 F (fun T ↦ χ (T.map (blockAtom B N k.1)))]
    dsimp only [ς]; linear_combination
      r ^ ((h : ℝ) * α) * ((∑ T ∈ F.sym h, (tupleMultiplicity T : ℝ) ^ α) -
        ∑ wc ∈ (F.sym h).image (fun T ↦ (symSum h T, χ (T.map (blockAtom B N k.1)))),
          (∑ T ∈ F.sym h with symSum h T = wc.1 ∧ χ (T.map (blockAtom B N k.1)) = wc.2,
            (tupleMultiplicity T : ℝ)) ^ α) * hς_sq.symm
  rw [Finset.sum_congr rfl fun k _ ↦ hstep k, ← Finset.mul_sum]

private lemma exists_optimal_block_labelling_moment {h g M : ℕ} (hh : 2 ≤ h) (hg : 1 ≤ g)
    {F : Finset ℤ} (hF : F.Nonempty) (hFM : ∀ a ∈ F, (1 : ℤ) ≤ a ∧ a ≤ M)
    (hFh1 : Set.IsAddSidonOfOrder (F : Set ℤ) (h - 1) 1) {B : ℤ} (hB : (h * M : ℤ) < B)
    {N : ℕ} (hN : 1 ≤ N) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≠ 1) :
    ∃ χ₀ : Sym ℤ h → Fin g,
      realRenyiMoment α (multisetLaw (separatedBlockPMF F hF B hN hq0 hq1) h) -
        realRenyiMoment α ((multisetLaw (separatedBlockPMF F hF B hN hq0 hq1) h).map
          (fun u ↦ (symSum h u, χ₀ u))) =
      (if α < 1 then (1 : ℝ) else -1) * (N : ℝ) * (q / (F.card * N)) ^ ((h : ℝ) * α) *
        splitMomentDeficit g α h F := by
  obtain ⟨ψ₀, hψ₀⟩ := exists_attained_splitMomentDeficit hg α F
  obtain ⟨χ₀, hχ₀⟩ := exists_uniform_block_labelling hh hg hFM hB N ψ₀
  refine ⟨χ₀, ?_⟩
  rw [renyiMoment_defect_separatedBlockPMF_eq hh hF hFM hFh1 hB hN hq0 hq1 hα0 hα1 χ₀]
  have hpt (k : Fin N) :
      |(∑ T ∈ F.sym h, (tupleMultiplicity T : ℝ) ^ α) -
        ∑ wc ∈ (F.sym h).image (fun T ↦ (symSum h T, χ₀ (T.map (blockAtom B N k.1)))),
          (∑ T ∈ F.sym h with symSum h T = wc.1 ∧ χ₀ (T.map (blockAtom B N k.1)) = wc.2,
            (tupleMultiplicity T : ℝ)) ^ α| = splitMomentDeficit g α h F := by
    have himg : (F.sym h).image (fun T ↦ (symSum h T, χ₀ (T.map (blockAtom B N k.1)))) =
        (F.sym h).image (fun T ↦ (symSum h T, ψ₀ T)) :=
      Finset.image_congr fun T hT ↦ Prod.ext rfl (hχ₀ k T (Finset.mem_coe.mp hT))
    rw [hψ₀, himg]; congr 1; congr 1
    refine Finset.sum_congr rfl fun wc _ ↦ ?_
    congr 1; refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext T; simp only [Finset.mem_filter]; exact and_congr_right fun hT ↦ by rw [hχ₀ k T hT]
  simp_rw [hpt, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- Exact $\alpha$-power-sum loss $\mathcal{L}_{\alpha,g}(s) = N r^{h\alpha}
\mathcal{R}^{[g]}_{\alpha,h}(F)$ for $\alpha > 0$, $\alpha \ne 1$. -/
theorem powerSumLoss_separatedBlockPMF {h g M : ℕ} (hh : 2 ≤ h) (hg : 1 ≤ g) {F : Finset ℤ}
    (hF : F.Nonempty) (hFM : ∀ a ∈ F, (1 : ℤ) ≤ a ∧ a ≤ M)
    (hFh1 : Set.IsAddSidonOfOrder (F : Set ℤ) (h - 1) 1) {B : ℤ} (hB : (h * M : ℤ) < B)
    {N : ℕ} (hN : 1 ≤ N) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≠ 1) :
    powerSumLoss g α (symSum h) (separatedBlockPMF F hF B hN hq0 hq1) =
      (N : ℝ) * (q / (F.card * N)) ^ ((h : ℝ) * α) * splitMomentDeficit g α h F := by
  let Y := separatedBlockPMF F hF B hN hq0 hq1
  have hr_pow_nn : 0 ≤ (q / (F.card * N)) ^ ((h : ℝ) * α) :=
    Real.rpow_nonneg (div_nonneg hq0 (by positivity)) _
  have habs_sgn : |if α < 1 then (1 : ℝ) else -1| = 1 := by split_ifs <;> norm_num
  refine le_antisymm ?_ ?_
  · obtain ⟨χ₀, hχ₀⟩ :=
      exists_optimal_block_labelling_moment hh hg hF hFM hFh1 hB hN hq0 hq1 hα0 hα1
    refine (powerSumLoss_le α (symSum h) Y χ₀).trans_eq ?_
    rw [hχ₀, abs_mul, abs_mul, abs_mul, habs_sgn, one_mul, abs_of_nonneg (Nat.cast_nonneg N),
      abs_of_nonneg hr_pow_nn, abs_of_nonneg (splitMomentDeficit_nonneg g α h F)]
  · refine le_powerSumLoss hg α (symSum h) Y fun χ ↦ ?_
    rw [renyiMoment_defect_separatedBlockPMF_eq hh hF hFM hFh1 hB hN hq0 hq1 hα0 hα1 χ,
      abs_mul, abs_mul, habs_sgn, one_mul, abs_of_nonneg hr_pow_nn,
      abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _),
      show (N : ℝ) * (q / (F.card * N)) ^ ((h : ℝ) * α) * splitMomentDeficit g α h F =
        (q / (F.card * N)) ^ ((h : ℝ) * α) * ((N : ℝ) * splitMomentDeficit g α h F) by ring]
    refine mul_le_mul_of_nonneg_left ?_ hr_pow_nn
    calc (N : ℝ) * splitMomentDeficit g α h F
        = ∑ _k : Fin N, splitMomentDeficit g α h F := by simp
      _ ≤ _ := Finset.sum_le_sum fun k _ ↦ by
          rw [splitMomentDeficit_def]
          exact csInf_le ⟨0, by rintro _ ⟨_, rfl⟩; exact abs_nonneg _⟩
            (Set.mem_ofPred.mpr ⟨fun T ↦ χ (T.map (blockAtom B N k.1)), rfl⟩)

/-- Pure-block moment deficit additivity
$\mathcal{R}^{[g]}_{\alpha,h}(A_{F,N}) = N \mathcal{R}^{[g]}_{\alpha,h}(F)$ for $\alpha > 0$. -/
theorem splitMomentDeficit_separatedBlockSet {h g M : ℕ} (hh : 2 ≤ h) (hg : 1 ≤ g) {F : Finset ℤ}
    (hF : F.Nonempty) (hFM : ∀ a ∈ F, (1 : ℤ) ≤ a ∧ a ≤ M)
    (hFh1 : Set.IsAddSidonOfOrder (F : Set ℤ) (h - 1) 1) {B : ℤ} (hB : (h * M : ℤ) < B) (N : ℕ)
    {α : ℝ} (hα0 : 0 < α) :
    splitMomentDeficit g α h (separatedBlockSet F B N) =
      (N : ℝ) * splitMomentDeficit g α h F := by
  rcases Nat.eq_zero_or_pos N with rfl | hN_pos
  · have hsym_emp : (∅ : Finset ℤ).sym h = ∅ := by
      ext u; simp only [Finset.mem_sym_iff, Finset.notMem_empty]
      obtain ⟨x, hx⟩ := Multiset.card_pos_iff_exists_mem.mp (by rw [u.2]; omega)
      exact ⟨fun hall ↦ hall x (Sym.mem_coe.mp hx), False.elim⟩
    rw [show separatedBlockSet F B 0 = ∅ by simp [separatedBlockSet_def], Nat.cast_zero, zero_mul]
    refine le_antisymm ?_ (splitMomentDeficit_nonneg g α h ∅)
    rw [splitMomentDeficit_def, hsym_emp]
    exact csInf_le ⟨0, by rintro _ ⟨_, rfl⟩; exact abs_nonneg _⟩
      (Set.mem_ofPred.mpr ⟨fun _ ↦ ⟨0, hg⟩, by simp⟩)
  · by_cases hα1 : α = 1
    · subst hα1
      have hzero (A : Finset ℤ) : splitMomentDeficit g 1 h A = 0 := by
        refine le_antisymm ?_ (splitMomentDeficit_nonneg g 1 h A)
        rw [splitMomentDeficit_def]
        refine le_trans (csInf_le ⟨0, by rintro _ ⟨_, rfl⟩; exact abs_nonneg _⟩
          (Set.mem_ofPred.mpr ⟨fun _ ↦ ⟨0, hg⟩, rfl⟩)) (le_of_eq ?_)
        simp only [Real.rpow_one]
        let π₀ (u : Sym ℤ h) : ℤ × Fin g := (symSum h u, ⟨0, hg⟩)
        have hf := Finset.sum_fiberwise_of_maps_to (s := A.sym h) (t := (A.sym h).image π₀)
          (f := fun u ↦ (tupleMultiplicity u : ℝ)) (fun u hu ↦ Finset.mem_image_of_mem π₀ hu)
        simp only [π₀, Prod.ext_iff] at hf; rw [hf, sub_self, abs_zero]
      rw [hzero, hzero, mul_zero]
    · obtain ⟨a₀, ha₀⟩ := hF
      have hAN_ne : (separatedBlockSet F B N).Nonempty :=
        ⟨blockAtom B N 0 a₀, mem_separatedBlockSet_iff.mpr ⟨a₀, ha₀, 0, hN_pos, rfl⟩⟩
      rw [splitMomentDeficit_eq_mul_powerSumLoss g hα0 h (separatedBlockSet F B N) hAN_ne,
        ← separatedBlockPMF_one_eq_uniform hh ⟨a₀, ha₀⟩ hFM hB hN_pos hAN_ne,
        powerSumLoss_separatedBlockPMF hh hg ⟨a₀, ha₀⟩ hFM hFh1 hB hN_pos zero_le_one le_rfl
          hα0 hα1, card_separatedBlockSet hh hFM hB N, Nat.cast_mul]
      have hFN_pos : (0 : ℝ) < (F.card : ℝ) * N :=
        mul_pos (Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨a₀, ha₀⟩)) (Nat.cast_pos.mpr hN_pos)
      rw [one_div, Real.inv_rpow hFN_pos.le, ← mul_assoc, ← mul_assoc,
        mul_right_comm ((F.card * N : ℝ) ^ ((h : ℝ) * α)) (N : ℝ),
        mul_inv_cancel₀ (Real.rpow_pos_of_pos hFN_pos _).ne', one_mul]

private lemma renyiMoment_map_symSum_ne_top_and_pos {h g M : ℕ} (hh : 2 ≤ h) {F : Finset ℤ}
    (hF : F.Nonempty) (hFM : ∀ a ∈ F, (1 : ℤ) ≤ a ∧ a ≤ M) {B : ℤ} (hB : (h * M : ℤ) < B)
    {N : ℕ} (hN : 1 ≤ N) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≠ 1)
    (χ : Sym ℤ h → Fin g) :
    renyiMoment α ((multisetLaw (separatedBlockPMF F hF B hN hq0 hq1) h).map
        (fun u ↦ (symSum h u, χ u))) ≠ ⊤ ∧
      0 < realRenyiMoment α ((multisetLaw (separatedBlockPMF F hF B hN hq0 hq1) h).map
        (fun u ↦ (symSum h u, χ u))) := by
  let qY := multisetLaw (separatedBlockPMF F hF B hN hq0 hq1) h
  let π := fun u ↦ (symSum h u, χ u)
  have hwd := renyiDeficitWellDefined_separatedBlockPMF hh hF hFM hB hN hq0 hq1 hα0
  rw [renyiDeficitWellDefined_def, ite_eq_right_iff.mpr fun h1 ↦ False.elim (hα1 h1)] at hwd
  have hm_top : renyiMoment α (qY.map π) ≠ ⊤ := by
    rcases lt_or_gt_of_ne hα1 with hlt | hgt
    · exact ne_top_of_le_ne_top hwd (renyiMoment_map_le_of_lt_one qY π hα0 hlt)
    · exact ((renyiMoment_le_one_of_one_lt (qY.map π) hgt).trans_lt ENNReal.one_lt_top).ne
  refine ⟨hm_top, ?_⟩
  rw [realRenyiMoment_def]; exact ENNReal.toReal_pos (renyiMoment_pos _).ne' hm_top

/-- Strict positivity of the denominator in the exact Rényi list deficit formula. -/
theorem listSidonDeficit_separatedBlockPMF_denom_pos {h g M : ℕ} (hh : 2 ≤ h) (hg : 1 ≤ g)
    {F : Finset ℤ} (hF : F.Nonempty) (hFM : ∀ a ∈ F, (1 : ℤ) ≤ a ∧ a ≤ M)
    (hFh1 : Set.IsAddSidonOfOrder (F : Set ℤ) (h - 1) 1) {B : ℤ} (hB : (h * M : ℤ) < B)
    {N : ℕ} (hN : 1 ≤ N) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≠ 1) :
    0 < realRenyiMoment α (multisetLaw (separatedBlockPMF F hF B hN hq0 hq1) h) -
      (if α < 1 then 1 else -1) * (N : ℝ) * (q / (F.card * N)) ^ ((h : ℝ) * α) *
        splitMomentDeficit g α h F := by
  obtain ⟨χ₀, hχ₀⟩ :=
    exists_optimal_block_labelling_moment hh hg hF hFM hFh1 hB hN hq0 hq1 hα0 hα1
  linarith [(renyiMoment_map_symSum_ne_top_and_pos hh hF hFM hB hN hq0 hq1 hα0 hα1 χ₀).2, hχ₀]

/-- Exact Rényi list deficit formula for `separatedBlockPMF` ($\alpha > 0$, $\alpha \ne 1$). -/
theorem listSidonDeficit_separatedBlockPMF {h g M : ℕ} (hh : 2 ≤ h) (hg : 1 ≤ g) {F : Finset ℤ}
    (hF : F.Nonempty) (hFM : ∀ a ∈ F, (1 : ℤ) ≤ a ∧ a ≤ M)
    (hFh1 : Set.IsAddSidonOfOrder (F : Set ℤ) (h - 1) 1) {B : ℤ} (hB : (h * M : ℤ) < B)
    {N : ℕ} (hN : 1 ≤ N) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≠ 1) :
    listSidonDeficit g α h (separatedBlockPMF F hF B hN hq0 hq1) =
      (1 - α)⁻¹ * Real.log
        (realRenyiMoment α (multisetLaw (separatedBlockPMF F hF B hN hq0 hq1) h) /
          (realRenyiMoment α (multisetLaw (separatedBlockPMF F hF B hN hq0 hq1) h) -
            (if α < 1 then 1 else -1) * (N : ℝ) * (q / (F.card * N)) ^ ((h : ℝ) * α) *
              splitMomentDeficit g α h F)) := by
  let Y := separatedBlockPMF F hF B hN hq0 hq1
  let qY := multisetLaw Y h
  let M_U := realRenyiMoment α qY
  let ς : ℝ := if α < 1 then 1 else -1
  let L := (N : ℝ) * (q / (F.card * N)) ^ ((h : ℝ) * α) * splitMomentDeficit g α h F
  have hwd := renyiDeficitWellDefined_separatedBlockPMF hh hF hFM hB hN hq0 hq1 hα0
  have hqY_top : renyiMoment α qY ≠ ⊤ := by
    have hw := hwd
    rwa [renyiDeficitWellDefined_def, ite_eq_right_iff.mpr fun h1 ↦ False.elim (hα1 h1)] at hw
  have hMU_pos : 0 < M_U := ENNReal.toReal_pos (renyiMoment_pos qY).ne' hqY_top
  have hden_pos : 0 < M_U - ς * L := by
    simpa only [M_U, qY, Y, ς, L, mul_assoc] using
      listSidonDeficit_separatedBlockPMF_denom_pos hh hg hF hFM hFh1 hB hN hq0 hq1 hα0 hα1
  have hdef_χ (χ : Sym ℤ h → Fin g) :
      renyiDeficit α (fun u ↦ (symSum h u, χ u)) Y =
        (1 - α)⁻¹ * Real.log (M_U / realRenyiMoment α (qY.map (fun u ↦ (symSum h u, χ u)))) ∧
        0 < realRenyiMoment α (qY.map (fun u ↦ (symSum h u, χ u))) := by
    obtain ⟨hm_top, hm_pos⟩ :=
      renyiMoment_map_symSum_ne_top_and_pos hh hF hFM hB hN hq0 hq1 hα0 hα1 χ
    obtain ⟨hE1, hnn1⟩ := renyiEntropy_eq_ofReal_of_ne_one qY hα0 hα1 hqY_top
    obtain ⟨hE2, hnn2⟩ := renyiEntropy_eq_ofReal_of_ne_one _ hα0 hα1 hm_top
    refine ⟨?_, hm_pos⟩
    rw [renyiDeficit_def, hE1, hE2, ENNReal.toReal_ofReal hnn1, ENNReal.toReal_ofReal hnn2,
      ← mul_sub, ← realRenyiMoment_def, ← realRenyiMoment_def,
      ← Real.log_div hMU_pos.ne' hm_pos.ne']
  rw [listSidonDeficit_def, listDeficit_def]; change sInf _ = (1 - α)⁻¹ * Real.log (M_U / _)
  rw [show M_U - (if α < 1 then 1 else -1) * (N : ℝ) * (q / (F.card * N)) ^ ((h : ℝ) * α) *
    splitMomentDeficit g α h F = M_U - ς * L by dsimp only [ς, L]; ring]
  refine le_antisymm ?_ ?_
  · obtain ⟨χ₀, hχ₀⟩ :=
      exists_optimal_block_labelling_moment hh hg hF hFM hFh1 hB hN hq0 hq1 hα0 hα1
    refine le_trans (csInf_le ⟨0, by rintro _ ⟨_, rfl⟩; exact renyiDeficit_nonneg hα0 _ Y hwd⟩
      (Set.mem_ofPred.mpr ⟨χ₀, rfl⟩)) (le_of_eq ?_)
    rw [(hdef_χ χ₀).1, show realRenyiMoment α (qY.map (fun u ↦ (symSum h u, χ₀ u))) = M_U - ς * L
      by dsimp only [M_U, L, ς, qY, Y] at hχ₀ ⊢; linarith]
  · refine le_csInf ⟨_, fun _ ↦ ⟨0, hg⟩, rfl⟩ ?_
    rintro _ ⟨χ, rfl⟩; rw [(hdef_χ χ).1]
    have hm_pos := (hdef_χ χ).2
    have hL_le : L ≤ |M_U - realRenyiMoment α (qY.map (fun u ↦ (symSum h u, χ u)))| := by
      have hp := powerSumLoss_le α (symSum h) Y χ
      rwa [powerSumLoss_separatedBlockPMF hh hg hF hFM hFh1 hB hN hq0 hq1 hα0 hα1] at hp
    have hdiff := renyiMoment_defect_separatedBlockPMF_eq hh hF hFM hFh1 hB hN hq0 hq1 hα0 hα1 χ
    have hnn_r : 0 ≤ (q / (F.card * N)) ^ ((h : ℝ) * α) *
        ∑ k : Fin N, |(∑ T ∈ F.sym h, (tupleMultiplicity T : ℝ) ^ α) -
          ∑ wc ∈ (F.sym h).image (fun T ↦ (symSum h T, χ (T.map (blockAtom B N k.1)))),
            (∑ T ∈ F.sym h with symSum h T = wc.1 ∧ χ (T.map (blockAtom B N k.1)) = wc.2,
              (tupleMultiplicity T : ℝ)) ^ α| :=
      mul_nonneg (Real.rpow_nonneg (div_nonneg hq0 (by positivity)) _)
        (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    rcases lt_or_gt_of_ne hα1 with hlt | hgt
    · have hς1 : ς = 1 := ite_eq_left_iff.mpr fun hn ↦ False.elim (hn hlt)
      have hnn_d : 0 ≤ M_U - realRenyiMoment α (qY.map (fun u ↦ (symSum h u, χ u))) := by
        dsimp only [M_U, qY, Y]
        rw [hdiff, show (if α < 1 then (1 : ℝ) else -1) = 1 from
          ite_eq_left_iff.mpr fun hn ↦ False.elim (hn hlt), one_mul]
        exact hnn_r
      rw [abs_of_nonneg hnn_d] at hL_le
      exact mul_le_mul_of_nonneg_left
        (Real.log_le_log (div_pos hMU_pos hden_pos)
          (div_le_div_of_nonneg_left hMU_pos.le hm_pos (by rw [hς1, one_mul]; linarith)))
        (inv_nonneg.mpr (sub_nonneg.mpr hlt.le))
    · have hςm1 : ς = -1 := ite_eq_right_iff.mpr fun hlt' ↦ False.elim (lt_asymm hgt hlt')
      have hnp_d : M_U - realRenyiMoment α (qY.map (fun u ↦ (symSum h u, χ u))) ≤ 0 := by
        dsimp only [M_U, qY, Y]
        rw [hdiff, show (if α < 1 then (1 : ℝ) else -1) = -1 from
          ite_eq_right_iff.mpr fun hlt' ↦ False.elim (lt_asymm hgt hlt'), neg_one_mul, neg_mul,
          neg_nonpos]
        exact hnn_r
      rw [abs_of_nonpos hnp_d] at hL_le
      exact mul_le_mul_of_nonpos_left
        (Real.log_le_log (div_pos hMU_pos hm_pos)
          (div_le_div_of_nonneg_left hMU_pos.le hden_pos (by rw [hςm1]; linarith)))
        (inv_nonpos.mpr (sub_nonpos.mpr hgt.le))

/-- Exact Shannon list deficit $\Delta^{[g]}_{1,h}(Y^{(q)}_{F,N}) = N \Lambda^{[g]}_h(F)
(q / (|F| N))^h$. -/
theorem listSidonDeficit_one_separatedBlockPMF {h g M : ℕ} (hh : 2 ≤ h) (hg : 1 ≤ g)
    {F : Finset ℤ} (hF : F.Nonempty) (hFM : ∀ a ∈ F, (1 : ℤ) ≤ a ∧ a ≤ M)
    (hFh1 : Set.IsAddSidonOfOrder (F : Set ℤ) (h - 1) 1) {B : ℤ} (hB : (h * M : ℤ) < B)
    {N : ℕ} (hN : 1 ≤ N) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    listSidonDeficit g 1 h (separatedBlockPMF F hF B hN hq0 hq1) =
      (N : ℝ) * splitShannonDeficit g h F * (q / (F.card * N)) ^ h := by
  classical
  let Y := separatedBlockPMF F hF B hN hq0 hq1
  let qY := multisetLaw Y h
  let U := (separatedBlockSet F B N ∪ {heavyBlockAtom B N}).sym h
  let Blk := Finset.univ.biUnion (blockSym F B N h)
  let Mix := U \ Blk
  let r : ℝ := q / (F.card * N)
  have hr_nn : 0 ≤ r := div_nonneg hq0 (by positivity)
  have hBlk_sub : Blk ⊆ U := Finset.biUnion_subset.mpr fun k _ ↦ blockSym_subset_union F B N h k
  have hqY_top : InformationTheory.pmfShannonEntropy qY ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top h)
      (pmfShannonEntropy_separatedBlockPMF_ne_top hh hF hFM hB hN hq0 hq1))
      (pmfShannonEntropy_multisetLaw_le_mul Y h)
  have hinj_atom (k : Fin N) : Set.InjOn (Sym.map (blockAtom B N k.1)) (F.sym h) :=
    fun T₁ hT₁ T₂ hT₂ heq ↦ (blockSym_eq_iff hh hFM hB hT₁ hT₂ heq).2
  have hdef_χ (χ : Sym ℤ h → Fin g) :
      renyiDeficit 1 (fun u ↦ (symSum h u, χ u)) Y =
        r ^ h * ∑ k : Fin N, ∑ T ∈ F.sym h, (tupleMultiplicity T : ℝ) *
          Real.log ((∑ T' ∈ F.sym h with symSum h T' = symSum h T ∧
            χ (T'.map (blockAtom B N k.1)) = χ (T.map (blockAtom B N k.1)),
            (tupleMultiplicity T' : ℝ)) / (tupleMultiplicity T : ℝ)) := by
    let π (u : Sym ℤ h) : ℤ × Fin g := (symSum h u, χ u)
    have hmap_top := ne_top_of_le_ne_top hqY_top (pmfShannonEntropy_map_le qY π)
    have hchain := pmfShannonEntropy_eq_add_cond qY π
    have hcond_fin : (∑' u : Sym ℤ h,
        ENNReal.ofReal ((qY u).toReal * Real.log (((qY.map π) (π u)).toReal / (qY u).toReal))) =
        ENNReal.ofReal (∑ u ∈ U,
          (qY u).toReal * Real.log (((qY.map π) (π u)).toReal / (qY u).toReal)) :=
      (tsum_eq_sum fun u hu ↦ by
        rw [multisetLaw_separatedBlockPMF_eq_zero_outside hF hN hq0 hq1 hu]; simp).trans
        (ENNReal.ofReal_sum_of_nonneg fun u _ ↦ condEntropyTerm_nonneg qY π u).symm
    rw [hcond_fin] at hchain
    have htoReal := congrArg ENNReal.toReal hchain
    rw [ENNReal.toReal_add hmap_top ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (Finset.sum_nonneg fun u _ ↦ condEntropyTerm_nonneg qY π u)] at htoReal
    have hsub : renyiDeficit 1 π Y =
        ∑ u ∈ U, (qY u).toReal * Real.log (((qY.map π) (π u)).toReal / (qY u).toReal) := by
      rw [renyiDeficit_def, renyiEntropy_one, renyiEntropy_one]
      change (InformationTheory.pmfShannonEntropy qY).toReal -
        (InformationTheory.pmfShannonEntropy (qY.map π)).toReal = _; linarith
    rw [hsub, ← Finset.sum_sdiff hBlk_sub]
    have hMix0 : (∑ u ∈ Mix,
        (qY u).toReal * Real.log (((qY.map π) (π u)).toReal / (qY u).toReal)) = 0 :=
      Finset.sum_eq_zero fun u hu ↦ by
        rw [map_pi_outside_blocks_toReal hh hF hFM hFh1 hB hN hq0 hq1 χ hu]
        rcases eq_or_ne (qY u).toReal 0 with h0 | hne
        · simp [h0]
        · rw [div_self hne, Real.log_one, mul_zero]
    rw [hMix0, zero_add, Finset.sum_biUnion (pairwiseDisjoint_blockSym hh hFM hB N), Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [blockSym, Finset.sum_image (hinj_atom k), Finset.mul_sum]
    refine Finset.sum_congr rfl fun T hT ↦ ?_
    rw [multisetLaw_separatedBlockPMF_map_blockAtom hh hF hFM hB hN hq0 hq1 k hT,
      ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal (pow_nonneg hr_nn h)]
    rcases eq_or_lt_of_le hr_nn with hr0 | hr_pos
    · have hrh0 : r ^ h = 0 := by rw [← hr0, zero_pow (by omega : h ≠ 0)]
      simp [hrh0]
    · have hrh_pos : 0 < r ^ h := pow_pos hr_pos h
      have hπ_eq : π (T.map (blockAtom B N k.1)) =
          (symSum h T * B ^ k.1 + (h : ℤ) * B ^ (N + k.1), χ (T.map (blockAtom B N k.1))) :=
        Prod.ext (symSum_map_blockAtom B N k.1 h T) rfl
      rw [hπ_eq, map_pi_block_toReal hh hF hFM hFh1 hB hN hq0 hq1 χ k ⟨T, hT, rfl, rfl⟩,
        show (q / (F.card * N)) ^ h = r ^ h from rfl, mul_comm (r ^ h),
        mul_div_mul_right _ _ hrh_pos.ne']; ring
  have hwd1 := renyiDeficitWellDefined_separatedBlockPMF hh hF hFM hB hN hq0 hq1 zero_lt_one
  rw [listSidonDeficit_def, listDeficit_def]; refine le_antisymm ?_ ?_
  · obtain ⟨ψ₀, hψ₀⟩ := exists_attained_splitShannonDeficit hg F
    obtain ⟨χ₀, hχ₀⟩ := exists_uniform_block_labelling hh hg hFM hB N ψ₀
    refine le_trans (csInf_le ⟨0, by
        rintro _ ⟨_, rfl⟩; exact renyiDeficit_nonneg zero_lt_one _ Y hwd1⟩
      (Set.mem_ofPred.mpr ⟨χ₀, rfl⟩)) (le_of_eq ?_)
    rw [hdef_χ χ₀]
    have hpt (k : Fin N) : (∑ T ∈ F.sym h, (tupleMultiplicity T : ℝ) *
        Real.log ((∑ T' ∈ F.sym h with symSum h T' = symSum h T ∧
          χ₀ (T'.map (blockAtom B N k.1)) = χ₀ (T.map (blockAtom B N k.1)),
          (tupleMultiplicity T' : ℝ)) / (tupleMultiplicity T : ℝ))) =
        splitShannonDeficit g h F := by
      rw [hψ₀]; refine Finset.sum_congr rfl fun T hT ↦ ?_
      congr 3; refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext T'; simp only [Finset.mem_filter]
      exact and_congr_right fun hT' ↦ by rw [hχ₀ k T' hT', hχ₀ k T hT]
    simp_rw [hpt, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    dsimp only [r]; ring
  · refine le_csInf ⟨_, fun _ ↦ ⟨0, hg⟩, rfl⟩ ?_
    rintro _ ⟨χ, rfl⟩; rw [hdef_χ χ, mul_comm (_ * _), show (q / (F.card * N)) ^ h = r ^ h from rfl]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hr_nn h)
    calc (N : ℝ) * splitShannonDeficit g h F
        = ∑ _k : Fin N, splitShannonDeficit g h F := by simp
      _ ≤ _ := Finset.sum_le_sum fun k _ ↦ by
          rw [splitShannonDeficit_def]
          exact csInf_le ⟨0, by rintro _ ⟨χ', rfl⟩; exact shannonLabObj_nonneg F χ'⟩
            (Set.mem_ofPred.mpr ⟨fun T ↦ χ (T.map (blockAtom B N k.1)), rfl⟩)

/-- Expanded quotient form $\Delta^{[g]}_{1,h}(Y^{(q)}_{F,N}) = \Lambda^{[g]}_h(F) q^h /
(|F|^h N^{h-1})$. -/
theorem listSidonDeficit_one_separatedBlockPMF_eq_div {h g M : ℕ} (hh : 2 ≤ h) (hg : 1 ≤ g)
    {F : Finset ℤ} (hF : F.Nonempty) (hFM : ∀ a ∈ F, (1 : ℤ) ≤ a ∧ a ≤ M)
    (hFh1 : Set.IsAddSidonOfOrder (F : Set ℤ) (h - 1) 1) {B : ℤ} (hB : (h * M : ℤ) < B)
    {N : ℕ} (hN : 1 ≤ N) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    listSidonDeficit g 1 h (separatedBlockPMF F hF B hN hq0 hq1) =
      splitShannonDeficit g h F * q ^ h / ((F.card : ℝ) ^ h * (N : ℝ) ^ (h - 1)) := by
  rw [listSidonDeficit_one_separatedBlockPMF hh hg hF hFM hFh1 hB hN hq0 hq1]
  have hF_ne : (F.card : ℝ) ≠ 0 := (Nat.cast_pos.mpr hF.card_pos).ne'
  have hN_ne : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega)).ne'
  have hpow_N : (N : ℝ) ^ h = (N : ℝ) * (N : ℝ) ^ (h - 1) := by
    conv_lhs => rw [show h = (h - 1) + 1 by omega, pow_succ']
  rw [div_pow, mul_pow, hpow_N]; field_simp [hF_ne, hN_ne]

end Deficits

end Papers.arxiv_2609_23922
end
