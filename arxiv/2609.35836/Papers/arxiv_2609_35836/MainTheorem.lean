module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Sichen Wang, "A Tight Fractional Version of Generalized Tuza's Conjecture", arXiv:2609.35836,
https://arxiv.org/abs/2609.35836. Original paper copyright (c) 2026 the author, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
Papers/arxiv_2609_35836/README.md. -/

public import Papers.arxiv_2609_35836.Partition

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Local Fiber Bound and Main Fractional Generalized Tuza Upper Bound

This module formalizes the local fiber bound $y(P_e) \le 1 + (r - 2)\,y_e$ for a maximum-weight
maximum-size $(r - 1)$-matching $M$ and derives the main upper bound
$\tau^*(H) \le \frac{r+1}{2}\,\nu(H)$ for all $r$-uniform hypergraphs with $r \ge 2$.

## Main declarations

- `Papers.arxiv_2609_35836.sum_uniqueOverlapFiber_le`: the local fiber bound
  $y(P_e) \le 1 + (r - 2)\,y_e$ for a maximum-weight maximum-size $(r - 1)$-matching $M$
  ($r \ge 2$).
- `Papers.arxiv_2609_35836.IsFracCodimOneMatching.weight_le_mul_codimOneMatchingNum`:
  $y(H) \le \frac{r+1}{2}\,\nu(H)$ for every fractional $(r - 1)$-matching $y$ ($r \ge 2$).
- `Papers.arxiv_2609_35836.fracCodimOneTransversalNum_le`: upper bound
  $\tau^*(H) \le \frac{r+1}{2}\,\nu(H)$ for all $r \ge 2$.
- `Papers.arxiv_2609_35836.fracCodimOneTransversalNum_le_ceil`: the ceiling corollary
  $\tau^*(H) \le \lceil \frac{r+1}{2} \rceil\,\nu(H)$ for all $r \ge 2$.

## Source correspondence

- `fractional-tuza.tex` (`arXiv:2609.35836`):
  - Lemma (`\label{lem:local}`, lines 53–59): `sum_uniqueOverlapFiber_le`.
  - Theorem (`\label{thm:main}` upper bound, lines 37–45 & 62–64):
    `IsFracCodimOneMatching.weight_le_mul_codimOneMatchingNum`, `fracCodimOneTransversalNum_le`,
    `fracCodimOneTransversalNum_le_ceil`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_35836

open Finset
open TauCeti (UniformHypergraph)

section LocalLemmaAndMainBound

variable {r : ℕ} {V : Type*}

private lemma sum_replace_matching_le {H : UniformHypergraph r V}
    {y : Finset V → ℝ} {M : Finset (Finset V)} (hM : IsCodimOneMatching H M)
    (hMcard : M.card = codimOneMatchingNum H)
    (hMmax : ∀ M' : Finset (Finset V), IsCodimOneMatching H M' →
      M'.card = codimOneMatchingNum H → ∑ f ∈ M', y f ≤ ∑ f ∈ M, y f)
    {e f : Finset V} (he : e ∈ M) (hfP : f ∈ uniqueOverlapFiber H M e) :
    y f ≤ y e := by
  classical
  have hfP' := mem_uniqueOverlapEdges_iff.mp (mem_uniqueOverlapFiber_iff.mp hfP).1
  have hfH : f ∈ H.edges := hfP'.1
  have hfM : f ∉ M := hfP'.2.1
  have hcard1 : (sharedCodimOneEdges r M f).card = 1 := hfP'.2.2
  have hM'_match : IsCodimOneMatching H (insert f (M.erase e)) := by
    rw [isCodimOneMatching_iff]
    refine ⟨Finset.insert_subset hfH ((Finset.erase_subset e M).trans hM.subset_edges), ?_⟩
    have hsymm : Std.Symm fun e₁ e₂ : Finset V ↦
        ¬ ∃ s : Finset V, s.card = r - 1 ∧ s ⊆ e₁ ∧ s ⊆ e₂ :=
      ⟨fun _ _ h ⟨s, hs, h₁, h₂⟩ ↦ h ⟨s, hs, h₂, h₁⟩⟩
    rw [Finset.coe_insert, Set.pairwise_insert_of_symm]
    refine ⟨hM.pairwise.mono (Finset.coe_subset.mpr (Finset.erase_subset e M)), ?_⟩
    intro g hg _ ⟨s, hscard, hsf, hsg⟩
    have hgM : g ∈ M := (Finset.mem_erase.mp hg).2
    have hge : g ≠ e := (Finset.mem_erase.mp hg).1
    have hg_filt : g ∈ sharedCodimOneEdges r M f :=
      mem_sharedCodimOneEdges_iff.mpr ⟨hgM, s, hscard, hsg, hsf⟩
    have he_filt : e ∈ sharedCodimOneEdges r M f :=
      mem_sharedCodimOneEdges_iff.mpr ⟨he, (mem_uniqueOverlapFiber_iff.mp hfP).2⟩
    exact hge (Finset.card_le_one.mp hcard1.le g hg_filt e he_filt)
  have hf_not_erase : f ∉ M.erase e := fun h ↦ hfM (Finset.mem_of_mem_erase h)
  have hM'_card : (insert f (M.erase e)).card = codimOneMatchingNum H := by
    rw [Finset.card_insert_of_notMem hf_not_erase, Finset.card_erase_of_mem he, ← hMcard]
    have hpos : 0 < M.card := Finset.card_pos.mpr ⟨e, he⟩
    omega
  have hle := hMmax (insert f (M.erase e)) hM'_match hM'_card
  rw [Finset.sum_insert hf_not_erase, ← Finset.add_sum_erase M y he] at hle
  linarith

private lemma fiber_pairwise_share {H : UniformHypergraph r V}
    {M : Finset (Finset V)} (hM : IsCodimOneMatching H M)
    (hMcard : M.card = codimOneMatchingNum H)
    {e f₁ f₂ : Finset V} (he : e ∈ M)
    (hf₁ : f₁ ∈ uniqueOverlapFiber H M e) (hf₂ : f₂ ∈ uniqueOverlapFiber H M e)
    (hne : f₁ ≠ f₂) :
    ∃ s : Finset V, s.card = r - 1 ∧ s ⊆ f₁ ∧ s ⊆ f₂ := by
  classical
  by_contra hno
  have hf₁' := mem_uniqueOverlapEdges_iff.mp (mem_uniqueOverlapFiber_iff.mp hf₁).1
  have hf₂' := mem_uniqueOverlapEdges_iff.mp (mem_uniqueOverlapFiber_iff.mp hf₂).1
  have hno_erase : ∀ {f}, f ∈ uniqueOverlapFiber H M e →
      ∀ g ∈ M.erase e, ¬ ∃ s : Finset V, s.card = r - 1 ∧ s ⊆ f ∧ s ⊆ g := by
    intro f hf g hg ⟨s, hscard, hsf, hsg⟩
    have hf' := mem_uniqueOverlapEdges_iff.mp (mem_uniqueOverlapFiber_iff.mp hf).1
    have hcard1 : (sharedCodimOneEdges r M f).card = 1 := hf'.2.2
    have hgM : g ∈ M := (Finset.mem_erase.mp hg).2
    have hge : g ≠ e := (Finset.mem_erase.mp hg).1
    have hg_filt : g ∈ sharedCodimOneEdges r M f :=
      mem_sharedCodimOneEdges_iff.mpr ⟨hgM, s, hscard, hsg, hsf⟩
    have he_filt : e ∈ sharedCodimOneEdges r M f :=
      mem_sharedCodimOneEdges_iff.mpr ⟨he, (mem_uniqueOverlapFiber_iff.mp hf).2⟩
    exact hge (Finset.card_le_one.mp hcard1.le g hg_filt e he_filt)
  have hM'_match : IsCodimOneMatching H (insert f₁ (insert f₂ (M.erase e))) := by
    rw [isCodimOneMatching_iff]
    refine ⟨Finset.insert_subset hf₁'.1 (Finset.insert_subset hf₂'.1
      ((Finset.erase_subset e M).trans hM.subset_edges)), ?_⟩
    have hsymm : Std.Symm fun e₁ e₂ : Finset V ↦
        ¬ ∃ s : Finset V, s.card = r - 1 ∧ s ⊆ e₁ ∧ s ⊆ e₂ :=
      ⟨fun _ _ h ⟨s, hs, h₁, h₂⟩ ↦ h ⟨s, hs, h₂, h₁⟩⟩
    rw [Finset.coe_insert, Set.pairwise_insert_of_symm]
    refine ⟨?_, ?_⟩
    · rw [Finset.coe_insert, Set.pairwise_insert_of_symm]
      refine ⟨hM.pairwise.mono (Finset.coe_subset.mpr (Finset.erase_subset e M)), ?_⟩
      intro g hg _
      exact hno_erase hf₂ g hg
    · intro g hg _
      rcases Finset.mem_insert.mp hg with rfl | hg_erase
      · exact hno
      · exact hno_erase hf₁ g hg_erase
  have hf₂_not_erase : f₂ ∉ M.erase e := fun h ↦ hf₂'.2.1 (Finset.mem_of_mem_erase h)
  have hf₁_not_ins : f₁ ∉ insert f₂ (M.erase e) := by
    rw [Finset.mem_insert]
    rintro (rfl | h)
    · exact hne rfl
    · exact hf₁'.2.1 (Finset.mem_of_mem_erase h)
  have hle := hM'_match.card_le_codimOneMatchingNum
  rw [Finset.card_insert_of_notMem hf₁_not_ins, Finset.card_insert_of_notMem hf₂_not_erase,
    Finset.card_erase_of_mem he, ← hMcard] at hle
  have hpos : 0 < M.card := Finset.card_pos.mpr ⟨e, he⟩
  omega

private lemma edge_eq_insert_erase_of_inter_card [DecidableEq V] {H : UniformHypergraph r V}
    (hr : 1 ≤ r) {e f : Finset V} (he : e ∈ H.edges) (hf : f ∈ H.edges) (hne : f ≠ e)
    (hshare : ∃ s : Finset V, s.card = r - 1 ∧ s ⊆ e ∧ s ⊆ f) :
    ∃ u ∈ e, ∃ v ∉ e, f = insert v (e.erase u) := by
  have hinter : (e ∩ f).card = r - 1 :=
    (inter_card_eq_sub_one_iff_exists_sub he hf hne.symm).mpr hshare
  have he_sdiff : (e \ f).card = 1 := by
    have hsum := Finset.card_sdiff_add_card_inter e f
    rw [H.edge_card e he, hinter] at hsum
    omega
  have hf_sdiff : (f \ e).card = 1 := by
    have hsum := Finset.card_sdiff_add_card_inter f e
    rw [Finset.inter_comm, H.edge_card f hf, hinter] at hsum
    omega
  obtain ⟨u, hu⟩ := Finset.card_eq_one.mp he_sdiff
  obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hf_sdiff
  have hu_mem : u ∈ e \ f := hu ▸ Finset.mem_singleton_self u
  have hv_mem : v ∈ f \ e := hv ▸ Finset.mem_singleton_self v
  rw [Finset.mem_sdiff] at hu_mem hv_mem
  refine ⟨u, hu_mem.1, v, hv_mem.2, ?_⟩
  ext x
  simp only [Finset.mem_insert, Finset.mem_erase]
  constructor
  · intro hxf
    by_cases hxe : x ∈ e
    · refine Or.inr ⟨fun hxu ↦ hu_mem.2 (hxu ▸ hxf), hxe⟩
    · have hxs : x ∈ f \ e := Finset.mem_sdiff.mpr ⟨hxf, hxe⟩
      rw [hv, Finset.mem_singleton] at hxs
      exact Or.inl hxs
  · rintro (rfl | ⟨hxu, hxe⟩)
    · exact hv_mem.1
    · by_contra hxf
      have hxs : x ∈ e \ f := Finset.mem_sdiff.mpr ⟨hxe, hxf⟩
      rw [hu, Finset.mem_singleton] at hxs
      exact hxu hxs

/-- Local fiber bound: for `r ≥ 2`, if `M` is a maximum $(r - 1)$-matching maximizing `y(M)` among
all $(r - 1)$-matchings of size `ν(H)`, then every `e ∈ M` satisfies
`y(P_e) ≤ 1 + (r - 2) * y_e`. -/
theorem sum_uniqueOverlapFiber_le {H : UniformHypergraph r V} {y : Finset V → ℝ}
    (hr : 2 ≤ r) (hy : IsFracCodimOneMatching H y) {M : Finset (Finset V)}
    (hM : IsCodimOneMatching H M) (hMcard : M.card = codimOneMatchingNum H)
    (hMmax : ∀ M' : Finset (Finset V), IsCodimOneMatching H M' →
      M'.card = codimOneMatchingNum H → ∑ f ∈ M', y f ≤ ∑ f ∈ M, y f)
    {e : Finset V} (he : e ∈ M) :
    ∑ f ∈ uniqueOverlapFiber H M e, y f ≤ 1 + ((r : ℝ) - 2) * y e := by
  classical
  have hr1 : 1 ≤ r := le_trans (by decide : 1 ≤ 2) hr
  have hr2 : (0 : ℝ) ≤ (r : ℝ) - 2 := by
    have : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    linarith
  by_cases hemp : (uniqueOverlapFiber H M e).Nonempty
  swap
  · rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.sum_empty]
    have hye := hy.nonneg (hM.subset_edges he)
    nlinarith
  obtain ⟨f₀, hf₀⟩ := hemp
  have hf₀P := mem_uniqueOverlapEdges_iff.mp (mem_uniqueOverlapFiber_iff.mp hf₀).1
  have hf₀_ne : f₀ ≠ e := fun h ↦ hf₀P.2.1 (h ▸ he)
  obtain ⟨u₀, hu₀e, v₀, hv₀e, hf₀_eq⟩ := edge_eq_insert_erase_of_inter_card hr1
    (hM.subset_edges he) hf₀P.1 hf₀_ne (mem_uniqueOverlapFiber_iff.mp hf₀).2
  let P₀ : Finset (Finset V) := (uniqueOverlapFiber H M e).filter (fun f ↦ e.erase u₀ ⊆ f)
  let P₁ : Finset (Finset V) := uniqueOverlapFiber H M e \ P₀
  have hP_split : ∑ f ∈ uniqueOverlapFiber H M e, y f =
      (∑ f ∈ P₀, y f) + (∑ f ∈ P₁, y f) := by
    have hsub : P₀ ⊆ uniqueOverlapFiber H M e := Finset.filter_subset _ (uniqueOverlapFiber H M e)
    rw [← Finset.sum_sdiff hsub, add_comm]
  have hs₀_card : (e.erase u₀).card = r - 1 := by
    rw [Finset.card_erase_of_mem hu₀e, H.edge_card e (hM.subset_edges he)]
  have hP₀_bound : ∑ f ∈ P₀, y f ≤ 1 - y e := by
    have he_not_P₀ : e ∉ P₀ := fun h ↦
      (mem_uniqueOverlapEdges_iff.mp
        (mem_uniqueOverlapFiber_iff.mp (Finset.mem_filter.mp h).1).1).2.1 he
    have hins_sub : insert e P₀ ⊆ H.edges.filter (e.erase u₀ ⊆ ·) := by
      intro f hf
      rw [Finset.mem_filter]
      rcases Finset.mem_insert.mp hf with hfe | hfP₀
      · rw [hfe]
        exact ⟨hM.subset_edges he, Finset.erase_subset u₀ e⟩
      · have hfP₀' := Finset.mem_filter.mp hfP₀
        have hfH := (mem_uniqueOverlapEdges_iff.mp (mem_uniqueOverlapFiber_iff.mp hfP₀'.1).1).1
        exact ⟨hfH, hfP₀'.2⟩
    have hsum_le : (∑ f ∈ P₀, y f) + y e ≤ 1 := by
      calc
        (∑ f ∈ P₀, y f) + y e = ∑ f ∈ insert e P₀, y f := by
          rw [Finset.sum_insert he_not_P₀, add_comm]
        _ ≤ ∑ f ∈ H.edges.filter (e.erase u₀ ⊆ ·), y f :=
          Finset.sum_le_sum_of_subset_of_nonneg hins_sub fun f hf _ ↦
            hy.nonneg (Finset.mem_filter.mp hf).1
        _ ≤ 1 := hy.sum_filter_le_one hs₀_card
    linarith
  have hP₁_sub : P₁ ⊆ (e.erase u₀).image (fun u ↦ insert v₀ (e.erase u)) := by
    intro f hfP₁
    rw [Finset.mem_sdiff] at hfP₁
    have hf := hfP₁.1
    have hf_not : ¬ (e.erase u₀ ⊆ f) := fun hsub ↦ hfP₁.2 (Finset.mem_filter.mpr ⟨hf, hsub⟩)
    have hfP := mem_uniqueOverlapEdges_iff.mp (mem_uniqueOverlapFiber_iff.mp hf).1
    have hf_ne : f ≠ e := fun h ↦ hfP.2.1 (h ▸ he)
    obtain ⟨u, hue, v, hve, hf_eq⟩ := edge_eq_insert_erase_of_inter_card hr1
      (hM.subset_edges he) hfP.1 hf_ne (mem_uniqueOverlapFiber_iff.mp hf).2
    have hu_ne : u ≠ u₀ := by
      intro heq
      subst heq
      apply hf_not
      rw [hf_eq]
      exact Finset.subset_insert v (e.erase u)
    have hf_ne_f₀ : f ≠ f₀ := by
      intro heq
      apply hf_not
      rw [heq, hf₀_eq]
      exact Finset.subset_insert v₀ (e.erase u₀)
    obtain ⟨s, hscard, hsf, hsf₀⟩ := fiber_pairwise_share hM hMcard he hf hf₀ hf_ne_f₀
    have hv_eq : v = v₀ := by
      by_contra hv_ne
      have hinter_sub : f ∩ f₀ ⊆ (e.erase u).erase u₀ := by
        intro x hx
        rw [Finset.mem_inter, hf_eq, hf₀_eq, Finset.mem_insert, Finset.mem_insert] at hx
        rcases hx with ⟨rfl | hxu, rfl | hxu₀⟩
        · exact absurd rfl hv_ne
        · exact absurd (Finset.mem_of_mem_erase hxu₀) hve
        · exact absurd (Finset.mem_of_mem_erase hxu) hv₀e
        · exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hxu₀).1, hxu⟩
      have hle_card : r - 1 ≤ ((e.erase u).erase u₀).card := by
        rw [← hscard]
        exact Finset.card_le_card ((Finset.subset_inter hsf hsf₀).trans hinter_sub)
      have hu₀_mem : u₀ ∈ e.erase u := Finset.mem_erase.mpr ⟨hu_ne.symm, hu₀e⟩
      rw [Finset.card_erase_of_mem hu₀_mem, Finset.card_erase_of_mem hue,
        H.edge_card e (hM.subset_edges he)] at hle_card
      omega
    rw [Finset.mem_image]
    exact ⟨u, Finset.mem_erase.mpr ⟨hu_ne, hue⟩, by rw [hf_eq, hv_eq]⟩
  have hP₁_card : P₁.card ≤ r - 1 := by
    calc
      P₁.card ≤ ((e.erase u₀).image (fun u ↦ insert v₀ (e.erase u))).card :=
        Finset.card_le_card hP₁_sub
      _ ≤ (e.erase u₀).card := Finset.card_image_le
      _ = r - 1 := hs₀_card
  have hP₁_bound : ∑ f ∈ P₁, y f ≤ ((r : ℝ) - 1) * y e := by
    have hye := hy.nonneg (hM.subset_edges he)
    have hle_each : ∀ f ∈ P₁, y f ≤ y e := fun f hfP₁ ↦
      sum_replace_matching_le hM hMcard hMmax he (Finset.mem_sdiff.mp hfP₁).1
    have hP₁_card_real : (P₁.card : ℝ) ≤ (r : ℝ) - 1 := by
      have hcast : (P₁.card : ℝ) ≤ ((r - 1 : ℕ) : ℝ) := by exact_mod_cast hP₁_card
      rwa [Nat.cast_sub hr1, Nat.cast_one] at hcast
    calc
      ∑ f ∈ P₁, y f ≤ ∑ _f ∈ P₁, y e := Finset.sum_le_sum hle_each
      _ = (P₁.card : ℝ) * y e := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((r : ℝ) - 1) * y e := mul_le_mul_of_nonneg_right hP₁_card_real hye
  rw [hP_split]
  linarith

private lemma exists_maxWeight_isCodimOneMatching (H : UniformHypergraph r V) (y : Finset V → ℝ) :
    ∃ M : Finset (Finset V), IsCodimOneMatching H M ∧ M.card = codimOneMatchingNum H ∧
      ∀ M' : Finset (Finset V), IsCodimOneMatching H M' → M'.card = codimOneMatchingNum H →
        ∑ f ∈ M', y f ≤ ∑ f ∈ M, y f := by
  classical
  let cands : Finset (Finset (Finset V)) :=
    H.edges.powerset.filter fun M ↦ IsCodimOneMatching H M ∧ M.card = codimOneMatchingNum H
  have hcands_ne : cands.Nonempty := by
    obtain ⟨M, hM, hMcard⟩ := exists_isCodimOneMatching_card_eq H
    exact ⟨M, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hM.subset_edges, hM, hMcard⟩⟩
  obtain ⟨M, hMmem, hMmax⟩ := cands.exists_max_image (fun M ↦ ∑ f ∈ M, y f) hcands_ne
  rw [Finset.mem_filter] at hMmem
  refine ⟨M, hMmem.2.1, hMmem.2.2, fun M' hM' hM'card ↦ ?_⟩
  exact hMmax M' (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hM'.subset_edges, hM', hM'card⟩)

/-- **Dual main bound**: for every `r`-uniform hypergraph `H` (`r ≥ 2`) and every fractional
$(r - 1)$-matching `y`, `y(H) ≤ ((r + 1) / 2) * ν(H)`. -/
theorem IsFracCodimOneMatching.weight_le_mul_codimOneMatchingNum {H : UniformHypergraph r V}
    {y : Finset V → ℝ} (hr : 2 ≤ r) (hy : IsFracCodimOneMatching H y) :
    fracCodimOneMatchingWeight H y ≤ ((r : ℝ) + 1) / 2 * (codimOneMatchingNum H : ℝ) := by
  classical
  obtain ⟨M, hM, hMcard, hMmax⟩ := exists_maxWeight_isCodimOneMatching H y
  have hr1 : 1 ≤ r := le_trans (by decide : 1 ≤ 2) hr
  have hcount := count_ineq_of_isMaxCodimOneMatching hr1 hy hM hMcard
  have hP_sum : ∑ f ∈ uniqueOverlapEdges H M, y f ≤
      (codimOneMatchingNum H : ℝ) + ((r : ℝ) - 2) * (∑ f ∈ M, y f) := by
    calc
      ∑ f ∈ uniqueOverlapEdges H M, y f
          = ∑ e ∈ M, ∑ f ∈ uniqueOverlapFiber H M e, y f :=
            sum_uniqueOverlapEdges_eq_sum_fibers H M y
      _ ≤ ∑ e ∈ M, (1 + ((r : ℝ) - 2) * y e) :=
          Finset.sum_le_sum fun e he ↦ sum_uniqueOverlapFiber_le hr hy hM hMcard hMmax he
      _ = (M.card : ℝ) + ((r : ℝ) - 2) * (∑ e ∈ M, y e) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, ← Finset.mul_sum]
      _ = (codimOneMatchingNum H : ℝ) + ((r : ℝ) - 2) * (∑ f ∈ M, y f) := by rw [hMcard]
  have hsplit := sum_edges_eq_sum_matching_add_unique_add_multi hM.subset_edges y
  rw [fracCodimOneMatchingWeight_def, hsplit]
  linarith

/-- Upper bound on the fractional $(r - 1)$-transversal number: every `r`-uniform hypergraph `H`
on a finite vertex set with `r ≥ 2` satisfies `τ*(H) ≤ ((r + 1) / 2) * ν(H)`. -/
theorem fracCodimOneTransversalNum_le [Fintype V] (hr : 2 ≤ r) (H : UniformHypergraph r V) :
    fracCodimOneTransversalNum H ≤ ((r : ℝ) + 1) / 2 * (codimOneMatchingNum H : ℝ) :=
  fracCodimOneTransversalNum_le_of_forall_isFracCodimOneMatching H
    fun _ hy ↦ hy.weight_le_mul_codimOneMatchingNum hr

/-- Ceiling corollary: every `r`-uniform hypergraph `H` on a finite vertex set with `r ≥ 2`
satisfies `τ*(H) ≤ ⌈(r + 1) / 2⌉ * ν(H)`. -/
theorem fracCodimOneTransversalNum_le_ceil [Fintype V] (hr : 2 ≤ r)
    (H : UniformHypergraph r V) :
    fracCodimOneTransversalNum H ≤
      (Nat.ceil (((r : ℝ) + 1) / 2) : ℝ) * (codimOneMatchingNum H : ℝ) := by
  have h1 : fracCodimOneTransversalNum H ≤ ((r : ℝ) + 1) / 2 * (codimOneMatchingNum H : ℝ) :=
    fracCodimOneTransversalNum_le hr H
  have h2 : ((r : ℝ) + 1) / 2 ≤ (Nat.ceil (((r : ℝ) + 1) / 2) : ℝ) :=
    Nat.le_ceil _
  have hν : (0 : ℝ) ≤ (codimOneMatchingNum H : ℝ) := Nat.cast_nonneg _
  exact h1.trans (mul_le_mul_of_nonneg_right h2 hν)

end LocalLemmaAndMainBound

end Papers.arxiv_2609_35836
