module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lihua Feng, Lu Lu, Tingzeng Wu, "Spectral
   extremal hypergraphs without long Berge cycles", arXiv:2609.25030,
   https://arxiv.org/abs/2609.25030. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2609_25030/README.md.
-/

public import Papers.arxiv_2609_25030.SparsityAndLinks

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Admissibility, Spectral Monotonicity, and Asymptotics of Extremal Hypergraphs

This module formalizes the first half of Section 3 of Lihua Feng, Lu Lu, and Tingzeng Wu,
*Spectral extremal hypergraphs without long Berge cycles* (`arXiv:2609.25030v1`), under standard
Lean axioms: admissibility of $\mathcal{S}_{n,s}^{(r)}$ and $\mathcal{S}_{n,s}^{(r),+}$, exact and
asymptotic spectral radius lower bounds, strict vertex-count monotonicity, the fixed-cutoff
Rayleigh quotient upper bound, and $\mathrm{spex}_r(n, k) = (L_{r,s} + o(1)) n^{(r-1)/r}$.

## Main declarations

- `isBergeLongCycleFree_oddCandidateOn`, `isBergeLongCycleFree_oddCandidate`,
  `isBergeLongCycleFree_evenCandidateOn`, `isBergeLongCycleFree_evenCandidate`.
- `oddCandidate_spectralRadius_ge_exact`, `evenCandidate_spectralRadius_ge_exact`,
  `oddCandidate_spectralRadius_ge_asymp`, `evenCandidate_spectralRadius_ge_asymp`,
  `spex_ge_asymp`.
- `oddCandidate_connected`, `adjSpectralRadius_oddCandidate_strictMono`,
  `adjSpectralRadius_evenCandidate_strictMono`.
- `rpow_core_tail_le`, `rpow_core_tail_eq_iff`, `holder_sum_le_rpow`,
  `exists_iso_antitone_perronVector`, `rayleigh_fixed_cutoff_bound`,
  `tendsto_spex_div_rpow`, `spex_sub_asympConst_isLittleO`.

## Source correspondence

- Section 3, Lemma 3.1, Lemma 3.2, Lemma 3.3, and Theorem 3.4, Eqs. (8)–(14)
  (`SpectraForbiddenLong0819.tex`, lines 585–797).
-/

public section

namespace Papers.arxiv_2609_25030

open Finset SimpleGraph TauCeti

private lemma insert_sdiff_eq_singleton {V : Type*} [DecidableEq V] {S F : Finset V} {y : V}
    (hy : y ∉ S) (hFS : F ⊆ S) : insert y F \ S = {y} := by
  ext z; simp only [mem_sdiff, mem_insert, mem_singleton]
  exact ⟨fun ⟨hz, hzS⟩ ↦ hz.resolve_right fun hFz ↦ hzS (hFS hFz), fun h ↦ ⟨Or.inl h, h ▸ hy⟩⟩

private lemma insert_inter_sdiff_univ_eq_singleton {V : Type*} [Fintype V] [DecidableEq V]
    {X F : Finset V} {y : V} (hy : y ∉ X) (hFX : F ⊆ X) : insert y F ∩ (univ \ X) = {y} := by
  ext z; simp only [mem_inter, mem_insert, mem_sdiff, mem_univ, true_and, mem_singleton]
  exact ⟨fun ⟨hz, hzX⟩ ↦ hz.resolve_right fun hFz ↦ hzX (hFX hFz), fun h ↦ ⟨Or.inl h, h ▸ hy⟩⟩

/-! ### Admissibility of the candidate hypergraphs -/

section CandidatesLegal

private lemma card_coreFin_le (n s : ℕ) : #(coreFin n s) ≤ s := by
  refine (card_image_of_injective _ Fin.val_injective).symm.trans_le
    ((card_le_card fun k hk ↦ ?_).trans_eq (card_range s))
  rcases mem_image.mp hk with ⟨i, hi, rfl⟩; exact mem_range.mpr (mem_coreFin_iff.mp hi)

private lemma cycle_partition_in_out {ℓ : ℕ} {V : Type*} [DecidableEq V] (w : Fin ℓ ↪ V)
    (S : Finset V) :
    #(univ.filter fun i : Fin ℓ ↦ w i ∈ S) + #(univ.filter fun i : Fin ℓ ↦ w i ∉ S) = ℓ ∧
      #(univ.filter fun i : Fin ℓ ↦ w i ∈ S) ≤ #S := by
  set InS := univ.filter fun i : Fin ℓ ↦ w i ∈ S; set OutS := univ.filter fun i : Fin ℓ ↦ w i ∉ S
  have hdisj : Disjoint InS OutS := disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
  have hun : InS ∪ OutS = univ := by
    ext i; simp only [InS, OutS, mem_union, mem_filter, mem_univ, true_and, iff_true]; exact em _
  refine ⟨by rw [← card_union_of_disjoint hdisj, hun, card_fin], ?_⟩
  rw [← card_image_of_injective InS w.injective]; refine card_le_card fun z hz ↦ ?_
  rcases mem_image.mp hz with ⟨i, hi, rfl⟩; exact (mem_filter.mp hi).2

/-- For every finite vertex set `V` and subset `S : Finset V`, `oddCandidateOn r S` contains no
Berge cycle of length at least `2 * #S + 1`. -/
theorem isBergeLongCycleFree_oddCandidateOn {r : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (S : Finset V) : IsBergeLongCycleFree (2 * #S + 1) (oddCandidateOn r S) := by
  rw [isBergeLongCycleFree_iff]; intro ℓ h3 hℓ; rw [UniformHypergraph.isBergeFree_iff]; intro hc
  obtain ⟨w, hadj⟩ := containsBerge_cycleGraph_primalGraph h3 hc
  rcases cycle_partition_in_out w S with ⟨hpart, hIn_le⟩
  set InS := univ.filter fun i ↦ w i ∈ S; set OutS := univ.filter fun i ↦ w i ∉ S
  have hOut_le : #OutS ≤ #InS := by
    rw [← card_image_of_injective OutS (finRotate ℓ).injective]; refine card_le_card fun j hj ↦ ?_
    rcases mem_image.mp hj with ⟨i, hi, rfl⟩; have hiS : w i ∉ S := (mem_filter.mp hi).2
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩; by_contra hjS
    rcases UniformHypergraph.primalGraph_adj.mp (hadj i) with ⟨hne, e, he, hwi, hwj⟩
    have he_sdiff : #(e \ S) ≤ 1 := (mem_oddCandidateOn_edges_iff.mp he).2
    have hsub : ({w i, w (finRotate ℓ i)} : Finset V) ⊆ e \ S := fun z hz ↦ by
      rcases mem_insert.mp hz with rfl | hzw
      · exact mem_sdiff.mpr ⟨hwi, hiS⟩
      · exact mem_sdiff.mpr ⟨mem_singleton.mp hzw ▸ hwj, mem_singleton.mp hzw ▸ hjS⟩
    have := card_pair hne ▸ card_le_card hsub; omega
  omega

/-- The canonical odd-case candidate $\mathcal{S}_{n,s}^{(r)}$ is Berge-$C_{\ge 2s+1}$-free. -/
theorem isBergeLongCycleFree_oddCandidate (r n s : ℕ) :
    IsBergeLongCycleFree (2 * s + 1) (oddCandidate r n s) := by
  rw [oddCandidate_def]
  exact (isBergeLongCycleFree_oddCandidateOn (coreFin n s)).mono_k
    (by have := card_coreFin_le n s; omega)

/-- For `2 ≤ r`, every `S : Finset V`, and every pair of distinct vertices `u, v ∉ S`,
`evenCandidateOn r hr S hu hv huv` contains no Berge cycle of length at least `2 * #S + 2`. -/
theorem isBergeLongCycleFree_evenCandidateOn {r : ℕ} (hr : 2 ≤ r) {V : Type*} [Fintype V]
    [DecidableEq V] (S : Finset V) {u v : V} (hu : u ∉ S) (hv : v ∉ S) (huv : u ≠ v) :
    IsBergeLongCycleFree (2 * #S + 2) (evenCandidateOn r hr S hu hv huv) := by
  rw [isBergeLongCycleFree_iff]; intro ℓ h3 hℓ; rw [UniformHypergraph.isBergeFree_iff]; intro hc
  obtain ⟨w, hadj⟩ := containsBerge_cycleGraph_primalGraph h3 hc
  rcases cycle_partition_in_out w S with ⟨hpart, hIn_le⟩
  set InS := univ.filter fun i ↦ w i ∈ S; set OutS := univ.filter fun i ↦ w i ∉ S
  let Bad : Finset (Fin ℓ) := OutS.filter fun i ↦ w (finRotate ℓ i) ∉ S
  have hGood_le : #(OutS \ Bad) ≤ #InS := by
    rw [← card_image_of_injective (OutS \ Bad) (finRotate ℓ).injective]
    refine card_le_card fun j hj ↦ ?_
    rcases mem_image.mp hj with ⟨i, hi, rfl⟩; rcases mem_sdiff.mp hi with ⟨hiOut, hiNotBad⟩
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩; by_contra hjS
    exact hiNotBad (mem_filter.mpr ⟨hiOut, hjS⟩)
  have hBad_pair : ∀ i ∈ Bad, ({w i, w (finRotate ℓ i)} : Finset V) = {u, v} := fun i hi ↦ by
    have hiS : w i ∉ S := (mem_filter.mp (mem_filter.mp hi).1).2
    have hjS : w (finRotate ℓ i) ∉ S := (mem_filter.mp hi).2
    rcases UniformHypergraph.primalGraph_adj.mp (hadj i) with ⟨hne, e, he, hwi, hwj⟩
    have hsub : ({w i, w (finRotate ℓ i)} : Finset V) ⊆ e \ S := fun z hz ↦ by
      rcases mem_insert.mp hz with rfl | hzw
      · exact mem_sdiff.mpr ⟨hwi, hiS⟩
      · exact mem_sdiff.mpr ⟨mem_singleton.mp hzw ▸ hwj, mem_singleton.mp hzw ▸ hjS⟩
    have h2 : 2 ≤ #(e \ S) := card_pair hne ▸ card_le_card hsub
    rcases (mem_evenCandidateOn_edges_iff_sdiff.mp he).2 with hle1 | hsdiff
    · omega
    · rw [hsdiff] at hsub
      exact eq_of_subset_of_card_le hsub (by rw [card_pair huv, card_pair hne])
  have hBad_le1 : #Bad ≤ 1 := card_le_one.mpr fun i hi j hj ↦ by
    have hpi := hBad_pair i hi; have hpj := hBad_pair j hj
    rcases mem_insert.mp (hpj.symm ▸ hpi ▸ mem_insert_self _ _) with hEq | hCross
    · exact w.injective hEq
    · rcases mem_insert.mp (hpi.symm ▸ hpj ▸ mem_insert_self _ _) with hEq' | hCross'
      · exact (w.injective hEq').symm
      · have hij1 : i = finRotate ℓ j := w.injective (mem_singleton.mp hCross)
        have hij2 : j = finRotate ℓ i := w.injective (mem_singleton.mp hCross')
        have hrot2 : finRotate ℓ (finRotate ℓ j) = j := (hij1 ▸ hij2).symm
        obtain ⟨m, rfl⟩ : ∃ m, ℓ = m + 3 := ⟨ℓ - 3, by omega⟩
        rw [finRotate_apply, finRotate_apply, add_assoc] at hrot2
        have hval := congrArg Fin.val (add_left_cancel (hrot2.trans (add_zero j).symm))
        rw [Fin.val_add, Fin.val_one', Fin.val_zero, Nat.mod_eq_of_lt (by omega : 1 < m + 3),
          Nat.mod_eq_of_lt (by omega : 2 < m + 3)] at hval
        omega
  have hOut_split : #(OutS \ Bad) + #Bad = #OutS :=
    card_sdiff_add_card_eq_card (filter_subset _ OutS)
  omega

/-- The canonical even-case candidate $\mathcal{S}_{n,s}^{(r),+}$ is Berge-$C_{\ge 2s+2}$-free. -/
theorem isBergeLongCycleFree_evenCandidate (r n s : ℕ) :
    IsBergeLongCycleFree (2 * s + 2) (evenCandidate r n s) := by
  rw [evenCandidate_def]; split_ifs with h
  · have hc : #(coreFin n s) = s := card_coreFin (by omega)
    simpa [hc] using isBergeLongCycleFree_evenCandidateOn h.1 (coreFin n s)
      (u := ⟨s, by omega⟩) (v := ⟨s + 1, by omega⟩)
      (by simp) (by simp) (fun hEq ↦ by have := Fin.mk.inj hEq; omega)
  · exact (isBergeLongCycleFree_oddCandidate r n s).mono_k (by omega)

end CandidatesLegal

/-! ### Exact and asymptotic spectral radius lower bounds for candidates -/

section CandidateLowerBounds

/-- Exact lower bound on the spectral radius of $\mathcal{S}_{n,s}^{(r)}$: for `2 ≤ r`,
`r - 1 ≤ s`, and `s < n`,
`asympConst r s * (n - s) ^ ((r - 1) / r) ≤ adjSpectralRadius (oddCandidate r n s)`. -/
theorem oddCandidate_spectralRadius_ge_exact {r s n : ℕ} (hr : 2 ≤ r) (hs : r - 1 ≤ s)
    (hsn : s < n) :
    asympConst r s * ((n - s : ℕ) : ℝ) ^ (((r - 1 : ℕ) : ℝ) / (r : ℝ)) ≤
      adjSpectralRadius (oddCandidate r n s) := by
  set q : ℕ := r - 1; have hne_fin : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (show 1 ≤ s by omega)
  have hns_pos : (0 : ℝ) < ((n - s : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ n - s by omega)
  let S : Finset (Fin n) := coreFin n s; let Y : Finset (Fin n) := univ \ S
  have hcardS : #S = s := card_coreFin hsn.le
  have hcardY : #Y = n - s := by rw [card_sdiff_of_subset (subset_univ S), card_fin, hcardS]
  let α : ℝ := ((q : ℝ) / ((r : ℝ) * (s : ℝ))) ^ ((1 : ℝ) / (r : ℝ))
  let β : ℝ := ((1 : ℝ) / ((r : ℝ) * ((n - s : ℕ) : ℝ))) ^ ((1 : ℝ) / (r : ℝ))
  have hα_pos : 0 < α := Real.rpow_pos_of_pos (by positivity) _
  have hβ_pos : 0 < β := Real.rpow_pos_of_pos (by positivity) _
  let x : Fin n → ℝ := fun i ↦ if i ∈ S then α else β
  have hx_nn : ∀ i : Fin n, 0 ≤ x i := fun i ↦ by
    dsimp [x]; split_ifs; exacts [hα_pos.le, hβ_pos.le]
  have hα_pow : α ^ r = (q : ℝ) / ((r : ℝ) * (s : ℝ)) := by
    rw [← Real.rpow_natCast α r, ← Real.rpow_mul (by positivity),
      one_div_mul_cancel hr_pos.ne', Real.rpow_one]
  have hβ_pow : β ^ r = (1 : ℝ) / ((r : ℝ) * ((n - s : ℕ) : ℝ)) := by
    rw [← Real.rpow_natCast β r, ← Real.rpow_mul (by positivity),
      one_div_mul_cancel hr_pos.ne', Real.rpow_one]
  have hx_sph : x ∈ Hypermatrix.unitSphereNonneg r (Fin n) := by
    refine ⟨hx_nn, ?_⟩
    rw [← union_sdiff_of_subset (subset_univ S), sum_union disjoint_sdiff_self_right,
      show ∑ i ∈ S, x i ^ r = ∑ _ ∈ S, α ^ r from sum_congr rfl fun i hi ↦ by simp [x, hi],
      show ∑ i ∈ Y, x i ^ r = ∑ _ ∈ Y, β ^ r from
        sum_congr rfl fun i hi ↦ by simp [x, (mem_sdiff.mp hi).2],
      sum_const, sum_const, hcardS, hcardY, nsmul_eq_mul, nsmul_eq_mul, hα_pow, hβ_pow]
    have hsum : (q : ℝ) + 1 = (r : ℝ) := by exact_mod_cast (show q + 1 = r by omega)
    have := hs_pos.ne'; have := hns_pos.ne'; have := hr_pos.ne'; field_simp; linarith
  let E1 : Finset (Finset (Fin n)) := Y.biUnion fun y ↦ (S.powersetCard q).image (insert y)
  have hE1_sub : E1 ⊆ (oddCandidate r n s).edges := by
    rw [oddCandidate_def, oddCandidateOn_edges_eq_union (by omega)]; exact subset_union_right
  have hdisj_bi : (Y : Set (Fin n)).PairwiseDisjoint
      (fun y ↦ (S.powersetCard q).image (insert y)) := fun y₁ hy₁ y₂ hy₂ hne ↦
    disjoint_left.mpr fun e he₁ he₂ ↦ hne <| by
      rcases mem_image.mp he₁ with ⟨F₁, hF₁, rfl⟩; rcases mem_image.mp he₂ with ⟨F₂, hF₂, hEq⟩
      have hs₁ := insert_sdiff_eq_singleton (mem_sdiff.mp hy₁).2 (mem_powersetCard.mp hF₁).1
      have hs₂ := insert_sdiff_eq_singleton (mem_sdiff.mp hy₂).2 (mem_powersetCard.mp hF₂).1
      have hsing : ({y₁} : Finset (Fin n)) = {y₂} := by rw [← hs₁, ← hs₂, hEq]
      exact mem_singleton.mp (hsing ▸ mem_singleton_self y₁)
  have hsum_E1 : ∑ e ∈ E1, ∏ v ∈ e, x v =
      ((n - s : ℕ) : ℝ) * (s.choose q : ℝ) * (α ^ q * β) := by
    rw [sum_biUnion hdisj_bi]
    have heachY : ∀ y ∈ Y, ∑ e ∈ (S.powersetCard q).image (insert y), ∏ v ∈ e, x v =
        (s.choose q : ℝ) * (α ^ q * β) := fun y hy ↦ by
      have hyS : y ∉ S := (mem_sdiff.mp hy).2
      have hinj : Set.InjOn (insert y) ((S.powersetCard q) : Set (Finset (Fin n))) :=
        fun F₁ hF₁ F₂ hF₂ hEq ↦ by
          have her := congrArg (fun A : Finset (Fin n) ↦ A.erase y) hEq
          rwa [erase_insert fun h ↦ hyS ((mem_powersetCard.mp hF₁).1 h),
            erase_insert fun h ↦ hyS ((mem_powersetCard.mp hF₂).1 h)] at her
      rw [sum_image hinj, sum_congr rfl fun F hF ↦ ?_, sum_const, card_powersetCard, hcardS,
        nsmul_eq_mul]
      rcases mem_powersetCard.mp hF with ⟨hFS, hFq⟩
      rw [prod_insert (fun h ↦ hyS (hFS h)), show x y = β by simp [x, hyS],
        show ∏ v ∈ F, x v = ∏ _ ∈ F, α from prod_congr rfl fun v hv ↦ by simp [x, hFS hv],
        prod_const, hFq, mul_comm]
    rw [sum_congr rfl heachY, sum_const, hcardY, nsmul_eq_mul, mul_assoc]
  have hpoly_ge : (r : ℝ) * (((n - s : ℕ) : ℝ) * (s.choose q : ℝ) * (α ^ q * β)) ≤
      polyEval (oddCandidate r n s) x := by
    rw [polyEval_apply, ← hsum_E1]; exact mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg hE1_sub fun _ _ _ ↦ prod_nonneg fun v _ ↦ hx_nn v) hr_pos.le
  have halg : (r : ℝ) * (((n - s : ℕ) : ℝ) * (s.choose q : ℝ) * (α ^ q * β)) =
      asympConst r s * ((n - s : ℕ) : ℝ) ^ ((q : ℝ) / (r : ℝ)) := by
    have hαq : α ^ q = ((q : ℝ) / (s : ℝ)) ^ ((q : ℝ) / (r : ℝ)) *
        ((1 : ℝ) / (r : ℝ)) ^ ((q : ℝ) / (r : ℝ)) := by
      rw [← Real.rpow_natCast α q, ← Real.rpow_mul (by positivity), one_div_mul_eq_div,
        show (q : ℝ) / ((r : ℝ) * (s : ℝ)) = ((q : ℝ) / (s : ℝ)) * ((1 : ℝ) / (r : ℝ)) by ring,
        Real.mul_rpow (by positivity) (by positivity)]
    have hβ_sp : β = ((1 : ℝ) / (r : ℝ)) ^ ((1 : ℝ) / (r : ℝ)) *
        ((1 : ℝ) / ((n - s : ℕ) : ℝ)) ^ ((1 : ℝ) / (r : ℝ)) := by
      change ((1 : ℝ) / ((r : ℝ) * ((n - s : ℕ) : ℝ))) ^ ((1 : ℝ) / (r : ℝ)) = _
      rw [show (1 : ℝ) / ((r : ℝ) * ((n - s : ℕ) : ℝ)) =
        ((1 : ℝ) / (r : ℝ)) * ((1 : ℝ) / ((n - s : ℕ) : ℝ)) by ring,
        Real.mul_rpow (by positivity) (by positivity)]
    have hr_c : ((1 : ℝ) / (r : ℝ)) ^ ((q : ℝ) / (r : ℝ)) *
        ((1 : ℝ) / (r : ℝ)) ^ ((1 : ℝ) / (r : ℝ)) = (1 : ℝ) / (r : ℝ) := by
      rw [← Real.rpow_add (by positivity), ← add_div,
        show (q : ℝ) + 1 = (r : ℝ) by exact_mod_cast (show q + 1 = r by omega),
        div_self hr_pos.ne', Real.rpow_one]
    have hns_c : ((n - s : ℕ) : ℝ) * ((1 : ℝ) / ((n - s : ℕ) : ℝ)) ^ ((1 : ℝ) / (r : ℝ)) =
        ((n - s : ℕ) : ℝ) ^ ((q : ℝ) / (r : ℝ)) := by
      have hexp : (1 : ℝ) + -((1 : ℝ) / (r : ℝ)) = (q : ℝ) / (r : ℝ) := by
        have h1 : (q : ℝ) + 1 = (r : ℝ) := by exact_mod_cast (show q + 1 = r by omega)
        have := hr_pos.ne'; field_simp; linarith
      rw [← hexp, Real.rpow_add hns_pos, Real.rpow_one, Real.rpow_neg hns_pos.le,
        ← Real.inv_rpow hns_pos.le, one_div]
    rw [asympConst_apply, hαq, hβ_sp]
    have hring : (r : ℝ) * (((n - s : ℕ) : ℝ) * (s.choose q : ℝ) *
        ((((q : ℝ) / (s : ℝ)) ^ ((q : ℝ) / (r : ℝ)) *
          ((1 : ℝ) / (r : ℝ)) ^ ((q : ℝ) / (r : ℝ))) *
          (((1 : ℝ) / (r : ℝ)) ^ ((1 : ℝ) / (r : ℝ)) *
            ((1 : ℝ) / ((n - s : ℕ) : ℝ)) ^ ((1 : ℝ) / (r : ℝ))))) =
        ((r : ℝ) * (((1 : ℝ) / (r : ℝ)) ^ ((q : ℝ) / (r : ℝ)) *
          ((1 : ℝ) / (r : ℝ)) ^ ((1 : ℝ) / (r : ℝ)))) *
        ((s.choose q : ℝ) * ((q : ℝ) / (s : ℝ)) ^ ((q : ℝ) / (r : ℝ))) *
        (((n - s : ℕ) : ℝ) * ((1 : ℝ) / ((n - s : ℕ) : ℝ)) ^ ((1 : ℝ) / (r : ℝ))) := by ring
    rw [hring, hr_c, mul_one_div_cancel hr_pos.ne', one_mul, hns_c]
  exact (halg ▸ hpoly_ge).trans (polyEval_le_adjSpectralRadius hr _ hx_sph)

/-- Exact lower bound on the spectral radius of $\mathcal{S}_{n,s}^{(r),+}$ (`2 ≤ r`,
`r - 1 ≤ s < n`). -/
theorem evenCandidate_spectralRadius_ge_exact {r s n : ℕ} (hr : 2 ≤ r) (hs : r - 1 ≤ s)
    (hsn : s < n) :
    asympConst r s * ((n - s : ℕ) : ℝ) ^ (((r - 1 : ℕ) : ℝ) / (r : ℝ)) ≤
      adjSpectralRadius (evenCandidate r n s) := by
  have hne : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  exact (oddCandidate_spectralRadius_ge_exact hr hs hsn).trans
    (adjSpectralRadius_mono hr (oddCandidate_edges_subset_evenCandidate r n s))

/-- Asymptotic lower bound on $\rho(\mathcal{S}_{n,s}^{(r)})$ for fixed `2 ≤ r`, `r - 1 ≤ s`,
and `ε > 0`. -/
theorem oddCandidate_spectralRadius_ge_asymp {r s : ℕ} (hr : 2 ≤ r) (hs : r - 1 ≤ s)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N,
      (asympConst r s - ε) * (n : ℝ) ^ (((r - 1 : ℕ) : ℝ) / (r : ℝ)) ≤
        adjSpectralRadius (oddCandidate r n s) := by
  set p : ℝ := ((r - 1 : ℕ) : ℝ) / (r : ℝ)
  have hL_pos : 0 < asympConst r s := asympConst_pos hr hs
  have hp_le1 : p ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast Nat.sub_le r 1) (Nat.cast_nonneg r)
  refine ⟨max (s + 1) (Nat.ceil (asympConst r s * (s : ℝ) / ε) + 1), fun n hn ↦ ?_⟩
  have hsn : s < n := Nat.lt_of_lt_of_le (Nat.lt_succ_self s) ((le_max_left _ _).trans hn)
  have hn_ceil : Nat.ceil (asympConst r s * (s : ℝ) / ε) + 1 ≤ n := (le_max_right _ _).trans hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hnp_pos : 0 < (n : ℝ) ^ p := Real.rpow_pos_of_pos hn_pos p
  have hns_pos : (0 : ℝ) < ((n - s : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ n - s by omega)
  have hrpow_ge : ((n - s : ℕ) : ℝ) / (n : ℝ) ≤ (((n - s : ℕ) : ℝ) / (n : ℝ)) ^ p := by
    simpa using Real.rpow_le_rpow_of_exponent_ge (div_pos hns_pos hn_pos)
      (div_le_one_of_le₀ (by exact_mod_cast Nat.sub_le n s) hn_pos.le) hp_le1
  have hlt_n : asympConst r s * (s : ℝ) / ε < (n : ℝ) :=
    (Nat.le_ceil _).trans_lt (by exact_mod_cast hn_ceil)
  have hsub_le : asympConst r s - ε ≤ asympConst r s * (((n - s : ℕ) : ℝ) / (n : ℝ)) := by
    have hε_gt : asympConst r s * (s : ℝ) / (n : ℝ) < ε :=
      (div_lt_iff₀ hn_pos).mpr ((div_lt_iff₀ hε).mp hlt_n |>.trans_eq (mul_comm _ _))
    rw [Nat.cast_sub hsn.le, sub_div, div_self hn_pos.ne']
    linarith [show asympConst r s * (1 - (s : ℝ) / (n : ℝ)) =
      asympConst r s - asympConst r s * (s : ℝ) / (n : ℝ) by ring]
  have hcoef_le : asympConst r s - ε ≤ asympConst r s * (((n - s : ℕ) : ℝ) / (n : ℝ)) ^ p :=
    hsub_le.trans (mul_le_mul_of_nonneg_left hrpow_ge hL_pos.le)
  refine (mul_le_mul_of_nonneg_right hcoef_le hnp_pos.le |>.trans_eq ?_).trans
    (oddCandidate_spectralRadius_ge_exact hr hs hsn)
  rw [Real.div_rpow hns_pos.le hn_pos.le, mul_assoc, div_mul_cancel₀ _ hnp_pos.ne']

/-- Asymptotic lower bound on $\rho(\mathcal{S}_{n,s}^{(r),+})$ for fixed `2 ≤ r`, `r - 1 ≤ s`,
and `ε > 0`. -/
theorem evenCandidate_spectralRadius_ge_asymp {r s : ℕ} (hr : 2 ≤ r) (hs : r - 1 ≤ s)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N,
      (asympConst r s - ε) * (n : ℝ) ^ (((r - 1 : ℕ) : ℝ) / (r : ℝ)) ≤
        adjSpectralRadius (evenCandidate r n s) := by
  obtain ⟨N, hN⟩ := oddCandidate_spectralRadius_ge_asymp hr hs hε
  refine ⟨max N 1, fun n hn ↦ ?_⟩; have hne : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  exact (hN n (le_of_max_le_left hn)).trans
    (adjSpectralRadius_mono hr (oddCandidate_edges_subset_evenCandidate r n s))

/-- Asymptotic lower bound on $\mathrm{spex}_r(n, k)$ (`2 ≤ r`, `r - 1 ≤ s`,
`k = 2 * s + 1` or `k = 2 * s + 2`). -/
theorem spex_ge_asymp {r s k : ℕ} (hr : 2 ≤ r) (hs : r - 1 ≤ s)
    (hk : k = 2 * s + 1 ∨ k = 2 * s + 2) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N,
      (asympConst r s - ε) * (n : ℝ) ^ (((r - 1 : ℕ) : ℝ) / (r : ℝ)) ≤ spex r n k := by
  rcases hk with rfl | rfl
  · obtain ⟨N, hN⟩ := oddCandidate_spectralRadius_ge_asymp hr hs hε
    exact ⟨N, fun n hn ↦ (hN n hn).trans (adjSpectralRadius_le_spex hr (Fintype.card_fin n)
      (isBergeLongCycleFree_oddCandidate r n s))⟩
  · obtain ⟨N, hN⟩ := evenCandidate_spectralRadius_ge_asymp hr hs hε
    exact ⟨N, fun n hn ↦ (hN n hn).trans (adjSpectralRadius_le_spex hr (Fintype.card_fin n)
      (isBergeLongCycleFree_evenCandidate r n s))⟩

end CandidateLowerBounds

/-! ### Connectedness and strict vertex-count monotonicity of candidates -/

section CandidateMonotonicity

private lemma mem_oddCandidate_insert_outside {r m s : ℕ} (hr : 1 ≤ r) {y : Fin m}
    (hy : y ∉ coreFin m s) {F : Finset (Fin m)} (hFS : F ⊆ coreFin m s) (hFc : #F = r - 1) :
    insert y F ∈ (oddCandidate r m s).edges := by
  rw [oddCandidate_def, oddCandidateOn_edges_eq_union hr]
  exact mem_union_right _ (mem_biUnion.mpr ⟨y, mem_sdiff.mpr ⟨mem_univ _, hy⟩,
    mem_image.mpr ⟨F, mem_powersetCard.mpr ⟨hFS, hFc⟩, rfl⟩⟩)

/-- For `2 ≤ r`, `r - 1 ≤ s`, and `s < m`, `(oddCandidate r m s).toHypergraph` is connected. -/
theorem oddCandidate_connected {r s m : ℕ} (hr : 2 ≤ r) (hs : r - 1 ≤ s) (hsm : s < m) :
    (oddCandidate r m s).toHypergraph.IsConnected := by
  have hs1 : 1 ≤ s := by omega
  have hne : Nonempty (Fin m) := ⟨⟨0, lt_trans hs1 hsm⟩⟩
  rw [toHypergraph_isConnected_iff_primalGraph_connected]
  let y₀ : Fin m := ⟨s, hsm⟩; have hy₀_not : y₀ ∉ coreFin m s := by simp [y₀]
  have hreach_y₀ : ∀ z : Fin m, (oddCandidate r m s).primalGraph.Reachable z y₀ := fun z ↦ by
    by_cases hzS : z ∈ coreFin m s
    · obtain ⟨T, hTsub, hTcard⟩ := exists_subset_card_eq
        (show r - 2 ≤ #((coreFin m s).erase z) by
          rw [card_erase_of_mem hzS, card_coreFin hsm.le]; omega)
      let F : Finset (Fin m) := insert z T
      have hzT : z ∉ T := fun h ↦ (mem_erase.mp (hTsub h)).1 rfl
      have hFS : F ⊆ coreFin m s := insert_subset hzS (hTsub.trans (erase_subset _ _))
      have hFc : #F = r - 1 := by rw [card_insert_of_notMem hzT, hTcard]; omega
      have hzy₀ : z ≠ y₀ := fun h ↦ by
        have h1 : z.val = s := congrArg Fin.val h; have h2 := mem_coreFin_iff.mp hzS; omega
      exact SimpleGraph.Adj.reachable (UniformHypergraph.primalGraph_adj.mpr
        ⟨hzy₀, insert y₀ F, mem_oddCandidate_insert_outside (by omega) hy₀_not hFS hFc,
          mem_insert_of_mem (mem_insert_self z T), mem_insert_self y₀ F⟩)
    · by_cases hzy₀ : z = y₀
      · subst hzy₀; exact SimpleGraph.Reachable.refl y₀
      · let F₀ : Finset (Fin m) := coreFin m (r - 1)
        have hF₀S : F₀ ⊆ coreFin m s := fun i hi ↦
          mem_coreFin_iff.mpr ((mem_coreFin_iff.mp hi).trans_le hs)
        have hF₀c : #F₀ = r - 1 := card_coreFin (by omega)
        let x₀ : Fin m := ⟨0, lt_trans hs1 hsm⟩
        have hx₀F : x₀ ∈ F₀ := mem_coreFin_iff.mpr (show 0 < r - 1 by omega)
        exact ((UniformHypergraph.primalGraph_adj (H := oddCandidate r m s)).mpr
          ⟨fun h : z = x₀ ↦ hzS (h ▸ hF₀S hx₀F), insert z F₀,
            mem_oddCandidate_insert_outside (by omega) hzS hF₀S hF₀c,
            mem_insert_self z F₀, mem_insert_of_mem hx₀F⟩).reachable.trans
          ((UniformHypergraph.primalGraph_adj (H := oddCandidate r m s)).mpr
            ⟨fun h : x₀ = y₀ ↦ hy₀_not (h ▸ hF₀S hx₀F), insert y₀ F₀,
              mem_oddCandidate_insert_outside (by omega) hy₀_not hF₀S hF₀c,
              mem_insert_of_mem hx₀F, mem_insert_self y₀ F₀⟩).reachable
  exact ⟨fun u v ↦ (hreach_y₀ u).trans (hreach_y₀ v).symm⟩

private lemma map_castSucc_sdiff_coreFin {m s : ℕ} (f : Finset (Fin m)) :
    f.map Fin.castSuccEmb \ coreFin (m + 1) s = (f \ coreFin m s).map Fin.castSuccEmb := by
  ext j; simp only [mem_sdiff, mem_map, mem_coreFin_iff]
  constructor <;> [rintro ⟨⟨i, hif, rfl⟩, his⟩; rintro ⟨i, ⟨hif, his⟩, rfl⟩] <;>
    [exact ⟨i, ⟨hif, his⟩, rfl⟩; exact ⟨⟨i, hif, rfl⟩, his⟩]

/-- Strict monotonicity of the odd-candidate spectral radius (`2 ≤ r`, `r - 1 ≤ s`,
`s + 1 ≤ m`). -/
theorem adjSpectralRadius_oddCandidate_strictMono {r s m : ℕ} (hr : 2 ≤ r) (hs : r - 1 ≤ s)
    (hsm : s + 1 ≤ m) :
    adjSpectralRadius (oddCandidate r m s) < adjSpectralRadius (oddCandidate r (m + 1) s) := by
  have hne : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  have hsub : ((oddCandidate r m s).mapEmb Fin.castSuccEmb).edges ⊆
      (oddCandidate r (m + 1) s).edges := fun e he ↦ by
    rcases UniformHypergraph.mem_mapEmb_edges_iff.mp he with ⟨f, hf, rfl⟩
    rw [mem_oddCandidate_edges_iff] at hf ⊢; rwa [card_map, map_castSucc_sdiff_coreFin, card_map]
  rw [adjSpectralRadius_apply, adjSpectralRadius_apply]
  exact UniformHypergraph.spectralRadius_lt_of_mapEmb hr (H' := oddCandidate r m s)
    Fin.castSuccEmb (oddCandidate_connected hr hs (by omega)) hsub (by simp)

/-- Strict monotonicity of the even-candidate spectral radius (`2 ≤ r`, `r - 1 ≤ s`,
`s + 2 ≤ m`). -/
theorem adjSpectralRadius_evenCandidate_strictMono {r s m : ℕ} (hr : 2 ≤ r) (hs : r - 1 ≤ s)
    (hsm : s + 2 ≤ m) :
    adjSpectralRadius (evenCandidate r m s) < adjSpectralRadius (evenCandidate r (m + 1) s) := by
  have hne : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  have hne1 : Nonempty (Fin (m + 1)) := ⟨⟨0, by omega⟩⟩
  have hconn : (evenCandidate r (m + 1) s).toHypergraph.IsConnected := by
    have hodd := (toHypergraph_isConnected_iff_primalGraph_connected _).mp
      (oddCandidate_connected hr hs (by omega : s < m + 1))
    rw [toHypergraph_isConnected_iff_primalGraph_connected]
    refine ⟨fun u v ↦ (hodd.preconnected u v).mono fun a b hadj ↦ ?_⟩
    rcases UniformHypergraph.primalGraph_adj.mp hadj with ⟨hne_ab, e, he, ha, hb⟩
    exact UniformHypergraph.primalGraph_adj.mpr
      ⟨hne_ab, e, oddCandidate_edges_subset_evenCandidate r (m + 1) s he, ha, hb⟩
  have hsub : ((evenCandidate r m s).mapEmb Fin.castSuccEmb).edges ⊆
      (evenCandidate r (m + 1) s).edges := fun e he ↦ by
    rcases UniformHypergraph.mem_mapEmb_edges_iff.mp he with ⟨f, hf, rfl⟩
    rw [evenCandidate_eq_evenCandidateOn hr hsm, mem_evenCandidateOn_edges_iff_sdiff] at hf
    rw [evenCandidate_eq_evenCandidateOn hr (by omega), mem_evenCandidateOn_edges_iff_sdiff,
      card_map, map_castSucc_sdiff_coreFin, card_map]
    refine ⟨hf.1, hf.2.imp id fun hpair ↦ ?_⟩
    rw [hpair]; ext j; simp only [mem_map, mem_insert, mem_singleton]; constructor
    · rintro ⟨i, rfl | rfl, rfl⟩ <;> [exact Or.inl (Fin.ext rfl); exact Or.inr (Fin.ext rfl)]
    · rintro (rfl | rfl)
      · exact ⟨⟨s, by omega⟩, Or.inl rfl, Fin.ext rfl⟩
      · exact ⟨⟨s + 1, by omega⟩, Or.inr rfl, Fin.ext rfl⟩
  rw [adjSpectralRadius_apply, adjSpectralRadius_apply]
  exact UniformHypergraph.spectralRadius_lt_of_mapEmb hr (H' := evenCandidate r m s)
    Fin.castSuccEmb hconn hsub (by simp)

end CandidateMonotonicity

/-! ### Core-tail optimization, Hölder inequality, Perron sorting, and fixed-cutoff bound -/

section RayleighCutoff

private lemma rpow_core_tail_le_and_eq_iff {r : ℕ} (hr : 2 ≤ r) {A T : ℝ}
    (hT : 0 ≤ T) (hTA : T ≤ A) :
    (T ^ (((r - 1 : ℕ) : ℝ) / (r : ℝ)) * (A - T) ^ ((1 : ℝ) / (r : ℝ)) ≤
      A * ((((r - 1 : ℕ) : ℝ) ^ (((r - 1 : ℕ) : ℝ) / (r : ℝ))) / (r : ℝ))) ∧
      (T ^ (((r - 1 : ℕ) : ℝ) / (r : ℝ)) * (A - T) ^ ((1 : ℝ) / (r : ℝ)) =
        A * ((((r - 1 : ℕ) : ℝ) ^ (((r - 1 : ℕ) : ℝ) / (r : ℝ))) / (r : ℝ)) ↔
        T = A * (((r - 1 : ℕ) : ℝ) / (r : ℝ))) := by
  set q : ℕ := r - 1
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
  have hqr_pos : (0 : ℝ) < (q : ℝ) / (r : ℝ) := div_pos hq_pos hr_pos
  have hqr_sum : (q : ℝ) + 1 = (r : ℝ) := by exact_mod_cast (show q + 1 = r by omega)
  have hw_sum : (q : ℝ) / (r : ℝ) + (1 : ℝ) / (r : ℝ) = 1 := by
    rw [← add_div, hqr_sum, div_self hr_pos.ne']
  have hc_pos : 0 < (q : ℝ) ^ ((q : ℝ) / (r : ℝ)) := Real.rpow_pos_of_pos hq_pos _
  set p₁ : ℝ := T / (q : ℝ); set p₂ : ℝ := A - T
  have hp₁_nn : 0 ≤ p₁ := div_nonneg hT hq_pos.le
  have hp₂_nn : 0 ≤ p₂ := sub_nonneg.mpr hTA
  have hgm : p₁ ^ ((q : ℝ) / (r : ℝ)) * p₂ ^ ((1 : ℝ) / (r : ℝ)) =
      (T ^ ((q : ℝ) / (r : ℝ)) * (A - T) ^ ((1 : ℝ) / (r : ℝ))) /
        ((q : ℝ) ^ ((q : ℝ) / (r : ℝ))) := by
    rw [Real.div_rpow hT hq_pos.le, div_mul_eq_mul_div]
  have ham : ((q : ℝ) / (r : ℝ)) * p₁ + ((1 : ℝ) / (r : ℝ)) * p₂ = A / (r : ℝ) := by
    dsimp only [p₁, p₂]; have := hq_pos.ne'; have := hr_pos.ne'; field_simp; ring
  have hle := Real.geom_mean_le_arith_mean2_weighted hqr_pos.le (by positivity)
    hp₁_nn hp₂_nn hw_sum
  rw [hgm, ham] at hle
  refine ⟨((div_le_iff₀ hc_pos).mp hle).trans_eq (by ring), ?_⟩
  have heq_iff := Real.geom_mean_eq_arith_mean2_weighted_iff_of_pos hqr_pos (by positivity)
    hp₁_nn hp₂_nn hw_sum
  rw [hgm, ham, div_eq_iff hc_pos.ne'] at heq_iff
  rw [show A * (((q : ℝ) ^ ((q : ℝ) / (r : ℝ))) / (r : ℝ)) =
    A / (r : ℝ) * (q : ℝ) ^ ((q : ℝ) / (r : ℝ)) by ring, heq_iff]
  dsimp only [p₁, p₂]
  rw [div_eq_iff hq_pos.ne', ← mul_div_assoc, eq_div_iff hr_pos.ne', ← hqr_sum]
  constructor <;> intro h <;> linarith [show T * ((q : ℝ) + 1) = T * (q : ℝ) + T by ring,
    show (A - T) * (q : ℝ) = A * (q : ℝ) - T * (q : ℝ) by ring]

/-- **Core-tail maximization bound**: for `2 ≤ r`, `0 ≤ T`, and `T ≤ A`,
`T ^ ((r - 1) / r) * (A - T) ^ (1 / r) ≤ A * ((r - 1) ^ ((r - 1) / r) / r)`. -/
theorem rpow_core_tail_le {r : ℕ} (hr : 2 ≤ r) {A T : ℝ} (hT : 0 ≤ T) (hTA : T ≤ A) :
    T ^ (((r - 1 : ℕ) : ℝ) / (r : ℝ)) * (A - T) ^ ((1 : ℝ) / (r : ℝ)) ≤
      A * ((((r - 1 : ℕ) : ℝ) ^ (((r - 1 : ℕ) : ℝ) / (r : ℝ))) / (r : ℝ)) :=
  (rpow_core_tail_le_and_eq_iff hr hT hTA).1

/-- **Equality characterization for `rpow_core_tail_le`**: for `2 ≤ r` and `0 ≤ T ≤ A`,
equality holds if and only if `T = A * ((r - 1) / r)`. -/
theorem rpow_core_tail_eq_iff {r : ℕ} (hr : 2 ≤ r) {A T : ℝ} (hT : 0 ≤ T) (hTA : T ≤ A) :
    T ^ (((r - 1 : ℕ) : ℝ) / (r : ℝ)) * (A - T) ^ ((1 : ℝ) / (r : ℝ)) =
      A * ((((r - 1 : ℕ) : ℝ) ^ (((r - 1 : ℕ) : ℝ) / (r : ℝ))) / (r : ℝ)) ↔
      T = A * (((r - 1 : ℕ) : ℝ) / (r : ℝ)) :=
  (rpow_core_tail_le_and_eq_iff hr hT hTA).2

/-- **Hölder bound on coordinate sums**: for `2 ≤ r` and a nonnegative vector `x` on `S`,
`∑ v ∈ S, x v ≤ (#S) ^ ((r - 1) / r) * (∑ v ∈ S, x v ^ r) ^ (1 / r)`. -/
theorem holder_sum_le_rpow {r : ℕ} (hr : 2 ≤ r) {V : Type*} (S : Finset V) (x : V → ℝ)
    (hx : ∀ v ∈ S, 0 ≤ x v) :
    ∑ v ∈ S, x v ≤
      (#S : ℝ) ^ (((r - 1 : ℕ) : ℝ) / (r : ℝ)) * (∑ v ∈ S, x v ^ r) ^ ((1 : ℝ) / (r : ℝ)) := by
  set q : ℕ := r - 1; have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
  have hpq : Real.HolderConjugate ((r : ℝ) / (q : ℝ)) (r : ℝ) := by
    rw [Real.holderConjugate_iff]
    refine ⟨(one_lt_div hq_pos).mpr (by exact_mod_cast (show q < r by omega)), ?_⟩
    have hsum : (q : ℝ) + 1 = (r : ℝ) := by exact_mod_cast (show q + 1 = r by omega)
    have := hq_pos.ne'; have := hr_pos.ne'; field_simp; linarith
  simpa [Real.one_rpow, one_div_div, Real.rpow_natCast] using
    Real.inner_le_Lp_mul_Lq_of_nonneg S hpq (fun _ _ ↦ zero_le_one) hx

/-- **Nonincreasing Perron relabeling on `Fin n`**: for `2 ≤ r`, `1 ≤ n`, and any
`H₀ : UniformHypergraph r (Fin n)`, there exist an isomorphic hypergraph
`H : UniformHypergraph r (Fin n)`, an isomorphism `φ : H₀.Iso H`, and a nonincreasing vector
`x ∈ Hypermatrix.unitSphereNonneg r (Fin n)` (`Antitone x`) attaining
`polyEval H x = adjSpectralRadius H` and satisfying the Perron eigen-equation at every vertex. -/
theorem exists_iso_antitone_perronVector {r n : ℕ} (hr : 2 ≤ r) (hn : 1 ≤ n)
    (H₀ : UniformHypergraph r (Fin n)) :
    ∃ (H : UniformHypergraph r (Fin n)) (_ : H₀.Iso H)
      (x : Fin n → ℝ), x ∈ Hypermatrix.unitSphereNonneg r (Fin n) ∧ Antitone x ∧
      polyEval H x = adjSpectralRadius H ∧
      ∀ v : Fin n, adjSpectralRadius H * x v ^ (r - 1) =
        ∑ e ∈ H.incEdges v, vertProd x (e.erase v) := by
  have hne : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨x₀, hx₀_sph, hx₀_eval, hx₀_eig, _⟩ := exists_perronVector_polyEval hr H₀
  let σ : Equiv.Perm (Fin n) := Tuple.sortDesc x₀; let H := H₀.mapEquiv σ.symm
  let φ : H₀.Iso H := UniformHypergraph.isoMapEquiv σ.symm H₀; let x : Fin n → ℝ := x₀ ∘ σ
  have hx_sph : x ∈ Hypermatrix.unitSphereNonneg r (Fin n) :=
    ⟨fun i ↦ hx₀_sph.1 (σ i), (Equiv.sum_comp σ fun j ↦ x₀ j ^ r).trans hx₀_sph.2⟩
  have hrad_eq : adjSpectralRadius H₀ = adjSpectralRadius H := adjSpectralRadius_iso_eq hr φ
  have hmemH : ∀ e : Finset (Fin n), e ∈ H.edges ↔ e.map σ.toEmbedding ∈ H₀.edges := by simp [H]
  have hpoly_eq : polyEval H x = polyEval H₀ x₀ := by
    rw [polyEval_apply, polyEval_apply]; congr 1
    refine sum_bij (fun e _ ↦ e.map σ.toEmbedding) (fun e he ↦ (hmemH e).mp he)
      (fun _ _ _ _ h ↦ Finset.map_injective σ.toEmbedding h) (fun f hf ↦ ?_)
      (fun e _ ↦ (prod_map e σ.toEmbedding x₀).symm)
    have hmap : (f.map σ.symm.toEmbedding).map σ.toEmbedding = f := by ext v; simp
    exact ⟨f.map σ.symm.toEmbedding, (hmemH _).mpr (hmap.symm ▸ hf), hmap⟩
  refine ⟨H, φ, x, hx_sph, Tuple.antitone_sortDesc x₀,
    hpoly_eq.trans (hx₀_eval.trans hrad_eq), fun v ↦ ?_⟩
  rw [← hrad_eq]
  change adjSpectralRadius H₀ * x₀ (σ v) ^ (r - 1) = ∑ e ∈ H.incEdges v, vertProd x (e.erase v)
  rw [hx₀_eig (σ v)]; refine (sum_bij (fun e _ ↦ e.map σ.toEmbedding) ?_
    (fun _ _ _ _ h ↦ Finset.map_injective σ.toEmbedding h) ?_ ?_).symm
  · intro e he; rcases UniformHypergraph.mem_incEdges_iff.mp he with ⟨heH, hve⟩
    exact UniformHypergraph.mem_incEdges_iff.mpr ⟨(hmemH e).mp heH, mem_map.mpr ⟨v, hve, rfl⟩⟩
  · intro f hf; rcases UniformHypergraph.mem_incEdges_iff.mp hf with ⟨hfH₀, hvf⟩
    have hmap : (f.map σ.symm.toEmbedding).map σ.toEmbedding = f := by ext u; simp
    exact ⟨f.map σ.symm.toEmbedding, UniformHypergraph.mem_incEdges_iff.mpr
      ⟨(hmemH _).mpr (hmap.symm ▸ hfH₀), mem_map.mpr ⟨σ v, hvf, by simp⟩⟩, hmap⟩
  · intro e _; rw [vertProd_apply, vertProd_apply]
    have her : (e.map σ.toEmbedding).erase (σ v) = (e.erase v).map σ.toEmbedding := by
      ext u; simp only [mem_erase, mem_map]
      exact ⟨fun ⟨hne, w, hwe, hwu⟩ ↦ ⟨w, ⟨fun hwv ↦ hne (hwu ▸ hwv ▸ rfl), hwe⟩, hwu⟩,
        fun ⟨w, ⟨hwv, hwe⟩, hwu⟩ ↦ ⟨hwu ▸ σ.injective.ne hwv, w, hwe, hwu⟩⟩
    rw [her, prod_map]; rfl

private lemma coord_le_one_of_unitSphereNonneg {r : ℕ} (hr : 1 ≤ r) {V : Type*} [Fintype V]
    {x : V → ℝ} (hx : x ∈ Hypermatrix.unitSphereNonneg r V) (v : V) : x v ≤ 1 := by
  have hpow : x v ^ r ≤ 1 :=
    (single_le_sum (fun u _ ↦ pow_nonneg (hx.1 u) r) (mem_univ v)).trans_eq hx.2
  by_contra hgt; push Not at hgt; linarith [one_lt_pow₀ hgt (by omega : r ≠ 0)]

private lemma val_le_of_strictMono {a b : ℕ} {f : Fin a → Fin b} (hf : StrictMono f) :
    ∀ j : Fin a, j.val ≤ (f j).val
  | ⟨0, _⟩ => Nat.zero_le _
  | ⟨k + 1, hk⟩ => Nat.succ_le_of_lt <| (val_le_of_strictMono hf ⟨k, by omega⟩).trans_lt
      (Fin.lt_def.mp (hf (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k))))

/-- **Fixed-cutoff Rayleigh quotient upper bound**: let `3 ≤ r`, `2 * r + 1 ≤ k`,
`s := (k - 1) / 2`, `s ≤ M`, and `M ≤ n`. For every Berge-$C_{\ge k}$-free `r`-uniform hypergraph
`H` on `Fin n` and nonincreasing `x ∈ Hypermatrix.unitSphereNonneg r (Fin n)` (`Antitone x`),
setting `R := ∑ i ∈ univ.filter (fun i : Fin n ↦ M ≤ i.val), x i ^ r`, we have
`polyEval H x ≤ r * elemSymm (r - 1) (coreFin n s) x * (n ^ ((r - 1) / r) * R ^ (1 / r)) +
r * ((k - 1).choose r) * M ^ (-1 / r) * n ^ ((r - 1) / r) +
r * (M.choose r + ((k - 1).choose r) * M + M * 2 ^ (M.choose (r - 1)) * M.choose (r - 1))`. -/
theorem rayleigh_fixed_cutoff_bound {r k M n : ℕ} (hr : 3 ≤ r) (hk : 2 * r + 1 ≤ k)
    (hM : (k - 1) / 2 ≤ M) (hn : M ≤ n) {H : UniformHypergraph r (Fin n)}
    (hfree : IsBergeLongCycleFree k H) {x : Fin n → ℝ}
    (hx : x ∈ Hypermatrix.unitSphereNonneg r (Fin n)) (hanti : Antitone x) :
    polyEval H x ≤
      (r : ℝ) * elemSymm (r - 1) (coreFin n ((k - 1) / 2)) x *
          ((n : ℝ) ^ (((r - 1 : ℕ) : ℝ) / (r : ℝ)) *
            (∑ i ∈ univ.filter (fun i : Fin n ↦ M ≤ i.val), x i ^ r) ^ ((1 : ℝ) / (r : ℝ))) +
        (r : ℝ) * ((k - 1).choose r : ℝ) * (M : ℝ) ^ (-(1 : ℝ) / (r : ℝ)) *
          (n : ℝ) ^ (((r - 1 : ℕ) : ℝ) / (r : ℝ)) +
        (r : ℝ) * ((M.choose r : ℝ) + ((k - 1).choose r : ℝ) * (M : ℝ) +
          (M : ℝ) * (2 : ℝ) ^ (M.choose (r - 1)) * (M.choose (r - 1) : ℝ)) := by
  set s : ℕ := (k - 1) / 2; set q : ℕ := r - 1; set κ : ℕ := (k - 1).choose r
  have hqs : q ≤ s := by omega
  have hrk : r + 3 ≤ k := by omega
  have hk_par : k = 2 * s + 1 ∨ k = 2 * s + 2 := by omega
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 1 ≤ M by omega)
  have hx_nn : ∀ i : Fin n, 0 ≤ x i := hx.1
  have hx_le1 : ∀ i : Fin n, x i ≤ 1 := coord_le_one_of_unitSphereNonneg (by omega) hx
  have hprod_nn : ∀ A : Finset (Fin n), 0 ≤ ∏ v ∈ A, x v := fun A ↦ prod_nonneg fun v _ ↦ hx_nn v
  have hprod_le1 : ∀ A : Finset (Fin n), ∏ v ∈ A, x v ≤ 1 := fun A ↦
    (prod_le_prod₀ (fun v _ ↦ hx_nn v) (fun v _ ↦ hx_le1 v)).trans_eq prod_const_one
  let X : Finset (Fin n) := coreFin n M; let Y : Finset (Fin n) := univ \ X
  have hcardX : #X = M := card_coreFin hn
  have hY_eq : Y = univ.filter (fun i : Fin n ↦ M ≤ i.val) := by ext i; simp [Y, X, not_lt]
  have hsum_Y_rpow : ∑ y ∈ Y, x y ≤ (n : ℝ) ^ ((q : ℝ) / (r : ℝ)) *
      (∑ i ∈ univ.filter (fun i : Fin n ↦ M ≤ i.val), x i ^ r) ^ ((1 : ℝ) / (r : ℝ)) := by
    have hcard_le : (#Y : ℝ) ^ ((q : ℝ) / (r : ℝ)) ≤ (n : ℝ) ^ ((q : ℝ) / (r : ℝ)) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _)
        (by exact_mod_cast (card_le_univ Y).trans_eq (Fintype.card_fin n)) (by positivity)
    rw [← hY_eq]; exact (holder_sum_le_rpow (by omega : 2 ≤ r) Y x fun y _ ↦ hx_nn y).trans
      (mul_le_mul_of_nonneg_right hcard_le
        (Real.rpow_nonneg (sum_nonneg fun y _ ↦ pow_nonneg (hx_nn y) r) _))
  have hsum_Y_le : ∑ y ∈ Y, x y ≤ (n : ℝ) ^ ((q : ℝ) / (r : ℝ)) := by
    have hR_le1 : (∑ i ∈ univ.filter (fun i : Fin n ↦ M ≤ i.val), x i ^ r) ^
        ((1 : ℝ) / (r : ℝ)) ≤ 1 := by
      simpa using Real.rpow_le_rpow (sum_nonneg fun i _ ↦ pow_nonneg (hx_nn i) r)
        ((sum_le_univ_sum_of_nonneg fun i ↦ pow_nonneg (hx_nn i) r).trans_eq hx.2)
        (by positivity : (0 : ℝ) ≤ (1 : ℝ) / (r : ℝ))
    exact hsum_Y_rpow.trans ((mul_le_mul_of_nonneg_left hR_le1 (by positivity)).trans_eq
      (mul_one _))
  let E0 := H.edges.filter fun e ↦ #(e ∩ Y) = 0; let E1 := H.edges.filter fun e ↦ #(e ∩ Y) = 1
  let E2 := H.edges.filter fun e ↦ 2 ≤ #(e ∩ Y)
  have hsplit_edges : ∑ e ∈ H.edges, (∏ v ∈ e, x v) =
      (∑ e ∈ E0, ∏ v ∈ e, x v) + (∑ e ∈ E1, ∏ v ∈ e, x v) + (∑ e ∈ E2, ∏ v ∈ e, x v) := by
    have hd01 : Disjoint E0 E1 := disjoint_filter.mpr fun _ _ h0 h1 ↦ by omega
    have hd012 : Disjoint (E0 ∪ E1) E2 := disjoint_left.mpr fun e h01 h2 ↦ by
      rcases mem_union.mp h01 with h0 | h1 <;>
        (have := (mem_filter.mp ‹_›).2; have := (mem_filter.mp h2).2; omega)
    have hun : (E0 ∪ E1) ∪ E2 = H.edges := by
      ext e; simp only [E0, E1, E2, mem_union, mem_filter, ← and_or_left]
      exact ⟨And.left, fun he ↦ ⟨he, by omega⟩⟩
    rw [← sum_union hd01, ← sum_union hd012, hun]
  have hE0_bound : ∑ e ∈ E0, (∏ v ∈ e, x v) ≤ (M.choose r : ℝ) := by
    have hE0_sub : E0 ⊆ X.powersetCard r := fun e he ↦ by
      rcases mem_filter.mp he with ⟨heH, h0⟩; rw [card_eq_zero] at h0
      refine mem_powersetCard.mpr ⟨fun v hve ↦ ?_, H.edge_card e heH⟩; by_contra hvX
      exact notMem_empty v (h0 ▸ mem_inter.mpr ⟨hve, mem_sdiff.mpr ⟨mem_univ v, hvX⟩⟩)
    refine (sum_le_sum fun e (_ : e ∈ E0) ↦ hprod_le1 e).trans ?_
    rw [sum_const, nsmul_eq_mul, mul_one, ← hcardX, ← card_powersetCard]
    exact_mod_cast card_le_card hE0_sub
  obtain ⟨φ, hφ_mem, hφ_load⟩ := exists_bounded_orientation hr hrk hfree
  let E2' : Finset H.edges := univ.filter fun e : H.edges ↦ e.1 ∈ E2
  have hE2_sum_eq : ∑ e ∈ E2, (∏ v ∈ e, x v) = ∑ e ∈ E2', (∏ v ∈ e.1, x v) :=
    sum_bij (fun e he ↦ ⟨e, (mem_filter.mp he).1⟩) (fun _ he ↦ mem_filter.mpr ⟨mem_univ _, he⟩)
      (fun _ _ _ _ h ↦ Subtype.mk.inj h)
      (fun e he ↦ ⟨e.1, (mem_filter.mp he).2, Subtype.ext rfl⟩) (fun _ _ ↦ rfl)
  let E2X := E2'.filter fun e ↦ φ e ∈ X; let E2Y := E2'.filter fun e ↦ φ e ∈ Y
  have hE2_split : ∑ e ∈ E2', (∏ v ∈ e.1, x v) =
      (∑ e ∈ E2X, ∏ v ∈ e.1, x v) + (∑ e ∈ E2Y, ∏ v ∈ e.1, x v) := by
    have hd : Disjoint E2X E2Y := disjoint_filter.mpr fun _ _ hX hY ↦ (mem_sdiff.mp hY).2 hX
    have hun : E2X ∪ E2Y = E2' := by
      ext e; simp only [E2X, E2Y, mem_union, mem_filter, Y, mem_sdiff, mem_univ, true_and]
      exact ⟨fun h ↦ h.elim And.left And.left, fun he ↦ (em (φ e ∈ X)).imp (⟨he, ·⟩) (⟨he, ·⟩)⟩
    rw [← sum_union hd, hun]
  have hE2X_bound : ∑ e ∈ E2X, (∏ v ∈ e.1, x v) ≤ (κ : ℝ) * (M : ℝ) := by
    have hbi : E2X = X.biUnion fun v ↦ E2'.filter fun e ↦ φ e = v := by
      ext e; simp only [E2X, mem_biUnion, mem_filter]
      exact ⟨fun ⟨he, hv⟩ ↦ ⟨φ e, hv, he, rfl⟩, fun ⟨_, hv, he, rfl⟩ ↦ ⟨he, hv⟩⟩
    have hcard_E2X : #E2X ≤ M * κ := by
      rw [hbi]; refine card_biUnion_le.trans ((sum_le_sum fun v _ ↦ (card_le_card fun e he ↦
        mem_filter.mpr ⟨mem_univ _, (mem_filter.mp he).2⟩).trans (hφ_load v)).trans_eq ?_)
      rw [sum_const, hcardX, smul_eq_mul]
    refine (sum_le_sum fun e (_ : e ∈ E2X) ↦ hprod_le1 e.1).trans ?_
    rw [sum_const, nsmul_eq_mul, mul_one]
    exact (Nat.cast_le.mpr hcard_E2X).trans_eq (by push_cast; ring)
  have htail_coord : ∀ z ∈ Y, x z ≤ (M : ℝ) ^ (-(1 : ℝ) / (r : ℝ)) := fun z hzY ↦ by
    have hzM : M ≤ z.val := by simpa [hY_eq] using hzY
    have hle_sum : (M : ℝ) * x z ^ r ≤ 1 := by
      calc (M : ℝ) * x z ^ r = ∑ _ ∈ X, x z ^ r := by rw [sum_const, hcardX, nsmul_eq_mul]
        _ ≤ ∑ i ∈ X, x i ^ r := sum_le_sum fun i hi ↦ pow_le_pow_left₀ (hx_nn z)
            (hanti (Fin.mk_le_mk.mpr ((mem_coreFin_iff.mp hi).le.trans hzM))) r
        _ ≤ 1 := (sum_le_univ_sum_of_nonneg fun i ↦ pow_nonneg (hx_nn i) r).trans_eq hx.2
    have hpow_le : x z ^ r ≤ (M : ℝ)⁻¹ := by
      rw [inv_eq_one_div, le_div_iff₀' hM_pos]; exact hle_sum
    calc x z = (x z ^ r) ^ ((1 : ℝ) / (r : ℝ)) := by
          rw [← Real.rpow_natCast (x z) r, ← Real.rpow_mul (hx_nn z),
            mul_one_div_cancel hr_pos.ne', Real.rpow_one]
      _ ≤ ((M : ℝ)⁻¹) ^ ((1 : ℝ) / (r : ℝ)) :=
          Real.rpow_le_rpow (pow_nonneg (hx_nn z) r) hpow_le (by positivity)
      _ = (M : ℝ) ^ (-(1 : ℝ) / (r : ℝ)) := by
          rw [Real.inv_rpow hM_pos.le, ← Real.rpow_neg hM_pos.le, neg_div]
  have hE2Y_bound : ∑ e ∈ E2Y, (∏ v ∈ e.1, x v) ≤
      (κ : ℝ) * (M : ℝ) ^ (-(1 : ℝ) / (r : ℝ)) * (n : ℝ) ^ ((q : ℝ) / (r : ℝ)) := by
    have heach_e : ∀ e ∈ E2Y, ∏ v ∈ e.1, x v ≤
        (M : ℝ) ^ (-(1 : ℝ) / (r : ℝ)) * x (φ e) := fun e he ↦ by
      rcases mem_filter.mp he with ⟨he2', hyY⟩
      have h2le : 2 ≤ #(e.1 ∩ Y) := (mem_filter.mp (mem_filter.mp he2').2).2
      have hy_in : φ e ∈ e.1 ∩ Y := mem_inter.mpr ⟨hφ_mem e, hyY⟩
      obtain ⟨z, hz_er⟩ := card_pos.mp (by rw [card_erase_of_mem hy_in]; omega : 0 < _)
      rcases mem_erase.mp hz_er with ⟨hzy, hz_in⟩; rcases mem_inter.mp hz_in with ⟨hze, hzY⟩
      rw [← prod_erase_mul e.1 x (hφ_mem e),
        ← prod_erase_mul (e.1.erase (φ e)) x (mem_erase.mpr ⟨hzy, hze⟩)]
      exact (mul_le_mul_of_nonneg_right
        (mul_le_mul (hprod_le1 _) (htail_coord z hzY) (hx_nn z) zero_le_one)
        (hx_nn (φ e))).trans_eq (by ring)
    have hdisjY : (Y : Set (Fin n)).PairwiseDisjoint (fun y ↦ E2'.filter fun e ↦ φ e = y) :=
      fun _ _ _ _ hne ↦ disjoint_left.mpr fun _ h1 h2 ↦
        hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
    have hbiY : E2Y = Y.biUnion fun y ↦ E2'.filter fun e ↦ φ e = y := by
      ext e; simp only [E2Y, mem_biUnion, mem_filter]
      exact ⟨fun ⟨he, hy⟩ ↦ ⟨φ e, hy, he, rfl⟩, fun ⟨_, hy, he, rfl⟩ ↦ ⟨he, hy⟩⟩
    calc ∑ e ∈ E2Y, (∏ v ∈ e.1, x v)
        ≤ ∑ e ∈ E2Y, (M : ℝ) ^ (-(1 : ℝ) / (r : ℝ)) * x (φ e) := sum_le_sum heach_e
      _ = ∑ y ∈ Y, ∑ e ∈ E2'.filter (fun e ↦ φ e = y),
            (M : ℝ) ^ (-(1 : ℝ) / (r : ℝ)) * x (φ e) := by rw [hbiY, sum_biUnion hdisjY]
      _ ≤ ∑ y ∈ Y, (κ : ℝ) * ((M : ℝ) ^ (-(1 : ℝ) / (r : ℝ)) * x y) := sum_le_sum fun y _ ↦ by
          rw [sum_congr rfl fun e he ↦ by rw [(mem_filter.mp he).2], sum_const, nsmul_eq_mul]
          refine mul_le_mul_of_nonneg_right ?_
            (mul_nonneg (Real.rpow_nonneg hM_pos.le _) (hx_nn y))
          exact_mod_cast (card_le_card fun e he ↦
            mem_filter.mpr ⟨mem_univ _, (mem_filter.mp he).2⟩).trans (hφ_load y)
      _ = (κ : ℝ) * (M : ℝ) ^ (-(1 : ℝ) / (r : ℝ)) * ∑ y ∈ Y, x y := by
          rw [← mul_sum, ← mul_sum, ← mul_assoc]
      _ ≤ (κ : ℝ) * (M : ℝ) ^ (-(1 : ℝ) / (r : ℝ)) * (n : ℝ) ^ ((q : ℝ) / (r : ℝ)) :=
          mul_le_mul_of_nonneg_left hsum_Y_le (by positivity)
  have hE1_eq : ∑ e ∈ E1, (∏ v ∈ e, x v) =
      ∑ y ∈ Y, x y * ∑ F ∈ (restrictedLink H X y).edges, ∏ v ∈ F, x v := by
    simp_rw [mul_sum]; rw [sum_sigma']; symm
    refine sum_bij (fun (p : Σ _ : Fin n, Finset (Fin n)) _ ↦ insert p.1 p.2) ?_ ?_ ?_ ?_
    · rintro ⟨y, F⟩ hp; rcases mem_sigma.mp hp with ⟨hyY, hF⟩
      rcases (mem_restrictedLink_edges_iff_of_notMem (mem_sdiff.mp hyY).2).mp hF with ⟨hFX, heH⟩
      have hinter := insert_inter_sdiff_univ_eq_singleton (mem_sdiff.mp hyY).2
        (mem_powersetCard.mp hFX).1
      exact mem_filter.mpr ⟨heH, by rw [show Y = univ \ X from rfl, hinter, card_singleton]⟩
    · rintro ⟨y₁, F₁⟩ hp₁ ⟨y₂, F₂⟩ hp₂ hEq
      rcases mem_sigma.mp hp₁ with ⟨hy₁Y, hF₁⟩; rcases mem_sigma.mp hp₂ with ⟨hy₂Y, hF₂⟩
      have hy₁X := (mem_sdiff.mp hy₁Y).2; have hy₂X := (mem_sdiff.mp hy₂Y).2
      have hFX₁ :=
        (mem_powersetCard.mp ((mem_restrictedLink_edges_iff_of_notMem hy₁X).mp hF₁).1).1
      have hFX₂ :=
        (mem_powersetCard.mp ((mem_restrictedLink_edges_iff_of_notMem hy₂X).mp hF₂).1).1
      have hs : ({y₁} : Finset (Fin n)) = {y₂} := by
        rw [← insert_inter_sdiff_univ_eq_singleton hy₁X hFX₁,
          ← insert_inter_sdiff_univ_eq_singleton hy₂X hFX₂, hEq]
      have hy_eq : y₁ = y₂ := mem_singleton.mp (hs ▸ mem_singleton_self y₁); subst hy_eq
      have her := congrArg (fun A : Finset (Fin n) ↦ A.erase y₁) hEq
      rw [erase_insert (fun h ↦ hy₁X (hFX₁ h)), erase_insert (fun h ↦ hy₁X (hFX₂ h))] at her
      subst her; rfl
    · intro e he; rcases mem_filter.mp he with ⟨heH, h1⟩; obtain ⟨y, hy_eq⟩ := card_eq_one.mp h1
      rcases mem_inter.mp (hy_eq ▸ mem_singleton_self y) with ⟨hye, hyY⟩
      have hyX : y ∉ X := (mem_sdiff.mp hyY).2
      have her_sub : e.erase y ⊆ X := fun z hz ↦ by
        rcases mem_erase.mp hz with ⟨hzy, hze⟩; by_contra hzX
        exact hzy (mem_singleton.mp
          (hy_eq ▸ mem_inter.mpr ⟨hze, mem_sdiff.mpr ⟨mem_univ z, hzX⟩⟩))
      refine ⟨⟨y, e.erase y⟩, mem_sigma.mpr ⟨hyY, (mem_restrictedLink_edges_iff_of_notMem hyX).mpr
        ⟨mem_powersetCard.mpr ⟨her_sub, by rw [card_erase_of_mem hye, H.edge_card e heH]⟩,
          (insert_erase hye).symm ▸ heH⟩⟩, insert_erase hye⟩
    · rintro ⟨y, F⟩ hp; rcases mem_sigma.mp hp with ⟨hyY, hF⟩
      have hyX := (mem_sdiff.mp hyY).2
      have hFX := (mem_powersetCard.mp ((mem_restrictedLink_edges_iff_of_notMem hyX).mp hF).1).1
      exact (prod_insert fun h ↦ hyX (hFX h)).symm
  let Ylarge := Y.filter fun y ↦ s + 1 ≤ #(edgeSupport (restrictedLink H X y))
  let Ysmall := Y.filter fun y ↦ #(edgeSupport (restrictedLink H X y)) ≤ s
  have hY_split : ∑ y ∈ Y, x y * (∑ F ∈ (restrictedLink H X y).edges, ∏ v ∈ F, x v) =
      (∑ y ∈ Ylarge, x y * ∑ F ∈ (restrictedLink H X y).edges, ∏ v ∈ F, x v) +
        (∑ y ∈ Ysmall, x y * ∑ F ∈ (restrictedLink H X y).edges, ∏ v ∈ F, x v) := by
    have hd : Disjoint Ylarge Ysmall := disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
    have hun : Ylarge ∪ Ysmall = Y := by
      ext y; simp only [Ylarge, Ysmall, mem_union, mem_filter, ← and_or_left]
      exact ⟨And.left, fun hy ↦ ⟨hy, by omega⟩⟩
    rw [← sum_union hd, hun]
  have hYlarge_bound : ∑ y ∈ Ylarge, x y * (∑ F ∈ (restrictedLink H X y).edges, ∏ v ∈ F, x v) ≤
      (M : ℝ) * (2 : ℝ) ^ (M.choose q) * (M.choose q : ℝ) := by
    let Fam := ((X.powersetCard q).powerset).filter fun A ↦ s + 1 ≤ #(A.biUnion id)
    have hYl_sub : Ylarge ⊆ Fam.biUnion fun A ↦
        Y.filter fun y ↦ (restrictedLink H X y).edges = A := fun y hy ↦ by
      rcases mem_filter.mp hy with ⟨hyY, hsupp⟩
      have hsubA : (restrictedLink H X y).edges ⊆ X.powersetCard q := fun F hF ↦
        ((mem_restrictedLink_edges_iff_of_notMem (mem_sdiff.mp hyY).2).mp hF).1
      exact mem_biUnion.mpr ⟨(restrictedLink H X y).edges,
        mem_filter.mpr ⟨mem_powerset.mpr hsubA, by simpa [edgeSupport_def] using hsupp⟩,
        mem_filter.mpr ⟨hyY, rfl⟩⟩
    have hcard_Yl : #Ylarge ≤ 2 ^ (M.choose q) * M := by
      refine (card_le_card hYl_sub).trans (card_biUnion_le.trans ?_)
      have heachA : ∀ A ∈ Fam, #(Y.filter fun y ↦ (restrictedLink H X y).edges = A) ≤ M := by
        intro A hA; rcases mem_filter.mp hA with ⟨hApow, hAsupp⟩
        let LA : UniformHypergraph q (Fin n) :=
          ⟨A, fun F hF ↦ (mem_powersetCard.mp (mem_powerset.mp hApow hF)).2⟩
        have hLAX : ∀ F ∈ LA.edges, F ⊆ X := fun F hF ↦
          (mem_powersetCard.mp (mem_powerset.mp hApow hF)).1
        refine (card_filter_restrictedLink_eq_lt hr hqs hk_par hfree X LA hLAX
          (by simpa [LA, edgeSupport_def] using hAsupp)).le.trans (hcardX ▸ card_le_card ?_)
        intro v hv; rcases mem_edgeSupport_iff.mp hv with ⟨F, hF, hvF⟩; exact hLAX F hF hvF
      exact (sum_le_sum heachA).trans ((by rw [sum_const, smul_eq_mul] : _ = #Fam * M).trans_le
        (Nat.mul_le_mul_right M <| (card_le_card (filter_subset _ _)).trans_eq
          (by rw [card_powerset, card_powersetCard, hcardX])))
    have heach_y : ∀ y ∈ Ylarge, x y * (∑ F ∈ (restrictedLink H X y).edges, ∏ v ∈ F, x v) ≤
        (M.choose q : ℝ) := fun y hy ↦ by
      have hsubA : (restrictedLink H X y).edges ⊆ X.powersetCard q := fun F hF ↦
        ((mem_restrictedLink_edges_iff_of_notMem (mem_sdiff.mp (mem_filter.mp hy).1).2).mp hF).1
      have hsumF : ∑ F ∈ (restrictedLink H X y).edges, ∏ v ∈ F, x v ≤ (M.choose q : ℝ) := by
        refine (sum_le_sum fun F (_ : F ∈ (restrictedLink H X y).edges) ↦ hprod_le1 F).trans ?_
        rw [sum_const, nsmul_eq_mul, mul_one, ← hcardX, ← card_powersetCard]
        exact_mod_cast card_le_card hsubA
      exact (mul_le_mul (hx_le1 y) hsumF (sum_nonneg fun F _ ↦ hprod_nn F) zero_le_one).trans_eq
        (one_mul _)
    refine (by simpa [sum_const, nsmul_eq_mul] using sum_le_sum heach_y :
      _ ≤ (#Ylarge : ℝ) * (M.choose q : ℝ)).trans
      ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard_Yl) (Nat.cast_nonneg _)).trans_eq
        (by push_cast; ring))
  have hYsmall_bound : ∑ y ∈ Ysmall, x y * (∑ F ∈ (restrictedLink H X y).edges, ∏ v ∈ F, x v) ≤
      elemSymm q (coreFin n s) x * ((n : ℝ) ^ ((q : ℝ) / (r : ℝ)) *
        (∑ i ∈ univ.filter (fun i : Fin n ↦ M ≤ i.val), x i ^ r) ^ ((1 : ℝ) / (r : ℝ))) := by
    have helem_nn : 0 ≤ elemSymm q (coreFin n s) x := by
      rw [elemSymm_apply]; exact sum_nonneg fun F _ ↦ hprod_nn F
    have heach_small : ∀ y ∈ Ysmall,
        ∑ F ∈ (restrictedLink H X y).edges, ∏ v ∈ F, x v ≤ elemSymm q (coreFin n s) x := by
      intro y hy; let Sy := edgeSupport (restrictedLink H X y)
      have hSy_le : #Sy ≤ s := (mem_filter.mp hy).2
      let emb : Fin #Sy ↪o Fin n := Sy.orderEmbOfFin rfl
      let g : Fin #Sy ↪ Fin n := ⟨fun j ↦ ⟨j.val, j.isLt.trans_le (hSy_le.trans (hM.trans hn))⟩,
        fun _ _ h ↦ Fin.ext (Fin.mk.inj h)⟩
      let pre : Finset (Fin n) → Finset (Fin #Sy) := fun F ↦ univ.filter fun j ↦ emb j ∈ F
      let Φ : Finset (Fin n) → Finset (Fin n) := fun F ↦ (pre F).map g
      have hpre_map : ∀ F ∈ (restrictedLink H X y).edges, (pre F).map emb.toEmbedding = F := by
        intro F hF; ext v
        simp only [pre, mem_map, mem_filter, mem_univ, true_and, RelEmbedding.coe_toEmbedding]
        refine ⟨fun ⟨_, hj, hEq⟩ ↦ hEq ▸ hj, fun hvF ↦ ?_⟩
        have hvSy : v ∈ (Sy : Set (Fin n)) := mem_coe.mpr (mem_edgeSupport_iff.mpr ⟨F, hF, hvF⟩)
        rw [← range_orderEmbOfFin Sy rfl] at hvSy; rcases hvSy with ⟨j, rfl⟩; exact ⟨j, hvF, rfl⟩
      have hΦ_mem : ∀ F ∈ (restrictedLink H X y).edges, Φ F ∈ (coreFin n s).powersetCard q :=
        fun F hF ↦ mem_powersetCard.mpr ⟨fun u hu ↦ by
          rcases mem_map.mp hu with ⟨j, _, rfl⟩
          exact mem_coreFin_iff.mpr (j.isLt.trans_le hSy_le),
          by rw [card_map, ← card_map emb.toEmbedding, hpre_map F hF];
             exact (restrictedLink H X y).edge_card F hF⟩
      have hΦ_inj : Set.InjOn Φ (((restrictedLink H X y).edges) : Set (Finset (Fin n))) :=
        fun F₁ hF₁ F₂ hF₂ hEq ↦ by
          rw [← hpre_map F₁ hF₁, ← hpre_map F₂ hF₂, Finset.map_injective g hEq]
      have hΦ_prod : ∀ F ∈ (restrictedLink H X y).edges, ∏ v ∈ F, x v ≤ ∏ u ∈ Φ F, x u :=
        fun F hF ↦ by
          conv_lhs => rw [← hpre_map F hF]
          rw [prod_map, prod_map]; exact prod_le_prod₀ (fun j _ ↦ hx_nn (emb j)) fun j _ ↦
            hanti (Fin.mk_le_mk.mpr (val_le_of_strictMono emb.strictMono j))
      rw [elemSymm_apply]; exact (sum_le_sum hΦ_prod).trans ((sum_image hΦ_inj).symm.trans_le
        (sum_le_sum_of_subset_of_nonneg
          (fun G hG ↦ by rcases mem_image.mp hG with ⟨F, hF, rfl⟩; exact hΦ_mem F hF)
          fun G _ _ ↦ hprod_nn G))
    calc ∑ y ∈ Ysmall, x y * (∑ F ∈ (restrictedLink H X y).edges, ∏ v ∈ F, x v)
        ≤ ∑ y ∈ Ysmall, x y * elemSymm q (coreFin n s) x :=
          sum_le_sum fun y hy ↦ mul_le_mul_of_nonneg_left (heach_small y hy) (hx_nn y)
      _ = elemSymm q (coreFin n s) x * ∑ y ∈ Ysmall, x y := by rw [← sum_mul, mul_comm]
      _ ≤ elemSymm q (coreFin n s) x * ∑ y ∈ Y, x y := mul_le_mul_of_nonneg_left
          (sum_le_sum_of_subset_of_nonneg (filter_subset _ Y) fun y _ _ ↦ hx_nn y) helem_nn
      _ ≤ elemSymm q (coreFin n s) x * ((n : ℝ) ^ ((q : ℝ) / (r : ℝ)) *
            (∑ i ∈ univ.filter (fun i : Fin n ↦ M ≤ i.val), x i ^ r) ^ ((1 : ℝ) / (r : ℝ))) :=
          mul_le_mul_of_nonneg_left hsum_Y_rpow helem_nn
  rw [polyEval_apply, hsplit_edges, hE1_eq, hY_split, hE2_sum_eq, hE2_split]
  have htot := add_le_add (add_le_add hE0_bound (add_le_add hYlarge_bound hYsmall_bound))
    (add_le_add hE2X_bound hE2Y_bound)
  exact (mul_le_mul_of_nonneg_left htot hr_pos.le).trans_eq (by ring)

end RayleighCutoff

/-! ### Leading asymptotics of $\mathrm{spex}_r(n, k)$ -/

section AsymptoticMain

/-- **Leading asymptotics of $\mathrm{spex}_r(n, k)$**: for fixed `3 ≤ r` and `2 * r + 1 ≤ k`,
`spex r n k / n ^ ((r - 1) / r)` converges to `asympConst r ((k - 1) / 2)` as `n → ∞`. -/
theorem tendsto_spex_div_rpow {r k : ℕ} (hr : 3 ≤ r) (hk : 2 * r + 1 ≤ k) :
    Filter.Tendsto (fun n : ℕ ↦ spex r n k / (n : ℝ) ^ (((r - 1 : ℕ) : ℝ) / (r : ℝ)))
      Filter.atTop (nhds (asympConst r ((k - 1) / 2))) := by
  set s : ℕ := (k - 1) / 2; set q : ℕ := r - 1; set κ : ℕ := (k - 1).choose r
  set p : ℝ := (q : ℝ) / (r : ℝ); have hqs : q ≤ s := by omega
  have hk_par : k = 2 * s + 1 ∨ k = 2 * s + 2 := by omega
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
  have hp_pos : 0 < p := div_pos hq_pos hr_pos
  rw [tendsto_order]; constructor
  · intro a ha; let ε : ℝ := (asympConst r s - a) / 2
    obtain ⟨N, hN⟩ := spex_ge_asymp (by omega : 2 ≤ r) hqs hk_par
      (show 0 < ε by dsimp [ε]; linarith)
    refine Filter.eventually_atTop.mpr ⟨max N 1, fun n hn ↦ ?_⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    exact (show a < asympConst r s - ε by dsimp [ε]; linarith).trans_le
      ((le_div_iff₀ (Real.rpow_pos_of_pos hn_pos p)).mpr (hN n (le_of_max_le_left hn)))
  · intro b hb; let ε : ℝ := b - asympConst r s; have hε : 0 < ε := sub_pos.mpr hb
    have hM_tend : Filter.Tendsto
        (fun M : ℕ ↦ (r : ℝ) * (κ : ℝ) * (M : ℝ) ^ (-(1 : ℝ) / (r : ℝ)))
        Filter.atTop (nhds 0) := by
      simp_rw [neg_div (r : ℝ) (1 : ℝ)]; simpa [mul_zero] using tendsto_const_nhds.mul
        ((tendsto_rpow_neg_atTop (by positivity : (0 : ℝ) < (1 : ℝ) / (r : ℝ))).comp
          tendsto_natCast_atTop_atTop)
    obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.mp
      ((tendsto_order.mp hM_tend).2 (ε / 2) (half_pos hε))
    let M : ℕ := max M₀ s; have hMs : s ≤ M := le_max_right M₀ s
    have hM_small := hM₀ M (le_max_left M₀ s)
    let CM : ℝ := (r : ℝ) * ((M.choose r : ℝ) + (κ : ℝ) * (M : ℝ) +
      (M : ℝ) * (2 : ℝ) ^ (M.choose q) * (M.choose q : ℝ))
    have hn_tend : Filter.Tendsto (fun n : ℕ ↦ CM * (n : ℝ) ^ (-p)) Filter.atTop (nhds 0) := by
      simpa [mul_zero] using tendsto_const_nhds.mul
        ((tendsto_rpow_neg_atTop hp_pos).comp tendsto_natCast_atTop_atTop)
    obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp
      ((tendsto_order.mp hn_tend).2 (ε / 2) (half_pos hε))
    refine Filter.eventually_atTop.mpr ⟨max N₁ M, fun n hn ↦ ?_⟩
    have hnM : M ≤ n := le_of_max_le_right hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hnp_pos : 0 < (n : ℝ) ^ p := Real.rpow_pos_of_pos hn_pos p
    have hCM_small : CM / (n : ℝ) ^ p < ε / 2 := by
      have h1 := hN₁ n (le_of_max_le_left hn)
      rwa [Real.rpow_neg hn_pos.le, ← div_eq_mul_inv] at h1
    obtain ⟨⟨H₀, hfree₀, hspex₀⟩, _⟩ := isGreatest_spex r n k
    obtain ⟨H, φ, x, hx_sph, hx_anti, hx_eval, _⟩ :=
      exists_iso_antitone_perronVector (by omega : 2 ≤ r) (by omega) H₀
    have hfree : IsBergeLongCycleFree k H := (isBergeLongCycleFree_iso_iff φ).mp hfree₀
    have hspex_eq : spex r n k = polyEval H x := by
      rw [hspex₀, adjSpectralRadius_iso_eq (by omega) φ, hx_eval]
    have hray := rayleigh_fixed_cutoff_bound hr hk hMs hnM hfree hx_sph hx_anti
    let T : ℝ := ∑ i ∈ coreFin n s, x i ^ r
    let R : ℝ := ∑ i ∈ univ.filter (fun i : Fin n ↦ M ≤ i.val), x i ^ r
    have hT_nn : 0 ≤ T := sum_nonneg fun i _ ↦ pow_nonneg (hx_sph.1 i) r
    have hR_nn : 0 ≤ R := sum_nonneg fun i _ ↦ pow_nonneg (hx_sph.1 i) r
    have hTR_le1 : T + R ≤ 1 := by
      rw [← sum_union (disjoint_left.mpr fun i hi1 hi2 ↦ by
        have := mem_coreFin_iff.mp hi1; have := (mem_filter.mp hi2).2; omega)]
      exact (sum_le_univ_sum_of_nonneg fun i ↦ pow_nonneg (hx_sph.1 i) r).trans_eq hx_sph.2
    have hcardS : #(coreFin n s) = s := card_coreFin (hMs.trans hnM)
    have helem_le : elemSymm q (coreFin n s) x ≤ (s.choose q : ℝ) * (T / (s : ℝ)) ^ p := by
      have h := elemSymm_le_choose_mul_rpow (by omega : 2 ≤ r)
        (by rw [hcardS]; exact hqs) x (fun i _ ↦ hx_sph.1 i)
      rwa [hcardS] at h
    have hRrpow_le : R ^ ((1 : ℝ) / (r : ℝ)) ≤ (1 - T) ^ ((1 : ℝ) / (r : ℝ)) :=
      Real.rpow_le_rpow hR_nn (by linarith) (by positivity)
    have hopt := rpow_core_tail_le (by omega : 2 ≤ r) hT_nn (by linarith : T ≤ 1)
    have hmain_term : (r : ℝ) * elemSymm q (coreFin n s) x * R ^ ((1 : ℝ) / (r : ℝ)) ≤
        asympConst r s := by
      have helem_nn : 0 ≤ elemSymm q (coreFin n s) x := by
        rw [elemSymm_apply]; exact sum_nonneg fun F _ ↦ prod_nonneg fun v _ ↦ hx_sph.1 v
      calc (r : ℝ) * elemSymm q (coreFin n s) x * R ^ ((1 : ℝ) / (r : ℝ))
          ≤ (r : ℝ) * ((s.choose q : ℝ) * (T / (s : ℝ)) ^ p) *
              (1 - T) ^ ((1 : ℝ) / (r : ℝ)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left helem_le hr_pos.le)
              hRrpow_le (by positivity) (by positivity)
        _ = (r : ℝ) * (s.choose q : ℝ) / ((s : ℝ) ^ p) *
              (T ^ p * (1 - T) ^ ((1 : ℝ) / (r : ℝ))) := by
            rw [Real.div_rpow hT_nn hs_pos.le]; ring
        _ ≤ (r : ℝ) * (s.choose q : ℝ) / ((s : ℝ) ^ p) * (1 * (((q : ℝ) ^ p) / (r : ℝ))) :=
            mul_le_mul_of_nonneg_left hopt (by positivity)
        _ = asympConst r s := by
            rw [asympConst_apply]
            change (r : ℝ) * (s.choose q : ℝ) / ((s : ℝ) ^ p) * (1 * (((q : ℝ) ^ p) / (r : ℝ))) =
              (s.choose q : ℝ) * ((q : ℝ) / (s : ℝ)) ^ p
            rw [Real.div_rpow hq_pos.le hs_pos.le]
            have := hr_pos.ne'; have := (Real.rpow_pos_of_pos hs_pos p).ne'; field_simp
    have hterm1 : (r : ℝ) * elemSymm q (coreFin n s) x *
        ((n : ℝ) ^ p * R ^ ((1 : ℝ) / (r : ℝ))) ≤ asympConst r s * (n : ℝ) ^ p :=
      (by ring : _ = ((r : ℝ) * elemSymm q (coreFin n s) x * R ^ ((1 : ℝ) / (r : ℝ))) *
        (n : ℝ) ^ p).trans_le (mul_le_mul_of_nonneg_right hmain_term hnp_pos.le)
    have hdiv_le : spex r n k / (n : ℝ) ^ p ≤
        asympConst r s + (r : ℝ) * (κ : ℝ) * (M : ℝ) ^ (-(1 : ℝ) / (r : ℝ)) +
          CM / (n : ℝ) ^ p := by
      rw [div_le_iff₀ hnp_pos, hspex_eq]
      have hmul_eq : (asympConst r s + (r : ℝ) * (κ : ℝ) * (M : ℝ) ^ (-(1 : ℝ) / (r : ℝ)) +
          CM / (n : ℝ) ^ p) * (n : ℝ) ^ p = asympConst r s * (n : ℝ) ^ p +
          (r : ℝ) * (κ : ℝ) * (M : ℝ) ^ (-(1 : ℝ) / (r : ℝ)) * (n : ℝ) ^ p + CM := by
        have := hnp_pos.ne'; field_simp
      rw [hmul_eq]; exact hray.trans (by linarith [hterm1])
    linarith [hdiv_le, hM_small, hCM_small]

/-- Little-$o$ form of the asymptotic theorem: for fixed `3 ≤ r` and `2 * r + 1 ≤ k`,
`spex r n k - asympConst r ((k - 1) / 2) * n ^ ((r - 1) / r) = o(n ^ ((r - 1) / r))` as
`n → ∞`. -/
theorem spex_sub_asympConst_isLittleO {r k : ℕ} (hr : 3 ≤ r) (hk : 2 * r + 1 ≤ k) :
    (fun n : ℕ ↦ spex r n k -
        asympConst r ((k - 1) / 2) * (n : ℝ) ^ (((r - 1 : ℕ) : ℝ) / (r : ℝ))) =o[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (((r - 1 : ℕ) : ℝ) / (r : ℝ))) := by
  set p : ℝ := ((r - 1 : ℕ) : ℝ) / (r : ℝ); set c : ℝ := asympConst r ((k - 1) / 2)
  rw [Asymptotics.isLittleO_iff_tendsto']
  · have hsub := (tendsto_spex_div_rpow hr hk).sub (tendsto_const_nhds (x := c))
    rw [sub_self] at hsub; refine hsub.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    rw [sub_div, mul_div_cancel_right₀ c (Real.rpow_pos_of_pos hn_pos p).ne']
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn h0
    exact absurd h0 (Real.rpow_pos_of_pos (by exact_mod_cast hn : (0 : ℝ) < (n : ℝ)) p).ne'

end AsymptoticMain

end Papers.arxiv_2609_25030
