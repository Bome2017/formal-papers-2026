module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amos Lapidoth, Baohua Ni, Ligong Wang, "The
   Equivalence of Causal and Noncausal State Information on Bipartite Networks With
   State-Cognizant Receivers", arXiv:2604.25504 (v1), https://arxiv.org/abs/2604.25504. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Typicality
public import Papers.arxiv_2604_25504.Capacity

/-!
# Channel Marginalization and Cyclic-Shift Message-Cardinality Reduction

Formalizes subsequence marginalization for conditionally memoryless bipartite networks
(`map_subsequence_memorylessChannelLaw`) and cyclic-shift message-cardinality reduction for both
causal and noncausal codes (`exists_noncausalCodeFor_le_of_le`, `exists_causalCodeFor_le_of_le`,
`IsAchievableNoncausalRate.mono`, `IsAchievableCausalRate.mono`, and
`isAchievableNoncausalRate_of_mem_interior_noncausalCapacityRegion`) from Sections 2–3 of Lapidoth,
Ni, and Wang (`arXiv:2604.25504v1`).

## Main declarations

- `Papers.arxiv_2604_25504.map_subsequence_memorylessChannelLaw`.
- `Papers.arxiv_2604_25504.exists_noncausalCodeFor_le_of_le`,
  `Papers.arxiv_2604_25504.exists_causalCodeFor_le_of_le`,
  `Papers.arxiv_2604_25504.IsAchievableNoncausalRate.mono`,
  `Papers.arxiv_2604_25504.IsAchievableCausalRate.mono`,
  `Papers.arxiv_2604_25504.isAchievableNoncausalRate_of_mem_interior_noncausalCapacityRegion`.

## Source correspondence

In `arxiv.tex` (`arXiv:2604.25504v1`):
- Section 2, Equation (2) and Section 3 (lines 624–625):
  `map_subsequence_memorylessChannelLaw`.
- Section 3, lines 402–412: `exists_noncausalCodeFor_le_of_le`, `exists_causalCodeFor_le_of_le`,
  `IsAchievableNoncausalRate.mono`, `IsAchievableCausalRate.mono`,
  `isAchievableNoncausalRate_of_mem_interior_noncausalCapacityRegion`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Topology
open scoped BigOperators ENNReal

namespace Papers.arxiv_2604_25504

/-! ### Subsequence marginalization of memoryless network laws -/

/-- Marginalizing `memorylessChannelLaw W nBar xBarSeq sBarSeq` along an injective subsequence
`e : Fin n → Fin nBar` where `xBarSeq a (e i) = xSeq a i` and `sBarSeq (e i) = sSeq i` yields
`memorylessChannelLaw W n xSeq sSeq`. -/
theorem map_subsequence_memorylessChannelLaw {k l : ℕ} {S : Type*}
    {X : Fin k → Type*} {Y : Fin l → Type*}
    (W : S → InformationTheory.DiscreteChannel (∀ a : Fin k, X a) (∀ b : Fin l, Y b))
    {n nBar : ℕ} {e : Fin n → Fin nBar} (he : Function.Injective e)
    (xSeq : ∀ a : Fin k, Fin n → X a) (sSeq : Fin n → S)
    (xBarSeq : ∀ a : Fin k, Fin nBar → X a) (sBarSeq : Fin nBar → S)
    (hx : ∀ (a : Fin k) (i : Fin n), xBarSeq a (e i) = xSeq a i)
    (hs : ∀ i : Fin n, sBarSeq (e i) = sSeq i) :
    (memorylessChannelLaw W nBar xBarSeq sBarSeq).map (fun yBar b i ↦ yBar b (e i)) =
      memorylessChannelLaw W n xSeq sSeq := by
  rw [memorylessChannelLaw_def, PMF.map_comp]
  have hcomp : ((fun (yBar : ∀ b : Fin l, Fin nBar → Y b) b i ↦ yBar b (e i)) ∘
      (fun (y : Fin nBar → ∀ b : Fin l, Y b) b i ↦ y i b)) =
      (fun (y : Fin n → ∀ b : Fin l, Y b) b i ↦ y i b) ∘
        (fun (y : Fin nBar → ∀ b : Fin l, Y b) (i : Fin n) ↦ y (e i)) := rfl
  rw [hcomp, ← PMF.map_comp,
    PMF.map_pi_comp_injective (fun t : Fin nBar ↦ W (sBarSeq t) (fun a ↦ xBarSeq a t)) he]
  have hpi : (fun i : Fin n ↦ W (sBarSeq (e i)) (fun a ↦ xBarSeq a (e i))) =
      (fun i : Fin n ↦ W (sSeq i) (fun a ↦ xSeq a i)) := by
    ext i : 1; rw [hs i]; congr 1; ext a; exact hx a i
  rw [hpi, ← memorylessChannelLaw_def]

/-! ### Cyclic-shift message-cardinality reduction and interior achievability -/

private def uncastLE {m m' : ℕ} (hm : 0 < m) (x : Fin m') : Fin m :=
  if hx : x.1 < m then ⟨x.1, hx⟩ else ⟨0, hm⟩

private lemma uncastLE_castLE {m m' : ℕ} (hm : 0 < m) (hle : m ≤ m') (x : Fin m) :
    uncastLE hm (Fin.castLE hle x) = x := by simp [uncastLE, x.2]

private def shiftCausalCodeFor {k l numMsg : ℕ} {S : Type*}
    {X : Fin k → Type*} {Y : Fin l → Type*}
    (net : BipartiteStateNetwork k l numMsg S X Y) (n : ℕ)
    {M M' : Fin numMsg → ℕ} (hM : ∀ σ, 0 < M σ) (hMM' : ∀ σ, M σ ≤ M' σ)
    (C' : CausalCodeFor net n M') (u : MsgTuple M') : CausalCodeFor net n M where
  enc a i m sPref := C'.enc a i (fun σ ↦ Fin.castLE (hMM' σ.1) (m σ) + u σ.1) sPref
  dec b ySeq sSeq σ := uncastLE (hM σ.1) (C'.dec b ySeq sSeq σ - u σ.1)

private def shiftNoncausalCodeFor {k l numMsg : ℕ} {S : Type*}
    {X : Fin k → Type*} {Y : Fin l → Type*}
    (net : BipartiteStateNetwork k l numMsg S X Y) (n : ℕ)
    {M M' : Fin numMsg → ℕ} (hM : ∀ σ, 0 < M σ) (hMM' : ∀ σ, M σ ≤ M' σ)
    (C' : NoncausalCodeFor net n M') (u : MsgTuple M') : NoncausalCodeFor net n M where
  enc a m sSeq := C'.enc a (fun σ ↦ Fin.castLE (hMM' σ.1) (m σ) + u σ.1) sSeq
  dec b ySeq sSeq σ := uncastLE (hM σ.1) (C'.dec b ySeq sSeq σ - u σ.1)

private lemma condErrorProbGivenMsgState_shiftNoncausalCodeFor_le {k l numMsg : ℕ} {S : Type*}
    {X : Fin k → Type*} {Y : Fin l → Type*} [∀ b, Fintype (Y b)]
    (net : BipartiteStateNetwork k l numMsg S X Y) (n : ℕ)
    {M M' : Fin numMsg → ℕ} [∀ σ, NeZero (M' σ)]
    (hM : ∀ σ, 0 < M σ) (hMM' : ∀ σ, M σ ≤ M' σ)
    (C' : NoncausalCodeFor net n M') (u : MsgTuple M') (m : MsgTuple M) (sSeq : Fin n → S) :
    condErrorProbGivenMsgState net n M
      (shiftNoncausalCodeFor net n hM hMM' C' u) m sSeq ≤
      condErrorProbGivenMsgState net n M' C'
        (fun σ ↦ Fin.castLE (hMM' σ) (m σ) + u σ) sSeq := by
  refine Finset.sum_le_sum fun ySeq _ ↦ ?_
  have henc :
      (fun a ↦ (shiftNoncausalCodeFor net n hM hMM' C' u).enc a
        (projEncoderView net.encoderMsgs a m) sSeq) =
      (fun a ↦ C'.enc a
        (projEncoderView net.encoderMsgs a (fun σ ↦ Fin.castLE (hMM' σ) (m σ) + u σ)) sSeq) := rfl
  rw [henc]
  split_ifs with h1 h2
  · exact le_rfl
  · exfalso; apply h2; rcases h1 with ⟨b, σ, hne⟩
    refine ⟨b, σ, fun heq ↦ hne ?_⟩
    dsimp only at heq; dsimp [shiftNoncausalCodeFor]
    rw [heq, add_sub_cancel_right, uncastLE_castLE]
  · positivity
  · exact le_rfl

private lemma exists_shiftNoncausalCodeFor_le {k l numMsg : ℕ} {S : Type*} [Fintype S]
    {X : Fin k → Type*} {Y : Fin l → Type*} [∀ b, Fintype (Y b)]
    (net : BipartiteStateNetwork k l numMsg S X Y) (n : ℕ)
    {M M' : Fin numMsg → ℕ} [∀ σ, NeZero (M σ)] [∀ σ, NeZero (M' σ)]
    (hM : ∀ σ, 0 < M σ) (hMM' : ∀ σ, M σ ≤ M' σ)
    (C' : NoncausalCodeFor net n M') :
    ∃ u : MsgTuple M',
      noncausalErrorProb net n M (shiftNoncausalCodeFor net n hM hMM' C' u) ≤
        noncausalErrorProb net n M' C' := by
  let _ : Nonempty (MsgTuple M) := ⟨fun σ ↦ ⟨0, hM σ⟩⟩
  let _ : Nonempty (MsgTuple M') := ⟨fun σ ↦ ⟨0, lt_of_lt_of_le (hM σ) (hMM' σ)⟩⟩
  have hsum_u : ∀ (m : MsgTuple M) (sSeq : Fin n → S),
      ∑ u : MsgTuple M',
        condErrorProbGivenMsgState net n M' C'
          (fun σ ↦ Fin.castLE (hMM' σ) (m σ) + u σ) sSeq =
      (Fintype.card (MsgTuple M') : ℝ) * noncausalCondErrorProb net n M' C' sSeq := by
    intro m sSeq
    let e : MsgTuple M' ≃ MsgTuple M' := Equiv.addLeft (fun σ ↦ Fin.castLE (hMM' σ) (m σ))
    change (∑ u : MsgTuple M', condErrorProbGivenMsgState net n M' C' (e u) sSeq) =
      (Fintype.card (MsgTuple M') : ℝ) * noncausalCondErrorProb net n M' C' sSeq
    rw [e.sum_comp (fun m' ↦ condErrorProbGivenMsgState net n M' C' m' sSeq),
      noncausalCondErrorProb_def, ← mul_assoc,
      mul_one_div_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), one_mul]
  have hsum_cond : ∀ sSeq : Fin n → S,
      ∑ u : MsgTuple M',
        noncausalCondErrorProb net n M (shiftNoncausalCodeFor net n hM hMM' C' u) sSeq ≤
      ∑ _u : MsgTuple M', noncausalCondErrorProb net n M' C' sSeq := by
    intro sSeq
    have hL :
        (∑ u : MsgTuple M',
          noncausalCondErrorProb net n M (shiftNoncausalCodeFor net n hM hMM' C' u) sSeq) =
        (1 / (Fintype.card (MsgTuple M) : ℝ)) *
          ∑ x : MsgTuple M, ∑ y : MsgTuple M',
            condErrorProbGivenMsgState net n M
              (shiftNoncausalCodeFor net n hM hMM' C' y) x sSeq := by
      simp_rw [noncausalCondErrorProb_def]; rw [← Finset.mul_sum, Finset.sum_comm]
    rw [hL]
    have hle :
        ∑ m : MsgTuple M, ∑ u : MsgTuple M',
          condErrorProbGivenMsgState net n M
            (shiftNoncausalCodeFor net n hM hMM' C' u) m sSeq ≤
        ∑ m : MsgTuple M,
          (Fintype.card (MsgTuple M') : ℝ) * noncausalCondErrorProb net n M' C' sSeq := by
      refine Finset.sum_le_sum fun m _ ↦ ?_
      rw [← hsum_u m sSeq]
      exact Finset.sum_le_sum fun u _ ↦
        condErrorProbGivenMsgState_shiftNoncausalCodeFor_le net n hM hMM' C' u m sSeq
    calc (1 / (Fintype.card (MsgTuple M) : ℝ)) *
          ∑ x : MsgTuple M, ∑ y : MsgTuple M',
            condErrorProbGivenMsgState net n M
              (shiftNoncausalCodeFor net n hM hMM' C' y) x sSeq
      _ ≤ (1 / (Fintype.card (MsgTuple M) : ℝ)) *
            ∑ _m : MsgTuple M,
              (Fintype.card (MsgTuple M') : ℝ) * noncausalCondErrorProb net n M' C' sSeq :=
          mul_le_mul_of_nonneg_left hle (by positivity)
      _ = ∑ _u : MsgTuple M', noncausalCondErrorProb net n M' C' sSeq := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          rw [← mul_assoc, one_div_mul_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), one_mul]
  have hsum_tot :
      ∑ u : MsgTuple M',
        noncausalErrorProb net n M (shiftNoncausalCodeFor net n hM hMM' C' u) ≤
      ∑ _u : MsgTuple M', noncausalErrorProb net n M' C' := by
    simp_rw [noncausalErrorProb_def]
    rw [Finset.sum_comm, Finset.sum_comm (s := (Finset.univ : Finset (MsgTuple M')))]
    refine Finset.sum_le_sum fun sSeq _ ↦ ?_
    simp_rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (hsum_cond sSeq) ENNReal.toReal_nonneg
  obtain ⟨u, -, hu⟩ :=
    Finset.exists_le_of_sum_le (Finset.univ_nonempty (α := MsgTuple M')) hsum_tot
  exact ⟨u, hu⟩

/-- Message-cardinality reduction for noncausal codes: if `0 < M σ ≤ M' σ` for every message
$\sigma$, then any blocklength-`n` noncausal code `C'` for message sizes `M'` restricts to a
blocklength-`n` noncausal code `C` for message sizes `M` with
`noncausalErrorProb net n M C ≤ noncausalErrorProb net n M' C'`. -/
theorem exists_noncausalCodeFor_le_of_le {k l numMsg : ℕ} {S : Type*} [Fintype S]
    {X : Fin k → Type*} {Y : Fin l → Type*} [∀ b, Fintype (Y b)]
    (net : BipartiteStateNetwork k l numMsg S X Y) (n : ℕ)
    {M M' : Fin numMsg → ℕ} [∀ σ, NeZero (M σ)] [∀ σ, NeZero (M' σ)]
    (hMM' : ∀ σ, M σ ≤ M' σ) (C' : NoncausalCodeFor net n M') :
    ∃ C : NoncausalCodeFor net n M,
      noncausalErrorProb net n M C ≤ noncausalErrorProb net n M' C' := by
  have hM : ∀ σ, 0 < M σ := fun σ ↦ NeZero.pos (M σ)
  obtain ⟨u, hu⟩ := exists_shiftNoncausalCodeFor_le net n hM hMM' C'
  exact ⟨shiftNoncausalCodeFor net n hM hMM' C' u, hu⟩

/-- Message-cardinality reduction for causal codes: if `0 < M σ ≤ M' σ` for every message $\sigma$,
then any blocklength-`n` causal code `C'` for message sizes `M'` restricts to a blocklength-`n`
causal code `C` for message sizes `M` with
`causalErrorProb net n M C ≤ causalErrorProb net n M' C'`. -/
theorem exists_causalCodeFor_le_of_le {k l numMsg : ℕ} {S : Type*} [Fintype S]
    {X : Fin k → Type*} {Y : Fin l → Type*} [∀ b, Fintype (Y b)]
    (net : BipartiteStateNetwork k l numMsg S X Y) (n : ℕ)
    {M M' : Fin numMsg → ℕ} [∀ σ, NeZero (M σ)] [∀ σ, NeZero (M' σ)]
    (hMM' : ∀ σ, M σ ≤ M' σ) (C' : CausalCodeFor net n M') :
    ∃ C : CausalCodeFor net n M,
      causalErrorProb net n M C ≤ causalErrorProb net n M' C' := by
  have hM : ∀ σ, 0 < M σ := fun σ ↦ NeZero.pos (M σ)
  obtain ⟨u, hu⟩ := exists_shiftNoncausalCodeFor_le net n hM hMM' C'.toNoncausalCodeFor
  exact ⟨shiftCausalCodeFor net n hM hMM' C' u, hu⟩

/-- Downward closure of noncausally achievable rates: if `R₂` is achievable with noncausal state
information and `0 ≤ R₁ σ ≤ R₂ σ` for all $\sigma$, then `R₁` is noncausally achievable. -/
theorem IsAchievableNoncausalRate.mono {k l numMsg : ℕ} {S : Type*} [Fintype S]
    {X : Fin k → Type*} {Y : Fin l → Type*} [∀ b, Fintype (Y b)]
    {net : BipartiteStateNetwork k l numMsg S X Y} {R₁ R₂ : Fin numMsg → ℝ}
    (hAch : IsAchievableNoncausalRate net R₂)
    (hR0 : ∀ σ, 0 ≤ R₁ σ) (hR : ∀ σ, R₁ σ ≤ R₂ σ) :
    IsAchievableNoncausalRate net R₁ := by
  rcases hAch with ⟨_, C₂, hC₂⟩
  choose C₁ hC₁ using fun n ↦
    exists_noncausalCodeFor_le_of_le net n (rateMsgCard_mono n hR) (C₂ n)
  exact ⟨hR0, C₁, tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hC₂
    (fun n ↦ noncausalErrorProb_nonneg net n _ (C₁ n)) hC₁⟩

/-- Downward closure of causally achievable rates: if `R₂` is achievable with causal state
information and `0 ≤ R₁ σ ≤ R₂ σ` for all $\sigma$, then `R₁` is causally achievable. -/
theorem IsAchievableCausalRate.mono {k l numMsg : ℕ} {S : Type*} [Fintype S]
    {X : Fin k → Type*} {Y : Fin l → Type*} [∀ b, Fintype (Y b)]
    {net : BipartiteStateNetwork k l numMsg S X Y} {R₁ R₂ : Fin numMsg → ℝ}
    (hAch : IsAchievableCausalRate net R₂)
    (hR0 : ∀ σ, 0 ≤ R₁ σ) (hR : ∀ σ, R₁ σ ≤ R₂ σ) :
    IsAchievableCausalRate net R₁ := by
  rcases hAch with ⟨_, C₂, hC₂⟩
  choose C₁ hC₁ using fun n ↦
    exists_causalCodeFor_le_of_le net n (rateMsgCard_mono n hR) (C₂ n)
  exact ⟨hR0, C₁, tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hC₂
    (fun n ↦ causalErrorProb_nonneg net n _ (C₁ n)) hC₁⟩

/-- Every rate vector `R` in the topological interior of the noncausal capacity region
$\mathcal{C}_{\mathrm{nc}}$ is achievable with noncausal state information. -/
theorem isAchievableNoncausalRate_of_mem_interior_noncausalCapacityRegion
    {k l numMsg : ℕ} {S : Type*} [Fintype S]
    {X : Fin k → Type*} {Y : Fin l → Type*} [∀ b, Fintype (Y b)]
    {net : BipartiteStateNetwork k l numMsg S X Y} {R : Fin numMsg → ℝ}
    (hR : R ∈ interior (noncausalCapacityRegion net)) : IsAchievableNoncausalRate net R := by
  have hR0 : ∀ σ, 0 ≤ R σ := noncausalCapacityRegion_subset_nonneg net (interior_subset hR)
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hR; rcases hR with ⟨r, hr, hball⟩
  let R_shift : Fin numMsg → ℝ := fun σ ↦ R σ + r / 2
  have hdist_shift : dist R_shift R < r := by
    have hle : dist R_shift R ≤ r / 2 := by
      rw [dist_pi_le_iff (by positivity)]; intro σ; dsimp [R_shift]
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hr)]
    linarith
  have hmem_clos : R_shift ∈ closure (achievableNoncausalRates net) := hball hdist_shift
  rw [Metric.mem_closure_iff] at hmem_clos
  obtain ⟨R', hR'_ach, hdist'⟩ := hmem_clos (r / 2) (half_pos hr)
  refine hR'_ach.mono hR0 fun σ ↦ ?_
  have hcoord : dist (R_shift σ) (R' σ) < r / 2 := (dist_le_pi_dist R_shift R' σ).trans_lt hdist'
  rw [Real.dist_eq] at hcoord; have hlt := (abs_lt.mp hcoord).2; dsimp [R_shift] at hlt; linarith

end Papers.arxiv_2604_25504
