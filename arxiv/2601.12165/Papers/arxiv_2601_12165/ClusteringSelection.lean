module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Severin Schraven, Simone Warzel,
   "Fractional Quantum Hall States: Infinite Matrix Product Representation and its
   Implications", arXiv:2601.12165 (v1), https://arxiv.org/abs/2601.12165. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_12165.ClusteringOdot

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Truncated Boundary Factorization and Lemma 4.4 (`lm:partitions PsiAB`)

Formalization of Lemma 4.4 (`FQHS_as_MPS_Arxiv.tex`, lines 1777--1854) and its companion
truncation-boundary identities:
- `cylTruncWavefn_eq_cylOdot_of_forall_hasBoundaryAt`: exact `⊙` factorization of any truncated
  cylinder wavefunction across a common renewal boundary `k ≤ N`.
- `truncated_cov_eq_zero_of_long_elem`: exact vanishing of the truncated covariance whenever a long
  elementary block `k` satisfies `A.maxSupp < P_k ≤ B.minSupp` (the repaired one-sided version of
  `eq:longblockfactor`, line 1858).
- `inner_B_and_AB_eq_zero_of_elemBound_le`: exact vanishing when `elemBound q b N ≤ B.minSupp`.
- `lemma44_common_renewals`: particle/momentum neutrality (`Δ_B = 0`, `p_B = 0`, `Δ_A = 0`,
  `p_A = 0`) and identical renewal points in `(k_A, k_B]` whenever `n_λ ≤ m_μ` and `n_μ ≤ m_λ`.
- `inner_eq_zero_of_kA_void_desert`: vanishing of `<A>` and `<A B>` on segments starting at `k_A`
  when `A.maxSupp + q < elemBound q b (k_A + 1)`.

## Formalization Notes

See `ObservableWordBounds.lean` and `README.md#formalization-notes` for the erratum on
two-sided `eq:longblockfactor` (`L1858`), repaired here by `truncated_cov_eq_zero_of_long_elem`.
-/

public noncomputable section

namespace Papers.arxiv_2601_12165

open InnerProductSpace
open scoped ComplexConjugate

section Lemma44SelectionRules

private lemma monomerActiveLen_cast (q : ℕ) {A B : ℕ} (h : A = B) (p : OrdPartition A)
    (s : Segmentation A) (x : ℕ) :
    monomerActiveLen q (p.cast h) (s.cast h) x = monomerActiveLen q p s x := by
  subst h
  have hp : p.cast rfl = p := by ext; rfl
  have hs : s.cast rfl = s := by ext; rfl
  rw [hp, hs]

/-- Splitting `cylTruncWavefn q γ b I l` (`0 < l`) across a common renewal boundary `k ≤ N`. -/
theorem cylTruncWavefn_eq_cylOdot_of_forall_hasBoundaryAt {q N k l : ℕ} (hq : 1 ≤ q)
    (hl : 0 < l) (hk : k ≤ N) (γ : ℝ) [Fact (0 < γ)] (b : OrdPartition N) (I : Finset ℕ)
    (hall : ∀ seg : Segmentation N, isTruncSeg q b I l seg → seg.hasBoundaryAt k) :
    cylTruncWavefn q γ b I l =
      cylSectorCast q γ (by omega : (k - 0) + (N - k) = N)
        (cylOdot q γ (voidSegment b 0 k hk)
          (cylTruncWavefn q γ (voidSegment b 0 k hk) (subMonomerSet I 0 k) l)
          (cylTruncWavefn q γ (voidSegment b k N le_rfl) (subMonomerSet I k N) l)) := by
  classical
  let b₁ : OrdPartition k := (voidSegment b 0 k hk).cast (Nat.sub_zero k)
  let b₂ := voidSegment b k N le_rfl
  have hb_cat : (bConcat b₁ b₂).cast (Nat.add_sub_of_le hk) = b := by
    have hv := bConcat_voidSegment b hk
    ext i
    have hi := congrArg (fun p : OrdPartition N ↦ p i) hv
    simp only [OrdPartition.cast_apply] at hi ⊢
    rw [← hi]
    by_cases hlt : i.1 < k
    · rw [bConcat_apply_lt _ _ (by simpa using hlt), bConcat_apply_lt _ _ (by simpa using hlt)]
      simp [b₁]
    · have hge := not_lt.mp hlt
      rw [bConcat_apply_ge _ _ (by simpa using hge), bConcat_apply_ge _ _ (by simpa using hge)]
      have hl0 : b₁.lastVal = (voidSegment b 0 k hk).lastVal := by
        rcases Nat.eq_zero_or_pos k with rfl | hpos
        · simp
        · rw [b₁.lastVal_of_pos hpos, (voidSegment b 0 k hk).lastVal_of_pos (by omega)]
          simp [b₁]
      rw [hl0]; congr 2
  have h1 : cylTruncWavefn q γ (voidSegment b 0 k hk) (subMonomerSet I 0 k) l =
      cylSectorCast q γ (Nat.sub_zero k).symm (cylTruncWavefn q γ b₁ (subMonomerSet I 0 k) l) := by
    rw [cylTruncWavefn_def, cylTruncWavefn_def, map_sum]
    refine Finset.sum_bij (fun s _ ↦ s.cast (Nat.sub_zero k))
      (fun s hs ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun x hx ↦ by
        have ht := (Finset.mem_filter.mp hs).2 x hx
        dsimp only [b₁]; rwa [monomerActiveLen_cast]⟩)
      (fun _ _ _ _ h ↦ Segmentation.ext (by simpa using congrArg Segmentation.parts h))
      (fun t ht ↦ ⟨t.cast (Nat.sub_zero k).symm, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        fun x hx ↦ by
          have ht' := (Finset.mem_filter.mp ht).2 x hx
          have hb0 : b₁.cast (Nat.sub_zero k).symm = voidSegment b 0 k hk := by ext; rfl
          rw [← hb0, monomerActiveLen_cast]; exact ht'⟩, by ext; simp⟩)
      fun s _ ↦ by
        rw [cylSegWavefn_cast_eq]
        have hb0 : (b₁.cast (Nat.sub_zero k).symm) = voidSegment b 0 k hk := by ext; rfl
        have hs0 : (s.cast (Nat.sub_zero k)).cast (Nat.sub_zero k).symm = s := by ext; simp
        rw [hb0, hs0]
  have hodot_cast : ∀ {A A' B : ℕ} (hA : A = A')
      (p : OrdPartition A) (u : CylSectorSpace q γ A) (v : CylSectorSpace q γ B),
      cylOdot q γ (p.cast hA) (cylSectorCast q γ hA u) v =
        cylSectorCast q γ (congrArg (· + B) hA) (cylOdot q γ p u v) := by
    rintro A A' B rfl p u v
    have hp : p.cast rfl = p := by ext; rfl
    rw [hp, cylSectorCast_refl, cylSectorCast_refl]
  rw [h1]
  have hcast_u := hodot_cast (Nat.sub_zero k).symm b₁
    (cylTruncWavefn q γ b₁ (subMonomerSet I 0 k) l)
    (cylTruncWavefn q γ b₂ (subMonomerSet I k N) l)
  have hb₁_back : b₁.cast (Nat.sub_zero k).symm = voidSegment b 0 k hk := by ext; rfl
  rw [hb₁_back] at hcast_u
  rw [hcast_u, cylSectorCast_trans, cylTruncWavefn_def, cylTruncWavefn_def, cylTruncWavefn_def,
    clm_sum_apply₂, map_sum]
  simp_rw [map_sum]
  rw [← Finset.sum_product']
  symm
  refine Finset.sum_bij
    (fun lr _ ↦ (lr.1.append lr.2).cast (Nat.add_sub_of_le hk))
    (fun lr hlr ↦ by
      obtain ⟨h₁, h₂⟩ := Finset.mem_product.mp hlr
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (isTruncSeg_append_iff q hl hk b I lr.1 lr.2).mpr ⟨fun x hx ↦ ?_,
          (Finset.mem_filter.mp h₂).2⟩⟩
      have ht₁ := (Finset.mem_filter.mp h₁).2 x hx
      have hb0 : b₁.cast (Nat.sub_zero k).symm = voidSegment b 0 k hk := by ext; rfl
      have hs0 : (lr.1.cast (Nat.sub_zero k).symm) = lr.1 := by ext; simp
      rw [← hb0, ← hs0, monomerActiveLen_cast]; exact ht₁)
    (fun lr₁ _ lr₂ _ h ↦ Segmentation.append_injective (Segmentation.ext (by
      simpa using congrArg Segmentation.parts h)))
    (fun seg hseg ↦ by
      have ht := (Finset.mem_filter.mp hseg).2
      obtain ⟨_, s₁, s₂, hparts⟩ := hall seg ht
      have hseg_eq : (s₁.append s₂).cast (Nat.add_sub_of_le hk) = seg := Segmentation.ext (by
        simpa using hparts.symm)
      rw [← hseg_eq] at ht
      obtain ⟨ht₁, ht₂⟩ := (isTruncSeg_append_iff q hl hk b I s₁ s₂).mp ht
      exact ⟨(s₁, s₂), Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun x hx ↦ by
          have hs0 : s₁.cast (Nat.sub_zero k) = s₁ := by ext; simp
          dsimp only [b₁]; rw [← hs0, monomerActiveLen_cast]; exact ht₁ x hx⟩,
         Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht₂⟩⟩, hseg_eq⟩)
    fun lr _ ↦ by
      rw [← cylSegWavefn_append hq γ b₁ b₂ lr.1 lr.2, cylSegWavefn_cast_eq, hb_cat]

/-- Left `LocalObs` expectation factorization across `cylOdot` (`A.maxSupp < S`). -/
theorem inner_cylOdot_obs_left (q : ℕ) (γ : ℝ) [Fact (0 < γ)] {N₁ N₂ : ℕ}
    (b₁ : OrdPartition N₁) {A : LocalObs} (hA : A.maxSupp < q * N₁ + b₁.lastVal)
    (u : CylSectorSpace q γ N₁) (v : CylSectorSpace q γ N₂)
    (hu : ∀ m : SectorPart q N₁, ⟪cylSectorOrbital q γ N₁ m, u⟫_ℂ ≠ 0 →
      ∀ i : Fin N₁, m.1 i < q * N₁ + b₁.lastVal) :
    ⟪(coreOfSector q γ (N₁ + N₂) (cylOdot q γ b₁ u v) : CylFockSpace q γ),
      (A.toEnd q γ (coreOfSector q γ (N₁ + N₂) (cylOdot q γ b₁ u v)) : CylFockSpace q γ)⟫_ℂ =
      ⟪(coreOfSector q γ N₁ u : CylFockSpace q γ),
        (A.toEnd q γ (coreOfSector q γ N₁ u) : CylFockSpace q γ)⟫_ℂ *
        ((‖v‖ ^ 2 : ℝ) : ℂ) := by
  have hsupp : ∀ z ∈ A.createList ++ A.annihilList, z < q * N₁ + b₁.lastVal := fun z hz ↦ by
    refine (A.le_maxSupp_of_mem ?_).trans_lt hA
    rw [LocalObs.supp_def, ← List.toFinset_append]; exact List.mem_toFinset.mpr hz
  have hv : ⟪v, v⟫_ℂ = ((‖v‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
  exact (congrArg (inner ℂ (coreOfSector q γ (N₁ + N₂) (cylOdot q γ b₁ u v) : CylFockSpace q γ))
    (congrArg Subtype.val (LinearMap.congr_fun (LocalObs.toEnd_def q γ A) _))).trans
    ((inner_cylOdot_word_left q γ b₁ A.createList A.annihilList hsupp u u v v hu hu).trans
      (congrArg₂ (· * ·)
        (congrArg (inner ℂ (coreOfSector q γ N₁ u : CylFockSpace q γ))
          (congrArg Subtype.val (LinearMap.congr_fun (LocalObs.toEnd_def q γ A).symm _))) hv))

/-- Right `LocalObs` expectation factorization across `cylOdot` (`S ≤ B.minSupp`). -/
theorem inner_cylOdot_obs_right (q : ℕ) (γ : ℝ) [Fact (0 < γ)] {N₁ N₂ : ℕ}
    (b₁ : OrdPartition N₁) {B : LocalObs} (hB : q * N₁ + b₁.lastVal ≤ B.minSupp)
    (u : CylSectorSpace q γ N₁) (v : CylSectorSpace q γ N₂)
    (hu : ∀ m : SectorPart q N₁, ⟪cylSectorOrbital q γ N₁ m, u⟫_ℂ ≠ 0 →
      ∀ i : Fin N₁, m.1 i < q * N₁ + b₁.lastVal) :
    ⟪(coreOfSector q γ (N₁ + N₂) (cylOdot q γ b₁ u v) : CylFockSpace q γ),
      (B.toEnd q γ (coreOfSector q γ (N₁ + N₂) (cylOdot q γ b₁ u v)) : CylFockSpace q γ)⟫_ℂ =
      ((‖u‖ ^ 2 : ℝ) : ℂ) *
        ⟪(coreOfSector q γ N₂
            (cylOrbitalShift q γ (q * N₁ + b₁.lastVal) N₂ v) : CylFockSpace q γ),
          (B.toEnd q γ (coreOfSector q γ N₂
            (cylOrbitalShift q γ (q * N₁ + b₁.lastVal) N₂ v)) : CylFockSpace q γ)⟫_ℂ := by
  have hsupp : ∀ z ∈ B.createList ++ B.annihilList, q * N₁ + b₁.lastVal ≤ z := fun z hz ↦ by
    refine hB.trans (B.minSupp_le_of_mem ?_)
    rw [LocalObs.supp_def, ← List.toFinset_append]; exact List.mem_toFinset.mpr hz
  have hu' : ⟪u, u⟫_ℂ = ((‖u‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
  exact (congrArg (inner ℂ (coreOfSector q γ (N₁ + N₂) (cylOdot q γ b₁ u v) : CylFockSpace q γ))
    (congrArg Subtype.val (LinearMap.congr_fun (LocalObs.toEnd_def q γ B) _))).trans
    ((inner_cylOdot_word_right q γ b₁ B.createList B.annihilList hsupp u u v v hu hu).trans
      (congrArg₂ (· * ·) hu'
        (congrArg (inner ℂ (coreOfSector q γ N₂
            (cylOrbitalShift q γ (q * N₁ + b₁.lastVal) N₂ v) : CylFockSpace q γ))
          (congrArg Subtype.val (LinearMap.congr_fun (LocalObs.toEnd_def q γ B).symm _)))))

/-- Long elementary block covariance vanishing (`FQHS_as_MPS_Arxiv.tex`, Lemma 4.4(2)): if there
exists `1 ≤ k < N` with `k ∈ truncIntervalAB q b A B`, `A.maxSupp < elemBound q b k ≤ B.minSupp`,
and `l ≤ elemBound q b (k + 1) - elemBound q b k` (`l = obsDist A B / 3`, `1 ≤ l`), then the
unnormalized truncated covariance vanishes identically:
`⟪Ψ^{(AB)}, (A B) Ψ^{(AB)}⟫ * ‖Ψ^{(AB)}‖² = ⟪Ψ^{(AB)}, A Ψ^{(AB)}⟫ * ⟪Ψ^{(AB)}, B Ψ^{(AB)}⟫`. -/
theorem truncated_cov_eq_zero_of_long_elem {q N k : ℕ} (hq : 1 ≤ q) (hk1 : 1 ≤ k) (hkN : k < N)
    (γ : ℝ) [Fact (0 < γ)] (b : OrdPartition N) {A B : LocalObs}
    (hl : 1 ≤ obsDist A B / 3) (hkI : k ∈ truncIntervalAB q b A B)
    (hA : A.maxSupp < elemBound q b k) (hB : elemBound q b k ≤ B.minSupp)
    (hlong : obsDist A B / 3 ≤ elemBound q b (k + 1) - elemBound q b k) :
    ⟪(coreOfSector q γ N (cylWavefnAB q γ b A B) : CylFockSpace q γ),
        ((A.toEnd q γ * B.toEnd q γ)
          (coreOfSector q γ N (cylWavefnAB q γ b A B)) : CylFockSpace q γ)⟫_ℂ *
      ((‖cylWavefnAB q γ b A B‖ ^ 2 : ℝ) : ℂ) =
      ⟪(coreOfSector q γ N (cylWavefnAB q γ b A B) : CylFockSpace q γ),
          (A.toEnd q γ (coreOfSector q γ N (cylWavefnAB q γ b A B)) : CylFockSpace q γ)⟫_ℂ *
        ⟪(coreOfSector q γ N (cylWavefnAB q γ b A B) : CylFockSpace q γ),
          (B.toEnd q γ (coreOfSector q γ N (cylWavefnAB q γ b A B)) : CylFockSpace q γ)⟫_ℂ := by
  obtain ⟨l, hl_def⟩ : ∃ x, x = obsDist A B / 3 := ⟨_, rfl⟩
  obtain ⟨I, hI_def⟩ : ∃ x, x = truncIntervalAB q b A B := ⟨_, rfl⟩
  rw [← hl_def] at hl hlong
  rw [← hI_def] at hkI
  have hall : ∀ seg : Segmentation N, isTruncSeg q b I l seg → seg.hasBoundaryAt k :=
    fun _ hseg ↦ hasBoundaryAt_of_isTruncSeg_long_elem hk1 hkN b hkI hlong (hI_def ▸ hseg)
  have hsplit := cylTruncWavefn_eq_cylOdot_of_forall_hasBoundaryAt hq (by omega : 0 < l) hkN.le
    γ b I hall
  obtain ⟨b₁, hb₁_def⟩ : ∃ x, x = voidSegment b 0 k hkN.le := ⟨_, rfl⟩
  obtain ⟨u₁, hu₁_def⟩ : ∃ x, x = cylTruncWavefn q γ b₁ (subMonomerSet I 0 k) l := ⟨_, rfl⟩
  obtain ⟨v₁, hv₁_def⟩ :
      ∃ x, x = cylTruncWavefn q γ (voidSegment b k N le_rfl) (subMonomerSet I k N) l := ⟨_, rfl⟩
  rw [← hb₁_def] at hsplit
  rw [← hu₁_def, ← hv₁_def] at hsplit
  have hS : q * (k - 0) + b₁.lastVal = elemBound q b k := by
    rw [b₁.lastVal_of_pos (by omega), elemBound_of_pos_le q b hk1 hkN.le]
    simp [hb₁_def, voidSegment_apply]
  have hu₁_lt : ∀ m : SectorPart q (k - 0), ⟪cylSectorOrbital q γ (k - 0) m, u₁⟫_ℂ ≠ 0 →
      ∀ i : Fin (k - 0), m.1 i < q * (k - 0) + b₁.lastVal := by
    intro m hm i
    rw [hu₁_def, cylTruncWavefn_def, inner_sum] at hm
    obtain ⟨seg, _, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
    exact cylSegWavefn_orbital_lt hq γ b₁ seg m hne i
  have hcore_cast : ∀ {M K : ℕ} (h : M = K) (w : CylSectorSpace q γ M),
      coreOfSector q γ K (cylSectorCast q γ h w) = coreOfSector q γ M w := by
    rintro M K rfl w; rw [cylSectorCast_refl]
  have hw_eq : cylWavefnAB q γ b A B = cylTruncWavefn q γ b I l := by
    rw [cylWavefnAB_def, cylWavefnABWith_def, hl_def, hI_def]
  have hcore_eq : coreOfSector q γ N (cylWavefnAB q γ b A B) =
      coreOfSector q γ ((k - 0) + (N - k)) (cylOdot q γ b₁ u₁ v₁) := by
    rw [hw_eq, hsplit, hcore_cast]
  have hnorm' : ((‖cylWavefnAB q γ b A B‖ ^ 2 : ℝ) : ℂ) =
      ((‖u₁‖ ^ 2 : ℝ) : ℂ) * ((‖v₁‖ ^ 2 : ℝ) : ℂ) := by
    rw [hw_eq, hsplit, LinearIsometry.norm_map, norm_sq_cylOdot_eq_mul γ b₁ u₁ v₁ hu₁_lt]
    push_cast; rfl
  have hA_S : A.maxSupp < q * (k - 0) + b₁.lastVal := hS.symm ▸ hA
  have hB_S : q * (k - 0) + b₁.lastVal ≤ B.minSupp := hS.symm ▸ hB
  have hAB_fac := (congrArg₂ (inner ℂ) (congrArg Subtype.val hcore_eq)
    (congrArg (fun x : CylFockCore q γ ↦ ((A.toEnd q γ * B.toEnd q γ) x : CylFockSpace q γ))
      hcore_eq)).trans
    (inner_cylOdot_mul_sep q γ b₁ hA_S hB_S u₁ u₁ v₁ v₁ hu₁_lt hu₁_lt)
  have hA_fac := (congrArg₂ (inner ℂ) (congrArg Subtype.val hcore_eq)
    (congrArg (fun x : CylFockCore q γ ↦ (A.toEnd q γ x : CylFockSpace q γ)) hcore_eq)).trans
    (inner_cylOdot_obs_left q γ b₁ hA_S u₁ v₁ hu₁_lt)
  have hB_fac := (congrArg₂ (inner ℂ) (congrArg Subtype.val hcore_eq)
    (congrArg (fun x : CylFockCore q γ ↦ (B.toEnd q γ x : CylFockSpace q γ)) hcore_eq)).trans
    (inner_cylOdot_obs_right q γ b₁ hB_S u₁ v₁ hu₁_lt)
  refine (congrArg₂ (· * ·) hAB_fac hnorm').trans
    (Eq.trans ?_ (congrArg₂ (· * ·) hA_fac hB_fac).symm)
  generalize ⟪(coreOfSector q γ (k - 0) u₁ : CylFockSpace q γ),
      (A.toEnd q γ (coreOfSector q γ (k - 0) u₁) : CylFockSpace q γ)⟫_ℂ = zA,
    ⟪(coreOfSector q γ (N - k) (cylOrbitalShift q γ (q * (k - 0) + b₁.lastVal) (N - k) v₁) :
        CylFockSpace q γ),
      (B.toEnd q γ (coreOfSector q γ (N - k)
        (cylOrbitalShift q γ (q * (k - 0) + b₁.lastVal) (N - k) v₁)) :
        CylFockSpace q γ)⟫_ℂ = zB
  ring

/-- Vanishing of `B` and `A B` matrix elements whenever `elemBound q b N ≤ B.minSupp` (`1 ≤ q`). -/
theorem inner_B_and_AB_eq_zero_of_elemBound_le {q N : ℕ} (_hq : 1 ≤ q)
    (γ : ℝ) [Fact (0 < γ)] (b : OrdPartition N) {A B : LocalObs}
    (hsep : A.maxSupp < B.minSupp) (htop : elemBound q b N ≤ B.minSupp)
    (u v : CylSectorSpace q γ N)
    (hu : ∀ m : SectorPart q N, ⟪cylSectorOrbital q γ N m, u⟫_ℂ ≠ 0 →
      ∀ i : Fin N, m.1 i < elemBound q b N)
    (hv : ∀ m : SectorPart q N, ⟪cylSectorOrbital q γ N m, v⟫_ℂ ≠ 0 →
      ∀ i : Fin N, m.1 i < elemBound q b N) :
    ⟪(coreOfSector q γ N u : CylFockSpace q γ),
        (B.toEnd q γ (coreOfSector q γ N v) : CylFockSpace q γ)⟫_ℂ = 0 ∧
      ⟪(coreOfSector q γ N u : CylFockSpace q γ),
        ((A.toEnd q γ * B.toEnd q γ) (coreOfSector q γ N v) : CylFockSpace q γ)⟫_ℂ = 0 := by
  have hword_zero : ∀ (X Y : List ℕ), (B.minSupp ∈ X ∨ B.minSupp ∈ Y) →
      ⟪(coreOfSector q γ N u : CylFockSpace q γ),
        ((cylCreateList q γ X * cylAnnihilList q γ Y) (coreOfSector q γ N v) :
          CylFockSpace q γ)⟫_ℂ = 0 := by
    intro X Y hmem
    obtain ⟨W, hW, _⟩ := exists_clm_cylWord q γ X Y N
    let emb := (cylFockOfSector q γ N).toContinuousLinearMap
    have hemb : ∀ x, (coreOfSector q γ N x : CylFockSpace q γ) = emb x :=
      fun x ↦ coe_coreOfSector q γ N x
    rw [hW, hemb u]; change ⟪emb u, W v⟫_ℂ = 0
    by_contra hne
    let f : CylSectorSpace q γ N →L[ℂ] ℂ := (innerSL ℂ (emb u)).comp W
    have hsv := f.hasSum ((cylSectorBasis q γ N).hasSum_repr v)
    have hzv : (fun n ↦ f ((cylSectorBasis q γ N).repr v n • cylSectorBasis q γ N n)) =
        fun _ ↦ 0 := funext fun n ↦ by
      by_cases hcn : (cylSectorBasis q γ N).repr v n = 0
      · simp [hcn]
      · have hn_lt := hv n (by simpa [HilbertBasis.repr_apply_apply] using hcn)
        rw [map_smul, coe_cylSectorBasis]
        suffices hf0 : f (cylSectorOrbital q γ N n) = 0 by simp [hf0]
        simp only [f, ContinuousLinearMap.comp_apply, innerSL_apply_apply]
        rw [inner_eq_zero_symm]
        let g : CylSectorSpace q γ N →L[ℂ] ℂ :=
          (innerSL ℂ (W (cylSectorOrbital q γ N n))).comp emb
        change g u = 0
        have hsu := g.hasSum ((cylSectorBasis q γ N).hasSum_repr u)
        have hzu : (fun m ↦ g ((cylSectorBasis q γ N).repr u m • cylSectorBasis q γ N m)) =
            fun _ ↦ 0 := funext fun m ↦ by
          by_cases hcm : (cylSectorBasis q γ N).repr u m = 0
          · simp [hcm]
          · have hm_lt := hu m (by simpa [HilbertBasis.repr_apply_apply] using hcm)
            rw [map_smul, coe_cylSectorBasis]
            suffices hg0 : g (cylSectorOrbital q γ N m) = 0 by simp [hg0]
            simp only [g, ContinuousLinearMap.comp_apply, innerSL_apply_apply]
            rw [inner_eq_zero_symm, ← hemb, ← hW, coreOfSector_cylSectorOrbital,
              coreOfSector_cylSectorOrbital, coe_cylSlaterCore]
            by_contra hne_b
            have hocc := (inner_cylSlaterFock_word_ne_zero γ hne_b).2.1 B.minSupp
            have hm_occ0 : m.1.occ B.minSupp = 0 := by
              rw [OrdPartition.occ_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
              intro i _; have := hm_lt i; omega
            have hn_occ0 : n.1.occ B.minSupp = 0 := by
              rw [OrdPartition.occ_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
              intro i _; have := hn_lt i; omega
            rcases hmem with hx | hy
            · have := List.count_pos_iff.mpr hx; omega
            · have := List.count_pos_iff.mpr hy; omega
        exact hsu.unique (hzu ▸ hasSum_zero)
    exact hne (hsv.unique (hzv ▸ hasSum_zero))
  have hB_mem : B.minSupp ∈ B.createList ∨ B.minSupp ∈ B.annihilList := by
    have hm := B.minSupp_mem
    rw [LocalObs.supp_def, Finset.mem_union, List.mem_toFinset, List.mem_toFinset] at hm
    exact hm
  refine ⟨by rw [LocalObs.toEnd_def]; exact hword_zero _ _ hB_mem, ?_⟩
  rw [LocalObs.toEnd_mul_apply_of_sep q γ hsep, Submodule.coe_smul, inner_smul_right,
    hword_zero _ _ (by
      rcases hB_mem with hx | hy
      · left; exact List.mem_append_left _ hx
      · right; exact List.mem_append_right _ hy),
    mul_zero]

/-- Upward-closed tail identification on `Fin N`: for `p : OrdPartition N`, if `c` entries of `p`
satisfy `T ≤ p i`, they are precisely the indices `N - c ≤ i.1`. -/
private lemma filter_ge_ordPartition_eq {N : ℕ} (p : OrdPartition N) (T : ℕ) :
    let c := (Finset.univ.filter fun i : Fin N ↦ T ≤ p i).card
    Finset.univ.filter (fun i : Fin N ↦ T ≤ p i) =
      Finset.univ.filter (fun i : Fin N ↦ N - c ≤ i.1) := by
  intro c
  let U := Finset.univ.filter fun i : Fin N ↦ T ≤ p i
  change U = Finset.univ.filter (fun i : Fin N ↦ N - U.card ≤ i.1)
  by_cases hne : U.Nonempty
  · let i₀ := U.min' hne
    have hU_eq : U = Finset.Ici i₀ := by
      ext j; simp only [U, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ici]
      exact ⟨fun hj ↦ Finset.min'_le U j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩),
        fun hj ↦ (Finset.mem_filter.mp (Finset.min'_mem U hne)).2.trans (p.monotone hj)⟩
    have hcard : U.card = N - i₀.1 := by rw [hU_eq, Fin.card_Ici]
    have hi₀_le : i₀.1 ≤ N := i₀.isLt.le
    rw [hcard, hU_eq, show N - (N - i₀.1) = i₀.1 by omega]
    ext j; simp only [Finset.mem_Ici, Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def]
  · have hU0 : U = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    rw [hU0, Finset.card_empty, Nat.sub_zero]
    ext j; simp [j.isLt.not_ge]

/-- Tail entry characterization at a renewal boundary `r` (`1 ≤ r < N`, `1 ≤ q`): for
`p ⪯ rootPart q N b` with `hasRenewalAt q b p r`, `elemBound q b r ≤ p i ↔ r ≤ i.1`. -/
theorem elemBound_le_iff_renewal_le {q N r : ℕ} (hq : 1 ≤ q) {b p : OrdPartition N}
    (_hdom : p ⪯ rootPart q N b) (hren : hasRenewalAt q b p r) (i : Fin N) :
    elemBound q b r ≤ p i ↔ r ≤ i.1 := by
  obtain ⟨hr1, hrN, b₁, b₂, p₁, p₂, hp₁, _, hb_eq, hp_eq⟩ := hren
  have hS : q * r + b₁.lastVal = elemBound q b r := by
    rw [b₁.lastVal_of_pos hr1, elemBound_of_pos_le q b hr1 hrN.le]
    have hb_r1 := congrArg (fun x : OrdPartition N ↦ x ⟨r - 1, by omega⟩) hb_eq
    simp only [OrdPartition.cast_apply] at hb_r1
    rw [bConcat_apply_lt _ _ (show (Fin.cast (by omega) (⟨r - 1, by omega⟩ : Fin N)).1 < r
      by simp; omega)] at hb_r1
    rw [hb_r1]; rfl
  constructor
  · intro hge
    by_contra hlt
    have hi_lt : i.1 < r := not_le.mp hlt
    have hp_val : p i = p₁ ⟨i.1, hi_lt⟩ := by
      have hp_i := congrArg (fun x : OrdPartition N ↦ x i) hp_eq
      simp only [OrdPartition.cast_apply] at hp_i
      rw [partConcat_apply_lt _ _ _ _ _ (show (Fin.cast (by omega) i).1 < r by simpa using hi_lt)]
        at hp_i
      exact hp_i
    have hlt_S := domLE_rootPart_lt hq hp₁ ⟨i.1, hi_lt⟩
    rw [hS] at hlt_S; omega
  · intro hle
    have hp_val : p i = q * r + b₁.lastVal + p₂ ⟨i.1 - r, by omega⟩ := by
      have hp_i := congrArg (fun x : OrdPartition N ↦ x i) hp_eq
      simp only [OrdPartition.cast_apply] at hp_i
      rw [partConcat_apply_ge _ _ _ _ _ (show r ≤ (Fin.cast (by omega) i).1 by simpa using hle)]
        at hp_i
      exact hp_i
    rw [← hS, hp_val]; exact Nat.le_add_right _ _

/-- Tail count & tail momentum balance above any threshold `T` with `A.maxSupp < T ≤ B.minSupp`
whenever `⟪Φ_mu, (A B) Φ_lam⟫ ≠ 0`. -/
private lemma tail_count_and_sum_balance {q N : ℕ} (γ : ℝ) [Fact (0 < γ)]
    {mu lam : OrdPartition N} {A B : LocalObs} {T : ℕ}
    (hA : A.maxSupp < T) (hB : T ≤ B.minSupp)
    (hne : ⟪cylSlaterFock q γ mu,
      ((A.toEnd q γ * B.toEnd q γ) (cylSlaterCore q γ lam) : CylFockSpace q γ)⟫_ℂ ≠ 0) :
    (Finset.univ.filter fun i : Fin N ↦ T ≤ mu i).card + B.annihilList.length =
      (Finset.univ.filter fun i : Fin N ↦ T ≤ lam i).card + B.createList.length ∧
    (∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ T ≤ mu i), mu i) + B.annihilList.sum =
      (∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ T ≤ lam i), lam i) + B.createList.sum := by
  have hsep : A.maxSupp < B.minSupp := hA.trans_le hB
  rw [LocalObs.toEnd_mul_apply_of_sep q γ hsep, Submodule.coe_smul, inner_smul_right] at hne
  have hne' : ⟪cylSlaterFock q γ mu,
      ((cylCreateList q γ (B.createList ++ A.createList) *
        cylAnnihilList q γ (A.annihilList ++ B.annihilList)) (cylSlaterCore q γ lam) :
          CylFockSpace q γ)⟫_ℂ ≠ 0 :=
    fun h0 ↦ hne (by rw [h0, mul_zero])
  obtain ⟨_, hocc, _⟩ := inner_cylSlaterFock_word_ne_zero γ hne'
  let M_top : ℕ := max T (B.maxSupp + 1) + max (mu.lastVal + 1) (lam.lastVal + 1)
  have hA_lt : ∀ z ∈ A.createList ++ A.annihilList, z < T := fun z hz ↦ by
    refine (A.le_maxSupp_of_mem ?_).trans_lt hA
    rw [LocalObs.supp_def, ← List.toFinset_append]; exact List.mem_toFinset.mpr hz
  have hB_in : ∀ z ∈ B.createList ++ B.annihilList, T ≤ z ∧ z < M_top := fun z hz ↦ by
    have hm : z ∈ B.supp := by
      rw [LocalObs.supp_def, ← List.toFinset_append]; exact List.mem_toFinset.mpr hz
    refine ⟨hB.trans (B.minSupp_le_of_mem hm), ?_⟩
    have := B.le_maxSupp_of_mem hm; dsimp [M_top]; omega
  have hpart_stats : ∀ (p : OrdPartition N), (∀ i : Fin N, p i < M_top) →
      (Finset.univ.filter fun i : Fin N ↦ T ≤ p i).card =
        ∑ k ∈ Finset.Ico T M_top, p.occ k ∧
      (∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ T ≤ p i), p i) =
        ∑ k ∈ Finset.Ico T M_top, k * p.occ k := by
    intro p hpM
    simp only [OrdPartition.occ_def, Finset.card_filter]
    refine ⟨?_, ?_⟩
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ by
        by_cases hi : T ≤ p i
        · simp only [hi, ↓reduceIte]; rw [Finset.sum_ite_eq]
          simp [Finset.mem_Ico.mpr ⟨hi, hpM i⟩]
        · simp only [hi, ↓reduceIte]; symm; refine Finset.sum_eq_zero fun k hk ↦ ?_
          have := (Finset.mem_Ico.mp hk).1; simp [show p i ≠ k by omega]
    · simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm, Finset.sum_filter]
      exact Finset.sum_congr rfl fun i _ ↦ by
        by_cases hi : T ≤ p i
        · simp only [hi, ↓reduceIte]
          have h1 : ∑ k ∈ Finset.Ico T M_top, k * (if p i = k then 1 else 0) =
              ∑ k ∈ Finset.Ico T M_top, if p i = k then k else 0 :=
            Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> simp
          rw [h1, Finset.sum_ite_eq]; simp [Finset.mem_Ico.mpr ⟨hi, hpM i⟩]
        · simp only [hi, ↓reduceIte]; symm; refine Finset.sum_eq_zero fun k hk ↦ ?_
          have := (Finset.mem_Ico.mp hk).1; simp [show p i ≠ k by omega]
  have hlist_stats : ∀ (L : List ℕ), (∀ x ∈ L, T ≤ x ∧ x < M_top) →
      (∑ k ∈ Finset.Ico T M_top, L.count k = L.length) ∧
      (∑ k ∈ Finset.Ico T M_top, k * L.count k = L.sum) := by
    intro L; induction L with
    | nil => intro _; simp
    | cons x xs ih =>
      intro hL
      have hx := hL x List.mem_cons_self
      obtain ⟨ih1, ih2⟩ := ih fun y hy ↦ hL y (List.mem_cons_of_mem x hy)
      have hc_eq : ∀ k, (x :: xs).count k = xs.count k + if k = x then 1 else 0 := fun k ↦ by
        by_cases hkx : k = x
        · subst hkx; simp [List.count_cons_self]
        · rw [List.count_cons_of_ne (Ne.symm hkx)]; simp [hkx]
      refine ⟨?_, ?_⟩
      · simp_rw [hc_eq]; rw [Finset.sum_add_distrib, ih1, Finset.sum_ite_eq']
        simp [Finset.mem_Ico.mpr hx, List.length_cons]
      · have hm_eq : ∀ k, k * (x :: xs).count k = k * xs.count k + if k = x then x else 0 :=
          fun k ↦ by rw [hc_eq]; split_ifs with hkx <;> [subst hkx; skip] <;> ring
        simp_rw [hm_eq]; rw [Finset.sum_add_distrib, ih2, Finset.sum_ite_eq']
        simp [Finset.mem_Ico.mpr hx, List.sum_cons, add_comm]
  obtain ⟨hmu_c, hmu_s⟩ := hpart_stats mu fun i ↦ by
    have := mu.le_lastVal i; dsimp [M_top]; omega
  obtain ⟨hlam_c, hlam_s⟩ := hpart_stats lam fun i ↦ by
    have := lam.le_lastVal i; dsimp [M_top]; omega
  obtain ⟨hBX_c, hBX_s⟩ := hlist_stats B.createList fun x hx ↦ hB_in x (List.mem_append_left _ hx)
  obtain ⟨hBY_c, hBY_s⟩ := hlist_stats B.annihilList fun x hx ↦ hB_in x (List.mem_append_right _ hx)
  have hpt : ∀ k ∈ Finset.Ico T M_top,
      mu.occ k + B.annihilList.count k = lam.occ k + B.createList.count k := by
    intro k hk
    have hkT := (Finset.mem_Ico.mp hk).1
    have hAX0 : A.createList.count k = 0 := List.count_eq_zero.mpr fun hm ↦
      not_lt.mpr hkT (hA_lt k (List.mem_append_left _ hm))
    have hAY0 : A.annihilList.count k = 0 := List.count_eq_zero.mpr fun hm ↦
      not_lt.mpr hkT (hA_lt k (List.mem_append_right _ hm))
    have hk_occ := hocc k
    simp only [List.count_append, hAX0, hAY0, add_zero, zero_add] at hk_occ
    omega
  refine ⟨?_, ?_⟩
  · have hs1 := Finset.sum_congr rfl hpt
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← hmu_c, ← hlam_c, hBX_c, hBY_c] at hs1
    exact hs1
  · have hs2 : ∑ k ∈ Finset.Ico T M_top, k * (mu.occ k + B.annihilList.count k) =
        ∑ k ∈ Finset.Ico T M_top, k * (lam.occ k + B.createList.count k) :=
      Finset.sum_congr rfl fun k hk ↦ congrArg (k * ·) (hpt k hk)
    simp_rw [mul_add] at hs2
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← hmu_s, ← hlam_s, hBX_s, hBY_s] at hs2
    exact hs2

/-- Lemma 4.4 core selection rule (`FQHS_as_MPS_Arxiv.tex`, lines 1796--1844): whenever
`lam, mu ⪯ rootPart q N b` (`1 ≤ q`), `lam` has renewals `n_lam` and `m_lam` in `(k_A, k_B]`,
`mu` has renewals `n_mu` and `m_mu` in `(k_A, k_B]`, with `n_lam ≤ m_mu` and `n_mu ≤ m_lam`, and
`⟪Φ_mu, (A B) Φ_lam⟫ ≠ 0` (`A.maxSupp < B.minSupp < elemBound q b N`), both `A` and `B` conserve
particle number and momentum (`Δ_B = p_B = Δ_A = p_A = 0`) and `lam, mu` share all renewal points
in `(k_A, k_B]`. -/
theorem lemma44_common_renewals {q N : ℕ} (hq : 1 ≤ q) (γ : ℝ) [Fact (0 < γ)]
    (b : OrdPartition N) {lam mu : OrdPartition N}
    (hlam : lam ⪯ rootPart q N b) (hmu : mu ⪯ rootPart q N b)
    {A B : LocalObs} (hsep : A.maxSupp < B.minSupp) (hBN : B.minSupp < elemBound q b N)
    {n_lam m_lam n_mu m_mu : ℕ}
    (hn_lam : elemBlockIdx q b A.maxSupp < n_lam ∧ n_lam ≤ elemBlockIdx q b B.minSupp ∧
      hasRenewalAt q b lam n_lam)
    (hm_lam : elemBlockIdx q b A.maxSupp < m_lam ∧ m_lam ≤ elemBlockIdx q b B.minSupp ∧
      hasRenewalAt q b lam m_lam)
    (hn_mu : elemBlockIdx q b A.maxSupp < n_mu ∧ n_mu ≤ elemBlockIdx q b B.minSupp ∧
      hasRenewalAt q b mu n_mu)
    (hm_mu : elemBlockIdx q b A.maxSupp < m_mu ∧ m_mu ≤ elemBlockIdx q b B.minSupp ∧
      hasRenewalAt q b mu m_mu)
    (hcross₁ : n_lam ≤ m_mu) (hcross₂ : n_mu ≤ m_lam)
    (hne : ⟪cylSlaterFock q γ mu,
      ((A.toEnd q γ * B.toEnd q γ) (cylSlaterCore q γ lam) : CylFockSpace q γ)⟫_ℂ ≠ 0) :
    B.createList.length = B.annihilList.length ∧
      B.createList.sum = B.annihilList.sum ∧
      A.createList.length = A.annihilList.length ∧
      A.createList.sum = A.annihilList.sum ∧
      ∀ r : ℕ, elemBlockIdx q b A.maxSupp < r → r ≤ elemBlockIdx q b B.minSupp →
        (hasRenewalAt q b lam r ↔ hasRenewalAt q b mu r) := by
  have hN1 : 1 ≤ N := by rcases Nat.eq_zero_or_pos N with rfl | h; · simp at hBN
                         exact h
  set kA := elemBlockIdx q b A.maxSupp
  set kB := elemBlockIdx q b B.minSupp
  have hkB_lt : kB < N := elemBlockIdx_lt (q := q) hN1 b B.minSupp
  have hA_lt_P : ∀ r, kA < r → r ≤ kB →
      A.maxSupp < elemBound q b r ∧ elemBound q b r ≤ B.minSupp :=
    fun r hrA hrB ↦
      ⟨(lt_elemBound_elemBlockIdx_succ b (hsep.trans hBN)).trans_le (elemBound_mono q b hrA),
       (elemBound_mono q b hrB).trans (elemBound_elemBlockIdx_le (q := q) b B.minSupp)⟩
  have hren_suf : ∀ {p : OrdPartition N} (hp : p ⪯ rootPart q N b) {r : ℕ}
      (hren : hasRenewalAt q b p r),
      (Finset.univ.filter fun i : Fin N ↦ elemBound q b r ≤ p i) =
        Finset.univ.filter (fun i : Fin N ↦ r ≤ i.1) ∧
      ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ r ≤ i.1), p i =
        ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ r ≤ i.1), rootPart q N b i := by
    intro p hp r hren
    have hf : (Finset.univ.filter fun i : Fin N ↦ elemBound q b r ≤ p i) =
        Finset.univ.filter (fun i : Fin N ↦ r ≤ i.1) := by
      ext i; simp [elemBound_le_iff_renewal_le hq hp hren i]
    refine ⟨hf, ?_⟩
    have hpre := (hasRenewalAt_iff_prefixSum_eq hp hren.1 hren.2.1).mp hren
    have htot_p := Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun i : Fin N ↦ i.1 < r) p.toFun
    have htot_r := Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun i : Fin N ↦ i.1 < r) (rootPart q N b).toFun
    have hnot_eq : (Finset.univ.filter fun i : Fin N ↦ ¬ i.1 < r) =
        Finset.univ.filter (fun i : Fin N ↦ r ≤ i.1) := by ext i; simp
    rw [hnot_eq] at htot_p htot_r
    have hwt : ∑ i : Fin N, p.toFun i = ∑ i : Fin N, (rootPart q N b).toFun i := hp.1
    omega
  have hdom_suf : ∀ {p : OrdPartition N} (hp : p ⪯ rootPart q N b) (s : ℕ) (_hs : s ≤ N),
      ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ s ≤ i.1), p i ≤
        ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ s ≤ i.1), rootPart q N b i := by
    intro p hp s _
    by_cases hsN : s < N
    · have hf : (Finset.univ.filter fun i : Fin N ↦ s ≤ i.1) = Finset.Ici ⟨s, hsN⟩ := by
        ext i; simp [Fin.le_def]
      rw [hf]; exact hp.2 ⟨s, hsN⟩
    · have hf : (Finset.univ.filter fun i : Fin N ↦ s ≤ i.1) = ∅ := by
        ext i; simp [show ¬ s ≤ i.1 by omega]
      simp [hf]
  -- Step 1: Neutrality of `B` (`|B_X| = |B_Y|` and `B_X.sum = B_Y.sum`).
  have hB_neutral : B.createList.length = B.annihilList.length ∧
      B.createList.sum = B.annihilList.sum := by
    rcases lt_trichotomy B.createList.length B.annihilList.length with hlt_d | heq_d | hgt_d
    · exfalso
      set d := B.annihilList.length - B.createList.length
      have hd1 : 1 ≤ d := by omega
      obtain ⟨hT₁A, hT₁B⟩ := hA_lt_P n_mu hn_mu.1 hn_mu.2.1
      obtain ⟨hc₁, hs₁⟩ := tail_count_and_sum_balance γ hT₁A hT₁B hne
      obtain ⟨hf_mu1, hren_mu1⟩ := hren_suf hmu hn_mu.2.2
      have hcard_mu1 : (Finset.univ.filter fun i : Fin N ↦ elemBound q b n_mu ≤ mu i).card =
          N - n_mu := by
        rw [hf_mu1]
        have hf' : (Finset.univ.filter fun i : Fin N ↦ n_mu ≤ i.1) =
            Finset.Ici ⟨n_mu, hn_mu.2.2.2.1⟩ := by ext i; simp [Fin.le_def]
        rw [hf', Fin.card_Ici]
      let c_lam1 := (Finset.univ.filter fun i : Fin N ↦ elemBound q b n_mu ≤ lam i).card
      have hc_lam1_le : c_lam1 ≤ N := (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin N)
      have hc_lam1_eq : N - c_lam1 = n_mu - d := by dsimp [c_lam1] at *; omega
      have hn_mu_ge_d : d ≤ n_mu := by dsimp [c_lam1] at *; omega
      have hlam1_le : ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ elemBound q b n_mu ≤ lam i), lam i ≤
          ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ n_mu - d ≤ i.1), rootPart q N b i := by
        rw [filter_ge_ordPartition_eq lam, hc_lam1_eq]
        exact hdom_suf hlam (n_mu - d) (by omega)
      have hsplit1 : ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ n_mu - d ≤ i.1), rootPart q N b i =
          (∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ n_mu - d ≤ i.1 ∧ i.1 < n_mu),
            rootPart q N b i) +
          ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ n_mu ≤ i.1), rootPart q N b i := by
        rw [← Finset.sum_union (Finset.disjoint_left.mpr fun i h1 h2 ↦ by
          have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega)]
        exact Finset.sum_congr (by ext i; simp; omega) fun _ _ ↦ rfl
      rw [hf_mu1, hren_mu1] at hs₁
      obtain ⟨hT₂A, hT₂B⟩ := hA_lt_P m_lam hm_lam.1 hm_lam.2.1
      obtain ⟨hc₂, hs₂⟩ := tail_count_and_sum_balance γ hT₂A hT₂B hne
      obtain ⟨hf_lam2, hren_lam2⟩ := hren_suf hlam hm_lam.2.2
      have hcard_lam2 : (Finset.univ.filter fun i : Fin N ↦ elemBound q b m_lam ≤ lam i).card =
          N - m_lam := by
        rw [hf_lam2]
        have hf' : (Finset.univ.filter fun i : Fin N ↦ m_lam ≤ i.1) =
            Finset.Ici ⟨m_lam, hm_lam.2.2.2.1⟩ := by ext i; simp [Fin.le_def]
        rw [hf', Fin.card_Ici]
      let c_mu2 := (Finset.univ.filter fun i : Fin N ↦ elemBound q b m_lam ≤ mu i).card
      have hc_mu2_le : c_mu2 ≤ N := (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin N)
      have hm_add_le : m_lam + d ≤ N := by dsimp [c_mu2] at *; omega
      have hc_mu2_eq : N - c_mu2 = m_lam + d := by dsimp [c_mu2] at *; omega
      have hmu2_le : ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ elemBound q b m_lam ≤ mu i), mu i ≤
          ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ m_lam + d ≤ i.1), rootPart q N b i := by
        rw [filter_ge_ordPartition_eq mu, hc_mu2_eq]
        exact hdom_suf hmu (m_lam + d) hm_add_le
      have hsplit2 : ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ m_lam ≤ i.1), rootPart q N b i =
          (∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ m_lam ≤ i.1 ∧ i.1 < m_lam + d),
            rootPart q N b i) +
          ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ m_lam + d ≤ i.1), rootPart q N b i := by
        rw [← Finset.sum_union (Finset.disjoint_left.mpr fun i h1 h2 ↦ by
          have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega)]
        exact Finset.sum_congr (by ext i; simp; omega) fun _ _ ↦ rfl
      rw [hf_lam2, hren_lam2] at hs₂
      let f_map (i : Fin N) : Fin N :=
        if h : n_mu - d ≤ i.1 ∧ i.1 < n_mu then
          ⟨m_lam + (i.1 - (n_mu - d)), by omega⟩
        else i
      have hbij_sum : ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ m_lam ≤ i.1 ∧ i.1 < m_lam + d),
            rootPart q N b i =
          ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ n_mu - d ≤ i.1 ∧ i.1 < n_mu),
            rootPart q N b (f_map i) := by
        symm
        refine Finset.sum_bij (fun i _ ↦ f_map i)
          (fun i hi ↦ by
            have hi' := (Finset.mem_filter.mp hi).2
            simp only [f_map, hi', and_self, ↓reduceDIte, Finset.mem_filter, Finset.mem_univ,
              true_and]; omega)
          (fun i₁ h₁ i₂ h₂ h ↦ by
            have h₁' := (Finset.mem_filter.mp h₁).2; have h₂' := (Finset.mem_filter.mp h₂).2
            simp only [f_map, h₁', h₂', and_self, ↓reduceDIte, Fin.ext_iff] at h; ext; omega)
          (fun j hj ↦ by
            have hj' := (Finset.mem_filter.mp hj).2
            refine ⟨⟨n_mu - d + (j.1 - m_lam), by have := hn_mu.2.2.2.1; omega⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, ?_⟩
            have hc : n_mu - d ≤ n_mu - d + (j.1 - m_lam) ∧ n_mu - d + (j.1 - m_lam) < n_mu :=
              ⟨by omega, by omega⟩
            simp only [f_map, hc, and_self, ↓reduceDIte]; ext; dsimp; omega)
          fun _ _ ↦ rfl
      have hstrict_sum :
          ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ n_mu - d ≤ i.1 ∧ i.1 < n_mu),
              rootPart q N b i <
            ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ m_lam ≤ i.1 ∧ i.1 < m_lam + d),
              rootPart q N b i := by
        rw [hbij_sum]
        refine Finset.sum_lt_sum (fun i hi ↦ ?_) ⟨⟨n_mu - d, by have := hn_mu.2.2.2.1; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, ?_⟩
        · have hi' := (Finset.mem_filter.mp hi).2
          simp only [f_map, hi', and_self, ↓reduceDIte]
          exact (rootPart_strictMono hq b (Fin.mk_lt_mk.mpr (by omega))).le
        · have hi0 : n_mu - d ≤ n_mu - d ∧ n_mu - d < n_mu := ⟨le_rfl, by omega⟩
          simp only [f_map, hi0, and_self, ↓reduceDIte]
          exact rootPart_strictMono hq b (Fin.mk_lt_mk.mpr (by omega))
      omega
    · refine ⟨heq_d, ?_⟩
      obtain ⟨hT₁A, hT₁B⟩ := hA_lt_P n_lam hn_lam.1 hn_lam.2.1
      obtain ⟨hc₁, hs₁⟩ := tail_count_and_sum_balance γ hT₁A hT₁B hne
      obtain ⟨hf_lam1, hren_lam1⟩ := hren_suf hlam hn_lam.2.2
      have hcard_lam1 : (Finset.univ.filter fun i : Fin N ↦ elemBound q b n_lam ≤ lam i).card =
          N - n_lam := by
        rw [hf_lam1]
        have hf' : (Finset.univ.filter fun i : Fin N ↦ n_lam ≤ i.1) =
            Finset.Ici ⟨n_lam, hn_lam.2.2.2.1⟩ := by ext i; simp [Fin.le_def]
        rw [hf', Fin.card_Ici]
      have hcard_mu1 : (Finset.univ.filter fun i : Fin N ↦ elemBound q b n_lam ≤ mu i).card =
          N - n_lam := by omega
      have hmu1_le : ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ elemBound q b n_lam ≤ mu i), mu i ≤
          ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ n_lam ≤ i.1), rootPart q N b i := by
        rw [filter_ge_ordPartition_eq mu, hcard_mu1,
          show N - (N - n_lam) = n_lam by have := hn_lam.2.2.2.1; omega]
        exact hdom_suf hmu n_lam hn_lam.2.2.2.1.le
      rw [hf_lam1, hren_lam1] at hs₁
      obtain ⟨hT₂A, hT₂B⟩ := hA_lt_P n_mu hn_mu.1 hn_mu.2.1
      obtain ⟨hc₂, hs₂⟩ := tail_count_and_sum_balance γ hT₂A hT₂B hne
      obtain ⟨hf_mu2, hren_mu2⟩ := hren_suf hmu hn_mu.2.2
      have hcard_mu2 : (Finset.univ.filter fun i : Fin N ↦ elemBound q b n_mu ≤ mu i).card =
          N - n_mu := by
        rw [hf_mu2]
        have hf' : (Finset.univ.filter fun i : Fin N ↦ n_mu ≤ i.1) =
            Finset.Ici ⟨n_mu, hn_mu.2.2.2.1⟩ := by ext i; simp [Fin.le_def]
        rw [hf', Fin.card_Ici]
      have hcard_lam2 : (Finset.univ.filter fun i : Fin N ↦ elemBound q b n_mu ≤ lam i).card =
          N - n_mu := by omega
      have hlam2_le : ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ elemBound q b n_mu ≤ lam i), lam i ≤
          ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ n_mu ≤ i.1), rootPart q N b i := by
        rw [filter_ge_ordPartition_eq lam, hcard_lam2,
          show N - (N - n_mu) = n_mu by have := hn_mu.2.2.2.1; omega]
        exact hdom_suf hlam n_mu hn_mu.2.2.2.1.le
      rw [hf_mu2, hren_mu2] at hs₂
      omega
    · exfalso
      set d := B.createList.length - B.annihilList.length
      have hd1 : 1 ≤ d := by omega
      obtain ⟨hT₁A, hT₁B⟩ := hA_lt_P n_lam hn_lam.1 hn_lam.2.1
      obtain ⟨hc₁, hs₁⟩ := tail_count_and_sum_balance γ hT₁A hT₁B hne
      obtain ⟨hf_lam1, hren_lam1⟩ := hren_suf hlam hn_lam.2.2
      have hcard_lam1 : (Finset.univ.filter fun i : Fin N ↦ elemBound q b n_lam ≤ lam i).card =
          N - n_lam := by
        rw [hf_lam1]
        have hf' : (Finset.univ.filter fun i : Fin N ↦ n_lam ≤ i.1) =
            Finset.Ici ⟨n_lam, hn_lam.2.2.2.1⟩ := by ext i; simp [Fin.le_def]
        rw [hf', Fin.card_Ici]
      let c_mu1 := (Finset.univ.filter fun i : Fin N ↦ elemBound q b n_lam ≤ mu i).card
      have hc_mu1_le : c_mu1 ≤ N := (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin N)
      have hc_mu1_eq : N - c_mu1 = n_lam - d := by dsimp [c_mu1] at *; omega
      have hn_lam_ge_d : d ≤ n_lam := by dsimp [c_mu1] at *; omega
      have hmu1_le : ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ elemBound q b n_lam ≤ mu i), mu i ≤
          ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ n_lam - d ≤ i.1), rootPart q N b i := by
        rw [filter_ge_ordPartition_eq mu, hc_mu1_eq]
        exact hdom_suf hmu (n_lam - d) (by omega)
      have hsplit1 : ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ n_lam - d ≤ i.1), rootPart q N b i =
          (∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ n_lam - d ≤ i.1 ∧ i.1 < n_lam),
            rootPart q N b i) +
          ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ n_lam ≤ i.1), rootPart q N b i := by
        rw [← Finset.sum_union (Finset.disjoint_left.mpr fun i h1 h2 ↦ by
          have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega)]
        exact Finset.sum_congr (by ext i; simp; omega) fun _ _ ↦ rfl
      rw [hf_lam1, hren_lam1] at hs₁
      obtain ⟨hT₂A, hT₂B⟩ := hA_lt_P m_mu hm_mu.1 hm_mu.2.1
      obtain ⟨hc₂, hs₂⟩ := tail_count_and_sum_balance γ hT₂A hT₂B hne
      obtain ⟨hf_mu2, hren_mu2⟩ := hren_suf hmu hm_mu.2.2
      have hcard_mu2 : (Finset.univ.filter fun i : Fin N ↦ elemBound q b m_mu ≤ mu i).card =
          N - m_mu := by
        rw [hf_mu2]
        have hf' : (Finset.univ.filter fun i : Fin N ↦ m_mu ≤ i.1) =
            Finset.Ici ⟨m_mu, hm_mu.2.2.2.1⟩ := by ext i; simp [Fin.le_def]
        rw [hf', Fin.card_Ici]
      let c_lam2 := (Finset.univ.filter fun i : Fin N ↦ elemBound q b m_mu ≤ lam i).card
      have hc_lam2_le : c_lam2 ≤ N := (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin N)
      have hm_add_le : m_mu + d ≤ N := by dsimp [c_lam2] at *; omega
      have hc_lam2_eq : N - c_lam2 = m_mu + d := by dsimp [c_lam2] at *; omega
      have hlam2_le : ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ elemBound q b m_mu ≤ lam i), lam i ≤
          ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ m_mu + d ≤ i.1), rootPart q N b i := by
        rw [filter_ge_ordPartition_eq lam, hc_lam2_eq]
        exact hdom_suf hlam (m_mu + d) hm_add_le
      have hsplit2 : ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ m_mu ≤ i.1), rootPart q N b i =
          (∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ m_mu ≤ i.1 ∧ i.1 < m_mu + d),
            rootPart q N b i) +
          ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ m_mu + d ≤ i.1), rootPart q N b i := by
        rw [← Finset.sum_union (Finset.disjoint_left.mpr fun i h1 h2 ↦ by
          have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega)]
        exact Finset.sum_congr (by ext i; simp; omega) fun _ _ ↦ rfl
      rw [hf_mu2, hren_mu2] at hs₂
      let f_map (i : Fin N) : Fin N :=
        if h : n_lam - d ≤ i.1 ∧ i.1 < n_lam then
          ⟨m_mu + (i.1 - (n_lam - d)), by omega⟩
        else i
      have hbij_sum : ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ m_mu ≤ i.1 ∧ i.1 < m_mu + d),
            rootPart q N b i =
          ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ n_lam - d ≤ i.1 ∧ i.1 < n_lam),
            rootPart q N b (f_map i) := by
        symm
        refine Finset.sum_bij (fun i _ ↦ f_map i)
          (fun i hi ↦ by
            have hi' := (Finset.mem_filter.mp hi).2
            simp only [f_map, hi', and_self, ↓reduceDIte, Finset.mem_filter, Finset.mem_univ,
              true_and]; omega)
          (fun i₁ h₁ i₂ h₂ h ↦ by
            have h₁' := (Finset.mem_filter.mp h₁).2; have h₂' := (Finset.mem_filter.mp h₂).2
            simp only [f_map, h₁', h₂', and_self, ↓reduceDIte, Fin.ext_iff] at h; ext; omega)
          (fun j hj ↦ by
            have hj' := (Finset.mem_filter.mp hj).2
            refine ⟨⟨n_lam - d + (j.1 - m_mu), by have := hn_lam.2.2.2.1; omega⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, ?_⟩
            have hc : n_lam - d ≤ n_lam - d + (j.1 - m_mu) ∧ n_lam - d + (j.1 - m_mu) < n_lam :=
              ⟨by omega, by omega⟩
            simp only [f_map, hc, and_self, ↓reduceDIte]; ext; dsimp; omega)
          fun _ _ ↦ rfl
      have hstrict_sum :
          ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ n_lam - d ≤ i.1 ∧ i.1 < n_lam),
              rootPart q N b i <
            ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ m_mu ≤ i.1 ∧ i.1 < m_mu + d),
              rootPart q N b i := by
        rw [hbij_sum]
        refine Finset.sum_lt_sum (fun i hi ↦ ?_) ⟨⟨n_lam - d, by have := hn_lam.2.2.2.1; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, ?_⟩
        · have hi' := (Finset.mem_filter.mp hi).2
          simp only [f_map, hi', and_self, ↓reduceDIte]
          exact (rootPart_strictMono hq b (Fin.mk_lt_mk.mpr (by omega))).le
        · have hi0 : n_lam - d ≤ n_lam - d ∧ n_lam - d < n_lam := ⟨le_rfl, by omega⟩
          simp only [f_map, hi0, and_self, ↓reduceDIte]
          exact rootPart_strictMono hq b (Fin.mk_lt_mk.mpr (by omega))
      omega
  -- Step 2: Neutrality of `A` from total particle and momentum conservation.
  have hA_neutral : A.createList.length = A.annihilList.length ∧
      A.createList.sum = A.annihilList.sum := by
    have hne' := hne
    rw [LocalObs.toEnd_mul_apply_of_sep q γ hsep, Submodule.coe_smul, inner_smul_right] at hne'
    have hne'' : ⟪cylSlaterFock q γ mu,
        ((cylCreateList q γ (B.createList ++ A.createList) *
          cylAnnihilList q γ (A.annihilList ++ B.annihilList)) (cylSlaterCore q γ lam) :
            CylFockSpace q γ)⟫_ℂ ≠ 0 :=
      fun h0 ↦ hne' (by rw [h0, mul_zero])
    obtain ⟨htot_len, hocc, _⟩ := inner_cylSlaterFock_word_ne_zero γ hne''
    simp only [List.length_append] at htot_len
    have hA_len : A.createList.length = A.annihilList.length := by
      have := hB_neutral.1; omega
    refine ⟨hA_len, ?_⟩
    let M_all : ℕ := max (A.maxSupp + 1) (B.maxSupp + 1) + max (mu.lastVal + 1) (lam.lastVal + 1)
    have hwt_p : ∀ (p : OrdPartition N), (∀ i : Fin N, p i < M_all) →
        ∑ k ∈ Finset.range M_all, k * p.occ k = p.weight := by
      intro p hpM
      simp only [OrdPartition.occ_def, Finset.card_filter, Finset.mul_sum, OrdPartition.weight_def]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ by
        have h1 : ∑ k ∈ Finset.range M_all, k * (if p i = k then 1 else 0) =
            ∑ k ∈ Finset.range M_all, if p i = k then k else 0 :=
          Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> simp
        rw [h1, Finset.sum_ite_eq]; simp [Finset.mem_range.mpr (hpM i)]
    have hwt_L : ∀ (L : List ℕ), (∀ x ∈ L, x < M_all) →
        ∑ k ∈ Finset.range M_all, k * L.count k = L.sum := by
      intro L; induction L with
      | nil => intro _; simp
      | cons x xs ih =>
        intro hL
        have hx := hL x List.mem_cons_self
        have ih' := ih fun y hy ↦ hL y (List.mem_cons_of_mem x hy)
        have hm_eq : ∀ k, k * (x :: xs).count k = k * xs.count k + if k = x then x else 0 :=
          fun k ↦ by
            by_cases hkx : k = x
            · subst hkx; simp [List.count_cons_self]; ring
            · rw [List.count_cons_of_ne (Ne.symm hkx)]; simp [hkx]
        simp_rw [hm_eq]; rw [Finset.sum_add_distrib, ih', Finset.sum_ite_eq']
        simp [Finset.mem_range.mpr hx, List.sum_cons, add_comm]
    have hmu_w := hwt_p mu fun i ↦ by have := mu.le_lastVal i; dsimp [M_all]; omega
    have hlam_w := hwt_p lam fun i ↦ by have := lam.le_lastVal i; dsimp [M_all]; omega
    have hX_w := hwt_L (B.createList ++ A.createList) fun x hx ↦ by
      rcases List.mem_append.mp hx with h2 | h1
      · have := B.le_maxSupp_of_mem_create h2; dsimp [M_all]; omega
      · have := A.le_maxSupp_of_mem_create h1; dsimp [M_all]; omega
    have hY_w := hwt_L (A.annihilList ++ B.annihilList) fun x hx ↦ by
      rcases List.mem_append.mp hx with h1 | h2
      · have := A.le_maxSupp_of_mem_annihil h1; dsimp [M_all]; omega
      · have := B.le_maxSupp_of_mem_annihil h2; dsimp [M_all]; omega
    have hpt_all : ∑ k ∈ Finset.range M_all,
          k * (mu.occ k + (A.annihilList ++ B.annihilList).count k) =
        ∑ k ∈ Finset.range M_all,
          k * (lam.occ k + (B.createList ++ A.createList).count k) :=
      Finset.sum_congr rfl fun k _ ↦ by have := hocc k; exact congrArg (k * ·) (by omega)
    simp_rw [mul_add] at hpt_all
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hmu_w, hlam_w, hX_w, hY_w,
      hmu.1, hlam.1, List.sum_append, List.sum_append] at hpt_all
    have := hB_neutral.2; omega
  -- Step 3: Equivalence of renewal points in `(kA, kB]`.
  refine ⟨hB_neutral.1, hB_neutral.2, hA_neutral.1, hA_neutral.2, fun r hrA hrB ↦ ?_⟩
  have hr1 : 1 ≤ r := by omega
  have hrN : r < N := hrB.trans_lt hkB_lt
  obtain ⟨hTrA, hTrB⟩ := hA_lt_P r hrA hrB
  obtain ⟨hc_r, hs_r⟩ := tail_count_and_sum_balance γ hTrA hTrB hne
  rw [hB_neutral.1] at hc_r
  rw [hB_neutral.2] at hs_r
  have hc_eq := Nat.add_right_cancel hc_r
  have hs_eq := Nat.add_right_cancel hs_r
  have hsuf_iff_ren : ∀ {p : OrdPartition N} (hp : p ⪯ rootPart q N b),
      hasRenewalAt q b p r ↔
        ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ r ≤ i.1), p i =
          ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ r ≤ i.1), rootPart q N b i := by
    intro p hp
    rw [hasRenewalAt_iff_prefixSum_eq hp hr1 hrN]
    have htp := Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin N ↦ i.1 < r) p.toFun
    have htr := Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin N ↦ i.1 < r)
      (rootPart q N b).toFun
    have hn : (Finset.univ.filter fun i : Fin N ↦ ¬ i.1 < r) =
        Finset.univ.filter (fun i : Fin N ↦ r ≤ i.1) := by ext i; simp
    rw [hn] at htp htr
    have hwt : ∑ i : Fin N, p.toFun i = ∑ i : Fin N, (rootPart q N b).toFun i := hp.1
    omega
  constructor
  · intro hren_l
    obtain ⟨hf_l, hsuf_l⟩ := hren_suf hlam hren_l
    have hcard_l : (Finset.univ.filter fun i : Fin N ↦ elemBound q b r ≤ lam i).card = N - r := by
      rw [hf_l]
      have hf' : (Finset.univ.filter fun i : Fin N ↦ r ≤ i.1) = Finset.Ici ⟨r, hrN⟩ := by
        ext i; simp [Fin.le_def]
      rw [hf', Fin.card_Ici]
    have hcard_m := hc_eq.trans hcard_l
    rw [filter_ge_ordPartition_eq mu, hcard_m, show N - (N - r) = r by omega, hf_l, hsuf_l] at hs_eq
    exact (hsuf_iff_ren hmu).mpr hs_eq
  · intro hren_m
    obtain ⟨hf_m, hsuf_m⟩ := hren_suf hmu hren_m
    have hcard_m : (Finset.univ.filter fun i : Fin N ↦ elemBound q b r ≤ mu i).card = N - r := by
      rw [hf_m]
      have hf' : (Finset.univ.filter fun i : Fin N ↦ r ≤ i.1) = Finset.Ici ⟨r, hrN⟩ := by
        ext i; simp [Fin.le_def]
      rw [hf', Fin.card_Ici]
    have hcard_l := hc_eq.symm.trans hcard_m
    rw [filter_ge_ordPartition_eq lam, hcard_l, show N - (N - r) = r by omega, hf_m, hsuf_m]
      at hs_eq
    exact (hsuf_iff_ren hlam).mpr hs_eq.symm

/-- Void-desert vanishing at `k_A`: if `lam, mu ⪯ rootPart q N b` (`1 ≤ q`, `A.maxSupp < P_N`),
`A.maxSupp + q < elemBound q b (k_A + 1)`, and either `lam` or `mu` has a renewal boundary at
`k_A`, then `<A>` vanishes and (when `A` is neutral and `A.maxSupp < B.minSupp`) `<A B>`
vanishes. -/
theorem inner_eq_zero_of_kA_void_desert {q N : ℕ} (hq : 1 ≤ q) (γ : ℝ) [Fact (0 < γ)]
    (b : OrdPartition N) {lam mu : OrdPartition N}
    (hlam : lam ⪯ rootPart q N b) (hmu : mu ⪯ rootPart q N b)
    {A : LocalObs} (hAN : A.maxSupp < elemBound q b N)
    (hdesert : A.maxSupp + q < elemBound q b (elemBlockIdx q b A.maxSupp + 1))
    (hren_or : (elemBlockIdx q b A.maxSupp = 0 ∨
        hasRenewalAt q b lam (elemBlockIdx q b A.maxSupp)) ∨
      (elemBlockIdx q b A.maxSupp = 0 ∨
        hasRenewalAt q b mu (elemBlockIdx q b A.maxSupp))) :
    ⟪cylSlaterFock q γ mu, (A.toEnd q γ (cylSlaterCore q γ lam) : CylFockSpace q γ)⟫_ℂ = 0 ∧
      ∀ {B : LocalObs}, A.maxSupp < B.minSupp →
        A.createList.length = A.annihilList.length →
        A.createList.sum = A.annihilList.sum →
        ⟪cylSlaterFock q γ mu,
          ((A.toEnd q γ * B.toEnd q γ) (cylSlaterCore q γ lam) : CylFockSpace q γ)⟫_ℂ = 0 := by
  have hN1 : 1 ≤ N := by rcases Nat.eq_zero_or_pos N with rfl | h; · simp at hAN
                         exact h
  set kA := elemBlockIdx q b A.maxSupp
  have hkA_lt : kA < N := elemBlockIdx_lt (q := q) hN1 b A.maxSupp
  have hkA_lo : elemBound q b kA ≤ A.maxSupp := elemBound_elemBlockIdx_le (q := q) b A.maxSupp
  have hroot_gt : A.maxSupp < rootPart q N b ⟨kA, hkA_lt⟩ := by
    rw [elemBound_of_pos_le q b (by omega) (by omega)] at hdesert
    have hidx : (⟨kA + 1 - 1, by omega⟩ : Fin N) = ⟨kA, hkA_lt⟩ := Fin.ext (by simp)
    rw [hidx] at hdesert
    rw [rootPart_apply]; dsimp only
    have hmul : q * (kA + 1) = q * kA + q := by ring
    omega
  have hdesert_prop : ∀ {p : OrdPartition N} (hp : p ⪯ rootPart q N b),
      (kA = 0 ∨ hasRenewalAt q b p kA) →
      (∀ i : Fin N, p i ≤ A.maxSupp ↔ i.1 < kA) ∧
      p.occ A.maxSupp = 0 ∧
      ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ i.1 < kA), p i =
        ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ i.1 < kA), rootPart q N b i := by
    intro p hp hr
    rcases hr with hk0 | hren
    · have hr0 : A.maxSupp < rootPart q N b ⟨0, hN1⟩ := by
        have heq0 : (⟨kA, hkA_lt⟩ : Fin N) = ⟨0, hN1⟩ := Fin.ext hk0
        rwa [heq0] at hroot_gt
      have hp_all : ∀ i : Fin N, rootPart q N b ⟨0, hN1⟩ ≤ p i := fun i ↦ by
        have h0 := domLE_headVal_le hp
        rw [(rootPart q N b).headVal_of_pos hN1, p.headVal_of_pos hN1] at h0
        exact h0.trans (p.monotone (Fin.mk_le_mk.mpr (Nat.zero_le i.1)))
      refine ⟨fun i ↦ by have := hp_all i; simp [hk0]; omega, ?_, by simp [hk0]⟩
      rw [OrdPartition.occ_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro i _; have := hp_all i; omega
    · obtain ⟨hk1, hkN', b₁, b₂, p₁, p₂, hp₁, hp₂, hb_eq, hp_eq⟩ := id hren
      have hS : q * kA + b₁.lastVal = elemBound q b kA := by
        rw [b₁.lastVal_of_pos hk1, elemBound_of_pos_le q b hk1 hkN'.le]
        have hb_k1 := congrArg (fun x : OrdPartition N ↦ x ⟨kA - 1, by omega⟩) hb_eq
        simp only [OrdPartition.cast_apply] at hb_k1
        rw [bConcat_apply_lt _ _ (show (Fin.cast (by omega) (⟨kA - 1, by omega⟩ : Fin N)).1 < kA
          by simp; omega)] at hb_k1
        rw [hb_k1]; rfl
      have hp2_ge : ∀ j : Fin (N - kA), A.maxSupp < q * kA + b₁.lastVal + p₂ j := by
        intro j
        have hpos_sub : 0 < N - kA := by omega
        have h0 := domLE_headVal_le hp₂
        rw [(rootPart q (N - kA) b₂).headVal_of_pos hpos_sub, p₂.headVal_of_pos hpos_sub] at h0
        have hr2 : rootPart q (N - kA) b₂ ⟨0, hpos_sub⟩ = b₂ ⟨0, hpos_sub⟩ := by
          simp [rootPart_apply]
        rw [hr2] at h0
        have hp2_0 : b₂ ⟨0, hpos_sub⟩ ≤ p₂ j :=
          h0.trans (p₂.monotone (Fin.mk_le_mk.mpr (Nat.zero_le j.1)))
        have hb_kA : b ⟨kA, hkA_lt⟩ = b₁.lastVal + b₂ ⟨0, hpos_sub⟩ := by
          have hbk := congrArg (fun x : OrdPartition N ↦ x ⟨kA, hkA_lt⟩) hb_eq
          simp only [OrdPartition.cast_apply] at hbk
          rw [bConcat_apply_ge _ _ (show kA ≤ (Fin.cast (by omega) (⟨kA, hkA_lt⟩ : Fin N)).1
            by simp)] at hbk
          exact hbk.trans (congrArg (b₁.lastVal + ·) (congrArg b₂ (Fin.ext (by simp))))
        have hr_kA : rootPart q N b ⟨kA, hkA_lt⟩ = q * kA + (b₁.lastVal + b₂ ⟨0, hpos_sub⟩) := by
          rw [rootPart_apply, hb_kA]
        omega
      have hp_lt_eq : ∀ (i : Fin N) (hi : i.1 < kA), p i = p₁ ⟨i.1, hi⟩ := fun i hi ↦ by
        have hp_i := congrArg (fun x : OrdPartition N ↦ x i) hp_eq
        simp only [OrdPartition.cast_apply] at hp_i
        rw [partConcat_apply_lt _ _ _ _ _ (show (Fin.cast (by omega) i).1 < kA by simpa using hi)]
          at hp_i
        exact hp_i
      have hp_ge_eq : ∀ (i : Fin N) (hge : kA ≤ i.1),
          p i = q * kA + b₁.lastVal + p₂ ⟨i.1 - kA, by omega⟩ := fun i hge ↦ by
        have hp_i := congrArg (fun x : OrdPartition N ↦ x i) hp_eq
        simp only [OrdPartition.cast_apply] at hp_i
        rw [partConcat_apply_ge _ _ _ _ _ (show kA ≤ (Fin.cast (by omega) i).1 by simpa using hge)]
          at hp_i
        exact hp_i
      have hiff : ∀ i : Fin N, p i ≤ A.maxSupp ↔ i.1 < kA := fun i ↦ by
        by_cases hi : i.1 < kA
        · have hlt := domLE_rootPart_lt hq hp₁ ⟨i.1, hi⟩
          rw [hS, ← hp_lt_eq i hi] at hlt; simp [hi]; omega
        · have hgt := hp2_ge ⟨i.1 - kA, by omega⟩
          rw [← hp_ge_eq i (not_lt.mp hi)] at hgt; simp [hi]; omega
      have hocc0 : p.occ A.maxSupp = 0 := by
        rw [OrdPartition.occ_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro i _
        by_cases hi : i.1 < kA
        · have hlt := domLE_rootPart_lt hq hp₁ ⟨i.1, hi⟩
          rw [hS, ← hp_lt_eq i hi] at hlt; omega
        · have hgt := hp2_ge ⟨i.1 - kA, by omega⟩
          rw [← hp_ge_eq i (not_lt.mp hi)] at hgt; omega
      exact ⟨hiff, hocc0, (hasRenewalAt_iff_prefixSum_eq hp hk1 hkN').mp hren⟩
  have hgeneral_zero : ∀ (X Y : List ℕ),
      (A.maxSupp ∈ X ∨ A.maxSupp ∈ Y) →
      (∑ k ∈ Finset.range (A.maxSupp + 1), X.count k =
        ∑ k ∈ Finset.range (A.maxSupp + 1), Y.count k) →
      (∑ k ∈ Finset.range (A.maxSupp + 1), k * X.count k =
        ∑ k ∈ Finset.range (A.maxSupp + 1), k * Y.count k) →
      ⟪cylSlaterFock q γ mu,
        ((cylCreateList q γ X * cylAnnihilList q γ Y) (cylSlaterCore q γ lam) :
          CylFockSpace q γ)⟫_ℂ = 0 := by
    intro X Y hmem hcnt_XY hsum_XY
    by_contra hne
    obtain ⟨_, hocc, _⟩ := inner_cylSlaterFock_word_ne_zero γ hne
    have hp_low : ∀ (p : OrdPartition N),
        (Finset.univ.filter fun i : Fin N ↦ p i ≤ A.maxSupp).card =
          ∑ k ∈ Finset.range (A.maxSupp + 1), p.occ k ∧
        (∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ p i ≤ A.maxSupp), p i) =
          ∑ k ∈ Finset.range (A.maxSupp + 1), k * p.occ k := by
      intro p
      simp only [OrdPartition.occ_def, Finset.card_filter]
      refine ⟨?_, ?_⟩
      · rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ ↦ by
          by_cases hi : p i ≤ A.maxSupp
          · simp only [hi, ↓reduceIte]; rw [Finset.sum_ite_eq]
            simp [Finset.mem_range.mpr (Nat.lt_succ_of_le hi)]
          · simp only [hi, ↓reduceIte]; symm; refine Finset.sum_eq_zero fun k hk ↦ ?_
            have := Finset.mem_range.mp hk; simp [show p i ≠ k by omega]
      · simp_rw [Finset.mul_sum]; rw [Finset.sum_comm, Finset.sum_filter]
        exact Finset.sum_congr rfl fun i _ ↦ by
          by_cases hi : p i ≤ A.maxSupp
          · simp only [hi, ↓reduceIte]
            have h1 : ∑ k ∈ Finset.range (A.maxSupp + 1), k * (if p i = k then 1 else 0) =
                ∑ k ∈ Finset.range (A.maxSupp + 1), if p i = k then k else 0 :=
              Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> simp
            rw [h1, Finset.sum_ite_eq]; simp [Finset.mem_range.mpr (Nat.lt_succ_of_le hi)]
          · simp only [hi, ↓reduceIte]; symm; refine Finset.sum_eq_zero fun k hk ↦ ?_
            have := Finset.mem_range.mp hk; simp [show p i ≠ k by omega]
    have hpt1 : ∑ k ∈ Finset.range (A.maxSupp + 1), (mu.occ k + Y.count k) =
        ∑ k ∈ Finset.range (A.maxSupp + 1), (lam.occ k + X.count k) :=
      Finset.sum_congr rfl fun k _ ↦ by have := hocc k; omega
    have hpt2 : ∑ k ∈ Finset.range (A.maxSupp + 1), k * (mu.occ k + Y.count k) =
        ∑ k ∈ Finset.range (A.maxSupp + 1), k * (lam.occ k + X.count k) :=
      Finset.sum_congr rfl fun k _ ↦ congrArg (k * ·) (by have := hocc k; omega)
    simp_rw [mul_add] at hpt2
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← (hp_low mu).1, ← (hp_low lam).1,
      hcnt_XY] at hpt1
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← (hp_low mu).2, ← (hp_low lam).2,
      hsum_XY] at hpt2
    have hc_eq := Nat.add_right_cancel hpt1
    have hs_eq := Nat.add_right_cancel hpt2
    have hlow_filter : ∀ (p : OrdPartition N),
        (Finset.univ.filter fun i : Fin N ↦ p i ≤ A.maxSupp).card = kA →
        Finset.univ.filter (fun i : Fin N ↦ p i ≤ A.maxSupp) =
          Finset.univ.filter (fun i : Fin N ↦ i.1 < kA) := by
      intro p hcard_p
      obtain ⟨L, hL_def⟩ :
          ∃ s, s = Finset.univ.filter fun i : Fin N ↦ p i ≤ A.maxSupp := ⟨_, rfl⟩
      rw [← hL_def] at hcard_p ⊢
      by_cases hk0 : kA = 0
      · rw [hk0] at hcard_p ⊢
        rw [Finset.card_eq_zero.mp hcard_p]; ext i; simp
      · have hne_L : L.Nonempty := Finset.card_pos.mp (by omega)
        obtain ⟨i₁, hi₁_def⟩ : ∃ x, x = L.max' hne_L := ⟨_, rfl⟩
        have hL_eq : L = Finset.Iic i₁ := by
          ext j; rw [hL_def]
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iic]
          exact ⟨fun hj ↦ hi₁_def ▸ Finset.le_max' L j
              (by rw [hL_def]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩),
            fun hj ↦ by
              have hm : i₁ ∈ L := hi₁_def ▸ Finset.max'_mem L hne_L
              rw [hL_def] at hm
              exact (p.monotone hj).trans (Finset.mem_filter.mp hm).2⟩
        have hc_i₁ : L.card = i₁.1 + 1 := by rw [hL_eq, Fin.card_Iic]
        have hi₁_eq : i₁.1 + 1 = kA := hc_i₁.symm.trans hcard_p
        rw [hL_eq]; ext j
        simp only [Finset.mem_Iic, Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def]
        omega
    have hcard_kA : (Finset.univ.filter fun i : Fin N ↦ i.1 < kA).card = kA := by
      have hb1 : (Finset.univ.filter fun i : Fin N ↦ i.1 < kA).card =
          (Finset.univ : Finset (Fin kA)).card :=
        Finset.card_bij (fun i hi ↦ ⟨i.1, (Finset.mem_filter.mp hi).2⟩)
          (fun _ _ ↦ Finset.mem_univ _)
          (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
          (fun j _ ↦ ⟨⟨j.1, j.isLt.trans hkA_lt⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩)
      rw [hb1, Finset.card_univ, Fintype.card_fin]
    have hboth_occ0 : lam.occ A.maxSupp = 0 ∧ mu.occ A.maxSupp = 0 := by
      rcases hren_or with hr_l | hr_m
      · obtain ⟨hiff_l, hocc_l0, hpre_l⟩ := hdesert_prop hlam hr_l
        have hfl : Finset.univ.filter (fun i : Fin N ↦ lam i ≤ A.maxSupp) =
            Finset.univ.filter (fun i : Fin N ↦ i.1 < kA) := by ext i; simp [hiff_l i]
        have hfm := hlow_filter mu (hc_eq.trans (hfl ▸ hcard_kA))
        rw [hfl, hfm, hpre_l] at hs_eq
        have hr_m : kA = 0 ∨ hasRenewalAt q b mu kA := by
          by_cases hk0 : kA = 0
          · exact Or.inl hk0
          · exact Or.inr ((hasRenewalAt_iff_prefixSum_eq hmu (by omega) hkA_lt).mpr hs_eq)
        exact ⟨hocc_l0, (hdesert_prop hmu hr_m).2.1⟩
      · obtain ⟨hiff_m, hocc_m0, hpre_m⟩ := hdesert_prop hmu hr_m
        have hfm : Finset.univ.filter (fun i : Fin N ↦ mu i ≤ A.maxSupp) =
            Finset.univ.filter (fun i : Fin N ↦ i.1 < kA) := by ext i; simp [hiff_m i]
        have hfl := hlow_filter lam (hc_eq.symm.trans (hfm ▸ hcard_kA))
        rw [hfm, hfl, hpre_m] at hs_eq
        have hr_l : kA = 0 ∨ hasRenewalAt q b lam kA := by
          by_cases hk0 : kA = 0
          · exact Or.inl hk0
          · exact Or.inr ((hasRenewalAt_iff_prefixSum_eq hlam (by omega) hkA_lt).mpr hs_eq.symm)
        exact ⟨(hdesert_prop hlam hr_l).2.1, hocc_m0⟩
    have hm_a := hocc A.maxSupp
    rcases hmem with hx | hy
    · have := List.count_pos_iff.mpr hx; omega
    · have := List.count_pos_iff.mpr hy; omega
  have hlist_range : ∀ (L : List ℕ), (∀ x ∈ L, x ≤ A.maxSupp) →
      (∑ k ∈ Finset.range (A.maxSupp + 1), L.count k = L.length) ∧
      (∑ k ∈ Finset.range (A.maxSupp + 1), k * L.count k = L.sum) := by
    intro L; induction L with
    | nil => intro _; simp
    | cons x xs ih =>
      intro hL
      have hx := hL x List.mem_cons_self
      obtain ⟨ih1, ih2⟩ := ih fun y hy ↦ hL y (List.mem_cons_of_mem x hy)
      have hc_eq : ∀ k, (x :: xs).count k = xs.count k + if k = x then 1 else 0 := fun k ↦ by
        by_cases hkx : k = x
        · subst hkx; simp [List.count_cons_self]
        · rw [List.count_cons_of_ne (Ne.symm hkx)]; simp [hkx]
      refine ⟨?_, ?_⟩
      · simp_rw [hc_eq]; rw [Finset.sum_add_distrib, ih1, Finset.sum_ite_eq']
        simp [Finset.mem_range.mpr (Nat.lt_succ_of_le hx), List.length_cons]
      · have hm_eq : ∀ k, k * (x :: xs).count k = k * xs.count k + if k = x then x else 0 :=
          fun k ↦ by rw [hc_eq]; split_ifs with hkx <;> [subst hkx; skip] <;> ring
        simp_rw [hm_eq]; rw [Finset.sum_add_distrib, ih2, Finset.sum_ite_eq']
        simp [Finset.mem_range.mpr (Nat.lt_succ_of_le hx), List.sum_cons]
        omega
  have hA_mem : A.maxSupp ∈ A.createList ∨ A.maxSupp ∈ A.annihilList := by
    have hm := A.maxSupp_mem
    rw [LocalObs.supp_def, Finset.mem_union, List.mem_toFinset, List.mem_toFinset] at hm
    exact hm
  have hAX_r := hlist_range A.createList fun x hx ↦ A.le_maxSupp_of_mem_create hx
  have hAY_r := hlist_range A.annihilList fun x hx ↦ A.le_maxSupp_of_mem_annihil hx
  refine ⟨?_, fun {B} hsep hlenA hsumA ↦ ?_⟩
  · rw [LocalObs.toEnd_def]
    by_cases hneut : A.createList.length = A.annihilList.length ∧
        A.createList.sum = A.annihilList.sum
    · exact hgeneral_zero A.createList A.annihilList hA_mem
        (hAX_r.1.trans (hneut.1.trans hAY_r.1.symm))
        (hAX_r.2.trans (hneut.2.trans hAY_r.2.symm))
    · by_contra hne
      obtain ⟨htot_l, hocc, _⟩ := inner_cylSlaterFock_word_ne_zero γ hne
      have hlen_eq : A.createList.length = A.annihilList.length := by omega
      let M_all : ℕ := (A.maxSupp + 1) + max (mu.lastVal + 1) (lam.lastVal + 1)
      have hwt_p : ∀ (p : OrdPartition N), (∀ i : Fin N, p i < M_all) →
          ∑ k ∈ Finset.range M_all, k * p.occ k = p.weight := by
        intro p hpM
        simp only [OrdPartition.occ_def, Finset.card_filter, Finset.mul_sum,
          OrdPartition.weight_def]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ ↦ by
          have h1 : ∑ k ∈ Finset.range M_all, k * (if p i = k then 1 else 0) =
              ∑ k ∈ Finset.range M_all, if p i = k then k else 0 :=
            Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> simp
          rw [h1, Finset.sum_ite_eq]; simp [Finset.mem_range.mpr (hpM i)]
      have hwt_L : ∀ (L : List ℕ), (∀ x ∈ L, x ≤ A.maxSupp) →
          ∑ k ∈ Finset.range M_all, k * L.count k = L.sum := by
        intro L hL
        have hsub : Finset.range (A.maxSupp + 1) ⊆ Finset.range M_all :=
          Finset.range_mono (by dsimp [M_all]; omega)
        rw [← Finset.sum_subset hsub fun k _ hk ↦ by
          have hk' : A.maxSupp < k := by simp at hk; omega
          have hc0 : L.count k = 0 := List.count_eq_zero.mpr fun hm ↦ by have := hL k hm; omega
          simp [hc0]]
        exact (hlist_range L hL).2
      have hpt_w : ∑ k ∈ Finset.range M_all, k * (mu.occ k + A.annihilList.count k) =
          ∑ k ∈ Finset.range M_all, k * (lam.occ k + A.createList.count k) :=
        Finset.sum_congr rfl fun k _ ↦ congrArg (k * ·) (by have := hocc k; omega)
      simp_rw [mul_add] at hpt_w
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
        hwt_p mu (fun i ↦ by have := mu.le_lastVal i; dsimp [M_all]; omega),
        hwt_p lam (fun i ↦ by have := lam.le_lastVal i; dsimp [M_all]; omega),
        hwt_L A.createList (fun x hx ↦ A.le_maxSupp_of_mem_create hx),
        hwt_L A.annihilList (fun x hx ↦ A.le_maxSupp_of_mem_annihil hx),
        hmu.1, hlam.1] at hpt_w
      exact hneut ⟨hlen_eq, by omega⟩
  · rw [LocalObs.toEnd_mul_apply_of_sep q γ hsep, Submodule.coe_smul, inner_smul_right]
    have hBX0 : ∀ k ∈ Finset.range (A.maxSupp + 1), B.createList.count k = 0 := fun k hk ↦
      List.count_eq_zero.mpr fun hm ↦ by
        have := Finset.mem_range.mp hk
        have := B.minSupp_le_of_mem_create hm
        omega
    have hBY0 : ∀ k ∈ Finset.range (A.maxSupp + 1), B.annihilList.count k = 0 := fun k hk ↦
      List.count_eq_zero.mpr fun hm ↦ by
        have := Finset.mem_range.mp hk
        have := B.minSupp_le_of_mem_annihil hm
        omega
    have hBXm0 : ∑ k ∈ Finset.range (A.maxSupp + 1), k * B.createList.count k = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by rw [hBX0 k hk, mul_zero]
    have hBYm0 : ∑ k ∈ Finset.range (A.maxSupp + 1), k * B.annihilList.count k = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by rw [hBY0 k hk, mul_zero]
    rw [hgeneral_zero (B.createList ++ A.createList) (A.annihilList ++ B.annihilList)
      (by rcases hA_mem with hx | hy
          · exact Or.inl (List.mem_append_right _ hx)
          · exact Or.inr (List.mem_append_left _ hy))
      (by simp only [List.count_append]
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
            Finset.sum_eq_zero hBX0, zero_add, Finset.sum_eq_zero hBY0, add_zero,
            hAX_r.1, hAY_r.1, hlenA])
      (by simp only [List.count_append, mul_add]
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
            hBXm0, zero_add, hBYm0, add_zero, hAX_r.2, hAY_r.2, hsumA]),
      mul_zero]

end Lemma44SelectionRules

end Papers.arxiv_2601_12165

end
