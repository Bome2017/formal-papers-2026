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

public import Papers.arxiv_2601_12165.ClusteringSwitching

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Renewal Conditioning Orthogonality and Shifted Sub-Wavefunction Word Bounds

Conditioning infrastructure for Proposition 4.6 (`prop:exponential clustering truncated`,
`FQHS_as_MPS_Arxiv.tex`, lines 1983--2020):
- `canonicalSeg_hasBoundaryAt_iff_hasRenewalAt`: renewal boundaries of `canonicalSeg` coincide
  with partition renewal points `hasRenewalAt`.
- `hasRenewalAt_iff_of_inner_A_ne_zero`, `hasRenewalAt_iff_of_inner_B_ne_zero`: single-observable
  renewal preservation above `A.maxSupp` and below `B.minSupp`.
- `inner_segWavefn_A_eq_zero_of_boundary_ne`, `inner_segWavefn_B_eq_zero_of_boundary_ne`,
  `inner_segWavefn_AB_eq_zero_of_boundary_ne`, `inner_segWavefn_A_and_AB_eq_zero_of_kA_desert`:
  cross-boundary vanishing between segmented states `cylSegWavefn`.
- `norm_word_shift_sum_segWavefn_le`, `norm_word_sum_segWavefn_le`: Lemma 4.2 word-norm bounds on
  orbital-shifted sub-sums of `cylSegWavefn` (bounding `|f_A(n)|` & `|f_B(m)|` on `L2016`--`2017`).
-/

public noncomputable section

namespace Papers.arxiv_2601_12165

open InnerProductSpace
open scoped ComplexConjugate

/-! ### 1. Canonical Segmentation Boundaries vs Partition Renewal Points -/

section CanonicalSegRenewals

private lemma prefixSum_partConcat_eq {q M N₁ N₂ : ℕ} (hN : N₁ + N₂ = M) {t : ℕ} (ht : t ≤ N₁)
    (b₁ : OrdPartition N₁) (b₂ : OrdPartition N₂) (mu₁ : OrdPartition N₁)
    (mu₂ : OrdPartition N₂) (h₁ : mu₁ ⪯ rootPart q N₁ b₁) :
    ∑ j ∈ Finset.univ.filter (fun j : Fin M ↦ j.1 < t), (partConcat q b₁ mu₁ mu₂ h₁).cast hN j =
      ∑ j ∈ Finset.univ.filter (fun j : Fin N₁ ↦ j.1 < t), mu₁ j ∧
    ∑ j ∈ Finset.univ.filter (fun j : Fin M ↦ j.1 < t),
        rootPart q M ((bConcat b₁ b₂).cast hN) j =
      ∑ j ∈ Finset.univ.filter (fun j : Fin N₁ ↦ j.1 < t), rootPart q N₁ b₁ j := by
  have hcast_sum : ∀ {A : ℕ} {k : ℕ} (hk : k ≤ A) (f : Fin A → ℕ),
      ∑ j ∈ Finset.univ.filter (fun j : Fin A ↦ j.1 < k), f j =
        ∑ j : Fin k, f (Fin.castLE hk j) := fun hk f ↦ by
    symm
    refine Finset.sum_bij (fun j _ ↦ Fin.castLE hk j)
      (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩)
      (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
      (fun i hi ↦ ⟨⟨i.1, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      fun _ _ ↦ rfl
  rw [hcast_sum (ht.trans (by omega)), hcast_sum ht,
    hcast_sum (ht.trans (by omega)), hcast_sum ht]
  exact ⟨Finset.sum_congr rfl fun j _ ↦ by
      rw [OrdPartition.cast_apply, partConcat_apply_lt _ _ _ _ _ (by simp; omega)]
      exact congrArg mu₁ (Fin.ext (by simp)),
    Finset.sum_congr rfl fun j _ ↦ by
      simp only [rootPart_apply, OrdPartition.cast_apply]
      rw [bConcat_apply_lt _ _ (by simp; omega)]; rfl⟩

private lemma prefixSum_partConcat_ge {q M N₁ N₂ : ℕ} (hN : N₁ + N₂ = M) {r : ℕ}
    (hr1 : N₁ ≤ r) (hrM : r ≤ M)
    (b₁ : OrdPartition N₁) (b₂ : OrdPartition N₂) (mu₁ : OrdPartition N₁)
    (mu₂ : OrdPartition N₂) (h₁ : mu₁ ⪯ rootPart q N₁ b₁) :
    (∑ j ∈ Finset.univ.filter (fun j : Fin M ↦ j.1 < r),
        (partConcat q b₁ mu₁ mu₂ h₁).cast hN j =
      ∑ j ∈ Finset.univ.filter (fun j : Fin M ↦ j.1 < r),
        rootPart q M ((bConcat b₁ b₂).cast hN) j) ↔
    (∑ j ∈ Finset.univ.filter (fun j : Fin N₂ ↦ j.1 < r - N₁), mu₂ j =
      ∑ j ∈ Finset.univ.filter (fun j : Fin N₂ ↦ j.1 < r - N₁), rootPart q N₂ b₂ j) := by
  subst hN
  let C := q * N₁ + b₁.lastVal
  have hcast_id : ∀ (p : OrdPartition (N₁ + N₂)), p.cast rfl = p := fun _ ↦ by ext; rfl
  rw [hcast_id, hcast_id, rootPart_bConcat]
  have hsplit : ∀ (m1 : OrdPartition N₁) (m2 : OrdPartition N₂) (hm1 : m1 ⪯ rootPart q N₁ b₁),
      ∑ j ∈ Finset.univ.filter (fun j : Fin (N₁ + N₂) ↦ j.1 < r), partConcat q b₁ m1 m2 hm1 j =
        m1.weight + (r - N₁) * C +
          ∑ j ∈ Finset.univ.filter (fun j : Fin N₂ ↦ j.1 < r - N₁), m2 j := by
    intro m1 m2 hm1
    rw [Finset.sum_filter, Fin.sum_univ_add]
    have hL : (∑ i : Fin N₁, if (Fin.castAdd N₂ i).1 < r then
          partConcat q b₁ m1 m2 hm1 (Fin.castAdd N₂ i) else 0) = m1.weight := by
      rw [OrdPartition.weight_def]
      exact Finset.sum_congr rfl fun i _ ↦ by
        have hi : (Fin.castAdd N₂ i).1 < r := by simp; omega
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hi h,
          partConcat_apply_lt _ _ _ _ _ (Fin.castAdd_lt N₂ i)]
        rfl
    have hR : (∑ j : Fin N₂, if (Fin.natAdd N₁ j).1 < r then
          partConcat q b₁ m1 m2 hm1 (Fin.natAdd N₁ j) else 0) =
        (r - N₁) * C + ∑ j ∈ Finset.univ.filter (fun j : Fin N₂ ↦ j.1 < r - N₁), m2 j := by
      have hterm : ∀ j : Fin N₂,
          (if (Fin.natAdd N₁ j).1 < r then
            partConcat q b₁ m1 m2 hm1 (Fin.natAdd N₁ j) else 0) =
          (if j.1 < r - N₁ then C else 0) + (if j.1 < r - N₁ then m2 j else 0) := fun j ↦ by
        by_cases hj : j.1 < r - N₁
        · have hj' : (Fin.natAdd N₁ j).1 < r := by simp [Fin.natAdd]; omega
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hj' h,
            ite_eq_left_iff.mpr fun h ↦ absurd hj h,
            ite_eq_left_iff.mpr fun h ↦ absurd hj h,
            partConcat_apply_ge _ _ _ _ _ (Nat.le_add_right N₁ j.1)]
          exact congrArg (C + m2 ·) (Fin.ext (by simp [Fin.natAdd]))
        · have hj' : ¬ (Fin.natAdd N₁ j).1 < r := by simp [Fin.natAdd]; omega
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hj',
            ite_eq_right_iff.mpr fun h ↦ absurd h hj,
            ite_eq_right_iff.mpr fun h ↦ absurd h hj, add_zero]
      simp_rw [hterm]
      rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter, Finset.sum_const,
        smul_eq_mul]
      have hcard : (Finset.univ.filter fun j : Fin N₂ ↦ j.1 < r - N₁).card = r - N₁ := by
        have hb : (Finset.univ.filter fun j : Fin N₂ ↦ j.1 < r - N₁).card =
            (Finset.univ : Finset (Fin (r - N₁))).card :=
          Finset.card_bij (fun j hj ↦ ⟨j.1, (Finset.mem_filter.mp hj).2⟩)
            (fun _ _ ↦ Finset.mem_univ _)
            (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
            (fun k _ ↦ ⟨⟨k.1, by omega⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.isLt⟩, rfl⟩)
        rw [hb, Finset.card_univ, Fintype.card_fin]
      rw [hcard]
    rw [hL, hR, add_assoc]
  rw [hsplit mu₁ mu₂ h₁, hsplit (rootPart q N₁ b₁) (rootPart q N₂ b₂) (domLE_refl _), h₁.1]
  omega

/-- Interior renewal boundaries `1 ≤ r < N` of `canonicalSeg q hN b hmu` coincide with partition
renewal points `hasRenewalAt q b mu r`. -/
theorem canonicalSeg_hasBoundaryAt_iff_hasRenewalAt {q N r : ℕ} (hN : 1 ≤ N)
    {b mu : OrdPartition N} (hmu : mu ⪯ rootPart q N b) (hr1 : 1 ≤ r) (hrN : r < N) :
    (canonicalSeg q hN b hmu).hasBoundaryAt r ↔ hasRenewalAt q b mu r := by
  suffices hall : ∀ {M : ℕ} {b' mu' : OrdPartition M} {Ns : List ℕ}
      (hd : IrredDecomp q b' mu' Ns) (s : Segmentation M) (_hs : s.parts = Ns)
      {k : ℕ} (_hk1 : 1 ≤ k) (_hkM : k < M),
      s.hasBoundaryAt k ↔ hasRenewalAt q b' mu' k by
    exact hall ((irredDecomp_iff_eq_canonicalSeg hN hmu _).mpr rfl) _ rfl hr1 hrN
  intro M b' mu' Ns hd
  induction hd with
  | @single M' hM' b' mu' hdom hirr =>
    intro s hs k hk1 hkM
    have hs_eq : s = Segmentation.single M' hM' := Segmentation.ext hs
    rw [hs_eq]
    exact ⟨fun hb ↦ absurd hb (Segmentation.not_hasBoundaryAt_single hM' hk1 hkM),
      fun hren ↦ absurd hren (hirr k)⟩
  | @cons M' N₁ N₂ hNeq hN₁ hN₂ b' mu' b₁ mu₁ b₂ mu₂ h₁ hirr₁ hb hmu_eq Ns₂ hrest ih =>
    intro s hs k hk1 hkM
    have hdom' : mu' ⪯ rootPart q M' b' :=
      (IrredDecomp.cons hNeq hN₁ hN₂ b' mu' b₁ mu₁ b₂ mu₂ h₁ hirr₁ hb hmu_eq hrest).parts_spec.2
    let s₂ : Segmentation N₂ := ⟨Ns₂, hrest.parts_spec.1.1, hrest.parts_spec.1.2⟩
    have hs_eq : s = ((Segmentation.single N₁ hN₁).append s₂).cast hNeq :=
      Segmentation.ext (by simp [hs, s₂])
    rw [hs_eq, Segmentation.hasBoundaryAt_cast]
    rcases lt_trichotomy k N₁ with hlt | rfl | hgt
    · rw [Segmentation.hasBoundaryAt_append_le _ _ hlt.le]
      refine ⟨fun hb ↦ absurd hb (Segmentation.not_hasBoundaryAt_single hN₁ hk1 hlt), fun hren ↦ ?_⟩
      have hpre := (hasRenewalAt_iff_prefixSum_eq hdom' hk1 hkM).mp hren
      have hp := prefixSum_partConcat_eq hNeq hlt.le b₁ b₂ mu₁ mu₂ h₁
      rw [hmu_eq, hb, hp.1, hp.2] at hpre
      exact False.elim (hirr₁ k ((hasRenewalAt_iff_prefixSum_eq h₁ hk1 hlt).mpr hpre))
    · rw [Segmentation.hasBoundaryAt_append_ge _ _ le_rfl (by omega), Nat.sub_self,
        hasRenewalAt_iff_prefixSum_eq hdom' hk1 hkM, hmu_eq, hb,
        prefixSum_partConcat_ge hNeq le_rfl hkM.le b₁ b₂ mu₁ mu₂ h₁, Nat.sub_self]
      exact ⟨fun _ ↦ by simp, fun _ ↦ s₂.hasBoundaryAt_zero⟩
    · rw [Segmentation.hasBoundaryAt_append_ge _ _ hgt.le (by omega),
        ih s₂ rfl (by omega) (by omega),
        hasRenewalAt_iff_prefixSum_eq hrest.parts_spec.2 (by omega) (by omega),
        hasRenewalAt_iff_prefixSum_eq hdom' hk1 hkM, hmu_eq, hb]
      exact (prefixSum_partConcat_ge hNeq hgt.le hkM.le b₁ b₂ mu₁ mu₂ h₁).symm

end CanonicalSegRenewals

/-! ### 2. Single-Observable Renewal Preservation & Cross-Boundary Vanishing -/

section CrossBoundaryVanishing

/-- Single-observable `A` preserves all renewal boundaries strictly above `A.maxSupp`. -/
theorem hasRenewalAt_iff_of_inner_A_ne_zero {q N r : ℕ} (hq : 1 ≤ q) (γ : ℝ) [Fact (0 < γ)]
    (b : OrdPartition N) {lam mu : OrdPartition N}
    (hlam : lam ⪯ rootPart q N b) (hmu : mu ⪯ rootPart q N b)
    (hr1 : 1 ≤ r) (hrN : r < N) {A : LocalObs} (hAr : A.maxSupp < elemBound q b r)
    (hne : ⟪cylSlaterFock q γ mu,
      (A.toEnd q γ (cylSlaterCore q γ lam) : CylFockSpace q γ)⟫_ℂ ≠ 0) :
    hasRenewalAt q b lam r ↔ hasRenewalAt q b mu r := by
  rw [LocalObs.toEnd_def] at hne
  obtain ⟨_, hocc, _⟩ := inner_cylSlaterFock_word_ne_zero γ hne
  set T := elemBound q b r
  let M_top : ℕ := T + max (mu.lastVal + 1) (lam.lastVal + 1)
  have hp_hi : ∀ (p : OrdPartition N), (∀ i : Fin N, p i < M_top) →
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
    · simp_rw [Finset.mul_sum]; rw [Finset.sum_comm, Finset.sum_filter]
      exact Finset.sum_congr rfl fun i _ ↦ by
        by_cases hi : T ≤ p i
        · simp only [hi, ↓reduceIte]
          have h1 : ∑ k ∈ Finset.Ico T M_top, k * (if p i = k then 1 else 0) =
              ∑ k ∈ Finset.Ico T M_top, if p i = k then k else 0 :=
            Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> simp
          rw [h1, Finset.sum_ite_eq]; simp [Finset.mem_Ico.mpr ⟨hi, hpM i⟩]
        · simp only [hi, ↓reduceIte]; symm; refine Finset.sum_eq_zero fun k hk ↦ ?_
          have := (Finset.mem_Ico.mp hk).1; simp [show p i ≠ k by omega]
  have hpt : ∀ k ∈ Finset.Ico T M_top, mu.occ k = lam.occ k := fun k hk ↦ by
    have hkT := (Finset.mem_Ico.mp hk).1
    have hX0 : A.createList.count k = 0 := List.count_eq_zero.mpr fun hm ↦ by
      have := A.le_maxSupp_of_mem_create hm; omega
    have hY0 : A.annihilList.count k = 0 := List.count_eq_zero.mpr fun hm ↦ by
      have := A.le_maxSupp_of_mem_annihil hm; omega
    have := hocc k; omega
  obtain ⟨hm_c, hm_s⟩ := hp_hi mu fun i ↦ by have := mu.le_lastVal i; dsimp [M_top]; omega
  obtain ⟨hl_c, hl_s⟩ := hp_hi lam fun i ↦ by have := lam.le_lastVal i; dsimp [M_top]; omega
  have hc_eq : (Finset.univ.filter fun i : Fin N ↦ T ≤ mu i).card =
      (Finset.univ.filter fun i : Fin N ↦ T ≤ lam i).card :=
    hm_c.trans ((Finset.sum_congr rfl hpt).trans hl_c.symm)
  have hs_eq : (∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ T ≤ mu i), mu i) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ T ≤ lam i), lam i :=
    hm_s.trans ((Finset.sum_congr rfl fun k hk ↦ congrArg (k * ·) (hpt k hk)).trans hl_s.symm)
  have htail_filter : ∀ (p : OrdPartition N),
      (Finset.univ.filter fun i : Fin N ↦ T ≤ p i).card = N - r →
      Finset.univ.filter (fun i : Fin N ↦ T ≤ p i) =
        Finset.univ.filter (fun i : Fin N ↦ r ≤ i.1) := by
    intro p hcard_p
    let U := Finset.univ.filter fun i : Fin N ↦ T ≤ p i
    change U.card = N - r at hcard_p
    change U = _
    have hne_U : U.Nonempty := Finset.card_pos.mp (by omega)
    let i₀ := U.min' hne_U
    have hU_eq : U = Finset.Ici i₀ := by
      ext j; simp only [U, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ici]
      exact ⟨fun hj ↦ Finset.min'_le U j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩),
        fun hj ↦ (Finset.mem_filter.mp (Finset.min'_mem U hne_U)).2.trans (p.monotone hj)⟩
    have hc_i₀ : U.card = N - i₀.1 := by rw [hU_eq, Fin.card_Ici]
    have hi₀_lt : i₀.1 < N := i₀.isLt
    have hi₀_eq : i₀.1 = r := by omega
    rw [hU_eq]; ext j
    simp only [Finset.mem_Ici, Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def, hi₀_eq]
  have hsuf_iff : ∀ {p : OrdPartition N} (hp : p ⪯ rootPart q N b),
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
  have hcard_r : (Finset.univ.filter fun i : Fin N ↦ r ≤ i.1).card = N - r := by
    have hf : (Finset.univ.filter fun i : Fin N ↦ r ≤ i.1) = Finset.Ici ⟨r, hrN⟩ := by
      ext i; simp [Fin.le_def]
    rw [hf, Fin.card_Ici]
  constructor
  · intro hren_l
    have hfl : Finset.univ.filter (fun i : Fin N ↦ T ≤ lam i) =
        Finset.univ.filter (fun i : Fin N ↦ r ≤ i.1) := by
      ext i; simp [T, elemBound_le_iff_renewal_le hq hlam hren_l i]
    have hfm := htail_filter mu (hc_eq.trans (hfl ▸ hcard_r))
    rw [hfm, hfl, (hsuf_iff hlam).mp hren_l] at hs_eq
    exact (hsuf_iff hmu).mpr hs_eq
  · intro hren_m
    have hfm : Finset.univ.filter (fun i : Fin N ↦ T ≤ mu i) =
        Finset.univ.filter (fun i : Fin N ↦ r ≤ i.1) := by
      ext i; simp [T, elemBound_le_iff_renewal_le hq hmu hren_m i]
    have hfl := htail_filter lam (hc_eq.symm.trans (hfm ▸ hcard_r))
    rw [hfm, hfl, (hsuf_iff hmu).mp hren_m] at hs_eq
    exact (hsuf_iff hlam).mpr hs_eq.symm

/-- Single-observable `B` preserves all renewal boundaries at or below `B.minSupp`. -/
theorem hasRenewalAt_iff_of_inner_B_ne_zero {q N r : ℕ} (hq : 1 ≤ q) (γ : ℝ) [Fact (0 < γ)]
    (b : OrdPartition N) {lam mu : OrdPartition N}
    (hlam : lam ⪯ rootPart q N b) (hmu : mu ⪯ rootPart q N b)
    (hr1 : 1 ≤ r) (hrN : r < N) {B : LocalObs} (hBr : elemBound q b r ≤ B.minSupp)
    (hne : ⟪cylSlaterFock q γ mu,
      (B.toEnd q γ (cylSlaterCore q γ lam) : CylFockSpace q γ)⟫_ℂ ≠ 0) :
    hasRenewalAt q b lam r ↔ hasRenewalAt q b mu r := by
  rw [LocalObs.toEnd_def] at hne
  obtain ⟨_, hocc, _⟩ := inner_cylSlaterFock_word_ne_zero γ hne
  set T := elemBound q b r
  have hp_lo : ∀ (p : OrdPartition N),
      (Finset.univ.filter fun i : Fin N ↦ p i < T).card =
        ∑ k ∈ Finset.range T, p.occ k ∧
      (∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ p i < T), p i) =
        ∑ k ∈ Finset.range T, k * p.occ k := by
    intro p
    simp only [OrdPartition.occ_def, Finset.card_filter]
    refine ⟨?_, ?_⟩
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ by
        by_cases hi : p i < T
        · simp only [hi, ↓reduceIte]; rw [Finset.sum_ite_eq]; simp [Finset.mem_range.mpr hi]
        · simp only [hi, ↓reduceIte]; symm; refine Finset.sum_eq_zero fun k hk ↦ ?_
          have := Finset.mem_range.mp hk; simp [show p i ≠ k by omega]
    · simp_rw [Finset.mul_sum]; rw [Finset.sum_comm, Finset.sum_filter]
      exact Finset.sum_congr rfl fun i _ ↦ by
        by_cases hi : p i < T
        · simp only [hi, ↓reduceIte]
          have h1 : ∑ k ∈ Finset.range T, k * (if p i = k then 1 else 0) =
              ∑ k ∈ Finset.range T, if p i = k then k else 0 :=
            Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> simp
          rw [h1, Finset.sum_ite_eq]; simp [Finset.mem_range.mpr hi]
        · simp only [hi, ↓reduceIte]; symm; refine Finset.sum_eq_zero fun k hk ↦ ?_
          have := Finset.mem_range.mp hk; simp [show p i ≠ k by omega]
  have hpt : ∀ k ∈ Finset.range T, mu.occ k = lam.occ k := fun k hk ↦ by
    have hkT := Finset.mem_range.mp hk
    have hX0 : B.createList.count k = 0 := List.count_eq_zero.mpr fun hm ↦ by
      have := B.minSupp_le_of_mem_create hm; omega
    have hY0 : B.annihilList.count k = 0 := List.count_eq_zero.mpr fun hm ↦ by
      have := B.minSupp_le_of_mem_annihil hm; omega
    have := hocc k; omega
  have hc_eq : (Finset.univ.filter fun i : Fin N ↦ mu i < T).card =
      (Finset.univ.filter fun i : Fin N ↦ lam i < T).card :=
    (hp_lo mu).1.trans ((Finset.sum_congr rfl hpt).trans (hp_lo lam).1.symm)
  have hs_eq : (∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ mu i < T), mu i) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ lam i < T), lam i :=
    (hp_lo mu).2.trans
      ((Finset.sum_congr rfl fun k hk ↦ congrArg (k * ·) (hpt k hk)).trans (hp_lo lam).2.symm)
  have hlow_filter : ∀ (p : OrdPartition N),
      (Finset.univ.filter fun i : Fin N ↦ p i < T).card = r →
      Finset.univ.filter (fun i : Fin N ↦ p i < T) =
        Finset.univ.filter (fun i : Fin N ↦ i.1 < r) := by
    intro p hcard_p
    let L := Finset.univ.filter fun i : Fin N ↦ p i < T
    change L.card = r at hcard_p
    change L = _
    have hne_L : L.Nonempty := Finset.card_pos.mp (by omega)
    let i₁ := L.max' hne_L
    have hL_eq : L = Finset.Iic i₁ := by
      ext j; simp only [L, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iic]
      exact ⟨fun hj ↦ Finset.le_max' L j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩),
        fun hj ↦ (p.monotone hj).trans_lt (Finset.mem_filter.mp (Finset.max'_mem L hne_L)).2⟩
    have hc_i₁ : L.card = i₁.1 + 1 := by rw [hL_eq, Fin.card_Iic]
    have hi₁_eq : i₁.1 + 1 = r := hc_i₁.symm.trans hcard_p
    rw [hL_eq]; ext j
    simp only [Finset.mem_Iic, Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def]; omega
  have hcard_r : (Finset.univ.filter fun i : Fin N ↦ i.1 < r).card = r := by
    have hb1 : (Finset.univ.filter fun i : Fin N ↦ i.1 < r).card =
        (Finset.univ : Finset (Fin r)).card :=
      Finset.card_bij (fun i hi ↦ ⟨i.1, (Finset.mem_filter.mp hi).2⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
        (fun j _ ↦ ⟨⟨j.1, j.isLt.trans hrN⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩)
    rw [hb1, Finset.card_univ, Fintype.card_fin]
  constructor
  · intro hren_l
    have hfl : Finset.univ.filter (fun i : Fin N ↦ lam i < T) =
        Finset.univ.filter (fun i : Fin N ↦ i.1 < r) := by
      ext i
      have hiff := elemBound_le_iff_renewal_le hq hlam hren_l i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, T]
      omega
    have hfm := hlow_filter mu (hc_eq.trans (hfl ▸ hcard_r))
    rw [hfm, hfl, (hasRenewalAt_iff_prefixSum_eq hlam hr1 hrN).mp hren_l] at hs_eq
    exact (hasRenewalAt_iff_prefixSum_eq hmu hr1 hrN).mpr hs_eq
  · intro hren_m
    have hfm : Finset.univ.filter (fun i : Fin N ↦ mu i < T) =
        Finset.univ.filter (fun i : Fin N ↦ i.1 < r) := by
      ext i
      have hiff := elemBound_le_iff_renewal_le hq hmu hren_m i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, T]
      omega
    have hfl := hlow_filter lam (hc_eq.symm.trans (hfm ▸ hcard_r))
    rw [hfm, hfl, (hasRenewalAt_iff_prefixSum_eq hmu hr1 hrN).mp hren_m] at hs_eq
    exact (hasRenewalAt_iff_prefixSum_eq hlam hr1 hrN).mpr hs_eq.symm

/-- When BOTH `lam` and `mu` have a renewal at `k_A` (or `k_A = 0`) and
`A.maxSupp + q < P_{k_A + 1}`, `⟪Φ_mu, (A B) Φ_lam⟫ = 0` with no neutrality assumption on `A` or
`B`. -/
theorem inner_AB_eq_zero_of_both_kA_desert {q N : ℕ} (hq : 1 ≤ q) (γ : ℝ) [Fact (0 < γ)]
    (b : OrdPartition N) {lam mu : OrdPartition N}
    (hlam : lam ⪯ rootPart q N b) (hmu : mu ⪯ rootPart q N b)
    {A B : LocalObs} (hsep : A.maxSupp < B.minSupp) (hAN : A.maxSupp < elemBound q b N)
    (hdesert : A.maxSupp + q < elemBound q b (elemBlockIdx q b A.maxSupp + 1))
    (hren_lam : elemBlockIdx q b A.maxSupp = 0 ∨
      hasRenewalAt q b lam (elemBlockIdx q b A.maxSupp))
    (hren_mu : elemBlockIdx q b A.maxSupp = 0 ∨
      hasRenewalAt q b mu (elemBlockIdx q b A.maxSupp)) :
    ⟪cylSlaterFock q γ mu,
      ((A.toEnd q γ * B.toEnd q γ) (cylSlaterCore q γ lam) : CylFockSpace q γ)⟫_ℂ = 0 := by
  by_contra hne
  have hN1 : 1 ≤ N := by rcases Nat.eq_zero_or_pos N with rfl | h; · simp at hAN
                         exact h
  set kA := elemBlockIdx q b A.maxSupp
  have hkA_lt : kA < N := elemBlockIdx_lt (q := q) hN1 b A.maxSupp
  have hroot_gt : A.maxSupp < rootPart q N b ⟨kA, hkA_lt⟩ := by
    rw [elemBound_of_pos_le q b (by omega) (by omega)] at hdesert
    have hidx : (⟨kA + 1 - 1, by omega⟩ : Fin N) = ⟨kA, hkA_lt⟩ := Fin.ext (by simp)
    rw [hidx] at hdesert
    rw [rootPart_apply]; dsimp only
    have hmul : q * (kA + 1) = q * kA + q := by ring
    omega
  have hp_split : ∀ {p : OrdPartition N} (hp : p ⪯ rootPart q N b),
      (kA = 0 ∨ hasRenewalAt q b p kA) →
      (Finset.univ.filter fun i : Fin N ↦ p i ≤ A.maxSupp) =
        Finset.univ.filter (fun i : Fin N ↦ i.1 < kA) ∧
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
      exact ⟨by ext i; have := hp_all i; simp [hk0]; omega, by simp [hk0]⟩
    · refine ⟨?_, (hasRenewalAt_iff_prefixSum_eq hp hren.1 hren.2.1).mp hren⟩
      obtain ⟨hk1, hkN', b₁, b₂, p₁, p₂, hp₁, hp₂, hb_eq, hp_eq⟩ := hren
      have hS : q * kA + b₁.lastVal = elemBound q b kA := by
        rw [b₁.lastVal_of_pos hk1, elemBound_of_pos_le q b hk1 hkN'.le]
        have hb_k1 := congrArg (fun x : OrdPartition N ↦ x ⟨kA - 1, by omega⟩) hb_eq
        simp only [OrdPartition.cast_apply] at hb_k1
        rw [bConcat_apply_lt _ _ (show (Fin.cast (by omega) (⟨kA - 1, by omega⟩ : Fin N)).1 < kA
          by simp; omega)] at hb_k1
        rw [hb_k1]; rfl
      have hlo_A : elemBound q b kA ≤ A.maxSupp := elemBound_elemBlockIdx_le (q := q) b A.maxSupp
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hi : i.1 < kA
      · have hp_i := congrArg (fun x : OrdPartition N ↦ x i) hp_eq
        simp only [OrdPartition.cast_apply] at hp_i
        rw [partConcat_apply_lt _ _ _ _ _
            (show (Fin.cast (by omega : N = kA + (N - kA)) i).1 < kA by simpa using hi)]
          at hp_i
        have hidx_p1 :
            p₁ ⟨(Fin.cast (by omega : N = kA + (N - kA)) i).1, by simpa using hi⟩ =
              p₁ ⟨i.1, hi⟩ :=
          congrArg p₁ (Fin.ext (by simp))
        rw [hidx_p1] at hp_i
        have hlt := domLE_rootPart_lt hq hp₁ ⟨i.1, hi⟩
        rw [hS, ← hp_i] at hlt; simp [hi]; omega
      · have hge := not_lt.mp hi
        have hpos_sub : 0 < N - kA := by omega
        have hp_i := congrArg (fun x : OrdPartition N ↦ x i) hp_eq
        simp only [OrdPartition.cast_apply] at hp_i
        rw [partConcat_apply_ge _ _ _ _ _
            (show kA ≤ (Fin.cast (by omega : N = kA + (N - kA)) i).1 by simpa using hge)]
          at hp_i
        have h0 := domLE_headVal_le hp₂
        rw [(rootPart q (N - kA) _).headVal_of_pos hpos_sub,
          OrdPartition.headVal_of_pos _ hpos_sub] at h0
        have hr2 : rootPart q (N - kA) b₂ ⟨0, hpos_sub⟩ = b₂ ⟨0, hpos_sub⟩ := by
          simp [rootPart_apply]
        have hb_kA : b ⟨kA, hkA_lt⟩ = b₁.lastVal + b₂ ⟨0, hpos_sub⟩ := by
          have hbk := congrArg (fun x : OrdPartition N ↦ x ⟨kA, hkA_lt⟩) hb_eq
          simp only [OrdPartition.cast_apply] at hbk
          rw [bConcat_apply_ge _ _ (show kA ≤ (Fin.cast (by omega) (⟨kA, hkA_lt⟩ : Fin N)).1
            by simp)] at hbk
          exact hbk.trans (congrArg (b₁.lastVal + ·) (congrArg b₂ (Fin.ext (by simp))))
        have hr_kA : rootPart q N b ⟨kA, hkA_lt⟩ = q * kA + (b₁.lastVal + b₂ ⟨0, hpos_sub⟩) := by
          rw [rootPart_apply, hb_kA]
        have hp2_j :
            b₂ ⟨0, hpos_sub⟩ ≤
              p₂ ⟨(Fin.cast (by omega : N = kA + (N - kA)) i).1 - kA, by simp; omega⟩ :=
          (hr2 ▸ h0).trans (p₂.monotone (Fin.mk_le_mk.mpr (Nat.zero_le _)))
        simp [hi]; omega
  obtain ⟨hfl, hpre_l⟩ := hp_split hlam hren_lam
  obtain ⟨hfm, hpre_m⟩ := hp_split hmu hren_mu
  -- Count and momentum balance on `range (A.maxSupp + 1)` forces `|A_X| = |A_Y|` & `sum = sum`.
  have hne' := hne
  rw [LocalObs.toEnd_mul_apply_of_sep q γ hsep, Submodule.coe_smul, inner_smul_right] at hne'
  have hne'' : ⟪cylSlaterFock q γ mu,
      ((cylCreateList q γ (B.createList ++ A.createList) *
        cylAnnihilList q γ (A.annihilList ++ B.annihilList)) (cylSlaterCore q γ lam) :
          CylFockSpace q γ)⟫_ℂ ≠ 0 := fun h0 ↦ hne' (by rw [h0, mul_zero])
  obtain ⟨_, hocc, _⟩ := inner_cylSlaterFock_word_ne_zero γ hne''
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
  have hlist_low : ∀ (L : List ℕ), (∀ x ∈ L, x ≤ A.maxSupp) →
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
        simp_rw [hm_eq]; rw [Finset.sum_add_distrib, ih2, Finset.sum_ite_eq',
          ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hx)) h,
          List.sum_cons, add_comm]
  have hB0_x : ∀ k ∈ Finset.range (A.maxSupp + 1), B.createList.count k = 0 := fun k hk ↦
    List.count_eq_zero.mpr fun hm ↦ by
      have := Finset.mem_range.mp hk; have := B.minSupp_le_of_mem_create hm; omega
  have hB0_y : ∀ k ∈ Finset.range (A.maxSupp + 1), B.annihilList.count k = 0 := fun k hk ↦
    List.count_eq_zero.mpr fun hm ↦ by
      have := Finset.mem_range.mp hk; have := B.minSupp_le_of_mem_annihil hm; omega
  have hpt_low : ∀ k ∈ Finset.range (A.maxSupp + 1),
      mu.occ k + A.annihilList.count k = lam.occ k + A.createList.count k := fun k hk ↦ by
    have hk_occ := hocc k
    simp only [List.count_append, hB0_x k hk, hB0_y k hk, zero_add, add_zero] at hk_occ
    omega
  have hAX := hlist_low A.createList fun x hx ↦ A.le_maxSupp_of_mem_create hx
  have hAY := hlist_low A.annihilList fun x hx ↦ A.le_maxSupp_of_mem_annihil hx
  have hc_sum := Finset.sum_congr rfl hpt_low
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← (hp_low mu).1, ← (hp_low lam).1,
    hfm, hfl, hAX.1, hAY.1] at hc_sum
  have hs_sum : ∑ k ∈ Finset.range (A.maxSupp + 1), k * (mu.occ k + A.annihilList.count k) =
      ∑ k ∈ Finset.range (A.maxSupp + 1), k * (lam.occ k + A.createList.count k) :=
    Finset.sum_congr rfl fun k hk ↦ congrArg (k * ·) (hpt_low k hk)
  simp_rw [mul_add] at hs_sum
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← (hp_low mu).2, ← (hp_low lam).2,
    hfm, hfl, hpre_m, hpre_l, hAX.2, hAY.2] at hs_sum
  exact hne ((inner_eq_zero_of_kA_void_desert hq γ b hlam hmu hAN hdesert (Or.inl hren_lam)).2
    hsep (by omega) (by omega))

/-- Generic basis-to-`cylSegWavefn` lifting of matrix-element vanishing (`1 ≤ q`, `1 ≤ N`). -/
private lemma inner_cylSegWavefn_end_eq_zero_of_basis {q N : ℕ} (hq : 1 ≤ q) (hN : 1 ≤ N)
    (γ : ℝ) [Fact (0 < γ)] (b : OrdPartition N)
    (E : Module.End ℂ (CylFockCore q γ)) (seg₁ seg₂ : Segmentation N)
    (hzero : ∀ {mu lam : OrdPartition N} (hmu : mu ⪯ rootPart q N b) (hlam : lam ⪯ rootPart q N b),
      seg₁ = canonicalSeg q hN b hmu → seg₂ = canonicalSeg q hN b hlam →
      ⟪cylSlaterFock q γ mu, (E (cylSlaterCore q γ lam) : CylFockSpace q γ)⟫_ℂ = 0) :
    ⟪(coreOfSector q γ N (cylSegWavefn q γ b seg₁) : CylFockSpace q γ),
      (E (coreOfSector q γ N (cylSegWavefn q γ b seg₂)) : CylFockSpace q γ)⟫_ℂ = 0 := by
  rw [cylSegWavefn_eq_sum_irredDecomp hq hN γ b seg₁,
    cylSegWavefn_eq_sum_irredDecomp hq hN γ b seg₂,
    map_sum, map_sum, map_sum, Submodule.coe_sum, Submodule.coe_sum, sum_inner]
  refine Finset.sum_eq_zero fun mu hmu ↦ ?_
  rw [inner_sum]
  refine Finset.sum_eq_zero fun lam hlam ↦ ?_
  rw [map_smul, coreOfSector_cylSectorFromOrd, Submodule.coe_smul, coe_cylSlaterCore,
    map_smul, map_smul, coreOfSector_cylSectorFromOrd, Submodule.coe_smul,
    inner_smul_left, inner_smul_right,
    hzero mu.2 lam.2 (Finset.mem_filter.mp hmu).2 (Finset.mem_filter.mp hlam).2,
    mul_zero, mul_zero]

/-- Cross-boundary vanishing for `A.toEnd` between two `cylSegWavefn` states disagreeing at a
renewal boundary `r` with `A.maxSupp < P_r`. -/
theorem inner_segWavefn_A_eq_zero_of_boundary_ne {q N r : ℕ} (hq : 1 ≤ q) (hr1 : 1 ≤ r)
    (hrN : r < N) (γ : ℝ) [Fact (0 < γ)] (b : OrdPartition N) {A : LocalObs}
    (hAr : A.maxSupp < elemBound q b r) {seg₁ seg₂ : Segmentation N}
    (hdiff : ¬ (seg₁.hasBoundaryAt r ↔ seg₂.hasBoundaryAt r)) :
    ⟪(coreOfSector q γ N (cylSegWavefn q γ b seg₁) : CylFockSpace q γ),
      (A.toEnd q γ (coreOfSector q γ N (cylSegWavefn q γ b seg₂)) : CylFockSpace q γ)⟫_ℂ = 0 := by
  refine inner_cylSegWavefn_end_eq_zero_of_basis hq (by omega) γ b (A.toEnd q γ) seg₁ seg₂
    fun {mu lam} hmu hlam hs₁ hs₂ ↦ ?_
  by_contra hne
  have hiff := hasRenewalAt_iff_of_inner_A_ne_zero hq γ b hlam hmu hr1 hrN hAr hne
  rw [← canonicalSeg_hasBoundaryAt_iff_hasRenewalAt (by omega) hlam hr1 hrN,
    ← canonicalSeg_hasBoundaryAt_iff_hasRenewalAt (by omega) hmu hr1 hrN, ← hs₁, ← hs₂] at hiff
  exact hdiff hiff.symm

/-- Cross-boundary vanishing for `B.toEnd` between two `cylSegWavefn` states disagreeing at a
renewal boundary `r` with `P_r ≤ B.minSupp`. -/
theorem inner_segWavefn_B_eq_zero_of_boundary_ne {q N r : ℕ} (hq : 1 ≤ q) (hr1 : 1 ≤ r)
    (hrN : r < N) (γ : ℝ) [Fact (0 < γ)] (b : OrdPartition N) {B : LocalObs}
    (hBr : elemBound q b r ≤ B.minSupp) {seg₁ seg₂ : Segmentation N}
    (hdiff : ¬ (seg₁.hasBoundaryAt r ↔ seg₂.hasBoundaryAt r)) :
    ⟪(coreOfSector q γ N (cylSegWavefn q γ b seg₁) : CylFockSpace q γ),
      (B.toEnd q γ (coreOfSector q γ N (cylSegWavefn q γ b seg₂)) : CylFockSpace q γ)⟫_ℂ = 0 := by
  refine inner_cylSegWavefn_end_eq_zero_of_basis hq (by omega) γ b (B.toEnd q γ) seg₁ seg₂
    fun {mu lam} hmu hlam hs₁ hs₂ ↦ ?_
  by_contra hne
  have hiff := hasRenewalAt_iff_of_inner_B_ne_zero hq γ b hlam hmu hr1 hrN hBr hne
  rw [← canonicalSeg_hasBoundaryAt_iff_hasRenewalAt (by omega) hlam hr1 hrN,
    ← canonicalSeg_hasBoundaryAt_iff_hasRenewalAt (by omega) hmu hr1 hrN, ← hs₁, ← hs₂] at hiff
  exact hdiff hiff.symm

/-- Cross-boundary vanishing for `A.toEnd * B.toEnd` between two `cylSegWavefn` states (`seg₁` for
bra `mu`, `seg₂` for ket `lam`) with interlacing renewals in `(k_A, k_B]` that disagree at some
`r ∈ (k_A, k_B]`. -/
theorem inner_segWavefn_AB_eq_zero_of_boundary_ne {q N : ℕ} (hq : 1 ≤ q)
    (γ : ℝ) [Fact (0 < γ)] (b : OrdPartition N) {A B : LocalObs}
    (hsep : A.maxSupp < B.minSupp) (hBN : B.minSupp < elemBound q b N)
    {seg₁ seg₂ : Segmentation N} {n₁ m₁ n₂ m₂ r : ℕ}
    (hn₁ : elemBlockIdx q b A.maxSupp < n₁ ∧ n₁ ≤ elemBlockIdx q b B.minSupp ∧
      seg₁.hasBoundaryAt n₁)
    (hm₁ : elemBlockIdx q b A.maxSupp < m₁ ∧ m₁ ≤ elemBlockIdx q b B.minSupp ∧
      seg₁.hasBoundaryAt m₁)
    (hn₂ : elemBlockIdx q b A.maxSupp < n₂ ∧ n₂ ≤ elemBlockIdx q b B.minSupp ∧
      seg₂.hasBoundaryAt n₂)
    (hm₂ : elemBlockIdx q b A.maxSupp < m₂ ∧ m₂ ≤ elemBlockIdx q b B.minSupp ∧
      seg₂.hasBoundaryAt m₂)
    (hc₁ : n₂ ≤ m₁) (hc₂ : n₁ ≤ m₂)
    (hrA : elemBlockIdx q b A.maxSupp < r) (hrB : r ≤ elemBlockIdx q b B.minSupp)
    (hdiff : ¬ (seg₁.hasBoundaryAt r ↔ seg₂.hasBoundaryAt r)) :
    ⟪(coreOfSector q γ N (cylSegWavefn q γ b seg₁) : CylFockSpace q γ),
      ((A.toEnd q γ * B.toEnd q γ)
        (coreOfSector q γ N (cylSegWavefn q γ b seg₂)) : CylFockSpace q γ)⟫_ℂ = 0 := by
  have hN1 : 1 ≤ N := by rcases Nat.eq_zero_or_pos N with rfl | h; · simp at hBN
                         exact h
  have hkB_lt : elemBlockIdx q b B.minSupp < N := elemBlockIdx_lt (q := q) hN1 b B.minSupp
  refine inner_cylSegWavefn_end_eq_zero_of_basis hq hN1 γ b (A.toEnd q γ * B.toEnd q γ) seg₁ seg₂
    fun {mu lam} hmu hlam hs₁ hs₂ ↦ ?_
  by_contra hne
  have conv1 : ∀ {x : ℕ}, elemBlockIdx q b A.maxSupp < x → x ≤ elemBlockIdx q b B.minSupp →
      seg₁.hasBoundaryAt x → hasRenewalAt q b mu x := fun hxA hxB hbx ↦ by
    rw [hs₁, canonicalSeg_hasBoundaryAt_iff_hasRenewalAt hN1 hmu (by omega) (hxB.trans_lt hkB_lt)]
      at hbx
    exact hbx
  have conv2 : ∀ {x : ℕ}, elemBlockIdx q b A.maxSupp < x → x ≤ elemBlockIdx q b B.minSupp →
      seg₂.hasBoundaryAt x → hasRenewalAt q b lam x := fun hxA hxB hbx ↦ by
    rw [hs₂, canonicalSeg_hasBoundaryAt_iff_hasRenewalAt hN1 hlam (by omega) (hxB.trans_lt hkB_lt)]
      at hbx
    exact hbx
  have hiff := (lemma44_common_renewals hq γ b hlam hmu hsep hBN
    ⟨hn₂.1, hn₂.2.1, conv2 hn₂.1 hn₂.2.1 hn₂.2.2⟩
    ⟨hm₂.1, hm₂.2.1, conv2 hm₂.1 hm₂.2.1 hm₂.2.2⟩
    ⟨hn₁.1, hn₁.2.1, conv1 hn₁.1 hn₁.2.1 hn₁.2.2⟩
    ⟨hm₁.1, hm₁.2.1, conv1 hm₁.1 hm₁.2.1 hm₁.2.2⟩ hc₁ hc₂ hne).2.2.2.2 r hrA hrB
  rw [← canonicalSeg_hasBoundaryAt_iff_hasRenewalAt hN1 hlam (by omega) (hrB.trans_lt hkB_lt),
    ← canonicalSeg_hasBoundaryAt_iff_hasRenewalAt hN1 hmu (by omega) (hrB.trans_lt hkB_lt),
    ← hs₁, ← hs₂] at hiff
  exact hdiff hiff.symm

/-- Desert vanishing on `cylSegWavefn`: when `A.maxSupp + q < P_{k_A + 1}` and both `seg₁, seg₂`
have a boundary at `k_A` (or `k_A = 0`), both `<A>` and `<A B>` vanish. -/
theorem inner_segWavefn_A_and_AB_eq_zero_of_kA_desert {q N : ℕ} (hq : 1 ≤ q)
    (γ : ℝ) [Fact (0 < γ)] (b : OrdPartition N) {A B : LocalObs}
    (hsep : A.maxSupp < B.minSupp) (hAN : A.maxSupp < elemBound q b N)
    (hdesert : A.maxSupp + q < elemBound q b (elemBlockIdx q b A.maxSupp + 1))
    {seg₁ seg₂ : Segmentation N}
    (hb₁ : elemBlockIdx q b A.maxSupp = 0 ∨ seg₁.hasBoundaryAt (elemBlockIdx q b A.maxSupp))
    (hb₂ : elemBlockIdx q b A.maxSupp = 0 ∨ seg₂.hasBoundaryAt (elemBlockIdx q b A.maxSupp)) :
    ⟪(coreOfSector q γ N (cylSegWavefn q γ b seg₁) : CylFockSpace q γ),
        (A.toEnd q γ (coreOfSector q γ N (cylSegWavefn q γ b seg₂)) : CylFockSpace q γ)⟫_ℂ = 0 ∧
      ⟪(coreOfSector q γ N (cylSegWavefn q γ b seg₁) : CylFockSpace q γ),
        ((A.toEnd q γ * B.toEnd q γ)
          (coreOfSector q γ N (cylSegWavefn q γ b seg₂)) : CylFockSpace q γ)⟫_ℂ = 0 := by
  have hN1 : 1 ≤ N := by rcases Nat.eq_zero_or_pos N with rfl | h; · simp at hAN
                         exact h
  have hkA_lt : elemBlockIdx q b A.maxSupp < N := elemBlockIdx_lt (q := q) hN1 b A.maxSupp
  refine ⟨inner_cylSegWavefn_end_eq_zero_of_basis hq hN1 γ b (A.toEnd q γ) seg₁ seg₂
      fun {mu lam} hmu hlam hs₁ _ ↦ ?_,
    inner_cylSegWavefn_end_eq_zero_of_basis hq hN1 γ b (A.toEnd q γ * B.toEnd q γ) seg₁ seg₂
      fun {mu lam} hmu hlam hs₁ hs₂ ↦ ?_⟩
  · have hrm : elemBlockIdx q b A.maxSupp = 0 ∨
        hasRenewalAt q b mu (elemBlockIdx q b A.maxSupp) := by
      rcases Nat.eq_zero_or_pos (elemBlockIdx q b A.maxSupp) with h0 | hk1
      · exact Or.inl h0
      · have hb := hb₁.resolve_left hk1.ne'
        rw [hs₁, canonicalSeg_hasBoundaryAt_iff_hasRenewalAt hN1 hmu hk1 hkA_lt] at hb
        exact Or.inr hb
    exact (inner_eq_zero_of_kA_void_desert hq γ b hlam hmu hAN hdesert (Or.inr hrm)).1
  · have hrm : elemBlockIdx q b A.maxSupp = 0 ∨
        hasRenewalAt q b mu (elemBlockIdx q b A.maxSupp) := by
      rcases Nat.eq_zero_or_pos (elemBlockIdx q b A.maxSupp) with h0 | hk1
      · exact Or.inl h0
      · have hb := hb₁.resolve_left hk1.ne'
        rw [hs₁, canonicalSeg_hasBoundaryAt_iff_hasRenewalAt hN1 hmu hk1 hkA_lt] at hb
        exact Or.inr hb
    have hrl : elemBlockIdx q b A.maxSupp = 0 ∨
        hasRenewalAt q b lam (elemBlockIdx q b A.maxSupp) := by
      rcases Nat.eq_zero_or_pos (elemBlockIdx q b A.maxSupp) with h0 | hk1
      · exact Or.inl h0
      · have hb := hb₂.resolve_left hk1.ne'
        rw [hs₂, canonicalSeg_hasBoundaryAt_iff_hasRenewalAt hN1 hlam hk1 hkA_lt] at hb
        exact Or.inr hb
    exact inner_AB_eq_zero_of_both_kA_desert hq γ b hlam hmu hsep hAN hdesert hrl hrm

end CrossBoundaryVanishing

/-! ### 3. Shifted Segment-Subset Word Norm Bound (`|f_A(n)|` and `|f_B(m)|`) -/

section ShiftedSubWavefnBounds

private lemma pow_numOp_cylOrbitalShift_of_le (q : ℕ) (γ : ℝ) [Fact (0 < γ)]
    {S M z s : ℕ} (hSz : S ≤ z) (v : CylSectorSpace q γ M) :
    (cylSectorNumOp q γ M z ^ s) (cylOrbitalShift q γ S M v) =
      cylOrbitalShift q γ S M ((cylSectorNumOp q γ M (z - S) ^ s) v) := by
  let L : CylSectorSpace q γ M →L[ℂ] CylSectorSpace q γ M :=
    (cylSectorNumOp q γ M z ^ s).comp (cylOrbitalShift q γ S M).toContinuousLinearMap
  let R : CylSectorSpace q γ M →L[ℂ] CylSectorSpace q γ M :=
    (cylOrbitalShift q γ S M).toContinuousLinearMap.comp (cylSectorNumOp q γ M (z - S) ^ s)
  change L v = R v
  have hbasis : ∀ lam : SectorPart q M,
      L (cylSectorOrbital q γ M lam) = R (cylSectorOrbital q γ M lam) := fun lam ↦ by
    dsimp only [L, R, ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap]
    rw [cylOrbitalShift_orbital, pow_cylSectorNumOp_orbital, pow_cylSectorNumOp_orbital,
      map_smul, cylOrbitalShift_orbital]
    have hz_eq : z = S + (z - S) := (Nat.add_sub_of_le hSz).symm
    have hocc : (shiftSectorPart S lam).1.occ z = lam.1.occ (z - S) := by
      rw [shiftSectorPart_coe, hz_eq, shiftOrdPart_occ_add, Nat.add_sub_cancel_left]
    rw [hocc]
  have hs := (cylSectorBasis q γ M).hasSum_repr v
  have heq : (fun lam ↦ L ((cylSectorBasis q γ M).repr v lam • cylSectorBasis q γ M lam)) =
      fun lam ↦ R ((cylSectorBasis q γ M).repr v lam • cylSectorBasis q γ M lam) :=
    funext fun lam ↦ by simp only [map_smul, coe_cylSectorBasis, hbasis lam]
  exact (L.hasSum hs).unique (heq ▸ R.hasSum hs)

private lemma pow_numOp_cylOrbitalShift_of_lt (q : ℕ) (γ : ℝ) [Fact (0 < γ)]
    {S M z s : ℕ} (hzS : z < S) (hs_pos : 1 ≤ s) (v : CylSectorSpace q γ M) :
    (cylSectorNumOp q γ M z ^ s) (cylOrbitalShift q γ S M v) = 0 := by
  let L : CylSectorSpace q γ M →L[ℂ] CylSectorSpace q γ M :=
    (cylSectorNumOp q γ M z ^ s).comp (cylOrbitalShift q γ S M).toContinuousLinearMap
  change L v = 0
  have hbasis : ∀ lam : SectorPart q M, L (cylSectorOrbital q γ M lam) = 0 := fun lam ↦ by
    dsimp only [L, ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap]
    rw [cylOrbitalShift_orbital, pow_cylSectorNumOp_orbital, shiftSectorPart_coe,
      shiftOrdPart_occ_lt S lam.1 hzS, Nat.cast_zero, zero_pow (by omega : s ≠ 0), zero_smul]
  have hs := (cylSectorBasis q γ M).hasSum_repr v
  have heq : (fun lam ↦ L ((cylSectorBasis q γ M).repr v lam • cylSectorBasis q γ M lam)) =
      fun _ ↦ 0 :=
    funext fun lam ↦ by simp only [map_smul, coe_cylSectorBasis, hbasis lam, smul_zero]
  exact (L.hasSum hs).unique (heq ▸ hasSum_zero)

/-- Any sub-sum of `cylSegWavefn` over `F : Finset (Segmentation M)` has norm at most
`‖cylWavefn q γ b₀‖` (`1 ≤ q`). -/
theorem norm_sum_segWavefn_le {q M : ℕ} (hq : 1 ≤ q) (γ : ℝ) [Fact (0 < γ)]
    (b₀ : OrdPartition M) (F : Finset (Segmentation M)) :
    ‖∑ seg ∈ F, cylSegWavefn q γ b₀ seg‖ ≤ ‖cylWavefn q γ b₀‖ := by
  have hsq : ‖∑ seg ∈ F, cylSegWavefn q γ b₀ seg‖ ^ 2 ≤ ‖cylWavefn q γ b₀‖ ^ 2 := by
    rw [norm_sq_sum_orthogonal_finset _ _ (fun _ _ _ _ hne ↦ inner_cylSegWavefn_of_ne hq γ b₀ hne),
      norm_sq_cylWavefn_eq_sum_segWavefn hq γ b₀]
    exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
  nlinarith [norm_nonneg (∑ seg ∈ F, cylSegWavefn q γ b₀ seg), norm_nonneg (cylWavefn q γ b₀)]

private lemma norm_sq_pow_numOp_sum_segWavefn_le {q M : ℕ} (hq : 1 ≤ q) (γ : ℝ) [Fact (0 < γ)]
    (b₀ : OrdPartition M) (F : Finset (Segmentation M)) (z s : ℕ) :
    ‖(cylSectorNumOp q γ M z ^ s) (∑ seg ∈ F, cylSegWavefn q γ b₀ seg)‖ ^ 2 ≤
      ‖(cylSectorNumOp q γ M z ^ s) (cylWavefn q γ b₀)‖ ^ 2 := by
  rw [map_sum, norm_sq_sum_orthogonal_finset _ _
      (fun _ _ _ _ hne ↦ inner_pow_numOp_cylSegWavefn_of_ne hq γ b₀ z s hne),
    cylWavefn_eq_sum_segWavefn hq γ b₀, map_sum,
    norm_sq_sum_orthogonal_finset _ _
      (fun _ _ _ _ hne ↦ inner_pow_numOp_cylSegWavefn_of_ne hq γ b₀ z s hne)]
  exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _

/-- Lemma 4.2 word-norm bound on any orbital-shifted sub-sum of `cylSegWavefn` (`1 ≤ q`,
`0 < C_q(γ)`). -/
theorem norm_word_shift_sum_segWavefn_le {q M : ℕ} (hq : 1 ≤ q) {γ : ℝ} [Fact (0 < γ)]
    (hγ : 0 < cylDecayRate q γ) (S : ℕ) (b₀ : OrdPartition M) (F : Finset (Segmentation M))
    (X Y : List ℕ) :
    ‖((cylCreateList q γ X * cylAnnihilList q γ Y)
        (coreOfSector q γ M
          (cylOrbitalShift q γ S M (∑ seg ∈ F, cylSegWavefn q γ b₀ seg))) :
        CylFockSpace q γ)‖ ≤
      wordNormConst X.length Y.length * ‖cylWavefn q γ b₀‖ := by
  set u := ∑ seg ∈ F, cylSegWavefn q γ b₀ seg
  set us := cylOrbitalShift q γ S M u
  set v := cylWavefn q γ b₀
  have hu_le : ‖us‖ ≤ ‖v‖ := by
    rw [LinearIsometry.norm_map]; exact norm_sum_segWavefn_le hq γ b₀ F
  rcases eq_or_lt_of_le hq with rfl | hq2
  · calc ‖((cylCreateList 1 γ X * cylAnnihilList 1 γ Y)
            (coreOfSector 1 γ M us) : CylFockSpace 1 γ)‖
        ≤ ‖us‖ := norm_cylCreateList_annihilList_coreOfSector_le_of_odd odd_one γ X Y M us
      _ ≤ 1 * ‖v‖ := by rw [one_mul]; exact hu_le
      _ ≤ wordNormConst X.length Y.length * ‖v‖ :=
          mul_le_mul_of_nonneg_right (one_le_wordNormConst _ _) (norm_nonneg _)
  · set m := X.length + Y.length
    let M_num : ℝ := 9 * (2 * (2 * (m : ℝ) + 1)) ^ (2 * m + 1)
    have hM_ge1 : (1 : ℝ) ≤ M_num := by
      dsimp only [M_num]
      have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      have hp : (1 : ℝ) ≤ (2 * (2 * (m : ℝ) + 1)) ^ (2 * m + 1) := one_le_pow₀ (by linarith)
      linarith
    have hsq := norm_sq_cylCreateList_annihilList_coreOfSector_le q γ X Y M us
    have hcard_le : ((X ++ Y).toFinset.card : ℝ) ≤ (m : ℝ) := by
      have hc : (X ++ Y).toFinset.card ≤ m :=
        (List.toFinset_card_le (X ++ Y)).trans_eq List.length_append
      exact_mod_cast hc
    have hus_le : ‖us‖ ^ 2 ≤ M_num * ‖v‖ ^ 2 :=
      (pow_le_pow_left₀ (norm_nonneg us) hu_le 2).trans
        (le_mul_of_one_le_left (sq_nonneg _) hM_ge1)
    have hz_term : ∀ z : ℕ, ‖(cylSectorNumOp q γ M z ^ m) us‖ ^ 2 ≤ M_num * ‖v‖ ^ 2 := fun z ↦ by
      rcases Nat.eq_zero_or_pos m with hm0 | hm_pos
      · rw [hm0, pow_zero]; simpa using hus_le
      · by_cases hSz : S ≤ z
        · dsimp only [us]
          rw [pow_numOp_cylOrbitalShift_of_le q γ hSz u, LinearIsometry.norm_map]
          exact (norm_sq_pow_numOp_sum_segWavefn_le hq γ b₀ F (z - S) m).trans
            (norm_sq_pow_numOp_cylWavefn_le_of_two_le hq2 hγ b₀ (z - S) m)
        · dsimp only [us]
          rw [pow_numOp_cylOrbitalShift_of_lt q γ (not_le.mp hSz) hm_pos u, norm_zero,
            zero_pow (by decide)]; positivity
    have hsum_num : ∑ z ∈ (X ++ Y).toFinset, ‖(cylSectorNumOp q γ M z ^ m) us‖ ^ 2 ≤
        (m : ℝ) * M_num * ‖v‖ ^ 2 := by
      calc ∑ z ∈ (X ++ Y).toFinset, ‖(cylSectorNumOp q γ M z ^ m) us‖ ^ 2
          ≤ ∑ _z ∈ (X ++ Y).toFinset, M_num * ‖v‖ ^ 2 := Finset.sum_le_sum fun z _ ↦ hz_term z
        _ = ((X ++ Y).toFinset.card : ℝ) * (M_num * ‖v‖ ^ 2) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (m : ℝ) * (M_num * ‖v‖ ^ 2) := mul_le_mul_of_nonneg_right hcard_le (by positivity)
        _ = (m : ℝ) * M_num * ‖v‖ ^ 2 := by ring
    have htot_sq : ‖((cylCreateList q γ X * cylAnnihilList q γ Y)
          (coreOfSector q γ M us) : CylFockSpace q γ)‖ ^ 2 ≤
        (wordNormConst X.length Y.length * ‖v‖) ^ 2 := by
      rw [mul_pow, wordNormConst_def, Real.sq_sqrt (by positivity)]
      have h1 : ‖us‖ ^ 2 + ∑ z ∈ (X ++ Y).toFinset, ‖(cylSectorNumOp q γ M z ^ m) us‖ ^ 2 ≤
          ((m : ℝ) + 1) * M_num * ‖v‖ ^ 2 := by linarith
      calc ‖((cylCreateList q γ X * cylAnnihilList q γ Y)
              (coreOfSector q γ M us) : CylFockSpace q γ)‖ ^ 2
          ≤ ((X.length + 1 : ℝ) ^ X.length * 2 ^ m) * (((m : ℝ) + 1) * M_num * ‖v‖ ^ 2) :=
            hsq.trans (mul_le_mul_of_nonneg_left h1 (by positivity))
        _ ≤ (1 + ((X.length + 1 : ℝ) ^ X.length * 2 ^ m) * (((m : ℝ) + 1) * M_num)) *
              ‖v‖ ^ 2 := by nlinarith [sq_nonneg ‖v‖]
    nlinarith [norm_nonneg ((cylCreateList q γ X * cylAnnihilList q γ Y)
      (coreOfSector q γ M us) : CylFockSpace q γ),
      mul_nonneg (wordNormConst_pos X.length Y.length).le (norm_nonneg v)]

/-- Unshifted `S = 0` corollary of `norm_word_shift_sum_segWavefn_le`. -/
theorem norm_word_sum_segWavefn_le {q M : ℕ} (hq : 1 ≤ q) {γ : ℝ} [Fact (0 < γ)]
    (hγ : 0 < cylDecayRate q γ) (b₀ : OrdPartition M) (F : Finset (Segmentation M))
    (X Y : List ℕ) :
    ‖((cylCreateList q γ X * cylAnnihilList q γ Y)
        (coreOfSector q γ M (∑ seg ∈ F, cylSegWavefn q γ b₀ seg)) :
        CylFockSpace q γ)‖ ≤
      wordNormConst X.length Y.length * ‖cylWavefn q γ b₀‖ := by
  simpa only [cylOrbitalShift_zero] using
    norm_word_shift_sum_segWavefn_le hq hγ 0 b₀ F X Y

end ShiftedSubWavefnBounds

end Papers.arxiv_2601_12165

end
