module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Enkai Zhang, "Sharp order-preserving integer models for short additive equalities",
arXiv:2609.08915, https://arxiv.org/abs/2609.08915. Original paper copyright (c) 2026 the author,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import Papers.arxiv_2609_08915.FourLetters
public import Papers.arxiv_2609_08915.FiveSupport

import Mathlib.Data.Nat.GCD.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Five-Letter Rank-One Near-Endpoint and Mass-Dropping Facet Bounds

Primitive generator existence and order/sign symmetry transport for rank-one profiles, the
near-endpoint four-letter and five-letter insertion bounds (`M-lem:model-near-end`), cumulative gap
coordinates, and the genuine mass-dropping facet bound (`M-eq:model-mass-drop`) from Section 6
(`M-sec:five`) of Enkai Zhang, *Sharp order-preserving integer models for short additive equalities*
(`arXiv:2609.08915`).

## Main declarations

- `exists_primitive_generator_of_shortRelRank_one`, `symModel_lift`, `symRel_shortRelRank_eq`.
- `four_rank_one_model_first_ge_two`, `five_rank_one_model_near_end` (`M-lem:model-near-end`).
- `cumGapVec`, `rowDotReal_orderBoundaryRow_cumGapVec`, `rowDotReal_deleteZero_cumGapVec`.
- `five_rank_one_mass_drop_model` (`M-eq:model-mass-drop`).

## Source correspondence

- `M-lem:model-near-end` (lines 720–754): `four_rank_one_model_first_ge_two`,
  `five_rank_one_model_near_end`.
- `M-eq:model-mass-drop` (lines 773–801): `five_rank_one_mass_drop_model`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_08915

section RankOneGeneratorAndSymmetry

/-- Every alphabet `T : Fin (n + 1) → ℝ` (`1 ≤ n`, `StrictMono T`) with `shortRelRank q T = 1`
admits a primitive balanced generator `δ ∈ zeroProfile q T` with `alphabetGcd δ = 1` and
`2 ≤ balancedMass δ ≤ q`, unique up to sign. -/
theorem exists_primitive_generator_of_shortRelRank_one {n q : ℕ} (_hn : 1 ≤ n)
    {T : Fin (n + 1) → ℝ} (hT : StrictMono T) (hrank : shortRelRank q T = 1) :
    ∃ δ : Fin (n + 1) → ℤ,
      δ ∈ zeroProfile q T ∧ alphabetGcd δ = 1 ∧
      2 ≤ balancedMass δ ∧ balancedMass δ ≤ q ∧
      (∀ γ ∈ zeroProfile q T, ∃ k : ℤ, γ = k • δ) ∧
      (∀ δ' ∈ zeroProfile q T, alphabetGcd δ' = 1 → δ' = δ ∨ δ' = -δ) := by
  obtain ⟨b, hb_mem, hb_li, _⟩ := exists_zeroProfile_basis q T
  let idx0 : Fin (shortRelRank q T) := ⟨0, by omega⟩
  let δ₀ := b idx0
  have hδ₀_mem : δ₀ ∈ zeroProfile q T := hb_mem idx0
  have hδ₀_ne : δ₀ ≠ 0 := fun hz ↦ by
    have hdel0 : (fun i : Fin n ↦ (deleteZero δ₀ i : ℚ)) = 0 := by
      ext i; simp [δ₀, hz, deleteZero_apply]
    have h0 := Fintype.linearIndependent_iff.mp hb_li (Pi.single idx0 1) (by
      ext i; rw [Finset.sum_apply, Finset.sum_eq_single idx0
        (fun j _ hj ↦ by simp [hj])
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp [δ₀, hz, deleteZero_apply]) idx0
    simp at h0
  let δ := gcdReduce δ₀
  have hgcd_pos : 0 < alphabetGcd δ₀ := alphabetGcd_pos_of_ne_zero hδ₀_ne
  have hmul : ∀ i, (alphabetGcd δ₀ : ℤ) * δ i = δ₀ i := fun i ↦ by
    dsimp [δ]; rw [gcdReduce_def]
    exact Int.mul_ediv_cancel' (Int.ofNat_dvd_left.mpr (Finset.gcd_dvd (Finset.mem_univ i)))
  have hbal : IsBalanced δ := isBalanced_gcdReduce hδ₀_mem.1
  have hgcd : alphabetGcd δ = 1 := alphabetGcd_gcdReduce_eq_one hδ₀_ne
  have hmass_le : balancedMass δ ≤ q := (balancedMass_gcdReduce_le δ₀).trans hδ₀_mem.2.1
  have hdot : dotReal T δ = 0 := by
    have h1 : (alphabetGcd δ₀ : ℝ) * dotReal T δ = dotReal T δ₀ := by
      rw [dotReal_def, dotReal_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi : (alphabetGcd δ₀ : ℝ) * (δ i : ℝ) = (δ₀ i : ℝ) := by exact_mod_cast hmul i
      calc (alphabetGcd δ₀ : ℝ) * ((δ i : ℝ) * T i)
          = ((alphabetGcd δ₀ : ℝ) * (δ i : ℝ)) * T i := (mul_assoc _ _ _).symm
        _ = (δ₀ i : ℝ) * T i := by rw [hi]
    rw [hδ₀_mem.2.2] at h1
    exact (mul_eq_zero.mp h1).resolve_left (Nat.cast_ne_zero.mpr hgcd_pos.ne')
  have hδ_mem : δ ∈ zeroProfile q T := ⟨hbal, hmass_le, hdot⟩
  have hδ_ne : δ ≠ 0 := fun hz ↦ by
    have : alphabetGcd (0 : Fin (n + 1) → ℤ) = 0 := by
      rw [alphabetGcd_def]; exact Finset.gcd_eq_zero_iff.mpr fun _ _ ↦ rfl
    rw [hz, this] at hgcd; omega
  have hmass_ge : 2 ≤ balancedMass δ := two_le_balancedMass_of_strictMono hT hbal hδ_ne hdot
  have hspan := fun γ (hγ : γ ∈ zeroProfile q T) ↦
    exists_zsmul_eq_of_shortRelRank_one hrank hδ_mem hgcd hγ
  refine ⟨δ, hδ_mem, hgcd, hmass_ge, hmass_le, hspan, fun δ' hδ' hgcd' ↦ ?_⟩
  obtain ⟨k, rfl⟩ := hspan δ' hδ'
  have hk_dvd : k.natAbs ∣ 1 := by
    rw [← hgcd', alphabetGcd_def]
    refine Finset.dvd_gcd fun i _ ↦ ⟨(δ i).natAbs, ?_⟩
    simp [Pi.smul_apply, Int.natAbs_mul]
  have hk_abs : k.natAbs = 1 := Nat.dvd_one.mp hk_dvd
  rcases Int.natAbs_eq_iff.mp hk_abs with rfl | rfl
  · left; simp
  · right; simp

/-- Reflecting a primitive `q`-model of `-T ∘ Fin.rev` back to `T` preserves primitivity and
diameter. -/
theorem symModel_lift {n q D : ℕ} {T : Fin (n + 1) → ℝ} (bRev : Bool)
    {S' : Fin (n + 1) → ℤ} (hprim' : IsPrimitiveAlphabet S')
    (hmod' : IsOrderModel q (if bRev then fun i ↦ -T (Fin.rev i) else T) S')
    (hdiam' : alphabetDiam S' ≤ D) :
    ∃ S : Fin (n + 1) → ℤ,
      IsPrimitiveAlphabet S ∧ IsOrderModel q T S ∧ alphabetDiam S ≤ D := by
  cases bRev
  · exact ⟨S', hprim', by simpa using hmod', hdiam'⟩
  · simp only [↓reduceIte] at hmod'
    let S : Fin (n + 1) → ℤ := fun i ↦ -S' (Fin.rev i) + S' (Fin.last n)
    have hT_eq : (fun i ↦ -(-(T (Fin.rev (Fin.rev i))))) = T := by
      ext i; simp [Fin.rev_rev]
    have hmod1 := isOrderModel_rev_neg hmod'
    rw [hT_eq] at hmod1
    have hmod : IsOrderModel q T S := isOrderModel_add_const (S' (Fin.last n)) hmod1
    have hS0_prime : S' 0 = 0 := (isPrimitiveAlphabet_iff S').mp hprim' |>.1
    have hS0 : S 0 = 0 := by simp [S, Fin.rev_zero]
    have hS_last : S (Fin.last n) = S' (Fin.last n) := by simp [S, Fin.rev_last, hS0_prime]
    have hprim : IsPrimitiveAlphabet S := by
      rw [isPrimitiveAlphabet_iff]
      refine ⟨hS0, Nat.dvd_one.mp ?_⟩
      have hgcd' : (Finset.univ.gcd fun i : Fin (n + 1) ↦ (S' i).natAbs) = 1 :=
        (isPrimitiveAlphabet_iff S').mp hprim' |>.2
      suffices (Finset.univ.gcd fun i : Fin (n + 1) ↦ (S i).natAbs) ∣
          (Finset.univ.gcd fun i : Fin (n + 1) ↦ (S' i).natAbs) by rwa [hgcd'] at this
      refine Finset.dvd_gcd fun j _ ↦ ?_
      have hj_eq : S' j = S (Fin.last n) - S (Fin.rev j) := by
        simp [S, hS_last, Fin.rev_rev]
      rw [hj_eq]
      exact Int.ofNat_dvd_left.mp (dvd_sub
        (Int.ofNat_dvd_left.mpr (Finset.gcd_dvd (Finset.mem_univ (Fin.last n))))
        (Int.ofNat_dvd_left.mpr (Finset.gcd_dvd (Finset.mem_univ (Fin.rev j)))))
    have hdiam_eq : alphabetDiam S = alphabetDiam S' := by
      rw [alphabetDiam_succ, alphabetDiam_succ, hS_last, hS0, hS0_prime]
    exact ⟨S, hprim, hmod, hdiam_eq ▸ hdiam'⟩

/-- Order-reversing and sign-flipping symmetry preserves `shortRelRank q T = 1`, primitivity, and
mass of the generator `δ`. -/
theorem symRel_shortRelRank_eq {n q : ℕ} {T : Fin (n + 1) → ℝ} (hT : StrictMono T)
    (hrank : shortRelRank q T = 1) {δ : Fin (n + 1) → ℤ} (hδ : δ ∈ zeroProfile q T)
    (hgcd : alphabetGcd δ = 1) (bRev bNeg : Bool) :
    let T' : Fin (n + 1) → ℝ := if bRev then fun i ↦ -T (Fin.rev i) else T
    let δ' : Fin (n + 1) → ℤ := symRel bRev bNeg δ
    StrictMono T' ∧ δ' ∈ zeroProfile q T' ∧ alphabetGcd δ' = 1 ∧
      balancedMass δ' = balancedMass δ ∧ shortRelRank q T' = 1 := by
  intro T' δ'
  obtain ⟨hT', hdot'⟩ := dotReal_symRel_eq_zero hT hδ.2.2 bRev bNeg
  have hbal' : IsBalanced δ' := isBalanced_symRel hδ.1 bRev bNeg
  have hmass_eq : balancedMass δ' = balancedMass δ := hδ.1.balancedMass_symRel bRev bNeg
  have hgcd' : alphabetGcd δ' = 1 := (alphabetGcd_symRel bRev bNeg δ).trans hgcd
  have hδ'_mem : δ' ∈ zeroProfile q T' := ⟨hbal', hmass_eq.le.trans hδ.2.1, hdot'⟩
  have hspan_all : ∀ γ' ∈ zeroProfile q T', ∃ k : ℤ, γ' = k • δ' := fun γ' hγ' ↦ by
    let γ := symRel bRev bNeg γ'
    have hT_back : (if bRev then fun i ↦ -T' (Fin.rev i) else T') = T := by
      ext i; cases bRev <;> simp [T', Fin.rev_rev]
    have hdot_γ : dotReal T γ = 0 := by
      have := (dotReal_symRel_eq_zero hT' hγ'.2.2 bRev bNeg).2
      rwa [hT_back] at this
    have hγ_mem : γ ∈ zeroProfile q T :=
      ⟨isBalanced_symRel hγ'.1 bRev bNeg,
        (hγ'.1.balancedMass_symRel bRev bNeg).le.trans hγ'.2.1, hdot_γ⟩
    obtain ⟨k, hk⟩ := exists_zsmul_eq_of_shortRelRank_one hrank hδ hgcd hγ_mem
    refine ⟨k, ?_⟩
    have hinv : symRel bRev bNeg γ = γ' := by
      dsimp [γ]; rw [symRel_symRel, Bool.xor_self, Bool.xor_self, symRel_false_false]
    rw [← hinv, hk]
    ext i; simp [δ', symRel_apply]
  have hd'_ne : (fun i : Fin n ↦ (deleteZero δ' i : ℚ)) ≠ 0 := fun hz ↦ by
    have hdel : deleteZero δ' = 0 := funext fun i ↦ Int.cast_eq_zero.mp (congrFun hz i)
    have h0 : δ' = 0 := by
      rw [← hbal'.restoreZero_deleteZero, hdel]
      ext i; exact Fin.cases (by simp) (fun _ ↦ rfl) i
    have hgcd0 : alphabetGcd (0 : Fin (n + 1) → ℤ) = 0 := by
      rw [alphabetGcd_def]; exact Finset.gcd_eq_zero_iff.mpr fun _ _ ↦ rfl
    rw [h0, hgcd0] at hgcd'; omega
  have hsub_eq : shortRelSubspace q T' =
      Submodule.span ℚ {fun i : Fin n ↦ (deleteZero δ' i : ℚ)} := by
    refine le_antisymm ?_ (Submodule.span_le.mpr
      (Set.singleton_subset_iff.mpr (deleteZero_mem_shortRelSubspace hδ'_mem)))
    rw [shortRelSubspace_def, Submodule.span_le]
    rintro _ ⟨γ', hγ', rfl⟩
    obtain ⟨k, rfl⟩ := hspan_all γ' hγ'
    refine Submodule.mem_span_singleton.mpr ⟨(k : ℚ), ?_⟩
    ext i; simp [deleteZero_apply]
  have hrank' : shortRelRank q T' = 1 := by
    rw [shortRelRank_def, hsub_eq, finrank_span_singleton hd'_ne]
  exact ⟨hT', hδ'_mem, hgcd', hmass_eq, hrank'⟩

end RankOneGeneratorAndSymmetry

section ModelNearEnd

private lemma isOrderModel_of_two_chamber_rays {n q : ℕ} (hn : 1 ≤ n)
    {T : Fin (n + 1) → ℝ} (hT : StrictMono T)
    {C : Set (Fin n → ℝ)} (hC : IsFaceChamber (realKernel q T) q C)
    {u v : Fin n → ℤ} (huC : (fun i ↦ (u i : ℝ)) ∈ C) (hvC : (fun i ↦ (v i : ℝ)) ∈ C)
    (hspan : Submodule.span ℝ {fun i ↦ (u i : ℝ), fun i ↦ (v i : ℝ)} = realKernel q T)
    {a b : ℤ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    IsOrderModel q T (Fin.cons 0 (a • u + b • v)) := by
  let L := realKernel q T
  let uR : Fin n → ℝ := fun i ↦ (u i : ℝ)
  let vR : Fin n → ℝ := fun i ↦ (v i : ℝ)
  let w : Fin n → ℤ := a • u + b • v
  let wR : Fin n → ℝ := fun i ↦ (w i : ℝ)
  have haR : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  have hbR : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have hwR_eq : wR = (a : ℝ) • uR + (b : ℝ) • vR := by ext i; simp [wR, w, uR, vR]
  have hwC : wR ∈ C := hwR_eq ▸ hC.add_mem (hC.smul_mem (by linarith) huC)
    (hC.smul_mem (by linarith) hvC)
  have hvanish : ∀ r : Fin n → ℤ, 0 ≤ rowDotReal r uR → 0 ≤ rowDotReal r vR →
      rowDotReal r wR = 0 → rowDotReal r (translateZero T) = 0 :=
    fun r hru hrv hrw ↦ by
      have hcomb : (a : ℝ) * rowDotReal r uR + (b : ℝ) * rowDotReal r vR = 0 := by
        rw [hwR_eq, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at hrw; exact hrw
      have hu0 : rowDotReal r uR = 0 := by nlinarith
      have hv0 : rowDotReal r vR = 0 := by nlinarith
      have hker : L ≤ LinearMap.ker (rowDotReal r) := by
        dsimp [L]; rw [← hspan, Submodule.span_le]; rintro _ (rfl | rfl) <;> assumption
      exact hker (translateZero_mem_realKernel q T)
  have hw_ord : ∀ k : Fin n, 0 < ∑ i, (orderBoundaryRow k i : ℝ) * wR i := fun k ↦ by
    have hu_nn := (mem_orderedCone_iff.mp (hC.subset_orderedCone huC)).2 k
    have hv_nn := (mem_orderedCone_iff.mp (hC.subset_orderedCone hvC)).2 k
    have hw_nn := (mem_orderedCone_iff.mp (hC.subset_orderedCone hwC)).2 k
    refine lt_of_le_of_ne hw_nn fun heq ↦ ?_
    rw [← rowDotReal_apply] at hu_nn hv_nn
    have htz := hvanish (orderBoundaryRow k) hu_nn hv_nn (by rw [rowDotReal_apply]; exact heq.symm)
    rw [rowDotReal_apply] at htz
    rcases n with _ | m₀
    · omega
    · rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨j, rfl⟩
      · rw [sum_orderBoundaryRow_zero_mul] at htz; linarith [translateZero_pos hT 0]
      · rw [sum_orderBoundaryRow_succ_mul] at htz
        linarith [translateZero_strictMono hT j.castSucc_lt_succ]
  let S : Fin (n + 1) → ℤ := Fin.cons 0 w
  have hS_sm : StrictMono S := by
    rcases n with _ | m₀
    · omega
    · refine Fin.strictMono_iff_lt_succ.mpr fun i ↦ Fin.cases (by
        have h0 := hw_ord 0; rw [sum_orderBoundaryRow_zero_mul] at h0
        exact Int.cast_pos.mp h0) (fun j ↦ by
        have hj := hw_ord j.succ; rw [sum_orderBoundaryRow_succ_mul] at hj
        rw [Fin.castSucc_succ j]; simp only [S, Fin.cons_succ]
        exact (Int.cast_lt (R := ℝ)).mp (by dsimp [wR] at hj; linarith)) i
  refine isOrderModel_iff_int.mpr ⟨hT, hS_sm, fun γ hbal hmass ↦ ?_⟩
  have hwL : wR ∈ L := (mem_orderedCone_iff.mp (hC.subset_orderedCone hwC)).1
  have hdot_eq : (dotInt S γ : ℝ) = ∑ i : Fin n, (deleteZero γ i : ℝ) * wR i := by
    have h0 : γ 0 = -∑ i : Fin n, γ i.succ := by
      have hs : γ 0 + ∑ i : Fin n, γ i.succ = 0 := by
        rw [← Fin.sum_univ_succ]; exact (isBalanced_iff γ).mp hbal
      omega
    rw [dotInt_def, Fin.sum_univ_succ, h0]; simp [S, wR, deleteZero_apply]
  refine ⟨fun hdotT ↦ ?_, fun hdotS ↦ by_contra fun hdotT ↦ ?_⟩
  · have h0 : ∑ i : Fin n, (deleteZero γ i : ℝ) * wR i = 0 := by
      exact_mod_cast (mem_realKernel_iff.mp hwL) _
        (deleteZero_mem_shortRelSubspace ⟨hbal, hmass, hdotT⟩)
    rw [← hdot_eq, Int.cast_eq_zero] at h0; exact h0
  · obtain ⟨⟨σ, hσ, hC_eq⟩, _⟩ := (isFaceChamber_iff L q C).mp hC
    have hmem : deleteZero γ ∈ shortHyperplanes n q := by
      rw [mem_shortHyperplanes_iff, hbal.restoreZero_deleteZero]; exact hmass
    have hact : ∃ y ∈ L, ∑ j, (deleteZero γ j : ℝ) * y j ≠ 0 :=
      ⟨translateZero T, translateZero_mem_realKernel q T,
        by rw [← hbal.dotReal_eq_sum_translateZero T]; exact hdotT⟩
    have hu_hyp : 0 ≤ rowDotReal (σ (deleteZero γ) • deleteZero γ) uR := by
      rw [hC_eq] at huC
      simpa [Finset.mul_sum, mul_assoc] using huC.2 (deleteZero γ) hmem hact
    have hv_hyp : 0 ≤ rowDotReal (σ (deleteZero γ) • deleteZero γ) vR := by
      rw [hC_eq] at hvC
      simpa [Finset.mul_sum, mul_assoc] using hvC.2 (deleteZero γ) hmem hact
    have hw_hyp : rowDotReal (σ (deleteZero γ) • deleteZero γ) wR = 0 := by
      change dotInt S γ = 0 at hdotS
      rw [rowDotReal_apply]
      simp only [Pi.smul_apply, smul_eq_mul, Int.cast_mul, mul_assoc,
        ← Finset.mul_sum, ← hdot_eq, hdotS, Int.cast_zero, mul_zero]
    have hvan := hvanish (σ (deleteZero γ) • deleteZero γ) hu_hyp hv_hyp hw_hyp
    simp only [rowDotReal_apply, Pi.smul_apply, smul_eq_mul, Int.cast_mul, mul_assoc,
      ← Finset.mul_sum, ← hbal.dotReal_eq_sum_translateZero T, mul_eq_zero] at hvan
    exact hdotT (hvan.resolve_left (by rcases hσ (deleteZero γ) with h1 | h1 <;> simp [h1]))

/-- **`M-lem:model-near-end` (four-letter core)**: every strictly increasing four-letter real
alphabet `T` of `shortRelRank q T = 1` with primitive generator `δ` of mass `μ` admits an integer
`q`-model `S = ![0, A, B, C]` with `2 ≤ S 1` and `S 3 ≤ μ * (q + 1)`. -/
theorem four_rank_one_model_first_ge_two {q : ℕ} (hq : 2 ≤ q)
    {T : Fin 4 → ℝ} (hT : StrictMono T) (hrank : shortRelRank q T = 1)
    {δ : Fin 4 → ℤ} (hδ : δ ∈ zeroProfile q T) (hgcd : alphabetGcd δ = 1) :
    ∃ S : Fin 4 → ℤ,
      S 0 = 0 ∧ IsOrderModel q T S ∧
      2 ≤ S 1 ∧ S 3 ≤ (balancedMass δ : ℤ) * ((q : ℤ) + 1) := by
  set μ := balancedMass δ
  let B : Fin 1 → (Fin 3 → ℤ) := fun _ ↦ deleteZero δ
  have hB_li : LinearIndependent ℚ (fun i j ↦ (B i j : ℚ)) := by
    have hd_ne : deleteZero δ ≠ 0 := fun hz ↦ by
      have h0 : δ = 0 := by
        rw [← hδ.1.restoreZero_deleteZero, hz]
        ext i; exact Fin.cases (by simp) (fun _ ↦ rfl) i
      have : alphabetGcd (0 : Fin 4 → ℤ) = 0 := by
        rw [alphabetGcd_def]; exact Finset.gcd_eq_zero_iff.mpr fun _ _ ↦ rfl
      rw [h0, this] at hgcd; omega
    have hdQ : (fun j : Fin 3 ↦ (deleteZero δ j : ℚ)) ≠ 0 :=
      fun hz ↦ hd_ne (funext fun j ↦ Int.cast_eq_zero.mp (congrFun hz j))
    exact Fintype.linearIndependent_iff.mpr fun c hc i ↦ Fin.eq_zero i ▸
      (smul_eq_zero.mp (by simpa [Fin.sum_univ_one, B] using hc)).resolve_right hdQ
  let L := realKernel q T
  have hL_eq : L = realKernelOfRows B := by
    let uQ : Fin 1 → (Fin 3 → ℚ) := fun i j ↦ (B i j : ℚ)
    have hsp : Submodule.span ℚ (Set.range uQ) = shortRelSubspace q T :=
      Submodule.eq_of_le_of_finrank_eq
        (Submodule.span_le.mpr fun _ ⟨i, hi⟩ ↦ hi ▸ deleteZero_mem_shortRelSubspace hδ)
        (by rw [finrank_span_eq_card hB_li, Fintype.card_fin, ← shortRelRank_def, hrank])
    ext x; rw [mem_realKernel_iff, mem_realKernelOfRows_iff]
    refine ⟨fun hx i ↦ by exact_mod_cast hx (uQ i) (deleteZero_mem_shortRelSubspace hδ),
      fun hx w hw ↦ ?_⟩
    rw [← hsp] at hw; induction hw using Submodule.span_induction with
    | mem _ h => obtain ⟨i, rfl⟩ := h; exact_mod_cast hx i
    | zero => simp
    | add _ _ _ _ h1 h2 => simp [add_mul, Finset.sum_add_distrib, h1, h2]
    | smul _ _ _ h => simp [mul_assoc, ← Finset.mul_sum, h]
  have hdimL : Module.finrank ℝ L = 2 := by
    rw [finrank_realKernel, kernelDim_def, hrank]
  let z := translateZero T
  have hzL : z ∈ L := translateZero_mem_realKernel q T
  have hz_pos : ∀ k : Fin 3, 0 < rowDotReal (orderBoundaryRow k) z := fun k ↦ by
    rw [rowDotReal_apply]
    rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨j, rfl⟩
    · rw [sum_orderBoundaryRow_zero_mul]; exact translateZero_pos hT 0
    · rw [sum_orderBoundaryRow_succ_mul]
      linarith [translateZero_strictMono hT j.castSucc_lt_succ]
  let W₀ := L ⊓ LinearMap.ker (rowDotReal (orderBoundaryRow 0))
  have hli₀ : LinearIndependent ℚ
      (fun i j ↦ ((Fin.cons (orderBoundaryRow 0) B : Fin 2 → Fin 3 → ℤ) i j : ℚ)) :=
    linearIndependent_cons_of_exists_dot_ne_zero hB_li
      ⟨z, hL_eq ▸ hzL, by rw [← rowDotReal_apply]; exact (hz_pos 0).ne'⟩
  have hker₀ : W₀ = realKernelOfRows (Fin.cons (orderBoundaryRow 0) B) := by
    change L ⊓ _ = _; rw [hL_eq, realKernelOfRows_cons]
  have hdimW₀ : Module.finrank ℝ W₀ = 1 := by
    rw [hker₀]; exact (finrank_realKernelOfRows hli₀).2
  obtain ⟨y₀, hy₀W₀, hy₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (show W₀ ≠ ⊥ from fun hb ↦ by rw [hb, finrank_bot] at hdimW₀; omega)
  have hy₀_nz : ∃ k : Fin 3, rowDotReal (orderBoundaryRow k) y₀ ≠ 0 := by
    by_contra hall; push Not at hall
    have h0 := orderedCone_pointed (L := ⊤)
      (mem_orderedCone_iff.mpr
        ⟨Submodule.mem_top, fun k ↦ by rw [← rowDotReal_apply]; exact (hall k).ge⟩)
      (mem_orderedCone_iff.mpr
        ⟨Submodule.mem_top, fun k ↦ by rw [← rowDotReal_apply, map_neg, hall k, neg_zero]⟩)
    exact hy₀_ne h0
  obtain ⟨y, hyW₀, hy_neg⟩ : ∃ y ∈ W₀, ∃ k : Fin 3, rowDotReal (orderBoundaryRow k) y < 0 := by
    by_cases h : ∃ k : Fin 3, rowDotReal (orderBoundaryRow k) y₀ < 0
    · exact ⟨y₀, hy₀W₀, h⟩
    · push Not at h; obtain ⟨k, hk⟩ := hy₀_nz
      exact ⟨-y₀, W₀.neg_mem hy₀W₀, k, by
        rw [map_neg, neg_lt_zero]; exact lt_of_le_of_ne (h k) hk.symm⟩
  let Sneg : Finset (Fin 3) := Finset.univ.filter fun k ↦ rowDotReal (orderBoundaryRow k) y < 0
  have hSneg_ne : Sneg.Nonempty := by
    obtain ⟨k, hk⟩ := hy_neg; exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩
  obtain ⟨k₁, hk₁S, hk₁_min⟩ := Finset.exists_min_image Sneg
    (fun k ↦ rowDotReal (orderBoundaryRow k) z / (-rowDotReal (orderBoundaryRow k) y)) hSneg_ne
  have hk₁_neg : rowDotReal (orderBoundaryRow k₁) y < 0 := (Finset.mem_filter.mp hk₁S).2
  let t₀ : ℝ := rowDotReal (orderBoundaryRow k₁) z / (-rowDotReal (orderBoundaryRow k₁) y)
  have ht₀_pos : 0 < t₀ := div_pos (hz_pos k₁) (neg_pos.mpr hk₁_neg)
  let p₁ : Fin 3 → ℝ := z + t₀ • y
  let W₁ := L ⊓ LinearMap.ker (rowDotReal (orderBoundaryRow k₁))
  have hp₁W₁ : p₁ ∈ W₁ := by
    refine ⟨L.add_mem hzL (L.smul_mem t₀ hyW₀.1), ?_⟩
    change rowDotReal (orderBoundaryRow k₁) (z + t₀ • y) = 0
    rw [map_add, map_smul, smul_eq_mul]
    have hmul : t₀ * (-rowDotReal (orderBoundaryRow k₁) y) = rowDotReal (orderBoundaryRow k₁) z :=
      div_mul_cancel₀ _ (neg_ne_zero.mpr hk₁_neg.ne)
    linarith
  have hp₁_ord : ∀ k : Fin 3, 0 ≤ rowDotReal (orderBoundaryRow k) p₁ := fun k ↦ by
    dsimp [p₁]; rw [map_add, map_smul, smul_eq_mul]
    by_cases hk : rowDotReal (orderBoundaryRow k) y < 0
    · have hle := hk₁_min k (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩)
      have hmul := (le_div_iff₀ (neg_pos.mpr hk)).mp hle
      change t₀ * (-rowDotReal (orderBoundaryRow k) y) ≤ rowDotReal (orderBoundaryRow k) z at hmul
      linarith
    · nlinarith [hz_pos k, not_lt.mp hk, ht₀_pos]
  have hp₁_zero_pos : 0 < p₁ 0 := by
    have hy0_ker : rowDotReal (orderBoundaryRow 0) y = 0 := hyW₀.2
    have h0 : rowDotReal (orderBoundaryRow 0) p₁ = rowDotReal (orderBoundaryRow 0) z := by
      dsimp [p₁]; rw [map_add, map_smul, smul_eq_mul, hy0_ker]; ring
    have hz0 := hz_pos 0; rw [← h0, rowDotReal_apply, sum_orderBoundaryRow_zero_mul] at hz0
    exact hz0
  have hli₁ : LinearIndependent ℚ
      (fun i j ↦ ((Fin.cons (orderBoundaryRow k₁) B : Fin 2 → Fin 3 → ℤ) i j : ℚ)) :=
    linearIndependent_cons_of_exists_dot_ne_zero hB_li
      ⟨z, hL_eq ▸ hzL, by rw [← rowDotReal_apply]; exact (hz_pos k₁).ne'⟩
  have hker₁ : W₁ = realKernelOfRows (Fin.cons (orderBoundaryRow k₁) B) := by
    change L ⊓ _ = _; rw [hL_eq, realKernelOfRows_cons]
  have hdimW₁ : Module.finrank ℝ W₁ = 1 := by
    rw [hker₁]; exact (finrank_realKernelOfRows hli₁).2
  have hp₁_ne : (⟨p₁, hp₁W₁⟩ : W₁) ≠ 0 := fun h0 ↦ by
    have : p₁ 0 = 0 := congrFun (congrArg Subtype.val h0) 0; linarith
  have hfaceW₁ : IsOrderingFace L W₁ := by
    refine (isOrderingFace_iff L W₁).mpr ⟨⟨{k₁}, fun x ↦ by
      simp [W₁, Submodule.mem_inf, LinearMap.mem_ker]⟩,
      (hasOrderedRelint_iff W₁).mpr ⟨p₁,
        mem_orderedCone_iff.mpr ⟨hp₁W₁, fun k ↦ by rw [← rowDotReal_apply]; exact hp₁_ord k⟩,
        fun k hk0 x hxW₁ ↦ ?_⟩⟩
    obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero' ⟨p₁, hp₁W₁⟩ hp₁_ne).mp hdimW₁ ⟨x, hxW₁⟩
    have hx_eq : x = c • p₁ := (congrArg Subtype.val hc).symm
    rw [← rowDotReal_apply, hx_eq, map_smul, smul_eq_mul, rowDotReal_apply, hk0, mul_zero]
  have hC₁_one : IsFaceChamber W₁ 1 (orderedCone W₁) :=
    isFaceChamber_orderedCone_of_finrank_eq_one hfaceW₁.hasOrderedRelint hdimW₁
  have hC₁_q : IsFaceChamber W₁ q (orderedCone W₁) :=
    isFaceChamber_orderedCone_of_finrank_eq_one hfaceW₁.hasOrderedRelint hdimW₁
  obtain ⟨u, hu_gcd, hu_C₁, hu_ne_bot, hu_last_pos, hu_last_le⟩ :=
    exists_primitive_chamber_extreme_ray_outside (by decide : 1 ≤ 3) (le_refl 1) hli₁ hker₁
      hC₁_one
      (mem_orderedCone_iff.mpr ⟨hp₁W₁, fun k ↦ by rw [← rowDotReal_apply]; exact hp₁_ord k⟩)
      (show p₁ ∉ (⊥ : Submodule ℝ (Fin 3 → ℝ)) from fun h0 ↦ by
        rw [Submodule.mem_bot] at h0; have : p₁ 0 = 0 := congrFun h0 0; linarith)
  have hprod₁ : (∏ j : Fin 2,
      (balancedMass (restoreZero ((Fin.cons (orderBoundaryRow k₁) B : Fin 2 → Fin 3 → ℤ) j)) : ℤ)) =
      (μ : ℤ) := by
    rw [Fin.prod_univ_two, Fin.cons_zero, Fin.cons_one]
    simp [B, balancedMass_restoreZero_orderBoundaryRow, hδ.1.restoreZero_deleteZero, μ]
  have hu_le : u 2 ≤ (μ : ℤ) := by
    refine hu_last_le.trans_eq ?_
    change (∏ j : Fin 2,
      (balancedMass (restoreZero ((Fin.cons (orderBoundaryRow k₁) B : Fin 2 → Fin 3 → ℤ) j)) : ℤ)) *
      (1 : ℤ) ^ (Module.finrank ℝ W₁ - 1) = (μ : ℤ)
    rw [hdimW₁, show 1 - 1 = 0 from rfl, pow_zero, mul_one, hprod₁]
  have hu0_pos : 1 ≤ u 0 := by
    have huW₁ : (fun i ↦ (u i : ℝ)) ∈ W₁ := (mem_orderedCone_iff.mp hu_C₁).1
    obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero' ⟨p₁, hp₁W₁⟩ hp₁_ne).mp hdimW₁ ⟨_, huW₁⟩
    have hu_eq : (fun i ↦ (u i : ℝ)) = c • p₁ := (congrArg Subtype.val hc).symm
    have hc_pos : 0 < c := by
      have h2 := congrFun hu_eq 2; simp only [Pi.smul_apply, smul_eq_mul] at h2
      have hp1_2 : 0 < p₁ 2 :=
        height_pos_of_mem_orderedCone_ne_zero (by decide : 1 ≤ 3)
          (mem_orderedCone_iff.mpr ⟨hp₁W₁, fun k ↦ by rw [← rowDotReal_apply]; exact hp₁_ord k⟩)
          (fun hz0 ↦ by have : p₁ 0 = 0 := congrFun hz0 0; linarith)
      have hu2R : (0 : ℝ) < (u 2 : ℝ) := Int.cast_pos.mpr hu_last_pos
      nlinarith
    have h0 := congrFun hu_eq 0; simp only [Pi.smul_apply, smul_eq_mul] at h0
    have hu0R : (0 : ℝ) < (u 0 : ℝ) := by rw [h0]; exact mul_pos hc_pos hp₁_zero_pos
    have : 0 < u 0 := Int.cast_pos.mp hu0R
    omega
  obtain ⟨C, hC, hC_inter⟩ :=
    chamber_extension (isOrderingFace_self_realKernel q hT) k₁ hC₁_q
  obtain ⟨v_pt, hv_ptC, hv_pt_out⟩ := hC.exists_not_mem (W' := W₁) fun hle ↦ by
    have := Submodule.finrank_mono hle; linarith [hdimL, hdimW₁]
  obtain ⟨v, hv_gcd, hvC, hv_out, hv_last_pos, hv_last_le⟩ :=
    exists_primitive_chamber_extreme_ray_outside (by decide : 1 ≤ 3) (by omega : 1 ≤ q)
      hB_li hL_eq hC hv_ptC hv_pt_out
  have hprodB : (∏ j : Fin 1, (balancedMass (restoreZero (B j)) : ℤ)) = (μ : ℤ) := by
    rw [Fin.prod_univ_one]; simp [B, hδ.1.restoreZero_deleteZero, μ]
  have hv_le_μq : v 2 ≤ (μ : ℤ) * (q : ℤ) := by
    refine hv_last_le.trans_eq ?_
    rw [hdimL, show 2 - 1 = 1 from rfl, pow_one, hprodB]
  have huC : (fun i ↦ (u i : ℝ)) ∈ C := by
    have : (fun i ↦ (u i : ℝ)) ∈ C ∩ (W₁ : Set (Fin 3 → ℝ)) := by
      change _ ∈ C ∩
        ((L ⊓ LinearMap.ker (rowDotReal (orderBoundaryRow k₁)) : Submodule ℝ _) : Set _)
      rw [hC_inter]; exact hu_C₁
    exact this.1
  have hspan_uv : Submodule.span ℝ {fun i ↦ (u i : ℝ), fun i ↦ (v i : ℝ)} = L := by
    have huW₁ : (fun i ↦ (u i : ℝ)) ∈ W₁ := (mem_orderedCone_iff.mp hu_C₁).1
    have hu_nz : (fun i ↦ (u i : ℝ)) ≠ 0 := fun h0 ↦ hu_ne_bot ((Submodule.mem_bot ℝ).mpr h0)
    have hsp1 : Submodule.span ℝ {fun i ↦ (u i : ℝ)} = W₁ :=
      Submodule.eq_of_le_of_finrank_eq
        (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr huW₁))
        (by rw [finrank_span_singleton hu_nz, hdimW₁])
    rw [show ({fun i ↦ (u i : ℝ), fun i ↦ (v i : ℝ)} : Set (Fin 3 → ℝ)) =
      insert (fun i ↦ (v i : ℝ)) {fun i ↦ (u i : ℝ)} by ext; simp [or_comm],
      Submodule.span_insert, hsp1]
    have hvL : (fun i ↦ (v i : ℝ)) ∈ L := (mem_orderedCone_iff.mp (hC.subset_orderedCone hvC)).1
    have hsup_le : (ℝ ∙ fun i ↦ (v i : ℝ)) ⊔ W₁ ≤ L :=
      sup_le (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hvL)) inf_le_left
    have hlt := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne
      (le_sup_right : W₁ ≤ (ℝ ∙ fun i ↦ (v i : ℝ)) ⊔ W₁)
      fun heq ↦ hv_out (heq ▸ Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)))
    have hle := Submodule.finrank_mono hsup_le
    exact Submodule.eq_of_le_of_finrank_eq hsup_le (by omega)
  have hv0_nn : 0 ≤ v 0 := by
    have hnn := (mem_orderedCone_iff_monotone.mp (hC.subset_orderedCone hvC)).2.1 0
    exact_mod_cast hnn
  by_cases hv0_pos : 1 ≤ v 0
  · let S : Fin 4 → ℤ := Fin.cons 0 ((1 : ℤ) • u + (1 : ℤ) • v)
    have hmod := isOrderModel_of_two_chamber_rays (by decide : 1 ≤ 3) hT hC huC hvC hspan_uv
      (le_refl 1) (le_refl 1)
    refine ⟨S, rfl, hmod, ?_, ?_⟩
    · change 2 ≤ 1 * u 0 + 1 * v 0; omega
    · change 1 * u 2 + 1 * v 2 ≤ (μ : ℤ) * ((q : ℤ) + 1); linarith
  · have hv0_eq : v 0 = 0 := by omega
    have hv_le_μ : v 2 ≤ (μ : ℤ) := by
      let M₀ : Matrix (Fin 2) (Fin 3) ℤ := Matrix.of (Fin.cons (orderBoundaryRow 0) B)
      let c₀ : Fin 3 → ℤ := cofactorVec M₀
      have hc₀_ker : (fun i ↦ (c₀ i : ℝ)) ∈ W₀ := by
        rw [hker₀]; exact mem_realKernelOfRows_iff.mpr fun i ↦ by
          simpa [M₀, c₀] using congrArg (Int.cast (R := ℝ)) (row_dot_cofactorVec M₀ i)
      have hc₀_ne : (⟨fun i ↦ (c₀ i : ℝ), hc₀_ker⟩ : W₀) ≠ 0 := fun h0 ↦
        cofactorVec_ne_zero (B := M₀) hli₀ (funext fun j ↦
          Int.cast_eq_zero.mp (congrFun (congrArg Subtype.val h0) j))
      have hvW₀ : (fun i ↦ (v i : ℝ)) ∈ W₀ :=
        ⟨(mem_orderedCone_iff.mp (hC.subset_orderedCone hvC)).1, by
          change rowDotReal (orderBoundaryRow 0) _ = 0
          rw [rowDotReal_apply, sum_orderBoundaryRow_zero_mul]; simp [hv0_eq]⟩
      obtain ⟨t, ht⟩ := (finrank_eq_one_iff_of_ne_zero' _ hc₀_ne).mp hdimW₀ ⟨_, hvW₀⟩
      have hprop : ∀ i : Fin 3, v 2 * c₀ i = c₀ 2 * v i :=
        fun i ↦ Int.cast_injective (α := ℝ) (by
          have hi : t * (c₀ i : ℝ) = (v i : ℝ) := congrFun (congrArg Subtype.val ht) i
          have hl : t * (c₀ 2 : ℝ) = (v 2 : ℝ) := congrFun (congrArg Subtype.val ht) 2
          push_cast; rw [← hi, ← hl]; ring)
      have hdvd2 : v 2 ∣ c₀ 2 := by
        have hbez : ∀ {a b x y : ℕ}, a ∣ b * x → a ∣ b * y → a ∣ b * Nat.gcd x y :=
          fun {a b x y} hx hy ↦ by
            obtain ⟨k₁, hk₁⟩ := hx; obtain ⟨k₂, hk₂⟩ := hy
            refine Int.ofNat_dvd.mp ⟨(k₁ : ℤ) * Nat.gcdA x y + (k₂ : ℤ) * Nat.gcdB x y, ?_⟩
            have hb_ab := Nat.gcd_eq_gcd_ab x y
            calc ((b * Nat.gcd x y : ℕ) : ℤ) = (b : ℤ) * (Nat.gcd x y : ℤ) := by push_cast; rfl
              _ = (b : ℤ) * ((x : ℤ) * Nat.gcdA x y + (y : ℤ) * Nat.gcdB x y) := by rw [hb_ab]
              _ = ((b * x : ℕ) : ℤ) * Nat.gcdA x y + ((b * y : ℕ) : ℤ) * Nat.gcdB x y := by
                push_cast; ring
              _ = (a : ℤ) * ((k₁ : ℤ) * Nat.gcdA x y + (k₂ : ℤ) * Nat.gcdB x y) := by
                rw [hk₁, hk₂]; push_cast; ring
        have hstep_i : ∀ i : Fin 3, (v 2).natAbs ∣ (c₀ 2).natAbs * (v i).natAbs := fun i ↦
          ⟨(c₀ i).natAbs, by rw [← Int.natAbs_mul, ← Int.natAbs_mul, hprop i]⟩
        have hg_one : Nat.gcd (v 0).natAbs (Nat.gcd (v 1).natAbs (v 2).natAbs) = 1 := by
          refine Nat.dvd_one.mp ?_
          rw [← hv_gcd]
          refine Finset.dvd_gcd fun i _ ↦ ?_
          fin_cases i
          · exact Nat.gcd_dvd_left _ _
          · exact (Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_left _ _)
          · exact (Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_right _ _)
        have hall : (v 2).natAbs ∣
            (c₀ 2).natAbs * Nat.gcd (v 0).natAbs (Nat.gcd (v 1).natAbs (v 2).natAbs) :=
          hbez (hstep_i 0) (hbez (hstep_i 1) (hstep_i 2))
        rw [hg_one, mul_one] at hall
        exact Int.natAbs_dvd_natAbs.mp hall
      obtain ⟨m, hm⟩ := hdvd2
      have hm_ne : m ≠ 0 := fun hm0 ↦ by
        have hc2_0 : c₀ 2 = 0 := by rw [hm, hm0, mul_zero]
        have hc_all : c₀ = 0 := funext fun i ↦ by
          have := hprop i; rw [hc2_0, zero_mul] at this
          exact (mul_eq_zero.mp this).resolve_left hv_last_pos.ne'
        exact hc₀_ne (Subtype.ext (funext fun i ↦ by simp [hc_all]))
      have habs_le : |c₀ 2| ≤ (μ : ℤ) := by
        have h1 := abs_cofactorVec_last_le M₀
        have hprod₀ : (∏ j : Fin 2, (balancedMass (restoreZero (M₀ j)) : ℤ)) = (μ : ℤ) := by
          rw [Fin.prod_univ_two]
          have hM0 : M₀ 0 = orderBoundaryRow 0 := rfl
          have hM1 : M₀ 1 = deleteZero δ := rfl
          rw [hM0, hM1, balancedMass_restoreZero_orderBoundaryRow, hδ.1.restoreZero_deleteZero]
          simp [μ]
        simpa [c₀, hprod₀] using h1
      have hc2_abs : |c₀ 2| = |m| * v 2 := by
        change 0 < v 2 at hv_last_pos
        rw [hm, mul_comm, abs_mul, abs_of_pos hv_last_pos]
      have hm1 : 1 ≤ |m| := Int.one_le_abs hm_ne
      nlinarith
    let S : Fin 4 → ℤ := Fin.cons 0 ((2 : ℤ) • u + (1 : ℤ) • v)
    have hmod := isOrderModel_of_two_chamber_rays (by decide : 1 ≤ 3) hT hC huC hvC hspan_uv
      (by decide : 1 ≤ (2 : ℤ)) (le_refl 1)
    refine ⟨S, rfl, hmod, ?_, ?_⟩
    · change 2 ≤ 2 * u 0 + 1 * v 0; omega
    · change 2 * u 2 + 1 * v 2 ≤ (μ : ℤ) * ((q : ℤ) + 1)
      have hq3 : (3 : ℤ) ≤ (q : ℤ) + 1 := by omega
      nlinarith

/-- **`M-lem:model-near-end` (five-letter consequence)**: if `T : Fin 5 → ℝ` is strictly increasing
with `shortRelRank q T = 1`, primitive generator `δ` of mass `μ`, and `δ 1 = 0 ∨ δ 3 = 0`, then
`T` has a primitive `q`-model of diameter at most `μ * q * (q + 1)`. -/
theorem five_rank_one_model_near_end {q : ℕ} (hq : 2 ≤ q)
    {T : Fin 5 → ℝ} (hT : StrictMono T) (hrank : shortRelRank q T = 1)
    {δ : Fin 5 → ℤ} (hδ : δ ∈ zeroProfile q T) (hgcd : alphabetGcd δ = 1)
    (hend : δ 1 = 0 ∨ δ 3 = 0) :
    ∃ S : Fin 5 → ℤ,
      IsPrimitiveAlphabet S ∧ IsOrderModel q T S ∧
      alphabetDiam S ≤ balancedMass δ * q * (q + 1) := by
  have case_one : ∀ {U : Fin 5 → ℝ} (hU : StrictMono U) (hrU : shortRelRank q U = 1)
      {γ₀ : Fin 5 → ℤ} (hγ₀ : γ₀ ∈ zeroProfile q U) (hgγ₀ : alphabetGcd γ₀ = 1)
      (hz1 : γ₀ 1 = 0),
      ∃ S : Fin 5 → ℤ,
        IsPrimitiveAlphabet S ∧ IsOrderModel q U S ∧
        alphabetDiam S ≤ balancedMass γ₀ * q * (q + 1) := by
    intro U hU hrU γ₀ hγ₀ hgγ₀ hz1
    let U_core : Fin 4 → ℝ := U ∘ Fin.succAbove 1
    have hU_core : StrictMono U_core := hU.comp (Fin.strictMono_succAbove 1)
    let γ_core : Fin 4 → ℤ := γ₀ ∘ Fin.succAbove 1
    have hbal_c : IsBalanced γ_core := (isBalanced_iff _).mpr (by
      have hs := (isBalanced_iff γ₀).mp hγ₀.1
      rw [Fin.sum_univ_five, hz1] at hs; rw [Fin.sum_univ_four]
      dsimp [γ_core, Fin.succAbove]; omega)
    have hmass_c : balancedMass γ_core = balancedMass γ₀ := by
      rw [balancedMass_def, balancedMass_def, Fin.sum_univ_four, Fin.sum_univ_five, hz1]
      simp [γ_core, Fin.succAbove, add_assoc]
    have hdot_c : dotReal U_core γ_core = 0 := by
      rw [dotReal_def, Fin.sum_univ_four, ← hγ₀.2.2, dotReal_def, Fin.sum_univ_five, hz1]
      dsimp [U_core, γ_core, Fin.succAbove]; ring
    have hγ_core_mem : γ_core ∈ zeroProfile q U_core := ⟨hbal_c, hmass_c.le.trans hγ₀.2.1, hdot_c⟩
    have hgcd_c : alphabetGcd γ_core = 1 := by
      refine Nat.dvd_one.mp ?_; rw [← hgγ₀, alphabetGcd_def]
      refine Finset.dvd_gcd fun i _ ↦ ?_
      fin_cases i
      · exact Finset.gcd_dvd (f := fun k : Fin 4 ↦ (γ_core k).natAbs) (Finset.mem_univ 0)
      · simp [hz1]
      · exact Finset.gcd_dvd (f := fun k : Fin 4 ↦ (γ_core k).natAbs) (Finset.mem_univ 1)
      · exact Finset.gcd_dvd (f := fun k : Fin 4 ↦ (γ_core k).natAbs) (Finset.mem_univ 2)
      · exact Finset.gcd_dvd (f := fun k : Fin 4 ↦ (γ_core k).natAbs) (Finset.mem_univ 3)
    have hall_one : ∀ γ ∈ zeroProfile q U, γ 1 = 0 := fun γ hγ ↦ by
      obtain ⟨k, rfl⟩ := exists_zsmul_eq_of_shortRelRank_one hrU hγ₀ hgγ₀ hγ
      simp [hz1]
    have hrank_c : shortRelRank q U_core = 1 := by
      have hd_ne : (fun j : Fin 3 ↦ (deleteZero γ_core j : ℚ)) ≠ 0 := fun hz ↦ by
        have hdel : deleteZero γ_core = 0 := funext fun j ↦ Int.cast_eq_zero.mp (congrFun hz j)
        have h0 : γ_core = 0 := by
          rw [← hbal_c.restoreZero_deleteZero, hdel]
          ext j; exact Fin.cases (by simp) (fun _ ↦ rfl) j
        have hg0 : alphabetGcd (0 : Fin 4 → ℤ) = 0 := by
          rw [alphabetGcd_def]; exact Finset.gcd_eq_zero_iff.mpr fun _ _ ↦ rfl
        rw [h0, hg0] at hgcd_c; omega
      have hsub : shortRelSubspace q U_core =
          Submodule.span ℚ {fun j : Fin 3 ↦ (deleteZero γ_core j : ℚ)} := by
        refine le_antisymm ?_ (Submodule.span_le.mpr
          (Set.singleton_subset_iff.mpr (deleteZero_mem_shortRelSubspace hγ_core_mem)))
        rw [shortRelSubspace_def, Submodule.span_le]
        rintro _ ⟨η, hη, rfl⟩
        let η_ext : Fin 5 → ℤ := ![η 0, 0, η 1, η 2, η 3]
        have hη_bal : IsBalanced η_ext := (isBalanced_iff _).mpr (by
          have hs := (isBalanced_iff η).mp hη.1
          rw [Fin.sum_univ_four] at hs; rw [Fin.sum_univ_five]; dsimp [η_ext]; omega)
        have hη_mass : balancedMass η_ext ≤ q := by
          have hm : balancedMass η_ext = balancedMass η := by
            rw [balancedMass_def, balancedMass_def, Fin.sum_univ_five, Fin.sum_univ_four]
            simp [η_ext, add_assoc]
          exact hm.le.trans hη.2.1
        have hη_dot : dotReal U η_ext = 0 := by
          rw [dotReal_def, Fin.sum_univ_five, ← hη.2.2, dotReal_def, Fin.sum_univ_four]
          dsimp [η_ext, U_core, Fin.succAbove]; ring
        obtain ⟨k, hk⟩ := exists_zsmul_eq_of_shortRelRank_one hrU hγ₀ hgγ₀
          ⟨hη_bal, hη_mass, hη_dot⟩
        refine Submodule.mem_span_singleton.mpr ⟨(k : ℚ), ?_⟩
        ext j
        have hj : η j.succ = k * γ_core j.succ := by
          fin_cases j
          · simpa [η_ext, γ_core, Fin.succAbove] using congrFun hk 2
          · simpa [η_ext, γ_core, Fin.succAbove] using congrFun hk 3
          · simpa [η_ext, γ_core, Fin.succAbove] using congrFun hk 4
        simp [deleteZero_apply, hj]
      rw [shortRelRank_def, hsub, finrank_span_singleton hd_ne]
    obtain ⟨S_core, hS0, hmod_c, hS1, hS3⟩ :=
      four_rank_one_model_first_ge_two hq hU_core hrank_c hγ_core_mem hgcd_c
    obtain ⟨hmod_ins, hprim_ins⟩ :=
      isOrderModel_insertOneMulQ (by omega : 1 ≤ q) hU hall_one hmod_c hS0 hS1
    refine ⟨insertOneMulQ q S_core, hprim_ins, hmod_ins, ?_⟩
    rw [alphabetDiam_insertOneMulQ, ← hmass_c]
    exact Int.toNat_le.mpr (by push_cast; nlinarith)
  rcases hend with h1 | h3
  · exact case_one hT hrank hδ hgcd h1
  · obtain ⟨hT', hδ', hgcd', hmass', hrank'⟩ :=
      symRel_shortRelRank_eq hT hrank hδ hgcd true false
    have hz1' : symRel true false δ 1 = 0 := by simpa using h3
    obtain ⟨S', hprim', hmod', hdiam'⟩ := case_one hT' hrank' hδ' hgcd' hz1'
    rw [hmass'] at hdiam'
    exact symModel_lift true hprim' hmod' hdiam'

end ModelNearEnd

section FaceMassDrop

/-- Cumulative prefix sums `j ↦ ∑_{k ≤ j} g k` inverse to `orderBoundaryRow` dot products. -/
def cumGapVec {m : ℕ} (g : Fin m → ℝ) : Fin m → ℝ :=
  fun j ↦ ∑ k : Fin m, if k ≤ j then g k else 0

/-- Definitional unfolding of `cumGapVec`. -/
theorem cumGapVec_def {m : ℕ} (g : Fin m → ℝ) :
    cumGapVec g = fun j ↦ ∑ k : Fin m, if k ≤ j then g k else 0 := by rfl

/-- Pointwise evaluation of `cumGapVec`. -/
@[simp, grind =] theorem cumGapVec_apply {m : ℕ} (g : Fin m → ℝ) (j : Fin m) :
    cumGapVec g j = ∑ k : Fin m, if k ≤ j then g k else 0 := by rfl

/-- Pairing `orderBoundaryRow k` with `cumGapVec g` recovers `g k`. -/
theorem rowDotReal_orderBoundaryRow_cumGapVec {m : ℕ} (g : Fin (m + 1) → ℝ)
    (k : Fin (m + 1)) :
    rowDotReal (orderBoundaryRow k) (cumGapVec g) = g k := by
  rw [rowDotReal_apply]
  rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨j, rfl⟩
  · rw [sum_orderBoundaryRow_zero_mul, cumGapVec_apply]
    rw [Finset.sum_eq_single 0
      (fun x _ hx ↦ by
        have hnot : ¬ x ≤ 0 := fun hle ↦ hx (Fin.le_zero_iff.mp hle)
        simp [hnot])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp
  · rw [sum_orderBoundaryRow_succ_mul, cumGapVec_apply, cumGapVec_apply, ← Finset.sum_sub_distrib]
    have hterm : ∀ x : Fin (m + 1),
        (if x ≤ j.succ then g x else 0) - (if x ≤ j.castSucc then g x else 0) =
          if x = j.succ then g x else 0 := fun x ↦ by
      by_cases hx : x = j.succ
      · subst hx; simp [Fin.not_le.mpr j.castSucc_lt_succ]
      · have hiff : x ≤ j.succ ↔ x ≤ j.castSucc := by
          have hne_val : x.val ≠ j.val + 1 := by
            have := Fin.val_ne_iff.mpr hx; rwa [Fin.val_succ] at this
          simp only [Fin.le_iff_val_le_val, Fin.val_succ, Fin.val_castSucc]
          omega
        simp [hx, hiff]
    rw [Finset.sum_congr rfl fun x _ ↦ hterm x, Finset.sum_ite_eq']; simp

/-- Pairing `deleteZero δ` with `cumGapVec g` equals `∑ k, tailGapRow δ k * g k` for balanced
`δ`. -/
theorem rowDotReal_deleteZero_cumGapVec {m : ℕ} {δ : Fin (m + 2) → ℤ} (hbal : IsBalanced δ)
    (g : Fin (m + 1) → ℝ) :
    rowDotReal (deleteZero δ) (cumGapVec g) =
      ∑ k : Fin (m + 1), (tailGapRow δ k : ℝ) * g k := by
  let U : Fin (m + 2) → ℝ := Fin.cons 0 (cumGapVec g)
  have hgap : ∀ k : Fin (m + 1), U k.succ - U k.castSucc = g k := fun k ↦ by
    rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨j, rfl⟩
    · simp [U]
    · have hj := rowDotReal_orderBoundaryRow_cumGapVec g j.succ
      rw [rowDotReal_apply, sum_orderBoundaryRow_succ_mul] at hj
      simpa [U, Fin.castSucc_succ] using hj
  have h1 : dotReal U δ = ∑ k : Fin (m + 1), (tailGapRow δ k : ℝ) * g k := by
    rw [hbal.dotReal_eq_sum_tailGapRow U]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [hgap k]
  have h2 : dotReal U δ = rowDotReal (deleteZero δ) (cumGapVec g) := by
    rw [dotReal_def, Fin.sum_univ_succ, rowDotReal_apply]
    simp [U, deleteZero_apply]
  exact h2.symm.trans h1

private noncomputable def expandZeroAt {n : ℕ} (i : Fin (n + 1)) (η : Fin (n + 1) → ℤ) :
    Fin (n + 2) → ℤ :=
  Function.extend (i.succ.succAbove) η (fun _ ↦ 0)

private lemma expandZeroAt_succAbove {n : ℕ} (i : Fin (n + 1)) (η : Fin (n + 1) → ℤ)
    (x : Fin (n + 1)) :
    expandZeroAt i η (i.succ.succAbove x) = η x :=
  (Fin.succAbove_right_injective).extend_apply η _ x

private lemma expandZeroAt_self {n : ℕ} (i : Fin (n + 1)) (η : Fin (n + 1) → ℤ) :
    expandZeroAt i η i.succ = 0 :=
  Function.extend_apply' η _ i.succ (by rintro ⟨x, hx⟩; exact Fin.succAbove_ne i.succ x hx)

private lemma isBalanced_expandZeroAt {n : ℕ} (i : Fin (n + 1)) {η : Fin (n + 1) → ℤ}
    (hbal : IsBalanced η) : IsBalanced (expandZeroAt i η) := by
  rw [isBalanced_iff, Fin.sum_univ_succAbove _ i.succ, expandZeroAt_self, zero_add]
  simpa [expandZeroAt_succAbove] using (isBalanced_iff η).mp hbal

private lemma balancedMass_expandZeroAt {n : ℕ} (i : Fin (n + 1)) (η : Fin (n + 1) → ℤ) :
    balancedMass (expandZeroAt i η) = balancedMass η := by
  rw [balancedMass_def, balancedMass_def, Fin.sum_univ_succAbove _ i.succ, expandZeroAt_self]
  simp [expandZeroAt_succAbove]

private lemma rowDotReal_expandZeroAt_mergeAdjacent {n : ℕ} (δ : Fin (n + 2) → ℤ)
    (i : Fin (n + 1)) {x : Fin (n + 1) → ℝ}
    (hcol : rowDotReal (orderBoundaryRow i) x = 0) :
    rowDotReal (deleteZero (expandZeroAt i (mergeAdjacent δ i))) x =
      rowDotReal (deleteZero δ) x := by
  let U : Fin (n + 2) → ℝ := Fin.cons 0 x
  have hU_eq : U i.succ = U i.castSucc := by
    rw [rowDotReal_apply] at hcol
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
    · rw [sum_orderBoundaryRow_zero_mul] at hcol; simpa [U] using hcol
    · rw [sum_orderBoundaryRow_succ_mul] at hcol
      have : x j.succ = x j.castSucc := by linarith
      simpa [U, Fin.castSucc_succ] using this
  have hdotU : ∀ γ : Fin (n + 2) → ℤ, dotReal U γ = rowDotReal (deleteZero γ) x := fun γ ↦ by
    rw [dotReal_def, Fin.sum_univ_succ, rowDotReal_apply]; simp [U, deleteZero_apply]
  rw [← hdotU, ← hdotU, dotReal_def, Fin.sum_univ_succAbove _ i.succ, expandZeroAt_self,
    Int.cast_zero, zero_mul, zero_add]
  simp only [expandZeroAt_succAbove]
  have hsi : i.succ.succAbove i = i.castSucc :=
    Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.mpr (by simp))
  have hterm : ∀ k : Fin (n + 1),
      (mergeAdjacent δ i k : ℝ) * U (i.succ.succAbove k) =
        (δ (i.succ.succAbove k) : ℝ) * U (i.succ.succAbove k) +
        if k = i then (δ i.succ : ℝ) * U i.succ else 0 := fun k ↦ by
    by_cases hk : k = i
    · subst hk
      rw [hsi, mergeAdjacent_apply]
      simp only [Nat.lt_irrefl, ↓reduceIte, hU_eq]
      push_cast; ring
    · have hexp : mergeAdjacent δ i k = δ (i.succ.succAbove k) := by
        rw [mergeAdjacent_apply]
        by_cases hlt : k.val < i.val
        · have hs : i.succ.succAbove k = k.castSucc :=
            Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.mpr (by simp; omega))
          simp [hlt, hs]
        · have hs : i.succ.succAbove k = k.succ :=
            Fin.succAbove_of_le_castSucc _ _ (Fin.le_iff_val_le_val.mpr (by simp; omega))
          have hne_val : k.val ≠ i.val := fun hv ↦ hk (Fin.ext hv)
          simp [hlt, hne_val, hs]
      simp only [hk, ↓reduceIte, add_zero, hexp]
  rw [Finset.sum_congr rfl fun k _ ↦ hterm k, Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ↓reduceIte]
  rw [add_comm, ← Fin.sum_univ_succAbove (fun y : Fin (n + 2) ↦ (δ y : ℝ) * U y) i.succ,
    ← dotReal_def]

/-- **`M-eq:model-mass-drop`**: if collapsing adjacent letters `i` and `i + 1` defines a genuine
ordering facet of a five-letter rank-one `q`-profile (so `tailGapRow (mergeAdjacent δ i)` takes both
signs) and the primitive merged relation `gcdReduce (mergeAdjacent δ i)` has mass `μ'`, then `T`
admits a primitive `q`-model of diameter at most `μ * q ^ 2 + μ' * (q + 1)`. -/
theorem five_rank_one_mass_drop_model {q : ℕ} (hq : 2 ≤ q)
    {T : Fin 5 → ℝ} (hT : StrictMono T) (hrank : shortRelRank q T = 1)
    {δ : Fin 5 → ℤ} (hδ : δ ∈ zeroProfile q T) (hgcd : alphabetGcd δ = 1)
    {i : Fin 4} (hη_ne : mergeAdjacent δ i ≠ 0)
    (hpos : ∃ a : Fin 3, 0 < tailGapRow (mergeAdjacent δ i) a)
    (hneg : ∃ b : Fin 3, tailGapRow (mergeAdjacent δ i) b < 0) :
    ∃ S : Fin 5 → ℤ,
      IsPrimitiveAlphabet S ∧ IsOrderModel q T S ∧
      alphabetDiam S ≤
        balancedMass δ * q ^ 2 + balancedMass (gcdReduce (mergeAdjacent δ i)) * (q + 1) := by
  set μ := balancedMass δ
  let η := mergeAdjacent δ i
  let η₀ := gcdReduce η
  set μ' := balancedMass η₀
  let B_orig : Fin 1 → (Fin 4 → ℤ) := fun _ ↦ deleteZero δ
  have hB_orig_li : LinearIndependent ℚ (fun k j ↦ (B_orig k j : ℚ)) := by
    have hd_ne : deleteZero δ ≠ 0 := fun hz ↦ by
      have h0 : δ = 0 := by
        rw [← hδ.1.restoreZero_deleteZero, hz]
        ext k; exact Fin.cases (by simp) (fun _ ↦ rfl) k
      have : alphabetGcd (0 : Fin 5 → ℤ) = 0 := by
        rw [alphabetGcd_def]; exact Finset.gcd_eq_zero_iff.mpr fun _ _ ↦ rfl
      rw [h0, this] at hgcd; omega
    have hdQ : (fun j : Fin 4 ↦ (deleteZero δ j : ℚ)) ≠ 0 :=
      fun hz ↦ hd_ne (funext fun j ↦ Int.cast_eq_zero.mp (congrFun hz j))
    exact Fintype.linearIndependent_iff.mpr fun c hc k ↦ Fin.eq_zero k ▸
      (smul_eq_zero.mp (by simpa [Fin.sum_univ_one, B_orig] using hc)).resolve_right hdQ
  let L := realKernel q T
  have hL_eq : L = realKernelOfRows B_orig := by
    let uQ : Fin 1 → (Fin 4 → ℚ) := fun k j ↦ (B_orig k j : ℚ)
    have hsp : Submodule.span ℚ (Set.range uQ) = shortRelSubspace q T :=
      Submodule.eq_of_le_of_finrank_eq
        (Submodule.span_le.mpr fun _ ⟨k, hk⟩ ↦ hk ▸ deleteZero_mem_shortRelSubspace hδ)
        (by rw [finrank_span_eq_card hB_orig_li, Fintype.card_fin, ← shortRelRank_def, hrank])
    ext x; rw [mem_realKernel_iff, mem_realKernelOfRows_iff]
    refine ⟨fun hx k ↦ by exact_mod_cast hx (uQ k) (deleteZero_mem_shortRelSubspace hδ),
      fun hx w hw ↦ ?_⟩
    rw [← hsp] at hw; induction hw using Submodule.span_induction with
    | mem _ h => obtain ⟨k, rfl⟩ := h; exact_mod_cast hx k
    | zero => simp
    | add _ _ _ _ h1 h2 => simp [add_mul, Finset.sum_add_distrib, h1, h2]
    | smul _ _ _ h => simp [mul_assoc, ← Finset.mul_sum, h]
  have hdimL : Module.finrank ℝ L = 3 := by
    rw [finrank_realKernel, kernelDim_def, hrank]
  let W₂ := L ⊓ LinearMap.ker (rowDotReal (orderBoundaryRow i))
  have htz_pos : 0 < rowDotReal (orderBoundaryRow i) (translateZero T) := by
    rw [rowDotReal_apply]
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
    · rw [sum_orderBoundaryRow_zero_mul]; exact translateZero_pos hT 0
    · rw [sum_orderBoundaryRow_succ_mul]
      linarith [translateZero_strictMono hT j.castSucc_lt_succ]
  have hli_W₂_orig : LinearIndependent ℚ
      (fun k j ↦ ((Fin.cons (orderBoundaryRow i) B_orig : Fin 2 → Fin 4 → ℤ) k j : ℚ)) :=
    linearIndependent_cons_of_exists_dot_ne_zero hB_orig_li
      ⟨translateZero T, hL_eq ▸ translateZero_mem_realKernel q T,
        by rw [← rowDotReal_apply]; exact htz_pos.ne'⟩
  have hdimW₂ : Module.finrank ℝ W₂ = 2 := by
    have hker : W₂ = realKernelOfRows (Fin.cons (orderBoundaryRow i) B_orig) := by
      change L ⊓ _ = _; rw [hL_eq, realKernelOfRows_cons]
    rw [hker]; exact (finrank_realKernelOfRows hli_W₂_orig).2
  have hfaceW₂ : IsOrderingFace L W₂ := by
    obtain ⟨a, ha⟩ := hpos; obtain ⟨b, hb⟩ := hneg
    have hab : a ≠ b := fun h ↦ by subst h; omega
    obtain ⟨c, hca, hcb⟩ : ∃ c : Fin 3, c ≠ a ∧ c ≠ b := by
      fin_cases a <;> fin_cases b
      · exact absurd rfl hab
      · exact ⟨2, by decide, by decide⟩
      · exact ⟨1, by decide, by decide⟩
      · exact ⟨2, by decide, by decide⟩
      · exact absurd rfl hab
      · exact ⟨0, by decide, by decide⟩
      · exact ⟨1, by decide, by decide⟩
      · exact ⟨0, by decide, by decide⟩
      · exact absurd rfl hab
    let Aa : ℝ := (tailGapRow η a : ℝ)
    let Ab : ℝ := (tailGapRow η b : ℝ)
    let Ac : ℝ := (tailGapRow η c : ℝ)
    have hAa : 0 < Aa := Int.cast_pos.mpr ha
    have hAb : Ab < 0 := Int.cast_lt_zero.mpr hb
    let ga : ℝ := (-Ab + max 0 (-Ac)) / Aa
    let gb : ℝ := (Aa * ga + Ac) / (-Ab)
    have hga : 0 < ga := div_pos (by linarith [le_max_left 0 (-Ac)]) hAa
    have hgb : 0 < gb := div_pos (by
      have hm : Aa * ga = -Ab + max 0 (-Ac) := mul_div_cancel₀ _ hAa.ne'
      linarith [le_max_right 0 (-Ac)]) (neg_pos.mpr hAb)
    let g' : Fin 3 → ℝ := fun m ↦ if m = a then ga else if m = b then gb else 1
    have hg'_pos : ∀ m : Fin 3, 0 < g' m := fun m ↦ by
      dsimp [g']; split_ifs <;> linarith
    have hg'_sum : ∑ m : Fin 3, (tailGapRow η m : ℝ) * g' m = 0 := by
      have huniv : (Finset.univ : Finset (Fin 3)) = {a, b, c} := by
        ext m; fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases m <;> simp_all
      rw [huniv, Finset.sum_insert (by simp [hab, hca.symm]),
        Finset.sum_insert (by simp [hcb.symm]), Finset.sum_singleton]
      dsimp [g']
      simp only [↓reduceIte, hab.symm, hca, hcb]
      have hma : Aa * ga = -Ab + max 0 (-Ac) := mul_div_cancel₀ _ hAa.ne'
      have hmb : (-Ab) * gb = Aa * ga + Ac := mul_div_cancel₀ _ (neg_ne_zero.mpr hAb.ne)
      dsimp [Aa, Ab, Ac] at hma hmb; linarith
    let g : Fin 4 → ℝ := Function.extend i.succAbove g' (fun _ ↦ 0)
    have hg_succAbove : ∀ m : Fin 3, g (i.succAbove m) = g' m := fun m ↦
      (Fin.succAbove_right_injective).extend_apply g' _ m
    have hgi : g i = 0 :=
      Function.extend_apply' g' _ i (by rintro ⟨m, hm⟩; exact Fin.succAbove_ne i m hm)
    let z := cumGapVec g
    have hz_del : rowDotReal (deleteZero δ) z = 0 := by
      rw [rowDotReal_deleteZero_cumGapVec hδ.1 g, Fin.sum_univ_succAbove _ i]
      rw [hgi, mul_zero, zero_add]
      have hconv : (∑ m : Fin 3, (tailGapRow δ (i.succAbove m) : ℝ) * g (i.succAbove m)) =
          ∑ m : Fin 3, (tailGapRow η m : ℝ) * g' m :=
        Finset.sum_congr rfl fun m _ ↦ by
          rw [hg_succAbove m, ← Function.comp_apply (f := tailGapRow δ),
            ← tailGapRow_mergeAdjacent]
      exact hconv.trans hg'_sum
    have hzW₂ : z ∈ W₂ := by
      refine ⟨?_, ?_⟩
      · have hmem : z ∈ realKernelOfRows B_orig := mem_realKernelOfRows_iff.mpr fun k ↦ by
          rw [← rowDotReal_apply]; simpa [B_orig] using hz_del
        rwa [← hL_eq] at hmem
      · change rowDotReal (orderBoundaryRow i) z = 0
        rw [rowDotReal_orderBoundaryRow_cumGapVec, hgi]
    refine (isOrderingFace_iff L W₂).mpr ⟨⟨{i}, fun x ↦ by
      simp [W₂, Submodule.mem_inf, LinearMap.mem_ker]⟩,
      (hasOrderedRelint_iff W₂).mpr ⟨z, mem_orderedCone_iff.mpr ⟨hzW₂, fun k ↦ ?_⟩,
        fun k hk0 x hxW₂ ↦ ?_⟩⟩
    · rw [← rowDotReal_apply, rowDotReal_orderBoundaryRow_cumGapVec]
      by_cases hki : k = i
      · rw [hki, hgi]
      · obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq hki
        rw [hg_succAbove]; exact (hg'_pos m).le
    · by_cases hki : k = i
      · subst hki; rw [← rowDotReal_apply]; exact hxW₂.2
      · obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq hki
        rw [← rowDotReal_apply, rowDotReal_orderBoundaryRow_cumGapVec, hg_succAbove] at hk0
        linarith [hg'_pos m]
  let δ_merged : Fin 5 → ℤ := expandZeroAt i η₀
  have hbal_dm : IsBalanced δ_merged :=
    isBalanced_expandZeroAt i (isBalanced_gcdReduce (isBalanced_mergeAdjacent hδ.1 i))
  have hmass_dm : balancedMass δ_merged = μ' := balancedMass_expandZeroAt i η₀
  let B_merged : Fin 2 → (Fin 4 → ℤ) :=
    Fin.cons (orderBoundaryRow i) (fun _ ↦ deleteZero δ_merged)
  have hker_merged : W₂ = realKernelOfRows B_merged := by
    have hg_pos : 0 < alphabetGcd η := alphabetGcd_pos_of_ne_zero hη_ne
    have hg_ne : (alphabetGcd η : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hg_pos.ne'
    have hmul_row : ∀ y : Fin 5, (alphabetGcd η : ℤ) * δ_merged y = expandZeroAt i η y :=
      fun y ↦ by
        by_cases hy : y = i.succ
        · subst hy; simp [δ_merged, expandZeroAt_self]
        · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hy
          simp only [δ_merged, expandZeroAt_succAbove]
          dsimp [η₀]; rw [gcdReduce_def]
          exact Int.mul_ediv_cancel' (Int.ofNat_dvd_left.mpr (Finset.gcd_dvd (Finset.mem_univ k)))
    ext x
    simp only [W₂, Submodule.mem_inf, LinearMap.mem_ker, hL_eq, mem_realKernelOfRows_iff,
      Fin.forall_fin_two, Fin.forall_fin_one, B_orig, B_merged, Fin.cons_zero, Fin.cons_one,
      rowDotReal_apply]
    refine ⟨fun ⟨hdel, hcol⟩ ↦ ⟨hcol, ?_⟩, fun ⟨hcol, hdm⟩ ↦ ⟨?_, hcol⟩⟩
    · have hexp := rowDotReal_expandZeroAt_mergeAdjacent δ i
        (by rw [rowDotReal_apply]; exact hcol)
      rw [rowDotReal_apply, rowDotReal_apply, hdel] at hexp
      have hscale : (alphabetGcd η : ℝ) * ∑ j : Fin 4, (deleteZero δ_merged j : ℝ) * x j =
          ∑ j : Fin 4, (deleteZero (expandZeroAt i η) j : ℝ) * x j := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hj : (alphabetGcd η : ℝ) * (δ_merged j.succ : ℝ) = (expandZeroAt i η j.succ : ℝ) :=
          by exact_mod_cast hmul_row j.succ
        simp only [deleteZero_apply]
        calc (alphabetGcd η : ℝ) * ((δ_merged j.succ : ℝ) * x j)
            = ((alphabetGcd η : ℝ) * (δ_merged j.succ : ℝ)) * x j := (mul_assoc _ _ _).symm
          _ = (expandZeroAt i η j.succ : ℝ) * x j := by rw [hj]
      rw [hexp] at hscale
      exact (mul_eq_zero.mp hscale).resolve_left hg_ne
    · have hexp := rowDotReal_expandZeroAt_mergeAdjacent δ i
        (by rw [rowDotReal_apply]; exact hcol)
      rw [rowDotReal_apply, rowDotReal_apply] at hexp
      rw [← hexp]
      have hscale : ∑ j : Fin 4, (deleteZero (expandZeroAt i η) j : ℝ) * x j =
          (alphabetGcd η : ℝ) * ∑ j : Fin 4, (deleteZero δ_merged j : ℝ) * x j := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hj : (alphabetGcd η : ℝ) * (δ_merged j.succ : ℝ) = (expandZeroAt i η j.succ : ℝ) :=
          by exact_mod_cast hmul_row j.succ
        simp only [deleteZero_apply]
        calc (expandZeroAt i η j.succ : ℝ) * x j
            = ((alphabetGcd η : ℝ) * (δ_merged j.succ : ℝ)) * x j := by rw [← hj]
          _ = (alphabetGcd η : ℝ) * ((δ_merged j.succ : ℝ) * x j) := mul_assoc _ _ _
      rw [hscale, hdm, mul_zero]
  have hli_merged : LinearIndependent ℚ (fun k j ↦ (B_merged k j : ℚ)) := by
    let r0 : Fin 4 → ℚ := fun j ↦ (orderBoundaryRow i j : ℚ)
    let r1 : Fin 4 → ℚ := fun j ↦ (deleteZero δ_merged j : ℚ)
    have hr0_ne : r0 ≠ 0 := fun hz ↦ by
      have h0 : ∀ j, orderBoundaryRow i j = 0 := fun j ↦ Int.cast_eq_zero.mp (congrFun hz j)
      have := htz_pos; rw [rowDotReal_apply] at this; simp [h0] at this
    by_contra hdep
    rw [Fintype.linearIndependent_iff] at hdep; push Not at hdep
    obtain ⟨c, hc, k_nz, hk_nz⟩ := hdep
    have hc_eq : c 0 • r0 + c 1 • r1 = 0 := by
      ext j; simpa [Fin.sum_univ_two, B_merged, r0, r1] using congrFun hc j
    have hc1_ne : c 1 ≠ 0 := fun h10 ↦ by
      rw [h10, zero_smul, add_zero] at hc_eq
      have hc0_0 : c 0 = 0 := (smul_eq_zero.mp hc_eq).resolve_right hr0_ne
      fin_cases k_nz <;> contradiction
    have hr1_eq : r1 = (-(c 0 / c 1)) • r0 := by
      ext j; have hj := congrFun hc_eq j
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hj ⊢
      field_simp [hc1_ne]; linarith
    have hW₂_eq_ker0 : W₂ = realKernelOfRows (fun _ : Fin 1 ↦ orderBoundaryRow i) := by
      rw [hker_merged]; ext x
      simp only [mem_realKernelOfRows_iff, Fin.forall_fin_two, Fin.forall_fin_one, B_merged,
        Fin.cons_zero, Fin.cons_one]
      refine ⟨fun h ↦ h.1, fun h0 ↦ ⟨h0, ?_⟩⟩
      have hscale : ∑ j : Fin 4, (deleteZero δ_merged j : ℝ) * x j =
          (-(c 0 / c 1) : ℝ) * ∑ j : Fin 4, (orderBoundaryRow i j : ℝ) * x j := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hj :
            (deleteZero δ_merged j : ℝ) = (-(c 0 / c 1) : ℝ) * (orderBoundaryRow i j : ℝ) := by
          have hq_j := congrFun hr1_eq j
          simp only [r0, r1, Pi.smul_apply, smul_eq_mul] at hq_j
          exact_mod_cast hq_j
        rw [hj, mul_assoc]
      rw [hscale, h0, mul_zero]
    have hli_single : LinearIndependent ℚ (fun (_ : Fin 1) j ↦ (orderBoundaryRow i j : ℚ)) :=
      Fintype.linearIndependent_iff.mpr fun d hd k ↦ Fin.eq_zero k ▸
        (smul_eq_zero.mp (by simpa [Fin.sum_univ_one] using hd)).resolve_right hr0_ne
    have hfr3 := (finrank_realKernelOfRows hli_single).2
    rw [← hW₂_eq_ker0, hdimW₂] at hfr3; omega
  obtain ⟨k₀, _, hfaceW₁, hdimW₁_sub, hli_W₁⟩ :=
    exists_ordering_facet hfaceW₂ (by omega : 2 ≤ Module.finrank ℝ W₂) hli_merged hker_merged
  let W₁ := W₂ ⊓ LinearMap.ker (rowDotReal (orderBoundaryRow k₀))
  have hdimW₁ : Module.finrank ℝ W₁ = 1 := by rw [hdimW₁_sub, hdimW₂]
  have hker_W₁ : W₁ = realKernelOfRows (Fin.cons (orderBoundaryRow k₀) B_merged) := by
    ext x
    simp only [W₁, Submodule.mem_inf, LinearMap.mem_ker, hker_merged, realKernelOfRows_cons,
      mem_realKernelOfRows_iff, rowDotReal_apply]
  have hC₁_one : IsFaceChamber W₁ 1 (orderedCone W₁) :=
    isFaceChamber_orderedCone_of_finrank_eq_one hfaceW₁.hasOrderedRelint hdimW₁
  have hC₁_q : IsFaceChamber W₁ q (orderedCone W₁) :=
    isFaceChamber_orderedCone_of_finrank_eq_one hfaceW₁.hasOrderedRelint hdimW₁
  obtain ⟨p₁, hp₁C₁, hp₁_ne⟩ := hC₁_one.exists_not_mem (W' := ⊥) fun hle ↦ by
    have := Submodule.finrank_mono hle; rw [finrank_bot] at this; linarith [hdimW₁]
  obtain ⟨u₁, hu₁C₁, hu₁_ne_bot, _, hu₁_le⟩ :=
    exists_chamber_extreme_ray_outside (by decide : 1 ≤ 4) (le_refl 1) hli_W₁ hker_W₁ hC₁_one
      hp₁C₁ hp₁_ne
  obtain ⟨C₂, hC₂, hC₂_inter⟩ := chamber_extension hfaceW₂ k₀ hC₁_q
  obtain ⟨p₂, hp₂C₂, hp₂_out⟩ := hC₂.exists_not_mem (W' := W₁) fun hle ↦ by
    have := Submodule.finrank_mono hle; linarith [hdimW₁, hdimW₂]
  obtain ⟨u₂, hu₂C₂, hu₂_out, _, hu₂_le⟩ :=
    exists_chamber_extreme_ray_outside (by decide : 1 ≤ 4) (by omega : 1 ≤ q) hli_merged
      hker_merged hC₂ hp₂C₂ hp₂_out
  obtain ⟨C₃, hC₃, hC₃_inter⟩ :=
    chamber_extension (isOrderingFace_self_realKernel q hT) i hC₂
  obtain ⟨p₃, hp₃C₃, hp₃_out⟩ := hC₃.exists_not_mem (W' := W₂) fun hle ↦ by
    have := Submodule.finrank_mono hle; linarith [hdimW₂, hdimL]
  obtain ⟨u₃, hu₃C₃, hu₃_out, _, hu₃_le⟩ :=
    exists_chamber_extreme_ray_outside (by decide : 1 ≤ 4) (by omega : 1 ≤ q) hB_orig_li
      hL_eq hC₃ hp₃C₃ hp₃_out
  have hprod_merged : (∏ j : Fin 2, (balancedMass (restoreZero (B_merged j)) : ℤ)) = (μ' : ℤ) := by
    rw [Fin.prod_univ_two, show B_merged 0 = orderBoundaryRow i from rfl,
      show B_merged 1 = deleteZero δ_merged from rfl,
      balancedMass_restoreZero_orderBoundaryRow, hbal_dm.restoreZero_deleteZero, hmass_dm]
    simp
  have hprod_W₁ : (∏ j : Fin 3,
      (balancedMass (restoreZero
        ((Fin.cons (orderBoundaryRow k₀) B_merged : Fin 3 → Fin 4 → ℤ) j)) : ℤ)) = (μ' : ℤ) := by
    rw [Fin.prod_univ_succ]; simp [balancedMass_restoreZero_orderBoundaryRow, hprod_merged]
  have hprod_orig : (∏ j : Fin 1, (balancedMass (restoreZero (B_orig j)) : ℤ)) = (μ : ℤ) := by
    rw [Fin.prod_univ_one]; simp [B_orig, hδ.1.restoreZero_deleteZero, μ]
  have hu₁_bound : u₁ 3 ≤ (μ' : ℤ) := hu₁_le.trans_eq (by
    rw [hdimW₁, show 1 - 1 = 0 from rfl, pow_zero, mul_one, hprod_W₁])
  have hu₂_bound : u₂ 3 ≤ (μ' : ℤ) * (q : ℤ) := hu₂_le.trans_eq (by
    rw [hdimW₂, show 2 - 1 = 1 from rfl, pow_one, hprod_merged])
  have hu₃_bound : u₃ 3 ≤ (μ : ℤ) * (q : ℤ) ^ 2 := hu₃_le.trans_eq (by
    rw [hdimL, show 3 - 1 = 2 from rfl, hprod_orig])
  have hu₁C₂ : (fun j ↦ (u₁ j : ℝ)) ∈ C₂ := by
    have : (fun j ↦ (u₁ j : ℝ)) ∈ C₂ ∩ (W₁ : Set (Fin 4 → ℝ)) := by
      change _ ∈ C₂ ∩
        ((W₂ ⊓ LinearMap.ker (rowDotReal (orderBoundaryRow k₀)) : Submodule ℝ _) : Set _)
      rw [hC₂_inter]; exact hu₁C₁
    exact this.1
  have hu₁C₃ : (fun j ↦ (u₁ j : ℝ)) ∈ C₃ := by
    have : (fun j ↦ (u₁ j : ℝ)) ∈ C₃ ∩ (W₂ : Set (Fin 4 → ℝ)) := by
      change _ ∈ C₃ ∩
        ((L ⊓ LinearMap.ker (rowDotReal (orderBoundaryRow i)) : Submodule ℝ _) : Set _)
      rw [hC₃_inter]; exact hu₁C₂
    exact this.1
  have hu₂C₃ : (fun j ↦ (u₂ j : ℝ)) ∈ C₃ := by
    have : (fun j ↦ (u₂ j : ℝ)) ∈ C₃ ∩ (W₂ : Set (Fin 4 → ℝ)) := by
      change _ ∈ C₃ ∩
        ((L ⊓ LinearMap.ker (rowDotReal (orderBoundaryRow i)) : Submodule ℝ _) : Set _)
      rw [hC₃_inter]; exact hu₂C₂
    exact this.1
  have hspan_12 : Submodule.span ℝ {fun j ↦ (u₁ j : ℝ), fun j ↦ (u₂ j : ℝ)} = W₂ := by
    have hu₁W₁ : (fun j ↦ (u₁ j : ℝ)) ∈ W₁ := (mem_orderedCone_iff.mp hu₁C₁).1
    have hu₁_nz : (fun j ↦ (u₁ j : ℝ)) ≠ 0 := fun h0 ↦ hu₁_ne_bot ((Submodule.mem_bot ℝ).mpr h0)
    have hsp1 : Submodule.span ℝ {fun j ↦ (u₁ j : ℝ)} = W₁ :=
      Submodule.eq_of_le_of_finrank_eq
        (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hu₁W₁))
        (by rw [finrank_span_singleton hu₁_nz, hdimW₁])
    rw [show ({fun j ↦ (u₁ j : ℝ), fun j ↦ (u₂ j : ℝ)} : Set (Fin 4 → ℝ)) =
      insert (fun j ↦ (u₂ j : ℝ)) {fun j ↦ (u₁ j : ℝ)} by ext; simp [or_comm],
      Submodule.span_insert, hsp1]
    have hu₂W₂ : (fun j ↦ (u₂ j : ℝ)) ∈ W₂ :=
      (mem_orderedCone_iff.mp (hC₂.subset_orderedCone hu₂C₂)).1
    have hsup_le : (ℝ ∙ fun j ↦ (u₂ j : ℝ)) ⊔ W₁ ≤ W₂ :=
      sup_le (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hu₂W₂)) inf_le_left
    have hlt := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne
      (le_sup_right : W₁ ≤ (ℝ ∙ fun j ↦ (u₂ j : ℝ)) ⊔ W₁)
      fun heq ↦ hu₂_out (heq ▸ Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)))
    have hle := Submodule.finrank_mono hsup_le
    exact Submodule.eq_of_le_of_finrank_eq hsup_le (by linarith [hdimW₁, hdimW₂])
  have hspan_123 :
      Submodule.span ℝ {fun j ↦ (u₁ j : ℝ), fun j ↦ (u₂ j : ℝ), fun j ↦ (u₃ j : ℝ)} = L := by
    rw [show ({fun j ↦ (u₁ j : ℝ), fun j ↦ (u₂ j : ℝ), fun j ↦ (u₃ j : ℝ)} :
        Set (Fin 4 → ℝ)) =
      insert (fun j ↦ (u₃ j : ℝ)) {fun j ↦ (u₁ j : ℝ), fun j ↦ (u₂ j : ℝ)} by
        ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto,
      Submodule.span_insert, hspan_12]
    have hu₃L : (fun j ↦ (u₃ j : ℝ)) ∈ L :=
      (mem_orderedCone_iff.mp (hC₃.subset_orderedCone hu₃C₃)).1
    have hsup_le : (ℝ ∙ fun j ↦ (u₃ j : ℝ)) ⊔ W₂ ≤ L :=
      sup_le (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hu₃L)) inf_le_left
    have hlt := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne
      (le_sup_right : W₂ ≤ (ℝ ∙ fun j ↦ (u₃ j : ℝ)) ⊔ W₂)
      fun heq ↦ hu₃_out (heq ▸ Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)))
    have hle := Submodule.finrank_mono hsup_le
    exact Submodule.eq_of_le_of_finrank_eq hsup_le (by linarith [hdimW₂, hdimL])
  let w : Fin 4 → ℤ := u₁ + u₂ + u₃
  let wR : Fin 4 → ℝ := fun j ↦ (w j : ℝ)
  have hwC₃ : wR ∈ C₃ := by
    have heq : wR = (fun j ↦ (u₁ j : ℝ)) + (fun j ↦ (u₂ j : ℝ)) + (fun j ↦ (u₃ j : ℝ)) := by
      ext j; simp [wR, w]
    rw [heq]; exact hC₃.add_mem (hC₃.add_mem hu₁C₃ hu₂C₃) hu₃C₃
  have hvan3 : ∀ r : Fin 4 → ℤ,
      0 ≤ rowDotReal r (fun j ↦ (u₁ j : ℝ)) →
      0 ≤ rowDotReal r (fun j ↦ (u₂ j : ℝ)) →
      0 ≤ rowDotReal r (fun j ↦ (u₃ j : ℝ)) →
      rowDotReal r wR = 0 → rowDotReal r (translateZero T) = 0 :=
    fun r h1 h2 h3 hrw ↦ by
      have hsum : rowDotReal r (fun j ↦ (u₁ j : ℝ)) + rowDotReal r (fun j ↦ (u₂ j : ℝ)) +
          rowDotReal r (fun j ↦ (u₃ j : ℝ)) = 0 := by
        have hw_eq :
            wR = (fun j ↦ (u₁ j : ℝ)) + (fun j ↦ (u₂ j : ℝ)) + (fun j ↦ (u₃ j : ℝ)) := by
          ext j; simp [wR, w]
        rw [hw_eq, map_add, map_add] at hrw; exact hrw
      have hr1 : rowDotReal r (fun j ↦ (u₁ j : ℝ)) = 0 := by linarith
      have hr2 : rowDotReal r (fun j ↦ (u₂ j : ℝ)) = 0 := by linarith
      have hr3 : rowDotReal r (fun j ↦ (u₃ j : ℝ)) = 0 := by linarith
      have hker : L ≤ LinearMap.ker (rowDotReal r) := by
        rw [← hspan_123, Submodule.span_le]
        rintro _ (rfl | rfl | rfl) <;> assumption
      exact hker (translateZero_mem_realKernel q T)
  have hw_ord : ∀ k : Fin 4, 0 < ∑ j, (orderBoundaryRow k j : ℝ) * wR j := fun k ↦ by
    have h1 := (mem_orderedCone_iff.mp (hC₃.subset_orderedCone hu₁C₃)).2 k
    have h2 := (mem_orderedCone_iff.mp (hC₃.subset_orderedCone hu₂C₃)).2 k
    have h3 := (mem_orderedCone_iff.mp (hC₃.subset_orderedCone hu₃C₃)).2 k
    have hw_nn := (mem_orderedCone_iff.mp (hC₃.subset_orderedCone hwC₃)).2 k
    refine lt_of_le_of_ne hw_nn fun heq ↦ ?_
    rw [← rowDotReal_apply] at h1 h2 h3
    have htz := hvan3 (orderBoundaryRow k) h1 h2 h3 (by rw [rowDotReal_apply]; exact heq.symm)
    rw [rowDotReal_apply] at htz
    rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨j, rfl⟩
    · rw [sum_orderBoundaryRow_zero_mul] at htz; linarith [translateZero_pos hT 0]
    · rw [sum_orderBoundaryRow_succ_mul] at htz
      linarith [translateZero_strictMono hT j.castSucc_lt_succ]
  let S₀ : Fin 5 → ℤ := Fin.cons 0 w
  have hS₀_sm : StrictMono S₀ := by
    refine Fin.strictMono_iff_lt_succ.mpr fun k ↦ Fin.cases (by
      have h0 := hw_ord 0; rw [sum_orderBoundaryRow_zero_mul] at h0
      exact Int.cast_pos.mp h0) (fun j ↦ by
      have hj := hw_ord j.succ; rw [sum_orderBoundaryRow_succ_mul] at hj
      rw [Fin.castSucc_succ j]; simp only [S₀, Fin.cons_succ]
      exact (Int.cast_lt (R := ℝ)).mp (by dsimp [wR] at hj; linarith)) k
  have hS₀_mod : IsOrderModel q T S₀ := by
    refine isOrderModel_iff_int.mpr ⟨hT, hS₀_sm, fun γ hbal hmass ↦ ?_⟩
    have hwL : wR ∈ L := (mem_orderedCone_iff.mp (hC₃.subset_orderedCone hwC₃)).1
    have hdot_eq : (dotInt S₀ γ : ℝ) = ∑ j : Fin 4, (deleteZero γ j : ℝ) * wR j := by
      have h0 : γ 0 = -∑ j : Fin 4, γ j.succ := by
        have hs : γ 0 + ∑ j : Fin 4, γ j.succ = 0 := by
          rw [← Fin.sum_univ_succ]; exact (isBalanced_iff γ).mp hbal
        omega
      rw [dotInt_def, Fin.sum_univ_succ, h0]; simp [S₀, wR, deleteZero_apply]
    refine ⟨fun hdotT ↦ ?_, fun hdotS ↦ by_contra fun hdotT ↦ ?_⟩
    · have h0 : ∑ j : Fin 4, (deleteZero γ j : ℝ) * wR j = 0 := by
        exact_mod_cast (mem_realKernel_iff.mp hwL) _
          (deleteZero_mem_shortRelSubspace ⟨hbal, hmass, hdotT⟩)
      rw [← hdot_eq, Int.cast_eq_zero] at h0; exact h0
    · obtain ⟨⟨σ, hσ, hC_eq⟩, _⟩ := (isFaceChamber_iff L q C₃).mp hC₃
      have hmem : deleteZero γ ∈ shortHyperplanes 4 q := by
        rw [mem_shortHyperplanes_iff, hbal.restoreZero_deleteZero]; exact hmass
      have hact : ∃ y ∈ L, ∑ j, (deleteZero γ j : ℝ) * y j ≠ 0 :=
        ⟨translateZero T, translateZero_mem_realKernel q T,
          by rw [← hbal.dotReal_eq_sum_translateZero T]; exact hdotT⟩
      have h1 : 0 ≤ rowDotReal (σ (deleteZero γ) • deleteZero γ) (fun j ↦ (u₁ j : ℝ)) := by
        rw [hC_eq] at hu₁C₃; simpa [Finset.mul_sum, mul_assoc] using hu₁C₃.2 _ hmem hact
      have h2 : 0 ≤ rowDotReal (σ (deleteZero γ) • deleteZero γ) (fun j ↦ (u₂ j : ℝ)) := by
        rw [hC_eq] at hu₂C₃; simpa [Finset.mul_sum, mul_assoc] using hu₂C₃.2 _ hmem hact
      have h3 : 0 ≤ rowDotReal (σ (deleteZero γ) • deleteZero γ) (fun j ↦ (u₃ j : ℝ)) := by
        rw [hC_eq] at hu₃C₃; simpa [Finset.mul_sum, mul_assoc] using hu₃C₃.2 _ hmem hact
      have hw0 : rowDotReal (σ (deleteZero γ) • deleteZero γ) wR = 0 := by
        change dotInt S₀ γ = 0 at hdotS
        rw [rowDotReal_apply]
        simp only [Pi.smul_apply, smul_eq_mul, Int.cast_mul, mul_assoc,
          ← Finset.mul_sum, ← hdot_eq, hdotS, Int.cast_zero, mul_zero]
      have hvan := hvan3 (σ (deleteZero γ) • deleteZero γ) h1 h2 h3 hw0
      simp only [rowDotReal_apply, Pi.smul_apply, smul_eq_mul, Int.cast_mul, mul_assoc,
        ← Finset.mul_sum, ← hbal.dotReal_eq_sum_translateZero T, mul_eq_zero] at hvan
      exact hdotT (hvan.resolve_left (by rcases hσ (deleteZero γ) with hs | hs <;> simp [hs]))
  have hS₀_diam : (alphabetDiam S₀ : ℤ) = w 3 := by
    rw [intCast_alphabetDiam_succ hS₀_sm.monotone]
    exact sub_zero (w 3)
  have hw3_le : w 3 ≤ (μ : ℤ) * (q : ℤ) ^ 2 + (μ' : ℤ) * ((q : ℤ) + 1) := by
    change u₁ 3 + u₂ 3 + u₃ 3 ≤ _; linarith
  exact ⟨gcdReduce S₀, isPrimitiveAlphabet_gcdReduce (by decide : 2 ≤ 5) hS₀_sm (by decide) rfl,
    isOrderModel_gcdReduce (by decide : 2 ≤ 5) hS₀_mod,
    Int.ofNat_le.mp (((Int.ofNat_le.mpr (alphabetDiam_gcdReduce_le hS₀_sm.monotone)).trans_eq
      hS₀_diam).trans hw3_le |>.trans_eq (by push_cast; rfl))⟩

end FaceMassDrop

end Papers.arxiv_2609_08915
