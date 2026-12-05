module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hyunho Cha, Jungwoo Lee, "Disjoint Bell
   measurements enable near-projective GHZ certification", arXiv:2606.09947,
   https://arxiv.org/abs/2606.09947. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.Bounds.Defs
public import Mathlib.Topology.Order.Basic
public import Papers.arxiv_2606_09947.SpectralGap
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Data.Finset.NoncommProd

/-!
# Optimality Inside the Bell-Matching Family and Comparison with Local Pauli Verification

This module formalizes Sections 6 and 7 of Hyunho Cha and Jungwoo Lee,
*Disjoint Bell measurements enable near-projective GHZ certification* (`arXiv:2606.09947`),
together with concrete non-degenerate non-vacuity witnesses on even (`n = 4`) and odd (`n = 5`)
qubit systems.

## Main definitions

* `Papers.arxiv_2606_09947.condPassEffect`: conditional pass effect `E_Q = ∑_o r(o) Π_{Q, o}`
  for a classical postprocessing rule `r` on the Bell-matching measurement for `Q`.
* `Papers.arxiv_2606_09947.BellMatchingStrategy`: a perfect-completeness randomized
  Bell-matching strategy (Section 6, Definition 6 / `def:family`).
* `Papers.arxiv_2606_09947.uniformBMCertStrategy`: the uniform BM-Cert strategy as an element of
  `BellMatchingStrategy n`.
* `Papers.arxiv_2606_09947.pauliSampleComplexity`: certified sample complexity
  `N_Pauli(ε, δ)` for the optimal local Pauli GHZ verifier with spectral gap `2 / 3` (Section 7).

## Main results

* `Papers.arxiv_2606_09947.bellMatchingPOVM_prob_ghzState`,
  `Papers.arxiv_2606_09947.acceptProb_eq_one_of_bmCertAccept`,
  `Papers.arxiv_2606_09947.piQ_le_condPassEffect`: Lemma 9 (`lem:forced-outcomes`).
* `Papers.arxiv_2606_09947.betaBM_le_secondEigenvalue`,
  `Papers.arxiv_2606_09947.spectralGap_le_nuBM`,
  `Papers.arxiv_2606_09947.optimal_bellMatching_family`: Theorem 2 (`thm:optimal-family`).
* `Papers.arxiv_2606_09947.nuBM_gt_two_thirds`,
  `Papers.arxiv_2606_09947.tendsto_bm_div_pauli_sampleComplexity`,
  `Papers.arxiv_2606_09947.tendsto_nuBM_atTop`,
  `Papers.arxiv_2606_09947.tendsto_bm_pauli_asymptotic_ratio_atTop`: Section 7 comparison.
-/

public section

namespace Papers.arxiv_2606_09947

open Matrix Finset Filter Topology Cslib.Quantum Cslib.BitString QuasiPerfectMatching
open scoped InnerProductSpace ComplexOrder MatrixOrder

section Helpers

private theorem posSemidef_finset_sum_c {ι α : Type*} (s : Finset α) (f : α → Matrix ι ι ℂ)
    (hf : ∀ a ∈ s, (f a).PosSemidef) : (∑ a ∈ s, f a).PosSemidef := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Matrix.PosSemidef.zero
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private theorem pmf_sum_toReal_eq_one {α : Type*} [Fintype α] (p : PMF α) :
    ∑ a : α, (p a).toReal = 1 := by
  have h1 : ∑ a : α, p a = 1 := by
    rw [← tsum_fintype (L := SummationFilter.unconditional _)]
    exact p.tsum_coe
  have hne : ∀ a ∈ (Finset.univ : Finset α), p a ≠ ⊤ := fun a _ ↦ p.apply_ne_top a
  have h2 := ENNReal.toReal_sum hne
  rw [h1, ENNReal.toReal_one] at h2
  exact h2.symm

private theorem prod_signVal_eq_signVal_sum {α : Type*} (s : Finset α) (x : α → Bool) :
    (∏ a ∈ s, signVal (x a)) = signVal (∑ a ∈ s, x a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty]
    change (1 : ℝ) = signVal false
    exact signVal_false.symm
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih]
    change signVal (x a) * signVal (∑ b ∈ s, x b) = signVal (x a ^^ ∑ b ∈ s, x b)
    cases x a <;> cases ∑ b ∈ s, x b <;> simp [signVal_false, signVal_true]

private theorem inner_ket_ket {ι : Type*} [Fintype ι] [DecidableEq ι] (x y : ι → Bool) :
    ⟪ket x, ket y⟫_ℂ = if x = y then 1 else 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, ket_apply, Pi.star_apply]
  rw [Finset.sum_eq_single x]
  · by_cases hxy : x = y
    · subst hxy; simp
    · simp [hxy]
  · intro z _ hzx; simp [hzx]
  · intro h; exact absurd (Finset.mem_univ x) h

private theorem inner_ghzState_pauliXOn {n : ℕ} (hn : 1 ≤ n) (S : Finset (Fin n)) :
    ⟪ghzState n, WithLp.toLp 2 (pauliXOn S *ᵥ (ghzState n).ofLp)⟫_ℂ =
      if S = ∅ ∨ S = Finset.univ then 1 else 0 := by
  by_cases hE : S = ∅
  · subst hE
    rw [pauliXOn_empty, Matrix.one_mulVec]
    have hEq : WithLp.toLp 2 (ghzState n).ofLp = ghzState n := rfl
    rw [hEq, inner_self_eq_norm_sq_to_K, norm_ghzState hn]
    simp
  · by_cases hU : S = Finset.univ
    · subst hU
      rw [pauliXOn_univ, pauliXAll_mulVec_ghzState]
      have hEq : WithLp.toLp 2 (ghzState n).ofLp = ghzState n := rfl
      rw [hEq, inner_self_eq_norm_sq_to_K, norm_ghzState hn]
      simp
    · simp only [hE, hU, or_self, ↓reduceIte]
      have hne0 : indicatorBit S ≠ allZero n := by
        intro h
        apply hE
        ext i
        have hi := congrFun h i
        simp [indicatorBit_apply] at hi
        simp [hi]
      have hne1 : indicatorBit S ≠ allOne n := by
        intro h
        apply hU
        ext i
        have hi := congrFun h i
        simp [indicatorBit_apply] at hi
        simp [hi]
      have hadd0 : allZero n + indicatorBit S = indicatorBit S := by
        ext i
        rw [Pi.add_apply, allZero_apply]
        change (false ^^ indicatorBit S i) = indicatorBit S i
        simp
      have hadd1 : allOne n + indicatorBit S = bitCompl (indicatorBit S) := by
        ext i
        rw [Pi.add_apply, allOne_apply, bitCompl_apply]
        change (true ^^ indicatorBit S i) = !(indicatorBit S i)
        cases indicatorBit S i <;> rfl
      have hcne0 : bitCompl (indicatorBit S) ≠ allZero n := fun h ↦
        hne1 (by simpa using congrArg bitCompl h)
      have hcne1 : bitCompl (indicatorBit S) ≠ allOne n := fun h ↦
        hne0 (by simpa using congrArg bitCompl h)
      have hket_eq : ghzState n =
          (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (ket (allZero n) + ket (allOne n)) := by
        apply WithLp.ofLp_injective 2
        ext x
        simp [ghzState_apply, ket_apply, mul_add]
      have hact : WithLp.toLp 2 (pauliXOn S *ᵥ (ghzState n).ofLp) =
          (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
            (ket (indicatorBit S) + ket (bitCompl (indicatorBit S))) := by
        apply WithLp.ofLp_injective 2
        rw [hket_eq]
        simp only [WithLp.ofLp_smul, WithLp.ofLp_add, Matrix.mulVec_smul,
          Matrix.mulVec_add, pauliXOn_mulVec_ket, hadd0, hadd1]
      rw [hact, hket_eq]
      simp only [inner_smul_left, inner_smul_right, inner_add_left, inner_add_right, inner_ket_ket,
        hne0.symm, hne1.symm, hcne0.symm, hcne1.symm, ↓reduceIte, add_zero, mul_zero]

private theorem pairwise_commute_signProj_pauliXOn {n : ℕ}
    (s : Finset (Finset (Fin n))) (x : Finset (Fin n) → Bool) :
    (s : Set (Finset (Fin n))).Pairwise
      (Function.onFun Commute fun b ↦ signProj (pauliXOn b) (x b)) :=
  fun b₁ _ b₂ _ _ ↦ commute_signProj (commute_pauliXOn b₁ b₂) _ _

private theorem noncommProd_signProj_pauliXOn_expand {n : ℕ}
    (s : Finset (Finset (Fin n))) (hdisj : (s : Set (Finset (Fin n))).PairwiseDisjoint id)
    (x : Finset (Fin n) → Bool) :
    s.noncommProd (fun b ↦ signProj (pauliXOn b) (x b))
        (pairwise_commute_signProj_pauliXOn s x) =
      (((2 : ℝ)⁻¹ ^ s.card : ℝ) : ℂ) •
        ∑ t ∈ s.powerset, ((∏ b ∈ t, signVal (x b) : ℝ) : ℂ) • pauliXOn (t.biUnion id) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.noncommProd_empty, Finset.card_empty, pow_zero, Complex.ofReal_one, one_smul,
      Finset.powerset_empty, Finset.sum_singleton, Finset.prod_empty, Complex.ofReal_one, one_smul,
      Finset.biUnion_empty, pauliXOn_empty]
  | @insert a s ha ih =>
    have hdisj' : (s : Set (Finset (Fin n))).PairwiseDisjoint id :=
      hdisj.subset (Finset.coe_subset.mpr (Finset.subset_insert a s))
    have hprod_step :
        (insert a s).noncommProd (fun b ↦ signProj (pauliXOn b) (x b))
          (pairwise_commute_signProj_pauliXOn (insert a s) x) =
        signProj (pauliXOn a) (x a) *
          s.noncommProd (fun b ↦ signProj (pauliXOn b) (x b))
            (pairwise_commute_signProj_pauliXOn s x) :=
      Finset.noncommProd_insert_of_notMem _ _ _ _ ha
    rw [hprod_step, ih hdisj', Finset.card_insert_of_notMem ha, Finset.powerset_insert]
    have hdisj_ps : Disjoint s.powerset (s.powerset.image (insert a)) := by
      rw [Finset.disjoint_left]
      intro t ht himg
      rw [Finset.mem_powerset] at ht
      rw [Finset.mem_image] at himg
      rcases himg with ⟨u, _, rfl⟩
      exact ha (ht (Finset.mem_insert_self a u))
    rw [Finset.sum_union hdisj_ps]
    have hinj : Set.InjOn (insert a) (s.powerset : Set (Finset (Finset (Fin n)))) := by
      intro t₁ ht₁ t₂ ht₂ h
      have h1 : a ∉ t₁ := fun hmem ↦ ha (Finset.mem_powerset.mp ht₁ hmem)
      have h2 : a ∉ t₂ := fun hmem ↦ ha (Finset.mem_powerset.mp ht₂ hmem)
      have heq := congrArg (fun u ↦ u.erase a) h
      simpa [Finset.erase_insert h1, Finset.erase_insert h2] using heq
    rw [Finset.sum_image hinj]
    have hmul_image :
        pauliXOn a * (∑ t ∈ s.powerset, ((∏ b ∈ t, signVal (x b) : ℝ) : ℂ) •
          pauliXOn (t.biUnion id)) =
        ∑ t ∈ s.powerset, ((∏ b ∈ t, signVal (x b) : ℝ) : ℂ) •
          pauliXOn ((insert a t).biUnion id) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      rw [Matrix.mul_smul, Finset.biUnion_insert, id_eq]
      have hdt : Disjoint a (t.biUnion id) := by
        rw [Finset.disjoint_biUnion_right]
        intro c hc
        have hcs : c ∈ s := Finset.mem_powerset.mp ht hc
        exact hdisj (Finset.mem_coe.mpr (Finset.mem_insert_self a s))
          (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hcs)) (fun heq ↦ ha (heq ▸ hcs))
      rw [← pauliXOn_union_of_disjoint hdt]
    have hsum_img :
        (signVal (x a) : ℂ) • ∑ t ∈ s.powerset, ((∏ b ∈ t, signVal (x b) : ℝ) : ℂ) •
          pauliXOn ((insert a t).biUnion id) =
        ∑ t ∈ s.powerset, ((∏ b ∈ insert a t, signVal (x b) : ℝ) : ℂ) •
          pauliXOn ((insert a t).biUnion id) := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      have hat : a ∉ t := fun hmem ↦ ha (Finset.mem_powerset.mp ht hmem)
      rw [Finset.prod_insert hat, Complex.ofReal_mul, smul_smul]
    rw [signProj, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.one_mul,
      Matrix.smul_mul, hmul_image, hsum_img, smul_smul]
    congr 1
    rw [pow_succ', Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_ofNat]

private theorem inner_hermitian_mulVec {ι : Type*} [Fintype ι] {A : Matrix ι ι ℂ}
    (hA : A.IsHermitian) (u v : EuclideanSpace ℂ ι) :
    ⟪u, WithLp.toLp 2 (A *ᵥ v.ofLp)⟫_ℂ = ⟪WithLp.toLp 2 (A *ᵥ u.ofLp), v⟫_ℂ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
  change (A *ᵥ v.ofLp) ⬝ᵥ star u.ofLp = v.ofLp ⬝ᵥ star (A *ᵥ u.ofLp)
  rw [dotProduct_comm, dotProduct_comm v.ofLp, star_mulVec, hA.eq, dotProduct_mulVec]

end Helpers

section BellMatchingFamily

/-- Conditional pass effect `E_Q = ∑_o r(o) Π_{Q, o}` for a randomized or deterministic classical
postprocessing rule `r : BellMatchingOutcome Q → ℝ` on matching `Q` (Section 6, Definition 6). -/
noncomputable def condPassEffect {n : ℕ} (Q : QuasiPerfectMatching (Fin n))
    (r : BellMatchingOutcome Q → ℝ) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  ∑ o : BellMatchingOutcome Q, (r o : ℂ) • bellMatchingEffect Q o

/-- If `0 ≤ r o ≤ 1` for all outcomes `o`, then `condPassEffect Q r` is a valid test effect. -/
theorem isTestEffect_condPassEffect {n : ℕ} (Q : QuasiPerfectMatching (Fin n))
    {r : BellMatchingOutcome Q → ℝ} (hr0 : ∀ o, 0 ≤ r o) (hr1 : ∀ o, r o ≤ 1) :
    IsTestEffect (condPassEffect Q r) := by
  rw [isTestEffect_iff]
  refine ⟨Matrix.le_iff.mpr ?_, Matrix.le_iff.mpr ?_⟩
  · rw [sub_zero]
    refine posSemidef_finset_sum_c Finset.univ _ fun o _ ↦ ?_
    have hnn : (0 : ℂ) ≤ (r o : ℂ) := Complex.le_def.mpr ⟨hr0 o, rfl⟩
    exact (posSemidef_bellMatchingEffect Q o).smul hnn
  · have hsub : 1 - condPassEffect Q r =
        ∑ o : BellMatchingOutcome Q, ((1 - r o : ℝ) : ℂ) • bellMatchingEffect Q o := by
      rw [← sum_bellMatchingEffect Q, condPassEffect, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun o _ ↦ ?_
      rw [Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul]
    rw [hsub]
    refine posSemidef_finset_sum_c Finset.univ _ fun o _ ↦ ?_
    have hnn : (0 : ℂ) ≤ ((1 - r o : ℝ) : ℂ) := by
      rw [Complex.le_def]
      exact ⟨by simp; linarith [hr1 o], rfl⟩
    exact (posSemidef_bellMatchingEffect Q o).smul hnn

/-- Pass probability of `condPassEffect Q r` equals `∑_o r(o) Tr(Π_{Q, o} ρ)`. -/
theorem passProb_condPassEffect {n : ℕ} (Q : QuasiPerfectMatching (Fin n))
    (r : BellMatchingOutcome Q → ℝ) (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    passProb (condPassEffect Q r) ρ =
      ∑ o : BellMatchingOutcome Q, r o * passProb (bellMatchingEffect Q o) ρ :=
  passProb_sum_smul Finset.univ r (bellMatchingEffect Q) ρ

/-- Deterministic BM-Cert postprocessing recovers the projector `Π_Q`. -/
theorem condPassEffect_bmCertAccept_eq_piQ {n : ℕ} (Q : QuasiPerfectMatching (Fin n)) :
    condPassEffect Q (fun o ↦ if bmCertAccept Q o = true then 1 else 0) = piQ Q := by
  rw [condPassEffect, piQ_eq_sum_bellMatchingEffect, Finset.sum_filter]
  refine Finset.sum_congr rfl fun o _ ↦ ?_
  split_ifs <;> simp

/-- **Definition 6 (`def:family`, Perfect-completeness Bell-matching strategy)**:
a randomized single-copy verification strategy that samples a quasi-perfect matching `Q` from a
distribution `dist`, performs the Bell-matching measurement for `Q`, accepts outcome `o` with
probability `acceptProb Q o ∈ [0, 1]`, and accepts `|G_n⟩` with probability `1`. -/
@[ext]
structure BellMatchingStrategy (n : ℕ) where
  /-- Probability distribution over quasi-perfect matchings of `Fin n`. -/
  dist : PMF (QuasiPerfectMatching (Fin n))
  /-- Classical randomized acceptance probability `r_Q(o) ∈ [0, 1]`. -/
  acceptProb : (Q : QuasiPerfectMatching (Fin n)) → BellMatchingOutcome Q → ℝ
  /-- Acceptance probabilities are nonnegative. -/
  acceptProb_nonneg : ∀ Q o, 0 ≤ acceptProb Q o
  /-- Acceptance probabilities are at most `1`. -/
  acceptProb_le_one : ∀ Q o, acceptProb Q o ≤ 1
  /-- Global perfect completeness: `|G_n⟩` is accepted with probability `1`. -/
  perfectCompleteness :
    passProb (verificationMixture dist (fun Q ↦ condPassEffect Q (acceptProb Q)))
      (pureState (ghzState n)) = 1

namespace BellMatchingStrategy

/-- Verification operator `Ω = ∑_Q p(Q) E_Q` of a Bell-matching strategy (Section 6). -/
noncomputable def verificationOp {n : ℕ} (S : BellMatchingStrategy n) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  verificationMixture S.dist (fun Q ↦ condPassEffect Q (S.acceptProb Q))

/-- The verification operator of any `BellMatchingStrategy` is a valid test effect. -/
theorem isTestEffect_verificationOp {n : ℕ} (S : BellMatchingStrategy n) :
    IsTestEffect S.verificationOp :=
  isTestEffect_verificationMixture S.dist _ fun Q ↦
    isTestEffect_condPassEffect Q (S.acceptProb_nonneg Q) (S.acceptProb_le_one Q)

/-- Every `BellMatchingStrategy` has perfect completeness `Ω |G_n⟩ = |G_n⟩` for `n ≥ 1`. -/
theorem hasPerfectCompleteness {n : ℕ} (hn : 1 ≤ n) (S : BellMatchingStrategy n) :
    HasPerfectCompleteness S.verificationOp (ghzState n) :=
  (hasPerfectCompleteness_iff_passProb_pureState_eq_one
    S.isTestEffect_verificationOp (norm_ghzState hn)).mpr S.perfectCompleteness

end BellMatchingStrategy

/-- The uniform BM-Cert protocol as a `BellMatchingStrategy` for `n ≥ 1`. -/
noncomputable def uniformBMCertStrategy (n : ℕ) (hn : 1 ≤ n) : BellMatchingStrategy n where
  dist := Cslib.Probability.PMF.uniformOfFintype (QuasiPerfectMatching (Fin n))
  acceptProb := fun Q o ↦ if bmCertAccept Q o = true then 1 else 0
  acceptProb_nonneg := fun Q o ↦ by split_ifs <;> norm_num
  acceptProb_le_one := fun Q o ↦ by split_ifs <;> norm_num
  perfectCompleteness := by
    have hfun : (fun Q : QuasiPerfectMatching (Fin n) ↦
        condPassEffect Q (fun o ↦ if bmCertAccept Q o = true then 1 else 0)) = piQ := by
      funext Q
      exact condPassEffect_bmCertAccept_eq_piQ Q
    rw [hfun, verificationMixture_uniformOfFintype, ← omegaBM_eq_avg]
    exact (hasPerfectCompleteness_iff_passProb_pureState_eq_one
      (isTestEffect_omegaBM n) (norm_ghzState hn)).mp (hasPerfectCompleteness_omegaBM n)

/-- The verification operator of `uniformBMCertStrategy` equals `omegaBM n`. -/
theorem verificationOp_uniformBMCertStrategy (n : ℕ) (hn : 1 ≤ n) :
    (uniformBMCertStrategy n hn).verificationOp = omegaBM n := by
  unfold BellMatchingStrategy.verificationOp uniformBMCertStrategy
  have hfun : (fun Q : QuasiPerfectMatching (Fin n) ↦
      condPassEffect Q (fun o ↦ if bmCertAccept Q o = true then 1 else 0)) = piQ := by
    funext Q
    exact condPassEffect_bmCertAccept_eq_piQ Q
  rw [hfun, verificationMixture_uniformOfFintype, ← omegaBM_eq_avg]

end BellMatchingFamily

section ForcedOutcomes

/-- **Lemma 9 (`lem:forced-outcomes`, exact outcome probabilities on `|G_n⟩`)**:
For `n ≥ 1`, any quasi-perfect matching `Q`, and any outcome `o = (z, x)` of `bellMatchingPOVM Q`,
the outcome probability on `|G_n⟩` is `2^{1 - |blocks(Q)|}` if `o` is accepted by BM-Cert, and
`0` otherwise. -/
theorem bellMatchingPOVM_prob_ghzState {n : ℕ} (hn : 1 ≤ n)
    (Q : QuasiPerfectMatching (Fin n)) (o : BellMatchingOutcome Q) :
    (bellMatchingPOVM Q).prob (ghzState n) o =
      if bmCertAccept Q o = true then (2 : ℝ)⁻¹ ^ (Q.blocks.card - 1) else 0 := by
  rw [bellMatchingPOVM_prob, passProb_pureState, bellMatchingEffect_mulVec]
  let hZ := pairwise_commute_attach_signProj Q.pairs pauliZOn
    (pairwise_commute_pauliZOn Q.pairs) o.1
  let hX := pairwise_commute_attach_signProj Q.blocks pauliXOn
    (pairwise_commute_pauliXOn Q.blocks) o.2
  set PZ := Q.pairs.attach.noncommProd (fun e ↦ signProj (pauliZOn e.1) (o.1 e)) hZ
  set PX := Q.blocks.attach.noncommProd (fun b ↦ signProj (pauliXOn b.1) (o.2 b)) hX
  have hPZ_herm : PZ.IsHermitian :=
    isHermitian_noncommProd _ _ hZ fun e _ ↦ isHermitian_signProj (isHermitian_pauliZOn e.1) _
  rw [inner_hermitian_mulVec hPZ_herm]
  by_cases hz : ∀ e, o.1 e = false
  · have hPZ_ghz : PZ *ᵥ (ghzState n).ofLp = (ghzState n).ofLp := by
      refine Finset.noncommProd_induction Q.pairs.attach
        (fun e ↦ signProj (pauliZOn e.1) (o.1 e)) hZ
        (fun M ↦ M *ᵥ (ghzState n).ofLp = (ghzState n).ofLp) ?_ (by simp) ?_
      · intro A B hA hB
        rw [← Matrix.mulVec_mulVec, hB, hA]
      · intro e _
        rw [hz e, signProj, Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec,
          Matrix.smul_mulVec, pauliZOn_pair_mulVec_ghzState (Q.card_eq_two_of_mem_pairs e.2)]
        simp only [signVal_false, Complex.ofReal_one, one_smul, ← two_smul ℂ, smul_smul]
        norm_num
    rw [hPZ_ghz]
    have hEq_ghz : WithLp.toLp 2 (ghzState n).ofLp = ghzState n := rfl
    rw [hEq_ghz]
    -- Rewrite `PX` as a non-attached `noncommProd` over `Q.blocks`, then expand over subsets.
    let xExt : Finset (Fin n) → Bool := fun b ↦ if hb : b ∈ Q.blocks then o.2 ⟨b, hb⟩ else false
    have hPX_eq : PX = Q.blocks.noncommProd (fun b ↦ signProj (pauliXOn b) (xExt b))
        (pairwise_commute_signProj_pauliXOn Q.blocks xExt) := by
      refine Finset.noncommProd_bij _ _ _ _ (fun (b : {b // b ∈ Q.blocks}) _ ↦ b.1) ?_ ?_ ?_ ?_
      · intro b _; exact b.2
      · intro b₁ _ b₂ _ h; exact Subtype.ext h
      · intro b hb; exact ⟨⟨b, hb⟩, Finset.mem_attach _ _, rfl⟩
      · intro b _
        simp only [xExt, b.2, ↓reduceDIte]
    rw [hPX_eq, noncommProd_signProj_pauliXOn_expand Q.blocks Q.pairwiseDisjoint_blocks xExt]
    rw [Matrix.smul_mulVec, Matrix.sum_mulVec]
    have htoLp_smul : ∀ (c : ℂ) (v : (Fin n → Bool) → ℂ),
        WithLp.toLp 2 (c • v) = c • WithLp.toLp 2 v := fun _ _ ↦ rfl
    have htoLp_sum :
        WithLp.toLp 2 (∑ t ∈ Q.blocks.powerset,
          (((∏ b ∈ t, signVal (xExt b) : ℝ) : ℂ) • pauliXOn (t.biUnion id)) *ᵥ
            (ghzState n).ofLp) =
        ∑ t ∈ Q.blocks.powerset,
          WithLp.toLp 2
            ((((∏ b ∈ t, signVal (xExt b) : ℝ) : ℂ) • pauliXOn (t.biUnion id)) *ᵥ
              (ghzState n).ofLp) := by
      apply WithLp.ofLp_injective 2
      ext y
      simp
    rw [htoLp_smul, htoLp_sum, inner_smul_right, inner_sum]
    have hinner_t : ∀ t ∈ Q.blocks.powerset,
        ⟪ghzState n, WithLp.toLp 2
            ((((∏ b ∈ t, signVal (xExt b) : ℝ) : ℂ) • pauliXOn (t.biUnion id)) *ᵥ
              (ghzState n).ofLp)⟫_ℂ =
          if t = ∅ ∨ t = Q.blocks then ((∏ b ∈ t, signVal (xExt b) : ℝ) : ℂ) else 0 := by
      intro t ht
      rw [Matrix.smul_mulVec, htoLp_smul, inner_smul_right, inner_ghzState_pauliXOn hn]
      have hsub : t ⊆ Q.blocks := Finset.mem_powerset.mp ht
      have hemp : t.biUnion id = ∅ ↔ t = ∅ := by
        constructor
        · intro h
          rw [Finset.eq_empty_iff_forall_notMem]
          intro b hbt
          obtain ⟨i, hi⟩ := Q.nonempty_of_mem_blocks (hsub hbt)
          have him : i ∈ t.biUnion id := Finset.mem_biUnion.mpr ⟨b, hbt, hi⟩
          rw [h] at him
          exact Finset.notMem_empty i him
        · rintro rfl; simp
      have huniv : t.biUnion id = Finset.univ ↔ t = Q.blocks := by
        constructor
        · intro h
          apply Finset.Subset.antisymm hsub
          intro b hb
          by_contra hbt
          obtain ⟨i, hi⟩ := Q.nonempty_of_mem_blocks hb
          have him : i ∈ t.biUnion id := by rw [h]; exact Finset.mem_univ i
          obtain ⟨c, hct, hic⟩ := Finset.mem_biUnion.mp him
          have hne : b ≠ c := fun heq ↦ hbt (heq ▸ hct)
          have hdisj := Q.pairwiseDisjoint_blocks
            (Finset.mem_coe.mpr hb) (Finset.mem_coe.mpr (hsub hct)) hne
          exact Finset.disjoint_left.mp hdisj hi hic
        · rintro rfl; exact Q.biUnion_blocks
      simp only [hemp, huniv]
      split_ifs <;> simp
    rw [Finset.sum_congr rfl hinner_t]
    have hblocks_ne : Q.blocks ≠ ∅ := by
      intro h
      have hbi := Q.biUnion_blocks
      rw [h, Finset.biUnion_empty] at hbi
      have h0 : (⟨0, hn⟩ : Fin n) ∈ (∅ : Finset (Fin n)) := by rw [hbi]; exact Finset.mem_univ _
      exact Finset.notMem_empty _ h0
    have hsum_two :
        (∑ t ∈ Q.blocks.powerset,
          if t = ∅ ∨ t = Q.blocks then ((∏ b ∈ t, signVal (xExt b) : ℝ) : ℂ) else 0) =
        (1 : ℂ) + ((∏ b ∈ Q.blocks, signVal (xExt b) : ℝ) : ℂ) := by
      have hsub2 : ({∅, Q.blocks} : Finset (Finset (Finset (Fin n)))) ⊆ Q.blocks.powerset := by
        intro t ht
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl
        · exact Finset.empty_mem_powerset _
        · exact Finset.mem_powerset_self _
      rw [← Finset.sum_subset hsub2]
      · rw [Finset.sum_pair hblocks_ne.symm]
        simp
      · intro t _ ht
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ht
        simp [ht.1, ht.2]
    rw [hsum_two]
    have hprod_eq : (∏ b ∈ Q.blocks, signVal (xExt b)) =
        signVal (∑ b : {b // b ∈ Q.blocks}, o.2 b) := by
      have hprod_att : (∏ b ∈ Q.blocks, signVal (xExt b)) =
          ∏ b : {b // b ∈ Q.blocks}, signVal (o.2 b) := by
        rw [← Finset.prod_attach Q.blocks (fun b ↦ signVal (xExt b))]
        refine Finset.prod_congr rfl fun b _ ↦ ?_
        simp only [xExt, b.2, ↓reduceDIte]
      rw [hprod_att, prod_signVal_eq_signVal_sum]
    rw [hprod_eq]
    have hblocks_pos : 1 ≤ Q.blocks.card :=
      Finset.one_le_card.mpr (Finset.nonempty_iff_ne_empty.mpr hblocks_ne)
    simp only [bmCertAccept_eq_true_iff, hz, implies_true, true_and]
    cases hpar : ∑ b : {b // b ∈ Q.blocks}, o.2 b
    · simp only [signVal_false, ↓reduceIte, Complex.ofReal_one]
      rw [show (1 : ℂ) + 1 = (2 : ℂ) by norm_num, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul,
        Complex.ofReal_re]
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' hblocks_pos
      rw [hk, Nat.add_sub_cancel, pow_succ, mul_assoc, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0),
        mul_one]
    · simp only [signVal_true, Bool.true_eq_false, ↓reduceIte, Complex.ofReal_neg,
        Complex.ofReal_one, add_neg_cancel, mul_zero, Complex.zero_re]
  · have hacc_false : bmCertAccept Q o ≠ true :=
      fun h ↦ hz ((bmCertAccept_eq_true_iff Q o).mp h).1
    simp only [hacc_false, Bool.false_eq_true, ↓reduceIte]
    push Not at hz
    obtain ⟨e₀, he₀⟩ := hz
    have he₀_true : o.1 e₀ = true := by
      cases hval : o.1 e₀
      · exact absurd hval he₀
      · rfl
    have hPZ_zero : PZ *ᵥ (ghzState n).ofLp = 0 := by
      have he₀_mem : e₀ ∈ Q.pairs.attach := Finset.mem_attach _ _
      have hfactor : PZ = (Q.pairs.attach.erase e₀).noncommProd
          (fun e ↦ signProj (pauliZOn e.1) (o.1 e))
          (hZ.mono (Finset.coe_subset.mpr (Finset.erase_subset e₀ _))) *
          signProj (pauliZOn e₀.1) (o.1 e₀) := by
        have hins := Finset.insert_erase he₀_mem
        have hstep : PZ = signProj (pauliZOn e₀.1) (o.1 e₀) *
            (Q.pairs.attach.erase e₀).noncommProd (fun e ↦ signProj (pauliZOn e.1) (o.1 e))
              (hZ.mono (Finset.coe_subset.mpr (Finset.erase_subset e₀ _))) := by
          calc PZ = (insert e₀ (Q.pairs.attach.erase e₀)).noncommProd
                  (fun e ↦ signProj (pauliZOn e.1) (o.1 e)) (hins.symm ▸ hZ) :=
                Finset.noncommProd_congr hins.symm (fun _ _ ↦ rfl) _
            _ = _ := Finset.noncommProd_insert_of_notMem _ _ _ _ (Finset.notMem_erase e₀ _)
        rw [hstep]
        have hcomm_e₀ : Commute (signProj (pauliZOn e₀.1) (o.1 e₀))
            ((Q.pairs.attach.erase e₀).noncommProd (fun e ↦ signProj (pauliZOn e.1) (o.1 e))
              (hZ.mono (Finset.coe_subset.mpr (Finset.erase_subset e₀ _)))) :=
          Finset.noncommProd_commute _ _ _ _ fun e he ↦
            hZ (Finset.mem_coe.mpr he₀_mem) (Finset.mem_coe.mpr (Finset.mem_of_mem_erase he))
              (Finset.ne_of_mem_erase he).symm
        exact hcomm_e₀.eq
      rw [hfactor, ← Matrix.mulVec_mulVec]
      have hzero_e₀ : signProj (pauliZOn e₀.1) (o.1 e₀) *ᵥ (ghzState n).ofLp = 0 := by
        rw [he₀_true, signProj, Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec,
          Matrix.smul_mulVec, pauliZOn_pair_mulVec_ghzState (Q.card_eq_two_of_mem_pairs e₀.2),
          signVal_true, Complex.ofReal_neg, Complex.ofReal_one, neg_smul, one_smul, add_neg_cancel,
          smul_zero]
      rw [hzero_e₀, Matrix.mulVec_zero]
    rw [hPZ_zero]
    have h0 : WithLp.toLp 2 (0 : (Fin n → Bool) → ℂ) = 0 := rfl
    rw [h0, inner_zero_left, Complex.zero_re]

/-- Explicit even-`n` probability `2^{1 - m}` for `n = 2m ≥ 2` (Section 6, proof of Lemma 9). -/
theorem bellMatchingPOVM_prob_ghzState_even {m : ℕ} (hm : 1 ≤ m)
    (Q : QuasiPerfectMatching (Fin (2 * m))) (o : BellMatchingOutcome Q) :
    (bellMatchingPOVM Q).prob (ghzState (2 * m)) o =
      if bmCertAccept Q o = true then (2 : ℝ)⁻¹ ^ (m - 1) else 0 := by
  rw [bellMatchingPOVM_prob_ghzState (by omega : 1 ≤ 2 * m) Q o]
  have hev : Even (Fintype.card (Fin (2 * m))) := by rw [Fintype.card_fin]; exact ⟨m, by omega⟩
  rw [Q.card_blocks_of_even hev, Fintype.card_fin, Nat.mul_div_cancel_left m (by norm_num)]

/-- Explicit odd-`n` probability `2^{-m}` for `n = 2m + 1` (Section 6, proof of Lemma 9). -/
theorem bellMatchingPOVM_prob_ghzState_odd (m : ℕ)
    (Q : QuasiPerfectMatching (Fin (2 * m + 1))) (o : BellMatchingOutcome Q) :
    (bellMatchingPOVM Q).prob (ghzState (2 * m + 1)) o =
      if bmCertAccept Q o = true then (2 : ℝ)⁻¹ ^ m else 0 := by
  rw [bellMatchingPOVM_prob_ghzState (by omega : 1 ≤ 2 * m + 1) Q o]
  have hodd : Odd (Fintype.card (Fin (2 * m + 1))) := by rw [Fintype.card_fin]; exact ⟨m, rfl⟩
  rw [Q.card_blocks_of_odd hodd, Fintype.card_fin]
  have hdiv : (2 * m + 1) / 2 = m := by omega
  rw [hdiv, Nat.add_sub_cancel]

/-- **Lemma 9 (`lem:forced-outcomes`, part 1 — strict positivity)**:
Every outcome accepted by BM-Cert occurs with strictly positive probability on `|G_n⟩`. -/
theorem bellMatchingPOVM_prob_ghzState_pos {n : ℕ} (hn : 1 ≤ n)
    (Q : QuasiPerfectMatching (Fin n)) {o : BellMatchingOutcome Q}
    (ho : bmCertAccept Q o = true) :
    0 < (bellMatchingPOVM Q).prob (ghzState n) o := by
  rw [bellMatchingPOVM_prob_ghzState hn Q o]
  simp only [ho, ↓reduceIte]
  positivity

/-- **Lemma 9 (`lem:forced-outcomes`, part 2 — forced acceptance)**:
Any perfect-completeness classical postprocessing rule `0 ≤ r o ≤ 1` for matching `Q` must accept
every BM-Cert pass outcome with probability `1`. -/
theorem acceptProb_eq_one_of_bmCertAccept {n : ℕ} (hn : 1 ≤ n)
    (Q : QuasiPerfectMatching (Fin n)) {r : BellMatchingOutcome Q → ℝ}
    (hr1 : ∀ o, r o ≤ 1)
    (hcomp : passProb (condPassEffect Q r) (pureState (ghzState n)) = 1)
    {o : BellMatchingOutcome Q} (ho : bmCertAccept Q o = true) :
    r o = 1 := by
  have hsum_prob : ∑ o' : BellMatchingOutcome Q, (bellMatchingPOVM Q).prob (ghzState n) o' = 1 := by
    rw [POVM.sum_prob, norm_ghzState hn]
    norm_num
  have hpass : ∑ o' : BellMatchingOutcome Q,
      r o' * (bellMatchingPOVM Q).prob (ghzState n) o' = 1 := by
    rw [← hcomp, passProb_condPassEffect]
    refine Finset.sum_congr rfl fun o' _ ↦ ?_
    rw [bellMatchingPOVM_prob]
  have hzero : ∑ o' : BellMatchingOutcome Q,
      (1 - r o') * (bellMatchingPOVM Q).prob (ghzState n) o' = 0 := by
    have hsplit : ∑ o' : BellMatchingOutcome Q,
        (1 - r o') * (bellMatchingPOVM Q).prob (ghzState n) o' =
        (∑ o' : BellMatchingOutcome Q, (bellMatchingPOVM Q).prob (ghzState n) o') -
        ∑ o' : BellMatchingOutcome Q, r o' * (bellMatchingPOVM Q).prob (ghzState n) o' := by
      simp only [sub_mul, one_mul, Finset.sum_sub_distrib]
    rw [hsplit, hsum_prob, hpass, sub_self]
  have hnn : ∀ o' ∈ (Finset.univ : Finset (BellMatchingOutcome Q)),
      0 ≤ (1 - r o') * (bellMatchingPOVM Q).prob (ghzState n) o' := fun o' _ ↦
    mul_nonneg (by linarith [hr1 o']) (POVM.prob_nonneg (bellMatchingPOVM Q) (ghzState n) o')
  have heo := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hzero o (Finset.mem_univ o)
  have hpos := bellMatchingPOVM_prob_ghzState_pos hn Q ho
  rcases mul_eq_zero.mp heo with h1r | hp0
  · linarith
  · linarith

/-- **Lemma 9 (`lem:forced-outcomes`, part 3 — operator inequality `E_Q ≥ Π_Q`)**:
Any perfect-completeness postprocessing rule for matching `Q` has conditional pass effect
dominating the BM-Cert projector: `Π_Q ≤ E_Q`. -/
theorem piQ_le_condPassEffect {n : ℕ} (hn : 1 ≤ n)
    (Q : QuasiPerfectMatching (Fin n)) {r : BellMatchingOutcome Q → ℝ}
    (hr0 : ∀ o, 0 ≤ r o) (hr1 : ∀ o, r o ≤ 1)
    (hcomp : passProb (condPassEffect Q r) (pureState (ghzState n)) = 1) :
    piQ Q ≤ condPassEffect Q r := by
  rw [Matrix.le_iff, ← condPassEffect_bmCertAccept_eq_piQ Q]
  have hdiff : condPassEffect Q r -
      condPassEffect Q (fun o ↦ if bmCertAccept Q o = true then 1 else 0) =
      ∑ o : BellMatchingOutcome Q,
        ((r o - (if bmCertAccept Q o = true then 1 else 0) : ℝ) : ℂ) •
          bellMatchingEffect Q o := by
    simp only [condPassEffect, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun o _ ↦ ?_
    rw [Complex.ofReal_sub, sub_smul]
  rw [hdiff]
  refine posSemidef_finset_sum_c Finset.univ _ fun o _ ↦ ?_
  have hcoeff : 0 ≤ r o - (if bmCertAccept Q o = true then 1 else 0) := by
    by_cases ho : bmCertAccept Q o = true
    · simp only [ho, ↓reduceIte, acceptProb_eq_one_of_bmCertAccept hn Q hr1 hcomp ho, sub_self,
        le_refl]
    · simp only [ho, Bool.false_eq_true, ↓reduceIte, sub_zero]
      exact hr0 o
  exact (posSemidef_bellMatchingEffect Q o).smul (Complex.le_def.mpr ⟨hcoeff, rfl⟩)

end ForcedOutcomes

section OptimalFamily

/-- Lower bound `verificationMixture S.dist piQ ≤ S.verificationOp` for every perfect-completeness
Bell-matching strategy `S` (consequence of Lemma 9). -/
theorem verificationMixture_piQ_le_verificationOp {n : ℕ} (hn : 1 ≤ n)
    (S : BellMatchingStrategy n) :
    verificationMixture S.dist piQ ≤ S.verificationOp := by
  refine verificationMixture_mono S.dist fun Q hQ ↦ ?_
  refine piQ_le_condPassEffect hn Q (S.acceptProb_nonneg Q) (S.acceptProb_le_one Q) ?_
  -- Deduce conditional perfect completeness on every matching `Q` in the support of `S.dist`.
  have hsum_p : ∑ Q' : QuasiPerfectMatching (Fin n), (S.dist Q').toReal = 1 :=
    pmf_sum_toReal_eq_one S.dist
  have hpass1 : ∑ Q' : QuasiPerfectMatching (Fin n),
      (S.dist Q').toReal *
        passProb (condPassEffect Q' (S.acceptProb Q')) (pureState (ghzState n)) = 1 := by
    rw [← passProb_verificationMixture]
    exact S.perfectCompleteness
  have hle1 : ∀ Q' : QuasiPerfectMatching (Fin n),
      passProb (condPassEffect Q' (S.acceptProb Q')) (pureState (ghzState n)) ≤ 1 := fun Q' ↦
    passProb_le_one
      (isTestEffect_condPassEffect Q' (S.acceptProb_nonneg Q') (S.acceptProb_le_one Q'))
      (isDensityMatrix_pureState (norm_ghzState hn))
  have hzero : ∑ Q' : QuasiPerfectMatching (Fin n),
      (S.dist Q').toReal *
        (1 - passProb (condPassEffect Q' (S.acceptProb Q')) (pureState (ghzState n))) = 0 := by
    have hsplit : ∑ Q' : QuasiPerfectMatching (Fin n),
        (S.dist Q').toReal *
          (1 - passProb (condPassEffect Q' (S.acceptProb Q')) (pureState (ghzState n))) =
        (∑ Q' : QuasiPerfectMatching (Fin n), (S.dist Q').toReal) -
        ∑ Q' : QuasiPerfectMatching (Fin n),
          (S.dist Q').toReal *
            passProb (condPassEffect Q' (S.acceptProb Q')) (pureState (ghzState n)) := by
      simp only [mul_sub, mul_one, Finset.sum_sub_distrib]
    rw [hsplit, hsum_p, hpass1, sub_self]
  have hnn : ∀ Q' ∈ (Finset.univ : Finset (QuasiPerfectMatching (Fin n))),
      0 ≤ (S.dist Q').toReal *
        (1 - passProb (condPassEffect Q' (S.acceptProb Q')) (pureState (ghzState n))) :=
    fun Q' _ ↦ mul_nonneg ENNReal.toReal_nonneg (by linarith [hle1 Q'])
  have hterm := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hzero Q (Finset.mem_univ Q)
  have hp_pos : 0 < (S.dist Q).toReal := ENNReal.toReal_pos hQ (S.dist.apply_ne_top Q)
  rcases mul_eq_zero.mp hterm with hp0 | h1p
  · linarith
  · linarith

private theorem passProb_piQ_ghzBasisKet {n : ℕ} (hn : 1 ≤ n)
    (Q : QuasiPerfectMatching (Fin n)) (a : Fin n → Bool) :
    passProb (piQ Q) (pureState (ghzBasisKet a false)) =
      if Q.avoidsCut (bitSupport a) then 1 else 0 := by
  rw [passProb_pureState, piQ_mulVec_ghzBasisKet]
  by_cases hcut : Q.avoidsCut (bitSupport a)
  · simp only [hcut, and_self, ↓reduceIte]
    have hEq : WithLp.toLp 2 (ghzBasisKet a false).ofLp = ghzBasisKet a false := rfl
    rw [hEq, inner_self_eq_norm_sq_to_K, norm_ghzBasisKet hn]
    norm_num
  · simp only [hcut, and_false, ↓reduceIte]
    have h0 : WithLp.toLp 2 (0 : (Fin n → Bool) → ℂ) = 0 := rfl
    rw [h0, inner_zero_right, Complex.zero_re]

/-- **Theorem 2 (`thm:optimal-family`, lower bound on `β(Ω)`)**:
Every perfect-completeness Bell-matching strategy `S` on `n ≥ 3` qubits has second eigenvalue at
least `β_BM(n)` (`1 / (n - 1)` for even `n ≥ 4`, `1 / n` for odd `n ≥ 3`). -/
theorem betaBM_le_secondEigenvalue {n : ℕ} (hn : 3 ≤ n) (S : BellMatchingStrategy n) :
    betaBM n ≤ secondEigenvalue (ghzState n) S.verificationOp := by
  have hn1 : 1 ≤ n := by omega
  have hle_op : verificationMixture S.dist piQ ≤ S.verificationOp :=
    verificationMixture_piQ_le_verificationOp hn1 S
  have hsum_p : ∑ Q : QuasiPerfectMatching (Fin n), (S.dist Q).toReal = 1 :=
    pmf_sum_toReal_eq_one S.dist
  rcases Nat.even_or_odd n with heven | hodd
  · -- Even case `n ≥ 4`: average over all ordered pairs `(i, j)` with `i ≠ j`.
    have hn4 : 4 ≤ n := by rcases heven with ⟨m, hm⟩; omega
    have hev_card : Even (Fintype.card (Fin n)) := by rw [Fintype.card_fin]; exact heven
    rw [betaBM_of_even heven]
    let pairBit : Fin n → Fin n → (Fin n → Bool) := fun i j k ↦ decide (k = i ∨ k = j)
    have hbound : ∀ i : Fin n, ∀ j ∈ Finset.univ.erase i,
        (∑ Q : QuasiPerfectMatching (Fin n),
          (S.dist Q).toReal * (if Q.perm i = j then (1 : ℝ) else 0)) ≤
          secondEigenvalue (ghzState n) S.verificationOp := by
      intro i j hj
      have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
      let a := pairBit i j
      have hsupp : bitSupport a = {i, j} := by
        ext k
        simp [a, pairBit, Finset.mem_insert, Finset.mem_singleton]
      have hne0 : a ≠ allZero n := by
        intro h
        have hi := congrFun h i
        simp [a, pairBit] at hi
      have hne1 : a ≠ allOne n := by
        intro h
        have hlt : ({i, j} : Finset (Fin n)).card < (Finset.univ : Finset (Fin n)).card := by
          rw [Finset.card_pair hij, Finset.card_univ, Fintype.card_fin]
          omega
        obtain ⟨k, _, hk⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        have hka := congrFun h k
        simp [a, pairBit, hk.1, hk.2] at hka
      have horth : ⟪ghzState n, ghzBasisKet a false⟫_ℂ = 0 := by
        rw [← ghzBasisKet_allZero_false]
        have hneq : allZero n ≠ bitCompl a := fun h ↦
          hne1 (by simpa using (congrArg bitCompl h).symm)
        rw [inner_ghzBasisKet hneq false false]
        simp [hne0.symm]
      have hre : passProb S.verificationOp (pureState (ghzBasisKet a false)) ≤
          secondEigenvalue (ghzState n) S.verificationOp := by
        rw [passProb_pureState]
        exact re_inner_le_secondEigenvalue (norm_ghzBasisKet hn1 a false) horth S.verificationOp
      have hmono : passProb (verificationMixture S.dist piQ) (pureState (ghzBasisKet a false)) ≤
          passProb S.verificationOp (pureState (ghzBasisKet a false)) :=
        passProb_mono_left hle_op (posSemidef_pureState _)
      have hmix : passProb (verificationMixture S.dist piQ) (pureState (ghzBasisKet a false)) =
          ∑ Q : QuasiPerfectMatching (Fin n),
            (S.dist Q).toReal * (if Q.perm i = j then (1 : ℝ) else 0) := by
        rw [passProb_verificationMixture]
        refine Finset.sum_congr rfl fun Q _ ↦ ?_
        rw [passProb_piQ_ghzBasisKet hn1 Q a, hsupp]
        have hav : Q.avoidsCut ({i, j} : Finset (Fin n)) ↔ Q.perm i = j := by
          rw [Q.avoidsCut_iff_perm_mem]
          constructor
          · intro h
            have hi_mem : Q.perm i ∈ ({i, j} : Finset (Fin n)) :=
              (h i).mp (Finset.mem_insert_self i {j})
            simp only [Finset.mem_insert, Finset.mem_singleton] at hi_mem
            exact hi_mem.resolve_left (Q.apply_ne_of_even hev_card i)
          · intro h x
            simp only [Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro (rfl | rfl)
              · exact Or.inr h
              · exact Or.inl (Q.apply_eq_comm.mp h)
            · rintro (hx | hx)
              · exact Or.inr (by rw [← Q.apply_apply x, hx, h])
              · exact Or.inl (by rw [← Q.apply_apply x, hx, Q.apply_eq_comm.mp h])
        simp only [hav]
      linarith
    have hsum_le :
        (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
          ∑ Q : QuasiPerfectMatching (Fin n),
            (S.dist Q).toReal * (if Q.perm i = j then (1 : ℝ) else 0)) ≤
        ∑ i : Fin n, ∑ _j ∈ Finset.univ.erase i,
          secondEigenvalue (ghzState n) S.verificationOp :=
      Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j hj ↦ hbound i j hj
    have hlhs :
        (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
          ∑ Q : QuasiPerfectMatching (Fin n),
            (S.dist Q).toReal * (if Q.perm i = j then (1 : ℝ) else 0)) = (n : ℝ) := by
      have hswap :
          (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
            ∑ Q : QuasiPerfectMatching (Fin n),
              (S.dist Q).toReal * (if Q.perm i = j then (1 : ℝ) else 0)) =
          ∑ Q : QuasiPerfectMatching (Fin n),
            (S.dist Q).toReal *
              ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
                if Q.perm i = j then (1 : ℝ) else 0 := by
        calc (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
                ∑ Q : QuasiPerfectMatching (Fin n),
                  (S.dist Q).toReal * (if Q.perm i = j then (1 : ℝ) else 0))
            = ∑ i : Fin n, ∑ Q : QuasiPerfectMatching (Fin n),
                ∑ j ∈ Finset.univ.erase i,
                  (S.dist Q).toReal * (if Q.perm i = j then (1 : ℝ) else 0) :=
              Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
          _ = ∑ Q : QuasiPerfectMatching (Fin n), ∑ i : Fin n,
                ∑ j ∈ Finset.univ.erase i,
                  (S.dist Q).toReal * (if Q.perm i = j then (1 : ℝ) else 0) :=
              Finset.sum_comm
          _ = ∑ Q : QuasiPerfectMatching (Fin n),
                (S.dist Q).toReal *
                  ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
                    if Q.perm i = j then (1 : ℝ) else 0 := by
              refine Finset.sum_congr rfl fun Q _ ↦ ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [Finset.mul_sum]
      rw [hswap]
      have hinner_n : ∀ Q : QuasiPerfectMatching (Fin n),
          (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
            if Q.perm i = j then (1 : ℝ) else 0) = (n : ℝ) := by
        intro Q
        have hi1 : ∀ i : Fin n,
            (∑ j ∈ Finset.univ.erase i, if Q.perm i = j then (1 : ℝ) else 0) = 1 := by
          intro i
          rw [Finset.sum_eq_single (Q.perm i)]
          · simp
          · intro j _ hj; simp [hj.symm]
          · intro hmem
            exact absurd (Finset.mem_erase.mpr ⟨Q.apply_ne_of_even hev_card i, Finset.mem_univ _⟩)
              hmem
        simp [hi1]
      simp_rw [hinner_n, ← Finset.sum_mul, hsum_p, one_mul]
    have hrhs :
        (∑ i : Fin n, ∑ _j ∈ Finset.univ.erase i,
          secondEigenvalue (ghzState n) S.verificationOp) =
        (n : ℝ) * ((n : ℝ) - 1) * secondEigenvalue (ghzState n) S.verificationOp := by
      have hcard_er : ∀ i : Fin n, (Finset.univ.erase i).card = n - 1 := fun i ↦ by
        rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
      simp only [Finset.sum_const, hcard_er, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
      rw [Nat.cast_sub hn1, Nat.cast_one]
      ring
    rw [hlhs, hrhs] at hsum_le
    have hn4r : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
    have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
    have h1 : 1 ≤ ((n : ℝ) - 1) * secondEigenvalue (ghzState n) S.verificationOp := by nlinarith
    rw [one_div, inv_le_iff_one_le_mul₀ hn1_pos]
    linarith
  · -- Odd case `n ≥ 3`: average over all `n` singletons `i ∈ Fin n`.
    have hodd_card : Odd (Fintype.card (Fin n)) := by rw [Fintype.card_fin]; exact hodd
    rw [betaBM_of_odd hodd]
    let singleBit : Fin n → (Fin n → Bool) := fun i k ↦ decide (k = i)
    have hbound : ∀ i : Fin n,
        (∑ Q : QuasiPerfectMatching (Fin n),
          (S.dist Q).toReal * (if Q.singleton hodd_card = i then (1 : ℝ) else 0)) ≤
          secondEigenvalue (ghzState n) S.verificationOp := by
      intro i
      let a := singleBit i
      have hsupp : bitSupport a = {i} := by
        ext k
        simp [a, singleBit]
      have hne0 : a ≠ allZero n := by
        intro h
        have hi := congrFun h i
        simp [a, singleBit] at hi
      have hne1 : a ≠ allOne n := by
        intro h
        have hlt : ({i} : Finset (Fin n)).card < (Finset.univ : Finset (Fin n)).card := by
          rw [Finset.card_singleton, Finset.card_univ, Fintype.card_fin]
          omega
        obtain ⟨k, _, hk⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
        simp only [Finset.mem_singleton] at hk
        have hka := congrFun h k
        simp [a, singleBit, hk] at hka
      have horth : ⟪ghzState n, ghzBasisKet a false⟫_ℂ = 0 := by
        rw [← ghzBasisKet_allZero_false]
        have hneq : allZero n ≠ bitCompl a := fun h ↦
          hne1 (by simpa using (congrArg bitCompl h).symm)
        rw [inner_ghzBasisKet hneq false false]
        simp [hne0.symm]
      have hre : passProb S.verificationOp (pureState (ghzBasisKet a false)) ≤
          secondEigenvalue (ghzState n) S.verificationOp := by
        rw [passProb_pureState]
        exact re_inner_le_secondEigenvalue (norm_ghzBasisKet hn1 a false) horth S.verificationOp
      have hmono : passProb (verificationMixture S.dist piQ) (pureState (ghzBasisKet a false)) ≤
          passProb S.verificationOp (pureState (ghzBasisKet a false)) :=
        passProb_mono_left hle_op (posSemidef_pureState _)
      have hmix : passProb (verificationMixture S.dist piQ) (pureState (ghzBasisKet a false)) =
          ∑ Q : QuasiPerfectMatching (Fin n),
            (S.dist Q).toReal * (if Q.singleton hodd_card = i then (1 : ℝ) else 0) := by
        rw [passProb_verificationMixture]
        refine Finset.sum_congr rfl fun Q _ ↦ ?_
        rw [passProb_piQ_ghzBasisKet hn1 Q a, hsupp]
        have hav : Q.avoidsCut ({i} : Finset (Fin n)) ↔ Q.singleton hodd_card = i := by
          rw [Q.avoidsCut_iff_perm_mem]
          constructor
          · intro h
            have hi_fix : Q.perm i = i := by
              have hmem := (h i).mp (Finset.mem_singleton_self i)
              exact Finset.mem_singleton.mp hmem
            exact ((Q.perm_eq_self_iff_eq_singleton hodd_card i).mp hi_fix).symm
          · rintro rfl x
            simp only [Finset.mem_singleton]
            constructor
            · rintro rfl; exact Q.perm_singleton hodd_card
            · intro h; rw [← Q.apply_apply x, h, Q.perm_singleton hodd_card]
        simp only [hav]
      linarith
    have hsum_le :
        (∑ i : Fin n, ∑ Q : QuasiPerfectMatching (Fin n),
          (S.dist Q).toReal * (if Q.singleton hodd_card = i then (1 : ℝ) else 0)) ≤
        ∑ _i : Fin n, secondEigenvalue (ghzState n) S.verificationOp :=
      Finset.sum_le_sum fun i _ ↦ hbound i
    have hlhs :
        (∑ i : Fin n, ∑ Q : QuasiPerfectMatching (Fin n),
          (S.dist Q).toReal * (if Q.singleton hodd_card = i then (1 : ℝ) else 0)) = 1 := by
      rw [Finset.sum_comm]
      have hQ1 : ∀ Q : QuasiPerfectMatching (Fin n),
          (∑ i : Fin n, (S.dist Q).toReal * (if Q.singleton hodd_card = i then (1 : ℝ) else 0)) =
            (S.dist Q).toReal := by
        intro Q
        rw [← Finset.mul_sum, Finset.sum_eq_single (Q.singleton hodd_card)]
        · simp
        · intro i _ hi; simp [hi.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
      simp_rw [hQ1]
      exact hsum_p
    have hrhs : (∑ _i : Fin n, secondEigenvalue (ghzState n) S.verificationOp) =
        (n : ℝ) * secondEigenvalue (ghzState n) S.verificationOp := by
      simp [Finset.sum_const, nsmul_eq_mul]
    rw [hlhs, hrhs] at hsum_le
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    rw [one_div, inv_le_iff_one_le_mul₀ hn_pos]
    linarith

/-- **Theorem 2 (`thm:optimal-family`, upper bound on `ν(Ω)`)**:
Every perfect-completeness Bell-matching strategy `S` on `n ≥ 3` qubits has spectral gap at most
`ν_BM(n)`. -/
theorem spectralGap_le_nuBM {n : ℕ} (hn : 3 ≤ n) (S : BellMatchingStrategy n) :
    spectralGap (ghzState n) S.verificationOp ≤ nuBM n := by
  have h1 := spectralGap_add_secondEigenvalue (ghzState n) S.verificationOp
  have h2 := nuBM_add_betaBM n
  have h3 := betaBM_le_secondEigenvalue hn S
  linarith

/-- **Theorem 2 (`thm:optimal-family`, Optimality inside the Bell-matching family)**:
Among all perfect-completeness Bell-matching strategies on `n ≥ 3` qubits, `β_BM(n)` is the exact
minimum second eigenvalue and `ν_BM(n)` is the exact maximum spectral gap, both attained by
`uniformBMCertStrategy`. -/
theorem optimal_bellMatching_family {n : ℕ} (hn : 3 ≤ n) :
    IsLeast
        (Set.range fun S : BellMatchingStrategy n ↦
          secondEigenvalue (ghzState n) S.verificationOp)
        (betaBM n) ∧
      IsGreatest
        (Set.range fun S : BellMatchingStrategy n ↦
          spectralGap (ghzState n) S.verificationOp)
        (nuBM n) := by
  have hn1 : 1 ≤ n := by omega
  constructor
  · refine ⟨⟨uniformBMCertStrategy n hn1, ?_⟩, ?_⟩
    · dsimp only
      rw [verificationOp_uniformBMCertStrategy n hn1]
      exact bmCert_secondEigenvalue hn
    · rintro _ ⟨S, rfl⟩
      exact betaBM_le_secondEigenvalue hn S
  · refine ⟨⟨uniformBMCertStrategy n hn1, ?_⟩, ?_⟩
    · dsimp only
      rw [verificationOp_uniformBMCertStrategy n hn1]
      exact bmCert_spectralGap hn
    · rintro _ ⟨S, rfl⟩
      exact spectralGap_le_nuBM hn S

end OptimalFamily

section Comparison

/-- Certified sample complexity `N_Pauli(ε, δ)` for the optimal local Pauli GHZ verification
benchmark with spectral gap `2 / 3` (Section 7, Table 1). -/
noncomputable def pauliSampleComplexity (ε δ : ℝ) : ℕ :=
  sampleComplexityBound ((2 : ℝ) / 3) ε δ

/-- **Section 7 (Spectral-gap improvement over local Pauli verification)**:
For every `n ≥ 5` (equivalently, every odd `n ≥ 5` and every even `n ≥ 6`), `ν_BM(n) > 2 / 3`. -/
theorem nuBM_gt_two_thirds {n : ℕ} (hn : 5 ≤ n) : (2 : ℝ) / 3 < nuBM n := by
  rcases Nat.even_or_odd n with heven | hodd
  · have hn6 : 6 ≤ n := by rcases heven with ⟨m, hm⟩; omega
    have hn6r : (6 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn6
    have hβ : betaBM n < 1 / 3 := by
      rw [betaBM_of_even heven]
      exact one_div_lt_one_div_of_lt (by norm_num) (by linarith)
    linarith [nuBM_add_betaBM n]
  · have hn5r : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hβ : betaBM n < 1 / 3 := by
      rw [betaBM_of_odd hodd]
      exact one_div_lt_one_div_of_lt (by norm_num) (by linarith)
    linarith [nuBM_add_betaBM n]

private theorem tendsto_neg_log_one_sub_mul_div {ν : ℝ} (hν0 : 0 < ν) :
    Tendsto (fun ε : ℝ ↦ (-Real.log (1 - ν * ε)) / ε) (𝓝[>] 0) (𝓝 ν) := by
  have hev_mem : Set.Ioo (0 : ℝ) (1 / ν) ∈ 𝓝[>] (0 : ℝ) :=
    Ioo_mem_nhdsGT (by positivity)
  have hle_left : (fun _ : ℝ ↦ ν) ≤ᶠ[𝓝[>] 0] (fun ε : ℝ ↦ (-Real.log (1 - ν * ε)) / ε) := by
    filter_upwards [hev_mem] with ε ⟨hε0, hε_lt⟩
    have hνe_lt : ν * ε < 1 := (lt_div_iff₀' hν0).mp hε_lt
    have hpos : 0 < 1 - ν * ε := by linarith
    have hlog := Real.log_le_sub_one_of_pos hpos
    rw [le_div_iff₀ hε0]
    linarith
  have hle_right : (fun ε : ℝ ↦ (-Real.log (1 - ν * ε)) / ε) ≤ᶠ[𝓝[>] 0]
      (fun ε : ℝ ↦ ν / (1 - ν * ε)) := by
    filter_upwards [hev_mem] with ε ⟨hε0, hε_lt⟩
    have hνe_lt : ν * ε < 1 := (lt_div_iff₀' hν0).mp hε_lt
    have hpos : 0 < 1 - ν * ε := by linarith
    have hlog_inv := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
    rw [Real.log_inv] at hlog_inv
    have hrhs : (1 - ν * ε)⁻¹ - 1 = ν * ε / (1 - ν * ε) := by
      field_simp [hpos.ne']
      ring
    rw [hrhs] at hlog_inv
    rw [div_le_iff₀ hε0]
    calc -Real.log (1 - ν * ε) ≤ ν * ε / (1 - ν * ε) := hlog_inv
      _ = ν / (1 - ν * ε) * ε := by ring
  have hlim_right : Tendsto (fun ε : ℝ ↦ ν / (1 - ν * ε)) (𝓝[>] 0) (𝓝 ν) := by
    have hid : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] 0) (𝓝 (0 : ℝ)) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have h1 : Tendsto (fun ε : ℝ ↦ 1 - ν * ε) (𝓝[>] 0) (𝓝 (1 - ν * 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.mul hid)
    have h2 : Tendsto (fun ε : ℝ ↦ ν / (1 - ν * ε)) (𝓝[>] 0) (𝓝 (ν / (1 - ν * 0))) :=
      tendsto_const_nhds.div h1 (by norm_num)
    simpa using h2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_right hle_left hle_right

private theorem tendsto_mul_ceil_bound {ν δ : ℝ} (hν0 : 0 < ν) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (N : ℝ → ℕ)
    (hle : ∀ ε, Real.log (1 / δ) / (-Real.log (1 - ν * ε)) ≤ (N ε : ℝ))
    (hlt : ∀ ε, 0 ≤ Real.log (1 / δ) / (-Real.log (1 - ν * ε)) →
      (N ε : ℝ) < Real.log (1 / δ) / (-Real.log (1 - ν * ε)) + 1) :
    Tendsto (fun ε : ℝ ↦ ε * (N ε : ℝ)) (𝓝[>] 0) (𝓝 (Real.log (1 / δ) / ν)) := by
  have hev_mem : Set.Ioo (0 : ℝ) (1 / ν) ∈ 𝓝[>] (0 : ℝ) :=
    Ioo_mem_nhdsGT (by positivity)
  have hlogδ_pos : 0 < Real.log (1 / δ) :=
    Real.log_pos (by rw [one_lt_div hδ0]; exact hδ1)
  have hid : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] 0) (𝓝 (0 : ℝ)) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hbase : Tendsto (fun ε : ℝ ↦ Real.log (1 / δ) / ((-Real.log (1 - ν * ε)) / ε))
      (𝓝[>] 0) (𝓝 (Real.log (1 / δ) / ν)) :=
    tendsto_const_nhds.div (tendsto_neg_log_one_sub_mul_div hν0) hν0.ne'
  have hupper : Tendsto (fun ε : ℝ ↦ Real.log (1 / δ) / ((-Real.log (1 - ν * ε)) / ε) + ε)
      (𝓝[>] 0) (𝓝 (Real.log (1 / δ) / ν)) := by
    simpa using hbase.add hid
  have hle_left :
      (fun ε : ℝ ↦ Real.log (1 / δ) / ((-Real.log (1 - ν * ε)) / ε)) ≤ᶠ[𝓝[>] 0]
        (fun ε : ℝ ↦ ε * (N ε : ℝ)) := by
    filter_upwards [hev_mem] with ε ⟨hε0, hε_lt⟩
    have hνe_lt : ν * ε < 1 := (lt_div_iff₀' hν0).mp hε_lt
    have hneg_pos : 0 < -Real.log (1 - ν * ε) := by
      have h1 : Real.log (1 - ν * ε) < 0 :=
        Real.log_neg (by linarith) (by nlinarith)
      linarith
    have hceil := hle ε
    calc Real.log (1 / δ) / ((-Real.log (1 - ν * ε)) / ε)
        = ε * (Real.log (1 / δ) / (-Real.log (1 - ν * ε))) := by
          field_simp [hε0.ne', hneg_pos.ne']
      _ ≤ ε * (N ε : ℝ) :=
          mul_le_mul_of_nonneg_left hceil hε0.le
  have hle_right :
      (fun ε : ℝ ↦ ε * (N ε : ℝ)) ≤ᶠ[𝓝[>] 0]
        (fun ε : ℝ ↦ Real.log (1 / δ) / ((-Real.log (1 - ν * ε)) / ε) + ε) := by
    filter_upwards [hev_mem] with ε ⟨hε0, hε_lt⟩
    have hνe_lt : ν * ε < 1 := (lt_div_iff₀' hν0).mp hε_lt
    have hneg_pos : 0 < -Real.log (1 - ν * ε) := by
      have h1 : Real.log (1 - ν * ε) < 0 :=
        Real.log_neg (by linarith) (by nlinarith)
      linarith
    have hnn : 0 ≤ Real.log (1 / δ) / (-Real.log (1 - ν * ε)) := div_nonneg hlogδ_pos.le hneg_pos.le
    have hceil := (hlt ε hnn).le
    calc ε * (N ε : ℝ)
        ≤ ε * (Real.log (1 / δ) / (-Real.log (1 - ν * ε)) + 1) :=
          mul_le_mul_of_nonneg_left hceil hε0.le
      _ = Real.log (1 / δ) / ((-Real.log (1 - ν * ε)) / ε) + ε := by
          field_simp [hε0.ne', hneg_pos.ne']
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hbase hupper hle_left hle_right

/-- **Section 7 (High-precision sample-complexity ratio as `ε → 0⁺`)**:
For `n ≥ 3` and fixed `δ ∈ (0, 1)`, as `ε → 0⁺`,
`N_BM(n, ε, δ) / N_Pauli(ε, δ) → (2 / 3) / ν_BM(n)`, which equals `2(n - 1) / (3(n - 2))` for
even `n` and `2n / (3(n - 1))` for odd `n`. -/
theorem tendsto_bm_div_pauli_sampleComplexity {n : ℕ} (hn : 3 ≤ n) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    Tendsto
      (fun ε : ℝ ↦ (bmSampleComplexity n ε δ : ℝ) / (pauliSampleComplexity ε δ : ℝ))
      (𝓝[>] 0)
      (𝓝 (if Even n then (2 * ((n : ℝ) - 1)) / (3 * ((n : ℝ) - 2))
          else (2 * (n : ℝ)) / (3 * ((n : ℝ) - 1)))) := by
  have hlogδ_pos : 0 < Real.log (1 / δ) :=
    Real.log_pos (by rw [one_lt_div hδ0]; exact hδ1)
  have hν_pos : 0 < nuBM n := nuBM_pos hn
  have hlim_bm : Tendsto (fun ε : ℝ ↦ ε * (bmSampleComplexity n ε δ : ℝ))
      (𝓝[>] 0) (𝓝 (Real.log (1 / δ) / nuBM n)) :=
    tendsto_mul_ceil_bound hν_pos hδ0 hδ1 (fun ε ↦ bmSampleComplexity n ε δ)
      (fun ε ↦ le_bmSampleComplexity_cast n ε δ) (fun _ hnn ↦ bmSampleComplexity_cast_lt hnn)
  have hlim_pauli : Tendsto (fun ε : ℝ ↦ ε * (pauliSampleComplexity ε δ : ℝ))
      (𝓝[>] 0) (𝓝 (Real.log (1 / δ) / ((2 : ℝ) / 3))) :=
    tendsto_mul_ceil_bound (by norm_num : (0 : ℝ) < 2 / 3) hδ0 hδ1
      (fun ε ↦ pauliSampleComplexity ε δ)
      (fun ε ↦ le_sampleComplexityBound_cast ((2 : ℝ) / 3) ε δ)
      (fun _ hnn ↦ sampleComplexityBound_cast_lt hnn)
  have hden_ne : Real.log (1 / δ) / ((2 : ℝ) / 3) ≠ 0 := by positivity
  have hdiv := hlim_bm.div hlim_pauli hden_ne
  have hratio_eq :
      (Real.log (1 / δ) / nuBM n) / (Real.log (1 / δ) / ((2 : ℝ) / 3)) =
      if Even n then (2 * ((n : ℝ) - 1)) / (3 * ((n : ℝ) - 2))
      else (2 * (n : ℝ)) / (3 * ((n : ℝ) - 1)) := by
    have hcancel : (Real.log (1 / δ) / nuBM n) / (Real.log (1 / δ) / ((2 : ℝ) / 3)) =
        ((2 : ℝ) / 3) / nuBM n := by
      field_simp [hlogδ_pos.ne', hν_pos.ne']
    rw [hcancel]
    rcases Nat.even_or_odd n with heven | hodd
    · have hn4 : 4 ≤ n := by rcases heven with ⟨m, hm⟩; omega
      have hn4r : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
      have h1 : (n : ℝ) - 1 ≠ 0 := by linarith
      have h2 : (n : ℝ) - 2 ≠ 0 := by linarith
      simp only [heven, ↓reduceIte, nuBM_of_even heven]
      field_simp [h1, h2]
    · have hne : ¬Even n := Nat.not_even_iff_odd.mpr hodd
      have hn3r : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have h0 : (n : ℝ) ≠ 0 := by linarith
      have h1 : (n : ℝ) - 1 ≠ 0 := by linarith
      simp only [hne, ↓reduceIte, nuBM_of_odd hodd]
      field_simp [h0, h1]
  rw [hratio_eq] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  exact mul_div_mul_left _ _ hε.ne'

/-- **Section 7 (Asymptotic spectral gap)**:
As `n → ∞`, `ν_BM(n) → 1` (approaching ideal projective certification). -/
theorem tendsto_nuBM_atTop : Tendsto nuBM atTop (𝓝 1) := by
  have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) - 1)) atTop (𝓝 0) := by
    have hsub : Tendsto (fun n : ℕ ↦ (n : ℝ) - 1) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    exact tendsto_const_nhds.div_atTop hsub
  have hβ_le : (fun n : ℕ ↦ betaBM n) ≤ᶠ[atTop] (fun n : ℕ ↦ 1 / ((n : ℝ) - 1)) := by
    filter_upwards [eventually_ge_atTop 3] with n hn
    have hn3r : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    rcases Nat.even_or_odd n with heven | hodd
    · rw [betaBM_of_even heven]
    · rw [betaBM_of_odd hodd]
      exact one_div_le_one_div_of_le (by linarith) (by linarith)
  have hβ_nn : (fun _ : ℕ ↦ (0 : ℝ)) ≤ᶠ[atTop] (fun n : ℕ ↦ betaBM n) := by
    filter_upwards [eventually_ge_atTop 3] with n hn
    exact (betaBM_pos hn).le
  have hβ_lim : Tendsto betaBM atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hinv hβ_nn hβ_le
  have hnu : Tendsto (fun n : ℕ ↦ 1 - betaBM n) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub hβ_lim
  simpa [show (fun n : ℕ ↦ 1 - betaBM n) = nuBM from funext fun n ↦ by
    linarith [nuBM_add_betaBM n]] using hnu

/-- **Section 7 (Asymptotic sample-complexity ratio in `n`)**:
As `n → ∞`, the leading BM-Cert to local-Pauli sample-complexity ratio `(2 / 3) / ν_BM(n)` tends
to `2 / 3`. -/
theorem tendsto_bm_pauli_asymptotic_ratio_atTop :
    Tendsto (fun n : ℕ ↦ ((2 : ℝ) / 3) / nuBM n) atTop (𝓝 ((2 : ℝ) / 3)) := by
  have h := (tendsto_const_nhds (x := ((2 : ℝ) / 3))).div tendsto_nuBM_atTop one_ne_zero
  rw [div_one] at h
  exact h

end Comparison

section NonVacuityWitnesses

/-- Non-degenerate joint-hypothesis witness on `n = 4` qubits (even case) with mixed input state
`ρ = (1 / 2) |G_4⟩⟨G_4| + (1 / 2) |0110, +⟩⟨0110, +|`: verifies `IsDensityMatrix ρ`,
`pureInfidelity (ghzState 4) ρ = 1 / 2 ≥ 1 / 4`, `0 < pureFidelity (ghzState 4) ρ < 1`,
`bmCert_spectral_gap`, `bmCert_certified_sample_complexity`, and `optimal_bellMatching_family`. -/
theorem witness_bmCert_even_four :
    ∃ (ρ : Matrix (Fin 4 → Bool) (Fin 4 → Bool) ℂ) (S : BellMatchingStrategy 4),
      IsDensityMatrix ρ ∧
      0 < pureFidelity (ghzState 4) ρ ∧
      pureFidelity (ghzState 4) ρ < 1 ∧
      (1 : ℝ) / 4 ≤ pureInfidelity (ghzState 4) ρ ∧
      secondEigenvalue (ghzState 4) S.verificationOp = 1 / 3 ∧
      spectralGap (ghzState 4) S.verificationOp = 2 / 3 ∧
      ∏ _j : Fin (bmSampleComplexity 4 (1 / 4) (1 / 10)), passProb (omegaBM 4) ρ ≤ 1 / 10 := by
  let a : Fin 4 → Bool := fun i ↦ decide (i.1 = 1 ∨ i.1 = 2)
  let ψ0 := ghzState 4
  let ψ1 := ghzBasisKet a false
  let ρ : Matrix (Fin 4 → Bool) (Fin 4 → Bool) ℂ :=
    ((2⁻¹ : ℝ) : ℂ) • pureState ψ0 + ((2⁻¹ : ℝ) : ℂ) • pureState ψ1
  have hnorm0 : ‖ψ0‖ = 1 := norm_ghzState (by norm_num)
  have hnorm1 : ‖ψ1‖ = 1 := norm_ghzBasisKet (by norm_num) a false
  have hne0 : a ≠ allZero 4 := by
    intro h; have h1 := congrFun h 1; simp [a] at h1
  have hne1 : a ≠ allOne 4 := by
    intro h; have h0 := congrFun h 0; simp [a] at h0
  have horth : ⟪ψ0, ψ1⟫_ℂ = 0 := by
    change ⟪ghzState 4, ghzBasisKet a false⟫_ℂ = 0
    rw [← ghzBasisKet_allZero_false]
    have hneq : allZero 4 ≠ bitCompl a := fun h ↦ hne1 (by simpa using (congrArg bitCompl h).symm)
    rw [inner_ghzBasisKet hneq false false]
    simp [hne0.symm]
  have hρ_dm : IsDensityMatrix ρ := by
    refine ⟨?_, ?_⟩
    · have hhalf : (0 : ℂ) ≤ ((2⁻¹ : ℝ) : ℂ) := Complex.le_def.mpr ⟨by norm_num, rfl⟩
      exact ((posSemidef_pureState ψ0).smul hhalf).add ((posSemidef_pureState ψ1).smul hhalf)
    · rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, trace_pureState, trace_pureState,
        hnorm0, hnorm1]
      norm_num
  have hF_orth : pureFidelity ψ0 (pureState ψ1) = 0 := by
    rw [pureFidelity_eq_re_inner]
    have hmul : pureState ψ1 *ᵥ ψ0.ofLp = ⟪ψ1, ψ0⟫_ℂ • ψ1.ofLp := by
      ext i
      simp only [Matrix.mulVec, pureState_apply, dotProduct, Pi.smul_apply, smul_eq_mul,
        EuclideanSpace.inner_eq_star_dotProduct, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Pi.star_apply]
      ring
    have horth' : ⟪ψ1, ψ0⟫_ℂ = 0 := by
      rw [← inner_conj_symm, horth, map_zero]
    rw [hmul, horth', zero_smul]
    have h0 : WithLp.toLp 2 (0 : (Fin 4 → Bool) → ℂ) = 0 := rfl
    rw [h0, inner_zero_right, Complex.zero_re]
  have hF : pureFidelity ψ0 ρ = 1 / 2 := by
    have hsum : pureFidelity ψ0 ρ =
        (2⁻¹ : ℝ) * pureFidelity ψ0 (pureState ψ0) +
          (2⁻¹ : ℝ) * pureFidelity ψ0 (pureState ψ1) := by
      rw [pureFidelity_eq_re_inner, pureFidelity_eq_re_inner, pureFidelity_eq_re_inner]
      have hvec : WithLp.toLp 2 (ρ *ᵥ ψ0.ofLp) =
          ((2⁻¹ : ℝ) : ℂ) • WithLp.toLp 2 (pureState ψ0 *ᵥ ψ0.ofLp) +
          ((2⁻¹ : ℝ) : ℂ) • WithLp.toLp 2 (pureState ψ1 *ᵥ ψ0.ofLp) := by
        apply WithLp.ofLp_injective 2
        simp [ρ, Matrix.add_mulVec, Matrix.smul_mulVec]
      rw [hvec, inner_add_right, inner_smul_right, inner_smul_right]
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]
    rw [hsum, pureFidelity_pureState hnorm0, hF_orth]
    norm_num
  have hinf : pureInfidelity ψ0 ρ = 1 / 2 := by
    linarith [pureInfidelity_add_pureFidelity ψ0 ρ]
  have hβ4 : betaBM 4 = 1 / 3 := by
    rw [betaBM_of_even ⟨2, rfl⟩]; norm_num
  have hν4 : nuBM 4 = 2 / 3 := by
    rw [nuBM_of_even ⟨2, rfl⟩]; norm_num
  refine ⟨ρ, uniformBMCertStrategy 4 (by norm_num), hρ_dm, by linarith, by linarith,
    by linarith, ?_, ?_, ?_⟩
  · rw [verificationOp_uniformBMCertStrategy, bmCert_secondEigenvalue (by norm_num), hβ4]
  · rw [verificationOp_uniformBMCertStrategy, bmCert_spectralGap (by norm_num), hν4]
  · have hcor := (bmCert_certified_sample_complexity (n := 4) (by norm_num)
      (ε := 1 / 4) (δ := 1 / 10) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1
    refine hcor (fun _ ↦ ρ) (fun _ ↦ hρ_dm) ?_
    have hN_pos : 0 < bmSampleComplexity 4 (1 / 4) (1 / 10) := by
      have hceil := le_bmSampleComplexity_cast 4 (1 / 4) (1 / 10)
      have hlog1 : 0 < Real.log (1 / (1 / 10 : ℝ)) := Real.log_pos (by norm_num)
      have hlog2 : 0 < -Real.log (1 - nuBM 4 * (1 / 4)) := by
        rw [hν4]
        have hlt : Real.log (1 - (2 : ℝ) / 3 * (1 / 4)) < 0 :=
          Real.log_neg (by norm_num) (by norm_num)
        linarith
      have hpos : (0 : ℝ) < (bmSampleComplexity 4 (1 / 4) (1 / 10) : ℝ) :=
        lt_of_lt_of_le (div_pos hlog1 hlog2) hceil
      exact_mod_cast hpos
    have hNr : (bmSampleComplexity 4 (1 / 4) (1 / 10) : ℝ) ≠ 0 :=
      (Nat.cast_pos.mpr hN_pos).ne'
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [mul_div_cancel_left₀ _ hNr]
    change (1 : ℝ) / 4 ≤ pureInfidelity ψ0 ρ
    linarith

/-- Non-degenerate witness on `n = 5` qubits (odd case): verifies strict superiority `ν_BM(5) > 2/3`
and exact attainment of the optimal Bell-matching spectral gap `4 / 5`. -/
theorem witness_bmCert_odd_five :
    ∃ S : BellMatchingStrategy 5,
      secondEigenvalue (ghzState 5) S.verificationOp = 1 / 5 ∧
      spectralGap (ghzState 5) S.verificationOp = 4 / 5 ∧
      (2 : ℝ) / 3 < spectralGap (ghzState 5) S.verificationOp := by
  have hodd5 : Odd 5 := ⟨2, rfl⟩
  refine ⟨uniformBMCertStrategy 5 (by norm_num), ?_, ?_, ?_⟩
  · rw [verificationOp_uniformBMCertStrategy, bmCert_secondEigenvalue (by norm_num),
      betaBM_of_odd hodd5]
    norm_num
  · rw [verificationOp_uniformBMCertStrategy, bmCert_spectralGap (by norm_num),
      nuBM_of_odd hodd5]
    norm_num
  · rw [verificationOp_uniformBMCertStrategy, bmCert_spectralGap (by norm_num)]
    exact nuBM_gt_two_thirds (by norm_num)

end NonVacuityWitnesses

end Papers.arxiv_2606_09947
