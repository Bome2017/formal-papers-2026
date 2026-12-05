module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xu Zhuang, "An upper bound for an
   exceptional automorphism group", arXiv:2609.03050, https://arxiv.org/abs/2609.03050. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.FieldTheory.FunctionField.Different.Hurwitz
public import Papers.arxiv_2609_03050.FixedPlaces

import Mathlib.FieldTheory.Cardinality
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.FieldTheory.FunctionField.Different.Galois
import TauCeti.FieldTheory.Galois.IsGaloisGroup

/-!
# Genera of the Three Intermediate Quotients of $K / k(u)$

This module formalizes Proposition 2.4 (Section 2) of Zhuang's paper:
- `hurwitz_involution`: the Riemann–Hurwitz formula
  $2g(X) - 2 = 2(2g(X / \langle \iota \rangle) - 2) + |\mathrm{Fix}(\iota)|$ for any tame
  involution $\iota \in \mathrm{Aut}_k(K)$.
- `genus_fixedField_tau`, `genus_fixedField_rho`, `genus_fixedField_tau_mul_rho`: the quotient
  curves $X / \langle \tau \rangle$, $X / \langle \rho \rangle$, and
  $X / \langle \tau\rho \rangle$ have genera $n - 1$, $n / 2$, and $n / 2$.
- `three_le_genus_fixedField_of_mem_biquadraticSubgroup`: each of the three intermediate quadratic
  subfields has genus at least $3$ (since $n \ge 6$ is even).

## Source correspondence

- Section 2, Proposition 2.4 (`an_upper_bound_for_an_exceptional_automorphism_group.tex:129-151`):
  `hurwitz_involution`, `genus_fixedField_tau`, `genus_fixedField_rho`,
  `genus_fixedField_tau_mul_rho`, `three_le_genus_fixedField_of_mem_biquadraticSubgroup`.
-/

public section

open scoped IntermediateField Pointwise

namespace Papers.arxiv_2609_03050

open TauCeti

/-! ### Proposition 2.4: Genera of the Three Intermediate Quotients -/

section QuotientGenera

variable {k K : Type*} [Field k] [IsAlgClosed k] [Field K] [Algebra k K]
variable [Algebra (RatFunc k) K] [IsScalarTower k (RatFunc k) K] [FiniteDimensional (RatFunc k) K]
variable {n : ℕ} (hn_even : Even n) (hn6 : 6 ≤ n)
variable {y : K} (hgen : (RatFunc k)⟮y⟯ = ⊤)
variable (hy : y ^ (2 * n) = algebraMap (RatFunc k) K (curveRHS k n))

/-- **Riemann–Hurwitz for an involution $\iota \in \mathrm{Aut}_k(K)$** (Proposition 2.4):
if $\iota^2 = 1$, $\iota \ne 1$, and $\mathrm{char}(k) \ne 2$, then
`2 * genus k K - 2 = 2 * (2 * genus k (fixedField ⟨ι⟩) - 2) + |Fix(ι)|`. -/
theorem hurwitz_involution (h2 : (2 : k) ≠ 0) {ι : K ≃ₐ[k] K} (hι2 : ι ^ 2 = 1) (hι1 : ι ≠ 1) :
    2 * (TauCeti.genus k K : ℤ) - 2 =
      2 * (2 * (TauCeti.genus k ↥(IntermediateField.fixedField (Subgroup.zpowers ι)) : ℤ) - 2) +
        ({P : Place k K | ι.restrictScalars k • P = P}.ncard : ℤ) := by
  classical
  let G : Subgroup (K ≃ₐ[k] K) := Subgroup.zpowers ι
  have hι2z : ι ^ (2 : ℤ) = 1 := hι2
  have hG_carrier : (G : Set (K ≃ₐ[k] K)) = {1, ι} := by
    ext g
    simp only [G, SetLike.mem_coe, Subgroup.mem_zpowers_iff, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨m, rfl⟩
      rcases Int.even_or_odd m with ⟨r, rfl⟩ | ⟨r, rfl⟩
      · left
        have : r + r = 2 * r := by ring
        rw [this, zpow_mul, hι2z, one_zpow]
      · right
        rw [zpow_add, zpow_mul, hι2z, one_zpow, one_mul, zpow_one]
    · rintro (rfl | rfl)
      · exact ⟨0, zpow_zero 1⟩
      · exact ⟨1, zpow_one g⟩
  have hG_fin : Finite G := by
    have : (G : Set (K ≃ₐ[k] K)).Finite := by rw [hG_carrier]; simp
    exact this.to_subtype
  have hG_card : Nat.card G = 2 := by
    change Nat.card (G : Set (K ≃ₐ[k] K)) = 2
    rw [Nat.card_coe_set_eq, hG_carrier, Set.ncard_pair hι1.symm]
  let E := IntermediateField.fixedField G
  have hK : IsFunctionField k K := isFunctionField_curve (k := k) (K := K)
  have hE : IsFunctionField k ↥E := hK.fixedField G
  have hexK : IsIntegrallyClosedIn k K := isIntegrallyClosedIn_curve k K
  have hexE : IsIntegrallyClosedIn k ↥E := E.val.isIntegrallyClosedIn E.val.injective hexK
  have hgal : IsGalois ↥E K := IntermediateField.isGalois_fixedField G
  have hdim : Module.finrank ↥E K = 2 := by
    rw [← IsGaloisGroup.card_eq_finrank G E K, hG_card]
  have : FiniteDimensional ↥E K := FiniteDimensional.of_finrank_pos (by omega)
  let toAutE : G → (K ≃ₐ[↥E] K) := fun h ↦
    { toRingEquiv := h.1.toRingEquiv
      commutes' := fun z ↦ (IntermediateField.mem_fixedField_iff G z.1).mp z.2 h.1 h.2 }
  have htoAutE_inj : Function.Injective toAutE := by
    intro h₁ h₂ h
    ext x
    exact DFunLike.congr_fun h x
  have htoAutE_surj : Function.Surjective toAutE := by
    have := Fintype.ofFinite G
    have := Fintype.ofFinite (K ≃ₐ[↥E] K)
    refine ((Fintype.bijective_iff_injective_and_card toAutE).mpr ⟨htoAutE_inj, ?_⟩).2
    rw [Fintype.card_eq_nat_card, Fintype.card_eq_nat_card,
      hG_card, IsGalois.card_aut_eq_finrank ↥E K, hdim]
  have hg_mem_G : ∀ g : K ≃ₐ[↥E] K, (g.restrictScalars k) ∈ (G : Set (K ≃ₐ[k] K)) := by
    intro g
    obtain ⟨h, rfl⟩ := htoAutE_surj g
    exact h.2
  have hram_cases : ∀ P : Place k K,
      (ι.restrictScalars k • P = P ∧ Place.ramificationIdx ↥E P = 2) ∨
        (ι.restrictScalars k • P ≠ P ∧ Place.ramificationIdx ↥E P = 1) := by
    intro P
    have hfund := Place.ncard_mul_ramificationIdx_mul_relativeDegree_eq_finrank
      (k := k) (F := ↥E) P
    have hrel : Place.relativeDegree k ↥E P = 1 := by
      have hdegP : P.degree = 1 := Place.degree_eq_one_of_isAlgClosed_of_isFunctionField P hK
      have hdeg_eq := Place.degree_eq_degree_restrict_mul_relativeDegree k ↥E P
      rw [hdegP] at hdeg_eq
      exact Nat.eq_one_of_mul_eq_one_left hdeg_eq.symm
    rw [hrel, mul_one, hdim] at hfund
    have hfib : {Q : Place k K | Q.restrict k ↥E = P.restrict k ↥E} =
        {P, ι.restrictScalars k • P} := by
      rw [Place.setOf_restrict_eq_eq_orbit (k := k) (F := ↥E) P]
      ext Q
      simp only [MulAction.mem_orbit_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨g, rfl⟩
        have hg := hg_mem_G g
        rw [hG_carrier] at hg
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
        rcases hg with hg1 | hg2
        · left
          have hg1' : g = 1 := by
            ext x
            exact DFunLike.congr_fun hg1 x
          subst hg1'
          exact one_smul _ P
        · right
          ext r
          simp only [Place.valuation_smul]
          have hinv : g.symm r = (ι.restrictScalars k).symm r := by
            apply g.injective
            rw [AlgEquiv.apply_symm_apply]
            have h1 : g ((ι.restrictScalars k).symm r) = ι ((ι.restrictScalars k).symm r) :=
              DFunLike.congr_fun hg2 ((ι.restrictScalars k).symm r)
            exact (h1.trans ((ι.restrictScalars k).apply_symm_apply r)).symm
          rw [hinv]
      · rintro (rfl | rfl)
        · exact ⟨1, one_smul _ Q⟩
        · refine ⟨toAutE ⟨ι, Subgroup.mem_zpowers ι⟩, ?_⟩
          ext r
          simp only [Place.valuation_smul]
          have hinv : (toAutE ⟨ι, Subgroup.mem_zpowers ι⟩).symm r =
              (ι.restrictScalars k).symm r := by
            apply (toAutE ⟨ι, Subgroup.mem_zpowers ι⟩).injective
            rw [AlgEquiv.apply_symm_apply]
            exact ((ι.restrictScalars k).apply_symm_apply r).symm
          rw [hinv]
    by_cases hfix : ι.restrictScalars k • P = P
    · left
      refine ⟨hfix, ?_⟩
      rw [hfib, hfix, Set.pair_eq_singleton, Set.ncard_singleton, one_mul] at hfund
      exact hfund
    · right
      refine ⟨hfix, ?_⟩
      rw [hfib, Set.ncard_pair (Ne.symm hfix)] at hfund
      omega
  have htame : ∀ P : Place k K, Place.IsTame k ↥E P := by
    intro P
    rw [Place.isTame_iff_isSeparable_residueField]
    have hrel : Module.finrank (P.restrict k ↥E).ResidueField P.ResidueField = 1 := by
      rw [← Place.relativeDegree_def]
      have hdegP : P.degree = 1 := Place.degree_eq_one_of_isAlgClosed_of_isFunctionField P hK
      have hdeg_eq := Place.degree_eq_degree_restrict_mul_relativeDegree k ↥E P
      rw [hdegP] at hdeg_eq
      exact Nat.eq_one_of_mul_eq_one_left hdeg_eq.symm
    have hsep_res : Algebra.IsSeparable (P.restrict k ↥E).ResidueField P.ResidueField := by
      constructor
      intro x
      have htop : (⊤ : IntermediateField (P.restrict k ↥E).ResidueField P.ResidueField) = ⊥ := by
        rw [eq_comm, IntermediateField.bot_eq_top_iff_finrank_eq_one, hrel]
      have hx : x ∈ (⊥ : IntermediateField (P.restrict k ↥E).ResidueField P.ResidueField) := by
        rw [← htop]
        exact IntermediateField.mem_top
      obtain ⟨c, rfl⟩ := IntermediateField.mem_bot.mp hx
      exact isSeparable_algebraMap c
    refine ⟨hsep_res, ?_⟩
    rcases hram_cases P with ⟨_, he2⟩ | ⟨_, he1⟩
    · rw [he2]
      have h2map : ((2 : ℕ) : (P.restrict k ↥E).ResidueField) =
          algebraMap k (P.restrict k ↥E).ResidueField 2 := by
        rw [Nat.cast_ofNat, map_ofNat]
      rw [h2map]
      exact (_root_.map_ne_zero _).mpr h2
    · rw [he1, Nat.cast_one]
      exact one_ne_zero
  have hhur := (two_mul_genus_sub_two_eq_iff_forall_isTame hE hK hexE hexK).mpr htame
  rw [geometricDegree_eq_finrank, hdim] at hhur
  have hfinite := Place.finite_setOf_one_lt_ramificationIdxIn hK hE
  let s : Finset (Place k ↥E) := hfinite.toFinset
  have hbranch := Divisor.degree_tameDifferent_eq_finrank_mul_sum hE hK s fun P' hP' ↦ by
    refine hfinite.mem_toFinset.mpr ?_
    rwa [Set.mem_ofPred_eq, Place.ramificationIdxIn_eq_ramificationIdx (P' := P') rfl]
  rw [hdim] at hbranch
  have hFix_fin : {P : Place k K | ι.restrictScalars k • P = P}.Finite := by
    refine (s.biUnion fun Q ↦
      (Place.finite_setOf_restrict_eq (k' := k) (F' := K) k ↥E Q).toFinset).finite_toSet.subset ?_
    intro P hP
    simp only [Set.mem_ofPred_eq] at hP
    rw [Finset.mem_coe, Finset.mem_biUnion]
    refine ⟨P.restrict k ↥E, hfinite.mem_toFinset.mpr ?_,
      (Place.finite_setOf_restrict_eq (k' := k) (F' := K) k ↥E _).mem_toFinset.mpr rfl⟩
    rw [Set.mem_ofPred_eq, Place.ramificationIdxIn_eq_ramificationIdx (P' := P) rfl]
    rcases hram_cases P with ⟨_, he2⟩ | ⟨hnot, _⟩
    · omega
    · exact absurd hP hnot
  have hbij : Set.BijOn (fun P : Place k K ↦ P.restrict k ↥E)
      {P : Place k K | ι.restrictScalars k • P = P} (s : Set (Place k ↥E)) := by
    refine ⟨?_, ?_, ?_⟩
    · intro P hP
      simp only [Set.mem_ofPred_eq] at hP
      rw [Finset.mem_coe, hfinite.mem_toFinset, Set.mem_ofPred_eq,
        Place.ramificationIdxIn_eq_ramificationIdx (P' := P) rfl]
      rcases hram_cases P with ⟨_, he2⟩ | ⟨hnot, _⟩
      · omega
      · exact absurd hP hnot
    · intro P₁ hP₁ P₂ hP₂ hres
      simp only [Set.mem_ofPred_eq] at hP₁ hP₂
      obtain ⟨g, rfl⟩ := Place.exists_smul_eq_of_restrict_eq hres
      have hg := hg_mem_G g
      rw [hG_carrier] at hg
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
      rcases hg with hg1 | hg2
      · have hg1' : g = 1 := by ext x; exact DFunLike.congr_fun hg1 x
        subst hg1'
        exact (one_smul _ P₁).symm
      · have heq : g • P₁ = ι.restrictScalars k • P₁ := by
          ext r
          simp only [Place.valuation_smul]
          have hinv : g.symm r = (ι.restrictScalars k).symm r := by
            apply g.injective
            rw [AlgEquiv.apply_symm_apply]
            have h1 : g ((ι.restrictScalars k).symm r) = ι ((ι.restrictScalars k).symm r) :=
              DFunLike.congr_fun hg2 ((ι.restrictScalars k).symm r)
            exact (h1.trans ((ι.restrictScalars k).apply_symm_apply r)).symm
          rw [hinv]
        rw [heq, hP₁]
    · intro Q hQ
      rw [Finset.mem_coe, hfinite.mem_toFinset, Set.mem_ofPred_eq] at hQ
      obtain ⟨P, hP⟩ := Place.restrict_surjective_of_finiteDimensional (k' := k) (F' := K) hE hK Q
      dsimp only at hP
      rw [Place.ramificationIdxIn_eq_ramificationIdx hP] at hQ
      refine ⟨P, ?_, hP⟩
      simp only [Set.mem_ofPred_eq]
      rcases hram_cases P with ⟨hfix, _⟩ | ⟨_, he1⟩
      · exact hfix
      · omega
  have hsum_s : ∑ Q ∈ s, (1 - 1 / (Q.ramificationIdxIn K : ℚ)) * Q.degree =
      (s.card : ℚ) * (1 / 2) := by
    have hconst : ∀ Q ∈ s, (1 - 1 / (Q.ramificationIdxIn K : ℚ)) * Q.degree = 1 / 2 := by
      intro Q hQ
      obtain ⟨P, hPfix, rfl⟩ := hbij.surjOn hQ
      simp only [Set.mem_ofPred_eq] at hPfix
      rw [Place.ramificationIdxIn_eq_ramificationIdx (P' := P) rfl]
      rcases hram_cases P with ⟨_, he2⟩ | ⟨hnot, _⟩
      · rw [he2, Place.degree_eq_one_of_isAlgClosed_of_isFunctionField _ hE]
        norm_num
      · exact absurd hPfix hnot
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  rw [hsum_s] at hbranch
  have hcard_eq : {P : Place k K | ι.restrictScalars k • P = P}.ncard = s.card := by
    rw [← Set.ncard_coe_finset]
    exact hbij.ncard_eq
  have hdiff_deg : Divisor.degree (Divisor.tameDifferent k K hE) =
      ({P : Place k K | ι.restrictScalars k • P = P}.ncard : ℤ) := by
    have hq : (Divisor.degree (Divisor.tameDifferent k K hE) : ℚ) =
        ({P : Place k K | ι.restrictScalars k • P = P}.ncard : ℚ) := by
      rw [hbranch, hcard_eq]
      ring
    exact_mod_cast hq
  rw [hdiff_deg] at hhur
  exact hhur

include hn_even hn6 hgen hy in
/-- **Proposition 2.4 (part 1)**: the quotient curve $X / \langle \tau \rangle$ has genus
$n - 1$. -/
theorem genus_fixedField_tau (hchar : ((2 * n : ℕ) : k) ≠ 0) :
    TauCeti.genus k ↥(IntermediateField.fixedField
        (Subgroup.zpowers (tauAut hn_even hn6 hgen hy))) = n - 1 := by
  have h2 : (2 : k) ≠ 0 := fun h0 ↦ hchar (by push_cast; rw [h0]; simp)
  obtain ⟨α, hα⟩ := exists_pow_eq (by norm_num [h2] : ((2 : ℕ) : k) ≠ 0) (-1 : k)
  have hhur := hurwitz_involution h2
    (tauAut_sq_eq_one hn_even hn6 hgen hy) (tauAut_ne_one hn_even hn6 hgen hy h2)
  rw [genus_curve_eq hn_even hn6 hgen hy hchar,
    ncard_fixedPlaces_tau hn_even hn6 hgen hy hchar h2 hα] at hhur
  omega

include hn_even hn6 hgen hy in
/-- **Proposition 2.4 (part 2)**: the quotient curve $X / \langle \rho \rangle$ has genus
$n / 2$. -/
theorem genus_fixedField_rho (hchar : ((2 * n : ℕ) : k) ≠ 0) :
    TauCeti.genus k ↥(IntermediateField.fixedField
        (Subgroup.zpowers (rhoAut hn_even hn6 hgen hy))) = n / 2 := by
  have h2 : (2 : k) ≠ 0 := fun h0 ↦ hchar (by push_cast; rw [h0]; simp)
  have hhur := hurwitz_involution h2
    (rhoAut_sq_eq_one hn_even hn6 hgen hy) (rhoAut_ne_one hn_even hn6 hgen hy)
  rw [genus_curve_eq hn_even hn6 hgen hy hchar,
    ncard_fixedPlaces_rho hn_even hn6 hgen hy hchar h2] at hhur
  obtain ⟨m, hm⟩ := hn_even
  omega

include hn_even hn6 hgen hy in
/-- **Proposition 2.4 (part 3)**: the quotient curve $X / \langle \tau\rho \rangle$ has genus
$n / 2$. -/
theorem genus_fixedField_tau_mul_rho (hchar : ((2 * n : ℕ) : k) ≠ 0) :
    TauCeti.genus k ↥(IntermediateField.fixedField
        (Subgroup.zpowers (tauAut hn_even hn6 hgen hy * rhoAut hn_even hn6 hgen hy))) = n / 2 := by
  have h2 : (2 : k) ≠ 0 := fun h0 ↦ hchar (by push_cast; rw [h0]; simp)
  have hsq : (tauAut hn_even hn6 hgen hy * rhoAut hn_even hn6 hgen hy) ^ 2 = 1 := by
    calc (tauAut hn_even hn6 hgen hy * rhoAut hn_even hn6 hgen hy) ^ 2
        = tauAut hn_even hn6 hgen hy ^ 2 * rhoAut hn_even hn6 hgen hy ^ 2 :=
          (commute_tauAut_rhoAut hn_even hn6 hgen hy).mul_pow 2
      _ = 1 := by rw [tauAut_sq_eq_one, rhoAut_sq_eq_one, mul_one]
  have hhur := hurwitz_involution h2 hsq
    (tauAut_mul_rhoAut_ne_one hn_even hn6 hgen hy)
  rw [genus_curve_eq hn_even hn6 hgen hy hchar,
    ncard_fixedPlaces_tau_mul_rho hn_even hn6 hgen hy hchar h2] at hhur
  obtain ⟨m, hm⟩ := hn_even
  omega

include hn_even hn6 hgen hy in
/-- **Proposition 2.4 (combined)**: every nontrivial element $\iota \in V$ has fixed field of genus
at least $3$. -/
theorem three_le_genus_fixedField_of_mem_biquadraticSubgroup (hchar : ((2 * n : ℕ) : k) ≠ 0)
    {ι : K ≃ₐ[k] K} (hιV : ι ∈ biquadraticSubgroup hn_even hn6 hgen hy) (hι1 : ι ≠ 1) :
    3 ≤ TauCeti.genus k ↥(IntermediateField.fixedField (Subgroup.zpowers ι)) := by
  have hmem : ι ∈ ({1, tauAut hn_even hn6 hgen hy, rhoAut hn_even hn6 hgen hy,
      tauAut hn_even hn6 hgen hy * rhoAut hn_even hn6 hgen hy} : Set (K ≃ₐ[k] K)) := by
    rw [← biquadraticSubgroup_carrier_eq]
    exact hιV
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
  rcases hmem with rfl | rfl | rfl | rfl
  · exact absurd rfl hι1
  · rw [genus_fixedField_tau hn_even hn6 hgen hy hchar]
    omega
  · rw [genus_fixedField_rho hn_even hn6 hgen hy hchar]
    omega
  · rw [genus_fixedField_tau_mul_rho hn_even hn6 hgen hy hchar]
    omega

end QuotientGenera

end Papers.arxiv_2609_03050
