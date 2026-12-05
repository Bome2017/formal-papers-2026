module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Swastik Kopparty, Itzhak Tamo, "Algebraic
   Expander Codes", arXiv:2603.24788 (v1), https://arxiv.org/abs/2603.24788. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_24788.SecondCodeRate
public import Papers.arxiv_2603_24788.CosetStructure
public import Papers.arxiv_2603_24788.SpectralExpansion
public import Papers.arxiv_2603_24788.TannerDistance

import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Second Algebraic Expander Code Instantiation: Spectral Expansion and Main Theorems

This module completes Section 5 (Theorems 5.3, 5.4, and 5.8) of Swastik Kopparty and Itzhak Tamo,
*Algebraic Expander Codes* (`arXiv:2603.24788v1`):

- **Group order, regular orbit, and local Reed–Solomon codes** (Section 5.1):
  `card_additiveClosure_second`, `card_generatedAffineSubgroup_second`, `exists_alpha_second`,
  `card_orbit_second`, and `secondEvalCode_local_rs`.
- **Character-sum bound and spectral expansion** (Section 5.3, Theorem 5.8):
  `maxCharSumUnits_secondSubgroupH_le_sqrt`, `secondSingularValue_second_le`, and
  `tendsto_secondSingularValue_second`.
- **Finite-`p` and asymptotic parameter tradeoffs** (Section 5.2, Theorems 5.3 and 5.4):
  `secondInstantiation_distance_bound`, `secondInstantiation_rate_bound`,
  `thm_params_second`, and `thm_params_second2`.

All proofs rely solely on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2603_24788

open Polynomial

/-! ### 1. Group Order, Regular Orbit, and Local Reed–Solomon Constraints -/

section StructureAndLocalRS

private lemma pos_of_dvd_prime_sub_one {p a : ℕ} [Fact p.Prime] (hap : a ∣ p - 1) : 0 < a :=
  Nat.pos_of_ne_zero fun ha0 ↦ by
    subst ha0; rw [zero_dvd_iff] at hap; have := (Fact.out : p.Prime).two_le; omega

/-- Cardinality of the additive closure `S = ∑_{h ∈ H} h G` in `SecondField p m` equals
`p ^ (m * (m + 1))` (Lemma 5.1). -/
theorem card_additiveClosure_second (p m a : ℕ) [Fact p.Prime] (hm : 1 ≤ m)
    (hap : a ∣ p - 1) :
    Nat.card (additiveClosure (secondSubgroupG p m) (secondSubgroupH p m a)) =
      p ^ (m * (m + 1)) := by
  classical
  have halg : Algebra (ZMod (ringChar (SecondField p m))) (SecondField p m) := by
    rw [ringChar.eq (SecondField p m) p]; exact ZMod.algebra (SecondField p m) p
  let _ : Algebra (ZMod (ringChar (SecondField p m))) (SecondField p m) := halg
  have ha : 0 < a := pos_of_dvd_prime_sub_one hap
  have hset : (additiveClosure (secondSubgroupG p m) (secondSubgroupH p m a) :
      Set (SecondField p m)) = (secondSubfieldS p m : Set (SecondField p m)) := by
    rw [additiveClosure_eq_span_subfieldClosureUnits,
      subfieldClosure_secondSubgroupH p m a hm ha hap, span_secondSubgroupG_eq p m hm]
  exact (congrArg (fun s : Set (SecondField p m) ↦ Nat.card s) hset).trans
    (card_secondSubfieldS p m hm)

/-- Cardinality of `A = ⟨G, H⟩ ≤ AGL(1, SecondField p m)` equals
`p ^ (m * (m + 1)) * ((p ^ (m + 1) - 1) / a)` (Section 5.1). -/
theorem card_generatedAffineSubgroup_second (p m a : ℕ) [Fact p.Prime] (hm : 1 ≤ m)
    (hap : a ∣ p - 1) :
    Nat.card (generatedAffineSubgroup (secondSubgroupG p m) (secondSubgroupH p m a)) =
      p ^ (m * (m + 1)) * ((p ^ (m + 1) - 1) / a) := by
  classical
  have _ : Finite (SecondField p m ≃ᵃ[SecondField p m] SecondField p m) :=
    Finite.of_injective (⇑) DFunLike.coe_injective
  have _ : Fintype (generatedAffineSubgroup (secondSubgroupG p m) (secondSubgroupH p m a)) :=
    Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card, card_generatedAffineSubgroup, ← Nat.card_eq_fintype_card,
    ← Nat.card_eq_fintype_card, card_additiveClosure_second p m a hm hap,
    card_secondSubgroupH p m a hm hap]

/-- Existence of an evaluation base point `α : SecondField p m` whose stabilizer in
`A = ⟨G, H⟩` is trivial (Sections 2.1 & 5.1). -/
theorem exists_alpha_second (p m a : ℕ) [Fact p.Prime] (hm : 1 ≤ m) (hap : a ∣ p - 1) :
    ∃ α : SecondField p m,
      ∀ φ ∈ generatedAffineSubgroup (secondSubgroupG p m) (secondSubgroupH p m a),
        φ α = α → φ = 1 := by
  classical
  have _ : Finite (SecondField p m ≃ᵃ[SecondField p m] SecondField p m) :=
    Finite.of_injective (⇑) DFunLike.coe_injective
  have _ : Fintype (generatedAffineSubgroup (secondSubgroupG p m) (secondSubgroupH p m a)) :=
    Fintype.ofFinite _
  have hle := card_secondField_ge p m a hm hap
  rw [card_secondSubfieldS p m hm, card_secondSubgroupH p m a hm hap,
    ← card_generatedAffineSubgroup_second p m a hm hap,
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hle
  exact exists_trivial_stabilizer
    (generatedAffineSubgroup (secondSubgroupG p m) (secondSubgroupH p m a)) hle

/-- When `α : SecondField p m` has trivial stabilizer in `A = ⟨G, H⟩`, the evaluation orbit `Ω`
has cardinality `n = p ^ (m * (m + 1)) * ((p ^ (m + 1) - 1) / a)`. -/
theorem card_orbit_second (p m a : ℕ) [Fact p.Prime] (hm : 1 ≤ m) (hap : a ∣ p - 1)
    {α : SecondField p m}
    (hα : ∀ φ ∈ generatedAffineSubgroup (secondSubgroupG p m) (secondSubgroupH p m a),
      φ α = α → φ = 1) :
    (orbit (generatedAffineSubgroup (secondSubgroupG p m) (secondSubgroupH p m a)) α).card =
      p ^ (m * (m + 1)) * ((p ^ (m + 1) - 1) / a) := by
  classical
  have _ : Finite (SecondField p m ≃ᵃ[SecondField p m] SecondField p m) :=
    Finite.of_injective (⇑) DFunLike.coe_injective
  have _ : Fintype (generatedAffineSubgroup (secondSubgroupG p m) (secondSubgroupH p m a)) :=
    Fintype.ofFinite _
  rw [card_orbit hα, ← Nat.card_eq_fintype_card]
  exact card_generatedAffineSubgroup_second p m a hm hap

private lemma isInvariantPoly_secondH (p m a : ℕ) [Fact p.Prime] (hm : 1 ≤ m) (hap : a ∣ p - 1) :
    IsInvariantPoly (scalingSubgroup (secondSubgroupH p m a))
      ((X : (SecondField p m)[X]) ^ ((p ^ (m + 1) - 1) / a)) := by
  classical
  have _ : Fintype (secondSubgroupH p m a) := Fintype.ofFinite _
  have hcard : Fintype.card (secondSubgroupH p m a) = (p ^ (m + 1) - 1) / a := by
    rw [← Nat.card_eq_fintype_card]; exact card_secondSubgroupH p m a hm hap
  have hpoly : scalingPoly (secondSubgroupH p m a) =
      (X : (SecondField p m)[X]) ^ ((p ^ (m + 1) - 1) / a) := by rw [scalingPoly_def, hcard]
  rw [← hpoly]; exact isInvariantPoly_scalingPoly _

/-- Local Reed–Solomon membership (Section 2.4 & Section 5.1): every codeword of the second
instantiation restricts on every left `G`-coset to a Reed–Solomon codeword of dimension
`⌈r * p ^ m⌉` and on every right `H`-coset to a Reed–Solomon codeword of dimension
`⌈r * ((p ^ (m + 1) - 1) / a)⌉`. -/
theorem secondEvalCode_local_rs (p m a : ℕ) [Fact p.Prime] (hm : 1 ≤ m) (hap : a ∣ p - 1)
    {α : SecondField p m} (r : ℝ) (D : ℕ)
    {c : orbit (generatedAffineSubgroup (secondSubgroupG p m) (secondSubgroupH p m a)) α →
      SecondField p m}
    (hc : c ∈ evalCode (generatedAffineSubgroup (secondSubgroupG p m) (secondSubgroupH p m a))
      α ((X : (SecondField p m)[X]) ^ (p ^ m) - X)
      ((X : (SecondField p m)[X]) ^ ((p ^ (m + 1) - 1) / a)) r D)
    (φ : generatedAffineSubgroup (secondSubgroupG p m) (secondSubgroupH p m a)) :
    (cosetRestrict
        (translationSubgroup_le_generatedAffineSubgroup (secondSubgroupG p m)
          (secondSubgroupH p m a)) α φ c ∈
      TauCeti.reedSolomonCode
        (fun k : translationSubgroup (secondSubgroupG p m) ↦ (k.1 * φ.1) α)
        (Nat.ceil (r * ((p ^ m : ℕ) : ℝ)))) ∧
    (cosetRestrict
        (scalingSubgroup_le_generatedAffineSubgroup (secondSubgroupG p m)
          (secondSubgroupH p m a)) α φ c ∈
      TauCeti.reedSolomonCode
        (fun k : scalingSubgroup (secondSubgroupH p m a) ↦ (k.1 * φ.1) α)
        (Nat.ceil (r * (((p ^ (m + 1) - 1) / a : ℕ) : ℝ)))) := by
  classical
  have hp : p.Prime := Fact.out
  have ha : 0 < a := pos_of_dvd_prime_sub_one hap
  have hg_inv : IsInvariantPoly (translationSubgroup (secondSubgroupG p m))
      ((X : (SecondField p m)[X]) ^ (p ^ m) - X) := by
    rw [← annihilatorPoly_secondSubgroupG p m hm]; exact isInvariantPoly_annihilatorPoly _
  have hpm_gt1 : 1 < p ^ m := Nat.one_lt_pow (Nat.ne_of_gt hm) hp.one_lt
  have hg_deg : ((X : (SecondField p m)[X]) ^ (p ^ m) - X).natDegree = p ^ m := by
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt (by simpa using hpm_gt1),
      Polynomial.natDegree_X_pow]
  have hg_pos : 0 < ((X : (SecondField p m)[X]) ^ (p ^ m) - X).natDegree := by
    rw [hg_deg]; exact pow_pos hp.pos m
  have hh_inv := isInvariantPoly_secondH p m a hm hap
  have hh_deg : ((X : (SecondField p m)[X]) ^ ((p ^ (m + 1) - 1) / a)).natDegree =
      (p ^ (m + 1) - 1) / a := Polynomial.natDegree_X_pow _
  have hh_pos : 0 < ((X : (SecondField p m)[X]) ^ ((p ^ (m + 1) - 1) / a)).natDegree := by
    rw [hh_deg]
    have hlt := pow_lt_card_secondSubgroupH p m a hm ha hap
    rw [card_secondSubgroupH p m a hm hap] at hlt
    exact lt_trans (pow_pos hp.pos m) hlt
  refine ⟨?_, ?_⟩
  · simpa [hg_deg] using cosetRestrict_mem_reedSolomonCode_left
      (translationSubgroup_le_generatedAffineSubgroup _ _) α hg_inv hg_pos r D hc φ
  · simpa [hh_deg] using cosetRestrict_mem_reedSolomonCode_right
      (scalingSubgroup_le_generatedAffineSubgroup _ _) α hh_inv hh_pos r D hc φ

end StructureAndLocalRS

/-! ### 2. Character Sum Bound and Spectral Expansion (Theorem 5.8) -/

section SpectralBound

private lemma norm_sum_secondSubgroupH_le_sqrt (p m a : ℕ) [Fact p.Prime] (hm : 1 ≤ m)
    [Fintype (secondSubgroupH p m a)]
    [Algebra (ZMod (ringChar (SecondField p m))) (SecondField p m)] {b : SecondField p m}
    (hb : b ∉ traceDual (Set.image Units.val
      (secondSubgroupH p m a : Set (SecondField p m)ˣ))) :
    ‖∑ v : secondSubgroupH p m a, fieldAddChar b (v.1 : SecondField p m)‖ ≤
      Real.sqrt ((p : ℝ) ^ (m + 1)) := by
  classical
  let K := secondSubfieldBase p m
  let V := secondSubgroupH p m a
  have _ : Fintype K := Fintype.ofFinite K
  have hp : NeZero (ringChar (SecondField p m)) :=
    ⟨CharP.ringChar_ne_zero_of_finite (SecondField p m)⟩
  have hex_ne : ∃ v : V, fieldAddChar b (v.1 : SecondField p m) ≠ 1 := by
    by_contra hall; push Not at hall; apply hb
    rw [mem_traceDual_iff]; rintro x ⟨v, hv, rfl⟩
    have h1 : fieldAddChar b (v : SecondField p m) = 1 := hall ⟨v, hv⟩
    rw [fieldAddChar_apply, AddChar.FiniteField.stdAddChar_apply] at h1
    exact ZMod.injective_stdAddChar (h1.trans (AddChar.map_zero_eq_one _).symm)
  let ψ : AddChar K ℂ := (fieldAddChar b).compAddMonoidHom K.toSubfield.toAddSubgroup.subtype
  have hψ_ne : ψ ≠ 1 := by
    obtain ⟨v₀, hv₀⟩ := hex_ne; intro h1
    exact hv₀ (DFunLike.congr_fun h1 ⟨(v₀.1 : SecondField p m), (mem_secondSubgroupH.mp v₀.2).1⟩)
  let ι : Kˣ →* (SecondField p m)ˣ := Units.map K.subtype.toMonoidHom
  let H_K : Subgroup Kˣ := V.comap ι
  have _ : Fintype H_K := Fintype.ofFinite H_K
  let eVH : V ≃ H_K :=
    { toFun := fun v ↦
        ⟨Units.mk0 ⟨(v.1 : SecondField p m), (mem_secondSubgroupH.mp v.2).1⟩
          (Subtype.ext_iff.not.mpr v.1.ne_zero), by
          change ι _ ∈ V
          have heq : ι (Units.mk0 ⟨(v.1 : SecondField p m), (mem_secondSubgroupH.mp v.2).1⟩
              (Subtype.ext_iff.not.mpr v.1.ne_zero)) = v.1 := Units.ext rfl
          rw [heq]; exact v.2⟩
      invFun := fun h ↦ ⟨ι h.1, h.2⟩
      left_inv := fun _ ↦ Subtype.ext (Units.ext rfl)
      right_inv := fun _ ↦ Subtype.ext (Units.ext rfl) }
  rw [Fintype.sum_equiv eVH (fun v : V ↦ fieldAddChar b (v.1 : SecondField p m))
    (fun h : H_K ↦ ψ (h.1 : K)) fun _ ↦ rfl]
  have hbound := norm_sum_addChar_subgroup_le H_K hψ_ne
  have hcardK : (Fintype.card K : ℝ) = (p : ℝ) ^ (m + 1) := by
    rw [← Nat.card_eq_fintype_card, card_secondSubfieldBase p m hm, Nat.cast_pow]
  rwa [hcardK] at hbound

/-- Maximum nontrivial additive character sum over `H = secondSubgroupH p m a` satisfies
`max_{b ∈ F \ H^⊥} |∑_{h ∈ H} χ_b(h)| ≤ √(p ^ (m + 1))` (Section 5.3). -/
theorem maxCharSumUnits_secondSubgroupH_le_sqrt (p m a : ℕ) [Fact p.Prime] (hm : 1 ≤ m)
    [Fintype (secondSubgroupH p m a)]
    [Algebra (ZMod (ringChar (SecondField p m))) (SecondField p m)] :
    maxCharSumUnits (F := SecondField p m) (secondSubgroupH p m a) ≤
      Real.sqrt ((p : ℝ) ^ (m + 1)) := by
  let V := secondSubgroupH p m a
  have hp : NeZero (ringChar (SecondField p m)) :=
    ⟨CharP.ringChar_ne_zero_of_finite (SecondField p m)⟩
  have hnonempty :
      { r : ℝ | ∃ b : SecondField p m,
        b ∉ traceDual (F := SecondField p m)
          (Set.image Units.val (V : Set (SecondField p m)ˣ)) ∧
        r = ‖∑ v : V, fieldAddChar b (v.1 : SecondField p m)‖ }.Nonempty := by
    obtain ⟨b, hb⟩ := FiniteField.trace_to_zmod_nondegenerate (SecondField p m)
      (one_ne_zero : (1 : SecondField p m) ≠ 0)
    refine ⟨_, b, fun hmem ↦ hb ?_, rfl⟩
    have h1b := mem_traceDual_iff.mp hmem 1 ⟨1, V.one_mem, Units.val_one⟩
    rw [mul_one] at h1b; rw [one_mul]; exact h1b
  rw [maxCharSumUnits_def]
  exact csSup_le hnonempty fun _ ⟨b, hb, h⟩ ↦ h ▸ norm_sum_secondSubgroupH_le_sqrt p m a hm hb

/-- Theorem 5.8 (Section 5.3): the second largest singular value of the
normalized bi-adjacency operator of the coset graph `B(G, H)` for the second instantiation
satisfies `σ₂(T) ≤ √(1 / p + √(p ^ (m + 1)) / ((p ^ (m + 1) - 1) / a))`. -/
theorem secondSingularValue_second_le (p m a : ℕ) [Fact p.Prime] (hm : 1 ≤ m)
    (hap : a ∣ p - 1)
    [Fintype (generatedAffineSubgroup (secondSubgroupG p m) (secondSubgroupH p m a))]
    [Fintype (RightCosetSpace (translationSubgroupIn (secondSubgroupG p m)
      (secondSubgroupH p m a)))]
    [Fintype (RightCosetSpace (scalingSubgroupIn (secondSubgroupG p m)
      (secondSubgroupH p m a)))]
    [Fintype (translationSubgroupIn (secondSubgroupG p m) (secondSubgroupH p m a))]
    [Fintype (scalingSubgroupIn (secondSubgroupG p m) (secondSubgroupH p m a))] :
    secondSingularValue
      (normBiAdjOp
        (translationSubgroupIn (secondSubgroupG p m) (secondSubgroupH p m a))
        (scalingSubgroupIn (secondSubgroupG p m) (secondSubgroupH p m a))) ≤
      Real.sqrt (1 / (p : ℝ) +
        Real.sqrt ((p : ℝ) ^ (m + 1)) / (((p ^ (m + 1) - 1) / a : ℕ) : ℝ)) := by
  classical
  have halg : Algebra (ZMod (ringChar (SecondField p m))) (SecondField p m) := by
    rw [ringChar.eq (SecondField p m) p]; exact ZMod.algebra (SecondField p m) p
  let _ : Algebra (ZMod (ringChar (SecondField p m))) (SecondField p m) := halg
  let U := secondSubgroupG p m
  let V := secondSubgroupH p m a
  have hp : p.Prime := Fact.out
  have ha : 0 < a := pos_of_dvd_prime_sub_one hap
  have _ : Fintype V := Fintype.ofFinite V
  have _ : Fintype (additiveClosure U V) := Fintype.ofFinite _
  have hS_gt1 : 1 < Fintype.card (additiveClosure U V) := by
    rw [← Nat.card_eq_fintype_card, card_additiveClosure_second p m a hm hap]
    exact Nat.one_lt_pow (by positivity) hp.one_lt
  have hV_card : Fintype.card V = (p ^ (m + 1) - 1) / a := by
    rw [← Nat.card_eq_fintype_card]; exact card_secondSubgroupH p m a hm hap
  have hV_pos : (0 : ℝ) < (((p ^ (m + 1) - 1) / a : ℕ) : ℝ) := by
    have hlt := pow_lt_card_secondSubgroupH p m a hm ha hap
    rw [card_secondSubgroupH p m a hm hap] at hlt
    exact Nat.cast_pos.mpr (lt_trans (pow_pos hp.pos m) hlt)
  refine le_trans (secondSingularValue_le_general_bound U V hS_gt1) (Real.sqrt_le_sqrt ?_)
  rw [ringChar.eq (SecondField p m) p, hV_card]
  exact add_le_add_right
    (div_le_div_of_nonneg_right (maxCharSumUnits_secondSubgroupH_le_sqrt p m a hm) hV_pos.le)
    (1 / (p : ℝ))

private lemma neBot_filter_prime_congr_one {a : ℕ} (ha : 1 ≤ a) :
    Filter.NeBot (Filter.atTop ⊓ Filter.principal {p : ℕ | p.Prime ∧ a ∣ p - 1}) :=
  Filter.frequently_iff_neBot.mp (Filter.frequently_atTop.mpr fun n ↦ by
    obtain ⟨p, hp, hnp⟩ := (exists_infinite_primes_congr_one ha).exists_gt n
    exact ⟨p, hnp.le, hp⟩)

private lemma tendsto_secondSingularValue_bound_zero {m a : ℕ} (hm : 1 ≤ m) (ha : 1 ≤ a) :
    Filter.Tendsto
      (fun p : ℕ ↦ Real.sqrt (1 / (p : ℝ) +
        Real.sqrt ((p : ℝ) ^ (m + 1)) / (((p ^ (m + 1) - 1) / a : ℕ) : ℝ)))
      (Filter.atTop ⊓ Filter.principal {p : ℕ | p.Prime ∧ a ∣ p - 1}) (nhds 0) := by
  let filt := Filter.atTop ⊓ Filter.principal {p : ℕ | p.Prime ∧ a ∣ p - 1}
  have h1 : Filter.Tendsto (fun p : ℕ ↦ 1 / (p : ℝ)) filt (nhds 0) :=
    (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).mono_left inf_le_left
  have h2_dom : Filter.Tendsto (fun p : ℕ ↦ (2 * (a : ℝ)) / (p : ℝ)) filt (nhds 0) :=
    (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).mono_left inf_le_left
  have h2 : Filter.Tendsto
      (fun p : ℕ ↦ Real.sqrt ((p : ℝ) ^ (m + 1)) / (((p ^ (m + 1) - 1) / a : ℕ) : ℝ))
      filt (nhds 0) := by
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ by positivity) ?_ h2_dom
    filter_upwards [Filter.mem_inf_of_left (Filter.eventually_ge_atTop 2),
      Filter.mem_inf_of_right (Filter.mem_principal_self _)] with p hp2 ⟨hp_prime, hap⟩
    have _ : Fact p.Prime := ⟨hp_prime⟩
    have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp_prime.pos
    have hH_pos : (0 : ℝ) < (((p ^ (m + 1) - 1) / a : ℕ) : ℝ) := by
      have hlt := pow_lt_card_secondSubgroupH p m a hm ha hap
      rw [card_secondSubgroupH p m a hm hap] at hlt
      exact Nat.cast_pos.mpr (lt_trans (pow_pos hp_prime.pos m) hlt)
    have hdvd : a ∣ p ^ (m + 1) - 1 := dvd_trans hap (Nat.sub_one_dvd_pow_sub_one p (m + 1))
    have hH_mul : (((p ^ (m + 1) - 1) / a : ℕ) : ℝ) * (a : ℝ) = (p : ℝ) ^ (m + 1) - 1 := by
      have hcast : (((p ^ (m + 1) - 1) / a * a : ℕ) : ℝ) = ((p ^ (m + 1) - 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.div_mul_cancel hdvd
      rwa [Nat.cast_mul, Nat.cast_sub (Nat.one_le_pow _ _ hp_prime.pos), Nat.cast_pow,
        Nat.cast_one] at hcast
    have hp_le_sqrt : (p : ℝ) ≤ Real.sqrt ((p : ℝ) ^ (m + 1)) := by
      conv_lhs => rw [← Real.sqrt_sq hp_pos.le]
      exact Real.sqrt_le_sqrt
        (pow_le_pow_right₀ (by exact_mod_cast hp_prime.one_lt.le) (by omega))
    have hpow_ge4 : (4 : ℝ) ≤ (p : ℝ) ^ (m + 1) := by
      exact_mod_cast le_trans (Nat.pow_le_pow_right (by omega) (by omega : 2 ≤ m + 1))
        (Nat.pow_le_pow_left hp2 (m + 1))
    rw [div_le_div_iff₀ hH_pos hp_pos]
    calc Real.sqrt ((p : ℝ) ^ (m + 1)) * (p : ℝ)
        ≤ Real.sqrt ((p : ℝ) ^ (m + 1)) * Real.sqrt ((p : ℝ) ^ (m + 1)) :=
          mul_le_mul_of_nonneg_left hp_le_sqrt (Real.sqrt_nonneg _)
      _ = (p : ℝ) ^ (m + 1) := Real.mul_self_sqrt (pow_nonneg hp_pos.le _)
      _ ≤ 2 * ((p : ℝ) ^ (m + 1) - 1) := by linarith
      _ = 2 * (a : ℝ) * (((p ^ (m + 1) - 1) / a : ℕ) : ℝ) := by rw [← hH_mul]; ring
  have hsum : Filter.Tendsto
      (fun p : ℕ ↦ 1 / (p : ℝ) +
        Real.sqrt ((p : ℝ) ^ (m + 1)) / (((p ^ (m + 1) - 1) / a : ℕ) : ℝ))
      filt (nhds 0) := by simpa using h1.add h2
  rw [← Real.sqrt_zero]
  exact (Real.continuous_sqrt.continuousAt (x := 0)).tendsto.comp hsum

/-- As `p → ∞` through primes `p ≡ 1 [MOD a]` with `m ≥ 1` and `a ≥ 1` fixed, the second
singular value `σ₂(T_p)` of the second instantiation tends to `0`. -/
theorem tendsto_secondSingularValue_second {m a : ℕ} (hm : 1 ≤ m) (ha : 1 ≤ a) :
    Filter.Tendsto
      (fun p : ℕ ↦
        if hp : p.Prime then
          let _ : Fact p.Prime := ⟨hp⟩
          by
            classical
            have _ : Finite (SecondField p m ≃ᵃ[SecondField p m] SecondField p m) :=
              Finite.of_injective (⇑) DFunLike.coe_injective
            have _ : Fintype (generatedAffineSubgroup (secondSubgroupG p m)
              (secondSubgroupH p m a)) := Fintype.ofFinite _
            have _ : Fintype (RightCosetSpace (translationSubgroupIn (secondSubgroupG p m)
              (secondSubgroupH p m a))) := Fintype.ofFinite _
            have _ : Fintype (RightCosetSpace (scalingSubgroupIn (secondSubgroupG p m)
              (secondSubgroupH p m a))) := Fintype.ofFinite _
            have _ : Fintype (translationSubgroupIn (secondSubgroupG p m)
              (secondSubgroupH p m a)) := Fintype.ofFinite _
            have _ : Fintype (scalingSubgroupIn (secondSubgroupG p m)
              (secondSubgroupH p m a)) := Fintype.ofFinite _
            exact secondSingularValue
              (normBiAdjOp
                (translationSubgroupIn (secondSubgroupG p m) (secondSubgroupH p m a))
                (scalingSubgroupIn (secondSubgroupG p m) (secondSubgroupH p m a)))
        else (0 : ℝ))
      (Filter.atTop ⊓ Filter.principal {p : ℕ | p.Prime ∧ a ∣ p - 1}) (nhds (0 : ℝ)) := by
  refine squeeze_zero' (Filter.Eventually.of_forall fun p ↦ ?_) ?_
    (tendsto_secondSingularValue_bound_zero hm ha)
  · split_ifs with hp
    · classical
      let _ : Fact p.Prime := ⟨hp⟩
      have _ : Finite (SecondField p m ≃ᵃ[SecondField p m] SecondField p m) :=
        Finite.of_injective (⇑) DFunLike.coe_injective
      have _ : Fintype (generatedAffineSubgroup (secondSubgroupG p m)
        (secondSubgroupH p m a)) := Fintype.ofFinite _
      have _ : Fintype (RightCosetSpace (translationSubgroupIn (secondSubgroupG p m)
        (secondSubgroupH p m a))) := Fintype.ofFinite _
      have _ : Fintype (RightCosetSpace (scalingSubgroupIn (secondSubgroupG p m)
        (secondSubgroupH p m a))) := Fintype.ofFinite _
      have _ : Fintype (translationSubgroupIn (secondSubgroupG p m)
        (secondSubgroupH p m a)) := Fintype.ofFinite _
      have _ : Fintype (scalingSubgroupIn (secondSubgroupG p m)
        (secondSubgroupH p m a)) := Fintype.ofFinite _
      convert secondSingularValue_nonneg (normBiAdjOp
        (translationSubgroupIn (secondSubgroupG p m) (secondSubgroupH p m a))
        (scalingSubgroupIn (secondSubgroupG p m) (secondSubgroupH p m a)))
    · exact le_refl (0 : ℝ)
  · filter_upwards [Filter.mem_inf_of_right (Filter.mem_principal_self _)] with p ⟨hp, hap⟩
    simp only [hp, ↓reduceDIte]; let _ : Fact p.Prime := ⟨hp⟩
    have _ : Finite (SecondField p m ≃ᵃ[SecondField p m] SecondField p m) :=
      Finite.of_injective (⇑) DFunLike.coe_injective
    have _ : Fintype (generatedAffineSubgroup (secondSubgroupG p m) (secondSubgroupH p m a)) :=
      Fintype.ofFinite _
    have _ : Fintype (RightCosetSpace (translationSubgroupIn (secondSubgroupG p m)
      (secondSubgroupH p m a))) := Fintype.ofFinite _
    have _ : Fintype (RightCosetSpace (scalingSubgroupIn (secondSubgroupG p m)
      (secondSubgroupH p m a))) := Fintype.ofFinite _
    have _ : Fintype (translationSubgroupIn (secondSubgroupG p m) (secondSubgroupH p m a)) :=
      Fintype.ofFinite _
    have _ : Fintype (scalingSubgroupIn (secondSubgroupG p m) (secondSubgroupH p m a)) :=
      Fintype.ofFinite _
    convert secondSingularValue_second_le p m a hm hap

end SpectralBound

/-! ### 3. Finite-`p` and Asymptotic Main Theorems (Theorems 5.3 and 5.4) -/

section MainTheorems

/-- Finite-`p` relative minimum distance lower bound for the second instantiation (combining the
algebraic RS bound `1 - D / n` and the combinatorial Tanner expander bound
`(1 - r) ^ 2 - √(1 / p + √(p ^ (m + 1)) / ((p ^ (m + 1) - 1) / a))`). -/
theorem secondInstantiation_distance_bound (p m a : ℕ) [Fact p.Prime] (hm : 2 ≤ m)
    (ha : 2 ≤ a) (hap : a ∣ p - 1) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    {D : ℕ} (hD : D ≤ p ^ (m * (m + 1)) * ((p ^ (m + 1) - 1) / a))
    {α : SecondField p m}
    (hα : ∀ φ ∈ generatedAffineSubgroup (secondSubgroupG p m) (secondSubgroupH p m a),
      φ α = α → φ = 1)
    (hne : evalCode (generatedAffineSubgroup (secondSubgroupG p m) (secondSubgroupH p m a))
      α ((X : (SecondField p m)[X]) ^ (p ^ m) - X)
      ((X : (SecondField p m)[X]) ^ ((p ^ (m + 1) - 1) / a)) r D ≠ ⊥) :
    max (1 - (D : ℝ) / ((p ^ (m * (m + 1)) * ((p ^ (m + 1) - 1) / a) : ℕ) : ℝ))
        ((1 - r) ^ 2 - Real.sqrt (1 / (p : ℝ) +
          Real.sqrt ((p : ℝ) ^ (m + 1)) / (((p ^ (m + 1) - 1) / a : ℕ) : ℝ))) ≤
      ((evalCode (generatedAffineSubgroup (secondSubgroupG p m) (secondSubgroupH p m a))
        α ((X : (SecondField p m)[X]) ^ (p ^ m) - X)
        ((X : (SecondField p m)[X]) ^ ((p ^ (m + 1) - 1) / a)) r D :
          Set (orbit (generatedAffineSubgroup (secondSubgroupG p m)
            (secondSubgroupH p m a)) α → SecondField p m)).hammingMinDist : ℝ) /
        ((p ^ (m * (m + 1)) * ((p ^ (m + 1) - 1) / a) : ℕ) : ℝ) := by
  classical
  have _ : Finite (SecondField p m ≃ᵃ[SecondField p m] SecondField p m) :=
    Finite.of_injective (⇑) DFunLike.coe_injective
  let U := secondSubgroupG p m
  let V := secondSubgroupH p m a
  let A := generatedAffineSubgroup U V
  let g : (SecondField p m)[X] := X ^ (p ^ m) - X
  let h : (SecondField p m)[X] := X ^ ((p ^ (m + 1) - 1) / a)
  have hp : p.Prime := Fact.out
  have hm1 : 1 ≤ m := Nat.le_of_lt hm
  have ha1 : 0 < a := Nat.lt_of_lt_of_le zero_lt_two ha
  have horb_card : (orbit A α).card = p ^ (m * (m + 1)) * ((p ^ (m + 1) - 1) / a) :=
    card_orbit_second p m a hm1 hap hα
  have _ : Fintype A := Fintype.ofFinite A
  have _ : Fintype (translationSubgroup U) := Fintype.ofFinite _
  have _ : Fintype (scalingSubgroup V) := Fintype.ofFinite _
  have hA_card : Fintype.card A = p ^ (m * (m + 1)) * ((p ^ (m + 1) - 1) / a) := by
    rw [← Nat.card_eq_fintype_card]; exact card_generatedAffineSubgroup_second p m a hm1 hap
  have hn_pos : (0 : ℝ) < ((p ^ (m * (m + 1)) * ((p ^ (m + 1) - 1) / a) : ℕ) : ℝ) := by
    have hlt := pow_lt_card_secondSubgroupH p m a hm1 ha1 hap
    rw [card_secondSubgroupH p m a hm1 hap] at hlt
    exact Nat.cast_pos.mpr (Nat.mul_pos (pow_pos hp.pos _) (lt_trans (pow_pos hp.pos m) hlt))
  refine max_le ?_ ?_
  · have halg := hammingMinDist_evalCode_ge A α g h r hne (horb_card.symm ▸ hD)
    rw [horb_card] at halg
    have h1 : ((p ^ (m * (m + 1)) * ((p ^ (m + 1) - 1) / a) - D : ℕ) : ℝ) ≤
        ((evalCode A α g h r D : Set (orbit A α → SecondField p m)).hammingMinDist : ℝ) := by
      exact_mod_cast le_trans (Nat.le_succ _) halg
    rw [Nat.cast_sub hD] at h1; rw [← div_self hn_pos.ne', ← sub_div]
    exact div_le_div_of_nonneg_right h1 hn_pos.le
  · have hg_inv : IsInvariantPoly (translationSubgroup U) g := by
      dsimp only [g]; rw [← annihilatorPoly_secondSubgroupG p m hm1]
      exact isInvariantPoly_annihilatorPoly U
    have hpm_gt1 : 1 < p ^ m := Nat.one_lt_pow (Nat.ne_of_gt hm1) hp.one_lt
    have hg_deg : g.natDegree = p ^ m := by
      dsimp only [g]
      rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt (by simpa using hpm_gt1),
        Polynomial.natDegree_X_pow]
    have hg_pos : 0 < g.natDegree := by rw [hg_deg]; exact pow_pos hp.pos m
    have hh_inv := isInvariantPoly_secondH p m a hm1 hap
    have hh_deg : h.natDegree = (p ^ (m + 1) - 1) / a := Polynomial.natDegree_X_pow _
    have hh_pos : 0 < h.natDegree := by
      rw [hh_deg]; have hlt := pow_lt_card_secondSubgroupH p m a hm1 ha1 hap
      rw [card_secondSubgroupH p m a hm1 hap] at hlt; exact lt_trans (pow_pos hp.pos m) hlt
    have hG_card : Fintype.card (translationSubgroup U) = p ^ m := by
      rw [card_translationSubgroup, ← Nat.card_eq_fintype_card, card_secondSubgroupG p m hm1]
    have hH_card : Fintype.card (scalingSubgroup V) = (p ^ (m + 1) - 1) / a := by
      rw [card_scalingSubgroup, ← Nat.card_eq_fintype_card, card_secondSubgroupH p m a hm1 hap]
    have hg_ceil : Nat.ceil (r * g.natDegree) ≤ Fintype.card (translationSubgroup U) := by
      rw [hG_card, hg_deg, Nat.ceil_le]
      have hpos : (0 : ℝ) < ((p ^ m : ℕ) : ℝ) := Nat.cast_pos.mpr (pow_pos hp.pos m); nlinarith
    have hh_ceil : Nat.ceil (r * h.natDegree) ≤ Fintype.card (scalingSubgroup V) := by
      rw [hH_card, hh_deg, Nat.ceil_le]
      have hpos : (0 : ℝ) < (((p ^ (m + 1) - 1) / a : ℕ) : ℝ) := by
        rw [← hH_card]; exact Nat.cast_pos.mpr Fintype.card_pos
      nlinarith
    have hexp := evalCode_hammingMinDist_expander_ge hα
      (translationSubgroup_le_generatedAffineSubgroup U V)
      (scalingSubgroup_le_generatedAffineSubgroup U V)
      hg_inv hg_pos hg_ceil hh_inv hh_pos hh_ceil hne
    dsimp only [g, h] at hexp; rw [hA_card] at hexp
    let dL := Fintype.card (translationSubgroup U) - Nat.ceil (r * g.natDegree) + 1
    let dR := Fintype.card (scalingSubgroup V) - Nat.ceil (r * h.natDegree) + 1
    let δL : ℝ := (dL : ℝ) / (Fintype.card (translationSubgroup U) : ℝ)
    let δR : ℝ := (dR : ℝ) / (Fintype.card (scalingSubgroup V) : ℝ)
    have hG_pos : (0 : ℝ) < Fintype.card (translationSubgroup U) :=
      Nat.cast_pos.mpr Fintype.card_pos
    have hH_pos : (0 : ℝ) < Fintype.card (scalingSubgroup V) :=
      Nat.cast_pos.mpr Fintype.card_pos
    have hδL_ge : 1 - r ≤ δL := by
      have hceil_lt : (Nat.ceil (r * g.natDegree) : ℝ) < r * (g.natDegree : ℝ) + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      rw [hg_deg] at hceil_lt
      have hdL_cast : (dL : ℝ) =
          (Fintype.card (translationSubgroup U) : ℝ) - (Nat.ceil (r * g.natDegree) : ℝ) + 1 := by
        dsimp only [dL]; rw [Nat.cast_add, Nat.cast_sub hg_ceil]; simp
      dsimp only [δL]; rw [le_div_iff₀ hG_pos, hdL_cast, hG_card, hg_deg]; nlinarith
    have hδR_ge : 1 - r ≤ δR := by
      have hceil_lt : (Nat.ceil (r * h.natDegree) : ℝ) < r * (h.natDegree : ℝ) + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      rw [hh_deg] at hceil_lt
      have hdR_cast : (dR : ℝ) =
          (Fintype.card (scalingSubgroup V) : ℝ) - (Nat.ceil (r * h.natDegree) : ℝ) + 1 := by
        dsimp only [dR]; rw [Nat.cast_add, Nat.cast_sub hh_ceil]; simp
      dsimp only [δR]; rw [le_div_iff₀ hH_pos, hdR_cast, hH_card, hh_deg]; nlinarith
    have hδL_le1 : δL ≤ 1 := by
      have hceil1 : 1 ≤ Nat.ceil (r * g.natDegree) :=
        Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (mul_pos hr0 (Nat.cast_pos.mpr hg_pos))).ne'
      have hdL_le : dL ≤ Fintype.card (translationSubgroup U) := by dsimp only [dL]; omega
      dsimp only [δL]; exact div_le_one_of_le₀ (by exact_mod_cast hdL_le) hG_pos.le
    have hδR_le1 : δR ≤ 1 := by
      have hceil1 : 1 ≤ Nat.ceil (r * h.natDegree) :=
        Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (mul_pos hr0 (Nat.cast_pos.mpr hh_pos))).ne'
      have hdR_le : dR ≤ Fintype.card (scalingSubgroup V) := by dsimp only [dR]; omega
      dsimp only [δR]; exact div_le_one_of_le₀ (by exact_mod_cast hdR_le) hH_pos.le
    have hprod_ge : (1 - r) ^ 2 ≤ δL * δR := by
      rw [sq]; exact mul_le_mul hδL_ge hδR_ge (by linarith) (le_trans (by linarith) hδL_ge)
    have hsqrt_le1 : Real.sqrt (δL * δR) ≤ 1 :=
      Real.sqrt_le_one.mpr (by nlinarith [le_trans (by linarith : (0 : ℝ) ≤ 1 - r) hδR_ge])
    have hσ₂_le := secondSingularValue_second_le p m a hm1 hap
    have hσ₂_nonneg : 0 ≤ secondSingularValue
        (normBiAdjOp (translationSubgroupIn U V) (scalingSubgroupIn U V)) :=
      secondSingularValue_nonneg _
    have hsub_le : (1 - r) ^ 2 - Real.sqrt (1 / (p : ℝ) +
          Real.sqrt ((p : ℝ) ^ (m + 1)) / (((p ^ (m + 1) - 1) / a : ℕ) : ℝ)) ≤
        δL * δR - secondSingularValue
          (normBiAdjOp (translationSubgroupIn U V) (scalingSubgroupIn U V)) *
          Real.sqrt (δL * δR) := by nlinarith
    dsimp only [δL, δR, dL, dR, g, h] at hsub_le
    have hTin : (translationSubgroup U).subgroupOf
        (generatedAffineSubgroup (secondSubgroupG p m) (secondSubgroupH p m a)) =
        translationSubgroupIn U V := by
      ext φ; exact mem_translationSubgroupIn.symm
    have hSin : (scalingSubgroup V).subgroupOf
        (generatedAffineSubgroup (secondSubgroupG p m) (secondSubgroupH p m a)) =
        scalingSubgroupIn U V := by
      ext φ; exact mem_scalingSubgroupIn.symm
    rw [hTin, hSin] at hexp
    exact le_trans hsub_le hexp

/-- Finite-`p` dimension lower bound for `evalCode` in the second instantiation. -/
theorem secondInstantiation_rate_bound (p m a : ℕ) [Fact p.Prime] (hm : 2 ≤ m) (ha : 2 ≤ a)
    (hap : a ∣ p - 1) {r r' ρ' : ℝ} (hr' : r' ≤ r)
    {D : ℕ} (hD : D ≤ p ^ (m * (m + 1)) * ((p ^ (m + 1) - 1) / a))
    (hGlobal : ρ' / (a : ℝ) + 1 / (p : ℝ) ≤ (D : ℝ) / (p : ℝ) ^ (m ^ 2 + 2 * m + 1))
    (hLocal : r' / (a : ℝ) + ((m ^ 2 - m + 1 : ℕ) : ℝ) / (p : ℝ) ≤
      r * ((((p ^ (m + 1) - 1) / a : ℕ) : ℝ) / (p : ℝ) ^ (m + 1)))
    {α : SecondField p m}
    (hα : ∀ φ ∈ generatedAffineSubgroup (secondSubgroupG p m) (secondSubgroupH p m a),
      φ α = α → φ = 1) :
    (@Finset.filter _ (fun k : (Fin (m ^ 2 - m) → Fin p) ×
        (Fin (2 * m + 1) → Fin p) × Fin (p ^ m) ↦
      ((fun idx ↦ (k.2.1 idx : ℝ) / (p : ℝ)), (k.2.2 : ℝ) / (p : ℝ) ^ m) ∈
        secondPolytope m r' ρ' ((1 : ℝ) / (a : ℝ)))
      (fun _ ↦ Classical.propDecidable _) Finset.univ).card ≤
      Module.finrank (SecondField p m) (evalCode
        (generatedAffineSubgroup (secondSubgroupG p m) (secondSubgroupH p m a))
        α ((X : (SecondField p m)[X]) ^ (p ^ m) - X)
        ((X : (SecondField p m)[X]) ^ ((p ^ (m + 1) - 1) / a)) r D) := by
  have hp : p.Prime := Fact.out
  have hdvd : a ∣ p ^ (m + 1) - 1 := dvd_trans hap (Nat.sub_one_dvd_pow_sub_one p (m + 1))
  have hH_gt : p ^ m < (p ^ (m + 1) - 1) / a := by
    have hlt := pow_lt_card_secondSubgroupH p m a (by omega) (by omega) hap
    rwa [card_secondSubgroupH p m a (by omega) hap] at hlt
  rw [finrank_evalCode _ α _ _ r (by rw [card_orbit_second p m a (by omega) hap hα]; exact hD)]
  exact finrank_messageSpace_second_ge hp hm ha hH_gt (Nat.div_dvd_of_dvd hdvd) hr' hGlobal hLocal

private lemma tendsto_second_local_scaling {m a : ℕ} (hm : 2 ≤ m) (ha : 2 ≤ a) :
    let filt := Filter.atTop ⊓ Filter.principal {p : ℕ | p.Prime ∧ a ∣ p - 1}
    let n : ℕ → ℕ := fun p ↦ p ^ (m * (m + 1)) * ((p ^ (m + 1) - 1) / a)
    Filter.Tendsto
      (fun p : ℕ ↦ ((p ^ m : ℕ) : ℝ) /
        (((n p : ℕ) : ℝ) ^ ((m : ℝ) / (((m + 1) ^ 2 : ℕ) : ℝ))))
      filt (nhds ((a : ℝ) ^ ((m : ℝ) / (((m + 1) ^ 2 : ℕ) : ℝ)))) ∧
    Filter.Tendsto
      (fun p : ℕ ↦ (((p ^ (m + 1) - 1) / a : ℕ) : ℝ) /
        (((n p : ℕ) : ℝ) ^ ((1 : ℝ) / ((m + 1 : ℕ) : ℝ))))
      filt (nhds (((1 : ℝ) / (a : ℝ)) ^ ((m : ℝ) / ((m + 1 : ℕ) : ℝ)))) := by
  intro filt n
  have ha_pos : (0 : ℝ) < a := Nat.cast_pos.mpr (by omega)
  have hγ_pos : (0 : ℝ) < (1 : ℝ) / (a : ℝ) := div_pos zero_lt_one ha_pos
  have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have hm1sq_pos : (0 : ℝ) < (((m + 1) ^ 2 : ℕ) : ℝ) := by positivity
  let fH : ℕ → ℝ := fun p ↦ (((p ^ (m + 1) - 1) / a : ℕ) : ℝ) / (p : ℝ) ^ (m + 1)
  have hfH_lim : Filter.Tendsto fH filt (nhds ((1 : ℝ) / (a : ℝ))) := by
    have hinv : Filter.Tendsto (fun p : ℕ ↦ 1 / (p : ℝ) ^ (m + 1)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop
        ((Filter.tendsto_pow_atTop (by omega : m + 1 ≠ 0)).comp tendsto_natCast_atTop_atTop)
    have h0 : Filter.Tendsto
        (fun p : ℕ ↦ ((1 : ℝ) / (a : ℝ)) * (1 - 1 / (p : ℝ) ^ (m + 1))) Filter.atTop
        (nhds (((1 : ℝ) / (a : ℝ)) * (1 - 0))) :=
      tendsto_const_nhds.mul (tendsto_const_nhds.sub hinv)
    rw [sub_zero, mul_one] at h0
    refine (h0.mono_left inf_le_left).congr' ?_
    filter_upwards [Filter.mem_inf_of_left (Filter.eventually_ge_atTop 2),
      Filter.mem_inf_of_right (Filter.mem_principal_self _)] with p hp2 ⟨_, hap⟩
    have hp_pos : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
    have hdvd : a ∣ p ^ (m + 1) - 1 := dvd_trans hap (Nat.sub_one_dvd_pow_sub_one p (m + 1))
    have hmul : (((p ^ (m + 1) - 1) / a : ℕ) : ℝ) * (a : ℝ) = (p : ℝ) ^ (m + 1) - 1 := by
      have hcast : (((p ^ (m + 1) - 1) / a * a : ℕ) : ℝ) = ((p ^ (m + 1) - 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.div_mul_cancel hdvd
      rwa [Nat.cast_mul, Nat.cast_sub (Nat.one_le_pow _ _ (by omega)), Nat.cast_pow,
        Nat.cast_one] at hcast
    dsimp only [fH]; field_simp [ha_pos.ne', (pow_pos hp_pos (m + 1)).ne']; linarith
  have hn_eq : ∀ᶠ p : ℕ in filt,
      ((n p : ℕ) : ℝ) = (p : ℝ) ^ ((m + 1) ^ 2) * fH p ∧ 0 < fH p := by
    filter_upwards [Filter.mem_inf_of_left (Filter.eventually_ge_atTop 2),
      Filter.mem_inf_of_right (Filter.mem_principal_self _)] with p hp2 ⟨hp_prime, hap⟩
    have _ : Fact p.Prime := ⟨hp_prime⟩
    have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp_prime.pos
    have hH_pos : (0 : ℝ) < (((p ^ (m + 1) - 1) / a : ℕ) : ℝ) := by
      have hlt := pow_lt_card_secondSubgroupH p m a (by omega) (by omega) hap
      rw [card_secondSubgroupH p m a (by omega) hap] at hlt
      exact Nat.cast_pos.mpr (lt_trans (pow_pos hp_prime.pos m) hlt)
    refine ⟨?_, div_pos hH_pos (pow_pos hp_pos _)⟩
    dsimp only [n, fH]
    rw [show (m + 1) ^ 2 = m * (m + 1) + (m + 1) by ring,
      pow_add (p : ℝ) (m * (m + 1)) (m + 1), Nat.cast_mul, Nat.cast_pow]
    field_simp [(pow_pos hp_pos (m + 1)).ne']
  let e₁ : ℝ := (m : ℝ) / (((m + 1) ^ 2 : ℕ) : ℝ)
  have hG_lim : Filter.Tendsto
      (fun p : ℕ ↦ ((p ^ m : ℕ) : ℝ) / (((n p : ℕ) : ℝ) ^ e₁)) filt (nhds ((a : ℝ) ^ e₁)) := by
    have hlim : Filter.Tendsto (fun p : ℕ ↦ ((fH p) ^ e₁)⁻¹) filt
        (nhds ((((1 : ℝ) / (a : ℝ)) ^ e₁)⁻¹)) :=
      ((Real.continuousAt_rpow_const ((1 : ℝ) / (a : ℝ)) e₁ (Or.inl hγ_pos.ne')).tendsto.comp
        hfH_lim).inv₀ (Real.rpow_pos_of_pos hγ_pos e₁).ne'
    have htarget : (((1 : ℝ) / (a : ℝ)) ^ e₁)⁻¹ = (a : ℝ) ^ e₁ := by
      rw [one_div, Real.inv_rpow ha_pos.le, inv_inv]
    rw [htarget] at hlim; refine hlim.congr' ?_
    filter_upwards [Filter.mem_inf_of_left (Filter.eventually_ge_atTop 2), hn_eq] with
      p hp2 ⟨hn_p, hfH_pos⟩
    have hp_pos : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
    have hpow_m : ((p : ℝ) ^ ((m + 1) ^ 2)) ^ e₁ = ((p ^ m : ℕ) : ℝ) := by
      rw [← Real.rpow_natCast (p : ℝ) ((m + 1) ^ 2), ← Real.rpow_mul hp_pos.le]
      dsimp only [e₁]; rw [mul_div_cancel₀ _ hm1sq_pos.ne', Real.rpow_natCast, Nat.cast_pow]
    rw [hn_p, Real.mul_rpow (pow_nonneg hp_pos.le _) hfH_pos.le, hpow_m,
      div_mul_cancel_left₀ (by exact_mod_cast (pow_pos (by omega : 0 < p) m).ne'), inv_eq_one_div]
  let e₂ : ℝ := (1 : ℝ) / ((m + 1 : ℕ) : ℝ)
  have hH_lim : Filter.Tendsto
      (fun p : ℕ ↦ (((p ^ (m + 1) - 1) / a : ℕ) : ℝ) / (((n p : ℕ) : ℝ) ^ e₂))
      filt (nhds (((1 : ℝ) / (a : ℝ)) ^ ((m : ℝ) / ((m + 1 : ℕ) : ℝ)))) := by
    have hlim : Filter.Tendsto (fun p : ℕ ↦ fH p * ((fH p) ^ e₂)⁻¹) filt
        (nhds (((1 : ℝ) / (a : ℝ)) * (((1 : ℝ) / (a : ℝ)) ^ e₂)⁻¹)) :=
      hfH_lim.mul
        (((Real.continuousAt_rpow_const ((1 : ℝ) / (a : ℝ)) e₂ (Or.inl hγ_pos.ne')).tendsto.comp
          hfH_lim).inv₀ (Real.rpow_pos_of_pos hγ_pos e₂).ne')
    have htarget : ((1 : ℝ) / (a : ℝ)) * (((1 : ℝ) / (a : ℝ)) ^ e₂)⁻¹ =
        ((1 : ℝ) / (a : ℝ)) ^ ((m : ℝ) / ((m + 1 : ℕ) : ℝ)) := by
      conv_lhs => rw [← div_eq_mul_inv]; arg 1; rw [← Real.rpow_one ((1 : ℝ) / (a : ℝ))]
      rw [← Real.rpow_sub hγ_pos]
      congr 1; dsimp only [e₂]; push_cast; field_simp [hm1_pos.ne']; ring
    rw [htarget] at hlim; refine hlim.congr' ?_
    filter_upwards [Filter.mem_inf_of_left (Filter.eventually_ge_atTop 2), hn_eq] with
      p hp2 ⟨hn_p, hfH_pos⟩
    have hp_pos : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
    have hpow_m1 : ((p : ℝ) ^ ((m + 1) ^ 2)) ^ e₂ = (p : ℝ) ^ (m + 1) := by
      rw [← Real.rpow_natCast (p : ℝ) ((m + 1) ^ 2), ← Real.rpow_mul hp_pos.le]
      dsimp only [e₂]
      have hexp : (((m + 1) ^ 2 : ℕ) : ℝ) * (1 / ((m + 1 : ℕ) : ℝ)) = ((m + 1 : ℕ) : ℝ) := by
        push_cast; field_simp [hm1_pos.ne']
      rw [hexp, Real.rpow_natCast]
    have hH_eq : (((p ^ (m + 1) - 1) / a : ℕ) : ℝ) = (p : ℝ) ^ (m + 1) * fH p := by
      dsimp only [fH]; field_simp [(pow_pos hp_pos (m + 1)).ne']
    rw [hn_p, Real.mul_rpow (pow_nonneg hp_pos.le _) hfH_pos.le, hpow_m1, hH_eq]
    field_simp [(pow_pos hp_pos (m + 1)).ne', (Real.rpow_pos_of_pos hfH_pos e₂).ne']
  exact ⟨hG_lim, hH_lim⟩

private lemma tendsto_ceil_div_and_dist {filt : Filter ℕ} {f : ℕ → ℕ}
    (hf : Filter.Tendsto (fun p : ℕ ↦ (f p : ℝ)) filt Filter.atTop)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    Filter.Tendsto (fun p : ℕ ↦ (Nat.ceil (r * (f p : ℝ)) : ℝ) / (f p : ℝ)) filt (nhds r) ∧
    Filter.Tendsto (fun p : ℕ ↦ ((f p - Nat.ceil (r * (f p : ℝ)) + 1 : ℕ) : ℝ) / (f p : ℝ))
      filt (nhds (1 - r)) := by
  have hrate :
      Filter.Tendsto (fun p : ℕ ↦ (Nat.ceil (r * (f p : ℝ)) : ℝ) / (f p : ℝ)) filt (nhds r) := by
    have hup : Filter.Tendsto (fun p : ℕ ↦ r + 1 / (f p : ℝ)) filt (nhds r) := by
      simpa only [add_zero] using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hf)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
    · filter_upwards [hf.eventually (Filter.eventually_gt_atTop 0)] with p hp
      rw [le_div_iff₀ hp]; exact Nat.le_ceil _
    · filter_upwards [hf.eventually (Filter.eventually_gt_atTop 0)] with p hp
      rw [div_le_iff₀ hp, add_mul, one_div_mul_cancel hp.ne']
      exact (Nat.ceil_lt_add_one (mul_nonneg hr0.le hp.le)).le
  refine ⟨hrate, ?_⟩
  have hcomb : Filter.Tendsto
      (fun p : ℕ ↦ 1 - (Nat.ceil (r * (f p : ℝ)) : ℝ) / (f p : ℝ) + 1 / (f p : ℝ))
      filt (nhds (1 - r)) := by
    simpa only [add_zero] using (tendsto_const_nhds.sub hrate).add (tendsto_const_nhds.div_atTop hf)
  refine hcomb.congr' ?_
  filter_upwards [hf.eventually (Filter.eventually_gt_atTop 1)] with p hp
  have hceil_le : Nat.ceil (r * (f p : ℝ)) ≤ f p := by rw [Nat.ceil_le]; nlinarith
  rw [Nat.cast_add, Nat.cast_sub hceil_le, Nat.cast_one]; field_simp [(zero_lt_one.trans hp).ne']

/-- Theorem 5.4 (Section 5.2): for fixed `m ≥ 2`, `a ≥ 2` (`γ = 1 / a`),
`r ∈ (0, 1)`, `0 < ρ`, and degree bounds `D(p) ≤ n(p) = p ^ (m * (m + 1)) * ((p ^ (m + 1) - 1) / a)`
with `D(p) / n(p) → ρ` as `p → ∞` through primes `p ≡ 1 [MOD a]` (so automatically `ρ ∈ (0, 1]`),
the second instantiation yields an explicit family of expander codes of block length `n(p)` with
local RS lengths, rates, and distances, asymptotic global relative distance
`δ ≥ max (1 - ρ) ((1 - r) ^ 2)`, and asymptotic global rate
`R ≥ ((1 / a) ^ (2 * m) * r * (r ^ (2 * m + 1) - max 0 (r - ρ) ^ (2 * m + 1))) / (2 * m + 1)!`. -/
theorem thm_params_second {m a : ℕ} (hm : 2 ≤ m) (ha : 2 ≤ a) {r ρ : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) (hρ0 : 0 < ρ) (D : ℕ → ℕ)
    (hD_le : ∀ p : ℕ, p.Prime → a ∣ p - 1 → D p ≤ p ^ (m * (m + 1)) * ((p ^ (m + 1) - 1) / a))
    (hD_lim : Filter.Tendsto
      (fun p : ℕ ↦ (D p : ℝ) / ((p ^ (m * (m + 1)) * ((p ^ (m + 1) - 1) / a) : ℕ) : ℝ))
      (Filter.atTop ⊓ Filter.principal {p : ℕ | p.Prime ∧ a ∣ p - 1}) (nhds ρ)) :
    let filt := Filter.atTop ⊓ Filter.principal {p : ℕ | p.Prime ∧ a ∣ p - 1}
    let n : ℕ → ℕ := fun p ↦ p ^ (m * (m + 1)) * ((p ^ (m + 1) - 1) / a)
    (∀ (p : ℕ) [Fact p.Prime] (hap : a ∣ p - 1),
      let α := Classical.choose (exists_alpha_second p m a (Nat.le_of_lt hm) hap)
      let A := generatedAffineSubgroup (secondSubgroupG p m) (secondSubgroupH p m a)
      (orbit A α).card = n p ∧
      Nat.card (translationSubgroup (secondSubgroupG p m)) = p ^ m ∧
      Nat.card (scalingSubgroup (secondSubgroupH p m a)) = (p ^ (m + 1) - 1) / a) ∧
    Filter.Tendsto (fun p : ℕ ↦ ((p ^ m : ℕ) : ℝ) /
        (((n p : ℕ) : ℝ) ^ ((m : ℝ) / (((m + 1) ^ 2 : ℕ) : ℝ))))
      filt (nhds ((a : ℝ) ^ ((m : ℝ) / (((m + 1) ^ 2 : ℕ) : ℝ)))) ∧
    Filter.Tendsto (fun p : ℕ ↦ (((p ^ (m + 1) - 1) / a : ℕ) : ℝ) /
        (((n p : ℕ) : ℝ) ^ ((1 : ℝ) / ((m + 1 : ℕ) : ℝ))))
      filt (nhds (((1 : ℝ) / (a : ℝ)) ^ ((m : ℝ) / ((m + 1 : ℕ) : ℝ)))) ∧
    Filter.Tendsto (fun p : ℕ ↦ (Nat.ceil (r * ((p ^ m : ℕ) : ℝ)) : ℝ) / ((p ^ m : ℕ) : ℝ))
      filt (nhds r) ∧
    Filter.Tendsto (fun p : ℕ ↦ (Nat.ceil (r * (((p ^ (m + 1) - 1) / a : ℕ) : ℝ)) : ℝ) /
        (((p ^ (m + 1) - 1) / a : ℕ) : ℝ)) filt (nhds r) ∧
    Filter.Tendsto (fun p : ℕ ↦ (((p ^ m - Nat.ceil (r * ((p ^ m : ℕ) : ℝ)) + 1 : ℕ) : ℝ) /
        ((p ^ m : ℕ) : ℝ))) filt (nhds (1 - r)) ∧
    Filter.Tendsto (fun p : ℕ ↦
        ((((p ^ (m + 1) - 1) / a - Nat.ceil (r * (((p ^ (m + 1) - 1) / a : ℕ) : ℝ)) + 1 :
          ℕ) : ℝ) / (((p ^ (m + 1) - 1) / a : ℕ) : ℝ))) filt (nhds (1 - r)) ∧
    ENNReal.ofReal (max (1 - ρ) ((1 - r) ^ 2)) ≤ Filter.liminf (fun p : ℕ ↦
        if hp : p.Prime then
          let _ : Fact p.Prime := ⟨hp⟩
          if hap : a ∣ p - 1 then
            let α := Classical.choose (exists_alpha_second p m a (Nat.le_of_lt hm) hap)
            let A := generatedAffineSubgroup (secondSubgroupG p m) (secondSubgroupH p m a)
            let C := evalCode A α ((X : (SecondField p m)[X]) ^ (p ^ m) - X)
              ((X : (SecondField p m)[X]) ^ ((p ^ (m + 1) - 1) / a)) r (D p)
            ENNReal.ofReal (((C : Set (orbit A α → SecondField p m)).hammingMinDist : ℝ) /
              ((n p : ℕ) : ℝ))
          else 0
        else 0) filt ∧
    ENNReal.ofReal
      (((1 : ℝ) / (a : ℝ)) ^ (2 * m) * r * (r ^ (2 * m + 1) - (max 0 (r - ρ)) ^ (2 * m + 1)) /
        ((2 * m + 1).factorial : ℝ)) ≤ Filter.liminf (fun p : ℕ ↦
        if hp : p.Prime then
          let _ : Fact p.Prime := ⟨hp⟩
          if hap : a ∣ p - 1 then
            let α := Classical.choose (exists_alpha_second p m a (Nat.le_of_lt hm) hap)
            let A := generatedAffineSubgroup (secondSubgroupG p m) (secondSubgroupH p m a)
            let C := evalCode A α ((X : (SecondField p m)[X]) ^ (p ^ m) - X)
              ((X : (SecondField p m)[X]) ^ ((p ^ (m + 1) - 1) / a)) r (D p)
            ENNReal.ofReal ((Module.finrank (SecondField p m) C : ℝ) / ((n p : ℕ) : ℝ))
          else 0
        else 0) filt := by
  classical
  intro filt n
  have _ : Filter.NeBot filt := neBot_filter_prime_congr_one (by omega)
  have hcards : ∀ (p : ℕ) [Fact p.Prime] (hap : a ∣ p - 1),
      let α := Classical.choose (exists_alpha_second p m a (Nat.le_of_lt hm) hap)
      let A := generatedAffineSubgroup (secondSubgroupG p m) (secondSubgroupH p m a)
      (orbit A α).card = n p ∧
      Nat.card (translationSubgroup (secondSubgroupG p m)) = p ^ m ∧
      Nat.card (scalingSubgroup (secondSubgroupH p m a)) = (p ^ (m + 1) - 1) / a := by
    intro p _ hap α A
    have _ : Finite (SecondField p m ≃ᵃ[SecondField p m] SecondField p m) :=
      Finite.of_injective (⇑) DFunLike.coe_injective
    have _ : Fintype (translationSubgroup (secondSubgroupG p m)) := Fintype.ofFinite _
    have _ : Fintype (scalingSubgroup (secondSubgroupH p m a)) := Fintype.ofFinite _
    have hα := Classical.choose_spec (exists_alpha_second p m a (Nat.le_of_lt hm) hap)
    refine ⟨card_orbit_second p m a (Nat.le_of_lt hm) hap hα, ?_, ?_⟩
    · rw [Nat.card_eq_fintype_card, card_translationSubgroup, ← Nat.card_eq_fintype_card,
        card_secondSubgroupG p m (Nat.le_of_lt hm)]
    · rw [Nat.card_eq_fintype_card, card_scalingSubgroup, ← Nat.card_eq_fintype_card,
        card_secondSubgroupH p m a (Nat.le_of_lt hm) hap]
  obtain ⟨hscaleG, hscaleH⟩ := tendsto_second_local_scaling hm ha
  have hG_atTop : Filter.Tendsto (fun p : ℕ ↦ ((p ^ m : ℕ) : ℝ)) filt Filter.atTop := by
    have hp_pow : Filter.Tendsto (fun p : ℕ ↦ (p : ℝ) ^ m) Filter.atTop Filter.atTop :=
      (Filter.tendsto_pow_atTop (by omega : m ≠ 0)).comp tendsto_natCast_atTop_atTop
    simpa only [Nat.cast_pow] using hp_pow.mono_left inf_le_left
  have hH_atTop :
      Filter.Tendsto (fun p : ℕ ↦ (((p ^ (m + 1) - 1) / a : ℕ) : ℝ)) filt Filter.atTop := by
    refine Filter.tendsto_atTop_mono' filt ?_ hG_atTop
    filter_upwards [Filter.mem_inf_of_right (Filter.mem_principal_self _)] with p ⟨hp, hap⟩
    have _ : Fact p.Prime := ⟨hp⟩
    have hlt := pow_lt_card_secondSubgroupH p m a (by omega) (by omega) hap
    rw [card_secondSubgroupH p m a (by omega) hap] at hlt; exact_mod_cast hlt.le
  obtain ⟨hrateG, hdistG⟩ := tendsto_ceil_div_and_dist hG_atTop hr0 hr1.le
  obtain ⟨hrateH, hdistH⟩ := tendsto_ceil_div_and_dist hH_atTop hr0 hr1.le
  have hev_ne : ∀ᶠ p : ℕ in filt, ∀ (hp : p.Prime) [Fact p.Prime] (hap : a ∣ p - 1),
      evalCode (generatedAffineSubgroup (secondSubgroupG p m) (secondSubgroupH p m a))
        (Classical.choose (exists_alpha_second p m a (Nat.le_of_lt hm) hap))
        ((X : (SecondField p m)[X]) ^ (p ^ m) - X)
        ((X : (SecondField p m)[X]) ^ ((p ^ (m + 1) - 1) / a)) r (D p) ≠ ⊥ := by
    have hev_rank := eventually_one_le_finrank_messageSpace_second hm ha hr0 hρ0
      (fun p _ ↦ SecondField p m) D hD_lim
    filter_upwards [hev_rank] with p hrank hp _ hap
    let α := Classical.choose (exists_alpha_second p m a (Nat.le_of_lt hm) hap)
    let A := generatedAffineSubgroup (secondSubgroupG p m) (secondSubgroupH p m a)
    have hα := Classical.choose_spec (exists_alpha_second p m a (Nat.le_of_lt hm) hap)
    have hrankC : 1 ≤ Module.finrank (SecondField p m)
        (evalCode A α ((X : (SecondField p m)[X]) ^ (p ^ m) - X)
          ((X : (SecondField p m)[X]) ^ ((p ^ (m + 1) - 1) / a)) r (D p)) := by
      rw [finrank_evalCode A α _ _ r
        (by rw [card_orbit_second p m a (Nat.le_of_lt hm) hap hα]; exact hD_le p hp hap)]
      exact hrank
    intro hbot; rw [hbot, finrank_bot] at hrankC; omega
  let distFn : ℕ → ENNReal := fun p ↦
    if hp : p.Prime then
      let _ : Fact p.Prime := ⟨hp⟩
      if hap : a ∣ p - 1 then
        let α := Classical.choose (exists_alpha_second p m a (Nat.le_of_lt hm) hap)
        let A := generatedAffineSubgroup (secondSubgroupG p m) (secondSubgroupH p m a)
        let C := evalCode A α ((X : (SecondField p m)[X]) ^ (p ^ m) - X)
          ((X : (SecondField p m)[X]) ^ ((p ^ (m + 1) - 1) / a)) r (D p)
        ENNReal.ofReal (((C : Set (orbit A α → SecondField p m)).hammingMinDist : ℝ) /
          ((n p : ℕ) : ℝ))
      else 0
    else 0
  have hev_dist : ∀ᶠ p : ℕ in filt, ENNReal.ofReal (max (1 - (D p : ℝ) / ((n p : ℕ) : ℝ))
        ((1 - r) ^ 2 - Real.sqrt (1 / (p : ℝ) +
          Real.sqrt ((p : ℝ) ^ (m + 1)) / (((p ^ (m + 1) - 1) / a : ℕ) : ℝ)))) ≤ distFn p := by
    filter_upwards [Filter.mem_inf_of_right (Filter.mem_principal_self _), hev_ne] with
      p ⟨hp, hap⟩ hne_p
    dsimp only [distFn]; simp only [hp, hap, ↓reduceDIte]
    let _ : Fact p.Prime := ⟨hp⟩
    have hα := Classical.choose_spec (exists_alpha_second p m a (Nat.le_of_lt hm) hap)
    exact ENNReal.ofReal_le_ofReal
      (secondInstantiation_distance_bound p m a hm ha hap hr0 hr1 (hD_le p hp hap) hα
        (hne_p hp hap))
  have hdist_alg : ENNReal.ofReal (1 - ρ) ≤ Filter.liminf distFn filt := by
    have hlim1 : Filter.Tendsto
        (fun p : ℕ ↦ ENNReal.ofReal (1 - (D p : ℝ) / ((n p : ℕ) : ℝ)))
        filt (nhds (ENNReal.ofReal (1 - ρ))) :=
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp (tendsto_const_nhds.sub hD_lim)
    rw [← hlim1.liminf_eq]
    exact Filter.liminf_le_liminf (hev_dist.mono fun _ hp ↦
      le_trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)) hp)
  have hdist_comb : ENNReal.ofReal ((1 - r) ^ 2) ≤ Filter.liminf distFn filt := by
    have h0 : Filter.Tendsto (fun p : ℕ ↦ (1 - r) ^ 2 - Real.sqrt (1 / (p : ℝ) +
          Real.sqrt ((p : ℝ) ^ (m + 1)) / (((p ^ (m + 1) - 1) / a : ℕ) : ℝ)))
        filt (nhds ((1 - r) ^ 2)) := by
      simpa using tendsto_const_nhds.sub
        (tendsto_secondSingularValue_bound_zero (Nat.le_of_lt hm) (by omega))
    have hlim2 := ENNReal.continuous_ofReal.continuousAt.tendsto.comp h0
    rw [← hlim2.liminf_eq]
    exact Filter.liminf_le_liminf (hev_dist.mono fun _ hp ↦
      le_trans (ENNReal.ofReal_le_ofReal (le_max_right _ _)) hp)
  have hdist_max : ENNReal.ofReal (max (1 - ρ) ((1 - r) ^ 2)) ≤ Filter.liminf distFn filt := by
    rw [ENNReal.ofReal_max]; exact max_le hdist_alg hdist_comb
  have hrate_lim : ENNReal.ofReal
      (((1 : ℝ) / (a : ℝ)) ^ (2 * m) * r * (r ^ (2 * m + 1) - (max 0 (r - ρ)) ^ (2 * m + 1)) /
        ((2 * m + 1).factorial : ℝ)) ≤
      Filter.liminf (fun p : ℕ ↦
        if hp : p.Prime then
          let _ : Fact p.Prime := ⟨hp⟩
          if hap : a ∣ p - 1 then
            let α := Classical.choose (exists_alpha_second p m a (Nat.le_of_lt hm) hap)
            let A := generatedAffineSubgroup (secondSubgroupG p m) (secondSubgroupH p m a)
            let C := evalCode A α ((X : (SecondField p m)[X]) ^ (p ^ m) - X)
              ((X : (SecondField p m)[X]) ^ ((p ^ (m + 1) - 1) / a)) r (D p)
            ENNReal.ofReal ((Module.finrank (SecondField p m) C : ℝ) / ((n p : ℕ) : ℝ))
          else 0
        else 0) filt := by
    have hcongr :
        Filter.liminf (fun p : ℕ ↦
          if hp : p.Prime then
            let _ : Fact p.Prime := ⟨hp⟩
            ENNReal.ofReal ((Module.finrank (SecondField p m)
              (messageSpace (X ^ (p ^ m) - X : (SecondField p m)[X])
                (X ^ ((p ^ (m + 1) - 1) / a) : (SecondField p m)[X]) r (D p)) : ℝ) /
              ((n p : ℕ) : ℝ))
          else 0) filt =
        Filter.liminf (fun p : ℕ ↦
          if hp : p.Prime then
            let _ : Fact p.Prime := ⟨hp⟩
            if hap : a ∣ p - 1 then
              let α := Classical.choose (exists_alpha_second p m a (Nat.le_of_lt hm) hap)
              let A := generatedAffineSubgroup (secondSubgroupG p m) (secondSubgroupH p m a)
              let C := evalCode A α ((X : (SecondField p m)[X]) ^ (p ^ m) - X)
                ((X : (SecondField p m)[X]) ^ ((p ^ (m + 1) - 1) / a)) r (D p)
              ENNReal.ofReal ((Module.finrank (SecondField p m) C : ℝ) / ((n p : ℕ) : ℝ))
            else 0
          else 0) filt := by
      refine Filter.liminf_congr ?_
      filter_upwards [Filter.mem_inf_of_right (Filter.mem_principal_self _)] with p ⟨hp, hap⟩
      simp only [hp, hap, ↓reduceDIte]; let _ : Fact p.Prime := ⟨hp⟩
      have hα := Classical.choose_spec (exists_alpha_second p m a (Nat.le_of_lt hm) hap)
      rw [finrank_evalCode _ _ _ _ r
        (by rw [card_orbit_second p m a (Nat.le_of_lt hm) hap hα]; exact hD_le p hp hap)]
    rw [← hcongr]
    exact liminf_rate_second_ge hm ha hr0 hr1.le hρ0 (fun p _ ↦ SecondField p m) D hD_lim
  exact ⟨hcards, hscaleG, hscaleH, hrateG, hrateH, hdistG, hdistH, hdist_max, hrate_lim⟩

/-- Theorem 5.3 (Section 5.2): specialization of Theorem 5.4 (`thm_params_second`) to the
full-degree regime `D(p) = n(p) = p ^ (m * (m + 1)) * ((p ^ (m + 1) - 1) / a)` (`ρ = 1`), giving
asymptotic global relative distance `δ ≥ (1 - r) ^ 2` and asymptotic global rate
`R ≥ ((1 / a) ^ (2 * m) * r ^ (2 * m + 2)) / (2 * m + 1)!`. -/
theorem thm_params_second2 {m a : ℕ} (hm : 2 ≤ m) (ha : 2 ≤ a) {r : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) :
    let filt := Filter.atTop ⊓ Filter.principal {p : ℕ | p.Prime ∧ a ∣ p - 1}
    let n : ℕ → ℕ := fun p ↦ p ^ (m * (m + 1)) * ((p ^ (m + 1) - 1) / a)
    (∀ (p : ℕ) [Fact p.Prime] (hap : a ∣ p - 1),
      let α := Classical.choose (exists_alpha_second p m a (Nat.le_of_lt hm) hap)
      let A := generatedAffineSubgroup (secondSubgroupG p m) (secondSubgroupH p m a)
      (orbit A α).card = n p ∧
      Nat.card (translationSubgroup (secondSubgroupG p m)) = p ^ m ∧
      Nat.card (scalingSubgroup (secondSubgroupH p m a)) = (p ^ (m + 1) - 1) / a) ∧
    Filter.Tendsto (fun p : ℕ ↦ ((p ^ m : ℕ) : ℝ) /
        (((n p : ℕ) : ℝ) ^ ((m : ℝ) / (((m + 1) ^ 2 : ℕ) : ℝ))))
      filt (nhds ((a : ℝ) ^ ((m : ℝ) / (((m + 1) ^ 2 : ℕ) : ℝ)))) ∧
    Filter.Tendsto (fun p : ℕ ↦ (((p ^ (m + 1) - 1) / a : ℕ) : ℝ) /
        (((n p : ℕ) : ℝ) ^ ((1 : ℝ) / ((m + 1 : ℕ) : ℝ))))
      filt (nhds (((1 : ℝ) / (a : ℝ)) ^ ((m : ℝ) / ((m + 1 : ℕ) : ℝ)))) ∧
    Filter.Tendsto (fun p : ℕ ↦ (Nat.ceil (r * ((p ^ m : ℕ) : ℝ)) : ℝ) / ((p ^ m : ℕ) : ℝ))
      filt (nhds r) ∧
    Filter.Tendsto (fun p : ℕ ↦ (Nat.ceil (r * (((p ^ (m + 1) - 1) / a : ℕ) : ℝ)) : ℝ) /
        (((p ^ (m + 1) - 1) / a : ℕ) : ℝ)) filt (nhds r) ∧
    Filter.Tendsto (fun p : ℕ ↦ (((p ^ m - Nat.ceil (r * ((p ^ m : ℕ) : ℝ)) + 1 : ℕ) : ℝ) /
        ((p ^ m : ℕ) : ℝ))) filt (nhds (1 - r)) ∧
    Filter.Tendsto (fun p : ℕ ↦
        ((((p ^ (m + 1) - 1) / a - Nat.ceil (r * (((p ^ (m + 1) - 1) / a : ℕ) : ℝ)) + 1 :
          ℕ) : ℝ) / (((p ^ (m + 1) - 1) / a : ℕ) : ℝ))) filt (nhds (1 - r)) ∧
    ENNReal.ofReal ((1 - r) ^ 2) ≤ Filter.liminf (fun p : ℕ ↦
        if hp : p.Prime then
          let _ : Fact p.Prime := ⟨hp⟩
          if hap : a ∣ p - 1 then
            let α := Classical.choose (exists_alpha_second p m a (Nat.le_of_lt hm) hap)
            let A := generatedAffineSubgroup (secondSubgroupG p m) (secondSubgroupH p m a)
            let C := evalCode A α ((X : (SecondField p m)[X]) ^ (p ^ m) - X)
              ((X : (SecondField p m)[X]) ^ ((p ^ (m + 1) - 1) / a)) r (n p)
            ENNReal.ofReal (((C : Set (orbit A α → SecondField p m)).hammingMinDist : ℝ) /
              ((n p : ℕ) : ℝ))
          else 0
        else 0) filt ∧
    ENNReal.ofReal
      (((1 : ℝ) / (a : ℝ)) ^ (2 * m) * r ^ (2 * m + 2) / ((2 * m + 1).factorial : ℝ)) ≤
      Filter.liminf (fun p : ℕ ↦
        if hp : p.Prime then
          let _ : Fact p.Prime := ⟨hp⟩
          if hap : a ∣ p - 1 then
            let α := Classical.choose (exists_alpha_second p m a (Nat.le_of_lt hm) hap)
            let A := generatedAffineSubgroup (secondSubgroupG p m) (secondSubgroupH p m a)
            let C := evalCode A α ((X : (SecondField p m)[X]) ^ (p ^ m) - X)
              ((X : (SecondField p m)[X]) ^ ((p ^ (m + 1) - 1) / a)) r (n p)
            ENNReal.ofReal ((Module.finrank (SecondField p m) C : ℝ) / ((n p : ℕ) : ℝ))
          else 0
        else 0) filt := by
  intro filt n
  have hD_lim : Filter.Tendsto
      (fun p : ℕ ↦ ((n p : ℕ) : ℝ) / ((p ^ (m * (m + 1)) * ((p ^ (m + 1) - 1) / a) : ℕ) : ℝ))
      filt (nhds 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.mem_inf_of_right (Filter.mem_principal_self _)] with p ⟨hp, hap⟩
    have _ : Fact p.Prime := ⟨hp⟩
    have hn_pos : (0 : ℝ) < ((n p : ℕ) : ℝ) := by
      have hlt := pow_lt_card_secondSubgroupH p m a (by omega) (by omega) hap
      rw [card_secondSubgroupH p m a (by omega) hap] at hlt
      exact Nat.cast_pos.mpr (Nat.mul_pos (pow_pos hp.pos _) (lt_trans (pow_pos hp.pos m) hlt))
    dsimp only [n]; rw [div_self hn_pos.ne']
  have hmain := thm_params_second hm ha hr0 hr1 zero_lt_one n
    (fun _ _ _ ↦ le_refl _) hD_lim
  dsimp only at hmain
  have hmax_dist : max (1 - (1 : ℝ)) ((1 - r) ^ 2) = (1 - r) ^ 2 :=
    max_eq_right (by linarith [sq_nonneg (1 - r)])
  have hmax_rate : max (0 : ℝ) (r - 1) = 0 := max_eq_left (by linarith)
  have hrate_eq :
      ((1 : ℝ) / (a : ℝ)) ^ (2 * m) * r * (r ^ (2 * m + 1) - (max 0 (r - 1)) ^ (2 * m + 1)) /
        ((2 * m + 1).factorial : ℝ) =
      ((1 : ℝ) / (a : ℝ)) ^ (2 * m) * r ^ (2 * m + 2) / ((2 * m + 1).factorial : ℝ) := by
    rw [hmax_rate, zero_pow (by omega), sub_zero, mul_assoc, ← pow_succ']
  rw [hmax_dist, hrate_eq] at hmain
  exact hmain

end MainTheorems

end Papers.arxiv_2603_24788

end
