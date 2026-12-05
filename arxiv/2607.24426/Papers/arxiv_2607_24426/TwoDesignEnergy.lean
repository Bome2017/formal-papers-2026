module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hengfeng Liu, Chunming Tang, Cuiling Fan,
   Zhengchun Zhou, "When Do Subset Sums in Finite Abelian Groups Support $2$-Designs?",
   arXiv:2607.24426, https://arxiv.org/abs/2607.24426. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_24426.Preliminaries
public import Papers.arxiv_2607_24426.PosetAndRamanujan
public import Papers.arxiv_2607_24426.OneDesign

import Mathlib.GroupTheory.Exponent
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Character Energy and Energy Expansion for Subset-Sum $2$-Designs

This module formalizes Subsection 3.2 of Liu, Tang, Fan, and Zhou (`arXiv:2607.24426`),
establishing the second-moment identity for $2$-designs, constancy of the character energy
`charEnergy` on nontrivial characters, the poset expansion of `charEnergy` in terms of
`designCoeffA` and Ramanujan sums `ramanujanSum`, and the exponent divisibility condition
`exp(G) ∣ k` for subset-sum $2$-designs, under standard Lean axioms.

## Main declarations

- `sum_normSq_sum_block_eq`: second-moment identity for any $2$-`(v, k, l)` design that is also
  a $1$-`(v, k, r)` design.
- `charEnergy`, `charEnergy_def`, `charEnergy_eq_sum_mul_conj`,
  `charEnergy_eq_of_isBlockDesign_two`: character energy `E_χ` of `subsetSumBlocks G k x` and its
  constant value `(r - l) * |G|` on nontrivial characters `χ ≠ 1` of a subset-sum $2$-design.
- `designCoeffA`, `designCoeffA_def`, `designCoeffA_eq_zero_of_not_dvd`, `designCoeffA_of_dvd`,
  `designCoeffA_ne_zero`: the cyclic-order energy coefficients `A_d` and their nonvanishing.
- `cyclicSubgroupsContaining`, `cyclicSubgroupsContaining_def`, `mem_cyclicSubgroupsContaining_iff`,
  `GlobalEnergyConst`, `globalEnergyConst_def`: upper cyclic-subgroup filters and the global
  constant-energy system on nontrivial cyclic subgroups of `CharGroup G`.
- `charEnergy_expansion`, `globalEnergyConst_of_isBlockDesign_two`: expansion of `charEnergy` as
  `β + ∑_{C ≥ ⟨χ⟩} A_{|C|} R_C(x)` and constancy of the upper sum for $2$-designs.
- `exponent_dvd_of_isBlockDesign_two`, `addExponent_dvd_of_isBlockDesign_two`: necessary
  divisibility `exp(G) ∣ k` when `subsetSumBlocks G k x` is a $2$-design for `2 ≤ k ≤ |G| - 1`.

## Source correspondence

- `2-design_final.tex` (`arXiv:2607.24426`), Subsection 3.2:
  - Equation `\eqref{eq:design-second-moment}`: `sum_normSq_sum_block_eq`.
  - Proposition `\label{prop:design-energy-constant}`: `charEnergy`,
    `charEnergy_eq_of_isBlockDesign_two`.
  - Equation `\eqref{eq:Ad-definition}`: `designCoeffA`, `designCoeffA_ne_zero`.
  - Theorem `\label{thm:energy-expansion}` (Equation `\eqref{eq:energy-system}`):
    `cyclicSubgroupsContaining`, `GlobalEnergyConst`, `charEnergy_expansion`,
    `globalEnergyConst_of_isBlockDesign_two`.
  - Proposition `\label{prop:exp-divides-k}`: `exponent_dvd_of_isBlockDesign_two`,
    `addExponent_dvd_of_isBlockDesign_two`.
-/

@[expose] public section

namespace Papers.arxiv_2607_24426

/-! ### 1. Second-Moment Identity and Character Energy -/

section SecondMomentAndEnergy

private lemma sum_mul_sum_eq_diag_add_offDiag {α R : Type*} [CommRing R]
    (s : Finset α) (a b : α → R) :
    (∑ u ∈ s, a u) * (∑ v ∈ s, b v) =
      ∑ u ∈ s, a u * b u + ∑ p ∈ s.offDiag, a p.1 * b p.2 := by
  classical
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  have hpart : s ×ˢ s = s.diag ∪ s.offDiag := (Finset.diag_union_offDiag s).symm
  have hdisj : Disjoint s.diag s.offDiag := Finset.disjoint_diag_offDiag s
  rw [hpart, Finset.sum_union hdisj, Finset.sum_diag]

private lemma complex_mul_conj_eq_norm_sq (z : ℂ) :
    z * starRingEnd ℂ z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- Second-moment identity for a `2`-`(v, k, l)` block design that is also a `1`-`(v, k, r)` block
design: `∑ β ∈ B, ‖∑ u ∈ β, f u‖^2 = (r - l) * ∑ u, ‖f u‖^2 + l * ‖∑ u, f u‖^2`. -/
theorem sum_normSq_sum_block_eq {V : Type*} [Fintype V] {v k l r : ℕ} {B : Finset (Finset V)}
    (hB2 : IsBlockDesign 2 v k l B) (hB1 : IsBlockDesign 1 v k r B) (f : V → ℂ) :
    ∑ β ∈ B, ‖∑ u ∈ β, f u‖ ^ 2 =
      ((r : ℝ) - (l : ℝ)) * ∑ u : V, ‖f u‖ ^ 2 + (l : ℝ) * ‖∑ u : V, f u‖ ^ 2 := by
  classical
  have hB1_cnt := (isBlockDesign_iff.mp hB1).2.2
  have hB2_cnt := (isBlockDesign_iff.mp hB2).2.2
  have hdiag_cnt : ∀ u : V, (B.filter (fun β ↦ u ∈ β)).card = r := by
    intro u
    have hfilt : B.filter (fun β ↦ u ∈ β) = B.filter ({u} ⊆ ·) := by
      ext β
      simp only [Finset.mem_filter, Finset.singleton_subset_iff]
    rw [hfilt]
    exact hB1_cnt {u} (Finset.card_singleton u)
  have hoff_cnt : ∀ p ∈ (Finset.univ : Finset V).offDiag,
      (B.filter (fun β ↦ p ∈ β.offDiag)).card = l := by
    intro p hp
    have hne : p.1 ≠ p.2 := (Finset.mem_offDiag.mp hp).2.2
    have hfilt : B.filter (fun β ↦ p ∈ β.offDiag) = B.filter ({p.1, p.2} ⊆ ·) := by
      ext β
      simp only [Finset.mem_filter, Finset.mem_offDiag, Finset.insert_subset_iff,
        Finset.singleton_subset_iff]
      exact ⟨fun ⟨hβ, hp1, hp2, _⟩ ↦ ⟨hβ, hp1, hp2⟩, fun ⟨hβ, hp1, hp2⟩ ↦ ⟨hβ, hp1, hp2, hne⟩⟩
    rw [hfilt]
    exact hB2_cnt {p.1, p.2} (Finset.card_pair hne)
  have hsum_block : ∀ β ∈ B, ((‖∑ u ∈ β, f u‖ ^ 2 : ℝ) : ℂ) =
      ∑ u ∈ β, f u * starRingEnd ℂ (f u) +
        ∑ p ∈ β.offDiag, f p.1 * starRingEnd ℂ (f p.2) := by
    intro β _
    rw [← complex_mul_conj_eq_norm_sq, map_sum]
    exact sum_mul_sum_eq_diag_add_offDiag β f (fun u ↦ starRingEnd ℂ (f u))
  have hdiag_sum :
      ∑ β ∈ B, ∑ u ∈ β, f u * starRingEnd ℂ (f u) =
        (r : ℂ) * ∑ u : V, f u * starRingEnd ℂ (f u) := by
    have h1 : ∀ β ∈ B, ∑ u ∈ β, f u * starRingEnd ℂ (f u) =
        ∑ u : V, if u ∈ β then f u * starRingEnd ℂ (f u) else 0 := fun β _ ↦ by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← Finset.sum_filter, Finset.sum_const, hdiag_cnt u, nsmul_eq_mul]
  have hoff_sum :
      ∑ β ∈ B, ∑ p ∈ β.offDiag, f p.1 * starRingEnd ℂ (f p.2) =
        (l : ℂ) * ∑ p ∈ (Finset.univ : Finset V).offDiag, f p.1 * starRingEnd ℂ (f p.2) := by
    have h1 : ∀ β ∈ B, ∑ p ∈ β.offDiag, f p.1 * starRingEnd ℂ (f p.2) =
        ∑ p ∈ (Finset.univ : Finset V).offDiag,
          if p ∈ β.offDiag then f p.1 * starRingEnd ℂ (f p.2) else 0 := fun β _ ↦ by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
      ext p
      simp only [Finset.mem_filter, Finset.mem_offDiag, Finset.mem_univ, true_and]
      tauto
    rw [Finset.sum_congr rfl h1, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [← Finset.sum_filter, Finset.sum_const, hoff_cnt p hp, nsmul_eq_mul]
  have hfull :
      ∑ p ∈ (Finset.univ : Finset V).offDiag, f p.1 * starRingEnd ℂ (f p.2) =
        ((‖∑ u : V, f u‖ ^ 2 : ℝ) : ℂ) - ∑ u : V, f u * starRingEnd ℂ (f u) := by
    have hexp := sum_mul_sum_eq_diag_add_offDiag Finset.univ f (fun u ↦ starRingEnd ℂ (f u))
    rw [← map_sum, complex_mul_conj_eq_norm_sq] at hexp
    exact eq_sub_of_add_eq' hexp.symm
  apply Complex.ofReal_injective
  calc
    ((∑ β ∈ B, ‖∑ u ∈ β, f u‖ ^ 2 : ℝ) : ℂ)
      = ∑ β ∈ B, ((‖∑ u ∈ β, f u‖ ^ 2 : ℝ) : ℂ) := by push_cast; rfl
    _ = ∑ β ∈ B, (∑ u ∈ β, f u * starRingEnd ℂ (f u) +
          ∑ p ∈ β.offDiag, f p.1 * starRingEnd ℂ (f p.2)) := Finset.sum_congr rfl hsum_block
    _ = (∑ β ∈ B, ∑ u ∈ β, f u * starRingEnd ℂ (f u)) +
          ∑ β ∈ B, ∑ p ∈ β.offDiag, f p.1 * starRingEnd ℂ (f p.2) := Finset.sum_add_distrib
    _ = (r : ℂ) * ∑ u : V, f u * starRingEnd ℂ (f u) +
          (l : ℂ) * (((‖∑ u : V, f u‖ ^ 2 : ℝ) : ℂ) -
            ∑ u : V, f u * starRingEnd ℂ (f u)) := by rw [hdiag_sum, hoff_sum, hfull]
    _ = ((r : ℂ) - (l : ℂ)) * ∑ u : V, ((‖f u‖ ^ 2 : ℝ) : ℂ) +
          (l : ℂ) * ((‖∑ u : V, f u‖ ^ 2 : ℝ) : ℂ) := by
          simp_rw [complex_mul_conj_eq_norm_sq]
          ring
    _ = ((((r : ℝ) - (l : ℝ)) * ∑ u : V, ‖f u‖ ^ 2 + (l : ℝ) * ‖∑ u : V, f u‖ ^ 2 : ℝ) : ℂ) := by
          push_cast; rfl

/-- The character energy `E_χ = ∑_{B ∈ ℬ_k^x} |∑_{b ∈ B} χ(b)|^2`. -/
noncomputable def charEnergy (G : Type*) [Fintype G] [AddCommGroup G]
    (k : ℕ) (x : G) (χ : CharGroup G) : ℝ :=
  ∑ B ∈ subsetSumBlocks G k x, ‖∑ b ∈ B, charVal χ b‖ ^ 2

/-- Definitional unfolding of `charEnergy`. -/
lemma charEnergy_def (G : Type*) [Fintype G] [AddCommGroup G]
    (k : ℕ) (x : G) (χ : CharGroup G) :
    charEnergy G k x χ = ∑ B ∈ subsetSumBlocks G k x, ‖∑ b ∈ B, charVal χ b‖ ^ 2 := rfl

/-- Complex expansion of `charEnergy` via character conjugation `conj(χ(b)) = χ(-b)`. -/
lemma charEnergy_eq_sum_mul_conj {G : Type*} [Fintype G] [AddCommGroup G]
    (k : ℕ) (x : G) (χ : CharGroup G) :
    (charEnergy G k x χ : ℂ) =
      ∑ B ∈ subsetSumBlocks G k x, (∑ b ∈ B, charVal χ b) * (∑ b ∈ B, charVal χ (-b)) := by
  rw [charEnergy_def]
  push_cast
  refine Finset.sum_congr rfl fun B _ ↦ ?_
  rw [← Complex.ofReal_pow, ← complex_mul_conj_eq_norm_sq, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun b _ ↦ star_charVal χ b

/-- For a subset-sum `2`-`(|G|, k, l)` design with replication number `r` and `2 ≤ k ≤ |G|`,
every nontrivial character `χ ≠ 1` has constant energy `(r - l) * |G|`. -/
theorem charEnergy_eq_of_isBlockDesign_two {G : Type*} [Fintype G] [AddCommGroup G]
    {k l r : ℕ} {x : G} (_hk2 : 2 ≤ k) (_hkn : k ≤ Fintype.card G)
    (hB2 : IsBlockDesign 2 (Fintype.card G) k l (subsetSumBlocks G k x))
    (hB1 : IsBlockDesign 1 (Fintype.card G) k r (subsetSumBlocks G k x))
    {χ : CharGroup G} (hχ : χ ≠ 1) :
    charEnergy G k x χ = ((r : ℝ) - (l : ℝ)) * (Fintype.card G : ℝ) := by
  classical
  rw [charEnergy_def, sum_normSq_sum_block_eq hB2 hB1 (charVal χ)]
  have hnorm_sum : ∑ u : G, ‖charVal χ u‖ ^ 2 = (Fintype.card G : ℝ) := by
    simp [norm_charVal]
  have horth : ∑ u : G, charVal χ u = 0 := by
    rw [sum_charVal_group, ite_eq_right_iff.mpr (fun h ↦ absurd h hχ)]
  rw [hnorm_sum, horth, norm_zero, zero_pow two_ne_zero, mul_zero, add_zero]

end SecondMomentAndEnergy

/-! ### 2. Cyclic-Order Energy Coefficients and Global Energy System -/

section DesignCoeffAndPoset

/-- The cyclic-order energy coefficient `A_d` associated with group order `n` and block size `k`. -/
noncomputable def designCoeffA (n k d : ℕ) : ℂ :=
  if d ∣ k then
    (n : ℂ) * (-1 : ℂ) ^ (k + k / d - 3) * (((n / d - 2).choose (k / d - 1) : ℕ) : ℂ)
  else 0

/-- Definitional unfolding of `designCoeffA`. -/
lemma designCoeffA_def (n k d : ℕ) :
    designCoeffA n k d =
      if d ∣ k then
        (n : ℂ) * (-1 : ℂ) ^ (k + k / d - 3) * (((n / d - 2).choose (k / d - 1) : ℕ) : ℂ)
      else 0 := rfl

/-- `designCoeffA n k d` vanishes whenever `d` does not divide `k`. -/
lemma designCoeffA_eq_zero_of_not_dvd {n k d : ℕ} (hd : ¬ d ∣ k) :
    designCoeffA n k d = 0 :=
  ite_eq_right_iff.mpr fun h ↦ absurd h hd

/-- Explicit value of `designCoeffA n k d` when `d ∣ k`. -/
lemma designCoeffA_of_dvd {n k d : ℕ} (hd : d ∣ k) :
    designCoeffA n k d =
      (n : ℂ) * (-1 : ℂ) ^ (k + k / d - 3) * (((n / d - 2).choose (k / d - 1) : ℕ) : ℂ) :=
  ite_eq_left_iff.mpr fun h ↦ absurd hd h

/-- Nonvanishing of `designCoeffA n k d` when `2 ≤ d`, `d ∣ k`, `d ∣ n`, and `2 ≤ k ≤ n - 1`. -/
lemma designCoeffA_ne_zero {n k d : ℕ} (hd : 2 ≤ d) (hdk : d ∣ k) (hdn : d ∣ n)
    (hk2 : 2 ≤ k) (hkn : k ≤ n - 1) : designCoeffA n k d ≠ 0 := by
  rw [designCoeffA_of_dvd hdk]
  have hn_pos : 0 < n := by omega
  have hd_pos : 0 < d := by omega
  have hq_pos : 1 ≤ k / d := Nat.div_pos (Nat.le_of_dvd (by omega) hdk) hd_pos
  have hlt_q : k / d < n / d := by
    by_contra! hle
    have hmul : n ≤ k := by
      calc n = d * (n / d) := (Nat.mul_div_cancel' hdn).symm
        _ ≤ d * (k / d) := Nat.mul_le_mul_left d hle
        _ = k := Nat.mul_div_cancel' hdk
    omega
  have hchoose_pos : 0 < (n / d - 2).choose (k / d - 1) := Nat.choose_pos (by omega)
  refine mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr hn_pos.ne') ?_) ?_
  · exact pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
  · exact Nat.cast_ne_zero.mpr hchoose_pos.ne'

/-- The finset of cyclic subgroups `C ≤ CharGroup G` containing `D`. -/
noncomputable def cyclicSubgroupsContaining {G : Type*} [AddCommGroup G] [Fintype G]
    (D : Subgroup (CharGroup G)) : Finset (Subgroup (CharGroup G)) := by
  classical
  let _ : Fintype (Subgroup (CharGroup G)) := Fintype.ofFinite _
  exact (Finset.univ : Finset (Subgroup (CharGroup G))).filter (fun C ↦ IsCyclic C ∧ D ≤ C)

/-- Definitional unfolding of `cyclicSubgroupsContaining`. -/
lemma cyclicSubgroupsContaining_def {G : Type*} [AddCommGroup G] [Fintype G]
    (D : Subgroup (CharGroup G)) :
    cyclicSubgroupsContaining D =
      (by
        classical
        let _ : Fintype (Subgroup (CharGroup G)) := Fintype.ofFinite _
        exact (Finset.univ : Finset (Subgroup (CharGroup G))).filter
          (fun C ↦ IsCyclic C ∧ D ≤ C)) := rfl

/-- Membership characterization for `cyclicSubgroupsContaining D`. -/
@[simp, grind =]
lemma mem_cyclicSubgroupsContaining_iff {G : Type*} [AddCommGroup G] [Fintype G]
    {D C : Subgroup (CharGroup G)} :
    C ∈ cyclicSubgroupsContaining D ↔ IsCyclic C ∧ D ≤ C := by
  classical
  rw [cyclicSubgroupsContaining_def]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

/-- Predicate asserting that the cyclic poset sum `∑_{C ≥ D} A_{|C|} R_C(x)` takes the constant
value `κ` over all nontrivial cyclic subgroups `D ≤ CharGroup G`. -/
def GlobalEnergyConst (G : Type*) [AddCommGroup G] [Fintype G]
    (k : ℕ) (x : G) (κ : ℂ) : Prop :=
  ∀ D : Subgroup (CharGroup G), D ≠ ⊥ → IsCyclic D →
    ∑ C ∈ cyclicSubgroupsContaining D,
      designCoeffA (Fintype.card G) k (Nat.card C) * ramanujanSum C x = κ

/-- Definitional unfolding of `GlobalEnergyConst`. -/
lemma globalEnergyConst_def (G : Type*) [AddCommGroup G] [Fintype G]
    (k : ℕ) (x : G) (κ : ℂ) :
    GlobalEnergyConst G k x κ ↔
      ∀ D : Subgroup (CharGroup G), D ≠ ⊥ → IsCyclic D →
        ∑ C ∈ cyclicSubgroupsContaining D,
          designCoeffA (Fintype.card G) k (Nat.card C) * ramanujanSum C x = κ := Iff.rfl

end DesignCoeffAndPoset

/-! ### 3. Power-Series Expansion of Character Energy -/

section EnergyExpansion

private noncomputable def rgSeries (c : ℂ) : PowerSeries ℂ :=
  (PowerSeries.C c * PowerSeries.X) * (1 + PowerSeries.C c * PowerSeries.X)⁻¹

private lemma constantCoeff_one_add_C_mul_X (c : ℂ) :
    PowerSeries.constantCoeff (1 + PowerSeries.C c * PowerSeries.X) = 1 := by
  simp

private lemma inv_one_add_C_mul_X (c : ℂ) :
    (1 + PowerSeries.C c * PowerSeries.X)⁻¹ = PowerSeries.mk (fun m ↦ (-c) ^ m) := by
  rw [PowerSeries.inv_eq_iff_mul_eq_one (by simp)]
  ext m
  cases m with
  | zero =>
    simp [mul_add, ← mul_assoc]
  | succ m =>
    rw [mul_add, mul_one, map_add, PowerSeries.coeff_mk]
    have hmul : (PowerSeries.mk fun n ↦ (-c) ^ n) * (PowerSeries.C c * PowerSeries.X) =
        PowerSeries.X ^ 1 * (PowerSeries.C c * PowerSeries.mk fun n ↦ (-c) ^ n) := by
      rw [pow_one]; ring
    rw [hmul, PowerSeries.coeff_X_pow_mul', ite_eq_left_iff.mpr (by omega), Nat.add_sub_cancel,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_mk, pow_succ, PowerSeries.coeff_one]
    simp
    ring

private lemma coeff_rgSeries_zero (c : ℂ) : PowerSeries.coeff 0 (rgSeries c) = 0 := by
  rw [rgSeries, mul_comm (PowerSeries.C c) PowerSeries.X, mul_assoc,
    ← pow_one (PowerSeries.X : PowerSeries ℂ), PowerSeries.coeff_X_pow_mul']
  simp

private lemma coeff_rgSeries_succ (c : ℂ) (m : ℕ) :
    PowerSeries.coeff (m + 1) (rgSeries c) = (-1 : ℂ) ^ m * c ^ (m + 1) := by
  rw [rgSeries, inv_one_add_C_mul_X, mul_comm (PowerSeries.C c) PowerSeries.X, mul_assoc,
    ← pow_one (PowerSeries.X : PowerSeries ℂ), PowerSeries.coeff_X_pow_mul',
    ite_eq_left_iff.mpr (by omega), Nat.add_sub_cancel, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_mk, neg_eq_neg_one_mul, mul_pow, pow_succ']
  ring

private lemma toPowerSeries_prod {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℂ) :
    ((∏ i ∈ s, f i : Polynomial ℂ) : PowerSeries ℂ) =
      ∏ i ∈ s, ((f i : Polynomial ℂ) : PowerSeries ℂ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Polynomial.coe_one]
  | insert a s ha ih => simp [Finset.prod_insert ha, Polynomial.coe_mul, ih]

private lemma toPowerSeries_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℂ) :
    ((∑ i ∈ s, f i : Polynomial ℂ) : PowerSeries ℂ) =
      ∑ i ∈ s, ((f i : Polynomial ℂ) : PowerSeries ℂ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Polynomial.coe_zero]
  | insert a s ha ih => simp [Finset.sum_insert ha, Polynomial.coe_add, ih]

private lemma prod_one_add_charVal_ps {G : Type*} [AddCommGroup G]
    (U : Finset G) (η : CharGroup G) :
    ∏ g ∈ U, (1 + PowerSeries.C (charVal η g) * PowerSeries.X) =
      ∑ S ∈ U.powerset, PowerSeries.C (charVal η (∑ g ∈ S, g)) * PowerSeries.X ^ S.card := by
  have hpoly := congrArg (fun p : Polynomial ℂ ↦ (p : PowerSeries ℂ))
    (prod_one_add_charVal_X U η)
  rw [toPowerSeries_prod, toPowerSeries_sum] at hpoly
  simpa only [Polynomial.coe_add, Polynomial.coe_mul,
    Polynomial.coe_one, Polynomial.coe_C, Polynomial.coe_X, Polynomial.coe_pow] using hpoly

private lemma prod_univ_one_add_charVal_ps {G : Type*} [AddCommGroup G] [Fintype G]
    (η : CharGroup G) :
    ∏ g : G, (1 + PowerSeries.C (charVal η g) * PowerSeries.X) =
      (1 - PowerSeries.C ((-1 : ℂ) ^ orderOf η) * PowerSeries.X ^ orderOf η) ^
        (Fintype.card G / orderOf η) := by
  classical
  have hpun := punctured_prod_charVal_powerSeries η
  have hmul := congrArg (fun F : PowerSeries ℂ ↦ (1 + PowerSeries.X) * F) hpun
  have hcancel : (1 + PowerSeries.X : PowerSeries ℂ) *
      ((1 - (-PowerSeries.X : PowerSeries ℂ) ^ orderOf η) ^ (Fintype.card G / orderOf η) *
        (1 + PowerSeries.X : PowerSeries ℂ)⁻¹) =
      (1 - (-PowerSeries.X : PowerSeries ℂ) ^ orderOf η) ^ (Fintype.card G / orderOf η) := by
    rw [mul_left_comm, PowerSeries.mul_inv_cancel _ (by simp), mul_one]
  rw [hcancel] at hmul
  have hlhs : (1 + PowerSeries.X : PowerSeries ℂ) *
      ((∏ a ∈ Finset.univ.erase (0 : G),
        (1 + Polynomial.C (charVal η a) * Polynomial.X) : Polynomial ℂ) : PowerSeries ℂ) =
      ∏ g : G, (1 + PowerSeries.C (charVal η g) * PowerSeries.X) := by
    have hsplit := Finset.mul_prod_erase (Finset.univ : Finset G)
      (fun g ↦ 1 + PowerSeries.C (charVal η g) * PowerSeries.X) (Finset.mem_univ (0 : G))
    rw [charVal_zero, map_one, one_mul] at hsplit
    rw [toPowerSeries_prod]
    simpa only [Polynomial.coe_add, Polynomial.coe_mul,
      Polynomial.coe_one, Polynomial.coe_C, Polynomial.coe_X] using hsplit
  rw [hlhs] at hmul
  have hneg : (-PowerSeries.X : PowerSeries ℂ) ^ orderOf η =
      PowerSeries.C ((-1 : ℂ) ^ orderOf η) * PowerSeries.X ^ orderOf η := by
    rw [neg_eq_neg_one_mul, mul_pow, ← map_one PowerSeries.C, ← map_neg, ← map_pow]
  rwa [hneg] at hmul

private lemma energySeries_eq_prod_decomp {G : Type*} [AddCommGroup G] [Fintype G]
    (χ η : CharGroup G) :
    (∑ B ∈ (Finset.univ : Finset G).powerset,
      PowerSeries.C
        ((∑ u ∈ B, charVal χ u) * (∑ v ∈ B, charVal χ (-v)) * charVal η (∑ g ∈ B, g)) *
        PowerSeries.X ^ B.card) =
      (∏ g : G, (1 + PowerSeries.C (charVal η g) * PowerSeries.X)) *
        ((∑ g : G, PowerSeries.C (charVal χ g) * rgSeries (charVal η g)) *
          (∑ g : G, PowerSeries.C (charVal χ (-g)) * rgSeries (charVal η g)) +
          ∑ g : G, (rgSeries (charVal η g) - rgSeries (charVal η g) ^ 2)) := by
  classical
  let S : PowerSeries ℂ := ∏ g : G, (1 + PowerSeries.C (charVal η g) * PowerSeries.X)
  let r : G → PowerSeries ℂ := fun g ↦ rgSeries (charVal η g)
  have hdiag_val : ∀ u : G,
      (∑ B ∈ Finset.univ.powerset.filter (fun B : Finset G ↦ u ∈ B),
        PowerSeries.C (charVal η (∑ g ∈ B, g)) * PowerSeries.X ^ B.card) = S * r u := by
    intro u
    have hbij :
        ∑ B ∈ Finset.univ.powerset.filter (fun B : Finset G ↦ u ∈ B),
          PowerSeries.C (charVal η (∑ g ∈ B, g)) * PowerSeries.X ^ B.card =
        ∑ T ∈ (Finset.univ.erase u).powerset,
          (PowerSeries.C (charVal η u) * PowerSeries.X) *
            (PowerSeries.C (charVal η (∑ g ∈ T, g)) * PowerSeries.X ^ T.card) := by
      refine Eq.symm (Finset.sum_bij (fun T _ ↦ insert u T) (fun T hT ↦ ?_)
        (fun T₁ hT₁ T₂ hT₂ hEq ↦ ?_) (fun B hB ↦ ?_) (fun T hT ↦ ?_))
      · rw [Finset.mem_filter, Finset.mem_powerset]
        exact ⟨Finset.subset_univ _, Finset.mem_insert_self u T⟩
      · have hu1 : u ∉ T₁ := fun h ↦
          (Finset.mem_erase.mp (Finset.mem_powerset.mp hT₁ h)).1 rfl
        have hu2 : u ∉ T₂ := fun h ↦
          (Finset.mem_erase.mp (Finset.mem_powerset.mp hT₂ h)).1 rfl
        have hEr := congrArg (fun s ↦ Finset.erase s u) hEq
        simpa [Finset.erase_insert hu1, Finset.erase_insert hu2] using hEr
      · obtain ⟨_, huB⟩ := Finset.mem_filter.mp hB
        refine ⟨B.erase u, Finset.mem_powerset.mpr ?_, Finset.insert_erase huB⟩
        intro z hz
        exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hz).1, Finset.mem_univ _⟩
      · have huT : u ∉ T := fun h ↦
          (Finset.mem_erase.mp (Finset.mem_powerset.mp hT h)).1 rfl
        rw [Finset.sum_insert huT, Finset.card_insert_of_notMem huT, charVal_add, map_mul,
          pow_succ]
        ring
    rw [hbij, ← Finset.mul_sum, ← prod_one_add_charVal_ps]
    have hsplit : (1 + PowerSeries.C (charVal η u) * PowerSeries.X) *
        ∏ g ∈ Finset.univ.erase u, (1 + PowerSeries.C (charVal η g) * PowerSeries.X) = S :=
      Finset.mul_prod_erase Finset.univ
        (fun g ↦ 1 + PowerSeries.C (charVal η g) * PowerSeries.X) (Finset.mem_univ u)
    have hinv : ∏ g ∈ Finset.univ.erase u, (1 + PowerSeries.C (charVal η g) * PowerSeries.X) =
        S * (1 + PowerSeries.C (charVal η u) * PowerSeries.X)⁻¹ := by
      rw [PowerSeries.eq_mul_inv_iff_mul_eq (by simp [constantCoeff_one_add_C_mul_X]), mul_comm]
      exact hsplit
    rw [hinv]
    dsimp only [r]
    rw [rgSeries]
    ring
  have hoff_val : ∀ p ∈ (Finset.univ : Finset G).offDiag,
      (∑ B ∈ Finset.univ.powerset.filter (fun B : Finset G ↦ p.1 ∈ B ∧ p.2 ∈ B),
        PowerSeries.C (charVal η (∑ g ∈ B, g)) * PowerSeries.X ^ B.card) =
        S * (r p.1 * r p.2) := by
    intro p hp
    have hne : p.1 ≠ p.2 := (Finset.mem_offDiag.mp hp).2.2
    have hbij :
        ∑ B ∈ Finset.univ.powerset.filter (fun B : Finset G ↦ p.1 ∈ B ∧ p.2 ∈ B),
          PowerSeries.C (charVal η (∑ g ∈ B, g)) * PowerSeries.X ^ B.card =
        ∑ T ∈ ((Finset.univ.erase p.1).erase p.2).powerset,
          ((PowerSeries.C (charVal η p.1) * PowerSeries.X) *
            (PowerSeries.C (charVal η p.2) * PowerSeries.X)) *
            (PowerSeries.C (charVal η (∑ g ∈ T, g)) * PowerSeries.X ^ T.card) := by
      refine Eq.symm (Finset.sum_bij (fun T _ ↦ insert p.1 (insert p.2 T)) (fun T _ ↦ ?_)
        (fun T₁ hT₁ T₂ hT₂ hEq ↦ ?_) (fun B hB ↦ ?_) (fun T hT ↦ ?_))
      · rw [Finset.mem_filter, Finset.mem_powerset]
        exact ⟨Finset.subset_univ _, Finset.mem_insert_self _ _,
          Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩
      · have hnot : ∀ T ∈ ((Finset.univ.erase p.1).erase p.2).powerset,
            p.1 ∉ T ∧ p.2 ∉ T := fun T hT ↦ by
          have hsub := Finset.mem_powerset.mp hT
          exact ⟨fun h ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp (hsub h)).2).1 rfl,
            fun h ↦ (Finset.mem_erase.mp (hsub h)).1 rfl⟩
        have h1 := hnot T₁ hT₁
        have h2 := hnot T₂ hT₂
        have hp1_1 : p.1 ∉ insert p.2 T₁ := by simp [hne, h1.1]
        have hp1_2 : p.1 ∉ insert p.2 T₂ := by simp [hne, h2.1]
        have hEr1 := congrArg (fun s ↦ Finset.erase s p.1) hEq
        simp only [Finset.erase_insert hp1_1, Finset.erase_insert hp1_2] at hEr1
        have hEr2 := congrArg (fun s ↦ Finset.erase s p.2) hEr1
        simpa [Finset.erase_insert h1.2, Finset.erase_insert h2.2] using hEr2
      · obtain ⟨_, hp1B, hp2B⟩ := Finset.mem_filter.mp hB
        refine ⟨(B.erase p.1).erase p.2, Finset.mem_powerset.mpr ?_, ?_⟩
        · intro z hz
          obtain ⟨hz2, hz1⟩ := Finset.mem_erase.mp hz
          exact Finset.mem_erase.mpr ⟨hz2, Finset.mem_erase.mpr
            ⟨(Finset.mem_erase.mp hz1).1, Finset.mem_univ _⟩⟩
        · have hp2' : p.2 ∈ B.erase p.1 := Finset.mem_erase.mpr ⟨hne.symm, hp2B⟩
          rw [Finset.insert_erase hp2', Finset.insert_erase hp1B]
      · have hsub := Finset.mem_powerset.mp hT
        have hp1T : p.1 ∉ T := fun h ↦
          (Finset.mem_erase.mp (Finset.mem_erase.mp (hsub h)).2).1 rfl
        have hp2T : p.2 ∉ T := fun h ↦ (Finset.mem_erase.mp (hsub h)).1 rfl
        have hp1_ins : p.1 ∉ insert p.2 T := by simp [hne, hp1T]
        rw [Finset.sum_insert hp1_ins, Finset.sum_insert hp2T,
          Finset.card_insert_of_notMem hp1_ins, Finset.card_insert_of_notMem hp2T,
          charVal_add, charVal_add, map_mul, map_mul, pow_succ, pow_succ]
        ring
    rw [hbij, ← Finset.mul_sum, ← prod_one_add_charVal_ps]
    have hsplit1 := Finset.mul_prod_erase Finset.univ
      (fun g ↦ 1 + PowerSeries.C (charVal η g) * PowerSeries.X) (Finset.mem_univ p.1)
    have hsplit2 := Finset.mul_prod_erase (Finset.univ.erase p.1)
      (fun g ↦ 1 + PowerSeries.C (charVal η g) * PowerSeries.X)
      (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ p.2⟩)
    have hsplit : (1 + PowerSeries.C (charVal η p.1) * PowerSeries.X) *
        (1 + PowerSeries.C (charVal η p.2) * PowerSeries.X) *
        ∏ g ∈ (Finset.univ.erase p.1).erase p.2,
          (1 + PowerSeries.C (charVal η g) * PowerSeries.X) = S := by
      rw [mul_assoc, hsplit2, hsplit1]
    have hinv : ∏ g ∈ (Finset.univ.erase p.1).erase p.2,
          (1 + PowerSeries.C (charVal η g) * PowerSeries.X) =
        S * (1 + PowerSeries.C (charVal η p.1) * PowerSeries.X)⁻¹ *
          (1 + PowerSeries.C (charVal η p.2) * PowerSeries.X)⁻¹ := by
      rw [PowerSeries.eq_mul_inv_iff_mul_eq (by simp [constantCoeff_one_add_C_mul_X]),
        PowerSeries.eq_mul_inv_iff_mul_eq (by simp [constantCoeff_one_add_C_mul_X])]
      calc (∏ g ∈ (Finset.univ.erase p.1).erase p.2,
              (1 + PowerSeries.C (charVal η g) * PowerSeries.X)) *
            (1 + PowerSeries.C (charVal η p.2) * PowerSeries.X) *
            (1 + PowerSeries.C (charVal η p.1) * PowerSeries.X)
          = (1 + PowerSeries.C (charVal η p.1) * PowerSeries.X) *
              (1 + PowerSeries.C (charVal η p.2) * PowerSeries.X) *
              ∏ g ∈ (Finset.univ.erase p.1).erase p.2,
                (1 + PowerSeries.C (charVal η g) * PowerSeries.X) := by ring
        _ = S := hsplit
    rw [hinv]
    dsimp only [r]
    rw [rgSeries, rgSeries]
    ring
  have hB_exp : ∀ B : Finset G,
      PowerSeries.C
        ((∑ u ∈ B, charVal χ u) * (∑ v ∈ B, charVal χ (-v)) * charVal η (∑ g ∈ B, g)) *
        PowerSeries.X ^ B.card =
      (∑ u ∈ B, PowerSeries.C (charVal η (∑ g ∈ B, g)) * PowerSeries.X ^ B.card) +
        ∑ p ∈ B.offDiag,
          PowerSeries.C (charVal χ p.1 * charVal χ (-p.2)) *
            (PowerSeries.C (charVal η (∑ g ∈ B, g)) * PowerSeries.X ^ B.card) := by
    intro B
    rw [sum_mul_sum_eq_diag_add_offDiag B (charVal χ) (fun v ↦ charVal χ (-v)), add_mul,
      Finset.sum_mul, Finset.sum_mul, map_add, map_sum, map_sum, add_mul, Finset.sum_mul,
      Finset.sum_mul]
    congr 1
    · refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [← charVal_add, add_neg_cancel, charVal_zero, one_mul]
    · refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [map_mul, mul_assoc]
  rw [Finset.sum_congr rfl (fun B _ ↦ hB_exp B), Finset.sum_add_distrib]
  have hdiag_swap :
      (∑ B ∈ (Finset.univ : Finset G).powerset,
        ∑ u ∈ B, PowerSeries.C (charVal η (∑ g ∈ B, g)) * PowerSeries.X ^ B.card) =
      ∑ u : G, S * r u := by
    have h1 : ∀ B : Finset G,
        (∑ u ∈ B, PowerSeries.C (charVal η (∑ g ∈ B, g)) * PowerSeries.X ^ B.card) =
        ∑ u : G, if u ∈ B then
          PowerSeries.C (charVal η (∑ g ∈ B, g)) * PowerSeries.X ^ B.card else 0 := fun B ↦ by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← Finset.sum_filter]
    exact hdiag_val u
  have hoff_swap :
      (∑ B ∈ (Finset.univ : Finset G).powerset,
        ∑ p ∈ B.offDiag, PowerSeries.C (charVal χ p.1 * charVal χ (-p.2)) *
          (PowerSeries.C (charVal η (∑ g ∈ B, g)) * PowerSeries.X ^ B.card)) =
      ∑ p ∈ (Finset.univ : Finset G).offDiag,
        PowerSeries.C (charVal χ p.1 * charVal χ (-p.2)) * (S * (r p.1 * r p.2)) := by
    have h1 : ∀ B : Finset G,
        (∑ p ∈ B.offDiag, PowerSeries.C (charVal χ p.1 * charVal χ (-p.2)) *
          (PowerSeries.C (charVal η (∑ g ∈ B, g)) * PowerSeries.X ^ B.card)) =
        ∑ p ∈ (Finset.univ : Finset G).offDiag,
          if p.1 ∈ B ∧ p.2 ∈ B then
            PowerSeries.C (charVal χ p.1 * charVal χ (-p.2)) *
              (PowerSeries.C (charVal η (∑ g ∈ B, g)) * PowerSeries.X ^ B.card)
          else 0 := fun B ↦ by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
      ext p
      simp only [Finset.mem_filter, Finset.mem_offDiag, Finset.mem_univ, true_and]
      exact ⟨fun ⟨h1, h2, hne⟩ ↦ ⟨hne, h1, h2⟩, fun ⟨hne, h1, h2⟩ ↦ ⟨h1, h2, hne⟩⟩
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [← Finset.sum_filter, ← Finset.mul_sum, hoff_val p hp]
  have hcomplete :
      ∑ p ∈ (Finset.univ : Finset G).offDiag,
        PowerSeries.C (charVal χ p.1 * charVal χ (-p.2)) * (S * (r p.1 * r p.2)) =
      S * ((∑ g : G, PowerSeries.C (charVal χ g) * r g) *
          (∑ g : G, PowerSeries.C (charVal χ (-g)) * r g) -
        ∑ g : G, r g ^ 2) := by
    have hexp := sum_mul_sum_eq_diag_add_offDiag (Finset.univ : Finset G)
      (fun g ↦ PowerSeries.C (charVal χ g) * r g)
      (fun g ↦ PowerSeries.C (charVal χ (-g)) * r g)
    have hdiag_c :
        (∑ u : G, (PowerSeries.C (charVal χ u) * r u) * (PowerSeries.C (charVal χ (-u)) * r u)) =
        ∑ g : G, r g ^ 2 := by
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      calc (PowerSeries.C (charVal χ u) * r u) * (PowerSeries.C (charVal χ (-u)) * r u)
          = PowerSeries.C (charVal χ u * charVal χ (-u)) * r u ^ 2 := by
              rw [map_mul]; ring
        _ = r u ^ 2 := by rw [← charVal_add, add_neg_cancel, charVal_zero, map_one, one_mul]
    rw [hdiag_c] at hexp
    have hoff_c :
        (∑ p ∈ (Finset.univ : Finset G).offDiag,
          PowerSeries.C (charVal χ p.1 * charVal χ (-p.2)) * (S * (r p.1 * r p.2))) =
        S * ∑ p ∈ (Finset.univ : Finset G).offDiag,
          (PowerSeries.C (charVal χ p.1) * r p.1) * (PowerSeries.C (charVal χ (-p.2)) * r p.2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [map_mul]
      ring
    rw [hoff_c, eq_sub_of_add_eq' hexp.symm]
  rw [hdiag_swap, hoff_swap, hcomplete, ← Finset.mul_sum, ← mul_add]
  congr 1
  rw [Finset.sum_sub_distrib]
  ring

private lemma coeff_P1 {G : Type*} [AddCommGroup G] [Fintype G]
    (χ η : CharGroup G) (m : ℕ) :
    PowerSeries.coeff m (∑ g : G, PowerSeries.C (charVal χ g) * rgSeries (charVal η g)) =
      by classical exact if m = 0 then 0
        else if η ^ m = χ⁻¹ then (Fintype.card G : ℂ) * (-1 : ℂ) ^ (m - 1) else 0 := by
  classical
  cases m with
  | zero =>
    simp [map_sum, PowerSeries.coeff_C_mul, coeff_rgSeries_zero]
  | succ m =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, map_sum,
      PowerSeries.coeff_C_mul, coeff_rgSeries_succ]
    have hrew : (∑ g : G, charVal χ g * ((-1 : ℂ) ^ m * charVal η g ^ (m + 1))) =
        (-1 : ℂ) ^ m * ∑ g : G, charVal (χ * η ^ (m + 1)) g := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun g _ ↦ ?_
      rw [mul_charVal, pow_charVal]
      ring
    rw [hrew, sum_charVal_group, mul_eq_one_iff_eq_inv']
    split_ifs <;> simp [mul_comm]

private lemma P1_eq_zero_of_not_mem_zpowers {G : Type*} [AddCommGroup G] [Fintype G]
    {χ η : CharGroup G} (hmem : χ ∉ Subgroup.zpowers η) :
    (∑ g : G, PowerSeries.C (charVal χ g) * rgSeries (charVal η g)) = 0 := by
  classical
  ext m
  rw [coeff_P1, map_zero]
  by_cases hm0 : m = 0
  · simp [hm0]
  · rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff]
    intro hpow
    exfalso
    apply hmem
    refine ⟨-(m : ℤ), ?_⟩
    dsimp only
    rw [zpow_neg, zpow_natCast, hpow, inv_inv]

private lemma mul_P1_of_mem_zpowers {G : Type*} [AddCommGroup G] [Fintype G]
    {χ η : CharGroup G} (hχ : χ ≠ 1) {a : ℕ} (ha1 : 1 ≤ a) (had : a < orderOf η)
    (hηa : η ^ a = χ⁻¹) :
    (1 - PowerSeries.C ((-1 : ℂ) ^ orderOf η) * PowerSeries.X ^ orderOf η) *
        (∑ g : G, PowerSeries.C (charVal χ g) * rgSeries (charVal η g)) =
      PowerSeries.C ((Fintype.card G : ℂ) * (-1 : ℂ) ^ (a - 1)) * PowerSeries.X ^ a := by
  classical
  set d : ℕ := orderOf η
  set P : PowerSeries ℂ := ∑ g : G, PowerSeries.C (charVal χ g) * rgSeries (charVal η g)
  have hd2 : 2 ≤ d := by omega
  ext m
  rw [sub_mul, one_mul, map_sub, mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
  rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
  by_cases hm_lt : m < d
  · rw [ite_eq_right_iff.mpr (by omega), mul_zero, sub_zero, coeff_P1]
    by_cases hm0 : m = 0
    · subst hm0
      simp [show 0 ≠ a by omega]
    · have hpow_iff : η ^ m = χ⁻¹ ↔ m = a := by
        rw [← hηa, pow_eq_pow_iff_modEq, Nat.ModEq, Nat.mod_eq_of_lt hm_lt,
          Nat.mod_eq_of_lt had]
      simp only [hm0, ↓reduceIte, hpow_iff]
      split_ifs with hma
      · subst hma; simp
      · simp
  · push Not at hm_lt
    have hma_ne : m ≠ a := by omega
    rw [ite_eq_left_iff.mpr (by omega), ite_eq_right_iff.mpr (fun h ↦ absurd h hma_ne), mul_zero]
    by_cases hmd : m = d
    · subst hmd
      have hnot : η ^ d ≠ χ⁻¹ := by
        rw [pow_orderOf_eq_one]
        exact Ne.symm (inv_ne_one.mpr hχ)
      rw [Nat.sub_self, coeff_P1, coeff_P1]
      simp [show d ≠ 0 by omega, hnot]
    · have hmd_pos : 0 < m - d := by omega
      have hm_pos : 0 < m := by omega
      rw [coeff_P1, coeff_P1]
      simp only [hm_pos.ne', hmd_pos.ne', ↓reduceIte]
      have hpow_iff : η ^ m = χ⁻¹ ↔ η ^ (m - d) = χ⁻¹ := by
        have hstep : η ^ m = η ^ (m - d) := by
          calc η ^ m = η ^ (d + (m - d)) := by rw [Nat.add_sub_cancel' hm_lt]
            _ = η ^ d * η ^ (m - d) := pow_add _ _ _
            _ = η ^ (m - d) := by rw [pow_orderOf_eq_one, one_mul]
        rw [hstep]
      rw [hpow_iff]
      split_ifs with hpow
      · have hexp : d + (m - d - 1) = m - 1 := by omega
        calc (Fintype.card G : ℂ) * (-1 : ℂ) ^ (m - 1) -
              (-1 : ℂ) ^ d * ((Fintype.card G : ℂ) * (-1 : ℂ) ^ (m - d - 1))
            = (Fintype.card G : ℂ) * ((-1 : ℂ) ^ (m - 1) -
                (-1 : ℂ) ^ (d + (m - d - 1))) := by rw [pow_add]; ring
          _ = 0 := by rw [hexp, sub_self, mul_zero]
      · simp

private lemma coeff_energyDependentTerm {G : Type*} [AddCommGroup G] [Fintype G]
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ Fintype.card G - 1) (χ η : CharGroup G) (hχ : χ ≠ 1) :
    (Fintype.card G : ℂ)⁻¹ * PowerSeries.coeff k
      ((∏ g : G, (1 + PowerSeries.C (charVal η g) * PowerSeries.X)) *
        ((∑ g : G, PowerSeries.C (charVal χ g) * rgSeries (charVal η g)) *
          (∑ g : G, PowerSeries.C (charVal χ (-g)) * rgSeries (charVal η g)))) =
      if χ ∈ Subgroup.zpowers η then designCoeffA (Fintype.card G) k (orderOf η) else 0 := by
  set n : ℕ := Fintype.card G
  set d : ℕ := orderOf η
  set P1 : PowerSeries ℂ := ∑ g : G, PowerSeries.C (charVal χ g) * rgSeries (charVal η g)
  set P2 : PowerSeries ℂ := ∑ g : G, PowerSeries.C (charVal χ (-g)) * rgSeries (charVal η g)
  have hP2_eq : P2 = ∑ g : G, PowerSeries.C (charVal χ⁻¹ g) * rgSeries (charVal η g) := by
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [charVal_neg, inv_charVal]
  split_ifs with hmem
  · have hη_ne : η ≠ 1 := by
      intro h1
      apply hχ
      rw [h1, Subgroup.zpowers_one_eq_bot, Subgroup.mem_bot] at hmem
      exact hmem
    have hd2 : 2 ≤ d := by
      have hpos := orderOf_pos η
      have hne1 : d ≠ 1 := mt orderOf_eq_one_iff.mp hη_ne
      omega
    have hd_dvd_n : d ∣ n := by
      dsimp only [n, d]
      rw [← card_charGroup]
      exact orderOf_dvd_card
    have hn_pos : 0 < n := by omega
    have hnd_pos : 1 ≤ n / d := Nat.div_pos (Nat.le_of_dvd hn_pos hd_dvd_n) (by omega)
    obtain ⟨z, hz⟩ := Subgroup.mem_zpowers_iff.mp (Subgroup.inv_mem _ hmem)
    have hzm : η ^ (z % (d : ℤ)) = χ⁻¹ := by
      have hdiv := Int.mul_ediv_add_emod z (d : ℤ)
      have hz_eq : η ^ ((d : ℤ) * (z / (d : ℤ)) + z % (d : ℤ)) = χ⁻¹ := by rwa [hdiv]
      rw [zpow_add, zpow_mul, zpow_natCast, pow_orderOf_eq_one, one_zpow, one_mul] at hz_eq
      exact hz_eq
    have hmod_nn : 0 ≤ z % (d : ℤ) := Int.emod_nonneg z (Nat.cast_ne_zero.mpr (by omega))
    have hmod_lt : z % (d : ℤ) < (d : ℤ) := Int.emod_lt_of_pos z (by positivity)
    set a : ℕ := (z % (d : ℤ)).toNat
    have ha_cast : (a : ℤ) = z % (d : ℤ) := Int.toNat_of_nonneg hmod_nn
    have had : a < d := by omega
    have hηa : η ^ a = χ⁻¹ := by
      rw [← zpow_natCast, ha_cast]
      exact hzm
    have ha1 : 1 ≤ a := by
      by_contra h0
      have ha0 : a = 0 := by omega
      rw [ha0, pow_zero] at hηa
      exact hχ (inv_eq_one.mp hηa.symm)
    have hη_da : η ^ (d - a) = χ := by
      have hmul : η ^ a * η ^ (d - a) = 1 := by
        rw [← pow_add, Nat.add_sub_cancel' had.le, pow_orderOf_eq_one]
      rw [hηa] at hmul
      exact (mul_eq_one_iff_inv_eq.mp hmul).symm.trans (inv_inv χ)
    set U : PowerSeries ℂ := 1 - PowerSeries.C ((-1 : ℂ) ^ d) * PowerSeries.X ^ d
    have hU1 : U * P1 = PowerSeries.C ((n : ℂ) * (-1 : ℂ) ^ (a - 1)) * PowerSeries.X ^ a :=
      mul_P1_of_mem_zpowers hχ ha1 had hηa
    have hU2 : U * P2 =
        PowerSeries.C ((n : ℂ) * (-1 : ℂ) ^ (d - a - 1)) * PowerSeries.X ^ (d - a) := by
      rw [hP2_eq]
      exact mul_P1_of_mem_zpowers (inv_ne_one.mpr hχ) (by omega) (by omega)
        (by simpa using hη_da)
    have hU2_prod : U ^ 2 * (P1 * P2) =
        PowerSeries.C ((n : ℂ) ^ 2 * (-1 : ℂ) ^ (d - 2)) * PowerSeries.X ^ d := by
      calc U ^ 2 * (P1 * P2) = (U * P1) * (U * P2) := by ring
        _ = (PowerSeries.C ((n : ℂ) * (-1 : ℂ) ^ (a - 1)) * PowerSeries.X ^ a) *
              (PowerSeries.C ((n : ℂ) * (-1 : ℂ) ^ (d - a - 1)) * PowerSeries.X ^ (d - a)) := by
              rw [hU1, hU2]
        _ = (PowerSeries.C ((n : ℂ) * (-1 : ℂ) ^ (a - 1)) *
              PowerSeries.C ((n : ℂ) * (-1 : ℂ) ^ (d - a - 1))) *
              (PowerSeries.X ^ a * PowerSeries.X ^ (d - a)) := by ring
        _ = PowerSeries.C ((n : ℂ) ^ 2 * (-1 : ℂ) ^ ((a - 1) + (d - a - 1))) *
              PowerSeries.X ^ (a + (d - a)) := by
              rw [← map_mul, ← pow_add]
              congr 2
              rw [pow_add]; ring
        _ = PowerSeries.C ((n : ℂ) ^ 2 * (-1 : ℂ) ^ (d - 2)) * PowerSeries.X ^ d := by
              rw [Nat.add_sub_cancel' had.le, show a - 1 + (d - a - 1) = d - 2 by omega]
    have hS : ∏ g : G, (1 + PowerSeries.C (charVal η g) * PowerSeries.X) = U ^ (n / d) :=
      prod_univ_one_add_charVal_ps η
    rw [hS]
    by_cases hnd1 : n / d = 1
    · have hd_eq_n : d = n := by
        calc d = d * 1 := (mul_one d).symm
          _ = d * (n / d) := by rw [hnd1]
          _ = n := Nat.mul_div_cancel' hd_dvd_n
      have hk_lt_d : k < d := by omega
      have hd_not_dvd : ¬ d ∣ k := Nat.not_dvd_of_pos_of_lt hk1 hk_lt_d
      rw [designCoeffA_eq_zero_of_not_dvd hd_not_dvd]
      have hU_const : PowerSeries.constantCoeff U ≠ 0 := by
        simp [U, show d ≠ 0 by omega]
      have hU_prod : U * (P1 * P2) =
          PowerSeries.X ^ d * (PowerSeries.C ((n : ℂ) ^ 2 * (-1 : ℂ) ^ (d - 2)) * U⁻¹) := by
        calc U * (P1 * P2) = (U * U⁻¹) * (U * (P1 * P2)) := by
              rw [PowerSeries.mul_inv_cancel U hU_const, one_mul]
          _ = U⁻¹ * (U ^ 2 * (P1 * P2)) := by ring
          _ = PowerSeries.X ^ d *
                (PowerSeries.C ((n : ℂ) ^ 2 * (-1 : ℂ) ^ (d - 2)) * U⁻¹) := by
                rw [hU2_prod]; ring
      rw [hnd1, pow_one, hU_prod, PowerSeries.coeff_X_pow_mul',
        ite_eq_right_iff.mpr (by omega), mul_zero]
    · have hnd2 : 2 ≤ n / d := by omega
      set m : ℕ := n / d - 2
      have hU_pow : U ^ (n / d) * (P1 * P2) =
          PowerSeries.C ((n : ℂ) ^ 2 * (-1 : ℂ) ^ (d - 2)) * PowerSeries.X ^ d * U ^ m := by
        have hm_eq : n / d = m + 2 := (Nat.sub_add_cancel hnd2).symm
        calc U ^ (n / d) * (P1 * P2) = U ^ m * (U ^ 2 * (P1 * P2)) := by
              rw [hm_eq, pow_add]; ring
          _ = PowerSeries.C ((n : ℂ) ^ 2 * (-1 : ℂ) ^ (d - 2)) * PowerSeries.X ^ d * U ^ m := by
              rw [hU2_prod]; ring
      have hU_expand : U ^ m = ∑ j ∈ Finset.range (m + 1),
          PowerSeries.C (((m.choose j : ℕ) : ℂ) * (-1 : ℂ) ^ ((d + 1) * j)) *
            PowerSeries.X ^ (d * j) := by
        rw [show U = -(PowerSeries.C ((-1 : ℂ) ^ d) * PowerSeries.X ^ d) + 1 from
          sub_eq_neg_add _ _, add_pow]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hneg_term : (-(PowerSeries.C ((-1 : ℂ) ^ d) * PowerSeries.X ^ d)) ^ j =
            PowerSeries.C ((-1 : ℂ) ^ ((d + 1) * j)) * PowerSeries.X ^ (d * j) := by
          calc (-(PowerSeries.C ((-1 : ℂ) ^ d) * PowerSeries.X ^ d)) ^ j
              = (-1 : PowerSeries ℂ) ^ j *
                  (PowerSeries.C ((-1 : ℂ) ^ d) ^ j * (PowerSeries.X ^ d) ^ j) := by
                rw [neg_eq_neg_one_mul, mul_pow, mul_pow]
            _ = PowerSeries.C ((-1 : ℂ) ^ ((d + 1) * j)) * PowerSeries.X ^ (d * j) := by
                rw [← map_one PowerSeries.C, ← map_neg, ← map_pow, ← map_pow, ← pow_mul,
                  ← mul_assoc, ← map_mul, ← pow_add, show j + d * j = (d + 1) * j by ring]
                congr 1
                exact (pow_mul _ _ _).symm
        rw [one_pow, mul_one, hneg_term, ← map_natCast PowerSeries.C, mul_right_comm, ← map_mul,
          mul_comm ((-1 : ℂ) ^ ((d + 1) * j))]
      rw [hU_pow, mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
      by_cases hkd_lt : k < d
      · have hd_not_dvd : ¬ d ∣ k := Nat.not_dvd_of_pos_of_lt hk1 hkd_lt
        rw [ite_eq_right_iff.mpr (by omega), mul_zero, mul_zero,
          designCoeffA_eq_zero_of_not_dvd hd_not_dvd]
      · push Not at hkd_lt
        rw [ite_eq_left_iff.mpr (by omega), hU_expand, map_sum]
        have hterm : ∀ j ∈ Finset.range (m + 1),
            PowerSeries.coeff (k - d)
              (PowerSeries.C (((m.choose j : ℕ) : ℂ) * (-1 : ℂ) ^ ((d + 1) * j)) *
                PowerSeries.X ^ (d * j)) =
            if d * j = k - d then ((m.choose j : ℕ) : ℂ) * (-1 : ℂ) ^ ((d + 1) * j) else 0 := by
          intro j _
          rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
          split_ifs with hdj hdj' hdj'
          · exact mul_one _
          · exact absurd hdj.symm hdj'
          · exact absurd hdj'.symm hdj
          · exact mul_zero _
        rw [Finset.sum_congr rfl hterm]
        by_cases hdvd : d ∣ k
        · rw [designCoeffA_of_dvd hdvd]
          set q : ℕ := k / d
          have hq_pos : 1 ≤ q := Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) (by omega)
          have hk_eq : k = d * q := (Nat.mul_div_cancel' hdvd).symm
          have hkd_eq : k - d = d * (q - 1) := by
            rw [hk_eq, Nat.mul_sub_left_distrib, mul_one]
          have hq_lt_nd : q < n / d := by
            by_contra! hle
            have hnk : n ≤ k := by
              calc n = d * (n / d) := (Nat.mul_div_cancel' hd_dvd_n).symm
                _ ≤ d * q := Nat.mul_le_mul_left d hle
                _ = k := hk_eq.symm
            omega
          have hmem_range : q - 1 ∈ Finset.range (m + 1) := by
            rw [Finset.mem_range]
            omega
          have hsum_single :
              (∑ j ∈ Finset.range (m + 1),
                if d * j = k - d then ((m.choose j : ℕ) : ℂ) * (-1 : ℂ) ^ ((d + 1) * j)
                else 0) =
              ((m.choose (q - 1) : ℕ) : ℂ) * (-1 : ℂ) ^ ((d + 1) * (q - 1)) := by
            rw [Finset.sum_eq_single (q - 1)]
            · exact ite_eq_left_iff.mpr fun h ↦ absurd hkd_eq.symm h
            · intro j _ hj_ne
              have hne_mul : d * j ≠ k - d := by
                rw [hkd_eq]
                exact fun h ↦ hj_ne (Nat.eq_of_mul_eq_mul_left (by omega) h)
              exact ite_eq_right_iff.mpr fun h ↦ absurd h hne_mul
            · intro hnot; exact absurd hmem_range hnot
          rw [hsum_single]
          have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
          have hexp_eq : d - 2 + (d + 1) * (q - 1) = k + q - 3 := by
            have h1 : d * (q - 1) + d = k := by
              rw [← hkd_eq, Nat.sub_add_cancel hkd_lt]
            have h2 : (d + 1) * (q - 1) = d * (q - 1) + (q - 1) := by ring
            omega
          calc (n : ℂ)⁻¹ * ((n : ℂ) ^ 2 * (-1 : ℂ) ^ (d - 2) *
                (((m.choose (q - 1) : ℕ) : ℂ) * (-1 : ℂ) ^ ((d + 1) * (q - 1))))
              = ((n : ℂ)⁻¹ * (n : ℂ)) * ((n : ℂ) * (-1 : ℂ) ^ (d - 2 + (d + 1) * (q - 1)) *
                  ((m.choose (q - 1) : ℕ) : ℂ)) := by
                  rw [pow_add, pow_two]; ring
            _ = (n : ℂ) * (-1 : ℂ) ^ (k + q - 3) * ((m.choose (q - 1) : ℕ) : ℂ) := by
                  rw [inv_mul_cancel₀ hn_ne, one_mul, hexp_eq]
        · rw [designCoeffA_eq_zero_of_not_dvd hdvd]
          have hsum_zero :
              (∑ j ∈ Finset.range (m + 1),
                if d * j = k - d then ((m.choose j : ℕ) : ℂ) * (-1 : ℂ) ^ ((d + 1) * j)
                else 0) = 0 := by
            refine Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr fun hdj ↦ absurd ?_ hdvd
            refine ⟨j + 1, ?_⟩
            rw [mul_add, mul_one, hdj, Nat.sub_add_cancel hkd_lt]
          rw [hsum_zero, mul_zero, mul_zero]
  · dsimp only [P1]
    rw [P1_eq_zero_of_not_mem_zpowers hmem, zero_mul, mul_zero, map_zero, mul_zero]

/-- Expansion of the character energy `E_χ` into a `χ`-independent constant `β` plus a cyclic
poset sum `∑_{C ≥ ⟨χ⟩} A_{|C|} R_C(x)`. -/
theorem charEnergy_expansion {G : Type*} [AddCommGroup G] [Fintype G]
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ Fintype.card G - 1) (x : G) :
    ∃ β : ℂ, ∀ χ : CharGroup G, χ ≠ 1 →
      (charEnergy G k x χ : ℂ) =
        β + ∑ C ∈ cyclicSubgroupsContaining (Subgroup.zpowers χ),
          designCoeffA (Fintype.card G) k (Nat.card C) * ramanujanSum C x := by
  classical
  let β : ℂ :=
    (Fintype.card G : ℂ)⁻¹ * ∑ η : CharGroup G, charVal η (-x) *
      PowerSeries.coeff k
        ((∏ g : G, (1 + PowerSeries.C (charVal η g) * PowerSeries.X)) *
          ∑ g : G, (rgSeries (charVal η g) - rgSeries (charVal η g) ^ 2))
  refine ⟨β, fun χ hχ ↦ ?_⟩
  have hn_pos : 0 < Fintype.card G := by omega
  have hn_ne : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
  have hchar_energy : (charEnergy G k x χ : ℂ) =
      (Fintype.card G : ℂ)⁻¹ * ∑ η : CharGroup G, charVal η (-x) *
        ∑ B ∈ Finset.univ.powersetCard k,
          (∑ u ∈ B, charVal χ u) * (∑ v ∈ B, charVal χ (-v)) * charVal η (∑ g ∈ B, g) := by
    rw [charEnergy_eq_sum_mul_conj, subsetSumBlocks_def, Finset.sum_filter]
    have horth_ind : ∀ B ∈ Finset.univ.powersetCard k,
        (if ∑ g ∈ B, g = x then (∑ u ∈ B, charVal χ u) * (∑ v ∈ B, charVal χ (-v)) else 0) =
        (Fintype.card G : ℂ)⁻¹ * ∑ η : CharGroup G, charVal η (-x) *
          ((∑ u ∈ B, charVal χ u) * (∑ v ∈ B, charVal χ (-v)) * charVal η (∑ g ∈ B, g)) := by
      intro B _
      have hmul : ∀ η : CharGroup G,
          charVal η (-x) *
            ((∑ u ∈ B, charVal χ u) * (∑ v ∈ B, charVal χ (-v)) * charVal η (∑ g ∈ B, g)) =
          ((∑ u ∈ B, charVal χ u) * (∑ v ∈ B, charVal χ (-v))) *
            charVal η ((∑ g ∈ B, g) - x) := fun η ↦ by
        rw [sub_eq_add_neg, charVal_add]
        ring
      simp_rw [hmul, ← Finset.mul_sum, sum_charVal_sub_charGroup]
      split_ifs with hsum
      · rw [mul_comm _ (Fintype.card G : ℂ), ← mul_assoc, inv_mul_cancel₀ hn_ne, one_mul]
      · simp
    rw [Finset.sum_congr rfl horth_ind, ← Finset.mul_sum]
    congr 1
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
  have hcoeff_B : ∀ η : CharGroup G,
      (∑ B ∈ Finset.univ.powersetCard k,
        (∑ u ∈ B, charVal χ u) * (∑ v ∈ B, charVal χ (-v)) * charVal η (∑ g ∈ B, g)) =
      PowerSeries.coeff k
        ((∏ g : G, (1 + PowerSeries.C (charVal η g) * PowerSeries.X)) *
          ((∑ g : G, PowerSeries.C (charVal χ g) * rgSeries (charVal η g)) *
            (∑ g : G, PowerSeries.C (charVal χ (-g)) * rgSeries (charVal η g)) +
            ∑ g : G, (rgSeries (charVal η g) - rgSeries (charVal η g) ^ 2))) := by
    intro η
    rw [← energySeries_eq_prod_decomp χ η, map_sum, Finset.powersetCard_eq_filter,
      Finset.sum_filter]
    refine Finset.sum_congr rfl fun B _ ↦ ?_
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
    by_cases hcard : B.card = k
    · simp [hcard]
    · simp [hcard, Ne.symm hcard]
  have hsplit_sum : (charEnergy G k x χ : ℂ) = β +
      (Fintype.card G : ℂ)⁻¹ * ∑ η : CharGroup G, charVal η (-x) *
        PowerSeries.coeff k
          ((∏ g : G, (1 + PowerSeries.C (charVal η g) * PowerSeries.X)) *
            ((∑ g : G, PowerSeries.C (charVal χ g) * rgSeries (charVal η g)) *
              (∑ g : G, PowerSeries.C (charVal χ (-g)) * rgSeries (charVal η g)))) := by
    rw [hchar_energy]
    simp_rw [hcoeff_B, mul_add, map_add, mul_add, Finset.sum_add_distrib, mul_add]
    rw [add_comm]
  rw [hsplit_sum]
  congr 1
  have hterm :
      ((Fintype.card G : ℂ)⁻¹ * ∑ η : CharGroup G, charVal η (-x) *
        PowerSeries.coeff k
          ((∏ g : G, (1 + PowerSeries.C (charVal η g) * PowerSeries.X)) *
            ((∑ g : G, PowerSeries.C (charVal χ g) * rgSeries (charVal η g)) *
              (∑ g : G, PowerSeries.C (charVal χ (-g)) * rgSeries (charVal η g))))) =
      ∑ η ∈ Finset.univ.filter (fun η : CharGroup G ↦ χ ∈ Subgroup.zpowers η),
        designCoeffA (Fintype.card G) k (Nat.card (Subgroup.zpowers η)) * charVal η (-x) := by
    rw [Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun η _ ↦ ?_
    have hdep := coeff_energyDependentTerm hk1 hkn χ η hχ
    rw [mul_left_comm, hdep, Nat.card_zpowers]
    split_ifs
    · exact mul_comm _ _
    · rw [mul_zero]
  rw [hterm, sum_filter_zpowers_le_mul_charVal_eq_sum_cyclic χ
    (fun C ↦ designCoeffA (Fintype.card G) k (Nat.card C)) x]
  refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
  ext C
  simp only [mem_cyclicSubgroupsContaining_iff, Finset.mem_filter, Finset.mem_univ, true_and]

/-- If `(G, ℬ_k^x)` is a `2`-design with `2 ≤ k ≤ |G| - 1`, then the cyclic poset sum
`∑_{C ≥ D} A_{|C|} R_C(x)` is independent of the nontrivial cyclic subgroup `D ≤ CharGroup G`. -/
theorem globalEnergyConst_of_isBlockDesign_two {G : Type*} [AddCommGroup G] [Fintype G]
    {k l : ℕ} {x : G} (hk2 : 2 ≤ k) (hkn : k ≤ Fintype.card G - 1)
    (hB2 : IsBlockDesign 2 (Fintype.card G) k l (subsetSumBlocks G k x)) :
    ∃ κ : ℂ, GlobalEnergyConst G k x κ := by
  obtain ⟨r, hB1, _⟩ := hB2.isBlockDesign_one_of_two hk2 (by omega)
  obtain ⟨β, hβ⟩ := charEnergy_expansion (by omega) hkn x
  refine ⟨((((r : ℝ) - (l : ℝ)) * (Fintype.card G : ℝ) : ℝ) : ℂ) - β, fun D hD hcyc ↦ ?_⟩
  obtain ⟨χ, hχgen⟩ := D.isCyclic_iff_exists_zpowers_eq.mp hcyc
  have hχ : χ ≠ 1 := by
    intro h1
    apply hD
    rw [← hχgen, h1, Subgroup.zpowers_one_eq_bot]
  have hconst := congrArg (fun t : ℝ ↦ (t : ℂ))
    (charEnergy_eq_of_isBlockDesign_two hk2 (by omega) hB2 hB1 hχ)
  have hexp := hβ χ hχ
  rw [hχgen] at hexp
  rw [hexp] at hconst
  exact eq_sub_of_add_eq' hconst

end EnergyExpansion

/-! ### 4. Exponent Divisibility for $2$-Designs -/

section ExponentDivisibility

private lemma hasEnoughRootsOfUnity_complex (n : ℕ) (hn : n ≠ 0) :
    HasEnoughRootsOfUnity ℂ n where
  prim := ⟨Complex.exp (2 * Real.pi * Complex.I / n), Complex.isPrimitiveRoot_exp n hn⟩
  cyc := by
    have : NeZero n := ⟨hn⟩
    refine isCyclic_of_injective_ringHom
      ((Units.coeHom ℂ).comp (rootsOfUnity n ℂ).subtype)
      (fun a b h ↦ Subtype.ext (Units.ext h))

private lemma exists_charGroup_orderOf_eq_exponent (G : Type*) [AddCommGroup G] [Finite G] :
    ∃ η : CharGroup G, orderOf η = Monoid.exponent (Multiplicative G) := by
  have he_ne : Monoid.exponent (Multiplicative G) ≠ 0 := Monoid.exponent_ne_zero_of_finite
  have := hasEnoughRootsOfUnity_complex _ he_ne
  obtain ⟨e⟩ := CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity (Multiplicative G) ℂ
  have hexp_eq : Monoid.exponent (CharGroup G) = Monoid.exponent (Multiplicative G) :=
    Monoid.exponent_eq_of_mulEquiv e
  have : Finite (CharGroup G) := Finite.of_equiv _ e.toEquiv.symm
  obtain ⟨η, hη⟩ := Monoid.exists_orderOf_eq_exponent
    (Monoid.ExponentExists.of_finite : Monoid.ExponentExists (CharGroup G))
  exact ⟨η, hη.trans hexp_eq⟩

private lemma orderOf_pow_div {α : Type*} [Monoid α] {x : α} {e m : ℕ}
    (hx : orderOf x = e) (he : 0 < e) (hm : 0 < m) (hdvd : m ∣ e) :
    orderOf (x ^ (e / m)) = m := by
  have hdiv_dvd : e / m ∣ e := Nat.div_dvd_of_dvd hdvd
  have hdiv_ne : e / m ≠ 0 := (Nat.div_pos (Nat.le_of_dvd he hdvd) hm).ne'
  rw [orderOf_pow' x hdiv_ne, hx, Nat.gcd_eq_right hdiv_dvd, Nat.div_div_self hdvd he.ne']

/-- Necessary divisibility condition for subset-sum `2`-designs: if `(G, ℬ_k^x)` is a
`2`-design with `2 ≤ k ≤ |G| - 1`, then `exp(G) ∣ k`. -/
theorem exponent_dvd_of_isBlockDesign_two {G : Type*} [AddCommGroup G] [Fintype G]
    {k l : ℕ} {x : G} (hk2 : 2 ≤ k) (hkn : k ≤ Fintype.card G - 1)
    (hB2 : IsBlockDesign 2 (Fintype.card G) k l (subsetSumBlocks G k x)) :
    Monoid.exponent (Multiplicative G) ∣ k := by
  classical
  set e : ℕ := Monoid.exponent (Multiplicative G)
  have he_pos : 0 < e := Nat.pos_of_ne_zero Monoid.exponent_ne_zero_of_finite
  obtain ⟨r, hB1, _⟩ := hB2.isBlockDesign_one_of_two hk2 (by omega)
  have hgcd : 1 < Nat.gcd k e := one_lt_gcd_exponent_of_isBlockDesign_one hk2 hkn hB1
  obtain ⟨κ, hκ⟩ := globalEnergyConst_of_isBlockDesign_two hk2 hkn hB2
  obtain ⟨η, hη_ord⟩ := exists_charGroup_orderOf_eq_exponent G
  by_contra hndvd
  have hfact_lt : ∃ p : ℕ, k.factorization p < e.factorization p := by
    by_contra! hle
    exact hndvd ((Nat.factorization_le_iff_dvd he_pos.ne' (by omega)).mp hle)
  obtain ⟨p, hp_lt⟩ := hfact_lt
  have he_p_ne : e.factorization p ≠ 0 := by omega
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors (Finsupp.mem_support_iff.mpr he_p_ne)
  set h : ℕ := k.factorization p
  have hph_dvd_e : p ^ (h + 1) ∣ e :=
    (hp_prime.pow_dvd_iff_le_factorization he_pos.ne').mpr hp_lt
  have hph_not_dvd_k : ¬ p ^ (h + 1) ∣ k := by
    rw [hp_prime.pow_dvd_iff_le_factorization (by omega)]
    omega
  have hph_pos : 0 < p ^ (h + 1) := pow_pos hp_prime.pos (h + 1)
  let χ₀ : CharGroup G := η ^ (e / p ^ (h + 1))
  have hχ₀_ord : orderOf χ₀ = p ^ (h + 1) :=
    orderOf_pow_div hη_ord he_pos hph_pos hph_dvd_e
  let D₀ : Subgroup (CharGroup G) := Subgroup.zpowers χ₀
  have hD₀_card : Nat.card D₀ = p ^ (h + 1) := by rw [Nat.card_zpowers, hχ₀_ord]
  have hD₀_ne : D₀ ≠ ⊥ := by
    intro hbot
    rw [hbot, Subgroup.card_bot] at hD₀_card
    have hgt1 : 1 < p ^ (h + 1) := one_lt_pow₀ hp_prime.one_lt (Nat.succ_ne_zero h)
    omega
  have hD₀_sum : ∑ C ∈ cyclicSubgroupsContaining D₀,
      designCoeffA (Fintype.card G) k (Nat.card C) * ramanujanSum C x = 0 := by
    refine Finset.sum_eq_zero fun C hC ↦ ?_
    obtain ⟨_, hDC⟩ := mem_cyclicSubgroupsContaining_iff.mp hC
    have hdvd_C : Nat.card D₀ ∣ Nat.card C := by
      have : Finite C := Fintype.finite inferInstance
      exact Subgroup.card_dvd_of_le hDC
    have hph_dvd_C : p ^ (h + 1) ∣ Nat.card C := hD₀_card ▸ hdvd_C
    have hC_not_dvd : ¬ Nat.card C ∣ k := fun hCk ↦ hph_not_dvd_k (dvd_trans hph_dvd_C hCk)
    rw [designCoeffA_eq_zero_of_not_dvd hC_not_dvd, zero_mul]
  have hκ0 : κ = 0 := (hκ D₀ hD₀_ne (Subgroup.isCyclic_zpowers χ₀)).symm.trans hD₀_sum
  let P := {C : Subgroup (CharGroup G) // C ≠ ⊥ ∧ IsCyclic C}
  let _ : Fintype (Subgroup (CharGroup G)) := Fintype.ofFinite _
  let _ : Fintype P := Fintype.ofFinite P
  let w : P → ℂ := fun C ↦ designCoeffA (Fintype.card G) k (Nat.card C.1) * ramanujanSum C.1 x
  have hzeta0 : ∀ a : P, upperZetaTransform w a = 0 := by
    intro a
    rw [upperZetaTransform_eq, ← hκ0, ← hκ a.1 a.2.1 a.2.2]
    refine Finset.sum_bij (fun C _ ↦ C.1) (fun C hC ↦ ?_)
      (fun _ _ _ _ h ↦ Subtype.ext h) (fun C hC ↦ ?_) (fun _ _ ↦ rfl)
    · rw [Finset.mem_filter] at hC
      exact mem_cyclicSubgroupsContaining_iff.mpr ⟨C.2.2, hC.2⟩
    · obtain ⟨hcycC, haC⟩ := mem_cyclicSubgroupsContaining_iff.mp hC
      have hneC : C ≠ ⊥ := fun hbot ↦ a.2.1 (le_bot_iff.mp (hbot ▸ haC))
      exact ⟨⟨C, hneC, hcycC⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, haC⟩, rfl⟩
  let q : ℕ := (Nat.gcd k e).minFac
  have hq_prime : q.Prime := Nat.minFac_prime hgcd.ne'
  have hq_dvd_gcd : q ∣ Nat.gcd k e := Nat.minFac_dvd (Nat.gcd k e)
  have hq_dvd_k : q ∣ k := dvd_trans hq_dvd_gcd (Nat.gcd_dvd_left k e)
  have hq_dvd_e : q ∣ e := dvd_trans hq_dvd_gcd (Nat.gcd_dvd_right k e)
  have hq_dvd_n : q ∣ Fintype.card G := by
    rw [← Fintype.card_multiplicative]
    exact dvd_trans hq_dvd_e Group.exponent_dvd_card
  let χ₁ : CharGroup G := η ^ (e / q)
  have hχ₁_ord : orderOf χ₁ = q := orderOf_pow_div hη_ord he_pos hq_prime.pos hq_dvd_e
  let C₁ : Subgroup (CharGroup G) := Subgroup.zpowers χ₁
  have hC₁_card : Nat.card C₁ = q := by rw [Nat.card_zpowers, hχ₁_ord]
  have hC₁_ne : C₁ ≠ ⊥ := by
    intro hbot
    rw [hbot, Subgroup.card_bot] at hC₁_card
    exact hq_prime.ne_one hC₁_card.symm
  have hw0 : w ⟨C₁, hC₁_ne, Subgroup.isCyclic_zpowers χ₁⟩ = 0 :=
    eq_zero_of_upperZetaTransform_eq_zero hzeta0 ⟨C₁, hC₁_ne, Subgroup.isCyclic_zpowers χ₁⟩
  have hA_ne : designCoeffA (Fintype.card G) k (Nat.card C₁) ≠ 0 := by
    rw [hC₁_card]
    exact designCoeffA_ne_zero hq_prime.two_le hq_dvd_k hq_dvd_n hk2 hkn
  have hR_ne : ramanujanSum C₁ x ≠ 0 := ramanujanSum_ne_zero_of_prime_card hq_prime hC₁_card x
  exact mul_ne_zero hA_ne hR_ne hw0

/-- Additive-exponent version of `exponent_dvd_of_isBlockDesign_two`. -/
theorem addExponent_dvd_of_isBlockDesign_two {G : Type*} [AddCommGroup G] [Fintype G]
    {k l : ℕ} {x : G} (hk2 : 2 ≤ k) (hkn : k ≤ Fintype.card G - 1)
    (hB2 : IsBlockDesign 2 (Fintype.card G) k l (subsetSumBlocks G k x)) :
    AddMonoid.exponent G ∣ k :=
  exponent_dvd_of_isBlockDesign_two hk2 hkn hB2

end ExponentDivisibility

end Papers.arxiv_2607_24426
