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

public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Papers.arxiv_2607_24426.Preliminaries

/-!
# Ramanujan Sums over Cyclic Subgroups and Zeta Transforms on Finite Posets

This module formalizes Subsections 2.3 and 2.4 of Liu, Tang, Fan, and Zhou (`arXiv:2607.24426`),
under standard Lean axioms:

1. **Ramanujan sums over cyclic subgroups of `CharGroup G`**: the generator finset
   `cyclicGenerators C`, partition identities grouping character sums by cyclic subgroups
   `Subgroup.zpowers η`, the Ramanujan sum `ramanujanSum C x`, its evaluation on prime-order
   subgroups (showing nonvanishing), the totient and prime-power norm bounds, and multiplicativity
   over coprime-order joins `C₁ ⊔ C₂`.
2. **Zeta transforms on finite posets**: the upper zeta transform `upperZetaTransform w a`,
   vanishing inversion (`eq_zero_of_upperZetaTransform_eq_zero`), and the one-step zeta identity
   (`one_step_zeta_identity`).

## Main declarations

- `cyclicGenerators`, `card_cyclicGenerators`: the generators of a subgroup `C ≤ CharGroup G`
  and the count `|(cyclicGenerators C)| = Nat.totient (Nat.card C)` when `C` is cyclic.
- `sum_charGroup_eq_sum_cyclicGenerators`, `sum_filter_zpowers_le_eq_sum_cyclic`,
  `sum_filter_zpowers_le_mul_charVal_eq_sum_cyclic`: fiberwise partitions of character sums over
  cyclic subgroups of `CharGroup G`.
- `ramanujanSum`, `ramanujanSum_of_prime_card`, `ramanujanSum_ne_zero_of_prime_card`,
  `norm_ramanujanSum_le_totient`, `norm_ramanujanSum_le_prime_pow`,
  `isCyclic_sup_of_coprime`, `natCard_sup_of_coprime`, `ramanujanSum_sup_of_coprime`:
  Ramanujan sums over cyclic subgroups and their prime-order, norm-bound, and coprime-join
  properties.
- `upperZetaTransform`, `eq_zero_of_upperZetaTransform_eq_zero`, `one_step_zeta_identity`:
  upper zeta transform on a finite poset, zero inversion, and the one-step cover identity.

## Source correspondence

- `2-design_final.tex` (`arXiv:2607.24426`):
  - Subsection 2.3 (`\Gen(C)`, `R_C(x)`): `cyclicGenerators`, `card_cyclicGenerators`,
    `ramanujanSum`.
  - Remark `\label{rem:generator-sum-properties}` (i): `ramanujanSum_of_prime_card`,
    `ramanujanSum_ne_zero_of_prime_card`.
  - Remark `\label{rem:generator-sum-properties}` (ii): `norm_ramanujanSum_le_totient`,
    `norm_ramanujanSum_le_prime_pow`.
  - Remark `\label{rem:generator-sum-properties}` (iii): `isCyclic_sup_of_coprime`,
    `natCard_sup_of_coprime`, `ramanujanSum_sup_of_coprime`.
  - Subsection 2.4 (`F(a) = \sum_{b \ge a} w(b)`): `upperZetaTransform`.
  - Lemma `\label{lem:zeta-inversion}`: `eq_zero_of_upperZetaTransform_eq_zero`.
  - Lemma `\label{lem:one-step-zeta-identity}`: `one_step_zeta_identity`.
-/

@[expose] public section

namespace Papers.arxiv_2607_24426

/-! ### 1. Ramanujan Sums over Cyclic Subgroups -/

section RamanujanSums

private lemma orderOf_subgroup_mk {G : Type*} [Group G] {H : Subgroup G} {x : G} (hx : x ∈ H) :
    orderOf (⟨x, hx⟩ : H) = orderOf x :=
  (orderOf_injective H.subtype Subtype.coe_injective (⟨x, hx⟩ : H)).symm

section GeneratorsAndPartitions

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- The finset of characters `η : CharGroup G` generating `C : Subgroup (CharGroup G)`. -/
noncomputable def cyclicGenerators (C : Subgroup (CharGroup G)) : Finset (CharGroup G) :=
  by classical exact Finset.univ.filter (fun χ : CharGroup G ↦ Subgroup.zpowers χ = C)

/-- Definitional unfolding of `cyclicGenerators`. -/
lemma cyclicGenerators_def (C : Subgroup (CharGroup G)) :
    cyclicGenerators C =
      (by classical exact Finset.univ.filter (fun χ : CharGroup G ↦ Subgroup.zpowers χ = C)) :=
  rfl

/-- Membership characterization for `cyclicGenerators C`. -/
@[simp, grind =]
lemma mem_cyclicGenerators_iff {C : Subgroup (CharGroup G)} {η : CharGroup G} :
    η ∈ cyclicGenerators C ↔ Subgroup.zpowers η = C := by
  classical
  rw [cyclicGenerators_def, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and]

/-- Every element of `cyclicGenerators C` belongs to `C`. -/
lemma mem_of_mem_cyclicGenerators {C : Subgroup (CharGroup G)} {η : CharGroup G}
    (hη : η ∈ cyclicGenerators C) : η ∈ C := by
  rw [← mem_cyclicGenerators_iff.mp hη]
  exact Subgroup.mem_zpowers η

/-- A generator `η ∈ cyclicGenerators C` has order equal to `Nat.card C`. -/
lemma orderOf_eq_natCard_of_mem_cyclicGenerators {C : Subgroup (CharGroup G)} {η : CharGroup G}
    (hη : η ∈ cyclicGenerators C) : orderOf η = Nat.card C := by
  rw [← mem_cyclicGenerators_iff.mp hη, Nat.card_zpowers]

/-- A cyclic subgroup `C ≤ CharGroup G` has `Nat.totient (Nat.card C)` generators. -/
theorem card_cyclicGenerators {C : Subgroup (CharGroup G)} (hC : IsCyclic C) :
    (cyclicGenerators C).card = Nat.totient (Nat.card C) := by
  classical
  let _ : Fintype C := Fintype.ofFinite C
  have htot : (Finset.univ.filter (fun η : C ↦ orderOf η = Fintype.card C)).card =
      Nat.totient (Fintype.card C) :=
    IsCyclic.card_orderOf_eq_totient dvd_rfl
  rw [Nat.card_eq_fintype_card, ← htot]
  refine Finset.card_bij (fun η hη ↦ (⟨η, mem_of_mem_cyclicGenerators hη⟩ : C))
    (fun η hη ↦ ?_) (fun _ _ _ _ h ↦ Subtype.mk.inj h) (fun ⟨η, hηC⟩ hord ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [orderOf_subgroup_mk (mem_of_mem_cyclicGenerators hη),
      orderOf_eq_natCard_of_mem_cyclicGenerators hη, Nat.card_eq_fintype_card]
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hord
    refine ⟨η, mem_cyclicGenerators_iff.mpr ?_, rfl⟩
    refine Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hηC) ?_
    rw [Nat.card_zpowers, Nat.card_eq_fintype_card, ← hord, orderOf_subgroup_mk hηC]

/-- Grouping a character sum over `CharGroup G` by cyclic subgroups `Subgroup.zpowers η`. -/
theorem sum_charGroup_eq_sum_cyclicGenerators (f : CharGroup G → ℂ) :
    ∑ χ : CharGroup G, f χ =
      (by
        classical
        let _ : Fintype (Subgroup (CharGroup G)) := Fintype.ofFinite _
        exact ∑ C ∈ (Finset.univ : Finset (Subgroup (CharGroup G))).filter
            (fun C : Subgroup (CharGroup G) ↦ IsCyclic C),
          ∑ η ∈ cyclicGenerators C, f η) := by
  classical
  let _ : Fintype (Subgroup (CharGroup G)) := Fintype.ofFinite _
  let T : Finset (Subgroup (CharGroup G)) :=
    (Finset.univ : Finset (Subgroup (CharGroup G))).filter
      (fun C : Subgroup (CharGroup G) ↦ IsCyclic C)
  have hmaps : ∀ χ ∈ (Finset.univ : Finset (CharGroup G)), Subgroup.zpowers χ ∈ T :=
    fun χ _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Subgroup.isCyclic_zpowers χ⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps f]
  refine Finset.sum_congr rfl fun C _ ↦ Finset.sum_congr ?_ (fun _ _ ↦ rfl)
  ext η
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_cyclicGenerators_iff]

private lemma sum_filter_zpowers_le_mul_aux (χ : CharGroup G) (f : Subgroup (CharGroup G) → ℂ)
    (g : CharGroup G → ℂ) :
    ((by
      classical
      exact ∑ η ∈ Finset.univ.filter (fun η : CharGroup G ↦ χ ∈ Subgroup.zpowers η),
        f (Subgroup.zpowers η) * g η) : ℂ) =
      (by
        classical
        let _ : Fintype (Subgroup (CharGroup G)) := Fintype.ofFinite _
        exact ∑ C ∈ (Finset.univ : Finset (Subgroup (CharGroup G))).filter
            (fun C : Subgroup (CharGroup G) ↦ IsCyclic C ∧ Subgroup.zpowers χ ≤ C),
          f C * ∑ η ∈ cyclicGenerators C, g η) := by
  classical
  let _ : Fintype (Subgroup (CharGroup G)) := Fintype.ofFinite _
  let S : Finset (CharGroup G) :=
    Finset.univ.filter (fun η : CharGroup G ↦ χ ∈ Subgroup.zpowers η)
  let T : Finset (Subgroup (CharGroup G)) :=
    (Finset.univ : Finset (Subgroup (CharGroup G))).filter
      (fun C : Subgroup (CharGroup G) ↦ IsCyclic C ∧ Subgroup.zpowers χ ≤ C)
  have hmaps : ∀ η ∈ S, Subgroup.zpowers η ∈ T := fun η hη ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, Subgroup.isCyclic_zpowers η,
      Subgroup.zpowers_le.mpr (Finset.mem_filter.mp hη).2⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps (fun η ↦ f (Subgroup.zpowers η) * g η)]
  refine Finset.sum_congr rfl fun C hC ↦ ?_
  have hCsub : Subgroup.zpowers χ ≤ C := (Finset.mem_filter.mp hC).2.2
  have hfib : S.filter (fun η ↦ Subgroup.zpowers η = C) = cyclicGenerators C := by
    ext η
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_cyclicGenerators_iff, S]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.symm ▸ hCsub (Subgroup.mem_zpowers χ), h⟩⟩
  rw [hfib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun η hη ↦ ?_
  rw [mem_cyclicGenerators_iff.mp hη]

/-- Grouping a sum over characters whose cyclic subgroup contains `χ` by cyclic subgroups `C`. -/
theorem sum_filter_zpowers_le_eq_sum_cyclic (χ : CharGroup G) (f : Subgroup (CharGroup G) → ℂ) :
    ((by
      classical
      exact ∑ η ∈ Finset.univ.filter (fun η : CharGroup G ↦ χ ∈ Subgroup.zpowers η),
        f (Subgroup.zpowers η)) : ℂ) =
      (by
        classical
        let _ : Fintype (Subgroup (CharGroup G)) := Fintype.ofFinite _
        exact ∑ C ∈ (Finset.univ : Finset (Subgroup (CharGroup G))).filter
            (fun C : Subgroup (CharGroup G) ↦ IsCyclic C ∧ Subgroup.zpowers χ ≤ C),
          ((cyclicGenerators C).card : ℂ) * f C) := by
  classical
  have h := sum_filter_zpowers_le_mul_aux χ f (fun _ ↦ (1 : ℂ))
  simp only [mul_one, Finset.sum_const, nsmul_eq_mul] at h
  convert h using 2
  exact mul_comm _ _

/-- The Ramanujan sum `R_C(x) = ∑_{η ∈ cyclicGenerators C} η(-x)` over generators of `C`. -/
noncomputable def ramanujanSum (C : Subgroup (CharGroup G)) (x : G) : ℂ :=
  ∑ η ∈ cyclicGenerators C, charVal η (-x)

/-- Definitional unfolding of `ramanujanSum`. -/
lemma ramanujanSum_def (C : Subgroup (CharGroup G)) (x : G) :
    ramanujanSum C x = ∑ η ∈ cyclicGenerators C, charVal η (-x) := rfl

/-- Weighted grouping of a character sum over `{η | χ ∈ Subgroup.zpowers η}` into Ramanujan sums
`f C * ramanujanSum C x`. -/
theorem sum_filter_zpowers_le_mul_charVal_eq_sum_cyclic (χ : CharGroup G)
    (f : Subgroup (CharGroup G) → ℂ) (x : G) :
    ((by
      classical
      exact ∑ η ∈ Finset.univ.filter (fun η : CharGroup G ↦ χ ∈ Subgroup.zpowers η),
        f (Subgroup.zpowers η) * charVal η (-x)) : ℂ) =
      (by
        classical
        let _ : Fintype (Subgroup (CharGroup G)) := Fintype.ofFinite _
        exact ∑ C ∈ (Finset.univ : Finset (Subgroup (CharGroup G))).filter
            (fun C : Subgroup (CharGroup G) ↦ IsCyclic C ∧ Subgroup.zpowers χ ≤ C),
          f C * ramanujanSum C x) := by
  simpa only [ramanujanSum_def] using
    sum_filter_zpowers_le_mul_aux χ f (fun η ↦ charVal η (-x))

/-- On a subgroup `C ≤ CharGroup G` of prime order `p`, `ramanujanSum C x` equals `p - 1` if
`x ∈ charAnnihilator C` and `-1` otherwise. -/
theorem ramanujanSum_of_prime_card {C : Subgroup (CharGroup G)} {p : ℕ} (hp : p.Prime)
    (hC : Nat.card C = p) (x : G) :
    ramanujanSum C x =
      by classical exact if x ∈ charAnnihilator C then ((p : ℂ) - 1) else -1 := by
  classical
  let _ : Fintype C := Fintype.ofFinite C
  have : Fact p.Prime := ⟨hp⟩
  have hsub := sum_charVal_subgroup C (-x)
  have hsplit : ∑ η : C, charVal η.1 (-x) = 1 + ramanujanSum C x := by
    rw [← Finset.add_sum_erase (Finset.univ : Finset C) (fun η : C ↦ charVal η.1 (-x))
        (Finset.mem_univ (1 : C)),
      Subgroup.coe_one, one_charVal, ramanujanSum_def]
    congr 1
    refine Finset.sum_bij (fun η _ ↦ η.1) (fun η hη ↦ ?_)
      (fun _ _ _ _ h ↦ Subtype.ext h) (fun η hη ↦ ?_) (fun _ _ ↦ rfl)
    · have hne : η ≠ 1 := (Finset.mem_erase.mp hη).1
      refine mem_cyclicGenerators_iff.mpr ?_
      refine Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr η.2) ?_
      have htop := zpowers_eq_top_of_prime_card hC hne
      have hord : orderOf η.1 = p := by
        rw [← orderOf_subgroup_mk η.2, orderOf_eq_card_of_zpowers_eq_top htop, hC]
      rw [Nat.card_zpowers, hord, hC]
    · have hηC : η ∈ C := mem_of_mem_cyclicGenerators hη
      have hne : (⟨η, hηC⟩ : C) ≠ 1 := by
        intro h1
        have hη1 : η = 1 := Subtype.mk.inj h1
        have hbot : C = ⊥ := by
          rw [← mem_cyclicGenerators_iff.mp hη, hη1, Subgroup.zpowers_one_eq_bot]
        have hcard1 : Nat.card C = 1 := by rw [hbot, Subgroup.card_bot]
        exact hp.ne_one (hC.symm.trans hcard1)
      exact ⟨⟨η, hηC⟩, Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩, rfl⟩
  rw [hsplit] at hsub
  have hmem : -x ∈ charAnnihilator C ↔ x ∈ charAnnihilator C := neg_mem_iff
  have hcard : Fintype.card C = p := by rw [← Nat.card_eq_fintype_card, hC]
  simp only [hmem, hcard] at hsub
  split_ifs at hsub ⊢
  · linear_combination hsub
  · linear_combination hsub

/-- For any subgroup `C ≤ CharGroup G` of prime order `p`, `ramanujanSum C x ≠ 0`. -/
theorem ramanujanSum_ne_zero_of_prime_card {C : Subgroup (CharGroup G)} {p : ℕ} (hp : p.Prime)
    (hC : Nat.card C = p) (x : G) : ramanujanSum C x ≠ 0 := by
  classical
  rw [ramanujanSum_of_prime_card hp hC]
  split_ifs
  · exact sub_ne_zero.mpr (Nat.cast_ne_one.mpr hp.ne_one)
  · exact neg_ne_zero.mpr one_ne_zero

/-- For any cyclic subgroup `C ≤ CharGroup G`, `‖ramanujanSum C x‖ ≤ Nat.totient (Nat.card C)`. -/
theorem norm_ramanujanSum_le_totient {C : Subgroup (CharGroup G)} (hC : IsCyclic C) (x : G) :
    ‖ramanujanSum C x‖ ≤ (Nat.totient (Nat.card C) : ℝ) := by
  rw [ramanujanSum_def]
  calc
    ‖∑ η ∈ cyclicGenerators C, charVal η (-x)‖
      ≤ ∑ η ∈ cyclicGenerators C, ‖charVal η (-x)‖ := norm_sum_le _ _
    _ = ∑ _η ∈ cyclicGenerators C, (1 : ℝ) := by
        refine Finset.sum_congr rfl fun η _ ↦ norm_charVal η (-x)
    _ = ((cyclicGenerators C).card : ℝ) := by simp
    _ = (Nat.totient (Nat.card C) : ℝ) := by rw [card_cyclicGenerators hC]

/-- For a subgroup `C ≤ CharGroup G` of prime-power order `p ^ a` (`1 ≤ a`),
`‖ramanujanSum C x‖ ≤ p ^ (a - 1) * (p - 1)`. -/
theorem norm_ramanujanSum_le_prime_pow {C : Subgroup (CharGroup G)} {p a : ℕ} (hp : p.Prime)
    (ha : 1 ≤ a) (hC : Nat.card C = p ^ a) (x : G) :
    ‖ramanujanSum C x‖ ≤ ((p ^ (a - 1) * (p - 1) : ℕ) : ℝ) := by
  by_cases hcyc : IsCyclic C
  · have htot := norm_ramanujanSum_le_totient hcyc x
    rwa [hC, Nat.totient_prime_pow hp ha] at htot
  · have hempty : cyclicGenerators C = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro η hη
      exact hcyc (C.isCyclic_iff_exists_zpowers_eq.mpr ⟨η, mem_cyclicGenerators_iff.mp hη⟩)
    rw [ramanujanSum_def, hempty, Finset.sum_empty, norm_zero]
    positivity

end GeneratorsAndPartitions

section CoprimeJoin

private lemma disjoint_of_coprime_card {G : Type*} [AddCommGroup G]
    {C₁ C₂ : Subgroup (CharGroup G)} (hcop : Nat.Coprime (Nat.card C₁) (Nat.card C₂)) :
    Disjoint C₁ C₂ := by
  rw [Subgroup.disjoint_def]
  intro χ hχ₁ hχ₂
  by_cases h1 : Nat.card C₁ = 0
  · have h2 : Nat.card C₂ = 1 := by simpa [h1] using hcop
    have : Subsingleton C₂ := (Nat.card_eq_one_iff_unique.mp h2).1
    exact congrArg Subtype.val (Subsingleton.elim (⟨χ, hχ₂⟩ : C₂) 1)
  by_cases h2 : Nat.card C₂ = 0
  · have h1' : Nat.card C₁ = 1 := by simpa [h2] using hcop
    have : Subsingleton C₁ := (Nat.card_eq_one_iff_unique.mp h1').1
    exact congrArg Subtype.val (Subsingleton.elim (⟨χ, hχ₁⟩ : C₁) 1)
  have : Finite C₁ := Nat.finite_of_card_ne_zero h1
  have : Finite C₂ := Nat.finite_of_card_ne_zero h2
  have hdvd₁ : orderOf χ ∣ Nat.card C₁ := by
    rw [← orderOf_subgroup_mk hχ₁]
    exact orderOf_dvd_natCard (x := (⟨χ, hχ₁⟩ : C₁))
  have hdvd₂ : orderOf χ ∣ Nat.card C₂ := by
    rw [← orderOf_subgroup_mk hχ₂]
    exact orderOf_dvd_natCard (x := (⟨χ, hχ₂⟩ : C₂))
  have hdvd_one : orderOf χ ∣ 1 := hcop ▸ Nat.dvd_gcd hdvd₁ hdvd₂
  exact orderOf_eq_one_iff.mp (Nat.dvd_one.mp hdvd_one)

private lemma exists_gen_mul_sup_of_coprime {G : Type*} [AddCommGroup G]
    {C₁ C₂ : Subgroup (CharGroup G)} (h₁ : IsCyclic C₁) (h₂ : IsCyclic C₂)
    (hcop : Nat.Coprime (Nat.card C₁) (Nat.card C₂)) :
    ∃ g₁ g₂ : CharGroup G,
      Subgroup.zpowers g₁ = C₁ ∧ Subgroup.zpowers g₂ = C₂ ∧
        Subgroup.zpowers (g₁ * g₂) = C₁ ⊔ C₂ := by
  obtain ⟨g₁, hg₁⟩ := C₁.isCyclic_iff_exists_zpowers_eq.mp h₁
  obtain ⟨g₂, hg₂⟩ := C₂.isCyclic_iff_exists_zpowers_eq.mp h₂
  have hord : (orderOf g₁).Coprime (orderOf g₂) := by
    simpa [← Nat.card_zpowers, hg₁, hg₂] using hcop
  refine ⟨g₁, g₂, hg₁, hg₂, le_antisymm ?_ (sup_le ?_ ?_)⟩
  · exact Subgroup.zpowers_le.mpr
      (Subgroup.mul_mem_sup (hg₁ ▸ Subgroup.mem_zpowers g₁) (hg₂ ▸ Subgroup.mem_zpowers g₂))
  · rw [← hg₁, Subgroup.zpowers_le]
    obtain ⟨m, hm⟩ := exists_pow_eq_self_of_coprime hord.symm
    refine ⟨((orderOf g₂ * m : ℕ) : ℤ), ?_⟩
    dsimp only
    rw [zpow_natCast, pow_mul, mul_pow, pow_orderOf_eq_one, mul_one, hm]
  · rw [← hg₂, Subgroup.zpowers_le]
    obtain ⟨k, hk⟩ := exists_pow_eq_self_of_coprime hord
    refine ⟨((orderOf g₁ * k : ℕ) : ℤ), ?_⟩
    dsimp only
    rw [zpow_natCast, pow_mul, mul_pow, pow_orderOf_eq_one, one_mul, hk]

/-- The join `C₁ ⊔ C₂` of two cyclic subgroups of `CharGroup G` of coprime orders is cyclic. -/
theorem isCyclic_sup_of_coprime {G : Type*} [AddCommGroup G]
    {C₁ C₂ : Subgroup (CharGroup G)} (h₁ : IsCyclic C₁) (h₂ : IsCyclic C₂)
    (hcop : Nat.Coprime (Nat.card C₁) (Nat.card C₂)) :
    IsCyclic (C₁ ⊔ C₂ : Subgroup (CharGroup G)) := by
  obtain ⟨g₁, g₂, -, -, hsup⟩ := exists_gen_mul_sup_of_coprime h₁ h₂ hcop
  exact (C₁ ⊔ C₂).isCyclic_iff_exists_zpowers_eq.mpr ⟨g₁ * g₂, hsup⟩

/-- The cardinality of the join `C₁ ⊔ C₂` of two cyclic subgroups of `CharGroup G` of coprime
orders equals `Nat.card C₁ * Nat.card C₂`. -/
theorem natCard_sup_of_coprime {G : Type*} [AddCommGroup G]
    {C₁ C₂ : Subgroup (CharGroup G)} (h₁ : IsCyclic C₁) (h₂ : IsCyclic C₂)
    (hcop : Nat.Coprime (Nat.card C₁) (Nat.card C₂)) :
    Nat.card (C₁ ⊔ C₂ : Subgroup (CharGroup G)) = Nat.card C₁ * Nat.card C₂ := by
  obtain ⟨g₁, g₂, hg₁, hg₂, hsup⟩ := exists_gen_mul_sup_of_coprime h₁ h₂ hcop
  have hord : (orderOf g₁).Coprime (orderOf g₂) := by
    simpa [← Nat.card_zpowers, hg₁, hg₂] using hcop
  rw [← hsup, Nat.card_zpowers, (Commute.all g₁ g₂).orderOf_mul_eq_mul_orderOf_of_coprime hord,
    ← Nat.card_zpowers g₁, ← Nat.card_zpowers g₂, hg₁, hg₂]

/-- Multiplicativity of Ramanujan sums over joins of cyclic subgroups of coprime orders:
`ramanujanSum (C₁ ⊔ C₂) x = ramanujanSum C₁ x * ramanujanSum C₂ x`. -/
theorem ramanujanSum_sup_of_coprime {G : Type*} [AddCommGroup G] [Fintype G]
    {C₁ C₂ : Subgroup (CharGroup G)} (h₁ : IsCyclic C₁) (h₂ : IsCyclic C₂)
    (hcop : Nat.Coprime (Nat.card C₁) (Nat.card C₂)) (x : G) :
    ramanujanSum (C₁ ⊔ C₂) x = ramanujanSum C₁ x * ramanujanSum C₂ x := by
  classical
  have hcard_sup : Nat.card (C₁ ⊔ C₂ : Subgroup (CharGroup G)) = Nat.card C₁ * Nat.card C₂ :=
    natCard_sup_of_coprime h₁ h₂ hcop
  have hmul_sum : ramanujanSum C₁ x * ramanujanSum C₂ x =
      ∑ p ∈ cyclicGenerators C₁ ×ˢ cyclicGenerators C₂, charVal (p.1 * p.2) (-x) := by
    rw [ramanujanSum_def, ramanujanSum_def, Finset.sum_mul_sum, ← Finset.sum_product']
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [mul_charVal]
  rw [hmul_sum, ramanujanSum_def]
  refine Eq.symm (Finset.sum_bij (fun p _ ↦ p.1 * p.2) (fun p hp ↦ ?_)
    (fun a ha b hb hab ↦ ?_) (fun η hη ↦ ?_) (fun _ _ ↦ rfl))
  · obtain ⟨hp₁, hp₂⟩ := Finset.mem_product.mp hp
    refine mem_cyclicGenerators_iff.mpr ?_
    refine Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr
      (Subgroup.mul_mem_sup (mem_of_mem_cyclicGenerators hp₁) (mem_of_mem_cyclicGenerators hp₂)))
      ?_
    have ho₁ : orderOf p.1 = Nat.card C₁ := orderOf_eq_natCard_of_mem_cyclicGenerators hp₁
    have ho₂ : orderOf p.2 = Nat.card C₂ := orderOf_eq_natCard_of_mem_cyclicGenerators hp₂
    have hcop_ord : (orderOf p.1).Coprime (orderOf p.2) := by rwa [ho₁, ho₂]
    rw [Nat.card_zpowers, (Commute.all p.1 p.2).orderOf_mul_eq_mul_orderOf_of_coprime hcop_ord,
      ho₁, ho₂, hcard_sup]
  · obtain ⟨ha₁, ha₂⟩ := Finset.mem_product.mp ha
    obtain ⟨hb₁, hb₂⟩ := Finset.mem_product.mp hb
    have ha_inj := Subgroup.mul_injective_of_disjoint (disjoint_of_coprime_card hcop)
      (a₁ := (⟨a.1, mem_of_mem_cyclicGenerators ha₁⟩, ⟨a.2, mem_of_mem_cyclicGenerators ha₂⟩))
      (a₂ := (⟨b.1, mem_of_mem_cyclicGenerators hb₁⟩, ⟨b.2, mem_of_mem_cyclicGenerators hb₂⟩))
      hab
    exact Prod.ext (Subtype.mk.inj (congrArg Prod.fst ha_inj))
      (Subtype.mk.inj (congrArg Prod.snd ha_inj))
  · have hη_mem : η ∈ C₁ ⊔ C₂ := mem_of_mem_cyclicGenerators hη
    obtain ⟨η₁, hη₁, η₂, hη₂, rfl⟩ := Subgroup.mem_sup.mp hη_mem
    have ho₁_dvd : orderOf η₁ ∣ Nat.card C₁ := by
      rw [← orderOf_subgroup_mk hη₁]
      exact orderOf_dvd_natCard (x := (⟨η₁, hη₁⟩ : C₁))
    have ho₂_dvd : orderOf η₂ ∣ Nat.card C₂ := by
      rw [← orderOf_subgroup_mk hη₂]
      exact orderOf_dvd_natCard (x := (⟨η₂, hη₂⟩ : C₂))
    have ho_dvd : Nat.card C₁ * Nat.card C₂ ∣ orderOf η₁ * orderOf η₂ := by
      rw [← hcard_sup, ← orderOf_eq_natCard_of_mem_cyclicGenerators hη]
      exact (Commute.all η₁ η₂).orderOf_mul_dvd_mul_orderOf
    have ho₁_pos : 0 < orderOf η₁ := orderOf_pos η₁
    have ho₂_pos : 0 < orderOf η₂ := orderOf_pos η₂
    have hc₁_pos : 0 < Nat.card C₁ := Nat.card_pos
    have hc₂_pos : 0 < Nat.card C₂ := Nat.card_pos
    have ho₁_le : orderOf η₁ ≤ Nat.card C₁ := Nat.le_of_dvd hc₁_pos ho₁_dvd
    have ho₂_le : orderOf η₂ ≤ Nat.card C₂ := Nat.le_of_dvd hc₂_pos ho₂_dvd
    have hprod_le : Nat.card C₁ * Nat.card C₂ ≤ orderOf η₁ * orderOf η₂ :=
      Nat.le_of_dvd (mul_pos ho₁_pos ho₂_pos) ho_dvd
    have ho₁_eq : orderOf η₁ = Nat.card C₁ := by nlinarith
    have ho₂_eq : orderOf η₂ = Nat.card C₂ := by nlinarith
    refine ⟨(η₁, η₂), Finset.mem_product.mpr ⟨mem_cyclicGenerators_iff.mpr ?_,
        mem_cyclicGenerators_iff.mpr ?_⟩, rfl⟩
    · refine Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hη₁) ?_
      rw [Nat.card_zpowers, ho₁_eq]
    · refine Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hη₂) ?_
      rw [Nat.card_zpowers, ho₂_eq]

end CoprimeJoin

end RamanujanSums

/-! ### 2. Zeta Transforms on Finite Posets -/

section PosetZeta

/-- The upper zeta transform `F(a) = ∑_{b ≥ a} w(b)` on a finite poset `P`. -/
noncomputable def upperZetaTransform {P : Type*} [PartialOrder P] [Fintype P]
    (w : P → ℂ) (a : P) : ℂ :=
  by classical exact ∑ b ∈ Finset.univ.filter (fun b : P ↦ a ≤ b), w b

/-- Definitional unfolding of `upperZetaTransform` without requiring `[DecidableRel (· ≤ ·)]`. -/
lemma upperZetaTransform_def {P : Type*} [PartialOrder P] [Fintype P]
    (w : P → ℂ) (a : P) :
    upperZetaTransform w a =
      (by classical exact ∑ b ∈ Finset.univ.filter (fun b : P ↦ a ≤ b), w b) := rfl

/-- Explicit formula for `upperZetaTransform` using `[DecidableRel ((· ≤ ·) : P → P → Prop)]`. -/
@[simp, grind =]
lemma upperZetaTransform_eq {P : Type*} [PartialOrder P] [Fintype P]
    [DecidableRel ((· ≤ ·) : P → P → Prop)] (w : P → ℂ) (a : P) :
    upperZetaTransform w a = ∑ b ∈ Finset.univ.filter (fun b : P ↦ a ≤ b), w b := by
  rw [upperZetaTransform_def]
  congr!

/-- Zeta inversion on a finite poset: if the upper zeta transform of `w` vanishes everywhere,
then `w` vanishes everywhere. -/
theorem eq_zero_of_upperZetaTransform_eq_zero {P : Type*} [PartialOrder P] [Fintype P]
    {w : P → ℂ} (hw : ∀ a : P, upperZetaTransform w a = 0) (a : P) : w a = 0 := by
  classical
  let upperCount : P → ℕ := fun x ↦ (Finset.univ.filter (fun b : P ↦ x ≤ b)).card
  have hstrong : ∀ n : ℕ, ∀ x : P, upperCount x = n → w x = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro x hnx
      have hbelow : ∀ b : P, x < b → w b = 0 := by
        intro b hxb
        have hss : Finset.univ.filter (fun c : P ↦ b ≤ c) ⊂
            Finset.univ.filter (fun c : P ↦ x ≤ c) := by
          rw [Finset.ssubset_iff_of_subset]
          · refine ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩, ?_⟩
            intro hmem
            exact hxb.not_ge (Finset.mem_filter.mp hmem).2
          · intro c hc
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              hxb.le.trans (Finset.mem_filter.mp hc).2⟩
        have hlt : upperCount b < n := hnx ▸ Finset.card_lt_card hss
        exact ih (upperCount b) hlt b rfl
      have hzero : upperZetaTransform w x = 0 := hw x
      rw [upperZetaTransform_eq, ← Finset.add_sum_erase _ _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩)] at hzero
      have hrest : ∑ b ∈ (Finset.univ.filter (fun b : P ↦ x ≤ b)).erase x, w b = 0 := by
        refine Finset.sum_eq_zero fun b hb ↦ ?_
        obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hb
        exact hbelow b (lt_of_le_of_ne (Finset.mem_filter.mp hmem).2 hne.symm)
      rw [hrest, add_zero] at hzero
      exact hzero
  exact hstrong (upperCount a) a rfl

/-- One-step zeta identity: if `upperZetaTransform w` is constant equal to `κ` and every `b > a`
lies above a unique element of `R ⊆ {r | a < r}`, then `w a = (1 - R.card) * κ`. -/
theorem one_step_zeta_identity {P : Type*} [PartialOrder P] [Fintype P]
    {w : P → ℂ} {κ : ℂ} (hw : ∀ b : P, upperZetaTransform w b = κ)
    {a : P} {R : Finset P} (hR_gt : ∀ r ∈ R, a < r)
    (hR_uniq : ∀ b : P, a < b → ∃! r ∈ R, r ≤ b) :
    w a = (1 - (R.card : ℂ)) * κ := by
  classical
  have hsum_R : (R.card : ℂ) * κ = ∑ b ∈ Finset.univ.filter (fun b : P ↦ a < b), w b := by
    calc
      (R.card : ℂ) * κ = ∑ _r ∈ R, κ := by simp
      _ = ∑ r ∈ R, upperZetaTransform w r := Finset.sum_congr rfl fun r _ ↦ (hw r).symm
      _ = ∑ r ∈ R, ∑ b ∈ Finset.univ.filter (fun b : P ↦ r ≤ b), w b := by
          refine Finset.sum_congr rfl fun r _ ↦ upperZetaTransform_eq w r
      _ = ∑ r ∈ R, ∑ b ∈ Finset.univ.filter (fun b : P ↦ a < b),
            (if r ≤ b then w b else 0) := by
          refine Finset.sum_congr rfl fun r hr ↦ ?_
          rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
          ext b
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun hrb ↦ ⟨lt_of_lt_of_le (hR_gt r hr) hrb, hrb⟩, fun h ↦ h.2⟩
      _ = ∑ b ∈ Finset.univ.filter (fun b : P ↦ a < b),
            ∑ r ∈ R, (if r ≤ b then w b else 0) := Finset.sum_comm
      _ = ∑ b ∈ Finset.univ.filter (fun b : P ↦ a < b), w b := by
          refine Finset.sum_congr rfl fun b hb ↦ ?_
          obtain ⟨r₀, ⟨hr₀R, hr₀b⟩, hr₀_uniq⟩ := hR_uniq b (Finset.mem_filter.mp hb).2
          rw [Finset.sum_eq_single r₀]
          · simp [hr₀b]
          · intro r hr hne
            have hnot : ¬ r ≤ b := fun hrb ↦ hne (hr₀_uniq r ⟨hr, hrb⟩)
            simp [hnot]
          · intro hnot
            exact absurd hr₀R hnot
  have hsplit : κ = w a + ∑ b ∈ Finset.univ.filter (fun b : P ↦ a < b), w b := by
    rw [← hw a, upperZetaTransform_eq]
    have hpart : Finset.univ.filter (fun b : P ↦ a ≤ b) =
        insert a (Finset.univ.filter (fun b : P ↦ a < b)) := by
      ext b
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        le_iff_eq_or_lt, eq_comm]
    rw [hpart, Finset.sum_insert]
    simp
  rw [← hsum_R] at hsplit
  linear_combination -hsplit

end PosetZeta

end Papers.arxiv_2607_24426
