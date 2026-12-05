module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tung T. Nguyen, Nguyen Duy Tân, Enrique
   Treviño, "Supercharacter theory and applications to Ramanujan sums over a finite Frobenius
   ring", arXiv:2609.30407, https://arxiv.org/abs/2609.30407. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_30407.RamanujanBasic
public import Mathlib.Combinatorics.SimpleGraph.Finite

import Mathlib.Data.ZMod.Basic

/-!
# Orthogonality Relations for Generalized and Classical Ramanujan Sums

This module formalizes the first and second orthogonality relations for generalized Ramanujan sums
over a finite commutative Frobenius ring $R$, together with their supercharacter, direct-character,
and unitary-Cayley-graph proofs, and deduces the classical Carmichael orthogonality relations.

## Main declarations

* `Papers.arxiv_2609_30407.sum_ramanujanSum_sq_via_supercharacter`,
  `Papers.arxiv_2609_30407.sum_ramanujanSum_sq_direct`,
  `Papers.arxiv_2609_30407.unitaryCayleyGraph`,
  `Papers.arxiv_2609_30407.sum_ringRamanujanSum_sq`:
  first orthogonality relation $\sum_{g \in R} c(g, R)^2 = |R|\varphi(R)$ and its three proofs.
* `Papers.arxiv_2609_30407.kaplansky_nonassociate_unit_linear_comb_ne_zero`,
  `Papers.arxiv_2609_30407.sum_ramanujanSum_mul_via_supercharacter`,
  `Papers.arxiv_2609_30407.sum_ramanujanSum_mul_direct`,
  `Papers.arxiv_2609_30407.sum_ringRamanujanSum_mul_eq_zero`:
  Kaplansky's lemma and the second orthogonality relation
  $\sum_{g \in R} c(r_1 g, R) c(r_2 g, R) = 0$ for non-associate $r_1, r_2 \in R$.
* `Papers.arxiv_2609_30407.sum_classicalRamanujanSum_sq_of_dvd`,
  `Papers.arxiv_2609_30407.sum_classicalRamanujanSum_mul_eq_zero`:
  classical Carmichael orthogonality relations for $c_n(m)$.

## Source correspondence

`arXiv:2609.30407v1`, Section 2.2 (lines 431–586 of `main_arxiv.tex`):
*  (line 432) and three proofs (lines 436–463):
  `sum_ramanujanSum_sq_via_supercharacter`, `sum_ramanujanSum_sq_direct`,
  `unitaryCayleyGraph`, `unitaryCayleyGraph_degree_eq_ringTotient`,
  `sum_ringRamanujanSum_sq_via_cayleyGraph`, `sum_ringRamanujanSum_sq`.
*  (line 511),  (line 556), and two proofs
  (lines 518–558): `ramanujanSum_mul_eq_card_stabilizer_mul_dualSuperclassSum`,
  `sum_ramanujanSum_mul_via_supercharacter`, `kaplansky_nonassociate_unit_linear_comb_ne_zero`,
  `sum_ramanujanSum_mul_direct`, `sum_ringRamanujanSum_mul_eq_zero`.
* Classical Ramanujan orthogonality Corollary (lines 562–586):
  `sum_classicalRamanujanSum_sq_of_dvd`, `classicalRamanujanSum_eq_totient_div_mul_zmod`,
  `sum_classicalRamanujanSum_mul_eq_zero`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_30407

open scoped Pointwise

/-! ### First Orthogonality Relation (`prop:first_orthogonal`) -/

section FirstOrthogonality

/-- **First orthogonality relation (supercharacter proof)**: for a finite commutative Frobenius ring
`R` with non-degenerate linear functional `ψ : R →ₗ[ZMod n] ZMod n`,
`∑ g : R, c_ψ(g, R)^2 = |R| * φ(R)`. -/
theorem sum_ramanujanSum_sq_via_supercharacter {n : ℕ} [NeZero n] {R : Type*} [CommRing R]
    [Finite R] [Algebra (ZMod n) R] {ψ : R →ₗ[ZMod n] ZMod n} (hψ : IsNondegFunctional ψ) :
    let _ : Fintype R := Fintype.ofFinite R
    ∑ g : R, (ramanujanSum ψ g) ^ 2 = (Nat.card R : ℂ) * (ringTotient R : ℂ) := by
  classical
  dsimp only
  let _ : Fintype R := Fintype.ofFinite R
  let T := unitSupercharacterTheory hψ
  let _ : Fintype T.superclasses := Fintype.ofFinite T.superclasses
  let _ : Fintype T.supercharBlocks := Fintype.ofFinite T.supercharBlocks
  let K₁ : T.superclasses :=
    ⟨Set.range (Units.val : Rˣ → R),
      unitSupercharacterTheory_superclasses hψ ▸ range_units_mem_unitSuperclasses R⟩
  have hK₁_card : Nat.card K₁.1 = ringTotient R := by
    rw [ringTotient_def]
    exact Nat.card_congr (Equiv.ofInjective (Units.val : Rˣ → R) Units.val_injective).symm
  have hblock_card : ∀ K : T.superclasses,
      Nat.card ((frobTwistChar ψ) '' K.1) = Nat.card K.1 := fun K ↦
    Nat.card_congr (Equiv.Set.image (frobTwistChar ψ) K.1 (frobTwistChar_injective hψ)).symm
  have horb_eq : ∀ K : T.superclasses, ∀ g ∈ K.1, MulAction.orbit Rˣ g = K.1 := by
    intro K g hg
    obtain ⟨_, _, huniq⟩ := T.isPartition_superclasses.2 g
    exact (huniq (MulAction.orbit Rˣ g)
      ⟨unitSupercharacterTheory_superclasses hψ ▸ orbit_mem_unitSuperclasses R g,
        MulAction.mem_orbit_self g⟩).trans (huniq K.1 ⟨K.2, hg⟩).symm
  have himg_mem : ∀ K : T.superclasses,
      (frobTwistChar ψ) '' K.1 ∈ T.supercharBlocks := by
    intro K
    obtain ⟨g₀, hg₀⟩ := Setoid.nonempty_of_mem_partition T.isPartition_superclasses K.2
    rw [← horb_eq K g₀ hg₀]
    exact unitSupercharacterTheory_supercharBlocks hψ ▸ image_orbit_mem_unitSupercharBlocks ψ g₀
  have hpart_sum : ∑ g : R, (ramanujanSum ψ g) ^ 2 =
      ∑ K : T.superclasses, ∑ g ∈ (Set.toFinite K.1).toFinset, (ramanujanSum ψ g) ^ 2 := by
    have hdisj : ∀ K ∈ (Finset.univ : Finset T.superclasses),
        ∀ L ∈ (Finset.univ : Finset T.superclasses), K ≠ L →
          Disjoint (Set.toFinite K.1).toFinset (Set.toFinite L.1).toFinset := by
      intro K _ L _ hne
      rw [Finset.disjoint_left]
      intro g hgK hgL
      rw [Set.Finite.mem_toFinset] at hgK hgL
      obtain ⟨_, _, huniq⟩ := T.isPartition_superclasses.2 g
      exact hne (Subtype.ext ((huniq K.1 ⟨K.2, hgK⟩).trans (huniq L.1 ⟨L.2, hgL⟩).symm))
    have hunion : Finset.univ.biUnion (fun K : T.superclasses ↦ (Set.toFinite K.1).toFinset) =
        Finset.univ := by
      ext g
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Set.Finite.mem_toFinset, iff_true]
      obtain ⟨K, ⟨hK, hgK⟩, _⟩ := T.isPartition_superclasses.2 g
      exact ⟨⟨K, hK⟩, hgK⟩
    rw [← hunion, Finset.sum_biUnion hdisj]
  have hinner : ∀ K : T.superclasses,
      ∑ g ∈ (Set.toFinite K.1).toFinset, (ramanujanSum ψ g) ^ 2 =
        (Nat.card ((frobTwistChar ψ) '' K.1) : ℂ) *
          (T.dualSuperclassSum K₁ ⟨(frobTwistChar ψ) '' K.1, himg_mem K⟩) ^ 2 := by
    intro K
    have hconst : ∀ g ∈ (Set.toFinite K.1).toFinset,
        (ramanujanSum ψ g) ^ 2 =
          (T.dualSuperclassSum K₁ ⟨(frobTwistChar ψ) '' K.1, himg_mem K⟩) ^ 2 := by
      intro g hg
      rw [Set.Finite.mem_toFinset] at hg
      have hΩ := dualSuperclassSum_units_eq_ramanujanSum hψ g
      have hblk : (⟨(frobTwistChar ψ) '' MulAction.orbit Rˣ g,
          unitSupercharacterTheory_supercharBlocks hψ ▸
            image_orbit_mem_unitSupercharBlocks ψ g⟩ : T.supercharBlocks) =
          ⟨(frobTwistChar ψ) '' K.1, himg_mem K⟩ := by
        ext1
        exact congrArg (Set.image (frobTwistChar ψ)) (horb_eq K g hg)
      rw [← hΩ, hblk]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul,
      Set.Finite.card_toFinset, ← Nat.card_eq_fintype_card, hblock_card K]
  have hX_eq : ∀ X : T.supercharBlocks,
      let χ₀ := (Setoid.nonempty_of_mem_partition T.isPartition_supercharBlocks X.2).choose
      let g₀ := (frobTwistAddEquiv hψ).symm χ₀
      (frobTwistChar ψ) '' MulAction.orbit Rˣ g₀ = X.1 := by
    intro X
    dsimp only
    set χ₀ := (Setoid.nonempty_of_mem_partition T.isPartition_supercharBlocks X.2).choose
    have hχ₀ : χ₀ ∈ X.1 :=
      (Setoid.nonempty_of_mem_partition T.isPartition_supercharBlocks X.2).choose_spec
    set g₀ := (frobTwistAddEquiv hψ).symm χ₀
    have hg₀_mem : χ₀ ∈ (frobTwistChar ψ) '' MulAction.orbit Rˣ g₀ := by
      refine ⟨g₀, MulAction.mem_orbit_self g₀, ?_⟩
      rw [← frobTwistAddEquiv_apply hψ]
      exact (frobTwistAddEquiv hψ).apply_symm_apply χ₀
    obtain ⟨_, _, huniq⟩ := T.isPartition_supercharBlocks.2 χ₀
    exact (huniq _ ⟨unitSupercharacterTheory_supercharBlocks hψ ▸
      image_orbit_mem_unitSupercharBlocks ψ g₀, hg₀_mem⟩).trans (huniq X.1 ⟨X.2, hχ₀⟩).symm
  let eBlock : T.superclasses ≃ T.supercharBlocks :=
    { toFun := fun K ↦ ⟨(frobTwistChar ψ) '' K.1, himg_mem K⟩
      invFun := fun X ↦
        ⟨MulAction.orbit Rˣ ((frobTwistAddEquiv hψ).symm
            (Setoid.nonempty_of_mem_partition T.isPartition_supercharBlocks X.2).choose),
          unitSupercharacterTheory_superclasses hψ ▸ orbit_mem_unitSuperclasses R _⟩
      left_inv := fun K ↦ Subtype.ext (Set.image_injective.mpr (frobTwistChar_injective hψ)
        (hX_eq ⟨(frobTwistChar ψ) '' K.1, himg_mem K⟩))
      right_inv := fun X ↦ Subtype.ext (hX_eq X) }
  rw [hpart_sum]
  simp_rw [hinner]
  rw [Fintype.sum_bijective eBlock eBlock.bijective
    (fun K : T.superclasses ↦
      (Nat.card ((frobTwistChar ψ) '' K.1) : ℂ) *
        (T.dualSuperclassSum K₁ ⟨(frobTwistChar ψ) '' K.1, himg_mem K⟩) ^ 2)
    (fun X : T.supercharBlocks ↦ (Nat.card X.1 : ℂ) * (T.dualSuperclassSum K₁ X) ^ 2)
    (fun _ ↦ rfl),
    T.sum_card_mul_dualSuperclassSum_sq (unitSupercharacterTheory_isDualConstant hψ)
      (unitSupercharacterTheory_isSymmetric hψ) K₁, hK₁_card, mul_comm]

/-- **First orthogonality relation (direct character proof)**:
expanding `c_ψ(g, R)^2 = ∑_{a, b ∈ Rˣ} ∑_{g ∈ R} χ_{a+b}(g)`. -/
theorem sum_ramanujanSum_sq_direct {n : ℕ} [NeZero n] {R : Type*} [CommRing R]
    [Finite R] [Algebra (ZMod n) R] {ψ : R →ₗ[ZMod n] ZMod n} (hψ : IsNondegFunctional ψ) :
    let _ : Fintype R := Fintype.ofFinite R
    ∑ g : R, (ramanujanSum ψ g) ^ 2 = (Nat.card R : ℂ) * (ringTotient R : ℂ) := by
  classical
  dsimp only
  let _ : Fintype R := Fintype.ofFinite R
  let _ : Fintype Rˣ := Fintype.ofFinite Rˣ
  have hsq : ∀ g : R, (ramanujanSum ψ g) ^ 2 =
      ∑ a : Rˣ, ∑ b : Rˣ, frobTwistChar ψ g a.1 * frobTwistChar ψ g b.1 := fun g ↦ by
    rw [ramanujanSum_def, sq, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
  simp_rw [hsq]
  rw [Finset.sum_comm]
  conv_lhs =>
    enter [2, a]
    rw [Finset.sum_comm]
  have hinner : ∀ a b : Rˣ,
      ∑ g : R, frobTwistChar ψ g a.1 * frobTwistChar ψ g b.1 =
        if a + b = (0 : R) then (Nat.card R : ℂ) else 0 := by
    intro a b
    have hchar : ∀ g : R,
        frobTwistChar ψ g a.1 * frobTwistChar ψ g b.1 = frobTwistChar ψ (a.1 + b.1) g := by
      intro g
      simp only [frobTwistChar_apply, frobAddChar_apply, ← AddChar.map_add_eq_mul, ← map_add]
      congr 1
      exact congrArg ψ (by ring)
    simp_rw [hchar]
    rw [AddChar.sum_eq_ite, Nat.card_eq_fintype_card]
    by_cases hab : (a : R) + (b : R) = 0
    · have h0 : frobTwistChar ψ ((a : R) + (b : R)) = 0 := by
        rw [hab]
        ext g
        simp
      rw [ite_eq_left hab, ite_eq_left h0]
    · have hne : frobTwistChar ψ ((a : R) + (b : R)) ≠ 0 := fun h0 ↦
        hab ((frobTwistChar_injective hψ) (h0.trans (by ext g; simp)))
      rw [ite_eq_right hab, ite_eq_right hne]
  simp_rw [hinner]
  have hrow : ∀ a : Rˣ,
      (∑ b : Rˣ, if (a : R) + (b : R) = 0 then (Nat.card R : ℂ) else 0) = (Nat.card R : ℂ) := by
    intro a
    rw [Finset.sum_eq_single (-a)]
    · have hneg : (a : R) + ((-a : Rˣ) : R) = 0 := by
        rw [Units.val_neg, add_neg_cancel]
      rw [ite_eq_left hneg]
    · intro b _ hbne
      have hne0 : (a : R) + (b : R) ≠ 0 := by
        intro h0
        apply hbne
        ext
        rw [Units.val_neg]
        exact eq_neg_of_add_eq_zero_right h0
      rw [ite_eq_right hne0]
    · intro hmem
      exact absurd (Finset.mem_univ (-a)) hmem
  simp_rw [hrow, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, nsmul_eq_mul,
    ringTotient_def, mul_comm]

/-- The **unitary Cayley graph** `G_R = Γ(R, Rˣ)` on a commutative ring `R`, where two distinct
elements `a, b ∈ R` are adjacent iff `a - b ∈ Rˣ`. -/
def unitaryCayleyGraph (R : Type*) [CommRing R] : SimpleGraph R where
  Adj a b := a ≠ b ∧ a - b ∈ Set.range (Units.val : Rˣ → R)
  symm := ⟨fun a b ⟨hne, u, hu⟩ ↦ ⟨hne.symm, -u, by rw [Units.val_neg, hu, neg_sub]⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional adjacency characterization for `unitaryCayleyGraph`. -/
@[simp]
theorem unitaryCayleyGraph_adj {R : Type*} [CommRing R] (a b : R) :
    (unitaryCayleyGraph R).Adj a b ↔ a ≠ b ∧ a - b ∈ Set.range (Units.val : Rˣ → R) :=
  Iff.rfl

/-- On a finite nontrivial commutative ring `R`, every vertex `g ∈ R` has degree `φ(R)` in
`unitaryCayleyGraph R`. -/
theorem unitaryCayleyGraph_degree_eq_ringTotient (R : Type*) [CommRing R] [Finite R]
    [Nontrivial R] (g : R) :
    let _ : Fintype R := Fintype.ofFinite R
    let _ := Classical.decRel (unitaryCayleyGraph R).Adj
    (unitaryCayleyGraph R).degree g = ringTotient R := by
  classical
  dsimp only
  let _ : Fintype R := Fintype.ofFinite R
  let _ : Fintype Rˣ := Fintype.ofFinite Rˣ
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ringTotient_def, Nat.card_eq_fintype_card]
  symm
  refine Finset.card_bij (fun (u : Rˣ) _ ↦ g - (u : R)) ?_ ?_ ?_
  · intro u _
    rw [SimpleGraph.mem_neighborFinset]
    refine ⟨?_, u, by ring⟩
    intro heq
    have hu0 : (u : R) = 0 := by
      calc
        (u : R) = g - (g - (u : R)) := by ring
        _ = g - g := by rw [← heq]
        _ = 0 := sub_self g
    exact u.ne_zero hu0
  · intro u₁ _ u₂ _ heq
    exact Units.ext (sub_right_inj.mp heq)
  · intro b hb
    rw [SimpleGraph.mem_neighborFinset] at hb
    rcases hb.2 with ⟨u, hu⟩
    refine ⟨u, Finset.mem_univ u, ?_⟩
    rw [hu]
    ring

/-- **First orthogonality relation (unitary Cayley graph walk-counting form)**:
`∑ g : R, c(g, R)^2 = ∑ g : R, deg_{G_R}(g) = |R| * φ(R)`. -/
theorem sum_ringRamanujanSum_sq_via_cayleyGraph (R : Type*) [CommRing R] [Finite R]
    [Nontrivial R] (hFrob : IsFrobeniusRing R) :
    let _ : Fintype R := Fintype.ofFinite R
    let _ := Classical.decRel (unitaryCayleyGraph R).Adj
    ∑ g : R, (ringRamanujanSum R g) ^ 2 =
      ∑ g : R, ((unitaryCayleyGraph R).degree g : ℤ) := by
  classical
  dsimp only
  let _ : Fintype R := Fintype.ofFinite R
  obtain ⟨n, hn, hAlg, ψ, hψ⟩ := (isFrobeniusRing_iff R).mp hFrob
  let _ : NeZero n := hn
  let _ : Algebra (ZMod n) R := hAlg
  have hℂ : ((∑ g : R, (ringRamanujanSum R g) ^ 2 : ℤ) : ℂ) =
      ((∑ g : R, ((unitaryCayleyGraph R).degree g : ℤ) : ℤ) : ℂ) := by
    push_cast
    have hterm : ∀ g : R, ((ringRamanujanSum R g : ℂ)) ^ 2 = (ramanujanSum ψ g) ^ 2 := fun g ↦ by
      rw [ramanujanSum_eq_ringRamanujanSum hψ g]
    simp_rw [hterm, unitaryCayleyGraph_degree_eq_ringTotient R]
    rw [sum_ramanujanSum_sq_via_supercharacter hψ, Finset.sum_const, Finset.card_univ,
      ← Nat.card_eq_fintype_card, nsmul_eq_mul]
  exact Int.cast_injective hℂ

/-- **First orthogonality relation (`prop:first_orthogonal`)**: for any finite commutative
Frobenius ring `R`, `∑ g : R, c(g, R)^2 = |R| * φ(R)`. -/
theorem sum_ringRamanujanSum_sq (R : Type*) [CommRing R] [Finite R] (hFrob : IsFrobeniusRing R) :
    let _ : Fintype R := Fintype.ofFinite R
    ∑ g : R, (ringRamanujanSum R g) ^ 2 = (Nat.card R : ℤ) * (ringTotient R : ℤ) := by
  dsimp only
  let _ : Fintype R := Fintype.ofFinite R
  obtain ⟨n, hn, hAlg, ψ, hψ⟩ := (isFrobeniusRing_iff R).mp hFrob
  let _ : NeZero n := hn
  let _ : Algebra (ZMod n) R := hAlg
  have hℂ : ((∑ g : R, (ringRamanujanSum R g) ^ 2 : ℤ) : ℂ) =
      (((Nat.card R : ℤ) * (ringTotient R : ℤ) : ℤ) : ℂ) := by
    push_cast
    have hterm : ∀ g : R, ((ringRamanujanSum R g : ℂ)) ^ 2 = (ramanujanSum ψ g) ^ 2 := fun g ↦ by
      rw [ramanujanSum_eq_ringRamanujanSum hψ g]
    simp_rw [hterm]
    exact sum_ramanujanSum_sq_via_supercharacter hψ
  exact Int.cast_injective hℂ

end FirstOrthogonality

/-! ### Kaplansky's Lemma and Second Orthogonality Relation (`prop:second_orthogonal`) -/

section SecondOrthogonality

/-- **Kaplansky's Lemma (`lem:kaplansky`)**: in any commutative ring `R`, if `r₁, r₂ : R` are not
associates (`¬ Associated r₁ r₂`), then `r₁ * a + r₂ * b ≠ 0` for all units `a, b : Rˣ`. -/
theorem kaplansky_nonassociate_unit_linear_comb_ne_zero {R : Type*} [CommRing R]
    {r₁ r₂ : R} (hne : ¬ Associated r₁ r₂) (a b : Rˣ) :
    r₁ * (a : R) + r₂ * (b : R) ≠ 0 := by
  intro h0
  apply hne
  refine ⟨-(a * b⁻¹), ?_⟩
  have h1 : r₂ * (b : R) = -(r₁ * (a : R)) := eq_neg_of_add_eq_zero_right h0
  calc
    r₁ * (-(a * b⁻¹) : Rˣ) = -(r₁ * (a : R)) * ((b⁻¹ : Rˣ) : R) := by
      rw [Units.val_neg, Units.val_mul]
      ring
    _ = (r₂ * (b : R)) * ((b⁻¹ : Rˣ) : R) := by rw [← h1]
    _ = r₂ * ((b * b⁻¹ : Rˣ) : R) := by rw [Units.val_mul]; ring
    _ = r₂ := by simp

/-- Identity `c_ψ(g * r, R) = |Stab_{Rˣ}(r)| * Ω_{K_r}(X_g)` relating scaled generalized
Ramanujan sums to dual superclass sums. -/
theorem ramanujanSum_mul_eq_card_stabilizer_mul_dualSuperclassSum {n : ℕ} [NeZero n]
    {R : Type*} [CommRing R] [Finite R] [Algebra (ZMod n) R]
    {ψ : R →ₗ[ZMod n] ZMod n} (hψ : IsNondegFunctional ψ) (r g : R) :
    ramanujanSum ψ (g * r) =
      (Nat.card (MulAction.stabilizer Rˣ r) : ℂ) *
        (unitSupercharacterTheory hψ).dualSuperclassSum
          ⟨MulAction.orbit Rˣ r,
            unitSupercharacterTheory_superclasses hψ ▸ orbit_mem_unitSuperclasses R r⟩
          ⟨(frobTwistChar ψ) '' MulAction.orbit Rˣ g,
            unitSupercharacterTheory_supercharBlocks hψ ▸
              image_orbit_mem_unitSupercharBlocks ψ g⟩ := by
  classical
  let _ : Fintype Rˣ := Fintype.ofFinite Rˣ
  let _ : Fintype (MulAction.orbit Rˣ r) := Fintype.ofFinite (MulAction.orbit Rˣ r)
  have hmem : frobTwistChar ψ g ∈ (frobTwistChar ψ) '' MulAction.orbit Rˣ g :=
    ⟨g, MulAction.mem_orbit_self g, rfl⟩
  rw [(unitSupercharacterTheory hψ).dualSuperclassSum_eq_of_mem
    (unitSupercharacterTheory_isDualConstant hψ) _ _ hmem, ramanujanSum_def]
  let f : Rˣ → MulAction.orbit Rˣ r := fun a ↦ ⟨a • r, ⟨a, rfl⟩⟩
  rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.univ) (g := f) (fun _ _ ↦ Finset.mem_univ _)]
  have hfib : ∀ y : MulAction.orbit Rˣ r,
      ∑ a ∈ Finset.univ.filter (fun a : Rˣ ↦ f a = y), frobTwistChar ψ (g * r) a.1 =
        (Nat.card (MulAction.stabilizer Rˣ r) : ℂ) * frobTwistChar ψ g y.1 := by
    intro y
    rcases y with ⟨_, a₀, rfl⟩
    have hconst : ∀ a ∈ Finset.univ.filter (fun a : Rˣ ↦ f a = ⟨a₀ • r, ⟨a₀, rfl⟩⟩),
        frobTwistChar ψ (g * r) a.1 = frobTwistChar ψ g (a₀ • r) := by
      intro a ha
      have hfa : a • r = a₀ • r := congrArg Subtype.val (Finset.mem_filter.mp ha).2
      simp only [frobTwistChar_apply, Units.smul_def, smul_eq_mul] at hfa ⊢
      congr 1
      calc
        g * r * (a : R) = g * ((a : R) * r) := by ring
        _ = g * ((a₀ : R) * r) := by rw [hfa]
    have hcard : (Finset.univ.filter (fun a : Rˣ ↦ f a = ⟨a₀ • r, ⟨a₀, rfl⟩⟩)).card =
        Nat.card (MulAction.stabilizer Rˣ r) := by
      rw [Nat.card_eq_fintype_card]
      refine Finset.card_bij (fun (a : Rˣ) (ha : a ∈ Finset.univ.filter
          (fun a : Rˣ ↦ f a = ⟨a₀ • r, ⟨a₀, rfl⟩⟩)) ↦
          (⟨a₀⁻¹ * a, by
            have hfa : a • r = a₀ • r := congrArg Subtype.val (Finset.mem_filter.mp ha).2
            rw [MulAction.mem_stabilizer_iff, mul_smul, hfa, inv_smul_smul]⟩ :
            MulAction.stabilizer Rˣ r)) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro a₁ _ a₂ _ h
        exact mul_left_cancel (congrArg Subtype.val h)
      · intro s _
        refine ⟨a₀ * s.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Subtype.ext ?_⟩, ?_⟩
        · dsimp only [f]
          rw [mul_smul, s.2]
        · ext; simp [← mul_assoc]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, hcard, nsmul_eq_mul]
  simp_rw [hfib, ← Finset.mul_sum]
  congr 1
  refine Finset.sum_bij (fun (y : MulAction.orbit Rˣ r) _ ↦ y.1) ?_ ?_ ?_ ?_
  · intro y _; exact (Set.Finite.mem_toFinset _).mpr y.2
  · intro _ _ _ _ h; exact Subtype.ext h
  · intro x hx
    exact ⟨⟨x, (Set.Finite.mem_toFinset _).mp hx⟩, Finset.mem_univ _, rfl⟩
  · intro _ _; rfl

/-- **Second orthogonality relation (supercharacter proof)**: if `r₁, r₂ : R` are not
associates in a finite commutative Frobenius ring `R`, then
`∑ g : R, c_ψ(r₁ * g, R) * c_ψ(r₂ * g, R) = 0`. -/
theorem sum_ramanujanSum_mul_via_supercharacter {n : ℕ} [NeZero n] {R : Type*} [CommRing R]
    [Finite R] [Algebra (ZMod n) R] {ψ : R →ₗ[ZMod n] ZMod n} (hψ : IsNondegFunctional ψ)
    {r₁ r₂ : R} (hne : ¬ Associated r₁ r₂) :
    let _ : Fintype R := Fintype.ofFinite R
    ∑ g : R, ramanujanSum ψ (r₁ * g) * ramanujanSum ψ (r₂ * g) = 0 := by
  classical
  dsimp only
  let _ : Fintype R := Fintype.ofFinite R
  let T := unitSupercharacterTheory hψ
  let _ : Fintype T.superclasses := Fintype.ofFinite T.superclasses
  let _ : Fintype T.supercharBlocks := Fintype.ofFinite T.supercharBlocks
  let K₁ : T.superclasses :=
    ⟨MulAction.orbit Rˣ r₁,
      unitSupercharacterTheory_superclasses hψ ▸ orbit_mem_unitSuperclasses R r₁⟩
  let K₂ : T.superclasses :=
    ⟨MulAction.orbit Rˣ r₂,
      unitSupercharacterTheory_superclasses hψ ▸ orbit_mem_unitSuperclasses R r₂⟩
  have hK_ne : K₁ ≠ K₂ := by
    intro heq
    have horb : MulAction.orbit Rˣ r₁ = MulAction.orbit Rˣ r₂ := congrArg Subtype.val heq
    have hmem : r₂ ∈ MulAction.orbit Rˣ r₁ := horb.symm ▸ MulAction.mem_orbit_self r₂
    obtain ⟨u, hu⟩ := hmem
    exact hne ⟨u, by simpa [Units.smul_def, mul_comm] using hu⟩
  have hblock_card : ∀ K : T.superclasses,
      Nat.card ((frobTwistChar ψ) '' K.1) = Nat.card K.1 := fun K ↦
    Nat.card_congr (Equiv.Set.image (frobTwistChar ψ) K.1 (frobTwistChar_injective hψ)).symm
  have horb_eq : ∀ K : T.superclasses, ∀ g ∈ K.1, MulAction.orbit Rˣ g = K.1 := by
    intro K g hg
    obtain ⟨_, _, huniq⟩ := T.isPartition_superclasses.2 g
    exact (huniq (MulAction.orbit Rˣ g)
      ⟨unitSupercharacterTheory_superclasses hψ ▸ orbit_mem_unitSuperclasses R g,
        MulAction.mem_orbit_self g⟩).trans (huniq K.1 ⟨K.2, hg⟩).symm
  have himg_mem : ∀ K : T.superclasses,
      (frobTwistChar ψ) '' K.1 ∈ T.supercharBlocks := by
    intro K
    obtain ⟨g₀, hg₀⟩ := Setoid.nonempty_of_mem_partition T.isPartition_superclasses K.2
    rw [← horb_eq K g₀ hg₀]
    exact unitSupercharacterTheory_supercharBlocks hψ ▸ image_orbit_mem_unitSupercharBlocks ψ g₀
  have hpart_sum : ∑ g : R, ramanujanSum ψ (r₁ * g) * ramanujanSum ψ (r₂ * g) =
      ∑ K : T.superclasses,
        ∑ g ∈ (Set.toFinite K.1).toFinset, ramanujanSum ψ (r₁ * g) * ramanujanSum ψ (r₂ * g) := by
    have hdisj : ∀ K ∈ (Finset.univ : Finset T.superclasses),
        ∀ L ∈ (Finset.univ : Finset T.superclasses), K ≠ L →
          Disjoint (Set.toFinite K.1).toFinset (Set.toFinite L.1).toFinset := by
      intro K _ L _ hne
      rw [Finset.disjoint_left]
      intro g hgK hgL
      rw [Set.Finite.mem_toFinset] at hgK hgL
      obtain ⟨_, _, huniq⟩ := T.isPartition_superclasses.2 g
      exact hne (Subtype.ext ((huniq K.1 ⟨K.2, hgK⟩).trans (huniq L.1 ⟨L.2, hgL⟩).symm))
    have hunion : Finset.univ.biUnion (fun K : T.superclasses ↦ (Set.toFinite K.1).toFinset) =
        Finset.univ := by
      ext g
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Set.Finite.mem_toFinset, iff_true]
      obtain ⟨K, ⟨hK, hgK⟩, _⟩ := T.isPartition_superclasses.2 g
      exact ⟨⟨K, hK⟩, hgK⟩
    rw [← hunion, Finset.sum_biUnion hdisj]
  have hinner : ∀ K : T.superclasses,
      ∑ g ∈ (Set.toFinite K.1).toFinset, ramanujanSum ψ (r₁ * g) * ramanujanSum ψ (r₂ * g) =
        (Nat.card (MulAction.stabilizer Rˣ r₁) : ℂ) *
          (Nat.card (MulAction.stabilizer Rˣ r₂) : ℂ) *
            ((Nat.card ((frobTwistChar ψ) '' K.1) : ℂ) *
              T.dualSuperclassSum K₁ ⟨(frobTwistChar ψ) '' K.1, himg_mem K⟩ *
              T.dualSuperclassSum K₂ ⟨(frobTwistChar ψ) '' K.1, himg_mem K⟩) := by
    intro K
    have hconst : ∀ g ∈ (Set.toFinite K.1).toFinset,
        ramanujanSum ψ (r₁ * g) * ramanujanSum ψ (r₂ * g) =
          (Nat.card (MulAction.stabilizer Rˣ r₁) : ℂ) *
            (Nat.card (MulAction.stabilizer Rˣ r₂) : ℂ) *
              (T.dualSuperclassSum K₁ ⟨(frobTwistChar ψ) '' K.1, himg_mem K⟩ *
                T.dualSuperclassSum K₂ ⟨(frobTwistChar ψ) '' K.1, himg_mem K⟩) := by
      intro g hg
      rw [Set.Finite.mem_toFinset] at hg
      have hblk : (⟨(frobTwistChar ψ) '' MulAction.orbit Rˣ g,
          unitSupercharacterTheory_supercharBlocks hψ ▸
            image_orbit_mem_unitSupercharBlocks ψ g⟩ : T.supercharBlocks) =
          ⟨(frobTwistChar ψ) '' K.1, himg_mem K⟩ := by
        ext1
        exact congrArg (Set.image (frobTwistChar ψ)) (horb_eq K g hg)
      rw [mul_comm r₁ g, mul_comm r₂ g,
        ramanujanSum_mul_eq_card_stabilizer_mul_dualSuperclassSum hψ r₁ g,
        ramanujanSum_mul_eq_card_stabilizer_mul_dualSuperclassSum hψ r₂ g, hblk]
      ring
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul,
      Set.Finite.card_toFinset, ← Nat.card_eq_fintype_card, hblock_card K]
    ring
  have hX_eq : ∀ X : T.supercharBlocks,
      let χ₀ := (Setoid.nonempty_of_mem_partition T.isPartition_supercharBlocks X.2).choose
      let g₀ := (frobTwistAddEquiv hψ).symm χ₀
      (frobTwistChar ψ) '' MulAction.orbit Rˣ g₀ = X.1 := by
    intro X
    dsimp only
    set χ₀ := (Setoid.nonempty_of_mem_partition T.isPartition_supercharBlocks X.2).choose
    have hχ₀ : χ₀ ∈ X.1 :=
      (Setoid.nonempty_of_mem_partition T.isPartition_supercharBlocks X.2).choose_spec
    set g₀ := (frobTwistAddEquiv hψ).symm χ₀
    have hg₀_mem : χ₀ ∈ (frobTwistChar ψ) '' MulAction.orbit Rˣ g₀ := by
      refine ⟨g₀, MulAction.mem_orbit_self g₀, ?_⟩
      rw [← frobTwistAddEquiv_apply hψ]
      exact (frobTwistAddEquiv hψ).apply_symm_apply χ₀
    obtain ⟨_, _, huniq⟩ := T.isPartition_supercharBlocks.2 χ₀
    exact (huniq _ ⟨unitSupercharacterTheory_supercharBlocks hψ ▸
      image_orbit_mem_unitSupercharBlocks ψ g₀, hg₀_mem⟩).trans (huniq X.1 ⟨X.2, hχ₀⟩).symm
  let eBlock : T.superclasses ≃ T.supercharBlocks :=
    { toFun := fun K ↦ ⟨(frobTwistChar ψ) '' K.1, himg_mem K⟩
      invFun := fun X ↦
        ⟨MulAction.orbit Rˣ ((frobTwistAddEquiv hψ).symm
            (Setoid.nonempty_of_mem_partition T.isPartition_supercharBlocks X.2).choose),
          unitSupercharacterTheory_superclasses hψ ▸ orbit_mem_unitSuperclasses R _⟩
      left_inv := fun K ↦ Subtype.ext (Set.image_injective.mpr (frobTwistChar_injective hψ)
        (hX_eq ⟨(frobTwistChar ψ) '' K.1, himg_mem K⟩))
      right_inv := fun X ↦ Subtype.ext (hX_eq X) }
  have horth := T.dual_orthogonality (unitSupercharacterTheory_isDualConstant hψ)
    (unitSupercharacterTheory_isSymmetric hψ) K₁ K₂
  rw [ite_eq_right hK_ne] at horth
  have hsum0 : ∑ X : T.supercharBlocks,
      (Nat.card X.1 : ℂ) * T.dualSuperclassSum K₁ X * T.dualSuperclassSum K₂ X = 0 := by
    have hpre : ((((Nat.card R : ℝ) *
        Real.sqrt ((Nat.card K₁.1 : ℝ) * (Nat.card K₂.1 : ℝ)))⁻¹ : ℝ) : ℂ) ≠ 0 := by
      refine Complex.ofReal_ne_zero.mpr
        (inv_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr Nat.card_pos.ne') ?_))
      exact (Real.sqrt_pos.mpr (mul_pos (Nat.cast_pos.mpr (T.card_superclass_pos K₁.2))
        (Nat.cast_pos.mpr (T.card_superclass_pos K₂.2)))).ne'
    exact (mul_eq_zero.mp horth).resolve_left hpre
  rw [hpart_sum]
  simp_rw [hinner]
  rw [← Finset.mul_sum, Fintype.sum_bijective eBlock eBlock.bijective
    (fun K : T.superclasses ↦
      (Nat.card ((frobTwistChar ψ) '' K.1) : ℂ) *
        T.dualSuperclassSum K₁ ⟨(frobTwistChar ψ) '' K.1, himg_mem K⟩ *
        T.dualSuperclassSum K₂ ⟨(frobTwistChar ψ) '' K.1, himg_mem K⟩)
    (fun X : T.supercharBlocks ↦
      (Nat.card X.1 : ℂ) * T.dualSuperclassSum K₁ X * T.dualSuperclassSum K₂ X)
    (fun _ ↦ rfl), hsum0, mul_zero]

/-- **Second orthogonality relation (direct character + Kaplansky proof)**:
expanding `c_ψ(r₁ * g, R) * c_ψ(r₂ * g, R)` and using `r₁ * a + r₂ * b ≠ 0`. -/
theorem sum_ramanujanSum_mul_direct {n : ℕ} [NeZero n] {R : Type*} [CommRing R]
    [Finite R] [Algebra (ZMod n) R] {ψ : R →ₗ[ZMod n] ZMod n} (hψ : IsNondegFunctional ψ)
    {r₁ r₂ : R} (hne : ¬ Associated r₁ r₂) :
    let _ : Fintype R := Fintype.ofFinite R
    ∑ g : R, ramanujanSum ψ (r₁ * g) * ramanujanSum ψ (r₂ * g) = 0 := by
  classical
  dsimp only
  let _ : Fintype R := Fintype.ofFinite R
  let _ : Fintype Rˣ := Fintype.ofFinite Rˣ
  have hprod : ∀ g : R, ramanujanSum ψ (r₁ * g) * ramanujanSum ψ (r₂ * g) =
      ∑ a : Rˣ, ∑ b : Rˣ,
        frobTwistChar ψ (r₁ * g) a.1 * frobTwistChar ψ (r₂ * g) b.1 := fun g ↦ by
    rw [ramanujanSum_def, ramanujanSum_def, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
  simp_rw [hprod]
  rw [Finset.sum_comm]
  conv_lhs =>
    enter [2, a]
    rw [Finset.sum_comm]
  have hinner : ∀ a b : Rˣ,
      ∑ g : R, frobTwistChar ψ (r₁ * g) a.1 * frobTwistChar ψ (r₂ * g) b.1 = 0 := by
    intro a b
    have hchar : ∀ g : R,
        frobTwistChar ψ (r₁ * g) a.1 * frobTwistChar ψ (r₂ * g) b.1 =
          frobTwistChar ψ (r₁ * a.1 + r₂ * b.1) g := by
      intro g
      simp only [frobTwistChar_apply, frobAddChar_apply, ← AddChar.map_add_eq_mul, ← map_add]
      congr 1
      exact congrArg ψ (by ring)
    simp_rw [hchar]
    rw [AddChar.sum_eq_ite]
    have hne0 : r₁ * (a : R) + r₂ * (b : R) ≠ 0 :=
      kaplansky_nonassociate_unit_linear_comb_ne_zero hne a b
    have hχ_ne : frobTwistChar ψ (r₁ * (a : R) + r₂ * (b : R)) ≠ 0 := fun h0 ↦
      hne0 ((frobTwistChar_injective hψ) (h0.trans (by ext g; simp)))
    exact ite_eq_right hχ_ne
  simp_rw [hinner]
  simp

/-- **Second orthogonality relation (`prop:second_orthogonal`)**: for any finite commutative
Frobenius ring `R` and non-associate elements `r₁, r₂ : R`,
`∑ g : R, c(r₁ * g, R) * c(r₂ * g, R) = 0`. -/
theorem sum_ringRamanujanSum_mul_eq_zero (R : Type*) [CommRing R] [Finite R]
    (hFrob : IsFrobeniusRing R) {r₁ r₂ : R} (hne : ¬ Associated r₁ r₂) :
    let _ : Fintype R := Fintype.ofFinite R
    ∑ g : R, ringRamanujanSum R (r₁ * g) * ringRamanujanSum R (r₂ * g) = 0 := by
  dsimp only
  let _ : Fintype R := Fintype.ofFinite R
  obtain ⟨n, hn, hAlg, ψ, hψ⟩ := (isFrobeniusRing_iff R).mp hFrob
  let _ : NeZero n := hn
  let _ : Algebra (ZMod n) R := hAlg
  have hℂ : ((∑ g : R, ringRamanujanSum R (r₁ * g) * ringRamanujanSum R (r₂ * g) : ℤ) : ℂ) = 0 := by
    push_cast
    have hterm : ∀ g : R,
        (ringRamanujanSum R (r₁ * g) : ℂ) * (ringRamanujanSum R (r₂ * g) : ℂ) =
          ramanujanSum ψ (r₁ * g) * ramanujanSum ψ (r₂ * g) := fun g ↦ by
      rw [ramanujanSum_eq_ringRamanujanSum hψ (r₁ * g),
        ramanujanSum_eq_ringRamanujanSum hψ (r₂ * g)]
    simp_rw [hterm]
    exact sum_ramanujanSum_mul_via_supercharacter hψ hne
  exact Int.cast_injective (hℂ.trans Int.cast_zero.symm)

end SecondOrthogonality

/-! ### Classical Ramanujan Orthogonality Relations (`Corollary` in Section 2.2) -/

section ClassicalOrthogonality

private theorem zmod_id_isNondegFunctional (k : ℕ) :
    IsNondegFunctional (LinearMap.id : ZMod k →ₗ[ZMod k] ZMod k) := by
  rw [isNondegFunctional_iff]
  intro I hI
  ext x
  simp only [Ideal.mem_bot]
  exact ⟨fun hx ↦ hI x hx, fun hx0 ↦ hx0 ▸ I.zero_mem⟩

private theorem zmod_isFrobeniusRing (k : ℕ) [NeZero k] :
    IsFrobeniusRing (ZMod k) := by
  rw [isFrobeniusRing_iff]
  exact ⟨k, inferInstance, inferInstance, LinearMap.id, zmod_id_isNondegFunctional k⟩

/-- `classicalRamanujanSum k m` depends only on `m` modulo `k`, and equals `c(m, ZMod k)`. -/
theorem classicalRamanujanSum_eq_ringRamanujanSum_zmod (k : ℕ) [NeZero k] (m : ℤ) :
    classicalRamanujanSum k m = (ringRamanujanSum (ZMod k) (m : ZMod k) : ℂ) := by
  rw [classicalRamanujanSum_eq_ramanujanSum_zmod,
    ramanujanSum_eq_ringRamanujanSum (zmod_id_isNondegFunctional k) (m : ZMod k)]

/-- **First classical Ramanujan orthogonality relation**: if `k` divides `n` (`k, n ≥ 1`), then
`∑ m ∈ Finset.Icc 1 n, c_k(m)^2 = φ(k) * n`. -/
theorem sum_classicalRamanujanSum_sq_of_dvd {k n : ℕ} [NeZero k] [NeZero n] (hk : k ∣ n) :
    ∑ m ∈ Finset.Icc 1 n, (classicalRamanujanSum k (m : ℤ)) ^ 2 =
      (Nat.totient k : ℂ) * (n : ℂ) := by
  obtain ⟨q, rfl⟩ := hk
  have hq : NeZero q := ⟨right_ne_zero_of_mul (NeZero.ne (k * q))⟩
  have hkpos : 0 < k := Nat.pos_of_ne_zero (NeZero.ne k)
  have hqpos : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hper : ∀ (t : ℕ) (r : ℕ),
      classicalRamanujanSum k ((t * k + r : ℕ) : ℤ) = classicalRamanujanSum k (r : ℤ) := by
    intro t r
    rw [classicalRamanujanSum_eq_ringRamanujanSum_zmod,
      classicalRamanujanSum_eq_ringRamanujanSum_zmod]
    push_cast
    simp
  have hsplit : ∑ m ∈ Finset.Icc 1 (k * q), (classicalRamanujanSum k (m : ℤ)) ^ 2 =
      ∑ t ∈ Finset.range q, ∑ r ∈ Finset.Icc 1 k,
        (classicalRamanujanSum k ((t * k + r : ℕ) : ℤ)) ^ 2 := by
    symm
    rw [← Finset.sum_product
      (f := fun p : ℕ × ℕ ↦ (classicalRamanujanSum k ((p.1 * k + p.2 : ℕ) : ℤ)) ^ 2)]
    symm
    refine Finset.sum_bij (M := ℂ) (s := Finset.Icc 1 (k * q))
      (t := Finset.range q ×ˢ Finset.Icc 1 k)
      (fun (m : ℕ) _ ↦ ((m - 1) / k, (m - 1) % k + 1)) ?_ ?_ ?_ ?_
    · intro m hm
      rcases Finset.mem_Icc.mp hm with ⟨hm1, hmkq⟩
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_Icc]
      refine ⟨(Nat.div_lt_iff_lt_mul hkpos).mpr
        (by rw [mul_comm k q] at hmkq; omega), ⟨by omega, ?_⟩⟩
      have hmod := Nat.mod_lt (m - 1) hkpos
      omega
    · intro m₁ hm₁ m₂ hm₂ heq
      rcases Finset.mem_Icc.mp hm₁ with ⟨hm₁1, _⟩
      rcases Finset.mem_Icc.mp hm₂ with ⟨hm₂1, _⟩
      have hdiv : (m₁ - 1) / k = (m₂ - 1) / k := congrArg Prod.fst heq
      have hmod : (m₁ - 1) % k = (m₂ - 1) % k := by
        have := congrArg Prod.snd heq
        omega
      have heq1 : m₁ - 1 = m₂ - 1 := by
        rw [← Nat.div_add_mod (m₁ - 1) k, ← Nat.div_add_mod (m₂ - 1) k, hdiv, hmod]
      omega
    · intro ⟨t, r⟩ htr
      rcases Finset.mem_product.mp htr with ⟨ht, hr⟩
      rw [Finset.mem_range] at ht
      rcases Finset.mem_Icc.mp hr with ⟨hr1, hrk⟩
      refine ⟨t * k + r, Finset.mem_Icc.mpr ⟨by omega, ?_⟩, Prod.ext ?_ ?_⟩
      · have htk : (t + 1) * k ≤ q * k := Nat.mul_le_mul_right k (Nat.succ_le_of_lt ht)
        nlinarith [mul_comm k q]
      · dsimp only
        have h1 : t * k + r - 1 = (r - 1) + k * t := by rw [mul_comm t k]; omega
        rw [h1, Nat.add_mul_div_left _ _ hkpos, Nat.div_eq_of_lt (by omega : r - 1 < k), zero_add]
      · dsimp only
        have h1 : t * k + r - 1 = (r - 1) + k * t := by rw [mul_comm t k]; omega
        rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega : r - 1 < k)]
        omega
    · intro m hm
      rcases Finset.mem_Icc.mp hm with ⟨hm1, _⟩
      have heq : ((m - 1) / k) * k + ((m - 1) % k + 1) = m := by
        have hdm := Nat.div_add_mod (m - 1) k
        rw [mul_comm ((m - 1) / k) k]
        omega
      rw [heq]
  rw [hsplit]
  simp_rw [hper]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hmod_sum : ∑ r ∈ Finset.Icc 1 k, (classicalRamanujanSum k (r : ℤ)) ^ 2 =
      ∑ x : ZMod k, (ringRamanujanSum (ZMod k) x : ℂ) ^ 2 := by
    simp_rw [classicalRamanujanSum_eq_ringRamanujanSum_zmod]
    refine Finset.sum_bij (M := ℂ) (s := Finset.Icc 1 k) (t := Finset.univ)
      (fun (r : ℕ) _ ↦ (r : ZMod k)) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro r₁ hr₁ r₂ hr₂ heq
      rcases Finset.mem_Icc.mp hr₁ with ⟨_, hr₁k⟩
      rcases Finset.mem_Icc.mp hr₂ with ⟨_, hr₂k⟩
      have hmod := congrArg ZMod.val heq
      rw [ZMod.val_natCast, ZMod.val_natCast] at hmod
      rcases lt_or_eq_of_le hr₁k with hlt1 | rfl
      · rcases lt_or_eq_of_le hr₂k with hlt2 | rfl
        · rwa [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hmod
        · rw [Nat.mod_eq_of_lt hlt1, Nat.mod_self] at hmod; omega
      · rcases lt_or_eq_of_le hr₂k with hlt2 | rfl
        · rw [Nat.mod_self, Nat.mod_eq_of_lt hlt2] at hmod; omega
        · rfl
    · intro x _
      by_cases hx0 : x.val = 0
      · refine ⟨k, Finset.mem_Icc.mpr ⟨hkpos, le_rfl⟩, ?_⟩
        rw [ZMod.natCast_self]
        exact ZMod.val_injective k (by simpa using hx0.symm)
      · refine ⟨x.val, Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hx0, (ZMod.val_lt x).le⟩,
          ZMod.natCast_zmod_val x⟩
    · intro _ _; simp
  have hfrob_sum : ∑ x : ZMod k, (ringRamanujanSum (ZMod k) x : ℂ) ^ 2 =
      (k : ℂ) * (Nat.totient k : ℂ) := by
    have hℤ := sum_ringRamanujanSum_sq (ZMod k) (zmod_isFrobeniusRing k)
    dsimp only at hℤ
    have hℂ := congrArg (Int.cast (R := ℂ)) hℤ
    push_cast at hℂ
    rw [Nat.card_eq_fintype_card, ZMod.card, ringTotient_def, Nat.card_eq_fintype_card,
      ZMod.card_units_eq_totient] at hℂ
    exact (Finset.sum_congr (by ext x; simp) fun _ _ ↦ rfl).trans hℂ
  rw [hmod_sum, hfrob_sum, Nat.cast_mul]
  ring

/-- Identity `c_p(m) = (φ(p) / φ(p * q)) * c(m * q, ZMod (p * q))` connecting a Ramanujan sum
modulo `p` to one modulo `p * q`. -/
theorem classicalRamanujanSum_eq_totient_div_mul_zmod (p q : ℕ) [NeZero p] [NeZero q] (m : ℤ) :
    classicalRamanujanSum p m =
      ((Nat.totient p : ℂ) / (Nat.totient (p * q) : ℂ)) *
        (ringRamanujanSum (ZMod (p * q)) ((m : ZMod (p * q)) * (q : ZMod (p * q))) : ℂ) := by
  have hpq : NeZero (p * q) := ⟨mul_ne_zero (NeZero.ne p) (NeZero.ne q)⟩
  let π : ZMod (p * q) →+* ZMod p := ZMod.castHom (dvd_mul_right p q) (ZMod p)
  have hπ_surj : Function.Surjective π := ZMod.castHom_surjective (dvd_mul_right p q)
  let f : (ZMod (p * q))ˣ →* (ZMod p)ˣ := Units.map π.toMonoidHom
  have hf_surj : Function.Surjective f := by
    let eQ : (ZMod (p * q) ⧸ RingHom.ker π) ≃+* ZMod p :=
      RingHom.quotientKerEquivOfSurjective hπ_surj
    have hq_surj := unitsMap_quotientMk_surjective (RingHom.ker π)
    intro u
    obtain ⟨a, ha⟩ := hq_surj ((Units.mapEquiv eQ.toMulEquiv).symm u)
    refine ⟨a, ?_⟩
    have ha' := congrArg (Units.mapEquiv eQ.toMulEquiv) ha
    simp only [MulEquiv.apply_symm_apply] at ha'
    ext
    have hval := congrArg Units.val ha'
    simpa [f, eQ] using hval
  have hfib_card : ∀ u : (ZMod p)ˣ,
      (Finset.univ.filter fun a : (ZMod (p * q))ˣ ↦ f a = u).card =
        Nat.totient (p * q) / Nat.totient p := by
    intro u
    obtain ⟨a₀, rfl⟩ := hf_surj u
    have hbij : (Finset.univ.filter fun a : (ZMod (p * q))ˣ ↦ f a = f a₀).card =
        Nat.card f.ker := by
      rw [Nat.card_eq_fintype_card]
      refine Finset.card_bij (fun (a : (ZMod (p * q))ˣ) (ha : a ∈ Finset.univ.filter
          fun a : (ZMod (p * q))ˣ ↦ f a = f a₀) ↦
          (⟨a₀⁻¹ * a, by
            rw [MonoidHom.mem_ker, map_mul, map_inv, (Finset.mem_filter.mp ha).2,
              inv_mul_cancel]⟩ : f.ker)) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro a₁ _ a₂ _ h; exact mul_left_cancel (congrArg Subtype.val h)
      · intro k _
        refine ⟨a₀ * k.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · rw [map_mul, k.2, mul_one]
        · ext; simp [← mul_assoc]
    have htot : Nat.totient (p * q) = Nat.totient p * Nat.card f.ker := by
      rw [← ZMod.card_units_eq_totient (p * q), ← ZMod.card_units_eq_totient p,
        ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
        ← Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective f hf_surj).toEquiv,
        ← Subgroup.index_eq_card]
      exact (Subgroup.index_mul_card f.ker).symm
    rw [hbij, htot,
      Nat.mul_div_cancel_left _ (Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne p)))]
  have hdvd_tot : Nat.totient p ∣ Nat.totient (p * q) :=
    Nat.totient_dvd_of_dvd (dvd_mul_right p q)
  have htot_p_ne : (Nat.totient p : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne p))).ne'
  have htot_pq_ne : (Nat.totient (p * q) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne (p * q)))).ne'
  have hsum_pq : (ringRamanujanSum (ZMod (p * q))
        ((m : ZMod (p * q)) * (q : ZMod (p * q))) : ℂ) =
      ∑ u : (ZMod p)ˣ,
        ((Nat.totient (p * q) / Nat.totient p : ℕ) : ℂ) *
          frobTwistChar (LinearMap.id : ZMod p →ₗ[ZMod p] ZMod p) (m : ZMod p) u.1 := by
    rw [← ramanujanSum_eq_ringRamanujanSum (zmod_id_isNondegFunctional (p * q)),
      ramanujanSum_def,
      ← Finset.sum_fiberwise_of_maps_to (t := Finset.univ) (g := f)
        (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    have hconst : ∀ a ∈ Finset.univ.filter (fun a : (ZMod (p * q))ˣ ↦ f a = u),
        frobTwistChar (LinearMap.id : ZMod (p * q) →ₗ[ZMod (p * q)] ZMod (p * q))
          ((m : ZMod (p * q)) * (q : ZMod (p * q))) a.1 =
        frobTwistChar (LinearMap.id : ZMod p →ₗ[ZMod p] ZMod p) (m : ZMod p) u.1 := by
      intro a ha
      have hfa : π a.1 = u.1 := congrArg Units.val (Finset.mem_filter.mp ha).2
      simp only [frobTwistChar_apply, frobAddChar_apply, LinearMap.id_coe, id_eq]
      obtain ⟨k, hk⟩ := ZMod.intCast_surjective a.1
      rw [← hk] at hfa ⊢
      have hπk : (k : ZMod p) = u.1 := by
        simpa [π] using hfa
      rw [← hπk, ← Int.cast_natCast q, ← Int.cast_mul, ← Int.cast_mul, zmodPrimAddChar_intCast]
      symm
      rw [← Int.cast_mul, zmodPrimAddChar_intCast]
      congr 1
      push_cast
      field_simp [Nat.cast_ne_zero.mpr (NeZero.ne p), Nat.cast_ne_zero.mpr (NeZero.ne q)]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, hfib_card u]
  have hdiv : ((Nat.totient p : ℂ) / (Nat.totient (p * q) : ℂ)) *
      ((Nat.totient (p * q) / Nat.totient p : ℕ) : ℂ) = 1 := by
    rw [Nat.cast_div hdvd_tot htot_p_ne]
    field_simp [htot_pq_ne, htot_p_ne]
  rw [hsum_pq, ← Finset.mul_sum, ← mul_assoc, hdiv, one_mul,
    classicalRamanujanSum_eq_ramanujanSum_zmod, ramanujanSum_def]

private theorem ringEquiv_ringRamanujanSum {R S : Type*} [CommRing R] [Finite R]
    [CommRing S] [Finite S] (e : R ≃+* S) (g : R) :
    ringRamanujanSum R g = ringRamanujanSum S (e g) := by
  rw [ringRamanujanSum_def, ringRamanujanSum_def]
  dsimp only
  let I : Ideal R := (Ideal.span ({g} : Set R)).annihilator
  let J : Ideal S := (Ideal.span ({e g} : Set S)).annihilator
  have hIJ : Ideal.map e.toRingHom I = J := by
    ext y
    rw [Ideal.mem_map_iff_of_surjective e.toRingHom e.surjective]
    simp only [I, J, Submodule.mem_annihilator_span_singleton, smul_eq_mul,
      RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]
    refine ⟨?_, fun hy ↦ ⟨e.symm y, ?_, e.apply_symm_apply y⟩⟩
    · rintro ⟨x, hx, rfl⟩
      rw [← map_mul, hx, map_zero]
    · apply e.injective
      rw [map_mul, e.apply_symm_apply, hy, map_zero]
  let e' : R ⧸ I ≃+* S ⧸ J := Ideal.quotientEquiv I J e hIJ.symm
  have : Finite (R ⧸ I) := Finite.of_surjective _ Ideal.Quotient.mk_surjective
  have : Finite (S ⧸ J) := Finite.of_surjective _ Ideal.Quotient.mk_surjective
  rw [ringEquiv_ringTotient e, ringEquiv_ringTotient e', ringEquiv_ringMobius e']

/-- **Second classical Ramanujan orthogonality relation**: for distinct positive integers
`p ≠ q`, `∑ m ∈ Finset.Icc 1 (p * q), c_p(m) * c_q(m) = 0`. -/
theorem sum_classicalRamanujanSum_mul_eq_zero {p q : ℕ} [NeZero p] [NeZero q] (hpq : p ≠ q) :
    ∑ m ∈ Finset.Icc 1 (p * q),
      classicalRamanujanSum p (m : ℤ) * classicalRamanujanSum q (m : ℤ) = 0 := by
  have hpq0 : NeZero (p * q) := ⟨mul_ne_zero (NeZero.ne p) (NeZero.ne q)⟩
  have hmul_comm : p * q = q * p := mul_comm p q
  have hterm : ∀ m : ℕ,
      classicalRamanujanSum p (m : ℤ) * classicalRamanujanSum q (m : ℤ) =
        ((Nat.totient p : ℂ) / (Nat.totient (p * q) : ℂ)) *
          ((Nat.totient q : ℂ) / (Nat.totient (p * q) : ℂ)) *
          ((ringRamanujanSum (ZMod (p * q)) ((q : ZMod (p * q)) * (m : ZMod (p * q))) : ℂ) *
            (ringRamanujanSum (ZMod (p * q)) ((p : ZMod (p * q)) * (m : ZMod (p * q))) : ℂ)) := by
    intro m
    rw [classicalRamanujanSum_eq_totient_div_mul_zmod p q m,
      classicalRamanujanSum_eq_totient_div_mul_zmod q p m]
    have hqp : (ringRamanujanSum (ZMod (q * p))
          (((m : ℤ) : ZMod (q * p)) * (p : ZMod (q * p))) : ℂ) =
        (ringRamanujanSum (ZMod (p * q))
          ((p : ZMod (p * q)) * (m : ZMod (p * q))) : ℂ) := by
      congr 1
      refine congrArg Int.cast ?_
      rw [ringEquiv_ringRamanujanSum (ZMod.ringEquivCongr hmul_comm.symm)]
      congr 1
      simp only [map_mul, map_natCast, Int.cast_natCast, mul_comm]
    have htot_qp : Nat.totient (q * p) = Nat.totient (p * q) := by rw [hmul_comm]
    rw [htot_qp, hqp]
    push_cast
    rw [mul_comm ((m : ZMod (p * q))) (q : ZMod (p * q))]
    ring
  simp_rw [hterm, ← Finset.mul_sum]
  have hmod_sum :
      ∑ m ∈ Finset.Icc 1 (p * q),
        ((ringRamanujanSum (ZMod (p * q)) ((q : ZMod (p * q)) * (m : ZMod (p * q))) : ℂ) *
          (ringRamanujanSum (ZMod (p * q)) ((p : ZMod (p * q)) * (m : ZMod (p * q))) : ℂ)) =
      ∑ x : ZMod (p * q),
        ((ringRamanujanSum (ZMod (p * q)) ((q : ZMod (p * q)) * x) : ℂ) *
          (ringRamanujanSum (ZMod (p * q)) ((p : ZMod (p * q)) * x) : ℂ)) := by
    refine Finset.sum_bij (fun (m : ℕ) _ ↦ (m : ZMod (p * q))) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro m₁ hm₁ m₂ hm₂ heq
      rcases Finset.mem_Icc.mp hm₁ with ⟨_, hm₁le⟩
      rcases Finset.mem_Icc.mp hm₂ with ⟨_, hm₂le⟩
      have hmod := congrArg ZMod.val heq
      rw [ZMod.val_natCast, ZMod.val_natCast] at hmod
      rcases lt_or_eq_of_le hm₁le with hlt1 | rfl
      · rcases lt_or_eq_of_le hm₂le with hlt2 | rfl
        · rwa [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hmod
        · rw [Nat.mod_eq_of_lt hlt1, Nat.mod_self] at hmod; omega
      · rcases lt_or_eq_of_le hm₂le with hlt2 | rfl
        · rw [Nat.mod_self, Nat.mod_eq_of_lt hlt2] at hmod; omega
        · rfl
    · intro x _
      by_cases hx0 : x.val = 0
      · refine ⟨p * q, Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero (NeZero.ne (p * q)), le_rfl⟩, ?_⟩
        rw [ZMod.natCast_self]
        exact ZMod.val_injective (p * q) (by simpa using hx0.symm)
      · refine ⟨x.val, Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hx0, (ZMod.val_lt x).le⟩,
          ZMod.natCast_zmod_val x⟩
    · intro _ _; rfl
  have hnonassoc : ¬ Associated (q : ZMod (p * q)) (p : ZMod (p * q)) := by
    intro hassoc
    obtain ⟨u, hu⟩ := hassoc
    have hu' : (p : ZMod (p * q)) * ((u⁻¹ : (ZMod (p * q))ˣ) : ZMod (p * q)) =
        (q : ZMod (p * q)) := by
      calc
        (p : ZMod (p * q)) * ((u⁻¹ : (ZMod (p * q))ˣ) : ZMod (p * q)) =
            ((q : ZMod (p * q)) * (u : ZMod (p * q))) *
              ((u⁻¹ : (ZMod (p * q))ˣ) : ZMod (p * q)) := by
          rw [hu]
        _ = (q : ZMod (p * q)) * ((u * u⁻¹ : (ZMod (p * q))ˣ) : ZMod (p * q)) := by
          rw [Units.val_mul]; ring
        _ = (q : ZMod (p * q)) := by simp
    have hq_dvd_p : q ∣ p := by
      have hval := congrArg ZMod.val hu
      rw [ZMod.val_mul, ZMod.val_natCast, ZMod.val_natCast] at hval
      have hdvd1 : q ∣ (q % (p * q)) * u.1.val :=
        dvd_mul_of_dvd_left (Nat.dvd_mod_iff (dvd_mul_left q p) |>.mpr (dvd_refl q)) _
      have hdvd_mod : q ∣ ((q % (p * q)) * u.1.val) % (p * q) :=
        (Nat.dvd_mod_iff (dvd_mul_left q p)).mpr hdvd1
      rw [hval] at hdvd_mod
      exact (Nat.dvd_mod_iff (dvd_mul_left q p)).mp hdvd_mod
    have hp_dvd_q : p ∣ q := by
      have hval := congrArg ZMod.val hu'
      rw [ZMod.val_mul, ZMod.val_natCast, ZMod.val_natCast] at hval
      have hdvd1 : p ∣ (p % (p * q)) * (u⁻¹).1.val :=
        dvd_mul_of_dvd_left (Nat.dvd_mod_iff (dvd_mul_right p q) |>.mpr (dvd_refl p)) _
      have hdvd_mod : p ∣ ((p % (p * q)) * (u⁻¹).1.val) % (p * q) :=
        (Nat.dvd_mod_iff (dvd_mul_right p q)).mpr hdvd1
      rw [hval] at hdvd_mod
      exact (Nat.dvd_mod_iff (dvd_mul_right p q)).mp hdvd_mod
    exact hpq (Nat.dvd_antisymm hp_dvd_q hq_dvd_p)
  have hsum0 := sum_ringRamanujanSum_mul_eq_zero (ZMod (p * q)) (zmod_isFrobeniusRing (p * q))
    hnonassoc
  have hsum0_ℂ :
      ∑ x : ZMod (p * q),
        ((ringRamanujanSum (ZMod (p * q)) ((q : ZMod (p * q)) * x) : ℂ) *
          (ringRamanujanSum (ZMod (p * q)) ((p : ZMod (p * q)) * x) : ℂ)) = 0 := by
    have hℂ := congrArg (Int.cast (R := ℂ)) hsum0
    push_cast at hℂ
    convert hℂ
  rw [hmod_sum, hsum0_ℂ, mul_zero]

end ClassicalOrthogonality

end Papers.arxiv_2609_30407
