module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arthur F. Ramos, David Barros Hulak, Ruy J.
   G. B. de Queiroz, "Pair-Trace Absorption Certificates for Regular Induced Subgraphs",
   arXiv:2604.23882, https://arxiv.org/abs/2604.23882. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_23882.Defs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Tails and Exact Quotient Obstructions

This module formalizes the affine lifting criterion and exact complement-difference obstruction
calculus from Sections 5 and 6 of Ramos, Hulak, and de Queiroz, *Pair-Trace Absorption
Certificates for Regular Induced Subgraphs* (`arXiv:2604.23882`), under standard Lean axioms:

- Lemma 5.1 (`lem:affine-lift`): `affine_lift_criterion` and `affine_lift_criterion_zmod`.
- Proposition 6.1 (`prop:complement-difference`): `IsComplementOrbitTransversal`,
  `exists_complementOrbitTransversal`, `tailCount_eq_const_add_sum_compl_diff`,
  `exact_complement_difference`, and `exact_complement_difference_mod`.
- Corollary 6.2 (`cor:next-bit`): `IsConstantMod`, `isConstantMod_iff_quotMk_eq_zero`,
  `nextBitObstructionOf`, `nextBitObstruction_indep`, and `nextBitObstruction_eq_zero_iff`.
- Corollary 6.3 (`cor:oriented-divisibility`): `oriented_orbit_divisibility`.
- Example 6.4 (`ex:sums-fail`): `sumsFailGraph` and `example_complement_sums_fail`.
- Corollary 6.5 (`cor:affine-obstruction`): `affine_dyadic_obstruction`.
-/

namespace Papers.arxiv_2604_23882

public section

variable {V : Type*}

/-! ### Affine lift criterion -/

/-- Affine lift criterion: given a top-bit label `b` for a `q`-modular witness `A` and a subset
`W ⊆ A` with deletion tail `R = A \ W`, the subset `W` is `2q`-modular if and only if
`v ↦ ρ_R(v) - q · b(v)` is constant modulo `2q` on `W`. -/
theorem affine_lift_criterion [DecidableEq V] {G : SimpleGraph V} {q d : ℕ} {A W : Finset V}
    {b : V → ZMod 2} (hWA : W ⊆ A) (hb : IsTopBitLabel G q A d b) :
    IsModular G (2 * q) W ↔
      ∀ u ∈ W, ∀ v ∈ W,
        ((tailCount G (A \ W) u : ℤ) - (q : ℤ) * (b u).val) ≡
          ((tailCount G (A \ W) v : ℤ) - (q : ℤ) * (b v).val) [ZMOD (2 * q : ℤ)] := by
  have hdeg : ∀ v ∈ W,
      (inducedDeg G W v : ℤ) ≡
        (d : ℤ) - ((tailCount G (A \ W) v : ℤ) - (q : ℤ) * (b v).val) [ZMOD (2 * q : ℤ)] := by
    intro v hv
    have hadd : (inducedDeg G W v : ℤ) + (tailCount G (A \ W) v : ℤ) = (inducedDeg G A v : ℤ) := by
      exact_mod_cast inducedDeg_add_tailCount G hWA v
    have htop : (inducedDeg G A v : ℤ) ≡ (d : ℤ) + (q : ℤ) * (b v).val [ZMOD (2 * q : ℤ)] := by
      rw [isTopBitLabel_def] at hb
      exact_mod_cast hb v (hWA hv)
    have hsub : (inducedDeg G W v : ℤ) = (inducedDeg G A v : ℤ) - (tailCount G (A \ W) v : ℤ) := by
      linarith
    rw [hsub]
    have h1 := htop.sub_right (tailCount G (A \ W) v : ℤ)
    have hring : (d : ℤ) + (q : ℤ) * (b v).val - (tailCount G (A \ W) v : ℤ) =
        (d : ℤ) - ((tailCount G (A \ W) v : ℤ) - (q : ℤ) * (b v).val) := by ring
    rwa [hring] at h1
  rw [isModular_iff]
  constructor
  · intro hW u hu v hv
    have huv : (inducedDeg G W u : ℤ) ≡ (inducedDeg G W v : ℤ) [ZMOD (2 * q : ℤ)] := by
      exact_mod_cast hW u hu v hv
    have h1 := ((hdeg u hu).symm.trans huv).trans (hdeg v hv)
    have h2 := (Int.ModEq.refl (d : ℤ)).sub h1
    have hl : (d : ℤ) - ((d : ℤ) - ((tailCount G (A \ W) u : ℤ) - (q : ℤ) * (b u).val)) =
        (tailCount G (A \ W) u : ℤ) - (q : ℤ) * (b u).val := by ring
    have hr : (d : ℤ) - ((d : ℤ) - ((tailCount G (A \ W) v : ℤ) - (q : ℤ) * (b v).val)) =
        (tailCount G (A \ W) v : ℤ) - (q : ℤ) * (b v).val := by ring
    rwa [hl, hr] at h2
  · intro hconst u hu v hv
    have h1 := (Int.ModEq.refl (d : ℤ)).sub (hconst u hu v hv)
    have h2 : (inducedDeg G W u : ℤ) ≡ (inducedDeg G W v : ℤ) [ZMOD (2 * q : ℤ)] :=
      ((hdeg u hu).trans h1).trans (hdeg v hv).symm
    exact_mod_cast h2

/-- `ZMod (2 * q)` formulation of the affine lift criterion. -/
theorem affine_lift_criterion_zmod [DecidableEq V] {G : SimpleGraph V} {q d : ℕ} {A W : Finset V}
    {b : V → ZMod 2} (hWA : W ⊆ A) (hb : IsTopBitLabel G q A d b) :
    IsModular G (2 * q) W ↔
      ∃ c : ZMod (2 * q), ∀ v ∈ W,
        ((tailCount G (A \ W) v : ZMod (2 * q)) -
          (q : ZMod (2 * q)) * ((b v).val : ZMod (2 * q))) = c := by
  rw [affine_lift_criterion hWA hb]
  have hcast : ∀ v : V,
      (((tailCount G (A \ W) v : ℤ) - (q : ℤ) * (b v).val : ℤ) : ZMod (2 * q)) =
        (tailCount G (A \ W) v : ZMod (2 * q)) -
          (q : ZMod (2 * q)) * ((b v).val : ZMod (2 * q)) := by
    intro v
    push_cast
    rfl
  constructor
  · intro h
    by_cases hW : W.Nonempty
    · rcases hW with ⟨u₀, hu₀⟩
      refine ⟨(tailCount G (A \ W) u₀ : ZMod (2 * q)) -
        (q : ZMod (2 * q)) * ((b u₀).val : ZMod (2 * q)), fun v hv => ?_⟩
      rw [← hcast v, ← hcast u₀, ZMod.intCast_eq_intCast_iff]
      exact_mod_cast h v hv u₀ hu₀
    · rw [Finset.not_nonempty_iff_eq_empty] at hW
      subst hW
      exact ⟨0, fun _ hv => absurd hv (Finset.notMem_empty _)⟩
  · rintro ⟨c, hc⟩ u hu v hv
    have heq : (((tailCount G (A \ W) u : ℤ) - (q : ℤ) * (b u).val : ℤ) : ZMod (2 * q)) =
        (((tailCount G (A \ W) v : ℤ) - (q : ℤ) * (b v).val : ℤ) : ZMod (2 * q)) := by
      rw [hcast u, hcast v, hc u hu, hc v hv]
    exact_mod_cast (ZMod.intCast_eq_intCast_iff _ _ (2 * q)).mp heq

/-! ### Complement-orbit transversals and exact complement-difference formula -/

/-- A finset `T` of subsets of `U` is a complement-orbit transversal if it selects exactly one
representative from each non-constant complement orbit `{B, U \ B}`. -/
structure IsComplementOrbitTransversal {U : Type*} [Fintype U] [DecidableEq U]
    (T : Finset (Finset U)) : Prop where
  /-- No representative in `T` is empty or the whole set `U`. -/
  ne_empty_ne_univ : ∀ B ∈ T, B ≠ ∅ ∧ B ≠ Finset.univ
  /-- No two representatives in `T` are complements of each other. -/
  compl_notMem : ∀ B ∈ T, Bᶜ ∉ T
  /-- Every non-constant subset of `U` lies in `T` or has its complement in `T`. -/
  mem_or_compl_mem : ∀ B : Finset U, B ≠ ∅ → B ≠ Finset.univ → B ∈ T ∨ Bᶜ ∈ T

lemma isComplementOrbitTransversal_iff {U : Type*} [Fintype U] [DecidableEq U]
    (T : Finset (Finset U)) :
    IsComplementOrbitTransversal T ↔
      (∀ B ∈ T, B ≠ ∅ ∧ B ≠ Finset.univ) ∧
      (∀ B ∈ T, Bᶜ ∉ T) ∧
      (∀ B : Finset U, B ≠ ∅ → B ≠ Finset.univ → B ∈ T ∨ Bᶜ ∈ T) := by
  constructor
  · intro h
    exact ⟨h.ne_empty_ne_univ, h.compl_notMem, h.mem_or_compl_mem⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, h3⟩

/-- Every finite type admits a complement-orbit transversal. -/
theorem exists_complementOrbitTransversal (U : Type*) [Fintype U] [DecidableEq U] :
    ∃ T : Finset (Finset U), IsComplementOrbitTransversal T := by
  by_cases hU : Nonempty U
  · rcases hU with ⟨u₀⟩
    refine ⟨Finset.univ.filter (fun B : Finset U => u₀ ∈ B ∧ B ≠ Finset.univ), ?_, ?_, ?_⟩
    · intro B hB
      rw [Finset.mem_filter] at hB
      refine ⟨?_, hB.2.2⟩
      intro hEmpty
      rw [hEmpty] at hB
      exact Finset.notMem_empty u₀ hB.2.1
    · intro B hB hBc
      rw [Finset.mem_filter] at hB hBc
      exact (Finset.mem_compl.mp hBc.2.1) hB.2.1
    · intro B _ hBuniv
      by_cases hu₀ : u₀ ∈ B
      · left
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu₀, hBuniv⟩
      · right
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_compl.mpr hu₀, ?_⟩
        intro hBc
        have hBempty : B = ∅ := by
          have := congrArg compl hBc
          simpa using this
        exact ‹B ≠ ∅› hBempty
  · refine ⟨∅, ?_, ?_, ?_⟩
    · intro B hB
      exact absurd hB (Finset.notMem_empty _)
    · intro B hB
      exact absurd hB (Finset.notMem_empty _)
    · intro B hBempty _
      have hempty : B = ∅ := by
        ext u
        exact False.elim (hU ⟨u⟩)
      exact absurd hempty hBempty

private lemma sum_finset_eq_empty_add_univ_add_transversal {U : Type*} [Fintype U] [DecidableEq U]
    {M : Type*} [AddCommMonoid M] (hU : Nonempty U) {T : Finset (Finset U)}
    (hT : IsComplementOrbitTransversal T) (f : Finset U → M) :
    ∑ B : Finset U, f B = f ∅ + f Finset.univ + ∑ B ∈ T, (f B + f Bᶜ) := by
  have hne : (∅ : Finset U) ≠ Finset.univ := by
    rcases hU with ⟨u₀⟩
    intro h
    have : u₀ ∈ (∅ : Finset U) := h ▸ Finset.mem_univ u₀
    exact Finset.notMem_empty u₀ this
  have hdisjT : Disjoint T (T.image compl) := by
    rw [Finset.disjoint_left]
    intro B hBT hBim
    rcases Finset.mem_image.mp hBim with ⟨C, hCT, rfl⟩
    exact hT.compl_notMem C hCT hBT
  have hdisjC : Disjoint ({∅, Finset.univ} : Finset (Finset U)) (T ∪ T.image compl) := by
    rw [Finset.disjoint_left]
    intro B hB1 hB2
    rw [Finset.mem_insert, Finset.mem_singleton] at hB1
    rw [Finset.mem_union] at hB2
    rcases hB2 with hBT | hBim
    · rcases hT.ne_empty_ne_univ B hBT with ⟨h1, h2⟩
      rcases hB1 with rfl | rfl
      · exact h1 rfl
      · exact h2 rfl
    · rcases Finset.mem_image.mp hBim with ⟨C, hCT, rfl⟩
      rcases hT.ne_empty_ne_univ C hCT with ⟨h1, h2⟩
      rcases hB1 with h | h
      · apply h2
        have := congrArg compl h
        simpa using this
      · apply h1
        have := congrArg compl h
        simpa using this
  have huniv : (Finset.univ : Finset (Finset U)) =
      ({∅, Finset.univ} : Finset (Finset U)) ∪ (T ∪ T.image compl) := by
    ext B
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_image, true_iff]
    by_cases h1 : B = ∅
    · exact Or.inl (Or.inl h1)
    · by_cases h2 : B = Finset.univ
      · exact Or.inl (Or.inr h2)
      · rcases hT.mem_or_compl_mem B h1 h2 with hBT | hBcT
        · exact Or.inr (Or.inl hBT)
        · exact Or.inr (Or.inr ⟨Bᶜ, hBcT, compl_compl B⟩)
  rw [huniv, Finset.sum_union hdisjC, Finset.sum_pair hne, Finset.sum_union hdisjT,
    Finset.sum_image (fun A _ B _ h => compl_injective h), Finset.sum_add_distrib]

private lemma tailCount_cast_eq_const_add_sum_compl_diff (R_ring : Type*) [CommRing R_ring]
    [DecidableEq V] {G : SimpleGraph V} {U R : Finset V} {T : Finset (Finset U)}
    (hT : IsComplementOrbitTransversal T) (u : U) :
    (tailCount G R u.1 : R_ring) =
      ((traceMultiplicity G U R Finset.univ : R_ring) +
        ∑ B ∈ T, (traceMultiplicity G U R Bᶜ : R_ring)) +
      ∑ B ∈ T, ((traceMultiplicity G U R B : R_ring) -
        (traceMultiplicity G U R Bᶜ : R_ring)) * indicatorVec R_ring B u := by
  rw [tailCount_cast_eq_sum_traceMultiplicity R_ring G U R u,
    sum_finset_eq_empty_add_univ_add_transversal ⟨u⟩ hT]
  simp only [indicatorVec_empty, Pi.zero_apply, mul_zero, zero_add, indicatorVec_univ, mul_one]
  have hterm : ∀ B ∈ T,
      (traceMultiplicity G U R B : R_ring) * indicatorVec R_ring B u +
        (traceMultiplicity G U R Bᶜ : R_ring) * indicatorVec R_ring Bᶜ u =
      (traceMultiplicity G U R Bᶜ : R_ring) +
        ((traceMultiplicity G U R B : R_ring) - (traceMultiplicity G U R Bᶜ : R_ring)) *
          indicatorVec R_ring B u := by
    intro B _
    rw [indicatorVec_compl R_ring B]
    simp only [Pi.sub_apply]
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, add_assoc]

/-- Lifted complement-difference identity in `ℤ` with explicit constant shift
`n_univ + ∑_{B ∈ T} n_{Bᶜ}`. -/
theorem tailCount_eq_const_add_sum_compl_diff [DecidableEq V] {G : SimpleGraph V}
    {U R : Finset V} {T : Finset (Finset U)} (hT : IsComplementOrbitTransversal T) (u : U) :
    (tailCount G R u.1 : ℤ) =
      ((traceMultiplicity G U R Finset.univ : ℤ) +
        ∑ B ∈ T, (traceMultiplicity G U R Bᶜ : ℤ)) +
      ∑ B ∈ T, ((traceMultiplicity G U R B : ℤ) - (traceMultiplicity G U R Bᶜ : ℤ)) *
        indicatorVec ℤ B u :=
  tailCount_cast_eq_const_add_sum_compl_diff ℤ hT u

private lemma exact_complement_difference_ring (R_ring : Type*) [CommRing R_ring]
    [DecidableEq V] {G : SimpleGraph V} {U R : Finset V} {T : Finset (Finset U)}
    (hT : IsComplementOrbitTransversal T) :
    quotMk R_ring U (fun u : U => (tailCount G R u.1 : R_ring)) =
      ∑ B ∈ T, ((traceMultiplicity G U R B : R_ring) -
        (traceMultiplicity G U R Bᶜ : R_ring)) •
          quotMk R_ring U (indicatorVec R_ring B) := by
  have hfn : (fun u : U => (tailCount G R u.1 : R_ring)) =
      (fun _ : U => (traceMultiplicity G U R Finset.univ : R_ring) +
        ∑ B ∈ T, (traceMultiplicity G U R Bᶜ : R_ring)) +
      ∑ B ∈ T, ((traceMultiplicity G U R B : R_ring) -
        (traceMultiplicity G U R Bᶜ : R_ring)) • indicatorVec R_ring B := by
    ext u
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact tailCount_cast_eq_const_add_sum_compl_diff R_ring hT u
  rw [hfn, map_add, quotMk_const, zero_add, map_sum]
  refine Finset.sum_congr rfl fun B _ => ?_
  rw [map_smul]

/-- Exact complement-difference formula in `ℤ^U / ⟨1_U⟩`. -/
theorem exact_complement_difference [DecidableEq V] {G : SimpleGraph V} {U R : Finset V}
    {T : Finset (Finset U)} (hT : IsComplementOrbitTransversal T) :
    quotMk ℤ U (fun u : U => (tailCount G R u.1 : ℤ)) =
      ∑ B ∈ T, ((traceMultiplicity G U R B : ℤ) - (traceMultiplicity G U R Bᶜ : ℤ)) •
        quotMk ℤ U (indicatorVec ℤ B) :=
  exact_complement_difference_ring ℤ hT

/-- Exact complement-difference formula reduced modulo `2 ^ s` in `(ZMod (2 ^ s))^U / ⟨1_U⟩`. -/
theorem exact_complement_difference_mod [DecidableEq V] {G : SimpleGraph V} {U R : Finset V}
    {T : Finset (Finset U)} (hT : IsComplementOrbitTransversal T) (s : ℕ) :
    quotMk (ZMod (2 ^ s)) U (fun u : U => (tailCount G R u.1 : ZMod (2 ^ s))) =
      ∑ B ∈ T, (((traceMultiplicity G U R B : ℤ) -
          (traceMultiplicity G U R Bᶜ : ℤ) : ℤ) : ZMod (2 ^ s)) •
        quotMk (ZMod (2 ^ s)) U (indicatorVec (ZMod (2 ^ s)) B) := by
  rw [exact_complement_difference_ring (ZMod (2 ^ s)) hT]
  refine Finset.sum_congr rfl fun B _ => ?_
  push_cast
  rfl

/-! ### Exact next-bit obstruction and oriented orbit divisibility -/

/-- A function `f : U → ℤ` is constant modulo `M` if there exists `c : ℤ` such that
`M ∣ (f u - c)` for all `u : U`. -/
def IsConstantMod {U : Type*} (f : U → ℤ) (M : ℕ) : Prop :=
  ∃ c : ℤ, ∀ u : U, (M : ℤ) ∣ (f u - c)

lemma isConstantMod_def {U : Type*} (f : U → ℤ) (M : ℕ) :
    IsConstantMod f M = ∃ c : ℤ, ∀ u : U, (M : ℤ) ∣ (f u - c) := by
  rfl

lemma isConstantMod_iff {U : Type*} (f : U → ℤ) (M : ℕ) :
    IsConstantMod f M ↔ ∃ c : ℤ, ∀ u : U, (M : ℤ) ∣ (f u - c) := by
  rfl

lemma isConstantMod_iff_quotMk_zmod_eq_zero {U : Type*} (f : U → ℤ) (M : ℕ) :
    IsConstantMod f M ↔ quotMk (ZMod M) U (fun u => (f u : ZMod M)) = 0 := by
  rw [isConstantMod_iff, quotMk_eq_zero_iff]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨(c : ZMod M), fun u => ?_⟩
    rw [← sub_eq_zero]
    have h0 : ((f u - c : ℤ) : ZMod M) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd (f u - c) M).mpr (hc u)
    simpa [Int.cast_sub] using h0
  · rintro ⟨c, hc⟩
    cases M with
    | zero =>
      let c₀ : ℤ := c
      refine ⟨c₀, fun u => ?_⟩
      have hu : f u = c₀ := hc u
      rw [hu, sub_self]
      exact dvd_zero _
    | succ n =>
      refine ⟨(c.val : ℤ), fun u => ?_⟩
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [ZMod.natCast_zmod_val, hc u, sub_self]

/-- Constancy of `ρ_R` modulo `2 ^ m` on `U` is equivalent to vanishing of its quotient class in
`(ZMod (2 ^ m))^U / ⟨1_U⟩`. -/
theorem isConstantMod_iff_quotMk_eq_zero {G : SimpleGraph V} {U R : Finset V} (m : ℕ) :
    IsConstantMod (fun u : U => (tailCount G R u.1 : ℤ)) (2 ^ m) ↔
      quotMk (ZMod (2 ^ m)) U (fun u : U => (tailCount G R u.1 : ZMod (2 ^ m))) = 0 := by
  simpa using isConstantMod_iff_quotMk_zmod_eq_zero
    (fun u : U => (tailCount G R u.1 : ℤ)) (2 ^ m)

/-- The next-bit obstruction class `Θ_m(R, U) ∈ (ZMod 2)^U / ⟨1_U⟩` computed relative to a constant
shift `c : ℤ`. -/
noncomputable def nextBitObstructionOf (G : SimpleGraph V) (R U : Finset V) (m : ℕ) (c : ℤ) :
    QuotConst (ZMod 2) U :=
  quotMk (ZMod 2) U (fun u : U => (((tailCount G R u.1 : ℤ) - c) / (2 ^ m : ℤ) : ZMod 2))

lemma nextBitObstructionOf_def (G : SimpleGraph V) (R U : Finset V) (m : ℕ) (c : ℤ) :
    nextBitObstructionOf G R U m c =
      quotMk (ZMod 2) U
        (fun u : U => (((tailCount G R u.1 : ℤ) - c) / (2 ^ m : ℤ) : ZMod 2)) := by
  rfl

/-- Independence of the next-bit obstruction class `Θ_m(R, U)` from the choice of shift `c`. -/
theorem nextBitObstruction_indep {G : SimpleGraph V} {R U : Finset V} {m : ℕ} {c₁ c₂ : ℤ}
    (h1 : ∀ u : U, (2 ^ m : ℤ) ∣ ((tailCount G R u.1 : ℤ) - c₁))
    (h2 : ∀ u : U, (2 ^ m : ℤ) ∣ ((tailCount G R u.1 : ℤ) - c₂)) :
    nextBitObstructionOf G R U m c₁ = nextBitObstructionOf G R U m c₂ := by
  rw [nextBitObstructionOf_def, nextBitObstructionOf_def, quotMk_eq_iff]
  by_cases hU : Nonempty U
  · rcases hU with ⟨u₀⟩
    have hdiff : (2 ^ m : ℤ) ∣ (c₂ - c₁) := by
      have hsub := dvd_sub (h1 u₀) (h2 u₀)
      have heq : ((tailCount G R u₀.1 : ℤ) - c₁) - ((tailCount G R u₀.1 : ℤ) - c₂) = c₂ - c₁ := by
        ring
      rwa [heq] at hsub
    rcases hdiff with ⟨k, hk⟩
    have hpow0 : (2 ^ m : ℤ) ≠ 0 := by positivity
    refine ⟨(k : ZMod 2), fun u => ?_⟩
    have hrew : (tailCount G R u.1 : ℤ) - c₁ =
        ((tailCount G R u.1 : ℤ) - c₂) + (2 ^ m : ℤ) * k := by
      linarith
    rw [hrew, Int.add_mul_ediv_left _ _ hpow0]
    push_cast
    ring
  · refine ⟨0, fun u => False.elim (hU ⟨u⟩)⟩

/-- Vanishing of the next-bit obstruction class `Θ_m(R, U)` characterizes constancy of `ρ_R` modulo
`2 ^ (m + 1)` on `U`. -/
theorem nextBitObstruction_eq_zero_iff {G : SimpleGraph V} {R U : Finset V} {m : ℕ} {c : ℤ}
    (hc : ∀ u : U, (2 ^ m : ℤ) ∣ ((tailCount G R u.1 : ℤ) - c)) :
    nextBitObstructionOf G R U m c = 0 ↔
      IsConstantMod (fun u : U => (tailCount G R u.1 : ℤ)) (2 ^ (m + 1)) := by
  constructor
  · intro hzero
    rw [nextBitObstructionOf_def, quotMk_eq_zero_iff] at hzero
    rcases hzero with ⟨r, hr⟩
    refine ⟨c + (2 ^ m : ℤ) * (r.val : ℤ), fun u => ?_⟩
    have hmul : (2 ^ m : ℤ) * (((tailCount G R u.1 : ℤ) - c) / (2 ^ m : ℤ)) =
        (tailCount G R u.1 : ℤ) - c :=
      Int.mul_ediv_cancel' (hc u)
    have h2 : (2 : ℤ) ∣ ((((tailCount G R u.1 : ℤ) - c) / (2 ^ m : ℤ)) - (r.val : ℤ)) := by
      have h2' : ((2 : ℕ) : ℤ) ∣
          ((((tailCount G R u.1 : ℤ) - c) / (2 ^ m : ℤ)) - (r.val : ℤ)) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast
        rw [ZMod.natCast_zmod_val, hr u, sub_self]
      exact_mod_cast h2'
    rcases h2 with ⟨t, ht⟩
    refine ⟨t, ?_⟩
    have hpow : ((2 ^ (m + 1) : ℕ) : ℤ) = (2 ^ m : ℤ) * 2 := by
      push_cast
      rw [pow_succ]
    rw [hpow]
    calc (tailCount G R u.1 : ℤ) - (c + (2 ^ m : ℤ) * (r.val : ℤ))
        = ((tailCount G R u.1 : ℤ) - c) - (2 ^ m : ℤ) * (r.val : ℤ) := by ring
      _ = (2 ^ m : ℤ) * (((tailCount G R u.1 : ℤ) - c) / (2 ^ m : ℤ) - (r.val : ℤ)) := by
          linarith
      _ = (2 ^ m : ℤ) * (2 * t) := by rw [ht]
      _ = (2 ^ m : ℤ) * 2 * t := by ring
  · rintro ⟨c', hc'⟩
    have hc'm : ∀ u : U, (2 ^ m : ℤ) ∣ ((tailCount G R u.1 : ℤ) - c') := by
      intro u
      have hdvd : (2 ^ m : ℤ) ∣ ((2 ^ (m + 1) : ℕ) : ℤ) := by
        refine ⟨2, ?_⟩
        push_cast
        rw [pow_succ]
      exact hdvd.trans (hc' u)
    rw [nextBitObstruction_indep hc hc'm, nextBitObstructionOf_def, quotMk_eq_zero_iff]
    refine ⟨0, fun u => ?_⟩
    rcases hc' u with ⟨t, ht⟩
    have hpow0 : (2 ^ m : ℤ) ≠ 0 := by positivity
    have hdiv : ((tailCount G R u.1 : ℤ) - c') / (2 ^ m : ℤ) = 2 * t := by
      have hrewrite : (tailCount G R u.1 : ℤ) - c' = (2 ^ m : ℤ) * (2 * t) := by
        calc (tailCount G R u.1 : ℤ) - c' = ((2 ^ (m + 1) : ℕ) : ℤ) * t := ht
          _ = (2 ^ m : ℤ) * (2 * t) := by
            push_cast
            rw [pow_succ]
            ring
      rw [hrewrite, Int.mul_ediv_cancel_left _ hpow0]
    rw [hdiv]
    push_cast
    have h2 : (2 : ZMod 2) = 0 := rfl
    simp [h2]

/-- Oriented orbit form of the next-bit obstruction under termwise `2 ^ m`-divisibility of
oriented complement differences. -/
theorem oriented_orbit_divisibility [DecidableEq V] {G : SimpleGraph V} {U R : Finset V}
    {T : Finset (Finset U)} (hT : IsComplementOrbitTransversal T) {m : ℕ}
    (hdiv : ∀ B ∈ T, (2 ^ m : ℤ) ∣
      ((traceMultiplicity G U R B : ℤ) - (traceMultiplicity G U R Bᶜ : ℤ))) :
    IsConstantMod (fun u : U => (tailCount G R u.1 : ℤ)) (2 ^ m) ∧
      ∀ c : ℤ, (∀ u : U, (2 ^ m : ℤ) ∣ ((tailCount G R u.1 : ℤ) - c)) →
        nextBitObstructionOf G R U m c =
          ∑ B ∈ T, ((((traceMultiplicity G U R B : ℤ) -
              (traceMultiplicity G U R Bᶜ : ℤ)) / (2 ^ m : ℤ) : ℤ) : ZMod 2) •
            quotMk (ZMod 2) U (indicatorVec (ZMod 2) B) := by
  let c₀ : ℤ := (traceMultiplicity G U R Finset.univ : ℤ) +
    ∑ B ∈ T, (traceMultiplicity G U R Bᶜ : ℤ)
  have hpow0 : (2 ^ m : ℤ) ≠ 0 := by positivity
  have hsub : ∀ u : U, (tailCount G R u.1 : ℤ) - c₀ =
      (2 ^ m : ℤ) * ∑ B ∈ T,
        (((traceMultiplicity G U R B : ℤ) - (traceMultiplicity G U R Bᶜ : ℤ)) / (2 ^ m : ℤ)) *
          indicatorVec ℤ B u := by
    intro u
    have h1 := tailCount_eq_const_add_sum_compl_diff (G := G) (R := R) hT u
    have h2 : (tailCount G R u.1 : ℤ) - c₀ =
        ∑ B ∈ T, ((traceMultiplicity G U R B : ℤ) - (traceMultiplicity G U R Bᶜ : ℤ)) *
          indicatorVec ℤ B u := by
      rw [h1]
      exact add_sub_cancel_left c₀ _
    rw [h2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun B hB => ?_
    rw [← mul_assoc, Int.mul_ediv_cancel' (hdiv B hB)]
  have hc₀ : ∀ u : U, (2 ^ m : ℤ) ∣ ((tailCount G R u.1 : ℤ) - c₀) := by
    intro u
    exact ⟨_, hsub u⟩
  refine ⟨⟨c₀, hc₀⟩, fun c hc => ?_⟩
  rw [nextBitObstruction_indep hc hc₀, nextBitObstructionOf_def]
  have hfn : (fun u : U => (((tailCount G R u.1 : ℤ) - c₀) / (2 ^ m : ℤ) : ZMod 2)) =
      ∑ B ∈ T, ((((traceMultiplicity G U R B : ℤ) -
          (traceMultiplicity G U R Bᶜ : ℤ)) / (2 ^ m : ℤ) : ℤ) : ZMod 2) •
        indicatorVec (ZMod 2) B := by
    ext u
    rw [hsub u, Int.mul_ediv_cancel_left _ hpow0]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul]
    refine Finset.sum_congr rfl fun B _ => ?_
    by_cases hu : u ∈ B <;> simp [hu]
  rw [hfn, map_sum]
  refine Finset.sum_congr rfl fun B _ => ?_
  rw [map_smul]

/-! ### Concrete counterexample showing why complement sums fail -/

/-- Six-vertex graph on `Fin 6` with core `U = {0, 1, 2, 3}`, tail `R = {4, 5}`,
`N(4) ∩ U = {0}`, and `N(5) ∩ U = {1, 2, 3}`. -/
def sumsFailGraph : SimpleGraph (Fin 6) where
  Adj u v :=
    (u = 4 ∧ v = 0) ∨ (u = 0 ∧ v = 4) ∨
    (u = 5 ∧ (v = 1 ∨ v = 2 ∨ v = 3)) ∨
    ((u = 1 ∨ u = 2 ∨ u = 3) ∧ v = 5)
  symm := ⟨by
    intro u v h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, h⟩ | ⟨h, rfl⟩
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr (Or.inr (Or.inr ⟨h, rfl⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, h⟩))⟩
  loopless := ⟨by
    intro u h
    rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨h, rfl⟩
    · exact absurd h (by decide)
    · exact absurd h (by decide)
    · rcases h with h | h | h <;> exact absurd h (by decide)
    · rcases h with h | h | h <;> exact absurd h (by decide)⟩

@[simp]
lemma sumsFailGraph_adj_iff (u v : Fin 6) :
    sumsFailGraph.Adj u v ↔
      (u = 4 ∧ v = 0) ∨ (u = 0 ∧ v = 4) ∨
      (u = 5 ∧ (v = 1 ∨ v = 2 ∨ v = 3)) ∨
      ((u = 1 ∨ u = 2 ∨ u = 3) ∧ v = 5) := by
  rfl

/-- Core vertex set `U = {0, 1, 2, 3}` of the complement-sum counterexample. -/
def sumsFailU : Finset (Fin 6) := {0, 1, 2, 3}

lemma sumsFailU_def : sumsFailU = ({0, 1, 2, 3} : Finset (Fin 6)) := by
  rfl

/-- Deletion tail `R = {4, 5}` of the complement-sum counterexample. -/
def sumsFailR : Finset (Fin 6) := {4, 5}

lemma sumsFailR_def : sumsFailR = ({4, 5} : Finset (Fin 6)) := by
  rfl

/-- Singleton trace `B₀ = {0} ⊆ U` in the complement-sum counterexample. -/
def sumsFailB0 : Finset sumsFailU := {⟨0, by rw [sumsFailU_def]; decide⟩}

lemma sumsFailB0_def :
    sumsFailB0 = ({⟨0, by rw [sumsFailU_def]; decide⟩} : Finset sumsFailU) := by
  rfl

/-- Counterexample showing why naive complement-orbit sums fail: `ρ_R` is identically `1` on `U`
so `Θ_m(R, U) = 0` for all `m`, and `n_{B₀} - n_{B₀ᶜ} = 0`, yet `n_{B₀} + n_{B₀ᶜ} = 2` has odd
half `((n_{B₀} + n_{B₀ᶜ}) / 2) % 2 = 1 ≠ 0`. -/
theorem example_complement_sums_fail :
    (∀ u ∈ sumsFailU, tailCount sumsFailGraph sumsFailR u = 1) ∧
    (∀ m : ℕ, nextBitObstructionOf sumsFailGraph sumsFailR sumsFailU m 1 = 0) ∧
    traceMultiplicity sumsFailGraph sumsFailU sumsFailR sumsFailB0 = 1 ∧
    traceMultiplicity sumsFailGraph sumsFailU sumsFailR sumsFailB0ᶜ = 1 ∧
    ((traceMultiplicity sumsFailGraph sumsFailU sumsFailR sumsFailB0 +
      traceMultiplicity sumsFailGraph sumsFailU sumsFailR sumsFailB0ᶜ) / 2) % 2 = 1 ∧
    (traceMultiplicity sumsFailGraph sumsFailU sumsFailR sumsFailB0 : ℤ) -
      (traceMultiplicity sumsFailGraph sumsFailU sumsFailR sumsFailB0ᶜ : ℤ) = 0 := by
  classical
  have htail : ∀ u ∈ sumsFailU, tailCount sumsFailGraph sumsFailR u = 1 := by
    intro u hu
    rw [tailCount_eq_card_filter, sumsFailR_def]
    rw [sumsFailU_def] at hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · have hf : ({4, 5} : Finset (Fin 6)).filter (sumsFailGraph.Adj 0) = {4} := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
          sumsFailGraph_adj_iff]
        fin_cases x <;> decide
      rw [hf, Finset.card_singleton]
    · have hf : ({4, 5} : Finset (Fin 6)).filter (sumsFailGraph.Adj 1) = {5} := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
          sumsFailGraph_adj_iff]
        fin_cases x <;> decide
      rw [hf, Finset.card_singleton]
    · have hf : ({4, 5} : Finset (Fin 6)).filter (sumsFailGraph.Adj 2) = {5} := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
          sumsFailGraph_adj_iff]
        fin_cases x <;> decide
      rw [hf, Finset.card_singleton]
    · have hf : ({4, 5} : Finset (Fin 6)).filter (sumsFailGraph.Adj 3) = {5} := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
          sumsFailGraph_adj_iff]
        fin_cases x <;> decide
      rw [hf, Finset.card_singleton]
  have htr4 : traceOn sumsFailGraph sumsFailU 4 = sumsFailB0 := by
    ext ⟨u, hu⟩
    rw [mem_traceOn, sumsFailB0_def, Finset.mem_singleton, Subtype.ext_iff, sumsFailGraph_adj_iff]
    rw [sumsFailU_def] at hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl | rfl <;> (dsimp only; decide)
  have htr5 : traceOn sumsFailGraph sumsFailU 5 = sumsFailB0ᶜ := by
    ext ⟨u, hu⟩
    rw [mem_traceOn, Finset.mem_compl, sumsFailB0_def, Finset.mem_singleton, Subtype.ext_iff,
      sumsFailGraph_adj_iff]
    rw [sumsFailU_def] at hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl | rfl <;> (dsimp only; decide)
  have hneB : sumsFailB0 ≠ sumsFailB0ᶜ := by
    intro h
    have h0 : (⟨0, by rw [sumsFailU_def]; decide⟩ : sumsFailU) ∈ sumsFailB0 := by
      rw [sumsFailB0_def]
      exact Finset.mem_singleton_self _
    have h0c : (⟨0, by rw [sumsFailU_def]; decide⟩ : sumsFailU) ∈ sumsFailB0ᶜ := h ▸ h0
    exact (Finset.mem_compl.mp h0c) h0
  have hn0 : traceMultiplicity sumsFailGraph sumsFailU sumsFailR sumsFailB0 = 1 := by
    rw [traceMultiplicity_eq_card_filter, sumsFailR_def]
    have hf : ({4, 5} : Finset (Fin 6)).filter
        (fun x => traceOn sumsFailGraph sumsFailU x = sumsFailB0) = {4} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl, hx⟩
        · rfl
        · rw [htr5] at hx
          exact absurd hx.symm hneB
      · rintro rfl
        exact ⟨Or.inl rfl, htr4⟩
    rw [hf, Finset.card_singleton]
  have hn0c : traceMultiplicity sumsFailGraph sumsFailU sumsFailR sumsFailB0ᶜ = 1 := by
    rw [traceMultiplicity_eq_card_filter, sumsFailR_def]
    have hf : ({4, 5} : Finset (Fin 6)).filter
        (fun x => traceOn sumsFailGraph sumsFailU x = sumsFailB0ᶜ) = {5} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl, hx⟩
        · rw [htr4] at hx
          exact absurd hx hneB
        · rfl
      · rintro rfl
        exact ⟨Or.inr rfl, htr5⟩
    rw [hf, Finset.card_singleton]
  refine ⟨htail, ?_, hn0, hn0c, ?_, ?_⟩
  · intro m
    rw [nextBitObstructionOf_def, quotMk_eq_zero_iff]
    refine ⟨0, fun u => ?_⟩
    rw [htail u.1 u.2]
    simp
  · rw [hn0, hn0c]
  · rw [hn0, hn0c]
    rfl

/-! ### Affine dyadic obstruction in quotient form -/

/-- Affine dyadic obstruction: given a top-bit label `b` on a `q`-modular witness `A` and a core
`U ⊆ A` with tail `R = A \ U`, the core `U` is `2q`-modular if and only if the quotient class of
`u ↦ ρ_R(u) - q · b(u)` vanishes in `(ZMod (2 * q))^U / ⟨1_U⟩`. -/
theorem affine_dyadic_obstruction [DecidableEq V] {G : SimpleGraph V} {q d : ℕ} {A U : Finset V}
    {b : V → ZMod 2} (hUA : U ⊆ A) (hb : IsTopBitLabel G q A d b) :
    IsModular G (2 * q) U ↔
      quotMk (ZMod (2 * q)) U
        (fun u : U => (tailCount G (A \ U) u.1 : ZMod (2 * q)) -
          (q : ZMod (2 * q)) * ((b u.1).val : ZMod (2 * q))) = 0 := by
  rw [affine_lift_criterion_zmod hUA hb, quotMk_eq_zero_iff]
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨c, fun u => hc u.1 u.2⟩
  · rintro ⟨c, hc⟩
    exact ⟨c, fun v hv => hc ⟨v, hv⟩⟩

end

end Papers.arxiv_2604_23882
