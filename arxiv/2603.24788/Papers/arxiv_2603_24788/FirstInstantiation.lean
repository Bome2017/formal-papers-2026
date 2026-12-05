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

public import Papers.arxiv_2603_24788.FirstCodeConstruction
public import Papers.arxiv_2603_24788.CosetStructure
public import Papers.arxiv_2603_24788.SpectralExpansion
public import Papers.arxiv_2603_24788.TannerDistance

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.FieldTheory.Finite.Basic

/-!
# First Algebraic Expander Code Instantiation: Spectral Expansion and Main Theorems

This module completes Section 4 (Theorems 4.2, 4.3, and 4.7, and Corollary 4.6) of Swastik
Kopparty and Itzhak Tamo, *Algebraic Expander Codes* (`arXiv:2603.24788v1`):

- **Group order, regular orbit, and local Reed–Solomon codes** (Section 4.1):
  `card_generatedAffineSubgroup_first`, `exists_alpha_first`, `card_orbit_first`, and
  `firstEvalCode_local_rs`.
- **Character-sum bound and spectral expansion** (Section 4.3, Theorem 4.7):
  `maxCharSumUnits_firstSubgroupH_le_one`, `secondSingularValue_first_le`, and
  `tendsto_secondSingularValue_first`.
- **Finite-`p` and asymptotic distance/rate tradeoffs** (Section 4.2, Theorems 4.2 and 4.3, and
  Corollary 4.6): `firstInstantiation_distance_bound`, `firstInstantiation_rate_bound`,
  `thm_optimized_construction`, `thm_optimized_construction2`, and `cor_optimal_tradeoff`.

All proofs rely solely on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2603_24788

open Polynomial

/-! ### 1. Group Order, Regular Orbit, and Local Reed–Solomon Constraints -/

section StructureAndLocalRS

private noncomputable abbrev firstA (p m : ℕ) [Fact p.Prime] :
    Subgroup (FirstField p m ≃ᵃ[FirstField p m] FirstField p m) :=
  generatedAffineSubgroup (firstSubgroupG (FirstField p m) p m)
    (firstSubgroupH (FirstField p m) p m)

private abbrev primeAtTop : Filter ℕ :=
  Filter.atTop ⊓ Filter.principal {p : ℕ | p.Prime}

@[instance_reducible]
private noncomputable def fintypeGeneratedAffine {F : Type*} [Field F] [Finite F]
    (U : AddSubgroup F) (V : Subgroup Fˣ) :
    Fintype (generatedAffineSubgroup U V) := by
  have : Finite (additiveClosure U V × V) := inferInstance
  have e₁ : additiveClosure U V × V ≃
      Multiplicative (additiveClosure U V) ⋊[scalingAction U V] V :=
    { toFun := fun q ↦ ⟨Multiplicative.ofAdd q.1, q.2⟩
      invFun := fun x ↦ (Multiplicative.toAdd x.left, x.right)
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  have : Finite (generatedAffineSubgroup U V) :=
    Finite.of_equiv _ (e₁.trans (structuralEquiv U V).toEquiv)
  exact Fintype.ofFinite _

private lemma translationSubgroupIn_eq {F : Type*} [Field F] (U : AddSubgroup F)
    (V : Subgroup Fˣ) :
    translationSubgroupIn U V =
      (translationSubgroup U).subgroupOf (generatedAffineSubgroup U V) :=
  Subgroup.ext fun _ ↦ mem_translationSubgroupIn.trans Subgroup.mem_subgroupOf.symm

private lemma scalingSubgroupIn_eq {F : Type*} [Field F] (U : AddSubgroup F)
    (V : Subgroup Fˣ) :
    scalingSubgroupIn U V =
      (scalingSubgroup V).subgroupOf (generatedAffineSubgroup U V) :=
  Subgroup.ext fun _ ↦ mem_scalingSubgroupIn.trans Subgroup.mem_subgroupOf.symm

private lemma span_subfieldClosure_firstSubgroupH_eq (p m : ℕ) [Fact p.Prime]
    (U : Set (FirstField p m)) :
    (Submodule.span
        (Subfield.closure
          (Set.image Units.val
            (firstSubgroupH (FirstField p m) p m : Set (FirstField p m)ˣ)))
        U : Set (FirstField p m)) =
    (Submodule.span (firstSubfield (FirstField p m) p m) U : Set (FirstField p m)) := by
  let K := firstSubfield (FirstField p m) p m
  let S := Set.image Units.val (firstSubgroupH (FirstField p m) p m : Set (FirstField p m)ˣ)
  let L := Subfield.closure S
  have hLK : (L : Set (FirstField p m)) = (K : Set (FirstField p m)) := by
    apply Set.Subset.antisymm
    · have hle : Subfield.closure S ≤ K.toSubfield :=
        Subfield.closure_le.mpr fun x ⟨u, hu, hux⟩ ↦
          hux ▸ mem_firstSubfield.mpr (mem_firstSubgroupH.mp hu)
      exact hle
    · intro x hx
      by_cases hx0 : x = 0
      · subst hx0; exact L.zero_mem
      · refine Subfield.subset_closure ⟨Units.mk0 x hx0, ?_, Units.val_mk0 hx0⟩
        rw [SetLike.mem_coe, mem_firstSubgroupH, Units.val_mk0]; exact mem_firstSubfield.mp hx
  apply Set.Subset.antisymm
  · let M : Submodule L (FirstField p m) :=
      { carrier := (Submodule.span K U : Set (FirstField p m))
        add_mem' := (Submodule.span K U).add_mem, zero_mem' := (Submodule.span K U).zero_mem
        smul_mem' := fun c {x} hx ↦ by
          have hcK : (c : FirstField p m) ∈ K := (Set.ext_iff.mp hLK (c : FirstField p m)).mp c.2
          exact (Submodule.span K U).smul_mem (⟨(c : FirstField p m), hcK⟩ : K) hx }
    exact (Submodule.span_le.mpr fun u hu ↦ Submodule.subset_span hu : Submodule.span L U ≤ M)
  · let M : Submodule K (FirstField p m) :=
      { carrier := (Submodule.span L U : Set (FirstField p m))
        add_mem' := (Submodule.span L U).add_mem, zero_mem' := (Submodule.span L U).zero_mem
        smul_mem' := fun c {x} hx ↦ by
          have hcL : (c : FirstField p m) ∈ L := (Set.ext_iff.mp hLK (c : FirstField p m)).mpr c.2
          exact (Submodule.span L U).smul_mem (⟨(c : FirstField p m), hcL⟩ : L) hx }
    exact (Submodule.span_le.mpr fun u hu ↦ Submodule.subset_span hu : Submodule.span K U ≤ M)

/-- Cardinality of the additive closure `S = ∑_{h ∈ H} h G` in `FirstField p m` equals
`p ^ (m ^ 2)` (Lemma 4.1). -/
theorem card_additiveClosure_first (p m : ℕ) [Fact p.Prime] (hm : 2 ≤ m) :
    Nat.card (additiveClosure (firstSubgroupG (FirstField p m) p m)
      (firstSubgroupH (FirstField p m) p m)) = p ^ (m ^ 2) := by
  classical
  have halg : Algebra (ZMod (ringChar (FirstField p m))) (FirstField p m) := by
    rw [ringChar.eq (FirstField p m) p]; exact ZMod.algebra (FirstField p m) p
  let _ : Algebra (ZMod (ringChar (FirstField p m))) (FirstField p m) := halg
  have hset :
      (additiveClosure (firstSubgroupG (FirstField p m) p m)
        (firstSubgroupH (FirstField p m) p m) : Set (FirstField p m)) =
      (Submodule.span (firstSubfield (FirstField p m) p m)
        (firstSubgroupG (FirstField p m) p m : Set (FirstField p m)) : Set (FirstField p m)) := by
    rw [additiveClosure_eq_span_subfieldClosureUnits, span_subfieldClosure_firstSubgroupH_eq]
  refine (congrArg (fun S : Set (FirstField p m) ↦ Nat.card S) hset).trans ?_
  rw [Nat.card_eq_fintype_card]
  exact card_span_firstSubgroupG_eq hm (splits_firstGPoly_firstField p m)
    (dvd_finrank_firstField p m (by omega))

/-- Cardinality of `A = ⟨G, H⟩ ≤ AGL(1, FirstField p m)` equals `p ^ (m ^ 2) * (p ^ m - 1)`
(Section 4.1). -/
theorem card_generatedAffineSubgroup_first (p m : ℕ) [Fact p.Prime] (hm : 2 ≤ m) :
    Nat.card (generatedAffineSubgroup (firstSubgroupG (FirstField p m) p m)
      (firstSubgroupH (FirstField p m) p m)) = p ^ (m ^ 2) * (p ^ m - 1) := by
  classical
  let _ := fintypeGeneratedAffine (firstSubgroupG (FirstField p m) p m)
    (firstSubgroupH (FirstField p m) p m)
  let _ : Fintype (additiveClosure (firstSubgroupG (FirstField p m) p m)
    (firstSubgroupH (FirstField p m) p m)) := Fintype.ofFinite _
  let _ : Fintype (firstSubgroupH (FirstField p m) p m) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card, card_generatedAffineSubgroup,
    ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
    card_additiveClosure_first p m hm, Nat.card_eq_fintype_card,
    card_firstSubgroupH (dvd_finrank_firstField p m (by omega))]

/-- Existence of an evaluation base point `α : FirstField p m` whose stabilizer in
`A = ⟨G, H⟩` is trivial (Sections 2.1 & 4.1). -/
theorem exists_alpha_first (p m : ℕ) [Fact p.Prime] (hm : 2 ≤ m) :
    ∃ α : FirstField p m,
      ∀ φ ∈ generatedAffineSubgroup (firstSubgroupG (FirstField p m) p m)
        (firstSubgroupH (FirstField p m) p m), φ α = α → φ = 1 := by
  classical
  let _ := fintypeGeneratedAffine (firstSubgroupG (FirstField p m) p m)
    (firstSubgroupH (FirstField p m) p m)
  have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
  have hA_card : Fintype.card (firstA p m) = p ^ (m ^ 2) * (p ^ m - 1) := by
    rw [← Nat.card_eq_fintype_card]; exact card_generatedAffineSubgroup_first p m hm
  have hA_le_F : Fintype.card (firstA p m) ≤ Fintype.card (FirstField p m) := by
    rw [hA_card, card_firstField]
    have hd_pos : 1 ≤ firstSplitDegree p m := by
      by_contra h0; have hz : firstSplitDegree p m = 0 := by omega
      have h1 := card_firstField p m; rw [hz, zero_mul, pow_zero] at h1
      have h2 : 1 < Fintype.card (FirstField p m) := Fintype.one_lt_card
      omega
    calc p ^ (m ^ 2) * (p ^ m - 1) ≤ p ^ (m ^ 2) * p ^ m := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      _ = p ^ (m ^ 2 + m) := (pow_add p (m ^ 2) m).symm
      _ ≤ p ^ (firstSplitDegree p m * (m ^ 2 + m + 2)) :=
          Nat.pow_le_pow_right (by omega) (le_trans (by omega) (Nat.le_mul_of_pos_left _ hd_pos))
  exact exists_trivial_stabilizer _ hA_le_F

/-- When `α : FirstField p m` has trivial stabilizer in `A = ⟨G, H⟩`, the evaluation orbit `Ω`
has cardinality `n = p ^ (m ^ 2) * (p ^ m - 1)`. -/
theorem card_orbit_first (p m : ℕ) [Fact p.Prime] (hm : 2 ≤ m) {α : FirstField p m}
    (hα : ∀ φ ∈ generatedAffineSubgroup (firstSubgroupG (FirstField p m) p m)
      (firstSubgroupH (FirstField p m) p m), φ α = α → φ = 1) :
    (orbit (generatedAffineSubgroup (firstSubgroupG (FirstField p m) p m)
      (firstSubgroupH (FirstField p m) p m)) α).card = p ^ (m ^ 2) * (p ^ m - 1) := by
  classical
  let _ := fintypeGeneratedAffine (firstSubgroupG (FirstField p m) p m)
    (firstSubgroupH (FirstField p m) p m)
  rw [card_orbit hα, ← Nat.card_eq_fintype_card]
  exact card_generatedAffineSubgroup_first p m hm

/-- Local Reed–Solomon membership (Section 2.4 & Section 4.1): every codeword of the first
instantiation restricts on every left `G`-coset to a Reed–Solomon codeword of dimension
`⌈r * p ^ m⌉` and on every right `H`-coset to a Reed–Solomon codeword of dimension
`⌈r * (p ^ m - 1)⌉`. -/
theorem firstEvalCode_local_rs (p m : ℕ) [Fact p.Prime] (hm : 2 ≤ m)
    {α : FirstField p m} (r : ℝ) (D : ℕ)
    {c : orbit (generatedAffineSubgroup (firstSubgroupG (FirstField p m) p m)
      (firstSubgroupH (FirstField p m) p m)) α → FirstField p m}
    (hc : c ∈ evalCode
      (generatedAffineSubgroup (firstSubgroupG (FirstField p m) p m)
        (firstSubgroupH (FirstField p m) p m))
      α (firstGPoly (FirstField p m) p m) ((X : (FirstField p m)[X]) ^ (p ^ m - 1)) r D)
    (φ : generatedAffineSubgroup (firstSubgroupG (FirstField p m) p m)
      (firstSubgroupH (FirstField p m) p m)) :
    (cosetRestrict
        (translationSubgroup_le_generatedAffineSubgroup (firstSubgroupG (FirstField p m) p m)
          (firstSubgroupH (FirstField p m) p m)) α φ c ∈
      TauCeti.reedSolomonCode
        (fun k : translationSubgroup (firstSubgroupG (FirstField p m) p m) ↦ (k.1 * φ.1) α)
        (Nat.ceil (r * ((p ^ m : ℕ) : ℝ)))) ∧
    (cosetRestrict
        (scalingSubgroup_le_generatedAffineSubgroup (firstSubgroupG (FirstField p m) p m)
          (firstSubgroupH (FirstField p m) p m)) α φ c ∈
      TauCeti.reedSolomonCode
        (fun k : scalingSubgroup (firstSubgroupH (FirstField p m) p m) ↦ (k.1 * φ.1) α)
        (Nat.ceil (r * ((p ^ m - 1 : ℕ) : ℝ)))) := by
  let _ : Fintype (firstSubgroupH (FirstField p m) p m) := Fintype.ofFinite _
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hg_inv : IsInvariantPoly (translationSubgroup (firstSubgroupG (FirstField p m) p m))
      (firstGPoly (FirstField p m) p m) := by
    rw [← annihilatorPoly_firstSubgroupG hm (splits_firstGPoly_firstField p m)]
    exact isInvariantPoly_annihilatorPoly _
  have hg_deg : (firstGPoly (FirstField p m) p m).natDegree = p ^ m := natDegree_firstGPoly hp2 hm
  have hg_pos : 0 < (firstGPoly (FirstField p m) p m).natDegree := by
    rw [hg_deg]; exact pow_pos (by omega) m
  have hh_inv : IsInvariantPoly (scalingSubgroup (firstSubgroupH (FirstField p m) p m))
      ((X : (FirstField p m)[X]) ^ (p ^ m - 1)) := by
    rw [← scalingPoly_firstSubgroupH (dvd_finrank_firstField p m (by omega))]
    exact isInvariantPoly_scalingPoly _
  have hh_deg : ((X : (FirstField p m)[X]) ^ (p ^ m - 1)).natDegree = p ^ m - 1 :=
    Polynomial.natDegree_X_pow _
  have hh_pos : 0 < ((X : (FirstField p m)[X]) ^ (p ^ m - 1)).natDegree := by
    rw [hh_deg]; have hlt : 1 < p ^ m := Nat.one_lt_pow (by omega) (by omega); omega
  refine ⟨?_, ?_⟩
  · simpa [hg_deg] using cosetRestrict_mem_reedSolomonCode_left
      (translationSubgroup_le_generatedAffineSubgroup _ _) α hg_inv hg_pos r D hc φ
  · simpa [hh_deg] using cosetRestrict_mem_reedSolomonCode_right
      (scalingSubgroup_le_generatedAffineSubgroup _ _) α hh_inv hh_pos r D hc φ

end StructureAndLocalRS

/-! ### 2. Character Sum Bound and Spectral Expansion (Theorem 4.7) -/

section SpectralBound

private lemma norm_sum_firstSubgroupH_eq_one (p m : ℕ) [Fact p.Prime]
    [Fintype (firstSubgroupH (FirstField p m) p m)]
    [Algebra (ZMod (ringChar (FirstField p m))) (FirstField p m)] {a : FirstField p m}
    (ha : a ∉ traceDual (Set.image Units.val
      (firstSubgroupH (FirstField p m) p m : Set (FirstField p m)ˣ))) :
    ‖∑ v : firstSubgroupH (FirstField p m) p m, fieldAddChar a (v.1 : FirstField p m)‖ = 1 := by
  classical
  let _ : Fintype (firstSubfield (FirstField p m) p m) := Fintype.ofFinite _
  have hp : NeZero (ringChar (FirstField p m)) :=
    ⟨CharP.ringChar_ne_zero_of_finite (FirstField p m)⟩
  have hex_ne : ∃ v : firstSubgroupH (FirstField p m) p m,
      fieldAddChar a (v.1 : FirstField p m) ≠ 1 := by
    by_contra hall; push Not at hall; apply ha; rw [mem_traceDual_iff]
    rintro x ⟨v, hv, rfl⟩
    have h1 : fieldAddChar a (v : FirstField p m) = 1 := hall ⟨v, hv⟩
    rw [fieldAddChar_apply, AddChar.FiniteField.stdAddChar_apply] at h1
    exact ZMod.injective_stdAddChar (h1.trans (AddChar.map_zero_eq_one _).symm)
  let ψ : AddChar (firstSubfield (FirstField p m) p m) ℂ :=
    (fieldAddChar a).compAddMonoidHom
      (firstSubfield (FirstField p m) p m).toSubring.toAddSubgroup.subtype
  have hψ_ne : ψ ≠ 1 := by
    obtain ⟨v₀, hv₀⟩ := hex_ne
    intro h1
    exact hv₀ (DFunLike.congr_fun h1
      ⟨(v₀.1 : FirstField p m), mem_firstSubfield.mpr (mem_firstSubgroupH.mp v₀.2)⟩)
  have hsumK :
      ∑ y : firstSubfield (FirstField p m) p m, fieldAddChar a (y : FirstField p m) = 0 :=
    AddChar.sum_eq_zero_of_ne_one hψ_ne
  have hsplit := Finset.add_sum_erase Finset.univ
    (fun y : firstSubfield (FirstField p m) p m ↦ fieldAddChar a (y : FirstField p m))
    (Finset.mem_univ (0 : firstSubfield (FirstField p m) p m))
  rw [hsumK] at hsplit
  have hzero : fieldAddChar a ((0 : firstSubfield (FirstField p m) p m) : FirstField p m) = 1 := by
    change fieldAddChar a 0 = 1; simp
  rw [hzero] at hsplit
  have hsumV :
      ∑ v : firstSubgroupH (FirstField p m) p m, fieldAddChar a (v.1 : FirstField p m) =
      ∑ y ∈ Finset.univ.erase (0 : firstSubfield (FirstField p m) p m),
        fieldAddChar a (y : FirstField p m) := by
    refine Finset.sum_bij
      (fun (v : firstSubgroupH (FirstField p m) p m) _ ↦
        (⟨(v.1 : FirstField p m), mem_firstSubfield.mpr (mem_firstSubgroupH.mp v.2)⟩ :
          firstSubfield (FirstField p m) p m))
      (fun v _ ↦ Finset.mem_erase.mpr
        ⟨fun h0 ↦ v.1.ne_zero (congrArg Subtype.val h0), Finset.mem_univ _⟩)
      (fun _ _ _ _ h ↦ Subtype.ext (Units.ext (congrArg Subtype.val h)))
      (fun y hy ↦ ?_) (fun _ _ ↦ rfl)
    have hy0 : (y : FirstField p m) ≠ 0 :=
      fun h0 ↦ (Finset.mem_erase.mp hy).1 (Subtype.ext h0)
    exact ⟨⟨Units.mk0 (y : FirstField p m) hy0, by
        rw [mem_firstSubgroupH, Units.val_mk0]; exact mem_firstSubfield.mp y.2⟩,
      Finset.mem_univ _, Subtype.ext (Units.val_mk0 hy0)⟩
  rw [hsumV, show ∑ y ∈ Finset.univ.erase (0 : firstSubfield (FirstField p m) p m),
    fieldAddChar a (y : FirstField p m) = -1 by linear_combination hsplit, norm_neg, norm_one]

/-- Maximum nontrivial additive character sum over `H = 𝔽_{p ^ m}ˣ` satisfies
`max_{a ∈ F \ H^⊥} |∑_{h ∈ H} χ_a(h)| ≤ 1` (Section 4.3). -/
theorem maxCharSumUnits_firstSubgroupH_le_one (p m : ℕ) [Fact p.Prime]
    [Fintype (firstSubgroupH (FirstField p m) p m)]
    [Algebra (ZMod (ringChar (FirstField p m))) (FirstField p m)] :
    maxCharSumUnits (firstSubgroupH (FirstField p m) p m) ≤ 1 := by
  have hp : NeZero (ringChar (FirstField p m)) :=
    ⟨CharP.ringChar_ne_zero_of_finite (FirstField p m)⟩
  have hnonempty :
      { r : ℝ | ∃ a ∉ traceDual (Set.image Units.val
          (firstSubgroupH (FirstField p m) p m : Set (FirstField p m)ˣ)),
        r = ‖∑ v : firstSubgroupH (FirstField p m) p m,
          fieldAddChar a (v.1 : FirstField p m)‖ }.Nonempty := by
    obtain ⟨a, ha⟩ := FiniteField.trace_to_zmod_nondegenerate (FirstField p m)
      (one_ne_zero : (1 : FirstField p m) ≠ 0)
    refine ⟨_, a, fun hmem ↦ ha ?_, rfl⟩
    rw [mul_comm]
    exact mem_traceDual_iff.mp hmem 1
      ⟨1, (firstSubgroupH (FirstField p m) p m).one_mem, Units.val_one⟩
  rw [maxCharSumUnits_def]
  refine csSup_le hnonempty ?_
  rintro _ ⟨a, ha, rfl⟩
  exact le_of_eq (norm_sum_firstSubgroupH_eq_one p m ha)

/-- Theorem 4.7 (Section 4.3): the second largest singular value of the
normalized bi-adjacency operator of the coset graph `B(G, H)` for the first instantiation
satisfies `σ₂(T) ≤ √(1 / p + 1 / (p ^ m - 1))`. -/
theorem secondSingularValue_first_le (p m : ℕ) [Fact p.Prime] (hm : 2 ≤ m)
    [Fintype (generatedAffineSubgroup (firstSubgroupG (FirstField p m) p m)
      (firstSubgroupH (FirstField p m) p m))]
    [Fintype (RightCosetSpace (translationSubgroupIn (firstSubgroupG (FirstField p m) p m)
      (firstSubgroupH (FirstField p m) p m)))]
    [Fintype (RightCosetSpace (scalingSubgroupIn (firstSubgroupG (FirstField p m) p m)
      (firstSubgroupH (FirstField p m) p m)))]
    [Fintype (translationSubgroupIn (firstSubgroupG (FirstField p m) p m)
      (firstSubgroupH (FirstField p m) p m))]
    [Fintype (scalingSubgroupIn (firstSubgroupG (FirstField p m) p m)
      (firstSubgroupH (FirstField p m) p m))] :
    secondSingularValue
      (normBiAdjOp
        (translationSubgroupIn (firstSubgroupG (FirstField p m) p m)
          (firstSubgroupH (FirstField p m) p m))
        (scalingSubgroupIn (firstSubgroupG (FirstField p m) p m)
          (firstSubgroupH (FirstField p m) p m))) ≤
      Real.sqrt (1 / (p : ℝ) + 1 / ((p : ℝ) ^ m - 1)) := by
  let _ : Fintype (firstSubgroupH (FirstField p m) p m) := Fintype.ofFinite _
  let _ : Fintype (additiveClosure (firstSubgroupG (FirstField p m) p m)
    (firstSubgroupH (FirstField p m) p m)) := Fintype.ofFinite _
  have hrc : ringChar (FirstField p m) = p := ringChar.eq (FirstField p m) p
  have halg : Algebra (ZMod (ringChar (FirstField p m))) (FirstField p m) := by
    rw [hrc]; exact ZMod.algebra (FirstField p m) p
  let _ : Algebra (ZMod (ringChar (FirstField p m))) (FirstField p m) := halg
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hS_gt1 : 1 < Fintype.card (additiveClosure (firstSubgroupG (FirstField p m) p m)
      (firstSubgroupH (FirstField p m) p m)) := by
    rw [← Nat.card_eq_fintype_card, card_additiveClosure_first p m hm]
    exact Nat.one_lt_pow (by nlinarith) (by omega)
  have hV_card : Fintype.card (firstSubgroupH (FirstField p m) p m) = p ^ m - 1 :=
    card_firstSubgroupH (dvd_finrank_firstField p m (by omega))
  have hV_real : (Fintype.card (firstSubgroupH (FirstField p m) p m) : ℝ) = (p : ℝ) ^ m - 1 := by
    rw [hV_card, Nat.cast_sub (Nat.one_le_pow m p (by omega))]; simp
  have hV_pos : (0 : ℝ) < (p : ℝ) ^ m - 1 := by
    rw [← hV_real, hV_card]
    have hpm : 1 < p ^ m := Nat.one_lt_pow (by omega) (by omega : 1 < p)
    exact Nat.cast_pos.mpr (by omega)
  have hmax : maxCharSumUnits (firstSubgroupH (FirstField p m) p m) ≤ (1 : ℝ) :=
    maxCharSumUnits_firstSubgroupH_le_one p m
  refine le_trans (secondSingularValue_le_general_bound _ _ hS_gt1) (Real.sqrt_le_sqrt ?_)
  rw [hrc, hV_real]
  exact add_le_add_right (div_le_div_of_nonneg_right hmax hV_pos.le) (1 / (p : ℝ))

private lemma tendsto_primeAtTop_inv_sub (m : ℕ) (hm : 2 ≤ m) :
    Filter.Tendsto (fun p : ℕ ↦ 1 / (p : ℝ) + 1 / ((p : ℝ) ^ m - 1)) primeAtTop (nhds 0) := by
  have h1 : Filter.Tendsto (fun p : ℕ ↦ 1 / (p : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hpm1 : Filter.Tendsto (fun p : ℕ ↦ (p : ℝ) ^ m - 1) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_add_const_right Filter.atTop (-1 : ℝ)
      ((Filter.tendsto_pow_atTop (α := ℝ) (by omega : m ≠ 0)).comp tendsto_natCast_atTop_atTop)
  have h2 : Filter.Tendsto (fun p : ℕ ↦ 1 / ((p : ℝ) ^ m - 1)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hpm1
  have hsum : Filter.Tendsto
      (fun p : ℕ ↦ 1 / (p : ℝ) + 1 / ((p : ℝ) ^ m - 1)) Filter.atTop (nhds 0) := by
    simpa using h1.add h2
  exact hsum.mono_left (inf_le_left : primeAtTop ≤ Filter.atTop)

/-- As `p → ∞` through primes with `m ≥ 2` fixed, the second singular value `σ₂(T_p)` of the
first instantiation tends to `0`. -/
theorem tendsto_secondSingularValue_first {m : ℕ} (hm : 2 ≤ m) :
    Filter.Tendsto
      (fun p : ℕ ↦
        if hp : p.Prime then
          let _ : Fact p.Prime := ⟨hp⟩
          by
            classical
            have : Finite (generatedAffineSubgroup (firstSubgroupG (FirstField p m) p m)
                (firstSubgroupH (FirstField p m) p m)) :=
              Finite.of_equiv
                (additiveClosure (firstSubgroupG (FirstField p m) p m)
                  (firstSubgroupH (FirstField p m) p m) ×
                  firstSubgroupH (FirstField p m) p m)
                ({ toFun := fun q ↦ ⟨Multiplicative.ofAdd q.1, q.2⟩
                   invFun := fun x ↦ (Multiplicative.toAdd x.left, x.right)
                   left_inv := fun ⟨_, _⟩ ↦ rfl
                   right_inv := fun ⟨_, _⟩ ↦ rfl :
                   _ ≃ Multiplicative _ ⋊[scalingAction _ _] _ }.trans
                  (structuralEquiv _ _).toEquiv)
            let _ : Fintype (generatedAffineSubgroup (firstSubgroupG (FirstField p m) p m)
              (firstSubgroupH (FirstField p m) p m)) := Fintype.ofFinite _
            let _ : Fintype (translationSubgroupIn (firstSubgroupG (FirstField p m) p m)
              (firstSubgroupH (FirstField p m) p m)) := Fintype.ofFinite _
            let _ : Fintype (scalingSubgroupIn (firstSubgroupG (FirstField p m) p m)
              (firstSubgroupH (FirstField p m) p m)) := Fintype.ofFinite _
            let _ : DecidableRel (QuotientGroup.rightRel (translationSubgroupIn
              (firstSubgroupG (FirstField p m) p m) (firstSubgroupH (FirstField p m) p m))) :=
              Classical.decRel _
            let _ : DecidableRel (QuotientGroup.rightRel (scalingSubgroupIn
              (firstSubgroupG (FirstField p m) p m) (firstSubgroupH (FirstField p m) p m))) :=
              Classical.decRel _
            exact secondSingularValue
              (normBiAdjOp
                (translationSubgroupIn (firstSubgroupG (FirstField p m) p m)
                  (firstSubgroupH (FirstField p m) p m))
                (scalingSubgroupIn (firstSubgroupG (FirstField p m) p m)
                  (firstSubgroupH (FirstField p m) p m)))
        else (0 : ℝ))
      (Filter.atTop ⊓ Filter.principal {p : ℕ | p.Prime}) (nhds 0) := by
  have hbound_lim : Filter.Tendsto
      (fun p : ℕ ↦ Real.sqrt (1 / (p : ℝ) + 1 / ((p : ℝ) ^ m - 1))) primeAtTop (nhds 0) := by
    rw [← Real.sqrt_zero]
    exact (Real.continuous_sqrt.continuousAt (x := 0)).tendsto.comp
      (tendsto_primeAtTop_inv_sub m hm)
  refine squeeze_zero' (Filter.Eventually.of_forall fun p ↦ ?_) ?_ hbound_lim
  · dsimp only; split_ifs with hp
    · let _ : Fact p.Prime := ⟨hp⟩; classical
      let _ := fintypeGeneratedAffine (firstSubgroupG (FirstField p m) p m)
        (firstSubgroupH (FirstField p m) p m)
      exact secondSingularValue_nonneg _
    · exact le_refl 0
  · filter_upwards [Filter.mem_inf_of_right (Filter.mem_principal_self _)] with p hp
    simp only [hp, ↓reduceDIte]
    let _ : Fact p.Prime := ⟨hp⟩; classical
    let _ := fintypeGeneratedAffine (firstSubgroupG (FirstField p m) p m)
      (firstSubgroupH (FirstField p m) p m)
    exact (by convert secondSingularValue_first_le p m hm)

end SpectralBound

/-! ### 3. Finite-`p` and Asymptotic Main Theorems (Theorems 4.2 and 4.3, Corollary 4.6) -/

section MainTheorems

/-- First-instantiation algebraic expander evaluation code `C_{r,D} ⊆ F^Ω` (Section 4.1). -/
noncomputable def firstInstantiationCode (p m : ℕ) [Fact p.Prime] (r : ℝ) (D : ℕ)
    (α : FirstField p m) :
    TauCeti.LinearCode (FirstField p m)
      (orbit (generatedAffineSubgroup (firstSubgroupG (FirstField p m) p m)
        (firstSubgroupH (FirstField p m) p m)) α) :=
  evalCode
    (generatedAffineSubgroup (firstSubgroupG (FirstField p m) p m)
      (firstSubgroupH (FirstField p m) p m))
    α (firstGPoly (FirstField p m) p m) ((X : (FirstField p m)[X]) ^ (p ^ m - 1)) r D

/-- Defining formula for `firstInstantiationCode`. -/
theorem firstInstantiationCode_def (p m : ℕ) [Fact p.Prime] (r : ℝ) (D : ℕ)
    (α : FirstField p m) :
    firstInstantiationCode p m r D α =
      evalCode
        (generatedAffineSubgroup (firstSubgroupG (FirstField p m) p m)
          (firstSubgroupH (FirstField p m) p m))
        α (firstGPoly (FirstField p m) p m) ((X : (FirstField p m)[X]) ^ (p ^ m - 1)) r D := (rfl)

/-- Asymptotic relative minimum distance `liminf_{p → ∞} δ(C_p)` of the first instantiation
along primes (Section 4.2). -/
noncomputable def firstInstantiationAsymptoticDist {m : ℕ} (hm : 2 ≤ m) (r : ℝ)
    (D : ℕ → ℕ) : ENNReal := by
  classical
  exact Filter.liminf (fun p : ℕ ↦
    if hp : p.Prime then
      let _ : Fact p.Prime := ⟨hp⟩
      let α := Classical.choose (exists_alpha_first p m hm)
      ENNReal.ofReal (((firstInstantiationCode p m r (D p) α :
        Set (orbit (generatedAffineSubgroup (firstSubgroupG (FirstField p m) p m)
          (firstSubgroupH (FirstField p m) p m)) α → FirstField p m)).hammingMinDist : ℝ) /
        ((p ^ (m ^ 2) * (p ^ m - 1) : ℕ) : ℝ))
    else 0) (Filter.atTop ⊓ Filter.principal {p : ℕ | p.Prime})

/-- Defining formula for `firstInstantiationAsymptoticDist`. -/
theorem firstInstantiationAsymptoticDist_def {m : ℕ} (hm : 2 ≤ m) (r : ℝ) (D : ℕ → ℕ) :
    firstInstantiationAsymptoticDist hm r D = by
      classical
      exact Filter.liminf (fun p : ℕ ↦
        if hp : p.Prime then
          let _ : Fact p.Prime := ⟨hp⟩
          let α := Classical.choose (exists_alpha_first p m hm)
          ENNReal.ofReal (((firstInstantiationCode p m r (D p) α :
            Set (orbit (generatedAffineSubgroup (firstSubgroupG (FirstField p m) p m)
              (firstSubgroupH (FirstField p m) p m)) α → FirstField p m)).hammingMinDist : ℝ) /
            ((p ^ (m ^ 2) * (p ^ m - 1) : ℕ) : ℝ))
        else 0) (Filter.atTop ⊓ Filter.principal {p : ℕ | p.Prime}) := (rfl)

/-- Asymptotic rate `liminf_{p → ∞} R(C_p)` of the first instantiation along primes
(Section 4.2). -/
noncomputable def firstInstantiationAsymptoticRate {m : ℕ} (hm : 2 ≤ m) (r : ℝ)
    (D : ℕ → ℕ) : ENNReal := by
  classical
  exact Filter.liminf (fun p : ℕ ↦
    if hp : p.Prime then
      let _ : Fact p.Prime := ⟨hp⟩
      let α := Classical.choose (exists_alpha_first p m hm)
      ENNReal.ofReal
        ((Module.finrank (FirstField p m) (firstInstantiationCode p m r (D p) α) : ℝ) /
          ((p ^ (m ^ 2) * (p ^ m - 1) : ℕ) : ℝ))
    else 0) (Filter.atTop ⊓ Filter.principal {p : ℕ | p.Prime})

/-- Defining formula for `firstInstantiationAsymptoticRate`. -/
theorem firstInstantiationAsymptoticRate_def {m : ℕ} (hm : 2 ≤ m) (r : ℝ) (D : ℕ → ℕ) :
    firstInstantiationAsymptoticRate hm r D = by
      classical
      exact Filter.liminf (fun p : ℕ ↦
        if hp : p.Prime then
          let _ : Fact p.Prime := ⟨hp⟩
          let α := Classical.choose (exists_alpha_first p m hm)
          ENNReal.ofReal
            ((Module.finrank (FirstField p m) (firstInstantiationCode p m r (D p) α) : ℝ) /
              ((p ^ (m ^ 2) * (p ^ m - 1) : ℕ) : ℝ))
        else 0) (Filter.atTop ⊓ Filter.principal {p : ℕ | p.Prime}) := (rfl)

private lemma rs_relDist_ge {N : ℕ} (hN : 0 < N) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    1 - r ≤ ((N - Nat.ceil (r * (N : ℝ)) + 1 : ℕ) : ℝ) / (N : ℝ) ∧
      ((N - Nat.ceil (r * (N : ℝ)) + 1 : ℕ) : ℝ) / (N : ℝ) ≤ 1 := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hceil_le : Nat.ceil (r * (N : ℝ)) ≤ N := by rw [Nat.ceil_le]; nlinarith
  have hceil1 : 1 ≤ Nat.ceil (r * (N : ℝ)) :=
    Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (mul_pos hr0 hN_pos)).ne'
  have hceil_lt : (Nat.ceil (r * (N : ℝ)) : ℝ) < r * (N : ℝ) + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have hcast : ((N - Nat.ceil (r * (N : ℝ)) + 1 : ℕ) : ℝ) =
      (N : ℝ) - (Nat.ceil (r * (N : ℝ)) : ℝ) + 1 := by
    rw [Nat.cast_add, Nat.cast_sub hceil_le]; simp
  refine ⟨by rw [le_div_iff₀ hN_pos, hcast]; nlinarith,
    div_le_one_of_le₀ (by exact_mod_cast (by omega : N - Nat.ceil (r * (N : ℝ)) + 1 ≤ N))
      hN_pos.le⟩

/-- Finite-`p` relative minimum distance lower bound for the first instantiation (combining the
algebraic RS bound `1 - D / n` and the combinatorial Tanner expander bound
`(1 - r) ^ 2 - √(1 / p + 1 / (p ^ m - 1))`). -/
theorem firstInstantiation_distance_bound (p m : ℕ) [Fact p.Prime] (hm : 2 ≤ m)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) {D : ℕ} (hD : D ≤ p ^ (m ^ 2) * (p ^ m - 1))
    {α : FirstField p m}
    (hα : ∀ φ ∈ generatedAffineSubgroup (firstSubgroupG (FirstField p m) p m)
      (firstSubgroupH (FirstField p m) p m), φ α = α → φ = 1)
    (hne : evalCode
      (generatedAffineSubgroup (firstSubgroupG (FirstField p m) p m)
        (firstSubgroupH (FirstField p m) p m))
      α (firstGPoly (FirstField p m) p m) ((X : (FirstField p m)[X]) ^ (p ^ m - 1)) r D ≠ ⊥) :
    max (1 - (D : ℝ) / ((p ^ (m ^ 2) * (p ^ m - 1) : ℕ) : ℝ))
        ((1 - r) ^ 2 - Real.sqrt (1 / (p : ℝ) + 1 / ((p : ℝ) ^ m - 1))) ≤
      ((↑(evalCode
        (generatedAffineSubgroup (firstSubgroupG (FirstField p m) p m)
          (firstSubgroupH (FirstField p m) p m))
        α (firstGPoly (FirstField p m) p m) ((X : (FirstField p m)[X]) ^ (p ^ m - 1)) r D) :
          Set (orbit (generatedAffineSubgroup (firstSubgroupG (FirstField p m) p m)
            (firstSubgroupH (FirstField p m) p m)) α → FirstField p m)).hammingMinDist : ℝ) /
        ((p ^ (m ^ 2) * (p ^ m - 1) : ℕ) : ℝ) := by
  classical
  let _ := fintypeGeneratedAffine (firstSubgroupG (FirstField p m) p m)
    (firstSubgroupH (FirstField p m) p m)
  let _ : Fintype (firstSubgroupG (FirstField p m) p m) := Fintype.ofFinite _
  let _ : Fintype (firstSubgroupH (FirstField p m) p m) := Fintype.ofFinite _
  let _ : Fintype (translationSubgroup (firstSubgroupG (FirstField p m) p m)) :=
    Fintype.ofEquiv _ (translationSubgroupEquiv _)
  let _ : Fintype (scalingSubgroup (firstSubgroupH (FirstField p m) p m)) :=
    Fintype.ofEquiv _ (scalingSubgroupEquiv _)
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have horb_card : (orbit (firstA p m) α).card = p ^ (m ^ 2) * (p ^ m - 1) :=
    card_orbit_first p m hm hα
  have hA_card : Fintype.card (firstA p m) = p ^ (m ^ 2) * (p ^ m - 1) := by
    rw [← Nat.card_eq_fintype_card]; exact card_generatedAffineSubgroup_first p m hm
  have hn_pos : (0 : ℝ) < ((p ^ (m ^ 2) * (p ^ m - 1) : ℕ) : ℝ) := by
    have hpm : 1 < p ^ m := Nat.one_lt_pow (by omega) (by omega : 1 < p)
    exact Nat.cast_pos.mpr (Nat.mul_pos (pow_pos (by omega) _) (by omega))
  refine max_le ?_ ?_
  · have halg := hammingMinDist_evalCode_ge (firstA p m) α (firstGPoly (FirstField p m) p m)
      ((X : (FirstField p m)[X]) ^ (p ^ m - 1)) r hne (horb_card.symm ▸ hD)
    rw [horb_card] at halg
    have h1 : ((p ^ (m ^ 2) * (p ^ m - 1) - D : ℕ) : ℝ) ≤
        ((↑(firstInstantiationCode p m r D α) :
          Set (orbit (firstA p m) α → FirstField p m)).hammingMinDist : ℝ) := by
      exact_mod_cast le_trans (Nat.le_succ _) halg
    rw [Nat.cast_sub hD] at h1
    calc 1 - (D : ℝ) / ((p ^ (m ^ 2) * (p ^ m - 1) : ℕ) : ℝ)
        = (((p ^ (m ^ 2) * (p ^ m - 1) : ℕ) : ℝ) - (D : ℝ)) /
            ((p ^ (m ^ 2) * (p ^ m - 1) : ℕ) : ℝ) := by field_simp [hn_pos.ne']
      _ ≤ ((↑(firstInstantiationCode p m r D α) :
            Set (orbit (firstA p m) α → FirstField p m)).hammingMinDist : ℝ) /
            ((p ^ (m ^ 2) * (p ^ m - 1) : ℕ) : ℝ) :=
          div_le_div_of_nonneg_right h1 hn_pos.le
  · have hg_inv : IsInvariantPoly (translationSubgroup (firstSubgroupG (FirstField p m) p m))
        (firstGPoly (FirstField p m) p m) := by
      rw [← annihilatorPoly_firstSubgroupG hm (splits_firstGPoly_firstField p m)]
      exact isInvariantPoly_annihilatorPoly _
    have hg_deg : (firstGPoly (FirstField p m) p m).natDegree = p ^ m :=
      natDegree_firstGPoly hp2 hm
    have hg_pos : 0 < (firstGPoly (FirstField p m) p m).natDegree := by
      rw [hg_deg]; exact pow_pos (by omega) m
    have hh_inv : IsInvariantPoly (scalingSubgroup (firstSubgroupH (FirstField p m) p m))
        ((X : (FirstField p m)[X]) ^ (p ^ m - 1)) := by
      rw [← scalingPoly_firstSubgroupH (dvd_finrank_firstField p m (by omega))]
      exact isInvariantPoly_scalingPoly _
    have hh_deg : ((X : (FirstField p m)[X]) ^ (p ^ m - 1)).natDegree = p ^ m - 1 :=
      Polynomial.natDegree_X_pow _
    have hh_pos : 0 < ((X : (FirstField p m)[X]) ^ (p ^ m - 1)).natDegree := by
      rw [hh_deg]; have hpm : 1 < p ^ m := Nat.one_lt_pow (by omega) (by omega : 1 < p); omega
    have hG_card :
        Fintype.card (translationSubgroup (firstSubgroupG (FirstField p m) p m)) = p ^ m := by
      rw [card_translationSubgroup, card_firstSubgroupG hm (splits_firstGPoly_firstField p m)]
    have hH_card :
        Fintype.card (scalingSubgroup (firstSubgroupH (FirstField p m) p m)) = p ^ m - 1 := by
      rw [card_scalingSubgroup, card_firstSubgroupH (dvd_finrank_firstField p m (by omega))]
    have hg_ceil : Nat.ceil (r * (firstGPoly (FirstField p m) p m).natDegree) ≤
        Fintype.card (translationSubgroup (firstSubgroupG (FirstField p m) p m)) := by
      rw [hG_card, hg_deg, Nat.ceil_le]; nlinarith [Nat.cast_nonneg (α := ℝ) (p ^ m)]
    have hh_ceil : Nat.ceil (r * ((X : (FirstField p m)[X]) ^ (p ^ m - 1)).natDegree) ≤
        Fintype.card (scalingSubgroup (firstSubgroupH (FirstField p m) p m)) := by
      rw [hH_card, hh_deg, Nat.ceil_le]; nlinarith [Nat.cast_nonneg (α := ℝ) (p ^ m - 1)]
    have hexp := evalCode_hammingMinDist_expander_ge hα
      (translationSubgroup_le_generatedAffineSubgroup (firstSubgroupG (FirstField p m) p m)
        (firstSubgroupH (FirstField p m) p m))
      (scalingSubgroup_le_generatedAffineSubgroup (firstSubgroupG (FirstField p m) p m)
        (firstSubgroupH (FirstField p m) p m))
      hg_inv hg_pos hg_ceil hh_inv hh_pos hh_ceil hne
    dsimp only at hexp
    rw [hA_card, ← translationSubgroupIn_eq, ← scalingSubgroupIn_eq] at hexp
    obtain ⟨hδL_ge, hδL_le1⟩ :=
      rs_relDist_ge (N := Fintype.card (translationSubgroup (firstSubgroupG (FirstField p m) p m)))
        Fintype.card_pos hr0 hr1
    obtain ⟨hδR_ge, hδR_le1⟩ :=
      rs_relDist_ge (N := Fintype.card (scalingSubgroup (firstSubgroupH (FirstField p m) p m)))
        Fintype.card_pos hr0 hr1
    have hG_deg_eq : Fintype.card (translationSubgroup (firstSubgroupG (FirstField p m) p m)) =
        (firstGPoly (FirstField p m) p m).natDegree := hG_card.trans hg_deg.symm
    have hH_deg_eq : Fintype.card (scalingSubgroup (firstSubgroupH (FirstField p m) p m)) =
        ((X : (FirstField p m)[X]) ^ (p ^ m - 1)).natDegree := hH_card.trans hh_deg.symm
    rw [← hG_deg_eq] at hexp; rw [← hH_deg_eq] at hexp
    set δL : ℝ :=
      ((Fintype.card (translationSubgroup (firstSubgroupG (FirstField p m) p m)) -
        Nat.ceil (r * Fintype.card (translationSubgroup (firstSubgroupG (FirstField p m) p m))) +
          1 : ℕ) : ℝ) /
      (Fintype.card (translationSubgroup (firstSubgroupG (FirstField p m) p m)) : ℝ)
    set δR : ℝ :=
      ((Fintype.card (scalingSubgroup (firstSubgroupH (FirstField p m) p m)) -
        Nat.ceil (r * Fintype.card (scalingSubgroup (firstSubgroupH (FirstField p m) p m))) +
          1 : ℕ) : ℝ) /
      (Fintype.card (scalingSubgroup (firstSubgroupH (FirstField p m) p m)) : ℝ)
    have hprod_ge : (1 - r) ^ 2 ≤ δL * δR := by
      rw [sq]; exact mul_le_mul hδL_ge hδR_ge (by linarith) (le_trans (by linarith) hδL_ge)
    have hsqrt_le1 : Real.sqrt (δL * δR) ≤ 1 := Real.sqrt_le_one.mpr (by nlinarith)
    have hσ₂_le := secondSingularValue_first_le p m hm
    have hσ₂_nonneg := secondSingularValue_nonneg
      (normBiAdjOp
        (translationSubgroupIn (firstSubgroupG (FirstField p m) p m)
          (firstSubgroupH (FirstField p m) p m))
        (scalingSubgroupIn (firstSubgroupG (FirstField p m) p m)
          (firstSubgroupH (FirstField p m) p m)))
    exact le_trans (by nlinarith) hexp

/-- Finite-`p` dimension lower bound for `evalCode` in the first instantiation. -/
theorem firstInstantiation_rate_bound (p m : ℕ) [Fact p.Prime] (hm : 2 ≤ m)
    {r r' ρ' : ℝ} (hr1 : r ≤ 1) (hr' : r' ≤ r - ((m ^ 2 + 1 : ℝ) / (p : ℝ)))
    {D : ℕ} (hρ' : ρ' ≤ (D : ℝ) / ((p : ℝ) ^ (m ^ 2 + m)) - 1 / (p : ℝ))
    (hD : D ≤ p ^ (m ^ 2) * (p ^ m - 1))
    {α : FirstField p m}
    (hα : ∀ φ ∈ generatedAffineSubgroup (firstSubgroupG (FirstField p m) p m)
      (firstSubgroupH (FirstField p m) p m), φ α = α → φ = 1) :
    (@Finset.filter _ (fun q : (Fin (m ^ 2 - 2 * m) → Fin p) × (Fin (2 * m) → Fin p) ×
        Fin (p ^ m) ↦
      ((fun i ↦ (q.2.1 i : ℝ) / (p : ℝ)), (q.2.2 : ℝ) / (p : ℝ) ^ m) ∈
        firstPolytope (2 * m) r' ρ')
      (fun _ ↦ Classical.propDecidable _) Finset.univ).card ≤
      Module.finrank (FirstField p m) (evalCode
        (generatedAffineSubgroup (firstSubgroupG (FirstField p m) p m)
          (firstSubgroupH (FirstField p m) p m))
        α (firstGPoly (FirstField p m) p m) ((X : (FirstField p m)[X]) ^ (p ^ m - 1)) r D) := by
  rw [finrank_evalCode _ α _ _ r (by rw [card_orbit_first p m hm hα]; exact hD)]
  exact finrank_messageSpace_first_ge hm hr1 hr' hρ'

private lemma tendsto_first_local_scaling {m : ℕ} (hm : 2 ≤ m) :
    Filter.Tendsto
      (fun p : ℕ ↦ ((p ^ m : ℕ) : ℝ) /
        (((p ^ (m ^ 2) * (p ^ m - 1) : ℕ) : ℝ) ^ ((1 : ℝ) / ((m + 1 : ℕ) : ℝ))))
      primeAtTop (nhds 1) ∧
    Filter.Tendsto
      (fun p : ℕ ↦ ((p ^ m - 1 : ℕ) : ℝ) /
        (((p ^ (m ^ 2) * (p ^ m - 1) : ℕ) : ℝ) ^ ((1 : ℝ) / ((m + 1 : ℕ) : ℝ))))
      primeAtTop (nhds 1) := by
  have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have hinv_m : Filter.Tendsto (fun p : ℕ ↦ 1 / (p : ℝ) ^ m) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop
      ((Filter.tendsto_pow_atTop (α := ℝ) (by omega : m ≠ 0)).comp tendsto_natCast_atTop_atTop)
  have hfac_lim : Filter.Tendsto (fun p : ℕ ↦ 1 - 1 / (p : ℝ) ^ m) Filter.atTop (nhds 1) := by
    simpa using tendsto_const_nhds.sub hinv_m
  have hpow_lim : Filter.Tendsto
      (fun p : ℕ ↦ (1 - 1 / (p : ℝ) ^ m) ^ ((1 : ℝ) / ((m + 1 : ℕ) : ℝ)))
      Filter.atTop (nhds 1) := by
    conv_rhs => rw [← Real.one_rpow ((1 : ℝ) / ((m + 1 : ℕ) : ℝ))]
    exact ((Real.continuousAt_rpow_const (1 : ℝ) ((1 : ℝ) / ((m + 1 : ℕ) : ℝ))
      (Or.inl one_ne_zero)).tendsto).comp hfac_lim
  have hG_lim : Filter.Tendsto
      (fun p : ℕ ↦ ((p ^ m : ℕ) : ℝ) /
        (((p ^ (m ^ 2) * (p ^ m - 1) : ℕ) : ℝ) ^ ((1 : ℝ) / ((m + 1 : ℕ) : ℝ))))
      primeAtTop (nhds 1) := by
    have hinv_lim : Filter.Tendsto
        (fun p : ℕ ↦ ((1 - 1 / (p : ℝ) ^ m) ^ ((1 : ℝ) / ((m + 1 : ℕ) : ℝ)))⁻¹)
        primeAtTop (nhds 1) := by
      simpa using (hpow_lim.mono_left (inf_le_left : primeAtTop ≤ Filter.atTop)).inv₀ one_ne_zero
    refine hinv_lim.congr' ?_
    filter_upwards [Filter.mem_inf_of_left (Filter.eventually_ge_atTop 2)] with p hp
    have hp0 : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
    have hpm_pos : (0 : ℝ) < (p : ℝ) ^ m := pow_pos hp0 m
    have hfac_pos : 0 < 1 - 1 / (p : ℝ) ^ m := by
      rw [sub_pos, div_lt_one hpm_pos]
      exact_mod_cast Nat.one_lt_pow (by omega) (by omega : 1 < p)
    have hcast_n : ((p ^ (m ^ 2) * (p ^ m - 1) : ℕ) : ℝ) =
        ((p : ℝ) ^ m) ^ (m + 1) * (1 - 1 / (p : ℝ) ^ m) := by
      rw [Nat.cast_mul, Nat.cast_sub (Nat.one_le_pow m p (by omega)), Nat.cast_pow, Nat.cast_pow,
        Nat.cast_one, ← pow_mul, show m * (m + 1) = m ^ 2 + m by ring, pow_add]
      field_simp [hpm_pos.ne']
    rw [Nat.cast_pow, hcast_n, Real.mul_rpow (pow_nonneg hpm_pos.le _) hfac_pos.le,
      ← Real.rpow_natCast ((p : ℝ) ^ m) (m + 1), ← Real.rpow_mul hpm_pos.le,
      mul_one_div_cancel hm1_pos.ne', Real.rpow_one, div_mul_cancel_left₀ hpm_pos.ne', one_div]
  refine ⟨hG_lim, ?_⟩
  have hprod : Filter.Tendsto
      (fun p : ℕ ↦ (1 - 1 / (p : ℝ) ^ m) *
        (((p ^ m : ℕ) : ℝ) /
          (((p ^ (m ^ 2) * (p ^ m - 1) : ℕ) : ℝ) ^ ((1 : ℝ) / ((m + 1 : ℕ) : ℝ)))))
      primeAtTop (nhds 1) := by
    simpa using (hfac_lim.mono_left (inf_le_left : primeAtTop ≤ Filter.atTop)).mul hG_lim
  refine hprod.congr' ?_
  filter_upwards [Filter.mem_inf_of_left (Filter.eventually_ge_atTop 2)] with p hp
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  rw [Nat.cast_sub (Nat.one_le_pow m p (by omega)), Nat.cast_pow, Nat.cast_one, mul_div_assoc']
  congr 1; field_simp [(pow_pos hp0 m).ne']

private lemma tendsto_first_local_params {m : ℕ} (hm : 2 ≤ m) {r : ℝ} (hr0 : 0 ≤ r)
    (hr1 : r ≤ 1) :
    Filter.Tendsto (fun p : ℕ ↦ (Nat.ceil (r * ((p ^ m : ℕ) : ℝ)) : ℝ) / ((p ^ m : ℕ) : ℝ))
      primeAtTop (nhds r) ∧
    Filter.Tendsto
      (fun p : ℕ ↦ (Nat.ceil (r * ((p ^ m - 1 : ℕ) : ℝ)) : ℝ) / ((p ^ m - 1 : ℕ) : ℝ))
      primeAtTop (nhds r) ∧
    Filter.Tendsto
      (fun p : ℕ ↦ (((p ^ m - Nat.ceil (r * ((p ^ m : ℕ) : ℝ)) + 1 : ℕ) : ℝ) /
        ((p ^ m : ℕ) : ℝ)))
      primeAtTop (nhds (1 - r)) ∧
    Filter.Tendsto
      (fun p : ℕ ↦ ((((p ^ m - 1) - Nat.ceil (r * ((p ^ m - 1 : ℕ) : ℝ)) + 1 : ℕ) : ℝ) /
        ((p ^ m - 1 : ℕ) : ℝ)))
      primeAtTop (nhds (1 - r)) := by
  have hceil_lim : ∀ (f : ℕ → ℕ),
      Filter.Tendsto (fun p : ℕ ↦ (f p : ℝ)) Filter.atTop Filter.atTop →
      Filter.Tendsto (fun p : ℕ ↦ (Nat.ceil (r * (f p : ℝ)) : ℝ) / (f p : ℝ))
        primeAtTop (nhds r) := by
    intro f hf
    have hinv : Filter.Tendsto (fun p : ℕ ↦ 1 / (f p : ℝ)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop hf
    have hup : Filter.Tendsto (fun p : ℕ ↦ r + 1 / (f p : ℝ)) Filter.atTop (nhds r) := by
      simpa using tendsto_const_nhds.add hinv
    refine (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_).mono_left
      (inf_le_left : primeAtTop ≤ Filter.atTop)
    · filter_upwards [hf.eventually (Filter.eventually_gt_atTop 0)] with p hp
      rw [le_div_iff₀ hp]; exact Nat.le_ceil _
    · filter_upwards [hf.eventually (Filter.eventually_gt_atTop 0)] with p hp
      rw [div_le_iff₀ hp, add_mul, one_div_mul_cancel hp.ne']
      exact (Nat.ceil_lt_add_one (mul_nonneg hr0 hp.le)).le
  have hpm_atTop : Filter.Tendsto (fun p : ℕ ↦ ((p ^ m : ℕ) : ℝ)) Filter.atTop Filter.atTop :=
    ((Filter.tendsto_pow_atTop (α := ℝ) (by omega : m ≠ 0)).comp
      tendsto_natCast_atTop_atTop).congr fun p ↦ (Nat.cast_pow p m).symm
  have hpm1_atTop :
      Filter.Tendsto (fun p : ℕ ↦ ((p ^ m - 1 : ℕ) : ℝ)) Filter.atTop Filter.atTop := by
    refine (Filter.tendsto_atTop_add_const_right Filter.atTop (-1 : ℝ) hpm_atTop).congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with p hp
    rw [Nat.cast_sub (Nat.one_le_pow m p hp), Nat.cast_one, sub_eq_add_neg]
  have hdist_lim : ∀ (f : ℕ → ℕ),
      Filter.Tendsto (fun p : ℕ ↦ (f p : ℝ)) Filter.atTop Filter.atTop →
      Filter.Tendsto (fun p : ℕ ↦ (Nat.ceil (r * (f p : ℝ)) : ℝ) / (f p : ℝ))
        primeAtTop (nhds r) →
      Filter.Tendsto
        (fun p : ℕ ↦ ((f p - Nat.ceil (r * (f p : ℝ)) + 1 : ℕ) : ℝ) / (f p : ℝ))
        primeAtTop (nhds (1 - r)) := by
    intro f hf hrate
    have hinv : Filter.Tendsto (fun p : ℕ ↦ 1 / (f p : ℝ)) primeAtTop (nhds 0) :=
      (tendsto_const_nhds.div_atTop hf).mono_left (inf_le_left : primeAtTop ≤ Filter.atTop)
    have hcomb : Filter.Tendsto
        (fun p : ℕ ↦ 1 - (Nat.ceil (r * (f p : ℝ)) : ℝ) / (f p : ℝ) + 1 / (f p : ℝ))
        primeAtTop (nhds (1 - r)) := by
      simpa using (tendsto_const_nhds.sub hrate).add hinv
    refine hcomb.congr' ?_
    filter_upwards [(hf.eventually (Filter.eventually_gt_atTop 1)).filter_mono
      (inf_le_left : primeAtTop ≤ Filter.atTop)] with p hp
    have hceil_le : Nat.ceil (r * (f p : ℝ)) ≤ f p := by rw [Nat.ceil_le]; nlinarith
    rw [Nat.cast_add, Nat.cast_sub hceil_le, Nat.cast_one]
    field_simp [(zero_lt_one.trans hp).ne']
  exact ⟨hceil_lim _ hpm_atTop, hceil_lim _ hpm1_atTop,
    hdist_lim _ hpm_atTop (hceil_lim _ hpm_atTop),
    hdist_lim _ hpm1_atTop (hceil_lim _ hpm1_atTop)⟩

private lemma eventually_tightened_first {m : ℕ} (hm : 2 ≤ m) {r ρ ε : ℝ} (hε : 0 < ε)
    (D : ℕ → ℕ)
    (hD_lim : Filter.Tendsto
      (fun p : ℕ ↦ (D p : ℝ) / ((p : ℝ) ^ (m ^ 2) * ((p : ℝ) ^ m - 1))) primeAtTop (nhds ρ)) :
    ∀ᶠ p : ℕ in primeAtTop,
      p.Prime ∧ r - ε ≤ r - ((m ^ 2 + 1 : ℝ) / (p : ℝ)) ∧
        ρ - ε ≤ (D p : ℝ) / ((p : ℝ) ^ (m ^ 2 + m)) - 1 / (p : ℝ) := by
  have hp_prime : ∀ᶠ p : ℕ in primeAtTop, p.Prime :=
    Filter.mem_inf_of_right (Filter.mem_principal_self _)
  have h1 : ∀ᶠ p : ℕ in primeAtTop, r - ε ≤ r - ((m ^ 2 + 1 : ℝ) / (p : ℝ)) := by
    refine Filter.mem_inf_of_left ?_
    have ht : Filter.Tendsto (fun p : ℕ ↦ ((m ^ 2 + 1 : ℝ) / (p : ℝ))) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    filter_upwards [ht.eventually (gt_mem_nhds hε)] with p hp; linarith
  have hb' : Filter.Tendsto (fun p : ℕ ↦ 1 / (p : ℝ)) primeAtTop (nhds 0) :=
    (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).mono_left
      (inf_le_left : primeAtTop ≤ Filter.atTop)
  have ha' : Filter.Tendsto (fun p : ℕ ↦ ((p : ℝ) ^ m - 1) / (p : ℝ) ^ m) primeAtTop (nhds 1) := by
    have hinv_m : Filter.Tendsto (fun p : ℕ ↦ 1 / (p : ℝ) ^ m) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop
        ((Filter.tendsto_pow_atTop (α := ℝ) (by omega : m ≠ 0)).comp tendsto_natCast_atTop_atTop)
    refine ((by simpa using tendsto_const_nhds.sub hinv_m :
        Filter.Tendsto (fun p : ℕ ↦ 1 - 1 / (p : ℝ) ^ m) Filter.atTop (nhds 1)).mono_left
      (inf_le_left : primeAtTop ≤ Filter.atTop)).congr' ?_
    filter_upwards [Filter.mem_inf_of_left (Filter.eventually_ge_atTop 2)] with p hp
    have hp0 : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
    field_simp [(pow_pos hp0 m).ne']
  have hprod : Filter.Tendsto
      (fun p : ℕ ↦ ((D p : ℝ) / ((p : ℝ) ^ (m ^ 2) * ((p : ℝ) ^ m - 1))) *
        (((p : ℝ) ^ m - 1) / (p : ℝ) ^ m) - 1 / (p : ℝ))
      primeAtTop (nhds (ρ * 1 - 0)) := (hD_lim.mul ha').sub hb'
  have hrew : ∀ᶠ p : ℕ in primeAtTop,
      ((D p : ℝ) / ((p : ℝ) ^ (m ^ 2) * ((p : ℝ) ^ m - 1))) *
        (((p : ℝ) ^ m - 1) / (p : ℝ) ^ m) - 1 / (p : ℝ) =
      (D p : ℝ) / ((p : ℝ) ^ (m ^ 2 + m)) - 1 / (p : ℝ) := by
    filter_upwards [hp_prime] with p hp
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
    have hpm1 : (1 : ℝ) < (p : ℝ) ^ m := by exact_mod_cast Nat.one_lt_pow (by omega) hp.one_lt
    rw [pow_add]
    field_simp [(pow_pos hp0 (m ^ 2)).ne', (pow_pos hp0 m).ne', (sub_pos.mpr hpm1).ne']
  filter_upwards [hp_prime, h1, hprod.eventually (lt_mem_nhds (by linarith : ρ - ε < ρ * 1 - 0)),
    hrew] with p hp hr_p hlt heq
  exact ⟨hp, hr_p, by linarith⟩

/-- Theorem 4.3 (Section 4.2): for fixed `m ≥ 2`, `r ∈ (0, 1)`,
`0 < ρ`, and degree bounds `D(p) ≤ n(p) = p ^ (m ^ 2) * (p ^ m - 1)` with `D(p) / n(p) → ρ` as
`p → ∞` through primes (so automatically `ρ ∈ (0, 1]`), the first instantiation yields an explicit
family of expander codes of block length `n(p)` with:
1. left and right local RS lengths `|G| = p ^ m` and `|H| = p ^ m - 1` scaling as
   `Θ(n(p) ^ (1 / (m + 1)))`, local rates tending to `r`, and local relative distances tending
   to `1 - r`;
2. asymptotic global relative distance `δ ≥ max (1 - ρ) ((1 - r) ^ 2)`;
3. asymptotic global rate `R ≥ (r ^ (2 * m + 1) - max 0 (r - ρ) ^ (2 * m + 1)) / (2 * m + 1)!`. -/
theorem thm_optimized_construction {m : ℕ} (hm : 2 ≤ m) {r ρ : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) (hρ0 : 0 < ρ)
    (D : ℕ → ℕ)
    (hD_le : ∀ p : ℕ, p.Prime → D p ≤ p ^ (m ^ 2) * (p ^ m - 1))
    (hD_lim : Filter.Tendsto
      (fun p : ℕ ↦ (D p : ℝ) / ((p : ℝ) ^ (m ^ 2) * ((p : ℝ) ^ m - 1)))
      (Filter.atTop ⊓ Filter.principal {p : ℕ | p.Prime}) (nhds ρ)) :
    let l := Filter.atTop ⊓ Filter.principal {p : ℕ | p.Prime}
    let n : ℕ → ℕ := fun p ↦ p ^ (m ^ 2) * (p ^ m - 1)
    (∀ (p : ℕ) [Fact p.Prime],
      let α := Classical.choose (exists_alpha_first p m hm)
      let A := generatedAffineSubgroup (firstSubgroupG (FirstField p m) p m)
        (firstSubgroupH (FirstField p m) p m)
      (orbit A α).card = n p ∧
      Nat.card (translationSubgroup (firstSubgroupG (FirstField p m) p m)) = p ^ m ∧
      Nat.card (scalingSubgroup (firstSubgroupH (FirstField p m) p m)) = p ^ m - 1) ∧
    Filter.Tendsto
      (fun p : ℕ ↦ ((p ^ m : ℕ) : ℝ) / ((n p : ℝ) ^ ((1 : ℝ) / ((m + 1 : ℕ) : ℝ))))
      l (nhds 1) ∧
    Filter.Tendsto
      (fun p : ℕ ↦ ((p ^ m - 1 : ℕ) : ℝ) / ((n p : ℝ) ^ ((1 : ℝ) / ((m + 1 : ℕ) : ℝ))))
      l (nhds 1) ∧
    Filter.Tendsto (fun p : ℕ ↦ (Nat.ceil (r * ((p ^ m : ℕ) : ℝ)) : ℝ) / ((p ^ m : ℕ) : ℝ))
      l (nhds r) ∧
    Filter.Tendsto
      (fun p : ℕ ↦ (Nat.ceil (r * ((p ^ m - 1 : ℕ) : ℝ)) : ℝ) / ((p ^ m - 1 : ℕ) : ℝ))
      l (nhds r) ∧
    Filter.Tendsto
      (fun p : ℕ ↦ (((p ^ m - Nat.ceil (r * ((p ^ m : ℕ) : ℝ)) + 1 : ℕ) : ℝ) /
        ((p ^ m : ℕ) : ℝ)))
      l (nhds (1 - r)) ∧
    Filter.Tendsto
      (fun p : ℕ ↦ ((((p ^ m - 1) - Nat.ceil (r * ((p ^ m - 1 : ℕ) : ℝ)) + 1 : ℕ) : ℝ) /
        ((p ^ m - 1 : ℕ) : ℝ)))
      l (nhds (1 - r)) ∧
    ENNReal.ofReal (max (1 - ρ) ((1 - r) ^ 2)) ≤ firstInstantiationAsymptoticDist hm r D ∧
    ENNReal.ofReal ((r ^ (2 * m + 1) - (max 0 (r - ρ)) ^ (2 * m + 1)) /
        ((2 * m + 1).factorial : ℝ)) ≤ firstInstantiationAsymptoticRate hm r D := by
  classical
  intro l n
  have hl_neBot : Filter.NeBot l := Filter.frequently_iff_neBot.mp
    (Filter.frequently_atTop.mpr fun k ↦
      let ⟨p, hkp, hp⟩ := Nat.exists_infinite_primes k; ⟨p, hkp, hp⟩)
  have hcards : ∀ (p : ℕ) [Fact p.Prime],
      let α := Classical.choose (exists_alpha_first p m hm)
      let A := firstA p m
      (orbit A α).card = n p ∧
      Nat.card (translationSubgroup (firstSubgroupG (FirstField p m) p m)) = p ^ m ∧
      Nat.card (scalingSubgroup (firstSubgroupH (FirstField p m) p m)) = p ^ m - 1 := by
    intro p _ α A
    let _ : Fintype (firstSubgroupG (FirstField p m) p m) := Fintype.ofFinite _
    let _ : Fintype (firstSubgroupH (FirstField p m) p m) := Fintype.ofFinite _
    let _ : Fintype (translationSubgroup (firstSubgroupG (FirstField p m) p m)) :=
      Fintype.ofEquiv _ (translationSubgroupEquiv _)
    let _ : Fintype (scalingSubgroup (firstSubgroupH (FirstField p m) p m)) :=
      Fintype.ofEquiv _ (scalingSubgroupEquiv _)
    refine ⟨card_orbit_first p m hm (Classical.choose_spec (exists_alpha_first p m hm)), ?_, ?_⟩
    · rw [Nat.card_eq_fintype_card, card_translationSubgroup,
        card_firstSubgroupG hm (splits_firstGPoly_firstField p m)]
    · rw [Nat.card_eq_fintype_card, card_scalingSubgroup,
        card_firstSubgroupH (dvd_finrank_firstField p m (by omega))]
  obtain ⟨hscaleG, hscaleH⟩ := tendsto_first_local_scaling hm
  obtain ⟨hrateG, hrateH, hdistG, hdistH⟩ := tendsto_first_local_params hm hr0.le hr1.le
  have hev_ne : ∀ᶠ p : ℕ in l, ∀ [Fact p.Prime],
      firstInstantiationCode p m r (D p) (Classical.choose (exists_alpha_first p m hm)) ≠ ⊥ := by
    let ε := min (r / 2) (ρ / 2)
    have hε : 0 < ε := lt_min (by linarith) (by linarith)
    filter_upwards [eventually_tightened_first (r := r) (ρ := ρ) hm hε D hD_lim] with
      p ⟨hp, hr_p, hρ_p⟩ _
    have hle := firstInstantiation_rate_bound p m hm hr1.le
      (r' := r / 2) (ρ' := ρ / 2) (by linarith [min_le_left (r / 2) (ρ / 2)])
      (by linarith [min_le_right (r / 2) (ρ / 2)]) (hD_le p hp)
      (Classical.choose_spec (exists_alpha_first p m hm))
    let q₀ : (Fin (m ^ 2 - 2 * m) → Fin p) × (Fin (2 * m) → Fin p) × Fin (p ^ m) :=
      (fun _ ↦ ⟨0, hp.pos⟩, fun _ ↦ ⟨0, hp.pos⟩, ⟨0, pow_pos hp.pos m⟩)
    have hq₀_mem : q₀ ∈ @Finset.filter _ (fun q : (Fin (m ^ 2 - 2 * m) → Fin p) ×
        (Fin (2 * m) → Fin p) × Fin (p ^ m) ↦
      ((fun i ↦ (q.2.1 i : ℝ) / (p : ℝ)), (q.2.2 : ℝ) / (p : ℝ) ^ m) ∈
        firstPolytope (2 * m) (r / 2) (ρ / 2))
      (fun _ ↦ Classical.propDecidable _) Finset.univ := by
      simp [q₀, mem_firstPolytope_iff, hr0, hρ0]
    have hrankC : 1 ≤ Module.finrank (FirstField p m)
        (firstInstantiationCode p m r (D p) (Classical.choose (exists_alpha_first p m hm))) :=
      le_trans (Finset.one_le_card.mpr ⟨q₀, hq₀_mem⟩) hle
    intro hbot; rw [hbot, finrank_bot] at hrankC; omega
  have hdist_alg : ENNReal.ofReal (1 - ρ) ≤ firstInstantiationAsymptoticDist hm r D := by
    have hlim1 : Filter.Tendsto
        (fun p : ℕ ↦ ENNReal.ofReal (1 - (D p : ℝ) / ((p : ℝ) ^ (m ^ 2) * ((p : ℝ) ^ m - 1))))
        l (nhds (ENNReal.ofReal (1 - ρ))) :=
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp (tendsto_const_nhds.sub hD_lim)
    rw [firstInstantiationAsymptoticDist_def, ← hlim1.liminf_eq]
    refine Filter.liminf_le_liminf ?_
    filter_upwards [Filter.mem_inf_of_right (Filter.mem_principal_self _), hev_ne] with p hp hne
    simp only [hp, ↓reduceDIte]
    let _ : Fact p.Prime := ⟨hp⟩
    have hcast_n : ((p ^ (m ^ 2) * (p ^ m - 1) : ℕ) : ℝ) =
        (p : ℝ) ^ (m ^ 2) * ((p : ℝ) ^ m - 1) := by
      rw [Nat.cast_mul, Nat.cast_sub (Nat.one_le_pow m p hp.pos)]; simp
    rw [← hcast_n]
    exact ENNReal.ofReal_le_ofReal (le_trans (le_max_left _ _)
      (firstInstantiation_distance_bound p m hm hr0 hr1 (hD_le p hp)
        (Classical.choose_spec (exists_alpha_first p m hm)) hne))
  have hdist_exp : ENNReal.ofReal ((1 - r) ^ 2) ≤ firstInstantiationAsymptoticDist hm r D := by
    have hsqrt : Filter.Tendsto
        (fun p : ℕ ↦ Real.sqrt (1 / (p : ℝ) + 1 / ((p : ℝ) ^ m - 1))) l (nhds 0) := by
      rw [← Real.sqrt_zero]
      exact (Real.continuous_sqrt.continuousAt (x := 0)).tendsto.comp
        (tendsto_primeAtTop_inv_sub m hm)
    have hlim2 : Filter.Tendsto
        (fun p : ℕ ↦ ENNReal.ofReal
          ((1 - r) ^ 2 - Real.sqrt (1 / (p : ℝ) + 1 / ((p : ℝ) ^ m - 1))))
        l (nhds (ENNReal.ofReal ((1 - r) ^ 2))) :=
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        (by simpa using tendsto_const_nhds.sub hsqrt)
    rw [firstInstantiationAsymptoticDist_def, ← hlim2.liminf_eq]
    refine Filter.liminf_le_liminf ?_
    filter_upwards [Filter.mem_inf_of_right (Filter.mem_principal_self _), hev_ne] with p hp hne
    simp only [hp, ↓reduceDIte]
    let _ : Fact p.Prime := ⟨hp⟩
    exact ENNReal.ofReal_le_ofReal (le_trans (le_max_right _ _)
      (firstInstantiation_distance_bound p m hm hr0 hr1 (hD_le p hp)
        (Classical.choose_spec (exists_alpha_first p m hm)) hne))
  have hdist_max : ENNReal.ofReal (max (1 - ρ) ((1 - r) ^ 2)) ≤
      firstInstantiationAsymptoticDist hm r D := by
    rcases le_total (1 - ρ) ((1 - r) ^ 2) with hle | hle
    · rw [max_eq_right hle]; exact hdist_exp
    · rw [max_eq_left hle]; exact hdist_alg
  have hrate_eps : ∀ ε : ℝ, 0 < ε → ε < min r ρ →
      ENNReal.ofReal (((r - ε) ^ (2 * m + 1) - (max 0 (r - ρ)) ^ (2 * m + 1)) /
        ((2 * m + 1).factorial : ℝ)) ≤ firstInstantiationAsymptoticRate hm r D := by
    intro ε hε0 hε_min
    have hrε_pos : 0 < r - ε := by linarith [(lt_min_iff.mp hε_min).1]
    have hρε_pos : 0 < ρ - ε := by linarith [(lt_min_iff.mp hε_min).2]
    have hrε_le1 : r - ε ≤ 1 := by linarith
    rw [firstInstantiationAsymptoticRate_def]
    have hev : ∀ᶠ p : ℕ in l,
        ENNReal.ofReal
          (((@Finset.filter _ (fun q : (Fin (m ^ 2 - 2 * m) → Fin p) ×
              (Fin (2 * m) → Fin p) × Fin (p ^ m) ↦
            ((fun i ↦ (q.2.1 i : ℝ) / (p : ℝ)), (q.2.2 : ℝ) / (p : ℝ) ^ m) ∈
              firstPolytope (2 * m) (r - ε) (ρ - ε))
            (fun _ ↦ Classical.propDecidable _) Finset.univ).card : ℝ) /
            ((p : ℝ) ^ (m ^ 2 + m))) ≤
        if hp : p.Prime then
          let _ : Fact p.Prime := ⟨hp⟩
          let α := Classical.choose (exists_alpha_first p m hm)
          ENNReal.ofReal
            ((Module.finrank (FirstField p m) (firstInstantiationCode p m r (D p) α) : ℝ) /
              ((p ^ (m ^ 2) * (p ^ m - 1) : ℕ) : ℝ))
        else 0 := by
      filter_upwards [eventually_tightened_first (r := r) (ρ := ρ) hm hε0 D hD_lim] with
        p ⟨hp, hr_p, hρ_p⟩
      simp only [hp, ↓reduceDIte]
      let _ : Fact p.Prime := ⟨hp⟩
      let α := Classical.choose (exists_alpha_first p m hm)
      refine ENNReal.ofReal_le_ofReal ?_
      have hcard : ((@Finset.filter _ (fun q : (Fin (m ^ 2 - 2 * m) → Fin p) ×
          (Fin (2 * m) → Fin p) × Fin (p ^ m) ↦
        ((fun i ↦ (q.2.1 i : ℝ) / (p : ℝ)), (q.2.2 : ℝ) / (p : ℝ) ^ m) ∈
          firstPolytope (2 * m) (r - ε) (ρ - ε))
        (fun _ ↦ Classical.propDecidable _) Finset.univ).card : ℝ) ≤
          (Module.finrank (FirstField p m) (firstInstantiationCode p m r (D p) α) : ℝ) := by
        exact_mod_cast firstInstantiation_rate_bound p m hm hr1.le hr_p hρ_p (hD_le p hp)
          (Classical.choose_spec (exists_alpha_first p m hm))
      have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
      have hpm1_pos : (0 : ℝ) < (p : ℝ) ^ m - 1 := by
        have : (1 : ℝ) < (p : ℝ) ^ m := by exact_mod_cast Nat.one_lt_pow (by omega) hp.one_lt
        linarith
      have hcast_n : ((p ^ (m ^ 2) * (p ^ m - 1) : ℕ) : ℝ) =
          (p : ℝ) ^ (m ^ 2) * ((p : ℝ) ^ m - 1) := by
        rw [Nat.cast_mul, Nat.cast_sub (Nat.one_le_pow m p hp.pos)]; simp
      have hden_le : ((p ^ (m ^ 2) * (p ^ m - 1) : ℕ) : ℝ) ≤ (p : ℝ) ^ (m ^ 2 + m) := by
        rw [hcast_n, pow_add]; nlinarith [pow_pos hp0 (m ^ 2), pow_pos hp0 m]
      calc ((@Finset.filter _ _ _ Finset.univ).card : ℝ) / ((p : ℝ) ^ (m ^ 2 + m))
          ≤ (Module.finrank (FirstField p m) _ : ℝ) / ((p : ℝ) ^ (m ^ 2 + m)) :=
            div_le_div_of_nonneg_right hcard (pow_pos hp0 _).le
        _ ≤ (Module.finrank (FirstField p m) _ : ℝ) /
              ((p ^ (m ^ 2) * (p ^ m - 1) : ℕ) : ℝ) := by
            rw [hcast_n]
            exact div_le_div_of_nonneg_left (Nat.cast_nonneg _)
              (mul_pos (pow_pos hp0 _) hpm1_pos) (by rw [← hcast_n]; exact hden_le)
    have hvol := volume_firstPolytope_toReal (C := 2 * m) (by omega) hrε_pos hρε_pos
    rw [show (r - ε) - (ρ - ε) = r - ρ by ring] at hvol
    calc ENNReal.ofReal (((r - ε) ^ (2 * m + 1) - (max 0 (r - ρ)) ^ (2 * m + 1)) /
            ((2 * m + 1).factorial : ℝ))
        = ENNReal.ofReal
            ((MeasureTheory.volume (firstPolytope (2 * m) (r - ε) (ρ - ε))).toReal) := by
          rw [hvol]
      _ ≤ Filter.liminf (fun p : ℕ ↦
            ENNReal.ofReal
              (((@Finset.filter _ (fun q : (Fin (m ^ 2 - 2 * m) → Fin p) ×
                  (Fin (2 * m) → Fin p) × Fin (p ^ m) ↦
                ((fun i ↦ (q.2.1 i : ℝ) / (p : ℝ)), (q.2.2 : ℝ) / (p : ℝ) ^ m) ∈
                  firstPolytope (2 * m) (r - ε) (ρ - ε))
                (fun _ ↦ Classical.propDecidable _) Finset.univ).card : ℝ) /
                ((p : ℝ) ^ (m ^ 2 + m)))) Filter.atTop :=
          liminf_gridCard_firstPolytope_ge (by nlinarith) hrε_le1
      _ ≤ Filter.liminf (fun p : ℕ ↦
            ENNReal.ofReal
              (((@Finset.filter _ (fun q : (Fin (m ^ 2 - 2 * m) → Fin p) ×
                  (Fin (2 * m) → Fin p) × Fin (p ^ m) ↦
                ((fun i ↦ (q.2.1 i : ℝ) / (p : ℝ)), (q.2.2 : ℝ) / (p : ℝ) ^ m) ∈
                  firstPolytope (2 * m) (r - ε) (ρ - ε))
                (fun _ ↦ Classical.propDecidable _) Finset.univ).card : ℝ) /
                ((p : ℝ) ^ (m ^ 2 + m)))) l :=
          Filter.liminf_le_liminf_of_le (inf_le_left : l ≤ Filter.atTop)
      _ ≤ Filter.liminf _ l := Filter.liminf_le_liminf hev
  have hrate_lim :
      ENNReal.ofReal ((r ^ (2 * m + 1) - (max 0 (r - ρ)) ^ (2 * m + 1)) /
          ((2 * m + 1).factorial : ℝ)) ≤ firstInstantiationAsymptoticRate hm r D := by
    let a : ℕ → ℝ := fun k ↦ min r ρ / ((k : ℝ) + 2)
    let g : ℝ → ENNReal := fun ε ↦
      ENNReal.ofReal (((r - ε) ^ (2 * m + 1) - (max 0 (r - ρ)) ^ (2 * m + 1)) /
        ((2 * m + 1).factorial : ℝ))
    have hc : Continuous g :=
      ENNReal.continuous_ofReal.comp
        ((((continuous_const.sub continuous_id).pow (2 * m + 1)).sub continuous_const).div_const _)
    have hseq : Filter.Tendsto (g ∘ a) Filter.atTop (nhds (g 0)) :=
      (hc.continuousAt (x := 0)).tendsto.comp (tendsto_const_nhds.div_atTop
        (Filter.tendsto_atTop_add_const_right Filter.atTop (2 : ℝ) tendsto_natCast_atTop_atTop))
    have hg0 : g 0 = ENNReal.ofReal ((r ^ (2 * m + 1) - (max 0 (r - ρ)) ^ (2 * m + 1)) /
        ((2 * m + 1).factorial : ℝ)) := by simp [g]
    rw [← hg0]
    refine le_of_tendsto hseq (Filter.Eventually.of_forall fun k ↦ hrate_eps (a k) ?_ ?_)
    · exact div_pos (lt_min hr0 hρ0) (by positivity)
    · exact div_lt_self (lt_min hr0 hρ0) (by linarith [Nat.cast_nonneg (α := ℝ) k])
  exact ⟨hcards, hscaleG, hscaleH, hrateG, hrateH, hdistG, hdistH, hdist_max, hrate_lim⟩

/-- Theorem 4.2 (Section 4.2): in the principal regime `D(p) = n(p)`
(`ρ = 1`), the first instantiation achieves asymptotic global relative distance
`δ ≥ (1 - r) ^ 2` and asymptotic global rate `R ≥ r ^ (2 * m + 1) / (2 * m + 1)!`. -/
theorem thm_optimized_construction2 {m : ℕ} (hm : 2 ≤ m) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    let l := Filter.atTop ⊓ Filter.principal {p : ℕ | p.Prime}
    let n : ℕ → ℕ := fun p ↦ p ^ (m ^ 2) * (p ^ m - 1)
    (∀ (p : ℕ) [Fact p.Prime],
      let α := Classical.choose (exists_alpha_first p m hm)
      let A := generatedAffineSubgroup (firstSubgroupG (FirstField p m) p m)
        (firstSubgroupH (FirstField p m) p m)
      (orbit A α).card = n p ∧
      Nat.card (translationSubgroup (firstSubgroupG (FirstField p m) p m)) = p ^ m ∧
      Nat.card (scalingSubgroup (firstSubgroupH (FirstField p m) p m)) = p ^ m - 1) ∧
    Filter.Tendsto
      (fun p : ℕ ↦ ((p ^ m : ℕ) : ℝ) / ((n p : ℝ) ^ ((1 : ℝ) / ((m + 1 : ℕ) : ℝ))))
      l (nhds 1) ∧
    Filter.Tendsto
      (fun p : ℕ ↦ ((p ^ m - 1 : ℕ) : ℝ) / ((n p : ℝ) ^ ((1 : ℝ) / ((m + 1 : ℕ) : ℝ))))
      l (nhds 1) ∧
    Filter.Tendsto (fun p : ℕ ↦ (Nat.ceil (r * ((p ^ m : ℕ) : ℝ)) : ℝ) / ((p ^ m : ℕ) : ℝ))
      l (nhds r) ∧
    Filter.Tendsto
      (fun p : ℕ ↦ (Nat.ceil (r * ((p ^ m - 1 : ℕ) : ℝ)) : ℝ) / ((p ^ m - 1 : ℕ) : ℝ))
      l (nhds r) ∧
    Filter.Tendsto
      (fun p : ℕ ↦ (((p ^ m - Nat.ceil (r * ((p ^ m : ℕ) : ℝ)) + 1 : ℕ) : ℝ) /
        ((p ^ m : ℕ) : ℝ)))
      l (nhds (1 - r)) ∧
    Filter.Tendsto
      (fun p : ℕ ↦ ((((p ^ m - 1) - Nat.ceil (r * ((p ^ m - 1 : ℕ) : ℝ)) + 1 : ℕ) : ℝ) /
        ((p ^ m - 1 : ℕ) : ℝ)))
      l (nhds (1 - r)) ∧
    ENNReal.ofReal ((1 - r) ^ 2) ≤ firstInstantiationAsymptoticDist hm r n ∧
    ENNReal.ofReal (r ^ (2 * m + 1) / ((2 * m + 1).factorial : ℝ)) ≤
      firstInstantiationAsymptoticRate hm r n := by
  intro l n
  have hD_lim : Filter.Tendsto
      (fun p : ℕ ↦ ((n p : ℕ) : ℝ) / ((p : ℝ) ^ (m ^ 2) * ((p : ℝ) ^ m - 1))) l (nhds 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.mem_inf_of_right (Filter.mem_principal_self _)] with p hp
    have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
    have hpm1 : (1 : ℝ) < (p : ℝ) ^ m := by exact_mod_cast Nat.one_lt_pow (by omega) hp.one_lt
    dsimp only [n]
    rw [Nat.cast_mul, Nat.cast_sub (Nat.one_le_pow m p hp.pos), Nat.cast_pow, Nat.cast_pow,
      Nat.cast_one]
    field_simp [(pow_pos hp0 (m ^ 2)).ne', (sub_pos.mpr hpm1).ne']
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, hdist, hrate⟩ :=
    thm_optimized_construction hm hr0 hr1 zero_lt_one n (fun _ _ ↦ le_refl _) hD_lim
  rw [sub_self, max_eq_right (sq_nonneg _)] at hdist
  rw [max_eq_left (by linarith), zero_pow (by omega), sub_zero] at hrate
  exact ⟨h1, h2, h3, h4, h5, h6, h7, hdist, hrate⟩

/-- Corollary 4.6 (Section 4.2): piecewise rate and relative distance
bounds for fixed `m ≥ 2`, `r ∈ (0, 1)`, and `0 < ρ` with `D(p) ≤ n(p)` and `D(p) / n(p) → ρ`
(so automatically `ρ ∈ (0, 1]`, covering the paper's `ρ ∈ (0, 1)` regime as well as `ρ = 1`):
- `R ≥ (r ^ (2 * m + 1) - (r - ρ) ^ (2 * m + 1)) / (2 * m + 1)!` when `ρ ≤ r`, and
  `R ≥ r ^ (2 * m + 1) / (2 * m + 1)!` when `r < ρ`;
- `δ ≥ 1 - ρ` when `ρ ≤ 2 * r - r ^ 2`, and `δ ≥ (1 - r) ^ 2` when `2 * r - r ^ 2 < ρ`. -/
theorem cor_optimal_tradeoff {m : ℕ} (hm : 2 ≤ m) {r ρ : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) (hρ0 : 0 < ρ)
    (D : ℕ → ℕ)
    (hD_le : ∀ p : ℕ, p.Prime → D p ≤ p ^ (m ^ 2) * (p ^ m - 1))
    (hD_lim : Filter.Tendsto
      (fun p : ℕ ↦ (D p : ℝ) / ((p : ℝ) ^ (m ^ 2) * ((p : ℝ) ^ m - 1)))
      (Filter.atTop ⊓ Filter.principal {p : ℕ | p.Prime}) (nhds ρ)) :
    ENNReal.ofReal
      (if ρ ≤ r then
        (r ^ (2 * m + 1) - (r - ρ) ^ (2 * m + 1)) / ((2 * m + 1).factorial : ℝ)
      else
        r ^ (2 * m + 1) / ((2 * m + 1).factorial : ℝ)) ≤
      firstInstantiationAsymptoticRate hm r D ∧
    ENNReal.ofReal (if ρ ≤ 2 * r - r ^ 2 then 1 - ρ else (1 - r) ^ 2) ≤
      firstInstantiationAsymptoticDist hm r D := by
  obtain ⟨_, _, _, _, _, _, _, hdist, hrate⟩ :=
    thm_optimized_construction hm hr0 hr1 hρ0 D hD_le hD_lim
  refine ⟨?_, ?_⟩
  · split_ifs with hρr
    · rwa [max_eq_right (sub_nonneg.mpr hρr)] at hrate
    · push Not at hρr
      rw [max_eq_left (sub_nonpos.mpr hρr.le), zero_pow (by omega), sub_zero] at hrate
      exact hrate
  · split_ifs with hρ2r
    · rwa [max_eq_left (by nlinarith)] at hdist
    · push Not at hρ2r
      rwa [max_eq_right (by nlinarith)] at hdist

end MainTheorems

end Papers.arxiv_2603_24788

end
