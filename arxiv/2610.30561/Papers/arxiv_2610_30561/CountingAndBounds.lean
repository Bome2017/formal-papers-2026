module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Keita Ishizuka, "Classification of binary,
   ternary and quaternary Hermitian LCD codes", arXiv:2610.30561 (v1),
   https://arxiv.org/abs/2610.30561. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_30561.Defs
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Rat.Defs

import all Papers.arxiv_2610_30561.Defs
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Linarith
import TauCeti.InformationTheory.Coding.MinimumDistance.Operations

/-!
# Counting Formulas, Lower Bounds, and Inclusion-Exclusion for LCD Codes

This file formalizes the counting identities and lower bounds of Sections 2.2, 3.5, and 4 of
Ishizuka (arXiv:2610.30561v1):

* `Papers.«arxiv-2610.30561».natCard_monomialGroup_fin`: cardinality of the monomial group
  `|Mon(n, q)| = (q - 1)^n * n!`.
* **Equation (2) (`eq:masscheck`)**: orbit-stabilizer mass check for a set `B` of pairwise
  inequivalent LCD `[n, k]` codes, with equality if and only if `B` meets every equivalence class.
* **Proposition 4.1 (`prop:lower`)**: lower bound `N^{(q)}_{n, k} ≥ L_q[n, k] / ((q - 1)^{n-1} n!)`
  for `q ∈ {2, 3, 4}` and `0 < k < n`, with equality if and only if every LCD `[n, k]` code has
  only scalar automorphisms.
* **Section 4 (`k = 1`)**: elementary characterization and exact counts `N^{(2)}_{n, 1} = ⌈n/2⌉`,
  `N^{(3)}_{n, 1} = n - ⌊n/3⌋`, and `N^{(4)}_{n, 1} = ⌈n/2⌉`.
* **Equation (3) (`eq:inclexcl`)**: characterizations of `d(C^⊥) = 1` and `d(C) = 1` via direct sums
  with `{0}` and `F`, and the inclusion-exclusion identity
  `N^{(q)}_{n, k} = L'_{n, k} + N^{(q)}_{n-1, k} + N^{(q)}_{n-1, k-1} - N^{(q)}_{n-2, k-1}`.
-/

public section

noncomputable section

open Module TauCeti

namespace Papers.arxiv_2610_30561

/-! ### 1. Cardinality of the monomial group -/

section MonomialGroupCard

/-- The explicit bijection `((ι → Fˣ) × Equiv.Perm ι) ≃ monomialGroup F ι`. -/
def monomialGroupEquiv (F ι : Type*) [Field F] :
    ((ι → Fˣ) × Equiv.Perm ι) ≃ monomialGroup F ι :=
  Equiv.ofBijective
    (fun p ↦ ⟨monomialEquiv p.1 p.2, monomialEquiv_mem_monomialGroup p.1 p.2⟩)
    ⟨by
      classical
      rintro ⟨u₁, e₁⟩ ⟨u₂, e₂⟩ h
      have hlin : monomialEquiv u₁ e₁ = monomialEquiv u₂ e₂ := congrArg Subtype.val h
      have he : e₁ = e₂ := by
        ext i
        have hval := congrArg (fun f : (ι → F) ≃ₗ[F] (ι → F) ↦ f (Pi.single i 1) (e₁ i)) hlin
        simp only [monomialEquiv_apply, Equiv.symm_apply_apply, Pi.single_eq_same, mul_one] at hval
        by_contra hne
        have hsymm : e₂.symm (e₁ i) ≠ i := fun h' ↦
          hne (by rw [← e₂.apply_symm_apply (e₁ i), h'])
        rw [Pi.single_eq_of_ne hsymm, mul_zero] at hval
        exact (u₁ i).ne_zero hval
      subst he
      refine Prod.ext (funext fun i ↦ Units.ext ?_) rfl
      have hval := congrArg (fun f : (ι → F) ≃ₗ[F] (ι → F) ↦ f (Pi.single i 1) (e₁ i)) hlin
      simpa [monomialEquiv_apply] using hval,
     by
      rintro ⟨f, hf⟩
      obtain ⟨u, e, rfl⟩ := mem_monomialGroup.mp hf
      exact ⟨(u, e), rfl⟩⟩

variable {F ι : Type*} [Field F]

/-- Cardinality of `monomialGroup F ι` for a finite field `F` and finite index type `ι`. -/
theorem natCard_monomialGroup [Fintype F] [Fintype ι] :
    Nat.card (monomialGroup F ι) =
      (Fintype.card F - 1) ^ Fintype.card ι * (Fintype.card ι).factorial := by
  classical
  rw [Nat.card_congr (monomialGroupEquiv F ι).symm, Nat.card_prod,
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_fun, Fintype.card_units, Fintype.card_perm]

/-- Cardinality of `monomialGroup F (Fin n)`: `|Mon(n, q)| = (q - 1)^n * n!`. -/
theorem natCard_monomialGroup_fin [Fintype F] (n : ℕ) :
    Nat.card (monomialGroup F (Fin n)) = (Fintype.card F - 1) ^ n * n.factorial := by
  simpa [Fintype.card_fin] using (natCard_monomialGroup (F := F) (ι := Fin n))

end MonomialGroupCard

/-! ### 2. Orbit-stabilizer mass check — Equation (2) (`eq:masscheck`) -/

section MassCheck

variable {F : Type*} [Field F]

private lemma finite_linearCode [Finite F] (n : ℕ) : Finite (LinearCode F (Fin n)) :=
  Finite.of_injective (SetLike.coe : LinearCode F (Fin n) → Set (Fin n → F)) SetLike.coe_injective

private lemma finite_lcdCode [Finite F] (σ : F ≃+* F) (n k : ℕ) : Finite (LCDCode σ n k) :=
  have := finite_linearCode (F := F) n; Subtype.finite

private lemma finite_linearEquiv [Finite F] (n : ℕ) : Finite ((Fin n → F) ≃ₗ[F] (Fin n → F)) :=
  Finite.of_injective DFunLike.coe DFunLike.coe_injective

private lemma finite_codeEquivGroup [Finite F] (σ : F ≃+* F) (n : ℕ) :
    Finite (codeEquivGroup σ (Fin n)) :=
  have := finite_linearEquiv (F := F) n; Subtype.finite

@[instance_reducible]
private def codeEquivMulAction (σ : F ≃+* F) (n k : ℕ) :
    MulAction (codeEquivGroup σ (Fin n)) (LCDCode σ n k) where
  smul g C :=
    ⟨C.1.map (g.1 : (Fin n → F) →ₗ[F] (Fin n → F)),
      (isGaloisLCD_map_iff_of_mem_codeEquivGroup g.2 C.1).mpr C.2.1,
      by rw [LinearEquiv.finrank_map_eq, C.2.2]⟩
  one_smul C := Subtype.ext (by
    change C.1.map (1 : (Fin n → F) ≃ₗ[F] (Fin n → F)).toLinearMap = C.1
    rw [LinearEquiv.one_eq_refl]
    simp)
  mul_smul g₁ g₂ C := Subtype.ext (by
    change C.1.map (g₁.1 * g₂.1 : (Fin n → F) ≃ₗ[F] (Fin n → F)).toLinearMap =
      (C.1.map g₂.1.toLinearMap).map g₁.1.toLinearMap
    rw [LinearEquiv.mul_eq_trans, LinearEquiv.coe_trans, Submodule.map_comp])

private lemma numAllLCD_eq_card (σ : F ≃+* F) (n k : ℕ) :
    numAllLCD σ n k = Nat.card (LCDCode σ n k) := rfl

private lemma numEquivLCD_eq_card (σ : F ≃+* F) (n k : ℕ) :
    numEquivLCD σ n k = Nat.card (Quotient (lcdCodeSetoid σ n k)) := rfl

private lemma mem_orbit_codeEquiv_iff (σ : F ≃+* F) (n k : ℕ) (C D : LCDCode σ n k) :
    let _ := codeEquivMulAction σ n k
    D ∈ MulAction.orbit (codeEquivGroup σ (Fin n)) C ↔ AreCodeEquivalent σ C.1 D.1 := by
  intro _
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨g.1, g.2, rfl⟩
  · rintro ⟨g, hg, hCD⟩
    exact ⟨⟨g, hg⟩, Subtype.ext hCD⟩

private lemma natCard_stabilizer_eq_codeAut (σ : F ≃+* F) (n k : ℕ) (C : LCDCode σ n k) :
    let _ := codeEquivMulAction σ n k
    Nat.card (MulAction.stabilizer (codeEquivGroup σ (Fin n)) C) = Nat.card (codeAut σ C.1) := by
  intro _
  refine Nat.card_congr
    ⟨fun g ↦ ⟨g.1.1, g.1.2, congrArg Subtype.val g.2⟩,
     fun g ↦ ⟨⟨g.1, g.2.1⟩, Subtype.ext g.2.2⟩,
     fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- The automorphism group `codeAut σ C` of a code over a finite field has positive cardinality. -/
theorem natCard_codeAut_pos [Finite F] (σ : F ≃+* F) {n : ℕ} (C : LinearCode F (Fin n)) :
    0 < Nat.card (codeAut σ C) := by
  have := finite_linearEquiv (F := F) n
  exact Nat.card_pos

private lemma natCard_orbit_mul_codeAut [Finite F] (σ : F ≃+* F) {n k : ℕ} (C : LCDCode σ n k) :
    let _ := codeEquivMulAction σ n k
    Nat.card (MulAction.orbit (codeEquivGroup σ (Fin n)) C) * Nat.card (codeAut σ C.1) =
      Nat.card (codeEquivGroup σ (Fin n)) := by
  intro _
  have := finite_codeEquivGroup (F := F) σ n
  have := finite_lcdCode (F := F) σ n k
  let _ := Fintype.ofFinite (codeEquivGroup σ (Fin n))
  let _ := Fintype.ofFinite (LCDCode σ n k)
  classical
  rw [← natCard_stabilizer_eq_codeAut σ n k C,
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  exact MulAction.card_orbit_mul_card_stabilizer_eq_card_group (codeEquivGroup σ (Fin n)) C

/-- `|codeAut σ C|` divides `|codeEquivGroup σ (Fin n)|`. -/
theorem natCard_codeAut_dvd_codeEquivGroup [Finite F] (σ : F ≃+* F) {n : ℕ}
    (C : LinearCode F (Fin n)) :
    Nat.card (codeAut σ C) ∣ Nat.card (codeEquivGroup σ (Fin n)) := by
  have := finite_linearEquiv (F := F) n
  let H : Subgroup (codeEquivGroup σ (Fin n)) := (codeAut σ C).subgroupOf (codeEquivGroup σ (Fin n))
  have hcard : Nat.card H = Nat.card (codeAut σ C) :=
    Nat.card_congr ⟨fun g ↦ ⟨g.1.1, g.2⟩, fun g ↦ ⟨⟨g.1, g.2.1⟩, g.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [← hcard]
  exact Subgroup.card_subgroup_dvd_card H

private lemma massCheck_general [Finite F] (σ : F ≃+* F) {n k : ℕ}
    (B : Finset (LCDCode σ n k))
    (hB : ∀ C ∈ B, ∀ D ∈ B, AreCodeEquivalent σ C.1 D.1 → C = D) :
    (∑ C ∈ B, Nat.card (codeEquivGroup σ (Fin n)) / Nat.card (codeAut σ C.1)) ≤
        numAllLCD σ n k ∧
      ((∑ C ∈ B, Nat.card (codeEquivGroup σ (Fin n)) / Nat.card (codeAut σ C.1)) =
          numAllLCD σ n k ↔
        ∀ D : LCDCode σ n k, ∃ C ∈ B, AreCodeEquivalent σ C.1 D.1) := by
  let _ := codeEquivMulAction σ n k
  have := finite_codeEquivGroup (F := F) σ n
  have := finite_lcdCode (F := F) σ n k
  let _ := Fintype.ofFinite (LCDCode σ n k)
  classical
  let orb (C : LCDCode σ n k) : Finset (LCDCode σ n k) :=
    (MulAction.orbit (codeEquivGroup σ (Fin n)) C).toFinset
  have horb_card : ∀ C : LCDCode σ n k,
      (orb C).card = Nat.card (codeEquivGroup σ (Fin n)) / Nat.card (codeAut σ C.1) := by
    intro C
    have hmul := natCard_orbit_mul_codeAut σ C
    have hpos := natCard_codeAut_pos σ C.1
    have hcard : (orb C).card = Nat.card (MulAction.orbit (codeEquivGroup σ (Fin n)) C) := by
      simp [orb, Nat.card_eq_fintype_card]
    rw [hcard, ← hmul, Nat.mul_div_cancel _ hpos]
  have hdisj : (B : Set (LCDCode σ n k)).PairwiseDisjoint orb := by
    intro C₁ hC₁ C₂ hC₂ hne
    change Disjoint (orb C₁) (orb C₂)
    rw [Finset.disjoint_left]
    intro D hD₁ hD₂
    have heq₁ : AreCodeEquivalent σ C₁.1 D.1 := by
      simpa [orb, mem_orbit_codeEquiv_iff] using hD₁
    have heq₂ : AreCodeEquivalent σ C₂.1 D.1 := by
      simpa [orb, mem_orbit_codeEquiv_iff] using hD₂
    exact hne (hB C₁ hC₁ C₂ hC₂ (heq₁.trans heq₂.symm))
  have hU_card : (B.biUnion orb).card =
      ∑ C ∈ B, Nat.card (codeEquivGroup σ (Fin n)) / Nat.card (codeAut σ C.1) := by
    rw [Finset.card_biUnion hdisj]
    exact Finset.sum_congr rfl fun C _ ↦ horb_card C
  have hall : numAllLCD σ n k = (Finset.univ : Finset (LCDCode σ n k)).card := by
    rw [numAllLCD_eq_card, Nat.card_eq_fintype_card, Finset.card_univ]
  rw [← hU_card, hall]
  refine ⟨Finset.card_le_card (Finset.subset_univ _), ?_⟩
  constructor
  · intro heq D
    have huniv : B.biUnion orb = Finset.univ :=
      Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (le_of_eq heq.symm)
    have hD : D ∈ B.biUnion orb := by rw [huniv]; exact Finset.mem_univ D
    obtain ⟨C, hCB, hDC⟩ := Finset.mem_biUnion.mp hD
    exact ⟨C, hCB, (mem_orbit_codeEquiv_iff σ n k C D).mp (by simpa [orb] using hDC)⟩
  · intro hcov
    have huniv : B.biUnion orb = Finset.univ := by
      ext D
      simp only [Finset.mem_biUnion, Finset.mem_univ, iff_true]
      obtain ⟨C, hCB, hCD⟩ := hcov D
      exact ⟨C, hCB, by simpa [orb, mem_orbit_codeEquiv_iff] using hCD⟩
    rw [huniv]

/-- **Equation (2) (`eq:masscheck`)**, integer inequality: for a finite field `F` with
`IsUnitaryMonomial σ` and pairwise inequivalent LCD `[n, k]` codes `B`,
`∑_{C ∈ B} |Mon(n, q)| / |Aut(C)| ≤ L_q[n, k]`. -/
theorem massCheck_le [Finite F] {σ : F ≃+* F} (hU : IsUnitaryMonomial σ) {n k : ℕ}
    (B : Finset (LCDCode σ n k))
    (hB : ∀ C ∈ B, ∀ D ∈ B, AreCodeEquivalent σ C.1 D.1 → C = D) :
    (∑ C ∈ B, Nat.card (monomialGroup F (Fin n)) / Nat.card (codeAut σ C.1)) ≤
      numAllLCD σ n k := by
  have h := (massCheck_general σ B hB).1
  rwa [codeEquivGroup_of_isUnitaryMonomial hU] at h

/-- **Equation (2) (`eq:masscheck`)**, integer equality characterization: equality holds if and
only if `B` contains a representative of every equivalence class of LCD `[n, k]` codes. -/
theorem massCheck_eq_iff [Finite F] {σ : F ≃+* F} (hU : IsUnitaryMonomial σ) {n k : ℕ}
    (B : Finset (LCDCode σ n k))
    (hB : ∀ C ∈ B, ∀ D ∈ B, AreCodeEquivalent σ C.1 D.1 → C = D) :
    (∑ C ∈ B, Nat.card (monomialGroup F (Fin n)) / Nat.card (codeAut σ C.1)) =
        numAllLCD σ n k ↔
      ∀ D : LCDCode σ n k, ∃ C ∈ B, AreCodeEquivalent σ C.1 D.1 := by
  have h := (massCheck_general σ B hB).2
  rwa [codeEquivGroup_of_isUnitaryMonomial hU] at h

private lemma massCheck_sum_cast_rat [Fintype F] {σ : F ≃+* F} (hU : IsUnitaryMonomial σ)
    {n k : ℕ} (B : Finset (LCDCode σ n k)) :
    (∑ C ∈ B, (((Fintype.card F - 1) ^ n * n.factorial : ℕ) : ℚ) /
        (Nat.card (codeAut σ C.1) : ℚ)) =
      ((∑ C ∈ B, Nat.card (monomialGroup F (Fin n)) / Nat.card (codeAut σ C.1) : ℕ) : ℚ) := by
  rw [Nat.cast_sum]
  refine Finset.sum_congr rfl fun C _ ↦ ?_
  have hdvd : Nat.card (codeAut σ C.1) ∣ Nat.card (monomialGroup F (Fin n)) := by
    have h := natCard_codeAut_dvd_codeEquivGroup σ C.1
    rwa [codeEquivGroup_of_isUnitaryMonomial hU] at h
  have hpos : (Nat.card (codeAut σ C.1) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (natCard_codeAut_pos σ C.1).ne'
  rw [← natCard_monomialGroup_fin (F := F) n, Nat.cast_div hdvd hpos]

/-- **Equation (2) (`eq:masscheck`)**, rational form:
`∑_{C ∈ B} ((q - 1)^n * n!) / |Aut(C)| ≤ L_q[n, k]`. -/
theorem massCheck_rat_le [Fintype F] {σ : F ≃+* F} (hU : IsUnitaryMonomial σ) {n k : ℕ}
    (B : Finset (LCDCode σ n k))
    (hB : ∀ C ∈ B, ∀ D ∈ B, AreCodeEquivalent σ C.1 D.1 → C = D) :
    (∑ C ∈ B, (((Fintype.card F - 1) ^ n * n.factorial : ℕ) : ℚ) /
        (Nat.card (codeAut σ C.1) : ℚ)) ≤ (numAllLCD σ n k : ℚ) := by
  rw [massCheck_sum_cast_rat hU B]
  exact_mod_cast massCheck_le hU B hB

/-- **Equation (2) (`eq:masscheck`)**, rational equality characterization: equality holds if and
only if `B` contains a representative of every equivalence class of LCD `[n, k]` codes. -/
theorem massCheck_rat_eq_iff [Fintype F] {σ : F ≃+* F} (hU : IsUnitaryMonomial σ) {n k : ℕ}
    (B : Finset (LCDCode σ n k))
    (hB : ∀ C ∈ B, ∀ D ∈ B, AreCodeEquivalent σ C.1 D.1 → C = D) :
    (∑ C ∈ B, (((Fintype.card F - 1) ^ n * n.factorial : ℕ) : ℚ) /
        (Nat.card (codeAut σ C.1) : ℚ)) = (numAllLCD σ n k : ℚ) ↔
      ∀ D : LCDCode σ n k, ∃ C ∈ B, AreCodeEquivalent σ C.1 D.1 := by
  rw [massCheck_sum_cast_rat hU B, Nat.cast_inj]
  exact massCheck_eq_iff hU B hB

end MassCheck

/-! ### 3. Proposition 4.1 (`prop:lower`) -/

section PropLower

variable {F : Type*} [Field F]

/-- Every scalar multiplication `a • 1` (`a ∈ Fˣ`) lies in `codeAut σ C` when
`IsUnitaryMonomial σ`. -/
theorem scalarMonomial_mem_codeAut {σ : F ≃+* F} (hU : IsUnitaryMonomial σ) {n : ℕ}
    (C : LinearCode F (Fin n)) (a : Fˣ) :
    monomialEquiv (fun _ : Fin n ↦ a) (Equiv.refl (Fin n)) ∈ codeAut σ C := by
  rw [mem_codeAut, codeEquivGroup_of_isUnitaryMonomial hU]
  refine ⟨monomialEquiv_mem_monomialGroup _ _, ?_⟩
  ext x
  rw [Submodule.mem_map_equiv]
  have hsymm : (monomialEquiv (fun _ : Fin n ↦ a) (Equiv.refl (Fin n))).symm x =
      ((a⁻¹ : Fˣ) : F) • x := by
    ext i
    simp
  rw [hsymm]
  exact ⟨fun hx ↦ by simpa [smul_smul] using C.smul_mem (a : F) hx,
    fun hx ↦ C.smul_mem ((a⁻¹ : Fˣ) : F) hx⟩

/-- For `n > 0` and `IsUnitaryMonomial σ`, the scalar automorphisms form a subgroup of
`codeAut σ C` of cardinality `|F| - 1`, so `|F| - 1 ≤ |Aut(C)|`. -/
theorem card_sub_one_le_natCard_codeAut [Fintype F] {σ : F ≃+* F} (hU : IsUnitaryMonomial σ)
    {n : ℕ} (hn : 0 < n) (C : LinearCode F (Fin n)) :
    Fintype.card F - 1 ≤ Nat.card (codeAut σ C) := by
  classical
  have := finite_linearEquiv (F := F) n
  let f : Fˣ → codeAut σ C := fun a ↦
    ⟨monomialEquiv (fun _ : Fin n ↦ a) (Equiv.refl (Fin n)), scalarMonomial_mem_codeAut hU C a⟩
  have hf : Function.Injective f := fun a b hab ↦
    Units.ext (by
      have hval := congrArg (fun g : codeAut σ C ↦ g.1 (fun _ ↦ 1) ⟨0, hn⟩) hab
      simpa [f, monomialEquiv_apply] using hval)
  have hle := Nat.card_le_card_of_injective f hf
  rwa [Nat.card_eq_fintype_card, Fintype.card_units] at hle

/-- For `n > 0` and `IsUnitaryMonomial σ`, `|Aut(C)| = |F| - 1` if and only if `codeAut σ C`
consists solely of the scalar linear automorphisms `{a • 1 | a ∈ Fˣ}`. -/
theorem natCard_codeAut_eq_card_sub_one_iff [Fintype F] {σ : F ≃+* F} (hU : IsUnitaryMonomial σ)
    {n : ℕ} (hn : 0 < n) (C : LinearCode F (Fin n)) :
    Nat.card (codeAut σ C) = Fintype.card F - 1 ↔
      ∀ g ∈ codeAut σ C, ∃ a : Fˣ, g = monomialEquiv (fun _ ↦ a) (Equiv.refl _) := by
  classical
  have := finite_linearEquiv (F := F) n
  let _ := Fintype.ofFinite (codeAut σ C)
  let f : Fˣ → codeAut σ C := fun a ↦
    ⟨monomialEquiv (fun _ : Fin n ↦ a) (Equiv.refl (Fin n)), scalarMonomial_mem_codeAut hU C a⟩
  have hf : Function.Injective f := fun a b hab ↦
    Units.ext (by
      have hval := congrArg (fun g : codeAut σ C ↦ g.1 (fun _ ↦ 1) ⟨0, hn⟩) hab
      simpa [f, monomialEquiv_apply] using hval)
  have hbij : Nat.card (codeAut σ C) = Fintype.card F - 1 ↔ Function.Surjective f := by
    rw [Nat.card_eq_fintype_card, ← Fintype.card_units]
    exact ⟨fun hcard ↦ ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf, hcard.symm⟩).2,
      fun hsurj ↦ (Fintype.card_of_bijective ⟨hf, hsurj⟩).symm⟩
  rw [hbij]
  exact ⟨fun hsurj g hg ↦ let ⟨a, ha⟩ := hsurj ⟨g, hg⟩; ⟨a, (congrArg Subtype.val ha).symm⟩,
    fun h ⟨g, hg⟩ ↦ let ⟨a, ha⟩ := h g hg; ⟨a, Subtype.ext ha.symm⟩⟩

private lemma natCard_codeAut_eq_of_areCodeEquivalent {σ : F ≃+* F} {n : ℕ}
    {C D : LinearCode F (Fin n)} (h : AreCodeEquivalent σ C D) :
    Nat.card (codeAut σ C) = Nat.card (codeAut σ D) := by
  obtain ⟨k, hk, rfl⟩ := h
  have hback : (C.map k.toLinearMap).map k.symm.toLinearMap = C := by
    ext x; simp [Submodule.mem_map_equiv]
  refine Nat.card_congr
    ⟨fun g ↦ ⟨k * g.1 * k⁻¹, mul_mem (mul_mem hk g.2.1) (inv_mem hk), ?_⟩,
     fun g ↦ ⟨k⁻¹ * g.1 * k, mul_mem (mul_mem (inv_mem hk) g.2.1) hk, ?_⟩,
     fun g ↦ Subtype.ext (by group), fun g ↦ Subtype.ext (by group)⟩
  · have hinv : (k⁻¹ : (Fin n → F) ≃ₗ[F] (Fin n → F)) = k.symm := rfl
    rw [LinearEquiv.mul_eq_trans, LinearEquiv.mul_eq_trans, LinearEquiv.coe_trans,
      LinearEquiv.coe_trans, Submodule.map_comp, Submodule.map_comp, hinv, hback, g.2.2]
  · have hinv : (k⁻¹ : (Fin n → F) ≃ₗ[F] (Fin n → F)) = k.symm := rfl
    rw [LinearEquiv.mul_eq_trans, LinearEquiv.mul_eq_trans, LinearEquiv.coe_trans,
      LinearEquiv.coe_trans, Submodule.map_comp, Submodule.map_comp, g.2.2, hinv, hback]

private lemma prop_lower_aux [Fintype F] {σ : F ≃+* F} (hU : IsUnitaryMonomial σ)
    {n k : ℕ} (hn : 0 < n) :
    numAllLCD σ n k ≤ numEquivLCD σ n k * ((Fintype.card F - 1) ^ (n - 1) * n.factorial) ∧
      (numAllLCD σ n k = numEquivLCD σ n k * ((Fintype.card F - 1) ^ (n - 1) * n.factorial) ↔
        ∀ C : LCDCode σ n k, ∀ g ∈ codeAut σ C.1,
          ∃ a : Fˣ, g = monomialEquiv (fun _ ↦ a) (Equiv.refl _)) := by
  have := finite_lcdCode (F := F) σ n k
  let _ := Fintype.ofFinite (Quotient (lcdCodeSetoid σ n k))
  classical
  let B : Finset (LCDCode σ n k) :=
    (Finset.univ : Finset (Quotient (lcdCodeSetoid σ n k))).image Quotient.out
  have hB_inj : Function.Injective
      (Quotient.out : Quotient (lcdCodeSetoid σ n k) → LCDCode σ n k) :=
    Function.HasLeftInverse.injective ⟨Quotient.mk _, Quotient.out_eq⟩
  have hB_card : B.card = numEquivLCD σ n k := by
    rw [Finset.card_image_of_injective _ hB_inj, Finset.card_univ, numEquivLCD_eq_card,
      Nat.card_eq_fintype_card]
  have hB_ineq : ∀ C ∈ B, ∀ D ∈ B, AreCodeEquivalent σ C.1 D.1 → C = D := by
    intro C hC D hD hCD
    obtain ⟨q₁, _, rfl⟩ := Finset.mem_image.mp hC
    obtain ⟨q₂, _, rfl⟩ := Finset.mem_image.mp hD
    have hq : q₁ = q₂ := by
      rw [← Quotient.out_eq q₁, ← Quotient.out_eq q₂]
      exact Quotient.sound hCD
    rw [hq]
  have hB_cov : ∀ D : LCDCode σ n k, ∃ C ∈ B, AreCodeEquivalent σ C.1 D.1 := fun D ↦
    ⟨(Quotient.mk (lcdCodeSetoid σ n k) D).out,
      Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩,
      Quotient.exact (Quotient.out_eq (Quotient.mk (lcdCodeSetoid σ n k) D))⟩
  have hmass : numAllLCD σ n k =
      ∑ C ∈ B, Nat.card (monomialGroup F (Fin n)) / Nat.card (codeAut σ C.1) :=
    ((massCheck_eq_iff hU B hB_ineq).mpr hB_cov).symm
  set q1 : ℕ := Fintype.card F - 1
  set M : ℕ := q1 ^ (n - 1) * n.factorial
  have hq1_pos : 0 < q1 := Nat.sub_pos_of_lt Fintype.one_lt_card
  have hM_pos : 0 < M := Nat.mul_pos (pow_pos hq1_pos _) (Nat.factorial_pos n)
  have hG : Nat.card (monomialGroup F (Fin n)) = q1 * M := by
    rw [natCard_monomialGroup_fin (F := F) n]
    have hpow : q1 ^ n = q1 * q1 ^ (n - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ']
    dsimp only [M]
    rw [hpow, mul_assoc]
  have hmul : ∀ C : LCDCode σ n k,
      (Nat.card (monomialGroup F (Fin n)) / Nat.card (codeAut σ C.1)) *
        Nat.card (codeAut σ C.1) = q1 * M := fun C ↦ by
    have hdvd : Nat.card (codeAut σ C.1) ∣ q1 * M := by
      have h := natCard_codeAut_dvd_codeEquivGroup σ C.1
      rwa [codeEquivGroup_of_isUnitaryMonomial hU, hG] at h
    rw [hG]; exact Nat.div_mul_cancel hdvd
  have hterm_le : ∀ C ∈ B,
      Nat.card (monomialGroup F (Fin n)) / Nat.card (codeAut σ C.1) ≤ M := fun C _ ↦
    Nat.le_of_mul_le_mul_right ((Nat.mul_le_mul_left _
      (card_sub_one_le_natCard_codeAut hU hn C.1)).trans (by rw [hmul C, mul_comm])) hq1_pos
  have hterm_eq : ∀ C : LCDCode σ n k,
      Nat.card (monomialGroup F (Fin n)) / Nat.card (codeAut σ C.1) = M ↔
        Nat.card (codeAut σ C.1) = q1 := fun C ↦
    ⟨fun heq ↦ Nat.eq_of_mul_eq_mul_left hM_pos (by
        have h := hmul C; rwa [heq, mul_comm q1 M] at h),
      fun heq ↦ by rw [hG, heq, Nat.mul_div_right _ hq1_pos]⟩
  have hle : numAllLCD σ n k ≤ numEquivLCD σ n k * M := by
    rw [hmass, ← hB_card, ← smul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum hterm_le
  refine ⟨hle, ?_⟩
  rw [hmass, ← hB_card, ← smul_eq_mul, ← Finset.sum_const, Finset.sum_eq_sum_iff_of_le hterm_le]
  constructor
  · intro hall D
    obtain ⟨C, hCB, hCD⟩ := hB_cov D
    have hDcard : Nat.card (codeAut σ D.1) = q1 :=
      (natCard_codeAut_eq_of_areCodeEquivalent hCD).symm.trans ((hterm_eq C).mp (hall C hCB))
    exact (natCard_codeAut_eq_card_sub_one_iff hU hn D.1).mp hDcard
  · intro hall C _
    exact (hterm_eq C).mpr ((natCard_codeAut_eq_card_sub_one_iff hU hn C.1).mpr (hall C))

/-- **Proposition 4.1 (`prop:lower`)**, integer form: for a finite field `F` with
`IsUnitaryMonomial σ` and `0 < k < n`,
`L_q[n, k] ≤ N^{(q)}_{n, k} * ((q - 1)^{n - 1} * n!)`. -/
theorem numAllLCD_le_numEquivLCD_mul [Fintype F] {σ : F ≃+* F} (hU : IsUnitaryMonomial σ)
    {n k : ℕ} (hk : 0 < k) (hkn : k < n) :
    numAllLCD σ n k ≤ numEquivLCD σ n k * ((Fintype.card F - 1) ^ (n - 1) * n.factorial) :=
  (prop_lower_aux hU (hk.trans hkn)).1

/-- **Proposition 4.1 (`prop:lower`)**, equality characterization: equality holds if and only if
the automorphism group of every LCD `[n, k]` code consists solely of the scalar automorphisms. -/
theorem numAllLCD_eq_numEquivLCD_mul_iff [Fintype F] {σ : F ≃+* F} (hU : IsUnitaryMonomial σ)
    {n k : ℕ} (hk : 0 < k) (hkn : k < n) :
    numAllLCD σ n k = numEquivLCD σ n k * ((Fintype.card F - 1) ^ (n - 1) * n.factorial) ↔
      ∀ C : LCDCode σ n k, ∀ g ∈ codeAut σ C.1,
        ∃ a : Fˣ, g = monomialEquiv (fun _ ↦ a) (Equiv.refl _) :=
  (prop_lower_aux hU (hk.trans hkn)).2

/-- **Proposition 4.1 (`prop:lower`)**, rational division form:
`L_q[n, k] / ((q - 1)^{n - 1} * n!) ≤ N^{(q)}_{n, k}`. -/
theorem numAllLCD_div_le_numEquivLCD [Fintype F] {σ : F ≃+* F} (hU : IsUnitaryMonomial σ)
    {n k : ℕ} (hk : 0 < k) (hkn : k < n) :
    (numAllLCD σ n k : ℚ) / (((Fintype.card F - 1) ^ (n - 1) * n.factorial : ℕ) : ℚ) ≤
      (numEquivLCD σ n k : ℚ) := by
  have hM : (0 : ℚ) < (((Fintype.card F - 1) ^ (n - 1) * n.factorial : ℕ) : ℚ) := by
    have hq1 : 0 < Fintype.card F - 1 := Nat.sub_pos_of_lt Fintype.one_lt_card
    exact_mod_cast Nat.mul_pos (pow_pos hq1 _) (Nat.factorial_pos n)
  rw [div_le_iff₀ hM]
  exact_mod_cast numAllLCD_le_numEquivLCD_mul hU hk hkn

/-- **Proposition 4.1 (`prop:lower`)**, rational equality characterization. -/
theorem numAllLCD_div_eq_numEquivLCD_iff [Fintype F] {σ : F ≃+* F} (hU : IsUnitaryMonomial σ)
    {n k : ℕ} (hk : 0 < k) (hkn : k < n) :
    (numAllLCD σ n k : ℚ) / (((Fintype.card F - 1) ^ (n - 1) * n.factorial : ℕ) : ℚ) =
        (numEquivLCD σ n k : ℚ) ↔
      ∀ C : LCDCode σ n k, ∀ g ∈ codeAut σ C.1,
        ∃ a : Fˣ, g = monomialEquiv (fun _ ↦ a) (Equiv.refl _) := by
  have hM : (((Fintype.card F - 1) ^ (n - 1) * n.factorial : ℕ) : ℚ) ≠ 0 := by
    have hq1 : 0 < Fintype.card F - 1 := Nat.sub_pos_of_lt Fintype.one_lt_card
    exact_mod_cast (Nat.mul_pos (pow_pos hq1 _) (Nat.factorial_pos n)).ne'
  rw [div_eq_iff hM, ← Nat.cast_mul, Nat.cast_inj]
  exact numAllLCD_eq_numEquivLCD_mul_iff hU hk hkn

/-- Specialized Proposition 4.1 for binary Euclidean LCD codes (`q = 2`). -/
theorem numAllLCD_div_le_numEquivLCD_zmod_two {n k : ℕ} (hk : 0 < k) (hkn : k < n) :
    (numAllLCD (RingEquiv.refl (ZMod 2)) n k : ℚ) / (n.factorial : ℚ) ≤
      (numEquivLCD (RingEquiv.refl (ZMod 2)) n k : ℚ) := by
  simpa [ZMod.card] using numAllLCD_div_le_numEquivLCD isUnitaryMonomial_zmod_two hk hkn

/-- Specialized Proposition 4.1 for ternary Euclidean LCD codes (`q = 3`). -/
theorem numAllLCD_div_le_numEquivLCD_zmod_three {n k : ℕ} (hk : 0 < k) (hkn : k < n) :
    (numAllLCD (RingEquiv.refl (ZMod 3)) n k : ℚ) / ((2 ^ (n - 1) * n.factorial : ℕ) : ℚ) ≤
      (numEquivLCD (RingEquiv.refl (ZMod 3)) n k : ℚ) := by
  simpa [ZMod.card] using numAllLCD_div_le_numEquivLCD isUnitaryMonomial_zmod_three hk hkn

/-- Specialized Proposition 4.1 for quaternary Hermitian LCD codes (`q = 4`). -/
theorem numAllLCD_div_le_numEquivLCD_quaternary [Finite F] [CharP F 2] (hF : Nat.card F = 4)
    {n k : ℕ} (hk : 0 < k) (hkn : k < n) :
    (numAllLCD (frobeniusEquiv F 2) n k : ℚ) / ((3 ^ (n - 1) * n.factorial : ℕ) : ℚ) ≤
      (numEquivLCD (frobeniusEquiv F 2) n k : ℚ) := by
  let _ := Fintype.ofFinite F
  have hcard : Fintype.card F = 4 := by simpa only [Nat.card_eq_fintype_card] using hF
  simpa [hcard] using numAllLCD_div_le_numEquivLCD (isUnitaryMonomial_quaternary hF) hk hkn

end PropLower

/-! ### 4. Elementary `k = 1` classification (Section 4) -/

section DimOne

variable {F : Type*} [Field F]

/-- For a nonzero vector `x : Fin n → F`, the 1-dimensional code `span F {x}` is `σ`-LCD if and
only if `∑ i, x i * σ (x i) ≠ 0` (Section 4). -/
theorem isGaloisLCD_span_singleton_iff (σ : F ≃+* F) {n : ℕ} {x : Fin n → F} (hx : x ≠ 0) :
    IsGaloisLCD σ (Submodule.span F {x}) ↔ ∑ i, x i * σ (x i) ≠ 0 := by
  rw [isGaloisLCD_iff_galoisHull_eq_bot, Submodule.eq_bot_iff]
  constructor
  · intro hbot hsum
    have hmem : x ∈ galoisHull σ (Submodule.span F {x}) := by
      rw [mem_galoisHull]
      refine ⟨Submodule.subset_span (Set.mem_singleton x), ?_⟩
      rw [RingEquiv.mem_galoisDual]
      intro y hy
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
      have hpull : ∑ i, (c • x) i * σ (x i) = c * ∑ i, x i * σ (x i) := by
        simp [Finset.mul_sum, mul_assoc]
      rw [hpull, hsum, mul_zero]
    exact hx (hbot x hmem)
  · intro hne y hy
    obtain ⟨hyS, hyD⟩ := mem_galoisHull.mp hy
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hyS
    rw [RingEquiv.mem_galoisDual] at hyD
    have h0 : ∑ i, x i * σ ((c • x) i) = 0 :=
      hyD x (Submodule.subset_span (Set.mem_singleton x))
    have hpull : ∑ i, x i * σ ((c • x) i) = σ c * ∑ i, x i * σ (x i) := by
      simp only [Pi.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hpull, mul_eq_zero] at h0
    simp [σ.map_eq_zero_iff.mp (h0.resolve_right hne)]

/-- When `IsUnitaryMonomial σ`, the `σ`-self-inner-product of any vector `x` equals the field cast
of its Hamming weight `hammingNorm x`. -/
theorem sum_mul_apply_eq_hammingNorm [DecidableEq F] {σ : F ≃+* F} (hU : IsUnitaryMonomial σ)
    {n : ℕ} (x : Fin n → F) :
    ∑ i, x i * σ (x i) = ((hammingNorm x : ℕ) : F) := by
  rw [hammingNorm, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n ↦ x i ≠ 0)]
  have hzero : ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ ¬ x i ≠ 0), x i * σ (x i) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by simp [not_not.mp (Finset.mem_filter.mp hi).2]
  have hone : ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ x i ≠ 0), x i * σ (x i) =
      ∑ _i ∈ Finset.univ.filter (fun i : Fin n ↦ x i ≠ 0), (1 : F) :=
    Finset.sum_congr rfl fun i hi ↦ hU (Units.mk0 (x i) (Finset.mem_filter.mp hi).2)
  rw [hzero, add_zero, hone, Finset.sum_const, nsmul_eq_mul, mul_one]

/-- A 1-dimensional binary code `span {x}` (`x ≠ 0`) is Euclidean LCD iff `wt(x)` is odd. -/
theorem isGaloisLCD_span_singleton_zmod_two_iff {n : ℕ} {x : Fin n → ZMod 2} (hx : x ≠ 0) :
    IsGaloisLCD (RingEquiv.refl (ZMod 2)) (Submodule.span (ZMod 2) {x}) ↔ Odd (hammingNorm x) := by
  rw [isGaloisLCD_span_singleton_iff _ hx, sum_mul_apply_eq_hammingNorm isUnitaryMonomial_zmod_two,
    ne_eq, CharP.cast_eq_zero_iff (ZMod 2) 2, Nat.odd_iff]
  omega

/-- A 1-dimensional ternary code `span {x}` (`x ≠ 0`) is Euclidean LCD iff `3 ∤ wt(x)`. -/
theorem isGaloisLCD_span_singleton_zmod_three_iff {n : ℕ} {x : Fin n → ZMod 3} (hx : x ≠ 0) :
    IsGaloisLCD (RingEquiv.refl (ZMod 3)) (Submodule.span (ZMod 3) {x}) ↔
      ¬ (3 ∣ hammingNorm x) := by
  rw [isGaloisLCD_span_singleton_iff _ hx,
    sum_mul_apply_eq_hammingNorm isUnitaryMonomial_zmod_three,
    ne_eq, CharP.cast_eq_zero_iff (ZMod 3) 3]

/-- A 1-dimensional quaternary code `span {x}` (`x ≠ 0`) is Hermitian LCD iff `wt(x)` is odd. -/
theorem isGaloisLCD_span_singleton_quaternary_iff [Finite F] [CharP F 2] [DecidableEq F]
    (hF : Nat.card F = 4) {n : ℕ} {x : Fin n → F} (hx : x ≠ 0) :
    IsGaloisLCD (frobeniusEquiv F 2) (Submodule.span F {x}) ↔ Odd (hammingNorm x) := by
  rw [isGaloisLCD_span_singleton_iff _ hx,
    sum_mul_apply_eq_hammingNorm (isUnitaryMonomial_quaternary hF),
    ne_eq, CharP.cast_eq_zero_iff F 2, Nat.odd_iff]
  omega

private lemma exists_monomialEquiv_of_hammingNorm_eq [DecidableEq F] {n : ℕ} {x y : Fin n → F}
    (hw : hammingNorm x = hammingNorm y) :
    ∃ (u : Fin n → Fˣ) (e : Equiv.Perm (Fin n)), monomialEquiv u e x = y := by
  classical
  let s : Set (Fin n) := Function.support x
  let t : Set (Fin n) := Function.support y
  have hst : Fintype.card s = Fintype.card t := by
    have hs : Fintype.card s = hammingNorm x := by simp [s, hammingNorm, Fintype.card_subtype]
    have ht : Fintype.card t = hammingNorm y := by simp [t, hammingNorm, Fintype.card_subtype]
    omega
  have hstc : Fintype.card (sᶜ : Set (Fin n)) = Fintype.card (tᶜ : Set (Fin n)) := by
    have h1 := Fintype.card_subtype_compl (p := (· ∈ s))
    have h2 := Fintype.card_subtype_compl (p := (· ∈ t))
    change Fintype.card {a : Fin n // ¬ a ∈ s} = Fintype.card {a : Fin n // ¬ a ∈ t}
    have hs' : Fintype.card {a : Fin n // a ∈ s} = Fintype.card {a : Fin n // a ∈ t} := hst
    omega
  let e : Equiv.Perm (Fin n) :=
    (Equiv.Set.sumCompl s).symm.trans
      (((Fintype.equivOfCardEq hst).sumCongr (Fintype.equivOfCardEq hstc)).trans
        (Equiv.Set.sumCompl t))
  have he_mem : ∀ i : Fin n, e i ∈ t ↔ i ∈ s := fun i ↦ by
    by_cases hi : i ∈ s
    · have hei : e i = (Fintype.equivOfCardEq hst ⟨i, hi⟩).1 := by
        simp [e, Equiv.Set.sumCompl_symm_apply_of_mem hi]
      rw [hei]
      exact ⟨fun _ ↦ hi, fun _ ↦ (Fintype.equivOfCardEq hst ⟨i, hi⟩).2⟩
    · have hei : e i = (Fintype.equivOfCardEq hstc ⟨i, hi⟩).1 := by
        simp [e, Equiv.Set.sumCompl_symm_apply_of_notMem hi]
      rw [hei]
      exact ⟨fun h ↦ False.elim ((Fintype.equivOfCardEq hstc ⟨i, hi⟩).2 h),
        fun h ↦ False.elim (hi h)⟩
  let u : Fin n → Fˣ := fun i ↦
    if hi : x i ≠ 0 then
      Units.mk0 (y (e i) * (x i)⁻¹) (mul_ne_zero ((he_mem i).mpr hi) (inv_ne_zero hi))
    else 1
  refine ⟨u, e, funext fun j ↦ ?_⟩
  rw [monomialEquiv_apply]
  by_cases hj : x (e.symm j) = 0
  · have hyj : y j = 0 := by
      by_contra hyne
      exact (he_mem (e.symm j)).mp (by simpa [t] using hyne) hj
    simp [hj, hyj]
  · simp only [u, hj, ne_eq, not_false_eq_true, ↓reduceDIte, Units.val_mk0, Equiv.apply_symm_apply]
    field_simp

private lemma finrank_eq_one_iff_exists_span {n : ℕ} (C : LinearCode F (Fin n)) :
    Module.finrank F C = 1 ↔ ∃ x : Fin n → F, x ≠ 0 ∧ C = Submodule.span F {x} := by
  constructor
  · intro h1
    obtain ⟨v, hv⟩ := finrank_eq_one_iff'.mp h1
    refine ⟨v.1, fun h0 ↦ hv.1 (Subtype.ext h0), le_antisymm ?_ ?_⟩
    · intro w hw
      obtain ⟨c, hc⟩ := hv.2 ⟨w, hw⟩
      exact Submodule.mem_span_singleton.mpr ⟨c, congrArg Subtype.val hc⟩
    · exact Submodule.span_singleton_le_iff_mem _ _ |>.mpr v.2
  · rintro ⟨x, hx, rfl⟩
    exact finrank_span_singleton hx

private lemma numEquivLCD_one_eq_card_filter [DecidableEq F] {σ : F ≃+* F}
    (hU : IsUnitaryMonomial σ) (n : ℕ) :
    numEquivLCD σ n 1 = ((Finset.Icc 1 n).filter (fun w ↦ ((w : ℕ) : F) ≠ 0)).card := by
  classical
  let S : Finset ℕ := (Finset.Icc 1 n).filter (fun w ↦ ((w : ℕ) : F) ≠ 0)
  have hwt : ∀ C : LCDCode σ n 1, ∃ w ∈ S, ∀ x ∈ C.1, x ≠ 0 → hammingNorm x = w := by
    intro C
    obtain ⟨v, hv0, hCeq⟩ := (finrank_eq_one_iff_exists_span C.1).mp C.2.2
    have hLCD : ((hammingNorm v : ℕ) : F) ≠ 0 := by
      rw [← sum_mul_apply_eq_hammingNorm hU, ← isGaloisLCD_span_singleton_iff σ hv0, ← hCeq]
      exact C.2.1
    have hpos : 1 ≤ hammingNorm v := Nat.succ_le_of_lt (hammingNorm_pos_iff.mpr hv0)
    have hle : hammingNorm v ≤ n := by
      simpa [Fintype.card_fin] using hammingNorm_le_card_fintype (x := v)
    refine ⟨hammingNorm v, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpos, hle⟩, hLCD⟩, ?_⟩
    intro x hx hx0
    rw [hCeq] at hx
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
    have hc : c ≠ 0 := fun h ↦ hx0 (by simp [h])
    simp [hammingNorm, Pi.smul_apply, smul_eq_mul, hc]
  let weightOf (C : LCDCode σ n 1) : {w // w ∈ S} :=
    ⟨(hwt C).choose, (hwt C).choose_spec.1⟩
  have hweightOf_eq : ∀ (C : LCDCode σ n 1) {x : Fin n → F}, x ∈ C.1 → x ≠ 0 →
      hammingNorm x = (weightOf C).1 := by
    intro C x hx hx0
    exact (hwt C).choose_spec.2 x hx hx0
  have hwell : ∀ C D : LCDCode σ n 1, AreCodeEquivalent σ C.1 D.1 → weightOf C = weightOf D := by
    intro C D hCD
    obtain ⟨u, e, hmap⟩ :=
      isMonomialEquivalent_iff.mp ((areCodeEquivalent_of_isUnitaryMonomial hU C.1 D.1).mp hCD)
    obtain ⟨x, hx0, hCeq⟩ := (finrank_eq_one_iff_exists_span C.1).mp C.2.2
    have hxC : x ∈ C.1 := hCeq.symm ▸ Submodule.subset_span (Set.mem_singleton x)
    have hyD : monomialEquiv u e x ∈ D.1 := hmap ▸ Submodule.mem_map_of_mem hxC
    have hy0 : monomialEquiv u e x ≠ 0 := fun h ↦ hx0 ((monomialEquiv u e).map_eq_zero_iff.mp h)
    apply Subtype.ext
    rw [← hweightOf_eq C hxC hx0, ← hweightOf_eq D hyD hy0, hammingNorm_monomialEquiv]
  let f : Quotient (lcdCodeSetoid σ n 1) → {w // w ∈ S} := Quotient.lift weightOf hwell
  have hf_bij : Function.Bijective f := by
    constructor
    · intro q₁ q₂ hq
      refine Quotient.inductionOn₂ q₁ q₂ (fun C D h ↦ Quotient.sound ?_) hq
      obtain ⟨x, hx0, hCeq⟩ := (finrank_eq_one_iff_exists_span C.1).mp C.2.2
      obtain ⟨y, hy0, hDeq⟩ := (finrank_eq_one_iff_exists_span D.1).mp D.2.2
      have hxC : x ∈ C.1 := hCeq.symm ▸ Submodule.subset_span (Set.mem_singleton x)
      have hyD : y ∈ D.1 := hDeq.symm ▸ Submodule.subset_span (Set.mem_singleton y)
      have hw : hammingNorm x = hammingNorm y := by
        rw [hweightOf_eq C hxC hx0, hweightOf_eq D hyD hy0]
        exact congrArg Subtype.val h
      obtain ⟨u, e, hxy⟩ := exists_monomialEquiv_of_hammingNorm_eq hw
      refine (areCodeEquivalent_of_isUnitaryMonomial hU C.1 D.1).mpr
        (isMonomialEquivalent_iff.mpr ⟨u, e, ?_⟩)
      rw [hCeq, hDeq, Submodule.map_span, Set.image_singleton]
      exact congrArg (fun z ↦ Submodule.span F {z}) hxy
    · rintro ⟨w, hwS⟩
      obtain ⟨hwIcc, hwf⟩ := Finset.mem_filter.mp hwS
      obtain ⟨hw1, hwn⟩ := Finset.mem_Icc.mp hwIcc
      let x : Fin n → F := fun i ↦ if i.val < w then 1 else 0
      have hwx : hammingNorm x = w := by
        have hfilt : Finset.univ.filter (fun i : Fin n ↦ x i ≠ 0) =
            Finset.univ.filter (fun i : Fin n ↦ i.val < w) := by ext i; simp [x]
        rw [hammingNorm, hfilt]
        have hbij : (Finset.univ.filter (fun i : Fin n ↦ i.val < w)).card =
            (Finset.range w).card :=
          Finset.card_bij (fun i _ ↦ i.val)
            (fun i hi ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
            (fun _ _ _ _ h ↦ Fin.ext h)
            (fun j hj ↦ ⟨⟨j, lt_of_lt_of_le (Finset.mem_range.mp hj) hwn⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hj⟩, rfl⟩)
        rw [hbij, Finset.card_range]
      have hx0 : x ≠ 0 := hammingNorm_pos_iff.mp (by omega)
      have hLCD : IsGaloisLCD σ (Submodule.span F {x}) := by
        rw [isGaloisLCD_span_singleton_iff σ hx0, sum_mul_apply_eq_hammingNorm hU, hwx]
        exact hwf
      let C : LCDCode σ n 1 := ⟨Submodule.span F {x}, hLCD, finrank_span_singleton hx0⟩
      refine ⟨Quotient.mk _ C, Subtype.ext ?_⟩
      change (weightOf C).1 = w
      rw [← hweightOf_eq C (Submodule.subset_span (Set.mem_singleton x)) hx0, hwx]
  rw [numEquivLCD_eq_card, Nat.card_congr (Equiv.ofBijective f hf_bij), Nat.card_eq_fintype_card,
    Fintype.card_coe]

private lemma card_filter_Icc_not_dvd (d n : ℕ) :
    ((Finset.Icc 1 n).filter (fun w ↦ ¬ d ∣ w)).card = n - n / d := by
  induction n with
  | zero => simp
  | succ m ih =>
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotmem : m + 1 ∉ Finset.Icc 1 m := by simp
    have hdiv : (m + 1) / d = m / d + if d ∣ (m + 1) then 1 else 0 := Nat.succ_div
    have hle : m / d ≤ m := Nat.div_le_self m d
    rw [hIcc, Finset.filter_insert]
    split_ifs with h
    · rw [ih]; simp only [h, ↓reduceIte] at hdiv; omega
    · rw [Finset.card_insert_of_notMem (fun hm ↦ hnotmem (Finset.mem_filter.mp hm).1), ih]
      simp only [h, ↓reduceIte, add_zero] at hdiv; omega

/-- Exact count of inequivalent binary Euclidean LCD `[n, 1]` codes: `N^{(2)}_{n, 1} = ⌈n/2⌉`. -/
theorem numEquivLCD_one_zmod_two (n : ℕ) :
    numEquivLCD (RingEquiv.refl (ZMod 2)) n 1 = (n + 1) / 2 := by
  rw [numEquivLCD_one_eq_card_filter isUnitaryMonomial_zmod_two]
  have h := card_filter_Icc_not_dvd 2 n
  have heq : (Finset.Icc 1 n).filter (fun w ↦ ((w : ℕ) : ZMod 2) ≠ 0) =
      (Finset.Icc 1 n).filter (fun w ↦ ¬ 2 ∣ w) := by
    ext w; simp [CharP.cast_eq_zero_iff (ZMod 2) 2]
  rw [heq, h]; omega

/-- Exact count of inequivalent ternary Euclidean LCD `[n, 1]` codes:
`N^{(3)}_{n, 1} = n - ⌊n/3⌋`. -/
theorem numEquivLCD_one_zmod_three (n : ℕ) :
    numEquivLCD (RingEquiv.refl (ZMod 3)) n 1 = n - n / 3 := by
  rw [numEquivLCD_one_eq_card_filter isUnitaryMonomial_zmod_three]
  convert card_filter_Icc_not_dvd 3 n using 2
  ext w; simp [CharP.cast_eq_zero_iff (ZMod 3) 3]

/-- Exact count of inequivalent quaternary Hermitian LCD `[n, 1]` codes:
`N^{(4)}_{n, 1} = ⌈n/2⌉`. -/
theorem numEquivLCD_one_quaternary [Finite F] [CharP F 2] (hF : Nat.card F = 4) (n : ℕ) :
    numEquivLCD (frobeniusEquiv F 2) n 1 = (n + 1) / 2 := by
  classical
  rw [numEquivLCD_one_eq_card_filter (isUnitaryMonomial_quaternary hF)]
  have h := card_filter_Icc_not_dvd 2 n
  have heq : (Finset.Icc 1 n).filter (fun w ↦ ((w : ℕ) : F) ≠ 0) =
      (Finset.Icc 1 n).filter (fun w ↦ ¬ 2 ∣ w) := by
    ext w; simp [CharP.cast_eq_zero_iff F 2]
  rw [heq, h]; omega

end DimOne

/-! ### 5. Inclusion-exclusion identity — Equation (3) (`eq:inclexcl`, Section 3.5) -/

section InclExcl

variable {F : Type*} [Field F]

/-- The subtype of `σ`-LCD `[n, k]` codes with minimum distance and dual distance at least `2`. -/
abbrev LCDCodeMinDistGeTwo [DecidableEq F] (σ : F ≃+* F) (n k : ℕ) : Type _ :=
  {C : LCDCode σ n k //
    2 ≤ (C.1 : Set (Fin n → F)).hammingMinDist ∧
    2 ≤ (σ.galoisDual C.1 : Set (Fin n → F)).hammingMinDist}

/-- `AreCodeEquivalent σ` restricted to `LCDCodeMinDistGeTwo σ n k`. -/
def lcdCodeMinDistGeTwoSetoid [DecidableEq F] (σ : F ≃+* F) (n k : ℕ) :
    Setoid (LCDCodeMinDistGeTwo σ n k) where
  r C D := AreCodeEquivalent σ C.1.1 D.1.1
  iseqv :=
    ⟨fun C ↦ AreCodeEquivalent.refl σ C.1.1,
     fun h ↦ AreCodeEquivalent.symm h,
     fun h1 h2 ↦ AreCodeEquivalent.trans h1 h2⟩

/-- The number `L'_{n, k}` of equivalence classes of `σ`-LCD `[n, k]` codes with minimum distance
and dual distance at least `2` (Section 3.5). -/
def numEquivLCDMinDistGeTwo [DecidableEq F] (σ : F ≃+* F) (n k : ℕ) : ℕ :=
  Nat.card (Quotient (lcdCodeMinDistGeTwoSetoid σ n k))

/-- Direct sum `C' ⊕ {0}` of a length-`m` code with the length-1 zero code, reindexed to
`Fin (m + 1)`. -/
def appendZero {m : ℕ} (C : LinearCode F (Fin m)) : LinearCode F (Fin (m + 1)) :=
  (C.directSum (⊥ : LinearCode F (Fin 1))).map
    (LinearEquiv.funCongrLeft F F (finSumFinEquiv (m := m) (n := 1)).symm).toLinearMap

/-- Direct sum `C'' ⊕ F` of a length-`m` code with the length-1 ambient code, reindexed to
`Fin (m + 1)`. -/
def appendTop {m : ℕ} (C : LinearCode F (Fin m)) : LinearCode F (Fin (m + 1)) :=
  (C.directSum (⊤ : LinearCode F (Fin 1))).map
    (LinearEquiv.funCongrLeft F F (finSumFinEquiv (m := m) (n := 1)).symm).toLinearMap

theorem mem_appendZero_iff {m : ℕ} {C : LinearCode F (Fin m)} {x : Fin (m + 1) → F} :
    x ∈ appendZero C ↔ (fun i : Fin m ↦ x i.castSucc) ∈ C ∧ x (Fin.last m) = 0 := by
  rw [appendZero, Submodule.mem_map_equiv, Submodule.mem_directSum_iff]
  have h1 : (fun i : Fin m ↦
      (LinearEquiv.funCongrLeft F F (finSumFinEquiv (m := m) (n := 1)).symm).symm x (.inl i)) =
      fun i : Fin m ↦ x i.castSucc := funext fun i ↦ by
    simp only [LinearEquiv.funCongrLeft_symm, LinearEquiv.funCongrLeft_apply, Equiv.symm_symm,
      LinearMap.funLeft_apply, finSumFinEquiv_apply_left]
    exact congrArg x (Fin.ext rfl)
  have h2 : ((fun j : Fin 1 ↦
      (LinearEquiv.funCongrLeft F F (finSumFinEquiv (m := m) (n := 1)).symm).symm x (.inr j)) ∈
      (⊥ : LinearCode F (Fin 1))) ↔ x (Fin.last m) = 0 := by
    rw [Submodule.mem_bot, funext_iff, Fin.forall_fin_one]
    simp only [LinearEquiv.funCongrLeft_symm, LinearEquiv.funCongrLeft_apply, Equiv.symm_symm,
      LinearMap.funLeft_apply, finSumFinEquiv_apply_right, Pi.zero_apply]
    have hl : Fin.natAdd m (0 : Fin 1) = Fin.last m := Fin.ext (by simp)
    rw [hl]
  rw [h1, h2]

theorem mem_appendTop_iff {m : ℕ} {C : LinearCode F (Fin m)} {x : Fin (m + 1) → F} :
    x ∈ appendTop C ↔ (fun i : Fin m ↦ x i.castSucc) ∈ C := by
  rw [appendTop, Submodule.mem_map_equiv, Submodule.mem_directSum_iff]
  have h1 : (fun i : Fin m ↦
      (LinearEquiv.funCongrLeft F F (finSumFinEquiv (m := m) (n := 1)).symm).symm x (.inl i)) =
      fun i : Fin m ↦ x i.castSucc := funext fun i ↦ by
    simp only [LinearEquiv.funCongrLeft_symm, LinearEquiv.funCongrLeft_apply, Equiv.symm_symm,
      LinearMap.funLeft_apply, finSumFinEquiv_apply_left]
    exact congrArg x (Fin.ext rfl)
  rw [h1]; simp

theorem finrank_appendZero {m : ℕ} (C : LinearCode F (Fin m)) :
    Module.finrank F (appendZero C) = Module.finrank F C := by
  rw [appendZero, LinearEquiv.finrank_map_eq, Submodule.finrank_directSum, finrank_bot, add_zero]

theorem finrank_appendTop {m : ℕ} (C : LinearCode F (Fin m)) :
    Module.finrank F (appendTop C) = Module.finrank F C + 1 := by
  rw [appendTop, LinearEquiv.finrank_map_eq, Submodule.finrank_directSum, finrank_top,
    Module.finrank_fintype_fun_eq_card, Fintype.card_fin]

theorem galoisDual_appendZero (σ : F ≃+* F) {m : ℕ} (C : LinearCode F (Fin m)) :
    σ.galoisDual (appendZero C) = appendTop (σ.galoisDual C) := by
  ext y
  rw [RingEquiv.mem_galoisDual, mem_appendTop_iff, RingEquiv.mem_galoisDual]
  constructor
  · intro hy x hx
    have h0 := hy (Fin.snoc x 0) (mem_appendZero_iff.mpr ⟨by simpa using hx, by simp⟩)
    rw [Fin.sum_univ_castSucc] at h0
    simpa using h0
  · intro hy x hx
    obtain ⟨hxC, hxlast⟩ := mem_appendZero_iff.mp hx
    rw [Fin.sum_univ_castSucc, hxlast, zero_mul, add_zero]
    exact hy _ hxC

theorem galoisDual_appendTop (σ : F ≃+* F) {m : ℕ} (C : LinearCode F (Fin m)) :
    σ.galoisDual (appendTop C) = appendZero (σ.galoisDual C) := by
  ext y
  rw [RingEquiv.mem_galoisDual, mem_appendZero_iff, RingEquiv.mem_galoisDual]
  constructor
  · intro hy
    refine ⟨fun x hx ↦ ?_, ?_⟩
    · have h0 := hy (Fin.snoc x 0) (mem_appendTop_iff.mpr (by simpa using hx))
      rw [Fin.sum_univ_castSucc] at h0
      simpa using h0
    · let e : Fin (m + 1) → F := Fin.snoc (0 : Fin m → F) 1
      have he : e ∈ appendTop C := by
        rw [mem_appendTop_iff]
        have : (fun i : Fin m ↦ e i.castSucc) = 0 := funext fun i ↦ by simp [e]
        rw [this]; exact C.zero_mem
      have h0 := hy e he
      rw [Fin.sum_univ_castSucc] at h0
      simp only [e, Fin.snoc_castSucc, Pi.zero_apply, zero_mul, Finset.sum_const_zero,
        Fin.snoc_last, one_mul, zero_add] at h0
      exact σ.map_eq_zero_iff.mp h0
  · rintro ⟨hyC, hylast⟩ x hx
    rw [Fin.sum_univ_castSucc, hylast, map_zero, mul_zero, add_zero]
    exact hyC _ (mem_appendTop_iff.mp hx)

theorem isGaloisLCD_appendZero_iff (σ : F ≃+* F) {m : ℕ} (C : LinearCode F (Fin m)) :
    IsGaloisLCD σ (appendZero C) ↔ IsGaloisLCD σ C := by
  simp only [isGaloisLCD_iff_galoisHull_eq_bot, galoisHull_def, galoisDual_appendZero,
    Submodule.eq_bot_iff, Submodule.mem_inf, mem_appendZero_iff, mem_appendTop_iff]
  constructor
  · intro h x ⟨hxC, hxD⟩
    have h0 := h (Fin.snoc x 0) ⟨⟨by simpa using hxC, by simp⟩, by simpa using hxD⟩
    exact funext fun i ↦ by simpa using congrFun h0 i.castSucc
  · intro h x ⟨⟨hxC, hxlast⟩, hxD⟩
    have h0 := h (fun i : Fin m ↦ x i.castSucc) ⟨hxC, hxD⟩
    exact funext fun i ↦ Fin.lastCases hxlast (fun j ↦ congrFun h0 j) i

theorem isGaloisLCD_appendTop_iff (σ : F ≃+* F) {m : ℕ} (C : LinearCode F (Fin m)) :
    IsGaloisLCD σ (appendTop C) ↔ IsGaloisLCD σ C := by
  simp only [isGaloisLCD_iff_galoisHull_eq_bot, galoisHull_def, galoisDual_appendTop,
    Submodule.eq_bot_iff, Submodule.mem_inf, mem_appendZero_iff, mem_appendTop_iff]
  constructor
  · intro h x ⟨hxC, hxD⟩
    have h0 := h (Fin.snoc x 0) ⟨by simpa using hxC, ⟨by simpa using hxD, by simp⟩⟩
    exact funext fun i ↦ by simpa using congrFun h0 i.castSucc
  · intro h x ⟨hxC, ⟨hxD, hxlast⟩⟩
    have h0 := h (fun i : Fin m ↦ x i.castSucc) ⟨hxC, hxD⟩
    exact funext fun i ↦ Fin.lastCases hxlast (fun j ↦ congrFun h0 j) i

theorem hammingMinDist_appendZero [DecidableEq F] {m : ℕ} (C : LinearCode F (Fin m)) :
    (appendZero C : Set (Fin (m + 1) → F)).hammingMinDist =
      (C : Set (Fin m → F)).hammingMinDist := by
  have heq : IsPermutationEquivalent (C.directSum (⊥ : LinearCode F (Fin 1))) (appendZero C) :=
    isPermutationEquivalent_iff.mpr ⟨finSumFinEquiv, rfl⟩
  rw [← heq.hammingMinDist_eq, TauCeti.hammingMinDist_directSum_bot]

/-- Equivalent codes have the same minimum distance. -/
theorem AreCodeEquivalent.hammingMinDist_eq [DecidableEq F] {σ : F ≃+* F} {n : ℕ}
    {C D : LinearCode F (Fin n)} (h : AreCodeEquivalent σ C D) :
    (C : Set (Fin n → F)).hammingMinDist = (D : Set (Fin n → F)).hammingMinDist := by
  obtain ⟨g, hg, rfl⟩ := h
  obtain ⟨u, e, rfl⟩ := mem_monomialGroup.mp (codeEquivGroup_le_monomialGroup σ (Fin n) hg)
  exact IsMonomialEquivalent.hammingMinDist_eq (isMonomialEquivalent_iff.mpr ⟨u, e, rfl⟩)

/-- A linear code `C` has minimum distance `1` if and only if it contains a standard basis vector
`Pi.single j 1`. -/
theorem hammingMinDist_eq_one_iff_exists_single_mem [DecidableEq F] {n : ℕ}
    (C : LinearCode F (Fin n)) :
    (C : Set (Fin n → F)).hammingMinDist = 1 ↔ ∃ j : Fin n, Pi.single j (1 : F) ∈ C := by
  constructor
  · intro hd
    have hne : C.toAddSubgroup ≠ ⊥ := fun hbot ↦ by
      have hsub : (C : Set (Fin n → F)).Subsingleton := fun x hx y hy ↦ by
        have hx0 : x = 0 := AddSubgroup.mem_bot.mp (hbot ▸ (hx : x ∈ C.toAddSubgroup))
        have hy0 : y = 0 := AddSubgroup.mem_bot.mp (hbot ▸ (hy : y ∈ C.toAddSubgroup))
        rw [hx0, hy0]
      rw [Set.hammingMinDist_eq_zero_of_subsingleton hsub] at hd; omega
    obtain ⟨x, hxC, _, hwx⟩ := Set.exists_hammingNorm_eq_hammingMinDist hne
    change hammingNorm x = (C : Set (Fin n → F)).hammingMinDist at hwx
    rw [hd] at hwx
    obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hwx
    have hjmem : j ∈ Finset.univ.filter (fun i : Fin n ↦ x i ≠ 0) := by
      rw [hj]; exact Finset.mem_singleton_self j
    have hxj : x j ≠ 0 := (Finset.mem_filter.mp hjmem).2
    have hsingle : (x j)⁻¹ • x = Pi.single j (1 : F) := by
      funext i
      by_cases hij : i = j
      · subst hij; simp [hxj]
      · have hxi : x i = 0 := by
          by_contra hne0
          have : i ∈ ({j} : Finset (Fin n)) :=
            hj ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne0⟩
          exact hij (Finset.mem_singleton.mp this)
        simp [hij, hxi]
    exact ⟨j, hsingle ▸ C.smul_mem (x j)⁻¹ hxC⟩
  · rintro ⟨j, hj⟩
    have hne : (Pi.single j (1 : F) : Fin n → F) ≠ 0 := fun h ↦
      one_ne_zero (α := F) (by simpa using congrFun h j)
    have hle : (C : Set (Fin n → F)).hammingMinDist ≤ 1 := by
      calc (C : Set (Fin n → F)).hammingMinDist
          ≤ hammingNorm (Pi.single j (1 : F) : Fin n → F) :=
            Set.hammingMinDist_le_hammingNorm C.zero_mem hj hne
        _ = 1 := by
          have : Finset.univ.filter (fun i : Fin n ↦ (Pi.single j (1 : F) : Fin n → F) i ≠ 0) =
              {j} := by ext i; simp [Pi.single_apply]
          rw [hammingNorm, this, Finset.card_singleton]
    have hpos : 0 < (C : Set (Fin n → F)).hammingMinDist :=
      Set.hammingMinDist_pos_iff.mpr ⟨Pi.single j 1, hj, 0, C.zero_mem, hne⟩
    omega

/-- A linear code `C` has dual distance `d(C^⊥) = 1` if and only if `C` has a zero coordinate. -/
theorem hammingMinDist_galoisDual_eq_one_iff_exists_zeroCoord [DecidableEq F] (σ : F ≃+* F)
    {n : ℕ} (C : LinearCode F (Fin n)) :
    (σ.galoisDual C : Set (Fin n → F)).hammingMinDist = 1 ↔ ∃ j : Fin n, ∀ x ∈ C, x j = 0 := by
  rw [hammingMinDist_eq_one_iff_exists_single_mem]
  refine exists_congr fun j ↦ ?_
  rw [RingEquiv.mem_galoisDual]
  refine forall₂_congr fun x _ ↦ ?_
  have hsum : ∑ i : Fin n, x i * σ ((Pi.single j (1 : F) : Fin n → F) i) = x j := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij; simp [Pi.single_eq_of_ne hij]
    · intro h; exact False.elim (h (Finset.mem_univ j))
  rw [hsum]

private lemma swap_fixes_of_zeroCoords {n : ℕ} (C : LinearCode F (Fin n)) {i j : Fin n}
    (hi : ∀ x ∈ C, x i = 0) (hj : ∀ x ∈ C, x j = 0) :
    C.map (LinearEquiv.funCongrLeft F F (Equiv.swap i j).symm).toLinearMap = C := by
  have heq : ∀ y : Fin n → F, y i = 0 → y j = 0 →
      (LinearEquiv.funCongrLeft F F (Equiv.swap i j).symm).symm y = y := by
    intro y hyi hyj
    funext r
    simp only [LinearEquiv.funCongrLeft_symm, LinearEquiv.funCongrLeft_apply, Equiv.symm_symm,
      LinearMap.funLeft_apply]
    by_cases hri : r = i
    · subst hri; rw [Equiv.swap_apply_left, hyj, hyi]
    · by_cases hrj : r = j
      · subst hrj; rw [Equiv.swap_apply_right, hyi, hyj]
      · rw [Equiv.swap_apply_of_ne_of_ne hri hrj]
  ext x
  rw [Submodule.mem_map_equiv]
  constructor
  · intro hx
    have hxi : x i = 0 := by
      have h := hj _ hx; simpa [LinearEquiv.funCongrLeft_symm] using h
    have hxj : x j = 0 := by
      have h := hi _ hx; simpa [LinearEquiv.funCongrLeft_symm] using h
    rwa [heq x hxi hxj] at hx
  · intro hx
    rwa [heq x (hi x hx) (hj x hx)]

private lemma areCodeEquivalent_iff_monomial (σ : F ≃+* F) {n : ℕ} (C D : LinearCode F (Fin n)) :
    AreCodeEquivalent σ C D ↔
      ∃ (u : Fin n → Fˣ) (e : Equiv.Perm (Fin n)),
        (¬ IsUnitaryMonomial σ → u = 1) ∧ C.map (monomialEquiv u e).toLinearMap = D := by
  by_cases hU : IsUnitaryMonomial σ
  · rw [areCodeEquivalent_of_isUnitaryMonomial hU, isMonomialEquivalent_iff]
    exact ⟨fun ⟨u, e, h⟩ ↦ ⟨u, e, fun h' ↦ False.elim (h' hU), h⟩, fun ⟨u, e, _, h⟩ ↦ ⟨u, e, h⟩⟩
  · rw [areCodeEquivalent_of_not_isUnitaryMonomial hU, isPermutationEquivalent_iff]
    constructor
    · rintro ⟨e, h⟩
      exact ⟨1, e, fun _ ↦ rfl, by rwa [monomialEquiv_one]⟩
    · rintro ⟨u, e, hu, h⟩
      rw [hu hU, monomialEquiv_one] at h
      exact ⟨e, h⟩

private lemma areCodeEquivalent_appendZero_of_areCodeEquivalent (σ : F ≃+* F) {m : ℕ}
    {C₁ C₂ : LinearCode F (Fin m)} (h : AreCodeEquivalent σ C₁ C₂) :
    AreCodeEquivalent σ (appendZero C₁) (appendZero C₂) := by
  obtain ⟨u, e, hu, hmap⟩ := (areCodeEquivalent_iff_monomial σ C₁ C₂).mp h
  let e' : Equiv.Perm (Fin (m + 1)) :=
    finSumFinEquiv.symm.trans ((e.sumCongr (Equiv.refl (Fin 1))).trans finSumFinEquiv)
  let u' : Fin (m + 1) → Fˣ := fun i ↦ Fin.lastCases 1 u i
  have hu' : ¬ IsUnitaryMonomial σ → u' = 1 := fun hU ↦
    funext fun i ↦ Fin.lastCases (by simp [u']) (fun j ↦ by simp [u', hu hU]) i
  have he'_cast : ∀ i : Fin m, e' i.castSucc = (e i).castSucc := fun i ↦ by
    have hi : i.castSucc = finSumFinEquiv (Sum.inl i) := Fin.ext (by simp)
    rw [hi]
    dsimp only [e']
    rw [Equiv.trans_apply, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.sumCongr_apply,
      Sum.map_inl, finSumFinEquiv_apply_left]
    exact Fin.ext rfl
  have he'_last : e' (Fin.last m) = Fin.last m := by
    have hl : Fin.last m = finSumFinEquiv (Sum.inr (0 : Fin 1)) := Fin.ext (by simp)
    rw [hl]
    dsimp only [e']
    rw [Equiv.trans_apply, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.sumCongr_apply,
      Sum.map_inr, Equiv.refl_apply]
  refine (areCodeEquivalent_iff_monomial σ _ _).mpr ⟨u', e', hu', ?_⟩
  ext x
  rw [Submodule.mem_map_equiv, mem_appendZero_iff, mem_appendZero_iff, ← hmap,
    Submodule.mem_map_equiv]
  have hfst : (fun i : Fin m ↦ (monomialEquiv u' e').symm x i.castSucc) =
      (monomialEquiv u e).symm (fun i : Fin m ↦ x i.castSucc) :=
    funext fun i ↦ by
      rw [monomialEquiv_symm_apply, monomialEquiv_symm_apply, he'_cast i]
      simp [u']
  have hlst : (monomialEquiv u' e').symm x (Fin.last m) = x (Fin.last m) := by
    rw [monomialEquiv_symm_apply, he'_last]
    simp [u']
  rw [hfst, hlst]

private lemma areCodeEquivalent_of_appendZero (σ : F ≃+* F) {m : ℕ}
    {C₁ C₂ : LinearCode F (Fin m)} (h : AreCodeEquivalent σ (appendZero C₁) (appendZero C₂)) :
    AreCodeEquivalent σ C₁ C₂ := by
  obtain ⟨u, e, hu, hmap⟩ := (areCodeEquivalent_iff_monomial σ _ _).mp h
  have hzero₂ : ∀ x ∈ appendZero C₂, x (Fin.last m) = 0 := fun x hx ↦ (mem_appendZero_iff.mp hx).2
  let j : Fin (m + 1) := e (Fin.last m)
  have hzero_j : ∀ x ∈ appendZero C₂, x j = 0 := by
    intro x hx
    rw [← hmap, Submodule.mem_map_equiv] at hx
    have h0 := (mem_appendZero_iff.mp hx).2
    simp only [monomialEquiv_symm_apply] at h0
    exact ((u (Fin.last m))⁻¹).isUnit.mul_right_eq_zero.mp h0
  let sw := Equiv.swap j (Fin.last m)
  have hsw_fix : (appendZero C₂).map (LinearEquiv.funCongrLeft F F sw.symm).toLinearMap =
      appendZero C₂ := swap_fixes_of_zeroCoords (appendZero C₂) hzero_j hzero₂
  let e₁ : Equiv.Perm (Fin (m + 1)) := e.trans sw
  have he₁_last : e₁ (Fin.last m) = Fin.last m := by simp [e₁, sw, j]
  have hmap₁ : (appendZero C₁).map (monomialEquiv u e₁).toLinearMap = appendZero C₂ := by
    have htr : monomialEquiv u e₁ =
        (monomialEquiv u e).trans (LinearEquiv.funCongrLeft F F sw.symm) := by
      rw [← monomialEquiv_one sw, monomialEquiv_trans]; simp [e₁]
    rw [htr, LinearEquiv.coe_trans, Submodule.map_comp, hmap, hsw_fix]
  have hlt : ∀ i : Fin m, (e₁ i.castSucc).val < m := fun i ↦
    Fin.lt_last_iff_ne_last.mpr fun h' ↦
      Fin.castSucc_ne_last i (e₁.injective (h'.trans he₁_last.symm))
  have hlt' : ∀ i : Fin m, (e₁.symm i.castSucc).val < m := fun i ↦ by
    have he₁' : e₁.symm (Fin.last m) = Fin.last m :=
      e₁.injective (by rw [Equiv.apply_symm_apply, he₁_last])
    exact Fin.lt_last_iff_ne_last.mpr fun h' ↦
      Fin.castSucc_ne_last i (e₁.symm.injective (h'.trans he₁'.symm))
  let e' : Equiv.Perm (Fin m) :=
    ⟨fun i ↦ ⟨(e₁ i.castSucc).val, hlt i⟩, fun i ↦ ⟨(e₁.symm i.castSucc).val, hlt' i⟩,
     fun i ↦ Fin.ext (by
       have h1 : (⟨(e₁ i.castSucc).val, hlt i⟩ : Fin m).castSucc = e₁ i.castSucc := rfl
       simp [h1]),
     fun i ↦ Fin.ext (by
       have h1 : (⟨(e₁.symm i.castSucc).val, hlt' i⟩ : Fin m).castSucc = e₁.symm i.castSucc := rfl
       simp [h1])⟩
  have he' : ∀ i : Fin m, e₁ i.castSucc = (e' i).castSucc := fun _ ↦ Fin.ext rfl
  refine (areCodeEquivalent_iff_monomial σ C₁ C₂).mpr
    ⟨fun i ↦ u i.castSucc, e', fun hU ↦ funext fun i ↦ congrFun (hu hU) i.castSucc, ?_⟩
  ext x
  rw [Submodule.mem_map_equiv]
  have hsnoc : Fin.snoc x 0 ∈ appendZero C₂ ↔ x ∈ C₂ := by rw [mem_appendZero_iff]; simp
  rw [← hsnoc, ← hmap₁, Submodule.mem_map_equiv, mem_appendZero_iff]
  have hfst : (fun i : Fin m ↦ (monomialEquiv u e₁).symm (Fin.snoc x 0) i.castSucc) =
      (monomialEquiv (fun i ↦ u i.castSucc) e').symm x :=
    funext fun i ↦ by
      rw [monomialEquiv_symm_apply, monomialEquiv_symm_apply, he' i, Fin.snoc_castSucc]
  have hlst : (monomialEquiv u e₁).symm (Fin.snoc x 0) (Fin.last m) = 0 := by
    rw [monomialEquiv_symm_apply, he₁_last, Fin.snoc_last, mul_zero]
  rw [hfst, hlst]; simp

/-- An LCD `[m + 1, k]` code `C` has dual distance `d(C^⊥) = 1` if and only if `C` is equivalent
to `C' ⊕ {0}` (`appendZero C'`) for an LCD `[m, k]` code `C'` (Section 3.5). -/
theorem hammingMinDist_galoisDual_eq_one_iff_exists_appendZero [DecidableEq F] (σ : F ≃+* F)
    {m k : ℕ} (C : LCDCode σ (m + 1) k) :
    (σ.galoisDual C.1 : Set (Fin (m + 1) → F)).hammingMinDist = 1 ↔
      ∃ C' : LCDCode σ m k, AreCodeEquivalent σ C.1 (appendZero C'.1) := by
  rw [hammingMinDist_galoisDual_eq_one_iff_exists_zeroCoord]
  constructor
  · rintro ⟨j, hj⟩
    let sw : Equiv.Perm (Fin (m + 1)) := Equiv.swap j (Fin.last m)
    let D : LinearCode F (Fin (m + 1)) :=
      C.1.map (LinearEquiv.funCongrLeft F F sw.symm).toLinearMap
    have hCD : AreCodeEquivalent σ C.1 D :=
      ⟨LinearEquiv.funCongrLeft F F sw.symm,
        permutationGroup_le_codeEquivGroup σ _ (funCongrLeft_mem_permutationGroup sw), rfl⟩
    let C0 : LinearCode F (Fin m) := D.map (LinearMap.funLeft F F Fin.castSucc)
    have hD_eq : D = appendZero C0 := by
      ext x
      rw [mem_appendZero_iff]
      constructor
      · intro hx
        have hlast : x (Fin.last m) = 0 := by
          dsimp only [D] at hx
          rw [Submodule.mem_map_equiv] at hx
          simpa [LinearEquiv.funCongrLeft_symm, sw] using hj _ hx
        exact ⟨Submodule.mem_map_of_mem hx, hlast⟩
      · rintro ⟨⟨y, hyD, hyx⟩, hlast⟩
        have hylast : y (Fin.last m) = 0 := by
          change y ∈ C.1.map (LinearEquiv.funCongrLeft F F sw.symm).toLinearMap at hyD
          rw [Submodule.mem_map_equiv] at hyD
          simpa [LinearEquiv.funCongrLeft_symm, sw] using hj _ hyD
        have hxy : x = y := funext fun i ↦
          Fin.lastCases (hlast.trans hylast.symm) (fun r ↦ (congrFun hyx r).symm) i
        rwa [hxy]
    have hLCD0 : IsGaloisLCD σ C0 := by
      rw [← isGaloisLCD_appendZero_iff σ, ← hD_eq]
      exact hCD.isGaloisLCD_iff.mp C.2.1
    have hdim0 : Module.finrank F C0 = k := by
      rw [← finrank_appendZero, ← hD_eq, ← hCD.finrank_eq, C.2.2]
    exact ⟨⟨C0, hLCD0, hdim0⟩, hD_eq ▸ hCD⟩
  · rintro ⟨C', hCE⟩
    rw [← hammingMinDist_galoisDual_eq_one_iff_exists_zeroCoord σ C.1,
      hCE.galoisDual.hammingMinDist_eq, hammingMinDist_galoisDual_eq_one_iff_exists_zeroCoord]
    exact ⟨Fin.last m, fun x hx ↦ (mem_appendZero_iff.mp hx).2⟩

/-- An LCD `[m + 1, k + 1]` code `C` has minimum distance `d(C) = 1` if and only if `C` is
equivalent to `C'' ⊕ F` (`appendTop C''`) for an LCD `[m, k]` code `C''` (Section 3.5). -/
theorem hammingMinDist_eq_one_iff_exists_appendTop [DecidableEq F] {σ : F ≃+* F}
    (hσ : Function.Involutive σ) {m k : ℕ} (C : LCDCode σ (m + 1) (k + 1)) :
    (C.1 : Set (Fin (m + 1) → F)).hammingMinDist = 1 ↔
      ∃ C'' : LCDCode σ m k, AreCodeEquivalent σ C.1 (appendTop C''.1) := by
  have hdimD : Module.finrank F (σ.galoisDual C.1) = m - k := by
    have hsum := RingEquiv.finrank_add_finrank_galoisDual σ C.1
    rw [Fintype.card_fin, C.2.2] at hsum; omega
  let CD : LCDCode σ (m + 1) (m - k) :=
    ⟨σ.galoisDual C.1, (isGaloisLCD_galoisDual_iff hσ C.1).mpr C.2.1, hdimD⟩
  have hdd : (C.1 : Set (Fin (m + 1) → F)).hammingMinDist =
      (σ.galoisDual CD.1 : Set (Fin (m + 1) → F)).hammingMinDist := by
    simp [CD, RingEquiv.galoisDual_galoisDual σ hσ]
  rw [hdd, hammingMinDist_galoisDual_eq_one_iff_exists_appendZero σ CD]
  have hkm : k ≤ m := by
    have hle := Submodule.finrank_le C.1
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin, C.2.2] at hle; omega
  constructor
  · rintro ⟨C', hCD⟩
    have hdim'' : Module.finrank F (σ.galoisDual C'.1) = k := by
      have hsum := RingEquiv.finrank_add_finrank_galoisDual σ C'.1
      rw [Fintype.card_fin, C'.2.2] at hsum; omega
    refine ⟨⟨σ.galoisDual C'.1, (isGaloisLCD_galoisDual_iff hσ C'.1).mpr C'.2.1, hdim''⟩, ?_⟩
    have hdual := hCD.galoisDual
    dsimp only [CD] at hdual
    rwa [RingEquiv.galoisDual_galoisDual σ hσ, galoisDual_appendZero] at hdual
  · rintro ⟨C'', hC⟩
    have hdim' : Module.finrank F (σ.galoisDual C''.1) = m - k := by
      have hsum := RingEquiv.finrank_add_finrank_galoisDual σ C''.1
      rw [Fintype.card_fin, C''.2.2] at hsum; omega
    refine ⟨⟨σ.galoisDual C''.1, (isGaloisLCD_galoisDual_iff hσ C''.1).mpr C''.2.1, hdim'⟩, ?_⟩
    have hdual := hC.galoisDual
    rwa [galoisDual_appendTop] at hdual

private lemma areCodeEquivalent_appendTop_iff {σ : F ≃+* F} (hσ : Function.Involutive σ) {m : ℕ}
    {C₁ C₂ : LinearCode F (Fin m)} :
    AreCodeEquivalent σ (appendTop C₁) (appendTop C₂) ↔ AreCodeEquivalent σ C₁ C₂ := by
  constructor
  · intro h
    have hd := h.galoisDual
    rw [galoisDual_appendTop, galoisDual_appendTop] at hd
    have hd' := (areCodeEquivalent_of_appendZero σ hd).galoisDual
    rwa [RingEquiv.galoisDual_galoisDual σ hσ, RingEquiv.galoisDual_galoisDual σ hσ] at hd'
  · intro h
    have hd := (areCodeEquivalent_appendZero_of_areCodeEquivalent σ h.galoisDual).galoisDual
    rw [galoisDual_appendZero, galoisDual_appendZero,
      RingEquiv.galoisDual_galoisDual σ hσ, RingEquiv.galoisDual_galoisDual σ hσ] at hd
    exact hd

private def appendZeroQuotEquiv [DecidableEq F] (σ : F ≃+* F) (m k : ℕ) :
    Quotient (lcdCodeSetoid σ m k) ≃
      {q : Quotient (lcdCodeSetoid σ (m + 1) k) //
        Quotient.liftOn q (fun C ↦ (σ.galoisDual C.1 : Set (Fin (m + 1) → F)).hammingMinDist = 1)
          (fun _ _ h ↦ propext (by
            rw [AreCodeEquivalent.hammingMinDist_eq (AreCodeEquivalent.galoisDual h)]))} :=
  Equiv.ofBijective
    (Quotient.lift
      (fun C' : LCDCode σ m k ↦
        ⟨Quotient.mk (lcdCodeSetoid σ (m + 1) k)
          ⟨appendZero C'.1, (isGaloisLCD_appendZero_iff σ C'.1).mpr C'.2.1,
            by rw [finrank_appendZero, C'.2.2]⟩,
          (hammingMinDist_galoisDual_eq_one_iff_exists_zeroCoord σ _).mpr
            ⟨Fin.last m, fun x hx ↦ (mem_appendZero_iff.mp hx).2⟩⟩)
      (fun _ _ h ↦ Subtype.ext (Quotient.sound
        (areCodeEquivalent_appendZero_of_areCodeEquivalent σ h))))
    ⟨by
      intro q₁ q₂ hq
      refine Quotient.inductionOn₂ q₁ q₂ (fun C₁ C₂ h ↦ Quotient.sound ?_) hq
      exact areCodeEquivalent_of_appendZero σ (Quotient.exact (congrArg Subtype.val h)),
     by
      rintro ⟨q, hq⟩
      refine Quotient.inductionOn q (fun C hC ↦ ?_) hq
      obtain ⟨C', hCC'⟩ := (hammingMinDist_galoisDual_eq_one_iff_exists_appendZero σ C).mp hC
      exact ⟨Quotient.mk _ C', Subtype.ext (Quotient.sound hCC'.symm)⟩⟩

private def appendTopQuotEquiv [DecidableEq F] {σ : F ≃+* F} (hσ : Function.Involutive σ)
    (m k : ℕ) :
    Quotient (lcdCodeSetoid σ m k) ≃
      {q : Quotient (lcdCodeSetoid σ (m + 1) (k + 1)) //
        Quotient.liftOn q (fun C ↦ (C.1 : Set (Fin (m + 1) → F)).hammingMinDist = 1)
          (fun _ _ h ↦ propext (by rw [AreCodeEquivalent.hammingMinDist_eq h]))} :=
  Equiv.ofBijective
    (Quotient.lift
      (fun C'' : LCDCode σ m k ↦
        ⟨Quotient.mk (lcdCodeSetoid σ (m + 1) (k + 1))
          ⟨appendTop C''.1, (isGaloisLCD_appendTop_iff σ C''.1).mpr C''.2.1,
            by rw [finrank_appendTop, C''.2.2]⟩,
          (hammingMinDist_eq_one_iff_exists_single_mem _).mpr
            ⟨Fin.last m, by
              rw [mem_appendTop_iff]
              have : (fun i : Fin m ↦ (Pi.single (Fin.last m) (1 : F) : Fin (m + 1) → F)
                  i.castSucc) = 0 :=
                funext fun i ↦ by simp
              rw [this]; exact C''.1.zero_mem⟩⟩)
      (fun _ _ h ↦ Subtype.ext (Quotient.sound ((areCodeEquivalent_appendTop_iff hσ).mpr h))))
    ⟨by
      intro q₁ q₂ hq
      refine Quotient.inductionOn₂ q₁ q₂ (fun C₁ C₂ h ↦ Quotient.sound ?_) hq
      exact (areCodeEquivalent_appendTop_iff hσ).mp (Quotient.exact (congrArg Subtype.val h)),
     by
      rintro ⟨q, hq⟩
      refine Quotient.inductionOn q (fun C hC ↦ ?_) hq
      obtain ⟨C'', hCC''⟩ := (hammingMinDist_eq_one_iff_exists_appendTop hσ C).mp hC
      exact ⟨Quotient.mk _ C'', Subtype.ext (Quotient.sound hCC''.symm)⟩⟩

private lemma numEquivLCD_inclexcl_succ [Finite F] [DecidableEq F] {σ : F ≃+* F}
    (hσ : Function.Involutive σ) {m r : ℕ} (hrm : r ≤ m) :
    numEquivLCD σ (m + 2) (r + 1) + numEquivLCD σ m r =
      numEquivLCDMinDistGeTwo σ (m + 2) (r + 1) +
        numEquivLCD σ (m + 1) (r + 1) + numEquivLCD σ (m + 1) r := by
  have := finite_lcdCode (F := F) σ (m + 2) (r + 1)
  let _ := Fintype.ofFinite (Quotient (lcdCodeSetoid σ (m + 2) (r + 1)))
  classical
  let Q := Quotient (lcdCodeSetoid σ (m + 2) (r + 1))
  let pA : Q → Prop := fun q ↦
    Quotient.liftOn q (fun C ↦ (σ.galoisDual C.1 : Set (Fin (m + 2) → F)).hammingMinDist = 1)
      (fun _ _ h ↦ propext (by
        rw [AreCodeEquivalent.hammingMinDist_eq (AreCodeEquivalent.galoisDual h)]))
  let pB : Q → Prop := fun q ↦
    Quotient.liftOn q (fun C ↦ (C.1 : Set (Fin (m + 2) → F)).hammingMinDist = 1)
      (fun _ _ h ↦ propext (by rw [AreCodeEquivalent.hammingMinDist_eq h]))
  let A : Finset Q := Finset.univ.filter pA
  let B : Finset Q := Finset.univ.filter pB
  have hA : A.card = numEquivLCD σ (m + 1) (r + 1) := by
    rw [numEquivLCD_eq_card, Nat.card_congr (appendZeroQuotEquiv σ (m + 1) (r + 1)),
      Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hB : B.card = numEquivLCD σ (m + 1) r := by
    rw [numEquivLCD_eq_card, Nat.card_congr (appendTopQuotEquiv hσ (m + 1) r),
      Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hAB : (A ∩ B).card = numEquivLCD σ m r := by
    let e₁ := appendTopQuotEquiv hσ m r
    let e₂ := appendZeroQuotEquiv σ (m + 1) (r + 1)
    have hcomp_B : ∀ q' : Quotient (lcdCodeSetoid σ (m + 1) (r + 1)),
        pB (e₂ q').1 ↔
          Quotient.liftOn q' (fun C ↦ (C.1 : Set (Fin (m + 1) → F)).hammingMinDist = 1)
            (fun _ _ h ↦ propext (by rw [AreCodeEquivalent.hammingMinDist_eq h])) := by
      intro q'
      refine Quotient.inductionOn q' fun C' ↦ ?_
      change (appendZero C'.1 : Set (Fin (m + 2) → F)).hammingMinDist = 1 ↔
        (C'.1 : Set (Fin (m + 1) → F)).hammingMinDist = 1
      rw [hammingMinDist_appendZero]
    let eAB : Quotient (lcdCodeSetoid σ m r) ≃ {q : Q // q ∈ A ∩ B} :=
      { toFun := fun q ↦ ⟨(e₂ (e₁ q).1).1, Finset.mem_inter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (e₂ (e₁ q).1).2⟩,
           Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hcomp_B (e₁ q).1).mpr (e₁ q).2⟩⟩⟩
        invFun := fun ⟨q, hq⟩ ↦
          let hA' : pA q := (Finset.mem_filter.mp (Finset.mem_inter.mp hq).1).2
          let hB' : pB q := (Finset.mem_filter.mp (Finset.mem_inter.mp hq).2).2
          e₁.symm ⟨e₂.symm ⟨q, hA'⟩, (hcomp_B _).mp (by simpa using hB')⟩
        left_inv := fun q ↦ by simp
        right_inv := fun ⟨q, hq⟩ ↦ Subtype.ext (by simp) }
    rw [numEquivLCD_eq_card, Nat.card_congr eAB, Nat.card_eq_fintype_card, Fintype.card_coe]
  have hcompl : (Finset.univ \ (A ∪ B)).card = numEquivLCDMinDistGeTwo σ (m + 2) (r + 1) := by
    have hpos_of_finrank : ∀ E : LinearCode F (Fin (m + 2)),
        0 < Module.finrank F E → 0 < (E : Set (Fin (m + 2) → F)).hammingMinDist := fun E hE ↦ by
      rw [Set.hammingMinDist_pos_iff]
      have hne : E ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hE; omega
      obtain ⟨x, hxE, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
      exact ⟨x, hxE, 0, E.zero_mem, hx0⟩
    have hmem_compl : ∀ C : LCDCode σ (m + 2) (r + 1),
        Quotient.mk (lcdCodeSetoid σ (m + 2) (r + 1)) C ∈ Finset.univ \ (A ∪ B) ↔
          2 ≤ (C.1 : Set (Fin (m + 2) → F)).hammingMinDist ∧
          2 ≤ (σ.galoisDual C.1 : Set (Fin (m + 2) → F)).hammingMinDist := by
      intro C
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_filter, A, B, pA, pB, Quotient.liftOn_mk, not_or]
      have h1 := hpos_of_finrank C.1 (by omega)
      have hsum := RingEquiv.finrank_add_finrank_galoisDual σ C.1
      rw [Fintype.card_fin, C.2.2] at hsum
      have h2 := hpos_of_finrank (σ.galoisDual C.1) (by omega)
      omega
    let eC : Quotient (lcdCodeMinDistGeTwoSetoid σ (m + 2) (r + 1)) ≃
        {q : Q // q ∈ Finset.univ \ (A ∪ B)} :=
      Equiv.ofBijective
        (Quotient.lift
          (fun C : LCDCodeMinDistGeTwo σ (m + 2) (r + 1) ↦
            ⟨Quotient.mk (lcdCodeSetoid σ (m + 2) (r + 1)) C.1, (hmem_compl C.1).mpr C.2⟩)
          (fun _ _ h ↦ Subtype.ext (Quotient.sound h)))
        ⟨by
          intro q₁ q₂ hq
          refine Quotient.inductionOn₂ q₁ q₂ (fun C₁ C₂ h ↦ ?_) hq
          have h' : Quotient.mk (lcdCodeSetoid σ (m + 2) (r + 1)) C₁.1 =
              Quotient.mk (lcdCodeSetoid σ (m + 2) (r + 1)) C₂.1 := congrArg Subtype.val h
          have hrel : AreCodeEquivalent σ C₁.1.1 C₂.1.1 := Quotient.exact h'
          exact Quotient.sound hrel,
         by
          rintro ⟨q, hq⟩
          refine Quotient.inductionOn q (fun C hC ↦ ?_) hq
          exact ⟨Quotient.mk _ ⟨C, (hmem_compl C).mp hC⟩, rfl⟩⟩
    rw [numEquivLCDMinDistGeTwo, Nat.card_congr eC, Nat.card_eq_fintype_card, Fintype.card_coe]
  have huniv : (Finset.univ : Finset Q).card = numEquivLCD σ (m + 2) (r + 1) := by
    rw [numEquivLCD_eq_card, Nat.card_eq_fintype_card, Finset.card_univ]
  have h1 : (Finset.univ \ (A ∪ B)).card + (A ∪ B).card = (Finset.univ : Finset Q).card :=
    Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _)
  have h2 : (A ∪ B).card + (A ∩ B).card = A.card + B.card :=
    Finset.card_union_add_card_inter A B
  omega

/-- **Equation (3) (`eq:inclexcl`)**, additive form (Section 3.5):
`N^{(q)}_{n, k} + N^{(q)}_{n - 2, k - 1} = L'_{n, k} + N^{(q)}_{n - 1, k} + N^{(q)}_{n - 1, k - 1}`
for every finite field `F`, involutive `σ : F ≃+* F`, `2 ≤ n`, and `1 ≤ k ≤ n - 1`. -/
theorem numEquivLCD_add_eq_inclexcl [Finite F] [DecidableEq F] {σ : F ≃+* F}
    (hσ : Function.Involutive σ) {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k) (hkn : k ≤ n - 1) :
    numEquivLCD σ n k + numEquivLCD σ (n - 2) (k - 1) =
      numEquivLCDMinDistGeTwo σ n k + numEquivLCD σ (n - 1) k +
        numEquivLCD σ (n - 1) (k - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, (Nat.sub_add_cancel hn).symm⟩
  obtain ⟨r, rfl⟩ : ∃ r, k = r + 1 := ⟨k - 1, (Nat.sub_add_cancel hk).symm⟩
  have hrm : r ≤ m := by omega
  simpa using numEquivLCD_inclexcl_succ hσ hrm

/-- **Equation (3) (`eq:inclexcl`)**, subtraction form (Section 3.5):
`N^{(q)}_{n, k} = L'_{n, k} + N^{(q)}_{n - 1, k} + N^{(q)}_{n - 1, k - 1} - N^{(q)}_{n - 2, k - 1}`.
-/
theorem numEquivLCD_eq_inclexcl [Finite F] [DecidableEq F] {σ : F ≃+* F}
    (hσ : Function.Involutive σ) {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k) (hkn : k ≤ n - 1) :
    numEquivLCD σ n k =
      numEquivLCDMinDistGeTwo σ n k + numEquivLCD σ (n - 1) k + numEquivLCD σ (n - 1) (k - 1) -
        numEquivLCD σ (n - 2) (k - 1) := by
  have h := numEquivLCD_add_eq_inclexcl hσ hn hk hkn
  omega

end InclExcl

end Papers.arxiv_2610_30561
