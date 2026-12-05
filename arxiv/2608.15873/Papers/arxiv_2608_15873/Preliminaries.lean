module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Murali Menon, "Two Questions on
   $G$-harmonic Tuples", arXiv:2608.15873, https://arxiv.org/abs/2608.15873. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Coset.Cover
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Int.ModEq
public import Mathlib.GroupTheory.IndexNormal

import PaperLib.GroupTheory.Factorization.Basic
import PaperLib.GroupTheory.Index.Coprime
import PaperLib.GroupTheory.Index.NormalCore
import Mathlib.Data.ZMod.QuotientGroup
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup

/-!
# Preliminaries on $G$-Harmonic Tuples, $\mathbb{Z}$-Harmonic Tuples, and Residue Obstructions

This module formalizes the foundational definitions, quotient reductions, product-set index
formulas, and modular residue obstructions from Murali Menon, *Two Questions on $G$-Harmonic
Tuples* (`arXiv:2608.15873`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2608_15873.IsGHarmonic`: $G$-harmonicity of an indexed tuple `a : ι → ℕ` of
  positive integers via pairwise disjoint left cosets of subgroups of indices `a i`, together with
  witness constructors, subtuple and equivalence invariance, group-isomorphism invariance, and the
  bridge from `Subgroup.IsDisjointLeftCosetCover`.
- `Papers.arxiv_2608_15873.IsZHarmonicWitness`, `Papers.arxiv_2608_15873.IsZHarmonic`:
  $\mathbb{Z}$-harmonicity witnesses `r : ι → ℤ` satisfying
  `¬ ((Nat.gcd (a i) (a j) : ℤ) ∣ (r i - r j))` for `i ≠ j`, equivalence with `Int.ModEq`,
  equivalence with pairwise disjoint additive residue classes `r i +ᵥ zmultiples (a i : ℤ)` in
  `ℤ`, classification `addSubgroup_int_eq_zmultiples_index` of additive subgroups of `ℤ`, and
  equivalence `isZHarmonic_iff_isGHarmonic_multiplicative_int` with
  `IsGHarmonic (Multiplicative ℤ)`.
- `Papers.arxiv_2608_15873.normalCoreInf`: intersection `⨅ i, (U i).normalCore` of normal cores,
  its normality and finite index for finite families of finite-index subgroups, finiteness of
  `G ⧸ normalCoreInf U`, preservation of subgroup and intersection indices under
  `QuotientGroup.mk'`, preservation and reflection of pairwise coset disjointness, and quotient
  reduction of `IsGHarmonic` to finite groups.
- `Papers.arxiv_2608_15873.subgroupAlpha`: the intersection parameter
  `α(U, V) = (U ⊓ V).index / Nat.lcm U.index V.index`, left-coset disjointness criteria via
  `h⁻¹ * g ∉ (V : Set G) * (U : Set G)`, unconditional `Nat.card` product formulas
  `natCard_mul_subgroup_mul_natCard_inf`, `natCard_mul_subgroup_mul_index_mul_index`,
  `natCard_mul_subgroup_mul_gcd_index`, `natCard_mul_subgroup_inf_mul_index`, finite-group division
  formula `natCard_mul_subgroup_eq_div`, and strict inequality
  `subgroupAlpha_lt_gcd_of_disjoint_leftCoset`.
- `Papers.arxiv_2608_15873.not_isZHarmonic_of_three_six_gcd_two_gcd_three`,
  `Papers.arxiv_2608_15873.not_isZHarmonic_of_four_six_gcd_two`,
  `Papers.arxiv_2608_15873.not_isZHarmonic_six_six_ten_twelve_fifteen`,
  `Papers.arxiv_2608_15873.isZHarmonic_succAbove_six_six_six_ten_fifteen`: modular parity and
  mod-`3` obstructions to $\mathbb{Z}$-harmonicity and sharpness on `4`-subtuples of
  `(6, 6, 6, 10, 15)`.

## Source correspondence

- `main.tex`, Section 1 (Introduction, lines 33–38):
  `IsGHarmonic`, `IsZHarmonicWitness`, `IsZHarmonic`,
  `isZHarmonicWitness_iff_pairwiseDisjoint_zmultiples`,
  `isZHarmonic_iff_isGHarmonic_multiplicative_int`.
- `main.tex`, Section 2 (, lines 74–96),
  Section 3 (line 137), and Section 4 (lines 199–203):
  `normalCoreInf`, `index_map_mk'_normalCoreInf`, `index_biInf_map_mk'_normalCoreInf`,
  `pairwiseDisjoint_smul_map_mk'_normalCoreInf_iff`, `IsGHarmonic.quotient_of_le`,
  `IsGHarmonic.exists_normal_finiteIndex_quotient`, `subgroupAlpha`,
  `disjoint_leftCoset_iff_inv_mul_notMem_mul`, `disjoint_leftCoset_iff_inv_mul_notMem_mul'`,
  `disjoint_leftCoset_self_iff`, `natCard_mul_subgroup_mul_natCard_inf`,
  `natCard_mul_subgroup_mul_index_mul_index`, `natCard_mul_subgroup_mul_gcd_index`,
  `natCard_mul_subgroup_eq_div`, `subgroupAlpha_lt_gcd_of_disjoint_leftCoset`,
  `natCard_mul_subgroup_inf_mul_index`.
- `main.tex`, Section 2, Lemma 2.1 (,
  lines 99–113): `not_isZHarmonic_of_three_six_gcd_two_gcd_three`,
  `not_isZHarmonic_of_card_filter_six_gcd_two_gcd_three`,
  `not_isZHarmonic_of_four_six_gcd_two`, `not_isZHarmonic_of_card_filter_six_gcd_two`.
- `main.tex`, Section 5 (lines 255–256) and Appendix A (line 323):
  `not_isZHarmonic_of_two_six_dvd_gcd_two_gcd_three`,
  `not_isZHarmonic_six_six_ten_twelve_fifteen`, `isZHarmonic_succAbove_six_six_six_ten_fifteen`.

## Formalization Notes

None.
-/

public section
open scoped Pointwise
namespace Papers.arxiv_2608_15873

/-! ### 1. $G$-harmonic tuples -/
section GHarmonic

/-- An indexed tuple `a : ι → ℕ` of positive integers is *$G$-harmonic* if there exist subgroups
`U i ≤ G` of index `a i` and coset representatives `g i : G` whose left cosets `g i • U i` are
pairwise disjoint. -/
def IsGHarmonic (G : Type*) [Group G] {ι : Type*} (a : ι → ℕ) : Prop :=
  (∀ i, 0 < a i) ∧ ∃ (U : ι → Subgroup G) (g : ι → G),
    (∀ i, (U i).index = a i) ∧ Set.PairwiseDisjoint Set.univ (fun i ↦ g i • (U i : Set G))
/-- Definitional unfolding of `IsGHarmonic`. -/
theorem isGHarmonic_def (G : Type*) [Group G] {ι : Type*} (a : ι → ℕ) :
    IsGHarmonic G a = ((∀ i, 0 < a i) ∧ ∃ (U : ι → Subgroup G) (g : ι → G),
      (∀ i, (U i).index = a i) ∧ Set.PairwiseDisjoint Set.univ (fun i ↦ g i • (U i : Set G))) := by
  rfl
/-- Characterization of `IsGHarmonic` via positive entries and pairwise disjoint left cosets. -/
@[simp, grind =] theorem isGHarmonic_iff {G : Type*} [Group G] {ι : Type*} {a : ι → ℕ} :
    IsGHarmonic G a ↔ (∀ i, 0 < a i) ∧ ∃ (U : ι → Subgroup G) (g : ι → G),
      (∀ i, (U i).index = a i) ∧ Set.PairwiseDisjoint Set.univ (fun i ↦ g i • (U i : Set G)) := by
  rfl
/-- Every entry of a $G$-harmonic tuple is strictly positive. -/
theorem IsGHarmonic.pos {G : Type*} [Group G] {ι : Type*} {a : ι → ℕ}
    (h : IsGHarmonic G a) (i : ι) : 0 < a i := h.1 i

/-- Construct `IsGHarmonic G a` from subgroups `U`, representatives `g`, positivity of `a`, index
equalities, and pairwise disjointness of left cosets. -/
theorem IsGHarmonic.of_witness {G : Type*} [Group G] {ι : Type*} {a : ι → ℕ}
    (U : ι → Subgroup G) (g : ι → G) (hpos : ∀ i, 0 < a i) (hidx : ∀ i, (U i).index = a i)
    (hdisj : Set.PairwiseDisjoint Set.univ (fun i ↦ g i • (U i : Set G))) :
    IsGHarmonic G a := ⟨hpos, U, g, hidx, hdisj⟩
/-- Construct `IsGHarmonic G a` from finite-index subgroups `U` and pairwise disjoint left cosets,
deducing `0 < a i` automatically from `(U i).FiniteIndex`. -/
theorem IsGHarmonic.of_finiteIndex {G : Type*} [Group G] {ι : Type*} {a : ι → ℕ}
    (U : ι → Subgroup G) (g : ι → G) (hfin : ∀ i, (U i).FiniteIndex)
    (hidx : ∀ i, (U i).index = a i)
    (hdisj : Set.PairwiseDisjoint Set.univ (fun i ↦ g i • (U i : Set G))) : IsGHarmonic G a :=
  ⟨fun i ↦ hidx i ▸ Nat.pos_of_ne_zero (hfin i).index_ne_zero, U, g, hidx, hdisj⟩
/-- Construct `IsGHarmonic G a` in `[Finite G]`, discharging `0 < a i` automatically. -/
theorem IsGHarmonic.of_finite {G : Type*} [Group G] [Finite G] {ι : Type*} {a : ι → ℕ}
    (U : ι → Subgroup G) (g : ι → G) (hidx : ∀ i, (U i).index = a i)
    (hdisj : Set.PairwiseDisjoint Set.univ (fun i ↦ g i • (U i : Set G))) : IsGHarmonic G a :=
  IsGHarmonic.of_finiteIndex U g (fun _ ↦ inferInstance) hidx hdisj
/-- Extract a $G$-harmonic witness together with `(U i).FiniteIndex` for every `i`. -/
theorem IsGHarmonic.exists_finiteIndex_witness {G : Type*} [Group G] {ι : Type*} {a : ι → ℕ}
    (h : IsGHarmonic G a) :
    ∃ (U : ι → Subgroup G) (g : ι → G), (∀ i, (U i).FiniteIndex) ∧ (∀ i, (U i).index = a i) ∧
      Set.PairwiseDisjoint Set.univ (fun i ↦ g i • (U i : Set G)) := by
  obtain ⟨hpos, U, g, hidx, hdisj⟩ := h
  exact ⟨U, g, fun i ↦ ⟨(hidx i).symm ▸ (hpos i).ne'⟩, hidx, hdisj⟩

/-- Restricting a $G$-harmonic tuple along an injective map preserves $G$-harmonicity. -/
theorem IsGHarmonic.comp_injective {G : Type*} [Group G] {ι κ : Type*} {a : ι → ℕ}
    (h : IsGHarmonic G a) {f : κ → ι} (hf : Function.Injective f) : IsGHarmonic G (a ∘ f) := by
  obtain ⟨hpos, U, g, hidx, hdisj⟩ := h
  exact ⟨fun k ↦ hpos (f k), U ∘ f, g ∘ f, fun k ↦ hidx (f k),
    fun _ _ _ _ hk ↦ hdisj trivial trivial (hf.ne hk)⟩
/-- Reindexing a tuple along an equivalence `e : κ ≃ ι` preserves and reflects $G$-harmonicity. -/
theorem isGHarmonic_comp_equiv {G : Type*} [Group G] {ι κ : Type*} {a : ι → ℕ} (e : κ ≃ ι) :
    IsGHarmonic G (a ∘ e) ↔ IsGHarmonic G a := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.comp_injective e.injective⟩
  have h' := h.comp_injective e.symm.injective
  rwa [show (a ∘ e) ∘ e.symm = a from funext fun i ↦ congrArg a (e.apply_symm_apply i)] at h'

/-- Transport `IsGHarmonic` forward along a multiplicative isomorphism `e : G ≃* H`. -/
theorem IsGHarmonic.map_mulEquiv {G H : Type*} [Group G] [Group H] {ι : Type*} {a : ι → ℕ}
    (h : IsGHarmonic G a) (e : G ≃* H) : IsGHarmonic H a := by
  obtain ⟨hpos, U, g, hidx, hdisj⟩ := h
  refine ⟨hpos, fun i ↦ (U i).map e.toMonoidHom, fun i ↦ e (g i), fun i ↦ ?_, ?_⟩
  · have hsurj : Function.Surjective e.toMonoidHom := e.surjective
    have hcomap : ((U i).map e.toMonoidHom).comap e.toMonoidHom = U i :=
      Subgroup.comap_map_eq_self_of_injective e.injective (U i)
    rw [← Subgroup.index_comap_of_surjective ((U i).map e.toMonoidHom) hsurj, hcomap, hidx i]
  · intro i _ j _ hij; refine Set.disjoint_left.mpr fun y hyi hyj ↦ ?_
    rw [mem_leftCoset_iff, SetLike.mem_coe, Subgroup.mem_map] at hyi hyj
    obtain ⟨ui, hui, heui⟩ := hyi; obtain ⟨uj, huj, heuj⟩ := hyj
    have hei : (g i)⁻¹ * e.symm y = ui := e.injective <| by
      rw [map_mul, map_inv, e.apply_symm_apply]; exact heui.symm
    have hej : (g j)⁻¹ * e.symm y = uj := e.injective <| by
      rw [map_mul, map_inv, e.apply_symm_apply]; exact heuj.symm
    have hxi : e.symm y ∈ g i • (U i : Set G) := by
      rw [mem_leftCoset_iff, SetLike.mem_coe, hei]; exact hui
    have hxj : e.symm y ∈ g j • (U j : Set G) := by
      rw [mem_leftCoset_iff, SetLike.mem_coe, hej]; exact huj
    exact Set.disjoint_left.mp (hdisj trivial trivial hij) hxi hxj
/-- Isomorphic groups have the exact same $G$-harmonic tuples. -/
theorem MulEquiv.isGHarmonic_iff {G H : Type*} [Group G] [Group H] (e : G ≃* H) {ι : Type*}
    {a : ι → ℕ} : IsGHarmonic G a ↔ IsGHarmonic H a :=
  ⟨fun h ↦ h.map_mulEquiv e, fun h ↦ h.map_mulEquiv e.symm⟩

/-- Every disjoint finite left-coset covering `Subgroup.IsDisjointLeftCosetCover Finset.univ U g`
yields a $G$-harmonic index tuple `a` whenever `(U i).index = a i` for all `i`. -/
theorem IsGHarmonic.of_isDisjointLeftCosetCover {G : Type*} [Group G] {ι : Type*} [Fintype ι]
    {U : ι → Subgroup G} {g : ι → G} {a : ι → ℕ}
    (hcov : Subgroup.IsDisjointLeftCosetCover Finset.univ U g)
    (hidx : ∀ i, (U i).index = a i) : IsGHarmonic G a := by
  refine IsGHarmonic.of_finiteIndex U g (fun i ↦ hcov.finiteIndex (Finset.mem_univ i)) hidx ?_
  simpa only [Finset.coe_univ] using (Subgroup.isDisjointLeftCosetCover_iff.mp hcov).2
/-- The index tuple `fun i ↦ (U i).index` of a disjoint left-coset partition of `G` indexed by a
`Fintype` is $G$-harmonic. -/
theorem IsGHarmonic.of_isDisjointLeftCosetCover_index {G : Type*} [Group G] {ι : Type*} [Fintype ι]
    {U : ι → Subgroup G} {g : ι → G}
    (hcov : Subgroup.IsDisjointLeftCosetCover Finset.univ U g) :
    IsGHarmonic G (fun i ↦ (U i).index) :=
  IsGHarmonic.of_isDisjointLeftCosetCover hcov fun _ ↦ rfl

end GHarmonic

/-! ### 2. $\mathbb{Z}$-harmonic tuples and residue classes in $\mathbb{Z}$ -/
section ZHarmonic

/-- An integer tuple `r : ι → ℤ` is a *witness* to the $\mathbb{Z}$-harmonicity of `a : ι → ℕ` if
`gcd(a i, a j)` does not divide `r i - r j` for any `i ≠ j`. -/
def IsZHarmonicWitness {ι : Type*} (a : ι → ℕ) (r : ι → ℤ) : Prop :=
  ∀ ⦃i j : ι⦄, i ≠ j → ¬ ((Nat.gcd (a i) (a j) : ℤ) ∣ (r i - r j))
/-- Definitional unfolding of `IsZHarmonicWitness`. -/
theorem isZHarmonicWitness_def {ι : Type*} (a : ι → ℕ) (r : ι → ℤ) :
    IsZHarmonicWitness a r =
      ∀ ⦃i j : ι⦄, i ≠ j → ¬ ((Nat.gcd (a i) (a j) : ℤ) ∣ (r i - r j)) := by rfl
/-- Pointwise divisibility characterization of `IsZHarmonicWitness`. -/
@[simp, grind =] theorem isZHarmonicWitness_iff {ι : Type*} {a : ι → ℕ} {r : ι → ℤ} :
    IsZHarmonicWitness a r ↔
      ∀ ⦃i j : ι⦄, i ≠ j → ¬ ((Nat.gcd (a i) (a j) : ℤ) ∣ (r i - r j)) := by rfl
/-- `IsZHarmonicWitness a r` holds iff `r i` and `r j` are incongruent modulo `gcd(a i, a j)` for
all `i ≠ j`. -/
theorem isZHarmonicWitness_iff_not_modEq {ι : Type*} {a : ι → ℕ} {r : ι → ℤ} :
    IsZHarmonicWitness a r ↔
      ∀ ⦃i j : ι⦄, i ≠ j → ¬ (r i ≡ r j [ZMOD (Nat.gcd (a i) (a j) : ℤ)]) := by
  refine forall_congr' fun _ ↦ forall_congr' fun _ ↦ imp_congr_right fun _ ↦ not_congr ?_
  rw [Int.modEq_iff_dvd, ← dvd_neg, neg_sub]
/-- `IsZHarmonicWitness a r` holds iff `r i % gcd(a i, a j) ≠ r j % gcd(a i, a j)` for `i ≠ j`. -/
theorem isZHarmonicWitness_iff_emod_ne {ι : Type*} {a : ι → ℕ} {r : ι → ℤ} :
    IsZHarmonicWitness a r ↔ ∀ ⦃i j : ι⦄, i ≠ j →
      r i % (Nat.gcd (a i) (a j) : ℤ) ≠ r j % (Nat.gcd (a i) (a j) : ℤ) :=
  isZHarmonicWitness_iff_not_modEq
/-- Under `IsZHarmonicWitness a r`, no multiple `d` of `Nat.gcd (a i) (a j)` divides `r i - r j`
when `i ≠ j`. -/
theorem IsZHarmonicWitness.not_dvd_of_gcd_dvd {ι : Type*} {a : ι → ℕ} {r : ι → ℤ}
    (hr : IsZHarmonicWitness a r) {i j : ι} (hij : i ≠ j) {d : ℕ}
    (hd : Nat.gcd (a i) (a j) ∣ d) : ¬ ((d : ℤ) ∣ (r i - r j)) :=
  fun h ↦ hr hij ((Int.natCast_dvd_natCast.mpr hd).trans h)
/-- Under `IsZHarmonicWitness a r`, `r i % d ≠ r j % d` whenever `i ≠ j` and
`Nat.gcd (a i) (a j) = d`. -/
theorem IsZHarmonicWitness.emod_ne_of_gcd_eq {ι : Type*} {a : ι → ℕ} {r : ι → ℤ}
    (hr : IsZHarmonicWitness a r) {i j : ι} (hij : i ≠ j) {d : ℕ}
    (hd : Nat.gcd (a i) (a j) = d) : r i % (d : ℤ) ≠ r j % (d : ℤ) := by
  intro heq; have hmod : r i ≡ r j [ZMOD (d : ℤ)] := heq
  rw [Int.modEq_iff_dvd, ← dvd_neg, neg_sub] at hmod
  exact hr.not_dvd_of_gcd_dvd hij (hd ▸ dvd_rfl) hmod

/-- An indexed tuple `a : ι → ℕ` of positive integers is *$\mathbb{Z}$-harmonic* if it admits a
$\mathbb{Z}$-harmonicity witness `r : ι → ℤ`. -/
def IsZHarmonic {ι : Type*} (a : ι → ℕ) : Prop :=
  (∀ i, 0 < a i) ∧ ∃ r : ι → ℤ, IsZHarmonicWitness a r
/-- Definitional unfolding of `IsZHarmonic`. -/
theorem isZHarmonic_def {ι : Type*} (a : ι → ℕ) :
    IsZHarmonic a = ((∀ i, 0 < a i) ∧ ∃ r : ι → ℤ, IsZHarmonicWitness a r) := by rfl
/-- Characterization of `IsZHarmonic`. -/
@[simp, grind =] theorem isZHarmonic_iff {ι : Type*} {a : ι → ℕ} :
    IsZHarmonic a ↔ (∀ i, 0 < a i) ∧ ∃ r : ι → ℤ, IsZHarmonicWitness a r := by rfl
/-- Every entry of a $\mathbb{Z}$-harmonic tuple is strictly positive. -/
theorem IsZHarmonic.pos {ι : Type*} {a : ι → ℕ} (h : IsZHarmonic a) (i : ι) : 0 < a i := h.1 i
/-- Restricting a $\mathbb{Z}$-harmonic witness along an injective map preserves the witness. -/
theorem IsZHarmonicWitness.comp_injective {ι κ : Type*} {a : ι → ℕ} {r : ι → ℤ}
    (hr : IsZHarmonicWitness a r) {f : κ → ι} (hf : Function.Injective f) :
    IsZHarmonicWitness (a ∘ f) (r ∘ f) := fun _ _ hk ↦ hr (hf.ne hk)
/-- Restricting a $\mathbb{Z}$-harmonic tuple along an injective map preserves
$\mathbb{Z}$-harmonicity. -/
theorem IsZHarmonic.comp_injective {ι κ : Type*} {a : ι → ℕ} (h : IsZHarmonic a)
    {f : κ → ι} (hf : Function.Injective f) : IsZHarmonic (a ∘ f) := by
  obtain ⟨hpos, r, hr⟩ := h; exact ⟨fun k ↦ hpos (f k), r ∘ f, hr.comp_injective hf⟩
/-- Reindexing along an equivalence `e : κ ≃ ι` preserves and reflects $\mathbb{Z}$-harmonicity. -/
theorem isZHarmonic_comp_equiv {ι κ : Type*} {a : ι → ℕ} (e : κ ≃ ι) :
    IsZHarmonic (a ∘ e) ↔ IsZHarmonic a := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.comp_injective e.injective⟩
  have h' := h.comp_injective e.symm.injective
  rwa [show (a ∘ e) ∘ e.symm = a from funext fun i ↦ congrArg a (e.apply_symm_apply i)] at h'

/-- Two additive residue classes `r +ᵥ mℤ` and `s +ᵥ nℤ` in `ℤ` are disjoint iff `gcd(m, n)` does
not divide `r - s`. -/
theorem disjoint_vadd_zmultiples_iff {m n : ℕ} {r s : ℤ} :
    Disjoint (r +ᵥ (AddSubgroup.zmultiples (m : ℤ) : Set ℤ))
      (s +ᵥ (AddSubgroup.zmultiples (n : ℤ) : Set ℤ)) ↔ ¬ ((Nat.gcd m n : ℤ) ∣ (r - s)) := by
  have hgcd : Int.gcd (m : ℤ) (n : ℤ) = Nat.gcd m n := by simp [Int.gcd]
  rw [Set.disjoint_left]
  refine ⟨fun hdisj hdvd ↦ ?_, fun hndvd x hxm hxn ↦ hndvd ?_⟩
  · have hmem : r - s ∈ AddSubgroup.zmultiples (m : ℤ) ⊔ AddSubgroup.zmultiples (n : ℤ) := by
      rw [Int.zmultiples_sup, hgcd, AddSubgroup.mem_zmultiples_iff]
      obtain ⟨k, hk⟩ := hdvd; exact ⟨k, by rw [smul_eq_mul, mul_comm, hk]⟩
    obtain ⟨u, hu, v, hv, _⟩ := AddSubgroup.mem_sup.mp hmem
    refine hdisj (a := r - u) ?_ ?_
    · rw [mem_leftAddCoset_iff, SetLike.mem_coe, show -r + (r - u) = -u by ring]
      exact (AddSubgroup.zmultiples (m : ℤ)).neg_mem hu
    · rw [mem_leftAddCoset_iff, SetLike.mem_coe, show -s + (r - u) = v by omega]; exact hv
  · rw [mem_leftAddCoset_iff, SetLike.mem_coe] at hxm hxn
    have hdiff : r - s ∈ AddSubgroup.zmultiples (m : ℤ) ⊔ AddSubgroup.zmultiples (n : ℤ) := by
      rw [show r - s = -(-r + x) + (-s + x) by ring]
      exact AddSubgroup.add_mem_sup ((AddSubgroup.zmultiples (m : ℤ)).neg_mem hxm) hxn
    rw [Int.zmultiples_sup, hgcd, AddSubgroup.mem_zmultiples_iff] at hdiff
    obtain ⟨k, hk⟩ := hdiff; exact ⟨k, by rw [← hk, smul_eq_mul, mul_comm]⟩
/-- `IsZHarmonicWitness a r` holds iff the additive residue classes `r i +ᵥ zmultiples (a i : ℤ)`
in `ℤ` are pairwise disjoint. -/
theorem isZHarmonicWitness_iff_pairwiseDisjoint_zmultiples {ι : Type*} {a : ι → ℕ} {r : ι → ℤ} :
    IsZHarmonicWitness a r ↔ Set.PairwiseDisjoint Set.univ
      (fun i ↦ r i +ᵥ (AddSubgroup.zmultiples (a i : ℤ) : Set ℤ)) :=
  ⟨fun hr _ _ _ _ hij ↦ disjoint_vadd_zmultiples_iff.mpr (hr hij),
    fun hdisj _ _ hij ↦ disjoint_vadd_zmultiples_iff.mp (hdisj trivial trivial hij)⟩
/-- Every additive subgroup `H ≤ ℤ` equals `AddSubgroup.zmultiples (H.index : ℤ)`. -/
theorem addSubgroup_int_eq_zmultiples_index (H : AddSubgroup ℤ) :
    H = AddSubgroup.zmultiples (H.index : ℤ) := by
  obtain ⟨n, rfl⟩ := (AddSubgroup.le_zmultiples_iff (1 : ℤ) H).mp fun z _ ↦ ⟨z, by simp⟩
  simp [Int.index_zmultiples]

private lemma addSubgroup_toSubgroup_index_int (H : AddSubgroup ℤ) :
    (AddSubgroup.toSubgroup H).index = H.index := by
  refine (Nat.card_congr (Equiv.ofBijective
    (Quotient.map' (fun x : ℤ ↦ Multiplicative.ofAdd x) fun x y h ↦ ?_) ⟨?_, ?_⟩)).symm
  · rw [QuotientAddGroup.leftRel_apply] at h; rw [QuotientGroup.leftRel_apply]; exact h
  · intro q₁ q₂ hq
    induction q₁ using Quotient.inductionOn' with | h x =>
    induction q₂ using Quotient.inductionOn' with | h y =>
    exact Quotient.sound' (QuotientAddGroup.leftRel_apply.mpr
      (QuotientGroup.leftRel_apply.mp (Quotient.exact' hq)))
  · intro q; induction q using Quotient.inductionOn' with | h x =>
    exact ⟨Quotient.mk'' (Multiplicative.toAdd x), rfl⟩

/-- A tuple `a : ι → ℕ` is $\mathbb{Z}$-harmonic iff it is `Multiplicative ℤ`-harmonic. -/
theorem isZHarmonic_iff_isGHarmonic_multiplicative_int {ι : Type*} {a : ι → ℕ} :
    IsZHarmonic a ↔ IsGHarmonic (Multiplicative ℤ) a := by
  refine and_congr_right fun _ ↦ ⟨fun ⟨r, hr⟩ ↦ ?_, fun ⟨U, g, hidx, hdisj⟩ ↦ ?_⟩
  · let U : ι → Subgroup (Multiplicative ℤ) := fun i ↦
      AddSubgroup.toSubgroup (AddSubgroup.zmultiples (a i : ℤ))
    refine ⟨U, fun i ↦ Multiplicative.ofAdd (r i), fun i ↦ ?_, ?_⟩
    · dsimp only [U]
      rw [addSubgroup_toSubgroup_index_int, Int.index_zmultiples, Int.natAbs_natCast]
    · have hpair := isZHarmonicWitness_iff_pairwiseDisjoint_zmultiples.mp hr
      intro i _ j _ hij; refine Set.disjoint_left.mpr fun x hxi hxj ↦ ?_
      rw [mem_leftCoset_iff, SetLike.mem_coe] at hxi hxj
      have hxi' : Multiplicative.toAdd x ∈ r i +ᵥ (AddSubgroup.zmultiples (a i : ℤ) : Set ℤ) := by
        rw [mem_leftAddCoset_iff, SetLike.mem_coe]; exact hxi
      have hxj' : Multiplicative.toAdd x ∈ r j +ᵥ (AddSubgroup.zmultiples (a j : ℤ) : Set ℤ) := by
        rw [mem_leftAddCoset_iff, SetLike.mem_coe]; exact hxj
      exact Set.disjoint_left.mp (hpair trivial trivial hij) hxi' hxj'
  · refine ⟨fun i ↦ Multiplicative.toAdd (g i),
      isZHarmonicWitness_iff_pairwiseDisjoint_zmultiples.mpr fun i _ j _ hij ↦ ?_⟩
    have hU (k : ι) : AddSubgroup.toSubgroup.symm (U k) = AddSubgroup.zmultiples (a k : ℤ) := by
      rw [addSubgroup_int_eq_zmultiples_index (AddSubgroup.toSubgroup.symm (U k)),
        ← addSubgroup_toSubgroup_index_int, OrderIso.apply_symm_apply, hidx k]
    refine Set.disjoint_left.mpr fun z hzi hzj ↦ ?_
    change z ∈ Multiplicative.toAdd (g i) +ᵥ (AddSubgroup.zmultiples (a i : ℤ) : Set ℤ) at hzi
    change z ∈ Multiplicative.toAdd (g j) +ᵥ (AddSubgroup.zmultiples (a j : ℤ) : Set ℤ) at hzj
    rw [← hU i, mem_leftAddCoset_iff, SetLike.mem_coe] at hzi
    rw [← hU j, mem_leftAddCoset_iff, SetLike.mem_coe] at hzj
    have hmi : Multiplicative.ofAdd z ∈ g i • (U i : Set (Multiplicative ℤ)) := by
      rw [mem_leftCoset_iff, SetLike.mem_coe]; exact hzi
    have hmj : Multiplicative.ofAdd z ∈ g j • (U j : Set (Multiplicative ℤ)) := by
      rw [mem_leftCoset_iff, SetLike.mem_coe]; exact hzj
    exact Set.disjoint_left.mp (hdisj trivial trivial hij) hmi hmj

end ZHarmonic

/-! ### 3. Normal-core quotient reduction to finite groups -/
section NormalCoreReduction

/-- The intersection `⨅ i, (U i).normalCore` of the normal cores of `U : ι → Subgroup G`. -/
def normalCoreInf {G : Type*} [Group G] {ι : Type*} (U : ι → Subgroup G) : Subgroup G :=
  ⨅ i, (U i).normalCore
/-- Definitional unfolding of `normalCoreInf`. -/
theorem normalCoreInf_def {G : Type*} [Group G] {ι : Type*} (U : ι → Subgroup G) :
    normalCoreInf U = ⨅ i, (U i).normalCore := by rfl
/-- `normalCoreInf U` equals `(⨅ i, U i).normalCore`. -/
theorem normalCoreInf_eq_normalCore_iInf {G : Type*} [Group G] {ι : Type*}
    (U : ι → Subgroup G) : normalCoreInf U = (⨅ i, U i).normalCore :=
  (Subgroup.normalCore_iInf U).symm
/-- `normalCoreInf U` is contained in every `U i`. -/
theorem normalCoreInf_le {G : Type*} [Group G] {ι : Type*} (U : ι → Subgroup G) (i : ι) :
    normalCoreInf U ≤ U i :=
  (iInf_le (fun j ↦ (U j).normalCore) i).trans (U i).normalCore_le
/-- `normalCoreInf U` is always a normal subgroup of `G`. -/
instance normalCoreInf_normal {G : Type*} [Group G] {ι : Type*} (U : ι → Subgroup G) :
    (normalCoreInf U).Normal := Subgroup.normal_iInf_normal fun i ↦ (U i).normalCore_normal
/-- For a finite family of finite-index subgroups, `normalCoreInf U` has finite index in `G`. -/
theorem normalCoreInf_finiteIndex {G : Type*} [Group G] {ι : Type*} [Finite ι]
    (U : ι → Subgroup G) (hU : ∀ i, (U i).FiniteIndex) : (normalCoreInf U).FiniteIndex := by
  cases nonempty_fintype ι
  exact Subgroup.finiteIndex_iInf fun i ↦ have : (U i).FiniteIndex := hU i; inferInstance
instance instFiniteIndexNormalCoreInf {G : Type*} [Group G] {ι : Type*} [Finite ι]
    (U : ι → Subgroup G) [∀ i, (U i).FiniteIndex] : (normalCoreInf U).FiniteIndex :=
  normalCoreInf_finiteIndex U fun _ ↦ inferInstance
/-- For a finite family of finite-index subgroups, `G ⧸ normalCoreInf U` is finite. -/
theorem finite_quotient_normalCoreInf {G : Type*} [Group G] {ι : Type*} [Finite ι]
    (U : ι → Subgroup G) (hU : ∀ i, (U i).FiniteIndex) : Finite (G ⧸ normalCoreInf U) := by
  have : (normalCoreInf U).FiniteIndex := normalCoreInf_finiteIndex U hU
  exact Nat.finite_of_card_ne_zero Subgroup.FiniteIndex.index_ne_zero
instance instFiniteQuotientNormalCoreInf {G : Type*} [Group G] {ι : Type*} [Finite ι]
    (U : ι → Subgroup G) [∀ i, (U i).FiniteIndex] : Finite (G ⧸ normalCoreInf U) :=
  finite_quotient_normalCoreInf U fun _ ↦ inferInstance

/-- Passing to `G ⧸ N` commutes with finite intersections `⨅ i ∈ s, U i` when `∀ i ∈ s, N ≤ U i`. -/
theorem map_mk'_biInf_eq {G : Type*} [Group G] {N : Subgroup G} [N.Normal] {ι : Type*}
    (s : Finset ι) {U : ι → Subgroup G} (hN : ∀ i ∈ s, N ≤ U i) :
    (⨅ i ∈ s, U i).map (QuotientGroup.mk' N) = ⨅ i ∈ s, (U i).map (QuotientGroup.mk' N) := by
  refine le_antisymm (le_iInf₂ fun i hi ↦ Subgroup.map_mono (iInf₂_le i hi)) fun q hq ↦ ?_
  obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective N q
  refine Subgroup.mem_map_of_mem _ ?_; simp only [Subgroup.mem_iInf] at hq ⊢; intro i hi
  obtain ⟨u, hu, hux⟩ := Subgroup.mem_map.mp (hq i hi)
  have hker : u⁻¹ * x ∈ N := (QuotientGroup.eq_one_iff (u⁻¹ * x)).mp
    (by change QuotientGroup.mk' N (u⁻¹ * x) = 1; rw [map_mul, map_inv, hux, inv_mul_cancel])
  simpa only [mul_inv_cancel_left] using (U i).mul_mem hu (hN i hi hker)
/-- Passing to `G ⧸ N` commutes with binary intersections whenever `N ≤ H`. -/
theorem map_mk'_inf_eq {G : Type*} [Group G] {N H K : Subgroup G} [N.Normal] (hNH : N ≤ H) :
    H.map (QuotientGroup.mk' N) ⊓ K.map (QuotientGroup.mk' N) =
      (H ⊓ K).map (QuotientGroup.mk' N) := by
  refine le_antisymm (fun q ⟨hqH, hqK⟩ ↦ ?_)
    (le_inf (Subgroup.map_mono inf_le_left) (Subgroup.map_mono inf_le_right))
  obtain ⟨h, hh, rfl⟩ := Subgroup.mem_map.mp hqH; obtain ⟨k, hk, hkh⟩ := Subgroup.mem_map.mp hqK
  have hker : h⁻¹ * k ∈ N := (QuotientGroup.eq_one_iff (h⁻¹ * k)).mp
    (by change QuotientGroup.mk' N (h⁻¹ * k) = 1; rw [map_mul, map_inv, hkh, inv_mul_cancel])
  have hkH : k ∈ H := by simpa only [mul_inv_cancel_left] using H.mul_mem hh (hNH hker)
  exact ⟨k, ⟨hkH, hk⟩, hkh⟩

/-- Passing to `G ⧸ normalCoreInf U` preserves the index of every `U i`. -/
theorem index_map_mk'_normalCoreInf {G : Type*} [Group G] {ι : Type*}
    (U : ι → Subgroup G) (i : ι) :
    ((U i).map (QuotientGroup.mk' (normalCoreInf U))).index = (U i).index :=
  Subgroup.index_map_mk'_eq_index_of_le (normalCoreInf_le U i)
/-- Passing to `G ⧸ normalCoreInf U` preserves the index of every finite intersection
`⨅ i ∈ s, U i`. -/
@[simp] theorem index_biInf_map_mk'_normalCoreInf {G : Type*} [Group G] {ι : Type*}
    (s : Finset ι) (U : ι → Subgroup G) :
    (⨅ i ∈ s, (U i).map (QuotientGroup.mk' (normalCoreInf U))).index = (⨅ i ∈ s, U i).index := by
  have hN : ∀ i ∈ s, normalCoreInf U ≤ U i := fun i _ ↦ normalCoreInf_le U i
  rw [← map_mk'_biInf_eq s hN, Subgroup.index_map_mk'_eq_index_of_le (le_iInf₂ hN)]
/-- Passing to `G ⧸ normalCoreInf U` commutes with binary intersections `(U i) ⊓ (U j)`. -/
theorem map_mk'_normalCoreInf_inf_eq {G : Type*} [Group G] {ι : Type*}
    (U : ι → Subgroup G) (i j : ι) :
    (U i).map (QuotientGroup.mk' (normalCoreInf U)) ⊓
        (U j).map (QuotientGroup.mk' (normalCoreInf U)) =
      (U i ⊓ U j).map (QuotientGroup.mk' (normalCoreInf U)) :=
  map_mk'_inf_eq (normalCoreInf_le U i)
/-- Passing to `G ⧸ normalCoreInf U` preserves every binary intersection index
`(U i ⊓ U j).index`. -/
@[simp] theorem index_inf_map_mk'_normalCoreInf {G : Type*} [Group G] {ι : Type*}
    (U : ι → Subgroup G) (i j : ι) :
    ((U i).map (QuotientGroup.mk' (normalCoreInf U)) ⊓
      (U j).map (QuotientGroup.mk' (normalCoreInf U))).index = (U i ⊓ U j).index := by
  rw [map_mk'_normalCoreInf_inf_eq,
    Subgroup.index_map_mk'_eq_index_of_le (le_inf (normalCoreInf_le U i) (normalCoreInf_le U j))]

/-- When `N` is normal and `N ≤ H`, the full preimage under `QuotientGroup.mk' N` of the quotient
coset `(g N)(H / N)` is `g • H`. -/
theorem preimage_mk'_smul_map_eq {G : Type*} [Group G] {N H : Subgroup G} [N.Normal]
    (hNH : N ≤ H) (g : G) :
    QuotientGroup.mk' N ⁻¹'
      (QuotientGroup.mk' N g • ((H.map (QuotientGroup.mk' N) : Subgroup (G ⧸ N)) : Set (G ⧸ N))) =
      g • (H : Set G) := by
  ext x
  simp only [Set.mem_preimage, mem_leftCoset_iff, SetLike.mem_coe, ← map_inv, ← map_mul,
    Subgroup.mem_map]
  refine ⟨fun ⟨y, hy, hyx⟩ ↦ ?_, fun hgx ↦ ⟨g⁻¹ * x, hgx, rfl⟩⟩
  have hker : y⁻¹ * (g⁻¹ * x) ∈ N := (QuotientGroup.eq_one_iff (y⁻¹ * (g⁻¹ * x))).mp <| by
    change QuotientGroup.mk' N (y⁻¹ * (g⁻¹ * x)) = 1
    rw [map_mul, map_inv, hyx, inv_mul_cancel]
  simpa only [mul_inv_cancel_left] using H.mul_mem hy (hNH hker)
/-- When `N ≤ H` and `N ≤ K`, left cosets of `H / N` and `K / N` in `G ⧸ N` are disjoint iff the
corresponding left cosets of `H` and `K` in `G` are disjoint. -/
theorem disjoint_smul_map_mk'_iff {G : Type*} [Group G] {N H K : Subgroup G} [N.Normal]
    (hNH : N ≤ H) (hNK : N ≤ K) (g h : G) :
    Disjoint
      (QuotientGroup.mk' N g • ((H.map (QuotientGroup.mk' N) : Subgroup (G ⧸ N)) : Set (G ⧸ N)))
      (QuotientGroup.mk' N h • ((K.map (QuotientGroup.mk' N) : Subgroup (G ⧸ N)) : Set (G ⧸ N))) ↔
      Disjoint (g • (H : Set G)) (h • (K : Set G)) := by
  rw [Set.disjoint_left, Set.disjoint_left]
  refine ⟨fun hdisj x hxH hxK ↦ ?_, fun hdisj q hqH hqK ↦ ?_⟩
  · exact hdisj (Set.mem_preimage.mp ((preimage_mk'_smul_map_eq hNH g).symm ▸ hxH))
      (Set.mem_preimage.mp ((preimage_mk'_smul_map_eq hNK h).symm ▸ hxK))
  · obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective N q
    exact hdisj (preimage_mk'_smul_map_eq hNH g ▸ Set.mem_preimage.mpr hqH)
      (preimage_mk'_smul_map_eq hNK h ▸ Set.mem_preimage.mpr hqK)
/-- Passing to `G ⧸ N` preserves and reflects `Set.PairwiseDisjoint` of left cosets on `s`. -/
theorem pairwiseDisjoint_smul_map_mk'_iff {G : Type*} [Group G] {N : Subgroup G} [N.Normal]
    {ι : Type*} {s : Set ι} {U : ι → Subgroup G} (hNU : ∀ i ∈ s, N ≤ U i) (g : ι → G) :
    s.PairwiseDisjoint (fun i ↦ QuotientGroup.mk' N (g i) •
      (((U i).map (QuotientGroup.mk' N) : Subgroup (G ⧸ N)) : Set (G ⧸ N))) ↔
      s.PairwiseDisjoint (fun i ↦ g i • (U i : Set G)) :=
  ⟨fun h i hi j hj hij ↦ (disjoint_smul_map_mk'_iff (hNU i hi) (hNU j hj) _ _).mp (h hi hj hij),
    fun h i hi j hj hij ↦ (disjoint_smul_map_mk'_iff (hNU i hi) (hNU j hj) _ _).mpr (h hi hj hij)⟩
/-- Passing to `G ⧸ normalCoreInf U` preserves and reflects pairwise disjointness of left cosets. -/
theorem pairwiseDisjoint_smul_map_mk'_normalCoreInf_iff {G : Type*} [Group G] {ι : Type*}
    (U : ι → Subgroup G) (g : ι → G) :
    Set.PairwiseDisjoint Set.univ (fun i ↦ QuotientGroup.mk' (normalCoreInf U) (g i) •
      (((U i).map (QuotientGroup.mk' (normalCoreInf U)) :
        Subgroup (G ⧸ normalCoreInf U)) : Set (G ⧸ normalCoreInf U))) ↔
      Set.PairwiseDisjoint Set.univ (fun i ↦ g i • (U i : Set G)) :=
  pairwiseDisjoint_smul_map_mk'_iff (fun i _ ↦ normalCoreInf_le U i) g

/-- Any $G$-harmonic tuple `a` realised by subgroups `U` with `N ≤ U i` (`[N.Normal]`) is also
`G ⧸ N`-harmonic. -/
theorem IsGHarmonic.quotient_of_le {G : Type*} [Group G] {ι : Type*} {a : ι → ℕ}
    {U : ι → Subgroup G} {g : ι → G} {N : Subgroup G} [N.Normal]
    (hpos : ∀ i, 0 < a i) (hidx : ∀ i, (U i).index = a i)
    (hdisj : Set.PairwiseDisjoint Set.univ (fun i ↦ g i • (U i : Set G)))
    (hNU : ∀ i, N ≤ U i) : IsGHarmonic (G ⧸ N) a :=
  ⟨hpos, fun i ↦ (U i).map (QuotientGroup.mk' N), fun i ↦ QuotientGroup.mk' N (g i),
    fun i ↦ (Subgroup.index_map_mk'_eq_index_of_le (hNU i)).trans (hidx i),
    (pairwiseDisjoint_smul_map_mk'_iff (fun i _ ↦ hNU i) g).mpr hdisj⟩
/-- **Normal-core quotient reduction**: if `a : ι → ℕ` is $G$-harmonic for finite `ι`, then there
exists a normal finite-index subgroup `N ≤ G` (`Finite (G ⧸ N)`) contained in a witnessing family
`U` such that `IsGHarmonic (G ⧸ N) a` holds with all subgroup and intersection indices preserved. -/
theorem IsGHarmonic.exists_normal_finiteIndex_quotient {G : Type*} [Group G] {ι : Type*} [Finite ι]
    {a : ι → ℕ} (h : IsGHarmonic G a) :
    ∃ (U : ι → Subgroup G) (g : ι → G) (N : Subgroup G) (_ : N.Normal) (_ : N.FiniteIndex)
      (_ : Finite (G ⧸ N)),
      (∀ i, N ≤ U i) ∧ (∀ i, (U i).index = a i) ∧
      Set.PairwiseDisjoint Set.univ (fun i ↦ g i • (U i : Set G)) ∧
      (∀ s : Finset ι, (⨅ i ∈ s, (U i).map (QuotientGroup.mk' N)).index = (⨅ i ∈ s, U i).index) ∧
      IsGHarmonic (G ⧸ N) a := by
  obtain ⟨U, g, hfin, hidx, hdisj⟩ := h.exists_finiteIndex_witness
  exact ⟨U, g, normalCoreInf U, inferInstance, normalCoreInf_finiteIndex U hfin,
    finite_quotient_normalCoreInf U hfin, normalCoreInf_le U, hidx, hdisj,
    fun s ↦ index_biInf_map_mk'_normalCoreInf s U,
    IsGHarmonic.quotient_of_le h.pos hidx hdisj (normalCoreInf_le U)⟩
/-- Every $G$-harmonic tuple over a finite index type is $H$-harmonic for a finite quotient group
`H = G ⧸ N` in the same universe. -/
theorem IsGHarmonic.exists_finite_group.{u} {G : Type u} [Group G] {ι : Type*} [Finite ι]
    {a : ι → ℕ} (h : IsGHarmonic G a) :
    ∃ (H : Type u) (_ : Group H) (_ : Finite H), IsGHarmonic H a := by
  obtain ⟨_, _, N, _, _, hfinQ, _, _, _, _, hGH⟩ := h.exists_normal_finiteIndex_quotient
  exact ⟨G ⧸ N, inferInstance, hfinQ, hGH⟩

end NormalCoreReduction

/-! ### 4. Intersection parameter $\alpha(U, V)$, coset disjointness, and product formulas -/
section AlphaAndProductFormula

/-- The subgroup intersection parameter `α(U, V) = [G : U ∩ V] / lcm([G : U], [G : V])`. -/
noncomputable def subgroupAlpha {G : Type*} [Group G] (U V : Subgroup G) : ℕ :=
  (U ⊓ V).index / Nat.lcm U.index V.index
/-- Definitional unfolding of `subgroupAlpha`. -/
theorem subgroupAlpha_def {G : Type*} [Group G] (U V : Subgroup G) :
    subgroupAlpha U V = (U ⊓ V).index / Nat.lcm U.index V.index := by rfl
/-- `subgroupAlpha` is symmetric in `U` and `V`. -/
theorem subgroupAlpha_comm {G : Type*} [Group G] (U V : Subgroup G) :
    subgroupAlpha U V = subgroupAlpha V U := by
  rw [subgroupAlpha_def, subgroupAlpha_def, inf_comm, Nat.lcm_comm]
/-- Unconditional factorization `Nat.lcm U.index V.index * subgroupAlpha U V = (U ⊓ V).index`. -/
theorem lcm_index_mul_subgroupAlpha {G : Type*} [Group G] (U V : Subgroup G) :
    Nat.lcm U.index V.index * subgroupAlpha U V = (U ⊓ V).index :=
  Nat.mul_div_cancel' (Subgroup.lcm_index_dvd_index_inf U V)
/-- Commuted factorization `subgroupAlpha U V * Nat.lcm U.index V.index = (U ⊓ V).index`. -/
theorem subgroupAlpha_mul_lcm_index {G : Type*} [Group G] (U V : Subgroup G) :
    subgroupAlpha U V * Nat.lcm U.index V.index = (U ⊓ V).index := by
  rw [mul_comm, lcm_index_mul_subgroupAlpha]
/-- `subgroupAlpha U V` divides `(U ⊓ V).index` unconditionally. -/
theorem subgroupAlpha_dvd_index_inf {G : Type*} [Group G] (U V : Subgroup G) :
    subgroupAlpha U V ∣ (U ⊓ V).index :=
  ⟨Nat.lcm U.index V.index, (subgroupAlpha_mul_lcm_index U V).symm⟩
/-- For finite-index subgroups `U` and `V`, `0 < subgroupAlpha U V`. -/
theorem subgroupAlpha_pos {G : Type*} [Group G] (U V : Subgroup G)
    [U.FiniteIndex] [V.FiniteIndex] : 0 < subgroupAlpha U V := by
  have hpos : 0 < (U ⊓ V).index := Subgroup.index_pos
  rw [← lcm_index_mul_subgroupAlpha U V] at hpos; exact Nat.pos_of_mul_pos_left hpos
/-- For a finite-index subgroup `U`, `subgroupAlpha U U = 1`. -/
@[simp] theorem subgroupAlpha_self {G : Type*} [Group G] (U : Subgroup G) [U.FiniteIndex] :
    subgroupAlpha U U = 1 := by
  rw [subgroupAlpha_def, inf_idem, Nat.lcm_self, Nat.div_self U.index_pos]
/-- For finite-index subgroups `U` and `V`, `subgroupAlpha U V = k` iff
`(U ⊓ V).index = Nat.lcm U.index V.index * k`. -/
theorem subgroupAlpha_eq_iff {G : Type*} [Group G] {U V : Subgroup G}
    [U.FiniteIndex] [V.FiniteIndex] {k : ℕ} :
    subgroupAlpha U V = k ↔ (U ⊓ V).index = Nat.lcm U.index V.index * k := by
  rw [← lcm_index_mul_subgroupAlpha U V,
    mul_right_inj' (Nat.lcm_pos U.index_pos V.index_pos).ne']
/-- Passing to `G ⧸ N` preserves `subgroupAlpha U V` whenever `N` is normal and `N ≤ U`, `N ≤ V`. -/
theorem subgroupAlpha_map_mk' {G : Type*} [Group G] {N U V : Subgroup G} [N.Normal]
    (hNU : N ≤ U) (hNV : N ≤ V) :
    subgroupAlpha (U.map (QuotientGroup.mk' N)) (V.map (QuotientGroup.mk' N)) =
      subgroupAlpha U V := by
  rw [subgroupAlpha_def, subgroupAlpha_def, map_mk'_inf_eq hNU,
    Subgroup.index_map_mk'_eq_index_of_le (le_inf hNU hNV),
    Subgroup.index_map_mk'_eq_index_of_le hNU, Subgroup.index_map_mk'_eq_index_of_le hNV]
/-- Passing to `G ⧸ normalCoreInf U` preserves `subgroupAlpha (U i) (U j)` for all `i, j`. -/
@[simp] theorem subgroupAlpha_map_mk'_normalCoreInf {G : Type*} [Group G] {ι : Type*}
    (U : ι → Subgroup G) (i j : ι) :
    subgroupAlpha ((U i).map (QuotientGroup.mk' (normalCoreInf U)))
      ((U j).map (QuotientGroup.mk' (normalCoreInf U))) = subgroupAlpha (U i) (U j) :=
  subgroupAlpha_map_mk' (normalCoreInf_le U i) (normalCoreInf_le U j)

/-- Left cosets `g • U` and `h • V` are disjoint iff `h⁻¹ * g ∉ (V : Set G) * U`. -/
theorem disjoint_leftCoset_iff_inv_mul_notMem_mul {G : Type*} [Group G] {g h : G}
    {U V : Subgroup G} :
    Disjoint (g • (U : Set G)) (h • (V : Set G)) ↔ h⁻¹ * g ∉ (V : Set G) * (U : Set G) := by
  rw [Set.disjoint_left]
  refine ⟨fun hdisj hmem ↦ ?_, fun hnot x hxg hxh ↦ hnot ?_⟩
  · rcases Set.mem_mul.mp hmem with ⟨v, hv, u, hu, hvu⟩
    refine hdisj (a := g * u⁻¹) ?_ ?_
    · rw [mem_leftCoset_iff, SetLike.mem_coe, inv_mul_cancel_left]; exact U.inv_mem hu
    · rw [mem_leftCoset_iff, SetLike.mem_coe]
      have : h⁻¹ * (g * u⁻¹) = v := by
        calc h⁻¹ * (g * u⁻¹) = (h⁻¹ * g) * u⁻¹ := by group
          _ = (v * u) * u⁻¹ := by rw [← hvu]
          _ = v := mul_inv_cancel_right v u
      exact this ▸ hv
  · rw [mem_leftCoset_iff, SetLike.mem_coe] at hxg hxh
    exact Set.mem_mul.mpr ⟨h⁻¹ * x, hxh, (g⁻¹ * x)⁻¹, U.inv_mem hxg, by group⟩
/-- Symmetric left-coset disjointness criterion: `Disjoint (g • U) (h • V)` iff
`g⁻¹ * h ∉ (U : Set G) * V`. -/
theorem disjoint_leftCoset_iff_inv_mul_notMem_mul' {G : Type*} [Group G] {g h : G}
    {U V : Subgroup G} :
    Disjoint (g • (U : Set G)) (h • (V : Set G)) ↔ g⁻¹ * h ∉ (U : Set G) * (V : Set G) := by
  rw [disjoint_comm, disjoint_leftCoset_iff_inv_mul_notMem_mul]
/-- Two left cosets `g • U` and `h • U` of `U` are disjoint iff `h⁻¹ * g ∉ U`. -/
theorem disjoint_leftCoset_self_iff {G : Type*} [Group G] {g h : G} {U : Subgroup G} :
    Disjoint (g • (U : Set G)) (h • (U : Set G)) ↔ h⁻¹ * g ∉ U := by
  rw [disjoint_leftCoset_iff_inv_mul_notMem_mul, coe_mul_coe, SetLike.mem_coe]

/-- Unconditional `Nat.card` product formula `|U V| * |U ∩ V| = |U| * |V|`. -/
theorem natCard_mul_subgroup_mul_natCard_inf {G : Type*} [Group G] (U V : Subgroup G) :
    Nat.card ((U : Set G) * (V : Set G) : Set G) * Nat.card ↥(U ⊓ V) =
      Nat.card U * Nat.card V := by
  let f : U × V → ((U : Set G) * (V : Set G) : Set G) := fun p ↦
    ⟨(p.1 : G) * p.2, Set.mul_mem_mul p.1.2 p.2.2⟩
  let e : (((U : Set G) * (V : Set G) : Set G) × ↥(U ⊓ V)) ≃ U × V :=
    (Equiv.sigmaEquivProd _ _).symm.trans <|
      (Equiv.sigmaCongrRight fun x ↦
        let hu := (Set.mem_mul.mp x.2).choose_spec
        let hv := hu.2.choose_spec
        (Subgroup.mulFiberEquiv hu.1 hv.1).trans
          (Equiv.subtypeEquivRight fun p ↦ by rw [Subtype.ext_iff, hv.2])).trans
        (Equiv.sigmaFiberEquiv f)
  simpa only [Nat.card_prod] using Nat.card_congr e

private lemma natCard_mul_eq_zero_of_left {G : Type*} [Group G] {U V : Subgroup G}
    (hU : Nat.card U = 0) : Nat.card ((U : Set G) * (V : Set G) : Set G) = 0 := by
  have : Infinite U := (Nat.card_eq_zero.mp hU).resolve_left (not_isEmpty_of_nonempty (α := U))
  have : Infinite ((U : Set G) * (V : Set G) : Set G) :=
    Infinite.of_injective (fun u : U ↦ ⟨(u : G), Set.mem_mul.mpr ⟨u, u.2, 1, V.one_mem, mul_one _⟩⟩)
      fun _ _ h ↦ by injection h with h; exact Subtype.ext h
  exact Nat.card_eq_zero_of_infinite
private lemma natCard_mul_eq_zero_of_right {G : Type*} [Group G] {U V : Subgroup G}
    (hV : Nat.card V = 0) : Nat.card ((U : Set G) * (V : Set G) : Set G) = 0 := by
  have : Infinite V := (Nat.card_eq_zero.mp hV).resolve_left (not_isEmpty_of_nonempty (α := V))
  have : Infinite ((U : Set G) * (V : Set G) : Set G) :=
    Infinite.of_injective (fun v : V ↦ ⟨(v : G), Set.mem_mul.mpr ⟨1, U.one_mem, v, v.2, one_mul _⟩⟩)
      fun _ _ h ↦ by injection h with h; exact Subtype.ext h
  exact Nat.card_eq_zero_of_infinite

/-- Unconditional index-form product formula `|U V| * ([G : U] * [G : V]) = |G| * [G : U ∩ V]`. -/
theorem natCard_mul_subgroup_mul_index_mul_index {G : Type*} [Group G] (U V : Subgroup G) :
    Nat.card ((U : Set G) * (V : Set G) : Set G) * (U.index * V.index) =
      Nat.card G * (U ⊓ V).index := by
  rcases eq_or_ne (Nat.card G) 0 with hG0 | hG0
  · rw [hG0, zero_mul]
    rcases mul_eq_zero.mp (hG0 ▸ U.card_mul_index) with hU0 | hUi0
    · simp [natCard_mul_eq_zero_of_left hU0]
    · rcases mul_eq_zero.mp (hG0 ▸ V.card_mul_index) with hV0 | hVi0
      · simp [natCard_mul_eq_zero_of_right hV0]
      · simp [hUi0, hVi0]
  · have : Finite G := Nat.finite_of_card_ne_zero hG0
    refine Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hG0) ?_
    calc Nat.card G * (Nat.card ((U : Set G) * (V : Set G) : Set G) * (U.index * V.index))
        = (Nat.card ↥(U ⊓ V) * (U ⊓ V).index) *
            (Nat.card ((U : Set G) * (V : Set G) : Set G) * (U.index * V.index)) := by
          rw [(U ⊓ V).card_mul_index]
      _ = (Nat.card ((U : Set G) * (V : Set G) : Set G) * Nat.card ↥(U ⊓ V)) *
            U.index * V.index * (U ⊓ V).index := by ring
      _ = (Nat.card U * U.index) * (Nat.card V * V.index) * (U ⊓ V).index := by
          rw [natCard_mul_subgroup_mul_natCard_inf]; ring
      _ = Nat.card G * (Nat.card G * (U ⊓ V).index) := by
          rw [U.card_mul_index, V.card_mul_index]; ring

/-- Unconditional `gcd`–`α` product formula `|U V| * gcd([G : U], [G : V]) = |G| * α(U, V)`. -/
theorem natCard_mul_subgroup_mul_gcd_index {G : Type*} [Group G] (U V : Subgroup G) :
    Nat.card ((U : Set G) * (V : Set G) : Set G) * Nat.gcd U.index V.index =
      Nat.card G * subgroupAlpha U V := by
  rcases eq_or_ne (Nat.card G) 0 with hG0 | hG0
  · rw [hG0, zero_mul]
    rcases eq_or_ne U.index 0 with hUi0 | hUi
    · rcases eq_or_ne V.index 0 with hVi0 | hVi
      · simp [hUi0, hVi0]
      · simp [natCard_mul_eq_zero_of_right ((mul_eq_zero.mp (hG0 ▸ V.card_mul_index)).resolve_right
          hVi)]
    · simp [natCard_mul_eq_zero_of_left ((mul_eq_zero.mp (hG0 ▸ U.card_mul_index)).resolve_right
        hUi)]
  · have : Finite G := Nat.finite_of_card_ne_zero hG0
    have hlcm : 0 < Nat.lcm U.index V.index := Nat.lcm_pos U.index_pos V.index_pos
    refine Nat.eq_of_mul_eq_mul_right hlcm ?_
    calc Nat.card ((U : Set G) * (V : Set G) : Set G) * Nat.gcd U.index V.index *
            Nat.lcm U.index V.index
        = Nat.card ((U : Set G) * (V : Set G) : Set G) * (U.index * V.index) := by
          rw [mul_assoc, Nat.gcd_mul_lcm]
      _ = Nat.card G * (U ⊓ V).index := natCard_mul_subgroup_mul_index_mul_index U V
      _ = Nat.card G * subgroupAlpha U V * Nat.lcm U.index V.index := by
          rw [← lcm_index_mul_subgroupAlpha]; ring
/-- Division form of the product-set cardinality formula in `[Finite G]`:
`|U V| = |G| * α(U, V) / gcd([G : U], [G : V])`. -/
theorem natCard_mul_subgroup_eq_div {G : Type*} [Group G] [Finite G] (U V : Subgroup G) :
    Nat.card ((U : Set G) * (V : Set G) : Set G) =
      Nat.card G * subgroupAlpha U V / Nat.gcd U.index V.index := by
  rw [← natCard_mul_subgroup_mul_gcd_index U V,
    Nat.mul_div_cancel _ (Nat.gcd_pos_of_pos_left _ U.index_pos)]
/-- Triple-subgroup product formula `|U₃ (U₄ ∩ U₅)| * ([G : U₃] * [G : U₄ ∩ U₅]) =
|G| * [G : U₃ ∩ (U₄ ∩ U₅)]`. -/
theorem natCard_mul_subgroup_inf_mul_index {G : Type*} [Group G] (U₃ U₄ U₅ : Subgroup G) :
    Nat.card ((U₃ : Set G) * ((U₄ ⊓ U₅ : Subgroup G) : Set G) : Set G) *
        (U₃.index * (U₄ ⊓ U₅).index) = Nat.card G * (U₃ ⊓ (U₄ ⊓ U₅)).index :=
  natCard_mul_subgroup_mul_index_mul_index U₃ (U₄ ⊓ U₅)

/-- For finite-index subgroups `U` and `V`, `subgroupAlpha U V ≤ Nat.gcd U.index V.index`. -/
theorem subgroupAlpha_le_gcd_index {G : Type*} [Group G] (U V : Subgroup G)
    [U.FiniteIndex] [V.FiniteIndex] : subgroupAlpha U V ≤ Nat.gcd U.index V.index := by
  refine Nat.le_of_mul_le_mul_right ?_ (Nat.lcm_pos U.index_pos V.index_pos)
  rw [subgroupAlpha_mul_lcm_index, Nat.gcd_mul_lcm]; exact Subgroup.index_inf_le
/-- For finite-index subgroups `U` and `V`, `subgroupAlpha U V = Nat.gcd U.index V.index` iff
`(U : Set G) * (V : Set G) = Set.univ`. -/
theorem subgroupAlpha_eq_gcd_index_iff_mul_eq_univ {G : Type*} [Group G] {U V : Subgroup G}
    [U.FiniteIndex] [V.FiniteIndex] :
    subgroupAlpha U V = Nat.gcd U.index V.index ↔ (U : Set G) * (V : Set G) = Set.univ := by
  rw [subgroupAlpha_eq_iff, mul_comm, Nat.gcd_mul_lcm,
    Subgroup.index_inf_eq_mul_iff_mul_coe_eq_univ]
/-- For finite-index subgroups `U` and `V`, `subgroupAlpha U V < Nat.gcd U.index V.index` iff
`(U : Set G) * (V : Set G) ≠ Set.univ`. -/
theorem subgroupAlpha_lt_gcd_index_iff_mul_ne_univ {G : Type*} [Group G] {U V : Subgroup G}
    [U.FiniteIndex] [V.FiniteIndex] :
    subgroupAlpha U V < Nat.gcd U.index V.index ↔ (U : Set G) * (V : Set G) ≠ Set.univ := by
  rw [lt_iff_le_and_ne, and_iff_right (subgroupAlpha_le_gcd_index U V), ne_eq,
    subgroupAlpha_eq_gcd_index_iff_mul_eq_univ]
/-- If finite-index subgroups `U` and `V` admit disjoint left cosets `g • U` and `h • V` (in
particular in any finite group `G`), then `subgroupAlpha U V < Nat.gcd U.index V.index`. -/
theorem subgroupAlpha_lt_gcd_of_disjoint_leftCoset {G : Type*} [Group G] {U V : Subgroup G}
    [U.FiniteIndex] [V.FiniteIndex] {g h : G}
    (hdisj : Disjoint (g • (U : Set G)) (h • (V : Set G))) :
    subgroupAlpha U V < Nat.gcd U.index V.index :=
  subgroupAlpha_lt_gcd_index_iff_mul_ne_univ.mpr fun huniv ↦
    disjoint_leftCoset_iff_inv_mul_notMem_mul'.mp hdisj (huniv ▸ Set.mem_univ _)

end AlphaAndProductFormula

/-! ### 5. Modular residue obstructions to $\mathbb{Z}$-harmonicity -/
section ResidueObstruction

private lemma not_three_mod_six_same_parity_avoid_mod_three {r₁ r₂ r₃ rx ry : ℤ}
    (h12 : r₁ % 6 ≠ r₂ % 6) (h13 : r₁ % 6 ≠ r₃ % 6) (h23 : r₂ % 6 ≠ r₃ % 6)
    (hx1 : r₁ % 2 ≠ rx % 2) (hx2 : r₂ % 2 ≠ rx % 2) (hx3 : r₃ % 2 ≠ rx % 2)
    (hy1 : r₁ % 3 ≠ ry % 3) (hy2 : r₂ % 3 ≠ ry % 3) (hy3 : r₃ % 3 ≠ ry % 3) : False := by
  have hdec : ∀ a₁ a₂ a₃ : Fin 6, ∀ bx : Fin 2, ∀ by' : Fin 3,
      a₁ ≠ a₂ → a₁ ≠ a₃ → a₂ ≠ a₃ → a₁.1 % 2 ≠ bx.1 → a₂.1 % 2 ≠ bx.1 → a₃.1 % 2 ≠ bx.1 →
      a₁.1 % 3 ≠ by'.1 → a₂.1 % 3 ≠ by'.1 → a₃.1 % 3 ≠ by'.1 → False := by decide
  let f6 (z : ℤ) : Fin 6 := ⟨(z % 6).toNat, by omega⟩
  let f2 (z : ℤ) : Fin 2 := ⟨(z % 2).toNat, by omega⟩
  let f3 (z : ℤ) : Fin 3 := ⟨(z % 3).toNat, by omega⟩
  have hf6 {x y : ℤ} (h : x % 6 ≠ y % 6) : f6 x ≠ f6 y := fun heq ↦ by
    have := congrArg Fin.val heq; dsimp only [f6] at this; omega
  have hf2 {x y : ℤ} (h : x % 2 ≠ y % 2) : (f6 x).1 % 2 ≠ (f2 y).1 := by
    have := Int.emod_emod_of_dvd x (by decide : (2 : ℤ) ∣ 6); dsimp only [f6, f2]; omega
  have hf3 {x y : ℤ} (h : x % 3 ≠ y % 3) : (f6 x).1 % 3 ≠ (f3 y).1 := by
    have := Int.emod_emod_of_dvd x (by decide : (3 : ℤ) ∣ 6); dsimp only [f6, f3]; omega
  exact hdec (f6 r₁) (f6 r₂) (f6 r₃) (f2 rx) (f3 ry)
    (hf6 h12) (hf6 h13) (hf6 h23) (hf2 hx1) (hf2 hx2) (hf2 hx3) (hf3 hy1) (hf3 hy2) (hf3 hy3)
private lemma not_four_mod_six_same_parity {r₁ r₂ r₃ r₄ rx : ℤ}
    (h12 : r₁ % 6 ≠ r₂ % 6) (h13 : r₁ % 6 ≠ r₃ % 6) (h14 : r₁ % 6 ≠ r₄ % 6)
    (h23 : r₂ % 6 ≠ r₃ % 6) (h24 : r₂ % 6 ≠ r₄ % 6) (h34 : r₃ % 6 ≠ r₄ % 6)
    (hx1 : r₁ % 2 ≠ rx % 2) (hx2 : r₂ % 2 ≠ rx % 2)
    (hx3 : r₃ % 2 ≠ rx % 2) (hx4 : r₄ % 2 ≠ rx % 2) : False := by omega

/-- **Residue obstruction (three `6`s, `gcd = 2`, `gcd = 3`)**: if `a : ι → ℕ` has three pairwise
distinct indices `i₁, i₂, i₃` with `a i_k = 6`, an index `ix` with `Nat.gcd 6 (a ix) = 2`, and an
index `iy` with `Nat.gcd 6 (a iy) = 3`, then `a` admits no $\mathbb{Z}$-harmonicity witness. -/
theorem not_isZHarmonicWitness_of_three_six_gcd_two_gcd_three {ι : Type*} {a : ι → ℕ} {r : ι → ℤ}
    {i₁ i₂ i₃ ix iy : ι} (h12 : i₁ ≠ i₂) (h13 : i₁ ≠ i₃) (h23 : i₂ ≠ i₃)
    (ha1 : a i₁ = 6) (ha2 : a i₂ = 6) (ha3 : a i₃ = 6)
    (hx : Nat.gcd 6 (a ix) = 2) (hy : Nat.gcd 6 (a iy) = 3) : ¬ IsZHarmonicWitness a r := by
  intro hr
  have hx_ne : ∀ i, a i = 6 → i ≠ ix := by
    rintro i hi rfl; rw [hi] at hx; exact absurd hx (by decide)
  have hy_ne : ∀ i, a i = 6 → i ≠ iy := by
    rintro i hi rfl; rw [hi] at hy; exact absurd hy (by decide)
  exact not_three_mod_six_same_parity_avoid_mod_three
    (hr.emod_ne_of_gcd_eq h12 (by rw [ha1, ha2]; decide))
    (hr.emod_ne_of_gcd_eq h13 (by rw [ha1, ha3]; decide))
    (hr.emod_ne_of_gcd_eq h23 (by rw [ha2, ha3]; decide))
    (hr.emod_ne_of_gcd_eq (hx_ne i₁ ha1) (by rw [ha1, hx]))
    (hr.emod_ne_of_gcd_eq (hx_ne i₂ ha2) (by rw [ha2, hx]))
    (hr.emod_ne_of_gcd_eq (hx_ne i₃ ha3) (by rw [ha3, hx]))
    (hr.emod_ne_of_gcd_eq (hy_ne i₁ ha1) (by rw [ha1, hy]))
    (hr.emod_ne_of_gcd_eq (hy_ne i₂ ha2) (by rw [ha2, hy]))
    (hr.emod_ne_of_gcd_eq (hy_ne i₃ ha3) (by rw [ha3, hy]))
/-- **Residue obstruction (three `6`s, `gcd = 2`, `gcd = 3`)**: no $\mathbb{Z}$-harmonicity. -/
theorem not_isZHarmonic_of_three_six_gcd_two_gcd_three {ι : Type*} {a : ι → ℕ}
    {i₁ i₂ i₃ ix iy : ι} (h12 : i₁ ≠ i₂) (h13 : i₁ ≠ i₃) (h23 : i₂ ≠ i₃)
    (ha1 : a i₁ = 6) (ha2 : a i₂ = 6) (ha3 : a i₃ = 6)
    (hx : Nat.gcd 6 (a ix) = 2) (hy : Nat.gcd 6 (a iy) = 3) : ¬ IsZHarmonic a :=
  fun ⟨_, _, hr⟩ ↦
    not_isZHarmonicWitness_of_three_six_gcd_two_gcd_three h12 h13 h23 ha1 ha2 ha3 hx hy hr
/-- `Finset`-cardinality version of `not_isZHarmonic_of_three_six_gcd_two_gcd_three`. -/
theorem not_isZHarmonic_of_card_filter_six_gcd_two_gcd_three {ι : Type*} [Fintype ι] {a : ι → ℕ}
    (hsix : 3 ≤ (Finset.univ.filter fun i ↦ a i = 6).card)
    (hx : ∃ ix, Nat.gcd 6 (a ix) = 2) (hy : ∃ iy, Nat.gcd 6 (a iy) = 3) : ¬ IsZHarmonic a := by
  classical
  set s := Finset.univ.filter fun i ↦ a i = 6
  obtain ⟨i₁, hi₁⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
  have h1 : 1 < (s.erase i₁).card := by rw [Finset.card_erase_of_mem hi₁]; omega
  obtain ⟨i₂, hi₂, i₃, hi₃, h23⟩ := Finset.one_lt_card.mp h1
  obtain ⟨h21, hi₂s⟩ := Finset.mem_erase.mp hi₂; obtain ⟨h31, hi₃s⟩ := Finset.mem_erase.mp hi₃
  obtain ⟨ix, hix⟩ := hx; obtain ⟨iy, hiy⟩ := hy
  exact not_isZHarmonic_of_three_six_gcd_two_gcd_three h21.symm h31.symm h23
    (Finset.mem_filter.mp hi₁).2 (Finset.mem_filter.mp hi₂s).2 (Finset.mem_filter.mp hi₃s).2
    hix hiy

/-- **Residue obstruction (four `6`s, `gcd = 2`)**: if `a : ι → ℕ` has four pairwise distinct
indices `i₁, i₂, i₃, i₄` with `a i_k = 6` and an index `ix` with `Nat.gcd 6 (a ix) = 2`, then `a`
admits no $\mathbb{Z}$-harmonicity witness. -/
theorem not_isZHarmonicWitness_of_four_six_gcd_two {ι : Type*} {a : ι → ℕ} {r : ι → ℤ}
    {i₁ i₂ i₃ i₄ ix : ι} (h12 : i₁ ≠ i₂) (h13 : i₁ ≠ i₃) (h14 : i₁ ≠ i₄)
    (h23 : i₂ ≠ i₃) (h24 : i₂ ≠ i₄) (h34 : i₃ ≠ i₄)
    (ha1 : a i₁ = 6) (ha2 : a i₂ = 6) (ha3 : a i₃ = 6) (ha4 : a i₄ = 6)
    (hx : Nat.gcd 6 (a ix) = 2) : ¬ IsZHarmonicWitness a r := by
  intro hr
  have hx_ne : ∀ i, a i = 6 → i ≠ ix := by
    rintro i hi rfl; rw [hi] at hx; exact absurd hx (by decide)
  exact not_four_mod_six_same_parity
    (hr.emod_ne_of_gcd_eq h12 (by rw [ha1, ha2]; decide))
    (hr.emod_ne_of_gcd_eq h13 (by rw [ha1, ha3]; decide))
    (hr.emod_ne_of_gcd_eq h14 (by rw [ha1, ha4]; decide))
    (hr.emod_ne_of_gcd_eq h23 (by rw [ha2, ha3]; decide))
    (hr.emod_ne_of_gcd_eq h24 (by rw [ha2, ha4]; decide))
    (hr.emod_ne_of_gcd_eq h34 (by rw [ha3, ha4]; decide))
    (hr.emod_ne_of_gcd_eq (hx_ne i₁ ha1) (by rw [ha1, hx]))
    (hr.emod_ne_of_gcd_eq (hx_ne i₂ ha2) (by rw [ha2, hx]))
    (hr.emod_ne_of_gcd_eq (hx_ne i₃ ha3) (by rw [ha3, hx]))
    (hr.emod_ne_of_gcd_eq (hx_ne i₄ ha4) (by rw [ha4, hx]))
/-- **Residue obstruction (four `6`s, `gcd = 2`)**: if `a : ι → ℕ` has four pairwise distinct
indices `i₁, i₂, i₃, i₄` with `a i_k = 6` and an index `ix` with `Nat.gcd 6 (a ix) = 2`, then `a`
is not $\mathbb{Z}$-harmonic. -/
theorem not_isZHarmonic_of_four_six_gcd_two {ι : Type*} {a : ι → ℕ}
    {i₁ i₂ i₃ i₄ ix : ι} (h12 : i₁ ≠ i₂) (h13 : i₁ ≠ i₃) (h14 : i₁ ≠ i₄)
    (h23 : i₂ ≠ i₃) (h24 : i₂ ≠ i₄) (h34 : i₃ ≠ i₄)
    (ha1 : a i₁ = 6) (ha2 : a i₂ = 6) (ha3 : a i₃ = 6) (ha4 : a i₄ = 6)
    (hx : Nat.gcd 6 (a ix) = 2) : ¬ IsZHarmonic a :=
  fun ⟨_, _, hr⟩ ↦
    not_isZHarmonicWitness_of_four_six_gcd_two h12 h13 h14 h23 h24 h34 ha1 ha2 ha3 ha4 hx hr
/-- `Finset`-cardinality version of `not_isZHarmonic_of_four_six_gcd_two`. -/
theorem not_isZHarmonic_of_card_filter_six_gcd_two {ι : Type*} [Fintype ι] {a : ι → ℕ}
    (hsix : 4 ≤ (Finset.univ.filter fun i ↦ a i = 6).card)
    (hx : ∃ ix, Nat.gcd 6 (a ix) = 2) : ¬ IsZHarmonic a := by
  classical
  set s := Finset.univ.filter fun i ↦ a i = 6
  obtain ⟨i₁, hi₁⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
  have h1 : 0 < (s.erase i₁).card := by rw [Finset.card_erase_of_mem hi₁]; omega
  obtain ⟨i₂, hi₂⟩ := Finset.card_pos.mp h1
  have h2 : 1 < ((s.erase i₁).erase i₂).card := by
    rw [Finset.card_erase_of_mem hi₂, Finset.card_erase_of_mem hi₁]; omega
  obtain ⟨i₃, hi₃, i₄, hi₄, h34⟩ := Finset.one_lt_card.mp h2
  obtain ⟨h21, hi₂s⟩ := Finset.mem_erase.mp hi₂
  obtain ⟨h32, hi₃'⟩ := Finset.mem_erase.mp hi₃; obtain ⟨h31, hi₃s⟩ := Finset.mem_erase.mp hi₃'
  obtain ⟨h42, hi₄'⟩ := Finset.mem_erase.mp hi₄; obtain ⟨h41, hi₄s⟩ := Finset.mem_erase.mp hi₄'
  obtain ⟨ix, hix⟩ := hx
  exact not_isZHarmonic_of_four_six_gcd_two h21.symm h31.symm h41.symm h32.symm h42.symm h34
    (Finset.mem_filter.mp hi₁).2 (Finset.mem_filter.mp hi₂s).2
    (Finset.mem_filter.mp hi₃s).2 (Finset.mem_filter.mp hi₄s).2 hix

/-- Generalized `(6, 6, 10, 12, 15)` obstruction: if two distinct entries equal `6`, a third entry
`iz` (distinct from `i₁, i₂`) is divisible by `6`, and entries `ix, iy` satisfy
`gcd(6, a ix) = gcd(a iz, a ix) = 2` and `gcd(6, a iy) = gcd(a iz, a iy) = 3`, then
`¬ IsZHarmonic a`. -/
theorem not_isZHarmonic_of_two_six_dvd_gcd_two_gcd_three {ι : Type*} {a : ι → ℕ}
    {i₁ i₂ iz ix iy : ι} (h12 : i₁ ≠ i₂) (h1z : i₁ ≠ iz) (h2z : i₂ ≠ iz)
    (ha1 : a i₁ = 6) (ha2 : a i₂ = 6) (haz : 6 ∣ a iz)
    (hx : Nat.gcd 6 (a ix) = 2) (hzx : Nat.gcd (a iz) (a ix) = 2)
    (hy : Nat.gcd 6 (a iy) = 3) (hzy : Nat.gcd (a iz) (a iy) = 3) : ¬ IsZHarmonic a := by
  rintro ⟨_, r, hr⟩
  have hgcd_z : Nat.gcd 6 (a iz) = 6 := Nat.gcd_eq_left haz
  have hx_ne : ∀ i, Nat.gcd 6 (a i) = 6 → i ≠ ix := by
    rintro i hi rfl; rw [hi] at hx; exact absurd hx (by decide)
  have hy_ne : ∀ i, Nat.gcd 6 (a i) = 6 → i ≠ iy := by
    rintro i hi rfl; rw [hi] at hy; exact absurd hy (by decide)
  exact not_three_mod_six_same_parity_avoid_mod_three
    (hr.emod_ne_of_gcd_eq h12 (by rw [ha1, ha2]; decide))
    (hr.emod_ne_of_gcd_eq h1z (by rw [ha1, hgcd_z]))
    (hr.emod_ne_of_gcd_eq h2z (by rw [ha2, hgcd_z]))
    (hr.emod_ne_of_gcd_eq (hx_ne i₁ (by rw [ha1]; decide)) (by rw [ha1, hx]))
    (hr.emod_ne_of_gcd_eq (hx_ne i₂ (by rw [ha2]; decide)) (by rw [ha2, hx]))
    (hr.emod_ne_of_gcd_eq (hx_ne iz hgcd_z) hzx)
    (hr.emod_ne_of_gcd_eq (hy_ne i₁ (by rw [ha1]; decide)) (by rw [ha1, hy]))
    (hr.emod_ne_of_gcd_eq (hy_ne i₂ (by rw [ha2]; decide)) (by rw [ha2, hy]))
    (hr.emod_ne_of_gcd_eq (hy_ne iz hgcd_z) hzy)
/-- The length-`5` tuple `(6, 6, 10, 12, 15)` is not $\mathbb{Z}$-harmonic. -/
theorem not_isZHarmonic_six_six_ten_twelve_fifteen : ¬ IsZHarmonic ![6, 6, 10, 12, 15] :=
  not_isZHarmonic_of_two_six_dvd_gcd_two_gcd_three (i₁ := 0) (i₂ := 1) (iz := 3) (ix := 2) (iy := 4)
    (by decide) (by decide) (by decide) rfl rfl (by decide) rfl rfl rfl rfl
/-- The length-`5` tuple `(6, 6, 6, 10, 15)` is not $\mathbb{Z}$-harmonic. -/
theorem not_isZHarmonic_six_six_six_ten_fifteen : ¬ IsZHarmonic ![6, 6, 6, 10, 15] :=
  not_isZHarmonic_of_three_six_gcd_two_gcd_three (i₁ := 0) (i₂ := 1) (i₃ := 2) (ix := 3) (iy := 4)
    (by decide) (by decide) (by decide) rfl rfl rfl rfl rfl
/-- Sharpness witness: every `4`-subtuple of `(6, 6, 6, 10, 15)` is $\mathbb{Z}$-harmonic. -/
theorem isZHarmonic_succAbove_six_six_six_ten_fifteen (k : Fin 5) :
    IsZHarmonic ((![6, 6, 6, 10, 15] : Fin 5 → ℕ) ∘ k.succAbove) := by
  refine ⟨fun i ↦ by fin_cases k <;> fin_cases i <;> decide, ?_⟩
  fin_cases k
  · exact ⟨![0, 2, 1, 4], fun i j hij ↦ by fin_cases i <;> fin_cases j <;> revert hij <;> decide⟩
  · exact ⟨![0, 2, 1, 4], fun i j hij ↦ by fin_cases i <;> fin_cases j <;> revert hij <;> decide⟩
  · exact ⟨![0, 2, 1, 4], fun i j hij ↦ by fin_cases i <;> fin_cases j <;> revert hij <;> decide⟩
  · exact ⟨![1, 2, 4, 0], fun i j hij ↦ by fin_cases i <;> fin_cases j <;> revert hij <;> decide⟩
  · exact ⟨![0, 2, 4, 1], fun i j hij ↦ by fin_cases i <;> fin_cases j <;> revert hij <;> decide⟩

end ResidueObstruction
end Papers.arxiv_2608_15873
