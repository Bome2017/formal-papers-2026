module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joaquim Reizi Higuchi,
   "A Countable Three-Generated Orthomodular Lattice with No $\sigma$-Complete
   Embedding", arXiv:2610.14859, https://arxiv.org/abs/2610.14859. Original paper
   copyright (c) 2026 Joaquim Reizi Higuchi, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in
   Lean 4; no endorsement by the original author is implied. See
   Papers/arxiv_2610_14859/README.md. -/

public import PaperLib.Order.Ortholattice.ReducedProduct
public import PaperLib.Order.Ortholattice.Subalgebra
public import Papers.arxiv_2610_14859.EuclideanTerms

/-!
# Reduced-Product Source Orthomodular Lattice and Alternative Quotients

This module constructs the reduced-product orthomodular lattice $M_F$, the countably infinite
three-generated subalgebra $L = L_{3F}$, and the Section 8 alternative quotients over nonprincipal
ultrafilters for Joaquim Reizi Higuchi, *A Countable Three-Generated Orthomodular Lattice with No
$\sigma$-Complete Embedding* (`arXiv:2610.14859`,
`oml_negative_preprint.tex`), derived under standard Lean axioms.

Parametrizing first over an arbitrary filter `F : Filter ℕ+` using
`Ortholattice.FilterProduct F FactorOML` and `Ortholattice.Subalgebra.closure` from
`PaperLib.Order.Ortholattice.{ReducedProduct,Subalgebra}`, we define the coordinate generator
sequences `seqP`, `seqQ`, `seqR`, the filter-quotient subOML `FilterSourceOML F`, the finite
terms `filterTermA F`, `filterTermT F`, `filterTermX F`, and the shift map `filterStepF F`.
Whenever `[F.NeBot]` and `F ≤ Filter.cofinite`, we prove `filterTermA F ≠ ⊥`, the Sasaki identity
`sasakiProj (filterTermA F) (sasakiProj (filterTermX F) (filterTermT F)) = filterTermA F`, the
all-words orthogonality bound over `srcGenSet F`, and countability plus infinitude. Specializing
to `Filter.cofinite` yields `SourceOML` together with the canonical surjective homomorphism
`cofiniteToUltraproduct` onto every nonprincipal ultraproduct subOML
`FilterSourceOML (U : Filter ℕ+)`.

## Main declarations

- `DirectProd`, `FactorQuotient`, `CofiniteQuotient`, `pnat_cofinite_neBot`,
  `cofinite_eventually_ge`, `factorQuotient_nontrivial`, `cofiniteQuotient_nontrivial`,
  `cofiniteQuotient_le_iff`, `cofiniteQuotient_le_iff_exists_ge`: direct product, reduced-product
  quotients, cofinite eventual bounds, nontriviality, and quotient order characterizations.
- `seqP`, `seqQ`, `seqR`, `filterP`, `filterQ`, `filterR`, `filterGenSet`, `filterSourceSubalg`,
  `FilterSourceOML`, `srcP`, `srcQ`, `srcR`, `srcGenSet`, `srcGenSet_closure_eq_top`,
  `srcGenSet_countable`: generator sequences, reduced-product subalgebra `FilterSourceOML F`,
  and three-element generation.
- `SourceSubalg`, `SourceOML`, `cofP`, `cofQ`, `cofR`, `sourceP`, `sourceQ`, `sourceR`,
  `sourceGenSet`, `sourceGenSet_closure_eq_top`, `sourceGenSet_countable`: cofinite specialization
  `L = SourceOML`.
- `filterTermA`, `filterTermT`, `filterTermX`, `filterTermA_ne_bot`,
  `sasakiProj_filterTermA_filterTermX_filterTermT`, `sourceA`, `sourceT`, `sourceX`,
  `sourceA_ne_bot`, `sasakiProj_sourceA_sourceX_sourceT`: finite terms $a, t, X$ in
  `FilterSourceOML F` and `SourceOML` with $\pi_a \pi_X(t) = a \ne \bot$.
- `sasakiWord_filterTermT_le_compl_filterTermA`,
  `sasakiOrbit_filterTermT_le_compl_filterTermA`, `sasakiWord_sourceT_le_compl_sourceA`,
  `sasakiOrbit_sourceT_le_compl_sourceA`: all-words and orbit orthogonality bounds $w(t) \le a'$.
- `filterStepF`, `coe_iterate_filterStepF`, `injective_iterate_filterStepF`,
  `infinite_filterSourceOML`, `countable_filterSourceOML`, `sourceStepF`, `sourceOML_countable`,
  `sourceOML_infinite`: countability and infinitude of `FilterSourceOML F` and `SourceOML`.
- `cofiniteToUltraproduct`, `cofiniteToUltraproduct_surjective`,
  `exists_nonprincipal_ultrafilter_pnat`, `ultraproduct_source_witness`: surjective homomorphism
  onto nonprincipal ultraproduct sources and persistence of source properties.

## Source correspondence

Corresponds to Section 5 and Section 8 of
`oml_negative_preprint.tex`:

- : `DirectProd`, `FactorQuotient`, `CofiniteQuotient`, `pnat_cofinite_neBot`,
  `factorQuotient_nontrivial`, `cofiniteQuotient_nontrivial`, `filterSourceSubalg`,
  `FilterSourceOML`, `SourceSubalg`, `SourceOML`.
- : `cofiniteQuotient_le_iff`, `cofiniteQuotient_le_iff_exists_ge`,
  `cofiniteQuotient_eq_iff`, `cofiniteQuotient_eq_iff_exists_ge`.
- : `seqP`, `seqQ`, `seqR`, `filterP`, `filterQ`, `filterR`,
  `filterGenSet`, `srcP`, `srcQ`, `srcR`, `srcGenSet`, `srcGenSet_closure_eq_top`, `cofP`,
  `cofQ`, `cofR`, `sourceP`, `sourceQ`, `sourceR`, `sourceGenSet`, `sourceGenSet_closure_eq_top`.
- : `filterTermA`, `filterTermT`, `filterTermX`, `sourceA`, `sourceT`,
  `sourceX`.
- : `coe_filterTermA`, `coe_filterTermT`, `coe_filterTermX`,
  `filterTermA_ne_bot`, `sasakiProj_filterTermA_filterTermX_filterTermT`, `sourceA_ne_bot`,
  `sasakiProj_sourceA_sourceX_sourceT`.
- : `filterStepF`, `coe_iterate_filterStepF`,
  `injective_iterate_filterStepF`, `infinite_filterSourceOML`, `countable_filterSourceOML`,
  `sourceStepF`, `sourceOML_countable`, `sourceOML_infinite`.
- : `cofinite_eventually_ge`, `sasakiWord_filterTermT_le_compl_filterTermA`,
  `sasakiOrbit_filterTermT_le_compl_filterTermA`, `sasakiWord_sourceT_le_compl_sourceA`,
  `sasakiOrbit_sourceT_le_compl_sourceA`.
- Section 8  ("Alternative quotients"): `cofiniteToUltraproduct`,
  `cofiniteToUltraproduct_surjective`, `exists_nonprincipal_ultrafilter_pnat`,
  `ultraproduct_source_witness`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_14859

open Ortholattice

section QuotientCarriers

/-- The direct product $\prod_{N \ge 1} M_N$ of Euclidean factor orthomodular lattices. -/
abbrev DirectProd : Type := ∀ N : ℕ+, FactorOML N

/-- The filter reduced product $M_F = (\prod_{N \ge 1} M_N) / F$ along `F : Filter ℕ+`. -/
abbrev FactorQuotient (F : Filter ℕ+) : Type := FilterProduct F FactorOML

/-- The cofinite reduced product $M_F = (\prod_{N \ge 1} M_N) / \mathrm{cofinite}$. -/
abbrev CofiniteQuotient : Type := FactorQuotient Filter.cofinite

/-- The cofinite filter on `ℕ+` is proper (`NeBot`), proved without adding a global `Infinite ℕ+`
instance. -/
theorem pnat_cofinite_neBot : (Filter.cofinite : Filter ℕ+).NeBot := by
  have : Infinite ℕ+ := Infinite.of_injective Nat.succPNat Nat.succPNat_injective
  exact Filter.cofinite_neBot

/-- For every threshold `k : ℕ`, cofinitely many indices `N : ℕ+` satisfy `k ≤ (N : ℕ)`. -/
theorem cofinite_eventually_ge (k : ℕ) :
    ∀ᶠ N : ℕ+ in Filter.cofinite, k ≤ (N : ℕ) := by
  rw [Filter.eventually_cofinite]
  exact ((Set.finite_lt_nat k).preimage PNat.coe_injective.injOn).subset fun _ ↦ Nat.lt_of_not_ge

/-- Every proper filter reduced product `FactorQuotient F` is nontrivial (`⊥ ≠ ⊤`). -/
theorem factorQuotient_nontrivial {F : Filter ℕ+} [F.NeBot] :
    Nontrivial (FactorQuotient F) :=
  FilterProduct.nontrivial_of_neBot (Filter.Eventually.of_forall instNontrivialFactorOML)

/-- The cofinite reduced product `CofiniteQuotient` is nontrivial (`⊥ ≠ ⊤`). -/
theorem cofiniteQuotient_nontrivial : Nontrivial CofiniteQuotient := by
  have := pnat_cofinite_neBot
  exact factorQuotient_nontrivial

/-- Quotient order criterion in `CofiniteQuotient`: `[A] ≤ [B]` iff `{N : ℕ+ | ¬ A N ≤ B N}`
is finite. -/
theorem cofiniteQuotient_le_iff {A B : DirectProd} :
    FilterProduct.mk Filter.cofinite FactorOML A ≤
        FilterProduct.mk Filter.cofinite FactorOML B ↔
      {N : ℕ+ | ¬ A N ≤ B N}.Finite :=
  FilterProduct.mk_le_mk_cofinite_iff

/-- Tail-index quotient order criterion in `CofiniteQuotient`: `[A] ≤ [B]` iff `A N ≤ B N` for
all sufficiently large `N ≥ N₀`. -/
theorem cofiniteQuotient_le_iff_exists_ge {A B : DirectProd} :
    FilterProduct.mk Filter.cofinite FactorOML A ≤
        FilterProduct.mk Filter.cofinite FactorOML B ↔
      ∃ N₀ : ℕ+, ∀ N : ℕ+, N₀ ≤ N → A N ≤ B N := by
  rw [cofiniteQuotient_le_iff]
  refine ⟨fun hfin ↦ ?_, fun ⟨N₀, hN₀⟩ ↦ ?_⟩
  · refine ⟨⟨hfin.toFinset.sup (fun N : ℕ+ ↦ (N : ℕ)) + 1, Nat.succ_pos _⟩, fun N hN ↦ ?_⟩
    by_contra hnot
    have hle := Finset.le_sup (f := fun M : ℕ+ ↦ (M : ℕ)) (hfin.mem_toFinset.mpr hnot)
    have hge : hfin.toFinset.sup (fun M : ℕ+ ↦ (M : ℕ)) + 1 ≤ (N : ℕ) := Subtype.coe_le_coe.mpr hN
    omega
  · refine ((Set.finite_lt_nat N₀).preimage PNat.coe_injective.injOn).subset fun N hnot ↦ ?_
    by_contra hlt
    exact hnot (hN₀ N (Subtype.coe_le_coe.mp (Nat.le_of_not_lt hlt)))

/-- Quotient equality criterion in `CofiniteQuotient`: `[A] = [B]` iff `{N : ℕ+ | A N ≠ B N}`
is finite. -/
theorem cofiniteQuotient_eq_iff {A B : DirectProd} :
    FilterProduct.mk Filter.cofinite FactorOML A =
        FilterProduct.mk Filter.cofinite FactorOML B ↔
      {N : ℕ+ | A N ≠ B N}.Finite :=
  FilterProduct.mk_eq_mk_cofinite_iff

/-- Tail-index quotient equality criterion in `CofiniteQuotient`: `[A] = [B]` iff `A N = B N`
for all sufficiently large `N ≥ N₀`. -/
theorem cofiniteQuotient_eq_iff_exists_ge {A B : DirectProd} :
    FilterProduct.mk Filter.cofinite FactorOML A =
        FilterProduct.mk Filter.cofinite FactorOML B ↔
      ∃ N₀ : ℕ+, ∀ N : ℕ+, N₀ ≤ N → A N = B N := by
  refine ⟨fun heq ↦ ?_, fun ⟨N₀, hN₀⟩ ↦ ?_⟩
  · obtain ⟨N₁, h1⟩ := cofiniteQuotient_le_iff_exists_ge.mp (le_of_eq heq)
    obtain ⟨N₂, h2⟩ := cofiniteQuotient_le_iff_exists_ge.mp (le_of_eq heq.symm)
    exact ⟨max N₁ N₂, fun N hN ↦ le_antisymm
      (h1 N (le_trans (le_max_left N₁ N₂) hN)) (h2 N (le_trans (le_max_right N₁ N₂) hN))⟩
  · exact le_antisymm
      (cofiniteQuotient_le_iff_exists_ge.mpr ⟨N₀, fun N hN ↦ le_of_eq (hN₀ N hN)⟩)
      (cofiniteQuotient_le_iff_exists_ge.mpr ⟨N₀, fun N hN ↦ le_of_eq (hN₀ N hN).symm⟩)

end QuotientCarriers

section GeneratorSubalgebra

/-- First generator sequence `N ↦ genP N` in `DirectProd`. -/
noncomputable def seqP : DirectProd := genP
/-- Definitional equality unfolding `seqP`. -/
theorem seqP_def : seqP = genP := by rfl
/-- Coordinate evaluation of `seqP`. -/
@[simp, grind =] theorem seqP_apply (N : ℕ+) : seqP N = genP N := by rfl

/-- Second generator sequence `N ↦ genQ N` in `DirectProd`. -/
noncomputable def seqQ : DirectProd := genQ
/-- Definitional equality unfolding `seqQ`. -/
theorem seqQ_def : seqQ = genQ := by rfl
/-- Coordinate evaluation of `seqQ`. -/
@[simp, grind =] theorem seqQ_apply (N : ℕ+) : seqQ N = genQ N := by rfl

/-- Third generator sequence `N ↦ genR N` in `DirectProd`. -/
noncomputable def seqR : DirectProd := genR
/-- Definitional equality unfolding `seqR`. -/
theorem seqR_def : seqR = genR := by rfl
/-- Coordinate evaluation of `seqR`. -/
@[simp, grind =] theorem seqR_apply (N : ℕ+) : seqR N = genR N := by rfl

/-- First generator class in `FactorQuotient F`. -/
noncomputable def filterP (F : Filter ℕ+) : FactorQuotient F := FilterProduct.mk F FactorOML seqP
/-- Definitional equality unfolding `filterP`. -/
theorem filterP_def (F : Filter ℕ+) : filterP F = FilterProduct.mk F FactorOML seqP := by rfl

/-- Second generator class in `FactorQuotient F`. -/
noncomputable def filterQ (F : Filter ℕ+) : FactorQuotient F := FilterProduct.mk F FactorOML seqQ
/-- Definitional equality unfolding `filterQ`. -/
theorem filterQ_def (F : Filter ℕ+) : filterQ F = FilterProduct.mk F FactorOML seqQ := by rfl

/-- Third generator class in `FactorQuotient F`. -/
noncomputable def filterR (F : Filter ℕ+) : FactorQuotient F := FilterProduct.mk F FactorOML seqR
/-- Definitional equality unfolding `filterR`. -/
theorem filterR_def (F : Filter ℕ+) : filterR F = FilterProduct.mk F FactorOML seqR := by rfl

/-- Three-element generating set `{filterP F, filterQ F, filterR F}` in `FactorQuotient F`. -/
noncomputable def filterGenSet (F : Filter ℕ+) : Set (FactorQuotient F) :=
  {filterP F, filterQ F, filterR F}
/-- Definitional equality unfolding `filterGenSet`. -/
theorem filterGenSet_def (F : Filter ℕ+) :
    filterGenSet F = {filterP F, filterQ F, filterR F} := by rfl

/-- The generating set `filterGenSet F` is countable. -/
theorem filterGenSet_countable (F : Filter ℕ+) : (filterGenSet F).Countable := by
  rw [filterGenSet_def]; exact ((Set.countable_singleton _).insert _).insert _

/-- The three-generated ortholattice subalgebra of `FactorQuotient F` generated by
`{filterP F, filterQ F, filterR F}`. -/
noncomputable def filterSourceSubalg (F : Filter ℕ+) : Subalgebra (FactorQuotient F) :=
  Subalgebra.closure (filterGenSet F)
/-- Definitional equality unfolding `filterSourceSubalg`. -/
theorem filterSourceSubalg_def (F : Filter ℕ+) :
    filterSourceSubalg F = Subalgebra.closure (filterGenSet F) := by rfl

/-- The bundled orthomodular lattice carrier of `filterSourceSubalg F`. -/
abbrev FilterSourceOML (F : Filter ℕ+) : Type := filterSourceSubalg F

/-- Coercion of a Sasaki projection in `FilterSourceOML F` to `FactorQuotient F`. -/
@[simp, norm_cast]
theorem coe_sasakiProj {F : Filter ℕ+} (a x : FilterSourceOML F) :
    ((sasakiProj a x : FilterSourceOML F) : FactorQuotient F) =
      sasakiProj (a : FactorQuotient F) (x : FactorQuotient F) := by
  simpa only [Subalgebra.subtype_apply] using map_sasakiProj (filterSourceSubalg F).subtype a x

/-- Coercion of an iterated Sasaki word in `FilterSourceOML F` to `FactorQuotient F`. -/
theorem coe_sasakiWord {F : Filter ℕ+} (w : List (FilterSourceOML F)) (x : FilterSourceOML F) :
    ((sasakiWord w x : FilterSourceOML F) : FactorQuotient F) =
      sasakiWord (w.map ((↑) : FilterSourceOML F → FactorQuotient F))
        (x : FactorQuotient F) := by
  have h := map_sasakiWord (filterSourceSubalg F).subtype w x
  rwa [Subalgebra.subtype_apply, Subalgebra.subtype_apply, Subalgebra.coe_subtype] at h

/-- `filterP F` belongs to `filterSourceSubalg F`. -/
theorem filterP_mem_filterSourceSubalg (F : Filter ℕ+) : filterP F ∈ filterSourceSubalg F := by
  rw [filterSourceSubalg_def]; exact Subalgebra.mem_closure_of_mem (by simp [filterGenSet_def])

/-- `filterQ F` belongs to `filterSourceSubalg F`. -/
theorem filterQ_mem_filterSourceSubalg (F : Filter ℕ+) : filterQ F ∈ filterSourceSubalg F := by
  rw [filterSourceSubalg_def]; exact Subalgebra.mem_closure_of_mem (by simp [filterGenSet_def])

/-- `filterR F` belongs to `filterSourceSubalg F`. -/
theorem filterR_mem_filterSourceSubalg (F : Filter ℕ+) : filterR F ∈ filterSourceSubalg F := by
  rw [filterSourceSubalg_def]; exact Subalgebra.mem_closure_of_mem (by simp [filterGenSet_def])

/-- First generator inside `FilterSourceOML F`. -/
noncomputable def srcP (F : Filter ℕ+) : FilterSourceOML F :=
  ⟨filterP F, filterP_mem_filterSourceSubalg F⟩
/-- Definitional equality unfolding `srcP`. -/
theorem srcP_def (F : Filter ℕ+) :
    srcP F = ⟨filterP F, filterP_mem_filterSourceSubalg F⟩ := by rfl
/-- Coercion of `srcP F` into `FactorQuotient F`. -/
@[simp, norm_cast]
theorem coe_srcP (F : Filter ℕ+) : (srcP F : FactorQuotient F) = filterP F := by rfl

/-- Second generator inside `FilterSourceOML F`. -/
noncomputable def srcQ (F : Filter ℕ+) : FilterSourceOML F :=
  ⟨filterQ F, filterQ_mem_filterSourceSubalg F⟩
/-- Definitional equality unfolding `srcQ`. -/
theorem srcQ_def (F : Filter ℕ+) :
    srcQ F = ⟨filterQ F, filterQ_mem_filterSourceSubalg F⟩ := by rfl
/-- Coercion of `srcQ F` into `FactorQuotient F`. -/
@[simp, norm_cast]
theorem coe_srcQ (F : Filter ℕ+) : (srcQ F : FactorQuotient F) = filterQ F := by rfl

/-- Third generator inside `FilterSourceOML F`. -/
noncomputable def srcR (F : Filter ℕ+) : FilterSourceOML F :=
  ⟨filterR F, filterR_mem_filterSourceSubalg F⟩
/-- Definitional equality unfolding `srcR`. -/
theorem srcR_def (F : Filter ℕ+) :
    srcR F = ⟨filterR F, filterR_mem_filterSourceSubalg F⟩ := by rfl
/-- Coercion of `srcR F` into `FactorQuotient F`. -/
@[simp, norm_cast]
theorem coe_srcR (F : Filter ℕ+) : (srcR F : FactorQuotient F) = filterR F := by rfl

/-- The three-element generating set `{srcP F, srcQ F, srcR F}` inside `FilterSourceOML F`. -/
noncomputable def srcGenSet (F : Filter ℕ+) : Set (FilterSourceOML F) := {srcP F, srcQ F, srcR F}
/-- Definitional equality unfolding `srcGenSet`. -/
theorem srcGenSet_def (F : Filter ℕ+) : srcGenSet F = {srcP F, srcQ F, srcR F} := by rfl

private lemma image_subtype_srcGenSet (F : Filter ℕ+) :
    (filterSourceSubalg F).subtype '' srcGenSet F = filterGenSet F := by
  ext y
  rw [Subalgebra.coe_subtype, srcGenSet_def, filterGenSet_def]
  simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, rfl | rfl | rfl, rfl⟩
    · exact Or.inl (coe_srcP F)
    · exact Or.inr (Or.inl (coe_srcQ F))
    · exact Or.inr (Or.inr (coe_srcR F))
  · rintro (rfl | rfl | rfl)
    · exact ⟨srcP F, Or.inl rfl, coe_srcP F⟩
    · exact ⟨srcQ F, Or.inr (Or.inl rfl), coe_srcQ F⟩
    · exact ⟨srcR F, Or.inr (Or.inr rfl), coe_srcR F⟩

/-- The three elements `srcP F`, `srcQ F`, `srcR F` generate the entire `FilterSourceOML F`. -/
theorem srcGenSet_closure_eq_top (F : Filter ℕ+) :
    Subalgebra.closure (srcGenSet F) = ⊤ := by
  rw [Subalgebra.eq_top_iff]
  intro x
  let z : FactorQuotient F := x.1
  have hz : z ∈ (filterSourceSubalg F : Set (FactorQuotient F)) := x.2
  rw [filterSourceSubalg_def, ← image_subtype_srcGenSet F, ← Hom.image_closure] at hz
  rcases hz with ⟨y, hy, hyz⟩
  have heq : y = x := Subtype.coe_injective (by simpa only [Subalgebra.subtype_apply] using hyz)
  exact heq ▸ hy

/-- The generating set `srcGenSet F` is countable. -/
theorem srcGenSet_countable (F : Filter ℕ+) : (srcGenSet F).Countable := by
  rw [srcGenSet_def]; exact ((Set.countable_singleton _).insert _).insert _

/-- The cofinite source subalgebra $L = L_{3F}$ inside `CofiniteQuotient`. -/
noncomputable abbrev SourceSubalg : Subalgebra CofiniteQuotient :=
  filterSourceSubalg Filter.cofinite

/-- The cofinite three-generated orthomodular lattice $L = L_{3F}$. -/
abbrev SourceOML : Type := FilterSourceOML Filter.cofinite

/-- First generator class $p$ in `CofiniteQuotient`. -/
noncomputable def cofP : CofiniteQuotient := filterP Filter.cofinite
/-- Definitional equality unfolding `cofP`. -/
theorem cofP_def : cofP = filterP Filter.cofinite := by rfl

/-- Second generator class $q$ in `CofiniteQuotient`. -/
noncomputable def cofQ : CofiniteQuotient := filterQ Filter.cofinite
/-- Definitional equality unfolding `cofQ`. -/
theorem cofQ_def : cofQ = filterQ Filter.cofinite := by rfl

/-- Third generator class $r$ in `CofiniteQuotient`. -/
noncomputable def cofR : CofiniteQuotient := filterR Filter.cofinite
/-- Definitional equality unfolding `cofR`. -/
theorem cofR_def : cofR = filterR Filter.cofinite := by rfl

/-- First generator $p$ inside `SourceOML`. -/
noncomputable def sourceP : SourceOML := srcP Filter.cofinite
/-- Definitional equality unfolding `sourceP`. -/
theorem sourceP_def : sourceP = srcP Filter.cofinite := by rfl
/-- Coercion of `sourceP` into `CofiniteQuotient`. -/
@[simp, norm_cast] theorem coe_sourceP : (sourceP : CofiniteQuotient) = cofP := by rfl

/-- Second generator $q$ inside `SourceOML`. -/
noncomputable def sourceQ : SourceOML := srcQ Filter.cofinite
/-- Definitional equality unfolding `sourceQ`. -/
theorem sourceQ_def : sourceQ = srcQ Filter.cofinite := by rfl
/-- Coercion of `sourceQ` into `CofiniteQuotient`. -/
@[simp, norm_cast] theorem coe_sourceQ : (sourceQ : CofiniteQuotient) = cofQ := by rfl

/-- Third generator $r$ inside `SourceOML`. -/
noncomputable def sourceR : SourceOML := srcR Filter.cofinite
/-- Definitional equality unfolding `sourceR`. -/
theorem sourceR_def : sourceR = srcR Filter.cofinite := by rfl
/-- Coercion of `sourceR` into `CofiniteQuotient`. -/
@[simp, norm_cast] theorem coe_sourceR : (sourceR : CofiniteQuotient) = cofR := by rfl

/-- The three-element generating set `{sourceP, sourceQ, sourceR}` inside `SourceOML`. -/
noncomputable def sourceGenSet : Set SourceOML := srcGenSet Filter.cofinite
/-- Definitional equality unfolding `sourceGenSet`. -/
theorem sourceGenSet_def : sourceGenSet = srcGenSet Filter.cofinite := by rfl
/-- The generating set `sourceGenSet` equals `{sourceP, sourceQ, sourceR}`. -/
theorem sourceGenSet_eq_triple : sourceGenSet = {sourceP, sourceQ, sourceR} := by rfl

/-- The three elements `sourceP`, `sourceQ`, `sourceR` generate `SourceOML`. -/
theorem sourceGenSet_closure_eq_top : Subalgebra.closure sourceGenSet = ⊤ := by
  rw [sourceGenSet_def]; exact srcGenSet_closure_eq_top Filter.cofinite

/-- The generating set `sourceGenSet` is countable. -/
theorem sourceGenSet_countable : sourceGenSet.Countable := by
  rw [sourceGenSet_def]; exact srcGenSet_countable Filter.cofinite

end GeneratorSubalgebra

section CoordinateIdentities

/-- The endpoint term $a = \pi_p \pi_r (p' \wedge q')$ in `FilterSourceOML F`. -/
noncomputable def filterTermA (F : Filter ℕ+) : FilterSourceOML F :=
  sasakiProj (srcP F) (sasakiProj (srcR F) ((srcP F)ᶜ ⊓ (srcQ F)ᶜ))
/-- Definitional equality unfolding `filterTermA`. -/
theorem filterTermA_def (F : Filter ℕ+) :
    filterTermA F = sasakiProj (srcP F) (sasakiProj (srcR F) ((srcP F)ᶜ ⊓ (srcQ F)ᶜ)) := by rfl

/-- The terminal term $t = p \wedge q$ in `FilterSourceOML F`. -/
noncomputable def filterTermT (F : Filter ℕ+) : FilterSourceOML F := srcP F ⊓ srcQ F
/-- Definitional equality unfolding `filterTermT`. -/
theorem filterTermT_def (F : Filter ℕ+) : filterTermT F = srcP F ⊓ srcQ F := by rfl

/-- The global term $X = \pi_p (((q \wedge t') \vee r)')$ in `FilterSourceOML F`. -/
noncomputable def filterTermX (F : Filter ℕ+) : FilterSourceOML F :=
  sasakiProj (srcP F) (((srcQ F ⊓ (filterTermT F)ᶜ) ⊔ srcR F)ᶜ)
/-- Definitional equality unfolding `filterTermX`. -/
theorem filterTermX_def (F : Filter ℕ+) :
    filterTermX F = sasakiProj (srcP F) (((srcQ F ⊓ (filterTermT F)ᶜ) ⊔ srcR F)ᶜ) := by rfl

/-- Coercion of `filterTermA F` to `FactorQuotient F` equals `[termA]`. -/
@[simp]
theorem coe_filterTermA (F : Filter ℕ+) :
    (filterTermA F : FactorQuotient F) = FilterProduct.mk F FactorOML termA := by
  rw [filterTermA_def, coe_sasakiProj, coe_sasakiProj, Subalgebra.val_inf,
    Subalgebra.val_compl, Subalgebra.val_compl, coe_srcP, coe_srcQ, coe_srcR,
    filterP_def, filterQ_def, filterR_def, ← HomClass.map_compl, ← HomClass.map_compl,
    ← map_inf, ← map_sasakiProj, ← map_sasakiProj]
  congr 1; funext N; simp [termA_def]

/-- Coercion of `filterTermT F` to `FactorQuotient F` equals `[termT]`. -/
@[simp]
theorem coe_filterTermT (F : Filter ℕ+) :
    (filterTermT F : FactorQuotient F) = FilterProduct.mk F FactorOML termT := by
  rw [filterTermT_def, Subalgebra.val_inf, coe_srcP, coe_srcQ,
    filterP_def, filterQ_def, ← map_inf]
  congr 1; funext N; simp [termT_def]

/-- Coercion of `filterTermX F` to `FactorQuotient F` equals `[termX]`. -/
@[simp]
theorem coe_filterTermX (F : Filter ℕ+) :
    (filterTermX F : FactorQuotient F) = FilterProduct.mk F FactorOML termX := by
  rw [filterTermX_def, coe_sasakiProj, Subalgebra.val_compl, Subalgebra.val_sup,
    Subalgebra.val_inf, Subalgebra.val_compl, coe_srcP, coe_srcQ, coe_srcR, coe_filterTermT,
    filterP_def, filterQ_def, filterR_def, ← HomClass.map_compl, ← map_inf, ← map_sup,
    ← HomClass.map_compl, ← map_sasakiProj]
  congr 1; funext N; simp [termX_def]

/-- Whenever `F` is proper (`NeBot`), `filterTermA F` is nonzero in `FilterSourceOML F`. -/
theorem filterTermA_ne_bot {F : Filter ℕ+} [F.NeBot] : filterTermA F ≠ ⊥ := fun hbot ↦ by
  have hq : (filterTermA F : FactorQuotient F) = ⊥ := by rw [hbot, Subalgebra.val_bot]
  rw [coe_filterTermA] at hq
  exact FilterProduct.mk_ne_bot_of_frequently
    (Filter.Eventually.of_forall termA_ne_bot).frequently hq

/-- Sasaki projection identity $\pi_a \pi_X(t) = a$ inside `FilterSourceOML F`. -/
theorem sasakiProj_filterTermA_filterTermX_filterTermT (F : Filter ℕ+) :
    sasakiProj (filterTermA F) (sasakiProj (filterTermX F) (filterTermT F)) =
      filterTermA F := by
  apply Subtype.coe_injective
  dsimp only
  rw [coe_sasakiProj, coe_sasakiProj, coe_filterTermA, coe_filterTermX, coe_filterTermT,
    FilterProduct.mk_sasakiProj, FilterProduct.mk_sasakiProj]
  congr 1; funext N; exact sasakiProj_termA_termX_termT N

/-- Endpoint element $a$ in `SourceOML`. -/
noncomputable def sourceA : SourceOML := filterTermA Filter.cofinite
/-- Definitional equality unfolding `sourceA`. -/
theorem sourceA_def : sourceA = filterTermA Filter.cofinite := by rfl
/-- Coercion of `sourceA` to `CofiniteQuotient` equals `[termA]`. -/
@[simp] theorem coe_sourceA :
    (sourceA : CofiniteQuotient) = FilterProduct.mk Filter.cofinite FactorOML termA := by
  rw [sourceA_def, coe_filterTermA]

/-- Terminal element $t$ in `SourceOML`. -/
noncomputable def sourceT : SourceOML := filterTermT Filter.cofinite
/-- Definitional equality unfolding `sourceT`. -/
theorem sourceT_def : sourceT = filterTermT Filter.cofinite := by rfl
/-- Coercion of `sourceT` to `CofiniteQuotient` equals `[termT]`. -/
@[simp] theorem coe_sourceT :
    (sourceT : CofiniteQuotient) = FilterProduct.mk Filter.cofinite FactorOML termT := by
  rw [sourceT_def, coe_filterTermT]

/-- Global line element $X$ in `SourceOML`. -/
noncomputable def sourceX : SourceOML := filterTermX Filter.cofinite
/-- Definitional equality unfolding `sourceX`. -/
theorem sourceX_def : sourceX = filterTermX Filter.cofinite := by rfl
/-- Coercion of `sourceX` to `CofiniteQuotient` equals `[termX]`. -/
@[simp] theorem coe_sourceX :
    (sourceX : CofiniteQuotient) = FilterProduct.mk Filter.cofinite FactorOML termX := by
  rw [sourceX_def, coe_filterTermX]

/-- The endpoint element `sourceA` is nonzero in `SourceOML`. -/
theorem sourceA_ne_bot : sourceA ≠ ⊥ := by
  have := pnat_cofinite_neBot; rw [sourceA_def]; exact filterTermA_ne_bot

/-- Sasaki projection identity $\pi_a \pi_X(t) = a$ inside `SourceOML`. -/
theorem sasakiProj_sourceA_sourceX_sourceT :
    sasakiProj sourceA (sasakiProj sourceX sourceT) = sourceA := by
  rw [sourceA_def, sourceX_def, sourceT_def]
  exact sasakiProj_filterTermA_filterTermX_filterTermT Filter.cofinite

end CoordinateIdentities

section AllWordsOrthogonality

private lemma exists_lift_word_srcGenSet {F : Filter ℕ+} (w : List (FilterSourceOML F))
    (hw : ∀ s ∈ w, s ∈ srcGenSet F) :
    ∃ w₀ : List DirectProd, w₀.length = w.length ∧
      (∀ g ∈ w₀, g = seqP ∨ g = seqQ ∨ g = seqR) ∧
      w₀.map (FilterProduct.mk F FactorOML) =
        w.map ((↑) : FilterSourceOML F → FactorQuotient F) := by
  induction w with
  | nil => exact ⟨[], rfl, fun _ h ↦ absurd h List.not_mem_nil, rfl⟩
  | cons s w ih =>
    obtain ⟨w₀, hlen, hmem, hmap⟩ := ih fun t ht ↦ hw t (List.mem_cons_of_mem s ht)
    have hs := hw s List.mem_cons_self
    rw [srcGenSet_def] at hs
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs
    rcases hs with rfl | rfl | rfl
    · refine ⟨seqP :: w₀, by simp [hlen], ?_, by simp [hmap, filterP_def]⟩
      intro g hg
      rcases List.mem_cons.mp hg with rfl | hgw; exacts [Or.inl rfl, hmem g hgw]
    · refine ⟨seqQ :: w₀, by simp [hlen], ?_, by simp [hmap, filterQ_def]⟩
      intro g hg
      rcases List.mem_cons.mp hg with rfl | hgw; exacts [Or.inr (Or.inl rfl), hmem g hgw]
    · refine ⟨seqR :: w₀, by simp [hlen], ?_, by simp [hmap, filterR_def]⟩
      intro g hg
      rcases List.mem_cons.mp hg with rfl | hgw; exacts [Or.inr (Or.inr rfl), hmem g hgw]

/-- Every finite Sasaki word over `srcGenSet F` sends `filterTermT F` beneath `(filterTermA F)ᶜ`
whenever `F ≤ Filter.cofinite`. -/
theorem sasakiWord_filterTermT_le_compl_filterTermA {F : Filter ℕ+} (hF : F ≤ Filter.cofinite)
    (w : List (FilterSourceOML F)) (hw : ∀ s ∈ w, s ∈ srcGenSet F) :
    sasakiWord w (filterTermT F) ≤ (filterTermA F)ᶜ := by
  obtain ⟨w₀, _, hg, hmap⟩ := exists_lift_word_srcGenSet w hw
  rw [← Subtype.coe_le_coe, coe_sasakiWord, Subalgebra.val_compl, coe_filterTermT,
    coe_filterTermA, ← hmap, FilterProduct.mk_sasakiWord, FilterProduct.mk_le_compl_mk_iff]
  filter_upwards [hF (cofinite_eventually_ge (w₀.length + 2))] with N hN
  refine sasakiWord_termT_le_compl_termA N (w₀.map (· N)) (fun s hs ↦ ?_) (by simpa using hN)
  rcases List.mem_map.mp hs with ⟨g, hgw, rfl⟩
  rcases hg g hgw with rfl | rfl | rfl <;> simp

/-- Every element in the Sasaki orbit of `filterTermT F` over `srcGenSet F` is orthogonal to
`filterTermA F` whenever `F ≤ Filter.cofinite`. -/
theorem sasakiOrbit_filterTermT_le_compl_filterTermA {F : Filter ℕ+} (hF : F ≤ Filter.cofinite)
    {o : FilterSourceOML F} (ho : o ∈ sasakiOrbit (srcGenSet F) (filterTermT F)) :
    o ≤ (filterTermA F)ᶜ := by
  obtain ⟨w, hw, rfl⟩ := mem_sasakiOrbit_iff.mp ho
  exact sasakiWord_filterTermT_le_compl_filterTermA hF w hw

/-- Every finite Sasaki word over `sourceGenSet` sends `sourceT` beneath `sourceAᶜ` in
`SourceOML`. -/
theorem sasakiWord_sourceT_le_compl_sourceA (w : List SourceOML)
    (hw : ∀ s ∈ w, s ∈ sourceGenSet) :
    sasakiWord w sourceT ≤ sourceAᶜ := by
  rw [sourceT_def, sourceA_def]
  exact sasakiWord_filterTermT_le_compl_filterTermA le_rfl w fun s hs ↦
    sourceGenSet_def ▸ hw s hs

/-- Every element in `sasakiOrbit sourceGenSet sourceT` is orthogonal to `sourceA` in
`SourceOML`. -/
theorem sasakiOrbit_sourceT_le_compl_sourceA {o : SourceOML}
    (ho : o ∈ sasakiOrbit sourceGenSet sourceT) :
    o ≤ sourceAᶜ := by
  rw [sourceA_def]
  exact sasakiOrbit_filterTermT_le_compl_filterTermA le_rfl (by
    rwa [← sourceGenSet_def, ← sourceT_def])

end AllWordsOrthogonality

section InfinitudeAndCountability

/-- The infinitude shift operator $F(x) = \pi_p \pi_r \pi_{p'} \pi_q(x)$ on
`FilterSourceOML F`. -/
noncomputable def filterStepF (F : Filter ℕ+) (x : FilterSourceOML F) : FilterSourceOML F :=
  sasakiProj (srcP F) (sasakiProj (srcR F) (sasakiProj (srcP F)ᶜ (sasakiProj (srcQ F) x)))
/-- Definitional equality unfolding `filterStepF`. -/
theorem filterStepF_def (F : Filter ℕ+) (x : FilterSourceOML F) :
    filterStepF F x =
      sasakiProj (srcP F)
        (sasakiProj (srcR F) (sasakiProj (srcP F)ᶜ (sasakiProj (srcQ F) x))) := by rfl

/-- Coercion of `filterStepF F x` to `FactorQuotient F`. -/
@[simp, norm_cast]
theorem coe_filterStepF (F : Filter ℕ+) (x : FilterSourceOML F) :
    (filterStepF F x : FactorQuotient F) =
      sasakiProj (filterP F)
        (sasakiProj (filterR F)
          (sasakiProj (filterP F)ᶜ (sasakiProj (filterQ F) (x : FactorQuotient F)))) := by
  rw [filterStepF_def, coe_sasakiProj, coe_sasakiProj, coe_sasakiProj, coe_sasakiProj,
    Subalgebra.val_compl, coe_srcP, coe_srcQ, coe_srcR]

/-- Coercion of iterates of `filterStepF F` applied to `filterTermA F`. -/
theorem coe_iterate_filterStepF (F : Filter ℕ+) (n : ℕ) :
    ((filterStepF F)^[n] (filterTermA F) : FactorQuotient F) =
      FilterProduct.mk F FactorOML (fun N ↦ (stepF N)^[n] (termA N)) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', coe_filterStepF, ih, filterP_def, filterQ_def, filterR_def,
      ← HomClass.map_compl, FilterProduct.mk_sasakiProj, FilterProduct.mk_sasakiProj,
      FilterProduct.mk_sasakiProj, FilterProduct.mk_sasakiProj]
    congr 1; funext N; rw [Function.iterate_succ_apply', stepF_def]; rfl

/-- Iterating `filterStepF F` on `filterTermA F` is injective whenever `F ≤ Filter.cofinite` and
`[F.NeBot]`. -/
theorem injective_iterate_filterStepF {F : Filter ℕ+} (hF : F ≤ Filter.cofinite) [F.NeBot] :
    Function.Injective (fun n : ℕ ↦ (filterStepF F)^[n] (filterTermA F)) := by
  intro m n hmn_eq
  by_contra hmn
  have hcoe := congrArg Subtype.val hmn_eq
  rw [coe_iterate_filterStepF, coe_iterate_filterStepF, FilterProduct.mk_eq_mk_iff] at hcoe
  obtain ⟨N, hN_eq, hN_ge⟩ := (hcoe.and (hF (cofinite_eventually_ge (max m n + 1)))).exists
  exact stepF_iterate_termA_ne N hmn hN_ge hN_eq

/-- `FilterSourceOML F` is infinite whenever `F ≤ Filter.cofinite` and `[F.NeBot]`. -/
theorem infinite_filterSourceOML {F : Filter ℕ+} (hF : F ≤ Filter.cofinite) [F.NeBot] :
    Infinite (FilterSourceOML F) :=
  Infinite.of_injective _ (injective_iterate_filterStepF hF)

/-- `FilterSourceOML F` is countable for every filter `F : Filter ℕ+`. -/
theorem countable_filterSourceOML (F : Filter ℕ+) : Countable (FilterSourceOML F) :=
  Subalgebra.countable_closure_subtype (filterGenSet_countable F)

/-- The infinitude shift operator $F$ inside `SourceOML`. -/
noncomputable def sourceStepF (x : SourceOML) : SourceOML := filterStepF Filter.cofinite x
/-- Definitional equality unfolding `sourceStepF`. -/
theorem sourceStepF_def (x : SourceOML) : sourceStepF x = filterStepF Filter.cofinite x := by rfl

/-- Coercion of `sourceStepF x` to `CofiniteQuotient`. -/
@[simp, norm_cast]
theorem coe_sourceStepF (x : SourceOML) :
    (sourceStepF x : CofiniteQuotient) =
      sasakiProj cofP
        (sasakiProj cofR (sasakiProj cofPᶜ (sasakiProj cofQ (x : CofiniteQuotient)))) := by
  rw [sourceStepF_def, coe_filterStepF, cofP_def, cofQ_def, cofR_def]

/-- The cofinite source orthomodular lattice `SourceOML` is countable. -/
theorem sourceOML_countable : Countable SourceOML := countable_filterSourceOML Filter.cofinite

/-- The cofinite source orthomodular lattice `SourceOML` is infinite. -/
theorem sourceOML_infinite : Infinite SourceOML := by
  have := pnat_cofinite_neBot; exact infinite_filterSourceOML le_rfl

end InfinitudeAndCountability

section AlternativeQuotients

private lemma ultrafilterMap_filterGenSet (U : Ultrafilter ℕ+)
    (hU : (U : Filter ℕ+) ≤ Filter.cofinite) :
    FilterProduct.ultrafilterMap hU FactorOML '' filterGenSet Filter.cofinite =
      filterGenSet (U : Filter ℕ+) := by
  ext z
  simp only [Set.mem_image, filterGenSet_def, filterP_def, filterQ_def, filterR_def,
    Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, rfl | rfl | rfl, rfl⟩
    exacts [Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)]
  · rintro (rfl | rfl | rfl)
    · exact ⟨filterP Filter.cofinite, Or.inl rfl, rfl⟩
    · exact ⟨filterQ Filter.cofinite, Or.inr (Or.inl rfl), rfl⟩
    · exact ⟨filterR Filter.cofinite, Or.inr (Or.inr rfl), rfl⟩

private lemma ultrafilterMap_mem_filterSourceSubalg (U : Ultrafilter ℕ+)
    (hU : (U : Filter ℕ+) ≤ Filter.cofinite) (x : SourceOML) :
    FilterProduct.ultrafilterMap hU FactorOML x ∈ filterSourceSubalg (U : Filter ℕ+) := by
  let z : CofiniteQuotient := x.1
  have hz : z ∈ (filterSourceSubalg Filter.cofinite : Set CofiniteQuotient) := x.2
  rw [filterSourceSubalg_def] at hz
  have him : FilterProduct.ultrafilterMap hU FactorOML z ∈
      FilterProduct.ultrafilterMap hU FactorOML ''
        (Subalgebra.closure (filterGenSet Filter.cofinite) : Set CofiniteQuotient) :=
    Set.mem_image_of_mem _ hz
  rw [Hom.image_closure, ultrafilterMap_filterGenSet U hU, ← filterSourceSubalg_def] at him
  exact him

/-- Canonical ortholattice homomorphism from the cofinite source `SourceOML` onto the
nonprincipal ultraproduct source `FilterSourceOML (U : Filter ℕ+)` for any `(U : Filter ℕ+) ≤
Filter.cofinite`. -/
noncomputable def cofiniteToUltraproduct (U : Ultrafilter ℕ+)
    (hU : (U : Filter ℕ+) ≤ Filter.cofinite) :
    Hom SourceOML (FilterSourceOML (U : Filter ℕ+)) where
  toFun x := ⟨FilterProduct.ultrafilterMap hU FactorOML x,
    ultrafilterMap_mem_filterSourceSubalg U hU x⟩
  map_sup' _ _ := Subtype.ext (map_sup (FilterProduct.ultrafilterMap hU FactorOML) _ _)
  map_inf' _ _ := Subtype.ext (map_inf (FilterProduct.ultrafilterMap hU FactorOML) _ _)
  map_top' := Subtype.ext (map_top (FilterProduct.ultrafilterMap hU FactorOML))
  map_bot' := Subtype.ext (map_bot (FilterProduct.ultrafilterMap hU FactorOML))
  map_compl' _ := Subtype.ext (HomClass.map_compl (FilterProduct.ultrafilterMap hU FactorOML) _)

/-- Definitional equality unfolding `cofiniteToUltraproduct`. -/
theorem cofiniteToUltraproduct_def (U : Ultrafilter ℕ+)
    (hU : (U : Filter ℕ+) ≤ Filter.cofinite) (x : SourceOML) :
    (cofiniteToUltraproduct U hU x : FactorQuotient (U : Filter ℕ+)) =
      FilterProduct.ultrafilterMap hU FactorOML x := by rfl

/-- Coercion of `cofiniteToUltraproduct U hU x` into `FactorQuotient (U : Filter ℕ+)`. -/
@[simp]
theorem coe_cofiniteToUltraproduct (U : Ultrafilter ℕ+)
    (hU : (U : Filter ℕ+) ≤ Filter.cofinite) (x : SourceOML) :
    (cofiniteToUltraproduct U hU x : FactorQuotient (U : Filter ℕ+)) =
      FilterProduct.ultrafilterMap hU FactorOML x := by rfl

/-- `cofiniteToUltraproduct U hU` maps `sourceP` to `srcP (U : Filter ℕ+)`. -/
@[simp]
theorem cofiniteToUltraproduct_sourceP (U : Ultrafilter ℕ+)
    (hU : (U : Filter ℕ+) ≤ Filter.cofinite) :
    cofiniteToUltraproduct U hU sourceP = srcP (U : Filter ℕ+) := by
  apply Subtype.ext
  rw [coe_cofiniteToUltraproduct, coe_sourceP, cofP_def, filterP_def, coe_srcP, filterP_def,
    FilterProduct.ultrafilterMap_apply_mk]

/-- `cofiniteToUltraproduct U hU` maps `sourceQ` to `srcQ (U : Filter ℕ+)`. -/
@[simp]
theorem cofiniteToUltraproduct_sourceQ (U : Ultrafilter ℕ+)
    (hU : (U : Filter ℕ+) ≤ Filter.cofinite) :
    cofiniteToUltraproduct U hU sourceQ = srcQ (U : Filter ℕ+) := by
  apply Subtype.ext
  rw [coe_cofiniteToUltraproduct, coe_sourceQ, cofQ_def, filterQ_def, coe_srcQ, filterQ_def,
    FilterProduct.ultrafilterMap_apply_mk]

/-- `cofiniteToUltraproduct U hU` maps `sourceR` to `srcR (U : Filter ℕ+)`. -/
@[simp]
theorem cofiniteToUltraproduct_sourceR (U : Ultrafilter ℕ+)
    (hU : (U : Filter ℕ+) ≤ Filter.cofinite) :
    cofiniteToUltraproduct U hU sourceR = srcR (U : Filter ℕ+) := by
  apply Subtype.ext
  rw [coe_cofiniteToUltraproduct, coe_sourceR, cofR_def, filterR_def, coe_srcR, filterR_def,
    FilterProduct.ultrafilterMap_apply_mk]

/-- `cofiniteToUltraproduct U hU` maps `sourceA` to `filterTermA (U : Filter ℕ+)`. -/
@[simp]
theorem cofiniteToUltraproduct_sourceA (U : Ultrafilter ℕ+)
    (hU : (U : Filter ℕ+) ≤ Filter.cofinite) :
    cofiniteToUltraproduct U hU sourceA = filterTermA (U : Filter ℕ+) := by
  apply Subtype.ext
  simp only [coe_cofiniteToUltraproduct, coe_sourceA, FilterProduct.ultrafilterMap_apply_mk,
    coe_filterTermA]

/-- `cofiniteToUltraproduct U hU` maps `sourceT` to `filterTermT (U : Filter ℕ+)`. -/
@[simp]
theorem cofiniteToUltraproduct_sourceT (U : Ultrafilter ℕ+)
    (hU : (U : Filter ℕ+) ≤ Filter.cofinite) :
    cofiniteToUltraproduct U hU sourceT = filterTermT (U : Filter ℕ+) := by
  apply Subtype.ext
  simp only [coe_cofiniteToUltraproduct, coe_sourceT, FilterProduct.ultrafilterMap_apply_mk,
    coe_filterTermT]

/-- `cofiniteToUltraproduct U hU` maps `sourceX` to `filterTermX (U : Filter ℕ+)`. -/
@[simp]
theorem cofiniteToUltraproduct_sourceX (U : Ultrafilter ℕ+)
    (hU : (U : Filter ℕ+) ≤ Filter.cofinite) :
    cofiniteToUltraproduct U hU sourceX = filterTermX (U : Filter ℕ+) := by
  apply Subtype.ext
  simp only [coe_cofiniteToUltraproduct, coe_sourceX, FilterProduct.ultrafilterMap_apply_mk,
    coe_filterTermX]

/-- Every nonprincipal ultrafilter specialization `cofiniteToUltraproduct U hU` is surjective. -/
theorem cofiniteToUltraproduct_surjective (U : Ultrafilter ℕ+)
    (hU : (U : Filter ℕ+) ≤ Filter.cofinite) :
    Function.Surjective (cofiniteToUltraproduct U hU) := by
  intro y
  let z : FactorQuotient (U : Filter ℕ+) := y.1
  have hz : z ∈ (filterSourceSubalg (U : Filter ℕ+) : Set (FactorQuotient (U : Filter ℕ+))) :=
    y.2
  rw [filterSourceSubalg_def, ← ultrafilterMap_filterGenSet U hU, ← Hom.image_closure,
    ← filterSourceSubalg_def] at hz
  rcases hz with ⟨a, ha, haz⟩
  exact ⟨⟨a, ha⟩, Subtype.ext haz⟩

/-- Nonprincipal ultrafilters on `ℕ+` exist below `Filter.cofinite`. -/
theorem exists_nonprincipal_ultrafilter_pnat :
    ∃ U : Ultrafilter ℕ+, (U : Filter ℕ+) ≤ Filter.cofinite := by
  have := pnat_cofinite_neBot
  exact Ultrafilter.exists_le Filter.cofinite

/-- Persistence of the source properties onto every nonprincipal ultraproduct subOML
`FilterSourceOML (U : Filter ℕ+)` with `(U : Filter ℕ+) ≤ Filter.cofinite`. -/
theorem ultraproduct_source_witness (U : Ultrafilter ℕ+)
    (hU : (U : Filter ℕ+) ≤ Filter.cofinite) :
    Function.Surjective (cofiniteToUltraproduct U hU) ∧
      Countable (FilterSourceOML (U : Filter ℕ+)) ∧
      Infinite (FilterSourceOML (U : Filter ℕ+)) ∧
      filterTermA (U : Filter ℕ+) ≠ ⊥ ∧
      sasakiProj (filterTermA (U : Filter ℕ+))
        (sasakiProj (filterTermX (U : Filter ℕ+)) (filterTermT (U : Filter ℕ+))) =
        filterTermA (U : Filter ℕ+) ∧
      ∀ o ∈ sasakiOrbit (srcGenSet (U : Filter ℕ+)) (filterTermT (U : Filter ℕ+)),
        o ≤ (filterTermA (U : Filter ℕ+))ᶜ :=
  ⟨cofiniteToUltraproduct_surjective U hU,
   countable_filterSourceOML (U : Filter ℕ+),
   infinite_filterSourceOML hU,
   filterTermA_ne_bot,
   sasakiProj_filterTermA_filterTermX_filterTermT (U : Filter ℕ+),
   fun _ ho ↦ sasakiOrbit_filterTermT_le_compl_filterTermA hU ho⟩

end AlternativeQuotients

end Papers.arxiv_2610_14859
