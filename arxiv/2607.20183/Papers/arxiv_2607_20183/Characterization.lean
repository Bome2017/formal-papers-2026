module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raul Fervari, Santiago Figueira, Gabriel
   Goren-Roig, and Leonardo Torres, "Basic Model Theory for Path Predicate Modal Logic",
   arXiv:2607.20183 (v1), https://arxiv.org/abs/2607.20183 (published in EPTCS 449, 2026,
   pp. 89-105, doi:10.4204/EPTCS.449.6). Original paper copyright (c) 2026 Raul Fervari, Santiago
   Figueira, Gabriel Goren-Roig, and Leonardo Torres, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no endorsement by
   the original authors is implied. See README.md.
-/

public import PaperLib.ModelTheory.Saturation.CountablyIncomplete
public import PaperLib.ModelTheory.Saturation.UltrapowerEquivalence
public import Papers.arxiv_2607_20183.UltrafilterExtension

import PaperLib.ModelTheory.Saturation.Basic
import PaperLib.ModelTheory.Saturation.ElementaryExtension
import PaperLib.ModelTheory.Saturation.GoodUltrafilter

/-!
# Van Benthem Characterization Theorem for $\mathsf{PPML}$

This module formalizes Section 4 of Fervari, Figueira, Goren-Roig, and Torres
(`arXiv:2607.20183v1`), establishing the van Benthem-style expressive completeness theorem for Path
Predicate Modal Logic ($\mathsf{PPML}$): a first-order formula $\varphi(x_1, \dots, x_{n+1})$ over
$\mathcal{L}_\sigma$ is invariant under $\mathsf{PPML}$-bisimulations if and only if it is logically
equivalent to the standard translation $\mathrm{ST}_{x_1\dots x_{n+1}}(\psi)$ of a
$\mathsf{PPML}$-formula $\psi$ with $\mathrm{debt}(\psi) \le n$. Diagonal ultrapower truth
invariance (`PPML.Formula.satisfies_valUltrapower_iff`) is proved unconditionally for all formulas
$\psi$ and valuations $s \in A^+$, generalizing the $\mathrm{debt}(\psi) \le |s| - 1$ condition in
Corollary 22.

## Main declarations

- `PPML.isPPMLSaturated_of_isOmegaSaturated`, `PPML.bisimilar_of_equiv_of_isOmegaSaturated`,
  `PPML.equiv_iff_bisimilar_of_isOmegaSaturated`: every $\omega$-saturated $\sigma$-structure is
  $\mathsf{PPML}$-saturated, and the class of $\omega$-saturated $\sigma$-structures has the
  Hennessy–Milner property.
- `PPML.los_ultraproduct`, `PPML.valUltrapower`, `PPML.Formula.satisfies_valUltrapower_iff`,
  `PPML.equiv_valUltrapower_iff`, `PPML.isOmegaSaturated_ultrapower_of_countable`,
  `PPML.isPPMLSaturated_ultrapower_of_countable`: Łoś's theorem for $\sigma$-structures, diagonal
  valuations $(f_s)_U$ in ultrapowers, invariance of $\mathsf{PPML}$-satisfaction and equivalence,
  and $\omega$-saturation of countably incomplete ultrapowers over countable signatures.
- `PPML.equiv_of_ultrapower_bisimilar`, `PPML.equiv_iff_exists_ultrapower_bisimilar`,
  `PPML.equiv_iff_exists_nat_ultrapower_bisimilar`: the Detour theorem characterizing
  $\mathsf{PPML}$-equivalence via bisimilarity in ultrapowers unconditionally over arbitrary
  signatures (via Keisler–Kunen good ultrafilters) as well as over $\mathbb{N}$ for countable
  signatures.
- `PPML.uncountableUnarySignature`, `PPML.uncountableUnaryStructure`,
  `PPML.not_isPPMLSaturated_ultrapower_nat_uncountable`,
  `PPML.not_isOmegaSaturated_ultrapower_nat_uncountable`,
  `PPML.exists_isCountablyIncomplete_nat_not_isOmegaSaturated_ultrapower`: uncountable-signature
  counterexample showing that for every ultrafilter $U$ on $\mathbb{N}$ (including countably
  incomplete ones), the $\mathbb{N}$-indexed ultrapower of
  $\mathrm{Finset}(\mathbb{N} \to \mathrm{Bool})$ fails both $\mathsf{PPML}$-saturation and
  $\omega$-saturation.
- `PPML.IsBisimInvariant`, `PPML.isBisimInvariant_iff_bisimilar_tuple`,
  `PPML.ppmlConsequences`, `PPML.isBisimInvariant_standardTranslation`,
  `PPML.isBisimInvariant_iff_exists_standardTranslation`,
  `PPML.realize_iff_standardTranslation_univ`,
  `PPML.isBisimInvariant_iff_exists_standardTranslation_univ`,
  `PPML.IsBisimInvariant.realize_iff_of_bisimilar`,
  `PPML.IsBisimInvariant.realize_valToTuple_iff_of_bisimilar`: bisimulation invariance of
  first-order formulas, $\mathsf{PPML}$-consequences $\mathrm{PCon}(\varphi)$, the van Benthem
  characterization theorem, and universe-polymorphic transfer corollaries.
- `PPML.exampleFormula_standardTranslation_isBisimInvariant`,
  `PPML.not_isBisimInvariant_selfLoop`, `PPML.not_exists_standardTranslation_selfLoop`: concrete
  positive and negative bisimulation-invariance witnesses over `PPML.exampleSignature`.

## Source correspondence

- Source paper: `arXiv:2607.20183v1` (`characterization.tex`, Section 4).
- Definition 19 (`characterization.tex:15-19`):
  `FirstOrder.Language.IsOmegaSaturated` (`σ.toLanguage.IsOmegaSaturated A`).
- Theorem 20 (`characterization.tex:24-43`):
  `PPML.isPPMLSaturated_of_isOmegaSaturated`, `PPML.bisimilar_of_equiv_of_isOmegaSaturated`,
  `PPML.equiv_iff_bisimilar_of_isOmegaSaturated`.
- Theorem 21 (`characterization.tex:104-113`):
  `FirstOrder.Language.Ultraproduct.realize_formula_cast`, `PPML.los_ultraproduct`.
- Corollary 22 (`characterization.tex:117-152`):
  `PPML.valUltrapower`, `PPML.edge_const_ultrapower_iff`,
  `PPML.Formula.satisfies_valUltrapower_iff`, `PPML.equiv_valUltrapower_iff`.
- Countably incomplete filters (`characterization.tex:156`) and Proposition 23
  (`characterization.tex:161-163`):
  `Filter.IsCountablyIncomplete`,
  `Ultrafilter.isOmegaSaturated_ultrapower_of_isCountablyIncomplete`,
  `PPML.isOmegaSaturated_ultrapower_of_countable`, `PPML.isPPMLSaturated_ultrapower_of_countable`.
- Theorem 24 (`characterization.tex:167-181`):
  `PPML.equiv_of_ultrapower_bisimilar`, `PPML.equiv_iff_exists_ultrapower_bisimilar`,
  `PPML.equiv_iff_exists_nat_ultrapower_bisimilar`.
- Definition 25 (`characterization.tex:186-197`):
  `PPML.IsBisimInvariant`, `PPML.isBisimInvariant_def`, `PPML.isBisimInvariant_iff`,
  `PPML.isBisimInvariant_iff_bisimilar_tuple`.
- Theorem 26 (`characterization.tex:201-250`):
  `PPML.ppmlConsequences`, `PPML.ppmlConsequences_def`, `PPML.mem_ppmlConsequences_iff`,
  `PPML.isBisimInvariant_standardTranslation`,
  `PPML.isBisimInvariant_iff_exists_standardTranslation`,
  `PPML.realize_iff_standardTranslation_univ`,
  `PPML.isBisimInvariant_iff_exists_standardTranslation_univ`,
  `PPML.IsBisimInvariant.realize_iff_of_bisimilar`,
  `PPML.IsBisimInvariant.realize_valToTuple_iff_of_bisimilar`.
-/

@[expose] public section

universe u w w₁ w₂

namespace Papers.arxiv_2607_20183

namespace PPML

open FirstOrder Cardinal

/-! ### $\omega$-Saturated Models and the Hennessy–Milner Property -/

section OmegaSaturated

private def stepFormula {σ : Signature.{u}} (n : ℕ) (φ : Formula σ) :
    σ.toLanguage.Formula (ULift.{w} (Fin (n + 1)) ⊕ Unit) :=
  σ.edgeRel.formula ![.var (Sum.inl (ULift.up (Fin.last n))), .var (Sum.inr ())] ⊓
    (φ.standardTranslation (n + 1)).relabel
      (Fin.lastCases (Sum.inr ()) (fun j ↦ Sum.inl (ULift.up j)))

private lemma realize_stepFormula_iff {σ : Signature.{u}} {A : Type w} [σ.toLanguage.Structure A]
    {n : ℕ} (s : Valuation A) (hs : s.1.length = n + 1) (φ : Formula σ) (x : A) :
    (stepFormula.{u, w} n φ).Realize
        (Sum.elim (fun i : ULift.{w} (Fin (n + 1)) ↦
          (valToTuple s ∘ Fin.cast hs.symm) i.down) (fun _ : Unit ↦ x)) ↔
      Edge σ (valLast s) x ∧ φ.Satisfies (valSnoc s x) := by
  let v : Fin (n + 1) → A := valToTuple s ∘ Fin.cast hs.symm
  have hv : valOfTuple v = s := valOfTuple_valToTuple s hs
  let env : ULift.{w} (Fin (n + 1)) ⊕ Unit → A :=
    Sum.elim (fun i ↦ v i.down) (fun _ ↦ x)
  change (stepFormula.{u, w} n φ).Realize env ↔ Edge σ (valLast s) x ∧ φ.Satisfies (valSnoc s x)
  unfold stepFormula
  rw [Language.Formula.realize_inf, Language.Formula.realize_rel, Language.Formula.realize_relabel]
  have hedge : Language.Structure.RelMap (L := σ.toLanguage) σ.edgeRel
      (fun k ↦ (![Language.Term.var (L := σ.toLanguage) (Sum.inl (ULift.up (Fin.last n))),
        Language.Term.var (L := σ.toLanguage) (Sum.inr ())] k).realize env) ↔
      Edge σ (valLast s) x := by
    have hargs : (fun k : Fin 2 ↦
        (![Language.Term.var (L := σ.toLanguage) (Sum.inl (ULift.up (Fin.last n))),
          Language.Term.var (L := σ.toLanguage) (Sum.inr ())] k).realize env) =
        ![valLast s, x] := by
      funext k
      rcases k with ⟨_ | _ | k, hk⟩
      · change v (Fin.last n) = valLast s
        rw [← hv, valLast_valOfTuple]
      · rfl
      · omega
    rw [hargs, ← edge_def]
  have hsnoc : env ∘ Fin.lastCases (Sum.inr ()) (fun j ↦ Sum.inl (ULift.up j)) = Fin.snoc v x := by
    funext i
    exact Fin.lastCases (by simp [env, Fin.snoc]) (fun j ↦ by simp [env, Fin.snoc_castSucc]) i
  rw [hedge, hsnoc, ← φ.satisfies_iff_realize_standardTranslation,
    ← valSnoc_valOfTuple_eq_valOfTuple_finSnoc, hv]

/-- Every $\omega$-saturated $\sigma$-structure is $\mathsf{PPML}$-saturated. -/
theorem isPPMLSaturated_of_isOmegaSaturated {σ : Signature.{u}} {A : Type w}
    [σ.toLanguage.Structure A] (hA : σ.toLanguage.IsOmegaSaturated A) :
    IsPPMLSaturated σ A := by
  classical
  rw [isPPMLSaturated_iff]
  intro s Γ hfin
  obtain ⟨n, hs⟩ := exists_length_eq_succ s
  let I := ULift.{w} (Fin (n + 1))
  have hI : #I < ℵ₀ := Cardinal.lt_aleph0_of_finite I
  let a : I → A := fun i ↦ (valToTuple s ∘ Fin.cast hs.symm) i.down
  let p : Set (σ.toLanguage.Formula (I ⊕ Unit)) :=
    {ψ | ∃ Δ : Finset (Formula σ), (↑Δ : Set (Formula σ)) ⊆ Γ ∧
      ∀ x : A, Edge σ (valLast s) x → (∀ φ ∈ Δ, φ.Satisfies (valSnoc s x)) →
        ψ.Realize (Sum.elim a (fun _ : Unit ↦ x))}
  have h_top : ⊤ ∈ p := ⟨∅, by simp, fun _ _ _ ↦ by simp⟩
  have h_inf : ∀ ψ₁ ∈ p, ∀ ψ₂ ∈ p, ψ₁ ⊓ ψ₂ ∈ p := by
    rintro ψ₁ ⟨Δ₁, hΔ₁, h₁⟩ ψ₂ ⟨Δ₂, hΔ₂, h₂⟩
    refine ⟨Δ₁ ∪ Δ₂, ?_, fun x hx hsat ↦ Language.Formula.realize_inf.mpr ⟨?_, ?_⟩⟩
    · rw [Finset.coe_union]; exact Set.union_subset hΔ₁ hΔ₂
    · exact h₁ x hx fun φ hφ ↦ hsat φ (Finset.mem_union_left Δ₂ hφ)
    · exact h₂ x hx fun φ hφ ↦ hsat φ (Finset.mem_union_right Δ₁ hφ)
  have h_sat : ∀ ψ ∈ p, ∃ x : A, ψ.Realize (Sum.elim a (fun _ : Unit ↦ x)) := by
    rintro ψ ⟨Δ, hΔ, hψ⟩
    obtain ⟨t, ht, hsat⟩ := satisfiableIn_iff.mp (finitelySatisfiableIn_iff.mp hfin Δ hΔ)
    rcases mem_edgeSucc_iff.mp ht with ⟨x, hx, rfl⟩
    exact ⟨x, hψ x hx hsat⟩
  have hA' : σ.toLanguage.IsLambdaSaturated A ℵ₀ :=
    Language.isOmegaSaturated_iff_isLambdaSaturated_aleph0.mp hA
  obtain ⟨c, hc⟩ := hA'.exists_realize_of_directed_one_type hI a p h_top h_inf h_sat
  have hc_edge : Edge σ (valLast s) c := by
    have hmem : stepFormula.{u, w} n .top ∈ p :=
      ⟨∅, by simp, fun x hx _ ↦
        (realize_stepFormula_iff s hs .top x).mpr ⟨hx, trivial⟩⟩
    exact ((realize_stepFormula_iff s hs .top c).mp (hc _ hmem)).1
  refine satisfiableIn_iff.mpr ⟨valSnoc s c, valSnoc_mem_edgeSucc_iff.mpr hc_edge, fun φ hφ ↦ ?_⟩
  have hmem : stepFormula.{u, w} n φ ∈ p :=
    ⟨{φ}, by simpa using hφ, fun x hx hsat ↦
      (realize_stepFormula_iff s hs φ x).mpr ⟨hx, hsat φ (Finset.mem_singleton_self φ)⟩⟩
  exact ((realize_stepFormula_iff s hs φ c).mp (hc _ hmem)).2

/-- Hennessy–Milner property for $\omega$-saturated $\sigma$-structures: $\mathsf{PPML}$-equivalent
valuations in $\omega$-saturated structures are $\mathsf{PPML}$-bisimilar. -/
theorem bisimilar_of_equiv_of_isOmegaSaturated {σ : Signature.{u}} {A : Type w₁} {B : Type w₂}
    [σ.toLanguage.Structure A] [σ.toLanguage.Structure B]
    (hA : σ.toLanguage.IsOmegaSaturated A) (hB : σ.toLanguage.IsOmegaSaturated B)
    {s : Valuation A} {t : Valuation B} (h : Equiv σ s t) :
    Bisimilar σ s t :=
  (isPPMLSaturated_of_isOmegaSaturated hA).bisimilar_of_equiv
    (isPPMLSaturated_of_isOmegaSaturated hB) h

/-- Between $\omega$-saturated $\sigma$-structures, $\mathsf{PPML}$-equivalence coincides with
$\mathsf{PPML}$-bisimilarity. -/
theorem equiv_iff_bisimilar_of_isOmegaSaturated {σ : Signature.{u}} {A : Type w₁} {B : Type w₂}
    [σ.toLanguage.Structure A] [σ.toLanguage.Structure B]
    (hA : σ.toLanguage.IsOmegaSaturated A) (hB : σ.toLanguage.IsOmegaSaturated B)
    {s : Valuation A} {t : Valuation B} :
    Equiv σ s t ↔ Bisimilar σ s t :=
  (isPPMLSaturated_of_isOmegaSaturated hA).equiv_iff_bisimilar
    (isPPMLSaturated_of_isOmegaSaturated hB)

end OmegaSaturated

/-! ### Łoś's Theorem, Diagonal Ultrapower Valuations, and Countable Ultrapower Saturation -/

section UltrapowerValuations

/-- Łoś's theorem for $\sigma$-structures: an $n$-variable first-order formula $\psi$ over
`σ.toLanguage` holds at a tuple of equivalence classes in the ultraproduct $\prod_U A_i$ if and
only if the set of indices $i \in I$ at which $A_i$ realizes $\psi$ belongs to $U$. -/
theorem los_ultraproduct (σ : Signature.{u}) {I : Type*} (U : Ultrafilter I)
    (A : I → Type*) [∀ i, σ.toLanguage.Structure (A i)] [∀ i, Nonempty (A i)]
    {n : ℕ} (ψ : σ.toLanguage.Formula (Fin n)) (f : Fin n → ∀ i : I, A i) :
    ψ.Realize (fun k ↦ (f k : (U : Filter I).Product A)) ↔
      {i : I | ψ.Realize (fun k ↦ f k i)} ∈ U :=
  Language.Ultraproduct.realize_formula_cast (L := σ.toLanguage) (M := A) (u := U) ψ f

/-- The diagonal valuation $(f_s)_U$ in the ultrapower $A^U$, obtained by mapping a valuation
$s \in A^+$ coordinatewise along `FirstOrder.Language.Ultrapower.const U`. -/
def valUltrapower {I : Type*} (U : Ultrafilter I) {A : Type*} (s : Valuation A) :
    Valuation (Language.Ultrapower U A) :=
  valMap (Language.Ultrapower.const U) s

lemma valUltrapower_def {I : Type*} (U : Ultrafilter I) {A : Type*} (s : Valuation A) :
    valUltrapower U s = valMap (Language.Ultrapower.const U) s := rfl
@[simp, grind =] theorem coe_valUltrapower {I : Type*} (U : Ultrafilter I) {A : Type*}
    (s : Valuation A) :
    (valUltrapower U s).1 = s.1.map (Language.Ultrapower.const U) := rfl
@[simp, grind =] theorem valLen_valUltrapower {I : Type*} (U : Ultrafilter I) {A : Type*}
    (s : Valuation A) : valLen (valUltrapower U s) = valLen s :=
  valLen_valMap (Language.Ultrapower.const U) s
@[simp, grind =] theorem valLast_valUltrapower {I : Type*} (U : Ultrafilter I) {A : Type*}
    (s : Valuation A) :
    valLast (valUltrapower U s) = Language.Ultrapower.const U (valLast s) :=
  valLast_valMap (Language.Ultrapower.const U) s
@[simp, grind =] theorem valUltrapower_valSnoc {I : Type*} (U : Ultrafilter I) {A : Type*}
    (s : Valuation A) (a : A) :
    valUltrapower U (valSnoc s a) =
      valSnoc (valUltrapower U s) (Language.Ultrapower.const U a) :=
  valMap_valSnoc (Language.Ultrapower.const U) s a
@[simp, grind =] theorem valUltrapower_valSingleton {I : Type*} (U : Ultrafilter I) {A : Type*}
    (a : A) :
    valUltrapower U (valSingleton a) = valSingleton (Language.Ultrapower.const U a) := rfl
@[simp, grind =] theorem valUltrapower_valOfTuple {I : Type*} (U : Ultrafilter I) {A : Type*}
    {n : ℕ} (v : Fin (n + 1) → A) :
    valUltrapower U (valOfTuple v) = valOfTuple (Language.Ultrapower.const U ∘ v) :=
  valMap_valOfTuple (Language.Ultrapower.const U) v

private lemma realize_edgeFormula_iff {σ : Signature.{u}} {B : Type w} [σ.toLanguage.Structure B]
    (x y : B) :
    (σ.edgeRel.formula ![.var 0, .var 1]).Realize ![x, y] ↔ Edge σ x y := by
  rw [Language.Formula.realize_rel, edge_def]
  refine iff_of_eq (congrArg (Language.Structure.RelMap σ.edgeRel) ?_)
  funext k; rcases k with ⟨_ | _ | k, hk⟩ <;> [rfl; rfl; omega]

/-- Accessibility between constant elements in an ultrapower $A^U$ coincides with accessibility in
$A$. -/
@[simp] theorem edge_const_ultrapower_iff {σ : Signature.{u}} {I : Type*} (U : Ultrafilter I)
    {A : Type w} [σ.toLanguage.Structure A] (a b : A) :
    Edge σ (Language.Ultrapower.const U a) (Language.Ultrapower.const U b) ↔ Edge σ a b := by
  rw [← realize_edgeFormula_iff (Language.Ultrapower.const U a) (Language.Ultrapower.const U b),
    ← realize_edgeFormula_iff a b]
  have hcomp : ![Language.Ultrapower.const U a, Language.Ultrapower.const U b] =
      Language.Ultrapower.const U ∘ ![a, b] := by
    funext k; rcases k with ⟨_ | _ | k, hk⟩ <;> [rfl; rfl; omega]
  rw [hcomp]
  exact Language.Ultrapower.formula_realize_const U
    (σ.edgeRel.formula ![.var 0, .var 1]) ![a, b]

/-- Diagonal ultrapower truth invariance for $\mathsf{PPML}$: for every formula $\psi$ and every
valuation $s \in A^+$ (with no modal-debt restriction), the ultrapower $A^U$ satisfies $\psi$ at
$(f_s)_U$ if and only if $A$ satisfies $\psi$ at $s$. -/
@[simp] theorem Formula.satisfies_valUltrapower_iff {σ : Signature.{u}} {I : Type*}
    (U : Ultrafilter I) {A : Type w} [σ.toLanguage.Structure A]
    (ψ : Formula σ) (s : Valuation A) :
    ψ.Satisfies (valUltrapower U s) ↔ ψ.Satisfies s := by
  obtain ⟨n, hs⟩ := exists_length_eq_succ s
  let v : Fin (n + 1) → A := valToTuple s ∘ Fin.cast hs.symm
  have hv : valOfTuple v = s := valOfTuple_valToTuple s hs
  rw [← hv, valUltrapower_valOfTuple, ψ.satisfies_iff_realize_standardTranslation,
    Language.Ultrapower.formula_realize_const U (ψ.standardTranslation n) v,
    ← ψ.satisfies_iff_realize_standardTranslation]

/-- Two diagonal valuations $(f_s)_U$ and $(f_t)_U$ are $\mathsf{PPML}$-equivalent in their
ultrapowers modulo $U$ if and only if $s$ and $t$ are $\mathsf{PPML}$-equivalent. -/
@[simp] theorem equiv_valUltrapower_iff {σ : Signature.{u}} {I : Type*} (U : Ultrafilter I)
    {A : Type w₁} {B : Type w₂} [σ.toLanguage.Structure A] [σ.toLanguage.Structure B]
    (s : Valuation A) (t : Valuation B) :
    Equiv σ (valUltrapower U s) (valUltrapower U t) ↔ Equiv σ s t := by
  simp only [equiv_def, coe_valUltrapower, List.length_map, Formula.satisfies_valUltrapower_iff]

/-- Over a signature $\sigma$ with countably many non-modal relation symbols, the ultrapower $A^U$
of any $\sigma$-structure $A$ modulo a countably incomplete ultrafilter $U$ is
$\omega$-saturated. -/
theorem isOmegaSaturated_ultrapower_of_countable {σ : Signature.{u}} [Countable σ.NonModal]
    {I : Type*} {U : Ultrafilter I} (hU : U.toFilter.IsCountablyIncomplete)
    (A : Type w) [σ.toLanguage.Structure A] :
    σ.toLanguage.IsOmegaSaturated (Language.Ultrapower U A) :=
  Ultrafilter.isOmegaSaturated_ultrapower_of_isCountablyIncomplete hU A

/-- Over a signature $\sigma$ with countably many non-modal relation symbols, the ultrapower $A^U$
of any $\sigma$-structure $A$ modulo a countably incomplete ultrafilter $U$ is
$\mathsf{PPML}$-saturated. -/
theorem isPPMLSaturated_ultrapower_of_countable {σ : Signature.{u}} [Countable σ.NonModal]
    {I : Type*} {U : Ultrafilter I} (hU : U.toFilter.IsCountablyIncomplete)
    (A : Type w) [σ.toLanguage.Structure A] :
    IsPPMLSaturated σ (Language.Ultrapower U A) :=
  isPPMLSaturated_of_isOmegaSaturated (isOmegaSaturated_ultrapower_of_countable hU A)

end UltrapowerValuations

/-! ### The Detour Theorem and Uncountable-Signature Proof-Step Counterexample -/

section DetourTheorem

/-- Converse direction of the Detour theorem: if $(f_s)_U$ and $(f_t)_U$ are bisimilar between
ultrapowers $A^U$ and $B^U$ modulo some ultrafilter $U$, then $s$ and $t$ are
$\mathsf{PPML}$-equivalent. -/
theorem equiv_of_ultrapower_bisimilar {σ : Signature.{u}} {I : Type*} {U : Ultrafilter I}
    {A : Type w₁} {B : Type w₂} [σ.toLanguage.Structure A] [σ.toLanguage.Structure B]
    {s : Valuation A} {t : Valuation B}
    (h : Bisimilar σ (valUltrapower U s) (valUltrapower U t)) :
    Equiv σ s t :=
  (equiv_valUltrapower_iff U s t).mp h.equiv

/-- **Detour Theorem for $\mathsf{PPML}$**: for arbitrary $\sigma$-structures $A$ and $B$ (over any,
possibly uncountable, signature $\sigma$) and valuations $s \in A^+$ and $t \in B^+$, $s$ and $t$
are $\mathsf{PPML}$-equivalent if and only if there exist an index type $I$ and an ultrafilter $U$
on $I$ such that $(f_s)_U$ and $(f_t)_U$ are bisimilar between $A^U$ and $B^U$. -/
theorem equiv_iff_exists_ultrapower_bisimilar {σ : Signature.{u}} {A : Type w₁} {B : Type w₂}
    [σ.toLanguage.Structure A] [σ.toLanguage.Structure B]
    (s : Valuation A) (t : Valuation B) :
    Equiv σ s t ↔
      ∃ (I : Type u) (U : Ultrafilter I),
        Bisimilar σ (valUltrapower U s) (valUltrapower U t) := by
  refine ⟨fun h ↦ ?_, fun ⟨_, _, h⟩ ↦ equiv_of_ultrapower_bisimilar h⟩
  let U := σ.toLanguage.omegaSaturatingUltrafilter
  refine ⟨σ.toLanguage.omegaSaturatingIndex, U,
    bisimilar_of_equiv_of_isOmegaSaturated
      (σ.toLanguage.isOmegaSaturated_ultrapower_omegaSaturatingUltrafilter A)
      (σ.toLanguage.isOmegaSaturated_ultrapower_omegaSaturatingUltrafilter B)
      ((equiv_valUltrapower_iff U s t).mpr h)⟩

/-- Countable-signature Detour theorem over $\mathbb{N}$: when `σ.NonModal` is countable, $s$ and
$t$ are $\mathsf{PPML}$-equivalent if and only if $(f_s)_U$ and $(f_t)_U$ are bisimilar in their
ultrapowers modulo some ultrafilter $U$ on $\mathbb{N}$. -/
theorem equiv_iff_exists_nat_ultrapower_bisimilar {σ : Signature.{u}} [Countable σ.NonModal]
    {A : Type w₁} {B : Type w₂} [σ.toLanguage.Structure A] [σ.toLanguage.Structure B]
    (s : Valuation A) (t : Valuation B) :
    Equiv σ s t ↔
      ∃ U : Ultrafilter ℕ, Bisimilar σ (valUltrapower U s) (valUltrapower U t) := by
  refine ⟨fun h ↦ ?_, fun ⟨_, h⟩ ↦ equiv_of_ultrapower_bisimilar h⟩
  obtain ⟨U, hU⟩ := Ultrafilter.exists_isCountablyIncomplete_nat
  exact ⟨U, bisimilar_of_equiv_of_isOmegaSaturated
    (isOmegaSaturated_ultrapower_of_countable hU A)
    (isOmegaSaturated_ultrapower_of_countable hU B)
    ((equiv_valUltrapower_iff U s t).mpr h)⟩

/-- Uncountable unary signature with non-modal unary predicate symbols indexed by
$\mathbb{N} \to \mathrm{Bool}$. -/
def uncountableUnarySignature : Signature.{0} where
  NonModal := ℕ → Bool
  arity := fun _ ↦ 1
  arity_pos := fun _ ↦ Nat.zero_lt_one

/-- Canonical structure over `PPML.uncountableUnarySignature` on
$\mathrm{Finset}(\mathbb{N} \to \mathrm{Bool})$ with universal accessibility and membership
interpretation of each unary predicate $f \in \mathbb{N} \to \mathrm{Bool}$. -/
instance uncountableUnaryStructure :
    uncountableUnarySignature.toLanguage.Structure (Finset (ℕ → Bool)) :=
  mkStructure uncountableUnarySignature (fun _ _ ↦ True) (fun f t ↦ f ∈ t ⟨0, Nat.zero_lt_one⟩)

private lemma satisfies_rel_uncountableUnaryStructure (f : uncountableUnarySignature.NonModal)
    (s : Valuation (Finset (ℕ → Bool))) :
    (Formula.rel f).Satisfies s ↔ f ∈ valLast s := by
  rw [Formula.satisfies_rel]
  have hlen : uncountableUnarySignature.arity f ≤ s.1.length := by
    change 1 ≤ s.1.length
    simpa only [valLen_def] using one_le_valLen s
  refine ⟨fun ⟨h, hrel⟩ ↦ ?_, fun hf ↦ ⟨hlen, ?_⟩⟩
  · have hlast : valLastTuple s (uncountableUnarySignature.arity f) h ⟨0, Nat.zero_lt_one⟩ =
        valLast s :=
      valLastTuple_last s Nat.zero_lt_one h
    have hmem : f ∈ valLastTuple s (uncountableUnarySignature.arity f) h ⟨0, Nat.zero_lt_one⟩ :=
      (relInterp_mkStructure uncountableUnarySignature _ _ f _).mp hrel
    rwa [hlast] at hmem
  · have hlast : valLastTuple s (uncountableUnarySignature.arity f) hlen ⟨0, Nat.zero_lt_one⟩ =
        valLast s :=
      valLastTuple_last s Nat.zero_lt_one hlen
    exact (relInterp_mkStructure uncountableUnarySignature _ _ f _).mpr (hlast.symm ▸ hf)

/-- For every ultrafilter $U$ on $\mathbb{N}$ (including countably incomplete ultrafilters such as
`Filter.hyperfilter ℕ`), the $\mathbb{N}$-indexed ultrapower of
$\mathrm{Finset}(\mathbb{N} \to \mathrm{Bool})$ over `PPML.uncountableUnarySignature` is not
$\mathsf{PPML}$-saturated. -/
theorem not_isPPMLSaturated_ultrapower_nat_uncountable (U : Ultrafilter ℕ) :
    ¬ IsPPMLSaturated uncountableUnarySignature
        (Language.Ultrapower U (Finset (ℕ → Bool))) := by
  classical
  intro hsat
  let P := Language.Ultrapower U (Finset (ℕ → Bool))
  let s₀ : Valuation P := valSingleton (Language.Ultrapower.const U ∅)
  let signedRel : Set (ℕ → Bool) → (ℕ → Bool) → Formula uncountableUnarySignature :=
    fun S f ↦ if f ∈ S then .rel (R := f) else .neg (.rel (R := f))
  have hrealize_all : ∀ S : Set (ℕ → Bool),
      ∃ p : P, ∀ f : ℕ → Bool,
        (Formula.rel (σ := uncountableUnarySignature) f).Satisfies (valSnoc s₀ p) ↔ f ∈ S := by
    intro S
    have hfin : FinitelySatisfiableIn uncountableUnarySignature
        (edgeSucc uncountableUnarySignature s₀) (Set.range (signedRel S)) := by
      rw [finitelySatisfiableIn_iff]
      intro Δ hΔ
      let K : Finset (ℕ → Bool) :=
        Δ.attach.image fun φ ↦ Classical.choose (hΔ φ.2)
      let F : Finset (ℕ → Bool) := @Finset.filter _ (· ∈ S) (Classical.decPred (· ∈ S)) K
      have hedge : Edge uncountableUnarySignature (valLast s₀) (Language.Ultrapower.const U F) := by
        rw [valLast_valSingleton, edge_const_ultrapower_iff]
        exact (edge_mkStructure uncountableUnarySignature _ _ ∅ F).mpr trivial
      refine satisfiableIn_iff.mpr
        ⟨valSnoc s₀ (Language.Ultrapower.const U F), valSnoc_mem_edgeSucc_iff.mpr hedge,
          fun φ hφ ↦ ?_⟩
      let f₀ : ℕ → Bool := Classical.choose (hΔ hφ)
      have hf₀_eq : signedRel S f₀ = φ := Classical.choose_spec (hΔ hφ)
      have hf₀_K : f₀ ∈ K := Finset.mem_image.mpr ⟨⟨φ, hφ⟩, Finset.mem_attach _ _, rfl⟩
      have hval : valSnoc s₀ (Language.Ultrapower.const U F) =
          valUltrapower U (valSnoc (valSingleton ∅) F) := by
        simp [s₀]
      rw [← hf₀_eq, hval, Formula.satisfies_valUltrapower_iff]
      dsimp only [signedRel]
      split_ifs with hfS
      · rw [satisfies_rel_uncountableUnaryStructure f₀, valLast_valSnoc]
        exact (@Finset.mem_filter _ (· ∈ S) (Classical.decPred (· ∈ S)) K f₀).mpr ⟨hf₀_K, hfS⟩
      · rw [Formula.satisfies_neg, satisfies_rel_uncountableUnaryStructure f₀, valLast_valSnoc]
        exact fun hmem ↦ hfS
          ((@Finset.mem_filter _ (· ∈ S) (Classical.decPred (· ∈ S)) K f₀).mp hmem).2
    obtain ⟨t, ht, hsatS⟩ := satisfiableIn_iff.mp (isPPMLSaturated_iff.mp hsat s₀ _ hfin)
    rcases mem_edgeSucc_iff.mp ht with ⟨p, _, rfl⟩
    refine ⟨p, fun f ↦ ?_⟩
    have hf := hsatS (signedRel S f) ⟨f, rfl⟩
    dsimp only [signedRel] at hf
    split_ifs at hf with hfS
    · exact ⟨fun _ ↦ hfS, fun _ ↦ hf⟩
    · rw [Formula.satisfies_neg] at hf
      exact ⟨fun h ↦ (hf h).elim, fun h ↦ (hfS h).elim⟩
  choose wit hwit using hrealize_all
  have hwit_inj : Function.Injective wit := by
    intro S₁ S₂ hEq
    ext f
    rw [← hwit S₁ f, ← hwit S₂ f, hEq]
  have hle₁ : #(Set (ℕ → Bool)) ≤ #P := Cardinal.mk_le_of_injective hwit_inj
  have hsurj : Function.Surjective
      (Filter.Germ.ofFun : (ℕ → Finset (ℕ → Bool)) →
        Filter.Germ U.toFilter (Finset (ℕ → Bool))) :=
    fun g ↦ Filter.Germ.inductionOn g fun f ↦ ⟨f, rfl⟩
  have hle₂ : #P ≤ #(ℕ → Finset (ℕ → Bool)) := by
    rw [Cardinal.mk_congr (Language.Ultrapower.germEquiv (Finset (ℕ → Bool)) U)]
    exact Cardinal.mk_le_of_surjective hsurj
  have hcard_eq : #(ℕ → Finset (ℕ → Bool)) = #(ℕ → Bool) := by
    have hinf_fn : Infinite (ℕ → Bool) := inferInstance
    calc
      #(ℕ → Finset (ℕ → Bool))
          = #(Finset (ℕ → Bool)) ^ #ℕ := by rw [Cardinal.mk_arrow, lift_id, lift_id]
      _ = #(ℕ → Bool) ^ ℵ₀ := by rw [Cardinal.mk_finset_of_infinite, Cardinal.mk_nat]
      _ = ((2 : Cardinal.{0}) ^ ℵ₀) ^ ℵ₀ := by
            rw [Cardinal.mk_arrow, lift_id, lift_id, Cardinal.mk_bool, Cardinal.mk_nat]
      _ = (2 : Cardinal.{0}) ^ (ℵ₀ * ℵ₀) := (power_mul).symm
      _ = (2 : Cardinal.{0}) ^ ℵ₀ := by rw [mul_eq_self le_rfl]
      _ = #(ℕ → Bool) := by
            rw [Cardinal.mk_arrow, lift_id, lift_id, Cardinal.mk_bool, Cardinal.mk_nat]
  have hle : #(Set (ℕ → Bool)) ≤ #(ℕ → Bool) := hcard_eq ▸ hle₁.trans hle₂
  have hlt : #(ℕ → Bool) < #(Set (ℕ → Bool)) := by
    rw [Cardinal.mk_set]
    exact Cardinal.cantor #(ℕ → Bool)
  exact not_lt_of_ge hle hlt

/-- For every ultrafilter $U$ on $\mathbb{N}$ (including countably incomplete ultrafilters such as
`Filter.hyperfilter ℕ`), the $\mathbb{N}$-indexed ultrapower of
$\mathrm{Finset}(\mathbb{N} \to \mathrm{Bool})$ over `PPML.uncountableUnarySignature` is not
$\omega$-saturated. -/
theorem not_isOmegaSaturated_ultrapower_nat_uncountable (U : Ultrafilter ℕ) :
    ¬ uncountableUnarySignature.toLanguage.IsOmegaSaturated
        (Language.Ultrapower U (Finset (ℕ → Bool))) :=
  fun hω ↦ not_isPPMLSaturated_ultrapower_nat_uncountable U
    (isPPMLSaturated_of_isOmegaSaturated hω)

/-- There exists a countably incomplete ultrafilter $U$ on $\mathbb{N}$ whose ultrapower of
$\mathrm{Finset}(\mathbb{N} \to \mathrm{Bool})$ over `PPML.uncountableUnarySignature` is neither
$\omega$-saturated nor $\mathsf{PPML}$-saturated. -/
theorem exists_isCountablyIncomplete_nat_not_isOmegaSaturated_ultrapower :
    ∃ U : Ultrafilter ℕ, U.toFilter.IsCountablyIncomplete ∧
      ¬ uncountableUnarySignature.toLanguage.IsOmegaSaturated
          (Language.Ultrapower U (Finset (ℕ → Bool))) ∧
      ¬ IsPPMLSaturated uncountableUnarySignature
          (Language.Ultrapower U (Finset (ℕ → Bool))) := by
  obtain ⟨U, hU⟩ := Ultrafilter.exists_isCountablyIncomplete_nat
  exact ⟨U, hU, not_isOmegaSaturated_ultrapower_nat_uncountable U,
    not_isPPMLSaturated_ultrapower_nat_uncountable U⟩

end DetourTheorem

/-! ### Bisimulation Invariance and the Van Benthem Characterization Theorem -/

section VanBenthem

/-- A first-order formula $\varphi(x_1, \dots, x_{n+1})$ over `σ.toLanguage` is invariant under
$\mathsf{PPML}$-bisimulation if every bisimulation $Z$ between $\sigma$-structures $A$ and $B$ in
`Type u` preserves truth of $\varphi$ across $(n + 1)$-length valuations related by $Z$. -/
def IsBisimInvariant {σ : Signature.{u}} {n : ℕ}
    (φ : σ.toLanguage.Formula (Fin (n + 1))) : Prop :=
  ∀ (A B : Type u) [σ.toLanguage.Structure A] [σ.toLanguage.Structure B]
    (Z : Set (Valuation A × Valuation B)), IsBisimulation σ Z →
    ∀ (s : Valuation A) (t : Valuation B)
      (hs : s.1.length = n + 1) (ht : t.1.length = n + 1),
      (s, t) ∈ Z →
      (φ.Realize (valToTuple s ∘ Fin.cast hs.symm) ↔
        φ.Realize (valToTuple t ∘ Fin.cast ht.symm))
lemma isBisimInvariant_def {σ : Signature.{u}} {n : ℕ}
    (φ : σ.toLanguage.Formula (Fin (n + 1))) :
    IsBisimInvariant φ =
      (∀ (A B : Type u) [σ.toLanguage.Structure A] [σ.toLanguage.Structure B]
        (Z : Set (Valuation A × Valuation B)), IsBisimulation σ Z →
        ∀ (s : Valuation A) (t : Valuation B)
          (hs : s.1.length = n + 1) (ht : t.1.length = n + 1),
          (s, t) ∈ Z →
          (φ.Realize (valToTuple s ∘ Fin.cast hs.symm) ↔
            φ.Realize (valToTuple t ∘ Fin.cast ht.symm))) := rfl
@[simp, grind =] theorem isBisimInvariant_iff {σ : Signature.{u}} {n : ℕ}
    {φ : σ.toLanguage.Formula (Fin (n + 1))} :
    IsBisimInvariant φ ↔
      ∀ (A B : Type u) [σ.toLanguage.Structure A] [σ.toLanguage.Structure B]
        (Z : Set (Valuation A × Valuation B)), IsBisimulation σ Z →
        ∀ (s : Valuation A) (t : Valuation B)
          (hs : s.1.length = n + 1) (ht : t.1.length = n + 1),
          (s, t) ∈ Z →
          (φ.Realize (valToTuple s ∘ Fin.cast hs.symm) ↔
            φ.Realize (valToTuple t ∘ Fin.cast ht.symm)) := Iff.rfl

/-- Tuple characterization of bisimulation invariance: $\varphi$ is invariant under bisimulation if
and only if for all $\sigma$-structures $A, B : \mathrm{Type}\,u$ and $(n + 1)$-tuples $v, w$,
bisimilarity of `valOfTuple v` and `valOfTuple w` implies `φ.Realize v ↔ φ.Realize w`. -/
theorem isBisimInvariant_iff_bisimilar_tuple {σ : Signature.{u}} {n : ℕ}
    (φ : σ.toLanguage.Formula (Fin (n + 1))) :
    IsBisimInvariant φ ↔
      ∀ (A B : Type u) [σ.toLanguage.Structure A] [σ.toLanguage.Structure B]
        (v : Fin (n + 1) → A) (w : Fin (n + 1) → B),
        Bisimilar σ (valOfTuple v) (valOfTuple w) →
          (φ.Realize v ↔ φ.Realize w) := by
  rw [isBisimInvariant_iff]
  constructor
  · intro h A B _ _ v w hbis
    rcases (bisimilar_def σ (valOfTuple v) (valOfTuple w)).mp hbis with ⟨Z, hZ, hvw⟩
    have hreal := h A B Z hZ (valOfTuple v) (valOfTuple w) List.length_ofFn List.length_ofFn hvw
    rwa [valToTuple_valOfTuple v, valToTuple_valOfTuple w] at hreal
  · intro h A B _ _ Z hZ s t hs ht hst
    let v := valToTuple s ∘ Fin.cast hs.symm
    let w := valToTuple t ∘ Fin.cast ht.symm
    have hbis : Bisimilar σ (valOfTuple v) (valOfTuple w) := by
      rw [bisimilar_def]
      refine ⟨Z, hZ, ?_⟩
      rwa [valOfTuple_valToTuple s hs, valOfTuple_valToTuple t ht]
    exact h A B v w hbis

/-- Every standard translation $\mathrm{ST}_{x_1\dots x_{n+1}}(\psi)$ of a $\mathsf{PPML}$-formula
$\psi$ is invariant under $\mathsf{PPML}$-bisimulation. -/
theorem isBisimInvariant_standardTranslation {σ : Signature.{u}} (n : ℕ) (ψ : Formula σ) :
    IsBisimInvariant (ψ.standardTranslation n) := by
  rw [isBisimInvariant_iff_bisimilar_tuple]
  intro A B _ _ v w hbis
  rw [← ψ.satisfies_iff_realize_standardTranslation, ← ψ.satisfies_iff_realize_standardTranslation]
  exact hbis.equiv.satisfies_iff ψ

/-- The set $\mathrm{PCon}(\varphi)$ of $\mathsf{PPML}$-consequences of a first-order formula
$\varphi(x_1, \dots, x_{n+1})$, consisting of all $\psi \in \mathsf{PPML}$ whose standard
translation is entailed by $\varphi$ across all $\sigma$-structures in `Type u`. -/
def ppmlConsequences {σ : Signature.{u}} {n : ℕ}
    (φ : σ.toLanguage.Formula (Fin (n + 1))) : Set (Formula σ) :=
  {ψ : Formula σ |
    ∀ (A : Type u) [σ.toLanguage.Structure A] (v : Fin (n + 1) → A),
      φ.Realize v → (ψ.standardTranslation n).Realize v}
lemma ppmlConsequences_def {σ : Signature.{u}} {n : ℕ}
    (φ : σ.toLanguage.Formula (Fin (n + 1))) :
    ppmlConsequences φ =
      {ψ : Formula σ |
        ∀ (A : Type u) [σ.toLanguage.Structure A] (v : Fin (n + 1) → A),
          φ.Realize v → (ψ.standardTranslation n).Realize v} := rfl
@[simp, grind =] theorem mem_ppmlConsequences_iff {σ : Signature.{u}} {n : ℕ}
    {φ : σ.toLanguage.Formula (Fin (n + 1))} {ψ : Formula σ} :
    ψ ∈ ppmlConsequences φ ↔
      ∀ (A : Type u) [σ.toLanguage.Structure A] (v : Fin (n + 1) → A),
        φ.Realize v → (ψ.standardTranslation n).Realize v := Iff.rfl

private lemma instSmallFinSucc (n : ℕ) : Small.{u} (Fin (n + 1)) :=
  ⟨⟨ULift.{u} (Fin (n + 1)), ⟨_root_.Equiv.ulift.symm⟩⟩⟩

private lemma exists_finset_subset_image {α β : Type*} {S : Set α} {f : α → β}
    {Δ : Finset β} (hΔ : (↑Δ : Set β) ⊆ f '' S) :
    ∃ K : Finset α, (↑K : Set α) ⊆ S ∧ ∀ b ∈ Δ, ∃ a ∈ K, f a = b := by
  classical
  have hex : ∀ b : Δ, ∃ a ∈ S, f a = b.1 := fun b ↦ hΔ b.2
  refine ⟨Δ.attach.image fun b ↦ Classical.choose (hex b), ?_, ?_⟩
  · intro a ha
    rcases Finset.mem_image.mp ha with ⟨b, -, rfl⟩
    exact (Classical.choose_spec (hex b)).1
  · intro b hb
    exact ⟨Classical.choose (hex ⟨b, hb⟩),
      Finset.mem_image.mpr ⟨⟨b, hb⟩, Finset.mem_attach _ _, rfl⟩,
      (Classical.choose_spec (hex ⟨b, hb⟩)).2⟩

private lemma ppmlConsequences_entails {σ : Signature.{u}} {n : ℕ}
    {φ : σ.toLanguage.Formula (Fin (n + 1))} (hφ : IsBisimInvariant φ)
    (M : Type u) [σ.toLanguage.Structure M] (v : Fin (n + 1) → M)
    (hv : ∀ ψ ∈ ppmlConsequences φ, (ψ.standardTranslation n).Realize v) :
    φ.Realize v := by
  classical
  let _ : Small.{u} (Fin (n + 1)) := instSmallFinSucc n
  let Tppml : Set (Formula σ) := {ψ | (ψ.standardTranslation n).Realize v}
  let Tfo : Set (σ.toLanguage.Formula (Fin (n + 1))) :=
    insert φ ((fun ψ : Formula σ ↦ ψ.standardTranslation n) '' Tppml)
  have hcons : ∃ (N : Type u) (_ : Nonempty N) (_ : σ.toLanguage.Structure N)
      (w : Fin (n + 1) → N), ∀ χ ∈ Tfo, χ.Realize w := by
    rw [Language.Formula.exists_model_realize_iff_forall_finset.{0, u, 0} Tfo]
    intro Δ₀ hΔ₀
    by_contra hno
    let Δ : Finset (σ.toLanguage.Formula (Fin (n + 1))) := Δ₀.erase φ
    have hΔ_sub : (↑Δ : Set _) ⊆ (fun ψ : Formula σ ↦ ψ.standardTranslation n) '' Tppml := by
      intro χ hχ
      have hmem : χ ∈ (↑Δ₀ : Set _) := Finset.mem_of_mem_erase hχ
      rcases Set.mem_insert_iff.mp (hΔ₀ hmem) with rfl | hχ'
      · exact False.elim ((Finset.mem_erase.mp hχ).1 rfl)
      · exact hχ'
    obtain ⟨K, hK_sub, hK_cov⟩ := exists_finset_subset_image hΔ_sub
    let conjK : Formula σ := Formula.conjList K.toList
    have hneg_con : conjK.neg ∈ ppmlConsequences φ := by
      rw [mem_ppmlConsequences_iff]
      intro N _ w hwφ
      rw [Formula.standardTranslation_neg, Language.Formula.realize_not]
      intro hwK
      refine hno ⟨N, ⟨w 0⟩, inferInstance, w, fun χ hχ ↦ ?_⟩
      by_cases hχφ : χ = φ
      · exact hχφ ▸ hwφ
      · obtain ⟨ψ, hψK, rfl⟩ := hK_cov χ (Finset.mem_erase.mpr ⟨hχφ, hχ⟩)
        exact (Formula.realize_standardTranslation_conjList K.toList w).mp hwK ψ
          (Finset.mem_toList.mpr hψK)
    have hv_neg : (conjK.neg.standardTranslation n).Realize v := hv conjK.neg hneg_con
    rw [Formula.standardTranslation_neg, Language.Formula.realize_not] at hv_neg
    exact hv_neg ((Formula.realize_standardTranslation_conjList K.toList v).mpr
      fun ψ hψ ↦ hK_sub (Finset.mem_toList.mp hψ))
  obtain ⟨N, _, _, w, hw⟩ := hcons
  have hwφ : φ.Realize w := hw φ (Set.mem_insert _ _)
  have heq : Equiv σ (valOfTuple v) (valOfTuple w) := by
    rw [equiv_def]
    refine ⟨by simp, fun ψ ↦ ?_⟩
    rw [ψ.satisfies_iff_realize_standardTranslation, ψ.satisfies_iff_realize_standardTranslation]
    refine ⟨fun hvψ ↦ hw (ψ.standardTranslation n) (Set.mem_insert_of_mem _ ⟨ψ, hvψ, rfl⟩),
      fun hwψ ↦ ?_⟩
    by_contra hnot
    have hv_neg : (ψ.neg.standardTranslation n).Realize v := by
      rw [Formula.standardTranslation_neg, Language.Formula.realize_not]
      exact hnot
    have hw_neg := hw (ψ.neg.standardTranslation n) (Set.mem_insert_of_mem _ ⟨ψ.neg, hv_neg, rfl⟩)
    rw [Formula.standardTranslation_neg, Language.Formula.realize_not] at hw_neg
    exact hw_neg hwψ
  obtain ⟨I, U, hbis⟩ :=
    (equiv_iff_exists_ultrapower_bisimilar (valOfTuple v) (valOfTuple w)).mp heq
  rw [valUltrapower_valOfTuple, valUltrapower_valOfTuple] at hbis
  have hiff := (isBisimInvariant_iff_bisimilar_tuple φ).mp hφ
    (Language.Ultrapower U M) (Language.Ultrapower U N)
    (Language.Ultrapower.const U ∘ v) (Language.Ultrapower.const U ∘ w) hbis
  rw [Language.Ultrapower.formula_realize_const U φ v,
    Language.Ultrapower.formula_realize_const U φ w] at hiff
  exact hiff.mpr hwφ

/-- **Van Benthem Characterization Theorem for $\mathsf{PPML}$**: a first-order formula
$\varphi(x_1, \dots, x_{n+1})$ over `σ.toLanguage` is invariant under $\mathsf{PPML}$-bisimulation
if and only if there exists a $\mathsf{PPML}$-formula $\psi$ with $\mathrm{debt}(\psi) \le n$ whose
standard translation is logically equivalent to $\varphi$ across all $\sigma$-structures in
`Type u`. -/
theorem isBisimInvariant_iff_exists_standardTranslation {σ : Signature.{u}} {n : ℕ}
    (φ : σ.toLanguage.Formula (Fin (n + 1))) :
    IsBisimInvariant φ ↔
      ∃ ψ : Formula σ, ψ.debt ≤ n ∧
        ∀ (A : Type u) [σ.toLanguage.Structure A] (v : Fin (n + 1) → A),
          φ.Realize v ↔ (ψ.standardTranslation n).Realize v := by
  classical
  let _ : Small.{u} (Fin (n + 1)) := instSmallFinSucc n
  constructor
  · intro hφ
    let Γ : Set (σ.toLanguage.Formula (Fin (n + 1))) :=
      (fun ψ : Formula σ ↦ ψ.standardTranslation n) '' ppmlConsequences φ
    have hent : ∀ (M : Type u) [Nonempty M] [σ.toLanguage.Structure M] (v : Fin (n + 1) → M),
        (∀ χ ∈ Γ, χ.Realize v) → φ.Realize v := by
      intro M _ _ v hv
      exact ppmlConsequences_entails hφ M v fun ψ hψ ↦ hv _ ⟨ψ, hψ, rfl⟩
    obtain ⟨Δ, hΔ_sub, hentΔ⟩ :=
      (Language.Formula.forall_model_realize_imp_iff_exists_finset.{0, u, 0} Γ φ).mp hent
    obtain ⟨K, hK_sub, hK_cov⟩ := exists_finset_subset_image hΔ_sub
    let χ₀ : Formula σ := Formula.conjList K.toList
    refine ⟨χ₀.normalize (n + 1),
      Nat.le_of_succ_le_succ (χ₀.debt_normalize_add_one_le (Nat.succ_pos n)), fun A _ v ↦ ?_⟩
    · rw [χ₀.realize_standardTranslation_normalize_iff v]
      refine ⟨fun hvφ ↦ ?_, fun hvχ ↦ ?_⟩
      · exact (Formula.realize_standardTranslation_conjList K.toList v).mpr fun θ hθ ↦
          (mem_ppmlConsequences_iff.mp (hK_sub (Finset.mem_toList.mp hθ))) A v hvφ
      · let _ : Nonempty A := ⟨v 0⟩
        refine hentΔ A v fun ξ hξ ↦ ?_
        obtain ⟨θ, hθK, rfl⟩ := hK_cov ξ hξ
        exact (Formula.realize_standardTranslation_conjList K.toList v).mp hvχ θ
          (Finset.mem_toList.mpr hθK)
  · rintro ⟨ψ, -, hψ⟩
    rw [isBisimInvariant_iff_bisimilar_tuple]
    intro A B _ _ v w hbis
    rw [hψ A v, hψ B w]
    exact (isBisimInvariant_iff_bisimilar_tuple (ψ.standardTranslation n)).mp
      (isBisimInvariant_standardTranslation n ψ) A B v w hbis

private lemma realize_iff_transfer {σ : Signature.{u}} {n : ℕ}
    {φ₁ φ₂ : σ.toLanguage.Formula (Fin (n + 1))}
    (h : ∀ (M : Type (max u w₁)) [σ.toLanguage.Structure M] (x : Fin (n + 1) → M),
      φ₁.Realize x ↔ φ₂.Realize x)
    (A : Type w₂) [σ.toLanguage.Structure A] (v : Fin (n + 1) → A) :
    φ₁.Realize v ↔ φ₂.Realize v := by
  let _ : Small.{u} (Fin (n + 1)) := instSmallFinSucc n
  let _ : Nonempty A := ⟨v 0⟩
  refine ⟨fun hv ↦ Language.Formula.realize_of_forall_model_realize_imp.{0, u, w₁, w₂}
      (Γ := {φ₁}) (φ := φ₂) (fun M _ _ x hx ↦ (h M x).mp (hx φ₁ (Set.mem_singleton φ₁)))
      (fun _ hmem ↦ Set.mem_singleton_iff.mp hmem ▸ hv),
    fun hv ↦ Language.Formula.realize_of_forall_model_realize_imp.{0, u, w₁, w₂}
      (Γ := {φ₂}) (φ := φ₁) (fun M _ _ x hx ↦ (h M x).mpr (hx φ₂ (Set.mem_singleton φ₂)))
      (fun _ hmem ↦ Set.mem_singleton_iff.mp hmem ▸ hv)⟩

/-- Universe transfer for standard-translation equivalence: any $\mathsf{PPML}$-formula $\psi$ whose
standard translation is equivalent to $\varphi$ across `Type u` remains equivalent to $\varphi$
across `Type w` for every universe $w$. -/
theorem realize_iff_standardTranslation_univ {σ : Signature.{u}} {n : ℕ}
    {φ : σ.toLanguage.Formula (Fin (n + 1))} {ψ : Formula σ}
    (h : ∀ (A : Type u) [σ.toLanguage.Structure A] (v : Fin (n + 1) → A),
      φ.Realize v ↔ (ψ.standardTranslation n).Realize v)
    (A : Type w) [σ.toLanguage.Structure A] (v : Fin (n + 1) → A) :
    φ.Realize v ↔ (ψ.standardTranslation n).Realize v :=
  realize_iff_transfer.{u, 0, w} h A v

/-- Universe-polymorphic van Benthem characterization: $\varphi$ is invariant under bisimulation if
and only if it is logically equivalent across `Type (max u w)` to the standard translation of some
$\mathsf{PPML}$-formula $\psi$ with $\mathrm{debt}(\psi) \le n$. -/
theorem isBisimInvariant_iff_exists_standardTranslation_univ {σ : Signature.{u}} {n : ℕ}
    (φ : σ.toLanguage.Formula (Fin (n + 1))) :
    IsBisimInvariant φ ↔
      ∃ ψ : Formula σ, ψ.debt ≤ n ∧
        ∀ (A : Type (max u w)) [σ.toLanguage.Structure A] (v : Fin (n + 1) → A),
          φ.Realize v ↔ (ψ.standardTranslation n).Realize v := by
  rw [isBisimInvariant_iff_exists_standardTranslation]
  refine exists_congr fun ψ ↦ and_congr_right fun _ ↦
    ⟨fun h A _ v ↦ realize_iff_standardTranslation_univ h A v,
      fun h A _ v ↦ realize_iff_transfer.{u, w, u} h A v⟩

/-- Universe-polymorphic bisimulation invariance on tuples: if $\varphi$ satisfies
`PPML.IsBisimInvariant`, then $\varphi$ is invariant under `PPML.Bisimilar` across structures
$A : \mathrm{Type}\,w_1$ and $B : \mathrm{Type}\,w_2$ in arbitrary universes. -/
theorem IsBisimInvariant.realize_iff_of_bisimilar {σ : Signature.{u}} {n : ℕ}
    {φ : σ.toLanguage.Formula (Fin (n + 1))} (hφ : IsBisimInvariant φ)
    {A : Type w₁} {B : Type w₂} [σ.toLanguage.Structure A] [σ.toLanguage.Structure B]
    {v : Fin (n + 1) → A} {w : Fin (n + 1) → B}
    (hbis : Bisimilar σ (valOfTuple v) (valOfTuple w)) :
    φ.Realize v ↔ φ.Realize w := by
  obtain ⟨ψ, -, hψ⟩ := (isBisimInvariant_iff_exists_standardTranslation φ).mp hφ
  rw [realize_iff_standardTranslation_univ hψ A v, realize_iff_standardTranslation_univ hψ B w,
    ← ψ.satisfies_iff_realize_standardTranslation, ← ψ.satisfies_iff_realize_standardTranslation]
  exact hbis.equiv.satisfies_iff ψ

/-- Universe-polymorphic bisimulation invariance on $(n + 1)$-length valuations across arbitrary
universes $w_1, w_2$. -/
theorem IsBisimInvariant.realize_valToTuple_iff_of_bisimilar {σ : Signature.{u}} {n : ℕ}
    {φ : σ.toLanguage.Formula (Fin (n + 1))} (hφ : IsBisimInvariant φ)
    {A : Type w₁} {B : Type w₂} [σ.toLanguage.Structure A] [σ.toLanguage.Structure B]
    {s : Valuation A} {t : Valuation B} (hs : s.1.length = n + 1) (ht : t.1.length = n + 1)
    (hbis : Bisimilar σ s t) :
    φ.Realize (valToTuple s ∘ Fin.cast hs.symm) ↔
      φ.Realize (valToTuple t ∘ Fin.cast ht.symm) := by
  refine hφ.realize_iff_of_bisimilar ?_
  rwa [valOfTuple_valToTuple s hs, valOfTuple_valToTuple t ht]

end VanBenthem

/-! ### Concrete Non-Vacuity and Non-Tautology Witnesses on `PPML.exampleSignature` -/

section ExampleWitnesses

/-- Positive bisimulation-invariance witness on `PPML.exampleSignature`: the standard translation of
$\Diamond (B \land \Diamond B)$ at $1$ free variable is bisimulation-invariant. -/
theorem exampleFormula_standardTranslation_isBisimInvariant :
    IsBisimInvariant (exampleFormula.standardTranslation 0) :=
  isBisimInvariant_standardTranslation 0 exampleFormula

/-- Negative bisimulation-invariance witness on `PPML.exampleSignature`: the self-loop first-order
formula $E(x_0, x_0)$ is not invariant under $\mathsf{PPML}$-bisimulation, witnessed by a
single-point reflexive loop on `Unit` and an irreflexive $2$-cycle on `Bool`. -/
theorem not_isBisimInvariant_selfLoop :
    ¬ IsBisimInvariant
        (exampleSignature.edgeRel.formula ![.var (0 : Fin 1), .var (0 : Fin 1)]) := by
  intro hinv
  let sUnit : exampleSignature.toLanguage.Structure Unit :=
    mkStructure exampleSignature (fun _ _ ↦ True) (fun _ _ ↦ False)
  let sBool : exampleSignature.toLanguage.Structure Bool :=
    mkStructure exampleSignature (fun x y ↦ y = !x) (fun _ _ ↦ False)
  let Z : Set (Valuation Unit × Valuation Bool) := {p | p.1.1.length = p.2.1.length}
  have hZ : @IsBisimulation exampleSignature Unit Bool sUnit sBool Z := by
    let _ := sUnit; let _ := sBool
    refine ⟨⟨(valSingleton (), valSingleton false), rfl⟩, fun h ↦ h, ?_, ?_, ?_⟩
    · intro s t _ R
      rw [Formula.satisfies_rel, Formula.satisfies_rel]
      exact ⟨fun ⟨_, hrel⟩ ↦ False.elim ((relInterp_mkStructure _ _ _ R _).mp hrel),
        fun ⟨_, hrel⟩ ↦ False.elim ((relInterp_mkStructure _ _ _ R _).mp hrel)⟩
    · intro s t hst a _
      have hlen : s.1.length = t.1.length := hst
      refine ⟨!(valLast t), (edge_mkStructure _ _ _ _ _).mpr rfl, ?_⟩
      change (valSnoc s a).1.length = (valSnoc t !(valLast t)).1.length
      simp only [coe_valSnoc, List.length_append, List.length_singleton, hlen]
    · intro s t hst b _
      have hlen : s.1.length = t.1.length := hst
      refine ⟨(), (edge_mkStructure _ _ _ _ _).mpr trivial, ?_⟩
      change (valSnoc s ()).1.length = (valSnoc t b).1.length
      simp only [coe_valSnoc, List.length_append, List.length_singleton, hlen]
  let v : Fin 1 → Unit := fun _ ↦ ()
  let w : Fin 1 → Bool := fun _ ↦ false
  have hbis : @Bisimilar exampleSignature Unit Bool sUnit sBool (valOfTuple v) (valOfTuple w) :=
    ⟨Z, hZ, by change (valOfTuple v).1.length = (valOfTuple w).1.length; simp⟩
  have hiff := @IsBisimInvariant.realize_iff_of_bisimilar exampleSignature 0 _ hinv
    Unit Bool sUnit sBool v w hbis
  have hv : @Language.Formula.Realize exampleSignature.toLanguage Unit sUnit _
      (exampleSignature.edgeRel.formula ![.var 0, .var 0]) v := by
    let _ := sUnit; rw [Language.Formula.realize_rel]
    exact (edge_mkStructure exampleSignature _ _ () ()).mpr trivial
  have hw : ¬ @Language.Formula.Realize exampleSignature.toLanguage Bool sBool _
      (exampleSignature.edgeRel.formula ![.var 0, .var 0]) w := by
    let _ := sBool; rw [Language.Formula.realize_rel]
    change ¬ (false = !false); decide
  exact hw (hiff.mp hv)

/-- Consequently, the self-loop first-order formula $E(x_0, x_0)$ over `PPML.exampleSignature` is
not logically equivalent to the standard translation of any $\mathsf{PPML}$-formula. -/
theorem not_exists_standardTranslation_selfLoop :
    ¬ ∃ ψ : Formula exampleSignature,
        ∀ (A : Type) [exampleSignature.toLanguage.Structure A] (v : Fin 1 → A),
          (exampleSignature.edgeRel.formula ![.var 0, .var 0]).Realize v ↔
            (ψ.standardTranslation 0).Realize v := by
  rintro ⟨ψ, hψ⟩
  refine not_isBisimInvariant_selfLoop ((isBisimInvariant_iff_bisimilar_tuple _).mpr ?_)
  intro A B _ _ v w hbis
  rw [hψ A v, hψ B w]
  exact (isBisimInvariant_iff_bisimilar_tuple (ψ.standardTranslation 0)).mp
    (isBisimInvariant_standardTranslation 0 ψ) A B v w hbis

end ExampleWitnesses

end PPML

end Papers.arxiv_2607_20183
end
