module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mike Stannett, "Definability from
   Factorised Symmetry in Ultrapowers", arXiv:2607.29366 (v1), https://arxiv.org/abs/2607.29366v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.ModelTheory.Definability.UltrapowerInvariance
public import PaperLib.ModelTheory.Saturation.UltrapowerEquivalence
public import Papers.arxiv_2607_29366.UltrapowerGeom

/-!
# Coded Symmetry Groups and General Power Structures

This module formalizes Section 9.1 ("A prospective generalisation beyond fields") of Mike Stannett,
*"Definability from Factorised Symmetry in Ultrapowers (Affine Geometries and Beyond)"*
(`arXiv:2607.29366v1`).

## Main declarations

- `Papers.arxiv_2607_29366.PowerStructure`: finite-relational parameter-free $L$-definable
  power structure $\mathcal{P} = \langle M^d; Q_1, \dots, Q_k \rangle$ over an arbitrary
  one-sorted structure $\mathcal{M}$, with its language `PowerStructure.lang`, induced structure
  `PowerStructure.struct`, concept collections `PowerStructure.powConcN` and
  `PowerStructure.powConc`, automorphism subgroup `PowerStructure.autSubgroup`, and ultrapower
  isomorphism `PowerStructure.ultrapowerEquiv`.
- `Papers.arxiv_2607_29366.CodedSymmetrySpec`: uniformly coded symmetry data $(D, \theta)$ in
  $L$ (Assumption 9.1), with explicit first-order sentences `CodedSymmetrySpec.ass91Sentences` and
  theory `CodedSymmetrySpec.ass91Theory`.
- `Papers.arxiv_2607_29366.codedSymGroup`, `Papers.arxiv_2607_29366.codedSymGroup_le_aut`,
  `Papers.arxiv_2607_29366.codedSymGroup_le_aut_of_elementarilyEquivalent`,
  `Papers.arxiv_2607_29366.codedSymGroup_ultrapower_le_aut`: the coded symmetry subgroup $H$ and
  its transfer to elementarily equivalent structures and ultrapowers (Lemma 9.2).
- `Papers.arxiv_2607_29366.preserves_ultrapower_of_preserves`: first-order expressibility and
  ultrapower transfer of $H$-invariance for parameter-free $L$-definable relations (Lemma 9.3).
- `Papers.arxiv_2607_29366.IsCodedFactorisationFaithful`: $H$-factorisation faithfulness in
  ultrapowers (Definition 9.4).
- `Papers.arxiv_2607_29366.coded_erlangen_characterisation`,
  `Papers.arxiv_2607_29366.coded_erlangen_characterisation_conc`: Erlangen characterisation of
  parameter-free $\mathcal{M}$-definable relations that are concepts of $\mathcal{P}$ under
  coded $H$-factorisation faithfulness (Proposition 9.5).
- `Papers.arxiv_2607_29366.boolSwapPower`, `Papers.arxiv_2607_29366.boolSwapSpec`,
  `Papers.arxiv_2607_29366.boolSwap_satisfies_ass91`,
  `Papers.arxiv_2607_29366.boolSwap_isCodedFactorisationFaithful`,
  `Papers.arxiv_2607_29366.boolSwap_erlangen`: concrete non-vacuity witness on $\mathrm{Bool}^2$
  with the diagonal equality predicate and coordinate-swap group.

## Source correspondence

- Compiled source:
  `stannett_-_factorised_symmetry_in_ultrapowers.tex`,
  Section 9.1.

## Formalization Notes

None.
-/

public section

open Filter FirstOrder FirstOrder.Language

namespace Papers.arxiv_2607_29366

open PaperLib.FirstOrder.Language

universe u v w w' z

section PowerStructureSection

/-- A finite-relational parameter-free `L`-definable power structure
`P = ⟨M^d; Q₁, ..., Qₖ⟩` over an arbitrary one-sorted language `L` (Section 9.1). -/
structure PowerStructure (L : Language.{u, v}) (d : ℕ) where
  /-- Number `k` of primitive relations `Q₁, ..., Qₖ`. -/
  numPrims : ℕ
  /-- Finite arity of each primitive relation `Qᵢ`. -/
  arity : Fin numPrims → ℕ
  /-- Parameter-free `L`-formula on `arity i * d` variables defining `Qᵢ` in `M`. -/
  primFormula : ∀ i : Fin numPrims, L.Formula (Fin (arity i * d))

/-- The finite relational language `{Q₁, ..., Qₖ}` of a power structure `P` (Section 9.1). -/
@[expose] def PowerStructure.lang {L : Language.{u, v}} {d : ℕ} (P : PowerStructure L d) :
    Language.{0, 0} where
  Functions _ := PEmpty
  Relations n := { i : Fin P.numPrims // P.arity i = n }

/-- Relation symbol naming the `i`-th primitive relation `Qᵢ` in `P.lang`. -/
@[expose] def PowerStructure.primSymb {L : Language.{u, v}} {d : ℕ} (P : PowerStructure L d)
    (i : Fin P.numPrims) : P.lang.Relations (P.arity i) :=
  ⟨i, rfl⟩

/-- The `i`-th primitive relation `Qᵢ ⊆ (M^d)^(arity i)` interpreted in an `L`-structure `M`
by `P.primFormula i` via coordinate packing (Section 9.1). -/
@[expose] def PowerStructure.primRel {L : Language.{u, v}} {d : ℕ} (P : PowerStructure L d)
    (M : Type w) [L.Structure M] (i : Fin P.numPrims) :
    Set (Fin (P.arity i) → Fin d → M) :=
  { xs | (P.primFormula i).Realize (coordPack xs) }

/-- Membership characterization for `PowerStructure.primRel`. -/
@[simp]
theorem PowerStructure.mem_primRel_iff {L : Language.{u, v}} {d : ℕ} (P : PowerStructure L d)
    (M : Type w) [L.Structure M] (i : Fin P.numPrims) (xs : Fin (P.arity i) → Fin d → M) :
    xs ∈ P.primRel M i ↔ (P.primFormula i).Realize (coordPack xs) :=
  Iff.rfl

/-- Every primitive relation `P.primRel M i` is parameter-free `L`-definable in `M`. -/
theorem PowerStructure.primRel_isBaseDefinable {L : Language.{u, v}} {d : ℕ}
    (P : PowerStructure L d) (M : Type w) [L.Structure M] (i : Fin P.numPrims) :
    IsBaseDefinable L M (P.primRel M i) := by
  rw [isBaseDefinable_iff, Set.empty_definable_iff]
  refine ⟨P.primFormula i, ?_⟩
  ext v
  change v ∈ (coordPackEquiv (P.arity i) d M) '' P.primRel M i ↔ (P.primFormula i).Realize v
  rw [mem_image_coordPackEquiv, PowerStructure.mem_primRel_iff, coordPack_coordUnpack]

/-- First-order `P.lang`-structure `P(M) = ⟨M^d; Q₁, ..., Qₖ⟩` on `Fin d → M` (Section 9.1). -/
@[expose, instance_reducible]
def PowerStructure.struct {L : Language.{u, v}} {d : ℕ} (P : PowerStructure L d)
    (M : Type w) [L.Structure M] : P.lang.Structure (Fin d → M) where
  funMap f _ := PEmpty.elim f
  RelMap {_} r xs := (xs ∘ Fin.cast r.2) ∈ P.primRel M r.1

/-- Interpreting `P.primSymb i` in `P.struct M` recovers `P.primRel M i`. -/
@[simp]
theorem PowerStructure.relMap_primSymb {L : Language.{u, v}} {d : ℕ} (P : PowerStructure L d)
    (M : Type w) [L.Structure M] (i : Fin P.numPrims) (xs : Fin (P.arity i) → Fin d → M) :
    let _ := P.struct M
    Structure.RelMap (P.primSymb i) xs ↔ xs ∈ P.primRel M i :=
  Iff.rfl

/-- Interpreting any relation symbol `r : P.lang.Relations n` in `P.struct M`. -/
theorem PowerStructure.relMap_iff {L : Language.{u, v}} {d : ℕ} (P : PowerStructure L d)
    (M : Type w) [L.Structure M] {n : ℕ} (r : P.lang.Relations n) (xs : Fin n → Fin d → M) :
    let _ := P.struct M
    Structure.RelMap r xs ↔ (xs ∘ Fin.cast r.2) ∈ P.primRel M r.1 :=
  Iff.rfl

/-- Parameter-free `n`-ary concepts `Conc_n(P)` of a power structure `P` over `M`
(Section 9.1, Remark 2.2). -/
@[expose] def PowerStructure.powConcN {L : Language.{u, v}} {d : ℕ} (P : PowerStructure L d)
    (M : Type w) [L.Structure M] (n : ℕ) : Set (Set (Fin n → Fin d → M)) :=
  let _ := P.struct M
  ConcN P.lang (Fin d → M) n

/-- Parameter-free concepts `Conc(P)` of a power structure `P` over `M`
(Section 9.1, Remark 2.2). -/
@[expose] def PowerStructure.powConc {L : Language.{u, v}} {d : ℕ} (P : PowerStructure L d)
    (M : Type w) [L.Structure M] : Set (Σ n : ℕ+, Set (Fin n.1 → Fin d → M)) :=
  let _ := P.struct M
  Conc P.lang (Fin d → M)

/-- Membership characterization for `PowerStructure.powConcN`. -/
@[simp]
theorem PowerStructure.mem_powConcN_iff {L : Language.{u, v}} {d : ℕ} (P : PowerStructure L d)
    (M : Type w) [L.Structure M] {n : ℕ} {R : Set (Fin n → Fin d → M)} :
    R ∈ P.powConcN M n ↔ let _ := P.struct M; R ∈ ConcN P.lang (Fin d → M) n :=
  Iff.rfl

/-- Membership characterization for `PowerStructure.powConc`. -/
@[simp]
theorem PowerStructure.mem_powConc_iff {L : Language.{u, v}} {d : ℕ} (P : PowerStructure L d)
    (M : Type w) [L.Structure M] {n : ℕ+} {R : Set (Fin n.1 → Fin d → M)} :
    ⟨n, R⟩ ∈ P.powConc M ↔ R ∈ P.powConcN M n.1 :=
  Iff.rfl

/-- The automorphism group `Aut(P(M))` of `P` over `M`, as a subgroup of
`Equiv.Perm (Fin d → M)`. -/
def PowerStructure.autSubgroup {L : Language.{u, v}} {d : ℕ} (P : PowerStructure L d)
    (M : Type w) [L.Structure M] : Subgroup (Equiv.Perm (Fin d → M)) where
  carrier :=
    let _ := P.struct M
    { π | ∃ α : (Fin d → M) ≃[P.lang] (Fin d → M), π = α.toEquiv }
  one_mem' :=
    let _ := P.struct M
    ⟨FirstOrder.Language.Equiv.refl P.lang (Fin d → M), rfl⟩
  mul_mem' := by
    let _ := P.struct M
    rintro π₁ π₂ ⟨α₁, rfl⟩ ⟨α₂, rfl⟩
    exact ⟨α₁.comp α₂, rfl⟩
  inv_mem' := by
    let _ := P.struct M
    rintro π ⟨α, rfl⟩
    exact ⟨α.symm, rfl⟩

/-- Membership characterization for `PowerStructure.autSubgroup`. -/
theorem PowerStructure.mem_autSubgroup_iff {L : Language.{u, v}} {d : ℕ}
    (P : PowerStructure L d) (M : Type w) [L.Structure M] (π : Equiv.Perm (Fin d → M)) :
    π ∈ P.autSubgroup M ↔
      let _ := P.struct M
      ∃ α : (Fin d → M) ≃[P.lang] (Fin d → M), π = α.toEquiv :=
  Iff.rfl

/-- The ultrapower extension `R^U ⊆ ((M^U)^d)^n` of an `n`-ary relation `R ⊆ (M^d)^n`,
transported along `ultrapowerCoordEquiv U : (M^d)^U ≃ (M^U)^d` (Sections 3.2 and 9.1). -/
@[expose] noncomputable def powRelExtension {d n : ℕ} {M : Type w} {I : Type z}
    (U : Ultrafilter I) (R : Set (Fin n → Fin d → M)) :
    Set (Fin n → Fin d → Ultrapower U M) :=
  { xs | ((ultrapowerCoordEquiv U).symm ∘ xs) ∈ Ultrapower.relExtension U R }

/-- Membership characterization for `powRelExtension`. -/
@[simp]
theorem mem_powRelExtension_iff {d n : ℕ} {M : Type w} {I : Type z} (U : Ultrafilter I)
    (R : Set (Fin n → Fin d → M)) (xs : Fin n → Fin d → Ultrapower U M) :
    xs ∈ powRelExtension U R ↔
      ((ultrapowerCoordEquiv U).symm ∘ xs) ∈ Ultrapower.relExtension U R :=
  Iff.rfl

/-- Transporting along `ultrapowerCoordEquiv U` identifies `Ultrapower.relExtension U R` with
`powRelExtension U R`. -/
theorem mem_powRelExtension_comp_ultrapowerCoordEquiv_iff {d n : ℕ} {M : Type w} {I : Type z}
    (U : Ultrafilter I) (R : Set (Fin n → Fin d → M))
    (xs : Fin n → Ultrapower U (Fin d → M)) :
    (ultrapowerCoordEquiv U ∘ xs) ∈ powRelExtension U R ↔
      xs ∈ Ultrapower.relExtension U R := by
  rw [mem_powRelExtension_iff]
  have hcomp : (ultrapowerCoordEquiv U).symm ∘ (ultrapowerCoordEquiv U ∘ xs) = xs := by
    ext k
    exact (ultrapowerCoordEquiv U).symm_apply_apply (xs k)
  rw [hcomp]

/-- If `R ⊆ (M^d)^n` is defined by `φ : L.Formula (Fin (n * d))`, then `powRelExtension U R`
is defined in `Ultrapower U M` by the same formula `φ` (Section 3.2 / Łoś's theorem). -/
theorem powRelExtension_eq_setOfPred_of_formula {L : Language.{u, v}} {d n : ℕ} {M : Type w}
    [L.Structure M] {I : Type z} (U : Ultrafilter I) (φ : L.Formula (Fin (n * d)))
    {R : Set (Fin n → Fin d → M)} (hR : ∀ xs : Fin n → Fin d → M, xs ∈ R ↔ φ.Realize (coordPack xs))
    (xs : Fin n → Fin d → Ultrapower U M) :
    xs ∈ powRelExtension U R ↔ φ.Realize (coordPack xs) := by
  have hset : (coordPackEquiv n d M) '' R =
      Set.ofPred (fun v : Fin (n * d) → M ↦ φ.Realize v) := by
    ext v
    change v ∈ (coordPackEquiv n d M) '' R ↔ φ.Realize v
    rw [mem_image_coordPackEquiv, hR, coordPack_coordUnpack]
  have hlos : coordPack xs ∈ Ultrapower.relExtension U ((coordPackEquiv n d M) '' R) ↔
      φ.Realize (coordPack xs) := by
    rw [hset, Ultrapower.relExtension_eq_setOfPred_of_formula U φ, Set.mem_ofPred_eq]
  rw [← hlos, mem_powRelExtension_iff]
  have hxs : ∀ m, ∃ f : I → Fin d → M,
      (f : Ultrapower U (Fin d → M)) = (ultrapowerCoordEquiv U).symm (xs m) :=
    fun m ↦ Quotient.inductionOn' ((ultrapowerCoordEquiv U).symm (xs m)) fun f ↦ ⟨f, rfl⟩
  choose f hf using hxs
  have hxs_eq : ∀ m j, xs m j = (fun a ↦ f m a j : Ultrapower U M) := fun m j ↦ by
    have h1 := congrFun (congrArg (ultrapowerCoordEquiv U) (hf m).symm) j
    simpa [Equiv.apply_symm_apply] using h1
  let gfn : Fin (n * d) → I → M := fun q a ↦
    f (finProdFinEquiv.symm q).1 a (finProdFinEquiv.symm q).2
  have hpack : coordPack xs = fun q ↦ (gfn q : Ultrapower U M) := by
    ext q
    rw [coordPack_apply, hxs_eq]
  have hcoe : coordPack xs ∈ Ultrapower.relExtension U ((coordPackEquiv n d M) '' R) ↔
      ∀ᶠ a in U, (fun q ↦ gfn q a) ∈ (coordPackEquiv n d M) '' R := by
    rw [hpack]
    exact Ultrapower.coe_mem_relExtension_iff U gfn
  rw [hcoe, Ultrapower.mem_relExtension_iff]
  constructor
  · rintro ⟨g, hg, hev⟩
    have hfg : ∀ m, ∀ᶠ a in U, f m a = g m a := fun m ↦
      Quotient.exact' ((hf m).trans (hg m).symm)
    have hall : ∀ᶠ a in U, ∀ m, f m a = g m a := Filter.eventually_all.mpr hfg
    exact Eventually.mono (hall.and hev) fun a ⟨hfa, hga⟩ ↦ by
      rw [mem_image_coordPackEquiv]
      have hcoord : (coordUnpack fun q ↦ gfn q a) = fun m ↦ g m a := by
        ext m j
        rw [coordUnpack_apply]
        dsimp only [gfn]
        rw [finProdFinEquiv.symm_apply_apply, hfa m]
      rwa [hcoord]
  · intro hev
    refine ⟨f, hf, ?_⟩
    exact Eventually.mono hev fun a ha ↦ by
      rw [mem_image_coordPackEquiv] at ha
      have hcoord : (coordUnpack fun q ↦ gfn q a) = fun m ↦ f m a := by
        ext m j
        rw [coordUnpack_apply]
        dsimp only [gfn]
        rw [finProdFinEquiv.symm_apply_apply]
      rwa [hcoord] at ha

/-- Each primitive relation of `P` in `Ultrapower U M` coincides with `powRelExtension` of its
interpretation in `M`. -/
theorem PowerStructure.mem_ultrapower_primRel_iff {L : Language.{u, v}} {d : ℕ}
    (P : PowerStructure L d) (M : Type w) [L.Structure M] {I : Type z} (U : Ultrafilter I)
    (i : Fin P.numPrims) (xs : Fin (P.arity i) → Fin d → Ultrapower U M) :
    xs ∈ P.primRel (Ultrapower U M) i ↔ xs ∈ powRelExtension U (P.primRel M i) :=
  (powRelExtension_eq_setOfPred_of_formula U (P.primFormula i)
    (fun ys ↦ P.mem_primRel_iff M i ys) xs).symm

/-- Canonical `P.lang`-isomorphism `P(M)^U ≃ P(M^U)` induced by `ultrapowerCoordEquiv U`
(Section 9.1). -/
noncomputable def PowerStructure.ultrapowerEquiv {L : Language.{u, v}} {d : ℕ}
    (P : PowerStructure L d) (M : Type w) [L.Structure M] {I : Type z} (U : Ultrafilter I) :
    let _ := P.struct M
    let _ : P.lang.Structure (Fin d → Ultrapower U M) := P.struct (Ultrapower U M)
    let _ : P.lang.Structure (Ultrapower U (Fin d → M)) := Ultraproduct.structure
    (Ultrapower U (Fin d → M)) ≃[P.lang] (Fin d → Ultrapower U M) :=
  let _ := P.struct M
  let _ : P.lang.Structure (Fin d → Ultrapower U M) := P.struct (Ultrapower U M)
  let _ : P.lang.Structure (Ultrapower U (Fin d → M)) := Ultraproduct.structure
  { toEquiv := ultrapowerCoordEquiv U
    map_fun' := fun {_} f _ ↦ PEmpty.elim f
    map_rel' := fun {n} r xs ↦ by
      rcases r with ⟨i, hi⟩
      subst hi
      have hxs : ∀ m, ∃ f : I → Fin d → M, (f : Ultrapower U (Fin d → M)) = xs m :=
        fun m ↦ Quotient.inductionOn' (xs m) fun f ↦ ⟨f, rfl⟩
      choose f hf using hxs
      have hxsf : xs = fun m ↦ (f m : Ultrapower U (Fin d → M)) :=
        funext fun m ↦ (hf m).symm
      have hlhs : ((ultrapowerCoordEquiv U).toFun ∘ xs ∘ Fin.cast rfl) ∈
          P.primRel (Ultrapower U M) i ↔
          xs ∈ Ultrapower.relExtension U (P.primRel M i) := by
        rw [P.mem_ultrapower_primRel_iff M U i]
        exact mem_powRelExtension_comp_ultrapowerCoordEquiv_iff U (P.primRel M i) xs
      have hrel : @Structure.RelMap P.lang (Ultrapower U (Fin d → M))
          Ultraproduct.structure (P.arity i) (P.primSymb i)
            (fun m ↦ (f m : Ultrapower U (Fin d → M))) ↔
          ∀ᶠ a in U, @Structure.RelMap P.lang (Fin d → M) (P.struct M) (P.arity i)
            (P.primSymb i) (fun m ↦ f m a) := by
        change (@Structure.RelMap P.lang
            (U.toFilter.Product fun _ ↦ (Fin d → M)) _ (P.arity i) (P.primSymb i)
            fun m ↦ (⟦fun a ↦ f m a⟧ : U.toFilter.Product fun _ ↦ (Fin d → M))) ↔ _
        exact relMap_quotient_mk' (U.toFilter.productSetoid fun _ ↦ (Fin d → M))
          (P.primSymb i) (fun m a ↦ f m a)
      have hcoe := Ultrapower.coe_mem_relExtension_iff U f (R := P.primRel M i)
      have hev : (∀ᶠ a in U, @Structure.RelMap P.lang (Fin d → M) (P.struct M) (P.arity i)
            (P.primSymb i) (fun m ↦ f m a)) ↔
          ∀ᶠ a in U, (fun m ↦ f m a) ∈ P.primRel M i :=
        eventually_congr (Eventually.of_forall fun a ↦
          P.relMap_primSymb M i (fun m ↦ f m a))
      have hrhs : @Structure.RelMap P.lang (Ultrapower U (Fin d → M))
          Ultraproduct.structure (P.arity i) (P.primSymb i) xs ↔
          xs ∈ Ultrapower.relExtension U (P.primRel M i) := by
        rw [hxsf]
        exact hrel.trans (hev.trans hcoe.symm)
      change ((ultrapowerCoordEquiv U).toFun ∘ xs ∘ Fin.cast rfl) ∈
          P.primRel (Ultrapower U M) i ↔ _
      exact hlhs.trans hrhs.symm }

end PowerStructureSection

section CodedSymmetrySpecSection

/-- Uniformly coded, parameter-free `L`-definable symmetry data `(D, θ)` on `M^d`
(Assumption 9.1). -/
structure CodedSymmetrySpec (L : Language.{u, v}) (d : ℕ) where
  /-- Dimension `m` of the parameter-code tuples `h ∈ M^m`. -/
  codeDim : ℕ
  /-- Parameter-free `L`-formula `D(h)` defining the set of admissible codes in `M^m`. -/
  codeDomFormula : L.Formula (Fin codeDim)
  /-- Parameter-free `L`-formula `θ(x, y, h)` defining the coded relation on `M^d × M^d`
  for `x, y ∈ M^d` and `h ∈ M^m`. -/
  graphFormula : L.Formula ((Fin d ⊕ Fin d) ⊕ Fin codeDim)

/-- The set `AdmissibleCodes spec M := { h : Fin spec.codeDim → M | D(h) }` of admissible codes
in `M` (Assumption 9.1). -/
@[expose] def CodedSymmetrySpec.AdmissibleCodes {L : Language.{u, v}} {d : ℕ}
    (spec : CodedSymmetrySpec L d) (M : Type w) [L.Structure M] :
    Set (Fin spec.codeDim → M) :=
  { h | spec.codeDomFormula.Realize h }

/-- Membership characterization for `CodedSymmetrySpec.AdmissibleCodes`. -/
@[simp]
theorem CodedSymmetrySpec.mem_admissibleCodes_iff {L : Language.{u, v}} {d : ℕ}
    (spec : CodedSymmetrySpec L d) (M : Type w) [L.Structure M]
    (h : Fin spec.codeDim → M) :
    h ∈ spec.AdmissibleCodes M ↔ spec.codeDomFormula.Realize h :=
  Iff.rfl

/-- The coded binary relation `θ(·, ·, h) ⊆ M^d × M^d` associated with code `h` in `M`
(Assumption 9.1). -/
@[expose] def CodedSymmetrySpec.CodedGraph {L : Language.{u, v}} {d : ℕ}
    (spec : CodedSymmetrySpec L d) (M : Type w) [L.Structure M]
    (h : Fin spec.codeDim → M) : Set ((Fin d → M) × (Fin d → M)) :=
  { p | spec.graphFormula.Realize (Sum.elim (Sum.elim p.1 p.2) h) }

/-- Membership characterization for `CodedSymmetrySpec.CodedGraph`. -/
@[simp]
theorem CodedSymmetrySpec.mem_codedGraph_iff {L : Language.{u, v}} {d : ℕ}
    (spec : CodedSymmetrySpec L d) (M : Type w) [L.Structure M]
    (h : Fin spec.codeDim → M) (x y : Fin d → M) :
    (x, y) ∈ spec.CodedGraph M h ↔
      spec.graphFormula.Realize (Sum.elim (Sum.elim x y) h) :=
  Iff.rfl

private def thetaAt {L : Language.{u, v}} {d : ℕ} (spec : CodedSymmetrySpec L d)
    {α : Type*} (fx fy : Fin d → α) (fh : Fin spec.codeDim → α) : L.Formula α :=
  spec.graphFormula.relabel (Sum.elim (Sum.elim fx fy) fh)

private theorem realize_thetaAt {L : Language.{u, v}} {d : ℕ}
    (spec : CodedSymmetrySpec L d) {M : Type w} [L.Structure M]
    {α : Type*} (fx fy : Fin d → α) (fh : Fin spec.codeDim → α) (env : α → M) :
    (thetaAt spec fx fy fh).Realize env ↔
      (env ∘ fx, env ∘ fy) ∈ spec.CodedGraph M (env ∘ fh) := by
  rw [thetaAt, Formula.realize_relabel, CodedSymmetrySpec.mem_codedGraph_iff]
  refine iff_of_eq (congrArg spec.graphFormula.Realize ?_)
  ext a
  rcases a with (i | j) | k <;> rfl

private def formulaAt {L : Language.{u, v}} {d n : ℕ}
    (φ : L.Formula (Fin (n * d))) {α : Type*} (fxs : Fin n → Fin d → α) : L.Formula α :=
  φ.relabel fun p : Fin (n * d) ↦
    let ij := finProdFinEquiv.symm p
    fxs ij.1 ij.2

private theorem realize_formulaAt {L : Language.{u, v}} {d n : ℕ}
    (φ : L.Formula (Fin (n * d))) {M : Type w} [L.Structure M]
    {α : Type*} (fxs : Fin n → Fin d → α) (env : α → M) :
    (formulaAt φ fxs).Realize env ↔
      φ.Realize (coordPack (fun i j ↦ env (fxs i j))) := by
  rw [formulaAt, Formula.realize_relabel]
  refine iff_of_eq (congrArg φ.Realize ?_)
  ext p
  simp [coordPack_apply]

private noncomputable def tupleEq (L : Language.{u, v}) {d : ℕ} {α : Type*}
    (fx fy : Fin d → α) : L.Formula α :=
  Formula.iInf fun j : Fin d ↦ (Term.var (fx j)).equal (Term.var (fy j))

private theorem realize_tupleEq {L : Language.{u, v}} {d : ℕ} {M : Type w} [L.Structure M]
    {α : Type*} (fx fy : Fin d → α) (env : α → M) :
    (tupleEq L fx fy).Realize env ↔ env ∘ fx = env ∘ fy := by
  simp [tupleEq, funext_iff]

/-- First-order `L`-sentence expressing Assumption 9.1 (1): for every admissible code `h`,
`θ(·, ·, h)` is the graph of a total bijection `M^d → M^d`. -/
noncomputable def CodedSymmetrySpec.graphBijSentence {L : Language.{u, v}} {d : ℕ}
    (spec : CodedSymmetrySpec L d) : L.Sentence :=
  let fwd : L.Formula (Empty ⊕ Fin spec.codeDim) :=
    ((thetaAt spec (Sum.inl ∘ Sum.inr) Sum.inr
      (Sum.inl ∘ Sum.inl ∘ Sum.inr)).iExsUnique (Fin d)).iAlls (Fin d)
  let bwd : L.Formula (Empty ⊕ Fin spec.codeDim) :=
    ((thetaAt spec Sum.inr (Sum.inl ∘ Sum.inr)
      (Sum.inl ∘ Sum.inl ∘ Sum.inr)).iExsUnique (Fin d)).iAlls (Fin d)
  ((spec.codeDomFormula.relabel Sum.inr).imp (fwd ⊓ bwd)).iAlls (Fin spec.codeDim)

/-- Realization equivalence for `CodedSymmetrySpec.graphBijSentence`. -/
theorem CodedSymmetrySpec.realize_graphBijSentence_iff {L : Language.{u, v}} {d : ℕ}
    (spec : CodedSymmetrySpec L d) (M : Type w) [L.Structure M] :
    M ⊨ spec.graphBijSentence ↔
      ∀ h ∈ spec.AdmissibleCodes M,
        (∀ x : Fin d → M, ∃! y : Fin d → M, (x, y) ∈ spec.CodedGraph M h) ∧
        (∀ y : Fin d → M, ∃! x : Fin d → M, (x, y) ∈ spec.CodedGraph M h) := by
  simp only [Sentence.Realize, CodedSymmetrySpec.graphBijSentence, Formula.realize_iAlls,
    Formula.realize_imp, Formula.realize_relabel, Formula.realize_inf,
    Formula.realize_iExsUnique, CodedSymmetrySpec.mem_admissibleCodes_iff]
  refine forall_congr' fun h ↦ imp_congr ?_ (and_congr ?_ ?_)
  · exact iff_of_eq (congrArg spec.codeDomFormula.Realize rfl)
  · refine forall_congr' fun x ↦ existsUnique_congr fun y ↦ ?_
    exact realize_thetaAt spec _ _ _ _
  · refine forall_congr' fun y ↦ existsUnique_congr fun x ↦ ?_
    exact realize_thetaAt spec _ _ _ _

/-- First-order `L`-sentence expressing that every coded map `f_h` (`h ∈ D`) preserves the
relation defined by `φ : L.Formula (Fin (n * d))` (Assumption 9.1 (2) and Lemma 9.3). -/
noncomputable def CodedSymmetrySpec.codedPreservesFormulaSentence {L : Language.{u, v}} {d : ℕ}
    (spec : CodedSymmetrySpec L d) (n : ℕ) (φ : L.Formula (Fin (n * d))) : L.Sentence :=
  let α₃ := ((Empty ⊕ Fin spec.codeDim) ⊕ (Fin n × Fin d)) ⊕ (Fin n × Fin d)
  let cond : L.Formula α₃ :=
    Formula.iInf fun j : Fin n ↦
      thetaAt spec (fun r ↦ Sum.inl (Sum.inr (j, r))) (fun r ↦ Sum.inr (j, r))
        (Sum.inl ∘ Sum.inl ∘ Sum.inr)
  let phiX : L.Formula α₃ := formulaAt φ (fun j r ↦ Sum.inl (Sum.inr (j, r)))
  let phiY : L.Formula α₃ := formulaAt φ (fun j r ↦ Sum.inr (j, r))
  let body := (((cond.imp (phiX.iff phiY)).iAlls (Fin n × Fin d)).iAlls (Fin n × Fin d))
  ((spec.codeDomFormula.relabel Sum.inr).imp body).iAlls (Fin spec.codeDim)

/-- Realization equivalence for `CodedSymmetrySpec.codedPreservesFormulaSentence`. -/
theorem CodedSymmetrySpec.realize_codedPreservesFormulaSentence_iff {L : Language.{u, v}} {d : ℕ}
    (spec : CodedSymmetrySpec L d) (M : Type w) [L.Structure M]
    (n : ℕ) (φ : L.Formula (Fin (n * d))) :
    M ⊨ spec.codedPreservesFormulaSentence n φ ↔
      ∀ h ∈ spec.AdmissibleCodes M,
        ∀ xs ys : Fin n → Fin d → M,
          (∀ j, (xs j, ys j) ∈ spec.CodedGraph M h) →
            (φ.Realize (coordPack xs) ↔ φ.Realize (coordPack ys)) := by
  simp only [Sentence.Realize, CodedSymmetrySpec.codedPreservesFormulaSentence,
    Formula.realize_iAlls, Formula.realize_imp, Formula.realize_relabel,
    Formula.realize_iInf, Formula.realize_iff, CodedSymmetrySpec.mem_admissibleCodes_iff]
  refine forall_congr' fun h ↦ imp_congr (iff_of_eq (congrArg spec.codeDomFormula.Realize rfl)) ?_
  let e : (Fin n × Fin d → M) ≃ (Fin n → Fin d → M) := Equiv.curry (Fin n) (Fin d) M
  refine e.forall_congr fun xs ↦ e.forall_congr fun ys ↦ ?_
  refine imp_congr (forall_congr' fun j ↦ ?_) (iff_congr ?_ ?_)
  · rw [realize_thetaAt spec (M := M)]
    rfl
  · rw [realize_formulaAt (M := M)]
    refine iff_of_eq (congrArg φ.Realize ?_)
    ext p
    simp [e]
  · rw [realize_formulaAt (M := M)]
    refine iff_of_eq (congrArg φ.Realize ?_)
    ext p
    simp [e]

/-- First-order `L`-sentence expressing that there exists an admissible code whose `θ`-graph is
the identity relation on `M^d` (Assumption 9.1 (3), identity). -/
noncomputable def CodedSymmetrySpec.idCodeSentence {L : Language.{u, v}} {d : ℕ}
    (spec : CodedSymmetrySpec L d) : L.Sentence :=
  let eqBody : L.Formula (Empty ⊕ Fin spec.codeDim) :=
    (((thetaAt spec (Sum.inl ∘ Sum.inr) Sum.inr (Sum.inl ∘ Sum.inl ∘ Sum.inr)).iff
      (tupleEq L (Sum.inl ∘ Sum.inr) Sum.inr)).iAlls (Fin d)).iAlls (Fin d)
  ((spec.codeDomFormula.relabel Sum.inr) ⊓ eqBody).iExs (Fin spec.codeDim)

/-- Realization equivalence for `CodedSymmetrySpec.idCodeSentence`. -/
theorem CodedSymmetrySpec.realize_idCodeSentence_iff {L : Language.{u, v}} {d : ℕ}
    (spec : CodedSymmetrySpec L d) (M : Type w) [L.Structure M] :
    M ⊨ spec.idCodeSentence ↔
      ∃ h ∈ spec.AdmissibleCodes M,
        ∀ x y : Fin d → M, (x, y) ∈ spec.CodedGraph M h ↔ x = y := by
  simp only [Sentence.Realize, CodedSymmetrySpec.idCodeSentence, Formula.realize_iExs,
    Formula.realize_inf, Formula.realize_relabel, Formula.realize_iAlls, Formula.realize_iff,
    CodedSymmetrySpec.mem_admissibleCodes_iff]
  refine exists_congr fun h ↦ and_congr (iff_of_eq (congrArg spec.codeDomFormula.Realize rfl)) ?_
  refine forall₂_congr fun x y ↦ iff_congr ?_ ?_
  · exact realize_thetaAt spec _ _ _ _
  · exact realize_tupleEq _ _ _

/-- First-order `L`-sentence expressing that admissible codes are closed under relational
composition of their `θ`-graphs (Assumption 9.1 (3), composition). -/
noncomputable def CodedSymmetrySpec.compCodeSentence {L : Language.{u, v}} {d : ℕ}
    (spec : CodedSymmetrySpec L d) : L.Sentence :=
  let α₅ := ((((Empty ⊕ Fin spec.codeDim) ⊕ Fin spec.codeDim) ⊕ Fin spec.codeDim) ⊕
    Fin d) ⊕ Fin d
  let h₁ : Fin spec.codeDim → α₅ ⊕ Fin d :=
    Sum.inl ∘ Sum.inl ∘ Sum.inl ∘ Sum.inl ∘ Sum.inl ∘ Sum.inr
  let h₂ : Fin spec.codeDim → α₅ ⊕ Fin d :=
    Sum.inl ∘ Sum.inl ∘ Sum.inl ∘ Sum.inl ∘ Sum.inr
  let x : Fin d → α₅ ⊕ Fin d := Sum.inl ∘ Sum.inl ∘ Sum.inr
  let z : Fin d → α₅ ⊕ Fin d := Sum.inl ∘ Sum.inr
  let y : Fin d → α₅ ⊕ Fin d := Sum.inr
  let lhs : L.Formula α₅ :=
    thetaAt spec (Sum.inl ∘ Sum.inr) Sum.inr (Sum.inl ∘ Sum.inl ∘ Sum.inr)
  let rhs : L.Formula α₅ :=
    ((thetaAt spec x y h₁) ⊓ (thetaAt spec y z h₂)).iExs (Fin d)
  let eqBody := ((lhs.iff rhs).iAlls (Fin d)).iAlls (Fin d)
  let exH₃ := ((spec.codeDomFormula.relabel Sum.inr) ⊓ eqBody).iExs (Fin spec.codeDim)
  let inner : L.Formula (Empty ⊕ Fin spec.codeDim) :=
    ((spec.codeDomFormula.relabel Sum.inr).imp exH₃).iAlls (Fin spec.codeDim)
  ((spec.codeDomFormula.relabel Sum.inr).imp inner).iAlls (Fin spec.codeDim)

/-- Realization equivalence for `CodedSymmetrySpec.compCodeSentence`. -/
theorem CodedSymmetrySpec.realize_compCodeSentence_iff {L : Language.{u, v}} {d : ℕ}
    (spec : CodedSymmetrySpec L d) (M : Type w) [L.Structure M] :
    M ⊨ spec.compCodeSentence ↔
      ∀ h₁ ∈ spec.AdmissibleCodes M, ∀ h₂ ∈ spec.AdmissibleCodes M,
        ∃ h₃ ∈ spec.AdmissibleCodes M,
          ∀ x z : Fin d → M,
            (x, z) ∈ spec.CodedGraph M h₃ ↔
              ∃ y : Fin d → M,
                (x, y) ∈ spec.CodedGraph M h₁ ∧ (y, z) ∈ spec.CodedGraph M h₂ := by
  simp only [Sentence.Realize, CodedSymmetrySpec.compCodeSentence, Formula.realize_iAlls,
    Formula.realize_imp, Formula.realize_inf, Formula.realize_relabel, Formula.realize_iExs,
    Formula.realize_iff, CodedSymmetrySpec.mem_admissibleCodes_iff]
  refine forall_congr' fun h₁ ↦ imp_congr (iff_of_eq rfl) ?_
  refine forall_congr' fun h₂ ↦ imp_congr (iff_of_eq rfl) ?_
  refine exists_congr fun h₃ ↦ and_congr (iff_of_eq rfl) ?_
  refine forall₂_congr fun x z ↦ iff_congr ?_ ?_
  · exact realize_thetaAt spec (M := M) _ _ _ _
  · refine exists_congr fun y ↦ and_congr ?_ ?_
    · exact realize_thetaAt spec (M := M) _ _ _ _
    · exact realize_thetaAt spec (M := M) _ _ _ _

/-- First-order `L`-sentence expressing that every admissible code has an admissible inverse code
whose `θ`-graph is the inverse graph (Assumption 9.1 (3), inverse). -/
noncomputable def CodedSymmetrySpec.invCodeSentence {L : Language.{u, v}} {d : ℕ}
    (spec : CodedSymmetrySpec L d) : L.Sentence :=
  let lhs := thetaAt spec (Sum.inl ∘ Sum.inr) Sum.inr (Sum.inl ∘ Sum.inl ∘ Sum.inr)
  let rhs := thetaAt spec Sum.inr (Sum.inl ∘ Sum.inr) (Sum.inl ∘ Sum.inl ∘ Sum.inl ∘ Sum.inr)
  let eqBody := ((lhs.iff rhs).iAlls (Fin d)).iAlls (Fin d)
  let exH' := ((spec.codeDomFormula.relabel Sum.inr) ⊓ eqBody).iExs (Fin spec.codeDim)
  ((spec.codeDomFormula.relabel Sum.inr).imp exH').iAlls (Fin spec.codeDim)

/-- Realization equivalence for `CodedSymmetrySpec.invCodeSentence`. -/
theorem CodedSymmetrySpec.realize_invCodeSentence_iff {L : Language.{u, v}} {d : ℕ}
    (spec : CodedSymmetrySpec L d) (M : Type w) [L.Structure M] :
    M ⊨ spec.invCodeSentence ↔
      ∀ h ∈ spec.AdmissibleCodes M,
        ∃ h' ∈ spec.AdmissibleCodes M,
          ∀ x y : Fin d → M, (x, y) ∈ spec.CodedGraph M h' ↔ (y, x) ∈ spec.CodedGraph M h := by
  simp only [Sentence.Realize, CodedSymmetrySpec.invCodeSentence, Formula.realize_iAlls,
    Formula.realize_imp, Formula.realize_relabel, Formula.realize_iExs, Formula.realize_inf,
    Formula.realize_iff, CodedSymmetrySpec.mem_admissibleCodes_iff]
  refine forall_congr' fun h ↦ imp_congr (iff_of_eq rfl) ?_
  refine exists_congr fun h' ↦ and_congr (iff_of_eq rfl) ?_
  refine forall₂_congr fun x y ↦ iff_congr ?_ ?_
  · exact realize_thetaAt spec _ _ _ _
  · exact realize_thetaAt spec _ _ _ _

/-- The finite list of parameter-free `L`-sentences formalizing Assumption 9.1 for `(spec, P)`. -/
noncomputable def CodedSymmetrySpec.ass91Sentences {L : Language.{u, v}} {d : ℕ}
    (spec : CodedSymmetrySpec L d) (P : PowerStructure L d) : List L.Sentence :=
  [spec.graphBijSentence, spec.idCodeSentence, spec.compCodeSentence, spec.invCodeSentence] ++
    List.ofFn (fun i : Fin P.numPrims ↦
      spec.codedPreservesFormulaSentence (P.arity i) (P.primFormula i))

/-- The first-order `L`-theory corresponding to `spec.ass91Sentences P` (Assumption 9.1). -/
noncomputable def CodedSymmetrySpec.ass91Theory {L : Language.{u, v}} {d : ℕ}
    (spec : CodedSymmetrySpec L d) (P : PowerStructure L d) : L.Theory :=
  { σ | σ ∈ spec.ass91Sentences P }

/-- Characterization of models of `CodedSymmetrySpec.ass91Theory`. -/
theorem CodedSymmetrySpec.model_ass91Theory_iff {L : Language.{u, v}} {d : ℕ}
    (spec : CodedSymmetrySpec L d) (P : PowerStructure L d) (M : Type w) [L.Structure M] :
    M ⊨ spec.ass91Theory P ↔
      (∀ h ∈ spec.AdmissibleCodes M,
        (∀ x : Fin d → M, ∃! y : Fin d → M, (x, y) ∈ spec.CodedGraph M h) ∧
        (∀ y : Fin d → M, ∃! x : Fin d → M, (x, y) ∈ spec.CodedGraph M h)) ∧
      (∀ (i : Fin P.numPrims), ∀ h ∈ spec.AdmissibleCodes M,
        ∀ xs ys : Fin (P.arity i) → Fin d → M,
        (∀ j, (xs j, ys j) ∈ spec.CodedGraph M h) →
          (xs ∈ P.primRel M i ↔ ys ∈ P.primRel M i)) ∧
      (∃ h ∈ spec.AdmissibleCodes M,
        ∀ x y : Fin d → M, (x, y) ∈ spec.CodedGraph M h ↔ x = y) ∧
      (∀ h₁ ∈ spec.AdmissibleCodes M, ∀ h₂ ∈ spec.AdmissibleCodes M,
        ∃ h₃ ∈ spec.AdmissibleCodes M,
          ∀ x z : Fin d → M,
            (x, z) ∈ spec.CodedGraph M h₃ ↔
              ∃ y : Fin d → M,
                (x, y) ∈ spec.CodedGraph M h₁ ∧ (y, z) ∈ spec.CodedGraph M h₂) ∧
      (∀ h ∈ spec.AdmissibleCodes M,
        ∃ h' ∈ spec.AdmissibleCodes M,
          ∀ x y : Fin d → M, (x, y) ∈ spec.CodedGraph M h' ↔ (y, x) ∈ spec.CodedGraph M h) := by
  rw [Theory.model_iff]
  simp only [CodedSymmetrySpec.ass91Theory, CodedSymmetrySpec.ass91Sentences, Set.mem_ofPred_eq,
    List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_ofFn]
  constructor
  · intro hAll
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · exact (spec.realize_graphBijSentence_iff M).mp (hAll _ (Or.inl (Or.inl rfl)))
    · intro i
      have hi := hAll _ (Or.inr ⟨i, rfl⟩)
      exact (spec.realize_codedPreservesFormulaSentence_iff M (P.arity i) (P.primFormula i)).mp hi
    · exact (spec.realize_idCodeSentence_iff M).mp (hAll _ (Or.inl (Or.inr (Or.inl rfl))))
    · exact (spec.realize_compCodeSentence_iff M).mp
        (hAll _ (Or.inl (Or.inr (Or.inr (Or.inl rfl)))))
    · exact (spec.realize_invCodeSentence_iff M).mp
        (hAll _ (Or.inl (Or.inr (Or.inr (Or.inr rfl)))))
  · rintro ⟨hBij, hPrim, hId, hComp, hInv⟩ σ hσ
    rcases hσ with (rfl | rfl | rfl | rfl) | ⟨i, rfl⟩
    · exact (spec.realize_graphBijSentence_iff M).mpr hBij
    · exact (spec.realize_idCodeSentence_iff M).mpr hId
    · exact (spec.realize_compCodeSentence_iff M).mpr hComp
    · exact (spec.realize_invCodeSentence_iff M).mpr hInv
    · exact (spec.realize_codedPreservesFormulaSentence_iff M (P.arity i) (P.primFormula i)).mpr
        (hPrim i)

/-- Elementary equivalence preserves `CodedSymmetrySpec.ass91Theory`. -/
theorem CodedSymmetrySpec.ass91Theory_of_elementarilyEquivalent {L : Language.{u, v}} {d : ℕ}
    (spec : CodedSymmetrySpec L d) (P : PowerStructure L d) {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] (hAss : M ⊨ spec.ass91Theory P) (hEq : M ≅[L] N) :
    N ⊨ spec.ass91Theory P := by
  have : M ⊨ spec.ass91Theory P := hAss
  exact hEq.theory_model

/-- Ultrapowers preserve `CodedSymmetrySpec.ass91Theory` (via Łoś's theorem). -/
theorem CodedSymmetrySpec.ass91Theory_ultrapower {L : Language.{u, v}} {d : ℕ}
    (spec : CodedSymmetrySpec L d) (P : PowerStructure L d) {M : Type w} [L.Structure M]
    (hAss : M ⊨ spec.ass91Theory P) {I : Type z} (U : Ultrafilter I) :
    Ultrapower U M ⊨ spec.ass91Theory P :=
  (Ultrapower.theory_model_iff U (spec.ass91Theory P)).mpr hAss

end CodedSymmetrySpecSection

section CodedSymmetryGroupAndTransfers

/-- Extracts the permutation `Equiv.Perm (Fin d → M)` coded by an admissible code `h` under
Assumption 9.1 (1). -/
noncomputable def CodedSymmetrySpec.codedEquiv {L : Language.{u, v}} {d : ℕ}
    (spec : CodedSymmetrySpec L d) {P : PowerStructure L d} {M : Type w} [L.Structure M]
    (hAss : M ⊨ spec.ass91Theory P) {h : Fin spec.codeDim → M}
    (hh : h ∈ spec.AdmissibleCodes M) : Equiv.Perm (Fin d → M) :=
  let hBij := ((spec.model_ass91Theory_iff P M).mp hAss).1 h hh
  { toFun := fun x ↦ Classical.choose (hBij.1 x).exists
    invFun := fun y ↦ Classical.choose (hBij.2 y).exists
    left_inv := fun x ↦ by
      have hx : (x, Classical.choose (hBij.1 x).exists) ∈ spec.CodedGraph M h :=
        Classical.choose_spec (hBij.1 x).exists
      have hy : (Classical.choose (hBij.2 (Classical.choose (hBij.1 x).exists)).exists,
          Classical.choose (hBij.1 x).exists) ∈ spec.CodedGraph M h :=
        Classical.choose_spec (hBij.2 _).exists
      exact (hBij.2 _).unique hy hx
    right_inv := fun y ↦ by
      have hy : (Classical.choose (hBij.2 y).exists, y) ∈ spec.CodedGraph M h :=
        Classical.choose_spec (hBij.2 y).exists
      have hx : (Classical.choose (hBij.2 y).exists,
          Classical.choose (hBij.1 (Classical.choose (hBij.2 y).exists)).exists) ∈
            spec.CodedGraph M h :=
        Classical.choose_spec (hBij.1 _).exists
      exact (hBij.1 _).unique hx hy }

/-- Graph characterization of `CodedSymmetrySpec.codedEquiv`. -/
theorem CodedSymmetrySpec.mem_codedGraph_iff_codedEquiv {L : Language.{u, v}} {d : ℕ}
    (spec : CodedSymmetrySpec L d) {P : PowerStructure L d} {M : Type w} [L.Structure M]
    (hAss : M ⊨ spec.ass91Theory P) {h : Fin spec.codeDim → M}
    (hh : h ∈ spec.AdmissibleCodes M) (x y : Fin d → M) :
    (x, y) ∈ spec.CodedGraph M h ↔ spec.codedEquiv hAss hh x = y := by
  have hBij := ((spec.model_ass91Theory_iff P M).mp hAss).1 h hh
  have hx : (x, spec.codedEquiv hAss hh x) ∈ spec.CodedGraph M h :=
    Classical.choose_spec (hBij.1 x).exists
  exact ⟨fun hxy ↦ ((hBij.1 x).unique hxy hx).symm, fun heq ↦ heq ▸ hx⟩

/-- The coded symmetry group `H(M) ≤ Equiv.Perm (Fin d → M)` generated by all admissible codes
in `M` under Assumption 9.1 (Section 9.1). -/
def codedSymGroup {L : Language.{u, v}} {d : ℕ}
    (spec : CodedSymmetrySpec L d) (P : PowerStructure L d) (M : Type w) [L.Structure M]
    (hAss : M ⊨ spec.ass91Theory P) : Subgroup (Equiv.Perm (Fin d → M)) where
  carrier :=
    { π | ∃ h ∈ spec.AdmissibleCodes M, ∀ x y : Fin d → M, (x, y) ∈ spec.CodedGraph M h ↔ π x = y }
  one_mem' := by
    obtain ⟨h, hh, hid⟩ := ((spec.model_ass91Theory_iff P M).mp hAss).2.2.1
    exact ⟨h, hh, fun x y ↦ hid x y⟩
  mul_mem' := by
    rintro π₁ π₂ ⟨h₁, hh₁, hg₁⟩ ⟨h₂, hh₂, hg₂⟩
    obtain ⟨h₃, hh₃, hcomp⟩ := ((spec.model_ass91Theory_iff P M).mp hAss).2.2.2.1 h₂ hh₂ h₁ hh₁
    refine ⟨h₃, hh₃, fun x z ↦ ?_⟩
    rw [hcomp x z]
    constructor
    · rintro ⟨y, hxy, hyz⟩
      have hy : π₂ x = y := (hg₂ x y).mp hxy
      have hz : π₁ y = z := (hg₁ y z).mp hyz
      change π₁ (π₂ x) = z
      rw [hy, hz]
    · intro hxz
      refine ⟨π₂ x, (hg₂ x (π₂ x)).mpr rfl, (hg₁ (π₂ x) z).mpr hxz⟩
  inv_mem' := by
    rintro π ⟨h, hh, hg⟩
    obtain ⟨h', hh', hinv⟩ := ((spec.model_ass91Theory_iff P M).mp hAss).2.2.2.2 h hh
    refine ⟨h', hh', fun x y ↦ ?_⟩
    rw [hinv x y, hg y x]
    exact ⟨fun hpyx ↦ by rw [← hpyx]; exact π.symm_apply_apply y,
      fun hpxy ↦ by rw [← hpxy]; exact π.apply_symm_apply x⟩

/-- Membership characterization for `codedSymGroup`. -/
theorem mem_codedSymGroup_iff {L : Language.{u, v}} {d : ℕ}
    (spec : CodedSymmetrySpec L d) (P : PowerStructure L d) (M : Type w) [L.Structure M]
    (hAss : M ⊨ spec.ass91Theory P) (π : Equiv.Perm (Fin d → M)) :
    π ∈ codedSymGroup spec P M hAss ↔
      ∃ h ∈ spec.AdmissibleCodes M, ∀ x y : Fin d → M, (x, y) ∈ spec.CodedGraph M h ↔ π x = y :=
  Iff.rfl

/-- Every permutation `codedEquiv hAss hh` coded by an admissible code belongs to
`codedSymGroup`. -/
theorem codedEquiv_mem_codedSymGroup {L : Language.{u, v}} {d : ℕ}
    (spec : CodedSymmetrySpec L d) (P : PowerStructure L d) (M : Type w) [L.Structure M]
    (hAss : M ⊨ spec.ass91Theory P) {h : Fin spec.codeDim → M}
    (hh : h ∈ spec.AdmissibleCodes M) :
    spec.codedEquiv hAss hh ∈ codedSymGroup spec P M hAss :=
  ⟨h, hh, spec.mem_codedGraph_iff_codedEquiv hAss hh⟩

/-- **Lemma 9.2 (base case)**: under Assumption 9.1, every coded symmetry belongs to
`Aut(P(M))`, i.e., `codedSymGroup spec P M hAss ≤ P.autSubgroup M`. -/
theorem codedSymGroup_le_aut {L : Language.{u, v}} {d : ℕ}
    (spec : CodedSymmetrySpec L d) (P : PowerStructure L d) (M : Type w) [L.Structure M]
    (hAss : M ⊨ spec.ass91Theory P) :
    codedSymGroup spec P M hAss ≤ P.autSubgroup M := by
  intro π hπ
  obtain ⟨h, hh, hg⟩ := (mem_codedSymGroup_iff spec P M hAss π).mp hπ
  have hPrim := ((spec.model_ass91Theory_iff P M).mp hAss).2.1
  let _ := P.struct M
  refine ⟨{
    toEquiv := π
    map_fun' := fun {_} f _ ↦ PEmpty.elim f
    map_rel' := fun {n} r xs ↦ by
      rcases r with ⟨i, hi⟩
      subst hi
      change (π ∘ xs) ∈ P.primRel M i ↔ xs ∈ P.primRel M i
      exact (hPrim i h hh xs (π ∘ xs) (fun j ↦ (hg (xs j) (π (xs j))).mpr rfl)).symm }, rfl⟩

/-- Explicit automorphism witness extraction for elements of `codedSymGroup`. -/
theorem codedSymGroup_mem_exists_equiv {L : Language.{u, v}} {d : ℕ}
    (spec : CodedSymmetrySpec L d) (P : PowerStructure L d) (M : Type w) [L.Structure M]
    (hAss : M ⊨ spec.ass91Theory P) {π : Equiv.Perm (Fin d → M)}
    (hπ : π ∈ codedSymGroup spec P M hAss) :
    let _ := P.struct M
    ∃ α : (Fin d → M) ≃[P.lang] (Fin d → M), π = α.toEquiv :=
  (P.mem_autSubgroup_iff M π).mp (codedSymGroup_le_aut spec P M hAss hπ)

/-- **Lemma 9.2 (elementary equivalence transfer)**: under Assumption 9.1, for every
`N ≅[L] M`, `H(N) ≤ Aut(P(N))`. -/
theorem codedSymGroup_le_aut_of_elementarilyEquivalent {L : Language.{u, v}} {d : ℕ}
    (spec : CodedSymmetrySpec L d) (P : PowerStructure L d) {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] (hAss : M ⊨ spec.ass91Theory P) (hEq : M ≅[L] N) :
    codedSymGroup spec P N (spec.ass91Theory_of_elementarilyEquivalent P hAss hEq) ≤
      P.autSubgroup N :=
  codedSymGroup_le_aut spec P N (spec.ass91Theory_of_elementarilyEquivalent P hAss hEq)

/-- **Lemma 9.2 (ultrapower specialization)**: under Assumption 9.1, for every ultrafilter `U`,
`H(M^U) ≤ Aut(P(M^U))`. -/
theorem codedSymGroup_ultrapower_le_aut {L : Language.{u, v}} {d : ℕ}
    (spec : CodedSymmetrySpec L d) (P : PowerStructure L d) (M : Type w) [L.Structure M]
    (hAss : M ⊨ spec.ass91Theory P) {I : Type z} (U : Ultrafilter I) :
    codedSymGroup spec P (Ultrapower U M) (spec.ass91Theory_ultrapower P hAss U) ≤
      P.autSubgroup (Ultrapower U M) :=
  codedSymGroup_le_aut spec P (Ultrapower U M) (spec.ass91Theory_ultrapower P hAss U)

/-- `Preserves H R` for a relation defined by `φ` coincides with the first-order sentence
`spec.codedPreservesFormulaSentence n φ` under Assumption 9.1. -/
theorem preserves_iff_realize_codedPreservesFormulaSentence {L : Language.{u, v}} {d : ℕ}
    (spec : CodedSymmetrySpec L d) (P : PowerStructure L d) (M : Type w) [L.Structure M]
    (hAss : M ⊨ spec.ass91Theory P) {n : ℕ} (φ : L.Formula (Fin (n * d)))
    {R : Set (Fin n → Fin d → M)}
    (hR : ∀ xs : Fin n → Fin d → M, xs ∈ R ↔ φ.Realize (coordPack xs)) :
    Preserves (codedSymGroup spec P M hAss) R ↔
      M ⊨ spec.codedPreservesFormulaSentence n φ := by
  rw [preserves_iff, spec.realize_codedPreservesFormulaSentence_iff M n φ]
  constructor
  · intro hPres h hh xs ys hgraph
    let π := spec.codedEquiv hAss hh
    have hπ : π ∈ codedSymGroup spec P M hAss :=
      codedEquiv_mem_codedSymGroup spec P M hAss hh
    have hys : ys = π ∘ xs := funext fun j ↦
      ((spec.mem_codedGraph_iff_codedEquiv hAss hh (xs j) (ys j)).mp (hgraph j)).symm
    rw [hys, ← hR xs, ← hR (π ∘ xs)]
    exact (hPres π hπ xs).symm
  · intro hSent π hπ xs
    obtain ⟨h, hh, hg⟩ := (mem_codedSymGroup_iff spec P M hAss π).mp hπ
    have hgraph : ∀ j, (xs j, (π ∘ xs) j) ∈ spec.CodedGraph M h := fun j ↦
      (hg (xs j) (π (xs j))).mpr rfl
    rw [hR (π ∘ xs), hR xs]
    exact (hSent h hh xs (π ∘ xs) hgraph).symm

/-- **Lemma 9.3 (Transfer of `H`-invariance to ultrapowers)**: under Assumption 9.1, if
`R ⊆ (M^d)^n` is parameter-free `L`-definable in `M` and preserved by `H(M)`, then for every
ultrafilter `U`, the induced relation `R^U` is preserved by `H(M^U)`. -/
theorem preserves_ultrapower_of_preserves {L : Language.{u, v}} {d : ℕ}
    (spec : CodedSymmetrySpec L d) (P : PowerStructure L d) (M : Type w) [L.Structure M]
    (hAss : M ⊨ spec.ass91Theory P) {n : ℕ} {R : Set (Fin n → Fin d → M)}
    (hRdef : IsBaseDefinable L M R) (hPres : Preserves (codedSymGroup spec P M hAss) R)
    {I : Type z} (U : Ultrafilter I) :
    Preserves (codedSymGroup spec P (Ultrapower U M) (spec.ass91Theory_ultrapower P hAss U))
      (powRelExtension U R) := by
  rw [isBaseDefinable_iff, Set.empty_definable_iff] at hRdef
  obtain ⟨φ, hφ⟩ := hRdef
  have hR : ∀ xs : Fin n → Fin d → M, xs ∈ R ↔ φ.Realize (coordPack xs) := fun xs ↦ by
    have hv := Set.ext_iff.mp hφ (coordPack xs)
    change coordPack xs ∈ (coordPackEquiv n d M) '' R ↔ φ.Realize (coordPack xs) at hv
    rwa [mem_image_coordPackEquiv, coordUnpack_coordPack] at hv
  have hSent : M ⊨ spec.codedPreservesFormulaSentence n φ :=
    (preserves_iff_realize_codedPreservesFormulaSentence spec P M hAss φ hR).mp hPres
  have hSentU : Ultrapower U M ⊨ spec.codedPreservesFormulaSentence n φ :=
    (Ultrapower.sentence_realize_iff U (spec.codedPreservesFormulaSentence n φ)).mpr hSent
  have hRU : ∀ xs : Fin n → Fin d → Ultrapower U M,
      xs ∈ powRelExtension U R ↔ φ.Realize (coordPack xs) :=
    fun xs ↦ powRelExtension_eq_setOfPred_of_formula U φ hR xs
  exact (preserves_iff_realize_codedPreservesFormulaSentence spec P (Ultrapower U M)
    (spec.ass91Theory_ultrapower P hAss U) φ hRU).mpr hSentU

end CodedSymmetryGroupAndTransfers

section FactorisationFaithfulnessAndErlangen

/-- **Definition 9.4 (`H`-factorisation faithfulness)**: assuming Assumption 9.1, `P` is
`H`-factorisation faithful over `M` if for every ultrafilter `U` on `I : Type w` and every
automorphism `α ∈ Aut(P(M^U))`, there exist `h ∈ H(M^U)` and `σ ∈ Aut_L(M^U)` such that
`α = h ∘ σ̃`, where `σ̃` acts componentwise on `(M^U)^d`. -/
def IsCodedFactorisationFaithful {L : Language.{u, v}} {d : ℕ}
    (spec : CodedSymmetrySpec L d) (P : PowerStructure L d) (M : Type w) [L.Structure M]
    (hAss : M ⊨ spec.ass91Theory P) : Prop :=
  ∀ {I : Type w} (U : Ultrafilter I)
    (α : let _ := P.struct (Ultrapower U M)
         (Fin d → Ultrapower U M) ≃[P.lang] (Fin d → Ultrapower U M)),
    ∃ h ∈ codedSymGroup spec P (Ultrapower U M) (spec.ass91Theory_ultrapower P hAss U),
    ∃ σ : Ultrapower U M ≃[L] Ultrapower U M,
      ∀ x : Fin d → Ultrapower U M, α x = h (σ ∘ x)

/-- Forward direction of Proposition 9.5: every concept `R ∈ P.powConcN M n` is preserved by
`codedSymGroup spec P M hAss` (under Assumption 9.1). -/
theorem preserves_codedSymGroup_of_mem_powConcN {L : Language.{u, v}} {d : ℕ}
    (spec : CodedSymmetrySpec L d) (P : PowerStructure L d) (M : Type w) [L.Structure M]
    (hAss : M ⊨ spec.ass91Theory P) {n : ℕ} {R : Set (Fin n → Fin d → M)}
    (hR : R ∈ P.powConcN M n) :
    Preserves (codedSymGroup spec P M hAss) R := by
  let _ := P.struct M
  intro π hπ
  obtain ⟨α, rfl⟩ := codedSymGroup_mem_exists_equiv spec P M hAss hπ
  exact aut_invariant_of_mem_concN hR α

/-- **Proposition 9.5 (Erlangen characterisation under coded `H`-factorisation faithfulness)**:
assuming Assumption 9.1 and that `P` is `H`-factorisation faithful over `M`, for every
parameter-free `L`-definable relation `R ⊆ (M^d)^n`,
`R ∈ Conc_n(P)` if and only if `R` is preserved by `H`. -/
theorem coded_erlangen_characterisation {L : Language.{u, v}} {d : ℕ}
    (spec : CodedSymmetrySpec L d) (P : PowerStructure L d) (M : Type w) [L.Structure M]
    (hAss : M ⊨ spec.ass91Theory P)
    (hFaith : IsCodedFactorisationFaithful spec P M hAss)
    {n : ℕ} {R : Set (Fin n → Fin d → M)} (hR : IsBaseDefinable L M R) :
    R ∈ P.powConcN M n ↔ Preserves (codedSymGroup spec P M hAss) R := by
  constructor
  · exact preserves_codedSymGroup_of_mem_powConcN spec P M hAss
  · intro hPres
    have hRdef := hR
    rw [isBaseDefinable_iff, Set.empty_definable_iff] at hRdef
    obtain ⟨φ, hφ⟩ := hRdef
    have hRφ : ∀ xs : Fin n → Fin d → M, xs ∈ R ↔ φ.Realize (coordPack xs) := fun xs ↦ by
      have hv := Set.ext_iff.mp hφ (coordPack xs)
      change coordPack xs ∈ (coordPackEquiv n d M) '' R ↔ φ.Realize (coordPack xs) at hv
      rwa [mem_image_coordPackEquiv, coordUnpack_coordPack] at hv
    let _ := P.struct M
    rw [P.mem_powConcN_iff, mem_concN_iff]
    refine PaperLib.FirstOrder.Language.empty_definable_of_forall_ultrapower_aut_invariant
      (L := P.lang) (M := Fin d → M) (R := R) fun {I} U α₀ x₀ ↦ ?_
    let _ : P.lang.Structure (Fin d → Ultrapower U M) := P.struct (Ultrapower U M)
    let e : Ultrapower U (Fin d → M) ≃[P.lang] (Fin d → Ultrapower U M) :=
      P.ultrapowerEquiv M U
    let α : (Fin d → Ultrapower U M) ≃[P.lang] (Fin d → Ultrapower U M) :=
      (e.comp α₀).comp e.symm
    obtain ⟨h, hh, σ, hfac⟩ := hFaith U α
    have hPresU : Preserves (codedSymGroup spec P (Ultrapower U M)
        (spec.ass91Theory_ultrapower P hAss U)) (powRelExtension U R) :=
      preserves_ultrapower_of_preserves spec P M hAss hR hPres U
    have hPresH := (preserves_iff _ _).mp hPresU h hh
    have hα_pres : ∀ xs : Fin n → Fin d → Ultrapower U M,
        (α ∘ xs) ∈ powRelExtension U R ↔ xs ∈ powRelExtension U R := fun xs ↦ by
      have hα_eq : α ∘ xs = h ∘ (fun k ↦ σ ∘ xs k) := by
        ext k j
        exact congrFun (hfac (xs k)) j
      rw [hα_eq, hPresH (fun k ↦ σ ∘ xs k)]
      rw [powRelExtension_eq_setOfPred_of_formula U φ hRφ,
        powRelExtension_eq_setOfPred_of_formula U φ hRφ]
      have hpack : coordPack (fun k ↦ σ ∘ xs k) = σ ∘ coordPack xs :=
        coordPack_comp_left σ xs
      rw [hpack]
      exact StrongHomClass.realize_formula σ φ
    have he1 : e ∘ (α₀ ∘ x₀) = α ∘ (e ∘ x₀) := by
      ext k j
      simp [α]
    have hcompat : ∀ y₀ : Fin n → Ultrapower U (Fin d → M),
        y₀ ∈ Ultrapower.relExtension U R ↔ (e ∘ y₀) ∈ powRelExtension U R := fun y₀ ↦
      (mem_powRelExtension_comp_ultrapowerCoordEquiv_iff U R y₀).symm
    rw [hcompat (α₀ ∘ x₀), hcompat x₀, he1]
    exact hα_pres (e ∘ x₀)

/-- `Conc(P)` (`n ≥ 1`) form of Proposition 9.5 (`coded_erlangen_characterisation`). -/
theorem coded_erlangen_characterisation_conc {L : Language.{u, v}} {d : ℕ}
    (spec : CodedSymmetrySpec L d) (P : PowerStructure L d) (M : Type w) [L.Structure M]
    (hAss : M ⊨ spec.ass91Theory P)
    (hFaith : IsCodedFactorisationFaithful spec P M hAss)
    {n : ℕ+} {R : Set (Fin n.1 → Fin d → M)} (hR : IsBaseDefinable L M R) :
    ⟨n, R⟩ ∈ P.powConc M ↔ Preserves (codedSymGroup spec P M hAss) R :=
  coded_erlangen_characterisation spec P M hAss hFaith hR

end FactorisationFaithfulnessAndErlangen

section NonVacuityWitness

/-- Concrete power structure `⟨Bool²; Q₀⟩` over `Language.empty` with `d = 2` and unary diagonal
predicate `Q₀(x) ↔ x₀ = x₁`. -/
@[expose, reducible] noncomputable def boolSwapPower : PowerStructure Language.empty 2 where
  numPrims := 1
  arity := fun _ ↦ 1
  primFormula := fun _ ↦
    (Term.var (finProdFinEquiv (0, 0))).equal (Term.var (finProdFinEquiv (0, 1)))

/-- Membership characterization for the sole primitive relation of `boolSwapPower`. -/
@[simp]
theorem boolSwapPower_mem_primRel_iff (M : Type w) [Language.empty.Structure M]
    (xs : Fin 1 → Fin 2 → M) :
    xs ∈ boolSwapPower.primRel M 0 ↔ xs 0 0 = xs 0 1 := by
  rw [PowerStructure.mem_primRel_iff]
  simp [boolSwapPower]

/-- Concrete uniformly coded symmetry specification on `M^2` in `Language.empty` with
`codeDim = 2`, `D = univ`, and `f_h = id` if `h₀ = h₁` else coordinate swap
`(x₀, x₁) ↦ (x₁, x₀)`. -/
@[expose, reducible] noncomputable def boolSwapSpec : CodedSymmetrySpec Language.empty 2 where
  codeDim := 2
  codeDomFormula := ⊤
  graphFormula :=
    let x : Fin 2 → (Fin 2 ⊕ Fin 2) ⊕ Fin 2 := Sum.inl ∘ Sum.inl
    let y : Fin 2 → (Fin 2 ⊕ Fin 2) ⊕ Fin 2 := Sum.inl ∘ Sum.inr
    let h : Fin 2 → (Fin 2 ⊕ Fin 2) ⊕ Fin 2 := Sum.inr
    let eqH : Language.empty.Formula _ := (Term.var (h 0)).equal (Term.var (h 1))
    let idCond : Language.empty.Formula _ :=
      (Term.var (x 0)).equal (Term.var (y 0)) ⊓ (Term.var (x 1)).equal (Term.var (y 1))
    let swapCond : Language.empty.Formula _ :=
      (Term.var (x 0)).equal (Term.var (y 1)) ⊓ (Term.var (x 1)).equal (Term.var (y 0))
    (eqH.imp idCond) ⊓ (eqH.not.imp swapCond)

private theorem boolSwapSpec_mem_admissibleCodes (M : Type w) [Language.empty.Structure M]
    (h : Fin 2 → M) :
    h ∈ boolSwapSpec.AdmissibleCodes M := by
  rw [CodedSymmetrySpec.mem_admissibleCodes_iff]
  simp [boolSwapSpec]

private theorem boolSwapSpec_mem_codedGraph_iff (M : Type w) [Language.empty.Structure M]
    (h x y : Fin 2 → M) :
    (x, y) ∈ boolSwapSpec.CodedGraph M h ↔
      (h 0 = h 1 → x 0 = y 0 ∧ x 1 = y 1) ∧ (h 0 ≠ h 1 → x 0 = y 1 ∧ x 1 = y 0) := by
  rw [CodedSymmetrySpec.mem_codedGraph_iff]
  simp [boolSwapSpec]

private theorem boolSwap_satisfies_ass91_of_nontrivial (M : Type w) [Language.empty.Structure M]
    [Nontrivial M] :
    M ⊨ boolSwapSpec.ass91Theory boolSwapPower := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne M
  have haa0 : (![a, a] : Fin 2 → M) 0 = (![a, a] : Fin 2 → M) 1 := rfl
  have hab0 : (![a, b] : Fin 2 → M) 0 ≠ (![a, b] : Fin 2 → M) 1 := hab
  rw [boolSwapSpec.model_ass91Theory_iff boolSwapPower M]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro h _
    by_cases hh : h 0 = h 1
    · refine ⟨fun x ↦ ⟨x, ?_, ?_⟩, fun y ↦ ⟨y, ?_, ?_⟩⟩
      · dsimp only
        rw [boolSwapSpec_mem_codedGraph_iff]
        exact ⟨fun _ ↦ ⟨rfl, rfl⟩, fun hne ↦ absurd hh hne⟩
      · intro y hy
        rw [boolSwapSpec_mem_codedGraph_iff] at hy
        have hxy := hy.1 hh
        ext j; fin_cases j <;> simp [hxy.1, hxy.2]
      · dsimp only
        rw [boolSwapSpec_mem_codedGraph_iff]
        exact ⟨fun _ ↦ ⟨rfl, rfl⟩, fun hne ↦ absurd hh hne⟩
      · intro x hx
        rw [boolSwapSpec_mem_codedGraph_iff] at hx
        have hxy := hx.1 hh
        ext j; fin_cases j <;> simp [hxy.1, hxy.2]
    · refine ⟨fun x ↦ ⟨![x 1, x 0], ?_, ?_⟩, fun y ↦ ⟨![y 1, y 0], ?_, ?_⟩⟩
      · dsimp only
        rw [boolSwapSpec_mem_codedGraph_iff]
        exact ⟨fun heq ↦ absurd heq hh, fun _ ↦ ⟨rfl, rfl⟩⟩
      · intro y hy
        rw [boolSwapSpec_mem_codedGraph_iff] at hy
        have hxy := hy.2 hh
        ext j; fin_cases j <;> simp [hxy.1, hxy.2]
      · dsimp only
        rw [boolSwapSpec_mem_codedGraph_iff]
        exact ⟨fun heq ↦ absurd heq hh, fun _ ↦ ⟨rfl, rfl⟩⟩
      · intro x hx
        rw [boolSwapSpec_mem_codedGraph_iff] at hx
        have hxy := hx.2 hh
        ext j; fin_cases j <;> simp [hxy.1, hxy.2]
  · intro i h _ xs ys hgraph
    fin_cases i
    have hg := hgraph 0
    rw [boolSwapSpec_mem_codedGraph_iff] at hg
    rw [PowerStructure.mem_primRel_iff, PowerStructure.mem_primRel_iff]
    simp only [boolSwapPower, Formula.realize_equal, Term.realize_var, coordPack_finProd]
    by_cases hh : h 0 = h 1
    · have hxy := hg.1 hh
      rw [hxy.1, hxy.2]
    · have hxy := hg.2 hh
      rw [← hxy.1, ← hxy.2, eq_comm]
  · refine ⟨![a, a], boolSwapSpec_mem_admissibleCodes M _, fun x y ↦ ?_⟩
    rw [boolSwapSpec_mem_codedGraph_iff]
    simp only [haa0, forall_true_left, ne_eq, not_true_eq_false, IsEmpty.forall_iff, and_true]
    exact ⟨fun ⟨h0, h1⟩ ↦ funext fun j ↦ by fin_cases j <;> assumption,
      fun hxy ↦ ⟨congrFun hxy 0, congrFun hxy 1⟩⟩
  · intro h₁ _ h₂ _
    by_cases hh₁ : h₁ 0 = h₁ 1 <;> by_cases hh₂ : h₂ 0 = h₂ 1
    · refine ⟨![a, a], boolSwapSpec_mem_admissibleCodes M _, fun x z ↦ ?_⟩
      rw [boolSwapSpec_mem_codedGraph_iff]
      simp only [haa0, forall_true_left, ne_eq, not_true_eq_false, IsEmpty.forall_iff, and_true]
      constructor
      · rintro ⟨h0, h1⟩
        refine ⟨x, ?_, ?_⟩
        · rw [boolSwapSpec_mem_codedGraph_iff]
          exact ⟨fun _ ↦ ⟨rfl, rfl⟩, fun hne ↦ absurd hh₁ hne⟩
        · rw [boolSwapSpec_mem_codedGraph_iff]
          exact ⟨fun _ ↦ ⟨h0, h1⟩, fun hne ↦ absurd hh₂ hne⟩
      · rintro ⟨y, hxy, hyz⟩
        rw [boolSwapSpec_mem_codedGraph_iff] at hxy hyz
        exact ⟨(hxy.1 hh₁).1.trans (hyz.1 hh₂).1, (hxy.1 hh₁).2.trans (hyz.1 hh₂).2⟩
    · refine ⟨![a, b], boolSwapSpec_mem_admissibleCodes M _, fun x z ↦ ?_⟩
      rw [boolSwapSpec_mem_codedGraph_iff]
      simp only [hab0, IsEmpty.forall_iff, true_and, ne_eq, not_false_eq_true, forall_true_left]
      constructor
      · rintro ⟨h0, h1⟩
        refine ⟨x, ?_, ?_⟩
        · rw [boolSwapSpec_mem_codedGraph_iff]
          exact ⟨fun _ ↦ ⟨rfl, rfl⟩, fun hne ↦ absurd hh₁ hne⟩
        · rw [boolSwapSpec_mem_codedGraph_iff]
          exact ⟨fun heq ↦ absurd heq hh₂, fun _ ↦ ⟨h0, h1⟩⟩
      · rintro ⟨y, hxy, hyz⟩
        rw [boolSwapSpec_mem_codedGraph_iff] at hxy hyz
        exact ⟨(hxy.1 hh₁).1.trans (hyz.2 hh₂).1, (hxy.1 hh₁).2.trans (hyz.2 hh₂).2⟩
    · refine ⟨![a, b], boolSwapSpec_mem_admissibleCodes M _, fun x z ↦ ?_⟩
      rw [boolSwapSpec_mem_codedGraph_iff]
      simp only [hab0, IsEmpty.forall_iff, true_and, ne_eq, not_false_eq_true, forall_true_left]
      constructor
      · rintro ⟨h0, h1⟩
        refine ⟨![x 1, x 0], ?_, ?_⟩
        · rw [boolSwapSpec_mem_codedGraph_iff]
          exact ⟨fun heq ↦ absurd heq hh₁, fun _ ↦ ⟨rfl, rfl⟩⟩
        · rw [boolSwapSpec_mem_codedGraph_iff]
          exact ⟨fun _ ↦ ⟨h1, h0⟩, fun hne ↦ absurd hh₂ hne⟩
      · rintro ⟨y, hxy, hyz⟩
        rw [boolSwapSpec_mem_codedGraph_iff] at hxy hyz
        exact ⟨(hxy.2 hh₁).1.trans (hyz.1 hh₂).2, (hxy.2 hh₁).2.trans (hyz.1 hh₂).1⟩
    · refine ⟨![a, a], boolSwapSpec_mem_admissibleCodes M _, fun x z ↦ ?_⟩
      rw [boolSwapSpec_mem_codedGraph_iff]
      simp only [haa0, forall_true_left, ne_eq, not_true_eq_false, IsEmpty.forall_iff, and_true]
      constructor
      · rintro ⟨h0, h1⟩
        refine ⟨![x 1, x 0], ?_, ?_⟩
        · rw [boolSwapSpec_mem_codedGraph_iff]
          exact ⟨fun heq ↦ absurd heq hh₁, fun _ ↦ ⟨rfl, rfl⟩⟩
        · rw [boolSwapSpec_mem_codedGraph_iff]
          exact ⟨fun heq ↦ absurd heq hh₂, fun _ ↦ ⟨h1, h0⟩⟩
      · rintro ⟨y, hxy, hyz⟩
        rw [boolSwapSpec_mem_codedGraph_iff] at hxy hyz
        exact ⟨(hxy.2 hh₁).1.trans (hyz.2 hh₂).2, (hxy.2 hh₁).2.trans (hyz.2 hh₂).1⟩
  · intro h _
    refine ⟨h, boolSwapSpec_mem_admissibleCodes M _, fun x y ↦ ?_⟩
    rw [boolSwapSpec_mem_codedGraph_iff, boolSwapSpec_mem_codedGraph_iff]
    by_cases hh : h 0 = h 1
    · simp [hh, eq_comm]
    · simp [hh, eq_comm, and_comm]

/-- Concrete satisfaction of Assumption 9.1 for `(boolSwapSpec, boolSwapPower)` on `Bool`. -/
theorem boolSwap_satisfies_ass91 :
    let _ := Language.emptyStructure (M := Bool)
    Bool ⊨ boolSwapSpec.ass91Theory boolSwapPower :=
  let _ := Language.emptyStructure (M := Bool)
  boolSwap_satisfies_ass91_of_nontrivial Bool

private theorem ultrapower_bool_eq_const {I : Type} (U : Ultrafilter I)
    (q : Ultrapower U Bool) :
    q = Ultrapower.const U false ∨ q = Ultrapower.const U true := by
  refine Quotient.inductionOn' q fun f ↦ ?_
  have huniv : ({i : I | f i = false} ∪ {i : I | f i = true}) ∈ U := by
    have heq : {i : I | f i = false} ∪ {i : I | f i = true} = Set.univ := by
      ext i
      cases f i <;> simp
    rw [heq]
    exact U.univ_mem
  rcases U.union_mem_iff.mp huniv with hf | ht
  · exact Or.inl (Quotient.sound' hf)
  · exact Or.inr (Quotient.sound' ht)

/-- Concrete proof of `IsCodedFactorisationFaithful` (Definition 9.4) for
`(boolSwapSpec, boolSwapPower)` over `Bool`. -/
theorem boolSwap_isCodedFactorisationFaithful :
    let _ := Language.emptyStructure (M := Bool)
    IsCodedFactorisationFaithful boolSwapSpec boolSwapPower Bool boolSwap_satisfies_ass91 := by
  intro _ I U α
  classical
  let a : Ultrapower U Bool := Ultrapower.const U false
  let b : Ultrapower U Bool := Ultrapower.const U true
  have hab : a ≠ b := fun h ↦ Bool.false_ne_true (Ultrapower.const_injective U h)
  let _ := boolSwapPower.struct (Ultrapower U Bool)
  let hAssU := boolSwapSpec.ass91Theory_ultrapower boolSwapPower boolSwap_satisfies_ass91 U
  have hQ : ∀ x : Fin 2 → Ultrapower U Bool,
      α x 0 = α x 1 ↔ x 0 = x 1 := fun x ↦ by
    have hmap := α.map_rel (boolSwapPower.primSymb 0) ![x]
    change (⇑α ∘ ![x]) ∈ boolSwapPower.primRel (Ultrapower U Bool) 0 ↔
      ![x] ∈ boolSwapPower.primRel (Ultrapower U Bool) 0 at hmap
    rw [PowerStructure.mem_primRel_iff, PowerStructure.mem_primRel_iff] at hmap
    simpa [boolSwapPower] using hmap
  have hdiag_img : ∀ x : Fin 2 → Ultrapower U Bool,
      x 0 = x 1 → α x = ![a, a] ∨ α x = ![b, b] := fun x hx ↦ by
    have hax : α x 0 = α x 1 := (hQ x).mpr hx
    rcases ultrapower_bool_eq_const U (α x 0) with ha0 | hb0
    · left; ext j; fin_cases j
      · exact ha0
      · exact hax.symm.trans ha0
    · right; ext j; fin_cases j
      · exact hb0
      · exact hax.symm.trans hb0
  have hoff_img : ∀ x : Fin 2 → Ultrapower U Bool,
      x 0 ≠ x 1 → α x = ![a, b] ∨ α x = ![b, a] := fun x hx ↦ by
    have hax : α x 0 ≠ α x 1 := fun heq ↦ hx ((hQ x).mp heq)
    rcases ultrapower_bool_eq_const U (α x 0) with ha0 | hb0
    · left
      rcases ultrapower_bool_eq_const U (α x 1) with ha1 | hb1
      · exact False.elim (hax (ha0.trans ha1.symm))
      · ext j; fin_cases j
        · exact ha0
        · exact hb1
    · right
      rcases ultrapower_bool_eq_const U (α x 1) with ha1 | hb1
      · ext j; fin_cases j
        · exact hb0
        · exact ha1
      · exact False.elim (hax (hb0.trans hb1.symm))
  have hσ_mem : ∀ x : Fin 2 → Ultrapower U Bool,
      x = ![a, a] ∨ x = ![b, b] ∨ x = ![a, b] ∨ x = ![b, a] := fun x ↦ by
    rcases ultrapower_bool_eq_const U (x 0) with h0 | h0 <;>
      rcases ultrapower_bool_eq_const U (x 1) with h1 | h1
    · left; ext j; fin_cases j <;> assumption
    · right; right; left; ext j; fin_cases j <;> assumption
    · right; right; right; ext j; fin_cases j <;> assumption
    · right; left; ext j; fin_cases j <;> assumption
  have hbb_ne_aa : α ![a, a] ≠ α ![b, b] := fun heq ↦ by
    have h0 := congrFun (α.injective heq) 0
    exact hab (by simpa using h0)
  have hba_ne_ab : α ![a, b] ≠ α ![b, a] := fun heq ↦ by
    have h0 := congrFun (α.injective heq) 0
    exact hab (by simpa using h0)
  let τFun : Ultrapower U Bool → Ultrapower U Bool :=
    fun q ↦ if q = a then b else a
  have hτInv : Function.Involutive τFun := fun q ↦ by
    have hqa : q = a ∨ q = b := ultrapower_bool_eq_const U q
    rcases hqa with rfl | rfl <;> simp [τFun, hab.symm]
  let τ : Ultrapower U Bool ≃[Language.empty] Ultrapower U Bool :=
    { toEquiv := hτInv.toPerm τFun
      map_fun' := fun f _ ↦ Empty.elim f
      map_rel' := fun r _ ↦ Empty.elim r }
  let idCode := boolSwapSpec.codedEquiv hAssU (boolSwapSpec_mem_admissibleCodes _ ![a, a])
  let swapCode := boolSwapSpec.codedEquiv hAssU (boolSwapSpec_mem_admissibleCodes _ ![a, b])
  have hid_mem := codedEquiv_mem_codedSymGroup boolSwapSpec boolSwapPower _ hAssU
    (boolSwapSpec_mem_admissibleCodes _ ![a, a])
  have hswap_mem := codedEquiv_mem_codedSymGroup boolSwapSpec boolSwapPower _ hAssU
    (boolSwapSpec_mem_admissibleCodes _ ![a, b])
  have hid_apply : ∀ y : Fin 2 → Ultrapower U Bool, idCode y = y := fun y ↦ by
    have hg := (boolSwapSpec.mem_codedGraph_iff_codedEquiv hAssU
      (boolSwapSpec_mem_admissibleCodes _ ![a, a]) y (idCode y)).mpr rfl
    rw [boolSwapSpec_mem_codedGraph_iff] at hg
    have hy := hg.1 rfl
    ext j; fin_cases j
    · exact hy.1.symm
    · exact hy.2.symm
  have hswap_apply : ∀ y : Fin 2 → Ultrapower U Bool, swapCode y = ![y 1, y 0] := fun y ↦ by
    have hg := (boolSwapSpec.mem_codedGraph_iff_codedEquiv hAssU
      (boolSwapSpec_mem_admissibleCodes _ ![a, b]) y (swapCode y)).mpr rfl
    rw [boolSwapSpec_mem_codedGraph_iff] at hg
    have hy := hg.2 hab
    ext j; fin_cases j
    · exact hy.2.symm
    · exact hy.1.symm
  rcases hdiag_img ![a, a] rfl with haa | haa <;>
    rcases hoff_img ![a, b] hab with hab_img | hab_img
  · refine ⟨idCode, hid_mem, FirstOrder.Language.Equiv.refl _ _, fun x ↦ ?_⟩
    rcases hσ_mem x with rfl | rfl | rfl | rfl
    · rw [haa, hid_apply]; rfl
    · rcases hdiag_img ![b, b] rfl with hbb | hbb
      · exact False.elim (hbb_ne_aa (haa.trans hbb.symm))
      · rw [hbb, hid_apply]; rfl
    · rw [hab_img, hid_apply]; rfl
    · rcases hoff_img ![b, a] hab.symm with hba | hba
      · exact False.elim (hba_ne_ab (hab_img.trans hba.symm))
      · rw [hba, hid_apply]; rfl
  · refine ⟨swapCode, hswap_mem, FirstOrder.Language.Equiv.refl _ _, fun x ↦ ?_⟩
    rcases hσ_mem x with rfl | rfl | rfl | rfl
    · rw [haa, hswap_apply]; ext j; fin_cases j <;> rfl
    · rcases hdiag_img ![b, b] rfl with hbb | hbb
      · exact False.elim (hbb_ne_aa (haa.trans hbb.symm))
      · rw [hbb, hswap_apply]; ext j; fin_cases j <;> rfl
    · rw [hab_img, hswap_apply]; ext j; fin_cases j <;> rfl
    · rcases hoff_img ![b, a] hab.symm with hba | hba
      · rw [hba, hswap_apply]; ext j; fin_cases j <;> rfl
      · exact False.elim (hba_ne_ab (hab_img.trans hba.symm))
  · refine ⟨swapCode, hswap_mem, τ, fun x ↦ ?_⟩
    have hτa : τ a = b := by change τFun a = b; simp [τFun]
    have hτb : τ b = a := by change τFun b = a; simp [τFun, hab.symm]
    rcases hσ_mem x with rfl | rfl | rfl | rfl
    · rw [haa, hswap_apply]; ext j; fin_cases j <;> simp [hτa]
    · rcases hdiag_img ![b, b] rfl with hbb | hbb
      · rw [hbb, hswap_apply]; ext j; fin_cases j <;> simp [hτb]
      · exact False.elim (hbb_ne_aa (haa.trans hbb.symm))
    · rw [hab_img, hswap_apply]; ext j; fin_cases j
      · simp [hτb]
      · simp [hτa]
    · rcases hoff_img ![b, a] hab.symm with hba | hba
      · exact False.elim (hba_ne_ab (hab_img.trans hba.symm))
      · rw [hba, hswap_apply]; ext j; fin_cases j
        · simp [hτa]
        · simp [hτb]
  · refine ⟨idCode, hid_mem, τ, fun x ↦ ?_⟩
    have hτa : τ a = b := by change τFun a = b; simp [τFun]
    have hτb : τ b = a := by change τFun b = a; simp [τFun, hab.symm]
    rcases hσ_mem x with rfl | rfl | rfl | rfl
    · rw [haa, hid_apply]; ext j; fin_cases j <;> simp [hτa]
    · rcases hdiag_img ![b, b] rfl with hbb | hbb
      · rw [hbb, hid_apply]; ext j; fin_cases j <;> simp [hτb]
      · exact False.elim (hbb_ne_aa (haa.trans hbb.symm))
    · rw [hab_img, hid_apply]; ext j; fin_cases j
      · simp [hτa]
      · simp [hτb]
    · rcases hoff_img ![b, a] hab.symm with hba | hba
      · rw [hba, hid_apply]; ext j; fin_cases j
        · simp [hτb]
        · simp [hτa]
      · exact False.elim (hba_ne_ab (hab_img.trans hba.symm))

/-- Instantiation of Proposition 9.5 on the non-vacuous witness `(boolSwapSpec, boolSwapPower)`
over `Bool`. -/
theorem boolSwap_erlangen {n : ℕ} {R : Set (Fin n → Fin 2 → Bool)}
    (hR : let _ := Language.emptyStructure (M := Bool); IsBaseDefinable Language.empty Bool R) :
    let _ := Language.emptyStructure (M := Bool)
    R ∈ boolSwapPower.powConcN Bool n ↔
      Preserves (codedSymGroup boolSwapSpec boolSwapPower Bool boolSwap_satisfies_ass91) R :=
  let _ := Language.emptyStructure (M := Bool)
  coded_erlangen_characterisation boolSwapSpec boolSwapPower Bool boolSwap_satisfies_ass91
    boolSwap_isCodedFactorisationFaithful hR

/-- Concrete separation on `Bool^2`: the off-diagonal unary relation `{ x | x₀ ≠ x₁ }` is a
concept of `boolSwapPower`, whereas the asymmetric binary relation `{ (x, y) | x₀ = y₁ }` is not
preserved by `H` and therefore is not a concept of `boolSwapPower`. -/
theorem boolSwap_witness_separation :
    let _ := Language.emptyStructure (M := Bool)
    ({xs : Fin 1 → Fin 2 → Bool | xs 0 0 ≠ xs 0 1} ∈ boolSwapPower.powConcN Bool 1) ∧
    ({xs : Fin 2 → Fin 2 → Bool | xs 0 0 = xs 1 1} ∉ boolSwapPower.powConcN Bool 2) := by
  let _ := Language.emptyStructure (M := Bool)
  constructor
  · have hdef : IsBaseDefinable Language.empty Bool
        {xs : Fin 1 → Fin 2 → Bool | xs 0 0 ≠ xs 0 1} := by
      rw [isBaseDefinable_iff, Set.empty_definable_iff]
      refine ⟨((Term.var (finProdFinEquiv (0, 0))).equal
        (Term.var (finProdFinEquiv (0, 1)))).not, ?_⟩
      ext v
      rw [mem_image_coordPackEquiv]
      simp
    have he := boolSwap_erlangen hdef
    dsimp only at he
    rw [he, preserves_iff]
    intro π hπ xs
    obtain ⟨h, _, hg⟩ := (mem_codedSymGroup_iff boolSwapSpec boolSwapPower Bool
      boolSwap_satisfies_ass91 π).mp hπ
    have h0 := (hg (xs 0) (π (xs 0))).mpr rfl
    rw [boolSwapSpec_mem_codedGraph_iff] at h0
    by_cases hh : h 0 = h 1
    · have hy := h0.1 hh
      simp [hy.1, hy.2]
    · have hy := h0.2 hh
      simp [← hy.1, ← hy.2, ne_comm]
  · have hdef : IsBaseDefinable Language.empty Bool
        {xs : Fin 2 → Fin 2 → Bool | xs 0 0 = xs 1 1} := by
      rw [isBaseDefinable_iff, Set.empty_definable_iff]
      refine ⟨(Term.var (finProdFinEquiv (0, 0))).equal
        (Term.var (finProdFinEquiv (1, 1))), ?_⟩
      ext v
      rw [mem_image_coordPackEquiv]
      simp
    have he := boolSwap_erlangen hdef
    dsimp only at he
    rw [he, preserves_iff]
    intro hPres
    let swapPerm := boolSwapSpec.codedEquiv boolSwap_satisfies_ass91
      (boolSwapSpec_mem_admissibleCodes Bool ![false, true])
    have hswap_mem := codedEquiv_mem_codedSymGroup boolSwapSpec boolSwapPower Bool
      boolSwap_satisfies_ass91 (boolSwapSpec_mem_admissibleCodes Bool ![false, true])
    let xs : Fin 2 → Fin 2 → Bool := ![ ![false, false], ![true, false] ]
    have hxs : xs ∈ {xs : Fin 2 → Fin 2 → Bool | xs 0 0 = xs 1 1} := by simp [xs]
    have hpxs := (hPres swapPerm hswap_mem xs).mpr hxs
    have hg0 := (boolSwapSpec.mem_codedGraph_iff_codedEquiv boolSwap_satisfies_ass91
      (boolSwapSpec_mem_admissibleCodes Bool ![false, true]) (xs 0) (swapPerm (xs 0))).mpr rfl
    have hg1 := (boolSwapSpec.mem_codedGraph_iff_codedEquiv boolSwap_satisfies_ass91
      (boolSwapSpec_mem_admissibleCodes Bool ![false, true]) (xs 1) (swapPerm (xs 1))).mpr rfl
    rw [boolSwapSpec_mem_codedGraph_iff] at hg0 hg1
    have h0 := hg0.2 Bool.false_ne_true
    have h1 := hg1.2 Bool.false_ne_true
    have h00 : swapPerm (xs 0) 0 = false := by rw [← h0.2]; rfl
    have h11 : swapPerm (xs 1) 1 = true := by rw [← h1.1]; rfl
    simp only [Set.mem_ofPred_eq, Function.comp_apply, h00, h11] at hpxs
    exact Bool.false_ne_true hpxs

end NonVacuityWitness

end Papers.arxiv_2607_29366
