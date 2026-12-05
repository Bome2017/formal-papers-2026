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

public import Papers.arxiv_2607_29366.UltrapowerInvariance

import Mathlib.Tactic.TFAE

/-!
# FFD Geometries, Semilinear Faithfulness, and the Semilinear Erlangen Theorem

This module formalizes Sections 4.1–4.2 and Sections 5–7 of Mike Stannett,
*"Definability from Factorised Symmetry in Ultrapowers (Affine Geometries and Beyond)"*
(`arXiv:2607.29366v1`).

## Main declarations

- `Papers.arxiv_2607_29366.CoordGeometry.IsFFD`, `CoordGeometry.isFFD_of_id`,
  `CoordGeometry.IsFFD.ultrapower`,
  `CoordGeometry.IsFFD.isBaseDefinable_pure_of_mem_geomConcN`: finitely field-definable
  coordinate geometries, their ultrapower transfer, and pure-base definability of their concepts.
- `Papers.arxiv_2607_29366.CoordGeometry.aut_factorisation_of_isFFD`,
  `CoordGeometry.exists_aut_factorisation_of_isFFD`, `CoordGeometry.aut_factorisation_of_id`,
  `CoordGeometry.ultrapower_aut_factorisation_of_isFFD`: unique semilinear factorisation
  `α = A ∘ σ̃` for FFD coordinate geometries and their ultrapowers via the Fundamental Theorem
  of Affine Geometry.
- `Papers.arxiv_2607_29366.pureReduct_equiv_preserves_ultrapower`,
  `pureReduct_equiv_relImage_ultrapower`: residual preservation under pure base-reduct
  ultrapower automorphisms.
- `Papers.arxiv_2607_29366.IsSemilinearlyFaithful`,
  `CoordGeometry.isSemilinearlyFaithful_of_id`: semilinear faithfulness over an expanded
  structure `F` and verification for pure base geometries.
- `Papers.arxiv_2607_29366.semilinear_erlangen_characterisation`,
  `semilinear_erlangen_characterisation_conc`, `isBaseDefinable_of_mem_geomConcN`,
  `semilinear_dual_inclusion`: the semilinear Erlangen characterisation and dual inclusion theorem.
- `Papers.arxiv_2607_29366.ffd_erlangen_characterisation`, `ffd_erlangen_tfae`,
  `ffd_dual_inclusion`: Madarász's baseline theorem, affine-preservation corollary, and dual
  inclusion theorem in the FFD setting.
- Concrete non-vacuity witnesses `r2PlaneGeometry_isFFD`, `q2PlaneGeometry_isFFD`,
  `f3PlaneGeometry_isFFD`, `r2PlaneGeometry_semilinearlyFaithful`,
  `q2PlaneGeometry_semilinearlyFaithful`, `f3PlaneGeometry_semilinearlyFaithful`,
  `r2PlaneGeometry_erlangen`, `f3PlaneGeometry_erlangen`.

## Source correspondence

- Compiled source:
  `stannett_-_factorised_symmetry_in_ultrapowers.tex`,
  Sections 4.1–4.2 and Sections 5–7.

## Formalization Notes

None.
-/

public section

open Filter FirstOrder FirstOrder.Language

namespace Papers.arxiv_2607_29366

universe u v w z

section FFDDefinability

/-- A finite-relational `L`-definable coordinate geometry `G` is finitely field-definable (`FFD`)
when every auxiliary primitive relation `G.primRel i` is parameter-free definable in the pure
base language `k.lang` via the reduct `φ.reduct F`. -/
def CoordGeometry.IsFFD {k : BaseKind} {L : Language.{u, v}} {φ : k.lang →ᴸ L}
    {d : ℕ} {F : Type w} [L.Structure F] (G : CoordGeometry k φ d F) : Prop :=
  let _ := φ.reduct F
  ∀ i : Fin G.numPrims, IsBaseDefinable k.lang F (G.primRel i)

/-- Definitional equation for `CoordGeometry.IsFFD`. -/
theorem CoordGeometry.isFFD_def {k : BaseKind} {L : Language.{u, v}} {φ : k.lang →ᴸ L}
    {d : ℕ} {F : Type w} [L.Structure F] (G : CoordGeometry k φ d F) :
    G.IsFFD =
      (let _ := φ.reduct F; ∀ i : Fin G.numPrims, IsBaseDefinable k.lang F (G.primRel i)) := by
  unfold CoordGeometry.IsFFD
  rfl

/-- Characterization of `CoordGeometry.IsFFD`. -/
@[simp]
theorem CoordGeometry.isFFD_iff {k : BaseKind} {L : Language.{u, v}} {φ : k.lang →ᴸ L}
    {d : ℕ} {F : Type w} [L.Structure F] (G : CoordGeometry k φ d F) :
    G.IsFFD ↔
      ∀ i : Fin G.numPrims, let _ := φ.reduct F; IsBaseDefinable k.lang F (G.primRel i) := by
  unfold CoordGeometry.IsFFD
  exact Iff.rfl

/-- Extracts pure-base definability of primitive `i` from `G.IsFFD`. -/
theorem CoordGeometry.IsFFD.primRel_isBaseDefinable {k : BaseKind} {L : Language.{u, v}}
    {φ : k.lang →ᴸ L} {d : ℕ} {F : Type w} [L.Structure F] {G : CoordGeometry k φ d F}
    (hFFD : G.IsFFD) (i : Fin G.numPrims) :
    let _ := φ.reduct F
    IsBaseDefinable k.lang F (G.primRel i) :=
  hFFD i

/-- Every coordinate geometry defined directly in the pure base language `k.lang` (`φ = LHom.id`)
is automatically finitely field-definable. -/
theorem CoordGeometry.isFFD_of_id {k : BaseKind} {d : ℕ} {F : Type w}
    [k.lang.Structure F] (G : CoordGeometry k (LHom.id k.lang) d F) :
    G.IsFFD := by
  rw [CoordGeometry.isFFD_iff]
  intro i
  exact G.primRel_isBaseDefinable i

/-- Transfer of `IsFFD` to induced ultrapower coordinate geometries `G.ultrapower U`. -/
theorem CoordGeometry.IsFFD.ultrapower {k : BaseKind} {L : Language.{u, v}} {φ : k.lang →ᴸ L}
    {d : ℕ} {F : Type w} [L.Structure F] {G : CoordGeometry k φ d F} (hFFD : G.IsFFD)
    {I : Type z} (U : Ultrafilter I) :
    (G.ultrapower U).IsFFD := by
  let _ := φ.reduct F
  have _ : Nonempty F := @BaseKind.nonempty_of_model k F (φ.reduct F) G.baseModel
  have hmain : ∀ i : Fin G.numPrims,
      let _ := φ.reduct (Ultrapower U F)
      IsBaseDefinable k.lang (Ultrapower U F)
        ({ xs : Fin (G.arity i) → Fin d → Ultrapower U F |
            (G.primFormula i).Realize (coordPack xs) } :
          Set (Fin (G.arity i) → Fin d → Ultrapower U F)) := by
    intro i
    have hdef := hFFD.primRel_isBaseDefinable i
    rw [isBaseDefinable_iff, Set.empty_definable_iff] at hdef
    obtain ⟨ψ, hψ⟩ := hdef
    have hψ_F : ∀ v : Fin (G.arity i * d) → F,
        (G.primFormula i).Realize v ↔ let _ := φ.reduct F; ψ.Realize v := fun v ↦ by
      have hmem : v ∈ (coordPackEquiv (G.arity i) d F) '' G.primRel i ↔
          v ∈ Set.ofPred (fun w : Fin (G.arity i * d) → F ↦
            let _ := φ.reduct F; ψ.Realize w) := by
        rw [hψ]
      rw [mem_image_coordPackEquiv, Set.mem_ofPred_eq] at hmem
      change (G.primFormula i).Realize (coordPack (coordUnpack v)) ↔
        let _ := φ.reduct F; ψ.Realize v at hmem
      rwa [coordPack_coordUnpack] at hmem
    have _ : φ.IsExpansionOn F := LHom.isExpansionOn_reduct φ F
    let sent : L.Sentence :=
      Formula.iAlls (Fin (G.arity i * d)) (((G.primFormula i).iff (φ.onFormula ψ)).relabel Sum.inr)
    have hF_sent : F ⊨ sent := by
      rw [Sentence.Realize, Formula.realize_iAlls]
      intro v
      rw [Formula.realize_relabel, Formula.realize_iff, LHom.realize_onFormula]
      have hsum : (Sum.elim (default : Empty → F) v ∘ Sum.inr : Fin (G.arity i * d) → F) = v := rfl
      rw [hsum]
      exact hψ_F v
    have hUF_sent : Ultrapower U F ⊨ sent :=
      (Ultrapower.sentence_realize_iff U sent).mpr hF_sent
    rw [Sentence.Realize, Formula.realize_iAlls] at hUF_sent
    have _ : φ.IsExpansionOn (Ultrapower U F) := LHom.isExpansionOn_reduct φ (Ultrapower U F)
    let _ := φ.reduct (Ultrapower U F)
    rw [isBaseDefinable_iff, Set.empty_definable_iff]
    refine ⟨ψ, ?_⟩
    ext v
    rw [mem_image_coordPackEquiv, Set.mem_ofPred_eq]
    change (G.primFormula i).Realize (coordPack (coordUnpack v)) ↔ ψ.Realize v
    rw [coordPack_coordUnpack]
    have hv := hUF_sent v
    rw [Formula.realize_relabel, Formula.realize_iff, LHom.realize_onFormula] at hv
    have hsum : (Sum.elim (default : Empty → Ultrapower U F) v ∘ Sum.inr :
        Fin (G.arity i * d) → Ultrapower U F) = v := rfl
    rwa [hsum] at hv
  rw [CoordGeometry.isFFD_iff]
  intro i
  exact hmain i

/-- Every concept of an FFD coordinate geometry `G` is parameter-free definable in the pure base
language `k.lang` over the reduct `φ.reduct F`. -/
theorem CoordGeometry.IsFFD.isBaseDefinable_pure_of_mem_geomConcN {k : BaseKind}
    {L : Language.{u, v}} {φ : k.lang →ᴸ L} {d : ℕ} {F : Type w} [L.Structure F]
    {G : CoordGeometry k φ d F} (hFFD : G.IsFFD) {n : ℕ} {R : Set (Fin n → Fin d → F)}
    (hR : R ∈ geomConcN G n) :
    let _ := φ.reduct F
    IsBaseDefinable k.lang F R := by
  let _ := φ.reduct F
  let sG := G.geomStruct
  have hR' : R ∈ ConcN G.geomLang (Fin d → F) n := hR
  rw [mem_concN_iff_exists_formula] at hR'
  obtain ⟨ψ, hψ⟩ := hR'
  have hprim : ∀ i : Fin G.numPrims, ∃ χ : k.lang.Formula (Fin (G.arity i * d)),
      ∀ xs : Fin (G.arity i) → Fin d → F, xs ∈ G.primRel i ↔ χ.Realize (coordPack xs) := by
    intro i
    have hdef := hFFD.primRel_isBaseDefinable i
    rw [isBaseDefinable_iff, Set.empty_definable_iff] at hdef
    obtain ⟨χ, hχ⟩ := hdef
    refine ⟨χ, fun xs ↦ ?_⟩
    have hmem : coordPack xs ∈ (coordPackEquiv (G.arity i) d F) '' G.primRel i ↔
        coordPack xs ∈ Set.ofPred χ.Realize := by
      rw [hχ]
    rwa [mem_image_coordPackEquiv, coordUnpack_coordPack, Set.mem_ofPred_eq] at hmem
  choose χ hχ using hprim
  let G' : CoordGeometry k (LHom.id k.lang) d F :=
    { baseModel := G.baseModel
      numPrims := G.numPrims
      arity := G.arity
      primFormula := χ }
  let sG' := G'.geomStruct
  let ι : G.geomLang →ᴸ G'.geomLang :=
    { onFunction := fun {_} f ↦ PEmpty.elim f
      onRelation := fun {_} r ↦ ⟨r.1, r.2⟩ }
  have hExp : @LHom.IsExpansionOn G.geomLang G'.geomLang ι (Fin d → F) sG sG' :=
    @LHom.IsExpansionOn.mk G.geomLang G'.geomLang ι (Fin d → F) sG sG'
      (fun {_} f _ ↦ PEmpty.elim f)
      (fun {_} ⟨p, hp⟩ xs ↦ by
        cases p with
        | none =>
          dsimp only [Option.elim] at hp
          subst hp
          rfl
        | some i =>
          dsimp only [Option.elim] at hp
          subst hp
          change ((xs ∘ Fin.cast rfl) ∈ G'.primRel i) = ((xs ∘ Fin.cast rfl) ∈ G.primRel i)
          rw [eq_iff_iff]
          exact (hχ i (xs ∘ Fin.cast rfl)).symm)
  let ψ' : G'.geomLang.Formula (Fin n) := ι.onFormula ψ
  rw [isBaseDefinable_iff, Set.empty_definable_iff]
  refine ⟨G'.expandFormula ψ', ?_⟩
  ext v
  rw [mem_image_coordPackEquiv, Set.mem_ofPred_eq]
  change coordUnpack v ∈ R ↔ (G'.expandFormula ψ').Realize v
  have h1 := hψ (coordUnpack v)
  have h2 := G'.realize_expandFormula ψ' (coordUnpack v)
  rw [coordPack_coordUnpack] at h2
  have h3 := @LHom.realize_onFormula G.geomLang G'.geomLang (Fin d → F) sG _ sG' ι hExp
    ψ (coordUnpack v)
  exact h1.trans (h3.symm.trans h2.symm)

/-- `ℕ+`-graded version of `CoordGeometry.IsFFD.isBaseDefinable_pure_of_mem_geomConcN`. -/
theorem CoordGeometry.IsFFD.isBaseDefinable_pure_of_mem_geomConc {k : BaseKind}
    {L : Language.{u, v}} {φ : k.lang →ᴸ L} {d : ℕ} {F : Type w} [L.Structure F]
    {G : CoordGeometry k φ d F} (hFFD : G.IsFFD) {n : ℕ+} {R : Set (Fin n.1 → Fin d → F)}
    (hR : ⟨n, R⟩ ∈ geomConc G) :
    let _ := φ.reduct F
    IsBaseDefinable k.lang F R :=
  hFFD.isBaseDefinable_pure_of_mem_geomConcN hR

end FFDDefinability

section SemilinearFactorisation

private theorem base_equiv_preserves_of_isBaseDefinable {L₀ : Language.{u, v}} {F : Type w}
    [L₀.Structure F] {d n : ℕ} {R : Set (Fin n → Fin d → F)} (hR : IsBaseDefinable L₀ F R)
    (σ : F ≃[L₀] F) (xs : Fin n → Fin d → F) :
    (fun m j ↦ σ (xs m j)) ∈ R ↔ xs ∈ R := by
  rw [isBaseDefinable_iff, Set.empty_definable_iff] at hR
  obtain ⟨ψ, hψ⟩ := hR
  have hmem : ∀ ys : Fin n → Fin d → F, ys ∈ R ↔ ψ.Realize (coordPack ys) := fun ys ↦ by
    have h := Set.ext_iff.mp hψ (coordPack ys)
    rw [mem_image_coordPackEquiv, coordUnpack_coordPack, Set.mem_ofPred_eq] at h
    exact h
  rw [hmem, hmem, coordPack_comp_left]
  exact StrongHomClass.realize_formula σ ψ

private theorem geom_equiv_map_keyRel {k : BaseKind} {L : Language.{u, v}} {φ : k.lang →ᴸ L}
    {d : ℕ} {F : Type w} [L.Structure F] (G : CoordGeometry k φ d F)
    (α : let _ := G.geomStruct; (Fin d → F) ≃[G.geomLang] (Fin d → F))
    (a b c : Fin d → F) :
    ![α a, α b, α c] ∈ G.keyRel ↔ ![a, b, c] ∈ G.keyRel := by
  let _ := G.geomStruct
  have hcomp : α ∘ ![a, b, c] = ![α a, α b, α c] := by
    ext i
    fin_cases i <;> rfl
  have hm := α.map_rel G.keySymb ![a, b, c]
  simp only [G.relMap_keySymb] at hm
  rwa [hcomp] at hm

/-- **Proposition 4.4 (Semilinear decomposition for FFD coordinate geometries)**: for `d ≥ 2`
and a field with `|F| > 2` (automatic in the ordered-field case), every `G.geomLang`-automorphism
`α` of an FFD coordinate geometry `G` decomposes uniquely as `α x = A (σ ∘ x)` with
`A ∈ AffAut G` and `σ` an automorphism of the pure base reduct `φ.reduct F`. -/
theorem CoordGeometry.aut_factorisation_of_isFFD {k : BaseKind} {L : Language.{u, v}}
    {φ : k.lang →ᴸ L} {d : ℕ} {F : Type w} [L.Structure F] (G : CoordGeometry k φ d F)
    (hFFD : G.IsFFD) (hd : 2 ≤ d) (hcard : k = .field → 2 < Cardinal.mk F)
    (α : let _ := G.geomStruct; (Fin d → F) ≃[G.geomLang] (Fin d → F)) :
    let _ := φ.reduct F
    ∃! p : (AffAut G) × (F ≃[k.lang] F), ∀ x : Fin d → F, α x = p.1.1 (p.2 ∘ x) := by
  let _ := G.geomStruct
  let _ := φ.reduct F
  cases k with
  | field =>
    let _ := G.baseModel
    let _ := FirstOrder.Field.fieldOfModelField F
    have hcol : ∀ a b c : Fin d → F,
        Collinear F ({α a, α b, α c} : Set (Fin d → F)) ↔
          Collinear F ({a, b, c} : Set (Fin d → F)) := fun a b c ↦ by
      have hm := geom_equiv_map_keyRel G α a b c
      rw [G.keyRel_def] at hm
      simpa [keyRel_field_iff] using hm
    obtain ⟨⟨A, σr⟩, hfac, huniq⟩ := Affine.ftag_collinear_fin (hcard rfl) hd α.toEquiv hcol
    let σ : F ≃[BaseKind.field.lang] F := ringEquivToLangEquiv σr
    have hσ_app : ∀ c : F, σ c = σr c := fun c ↦ ringEquivToLangEquiv_apply σr c
    have hσ_prim : ∀ (i : Fin G.numPrims) (xs : Fin (G.arity i) → Fin d → F),
        (fun m j ↦ σ (xs m j)) ∈ G.primRel i ↔ xs ∈ G.primRel i := fun i xs ↦
      base_equiv_preserves_of_isBaseDefinable (hFFD.primRel_isBaseDefinable i) σ xs
    have hAmem : (A.toEquiv : Equiv.Perm (Fin d → F)) ∈ AffAut G := by
      refine (affineEquiv_mem_affAut_iff G A).mpr fun i xs ↦ ?_
      let ys : Fin (G.arity i) → Fin d → F := fun m j ↦ σ.symm (xs m j)
      have hσys : ∀ m, (fun j ↦ σ (ys m j)) = xs m := fun m ↦ funext fun j ↦
        σ.apply_symm_apply (xs m j)
      have hAys : A ∘ xs = α ∘ ys := funext fun m ↦ by
        have hfx := hfac (ys m)
        have hys_r : (fun j ↦ σr (ys m j)) = xs m := funext fun j ↦ by
          rw [← hσ_app]
          exact σ.apply_symm_apply (xs m j)
        rw [hys_r] at hfx
        exact hfx.symm
      have hm := α.map_rel (G.primSymb i) ys
      simp only [G.relMap_primSymb] at hm
      have hys_prim := hσ_prim i ys
      have hσys_fn : (fun m j ↦ σ (ys m j)) = xs := funext hσys
      rw [hσys_fn] at hys_prim
      rw [hAys]
      exact hm.trans hys_prim.symm
    refine ⟨(⟨(A.toEquiv : Equiv.Perm (Fin d → F)), hAmem⟩, σ), fun x ↦ ?_, ?_⟩
    · have hcomp : (fun i ↦ σr (x i)) = σ ∘ x := funext fun i ↦ (hσ_app (x i)).symm
      exact (hfac x).trans (congrArg A hcomp)
    · rintro ⟨⟨π', hπ'⟩, σ'⟩ hfac'
      let A' : (Fin d → F) ≃ᵃ[F] (Fin d → F) := AffAut.toAffineEquiv hπ'
      let σr' : F ≃+* F := langEquivToRingEquiv σ'
      have hpair : (A', σr') = (A, σr) := huniq (A', σr') fun x ↦ by
        have hA' : A' (fun i ↦ σr' (x i)) = π' (σ' ∘ x) := by
          rw [AffAut.toAffineEquiv_apply hπ']
          congr 1
          ext i
          exact langEquivToRingEquiv_apply σ' (x i)
        rw [hA']
        exact hfac' x
      have hA_eq : A' = A := congrArg Prod.fst hpair
      have hσr_eq : σr' = σr := congrArg Prod.snd hpair
      have hπ_eq : π' = (A.toEquiv : Equiv.Perm (Fin d → F)) := Equiv.ext fun x ↦ by
        have hAx : A' x = A x := congrArg (fun f : (Fin d → F) ≃ᵃ[F] (Fin d → F) ↦ f x) hA_eq
        rw [← AffAut.toAffineEquiv_apply hπ' x]
        exact hAx
      have hσ_eq : σ' = σ := DFunLike.ext σ' σ fun c ↦ by
        have hc := congrArg (fun e : F ≃+* F ↦ e c) hσr_eq
        simpa [σr', langEquivToRingEquiv_apply, hσ_app] using hc
      exact Prod.ext (Subtype.ext hπ_eq) hσ_eq
  | orderedField =>
    let _ := G.baseModel
    let _ := FirstOrder.OrderedRing.fieldOfModelOrderedField F
    let _ := FirstOrder.OrderedRing.linearOrderOfModelOrderedField F
    have _ : IsStrictOrderedRing F := BaseKind.isStrictOrderedRing F
    have hwbtw : ∀ a b c : Fin d → F,
        Wbtw F (α a) (α b) (α c) ↔ Wbtw F a b c := fun a b c ↦ by
      have hm := geom_equiv_map_keyRel G α a b c
      rw [G.keyRel_def] at hm
      simpa [keyRel_orderedField_iff] using hm
    obtain ⟨⟨A, σo⟩, hfac, huniq⟩ := Affine.ftag_wbtw_fin hd α.toEquiv hwbtw
    let σ : F ≃[BaseKind.orderedField.lang] F := orderRingIsoToLangEquiv σo
    have hσ_app : ∀ c : F, σ c = σo c := fun c ↦ orderRingIsoToLangEquiv_apply σo c
    have hσ_prim : ∀ (i : Fin G.numPrims) (xs : Fin (G.arity i) → Fin d → F),
        (fun m j ↦ σ (xs m j)) ∈ G.primRel i ↔ xs ∈ G.primRel i := fun i xs ↦
      base_equiv_preserves_of_isBaseDefinable (hFFD.primRel_isBaseDefinable i) σ xs
    have hAmem : (A.toEquiv : Equiv.Perm (Fin d → F)) ∈ AffAut G := by
      refine (affineEquiv_mem_affAut_iff G A).mpr fun i xs ↦ ?_
      let ys : Fin (G.arity i) → Fin d → F := fun m j ↦ σ.symm (xs m j)
      have hσys : ∀ m, (fun j ↦ σ (ys m j)) = xs m := fun m ↦ funext fun j ↦
        σ.apply_symm_apply (xs m j)
      have hAys : A ∘ xs = α ∘ ys := funext fun m ↦ by
        have hfx := hfac (ys m)
        have hys_o : (fun j ↦ σo (ys m j)) = xs m := funext fun j ↦ by
          rw [← hσ_app]
          exact σ.apply_symm_apply (xs m j)
        rw [hys_o] at hfx
        exact hfx.symm
      have hm := α.map_rel (G.primSymb i) ys
      simp only [G.relMap_primSymb] at hm
      have hys_prim := hσ_prim i ys
      have hσys_fn : (fun m j ↦ σ (ys m j)) = xs := funext hσys
      rw [hσys_fn] at hys_prim
      rw [hAys]
      exact hm.trans hys_prim.symm
    refine ⟨(⟨(A.toEquiv : Equiv.Perm (Fin d → F)), hAmem⟩, σ), fun x ↦ ?_, ?_⟩
    · have hcomp : (fun i ↦ σo (x i)) = σ ∘ x := funext fun i ↦ (hσ_app (x i)).symm
      exact (hfac x).trans (congrArg A hcomp)
    · rintro ⟨⟨π', hπ'⟩, σ'⟩ hfac'
      let A' : (Fin d → F) ≃ᵃ[F] (Fin d → F) := AffAut.toAffineEquiv hπ'
      let σo' : F ≃+*o F := langEquivToOrderRingIso σ'
      have hpair : (A', σo') = (A, σo) := huniq (A', σo') fun x ↦ by
        have hA' : A' (fun i ↦ σo' (x i)) = π' (σ' ∘ x) := by
          rw [AffAut.toAffineEquiv_apply hπ']
          congr 1
          ext i
          exact langEquivToOrderRingIso_apply σ' (x i)
        rw [hA']
        exact hfac' x
      have hA_eq : A' = A := congrArg Prod.fst hpair
      have hσo_eq : σo' = σo := congrArg Prod.snd hpair
      have hπ_eq : π' = (A.toEquiv : Equiv.Perm (Fin d → F)) := Equiv.ext fun x ↦ by
        have hAx : A' x = A x := congrArg (fun f : (Fin d → F) ≃ᵃ[F] (Fin d → F) ↦ f x) hA_eq
        rw [← AffAut.toAffineEquiv_apply hπ' x]
        exact hAx
      have hσ_eq : σ' = σ := DFunLike.ext σ' σ fun c ↦ by
        have hc := congrArg (fun e : F ≃+*o F ↦ e c) hσo_eq
        simpa [σo', langEquivToOrderRingIso_apply, hσ_app] using hc
      exact Prod.ext (Subtype.ext hπ_eq) hσ_eq

/-- Existential form of `CoordGeometry.aut_factorisation_of_isFFD`. -/
theorem CoordGeometry.exists_aut_factorisation_of_isFFD {k : BaseKind} {L : Language.{u, v}}
    {φ : k.lang →ᴸ L} {d : ℕ} {F : Type w} [L.Structure F] (G : CoordGeometry k φ d F)
    (hFFD : G.IsFFD) (hd : 2 ≤ d) (hcard : k = .field → 2 < Cardinal.mk F)
    (α : let _ := G.geomStruct; (Fin d → F) ≃[G.geomLang] (Fin d → F)) :
    let _ := φ.reduct F
    ∃ (A : AffAut G) (σ : F ≃[k.lang] F), ∀ x : Fin d → F, α x = A.1 (σ ∘ x) := by
  obtain ⟨⟨A, σ⟩, hfac, _⟩ := G.aut_factorisation_of_isFFD hFFD hd hcard α
  exact ⟨A, σ, hfac⟩

/-- Specialization of `CoordGeometry.aut_factorisation_of_isFFD` to pure base geometries
(`φ = LHom.id k.lang`). -/
theorem CoordGeometry.aut_factorisation_of_id {k : BaseKind} {d : ℕ} {F : Type w}
    [k.lang.Structure F] (G : CoordGeometry k (LHom.id k.lang) d F) (hd : 2 ≤ d)
    (hcard : k = .field → 2 < Cardinal.mk F)
    (α : let _ := G.geomStruct; (Fin d → F) ≃[G.geomLang] (Fin d → F)) :
    ∃! p : (AffAut G) × (F ≃[k.lang] F), ∀ x : Fin d → F, α x = p.1.1 (p.2 ∘ x) :=
  G.aut_factorisation_of_isFFD G.isFFD_of_id hd hcard α

/-- **Lemma 4.5 (Semilinear factorisation in FFD ultrapowers)**: for `d ≥ 2`, an FFD coordinate
geometry `G` over `F` (with `|F| > 2` in the `.field` case), and any ultrafilter `U`, every
`G.geomLang`-automorphism of `G.ultrapower U` decomposes uniquely as `A ∘ σ̃` with
`A ∈ AffAut (G.ultrapower U)` and `σ` an automorphism of the pure base reduct
`φ.reduct (Ultrapower U F)`. -/
theorem CoordGeometry.ultrapower_aut_factorisation_of_isFFD {k : BaseKind} {L : Language.{u, v}}
    {φ : k.lang →ᴸ L} {d : ℕ} {F : Type w} [L.Structure F] (G : CoordGeometry k φ d F)
    (hFFD : G.IsFFD) (hd : 2 ≤ d) (hcard : k = .field → 2 < Cardinal.mk F)
    {I : Type z} (U : Ultrafilter I)
    (α : let _ := (G.ultrapower U).geomStruct
         (Fin d → Ultrapower U F) ≃[(G.ultrapower U).geomLang] (Fin d → Ultrapower U F)) :
    let _ := φ.reduct (Ultrapower U F)
    ∃! p : (AffAut (G.ultrapower U)) × (Ultrapower U F ≃[k.lang] Ultrapower U F),
      ∀ x : Fin d → Ultrapower U F, α x = p.1.1 (p.2 ∘ x) := by
  have hcardU : k = .field → 2 < Cardinal.mk (Ultrapower U F) := fun hk ↦
    @BaseKind.two_lt_mk_ultrapower k F (φ.reduct F) G.baseModel (hcard hk) I U
  exact (G.ultrapower U).aut_factorisation_of_isFFD (hFFD.ultrapower U) hd hcardU α

end SemilinearFactorisation

section ResidualPreservation

private theorem relImage_eq_self_iff {X : Type*} {n : ℕ} (α : Equiv.Perm X)
    (R : Set (Fin n → X)) :
    relImage α R = R ↔ ∀ xs : Fin n → X, (α ∘ xs) ∈ R ↔ xs ∈ R := by
  rw [Set.ext_iff]
  refine ⟨fun h xs ↦ ?_, fun h ys ↦ ?_⟩
  · have h1 := h (α ∘ xs)
    have hcomp : α.symm ∘ (α ∘ xs) = xs := funext fun i ↦ α.symm_apply_apply (xs i)
    rw [mem_relImage_iff, hcomp] at h1
    exact h1.symm
  · have hcomp : α ∘ (α.symm ∘ ys) = ys := funext fun i ↦ α.apply_symm_apply (ys i)
    have hy := h (α.symm ∘ ys)
    rw [hcomp] at hy
    rw [mem_relImage_iff]
    exact hy.symm

/-- **Lemma 4.6 (Pointwise residual preservation in ultrapowers)**: any pure base-reduct
automorphism `σ` of `Ultrapower U F` acts componentwise to preserve `geomRelExtension U R` for
every relation `R` that is parameter-free definable in `φ.reduct F`. -/
theorem pureReduct_equiv_preserves_ultrapower {k : BaseKind} {L : Language.{u, v}}
    (φ : k.lang →ᴸ L) {d : ℕ} {F : Type w} [L.Structure F] {I : Type z} (U : Ultrafilter I)
    (σ : let _ := φ.reduct (Ultrapower U F); Ultrapower U F ≃[k.lang] Ultrapower U F)
    {n : ℕ} {R : Set (Fin n → Fin d → F)}
    (hR : let _ := φ.reduct F; IsBaseDefinable k.lang F R)
    (xs : Fin n → Fin d → Ultrapower U F) :
    (fun m j ↦ σ (xs m j)) ∈ geomRelExtension U R ↔ xs ∈ geomRelExtension U R := by
  let _ := φ.reduct F
  rw [isBaseDefinable_iff, Set.empty_definable_iff] at hR
  obtain ⟨ψ, hψ⟩ := hR
  have _ : φ.IsExpansionOn F := LHom.isExpansionOn_reduct φ F
  have hdef : ∀ ys : Fin n → Fin d → F, ys ∈ R ↔ (φ.onFormula ψ).Realize (coordPack ys) := by
    intro ys
    have hmem := Set.ext_iff.mp hψ (coordPack ys)
    rw [mem_image_coordPackEquiv, coordUnpack_coordPack, Set.mem_ofPred_eq] at hmem
    change ys ∈ R ↔ ψ.Realize (coordPack ys) at hmem
    rw [hmem, LHom.realize_onFormula]
  rw [mem_geomRelExtension_iff_of_formula U (φ.onFormula ψ) hdef,
    mem_geomRelExtension_iff_of_formula U (φ.onFormula ψ) hdef]
  have _ : φ.IsExpansionOn (Ultrapower U F) := LHom.isExpansionOn_reduct φ (Ultrapower U F)
  let _ := φ.reduct (Ultrapower U F)
  rw [LHom.realize_onFormula, LHom.realize_onFormula, coordPack_comp_left]
  exact StrongHomClass.realize_formula σ ψ

/-- Setwise `relImage` form of `pureReduct_equiv_preserves_ultrapower`. -/
theorem pureReduct_equiv_relImage_ultrapower {k : BaseKind} {L : Language.{u, v}}
    (φ : k.lang →ᴸ L) {d : ℕ} {F : Type w} [L.Structure F] {I : Type z} (U : Ultrafilter I)
    (σ : let _ := φ.reduct (Ultrapower U F); Ultrapower U F ≃[k.lang] Ultrapower U F)
    {n : ℕ} {R : Set (Fin n → Fin d → F)}
    (hR : let _ := φ.reduct F; IsBaseDefinable k.lang F R) :
    relImage (let _ := φ.reduct (Ultrapower U F); Equiv.piCongrRight fun _ : Fin d ↦ σ.toEquiv)
        (geomRelExtension U R) =
      geomRelExtension U R := by
  let _ := φ.reduct (Ultrapower U F)
  rw [relImage_eq_self_iff]
  intro xs
  exact pureReduct_equiv_preserves_ultrapower φ U σ hR xs

/-- Residual preservation for auxiliary primitive relations `(G.ultrapower U).primRel i` of an
FFD coordinate geometry `G`. -/
theorem CoordGeometry.IsFFD.pureReduct_equiv_preserves_ultrapower_primRel {k : BaseKind}
    {L : Language.{u, v}} {φ : k.lang →ᴸ L} {d : ℕ} {F : Type w} [L.Structure F]
    {G : CoordGeometry k φ d F} (hFFD : G.IsFFD) {I : Type z} (U : Ultrafilter I)
    (σ : let _ := φ.reduct (Ultrapower U F); Ultrapower U F ≃[k.lang] Ultrapower U F)
    (i : Fin G.numPrims) (xs : Fin (G.arity i) → Fin d → Ultrapower U F) :
    (fun m j ↦ σ (xs m j)) ∈ (G.ultrapower U).primRel i ↔ xs ∈ (G.ultrapower U).primRel i := by
  rw [G.ultrapower_primRel_eq U i]
  exact pureReduct_equiv_preserves_ultrapower φ U σ (hFFD.primRel_isBaseDefinable i) xs

end ResidualPreservation

section SemilinearFaithfulness

/-- **Definition 5.1 (Semilinear faithfulness over `F`)**: a coordinate geometry `G` is
semilinearly faithful over the `L`-structure `F` if for every index type `I : Type w` and
ultrafilter `U`, every `G.geomLang`-automorphism `α` of `G.ultrapower U` factors as
`α x = A (σ ∘ x)` for some `A ∈ AffAut (G.ultrapower U)` and some `L`-automorphism
`σ : Ultrapower U F ≃[L] Ultrapower U F` of the expanded ultrapower structure. -/
def IsSemilinearlyFaithful {k : BaseKind} {L : Language.{u, v}} {φ : k.lang →ᴸ L}
    {d : ℕ} {F : Type w} [L.Structure F] (G : CoordGeometry k φ d F) : Prop :=
  ∀ {I : Type w} (U : Ultrafilter I),
    let _ : G.geomLang.Structure (Fin d → Ultrapower U F) := (G.ultrapower U).geomStruct
    ∀ α : (Fin d → Ultrapower U F) ≃[G.geomLang] (Fin d → Ultrapower U F),
      ∃ A ∈ AffAut (G.ultrapower U), ∃ σ : Ultrapower U F ≃[L] Ultrapower U F,
        ∀ x : Fin d → Ultrapower U F, α x = A (σ ∘ x)

/-- Definitional equation for `IsSemilinearlyFaithful`. -/
theorem isSemilinearlyFaithful_def {k : BaseKind} {L : Language.{u, v}} {φ : k.lang →ᴸ L}
    {d : ℕ} {F : Type w} [L.Structure F] (G : CoordGeometry k φ d F) :
    IsSemilinearlyFaithful G =
      (∀ {I : Type w} (U : Ultrafilter I),
        let _ : G.geomLang.Structure (Fin d → Ultrapower U F) := (G.ultrapower U).geomStruct
        ∀ α : (Fin d → Ultrapower U F) ≃[G.geomLang] (Fin d → Ultrapower U F),
          ∃ A ∈ AffAut (G.ultrapower U), ∃ σ : Ultrapower U F ≃[L] Ultrapower U F,
            ∀ x : Fin d → Ultrapower U F, α x = A (σ ∘ x)) := by
  unfold IsSemilinearlyFaithful
  rfl

/-- Characterization of `IsSemilinearlyFaithful`. -/
@[simp]
theorem isSemilinearlyFaithful_iff {k : BaseKind} {L : Language.{u, v}} {φ : k.lang →ᴸ L}
    {d : ℕ} {F : Type w} [L.Structure F] (G : CoordGeometry k φ d F) :
    IsSemilinearlyFaithful G ↔
      ∀ {I : Type w} (U : Ultrafilter I),
        let _ : G.geomLang.Structure (Fin d → Ultrapower U F) := (G.ultrapower U).geomStruct
        ∀ α : (Fin d → Ultrapower U F) ≃[G.geomLang] (Fin d → Ultrapower U F),
          ∃ A ∈ AffAut (G.ultrapower U), ∃ σ : Ultrapower U F ≃[L] Ultrapower U F,
            ∀ x : Fin d → Ultrapower U F, α x = A (σ ∘ x) := by
  unfold IsSemilinearlyFaithful
  exact Iff.rfl

/-- Every pure-base coordinate geometry (`φ = LHom.id k.lang`) with `2 ≤ d` (and `2 < |F|` in
the `.field` case) is semilinearly faithful. -/
theorem CoordGeometry.isSemilinearlyFaithful_of_id {k : BaseKind} {d : ℕ} {F : Type w}
    [k.lang.Structure F] (G : CoordGeometry k (LHom.id k.lang) d F) (hd : 2 ≤ d)
    (hcard : k = .field → 2 < Cardinal.mk F) :
    IsSemilinearlyFaithful G := by
  rw [isSemilinearlyFaithful_iff]
  intro I U _ α
  obtain ⟨⟨A, σ⟩, hfac, _⟩ :=
    G.ultrapower_aut_factorisation_of_isFFD G.isFFD_of_id hd hcard U α
  let σL : Ultrapower U F ≃[k.lang] Ultrapower U F :=
    { toEquiv := σ.toEquiv
      map_fun' := σ.map_fun'
      map_rel' := σ.map_rel' }
  exact ⟨A.1, A.2, σL, hfac⟩

end SemilinearFaithfulness

section SemilinearErlangen

private theorem equiv_preserves_ultrapower_of_isBaseDefinable {L : Language.{u, v}} {F : Type w}
    [L.Structure F] {d n : ℕ} {I : Type z} (U : Ultrafilter I)
    (σ : Ultrapower U F ≃[L] Ultrapower U F) {R : Set (Fin n → Fin d → F)}
    (hR : IsBaseDefinable L F R) (xs : Fin n → Fin d → Ultrapower U F) :
    (fun m j ↦ σ (xs m j)) ∈ geomRelExtension U R ↔ xs ∈ geomRelExtension U R := by
  have hRU := geomRelExtension_isBaseDefinable U hR
  rw [isBaseDefinable_iff, Set.empty_definable_iff] at hRU
  obtain ⟨ψ, hψ⟩ := hRU
  have hmem : ∀ ys : Fin n → Fin d → Ultrapower U F,
      ys ∈ geomRelExtension U R ↔ ψ.Realize (coordPack ys) := fun ys ↦ by
    have h := Set.ext_iff.mp hψ (coordPack ys)
    rwa [mem_image_coordPackEquiv, coordUnpack_coordPack, Set.mem_ofPred_eq] at h
  rw [hmem, hmem, coordPack_comp_left]
  exact StrongHomClass.realize_formula σ ψ

/-- **Theorem 6.1 & Remark 6.2 (Semilinear Erlangen characterisation)**: if `G` is semilinearly
faithful over `F`, then any parameter-free `L`-definable relation `R ⊆ (F^d)^n` is a concept
of `G` if and only if `R` is preserved by `AffAut G` (without requiring `2 ≤ d` or `2 < |F|`). -/
theorem semilinear_erlangen_characterisation {k : BaseKind} {L : Language.{u, v}}
    {φ : k.lang →ᴸ L} {d : ℕ} {F : Type w} [L.Structure F] (G : CoordGeometry k φ d F)
    (hFaith : IsSemilinearlyFaithful G) {n : ℕ} {R : Set (Fin n → Fin d → F)}
    (hR : IsBaseDefinable L F R) :
    R ∈ geomConcN G n ↔ Preserves (AffAut G) R := by
  refine ⟨preserves_affAut_of_mem_geomConcN G, fun hpres ↦ ?_⟩
  refine geomConcN_of_forall_ultrapower_geom_aut_invariant G fun {I} U α ↦ ?_
  let _ : G.geomLang.Structure (Fin d → Ultrapower U F) := (G.ultrapower U).geomStruct
  obtain ⟨A, hA, σ, hfac⟩ := (isSemilinearlyFaithful_iff G).mp hFaith U α
  have hpresU : Preserves (AffAut (G.ultrapower U)) (geomRelExtension U R) :=
    affinePreserves_ultrapower G U hR hpres
  have hA_inv : ∀ xs : Fin n → Fin d → Ultrapower U F,
      (A ∘ xs) ∈ geomRelExtension U R ↔ xs ∈ geomRelExtension U R :=
    (preserves_iff (AffAut (G.ultrapower U)) (geomRelExtension U R)).mp hpresU A hA
  rw [relImage_eq_self_iff]
  intro xs
  have hcomp : (α.toEquiv : Equiv.Perm (Fin d → Ultrapower U F)) ∘ xs =
      A ∘ fun m j ↦ σ (xs m j) := funext fun m ↦ hfac (xs m)
  rw [hcomp, hA_inv]
  exact equiv_preserves_ultrapower_of_isBaseDefinable U σ hR xs

/-- `ℕ+`-graded form of `semilinear_erlangen_characterisation`. -/
theorem semilinear_erlangen_characterisation_conc {k : BaseKind} {L : Language.{u, v}}
    {φ : k.lang →ᴸ L} {d : ℕ} {F : Type w} [L.Structure F] (G : CoordGeometry k φ d F)
    (hFaith : IsSemilinearlyFaithful G) {n : ℕ+} {R : Set (Fin n.1 → Fin d → F)}
    (hR : IsBaseDefinable L F R) :
    ⟨n, R⟩ ∈ geomConc G ↔ Preserves (AffAut G) R :=
  semilinear_erlangen_characterisation G hFaith hR

/-- **Lemma 7.1 (Concepts are ambient definable)**: every `n`-ary concept `R ∈ geomConcN G n`
is parameter-free definable in the ambient `L`-structure `F`. -/
theorem isBaseDefinable_of_mem_geomConcN {k : BaseKind} {L : Language.{u, v}} {φ : k.lang →ᴸ L}
    {d : ℕ} {F : Type w} [L.Structure F] (G : CoordGeometry k φ d F) {n : ℕ}
    {R : Set (Fin n → Fin d → F)} (hR : R ∈ geomConcN G n) :
    IsBaseDefinable L F R := by
  let _ := G.geomStruct
  rw [mem_geomConcN_iff, mem_concN_iff_exists_formula] at hR
  obtain ⟨ψ, hψ⟩ := hR
  rw [isBaseDefinable_iff, Set.empty_definable_iff]
  refine ⟨G.expandFormula ψ, ?_⟩
  ext v
  rw [mem_image_coordPackEquiv, Set.mem_ofPred_eq]
  change coordUnpack v ∈ R ↔ (G.expandFormula ψ).Realize v
  have h1 := hψ (coordUnpack v)
  have h2 := G.realize_expandFormula ψ (coordUnpack v)
  rw [coordPack_coordUnpack] at h2
  exact h1.trans h2.symm

/-- `ℕ+`-graded form of `isBaseDefinable_of_mem_geomConcN`. -/
theorem isBaseDefinable_of_mem_geomConc {k : BaseKind} {L : Language.{u, v}} {φ : k.lang →ᴸ L}
    {d : ℕ} {F : Type w} [L.Structure F] (G : CoordGeometry k φ d F) {n : ℕ+}
    {R : Set (Fin n.1 → Fin d → F)} (hR : ⟨n, R⟩ ∈ geomConc G) :
    IsBaseDefinable L F R :=
  isBaseDefinable_of_mem_geomConcN G hR

private theorem affAut_le_of_geomConc_subset {k : BaseKind} {L : Language.{u, v}}
    {φ : k.lang →ᴸ L} {d : ℕ} {F : Type w} [L.Structure F] (G G' : CoordGeometry k φ d F)
    (hsub : geomConc G ⊆ geomConc G') :
    AffAut G' ≤ AffAut G := by
  let _ := G.field
  intro π hπ
  let A : (Fin d → F) ≃ᵃ[F] (Fin d → F) := @AffAut.toAffineEquiv k L φ d F _ G' π hπ
  have hAπ : ∀ x : Fin d → F, A x = π x := @AffAut.toAffineEquiv_apply k L φ d F _ G' π hπ
  have hEqPerm : (A.toEquiv : Equiv.Perm (Fin d → F)) = π := Equiv.ext hAπ
  rw [← hEqPerm]
  refine (affineEquiv_mem_affAut_iff G A).mpr fun i xs ↦ ?_
  rcases Nat.eq_zero_or_pos (G.arity i) with har | hpos
  · have hcomp : A ∘ xs = xs := funext fun m ↦ (by have := m.isLt; omega)
    rw [hcomp]
  · let n : ℕ+ := ⟨G.arity i, hpos⟩
    have hmemG : ⟨n, G.primRel i⟩ ∈ geomConc G := primRel_mem_geomConcN G i
    have hmemG' : G.primRel i ∈ geomConcN G' n.1 := hsub hmemG
    have hpres := (preserves_iff (AffAut G') (G.primRel i)).mp
      (preserves_affAut_of_mem_geomConcN G' hmemG') π hπ xs
    have hcomp : A ∘ xs = π ∘ xs := funext fun m ↦ hAπ (xs m)
    rwa [hcomp]

/-- **Theorem 7.2 (Dual inclusion theorem under semilinear faithfulness)**: for geometries
`G, G'` on `Fin d → F` with `G'` semilinearly faithful over `F`, `geomConc G ⊆ geomConc G'` holds
if and only if `AffAut G' ≤ AffAut G`. -/
theorem semilinear_dual_inclusion {k : BaseKind} {L : Language.{u, v}} {φ : k.lang →ᴸ L}
    {d : ℕ} {F : Type w} [L.Structure F] (G G' : CoordGeometry k φ d F)
    (hFaith : IsSemilinearlyFaithful G') :
    geomConc G ⊆ geomConc G' ↔ AffAut G' ≤ AffAut G := by
  refine ⟨affAut_le_of_geomConc_subset G G', fun hle ⟨n, R⟩ hR ↦ ?_⟩
  have hdef : IsBaseDefinable L F R := isBaseDefinable_of_mem_geomConcN G hR
  have hpresG : Preserves (AffAut G) R := preserves_affAut_of_mem_geomConcN G hR
  have hpresG' : Preserves (AffAut G') R := fun α hα ↦ hpresG α (hle hα)
  exact (semilinear_erlangen_characterisation G' hFaith hdef).mpr hpresG'

end SemilinearErlangen

section MadaraszBaseline

/-- **Corollary 4.1 (FFD Erlangen characterisation)**: for `d ≥ 2`, `|F| > 2` in the `.field`
case, and an FFD coordinate geometry `G`, a pure base-definable relation `R ⊆ (F^d)^n` belongs
to `geomConcN G n` if and only if `R` is preserved by `AffAut G`. -/
theorem ffd_erlangen_characterisation {k : BaseKind} {L : Language.{u, v}} {φ : k.lang →ᴸ L}
    {d : ℕ} {F : Type w} [L.Structure F] (G : CoordGeometry k φ d F) (hFFD : G.IsFFD)
    (hd : 2 ≤ d) (hcard : k = .field → 2 < Cardinal.mk F) {n : ℕ}
    {R : Set (Fin n → Fin d → F)} (hR : let _ := φ.reduct F; IsBaseDefinable k.lang F R) :
    R ∈ geomConcN G n ↔ Preserves (AffAut G) R := by
  refine ⟨preserves_affAut_of_mem_geomConcN G, fun hpres ↦ ?_⟩
  refine geomConcN_of_forall_ultrapower_geom_aut_invariant G fun {I} U α ↦ ?_
  let _ : G.geomLang.Structure (Fin d → Ultrapower U F) := (G.ultrapower U).geomStruct
  let _ := φ.reduct F
  have _ : φ.IsExpansionOn F := LHom.isExpansionOn_reduct φ F
  have hRL : IsBaseDefinable L F R := hR.map_expansion φ
  have hpresU : Preserves (AffAut (G.ultrapower U)) (geomRelExtension U R) :=
    affinePreserves_ultrapower G U hRL hpres
  obtain ⟨⟨A, σ⟩, hfac, _⟩ := G.ultrapower_aut_factorisation_of_isFFD hFFD hd hcard U α
  have hA_inv : ∀ xs : Fin n → Fin d → Ultrapower U F,
      (A.1 ∘ xs) ∈ geomRelExtension U R ↔ xs ∈ geomRelExtension U R :=
    (preserves_iff (AffAut (G.ultrapower U)) (geomRelExtension U R)).mp hpresU A.1 A.2
  rw [relImage_eq_self_iff]
  intro xs
  have hcomp : (α.toEquiv : Equiv.Perm (Fin d → Ultrapower U F)) ∘ xs =
      A.1 ∘ fun m j ↦ σ (xs m j) := funext fun m ↦ hfac (xs m)
  rw [hcomp, hA_inv]
  exact pureReduct_equiv_preserves_ultrapower φ U σ hR xs

/-- `ℕ+`-graded form of `ffd_erlangen_characterisation`. -/
theorem ffd_erlangen_characterisation_conc {k : BaseKind} {L : Language.{u, v}} {φ : k.lang →ᴸ L}
    {d : ℕ} {F : Type w} [L.Structure F] (G : CoordGeometry k φ d F) (hFFD : G.IsFFD)
    (hd : 2 ≤ d) (hcard : k = .field → 2 < Cardinal.mk F) {n : ℕ+}
    {R : Set (Fin n.1 → Fin d → F)} (hR : let _ := φ.reduct F; IsBaseDefinable k.lang F R) :
    ⟨n, R⟩ ∈ geomConc G ↔ Preserves (AffAut G) R :=
  ffd_erlangen_characterisation G hFFD hd hcard hR

/-- **Theorem 4.2 of Madarász–Stannett–Székely (TFAE)**: under `G.IsFFD`, `2 ≤ d`, and
`|F| > 2` in the `.field` case, being a concept of `G`, being pure-base definable and preserved
by all automorphisms of `G`, and being pure-base definable and preserved by `AffAut G` are
equivalent. -/
theorem ffd_erlangen_tfae {k : BaseKind} {L : Language.{u, v}} {φ : k.lang →ᴸ L}
    {d : ℕ} {F : Type w} [L.Structure F] (G : CoordGeometry k φ d F) (hFFD : G.IsFFD)
    (hd : 2 ≤ d) (hcard : k = .field → 2 < Cardinal.mk F) {n : ℕ}
    (R : Set (Fin n → Fin d → F)) :
    List.TFAE
      [ R ∈ geomConcN G n,
        (let _ := φ.reduct F; IsBaseDefinable k.lang F R) ∧
          (let _ := G.geomStruct
           ∀ α : (Fin d → F) ≃[G.geomLang] (Fin d → F),
             relImage (α.toEquiv : Equiv.Perm (Fin d → F)) R = R),
        (let _ := φ.reduct F; IsBaseDefinable k.lang F R) ∧ Preserves (AffAut G) R ] := by
  tfae_have 1 → 2
  | hR => by
    let _ := G.geomStruct
    refine ⟨hFFD.isBaseDefinable_pure_of_mem_geomConcN hR, fun α ↦ ?_⟩
    exact autSubgroup_preserves_of_mem_concN hR α
  tfae_have 2 → 3
  | ⟨hdef, haut⟩ => by
    let _ := G.geomStruct
    refine ⟨hdef, fun π hπ ↦ ?_⟩
    let α := AffAut.toAut hπ
    have hEq : π = (α.toEquiv : Equiv.Perm (Fin d → F)) :=
      Equiv.ext fun x ↦ (AffAut.toAut_apply hπ x).symm
    rw [hEq]
    exact haut α
  tfae_have 3 → 1
  | ⟨hdef, hpres⟩ => (ffd_erlangen_characterisation G hFFD hd hcard hdef).mpr hpres
  tfae_finish

/-- **Theorem 4.2 (Dual inclusion theorem in the FFD setting)**: for two FFD coordinate
geometries `G, G'` on `Fin d → F` with `2 ≤ d` (and `2 < |F|` in the `.field` case),
`geomConc G ⊆ geomConc G'` holds if and only if `AffAut G' ≤ AffAut G`. -/
theorem ffd_dual_inclusion {k : BaseKind} {L : Language.{u, v}} {φ : k.lang →ᴸ L}
    {d : ℕ} {F : Type w} [L.Structure F] (G G' : CoordGeometry k φ d F)
    (hFFD : G.IsFFD) (hFFD' : G'.IsFFD) (hd : 2 ≤ d)
    (hcard : k = .field → 2 < Cardinal.mk F) :
    geomConc G ⊆ geomConc G' ↔ AffAut G' ≤ AffAut G := by
  refine ⟨affAut_le_of_geomConc_subset G G', fun hle ⟨n, R⟩ hR ↦ ?_⟩
  have hdef : let _ := φ.reduct F; IsBaseDefinable k.lang F R :=
    hFFD.isBaseDefinable_pure_of_mem_geomConcN hR
  have hpresG : Preserves (AffAut G) R := preserves_affAut_of_mem_geomConcN G hR
  have hpresG' : Preserves (AffAut G') R := fun α hα ↦ hpresG α (hle hα)
  exact (ffd_erlangen_characterisation G' hFFD' hd hcard hdef).mpr hpresG'

end MadaraszBaseline

section NonVacuityWitnesses

/-- `r2PlaneGeometry` is finitely field-definable. -/
theorem r2PlaneGeometry_isFFD :
    let _ : FirstOrder.Ring.CompatibleRing ℝ := FirstOrder.Ring.compatibleRingOfRing ℝ
    let _ : Language.order.Structure ℝ := Language.orderStructure ℝ
    let _ : (BaseKind.orderedField.lang).Structure ℝ := orderedFieldStructure ℝ
    r2PlaneGeometry.IsFFD := by
  let _ : FirstOrder.Ring.CompatibleRing ℝ := FirstOrder.Ring.compatibleRingOfRing ℝ
  let _ : Language.order.Structure ℝ := Language.orderStructure ℝ
  let _ : (BaseKind.orderedField.lang).Structure ℝ := orderedFieldStructure ℝ
  exact CoordGeometry.isFFD_of_id r2PlaneGeometry

/-- `q2PlaneGeometry` is finitely field-definable. -/
theorem q2PlaneGeometry_isFFD :
    let _ : FirstOrder.Ring.CompatibleRing ℚ := FirstOrder.Ring.compatibleRingOfRing ℚ
    let _ : Language.order.Structure ℚ := Language.orderStructure ℚ
    let _ : (BaseKind.orderedField.lang).Structure ℚ := orderedFieldStructure ℚ
    q2PlaneGeometry.IsFFD := by
  let _ : FirstOrder.Ring.CompatibleRing ℚ := FirstOrder.Ring.compatibleRingOfRing ℚ
  let _ : Language.order.Structure ℚ := Language.orderStructure ℚ
  let _ : (BaseKind.orderedField.lang).Structure ℚ := orderedFieldStructure ℚ
  exact CoordGeometry.isFFD_of_id q2PlaneGeometry

/-- `f3PlaneGeometry` is finitely field-definable. -/
theorem f3PlaneGeometry_isFFD :
    let _ : FirstOrder.Ring.CompatibleRing (ZMod 3) :=
      FirstOrder.Ring.compatibleRingOfRing (ZMod 3)
    f3PlaneGeometry.IsFFD := by
  let _ : FirstOrder.Ring.CompatibleRing (ZMod 3) :=
    FirstOrder.Ring.compatibleRingOfRing (ZMod 3)
  exact CoordGeometry.isFFD_of_id f3PlaneGeometry

/-- `r2PlaneGeometry` is semilinearly faithful over `ℝ`. -/
theorem r2PlaneGeometry_semilinearlyFaithful :
    let _ : FirstOrder.Ring.CompatibleRing ℝ := FirstOrder.Ring.compatibleRingOfRing ℝ
    let _ : Language.order.Structure ℝ := Language.orderStructure ℝ
    let _ : (BaseKind.orderedField.lang).Structure ℝ := orderedFieldStructure ℝ
    IsSemilinearlyFaithful r2PlaneGeometry := by
  let _ : FirstOrder.Ring.CompatibleRing ℝ := FirstOrder.Ring.compatibleRingOfRing ℝ
  let _ : Language.order.Structure ℝ := Language.orderStructure ℝ
  let _ : (BaseKind.orderedField.lang).Structure ℝ := orderedFieldStructure ℝ
  dsimp only
  rw [isSemilinearlyFaithful_iff]
  intro I U
  exact CoordGeometry.isSemilinearlyFaithful_of_id r2PlaneGeometry (by norm_num)
    (fun h ↦ by cases h) U

/-- `q2PlaneGeometry` is semilinearly faithful over `ℚ`. -/
theorem q2PlaneGeometry_semilinearlyFaithful :
    let _ : FirstOrder.Ring.CompatibleRing ℚ := FirstOrder.Ring.compatibleRingOfRing ℚ
    let _ : Language.order.Structure ℚ := Language.orderStructure ℚ
    let _ : (BaseKind.orderedField.lang).Structure ℚ := orderedFieldStructure ℚ
    IsSemilinearlyFaithful q2PlaneGeometry := by
  let _ : FirstOrder.Ring.CompatibleRing ℚ := FirstOrder.Ring.compatibleRingOfRing ℚ
  let _ : Language.order.Structure ℚ := Language.orderStructure ℚ
  let _ : (BaseKind.orderedField.lang).Structure ℚ := orderedFieldStructure ℚ
  dsimp only
  rw [isSemilinearlyFaithful_iff]
  intro I U
  exact CoordGeometry.isSemilinearlyFaithful_of_id q2PlaneGeometry (by norm_num)
    (fun h ↦ by cases h) U

/-- `f3PlaneGeometry` is semilinearly faithful over `ZMod 3`. -/
theorem f3PlaneGeometry_semilinearlyFaithful :
    let _ : FirstOrder.Ring.CompatibleRing (ZMod 3) :=
      FirstOrder.Ring.compatibleRingOfRing (ZMod 3)
    IsSemilinearlyFaithful f3PlaneGeometry := by
  let _ : FirstOrder.Ring.CompatibleRing (ZMod 3) :=
    FirstOrder.Ring.compatibleRingOfRing (ZMod 3)
  dsimp only
  rw [isSemilinearlyFaithful_iff]
  intro I U
  exact CoordGeometry.isSemilinearlyFaithful_of_id f3PlaneGeometry (by norm_num)
    (fun _ ↦ two_lt_mk_zmod_three) U

/-- Concrete Erlangen characterization for `r2PlaneGeometry`: a parameter-free ordered-field
definable relation on `ℝ²` is a concept of `r2PlaneGeometry` iff it is preserved by
`AffAut r2PlaneGeometry`. -/
theorem r2PlaneGeometry_erlangen {n : ℕ} {R : Set (Fin n → Fin 2 → ℝ)}
    (hR :
      let _ : FirstOrder.Ring.CompatibleRing ℝ := FirstOrder.Ring.compatibleRingOfRing ℝ
      let _ : Language.order.Structure ℝ := Language.orderStructure ℝ
      let _ : (BaseKind.orderedField.lang).Structure ℝ := orderedFieldStructure ℝ
      IsBaseDefinable BaseKind.orderedField.lang ℝ R) :
    let _ : FirstOrder.Ring.CompatibleRing ℝ := FirstOrder.Ring.compatibleRingOfRing ℝ
    let _ : Language.order.Structure ℝ := Language.orderStructure ℝ
    let _ : (BaseKind.orderedField.lang).Structure ℝ := orderedFieldStructure ℝ
    R ∈ geomConcN r2PlaneGeometry n ↔ Preserves (AffAut r2PlaneGeometry) R := by
  let _ : FirstOrder.Ring.CompatibleRing ℝ := FirstOrder.Ring.compatibleRingOfRing ℝ
  let _ : Language.order.Structure ℝ := Language.orderStructure ℝ
  let _ : (BaseKind.orderedField.lang).Structure ℝ := orderedFieldStructure ℝ
  exact semilinear_erlangen_characterisation r2PlaneGeometry
    r2PlaneGeometry_semilinearlyFaithful hR

/-- Concrete Erlangen characterization for `f3PlaneGeometry`: a parameter-free field-definable
relation on `(ZMod 3)²` is a concept of `f3PlaneGeometry` iff it is preserved by
`AffAut f3PlaneGeometry`. -/
theorem f3PlaneGeometry_erlangen {n : ℕ} {R : Set (Fin n → Fin 2 → ZMod 3)}
    (hR :
      let _ : FirstOrder.Ring.CompatibleRing (ZMod 3) :=
        FirstOrder.Ring.compatibleRingOfRing (ZMod 3)
      IsBaseDefinable BaseKind.field.lang (ZMod 3) R) :
    let _ : FirstOrder.Ring.CompatibleRing (ZMod 3) :=
      FirstOrder.Ring.compatibleRingOfRing (ZMod 3)
    R ∈ geomConcN f3PlaneGeometry n ↔ Preserves (AffAut f3PlaneGeometry) R := by
  let _ : FirstOrder.Ring.CompatibleRing (ZMod 3) :=
    FirstOrder.Ring.compatibleRingOfRing (ZMod 3)
  exact semilinear_erlangen_characterisation f3PlaneGeometry
    f3PlaneGeometry_semilinearlyFaithful hR

end NonVacuityWitnesses

end Papers.arxiv_2607_29366
