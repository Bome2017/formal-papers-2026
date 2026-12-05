module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sagar Dubey, "Quantum Entanglement Halves
   the Oblivious Update Bandwidth", arXiv:2605.19248, https://arxiv.org/abs/2605.19248. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.ArrayCode
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.LinearAlgebra.Vandermonde

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic


/-!
# MDS Storage Codes, Oblivious Updates, and the Classical NSR Lower Bound

Formalization of Sections 2.1, 2.2, and 3 of Dubey (`arXiv:2605.19248v2`):
- MDS storage generator families `Γ : Fin n → Matrix (Fin α) (Fin (α * k)) F` and their canonical
  equivalence with `TauCeti.IsMDSArrayCode`, reconstruction block matrices `P_i`, affine helper
  slices, and explicit `α`-interleaved Reed--Solomon MDS codes.
- Single-symbol (`IsSingleSymbolUpdate`) and `t`-symbol (`IsBoundedUpdate`) file modifications,
  together with the stale-node side-information reconciliation theorem when `α ≤ 2 * t`.
- Classical oblivious update protocols (`ClassicalObliviousUpdateProtocol`) and the classical
  Nakkiran--Shah--Rashmi lower bounds (`classical_lower_bound_of_le_two_mul` for general
  `α ≤ 2 * t` and `nsr_classical_lower_bound` for unconditional `α = 2` single-symbol updates; see
  `README.md#formalization-notes`).

## Main declarations

- `Papers.arxiv_2605_19248.codeOfGenerators`, `Papers.arxiv_2605_19248.stackedGenerator`,
  `Papers.arxiv_2605_19248.IsMDSGeneratorFamily`,
  `Papers.arxiv_2605_19248.isMDSGeneratorFamily_iff_isMDSArrayCode`:
  generator-matrix MDS codes and equivalence with `TauCeti.IsMDSArrayCode`.
- `Papers.arxiv_2605_19248.helperReconMatrix`,
  `Papers.arxiv_2605_19248.sum_helperReconMatrix_mulVec`,
  `Papers.arxiv_2605_19248.bijective_stale_on_affine_slice`:
  Section 5 reconstruction blocks `P_i` and Section 6 Step 1 affine-subspace bijection.
- `Papers.arxiv_2605_19248.interleavedRSGenerators`,
  `Papers.arxiv_2605_19248.isMDSGeneratorFamily_interleavedRS`:
  `α`-interleaved Reed--Solomon MDS storage codes for `k ≤ n ≤ |F|`.
- `Papers.arxiv_2605_19248.IsSingleSymbolUpdate`, `Papers.arxiv_2605_19248.IsBoundedUpdate`,
  `Papers.arxiv_2605_19248.exists_common_stale_share_of_le_two_mul`:
  update weight models and side-information reconciliation.
- `Papers.arxiv_2605_19248.ClassicalObliviousUpdateProtocol`,
  `Papers.arxiv_2605_19248.classical_lower_bound_of_le_two_mul`,
  `Papers.arxiv_2605_19248.nsr_classical_lower_bound`:
  Definition 1 and Theorem 2 (Classical lower bound).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2605.19248v2`), Section 2.1 (Storage Code), Section 2.2
(Definition 1, Oblivious update protocol), and Section 3 (Theorem 2, Classical Baseline).
-/

public section

namespace Papers.arxiv_2605_19248

noncomputable section

open Matrix

/-! ### 1. MDS storage generator families and `TauCeti.IsMDSArrayCode` equivalence -/

section StorageCode

/-- Linear encoding map `m ↦ (i ↦ Γ i *ᵥ m)` into `(Fin n → Fin α → F)`. -/
def storageEncodeLin {F : Type*} [Field F] {n α B : ℕ}
    (Γ : Fin n → Matrix (Fin α) (Fin B) F) :
    (Fin B → F) →ₗ[F] (Fin n → Fin α → F) :=
  LinearMap.pi fun i ↦ (Γ i).mulVecLin

/-- Evaluation of `storageEncodeLin`. -/
@[simp, grind =]
theorem storageEncodeLin_apply {F : Type*} [Field F] {n α B : ℕ}
    (Γ : Fin n → Matrix (Fin α) (Fin B) F) (m : Fin B → F) (i : Fin n) :
    storageEncodeLin Γ m i = Γ i *ᵥ m := by
  rfl

/-- Canonical `TauCeti.LinearArrayCode` spanned by a node-generator family `Γ`. -/
def codeOfGenerators {F : Type*} [Field F] {n α B : ℕ}
    (Γ : Fin n → Matrix (Fin α) (Fin B) F) :
    TauCeti.LinearArrayCode F (Fin n) (Fin α) :=
  LinearMap.range (storageEncodeLin Γ)

/-- Definitional unfolding of `codeOfGenerators`. -/
theorem codeOfGenerators_def {F : Type*} [Field F] {n α B : ℕ}
    (Γ : Fin n → Matrix (Fin α) (Fin B) F) :
    codeOfGenerators Γ = LinearMap.range (storageEncodeLin Γ) := by
  rfl

/-- Stacked `k`-node generator matrix `[Γ_{h 0}; …; Γ_{h (k - 1)}]` indexed by `Fin k × Fin α`. -/
def stackedGenerator {F : Type*} {n α B k : ℕ}
    (Γ : Fin n → Matrix (Fin α) (Fin B) F) (h : Fin k ↪ Fin n) :
    Matrix (Fin k × Fin α) (Fin B) F :=
  Matrix.of fun p j ↦ Γ (h p.1) p.2 j

/-- Entrywise evaluation of `stackedGenerator`. -/
@[simp, grind =]
theorem stackedGenerator_apply {F : Type*} {n α B k : ℕ}
    (Γ : Fin n → Matrix (Fin α) (Fin B) F) (h : Fin k ↪ Fin n)
    (p : Fin k × Fin α) (j : Fin B) :
    stackedGenerator Γ h p j = Γ (h p.1) p.2 j := by
  rfl

/-- Matrix-vector product of `stackedGenerator` evaluates node `h p.1` at symbol `p.2`. -/
@[simp, grind =]
theorem stackedGenerator_mulVec {F : Type*} [Field F] {n α B k : ℕ}
    (Γ : Fin n → Matrix (Fin α) (Fin B) F) (h : Fin k ↪ Fin n)
    (m : Fin B → F) (p : Fin k × Fin α) :
    (stackedGenerator Γ h *ᵥ m) p = (Γ (h p.1) *ᵥ m) p.2 := by
  rfl

/-- A node-generator family `Γ : Fin n → Matrix (Fin α) (Fin (α * k)) F` satisfies the MDS
property if `k ≤ n` and every `k`-node stacked generator is bijective. -/
def IsMDSGeneratorFamily {F : Type*} [Field F] {n α k : ℕ}
    (Γ : Fin n → Matrix (Fin α) (Fin (α * k)) F) : Prop :=
  k ≤ n ∧ ∀ h : Fin k ↪ Fin n, Function.Bijective (stackedGenerator Γ h).mulVecLin

/-- Characterization of `IsMDSGeneratorFamily`. -/
@[simp, grind =]
theorem isMDSGeneratorFamily_iff {F : Type*} [Field F] {n α k : ℕ}
    (Γ : Fin n → Matrix (Fin α) (Fin (α * k)) F) :
    IsMDSGeneratorFamily Γ ↔
      k ≤ n ∧ ∀ h : Fin k ↪ Fin n, Function.Bijective (stackedGenerator Γ h).mulVecLin := by
  rfl

/-- Linear equivalence `(Fin (α * k) → F) ≃ₗ[F] (Fin k → Fin α → F)` induced by a `k`-node MDS
helper tuple `h : Fin k ↪ Fin n`. -/
def mdsHelperEquiv {F : Type*} [Field F] {n α k : ℕ}
    {Γ : Fin n → Matrix (Fin α) (Fin (α * k)) F}
    (hMDS : IsMDSGeneratorFamily Γ) (h : Fin k ↪ Fin n) :
    (Fin (α * k) → F) ≃ₗ[F] (Fin k → Fin α → F) :=
  (LinearEquiv.ofBijective (stackedGenerator Γ h).mulVecLin (hMDS.2 h)).trans
    (LinearEquiv.curry F F (Fin k) (Fin α))

/-- Forward evaluation of `mdsHelperEquiv`. -/
@[simp, grind =]
theorem mdsHelperEquiv_apply {F : Type*} [Field F] {n α k : ℕ}
    {Γ : Fin n → Matrix (Fin α) (Fin (α * k)) F}
    (hMDS : IsMDSGeneratorFamily Γ) (h : Fin k ↪ Fin n)
    (m : Fin (α * k) → F) (i : Fin k) :
    mdsHelperEquiv hMDS h m i = Γ (h i) *ᵥ m := by
  ext r
  simp [mdsHelperEquiv]

/-- Inverse property of `mdsHelperEquiv` at helper `i`. -/
@[simp]
theorem mulVec_mdsHelperEquiv_symm {F : Type*} [Field F] {n α k : ℕ}
    {Γ : Fin n → Matrix (Fin α) (Fin (α * k)) F}
    (hMDS : IsMDSGeneratorFamily Γ) (h : Fin k ↪ Fin n)
    (d : Fin k → Fin α → F) (i : Fin k) :
    Γ (h i) *ᵥ (mdsHelperEquiv hMDS h).symm d = d i := by
  have h1 := congrFun (mdsHelperEquiv_apply hMDS h ((mdsHelperEquiv hMDS h).symm d) i)
  have h2 := (mdsHelperEquiv hMDS h).apply_symm_apply d
  exact (mdsHelperEquiv_apply hMDS h ((mdsHelperEquiv hMDS h).symm d) i).symm.trans
    (congrFun h2 i)

/-- Equivalence between `IsMDSGeneratorFamily Γ` and `TauCeti.IsMDSArrayCode (codeOfGenerators Γ) k`
together with full message dimension `α * k`. -/
theorem isMDSGeneratorFamily_iff_isMDSArrayCode {F : Type*} [Field F] {n α k : ℕ}
    (Γ : Fin n → Matrix (Fin α) (Fin (α * k)) F) :
    IsMDSGeneratorFamily Γ ↔
      Module.finrank F (codeOfGenerators Γ) = α * k ∧
        TauCeti.IsMDSArrayCode (codeOfGenerators Γ) k := by
  classical
  constructor
  · intro hMDS
    have hkn : k ≤ n := hMDS.1
    let h₀ : Fin k ↪ Fin n := Fin.castLEEmb hkn
    have hinj : Function.Injective (storageEncodeLin Γ) := by
      intro m₁ m₂ hm
      apply (mdsHelperEquiv hMDS h₀).injective
      ext i r
      simpa using congrFun (congrFun hm (h₀ i)) r
    let eCode : (Fin (α * k) → F) ≃ₗ[F] codeOfGenerators Γ :=
      LinearEquiv.ofInjective (storageEncodeLin Γ) hinj
    have hfin : Module.finrank F (codeOfGenerators Γ) = α * k := by
      rw [← eCode.finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
    refine ⟨hfin, ?_⟩
    rw [TauCeti.isMDSArrayCode_def, Fintype.card_fin]
    refine ⟨hkn, fun s hs ↦ ?_⟩
    have hcard : Fintype.card s = k := (Nat.card_eq_fintype_card (α := s)).symm.trans hs
    let es : Fin k ≃ s := (Fintype.equivFinOfCardEq hcard).symm
    let hsEmb : Fin k ↪ Fin n :=
      ⟨fun i ↦ (es i).1, fun i j hij ↦ es.injective (Subtype.ext hij)⟩
    let projS : codeOfGenerators Γ → (s → Fin α → F) := fun c i ↦ c.1 i.1
    have hcomp : ((Equiv.piCongrLeft' (fun _ ↦ Fin α → F) es).symm ∘ projS ∘ ⇑eCode) =
        ⇑(mdsHelperEquiv hMDS hsEmb) := by
      ext m i r
      simp [projS, eCode, hsEmb]
      rfl
    have hbij_comp : Function.Bijective
        ((Equiv.piCongrLeft' (fun _ ↦ Fin α → F) es).symm ∘ projS ∘ ⇑eCode) := by
      rw [hcomp]
      exact (mdsHelperEquiv hMDS hsEmb).bijective
    have hbij_proj_e : Function.Bijective (projS ∘ ⇑eCode) := by
      constructor
      · intro x y hxy
        exact hbij_comp.1 (congrArg ((Equiv.piCongrLeft' (fun _ ↦ Fin α → F) es).symm) hxy)
      · intro z
        obtain ⟨x, hx⟩ := hbij_comp.2 ((Equiv.piCongrLeft' (fun _ ↦ Fin α → F) es).symm z)
        exact ⟨x, (Equiv.piCongrLeft' (fun _ ↦ Fin α → F) es).symm.injective hx⟩
    constructor
    · intro c₁ c₂ hc
      obtain ⟨m₁, rfl⟩ := eCode.surjective c₁
      obtain ⟨m₂, rfl⟩ := eCode.surjective c₂
      exact congrArg eCode (hbij_proj_e.1 hc)
    · intro z
      obtain ⟨m, hm⟩ := hbij_proj_e.2 z
      exact ⟨eCode m, hm⟩
  · rintro ⟨hfin, hArr⟩
    rw [TauCeti.isMDSArrayCode_def, Fintype.card_fin] at hArr
    rcases hArr with ⟨hkn, hbijS⟩
    have hsurj : Function.Surjective (storageEncodeLin Γ).rangeRestrict :=
      LinearMap.surjective_rangeRestrict (storageEncodeLin Γ)
    have hfin_dom : Module.finrank F (Fin (α * k) → F) =
        Module.finrank F (codeOfGenerators Γ) := by
      rw [hfin, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
    have hinj_rr : Function.Injective (storageEncodeLin Γ).rangeRestrict :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin_dom).mpr hsurj
    let eCode : (Fin (α * k) → F) ≃ₗ[F] codeOfGenerators Γ :=
      LinearEquiv.ofBijective (storageEncodeLin Γ).rangeRestrict ⟨hinj_rr, hsurj⟩
    refine ⟨hkn, fun h ↦ ?_⟩
    let s : Set (Fin n) := Set.range h
    have hs : s.ncard = k := by
      rw [Set.ncard_range_of_injective h.injective, Nat.card_eq_fintype_card, Fintype.card_fin]
    have hbij_s := hbijS s hs
    let es : Fin k ≃ s := Equiv.ofInjective h h.injective
    let uncurryEq : (Fin k → Fin α → F) ≃ (Fin k × Fin α → F) :=
      (Equiv.curry (Fin k) (Fin α) F).symm
    have hfactor : ⇑(stackedGenerator Γ h).mulVecLin =
        uncurryEq ∘ (Equiv.piCongrLeft' (fun _ ↦ Fin α → F) es).symm ∘
          (fun c : codeOfGenerators Γ ↦ fun i : s ↦ c.1 i.1) ∘ ⇑eCode := by
      ext m ⟨i, r⟩
      simp [eCode, es, uncurryEq]
      rfl
    rw [hfactor]
    exact uncurryEq.bijective.comp
      ((Equiv.piCongrLeft' (fun _ ↦ Fin α → F) es).symm.bijective.comp
        (hbij_s.comp eCode.bijective))

/-- Extract a canonical generator family from any `TauCeti.IsMDSArrayCode C k`. -/
def generatorsOfMDSArrayCode {F : Type*} [Field F] {n α k : ℕ}
    {C : TauCeti.LinearArrayCode F (Fin n) (Fin α)} (hC : TauCeti.IsMDSArrayCode C k) :
    Fin n → Matrix (Fin α) (Fin (α * k)) F :=
  let hfin : Module.finrank F (Fin (α * k) → F) = Module.finrank F C := by
    rw [hC.finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_fin, Fintype.card_fin,
      mul_comm]
  let e : (Fin (α * k) → F) ≃ₗ[F] C := LinearEquiv.ofFinrankEq _ _ hfin
  fun i ↦ LinearMap.toMatrix' ((LinearMap.proj i).comp (C.subtype.comp e.toLinearMap))

/-- `generatorsOfMDSArrayCode hC` spans `C` and satisfies `IsMDSGeneratorFamily`. -/
theorem isMDSGeneratorFamily_generatorsOfMDSArrayCode {F : Type*} [Field F] {n α k : ℕ}
    {C : TauCeti.LinearArrayCode F (Fin n) (Fin α)} (hC : TauCeti.IsMDSArrayCode C k) :
    codeOfGenerators (generatorsOfMDSArrayCode hC) = C ∧
      IsMDSGeneratorFamily (generatorsOfMDSArrayCode hC) := by
  have hfin : Module.finrank F (Fin (α * k) → F) = Module.finrank F C := by
    rw [hC.finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_fin, Fintype.card_fin,
      mul_comm]
  let e : (Fin (α * k) → F) ≃ₗ[F] C := LinearEquiv.ofFinrankEq _ _ hfin
  have happly (m : Fin (α * k) → F) (i : Fin n) :
      generatorsOfMDSArrayCode hC i *ᵥ m = (e m).1 i := by
    change LinearMap.toMatrix' ((LinearMap.proj i).comp (C.subtype.comp e.toLinearMap)) *ᵥ m =
      (e m).1 i
    exact LinearMap.toMatrix'_mulVec _ m
  have hcode : codeOfGenerators (generatorsOfMDSArrayCode hC) = C := by
    ext x
    simp only [codeOfGenerators_def, LinearMap.mem_range]
    constructor
    · rintro ⟨m, rfl⟩
      have heq : storageEncodeLin (generatorsOfMDSArrayCode hC) m = (e m).1 := by
        ext i r; exact congrFun (happly m i) r
      rw [heq]
      exact (e m).2
    · intro hx
      refine ⟨e.symm ⟨x, hx⟩, ?_⟩
      ext i r
      rw [storageEncodeLin_apply, happly, e.apply_symm_apply]
  refine ⟨hcode, ?_⟩
  rw [isMDSGeneratorFamily_iff_isMDSArrayCode, hcode]
  refine ⟨?_, hC⟩
  rw [hC.finrank_eq, Fintype.card_fin, mul_comm]

/-- Helper-`i` reconstruction block matrix `P_i ∈ F^{α × α}` of Section 5 (`\label{eq:encoding}`).
-/
def helperReconMatrix {F : Type*} [Field F] {n α k : ℕ}
    {Γ : Fin n → Matrix (Fin α) (Fin (α * k)) F}
    (hMDS : IsMDSGeneratorFamily Γ) (s : Fin n) (h : Fin k ↪ Fin n) (i : Fin k) :
    Matrix (Fin α) (Fin α) F :=
  LinearMap.toMatrix'
    ((Γ s).mulVecLin.comp ((mdsHelperEquiv hMDS h).symm.toLinearMap.comp
      (LinearMap.single F (fun _ : Fin k ↦ Fin α → F) i)))

/-- Stale-node share equals the sum `∑ i, P_i *ᵥ (Γ (h i) *ᵥ m')` of helper reconstruction shares.
-/
theorem sum_helperReconMatrix_mulVec {F : Type*} [Field F] {n α k : ℕ}
    {Γ : Fin n → Matrix (Fin α) (Fin (α * k)) F}
    (hMDS : IsMDSGeneratorFamily Γ) (s : Fin n) (h : Fin k ↪ Fin n)
    (m' : Fin (α * k) → F) :
    ∑ i : Fin k, helperReconMatrix hMDS s h i *ᵥ (Γ (h i) *ᵥ m') = Γ s *ᵥ m' := by
  have hterm (i : Fin k) :
      helperReconMatrix hMDS s h i *ᵥ (Γ (h i) *ᵥ m') =
        Γ s *ᵥ (mdsHelperEquiv hMDS h).symm
          (LinearMap.single F (fun _ : Fin k ↦ Fin α → F) i (Γ (h i) *ᵥ m')) := by
    exact LinearMap.toMatrix'_mulVec
      ((Γ s).mulVecLin.comp ((mdsHelperEquiv hMDS h).symm.toLinearMap.comp
        (LinearMap.single F (fun _ : Fin k ↦ Fin α → F) i))) (Γ (h i) *ᵥ m')
  simp_rw [hterm, ← Matrix.mulVec_sum, ← map_sum]
  have hsum : (∑ i : Fin k,
      LinearMap.single F (fun _ : Fin k ↦ Fin α → F) i (Γ (h i) *ᵥ m')) =
      mdsHelperEquiv hMDS h m' := by
    ext j r
    rw [Finset.sum_apply, Finset.sum_apply, mdsHelperEquiv_apply]
    simp [LinearMap.single_apply, Pi.single_apply, apply_ite (fun f : Fin α → F ↦ f r)]
  rw [hsum, (mdsHelperEquiv hMDS h).symm_apply_apply]

/-- Unique file `m' : Fin (α * k) → F` having share `d_i` at helper `i` and fixed shares `d_star`
at all other helpers `j ≠ i` (Step 1 of `\label{thm:converse}` and `\label{thm:general_converse}`).
-/
def msgOfHelperShare {F : Type*} [Field F] {n α k : ℕ}
    {Γ : Fin n → Matrix (Fin α) (Fin (α * k)) F}
    (hMDS : IsMDSGeneratorFamily Γ) (h : Fin k ↪ Fin n) (i : Fin k)
    (d_star : {j : Fin k // j ≠ i} → Fin α → F) (d_i : Fin α → F) :
    Fin (α * k) → F :=
  (mdsHelperEquiv hMDS h).symm ((Equiv.piSplitAt i (fun _ : Fin k ↦ Fin α → F)).symm (d_i, d_star))

/-- `msgOfHelperShare` evaluates to `d_i` at helper `h i`. -/
@[simp]
theorem mulVec_msgOfHelperShare_self {F : Type*} [Field F] {n α k : ℕ}
    {Γ : Fin n → Matrix (Fin α) (Fin (α * k)) F}
    (hMDS : IsMDSGeneratorFamily Γ) (h : Fin k ↪ Fin n) (i : Fin k)
    (d_star : {j : Fin k // j ≠ i} → Fin α → F) (d_i : Fin α → F) :
    Γ (h i) *ᵥ msgOfHelperShare hMDS h i d_star d_i = d_i := by
  simp [msgOfHelperShare]

/-- `msgOfHelperShare` evaluates to `d_star ⟨j, hj⟩` at every helper `j ≠ i`. -/
@[simp]
theorem mulVec_msgOfHelperShare_ne {F : Type*} [Field F] {n α k : ℕ}
    {Γ : Fin n → Matrix (Fin α) (Fin (α * k)) F}
    (hMDS : IsMDSGeneratorFamily Γ) (h : Fin k ↪ Fin n) {i j : Fin k} (hj : j ≠ i)
    (d_star : {l : Fin k // l ≠ i} → Fin α → F) (d_i : Fin α → F) :
    Γ (h j) *ᵥ msgOfHelperShare hMDS h i d_star d_i = d_star ⟨j, hj⟩ := by
  simp [msgOfHelperShare, hj]

/-- **MDS affine-subspace bijection** (`\label{thm:converse}` Step 1 and
`\label{thm:general_converse}`): for any stale node `s ∉ Set.range h`, helper `i`, and fixed shares
`d_star` on `{j // j ≠ i}`, the map `d_i ↦ Γ s *ᵥ msgOfHelperShare hMDS h i d_star d_i` is a
bijection on `Fin α → F`. -/
theorem bijective_stale_on_affine_slice {F : Type*} [Field F] {n α k : ℕ}
    {Γ : Fin n → Matrix (Fin α) (Fin (α * k)) F}
    (hMDS : IsMDSGeneratorFamily Γ) {s : Fin n} {h : Fin k ↪ Fin n}
    (hs : s ∉ Set.range h) (i : Fin k)
    (d_star : {j : Fin k // j ≠ i} → Fin α → F) :
    Function.Bijective (fun d_i : Fin α → F ↦ Γ s *ᵥ msgOfHelperShare hMDS h i d_star d_i) := by
  classical
  let h' : Fin k ↪ Fin n :=
    ⟨Function.update h i s, fun a b hab ↦ by
      by_cases ha : a = i <;> by_cases hb : b = i
      · exact ha.trans hb.symm
      · subst ha
        simp only [Function.update_self, Function.update_of_ne hb] at hab
        exact (hs ⟨b, hab.symm⟩).elim
      · subst hb
        simp only [Function.update_self, Function.update_of_ne ha] at hab
        exact (hs ⟨a, hab⟩).elim
      · simp only [Function.update_of_ne ha, Function.update_of_ne hb] at hab
        exact h.injective hab⟩
  let invMap : (Fin α → F) → (Fin α → F) := fun y ↦
    Γ (h i) *ᵥ (mdsHelperEquiv hMDS h').symm
      ((Equiv.piSplitAt i (fun _ : Fin k ↦ Fin α → F)).symm (y, d_star))
  refine Function.bijective_iff_has_inverse.mpr ⟨invMap, ?_, ?_⟩
  · intro d_i
    dsimp only [invMap]
    set m := msgOfHelperShare hMDS h i d_star d_i
    suffices hm : (mdsHelperEquiv hMDS h').symm
        ((Equiv.piSplitAt i (fun _ : Fin k ↦ Fin α → F)).symm (Γ s *ᵥ m, d_star)) = m by
      rw [hm, mulVec_msgOfHelperShare_self]
    apply (mdsHelperEquiv hMDS h').injective
    rw [(mdsHelperEquiv hMDS h').apply_symm_apply]
    ext j r
    by_cases hj : j = i
    · subst hj
      have hh' : h' j = s := Function.update_self j s h
      simp [hh']
    · have hh' : h' j = h j := Function.update_of_ne hj s h
      simp [hh', hj, m]
  · intro y
    dsimp only
    set m := (mdsHelperEquiv hMDS h').symm
      ((Equiv.piSplitAt i (fun _ : Fin k ↦ Fin α → F)).symm (y, d_star))
    suffices hm : msgOfHelperShare hMDS h i d_star (invMap y) = m by
      rw [hm]
      have hself := mulVec_mdsHelperEquiv_symm hMDS h'
        ((Equiv.piSplitAt i (fun _ : Fin k ↦ Fin α → F)).symm (y, d_star)) i
      have hh' : h' i = s := Function.update_self i s h
      simpa [hh', m] using hself
    dsimp only [msgOfHelperShare]
    apply (mdsHelperEquiv hMDS h).injective
    rw [(mdsHelperEquiv hMDS h).apply_symm_apply]
    ext j r
    by_cases hj : j = i
    · subst hj
      simp [invMap, m]
    · have hne := mulVec_mdsHelperEquiv_symm hMDS h'
        ((Equiv.piSplitAt i (fun _ : Fin k ↦ Fin α → F)).symm (y, d_star)) j
      have hh' : h' j = h j := Function.update_of_ne hj s h
      have hsplit : (Equiv.piSplitAt i (fun _ : Fin k ↦ Fin α → F)).symm (y, d_star) j =
          d_star ⟨j, hj⟩ := by
        simp [Equiv.piSplitAt, hj]
      have hsplit2 : (Equiv.piSplitAt i (fun _ : Fin k ↦ Fin α → F)).symm (invMap y, d_star) j =
          d_star ⟨j, hj⟩ := by
        simp [Equiv.piSplitAt, hj]
      rw [hh', hsplit] at hne
      rw [hsplit2, mdsHelperEquiv_apply]
      exact (congrFun hne r).symm

/-- Explicit `α`-interleaved Reed--Solomon generator matrices over `F` for `n` distinct evaluation
points `pts : Fin n ↪ F` (`main.tex` line 133 and Step 5 of `\label{thm:general_achievability}`). -/
def interleavedRSGenerators {F : Type*} [Field F] {n : ℕ}
    (pts : Fin n ↪ F) (α k : ℕ) :
    Fin n → Matrix (Fin α) (Fin (α * k)) F :=
  fun i ↦ Matrix.of fun r j ↦
    if (finProdFinEquiv.symm j).1 = r then (pts i) ^ ((finProdFinEquiv.symm j).2 : ℕ) else 0

/-- Every `α`-interleaved Reed--Solomon generator family on distinct points with `k ≤ n` is MDS. -/
theorem isMDSGeneratorFamily_interleavedRS {F : Type*} [Field F] {n : ℕ}
    (pts : Fin n ↪ F) (α : ℕ) {k : ℕ} (hk : k ≤ n) :
    IsMDSGeneratorFamily (interleavedRSGenerators pts α k) := by
  refine ⟨hk, fun h ↦ ?_⟩
  have hfin_eq : Module.finrank F (Fin (α * k) → F) = Module.finrank F (Fin k × Fin α → F) := by
    simp [mul_comm]
  have hinj : Function.Injective
      (stackedGenerator (interleavedRSGenerators pts α k) h).mulVecLin := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro m hm
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hm
    have hv_zero (r : Fin α) : (fun c : Fin k ↦ m (finProdFinEquiv (r, c))) = 0 := by
      let v : Fin k → F := fun c ↦ m (finProdFinEquiv (r, c))
      have hvand : Matrix.vandermonde (pts ∘ h) *ᵥ v = 0 := by
        ext u
        have hu := congrFun hm (u, r)
        rw [Pi.zero_apply, stackedGenerator_mulVec] at hu
        rw [Pi.zero_apply, ← hu, Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct]
        rw [← finProdFinEquiv.sum_comp]
        simp only [interleavedRSGenerators, Matrix.of_apply, Equiv.symm_apply_apply,
          Matrix.vandermonde_apply, Function.comp_apply, v]
        rw [Fintype.sum_prod_type]
        rw [Finset.sum_eq_single r]
        · simp
        · intro r' _ hr'; simp [hr']
        · intro hr; exact (hr (Finset.mem_univ r)).elim
      have hdet : (Matrix.vandermonde (pts ∘ h)).det ≠ 0 := by
        rw [Matrix.det_vandermonde_ne_zero_iff]
        exact pts.injective.comp h.injective
      exact Matrix.eq_zero_of_mulVec_eq_zero hdet hvand
    ext j
    obtain ⟨⟨r, c⟩, rfl⟩ := finProdFinEquiv.surjective j
    exact congrFun (hv_zero r) c
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin_eq).mp hinj⟩

end StorageCode

/-! ### 2. Single-symbol updates, bounded-weight updates, and side-information reconciliation -/

section Updates

/-- Bounded-weight modification predicate: `m'` differs from `m` in at most `t` coordinates. -/
def IsBoundedUpdate {B : ℕ} {F : Type*} (t : ℕ) (m m' : Fin B → F) : Prop :=
  {j : Fin B | m' j ≠ m j}.ncard ≤ t

/-- Single-symbol modification predicate (`main.tex` line 137): either `m' = m` (no change) or
`m' = m + δ e_j` for a single coordinate `j : Fin B`. -/
def IsSingleSymbolUpdate {B : ℕ} {F : Type*} [AddCommGroup F] (m m' : Fin B → F) : Prop :=
  m' = m ∨ ∃ (j : Fin B) (δ : F), m' = m + Pi.single j δ

/-- Equivalence between `IsSingleSymbolUpdate` and Hamming distance `≤ 1` (`IsBoundedUpdate 1`). -/
@[simp, grind =]
theorem isBoundedUpdate_one_iff_isSingleSymbolUpdate {B : ℕ} {F : Type*} [AddCommGroup F]
    (m m' : Fin B → F) :
    IsBoundedUpdate 1 m m' ↔ IsSingleSymbolUpdate m m' := by
  classical
  unfold IsBoundedUpdate IsSingleSymbolUpdate
  by_cases h : m' = m
  · subst h
    simp
  · constructor
    · intro hle
      right
      have hne : ({j : Fin B | m' j ≠ m j}).Nonempty := by
        by_contra hemp
        apply h
        ext j
        by_contra hj
        exact hemp ⟨j, hj⟩
      obtain ⟨j₀, hj₀⟩ := hne
      refine ⟨j₀, m' j₀ - m j₀, ?_⟩
      ext j
      by_cases hj : j = j₀
      · subst hj; simp
      · have hnot : m' j = m j := by
          by_contra hne_j
          have h2 : 2 ≤ ({j : Fin B | m' j ≠ m j}).ncard := by
            calc 2 = ({j, j₀} : Finset (Fin B)).card := (Finset.card_pair hj).symm
              _ = (↑({j, j₀} : Finset (Fin B)) : Set (Fin B)).ncard :=
                  (Set.ncard_coe_finset _).symm
              _ ≤ ({x : Fin B | m' x ≠ m x}).ncard := by
                  refine Set.ncard_le_ncard ?_
                  intro x hx
                  rcases Finset.mem_insert.mp hx with rfl | hx'
                  · exact hne_j
                  · rw [Finset.mem_singleton.mp hx']
                    exact hj₀
          omega
        simp [Pi.single_eq_of_ne hj, hnot]
    · rintro (rfl | ⟨j₀, δ, rfl⟩)
      · exact (h rfl).elim
      · refine (Set.ncard_le_ncard (t := {j₀}) ?_).trans (by simp)
        intro j hj
        by_contra hne
        apply hj
        simp [Pi.single_eq_of_ne hne]

/-- Monotonicity of `IsBoundedUpdate` in the weight budget `t`. -/
theorem IsBoundedUpdate.mono {B : ℕ} {F : Type*} {t₁ t₂ : ℕ} (ht : t₁ ≤ t₂)
    {m m' : Fin B → F} (h : IsBoundedUpdate t₁ m m') : IsBoundedUpdate t₂ m m' :=
  h.trans ht

/-- Surjectivity of every single-node generator `Γ s` in an MDS family with `1 ≤ k`. -/
theorem surjective_mulVec_of_isMDSGeneratorFamily {F : Type*} [Field F] {n α k : ℕ}
    {Γ : Fin n → Matrix (Fin α) (Fin (α * k)) F}
    (hMDS : IsMDSGeneratorFamily Γ) (hk : 1 ≤ k) (s : Fin n) :
    Function.Surjective (Γ s).mulVecLin := by
  classical
  have hcard : k - 1 ≤ (Finset.univ.erase s).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ s), Finset.card_fin]
    have := hMDS.1; omega
  obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hcard
  let eT : Fin (k - 1) ≃ T := (Fintype.equivFinOfCardEq (by simp [hTcard])).symm
  let f : Fin k → Fin n := fun j ↦
    if hj : j.1 = 0 then s else (eT ⟨j.1 - 1, by omega⟩).1
  have hfinj : Function.Injective f := by
    intro a b hab
    by_cases ha : a.1 = 0 <;> by_cases hb : b.1 = 0
    · exact Fin.ext (ha.trans hb.symm)
    · simp only [f, ha, hb, ↓reduceDIte] at hab
      have hmem := hTsub (eT ⟨b.1 - 1, by omega⟩).2
      rw [← hab] at hmem
      exact (Finset.notMem_erase s Finset.univ hmem).elim
    · simp only [f, ha, hb, ↓reduceDIte] at hab
      have hmem := hTsub (eT ⟨a.1 - 1, by omega⟩).2
      rw [hab] at hmem
      exact (Finset.notMem_erase s Finset.univ hmem).elim
    · simp only [f, ha, hb, ↓reduceDIte] at hab
      have heq := eT.injective (Subtype.ext hab)
      have hval : a.1 - 1 = b.1 - 1 := congrArg Fin.val heq
      exact Fin.ext (by omega)
  let hEmb : Fin k ↪ Fin n := ⟨f, hfinj⟩
  intro y
  let j₀ : Fin k := ⟨0, hk⟩
  obtain ⟨m, hm⟩ := (mdsHelperEquiv hMDS hEmb).surjective (fun j ↦ if j = j₀ then y else 0)
  refine ⟨m, ?_⟩
  have h0 := congrFun hm j₀
  simpa [mdsHelperEquiv_apply, hEmb, f, j₀] using h0

/-- **Stale side-information reconciliation**: if `Γ` is an MDS generator family with `1 ≤ k` and
`α ≤ 2 * t`, then for any two updated files `m₁' m₂'`, there exist old files `m₁ m₂` within
Hamming distance `t` of `m₁'` and `m₂'` sharing the exact same stale-node value
`Γ s *ᵥ m₁ = Γ s *ᵥ m₂`. -/
theorem exists_common_stale_share_of_le_two_mul {F : Type*} [Field F] {n α k t : ℕ}
    {Γ : Fin n → Matrix (Fin α) (Fin (α * k)) F}
    (hMDS : IsMDSGeneratorFamily Γ) (hk : 1 ≤ k) (ht : α ≤ 2 * t)
    (s : Fin n) (m₁' m₂' : Fin (α * k) → F) :
    ∃ m₁ m₂ : Fin (α * k) → F,
      IsBoundedUpdate t m₁ m₁' ∧ IsBoundedUpdate t m₂ m₂' ∧ Γ s *ᵥ m₁ = Γ s *ᵥ m₂ := by
  classical
  have hsurj := surjective_mulVec_of_isMDSGeneratorFamily hMDS hk s
  let colVec : Fin (α * k) → (Fin α → F) := fun j ↦ Γ s *ᵥ Pi.single j 1
  have hspan : Submodule.span F (Set.range colVec) = ⊤ := by
    rw [eq_top_iff]
    intro y _
    obtain ⟨m, rfl⟩ := hsurj y
    have hm : m = ∑ j : Fin (α * k), m j • Pi.single j 1 := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    rw [Matrix.mulVecLin_apply, hm, Matrix.mulVec_sum]
    refine Submodule.sum_mem _ fun j _ ↦ ?_
    rw [Matrix.mulVec_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  obtain ⟨I, hIsub, hspanI, hlinI⟩ := exists_linearIndependent F (Set.range colVec)
  rw [hspan] at hspanI
  let bI : Module.Basis I F (Fin α → F) :=
    Module.Basis.mk hlinI (by rw [Subtype.range_coe, hspanI])
  have hIfin : I.Finite := (Set.finite_range colVec).subset hIsub
  let _ : Fintype I := hIfin.fintype
  have hcardI : Fintype.card I = α := by
    have hfr := Module.finrank_eq_card_basis bI
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hfr
    exact hfr.symm
  let eI : Fin α ≃ I := (Fintype.equivFinOfCardEq hcardI).symm
  let colIdx : Fin α → Fin (α * k) := fun r ↦ (hIsub (eI r).2).choose
  have hcolIdx (r : Fin α) : colVec (colIdx r) = (eI r).1 := (hIsub (eI r).2).choose_spec
  let v : Fin α → F := Γ s *ᵥ m₂' - Γ s *ᵥ m₁'
  let c : Fin α → F := fun r ↦ bI.repr v (eI r)
  have hv_sum : v = ∑ r : Fin α, c r • colVec (colIdx r) := by
    have hsum := bI.sum_repr v
    rw [← eI.sum_comp] at hsum
    simpa [bI, hcolIdx, c] using hsum.symm
  let S₁ : Finset (Fin α) := Finset.univ.filter fun r : Fin α ↦ r.1 < t
  let S₂ : Finset (Fin α) := Finset.univ.filter fun r : Fin α ↦ t ≤ r.1
  let m₁ : Fin (α * k) → F := m₁' + ∑ r ∈ S₂, c r • Pi.single (colIdx r) 1
  let m₂ : Fin (α * k) → F := m₂' - ∑ r ∈ S₁, c r • Pi.single (colIdx r) 1
  have hcardS₁ : S₁.card ≤ t := by
    calc S₁.card ≤ (Finset.range t).card := by
          refine Finset.card_le_card_of_injOn Fin.val (fun r hr ↦ ?_)
            (fun a _ b _ hab ↦ Fin.ext hab)
          exact Finset.mem_range.mpr (Finset.mem_filter.mp hr).2
      _ = t := Finset.card_range t
  have hcardS₂ : S₂.card ≤ t := by
    have hpart : S₁.card + S₂.card = α := by
      have hdisj : Disjoint S₁ S₂ :=
        Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ Nat.not_le_of_lt h1 h2
      have hunion : S₁ ∪ S₂ = Finset.univ := by
        ext r; simp [S₁, S₂, lt_or_ge]
      have hc := Finset.card_union_of_disjoint hdisj
      rw [hunion, Finset.card_fin] at hc
      exact hc.symm
    by_cases hlt : α ≤ t
    · calc S₂.card ≤ S₁.card + S₂.card := Nat.le_add_left _ _
        _ = α := hpart
        _ ≤ t := hlt
    · have hS₁_eq : S₁.card = t := by
        apply le_antisymm hcardS₁
        calc t = (Finset.range t).card := (Finset.card_range t).symm
          _ ≤ S₁.card := Finset.card_le_card_of_injOn
              (fun x : ℕ ↦ if hx : x < α then (⟨x, hx⟩ : Fin α) else ⟨0, by omega⟩)
              (fun x hx ↦ by
                have hxt := Finset.mem_range.mp hx
                have hxα : x < α := by omega
                simp [S₁, hxα, hxt])
              (fun x hx y hy hxy ↦ by
                have hxα : x < α := by have := Finset.mem_range.mp hx; omega
                have hyα : y < α := by have := Finset.mem_range.mp hy; omega
                simpa [hxα, hyα, Fin.ext_iff] using hxy)
      omega
  have hbound₁ : IsBoundedUpdate t m₁ m₁' := by
    refine (Set.ncard_le_ncard (t := ↑(S₂.image colIdx)) ?_).trans ?_
    · intro j hj
      change m₁' j ≠ m₁ j at hj
      by_contra hnot
      apply hj
      simp only [m₁, Pi.add_apply, Finset.sum_apply, Pi.smul_apply]
      have hzero : ∑ r ∈ S₂, c r • (Pi.single (colIdx r) (1 : F) : Fin (α * k) → F) j = 0 := by
        refine Finset.sum_eq_zero fun r hr ↦ ?_
        have hne : j ≠ colIdx r := fun heq ↦ hnot (Finset.mem_coe.mpr
          (Finset.mem_image.mpr ⟨r, hr, heq.symm⟩))
        simp [Pi.single_eq_of_ne hne]
      rw [hzero, add_zero]
    · rw [Set.ncard_coe_finset]
      exact Finset.card_image_le.trans hcardS₂
  have hbound₂ : IsBoundedUpdate t m₂ m₂' := by
    refine (Set.ncard_le_ncard (t := ↑(S₁.image colIdx)) ?_).trans ?_
    · intro j hj
      change m₂' j ≠ m₂ j at hj
      by_contra hnot
      apply hj
      simp only [m₂, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply]
      have hzero : ∑ r ∈ S₁, c r • (Pi.single (colIdx r) (1 : F) : Fin (α * k) → F) j = 0 := by
        refine Finset.sum_eq_zero fun r hr ↦ ?_
        have hne : j ≠ colIdx r := fun heq ↦ hnot (Finset.mem_coe.mpr
          (Finset.mem_image.mpr ⟨r, hr, heq.symm⟩))
        simp [Pi.single_eq_of_ne hne]
      rw [hzero, sub_zero]
    · rw [Set.ncard_coe_finset]
      exact Finset.card_image_le.trans hcardS₁
  refine ⟨m₁, m₂, hbound₁, hbound₂, ?_⟩
  have hdisj : Disjoint S₁ S₂ :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ Nat.not_le_of_lt h1 h2
  have hunion : S₁ ∪ S₂ = Finset.univ := by
    ext r; simp [S₁, S₂, lt_or_ge]
  have hsplit : ∑ r : Fin α, c r • colVec (colIdx r) =
      (∑ r ∈ S₁, c r • colVec (colIdx r)) + ∑ r ∈ S₂, c r • colVec (colIdx r) := by
    rw [← hunion, Finset.sum_union hdisj]
  have hm₁_val : Γ s *ᵥ m₁ = Γ s *ᵥ m₁' + ∑ r ∈ S₂, c r • colVec (colIdx r) := by
    simp only [m₁, Matrix.mulVec_add, Matrix.mulVec_sum, Matrix.mulVec_smul, colVec]
  have hm₂_val : Γ s *ᵥ m₂ = Γ s *ᵥ m₂' - ∑ r ∈ S₁, c r • colVec (colIdx r) := by
    simp only [m₂, Matrix.mulVec_sub, Matrix.mulVec_sum, Matrix.mulVec_smul, colVec]
  rw [hm₁_val, hm₂_val]
  have hv_def : Γ s *ᵥ m₂' - Γ s *ᵥ m₁' =
      (∑ r ∈ S₁, c r • colVec (colIdx r)) + ∑ r ∈ S₂, c r • colVec (colIdx r) :=
    hv_sum.trans hsplit
  abel_nf at hv_def ⊢
  linear_combination -hv_def

/-- Single-symbol specialization (`t = 1`): when `α ≤ 2`, any two updated files admit single-symbol
predecessors with identical stale-node side information. -/
theorem exists_common_stale_share_single_symbol {F : Type*} [Field F] {n α k : ℕ}
    {Γ : Fin n → Matrix (Fin α) (Fin (α * k)) F}
    (hMDS : IsMDSGeneratorFamily Γ) (hk : 1 ≤ k) (hα : α ≤ 2)
    (s : Fin n) (m₁' m₂' : Fin (α * k) → F) :
    ∃ m₁ m₂ : Fin (α * k) → F,
      IsSingleSymbolUpdate m₁ m₁' ∧ IsSingleSymbolUpdate m₂ m₂' ∧ Γ s *ᵥ m₁ = Γ s *ᵥ m₂ := by
  obtain ⟨m₁, m₂, h1, h2, heq⟩ :=
    exists_common_stale_share_of_le_two_mul hMDS hk (by omega : α ≤ 2 * 1) s m₁' m₂'
  exact ⟨m₁, m₂, (isBoundedUpdate_one_iff_isSingleSymbolUpdate m₁ m₁').mp h1,
    (isBoundedUpdate_one_iff_isSingleSymbolUpdate m₂ m₂').mp h2, heq⟩

end Updates

/-! ### 3. Classical oblivious update protocol and Theorem `\label{thm:nsr}` -/

section ClassicalBaseline

/-- Classical oblivious update protocol (Definition 1, `main.tex` lines 139–141): each helper `i`
maps its current share `Γ (h i) *ᵥ m'` to a finite alphabet `Msg i`, and stale node `s` decodes
`Γ s *ᵥ m'` from `Γ s *ᵥ m` and the received messages. -/
structure ClassicalObliviousUpdateProtocol.{u} {F : Type*} {n α k : ℕ}
    (Γ : Fin n → Matrix (Fin α) (Fin (α * k)) F) (s : Fin n) (h : Fin k ↪ Fin n) where
  /-- Classical message alphabet sent by helper `i`. -/
  Msg : Fin k → Type u
  /-- Finite alphabet instance for each helper message space. -/
  instFintypeMsg : ∀ i, Fintype (Msg i)
  /-- Oblivious helper encoder depending solely on helper `i`'s current share. -/
  enc : ∀ i : Fin k, (Fin α → F) → Msg i
  /-- Stale-node decoder using old share `Γ s *ᵥ m` and helper messages. -/
  dec : (Fin α → F) → (∀ i : Fin k, Msg i) → (Fin α → F)

attribute [instance] ClassicalObliviousUpdateProtocol.instFintypeMsg

/-- Correctness of a classical oblivious update protocol for `t`-symbol updates. -/
def ClassicalObliviousUpdateProtocol.CorrectBounded.{u} {F : Type*} [Field F] {n α k : ℕ}
    {Γ : Fin n → Matrix (Fin α) (Fin (α * k)) F} {s : Fin n} {h : Fin k ↪ Fin n}
    (P : ClassicalObliviousUpdateProtocol.{u} Γ s h) (t : ℕ) : Prop :=
  ∀ m m' : Fin (α * k) → F, IsBoundedUpdate t m m' →
    P.dec (Γ s *ᵥ m) (fun i ↦ P.enc i (Γ (h i) *ᵥ m')) = Γ s *ᵥ m'

/-- Correctness of a classical oblivious update protocol for single-symbol updates (Section 2.2). -/
def ClassicalObliviousUpdateProtocol.CorrectSingleSymbol.{u} {F : Type*} [Field F] {n α k : ℕ}
    {Γ : Fin n → Matrix (Fin α) (Fin (α * k)) F} {s : Fin n} {h : Fin k ↪ Fin n}
    (P : ClassicalObliviousUpdateProtocol.{u} Γ s h) : Prop :=
  ∀ m m' : Fin (α * k) → F, IsSingleSymbolUpdate m m' →
    P.dec (Γ s *ᵥ m) (fun i ↦ P.enc i (Γ (h i) *ᵥ m')) = Γ s *ᵥ m'

/-- Total classical update bandwidth `∑ i, log₂ |Msg i|` in bits. -/
def ClassicalObliviousUpdateProtocol.bandwidth.{u} {F : Type*} {n α k : ℕ}
    {Γ : Fin n → Matrix (Fin α) (Fin (α * k)) F} {s : Fin n} {h : Fin k ↪ Fin n}
    (P : ClassicalObliviousUpdateProtocol.{u} Γ s h) : ℝ :=
  ∑ i : Fin k, Real.logb 2 (Fintype.card (P.Msg i))

/-- General classical pigeonhole lower bound: when `α ≤ 2 * t`, every helper encoder `P.enc i` is
injective, so `|Msg i| ≥ |F| ^ α` and total bandwidth is at least `α * k * log₂ |F|`. -/
theorem classical_lower_bound_of_le_two_mul.{u} {F : Type*} [Field F] [Fintype F] {n α k t : ℕ}
    {Γ : Fin n → Matrix (Fin α) (Fin (α * k)) F}
    (hMDS : IsMDSGeneratorFamily Γ) (hk : 1 ≤ k) (ht : α ≤ 2 * t)
    {s : Fin n} {h : Fin k ↪ Fin n} (hs : s ∉ Set.range h)
    (P : ClassicalObliviousUpdateProtocol.{u} Γ s h) (hcorr : P.CorrectBounded t) :
    (∀ i : Fin k, (Fintype.card F) ^ α ≤ Fintype.card (P.Msg i)) ∧
      (α : ℝ) * (k : ℝ) * Real.logb 2 (Fintype.card F) ≤ P.bandwidth := by
  have hinj_enc (i : Fin k) : Function.Injective (P.enc i) := by
    intro d₁ d₂ hd
    let d_star : {j : Fin k // j ≠ i} → Fin α → F := fun _ ↦ 0
    let m₁' := msgOfHelperShare hMDS h i d_star d₁
    let m₂' := msgOfHelperShare hMDS h i d_star d₂
    obtain ⟨m₁, m₂, hb₁, hb₂, hstale⟩ :=
      exists_common_stale_share_of_le_two_mul hMDS hk ht s m₁' m₂'
    have hmsg : (fun j ↦ P.enc j (Γ (h j) *ᵥ m₁')) = (fun j ↦ P.enc j (Γ (h j) *ᵥ m₂')) := by
      ext j
      by_cases hj : j = i
      · subst hj
        simp [m₁', m₂', hd]
      · simp [m₁', m₂', mulVec_msgOfHelperShare_ne hMDS h hj]
    have hout₁ := hcorr m₁ m₁' hb₁
    have hout₂ := hcorr m₂ m₂' hb₂
    rw [hstale, hmsg] at hout₁
    exact (bijective_stale_on_affine_slice hMDS hs i d_star).1 (hout₁.symm.trans hout₂)
  have hcard (i : Fin k) : (Fintype.card F) ^ α ≤ Fintype.card (P.Msg i) := by
    simpa [Fintype.card_fun, Fintype.card_fin] using
      Fintype.card_le_of_injective (P.enc i) (hinj_enc i)
  refine ⟨hcard, ?_⟩
  have hFpos : 0 < Fintype.card F := Fintype.card_pos
  unfold ClassicalObliviousUpdateProtocol.bandwidth
  have hterm (i : Fin k) :
      (α : ℝ) * Real.logb 2 (Fintype.card F) ≤ Real.logb 2 (Fintype.card (P.Msg i)) := by
    have hpow_pos : (0 : ℝ) < ((Fintype.card F ^ α : ℕ) : ℝ) := by positivity
    have hleR : ((Fintype.card F ^ α : ℕ) : ℝ) ≤ (Fintype.card (P.Msg i) : ℝ) := by
      exact_mod_cast hcard i
    calc (α : ℝ) * Real.logb 2 (Fintype.card F)
        = Real.logb 2 ((Fintype.card F : ℝ) ^ α) := (Real.logb_pow 2 (Fintype.card F) α).symm
      _ = Real.logb 2 ((Fintype.card F ^ α : ℕ) : ℝ) := by push_cast; rfl
      _ ≤ Real.logb 2 (Fintype.card (P.Msg i)) :=
          Real.logb_le_logb_of_le (by norm_num) hpow_pos hleR
  calc (α : ℝ) * (k : ℝ) * Real.logb 2 (Fintype.card F)
      = ∑ _ : Fin k, (α : ℝ) * Real.logb 2 (Fintype.card F) := by
          simp [mul_comm (k : ℝ), mul_assoc]
    _ ≤ ∑ i : Fin k, Real.logb 2 (Fintype.card (P.Msg i)) := Finset.sum_le_sum fun i _ ↦ hterm i

/-- **Theorem `\label{thm:nsr}` (Nakkiran--Shah--Rashmi classical lower bound, Section 3)**:
for any `(n, k)` MDS storage code over `ZMod q` with `α = 2`, `1 ≤ k`, and stale node
`s ∉ Set.range h`, any classical single-symbol oblivious update protocol requires
`q ^ 2 ≤ |Msg i|` per helper and total classical bandwidth `γ_u ≥ 2 * k * log₂ q`. -/
theorem nsr_classical_lower_bound.{u} {q n k : ℕ} [Fact (Nat.Prime q)]
    {Γ : Fin n → Matrix (Fin 2) (Fin (2 * k)) (ZMod q)}
    (hMDS : IsMDSGeneratorFamily Γ) (hk : 1 ≤ k)
    {s : Fin n} {h : Fin k ↪ Fin n} (hs : s ∉ Set.range h)
    (P : ClassicalObliviousUpdateProtocol.{u} Γ s h) (hcorr : P.CorrectSingleSymbol) :
    (∀ i : Fin k, q ^ 2 ≤ Fintype.card (P.Msg i)) ∧
      2 * (k : ℝ) * Real.logb 2 q ≤ P.bandwidth := by
  have hcorr1 : P.CorrectBounded 1 := fun m m' hm ↦
    hcorr m m' ((isBoundedUpdate_one_iff_isSingleSymbolUpdate m m').mp hm)
  have hres :=
    classical_lower_bound_of_le_two_mul hMDS hk (Nat.le_refl 2) hs P hcorr1
  rcases hres with ⟨hcard, hbw⟩
  rw [ZMod.card q] at hcard hbw
  push_cast at hbw
  exact ⟨hcard, hbw⟩

end ClassicalBaseline

end

end Papers.arxiv_2605_19248
