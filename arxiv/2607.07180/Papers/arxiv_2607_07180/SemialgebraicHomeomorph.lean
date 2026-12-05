module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuxuan Xiao, "Schanuel Integration and
   Euler Characteristic of Semi-algebraic Sets", arXiv:2607.07180,
   https://arxiv.org/abs/2607.07180. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Image

import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Topology

/-!
# Semialgebraic Homeomorphisms, Open Cubes, and Snoc Cells

Formalization of open unit cubes, semialgebraic homeomorphisms, coordinate reversal between
`Fin.cons`/`Fin.tail` and `Fin.snoc`/`Fin.init`, and graph/band cell semialgebraic
homeomorphisms in `Fin.snoc` coordinates (`arXiv:2607.07180`, Section 3, lines 262--290).

## Main declarations

- **Open cubes & semialgebraic homeomorphisms**: `openCube`, `isSemialgebraic_openCube`,
  `isOpen_openCube`, `openCube_nonempty`, `subtypeExtend`, `IsSemialgebraicHomeomorph`,
  `IsSemialgebraicHomeomorph.refl`, `IsSemialgebraicHomeomorph.symm`,
  `IsSemialgebraicHomeomorph.trans`, `isSemialgebraicHomeomorph_setCongr`,
  `isSemialgebraicHomeomorph_of_linearEquiv`, `isSemialgebraicHomeomorph_piCongrLeft`.
- **Coordinate reversal**: `revCoord`, `revPoly`, `isSemialgebraic_image_revCoord`,
  `isSemialgebraicHomeomorph_revCoord`.
- **Graph and band cells**: `snocGraphCell`, `snocBandCell`, `snocStackCells`, `snocProdIoo`,
  `isSemialgebraic_snocGraphCell`, `isSemialgebraic_snocBandCell`, `isSemialgebraic_snocProdIoo`,
  `isSemialgebraicHomeomorph_snocGraphCell`, `isSemialgebraicHomeomorph_snocBandCell`,
  `isSemialgebraicHomeomorph_snocProdIoo_lift`.

## Source correspondence

`Euler_Characteristic_of_Semi_Algebraic_Sets.tex` (Section 3,
lines 262--290). Source discrepancies: none.
-/

@[expose] public section

open Function MvPolynomial Set Topology

namespace Papers.arxiv_2607_07180

/-! ### Section 1: Open Cubes and Semialgebraic Homeomorphisms -/

section SemialgebraicHomeomorph

/-- The open unit `d`-cube `(0, 1)^d ⊆ Fin d → ℝ` (for `d = 0`, the singleton `Set.univ`). -/
def openCube (d : ℕ) : Set (Fin d → ℝ) :=
  {x : Fin d → ℝ | ∀ i : Fin d, x i ∈ Set.Ioo (0 : ℝ) 1}

theorem openCube_def (d : ℕ) :
    openCube d = {x : Fin d → ℝ | ∀ i : Fin d, x i ∈ Set.Ioo (0 : ℝ) 1} := rfl

@[simp, grind =] theorem mem_openCube_iff {d : ℕ} {x : Fin d → ℝ} :
    x ∈ openCube d ↔ ∀ i : Fin d, 0 < x i ∧ x i < 1 := Iff.rfl

@[simp] theorem openCube_zero : openCube 0 = Set.univ := by
  ext x; simp

/-- Every open unit cube `(0, 1)^d` is semialgebraic. -/
theorem isSemialgebraic_openCube (d : ℕ) : TauCeti.IsSemialgebraic (openCube d) := by
  have heq : openCube d = ⋂ i : Fin d,
      ({x : Fin d → ℝ | MvPolynomial.eval x 0 < MvPolynomial.eval x (X i)} ∩
       {x : Fin d → ℝ | MvPolynomial.eval x (X i) < MvPolynomial.eval x 1}) := by
    ext x; simp [openCube_def]
  rw [heq]
  exact TauCeti.IsSemialgebraic.iInter fun i ↦
    (TauCeti.isSemialgebraic_eval_lt 0 (X i)).inter (TauCeti.isSemialgebraic_eval_lt (X i) 1)

/-- Every open unit cube `(0, 1)^d` is open in `Fin d → ℝ`. -/
theorem isOpen_openCube (d : ℕ) : IsOpen (openCube d) := by
  have heq : openCube d = Set.univ.pi fun _ : Fin d ↦ Set.Ioo (0 : ℝ) 1 := by
    ext x; simp [openCube_def]
  rw [heq]; exact isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo

/-- Every open unit cube `(0, 1)^d` is nonempty. -/
theorem openCube_nonempty (d : ℕ) : (openCube d).Nonempty :=
  ⟨fun _ ↦ 1 / 2, fun _ ↦ ⟨by norm_num, by norm_num⟩⟩

/-- Extend a map `A → B` on subtypes to an ambient map `(Fin n → ℝ) → (Fin m → ℝ)` by `0` off
`A`. -/
noncomputable def subtypeExtend {n m : ℕ} {A : Set (Fin n → ℝ)} {B : Set (Fin m → ℝ)}
    (f : A → B) (x : Fin n → ℝ) : Fin m → ℝ :=
  by classical exact if hx : x ∈ A then (f ⟨x, hx⟩ : Fin m → ℝ) else 0

theorem subtypeExtend_def {n m : ℕ} {A : Set (Fin n → ℝ)} {B : Set (Fin m → ℝ)}
    (f : A → B) (x : Fin n → ℝ) :
    subtypeExtend f x =
      @dite _ (x ∈ A) (Classical.propDecidable _) (fun hx ↦ (f ⟨x, hx⟩ : Fin m → ℝ))
        (fun _ ↦ 0) :=
  rfl

theorem subtypeExtend_apply_of_mem {n m : ℕ} {A : Set (Fin n → ℝ)} {B : Set (Fin m → ℝ)}
    (f : A → B) {x : Fin n → ℝ} (hx : x ∈ A) :
    subtypeExtend f x = (f ⟨x, hx⟩ : Fin m → ℝ) := by
  classical simp [subtypeExtend, hx]

/-- A homeomorphism `ψ : A ≃ₜ B` between subsets of Euclidean spaces is a **semialgebraic
homeomorphism** (or semialgebraic isomorphism) when `A` is semialgebraic and the graph of `ψ`
over `A` is semialgebraic. -/
def IsSemialgebraicHomeomorph {n m : ℕ} {A : Set (Fin n → ℝ)} {B : Set (Fin m → ℝ)}
    (ψ : A ≃ₜ B) : Prop :=
  TauCeti.IsSemialgebraicOn (subtypeExtend ψ) A

theorem isSemialgebraicHomeomorph_def {n m : ℕ} {A : Set (Fin n → ℝ)} {B : Set (Fin m → ℝ)}
    (ψ : A ≃ₜ B) :
    IsSemialgebraicHomeomorph ψ = TauCeti.IsSemialgebraicOn (subtypeExtend ψ) A := rfl

theorem IsSemialgebraicHomeomorph.isSemialgebraic_dom {n m : ℕ} {A : Set (Fin n → ℝ)}
    {B : Set (Fin m → ℝ)} {ψ : A ≃ₜ B} (hψ : IsSemialgebraicHomeomorph ψ) :
    TauCeti.IsSemialgebraic A := hψ.isSemialgebraic

theorem IsSemialgebraicHomeomorph.isSemialgebraic_cod {n m : ℕ} {A : Set (Fin n → ℝ)}
    {B : Set (Fin m → ℝ)} {ψ : A ≃ₜ B} (hψ : IsSemialgebraicHomeomorph ψ) :
    TauCeti.IsSemialgebraic B := by
  have himg : subtypeExtend ψ '' A = B := by
    ext y; refine ⟨?_, fun hy ↦ ?_⟩
    · rintro ⟨x, hx, rfl⟩; rw [subtypeExtend_apply_of_mem _ hx]; exact (ψ ⟨x, hx⟩).2
    · refine ⟨(ψ.symm ⟨y, hy⟩ : Fin n → ℝ), (ψ.symm ⟨y, hy⟩).2, ?_⟩
      rw [subtypeExtend_apply_of_mem _ (ψ.symm ⟨y, hy⟩).2, Subtype.coe_eta, ψ.apply_symm_apply]
  rw [← himg]; exact hψ.isSemialgebraic_image

/-- The identity homeomorphism on a semialgebraic set is a semialgebraic homeomorphism. -/
theorem IsSemialgebraicHomeomorph.refl {n : ℕ} {A : Set (Fin n → ℝ)}
    (hA : TauCeti.IsSemialgebraic A) : IsSemialgebraicHomeomorph (Homeomorph.refl A) := by
  refine (TauCeti.isSemialgebraicMap_id.isSemialgebraicOn hA).congr fun x hx ↦ ?_
  rw [subtypeExtend_apply_of_mem _ hx]; rfl

/-- The inverse of a semialgebraic homeomorphism is a semialgebraic homeomorphism. -/
theorem IsSemialgebraicHomeomorph.symm {n m : ℕ} {A : Set (Fin n → ℝ)} {B : Set (Fin m → ℝ)}
    {ψ : A ≃ₜ B} (hψ : IsSemialgebraicHomeomorph ψ) :
    IsSemialgebraicHomeomorph ψ.symm := by
  refine TauCeti.isSemialgebraicOn_def.mpr ⟨hψ.isSemialgebraic_cod, ?_⟩
  have hswap := hψ.graph.preimage_comp (Equiv.sumComm (Fin n) (Fin m))
  convert hswap using 1
  ext z
  rw [TauCeti.mem_preimage_sumArrowEquivProdArrow_graphOn, Set.mem_preimage,
    TauCeti.mem_preimage_sumArrowEquivProdArrow_graphOn]
  have hc1 : (z ∘ ⇑(Equiv.sumComm (Fin n) (Fin m))) ∘ Sum.inl = z ∘ Sum.inr := by
    ext i; rfl
  have hc2 : (z ∘ ⇑(Equiv.sumComm (Fin n) (Fin m))) ∘ Sum.inr = z ∘ Sum.inl := by
    ext i; rfl
  rw [hc1, hc2]
  constructor
  · rintro ⟨hyB, hfy⟩
    have hxA : z ∘ Sum.inr ∈ A := by
      have hmem := (ψ.symm ⟨z ∘ Sum.inl, hyB⟩).2
      rwa [← subtypeExtend_apply_of_mem (⇑ψ.symm) hyB, hfy] at hmem
    refine ⟨hxA, ?_⟩
    rw [subtypeExtend_apply_of_mem (⇑ψ) hxA]
    have hinv : (⟨z ∘ Sum.inr, hxA⟩ : A) = ψ.symm ⟨z ∘ Sum.inl, hyB⟩ :=
      Subtype.ext (hfy.symm.trans (subtypeExtend_apply_of_mem (⇑ψ.symm) hyB))
    calc
      (ψ ⟨z ∘ Sum.inr, hxA⟩ : Fin m → ℝ) = (ψ (ψ.symm ⟨z ∘ Sum.inl, hyB⟩) : Fin m → ℝ) :=
        congrArg (fun p : A ↦ (ψ p : Fin m → ℝ)) hinv
      _ = z ∘ Sum.inl := congrArg Subtype.val (ψ.apply_symm_apply ⟨z ∘ Sum.inl, hyB⟩)
  · rintro ⟨hxA, hfx⟩
    have hyB : z ∘ Sum.inl ∈ B := by
      have hmem := (ψ ⟨z ∘ Sum.inr, hxA⟩).2
      rwa [← subtypeExtend_apply_of_mem (⇑ψ) hxA, hfx] at hmem
    refine ⟨hyB, ?_⟩
    rw [subtypeExtend_apply_of_mem (⇑ψ.symm) hyB]
    have hinv : (⟨z ∘ Sum.inl, hyB⟩ : B) = ψ ⟨z ∘ Sum.inr, hxA⟩ :=
      Subtype.ext (hfx.symm.trans (subtypeExtend_apply_of_mem (⇑ψ) hxA))
    calc
      (ψ.symm ⟨z ∘ Sum.inl, hyB⟩ : Fin n → ℝ) = (ψ.symm (ψ ⟨z ∘ Sum.inr, hxA⟩) : Fin n → ℝ) :=
        congrArg (fun p : B ↦ (ψ.symm p : Fin n → ℝ)) hinv
      _ = z ∘ Sum.inr := congrArg Subtype.val (ψ.symm_apply_apply ⟨z ∘ Sum.inr, hxA⟩)

/-- The composition of two semialgebraic homeomorphisms is a semialgebraic homeomorphism. -/
theorem IsSemialgebraicHomeomorph.trans {n m k : ℕ} {A : Set (Fin n → ℝ)}
    {B : Set (Fin m → ℝ)} {C : Set (Fin k → ℝ)} {ψ₁ : A ≃ₜ B} {ψ₂ : B ≃ₜ C}
    (h₁ : IsSemialgebraicHomeomorph ψ₁) (h₂ : IsSemialgebraicHomeomorph ψ₂) :
    IsSemialgebraicHomeomorph (ψ₁.trans ψ₂) := by
  have hcomp := h₂.comp h₁ fun x hx ↦ by
    rw [subtypeExtend_apply_of_mem _ hx]; exact (ψ₁ ⟨x, hx⟩).2
  refine hcomp.congr fun x hx ↦ ?_
  rw [Function.comp_apply, subtypeExtend_apply_of_mem _ hx,
    subtypeExtend_apply_of_mem _ ((ψ₁ ⟨x, hx⟩).2),
    subtypeExtend_apply_of_mem _ hx, Subtype.coe_eta]
  rfl

/-- `Homeomorph.setCongr` on a semialgebraic set is a semialgebraic homeomorphism. -/
theorem isSemialgebraicHomeomorph_setCongr {n : ℕ} {A B : Set (Fin n → ℝ)}
    (hA : TauCeti.IsSemialgebraic A) (hAB : A = B) :
    IsSemialgebraicHomeomorph (Homeomorph.setCongr hAB) := by
  subst hAB; exact .refl hA

/-- Canonical homeomorphism induced by a linear equivalence `(Fin n → ℝ) ≃ₗ[ℝ] (Fin m → ℝ)`. -/
noncomputable def linearEquivToHomeomorph {n m : ℕ}
    (e : (Fin n → ℝ) ≃ₗ[ℝ] (Fin m → ℝ)) : (Fin n → ℝ) ≃ₜ (Fin m → ℝ) where
  toEquiv := e.toEquiv
  continuous_toFun := LinearMap.continuous_of_finiteDimensional e.toLinearMap
  continuous_invFun := LinearMap.continuous_of_finiteDimensional e.symm.toLinearMap

/-- Restriction of a linear isomorphism `(Fin n → ℝ) ≃ₗ[ℝ] (Fin m → ℝ)` to a semialgebraic set
`A` onto `e '' A` is a semialgebraic homeomorphism. -/
theorem isSemialgebraicHomeomorph_of_linearEquiv {n m : ℕ} (e : (Fin n → ℝ) ≃ₗ[ℝ] (Fin m → ℝ))
    {A : Set (Fin n → ℝ)} (hA : TauCeti.IsSemialgebraic A) :
    IsSemialgebraicHomeomorph ((linearEquivToHomeomorph e).sets (by
      ext x; exact ⟨fun hx ↦ Set.mem_image_of_mem _ hx,
        fun ⟨y, hy, hyx⟩ ↦ e.injective hyx ▸ hy⟩) : A ≃ₜ (e '' A)) := by
  have hep : ∃ p : Fin m → MvPolynomial (Fin n) ℝ, ∀ x, e x = fun i ↦ eval x (p i) := by
    refine ⟨fun i ↦ ∑ j : Fin n, C (e (Pi.single j 1) i) * X j, fun x ↦ funext fun i ↦ ?_⟩
    have hx : x = ∑ j : Fin n, x j • Pi.single j 1 := by
      ext k; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hx]
    simp [map_sum, map_smul, Finset.sum_apply, mul_comm]
  rcases hep with ⟨p, hp⟩
  refine (TauCeti.isSemialgebraicOn_eval p hA).congr fun x hx ↦ ?_
  dsimp only; rw [subtypeExtend_apply_of_mem _ hx, ← hp x]; rfl

/-- Semialgebraic homeomorphism induced by a coordinate equivalence `Fin n ≃ Fin m`. -/
theorem isSemialgebraicHomeomorph_piCongrLeft {n m : ℕ} (e : Fin n ≃ Fin m)
    {A : Set (Fin n → ℝ)} (hA : TauCeti.IsSemialgebraic A) :
    IsSemialgebraicHomeomorph ((Homeomorph.piCongrLeft (Y := fun _ ↦ ℝ) e).sets (by
      ext x
      exact ⟨fun hx ↦ Set.mem_image_of_mem _ hx,
        fun ⟨y, hy, hyx⟩ ↦ (Homeomorph.piCongrLeft (Y := fun _ ↦ ℝ) e).injective hyx ▸ hy⟩) :
      A ≃ₜ ((Homeomorph.piCongrLeft (Y := fun _ ↦ ℝ) e) '' A)) := by
  let L : (Fin n → ℝ) ≃ₗ[ℝ] (Fin m → ℝ) := LinearEquiv.piCongrLeft ℝ (fun _ ↦ ℝ) e
  have hsets := isSemialgebraicHomeomorph_of_linearEquiv L hA
  refine hsets.congr fun x hx ↦ ?_
  rw [subtypeExtend_apply_of_mem _ hx, subtypeExtend_apply_of_mem _ hx]
  rfl

end SemialgebraicHomeomorph

/-! ### Section 2: Coordinate Reversal (`Fin.cons` / `Fin.tail` ↔ `Fin.snoc` / `Fin.init`) -/

section CoordinateReversal

/-- Coordinate-reversal homeomorphism `x ↦ (i ↦ x (Fin.rev i))` on `Fin n → ℝ`. -/
def revCoord (n : ℕ) : (Fin n → ℝ) ≃ₜ (Fin n → ℝ) :=
  Homeomorph.piCongrLeft (Y := fun _ ↦ ℝ) Fin.revPerm

@[simp] theorem revCoord_apply {n : ℕ} (x : Fin n → ℝ) (i : Fin n) :
    revCoord n x i = x (Fin.rev i) := by
  change Equiv.piCongrLeft (fun _ : Fin n ↦ ℝ) Fin.revPerm x i = x (Fin.rev i)
  have heq : i = Fin.revPerm (Fin.rev i) := by simp
  conv_lhs => rw [heq]
  rw [Equiv.piCongrLeft_apply_apply]

@[simp] theorem revCoord_symm (n : ℕ) : (revCoord n).symm = revCoord n := by
  ext x i
  change x (Fin.revPerm i) = revCoord n x i
  simp [revCoord_apply]

@[simp] theorem revCoord_involutive {n : ℕ} (x : Fin n → ℝ) :
    revCoord n (revCoord n x) = x := by
  ext i; simp

theorem revCoord_cons {n : ℕ} (t : ℝ) (x : Fin n → ℝ) :
    revCoord (n + 1) (Fin.cons t x) = Fin.snoc (revCoord n x) t := by
  ext i; cases i using Fin.lastCases with
  | cast j => simp [Fin.rev_castSucc]
  | last => simp

theorem revCoord_snoc {n : ℕ} (x : Fin n → ℝ) (t : ℝ) :
    revCoord (n + 1) (Fin.snoc x t) = Fin.cons t (revCoord n x) := by
  rw [← revCoord_involutive (Fin.cons t (revCoord n x)), revCoord_cons, revCoord_involutive]

theorem tail_revCoord {n : ℕ} (y : Fin (n + 1) → ℝ) :
    Fin.tail (revCoord (n + 1) y) = revCoord n (Fin.init y) := by
  ext j; simp [Fin.tail, Fin.init, Fin.rev_succ]

theorem init_revCoord {n : ℕ} (y : Fin (n + 1) → ℝ) :
    Fin.init (revCoord (n + 1) y) = revCoord n (Fin.tail y) := by
  ext j; simp [Fin.init, Fin.tail, Fin.rev_castSucc]

@[simp] theorem isSemialgebraic_image_revCoord {n : ℕ} {A : Set (Fin n → ℝ)} :
    TauCeti.IsSemialgebraic (revCoord n '' A) ↔ TauCeti.IsSemialgebraic A := by
  have hrev : ∀ y : Fin n → ℝ, revCoord n y = y ∘ Fin.revPerm :=
    fun y ↦ funext (revCoord_apply y)
  have himg : revCoord n '' A = (fun x : Fin n → ℝ ↦ x ∘ Fin.revPerm) ⁻¹' A := by
    ext y; refine ⟨?_, fun hy ↦ ⟨revCoord n y, ?_, revCoord_involutive y⟩⟩
    · rintro ⟨x, hx, rfl⟩
      rw [Set.mem_preimage, ← hrev, revCoord_involutive]; exact hx
    · rw [Set.mem_preimage] at hy
      rw [hrev]; exact hy
  rw [himg]
  exact TauCeti.isSemialgebraic_preimage_comp_equiv Fin.revPerm

theorem isSemialgebraicHomeomorph_revCoord {n : ℕ} {A : Set (Fin n → ℝ)}
    (hA : TauCeti.IsSemialgebraic A) :
    IsSemialgebraicHomeomorph ((revCoord n).sets (by
      ext x
      exact ⟨fun hx ↦ Set.mem_image_of_mem _ hx,
        fun ⟨y, hy, hyx⟩ ↦ (revCoord n).injective hyx ▸ hy⟩) : A ≃ₜ (revCoord n '' A)) :=
  isSemialgebraicHomeomorph_piCongrLeft Fin.revPerm hA

/-- Variable-reversal automorphism on `MvPolynomial (Fin n) ℝ`. -/
noncomputable def revPoly {n : ℕ} : MvPolynomial (Fin n) ℝ →+* MvPolynomial (Fin n) ℝ :=
  (MvPolynomial.rename (R := ℝ) (Fin.revPerm : Fin n → Fin n)).toRingHom

@[simp] theorem eval_revPoly {n : ℕ} (x : Fin n → ℝ) (p : MvPolynomial (Fin n) ℝ) :
    eval x (revPoly p) = eval (revCoord n x) p := by
  change eval x (MvPolynomial.rename Fin.revPerm p) = eval (revCoord n x) p
  rw [MvPolynomial.eval_rename, show (x ∘ ⇑Fin.revPerm : Fin n → ℝ) = revCoord n x from
    funext fun i ↦ (revCoord_apply x i).symm]

@[simp] theorem revPoly_revPoly {n : ℕ} (p : MvPolynomial (Fin n) ℝ) :
    revPoly (revPoly p) = p := by
  change MvPolynomial.rename Fin.revPerm (MvPolynomial.rename Fin.revPerm p) = p
  rw [MvPolynomial.rename_rename]
  have hid : (⇑Fin.revPerm ∘ ⇑Fin.revPerm : Fin n → Fin n) = id := funext fun i ↦ by simp
  rw [hid, MvPolynomial.rename_id]
  rfl

end CoordinateReversal

/-! ### Section 3: Graph and Band Cells in `Fin.snoc` Coordinates -/

section GraphAndBandCells

/-- A graph cell `Γ(ξ) = {(x, ξ(x)) ∈ ℝ^{k+1} : x ∈ C}` over `C ⊆ Fin k → ℝ` in `Fin.snoc`
coordinates. -/
def snocGraphCell {k : ℕ} (C : Set (Fin k → ℝ)) (ξ : (Fin k → ℝ) → ℝ) :
    Set (Fin (k + 1) → ℝ) :=
  {y : Fin (k + 1) → ℝ | Fin.init y ∈ C ∧ y (Fin.last k) = ξ (Fin.init y)}

@[simp, grind =] theorem mem_snocGraphCell {k : ℕ} {C : Set (Fin k → ℝ)} {ξ : (Fin k → ℝ) → ℝ}
    {y : Fin (k + 1) → ℝ} :
    y ∈ snocGraphCell C ξ ↔ Fin.init y ∈ C ∧ y (Fin.last k) = ξ (Fin.init y) := Iff.rfl

/-- A band cell over `C ⊆ Fin k → ℝ` in `Fin.snoc` coordinates, determined by a strictly
ordered tuple `ξ : Fin r → (Fin k → ℝ) → ℝ` and index `j : Fin (r + 1)`. -/
def snocBandCell {k r : ℕ} (C : Set (Fin k → ℝ)) (ξ : Fin r → (Fin k → ℝ) → ℝ)
    (j : Fin (r + 1)) : Set (Fin (k + 1) → ℝ) :=
  {y : Fin (k + 1) → ℝ | Fin.init y ∈ C ∧
    (∀ i : Fin r, i.castSucc < j → ξ i (Fin.init y) < y (Fin.last k)) ∧
    (∀ i : Fin r, j ≤ i.castSucc → y (Fin.last k) < ξ i (Fin.init y))}

@[simp, grind =] theorem mem_snocBandCell {k r : ℕ} {C : Set (Fin k → ℝ)}
    {ξ : Fin r → (Fin k → ℝ) → ℝ} {j : Fin (r + 1)} {y : Fin (k + 1) → ℝ} :
    y ∈ snocBandCell C ξ j ↔ Fin.init y ∈ C ∧
      (∀ i : Fin r, i.castSucc < j → ξ i (Fin.init y) < y (Fin.last k)) ∧
      (∀ i : Fin r, j ≤ i.castSucc → y (Fin.last k) < ξ i (Fin.init y)) := Iff.rfl

/-- All graph and band cells over `C` determined by `ξ : Fin r → (Fin k → ℝ) → ℝ`. -/
def snocStackCells {k r : ℕ} (C : Set (Fin k → ℝ)) (ξ : Fin r → (Fin k → ℝ) → ℝ) :
    Set (Set (Fin (k + 1) → ℝ)) :=
  Set.range (snocGraphCell C ∘ ξ) ∪ Set.range (snocBandCell C ξ)

@[simp, grind =] theorem mem_snocStackCells {k r : ℕ} {C : Set (Fin k → ℝ)}
    {ξ : Fin r → (Fin k → ℝ) → ℝ} {E : Set (Fin (k + 1) → ℝ)} :
    E ∈ snocStackCells C ξ ↔
      (∃ i : Fin r, snocGraphCell C (ξ i) = E) ∨ (∃ j : Fin (r + 1), snocBandCell C ξ j = E) :=
  Iff.rfl

private lemma continuous_snoc_map {k : ℕ} {A : Type*} [TopologicalSpace A]
    {g : A → Fin k → ℝ} {h : A → ℝ} (hg : Continuous g) (hh : Continuous h) :
    Continuous (fun a : A ↦ Fin.snoc (α := fun _ ↦ ℝ) (g a) (h a)) :=
  continuous_pi fun i ↦ by
    cases i using Fin.lastCases with
    | cast j => simp only [Fin.snoc_castSucc]; exact (continuous_apply j).comp hg
    | last => simp only [Fin.snoc_last]; exact hh

private lemma continuous_init_real {k : ℕ} :
    Continuous (Fin.init : (Fin (k + 1) → ℝ) → Fin k → ℝ) :=
  continuous_pi fun j ↦ continuous_apply j.castSucc

/-- Every graph cell `snocGraphCell C ξ` is semialgebraic when `C` and the graph of `ξ` over `C`
are semialgebraic. -/
theorem isSemialgebraic_snocGraphCell {k : ℕ} {C : Set (Fin k → ℝ)}
    {ξ : (Fin k → ℝ) → ℝ}
    (hξ_sa : TauCeti.IsSemialgebraicOn (fun x (_ : Unit) ↦ ξ x) C) :
    TauCeti.IsSemialgebraic (snocGraphCell C ξ) := by
  have hep : snocGraphCell C ξ =
      (fun y : Fin (k + 1) → ℝ ↦ Sum.elim (Fin.init y) (fun _ : Unit ↦ y (Fin.last k))) ⁻¹'
        (Equiv.sumArrowEquivProdArrow (Fin k) Unit ℝ ⁻¹' C.graphOn (fun x _ ↦ ξ x)) := by
    ext y
    rw [mem_snocGraphCell, Set.mem_preimage,
      TauCeti.mem_preimage_sumArrowEquivProdArrow_scalar_graphOn]
    simp [eq_comm]
  rw [hep]
  have hcomp :
      (fun y : Fin (k + 1) → ℝ ↦ Sum.elim (Fin.init y) (fun _ : Unit ↦ y (Fin.last k))) =
      fun y i ↦ MvPolynomial.eval y
        (Sum.elim (fun j : Fin k ↦ X j.castSucc) (fun _ : Unit ↦ X (Fin.last k)) i) := by
    ext y i; cases i <;> simp [Fin.init]
  rw [hcomp]
  exact hξ_sa.graph.preimage_eval _

/-- Every graph cell `Γ(ξ)` over a semialgebraic base `C` (with `ξ` continuous and
semialgebraic on `C`) is semialgebraically homeomorphic to `C`. -/
theorem isSemialgebraicHomeomorph_snocGraphCell {k : ℕ} {C : Set (Fin k → ℝ)}
    {ξ : (Fin k → ℝ) → ℝ} (hξ_cont : ContinuousOn ξ C)
    (hξ_sa : TauCeti.IsSemialgebraicOn (fun x (_ : Unit) ↦ ξ x) C) :
    ∃ ψ : ↥(snocGraphCell C ξ) ≃ₜ ↥C, IsSemialgebraicHomeomorph ψ := by
  have hmem : ∀ x : ↥C, Fin.snoc (α := fun _ ↦ ℝ) x.1 (ξ x.1) ∈ snocGraphCell C ξ := fun x ↦
    ⟨(Fin.init_snoc (α := fun _ ↦ ℝ) (ξ x.1) x.1).symm ▸ x.2, by
      rw [Fin.snoc_last, Fin.init_snoc]⟩
  refine ⟨
    { toFun := fun y ↦ ⟨Fin.init y.1, y.2.1⟩
      invFun := fun x ↦ ⟨Fin.snoc (α := fun _ ↦ ℝ) x.1 (ξ x.1), hmem x⟩
      left_inv := fun y ↦ Subtype.ext (by
        change Fin.snoc (Fin.init y.1) (ξ (Fin.init y.1)) = y.1
        have hlast : y.1 (Fin.last k) = ξ (Fin.init y.1) := y.2.2
        rw [← hlast]; exact Fin.snoc_init_self y.1)
      right_inv := fun x ↦ Subtype.ext (Fin.init_snoc (α := fun _ ↦ ℝ) (ξ x.1) x.1)
      continuous_toFun := Continuous.subtype_mk
        (continuous_init_real.comp continuous_subtype_val) (fun y ↦ y.2.1)
      continuous_invFun := Continuous.subtype_mk (continuous_snoc_map
        (continuous_subtype_val : Continuous (fun x : ↥C ↦ x.1))
        (hξ_cont.comp_continuous (continuous_subtype_val : Continuous (fun x : ↥C ↦ x.1))
          fun x ↦ x.2)) hmem }, ?_⟩
  have hdom : TauCeti.IsSemialgebraic (snocGraphCell C ξ) :=
    isSemialgebraic_snocGraphCell hξ_sa
  have hpi : TauCeti.IsSemialgebraicOn (fun y : Fin (k + 1) → ℝ ↦ Fin.init y)
      (snocGraphCell C ξ) := by
    refine (TauCeti.isSemialgebraicOn_eval (fun j : Fin k ↦ X j.castSucc) hdom).congr fun y _ ↦ ?_
    ext j; simp [Fin.init]
  exact hpi.congr fun y hy ↦ by rw [subtypeExtend_apply_of_mem _ hy]; rfl

/-- `C × (0, 1)` embedded in `Fin (k + 1) → ℝ` via `Fin.snoc`. -/
def snocProdIoo {k : ℕ} (C : Set (Fin k → ℝ)) : Set (Fin (k + 1) → ℝ) :=
  {y : Fin (k + 1) → ℝ | Fin.init y ∈ C ∧ 0 < y (Fin.last k) ∧ y (Fin.last k) < 1}

@[simp, grind =] theorem mem_snocProdIoo {k : ℕ} {C : Set (Fin k → ℝ)} {y : Fin (k + 1) → ℝ} :
    y ∈ snocProdIoo C ↔ Fin.init y ∈ C ∧ 0 < y (Fin.last k) ∧ y (Fin.last k) < 1 := Iff.rfl

theorem isSemialgebraic_snocProdIoo {k : ℕ} {C : Set (Fin k → ℝ)}
    (hC : TauCeti.IsSemialgebraic C) : TauCeti.IsSemialgebraic (snocProdIoo C) := by
  have heq : snocProdIoo C =
      ((fun y : Fin (k + 1) → ℝ ↦ Fin.init y) ⁻¹' C) ∩
        ({y : Fin (k + 1) → ℝ | eval y 0 < eval y (X (Fin.last k))} ∩
         {y : Fin (k + 1) → ℝ | eval y (X (Fin.last k)) < eval y 1}) := by
    ext y; simp [snocProdIoo]
  rw [heq]
  exact (hC.preimage_comp Fin.castSucc).inter
    ((TauCeti.isSemialgebraic_eval_lt 0 (X (Fin.last k))).inter
      (TauCeti.isSemialgebraic_eval_lt (X (Fin.last k)) 1))

private lemma univToIoo_mem (t : ℝ) :
    1 / 2 + t / (2 * (1 + |t|)) ∈ Set.Ioo (0 : ℝ) 1 := by
  have h1 : 0 < 1 + |t| := add_pos_of_pos_of_nonneg zero_lt_one (abs_nonneg t)
  have h2 : |t| < 1 + |t| := lt_one_add _
  have hlt := abs_lt.mp h2
  have hdiv1 : -1 < t / (1 + |t|) := (lt_div_iff₀ h1).mpr (by linarith)
  have hdiv2 : t / (1 + |t|) < 1 := (div_lt_iff₀ h1).mpr (by linarith)
  have hsplit : t / (2 * (1 + |t|)) = (t / (1 + |t|)) / 2 := by
    rw [div_div, mul_comm (1 + |t|) 2]
  constructor <;> linarith

private noncomputable def univToIooHomeo : ℝ ≃ₜ Set.Ioo (0 : ℝ) 1 where
  toFun t := ⟨1 / 2 + t / (2 * (1 + |t|)), univToIoo_mem t⟩
  invFun s := (2 * s.1 - 1) / (1 - |2 * s.1 - 1|)
  left_inv t := by
    dsimp only
    have h1 : 0 < 1 + |t| := add_pos_of_pos_of_nonneg zero_lt_one (abs_nonneg t)
    have h2 : 2 * (1 / 2 + t / (2 * (1 + |t|))) - 1 = t / (1 + |t|) := by
      field_simp [h1.ne']; ring
    rw [h2, abs_div, abs_of_pos h1]
    have hden : 1 - |t| / (1 + |t|) = 1 / (1 + |t|) := by
      field_simp [h1.ne']; ring
    rw [hden]
    field_simp [h1.ne']
  right_inv s := by
    apply Subtype.ext
    dsimp only
    let u := 2 * s.1 - 1
    have hu : |u| < 1 := abs_lt.mpr ⟨by linarith [s.2.1], by linarith [s.2.2]⟩
    have h1u : 0 < 1 - |u| := sub_pos.mpr hu
    have hden : 1 + |u / (1 - |u|)| = 1 / (1 - |u|) := by
      rw [abs_div, abs_of_pos h1u]
      field_simp [h1u.ne']
      ring
    have hq : (u / (1 - |u|)) / (2 * (1 + |u / (1 - |u|)|)) = u / 2 := by
      rw [hden]; field_simp [h1u.ne']
    rw [hq]; dsimp only [u]; ring
  continuous_toFun := Continuous.subtype_mk
    (continuous_const.add (continuous_id.div
      (continuous_const.mul (continuous_const.add continuous_abs))
      fun t ↦ mul_ne_zero two_ne_zero
        (add_pos_of_pos_of_nonneg zero_lt_one (abs_nonneg t)).ne')) univToIoo_mem
  continuous_invFun := (continuous_const.mul continuous_subtype_val |>.sub continuous_const).div
    (continuous_const.sub ((continuous_const.mul continuous_subtype_val |>.sub
      continuous_const).abs))
    fun s ↦ (sub_pos.mpr (abs_lt.mpr ⟨by linarith [s.2.1], by linarith [s.2.2]⟩)).ne'

private theorem isSemialgebraic_univ_band {k : ℕ} {C : Set (Fin k → ℝ)}
    (hC : TauCeti.IsSemialgebraic C) :
    ∃ ψ : ↥{y : Fin (k + 1) → ℝ | Fin.init y ∈ C} ≃ₜ ↥(snocProdIoo C),
      IsSemialgebraicHomeomorph ψ := by
  let ψ : ↥{y : Fin (k + 1) → ℝ | Fin.init y ∈ C} ≃ₜ ↥(snocProdIoo C) :=
    { toFun := fun y ↦ ⟨Fin.snoc (Fin.init y.1) (univToIooHomeo (y.1 (Fin.last k))).1, by
        refine ⟨(Fin.init_snoc (α := fun _ ↦ ℝ) _ _).symm ▸ y.2, ?_⟩
        rw [Fin.snoc_last]
        exact (univToIooHomeo (y.1 (Fin.last k))).2⟩
      invFun := fun z ↦ ⟨Fin.snoc (Fin.init z.1) (univToIooHomeo.symm
          ⟨z.1 (Fin.last k), (mem_snocProdIoo.mp z.2).2⟩), by
        simpa using (mem_snocProdIoo.mp z.2).1⟩
      left_inv := fun y ↦ Subtype.ext (by
        have h : univToIooHomeo.symm ⟨(univToIooHomeo (y.1 (Fin.last k))).1,
            (univToIooHomeo (y.1 (Fin.last k))).2⟩ = y.1 (Fin.last k) :=
          univToIooHomeo.left_inv _
        simp only [Fin.init_snoc, Fin.snoc_last]
        rw [Subtype.coe_eta, h, Fin.snoc_init_self])
      right_inv := fun z ↦ Subtype.ext (by
        have h : (univToIooHomeo (univToIooHomeo.symm ⟨z.1 (Fin.last k),
            (mem_snocProdIoo.mp z.2).2⟩)).1 = z.1 (Fin.last k) :=
          congrArg Subtype.val
            (univToIooHomeo.right_inv ⟨z.1 (Fin.last k), (mem_snocProdIoo.mp z.2).2⟩)
        dsimp only
        rw [Fin.init_snoc, Fin.snoc_last, h, Fin.snoc_init_self])
      continuous_toFun := by
        refine (continuous_snoc_map
          (continuous_init_real.comp continuous_subtype_val) ?_).subtype_mk _
        exact continuous_subtype_val.comp (univToIooHomeo.continuous.comp
          ((continuous_apply (Fin.last k)).comp continuous_subtype_val))
      continuous_invFun := by
        refine (continuous_snoc_map
          (continuous_init_real.comp continuous_subtype_val) ?_).subtype_mk _
        exact univToIooHomeo.symm.continuous.comp ((continuous_apply (Fin.last k)).comp
          continuous_subtype_val |>.subtype_mk fun z ↦ (mem_snocProdIoo.mp z.2).2) }
  have hdom : TauCeti.IsSemialgebraic {y : Fin (k + 1) → ℝ | Fin.init y ∈ C} :=
    hC.preimage_comp Fin.castSucc
  let φ : (Fin (k + 1) → ℝ) → (Fin (k + 1) → ℝ) :=
    fun y ↦ Fin.snoc (Fin.init y) (1 / 2 + y (Fin.last k) / (2 * (1 + |y (Fin.last k)|)))
  have hφ_sa : TauCeti.IsSemialgebraicOn φ {y : Fin (k + 1) → ℝ | Fin.init y ∈ C} := by
    refine TauCeti.IsSemialgebraicOn.pi hdom fun i ↦ ?_
    cases i using Fin.lastCases with
    | cast j =>
      refine (TauCeti.isSemialgebraicOn_eval (fun _ : Unit ↦ X j.castSucc) hdom).congr
        fun y _ ↦ funext fun _ ↦ by simp [φ, Fin.init]
    | last =>
      let tP : MvPolynomial (Fin (k + 1) ⊕ Unit) ℝ := X (Sum.inl (Fin.last k))
      let sP : MvPolynomial (Fin (k + 1) ⊕ Unit) ℝ := X (Sum.inr ())
      have hpos : TauCeti.IsSemialgebraic {z : Fin (k + 1) ⊕ Unit → ℝ |
          0 ≤ MvPolynomial.eval z tP ∧
            MvPolynomial.eval z (2 * sP * (1 + tP)) = MvPolynomial.eval z (1 + tP + tP)} :=
        (TauCeti.isSemialgebraic_eval_nonneg tP).inter
          (TauCeti.isSemialgebraic_eval_eq (2 * sP * (1 + tP)) (1 + tP + tP))
      have hneg : TauCeti.IsSemialgebraic {z : Fin (k + 1) ⊕ Unit → ℝ |
          MvPolynomial.eval z tP < 0 ∧
            MvPolynomial.eval z (2 * sP * (1 - tP)) = MvPolynomial.eval z 1} :=
        (TauCeti.isSemialgebraic_eval_lt tP 0).inter
          (TauCeti.isSemialgebraic_eval_eq (2 * sP * (1 - tP)) 1)
      refine TauCeti.isSemialgebraicOn_def.mpr ⟨hdom, ?_⟩
      convert (hdom.preimage_comp Sum.inl).inter (hpos.union hneg) using 1
      ext z
      rw [TauCeti.mem_preimage_sumArrowEquivProdArrow_scalar_graphOn]
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_union, Set.mem_ofPred_eq,
        eval_X, map_mul, map_add, map_sub, map_one, eval_ofNat, tP, sP, φ,
        Fin.snoc_last]
      refine and_congr_right fun _ ↦ ?_
      change 1 / 2 + z (Sum.inl (Fin.last k)) / (2 * (1 + |z (Sum.inl (Fin.last k))|)) =
          z (Sum.inr ()) ↔
        0 ≤ z (Sum.inl (Fin.last k)) ∧
            2 * z (Sum.inr ()) * (1 + z (Sum.inl (Fin.last k))) =
              1 + z (Sum.inl (Fin.last k)) + z (Sum.inl (Fin.last k)) ∨
          z (Sum.inl (Fin.last k)) < 0 ∧
            2 * z (Sum.inr ()) * (1 - z (Sum.inl (Fin.last k))) = 1
      set t := z (Sum.inl (Fin.last k))
      set s := z (Sum.inr ())
      by_cases ht : 0 ≤ t
      · have h1t : 0 < 1 + t := by linarith
        rw [abs_of_nonneg ht]
        constructor
        · intro hs; left; refine ⟨ht, ?_⟩
          rw [← hs]; field_simp [h1t.ne']
        · rintro (⟨_, heq⟩ | ⟨ht', _⟩)
          · field_simp [h1t.ne'] at heq ⊢; linarith
          · linarith
      · have htn : t < 0 := lt_of_not_ge ht
        have h1t : 0 < 1 - t := by linarith
        rw [abs_of_neg htn, show (1 : ℝ) + -t = 1 - t by ring]
        constructor
        · intro hs; right; refine ⟨htn, ?_⟩
          rw [← hs]; field_simp [h1t.ne']; ring
        · rintro (⟨ht', _⟩ | ⟨_, heq⟩)
          · linarith
          · have heq' : s * (2 * (1 - t)) = 1 := by linarith
            have hs : s = 1 / (2 * (1 - t)) := eq_div_of_mul_eq (by positivity) heq'
            rw [hs]; field_simp [h1t.ne']; ring
  refine ⟨ψ, hφ_sa.congr fun y hy ↦ ?_⟩
  rw [subtypeExtend_apply_of_mem _ hy]
  ext i; cases i using Fin.lastCases with
  | cast j => simp [φ, ψ, Fin.init]
  | last => simp [φ, ψ, univToIooHomeo]

private lemma isSemialgebraicHomeomorph_band_aux {k : ℕ} {C : Set (Fin k → ℝ)}
    (P : (Fin k → ℝ) → ℝ → Prop)
    (φ : (Fin k → ℝ) → ℝ → ℝ) (ψ : (Fin k → ℝ) → ℝ → ℝ)
    (hP_ψ : ∀ x ∈ C, ∀ s ∈ Set.Ioo (0 : ℝ) 1, P x (ψ x s))
    (hψφ : ∀ x ∈ C, ∀ t, P x t → ψ x (φ x t) = t)
    (hφ_mem : ∀ x ∈ C, ∀ t, P x t → φ x t ∈ Set.Ioo (0 : ℝ) 1)
    (hφψ : ∀ x ∈ C, ∀ s ∈ Set.Ioo (0 : ℝ) 1, φ x (ψ x s) = s)
    (hφ_cont : Continuous fun y : ↥{y : Fin (k + 1) → ℝ |
        Fin.init y ∈ C ∧ P (Fin.init y) (y (Fin.last k))} ↦
      φ (Fin.init y.1) (y.1 (Fin.last k)))
    (hψ_cont : Continuous fun z : ↥(snocProdIoo C) ↦ ψ (Fin.init z.1) (z.1 (Fin.last k)))
    (hdom : TauCeti.IsSemialgebraic
      {y : Fin (k + 1) → ℝ | Fin.init y ∈ C ∧ P (Fin.init y) (y (Fin.last k))})
    (hφ_sa : TauCeti.IsSemialgebraicOn (fun y (_ : Unit) ↦ φ (Fin.init y) (y (Fin.last k)))
      {y : Fin (k + 1) → ℝ | Fin.init y ∈ C ∧ P (Fin.init y) (y (Fin.last k))}) :
    ∃ e : ↥{y : Fin (k + 1) → ℝ | Fin.init y ∈ C ∧ P (Fin.init y) (y (Fin.last k))} ≃ₜ
        ↥(snocProdIoo C),
      IsSemialgebraicHomeomorph e := by
  let S := {y : Fin (k + 1) → ℝ | Fin.init y ∈ C ∧ P (Fin.init y) (y (Fin.last k))}
  let e : S ≃ₜ ↥(snocProdIoo C) :=
    { toFun := fun y ↦ ⟨Fin.snoc (Fin.init y.1) (φ (Fin.init y.1) (y.1 (Fin.last k))),
        ⟨(Fin.init_snoc (α := fun _ ↦ ℝ) _ _).symm ▸ y.2.1,
          (Fin.snoc_last (α := fun _ ↦ ℝ) _ _).symm ▸
            hφ_mem (Fin.init y.1) y.2.1 (y.1 (Fin.last k)) y.2.2⟩⟩
      invFun := fun z ↦ ⟨Fin.snoc (Fin.init z.1) (ψ (Fin.init z.1) (z.1 (Fin.last k))),
        ⟨(Fin.init_snoc (α := fun _ ↦ ℝ) _ _).symm ▸ z.2.1,
          (Fin.init_snoc (α := fun _ ↦ ℝ) _ _).symm ▸
            (Fin.snoc_last (α := fun _ ↦ ℝ) _ _).symm ▸
            hP_ψ (Fin.init z.1) z.2.1 (z.1 (Fin.last k)) z.2.2⟩⟩
      left_inv := fun y ↦ Subtype.ext (by
        simp only [Fin.init_snoc, Fin.snoc_last]
        rw [hψφ (Fin.init y.1) y.2.1 (y.1 (Fin.last k)) y.2.2, Fin.snoc_init_self])
      right_inv := fun z ↦ Subtype.ext (by
        simp only [Fin.init_snoc, Fin.snoc_last]
        rw [hφψ (Fin.init z.1) z.2.1 (z.1 (Fin.last k)) z.2.2, Fin.snoc_init_self])
      continuous_toFun := (continuous_snoc_map
        (continuous_init_real.comp continuous_subtype_val) hφ_cont).subtype_mk _
      continuous_invFun := (continuous_snoc_map
        (continuous_init_real.comp continuous_subtype_val) hψ_cont).subtype_mk _ }
  refine ⟨e, ?_⟩
  have hpi : TauCeti.IsSemialgebraicOn
      (fun y : Fin (k + 1) → ℝ ↦ Fin.snoc (Fin.init y) (φ (Fin.init y) (y (Fin.last k)))) S := by
    refine TauCeti.IsSemialgebraicOn.pi hdom fun i ↦ ?_
    cases i using Fin.lastCases with
    | cast j =>
      refine (TauCeti.isSemialgebraicOn_eval (fun _ : Unit ↦ X j.castSucc) hdom).congr
        fun y _ ↦ funext fun _ ↦ by simp [Fin.init]
    | last => exact hφ_sa.congr fun y _ ↦ funext fun _ ↦ by simp
  exact hpi.congr fun y hy ↦ by rw [subtypeExtend_apply_of_mem _ hy]; rfl

private lemma isSemialgebraicOn_eval_init {k : ℕ} {f : (Fin k → ℝ) → ℝ}
    {C : Set (Fin k → ℝ)} {S : Set (Fin (k + 1) → ℝ)}
    (hf : TauCeti.IsSemialgebraicOn (fun x (_ : Unit) ↦ f x) C)
    (hS : TauCeti.IsSemialgebraic S) (hSC : ∀ y ∈ S, Fin.init y ∈ C) :
    TauCeti.IsSemialgebraicOn (fun y (_ : Unit) ↦ f (Fin.init y)) S := by
  have hinit : TauCeti.IsSemialgebraicOn (fun y : Fin (k + 1) → ℝ ↦ Fin.init y) S :=
    (TauCeti.isSemialgebraicOn_eval (fun j : Fin k ↦ X j.castSucc) hS).congr
      fun y _ ↦ funext fun j ↦ by simp [Fin.init]
  exact (hf.comp hinit fun y hy ↦ hSC y hy).congr fun y _ ↦ rfl

private lemma isSemialgebraicOn_eval_last {k : ℕ} {S : Set (Fin (k + 1) → ℝ)}
    (hS : TauCeti.IsSemialgebraic S) :
    TauCeti.IsSemialgebraicOn (fun y (_ : Unit) ↦ y (Fin.last k)) S :=
  (TauCeti.isSemialgebraicOn_eval (fun _ : Unit ↦ X (Fin.last k)) hS).congr
    fun _ _ ↦ funext fun _ ↦ by simp

private lemma isSemialgebraic_inter_setOf_lt_real {n : ℕ} {a b : (Fin n → ℝ) → ℝ}
    {S : Set (Fin n → ℝ)} (ha : TauCeti.IsSemialgebraicOn (fun y (_ : Unit) ↦ a y) S)
    (hb : TauCeti.IsSemialgebraicOn (fun y (_ : Unit) ↦ b y) S) :
    TauCeti.IsSemialgebraic (S ∩ {y : Fin n → ℝ | a y < b y}) := by
  convert (ha.sumElim hb).isSemialgebraic_inter_preimage
    (TauCeti.isSemialgebraic_eval_lt (X (Sum.inl ())) (X (Sum.inr ()))) using 2
  ext y; simp

private lemma continuousOn_eval_init {k : ℕ} {f : (Fin k → ℝ) → ℝ}
    {C : Set (Fin k → ℝ)} {S : Set (Fin (k + 1) → ℝ)}
    (hf : ContinuousOn f C) (hSC : ∀ y ∈ S, Fin.init y ∈ C) :
    Continuous fun y : S ↦ f (Fin.init y.1) :=
  hf.comp_continuous (continuous_init_real.comp continuous_subtype_val) fun y ↦ hSC y.1 y.2

private lemma isSemialgebraicOn_div_real {n : ℕ} {a b : (Fin n → ℝ) → ℝ}
    {S : Set (Fin n → ℝ)} (hS : TauCeti.IsSemialgebraic S)
    (ha : TauCeti.IsSemialgebraicOn (fun y (_ : Unit) ↦ a y) S)
    (hb : TauCeti.IsSemialgebraicOn (fun y (_ : Unit) ↦ b y) S)
    (hb0 : ∀ y ∈ S, b y ≠ 0) :
    TauCeti.IsSemialgebraicOn (fun y (_ : Unit) ↦ a y / b y) S := by
  let g : (Fin n → ℝ) → (Fin 2 → ℝ) := fun y ↦ ![a y, b y]
  have hg : TauCeti.IsSemialgebraicOn g S := TauCeti.IsSemialgebraicOn.pi hS fun i ↦ by
    fin_cases i
    · exact ha.congr fun y _ ↦ funext fun _ ↦ rfl
    · exact hb.congr fun y _ ↦ funext fun _ ↦ rfl
  refine TauCeti.isSemialgebraicOn_def.mpr ⟨hS, ?_⟩
  have hR : TauCeti.IsSemialgebraic {z : (Fin n ⊕ Unit) ⊕ Fin 2 → ℝ |
      z ∘ Sum.inl ∘ Sum.inl ∈ S ∧ g (z ∘ Sum.inl ∘ Sum.inl) = z ∘ Sum.inr ∧
      z (Sum.inl (Sum.inr ())) * z (Sum.inr 1) = z (Sum.inr 0)} := by
    have hg' := hg.graph.preimage_comp
      (Sum.elim (Sum.inl ∘ Sum.inl) Sum.inr : Fin n ⊕ Fin 2 → (Fin n ⊕ Unit) ⊕ Fin 2)
    have heq : TauCeti.IsSemialgebraic {z : (Fin n ⊕ Unit) ⊕ Fin 2 → ℝ |
        eval z (X (Sum.inl (Sum.inr ())) * X (Sum.inr 1)) = eval z (X (Sum.inr 0))} :=
      TauCeti.isSemialgebraic_eval_eq _ _
    convert hg'.inter heq using 1
    ext z
    rw [Set.mem_inter_iff, Set.mem_preimage, TauCeti.mem_preimage_sumArrowEquivProdArrow_graphOn]
    simp [Function.comp_def, and_assoc]
  convert hR.image_comp_inl using 1
  ext w
  rw [TauCeti.mem_preimage_sumArrowEquivProdArrow_scalar_graphOn, Set.mem_image]
  constructor
  · rintro ⟨hwS, hdiv⟩
    refine ⟨Sum.elim w (g (w ∘ Sum.inl)), ⟨hwS, rfl, ?_⟩, rfl⟩
    simp only [Sum.elim_inl, Sum.elim_inr, g, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [← hdiv, div_mul_cancel₀ _ (hb0 _ hwS)]
  · rintro ⟨z, ⟨hzS, hzg, hmul⟩, rfl⟩
    refine ⟨hzS, ?_⟩
    have hz0 : z (Sum.inr 0) = a (z ∘ Sum.inl ∘ Sum.inl) := by
      have := congrFun hzg 0; simpa [g] using this.symm
    have hz1 : z (Sum.inr 1) = b (z ∘ Sum.inl ∘ Sum.inl) := by
      have := congrFun hzg 1; simpa [g] using this.symm
    change a (z ∘ Sum.inl ∘ Sum.inl) / b (z ∘ Sum.inl ∘ Sum.inl) = z (Sum.inl (Sum.inr ()))
    rw [hz0, hz1] at hmul
    exact (eq_div_of_mul_eq (hb0 _ hzS) hmul).symm

private lemma isSemialgebraicOn_sub_real {n : ℕ} {a b : (Fin n → ℝ) → ℝ}
    {S : Set (Fin n → ℝ)} (ha : TauCeti.IsSemialgebraicOn (fun y (_ : Unit) ↦ a y) S)
    (hb : TauCeti.IsSemialgebraicOn (fun y (_ : Unit) ↦ b y) S) :
    TauCeti.IsSemialgebraicOn (fun y (_ : Unit) ↦ a y - b y) S :=
  (ha.sub hb).congr fun _ _ ↦ funext fun _ ↦ rfl

private lemma isSemialgebraicOn_add_real {n : ℕ} {a b : (Fin n → ℝ) → ℝ}
    {S : Set (Fin n → ℝ)} (ha : TauCeti.IsSemialgebraicOn (fun y (_ : Unit) ↦ a y) S)
    (hb : TauCeti.IsSemialgebraicOn (fun y (_ : Unit) ↦ b y) S) :
    TauCeti.IsSemialgebraicOn (fun y (_ : Unit) ↦ a y + b y) S :=
  (ha.add hb).congr fun _ _ ↦ funext fun _ ↦ rfl

/-- Every band cell over a semialgebraic base `C` is semialgebraic. -/
theorem isSemialgebraic_snocBandCell {k r : ℕ} {C : Set (Fin k → ℝ)}
    {ξ : Fin r → (Fin k → ℝ) → ℝ} (hC : TauCeti.IsSemialgebraic C)
    (hξ_sa : ∀ i, TauCeti.IsSemialgebraicOn (fun x (_ : Unit) ↦ ξ i x) C) (j : Fin (r + 1)) :
    TauCeti.IsSemialgebraic (snocBandCell C ξ j) := by
  have hdom : TauCeti.IsSemialgebraic {y : Fin (k + 1) → ℝ | Fin.init y ∈ C} :=
    hC.preimage_comp Fin.castSucc
  have hlt (i : Fin r) : TauCeti.IsSemialgebraic
      {y : Fin (k + 1) → ℝ | Fin.init y ∈ C ∧
        (i.castSucc < j → ξ i (Fin.init y) < y (Fin.last k)) ∧
        (j ≤ i.castSucc → y (Fin.last k) < ξ i (Fin.init y))} := by
    have hξi := isSemialgebraicOn_eval_init (hξ_sa i) hdom fun _ hy ↦ hy
    have hlast := isSemialgebraicOn_eval_last hdom
    rcases lt_or_ge i.castSucc j with hij | hij
    · convert isSemialgebraic_inter_setOf_lt_real hξi hlast using 1
      ext y; simp [hij, hij.not_ge]
    · convert isSemialgebraic_inter_setOf_lt_real hlast hξi using 1
      ext y; simp [hij, hij.not_gt]
  have heq : snocBandCell C ξ j = {y : Fin (k + 1) → ℝ | Fin.init y ∈ C} ∩
      ⋂ i : Fin r, {y : Fin (k + 1) → ℝ | Fin.init y ∈ C ∧
        (i.castSucc < j → ξ i (Fin.init y) < y (Fin.last k)) ∧
        (j ≤ i.castSucc → y (Fin.last k) < ξ i (Fin.init y))} := by
    ext y; simp only [snocBandCell, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    exact ⟨fun ⟨hC', h1, h2⟩ ↦ ⟨hC', fun i ↦ ⟨hC', h1 i, h2 i⟩⟩,
      fun ⟨hC', h⟩ ↦ ⟨hC', fun i ↦ (h i).2.1, fun i ↦ (h i).2.2⟩⟩
  rw [heq]
  exact hdom.inter (TauCeti.IsSemialgebraic.iInter hlt)

/-- Every band cell over a semialgebraic base `C` (determined by continuous semialgebraic
functions `ξ_0 < ⋯ < ξ_{r-1}` on `C`) is semialgebraically homeomorphic to `C × (0, 1)`. -/
theorem isSemialgebraicHomeomorph_snocBandCell {k r : ℕ} {C : Set (Fin k → ℝ)}
    {ξ : Fin r → (Fin k → ℝ) → ℝ} (hC : TauCeti.IsSemialgebraic C)
    (hξ_cont : ∀ i, ContinuousOn (ξ i) C)
    (hξ_sa : ∀ i, TauCeti.IsSemialgebraicOn (fun x (_ : Unit) ↦ ξ i x) C)
    (hξ_mono : ∀ x ∈ C, StrictMono fun i ↦ ξ i x) (j : Fin (r + 1)) :
    ∃ ψ : ↥(snocBandCell C ξ j) ≃ₜ ↥(snocProdIoo C), IsSemialgebraicHomeomorph ψ := by
  have hdom := isSemialgebraic_snocBandCell hC hξ_sa j
  cases r with
  | zero =>
    have heq : snocBandCell C ξ j = {y : Fin (k + 1) → ℝ | Fin.init y ∈ C} := by
      ext y; simp [snocBandCell]
    obtain ⟨ψ, hψ⟩ := isSemialgebraic_univ_band hC
    exact ⟨(Homeomorph.setCongr heq).trans ψ,
      (isSemialgebraicHomeomorph_setCongr hdom heq).trans hψ⟩
  | succ r =>
    cases j using Fin.cases with
    | zero =>
      let P₀ : (Fin k → ℝ) → ℝ → Prop := fun x t ↦ t < ξ 0 x
      let S₀ := {y : Fin (k + 1) → ℝ | Fin.init y ∈ C ∧ P₀ (Fin.init y) (y (Fin.last k))}
      have heq : snocBandCell C ξ 0 = S₀ := by
        ext y; simp only [mem_snocBandCell, Set.mem_ofPred_eq, S₀, P₀]
        refine ⟨fun ⟨h1, _, h3⟩ ↦ ⟨h1, h3 0 (Fin.zero_le _)⟩,
          fun ⟨h1, h2⟩ ↦ ⟨h1, fun i hi ↦ False.elim (Fin.not_lt_zero _ hi), fun i _ ↦ ?_⟩⟩
        exact h2.trans_le ((hξ_mono _ h1).monotone (Fin.zero_le i))
      have hdom' : TauCeti.IsSemialgebraic S₀ := heq ▸ hdom
      have hξ0_sa := isSemialgebraicOn_eval_init (hξ_sa 0) hdom' fun _ hy ↦ hy.1
      have hlast_sa := isSemialgebraicOn_eval_last hdom'
      have hone_sa : TauCeti.IsSemialgebraicOn (fun (_ : Fin (k + 1) → ℝ) (_ : Unit) ↦ (1 : ℝ))
          S₀ := TauCeti.isSemialgebraicOn_const (fun _ : Unit ↦ (1 : ℝ)) hdom'
      have hden_sa :=
        isSemialgebraicOn_add_real hone_sa (isSemialgebraicOn_sub_real hξ0_sa hlast_sa)
      have hφ_sa :=
        isSemialgebraicOn_div_real hdom' hone_sa hden_sa fun y hy ↦ by linarith [hy.2]
      obtain ⟨e, he⟩ := isSemialgebraicHomeomorph_band_aux P₀
        (fun x t ↦ (1 : ℝ) / ((1 : ℝ) + (ξ 0 x - t))) (fun x s ↦ ξ 0 x + 1 - 1 / s)
        (fun x _ s ⟨hs0, hs1⟩ ↦ by have : 1 < 1 / s := one_lt_one_div hs0 hs1; linarith)
        (fun x _ t ht ↦ by
          have h1 : 0 < 1 + (ξ 0 x - t) := by linarith
          rw [one_div_one_div]; ring)
        (fun x _ t ht ↦ by
          have h1 : 1 < 1 + (ξ 0 x - t) := by linarith
          exact ⟨by positivity, (div_lt_one (by positivity)).mpr h1⟩)
        (fun x _ s _ ↦ by
          have h1 : 1 + (ξ 0 x - (ξ 0 x + 1 - 1 / s)) = 1 / s := by ring
          rw [h1, one_div_one_div])
        (continuous_const.div (continuous_const.add ((continuousOn_eval_init (hξ_cont 0) (S := S₀)
          fun _ hy ↦ hy.1).sub ((continuous_apply (Fin.last k)).comp continuous_subtype_val)))
          fun y ↦ by linarith [y.2.2])
        (((continuousOn_eval_init (hξ_cont 0) (S := snocProdIoo C)
          fun _ hy ↦ hy.1).add continuous_const).sub
          (continuous_const.div ((continuous_apply (Fin.last k)).comp continuous_subtype_val)
            fun z ↦ z.2.2.1.ne'))
        hdom' hφ_sa
      exact ⟨(Homeomorph.setCongr heq).trans e,
        (isSemialgebraicHomeomorph_setCongr hdom heq).trans he⟩
    | succ j' =>
      cases j' using Fin.lastCases with
      | last =>
        rw [Fin.succ_last]
        let P₁ : (Fin k → ℝ) → ℝ → Prop := fun x t ↦ ξ (Fin.last r) x < t
        let S₁ := {y : Fin (k + 1) → ℝ | Fin.init y ∈ C ∧ P₁ (Fin.init y) (y (Fin.last k))}
        have heq : snocBandCell C ξ (Fin.last (r + 1)) = S₁ := by
          ext y; simp only [mem_snocBandCell, Set.mem_ofPred_eq, S₁, P₁]
          refine ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h1, h2 (Fin.last r) (Fin.castSucc_lt_last _)⟩,
            fun ⟨h1, h2⟩ ↦ ⟨h1, fun i _ ↦ ?_, fun i hi ↦ False.elim (not_le.mpr
              (Fin.castSucc_lt_last i) hi)⟩⟩
          exact lt_of_le_of_lt ((hξ_mono _ h1).monotone (Fin.le_last i)) h2
        have hdom' : TauCeti.IsSemialgebraic S₁ := heq ▸ hdom
        have hξr_sa := isSemialgebraicOn_eval_init (hξ_sa (Fin.last r)) hdom' fun _ hy ↦ hy.1
        have hlast_sa := isSemialgebraicOn_eval_last hdom'
        have hone_sa : TauCeti.IsSemialgebraicOn (fun (_ : Fin (k + 1) → ℝ) (_ : Unit) ↦ (1 : ℝ))
            S₁ := TauCeti.isSemialgebraicOn_const (fun _ : Unit ↦ (1 : ℝ)) hdom'
        have hnum_sa := isSemialgebraicOn_sub_real hlast_sa hξr_sa
        have hden_sa := isSemialgebraicOn_add_real hone_sa hnum_sa
        have hφ_sa := isSemialgebraicOn_div_real hdom' hnum_sa hden_sa fun y hy ↦ by linarith [hy.2]
        obtain ⟨e, he⟩ := isSemialgebraicHomeomorph_band_aux P₁
          (fun x t ↦ (t - ξ (Fin.last r) x) / ((1 : ℝ) + (t - ξ (Fin.last r) x)))
          (fun x s ↦ ξ (Fin.last r) x + s / (1 - s))
          (fun x _ s ⟨hs0, hs1⟩ ↦ by
            have h1s : 0 < 1 - s := sub_pos.mpr hs1
            have : 0 < s / (1 - s) := div_pos hs0 h1s
            linarith)
          (fun x _ t ht ↦ by
            have h1 : 0 < 1 + (t - ξ (Fin.last r) x) := by linarith
            have h2 : 1 - (t - ξ (Fin.last r) x) / (1 + (t - ξ (Fin.last r) x)) =
                1 / (1 + (t - ξ (Fin.last r) x)) := by field_simp [h1.ne']; ring
            rw [h2]; field_simp [h1.ne']; ring)
          (fun x _ t ht ↦ by
            have h1 : 0 < t - ξ (Fin.last r) x := sub_pos.mpr ht
            have h2 : 0 < 1 + (t - ξ (Fin.last r) x) := by linarith
            exact ⟨div_pos h1 h2, (div_lt_one h2).mpr (by linarith)⟩)
          (fun x _ s ⟨_, hs1⟩ ↦ by
            have h1s : 0 < 1 - s := sub_pos.mpr hs1
            have hsub : ξ (Fin.last r) x + s / (1 - s) - ξ (Fin.last r) x = s / (1 - s) := by ring
            rw [hsub]; field_simp [h1s.ne']; ring)
          ((((continuous_apply (Fin.last k)).comp continuous_subtype_val).sub
            (continuousOn_eval_init (hξ_cont (Fin.last r)) (S := S₁) fun _ hy ↦ hy.1)).div
            (continuous_const.add (((continuous_apply (Fin.last k)).comp continuous_subtype_val).sub
              (continuousOn_eval_init (hξ_cont (Fin.last r)) (S := S₁) fun _ hy ↦ hy.1)))
            fun y ↦ by linarith [y.2.2])
          ((continuousOn_eval_init (hξ_cont (Fin.last r)) (S := snocProdIoo C)
            fun _ hy ↦ hy.1).add
            (((continuous_apply (Fin.last k)).comp continuous_subtype_val).div
              (continuous_const.sub ((continuous_apply (Fin.last k)).comp continuous_subtype_val))
              fun z ↦ (sub_pos.mpr z.2.2.2).ne'))
          hdom' hφ_sa
        exact ⟨(Homeomorph.setCongr heq).trans e,
          (isSemialgebraicHomeomorph_setCongr hdom heq).trans he⟩
      | cast i =>
        let P₂ : (Fin k → ℝ) → ℝ → Prop := fun x t ↦ ξ i.castSucc x < t ∧ t < ξ i.succ x
        let S₂ := {y : Fin (k + 1) → ℝ | Fin.init y ∈ C ∧ P₂ (Fin.init y) (y (Fin.last k))}
        have heq : snocBandCell C ξ i.castSucc.succ = S₂ := by
          ext y; simp only [mem_snocBandCell, Set.mem_ofPred_eq, S₂, P₂]
          refine ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2 i.castSucc Fin.castSucc_lt_succ,
              h3 i.succ (by rw [Fin.succ_castSucc])⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, fun l hl ↦ ?_,
              fun l hl ↦ ?_⟩⟩
          · have hli : l ≤ i.castSucc := Fin.le_castSucc_iff.mpr hl
            exact lt_of_le_of_lt ((hξ_mono _ h1).monotone hli) h2
          · have hil : i.succ ≤ l := Fin.le_def.mpr (by
              have hle : (i.castSucc.succ : ℕ) ≤ (l.castSucc : ℕ) := hl
              simpa [Fin.val_succ, Fin.val_castSucc] using hle)
            exact lt_of_lt_of_le h3 ((hξ_mono _ h1).monotone hil)
        have hdom' : TauCeti.IsSemialgebraic S₂ := heq ▸ hdom
        have hξ1_sa := isSemialgebraicOn_eval_init (hξ_sa i.castSucc) hdom' fun _ hy ↦ hy.1
        have hξ2_sa := isSemialgebraicOn_eval_init (hξ_sa i.succ) hdom' fun _ hy ↦ hy.1
        have hlast_sa := isSemialgebraicOn_eval_last hdom'
        have hnum_sa := isSemialgebraicOn_sub_real hlast_sa hξ1_sa
        have hden_sa := isSemialgebraicOn_sub_real hξ2_sa hξ1_sa
        have hφ_sa := isSemialgebraicOn_div_real hdom' hnum_sa hden_sa
          fun y hy ↦ by linarith [hy.2.1, hy.2.2]
        obtain ⟨e, he⟩ := isSemialgebraicHomeomorph_band_aux P₂
          (fun x t ↦ (t - ξ i.castSucc x) / (ξ i.succ x - ξ i.castSucc x))
          (fun x s ↦ ξ i.castSucc x + s * (ξ i.succ x - ξ i.castSucc x))
          (fun x hx s ⟨hs0, hs1⟩ ↦ by
            have hlt : ξ i.castSucc x < ξ i.succ x := hξ_mono x hx i.castSucc_lt_succ
            constructor <;> nlinarith)
          (fun x _ t ⟨h1, h2⟩ ↦ by
            have hlt : 0 < ξ i.succ x - ξ i.castSucc x := sub_pos.mpr (h1.trans h2)
            field_simp [hlt.ne']; ring)
          (fun x _ t ⟨h1, h2⟩ ↦ by
            have hlt : 0 < ξ i.succ x - ξ i.castSucc x := sub_pos.mpr (h1.trans h2)
            exact ⟨div_pos (sub_pos.mpr h1) hlt, (div_lt_one hlt).mpr (by linarith)⟩)
          (fun x hx s _ ↦ by
            have hlt : 0 < ξ i.succ x - ξ i.castSucc x :=
              sub_pos.mpr (hξ_mono x hx i.castSucc_lt_succ)
            field_simp [hlt.ne']; ring)
          ((((continuous_apply (Fin.last k)).comp continuous_subtype_val).sub
            (continuousOn_eval_init (hξ_cont i.castSucc) (S := S₂) fun _ hy ↦ hy.1)).div
            ((continuousOn_eval_init (hξ_cont i.succ) (S := S₂) fun _ hy ↦ hy.1).sub
              (continuousOn_eval_init (hξ_cont i.castSucc) (S := S₂) fun _ hy ↦ hy.1))
            fun y ↦ by linarith [y.2.2.1, y.2.2.2])
          ((continuousOn_eval_init (hξ_cont i.castSucc) (S := snocProdIoo C)
            fun _ hy ↦ hy.1).add
            (((continuous_apply (Fin.last k)).comp continuous_subtype_val).mul
              ((continuousOn_eval_init (hξ_cont i.succ) (S := snocProdIoo C)
                fun _ hy ↦ hy.1).sub
                (continuousOn_eval_init (hξ_cont i.castSucc) (S := snocProdIoo C)
                  fun _ hy ↦ hy.1))))
          hdom' hφ_sa
        exact ⟨(Homeomorph.setCongr heq).trans e,
          (isSemialgebraicHomeomorph_setCongr hdom heq).trans he⟩

/-- If `C` is semialgebraically homeomorphic to `(0, 1)^d`, then `snocProdIoo C` is
semialgebraically homeomorphic to `(0, 1)^{d+1}`. -/
theorem isSemialgebraicHomeomorph_snocProdIoo_lift {k d : ℕ} {C : Set (Fin k → ℝ)}
    {ψ : ↥C ≃ₜ ↥(openCube d)} (hψ : IsSemialgebraicHomeomorph ψ) :
    ∃ ψ' : ↥(snocProdIoo C) ≃ₜ ↥(openCube (d + 1)), IsSemialgebraicHomeomorph ψ' := by
  have hC : TauCeti.IsSemialgebraic C := hψ.isSemialgebraic_dom
  let ψ' : ↥(snocProdIoo C) ≃ₜ ↥(openCube (d + 1)) :=
    { toFun := fun y ↦ ⟨Fin.snoc (α := fun _ ↦ ℝ) (ψ ⟨Fin.init y.1, y.2.1⟩).1
          (y.1 (Fin.last k)), fun i ↦ by
        cases i using Fin.lastCases with
        | cast j => simp [(ψ ⟨Fin.init y.1, y.2.1⟩).2 j]
        | last => simp [y.2.2]⟩
      invFun := fun z ↦ ⟨Fin.snoc (α := fun _ ↦ ℝ)
          (ψ.symm ⟨Fin.init z.1, fun j ↦ z.2 j.castSucc⟩).1 (z.1 (Fin.last d)),
        ⟨(Fin.init_snoc (α := fun _ ↦ ℝ) _ _).symm ▸
            (ψ.symm ⟨Fin.init z.1, fun j ↦ z.2 j.castSucc⟩).2,
          (Fin.snoc_last (α := fun _ ↦ ℝ) _ _).symm ▸ z.2 (Fin.last d)⟩⟩
      left_inv := fun y ↦ Subtype.ext (by
        have hinit : Fin.init (Fin.snoc (α := fun _ ↦ ℝ)
            (ψ ⟨Fin.init y.1, y.2.1⟩).1 (y.1 (Fin.last k))) =
            (ψ ⟨Fin.init y.1, y.2.1⟩).1 :=
          Fin.init_snoc (α := fun _ ↦ ℝ) _ _
        have h2 : (⟨Fin.init (Fin.snoc (α := fun _ ↦ ℝ)
            (ψ ⟨Fin.init y.1, y.2.1⟩).1 (y.1 (Fin.last k))),
            (hinit.symm ▸ (ψ ⟨Fin.init y.1, y.2.1⟩).2 :
              Fin.init (Fin.snoc (α := fun _ ↦ ℝ) (ψ ⟨Fin.init y.1, y.2.1⟩).1
                (y.1 (Fin.last k))) ∈ openCube d)⟩ : ↥(openCube d)) =
            ψ ⟨Fin.init y.1, y.2.1⟩ := Subtype.ext hinit
        have hlast : (Fin.snoc (α := fun _ ↦ ℝ) (ψ ⟨Fin.init y.1, y.2.1⟩).1
            (y.1 (Fin.last k))) (Fin.last d) = y.1 (Fin.last k) :=
          Fin.snoc_last _ _
        have hleft := congrArg (fun p ↦ Fin.snoc (α := fun _ ↦ ℝ) (ψ.symm p).1
          ((Fin.snoc (α := fun _ ↦ ℝ) (ψ ⟨Fin.init y.1, y.2.1⟩).1
            (y.1 (Fin.last k))) (Fin.last d))) h2
        change Fin.snoc (α := fun _ ↦ ℝ) (ψ.symm _).1 _ = y.1
        rw [hleft, ψ.symm_apply_apply, hlast]; exact Fin.snoc_init_self y.1)
      right_inv := fun z ↦ Subtype.ext (by
        have h1 : (⟨Fin.init (Fin.snoc (α := fun _ ↦ ℝ)
            (ψ.symm ⟨Fin.init z.1, fun j ↦ z.2 j.castSucc⟩).1 (z.1 (Fin.last d))),
            (Fin.init_snoc (α := fun _ ↦ ℝ) (z.1 (Fin.last d))
              (ψ.symm ⟨Fin.init z.1, fun j ↦ z.2 j.castSucc⟩).1).symm ▸
              (ψ.symm ⟨Fin.init z.1, fun j ↦ z.2 j.castSucc⟩).2⟩ : ↥C) =
            ψ.symm ⟨Fin.init z.1, fun j ↦ z.2 j.castSucc⟩ := by
          apply Subtype.ext
          exact Fin.init_snoc (α := fun _ ↦ ℝ) (z.1 (Fin.last d))
            (ψ.symm ⟨Fin.init z.1, fun j ↦ z.2 j.castSucc⟩).1
        have hlast : (Fin.snoc (α := fun _ ↦ ℝ)
            (ψ.symm ⟨Fin.init z.1, fun j ↦ z.2 j.castSucc⟩).1
            (z.1 (Fin.last d))) (Fin.last k) = z.1 (Fin.last d) :=
          Fin.snoc_last _ _
        have hright := congrArg (fun p ↦ Fin.snoc (α := fun _ ↦ ℝ) (ψ p).1
          ((Fin.snoc (α := fun _ ↦ ℝ)
            (ψ.symm ⟨Fin.init z.1, fun j ↦ z.2 j.castSucc⟩).1
            (z.1 (Fin.last d))) (Fin.last k))) h1
        change Fin.snoc (α := fun _ ↦ ℝ) (ψ _).1 _ = z.1
        rw [hright, ψ.apply_symm_apply, hlast]; exact Fin.snoc_init_self z.1)
      continuous_toFun := by
        refine (continuous_snoc_map ?_ ((continuous_apply (Fin.last k)).comp
          continuous_subtype_val)).subtype_mk _
        exact continuous_subtype_val.comp (ψ.continuous.comp
          ((continuous_init_real.comp continuous_subtype_val).subtype_mk _))
      continuous_invFun := by
        refine (continuous_snoc_map ?_ ((continuous_apply (Fin.last d)).comp
          continuous_subtype_val)).subtype_mk _
        exact continuous_subtype_val.comp (ψ.symm.continuous.comp
          ((continuous_init_real.comp continuous_subtype_val).subtype_mk _)) }
  have hdom := isSemialgebraic_snocProdIoo hC
  have hinit_sa : TauCeti.IsSemialgebraicOn (fun y : Fin (k + 1) → ℝ ↦ Fin.init y)
      (snocProdIoo C) :=
    (TauCeti.isSemialgebraicOn_eval (fun j : Fin k ↦ X j.castSucc) hdom).congr
      fun y _ ↦ funext fun j ↦ by simp [Fin.init]
  have hcomp_sa : TauCeti.IsSemialgebraicOn (fun y : Fin (k + 1) → ℝ ↦
      subtypeExtend ψ (Fin.init y)) (snocProdIoo C) :=
    hψ.comp hinit_sa fun y hy ↦ hy.1
  have hpi : TauCeti.IsSemialgebraicOn (fun y : Fin (k + 1) → ℝ ↦
      Fin.snoc (subtypeExtend ψ (Fin.init y)) (y (Fin.last k))) (snocProdIoo C) := by
    refine TauCeti.IsSemialgebraicOn.pi hdom fun i ↦ ?_
    cases i using Fin.lastCases with
    | cast j =>
      exact (hcomp_sa.eval_comp fun _ : Unit ↦ X j).congr fun y _ ↦ funext fun _ ↦ by
        simp [Fin.snoc_castSucc]
    | last =>
      exact (TauCeti.isSemialgebraicOn_eval (fun _ : Unit ↦ X (Fin.last k)) hdom).congr
        fun y _ ↦ funext fun _ ↦ by simp
  refine ⟨ψ', hpi.congr fun y hy ↦ ?_⟩
  rw [subtypeExtend_apply_of_mem (⇑ψ') hy]
  change Fin.snoc (subtypeExtend (⇑ψ) (Fin.init y)) (y (Fin.last k)) =
    (ψ' ⟨y, hy⟩ : Fin (d + 1) → ℝ)
  rw [subtypeExtend_apply_of_mem (⇑ψ) hy.1]
  rfl

end GraphAndBandCells

end Papers.arxiv_2607_07180
