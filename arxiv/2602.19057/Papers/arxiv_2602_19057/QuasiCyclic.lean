module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Rowshan, "Structural Analysis of
   Directional qLDPC Codes", arXiv:2602.19057 (v1), https://arxiv.org/abs/2602.19057. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import PaperLib.InformationTheory.Coding.GroupAlgebraCode
public import Papers.arxiv_2602_19057.TorusCode

/-!
# Quasi-Cyclic Block-Circulant Normal Form and Annihilator Rank Reduction

Formalizes the coarse-torus quasi-cyclic normal form and stabilizer-dependency annihilator rank
reduction for directional qLDPC codes under row alternation, under standard Lean axioms, following
Rowshan (`arXiv:2602.19057v1`, Sections VII.A–C and IX, and Appendices G–I and N):

1. **Coarse coordinates and parity-coset torsors (`CoarseTorus`, `QCRing`, `doubleZModHom`,
   `coarseToAncillaX`, `coarseToAncillaZ`, `coarseSumToData`)**: reduced torus
   `G₀ = ZMod mx × ZMod my`, bivariate group algebra `QCRing` with quotient isomorphism
   `qcRingBivariateEquiv`, doubling homomorphism `doubleZModHom`, base sites, and explicit
   bijections identifying `X`-ancillas, `Z`-ancillas, and data cosets with `G₀` and `G₀ ⊕ G₀`.
2. **Row-alternating QC check vectors and block-circulant expansion (`qcCheckVecX`, `qcCheckVecZ`,
   `hxMatrix_submatrix_eq_blockCirculantRow`, `hzMatrix_submatrix_eq_blockCirculantRow`)**:
   coarse-coset decomposition relative to `a_X = (1, 0)` and `a_Z = (0, 1)`, block-circulant
   matrix identity, and convolution-syndrome expansion.
3. **Stabilizer dependencies and annihilator rank formulas (`logicalDim_directionalCSSCode_eq_deps`,
   `finrank_ker_blockCirculantRow_qcRing`, `rank_blockCirculantRow_qcRing`,
   `kerHxTransposeEquivAnnihilator`, `kerHzTransposeEquivAnnihilator`,
   `rank_hxMatrix_rowAlternating`, `rank_hzMatrix_rowAlternating`,
   `logicalDim_rowAlternating_eq_annihilator_sum`)**: `k = dim ker(H_Xᵀ) + dim ker(H_Zᵀ)`,
   annihilator module isomorphisms, rank deficiency, and the row-alternating `k`-formula.

## Source correspondence

* `_analys_dir_codes8.tex`.

## Formalization Notes

None in the quasi-cyclic block-circulant expansion and annihilator rank reduction.
-/

public section

namespace Papers.arxiv_2602_19057

open Finset Matrix Polynomial InformationTheory

local instance instFactPrimeTwoQC : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private instance instNeZeroTwoMul {m : ℕ} [NeZero m] : NeZero (2 * m) :=
  ⟨Nat.mul_ne_zero (by decide) (NeZero.ne m)⟩

/-! ### Coarse coordinates, QC group algebra, and parity-coset bijections -/

/-- Coarse torus `G₀ = ZMod mx × ZMod my` parametrizing even translations `(2i, 2j)` on
`ZMod (2 * mx) × ZMod (2 * my)`. -/
abbrev CoarseTorus (mx my : ℕ) := ZMod mx × ZMod my

/-- Binary quasi-cyclic group algebra `𝔽₂[G₀]` over the coarse torus `ZMod mx × ZMod my`. -/
abbrev QCRing (mx my : ℕ) := AddMonoidAlgebra (ZMod 2) (CoarseTorus mx my)

/-- Bivariate polynomial quotient algebra isomorphism onto `QCRing mx my`. -/
noncomputable def qcRingBivariateEquiv (mx my : ℕ) [NeZero mx] [NeZero my] :
    (MvPolynomial (Fin 2) (ZMod 2) ⧸
      Ideal.span ({MvPolynomial.X 0 ^ mx - 1, MvPolynomial.X 1 ^ my - 1} :
        Set (MvPolynomial (Fin 2) (ZMod 2)))) ≃ₐ[ZMod 2] QCRing mx my :=
  bivariateQuotAlgEquiv (ZMod 2) mx my

theorem qcRingBivariateEquiv_def (mx my : ℕ) [NeZero mx] [NeZero my] :
    qcRingBivariateEquiv mx my = bivariateQuotAlgEquiv (ZMod 2) mx my := by rfl

/-- Injective additive homomorphism `ZMod m →+ ZMod (2 * m)` sending `x ↦ 2 * x`. -/
def doubleZModHom (m : ℕ) [NeZero m] : ZMod m →+ ZMod (2 * m) where
  toFun x := ((2 * x.val : ℕ) : ZMod (2 * m))
  map_zero' := by simp
  map_add' x y := by
    have h2 : 2 * x.val + 2 * y.val = 2 * m * ((x.val + y.val) / m) + 2 * (x + y).val := by
      have := Nat.div_add_mod (x.val + y.val) m; rw [ZMod.val_add]; linarith
    have hcast := congrArg (fun k : ℕ ↦ (k : ZMod (2 * m))) h2
    rw [Nat.cast_add (2 * x.val), Nat.cast_add (2 * m * _), Nat.cast_mul (2 * m),
      ZMod.natCast_self, zero_mul, zero_add] at hcast
    exact hcast.symm

theorem doubleZModHom_apply (m : ℕ) [NeZero m] (x : ZMod m) :
    doubleZModHom m x = ((2 * x.val : ℕ) : ZMod (2 * m)) := by rfl

theorem val_doubleZModHom (m : ℕ) [NeZero m] (x : ZMod m) :
    (doubleZModHom m x).val = 2 * x.val :=
  ZMod.val_natCast_of_lt (by have := ZMod.val_lt x; omega)

theorem val_one_add_doubleZModHom (m : ℕ) [NeZero m] (x : ZMod m) :
    (1 + doubleZModHom m x).val = 2 * x.val + 1 := by
  have heq : (1 : ZMod (2 * m)) + doubleZModHom m x = ((2 * x.val + 1 : ℕ) : ZMod (2 * m)) := by
    rw [doubleZModHom_apply, Nat.cast_add, Nat.cast_one, add_comm]
  rw [heq, ZMod.val_natCast_of_lt (by have := ZMod.val_lt x; omega)]

theorem doubleZModHom_injective (m : ℕ) [NeZero m] : Function.Injective (doubleZModHom m) := by
  intro x y h
  have hv := congrArg ZMod.val h
  rw [val_doubleZModHom, val_doubleZModHom] at hv
  exact ZMod.val_injective m (by omega)

theorem doubleZModHom_intCast (m : ℕ) [NeZero m] (z : ℤ) :
    doubleZModHom m (z : ZMod m) = ((2 * z : ℤ) : ZMod (2 * m)) := by
  rw [doubleZModHom_apply, ← Int.cast_natCast, ZMod.intCast_eq_intCast_iff, Int.modEq_iff_dvd]
  obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.mp <|
    (ZMod.intCast_eq_intCast_iff (((z : ZMod m).val : ℕ) : ℤ) z m).mp
      (by rw [Int.cast_natCast, ZMod.natCast_zmod_val])
  exact ⟨t, by push_cast; linarith⟩

/-- Base `X`-ancilla site `a_X = (1, 0)` under row alternation on `ZMod (2 * mx) × ZMod (2 * my)`.
-/
def baseAncillaX (mx my : ℕ) [NeZero mx] :
    AncillaXSite (2 * mx) (2 * my) (rowAlternatingLayout (2 * mx) (2 * my)) :=
  ⟨⟨(1, 0), by
    rw [isAncillaSite_def]; dsimp only
    have h1 := zmod_val_one_mod_two (n := 2 * mx) (even_two_mul mx)
    rw [ZMod.val_zero, Nat.odd_iff]; omega⟩, by
    rw [rowAlternatingLayout_eq_X_iff]; dsimp only; rw [ZMod.val_zero]; exact Even.zero⟩

/-- Base `Z`-ancilla site `a_Z = (0, 1)` under row alternation on `ZMod (2 * mx) × ZMod (2 * my)`.
-/
def baseAncillaZ (mx my : ℕ) [NeZero my] :
    AncillaZSite (2 * mx) (2 * my) (rowAlternatingLayout (2 * mx) (2 * my)) :=
  ⟨⟨(0, 1), by
    rw [isAncillaSite_def]; dsimp only
    have h1 := zmod_val_one_mod_two (n := 2 * my) (even_two_mul my)
    rw [ZMod.val_zero, Nat.odd_iff]; omega⟩, by
    rw [rowAlternatingLayout_eq_Z_iff]; dsimp only
    have h1 := zmod_val_one_mod_two (n := 2 * my) (even_two_mul my)
    rw [Nat.odd_iff]; omega⟩

/-- First base data site `q₀ = (0, 0)` on `ZMod (2 * mx) × ZMod (2 * my)`. -/
def baseData0 (mx my : ℕ) : DataSite (2 * mx) (2 * my) :=
  ⟨(0, 0), by rw [isDataSite_def]; dsimp only; simp⟩

/-- Second base data site `q₁ = (1, 1)` on `ZMod (2 * mx) × ZMod (2 * my)`. -/
def baseData1 (mx my : ℕ) [NeZero mx] [NeZero my] : DataSite (2 * mx) (2 * my) :=
  ⟨(1, 1), by
    rw [isDataSite_def]; dsimp only
    have hx := zmod_val_one_mod_two (n := 2 * mx) (even_two_mul mx)
    have hy := zmod_val_one_mod_two (n := 2 * my) (even_two_mul my)
    rw [Nat.even_iff]; omega⟩

@[simp, grind =] theorem coe_baseAncillaX (mx my : ℕ) [NeZero mx] :
    (baseAncillaX mx my).1.1 = (1, 0) := by rfl
@[simp, grind =] theorem coe_baseAncillaZ (mx my : ℕ) [NeZero my] :
    (baseAncillaZ mx my).1.1 = (0, 1) := by rfl
@[simp, grind =] theorem coe_baseData0 (mx my : ℕ) : (baseData0 mx my).1 = (0, 0) := by rfl
@[simp, grind =] theorem coe_baseData1 (mx my : ℕ) [NeZero mx] [NeZero my] :
    (baseData1 mx my).1 = (1, 1) := by rfl

private lemma doubleZModHom_div_two {m : ℕ} [NeZero m] {x : ZMod (2 * m)} (hx : x.val % 2 = 0) :
    doubleZModHom m ((x.val / 2 : ℕ) : ZMod m) = x := by
  apply ZMod.val_injective (2 * m)
  rw [val_doubleZModHom, ZMod.val_natCast_of_lt (by have := ZMod.val_lt x; omega)]; omega

private lemma one_add_doubleZModHom_div_two {m : ℕ} [NeZero m] {x : ZMod (2 * m)}
    (hx : x.val % 2 = 1) : 1 + doubleZModHom m ((x.val / 2 : ℕ) : ZMod m) = x := by
  apply ZMod.val_injective (2 * m)
  rw [val_one_add_doubleZModHom, ZMod.val_natCast_of_lt (by have := ZMod.val_lt x; omega)]; omega

/-- Coarse-coordinate bijection `G₀ ≃ AncillaXSite` sending `(i, j) ↦ a_X + (2i, 2j)`. -/
def coarseToAncillaX (mx my : ℕ) [NeZero mx] [NeZero my] :
    CoarseTorus mx my ≃
      AncillaXSite (2 * mx) (2 * my) (rowAlternatingLayout (2 * mx) (2 * my)) where
  toFun p := ⟨⟨(1 + doubleZModHom mx p.1, doubleZModHom my p.2), by
    rw [isAncillaSite_def]; dsimp only
    rw [val_one_add_doubleZModHom, val_doubleZModHom, Nat.odd_iff]; omega⟩, by
    rw [rowAlternatingLayout_eq_X_iff]; dsimp only; rw [val_doubleZModHom]; exact even_two_mul _⟩
  invFun a := (((a.1.1.1.val / 2 : ℕ) : ZMod mx), ((a.1.1.2.val / 2 : ℕ) : ZMod my))
  left_inv p := by
    ext <;> dsimp only
    · rw [val_one_add_doubleZModHom, show (2 * p.1.val + 1) / 2 = p.1.val by omega,
        ZMod.natCast_zmod_val]
    · rw [val_doubleZModHom, Nat.mul_div_right _ (by decide), ZMod.natCast_zmod_val]
  right_inv a := by
    have hay := Nat.even_iff.mp ((rowAlternatingLayout_eq_X_iff _ _ a.1).mp a.2)
    have hax : a.1.1.1.val % 2 = 1 := by have := Nat.odd_iff.mp a.1.2; omega
    ext <;> dsimp only
    · exact one_add_doubleZModHom_div_two hax
    · exact doubleZModHom_div_two hay

@[simp, grind =] theorem coe_coarseToAncillaX (mx my : ℕ) [NeZero mx] [NeZero my]
    (p : CoarseTorus mx my) :
    (coarseToAncillaX mx my p).1.1 = (1 + doubleZModHom mx p.1, doubleZModHom my p.2) := by rfl

/-- Coarse-coordinate bijection `G₀ ≃ AncillaZSite` sending `(i, j) ↦ a_Z + (2i, 2j)`. -/
def coarseToAncillaZ (mx my : ℕ) [NeZero mx] [NeZero my] :
    CoarseTorus mx my ≃
      AncillaZSite (2 * mx) (2 * my) (rowAlternatingLayout (2 * mx) (2 * my)) where
  toFun p := ⟨⟨(doubleZModHom mx p.1, 1 + doubleZModHom my p.2), by
    rw [isAncillaSite_def]; dsimp only
    rw [val_doubleZModHom, val_one_add_doubleZModHom, Nat.odd_iff]; omega⟩, by
    rw [rowAlternatingLayout_eq_Z_iff]; dsimp only
    rw [val_one_add_doubleZModHom, Nat.odd_iff]; omega⟩
  invFun b := (((b.1.1.1.val / 2 : ℕ) : ZMod mx), ((b.1.1.2.val / 2 : ℕ) : ZMod my))
  left_inv p := by
    ext <;> dsimp only
    · rw [val_doubleZModHom, Nat.mul_div_right _ (by decide), ZMod.natCast_zmod_val]
    · rw [val_one_add_doubleZModHom, show (2 * p.2.val + 1) / 2 = p.2.val by omega,
        ZMod.natCast_zmod_val]
  right_inv b := by
    have hby := Nat.odd_iff.mp ((rowAlternatingLayout_eq_Z_iff _ _ b.1).mp b.2)
    have hbx : b.1.1.1.val % 2 = 0 := by have := Nat.odd_iff.mp b.1.2; omega
    ext <;> dsimp only
    · exact doubleZModHom_div_two hbx
    · exact one_add_doubleZModHom_div_two hby

@[simp, grind =] theorem coe_coarseToAncillaZ (mx my : ℕ) [NeZero mx] [NeZero my]
    (p : CoarseTorus mx my) :
    (coarseToAncillaZ mx my p).1.1 = (doubleZModHom mx p.1, 1 + doubleZModHom my p.2) := by rfl

/-- Coarse-coordinate bijection `G₀ ⊕ G₀ ≃ DataSite` identifying `Sum.inl (i, j)` with
`q₀ + (2i, 2j)` and `Sum.inr (i, j)` with `q₁ + (2i, 2j)`. -/
def coarseSumToData (mx my : ℕ) [NeZero mx] [NeZero my] :
    CoarseTorus mx my ⊕ CoarseTorus mx my ≃ DataSite (2 * mx) (2 * my) where
  toFun
    | Sum.inl p => ⟨(doubleZModHom mx p.1, doubleZModHom my p.2), by
        rw [isDataSite_def]; dsimp only; rw [val_doubleZModHom, val_doubleZModHom, Nat.even_iff]
        omega⟩
    | Sum.inr p => ⟨(1 + doubleZModHom mx p.1, 1 + doubleZModHom my p.2), by
        rw [isDataSite_def]; dsimp only
        rw [val_one_add_doubleZModHom, val_one_add_doubleZModHom, Nat.even_iff]; omega⟩
  invFun d :=
    if d.1.1.val % 2 = 0 then
      Sum.inl (((d.1.1.val / 2 : ℕ) : ZMod mx), ((d.1.2.val / 2 : ℕ) : ZMod my))
    else
      Sum.inr (((d.1.1.val / 2 : ℕ) : ZMod mx), ((d.1.2.val / 2 : ℕ) : ZMod my))
  left_inv s := by
    rcases s with p | p <;> dsimp only
    · rw [val_doubleZModHom, val_doubleZModHom, show 2 * p.1.val % 2 = 0 by omega]
      simp only [↓reduceIte, Sum.inl.injEq]
      ext <;> dsimp only <;> rw [Nat.mul_div_right _ (by decide), ZMod.natCast_zmod_val]
    · rw [val_one_add_doubleZModHom, val_one_add_doubleZModHom,
        show (2 * p.1.val + 1) % 2 = 1 by omega]
      simp only [one_ne_zero, ↓reduceIte, Sum.inr.injEq]
      ext <;> dsimp only
      · rw [show (2 * p.1.val + 1) / 2 = p.1.val by omega, ZMod.natCast_zmod_val]
      · rw [show (2 * p.2.val + 1) / 2 = p.2.val by omega, ZMod.natCast_zmod_val]
  right_inv d := by
    have hd := Nat.even_iff.mp d.2
    by_cases hx : d.1.1.val % 2 = 0
    · simp only [hx, ↓reduceIte]; ext <;> dsimp only
      · exact doubleZModHom_div_two hx
      · exact doubleZModHom_div_two (by omega)
    · simp only [hx, ↓reduceIte]; ext <;> dsimp only
      · exact one_add_doubleZModHom_div_two (by omega)
      · exact one_add_doubleZModHom_div_two (by omega)

@[simp, grind =] theorem coe_coarseSumToData_inl (mx my : ℕ) [NeZero mx] [NeZero my]
    (p : CoarseTorus mx my) :
    (coarseSumToData mx my (Sum.inl p)).1 = (doubleZModHom mx p.1, doubleZModHom my p.2) := by rfl

@[simp, grind =] theorem coe_coarseSumToData_inr (mx my : ℕ) [NeZero mx] [NeZero my]
    (p : CoarseTorus mx my) :
    (coarseSumToData mx my (Sum.inr p)).1 =
      (1 + doubleZModHom mx p.1, 1 + doubleZModHom my p.2) := by rfl

/-! ### Row-alternating QC check vectors and block-circulant expansion -/

/-- Data-coset index `σ_X(q) ∈ Fin 2` (`0` for `q₀ + 2G₀`, `1` for `q₁ + 2G₀`) of `a_X + q`. -/
def qcCosetX (q : ℤ × ℤ) : Fin 2 := if Odd q.1 then 0 else 1

/-- Coarse displacement `δ_X(q) ∈ G₀` such that `a_X + q = q_{σ_X(q)} + 2 δ_X(q)` for odd-sum `q`.
-/
def qcDispX (mx my : ℕ) (q : ℤ × ℤ) : CoarseTorus mx my :=
  if Odd q.1 then ((((1 + q.1) / 2 : ℤ) : ZMod mx), ((q.2 / 2 : ℤ) : ZMod my))
  else (((q.1 / 2 : ℤ) : ZMod mx), (((q.2 - 1) / 2 : ℤ) : ZMod my))

/-- Data-coset index `σ_Z(q) ∈ Fin 2` (`0` for `q₀ + 2G₀`, `1` for `q₁ + 2G₀`) of `a_Z + q`. -/
def qcCosetZ (q : ℤ × ℤ) : Fin 2 := if Even q.1 then 0 else 1

/-- Coarse displacement `δ_Z(q) ∈ G₀` such that `a_Z + q = q_{σ_Z(q)} + 2 δ_Z(q)` for odd-sum `q`.
-/
def qcDispZ (mx my : ℕ) (q : ℤ × ℤ) : CoarseTorus mx my :=
  if Even q.1 then (((q.1 / 2 : ℤ) : ZMod mx), (((1 + q.2) / 2 : ℤ) : ZMod my))
  else ((((q.1 - 1) / 2 : ℤ) : ZMod mx), ((q.2 / 2 : ℤ) : ZMod my))

theorem qcCosetX_def (q : ℤ × ℤ) : qcCosetX q = if Odd q.1 then 0 else 1 := by rfl
theorem qcCosetZ_def (q : ℤ × ℤ) : qcCosetZ q = if Even q.1 then 0 else 1 := by rfl

theorem qcDispX_def (mx my : ℕ) (q : ℤ × ℤ) :
    qcDispX mx my q =
      if Odd q.1 then ((((1 + q.1) / 2 : ℤ) : ZMod mx), ((q.2 / 2 : ℤ) : ZMod my))
      else (((q.1 / 2 : ℤ) : ZMod mx), (((q.2 - 1) / 2 : ℤ) : ZMod my)) := by rfl

theorem qcDispZ_def (mx my : ℕ) (q : ℤ × ℤ) :
    qcDispZ mx my q =
      if Even q.1 then (((q.1 / 2 : ℤ) : ZMod mx), (((1 + q.2) / 2 : ℤ) : ZMod my))
      else ((((q.1 - 1) / 2 : ℤ) : ZMod mx), ((q.2 / 2 : ℤ) : ZMod my)) := by rfl

/-- Translating `coarseToAncillaX mx my p` by an odd-sum offset `q` lands in `coarseSumToData`
at coset `qcCosetX q` and coarse displacement `p + qcDispX mx my q`. -/
theorem translateAncillaByOffset_coarseToAncillaX (mx my : ℕ) [NeZero mx] [NeZero my]
    (p : CoarseTorus mx my) (q : ℤ × ℤ) (hq : Odd (q.1 + q.2)) :
    translateAncillaByOffset (even_two_mul mx) (even_two_mul my)
        (coarseToAncillaX mx my p).1 q hq =
      coarseSumToData mx my
        (if Odd q.1 then Sum.inl (p + qcDispX mx my q) else Sum.inr (p + qcDispX mx my q)) := by
  have hsum := Int.odd_iff.mp hq
  by_cases hqx : Odd q.1
  · have hqx' := Int.odd_iff.mp hqx
    have h1 : 2 * ((1 + q.1) / 2) = 1 + q.1 := by omega
    have h2 : 2 * (q.2 / 2) = q.2 := by omega
    rw [Subtype.ext_iff, coe_translateAncillaByOffset, coe_coarseToAncillaX]
    simp only [hqx, ↓reduceIte, coe_coarseSumToData_inl, qcDispX_def, Prod.fst_add, Prod.snd_add,
      map_add, doubleZModHom_intCast, h1, h2, Prod.mk.injEq]
    push_cast; exact ⟨by ring, trivial⟩
  · have hqx' : q.1 % 2 = 0 := by rw [Int.odd_iff] at hqx; omega
    have h1 : 2 * (q.1 / 2) = q.1 := by omega
    have h2 : 2 * ((q.2 - 1) / 2) = q.2 - 1 := by omega
    rw [Subtype.ext_iff, coe_translateAncillaByOffset, coe_coarseToAncillaX]
    simp only [hqx, ↓reduceIte, coe_coarseSumToData_inr, qcDispX_def, Prod.fst_add, Prod.snd_add,
      map_add, doubleZModHom_intCast, h1, h2, Prod.mk.injEq]
    push_cast; exact ⟨by ring, by ring⟩

/-- Translating `coarseToAncillaZ mx my p` by an odd-sum offset `q` lands in `coarseSumToData`
at coset `qcCosetZ q` and coarse displacement `p + qcDispZ mx my q`. -/
theorem translateAncillaByOffset_coarseToAncillaZ (mx my : ℕ) [NeZero mx] [NeZero my]
    (p : CoarseTorus mx my) (q : ℤ × ℤ) (hq : Odd (q.1 + q.2)) :
    translateAncillaByOffset (even_two_mul mx) (even_two_mul my)
        (coarseToAncillaZ mx my p).1 q hq =
      coarseSumToData mx my
        (if Even q.1 then Sum.inl (p + qcDispZ mx my q) else Sum.inr (p + qcDispZ mx my q)) := by
  have hsum := Int.odd_iff.mp hq
  by_cases hqx : Even q.1
  · have hqx' := Int.even_iff.mp hqx
    have h1 : 2 * (q.1 / 2) = q.1 := by omega
    have h2 : 2 * ((1 + q.2) / 2) = 1 + q.2 := by omega
    rw [Subtype.ext_iff, coe_translateAncillaByOffset, coe_coarseToAncillaZ]
    simp only [hqx, ↓reduceIte, coe_coarseSumToData_inl, qcDispZ_def, Prod.fst_add, Prod.snd_add,
      map_add, doubleZModHom_intCast, h1, h2, Prod.mk.injEq]
    push_cast; exact ⟨trivial, by ring⟩
  · have hqx' : q.1 % 2 = 1 := by rw [Int.even_iff] at hqx; omega
    have h1 : 2 * ((q.1 - 1) / 2) = q.1 - 1 := by omega
    have h2 : 2 * (q.2 / 2) = q.2 := by omega
    rw [Subtype.ext_iff, coe_translateAncillaByOffset, coe_coarseToAncillaZ]
    simp only [hqx, ↓reduceIte, coe_coarseSumToData_inr, qcDispZ_def, Prod.fst_add, Prod.snd_add,
      map_add, doubleZModHom_intCast, h1, h2, Prod.mk.injEq]
    push_cast; exact ⟨by ring, by ring⟩

/-- Row-alternating `X`-type QC check vector `(h₀, h₁) ∈ QCRing mx my × QCRing mx my` of `W`. -/
noncomputable def qcCheckVecX (mx my : ℕ) (W : DirectionWord) : QCRing mx my × QCRing mx my :=
  (∑ j : Fin W.length,
      if Odd (routeOffset W j).1 then
        AddMonoidAlgebra.single (qcDispX mx my (routeOffset W j)) 1 else 0,
    ∑ j : Fin W.length,
      if Even (routeOffset W j).1 then
        AddMonoidAlgebra.single (qcDispX mx my (routeOffset W j)) 1 else 0)

/-- Row-alternating `Z`-type QC check vector `(g₀, g₁) ∈ QCRing mx my × QCRing mx my` of `W`. -/
noncomputable def qcCheckVecZ (mx my : ℕ) (W : DirectionWord) : QCRing mx my × QCRing mx my :=
  (∑ j : Fin W.length,
      if Even (routeOffset W j).1 then
        AddMonoidAlgebra.single (qcDispZ mx my (routeOffset W j)) 1 else 0,
    ∑ j : Fin W.length,
      if Odd (routeOffset W j).1 then
        AddMonoidAlgebra.single (qcDispZ mx my (routeOffset W j)) 1 else 0)

theorem qcCheckVecX_def (mx my : ℕ) (W : DirectionWord) :
    qcCheckVecX mx my W =
      (∑ j : Fin W.length,
          if Odd (routeOffset W j).1 then
            AddMonoidAlgebra.single (qcDispX mx my (routeOffset W j)) 1 else 0,
        ∑ j : Fin W.length,
          if Even (routeOffset W j).1 then
            AddMonoidAlgebra.single (qcDispX mx my (routeOffset W j)) 1 else 0) := by rfl

theorem qcCheckVecZ_def (mx my : ℕ) (W : DirectionWord) :
    qcCheckVecZ mx my W =
      (∑ j : Fin W.length,
          if Even (routeOffset W j).1 then
            AddMonoidAlgebra.single (qcDispZ mx my (routeOffset W j)) 1 else 0,
        ∑ j : Fin W.length,
          if Odd (routeOffset W j).1 then
            AddMonoidAlgebra.single (qcDispZ mx my (routeOffset W j)) 1 else 0) := by rfl

private lemma sum_fin_routeOffset_eq_sum_supportPattern {M : Type*} [AddCommMonoid M]
    (W : DirectionWord) (hnodup : (routeOffsets W).Nodup) (F : ℤ × ℤ → M) :
    (∑ j : Fin W.length, F (routeOffset W j)) = ∑ q ∈ supportPattern W, F q := by
  have hnodup' : ((List.range W.length).map (routeOffset W)).Nodup := by
    rw [← routeOffsets_def]; exact hnodup
  have hinj : Function.Injective (fun j : Fin W.length ↦ routeOffset W j) := fun i j hij ↦
    Fin.ext ((hnodup'.getElem_inj_iff (i := i.1) (j := j.1)
      (hi := by simp) (hj := by simp)).mp (by simpa using hij))
  have himg : Finset.univ.image (fun j : Fin W.length ↦ routeOffset W j) = supportPattern W := by
    ext q; simp only [Finset.mem_image, Finset.mem_univ, true_and, mem_supportPattern_iff]
    exact ⟨fun ⟨j, hj⟩ ↦ ⟨j.1, j.2, hj⟩, fun ⟨j, hj, hq⟩ ↦ ⟨⟨j, hj⟩, hq⟩⟩
  rw [← himg, Finset.sum_image (fun _ _ _ _ hij ↦ hinj hij)]

/-- When `routeOffsets W` has no duplicate offsets, `qcCheckVecX` equals the sum over
`supportPattern W` partitioned by `qcCosetX`. -/
theorem qcCheckVecX_eq_sum_supportPattern (mx my : ℕ) (W : DirectionWord)
    (hnodup : (routeOffsets W).Nodup) :
    qcCheckVecX mx my W =
      (∑ q ∈ (supportPattern W).filter (fun q ↦ qcCosetX q = 0),
          AddMonoidAlgebra.single (qcDispX mx my q) 1,
        ∑ q ∈ (supportPattern W).filter (fun q ↦ qcCosetX q = 1),
          AddMonoidAlgebra.single (qcDispX mx my q) 1) := by
  rw [qcCheckVecX_def]
  refine Prod.ext ?_ ?_ <;> dsimp only
  · rw [sum_fin_routeOffset_eq_sum_supportPattern W hnodup
        (fun q ↦ if Odd q.1 then AddMonoidAlgebra.single (qcDispX mx my q) 1 else 0),
      Finset.sum_filter]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [qcCosetX_def]; by_cases h : Odd q.1 <;> simp [h]
  · rw [sum_fin_routeOffset_eq_sum_supportPattern W hnodup
        (fun q ↦ if Even q.1 then AddMonoidAlgebra.single (qcDispX mx my q) 1 else 0),
      Finset.sum_filter]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [qcCosetX_def]
    by_cases h : Odd q.1
    · simp [h, Int.not_even_iff_odd.mpr h]
    · simp [h, Int.not_odd_iff_even.mp h]

/-- When `routeOffsets W` has no duplicate offsets, `qcCheckVecZ` equals the sum over
`supportPattern W` partitioned by `qcCosetZ`. -/
theorem qcCheckVecZ_eq_sum_supportPattern (mx my : ℕ) (W : DirectionWord)
    (hnodup : (routeOffsets W).Nodup) :
    qcCheckVecZ mx my W =
      (∑ q ∈ (supportPattern W).filter (fun q ↦ qcCosetZ q = 0),
          AddMonoidAlgebra.single (qcDispZ mx my q) 1,
        ∑ q ∈ (supportPattern W).filter (fun q ↦ qcCosetZ q = 1),
          AddMonoidAlgebra.single (qcDispZ mx my q) 1) := by
  rw [qcCheckVecZ_def]
  refine Prod.ext ?_ ?_ <;> dsimp only
  · rw [sum_fin_routeOffset_eq_sum_supportPattern W hnodup
        (fun q ↦ if Even q.1 then AddMonoidAlgebra.single (qcDispZ mx my q) 1 else 0),
      Finset.sum_filter]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [qcCosetZ_def]; by_cases h : Even q.1 <;> simp [h]
  · rw [sum_fin_routeOffset_eq_sum_supportPattern W hnodup
        (fun q ↦ if Odd q.1 then AddMonoidAlgebra.single (qcDispZ mx my q) 1 else 0),
      Finset.sum_filter]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [qcCosetZ_def]
    by_cases h : Even q.1
    · simp [h, Int.not_odd_iff_even.mpr h]
    · simp [h, Int.not_even_iff_odd.mp h]

private lemma coeff_sum_ite_single {mx my n : ℕ} [NeZero mx] [NeZero my]
    (P : Fin n → Prop) [DecidablePred P]
    (δ : Fin n → CoarseTorus mx my) (x : CoarseTorus mx my) :
    (∑ j : Fin n,
        if P j then (AddMonoidAlgebra.single (δ j) 1 : QCRing mx my) else 0).coeff x =
      ∑ j : Fin n, if P j ∧ δ j = x then 1 else 0 := by
  rw [← groupAlgebraEquivFun_apply, map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hp : P j
  · simp only [hp, ↓reduceIte, true_and, groupAlgebraEquivFun_single, Pi.single_apply, eq_comm]
  · simp [hp]

private lemma add_eq_iff_eq_sub_left {G : Type*} [AddCommGroup G] (p d r : G) :
    r = p + d ↔ d = r - p := by
  rw [eq_comm, add_comm p d, eq_sub_iff_add_eq]

/-- Under row alternation, reindexing `hxMatrix` by `coarseToAncillaX` and `coarseSumToData`
yields `blockCirculantRow (qcCheckVecX mx my W)`. -/
theorem hxMatrix_submatrix_eq_blockCirculantRow (mx my : ℕ) [NeZero mx] [NeZero my]
    (W : DirectionWord) :
    (hxMatrix (2 * mx) (2 * my) (even_two_mul mx) (even_two_mul my) W
        (rowAlternatingLayout (2 * mx) (2 * my))).submatrix
      (coarseToAncillaX mx my) (coarseSumToData mx my) =
      blockCirculantRow (qcCheckVecX mx my W) := by
  ext p s
  rw [Matrix.submatrix_apply, hxMatrix_apply, routeCheckRow_def, Finset.sum_apply,
    blockCirculantRow_def]
  rcases s with r | r
  · rw [Matrix.fromCols_apply_inl, groupCirculant_apply, qcCheckVecX_def, coeff_sum_ite_single]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [translateAncillaByOffset_coarseToAncillaX, Pi.single_apply]
    simp only [(coarseSumToData mx my).injective.eq_iff]
    by_cases hodd : Odd (routeOffset W j).1
    · simp only [hodd, ↓reduceIte, true_and, Sum.inl.injEq, add_eq_iff_eq_sub_left]
    · simp [hodd]
  · rw [Matrix.fromCols_apply_inr, groupCirculant_apply, qcCheckVecX_def, coeff_sum_ite_single]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [translateAncillaByOffset_coarseToAncillaX, Pi.single_apply]
    simp only [(coarseSumToData mx my).injective.eq_iff, ← Int.not_odd_iff_even]
    by_cases hodd : Odd (routeOffset W j).1
    · simp [hodd]
    · simp only [hodd, ↓reduceIte, not_false_eq_true, true_and, Sum.inr.injEq,
        add_eq_iff_eq_sub_left]

/-- Under row alternation, reindexing `hzMatrix` by `coarseToAncillaZ` and `coarseSumToData`
yields `blockCirculantRow (qcCheckVecZ mx my W)`. -/
theorem hzMatrix_submatrix_eq_blockCirculantRow (mx my : ℕ) [NeZero mx] [NeZero my]
    (W : DirectionWord) :
    (hzMatrix (2 * mx) (2 * my) (even_two_mul mx) (even_two_mul my) W
        (rowAlternatingLayout (2 * mx) (2 * my))).submatrix
      (coarseToAncillaZ mx my) (coarseSumToData mx my) =
      blockCirculantRow (qcCheckVecZ mx my W) := by
  ext p s
  rw [Matrix.submatrix_apply, hzMatrix_apply, routeCheckRow_def, Finset.sum_apply,
    blockCirculantRow_def]
  rcases s with r | r
  · rw [Matrix.fromCols_apply_inl, groupCirculant_apply, qcCheckVecZ_def, coeff_sum_ite_single]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [translateAncillaByOffset_coarseToAncillaZ, Pi.single_apply]
    simp only [(coarseSumToData mx my).injective.eq_iff]
    by_cases hev : Even (routeOffset W j).1
    · simp only [hev, ↓reduceIte, true_and, Sum.inl.injEq, add_eq_iff_eq_sub_left]
    · simp [hev]
  · rw [Matrix.fromCols_apply_inr, groupCirculant_apply, qcCheckVecZ_def, coeff_sum_ite_single]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [translateAncillaByOffset_coarseToAncillaZ, Pi.single_apply]
    simp only [(coarseSumToData mx my).injective.eq_iff, ← Int.not_even_iff_odd]
    by_cases hev : Even (routeOffset W j).1
    · simp [hev]
    · simp only [hev, ↓reduceIte, not_false_eq_true, true_and, Sum.inr.injEq,
        add_eq_iff_eq_sub_left]

private lemma vecMul_comp_symm_comp {A D G S R : Type*} [CommSemiring R] [Fintype A] [Fintype G]
    (M : Matrix A D R) (eA : G ≃ A) (eD : S ≃ D) (v : G → R) :
    ((v ∘ eA.symm) ᵥ* M) ∘ eD = v ᵥ* M.submatrix eA eD := by
  ext s
  simp only [Function.comp_apply, Matrix.vecMul_apply]
  exact (Equiv.sum_comp eA (fun a ↦ v (eA.symm a) * M a (eD s))).symm.trans
    (Finset.sum_congr rfl fun g _ ↦ by simp)

/-- Convolution-syndrome form for `H_X` under row alternation: left-multiplying `hxMatrix` by row
coefficients `f ∈ QCRing mx my` produces `(f * h₀, f * h₁)` on the two data cosets. -/
theorem vecMul_hxMatrix_rowAlternating (mx my : ℕ) [NeZero mx] [NeZero my]
    (W : DirectionWord) (f : QCRing mx my) :
    (((groupAlgebraEquivFun f) ∘ (coarseToAncillaX mx my).symm) ᵥ*
        hxMatrix (2 * mx) (2 * my) (even_two_mul mx) (even_two_mul my) W
          (rowAlternatingLayout (2 * mx) (2 * my))) ∘
      coarseSumToData mx my =
      Sum.elim (groupAlgebraEquivFun (f * (qcCheckVecX mx my W).1))
        (groupAlgebraEquivFun (f * (qcCheckVecX mx my W).2)) := by
  rw [vecMul_comp_symm_comp, hxMatrix_submatrix_eq_blockCirculantRow, vecMul_blockCirculantRow]

/-- Convolution-syndrome form for `H_Z` under row alternation: left-multiplying `hzMatrix` by row
coefficients `f ∈ QCRing mx my` produces `(f * g₀, f * g₁)` on the two data cosets. -/
theorem vecMul_hzMatrix_rowAlternating (mx my : ℕ) [NeZero mx] [NeZero my]
    (W : DirectionWord) (f : QCRing mx my) :
    (((groupAlgebraEquivFun f) ∘ (coarseToAncillaZ mx my).symm) ᵥ*
        hzMatrix (2 * mx) (2 * my) (even_two_mul mx) (even_two_mul my) W
          (rowAlternatingLayout (2 * mx) (2 * my))) ∘
      coarseSumToData mx my =
      Sum.elim (groupAlgebraEquivFun (f * (qcCheckVecZ mx my W).1))
        (groupAlgebraEquivFun (f * (qcCheckVecZ mx my W).2)) := by
  rw [vecMul_comp_symm_comp, hzMatrix_submatrix_eq_blockCirculantRow, vecMul_blockCirculantRow]

/-! ### Stabilizer dependencies, annihilator module isomorphisms, and rank deficiency -/

/-- For any layout `α` on an even torus, the total number of `X`- and `Z`-ancillas equals the
number of data sites. -/
theorem card_ancillaXSite_add_card_ancillaZSite (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly]
    (hLx : Even Lx) (hLy : Even Ly) (α : TorusLayout Lx Ly) :
    Fintype.card (AncillaXSite Lx Ly α) + Fintype.card (AncillaZSite Lx Ly α) =
      Fintype.card (DataSite Lx Ly) := by
  have hc := Fintype.card_subtype_compl (fun a : AncillaSite Lx Ly ↦ α a = PauliType.X)
  have heq : Fintype.card {a : AncillaSite Lx Ly // ¬ (α a = PauliType.X)} =
      Fintype.card (AncillaZSite Lx Ly α) :=
    Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ PauliType.ne_X_iff_eq_Z _)
  have hle : Fintype.card (AncillaXSite Lx Ly α) ≤ Fintype.card (AncillaSite Lx Ly) :=
    Fintype.card_subtype_le (fun a : AncillaSite Lx Ly ↦ α a = PauliType.X)
  change Fintype.card {a : AncillaSite Lx Ly // ¬ (α a = PauliType.X)} =
    Fintype.card (AncillaSite Lx Ly) - Fintype.card (AncillaXSite Lx Ly α) at hc
  rw [heq, card_ancillaSite Lx Ly hLx hLy] at hc
  rw [card_ancillaSite Lx Ly hLx hLy] at hle
  rw [card_dataSite Lx Ly hLx hLy]; omega

/-- For any commuting layout on an even checkerboard torus, the CSS logical dimension equals the
total number of independent `X`- and `Z`-stabilizer dependencies:
`k = dim ker(H_Xᵀ) + dim ker(H_Zᵀ)`. -/
theorem logicalDim_directionalCSSCode_eq_deps (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly]
    (hLx : Even Lx) (hLy : Even Ly) (W : DirectionWord) (α : TorusLayout Lx Ly)
    (hcomm : IsCommutingTorusLayout Lx Ly hLx hLy W α) :
    (directionalCSSCode Lx Ly hLx hLy W α hcomm).logicalDim =
      Module.finrank (ZMod 2) (LinearMap.ker (hxMatrix Lx Ly hLx hLy W α)ᵀ.mulVecLin) +
        Module.finrank (ZMod 2) (LinearMap.ker (hzMatrix Lx Ly hLx hLy W α)ᵀ.mulVecLin) := by
  rw [← directionalCSSCode_hX Lx Ly hLx hLy W α hcomm,
    ← directionalCSSCode_hZ Lx Ly hLx hLy W α hcomm]
  exact CSSCode.logicalDim_eq_finrank_ker_transpose (directionalCSSCode Lx Ly hLx hLy W α hcomm)
    (card_ancillaXSite_add_card_ancillaZSite Lx Ly hLx hLy α)

private def kerTransposeSubmatrixEquiv {A D G S : Type*} [Fintype A] [Fintype G]
    (M : Matrix A D (ZMod 2)) (eA : G ≃ A) (eD : S ≃ D) :
    LinearMap.ker Mᵀ.mulVecLin ≃ₗ[ZMod 2] LinearMap.ker (M.submatrix eA eD)ᵀ.mulVecLin where
  toFun x := ⟨x.1 ∘ eA, by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_transpose,
      ← vecMul_comp_symm_comp]
    have hx : x.1 ᵥ* M = 0 := by rw [← Matrix.mulVec_transpose]; exact LinearMap.mem_ker.mp x.2
    have hcomp : (x.1 ∘ eA) ∘ eA.symm = x.1 := by ext a; simp
    rw [hcomp, hx]; rfl⟩
  invFun y := ⟨y.1 ∘ eA.symm, by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_transpose]
    have hy : y.1 ᵥ* M.submatrix eA eD = 0 := by
      rw [← Matrix.mulVec_transpose]; exact LinearMap.mem_ker.mp y.2
    have hcomp : ((y.1 ∘ eA.symm) ᵥ* M) ∘ eD = 0 := by rw [vecMul_comp_symm_comp, hy]
    ext d; simpa using congrFun hcomp (eD.symm d)⟩
  left_inv x := by ext a; simp
  right_inv y := by ext g; simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Dimension of the left kernel of a two-block quasi-cyclic matrix over `QCRing mx my` equals
`finrank (annihilatorPair h)`. -/
theorem finrank_ker_blockCirculantRow_qcRing (mx my : ℕ) [NeZero mx] [NeZero my]
    (h : QCRing mx my × QCRing mx my) :
    Module.finrank (ZMod 2) (LinearMap.ker (blockCirculantRow h)ᵀ.mulVecLin) =
      Module.finrank (ZMod 2) (annihilatorPair h) :=
  finrank_ker_transpose_blockCirculantRow h

/-- Rank deficiency of a two-block quasi-cyclic matrix over `QCRing mx my`:
`rank [C(h₀) | C(h₁)] = mx * my - dim Ann(h)`. -/
theorem rank_blockCirculantRow_qcRing (mx my : ℕ) [NeZero mx] [NeZero my]
    (h : QCRing mx my × QCRing mx my) :
    (blockCirculantRow h).rank = mx * my - Module.finrank (ZMod 2) (annihilatorPair h) := by
  rw [rank_blockCirculantRow, Fintype.card_prod, ZMod.card, ZMod.card]

/-- Linear isomorphism identifying `ker(H_Xᵀ)` under row alternation with
`annihilatorPair (qcCheckVecX mx my W)`. -/
noncomputable def kerHxTransposeEquivAnnihilator (mx my : ℕ) [NeZero mx] [NeZero my]
    (W : DirectionWord) :
    LinearMap.ker
        (hxMatrix (2 * mx) (2 * my) (even_two_mul mx) (even_two_mul my) W
          (rowAlternatingLayout (2 * mx) (2 * my)))ᵀ.mulVecLin ≃ₗ[ZMod 2]
      annihilatorPair (qcCheckVecX mx my W) :=
  (kerTransposeSubmatrixEquiv _ (coarseToAncillaX mx my) (coarseSumToData mx my)).trans
    (by
      rw [hxMatrix_submatrix_eq_blockCirculantRow]
      exact kerTransposeBlockCirculantRowEquiv (qcCheckVecX mx my W))

/-- Linear isomorphism identifying `ker(H_Zᵀ)` under row alternation with
`annihilatorPair (qcCheckVecZ mx my W)`. -/
noncomputable def kerHzTransposeEquivAnnihilator (mx my : ℕ) [NeZero mx] [NeZero my]
    (W : DirectionWord) :
    LinearMap.ker
        (hzMatrix (2 * mx) (2 * my) (even_two_mul mx) (even_two_mul my) W
          (rowAlternatingLayout (2 * mx) (2 * my)))ᵀ.mulVecLin ≃ₗ[ZMod 2]
      annihilatorPair (qcCheckVecZ mx my W) :=
  (kerTransposeSubmatrixEquiv _ (coarseToAncillaZ mx my) (coarseSumToData mx my)).trans
    (by
      rw [hzMatrix_submatrix_eq_blockCirculantRow]
      exact kerTransposeBlockCirculantRowEquiv (qcCheckVecZ mx my W))

/-- Dimension of `ker(H_Xᵀ)` under row alternation equals `finrank (annihilatorPair h_X)`. -/
theorem finrank_ker_hxMatrix_transpose (mx my : ℕ) [NeZero mx] [NeZero my] (W : DirectionWord) :
    Module.finrank (ZMod 2)
        (LinearMap.ker
          (hxMatrix (2 * mx) (2 * my) (even_two_mul mx) (even_two_mul my) W
            (rowAlternatingLayout (2 * mx) (2 * my)))ᵀ.mulVecLin) =
      Module.finrank (ZMod 2) (annihilatorPair (qcCheckVecX mx my W)) :=
  (kerHxTransposeEquivAnnihilator mx my W).finrank_eq

/-- Dimension of `ker(H_Zᵀ)` under row alternation equals `finrank (annihilatorPair h_Z)`. -/
theorem finrank_ker_hzMatrix_transpose (mx my : ℕ) [NeZero mx] [NeZero my] (W : DirectionWord) :
    Module.finrank (ZMod 2)
        (LinearMap.ker
          (hzMatrix (2 * mx) (2 * my) (even_two_mul mx) (even_two_mul my) W
            (rowAlternatingLayout (2 * mx) (2 * my)))ᵀ.mulVecLin) =
      Module.finrank (ZMod 2) (annihilatorPair (qcCheckVecZ mx my W)) :=
  (kerHzTransposeEquivAnnihilator mx my W).finrank_eq

/-- Rank deficiency of `H_X` under row alternation: `rank(H_X) = mx * my - dim Ann(h_X)`. -/
theorem rank_hxMatrix_rowAlternating (mx my : ℕ) [NeZero mx] [NeZero my] (W : DirectionWord) :
    (hxMatrix (2 * mx) (2 * my) (even_two_mul mx) (even_two_mul my) W
        (rowAlternatingLayout (2 * mx) (2 * my))).rank =
      mx * my - Module.finrank (ZMod 2) (annihilatorPair (qcCheckVecX mx my W)) := by
  let HX := hxMatrix (2 * mx) (2 * my) (even_two_mul mx) (even_two_mul my) W
    (rowAlternatingLayout (2 * mx) (2 * my))
  have hcb := Matrix.finrank_checkedBy HXᵀ
  rw [Matrix.checkedBy_def, finrank_ker_hxMatrix_transpose, Matrix.rank_transpose,
    card_ancillaXSite_rowAlternating_two_mul] at hcb
  have hle : HX.rank ≤ mx * my := by
    rw [← card_ancillaXSite_rowAlternating_two_mul mx my, ← Matrix.rank_transpose]
    exact Matrix.rank_le_card_width HXᵀ
  change HX.rank = mx * my - _
  generalize mx * my = N at hcb hle ⊢; omega

/-- Rank deficiency of `H_Z` under row alternation: `rank(H_Z) = mx * my - dim Ann(h_Z)`. -/
theorem rank_hzMatrix_rowAlternating (mx my : ℕ) [NeZero mx] [NeZero my] (W : DirectionWord) :
    (hzMatrix (2 * mx) (2 * my) (even_two_mul mx) (even_two_mul my) W
        (rowAlternatingLayout (2 * mx) (2 * my))).rank =
      mx * my - Module.finrank (ZMod 2) (annihilatorPair (qcCheckVecZ mx my W)) := by
  let HZ := hzMatrix (2 * mx) (2 * my) (even_two_mul mx) (even_two_mul my) W
    (rowAlternatingLayout (2 * mx) (2 * my))
  have hcb := Matrix.finrank_checkedBy HZᵀ
  rw [Matrix.checkedBy_def, finrank_ker_hzMatrix_transpose, Matrix.rank_transpose,
    card_ancillaZSite_rowAlternating_two_mul] at hcb
  have hle : HZ.rank ≤ mx * my := by
    rw [← card_ancillaZSite_rowAlternating_two_mul mx my, ← Matrix.rank_transpose]
    exact Matrix.rank_le_card_width HZᵀ
  change HZ.rank = mx * my - _
  generalize mx * my = N at hcb hle ⊢; omega

/-- Row-alternating `k`-formula via annihilators: `k = dim Ann(h_X) + dim Ann(h_Z)`. -/
theorem logicalDim_rowAlternating_eq_annihilator_sum (mx my : ℕ) [NeZero mx] [NeZero my]
    (W : DirectionWord)
    (hcomm : IsCommutingTorusLayout (2 * mx) (2 * my) (even_two_mul mx) (even_two_mul my) W
      (rowAlternatingLayout (2 * mx) (2 * my))) :
    (directionalCSSCode (2 * mx) (2 * my) (even_two_mul mx) (even_two_mul my) W
        (rowAlternatingLayout (2 * mx) (2 * my)) hcomm).logicalDim =
      Module.finrank (ZMod 2) (annihilatorPair (qcCheckVecX mx my W)) +
        Module.finrank (ZMod 2) (annihilatorPair (qcCheckVecZ mx my W)) := by
  rw [logicalDim_directionalCSSCode_eq_deps, finrank_ker_hxMatrix_transpose,
    finrank_ker_hzMatrix_transpose]


end Papers.arxiv_2602_19057
