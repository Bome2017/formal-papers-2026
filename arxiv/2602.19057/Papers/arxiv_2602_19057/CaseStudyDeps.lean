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


public import Papers.arxiv_2602_19057.DimensionCollapse

import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Commensurate `12m × 6m` Case-Study Family: Parameters and Mod-6 Row Dependencies

Formalizes the structured `G_m = ZMod (12 * m) × ZMod (6 * m)` case-study torus family for
`W = NE^2NE^2N` under row alternation and its explicit mod-6 row-class stabilizer dependencies,
under standard Lean axioms, following Rowshan (`arXiv:2602.19057v1`, Sections X.C and XI,
Table II, and Appendix O):

1. **Case-study family parameters (`caseStudyCSSCode`, `card_dataSite_caseStudy`,
   `card_ancillaXSite_caseStudy`, `card_ancillaZSite_caseStudy`, `logicalDim_caseStudyCSSCode`)**:
   `[[36 m^2, 4]]` directional CSS code with `18 m^2` checks of each Pauli type.
2. **Mod-6 row-class stabilizer dependencies (`subOffsetAncilla`,
   `translateAncillaByOffset_eq_iff_subOffsetAncilla`, `xRowDep02`, `xRowDep04`, `zRowDep13`,
   `zRowDep15`, `rank_hxMatrix_caseStudy_le`, `rank_hzMatrix_caseStudy_le`,
   `four_le_logicalDim_caseStudy_of_rowDeps`)**: explicit `y mod 6` anchor-row indicator sums in
   `ker(H_Xᵀ)` and `ker(H_Zᵀ)`, linear independence over `𝔽₂`, rank upper bounds `#Λ_X - 2` and
   `#Λ_Z - 2`, and the geometric lower bound `k ≥ 4`.

## Source correspondence

* `_analys_dir_codes8.tex`.

## Formalization Notes

None in the `12m × 6m` row-dependency construction.
-/

public section

namespace Papers.arxiv_2602_19057

open Finset Matrix InformationTheory

local instance instFactPrimeTwoCaseStudy : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private instance instNeZeroThreeMul {m : ℕ} [NeZero m] : NeZero (3 * m) :=
  ⟨Nat.mul_ne_zero (by decide) (NeZero.ne m)⟩

private instance instNeZeroSixMul {m : ℕ} [NeZero m] : NeZero (6 * m) :=
  ⟨Nat.mul_ne_zero (by decide) (NeZero.ne m)⟩

private instance instNeZeroTwelveMul {m : ℕ} [NeZero m] : NeZero (12 * m) :=
  ⟨Nat.mul_ne_zero (by decide) (NeZero.ne m)⟩

/-- `6 * m` is even for every `m : ℕ`. -/
theorem even_six_mul (m : ℕ) : Even (6 * m) := ⟨3 * m, by ring⟩

/-- `12 * m` is even for every `m : ℕ`. -/
theorem even_twelve_mul (m : ℕ) : Even (12 * m) := ⟨6 * m, by ring⟩

/-! ### The `12m × 6m` case-study CSS code family -/

/-- The `12m × 6m` row-alternating directional CSS code family for `W = NE^2NE^2N`. -/
def caseStudyCSSCode (m : ℕ) [NeZero m] :
    CSSCode (ZMod 2)
      (AncillaXSite (12 * m) (6 * m) (rowAlternatingLayout (12 * m) (6 * m)))
      (AncillaZSite (12 * m) (6 * m) (rowAlternatingLayout (12 * m) (6 * m)))
      (DataSite (12 * m) (6 * m)) :=
  directionalCSSCodeWordNE2NE2N (12 * m) (6 * m) (even_twelve_mul m) (even_six_mul m)

theorem caseStudyCSSCode_def (m : ℕ) [NeZero m] :
    caseStudyCSSCode m =
      directionalCSSCodeWordNE2NE2N (12 * m) (6 * m) (even_twelve_mul m) (even_six_mul m) := by rfl

@[simp, grind =]
theorem caseStudyCSSCode_hX (m : ℕ) [NeZero m] :
    (caseStudyCSSCode m).hX =
      hxMatrix (12 * m) (6 * m) (even_twelve_mul m) (even_six_mul m) wordNE2NE2N
        (rowAlternatingLayout (12 * m) (6 * m)) := by
  rw [caseStudyCSSCode_def, directionalCSSCodeWordNE2NE2N_hX]

@[simp, grind =]
theorem caseStudyCSSCode_hZ (m : ℕ) [NeZero m] :
    (caseStudyCSSCode m).hZ =
      hzMatrix (12 * m) (6 * m) (even_twelve_mul m) (even_six_mul m) wordNE2NE2N
        (rowAlternatingLayout (12 * m) (6 * m)) := by
  rw [caseStudyCSSCode_def, directionalCSSCodeWordNE2NE2N_hZ]

/-- On `ZMod (12 * m) × ZMod (6 * m)`, there are `n = 36 * m^2` data qubits. -/
theorem card_dataSite_caseStudy (m : ℕ) [NeZero m] :
    Fintype.card (DataSite (12 * m) (6 * m)) = 36 * m ^ 2 := by
  rw [card_dataSite (12 * m) (6 * m) (even_twelve_mul m) (even_six_mul m),
    show 12 * m * (6 * m) = 2 * (36 * m ^ 2) by ring, Nat.mul_div_right _ (by decide)]

/-- On `ZMod (12 * m) × ZMod (6 * m)`, there are `18 * m^2` `X`-type ancillas under row
alternation. -/
theorem card_ancillaXSite_caseStudy (m : ℕ) [NeZero m] :
    Fintype.card (AncillaXSite (12 * m) (6 * m) (rowAlternatingLayout (12 * m) (6 * m))) =
      18 * m ^ 2 := by
  rw [card_ancillaXSite_rowAlternating (12 * m) (6 * m) (even_twelve_mul m) (even_six_mul m),
    show 12 * m * (6 * m) = 4 * (18 * m ^ 2) by ring, Nat.mul_div_right _ (by decide)]

/-- On `ZMod (12 * m) × ZMod (6 * m)`, there are `18 * m^2` `Z`-type ancillas under row
alternation. -/
theorem card_ancillaZSite_caseStudy (m : ℕ) [NeZero m] :
    Fintype.card (AncillaZSite (12 * m) (6 * m) (rowAlternatingLayout (12 * m) (6 * m))) =
      18 * m ^ 2 := by
  rw [card_ancillaZSite_rowAlternating (12 * m) (6 * m) (even_twelve_mul m) (even_six_mul m),
    show 12 * m * (6 * m) = 4 * (18 * m ^ 2) by ring, Nat.mul_div_right _ (by decide)]

/-- Exact logical dimension `k = 4` of `caseStudyCSSCode m` for every `m ≥ 1`. -/
theorem logicalDim_caseStudyCSSCode (m : ℕ) [NeZero m] :
    (caseStudyCSSCode m).logicalDim = 4 := by
  rw [caseStudyCSSCode_def, logicalDim_wordNE2NE2N_rowAlternating]
  simp [dvd_mul_right 6 m]

/-! ### Explicit mod-6 row-class stabilizer dependencies -/

/-- First `X`-check row-class dependency indicator (`y mod 6 ∈ {0, 2}`). -/
def xRowDep02 (m : ℕ) :
    AncillaXSite (12 * m) (6 * m) (rowAlternatingLayout (12 * m) (6 * m)) → ZMod 2 :=
  fun a ↦ if a.1.1.2.val % 6 = 0 ∨ a.1.1.2.val % 6 = 2 then 1 else 0

/-- Second `X`-check row-class dependency indicator (`y mod 6 ∈ {0, 4}`). -/
def xRowDep04 (m : ℕ) :
    AncillaXSite (12 * m) (6 * m) (rowAlternatingLayout (12 * m) (6 * m)) → ZMod 2 :=
  fun a ↦ if a.1.1.2.val % 6 = 0 ∨ a.1.1.2.val % 6 = 4 then 1 else 0

/-- First `Z`-check row-class dependency indicator (`y mod 6 ∈ {1, 3}`). -/
def zRowDep13 (m : ℕ) :
    AncillaZSite (12 * m) (6 * m) (rowAlternatingLayout (12 * m) (6 * m)) → ZMod 2 :=
  fun b ↦ if b.1.1.2.val % 6 = 1 ∨ b.1.1.2.val % 6 = 3 then 1 else 0

/-- Second `Z`-check row-class dependency indicator (`y mod 6 ∈ {1, 5}`). -/
def zRowDep15 (m : ℕ) :
    AncillaZSite (12 * m) (6 * m) (rowAlternatingLayout (12 * m) (6 * m)) → ZMod 2 :=
  fun b ↦ if b.1.1.2.val % 6 = 1 ∨ b.1.1.2.val % 6 = 5 then 1 else 0

theorem xRowDep02_def (m : ℕ) :
    xRowDep02 m = fun a ↦ if a.1.1.2.val % 6 = 0 ∨ a.1.1.2.val % 6 = 2 then 1 else 0 := by rfl
theorem xRowDep04_def (m : ℕ) :
    xRowDep04 m = fun a ↦ if a.1.1.2.val % 6 = 0 ∨ a.1.1.2.val % 6 = 4 then 1 else 0 := by rfl
theorem zRowDep13_def (m : ℕ) :
    zRowDep13 m = fun b ↦ if b.1.1.2.val % 6 = 1 ∨ b.1.1.2.val % 6 = 3 then 1 else 0 := by rfl
theorem zRowDep15_def (m : ℕ) :
    zRowDep15 m = fun b ↦ if b.1.1.2.val % 6 = 1 ∨ b.1.1.2.val % 6 = 5 then 1 else 0 := by rfl

@[simp, grind =] theorem xRowDep02_apply (m : ℕ)
    (a : AncillaXSite (12 * m) (6 * m) (rowAlternatingLayout (12 * m) (6 * m))) :
    xRowDep02 m a = if a.1.1.2.val % 6 = 0 ∨ a.1.1.2.val % 6 = 2 then 1 else 0 := by rfl

@[simp, grind =] theorem xRowDep04_apply (m : ℕ)
    (a : AncillaXSite (12 * m) (6 * m) (rowAlternatingLayout (12 * m) (6 * m))) :
    xRowDep04 m a = if a.1.1.2.val % 6 = 0 ∨ a.1.1.2.val % 6 = 4 then 1 else 0 := by rfl

@[simp, grind =] theorem zRowDep13_apply (m : ℕ)
    (b : AncillaZSite (12 * m) (6 * m) (rowAlternatingLayout (12 * m) (6 * m))) :
    zRowDep13 m b = if b.1.1.2.val % 6 = 1 ∨ b.1.1.2.val % 6 = 3 then 1 else 0 := by rfl

@[simp, grind =] theorem zRowDep15_apply (m : ℕ)
    (b : AncillaZSite (12 * m) (6 * m) (rowAlternatingLayout (12 * m) (6 * m))) :
    zRowDep15 m b = if b.1.1.2.val % 6 = 1 ∨ b.1.1.2.val % 6 = 5 then 1 else 0 := by rfl

private lemma val_castHom_six {m : ℕ} [NeZero m] (y : ZMod (6 * m)) :
    (ZMod.castHom (dvd_mul_right 6 m) (ZMod 6) y).val = y.val % 6 := by
  rw [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.val_natCast]

/-- Inverse ancilla preimage `d - q` of a data site `d` under an odd-sum offset `q` on
`ZMod (12 * m) × ZMod (6 * m)`. -/
def subOffsetAncilla {m : ℕ} [NeZero m] (d : DataSite (12 * m) (6 * m)) (q : ℤ × ℤ)
    (hq : Odd (q.1 + q.2)) : AncillaSite (12 * m) (6 * m) :=
  ⟨(d.1.1 - (q.1 : ZMod (12 * m)), d.1.2 - (q.2 : ZMod (6 * m))), by
    rw [isAncillaSite_def]; dsimp only; rw [Nat.odd_iff]
    have hd := Nat.even_iff.mp d.2
    have hq' := Int.odd_iff.mp hq
    have hx1 := zmod_val_sub_mod_two (even_twelve_mul m) d.1.1 (q.1 : ZMod (12 * m))
    have hx2 := zmod_val_intCast_mod_two (even_twelve_mul m) q.1
    have hy1 := zmod_val_sub_mod_two (even_six_mul m) d.1.2 (q.2 : ZMod (6 * m))
    have hy2 := zmod_val_intCast_mod_two (even_six_mul m) q.2
    omega⟩

@[simp, grind =]
theorem coe_subOffsetAncilla {m : ℕ} [NeZero m] (d : DataSite (12 * m) (6 * m)) (q : ℤ × ℤ)
    (hq : Odd (q.1 + q.2)) :
    (subOffsetAncilla d q hq).1 =
      (d.1.1 - (q.1 : ZMod (12 * m)), d.1.2 - (q.2 : ZMod (6 * m))) := by rfl

/-- `translateAncillaByOffset` hits `d` at offset `q` iff the ancilla equals `subOffsetAncilla`. -/
theorem translateAncillaByOffset_eq_iff_subOffsetAncilla {m : ℕ} [NeZero m]
    (a : AncillaSite (12 * m) (6 * m)) (d : DataSite (12 * m) (6 * m)) (q : ℤ × ℤ)
    (hq : Odd (q.1 + q.2)) :
    d = translateAncillaByOffset (even_twelve_mul m) (even_six_mul m) a q hq ↔
      a = subOffsetAncilla d q hq := by
  simp only [Subtype.ext_iff, coe_translateAncillaByOffset, subOffsetAncilla, Prod.ext_iff]
  exact ⟨fun ⟨hx, hy⟩ ↦ ⟨eq_sub_of_add_eq hx.symm, eq_sub_of_add_eq hy.symm⟩,
    fun ⟨hx, hy⟩ ↦ ⟨(eq_sub_iff_add_eq.mp hx).symm, (eq_sub_iff_add_eq.mp hy).symm⟩⟩

private lemma vecMul_hxMatrix_mod_six_eq_zero (m : ℕ) [NeZero m] (P : ZMod 6 → Prop)
    [DecidablePred P] (hP_even : ∀ r : ZMod 6, P r → Even r.val)
    (hP_sum : ∀ ry : ZMod 6,
      (∑ j ∈ Finset.range 7,
        if P (ry - ((routeOffset wordNE2NE2N j).2 : ZMod 6)) then (1 : ZMod 2) else 0) = 0) :
    (fun a : AncillaXSite (12 * m) (6 * m) (rowAlternatingLayout (12 * m) (6 * m)) ↦
        if P (ZMod.castHom (dvd_mul_right 6 m) (ZMod 6) a.1.1.2) then (1 : ZMod 2) else 0) ᵥ*
      hxMatrix (12 * m) (6 * m) (even_twelve_mul m) (even_six_mul m) wordNE2NE2N
        (rowAlternatingLayout (12 * m) (6 * m)) = 0 := by
  let φ : ZMod (6 * m) →+* ZMod 6 := ZMod.castHom (dvd_mul_right 6 m) (ZMod 6)
  ext d
  rw [Pi.zero_apply, Matrix.vecMul_apply]
  simp only [dotProduct, Matrix.col_apply, hxMatrix_apply, routeCheckRow_def, Finset.sum_apply,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  have hinner : ∀ j : Fin wordNE2NE2N.length,
      (∑ a : AncillaXSite (12 * m) (6 * m) (rowAlternatingLayout (12 * m) (6 * m)),
          (if P (φ a.1.1.2) then (1 : ZMod 2) else 0) *
            Pi.single (M := fun _ ↦ ZMod 2)
              (translateAncillaByOffset (even_twelve_mul m) (even_six_mul m) a.1
                (routeOffset wordNE2NE2N j) (odd_routeOffset_sum wordNE2NE2N j.isLt)) 1 d) =
        if P (φ d.1.2 - ((routeOffset wordNE2NE2N j).2 : ZMod 6)) then 1 else 0 := by
    intro j
    let p := subOffsetAncilla d (routeOffset wordNE2NE2N j)
      (odd_routeOffset_sum wordNE2NE2N j.isLt)
    have hφp : φ p.1.2 = φ d.1.2 - ((routeOffset wordNE2NE2N j).2 : ZMod 6) := by
      simp [p, subOffsetAncilla, map_sub]
    by_cases hev : Even p.1.2.val
    · let a₀ : AncillaXSite (12 * m) (6 * m) (rowAlternatingLayout (12 * m) (6 * m)) :=
        ⟨p, (rowAlternatingLayout_eq_X_iff _ _ p).mpr hev⟩
      rw [Finset.sum_eq_single a₀]
      · have heqd : d = translateAncillaByOffset (even_twelve_mul m) (even_six_mul m) a₀.1
            (routeOffset wordNE2NE2N j) (odd_routeOffset_sum wordNE2NE2N j.isLt) :=
          (translateAncillaByOffset_eq_iff_subOffsetAncilla _ _ _ _).mpr rfl
        rw [Pi.single_apply, ite_eq_left_iff.mpr (fun h ↦ absurd heqd h), mul_one]
        simp only [a₀, hφp]
      · intro a _ ha
        have hne : d ≠ translateAncillaByOffset (even_twelve_mul m) (even_six_mul m) a.1
            (routeOffset wordNE2NE2N j) (odd_routeOffset_sum wordNE2NE2N j.isLt) := fun h ↦
          ha (Subtype.ext ((translateAncillaByOffset_eq_iff_subOffsetAncilla _ _ _ _).mp h))
        rw [Pi.single_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hne), mul_zero]
      · exact fun h ↦ absurd (Finset.mem_univ a₀) h
    · have hnotP : ¬ P (φ p.1.2) := fun hp ↦ by
        have hr := Nat.even_iff.mp (hP_even _ hp)
        rw [val_castHom_six] at hr
        exact hev (Nat.even_iff.mpr (by omega))
      rw [← hφp, ite_eq_right_iff.mpr (fun hp ↦ absurd hp hnotP)]
      refine Finset.sum_eq_zero fun a _ ↦ ?_
      have hne : d ≠ translateAncillaByOffset (even_twelve_mul m) (even_six_mul m) a.1
          (routeOffset wordNE2NE2N j) (odd_routeOffset_sum wordNE2NE2N j.isLt) := fun h ↦ by
        have hap : a.1 = p := (translateAncillaByOffset_eq_iff_subOffsetAncilla _ _ _ _).mp h
        have ha2 := (rowAlternatingLayout_eq_X_iff _ _ a.1).mp a.2
        rw [hap] at ha2
        exact hev ha2
      rw [Pi.single_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hne), mul_zero]
  rw [Finset.sum_congr rfl fun j _ ↦ hinner j]
  have hlen : wordNE2NE2N.length = 7 := rfl
  rw [Fin.sum_univ_eq_sum_range
    (fun k ↦ if P (φ d.1.2 - ((routeOffset wordNE2NE2N k).2 : ZMod 6)) then (1 : ZMod 2) else 0),
    hlen]
  exact hP_sum (φ d.1.2)

private lemma vecMul_hzMatrix_mod_six_eq_zero (m : ℕ) [NeZero m] (P : ZMod 6 → Prop)
    [DecidablePred P] (hP_odd : ∀ r : ZMod 6, P r → Odd r.val)
    (hP_sum : ∀ ry : ZMod 6,
      (∑ j ∈ Finset.range 7,
        if P (ry - ((routeOffset wordNE2NE2N j).2 : ZMod 6)) then (1 : ZMod 2) else 0) = 0) :
    (fun b : AncillaZSite (12 * m) (6 * m) (rowAlternatingLayout (12 * m) (6 * m)) ↦
        if P (ZMod.castHom (dvd_mul_right 6 m) (ZMod 6) b.1.1.2) then (1 : ZMod 2) else 0) ᵥ*
      hzMatrix (12 * m) (6 * m) (even_twelve_mul m) (even_six_mul m) wordNE2NE2N
        (rowAlternatingLayout (12 * m) (6 * m)) = 0 := by
  let φ : ZMod (6 * m) →+* ZMod 6 := ZMod.castHom (dvd_mul_right 6 m) (ZMod 6)
  ext d
  rw [Pi.zero_apply, Matrix.vecMul_apply]
  simp only [dotProduct, Matrix.col_apply, hzMatrix_apply, routeCheckRow_def, Finset.sum_apply,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  have hinner : ∀ j : Fin wordNE2NE2N.length,
      (∑ b : AncillaZSite (12 * m) (6 * m) (rowAlternatingLayout (12 * m) (6 * m)),
          (if P (φ b.1.1.2) then (1 : ZMod 2) else 0) *
            Pi.single (M := fun _ ↦ ZMod 2)
              (translateAncillaByOffset (even_twelve_mul m) (even_six_mul m) b.1
                (routeOffset wordNE2NE2N j) (odd_routeOffset_sum wordNE2NE2N j.isLt)) 1 d) =
        if P (φ d.1.2 - ((routeOffset wordNE2NE2N j).2 : ZMod 6)) then 1 else 0 := by
    intro j
    let p := subOffsetAncilla d (routeOffset wordNE2NE2N j)
      (odd_routeOffset_sum wordNE2NE2N j.isLt)
    have hφp : φ p.1.2 = φ d.1.2 - ((routeOffset wordNE2NE2N j).2 : ZMod 6) := by
      simp [p, subOffsetAncilla, map_sub]
    by_cases hodd : Odd p.1.2.val
    · let b₀ : AncillaZSite (12 * m) (6 * m) (rowAlternatingLayout (12 * m) (6 * m)) :=
        ⟨p, (rowAlternatingLayout_eq_Z_iff _ _ p).mpr hodd⟩
      rw [Finset.sum_eq_single b₀]
      · have heqd : d = translateAncillaByOffset (even_twelve_mul m) (even_six_mul m) b₀.1
            (routeOffset wordNE2NE2N j) (odd_routeOffset_sum wordNE2NE2N j.isLt) :=
          (translateAncillaByOffset_eq_iff_subOffsetAncilla _ _ _ _).mpr rfl
        rw [Pi.single_apply, ite_eq_left_iff.mpr (fun h ↦ absurd heqd h), mul_one]
        simp only [b₀, hφp]
      · intro b _ hb
        have hne : d ≠ translateAncillaByOffset (even_twelve_mul m) (even_six_mul m) b.1
            (routeOffset wordNE2NE2N j) (odd_routeOffset_sum wordNE2NE2N j.isLt) := fun h ↦
          hb (Subtype.ext ((translateAncillaByOffset_eq_iff_subOffsetAncilla _ _ _ _).mp h))
        rw [Pi.single_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hne), mul_zero]
      · exact fun h ↦ absurd (Finset.mem_univ b₀) h
    · have hnotP : ¬ P (φ p.1.2) := fun hp ↦ by
        have hr := Nat.odd_iff.mp (hP_odd _ hp)
        rw [val_castHom_six] at hr
        exact hodd (Nat.odd_iff.mpr (by omega))
      rw [← hφp, ite_eq_right_iff.mpr (fun hp ↦ absurd hp hnotP)]
      refine Finset.sum_eq_zero fun b _ ↦ ?_
      have hne : d ≠ translateAncillaByOffset (even_twelve_mul m) (even_six_mul m) b.1
          (routeOffset wordNE2NE2N j) (odd_routeOffset_sum wordNE2NE2N j.isLt) := fun h ↦ by
        have hbp : b.1 = p := (translateAncillaByOffset_eq_iff_subOffsetAncilla _ _ _ _).mp h
        have hb2 := (rowAlternatingLayout_eq_Z_iff _ _ b.1).mp b.2
        rw [hbp] at hb2
        exact hodd hb2
      rw [Pi.single_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hne), mul_zero]
  rw [Finset.sum_congr rfl fun j _ ↦ hinner j]
  have hlen : wordNE2NE2N.length = 7 := rfl
  rw [Fin.sum_univ_eq_sum_range
    (fun k ↦ if P (φ d.1.2 - ((routeOffset wordNE2NE2N k).2 : ZMod 6)) then (1 : ZMod 2) else 0),
    hlen]
  exact hP_sum (φ d.1.2)

private lemma mod_six_iff_castHom {m : ℕ} [NeZero m] (y : ZMod (6 * m)) (k : ℕ) (hk : k < 6) :
    y.val % 6 = k ↔ ZMod.castHom (dvd_mul_right 6 m) (ZMod 6) y = (k : ZMod 6) := by
  rw [← ZMod.val_injective 6 |>.eq_iff, val_castHom_six, ZMod.val_natCast_of_lt hk]

/-- `xRowDep02 m` lies in `ker(H_Xᵀ)` on `12m × 6m`. -/
theorem mulVec_transpose_hxMatrix_xRowDep02 (m : ℕ) [NeZero m] :
    (caseStudyCSSCode m).hXᵀ *ᵥ xRowDep02 m = 0 := by
  rw [caseStudyCSSCode_hX, Matrix.mulVec_transpose]
  have heq : xRowDep02 m = fun a ↦
      if (fun r : ZMod 6 ↦ r = 0 ∨ r = 2)
          (ZMod.castHom (dvd_mul_right 6 m) (ZMod 6) a.1.1.2) then 1 else 0 := by
    ext a
    simp only [xRowDep02_apply, mod_six_iff_castHom _ 0 (by decide),
      mod_six_iff_castHom _ 2 (by decide), Nat.cast_zero, Nat.cast_ofNat]
  rw [heq]
  exact vecMul_hxMatrix_mod_six_eq_zero m (fun r ↦ r = 0 ∨ r = 2)
    (by rintro r (rfl | rfl) <;> decide)
    (fun ry ↦ by fin_cases ry <;> decide)

/-- `xRowDep04 m` lies in `ker(H_Xᵀ)` on `12m × 6m`. -/
theorem mulVec_transpose_hxMatrix_xRowDep04 (m : ℕ) [NeZero m] :
    (caseStudyCSSCode m).hXᵀ *ᵥ xRowDep04 m = 0 := by
  rw [caseStudyCSSCode_hX, Matrix.mulVec_transpose]
  have heq : xRowDep04 m = fun a ↦
      if (fun r : ZMod 6 ↦ r = 0 ∨ r = 4)
          (ZMod.castHom (dvd_mul_right 6 m) (ZMod 6) a.1.1.2) then 1 else 0 := by
    ext a
    simp only [xRowDep04_apply, mod_six_iff_castHom _ 0 (by decide),
      mod_six_iff_castHom _ 4 (by decide), Nat.cast_zero, Nat.cast_ofNat]
  rw [heq]
  exact vecMul_hxMatrix_mod_six_eq_zero m (fun r ↦ r = 0 ∨ r = 4)
    (by rintro r (rfl | rfl) <;> decide)
    (fun ry ↦ by fin_cases ry <;> decide)

/-- `zRowDep13 m` lies in `ker(H_Zᵀ)` on `12m × 6m`. -/
theorem mulVec_transpose_hzMatrix_zRowDep13 (m : ℕ) [NeZero m] :
    (caseStudyCSSCode m).hZᵀ *ᵥ zRowDep13 m = 0 := by
  rw [caseStudyCSSCode_hZ, Matrix.mulVec_transpose]
  have heq : zRowDep13 m = fun b ↦
      if (fun r : ZMod 6 ↦ r = 1 ∨ r = 3)
          (ZMod.castHom (dvd_mul_right 6 m) (ZMod 6) b.1.1.2) then 1 else 0 := by
    ext b
    simp only [zRowDep13_apply, mod_six_iff_castHom _ 1 (by decide),
      mod_six_iff_castHom _ 3 (by decide), Nat.cast_one, Nat.cast_ofNat]
  rw [heq]
  exact vecMul_hzMatrix_mod_six_eq_zero m (fun r ↦ r = 1 ∨ r = 3)
    (by rintro r (rfl | rfl) <;> decide)
    (fun ry ↦ by fin_cases ry <;> decide)

/-- `zRowDep15 m` lies in `ker(H_Zᵀ)` on `12m × 6m`. -/
theorem mulVec_transpose_hzMatrix_zRowDep15 (m : ℕ) [NeZero m] :
    (caseStudyCSSCode m).hZᵀ *ᵥ zRowDep15 m = 0 := by
  rw [caseStudyCSSCode_hZ, Matrix.mulVec_transpose]
  have heq : zRowDep15 m = fun b ↦
      if (fun r : ZMod 6 ↦ r = 1 ∨ r = 5)
          (ZMod.castHom (dvd_mul_right 6 m) (ZMod 6) b.1.1.2) then 1 else 0 := by
    ext b
    simp only [zRowDep15_apply, mod_six_iff_castHom _ 1 (by decide),
      mod_six_iff_castHom _ 5 (by decide), Nat.cast_one, Nat.cast_ofNat]
  rw [heq]
  exact vecMul_hzMatrix_mod_six_eq_zero m (fun r ↦ r = 1 ∨ r = 5)
    (by rintro r (rfl | rfl) <;> decide)
    (fun ry ↦ by fin_cases ry <;> decide)

/-- Linear independence over `𝔽₂` of the two `X`-check row-class dependencies. -/
theorem linearIndependent_xRowDeps (m : ℕ) [NeZero m] :
    LinearIndependent (ZMod 2) ![xRowDep02 m, xRowDep04 m] := by
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  let a2 : AncillaXSite (12 * m) (6 * m) (rowAlternatingLayout (12 * m) (6 * m)) :=
    ⟨⟨((1 : ℕ), (2 : ℕ)), by
      rw [isAncillaSite_def]; dsimp only
      rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)]; decide⟩, by
      rw [rowAlternatingLayout_eq_X_iff]; dsimp only
      rw [ZMod.val_natCast_of_lt (by omega)]; decide⟩
  let a4 : AncillaXSite (12 * m) (6 * m) (rowAlternatingLayout (12 * m) (6 * m)) :=
    ⟨⟨((1 : ℕ), (4 : ℕ)), by
      rw [isAncillaSite_def]; dsimp only
      rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)]; decide⟩, by
      rw [rowAlternatingLayout_eq_X_iff]; dsimp only
      rw [ZMod.val_natCast_of_lt (by omega)]; decide⟩
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have h2 := congrFun hc a2
  have h4 := congrFun hc a4
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, xRowDep02_apply, xRowDep04_apply,
    a2, a4, ZMod.val_natCast_of_lt (show 2 < 6 * m by omega),
    ZMod.val_natCast_of_lt (show 4 < 6 * m by omega)] at h2 h4
  fin_cases i
  · simpa using h2
  · simpa using h4

/-- Linear independence over `𝔽₂` of the two `Z`-check row-class dependencies. -/
theorem linearIndependent_zRowDeps (m : ℕ) [NeZero m] :
    LinearIndependent (ZMod 2) ![zRowDep13 m, zRowDep15 m] := by
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  let b3 : AncillaZSite (12 * m) (6 * m) (rowAlternatingLayout (12 * m) (6 * m)) :=
    ⟨⟨((0 : ℕ), (3 : ℕ)), by
      rw [isAncillaSite_def]; dsimp only
      rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)]; decide⟩, by
      rw [rowAlternatingLayout_eq_Z_iff]; dsimp only
      rw [ZMod.val_natCast_of_lt (by omega)]; decide⟩
  let b5 : AncillaZSite (12 * m) (6 * m) (rowAlternatingLayout (12 * m) (6 * m)) :=
    ⟨⟨((0 : ℕ), (5 : ℕ)), by
      rw [isAncillaSite_def]; dsimp only
      rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)]; decide⟩, by
      rw [rowAlternatingLayout_eq_Z_iff]; dsimp only
      rw [ZMod.val_natCast_of_lt (by omega)]; decide⟩
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have h3 := congrFun hc b3
  have h5 := congrFun hc b5
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, zRowDep13_apply, zRowDep15_apply,
    b3, b5, ZMod.val_natCast_of_lt (show 3 < 6 * m by omega),
    ZMod.val_natCast_of_lt (show 5 < 6 * m by omega)] at h3 h5
  fin_cases i
  · simpa using h3
  · simpa using h5

/-- Row-class dependencies certify `rank(H_X) ≤ #Λ_X - 2` on `12m × 6m`. -/
theorem rank_hxMatrix_caseStudy_le (m : ℕ) [NeZero m] :
    (caseStudyCSSCode m).hX.rank ≤
      Fintype.card (AncillaXSite (12 * m) (6 * m) (rowAlternatingLayout (12 * m) (6 * m))) - 2 := by
  let K := LinearMap.ker (caseStudyCSSCode m).hXᵀ.mulVecLin
  let v : Fin 2 → K :=
    ![⟨xRowDep02 m, LinearMap.mem_ker.mpr (mulVec_transpose_hxMatrix_xRowDep02 m)⟩,
      ⟨xRowDep04 m, LinearMap.mem_ker.mpr (mulVec_transpose_hxMatrix_xRowDep04 m)⟩]
  have hli : LinearIndependent (ZMod 2) v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hval : ∑ i : Fin 2, c i • (![xRowDep02 m, xRowDep04 m] i) = 0 := by
      simpa [v, Fin.sum_univ_two] using congrArg Subtype.val hc
    exact Fintype.linearIndependent_iff.mp (linearIndependent_xRowDeps m) c hval
  have h2 : 2 ≤ Module.finrank (ZMod 2) K := by simpa using hli.fintype_card_le_finrank
  have hcb := Matrix.finrank_checkedBy (caseStudyCSSCode m).hXᵀ
  rw [Matrix.checkedBy_def, Matrix.rank_transpose] at hcb
  have hle : (caseStudyCSSCode m).hX.rank ≤
      Fintype.card (AncillaXSite (12 * m) (6 * m) (rowAlternatingLayout (12 * m) (6 * m))) := by
    rw [← Matrix.rank_transpose]; exact Matrix.rank_le_card_width _
  change Module.finrank (ZMod 2) K = _ - _ at hcb
  omega

/-- Row-class dependencies certify `rank(H_Z) ≤ #Λ_Z - 2` on `12m × 6m`. -/
theorem rank_hzMatrix_caseStudy_le (m : ℕ) [NeZero m] :
    (caseStudyCSSCode m).hZ.rank ≤
      Fintype.card (AncillaZSite (12 * m) (6 * m) (rowAlternatingLayout (12 * m) (6 * m))) - 2 := by
  let K := LinearMap.ker (caseStudyCSSCode m).hZᵀ.mulVecLin
  let v : Fin 2 → K :=
    ![⟨zRowDep13 m, LinearMap.mem_ker.mpr (mulVec_transpose_hzMatrix_zRowDep13 m)⟩,
      ⟨zRowDep15 m, LinearMap.mem_ker.mpr (mulVec_transpose_hzMatrix_zRowDep15 m)⟩]
  have hli : LinearIndependent (ZMod 2) v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hval : ∑ i : Fin 2, c i • (![zRowDep13 m, zRowDep15 m] i) = 0 := by
      simpa [v, Fin.sum_univ_two] using congrArg Subtype.val hc
    exact Fintype.linearIndependent_iff.mp (linearIndependent_zRowDeps m) c hval
  have h2 : 2 ≤ Module.finrank (ZMod 2) K := by simpa using hli.fintype_card_le_finrank
  have hcb := Matrix.finrank_checkedBy (caseStudyCSSCode m).hZᵀ
  rw [Matrix.checkedBy_def, Matrix.rank_transpose] at hcb
  have hle : (caseStudyCSSCode m).hZ.rank ≤
      Fintype.card (AncillaZSite (12 * m) (6 * m) (rowAlternatingLayout (12 * m) (6 * m))) := by
    rw [← Matrix.rank_transpose]; exact Matrix.rank_le_card_width _
  change Module.finrank (ZMod 2) K = _ - _ at hcb
  omega

/-- Direct row-dependency proof that `4 ≤ (caseStudyCSSCode m).logicalDim` for all `m ≥ 1`. -/
theorem four_le_logicalDim_caseStudy_of_rowDeps (m : ℕ) [NeZero m] :
    4 ≤ (caseStudyCSSCode m).logicalDim := by
  have hge := CSSCode.logicalDim_ge_of_rank_le (caseStudyCSSCode m)
    (rank_hxMatrix_caseStudy_le m) (rank_hzMatrix_caseStudy_le m)
  rw [card_dataSite_caseStudy, card_ancillaXSite_caseStudy, card_ancillaZSite_caseStudy] at hge
  have hm : 1 ≤ m ^ 2 := by
    have : 1 ≤ m := Nat.pos_of_ne_zero (NeZero.ne m)
    nlinarith
  omega


end Papers.arxiv_2602_19057
