module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gleb Koshevoy, Vadim Schechtman, Alexander
   Varchenko, "Quaternities, correspondences, and tetrahedron equations (Summa tetralogiae)",
   arXiv:2601.18039, https://arxiv.org/abs/2601.18039. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.AlgebraicGeometry.Variety.BorelOrbit
public import Papers.arxiv_2601_18039.Combinatorics
public import Papers.arxiv_2601_18039.FlaconOperation
public import Papers.arxiv_2601_18039.RationalCorrespondences

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Birational Sonnet Coincidence for the Flacon Case (§10)

This module proves the correspondence-level and birational results for the $12$-coordinate paths
`flaconCPlusOpen` and `flaconCMinusOpen` from Section 10 of the paper under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Open parametrizations**: `mem_flaconCPlusOpen_iff` and `mem_flaconCMinusOpen_iff` characterize
   both composite paths via `flaconUpperDom` and `flaconLowerDom`, together with explicit fiber
   reparametrizations `flaconUpperToLower` and `flaconLowerToUpper`.
2. **Zariski irreducibility, birational coincidence & goodness**: Zariski irreducibility of
   `flaconCPlusOpen` and `flaconCMinusOpen` in $\mathbb{A}^{24}_K$, `flacon_sonnet12_birationalEq`,
   and `isGoodAffineCorr_flaconCPlusOpen` / `isGoodAffineCorr_flaconCMinusOpen` (plus
   `isGoodAffineCorr_flaconL5L2` and `isGoodAffineCorr_flaconL1L4`).

## Main declarations

* `Papers.arxiv_2601_18039.flaconUpperDom`, `flaconLowerDom`,
  `mem_flaconCPlusOpen_iff`, `mem_flaconCMinusOpen_iff`.
* `Papers.arxiv_2601_18039.flaconUpperToLower`, `flaconLowerToUpper`,
  `flaconLower_upperToLower`, `flaconUpper_lowerToUpper`.
* `Papers.arxiv_2601_18039.isIrreducible_affineZariski_flaconCPlusOpen`,
  `isIrreducible_affineZariski_flaconCMinusOpen`, `flacon_sonnet12_birationalEq`.
* `Papers.arxiv_2601_18039.isGoodAffineCorr_flaconL5L2`, `isGoodAffineCorr_flaconL1L4`,
  `isGoodAffineCorr_flaconCPlusOpen`, `isGoodAffineCorr_flaconCMinusOpen`.

## Source correspondence

* Section 10 (`bz-wronskians6.tex:2976-3058`).

## Formalization Notes

* None in the structural correspondence statements (`L3040`/`L3050` prefactor swap is handled in
  `FlaconOperation.lean`; `(uppersep1)` at `L3022` uses `fp = d1 * f1`, `ep = fb1`,
  `db = e1 / fb1`).
-/

@[expose] public section

namespace Papers.arxiv_2601_18039

open AlgebraicGeometry Matrix

section FlaconSonnet

private def of12 {α : Type*}
    (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 : α) : Fin 12 → α :=
  fun i ↦ match i.val with
    | 0 => x0 | 1 => x1 | 2 => x2 | 3 => x3 | 4 => x4 | 5 => x5
    | 6 => x6 | 7 => x7 | 8 => x8 | 9 => x9 | 10 => x10 | _ => x11

@[simp] private theorem of12_0 {α : Type*} (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 : α) :
    of12 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 0 = x0 := rfl
@[simp] private theorem of12_1 {α : Type*} (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 : α) :
    of12 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 1 = x1 := rfl
@[simp] private theorem of12_2 {α : Type*} (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 : α) :
    of12 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 2 = x2 := rfl
@[simp] private theorem of12_3 {α : Type*} (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 : α) :
    of12 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 3 = x3 := rfl
@[simp] private theorem of12_4 {α : Type*} (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 : α) :
    of12 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 4 = x4 := rfl
@[simp] private theorem of12_5 {α : Type*} (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 : α) :
    of12 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 5 = x5 := rfl
@[simp] private theorem of12_6 {α : Type*} (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 : α) :
    of12 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 6 = x6 := rfl
@[simp] private theorem of12_7 {α : Type*} (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 : α) :
    of12 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 7 = x7 := rfl
@[simp] private theorem of12_8 {α : Type*} (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 : α) :
    of12 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 8 = x8 := rfl
@[simp] private theorem of12_9 {α : Type*} (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 : α) :
    of12 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 9 = x9 := rfl
@[simp] private theorem of12_10 {α : Type*} (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 : α) :
    of12 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 10 = x10 := rfl
@[simp] private theorem of12_11 {α : Type*} (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 : α) :
    of12 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 11 = x11 := rfl

private lemma flaconStep0_eq {K : Type*} [Field K] (p : Fin 12 → K) (param : K) :
    flaconStep 0 p param =
      let d := p 8 * (p 0)⁻¹ * p 1 + p 6 * p 2
      of12 (p 1 / param) (p 0 * p 2) param (p 3) (p 4) (p 5)
        (p 8 * p 7 * p 1 / (param * d)) (param / p 1 * d) (p 6 * p 7 * p 1 / (param * d))
        (p 9) (p 10) (p 11) := by
  ext i; fin_cases i <;> rfl

private lemma flaconStep1_eq {K : Type*} [Field K] (p : Fin 12 → K) (param : K) :
    flaconStep 1 p param =
      let d := p 9 * (p 1)⁻¹ * p 2 + p 7 * p 3
      of12 (p 0) (p 2 / param) (p 1 * p 3) param (p 4) (p 5)
        (p 6) (p 9 * p 8 * p 2 / (param * d)) (param / p 2 * d) (p 7 * p 8 * p 2 / (param * d))
        (p 10) (p 11) := by
  ext i; fin_cases i <;> rfl

private lemma flaconStep2_eq {K : Type*} [Field K] (p : Fin 12 → K) (param : K) :
    flaconStep 2 p param =
      let d := p 10 * (p 2)⁻¹ * p 3 + p 8 * p 4
      of12 (p 0) (p 1) (p 3 / param) (p 2 * p 4) param (p 5)
        (p 6) (p 7) (p 10 * p 9 * p 3 / (param * d)) (param / p 3 * d)
        (p 8 * p 9 * p 3 / (param * d)) (p 11) := by
  ext i; fin_cases i <;> rfl

private lemma flaconStep3_eq {K : Type*} [Field K] (p : Fin 12 → K) (param : K) :
    flaconStep 3 p param =
      let d := p 11 * (p 3)⁻¹ * p 4 + p 9 * p 5
      of12 (p 0) (p 1) (p 2) (p 4 / param) (p 3 * p 5) param
        (p 6) (p 7) (p 8) (p 11 * p 10 * p 4 / (param * d)) (param / p 4 * d)
        (p 9 * p 10 * p 4 / (param * d)) := by
  ext i; fin_cases i <;> rfl

private lemma flaconSwap14_eq {K : Type*} (p : Fin 12 → K) :
    flaconSwap 4 (flaconSwap 1 p) =
      of12 (p 0) (p 2) (p 1) (p 3) (p 5) (p 4)
        (p 6) (p 8) (p 7) (p 9) (p 11) (p 10) := by
  ext i; fin_cases i <;> rfl

private lemma flaconSwap03_eq {K : Type*} (p : Fin 12 → K) :
    flaconSwap 0 (flaconSwap 3 p) =
      of12 (p 1) (p 0) (p 2) (p 4) (p 3) (p 5)
        (p 7) (p 6) (p 8) (p 10) (p 9) (p 11) := by
  ext i; fin_cases i <;> rfl

private lemma flaconSwap2_eq {K : Type*} (p : Fin 12 → K) :
    flaconSwap 2 p =
      of12 (p 0) (p 1) (p 3) (p 2) (p 4) (p 5)
        (p 6) (p 7) (p 9) (p 8) (p 10) (p 11) := by
  ext i; fin_cases i <;> rfl

private lemma flaconSwap_ne_zero {K : Type*} [Zero K] (k : Fin 5) {p : Fin 12 → K}
    (hp : ∀ i, p i ≠ 0) : ∀ i, flaconSwap k p i ≠ 0 := by
  intro i
  rw [flaconSwap_def]
  simp only [swap6_def]
  split_ifs <;> exact hp _

/-- Open domain of `(p, u) ∈ (Fin 12 → K) × (Fin 4 → K)` for `flaconCPlusOpen K` (`§10`). -/
def flaconUpperDom (K : Type*) [Field K] : Set ((Fin 12 → K) × (Fin 4 → K)) :=
  {q | (∀ i, q.1 i ≠ 0) ∧ (∀ j, q.2 j ≠ 0) ∧
    flaconU1 q.1 ≠ 0 ∧ flaconD1 q.1 ≠ 0 ∧ flaconD2 q.1 ≠ 0 ∧ flaconD3 q.1 ≠ 0}

/-- Open domain of `(p, v) ∈ (Fin 12 → K) × (Fin 4 → K)` for `flaconCMinusOpen K` (`§10`). -/
def flaconLowerDom (K : Type*) [Field K] : Set ((Fin 12 → K) × (Fin 4 → K)) :=
  {q | (∀ i, q.1 i ≠ 0) ∧ (∀ j, q.2 j ≠ 0) ∧
    flaconL2 q.1 ≠ 0 ∧ flaconD1 q.1 ≠ 0 ∧ flaconD2 q.1 ≠ 0 ∧ flaconD3 q.1 ≠ 0}

private lemma flaconUpper_steps {K : Type*} [Field K] {p : Fin 12 → K} {u : Fin 4 → K}
    (hu : (p, u) ∈ flaconUpperDom K) :
    let s1 := flaconStep 0 p (u 0)
    let s2 := flaconStep 2 s1 (u 1)
    let s3 := flaconSwap 4 (flaconSwap 1 s2)
    let s4 := flaconStep 2 s3 (u 2)
    let s5 := flaconStep 0 s4 (u 3)
    (p, s1) ∈ flaconR12Open K 0 ∧ (s1, s2) ∈ flaconR12Open K 2 ∧
      (s2, s3) ∈ flaconL5L2 K ∧ (s3, s4) ∈ flaconR12Open K 2 ∧
      (s4, s5) ∈ flaconR12Open K 0 ∧ (s5, flaconSwap 2 s5) ∈ flaconL12 K 2 := by
  rcases hu with ⟨hp, hu_nz, hU1, hD1, hD2, hD3⟩
  have hp0 := hp 0; have hp1 := hp 1; have hp2 := hp 2; have hp3 := hp 3
  have hp4 := hp 4; have hp5 := hp 5; have hp6 := hp 6; have hp7 := hp 7
  have hp8 := hp 8; have hp9 := hp 9; have hp10 := hp 10; have hp11 := hp 11
  have hu0 := hu_nz 0; have hu1 := hu_nz 1; have hu2 := hu_nz 2; have hu3 := hu_nz 3
  dsimp only
  set s1 := flaconStep 0 p (u 0)
  set s2 := flaconStep 2 s1 (u 1)
  set s3 := flaconSwap 4 (flaconSwap 1 s2)
  set s4 := flaconStep 2 s3 (u 2)
  set s5 := flaconStep 0 s4 (u 3)
  have hd0 : p 8 * (p 0)⁻¹ * p 1 + p 6 * p 2 = flaconU1 p / p 0 := by
    rw [flaconU1_def]; field_simp; ring
  have hs1_det : p ⟨8, by omega⟩ * (p ⟨0, by omega⟩)⁻¹ * p ⟨1, by omega⟩ +
      p ⟨6, by omega⟩ * p ⟨2, by omega⟩ ≠ 0 := by
    change p 8 * (p 0)⁻¹ * p 1 + p 6 * p 2 ≠ 0
    rw [hd0]; exact div_ne_zero hU1 hp0
  have hs1 : (p, s1) ∈ flaconR12Open K 0 :=
    (mem_flaconR12Open_iff 0).mpr ⟨hp, hu0, hs1_det, rfl⟩
  have hs1_of12 : s1 =
      of12 (p 1 / u 0) (p 0 * p 2) (u 0) (p 3) (p 4) (p 5)
        (p 0 * p 1 * p 7 * p 8 / (u 0 * flaconU1 p))
        (u 0 * flaconU1 p / (p 0 * p 1))
        (p 0 * p 1 * p 6 * p 7 / (u 0 * flaconU1 p))
        (p 9) (p 10) (p 11) := by
    dsimp only [s1]; rw [flaconStep0_eq]
    ext i
    fin_cases i <;>
      simp only [of12_0, of12_1, of12_2, of12_3, of12_4, of12_5, of12_6, of12_7, of12_8,
        of12_9, of12_10, of12_11, Fin.isValue, Fin.reduceFinMk] <;>
      (rw [hd0]; field_simp)
  have hs1_nz : ∀ i, s1 i ≠ 0 := by
    intro i; rw [hs1_of12]
    fin_cases i <;> simp only [of12, div_eq_mul_inv] <;>
      repeat' first | apply mul_ne_zero | apply inv_ne_zero | assumption
  have hs2_det_eq : s1 10 * (s1 2)⁻¹ * s1 3 + s1 8 * s1 4 =
      flaconD3 p / (u 0 * flaconU1 p) := by
    rw [hs1_of12]
    simp only [of12_2, of12_3, of12_4, of12_8, of12_10]
    field_simp; rw [flaconU1_def, flaconD3_def]; ring
  have hs2_det : s1 ⟨10, by omega⟩ * (s1 ⟨2, by omega⟩)⁻¹ * s1 ⟨3, by omega⟩ +
      s1 ⟨8, by omega⟩ * s1 ⟨4, by omega⟩ ≠ 0 := by
    change s1 10 * (s1 2)⁻¹ * s1 3 + s1 8 * s1 4 ≠ 0
    rw [hs2_det_eq]; exact div_ne_zero hD3 (mul_ne_zero hu0 hU1)
  have hs2 : (s1, s2) ∈ flaconR12Open K 2 :=
    (mem_flaconR12Open_iff 2).mpr ⟨hs1_nz, hu1, hs2_det, rfl⟩
  have hs2_of12 : s2 =
      of12 (p 1 / u 0) (p 0 * p 2) (p 3 / u 1) (u 0 * p 4) (u 1) (p 5)
        (p 0 * p 1 * p 7 * p 8 / (u 0 * flaconU1 p))
        (u 0 * flaconU1 p / (p 0 * p 1))
        (u 0 * flaconU1 p * p 3 * p 9 * p 10 / (u 1 * flaconD3 p))
        (u 1 * flaconD3 p / (u 0 * p 3 * flaconU1 p))
        (p 0 * p 1 * p 3 * p 6 * p 7 * p 9 / (u 1 * flaconD3 p))
        (p 11) := by
    dsimp only [s2]; rw [hs1_of12, flaconStep2_eq]
    simp only [of12_0, of12_1, of12_2, of12_3, of12_4, of12_5, of12_6, of12_7, of12_8,
      of12_9, of12_10, of12_11]
    have hd : p 10 * (u 0)⁻¹ * p 3 + p 0 * p 1 * p 6 * p 7 / (u 0 * flaconU1 p) * p 4 =
        flaconD3 p / (u 0 * flaconU1 p) := by
      field_simp; rw [flaconU1_def, flaconD3_def]; ring
    ext i
    fin_cases i <;>
      simp only [of12_0, of12_1, of12_2, of12_3, of12_4, of12_5, of12_6, of12_7, of12_8,
        of12_9, of12_10, of12_11, Fin.isValue, Fin.reduceFinMk] <;>
      (rw [hd]; field_simp)
  have hs2_nz : ∀ i, s2 i ≠ 0 := by
    intro i; rw [hs2_of12]
    fin_cases i <;> simp only [of12, div_eq_mul_inv] <;>
      repeat' first | apply mul_ne_zero | apply inv_ne_zero | assumption
  have hs3 : (s2, s3) ∈ flaconL5L2 K := ⟨flaconSwap 1 s2, rfl, rfl⟩
  have hs3_nz : ∀ i, s3 i ≠ 0 := flaconSwap_ne_zero 4 (flaconSwap_ne_zero 1 hs2_nz)
  have hs3_of12 : s3 =
      of12 (p 1 / u 0) (p 3 / u 1) (p 0 * p 2) (u 0 * p 4) (p 5) (u 1)
        (p 0 * p 1 * p 7 * p 8 / (u 0 * flaconU1 p))
        (u 0 * flaconU1 p * p 3 * p 9 * p 10 / (u 1 * flaconD3 p))
        (u 0 * flaconU1 p / (p 0 * p 1))
        (u 1 * flaconD3 p / (u 0 * p 3 * flaconU1 p))
        (p 11)
        (p 0 * p 1 * p 3 * p 6 * p 7 * p 9 / (u 1 * flaconD3 p)) := by
    dsimp only [s3]; rw [flaconSwap14_eq, hs2_of12]
    ext i; fin_cases i <;> rfl
  have hs4_det_eq : s3 10 * (s3 2)⁻¹ * s3 3 + s3 8 * s3 4 =
      u 0 * flaconD2 p / (p 0 * p 1 * p 2) := by
    rw [hs3_of12]
    simp only [of12_2, of12_3, of12_4, of12_8, of12_10]
    field_simp; rw [flaconU1_def, flaconD2_def]; ring
  have hs4_det : s3 ⟨10, by omega⟩ * (s3 ⟨2, by omega⟩)⁻¹ * s3 ⟨3, by omega⟩ +
      s3 ⟨8, by omega⟩ * s3 ⟨4, by omega⟩ ≠ 0 := by
    change s3 10 * (s3 2)⁻¹ * s3 3 + s3 8 * s3 4 ≠ 0
    rw [hs4_det_eq]
    exact div_ne_zero (mul_ne_zero hu0 hD2) (mul_ne_zero (mul_ne_zero hp0 hp1) hp2)
  have hs4 : (s3, s4) ∈ flaconR12Open K 2 :=
    (mem_flaconR12Open_iff 2).mpr ⟨hs3_nz, hu2, hs4_det, rfl⟩
  have hs4_of12 : s4 =
      of12 (p 1 / u 0) (p 3 / u 1) (u 0 * p 4 / u 2) (p 0 * p 2 * p 5) (u 2) (u 1)
        (p 0 * p 1 * p 7 * p 8 / (u 0 * flaconU1 p))
        (u 0 * flaconU1 p * p 3 * p 9 * p 10 / (u 1 * flaconD3 p))
        (u 1 * p 0 * p 1 * p 11 * p 2 * p 4 * flaconD3 p /
          (u 0 * u 2 * p 3 * flaconU1 p * flaconD2 p))
        (u 2 * flaconD2 p / (p 0 * p 1 * p 2 * p 4))
        (u 1 * p 2 * p 4 * flaconD3 p / (u 2 * p 3 * flaconD2 p))
        (p 0 * p 1 * p 3 * p 6 * p 7 * p 9 / (u 1 * flaconD3 p)) := by
    dsimp only [s4]; rw [hs3_of12, flaconStep2_eq]
    simp only [of12_0, of12_1, of12_2, of12_3, of12_4, of12_5, of12_6, of12_7, of12_8,
      of12_9, of12_10, of12_11]
    have hd : p 11 * (p 0 * p 2)⁻¹ * (u 0 * p 4) +
          u 0 * flaconU1 p / (p 0 * p 1) * p 5 =
        u 0 * flaconD2 p / (p 0 * p 1 * p 2) := by
      field_simp; rw [flaconU1_def, flaconD2_def]; ring
    ext i
    fin_cases i <;>
      simp only [of12_0, of12_1, of12_2, of12_3, of12_4, of12_5, of12_6, of12_7, of12_8,
        of12_9, of12_10, of12_11, Fin.isValue, Fin.reduceFinMk] <;>
      (rw [hd]; field_simp)
  have hs4_nz : ∀ i, s4 i ≠ 0 := by
    intro i; rw [hs4_of12]
    fin_cases i <;> simp only [of12, div_eq_mul_inv] <;>
      repeat' first | apply mul_ne_zero | apply inv_ne_zero | assumption
  have hs5_det_eq : s4 8 * (s4 0)⁻¹ * s4 1 + s4 6 * s4 2 =
      p 0 * p 4 * flaconD1 p / (u 2 * flaconD2 p) := by
    rw [hs4_of12]
    simp only [of12_0, of12_1, of12_2, of12_6, of12_8]
    have hpoly : p 11 * p 2 * flaconD3 p + p 1 * p 7 * p 8 * flaconD2 p =
        flaconU1 p * flaconD1 p := by
      rw [flaconU1_def, flaconD1_def, flaconD2_def, flaconD3_def]; ring
    calc
      _ = p 0 * p 4 * (p 11 * p 2 * flaconD3 p + p 1 * p 7 * p 8 * flaconD2 p) /
            (u 2 * flaconU1 p * flaconD2 p) := by field_simp
      _ = p 0 * p 4 * (flaconU1 p * flaconD1 p) / (u 2 * flaconU1 p * flaconD2 p) := by
            rw [hpoly]
      _ = p 0 * p 4 * flaconD1 p / (u 2 * flaconD2 p) := by field_simp
  have hs5_det : s4 ⟨8, by omega⟩ * (s4 ⟨0, by omega⟩)⁻¹ * s4 ⟨1, by omega⟩ +
      s4 ⟨6, by omega⟩ * s4 ⟨2, by omega⟩ ≠ 0 := by
    change s4 8 * (s4 0)⁻¹ * s4 1 + s4 6 * s4 2 ≠ 0
    rw [hs5_det_eq]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero hp0 hp4) hD1) (mul_ne_zero hu2 hD2)
  have hs5 : (s4, s5) ∈ flaconR12Open K 0 :=
    (mem_flaconR12Open_iff 0).mpr ⟨hs4_nz, hu3, hs5_det, rfl⟩
  exact ⟨hs1, hs2, hs3, hs4, hs5, rfl⟩

/-- Explicit parametrization characterization of `flaconCPlusOpen K` (`§10`). -/
theorem mem_flaconCPlusOpen_iff {K : Type*} [Field K] {p z : Fin 12 → K} :
    (p, z) ∈ flaconCPlusOpen K ↔
      ∃ u : Fin 4 → K, (p, u) ∈ flaconUpperDom K ∧
        z = flaconUpper p (u 0) (u 1) (u 2) (u 3) := by
  constructor
  · rintro ⟨s5, ⟨s4, ⟨s3, ⟨s2, ⟨s1, hs1, hs2⟩, hs3⟩, hs4⟩, hs5⟩, hz⟩
    dsimp only at hs1 hs2 hs3 hs4 hs5 hz
    rw [mem_flaconR12Open_iff 0] at hs1 hs5
    rw [mem_flaconR12Open_iff 2] at hs2 hs4
    rcases hs3 with ⟨s2a, hs2a, hs3b⟩
    change s2a = flaconSwap 1 s2 at hs2a
    change s3 = flaconSwap 4 s2a at hs3b
    have hs3_eq : s3 = flaconSwap 4 (flaconSwap 1 s2) := hs3b.trans (congrArg _ hs2a)
    change z = flaconSwap 2 s5 at hz
    rcases hs1 with ⟨hp, hs1_2, hU1_raw, hs1_eq⟩
    rcases hs2 with ⟨_, hs2_4, hD3_raw, hs2_eq⟩
    rcases hs4 with ⟨_, hs4_4, hD2_raw, hs4_eq⟩
    rcases hs5 with ⟨_, hs5_2, hD1_raw, hs5_eq⟩
    have h0val : (0 : Fin 4).val = 0 := rfl
    have h2val : (2 : Fin 4).val = 2 := rfl
    simp only [h0val, Nat.reduceAdd, Fin.reduceFinMk] at hs1_2 hU1_raw hs1_eq
    simp only [h0val, Nat.reduceAdd, Fin.reduceFinMk] at hs5_2 hD1_raw hs5_eq
    simp only [h2val, Nat.reduceAdd, Fin.reduceFinMk] at hs2_4 hD3_raw hs2_eq
    simp only [h2val, Nat.reduceAdd, Fin.reduceFinMk] at hs4_4 hD2_raw hs4_eq
    have hp0 := hp 0; have hp1 := hp 1; have hp2 := hp 2; have hp3 := hp 3; have hp4 := hp 4
    have hU1 : flaconU1 p ≠ 0 := by
      have heq : p 8 * (p 0)⁻¹ * p 1 + p 6 * p 2 = flaconU1 p / p 0 := by
        field_simp; rw [flaconU1_def]; ring
      rw [heq] at hU1_raw
      intro h; apply hU1_raw; rw [h, zero_div]
    have hs1_of12 : s1 =
        of12 (p 1 / s1 2) (p 0 * p 2) (s1 2) (p 3) (p 4) (p 5)
          (p 0 * p 1 * p 7 * p 8 / (s1 2 * flaconU1 p))
          (s1 2 * flaconU1 p / (p 0 * p 1))
          (p 0 * p 1 * p 6 * p 7 / (s1 2 * flaconU1 p))
          (p 9) (p 10) (p 11) := by
      rw [hs1_eq, flaconStep0_eq]
      have hd : p 8 * (p 0)⁻¹ * p 1 + p 6 * p 2 = flaconU1 p / p 0 := by
        field_simp; rw [flaconU1_def]; ring
      ext i
      fin_cases i <;>
        simp only [of12_0, of12_1, of12_2, of12_3, of12_4, of12_5, of12_6, of12_7, of12_8,
          of12_9, of12_10, of12_11, Fin.isValue, Fin.reduceFinMk] <;>
        (rw [hd]; field_simp)
    have hD3 : flaconD3 p ≠ 0 := by
      rw [hs1_of12] at hD3_raw
      simp only [of12_2, of12_3, of12_4, of12_8, of12_10] at hD3_raw
      have heq : p 10 * (s1 2)⁻¹ * p 3 + p 0 * p 1 * p 6 * p 7 / (s1 2 * flaconU1 p) * p 4 =
          flaconD3 p / (s1 2 * flaconU1 p) := by
        field_simp; rw [flaconU1_def, flaconD3_def]; ring
      rw [heq] at hD3_raw
      intro h; apply hD3_raw; rw [h, zero_div]
    have hs2_of12 : s2 =
        of12 (p 1 / s1 2) (p 0 * p 2) (p 3 / s2 4) (s1 2 * p 4) (s2 4) (p 5)
          (p 0 * p 1 * p 7 * p 8 / (s1 2 * flaconU1 p))
          (s1 2 * flaconU1 p / (p 0 * p 1))
          (s1 2 * flaconU1 p * p 3 * p 9 * p 10 / (s2 4 * flaconD3 p))
          (s2 4 * flaconD3 p / (s1 2 * p 3 * flaconU1 p))
          (p 0 * p 1 * p 3 * p 6 * p 7 * p 9 / (s2 4 * flaconD3 p))
          (p 11) := by
      rw [hs2_eq, hs1_of12, flaconStep2_eq]
      simp only [of12_0, of12_1, of12_2, of12_3, of12_4, of12_5, of12_6, of12_7, of12_8,
        of12_9, of12_10, of12_11]
      have hd : p 10 * (s1 2)⁻¹ * p 3 + p 0 * p 1 * p 6 * p 7 / (s1 2 * flaconU1 p) * p 4 =
          flaconD3 p / (s1 2 * flaconU1 p) := by
        field_simp; rw [flaconU1_def, flaconD3_def]; ring
      ext i
      fin_cases i <;>
        simp only [of12_0, of12_1, of12_2, of12_3, of12_4, of12_5, of12_6, of12_7, of12_8,
          of12_9, of12_10, of12_11, Fin.isValue, Fin.reduceFinMk] <;>
        (rw [hd]; field_simp)
    have hs3_of12 : s3 =
        of12 (p 1 / s1 2) (p 3 / s2 4) (p 0 * p 2) (s1 2 * p 4) (p 5) (s2 4)
          (p 0 * p 1 * p 7 * p 8 / (s1 2 * flaconU1 p))
          (s1 2 * flaconU1 p * p 3 * p 9 * p 10 / (s2 4 * flaconD3 p))
          (s1 2 * flaconU1 p / (p 0 * p 1))
          (s2 4 * flaconD3 p / (s1 2 * p 3 * flaconU1 p))
          (p 11)
          (p 0 * p 1 * p 3 * p 6 * p 7 * p 9 / (s2 4 * flaconD3 p)) := by
      rw [hs3_eq, flaconSwap14_eq, hs2_of12]
      ext i; fin_cases i <;> rfl
    have hD2 : flaconD2 p ≠ 0 := by
      rw [hs3_of12] at hD2_raw
      simp only [of12_2, of12_3, of12_4, of12_8, of12_10] at hD2_raw
      have heq : p 11 * (p 0 * p 2)⁻¹ * (s1 2 * p 4) +
            s1 2 * flaconU1 p / (p 0 * p 1) * p 5 =
          s1 2 * flaconD2 p / (p 0 * p 1 * p 2) := by
        field_simp; rw [flaconU1_def, flaconD2_def]; ring
      rw [heq] at hD2_raw
      intro h; apply hD2_raw; rw [h, mul_zero, zero_div]
    have hs4_of12 : s4 =
        of12 (p 1 / s1 2) (p 3 / s2 4) (s1 2 * p 4 / s4 4) (p 0 * p 2 * p 5) (s4 4) (s2 4)
          (p 0 * p 1 * p 7 * p 8 / (s1 2 * flaconU1 p))
          (s1 2 * flaconU1 p * p 3 * p 9 * p 10 / (s2 4 * flaconD3 p))
          (s2 4 * p 0 * p 1 * p 11 * p 2 * p 4 * flaconD3 p /
            (s1 2 * s4 4 * p 3 * flaconU1 p * flaconD2 p))
          (s4 4 * flaconD2 p / (p 0 * p 1 * p 2 * p 4))
          (s2 4 * p 2 * p 4 * flaconD3 p / (s4 4 * p 3 * flaconD2 p))
          (p 0 * p 1 * p 3 * p 6 * p 7 * p 9 / (s2 4 * flaconD3 p)) := by
      rw [hs4_eq, hs3_of12, flaconStep2_eq]
      simp only [of12_0, of12_1, of12_2, of12_3, of12_4, of12_5, of12_6, of12_7, of12_8,
        of12_9, of12_10, of12_11]
      have hd : p 11 * (p 0 * p 2)⁻¹ * (s1 2 * p 4) +
            s1 2 * flaconU1 p / (p 0 * p 1) * p 5 =
          s1 2 * flaconD2 p / (p 0 * p 1 * p 2) := by
        field_simp; rw [flaconU1_def, flaconD2_def]; ring
      ext i
      fin_cases i <;>
        simp only [of12_0, of12_1, of12_2, of12_3, of12_4, of12_5, of12_6, of12_7, of12_8,
          of12_9, of12_10, of12_11, Fin.isValue, Fin.reduceFinMk] <;>
        (rw [hd]; field_simp)
    have hD1 : flaconD1 p ≠ 0 := by
      rw [hs4_of12] at hD1_raw
      simp only [of12_0, of12_1, of12_2, of12_6, of12_8] at hD1_raw
      have heq :
          (s2 4 * p 0 * p 1 * p 11 * p 2 * p 4 * flaconD3 p /
              (s1 2 * s4 4 * p 3 * flaconU1 p * flaconD2 p)) * (p 1 / s1 2)⁻¹ * (p 3 / s2 4) +
            p 0 * p 1 * p 7 * p 8 / (s1 2 * flaconU1 p) * (s1 2 * p 4 / s4 4) =
          p 0 * p 4 * flaconD1 p / (s4 4 * flaconD2 p) := by
        have hpoly : p 11 * p 2 * flaconD3 p + p 1 * p 7 * p 8 * flaconD2 p =
            flaconU1 p * flaconD1 p := by
          rw [flaconU1_def, flaconD1_def, flaconD2_def, flaconD3_def]; ring
        calc
          _ = p 0 * p 4 * (p 11 * p 2 * flaconD3 p + p 1 * p 7 * p 8 * flaconD2 p) /
                (s4 4 * flaconU1 p * flaconD2 p) := by field_simp
          _ = p 0 * p 4 * (flaconU1 p * flaconD1 p) / (s4 4 * flaconU1 p * flaconD2 p) := by
                rw [hpoly]
          _ = p 0 * p 4 * flaconD1 p / (s4 4 * flaconD2 p) := by field_simp
      rw [heq] at hD1_raw
      intro h; apply hD1_raw; rw [h, mul_zero, zero_div]
    refine ⟨![s1 2, s2 4, s4 4, s5 2], ⟨hp, fun j ↦ ?_, hU1, hD1, hD2, hD3⟩, ?_⟩
    · fin_cases j <;> assumption
    · rw [flaconUpper_def, hz, hs5_eq, hs4_eq, hs3_eq, hs2_eq, hs1_eq]; rfl
  · rintro ⟨u, hu, rfl⟩
    obtain ⟨hs1, hs2, hs3, hs4, hs5, hzs⟩ := flaconUpper_steps hu
    exact ⟨_, ⟨_, ⟨_, ⟨_, ⟨_, hs1, hs2⟩, hs3⟩, hs4⟩, hs5⟩, hzs⟩

private lemma flaconLower_steps {K : Type*} [Field K] {p : Fin 12 → K} {v : Fin 4 → K}
    (hv : (p, v) ∈ flaconLowerDom K) :
    let t1 := flaconSwap 2 p
    let t2 := flaconStep 3 t1 (v 0)
    let t3 := flaconStep 1 t2 (v 1)
    let t4 := flaconSwap 0 (flaconSwap 3 t3)
    let t5 := flaconStep 1 t4 (v 2)
    let t6 := flaconStep 3 t5 (v 3)
    (p, t1) ∈ flaconL12 K 2 ∧ (t1, t2) ∈ flaconR12Open K 3 ∧
      (t2, t3) ∈ flaconR12Open K 1 ∧ (t3, t4) ∈ flaconL1L4 K ∧
      (t4, t5) ∈ flaconR12Open K 1 ∧ (t5, t6) ∈ flaconR12Open K 3 := by
  rcases hv with ⟨hp, hv_nz, hL2, hD1, hD2, hD3⟩
  have hp0 := hp 0; have hp1 := hp 1; have hp2 := hp 2; have hp3 := hp 3
  have hp4 := hp 4; have hp5 := hp 5; have hp6 := hp 6; have hp7 := hp 7
  have hp8 := hp 8; have hp9 := hp 9; have hp10 := hp 10; have hp11 := hp 11
  have hv0 := hv_nz 0; have hv1 := hv_nz 1; have hv2 := hv_nz 2; have hv3 := hv_nz 3
  dsimp only
  set t1 := flaconSwap 2 p
  set t2 := flaconStep 3 t1 (v 0)
  set t3 := flaconStep 1 t2 (v 1)
  set t4 := flaconSwap 0 (flaconSwap 3 t3)
  set t5 := flaconStep 1 t4 (v 2)
  set t6 := flaconStep 3 t5 (v 3)
  have ht1 : (p, t1) ∈ flaconL12 K 2 := rfl
  have ht1_nz : ∀ i, t1 i ≠ 0 := flaconSwap_ne_zero 2 hp
  have hd2 : p 11 * (p 2)⁻¹ * p 4 + p 8 * p 5 = flaconL2 p / p 2 := by
    rw [flaconL2_def]; field_simp; ring
  have ht2_det : t1 ⟨11, by omega⟩ * (t1 ⟨3, by omega⟩)⁻¹ * t1 ⟨4, by omega⟩ +
      t1 ⟨9, by omega⟩ * t1 ⟨5, by omega⟩ ≠ 0 := by
    change t1 11 * (t1 3)⁻¹ * t1 4 + t1 9 * t1 5 ≠ 0
    dsimp only [t1]; rw [flaconSwap2_eq]
    simp only [of12_3, of12_4, of12_5, of12_9, of12_11]
    rw [hd2]; exact div_ne_zero hL2 hp2
  have ht2 : (t1, t2) ∈ flaconR12Open K 3 :=
    (mem_flaconR12Open_iff 3).mpr ⟨ht1_nz, hv0, ht2_det, rfl⟩
  have ht2_of12 : t2 =
      of12 (p 0) (p 1) (p 3) (p 4 / v 0) (p 2 * p 5) (v 0)
        (p 6) (p 7) (p 9)
        (p 10 * p 11 * p 2 * p 4 / (v 0 * flaconL2 p))
        (v 0 * flaconL2 p / (p 2 * p 4))
        (p 10 * p 2 * p 4 * p 8 / (v 0 * flaconL2 p)) := by
    dsimp only [t2, t1]; rw [flaconSwap2_eq, flaconStep3_eq]
    ext i
    fin_cases i <;>
      simp only [of12_0, of12_1, of12_2, of12_3, of12_4, of12_5, of12_6, of12_7, of12_8,
        of12_9, of12_10, of12_11, Fin.isValue, Fin.reduceFinMk] <;>
      (rw [hd2]; field_simp)
  have ht2_nz : ∀ i, t2 i ≠ 0 := by
    intro i; rw [ht2_of12]
    fin_cases i <;> simp only [of12, div_eq_mul_inv] <;>
      repeat' first | apply mul_ne_zero | apply inv_ne_zero | assumption
  have ht3_det_eq : t2 9 * (t2 1)⁻¹ * t2 2 + t2 7 * t2 3 =
      p 4 * flaconD1 p / (v 0 * p 1 * flaconL2 p) := by
    rw [ht2_of12]
    simp only [of12_1, of12_2, of12_3, of12_7, of12_9]
    field_simp; rw [flaconL2_def, flaconD1_def]; ring
  have ht3_det : t2 ⟨9, by omega⟩ * (t2 ⟨1, by omega⟩)⁻¹ * t2 ⟨2, by omega⟩ +
      t2 ⟨7, by omega⟩ * t2 ⟨3, by omega⟩ ≠ 0 := by
    change t2 9 * (t2 1)⁻¹ * t2 2 + t2 7 * t2 3 ≠ 0
    rw [ht3_det_eq]
    exact div_ne_zero (mul_ne_zero hp4 hD1) (mul_ne_zero (mul_ne_zero hv0 hp1) hL2)
  have ht3 : (t2, t3) ∈ flaconR12Open K 1 :=
    (mem_flaconR12Open_iff 1).mpr ⟨ht2_nz, hv1, ht3_det, rfl⟩
  have ht3_of12 : t3 =
      of12 (p 0) (p 3 / v 1) (p 1 * p 4 / v 0) (v 1) (p 2 * p 5) (v 0)
        (p 6)
        (p 1 * p 10 * p 11 * p 2 * p 3 * p 9 / (v 1 * flaconD1 p))
        (v 1 * p 4 * flaconD1 p / (v 0 * p 1 * p 3 * flaconL2 p))
        (v 0 * p 1 * p 3 * p 7 * p 9 * flaconL2 p / (v 1 * p 4 * flaconD1 p))
        (v 0 * flaconL2 p / (p 2 * p 4))
        (p 10 * p 2 * p 4 * p 8 / (v 0 * flaconL2 p)) := by
    dsimp only [t3]; rw [ht2_of12, flaconStep1_eq]
    simp only [of12_0, of12_1, of12_2, of12_3, of12_4, of12_5, of12_6, of12_7, of12_8,
      of12_9, of12_10, of12_11]
    have hd : p 10 * p 11 * p 2 * p 4 / (v 0 * flaconL2 p) * (p 1)⁻¹ * p 3 + p 7 * (p 4 / v 0) =
        p 4 * flaconD1 p / (v 0 * p 1 * flaconL2 p) := by
      field_simp; rw [flaconL2_def, flaconD1_def]; ring
    ext i
    fin_cases i <;>
      simp only [of12_0, of12_1, of12_2, of12_3, of12_4, of12_5, of12_6, of12_7, of12_8,
        of12_9, of12_10, of12_11, Fin.isValue, Fin.reduceFinMk] <;>
      ((try rw [hd]); field_simp)
  have ht3_nz : ∀ i, t3 i ≠ 0 := by
    intro i; rw [ht3_of12]
    fin_cases i <;> simp only [of12, div_eq_mul_inv] <;>
      repeat' first | apply mul_ne_zero | apply inv_ne_zero | assumption
  have ht4 : (t3, t4) ∈ flaconL1L4 K := ⟨flaconSwap 3 t3, rfl, rfl⟩
  have ht4_nz : ∀ i, t4 i ≠ 0 := flaconSwap_ne_zero 0 (flaconSwap_ne_zero 3 ht3_nz)
  have ht4_of12 : t4 =
      of12 (p 3 / v 1) (p 0) (p 1 * p 4 / v 0) (p 2 * p 5) (v 1) (v 0)
        (p 1 * p 10 * p 11 * p 2 * p 3 * p 9 / (v 1 * flaconD1 p))
        (p 6)
        (v 1 * p 4 * flaconD1 p / (v 0 * p 1 * p 3 * flaconL2 p))
        (v 0 * flaconL2 p / (p 2 * p 4))
        (v 0 * p 1 * p 3 * p 7 * p 9 * flaconL2 p / (v 1 * p 4 * flaconD1 p))
        (p 10 * p 2 * p 4 * p 8 / (v 0 * flaconL2 p)) := by
    dsimp only [t4]; rw [flaconSwap03_eq, ht3_of12]
    ext i; fin_cases i <;> rfl
  have ht5_det_eq : t4 9 * (t4 1)⁻¹ * t4 2 + t4 7 * t4 3 =
      flaconD2 p / (p 0 * p 2) := by
    rw [ht4_of12]
    simp only [of12_1, of12_2, of12_3, of12_7, of12_9]
    field_simp; rw [flaconL2_def, flaconD2_def]; ring
  have ht5_det : t4 ⟨9, by omega⟩ * (t4 ⟨1, by omega⟩)⁻¹ * t4 ⟨2, by omega⟩ +
      t4 ⟨7, by omega⟩ * t4 ⟨3, by omega⟩ ≠ 0 := by
    change t4 9 * (t4 1)⁻¹ * t4 2 + t4 7 * t4 3 ≠ 0
    rw [ht5_det_eq]; exact div_ne_zero hD2 (mul_ne_zero hp0 hp2)
  have ht5 : (t4, t5) ∈ flaconR12Open K 1 :=
    (mem_flaconR12Open_iff 1).mpr ⟨ht4_nz, hv2, ht5_det, rfl⟩
  have ht5_of12 : t5 =
      of12 (p 3 / v 1) (p 1 * p 4 / (v 2 * v 0)) (p 0 * p 2 * p 5) (v 2) (v 1) (v 0)
        (p 1 * p 10 * p 11 * p 2 * p 3 * p 9 / (v 1 * flaconD1 p))
        (v 1 * p 0 * p 4 * flaconD1 p / (v 2 * v 0 * p 3 * flaconD2 p))
        (v 2 * v 0 * flaconD2 p / (p 0 * p 1 * p 2 * p 4))
        (v 1 * p 0 * p 2 * p 4 ^ 2 * p 6 * flaconD1 p /
          (v 2 * v 0 ^ 2 * p 3 * flaconL2 p * flaconD2 p))
        (v 0 * p 1 * p 3 * p 7 * p 9 * flaconL2 p / (v 1 * p 4 * flaconD1 p))
        (p 10 * p 2 * p 4 * p 8 / (v 0 * flaconL2 p)) := by
    dsimp only [t5]; rw [ht4_of12, flaconStep1_eq]
    simp only [of12_0, of12_1, of12_2, of12_3, of12_4, of12_5, of12_6, of12_7, of12_8,
      of12_9, of12_10, of12_11]
    have hd : v 0 * flaconL2 p / (p 2 * p 4) * (p 0)⁻¹ * (p 1 * p 4 / v 0) + p 6 * (p 2 * p 5) =
        flaconD2 p / (p 0 * p 2) := by
      field_simp; rw [flaconL2_def, flaconD2_def]; ring
    ext i
    fin_cases i <;>
      simp only [of12_0, of12_1, of12_2, of12_3, of12_4, of12_5, of12_6, of12_7, of12_8,
        of12_9, of12_10, of12_11, Fin.isValue, Fin.reduceFinMk] <;>
      ((try rw [hd]); field_simp)
  have ht5_nz : ∀ i, t5 i ≠ 0 := by
    intro i; rw [ht5_of12]
    fin_cases i <;> simp only [of12, div_eq_mul_inv] <;>
      repeat' first | apply mul_ne_zero | apply inv_ne_zero | apply pow_ne_zero | assumption
  have ht6_det_eq : t5 11 * (t5 3)⁻¹ * t5 4 + t5 9 * t5 5 =
      v 1 * p 2 * p 4 * flaconD3 p / (v 2 * v 0 * p 3 * flaconD2 p) := by
    rw [ht5_of12]
    simp only [of12_3, of12_4, of12_5, of12_9, of12_11]
    have hpoly : p 10 * p 3 * p 8 * flaconD2 p + p 0 * p 4 * p 6 * flaconD1 p =
        flaconL2 p * flaconD3 p := by
      rw [flaconL2_def, flaconD1_def, flaconD2_def, flaconD3_def]; ring
    calc
      _ = v 1 * p 2 * p 4 * (p 10 * p 3 * p 8 * flaconD2 p + p 0 * p 4 * p 6 * flaconD1 p) /
            (v 2 * v 0 * p 3 * flaconL2 p * flaconD2 p) := by field_simp
      _ = v 1 * p 2 * p 4 * (flaconL2 p * flaconD3 p) /
            (v 2 * v 0 * p 3 * flaconL2 p * flaconD2 p) := by rw [hpoly]
      _ = v 1 * p 2 * p 4 * flaconD3 p / (v 2 * v 0 * p 3 * flaconD2 p) := by field_simp
  have ht6_det : t5 ⟨11, by omega⟩ * (t5 ⟨3, by omega⟩)⁻¹ * t5 ⟨4, by omega⟩ +
      t5 ⟨9, by omega⟩ * t5 ⟨5, by omega⟩ ≠ 0 := by
    change t5 11 * (t5 3)⁻¹ * t5 4 + t5 9 * t5 5 ≠ 0
    rw [ht6_det_eq]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hv1 hp2) hp4) hD3)
      (mul_ne_zero (mul_ne_zero (mul_ne_zero hv2 hv0) hp3) hD2)
  have ht6 : (t5, t6) ∈ flaconR12Open K 3 :=
    (mem_flaconR12Open_iff 3).mpr ⟨ht5_nz, hv3, ht6_det, rfl⟩
  exact ⟨ht1, ht2, ht3, ht4, ht5, ht6⟩

/-- Explicit parametrization characterization of `flaconCMinusOpen K` (`§10`). -/
theorem mem_flaconCMinusOpen_iff {K : Type*} [Field K] {p z : Fin 12 → K} :
    (p, z) ∈ flaconCMinusOpen K ↔
      ∃ v : Fin 4 → K, (p, v) ∈ flaconLowerDom K ∧
        z = flaconLower p (v 0) (v 1) (v 2) (v 3) := by
  constructor
  · rintro ⟨t5, ⟨t4, ⟨t3, ⟨t2, ⟨t1, ht1, ht2⟩, ht3⟩, ht4⟩, ht5⟩, hz⟩
    dsimp only at ht1 ht2 ht3 ht4 ht5 hz
    change t1 = flaconSwap 2 p at ht1
    rw [mem_flaconR12Open_iff 3] at ht2 hz
    rw [mem_flaconR12Open_iff 1] at ht3 ht5
    rcases ht4 with ⟨t3a, ht3a, ht4b⟩
    change t3a = flaconSwap 3 t3 at ht3a
    change t4 = flaconSwap 0 t3a at ht4b
    have ht4_eq : t4 = flaconSwap 0 (flaconSwap 3 t3) := ht4b.trans (congrArg _ ht3a)
    rcases ht2 with ⟨ht1_nz, ht2_5, hL2_raw, ht2_eq⟩
    rcases ht3 with ⟨_, ht3_3, hD1_raw, ht3_eq⟩
    rcases ht5 with ⟨_, ht5_3, hD2_raw, ht5_eq⟩
    rcases hz with ⟨_, hz_5, hD3_raw, hz_eq⟩
    have h1val : (1 : Fin 4).val = 1 := rfl
    have h3val : (3 : Fin 4).val = 3 := rfl
    simp only [h1val, Nat.reduceAdd, Fin.reduceFinMk] at ht3_3 hD1_raw ht3_eq
    simp only [h1val, Nat.reduceAdd, Fin.reduceFinMk] at ht5_3 hD2_raw ht5_eq
    simp only [h3val, Nat.reduceAdd, Fin.reduceFinMk] at ht2_5 hL2_raw ht2_eq
    simp only [h3val, Nat.reduceAdd, Fin.reduceFinMk] at hz_5 hD3_raw hz_eq
    have hp : ∀ i, p i ≠ 0 := fun i ↦ by
      have hsw := flaconSwap_ne_zero 2 ht1_nz
      have hss : flaconSwap 2 (flaconSwap 2 p) = p := by
        ext j; fin_cases j <;> rfl
      rw [ht1, hss] at hsw
      exact hsw i
    have hp0 := hp 0; have hp1 := hp 1; have hp2 := hp 2; have hp3 := hp 3; have hp4 := hp 4
    have hL2 : flaconL2 p ≠ 0 := by
      rw [ht1, flaconSwap2_eq] at hL2_raw
      simp only [of12_3, of12_4, of12_5, of12_9, of12_11] at hL2_raw
      have heq : p 11 * (p 2)⁻¹ * p 4 + p 8 * p 5 = flaconL2 p / p 2 := by
        field_simp; rw [flaconL2_def]; ring
      rw [heq] at hL2_raw
      intro h; apply hL2_raw; rw [h, zero_div]
    have ht2_of12 : t2 =
        of12 (p 0) (p 1) (p 3) (p 4 / t2 5) (p 2 * p 5) (t2 5)
          (p 6) (p 7) (p 9)
          (p 10 * p 11 * p 2 * p 4 / (t2 5 * flaconL2 p))
          (t2 5 * flaconL2 p / (p 2 * p 4))
          (p 10 * p 2 * p 4 * p 8 / (t2 5 * flaconL2 p)) := by
      rw [ht2_eq, ht1, flaconSwap2_eq, flaconStep3_eq]
      have hd : p 11 * (p 2)⁻¹ * p 4 + p 8 * p 5 = flaconL2 p / p 2 := by
        field_simp; rw [flaconL2_def]; ring
      ext i
      fin_cases i <;>
        simp only [of12_0, of12_1, of12_2, of12_3, of12_4, of12_5, of12_6, of12_7, of12_8,
          of12_9, of12_10, of12_11, Fin.isValue, Fin.reduceFinMk] <;>
        (rw [hd]; field_simp)
    have hD1 : flaconD1 p ≠ 0 := by
      rw [ht2_of12] at hD1_raw
      simp only [of12_1, of12_2, of12_3, of12_7, of12_9] at hD1_raw
      have heq :
          p 10 * p 11 * p 2 * p 4 / (t2 5 * flaconL2 p) * (p 1)⁻¹ * p 3 + p 7 * (p 4 / t2 5) =
            p 4 * flaconD1 p / (t2 5 * p 1 * flaconL2 p) := by
        field_simp; rw [flaconL2_def, flaconD1_def]; ring
      rw [heq] at hD1_raw
      intro h; apply hD1_raw; rw [h, mul_zero, zero_div]
    have ht3_of12 : t3 =
        of12 (p 0) (p 3 / t3 3) (p 1 * p 4 / t2 5) (t3 3) (p 2 * p 5) (t2 5)
          (p 6)
          (p 1 * p 10 * p 11 * p 2 * p 3 * p 9 / (t3 3 * flaconD1 p))
          (t3 3 * p 4 * flaconD1 p / (t2 5 * p 1 * p 3 * flaconL2 p))
          (t2 5 * p 1 * p 3 * p 7 * p 9 * flaconL2 p / (t3 3 * p 4 * flaconD1 p))
          (t2 5 * flaconL2 p / (p 2 * p 4))
          (p 10 * p 2 * p 4 * p 8 / (t2 5 * flaconL2 p)) := by
      rw [ht3_eq, ht2_of12, flaconStep1_eq]
      simp only [of12_0, of12_1, of12_2, of12_3, of12_4, of12_5, of12_6, of12_7, of12_8,
        of12_9, of12_10, of12_11]
      have hd :
          p 10 * p 11 * p 2 * p 4 / (t2 5 * flaconL2 p) * (p 1)⁻¹ * p 3 + p 7 * (p 4 / t2 5) =
            p 4 * flaconD1 p / (t2 5 * p 1 * flaconL2 p) := by
        field_simp; rw [flaconL2_def, flaconD1_def]; ring
      ext i
      fin_cases i <;>
        simp only [of12_0, of12_1, of12_2, of12_3, of12_4, of12_5, of12_6, of12_7, of12_8,
          of12_9, of12_10, of12_11, Fin.isValue, Fin.reduceFinMk] <;>
        ((try rw [hd]); field_simp)
    have ht4_of12 : t4 =
        of12 (p 3 / t3 3) (p 0) (p 1 * p 4 / t2 5) (p 2 * p 5) (t3 3) (t2 5)
          (p 1 * p 10 * p 11 * p 2 * p 3 * p 9 / (t3 3 * flaconD1 p))
          (p 6)
          (t3 3 * p 4 * flaconD1 p / (t2 5 * p 1 * p 3 * flaconL2 p))
          (t2 5 * flaconL2 p / (p 2 * p 4))
          (t2 5 * p 1 * p 3 * p 7 * p 9 * flaconL2 p / (t3 3 * p 4 * flaconD1 p))
          (p 10 * p 2 * p 4 * p 8 / (t2 5 * flaconL2 p)) := by
      rw [ht4_eq, flaconSwap03_eq, ht3_of12]
      ext i; fin_cases i <;> rfl
    have hD2 : flaconD2 p ≠ 0 := by
      rw [ht4_of12] at hD2_raw
      simp only [of12_1, of12_2, of12_3, of12_7, of12_9] at hD2_raw
      have heq :
          t2 5 * flaconL2 p / (p 2 * p 4) * (p 0)⁻¹ * (p 1 * p 4 / t2 5) + p 6 * (p 2 * p 5) =
            flaconD2 p / (p 0 * p 2) := by
        field_simp; rw [flaconL2_def, flaconD2_def]; ring
      rw [heq] at hD2_raw
      intro h; apply hD2_raw; rw [h, zero_div]
    have ht5_of12 : t5 =
        of12 (p 3 / t3 3) (p 1 * p 4 / (t5 3 * t2 5)) (p 0 * p 2 * p 5) (t5 3) (t3 3) (t2 5)
          (p 1 * p 10 * p 11 * p 2 * p 3 * p 9 / (t3 3 * flaconD1 p))
          (t3 3 * p 0 * p 4 * flaconD1 p / (t5 3 * t2 5 * p 3 * flaconD2 p))
          (t5 3 * t2 5 * flaconD2 p / (p 0 * p 1 * p 2 * p 4))
          (t3 3 * p 0 * p 2 * p 4 ^ 2 * p 6 * flaconD1 p /
            (t5 3 * t2 5 ^ 2 * p 3 * flaconL2 p * flaconD2 p))
          (t2 5 * p 1 * p 3 * p 7 * p 9 * flaconL2 p / (t3 3 * p 4 * flaconD1 p))
          (p 10 * p 2 * p 4 * p 8 / (t2 5 * flaconL2 p)) := by
      rw [ht5_eq, ht4_of12, flaconStep1_eq]
      simp only [of12_0, of12_1, of12_2, of12_3, of12_4, of12_5, of12_6, of12_7, of12_8,
        of12_9, of12_10, of12_11]
      have hd :
          t2 5 * flaconL2 p / (p 2 * p 4) * (p 0)⁻¹ * (p 1 * p 4 / t2 5) + p 6 * (p 2 * p 5) =
            flaconD2 p / (p 0 * p 2) := by
        field_simp; rw [flaconL2_def, flaconD2_def]; ring
      ext i
      fin_cases i <;>
        simp only [of12_0, of12_1, of12_2, of12_3, of12_4, of12_5, of12_6, of12_7, of12_8,
          of12_9, of12_10, of12_11, Fin.isValue, Fin.reduceFinMk] <;>
        ((try rw [hd]); field_simp)
    have hD3 : flaconD3 p ≠ 0 := by
      rw [ht5_of12] at hD3_raw
      simp only [of12_3, of12_4, of12_5, of12_9, of12_11] at hD3_raw
      have heq :
          p 10 * p 2 * p 4 * p 8 / (t2 5 * flaconL2 p) * (t5 3)⁻¹ * t3 3 +
            t3 3 * p 0 * p 2 * p 4 ^ 2 * p 6 * flaconD1 p /
              (t5 3 * t2 5 ^ 2 * p 3 * flaconL2 p * flaconD2 p) * t2 5 =
            t3 3 * p 2 * p 4 * flaconD3 p / (t5 3 * t2 5 * p 3 * flaconD2 p) := by
        have hpoly : p 10 * p 3 * p 8 * flaconD2 p + p 0 * p 4 * p 6 * flaconD1 p =
            flaconL2 p * flaconD3 p := by
          rw [flaconL2_def, flaconD1_def, flaconD2_def, flaconD3_def]; ring
        calc
          _ = t3 3 * p 2 * p 4 * (p 10 * p 3 * p 8 * flaconD2 p +
                p 0 * p 4 * p 6 * flaconD1 p) /
                (t5 3 * t2 5 * p 3 * flaconL2 p * flaconD2 p) := by field_simp
          _ = t3 3 * p 2 * p 4 * (flaconL2 p * flaconD3 p) /
                (t5 3 * t2 5 * p 3 * flaconL2 p * flaconD2 p) := by rw [hpoly]
          _ = t3 3 * p 2 * p 4 * flaconD3 p / (t5 3 * t2 5 * p 3 * flaconD2 p) := by field_simp
      rw [heq] at hD3_raw
      intro h; apply hD3_raw; rw [h, mul_zero, zero_div]
    refine ⟨![t2 5, t3 3, t5 3, z 5], ⟨hp, fun j ↦ ?_, hL2, hD1, hD2, hD3⟩, ?_⟩
    · fin_cases j <;> assumption
    · rw [flaconLower_def, hz_eq, ht5_eq, ht4_eq, ht3_eq, ht2_eq, ht1]; rfl
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨ht1, ht2, ht3, ht4, ht5, ht6⟩ := flaconLower_steps hv
    exact ⟨_, ⟨_, ⟨_, ⟨_, ⟨_, ht1, ht2⟩, ht3⟩, ht4⟩, ht5⟩, ht6⟩

/-- Forward fiber map from upper parameters `u = (cp, ep, fp, db)` to lower parameters
`v = (1, db * ep, fp, ep)` (`uppersep1`, `L3022`). -/
def flaconUpperToLower {K : Type*} [Field K] (u : Fin 4 → K) : Fin 4 → K :=
  ![1, u 3 * u 1, u 2, u 1]

/-- Backward fiber map from lower parameters `v = (f1, e1, d1, fb1)` to upper parameters
`u = (1, fb1, d1 * f1, e1 / fb1)` (`uppersep1`, `L3022`). -/
def flaconLowerToUpper {K : Type*} [Field K] (v : Fin 4 → K) : Fin 4 → K :=
  ![1, v 3, v 2 * v 0, v 1 / v 3]

/-- Under `flaconUpperToLower`, `flaconLower` agrees identically with `flaconUpper` (`L3022`). -/
theorem flaconLower_upperToLower {K : Type*} [Field K] {p : Fin 12 → K} {u : Fin 4 → K}
    (hu : (p, u) ∈ flaconUpperDom K) (hL2 : flaconL2 p ≠ 0) :
    (p, flaconUpperToLower u) ∈ flaconLowerDom K ∧
      flaconLower p (flaconUpperToLower u 0) (flaconUpperToLower u 1)
          (flaconUpperToLower u 2) (flaconUpperToLower u 3) =
        flaconUpper p (u 0) (u 1) (u 2) (u 3) := by
  rcases hu with ⟨hp, hu_nz, hU1, hD1, hD2, hD3⟩
  have hu0 := hu_nz 0; have hu1 := hu_nz 1; have hu2 := hu_nz 2; have hu3 := hu_nz 3
  have hv_nz : ∀ j, flaconUpperToLower u j ≠ 0 := fun j ↦ by
    fin_cases j <;> simp only [flaconUpperToLower]
    · exact one_ne_zero
    · exact mul_ne_zero hu3 hu1
    · exact hu2
    · exact hu1
  refine ⟨⟨hp, hv_nz, hL2, hD1, hD2, hD3⟩, ?_⟩
  exact (flaconUpper_eq_flaconLower (hp 0) (hp 1) (hp 2) (hp 3) (hp 4)
    hu0 hu1 hu2 hu3 (hv_nz 0) (hv_nz 1) (hv_nz 2) (hv_nz 3) hU1 hL2 hD1 hD2 hD3
    (by simp [flaconUpperToLower]) (by simp [flaconUpperToLower])
    (by simp [flaconUpperToLower]; field_simp)).symm

/-- Under `flaconLowerToUpper`, `flaconUpper` agrees identically with `flaconLower` (`L3022`). -/
theorem flaconUpper_lowerToUpper {K : Type*} [Field K] {p : Fin 12 → K} {v : Fin 4 → K}
    (hv : (p, v) ∈ flaconLowerDom K) (hU1 : flaconU1 p ≠ 0) :
    (p, flaconLowerToUpper v) ∈ flaconUpperDom K ∧
      flaconUpper p (flaconLowerToUpper v 0) (flaconLowerToUpper v 1)
          (flaconLowerToUpper v 2) (flaconLowerToUpper v 3) =
        flaconLower p (v 0) (v 1) (v 2) (v 3) := by
  rcases hv with ⟨hp, hv_nz, hL2, hD1, hD2, hD3⟩
  have hv0 := hv_nz 0; have hv1 := hv_nz 1; have hv2 := hv_nz 2; have hv3 := hv_nz 3
  have hu_nz : ∀ j, flaconLowerToUpper v j ≠ 0 := fun j ↦ by
    fin_cases j <;> simp only [flaconLowerToUpper]
    · exact one_ne_zero
    · exact hv3
    · exact mul_ne_zero hv2 hv0
    · exact div_ne_zero hv1 hv3
  refine ⟨⟨hp, hu_nz, hU1, hD1, hD2, hD3⟩, ?_⟩
  exact flaconUpper_eq_flaconLower (hp 0) (hp 1) (hp 2) (hp 3) (hp 4)
    (hu_nz 0) (hu_nz 1) (hu_nz 2) (hu_nz 3) hv0 hv1 hv2 hv3 hU1 hL2 hD1 hD2 hD3
    (by simp [flaconLowerToUpper]) (by simp [flaconLowerToUpper])
    (by simp [flaconLowerToUpper])

private lemma exists_flacon_common_pt (K : Type*) [Field K] [Infinite K] :
    ∃ p : Fin 12 → K, (p, fun _ ↦ (1 : K)) ∈ flaconUpperDom K ∧
      (p, fun _ ↦ (1 : K)) ∈ flaconLowerDom K := by
  obtain ⟨t, ht⟩ := by
    classical
    exact Infinite.exists_notMem_finset ({0, -1, -(2 : K)⁻¹} : Finset K)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ht
  rcases ht with ⟨ht0, htm1, ht2⟩
  have htp1 : t + 1 ≠ 0 := fun h ↦ htm1 (by linear_combination h)
  have h2tp1 : 2 * t + 1 ≠ 0 := by
    by_cases h2 : (2 : K) = 0
    · simp [h2]
    · intro h
      apply ht2
      have hmul : 2 * t = -1 := by linear_combination h
      calc t = 2⁻¹ * (2 * t) := by rw [← mul_assoc, inv_mul_cancel₀ h2, one_mul]
        _ = -(2 : K)⁻¹ := by rw [hmul]; ring
  let p : Fin 12 → K := of12 1 1 1 1 1 1 t 1 1 1 1 t
  have hp : ∀ i, p i ≠ 0 := fun i ↦ by fin_cases i <;> simp [p, ht0]
  have hU1 : flaconU1 p ≠ 0 := by
    simp only [flaconU1_def, p, of12_0, of12_1, of12_2, of12_6, of12_8]
    rw [show 1 * 1 * t + 1 * 1 = t + 1 by ring]; exact htp1
  have hL2 : flaconL2 p ≠ 0 := by
    simp only [flaconL2_def, p, of12_2, of12_4, of12_5, of12_8, of12_11]
    rw [show 1 * 1 * 1 + 1 * t = t + 1 by ring]; exact htp1
  have hD1 : flaconD1 p ≠ 0 := by
    simp only [flaconD1_def, p, of12_1, of12_2, of12_3, of12_4, of12_5, of12_7, of12_8,
      of12_10, of12_11]
    rw [show 1 * t * 1 * 1 + 1 * 1 * 1 * 1 * 1 + 1 * 1 * 1 * t = 2 * t + 1 by ring]; exact h2tp1
  have hD2 : flaconD2 p ≠ 0 := by
    simp only [flaconD2_def, p, of12_0, of12_1, of12_2, of12_4, of12_5, of12_6, of12_8, of12_11]
    rw [show 1 * 1 ^ 2 * 1 * t + 1 * t * 1 + 1 * 1 * 1 * 1 = 2 * t + 1 by ring]; exact h2tp1
  have hD3 : flaconD3 p ≠ 0 := by
    simp only [flaconD3_def, p, of12_0, of12_1, of12_2, of12_3, of12_4, of12_6, of12_7, of12_8,
      of12_10]
    rw [show 1 * 1 * 1 * t * 1 + 1 * 1 * 1 * 1 * t + 1 * 1 * 1 * 1 = 2 * t + 1 by ring]; exact h2tp1
  exact ⟨p, ⟨hp, fun _ ↦ one_ne_zero, hU1, hD1, hD2, hD3⟩,
    ⟨hp, fun _ ↦ one_ne_zero, hL2, hD1, hD2, hD3⟩⟩

private noncomputable def mvFlaconU1 (K : Type*) [CommRing K] : MvPolynomial (Fin 16) K :=
  let X := MvPolynomial.X (R := K)
  X 0 * X 2 * X 6 + X 1 * X 8

private noncomputable def mvFlaconL2 (K : Type*) [CommRing K] : MvPolynomial (Fin 16) K :=
  let X := MvPolynomial.X (R := K)
  X 2 * X 5 * X 8 + X 4 * X 11

private noncomputable def mvFlaconD1 (K : Type*) [CommRing K] : MvPolynomial (Fin 16) K :=
  let X := MvPolynomial.X (R := K)
  X 1 * X 11 * X 4 * X 7 + X 1 * X 2 * X 5 * X 7 * X 8 + X 2 * X 3 * X 10 * X 11

private noncomputable def mvFlaconD2 (K : Type*) [CommRing K] : MvPolynomial (Fin 16) K :=
  let X := MvPolynomial.X (R := K)
  X 0 * X 2 ^ 2 * X 5 * X 6 + X 1 * X 11 * X 4 + X 1 * X 2 * X 5 * X 8

private noncomputable def mvFlaconD3 (K : Type*) [CommRing K] : MvPolynomial (Fin 16) K :=
  let X := MvPolynomial.X (R := K)
  X 0 * X 1 * X 4 * X 6 * X 7 + X 0 * X 2 * X 3 * X 10 * X 6 + X 1 * X 3 * X 10 * X 8

private noncomputable def flaconUpperNumCore (K : Type*) [CommRing K] :
    Fin 12 → MvPolynomial (Fin 16) K :=
  let X := MvPolynomial.X (R := K)
  let D1 := mvFlaconD1 K; let D2 := mvFlaconD2 K; let D3 := mvFlaconD3 K
  of12 (X 3) (X 1 * X 4) (X 0 * X 2 * X 5) (X 15) (X 14) (X 13)
    (X 1 * X 10 * X 11 * X 2 * X 3 * X 9) (X 15 * X 13 * X 0 * X 4 * D1)
    (X 14 * D2) (X 14 * X 1 * X 10 * X 3 ^ 2 * X 7 * X 8 * X 9 * D2)
    (X 13 * X 2 * X 4 * D3) (X 0 * X 1 * X 3 * X 6 * X 7 * X 9)

private noncomputable def flaconUpperDenCore (K : Type*) [CommRing K] :
    Fin 12 → MvPolynomial (Fin 16) K :=
  let X := MvPolynomial.X (R := K)
  let D1 := mvFlaconD1 K; let D2 := mvFlaconD2 K; let D3 := mvFlaconD3 K
  of12 (X 15 * X 13) (X 14) 1 1 1 1
    (X 15 * X 13 * D1) (X 14 * X 3 * D2)
    (X 0 * X 1 * X 2 * X 4) (X 15 * X 13 ^ 2 * X 4 * D1 * D3)
    (X 14 * X 3 * D2) (X 13 * D3)

private noncomputable def flaconLowerNumCore (K : Type*) [CommRing K] :
    Fin 12 → MvPolynomial (Fin 16) K :=
  let X := MvPolynomial.X (R := K)
  let D1 := mvFlaconD1 K; let D2 := mvFlaconD2 K; let D3 := mvFlaconD3 K
  of12 (X 3) (X 1 * X 4) (X 0 * X 2 * X 5) (X 13) (X 14 * X 12) (X 15)
    (X 1 * X 10 * X 11 * X 2 * X 3 * X 9) (X 13 * X 0 * X 4 * D1)
    (X 14 * X 12 * D2) (X 14 * X 12 * X 1 * X 10 * X 3 ^ 2 * X 7 * X 8 * X 9 * D2)
    (X 15 * X 2 * X 4 * D3) (X 0 * X 1 * X 3 * X 6 * X 7 * X 9)

private noncomputable def flaconLowerDenCore (K : Type*) [CommRing K] :
    Fin 12 → MvPolynomial (Fin 16) K :=
  let X := MvPolynomial.X (R := K)
  let D1 := mvFlaconD1 K; let D2 := mvFlaconD2 K; let D3 := mvFlaconD3 K
  of12 (X 13) (X 14 * X 12) 1 (X 15) 1 1
    (X 13 * D1) (X 14 * X 12 * X 3 * D2)
    (X 0 * X 1 * X 2 * X 4) (X 13 * X 15 * X 4 * D1 * D3)
    (X 14 * X 12 * X 3 * D2) (X 15 * D3)

private noncomputable def flaconUpperNum (K : Type*) [CommRing K] :
    Fin 24 → MvPolynomial (Fin 16) K :=
  fun i ↦ if hi : i.val < 12 then MvPolynomial.X ⟨i.val, Nat.lt_trans hi (by decide)⟩
    else flaconUpperNumCore K ⟨i.val - 12, by omega⟩

private noncomputable def flaconUpperDen (K : Type*) [CommRing K] :
    Fin 24 → MvPolynomial (Fin 16) K :=
  fun i ↦ if hi : i.val < 12 then 1 else flaconUpperDenCore K ⟨i.val - 12, by omega⟩

private noncomputable def flaconLowerNum (K : Type*) [CommRing K] :
    Fin 24 → MvPolynomial (Fin 16) K :=
  fun i ↦ if hi : i.val < 12 then MvPolynomial.X ⟨i.val, Nat.lt_trans hi (by decide)⟩
    else flaconLowerNumCore K ⟨i.val - 12, by omega⟩

private noncomputable def flaconLowerDen (K : Type*) [CommRing K] :
    Fin 24 → MvPolynomial (Fin 16) K :=
  fun i ↦ if hi : i.val < 12 then 1 else flaconLowerDenCore K ⟨i.val - 12, by omega⟩

private lemma pairFinEquiv_12_4_apply {K : Type*} (p : Fin 12 → K) (u : Fin 4 → K)
    (i : Fin 16) :
    pairFinEquiv 12 4 K (p, u) i =
      if h : i.val < 12 then p ⟨i.val, h⟩ else u ⟨i.val - 12, by omega⟩ :=
  pairFinEquiv_apply (p, u) i

private lemma pairFinEquiv_12_12_apply {K : Type*} (p z : Fin 12 → K) (i : Fin 24) :
    pairFinEquiv 12 12 K (p, z) i =
      if h : i.val < 12 then p ⟨i.val, h⟩ else z ⟨i.val - 12, by omega⟩ :=
  pairFinEquiv_apply (p, z) i

private lemma flaconOf12_eq {α : Type*} : @flaconOf12 α = @of12 α := rfl

private lemma aeval_flaconUpperDenCore_ne_zero {K : Type*} [Field K]
    {p : Fin 12 → K} {u : Fin 4 → K}
    (hp : ∀ i, p i ≠ 0) (hu : ∀ j, u j ≠ 0)
    (hD1 : flaconD1 p ≠ 0) (hD2 : flaconD2 p ≠ 0) (hD3 : flaconD3 p ≠ 0) (j : Fin 12) :
    MvPolynomial.aeval (pairFinEquiv 12 4 K (p, u)) (flaconUpperDenCore K j) ≠ 0 := by
  have hD1' : p 1 * p 11 * p 4 * p 7 + p 1 * p 2 * p 5 * p 7 * p 8 +
      p 2 * p 3 * p 10 * p 11 ≠ 0 := hD1
  have hD2' : p 0 * p 2 ^ 2 * p 5 * p 6 + p 1 * p 11 * p 4 + p 1 * p 2 * p 5 * p 8 ≠ 0 := hD2
  have hD3' : p 0 * p 1 * p 4 * p 6 * p 7 + p 0 * p 2 * p 3 * p 10 * p 6 +
      p 1 * p 3 * p 10 * p 8 ≠ 0 := hD3
  fin_cases j <;>
    simp [flaconUpperDenCore, mvFlaconD1, mvFlaconD2, mvFlaconD3,
      pairFinEquiv_12_4_apply, hp, hu, hD1', hD2', hD3']

private lemma flaconUpperClosed_eq_rat {K : Type*} [Field K] (p : Fin 12 → K) (u : Fin 4 → K)
    (j : Fin 12) :
    flaconUpperClosed p (u 0) (u 1) (u 2) (u 3) j =
      MvPolynomial.aeval (pairFinEquiv 12 4 K (p, u)) (flaconUpperNumCore K j) /
        MvPolynomial.aeval (pairFinEquiv 12 4 K (p, u)) (flaconUpperDenCore K j) := by
  fin_cases j <;>
    simp [flaconUpperClosed_def, flaconOf12_eq, flaconUpperNumCore, flaconUpperDenCore,
      mvFlaconD1, mvFlaconD2, mvFlaconD3, flaconD1_def, flaconD2_def, flaconD3_def,
      pairFinEquiv_12_4_apply]

private lemma aeval_flaconLowerDenCore_ne_zero {K : Type*} [Field K]
    {p : Fin 12 → K} {v : Fin 4 → K}
    (hp : ∀ i, p i ≠ 0) (hv : ∀ j, v j ≠ 0)
    (hD1 : flaconD1 p ≠ 0) (hD2 : flaconD2 p ≠ 0) (hD3 : flaconD3 p ≠ 0) (j : Fin 12) :
    MvPolynomial.aeval (pairFinEquiv 12 4 K (p, v)) (flaconLowerDenCore K j) ≠ 0 := by
  have hD1' : p 1 * p 11 * p 4 * p 7 + p 1 * p 2 * p 5 * p 7 * p 8 +
      p 2 * p 3 * p 10 * p 11 ≠ 0 := hD1
  have hD2' : p 0 * p 2 ^ 2 * p 5 * p 6 + p 1 * p 11 * p 4 + p 1 * p 2 * p 5 * p 8 ≠ 0 := hD2
  have hD3' : p 0 * p 1 * p 4 * p 6 * p 7 + p 0 * p 2 * p 3 * p 10 * p 6 +
      p 1 * p 3 * p 10 * p 8 ≠ 0 := hD3
  fin_cases j <;>
    simp [flaconLowerDenCore, mvFlaconD1, mvFlaconD2, mvFlaconD3,
      pairFinEquiv_12_4_apply, hp, hv, hD1', hD2', hD3']

private lemma flaconLowerClosed_eq_rat {K : Type*} [Field K] (p : Fin 12 → K) (v : Fin 4 → K)
    (j : Fin 12) :
    flaconLowerClosed p (v 0) (v 1) (v 2) (v 3) j =
      MvPolynomial.aeval (pairFinEquiv 12 4 K (p, v)) (flaconLowerNumCore K j) /
        MvPolynomial.aeval (pairFinEquiv 12 4 K (p, v)) (flaconLowerDenCore K j) := by
  fin_cases j <;>
    simp [flaconLowerClosed_def, flaconOf12_eq, flaconLowerNumCore, flaconLowerDenCore,
      mvFlaconD1, mvFlaconD2, mvFlaconD3, flaconD1_def, flaconD2_def, flaconD3_def,
      pairFinEquiv_12_4_apply]

/-- Over any infinite field `K`, the graph of `flaconCPlusOpen K` in $\mathbb{A}^{24}_K$ is
Zariski irreducible (`§10`). -/
theorem isIrreducible_affineZariski_flaconCPlusOpen (K : Type*) [Field K] [Infinite K] :
    @IsIrreducible (Fin 24 → K) (affineZariskiTopology K (Fin 24))
      (pairFinEquiv 12 12 K '' flaconCPlusOpen K) := by
  let D : Set (Fin 16 → K) := pairFinEquiv 12 4 K '' flaconUpperDom K
  have hD_open : @IsOpen (Fin 16 → K) (affineZariskiTopology K (Fin 16)) D := by
    convert isOpen_affineZariski_aeval_ne_zero
      ((∏ i : Fin 16, MvPolynomial.X i) *
        mvFlaconU1 K * mvFlaconD1 K * mvFlaconD2 K * mvFlaconD3 K) using 1
    ext w
    simp only [D, Set.mem_image, Prod.exists, Set.mem_ofPred_eq, map_mul, map_prod,
      MvPolynomial.aeval_X, mul_ne_zero_iff, Finset.prod_ne_zero_iff, Finset.mem_univ,
      forall_true_left]
    constructor
    · rintro ⟨p, u, ⟨hp, hu, hU1, hD1, hD2, hD3⟩, rfl⟩
      refine ⟨⟨⟨⟨fun i ↦ ?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
      · rw [pairFinEquiv_12_4_apply]; split_ifs
        · exact hp _
        · exact hu _
      · simpa [mvFlaconU1, flaconU1_def, pairFinEquiv_12_4_apply] using hU1
      · simpa [mvFlaconD1, flaconD1_def, pairFinEquiv_12_4_apply] using hD1
      · simpa [mvFlaconD2, flaconD2_def, pairFinEquiv_12_4_apply] using hD2
      · simpa [mvFlaconD3, flaconD3_def, pairFinEquiv_12_4_apply] using hD3
    · rintro ⟨⟨⟨⟨hw, hU1⟩, hD1⟩, hD2⟩, hD3⟩
      refine ⟨fun i ↦ w ⟨i.val, by omega⟩, fun j ↦ w ⟨12 + j.val, by omega⟩,
        ⟨fun i ↦ hw _, fun j ↦ hw _, ?_, ?_, ?_, ?_⟩, ?_⟩
      · simpa [mvFlaconU1, flaconU1_def] using hU1
      · simpa [mvFlaconD1, flaconD1_def] using hD1
      · simpa [mvFlaconD2, flaconD2_def] using hD2
      · simpa [mvFlaconD3, flaconD3_def] using hD3
      · ext i; rw [pairFinEquiv_12_4_apply]; split_ifs
        · rfl
        · exact congrArg w (Fin.ext (by dsimp; omega))
  obtain ⟨p₀, hp₀, -⟩ := exists_flacon_common_pt K
  have hD_irr : @IsIrreducible (Fin 16 → K) (affineZariskiTopology K (Fin 16)) D :=
    isIrreducible_affineZariski_open_nonempty hD_open
      ⟨pairFinEquiv 12 4 K (p₀, fun _ ↦ 1), ⟨(p₀, fun _ ↦ 1), hp₀, rfl⟩⟩
  have hQ : ∀ w ∈ D, ∀ i : Fin 24, MvPolynomial.aeval w (flaconUpperDen K i) ≠ 0 := by
    rintro _ ⟨⟨p, u⟩, ⟨hp, hu, _, hD1, hD2, hD3⟩, rfl⟩ i
    by_cases hi : i.val < 12
    · simp [flaconUpperDen, hi]
    · simp only [flaconUpperDen, hi, ↓reduceDIte]
      exact aeval_flaconUpperDenCore_ne_zero hp hu hD1 hD2 hD3 ⟨i.val - 12, by omega⟩
  have himg : pairFinEquiv 12 12 K '' flaconCPlusOpen K =
      (fun w i ↦ MvPolynomial.aeval w (flaconUpperNum K i) /
        MvPolynomial.aeval w (flaconUpperDen K i)) '' D := by
    have hpt : ∀ p u, (p, u) ∈ flaconUpperDom K →
        pairFinEquiv 12 12 K (p, flaconUpper p (u 0) (u 1) (u 2) (u 3)) =
          fun i ↦ MvPolynomial.aeval (pairFinEquiv 12 4 K (p, u)) (flaconUpperNum K i) /
            MvPolynomial.aeval (pairFinEquiv 12 4 K (p, u)) (flaconUpperDen K i) := by
      rintro p u ⟨hp, hu, hU1, hD1, hD2, hD3⟩
      rw [flaconUpper_eq_flaconUpperClosed (hp 0) (hp 1) (hp 2) (hp 3) (hp 4)
        (hu 0) (hu 1) (hu 2) (hu 3) hU1 hD1 hD2 hD3]
      ext i
      by_cases hi : i.val < 12
      · simp [pairFinEquiv_12_12_apply, pairFinEquiv_12_4_apply,
          flaconUpperNum, flaconUpperDen, hi]
      · simp only [pairFinEquiv_12_12_apply, hi, ↓reduceDIte, flaconUpperNum, flaconUpperDen]
        exact flaconUpperClosed_eq_rat p u ⟨i.val - 12, by omega⟩
    ext z
    constructor
    · rintro ⟨⟨p, z'⟩, hmem, rfl⟩
      obtain ⟨u, hu, rfl⟩ := mem_flaconCPlusOpen_iff.mp hmem
      exact ⟨pairFinEquiv 12 4 K (p, u), ⟨(p, u), hu, rfl⟩, (hpt p u hu).symm⟩
    · rintro ⟨_, ⟨⟨p, u⟩, hu, rfl⟩, rfl⟩
      exact ⟨(p, flaconUpper p (u 0) (u 1) (u 2) (u 3)),
        mem_flaconCPlusOpen_iff.mpr ⟨u, hu, rfl⟩, hpt p u hu⟩
  rw [himg]
  exact isIrreducible_affineZariski_image_rat (flaconUpperNum K) (flaconUpperDen K) hD_irr hQ

/-- Over any infinite field `K`, the graph of `flaconCMinusOpen K` in $\mathbb{A}^{24}_K$ is
Zariski irreducible (`§10`). -/
theorem isIrreducible_affineZariski_flaconCMinusOpen (K : Type*) [Field K] [Infinite K] :
    @IsIrreducible (Fin 24 → K) (affineZariskiTopology K (Fin 24))
      (pairFinEquiv 12 12 K '' flaconCMinusOpen K) := by
  let D : Set (Fin 16 → K) := pairFinEquiv 12 4 K '' flaconLowerDom K
  have hD_open : @IsOpen (Fin 16 → K) (affineZariskiTopology K (Fin 16)) D := by
    convert isOpen_affineZariski_aeval_ne_zero
      ((∏ i : Fin 16, MvPolynomial.X i) *
        mvFlaconL2 K * mvFlaconD1 K * mvFlaconD2 K * mvFlaconD3 K) using 1
    ext w
    simp only [D, Set.mem_image, Prod.exists, Set.mem_ofPred_eq, map_mul, map_prod,
      MvPolynomial.aeval_X, mul_ne_zero_iff, Finset.prod_ne_zero_iff, Finset.mem_univ,
      forall_true_left]
    constructor
    · rintro ⟨p, v, ⟨hp, hv, hL2, hD1, hD2, hD3⟩, rfl⟩
      refine ⟨⟨⟨⟨fun i ↦ ?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
      · rw [pairFinEquiv_12_4_apply]; split_ifs
        · exact hp _
        · exact hv _
      · simpa [mvFlaconL2, flaconL2_def, pairFinEquiv_12_4_apply] using hL2
      · simpa [mvFlaconD1, flaconD1_def, pairFinEquiv_12_4_apply] using hD1
      · simpa [mvFlaconD2, flaconD2_def, pairFinEquiv_12_4_apply] using hD2
      · simpa [mvFlaconD3, flaconD3_def, pairFinEquiv_12_4_apply] using hD3
    · rintro ⟨⟨⟨⟨hw, hL2⟩, hD1⟩, hD2⟩, hD3⟩
      refine ⟨fun i ↦ w ⟨i.val, by omega⟩, fun j ↦ w ⟨12 + j.val, by omega⟩,
        ⟨fun i ↦ hw _, fun j ↦ hw _, ?_, ?_, ?_, ?_⟩, ?_⟩
      · simpa [mvFlaconL2, flaconL2_def] using hL2
      · simpa [mvFlaconD1, flaconD1_def] using hD1
      · simpa [mvFlaconD2, flaconD2_def] using hD2
      · simpa [mvFlaconD3, flaconD3_def] using hD3
      · ext i; rw [pairFinEquiv_12_4_apply]; split_ifs
        · rfl
        · exact congrArg w (Fin.ext (by dsimp; omega))
  obtain ⟨p₀, -, hp₀⟩ := exists_flacon_common_pt K
  have hD_irr : @IsIrreducible (Fin 16 → K) (affineZariskiTopology K (Fin 16)) D :=
    isIrreducible_affineZariski_open_nonempty hD_open
      ⟨pairFinEquiv 12 4 K (p₀, fun _ ↦ 1), ⟨(p₀, fun _ ↦ 1), hp₀, rfl⟩⟩
  have hQ : ∀ w ∈ D, ∀ i : Fin 24, MvPolynomial.aeval w (flaconLowerDen K i) ≠ 0 := by
    rintro _ ⟨⟨p, v⟩, ⟨hp, hv, _, hD1, hD2, hD3⟩, rfl⟩ i
    by_cases hi : i.val < 12
    · simp [flaconLowerDen, hi]
    · simp only [flaconLowerDen, hi, ↓reduceDIte]
      exact aeval_flaconLowerDenCore_ne_zero hp hv hD1 hD2 hD3 ⟨i.val - 12, by omega⟩
  have himg : pairFinEquiv 12 12 K '' flaconCMinusOpen K =
      (fun w i ↦ MvPolynomial.aeval w (flaconLowerNum K i) /
        MvPolynomial.aeval w (flaconLowerDen K i)) '' D := by
    have hpt : ∀ p v, (p, v) ∈ flaconLowerDom K →
        pairFinEquiv 12 12 K (p, flaconLower p (v 0) (v 1) (v 2) (v 3)) =
          fun i ↦ MvPolynomial.aeval (pairFinEquiv 12 4 K (p, v)) (flaconLowerNum K i) /
            MvPolynomial.aeval (pairFinEquiv 12 4 K (p, v)) (flaconLowerDen K i) := by
      rintro p v ⟨hp, hv, hL2, hD1, hD2, hD3⟩
      rw [flaconLower_eq_flaconLowerClosed (hp 0) (hp 1) (hp 2) (hp 3) (hp 4)
        (hv 0) (hv 1) (hv 2) (hv 3) hL2 hD1 hD2 hD3]
      ext i
      by_cases hi : i.val < 12
      · simp [pairFinEquiv_12_12_apply, pairFinEquiv_12_4_apply,
          flaconLowerNum, flaconLowerDen, hi]
      · simp only [pairFinEquiv_12_12_apply, hi, ↓reduceDIte, flaconLowerNum, flaconLowerDen]
        exact flaconLowerClosed_eq_rat p v ⟨i.val - 12, by omega⟩
    ext z
    constructor
    · rintro ⟨⟨p, z'⟩, hmem, rfl⟩
      obtain ⟨v, hv, rfl⟩ := mem_flaconCMinusOpen_iff.mp hmem
      exact ⟨pairFinEquiv 12 4 K (p, v), ⟨(p, v), hv, rfl⟩, (hpt p v hv).symm⟩
    · rintro ⟨_, ⟨⟨p, v⟩, hv, rfl⟩, rfl⟩
      exact ⟨(p, flaconLower p (v 0) (v 1) (v 2) (v 3)),
        mem_flaconCMinusOpen_iff.mpr ⟨v, hv, rfl⟩, hpt p v hv⟩
  rw [himg]
  exact isIrreducible_affineZariski_image_rat (flaconLowerNum K) (flaconLowerDen K) hD_irr hQ

/-- **Main Theorem (`§10`, `L2998–3058`)**: Over any infinite field `K`, the upper path
`flaconCPlusOpen K` and the lower path `flaconCMinusOpen K` coincide birationally
(`BirationalEq`) in $\mathbb{A}^{24}_K = \mathbb{A}^{12}_K \times \mathbb{A}^{12}_K$. -/
theorem flacon_sonnet12_birationalEq (K : Type*) [Field K] [Infinite K] :
    BirationalEq K (pairFinEquiv 12 12 K '' flaconCPlusOpen K)
      (pairFinEquiv 12 12 K '' flaconCMinusOpen K) := by
  let S₁ := pairFinEquiv 12 12 K '' flaconCPlusOpen K
  let S₂ := pairFinEquiv 12 12 K '' flaconCMinusOpen K
  let X := MvPolynomial.X (R := K) (σ := Fin 24)
  let U1 : MvPolynomial (Fin 24) K := X 0 * X 2 * X 6 + X 1 * X 8
  let L2 : MvPolynomial (Fin 24) K := X 2 * X 5 * X 8 + X 4 * X 11
  let D1 : MvPolynomial (Fin 24) K :=
    X 1 * X 11 * X 4 * X 7 + X 1 * X 2 * X 5 * X 7 * X 8 + X 2 * X 3 * X 10 * X 11
  let D2 : MvPolynomial (Fin 24) K :=
    X 0 * X 2 ^ 2 * X 5 * X 6 + X 1 * X 11 * X 4 + X 1 * X 2 * X 5 * X 8
  let D3 : MvPolynomial (Fin 24) K :=
    X 0 * X 1 * X 4 * X 6 * X 7 + X 0 * X 2 * X 3 * X 10 * X 6 + X 1 * X 3 * X 10 * X 8
  let W : Set (Fin 24 → K) :=
    {w | (∀ i : Fin 12, w ⟨i.val, by omega⟩ ≠ 0) ∧
      flaconU1 (fun i ↦ w ⟨i.val, by omega⟩) ≠ 0 ∧
      flaconL2 (fun i ↦ w ⟨i.val, by omega⟩) ≠ 0 ∧
      flaconD1 (fun i ↦ w ⟨i.val, by omega⟩) ≠ 0 ∧
      flaconD2 (fun i ↦ w ⟨i.val, by omega⟩) ≠ 0 ∧
      flaconD3 (fun i ↦ w ⟨i.val, by omega⟩) ≠ 0}
  have hW_open : @IsOpen (Fin 24 → K) (affineZariskiTopology K (Fin 24)) W := by
    convert isOpen_affineZariski_aeval_ne_zero
      ((∏ i : Fin 12, X ⟨i.val, by omega⟩) * U1 * L2 * D1 * D2 * D3) using 1
    ext w
    simp [W, X, U1, L2, D1, D2, D3, flaconU1_def, flaconL2_def, flaconD1_def, flaconD2_def,
      flaconD3_def, Finset.prod_ne_zero_iff, and_assoc]
  have heq : S₁ ∩ W = S₂ ∩ W := by
    ext w
    constructor
    · rintro ⟨⟨⟨p, z⟩, hmem, rfl⟩, hwW⟩
      obtain ⟨u, hu, rfl⟩ := mem_flaconCPlusOpen_iff.mp hmem
      have hL2 : flaconL2 p ≠ 0 := by simpa [W, pairFinEquiv_12_12_apply] using hwW.2.2.1
      obtain ⟨hv, hlow⟩ := flaconLower_upperToLower hu hL2
      refine ⟨⟨(p, flaconLower p (flaconUpperToLower u 0) (flaconUpperToLower u 1)
          (flaconUpperToLower u 2) (flaconUpperToLower u 3)),
        mem_flaconCMinusOpen_iff.mpr ⟨flaconUpperToLower u, hv, rfl⟩, ?_⟩, hwW⟩
      rw [hlow]
    · rintro ⟨⟨⟨p, z⟩, hmem, rfl⟩, hwW⟩
      obtain ⟨v, hv, rfl⟩ := mem_flaconCMinusOpen_iff.mp hmem
      have hU1 : flaconU1 p ≠ 0 := by simpa [W, pairFinEquiv_12_12_apply] using hwW.2.1
      obtain ⟨hu, hup⟩ := flaconUpper_lowerToUpper hv hU1
      refine ⟨⟨(p, flaconUpper p (flaconLowerToUpper v 0) (flaconLowerToUpper v 1)
          (flaconLowerToUpper v 2) (flaconLowerToUpper v 3)),
        mem_flaconCPlusOpen_iff.mpr ⟨flaconLowerToUpper v, hu, rfl⟩, ?_⟩, hwW⟩
      rw [hup]
  obtain ⟨p₀, hp₀1, hp₀2⟩ := exists_flacon_common_pt K
  have hne1 : (S₁ ∩ W).Nonempty := by
    refine ⟨pairFinEquiv 12 12 K (p₀, flaconUpper p₀ 1 1 1 1),
      ⟨(p₀, flaconUpper p₀ 1 1 1 1),
        mem_flaconCPlusOpen_iff.mpr ⟨fun _ ↦ 1, hp₀1, rfl⟩, rfl⟩, ?_⟩
    refine ⟨fun i ↦ ?_, hp₀1.2.2.1, hp₀2.2.2.1, hp₀1.2.2.2.1, hp₀1.2.2.2.2.1, hp₀1.2.2.2.2.2⟩
    simpa [pairFinEquiv_12_12_apply] using hp₀1.1 i
  exact ⟨W, hW_open, heq,
    isIrreducible_affineZariski_subset_zariskiClosure_inter_of_isOpen
      (isIrreducible_affineZariski_flaconCPlusOpen K) hW_open hne1,
    isIrreducible_affineZariski_subset_zariskiClosure_inter_of_isOpen
      (isIrreducible_affineZariski_flaconCMinusOpen K) hW_open (heq ▸ hne1)⟩

/-- The composite swap correspondence `flaconL5L2 K` is a good affine correspondence. -/
theorem isGoodAffineCorr_flaconL5L2 (K : Type*) [Field K] :
    IsGoodAffineCorr K (flaconL5L2 K) := by
  have h1 : flaconL12 K 1 = {p : (Fin 12 → K) × (Fin 12 → K) | p.2 = p.1 ∘ flaconSwapEquiv 1} := by
    ext ⟨x, y⟩; simp only [flaconL12_def, Set.mem_ofPred_eq]
    have hc : flaconSwap 1 x = x ∘ flaconSwapEquiv 1 := by ext j; fin_cases j <;> rfl
    rw [hc]
  have h4 : flaconL12 K 4 = {p : (Fin 12 → K) × (Fin 12 → K) | p.2 = p.1 ∘ flaconSwapEquiv 4} := by
    ext ⟨x, y⟩; simp only [flaconL12_def, Set.mem_ofPred_eq]
    have hc : flaconSwap 4 x = x ∘ flaconSwapEquiv 4 := by ext j; fin_cases j <;> rfl
    rw [hc]
  rw [flaconL5L2_def, h4]
  exact isGoodAffineCorr_corrComp_equiv_left (flaconSwapEquiv 4)
    (h1 ▸ isGoodAffineCorr_of_equiv (flaconSwapEquiv 1))

/-- The composite swap correspondence `flaconL1L4 K` is a good affine correspondence. -/
theorem isGoodAffineCorr_flaconL1L4 (K : Type*) [Field K] :
    IsGoodAffineCorr K (flaconL1L4 K) := by
  have h0 : flaconL12 K 0 = {p : (Fin 12 → K) × (Fin 12 → K) | p.2 = p.1 ∘ flaconSwapEquiv 0} := by
    ext ⟨x, y⟩; simp only [flaconL12_def, Set.mem_ofPred_eq]
    have hc : flaconSwap 0 x = x ∘ flaconSwapEquiv 0 := by ext j; fin_cases j <;> rfl
    rw [hc]
  have h3 : flaconL12 K 3 = {p : (Fin 12 → K) × (Fin 12 → K) | p.2 = p.1 ∘ flaconSwapEquiv 3} := by
    ext ⟨x, y⟩; simp only [flaconL12_def, Set.mem_ofPred_eq]
    have hc : flaconSwap 3 x = x ∘ flaconSwapEquiv 3 := by ext j; fin_cases j <;> rfl
    rw [hc]
  rw [flaconL1L4_def, h0]
  exact isGoodAffineCorr_corrComp_equiv_left (flaconSwapEquiv 0)
    (h3 ▸ isGoodAffineCorr_of_equiv (flaconSwapEquiv 3))

private noncomputable def flaconBackA {K : Type*} [Field K] (z : Fin 12 → K) : K :=
  z 1 * z 11 * z 4 * z 7 + z 1 * z 3 * z 5 * z 7 * z 9 + z 10 * z 11 * z 2 * z 3

private noncomputable def flaconBackB {K : Type*} [Field K] (z : Fin 12 → K) : K :=
  z 0 * z 3 ^ 2 * z 5 * z 6 + z 1 * z 11 * z 4 + z 1 * z 3 * z 5 * z 9

private noncomputable def flaconBackC {K : Type*} [Field K] (z : Fin 12 → K) : K :=
  z 0 * z 1 * z 4 * z 6 * z 7 + z 0 * z 10 * z 2 * z 3 * z 6 + z 1 * z 10 * z 2 * z 9

private noncomputable def flaconBackX {K : Type*} [Field K] (z : Fin 12 → K) : Fin 12 → K :=
  let A := flaconBackA z
  let B := flaconBackB z
  let C := flaconBackC z
  of12 (z 2) (z 1 * z 4) 1 (z 0 * z 3 * z 5) 1 1
    (z 1 * z 10 * z 11 * z 2 * z 3 * z 8 / A)
    (z 0 * z 4 * A / (z 2 * B))
    (z 1 * z 10 * z 2 ^ 2 * z 7 * z 8 * z 9 * B / (z 4 * A * C))
    (B / (z 0 * z 1 * z 3 * z 4))
    (z 3 * z 4 * C / (z 2 * B))
    (z 0 * z 1 * z 2 * z 6 * z 7 * z 8 / C)

private def flaconBackU {K : Type*} (z : Fin 12 → K) : Fin 4 → K :=
  ![z 4, z 5, z 4, z 3]

private lemma flaconUpper_flaconBack {K : Type*} [Field K] {z : Fin 12 → K}
    (hz : ∀ i, z i ≠ 0)
    (hA : flaconBackA z ≠ 0) (hB : flaconBackB z ≠ 0) (hC : flaconBackC z ≠ 0)
    (hU1 : z 0 * z 3 * z 6 + z 1 * z 9 ≠ 0) (hL2 : z 11 * z 4 + z 3 * z 5 * z 9 ≠ 0) :
    (flaconBackX z, flaconBackU z) ∈ flaconUpperDom K ∧
      flaconL2 (flaconBackX z) ≠ 0 ∧
      flaconUpper (flaconBackX z) (flaconBackU z 0) (flaconBackU z 1)
        (flaconBackU z 2) (flaconBackU z 3) = z := by
  have z0 := hz 0; have z1 := hz 1; have z2 := hz 2; have z3 := hz 3
  have z4 := hz 4; have z5 := hz 5; have z6 := hz 6; have z7 := hz 7
  have z8 := hz 8; have z9 := hz 9; have z10 := hz 10; have z11 := hz 11
  have hx : ∀ i, flaconBackX z i ≠ 0 := by
    intro i
    fin_cases i <;> simp only [flaconBackX, of12, div_eq_mul_inv] <;>
      repeat' first | apply mul_ne_zero | apply inv_ne_zero | apply pow_ne_zero |
        exact one_ne_zero | assumption
  have hu : ∀ j, flaconBackU z j ≠ 0 := fun j ↦ by
    fin_cases j <;> simp only [flaconBackU] <;> first | exact z4 | exact z5 | exact z3
  have hU1_eq : flaconU1 (flaconBackX z) =
      z 1 * z 10 * z 2 ^ 2 * z 8 * (z 0 * z 3 * z 6 + z 1 * z 9) / flaconBackC z := by
    simp only [flaconU1_def, flaconBackX, of12_0, of12_1, of12_2, of12_6, of12_8]
    field_simp; dsimp only [flaconBackA, flaconBackB, flaconBackC]; ring
  have hL2_eq : flaconL2 (flaconBackX z) =
      z 1 * z 2 * z 7 * z 8 * (z 11 * z 4 + z 3 * z 5 * z 9) / (z 4 * flaconBackA z) := by
    simp only [flaconL2_def, flaconBackX, of12_2, of12_4, of12_5, of12_8, of12_11]
    field_simp; dsimp only [flaconBackA, flaconBackB, flaconBackC]; ring
  have hD1_eq : flaconD1 (flaconBackX z) = z 0 * z 1 * z 4 * z 7 * z 8 := by
    simp only [flaconD1_def, flaconBackX, of12_1, of12_2, of12_3, of12_4, of12_5, of12_7,
      of12_8, of12_10, of12_11]
    field_simp; dsimp only [flaconBackA, flaconBackB, flaconBackC]; ring
  have hD2_eq : flaconD2 (flaconBackX z) = z 1 * z 2 * z 8 := by
    simp only [flaconD2_def, flaconBackX, of12_0, of12_1, of12_2, of12_4, of12_5, of12_6,
      of12_8, of12_11]
    field_simp; dsimp only [flaconBackA, flaconBackB, flaconBackC]; ring
  have hD3_eq : flaconD3 (flaconBackX z) = z 0 * z 1 * z 10 * z 2 * z 3 * z 4 * z 8 := by
    simp only [flaconD3_def, flaconBackX, of12_0, of12_1, of12_2, of12_3, of12_4, of12_6,
      of12_7, of12_8, of12_10]
    field_simp; dsimp only [flaconBackA, flaconBackB, flaconBackC]; ring
  have hpU1 : flaconU1 (flaconBackX z) ≠ 0 := by
    rw [hU1_eq]
    exact div_ne_zero
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero z1 z10) (pow_ne_zero 2 z2)) z8) hU1)
      hC
  have hpL2 : flaconL2 (flaconBackX z) ≠ 0 := by
    rw [hL2_eq]
    exact div_ne_zero
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero z1 z2) z7) z8) hL2)
      (mul_ne_zero z4 hA)
  have hpD1 : flaconD1 (flaconBackX z) ≠ 0 := by
    rw [hD1_eq]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero z0 z1) z4) z7) z8
  have hpD2 : flaconD2 (flaconBackX z) ≠ 0 := by
    rw [hD2_eq]; exact mul_ne_zero (mul_ne_zero z1 z2) z8
  have hpD3 : flaconD3 (flaconBackX z) ≠ 0 := by
    rw [hD3_eq]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (mul_ne_zero z0 z1) z10) z2) z3) z4) z8
  refine ⟨⟨hx, hu, hpU1, hpD1, hpD2, hpD3⟩, hpL2, ?_⟩
  rw [flaconUpper_eq_flaconUpperClosed (hx 0) (hx 1) (hx 2) (hx 3) (hx 4)
    (hu 0) (hu 1) (hu 2) (hu 3) hpU1 hpD1 hpD2 hpD3]
  rw [flaconUpperClosed_def, flaconOf12_eq, hD1_eq, hD2_eq, hD3_eq]
  ext i
  fin_cases i <;>
    simp only [flaconBackX, flaconBackU, of12_0, of12_1, of12_2, of12_3, of12_4, of12_5, of12_6,
      of12_7, of12_8, of12_9, of12_10, of12_11, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Fin.isValue, Fin.reduceFinMk] <;>
    field_simp

private lemma isGoodAffineCorr_flacon_both (K : Type*) [Field K] [Infinite K] :
    IsGoodAffineCorr K (flaconCPlusOpen K) ∧ IsGoodAffineCorr K (flaconCMinusOpen K) := by
  let X := MvPolynomial.X (R := K) (σ := Fin 12)
  let U : Set (Fin 12 → K) :=
    {p | (∀ i, p i ≠ 0) ∧ flaconU1 p ≠ 0 ∧ flaconL2 p ≠ 0 ∧
      flaconD1 p ≠ 0 ∧ flaconD2 p ≠ 0 ∧ flaconD3 p ≠ 0}
  have hU_open : @IsOpen (Fin 12 → K) (affineZariskiTopology K (Fin 12)) U := by
    let U1 := X 0 * X 2 * X 6 + X 1 * X 8
    let L2 := X 2 * X 5 * X 8 + X 4 * X 11
    let D1 := X 1 * X 11 * X 4 * X 7 + X 1 * X 2 * X 5 * X 7 * X 8 + X 2 * X 3 * X 10 * X 11
    let D2 := X 0 * X 2 ^ 2 * X 5 * X 6 + X 1 * X 11 * X 4 + X 1 * X 2 * X 5 * X 8
    let D3 := X 0 * X 1 * X 4 * X 6 * X 7 + X 0 * X 2 * X 3 * X 10 * X 6 + X 1 * X 3 * X 10 * X 8
    convert isOpen_affineZariski_aeval_ne_zero ((∏ i : Fin 12, X i) * U1 * L2 * D1 * D2 * D3)
      using 1
    ext p
    simp [U, X, U1, L2, D1, D2, D3, flaconU1_def, flaconL2_def, flaconD1_def, flaconD2_def,
      flaconD3_def, Finset.prod_ne_zero_iff, and_assoc]
  obtain ⟨p₀, hp₀1, hp₀2⟩ := exists_flacon_common_pt K
  have hU_ne : U.Nonempty :=
    ⟨p₀, hp₀1.1, hp₀1.2.2.1, hp₀2.2.2.1, hp₀1.2.2.2.1, hp₀1.2.2.2.2.1, hp₀1.2.2.2.2.2⟩
  let Q1 : MvPolynomial (Fin 12) K :=
    X 1 * X 11 * X 4 * X 7 + X 1 * X 3 * X 5 * X 7 * X 9 + X 10 * X 11 * X 2 * X 3
  let Q2 : MvPolynomial (Fin 12) K :=
    X 0 * X 3 ^ 2 * X 5 * X 6 + X 1 * X 11 * X 4 + X 1 * X 3 * X 5 * X 9
  let Q3 : MvPolynomial (Fin 12) K :=
    X 0 * X 1 * X 4 * X 6 * X 7 + X 0 * X 10 * X 2 * X 3 * X 6 + X 1 * X 10 * X 2 * X 9
  let Q4 : MvPolynomial (Fin 12) K := X 0 * X 3 * X 6 + X 1 * X 9
  let Q5 : MvPolynomial (Fin 12) K := X 11 * X 4 + X 3 * X 5 * X 9
  let V : Set (Fin 12 → K) :=
    {z | (∀ i, z i ≠ 0) ∧ MvPolynomial.aeval z Q1 ≠ 0 ∧ MvPolynomial.aeval z Q2 ≠ 0 ∧
      MvPolynomial.aeval z Q3 ≠ 0 ∧ MvPolynomial.aeval z Q4 ≠ 0 ∧ MvPolynomial.aeval z Q5 ≠ 0}
  have hV_open : @IsOpen (Fin 12 → K) (affineZariskiTopology K (Fin 12)) V := by
    convert isOpen_affineZariski_aeval_ne_zero ((∏ i : Fin 12, X i) * Q1 * Q2 * Q3 * Q4 * Q5)
      using 1
    ext z; simp [V, X, Finset.prod_ne_zero_iff, and_assoc]
  obtain ⟨t, ht⟩ := by
    classical
    exact Infinite.exists_notMem_finset ({0, -1, -(2 : K)⁻¹} : Finset K)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ht
  rcases ht with ⟨ht0, htm1, ht2⟩
  have htp1 : t + 1 ≠ 0 := fun h ↦ htm1 (by linear_combination h)
  have h2tp1 : 2 * t + 1 ≠ 0 := by
    by_cases h2 : (2 : K) = 0
    · simp [h2]
    · intro h
      apply ht2
      have hmul : 2 * t = -1 := by linear_combination h
      calc t = 2⁻¹ * (2 * t) := by rw [← mul_assoc, inv_mul_cancel₀ h2, one_mul]
        _ = -(2 : K)⁻¹ := by rw [hmul]; ring
  let z₀ : Fin 12 → K := of12 t 1 1 1 1 t 1 1 1 1 1 (t ^ 2)
  have hV_ne : V.Nonempty := by
    refine ⟨z₀, fun i ↦ by fin_cases i <;> simp [z₀, ht0], ?_, ?_, ?_, ?_, ?_⟩
    · have hQ1 : MvPolynomial.aeval z₀ Q1 = t * (2 * t + 1) := by
        simp [Q1, X, z₀]; ring
      rw [hQ1]; exact mul_ne_zero ht0 h2tp1
    · have hQ2 : MvPolynomial.aeval z₀ Q2 = t * (2 * t + 1) := by
        simp [Q2, X, z₀]; ring
      rw [hQ2]; exact mul_ne_zero ht0 h2tp1
    · have hQ3 : MvPolynomial.aeval z₀ Q3 = 2 * t + 1 := by
        simp [Q3, X, z₀]; ring
      rw [hQ3]; exact h2tp1
    · have hQ4 : MvPolynomial.aeval z₀ Q4 = t + 1 := by simp [Q4, X, z₀]
      rw [hQ4]; exact htp1
    · have hQ5 : MvPolynomial.aeval z₀ Q5 = t * (t + 1) := by simp [Q5, X, z₀]; ring
      rw [hQ5]; exact mul_ne_zero ht0 htp1
  have hV_sub : ∀ z ∈ V, (flaconBackX z, z) ∈ flaconCPlusOpen K ∧
      (flaconBackX z, z) ∈ flaconCMinusOpen K := by
    rintro z ⟨hz, hq1, hq2, hq3, hq4, hq5⟩
    have hA : flaconBackA z ≠ 0 := by simpa [flaconBackA, Q1, X] using hq1
    have hB : flaconBackB z ≠ 0 := by simpa [flaconBackB, Q2, X] using hq2
    have hC : flaconBackC z ≠ 0 := by simpa [flaconBackC, Q3, X] using hq3
    have hU1 : z 0 * z 3 * z 6 + z 1 * z 9 ≠ 0 := by simpa [Q4, X] using hq4
    have hL2 : z 11 * z 4 + z 3 * z 5 * z 9 ≠ 0 := by simpa [Q5, X] using hq5
    obtain ⟨hu, hL2p, hup⟩ := flaconUpper_flaconBack hz hA hB hC hU1 hL2
    obtain ⟨hv, hlow⟩ := flaconLower_upperToLower hu hL2p
    refine ⟨mem_flaconCPlusOpen_iff.mpr ⟨flaconBackU z, hu, hup.symm⟩,
      mem_flaconCMinusOpen_iff.mpr ⟨flaconUpperToLower (flaconBackU z), hv, ?_⟩⟩
    exact (hlow.trans hup).symm
  refine ⟨⟨⟨U, hU_open, hU_ne, fun p hp ↦
        ⟨(p, flaconUpper p 1 1 1 1),
          mem_flaconCPlusOpen_iff.mpr ⟨fun _ ↦ 1,
            ⟨hp.1, fun _ ↦ one_ne_zero, hp.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2⟩, rfl⟩,
          rfl⟩⟩,
      ⟨V, hV_open, hV_ne, fun z hz ↦ ⟨(flaconBackX z, z), (hV_sub z hz).1, rfl⟩⟩⟩,
    ⟨⟨U, hU_open, hU_ne, fun p hp ↦
        ⟨(p, flaconLower p 1 1 1 1),
          mem_flaconCMinusOpen_iff.mpr ⟨fun _ ↦ 1,
            ⟨hp.1, fun _ ↦ one_ne_zero, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2⟩, rfl⟩,
          rfl⟩⟩,
      ⟨V, hV_open, hV_ne, fun z hz ↦ ⟨(flaconBackX z, z), (hV_sub z hz).2, rfl⟩⟩⟩⟩

/-- Over any infinite field `K`, `flaconCPlusOpen K` is a good affine correspondence. -/
theorem isGoodAffineCorr_flaconCPlusOpen (K : Type*) [Field K] [Infinite K] :
    IsGoodAffineCorr K (flaconCPlusOpen K) :=
  (isGoodAffineCorr_flacon_both K).1

/-- Over any infinite field `K`, `flaconCMinusOpen K` is a good affine correspondence. -/
theorem isGoodAffineCorr_flaconCMinusOpen (K : Type*) [Field K] [Infinite K] :
    IsGoodAffineCorr K (flaconCMinusOpen K) :=
  (isGoodAffineCorr_flacon_both K).2

end FlaconSonnet

end Papers.arxiv_2601_18039
