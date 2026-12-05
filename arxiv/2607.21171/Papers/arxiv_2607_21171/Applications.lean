module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ayon Roy, Anupam Singh, "Surjectivity of
   Engel Maps over trace zero matrices in $\mathrm{M}_2(\mathcal{O})$", arXiv:2607.21171,
   https://arxiv.org/abs/2607.21171. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.RingTheory.PowerSeries.Inverse
public import Papers.arxiv_2607_21171.FieldSurjectivity
public import Papers.arxiv_2607_21171.Surjectivity
public import TauCeti.RingTheory.PowerSeries.AdicComplete

import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import Mathlib.RingTheory.ZMod.LocalRing
import Mathlib.Tactic.FinCases
import TauCeti.RingTheory.AdicCompletion.Nilpotent

/-!
# Unconditional Surjectivity and Intended-Domain Applications

This module combines the lifting theorems (`Surjectivity.lean`) with the unconditional field
surjectivity theorem (`FieldSurjectivity.lean`) to prove unconditional surjectivity of the
$(m+1)$-th Engel map over every complete local principal ideal ring whose residue field has
characteristic $\neq 2$, and instantiates the results on the finite Artinian local ring
$\mathbb{Z}/9\mathbb{Z}$ and formal power series rings $k\llbracket X \rrbracket$ (in
particular $\mathbb{Q}\llbracket X \rrbracket$), all under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2607_21171.theorem_th1_unconditional`,
  `Papers.arxiv_2607_21171.corollary_largeenough`: unconditional image equality and
  surjectivity on $\mathfrak{sl}_2^\circ(\mathcal{O})$ for every $m \ge 1$.
- `Papers.arxiv_2607_21171.isAdicComplete_of_maximalIdeal_pow_eq_bot`: adic completeness when
  the maximal ideal is nilpotent.
- `Papers.arxiv_2607_21171.isAdicComplete_zmod9`,
  `Papers.arxiv_2607_21171.surjective_slEngelMap_zmod9`,
  `Papers.arxiv_2607_21171.range_engelMap_zmod9_eq_sl`: surjectivity and concrete non-degenerate
  witnesses over $\mathbb{Z}/9\mathbb{Z}$.
- `Papers.arxiv_2607_21171.neZero_two_residueField_powerSeries`,
  `Papers.arxiv_2607_21171.surjective_slEngelMap_powerSeries`,
  `Papers.arxiv_2607_21171.surjective_slEngelMap_powerSeries_rat`,
  `Papers.arxiv_2607_21171.range_engelMap_powerSeries_rat_eq_sl`: surjectivity and concrete
  witness over $k\llbracket X \rrbracket$ and $\mathbb{Q}\llbracket X \rrbracket$.

## Source correspondence

- Section 4 (`surj.tex`, `arXiv:2607.21171`):
  - Theorem  (lines 42–58): `theorem_th1_unconditional`.
  - Corollary  (lines 101–103): `corollary_largeenough`, removing the
    residue-field cardinality assumption via `surjective_slEngelMap_field`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_21171

open Matrix LieAlgebra.SpecialLinear

/-! ### Unconditional Theorem 4.4 and Corollary 4.7 -/

section Unconditional

/-- Unconditional Theorem : over any complete local PIR $\mathcal{O}$ with residue
field of characteristic $\neq 2$ and for every $m \ge 1$,
$\mathrm{Im}(e_{m+1}^{\mathcal{O}}) = \mathfrak{sl}_2^\circ(\mathcal{O})$ in
$\mathrm{M}_2(\mathcal{O})$. -/
theorem theorem_th1_unconditional {O : Type*} [CommRing O] [IsLocalRing O]
    [IsPrincipalIdealRing O] [IsAdicComplete (IsLocalRing.maximalIdeal O) O]
    [NeZero (2 : IsLocalRing.ResidueField O)] {m : ℕ} (hm : 1 ≤ m) :
    Set.range (fun p : Matrix (Fin 2) (Fin 2) O × Matrix (Fin 2) (Fin 2) O =>
        engelMap (m + 1) p.1 p.2) =
      (sl (Fin 2) O : Set (Matrix (Fin 2) (Fin 2) O)) :=
  (theorem_th1 hm).mpr (range_engelMap_field_eq_sl m)

/-- Unconditional Corollary : over any complete local PIR $\mathcal{O}$ with
residue field of characteristic $\neq 2$ and for every $m \ge 1$, the restricted Engel map
$e_{m+1}^{\mathcal{O}} \colon \mathfrak{sl}_2^\circ(\mathcal{O})^2 \to
\mathfrak{sl}_2^\circ(\mathcal{O})$ is surjective. -/
theorem corollary_largeenough {O : Type*} [CommRing O] [IsLocalRing O]
    [IsPrincipalIdealRing O] [IsAdicComplete (IsLocalRing.maximalIdeal O) O]
    [NeZero (2 : IsLocalRing.ResidueField O)] {m : ℕ} (hm : 1 ≤ m) :
    Function.Surjective (fun p : sl (Fin 2) O × sl (Fin 2) O => slEngelMap m p.1 p.2) :=
  corollary_largeenough_of_field_surj hm (surjective_slEngelMap_field m)

end Unconditional

/-! ### Completeness of local rings with nilpotent maximal ideal -/

section ArtinianCompleteness

/-- Every local ring whose maximal ideal is nilpotent ($\mathfrak{m}^n = 0$) is
$\mathfrak{m}$-adically complete. -/
theorem isAdicComplete_of_maximalIdeal_pow_eq_bot {A : Type*} [CommRing A] [IsLocalRing A]
    {n : ℕ} (hn : IsLocalRing.maximalIdeal A ^ n = ⊥) :
    IsAdicComplete (IsLocalRing.maximalIdeal A) A := by
  apply TauCeti.isAdicComplete_of_pow_smul_eq_bot (k := n)
  rw [smul_eq_mul, Ideal.mul_top, hn]

/-- Surjectivity of $e_{m+1}$ on $\mathfrak{sl}_2^\circ(A)$ for any local PIR $A$ with nilpotent
maximal ideal and residue characteristic $\neq 2$, for $m \ge 1$. -/
theorem surjective_slEngelMap_of_maximalIdeal_pow_eq_bot {A : Type*} [CommRing A]
    [IsLocalRing A] [IsPrincipalIdealRing A] [NeZero (2 : IsLocalRing.ResidueField A)]
    {n : ℕ} (hn : IsLocalRing.maximalIdeal A ^ n = ⊥) {m : ℕ} (hm : 1 ≤ m) :
    Function.Surjective (fun p : sl (Fin 2) A × sl (Fin 2) A => slEngelMap m p.1 p.2) := by
  let _ : IsAdicComplete (IsLocalRing.maximalIdeal A) A :=
    isAdicComplete_of_maximalIdeal_pow_eq_bot hn
  exact corollary_largeenough hm

/-- Image identity $\mathrm{Im}(e_{m+1}^A) = \mathfrak{sl}_2^\circ(A)$ for any local PIR $A$
with nilpotent maximal ideal and residue characteristic $\neq 2$, for $m \ge 1$. -/
theorem range_engelMap_eq_sl_of_maximalIdeal_pow_eq_bot {A : Type*} [CommRing A]
    [IsLocalRing A] [IsPrincipalIdealRing A] [NeZero (2 : IsLocalRing.ResidueField A)]
    {n : ℕ} (hn : IsLocalRing.maximalIdeal A ^ n = ⊥) {m : ℕ} (hm : 1 ≤ m) :
    Set.range (fun p : Matrix (Fin 2) (Fin 2) A × Matrix (Fin 2) (Fin 2) A =>
        engelMap (m + 1) p.1 p.2) =
      (sl (Fin 2) A : Set (Matrix (Fin 2) (Fin 2) A)) := by
  let _ : IsAdicComplete (IsLocalRing.maximalIdeal A) A :=
    isAdicComplete_of_maximalIdeal_pow_eq_bot hn
  exact theorem_th1_unconditional hm

end ArtinianCompleteness

/-! ### Instantiation 1: finite Artinian local PIR $\mathbb{Z}/9\mathbb{Z}$ -/

section ZModNine

private theorem three_mem_maximalIdeal_zmod9 :
    let _ : IsLocalRing (ZMod 9) := isLocalRing_zmod9
    (3 : ZMod 9) ∈ IsLocalRing.maximalIdeal (ZMod 9) := by
  dsimp only
  let _ : IsLocalRing (ZMod 9) := isLocalRing_zmod9
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  intro hu
  obtain ⟨v, hv⟩ := isUnit_iff_exists_inv.mp hu
  have hmul : (3 : ZMod 9) * 3 = 0 := by decide
  have h3 : (3 : ZMod 9) = 0 := by
    calc (3 : ZMod 9) = 3 * 1 := (mul_one 3).symm
      _ = 3 * (3 * v) := by rw [hv]
      _ = (3 * 3) * v := by ring
      _ = 0 := by rw [hmul, zero_mul]
  exact absurd h3 (by decide)

/-- The local PIR $\mathbb{Z}/9\mathbb{Z}$ is complete with respect to its maximal ideal $(3)$. -/
theorem isAdicComplete_zmod9 :
    let _ : IsLocalRing (ZMod 9) := isLocalRing_zmod9
    IsAdicComplete (IsLocalRing.maximalIdeal (ZMod 9)) (ZMod 9) := by
  let _ : IsLocalRing (ZMod 9) := isLocalRing_zmod9
  exact isAdicComplete_of_maximalIdeal_pow_eq_bot maximalIdeal_zmod9_sq

/-- Surjectivity of $e_{m+1}$ on $\mathfrak{sl}_2^\circ(\mathbb{Z}/9\mathbb{Z})$ for every
$m \ge 1$. -/
theorem surjective_slEngelMap_zmod9 {m : ℕ} (hm : 1 ≤ m) :
    Function.Surjective
      (fun p : sl (Fin 2) (ZMod 9) × sl (Fin 2) (ZMod 9) => slEngelMap m p.1 p.2) := by
  let _ : IsLocalRing (ZMod 9) := isLocalRing_zmod9
  let _ : IsPrincipalIdealRing (ZMod 9) := isPrincipalIdealRing_zmod 9
  let _ : IsAdicComplete (IsLocalRing.maximalIdeal (ZMod 9)) (ZMod 9) := isAdicComplete_zmod9
  have _ : NeZero (2 : IsLocalRing.ResidueField (ZMod 9)) := neZero_two_residueField_zmod9
  exact corollary_largeenough hm

/-- The image of $e_{m+1}$ on $\mathrm{M}_2(\mathbb{Z}/9\mathbb{Z})$ equals
$\mathfrak{sl}_2^\circ(\mathbb{Z}/9\mathbb{Z})$ for every $m \ge 1$. -/
theorem range_engelMap_zmod9_eq_sl {m : ℕ} (hm : 1 ≤ m) :
    Set.range (fun p : Matrix (Fin 2) (Fin 2) (ZMod 9) × Matrix (Fin 2) (Fin 2) (ZMod 9) =>
        engelMap (m + 1) p.1 p.2) =
      (sl (Fin 2) (ZMod 9) : Set (Matrix (Fin 2) (Fin 2) (ZMod 9))) := by
  let _ : IsLocalRing (ZMod 9) := isLocalRing_zmod9
  let _ : IsPrincipalIdealRing (ZMod 9) := isPrincipalIdealRing_zmod 9
  let _ : IsAdicComplete (IsLocalRing.maximalIdeal (ZMod 9)) (ZMod 9) := isAdicComplete_zmod9
  have _ : NeZero (2 : IsLocalRing.ResidueField (ZMod 9)) := neZero_two_residueField_zmod9
  exact theorem_th1_unconditional hm

/-- Concrete non-degenerate trace-zero witness over $\mathbb{Z}/9\mathbb{Z}$:
$A = \begin{pmatrix} 3 & 1 \\ 3 & -3 \end{pmatrix}$ is nonzero, has entries $A_{00} = 3$ and
$A_{10} = 3$ in $\mathfrak{m} = (3)$, and is hit explicitly by `slEngelMap 1`. -/
theorem zmod9_witness_mem_image_slEngelMap_one :
    let A : sl (Fin 2) (ZMod 9) := (TauCeti.slFinTwoEquivFun (ZMod 9)).symm ![1, 3, 3]
    A ≠ 0 ∧
      (let _ : IsLocalRing (ZMod 9) := isLocalRing_zmod9;
        A.1 0 0 ∈ IsLocalRing.maximalIdeal (ZMod 9) ∧
        A.1 1 0 ∈ IsLocalRing.maximalIdeal (ZMod 9)) ∧
      ∃ h₁ h₂ : sl (Fin 2) (ZMod 9), slEngelMap 1 h₁ h₂ = A := by
  let _ : IsLocalRing (ZMod 9) := isLocalRing_zmod9
  let A : sl (Fin 2) (ZMod 9) := (TauCeti.slFinTwoEquivFun (ZMod 9)).symm ![1, 3, 3]
  have hA_val : A.1 = Matrix.of ![![(3 : ZMod 9), 1], ![3, -3]] :=
    TauCeti.slFinTwoEquivFun_symm_apply ![1, 3, 3]
  refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
  · intro h0
    have h01 := congrArg (fun M : sl (Fin 2) (ZMod 9) => M.1 0 1) h0
    rw [hA_val] at h01
    exact absurd h01 (by decide)
  · rw [hA_val]
    simpa using three_mem_maximalIdeal_zmod9
  · rw [hA_val]
    simpa using three_mem_maximalIdeal_zmod9
  · let h₁ : sl (Fin 2) (ZMod 9) := (7 : ZMod 9) • A
    let h₂ : sl (Fin 2) (ZMod 9) := (TauCeti.slFinTwoEquivFun (ZMod 9)).symm ![0, 3, 1]
    refine ⟨h₁, h₂, ?_⟩
    have h1_val : h₁.1 = (7 : ZMod 9) • Matrix.of ![![(3 : ZMod 9), 1], ![3, -3]] := by
      change (7 : ZMod 9) • A.1 = _
      rw [hA_val]
    have h2_val : h₂.1 = Matrix.of ![![(1 : ZMod 9), 0], ![3, -1]] :=
      TauCeti.slFinTwoEquivFun_symm_apply ![0, 3, 1]
    ext i j
    rw [val_slEngelMap, engelMap_succ, engelMap_one, h1_val, h2_val, hA_val]
    simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul,
      Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> decide

/-- The witness $\begin{pmatrix} 3 & 1 \\ 3 & -3 \end{pmatrix}$ over $\mathbb{Z}/9\mathbb{Z}$
and its nonzero lift-of-zero multiple $3 \cdot \begin{pmatrix} 3 & 1 \\ 3 & -3 \end{pmatrix} =
\begin{pmatrix} 0 & 3 \\ 0 & 0 \end{pmatrix}$ lie in the image of `slEngelMap m` for every
$m \ge 1$. -/
theorem zmod9_witnesses_mem_image_slEngelMap {m : ℕ} (hm : 1 ≤ m) :
    let A : sl (Fin 2) (ZMod 9) := (TauCeti.slFinTwoEquivFun (ZMod 9)).symm ![1, 3, 3]
    let B : sl (Fin 2) (ZMod 9) := (3 : ZMod 9) • A
    (∃ h₁ h₂ : sl (Fin 2) (ZMod 9), slEngelMap m h₁ h₂ = A) ∧ B ≠ 0 ∧
      (let _ : IsLocalRing (ZMod 9) := isLocalRing_zmod9;
        ∀ i j, B.1 i j ∈ IsLocalRing.maximalIdeal (ZMod 9)) ∧
      (∃ h₁ h₂ : sl (Fin 2) (ZMod 9), slEngelMap m h₁ h₂ = B) := by
  let _ : IsLocalRing (ZMod 9) := isLocalRing_zmod9
  let A : sl (Fin 2) (ZMod 9) := (TauCeti.slFinTwoEquivFun (ZMod 9)).symm ![1, 3, 3]
  let B : sl (Fin 2) (ZMod 9) := (3 : ZMod 9) • A
  have hB_val : B.1 = (3 : ZMod 9) • Matrix.of ![![(3 : ZMod 9), 1], ![3, -3]] := by
    change (3 : ZMod 9) • A.1 = _
    rw [TauCeti.slFinTwoEquivFun_symm_apply ![1, 3, 3]]; rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (surjective_slEngelMap_zmod9 hm A).elim fun ⟨h₁, h₂⟩ hh => ⟨h₁, h₂, hh⟩
  · intro h0
    have h01 := congrArg (fun M : sl (Fin 2) (ZMod 9) => M.1 0 1) h0
    rw [hB_val] at h01
    exact absurd h01 (by decide)
  · intro _ i j
    rw [hB_val]
    exact Ideal.mul_mem_right _ _ three_mem_maximalIdeal_zmod9
  · exact (surjective_slEngelMap_zmod9 hm B).elim fun ⟨h₁, h₂⟩ hh => ⟨h₁, h₂, hh⟩

end ZModNine

/-! ### Instantiation 2: complete DVRs $k\llbracket X \rrbracket$ and
$\mathbb{Q}\llbracket X \rrbracket$ -/

section PowerSeriesRing

/-- Any field $k$ is $\mathfrak{m}$-adically complete since $\mathfrak{m} = \perp$. -/
theorem isAdicComplete_field {k : Type*} [Field k] :
    IsAdicComplete (IsLocalRing.maximalIdeal k) k := by
  apply isAdicComplete_of_maximalIdeal_pow_eq_bot (n := 1)
  rw [pow_one, IsLocalRing.maximalIdeal_eq_bot]

/-- The formal power series ring $k\llbracket X \rrbracket$ over a field $k$ is complete with
respect to its maximal ideal $(X)$. -/
theorem isAdicComplete_powerSeries {k : Type*} [Field k] :
    IsAdicComplete (IsLocalRing.maximalIdeal (PowerSeries k)) (PowerSeries k) := by
  let _ : IsAdicComplete (IsLocalRing.maximalIdeal k) k := isAdicComplete_field
  infer_instance

/-- If $\mathrm{char}(k) \neq 2$, then the residue field of $k\llbracket X \rrbracket$ also has
characteristic $\neq 2$. -/
theorem neZero_two_residueField_powerSeries {k : Type*} [Field k] [NeZero (2 : k)] :
    NeZero (2 : IsLocalRing.ResidueField (PowerSeries k)) := by
  refine ⟨fun h => ?_⟩
  have h' := congrArg (PowerSeries.residueFieldOfPowerSeries (k := k)) h
  rw [map_ofNat, map_zero] at h'
  exact NeZero.ne (2 : k) h'

/-- Over $k\llbracket X \rrbracket$ for any field $k$ of characteristic $\neq 2$, the $(m+1)$-th
Engel map on $\mathfrak{sl}_2^\circ(k\llbracket X \rrbracket)$ is surjective for every $m \ge 1$. -/
theorem surjective_slEngelMap_powerSeries {k : Type*} [Field k] [NeZero (2 : k)]
    {m : ℕ} (hm : 1 ≤ m) :
    Function.Surjective
      (fun p : sl (Fin 2) (PowerSeries k) × sl (Fin 2) (PowerSeries k) =>
        slEngelMap m p.1 p.2) := by
  let _ : IsAdicComplete (IsLocalRing.maximalIdeal (PowerSeries k)) (PowerSeries k) :=
    isAdicComplete_powerSeries
  have _ : NeZero (2 : IsLocalRing.ResidueField (PowerSeries k)) :=
    neZero_two_residueField_powerSeries
  exact corollary_largeenough hm

/-- Over $k\llbracket X \rrbracket$ for any field $k$ of characteristic $\neq 2$, the image of
$e_{m+1}$ on $\mathrm{M}_2(k\llbracket X \rrbracket)$ equals
$\mathfrak{sl}_2^\circ(k\llbracket X \rrbracket)$ for every $m \ge 1$. -/
theorem range_engelMap_powerSeries_eq_sl {k : Type*} [Field k] [NeZero (2 : k)]
    {m : ℕ} (hm : 1 ≤ m) :
    Set.range (fun p : Matrix (Fin 2) (Fin 2) (PowerSeries k) ×
          Matrix (Fin 2) (Fin 2) (PowerSeries k) => engelMap (m + 1) p.1 p.2) =
      (sl (Fin 2) (PowerSeries k) : Set (Matrix (Fin 2) (Fin 2) (PowerSeries k))) := by
  let _ : IsAdicComplete (IsLocalRing.maximalIdeal (PowerSeries k)) (PowerSeries k) :=
    isAdicComplete_powerSeries
  have _ : NeZero (2 : IsLocalRing.ResidueField (PowerSeries k)) :=
    neZero_two_residueField_powerSeries
  exact theorem_th1_unconditional hm

/-- Surjectivity of $e_{m+1}$ on $\mathfrak{sl}_2^\circ(\mathbb{Q}\llbracket X \rrbracket)$
for every $m \ge 1$. -/
theorem surjective_slEngelMap_powerSeries_rat {m : ℕ} (hm : 1 ≤ m) :
    Function.Surjective
      (fun p : sl (Fin 2) (PowerSeries ℚ) × sl (Fin 2) (PowerSeries ℚ) =>
        slEngelMap m p.1 p.2) :=
  surjective_slEngelMap_powerSeries hm

/-- The image of $e_{m+1}$ on $\mathrm{M}_2(\mathbb{Q}\llbracket X \rrbracket)$ equals
$\mathfrak{sl}_2^\circ(\mathbb{Q}\llbracket X \rrbracket)$ for every $m \ge 1$. -/
theorem range_engelMap_powerSeries_rat_eq_sl {m : ℕ} (hm : 1 ≤ m) :
    Set.range (fun p : Matrix (Fin 2) (Fin 2) (PowerSeries ℚ) ×
          Matrix (Fin 2) (Fin 2) (PowerSeries ℚ) => engelMap (m + 1) p.1 p.2) =
      (sl (Fin 2) (PowerSeries ℚ) : Set (Matrix (Fin 2) (Fin 2) (PowerSeries ℚ))) :=
  range_engelMap_powerSeries_eq_sl hm

/-- Concrete non-degenerate trace-zero witness over $\mathbb{Q}\llbracket X \rrbracket$:
$A = \begin{pmatrix} X & 1 \\ X & -X \end{pmatrix}$ is nonzero, has entries $A_{00} = X$ and
$A_{10} = X$ in $\mathfrak{m} = (X)$, and lies in the image of `slEngelMap 1` explicitly and of
`slEngelMap m` for every $m \ge 1$. -/
theorem powerSeries_rat_witness_mem_image_slEngelMap_one :
    let A : sl (Fin 2) (PowerSeries ℚ) :=
      (TauCeti.slFinTwoEquivFun (PowerSeries ℚ)).symm ![1, PowerSeries.X, PowerSeries.X]
    A ≠ 0 ∧
      (A.1 0 0 ∈ IsLocalRing.maximalIdeal (PowerSeries ℚ) ∧
        A.1 1 0 ∈ IsLocalRing.maximalIdeal (PowerSeries ℚ)) ∧
      ∃ h₁ h₂ : sl (Fin 2) (PowerSeries ℚ), slEngelMap 1 h₁ h₂ = A := by
  let A : sl (Fin 2) (PowerSeries ℚ) :=
    (TauCeti.slFinTwoEquivFun (PowerSeries ℚ)).symm ![1, PowerSeries.X, PowerSeries.X]
  have hA_val : A.1 = Matrix.of ![![PowerSeries.X, 1], ![PowerSeries.X, -PowerSeries.X]] :=
    TauCeti.slFinTwoEquivFun_symm_apply ![1, PowerSeries.X, PowerSeries.X]
  have hX_mem : (PowerSeries.X : PowerSeries ℚ) ∈ IsLocalRing.maximalIdeal (PowerSeries ℚ) := by
    rw [PowerSeries.maximalIdeal_eq_span_X]
    exact Ideal.subset_span rfl
  refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
  · intro h0
    have h01 := congrArg (fun M : sl (Fin 2) (PowerSeries ℚ) => M.1 0 1) h0
    rw [hA_val] at h01
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      ZeroMemClass.coe_zero, Matrix.zero_apply] at h01
    exact one_ne_zero h01
  · rw [hA_val]
    simpa using hX_mem
  · rw [hA_val]
    simpa using hX_mem
  · let h₁ : sl (Fin 2) (PowerSeries ℚ) := (PowerSeries.C (4⁻¹ : ℚ)) • A
    let h₂ : sl (Fin 2) (PowerSeries ℚ) :=
      (TauCeti.slFinTwoEquivFun (PowerSeries ℚ)).symm ![0, -(2 : PowerSeries ℚ) * PowerSeries.X, 1]
    have hh₂_sq : h₂.1 * h₂.1 = 1 := by
      ext i j
      rw [TauCeti.slFinTwoEquivFun_symm_apply]
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    have htr : Matrix.trace (A.1 * h₂.1) = 0 := by
      rw [hA_val, TauCeti.slFinTwoEquivFun_symm_apply]
      simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]
      ring
    refine ⟨h₁, h₂, ?_⟩
    ext : 1
    rw [val_slEngelMap]
    change engelMap 2 ((PowerSeries.C (4⁻¹ : ℚ)) • A.1) h₂.1 = A.1
    rw [engelMap_smul_left,
      engelMap_two_of_trace_mul_eq_zero_of_sq_one htr hh₂_sq, smul_smul]
    have hC4 : (PowerSeries.C (4⁻¹ : ℚ)) * (4 : PowerSeries ℚ) = 1 := by
      rw [show (4 : PowerSeries ℚ) = PowerSeries.C (4 : ℚ) from (map_ofNat PowerSeries.C 4).symm,
        ← map_mul]
      norm_num
    rw [hC4, one_smul]

/-- The concrete matrix $\begin{pmatrix} X & 1 \\ X & -X \end{pmatrix}$ over
$\mathbb{Q}\llbracket X \rrbracket$ lies in the image of `slEngelMap m` for every $m \ge 1$. -/
theorem powerSeries_rat_witness_mem_image_slEngelMap {m : ℕ} (hm : 1 ≤ m) :
    let A : sl (Fin 2) (PowerSeries ℚ) :=
      (TauCeti.slFinTwoEquivFun (PowerSeries ℚ)).symm ![1, PowerSeries.X, PowerSeries.X]
    ∃ h₁ h₂ : sl (Fin 2) (PowerSeries ℚ), slEngelMap m h₁ h₂ = A := by
  obtain ⟨⟨h₁, h₂⟩, hh⟩ := surjective_slEngelMap_powerSeries_rat hm
    ((TauCeti.slFinTwoEquivFun (PowerSeries ℚ)).symm ![1, PowerSeries.X, PowerSeries.X])
  exact ⟨h₁, h₂, hh⟩

end PowerSeriesRing

end Papers.arxiv_2607_21171
