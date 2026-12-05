module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kyungduk Moon, Kangbok Lee, Loïc Paulevé,
   "A Bilevel Integer Programming Approach for the Synchronous Attractor Control Problem",
   arXiv:2604.01018, https://arxiv.org/abs/2604.01018. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_01018.BooleanNetwork

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Synchronous Attractor Control Problem (`SACP(Tmax)` and `SACP(∞)`) (`arXiv:2604.01018`)

Formalizes feasible and minimal controls for the synchronous attractor control problem (`SACP(Tmax)`
and `SACP(∞)`), the `2 ^ |Gene|` sufficiency theorem, and the 3-gene running example from Figure
1 of Moon, Lee, and Paulevé, *A Bilevel Integer Programming Approach for the
Synchronous Attractor Control Problem* (`ijoc_main.tex`,
`arXiv:2604.01018`).

## Main declarations

- **SACP**: `IsFeasibleControl`, `isFeasibleControl_iff_forall_attractor`, `IsMinimalControl`,
  `sacpMinimalControls`, `IsFeasibleControlInf`, `IsMinimalControlInf`, `sacpInfMinimalControls`,
  `IsSufficientlyLargeTmax`, `sacpMinimalControls_eq_sacpInf_of_isSufficientlyLarge`,
  `sacpMinimalControls_two_pow_eq_sacpInf`.
- **Figure 1 benchmark example**: `figOneBooleanNetwork`, `figOneTrapVec`,
  `isTrapSpace_figOneTrapVec`, `figOneMinimalCtrl`, `figOneNonMinimalCtrl`,
  `not_isFeasibleControl_figOne_zeroControl`, `isMinimalControlInf_figOneMinimalCtrl`,
  `not_isMinimalControlInf_figOneNonMinimalCtrl`.

## Source correspondence

Compiled sections of `ijoc_main.tex` (`arXiv:2604.01018`):

- Section 1.1 (`\label{fig:example}`, lines 624–693): `figOneBooleanNetwork`, `figOneTrapVec`,
  `isTrapSpace_figOneTrapVec`.
- Section 1.2 (lines 694–721): `IsFeasibleControl`, `isFeasibleControl_iff_forall_attractor`,
  `IsMinimalControl`, `sacpMinimalControls`, `IsFeasibleControlInf`, `IsMinimalControlInf`,
  `sacpInfMinimalControls`, `IsSufficientlyLargeTmax`,
  `sacpMinimalControls_eq_sacpInf_of_isSufficientlyLarge`,
  `sacpMinimalControls_two_pow_eq_sacpInf`, `figOneMinimalCtrl`, `figOneNonMinimalCtrl`,
  `not_isFeasibleControl_figOne_zeroControl`, `isMinimalControlInf_figOneMinimalCtrl`,
  `not_isMinimalControlInf_figOneNonMinimalCtrl`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2604_01018

/-! ### Feasible and Minimal Controls (`SACP(Tmax)` and `SACP(∞)`) -/

section SACP

variable {Gene : Type*} [DecidableEq Gene]

/-- A control `d` is feasible for `SACP(Tmax)` on `bn` if `IsControl d` holds and every periodic
point `x` of `bn.controlledUpdate d` of period at most `Tmax` satisfies `bn.phenotype x = true`.
-/
def IsFeasibleControl (bn : BooleanNetwork Gene) (Tmax : ℕ)
    (d : {j : Gene // j ∈ bn.ctrl} → Bool → ℝ) : Prop :=
  IsControl d ∧
    ∀ x ∈ Function.periodicPts (bn.controlledUpdate d),
      Function.minimalPeriod (bn.controlledUpdate d) x ≤ Tmax → bn.phenotype x = true
lemma isFeasibleControl_def (bn : BooleanNetwork Gene) (Tmax : ℕ)
    (d : {j : Gene // j ∈ bn.ctrl} → Bool → ℝ) :
    IsFeasibleControl bn Tmax d =
      (IsControl d ∧
        ∀ x ∈ Function.periodicPts (bn.controlledUpdate d),
          Function.minimalPeriod (bn.controlledUpdate d) x ≤ Tmax → bn.phenotype x = true) := rfl
@[simp, grind =] lemma isFeasibleControl_iff {bn : BooleanNetwork Gene} {Tmax : ℕ}
    {d : {j : Gene // j ∈ bn.ctrl} → Bool → ℝ} :
    IsFeasibleControl bn Tmax d ↔
      IsControl d ∧
        ∀ x ∈ Function.periodicPts (bn.controlledUpdate d),
          Function.minimalPeriod (bn.controlledUpdate d) x ≤ Tmax → bn.phenotype x = true :=
  Iff.rfl

/-- Attractor-level characterization of `IsFeasibleControl`. -/
theorem isFeasibleControl_iff_forall_attractor (bn : BooleanNetwork Gene) (Tmax : ℕ)
    (d : {j : Gene // j ∈ bn.ctrl} → Bool → ℝ) :
    IsFeasibleControl bn Tmax d ↔
      IsControl d ∧
        ∀ A, IsAttractor (bn.controlledUpdate d) A → A.ncard ≤ Tmax →
          ∀ x ∈ A, bn.phenotype x = true := by
  constructor
  · rintro ⟨hd, hper⟩
    refine ⟨hd, ?_⟩
    rintro A ⟨x₀, hx₀, rfl⟩ hcard y hy
    have hy_per := mem_periodicPts_of_mem_attractorOrbit hx₀ hy
    have hper_le : Function.minimalPeriod (bn.controlledUpdate d) y ≤ Tmax := by
      rw [minimalPeriod_eq_of_mem_attractorOrbit hx₀ hy,
        ← attractorOrbit_ncard (bn.controlledUpdate d) x₀]
      exact hcard
    exact hper y hy_per hper_le
  · rintro ⟨hd, hatt⟩
    refine ⟨hd, fun x hx hle ↦ ?_⟩
    have hcard : (attractorOrbit (bn.controlledUpdate d) x).ncard ≤ Tmax := by
      rw [attractorOrbit_ncard]; exact hle
    exact hatt _ ⟨x, hx, rfl⟩ hcard x (mem_attractorOrbit_self hx)

/-- A control `d` is minimal for `SACP(Tmax)` if it is feasible and has no strictly smaller
feasible subcontrol. -/
def IsMinimalControl (bn : BooleanNetwork Gene) (Tmax : ℕ)
    (d : {j : Gene // j ∈ bn.ctrl} → Bool → ℝ) : Prop :=
  IsFeasibleControl bn Tmax d ∧
    ∀ d', IsFeasibleControl bn Tmax d' → IsSubcontrol d' d → d' = d
lemma isMinimalControl_def (bn : BooleanNetwork Gene) (Tmax : ℕ)
    (d : {j : Gene // j ∈ bn.ctrl} → Bool → ℝ) :
    IsMinimalControl bn Tmax d =
      (IsFeasibleControl bn Tmax d ∧
        ∀ d', IsFeasibleControl bn Tmax d' → IsSubcontrol d' d → d' = d) := rfl
@[simp, grind =] lemma isMinimalControl_iff {bn : BooleanNetwork Gene} {Tmax : ℕ}
    {d : {j : Gene // j ∈ bn.ctrl} → Bool → ℝ} :
    IsMinimalControl bn Tmax d ↔
      IsFeasibleControl bn Tmax d ∧
        ∀ d', IsFeasibleControl bn Tmax d' → IsSubcontrol d' d → d' = d := Iff.rfl

/-- The set of all minimal controls for `SACP(Tmax)` on `bn`. -/
def sacpMinimalControls (bn : BooleanNetwork Gene) (Tmax : ℕ) :
    Set ({j : Gene // j ∈ bn.ctrl} → Bool → ℝ) :=
  {d | IsMinimalControl bn Tmax d}
lemma sacpMinimalControls_def (bn : BooleanNetwork Gene) (Tmax : ℕ) :
    sacpMinimalControls bn Tmax = {d | IsMinimalControl bn Tmax d} := rfl
@[simp, grind =] lemma mem_sacpMinimalControls_iff {bn : BooleanNetwork Gene} {Tmax : ℕ}
    {d : {j : Gene // j ∈ bn.ctrl} → Bool → ℝ} :
    d ∈ sacpMinimalControls bn Tmax ↔ IsMinimalControl bn Tmax d := Iff.rfl

/-- A control `d` is feasible for `SACP(∞)` on `bn` if `IsControl d` holds and every periodic point
of `bn.controlledUpdate d` satisfies `bn.phenotype`. -/
def IsFeasibleControlInf (bn : BooleanNetwork Gene)
    (d : {j : Gene // j ∈ bn.ctrl} → Bool → ℝ) : Prop :=
  IsControl d ∧ ∀ x ∈ Function.periodicPts (bn.controlledUpdate d), bn.phenotype x = true
lemma isFeasibleControlInf_def (bn : BooleanNetwork Gene)
    (d : {j : Gene // j ∈ bn.ctrl} → Bool → ℝ) :
    IsFeasibleControlInf bn d =
      (IsControl d ∧
        ∀ x ∈ Function.periodicPts (bn.controlledUpdate d), bn.phenotype x = true) := rfl
@[simp, grind =] lemma isFeasibleControlInf_iff {bn : BooleanNetwork Gene}
    {d : {j : Gene // j ∈ bn.ctrl} → Bool → ℝ} :
    IsFeasibleControlInf bn d ↔
      IsControl d ∧ ∀ x ∈ Function.periodicPts (bn.controlledUpdate d), bn.phenotype x = true :=
  Iff.rfl

/-- Attractor-level characterization of `IsFeasibleControlInf`. -/
theorem isFeasibleControlInf_iff_forall_attractor (bn : BooleanNetwork Gene)
    (d : {j : Gene // j ∈ bn.ctrl} → Bool → ℝ) :
    IsFeasibleControlInf bn d ↔
      IsControl d ∧
        ∀ A, IsAttractor (bn.controlledUpdate d) A → ∀ x ∈ A, bn.phenotype x = true := by
  constructor
  · rintro ⟨hd, hper⟩
    refine ⟨hd, fun A ⟨x₀, hx₀, hA⟩ y hy ↦ ?_⟩
    rw [hA] at hy
    exact hper y (mem_periodicPts_of_mem_attractorOrbit hx₀ hy)
  · rintro ⟨hd, hatt⟩
    exact ⟨hd, fun x hx ↦ hatt _ ⟨x, hx, rfl⟩ x (mem_attractorOrbit_self hx)⟩

lemma IsFeasibleControlInf.isFeasibleControl {bn : BooleanNetwork Gene}
    {d : {j : Gene // j ∈ bn.ctrl} → Bool → ℝ} (h : IsFeasibleControlInf bn d) (Tmax : ℕ) :
    IsFeasibleControl bn Tmax d := ⟨h.1, fun x hx _ ↦ h.2 x hx⟩

/-- A control `d` is minimal for `SACP(∞)` if it is feasible and has no strictly smaller feasible
subcontrol. -/
def IsMinimalControlInf (bn : BooleanNetwork Gene)
    (d : {j : Gene // j ∈ bn.ctrl} → Bool → ℝ) : Prop :=
  IsFeasibleControlInf bn d ∧
    ∀ d', IsFeasibleControlInf bn d' → IsSubcontrol d' d → d' = d
lemma isMinimalControlInf_def (bn : BooleanNetwork Gene)
    (d : {j : Gene // j ∈ bn.ctrl} → Bool → ℝ) :
    IsMinimalControlInf bn d =
      (IsFeasibleControlInf bn d ∧
        ∀ d', IsFeasibleControlInf bn d' → IsSubcontrol d' d → d' = d) := rfl
@[simp, grind =] lemma isMinimalControlInf_iff {bn : BooleanNetwork Gene}
    {d : {j : Gene // j ∈ bn.ctrl} → Bool → ℝ} :
    IsMinimalControlInf bn d ↔
      IsFeasibleControlInf bn d ∧
        ∀ d', IsFeasibleControlInf bn d' → IsSubcontrol d' d → d' = d := Iff.rfl

/-- The set of all minimal controls for `SACP(∞)` on `bn`. -/
def sacpInfMinimalControls (bn : BooleanNetwork Gene) :
    Set ({j : Gene // j ∈ bn.ctrl} → Bool → ℝ) :=
  {d | IsMinimalControlInf bn d}
lemma sacpInfMinimalControls_def (bn : BooleanNetwork Gene) :
    sacpInfMinimalControls bn = {d | IsMinimalControlInf bn d} := rfl
@[simp, grind =] lemma mem_sacpInfMinimalControls_iff {bn : BooleanNetwork Gene}
    {d : {j : Gene // j ∈ bn.ctrl} → Bool → ℝ} :
    d ∈ sacpInfMinimalControls bn ↔ IsMinimalControlInf bn d := Iff.rfl

/-- `Tmax` is sufficiently large for `bn` if no `SACP(Tmax)`-feasible control admits a forbidden
periodic point of minimal period `> Tmax`. -/
def IsSufficientlyLargeTmax (bn : BooleanNetwork Gene) (Tmax : ℕ) : Prop :=
  ∀ d, IsFeasibleControl bn Tmax d →
    ∀ x ∈ Function.periodicPts (bn.controlledUpdate d),
      Tmax < Function.minimalPeriod (bn.controlledUpdate d) x → bn.phenotype x = true
lemma isSufficientlyLargeTmax_def (bn : BooleanNetwork Gene) (Tmax : ℕ) :
    IsSufficientlyLargeTmax bn Tmax =
      (∀ d, IsFeasibleControl bn Tmax d →
        ∀ x ∈ Function.periodicPts (bn.controlledUpdate d),
          Tmax < Function.minimalPeriod (bn.controlledUpdate d) x → bn.phenotype x = true) := rfl
@[simp, grind =] lemma isSufficientlyLargeTmax_iff {bn : BooleanNetwork Gene} {Tmax : ℕ} :
    IsSufficientlyLargeTmax bn Tmax ↔
      ∀ d, IsFeasibleControl bn Tmax d →
        ∀ x ∈ Function.periodicPts (bn.controlledUpdate d),
          Tmax < Function.minimalPeriod (bn.controlledUpdate d) x → bn.phenotype x = true :=
  Iff.rfl

lemma isFeasibleControl_iff_isFeasibleControlInf_of_isSufficientlyLarge
    {bn : BooleanNetwork Gene} {Tmax : ℕ} (hLarge : IsSufficientlyLargeTmax bn Tmax)
    (d : {j : Gene // j ∈ bn.ctrl} → Bool → ℝ) :
    IsFeasibleControl bn Tmax d ↔ IsFeasibleControlInf bn d := by
  refine ⟨fun hT ↦ ⟨hT.1, fun x hx ↦ ?_⟩, fun hInf ↦ hInf.isFeasibleControl Tmax⟩
  rcases le_or_gt (Function.minimalPeriod (bn.controlledUpdate d) x) Tmax with hle | hlt
  · exact hT.2 x hx hle
  · exact hLarge d hT x hx hlt

lemma isMinimalControl_iff_isMinimalControlInf_of_isSufficientlyLarge
    {bn : BooleanNetwork Gene} {Tmax : ℕ} (hLarge : IsSufficientlyLargeTmax bn Tmax)
    (d : {j : Gene // j ∈ bn.ctrl} → Bool → ℝ) :
    IsMinimalControl bn Tmax d ↔ IsMinimalControlInf bn d := by
  simp only [isMinimalControl_iff, isMinimalControlInf_iff,
    isFeasibleControl_iff_isFeasibleControlInf_of_isSufficientlyLarge hLarge]

/-- When `Tmax` is sufficiently large, `sacpMinimalControls bn Tmax = sacpInfMinimalControls bn`.
-/
theorem sacpMinimalControls_eq_sacpInf_of_isSufficientlyLarge {bn : BooleanNetwork Gene}
    {Tmax : ℕ} (hLarge : IsSufficientlyLargeTmax bn Tmax) :
    sacpMinimalControls bn Tmax = sacpInfMinimalControls bn := by
  ext d
  exact isMinimalControl_iff_isMinimalControlInf_of_isSufficientlyLarge hLarge d

lemma isSufficientlyLargeTmax_two_pow [Fintype Gene] (bn : BooleanNetwork Gene) :
    IsSufficientlyLargeTmax bn (2 ^ Fintype.card Gene) := by
  intro d _ x _ hlt
  exact absurd (minimalPeriod_le_two_pow (bn.controlledUpdate d) x) (not_le_of_gt hlt)

/-- Equivalence of `SACP(2 ^ |Gene|)` and `SACP(∞)` on any finite gene set `Gene`. -/
theorem sacpMinimalControls_two_pow_eq_sacpInf [Fintype Gene] (bn : BooleanNetwork Gene) :
    sacpMinimalControls bn (2 ^ Fintype.card Gene) = sacpInfMinimalControls bn :=
  sacpMinimalControls_eq_sacpInf_of_isSufficientlyLarge (isSufficientlyLargeTmax_two_pow bn)

end SACP

/-! ### Running Benchmark Example (Figure 1) -/

section Examples

/-- Running 3-gene Boolean network benchmark example with update formulas `f₀ = (!x₀ || !x₁) && x₂`,
`f₁ = x₀ && x₂`, `f₂ = x₀ || x₁ || x₂` and phenotype `x₁ && x₂`. -/
def figOneBooleanNetwork : BooleanNetwork (Fin 3) where
  ctrl := Finset.univ
  update x
    | 0 => (!(x 0) || !(x 1)) && x 2
    | 1 => x 0 && x 2
    | 2 => x 0 || x 1 || x 2
  phenotype x := x 1 && x 2

/-- Subspace vector `(**, *, 1)` fixing only gene `2` to `true` in `figOneBooleanNetwork`. -/
def figOneTrapVec : Fin 3 → Bool → ℝ
  | 2, true => 1
  | _, _ => 0

/-- The subspace `(**, *, 1)` is a trap space of `figOneBooleanNetwork.update`. -/
theorem isTrapSpace_figOneTrapVec :
    IsTrapSpace figOneBooleanNetwork.update figOneTrapVec := by
  refine ⟨⟨fun i k ↦ ?_, fun i ↦ ?_⟩, fun x hx i k hik ↦ ?_⟩
  · fin_cases i <;> cases k <;> simp [figOneTrapVec]
  · fin_cases i <;> norm_num [figOneTrapVec]
  · fin_cases i <;> cases k <;> simp only [figOneTrapVec] at hik
    · norm_num at hik
    · norm_num at hik
    · norm_num at hik
    · norm_num at hik
    · norm_num at hik
    · have hx2 : x 2 = true := hx 2 true rfl
      simp [figOneBooleanNetwork, hx2]

/-- Control fixing gene `1` (`x₂ = 1` in 1-based indexing) to `true`. -/
def figOneMinimalCtrl : {j : Fin 3 // j ∈ figOneBooleanNetwork.ctrl} → Bool → ℝ :=
  fun j k ↦ if j.1 = 1 ∧ k = true then 1 else 0

/-- Control fixing both gene `1` and gene `2` to `true`. -/
def figOneNonMinimalCtrl : {j : Fin 3 // j ∈ figOneBooleanNetwork.ctrl} → Bool → ℝ :=
  fun j k ↦ if (j.1 = 1 ∨ j.1 = 2) ∧ k = true then 1 else 0

/-- Under `zeroControl`, `figOneBooleanNetwork` is infeasible at `Tmax = 1`. -/
theorem not_isFeasibleControl_figOne_zeroControl :
    ¬ IsFeasibleControl figOneBooleanNetwork 1 zeroControl := by
  intro ⟨_, hper⟩
  let x0 : Fin 3 → Bool := fun _ ↦ false
  have hfix : Function.IsFixedPt (figOneBooleanNetwork.controlledUpdate zeroControl) x0 := by
    rw [BooleanNetwork.controlledUpdate_zeroControl]
    ext i
    fin_cases i <;> simp [figOneBooleanNetwork, x0]
  have hx0_per : x0 ∈ Function.periodicPts (figOneBooleanNetwork.controlledUpdate zeroControl) :=
    ⟨1, Nat.one_pos, hfix.isPeriodicPt 1⟩
  have hmin : Function.minimalPeriod (figOneBooleanNetwork.controlledUpdate zeroControl) x0 = 1 :=
    Function.minimalPeriod_eq_one_iff_isFixedPt.mpr hfix
  have hph := hper x0 hx0_per (hmin ▸ le_rfl)
  simp [figOneBooleanNetwork, x0] at hph

/-- Fixing gene `1` to `true` is a minimal control for `SACP(∞)` on `figOneBooleanNetwork`. -/
theorem isMinimalControlInf_figOneMinimalCtrl :
    IsMinimalControlInf figOneBooleanNetwork figOneMinimalCtrl := by
  have hctrl : IsControl figOneMinimalCtrl := by
    refine ⟨fun ⟨j, _⟩ k ↦ ?_, fun ⟨j, _⟩ ↦ ?_⟩
    · fin_cases j <;> cases k <;> simp [figOneMinimalCtrl]
    · fin_cases j <;> norm_num [figOneMinimalCtrl]
  have hfeas : IsFeasibleControlInf figOneBooleanNetwork figOneMinimalCtrl := by
    refine ⟨hctrl, fun x hx ↦ ?_⟩
    obtain ⟨n, hn, hper⟩ := hx
    set g := figOneBooleanNetwork.controlledUpdate figOneMinimalCtrl
    have h1_one : figOneMinimalCtrl ⟨1, Finset.mem_univ 1⟩ true = 1 := by simp [figOneMinimalCtrl]
    have hg_all : ∀ m ≥ 1, ∀ z : Fin 3 → Bool, (g^[m]) z 1 = true := by
      intro m hm z
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hm)
      rw [Function.iterate_succ_apply']
      exact BooleanNetwork.controlledUpdate_of_eq_one hctrl (Finset.mem_univ (1 : Fin 3)) h1_one
    have hx1_eq : x 1 = true := by rw [← hper.eq]; exact hg_all n hn x
    have hg2 : ∀ z : Fin 3 → Bool, z 1 = true → g z 2 = true := by
      intro z hz1
      dsimp only [g]
      rw [BooleanNetwork.controlledUpdate_of_eq_zero (Finset.mem_univ (2 : Fin 3))
        (by simp [figOneMinimalCtrl]) (by simp [figOneMinimalCtrl])]
      simp [figOneBooleanNetwork, hz1]
    have hx2_eq : x 2 = true := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
      have hpre : (g^[m]) x 1 = true := by
        rcases Nat.eq_zero_or_pos m with rfl | hmpos
        · exact hx1_eq
        · exact hg_all m hmpos x
      rw [← hper.eq, Function.iterate_succ_apply']
      exact hg2 _ hpre
    simp [figOneBooleanNetwork, hx1_eq, hx2_eq]
  refine ⟨hfeas, fun d' hd' hsub ↦ ?_⟩
  have hzero : ∀ (j : Fin 3) (k : Bool), ¬ (j = 1 ∧ k = true) →
      d' ⟨j, Finset.mem_univ j⟩ k = 0 := by
    intro j k hjk
    have hle : d' ⟨j, Finset.mem_univ j⟩ k ≤ figOneMinimalCtrl ⟨j, Finset.mem_univ j⟩ k :=
      hsub ⟨j, Finset.mem_univ j⟩ k
    have hval : figOneMinimalCtrl ⟨j, Finset.mem_univ j⟩ k = 0 := by
      simp [figOneMinimalCtrl, hjk]
    rw [hval] at hle
    exact le_antisymm hle (hd'.1.binary ⟨j, Finset.mem_univ j⟩ k).nonneg
  by_cases h1 : d' ⟨1, Finset.mem_univ 1⟩ true = 1
  · ext ⟨j, hj⟩ k
    by_cases hjk : j = 1 ∧ k = true
    · obtain ⟨rfl, rfl⟩ := hjk
      simpa [figOneMinimalCtrl] using h1
    · rw [hzero j k hjk]
      simp [figOneMinimalCtrl, hjk]
  · exfalso
    have hd0 : d' = zeroControl := by
      ext ⟨j, hj⟩ k
      by_cases hjk : j = 1 ∧ k = true
      · obtain ⟨rfl, rfl⟩ := hjk
        exact (hd'.1.binary ⟨1, hj⟩ true).eq_zero_of_ne_one h1
      · exact hzero j k hjk
    rw [hd0] at hd'
    exact not_isFeasibleControl_figOne_zeroControl (hd'.isFeasibleControl 1)

/-- Fixing both gene `1` and gene `2` to `true` is not minimal. -/
theorem not_isMinimalControlInf_figOneNonMinimalCtrl :
    ¬ IsMinimalControlInf figOneBooleanNetwork figOneNonMinimalCtrl := by
  intro ⟨_, hmin⟩
  have hsub : IsSubcontrol figOneMinimalCtrl figOneNonMinimalCtrl := by
    intro ⟨j, _⟩ k
    fin_cases j <;> cases k <;> norm_num [figOneMinimalCtrl, figOneNonMinimalCtrl]
  have heq := hmin figOneMinimalCtrl isMinimalControlInf_figOneMinimalCtrl.1 hsub
  have h2 := congr_fun (congr_fun heq ⟨2, Finset.mem_univ 2⟩) true
  norm_num [figOneMinimalCtrl, figOneNonMinimalCtrl] at h2

end Examples

end Papers.arxiv_2604_01018
