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

public import Papers.arxiv_2604_01018.AttractorCut
public import Papers.arxiv_2604_01018.GeneralIBBD
public import Papers.arxiv_2604_01018.TrapSpaceCut

import Mathlib.Tactic.Linarith

/-!
# Master Problem Relaxation, Benders Cuts, and ULP-Minimal Controls (`arXiv:2604.01018`)

Formalizes the master problem relaxation `M(targetSize, prevControls, cuts)`, ULP Benders
feasibility cuts, the binary no-good cut, and the characterization of
ULP-minimal controls `IsULPMinimalControl` versus `sacpMinimalControls` from Section 3 and
Section 3.3 of
Kyungduk Moon, Kangbok Lee, and Loïc Paulevé, *A Bilevel Integer Programming Approach for the
Synchronous Attractor Control Problem*
(`ijoc_main.tex`, `arXiv:2604.01018`).

## Main declarations

- **Master problem and ULP Benders cuts**: `IsMasterFeasible`, `finite_isMasterFeasible`,
  `ncard_isMasterFeasible_le`, `IsULPBendersCut`, `isMasterFeasible_of_isULPFeasible`,
  `attractorCut_isULPBendersCut`, `trapSpaceCut_isULPBendersCut`,
  `ulp_coupling_violation_determined_by_isLLPOptimal`.
- **Binary no-good cut**: `noGoodCutLHS`, `noGoodCutLHS_eq_binaryHammingDist`,
  `one_le_noGoodCutLHS_iff_ne`, `not_one_le_noGoodCutLHS_self`, `noGoodCut_valid_ulp`.
- **ULP-admissible minimal controls vs `sacpMinimalControls`**: `HasAttractorWithin`,
  `IsULPMinimalControl`, `hasAttractorWithin_of_two_pow_le`,
  `isULPMinimalControl_iff_isMinimalControl_of_forall_hasAttractorWithin`,
  `isULPMinimalControl_iff_isMinimalControl_of_two_pow_le`,
  `isULPFeasible_iff_isULPMinimalControl`.

## Source correspondence

Compiled sections of `ijoc_main.tex` (`arXiv:2604.01018`):

- Section 3 (`\label{sec:benders-algorithm}`, lines 1038–1057):
  `ulp_coupling_violation_determined_by_isLLPOptimal`, `IsMasterFeasible`,
  `finite_isMasterFeasible`, `ncard_isMasterFeasible_le`, `IsULPBendersCut`,
  `isMasterFeasible_of_isULPFeasible`, `attractorCut_isULPBendersCut`,
  `trapSpaceCut_isULPBendersCut`.
- Section 3.3 (`\label{subsec:benders-algorithm}`, lines 1392–1448):
  `noGoodCutLHS`, `noGoodCutLHS_eq_binaryHammingDist`, `one_le_noGoodCutLHS_iff_ne`,
  `noGoodCut_valid_ulp`, `HasAttractorWithin`, `IsULPMinimalControl`,
  `hasAttractorWithin_of_two_pow_le`,
  `isULPMinimalControl_iff_isMinimalControl_of_forall_hasAttractorWithin`,
  `isULPFeasible_iff_isULPMinimalControl`.

## Formalization Notes

See `BendersAlgorithm` and `README.md#formalization-notes` regarding the horizon distinction
between `IsULPMinimalControl N Tmax` and `sacpMinimalControls N.toBooleanNetwork Tmax` at finite
`Tmax` (coinciding whenever `∀ d, IsControl d → HasAttractorWithin N Tmax d`, in particular for
`2 ^ Fintype.card Gene ≤ Tmax`).
-/

@[expose] public section

namespace Papers.arxiv_2604_01018

/-! ### Master Problem `M(λ, D, V)` and ULP Benders Cuts -/

section MasterProblem

variable {Gene : Type*} [DecidableEq Gene]

/-- Master-problem feasibility predicate `M(targetSize, prevControls, cuts)`: `d` is a valid control
of size `targetSize` satisfying all minimality exclusion cuts for `dHat ∈ prevControls` and lying
in the accumulated Benders cut region `cuts`. -/
def IsMasterFeasible (N : CNFBooleanNetwork Gene) (targetSize : ℕ)
    (prevControls cuts : Set ({j : Gene // j ∈ N.ctrl} → Bool → ℝ))
    (d : {j : Gene // j ∈ N.ctrl} → Bool → ℝ) : Prop :=
  IsControl d ∧ controlSize d = (targetSize : ℝ) ∧
    (∀ dHat ∈ prevControls,
      1 ≤ ∑ j : {j : Gene // j ∈ N.ctrl}, ∑ k : Bool, dHat j k * (1 - d j k)) ∧ d ∈ cuts

lemma isMasterFeasible_def (N : CNFBooleanNetwork Gene) (targetSize : ℕ)
    (prevControls cuts : Set ({j : Gene // j ∈ N.ctrl} → Bool → ℝ))
    (d : {j : Gene // j ∈ N.ctrl} → Bool → ℝ) :
    IsMasterFeasible N targetSize prevControls cuts d =
      (IsControl d ∧ controlSize d = (targetSize : ℝ) ∧
        (∀ dHat ∈ prevControls,
          1 ≤ ∑ j : {j : Gene // j ∈ N.ctrl}, ∑ k : Bool, dHat j k * (1 - d j k)) ∧
        d ∈ cuts) := rfl

@[simp, grind =]
lemma isMasterFeasible_iff {N : CNFBooleanNetwork Gene} {targetSize : ℕ}
    {prevControls cuts : Set ({j : Gene // j ∈ N.ctrl} → Bool → ℝ)}
    {d : {j : Gene // j ∈ N.ctrl} → Bool → ℝ} :
    IsMasterFeasible N targetSize prevControls cuts d ↔
      IsControl d ∧ controlSize d = (targetSize : ℝ) ∧
        (∀ dHat ∈ prevControls,
          1 ≤ ∑ j : {j : Gene // j ∈ N.ctrl}, ∑ k : Bool, dHat j k * (1 - d j k)) ∧
        d ∈ cuts := Iff.rfl

section Projections

variable {N : CNFBooleanNetwork Gene} {targetSize : ℕ}
  {prevControls cuts : Set ({j : Gene // j ∈ N.ctrl} → Bool → ℝ)}
  {d dHat : {j : Gene // j ∈ N.ctrl} → Bool → ℝ}

lemma IsMasterFeasible.isControl (h : IsMasterFeasible N targetSize prevControls cuts d) :
    IsControl d := h.1

lemma IsMasterFeasible.controlSize_eq (h : IsMasterFeasible N targetSize prevControls cuts d) :
    controlSize d = (targetSize : ℝ) := h.2.1

lemma IsMasterFeasible.minimality_cut (h : IsMasterFeasible N targetSize prevControls cuts d)
    (hdHat : dHat ∈ prevControls) :
    1 ≤ ∑ j : {j : Gene // j ∈ N.ctrl}, ∑ k : Bool, dHat j k * (1 - d j k) := h.2.2.1 dHat hdHat

lemma IsMasterFeasible.mem_cuts (h : IsMasterFeasible N targetSize prevControls cuts d) :
    d ∈ cuts := h.2.2.2

end Projections

/-- Antitonicity in `prevControls` and monotonicity in `cuts` for `IsMasterFeasible`. -/
theorem IsMasterFeasible.mono {N : CNFBooleanNetwork Gene} {targetSize : ℕ}
    {prevControls₁ prevControls₂ cuts₁ cuts₂ : Set ({j : Gene // j ∈ N.ctrl} → Bool → ℝ)}
    {d : {j : Gene // j ∈ N.ctrl} → Bool → ℝ}
    (hprev : prevControls₁ ⊆ prevControls₂) (hcuts : cuts₂ ⊆ cuts₁)
    (h : IsMasterFeasible N targetSize prevControls₂ cuts₂ d) :
    IsMasterFeasible N targetSize prevControls₁ cuts₁ d :=
  ⟨h.1, h.2.1, fun dHat hdHat ↦ h.2.2.1 dHat (hprev hdHat), hcuts h.2.2.2⟩

/-- The set of master-feasible candidate controls is finite. -/
theorem finite_isMasterFeasible (N : CNFBooleanNetwork Gene) (targetSize : ℕ)
    (prevControls cuts : Set ({j : Gene // j ∈ N.ctrl} → Bool → ℝ)) :
    {d | IsMasterFeasible N targetSize prevControls cuts d}.Finite :=
  finite_isControl.subset fun _ hd ↦ hd.isControl

/-- The number of master-feasible candidate controls is at most `3 ^ N.ctrl.card`. -/
theorem ncard_isMasterFeasible_le (N : CNFBooleanNetwork Gene) (targetSize : ℕ)
    (prevControls cuts : Set ({j : Gene // j ∈ N.ctrl} → Bool → ℝ)) :
    {d | IsMasterFeasible N targetSize prevControls cuts d}.ncard ≤ 3 ^ N.ctrl.card := by
  have hsub : {d | IsMasterFeasible N targetSize prevControls cuts d} ⊆ {d | IsControl d} :=
    fun _ hd ↦ hd.isControl
  have hle := (Set.ncard_le_ncard hsub finite_isControl).trans
    (ncard_isControl_le (Ctrl := {j : Gene // j ∈ N.ctrl}))
  rwa [Fintype.card_coe] at hle

lemma exists_nat_eq_controlSize_of_isControl {N : CNFBooleanNetwork Gene}
    {d : {j : Gene // j ∈ N.ctrl} → Bool → ℝ} (hd : IsControl d) :
    ∃ k ≤ N.ctrl.card, controlSize d = (k : ℝ) := by
  classical
  let active := Finset.univ.filter (fun j : {j : Gene // j ∈ N.ctrl} ↦ d j false + d j true = 1)
  refine ⟨active.card, ?_, ?_⟩
  · have hle := Finset.card_filter_le (Finset.univ : Finset {j : Gene // j ∈ N.ctrl})
      (fun j ↦ d j false + d j true = 1)
    rwa [Finset.card_univ, Fintype.card_coe] at hle
  · rw [controlSize_apply]
    have hrw : ∀ j : {j : Gene // j ∈ N.ctrl},
        d j false + d j true = if j ∈ active then (1 : ℝ) else 0 := fun j ↦ by
      rcases (Optimization.isBinary_iff _).mp (hd.sum_isBinary j) with h0 | h1 <;> simp [active, *]
    calc ∑ j : {j : Gene // j ∈ N.ctrl}, (d j false + d j true)
        = ∑ j : {j : Gene // j ∈ N.ctrl}, if j ∈ active then (1 : ℝ) else 0 :=
          Finset.sum_congr rfl fun j _ ↦ hrw j
      _ = ∑ j ∈ active, (1 : ℝ) := by rw [← Finset.sum_filter]; congr 1; ext j; simp [active]
      _ = (active.card : ℝ) := by simp

lemma controlSize_nonneg_of_isControl {N : CNFBooleanNetwork Gene}
    {d : {j : Gene // j ∈ N.ctrl} → Bool → ℝ} (hd : IsControl d) : 0 ≤ controlSize d := by
  obtain ⟨k, _, hk⟩ := exists_nat_eq_controlSize_of_isControl hd; exact hk ▸ Nat.cast_nonneg k

lemma controlSize_lt_succ_iff_le_of_isControl {N : CNFBooleanNetwork Gene}
    {d : {j : Gene // j ∈ N.ctrl} → Bool → ℝ} (hd : IsControl d) (m : ℕ) :
    controlSize d < ((m + 1 : ℕ) : ℝ) ↔ controlSize d ≤ (m : ℝ) := by
  obtain ⟨k, _, hk⟩ := exists_nat_eq_controlSize_of_isControl hd
  rw [hk]; exact_mod_cast Nat.lt_succ_iff

end MasterProblem

section ULPCuts

variable {Gene : Type*} [Fintype Gene] [DecidableEq Gene]

/-- A set `C` of controls is a Benders feasibility cut for `ULP` at horizon `Tmax` if every
`ULP`-feasible pair `(d, p)` for any `targetSize` and `prevControls` satisfies `d ∈ C`. -/
def IsULPBendersCut (N : CNFBooleanNetwork Gene) (Tmax : ℕ)
    (C : Set ({j : Gene // j ∈ N.ctrl} → Bool → ℝ)) : Prop :=
  ∀ targetSize prevControls d p, IsULPFeasible N Tmax targetSize prevControls d p → d ∈ C

lemma isULPBendersCut_def (N : CNFBooleanNetwork Gene) (Tmax : ℕ)
    (C : Set ({j : Gene // j ∈ N.ctrl} → Bool → ℝ)) :
    IsULPBendersCut N Tmax C =
      (∀ targetSize prevControls d p,
        IsULPFeasible N Tmax targetSize prevControls d p → d ∈ C) := rfl

@[simp, grind =]
lemma isULPBendersCut_iff {N : CNFBooleanNetwork Gene} {Tmax : ℕ}
    {C : Set ({j : Gene // j ∈ N.ctrl} → Bool → ℝ)} :
    IsULPBendersCut N Tmax C ↔ ∀ targetSize prevControls d p,
      IsULPFeasible N Tmax targetSize prevControls d p → d ∈ C := Iff.rfl

lemma isULPBendersCut_univ (N : CNFBooleanNetwork Gene) (Tmax : ℕ) :
    IsULPBendersCut N Tmax Set.univ := fun _ _ _ _ _ ↦ Set.mem_univ _

/-- Intersection of two ULP Benders feasibility cuts is a ULP Benders feasibility cut. -/
theorem IsULPBendersCut.inter {N : CNFBooleanNetwork Gene} {Tmax : ℕ}
    {C₁ C₂ : Set ({j : Gene // j ∈ N.ctrl} → Bool → ℝ)}
    (h₁ : IsULPBendersCut N Tmax C₁) (h₂ : IsULPBendersCut N Tmax C₂) :
    IsULPBendersCut N Tmax (C₁ ∩ C₂) :=
  fun targetSize prevControls d p hulp ↦
    ⟨h₁ targetSize prevControls d p hulp, h₂ targetSize prevControls d p hulp⟩

/-- Master problem relaxation property: under a ULP Benders feasibility cut `cuts`, every
`ULP`-feasible control `d` is master-feasible. -/
theorem isMasterFeasible_of_isULPFeasible {N : CNFBooleanNetwork Gene} {Tmax targetSize : ℕ}
    {prevControls cuts : Set ({j : Gene // j ∈ N.ctrl} → Bool → ℝ)}
    (hcuts : IsULPBendersCut N Tmax cuts) {d : {j : Gene // j ∈ N.ctrl} → Bool → ℝ} {p : ℝ}
    (hulp : IsULPFeasible N Tmax targetSize prevControls d p) :
    IsMasterFeasible N targetSize prevControls cuts d :=
  let ⟨hd, _, hsize, hprev, _⟩ := isULPFeasible_iff.mp hulp
  ⟨hd, hsize, hprev, hcuts targetSize prevControls d p hulp⟩

/-- Single-objective specialization of the IBBD aggregated subproblem: `1 - sol.p` agrees across
all `LLP`-optimal solutions `sol`. -/
theorem ulp_coupling_violation_determined_by_isLLPOptimal {N : CNFBooleanNetwork Gene}
    {Tmax : ℕ} {d : {j : Gene // j ∈ N.ctrl} → Bool → ℝ} {sol sol' : LLPVars N Tmax}
    (hopt : IsLLPOptimal N Tmax d sol) (hopt' : IsLLPOptimal N Tmax d sol') :
    1 - sol.p = 1 - sol'.p := by
  linarith [(isLLPOptimal_iff.mp hopt).2 sol' (isLLPOptimal_iff.mp hopt').1,
    (isLLPOptimal_iff.mp hopt').2 sol (isLLPOptimal_iff.mp hopt).1]

/-- Any optimal solution `sol` of the `T`-th subproblem with `sol.p = 0` under valid control `dHat`
defines a ULP Benders feasibility cut `{d | 1 ≤ attractorCutLHS ... sol d}`. -/
theorem attractorCut_isULPBendersCut {N : CNFBooleanNetwork Gene} {Tmax : ℕ} {T : Fin Tmax}
    {dHat : {j : Gene // j ∈ N.ctrl} → Bool → ℝ} {sol : LLPVars N Tmax}
    (hdHat : IsControl dHat) (hopt : IsSubproblemOptimal N Tmax dHat T sol) (hp0 : sol.p = 0) :
    IsULPBendersCut N Tmax {d | 1 ≤ attractorCutLHS (Nat.zero_lt_of_lt T.isLt) sol d} :=
  fun _ _ _ _ hulp ↦ attractorCut_valid_ulp hdHat hopt hp0 hulp

/-- When `0 < Tmax` is sufficiently large, any feasible solution `sv` of `S*(dHat)` defines a ULP
Benders feasibility cut `{d | 1 ≤ trapSpaceCutLHS N sv.u sv.h d}`. -/
theorem trapSpaceCut_isULPBendersCut {N : CNFBooleanNetwork Gene} {Tmax : ℕ} (hTmax : 0 < Tmax)
    (hLarge : IsSufficientlyLargeTmax N.toBooleanNetwork Tmax)
    {dHat : {j : Gene // j ∈ N.ctrl} → Bool → ℝ} {sv : SubspaceVars N}
    (hsub : IsSubspaceFeasible N dHat sv) :
    IsULPBendersCut N Tmax {d | 1 ≤ trapSpaceCutLHS N sv.u sv.h d} :=
  fun _ _ _ _ hulp ↦ separation_cut_valid_ulp hTmax hLarge hsub hulp

end ULPCuts

/-! ### Binary No-Good Cut -/

section NoGoodCut

/-- Left-hand side of the binary no-good Benders feasibility cut excluding candidate control `dHat`:
`∑ j, ∑ k, (dHat j k * (1 - d j k) + (1 - dHat j k) * d j k)`. -/
def noGoodCutLHS {Ctrl : Type*} [Fintype Ctrl] (dHat d : Ctrl → Bool → ℝ) : ℝ :=
  ∑ j : Ctrl, ∑ k : Bool, (dHat j k * (1 - d j k) + (1 - dHat j k) * d j k)

lemma noGoodCutLHS_def {Ctrl : Type*} [Fintype Ctrl] (dHat d : Ctrl → Bool → ℝ) :
    noGoodCutLHS dHat d =
      ∑ j : Ctrl, ∑ k : Bool, (dHat j k * (1 - d j k) + (1 - dHat j k) * d j k) := rfl

@[simp, grind =]
lemma noGoodCutLHS_apply {Ctrl : Type*} [Fintype Ctrl] (dHat d : Ctrl → Bool → ℝ) :
    noGoodCutLHS dHat d =
      ∑ j : Ctrl, ∑ k : Bool, (dHat j k * (1 - d j k) + (1 - dHat j k) * d j k) := rfl

/-- For any binary reference control `dHat`, `noGoodCutLHS dHat d` coincides with the continuous
binary Hamming gap `Optimization.binaryHammingDist` on uncurried vectors `Ctrl × Bool → ℝ`. -/
theorem noGoodCutLHS_eq_binaryHammingDist {Ctrl : Type*} [Fintype Ctrl]
    {dHat : Ctrl → Bool → ℝ} (hdHat : IsBinaryControl dHat) (d : Ctrl → Bool → ℝ) :
    noGoodCutLHS dHat d =
      Optimization.binaryHammingDist (Function.uncurry dHat) (Function.uncurry d) := by
  rw [noGoodCutLHS_apply, Optimization.binaryHammingDist_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  rcases (Optimization.isBinary_iff _).mp (isBinaryControl_iff.mp hdHat j k) with h0 | h1 <;>
    simp [Function.uncurry, *]

/-- For binary controls `dHat` and `d`, `1 ≤ noGoodCutLHS dHat d` holds if and only if
`d ≠ dHat`. -/
theorem one_le_noGoodCutLHS_iff_ne {Ctrl : Type*} [Fintype Ctrl]
    {dHat d : Ctrl → Bool → ℝ} (hdHat : IsBinaryControl dHat) (hd : IsBinaryControl d) :
    1 ≤ noGoodCutLHS dHat d ↔ d ≠ dHat := by
  have hdHat_vec : Optimization.IsBinaryVec (Function.uncurry dHat) :=
    Optimization.isBinaryVec_iff.mpr fun p ↦ isBinaryControl_iff.mp hdHat p.1 p.2
  have hd_vec : Optimization.IsBinaryVec (Function.uncurry d) :=
    Optimization.isBinaryVec_iff.mpr fun p ↦ isBinaryControl_iff.mp hd p.1 p.2
  rw [noGoodCutLHS_eq_binaryHammingDist hdHat d,
    Optimization.one_le_binaryHammingDist_iff hdHat_vec hd_vec]
  exact not_congr ⟨fun h ↦ funext fun j ↦ funext fun k ↦ congrFun h (j, k), fun h ↦ h ▸ rfl⟩

/-- Every binary control `dHat` violates its own no-good cut `1 ≤ noGoodCutLHS dHat dHat`. -/
theorem not_one_le_noGoodCutLHS_self {Ctrl : Type*} [Fintype Ctrl]
    {dHat : Ctrl → Bool → ℝ} (hdHat : IsBinaryControl dHat) : ¬ 1 ≤ noGoodCutLHS dHat dHat := by
  rw [one_le_noGoodCutLHS_iff_ne hdHat hdHat]; exact not_not.mpr rfl

/-- Validity and candidate exclusion of the binary no-good cut: if `dHat` is a valid control for
which every decomposed subproblem `T : Fin Tmax` is infeasible, then `{d | 1 ≤ noGoodCutLHS dHat d}`
is a ULP Benders feasibility cut and excludes `dHat`. -/
theorem noGoodCut_valid_ulp {Gene : Type*} [Fintype Gene] [DecidableEq Gene]
    {N : CNFBooleanNetwork Gene} {Tmax : ℕ}
    {dHat : {j : Gene // j ∈ N.ctrl} → Bool → ℝ} (hdHat : IsControl dHat)
    (hInfeas : ∀ T : Fin Tmax, ¬ ∃ sol : LLPVars N Tmax, IsSubproblemFeasible N Tmax dHat T sol) :
    IsULPBendersCut N Tmax {d | 1 ≤ noGoodCutLHS dHat d} ∧ ¬ 1 ≤ noGoodCutLHS dHat dHat := by
  refine ⟨fun targetSize prevControls d p hulp ↦ ?_, not_one_le_noGoodCutLHS_self hdHat.1⟩
  obtain ⟨hd, _, _, _, _, sol, hopt, _⟩ := isULPFeasible_iff.mp hulp
  obtain ⟨T, hsub⟩ :=
    (isLLPFeasible_iff_exists_isSubproblemFeasible N Tmax d sol).mp (isLLPOptimal_iff.mp hopt).1
  exact (one_le_noGoodCutLHS_iff_ne hdHat.1 hd.1).mpr fun heq ↦ hInfeas T ⟨sol, heq ▸ hsub⟩

end NoGoodCut

/-! ### ULP-Admissible Minimal Controls vs `sacpMinimalControls` -/

section ULPMinimalControls

section NetworkLevel

variable {Gene : Type*} [DecidableEq Gene]

/-- Control `d` induces at least one periodic point of `N.toBooleanNetwork` of minimal period at
most `Tmax`. -/
def HasAttractorWithin (N : CNFBooleanNetwork Gene) (Tmax : ℕ)
    (d : {j : Gene // j ∈ N.ctrl} → Bool → ℝ) : Prop :=
  ∃ x ∈ Function.periodicPts (N.toBooleanNetwork.controlledUpdate d),
    Function.minimalPeriod (N.toBooleanNetwork.controlledUpdate d) x ≤ Tmax

lemma hasAttractorWithin_def (N : CNFBooleanNetwork Gene) (Tmax : ℕ)
    (d : {j : Gene // j ∈ N.ctrl} → Bool → ℝ) :
    HasAttractorWithin N Tmax d =
      (∃ x ∈ Function.periodicPts (N.toBooleanNetwork.controlledUpdate d),
        Function.minimalPeriod (N.toBooleanNetwork.controlledUpdate d) x ≤ Tmax) := rfl

@[simp, grind =]
lemma hasAttractorWithin_iff {N : CNFBooleanNetwork Gene} {Tmax : ℕ}
    {d : {j : Gene // j ∈ N.ctrl} → Bool → ℝ} :
    HasAttractorWithin N Tmax d ↔
      ∃ x ∈ Function.periodicPts (N.toBooleanNetwork.controlledUpdate d),
        Function.minimalPeriod (N.toBooleanNetwork.controlledUpdate d) x ≤ Tmax := Iff.rfl

/-- A control `d` is ULP-minimal at horizon `Tmax` if it is `SACP(Tmax)`-feasible, induces at least
one periodic point of minimal period at most `Tmax`, and has no strictly smaller subcontrol with
both properties. -/
def IsULPMinimalControl (N : CNFBooleanNetwork Gene) (Tmax : ℕ)
    (d : {j : Gene // j ∈ N.ctrl} → Bool → ℝ) : Prop :=
  IsFeasibleControl N.toBooleanNetwork Tmax d ∧ HasAttractorWithin N Tmax d ∧
    ∀ d' : {j : Gene // j ∈ N.ctrl} → Bool → ℝ,
      IsFeasibleControl N.toBooleanNetwork Tmax d' →
      HasAttractorWithin N Tmax d' → IsSubcontrol d' d → d' = d

lemma isULPMinimalControl_def (N : CNFBooleanNetwork Gene) (Tmax : ℕ)
    (d : {j : Gene // j ∈ N.ctrl} → Bool → ℝ) :
    IsULPMinimalControl N Tmax d =
      (IsFeasibleControl N.toBooleanNetwork Tmax d ∧ HasAttractorWithin N Tmax d ∧
        ∀ d' : {j : Gene // j ∈ N.ctrl} → Bool → ℝ,
          IsFeasibleControl N.toBooleanNetwork Tmax d' →
          HasAttractorWithin N Tmax d' → IsSubcontrol d' d → d' = d) := rfl

@[simp, grind =]
lemma isULPMinimalControl_iff {N : CNFBooleanNetwork Gene} {Tmax : ℕ}
    {d : {j : Gene // j ∈ N.ctrl} → Bool → ℝ} :
    IsULPMinimalControl N Tmax d ↔
      IsFeasibleControl N.toBooleanNetwork Tmax d ∧ HasAttractorWithin N Tmax d ∧
        ∀ d' : {j : Gene // j ∈ N.ctrl} → Bool → ℝ,
          IsFeasibleControl N.toBooleanNetwork Tmax d' →
          HasAttractorWithin N Tmax d' → IsSubcontrol d' d → d' = d := Iff.rfl

lemma IsULPMinimalControl.isControl {N : CNFBooleanNetwork Gene} {Tmax : ℕ}
    {d : {j : Gene // j ∈ N.ctrl} → Bool → ℝ} (h : IsULPMinimalControl N Tmax d) : IsControl d :=
  (isFeasibleControl_iff (bn := N.toBooleanNetwork) (Tmax := Tmax) (d := d) |>.mp h.1).1

/-- When every valid control induces an attractor of minimal period at most `Tmax`,
`IsULPMinimalControl` coincides with `IsMinimalControl`. -/
theorem isULPMinimalControl_iff_isMinimalControl_of_forall_hasAttractorWithin
    {N : CNFBooleanNetwork Gene} {Tmax : ℕ}
    (hAll : ∀ d, IsControl d → HasAttractorWithin N Tmax d)
    (d : {j : Gene // j ∈ N.ctrl} → Bool → ℝ) :
    IsULPMinimalControl N Tmax d ↔ IsMinimalControl N.toBooleanNetwork Tmax d := by
  rw [isULPMinimalControl_iff,
    isMinimalControl_iff (bn := N.toBooleanNetwork) (Tmax := Tmax) (d := d)]
  refine ⟨fun ⟨hfc, _, hmin⟩ ↦ ⟨hfc, fun d' hd' hsub ↦
      hmin d' hd' (hAll d' (isFeasibleControl_iff.mp hd').1) hsub⟩,
    fun ⟨hfc, hmin⟩ ↦ ⟨hfc, hAll d (isFeasibleControl_iff (bn := N.toBooleanNetwork)
      (Tmax := Tmax) (d := d) |>.mp hfc).1, fun d' hd' _ hsub ↦ hmin d' hd' hsub⟩⟩

private lemma controlSize_lt_of_isSubcontrol_of_ne_ctrl {Ctrl : Type*} [Fintype Ctrl]
    {d₁ d₂ : Ctrl → Bool → ℝ} (hsub : IsSubcontrol d₁ d₂) (hne : d₁ ≠ d₂) :
    controlSize d₁ < controlSize d₂ := by
  have hex : ∃ j₀ k₀, d₁ j₀ k₀ ≠ d₂ j₀ k₀ := by
    by_contra hall; push Not at hall; exact hne (funext fun j ↦ funext fun k ↦ hall j k)
  obtain ⟨j₀, k₀, hjk⟩ := hex
  have hsub_iff := isSubcontrol_iff.mp hsub
  have hlt_coord : d₁ j₀ k₀ < d₂ j₀ k₀ := lt_of_le_of_ne (hsub_iff j₀ k₀) hjk
  have hlt_j₀ : d₁ j₀ false + d₁ j₀ true < d₂ j₀ false + d₂ j₀ true := by
    cases k₀ <;> linarith [hsub_iff j₀ false, hsub_iff j₀ true]
  rw [controlSize_apply, controlSize_apply]
  exact Finset.sum_lt_sum (fun j _ ↦ add_le_add (hsub_iff j false) (hsub_iff j true))
    ⟨j₀, Finset.mem_univ j₀, hlt_j₀⟩

private lemma exists_isULPMinimalControl_isSubcontrol {N : CNFBooleanNetwork Gene} {Tmax : ℕ}
    {d : {j : Gene // j ∈ N.ctrl} → Bool → ℝ}
    (hfc : IsFeasibleControl N.toBooleanNetwork Tmax d) (hatt : HasAttractorWithin N Tmax d) :
    ∃ dMin, IsULPMinimalControl N Tmax dMin ∧ IsSubcontrol dMin d := by
  let S : Set ({j : Gene // j ∈ N.ctrl} → Bool → ℝ) :=
    {d' | IsFeasibleControl N.toBooleanNetwork Tmax d' ∧
      HasAttractorWithin N Tmax d' ∧ IsSubcontrol d' d}
  have hS_fin : S.Finite := finite_isControl.subset fun d' hd' ↦
    (isFeasibleControl_iff (bn := N.toBooleanNetwork) (Tmax := Tmax) (d := d') |>.mp hd'.1).1
  obtain ⟨dMin, hdMin_F, hmin⟩ := Finset.exists_min_image hS_fin.toFinset controlSize
    ⟨d, hS_fin.mem_toFinset.mpr ⟨hfc, hatt, isSubcontrol_refl d⟩⟩
  have hdMin_S : dMin ∈ S := hS_fin.mem_toFinset.mp hdMin_F
  refine ⟨dMin, ⟨hdMin_S.1, hdMin_S.2.1, fun d' hd' hatt' hsub' ↦ ?_⟩, hdMin_S.2.2⟩
  by_contra hne
  exact not_lt_of_ge (hmin d' (hS_fin.mem_toFinset.mpr
    ⟨hd', hatt', isSubcontrol_trans hsub' hdMin_S.2.2⟩))
    (controlSize_lt_of_isSubcontrol_of_ne_ctrl hsub' hne)

end NetworkLevel

section FintypeGene

variable {Gene : Type*} [Fintype Gene] [DecidableEq Gene]

/-- Whenever `2 ^ Fintype.card Gene ≤ Tmax`, every control `d` on `N` induces at least one periodic
point of minimal period at most `Tmax`. -/
theorem hasAttractorWithin_of_two_pow_le (N : CNFBooleanNetwork Gene) {Tmax : ℕ}
    (hTmax : 2 ^ Fintype.card Gene ≤ Tmax) (d : {j : Gene // j ∈ N.ctrl} → Bool → ℝ) :
    HasAttractorWithin N Tmax d := by
  obtain ⟨m, hm⟩ := exists_iterate_mem_periodicPts_of_finite
    (N.toBooleanNetwork.controlledUpdate d) (fun _ ↦ false)
  exact ⟨_, hm, (minimalPeriod_le_two_pow _ _).trans hTmax⟩

lemma isSufficientlyLargeTmax_of_two_pow_le (N : CNFBooleanNetwork Gene) {Tmax : ℕ}
    (hTmax : 2 ^ Fintype.card Gene ≤ Tmax) : IsSufficientlyLargeTmax N.toBooleanNetwork Tmax :=
  isSufficientlyLargeTmax_iff.mpr fun d _ x _ hlt ↦
    absurd ((minimalPeriod_le_two_pow (N.toBooleanNetwork.controlledUpdate d) x).trans hTmax)
      (not_le_of_gt hlt)

/-- Whenever `2 ^ Fintype.card Gene ≤ Tmax`, `IsULPMinimalControl` coincides with
`IsMinimalControl`. -/
theorem isULPMinimalControl_iff_isMinimalControl_of_two_pow_le {N : CNFBooleanNetwork Gene}
    {Tmax : ℕ} (hTmax : 2 ^ Fintype.card Gene ≤ Tmax)
    (d : {j : Gene // j ∈ N.ctrl} → Bool → ℝ) :
    IsULPMinimalControl N Tmax d ↔ IsMinimalControl N.toBooleanNetwork Tmax d :=
  isULPMinimalControl_iff_isMinimalControl_of_forall_hasAttractorWithin
    (fun d' _ ↦ hasAttractorWithin_of_two_pow_le N hTmax d') d

/-- Exact ULP feasibility characterization in terms of `IsULPMinimalControl`: when `0 < Tmax` and
`prevControls` contains all ULP-minimal controls of size `< targetSize` and only ULP-minimal
controls, a control `d ∉ prevControls` is `ULP`-feasible for some `p` if and only if
`IsULPMinimalControl N Tmax d` and `controlSize d = targetSize`. -/
theorem isULPFeasible_iff_isULPMinimalControl {N : CNFBooleanNetwork Gene} {Tmax : ℕ}
    (hTmax : 0 < Tmax) (targetSize : ℕ)
    {prevControls : Set ({j : Gene // j ∈ N.ctrl} → Bool → ℝ)}
    (hprevSub : ∀ d' ∈ prevControls, IsULPMinimalControl N Tmax d')
    (hprevLt : ∀ d', IsULPMinimalControl N Tmax d' →
      controlSize d' < (targetSize : ℝ) → d' ∈ prevControls)
    {d : {j : Gene // j ∈ N.ctrl} → Bool → ℝ} (hdNotMem : d ∉ prevControls) :
    (∃ p, IsULPFeasible N Tmax targetSize prevControls d p) ↔
      IsULPMinimalControl N Tmax d ∧ controlSize d = (targetSize : ℝ) := by
  constructor
  · rintro ⟨p, hulp⟩
    obtain ⟨hd, _, hsize, hcut, rfl, sol, hopt, hp1⟩ := isULPFeasible_iff.mp hulp
    obtain ⟨hfc, hatt⟩ := (exists_isLLPOptimal_one_iff hTmax hd).mp ⟨sol, hopt, hp1⟩
    refine ⟨⟨hfc, hatt, fun d' hd' hatt' hsub' ↦ ?_⟩, hsize⟩
    by_contra hne
    obtain ⟨dMin, hmin, hsub_min⟩ := exists_isULPMinimalControl_isSubcontrol hd' hatt'
    have hsub_d : IsSubcontrol dMin d := isSubcontrol_trans hsub_min hsub'
    have hne_d : dMin ≠ d := fun heq ↦ hne (isSubcontrol_antisymm hsub' (heq ▸ hsub_min))
    have hlt_size : controlSize dMin < (targetSize : ℝ) := by
      linarith [controlSize_lt_of_isSubcontrol_of_ne_ctrl hsub_d hne_d]
    exact (one_le_minimalityCut_iff_not_isSubcontrol hmin.isControl.1 hd.1).mp
      (hcut dMin (hprevLt dMin hmin hlt_size)) hsub_d
  · rintro ⟨hmin, hsize⟩
    obtain ⟨sol, hopt, hp1⟩ :=
      (exists_isLLPOptimal_one_iff hTmax hmin.isControl).mpr ⟨hmin.1, hmin.2.1⟩
    refine ⟨1, isULPFeasible_iff.mpr ⟨hmin.isControl, Optimization.isBinary_one, hsize,
      fun dHat hdHat ↦ ?_, rfl, sol, hopt, hp1⟩⟩
    have hdHat_min : IsULPMinimalControl N Tmax dHat := hprevSub dHat hdHat
    exact (one_le_minimalityCut_iff_not_isSubcontrol hdHat_min.isControl.1 hmin.isControl.1).mpr
      fun hsub ↦ hdNotMem (hmin.2.2 dHat hdHat_min.1 hdHat_min.2.1 hsub ▸ hdHat)

end FintypeGene

end ULPMinimalControls

end Papers.arxiv_2604_01018
