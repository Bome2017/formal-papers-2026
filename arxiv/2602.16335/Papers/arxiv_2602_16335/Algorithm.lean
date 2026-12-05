module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan Ratschan, Anggha Nugraha, Mikoláš
   Janota, Marek Dančo, "Inductive Satisfiability Certification for Universal Quantifiers and
   Uninterpreted Function Symbols", arXiv:2602.16335, https://arxiv.org/abs/2602.16335. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_16335.Uflia

import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Union
import Mathlib.Tactic.Linarith
import Papers.arxiv_2602_16335.IntervalCert

/-!
# Interval-Based Satisfiability Algorithm, Soundness, Completeness, and Termination

This module formalizes Algorithm 1 (`alg:interval-check-param-withBigvee`, `main.tex:676-696`),
its soundness (`main.tex:729`), Theorem 3 (`thm:completeness-bigvee`, `main.tex:731-734`, proof at
`main.tex:1164-1235`), and Theorem 4 (`thm:finiteunsatThenUNSAT`, `main.tex:738-741`) of Stefan
Ratschan, Anggha Nugraha, Mikoláš Janota, and Marek Dančo, *Inductive Satisfiability Certification
for Universal Quantifiers and Uninterpreted Function Symbols* (`arXiv:2602.16335`).

## Main definitions

- `AlgResult`: return value (`sat` or `unsat`) of Algorithm 1.
- `UfliaProblem.baseSat`, `UfliaProblem.extSat`: the while-loop guard (line 2) and interval
  extension check (line 5) of Algorithm 1 at symmetric interval `[-n, n]`.
- `intervalCheckRun`: step-indexed execution of Algorithm 1.
- `TerminatesWith`, `NonTerminating`: termination and divergence predicates for Algorithm 1.

## Main results

- `intervalCheck_sound_sat` and `intervalCheck_sound_unsat`: soundness of Algorithm 1 for both
  `Sat` and `Unsat` outputs (`main.tex:729`).
- `intervalCheck_complete_of_jointReqPivot`: Theorem 3 (`thm:completeness-bigvee`,
  `main.tex:731-734`, under the sharp joint `ReqPivot` hypothesis matching `main.tex:1167-1226`).
- `intervalCheck_terminates_unsat_of_finUnsat`: Theorem 4 (`thm:finiteunsatThenUNSAT`,
  `main.tex:738-741`).
-/

public section

namespace Papers.arxiv_2602_16335

universe uC uF

/-- Return value of Algorithm 1 (`alg:interval-check-param-withBigvee`, `main.tex:681`). -/
inductive AlgResult where
  /-- Satisfiable (`Sat`). -/
  | sat : AlgResult
  /-- Unsatisfiable (`Unsat`). -/
  | unsat : AlgResult
  deriving DecidableEq, Repr

section Algorithm

variable {C : Type uC} {F : Type uF} [DecidableEq C] [DecidableEq F]

/-- Line 2 loop guard of Algorithm 1 at iteration `n`: `F ∧ ⋀_{x ∈ [-n, n]} Q[x]` is
satisfiable (`main.tex:685`). -/
def UfliaProblem.baseSat (φ : UfliaProblem C F) (n : ℕ) : Prop :=
  ∃ (ρ : C → ℤ) (fVal : F → ℤ → ℤ), φ.BaseSatisfiedBy (IntInterval.symm n) ρ fVal

theorem UfliaProblem.baseSat_iff (φ : UfliaProblem C F) (n : ℕ) :
    φ.baseSat n ↔
      ∃ (ρ : C → ℤ) (fVal : F → ℤ → ℤ), φ.BaseSatisfiedBy (IntInterval.symm n) ρ fVal :=
  Iff.rfl

/-- Line 5 extension check of Algorithm 1 at iteration `n`:
`(F ∧ ⋀_{x ∈ [-n, n]} Q[x]) ∧ (⋁_S Ψ^+([-n, n], S)) ∧ (⋁_{S'} Ψ^-([-n, n], S'))` is satisfiable
(`main.tex:686-688`). -/
def UfliaProblem.extSat (φ : UfliaProblem C F) (n : ℕ) : Prop :=
  ∃ (ρ : C → ℤ) (fVal : F → ℤ → ℤ),
    φ.BaseSatisfiedBy (IntInterval.symm n) ρ fVal ∧
    (∃ S ⊆ φ.terms, φ.psi (IntInterval.symm n) .pos S ρ) ∧
    (∃ S' ⊆ φ.terms, φ.psi (IntInterval.symm n) .neg S' ρ)

theorem UfliaProblem.extSat_iff (φ : UfliaProblem C F) (n : ℕ) :
    φ.extSat n ↔
      ∃ (ρ : C → ℤ) (fVal : F → ℤ → ℤ),
        φ.BaseSatisfiedBy (IntInterval.symm n) ρ fVal ∧
        (∃ S ⊆ φ.terms, φ.psi (IntInterval.symm n) .pos S ρ) ∧
        (∃ S' ⊆ φ.terms, φ.psi (IntInterval.symm n) .neg S' ρ) :=
  Iff.rfl

/-- Step-indexed execution of Algorithm 1 (`alg:interval-check-param-withBigvee`,
`main.tex:676-696`): `intervalCheckRun φ fuel` runs at most `fuel` iterations starting from
`B = [0, 0]` and expanding symmetrically to `[-k, k]`. -/
noncomputable def intervalCheckRun (φ : UfliaProblem C F) : ℕ → Option AlgResult
  | 0 => none
  | k + 1 => by
    classical
    exact match intervalCheckRun φ k with
      | some r => some r
      | none =>
        if φ.baseSat k then
          if φ.extSat k then some .sat else none
        else
          some .unsat

/-- Algorithm 1 terminates and returns `r`. -/
def TerminatesWith (φ : UfliaProblem C F) (r : AlgResult) : Prop :=
  ∃ k : ℕ, intervalCheckRun φ k = some r

/-- Algorithm 1 never terminates (runs forever). -/
def NonTerminating (φ : UfliaProblem C F) : Prop :=
  ∀ k : ℕ, intervalCheckRun φ k = none

theorem terminatesWith_iff (φ : UfliaProblem C F) (r : AlgResult) :
    TerminatesWith φ r ↔ ∃ k : ℕ, intervalCheckRun φ k = some r := Iff.rfl

theorem nonTerminating_iff (φ : UfliaProblem C F) :
    NonTerminating φ ↔ ∀ k : ℕ, intervalCheckRun φ k = none := Iff.rfl

theorem intervalCheckRun_mono (φ : UfliaProblem C F) {k m : ℕ} {r : AlgResult}
    (hk : intervalCheckRun φ k = some r) (hkm : k ≤ m) :
    intervalCheckRun φ m = some r := by
  induction hkm with
  | refl => exact hk
  | @step m _ ih =>
    classical
    simp only [intervalCheckRun, ih]

/-- Algorithm 1 returns at most one result. -/
theorem terminatesWith_unique (φ : UfliaProblem C F) {r₁ r₂ : AlgResult}
    (h₁ : TerminatesWith φ r₁) (h₂ : TerminatesWith φ r₂) : r₁ = r₂ := by
  obtain ⟨k₁, hk₁⟩ := h₁
  obtain ⟨k₂, hk₂⟩ := h₂
  have h1 := intervalCheckRun_mono φ hk₁ (Nat.le_max_left k₁ k₂)
  have h2 := intervalCheckRun_mono φ hk₂ (Nat.le_max_right k₁ k₂)
  rw [h1] at h2
  exact Option.some.inj h2

theorem UfliaProblem.baseSat_anti (φ : UfliaProblem C F) {m n : ℕ} (hmn : m ≤ n)
    (hn : φ.baseSat n) : φ.baseSat m := by
  obtain ⟨ρ, fVal, hBase⟩ := hn
  rw [UfliaProblem.baseSatisfiedBy_iff] at hBase
  refine ⟨ρ, fVal, (UfliaProblem.baseSatisfiedBy_iff _ _ _ _).mpr ⟨hBase.1, fun x hx ↦ ?_⟩⟩
  rw [IntInterval.mem_iff, IntInterval.symm_bMin, IntInterval.symm_bMax] at hx
  apply hBase.2 x
  rw [IntInterval.mem_iff, IntInterval.symm_bMin, IntInterval.symm_bMax]
  omega

theorem UfliaProblem.baseSat_of_isSatisfiable (φ : UfliaProblem C F)
    (hsat : φ.IsSatisfiable) (n : ℕ) : φ.baseSat n := by
  obtain ⟨ρ, fVal, h⟩ := (UfliaProblem.isSatisfiable_iff φ).mp hsat
  rw [UfliaProblem.satisfiedBy_iff] at h
  exact ⟨ρ, fVal, (UfliaProblem.baseSatisfiedBy_iff _ _ _ _).mpr ⟨h.1, fun x _ ↦ h.2 x⟩⟩

/-- If `intervalCheckRun φ k = some .sat`, then `extSat φ n` held at some iteration `n < k`. -/
private theorem exists_extSat_of_run_sat (φ : UfliaProblem C F) {k : ℕ}
    (hk : intervalCheckRun φ k = some .sat) : ∃ n < k, φ.extSat n := by
  induction k with
  | zero => simp [intervalCheckRun] at hk
  | succ k ih =>
    classical
    simp only [intervalCheckRun] at hk
    cases hprev : intervalCheckRun φ k with
    | some r =>
      rw [hprev] at hk
      simp only [Option.some.injEq] at hk
      subst hk
      obtain ⟨n, hnk, hn⟩ := ih hprev
      exact ⟨n, Nat.lt_succ_of_lt hnk, hn⟩
    | none =>
      rw [hprev] at hk
      split_ifs at hk with hbase hext
      · exact ⟨k, Nat.lt_succ_self k, hext⟩
      · simp at hk

/-- If `intervalCheckRun φ k = some .unsat`, then `¬ baseSat φ n` held at some `n < k`. -/
private theorem exists_not_baseSat_of_run_unsat (φ : UfliaProblem C F) {k : ℕ}
    (hk : intervalCheckRun φ k = some .unsat) : ∃ n < k, ¬ φ.baseSat n := by
  induction k with
  | zero => simp [intervalCheckRun] at hk
  | succ k ih =>
    classical
    simp only [intervalCheckRun] at hk
    cases hprev : intervalCheckRun φ k with
    | some r =>
      rw [hprev] at hk
      simp only [Option.some.injEq] at hk
      subst hk
      obtain ⟨n, hnk, hn⟩ := ih hprev
      exact ⟨n, Nat.lt_succ_of_lt hnk, hn⟩
    | none =>
      rw [hprev] at hk
      split_ifs at hk with hbase hext
      · simp at hk
      · exact ⟨k, Nat.lt_succ_self k, hbase⟩

/-- **Soundness of `Sat` (`main.tex:729`)**: if Algorithm 1 terminates and returns `Sat`, then
`φ` is satisfiable (via Theorem 2 `interval_satisfiability`). -/
theorem intervalCheck_sound_sat (φ : UfliaProblem C F) (h : TerminatesWith φ .sat) :
    φ.IsSatisfiable := by
  obtain ⟨k, hk⟩ := h
  obtain ⟨n, _, hn⟩ := exists_extSat_of_run_sat φ hk
  exact interval_satisfiability φ (IntInterval.symm n) (IntInterval.symm_nonempty n)
    ((UfliaProblem.extSat_iff φ n).mp hn)

/-- **Soundness of `Unsat` (`main.tex:729`)**: if Algorithm 1 terminates and returns `Unsat`, then
`φ` is unsatisfiable. -/
theorem intervalCheck_sound_unsat (φ : UfliaProblem C F) (h : TerminatesWith φ .unsat) :
    ¬ φ.IsSatisfiable := by
  obtain ⟨k, hk⟩ := h
  obtain ⟨n, _, hnot⟩ := exists_not_baseSat_of_run_unsat φ hk
  intro hsat
  exact hnot (φ.baseSat_of_isSatisfiable hsat n)

/-- Exact characterization of `Sat` termination: Algorithm 1 terminates with `Sat` iff `extSat`
holds at some symmetric interval `[-n, n]`. -/
theorem terminatesWith_sat_iff (φ : UfliaProblem C F) :
    TerminatesWith φ .sat ↔ ∃ n : ℕ, φ.extSat n := by
  constructor
  · rintro ⟨k, hk⟩
    obtain ⟨n, _, hn⟩ := exists_extSat_of_run_sat φ hk
    exact ⟨n, hn⟩
  · rintro ⟨n, hn⟩
    have hsat : φ.IsSatisfiable :=
      interval_satisfiability φ (IntInterval.symm n) (IntInterval.symm_nonempty n)
        ((UfliaProblem.extSat_iff φ n).mp hn)
    cases hrun : intervalCheckRun φ (n + 1) with
    | some r =>
      cases r with
      | sat => exact ⟨n + 1, hrun⟩
      | unsat => exact absurd hsat (intervalCheck_sound_unsat φ ⟨n + 1, hrun⟩)
    | none =>
      exfalso
      classical
      simp only [intervalCheckRun] at hrun
      cases hprev : intervalCheckRun φ n with
      | some r => rw [hprev] at hrun; simp at hrun
      | none =>
        rw [hprev] at hrun
        have hb : φ.baseSat n := φ.baseSat_of_isSatisfiable hsat n
        simp [hb, hn] at hrun

/-- Exact characterization of `Unsat` termination: Algorithm 1 terminates with `Unsat` iff
`baseSat` fails at some symmetric interval `[-n, n]`. -/
theorem terminatesWith_unsat_iff (φ : UfliaProblem C F) :
    TerminatesWith φ .unsat ↔ ∃ n : ℕ, ¬ φ.baseSat n := by
  constructor
  · rintro ⟨k, hk⟩
    obtain ⟨n, _, hn⟩ := exists_not_baseSat_of_run_unsat φ hk
    exact ⟨n, hn⟩
  · rintro ⟨n, hnot⟩
    have hunsat : ¬ φ.IsSatisfiable := fun hsat ↦
      hnot (φ.baseSat_of_isSatisfiable hsat n)
    cases hrun : intervalCheckRun φ (n + 1) with
    | some r =>
      cases r with
      | unsat => exact ⟨n + 1, hrun⟩
      | sat => exact absurd (intervalCheck_sound_sat φ ⟨n + 1, hrun⟩) hunsat
    | none =>
      exfalso
      classical
      simp only [intervalCheckRun] at hrun
      cases hprev : intervalCheckRun φ n with
      | some r => rw [hprev] at hrun; simp at hrun
      | none =>
        rw [hprev] at hrun
        simp [hnot] at hrun

/-- Exact characterization of non-termination: Algorithm 1 diverges iff `baseSat n ∧ ¬ extSat n`
holds for every `n : ℕ`. -/
theorem nonTerminating_iff_forall (φ : UfliaProblem C F) :
    NonTerminating φ ↔ ∀ n : ℕ, φ.baseSat n ∧ ¬ φ.extSat n := by
  constructor
  · intro hdiv n
    have hstep := hdiv (n + 1)
    have hprev := hdiv n
    classical
    simp only [intervalCheckRun, hprev] at hstep
    split_ifs at hstep with hb he
    exact ⟨hb, he⟩
  · intro hall k
    induction k with
    | zero => rfl
    | succ k ih =>
      classical
      simp only [intervalCheckRun, ih, (hall k).1, (hall k).2, ↓reduceIte]

/-! ### Theorem 3: Relative Completeness (`thm:completeness-bigvee`, `main.tex:731-734`) -/

/-- Uniform linear-growth bound: for any nonzero coefficient `c`, offsets `a₀, t₀`, direction `s`,
and `N ≥ |a₀ - t₀| + 1`, we have `a₀ ≶^{σ(c)s} c * bd([-N, N], s) + t₀`. -/
private theorem clash_bound_of_ge {c a₀ t₀ : ℤ} (hc : c ≠ 0) (s : Sign) {N : ℕ}
    (hN : (a₀ - t₀).natAbs + 1 ≤ N) :
    ((Sign.ofCoeff c).mul s).lt a₀ (c * (IntInterval.symm N).bound s + t₀) := by
  have hN1 : a₀ - t₀ < (N : ℤ) := by omega
  have hN2 : t₀ - a₀ < (N : ℤ) := by omega
  cases s with
  | pos =>
    simp only [Sign.mul_pos, IntInterval.bound_pos, IntInterval.symm_bMax]
    by_cases hpos : 0 < c
    · rw [Sign.ofCoeff_eq_pos_of_pos hpos, Sign.lt_pos]
      have h1 : (N : ℤ) ≤ c * (N : ℤ) := by nlinarith
      linarith
    · have hneg : c < 0 := by omega
      rw [Sign.ofCoeff_eq_neg_of_neg hneg, Sign.lt_neg]
      have h1 : (N : ℤ) ≤ (-c) * (N : ℤ) := by nlinarith
      linarith
  | neg =>
    simp only [IntInterval.bound_neg, IntInterval.symm_bMin]
    by_cases hpos : 0 < c
    · rw [Sign.ofCoeff_eq_pos_of_pos hpos, Sign.mul_neg_pos, Sign.lt_neg]
      have h1 : (N : ℤ) ≤ c * (N : ℤ) := by nlinarith
      linarith
    · have hneg : c < 0 := by omega
      rw [Sign.ofCoeff_eq_neg_of_neg hneg, Sign.mul_neg_neg, Sign.lt_pos]
      have h1 : (N : ℤ) ≤ (-c) * (N : ℤ) := by nlinarith
      linarith

/-- **Theorem 3 (`thm:completeness-bigvee`, `main.tex:731-734`, proof `main.tex:1164-1235`)**:
if `φ` is satisfiable jointly with the `ReqPivot` condition (`SatisfiesReqPivotJoint`), then
Algorithm 1 terminates and returns `Sat`. -/
theorem intervalCheck_complete_of_jointReqPivot (φ : UfliaProblem C F)
    (hreq : φ.SatisfiesReqPivotJoint) :
    TerminatesWith φ .sat := by
  obtain ⟨ρ, fVal, S, S', hS, hS', hSat, hExtPos, hPropPos, hExtNeg, hPropNeg⟩ :=
    (UfliaProblem.satisfiesReqPivotJoint_iff φ).mp hreq
  let N : ℕ :=
    (S ∪ S').sup fun p ↦
      (φ.ground.argsOf p.1).sup fun a ↦ (a.eval ρ 0 - p.2.eval ρ 0).natAbs + 1
  have hClash : ∀ (s : Sign) (T : Finset (F × LinTerm C)),
      T ⊆ S ∪ S' → T ⊆ φ.terms → φ.clashCond (IntInterval.symm N) s T ρ := by
    intro s T hTsub hTterms
    rw [UfliaProblem.clashCond_iff]
    intro f t a htT ha
    have ht_body : (f, t) ∈ φ.body.ufApps := by
      rw [← UfliaProblem.terms_eq]
      exact hTterms htT
    have hN_ge : (a.eval ρ 0 - t.eval ρ 0).natAbs + 1 ≤ N := by
      have h1 : (a.eval ρ 0 - t.eval ρ 0).natAbs + 1 ≤
          (φ.ground.argsOf f).sup fun a' ↦ (a'.eval ρ 0 - t.eval ρ 0).natAbs + 1 :=
        Finset.le_sup (f := fun a' ↦ (a'.eval ρ 0 - t.eval ρ 0).natAbs + 1) ha
      have h2 : ((φ.ground.argsOf f).sup fun a' ↦ (a'.eval ρ 0 - t.eval ρ 0).natAbs + 1) ≤ N :=
        Finset.le_sup (f := fun p : F × LinTerm C ↦
          (φ.ground.argsOf p.1).sup fun a' ↦ (a'.eval ρ 0 - p.2.eval ρ 0).natAbs + 1) (hTsub htT)
      exact le_trans h1 h2
    rw [LinTerm.eval_eq t ρ ((IntInterval.symm N).bound s), φ.uniform_coeff f t ht_body,
      UfliaProblem.coeffSign_eq]
    exact clash_bound_of_ge (φ.coeff_ne_zero f t ht_body) s hN_ge
  rw [terminatesWith_sat_iff]
  refine ⟨N, (UfliaProblem.extSat_iff φ N).mpr ⟨ρ, fVal, ?_, ?_, ?_⟩⟩
  · rw [UfliaProblem.satisfiedBy_iff] at hSat
    exact (UfliaProblem.baseSatisfiedBy_iff _ _ _ _).mpr ⟨hSat.1, fun x _ ↦ hSat.2 x⟩
  · refine ⟨S, hS, (UfliaProblem.psi_iff _ _ _ _ _).mpr
      ⟨hExtPos, hPropPos, hClash .pos S Finset.subset_union_left hS⟩⟩
  · refine ⟨S', hS', (UfliaProblem.psi_iff _ _ _ _ _).mpr
      ⟨hExtNeg, hPropNeg, hClash .neg S' Finset.subset_union_right hS'⟩⟩

/-! ### Theorem 4: Termination for Finitely Unsatisfiable Formulas (`main.tex:738-741`) -/

/-- **Theorem 4 (`thm:finiteunsatThenUNSAT`, `main.tex:738-741`)**: if there exists a finite set
`Z ⊆ ℤ` such that `F ∧ ⋀_{z ∈ Z} Q[x ← ẑ]` is unsatisfiable, then Algorithm 1 terminates and
returns `Unsat`. -/
theorem intervalCheck_terminates_unsat_of_finUnsat (φ : UfliaProblem C F)
    (Z : Finset ℤ)
    (hfin : ¬ ∃ (ρ : C → ℤ) (fVal : F → ℤ → ℤ),
      φ.ground.eval ρ fVal 0 ∧ ∀ z ∈ Z, φ.body.eval ρ fVal z) :
    TerminatesWith φ .unsat := by
  let N : ℕ := Z.sup Int.natAbs
  rw [terminatesWith_unsat_iff]
  refine ⟨N, fun hbase ↦ hfin ?_⟩
  obtain ⟨ρ, fVal, hB⟩ := hbase
  rw [UfliaProblem.baseSatisfiedBy_iff] at hB
  refine ⟨ρ, fVal, hB.1, fun z hz ↦ hB.2 z ?_⟩
  rw [IntInterval.mem_iff, IntInterval.symm_bMin, IntInterval.symm_bMax]
  have hle : z.natAbs ≤ N := Finset.le_sup (f := Int.natAbs) hz
  omega

end Algorithm

end Papers.arxiv_2602_16335
