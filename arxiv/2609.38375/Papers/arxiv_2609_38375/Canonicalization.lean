module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohit Sinha, "Lower Bounds for
   Linear-Oracle Online Learning", arXiv:2609.38375 (v1), https://arxiv.org/abs/2609.38375.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2609_38375.Model

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Convex.Combination

/-!
# Canonicalization of Fixed Schedules, Reduced Schemes, and Weight Quantities

This module formalizes Appendix `\ref{app-canonicalization}` (`\ref{app-lem-canonicalization}`,
`\eqref{app-eq-reduced-model}`) and the schedule-weight quantities of Section `\ref{sec-bounds}`
and Appendix `\ref{app-harmonic}` from `arXiv:2609.38375v1`:

1. Positive-rescaling invariance (`IsPosScalingInvariant`).
2. Reduced schemes (`ReducedScheme`) and execution (`runOutputs`, `runQuery`, `runDecision`,
   `runDecision_mem_convex`).
3. Chronological canonicalization (`canonicalize`, `canonicalizeAlias`, `lemma_canonicalization`).
4. Schedule-weight quantities (`rowNorm`, `totalRowNorm`, `staleMass`, `staleMassSqSum`,
   `temporalBound`) and basic bounds.

## Main declarations

- `Papers.«arxiv-2609.38375».IsPosScalingInvariant`
- `Papers.«arxiv-2609.38375».ReducedScheme`
- `Papers.«arxiv-2609.38375».ReducedScheme.runOutputs`, `runQuery`, `runDecision`
- `Papers.«arxiv-2609.38375».canonicalize`, `canonicalizeAlias`, `lemma_canonicalization`
- `Papers.«arxiv-2609.38375».rowNorm`, `totalRowNorm`, `staleMass`, `staleMassSqSum`,
  `temporalBound`

## Source correspondence

- `appendix_proofs.tex`, Appendix `\ref{app-canonicalization}`, `\ref{app-lem-canonicalization}`,
  `\eqref{app-eq-reduced-model}`: `IsPosScalingInvariant`, `ReducedScheme`, `canonicalize`,
  `canonicalizeAlias`, `canonicalize_outputs_eq`, `canonicalize_decisions_eq`,
  `lemma_canonicalization`.
- `main.tex`, Section `\ref{sec-bounds}`, and `appendix_proofs.tex`, Appendix
  `\ref{app-harmonic}`: `rowNorm`, `totalRowNorm`, `staleMass`, `staleMassSqSum`, `temporalBound`.

-/

public section

noncomputable section

namespace Papers.arxiv_2609_38375

section PosScaling

/-- An oracle `oracle : E → E` is invariant under positive rescaling if
`oracle (c • q) = oracle q` for all `c > 0` and `q : E`. -/
def IsPosScalingInvariant {E : Type*} [SMul ℝ E] (oracle : E → E) : Prop :=
  ∀ (c : ℝ) (q : E), 0 < c → oracle (c • q) = oracle q

/-- Definitional equality for `IsPosScalingInvariant`. -/
lemma isPosScalingInvariant_def {E : Type*} [SMul ℝ E] (oracle : E → E) :
    IsPosScalingInvariant oracle =
      ∀ (c : ℝ) (q : E), 0 < c → oracle (c • q) = oracle q := by rfl

/-- Characterization of `IsPosScalingInvariant`. -/
@[simp, grind =]
lemma isPosScalingInvariant_iff {E : Type*} [SMul ℝ E] {oracle : E → E} :
    IsPosScalingInvariant oracle ↔
      ∀ (c : ℝ) (q : E), 0 < c → oracle (c • q) = oracle q := by rfl

/-- Application lemma for positive-rescaling invariance. -/
lemma IsPosScalingInvariant.smul {E : Type*} [SMul ℝ E] {oracle : E → E}
    (h : IsPosScalingInvariant oracle) {c : ℝ} (hc : 0 < c) (q : E) :
    oracle (c • q) = oracle q :=
  h c q hc

end PosScaling

section ReducedModel

/-- A canonicalized one-call fixed-coefficient scheme (`\eqref{app-eq-reduced-model}`) over
horizon `T`, retaining `m ≤ T - 1` strictly ordered query rounds `τ_0 < ⋯ < τ_{m-1}` with
at most one formally zero query and no two distinct positively proportional queries. -/
@[ext]
structure ReducedScheme (T : ℕ) where
  /-- Number of retained oracle calls. -/
  m : ℕ
  /-- At most `T - 1` calls are retained. -/
  m_le : m ≤ T - 1
  /-- Strictly increasing round indices `τ_r` of retained calls. -/
  tau : Fin m → Fin (T - 1)
  /-- Strict monotonicity of retained round indices `τ`. -/
  tau_strictMono : StrictMono tau
  /-- Reduced gradient coefficient matrix `E ∈ ℝ^{m × T}`. -/
  E : Matrix (Fin m) (Fin T) ℝ
  /-- Reduced previous-output coefficient matrix `B ∈ ℝ^{m × m}`. -/
  B : Matrix (Fin m) (Fin m) ℝ
  /-- Reduced decision convex-combination weights `Γ ∈ ℝ^{T × m}`. -/
  Gamma : Matrix (Fin T) (Fin m) ℝ
  /-- Causal support of `E`: `E_{rt} = 0` whenever `τ_r < t`. -/
  E_causal : ∀ r : Fin m, ∀ t : Fin T, (tau r).1 < t.1 → E r t = 0
  /-- Strict lower-triangular causal support of `B`: `B_{rj} = 0` whenever `r ≤ j`. -/
  B_causal : ∀ r j : Fin m, r.1 ≤ j.1 → B r j = 0
  /-- Causal support of `Γ`: `Γ_{tr} = 0` whenever `t ≤ τ_r`. -/
  Gamma_causal : ∀ t : Fin T, ∀ r : Fin m, t.1 ≤ (tau r).1 → Gamma t r = 0
  /-- Nonnegativity of reduced decision weights `Γ_{tr} ≥ 0`. -/
  Gamma_nonneg : ∀ t : Fin T, ∀ r : Fin m, 0 ≤ Gamma t r
  /-- Sub-convex-combination condition `∑ r, Γ_{tr} ≤ 1`. -/
  Gamma_sum_le_one : ∀ t : Fin T, ∑ r : Fin m, Gamma t r ≤ 1
  /-- At most one retained formal query is identically zero. -/
  zero_unique : ∀ r₁ r₂ : Fin m,
    (∀ t, E r₁ t = 0) → (∀ j, B r₁ j = 0) →
    (∀ t, E r₂ t = 0) → (∀ j, B r₂ j = 0) → r₁ = r₂
  /-- No two distinct retained formal queries are positive scalar multiples. -/
  no_pos_multiple : ∀ r₁ r₂ : Fin m, r₁ ≠ r₂ → ∀ c : ℝ, 0 < c →
    ¬ ((∀ t, E r₂ t = c * E r₁ t) ∧ (∀ j, B r₂ j = c * B r₁ j))

namespace ReducedScheme

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Chronological retained-output transcript `v_0, ..., v_{m-1}` of a `ReducedScheme`. -/
def runOutputsAux {T : ℕ} (R : ReducedScheme T) (x₁ : E) (g : Fin T → E)
    (oracle : E → E) : (k : ℕ) → k ≤ R.m → Fin R.m → E
  | 0, _ => fun _ ↦ x₁
  | k + 1, hk =>
      let prev := runOutputsAux R x₁ g oracle k (Nat.le_of_succ_le hk)
      let r : Fin R.m := ⟨k, hk⟩
      let q : E := (∑ t : Fin T, R.E r t • g t) + ∑ j : Fin R.m, R.B r j • (prev j - x₁)
      fun j ↦ if j = r then oracle q else prev j

/-- Sequence of retained oracle outputs `v_r` produced by `R` against `(x₁, g, oracle)`. -/
def runOutputs {T : ℕ} (R : ReducedScheme T) (x₁ : E) (g : Fin T → E) (oracle : E → E) :
    Fin R.m → E :=
  R.runOutputsAux x₁ g oracle R.m le_rfl

/-- Definitional formula for `ReducedScheme.runOutputs`. -/
lemma runOutputs_def {T : ℕ} (R : ReducedScheme T) (x₁ : E) (g : Fin T → E) (oracle : E → E) :
    R.runOutputs x₁ g oracle = R.runOutputsAux x₁ g oracle R.m le_rfl := by rfl

private lemma runOutputsAux_eq_of_lt {T : ℕ} (R : ReducedScheme T) (x₁ : E) (g : Fin T → E)
    (oracle : E → E) :
    ∀ (k : ℕ) (hk : k ≤ R.m) (r : Fin R.m), r.1 < k →
      R.runOutputsAux x₁ g oracle R.m le_rfl r = R.runOutputsAux x₁ g oracle k hk r := by
  have hmono : ∀ (m n : ℕ) (hmn : m ≤ n) (hn : n ≤ R.m) (r : Fin R.m), r.1 < m →
      R.runOutputsAux x₁ g oracle n hn r = R.runOutputsAux x₁ g oracle m (hmn.trans hn) r := by
    intro m n hmn
    induction hmn with
    | refl => intro _ _ _; rfl
    | step hle ih =>
        rename_i k
        intro hk r hr
        simp only [runOutputsAux]
        have hne : r ≠ ⟨k, hk⟩ := fun heq ↦
          Nat.ne_of_lt (Nat.lt_of_lt_of_le hr hle) (congrArg Fin.val heq)
        simp only [hne, ↓reduceIte]
        exact ih (Nat.le_of_succ_le hk) r hr
  intro k hk r hr; exact hmono k R.m hk le_rfl r hr

/-- Query `q_r` issued by `R` at retained call `r : Fin R.m`. -/
def runQuery {T : ℕ} (R : ReducedScheme T) (x₁ : E) (g : Fin T → E) (oracle : E → E)
    (r : Fin R.m) : E :=
  (∑ t : Fin T, R.E r t • g t) + ∑ j : Fin R.m, R.B r j • (R.runOutputs x₁ g oracle j - x₁)

/-- Definitional formula for `ReducedScheme.runQuery`. -/
lemma runQuery_def {T : ℕ} (R : ReducedScheme T) (x₁ : E) (g : Fin T → E) (oracle : E → E)
    (r : Fin R.m) :
    R.runQuery x₁ g oracle r =
      (∑ t : Fin T, R.E r t • g t) +
        ∑ j : Fin R.m, R.B r j • (R.runOutputs x₁ g oracle j - x₁) := by rfl

/-- Each retained oracle output `runOutputs r` equals `oracle (runQuery r)`. -/
lemma runOutputs_apply {T : ℕ} (R : ReducedScheme T) (x₁ : E) (g : Fin T → E) (oracle : E → E)
    (r : Fin R.m) :
    R.runOutputs x₁ g oracle r = oracle (R.runQuery x₁ g oracle r) := by
  rw [runOutputs_def, R.runOutputsAux_eq_of_lt x₁ g oracle (r.1 + 1) r.2 r (Nat.lt_succ_self r.1)]
  simp only [runOutputsAux, ↓reduceIte]
  congr 1; rw [runQuery_def]
  have hr_eq : (⟨r.1, r.2⟩ : Fin R.m) = r := rfl
  rw [hr_eq]; congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hjr : j.1 < r.1
  · rw [R.runOutputs_def, R.runOutputsAux_eq_of_lt x₁ g oracle r.1 r.2.le j hjr]
  · rw [R.B_causal r j (by omega), zero_smul, zero_smul]

/-- Decision `x_t` played by `R` at round `t : Fin T`. -/
def runDecision {T : ℕ} (R : ReducedScheme T) (x₁ : E) (g : Fin T → E) (oracle : E → E)
    (t : Fin T) : E :=
  x₁ + ∑ r : Fin R.m, R.Gamma t r • (R.runOutputs x₁ g oracle r - x₁)

/-- Definitional formula for `ReducedScheme.runDecision`. -/
lemma runDecision_def {T : ℕ} (R : ReducedScheme T) (x₁ : E) (g : Fin T → E) (oracle : E → E)
    (t : Fin T) :
    R.runDecision x₁ g oracle t =
      x₁ + ∑ r : Fin R.m, R.Gamma t r • (R.runOutputs x₁ g oracle r - x₁) := by rfl

/-- Every decision of a `ReducedScheme` lies in any convex set containing `x₁` and the replies. -/
lemma runDecision_mem_convex {T : ℕ} (R : ReducedScheme T) (x₁ : E) (g : Fin T → E)
    (oracle : E → E) (C : Set E) (hC : Convex ℝ C) (hx₁ : x₁ ∈ C)
    (hv : ∀ r : Fin R.m, R.runOutputs x₁ g oracle r ∈ C) (t : Fin T) :
    R.runDecision x₁ g oracle t ∈ C := by
  let w₀ : ℝ := 1 - ∑ r : Fin R.m, R.Gamma t r
  have hw₀ : 0 ≤ w₀ := sub_nonneg.mpr (R.Gamma_sum_le_one t)
  have heq : R.runDecision x₁ g oracle t =
      w₀ • x₁ + ∑ r : Fin R.m, R.Gamma t r • R.runOutputs x₁ g oracle r := by
    simp only [runDecision_def, w₀, sub_smul, one_smul, smul_sub, Finset.sum_sub_distrib,
      ← Finset.sum_smul]
    abel
  rw [heq]
  let idx := Option (Fin R.m)
  let w : idx → ℝ := fun | none => w₀ | some r => R.Gamma t r
  let z : idx → E := fun | none => x₁ | some r => R.runOutputs x₁ g oracle r
  have hw_nonneg : ∀ i ∈ (Finset.univ : Finset idx), 0 ≤ w i := by
    rintro (_ | r) _ <;> [exact hw₀; exact R.Gamma_nonneg t r]
  have hw_sum : ∑ i ∈ (Finset.univ : Finset idx), w i = 1 := by
    rw [Fintype.sum_option]; simp [w, w₀]
  have hz_mem : ∀ i ∈ (Finset.univ : Finset idx), z i ∈ C := by
    rintro (_ | r) _ <;> [exact hx₁; exact hv r]
  have hmem := hC.sum_mem hw_nonneg hw_sum hz_mem
  rwa [Fintype.sum_option] at hmem

end ReducedScheme

end ReducedModel

section Canonicalization

private lemma sum_castSucc_ite_lt {k : ℕ} (s : Fin (k + 1)) (P : Fin (k + 1) → Prop)
    [DecidablePred P] (f : Fin (k + 1) → ℝ) :
    (∑ s₀ : Fin (k + 1), if s₀.1 < s.1 ∧ P s₀ then f s₀ else 0) =
      ∑ s₀ : Fin k, if s₀.1 < s.1 ∧ P s₀.castSucc then f s₀.castSucc else 0 := by
  rw [Fin.sum_univ_castSucc]
  have hlast : ¬ ((Fin.last k).1 < s.1) := by simp only [Fin.val_last]; omega
  simp only [hlast, false_and, ↓reduceIte, add_zero, Fin.val_castSucc]

private lemma sum_ite_smul {β E : Type*} [Fintype β] [DecidableEq β]
    [AddCommGroup E] [Module ℝ E] (a : β) (c : ℝ) (v : β → E) :
    (∑ j : β, (if a = j then c else 0) • v j) = c • v a := by
  have h :
      (∑ j : β, (if a = j then c else 0) • v j) =
        ∑ j : β, if a = j then c • v j else 0 :=
    Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> simp
  rw [h, Finset.sum_ite_eq]; simp

/-- Inductive prefix state at step `k ≤ T - 1` of the chronological canonicalization. -/
private structure PrefixState {T : ℕ} (S : FixedSchedule T) (k : ℕ) where
  hk_le : k ≤ T - 1
  m : ℕ
  m_le : m ≤ k
  tau : Fin m → Fin (T - 1)
  tau_lt : ∀ r : Fin m, (tau r).1 < k
  tau_strictMono : StrictMono tau
  E : Matrix (Fin m) (Fin T) ℝ
  B : Matrix (Fin m) (Fin m) ℝ
  E_causal : ∀ r : Fin m, ∀ t : Fin T, (tau r).1 < t.1 → E r t = 0
  B_causal : ∀ r j : Fin m, r.1 ≤ j.1 → B r j = 0
  zero_unique : ∀ r₁ r₂ : Fin m,
    (∀ t, E r₁ t = 0) → (∀ j, B r₁ j = 0) →
    (∀ t, E r₂ t = 0) → (∀ j, B r₂ j = 0) → r₁ = r₂
  no_pos_multiple : ∀ r₁ r₂ : Fin m, r₁ ≠ r₂ → ∀ c : ℝ, 0 < c →
    ¬ ((∀ t, E r₂ t = c * E r₁ t) ∧ (∀ j, B r₂ j = c * B r₁ j))
  rep : Fin k → Fin m
  rep_tau_le : ∀ s : Fin k, (tau (rep s)).1 ≤ s.1
  rep_spec : ∀ s : Fin k, ∃ c : ℝ, 0 < c ∧
    (∀ t : Fin T, S.eta ⟨s.1, s.2.trans_le hk_le⟩ t = c * E (rep s) t) ∧
    (∀ j : Fin m,
      (∑ s₀ : Fin k, if s₀.1 < s.1 ∧ rep s₀ = j then
        S.beta ⟨s.1, s.2.trans_le hk_le⟩ ⟨s₀.1, s₀.2.trans_le hk_le⟩ else 0) =
      c * B (rep s) j)

private def initPrefix {T : ℕ} (S : FixedSchedule T) : PrefixState S 0 where
  hk_le := Nat.zero_le _
  m := 0
  m_le := le_rfl
  tau := Fin.elim0
  tau_lt := fun r ↦ Fin.elim0 r
  tau_strictMono := fun a _ _ ↦ Fin.elim0 a
  E := fun r _ ↦ Fin.elim0 r
  B := fun r _ ↦ Fin.elim0 r
  E_causal := fun r ↦ Fin.elim0 r
  B_causal := fun r ↦ Fin.elim0 r
  zero_unique := fun r ↦ Fin.elim0 r
  no_pos_multiple := fun r ↦ Fin.elim0 r
  rep := Fin.elim0
  rep_tau_le := fun s ↦ Fin.elim0 s
  rep_spec := fun s ↦ Fin.elim0 s

private def keepRow {T : ℕ} {S : FixedSchedule T} {k : ℕ} (hk : k < T - 1)
    (st : PrefixState S k) (r₀ : Fin st.m)
    (hc : ∃ c : ℝ, 0 < c ∧
      (∀ t : Fin T, S.eta ⟨k, hk⟩ t = c * st.E r₀ t) ∧
      (∀ j : Fin st.m,
        (∑ s : Fin k, if st.rep s = j then S.beta ⟨k, hk⟩ ⟨s.1, s.2.trans hk⟩ else 0) =
          c * st.B r₀ j)) :
    PrefixState S (k + 1) where
  hk_le := hk
  m := st.m
  m_le := st.m_le.trans (Nat.le_succ k)
  tau := st.tau
  tau_lt := fun r ↦ (st.tau_lt r).trans (Nat.lt_succ_self k)
  tau_strictMono := st.tau_strictMono
  E := st.E
  B := st.B
  E_causal := st.E_causal
  B_causal := st.B_causal
  zero_unique := st.zero_unique
  no_pos_multiple := st.no_pos_multiple
  rep := fun s ↦ if hs : s.1 < k then st.rep ⟨s.1, hs⟩ else r₀
  rep_tau_le := fun s ↦ by
    by_cases hs : s.1 < k
    · simp only [hs, ↓reduceDIte]; exact st.rep_tau_le ⟨s.1, hs⟩
    · simp only [hs, ↓reduceDIte]; have hlt := st.tau_lt r₀; omega
  rep_spec := fun s ↦ by
    by_cases hs : s.1 < k
    · simp only [hs, ↓reduceDIte]
      rcases st.rep_spec ⟨s.1, hs⟩ with ⟨c, hc_pos, hE, hB⟩
      refine ⟨c, hc_pos, hE, fun j ↦ ?_⟩
      rw [sum_castSucc_ite_lt]
      refine (Finset.sum_congr rfl fun s₀ _ ↦ ?_).trans (hB j)
      simp only [Fin.val_castSucc, s₀.2, ↓reduceDIte]
    · simp only [hs, ↓reduceDIte]
      have hk_eq : s.1 = k := by omega
      rcases hc with ⟨c, hc_pos, hE, hB⟩
      refine ⟨c, hc_pos, fun t ↦ ?_, fun j ↦ ?_⟩
      · exact (congrArg (fun a ↦ S.eta a t) (Fin.ext hk_eq)).trans (hE t)
      · rw [sum_castSucc_ite_lt]
        refine (Finset.sum_congr rfl fun s₀ _ ↦ ?_).trans (hB j)
        have hlt_s : s₀.1 < s.1 := by omega
        simp only [Fin.val_castSucc, s₀.2, ↓reduceDIte, hlt_s, true_and]
        split_ifs
        · exact congrArg (fun a ↦ S.beta a _) (Fin.ext hk_eq)
        · rfl

private def appendRow {T : ℕ} {S : FixedSchedule T} {k : ℕ} (hk : k < T - 1)
    (st : PrefixState S k)
    (hzero : ¬ ((∃ r₀ : Fin st.m, (∀ t, st.E r₀ t = 0) ∧ (∀ j, st.B r₀ j = 0)) ∧
      (∀ t : Fin T, S.eta ⟨k, hk⟩ t = 0) ∧
      (∀ j : Fin st.m,
        (∑ s : Fin k, if st.rep s = j then S.beta ⟨k, hk⟩ ⟨s.1, s.2.trans hk⟩ else 0) = 0)))
    (hmult : ∀ (r₀ : Fin st.m) (c : ℝ), 0 < c →
      ¬ ((∀ t : Fin T, S.eta ⟨k, hk⟩ t = c * st.E r₀ t) ∧
        (∀ j : Fin st.m,
          (∑ s : Fin k, if st.rep s = j then S.beta ⟨k, hk⟩ ⟨s.1, s.2.trans hk⟩ else 0) =
            c * st.B r₀ j))) :
    PrefixState S (k + 1) :=
  let eCand : Fin T → ℝ := fun t ↦ S.eta ⟨k, hk⟩ t
  let bCand : Fin st.m → ℝ := fun j ↦
    ∑ s : Fin k, if st.rep s = j then S.beta ⟨k, hk⟩ ⟨s.1, s.2.trans hk⟩ else 0
  let tau' : Fin (st.m + 1) → Fin (T - 1) := fun r ↦
    if hr : r.1 < st.m then st.tau ⟨r.1, hr⟩ else ⟨k, hk⟩
  let E' : Matrix (Fin (st.m + 1)) (Fin T) ℝ := fun r t ↦
    if hr : r.1 < st.m then st.E ⟨r.1, hr⟩ t else eCand t
  let B' : Matrix (Fin (st.m + 1)) (Fin (st.m + 1)) ℝ := fun r j ↦
    if hr : r.1 < st.m then
      if hj : j.1 < st.m then st.B ⟨r.1, hr⟩ ⟨j.1, hj⟩ else 0
    else if hj : j.1 < st.m then bCand ⟨j.1, hj⟩ else 0
  let rep' : Fin (k + 1) → Fin (st.m + 1) := fun s ↦
    if hs : s.1 < k then (st.rep ⟨s.1, hs⟩).castSucc else Fin.last st.m
  { hk_le := hk
    m := st.m + 1
    m_le := Nat.succ_le_succ st.m_le
    tau := tau'
    tau_lt := fun r ↦ by
      dsimp [tau']; split_ifs with hr
      · exact (st.tau_lt ⟨r.1, hr⟩).trans (Nat.lt_succ_self k)
      · exact Nat.lt_succ_self k
    tau_strictMono := fun r₁ r₂ hr ↦ by
      dsimp [tau']
      by_cases h2 : r₂.1 < st.m
      · have h1 : r₁.1 < st.m := lt_trans hr h2
        simp only [h1, h2, ↓reduceDIte]; exact st.tau_strictMono (Fin.mk_lt_mk.mpr hr)
      · have h1 : r₁.1 < st.m := by omega
        simp only [h1, h2, ↓reduceDIte]; exact Fin.mk_lt_mk.mpr (st.tau_lt ⟨r₁.1, h1⟩)
    E := E'
    B := B'
    E_causal := fun r t ht ↦ by
      dsimp [E', tau'] at ht ⊢
      split_ifs with hr
      · simp only [hr, ↓reduceDIte] at ht; exact st.E_causal ⟨r.1, hr⟩ t ht
      · simp only [hr, ↓reduceDIte] at ht; exact S.eta_causal ⟨k, hk⟩ t ht
    B_causal := fun r j hrj ↦ by
      dsimp [B']
      split_ifs with hr hj <;> [exact st.B_causal ⟨r.1, hr⟩ ⟨j.1, hj⟩ hrj; rfl; omega; rfl]
    zero_unique := fun r₁ r₂ hE₁ hB₁ hE₂ hB₂ ↦ by
      by_cases h1 : r₁.1 < st.m <;> by_cases h2 : r₂.1 < st.m
      · exact Fin.ext (Fin.mk.inj (st.zero_unique ⟨r₁.1, h1⟩ ⟨r₂.1, h2⟩
          (fun t ↦ by simpa [E', h1] using hE₁ t)
          (fun j ↦ by simpa [B', h1, j.2] using hB₁ j.castSucc)
          (fun t ↦ by simpa [E', h2] using hE₂ t)
          (fun j ↦ by simpa [B', h2, j.2] using hB₂ j.castSucc)))
      · exact False.elim (hzero ⟨⟨⟨r₁.1, h1⟩, fun t ↦ by simpa [E', h1] using hE₁ t,
          fun j ↦ by simpa [B', h1, j.2] using hB₁ j.castSucc⟩,
          fun t ↦ by simpa [E', h2] using hE₂ t,
          fun j ↦ by simpa [B', h2, j.2] using hB₂ j.castSucc⟩)
      · exact False.elim (hzero ⟨⟨⟨r₂.1, h2⟩, fun t ↦ by simpa [E', h2] using hE₂ t,
          fun j ↦ by simpa [B', h2, j.2] using hB₂ j.castSucc⟩,
          fun t ↦ by simpa [E', h1] using hE₁ t,
          fun j ↦ by simpa [B', h1, j.2] using hB₁ j.castSucc⟩)
      · exact Fin.ext (by omega)
    no_pos_multiple := fun r₁ r₂ hne c hc ⟨hE, hB⟩ ↦ by
      by_cases h1 : r₁.1 < st.m <;> by_cases h2 : r₂.1 < st.m
      · refine st.no_pos_multiple ⟨r₁.1, h1⟩ ⟨r₂.1, h2⟩
          (fun heq ↦ hne (Fin.ext (Fin.mk.inj heq))) c hc
          ⟨fun t ↦ by simpa [E', h1, h2] using hE t,
           fun j ↦ by simpa [B', h1, h2, j.2] using hB j.castSucc⟩
      · refine hmult ⟨r₁.1, h1⟩ c hc
          ⟨fun t ↦ by simpa [E', h1, h2] using hE t,
           fun j ↦ by simpa [B', h1, h2, j.2] using hB j.castSucc⟩
      · refine hmult ⟨r₂.1, h2⟩ c⁻¹ (inv_pos.mpr hc) ⟨fun t ↦ ?_, fun j ↦ ?_⟩
        · have ht := hE t; simp only [E', h1, h2, ↓reduceDIte] at ht
          have hc0 : c ≠ 0 := hc.ne'
          calc eCand t = c⁻¹ * (c * eCand t) := by field_simp
            _ = c⁻¹ * st.E ⟨r₂.1, h2⟩ t := by rw [ht]
        · have hj := hB j.castSucc
          simp only [B', h1, h2, Fin.val_castSucc, j.2, ↓reduceDIte] at hj
          have hc0 : c ≠ 0 := hc.ne'
          calc bCand j = c⁻¹ * (c * bCand j) := by field_simp
            _ = c⁻¹ * st.B ⟨r₂.1, h2⟩ j := by rw [hj]
      · exact hne (Fin.ext (by omega))
    rep := rep'
    rep_tau_le := fun s ↦ by
      dsimp [rep', tau']
      by_cases hs : s.1 < k
      · simp only [hs, ↓reduceDIte, Fin.val_castSucc, Fin.is_lt]; exact st.rep_tau_le ⟨s.1, hs⟩
      · have hk_eq : s.1 = k := by omega
        have hnot : ¬ st.m < st.m := lt_irrefl _
        simp only [hs, ↓reduceDIte, Fin.val_last, hnot]; omega
    rep_spec := fun s ↦ by
      have hal : ∀ s₀ : Fin k, rep' s₀.castSucc = (st.rep s₀).castSucc := fun s₀ ↦ by
        simp [rep']
      by_cases hs : s.1 < k
      · rcases st.rep_spec ⟨s.1, hs⟩ with ⟨c, hc_pos, hE, hB⟩
        have hrep_s : rep' s = (st.rep ⟨s.1, hs⟩).castSucc := by simp [rep', hs]
        refine ⟨c, hc_pos, fun t ↦ ?_, fun j' ↦ ?_⟩
        · simp only [E', hrep_s, Fin.val_castSucc, Fin.is_lt, ↓reduceDIte]; exact hE t
        · rw [sum_castSucc_ite_lt]
          simp only [B', hrep_s, Fin.val_castSucc, Fin.is_lt, ↓reduceDIte]
          by_cases hj : j'.1 < st.m
          · simp only [hj, ↓reduceDIte]
            refine (Finset.sum_congr rfl fun s₀ _ ↦ ?_).trans (hB ⟨j'.1, hj⟩)
            have hiff : (st.rep s₀).castSucc = j' ↔ st.rep s₀ = ⟨j'.1, hj⟩ := by
              simp only [Fin.ext_iff, Fin.val_castSucc]
            rw [hal s₀]; simp only [hiff]
          · simp only [hj, ↓reduceDIte]; rw [mul_zero]
            refine Finset.sum_eq_zero fun s₀ _ ↦ ?_
            have hne : rep' s₀.castSucc ≠ j' := by
              rw [hal s₀]
              exact fun heq ↦ hj ((congrArg Fin.val heq) ▸ (st.rep s₀).2)
            simp [hne]
      · have hk_eq : s.1 = k := by omega
        have hrep_s : rep' s = Fin.last st.m := by simp [rep', hs]
        refine ⟨1, one_pos, fun t ↦ ?_, fun j' ↦ ?_⟩
        · have hnot : ¬ st.m < st.m := lt_irrefl _
          simp only [E', eCand, hrep_s, Fin.val_last, hnot, ↓reduceDIte, one_mul]
          exact congrArg (fun a ↦ S.eta a t) (Fin.ext hk_eq)
        · rw [sum_castSucc_ite_lt]
          have hnot : ¬ st.m < st.m := lt_irrefl _
          simp only [B', bCand, hrep_s, Fin.val_last, hnot, ↓reduceDIte, one_mul]
          by_cases hj : j'.1 < st.m
          · simp only [hj, ↓reduceDIte]
            refine Finset.sum_congr rfl fun s₀ _ ↦ ?_
            have hlt : s₀.1 < s.1 := by omega
            have hiff : (st.rep s₀).castSucc = j' ↔ st.rep s₀ = ⟨j'.1, hj⟩ := by
              simp only [Fin.ext_iff, Fin.val_castSucc]
            rw [hal s₀]; simp only [hlt, true_and, hiff]
            split_ifs
            · exact congrArg (fun a ↦ S.beta a _) (Fin.ext hk_eq)
            · rfl
          · simp only [hj, ↓reduceDIte]
            refine Finset.sum_eq_zero fun s₀ _ ↦ ?_
            have hne : rep' s₀.castSucc ≠ j' := by
              rw [hal s₀]
              exact fun heq ↦ hj ((congrArg Fin.val heq) ▸ (st.rep s₀).2)
            simp [hne] }

private def stepPrefix {T : ℕ} (S : FixedSchedule T) (k : ℕ) (hk : k < T - 1)
    (st : PrefixState S k) : PrefixState S (k + 1) := by
  classical
  let eCand : Fin T → ℝ := fun t ↦ S.eta ⟨k, hk⟩ t
  let bCand : Fin st.m → ℝ := fun j ↦
    ∑ s : Fin k, if st.rep s = j then S.beta ⟨k, hk⟩ ⟨s.1, s.2.trans hk⟩ else 0
  by_cases hCandZero : (∀ t, eCand t = 0) ∧ (∀ j, bCand j = 0)
  · by_cases hPrevZero : ∃ r₀ : Fin st.m, (∀ t, st.E r₀ t = 0) ∧ (∀ j, st.B r₀ j = 0)
    · refine keepRow hk st hPrevZero.choose ⟨1, one_pos, fun t ↦ ?_, fun j ↦ ?_⟩
      · have h1 : S.eta ⟨k, hk⟩ t = 0 := hCandZero.1 t
        rw [h1, (hPrevZero.choose_spec).1 t, mul_zero]
      · have h1 : bCand j = 0 := hCandZero.2 j
        change bCand j = 1 * st.B hPrevZero.choose j
        rw [h1, (hPrevZero.choose_spec).2 j, mul_zero]
    · refine appendRow hk st (fun ⟨h, _⟩ ↦ hPrevZero h) fun r₀ c hc ⟨hE, hB⟩ ↦ hPrevZero ?_
      refine ⟨r₀, fun t ↦ ?_, fun j ↦ ?_⟩
      · exact (mul_eq_zero.mp ((hE t).symm.trans (hCandZero.1 t))).resolve_left hc.ne'
      · exact (mul_eq_zero.mp ((hB j).symm.trans (hCandZero.2 j))).resolve_left hc.ne'
  · by_cases hMult : ∃ (r₀ : Fin st.m) (c : ℝ), 0 < c ∧
        (∀ t, eCand t = c * st.E r₀ t) ∧ (∀ j, bCand j = c * st.B r₀ j)
    · exact keepRow hk st hMult.choose hMult.choose_spec
    · exact appendRow hk st (fun ⟨_, h⟩ ↦ hCandZero h) fun r₀ c hc h ↦ hMult ⟨r₀, c, hc, h⟩

private def runPrefix {T : ℕ} (S : FixedSchedule T) :
    (k : ℕ) → k ≤ T - 1 → PrefixState S k
  | 0, _ => initPrefix S
  | k + 1, hk => stepPrefix S k hk (runPrefix S k (Nat.le_of_succ_le hk))

/-- Canonicalize a `FixedSchedule T` into a `ReducedScheme T` by chronologically merging
duplicate zero queries and positively proportional queries (`\ref{app-lem-canonicalization}`). -/
def canonicalize {T : ℕ} (S : FixedSchedule T) : ReducedScheme T :=
  let st := runPrefix S (T - 1) le_rfl
  { m := st.m
    m_le := st.m_le
    tau := st.tau
    tau_strictMono := st.tau_strictMono
    E := st.E
    B := st.B
    Gamma := fun t r ↦ ∑ s : Fin (T - 1), if st.rep s = r then S.gamma t s else 0
    E_causal := st.E_causal
    B_causal := st.B_causal
    Gamma_causal := fun t r htr ↦ Finset.sum_eq_zero fun s _ ↦ by
      split_ifs with hsr
      · subst hsr; exact S.gamma_causal t s (htr.trans (st.rep_tau_le s))
      · rfl
    Gamma_nonneg := fun t r ↦ Finset.sum_nonneg fun s _ ↦ by
      split_ifs <;> [exact S.gamma_nonneg t s; exact le_rfl]
    Gamma_sum_le_one := fun t ↦ by
      rw [Finset.sum_comm]
      have hsum :
          (∑ s : Fin (T - 1), ∑ r : Fin st.m, if st.rep s = r then S.gamma t s else 0) =
            ∑ s : Fin (T - 1), S.gamma t s :=
        Finset.sum_congr rfl fun s _ ↦ by
          simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      rw [hsum]; exact S.gamma_sum_le_one t
    zero_unique := st.zero_unique
    no_pos_multiple := st.no_pos_multiple }

/-- Alias map assigning each original call `s : Fin (T - 1)` of `S` to its retained
representative call in `canonicalize S`. -/
def canonicalizeAlias {T : ℕ} (S : FixedSchedule T) : Fin (T - 1) → Fin (canonicalize S).m :=
  (runPrefix S (T - 1) le_rfl).rep

/-- Formula for the reduced decision weights `(canonicalize S).Gamma`. -/
lemma canonicalize_Gamma {T : ℕ} (S : FixedSchedule T) (t : Fin T)
    (r : Fin (canonicalize S).m) :
    (canonicalize S).Gamma t r =
      ∑ s : Fin (T - 1), if canonicalizeAlias S s = r then S.gamma t s else 0 := by rfl

/-- Causality bound on the canonicalization alias map: `τ (canonicalizeAlias S s) ≤ s`. -/
lemma canonicalizeAlias_tau_le {T : ℕ} (S : FixedSchedule T) (s : Fin (T - 1)) :
    ((canonicalize S).tau (canonicalizeAlias S s)).1 ≤ s.1 :=
  (runPrefix S (T - 1) le_rfl).rep_tau_le s

/-- Against any positive-rescaling-invariant oracle, each original output `s` of `S` equals
the retained output `canonicalizeAlias S s` of `canonicalize S`. -/
theorem canonicalize_outputs_eq {T : ℕ} (S : FixedSchedule T)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x₁ : E) (g : Fin T → E) (oracle : E → E) (hor : IsPosScalingInvariant oracle) :
    ∀ s : Fin (T - 1),
      S.runOutputs x₁ g oracle s =
        (canonicalize S).runOutputs x₁ g oracle (canonicalizeAlias S s) := by
  let st := runPrefix S (T - 1) le_rfl
  let R := canonicalize S
  let al := canonicalizeAlias S
  have hmain : ∀ (n : ℕ) (s : Fin (T - 1)), s.1 < n →
      S.runOutputs x₁ g oracle s = R.runOutputs x₁ g oracle (al s) := by
    intro n; induction n with
    | zero => intro s hs; omega
    | succ n ih =>
        intro s hs
        rw [S.runOutputs_apply, R.runOutputs_apply]
        rcases st.rep_spec s with ⟨c, hc_pos, hE, hB⟩
        have hq : S.runQuery x₁ g oracle s = c • R.runQuery x₁ g oracle (al s) := by
          rw [S.runQuery_def, R.runQuery_def]
          have hE_sum :
              (∑ t : Fin T, S.eta s t • g t) = c • ∑ t : Fin T, R.E (al s) t • g t := by
            rw [Finset.smul_sum]
            refine Finset.sum_congr rfl fun t _ ↦ ?_
            have hEt : S.eta s t = c * R.E (al s) t := hE t
            rw [hEt, mul_smul]
          have hB_pre :
              (∑ s₀ : Fin (T - 1), S.beta s s₀ • (S.runOutputs x₁ g oracle s₀ - x₁)) =
                ∑ s₀ : Fin (T - 1), (if s₀.1 < s.1 then S.beta s s₀ else 0) •
                  (R.runOutputs x₁ g oracle (al s₀) - x₁) :=
            Finset.sum_congr rfl fun s₀ _ ↦ by
              by_cases hs₀ : s₀.1 < s.1
              · simp only [hs₀, ↓reduceIte]; rw [ih s₀ (by omega)]
              · simp only [hs₀, ↓reduceIte, S.beta_causal s s₀ (by omega), zero_smul]
          have hB_part :
              (∑ s₀ : Fin (T - 1), (if s₀.1 < s.1 then S.beta s s₀ else 0) •
                (R.runOutputs x₁ g oracle (al s₀) - x₁)) =
              ∑ s₀ : Fin (T - 1), ∑ j : Fin R.m,
                (if s₀.1 < s.1 ∧ al s₀ = j then S.beta s s₀ else 0) •
                  (R.runOutputs x₁ g oracle j - x₁) :=
            Finset.sum_congr rfl fun s₀ _ ↦ by
              by_cases hs₀ : s₀.1 < s.1
              · simp only [hs₀, ↓reduceIte, true_and]
                exact (sum_ite_smul (al s₀) (S.beta s s₀)
                  (fun j ↦ R.runOutputs x₁ g oracle j - x₁)).symm
              · simp [hs₀]
          have hB_sum :
              (∑ s₀ : Fin (T - 1), S.beta s s₀ • (S.runOutputs x₁ g oracle s₀ - x₁)) =
                c • ∑ j : Fin R.m, R.B (al s) j • (R.runOutputs x₁ g oracle j - x₁) := by
            rw [hB_pre, hB_part, Finset.sum_comm, Finset.smul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [← Finset.sum_smul]
            have hBj :
                (∑ s₀ : Fin (T - 1), if s₀.1 < s.1 ∧ al s₀ = j then S.beta s s₀ else 0) =
                  c * R.B (al s) j := hB j
            rw [hBj, mul_smul]
          rw [hE_sum, hB_sum, ← smul_add]
        rw [hq]; exact hor.smul hc_pos _
  intro s; exact hmain (T - 1) s s.2

/-- Against any positive-rescaling-invariant oracle, `S` and `canonicalize S` produce identical
played decisions at every round `t : Fin T`. -/
theorem canonicalize_decisions_eq {T : ℕ} (S : FixedSchedule T)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x₁ : E) (g : Fin T → E) (oracle : E → E) (hor : IsPosScalingInvariant oracle)
    (t : Fin T) :
    S.runDecision x₁ g oracle t = (canonicalize S).runDecision x₁ g oracle t := by
  let R := canonicalize S
  let al := canonicalizeAlias S
  rw [S.runDecision_def, R.runDecision_def]; congr 1
  have hout :
      (∑ s : Fin (T - 1), S.gamma t s • (S.runOutputs x₁ g oracle s - x₁)) =
        ∑ s : Fin (T - 1), S.gamma t s • (R.runOutputs x₁ g oracle (al s) - x₁) :=
    Finset.sum_congr rfl fun s _ ↦ by rw [canonicalize_outputs_eq S x₁ g oracle hor s]
  have hpart :
      (∑ s : Fin (T - 1), S.gamma t s • (R.runOutputs x₁ g oracle (al s) - x₁)) =
        ∑ s : Fin (T - 1), ∑ r : Fin R.m,
          (if al s = r then S.gamma t s else 0) • (R.runOutputs x₁ g oracle r - x₁) :=
    Finset.sum_congr rfl fun s _ ↦
      (sum_ite_smul (al s) (S.gamma t s) (fun r ↦ R.runOutputs x₁ g oracle r - x₁)).symm
  rw [hout, hpart, Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [← Finset.sum_smul, canonicalize_Gamma]

/-- **Lemma (Canonicalization, `\ref{app-lem-canonicalization}`)**:
Every fixed-coefficient one-call schedule `S` admits a reduced scheme `R : ReducedScheme T`
having identical played decisions against every positive-rescaling-invariant oracle,
nonnegative decision weights with row sums at most `1`, at most one zero query, and no two
distinct queries that are positive scalar multiples. -/
theorem lemma_canonicalization.{u} {T : ℕ} (S : FixedSchedule T) :
    ∃ R : ReducedScheme T,
      (∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
        (x₁ : E) (g : Fin T → E) (oracle : E → E),
        IsPosScalingInvariant oracle →
        ∀ t : Fin T, S.runDecision x₁ g oracle t = R.runDecision x₁ g oracle t) ∧
      (∀ t : Fin T, ∀ r : Fin R.m, 0 ≤ R.Gamma t r) ∧
      (∀ t : Fin T, ∑ r : Fin R.m, R.Gamma t r ≤ 1) ∧
      (∀ r₁ r₂ : Fin R.m,
        (∀ t, R.E r₁ t = 0) → (∀ j, R.B r₁ j = 0) →
        (∀ t, R.E r₂ t = 0) → (∀ j, R.B r₂ j = 0) → r₁ = r₂) ∧
      (∀ r₁ r₂ : Fin R.m, r₁ ≠ r₂ → ∀ c : ℝ, 0 < c →
        ¬ ((∀ t, R.E r₂ t = c * R.E r₁ t) ∧ (∀ j, R.B r₂ j = c * R.B r₁ j))) :=
  ⟨canonicalize S, fun x₁ g oracle hor t ↦ canonicalize_decisions_eq S x₁ g oracle hor t,
    (canonicalize S).Gamma_nonneg, (canonicalize S).Gamma_sum_le_one,
    (canonicalize S).zero_unique, (canonicalize S).no_pos_multiple⟩

end Canonicalization

section WeightQuantities

/-- Row Euclidean norm `a_t = (∑_r Γ_{tr}^2)^{1/2}` of reduced decision weights at round `t`. -/
def rowNorm {T : ℕ} (R : ReducedScheme T) (t : Fin T) : ℝ :=
  Real.sqrt (∑ r : Fin R.m, R.Gamma t r ^ 2)

/-- Definitional formula for `rowNorm`. -/
lemma rowNorm_def {T : ℕ} (R : ReducedScheme T) (t : Fin T) :
    rowNorm R t = Real.sqrt (∑ r : Fin R.m, R.Gamma t r ^ 2) := by rfl

/-- Nonnegativity of `rowNorm`. -/
lemma rowNorm_nonneg {T : ℕ} (R : ReducedScheme T) (t : Fin T) : 0 ≤ rowNorm R t :=
  Real.sqrt_nonneg _

/-- Squared row Euclidean norm `a_t^2 = ∑_r Γ_{tr}^2`. -/
lemma rowNorm_sq {T : ℕ} (R : ReducedScheme T) (t : Fin T) :
    rowNorm R t ^ 2 = ∑ r : Fin R.m, R.Gamma t r ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Total row Euclidean norm `A = ∑_t a_t`. -/
def totalRowNorm {T : ℕ} (R : ReducedScheme T) : ℝ := ∑ t : Fin T, rowNorm R t

/-- Definitional formula for `totalRowNorm`. -/
lemma totalRowNorm_def {T : ℕ} (R : ReducedScheme T) :
    totalRowNorm R = ∑ t : Fin T, rowNorm R t := by rfl

/-- Nonnegativity of `totalRowNorm`. -/
lemma totalRowNorm_nonneg {T : ℕ} (R : ReducedScheme T) : 0 ≤ totalRowNorm R :=
  Finset.sum_nonneg fun t _ ↦ rowNorm_nonneg R t

/-- Stale mass `h_{t,k} = 1 - ∑_{r : k ≤ τ_r < t} Γ_{tr}`: decision weight remaining on the
initial point and on outputs from rounds strictly before cutoff `k`. -/
def staleMass {T : ℕ} (R : ReducedScheme T) (t k : Fin T) : ℝ :=
  1 - ∑ r : Fin R.m, if k.1 ≤ (R.tau r).1 ∧ (R.tau r).1 < t.1 then R.Gamma t r else 0

/-- Definitional formula for `staleMass`. -/
lemma staleMass_def {T : ℕ} (R : ReducedScheme T) (t k : Fin T) :
    staleMass R t k =
      1 - ∑ r : Fin R.m, if k.1 ≤ (R.tau r).1 ∧ (R.tau r).1 < t.1 then R.Gamma t r else 0 := by
  rfl

/-- At cutoff `k = t`, the stale mass equals `1`. -/
@[simp]
lemma staleMass_self {T : ℕ} (R : ReducedScheme T) (t : Fin T) : staleMass R t t = 1 := by
  rw [staleMass_def]
  have hzero :
      (∑ r : Fin R.m, if t.1 ≤ (R.tau r).1 ∧ (R.tau r).1 < t.1 then R.Gamma t r else 0) = 0 :=
    Finset.sum_eq_zero fun r _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)
  rw [hzero, sub_zero]

/-- Upper bound `h_{t,k} ≤ 1`. -/
lemma staleMass_le_one {T : ℕ} (R : ReducedScheme T) (t k : Fin T) : staleMass R t k ≤ 1 := by
  rw [staleMass_def]
  have hnonneg :
      0 ≤ ∑ r : Fin R.m,
        if k.1 ≤ (R.tau r).1 ∧ (R.tau r).1 < t.1 then R.Gamma t r else 0 :=
    Finset.sum_nonneg fun r _ ↦ by split_ifs <;> [exact R.Gamma_nonneg t r; exact le_rfl]
  linarith

/-- Nonnegativity `0 ≤ h_{t,k}`. -/
lemma staleMass_nonneg {T : ℕ} (R : ReducedScheme T) (t k : Fin T) : 0 ≤ staleMass R t k := by
  rw [staleMass_def]
  have hle :
      (∑ r : Fin R.m, if k.1 ≤ (R.tau r).1 ∧ (R.tau r).1 < t.1 then R.Gamma t r else 0) ≤
        ∑ r : Fin R.m, R.Gamma t r :=
    Finset.sum_le_sum fun r _ ↦ by split_ifs <;> [exact le_rfl; exact R.Gamma_nonneg t r]
  linarith [R.Gamma_sum_le_one t]

/-- Sum of squared stale masses `s_t = ∑_{k ≤ t} h_{t,k}^2` at round `t`. -/
def staleMassSqSum {T : ℕ} (R : ReducedScheme T) (t : Fin T) : ℝ :=
  ∑ k : Fin T, if k.1 ≤ t.1 then (staleMass R t k) ^ 2 else 0

/-- Definitional formula for `staleMassSqSum`. -/
lemma staleMassSqSum_def {T : ℕ} (R : ReducedScheme T) (t : Fin T) :
    staleMassSqSum R t = ∑ k : Fin T, if k.1 ≤ t.1 then (staleMass R t k) ^ 2 else 0 := by rfl

/-- Nonnegativity of `staleMassSqSum`. -/
lemma staleMassSqSum_nonneg {T : ℕ} (R : ReducedScheme T) (t : Fin T) :
    0 ≤ staleMassSqSum R t := by
  rw [staleMassSqSum_def]
  exact Finset.sum_nonneg fun k _ ↦ by split_ifs <;> [exact sq_nonneg _; exact le_rfl]

/-- Harmonic-potential temporal lower bound `F(Γ) = T^{-1/2} ∑_t √(s_t)`. -/
def temporalBound {T : ℕ} (R : ReducedScheme T) : ℝ :=
  (T : ℝ) ^ (-(1 / 2 : ℝ)) * ∑ t : Fin T, Real.sqrt (staleMassSqSum R t)

/-- Definitional formula for `temporalBound`. -/
lemma temporalBound_def {T : ℕ} (R : ReducedScheme T) :
    temporalBound R =
      (T : ℝ) ^ (-(1 / 2 : ℝ)) * ∑ t : Fin T, Real.sqrt (staleMassSqSum R t) := by rfl

/-- Nonnegativity of `temporalBound`. -/
lemma temporalBound_nonneg {T : ℕ} (R : ReducedScheme T) : 0 ≤ temporalBound R := by
  rw [temporalBound_def]
  exact mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg T) _)
    (Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _)

end WeightQuantities

end Papers.arxiv_2609_38375
