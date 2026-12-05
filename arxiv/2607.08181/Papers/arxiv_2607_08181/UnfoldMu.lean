module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabian Lehr, Florian Bruse, "Finite
   Convergence of the Modal Mu-Calculus on Almost-Periodic Words", arXiv:2607.08181,
   https://arxiv.org/abs/2607.08181. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Data.OmegaSequence.Defs
public import Papers.arxiv_2607_08181.NNF

import Mathlib.Data.Set.Lattice.Indexed
import Mathlib.Data.Set.Lattice.Order

/-!
# Partial `μ`-Unfolding and Capture-Avoiding Substitution for `NNF`

Defines `NNF.unfoldMu`, which unfolds only least-fixpoint (`μ`) binders to depth `n` while
preserving all greatest-fixpoint (`ν`) binders, and proves capture-avoiding substitution semantics
together with soundness `NNF.semClosed_unfoldMu_le`. These properties provide the one-sided
certificate reduction used for Semenov's decidability theorem on effectively almost-periodic words.

## Main definitions

* `NNF.IsNuOnly`: predicate characterizing `NNF` formulas with no `μ`-binders.
* `NNF.unfoldMu`: partial bottom-up unfolding replacing only `μ`-binders by `n` iterations.

## Main results

* `NNF.isNuOnly_unfoldMu`, `NNF.isNuOnly_renameUnique`: `unfoldMu` yields `ν`-only formulas
  preserved by `renameUnique`.
* `NNF.sem_substEnv_of_avoid`, `NNF.sem_iterSubst_succ_of_avoid`,
  `NNF.sem_iterSubst_mu_mono_of_avoid`: capture-avoiding substitution and monotonicity.
* `NNF.semClosed_unfoldMu_le`: soundness of partial `μ`-unfolding for well-named closed formulas.
-/

public section

namespace Papers.arxiv_2607_08181

open Cslib Cslib.ωSequence

universe u v

variable {α : Type u} {Var : Type v}

namespace NNF

/-- Predicate that an `NNF` formula contains no least-fixpoint (`μ`) binders. -/
def IsNuOnly : NNF α Var → Prop
  | .bot | .top | .atom _ | .natom _ | .var _ => True
  | .or φ ψ | .and φ ψ => IsNuOnly φ ∧ IsNuOnly ψ
  | .next φ => IsNuOnly φ
  | .fp .mu _ _ => False
  | .fp .nu _ φ => IsNuOnly φ

theorem isNuOnly_or_iff {φ ψ : NNF α Var} : (NNF.or φ ψ).IsNuOnly ↔ φ.IsNuOnly ∧ ψ.IsNuOnly :=
  Iff.rfl
theorem isNuOnly_and_iff {φ ψ : NNF α Var} : (NNF.and φ ψ).IsNuOnly ↔ φ.IsNuOnly ∧ ψ.IsNuOnly :=
  Iff.rfl
@[simp] theorem isNuOnly_next_iff (φ : NNF α Var) : (NNF.next φ).IsNuOnly ↔ φ.IsNuOnly := Iff.rfl
@[simp] theorem isNuOnly_fp_nu_iff (X : Var) (φ : NNF α Var) :
    (NNF.fp .nu X φ).IsNuOnly ↔ φ.IsNuOnly := Iff.rfl
@[simp] theorem not_isNuOnly_fp_mu (X : Var) (φ : NNF α Var) :
    ¬ (NNF.fp .mu X φ).IsNuOnly := by rw [IsNuOnly]; exact id

/-- Partial bottom-up unfolding replacing only `μ`-binders by `n` iterations from `⊥` while
retaining all `ν`-binders intact. -/
noncomputable def unfoldMu (n : ℕ) : NNF α Var → NNF α Var
  | .bot => .bot
  | .top => .top
  | .atom a => .atom a
  | .natom a => .natom a
  | .or φ ψ => .or (unfoldMu n φ) (unfoldMu n ψ)
  | .and φ ψ => .and (unfoldMu n φ) (unfoldMu n ψ)
  | .next φ => .next (unfoldMu n φ)
  | .var X => .var X
  | .fp .mu X φ => iterSubst n X (unfoldMu n φ) .bot
  | .fp .nu X φ => .fp .nu X (unfoldMu n φ)

@[simp] theorem unfoldMu_bot (n : ℕ) : (NNF.bot : NNF α Var).unfoldMu n = .bot := by rw [unfoldMu]
@[simp] theorem unfoldMu_top (n : ℕ) : (NNF.top : NNF α Var).unfoldMu n = .top := by rw [unfoldMu]
@[simp] theorem unfoldMu_atom (n : ℕ) (a : α) :
    (NNF.atom a : NNF α Var).unfoldMu n = .atom a := by rw [unfoldMu]
@[simp] theorem unfoldMu_natom (n : ℕ) (a : α) :
    (NNF.natom a : NNF α Var).unfoldMu n = .natom a := by rw [unfoldMu]
@[simp] theorem unfoldMu_or (n : ℕ) (φ ψ : NNF α Var) :
    (NNF.or φ ψ).unfoldMu n = .or (φ.unfoldMu n) (ψ.unfoldMu n) := by rw [unfoldMu]
@[simp] theorem unfoldMu_and (n : ℕ) (φ ψ : NNF α Var) :
    (NNF.and φ ψ).unfoldMu n = .and (φ.unfoldMu n) (ψ.unfoldMu n) := by rw [unfoldMu]
@[simp] theorem unfoldMu_next (n : ℕ) (φ : NNF α Var) :
    (NNF.next φ).unfoldMu n = .next (φ.unfoldMu n) := by rw [unfoldMu]
@[simp] theorem unfoldMu_var (n : ℕ) (X : Var) :
    (NNF.var X : NNF α Var).unfoldMu n = .var X := by rw [unfoldMu]
@[simp] theorem unfoldMu_fp_mu (n : ℕ) (X : Var) (φ : NNF α Var) :
    (NNF.fp .mu X φ).unfoldMu n = iterSubst n X (φ.unfoldMu n) .bot := by rw [unfoldMu]
@[simp] theorem unfoldMu_fp_nu (n : ℕ) (X : Var) (φ : NNF α Var) :
    (NNF.fp .nu X φ).unfoldMu n = .fp .nu X (φ.unfoldMu n) := by rw [unfoldMu]

theorem isNuOnly_substEnv {σ : Var → NNF α Var} {φ : NNF α Var}
    (hφ : φ.IsNuOnly) (hσ : ∀ X, (σ X).IsNuOnly) : (substEnv σ φ).IsNuOnly := by
  induction φ generalizing σ with
  | bot | top | atom _ | natom _ => simp [IsNuOnly]
  | or a b iha ihb =>
    rw [substEnv_or, isNuOnly_or_iff]; exact ⟨iha hφ.1 hσ, ihb hφ.2 hσ⟩
  | and a b iha ihb =>
    rw [substEnv_and, isNuOnly_and_iff]; exact ⟨iha hφ.1 hσ, ihb hφ.2 hσ⟩
  | next a iha => rw [substEnv_next, isNuOnly_next_iff]; exact iha hφ hσ
  | var X => simpa using hσ X
  | fp op Y a iha =>
    cases op with
    | mu => exact False.elim hφ
    | nu =>
      simp only [substEnv_fp, isNuOnly_fp_nu_iff]
      refine iha hφ fun Z ↦ ?_
      by_cases hZY : Z = Y
      · subst hZY; simp [IsNuOnly]
      · simpa [updateEnv_of_ne _ _ hZY] using hσ Z

theorem isNuOnly_iterSubst {n : ℕ} {X : Var} {ψ base : NNF α Var}
    (hψ : ψ.IsNuOnly) (hbase : base.IsNuOnly) : (iterSubst n X ψ base).IsNuOnly := by
  induction n with
  | zero => simpa using hbase
  | succ m ihm =>
    rw [iterSubst_succ, subst_eq_substEnv]
    refine isNuOnly_substEnv hψ fun Z ↦ ?_
    by_cases hZX : Z = X
    · subst hZX; simpa using ihm
    · simp [updateEnv_of_ne _ _ hZX, IsNuOnly]

theorem isNuOnly_unfoldMu (n : ℕ) (φ : NNF α Var) : (φ.unfoldMu n).IsNuOnly := by
  induction φ with
  | bot | top | atom _ | natom _ | var _ => simp [IsNuOnly]
  | or a b iha ihb | and a b iha ihb => exact ⟨iha, ihb⟩
  | next a iha => exact iha
  | fp op X a iha =>
    cases op with
    | nu => exact iha
    | mu =>
      simp only [unfoldMu_fp_mu]
      exact isNuOnly_iterSubst iha (by simp [IsNuOnly])

theorem isNuOnly_renameAux (env : Var → ℕ) (next : ℕ) {φ : NNF α Var}
    (h : φ.IsNuOnly) : (renameAux env next φ).1.IsNuOnly := by
  induction φ generalizing env next with
  | bot | top | atom _ | natom _ | var _ => simp [IsNuOnly]
  | or a b iha ihb =>
    rw [renameAux_or]; exact ⟨iha env next h.1, ihb env _ h.2⟩
  | and a b iha ihb =>
    rw [renameAux_and]; exact ⟨iha env next h.1, ihb env _ h.2⟩
  | next a iha => rw [renameAux_next]; exact iha env next h
  | fp op X a iha =>
    cases op with
    | mu => exact False.elim h
    | nu => rw [renameAux_fp]; exact iha (updateEnv env X next) (next + 1) h

theorem isNuOnly_renameUnique {φ : NNF α Var} (h : φ.IsNuOnly) : φ.renameUnique.IsNuOnly := by
  rw [renameUnique_eq]
  exact isNuOnly_renameAux (fun _ ↦ 0) 0 h

theorem freeVars_substEnv_subset {σ : Var → NNF α Var} {φ : NNF α Var} :
    (substEnv σ φ).freeVars ⊆ ⋃ X ∈ φ.freeVars, (σ X).freeVars := by
  induction φ generalizing σ with
  | bot | top | atom _ | natom _ => simp
  | or a b iha ihb =>
    intro Z hZ
    rw [substEnv_or, freeVars_or] at hZ
    rcases hZ with h1 | h2
    · obtain ⟨X, hX, hZX⟩ := Set.mem_iUnion₂.mp (iha h1)
      exact Set.mem_iUnion₂.mpr ⟨X, by rw [freeVars_or]; exact Or.inl hX, hZX⟩
    · obtain ⟨X, hX, hZX⟩ := Set.mem_iUnion₂.mp (ihb h2)
      exact Set.mem_iUnion₂.mpr ⟨X, by rw [freeVars_or]; exact Or.inr hX, hZX⟩
  | and a b iha ihb =>
    intro Z hZ
    rw [substEnv_and, freeVars_and] at hZ
    rcases hZ with h1 | h2
    · obtain ⟨X, hX, hZX⟩ := Set.mem_iUnion₂.mp (iha h1)
      exact Set.mem_iUnion₂.mpr ⟨X, by rw [freeVars_and]; exact Or.inl hX, hZX⟩
    · obtain ⟨X, hX, hZX⟩ := Set.mem_iUnion₂.mp (ihb h2)
      exact Set.mem_iUnion₂.mpr ⟨X, by rw [freeVars_and]; exact Or.inr hX, hZX⟩
  | next a iha => simpa using iha
  | var X =>
    intro Z hZ
    rw [substEnv_var_apply] at hZ
    exact Set.mem_iUnion₂.mpr ⟨X, by simp, hZ⟩
  | fp _ Y a iha =>
    intro Z hZ
    rw [substEnv_fp, freeVars_fp] at hZ
    obtain ⟨hZ, hZY⟩ := hZ
    obtain ⟨X, hX, hZX⟩ := Set.mem_iUnion₂.mp (iha hZ)
    by_cases hXY : X = Y
    · subst hXY; simp only [updateEnv_self, freeVars_var, Set.mem_singleton_iff] at hZX
      exact False.elim (hZY hZX)
    · simp only [updateEnv_of_ne _ _ hXY] at hZX
      exact Set.mem_iUnion₂.mpr ⟨X, by rw [freeVars_fp]; exact ⟨hX, hXY⟩, hZX⟩

theorem boundVars_substEnv_subset {σ : Var → NNF α Var} {φ : NNF α Var} :
    (substEnv σ φ).boundVars ⊆ φ.boundVars ∪ ⋃ X ∈ φ.freeVars, (σ X).boundVars := by
  induction φ generalizing σ with
  | bot | top | atom _ | natom _ => simp
  | or a b iha ihb =>
    intro Z hZ
    rw [substEnv_or, boundVars_or] at hZ
    rw [boundVars_or, freeVars_or]
    rcases hZ with h1 | h2
    · rcases iha h1 with hb | hf
      · exact Or.inl (Or.inl hb)
      · obtain ⟨X, hX, hZX⟩ := Set.mem_iUnion₂.mp hf
        exact Or.inr (Set.mem_iUnion₂.mpr ⟨X, Or.inl hX, hZX⟩)
    · rcases ihb h2 with hb | hf
      · exact Or.inl (Or.inr hb)
      · obtain ⟨X, hX, hZX⟩ := Set.mem_iUnion₂.mp hf
        exact Or.inr (Set.mem_iUnion₂.mpr ⟨X, Or.inr hX, hZX⟩)
  | and a b iha ihb =>
    intro Z hZ
    rw [substEnv_and, boundVars_and] at hZ
    rw [boundVars_and, freeVars_and]
    rcases hZ with h1 | h2
    · rcases iha h1 with hb | hf
      · exact Or.inl (Or.inl hb)
      · obtain ⟨X, hX, hZX⟩ := Set.mem_iUnion₂.mp hf
        exact Or.inr (Set.mem_iUnion₂.mpr ⟨X, Or.inl hX, hZX⟩)
    · rcases ihb h2 with hb | hf
      · exact Or.inl (Or.inr hb)
      · obtain ⟨X, hX, hZX⟩ := Set.mem_iUnion₂.mp hf
        exact Or.inr (Set.mem_iUnion₂.mpr ⟨X, Or.inr hX, hZX⟩)
  | next a iha => simpa using iha
  | var X =>
    intro Z hZ
    rw [substEnv_var_apply] at hZ
    exact Or.inr (Set.mem_iUnion₂.mpr ⟨X, by simp, hZ⟩)
  | fp _ Y a iha =>
    intro Z hZ
    rw [substEnv_fp, boundVars_fp] at hZ
    rw [boundVars_fp, freeVars_fp]
    rcases hZ with rfl | hZ
    · exact Or.inl (Or.inl rfl)
    · rcases iha hZ with hb | hf
      · exact Or.inl (Or.inr hb)
      · obtain ⟨X, hX, hZX⟩ := Set.mem_iUnion₂.mp hf
        by_cases hXY : X = Y
        · subst hXY; simp at hZX
        · simp only [updateEnv_of_ne _ _ hXY] at hZX
          exact Or.inr (Set.mem_iUnion₂.mpr ⟨X, ⟨hX, hXY⟩, hZX⟩)

theorem freeVars_iterSubst_subset {n : ℕ} {X : Var} {ψ base : NNF α Var} :
    (iterSubst n X ψ base).freeVars ⊆ (ψ.freeVars \ {X}) ∪ base.freeVars := by
  induction n with
  | zero => rw [iterSubst_zero]; exact Set.subset_union_right
  | succ m ihm =>
    intro Z hZ
    rw [iterSubst_succ, subst_eq_substEnv] at hZ
    obtain ⟨Y, hY, hZY⟩ := Set.mem_iUnion₂.mp (freeVars_substEnv_subset hZ)
    by_cases hYX : Y = X
    · subst hYX; simp only [updateEnv_self] at hZY; exact ihm hZY
    · simp only [updateEnv_of_ne _ _ hYX, freeVars_var, Set.mem_singleton_iff] at hZY
      subst hZY; exact Or.inl ⟨hY, hYX⟩

theorem boundVars_iterSubst_subset {n : ℕ} {X : Var} {ψ base : NNF α Var} :
    (iterSubst n X ψ base).boundVars ⊆ ψ.boundVars ∪ base.boundVars := by
  induction n with
  | zero => rw [iterSubst_zero]; exact Set.subset_union_right
  | succ m ihm =>
    intro Z hZ
    rw [iterSubst_succ, subst_eq_substEnv] at hZ
    rcases boundVars_substEnv_subset hZ with hb | hf
    · exact Or.inl hb
    · obtain ⟨Y, _, hZY⟩ := Set.mem_iUnion₂.mp hf
      by_cases hYX : Y = X
      · subst hYX; simp only [updateEnv_self] at hZY; exact ihm hZY
      · simp [updateEnv_of_ne _ _ hYX] at hZY

theorem freeVars_unfoldMu_subset (n : ℕ) (φ : NNF α Var) :
    (φ.unfoldMu n).freeVars ⊆ φ.freeVars := by
  induction φ with
  | bot | top | atom _ | natom _ | var _ => simp
  | or _ _ iha ihb => simpa using Set.union_subset_union iha ihb
  | and _ _ iha ihb => simpa using Set.union_subset_union iha ihb
  | next _ iha => simpa using iha
  | fp op X a iha =>
    cases op with
    | nu =>
      rw [unfoldMu_fp_nu, freeVars_fp, freeVars_fp]
      exact Set.sdiff_subset_sdiff_left iha
    | mu =>
      simp only [unfoldMu_fp_mu, freeVars_fp]
      refine freeVars_iterSubst_subset.trans ?_
      rw [freeVars_bot, Set.union_empty]
      exact Set.sdiff_subset_sdiff_left iha

theorem boundVars_unfoldMu_subset (n : ℕ) (φ : NNF α Var) :
    (φ.unfoldMu n).boundVars ⊆ φ.boundVars := by
  induction φ with
  | bot | top | atom _ | natom _ | var _ => simp
  | or _ _ iha ihb => simpa using Set.union_subset_union iha ihb
  | and _ _ iha ihb => simpa using Set.union_subset_union iha ihb
  | next _ iha => simpa using iha
  | fp op X a iha =>
    cases op with
    | nu =>
      rw [unfoldMu_fp_nu, boundVars_fp, boundVars_fp]
      exact Set.insert_subset_insert iha
    | mu =>
      simp only [unfoldMu_fp_mu, boundVars_fp]
      refine boundVars_iterSubst_subset.trans ?_
      rw [boundVars_bot, Set.union_empty]
      exact iha.trans (Set.subset_insert X _)

theorem sem_substEnv_of_avoid (w : ωSequence α) (env : Var → Set ℕ)
    (σ : Var → NNF α Var) {φ : NNF α Var}
    (havoid : ∀ X ∈ φ.freeVars, σ X ≠ .var X → Disjoint (σ X).freeVars φ.boundVars) :
    sem w env (substEnv σ φ) = sem w (fun X ↦ sem w env (σ X)) φ := by
  induction φ generalizing env σ with
  | bot | top | atom _ | natom _ | var _ => simp
  | or a b iha ihb =>
    simp only [substEnv_or, sem_or]
    rw [iha env σ fun X hX hne ↦
        (havoid X (by rw [freeVars_or]; exact Or.inl hX) hne).mono_right
          (by rw [boundVars_or]; exact Set.subset_union_left),
      ihb env σ fun X hX hne ↦
        (havoid X (by rw [freeVars_or]; exact Or.inr hX) hne).mono_right
          (by rw [boundVars_or]; exact Set.subset_union_right)]
  | and a b iha ihb =>
    simp only [substEnv_and, sem_and]
    rw [iha env σ fun X hX hne ↦
        (havoid X (by rw [freeVars_and]; exact Or.inl hX) hne).mono_right
          (by rw [boundVars_and]; exact Set.subset_union_left),
      ihb env σ fun X hX hne ↦
        (havoid X (by rw [freeVars_and]; exact Or.inr hX) hne).mono_right
          (by rw [boundVars_and]; exact Set.subset_union_right)]
  | next a iha =>
    simp only [substEnv_next, sem_next, iha env σ (by simpa using havoid)]
  | fp op Y a iha =>
    have hbody : ∀ S : Set ℕ,
        sem w (updateEnv env Y S) (substEnv (updateEnv σ Y (.var Y)) a) =
          sem w (updateEnv (fun X ↦ sem w env (σ X)) Y S) a := by
      intro S
      rw [iha (updateEnv env Y S) (updateEnv σ Y (.var Y))]
      · apply sem_congr
        intro X hX
        by_cases hXY : X = Y
        · subst hXY; simp
        · simp only [updateEnv_of_ne _ _ hXY]
          by_cases hσX : σ X = .var X
          · simp [hσX, updateEnv_of_ne _ _ hXY]
          · apply sem_congr
            intro Z hZ
            have hZY : Z ≠ Y := by
              rintro rfl
              have hdisj := havoid X (by rw [freeVars_fp]; exact ⟨hX, hXY⟩) hσX
              exact Set.disjoint_left.mp hdisj hZ (by rw [boundVars_fp]; exact Set.mem_insert Z _)
            exact updateEnv_of_ne env S hZY
      · intro X hX hne
        by_cases hXY : X = Y
        · subst hXY; simp at hne
        · simp only [updateEnv_of_ne _ _ hXY] at hne ⊢
          exact (havoid X (by rw [freeVars_fp]; exact ⟨hX, hXY⟩) hne).mono_right
            (by rw [boundVars_fp]; exact Set.subset_insert Y _)
    cases op <;> simp only [substEnv_fp, sem_fp_mu, sem_fp_nu, hbody]

theorem sem_subst_of_avoid (w : ωSequence α) (env : Var → Set ℕ) (X : Var)
    {r φ : NNF α Var} (havoid : Disjoint r.freeVars φ.boundVars) :
    sem w env (subst X r φ) = sem w (updateEnv env X (sem w env r)) φ := by
  rw [subst_eq_substEnv, sem_substEnv_of_avoid w env]
  · congr 1; funext Y
    by_cases hYX : Y = X
    · subst hYX; simp
    · simp [updateEnv_of_ne _ _ hYX]
  · intro Z _ hne
    by_cases hZX : Z = X
    · subst hZX; simpa using havoid
    · simp [updateEnv_of_ne _ _ hZX] at hne

theorem sem_iterSubst_succ_of_avoid (w : ωSequence α) (env : Var → Set ℕ) (n : ℕ)
    (X : Var) {ψ : NNF α Var} (havoid : Disjoint (ψ.freeVars \ {X}) ψ.boundVars) :
    sem w env (iterSubst (n + 1) X ψ .bot) =
      sem w (updateEnv env X (sem w env (iterSubst n X ψ .bot))) ψ := by
  rw [iterSubst_succ]
  apply sem_subst_of_avoid
  refine havoid.mono_left ?_
  refine freeVars_iterSubst_subset.trans ?_
  rw [freeVars_bot, Set.union_empty]

theorem sem_iterSubst_mu_mono_of_avoid (w : ωSequence α) (env : Var → Set ℕ) (X : Var)
    {ψ : NNF α Var} (havoid : Disjoint (ψ.freeVars \ {X}) ψ.boundVars) {m n : ℕ} (hmn : m ≤ n) :
    sem w env (iterSubst m X ψ .bot) ⊆ sem w env (iterSubst n X ψ .bot) := by
  induction m generalizing n with
  | zero => simp
  | succ m ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [sem_iterSubst_succ_of_avoid w env m X havoid,
        sem_iterSubst_succ_of_avoid w env n X havoid]
      exact sem_mono w (fun Y ↦ by
        by_cases hYX : Y = X
        · subst hYX; simpa using ih (by omega)
        · simp [updateEnv_of_ne _ _ hYX]) ψ

theorem sem_iterSubst_mu_le_fp_of_avoid (w : ωSequence α) (env : Var → Set ℕ)
    (n : ℕ) (X : Var) {ψ : NNF α Var} (havoid : Disjoint (ψ.freeVars \ {X}) ψ.boundVars) :
    sem w env (iterSubst n X ψ .bot) ⊆ sem w env (.fp .mu X ψ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sem_iterSubst_succ_of_avoid w env n X havoid, sem_fp_unfold w env .mu X ψ]
    exact sem_mono w (fun Y ↦ by
      by_cases hYX : Y = X
      · subst hYX; simpa using ih
      · simp [updateEnv_of_ne _ _ hYX]) ψ

theorem sem_unfoldMu_le_of_wellNamed (w : ωSequence α) (n : ℕ) :
    ∀ {scope : Set ℕ} {lo hi : ℕ} {φ : NNF α ℕ},
      (∀ Y ∈ scope, Y < lo) → WellNamed scope lo hi φ →
      ∀ (env : ℕ → Set ℕ), sem w env (φ.unfoldMu n) ⊆ sem w env φ := by
  intro scope lo hi φ
  induction φ generalizing scope lo hi with
  | bot | top | atom _ | natom _ | var _ => intro _ _ _; simp
  | or a b iha ihb =>
    intro hsc hwn env
    obtain ⟨mid, h1, _, hwna, hwnb⟩ := wellNamed_or_iff.mp hwn
    simp only [unfoldMu_or, sem_or]
    exact Set.union_subset_union (iha hsc hwna env)
      (ihb (fun Y hY ↦ lt_of_lt_of_le (hsc Y hY) h1) hwnb env)
  | and a b iha ihb =>
    intro hsc hwn env
    obtain ⟨mid, h1, _, hwna, hwnb⟩ := wellNamed_and_iff.mp hwn
    simp only [unfoldMu_and, sem_and]
    exact Set.inter_subset_inter (iha hsc hwna env)
      (ihb (fun Y hY ↦ lt_of_lt_of_le (hsc Y hY) h1) hwnb env)
  | next a iha =>
    intro hsc hwn env i hi
    simp only [unfoldMu_next, sem_next, Set.mem_ofPred_eq] at hi ⊢
    exact iha hsc (wellNamed_next_iff.mp hwn) env hi
  | fp op X a iha =>
    intro hsc hwn env
    obtain ⟨hX, _, hwna⟩ := wellNamed_fp_iff.mp hwn
    subst X
    have hsc' : ∀ Y ∈ insert lo scope, Y < lo + 1 := by
      intro Y hY
      rcases hY with rfl | hY
      · exact Nat.lt_succ_self _
      · exact Nat.lt_succ_of_lt (hsc Y hY)
    cases op with
    | nu =>
      simp only [unfoldMu_fp_nu, sem_fp_nu]
      refine sSup_le fun S hS ↦ le_sSup (hS.trans (iha hsc' hwna _))
    | mu =>
      simp only [unfoldMu_fp_mu]
      have havoid : Disjoint ((a.unfoldMu n).freeVars \ {lo}) (a.unfoldMu n).boundVars := by
        rw [Set.disjoint_left]
        intro Z ⟨hZf, _⟩ hZb
        have h1 : Z ∈ insert lo scope :=
          freeVars_subset_scope_of_wellNamed hwna (freeVars_unfoldMu_subset n a hZf)
        have h2 : lo + 1 ≤ Z :=
          (boundVars_mem_Ico_of_wellNamed hwna (boundVars_unfoldMu_subset n a hZb)).1
        have hlt : Z < lo + 1 := hsc' Z h1
        omega
      refine (sem_iterSubst_mu_le_fp_of_avoid w env n lo havoid).trans ?_
      rw [sem_fp_mu, sem_fp_mu]
      exact le_sInf fun S hS ↦ sInf_le ((iha hsc' hwna _).trans hS)

theorem semClosed_unfoldMu_le (w : ωSequence α) (n : ℕ) {k : ℕ} {φ : NNF α ℕ}
    (hwn : WellNamed ∅ 0 k φ) : semClosed w (φ.unfoldMu n) ⊆ semClosed w φ := by
  rw [semClosed_eq, semClosed_eq]
  exact sem_unfoldMu_le_of_wellNamed w n (fun _ h ↦ False.elim h) hwn _

end NNF

end Papers.arxiv_2607_08181
