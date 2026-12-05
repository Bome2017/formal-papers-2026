module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaehwan Kim, "Closure Atlases and
   Local-to-Global Obstructions in Finite Closure Systems", arXiv:2606.24909 (v1),
   https://arxiv.org/abs/2606.24909. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.Closure
public import Mathlib.Order.LatticeIntervals
public import Mathlib.Data.Set.Card

import Mathlib.Data.Set.Finite.Lattice

/-!
# Closure Atlases and Atlas-Generated Closure

Formalizes Section 6 (`sec:closure-atlases`) of Jaehwan Kim, *Closure Atlases and
Local-to-Global Obstructions in Finite Closure Systems* (`arXiv:2606.24909v1`).

## Main declarations

* `atlasUniv`, `overlapLang`, `atlasUniv_finite`: the global sentence universe `Σ_A`, overlap
  languages `Σ_{αβ}`, and finiteness for finite atlases of finite chart universes.
* `atlasStep`, `atlasStep_mono`, `le_atlasStep`: the atlas step operator `G_A` on
  `Set.Iic (atlasUniv Σ)` and its monotonicity and extensiveness.
* `exists_stabilize_atlasStep`: finite stabilization of the iterated step sequence `G_A^n(X)`.
* `atlasClosureFun`, `atlasClosure`, `atlasClosure_eq_iterate_card`,
  `isClosed_atlasClosure_iff`: the atlas-generated closure operator `C_A` and its closed sets.
* `ExtendsChartClosures`, `atlasClosure_extendsChartClosures`, `atlasClosure_le_of_extends`,
  `atlasClosure_minimal_iff`: minimality of `C_A` among global closure operators extending all
  local chart closures.
* `ThreeSent`, `TwoChart`, `propCharts`, `propChartCl`, `example_propagation_through_charts`:
  the two-chart propagation example `p ⊢₁ q`, `q ⊢₂ r` without obstruction.

## Source correspondence

* Definition (Finite closure atlas): `atlasUniv`, `overlapLang`, `atlasUniv_finite`.
* Definition (Atlas step operator and atlas-generated closure): `atlasStep`, `atlasClosureFun`.
* Lemma `lem:atlas-step-monotonicity`: `atlasStep_mono`.
* Proposition `prop:atlas-generated-closure-is-closure`: `exists_stabilize_atlasStep`,
  `atlasClosure`.
* Definition `def:global-extension-chart-closures`: `ExtendsChartClosures`.
* Theorem `thm:atlas-generated-closure-minimal`: `atlasClosure_extendsChartClosures`,
  `atlasClosure_le_of_extends`, `atlasClosure_minimal`, `atlasClosure_minimal_iff`.
* Example `ex:propagation-through-charts` and Figure `fig:atlas-propagation-no-obstruction`:
  `propCharts`, `propChartCl`, `example_propagation_through_charts`,
  `example_propagation_chart_restrictions`, `example_propagation_conservative`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_24909

section Core

variable {U A : Type*}

/-- The global sentence universe `Σ_A = ⋃ α, chart α` of a closure atlas `chart : A → Set U`. -/
def atlasUniv (chart : A → Set U) : Set U :=
  ⋃ α, chart α

/-- Definitional equality for `atlasUniv`. -/
theorem atlasUniv_def (chart : A → Set U) : atlasUniv chart = ⋃ α, chart α := by rfl

@[simp]
theorem mem_atlasUniv_iff {chart : A → Set U} {x : U} :
    x ∈ atlasUniv chart ↔ ∃ α, x ∈ chart α :=
  Set.mem_iUnion

/-- Every chart universe `chart α` is a subset of the global universe `atlasUniv chart`. -/
theorem subset_atlasUniv (chart : A → Set U) (α : A) : chart α ⊆ atlasUniv chart :=
  Set.subset_iUnion chart α

/-- The overlap language `Σ_{αβ} = chart α ∩ chart β` between charts `α` and `β`. -/
def overlapLang (chart : A → Set U) (α β : A) : Set U :=
  chart α ∩ chart β

/-- Definitional equality for `overlapLang`. -/
theorem overlapLang_def (chart : A → Set U) (α β : A) :
    overlapLang chart α β = chart α ∩ chart β := by rfl

@[simp]
theorem mem_overlapLang_iff {chart : A → Set U} {α β : A} {x : U} :
    x ∈ overlapLang chart α β ↔ x ∈ chart α ∧ x ∈ chart β :=
  Iff.rfl

/-- The global sentence universe of a finite atlas of finite chart universes is finite. -/
theorem atlasUniv_finite [Finite A] {chart : A → Set U} (hchart : ∀ α, (chart α).Finite) :
    (atlasUniv chart).Finite := by
  rw [atlasUniv_def]
  exact Set.finite_iUnion hchart

/-- The atlas step operator `G_A(X) = X ∪ ⋃ α, cl α (X ∩ chart α)` on
`Set.Iic (atlasUniv chart)`. -/
def atlasStep (chart : A → Set U) (cl : ∀ α, ClosureOperator (Set.Iic (chart α)))
    (X : Set.Iic (atlasUniv chart)) : Set.Iic (atlasUniv chart) :=
  ⟨(X : Set U) ∪ ⋃ α : A, (cl α ⟨(X : Set U) ∩ chart α, Set.inter_subset_right⟩ : Set U),
    Set.union_subset X.2
      (Set.iUnion_subset fun α ↦ (cl α _).2.trans (subset_atlasUniv chart α))⟩

/-- Definitional equality for `atlasStep`. -/
theorem atlasStep_def (chart : A → Set U) (cl : ∀ α, ClosureOperator (Set.Iic (chart α)))
    (X : Set.Iic (atlasUniv chart)) :
    atlasStep chart cl X =
      ⟨(X : Set U) ∪ ⋃ α : A, (cl α ⟨(X : Set U) ∩ chart α, Set.inter_subset_right⟩ : Set U),
        Set.union_subset X.2
          (Set.iUnion_subset fun α ↦ (cl α _).2.trans (subset_atlasUniv chart α))⟩ := by
  rfl

@[simp]
theorem coe_atlasStep (chart : A → Set U) (cl : ∀ α, ClosureOperator (Set.Iic (chart α)))
    (X : Set.Iic (atlasUniv chart)) :
    (atlasStep chart cl X : Set U) =
      (X : Set U) ∪ ⋃ α : A, (cl α ⟨(X : Set U) ∩ chart α, Set.inter_subset_right⟩ : Set U) := by
  rfl

theorem mem_atlasStep_iff (chart : A → Set U) (cl : ∀ α, ClosureOperator (Set.Iic (chart α)))
    (X : Set.Iic (atlasUniv chart)) (x : U) :
    x ∈ (atlasStep chart cl X : Set U) ↔
      x ∈ (X : Set U) ∨ ∃ α : A,
        x ∈ (cl α ⟨(X : Set U) ∩ chart α, Set.inter_subset_right⟩ : Set U) := by
  simp [coe_atlasStep]

/-- Monotonicity of the atlas step operator (`lem:atlas-step-monotonicity`):
if `X ⊆ Y`, then `G_A(X) ⊆ G_A(Y)`. -/
theorem atlasStep_mono (chart : A → Set U) (cl : ∀ α, ClosureOperator (Set.Iic (chart α))) :
    Monotone (atlasStep chart cl) := by
  intro X Y hXY x hx
  rw [mem_atlasStep_iff] at hx ⊢
  rcases hx with hxX | ⟨α, hxα⟩
  · exact Or.inl (hXY hxX)
  · refine Or.inr ⟨α, ?_⟩
    have hle : (⟨(X : Set U) ∩ chart α, Set.inter_subset_right⟩ : Set.Iic (chart α)) ≤
        ⟨(Y : Set U) ∩ chart α, Set.inter_subset_right⟩ :=
      Set.inter_subset_inter_left (chart α) hXY
    exact (cl α).monotone hle hxα

/-- Extensiveness of the atlas step operator: `X ⊆ G_A(X)`. -/
theorem le_atlasStep (chart : A → Set U) (cl : ∀ α, ClosureOperator (Set.Iic (chart α)))
    (X : Set.Iic (atlasUniv chart)) :
    X ≤ atlasStep chart cl X := by
  intro x hx
  rw [mem_atlasStep_iff]
  exact Or.inl hx

/-- One-step monotonicity of `G_A` iterates: `G_A^n(X) ⊆ G_A^{n+1}(X)`. -/
theorem iterate_atlasStep_le_succ (chart : A → Set U)
    (cl : ∀ α, ClosureOperator (Set.Iic (chart α)))
    (X : Set.Iic (atlasUniv chart)) (n : ℕ) :
    (atlasStep chart cl)^[n] X ≤ (atlasStep chart cl)^[n + 1] X := by
  rw [Function.iterate_succ_apply']
  exact le_atlasStep chart cl ((atlasStep chart cl)^[n] X)

/-- Monotonicity in the step count `n`: if `m ≤ n`, then `G_A^m(X) ⊆ G_A^n(X)`. -/
theorem iterate_atlasStep_mono (chart : A → Set U) (cl : ∀ α, ClosureOperator (Set.Iic (chart α)))
    (X : Set.Iic (atlasUniv chart)) :
    Monotone (fun n : ℕ ↦ (atlasStep chart cl)^[n] X) :=
  monotone_nat_of_le_succ (iterate_atlasStep_le_succ chart cl X)

/-- Extensiveness for arbitrary iterates: `X ⊆ G_A^n(X)`. -/
theorem le_iterate_atlasStep (chart : A → Set U) (cl : ∀ α, ClosureOperator (Set.Iic (chart α)))
    (X : Set.Iic (atlasUniv chart)) (n : ℕ) :
    X ≤ (atlasStep chart cl)^[n] X := by
  simpa using iterate_atlasStep_mono chart cl X (Nat.zero_le n)

/-- Monotonicity of `G_A^n` in the argument `X`. -/
theorem iterate_atlasStep_mono_left (chart : A → Set U)
    (cl : ∀ α, ClosureOperator (Set.Iic (chart α))) (n : ℕ) :
    Monotone (fun X : Set.Iic (atlasUniv chart) ↦ (atlasStep chart cl)^[n] X) :=
  (atlasStep_mono chart cl).iterate n

private lemma exists_stabilize_chain_of_finite {S : Set U} (hS : S.Finite)
    (f : ℕ → Set U) (hmono : ∀ n, f n ⊆ f (n + 1)) (hsub : ∀ n, f n ⊆ S) :
    ∃ N ≤ S.ncard - (f 0).ncard, f (N + 1) = f N := by
  by_contra hnone
  push Not at hnone
  have hcard : ∀ k ≤ S.ncard - (f 0).ncard + 1, (f 0).ncard + k ≤ (f k).ncard := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have hk_le : k ≤ S.ncard - (f 0).ncard := Nat.le_of_succ_le_succ hk
      have ihk := ih (Nat.le_succ_of_le hk_le)
      have hne : f (k + 1) ≠ f k := hnone k hk_le
      have hss : f k ⊂ f (k + 1) := (hmono k).ssubset_of_ne hne.symm
      have hlt : (f k).ncard < (f (k + 1)).ncard :=
        Set.ncard_lt_ncard hss (hS.subset (hsub (k + 1)))
      omega
  have hbound := hcard (S.ncard - (f 0).ncard + 1) le_rfl
  have hle_end : (f (S.ncard - (f 0).ncard + 1)).ncard ≤ S.ncard :=
    Set.ncard_le_ncard (hsub _) hS
  have hle_zero : (f 0).ncard ≤ S.ncard := Set.ncard_le_ncard (hsub 0) hS
  omega

/-- Finite stabilization of the iterated atlas step sequence: when `Σ_A` is finite, `G_A^n(X)`
stabilizes within `|Σ_A| - |X|` steps, and `⋃ n, G_A^n(X)` equals the stable value `G_A^N(X)`. -/
theorem exists_stabilize_atlasStep (chart : A → Set U)
    (cl : ∀ α, ClosureOperator (Set.Iic (chart α)))
    (hfin : (atlasUniv chart).Finite) (X : Set.Iic (atlasUniv chart)) :
    ∃ N ≤ (atlasUniv chart).ncard - (X : Set U).ncard,
      (atlasStep chart cl)^[N + 1] X = (atlasStep chart cl)^[N] X ∧
      (∀ n ≥ N, (atlasStep chart cl)^[n] X = (atlasStep chart cl)^[N] X) ∧
      (⋃ n : ℕ, ((atlasStep chart cl)^[n] X : Set U)) = ((atlasStep chart cl)^[N] X : Set U) := by
  let f : ℕ → Set U := fun n ↦ ((atlasStep chart cl)^[n] X : Set U)
  have hmono : ∀ n, f n ⊆ f (n + 1) := fun n ↦ iterate_atlasStep_le_succ chart cl X n
  have hsub : ∀ n, f n ⊆ atlasUniv chart := fun n ↦ ((atlasStep chart cl)^[n] X).2
  obtain ⟨N, hNle, hNeq⟩ := exists_stabilize_chain_of_finite hfin f hmono hsub
  have hstep : (atlasStep chart cl)^[N + 1] X = (atlasStep chart cl)^[N] X := Subtype.ext hNeq
  have hfix : atlasStep chart cl ((atlasStep chart cl)^[N] X) = (atlasStep chart cl)^[N] X := by
    simpa [Function.iterate_succ_apply'] using hstep
  have hconst : ∀ n ≥ N, (atlasStep chart cl)^[n] X = (atlasStep chart cl)^[N] X := by
    intro n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [Function.iterate_add_apply]
    exact Function.iterate_fixed hfix k
  refine ⟨N, ?_, hstep, hconst, ?_⟩
  · simpa [f] using hNle
  · apply Set.Subset.antisymm
    · refine Set.iUnion_subset fun n ↦ ?_
      rcases le_total n N with hle | hge
      · exact iterate_atlasStep_mono chart cl X hle
      · rw [hconst n hge]
    · exact Set.subset_iUnion (fun n ↦ ((atlasStep chart cl)^[n] X : Set U)) N

/-- The underlying map of the atlas-generated closure `C_A(X) = ⋃ n : ℕ, G_A^n(X)`. -/
def atlasClosureFun (chart : A → Set U) (cl : ∀ α, ClosureOperator (Set.Iic (chart α)))
    (X : Set.Iic (atlasUniv chart)) : Set.Iic (atlasUniv chart) :=
  ⟨⋃ n : ℕ, ((atlasStep chart cl)^[n] X : Set U),
    Set.iUnion_subset fun n ↦ ((atlasStep chart cl)^[n] X).2⟩

/-- Definitional equality for `atlasClosureFun`. -/
theorem atlasClosureFun_def (chart : A → Set U) (cl : ∀ α, ClosureOperator (Set.Iic (chart α)))
    (X : Set.Iic (atlasUniv chart)) :
    atlasClosureFun chart cl X =
      ⟨⋃ n : ℕ, ((atlasStep chart cl)^[n] X : Set U),
        Set.iUnion_subset fun n ↦ ((atlasStep chart cl)^[n] X).2⟩ := by
  rfl

@[simp]
theorem coe_atlasClosureFun (chart : A → Set U) (cl : ∀ α, ClosureOperator (Set.Iic (chart α)))
    (X : Set.Iic (atlasUniv chart)) :
    (atlasClosureFun chart cl X : Set U) = ⋃ n : ℕ, ((atlasStep chart cl)^[n] X : Set U) := by
  rfl

/-- Membership characterization for `atlasClosureFun`. -/
theorem mem_atlasClosureFun_iff (chart : A → Set U)
    (cl : ∀ α, ClosureOperator (Set.Iic (chart α)))
    (X : Set.Iic (atlasUniv chart)) (x : U) :
    x ∈ (atlasClosureFun chart cl X : Set U) ↔
      ∃ n : ℕ, x ∈ ((atlasStep chart cl)^[n] X : Set U) := by
  simp [coe_atlasClosureFun]

private theorem atlasClosureFun_monotone (chart : A → Set U)
    (cl : ∀ α, ClosureOperator (Set.Iic (chart α))) :
    Monotone (atlasClosureFun chart cl) := by
  intro X Y hXY x hx
  rw [mem_atlasClosureFun_iff] at hx ⊢
  rcases hx with ⟨n, hxn⟩
  exact ⟨n, iterate_atlasStep_mono_left chart cl n hXY hxn⟩

private theorem le_atlasClosureFun (chart : A → Set U)
    (cl : ∀ α, ClosureOperator (Set.Iic (chart α))) (X : Set.Iic (atlasUniv chart)) :
    X ≤ atlasClosureFun chart cl X := by
  intro x hx
  rw [mem_atlasClosureFun_iff]
  exact ⟨0, hx⟩

private theorem atlasClosureFun_idempotent_le (chart : A → Set U)
    (cl : ∀ α, ClosureOperator (Set.Iic (chart α))) (hfin : (atlasUniv chart).Finite)
    (X : Set.Iic (atlasUniv chart)) :
    atlasClosureFun chart cl (atlasClosureFun chart cl X) ≤ atlasClosureFun chart cl X := by
  obtain ⟨N, -, hstep, -, hUnion⟩ := exists_stabilize_atlasStep chart cl hfin X
  have hcl_eq : atlasClosureFun chart cl X = (atlasStep chart cl)^[N] X := by
    apply Subtype.ext
    simpa [coe_atlasClosureFun] using hUnion
  have hfix : atlasStep chart cl (atlasClosureFun chart cl X) = atlasClosureFun chart cl X := by
    rw [hcl_eq]
    simpa [Function.iterate_succ_apply'] using hstep
  intro x hx
  rw [mem_atlasClosureFun_iff] at hx
  rcases hx with ⟨m, hxm⟩
  rwa [Function.iterate_fixed hfix m] at hxm

/-- The atlas-generated closure `C_A` (`prop:atlas-generated-closure-is-closure`) on
`Set.Iic (atlasUniv chart)` when `Σ_A` is finite. -/
def atlasClosure (chart : A → Set U) (cl : ∀ α, ClosureOperator (Set.Iic (chart α)))
    (hfin : (atlasUniv chart).Finite) : ClosureOperator (Set.Iic (atlasUniv chart)) :=
  ClosureOperator.mk' (atlasClosureFun chart cl) (atlasClosureFun_monotone chart cl)
    (le_atlasClosureFun chart cl) (atlasClosureFun_idempotent_le chart cl hfin)

/-- Definitional equality relating `atlasClosure` to `atlasClosureFun`. -/
theorem atlasClosure_def (chart : A → Set U) (cl : ∀ α, ClosureOperator (Set.Iic (chart α)))
    (hfin : (atlasUniv chart).Finite) (X : Set.Iic (atlasUniv chart)) :
    atlasClosure chart cl hfin X = atlasClosureFun chart cl X := by
  rfl

@[simp]
theorem coe_atlasClosure (chart : A → Set U) (cl : ∀ α, ClosureOperator (Set.Iic (chart α)))
    (hfin : (atlasUniv chart).Finite) (X : Set.Iic (atlasUniv chart)) :
    (atlasClosure chart cl hfin X : Set U) = ⋃ n : ℕ, ((atlasStep chart cl)^[n] X : Set U) := by
  rfl

/-- Membership characterization for `atlasClosure`. -/
theorem mem_atlasClosure_iff (chart : A → Set U) (cl : ∀ α, ClosureOperator (Set.Iic (chart α)))
    (hfin : (atlasUniv chart).Finite) (X : Set.Iic (atlasUniv chart)) (x : U) :
    x ∈ (atlasClosure chart cl hfin X : Set U) ↔
      ∃ n : ℕ, x ∈ ((atlasStep chart cl)^[n] X : Set U) := by
  simp [coe_atlasClosure]

/-- Every iterate `G_A^n(X)` is contained in `C_A(X)`. -/
theorem iterate_atlasStep_le_atlasClosure (chart : A → Set U)
    (cl : ∀ α, ClosureOperator (Set.Iic (chart α))) (hfin : (atlasUniv chart).Finite)
    (X : Set.Iic (atlasUniv chart)) (n : ℕ) :
    (atlasStep chart cl)^[n] X ≤ atlasClosure chart cl hfin X := by
  intro x hx
  rw [mem_atlasClosure_iff]
  exact ⟨n, hx⟩

/-- `C_A(X)` is a fixed point of the atlas step operator `G_A`. -/
theorem atlasStep_atlasClosure_eq (chart : A → Set U)
    (cl : ∀ α, ClosureOperator (Set.Iic (chart α)))
    (hfin : (atlasUniv chart).Finite) (X : Set.Iic (atlasUniv chart)) :
    atlasStep chart cl (atlasClosure chart cl hfin X) = atlasClosure chart cl hfin X := by
  obtain ⟨N, -, hstep, -, hUnion⟩ := exists_stabilize_atlasStep chart cl hfin X
  have hcl_eq : atlasClosure chart cl hfin X = (atlasStep chart cl)^[N] X := by
    apply Subtype.ext
    simpa [coe_atlasClosure] using hUnion
  rw [hcl_eq]
  simpa [Function.iterate_succ_apply'] using hstep

/-- `C_A(X)` equals the `|Σ_A|`-th iterate `G_A^{|Σ_A|}(X)`. -/
theorem atlasClosure_eq_iterate_card (chart : A → Set U)
    (cl : ∀ α, ClosureOperator (Set.Iic (chart α))) (hfin : (atlasUniv chart).Finite)
    (X : Set.Iic (atlasUniv chart)) :
    atlasClosure chart cl hfin X = (atlasStep chart cl)^[(atlasUniv chart).ncard] X := by
  obtain ⟨N, hNle, -, hconst, hUnion⟩ := exists_stabilize_atlasStep chart cl hfin X
  have hge : N ≤ (atlasUniv chart).ncard := hNle.trans (Nat.sub_le _ _)
  have hcl_eq : atlasClosure chart cl hfin X = (atlasStep chart cl)^[N] X := by
    apply Subtype.ext
    simpa [coe_atlasClosure] using hUnion
  rw [hcl_eq, hconst (atlasUniv chart).ncard hge]

/-- Fixed-point characterization of `atlasStep chart cl X = X`: `X` is fixed by `G_A` iff it is
closed under every local chart closure `cl α` on `X ∩ chart α`. -/
theorem atlasStep_eq_self_iff (chart : A → Set U) (cl : ∀ α, ClosureOperator (Set.Iic (chart α)))
    (X : Set.Iic (atlasUniv chart)) :
    atlasStep chart cl X = X ↔
      ∀ α : A, (cl α ⟨(X : Set U) ∩ chart α, Set.inter_subset_right⟩ : Set U) ⊆ (X : Set U) := by
  constructor
  · intro hfix α x hx
    have hxstep : x ∈ (atlasStep chart cl X : Set U) := by
      rw [mem_atlasStep_iff]
      exact Or.inr ⟨α, hx⟩
    rwa [hfix] at hxstep
  · intro hsub
    apply Subtype.ext
    apply Set.Subset.antisymm
    · rw [coe_atlasStep]
      exact Set.union_subset Set.Subset.rfl (Set.iUnion_subset hsub)
    · exact le_atlasStep chart cl X

/-- `X` is closed for `atlasClosure chart cl hfin` if and only if `G_A(X) = X`. -/
theorem isClosed_atlasClosure_iff (chart : A → Set U)
    (cl : ∀ α, ClosureOperator (Set.Iic (chart α)))
    (hfin : (atlasUniv chart).Finite) (X : Set.Iic (atlasUniv chart)) :
    (atlasClosure chart cl hfin).IsClosed X ↔ atlasStep chart cl X = X := by
  constructor
  · intro hX
    have hle : atlasStep chart cl X ≤ atlasClosure chart cl hfin X := by
      have h1 := iterate_atlasStep_le_atlasClosure chart cl hfin X 1
      rw [Function.iterate_one] at h1
      exact h1
    exact le_antisymm (hle.trans hX.closure_eq.le) (le_atlasStep chart cl X)
  · intro hfix
    rw [ClosureOperator.isClosed_iff_closure_le]
    intro x hx
    rw [mem_atlasClosure_iff] at hx
    rcases hx with ⟨n, hxn⟩
    rwa [Function.iterate_fixed hfix n] at hxn

/-- `X` is closed for `atlasClosure chart cl hfin` if and only if every chart `α` closes
`X ∩ chart α` inside `X`. -/
theorem isClosed_atlasClosure_iff_subset (chart : A → Set U)
    (cl : ∀ α, ClosureOperator (Set.Iic (chart α))) (hfin : (atlasUniv chart).Finite)
    (X : Set.Iic (atlasUniv chart)) :
    (atlasClosure chart cl hfin).IsClosed X ↔
      ∀ α : A, (cl α ⟨(X : Set U) ∩ chart α, Set.inter_subset_right⟩ : Set U) ⊆ (X : Set U) :=
  (isClosed_atlasClosure_iff chart cl hfin X).trans (atlasStep_eq_self_iff chart cl X)

/-- A global closure operator `D` on `Σ_A` extends the local chart closures `cl`
(`def:global-extension-chart-closures`) if `cl α S ⊆ D S` for every chart `α` and
every `S ⊆ chart α`. -/
def ExtendsChartClosures (chart : A → Set U) (cl : ∀ α, ClosureOperator (Set.Iic (chart α)))
    (D : ClosureOperator (Set.Iic (atlasUniv chart))) : Prop :=
  ∀ (α : A) (S : Set.Iic (chart α)),
    (cl α S : Set U) ⊆ (D ⟨(S : Set U), S.2.trans (subset_atlasUniv chart α)⟩ : Set U)

/-- Definitional characterization of `ExtendsChartClosures`. -/
theorem extendsChartClosures_def (chart : A → Set U)
    (cl : ∀ α, ClosureOperator (Set.Iic (chart α)))
    (D : ClosureOperator (Set.Iic (atlasUniv chart))) :
    ExtendsChartClosures chart cl D ↔
      ∀ (α : A) (S : Set.Iic (chart α)),
        (cl α S : Set U) ⊆ (D ⟨(S : Set U), S.2.trans (subset_atlasUniv chart α)⟩ : Set U) :=
  Iff.rfl

@[simp]
theorem extendsChartClosures_iff {chart : A → Set U}
    {cl : ∀ α, ClosureOperator (Set.Iic (chart α))}
    {D : ClosureOperator (Set.Iic (atlasUniv chart))} :
    ExtendsChartClosures chart cl D ↔
      ∀ (α : A) (S : Set.Iic (chart α)),
        (cl α S : Set U) ⊆ (D ⟨(S : Set U), S.2.trans (subset_atlasUniv chart α)⟩ : Set U) :=
  Iff.rfl

/-- Part (i) of `thm:atlas-generated-closure-minimal`: `C_A` extends every local chart closure. -/
theorem atlasClosure_extendsChartClosures (chart : A → Set U)
    (cl : ∀ α, ClosureOperator (Set.Iic (chart α))) (hfin : (atlasUniv chart).Finite) :
    ExtendsChartClosures chart cl (atlasClosure chart cl hfin) := by
  intro α S x hx
  let S' : Set.Iic (atlasUniv chart) := ⟨(S : Set U), S.2.trans (subset_atlasUniv chart α)⟩
  have hS_inter : (⟨(S' : Set U) ∩ chart α, Set.inter_subset_right⟩ : Set.Iic (chart α)) = S := by
    apply Subtype.ext
    exact Set.inter_eq_left.mpr S.2
  have hxstep : x ∈ (atlasStep chart cl S' : Set U) := by
    rw [mem_atlasStep_iff]
    refine Or.inr ⟨α, ?_⟩
    simpa [hS_inter] using hx
  exact iterate_atlasStep_le_atlasClosure chart cl hfin S' 1
    (by simpa [Function.iterate_one] using hxstep)

/-- Part (ii) of `thm:atlas-generated-closure-minimal`: every global closure operator extending all
local chart closures dominates `C_A`. -/
theorem atlasClosure_le_of_extends (chart : A → Set U)
    (cl : ∀ α, ClosureOperator (Set.Iic (chart α)))
    (hfin : (atlasUniv chart).Finite) {D : ClosureOperator (Set.Iic (atlasUniv chart))}
    (hD : ExtendsChartClosures chart cl D) (X : Set.Iic (atlasUniv chart)) :
    atlasClosure chart cl hfin X ≤ D X := by
  have hiter : ∀ n : ℕ, (atlasStep chart cl)^[n] X ≤ D X := by
    intro n
    induction n with
    | zero => exact D.le_closure X
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      intro x hx
      rw [mem_atlasStep_iff] at hx
      rcases hx with hx_n | ⟨α, hxα⟩
      · exact ih hx_n
      · let Sα : Set.Iic (chart α) :=
          ⟨((atlasStep chart cl)^[n] X : Set U) ∩ chart α, Set.inter_subset_right⟩
        have hSα_ext : (cl α Sα : Set U) ⊆
            (D ⟨(Sα : Set U), Sα.2.trans (subset_atlasUniv chart α)⟩ : Set U) :=
          hD α Sα
        have hSα_le : (⟨(Sα : Set U), Sα.2.trans (subset_atlasUniv chart α)⟩ :
            Set.Iic (atlasUniv chart)) ≤ D X :=
          (Set.inter_subset_left).trans ih
        have hD_le : D ⟨(Sα : Set U), Sα.2.trans (subset_atlasUniv chart α)⟩ ≤ D X := by
          calc D ⟨(Sα : Set U), Sα.2.trans (subset_atlasUniv chart α)⟩
              ≤ D (D X) := D.monotone hSα_le
            _ = D X := D.idempotent X
        exact hD_le (hSα_ext hxα)
  intro x hx
  rw [mem_atlasClosure_iff] at hx
  rcases hx with ⟨n, hxn⟩
  exact hiter n hxn

/-- Minimality of the atlas-generated closure (`thm:atlas-generated-closure-minimal`): `C_A`
extends all local chart closures and lies below every global closure operator extending them. -/
theorem atlasClosure_minimal (chart : A → Set U) (cl : ∀ α, ClosureOperator (Set.Iic (chart α)))
    (hfin : (atlasUniv chart).Finite) :
    ExtendsChartClosures chart cl (atlasClosure chart cl hfin) ∧
      ∀ D : ClosureOperator (Set.Iic (atlasUniv chart)),
        ExtendsChartClosures chart cl D → ∀ X, atlasClosure chart cl hfin X ≤ D X :=
  ⟨atlasClosure_extendsChartClosures chart cl hfin,
    fun _ hD X ↦ atlasClosure_le_of_extends chart cl hfin hD X⟩

/-- Minimality equivalence for `C_A` (`thm:atlas-generated-closure-minimal`): `C_A` extends all
local chart closures, and another global closure operator `D` extends them iff `C_A(X) ≤ D(X)` for
every `X`. -/
theorem atlasClosure_minimal_iff (chart : A → Set U)
    (cl : ∀ α, ClosureOperator (Set.Iic (chart α)))
    (hfin : (atlasUniv chart).Finite) :
    ExtendsChartClosures chart cl (atlasClosure chart cl hfin) ∧
      ∀ D : ClosureOperator (Set.Iic (atlasUniv chart)),
        (ExtendsChartClosures chart cl D ↔ ∀ X, atlasClosure chart cl hfin X ≤ D X) := by
  refine ⟨atlasClosure_extendsChartClosures chart cl hfin, fun D ↦ ?_⟩
  constructor
  · exact fun hD X ↦ atlasClosure_le_of_extends chart cl hfin hD X
  · intro hle α S x hx
    let S' : Set.Iic (atlasUniv chart) := ⟨(S : Set U), S.2.trans (subset_atlasUniv chart α)⟩
    exact hle S' (atlasClosure_extendsChartClosures chart cl hfin α S hx)

end Core

section Examples

/-- Three-element sentence alphabet `{p, q, r}` for the chart-propagation example. -/
inductive ThreeSent : Type
  | p
  | q
  | r
  deriving DecidableEq, Repr

instance : Fintype ThreeSent where
  elems := {.p, .q, .r}
  complete x := by cases x <;> simp

/-- Two-chart index type `{1, 2}` for the chart-propagation example. -/
inductive TwoChart : Type
  | one
  | two
  deriving DecidableEq, Repr

instance : Fintype TwoChart where
  elems := {.one, .two}
  complete α := by cases α <;> simp

private def singleRuleFun {U : Type*} (L : Set U) (a b : U) (hb : b ∈ L)
    (S : Set.Iic L) : Set.Iic L :=
  ⟨{x | x ∈ (S : Set U) ∨ (a ∈ (S : Set U) ∧ x = b)}, by
    intro x hx
    rcases hx with hxS | ⟨_, rfl⟩
    · exact S.2 hxS
    · exact hb⟩

private theorem singleRuleFun_monotone {U : Type*} (L : Set U) (a b : U) (hb : b ∈ L) :
    Monotone (singleRuleFun L a b hb) := by
  intro S T hST x hx
  rcases hx with hxS | ⟨haS, rfl⟩
  · exact Or.inl (hST hxS)
  · exact Or.inr ⟨hST haS, rfl⟩

private theorem singleRuleFun_extensive {U : Type*} (L : Set U) (a b : U) (hb : b ∈ L)
    (S : Set.Iic L) : S ≤ singleRuleFun L a b hb S :=
  fun _ hx ↦ Or.inl hx

private theorem singleRuleFun_idempotent {U : Type*} (L : Set U) (a b : U) (hb : b ∈ L)
    (S : Set.Iic L) :
    singleRuleFun L a b hb (singleRuleFun L a b hb S) ≤ singleRuleFun L a b hb S := by
  intro x hx
  rcases hx with hx1 | ⟨ha1, rfl⟩
  · exact hx1
  · rcases ha1 with haS | ⟨haS, _⟩
    · exact Or.inr ⟨haS, rfl⟩
    · exact Or.inr ⟨haS, rfl⟩

private def singleRuleClosure {U : Type*} (L : Set U) (a b : U) (hb : b ∈ L) :
    ClosureOperator (Set.Iic L) :=
  ClosureOperator.mk' (singleRuleFun L a b hb) (singleRuleFun_monotone L a b hb)
    (singleRuleFun_extensive L a b hb) (singleRuleFun_idempotent L a b hb)

/-- Chart universes `Σ₁ = {p, q}` and `Σ₂ = {q, r}` for `ex:propagation-through-charts`. -/
def propCharts : TwoChart → Set ThreeSent
  | .one => {.p, .q}
  | .two => {.q, .r}

@[simp]
theorem propCharts_one : propCharts .one = {.p, .q} := by rfl

@[simp]
theorem propCharts_two : propCharts .two = {.q, .r} := by rfl

@[simp]
theorem atlasUniv_propCharts : atlasUniv propCharts = Set.univ := by
  apply Set.eq_univ_of_forall
  intro x
  rw [mem_atlasUniv_iff]
  cases x with
  | p => exact ⟨.one, by simp⟩
  | q => exact ⟨.one, by simp⟩
  | r => exact ⟨.two, by simp⟩

/-- Finiteness of `atlasUniv propCharts`. -/
theorem atlasUniv_propCharts_finite : (atlasUniv propCharts).Finite :=
  atlasUniv_finite fun α ↦ Set.toFinite (propCharts α)

/-- Local chart closures for `ex:propagation-through-charts`: `p ⊢₁ q` on chart `1` and `q ⊢₂ r`
on chart `2`. -/
def propChartCl : ∀ α : TwoChart, ClosureOperator (Set.Iic (propCharts α))
  | .one => singleRuleClosure (propCharts .one) .p .q (by simp)
  | .two => singleRuleClosure (propCharts .two) .q .r (by simp)

@[simp]
theorem mem_propChartCl_one_iff (S : Set.Iic (propCharts .one)) (x : ThreeSent) :
    x ∈ (propChartCl .one S : Set ThreeSent) ↔
      x ∈ (S : Set ThreeSent) ∨ (ThreeSent.p ∈ (S : Set ThreeSent) ∧ x = .q) := by
  rfl

@[simp]
theorem mem_propChartCl_two_iff (S : Set.Iic (propCharts .two)) (x : ThreeSent) :
    x ∈ (propChartCl .two S : Set ThreeSent) ↔
      x ∈ (S : Set ThreeSent) ∨ (ThreeSent.q ∈ (S : Set ThreeSent) ∧ x = .r) := by
  rfl

private def propSet (s : Set ThreeSent) : Set.Iic (atlasUniv propCharts) :=
  ⟨s, by rw [atlasUniv_propCharts]; exact Set.subset_univ s⟩

@[simp]
private lemma coe_propSet (s : Set ThreeSent) : (propSet s : Set ThreeSent) = s := by rfl

/-- Step-by-step propagation (`ex:propagation-through-charts`,
`fig:atlas-propagation-no-obstruction`): starting from `X₀ = {p}`, `G_A(X₀) = {p, q}`,
`G_A²(X₀) = {p, q, r}`, and `C_A({p}) = {p, q, r}`. -/
theorem example_propagation_through_charts :
    let X₀ : Set.Iic (atlasUniv propCharts) :=
      ⟨{.p}, by rw [atlasUniv_propCharts]; exact Set.subset_univ _⟩
    (atlasStep propCharts propChartCl X₀ : Set ThreeSent) = {.p, .q} ∧
    ((atlasStep propCharts propChartCl)^[2] X₀ : Set ThreeSent) = {.p, .q, .r} ∧
    (atlasClosure propCharts propChartCl atlasUniv_propCharts_finite X₀ : Set ThreeSent) =
      {.p, .q, .r} := by
  intro X₀
  have h1 : (atlasStep propCharts propChartCl X₀ : Set ThreeSent) = {.p, .q} := by
    ext x
    rw [mem_atlasStep_iff]
    cases x <;> constructor <;> intro h
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · refine Or.inr ⟨.one, ?_⟩
      simp [X₀]
    · rcases h with hp | ⟨α, hα⟩
      · cases hp
      · cases α <;> simp [X₀] at hα
    · rcases h with h1 | h2
      · cases h1
      · cases h2
  have hstep2 : (atlasStep propCharts propChartCl)^[2] X₀ =
      atlasStep propCharts propChartCl (atlasStep propCharts propChartCl X₀) := by
    rw [Function.iterate_succ_apply', Function.iterate_one]
  have h2 : ((atlasStep propCharts propChartCl)^[2] X₀ : Set ThreeSent) = {.p, .q, .r} := by
    rw [hstep2]
    ext x
    rw [mem_atlasStep_iff]
    cases x <;> constructor <;> intro h
    · exact Or.inl rfl
    · exact Or.inl (h1 ▸ Or.inl rfl)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl (h1 ▸ Or.inr rfl)
    · exact Or.inr (Or.inr rfl)
    · refine Or.inr ⟨.two, ?_⟩
      rw [mem_propChartCl_two_iff]
      right
      refine ⟨?_, rfl⟩
      change ThreeSent.q ∈ (atlasStep propCharts propChartCl X₀ : Set ThreeSent) ∩ propCharts .two
      rw [h1]
      simp
  refine ⟨h1, h2, ?_⟩
  apply Set.Subset.antisymm
  · intro x _
    cases x <;> simp
  · intro x hx
    rw [← h2] at hx
    exact iterate_atlasStep_le_atlasClosure propCharts propChartCl
      atlasUniv_propCharts_finite X₀ 2 hx

private lemma atlasClosure_propCharts_empty :
    (atlasClosure propCharts propChartCl atlasUniv_propCharts_finite (propSet ∅) :
      Set ThreeSent) = ∅ := by
  have hfix : atlasStep propCharts propChartCl (propSet ∅) = propSet ∅ := by
    rw [atlasStep_eq_self_iff]
    intro α x hx
    cases α <;> simp [propSet] at hx
  have hclosed :=
    (isClosed_atlasClosure_iff propCharts propChartCl atlasUniv_propCharts_finite
      (propSet ∅)).mpr hfix
  rw [hclosed.closure_eq, coe_propSet]

private lemma atlasClosure_propCharts_q :
    (atlasClosure propCharts propChartCl atlasUniv_propCharts_finite (propSet {.q}) :
      Set ThreeSent) = {.q, .r} := by
  have hsub : {.q, .r} ⊆
      (atlasClosure propCharts propChartCl atlasUniv_propCharts_finite (propSet {.q}) :
        Set ThreeSent) := by
    have h1 : (atlasStep propCharts propChartCl (propSet {.q}) : Set ThreeSent) = {.q, .r} := by
      ext x
      rw [mem_atlasStep_iff]
      cases x <;> constructor <;> intro h
      · rcases h with hq | ⟨α, hα⟩
        · cases hq
        · cases α <;> simp [propSet] at hα
      · rcases h with hq | hr <;> [cases hq; cases hr]
      · exact Or.inl rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
      · refine Or.inr ⟨.two, ?_⟩
        simp [propSet]
    rw [← h1]
    have hle := iterate_atlasStep_le_atlasClosure propCharts propChartCl
      atlasUniv_propCharts_finite (propSet {.q}) 1
    rw [Function.iterate_one] at hle
    exact hle
  have hclosed : (atlasClosure propCharts propChartCl atlasUniv_propCharts_finite).IsClosed
      (propSet {.q, .r}) := by
    rw [isClosed_atlasClosure_iff_subset]
    intro α x hx
    cases α with
    | one =>
      rw [mem_propChartCl_one_iff] at hx
      rcases hx with hxmem | ⟨hp, _⟩
      · exact hxmem.1
      · exfalso
        rcases hp.1 with h | h <;> cases h
    | two =>
      rw [mem_propChartCl_two_iff] at hx
      rcases hx with hxmem | ⟨_, rfl⟩
      · exact hxmem.1
      · simp [propSet]
  have hupper : atlasClosure propCharts propChartCl atlasUniv_propCharts_finite (propSet {.q}) ≤
      propSet {.q, .r} := by
    calc atlasClosure propCharts propChartCl atlasUniv_propCharts_finite (propSet {.q})
        ≤ atlasClosure propCharts propChartCl atlasUniv_propCharts_finite (propSet {.q, .r}) :=
          (atlasClosure propCharts propChartCl atlasUniv_propCharts_finite).monotone
            (by intro x hx; exact Or.inl hx)
      _ = propSet {.q, .r} := hclosed.closure_eq
  exact Set.Subset.antisymm hupper hsub

private lemma atlasClosure_propCharts_r :
    (atlasClosure propCharts propChartCl atlasUniv_propCharts_finite (propSet {.r}) :
      Set ThreeSent) = {.r} := by
  have hfix : atlasStep propCharts propChartCl (propSet {.r}) = propSet {.r} := by
    rw [atlasStep_eq_self_iff]
    intro α x hx
    cases α with
    | one =>
      rw [mem_propChartCl_one_iff] at hx
      rcases hx with hxmem | ⟨hp, _⟩
      · exfalso
        have hx_r : x = .r := hxmem.1
        subst hx_r
        have hx_1 : ThreeSent.r ∈ propCharts .one := hxmem.2
        simp at hx_1
      · exfalso
        have hp_r : ThreeSent.p = .r := hp.1
        cases hp_r
    | two =>
      rw [mem_propChartCl_two_iff] at hx
      rcases hx with hxmem | ⟨hq, _⟩
      · exact hxmem.1
      · exfalso
        have hq_r : ThreeSent.q = .r := hq.1
        cases hq_r
  have hclosed :=
    (isClosed_atlasClosure_iff propCharts propChartCl atlasUniv_propCharts_finite
      (propSet {.r})).mpr hfix
  rw [hclosed.closure_eq, coe_propSet]

private lemma atlasClosure_propCharts_p :
    (atlasClosure propCharts propChartCl atlasUniv_propCharts_finite (propSet {.p}) :
      Set ThreeSent) = {.p, .q, .r} :=
  example_propagation_through_charts.2.2

private lemma atlasClosure_propCharts_pq :
    (atlasClosure propCharts propChartCl atlasUniv_propCharts_finite (propSet {.p, .q}) :
      Set ThreeSent) = {.p, .q, .r} := by
  apply Set.Subset.antisymm
  · intro x _
    cases x <;> simp
  · have hmono := (atlasClosure propCharts propChartCl atlasUniv_propCharts_finite).monotone
      (show propSet {.p} ≤ propSet {.p, .q} by intro x hx; exact Or.inl hx)
    rw [← atlasClosure_propCharts_p]
    exact hmono

private lemma atlasClosure_propCharts_qr :
    (atlasClosure propCharts propChartCl atlasUniv_propCharts_finite (propSet {.q, .r}) :
      Set ThreeSent) = {.q, .r} := by
  have hfix : atlasStep propCharts propChartCl (propSet {.q, .r}) = propSet {.q, .r} := by
    rw [atlasStep_eq_self_iff]
    intro α x hx
    cases α with
    | one =>
      rw [mem_propChartCl_one_iff] at hx
      rcases hx with hxmem | ⟨hp, _⟩
      · exact hxmem.1
      · exfalso
        rcases hp.1 with h | h <;> cases h
    | two =>
      rw [mem_propChartCl_two_iff] at hx
      rcases hx with hxmem | ⟨_, rfl⟩
      · exact hxmem.1
      · simp [propSet]
  have hclosed :=
    (isClosed_atlasClosure_iff propCharts propChartCl atlasUniv_propCharts_finite
      (propSet {.q, .r})).mpr hfix
  rw [hclosed.closure_eq, coe_propSet]

/-- Verification of all 8 chart-restriction tables in `ex:propagation-through-charts`:
for both charts `α ∈ {1, 2}` and all four local subsets `S ⊆ Σ_α`, `C_A(S) ∩ Σ_α = cl_α(S)`. -/
theorem example_propagation_chart_restrictions :
    let C := atlasClosure propCharts propChartCl atlasUniv_propCharts_finite
    ((C ⟨∅, by simp⟩ : Set ThreeSent) ∩ propCharts .one =
        (propChartCl .one ⟨∅, by simp⟩ : Set ThreeSent)) ∧
    ((C ⟨{.p}, by simp⟩ : Set ThreeSent) ∩ propCharts .one =
        (propChartCl .one ⟨{.p}, by simp⟩ : Set ThreeSent)) ∧
    ((C ⟨{.q}, by simp⟩ : Set ThreeSent) ∩ propCharts .one =
        (propChartCl .one ⟨{.q}, by simp⟩ : Set ThreeSent)) ∧
    ((C ⟨{.p, .q}, by simp⟩ : Set ThreeSent) ∩ propCharts .one =
        (propChartCl .one ⟨{.p, .q}, by simp⟩ : Set ThreeSent)) ∧
    ((C ⟨∅, by simp⟩ : Set ThreeSent) ∩ propCharts .two =
        (propChartCl .two ⟨∅, by simp⟩ : Set ThreeSent)) ∧
    ((C ⟨{.q}, by simp⟩ : Set ThreeSent) ∩ propCharts .two =
        (propChartCl .two ⟨{.q}, by simp⟩ : Set ThreeSent)) ∧
    ((C ⟨{.r}, by simp⟩ : Set ThreeSent) ∩ propCharts .two =
        (propChartCl .two ⟨{.r}, by simp⟩ : Set ThreeSent)) ∧
    ((C ⟨{.q, .r}, by simp⟩ : Set ThreeSent) ∩ propCharts .two =
        (propChartCl .two ⟨{.q, .r}, by simp⟩ : Set ThreeSent)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change (atlasClosure propCharts propChartCl atlasUniv_propCharts_finite (propSet ∅) :
      Set ThreeSent) ∩ propCharts .one = _
    rw [atlasClosure_propCharts_empty]
    ext x; cases x <;> simp
  · change (atlasClosure propCharts propChartCl atlasUniv_propCharts_finite (propSet {.p}) :
      Set ThreeSent) ∩ propCharts .one = _
    rw [atlasClosure_propCharts_p]
    ext x; cases x <;> simp
  · change (atlasClosure propCharts propChartCl atlasUniv_propCharts_finite (propSet {.q}) :
      Set ThreeSent) ∩ propCharts .one = _
    rw [atlasClosure_propCharts_q]
    ext x; cases x <;> simp
  · change (atlasClosure propCharts propChartCl atlasUniv_propCharts_finite (propSet {.p, .q}) :
      Set ThreeSent) ∩ propCharts .one = _
    rw [atlasClosure_propCharts_pq]
    ext x; cases x <;> simp
  · change (atlasClosure propCharts propChartCl atlasUniv_propCharts_finite (propSet ∅) :
      Set ThreeSent) ∩ propCharts .two = _
    rw [atlasClosure_propCharts_empty]
    ext x; cases x <;> simp
  · change (atlasClosure propCharts propChartCl atlasUniv_propCharts_finite (propSet {.q}) :
      Set ThreeSent) ∩ propCharts .two = _
    rw [atlasClosure_propCharts_q]
    ext x; cases x <;> simp
  · change (atlasClosure propCharts propChartCl atlasUniv_propCharts_finite (propSet {.r}) :
      Set ThreeSent) ∩ propCharts .two = _
    rw [atlasClosure_propCharts_r]
    ext x; cases x <;> simp
  · change (atlasClosure propCharts propChartCl atlasUniv_propCharts_finite (propSet {.q, .r}) :
      Set ThreeSent) ∩ propCharts .two = _
    rw [atlasClosure_propCharts_qr]
    ext x; cases x <;> simp

/-- Universal chart-restriction property for `ex:propagation-through-charts`: for every chart
`α` and every local subset `S ⊆ Σ_α`, `C_A(S) ∩ Σ_α = cl_α(S)`. -/
theorem example_propagation_conservative (α : TwoChart) (S : Set.Iic (propCharts α)) :
    (atlasClosure propCharts propChartCl atlasUniv_propCharts_finite
      ⟨(S : Set ThreeSent), S.2.trans (subset_atlasUniv propCharts α)⟩ : Set ThreeSent) ∩
        propCharts α = (propChartCl α S : Set ThreeSent) := by
  cases α
  · have hr : ThreeSent.r ∉ (S : Set ThreeSent) := fun h ↦ by
      have := S.2 h
      simp at this
    by_cases hp : ThreeSent.p ∈ (S : Set ThreeSent) <;>
      by_cases hq : ThreeSent.q ∈ (S : Set ThreeSent)
    · have hS : (⟨(S : Set ThreeSent), S.2.trans (subset_atlasUniv propCharts .one)⟩ :
          Set.Iic (atlasUniv propCharts)) = propSet {.p, .q} := by
        apply Subtype.ext; ext x
        cases x <;> simp [hp, hq, hr]
      have hS' : S = ⟨{.p, .q}, by simp⟩ := by
        apply Subtype.ext; ext x
        cases x <;> simp [hp, hq, hr]
      rw [hS, hS']
      exact example_propagation_chart_restrictions.2.2.2.1
    · have hS : (⟨(S : Set ThreeSent), S.2.trans (subset_atlasUniv propCharts .one)⟩ :
          Set.Iic (atlasUniv propCharts)) = propSet {.p} := by
        apply Subtype.ext; ext x
        cases x <;> simp [hp, hq, hr]
      have hS' : S = ⟨{.p}, by simp⟩ := by
        apply Subtype.ext; ext x
        cases x <;> simp [hp, hq, hr]
      rw [hS, hS']
      exact example_propagation_chart_restrictions.2.1
    · have hS : (⟨(S : Set ThreeSent), S.2.trans (subset_atlasUniv propCharts .one)⟩ :
          Set.Iic (atlasUniv propCharts)) = propSet {.q} := by
        apply Subtype.ext; ext x
        cases x <;> simp [hp, hq, hr]
      have hS' : S = ⟨{.q}, by simp⟩ := by
        apply Subtype.ext; ext x
        cases x <;> simp [hp, hq, hr]
      rw [hS, hS']
      exact example_propagation_chart_restrictions.2.2.1
    · have hS : (⟨(S : Set ThreeSent), S.2.trans (subset_atlasUniv propCharts .one)⟩ :
          Set.Iic (atlasUniv propCharts)) = propSet ∅ := by
        apply Subtype.ext; ext x
        cases x <;> simp [hp, hq, hr]
      have hS' : S = ⟨∅, by simp⟩ := by
        apply Subtype.ext; ext x
        cases x <;> simp [hp, hq, hr]
      rw [hS, hS']
      exact example_propagation_chart_restrictions.1
  · have hp : ThreeSent.p ∉ (S : Set ThreeSent) := fun h ↦ by
      have := S.2 h
      simp at this
    by_cases hq : ThreeSent.q ∈ (S : Set ThreeSent) <;>
      by_cases hr : ThreeSent.r ∈ (S : Set ThreeSent)
    · have hS : (⟨(S : Set ThreeSent), S.2.trans (subset_atlasUniv propCharts .two)⟩ :
          Set.Iic (atlasUniv propCharts)) = propSet {.q, .r} := by
        apply Subtype.ext; ext x
        cases x <;> simp [hp, hq, hr]
      have hS' : S = ⟨{.q, .r}, by simp⟩ := by
        apply Subtype.ext; ext x
        cases x <;> simp [hp, hq, hr]
      rw [hS, hS']
      exact example_propagation_chart_restrictions.2.2.2.2.2.2.2
    · have hS : (⟨(S : Set ThreeSent), S.2.trans (subset_atlasUniv propCharts .two)⟩ :
          Set.Iic (atlasUniv propCharts)) = propSet {.q} := by
        apply Subtype.ext; ext x
        cases x <;> simp [hp, hq, hr]
      have hS' : S = ⟨{.q}, by simp⟩ := by
        apply Subtype.ext; ext x
        cases x <;> simp [hp, hq, hr]
      rw [hS, hS']
      exact example_propagation_chart_restrictions.2.2.2.2.2.1
    · have hS : (⟨(S : Set ThreeSent), S.2.trans (subset_atlasUniv propCharts .two)⟩ :
          Set.Iic (atlasUniv propCharts)) = propSet {.r} := by
        apply Subtype.ext; ext x
        cases x <;> simp [hp, hq, hr]
      have hS' : S = ⟨{.r}, by simp⟩ := by
        apply Subtype.ext; ext x
        cases x <;> simp [hp, hq, hr]
      rw [hS, hS']
      exact example_propagation_chart_restrictions.2.2.2.2.2.2.1
    · have hS : (⟨(S : Set ThreeSent), S.2.trans (subset_atlasUniv propCharts .two)⟩ :
          Set.Iic (atlasUniv propCharts)) = propSet ∅ := by
        apply Subtype.ext; ext x
        cases x <;> simp [hp, hq, hr]
      have hS' : S = ⟨∅, by simp⟩ := by
        apply Subtype.ext; ext x
        cases x <;> simp [hp, hq, hr]
      rw [hS, hS']
      exact example_propagation_chart_restrictions.2.2.2.2.1

end Examples

end Papers.arxiv_2606_24909
