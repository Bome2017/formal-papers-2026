module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alon Dogon and Thomas Vidick,
   "Polynomial Hilbert-Schmidt stability of the lamplighter group",
   arXiv:2607.20135 (v1), https://arxiv.org/abs/2607.20135.
   Original paper copyright (c) 2026 Alon Dogon and Thomas Vidick, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in
   Lean 4; no endorsement by the original authors is implied.
   See README.md. -/

public import PaperLib.GroupTheory.Amenable.Growth
public import PaperLib.SetTheory.Descriptive.BorelDistinguishing
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Topology.MetricSpace.Polish
public import Papers.arxiv_2607_20135.CoverFreeFamily
public import Papers.arxiv_2607_20135.IteratedLog

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Efficient Marker Sets and Deterministic LOCAL Color Reduction

This module formalizes Section 5 (`\label{sec:marker-efficient}`) of Alon Dogon and Thomas Vidick,
*Polynomial Hilbert-Schmidt stability of the lamplighter group* (`arXiv:2607.20135v1`), developing
Linial's deterministic distributed LOCAL graph color-reduction algorithm, continuous $F$-proper
colorings and $T$-definability of clopen sets for continuous group actions, and the general
efficient clopen marker construction, building on `IteratedLog` (`Nat.iteratedLog`) and
`CoverFreeFamily` (`Finset.IsCoverFreeFamily`).

## Main declarations

- `SimpleGraph.localColorStep`, `SimpleGraph.LocalColoringAlg`,
  `SimpleGraph.exists_localColorStep_log`, `SimpleGraph.exists_localColoringAlg_quad`:
  deterministic single-round and $(\log^* N + O(1))$-round LOCAL color-reduction algorithms on
  graphs of maximum degree at most $\Delta$.
- `MulAction.IsGroupIndep`, `MulAction.SchreierRel`, `MulAction.IsProperContColoring`,
  `MulAction.IsClopenDefined`, `MulAction.IsSetDefinedWrtMap`, `MulAction.IsMapDefinedWrtMap`:
  $F$-independence, Schreier adjacency (via `MulAction.schreierGraph`), $F$-proper continuous
  colorings, and $T$-definability (instantiated with `Group.wordBall`) for continuous group
  actions.
- `MulAction.exists_isProperContColoring`, `MulAction.exists_clopen_marker`: efficient
  $B_F(r(N))$-defined color reduction to $O(|F|^2)$ colors and existence of $F$-independent
  covering clopen marker sets that are $B_F(\log^* N + O(|F|^2))$-defined.

## Source correspondence

From `main_v1.tex` (`arXiv:2607.20135v1`):

- `\label{sec:marker-efficient}`: `Nat.iteratedLog` (`IteratedLog`), `MulAction.IsGroupIndep`,
  `MulAction.SchreierRel`, `MulAction.schreierGraph`, `Group.wordBall`.
- `\label{def:cont_col}`: `MulAction.IsProperContColoring`,
  `MulAction.isProperContColoring_iff_indep`.
- `\label{def:definability-clopen}`: `MulAction.IsClopenDefined`,
  `MulAction.IsSetDefinedWrtMap`, `MulAction.IsMapDefinedWrtMap`.
- `\label{lem:loca_alg_col_red}`: `SimpleGraph.exists_localColorStep_log`,
  `SimpleGraph.exists_localColoringAlg_quad`.
- `\label{lem:col_red}`: `MulAction.exists_isProperContColoring_of_isClopen`,
  `MulAction.exists_isProperContColoring`.
- `\label{prop:marker_general}`: `MulAction.exists_clopen_marker_of_isClopen`,
  `MulAction.exists_clopen_marker`.
-/

@[expose] public section

namespace Papers.arxiv_2607_20135

open scoped Pointwise

universe u

/-! ### Deterministic Distributed LOCAL Color Reduction (Linial) -/

namespace SimpleGraph

open _root_.SimpleGraph _root_.Finset

/-- Given a finite family `S : Fin N → Finset (Fin M)`, a deterministic single-round LOCAL
color-reduction rule maps a vertex's current color `c₀ : Fin N` and the finset
`K : Finset (Fin N)` of its neighbors' colors to an element `m : Fin M` in `S c₀` not appearing in
`K.biUnion S` (falling back to `0` when the difference is empty). -/
noncomputable def localColorStep {N M : ℕ} (S : Fin N → Finset (Fin M))
    [NeZero M] (c₀ : Fin N) (K : Finset (Fin N)) : Fin M :=
  by
    classical
    exact if h : (S c₀ \ K.biUnion S).Nonempty then h.choose else 0

/-- Spec of `SimpleGraph.localColorStep`: whenever `S` is `Δ`-cover-free, `c₀ ∉ K`, and
`K.card ≤ Δ`, `localColorStep S c₀ K` lies in `S c₀` and avoids every `S c` for `c ∈ K`. -/
theorem localColorStep_mem {Δ N M : ℕ} (S : Fin N → Finset (Fin M))
    (hS : Finset.IsCoverFreeFamily Δ S) [NeZero M] {c₀ : Fin N} {K : Finset (Fin N)}
    (hK : c₀ ∉ K) (hcard : K.card ≤ Δ) :
    localColorStep S c₀ K ∈ S c₀ ∧ ∀ c ∈ K, localColorStep S c₀ K ∉ S c := by
  classical
  have hne : (S c₀ \ K.biUnion S).Nonempty :=
    Finset.isCoverFreeFamily_iff_sdiff_nonempty.mp hS c₀ K hK hcard
  have hmem : localColorStep S c₀ K ∈ S c₀ \ K.biUnion S := by
    dsimp [localColorStep]
    rw [dite_eq_left hne]
    exact hne.choose_spec
  have hm := Finset.mem_sdiff.mp hmem
  exact ⟨hm.1, fun c hc hmemc ↦ hm.2 (Finset.mem_biUnion.mpr ⟨c, hc, hmemc⟩)⟩

/-- Application of a single deterministic LOCAL rule `step : Fin N → Finset (Fin N) → Fin M`
at every vertex of a locally finite graph `G` using its finite neighbor color set. -/
noncomputable def applyLocalStep {V : Type*} (G : SimpleGraph V)
    [∀ v, Fintype (G.neighborSet v)] {N M : ℕ} (step : Fin N → Finset (Fin N) → Fin M)
    (φ : V → Fin N) (v : V) : Fin M :=
  step (φ v) ((G.neighborFinset v).image φ)

/-- Definitional unfolding of `SimpleGraph.applyLocalStep`. -/
theorem applyLocalStep_def {V : Type*} (G : SimpleGraph V)
    [∀ v, Fintype (G.neighborSet v)] {N M : ℕ} (step : Fin N → Finset (Fin N) → Fin M)
    (φ : V → Fin N) (v : V) :
    applyLocalStep G step φ v = step (φ v) ((G.neighborFinset v).image φ) :=
  rfl

/-- A deterministic single-round rule `step : Fin N → Finset (Fin N) → Fin M` built from a
`Δ`-cover-free family `S : Fin N → Finset (Fin M)` turns every proper `Fin N`-coloring of a
graph `G` of maximum degree at most `Δ` into a proper `Fin M`-coloring. -/
theorem localColorStep_valid {Δ N M : ℕ} (S : Fin N → Finset (Fin M))
    (hS : Finset.IsCoverFreeFamily Δ S) [NeZero M] {V : Type*} (G : SimpleGraph V)
    [∀ v, Fintype (G.neighborSet v)] (hdeg : ∀ v : V, G.degree v ≤ Δ)
    (C : G.Coloring (Fin N)) :
    ∀ {u v : V}, G.Adj u v →
      applyLocalStep G (localColorStep S) C u ≠
      applyLocalStep G (localColorStep S) C v := by
  classical
  intro u v huv
  let Ku : Finset (Fin N) := (G.neighborFinset u).image C
  let Kv : Finset (Fin N) := (G.neighborFinset v).image C
  have hCu_not : C u ∉ Ku := by
    simp only [Ku, Finset.mem_image, G.mem_neighborFinset]
    rintro ⟨w, huw, hCw⟩
    exact C.valid huw hCw.symm
  have hCv_not : C v ∉ Kv := by
    simp only [Kv, Finset.mem_image, G.mem_neighborFinset]
    rintro ⟨w, hvw, hCw⟩
    exact C.valid hvw hCw.symm
  have hKu_card : Ku.card ≤ Δ := (Finset.card_image_le).trans (by
    simpa [G.card_neighborFinset_eq_degree] using hdeg u)
  have hKv_card : Kv.card ≤ Δ := (Finset.card_image_le).trans (by
    simpa [G.card_neighborFinset_eq_degree] using hdeg v)
  have hspec_u := localColorStep_mem S hS hCu_not hKu_card
  have hspec_v := localColorStep_mem S hS hCv_not hKv_card
  have hCv_in_Ku : C v ∈ Ku :=
    Finset.mem_image.mpr ⟨v, (G.mem_neighborFinset u v).mpr huv, rfl⟩
  rw [applyLocalStep_def, applyLocalStep_def]
  intro heq
  exact hspec_u.2 (C v) hCv_in_Ku (heq ▸ hspec_v.1)

/-- Single-round deterministic LOCAL color reduction: for `1 ≤ Δ` and `2 ≤ N`, there exists a
deterministic single-round rule
`Fin N → Finset (Fin N) → Fin (5 * ⌈(Δ : ℝ) ^ 2 * Real.log N⌉₊)`
converting any proper `Fin N`-coloring of any graph of maximum degree at most `Δ` into a proper
`Fin (5 * ⌈(Δ : ℝ) ^ 2 * Real.log N⌉₊)`-coloring. -/
theorem exists_localColorStep_log {Δ N : ℕ} (hΔ : 1 ≤ Δ) (hN : 2 ≤ N) :
    ∃ step : Fin N → Finset (Fin N) → Fin (5 * ⌈(Δ : ℝ) ^ 2 * Real.log (N : ℝ)⌉₊),
      ∀ {V : Type*} (G : SimpleGraph V) [∀ v, Fintype (G.neighborSet v)],
        (∀ v : V, G.degree v ≤ Δ) →
        ∀ C : G.Coloring (Fin N),
          ∃ C' : G.Coloring (Fin (5 * ⌈(Δ : ℝ) ^ 2 * Real.log (N : ℝ)⌉₊)),
            (∀ v : V, C' v = applyLocalStep G step C v) := by
  obtain ⟨S, hS⟩ := Finset.exists_isCoverFreeFamily_log hΔ hN
  have hlog : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hceil : 0 < ⌈(Δ : ℝ) ^ 2 * Real.log (N : ℝ)⌉₊ := Nat.ceil_pos.mpr (by positivity)
  have : NeZero (5 * ⌈(Δ : ℝ) ^ 2 * Real.log (N : ℝ)⌉₊) := ⟨by omega⟩
  refine ⟨localColorStep S, fun G _ hdeg C ↦
    ⟨⟨fun v ↦ applyLocalStep G (localColorStep S) C v,
      fun huv ↦ localColorStep_valid S hS G hdeg C huv⟩, fun _ ↦ rfl⟩⟩

/-- A deterministic multi-round LOCAL color-reduction algorithm with fixed input color bound
`N` and output color bound `M`, represented inductively as a chain of single-round local rules. -/
inductive LocalColoringAlg : ℕ → ℕ → ℕ → Type
  | nil (N : ℕ) : LocalColoringAlg 0 N N
  | cons {r N₁ N₂ N₃ : ℕ} (step : Fin N₁ → Finset (Fin N₁) → Fin N₂)
      (rest : LocalColoringAlg r N₂ N₃) : LocalColoringAlg (r + 1) N₁ N₃

namespace LocalColoringAlg

/-- Execute an `r`-round deterministic LOCAL coloring algorithm on a locally finite graph `G`
starting from an initial coloring `φ : V → Fin N`. -/
noncomputable def eval {V : Type*} (G : SimpleGraph V) [∀ v, Fintype (G.neighborSet v)] :
    {r N M : ℕ} → LocalColoringAlg r N M → (V → Fin N) → (V → Fin M)
  | 0, _, _, .nil _, φ => φ
  | _ + 1, _, _, .cons step rest, φ => rest.eval G (applyLocalStep G step φ)

@[simp, grind =]
theorem eval_nil {V : Type*} (G : SimpleGraph V) [∀ v, Fintype (G.neighborSet v)]
    (N : ℕ) (φ : V → Fin N) :
    (nil N).eval G φ = φ := rfl

@[simp, grind =]
theorem eval_cons {V : Type*} (G : SimpleGraph V) [∀ v, Fintype (G.neighborSet v)]
    {r N₁ N₂ N₃ : ℕ} (step : Fin N₁ → Finset (Fin N₁) → Fin N₂)
    (rest : LocalColoringAlg r N₂ N₃) (φ : V → Fin N₁) :
    (cons step rest).eval G φ = rest.eval G (applyLocalStep G step φ) := rfl

/-- Concatenation of two deterministic LOCAL coloring algorithms (indexed by `r₂ + r₁`). -/
def comp : {r₁ r₂ N₁ N₂ N₃ : ℕ} →
    LocalColoringAlg r₁ N₁ N₂ → LocalColoringAlg r₂ N₂ N₃ → LocalColoringAlg (r₂ + r₁) N₁ N₃
  | 0, _, _, _, _, .nil _, alg₂ => alg₂
  | _ + 1, _, _, _, _, .cons step rest, alg₂ => LocalColoringAlg.cons step (rest.comp alg₂)

/-- Execute-then-compose specification for `LocalColoringAlg.comp`. -/
@[simp, grind =]
theorem eval_comp {V : Type*} (G : SimpleGraph V) [∀ v, Fintype (G.neighborSet v)] :
    ∀ {r₁ r₂ N₁ N₂ N₃ : ℕ} (alg₁ : LocalColoringAlg r₁ N₁ N₂)
      (alg₂ : LocalColoringAlg r₂ N₂ N₃) (φ : V → Fin N₁),
      (alg₁.comp alg₂).eval G φ = alg₂.eval G (alg₁.eval G φ)
  | 0, _, _, _, _, .nil _, _, _ => rfl
  | _ + 1, _, _, _, _, .cons step rest, alg₂, φ => by
    simpa [comp, eval_cons] using eval_comp G rest alg₂ (applyLocalStep G step φ)

/-- Stepwise soundness of an `r`-round LOCAL algorithm (at universe level `u`): every step in
the chain maps proper colorings of graphs of maximum degree at most `Δ` to proper colorings. -/
def StepSound (Δ : ℕ) : {r N M : ℕ} → LocalColoringAlg r N M → Prop
  | 0, _, _, .nil _ => True
  | _ + 1, N₁, _, .cons step rest =>
    (∀ {V : Type u} (G : SimpleGraph V) [∀ v, Fintype (G.neighborSet v)],
      (∀ v : V, G.degree v ≤ Δ) →
      ∀ C : G.Coloring (Fin N₁), ∀ {u v : V}, G.Adj u v →
        applyLocalStep G step C u ≠ applyLocalStep G step C v) ∧
    rest.StepSound Δ

theorem stepSound_comp {Δ r₁ r₂ N₁ N₂ N₃ : ℕ} {alg₁ : LocalColoringAlg r₁ N₁ N₂}
    {alg₂ : LocalColoringAlg r₂ N₂ N₃} (h₁ : alg₁.StepSound.{u} Δ)
    (h₂ : alg₂.StepSound.{u} Δ) :
    (alg₁.comp alg₂).StepSound.{u} Δ := by
  induction alg₁ with
  | nil _ => exact h₂
  | cons _ _ ih => exact ⟨h₁.1, ih h₁.2 h₂⟩

/-- An `r`-round LOCAL algorithm is sound for maximum degree `Δ` if it maps every proper
`Fin N`-coloring of any locally finite graph of maximum degree at most `Δ` to a proper
`Fin M`-coloring. -/
def IsSound (Δ : ℕ) {r N M : ℕ} (alg : LocalColoringAlg r N M) : Prop :=
  ∀ {V : Type u} (G : SimpleGraph V) [∀ v, Fintype (G.neighborSet v)],
    (∀ v : V, G.degree v ≤ Δ) →
    ∀ C : G.Coloring (Fin N), ∀ {u v : V}, G.Adj u v → alg.eval G C u ≠ alg.eval G C v

theorem isSound_nil (Δ N : ℕ) : (nil N).IsSound.{u} Δ :=
  fun _ _ _ C _ _ huv ↦ C.valid huv

theorem isSound_cons {Δ r N₁ N₂ N₃ : ℕ} {step : Fin N₁ → Finset (Fin N₁) → Fin N₂}
    {rest : LocalColoringAlg r N₂ N₃}
    (hstep : ∀ {V : Type u} (G : SimpleGraph V) [∀ v, Fintype (G.neighborSet v)],
      (∀ v : V, G.degree v ≤ Δ) →
      ∀ C : G.Coloring (Fin N₁), ∀ {u v : V}, G.Adj u v →
        applyLocalStep G step C u ≠ applyLocalStep G step C v)
    (hrest : rest.IsSound.{u} Δ) :
    (cons step rest).IsSound.{u} Δ := by
  intro V G _ hdeg C u v huv
  let C' : G.Coloring (Fin N₂) := .mk (applyLocalStep G step C) fun h ↦ hstep G hdeg C h
  exact hrest G hdeg C' huv

theorem isSound_comp {Δ r₁ r₂ N₁ N₂ N₃ : ℕ} {alg₁ : LocalColoringAlg r₁ N₁ N₂}
    {alg₂ : LocalColoringAlg r₂ N₂ N₃} (h₁ : alg₁.IsSound.{u} Δ) (h₂ : alg₂.IsSound.{u} Δ) :
    (alg₁.comp alg₂).IsSound.{u} Δ := by
  intro V G _ hdeg C u v huv
  rw [eval_comp]
  let C' : G.Coloring (Fin N₂) := .mk (alg₁.eval G C) fun h ↦ h₁ G hdeg C h
  exact h₂ G hdeg C' huv

end LocalColoringAlg

private lemma exists_local_alg_sq_aux (Δ : ℕ) (hΔ : 1 ≤ Δ) :
    ∀ M N : ℕ, 1 ≤ N → N ≤ M ^ 2 →
      ∃ (r K : ℕ) (alg : LocalColoringAlg r N K),
        K ≤ (21 * Δ) ^ 4 ∧ r ≤ Nat.iteratedLog M + 1 ∧ alg.StepSound.{u} Δ := by
  intro M
  induction M using Nat.strongRecOn with
  | ind M ih =>
    intro N hN1 hNM
    by_cases hsmall : N ≤ (21 * Δ) ^ 4
    · exact ⟨0, N, .nil N, hsmall, Nat.zero_le _, trivial⟩
    · have hbig : (21 * Δ) ^ 4 < N := not_le.mp hsmall
      have h21_ge : 21 ≤ 21 * Δ := Nat.le_mul_of_pos_right 21 hΔ
      have hN_ge_21_4 : 21 ^ 4 < N := lt_of_le_of_lt (Nat.pow_le_pow_left h21_ge 4) hbig
      have hN2 : 2 ≤ N := by omega
      let N' := 5 * ⌈(Δ : ℝ) ^ 2 * Real.log (N : ℝ)⌉₊
      have hN'_pos : 1 ≤ N' := by
        have hlog : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
        have hceil : 0 < ⌈(Δ : ℝ) ^ 2 * Real.log (N : ℝ)⌉₊ := Nat.ceil_pos.mpr (by positivity)
        omega
      obtain ⟨S, hS⟩ := Finset.exists_isCoverFreeFamily_log hΔ hN2
      have : NeZero N' := ⟨by omega⟩
      let step := localColorStep S
      have hstep : ∀ {V : Type u} (G : SimpleGraph V) [∀ v, Fintype (G.neighborSet v)],
          (∀ v : V, G.degree v ≤ Δ) →
          ∀ C : G.Coloring (Fin N), ∀ {u v : V}, G.Adj u v →
            applyLocalStep G step C u ≠ applyLocalStep G step C v :=
        fun G _ hdeg C _ _ huv ↦ localColorStep_valid S hS G hdeg C huv
      by_cases hN'_small : N' ≤ (21 * Δ) ^ 4
      · refine ⟨1, N', .cons step (.nil N'), hN'_small, by omega, ⟨hstep, trivial⟩⟩
      · have hN'_big : (21 * Δ) ^ 4 < N' := not_le.mp hN'_small
        have hM_gt_441 : 441 < M := by
          by_contra hle
          have h1 : M ≤ 441 := not_lt.mp hle
          have h2 : M ^ 2 ≤ 441 ^ 2 := Nat.pow_le_pow_left h1 2
          have h3 : 441 ^ 2 = 21 ^ 4 := by norm_num
          omega
        have hM_gt_2 : 2 < M := by omega
        let M' := ⌈Real.log (M : ℝ)⌉₊
        have hM'_lt : M' < M := Nat.ceil_log_lt_self hM_gt_2
        have hN'_le_real : (N' : ℝ) ≤ 5 * (Δ : ℝ) ^ 2 * Real.log (N : ℝ) + 5 := by
          have hceil := Nat.ceil_lt_add_one (show 0 ≤ (Δ : ℝ) ^ 2 * Real.log (N : ℝ) by positivity)
          dsimp [N']
          push_cast
          linarith
        have hbig_real : ((21 * (Δ : ℝ)) ^ 4) < 5 * (Δ : ℝ) ^ 2 * Real.log (N : ℝ) + 5 := by
          have h1 : ((21 * (Δ : ℝ)) ^ 4) < (N' : ℝ) := by exact_mod_cast hN'_big
          linarith
        have hΔ1 : (1 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ
        have hlogN_gt : 38895 * (Δ : ℝ) ^ 2 < Real.log (N : ℝ) := by
          have h1 : 21 ^ 4 * (Δ : ℝ) ^ 4 < 5 * (Δ : ℝ) ^ 2 * Real.log (N : ℝ) + 5 := by
            linarith [show (21 * (Δ : ℝ)) ^ 4 = 21 ^ 4 * (Δ : ℝ) ^ 4 by ring]
          have hΔ4_ge : (1 : ℝ) ≤ (Δ : ℝ) ^ 4 := one_le_pow₀ hΔ1
          have h2 : 194475 * (Δ : ℝ) ^ 4 < 5 * (Δ : ℝ) ^ 2 * Real.log (N : ℝ) := by
            linarith [show (21 : ℝ) ^ 4 * (Δ : ℝ) ^ 4 = 194481 * (Δ : ℝ) ^ 4 by norm_num]
          have hposD : 0 < (Δ : ℝ) ^ 2 := by positivity
          nlinarith
        have hlogM_gt_4 : (4 : ℝ) < Real.log (M : ℝ) := by
          have hexp4 : Real.exp 4 < (M : ℝ) := by
            have he1 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
            have hexp4' : Real.exp 4 = (Real.exp 1) ^ 4 := by
              rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
            have hpow : (Real.exp 1) ^ 4 < (3 : ℝ) ^ 4 :=
              pow_lt_pow_left₀ he1 (Real.exp_nonneg 1) (by omega)
            have hMreal : (441 : ℝ) < (M : ℝ) := by exact_mod_cast hM_gt_441
            linarith
          rwa [Real.lt_log_iff_exp_lt (by positivity)]
        have hlogN_le_two : Real.log (N : ℝ) ≤ 2 * Real.log (M : ℝ) := by
          have hN_posR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
          have hNM_real : (N : ℝ) ≤ (M : ℝ) ^ 2 := by exact_mod_cast hNM
          calc Real.log (N : ℝ) ≤ Real.log ((M : ℝ) ^ 2) := Real.log_le_log hN_posR hNM_real
            _ = 2 * Real.log (M : ℝ) := by rw [Real.log_pow]; norm_num
        have hN'_le_sq_real : (N' : ℝ) ≤ (Real.log (M : ℝ)) ^ 2 := by
          have hfive : 5 * (Δ : ℝ) ^ 2 ≤ Real.log (N : ℝ) / 7779 := by linarith
          have hlogN_pos : 0 ≤ Real.log (N : ℝ) := by positivity
          have h1 : 5 * (Δ : ℝ) ^ 2 * Real.log (N : ℝ) ≤ (Real.log (N : ℝ)) ^ 2 / 7779 := by
            nlinarith
          have h2 : (Real.log (N : ℝ)) ^ 2 ≤ 4 * (Real.log (M : ℝ)) ^ 2 := by nlinarith
          nlinarith
        have hN'_le_M'2 : N' ≤ M' ^ 2 := by
          have hM'R : (N' : ℝ) ≤ (M' : ℝ) ^ 2 :=
            hN'_le_sq_real.trans (pow_le_pow_left₀ (by linarith) (Nat.le_ceil _) 2)
          exact_mod_cast hM'R
        obtain ⟨r, K, rest, hK, hr, hrest⟩ := ih M' hM'_lt N' hN'_pos hN'_le_M'2
        refine ⟨r + 1, K, .cons step rest, hK, ?_, ⟨hstep, hrest⟩⟩
        have hiterM := Nat.iteratedLog_of_gt_two hM_gt_2
        have hM'eq : M' = ⌈Real.log (M : ℝ)⌉₊ := rfl
        rw [hiterM]
        rw [hM'eq] at hr
        omega

/-- Full deterministic LOCAL color reduction (Linial), stepwise-sound version: there exist
universal constants `C_r, C_col : ℕ` (`0 < C_col`) such that for all `1 ≤ Δ` and `1 ≤ N`, there is
a deterministic LOCAL coloring algorithm of at most `Nat.iteratedLog N + C_r` rounds reducing
`Fin N` to `Fin (C_col * Δ ^ 2)` where every step preserves properness. -/
theorem exists_localColoringAlg_quad_stepSound :
    ∃ C_r C_col : ℕ, 0 < C_col ∧
      ∀ {Δ N : ℕ}, 1 ≤ Δ → 1 ≤ N →
        ∃ (r : ℕ) (alg : LocalColoringAlg r N (C_col * Δ ^ 2)),
          r ≤ Nat.iteratedLog N + C_r ∧ alg.StepSound.{u} Δ := by
  refine ⟨2, 1764, by omega, fun {Δ N} hΔ hN ↦ ?_⟩
  obtain ⟨r, K, alg, hK, hr, halg⟩ :=
    exists_local_alg_sq_aux.{u} Δ hΔ N N hN (Nat.le_self_pow (by omega) N)
  obtain ⟨S, hS⟩ := Finset.exists_isCoverFreeFamily_quad hΔ hK
  have : NeZero (1764 * Δ ^ 2) := ⟨by positivity⟩
  let step := localColorStep S
  refine ⟨1 + r, alg.comp (.cons step (.nil _)), by omega, ?_⟩
  refine alg.stepSound_comp halg ⟨fun G _ hdeg C _ _ huv ↦ ?_, trivial⟩
  exact localColorStep_valid S hS G hdeg C huv

private lemma isSound_of_stepSound {Δ r N M : ℕ} {alg : LocalColoringAlg r N M}
    (h : alg.StepSound.{u} Δ) : alg.IsSound.{u} Δ := by
  induction alg with
  | nil _ => exact LocalColoringAlg.isSound_nil _ _
  | cons step rest ih =>
    exact LocalColoringAlg.isSound_cons (fun G _ hdeg C _ _ huv ↦ h.1 G hdeg C huv) (ih h.2)

/-- Full deterministic LOCAL color reduction (Linial): there exist universal constants
`C_r, C_col : ℕ` (`0 < C_col`) such that for all `1 ≤ Δ` and `1 ≤ N`, there is a deterministic
LOCAL coloring algorithm of at most `Nat.iteratedLog N + C_r` rounds that maps any proper
`Fin N`-coloring of any locally finite graph of maximum degree at most `Δ` to a proper
`Fin (C_col * Δ ^ 2)`-coloring. -/
theorem exists_localColoringAlg_quad :
    ∃ C_r C_col : ℕ, 0 < C_col ∧
      ∀ {Δ N : ℕ}, 1 ≤ Δ → 1 ≤ N →
        ∃ (r : ℕ) (alg : LocalColoringAlg r N (C_col * Δ ^ 2)),
          r ≤ Nat.iteratedLog N + C_r ∧ alg.IsSound.{u} Δ := by
  obtain ⟨C_r, C_col, hpos, h⟩ := exists_localColoringAlg_quad_stepSound.{u}
  exact ⟨C_r, C_col, hpos, fun hΔ hN ↦
    let ⟨r, alg, hr, hs⟩ := h hΔ hN; ⟨r, alg, hr, isSound_of_stepSound hs⟩⟩

end SimpleGraph

/-! ### Continuous Colorings, Clopen Definability, and General Efficient Marker Lemma -/

namespace MulAction

open _root_.MulAction

/-- A subset `A : Set X` is `F`-independent for the action of `Γ` on `X` if `g • A` and `A` are
disjoint for every non-identity element `g ∈ F`. -/
def IsGroupIndep {Γ X : Type*} [Group Γ] [MulAction Γ X] (F : Finset Γ) (A : Set X) : Prop :=
  ∀ g ∈ F, g ≠ 1 → Disjoint (g • A) A

/-- Definitional unfolding of `MulAction.IsGroupIndep`. -/
theorem isGroupIndep_def {Γ X : Type*} [Group Γ] [MulAction Γ X] (F : Finset Γ) (A : Set X) :
    IsGroupIndep F A ↔ ∀ g ∈ F, g ≠ 1 → Disjoint (g • A) A :=
  Iff.rfl

@[simp, grind =]
theorem isGroupIndep_iff_smul_notMem {Γ X : Type*} [Group Γ] [MulAction Γ X]
    {F : Finset Γ} {A : Set X} :
    IsGroupIndep F A ↔ ∀ g ∈ F, g ≠ 1 → ∀ x ∈ A, g • x ∉ A := by
  rw [isGroupIndep_def]
  refine forall₃_congr fun g _ _ ↦ ?_
  rw [Set.disjoint_left]
  constructor
  · intro h x hx hgx
    exact h (Set.mem_smul_set.mpr ⟨x, hx, rfl⟩) hgx
  · rintro h _ ⟨x, hx, rfl⟩ hgx
    exact h x hx hgx

/-- Monotonicity of `F`-independence under shrinking `A` or `F`. -/
theorem IsGroupIndep.mono {Γ X : Type*} [Group Γ] [MulAction Γ X]
    {F₁ F₂ : Finset Γ} {A₁ A₂ : Set X} (h : IsGroupIndep F₂ A₂) (hF : F₁ ⊆ F₂) (hA : A₁ ⊆ A₂) :
    IsGroupIndep F₁ A₁ :=
  fun g hg hne ↦ (h g (hF hg) hne).mono (Set.smul_set_mono hA) hA

/-- The induced Schreier adjacency relation on a subset `Y : Set X`: two elements `x, y : Y` are
related when `y.1 = g • x.1` for some `g ∈ F \ {1}`. -/
def SchreierRel {Γ X : Type*} [Group Γ] [MulAction Γ X]
    (F : Finset Γ) (Y : Set X) (x y : Y) : Prop :=
  ∃ g ∈ F, g ≠ 1 ∧ g • x.1 = y.1

/-- Definitional unfolding of `MulAction.SchreierRel`. -/
theorem schreierRel_def {Γ X : Type*} [Group Γ] [MulAction Γ X]
    (F : Finset Γ) (Y : Set X) (x y : Y) :
    SchreierRel F Y x y ↔ ∃ g ∈ F, g ≠ 1 ∧ g • x.1 = y.1 :=
  Iff.rfl

/-- Symmetry of `MulAction.SchreierRel` when `F` is closed under inversion. -/
theorem schreierRel_symm {Γ X : Type*} [Group Γ] [MulAction Γ X]
    {F : Finset Γ} (hFsym : ∀ g ∈ F, g⁻¹ ∈ F) {Y : Set X} :
    ∀ {x y : Y}, SchreierRel F Y x y → SchreierRel F Y y x := by
  rintro x y ⟨g, hg, hne, hgx⟩
  exact ⟨g⁻¹, hFsym g hg, inv_ne_one.mpr hne, by rw [← hgx, inv_smul_smul]⟩

private lemma induce_schreierGraph_adj {Γ X : Type*} [Group Γ] [MulAction Γ X]
    {F : Finset Γ} (hFsym : ∀ g ∈ F, g⁻¹ ∈ F) {Y : Set X} {x y : Y} :
    ((_root_.MulAction.schreierGraph Γ (F : Set Γ) X).induce Y).Adj x y ↔
      x ≠ y ∧ SchreierRel F Y x y := by
  have hFset_sym : ((F : Set Γ)⁻¹) = (F : Set Γ) :=
    Set.ext fun g ↦ ⟨fun hg ↦ by simpa using hFsym g⁻¹ hg, fun hg ↦ hFsym g hg⟩
  rw [SimpleGraph.induce_adj, _root_.MulAction.schreierGraph_adj_of_symm hFset_sym]
  constructor
  · rintro ⟨hne, g, hg, hgx⟩
    have hxy : x ≠ y := fun h ↦ hne (congrArg Subtype.val h)
    have hg1 : g ≠ 1 := by
      rintro rfl
      rw [one_smul] at hgx
      exact hne hgx
    exact ⟨hxy, g, hg, hg1, hgx⟩
  · rintro ⟨hxy, g, hg, _, hgx⟩
    exact ⟨fun h ↦ hxy (Subtype.ext h), g, hg, hgx⟩

/-- A map `φ : Y → Fin N` is an `F`-proper continuous coloring on `Y` if `φ` is continuous and
Schreier-related points `x, y : Y` (`SchreierRel F Y x y`) receive distinct colors. -/
def IsProperContColoring {Γ X : Type*} [Group Γ] [TopologicalSpace X] [MulAction Γ X]
    (F : Finset Γ) (Y : Set X) {N : ℕ} (φ : Y → Fin N) : Prop :=
  Continuous φ ∧ ∀ x y : Y, SchreierRel F Y x y → φ x ≠ φ y

/-- Definitional unfolding of `MulAction.IsProperContColoring`. -/
theorem isProperContColoring_def {Γ X : Type*} [Group Γ] [TopologicalSpace X] [MulAction Γ X]
    (F : Finset Γ) (Y : Set X) {N : ℕ} (φ : Y → Fin N) :
    IsProperContColoring F Y φ ↔ Continuous φ ∧ ∀ x y : Y, SchreierRel F Y x y → φ x ≠ φ y :=
  Iff.rfl

/-- Fiber characterization of `F`-proper continuous colorings: `φ : Y → Fin N` is `F`-proper
continuous if and only if `φ` is continuous and each color class `Subtype.val '' (φ ⁻¹' {i})`
is `F`-independent. -/
theorem isProperContColoring_iff_indep {Γ X : Type*} [Group Γ] [TopologicalSpace X] [MulAction Γ X]
    {F : Finset Γ} {Y : Set X} {N : ℕ} {φ : Y → Fin N} :
    IsProperContColoring F Y φ ↔
      Continuous φ ∧ ∀ i : Fin N, IsGroupIndep F (Subtype.val '' (φ ⁻¹' {i})) := by
  rw [isProperContColoring_def]
  refine and_congr_right fun _ ↦ ⟨fun h i ↦ ?_, fun h x y hxy hEq ↦ ?_⟩
  · rw [isGroupIndep_iff_smul_notMem]
    rintro g hg hne _ ⟨x, hx, rfl⟩ ⟨y, hy, hgy⟩
    have hx' : φ x = i := hx
    have hy' : φ y = i := hy
    exact h x y ⟨g, hg, hne, hgy.symm⟩ (hx'.trans hy'.symm)
  · obtain ⟨g, hg, hne, hgx⟩ := hxy
    have hdisj := (isGroupIndep_iff_smul_notMem.mp (h (φ x))) g hg hne x.1 ⟨x, rfl, rfl⟩
    exact hdisj (hgx.symm ▸ ⟨y, hEq.symm, rfl⟩)

/-- An inductive Boolean-algebra definability predicate on `Set X` relative to `Y` and a finite
generator family `B : ι → Set X` under shifts by `T : Finset Γ`. -/
inductive IsClopenDefined {Γ X : Type*} [Group Γ] [MulAction Γ X]
    (T : Finset Γ) {ι : Type*} [Fintype ι] (B : ι → Set X) (Y : Set X) : Set X → Prop
  | empty : IsClopenDefined T B Y ∅
  | univ : IsClopenDefined T B Y Y
  | gen (g : Γ) (hg : g ∈ T) (i : ι) : IsClopenDefined T B Y ((g • B i) ∩ Y)
  | union {A₁ A₂ : Set X} : IsClopenDefined T B Y A₁ → IsClopenDefined T B Y A₂ →
      IsClopenDefined T B Y (A₁ ∪ A₂)
  | inter {A₁ A₂ : Set X} : IsClopenDefined T B Y A₁ → IsClopenDefined T B Y A₂ →
      IsClopenDefined T B Y (A₁ ∩ A₂)
  | sdiff_self {A : Set X} : IsClopenDefined T B Y A → IsClopenDefined T B Y (Y \ A)

/-- Definitional `T`-definability of a set `A : Set X` relative to a finite coloring
`φ : Y → Fin N`, using the fibers `Subtype.val '' (φ ⁻¹' {i})` as base sets. -/
def IsSetDefinedWrtMap {Γ X : Type*} [Group Γ] [MulAction Γ X]
    (T : Finset Γ) (Y : Set X) {N : ℕ} (φ : Y → Fin N) (A : Set X) : Prop :=
  IsClopenDefined T (fun i : Fin N ↦ Subtype.val '' (φ ⁻¹' {i})) Y A

/-- Definitional `T`-definability of a finite coloring `ψ : Y → Fin M` with respect to
`φ : Y → Fin N`. -/
def IsMapDefinedWrtMap {Γ X : Type*} [Group Γ] [MulAction Γ X]
    (T : Finset Γ) (Y : Set X) {N M : ℕ} (φ : Y → Fin N) (ψ : Y → Fin M) : Prop :=
  ∀ j : Fin M, IsSetDefinedWrtMap T Y φ (Subtype.val '' (ψ ⁻¹' {j}))

theorem isSetDefinedWrtMap_def {Γ X : Type*} [Group Γ] [MulAction Γ X]
    (T : Finset Γ) (Y : Set X) {N : ℕ} (φ : Y → Fin N) (A : Set X) :
    IsSetDefinedWrtMap T Y φ A ↔
      IsClopenDefined T (fun i : Fin N ↦ Subtype.val '' (φ ⁻¹' {i})) Y A :=
  Iff.rfl

theorem isMapDefinedWrtMap_def {Γ X : Type*} [Group Γ] [MulAction Γ X]
    (T : Finset Γ) (Y : Set X) {N M : ℕ} (φ : Y → Fin N) (ψ : Y → Fin M) :
    IsMapDefinedWrtMap T Y φ ψ ↔
      ∀ j : Fin M, IsSetDefinedWrtMap T Y φ (Subtype.val '' (ψ ⁻¹' {j})) :=
  Iff.rfl

namespace IsClopenDefined

theorem subset {Γ X : Type*} [Group Γ] [MulAction Γ X]
    {T : Finset Γ} {ι : Type*} [Fintype ι] {B : ι → Set X} {Y A : Set X}
    (hA : IsClopenDefined T B Y A) : A ⊆ Y := by
  induction hA with
  | empty => exact Set.empty_subset Y
  | univ => exact Set.Subset.rfl
  | gen _ _ _ => exact Set.inter_subset_right
  | union _ _ ih₁ ih₂ => exact Set.union_subset ih₁ ih₂
  | inter _ _ ih₁ _ => exact Set.inter_subset_left.trans ih₁
  | sdiff_self _ _ => exact Set.sdiff_subset

theorem isClopen {Γ X : Type*} [Group Γ] [TopologicalSpace X] [MulAction Γ X]
    [ContinuousConstSMul Γ X] {T : Finset Γ} {ι : Type*} [Fintype ι] {B : ι → Set X}
    {Y A : Set X} (hY : IsClopen Y) (hB : ∀ i, IsClopen (B i)) (hA : IsClopenDefined T B Y A) :
    IsClopen A := by
  induction hA with
  | empty => exact isClopen_empty
  | univ => exact hY
  | gen g _ i => exact IsClopen.inter ⟨(hB i).1.smul g, (hB i).2.smul g⟩ hY
  | union _ _ ih₁ ih₂ => exact ih₁.union ih₂
  | inter _ _ ih₁ ih₂ => exact ih₁.inter ih₂
  | sdiff_self _ ih => exact hY.diff ih

theorem mono {Γ X : Type*} [Group Γ] [MulAction Γ X]
    {T₁ T₂ : Finset Γ} {ι : Type*} [Fintype ι] {B : ι → Set X} {Y A : Set X}
    (hT : T₁ ⊆ T₂) (hA : IsClopenDefined T₁ B Y A) : IsClopenDefined T₂ B Y A := by
  induction hA with
  | empty => exact .empty
  | univ => exact .univ
  | gen g hg i => exact .gen g (hT hg) i
  | union _ _ ih₁ ih₂ => exact .union ih₁ ih₂
  | inter _ _ ih₁ ih₂ => exact .inter ih₁ ih₂
  | sdiff_self _ ih => exact .sdiff_self ih

theorem sdiff {Γ X : Type*} [Group Γ] [MulAction Γ X]
    {T : Finset Γ} {ι : Type*} [Fintype ι] {B : ι → Set X} {Y A₁ A₂ : Set X}
    (h₁ : IsClopenDefined T B Y A₁) (h₂ : IsClopenDefined T B Y A₂) :
    IsClopenDefined T B Y (A₁ \ A₂) := by
  have heq : A₁ \ A₂ = A₁ ∩ (Y \ A₂) := by
    ext x
    exact ⟨fun ⟨hx₁, hx₂⟩ ↦ ⟨hx₁, h₁.subset hx₁, hx₂⟩, fun ⟨hx₁, _, hx₂⟩ ↦ ⟨hx₁, hx₂⟩⟩
  rw [heq]
  exact .inter h₁ (.sdiff_self h₂)

theorem biUnion {Γ X : Type*} [Group Γ] [MulAction Γ X]
    {T : Finset Γ} {ι κ : Type*} [Fintype ι] {B : ι → Set X} {Y : Set X}
    (s : Finset κ) {f : κ → Set X} (hf : ∀ k ∈ s, IsClopenDefined T B Y (f k)) :
    IsClopenDefined T B Y (⋃ k ∈ s, f k) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, Set.iUnion_false, Set.iUnion_empty]
    exact .empty
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert]
    exact .union (hf a (Finset.mem_insert_self a s))
      (ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk))

theorem smul_inter {Γ X : Type*} [Group Γ] [MulAction Γ X] [DecidableEq Γ]
    {T : Finset Γ} {ι : Type*} [Fintype ι] {B : ι → Set X} {Y A : Set X}
    (hBsub : ∀ i, B i ⊆ Y) (hBcover : Y ⊆ ⋃ i : ι, B i)
    {F : Finset Γ} (h1 : (1 : Γ) ∈ T) (g : Γ) (hg : g ∈ F)
    (hA : IsClopenDefined T B Y A) :
    IsClopenDefined (F * T) B Y ((g • A) ∩ Y) := by
  have hgFT : g ∈ F * T := by simpa using Finset.mul_mem_mul hg h1
  have huniv_eq : (g • Y) ∩ Y = ⋃ i ∈ (Finset.univ : Finset ι), ((g • B i) ∩ Y) := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_smul_set, Set.mem_iUnion, Finset.mem_univ,
      exists_prop, true_and]
    exact ⟨fun ⟨⟨y, hy, hgy⟩, hxY⟩ ↦
        let ⟨i, hi⟩ := Set.mem_iUnion.mp (hBcover hy); ⟨i, ⟨y, hi, hgy⟩, hxY⟩,
      fun ⟨i, ⟨y, hy, hgy⟩, hxY⟩ ↦ ⟨⟨y, hBsub i hy, hgy⟩, hxY⟩⟩
  have huniv_def : IsClopenDefined (F * T) B Y ((g • Y) ∩ Y) := by
    rw [huniv_eq]
    exact .biUnion Finset.univ fun i _ ↦ .gen g hgFT i
  induction hA with
  | empty => simpa using IsClopenDefined.empty
  | univ => exact huniv_def
  | gen h hh i =>
    have hgh : g * h ∈ F * T := Finset.mul_mem_mul hg hh
    have hmul : g • ((h • B i) ∩ Y) ∩ Y = ((g * h) • B i ∩ Y) ∩ ((g • Y) ∩ Y) := by
      rw [Set.smul_set_inter, mul_smul]
      ext x
      simp only [Set.mem_inter_iff]
      tauto
    rw [hmul]
    exact .inter (.gen (g * h) hgh i) huniv_def
  | union _ _ ih₁ ih₂ =>
    rw [Set.smul_set_union, Set.union_inter_distrib_right]
    exact .union ih₁ ih₂
  | inter _ _ ih₁ ih₂ =>
    rw [Set.smul_set_inter, Set.inter_inter_distrib_right]
    exact .inter ih₁ ih₂
  | @sdiff_self A _ ih =>
    have hsdiff : g • (Y \ A) ∩ Y = ((g • Y) ∩ Y) \ ((g • A) ∩ Y) := by
      rw [Set.smul_set_sdiff]
      ext x
      simp only [Set.mem_inter_iff, Set.mem_sdiff]
      tauto
    rw [hsdiff]
    exact .sdiff huniv_def ih

theorem comp_map {Γ X : Type*} [Group Γ] [MulAction Γ X] [DecidableEq Γ]
    {T₁ T₂ : Finset Γ} {Y : Set X} {N M : ℕ} {φ : Y → Fin N} {ψ : Y → Fin M}
    (h1T₁ : (1 : Γ) ∈ T₁) (hψ : IsMapDefinedWrtMap T₁ Y φ ψ)
    {A : Set X} (hA : IsSetDefinedWrtMap T₂ Y ψ A) :
    IsSetDefinedWrtMap (T₂ * T₁) Y φ A := by
  have hBsub : ∀ i : Fin N, Subtype.val '' (φ ⁻¹' {i}) ⊆ Y := fun i ↦ Subtype.coe_image_subset Y _
  have hBcover : Y ⊆ ⋃ i : Fin N, Subtype.val '' (φ ⁻¹' {i}) := fun x hx ↦
    Set.mem_iUnion.mpr ⟨φ ⟨x, hx⟩, ⟨⟨x, hx⟩, rfl, rfl⟩⟩
  rw [isSetDefinedWrtMap_def] at hA ⊢
  induction hA with
  | empty => exact .empty
  | univ => exact .univ
  | gen g hg j =>
    have hsmul := smul_inter hBsub hBcover h1T₁ g hg (hψ j)
    simpa only [mul_assoc] using hsmul
  | union _ _ ih₁ ih₂ => exact .union ih₁ ih₂
  | inter _ _ ih₁ ih₂ => exact .inter ih₁ ih₂
  | sdiff_self _ ih => exact .sdiff_self ih

end IsClopenDefined

/-- Any finite map `ψ : Y → Fin M` whose fibers have clopen images in `X` is continuous on `Y`. -/
theorem continuous_of_isClopen_fibers {X : Type*} [TopologicalSpace X] {Y : Set X}
    {M : ℕ} {ψ : Y → Fin M}
    (hfib : ∀ j : Fin M, IsClopen (Subtype.val '' (ψ ⁻¹' {j}))) :
    Continuous ψ := by
  rw [continuous_discrete_rng]
  intro j
  have hpre : ψ ⁻¹' {j} = Subtype.val ⁻¹' (Subtype.val '' (ψ ⁻¹' {j})) :=
    (Subtype.val_injective.preimage_image _).symm
  rw [hpre]
  exact (hfib j).isOpen.preimage continuous_subtype_val

/-- If `Y` is clopen and `φ : Y → Fin N` is continuous, every fiber image
`Subtype.val '' (φ ⁻¹' {i})` is clopen in `X`. -/
theorem isClopen_fiber_image {X : Type*} [TopologicalSpace X] {Y : Set X} (hY : IsClopen Y)
    {N : ℕ} {φ : Y → Fin N} (hφ : Continuous φ) (i : Fin N) :
    IsClopen (Subtype.val '' (φ ⁻¹' {i})) := by
  have hclopen_sub : IsClopen (φ ⁻¹' {i}) := (isClopen_discrete {i}).preimage hφ
  exact ⟨hY.isClosed.isClosedEmbedding_subtypeVal.isClosed_iff_image_isClosed.mp
      hclopen_sub.isClosed,
    hY.isOpen.isOpenEmbedding_subtypeVal.isOpenMap _ hclopen_sub.isOpen⟩

private lemma symmUnitFinset_eq_self {Γ : Type*} [Group Γ] [DecidableEq Γ]
    {F : Finset Γ} (h1 : (1 : Γ) ∈ F) (hFsym : ∀ g ∈ F, g⁻¹ ∈ F) :
    Group.symmUnitFinset F = F := by
  ext g
  rw [Group.mem_symmUnitFinset_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ Or.inl h⟩
  rcases h with hg | hginv | rfl
  · exact hg
  · simpa using hFsym g⁻¹ hginv
  · exact h1

private lemma mul_wordBall_eq_succ {Γ : Type*} [Group Γ] [DecidableEq Γ]
    {F : Finset Γ} (h1 : (1 : Γ) ∈ F) (hFsym : ∀ g ∈ F, g⁻¹ ∈ F) (r : ℕ) :
    F * Group.wordBall F r = Group.wordBall F (r + 1) := by
  calc F * Group.wordBall F r
      = Group.wordBall F 1 * Group.wordBall F r := by
        rw [Group.wordBall_one, symmUnitFinset_eq_self h1 hFsym]
    _ = Group.wordBall F (1 + r) := (Group.wordBall_add F 1 r).symm
    _ = Group.wordBall F (r + 1) := by rw [Nat.add_comm]

private lemma wordBall_mul_self {Γ : Type*} [Group Γ] [DecidableEq Γ]
    {F : Finset Γ} (h1 : (1 : Γ) ∈ F) (hFsym : ∀ g ∈ F, g⁻¹ ∈ F) (r : ℕ) :
    Group.wordBall F r * F = Group.wordBall F (r + 1) := by
  calc Group.wordBall F r * F
      = Group.wordBall F r * Group.wordBall F 1 := by
        rw [Group.wordBall_one, symmUnitFinset_eq_self h1 hFsym]
    _ = Group.wordBall F (r + 1) := (Group.wordBall_add F r 1).symm

private lemma schreierGraph_neighborSet_finite {Γ X : Type*} [Group Γ] [MulAction Γ X]
    {F : Finset Γ} (hFsym : ∀ g ∈ F, g⁻¹ ∈ F) (Y : Set X) (x : Y) :
    (((_root_.MulAction.schreierGraph Γ (F : Set Γ) X).induce Y).neighborSet x).Finite := by
  have hsub : ((_root_.MulAction.schreierGraph Γ (F : Set Γ) X).induce Y).neighborSet x ⊆
      Subtype.val ⁻¹' ((fun g : Γ ↦ g • x.1) '' (F : Set Γ)) := by
    intro y hy
    rw [SimpleGraph.mem_neighborSet, induce_schreierGraph_adj hFsym] at hy
    obtain ⟨_, g, hg, _, hgx⟩ := hy
    exact ⟨g, hg, hgx⟩
  exact ((F.finite_toSet.image _).preimage Subtype.val_injective.injOn).subset hsub

private lemma schreierGraph_degree_le {Γ X : Type*} [Group Γ] [MulAction Γ X]
    {F : Finset Γ} (hFsym : ∀ g ∈ F, g⁻¹ ∈ F) (Y : Set X)
    [∀ x : Y,
      Fintype (((_root_.MulAction.schreierGraph Γ (F : Set Γ) X).induce Y).neighborSet x)]
    (x : Y) :
    ((_root_.MulAction.schreierGraph Γ (F : Set Γ) X).induce Y).degree x ≤ F.card := by
  classical
  have hsub : ((_root_.MulAction.schreierGraph Γ (F : Set Γ) X).induce Y).neighborFinset x ⊆
      F.attach.image (fun g ↦ if h : g.1 • x.1 ∈ Y then ⟨g.1 • x.1, h⟩ else x) := by
    intro y hy
    rw [SimpleGraph.mem_neighborFinset, induce_schreierGraph_adj hFsym] at hy
    obtain ⟨_, g, hg, _, hgx⟩ := hy
    rw [Finset.mem_image]
    refine ⟨⟨g, hg⟩, Finset.mem_attach F ⟨g, hg⟩, ?_⟩
    have hmem : g • x.1 ∈ Y := hgx ▸ y.2
    rw [dite_eq_left hmem]
    exact Subtype.ext hgx
  calc ((_root_.MulAction.schreierGraph Γ (F : Set Γ) X).induce Y).degree x
      = (((_root_.MulAction.schreierGraph Γ (F : Set Γ) X).induce Y).neighborFinset x).card := rfl
    _ ≤ (F.attach.image _).card := Finset.card_le_card hsub
    _ ≤ F.attach.card := Finset.card_image_le
    _ = F.card := Finset.card_attach

/-- Every fiber of a single deterministic LOCAL step on the induced Schreier graph
`(_root_.MulAction.schreierGraph Γ (F : Set Γ) X).induce Y` applied to an `F`-proper coloring
`φ : Y → Fin N` is `F`-defined with respect to `φ`. -/
theorem applyLocalStep_schreier_isMapDefined {Γ X : Type*} [Group Γ] [MulAction Γ X]
    {F : Finset Γ} (h1 : (1 : Γ) ∈ F) (hFsym : ∀ g ∈ F, g⁻¹ ∈ F) {Y : Set X}
    [∀ x : Y,
      Fintype (((_root_.MulAction.schreierGraph Γ (F : Set Γ) X).induce Y).neighborSet x)]
    {N M : ℕ} (step : Fin N → Finset (Fin N) → Fin M) {φ : Y → Fin N}
    (hφ : ∀ x y : Y, SchreierRel F Y x y → φ x ≠ φ y) :
    IsMapDefinedWrtMap F Y φ
      (SimpleGraph.applyLocalStep
        ((_root_.MulAction.schreierGraph Γ (F : Set Γ) X).induce Y) step φ) := by
  classical
  let G := (_root_.MulAction.schreierGraph Γ (F : Set Γ) X).induce Y
  let B : Fin N → Set X := fun i ↦ Subtype.val '' (φ ⁻¹' {i})
  let ψ := SimpleGraph.applyLocalStep G step φ
  have hBdef : ∀ i : Fin N, IsClopenDefined F B Y (B i) := fun i ↦ by
    have heq : B i = ((1 : Γ) • B i) ∩ Y := by
      rw [one_smul, Set.inter_eq_left.mpr (Subtype.coe_image_subset Y _)]
    rw [heq]
    exact .gen 1 h1 i
  have hnbhd : ∀ (x : Y) (c : Fin N),
      c ∈ (G.neighborFinset x).image φ ↔ ∃ g ∈ F.erase 1, x.1 ∈ g⁻¹ • B c := by
    intro x c
    simp only [Finset.mem_image, G.mem_neighborFinset, Finset.mem_erase, Set.mem_smul_set]
    constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨_, g, hg, hg1, hgx⟩ := (induce_schreierGraph_adj hFsym).mp hy
      exact ⟨g, ⟨hg1, hg⟩, y.1, ⟨y, rfl, rfl⟩, by rw [← hgx, inv_smul_smul]⟩
    · rintro ⟨g, ⟨hg1, hg⟩, z, ⟨y, rfl, rfl⟩, hgz⟩
      have hgx : g • x.1 = y.1 := by rw [← hgz, smul_inv_smul]
      have hne : x ≠ y := fun heq ↦ hφ x y ⟨g, hg, hg1, hgx⟩ (congrArg φ heq)
      exact ⟨y, (induce_schreierGraph_adj hFsym).mpr ⟨hne, g, hg, hg1, hgx⟩, rfl⟩
  let cell (c₀ : Fin N) (K : Finset (Fin N)) : Set X :=
    B c₀ ∩
      (Y ∩ ⋂ c ∈ K, ⋃ g ∈ F.erase 1, (g⁻¹ • B c) ∩ Y) ∩
      (Y \ ⋃ c ∈ Finset.univ \ K, ⋃ g ∈ F.erase 1, (g⁻¹ • B c) ∩ Y)
  have hcell_def : ∀ c₀ K, IsClopenDefined F B Y (cell c₀ K) := fun c₀ K ↦ by
    refine .inter (.inter (hBdef c₀) ?_) (.sdiff_self ?_)
    · induction K using Finset.induction_on with
      | empty =>
        simp only [Finset.notMem_empty, Set.iInter_false, Set.iInter_univ, Set.inter_univ]
        exact .univ
      | insert c K hc ih =>
        rw [Finset.set_biInter_insert, Set.inter_left_comm]
        refine .inter (.biUnion (F.erase 1) fun g hg ↦ ?_) ih
        exact .gen g⁻¹ (hFsym g (Finset.mem_of_mem_erase hg)) c
    · refine .biUnion (Finset.univ \ K) fun c _ ↦ .biUnion (F.erase 1) fun g hg ↦ ?_
      exact .gen g⁻¹ (hFsym g (Finset.mem_of_mem_erase hg)) c
  have hcell_mem : ∀ x : Y, x.1 ∈ cell (φ x) ((G.neighborFinset x).image φ) := by
    intro x
    refine ⟨⟨⟨x, rfl, rfl⟩, x.2, ?_⟩, x.2, ?_⟩
    · simp only [Set.mem_iInter, Set.mem_iUnion, Set.mem_inter_iff]
      intro c hc
      obtain ⟨g, hg, hxg⟩ := (hnbhd x c).mp hc
      exact ⟨g, hg, hxg, x.2⟩
    · simp only [Set.mem_iUnion, Finset.mem_sdiff, Finset.mem_univ, true_and, Set.mem_inter_iff,
        not_exists, not_and]
      intro c hcnot g hg hxg _
      exact hcnot ((hnbhd x c).mpr ⟨g, hg, hxg⟩)
  intro j
  rw [isSetDefinedWrtMap_def]
  let pairs : Finset (Fin N × Finset (Fin N)) :=
    (Finset.univ : Finset (Fin N × Finset (Fin N))).filter fun p ↦ step p.1 p.2 = j
  have hfib_eq : Subtype.val '' (ψ ⁻¹' {j}) = ⋃ p ∈ pairs, cell p.1 p.2 := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hpx : (φ x, (G.neighborFinset x).image φ) ∈ pairs :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩
      exact Set.mem_iUnion.mpr ⟨_, Set.mem_iUnion.mpr ⟨hpx, hcell_mem x⟩⟩
    · intro hz
      obtain ⟨p, hp, hzp⟩ := Set.mem_iUnion₂.mp hz
      have hstep_eq : step p.1 p.2 = j := (Finset.mem_filter.mp hp).2
      obtain ⟨⟨⟨x, hpx, rfl⟩, _, hmemK⟩, _, hnotK⟩ := hzp
      have hKeq : (G.neighborFinset x).image φ = p.2 := by
        ext c
        constructor
        · intro hc
          by_contra hcnot
          obtain ⟨g, hg, hxg⟩ := (hnbhd x c).mp hc
          simp only [Set.mem_iUnion, Finset.mem_sdiff, Finset.mem_univ, true_and,
            Set.mem_inter_iff, not_exists, not_and] at hnotK
          exact hnotK c hcnot g hg hxg x.2
        · intro hc
          simp only [Set.mem_iInter, Set.mem_iUnion, Set.mem_inter_iff] at hmemK
          obtain ⟨g, hg, hxg, _⟩ := hmemK c hc
          exact (hnbhd x c).mpr ⟨g, hg, hxg⟩
      refine ⟨x, ?_, rfl⟩
      change step (φ x) ((G.neighborFinset x).image φ) = j
      have hpx' : φ x = p.1 := hpx
      rw [hpx', hKeq, hstep_eq]
  rw [hfib_eq]
  exact .biUnion pairs fun p _ ↦ hcell_def p.1 p.2

private lemma alg_schreier_eval_cont_and_def {Γ : Type*} {X : Type u} [Group Γ]
    [TopologicalSpace X] [MulAction Γ X] [ContinuousConstSMul Γ X] [DecidableEq Γ]
    {F : Finset Γ} (h1 : (1 : Γ) ∈ F) (hFsym : ∀ g ∈ F, g⁻¹ ∈ F)
    {Y : Set X} (hY : IsClopen Y)
    [∀ x : Y,
      Fintype (((_root_.MulAction.schreierGraph Γ (F : Set Γ) X).induce Y).neighborSet x)] :
    ∀ {r N M : ℕ} (alg : SimpleGraph.LocalColoringAlg r N M),
      alg.StepSound.{u} F.card →
      ∀ φ : Y → Fin N, IsProperContColoring F Y φ →
      IsProperContColoring F Y
        (alg.eval ((_root_.MulAction.schreierGraph Γ (F : Set Γ) X).induce Y) φ) ∧
      IsMapDefinedWrtMap (Group.wordBall F r) Y φ
        (alg.eval ((_root_.MulAction.schreierGraph Γ (F : Set Γ) X).induce Y) φ) := by
  intro r N M alg halg φ hφ
  induction alg with
  | nil N =>
    refine ⟨hφ, fun j ↦ ?_⟩
    rw [isSetDefinedWrtMap_def]
    have heq : Subtype.val '' (SimpleGraph.LocalColoringAlg.eval
        ((_root_.MulAction.schreierGraph Γ (F : Set Γ) X).induce Y) (.nil N) φ ⁻¹' {j}) =
        ((1 : Γ) • (Subtype.val '' (φ ⁻¹' {j}))) ∩ Y := by
      rw [one_smul, Set.inter_eq_left.mpr (Subtype.coe_image_subset Y _),
        SimpleGraph.LocalColoringAlg.eval_nil]
    rw [heq]
    exact .gen 1 (Group.one_mem_wordBall F 0) j
  | @cons r N₁ N₂ N₃ step rest ih =>
    let G := (_root_.MulAction.schreierGraph Γ (F : Set Γ) X).induce Y
    let φ₁ := SimpleGraph.applyLocalStep G step φ
    have hdeg : ∀ x : Y, G.degree x ≤ F.card := fun x ↦ schreierGraph_degree_le hFsym Y x
    let C : G.Coloring (Fin N₁) :=
      .mk φ fun {u v} huv ↦ hφ.2 u v ((induce_schreierGraph_adj hFsym).mp huv).2
    have hφ₁_prop : ∀ x y : Y, SchreierRel F Y x y → φ₁ x ≠ φ₁ y := by
      intro x y hxy
      by_cases heq : x = y
      · subst heq
        exact absurd rfl (hφ.2 x x hxy)
      · exact halg.1 G hdeg C ((induce_schreierGraph_adj hFsym).mpr ⟨heq, hxy⟩)
    have hφ₁_def : IsMapDefinedWrtMap F Y φ φ₁ :=
      applyLocalStep_schreier_isMapDefined h1 hFsym step hφ.2
    have hφ₁_cont : Continuous φ₁ := by
      refine continuous_of_isClopen_fibers fun j ↦ ?_
      exact (hφ₁_def j).isClopen hY fun i ↦ isClopen_fiber_image hY hφ.1 i
    obtain ⟨hres_prop, hres_def⟩ := ih halg.2 φ₁ ⟨hφ₁_cont, hφ₁_prop⟩
    refine ⟨hres_prop, fun j ↦ ?_⟩
    have hcomp := IsClopenDefined.comp_map h1 hφ₁_def (hres_def j)
    rw [wordBall_mul_self h1 hFsym] at hcomp
    exact hcomp

/-- Efficient color reduction (clopen-subset form): given a continuous `F`-proper coloring
`φ : Y → Fin N` on a clopen subset `Y ⊆ X` for a symmetric finite set `1 ∈ F ⊆ Γ`, there exists a
continuous `F`-proper coloring `ψ : Y → Fin (C_col * F.card ^ 2)` which is
`B_F(Nat.iteratedLog N + C_r)`-defined with respect to `φ`. -/
theorem exists_isProperContColoring_of_isClopen {Γ : Type*} {X : Type u} [Group Γ]
    [TopologicalSpace X] [MulAction Γ X] [ContinuousConstSMul Γ X] [DecidableEq Γ] :
    ∃ C_r C_col : ℕ, 0 < C_col ∧
      ∀ {F : Finset Γ}, (1 : Γ) ∈ F → (∀ g ∈ F, g⁻¹ ∈ F) →
        ∀ {Y : Set X}, IsClopen Y →
          ∀ {N : ℕ} (φ : Y → Fin N), IsProperContColoring F Y φ →
            ∃ ψ : Y → Fin (C_col * F.card ^ 2),
              IsProperContColoring F Y ψ ∧
              IsMapDefinedWrtMap (Group.wordBall F (Nat.iteratedLog N + C_r)) Y φ ψ := by
  classical
  obtain ⟨C_r, C_col, hC_col, hAlg⟩ := SimpleGraph.exists_localColoringAlg_quad_stepSound.{u}
  refine ⟨C_r, C_col, hC_col, fun {F} h1 hFsym {Y} hY {N} φ hφ ↦ ?_⟩
  rcases eq_or_ne N 0 with rfl | hNpos
  · let ψ0 : Y → Fin (C_col * F.card ^ 2) := fun x ↦ Fin.elim0 (φ x)
    refine ⟨ψ0, ⟨continuous_iff_continuousAt.mpr fun x ↦ Fin.elim0 (φ x),
        fun x _ _ ↦ Fin.elim0 (φ x)⟩, fun j ↦ ?_⟩
    have hemp : Subtype.val '' (ψ0 ⁻¹' {j}) = ∅ := by
      ext z
      simp only [Set.mem_image, Set.mem_preimage, Set.mem_singleton_iff,
        Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      intro x _
      exact Fin.elim0 (φ x)
    rw [isSetDefinedWrtMap_def, hemp]
    exact .empty
  · have hFpos : 1 ≤ F.card := Finset.card_pos.mpr ⟨1, h1⟩
    obtain ⟨r, alg, hr, halg⟩ := hAlg hFpos (Nat.pos_of_ne_zero hNpos)
    let G := (_root_.MulAction.schreierGraph Γ (F : Set Γ) X).induce Y
    have : ∀ x : Y, Fintype (G.neighborSet x) := fun x ↦
      (schreierGraph_neighborSet_finite hFsym Y x).fintype
    obtain ⟨hproper, hdef⟩ := alg_schreier_eval_cont_and_def h1 hFsym hY alg halg φ hφ
    refine ⟨alg.eval G φ, hproper, fun j ↦ ?_⟩
    exact (hdef j).mono (Group.wordBall_mono hr)

/-- Efficient color reduction on Polish spaces: for any continuous action of a group `Γ` on a
Polish space `X` and any subset `Y ⊆ X` satisfying `(IsCompact Y ∧ IsOpen Y) ∨ Y = Set.univ`, any
continuous `F`-proper coloring `φ : Y → Fin N` reduces to a continuous `F`-proper coloring
`ψ : Y → Fin (C_col * F.card ^ 2)` which is `B_F(Nat.iteratedLog N + C_r)`-defined with respect to
`φ`. -/
theorem exists_isProperContColoring {Γ : Type*} {X : Type u} [Group Γ]
    [TopologicalSpace X] [PolishSpace X] [MulAction Γ X]
    [ContinuousConstSMul Γ X] [DecidableEq Γ] :
    ∃ C_r C_col : ℕ, 0 < C_col ∧
      ∀ {F : Finset Γ}, (1 : Γ) ∈ F → (∀ g ∈ F, g⁻¹ ∈ F) →
        ∀ {Y : Set X}, ((IsCompact Y ∧ IsOpen Y) ∨ Y = Set.univ) →
          ∀ {N : ℕ} (φ : Y → Fin N), IsProperContColoring F Y φ →
            ∃ ψ : Y → Fin (C_col * F.card ^ 2),
              IsProperContColoring F Y ψ ∧
              IsMapDefinedWrtMap (Group.wordBall F (Nat.iteratedLog N + C_r)) Y φ ψ := by
  obtain ⟨C_r, C_col, hC_col, h⟩ := exists_isProperContColoring_of_isClopen (Γ := Γ) (X := X)
  refine ⟨C_r, C_col, hC_col, fun {F} h1 hFsym {Y} hY {N} φ hφ ↦ ?_⟩
  have hYclopen : IsClopen Y := by
    rcases hY with ⟨hcomp, hopen⟩ | rfl
    · exact ⟨hcomp.isClosed, hopen⟩
    · exact isClopen_univ
  exact h h1 hFsym hYclopen φ hφ

/-- Greedy maximal independent set construction (`IsClopen Y` version): given a continuous
`F`-proper coloring `φ : Y → Fin N` on a clopen subset `Y ⊆ X` for a symmetric finite set
`1 ∈ F ⊆ Γ`, there exists a clopen subset `Z ⊆ Y` that is `F`-independent, satisfies
`Y ⊆ ⋃ g ∈ F, g • Z`, and is `B_F(Nat.iteratedLog N + C_r + C_F * F.card ^ 2)`-defined with
respect to `φ`. -/
theorem exists_clopen_marker_of_isClopen {Γ : Type*} {X : Type u} [Group Γ]
    [TopologicalSpace X] [MulAction Γ X] [ContinuousConstSMul Γ X] [DecidableEq Γ] :
    ∃ C_r C_F : ℕ,
      ∀ {F : Finset Γ}, (1 : Γ) ∈ F → (∀ g ∈ F, g⁻¹ ∈ F) →
        ∀ {Y : Set X}, IsClopen Y →
          ∀ {N : ℕ} (φ : Y → Fin N), IsProperContColoring F Y φ →
            ∃ Z : Set X, Z ⊆ Y ∧ IsClopen Z ∧ IsGroupIndep F Z ∧
              (Y ⊆ ⋃ g ∈ F, g • Z) ∧
              IsSetDefinedWrtMap
                (Group.wordBall F (Nat.iteratedLog N + C_r + C_F * F.card ^ 2)) Y φ Z := by
  classical
  obtain ⟨C_r, C_col, _, hRed⟩ := exists_isProperContColoring_of_isClopen (Γ := Γ) (X := X)
  refine ⟨C_r, C_col, fun {F} h1 hFsym {Y} hY {N} φ hφ ↦ ?_⟩
  obtain ⟨ψ, hψ_prop, hψ_def⟩ := hRed h1 hFsym hY φ hφ
  let M := C_col * F.card ^ 2
  let P : ℕ → Set X := fun k ↦ if hk : k < M then Subtype.val '' (ψ ⁻¹' {⟨k, hk⟩}) else ∅
  have hP_indep : ∀ k : ℕ, IsGroupIndep F (P k) := fun k ↦ by
    by_cases hk : k < M
    · simpa [P, hk] using (isProperContColoring_iff_indep.mp hψ_prop).2 ⟨k, hk⟩
    · simp only [P, hk, ↓reduceDIte]
      intro g _ _
      rw [Set.smul_set_empty]
      exact disjoint_bot_left
  have hP_sub : ∀ k : ℕ, P k ⊆ Y := fun k ↦ by
    by_cases hk : k < M
    · simp [P, hk, Subtype.coe_image_subset Y _]
    · simp [P, hk]
  have hP_def : ∀ k : ℕ,
      IsSetDefinedWrtMap (Group.wordBall F (Nat.iteratedLog N + C_r)) Y φ (P k) :=
    fun k ↦ by
      by_cases hk : k < M
      · simp [P, hk, hψ_def ⟨k, hk⟩]
      · simp only [P, hk, ↓reduceDIte, isSetDefinedWrtMap_def]
        exact .empty
  let Zseq : ℕ → Set X := Nat.rec ∅ (fun k acc ↦ acc ∪ (P k \ ⋃ g ∈ F, (g • acc) ∩ Y))
  have hZ_sub : ∀ k : ℕ, Zseq k ⊆ Y := fun k ↦ by
    induction k with
    | zero => exact Set.empty_subset Y
    | succ k ih => exact Set.union_subset ih (Set.sdiff_subset.trans (hP_sub k))
  have hZ_mono : ∀ k : ℕ, Zseq k ⊆ Zseq (k + 1) := fun k ↦ Set.subset_union_left
  have hZ_indep : ∀ k : ℕ, IsGroupIndep F (Zseq k) := fun k ↦ by
    induction k with
    | zero =>
      intro g _ _
      change Disjoint (g • (∅ : Set X)) (∅ : Set X)
      rw [Set.smul_set_empty]
      exact disjoint_bot_left
    | succ k ih =>
      rw [isGroupIndep_iff_smul_notMem]
      intro g hg hne x hx hgx
      have hx' : x ∈ Zseq k ∨ (x ∈ P k ∧ x ∉ ⋃ h ∈ F, (h • Zseq k) ∩ Y) := hx
      have hgx' : g • x ∈ Zseq k ∨ (g • x ∈ P k ∧ g • x ∉ ⋃ h ∈ F, (h • Zseq k) ∩ Y) := hgx
      rcases hx' with hxZ | ⟨hxP, hxnot⟩
      · rcases hgx' with hgxZ | ⟨_, hgxnot⟩
        · exact isGroupIndep_iff_smul_notMem.mp ih g hg hne x hxZ hgxZ
        · exact hgxnot (Set.mem_iUnion₂.mpr ⟨g, hg, ⟨x, hxZ, rfl⟩, hZ_sub (k + 1) hgx⟩)
      · rcases hgx' with hgxZ | ⟨hgxP, _⟩
        · exact hxnot (Set.mem_iUnion₂.mpr
            ⟨g⁻¹, hFsym g hg, ⟨g • x, hgxZ, inv_smul_smul g x⟩, hZ_sub (k + 1) hx⟩)
        · exact isGroupIndep_iff_smul_notMem.mp (hP_indep k) g hg hne x hxP hgxP
  have hZ_cov : ∀ k ≤ M, ∀ x ∈ Y, (∃ i < k, x ∈ P i) → x ∈ ⋃ g ∈ F, g • Zseq k := by
    intro k hk x hxY ⟨i, hi, hxP⟩
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases hik : i < k
      · obtain ⟨g, hg, hgx⟩ := Set.mem_iUnion₂.mp (ih (by omega) hik)
        exact Set.mem_iUnion₂.mpr ⟨g, hg, Set.smul_set_mono (hZ_mono k) hgx⟩
      · have hik_eq : i = k := by omega
        have hxPk : x ∈ P k := hik_eq ▸ hxP
        by_cases hx_in : x ∈ ⋃ g ∈ F, (g • Zseq k) ∩ Y
        · obtain ⟨g, hg, hgx, _⟩ := Set.mem_iUnion₂.mp hx_in
          exact Set.mem_iUnion₂.mpr ⟨g, hg, Set.smul_set_mono (hZ_mono k) hgx⟩
        · have hxZ : x ∈ Zseq (k + 1) := Or.inr ⟨hxPk, hx_in⟩
          exact Set.mem_iUnion₂.mpr ⟨1, h1, ⟨x, hxZ, one_smul Γ x⟩⟩
  have hZ_def : ∀ k : ℕ,
      IsSetDefinedWrtMap (Group.wordBall F (Nat.iteratedLog N + C_r + k)) Y φ (Zseq k) := by
    intro k
    induction k with
    | zero =>
      rw [isSetDefinedWrtMap_def]
      exact .empty
    | succ k ih =>
      have hBsub : ∀ i : Fin N, Subtype.val '' (φ ⁻¹' {i}) ⊆ Y := fun i ↦
        Subtype.coe_image_subset Y _
      have hBcover : Y ⊆ ⋃ i : Fin N, Subtype.val '' (φ ⁻¹' {i}) := fun x hx ↦
        Set.mem_iUnion.mpr ⟨φ ⟨x, hx⟩, ⟨⟨x, hx⟩, rfl, rfl⟩⟩
      have h1Ball : (1 : Γ) ∈ Group.wordBall F (Nat.iteratedLog N + C_r + k) :=
        Group.one_mem_wordBall F _
      have hP_mono : IsSetDefinedWrtMap
          (Group.wordBall F (Nat.iteratedLog N + C_r + (k + 1))) Y φ (P k) :=
        (hP_def k).mono (Group.wordBall_mono (by omega))
      have hunion_def : IsSetDefinedWrtMap
          (Group.wordBall F (Nat.iteratedLog N + C_r + (k + 1))) Y φ
          (⋃ g ∈ F, (g • Zseq k) ∩ Y) := by
        rw [isSetDefinedWrtMap_def]
        refine IsClopenDefined.biUnion F fun g hg ↦ ?_
        have hsm := IsClopenDefined.smul_inter hBsub hBcover h1Ball g hg ih
        rw [mul_wordBall_eq_succ h1 hFsym] at hsm
        simpa only [Nat.add_assoc] using hsm
      have hZ_mono_def : IsSetDefinedWrtMap
          (Group.wordBall F (Nat.iteratedLog N + C_r + (k + 1))) Y φ (Zseq k) :=
        ih.mono (Group.wordBall_mono (by omega))
      exact .union hZ_mono_def (.sdiff hP_mono hunion_def)
  refine ⟨Zseq M, hZ_sub M, ?_, hZ_indep M, ?_, hZ_def M⟩
  · exact (hZ_def M).isClopen hY fun i ↦ isClopen_fiber_image hY hφ.1 i
  · intro x hxY
    refine hZ_cov M le_rfl x hxY ⟨(ψ ⟨x, hxY⟩).1, (ψ ⟨x, hxY⟩).2, ?_⟩
    dsimp only [P]
    rw [dite_eq_left (ψ ⟨x, hxY⟩).2]
    exact ⟨⟨x, hxY⟩, rfl, rfl⟩

/-- Efficient clopen marker theorem for continuous group actions on Polish spaces: given a finite
symmetric set `1 ∈ F ⊆ Γ`, a subset `Y ⊆ X` satisfying `(IsCompact Y ∧ IsOpen Y) ∨ Y = Set.univ`,
and a continuous `F`-proper coloring `φ : Y → Fin N`, there exists a clopen marker subset `Z ⊆ Y`
that is `F`-independent, has `F`-translates covering `Y`, and is
`B_F(Nat.iteratedLog N + C_r + C_F * F.card ^ 2)`-defined with respect to `φ`. -/
theorem exists_clopen_marker {Γ : Type*} {X : Type u} [Group Γ] [TopologicalSpace X]
    [PolishSpace X] [MulAction Γ X] [ContinuousConstSMul Γ X] [DecidableEq Γ] :
    ∃ C_r C_F : ℕ,
      ∀ {F : Finset Γ}, (1 : Γ) ∈ F → (∀ g ∈ F, g⁻¹ ∈ F) →
        ∀ {Y : Set X}, ((IsCompact Y ∧ IsOpen Y) ∨ Y = Set.univ) →
          ∀ {N : ℕ} (φ : Y → Fin N), IsProperContColoring F Y φ →
            ∃ Z : Set X, Z ⊆ Y ∧ IsClopen Z ∧ IsGroupIndep F Z ∧
              (Y ⊆ ⋃ g ∈ F, g • Z) ∧
              IsSetDefinedWrtMap
                (Group.wordBall F (Nat.iteratedLog N + C_r + C_F * F.card ^ 2)) Y φ Z := by
  obtain ⟨C_r, C_F, h⟩ := exists_clopen_marker_of_isClopen (Γ := Γ) (X := X)
  refine ⟨C_r, C_F, fun {F} h1 hFsym {Y} hY {N} φ hφ ↦ ?_⟩
  have hYclopen : IsClopen Y := by
    rcases hY with ⟨hcomp, hopen⟩ | rfl
    · exact ⟨hcomp.isClosed, hopen⟩
    · exact isClopen_univ
  exact h h1 hFsym hYclopen φ hφ

end MulAction

end Papers.arxiv_2607_20135
