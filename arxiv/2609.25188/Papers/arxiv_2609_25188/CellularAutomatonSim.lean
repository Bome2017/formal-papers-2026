module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pablo Arrighi, Marin Costes, Luidnel
   Maignan, "Causal graph rewriting", arXiv:2609.25188 (v1), https://arxiv.org/abs/2609.25188v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_25188.BlockDecomposition
public import Papers.arxiv_2609_25188.ParticleSystemRules

import Mathlib.Data.Finset.Max

/-!
# Asynchronous Causal-Graph Simulation of Synchronous Cellular Automata

Formalizes Section 4.2 of Pablo Arrighi, Marin Costes, and Luidnel Maignan,
*Causal graph rewriting* (`arXiv:2609.25188v1`), under standard Lean axioms:
* Radius-`1/2` CA (`main.tex` L1833–1839, `figs/one_half_radius_CA_{1,2}.tex`): `CAState`,
  `radiusHalfCA`, `radiusHalfCA_apply`, `caSpaceTimeDiagram_radiusHalfCA_succ`,
  `radiusHalfCA_twoSidedShift`, `radiusHalfCA_apply_eq_memorylessTwoSidedCA`.
* Local rule (`\label{ex:CAsim---LR}`, `main.tex` L1840–1865, `figs/Simulation_1_{a,b}.tex`):
  `caSimStep`, `caSimLocalRule`, `preservesInternalPositions_caSimLocalRule`,
  `caSimLocalRule_apply_disk`.
* Initial graph (`main.tex` L1878, `figs/Simulation_2.tex`): `caInitSigma`, `caSimInit` & API.
* Invariant & Theorem 4.1 (`\label{thm:Simulation of synchronous cellular automata}`,
  `main.tex` L1887–1909): `caStage`, `ValidProfile`, `CAInv`, `caInv_init`, `caInv_step`,
  `caInv_sound`, `caInv_reachable`, `caSim_theorem`.
* Concrete `Bool` `xor` witness: `boolSeed`, `boolXor_disk_step`, `boolXor_trace_theorem`.
-/

public section

namespace Papers.arxiv_2609_25188

open Digraph Digraph.PortGraph Function Relation

/-! ### 1. Alphabet and Radius-`1/2` Cellular Automata -/

/-- Cell-pair alphabet `(Option SigmaCA) × (Option SigmaCA)` (`none` encodes `ε`). -/
abbrev CAState (SigmaCA : Type*) := Option SigmaCA × Option SigmaCA

/-- Global map of a radius-`1/2` CA acting via `σ_x^{t+1} = f (σ_{x-1}^t) (σ_x^t)`. -/
def radiusHalfCA {SigmaCA : Type*} (f : SigmaCA → SigmaCA → SigmaCA) :
    (ℤ → SigmaCA) → (ℤ → SigmaCA) := Dynamics.twoSidedCA 1 (fun w ↦ f (w 0) (w 1))

/-- Unapplied definitional expansion of `radiusHalfCA`. -/
theorem radiusHalfCA_def {SigmaCA : Type*} (f : SigmaCA → SigmaCA → SigmaCA) :
    radiusHalfCA f = Dynamics.twoSidedCA 1 (fun w ↦ f (w 0) (w 1)) := by rfl

/-- Pointwise evaluation of `radiusHalfCA f` at cell `x : ℤ`. -/
@[simp, grind =] theorem radiusHalfCA_apply {SigmaCA : Type*}
    (f : SigmaCA → SigmaCA → SigmaCA) (σ : ℤ → SigmaCA) (x : ℤ) :
    radiusHalfCA f σ x = f (σ (x - 1)) (σ x) := by
  change f (Dynamics.twoSidedWindow 1 σ x 0) (Dynamics.twoSidedWindow 1 σ x 1) = _
  rw [twoSidedWindow_one_zero, twoSidedWindow_one_one]

/-- One-step space-time recurrence `σ_x^{t+1} = f (σ_{x-1}^t) (σ_x^t)` of `radiusHalfCA f`. -/
theorem caSpaceTimeDiagram_radiusHalfCA_succ {SigmaCA : Type*}
    (f : SigmaCA → SigmaCA → SigmaCA) (σ₀ : ℤ → SigmaCA) (t : ℕ) (x : ℤ) :
    caSpaceTimeDiagram (radiusHalfCA f) σ₀ (t + 1) x =
      f (caSpaceTimeDiagram (radiusHalfCA f) σ₀ t (x - 1))
        (caSpaceTimeDiagram (radiusHalfCA f) σ₀ t x) := by
  rw [caSpaceTimeDiagram_succ, radiusHalfCA_apply]

/-- Commutation of `radiusHalfCA f` with `Dynamics.twoSidedShift SigmaCA`. -/
theorem radiusHalfCA_twoSidedShift {SigmaCA : Type*} [TopologicalSpace SigmaCA]
    (f : SigmaCA → SigmaCA → SigmaCA) (σ : ℤ → SigmaCA) :
    radiusHalfCA f (Dynamics.twoSidedShift SigmaCA σ) =
      Dynamics.twoSidedShift SigmaCA (radiusHalfCA f σ) :=
  Dynamics.twoSidedCA_twoSidedShift 1 (fun w ↦ f (w 0) (w 1)) σ

/-- Identification of `radiusHalfCA f` at `x` with `Dynamics.memorylessTwoSidedCA f` at `x - 1`.
-/
theorem radiusHalfCA_apply_eq_memorylessTwoSidedCA {SigmaCA : Type*}
    (f : SigmaCA → SigmaCA → SigmaCA) (σ : ℤ → SigmaCA) (x : ℤ) :
    radiusHalfCA f σ x = Dynamics.memorylessTwoSidedCA f σ (x - 1) := by
  simp only [radiusHalfCA_apply, Dynamics.memorylessTwoSidedCA_apply, sub_add_cancel]

/-! ### 2. Local Rule for CA Simulation (Example 4.2) -/

/-- Two-port disk step of Example 4.2: populated `(some a, some b)`
clears `u'` to `(none, none)` and writes `some (f a b)` to `v.2` and `w.1`. -/
def caSimStep {SigmaCA : Type*} (f : SigmaCA → SigmaCA → SigmaCA)
    (su sv sw : CAState SigmaCA) : CAState SigmaCA × CAState SigmaCA × CAState SigmaCA :=
  match su with
  | (some a, some b) => ((none, none), (sv.1, some (f a b)), (some (f a b), sw.2))
  | _ => ((none, none), sv, sw)

/-- Unapplied definitional expansion of `caSimStep`. -/
theorem caSimStep_def {SigmaCA : Type*} (f : SigmaCA → SigmaCA → SigmaCA) :
    caSimStep f = fun su sv sw ↦ match su with
      | (some a, some b) => ((none, none), (sv.1, some (f a b)), (some (f a b), sw.2))
      | _ => ((none, none), sv, sw) := by rfl

/-- Evaluation of `caSimStep f` on a populated cell pair `(some a, some b)`. -/
@[simp, grind =] theorem caSimStep_some_some {SigmaCA : Type*}
    (f : SigmaCA → SigmaCA → SigmaCA) (a b : SigmaCA) (sv sw : CAState SigmaCA) :
    caSimStep f (some a, some b) sv sw =
      ((none, none), (sv.1, some (f a b)), (some (f a b), sw.2)) := by rfl

/-- Local rule `caSimLocalRule f` on `psNbhdScheme (CAState SigmaCA)` (Example 4.2). -/
noncomputable def caSimLocalRule {SigmaCA : Type*} (f : SigmaCA → SigmaCA → SigmaCA) :
    LocalRule (psNbhdScheme (CAState SigmaCA)) := twoPortLocalRule (caSimStep f)

/-- Unapplied definitional expansion of `caSimLocalRule`. -/
theorem caSimLocalRule_def {SigmaCA : Type*} (f : SigmaCA → SigmaCA → SigmaCA) :
    caSimLocalRule f = twoPortLocalRule (caSimStep f) := by rfl

/-- `caSimLocalRule f` preserves internal spatial positions. -/
theorem preservesInternalPositions_caSimLocalRule {SigmaCA : Type*}
    (f : SigmaCA → SigmaCA → SigmaCA) : (caSimLocalRule f).PreservesInternalPositions :=
  twoPortLocalRule_preservesInternalPositions (caSimStep f)

private lemma caSimLocalRule_eq_flip {SigmaCA : Type*} (f : SigmaCA → SigmaCA → SigmaCA)
    {x : ℤ} {G : CausalGraph ℤ Port2 (CAState SigmaCA)} (hG : G ∈ psClosedFamily (CAState SigmaCA))
    {u v w : Name ℤ} (huP : u ∈ G.past) (hux : u.pos = x) (hv : v ∈ G.internal)
    (hw : w ∈ G.internal) (hel : (⟨u, .l⟩, ⟨v, .r⟩) ∈ G.edges)
    (her : (⟨u, .r⟩, ⟨w, .l⟩) ∈ G.edges) {a b : SigmaCA} {sv sw : CAState SigmaCA}
    (hsu : G.state u = some (some a, some b)) (hsv : G.state v = some sv)
    (hsw : G.state w = some sw) :
    caSimLocalRule f x G = flipPastVertex G (G.mem_past_iff.mp huP).1 hv hw hel her
      (none, none) (sv.1, some (f a b)) (some (f a b), sw.2) := by
  rw [caSimLocalRule_def, twoPortLocalRule_apply_of_mem_dom (caSimStep f) hG huP hux hv hw hel her
    hsu hsv hsw]; rfl

private lemma nextTime_ne_mem_internal {Sigma : Type*} {G : CausalGraph ℤ Port2 Sigma}
    {u z : Name ℤ} (hu : u ∈ G.internal) (hz : z ∈ G.internal) : z ≠ ⟨u.time + 1, u.pos⟩ := by
  rintro rfl; have ht := congrArg Name.time (G.unique_pos (G.mem_verts_iff.mpr (Or.inl hz))
    (G.mem_verts_iff.mpr (Or.inl hu)) rfl); dsimp at ht; omega

private lemma caSimLocalRule_state_other {SigmaCA : Type*} (f : SigmaCA → SigmaCA → SigmaCA)
    {x : ℤ} {G : CausalGraph ℤ Port2 (CAState SigmaCA)} (hG : G ∈ psClosedFamily (CAState SigmaCA))
    {u v w : Name ℤ} (huP : u ∈ G.past) (hux : u.pos = x) (hv : v ∈ G.internal)
    (hw : w ∈ G.internal) (hel : (⟨u, .l⟩, ⟨v, .r⟩) ∈ G.edges)
    (her : (⟨u, .r⟩, ⟨w, .l⟩) ∈ G.edges) {a b : SigmaCA} {sv sw : CAState SigmaCA}
    (hsu : G.state u = some (some a, some b)) (hsv : G.state v = some sv)
    (hsw : G.state w = some sw) {z : Name ℤ} (hzu' : z ≠ ⟨u.time + 1, u.pos⟩)
    (hzv : z ≠ v) (hzw : z ≠ w) (hzu : z ≠ u) : (caSimLocalRule f x G).state z = G.state z := by
  rw [caSimLocalRule_eq_flip f hG huP hux hv hw hel her hsu hsv hsw, flipPastVertex_state]
  simp [hzu', hzv, hzw, hzu]

/-- Explicit local-rule characterization matching Example 4.2 (`figs/Simulation_1_{a,b}.tex`). -/
theorem caSimLocalRule_apply_disk {SigmaCA : Type*} (f : SigmaCA → SigmaCA → SigmaCA)
    {x : ℤ} {G : CausalGraph ℤ Port2 (CAState SigmaCA)}
    (hG : G ∈ psClosedFamily (CAState SigmaCA)) {u v w : Name ℤ}
    (huP : u ∈ G.past) (hux : u.pos = x) (hv : v ∈ G.internal) (hw : w ∈ G.internal)
    (hel : (⟨u, .l⟩, ⟨v, .r⟩) ∈ G.edges) (her : (⟨u, .r⟩, ⟨w, .l⟩) ∈ G.edges)
    {a b : SigmaCA} {sv sw : CAState SigmaCA}
    (hsu : G.state u = some (some a, some b)) (hsv : G.state v = some sv)
    (hsw : G.state w = some sw) :
    let u' : Name ℤ := ⟨u.time + 1, u.pos⟩
    (caSimLocalRule f x G).internal = insert u' (G.internal \ {u}) ∧
      (caSimLocalRule f x G).border = G.border ∧
      (caSimLocalRule f x G).edges = insert (⟨v, .r⟩, ⟨u', .l⟩) (insert (⟨w, .l⟩, ⟨u', .r⟩)
        (G.edges \ {(⟨u, .l⟩, ⟨v, .r⟩), (⟨u, .r⟩, ⟨w, .l⟩)})) ∧
      (caSimLocalRule f x G).state u' = some (none, none) ∧
      (caSimLocalRule f x G).state v = some (sv.1, some (f a b)) ∧
      (caSimLocalRule f x G).state w = some (some (f a b), sw.2) := by
  have huI := (G.mem_past_iff.mp huP).1
  rw [caSimLocalRule_eq_flip f hG huP hux hv hw hel her hsu hsv hsw]
  refine ⟨flipPastVertex_internal .., flipPastVertex_border .., flipPastVertex_edges .., ?_, ?_, ?_⟩
  · rw [flipPastVertex_state]; simp
  · rw [flipPastVertex_state]; simp [nextTime_ne_mem_internal huI hv]
  · rw [flipPastVertex_state]
    simp [nextTime_ne_mem_internal huI hw, (psClosedFamily_out_neighbors_ne hG hel her).symm]

/-! ### 3. Initial Graph Encoding -/

/-- Initial vertex state `caInitSigma σ₀` (`figs/Simulation_2.tex`). -/
def caInitSigma {SigmaCA : Type*} (σ₀ : ℤ → SigmaCA) (p : ℤ) : CAState SigmaCA :=
  if Even p then (some (σ₀ (p / 2)), some (σ₀ (p / 2 + 1))) else (none, none)

/-- Unapplied definitional expansion of `caInitSigma`. -/
theorem caInitSigma_def {SigmaCA : Type*} (σ₀ : ℤ → SigmaCA) : caInitSigma σ₀ = fun p ↦
    if Even p then (some (σ₀ (p / 2)), some (σ₀ (p / 2 + 1))) else (none, none) := by rfl

/-- Pointwise evaluation of `caInitSigma σ₀`. -/
@[simp, grind =] theorem caInitSigma_apply {SigmaCA : Type*} (σ₀ : ℤ → SigmaCA) (p : ℤ) :
    caInitSigma σ₀ p =
      if Even p then (some (σ₀ (p / 2)), some (σ₀ (p / 2 + 1))) else (none, none) := by rfl

/-- Initial causal graph `caSimInit σ₀` encoding `σ₀ : ℤ → SigmaCA`. -/
def caSimInit {SigmaCA : Type*} (σ₀ : ℤ → SigmaCA) : CausalGraph ℤ Port2 (CAState SigmaCA) :=
  alternatingLineGraph (caInitSigma σ₀)

/-- Unapplied definitional expansion of `caSimInit`. -/
theorem caSimInit_def {SigmaCA : Type*} (σ₀ : ℤ → SigmaCA) :
    caSimInit σ₀ = alternatingLineGraph (caInitSigma σ₀) := by rfl

@[simp, grind =] theorem caSimInit_internal {SigmaCA : Type*} (σ₀ : ℤ → SigmaCA) :
    (caSimInit σ₀).internal = {u | u.time = 0} := alternatingLineGraph_internal _

@[simp, grind =] theorem caSimInit_border {SigmaCA : Type*} (σ₀ : ℤ → SigmaCA) :
    (caSimInit σ₀).border = ∅ := alternatingLineGraph_border _

@[simp, grind =] theorem caSimInit_edges {SigmaCA : Type*} (σ₀ : ℤ → SigmaCA) :
    (caSimInit σ₀).edges = {e | ∃ k : ℤ,
      if decide (Even k) then e = (⟨⟨0, k⟩, .r⟩, ⟨⟨0, k + 1⟩, .l⟩)
      else e = (⟨⟨0, k + 1⟩, .l⟩, ⟨⟨0, k⟩, .r⟩)} := alternatingLineGraph_edges _

@[simp, grind =] theorem caSimInit_state_zero {SigmaCA : Type*} (σ₀ : ℤ → SigmaCA) (x : ℤ) :
    (caSimInit σ₀).state ⟨0, x⟩ = some (caInitSigma σ₀ x) := alternatingLineGraph_state_zero _ x

@[simp] theorem caSimInit_past {SigmaCA : Type*} (σ₀ : ℤ → SigmaCA) :
    (caSimInit σ₀).past = {u | u.time = 0 ∧ Even u.pos} := alternatingLineGraph_past _

/-- `caSimInit σ₀` belongs to `psClosedFamily (CAState SigmaCA)`. -/
theorem caSimInit_mem_psClosedFamily {SigmaCA : Type*} (σ₀ : ℤ → SigmaCA) :
    caSimInit σ₀ ∈ psClosedFamily (CAState SigmaCA) := alternatingLineGraph_mem_psClosedFamily _

/-! ### 4. Stage Profiles, Space-Time Invariant, and Single-Step Transition -/

/-- Simulated CA stage `2 * k` at even `p` and `2 * k + 1` at odd `p`. -/
def caStage (k : ℕ) (p : ℤ) : ℕ := if Even p then 2 * k else 2 * k + 1

/-- Unapplied definitional expansion of `caStage`. -/
theorem caStage_def : caStage = fun k p ↦ if Even p then 2 * k else 2 * k + 1 := by rfl

/-- Pointwise evaluation of `caStage k p`. -/
@[simp, grind =] theorem caStage_apply (k : ℕ) (p : ℤ) :
    caStage k p = if Even p then 2 * k else 2 * k + 1 := by rfl

private lemma even_add_one_iff (p : ℤ) : Even (p + 1) ↔ ¬ Even p := by
  rw [Int.even_iff, Int.even_iff]; omega

private lemma even_sub_one_iff (p : ℤ) : Even (p - 1) ↔ ¬ Even p := by
  rw [Int.even_iff, Int.even_iff]; omega

private lemma caStage_succ (k : ℕ) (p : ℤ) : caStage (k + 1) p = caStage k p + 2 := by
  simp only [caStage_apply]; split_ifs <;> omega

private lemma caStage_eq_iff {k : ℕ} {p : ℤ} {t : ℕ} (hp : Even (p + (t : ℤ))) :
    caStage k p = t ↔ k = t / 2 := by
  simp only [caStage_apply]; rw [Int.even_iff] at hp
  split_ifs with hep <;> rw [Int.even_iff] at hep <;> omega

/-- Admissibility for a finitely supported update profile `k : ℤ → ℕ`. -/
def ValidProfile (k : ℤ → ℕ) : Prop :=
  (∀ p : ℤ, caStage (k (p + 1)) (p + 1) = caStage (k p) p + 1 ∨
    caStage (k p) p = caStage (k (p + 1)) (p + 1) + 1) ∧ {p : ℤ | 0 < k p}.Finite

/-- Unapplied definitional expansion of `ValidProfile`. -/
theorem validProfile_def (k : ℤ → ℕ) : ValidProfile k = ((∀ p : ℤ,
    caStage (k (p + 1)) (p + 1) = caStage (k p) p + 1 ∨
    caStage (k p) p = caStage (k (p + 1)) (p + 1) + 1) ∧ {p : ℤ | 0 < k p}.Finite) := by rfl

private lemma validProfile_zero : ValidProfile (fun _ ↦ 0) :=
  ⟨fun p ↦ by simp only [caStage_apply, even_add_one_iff]; split_ifs <;> omega, by simp⟩

private lemma validProfile_update {k : ℤ → ℕ} (hk : ValidProfile k) {p₀ : ℤ}
    (hl : caStage (k (p₀ - 1)) (p₀ - 1) = caStage (k p₀) p₀ + 1)
    (hr : caStage (k (p₀ + 1)) (p₀ + 1) = caStage (k p₀) p₀ + 1) :
    ValidProfile (Function.update k p₀ (k p₀ + 1)) := by
  refine ⟨fun p ↦ ?_, (hk.2.insert p₀).subset fun p hp ↦
    if hp0 : p = p₀ then Or.inl hp0 else Or.inr (by simpa [hp0] using hp)⟩
  by_cases h1 : p = p₀ - 1
  · subst p; simp only [Function.update_self, Function.update_of_ne (by omega : p₀ - 1 ≠ p₀),
      show p₀ - 1 + 1 = p₀ by omega, caStage_succ]; exact Or.inl (by omega)
  · by_cases h2 : p = p₀
    · subst p; simp only [Function.update_self, Function.update_of_ne (by omega : p₀ + 1 ≠ p₀),
        caStage_succ]; exact Or.inr (by omega)
    · simp only [Function.update_of_ne h2, Function.update_of_ne (by omega : p + 1 ≠ p₀)]
      exact hk.1 p

private lemma validProfile_downdate {k : ℤ → ℕ} (hk : ValidProfile k) {p₀ : ℤ} (hpos : 0 < k p₀)
    (hl : caStage (k (p₀ - 1)) (p₀ - 1) + 1 = caStage (k p₀) p₀)
    (hr : caStage (k (p₀ + 1)) (p₀ + 1) + 1 = caStage (k p₀) p₀) :
    ValidProfile (Function.update k p₀ (k p₀ - 1)) := by
  refine ⟨fun p ↦ ?_, hk.2.subset fun p hp ↦
    if hp0 : p = p₀ then hp0 ▸ hpos else by simpa [hp0] using hp⟩
  have hstep := caStage_succ (k p₀ - 1) p₀; rw [Nat.sub_add_cancel hpos] at hstep
  by_cases h1 : p = p₀ - 1
  · subst p; simp only [Function.update_self, Function.update_of_ne (by omega : p₀ - 1 ≠ p₀),
      show p₀ - 1 + 1 = p₀ by omega]; exact Or.inr (by omega)
  · by_cases h2 : p = p₀
    · subst p; simp only [Function.update_self, Function.update_of_ne (by omega : p₀ + 1 ≠ p₀)]
      exact Or.inl (by omega)
    · simp only [Function.update_of_ne h2, Function.update_of_ne (by omega : p + 1 ≠ p₀)]
      exact hk.1 p

private def caEdgeOf (k : ℤ → ℕ) (p : ℤ) : PortName ℤ Port2 × PortName ℤ Port2 :=
  let u : Name ℤ := ⟨(k p : ℤ), p⟩; let v : Name ℤ := ⟨(k (p + 1) : ℤ), p + 1⟩
  if caStage (k (p + 1)) (p + 1) = caStage (k p) p + 1
  then (⟨u, .r⟩, ⟨v, .l⟩) else (⟨v, .l⟩, ⟨u, .r⟩)

private lemma eq_caEdgeOf_iff (k : ℤ → ℕ) (p : ℤ) (e : PortName ℤ Port2 × PortName ℤ Port2) :
    (let u : Name ℤ := ⟨(k p : ℤ), p⟩; let v : Name ℤ := ⟨(k (p + 1) : ℤ), p + 1⟩
     if caStage (k (p + 1)) (p + 1) = caStage (k p) p + 1
     then e = (⟨u, .r⟩, ⟨v, .l⟩) else e = (⟨v, .l⟩, ⟨u, .r⟩)) ↔ e = caEdgeOf k p := by
  dsimp only [caEdgeOf]; split_ifs <;> rfl

private lemma caEdgeOf_update (k : ℤ → ℕ) {p₀ : ℤ}
    (hl : caStage (k (p₀ - 1)) (p₀ - 1) = caStage (k p₀) p₀ + 1)
    (hr : caStage (k (p₀ + 1)) (p₀ + 1) = caStage (k p₀) p₀ + 1) (p : ℤ) :
    caEdgeOf (Function.update k p₀ (k p₀ + 1)) p =
      if p = p₀ - 1 then (⟨⟨(k (p₀ - 1) : ℤ), p₀ - 1⟩, .r⟩, ⟨⟨(k p₀ : ℤ) + 1, p₀⟩, .l⟩)
      else if p = p₀ then (⟨⟨(k (p₀ + 1) : ℤ), p₀ + 1⟩, .l⟩, ⟨⟨(k p₀ : ℤ) + 1, p₀⟩, .r⟩)
      else caEdgeOf k p := by
  dsimp only [caEdgeOf]; by_cases h1 : p = p₀ - 1
  · subst p; have hne : p₀ - 1 ≠ p₀ := by omega
    have hc : caStage (Function.update k p₀ (k p₀ + 1) (p₀ - 1 + 1)) (p₀ - 1 + 1) =
        caStage (Function.update k p₀ (k p₀ + 1) (p₀ - 1)) (p₀ - 1) + 1 := by
      rw [show p₀ - 1 + 1 = p₀ by omega, Function.update_self, Function.update_of_ne hne,
        caStage_succ]; omega
    rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, ite_eq_left_iff.mpr fun h ↦ absurd hc h,
      show p₀ - 1 + 1 = p₀ by omega, Function.update_self, Function.update_of_ne hne]
    simp only [Nat.cast_add, Nat.cast_one]
  · by_cases h2 : p = p₀
    · subst p; have hne : p₀ + 1 ≠ p₀ := by omega
      have hc : ¬ caStage (Function.update k p₀ (k p₀ + 1) (p₀ + 1)) (p₀ + 1) =
          caStage (Function.update k p₀ (k p₀ + 1) p₀) p₀ + 1 := by
        rw [Function.update_self, Function.update_of_ne hne, caStage_succ]; omega
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1, ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
        ite_eq_right_iff.mpr fun h ↦ absurd h hc, Function.update_self, Function.update_of_ne hne]
      simp only [Nat.cast_add, Nat.cast_one]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1, ite_eq_right_iff.mpr fun h ↦ absurd h h2,
        Function.update_of_ne h2, Function.update_of_ne (by omega : p + 1 ≠ p₀)]

/-- Exact space-time simulation invariant `CAInv f σ₀ k H` linking `H` with profile `k`. -/
def CAInv {SigmaCA : Type*} (f : SigmaCA → SigmaCA → SigmaCA) (σ₀ : ℤ → SigmaCA)
    (k : ℤ → ℕ) (H : CausalGraph ℤ Port2 (CAState SigmaCA)) : Prop :=
  H ∈ psClosedFamily (CAState SigmaCA) ∧ H.border = ∅ ∧
  H.internal = {u | ∃ p : ℤ, u = ⟨(k p : ℤ), p⟩} ∧
  (∀ e, e ∈ H.edges ↔ ∃ p : ℤ,
    let u : Name ℤ := ⟨(k p : ℤ), p⟩; let v : Name ℤ := ⟨(k (p + 1) : ℤ), p + 1⟩
    if caStage (k (p + 1)) (p + 1) = caStage (k p) p + 1
    then e = (⟨u, .r⟩, ⟨v, .l⟩) else e = (⟨v, .l⟩, ⟨u, .r⟩)) ∧
  (∀ p : ℤ, let s := caStage (k p) p; let x := (p + (s : ℤ)) / 2
    H.state ⟨(k p : ℤ), p⟩ = some
      (if caStage (k (p - 1)) (p - 1) = s + 1
       then some (caSpaceTimeDiagram (radiusHalfCA f) σ₀ s x) else none,
       if caStage (k (p + 1)) (p + 1) = s + 1
       then some (caSpaceTimeDiagram (radiusHalfCA f) σ₀ s (x + 1)) else none))

/-- Base-case invariant: `caSimInit σ₀` satisfies `CAInv` at `fun _ ↦ 0`. -/
theorem caInv_init {SigmaCA : Type*} (f : SigmaCA → SigmaCA → SigmaCA) (σ₀ : ℤ → SigmaCA) :
    CAInv f σ₀ (fun _ ↦ 0) (caSimInit σ₀) := by
  refine ⟨caSimInit_mem_psClosedFamily σ₀, caSimInit_border σ₀, ?_, ?_, ?_⟩
  · ext ⟨t, p⟩; rw [caSimInit_internal]; simp only [Set.mem_ofPred, Nat.cast_zero, Name.mk.injEq]
    exact ⟨fun ht ↦ ⟨p, ht, rfl⟩, fun ⟨q, ht, _⟩ ↦ ht⟩
  · intro e; rw [caSimInit_edges]; simp only [Set.mem_ofPred, Nat.cast_zero]
    refine ⟨fun ⟨p, hp⟩ ↦ ⟨p, ?_⟩, fun ⟨p, hp⟩ ↦ ⟨p, ?_⟩⟩ <;>
      · by_cases hep : Even p <;> simp only [hep, decide_true, decide_false, Bool.false_eq_true,
          ↓reduceIte, caStage_apply, even_add_one_iff] at hp ⊢ <;> simpa [hep] using hp
  · intro p; simp only [Nat.cast_zero]; rw [caSimInit_state_zero, caInitSigma_apply]
    by_cases hep : Even p
    · have ho1 : ¬ Even (p - 1) := fun h ↦ (even_sub_one_iff p).mp h hep
      have ho2 : ¬ Even (p + 1) := fun h ↦ (even_add_one_iff p).mp h hep
      simp [hep, ho1, ho2, caStage_apply]
    · simp [hep, (even_sub_one_iff p).mpr hep, (even_add_one_iff p).mpr hep, caStage_apply]

/-- Shared local-rule transition lemma: from `CAInv f σ₀ k H` and a local stage minimum `p₀`, `p₀`
is enabled in `psNbhdScheme` and `caSimLocalRule f p₀ H` satisfies `CAInv` at `update k p₀
(k p₀ + 1)`. -/
theorem caInv_step {SigmaCA : Type*} (f : SigmaCA → SigmaCA → SigmaCA) (σ₀ : ℤ → SigmaCA)
    {k : ℤ → ℕ} {H : CausalGraph ℤ Port2 (CAState SigmaCA)} (hInv : CAInv f σ₀ k H) {p₀ : ℤ}
    (hl : caStage (k (p₀ - 1)) (p₀ - 1) = caStage (k p₀) p₀ + 1)
    (hr : caStage (k (p₀ + 1)) (p₀ + 1) = caStage (k p₀) p₀ + 1) :
    H ∈ (psNbhdScheme (CAState SigmaCA)).dom p₀ ∧
      CAInv f σ₀ (Function.update k p₀ (k p₀ + 1)) (caSimLocalRule f p₀ H) := by
  rcases hInv with ⟨hFam, hBord, hInt, hEdg, hSt⟩
  let u : Name ℤ := ⟨(k p₀ : ℤ), p₀⟩; let v : Name ℤ := ⟨(k (p₀ - 1) : ℤ), p₀ - 1⟩
  let w : Name ℤ := ⟨(k (p₀ + 1) : ℤ), p₀ + 1⟩; let u' : Name ℤ := ⟨u.time + 1, u.pos⟩
  have hEdgeL : (⟨u, .l⟩, ⟨v, .r⟩) = caEdgeOf k (p₀ - 1) := by
    dsimp only [caEdgeOf]
    have hn : ¬ caStage (k (p₀ - 1 + 1)) (p₀ - 1 + 1) = caStage (k (p₀ - 1)) (p₀ - 1) + 1 := by
      rw [show p₀ - 1 + 1 = p₀ by omega]; omega
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hn, show p₀ - 1 + 1 = p₀ by omega]
  have hEdgeR : (⟨u, .r⟩, ⟨w, .l⟩) = caEdgeOf k p₀ := by
    dsimp only [caEdgeOf]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hr h]
  have hel : (⟨u, .l⟩, ⟨v, .r⟩) ∈ H.edges :=
    (hEdg _).mpr ⟨p₀ - 1, (eq_caEdgeOf_iff k _ _).mpr hEdgeL⟩
  have her : (⟨u, .r⟩, ⟨w, .l⟩) ∈ H.edges :=
    (hEdg _).mpr ⟨p₀, (eq_caEdgeOf_iff k _ _).mpr hEdgeR⟩
  have huP : u ∈ H.past := by
    rw [H.mem_past_iff]; refine ⟨hInt ▸ ⟨p₀, rfl⟩, fun z hadj ↦ ?_⟩
    obtain ⟨_, _, he⟩ := H.adj_iff.mp hadj; obtain ⟨p, hp⟩ := (hEdg _).mp he
    split_ifs at hp with hcond
    · have hp1 : p + 1 = p₀ := (congrArg (·.2.vertex.pos) hp).symm
      rw [hp1, show p = p₀ - 1 by omega] at hcond; omega
    · have hp0 : p = p₀ := (congrArg (·.2.vertex.pos) hp).symm; rw [hp0] at hcond; exact hcond hr
  have hdom : H ∈ (psNbhdScheme (CAState SigmaCA)).dom p₀ := mem_psNbhdScheme_dom_iff.mpr
    (mem_psNbhdDom_iff.mpr ⟨hFam, u, v, w, huP, rfl, hInt ▸ ⟨_, rfl⟩, hInt ▸ ⟨_, rfl⟩, hel, her⟩)
  let s := caStage (k p₀) p₀; let x := (p₀ + (s : ℤ)) / 2
  have hsu : H.state u = some (some (caSpaceTimeDiagram (radiusHalfCA f) σ₀ s x),
      some (caSpaceTimeDiagram (radiusHalfCA f) σ₀ s (x + 1))) := by
    have hs₀ := hSt p₀; dsimp only [s, x] at *
    rwa [ite_eq_left_iff.mpr fun h ↦ absurd hl h, ite_eq_left_iff.mpr fun h ↦ absurd hr h] at hs₀
  obtain ⟨hI', hB', hE', hSu', hSv', hSw'⟩ := caSimLocalRule_apply_disk f hFam huP rfl
    (hInt ▸ ⟨_, rfl⟩) (hInt ▸ ⟨_, rfl⟩) hel her hsu (hSt (p₀ - 1)) (hSt (p₀ + 1))
  let k' := Function.update k p₀ (k p₀ + 1)
  have hk'_self : (⟨(k' p₀ : ℤ), p₀⟩ : Name ℤ) = u' := Name.ext (by simp [k', u, u']) rfl
  refine ⟨hdom, (caSimLocalRule f).apply_mem hFam, hB'.trans hBord, ?_, ?_, ?_⟩
  · ext z; rw [hI', hInt]; simp only [Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff,
      Set.mem_ofPred]; refine ⟨?_, ?_⟩
    · rintro (rfl | ⟨⟨p, rfl⟩, hzu⟩)
      · exact ⟨p₀, hk'_self.symm⟩
      · exact ⟨p, by rw [Function.update_of_ne fun hp ↦ hzu (by simp [u, hp])]⟩
    · rintro ⟨p, rfl⟩; by_cases hp0 : p = p₀
      · subst p; exact Or.inl hk'_self
      · exact Or.inr ⟨⟨p, by rw [Function.update_of_ne hp0]⟩, fun h ↦ hp0 (congrArg Name.pos h)⟩
  · intro e; rw [hE']; simp only [Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
    refine ⟨?_, ?_⟩
    · rintro (rfl | rfl | ⟨he, hne⟩)
      · refine ⟨p₀ - 1, (eq_caEdgeOf_iff k' _ _).mpr ?_⟩
        rw [caEdgeOf_update k hl hr (p₀ - 1)]; simp [v, u]
      · refine ⟨p₀, (eq_caEdgeOf_iff k' _ _).mpr ?_⟩
        rw [caEdgeOf_update k hl hr p₀]; simp [w, u, show p₀ ≠ p₀ - 1 by omega]
      · obtain ⟨p, hp⟩ := (hEdg e).mp he; rw [eq_caEdgeOf_iff] at hp
        have hp1 : p ≠ p₀ - 1 := fun h ↦ hne (Or.inl (hp.trans (h ▸ hEdgeL.symm)))
        have hp2 : p ≠ p₀ := fun h ↦ hne (Or.inr (hp.trans (h ▸ hEdgeR.symm)))
        refine ⟨p, (eq_caEdgeOf_iff k' _ _).mpr ?_⟩
        rw [caEdgeOf_update k hl hr p, ite_eq_right_iff.mpr fun h ↦ absurd h hp1,
          ite_eq_right_iff.mpr fun h ↦ absurd h hp2]; exact hp
    · rintro ⟨p, hp⟩; rw [eq_caEdgeOf_iff, caEdgeOf_update k hl hr p] at hp
      split_ifs at hp with h1 h2
      · exact Or.inl hp
      · exact Or.inr (Or.inl hp)
      · refine Or.inr (Or.inr ⟨(hEdg e).mpr ⟨p, (eq_caEdgeOf_iff k _ _).mpr hp⟩, ?_⟩)
        rintro (h | h) <;> rw [hp] at h <;> dsimp only [v, w, u, caEdgeOf] at h <;>
          split_ifs at h <;>
          · have hpA := congrArg (·.1.vertex.pos) h
            have hpB := congrArg (·.2.vertex.pos) h; dsimp at hpA hpB; omega
  · have hstep : caSpaceTimeDiagram (radiusHalfCA f) σ₀ (s + 1) (x + 1) =
        f (caSpaceTimeDiagram (radiusHalfCA f) σ₀ s x)
          (caSpaceTimeDiagram (radiusHalfCA f) σ₀ s (x + 1)) := by
      rw [caSpaceTimeDiagram_radiusHalfCA_succ, show x + 1 - 1 = x by omega]
    intro p; dsimp only; by_cases hp0 : p = p₀
    · subst p
      have hc1 : ¬ caStage (k' (p₀ - 1)) (p₀ - 1) = caStage (k' p₀) p₀ + 1 := by
        simp only [k', Function.update_self, Function.update_of_ne (by omega : p₀ - 1 ≠ p₀),
          caStage_succ]; omega
      have hc2 : ¬ caStage (k' (p₀ + 1)) (p₀ + 1) = caStage (k' p₀) p₀ + 1 := by
        simp only [k', Function.update_self, Function.update_of_ne (by omega : p₀ + 1 ≠ p₀),
          caStage_succ]; omega
      rw [hk'_self, hSu', ite_eq_right_iff.mpr fun h ↦ absurd h hc1,
        ite_eq_right_iff.mpr fun h ↦ absurd h hc2]
    · by_cases hp1 : p = p₀ - 1
      · subst p
        have hc2 : caStage (Function.update k p₀ (k p₀ + 1) (p₀ - 1 + 1)) (p₀ - 1 + 1) =
            caStage (k (p₀ - 1)) (p₀ - 1) + 1 := by
          rw [show p₀ - 1 + 1 = p₀ by omega, Function.update_self, caStage_succ]; omega
        have hx : ((p₀ - 1) + (caStage (k (p₀ - 1)) (p₀ - 1) : ℤ)) / 2 = x := by
          dsimp only [x, s]; rw [hl]; exact congrArg (· / 2) (by omega)
        rw [Function.update_of_ne hp0]; change (caSimLocalRule f p₀ H).state v = _
        rw [hSv', Function.update_of_ne (by omega : p₀ - 1 - 1 ≠ p₀),
          ite_eq_left_iff.mpr fun h ↦ absurd hc2 h, hx, hl, hstep]
      · by_cases hp2 : p = p₀ + 1
        · subst p
          have hc1 : caStage (Function.update k p₀ (k p₀ + 1) (p₀ + 1 - 1)) (p₀ + 1 - 1) =
              caStage (k (p₀ + 1)) (p₀ + 1) + 1 := by
            rw [show p₀ + 1 - 1 = p₀ by omega, Function.update_self, caStage_succ]; omega
          have hx : ((p₀ + 1) + (caStage (k (p₀ + 1)) (p₀ + 1) : ℤ)) / 2 = x + 1 := by
            dsimp only [x, s]; rw [hr]; omega
          rw [Function.update_of_ne hp0]; change (caSimLocalRule f p₀ H).state w = _
          rw [hSw', Function.update_of_ne (by omega : p₀ + 1 + 1 ≠ p₀),
            ite_eq_left_iff.mpr fun h ↦ absurd hc1 h, hx, hr, hstep]
        · rw [Function.update_of_ne hp0, Function.update_of_ne (by omega : p - 1 ≠ p₀),
            Function.update_of_ne (by omega : p + 1 ≠ p₀),
            caSimLocalRule_state_other f hFam huP rfl (hInt ▸ ⟨_, rfl⟩) (hInt ▸ ⟨_, rfl⟩) hel her
              hsu (hSt (p₀ - 1)) (hSt (p₀ + 1)) (fun h ↦ hp0 (congrArg Name.pos h))
              (fun h ↦ hp1 (congrArg Name.pos h)) (fun h ↦ hp2 (congrArg Name.pos h))
              (fun h ↦ hp0 (congrArg Name.pos h))]; exact hSt p

/-! ### 5. Soundness and Reachability -/

/-- Soundness of `CAInv` across all graphs in `spaceTimeDiagram`. -/
theorem caInv_sound {SigmaCA : Type*} (f : SigmaCA → SigmaCA → SigmaCA) (σ₀ : ℤ → SigmaCA)
    {H : CausalGraph ℤ Port2 (CAState SigmaCA)}
    (hH : H ∈ spaceTimeDiagram (psNbhdScheme (CAState SigmaCA)) (caSimLocalRule f)
      (caSimInit σ₀)) : ∃ k : ℤ → ℕ, ValidProfile k ∧ CAInv f σ₀ k H := by
  rw [mem_spaceTimeDiagram_iff] at hH; obtain ⟨ω, hω, rfl⟩ := hH; induction ω with
  | nil => rw [actSeq_nil]; exact ⟨fun _ ↦ 0, validProfile_zero, caInv_init f σ₀⟩
  | cons p₀ ω ih =>
    rw [validSeq_cons_iff] at hω; obtain ⟨k, hk, hInv⟩ := ih hω.1
    set H' := actSeq (caSimLocalRule f) ω (caSimInit σ₀)
    have hdom := hω.2; rw [mem_psNbhdScheme_dom_iff, mem_psNbhdDom_iff] at hdom
    rcases hdom with ⟨_, u, v, w, huP, hux, _, _, hel, her⟩
    have hEq : u = ⟨(k p₀ : ℤ), p₀⟩ := by
      have huI := (H'.mem_past_iff.mp huP).1; rw [hInv.2.2.1] at huI
      obtain ⟨p, hp⟩ := huI; have : p = p₀ := by rw [hp] at hux; exact hux
      subst p; exact hp
    have hl : caStage (k (p₀ - 1)) (p₀ - 1) = caStage (k p₀) p₀ + 1 := by
      obtain ⟨q, hq⟩ := (hInv.2.2.2.1 _).mp hel; split_ifs at hq with hcond
      · simp at hq
      · have hqp : q = p₀ - 1 := by
          have hp := congrArg (·.1.vertex.pos) hq; rw [hEq] at hp; dsimp at hp; omega
        subst q; rw [show p₀ - 1 + 1 = p₀ by omega] at hcond
        rcases hk.1 (p₀ - 1) with h | h <;> rw [show p₀ - 1 + 1 = p₀ by omega] at h
        · exact absurd h hcond
        · exact h
    have hr : caStage (k (p₀ + 1)) (p₀ + 1) = caStage (k p₀) p₀ + 1 := by
      obtain ⟨q, hq⟩ := (hInv.2.2.2.1 _).mp her; split_ifs at hq with hcond
      · have : q = p₀ := by have hp := congrArg (·.1.vertex.pos) hq; rw [hEq] at hp; exact hp.symm
        subst q; exact hcond
      · simp at hq
    rw [actSeq_cons]; exact ⟨Function.update k p₀ (k p₀ + 1),
      validProfile_update hk hl hr, (caInv_step f σ₀ hInv hl hr).2⟩

/-- Reachability of finitely supported valid profiles from `caSimInit σ₀`. -/
theorem caInv_reachable {SigmaCA : Type*} (f : SigmaCA → SigmaCA → SigmaCA) (σ₀ : ℤ → SigmaCA)
    {k : ℤ → ℕ} (hk : ValidProfile k) : ∃ ω : List ℤ,
      ValidSeq (psNbhdScheme (CAState SigmaCA)) (caSimLocalRule f) (caSimInit σ₀) ω ∧
      CAInv f σ₀ k (actSeq (caSimLocalRule f) ω (caSimInit σ₀)) := by
  classical
  have haux : ∀ (n : ℕ) (k : ℤ → ℕ), ValidProfile k → ∀ (S : Finset ℤ),
      (∀ p : ℤ, 0 < k p → p ∈ S) → S.sum k = n → ∃ ω : List ℤ,
        ValidSeq (psNbhdScheme (CAState SigmaCA)) (caSimLocalRule f) (caSimInit σ₀) ω ∧
        CAInv f σ₀ k (actSeq (caSimLocalRule f) ω (caSimInit σ₀)) := by
    intro n; induction n with
    | zero =>
      intro k _ S hS hsum
      have hk0 : k = fun _ ↦ 0 := funext fun p ↦ by
        by_contra hne; have hle := Finset.single_le_sum (f := k) (fun _ _ ↦ Nat.zero_le _)
          (hS p (Nat.pos_of_ne_zero hne)); rw [hsum] at hle; omega
      subst hk0; refine ⟨[], validSeq_nil _ _ _, ?_⟩; rw [actSeq_nil]; exact caInv_init f σ₀
    | succ n ih =>
      intro k hk S hS hsum; let T : Finset ℤ := S.filter (fun p ↦ 0 < k p)
      have hT : T.Nonempty := by
        by_contra hTe; rw [Finset.not_nonempty_iff_eq_empty] at hTe
        have h0 : S.sum k = 0 := Finset.sum_eq_zero fun p hp ↦ by
          by_contra hne; have hm : p ∈ T := Finset.mem_filter.mpr ⟨hp, Nat.pos_of_ne_zero hne⟩
          rw [hTe] at hm; simp at hm
        omega
      obtain ⟨p₀, hp₀T, hp₀max⟩ := T.exists_max_image (fun p ↦ caStage (k p) p) hT
      have hp₀S : p₀ ∈ S := (Finset.mem_filter.mp hp₀T).1
      have hp₀pos : 0 < k p₀ := (Finset.mem_filter.mp hp₀T).2
      have hm2 : 2 ≤ caStage (k p₀) p₀ := by simp only [caStage_apply]; split_ifs <;> omega
      have hnbr : ∀ q : ℤ, (caStage (k q) q = caStage (k p₀) p₀ + 1 ∨
          caStage (k p₀) p₀ = caStage (k q) q + 1) →
          caStage (k q) q + 1 = caStage (k p₀) p₀ := fun q hq ↦ by
        rcases hq with hup | hdn
        · have hqpos : 0 < k q := by
            by_contra h0; have hkq : k q = 0 := by omega
            have hle : caStage (k q) q ≤ 1 := by
              rw [hkq]; simp only [caStage_apply]; split_ifs <;> omega
            omega
          have := hp₀max q (Finset.mem_filter.mpr ⟨hS q hqpos, hqpos⟩); omega
        · exact hdn.symm
      have hl0 : caStage (k (p₀ - 1)) (p₀ - 1) + 1 = caStage (k p₀) p₀ := by
        refine hnbr (p₀ - 1) ?_; rcases hk.1 (p₀ - 1) with h | h <;>
          rw [show p₀ - 1 + 1 = p₀ by omega] at h
        · exact Or.inr h
        · exact Or.inl h
      have hr0 : caStage (k (p₀ + 1)) (p₀ + 1) + 1 = caStage (k p₀) p₀ := hnbr _ (hk.1 p₀)
      let k' := Function.update k p₀ (k p₀ - 1)
      have hsum' : S.sum k' = n := by
        have h1 := Finset.add_sum_erase S k hp₀S; have h2 := Finset.add_sum_erase S k' hp₀S
        have h3 : (S.erase p₀).sum k' = (S.erase p₀).sum k :=
          Finset.sum_congr rfl fun q hq ↦ by simp [k', (Finset.mem_erase.mp hq).1]
        have hk'0 : k' p₀ + 1 = k p₀ := by
          dsimp only [k']; rw [Function.update_self]; exact Nat.sub_add_cancel hp₀pos
        exact Nat.add_right_cancel (by rw [← hsum, ← h1, ← hk'0, ← h3, ← h2]; ring)
      obtain ⟨ω, hω, hInv'⟩ := ih k' (validProfile_downdate hk hp₀pos hl0 hr0) S (fun p hp ↦
        hS p (if hp_eq : p = p₀ then hp_eq ▸ hp₀pos else by simpa [k', hp_eq] using hp)) hsum'
      have hs := caStage_succ (k p₀ - 1) p₀; rw [Nat.sub_add_cancel hp₀pos] at hs
      have hl' : caStage (k' (p₀ - 1)) (p₀ - 1) = caStage (k' p₀) p₀ + 1 := by
        dsimp only [k']; rw [Function.update_self, Function.update_of_ne (by omega)]; omega
      have hr' : caStage (k' (p₀ + 1)) (p₀ + 1) = caStage (k' p₀) p₀ + 1 := by
        dsimp only [k']; rw [Function.update_self, Function.update_of_ne (by omega)]; omega
      obtain ⟨hdom, hInv⟩ := caInv_step f σ₀ hInv' hl' hr'
      have hupd : Function.update k' p₀ (k' p₀ + 1) = k := funext fun p ↦
        if hp : p = p₀ then by subst p; simp [k', Nat.sub_add_cancel hp₀pos] else by simp [k', hp]
      rw [hupd, ← actSeq_cons] at hInv; exact ⟨p₀ :: ω, validSeq_cons_iff.mpr ⟨hω, hdom⟩, hInv⟩
  exact haux (hk.2.toFinset.sum k) k hk hk.2.toFinset (fun p hp ↦ hk.2.mem_toFinset.mpr hp) rfl

/-! ### 6. Finite Pyramid Profile and Simulation Theorem (Theorem 4.1) -/

private def caTargetStage (t : ℕ) (x p : ℤ) : ℕ :=
  let q : ℤ := 2 * x - (t : ℤ) - 1; max (if Even p then 0 else 1) (t + 1 - Int.natAbs (p - q))

private def caTargetProfile (t : ℕ) (x p : ℤ) : ℕ := caTargetStage t x p / 2

private lemma caTargetStage_eq_ite {t : ℕ} {x p : ℤ}
    (hle : t + 1 ≤ Int.natAbs (p - (2 * x - (t : ℤ) - 1))) :
    caTargetStage t x p = if Even p then 0 else 1 := by
  dsimp only [caTargetStage]; rw [Nat.sub_eq_zero_of_le hle]; exact Nat.max_eq_left (by omega)

private lemma caTargetStage_eq_sub {t : ℕ} {x p : ℤ}
    (hlt : Int.natAbs (p - (2 * x - (t : ℤ) - 1)) < t + 1) :
    caTargetStage t x p = t + 1 - Int.natAbs (p - (2 * x - (t : ℤ) - 1)) := by
  dsimp only [caTargetStage]; have h1 : (if Even p then 0 else 1) ≤ 1 := by split_ifs <;> omega
  exact Nat.max_eq_right (h1.trans (by omega))

private lemma caTargetStage_parity (t : ℕ) (x p : ℤ) : Even (p + (caTargetStage t x p : ℤ)) := by
  set q : ℤ := 2 * x - (t : ℤ) - 1; rw [Int.even_iff]
  by_cases hle : t + 1 ≤ Int.natAbs (p - q)
  · rw [caTargetStage_eq_ite hle]; by_cases hep : Even p <;>
      simp only [hep, ite_true, ite_false] <;> rw [Int.even_iff] at hep <;> omega
  · rw [caTargetStage_eq_sub (Nat.lt_of_not_ge hle)]
    rcases Int.natAbs_eq (p - q) with h | h <;> omega

private lemma caStage_caTargetProfile (t : ℕ) (x p : ℤ) :
    caStage (caTargetProfile t x p) p = caTargetStage t x p :=
  (caStage_eq_iff (caTargetStage_parity t x p)).mpr rfl

private lemma caTargetStage_at_q (t : ℕ) (x : ℤ) :
    caTargetStage t x (2 * x - (t : ℤ) - 1) = t + 1 := by
  rw [caTargetStage_eq_sub (by simp), sub_self, Int.natAbs_zero, Nat.sub_zero]

private lemma caTargetStage_at_right (t : ℕ) (x : ℤ) : caTargetStage t x (2 * x - (t : ℤ)) = t := by
  by_cases ht : t = 0
  · subst ht; rw [caTargetStage_eq_ite (by simp)]
    exact ite_eq_left_iff.mpr fun h ↦ absurd ⟨x, by ring⟩ h
  · have h1 : (2 * x - (t : ℤ) - (2 * x - t - 1)) = 1 := by omega
    rw [caTargetStage_eq_sub (by rw [h1]; simp; omega), h1]; simp

private lemma caTargetStage_at_left (t : ℕ) (x : ℤ) :
    caTargetStage t x (2 * (x - 1) - (t : ℤ)) = t := by
  by_cases ht : t = 0
  · subst ht; have h1 : (2 * (x - 1) - ((0 : ℕ) : ℤ) - (2 * x - (0 : ℕ) - 1)) = -1 := by omega
    rw [caTargetStage_eq_ite (by rw [h1]; decide)]
    exact ite_eq_left_iff.mpr fun h ↦ absurd ⟨x - 1, by ring⟩ h
  · have h1 : (2 * (x - 1) - (t : ℤ) - (2 * x - t - 1)) = -1 := by omega
    rw [caTargetStage_eq_sub (by rw [h1]; simp; omega), h1]; simp

private lemma validProfile_caTargetProfile (t : ℕ) (x : ℤ) :
    ValidProfile (caTargetProfile t x) := by
  refine ⟨fun p ↦ ?_, ?_⟩
  · rw [caStage_caTargetProfile, caStage_caTargetProfile]
    set q : ℤ := 2 * x - (t : ℤ) - 1
    set d₁ : ℕ := Int.natAbs (p - q); set d₂ : ℕ := Int.natAbs (p + 1 - q)
    have hdiff : d₂ = d₁ + 1 ∨ d₁ = d₂ + 1 := by
      rcases Int.natAbs_eq (p - q) with h1 | h1 <;>
        rcases Int.natAbs_eq (p + 1 - q) with h2 | h2 <;> omega
    by_cases hle1 : t + 1 ≤ d₁ <;> by_cases hle2 : t + 1 ≤ d₂
    · rw [caTargetStage_eq_ite hle1, caTargetStage_eq_ite hle2]
      simp only [even_add_one_iff]; split_ifs <;> omega
    · have hb : caTargetStage t x (p + 1) = 1 := by
        rw [caTargetStage_eq_sub (Nat.lt_of_not_ge hle2)]; omega
      have hpar := caTargetStage_parity t x (p + 1); rw [hb, Nat.cast_one, Int.even_iff] at hpar
      have hep : Even p := by rw [Int.even_iff]; omega
      rw [caTargetStage_eq_ite hle1, hb, ite_eq_left_iff.mpr fun h ↦ absurd hep h]; exact Or.inl rfl
    · have ha : caTargetStage t x p = 1 := by
        rw [caTargetStage_eq_sub (Nat.lt_of_not_ge hle1)]; omega
      have hpar := caTargetStage_parity t x p; rw [ha, Nat.cast_one, Int.even_iff] at hpar
      have hep1 : Even (p + 1) := by rw [Int.even_iff]; omega
      rw [caTargetStage_eq_ite hle2, ha, ite_eq_left_iff.mpr fun h ↦ absurd hep1 h]
      exact Or.inr rfl
    · rw [caTargetStage_eq_sub (Nat.lt_of_not_ge hle1),
        caTargetStage_eq_sub (Nat.lt_of_not_ge hle2)]; omega
  · let q : ℤ := 2 * x - (t : ℤ) - 1
    refine (Set.finite_Icc (q - t) (q + t)).subset fun p hp ↦ ?_
    have hgt1 : 1 < caTargetStage t x p := by dsimp [caTargetProfile] at hp; omega
    have hlt : Int.natAbs (p - q) < t + 1 := by
      by_contra hle; rw [caTargetStage_eq_ite (Nat.le_of_not_lt hle)] at hgt1
      split_ifs at hgt1 <;> omega
    exact ⟨by omega, by omega⟩

/-- Main Theorem 4.1 (`\label{thm:Simulation of synchronous cellular automata}`, `main.tex`
lines 1887–1894): soundness of left/right state components at stage `t` and joint reachability. -/
theorem caSim_theorem {SigmaCA : Type*} (f : SigmaCA → SigmaCA → SigmaCA)
    (σ₀ : ℤ → SigmaCA) (t : ℕ) (x : ℤ) :
    (∀ H ∈ spaceTimeDiagram (psNbhdScheme (CAState SigmaCA)) (caSimLocalRule f) (caSimInit σ₀),
      (⟨((t / 2 : ℕ) : ℤ), 2 * x - t⟩ ∈ H.verts →
        (∀ e ∈ H.edges, e.2 ≠ ⟨⟨((t / 2 : ℕ) : ℤ), 2 * x - t⟩, .l⟩) →
        ∃ r : Option SigmaCA, H.state ⟨((t / 2 : ℕ) : ℤ), 2 * x - t⟩ =
          some (some (caSpaceTimeDiagram (radiusHalfCA f) σ₀ t x), r)) ∧
      (⟨((t / 2 : ℕ) : ℤ), 2 * (x - 1) - t⟩ ∈ H.verts →
        (∀ e ∈ H.edges, e.2 ≠ ⟨⟨((t / 2 : ℕ) : ℤ), 2 * (x - 1) - t⟩, .r⟩) →
        ∃ l : Option SigmaCA, H.state ⟨((t / 2 : ℕ) : ℤ), 2 * (x - 1) - t⟩ =
          some (l, some (caSpaceTimeDiagram (radiusHalfCA f) σ₀ t x)))) ∧
    (∃ H ∈ spaceTimeDiagram (psNbhdScheme (CAState SigmaCA)) (caSimLocalRule f) (caSimInit σ₀),
      ⟨((t / 2 : ℕ) : ℤ), 2 * x - t⟩ ∈ H.verts ∧
      (∀ e ∈ H.edges, e.2 ≠ ⟨⟨((t / 2 : ℕ) : ℤ), 2 * x - t⟩, .l⟩) ∧
      ⟨((t / 2 : ℕ) : ℤ), 2 * (x - 1) - t⟩ ∈ H.verts ∧
      (∀ e ∈ H.edges, e.2 ≠ ⟨⟨((t / 2 : ℕ) : ℤ), 2 * (x - 1) - t⟩, .r⟩)) := by
  refine ⟨fun H hH ↦ ?_, ?_⟩
  · obtain ⟨k, hk, hInv⟩ := caInv_sound f σ₀ hH; rcases hInv with ⟨_, hBord, hInt, hEdg, hSt⟩
    have hV : ∀ {p : ℤ}, (⟨((t / 2 : ℕ) : ℤ), p⟩ : Name ℤ) ∈ H.verts →
        Even (p + (t : ℤ)) → k p = t / 2 ∧ caStage (k p) p = t := fun {p} hpV hpar ↦ by
      have hpI : (⟨((t / 2 : ℕ) : ℤ), p⟩ : Name ℤ) ∈ H.internal := by
        rw [H.mem_verts_iff, hBord] at hpV; exact hpV.resolve_right (Set.notMem_empty _)
      rw [hInt] at hpI; obtain ⟨q, hq⟩ := hpI; have : q = p := (congrArg Name.pos hq).symm; subst q
      have hk_eq : k p = t / 2 := by have ht := congrArg Name.time hq; dsimp at ht; omega
      exact ⟨hk_eq, (caStage_eq_iff hpar).mpr hk_eq⟩
    refine ⟨fun huV hnoL ↦ ?_, fun hvV hnoR ↦ ?_⟩
    · obtain ⟨hk_eq, hs_eq⟩ := hV huV (by rw [Int.even_iff]; omega)
      have hleft : caStage (k (2 * x - t - 1)) (2 * x - t - 1) = t + 1 := by
        rcases hk.1 (2 * x - t - 1) with h | h <;>
          rw [show 2 * x - t - 1 + 1 = 2 * x - t by omega] at h
        · exfalso; exact hnoL _ ((hEdg _).mpr ⟨2 * x - t - 1, by
            rw [show 2 * x - t - 1 + 1 = 2 * x - t by omega,
              ite_eq_left_iff.mpr fun hc ↦ absurd h hc, hk_eq]⟩) rfl
        · rwa [hs_eq] at h
      have hst := hSt (2 * x - t); dsimp only at hst
      rw [hs_eq, ite_eq_left_iff.mpr fun h ↦ absurd hleft h, hk_eq,
        show (2 * x - (t : ℤ) + (t : ℤ)) / 2 = x by omega] at hst; exact ⟨_, hst⟩
    · obtain ⟨hk_eq, hs_eq⟩ := hV hvV (by rw [Int.even_iff]; omega)
      have hright : caStage (k (2 * (x - 1) - t + 1)) (2 * (x - 1) - t + 1) = t + 1 := by
        rcases hk.1 (2 * (x - 1) - t) with h | h
        · rwa [hs_eq] at h
        · exfalso; have hnot : ¬ caStage (k (2 * (x - 1) - t + 1)) (2 * (x - 1) - t + 1) =
              caStage (k (2 * (x - 1) - t)) (2 * (x - 1) - t) + 1 := by omega
          exact hnoR _ ((hEdg _).mpr ⟨2 * (x - 1) - t, by
            rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc hnot, hk_eq]⟩) rfl
      have hst := hSt (2 * (x - 1) - t); dsimp only at hst
      rw [hs_eq, ite_eq_left_iff.mpr fun h ↦ absurd hright h, hk_eq,
        show (2 * (x - 1) - (t : ℤ) + (t : ℤ)) / 2 + 1 = x by omega] at hst; exact ⟨_, hst⟩
  · obtain ⟨ω, hω, hInv⟩ := caInv_reachable f σ₀ (validProfile_caTargetProfile t x)
    refine ⟨actSeq (caSimLocalRule f) ω (caSimInit σ₀),
      mem_spaceTimeDiagram_iff.mpr ⟨ω, hω, rfl⟩, ?_, ?_, ?_, ?_⟩
    · have hkR : caTargetProfile t x (2 * x - t) = t / 2 := (caStage_eq_iff
        (by rw [Int.even_iff]; omega)).mp
          ((caStage_caTargetProfile ..).trans (caTargetStage_at_right t x))
      exact (actSeq (caSimLocalRule f) ω (caSimInit σ₀)).mem_verts_iff.mpr
        (Or.inl (hInv.2.2.1 ▸ ⟨2 * x - t, by rw [hkR]⟩))
    · intro e he he2; obtain ⟨p, hp⟩ := (hInv.2.2.2.1 e).mp he; split_ifs at hp with hcond
      · have hp1 : p + 1 = 2 * x - t := by
          have := congrArg (·.2.vertex.pos) hp; rw [he2] at this; exact this.symm
        have : p = 2 * x - t - 1 := by omega
        subst p; rw [show 2 * x - (t : ℤ) - 1 + 1 = 2 * x - t by omega, caStage_caTargetProfile,
          caStage_caTargetProfile, caTargetStage_at_right, caTargetStage_at_q] at hcond; omega
      · have hport := congrArg (·.2.port) hp; rw [he2] at hport; cases hport
    · have hkL : caTargetProfile t x (2 * (x - 1) - t) = t / 2 := (caStage_eq_iff
        (by rw [Int.even_iff]; omega)).mp
          ((caStage_caTargetProfile ..).trans (caTargetStage_at_left t x))
      exact (actSeq (caSimLocalRule f) ω (caSimInit σ₀)).mem_verts_iff.mpr
        (Or.inl (hInv.2.2.1 ▸ ⟨2 * (x - 1) - t, by rw [hkL]⟩))
    · intro e he he2; obtain ⟨p, hp⟩ := (hInv.2.2.2.1 e).mp he; split_ifs at hp with hcond
      · have hport := congrArg (·.2.port) hp; rw [he2] at hport; cases hport
      · have hp0 : p = 2 * (x - 1) - t := by
          have := congrArg (·.2.vertex.pos) hp; rw [he2] at this; exact this.symm
        subst p; rw [show 2 * (x - 1) - (t : ℤ) + 1 = 2 * x - (t : ℤ) - 1 by omega,
          caStage_caTargetProfile, caStage_caTargetProfile, caTargetStage_at_left,
          caTargetStage_at_q] at hcond; exact hcond rfl

/-! ### 7. Concrete Non-Vacuity Finite Trace on `Bool` -/

/-- Concrete `Bool` initial configuration `boolSeed i = decide (i = 1)` for non-vacuity tracing. -/
def boolSeed (i : ℤ) : Bool := decide (i = 1)

/-- Single-step disk execution of `caSimLocalRule xor` at `0` on `caSimInit boolSeed`. -/
theorem boolXor_disk_step :
    let G0 := caSimInit boolSeed; let G1 := caSimLocalRule xor 0 G0
    G0 ∈ (psNbhdScheme (CAState Bool)).dom 0 ∧ G1.state ⟨1, 0⟩ = some (none, none) ∧
      G1.state ⟨0, -1⟩ = some (none, some true) ∧ G1.state ⟨0, 1⟩ = some (some true, none) := by
  have huP : (⟨0, 0⟩ : Name ℤ) ∈ (caSimInit boolSeed).past := by simp [Even.zero]
  have hel : (⟨⟨0, 0⟩, .l⟩, ⟨⟨0, -1⟩, .r⟩) ∈ (caSimInit boolSeed).edges := by
    rw [caSimInit_edges]; exact ⟨-1, by simp⟩
  have her : (⟨⟨0, 0⟩, .r⟩, ⟨⟨0, 1⟩, .l⟩) ∈ (caSimInit boolSeed).edges := by
    rw [caSimInit_edges]; exact ⟨0, by simp⟩
  have hsu : (caSimInit boolSeed).state ⟨0, 0⟩ = some (some false, some true) := by simp [boolSeed]
  obtain ⟨_, _, _, hs1, hs2, hs3⟩ := caSimLocalRule_apply_disk xor
    (caSimInit_mem_psClosedFamily boolSeed) huP rfl (by simp) (by simp) hel her hsu
    (sv := (none, none)) (sw := (none, none)) (by simp) (by simp)
  exact ⟨mem_psNbhdScheme_dom_iff.mpr (mem_psNbhdDom_iff.mpr ⟨caSimInit_mem_psClosedFamily boolSeed,
    ⟨0, 0⟩, ⟨0, -1⟩, ⟨0, 1⟩, huP, rfl, by simp, by simp, hel, her⟩), hs1, hs2, hs3⟩

/-- Concrete three-step finite trace `[-1, -2, 0]` on `caSimInit boolSeed` under `caSimLocalRule
xor`, witnessing Theorem 4.1 at `t = 2, x = 1`. -/
theorem boolXor_trace_theorem :
    let G0 := caSimInit boolSeed; let H := actSeq (caSimLocalRule xor) [-1, -2, 0] G0
    ValidSeq (psNbhdScheme (CAState Bool)) (caSimLocalRule xor) G0 [-1, -2, 0] ∧
      H ∈ spaceTimeDiagram (psNbhdScheme (CAState Bool)) (caSimLocalRule xor) G0 ∧
      caSpaceTimeDiagram (radiusHalfCA xor) boolSeed 2 1 = true ∧
      H.state ⟨1, 0⟩ = some (some true, none) ∧ H.state ⟨1, -2⟩ = some (none, some true) := by
  have hval2 : caSpaceTimeDiagram (radiusHalfCA xor) boolSeed 2 1 = true := by
    rw [caSpaceTimeDiagram_radiusHalfCA_succ, caSpaceTimeDiagram_radiusHalfCA_succ]; simp [boolSeed]
  let k0 : ℤ → ℕ := fun _ ↦ 0; let k1 := Function.update k0 0 (k0 0 + 1)
  let k2 := Function.update k1 (-2) (k1 (-2) + 1); let k3 := Function.update k2 (-1) (k2 (-1) + 1)
  have h0 : CAInv xor boolSeed k0 (caSimInit boolSeed) := caInv_init xor boolSeed
  obtain ⟨hdom1, h1⟩ := caInv_step xor boolSeed h0 (p₀ := 0) (by decide) (by decide)
  change CAInv xor boolSeed k1 _ at h1
  obtain ⟨hdom2, h2⟩ := caInv_step xor boolSeed h1 (p₀ := -2) (by decide) (by decide)
  change CAInv xor boolSeed k2 _ at h2
  obtain ⟨hdom3, h3⟩ := caInv_step xor boolSeed h2 (p₀ := -1) (by decide) (by decide)
  change CAInv xor boolSeed k3 _ at h3
  have hvalid : ValidSeq (psNbhdScheme (CAState Bool)) (caSimLocalRule xor)
      (caSimInit boolSeed) [-1, -2, 0] := validSeq_cons_iff.mpr ⟨validSeq_cons_iff.mpr
        ⟨validSeq_singleton_iff.mpr hdom1, by rw [actSeq_singleton]; exact hdom2⟩,
        by rw [actSeq_cons, actSeq_singleton]; exact hdom3⟩
  refine ⟨hvalid, actSeq_mem_spaceTimeDiagram hvalid, hval2, ?_, ?_⟩
  · rw [actSeq_cons, actSeq_cons, actSeq_singleton]; have h := h3.2.2.2.2 0; dsimp only at h
    have ⟨hk0, hkm1, hk1⟩ : k3 0 = 1 ∧ k3 (0 - 1) = 1 ∧ k3 (0 + 1) = 0 := by decide
    rw [hk0, hkm1, hk1] at h; simpa [hval2] using h
  · rw [actSeq_cons, actSeq_cons, actSeq_singleton]; have h := h3.2.2.2.2 (-2); dsimp only at h
    have ⟨hkm2, hkm3, hkm1⟩ : k3 (-2) = 1 ∧ k3 (-2 - 1) = 0 ∧ k3 (-2 + 1) = 1 := by decide
    have hne : ¬ (caStage 0 (-2 - 1) = caStage 1 (-2) + 1) := by decide
    rw [hkm2, hkm3, hkm1, ite_eq_right_iff.mpr fun hc ↦ absurd hc hne] at h
    simpa [hval2] using h

end Papers.arxiv_2609_25188
