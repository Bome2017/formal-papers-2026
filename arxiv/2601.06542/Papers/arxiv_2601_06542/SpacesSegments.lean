module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Corentin Juvigny, Antonín Novák, Jan Mandík, Zdeněk Hanzálek, "Resource-constrained Project
Scheduling with Time-of-Use Energy Tariffs and Machine States: A Logic-based Benders Decomposition
Approach", arXiv:2601.06542, https://arxiv.org/abs/2601.06542. Original paper copyright (c) 2026
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2601_06542.Foundations

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Finset.Max
import Mathlib.Data.Set.Finite.Range
import Mathlib.Tactic.Ring

/-!
# SPACES Admissible Segments and Trajectory Splitting

Foundational SPACES precomputation definitions and trajectory-splitting lemmas supporting the
monolithic ILP, monolithic CP, and LBBD master formulations of Corentin Juvigny, Antonín Novák,
Jan Mandík, and Zdeněk Hanzálek (*Resource-constrained Project Scheduling with Time-of-Use Energy
Tariffs and Machine States: A Logic-based Benders Decomposition Approach*, Section 3,
`arXiv:2601.06542v2`):

1. **SPACES boundary-state segments (`spacesSegCost`)**: optimal transition segments between
   `(spacesStateAt h l, l)` and `(spacesStateAt h m, m)` with mandatory `startsOff` / `endsOff`
   conditions at `l = 0` and `m = h`, optimality attainment (`exists_spacesSeg_eq_cost`), and
   finiteness characterization (`spacesSegCost_ne_top_iff`).
2. **State-path endpoint transport & splitting**: endpoint-cast wrapper `statePathCast` plus exact
   trajectory splitting (`statePath_split_proc_exact`, `statePath_split_proc_next`) at
   `(.proc, .proc)` intervals and constant-processing trajectory synthesis (`makeProcPath`).

## Main declarations

- **Boundary states & segments**: `Papers.arxiv_2601_06542.spacesStateAt`,
  `Papers.arxiv_2601_06542.SpacesSegAdmissible`,
  `Papers.arxiv_2601_06542.finite_range_spacesSegCost`,
  `Papers.arxiv_2601_06542.spacesSegCost`, `Papers.arxiv_2601_06542.spacesSegCostReal`,
  `Papers.arxiv_2601_06542.spacesSegCost_le_energyCost`,
  `Papers.arxiv_2601_06542.exists_spacesSeg_eq_cost`,
  `Papers.arxiv_2601_06542.spacesSegCost_ne_top_iff`.
- **Trajectory synthesis & splitting**: `Papers.arxiv_2601_06542.statePathCast`,
  `Papers.arxiv_2601_06542.makeProcPath`,
  `Papers.arxiv_2601_06542.makeProcPath_transAt`,
  `Papers.arxiv_2601_06542.makeProcPath_energyCost`,
  `Papers.arxiv_2601_06542.statePath_split_proc_exact`,
  `Papers.arxiv_2601_06542.statePath_split_proc_next`.

## Source correspondence

Corresponds to the SPACES preprocessing description in
`main_arxiv.tex`, Section 3 (lines 373–395) and Section 4
(lines 639–644), plus `Online_supplement.tex`, Appendix B (lines 134–144).

## Source formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2601_06542

/-! ### 1. SPACES boundary states and admissible transition segment costs -/

section SpacesSegments

variable {Task Res : Type*}

/-- Boundary machine state at time boundary `idx` along a horizon `h`: `.off` at `idx = 0` or
`idx = h`, and `.proc` at every interior task boundary `0 < idx < h`. -/
def spacesStateAt (h idx : ℕ) : MachineState :=
  if idx = 0 ∨ idx = h then .off else .proc

lemma spacesStateAt_def (h idx : ℕ) :
    spacesStateAt h idx = (if idx = 0 ∨ idx = h then .off else .proc) := rfl

@[simp, grind =] lemma spacesStateAt_zero (h : ℕ) : spacesStateAt h 0 = .off := by
  simp [spacesStateAt]

@[simp, grind =] lemma spacesStateAt_horizon (h : ℕ) : spacesStateAt h h = .off := by
  simp [spacesStateAt]

lemma spacesStateAt_interior {h idx : ℕ} (h1 : 0 < idx) (h2 : idx < h) :
    spacesStateAt h idx = .proc := by
  simp [spacesStateAt, Nat.ne_of_gt h1, Nat.ne_of_lt h2]

/-- A `StatePath` from `(spacesStateAt h l, l)` to `(spacesStateAt h m, m)` is admissible for the
SPACES transition `(l, m)` (`l < m ≤ h`) if `l = 0 → p.startsOff` and `m = h → p.endsOff`. -/
def SpacesSegAdmissible (D : TransitionDiagram) (h l m : ℕ)
    (p : StatePath D (spacesStateAt h l) l (spacesStateAt h m) m) : Prop :=
  (l = 0 → p.startsOff) ∧ (m = h → p.endsOff)

lemma spacesSegAdmissible_def (D : TransitionDiagram) (h l m : ℕ)
    (p : StatePath D (spacesStateAt h l) l (spacesStateAt h m) m) :
    SpacesSegAdmissible D h l m p = ((l = 0 → p.startsOff) ∧ (m = h → p.endsOff)) := rfl

@[simp, grind =] lemma spacesSegAdmissible_iff {D : TransitionDiagram} {h l m : ℕ}
    {p : StatePath D (spacesStateAt h l) l (spacesStateAt h m) m} :
    SpacesSegAdmissible D h l m p ↔ (l = 0 → p.startsOff) ∧ (m = h → p.endsOff) := Iff.rfl

/-- Finiteness of the set of energy costs achieved by admissible SPACES segments between `l` and
`m`. -/
theorem finite_range_spacesSegCost (I : RCPSPTOUInstance Task Res) (l m : ℕ) :
    (Set.range (fun p : {q : StatePath I.diagram (spacesStateAt I.horizon l) l
        (spacesStateAt I.horizon m) m // SpacesSegAdmissible I.diagram I.horizon l m q} ↦
      p.1.energyCost I.energyCost)).Finite :=
  Set.finite_range _

/-- Optimal SPACES cost `c^*(l, m)` in `WithTop ℝ` over admissible segments spanning
`[l + 1, m]`, returning `⊤` when no admissible segment exists. -/
noncomputable def spacesSegCost (I : RCPSPTOUInstance Task Res) (l m : ℕ) : WithTop ℝ := by
  classical
  exact if h : Nonempty {q : StatePath I.diagram (spacesStateAt I.horizon l) l
      (spacesStateAt I.horizon m) m // SpacesSegAdmissible I.diagram I.horizon l m q} then
    (((finite_range_spacesSegCost I l m).toFinset.inf'
      ⟨h.some.1.energyCost I.energyCost,
        (Set.Finite.mem_toFinset (finite_range_spacesSegCost I l m)).mpr ⟨h.some, rfl⟩⟩
      (fun x : ℝ ↦ x) : ℝ) : WithTop ℝ)
  else ⊤

lemma spacesSegCost_def (I : RCPSPTOUInstance Task Res) (l m : ℕ) :
    spacesSegCost I l m =
      (by classical
        exact if h : Nonempty {q : StatePath I.diagram (spacesStateAt I.horizon l) l
            (spacesStateAt I.horizon m) m // SpacesSegAdmissible I.diagram I.horizon l m q} then
          (((finite_range_spacesSegCost I l m).toFinset.inf'
            ⟨h.some.1.energyCost I.energyCost,
              (Set.Finite.mem_toFinset (finite_range_spacesSegCost I l m)).mpr ⟨h.some, rfl⟩⟩
            (fun x : ℝ ↦ x) : ℝ) : WithTop ℝ)
        else ⊤) := rfl

/-- Real-valued optimal SPACES segment cost (defaulting to `0` if `spacesSegCost I l m = ⊤`). -/
noncomputable def spacesSegCostReal (I : RCPSPTOUInstance Task Res) (l m : ℕ) : ℝ :=
  match spacesSegCost I l m with
  | ⊤ => 0
  | (r : ℝ) => r

lemma spacesSegCostReal_def (I : RCPSPTOUInstance Task Res) (l m : ℕ) :
    spacesSegCostReal I l m =
      match spacesSegCost I l m with | ⊤ => 0 | (r : ℝ) => r := rfl

lemma spacesSegCostReal_coe {I : RCPSPTOUInstance Task Res} {l m : ℕ} {r : ℝ}
    (hr : spacesSegCost I l m = (r : WithTop ℝ)) : spacesSegCostReal I l m = r := by
  simp [spacesSegCostReal, hr]

/-- Every admissible SPACES segment has energy cost at least `spacesSegCost`. -/
theorem spacesSegCost_le_energyCost (I : RCPSPTOUInstance Task Res) {l m : ℕ}
    (p : StatePath I.diagram (spacesStateAt I.horizon l) l (spacesStateAt I.horizon m) m)
    (hp : SpacesSegAdmissible I.diagram I.horizon l m p) :
    spacesSegCost I l m ≤ (p.energyCost I.energyCost : WithTop ℝ) := by
  classical
  rw [spacesSegCost_def]
  split_ifs with hne
  · rw [WithTop.coe_le_coe]
    exact Finset.inf'_le (f := fun x : ℝ ↦ x)
      ((Set.Finite.mem_toFinset (finite_range_spacesSegCost I l m)).mpr ⟨⟨p, hp⟩, rfl⟩)
  · exact absurd ⟨⟨p, hp⟩⟩ hne

/-- Whenever an admissible SPACES segment exists between `l` and `m`, `spacesSegCost I l m ≠ ⊤`
and some optimal admissible segment attains `spacesSegCostReal I l m`. -/
theorem exists_spacesSeg_eq_cost (I : RCPSPTOUInstance Task Res) {l m : ℕ}
    (hne : ∃ p : StatePath I.diagram (spacesStateAt I.horizon l) l (spacesStateAt I.horizon m) m,
      SpacesSegAdmissible I.diagram I.horizon l m p) :
    spacesSegCost I l m ≠ ⊤ ∧
      ∃ p : StatePath I.diagram (spacesStateAt I.horizon l) l (spacesStateAt I.horizon m) m,
        SpacesSegAdmissible I.diagram I.horizon l m p ∧
        p.energyCost I.energyCost = spacesSegCostReal I l m ∧
        (p.energyCost I.energyCost : WithTop ℝ) = spacesSegCost I l m := by
  classical
  obtain ⟨p0, hp0⟩ := hne
  have hfin_ne : (finite_range_spacesSegCost I l m).toFinset.Nonempty :=
    ⟨p0.energyCost I.energyCost,
      (Set.Finite.mem_toFinset (finite_range_spacesSegCost I l m)).mpr ⟨⟨p0, hp0⟩, rfl⟩⟩
  obtain ⟨r, hr_mem, hr_eq⟩ := Finset.exists_mem_eq_inf' hfin_ne (fun x : ℝ ↦ x)
  obtain ⟨⟨p, hp⟩, hp_eq⟩ :=
    (Set.Finite.mem_toFinset (finite_range_spacesSegCost I l m)).mp hr_mem
  dsimp only at hp_eq
  have hseg : spacesSegCost I l m = (p.energyCost I.energyCost : WithTop ℝ) := by
    rw [spacesSegCost_def]
    split_ifs with hne'
    · rw [WithTop.coe_inj, hp_eq, ← hr_eq]
    · exact absurd ⟨⟨p, hp⟩⟩ hne'
  refine ⟨by rw [hseg]; exact WithTop.coe_ne_top, p, hp, ?_, hseg.symm⟩
  rw [spacesSegCostReal_coe hseg]

/-- Real-valued bound: every admissible SPACES segment has energy cost at least
`spacesSegCostReal I l m`. -/
theorem spacesSegCostReal_le_energyCost (I : RCPSPTOUInstance Task Res) {l m : ℕ}
    (p : StatePath I.diagram (spacesStateAt I.horizon l) l (spacesStateAt I.horizon m) m)
    (hp : SpacesSegAdmissible I.diagram I.horizon l m p) :
    spacesSegCostReal I l m ≤ p.energyCost I.energyCost := by
  obtain ⟨_, q, _, hq_real, hq_eq⟩ := exists_spacesSeg_eq_cost I ⟨p, hp⟩
  have hle := spacesSegCost_le_energyCost I p hp
  rw [← hq_eq, WithTop.coe_le_coe, hq_real] at hle
  exact hle

/-- `spacesSegCost I l m ≠ ⊤` iff an admissible SPACES segment exists between `l` and `m`. -/
theorem spacesSegCost_ne_top_iff (I : RCPSPTOUInstance Task Res) {l m : ℕ} :
    spacesSegCost I l m ≠ ⊤ ↔
      ∃ p : StatePath I.diagram (spacesStateAt I.horizon l) l (spacesStateAt I.horizon m) m,
        SpacesSegAdmissible I.diagram I.horizon l m p := by
  constructor
  · intro hne
    classical
    rw [spacesSegCost_def] at hne
    split_ifs at hne with h
    · obtain ⟨p, hp⟩ := h.some
      exact ⟨p, hp⟩
    · exact absurd rfl hne
  · intro hne
    exact (exists_spacesSeg_eq_cost I hne).1

end SpacesSegments

/-! ### 2. Endpoint transport, constant-processing paths, and trajectory splitting -/

section TrajectoryOps

/-- Transport a `StatePath` along endpoint state equalities `hs₁ : s₁ = s₁'` and
`hs₂ : s₂ = s₂'`. -/
def statePathCast {D : TransitionDiagram} {s₁ s₁' s₂ s₂' : MachineState} {t₁ t₂ : ℕ}
    (hs₁ : s₁ = s₁') (hs₂ : s₂ = s₂') (p : StatePath D s₁ t₁ s₂ t₂) :
    StatePath D s₁' t₁ s₂' t₂ :=
  hs₁ ▸ hs₂ ▸ p

@[simp] lemma statePathCast_transAt {D : TransitionDiagram} {s₁ s₁' s₂ s₂' : MachineState}
    {t₁ t₂ : ℕ} (hs₁ : s₁ = s₁') (hs₂ : s₂ = s₂') (p : StatePath D s₁ t₁ s₂ t₂) (i : ℕ) :
    (statePathCast hs₁ hs₂ p).transAt i = p.transAt i := by
  subst hs₁ hs₂; rfl

@[simp] lemma statePathCast_energyCost {D : TransitionDiagram} (c : ℕ → ℝ)
    {s₁ s₁' s₂ s₂' : MachineState} {t₁ t₂ : ℕ} (hs₁ : s₁ = s₁') (hs₂ : s₂ = s₂')
    (p : StatePath D s₁ t₁ s₂ t₂) :
    (statePathCast hs₁ hs₂ p).energyCost c = p.energyCost c := by
  subst hs₁ hs₂; rfl

lemma statePathCast_startsOff {D : TransitionDiagram} {s₁ s₁' s₂ s₂' : MachineState}
    {t₁ t₂ : ℕ} (hs₁ : s₁ = s₁') (hs₂ : s₂ = s₂') (p : StatePath D s₁ t₁ s₂ t₂) :
    (statePathCast hs₁ hs₂ p).startsOff ↔ p.startsOff := by
  subst hs₁ hs₂; rfl

lemma statePathCast_endsOff {D : TransitionDiagram} {s₁ s₁' s₂ s₂' : MachineState}
    {t₁ t₂ : ℕ} (hs₁ : s₁ = s₁') (hs₂ : s₂ = s₂') (p : StatePath D s₁ t₁ s₂ t₂) :
    (statePathCast hs₁ hs₂ p).endsOff ↔ p.endsOff := by
  subst hs₁ hs₂; rfl

lemma statePathCast_isProcInterval {D : TransitionDiagram} {s₁ s₁' s₂ s₂' : MachineState}
    {t₁ t₂ : ℕ} (hs₁ : s₁ = s₁') (hs₂ : s₂ = s₂') (p : StatePath D s₁ t₁ s₂ t₂) (i : ℕ) :
    (statePathCast hs₁ hs₂ p).isProcInterval i ↔ p.isProcInterval i := by
  subst hs₁ hs₂; rfl

/-- Constant-processing trajectory of duration `d` starting in `.proc` at time `t`. -/
def makeProcPath (D : TransitionDiagram) (hproc : D.transTime .proc .proc = (1 : ℕ)) :
    ∀ (t d : ℕ), StatePath D .proc t .proc (t + d)
  | t, 0 => StatePath.nil .proc t
  | t, d + 1 => (makeProcPath D hproc t d).cons (s₃ := .proc) 1 hproc

/-- Every interval `i ∈ Finset.Icc (t + 1) (t + d)` of `makeProcPath D hproc t d` has transition
`(.proc, .proc)`. -/
theorem makeProcPath_transAt (D : TransitionDiagram)
    (hproc : D.transTime .proc .proc = (1 : ℕ)) (t d i : ℕ)
    (hi1 : t + 1 ≤ i) (hi2 : i ≤ t + d) :
    (makeProcPath D hproc t d).transAt i = (.proc, .proc) := by
  induction d generalizing i with
  | zero => omega
  | succ d ih =>
    by_cases hlast : i = t + d + 1
    · subst hlast
      dsimp only [makeProcPath]
      exact StatePath.transAt_cons_of_mem _ hproc le_rfl le_rfl
    · have hi2' : i ≤ t + d := by omega
      dsimp only [makeProcPath]
      rw [StatePath.transAt_cons_of_le _ hproc hi2']
      exact ih i hi1 hi2'

/-- Total TOU energy cost of `makeProcPath D hproc t d`. -/
theorem makeProcPath_energyCost (D : TransitionDiagram)
    (hproc : D.transTime .proc .proc = (1 : ℕ)) (c : ℕ → ℝ) (t d : ℕ) :
    (makeProcPath D hproc t d).energyCost c =
      ∑ i ∈ Finset.Icc (t + 1) (t + d), c i * (D.procPower : ℝ) := by
  induction d with
  | zero => simp [makeProcPath]
  | succ d ih =>
    dsimp only [makeProcPath]
    rw [StatePath.energyCost_cons, ih]
    have hpart : Finset.Icc (t + 1) (t + (d + 1)) =
        insert (t + d + 1) (Finset.Icc (t + 1) (t + d)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : t + d + 1 ∉ Finset.Icc (t + 1) (t + d) := by
      simp only [Finset.mem_Icc]; omega
    rw [hpart, Finset.sum_insert hnot]
    have hicc : Finset.Icc (t + d + 1) (t + d + 1) = {t + d + 1} := Finset.Icc_self _
    rw [hicc, Finset.sum_singleton, TransitionDiagram.procPower_def]
    ring

/-- Split a `StatePath` at an endpoint `t` (`t₁ < t ≤ t₂`) whose interval `t` is traversed in
`(.proc, .proc)`. -/
theorem statePath_split_proc_exact {D : TransitionDiagram}
    (hproc : D.transTime .proc .proc = (1 : ℕ)) :
    ∀ {s₁ : MachineState} {t₁ : ℕ} {s₂ : MachineState} {t₂ : ℕ}
      (p : StatePath D s₁ t₁ s₂ t₂) (t : ℕ), t₁ < t → t ≤ t₂ →
      p.transAt t = (.proc, .proc) →
      ∃ (pL : StatePath D s₁ t₁ .proc t) (pR : StatePath D .proc t s₂ t₂),
        (∀ c, p.energyCost c = pL.energyCost c + pR.energyCost c) ∧
        (∀ i ≤ t, pL.transAt i = p.transAt i) ∧
        (∀ i, t + 1 ≤ i → i ≤ t₂ → pR.transAt i = p.transAt i)
  | _, _, _, _, .nil _ _, _, ht1, ht2, _ => by omega
  | s₁, t₁, s'', _, @StatePath.cons _ _ _ s' t' _ p' d hd, t, ht1, ht2, htr => by
    have hdpos := D.transTime_pos s' s'' d hd
    have hle' := p'.le_end
    by_cases hgt : t' < t
    · have htr' : (p'.cons d hd).transAt t = (s', s'') :=
        StatePath.transAt_cons_of_mem p' hd (by omega) ht2
      rw [htr'] at htr
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp htr
      obtain rfl : d = 1 := WithTop.coe_inj.mp (hd.symm.trans hproc)
      have hteq : t = t' + 1 := by omega
      subst hteq
      refine ⟨p'.cons 1 hproc, StatePath.nil .proc (t' + 1),
        fun c ↦ by simp, fun i _ ↦ rfl, fun i hi1 hi2 ↦ by omega⟩
    · have hle_t : t ≤ t' := by omega
      have htr_p' : p'.transAt t = (.proc, .proc) := by
        simpa [StatePath.transAt_cons_of_le p' hd hle_t] using htr
      obtain ⟨pL', pR', hcost, htrL, htrR⟩ :=
        statePath_split_proc_exact hproc p' t ht1 hle_t htr_p'
      refine ⟨pL', pR'.cons d hd, ?_, ?_, ?_⟩
      · intro c; simp only [StatePath.energyCost_cons, hcost c]; ring
      · intro i hi
        rw [htrL i hi, StatePath.transAt_cons_of_le p' hd (hi.trans hle_t)]
      · intro i hi1 hi2
        by_cases hit' : i ≤ t'
        · rw [StatePath.transAt_cons_of_le pR' hd hit',
            StatePath.transAt_cons_of_le p' hd hit', htrR i hi1 hit']
        · rw [StatePath.transAt_cons_of_mem pR' hd (by omega) hi2,
            StatePath.transAt_cons_of_mem p' hd (by omega) hi2]

/-- Split a `StatePath` at `t` (`t₁ ≤ t < t₂`) when the next interval `t + 1` is traversed in
`(.proc, .proc)`. -/
theorem statePath_split_proc_next {D : TransitionDiagram}
    (hproc : D.transTime .proc .proc = (1 : ℕ)) :
    ∀ {s₁ : MachineState} {t₁ : ℕ} {s₂ : MachineState} {t₂ : ℕ}
      (p : StatePath D s₁ t₁ s₂ t₂) (t : ℕ), t₁ ≤ t → t < t₂ →
      p.transAt (t + 1) = (.proc, .proc) →
      ∃ (pL : StatePath D s₁ t₁ .proc t) (pR : StatePath D .proc t s₂ t₂),
        (∀ c, p.energyCost c = pL.energyCost c + pR.energyCost c) ∧
        (∀ i ≤ t, pL.transAt i = p.transAt i) ∧
        (∀ i, t + 1 ≤ i → i ≤ t₂ → pR.transAt i = p.transAt i)
  | _, _, _, _, .nil _ _, _, ht1, ht2, _ => by omega
  | s₁, t₁, s'', _, @StatePath.cons _ _ _ s' t' _ p' d hd, t, ht1, ht2, htr => by
    have hdpos := D.transTime_pos s' s'' d hd
    have hle' := p'.le_end
    by_cases hwin : t' ≤ t
    · have htr' : (p'.cons d hd).transAt (t + 1) = (s', s'') :=
        StatePath.transAt_cons_of_mem p' hd (by omega) ht2
      rw [htr'] at htr
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp htr
      obtain rfl : d = 1 := WithTop.coe_inj.mp (hd.symm.trans hproc)
      have hteq : t = t' := by omega
      subst hteq
      refine ⟨p', (StatePath.nil .proc t).cons 1 hproc,
        fun c ↦ by simp, fun i hi ↦ (StatePath.transAt_cons_of_le p' hproc hi).symm,
        fun i hi1 hi2 ↦ by
          have hieq : i = t + 1 := by omega
          subst hieq
          rw [StatePath.transAt_cons_of_mem (StatePath.nil .proc t) hproc le_rfl le_rfl,
            StatePath.transAt_cons_of_mem p' hproc le_rfl le_rfl]⟩
    · have hlt_t' : t + 1 ≤ t' := by omega
      have htr_p' : p'.transAt (t + 1) = (.proc, .proc) := by
        simpa [StatePath.transAt_cons_of_le p' hd hlt_t'] using htr
      obtain ⟨pL', pR', hcost, htrL, htrR⟩ :=
        statePath_split_proc_next hproc p' t ht1 (by omega) htr_p'
      refine ⟨pL', pR'.cons d hd, ?_, ?_, ?_⟩
      · intro c; simp only [StatePath.energyCost_cons, hcost c]; ring
      · intro i hi
        rw [htrL i hi, StatePath.transAt_cons_of_le p' hd (hi.trans (by omega))]
      · intro i hi1 hi2
        by_cases hit' : i ≤ t'
        · rw [StatePath.transAt_cons_of_le pR' hd hit',
            StatePath.transAt_cons_of_le p' hd hit', htrR i hi1 hit']
        · rw [StatePath.transAt_cons_of_mem pR' hd (by omega) hi2,
            StatePath.transAt_cons_of_mem p' hd (by omega) hi2]

end TrajectoryOps

end Papers.arxiv_2601_06542
