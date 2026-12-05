module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evgeny Skvortsov, Yilin Xia, Ojaswa Garg,
   Shawn Bowers, Bertram Ludäscher, "Diamonds Are Forever: Stabilization Semantics for
   Unrestricted Aggregation and Recursion in Logica", arXiv:2606.02926,
   https://arxiv.org/abs/2606.02926. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2606_02926.Interpretations

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Topology.Compactness.Compact

/-!
# Literal Separate-Predicate Sine/Cosine Program (`thm:sincos`): Witness and Disproof

This module analyzes the literal separate-predicate sine/cosine Logica program of
Skvortsov et al., *Diamonds Are Forever: Stabilization Semantics for Unrestricted Aggregation
and Recursion in Logica* (`arXiv:2606.02926`, `main.tex:257-261, 693-705`), under standard Lean
axioms.

## Main definitions

- `SinCosAtom`, `SCOutputAtom`, `scOutputProj`, `scOutputEmbed`, `sinCosTarget`,
  `sincosSeparateNMFS`: the literal separate-predicate Euler program (`main.tex:257-261`) under
  Definition `def:logica-system`.

## Main results

- `sincos_separate_reaches_euler_grid`: faithfulness and non-vacuity witness showing
  `sincosSeparateNMFS` reaches the exact Euler grid on `{0, 1/L₀, ..., K/L₀}` for every `L₀ ≥ 1`.
- `sincos_separate_not_omegaLimit`: disproof of literal Theorem `thm:sincos` under per-predicate
  snapshot semantics (`def:logica-system`), even projected strictly onto `(S, C)`.
-/

public section

namespace Papers.arxiv_2606_02926

/-! ### 1. Literal Separate-Predicate Program (`main.tex:257-261`, `693-705`) -/

section SinCosSeparate

/-- Ground atoms for the literal separate-predicate sine/cosine Logica program
(`main.tex:257-261`): `L(n)`, `Infinitesimal(dt)`, `S(t) = s`, and `C(t) = c`. -/
inductive SinCosAtom where
  /-- Counter `L() = n`. -/
  | counter (n : ℕ)
  /-- Step size `Infinitesimal() = dt`. -/
  | inf (dt : ℝ)
  /-- Sine table entry `S(t) = s`. -/
  | sinA (t s : ℝ)
  /-- Cosine table entry `C(t) = c`. -/
  | cosA (t c : ℝ)

/-- Output atoms belonging to predicates `S` or `C` (`main.tex:693-695`). -/
inductive SCOutputAtom where
  /-- Sine output atom `S(t) = s`. -/
  | sinA (t s : ℝ)
  /-- Cosine output atom `C(t) = c`. -/
  | cosA (t c : ℝ)

/-- Projection of a `SinCosAtom` state onto the `(S, C)` output predicates. -/
def scOutputProj (T : Set SinCosAtom) : Set SCOutputAtom :=
  {a | match a with
    | .sinA t s => SinCosAtom.sinA t s ∈ T
    | .cosA t c => SinCosAtom.cosA t c ∈ T}

/-- Euclidean Herbrand embedding of `(S, C)` output atoms into `ℝ³` (`def:hausdorff`):
`S(t, s) ↦ (0, t, s)` and `C(t, c) ↦ (1, t, c)`. -/
noncomputable def scOutputEmbed : SCOutputAtom → EuclideanSpace ℝ (Fin 3)
  | .sinA t s => WithLp.toLp 2 ![0, t, s]
  | .cosA t c => WithLp.toLp 2 ![1, t, c]

/-- `scOutputEmbed` is injective. -/
theorem scOutputEmbed_injective : Function.Injective scOutputEmbed := by
  intro a₁ a₂ h
  have h0 : (scOutputEmbed a₁).ofLp 0 = (scOutputEmbed a₂).ofLp 0 :=
    congrFun (congrArg WithLp.ofLp h) 0
  have h1 : (scOutputEmbed a₁).ofLp 1 = (scOutputEmbed a₂).ofLp 1 :=
    congrFun (congrArg WithLp.ofLp h) 1
  have h2 : (scOutputEmbed a₁).ofLp 2 = (scOutputEmbed a₂).ofLp 2 :=
    congrFun (congrArg WithLp.ofLp h) 2
  cases a₁ <;> cases a₂ <;>
    simp only [scOutputEmbed, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at h0 h1 h2
  · exact congrArg₂ SCOutputAtom.sinA h1 h2
  · norm_num at h0
  · norm_num at h0
  · exact congrArg₂ SCOutputAtom.cosA h1 h2

/-- Target set `{S(t, sin t) | t ∈ [0, 2π]} ∪ {C(t, cos t) | t ∈ [0, 2π]}` (`thm:sincos`). -/
noncomputable def sinCosTarget : Set SCOutputAtom :=
  (fun t ↦ SCOutputAtom.sinA t (Real.sin t)) '' Set.Icc 0 (2 * Real.pi) ∪
    (fun t ↦ SCOutputAtom.cosA t (Real.cos t)) '' Set.Icc 0 (2 * Real.pi)

/-- `sinCosTarget` has compact image under `scOutputEmbed`. -/
theorem sinCosTarget_mem_compactStates : sinCosTarget ∈ CompactStates scOutputEmbed := by
  rw [mem_compactStates_iff]
  have hIcc : IsCompact (Set.Icc (0 : ℝ) (2 * Real.pi)) := isCompact_Icc
  have hcontS : Continuous fun t : ℝ ↦ scOutputEmbed (.sinA t (Real.sin t)) := by
    have hpi : Continuous fun t : ℝ ↦ (![0, t, Real.sin t] : Fin 3 → ℝ) := by
      refine continuous_pi fun i ↦ ?_
      fin_cases i
      · exact continuous_const
      · exact continuous_id
      · exact Real.continuous_sin
    exact (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).comp hpi
  have hcontC : Continuous fun t : ℝ ↦ scOutputEmbed (.cosA t (Real.cos t)) := by
    have hpi : Continuous fun t : ℝ ↦ (![1, t, Real.cos t] : Fin 3 → ℝ) := by
      refine continuous_pi fun i ↦ ?_
      fin_cases i
      · exact continuous_const
      · exact continuous_id
      · exact Real.continuous_cos
    exact (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).comp hpi
  rw [sinCosTarget, Set.image_union, ← Set.image_comp, ← Set.image_comp]
  exact (hIcc.image hcontS).union (hIcc.image hcontC)

/-- Rewrite rule `w_L` of the separate-predicate sine/cosine program (`main.tex:249-250`). -/
noncomputable def scRewriteL (T : Set SinCosAtom) : Set SinCosAtom := by
  classical
  exact {a ∈ T | ∀ n, a ≠ .counter n} ∪
    if ∃ n, SinCosAtom.counter n ∈ T then {a | ∃ n, SinCosAtom.counter n ∈ T ∧ a = .counter (n + 1)}
    else {.counter 1}

/-- Rewrite rule `w_Infinitesimal` (`main.tex:257`): `Infinitesimal() = 1 / L()`. -/
def scRewriteInf (T : Set SinCosAtom) : Set SinCosAtom :=
  {a ∈ T | ∀ dt, a ≠ .inf dt} ∪
    {a | ∃ n : ℕ, SinCosAtom.counter n ∈ T ∧ a = .inf (1 / (n : ℝ))}

/-- Rewrite rule `w_S` (`main.tex:259-260`, restricted to `t ≤ 2π`):
`S(0) = 0; S(t + dt) = S(t) + C(t) * dt :- dt = Infinitesimal()`. -/
def scRewriteS (T : Set SinCosAtom) : Set SinCosAtom :=
  {a ∈ T | ∀ t s, a ≠ .sinA t s} ∪
    {.sinA 0 0} ∪
    {a | ∃ t s c dt, SinCosAtom.sinA t s ∈ T ∧ SinCosAtom.cosA t c ∈ T ∧
      SinCosAtom.inf dt ∈ T ∧ t + dt ≤ 2 * Real.pi ∧ a = .sinA (t + dt) (s + c * dt)}

/-- Rewrite rule `w_C` (`main.tex:258, 261`, restricted to `t ≤ 2π`):
`C(0) = 1; C(t + dt) = C(t) - S(t) * dt :- dt = Infinitesimal()`. -/
def scRewriteC (T : Set SinCosAtom) : Set SinCosAtom :=
  {a ∈ T | ∀ t c, a ≠ .cosA t c} ∪
    {.cosA 0 1} ∪
    {a | ∃ t s c dt, SinCosAtom.sinA t s ∈ T ∧ SinCosAtom.cosA t c ∈ T ∧
      SinCosAtom.inf dt ∈ T ∧ t + dt ≤ 2 * Real.pi ∧ a = .cosA (t + dt) (c - s * dt)}

/-- The literal nonmonotonic formal system (`def:logica-system`) for the separate-predicate
sine/cosine Logica program (`main.tex:257-261`, restricted to `t ≤ 2π`). -/
noncomputable def sincosSeparateNMFS : NMFS SinCosAtom where
  axioms := ∅
  rules := {scRewriteL, scRewriteInf, scRewriteS, scRewriteC}

/-- Exact Euler iteration `(S_k, C_k)` for step size `dt` starting from `(0, 1)`. -/
def eulerStepPair (dt : ℝ) : ℕ → ℝ × ℝ
  | 0 => (0, 1)
  | k + 1 =>
    let (s, c) := eulerStepPair dt k
    (s + c * dt, c - s * dt)

/-- **Faithfulness and Non-Vacuity Witness for the Literal Separate-Predicate Program**:
for every `L₀ ≥ 1` and every `K : ℕ`, `sincosSeparateNMFS` reaches a derivation state whose `S`
and `C` predicates contain the exact Euler iterates `(k / L₀, S_k)` and `(k / L₀, C_k)` for all
`k ≤ K` with `k / L₀ ≤ 2π` (matching the Defendant's Turn-2 construction at `main.tex:702`). -/
theorem sincos_separate_reaches_euler_grid (L₀ : ℕ) (hL₀ : 1 ≤ L₀) (K : ℕ) :
    ∃ T, sincosSeparateNMFS.IsState T ∧
      ∀ k ≤ K, (k : ℝ) * (1 / (L₀ : ℝ)) ≤ 2 * Real.pi →
        SinCosAtom.sinA ((k : ℝ) * (1 / (L₀ : ℝ))) (eulerStepPair (1 / (L₀ : ℝ)) k).1 ∈ T ∧
        SinCosAtom.cosA ((k : ℝ) * (1 / (L₀ : ℝ))) (eulerStepPair (1 / (L₀ : ℝ)) k).2 ∈ T := by
  classical
  have hwL : scRewriteL ∈ sincosSeparateNMFS.rules := Or.inl rfl
  have hwInf : scRewriteInf ∈ sincosSeparateNMFS.rules := Or.inr (Or.inl rfl)
  have hwS : scRewriteS ∈ sincosSeparateNMFS.rules := Or.inr (Or.inr (Or.inl rfl))
  have hwC : scRewriteC ∈ sincosSeparateNMFS.rules := Or.inr (Or.inr (Or.inr rfl))
  have hreach_L : ∀ n ≥ 1, ∃ T, sincosSeparateNMFS.IsState T ∧
      ∀ m, SinCosAtom.counter m ∈ T ↔ m = n := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base =>
      refine ⟨scRewriteL ∅,
        sincosSeparateNMFS.isState_iff_reachable.mpr (sincosSeparateNMFS.reachable_rule hwL), ?_⟩
      intro m
      simp [scRewriteL]
    | succ k hk ih =>
      obtain ⟨T, hT, huniq⟩ := ih
      refine ⟨scRewriteL T,
        sincosSeparateNMFS.isState_of_reachable hT (sincosSeparateNMFS.reachable_rule hwL),
        fun m ↦ ?_⟩
      have hex : ∃ j, SinCosAtom.counter j ∈ T := ⟨k, (huniq k).mpr rfl⟩
      simp only [scRewriteL, Set.mem_union, Set.mem_ofPred_eq, SinCosAtom.counter.injEq,
        hex, ite_true]
      constructor
      · rintro (⟨_, hne⟩ | ⟨j, hj, hmj⟩)
        · exact absurd rfl (hne m)
        · rw [(huniq j).mp hj] at hmj; exact hmj
      · intro hm; subst hm; exact Or.inr ⟨k, (huniq k).mpr rfl, rfl⟩
  obtain ⟨T_L, hT_L, huniq_L⟩ := hreach_L L₀ hL₀
  let dt : ℝ := 1 / (L₀ : ℝ)
  let T₀ := scRewriteC (scRewriteS (scRewriteInf T_L))
  have hT₀_state : sincosSeparateNMFS.IsState T₀ :=
    sincosSeparateNMFS.isState_of_reachable
      (sincosSeparateNMFS.isState_of_reachable
        (sincosSeparateNMFS.isState_of_reachable hT_L (sincosSeparateNMFS.reachable_rule hwInf))
        (sincosSeparateNMFS.reachable_rule hwS))
      (sincosSeparateNMFS.reachable_rule hwC)
  have hT₀_inf : SinCosAtom.inf dt ∈ T₀ := by
    have h1 : SinCosAtom.inf dt ∈ scRewriteInf T_L :=
      Or.inr ⟨L₀, (huniq_L L₀).mpr rfl, rfl⟩
    have h2 : SinCosAtom.inf dt ∈ scRewriteS (scRewriteInf T_L) :=
      Or.inl (Or.inl ⟨h1, fun _ _ h ↦ by cases h⟩)
    exact Or.inl (Or.inl ⟨h2, fun _ _ h ↦ by cases h⟩)
  have hgrid : ∀ m : ℕ, ∃ T, sincosSeparateNMFS.IsState T ∧ SinCosAtom.inf dt ∈ T ∧
      ∀ k ≤ m, (k : ℝ) * dt ≤ 2 * Real.pi →
        SinCosAtom.sinA ((k : ℝ) * dt) (eulerStepPair dt k).1 ∈ T ∧
        SinCosAtom.cosA ((k : ℝ) * dt) (eulerStepPair dt k).2 ∈ T := by
    intro m
    induction m with
    | zero =>
      refine ⟨T₀, hT₀_state, hT₀_inf, fun k hk _ ↦ ?_⟩
      have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
      subst hk0
      simp only [Nat.cast_zero, zero_mul, eulerStepPair]
      constructor
      · exact Or.inl (Or.inl ⟨Or.inl (Or.inr rfl), fun _ _ h ↦ by cases h⟩)
      · exact Or.inl (Or.inr rfl)
    | succ m ih =>
      obtain ⟨T, hT, hinf, hcov⟩ := ih
      let T₁ := scRewriteS T
      let T₂ := scRewriteC T₁
      have hT₂_state : sincosSeparateNMFS.IsState T₂ :=
        sincosSeparateNMFS.isState_of_reachable
          (sincosSeparateNMFS.isState_of_reachable hT (sincosSeparateNMFS.reachable_rule hwS))
          (sincosSeparateNMFS.reachable_rule hwC)
      have hinf₁ : SinCosAtom.inf dt ∈ T₁ := Or.inl (Or.inl ⟨hinf, fun _ _ h ↦ by cases h⟩)
      have hinf₂ : SinCosAtom.inf dt ∈ T₂ := Or.inl (Or.inl ⟨hinf₁, fun _ _ h ↦ by cases h⟩)
      have hS₁ : ∀ k ≤ m + 1, (k : ℝ) * dt ≤ 2 * Real.pi →
          SinCosAtom.sinA ((k : ℝ) * dt) (eulerStepPair dt k).1 ∈ T₁ := by
        intro k hk hle
        cases k with
        | zero =>
          simp only [Nat.cast_zero, zero_mul, eulerStepPair]
          exact Or.inl (Or.inr rfl)
        | succ k' =>
          have hdt_nn : 0 ≤ dt := by positivity
          have hk'eq : (k' : ℝ) * dt + dt = ((k' + 1 : ℕ) : ℝ) * dt := by push_cast; ring
          have hk'le : (k' : ℝ) * dt ≤ 2 * Real.pi := by linarith
          have hprev := hcov k' (Nat.le_of_succ_le_succ hk) hk'le
          refine Or.inr ⟨(k' : ℝ) * dt, (eulerStepPair dt k').1, (eulerStepPair dt k').2, dt,
            hprev.1, hprev.2, hinf, by linarith, ?_⟩
          simp [eulerStepPair, hk'eq]
      have hC₁ : ∀ k ≤ m, (k : ℝ) * dt ≤ 2 * Real.pi →
          SinCosAtom.cosA ((k : ℝ) * dt) (eulerStepPair dt k).2 ∈ T₁ := fun k hk hle ↦
        Or.inl (Or.inl ⟨(hcov k hk hle).2, fun _ _ h ↦ by cases h⟩)
      refine ⟨T₂, hT₂_state, hinf₂, fun k hk hle ↦ ⟨?_, ?_⟩⟩
      · exact Or.inl (Or.inl ⟨hS₁ k hk hle, fun _ _ h ↦ by cases h⟩)
      · cases k with
        | zero =>
          simp only [Nat.cast_zero, zero_mul, eulerStepPair]
          exact Or.inl (Or.inr rfl)
        | succ k' =>
          have hdt_nn : 0 ≤ dt := by positivity
          have hk'eq : (k' : ℝ) * dt + dt = ((k' + 1 : ℕ) : ℝ) * dt := by push_cast; ring
          have hk'le : (k' : ℝ) * dt ≤ 2 * Real.pi := by linarith
          refine Or.inr ⟨(k' : ℝ) * dt, (eulerStepPair dt k').1, (eulerStepPair dt k').2, dt,
            hS₁ k' (Nat.le_trans (Nat.le_of_succ_le_succ hk) (Nat.le_succ m)) hk'le,
            hC₁ k' (Nat.le_of_succ_le_succ hk) hk'le, hinf₁, by linarith, ?_⟩
          simp [eulerStepPair, hk'eq]
  obtain ⟨T, hT, _, hcov⟩ := hgrid K
  exact ⟨T, hT, hcov⟩

/-- **Disproof of Literal Theorem `thm:sincos`** (`main.tex:693-705` for the literal
separate-predicate program `main.tex:257-261`): even when projecting strictly onto the `(S, C)`
output predicates (ignoring the diverging counter `L` and `Infinitesimal`), the Hausdorff ball of
radius `1` around `sinCosTarget` does NOT hold in `sincosSeparateNMFS`. In particular,
`sinCosTarget` is NOT an `ω`-limit interpretation of `sincosSeparateNMFS`. -/
theorem sincos_separate_not_omegaLimit :
    ¬ sincosSeparateNMFS.Holds
      {T | Metric.hausdorffEDist (scOutputEmbed '' scOutputProj T)
        (scOutputEmbed '' sinCosTarget) < ENNReal.ofReal 1} := by
  classical
  have hwL : scRewriteL ∈ sincosSeparateNMFS.rules := Or.inl rfl
  have hwInf : scRewriteInf ∈ sincosSeparateNMFS.rules := Or.inr (Or.inl rfl)
  have hwS : scRewriteS ∈ sincosSeparateNMFS.rules := Or.inr (Or.inr (Or.inl rfl))
  have hwC : scRewriteC ∈ sincosSeparateNMFS.rules := Or.inr (Or.inr (Or.inr rfl))
  have hinv : ∀ T, sincosSeparateNMFS.IsState T →
      T.Finite ∧
      ((∀ n, SinCosAtom.counter n ∉ T) ∨ ∃ n ≥ 1, ∀ m, SinCosAtom.counter m ∈ T ↔ m = n) ∧
      (∀ dt, SinCosAtom.inf dt ∈ T → 0 < dt) ∧
      (∀ t s, SinCosAtom.sinA t s ∈ T → 0 ≤ t) ∧
      (∀ t c, SinCosAtom.cosA t c ∈ T → 0 ≤ t) := by
    intro T hT
    have hreach := sincosSeparateNMFS.isState_iff_reachable.mp hT
    refine sincosSeparateNMFS.reachable_induction
      (motive := fun U _ ↦ U.Finite ∧
        ((∀ n, SinCosAtom.counter n ∉ U) ∨ ∃ n ≥ 1, ∀ m, SinCosAtom.counter m ∈ U ↔ m = n) ∧
        (∀ dt, SinCosAtom.inf dt ∈ U → 0 < dt) ∧
        (∀ t s, SinCosAtom.sinA t s ∈ U → 0 ≤ t) ∧
        (∀ t c, SinCosAtom.cosA t c ∈ U → 0 ≤ t))
      ⟨Set.finite_empty, Or.inl fun _ h ↦ h,
        fun _ h ↦ False.elim h, fun _ _ h ↦ False.elim h, fun _ _ h ↦ False.elim h⟩ ?_ hreach
    intro b c _ hstep ih
    rcases ih with ⟨hfin, hcnt, hinf, hsin, hcos⟩
    rcases sincosSeparateNMFS.step_iff.mp hstep with ⟨w, hw, rfl⟩
    rcases hw with rfl | rfl | rfl | rfl
    · refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · unfold scRewriteL
        refine (hfin.subset (Set.sep_subset b _)).union ?_
        split_ifs
        · rcases hcnt with hnone | ⟨n, _, huniq⟩
          · refine Set.finite_empty.subset ?_
            rintro _ ⟨m, hm, _⟩; exact absurd hm (hnone m)
          · refine (Set.finite_singleton (.counter (n + 1))).subset ?_
            rintro _ ⟨m, hm, rfl⟩
            rw [(huniq m).mp hm]; rfl
        · exact Set.finite_singleton _
      · rcases hcnt with hnone | ⟨n, hn, huniq⟩
        · refine Or.inr ⟨1, le_rfl, fun m ↦ ?_⟩
          have hnot : ¬ ∃ k, SinCosAtom.counter k ∈ b := fun ⟨k, hk⟩ ↦ hnone k hk
          simp [scRewriteL, hnot]
        · refine Or.inr ⟨n + 1, by omega, fun m ↦ ?_⟩
          have hex : ∃ k, SinCosAtom.counter k ∈ b := ⟨n, (huniq n).mpr rfl⟩
          simp only [scRewriteL, Set.mem_union, Set.mem_ofPred_eq, SinCosAtom.counter.injEq,
            hex, ite_true]
          constructor
          · rintro (⟨_, hne⟩ | ⟨k, hk, hmk⟩)
            · exact absurd rfl (hne m)
            · rw [(huniq k).mp hk] at hmk; exact hmk
          · intro hm; subst hm; exact Or.inr ⟨n, (huniq n).mpr rfl, rfl⟩
      · intro dt hdt
        rcases hdt with ⟨hb, _⟩ | hbad
        · exact hinf dt hb
        · split_ifs at hbad
          · rcases hbad with ⟨_, _, hEq⟩; cases hEq
          · cases hbad
      · intro t s hts
        rcases hts with ⟨hb, _⟩ | hbad
        · exact hsin t s hb
        · split_ifs at hbad
          · rcases hbad with ⟨_, _, hEq⟩; cases hEq
          · cases hbad
      · intro t c htc
        rcases htc with ⟨hb, _⟩ | hbad
        · exact hcos t c hb
        · split_ifs at hbad
          · rcases hbad with ⟨_, _, hEq⟩; cases hEq
          · cases hbad
    · refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · unfold scRewriteInf
        refine (hfin.subset (Set.sep_subset b _)).union ?_
        rcases hcnt with hnone | ⟨n, _, huniq⟩
        · refine Set.finite_empty.subset ?_
          rintro _ ⟨m, hm, _⟩; exact absurd hm (hnone m)
        · refine (Set.finite_singleton (.inf (1 / (n : ℝ)))).subset ?_
          rintro _ ⟨m, hm, rfl⟩
          rw [(huniq m).mp hm]; rfl
      · rcases hcnt with hnone | ⟨n, hn, huniq⟩
        · exact Or.inl fun m hm ↦ by
            rcases hm with ⟨hb, _⟩ | ⟨_, _, hEq⟩
            · exact hnone m hb
            · cases hEq
        · refine Or.inr ⟨n, hn, fun m ↦ ?_⟩
          constructor
          · rintro (⟨hb, _⟩ | ⟨_, _, hEq⟩)
            · exact (huniq m).mp hb
            · cases hEq
          · intro hm; exact Or.inl ⟨(huniq m).mpr hm, fun _ h ↦ by cases h⟩
      · intro dt hdt
        rcases hdt with ⟨_, hne⟩ | ⟨n, hn, hEq⟩
        · exact absurd rfl (hne dt)
        · cases hEq
          rcases hcnt with hnone | ⟨k, hk, huniq⟩
          · exact absurd hn (hnone n)
          · have hnk : n = k := (huniq n).mp hn
            subst hnk
            positivity
      · intro t s hts
        rcases hts with ⟨hb, _⟩ | ⟨_, _, hEq⟩
        · exact hsin t s hb
        · cases hEq
      · intro t c htc
        rcases htc with ⟨hb, _⟩ | ⟨_, _, hEq⟩
        · exact hcos t c hb
        · cases hEq
    · have hprod_fin : {a | ∃ t s c dt, SinCosAtom.sinA t s ∈ b ∧ SinCosAtom.cosA t c ∈ b ∧
          SinCosAtom.inf dt ∈ b ∧ t + dt ≤ 2 * Real.pi ∧
          a = SinCosAtom.sinA (t + dt) (s + c * dt)}.Finite := by
        let F : SinCosAtom × SinCosAtom × SinCosAtom → SinCosAtom := fun p ↦
          match p with
          | (.sinA t s, .cosA _ c, .inf dt) => .sinA (t + dt) (s + c * dt)
          | _ => .sinA 0 0
        refine ((hfin.prod (hfin.prod hfin)).image F).subset ?_
        rintro _ ⟨t, s, c, dt, hS, hC, hI, _, rfl⟩
        exact ⟨(SinCosAtom.sinA t s, SinCosAtom.cosA t c, SinCosAtom.inf dt), ⟨hS, hC, hI⟩, rfl⟩
      refine ⟨((hfin.subset (Set.sep_subset b _)).union
          (Set.finite_singleton _)).union hprod_fin,
        ?_, ?_, ?_, ?_⟩
      · rcases hcnt with hnone | ⟨n, hn, huniq⟩
        · exact Or.inl fun m hm ↦ by
            rcases hm with (⟨hb, _⟩ | h0) | ⟨_, _, _, _, _, _, _, _, hEq⟩
            · exact hnone m hb
            · cases h0
            · cases hEq
        · refine Or.inr ⟨n, hn, fun m ↦ ?_⟩
          constructor
          · rintro ((⟨hb, _⟩ | h0) | ⟨_, _, _, _, _, _, _, _, hEq⟩)
            · exact (huniq m).mp hb
            · cases h0
            · cases hEq
          · intro hm; exact Or.inl (Or.inl ⟨(huniq m).mpr hm, fun _ _ h ↦ by cases h⟩)
      · intro dt hdt
        rcases hdt with (⟨hb, _⟩ | h0) | ⟨_, _, _, _, _, _, _, _, hEq⟩
        · exact hinf dt hb
        · cases h0
        · cases hEq
      · intro t s hts
        rcases hts with (⟨_, hne⟩ | h0) | ⟨t', s', c', dt, hS, _, hI, _, hEq⟩
        · exact absurd rfl (hne t s)
        · cases h0; exact le_rfl
        · cases hEq; linarith [hsin t' s' hS, hinf dt hI]
      · intro t c htc
        rcases htc with (⟨hb, _⟩ | h0) | ⟨_, _, _, _, _, _, _, _, hEq⟩
        · exact hcos t c hb
        · cases h0
        · cases hEq
    · have hprod_fin : {a | ∃ t s c dt, SinCosAtom.sinA t s ∈ b ∧ SinCosAtom.cosA t c ∈ b ∧
          SinCosAtom.inf dt ∈ b ∧ t + dt ≤ 2 * Real.pi ∧
          a = SinCosAtom.cosA (t + dt) (c - s * dt)}.Finite := by
        let F : SinCosAtom × SinCosAtom × SinCosAtom → SinCosAtom := fun p ↦
          match p with
          | (.sinA t s, .cosA _ c, .inf dt) => .cosA (t + dt) (c - s * dt)
          | _ => .cosA 0 1
        refine ((hfin.prod (hfin.prod hfin)).image F).subset ?_
        rintro _ ⟨t, s, c, dt, hS, hC, hI, _, rfl⟩
        exact ⟨(SinCosAtom.sinA t s, SinCosAtom.cosA t c, SinCosAtom.inf dt), ⟨hS, hC, hI⟩, rfl⟩
      refine ⟨((hfin.subset (Set.sep_subset b _)).union
          (Set.finite_singleton _)).union hprod_fin,
        ?_, ?_, ?_, ?_⟩
      · rcases hcnt with hnone | ⟨n, hn, huniq⟩
        · exact Or.inl fun m hm ↦ by
            rcases hm with (⟨hb, _⟩ | h0) | ⟨_, _, _, _, _, _, _, _, hEq⟩
            · exact hnone m hb
            · cases h0
            · cases hEq
        · refine Or.inr ⟨n, hn, fun m ↦ ?_⟩
          constructor
          · rintro ((⟨hb, _⟩ | h0) | ⟨_, _, _, _, _, _, _, _, hEq⟩)
            · exact (huniq m).mp hb
            · cases h0
            · cases hEq
          · intro hm; exact Or.inl (Or.inl ⟨(huniq m).mpr hm, fun _ _ h ↦ by cases h⟩)
      · intro dt hdt
        rcases hdt with (⟨hb, _⟩ | h0) | ⟨_, _, _, _, _, _, _, _, hEq⟩
        · exact hinf dt hb
        · cases h0
        · cases hEq
      · intro t s hts
        rcases hts with (⟨hb, _⟩ | h0) | ⟨_, _, _, _, _, _, _, _, hEq⟩
        · exact hsin t s hb
        · cases h0
        · cases hEq
      · intro t c htc
        rcases htc with (⟨_, hne⟩ | h0) | ⟨t', s', c', dt, hS, _, hI, _, hEq⟩
        · exact absurd rfl (hne t c)
        · cases h0; exact le_rfl
        · cases hEq; linarith [hsin t' s' hS, hinf dt hI]
  intro hholds
  obtain ⟨T, hreachT, hstay⟩ :=
    sincosSeparateNMFS.holds_iff.mp hholds ∅ sincosSeparateNMFS.isState_axioms
  have hT_state : sincosSeparateNMFS.IsState T :=
    sincosSeparateNMFS.isState_iff_reachable.mpr hreachT
  obtain ⟨hfinT, hcntT, _, _, _⟩ := hinv T hT_state
  let getCosT : SinCosAtom → ℝ := fun a ↦ match a with | .cosA t _ => t | _ => 0
  let domCFin : Finset ℝ := hfinT.toFinset.image getCosT
  let gaps : Finset ℝ :=
    ((domCFin ×ˢ domCFin).filter fun p ↦ p.1 ≠ p.2).image fun p ↦ |p.1 - p.2|
  obtain ⟨L', hL'_ge2, hL'_gap⟩ : ∃ L' : ℕ, 2 ≤ L' ∧
      ∀ t₁ c₁ t₂ c₂, SinCosAtom.cosA t₁ c₁ ∈ T → SinCosAtom.cosA t₂ c₂ ∈ T →
        t₁ ≠ t₂ → 1 / (L' : ℝ) < |t₁ - t₂| := by
    by_cases hg : gaps.Nonempty
    · let m := gaps.min' hg
      have hm_pos : 0 < m := by
        have hm_mem : m ∈ gaps := Finset.min'_mem gaps hg
        rcases Finset.mem_image.mp hm_mem with ⟨⟨u, v⟩, huv, hmeq⟩
        have hne : u ≠ v := (Finset.mem_filter.mp huv).2
        rw [← hmeq]
        exact abs_pos.mpr (sub_ne_zero.mpr hne)
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / m)
      refine ⟨max N 2, le_max_right N 2, fun t₁ c₁ t₂ c₂ h1 h2 hne ↦ ?_⟩
      have ht₁ : t₁ ∈ domCFin :=
        Finset.mem_image.mpr ⟨.cosA t₁ c₁, hfinT.mem_toFinset.mpr h1, rfl⟩
      have ht₂ : t₂ ∈ domCFin :=
        Finset.mem_image.mpr ⟨.cosA t₂ c₂, hfinT.mem_toFinset.mpr h2, rfl⟩
      have hgap_mem : |t₁ - t₂| ∈ gaps :=
        Finset.mem_image.mpr ⟨(t₁, t₂), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ht₁, ht₂⟩,
          hne⟩, rfl⟩
      have hm_le : m ≤ |t₁ - t₂| := Finset.min'_le gaps _ hgap_mem
      have hL'_gt : (1 / m : ℝ) < (max N 2 : ℕ) :=
        lt_of_lt_of_le hN (Nat.cast_le.mpr (le_max_left N 2))
      have hL'_pos : (0 : ℝ) < (max N 2 : ℕ) := by positivity
      have h1 : 1 / ((max N 2 : ℕ) : ℝ) < m := by
        rw [div_lt_iff₀ hL'_pos]
        have hmul := (div_lt_iff₀ hm_pos).mp hL'_gt
        linarith
      exact lt_of_lt_of_le h1 hm_le
    · refine ⟨2, le_rfl, fun t₁ c₁ t₂ c₂ h1 h2 hne ↦ ?_⟩
      have ht₁ : t₁ ∈ domCFin :=
        Finset.mem_image.mpr ⟨.cosA t₁ c₁, hfinT.mem_toFinset.mpr h1, rfl⟩
      have ht₂ : t₂ ∈ domCFin :=
        Finset.mem_image.mpr ⟨.cosA t₂ c₂, hfinT.mem_toFinset.mpr h2, rfl⟩
      have hgap_mem : |t₁ - t₂| ∈ gaps :=
        Finset.mem_image.mpr ⟨(t₁, t₂), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ht₁, ht₂⟩,
          hne⟩, rfl⟩
      exact absurd ⟨|t₁ - t₂|, hgap_mem⟩ hg
  have hadvL : ∀ (k : ℕ) (U : Set SinCosAtom) (n : ℕ),
      (∀ m, SinCosAtom.counter m ∈ U ↔ m = n) →
      ∃ U', sincosSeparateNMFS.Reachable U U' ∧
        (∀ m, SinCosAtom.counter m ∈ U' ↔ m = n + k) ∧
        (∀ t s, SinCosAtom.sinA t s ∈ U' ↔ SinCosAtom.sinA t s ∈ U) ∧
        (∀ t c, SinCosAtom.cosA t c ∈ U' ↔ SinCosAtom.cosA t c ∈ U) := by
    intro k
    induction k with
    | zero =>
      intro U n huniq
      exact ⟨U, sincosSeparateNMFS.reachable_refl U, by simpa using huniq,
        fun _ _ ↦ Iff.rfl, fun _ _ ↦ Iff.rfl⟩
    | succ k ih =>
      intro U n huniq
      obtain ⟨U₁, hreach, huniq₁, hS₁, hC₁⟩ := ih U n huniq
      refine ⟨scRewriteL U₁, sincosSeparateNMFS.reachable_tail hreach
        (sincosSeparateNMFS.step_iff.mpr ⟨scRewriteL, hwL, rfl⟩), ?_, ?_, ?_⟩
      · intro m
        have hex : ∃ j, SinCosAtom.counter j ∈ U₁ := ⟨n + k, (huniq₁ (n + k)).mpr rfl⟩
        simp only [scRewriteL, Set.mem_union, Set.mem_ofPred_eq, SinCosAtom.counter.injEq,
          hex, ite_true]
        constructor
        · rintro (⟨_, hne⟩ | ⟨j, hj, hmj⟩)
          · exact absurd rfl (hne m)
          · rw [(huniq₁ j).mp hj] at hmj; omega
        · intro hm; exact Or.inr ⟨n + k, (huniq₁ (n + k)).mpr rfl, by omega⟩
      · intro t s
        have hex : ∃ j, SinCosAtom.counter j ∈ U₁ := ⟨n + k, (huniq₁ (n + k)).mpr rfl⟩
        rw [← hS₁ t s]
        constructor
        · rintro (⟨h, _⟩ | hbad)
          · exact h
          · simp only [hex, ite_true, Set.mem_ofPred_eq] at hbad
            rcases hbad with ⟨_, _, hEq⟩; cases hEq
        · intro h; exact Or.inl ⟨h, fun _ hc ↦ by cases hc⟩
      · intro t c
        have hex : ∃ j, SinCosAtom.counter j ∈ U₁ := ⟨n + k, (huniq₁ (n + k)).mpr rfl⟩
        rw [← hC₁ t c]
        constructor
        · rintro (⟨h, _⟩ | hbad)
          · exact h
          · simp only [hex, ite_true, Set.mem_ofPred_eq] at hbad
            rcases hbad with ⟨_, _, hEq⟩; cases hEq
        · intro h; exact Or.inl ⟨h, fun _ hc ↦ by cases hc⟩
  obtain ⟨T₁, hTT₁, M, hML', huniqM, hST₁, hCT₁⟩ :
      ∃ T₁, sincosSeparateNMFS.Reachable T T₁ ∧ ∃ M ≥ L',
        (∀ m, SinCosAtom.counter m ∈ T₁ ↔ m = M) ∧
        (∀ t s, SinCosAtom.sinA t s ∈ T₁ ↔ SinCosAtom.sinA t s ∈ T) ∧
        (∀ t c, SinCosAtom.cosA t c ∈ T₁ ↔ SinCosAtom.cosA t c ∈ T) := by
    rcases hcntT with hnone | ⟨n, _, huniq⟩
    · have h1 : sincosSeparateNMFS.Reachable T (scRewriteL T) :=
        sincosSeparateNMFS.reachable_rule hwL
      have hnot : ¬ ∃ k, SinCosAtom.counter k ∈ T := fun ⟨k, hk⟩ ↦ hnone k hk
      have huniq1 : ∀ m, SinCosAtom.counter m ∈ scRewriteL T ↔ m = 1 := fun m ↦ by
        simp [scRewriteL, hnot]
      obtain ⟨T₁, h1T₁, huniq₁, hS₁, hC₁⟩ := hadvL L' (scRewriteL T) 1 huniq1
      refine ⟨T₁, sincosSeparateNMFS.reachable_trans h1 h1T₁, 1 + L', by omega, huniq₁, ?_, ?_⟩
      · intro t s
        rw [hS₁ t s]
        constructor
        · rintro (⟨h, _⟩ | hbad)
          · exact h
          · simp only [hnot, ite_false, Set.mem_singleton_iff] at hbad; cases hbad
        · intro h; exact Or.inl ⟨h, fun _ hc ↦ by cases hc⟩
      · intro t c
        rw [hC₁ t c]
        constructor
        · rintro (⟨h, _⟩ | hbad)
          · exact h
          · simp only [hnot, ite_false, Set.mem_singleton_iff] at hbad; cases hbad
        · intro h; exact Or.inl ⟨h, fun _ hc ↦ by cases hc⟩
    · obtain ⟨T₁, hTT₁, huniq₁, hS₁, hC₁⟩ := hadvL L' T n huniq
      exact ⟨T₁, hTT₁, n + L', by omega, huniq₁, hS₁, hC₁⟩
  let dt' : ℝ := 1 / (M : ℝ)
  have hM_ge2 : 2 ≤ M := le_trans hL'_ge2 hML'
  have hdt'_pos : 0 < dt' := by positivity
  have hdt'_le_half : dt' ≤ 1 / 2 := by
    have hM2 : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_ge2
    exact one_div_le_one_div_of_le (by norm_num) hM2
  have hdt'_gap : ∀ t₁ c₁ t₂ c₂, SinCosAtom.cosA t₁ c₁ ∈ T → SinCosAtom.cosA t₂ c₂ ∈ T →
      t₁ ≠ t₂ → dt' < |t₁ - t₂| := by
    intro t₁ c₁ t₂ c₂ h1 h2 hne
    have hle : dt' ≤ 1 / (L' : ℝ) := by
      have hL'pos : (0 : ℝ) < (L' : ℝ) := by
        have : 0 < L' := by omega
        exact_mod_cast this
      exact one_div_le_one_div_of_le hL'pos (by exact_mod_cast hML')
    exact lt_of_le_of_lt hle (hL'_gap t₁ c₁ t₂ c₂ h1 h2 hne)
  let T₂ := scRewriteInf T₁
  let T₃ := scRewriteS T₂
  let T₄ := scRewriteC T₃
  have hT₁T₄ : sincosSeparateNMFS.Reachable T₁ T₄ :=
    sincosSeparateNMFS.reachable_trans (sincosSeparateNMFS.reachable_rule hwInf)
      (sincosSeparateNMFS.reachable_trans (sincosSeparateNMFS.reachable_rule hwS)
        (sincosSeparateNMFS.reachable_rule hwC))
  have hinf₂ : ∀ d, SinCosAtom.inf d ∈ T₂ ↔ d = dt' := fun d ↦ by
    constructor
    · rintro (⟨_, hne⟩ | ⟨m, hm, hEq⟩)
      · exact absurd rfl (hne d)
      · cases hEq; rw [(huniqM m).mp hm]
    · intro hd; subst hd; exact Or.inr ⟨M, (huniqM M).mpr rfl, rfl⟩
  have hinf₃ : ∀ d, SinCosAtom.inf d ∈ T₃ ↔ d = dt' := fun d ↦ by
    rw [← hinf₂ d]
    constructor
    · rintro ((⟨h, _⟩ | h0) | ⟨_, _, _, _, _, _, _, _, hEq⟩)
      · exact h
      · cases h0
      · cases hEq
    · intro h; exact Or.inl (Or.inl ⟨h, fun _ _ hc ↦ by cases hc⟩)
  have hCT₂ : ∀ t c, SinCosAtom.cosA t c ∈ T₂ ↔ SinCosAtom.cosA t c ∈ T := fun t c ↦ by
    rw [← hCT₁ t c]
    constructor
    · rintro (⟨h, _⟩ | ⟨_, _, hEq⟩)
      · exact h
      · cases hEq
    · intro h; exact Or.inl ⟨h, fun _ hc ↦ by cases hc⟩
  have hCT₃ : ∀ t c, SinCosAtom.cosA t c ∈ T₃ ↔ SinCosAtom.cosA t c ∈ T := fun t c ↦ by
    rw [← hCT₂ t c]
    constructor
    · rintro ((⟨h, _⟩ | h0) | ⟨_, _, _, _, _, _, _, _, hEq⟩)
      · exact h
      · cases h0
      · cases hEq
    · intro h; exact Or.inl (Or.inl ⟨h, fun _ _ hc ↦ by cases hc⟩)
  have hinter_zero : ∀ t s c, SinCosAtom.sinA t s ∈ T₃ → SinCosAtom.cosA t c ∈ T₃ → t = 0 := by
    intro t s c hS₃ hC₃
    have hCT : SinCosAtom.cosA t c ∈ T := (hCT₃ t c).mp hC₃
    rcases hS₃ with (⟨_, hne⟩ | h0) | ⟨t₀, s₀, c₀, d, _, hC₀₂, hI₀₂, _, hEq⟩
    · exact absurd rfl (hne t s)
    · cases h0; rfl
    · cases hEq
      have hd : d = dt' := (hinf₂ d).mp hI₀₂
      subst hd
      have hC₀T : SinCosAtom.cosA t₀ c₀ ∈ T := (hCT₂ t₀ c₀).mp hC₀₂
      have hne : t₀ + dt' ≠ t₀ := by linarith
      have hgap := hdt'_gap (t₀ + dt') c t₀ c₀ hCT hC₀T hne
      have habs : |(t₀ + dt') - t₀| = dt' := by
        rw [add_sub_cancel_left, abs_of_pos hdt'_pos]
      linarith
  have hC₄_le : ∀ t c, SinCosAtom.cosA t c ∈ T₄ → t ≤ 1 / 2 := by
    intro t c hC₄
    rcases hC₄ with (⟨_, hne⟩ | h0) | ⟨t₀, s₀, c₀, d, hS₀, hC₀, hI₀, _, hEq⟩
    · exact absurd rfl (hne t c)
    · cases h0; norm_num
    · cases hEq
      have ht₀ : t₀ = 0 := hinter_zero t₀ s₀ c₀ hS₀ hC₀
      have hd : d = dt' := (hinf₃ d).mp hI₀
      subst ht₀; subst hd
      linarith
  have hT₄_close : Metric.hausdorffEDist (scOutputEmbed '' scOutputProj T₄)
      (scOutputEmbed '' sinCosTarget) < ENNReal.ofReal 1 :=
    hstay T₄ (sincosSeparateNMFS.reachable_trans hTT₁ hT₁T₄)
  let pStar : EuclideanSpace ℝ (Fin 3) :=
    scOutputEmbed (.cosA (2 * Real.pi) (Real.cos (2 * Real.pi)))
  have hpStar_mem : pStar ∈ scOutputEmbed '' sinCosTarget :=
    ⟨.cosA (2 * Real.pi) (Real.cos (2 * Real.pi)),
      Or.inr ⟨2 * Real.pi, ⟨by positivity, le_rfl⟩, rfl⟩, rfl⟩
  have hinf_ge : ENNReal.ofReal 1 ≤ Metric.infEDist pStar (scOutputEmbed '' scOutputProj T₄) := by
    rw [Metric.le_infEDist]
    rintro _ ⟨a, ha, rfl⟩
    rw [edist_dist]
    refine ENNReal.ofReal_le_ofReal ?_
    cases a with
    | sinA t s =>
      have h0 : |pStar 0 - scOutputEmbed (.sinA t s) 0| ≤
          dist pStar (scOutputEmbed (.sinA t s)) := by
        rw [dist_eq_norm]
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (pStar - scOutputEmbed (.sinA t s)) 0
      simpa [pStar, scOutputEmbed] using h0
    | cosA t c =>
      have ht_le : t ≤ 1 / 2 := hC₄_le t c ha
      have h1 : |pStar 1 - scOutputEmbed (.cosA t c) 1| ≤
          dist pStar (scOutputEmbed (.cosA t c)) := by
        rw [dist_eq_norm]
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (pStar - scOutputEmbed (.cosA t c)) 1
      have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
      have hge1 : (1 : ℝ) ≤ |2 * Real.pi - t| := by
        rw [abs_of_nonneg (by linarith)]
        linarith
      simpa [pStar, scOutputEmbed] using hge1.trans h1
  have hdist_ge : ENNReal.ofReal 1 ≤
      Metric.hausdorffEDist (scOutputEmbed '' scOutputProj T₄) (scOutputEmbed '' sinCosTarget) := by
    rw [Metric.hausdorffEDist_comm]
    exact hinf_ge.trans (Metric.infEDist_le_hausdorffEDist_of_mem hpStar_mem)
  exact not_lt_of_ge hdist_ge hT₄_close

end SinCosSeparate

end Papers.arxiv_2606_02926
