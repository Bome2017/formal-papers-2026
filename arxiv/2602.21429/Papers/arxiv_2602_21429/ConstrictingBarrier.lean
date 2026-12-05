module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Darshan Gadginmath, Ahmed Allibhoy, Fabio
   Pasqualetti, "Provably Safe Generative Sampling with Constricting Barrier Functions",
   arXiv:2602.21429 (v3), https://arxiv.org/abs/2602.21429v3. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.ControlBarrier
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Constricting Control Barrier Functions and Reverse Invariance

Formalizes the reverse-time control barrier function (CBF) preliminaries (continuous and discrete
time), the constricting barrier function and constricting safety tube definition, the linear,
exponential, and polynomial constriction schedules, Proposition 4.1 (deterministic reverse
invariance), and the pathwise noise-conditioned reverse invariance theorem for guided sampling
trajectories from Gadginmath, Allibhoy, and Pasqualetti (`arXiv:2602.21429v3`).

## Main declarations

* `Papers.arxiv_2602_21429.IsReverseInvariant` — reverse-time invariance on `[0, T]`.
* `Papers.arxiv_2602_21429.ReverseCbfCondition` — reverse-time CBF inequality
  `fderiv ℝ h x (f x u) ≤ γ (h x)`.
* `Papers.arxiv_2602_21429.isReverseInvariant_of_reverseCbfCondition` — reverse invariance of
  `Dynamics.safeSet h` under a reverse-time CBF controller.
* `Papers.arxiv_2602_21429.DiscreteCbfCondition`,
  `Papers.arxiv_2602_21429.mem_safeSet_of_discreteCbfCondition`,
  `Papers.arxiv_2602_21429.discrete_reverse_invariance_of_cbf` — discrete-time CBF inequality
  (`eqn:discrete-cbf`) and inductive discrete reverse invariance of `Dynamics.safeSet h`.
* `Papers.arxiv_2602_21429.constrictingBarrier`,
  `Papers.arxiv_2602_21429.constrictingTube`,
  `Papers.arxiv_2602_21429.IsConstrictingBarrier` — Definition 1 (`def:constrictingCBF`).
* `Papers.arxiv_2602_21429.linearConstriction`, `Papers.arxiv_2602_21429.expConstriction`,
  `Papers.arxiv_2602_21429.polyConstriction` — candidate constriction schedules (Section 4.1).
* `Papers.arxiv_2602_21429.ConstrictingCbfCondition`,
  `Papers.arxiv_2602_21429.reverse_invariance_constricting_tube`,
  `Papers.arxiv_2602_21429.mem_safeSet_at_zero_of_constricting_cbf` — pathwise noise-conditioned
  constricting CBF condition (`eqn:constricting-cbf-condition`) and reverse invariance of the
  constricting safety tube along each noise realization, guaranteeing `x 0 ∈ Dynamics.safeSet h`.
* `Papers.arxiv_2602_21429.DetConstrictingCbfCondition`,
  `Papers.arxiv_2602_21429.reverse_invariance_deterministic` — Proposition 4.1
  (`prop:forward_invariance`, `eqn:constricting-cbf-deterministic`): deterministic (`g ≡ 0`,
  gain `α > 0`) reverse invariance of the constricting safety tube and `x 0 ∈ Dynamics.safeSet h`.
* `Papers.arxiv_2602_21429.deterministic_constricting_witness` — non-vacuous deterministic
  producer witness for `reverse_invariance_deterministic`.

## Source correspondence

* `main.tex`: Section 3.2 (`sec:CBF_prelims`, `eq:safe-set`,
  `eqn:cbf-condition`, `eqn:discrete-cbf`), Section 4.1 (`sec:cbf-flow`, `def:constrictingCBF`,
  `prop:forward_invariance`, `eqn:constricting-cbf-deterministic`,
  `eqn:constricting-cbf-condition`, and candidate schedules).

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2602_21429

open Set

section ReverseInvariancePrelims

variable {E U : Type*}

/-- A set `C : Set E` is reverse invariant over `[0, T]` along a trajectory `x : ℝ → E` if
membership at the initial sampling time `x T ∈ C` implies `x t ∈ C` for all `t ∈ [0, T]`. -/
def IsReverseInvariant (T : ℝ) (C : Set E) (x : ℝ → E) : Prop :=
  x T ∈ C → ∀ t ∈ Icc (0 : ℝ) T, x t ∈ C

/-- Definitional unfolding of `IsReverseInvariant`. -/
theorem isReverseInvariant_def (T : ℝ) (C : Set E) (x : ℝ → E) :
    IsReverseInvariant T C x = (x T ∈ C → ∀ t ∈ Icc (0 : ℝ) T, x t ∈ C) := rfl

/-- Characterization of `IsReverseInvariant`. -/
@[simp, grind =]
theorem isReverseInvariant_iff (T : ℝ) (C : Set E) (x : ℝ → E) :
    IsReverseInvariant T C x ↔ (x T ∈ C → ∀ t ∈ Icc (0 : ℝ) T, x t ∈ C) := Iff.rfl

/-- Reverse invariance on `[0, T]` is equivalent to forward invariance of the time-reversed
trajectory `τ ↦ x (T - τ)` on `[0, T]`. -/
theorem isReverseInvariant_iff_timeReversal (T : ℝ) (C : Set E) (x : ℝ → E) :
    IsReverseInvariant T C x ↔
      (x (T - 0) ∈ C → ∀ τ ∈ Icc (0 : ℝ) T, x (T - τ) ∈ C) := by
  rw [isReverseInvariant_iff, sub_zero]
  refine ⟨fun h hxT τ hτ ↦ h hxT (T - τ) ⟨by linarith [hτ.2], by linarith [hτ.1]⟩,
    fun h hxT t ht ↦ ?_⟩
  have hrev := h hxT (T - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
  simpa only [sub_sub_cancel] using hrev

/-- Reverse-time control barrier function (CBF) condition `⟨∇h(x), f(x, u)⟩ ≤ γ(h(x))` for
backward-evolving dynamics `dx = f(x, u) dt` (`eqn:cbf-condition`). -/
noncomputable def ReverseCbfCondition [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → U → E) (h : E → ℝ) (γ : ℝ → ℝ) (x : E) (u : U) : Prop :=
  fderiv ℝ h x (f x u) ≤ γ (h x)

/-- Definitional unfolding of `ReverseCbfCondition`. -/
theorem reverseCbfCondition_def [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → U → E) (h : E → ℝ) (γ : ℝ → ℝ) (x : E) (u : U) :
    ReverseCbfCondition f h γ x u = (fderiv ℝ h x (f x u) ≤ γ (h x)) := rfl

/-- Characterization of `ReverseCbfCondition`. -/
@[simp, grind =]
theorem reverseCbfCondition_iff [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → U → E) (h : E → ℝ) (γ : ℝ → ℝ) (x : E) (u : U) :
    ReverseCbfCondition f h γ x u ↔ fderiv ℝ h x (f x u) ≤ γ (h x) := Iff.rfl

/-- Reverse invariance of `Dynamics.safeSet h` under a feedback controller `u` satisfying
`ReverseCbfCondition f h γ` along `dx = f(x, u) dt` (`sec:CBF_prelims`). -/
theorem isReverseInvariant_of_reverseCbfCondition [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → U → E} {h : E → ℝ} {γ : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hγ : Dynamics.IsExtendedClassK γ) {x : ℝ → E} {u : E → ℝ → U}
    (hxCont : ContinuousOn x (Icc 0 T))
    (hhCont : ContinuousOn h (x '' Icc 0 T))
    (hxDeriv : ∀ t ∈ Ioo 0 T, HasDerivAt x (f (x t) (u (x t) t)) t)
    (hhDiff : ∀ t ∈ Ioo 0 T, DifferentiableAt ℝ h (x t))
    (hcbf : ∀ t ∈ Ioo 0 T, ReverseCbfCondition f h γ (x t) (u (x t) t)) :
    IsReverseInvariant T (Dynamics.safeSet h) x := by
  intro hxT
  let y : ℝ → E := fun τ ↦ x (T - τ)
  let g : ℝ → ℝ := fun τ ↦ h (y τ)
  have hsubMaps : MapsTo (fun τ : ℝ ↦ T - τ) (Icc (0 : ℝ) T) (Icc (0 : ℝ) T) := fun τ hτ ↦
    ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
  have hyCont : ContinuousOn y (Icc (0 : ℝ) T) :=
    hxCont.comp (continuousOn_const.sub continuousOn_id) hsubMaps
  have hyImg : MapsTo y (Icc (0 : ℝ) T) (x '' Icc (0 : ℝ) T) := fun τ hτ ↦
    ⟨T - τ, hsubMaps hτ, rfl⟩
  have hgCont : ContinuousOn g (Icc (0 : ℝ) T) :=
    hhCont.comp hyCont hyImg
  have hg0 : 0 ≤ g 0 := by
    simpa [g, y, Dynamics.mem_safeSet_iff] using hxT
  have hgDeriv : ∀ τ ∈ Ioo 0 T,
      HasDerivAt g (-fderiv ℝ h (y τ) (f (y τ) (u (y τ) (T - τ)))) τ := by
    intro τ hτ
    have ht : T - τ ∈ Ioo 0 T := ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
    have hsub : HasDerivAt (fun s : ℝ ↦ T - s) (-1 : ℝ) τ := by
      simpa using (hasDerivAt_id τ).const_sub T
    have hy : HasDerivAt y (-f (y τ) (u (y τ) (T - τ))) τ := by
      have hcomp := (hxDeriv (T - τ) ht).scomp τ hsub
      simpa [y, Function.comp_def] using hcomp
    have hcomp := (hhDiff (T - τ) ht).hasFDerivAt.comp_hasDerivAt τ hy
    simpa [g, Function.comp_def, map_neg] using hcomp
  have hgBound : ∀ τ ∈ Ioo 0 T,
      -γ (g τ) ≤ -fderiv ℝ h (y τ) (f (y τ) (u (y τ) (T - τ))) := by
    intro τ hτ
    have ht : T - τ ∈ Ioo 0 T := ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
    have hle := (reverseCbfCondition_iff _ _ _ _ _).mp (hcbf (T - τ) ht)
    dsimp [g, y]
    linarith
  have hnonneg := Dynamics.nonneg_of_hasDerivAt_ge_neg_classK hT hγ hgCont hg0 hgDeriv hgBound
  intro t ht
  have hτ : T - t ∈ Icc (0 : ℝ) T := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hval := hnonneg (T - t) hτ
  simpa [g, y, sub_sub_cancel, Dynamics.mem_safeSet_iff] using hval

/-- Discrete-time reverse-time CBF condition `h(x_{k-1}) ≥ (1 - α * Δt) * h(x_k)`
(`eqn:discrete-cbf`, Section 3.2) for linear gain `α` and step size `Δt`. -/
def DiscreteCbfCondition (h : E → ℝ) (α dt : ℝ) (xCurr xNext : E) : Prop :=
  (1 - α * dt) * h xCurr ≤ h xNext

/-- Definitional unfolding of `DiscreteCbfCondition`. -/
theorem discreteCbfCondition_def (h : E → ℝ) (α dt : ℝ) (xCurr xNext : E) :
    DiscreteCbfCondition h α dt xCurr xNext = ((1 - α * dt) * h xCurr ≤ h xNext) := rfl

/-- Characterization of `DiscreteCbfCondition`. -/
@[simp, grind =]
theorem discreteCbfCondition_iff (h : E → ℝ) (α dt : ℝ) (xCurr xNext : E) :
    DiscreteCbfCondition h α dt xCurr xNext ↔ (1 - α * dt) * h xCurr ≤ h xNext := Iff.rfl

/-- One-step safety preservation for `DiscreteCbfCondition` (`sec:CBF_prelims`): if
`xCurr ∈ Dynamics.safeSet h`, `α * dt ≤ 1`, and `DiscreteCbfCondition h α dt xCurr xNext`, then
`xNext ∈ Dynamics.safeSet h`. -/
theorem mem_safeSet_of_discreteCbfCondition {h : E → ℝ} {α dt : ℝ} {xCurr xNext : E}
    (hcurr : xCurr ∈ Dynamics.safeSet h) (hdt : α * dt ≤ 1)
    (hcbf : DiscreteCbfCondition h α dt xCurr xNext) :
    xNext ∈ Dynamics.safeSet h := by
  rw [Dynamics.mem_safeSet_iff] at hcurr ⊢
  rw [discreteCbfCondition_iff] at hcbf
  exact (mul_nonneg (sub_nonneg.mpr hdt) hcurr).trans hcbf

/-- **Discrete-time reverse invariance (`eqn:discrete-cbf`, Section 3.2)**: if `x K` lies in
`Dynamics.safeSet h`, `α * dt ≤ 1`, and `DiscreteCbfCondition h α dt (x k) (x (k - 1))` holds for
every step `1 ≤ k ≤ K`, then `x k ∈ Dynamics.safeSet h` for all `k ≤ K`. -/
theorem discrete_reverse_invariance_of_cbf {h : E → ℝ} {α dt : ℝ} {K : ℕ} {x : ℕ → E}
    (hxK : x K ∈ Dynamics.safeSet h) (hdt : α * dt ≤ 1)
    (hcbf : ∀ k, 1 ≤ k → k ≤ K → DiscreteCbfCondition h α dt (x k) (x (k - 1))) :
    ∀ k ≤ K, x k ∈ Dynamics.safeSet h := by
  have hind : ∀ m ≤ K, x (K - m) ∈ Dynamics.safeSet h := by
    intro m
    induction m with
    | zero =>
      intro _
      simpa using hxK
    | succ m ih =>
      intro hmK
      have hmK' : m ≤ K := Nat.le_of_succ_le hmK
      have hprev := ih hmK'
      set k := K - m
      have hk1 : 1 ≤ k := by omega
      have hkK : k ≤ K := Nat.sub_le K m
      have hsub : K - (m + 1) = k - 1 := by omega
      rw [hsub]
      exact mem_safeSet_of_discreteCbfCondition hprev hdt (hcbf k hk1 hkK)
  intro k hk
  have hkm : K - k ≤ K := Nat.sub_le K k
  have hback : K - (K - k) = k := Nat.sub_sub_self hk
  have hres := hind (K - k) hkm
  rwa [hback] at hres

end ReverseInvariancePrelims

/-! ### Constricting Barrier Functions and Candidate Schedules (Definition 1, Section 4.1) -/

section ConstrictingBarrierDef

variable {E : Type*}

/-- Constricting barrier function `h̃(x, t) = h(x) + ε(x_T, t)` associated with a base barrier
`h : E → ℝ`, terminal noise state `x_T : E`, and constriction schedule `ε : E → ℝ → ℝ`
(`def:constrictingCBF`). -/
def constrictingBarrier (h : E → ℝ) (ε : E → ℝ → ℝ) (xT x : E) (t : ℝ) : ℝ :=
  h x + ε xT t

/-- Definitional unfolding of `constrictingBarrier`. -/
theorem constrictingBarrier_def (h : E → ℝ) (ε : E → ℝ → ℝ) (xT x : E) (t : ℝ) :
    constrictingBarrier h ε xT x t = h x + ε xT t := rfl

/-- Evaluation lemma for `constrictingBarrier`. -/
@[simp, grind =]
theorem constrictingBarrier_apply (h : E → ℝ) (ε : E → ℝ → ℝ) (xT x : E) (t : ℝ) :
    constrictingBarrier h ε xT x t = h x + ε xT t := rfl

/-- Time-varying constricting safety tube `C̃(t) = {x | h̃(x, t) ≥ 0}` (`def:constrictingCBF`). -/
def constrictingTube (h : E → ℝ) (ε : E → ℝ → ℝ) (xT : E) (t : ℝ) : Set E :=
  Dynamics.safeSet (fun x ↦ constrictingBarrier h ε xT x t)

/-- Definitional unfolding of `constrictingTube`. -/
theorem constrictingTube_def (h : E → ℝ) (ε : E → ℝ → ℝ) (xT : E) (t : ℝ) :
    constrictingTube h ε xT t = {x | 0 ≤ constrictingBarrier h ε xT x t} := rfl

/-- Membership characterization for `constrictingTube`. -/
@[simp, grind =]
theorem mem_constrictingTube_iff (h : E → ℝ) (ε : E → ℝ → ℝ) (xT : E) (t : ℝ) (x : E) :
    x ∈ constrictingTube h ε xT t ↔ 0 ≤ h x + ε xT t := Iff.rfl

/-- Predicates characterizing a valid constricting barrier function (`def:constrictingCBF`) over
`[0, T]` with initial noise sample `x_T`:
1. `ε x_T` is `C^1` on `[0, T]` with explicit time derivative `ε' : ℝ → ℝ`;
2. Initial feasibility: `max 0 (-h x_T) ≤ ε x_T T`;
3. Recovery of target set: `ε x_T 0 = 0`;
4. Monotone constriction: `0 ≤ ε' t` for all `t ∈ [0, T]`. -/
structure IsConstrictingBarrier (T : ℝ) (h : E → ℝ) (ε : E → ℝ → ℝ) (xT : E)
    (ε' : ℝ → ℝ) : Prop where
  hasDerivAt_time : ∀ t ∈ Icc (0 : ℝ) T, HasDerivAt (fun s ↦ ε xT s) (ε' t) t
  continuousOn_deriv : ContinuousOn ε' (Icc (0 : ℝ) T)
  initial_feasible : max 0 (-h xT) ≤ ε xT T
  terminal_zero : ε xT 0 = 0
  monotone_constriction : ∀ t ∈ Icc (0 : ℝ) T, 0 ≤ ε' t

/-- At `t = T`, the initial noise sample `x_T` lies in `constrictingTube h ε x_T T` by initial
feasibility. -/
theorem IsConstrictingBarrier.mem_constrictingTube_horizon
    {T : ℝ} {h : E → ℝ} {ε : E → ℝ → ℝ} {xT : E} {ε' : ℝ → ℝ}
    (hcb : IsConstrictingBarrier T h ε xT ε') :
    xT ∈ constrictingTube h ε xT T := by
  rw [mem_constrictingTube_iff]
  have h1 : -h xT ≤ ε xT T := (le_max_right 0 (-h xT)).trans hcb.initial_feasible
  linarith

/-- At `t = 0`, the constricting safety tube recovers the target safe set `Dynamics.safeSet h`. -/
theorem IsConstrictingBarrier.constrictingTube_zero_eq
    {T : ℝ} {h : E → ℝ} {ε : E → ℝ → ℝ} {xT : E} {ε' : ℝ → ℝ}
    (hcb : IsConstrictingBarrier T h ε xT ε') :
    constrictingTube h ε xT 0 = Dynamics.safeSet h := by
  ext x
  simp [mem_constrictingTube_iff, Dynamics.mem_safeSet_iff, hcb.terminal_zero]

/-- Monotone inclusion of the constricting safety tube: for `0 ≤ s ≤ t ≤ T`,
`constrictingTube h ε xT s ⊆ constrictingTube h ε xT t`. -/
theorem IsConstrictingBarrier.constrictingTube_mono
    {T : ℝ} {h : E → ℝ} {ε : E → ℝ → ℝ} {xT : E} {ε' : ℝ → ℝ}
    (hcb : IsConstrictingBarrier T h ε xT ε') {s t : ℝ}
    (hs : s ∈ Icc (0 : ℝ) T) (ht : t ∈ Icc (0 : ℝ) T) (hst : s ≤ t) :
    constrictingTube h ε xT s ⊆ constrictingTube h ε xT t := by
  have hle : ε xT s ≤ ε xT t := by
    rcases eq_or_lt_of_le hst with rfl | hlt
    · exact le_rfl
    · have hcont : ContinuousOn (fun τ ↦ ε xT τ) (Icc s t) := fun τ hτ ↦
        (hcb.hasDerivAt_time τ ⟨hs.1.trans hτ.1, hτ.2.trans ht.2⟩).continuousAt
          |>.continuousWithinAt
      have hderiv : ∀ τ ∈ Ioo s t, HasDerivAt (fun u ↦ ε xT u) (ε' τ) τ := fun τ hτ ↦
        hcb.hasDerivAt_time τ ⟨hs.1.trans hτ.1.le, hτ.2.le.trans ht.2⟩
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun τ ↦ ε xT τ) ε' hlt hcont hderiv
      have hc0 : 0 ≤ ε' c :=
        hcb.monotone_constriction c ⟨hs.1.trans hc.1.le, hc.2.le.trans ht.2⟩
      have hdiv : 0 ≤ (ε xT t - ε xT s) / (t - s) := hslope ▸ hc0
      rw [div_nonneg_iff] at hdiv
      rcases hdiv with ⟨h1, _⟩ | ⟨_, h2⟩
      · linarith
      · linarith
  intro x hx
  rw [mem_constrictingTube_iff] at hx ⊢
  linarith

/-- Initial constraint violation `ε₀ = max(0, -h(x_T))` (`Section 4.1`). -/
def initialViolation (h : E → ℝ) (xT : E) : ℝ :=
  max 0 (-h xT)

/-- Definitional unfolding of `initialViolation`. -/
theorem initialViolation_def (h : E → ℝ) (xT : E) :
    initialViolation h xT = max 0 (-h xT) := rfl

/-- `initialViolation h x_T` is always nonnegative. -/
theorem initialViolation_nonneg (h : E → ℝ) (xT : E) : 0 ≤ initialViolation h xT :=
  le_max_left 0 (-h xT)

/-- Linear constriction schedule `ε(x_T, t) = (max(0, -h(x_T)) + c) * (t / T)` (`Section 4.1` and
`Section 5`). -/
noncomputable def linearConstriction (T c : ℝ) (h : E → ℝ) (xT : E) (t : ℝ) : ℝ :=
  (initialViolation h xT + c) * (t / T)

/-- Definitional unfolding of `linearConstriction`. -/
theorem linearConstriction_def (T c : ℝ) (h : E → ℝ) (xT : E) (t : ℝ) :
    linearConstriction T c h xT t = (initialViolation h xT + c) * (t / T) := rfl

/-- Evaluation lemma for `linearConstriction`. -/
@[simp, grind =]
theorem linearConstriction_apply (T c : ℝ) (h : E → ℝ) (xT : E) (t : ℝ) :
    linearConstriction T c h xT t = (initialViolation h xT + c) * (t / T) := rfl

/-- Exponential constriction schedule
`ε(x_T, t) = (max(0, -h(x_T)) + c) * ((exp(λ t / T) - 1) / (exp(λ) - 1))` (`Section 4.1`). -/
noncomputable def expConstriction (T lam c : ℝ) (h : E → ℝ) (xT : E) (t : ℝ) : ℝ :=
  (initialViolation h xT + c) * ((Real.exp (lam * t / T) - 1) / (Real.exp lam - 1))

/-- Polynomial constriction schedule `ε(x_T, t) = (max(0, -h(x_T)) + c) * (t / T)^p`
(`Section 4.1`). -/
noncomputable def polyConstriction (T : ℝ) (p : ℕ) (c : ℝ) (h : E → ℝ) (xT : E) (t : ℝ) : ℝ :=
  (initialViolation h xT + c) * (t / T) ^ p

/-- The linear constriction schedule satisfies `IsConstrictingBarrier` for `0 < T` and `0 ≤ c`. -/
theorem isConstrictingBarrier_linearConstriction {T c : ℝ} (hT : 0 < T) (hc : 0 ≤ c)
    (h : E → ℝ) (xT : E) :
    IsConstrictingBarrier T h (linearConstriction T c h) xT
      (fun _ ↦ (initialViolation h xT + c) / T) where
  hasDerivAt_time t _ := by
    have hd : HasDerivAt (fun s : ℝ ↦ (initialViolation h xT + c) * (s / T))
        ((initialViolation h xT + c) * (1 / T)) t :=
      ((hasDerivAt_id t).div_const T).const_mul _
    have heq : (initialViolation h xT + c) * (1 / T) = (initialViolation h xT + c) / T := by ring
    rwa [heq] at hd
  continuousOn_deriv := continuousOn_const
  initial_feasible := by
    simp only [linearConstriction, div_self (ne_of_gt hT), mul_one, initialViolation_def]
    linarith [le_max_left (0 : ℝ) (-h xT), le_max_right (0 : ℝ) (-h xT)]
  terminal_zero := by simp [linearConstriction]
  monotone_constriction _ _ :=
    div_nonneg (add_nonneg (initialViolation_nonneg h xT) hc) hT.le

/-- The exponential constriction schedule satisfies `IsConstrictingBarrier` for `0 < T`, `0 < lam`,
and `0 ≤ c`. -/
theorem isConstrictingBarrier_expConstriction {T lam c : ℝ} (hT : 0 < T) (hlam : 0 < lam)
    (hc : 0 ≤ c) (h : E → ℝ) (xT : E) :
    IsConstrictingBarrier T h (expConstriction T lam c h) xT
      (fun t ↦ (initialViolation h xT + c) *
        ((lam / T) * Real.exp (lam * t / T) / (Real.exp lam - 1))) where
  hasDerivAt_time t _ := by
    have hlin : HasDerivAt (fun s : ℝ ↦ lam * s / T) (lam * 1 / T) t :=
      ((hasDerivAt_id t).const_mul lam).div_const T
    have hexp0 : HasDerivAt (fun s : ℝ ↦ Real.exp (lam * s / T))
        (Real.exp (lam * t / T) * (lam * 1 / T)) t :=
      HasDerivAt.exp hlin
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (lam * s / T) - 1)
        (Real.exp (lam * t / T) * (lam * 1 / T)) t :=
      hexp0.sub_const 1
    have hdiv : HasDerivAt (fun s : ℝ ↦ (Real.exp (lam * s / T) - 1) / (Real.exp lam - 1))
        ((Real.exp (lam * t / T) * (lam * 1 / T)) / (Real.exp lam - 1)) t :=
      hexp.div_const _
    have hmul := hdiv.const_mul (initialViolation h xT + c)
    have heq : (initialViolation h xT + c) *
          (Real.exp (lam * t / T) * (lam * 1 / T) / (Real.exp lam - 1)) =
        (initialViolation h xT + c) *
          ((lam / T) * Real.exp (lam * t / T) / (Real.exp lam - 1)) := by ring
    rwa [heq] at hmul
  continuousOn_deriv := by
    fun_prop
  initial_feasible := by
    have hne : Real.exp lam - 1 ≠ 0 := sub_ne_zero.mpr (ne_of_gt (Real.one_lt_exp_iff.mpr hlam))
    have h1 : lam * T / T = lam := mul_div_cancel_right₀ lam (ne_of_gt hT)
    simp only [expConstriction, h1, div_self hne, mul_one, initialViolation_def]
    linarith [le_max_left (0 : ℝ) (-h xT), le_max_right (0 : ℝ) (-h xT)]
  terminal_zero := by simp [expConstriction]
  monotone_constriction t _ := by
    have hden : 0 < Real.exp lam - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hlam)
    refine mul_nonneg (add_nonneg (initialViolation_nonneg h xT) hc) ?_
    exact div_nonneg (mul_nonneg (div_nonneg hlam.le hT.le) (Real.exp_pos _).le) hden.le

/-- The polynomial constriction schedule satisfies `IsConstrictingBarrier` for `0 < T`, `1 ≤ p`,
and `0 ≤ c`. -/
theorem isConstrictingBarrier_polyConstriction {T c : ℝ} {p : ℕ} (hT : 0 < T) (hp : 1 ≤ p)
    (hc : 0 ≤ c) (h : E → ℝ) (xT : E) :
    IsConstrictingBarrier T h (polyConstriction T p c h) xT
      (fun t ↦ (initialViolation h xT + c) * ((p : ℝ) * (t / T) ^ (p - 1) * (1 / T))) where
  hasDerivAt_time t _ := by
    have hq : HasDerivAt (fun s : ℝ ↦ s / T) (1 / T) t := (hasDerivAt_id t).div_const T
    have hpow : HasDerivAt (fun s : ℝ ↦ (s / T) ^ p)
        ((p : ℝ) * (t / T) ^ (p - 1) * (1 / T)) t :=
      HasDerivAt.pow hq p
    simpa [polyConstriction] using hpow.const_mul (initialViolation h xT + c)
  continuousOn_deriv := by
    fun_prop
  initial_feasible := by
    simp only [polyConstriction, div_self (ne_of_gt hT), one_pow, mul_one, initialViolation_def]
    linarith [le_max_left (0 : ℝ) (-h xT), le_max_right (0 : ℝ) (-h xT)]
  terminal_zero := by
    have hp0 : p ≠ 0 := Nat.one_le_iff_ne_zero.mp hp
    simp [polyConstriction, zero_pow hp0]
  monotone_constriction t ht := by
    refine mul_nonneg (add_nonneg (initialViolation_nonneg h xT) hc) ?_
    refine mul_nonneg (mul_nonneg (Nat.cast_nonneg p) ?_) (div_nonneg zero_le_one hT.le)
    exact pow_nonneg (div_nonneg ht.1 hT.le) _

end ConstrictingBarrierDef

/-! ### Reverse Invariance: Pathwise Guided Sampling and Deterministic Proposition 4.1 -/

section ReverseInvarianceTheorem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Pathwise noise-conditioned constricting CBF condition (`eqn:constricting-cbf-condition`,
generalized from linear gain `α` to an extended class-`𝒦` function `γ`):
`⟨∇_x h̃(x, t), f_θ(x, t) + u + g(t) ξ⟩ + ∂_t h̃(x, t) ≤ γ(h̃(x, t))`. -/
noncomputable def ConstrictingCbfCondition
    (fθ : E → ℝ → E) (g : ℝ → ℝ) (h : E → ℝ) (ε : E → ℝ → ℝ) (ε' : ℝ → ℝ)
    (γ : ℝ → ℝ) (xT x ξ : E) (t : ℝ) (u : E) : Prop :=
  fderiv ℝ h x (fθ x t + u + g t • ξ) + ε' t ≤
    γ (constrictingBarrier h ε xT x t)

/-- Definitional unfolding of `ConstrictingCbfCondition`. -/
theorem constrictingCbfCondition_def
    (fθ : E → ℝ → E) (g : ℝ → ℝ) (h : E → ℝ) (ε : E → ℝ → ℝ) (ε' : ℝ → ℝ)
    (γ : ℝ → ℝ) (xT x ξ : E) (t : ℝ) (u : E) :
    ConstrictingCbfCondition fθ g h ε ε' γ xT x ξ t u =
      (fderiv ℝ h x (fθ x t + u + g t • ξ) + ε' t ≤
        γ (constrictingBarrier h ε xT x t)) := rfl

/-- Characterization of `ConstrictingCbfCondition`. -/
@[simp, grind =]
theorem constrictingCbfCondition_iff
    (fθ : E → ℝ → E) (g : ℝ → ℝ) (h : E → ℝ) (ε : E → ℝ → ℝ) (ε' : ℝ → ℝ)
    (γ : ℝ → ℝ) (xT x ξ : E) (t : ℝ) (u : E) :
    ConstrictingCbfCondition fθ g h ε ε' γ xT x ξ t u ↔
      fderiv ℝ h x (fθ x t + u + g t • ξ) + ε' t ≤
        γ (constrictingBarrier h ε xT x t) := Iff.rfl

/-- **Pathwise reverse invariance (`eqn:constricting-cbf-condition`)**:
Let `h̃(x, t) = h(x) + ε(x_T, t)` be a constricting barrier function on `[0, T]` and `γ` an
extended class-`𝒦` function. For a noise realization `ξ : ℝ → E`, if `x : ℝ → E` solves the guided
dynamics `ẋ(t) = f_θ(x(t), t) + u(x(t), ξ(t), t) + g(t) ξ(t)` on `(0, T)` with terminal
condition `x T = x_T`, and `u` satisfies `ConstrictingCbfCondition` along `(x t, ξ t, t)`, then
`x t ∈ constrictingTube h ε x_T t` for all `t ∈ [0, T]`. -/
theorem reverse_invariance_constricting_tube
    {fθ : E → ℝ → E} {g : ℝ → ℝ} {h : E → ℝ} {ε : E → ℝ → ℝ} {ε' : ℝ → ℝ}
    {γ : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T) (hγ : Dynamics.IsExtendedClassK γ)
    {xT : E} (hcb : IsConstrictingBarrier T h ε xT ε')
    {x ξ : ℝ → E} {u : E → E → ℝ → E}
    (hxT : x T = xT)
    (hxCont : ContinuousOn x (Icc 0 T))
    (hhCont : ContinuousOn h (x '' Icc 0 T))
    (hxDeriv : ∀ t ∈ Ioo 0 T,
      HasDerivAt x (fθ (x t) t + u (x t) (ξ t) t + g t • ξ t) t)
    (hhDiff : ∀ t ∈ Ioo 0 T, DifferentiableAt ℝ h (x t))
    (hcbf : ∀ t ∈ Ioo 0 T,
      ConstrictingCbfCondition fθ g h ε ε' γ xT (x t) (ξ t) t (u (x t) (ξ t) t)) :
    ∀ t ∈ Icc (0 : ℝ) T, x t ∈ constrictingTube h ε xT t := by
  let y : ℝ → E := fun τ ↦ x (T - τ)
  let φ : ℝ → ℝ := fun τ ↦ constrictingBarrier h ε xT (y τ) (T - τ)
  have hsubMaps : MapsTo (fun τ : ℝ ↦ T - τ) (Icc (0 : ℝ) T) (Icc (0 : ℝ) T) := fun τ hτ ↦
    ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
  have hyCont : ContinuousOn y (Icc (0 : ℝ) T) :=
    hxCont.comp (continuousOn_const.sub continuousOn_id) hsubMaps
  have hyImg : MapsTo y (Icc (0 : ℝ) T) (x '' Icc (0 : ℝ) T) := fun τ hτ ↦
    ⟨T - τ, hsubMaps hτ, rfl⟩
  have hεCont : ContinuousOn (fun τ ↦ ε xT (T - τ)) (Icc (0 : ℝ) T) := by
    have hε0 : ContinuousOn (fun s ↦ ε xT s) (Icc (0 : ℝ) T) := fun s hs ↦
      (hcb.hasDerivAt_time s hs).continuousAt.continuousWithinAt
    exact hε0.comp (continuousOn_const.sub continuousOn_id) hsubMaps
  have hφCont : ContinuousOn φ (Icc (0 : ℝ) T) :=
    (hhCont.comp hyCont hyImg).add hεCont
  have hφ0 : 0 ≤ φ 0 := by
    have hmem := hcb.mem_constrictingTube_horizon
    rw [mem_constrictingTube_iff] at hmem
    simpa [φ, y, hxT] using hmem
  have hφDeriv : ∀ τ ∈ Ioo 0 T,
      HasDerivAt φ
        (-(fderiv ℝ h (y τ) (fθ (y τ) (T - τ) + u (y τ) (ξ (T - τ)) (T - τ) +
          g (T - τ) • ξ (T - τ)) + ε' (T - τ))) τ := by
    intro τ hτ
    have ht : T - τ ∈ Ioo 0 T := ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
    have hsub : HasDerivAt (fun s : ℝ ↦ T - s) (-1 : ℝ) τ := by
      simpa using (hasDerivAt_id τ).const_sub T
    have hy : HasDerivAt y
        (-(fθ (y τ) (T - τ) + u (y τ) (ξ (T - τ)) (T - τ) + g (T - τ) • ξ (T - τ))) τ := by
      have hcomp := (hxDeriv (T - τ) ht).scomp τ hsub
      convert hcomp using 1
      · rfl
      · rw [neg_one_smul]
    have hh1 := (hhDiff (T - τ) ht).hasFDerivAt.comp_hasDerivAt τ hy
    have hε1 : HasDerivAt (fun s : ℝ ↦ ε xT (T - s)) (-ε' (T - τ)) τ := by
      have hcomp := (hcb.hasDerivAt_time (T - τ) (Ioo_subset_Icc_self ht)).comp τ hsub
      simpa [Function.comp_def] using hcomp
    have hsum : HasDerivAt (fun s ↦ h (y s) + ε xT (T - s))
        (fderiv ℝ h (y τ)
            (-(fθ (y τ) (T - τ) + u (y τ) (ξ (T - τ)) (T - τ) + g (T - τ) • ξ (T - τ))) +
          -ε' (T - τ)) τ :=
      hh1.add hε1
    have heq : fderiv ℝ h (y τ)
          (-(fθ (y τ) (T - τ) + u (y τ) (ξ (T - τ)) (T - τ) + g (T - τ) • ξ (T - τ))) +
        -ε' (T - τ) =
      -(fderiv ℝ h (y τ) (fθ (y τ) (T - τ) + u (y τ) (ξ (T - τ)) (T - τ) +
        g (T - τ) • ξ (T - τ)) + ε' (T - τ)) := by
      rw [map_neg]
      ring
    rwa [heq] at hsum
  have hφBound : ∀ τ ∈ Ioo 0 T,
      -γ (φ τ) ≤ -(fderiv ℝ h (y τ) (fθ (y τ) (T - τ) + u (y τ) (ξ (T - τ)) (T - τ) +
        g (T - τ) • ξ (T - τ)) + ε' (T - τ)) := by
    intro τ hτ
    have ht : T - τ ∈ Ioo 0 T := ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
    have hle := (constrictingCbfCondition_iff _ _ _ _ _ _ _ _ _ _ _).mp (hcbf (T - τ) ht)
    dsimp [φ, y]
    rw [constrictingBarrier_apply] at hle
    linarith
  have hnonneg := Dynamics.nonneg_of_hasDerivAt_ge_neg_classK hT hγ hφCont hφ0 hφDeriv hφBound
  intro t ht
  have hτ : T - t ∈ Icc (0 : ℝ) T := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hval := hnonneg (T - t) hτ
  rw [mem_constrictingTube_iff]
  simpa [φ, y, sub_sub_cancel] using hval

/-- Corollary of `reverse_invariance_constricting_tube`: at the end of sampling `t = 0`, the
generated sample `x 0` lies in the target safe set `Dynamics.safeSet h`. -/
theorem mem_safeSet_at_zero_of_constricting_cbf
    {fθ : E → ℝ → E} {g : ℝ → ℝ} {h : E → ℝ} {ε : E → ℝ → ℝ} {ε' : ℝ → ℝ}
    {γ : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T) (hγ : Dynamics.IsExtendedClassK γ)
    {xT : E} (hcb : IsConstrictingBarrier T h ε xT ε')
    {x ξ : ℝ → E} {u : E → E → ℝ → E}
    (hxT : x T = xT)
    (hxCont : ContinuousOn x (Icc 0 T))
    (hhCont : ContinuousOn h (x '' Icc 0 T))
    (hxDeriv : ∀ t ∈ Ioo 0 T,
      HasDerivAt x (fθ (x t) t + u (x t) (ξ t) t + g t • ξ t) t)
    (hhDiff : ∀ t ∈ Ioo 0 T, DifferentiableAt ℝ h (x t))
    (hcbf : ∀ t ∈ Ioo 0 T,
      ConstrictingCbfCondition fθ g h ε ε' γ xT (x t) (ξ t) t (u (x t) (ξ t) t)) :
    x 0 ∈ Dynamics.safeSet h := by
  have h0 := reverse_invariance_constricting_tube hT hγ hcb hxT hxCont hhCont hxDeriv hhDiff hcbf
    0 ⟨le_rfl, hT⟩
  rwa [hcb.constrictingTube_zero_eq] at h0

/-- Deterministic constricting CBF condition (`eqn:constricting-cbf-deterministic`,
Proposition 4.1): `⟨∇_x h̃(x, t), f_θ(x, t) + u⟩ + ∂_t h̃(x, t) ≤ α h̃(x, t)`. -/
noncomputable def DetConstrictingCbfCondition
    (fθ : E → ℝ → E) (h : E → ℝ) (ε : E → ℝ → ℝ) (ε' : ℝ → ℝ)
    (α : ℝ) (xT x : E) (t : ℝ) (u : E) : Prop :=
  fderiv ℝ h x (fθ x t + u) + ε' t ≤ α * constrictingBarrier h ε xT x t

/-- Definitional unfolding of `DetConstrictingCbfCondition`. -/
theorem detConstrictingCbfCondition_def
    (fθ : E → ℝ → E) (h : E → ℝ) (ε : E → ℝ → ℝ) (ε' : ℝ → ℝ)
    (α : ℝ) (xT x : E) (t : ℝ) (u : E) :
    DetConstrictingCbfCondition fθ h ε ε' α xT x t u =
      (fderiv ℝ h x (fθ x t + u) + ε' t ≤ α * constrictingBarrier h ε xT x t) := rfl

/-- Characterization of `DetConstrictingCbfCondition`. -/
@[simp, grind =]
theorem detConstrictingCbfCondition_iff
    (fθ : E → ℝ → E) (h : E → ℝ) (ε : E → ℝ → ℝ) (ε' : ℝ → ℝ)
    (α : ℝ) (xT x : E) (t : ℝ) (u : E) :
    DetConstrictingCbfCondition fθ h ε ε' α xT x t u ↔
      fderiv ℝ h x (fθ x t + u) + ε' t ≤ α * constrictingBarrier h ε xT x t := Iff.rfl

/-- **Proposition 4.1 (Reverse invariance, deterministic case, `prop:forward_invariance`)**:
When `g ≡ 0` and `α > 0`, if `h̃(x, t) = h(x) + ε(x_T, t)` is a constricting barrier function on
`[0, T]`, `x : ℝ → E` solves `ẋ(t) = f_θ(x(t), t) + u(x(t), t)` on `(0, T)` with `x T = x_T`,
and `u` satisfies `DetConstrictingCbfCondition` (`eqn:constricting-cbf-deterministic`) along
the trajectory, then `x t ∈ constrictingTube h ε x_T t` for all `t ∈ [0, T]` and
`x 0 ∈ Dynamics.safeSet h`. -/
theorem reverse_invariance_deterministic
    {fθ : E → ℝ → E} {h : E → ℝ} {ε : E → ℝ → ℝ} {ε' : ℝ → ℝ}
    {T α : ℝ} (hT : 0 ≤ T) (hα : 0 < α)
    {xT : E} (hcb : IsConstrictingBarrier T h ε xT ε')
    {x : ℝ → E} {u : E → ℝ → E}
    (hxT : x T = xT)
    (hxCont : ContinuousOn x (Icc 0 T))
    (hhCont : ContinuousOn h (x '' Icc 0 T))
    (hxDeriv : ∀ t ∈ Ioo 0 T, HasDerivAt x (fθ (x t) t + u (x t) t) t)
    (hhDiff : ∀ t ∈ Ioo 0 T, DifferentiableAt ℝ h (x t))
    (hcbf : ∀ t ∈ Ioo 0 T,
      DetConstrictingCbfCondition fθ h ε ε' α xT (x t) t (u (x t) t)) :
    (∀ t ∈ Icc (0 : ℝ) T, x t ∈ constrictingTube h ε xT t) ∧ x 0 ∈ Dynamics.safeSet h := by
  let g : ℝ → ℝ := fun _ ↦ 0
  let γ : ℝ → ℝ := fun r ↦ α * r
  let ξ : ℝ → E := fun _ ↦ 0
  let u' : E → E → ℝ → E := fun y _ t ↦ u y t
  have hγ : Dynamics.IsExtendedClassK γ := Dynamics.IsExtendedClassK.linear hα
  have hxDeriv' : ∀ t ∈ Ioo 0 T,
      HasDerivAt x (fθ (x t) t + u' (x t) (ξ t) t + g t • ξ t) t := by
    intro t ht
    simpa [g, ξ, u'] using hxDeriv t ht
  have hcbf' : ∀ t ∈ Ioo 0 T,
      ConstrictingCbfCondition fθ g h ε ε' γ xT (x t) (ξ t) t (u' (x t) (ξ t) t) := by
    intro t ht
    have hdet := (detConstrictingCbfCondition_iff _ _ _ _ _ _ _ _ _).mp (hcbf t ht)
    rw [constrictingCbfCondition_iff]
    simpa [g, γ, ξ, u'] using hdet
  exact ⟨reverse_invariance_constricting_tube hT hγ hcb hxT hxCont hhCont hxDeriv' hhDiff hcbf',
    mem_safeSet_at_zero_of_constricting_cbf hT hγ hcb hxT hxCont hhCont hxDeriv' hhDiff hcbf'⟩

end ReverseInvarianceTheorem

/-! ### Non-Vacuous Deterministic Producer Witness for Proposition 4.1 -/

section DeterministicConstrictingWitness

/-- **Non-vacuous deterministic producer witness for `reverse_invariance_deterministic`**:
on `ℝ` with halfspace barrier `h(y) = y`, horizon `T = 1`, gain `α = 1`, unsafe initial noise
sample `x_T = -1 ∉ Dynamics.safeSet h`, trajectory `x(t) = 1 - 2 * t`, drift `f_θ ≡ 0`,
control `u ≡ -2`, and `linearConstriction 1 0 h`, every hypothesis and conclusion of
`reverse_invariance_deterministic` holds. -/
theorem deterministic_constricting_witness :
    let h : ℝ → ℝ := fun y ↦ y
    let T : ℝ := 1
    let α : ℝ := 1
    let xT : ℝ := -1
    let ε : ℝ → ℝ → ℝ := linearConstriction T 0 h
    let ε' : ℝ → ℝ := fun _ ↦ (initialViolation h xT + 0) / T
    let x : ℝ → ℝ := fun t ↦ 1 - 2 * t
    let fθ : ℝ → ℝ → ℝ := fun _ _ ↦ 0
    let u : ℝ → ℝ → ℝ := fun _ _ ↦ -2
    xT ∉ Dynamics.safeSet h ∧
      0 ≤ T ∧
      0 < α ∧
      IsConstrictingBarrier T h ε xT ε' ∧
      x T = xT ∧
      ContinuousOn x (Icc 0 T) ∧
      ContinuousOn h (x '' Icc 0 T) ∧
      (∀ t ∈ Ioo 0 T, HasDerivAt x (fθ (x t) t + u (x t) t) t) ∧
      (∀ t ∈ Ioo 0 T, DifferentiableAt ℝ h (x t)) ∧
      (∀ t ∈ Ioo 0 T, DetConstrictingCbfCondition fθ h ε ε' α xT (x t) t (u (x t) t)) ∧
      (∀ t ∈ Icc (0 : ℝ) T, x t ∈ constrictingTube h ε xT t) ∧
      x 0 ∈ Dynamics.safeSet h := by
  intro h T α xT ε ε' x fθ u
  have hxT_unsafe : xT ∉ Dynamics.safeSet h := by
    rw [Dynamics.mem_safeSet_iff]
    norm_num [h, xT]
  have hT : 0 ≤ T := zero_le_one
  have hα : 0 < α := zero_lt_one
  have hcb : IsConstrictingBarrier T h ε xT ε' :=
    isConstrictingBarrier_linearConstriction zero_lt_one le_rfl h xT
  have hxT : x T = xT := by
    norm_num [x, T, xT]
  have hxCont : ContinuousOn x (Icc 0 T) := by
    dsimp [x]
    fun_prop
  have hhCont : ContinuousOn h (x '' Icc 0 T) := continuous_id.continuousOn
  have hxDeriv : ∀ t ∈ Ioo 0 T, HasDerivAt x (fθ (x t) t + u (x t) t) t := by
    intro t _
    have hd : HasDerivAt (fun s : ℝ ↦ 1 - 2 * s) (-2 : ℝ) t := by
      simpa using ((hasDerivAt_id t).const_mul (2 : ℝ)).const_sub (1 : ℝ)
    simpa [x, fθ, u] using hd
  have hhDiff : ∀ t ∈ Ioo 0 T, DifferentiableAt ℝ h (x t) := fun _ _ ↦ differentiableAt_id
  have hcbf : ∀ t ∈ Ioo 0 T,
      DetConstrictingCbfCondition fθ h ε ε' α xT (x t) t (u (x t) t) := by
    intro t ht
    have hfd : fderiv ℝ h (x t) = ContinuousLinearMap.id ℝ ℝ := (hasFDerivAt_id _).fderiv
    rw [detConstrictingCbfCondition_iff, constrictingBarrier_apply, hfd,
      ContinuousLinearMap.id_apply]
    have hv : initialViolation h xT = 1 := by
      simp [initialViolation_def, h, xT]
    dsimp only [ε, ε']
    rw [linearConstriction_apply, hv]
    dsimp only [fθ, u, h, x, T, α, xT]
    linarith [ht.1, ht.2]
  have hres :=
    reverse_invariance_deterministic hT hα hcb hxT hxCont hhCont hxDeriv hhDiff hcbf
  exact ⟨hxT_unsafe, hT, hα, hcb, hxT, hxCont, hhCont, hxDeriv, hhDiff, hcbf, hres.1, hres.2⟩

end DeterministicConstrictingWitness

end Papers.arxiv_2602_21429

end
