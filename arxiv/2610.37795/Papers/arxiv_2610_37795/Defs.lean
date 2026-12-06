module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manan Mittal, Kanad Sarkar, Ryan M. Corey,
   John R. Buck, Andrew C. Singer, "Universal Short-Time Fourier Transform: Data-Adaptive
   Window-Length Selection for Time-Frequency Analysis", arXiv:2610.37795 (v1),
   https://arxiv.org/abs/2610.37795v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Core Definitions for the Universal Short-Time Fourier Transform

This module collects the foundational data types and causal geometry definitions for the
Universal Short-Time Fourier Transform (U-STFT) from Section II of `arXiv:2610.37795v1`:

1. **Causal Frame Geometry**: frame boundaries $n_m = m H$, causal zero-padding for $n < 0$, and
   $N$-sample lookback observation buffers $\mathbf{x}_m \in \mathbb{R}^N$.
2. **Resolution Memory States**: maximum state $s_{\max} = \lfloor N/H \rfloor - 1$ and physical
   window support $L_s = (s + 1) H$.
3. **Candidate Tapers**: right-aligned, strictly positive active-support, unit-sum tapers
   `IsCandidateTaper`.
4. **Ternary Transition Actions and Admissible Schedules**: `TransitionAction` (`reset`, `grow`,
   `maintain`), `isAdmissibleTransition`, `IsAdmissibleSchedule`, $\mathcal{T}_M$
   (`admissibleSchedules`), and $\mathcal{T}_{k,M}$ (`boundedSwitchSchedules`).

## Main declarations

* `Papers.arxiv_2610_37795.frameBoundary`, `Papers.arxiv_2610_37795.zeroPadSignal`,
  `Papers.arxiv_2610_37795.observationBuffer`: causal frame geometry.
* `Papers.arxiv_2610_37795.maxState`, `Papers.arxiv_2610_37795.windowSupport`: discrete
  memory state capacity and physical window length.
* `Papers.arxiv_2610_37795.IsCandidateTaper`: right-aligned unit-sum taper predicate.
* `Papers.arxiv_2610_37795.TransitionAction`, `Papers.arxiv_2610_37795.isAdmissibleTransition`,
  `Papers.arxiv_2610_37795.IsAdmissibleSchedule`,
  `Papers.arxiv_2610_37795.admissibleSchedules`,
  `Papers.arxiv_2610_37795.boundedSwitchSchedules`: causal window schedule classes.

## Source correspondence

* `paper.tex`, Section II (lines 70–138):
  - Eq. (1) (`paper.tex:76`): `frameBoundary`.
  - Eq. (2) (`paper.tex:81`): `zeroPadSignal`, `observationBuffer`.
  - Eq. (3) (`paper.tex:91`): `maxState`, `windowSupport`.
  - Eq. (5) (`paper.tex:102`): `IsCandidateTaper`.
  - Eq. (9) (`paper.tex:130`): `TransitionAction`, `isAdmissibleTransition`,
    `IsAdmissibleSchedule`, `admissibleSchedules`, `boundedSwitchSchedules`.

## Formalization notes
None.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2610_37795

/-! ### Causal Frame Geometry and Observation Buffer -/

/-- Terminal sample boundary $n_m = m H$ of analysis frame $m$ advancing at hop size $H$. -/
def frameBoundary (H m : ℕ) : ℕ := m * H

/-- Function-level definitional formula for `frameBoundary`. -/
theorem frameBoundary_def (H : ℕ) : frameBoundary H = fun m ↦ m * H := by rfl

/-- Pointwise evaluation formula for `frameBoundary`. -/
@[simp, grind =]
theorem frameBoundary_apply (H m : ℕ) : frameBoundary H m = m * H := by rfl

/-- Frame $0$ terminates at sample index $0$. -/
theorem frameBoundary_zero (H : ℕ) : frameBoundary H 0 = 0 := by simp [frameBoundary]

/-- Frame $1$ terminates at sample index $H$. -/
theorem frameBoundary_one (H : ℕ) : frameBoundary H 1 = H := by simp [frameBoundary]

/-- Advancing by one frame increments the terminal sample boundary by one hop $H$. -/
theorem frameBoundary_succ (H m : ℕ) : frameBoundary H (m + 1) = frameBoundary H m + H := by
  simp [frameBoundary, Nat.add_mul]

/-- The frame boundary $m \mapsto m H$ is monotone for every hop size $H$. -/
theorem monotone_frameBoundary (H : ℕ) : Monotone (frameBoundary H) :=
  fun _ _ hm ↦ Nat.mul_le_mul_right H hm

/-- The frame boundary $m \mapsto m H$ is strictly increasing whenever $H > 0$. -/
theorem strictMono_frameBoundary {H : ℕ} (hH : 0 < H) : StrictMono (frameBoundary H) :=
  fun _ _ hm ↦ Nat.mul_lt_mul_of_pos_right hm hH

/-- Causal zero-padding of a discrete-time signal $x \colon \mathbb{N} \to \mathbb{R}$ to integer
time indices $n \in \mathbb{Z}$, returning $x[n]$ for $n \ge 0$ and $0$ for $n < 0$. -/
def zeroPadSignal (x : ℕ → ℝ) (n : ℤ) : ℝ := if 0 ≤ n then x n.toNat else 0

/-- Function-level definitional formula for `zeroPadSignal`. -/
theorem zeroPadSignal_def (x : ℕ → ℝ) :
    zeroPadSignal x = fun n : ℤ ↦ if 0 ≤ n then x n.toNat else 0 := by rfl

/-- Pointwise evaluation formula for `zeroPadSignal`. -/
@[simp, grind =]
theorem zeroPadSignal_apply (x : ℕ → ℝ) (n : ℤ) :
    zeroPadSignal x n = if 0 ≤ n then x n.toNat else 0 := by rfl

/-- On natural-number sample indices, `zeroPadSignal` agrees with the original signal $x$. -/
theorem zeroPadSignal_natCast (x : ℕ → ℝ) (n : ℕ) : zeroPadSignal x (n : ℤ) = x n := by
  simp [zeroPadSignal]

/-- Evaluation of `zeroPadSignal` on a nonnegative integer index $n \ge 0$. -/
theorem zeroPadSignal_of_nonneg (x : ℕ → ℝ) {n : ℤ} (hn : 0 ≤ n) :
    zeroPadSignal x n = x n.toNat := by simp [zeroPadSignal, hn]

/-- On negative sample indices $n < 0$, `zeroPadSignal` returns $0$. -/
theorem zeroPadSignal_of_neg (x : ℕ → ℝ) {n : ℤ} (hn : n < 0) : zeroPadSignal x n = 0 := by
  have hnot : ¬(0 ≤ n) := not_le.mpr hn
  simp [zeroPadSignal, hnot]

/-- The causal $N$-sample lookback observation buffer
$\mathbf{x}_m = [x[n_m - N], x[n_m - N + 1], \dots, x[n_m - 1]]^T \in \mathbb{R}^N$ at frame $m$,
with zero-padding applied for negative sample indices. -/
def observationBuffer (H N : ℕ) (x : ℕ → ℝ) (m : ℕ) (ν : Fin N) : ℝ :=
  zeroPadSignal x ((frameBoundary H m : ℤ) - (N : ℤ) + (ν.1 : ℤ))

/-- Function-level definitional formula for `observationBuffer`. -/
theorem observationBuffer_def (H N : ℕ) (x : ℕ → ℝ) (m : ℕ) :
    observationBuffer H N x m =
      fun ν : Fin N ↦ zeroPadSignal x ((frameBoundary H m : ℤ) - (N : ℤ) + (ν.1 : ℤ)) := by rfl

/-- Pointwise evaluation formula for `observationBuffer`. -/
@[simp, grind =]
theorem observationBuffer_apply (H N : ℕ) (x : ℕ → ℝ) (m : ℕ) (ν : Fin N) :
    observationBuffer H N x m ν =
      zeroPadSignal x ((frameBoundary H m : ℤ) - (N : ℤ) + (ν.1 : ℤ)) := by rfl

/-- When $n_m + \nu \ge N$, entry $\nu$ of the causal observation buffer evaluates directly to the
unpadded signal sample $x[n_m + \nu - N]$. -/
theorem observationBuffer_eq_signal (H N : ℕ) (x : ℕ → ℝ) (m : ℕ) (ν : Fin N)
    (h : N ≤ frameBoundary H m + ν.1) :
    observationBuffer H N x m ν = x (frameBoundary H m + ν.1 - N) := by
  rw [observationBuffer_apply]
  have hcast : ((frameBoundary H m : ℤ) - (N : ℤ) + (ν.1 : ℤ)) =
      ((frameBoundary H m + ν.1 - N : ℕ) : ℤ) := by omega
  rw [hcast, zeroPadSignal_natCast]

/-- When $n_m + \nu < N$, entry $\nu$ of the causal observation buffer lies before sample index $0$
and evaluates to $0$ by causal zero-padding. -/
theorem observationBuffer_eq_zero_of_lt (H N : ℕ) (x : ℕ → ℝ) (m : ℕ) (ν : Fin N)
    (h : frameBoundary H m + ν.1 < N) : observationBuffer H N x m ν = 0 := by
  rw [observationBuffer_apply, zeroPadSignal_of_neg]; omega

/-- Sliding lookback shift property of the observation buffer: advancing from frame $m$ to frame
$m + 1$ shifts the buffer left by one hop $H$. -/
theorem observationBuffer_succ_shift (H N : ℕ) (x : ℕ → ℝ) (m : ℕ) (ν : Fin N)
    (hν : ν.1 + H < N) :
    observationBuffer H N x (m + 1) ν = observationBuffer H N x m ⟨ν.1 + H, hν⟩ := by
  simp only [observationBuffer_apply, frameBoundary_succ]; congr 1; push_cast; omega

/-! ### Resolution States and Physical Window Supports -/

/-- Maximum memory state $s_{\max} = \lfloor N / H \rfloor - 1$ fitting within an observation
buffer of length $N$ at hop size $H$. -/
def maxState (N H : ℕ) : ℕ := N / H - 1

/-- Function-level definitional formula for `maxState`. -/
theorem maxState_def (N : ℕ) : maxState N = fun H ↦ N / H - 1 := by rfl

/-- Pointwise evaluation formula for `maxState`. -/
@[simp, grind =]
theorem maxState_apply (N H : ℕ) : maxState N H = N / H - 1 := by rfl

/-- When $0 < H \le N$, the total number of resolution states is
$s_{\max} + 1 = \lfloor N / H \rfloor$. -/
theorem maxState_add_one {N H : ℕ} (hH : 0 < H) (hHN : H ≤ N) : maxState N H + 1 = N / H := by
  rw [maxState_apply, Nat.sub_add_cancel (Nat.div_pos hHN hH)]

/-- Physical window support duration $L_s = (s + 1) H$ (in samples) associated with discrete
memory state $s \in \mathbb{N}$ at hop size $H$. -/
def windowSupport (H s : ℕ) : ℕ := (s + 1) * H

/-- Function-level definitional formula for `windowSupport`. -/
theorem windowSupport_def (H : ℕ) : windowSupport H = fun s ↦ (s + 1) * H := by rfl

/-- Pointwise evaluation formula for `windowSupport`. -/
@[simp, grind =]
theorem windowSupport_apply (H s : ℕ) : windowSupport H s = (s + 1) * H := by rfl

/-- Baseline state $s = 0$ has single-hop physical window support $L_0 = H$. -/
theorem windowSupport_zero (H : ℕ) : windowSupport H 0 = H := by simp [windowSupport]

/-- Incrementing the memory state $s \mapsto s + 1$ extends the physical window support by one hop:
$L_{s+1} = L_s + H$. -/
theorem windowSupport_succ (H s : ℕ) : windowSupport H (s + 1) = windowSupport H s + H := by
  simp [windowSupport, Nat.add_mul]

/-- The physical window support $s \mapsto L_s$ is monotone in the state $s$. -/
theorem monotone_windowSupport (H : ℕ) : Monotone (windowSupport H) :=
  fun _ _ hs ↦ Nat.mul_le_mul_right H (Nat.add_le_add_right hs 1)

/-- The physical window support $s \mapsto L_s$ is strictly increasing in $s$ whenever $H > 0$. -/
theorem strictMono_windowSupport {H : ℕ} (hH : 0 < H) : StrictMono (windowSupport H) :=
  fun _ _ hs ↦ Nat.mul_lt_mul_of_pos_right (Nat.add_lt_add_right hs 1) hH

/-- Every candidate window support $L_s = (s + 1) H$ spans at least one hop $H$. -/
theorem le_windowSupport (H s : ℕ) : H ≤ windowSupport H s :=
  Nat.le_mul_of_pos_left H (Nat.succ_pos s)

/-- Every candidate window support $L_s$ is strictly positive whenever $H > 0$. -/
theorem windowSupport_pos {H : ℕ} (hH : 0 < H) (s : ℕ) : 0 < windowSupport H s :=
  lt_of_lt_of_le hH (le_windowSupport H s)

/-- Whenever the hop size satisfies $H \ge 2$, every candidate window support satisfies
$L_s \ge 2$. -/
theorem two_le_windowSupport {H : ℕ} (hH : 2 ≤ H) (s : ℕ) : 2 ≤ windowSupport H s :=
  le_trans hH (le_windowSupport H s)

/-- For every admissible resolution state $s \le s_{\max}$ (with $0 < H \le N$), the physical
window support $L_s = (s + 1) H$ fits inside the observation buffer length $N$. -/
theorem windowSupport_le_of_le_maxState {N H s : ℕ} (hH : 0 < H) (hHN : H ≤ N)
    (hs : s ≤ maxState N H) : windowSupport H s ≤ N := by
  have h1 : s + 1 ≤ N / H := by rw [← maxState_add_one hH hHN]; exact Nat.add_le_add_right hs 1
  exact le_trans (Nat.mul_le_mul_right H h1) (Nat.div_mul_le_self N H)

/-! ### Right-Aligned Candidate Tapers -/

/-- Specification of a causal right-aligned candidate taper $\mathbf{w}_L \in \mathbb{R}^N$ of
active support length $L \le N$: $\mathbf{w}_L$ vanishes on the inactive prefix
$0 \le \nu < N - L$, is strictly positive on the active suffix $N - L \le \nu < N$, and is
normalized to unit sum $\sum_{\nu=0}^{N-1} w_L[\nu] = 1$. -/
structure IsCandidateTaper (N L : ℕ) (w : Fin N → ℝ) : Prop where
  /-- The active physical support length $L$ does not exceed the buffer length $N$. -/
  le_length : L ≤ N
  /-- The taper vanishes on the inactive prefix $0 \le \nu < N - L$. -/
  zero_of_lt : ∀ ν : Fin N, ν.1 < N - L → w ν = 0
  /-- The taper is strictly positive on the active rightmost support $N - L \le \nu < N$. -/
  pos_of_ge : ∀ ν : Fin N, N - L ≤ ν.1 → 0 < w ν
  /-- The taper is normalized to unit $L^1$ sum across the $N$-sample buffer. -/
  sum_eq_one : ∑ ν : Fin N, w ν = 1

/-- Characterization of `IsCandidateTaper` as a conjunction of its four defining conditions. -/
theorem isCandidateTaper_iff (N L : ℕ) (w : Fin N → ℝ) :
    IsCandidateTaper N L w ↔ L ≤ N ∧ (∀ ν : Fin N, ν.1 < N - L → w ν = 0) ∧
      (∀ ν : Fin N, N - L ≤ ν.1 → 0 < w ν) ∧ ∑ ν : Fin N, w ν = 1 :=
  ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩, fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩

/-- Every candidate taper is componentwise nonnegative across the entire buffer. -/
theorem IsCandidateTaper.nonneg {N L : ℕ} {w : Fin N → ℝ} (hw : IsCandidateTaper N L w)
    (ν : Fin N) : 0 ≤ w ν := by
  by_cases hν : ν.1 < N - L
  · rw [hw.zero_of_lt ν hν]
  · exact le_of_lt (hw.pos_of_ge ν (not_lt.mp hν))

/-- Every entry of a candidate taper is bounded above by $1$. -/
theorem IsCandidateTaper.le_one {N L : ℕ} {w : Fin N → ℝ} (hw : IsCandidateTaper N L w)
    (ν : Fin N) : w ν ≤ 1 := by
  rw [← hw.sum_eq_one]
  exact Finset.single_le_sum (fun μ _ ↦ hw.nonneg μ) (Finset.mem_univ ν)

/-- Relative-offset positivity of a candidate taper on its active support:
$w_L[N - L + \ell] > 0$ for all $0 \le \ell < L$. -/
theorem IsCandidateTaper.pos_active {N L : ℕ} {w : Fin N → ℝ} (hw : IsCandidateTaper N L w)
    (ℓ : ℕ) (hℓ : ℓ < L) : 0 < w ⟨N - L + ℓ, by have := hw.le_length; omega⟩ :=
  hw.pos_of_ge ⟨N - L + ℓ, by have := hw.le_length; omega⟩ (Nat.le_add_right (N - L) ℓ)

/-- Because every resolution state $s$ has support $L_s = (s + 1) H \ge H$, any candidate taper for
state $s$ is strictly positive over the newest hop $N - H \le \nu < N$. -/
theorem IsCandidateTaper.pos_newest_hop {N H s : ℕ} {w : Fin N → ℝ}
    (hw : IsCandidateTaper N (windowSupport H s) w) (ν : Fin N) (hν : N - H ≤ ν.1) :
    0 < w ν := by
  have hH : H ≤ windowSupport H s := le_windowSupport H s
  exact hw.pos_of_ge ν (by omega)

/-- The sum of a candidate taper restricted to its active suffix $N - L \le \nu < N$ equals $1$. -/
theorem IsCandidateTaper.sum_active_eq_one {N L : ℕ} {w : Fin N → ℝ}
    (hw : IsCandidateTaper N L w) :
    ∑ ν ∈ Finset.univ.filter (fun ν : Fin N ↦ N - L ≤ ν.1), w ν = 1 := by
  rw [← hw.sum_eq_one]
  refine Finset.sum_subset (Finset.filter_subset _ _) fun ν _ hnot ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnot
  exact hw.zero_of_lt ν hnot

/-! ### Ternary Transition Actions and Admissible Window Schedules -/

/-- The ternary transition actions governing window-duration evolution between consecutive frames:
`reset` ($s_{m+1} = 0$), `grow` ($s_{m+1} = s_m + 1$), and `maintain` ($s_{m+1} = s_m$). -/
inductive TransitionAction : Type
  | reset : TransitionAction
  | grow : TransitionAction
  | maintain : TransitionAction
  deriving DecidableEq

instance : Fintype TransitionAction where
  elems := {.reset, .grow, .maintain}
  complete a := by cases a <;> decide

private lemma univ_transitionAction :
    (Finset.univ : Finset TransitionAction) = {.reset, .grow, .maintain} := rfl

/-- Product over the ternary transition-action alphabet decomposes into `reset`, `grow`, and
`maintain` factors. -/
theorem prod_transitionAction {α : Type*} [CommMonoid α] (f : TransitionAction → α) :
    ∏ a : TransitionAction, f a = f .reset * f .grow * f .maintain := by
  rw [univ_transitionAction]; simp [mul_assoc]

/-- Sum over the ternary transition-action alphabet decomposes into `reset`, `grow`, and
`maintain` terms. -/
theorem sum_transitionAction {α : Type*} [AddCommMonoid α] (f : TransitionAction → α) :
    ∑ a : TransitionAction, f a = f .reset + f .grow + f .maintain := by
  rw [univ_transitionAction]; simp [add_assoc]

/-- A frame-to-frame resolution state transition $s \to s'$ is causally admissible if it maintains
the current duration ($s' = s$), grows by one hop ($s' = s + 1$), or resets to the single-hop
baseline ($s' = 0$). -/
def isAdmissibleTransition {s_max : ℕ} (s next : Fin (s_max + 1)) : Prop :=
  next.1 = s.1 ∨ next.1 = s.1 + 1 ∨ next.1 = 0

/-- Function-level definitional formula for `isAdmissibleTransition`. -/
theorem isAdmissibleTransition_def {s_max : ℕ} (s next : Fin (s_max + 1)) :
    isAdmissibleTransition s next = (next.1 = s.1 ∨ next.1 = s.1 + 1 ∨ next.1 = 0) := by rfl

/-- Pointwise characterization of `isAdmissibleTransition`. -/
@[simp, grind =]
theorem isAdmissibleTransition_iff {s_max : ℕ} {s next : Fin (s_max + 1)} :
    isAdmissibleTransition s next ↔ next.1 = s.1 ∨ next.1 = s.1 + 1 ∨ next.1 = 0 := by rfl

instance {s_max : ℕ} : DecidableRel (@isAdmissibleTransition s_max) :=
  fun s next ↦ inferInstanceAs (Decidable (next.1 = s.1 ∨ next.1 = s.1 + 1 ∨ next.1 = 0))

/-- Maintaining the current state is always causally admissible. -/
theorem isAdmissibleTransition_refl {s_max : ℕ} (s : Fin (s_max + 1)) :
    isAdmissibleTransition s s := Or.inl rfl

/-- Resetting to state $0$ is always causally admissible. -/
theorem isAdmissibleTransition_zero_right {s_max : ℕ} (s : Fin (s_max + 1)) :
    isAdmissibleTransition s 0 := Or.inr (Or.inr rfl)

/-- A window schedule $\tau = (s_1, \dots, s_M)$ over $M$ frames is causally admissible if every
consecutive transition $s_m \to s_{m+1}$ is an admissible maintain, grow, or reset step. -/
def IsAdmissibleSchedule {s_max M : ℕ} (τ : Fin M → Fin (s_max + 1)) : Prop :=
  ∀ (m : ℕ) (hm : m + 1 < M),
    isAdmissibleTransition (τ ⟨m, Nat.lt_of_succ_lt hm⟩) (τ ⟨m + 1, hm⟩)

/-- Function-level definitional formula for `IsAdmissibleSchedule`. -/
theorem isAdmissibleSchedule_def {s_max M : ℕ} (τ : Fin M → Fin (s_max + 1)) :
    IsAdmissibleSchedule τ =
      ∀ (m : ℕ) (hm : m + 1 < M),
        isAdmissibleTransition (τ ⟨m, Nat.lt_of_succ_lt hm⟩) (τ ⟨m + 1, hm⟩) := by rfl

/-- Pointwise characterization of `IsAdmissibleSchedule`. -/
theorem isAdmissibleSchedule_iff {s_max M : ℕ} {τ : Fin M → Fin (s_max + 1)} :
    IsAdmissibleSchedule τ ↔
      ∀ (m : ℕ) (hm : m + 1 < M),
        isAdmissibleTransition (τ ⟨m, Nat.lt_of_succ_lt hm⟩) (τ ⟨m + 1, hm⟩) := by rfl

/-- Finite-index characterization of `IsAdmissibleSchedule` over `Fin (M - 1)`. -/
theorem isAdmissibleSchedule_iff_fin {s_max M : ℕ} (τ : Fin M → Fin (s_max + 1)) :
    IsAdmissibleSchedule τ ↔
      ∀ i : Fin (M - 1),
        isAdmissibleTransition (τ ⟨i.1, by omega⟩) (τ ⟨i.1 + 1, by omega⟩) :=
  ⟨fun h i ↦ h i.1 (by omega), fun h m hm ↦ h ⟨m, by omega⟩⟩

instance {s_max M : ℕ} : DecidablePred (@IsAdmissibleSchedule s_max M) :=
  fun τ ↦ decidable_of_iff _ (isAdmissibleSchedule_iff_fin τ).symm

/-- The finite set $\mathcal{T}_M$ of all causally admissible window schedules of length $M$. -/
def admissibleSchedules (s_max M : ℕ) : Finset (Fin M → Fin (s_max + 1)) :=
  Finset.univ.filter IsAdmissibleSchedule

/-- Definitional formula for `admissibleSchedules`. -/
theorem admissibleSchedules_def (s_max M : ℕ) :
    admissibleSchedules s_max M = Finset.univ.filter IsAdmissibleSchedule := by rfl

/-- Membership characterization for `admissibleSchedules`. -/
@[simp, grind =]
theorem mem_admissibleSchedules {s_max M : ℕ} {τ : Fin M → Fin (s_max + 1)} :
    τ ∈ admissibleSchedules s_max M ↔ IsAdmissibleSchedule τ := by simp [admissibleSchedules]

/-- The static window schedule that maintains a fixed window state $s^*$ across all $M$ frames. -/
def constSchedule {s_max : ℕ} (M : ℕ) (sStar : Fin (s_max + 1)) : Fin M → Fin (s_max + 1) :=
  fun _ ↦ sStar

/-- Function-level definitional formula for `constSchedule`. -/
theorem constSchedule_def {s_max : ℕ} (M : ℕ) (sStar : Fin (s_max + 1)) :
    constSchedule M sStar = fun _ ↦ sStar := by rfl

/-- Pointwise evaluation formula for `constSchedule`. -/
@[simp, grind =]
theorem constSchedule_apply {s_max M : ℕ} (sStar : Fin (s_max + 1)) (m : Fin M) :
    constSchedule M sStar m = sStar := by rfl

/-- Every constant schedule is causally admissible. -/
@[simp]
theorem isAdmissibleSchedule_constSchedule {s_max M : ℕ} (sStar : Fin (s_max + 1)) :
    IsAdmissibleSchedule (constSchedule M sStar) := by intro _ _; simp [constSchedule]

/-- Every constant schedule belongs to `admissibleSchedules`. -/
theorem constSchedule_mem_admissibleSchedules {s_max M : ℕ} (sStar : Fin (s_max + 1)) :
    constSchedule M sStar ∈ admissibleSchedules s_max M := by simp

/-- The admissible schedule set $\mathcal{T}_M$ is always nonempty. -/
theorem admissibleSchedules_nonempty (s_max M : ℕ) : (admissibleSchedules s_max M).Nonempty :=
  ⟨constSchedule M 0, constSchedule_mem_admissibleSchedules 0⟩

/-- The canonical ternary transition action executed by schedule $\tau$ at transition step
$i \in \{0, \dots, M - 2\}$. -/
def stepAction {s_max M : ℕ} (τ : Fin M → Fin (s_max + 1)) (i : Fin (M - 1)) : TransitionAction :=
  let s := τ ⟨i.1, by omega⟩
  let next := τ ⟨i.1 + 1, by omega⟩
  if next = s then .maintain else if next.1 = s.1 + 1 then .grow else .reset

/-- Definitional formula for `stepAction`. -/
theorem stepAction_def {s_max M : ℕ} (τ : Fin M → Fin (s_max + 1)) (i : Fin (M - 1)) :
    stepAction τ i =
      let s := τ ⟨i.1, by omega⟩
      let next := τ ⟨i.1 + 1, by omega⟩
      if next = s then .maintain else if next.1 = s.1 + 1 then .grow else .reset := by rfl

/-- `stepAction τ i = .maintain` if and only if frame $i + 1$ keeps the same state as frame $i$. -/
@[simp]
theorem stepAction_eq_maintain_iff {s_max M : ℕ} (τ : Fin M → Fin (s_max + 1)) (i : Fin (M - 1)) :
    stepAction τ i = .maintain ↔ τ ⟨i.1 + 1, by omega⟩ = τ ⟨i.1, by omega⟩ := by
  dsimp [stepAction]
  split_ifs with h1
  · exact iff_of_true rfl h1
  · exact iff_of_false (by decide) h1
  · exact iff_of_false (by decide) h1

/-- The number of times transition action $a \in \mathcal{A}$ occurs along schedule $\tau$ over
its $M - 1$ frame transitions. -/
def actionCount {s_max M : ℕ} (τ : Fin M → Fin (s_max + 1)) (a : TransitionAction) : ℕ :=
  (Finset.univ.filter (fun i : Fin (M - 1) ↦ stepAction τ i = a)).card

/-- Definitional formula for `actionCount`. -/
theorem actionCount_def {s_max M : ℕ} (τ : Fin M → Fin (s_max + 1)) (a : TransitionAction) :
    actionCount τ a = (Finset.univ.filter (fun i : Fin (M - 1) ↦ stepAction τ i = a)).card := by
  rfl

/-- The number of non-maintain transitions (resolution changes) along schedule $\tau$. -/
def numResolutionChanges {s_max M : ℕ} (τ : Fin M → Fin (s_max + 1)) : ℕ :=
  (Finset.univ.filter (fun i : Fin (M - 1) ↦ τ ⟨i.1 + 1, by omega⟩ ≠ τ ⟨i.1, by omega⟩)).card

/-- Definitional formula for `numResolutionChanges`. -/
theorem numResolutionChanges_def {s_max M : ℕ} (τ : Fin M → Fin (s_max + 1)) :
    numResolutionChanges τ =
      (Finset.univ.filter
        (fun i : Fin (M - 1) ↦ τ ⟨i.1 + 1, by omega⟩ ≠ τ ⟨i.1, by omega⟩)).card := by rfl

/-- The action counts for `reset`, `grow`, and `maintain` sum to the total number of transitions
$M - 1$. -/
theorem actionCount_reset_add_grow_add_maintain {s_max M : ℕ} (τ : Fin M → Fin (s_max + 1)) :
    actionCount τ .reset + actionCount τ .grow + actionCount τ .maintain = M - 1 := by
  have hsum : ∑ a : TransitionAction, actionCount τ a = M - 1 := by
    unfold actionCount
    have hcard := Finset.card_eq_sum_card_fiberwise
      (f := stepAction τ) (s := (Finset.univ : Finset (Fin (M - 1))))
      (t := (Finset.univ : Finset TransitionAction)) (fun _ _ ↦ Finset.mem_univ _)
    simpa using hcard.symm
  rw [← sum_transitionAction (actionCount τ), hsum]

/-- The number of resolution changes along an $M$-frame schedule is at most $M - 1$. -/
theorem numResolutionChanges_le {s_max M : ℕ} (τ : Fin M → Fin (s_max + 1)) :
    numResolutionChanges τ ≤ M - 1 := by
  unfold numResolutionChanges; exact (Finset.card_filter_le _ _).trans (by simp)

/-- The number of `maintain` transitions plus the number of resolution changes equals $M - 1$. -/
theorem actionCount_maintain_add_numResolutionChanges {s_max M : ℕ}
    (τ : Fin M → Fin (s_max + 1)) :
    actionCount τ .maintain + numResolutionChanges τ = M - 1 := by
  unfold actionCount numResolutionChanges
  simp only [stepAction_eq_maintain_iff, ne_eq]
  have h := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin (M - 1))))
    (p := fun i : Fin (M - 1) ↦ τ ⟨i.1 + 1, by omega⟩ = τ ⟨i.1, by omega⟩)
  simpa using h

/-- The number of `maintain` transitions equals $(M - 1)$ minus the number of resolution
changes. -/
theorem actionCount_maintain_eq {s_max M : ℕ} (τ : Fin M → Fin (s_max + 1)) :
    actionCount τ .maintain = (M - 1) - numResolutionChanges τ := by
  have h := actionCount_maintain_add_numResolutionChanges τ; omega

/-- The non-maintain action counts (`reset` and `grow`) sum to `numResolutionChanges τ`. -/
theorem actionCount_reset_add_grow_eq {s_max M : ℕ} (τ : Fin M → Fin (s_max + 1)) :
    actionCount τ .reset + actionCount τ .grow = numResolutionChanges τ := by
  have h1 := actionCount_reset_add_grow_add_maintain τ
  have h2 := actionCount_maintain_add_numResolutionChanges τ
  omega

/-- Constant schedules execute zero resolution changes. -/
@[simp]
theorem numResolutionChanges_constSchedule {s_max M : ℕ} (sStar : Fin (s_max + 1)) :
    numResolutionChanges (constSchedule M sStar) = 0 := by
  simp [numResolutionChanges, constSchedule]

/-- The hindsight comparison class $\mathcal{T}_{k,M} \subseteq \mathcal{T}_M$ of causally
admissible window schedules with at most $k$ non-maintain transitions over $M$ frames. -/
def boundedSwitchSchedules (s_max k M : ℕ) : Finset (Fin M → Fin (s_max + 1)) :=
  (admissibleSchedules s_max M).filter (fun τ ↦ numResolutionChanges τ ≤ k)

/-- Definitional formula for `boundedSwitchSchedules`. -/
theorem boundedSwitchSchedules_def (s_max k M : ℕ) :
    boundedSwitchSchedules s_max k M =
      (admissibleSchedules s_max M).filter (fun τ ↦ numResolutionChanges τ ≤ k) := by rfl

/-- Membership characterization for `boundedSwitchSchedules`. -/
@[simp, grind =]
theorem mem_boundedSwitchSchedules {s_max k M : ℕ} {τ : Fin M → Fin (s_max + 1)} :
    τ ∈ boundedSwitchSchedules s_max k M ↔
      IsAdmissibleSchedule τ ∧ numResolutionChanges τ ≤ k := by simp [boundedSwitchSchedules]

/-- Every bounded-switch schedule is causally admissible. -/
theorem boundedSwitchSchedules_subset_admissibleSchedules (s_max k M : ℕ) :
    boundedSwitchSchedules s_max k M ⊆ admissibleSchedules s_max M := Finset.filter_subset _ _

/-- Every constant schedule belongs to `boundedSwitchSchedules s_max k M`. -/
theorem constSchedule_mem_boundedSwitchSchedules {s_max k M : ℕ} (sStar : Fin (s_max + 1)) :
    constSchedule M sStar ∈ boundedSwitchSchedules s_max k M := by simp

/-- The bounded-switch schedule class $\mathcal{T}_{k,M}$ is always nonempty. -/
theorem boundedSwitchSchedules_nonempty (s_max k M : ℕ) :
    (boundedSwitchSchedules s_max k M).Nonempty :=
  ⟨constSchedule M 0, constSchedule_mem_boundedSwitchSchedules 0⟩

attribute [nolint defsWithUnderscore]
  frameBoundary zeroPadSignal observationBuffer maxState windowSupport
  instDecidableEqTransitionAction instFintypeTransitionAction
  isAdmissibleTransition instDecidableRelFinHAddNatOfNatIsAdmissibleTransition
  IsAdmissibleSchedule instDecidablePredForallFinHAddNatOfNatIsAdmissibleSchedule
  admissibleSchedules constSchedule stepAction actionCount
  numResolutionChanges boundedSwitchSchedules

end Papers.arxiv_2610_37795
