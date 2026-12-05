module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piotr Fryzlewicz, "LABS: Extending the
   scope of binary segmentation via a look-ahead device", arXiv:2608.21122 (v1),
   https://arxiv.org/abs/2608.21122. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Data.Finset.Interval

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Contrast Functions and Discrete Hinge Projections for LABS

This module formalizes the continuous piecewise-linear signal model, the two-kink trap
signal, the CUSUM and continuous piecewise-linear generalized likelihood ratio (GLR)
contrast vectors and statistics, and the closed-form discrete orthogonal projection of
hinge functions onto the orthogonal complement of affine functions on a discrete window.

## Main declarations
- `windowSet`, `plCandidateSet`, `cusumCandidateSet`, `edgeDist`, `hinge`: index sets,
  boundary distance, and discrete hinge functions on half-open windows $(s, e]$.
- `segStart`, `segEnd`, `IsContinuousPiecewiseLinear`, `trapSignal`: continuous
  piecewise-linear signal model, equivalence with affine-plus-hinge expansions
  (`IsContinuousPiecewiseLinear.eq_affine_add_hinges`,
  `isContinuousPiecewiseLinear_of_affine_add_hinges`), and the two-kink trap signal
  (`isContinuousPiecewiseLinear_trapSignal`).
- `cusumContrast`, `contrastAlpha`, `contrastBeta`, `contrastVec`, `linContrast`:
  CUSUM contrast and continuous piecewise-linear GLR contrast vector and statistic.
- `windowConstVec`, `windowLinVec`, `windowAffineSubspace`, `localHingeVec`,
  `projHingeVec`: orthogonal projection of discrete hinges onto the orthogonal complement
  of affine vectors on `EuclideanSpace ℝ (Fin m)`.
- `projHingeVec_apply`, `normSq_projHingeVec_eq`, `contrastVec_eq_neg_unitProjHingeVec`,
  `sum_sq_contrastVec_eq_one`, `sum_contrastVec_eq_zero`, `sum_mul_contrastVec_eq_zero`,
  `linContrast_add_affine`: closed-form coordinates, exact squared norm, unit-norm
  identification with $\phi^b_{(s,e]}$, and affine invariance of the contrast.

## Source correspondence
Formalizes Section 2 (`\ref{sec:motivation}`, equations `\eqref{eq:model}`--`\eqref{eq:trap}`)
and the discrete projection foundation of Supplement Section S2 (`\ref{sup:toolkit}`,
Lemma `\ref{lem:lev}` equation `\eqref{eq:normexact}`) of Piotr Fryzlewicz,
*"LABS: Extending the scope of binary segmentation via a look-ahead device"*,
`arXiv:2608.21122v1`.

## Formalization Notes
None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2608_21122

section IndexSets

/-- The observation index set $\{s + 1, \ldots, e\}$ of the half-open window $(s, e]$. -/
def windowSet (s e : ℕ) : Finset ℕ :=
  Finset.Icc (s + 1) e

/-- Definitional unfolding lemma for `windowSet`. -/
theorem windowSet_def (s e : ℕ) : windowSet s e = Finset.Icc (s + 1) e :=
  rfl

/-- Membership characterization for `windowSet s e`. -/
@[simp, grind =]
theorem mem_windowSet {s e t : ℕ} : t ∈ windowSet s e ↔ s + 1 ≤ t ∧ t ≤ e :=
  Finset.mem_Icc

/-- Cardinality of `windowSet s e`. -/
@[simp, grind =]
theorem card_windowSet (s e : ℕ) : (windowSet s e).card = e - s := by
  simp only [windowSet, Nat.card_Icc]
  omega

/-- Re-indexes a sum over `windowSet s e` as a sum over `Fin (e - s)` via $i \mapsto s + i + 1$. -/
theorem sum_windowSet_eq_sum_fin {α : Type*} [AddCommMonoid α] (s e : ℕ) (f : ℕ → α) :
    ∑ t ∈ windowSet s e, f t = ∑ i : Fin (e - s), f (s + i.1 + 1) := by
  refine Finset.sum_bij' (fun t ht ↦ ⟨t - (s + 1), by rw [mem_windowSet] at ht; omega⟩)
    (fun i _ ↦ s + i.1 + 1) ?_ ?_ ?_ ?_ ?_
  · intro t ht
    simp
  · intro i _
    rw [mem_windowSet]
    omega
  · intro t ht
    rw [mem_windowSet] at ht
    dsimp
    omega
  · intro i _
    ext
    dsimp
    omega
  · intro t ht
    rw [mem_windowSet] at ht
    congr 1
    dsimp
    omega

/-- The valid change-point candidate set $B_{s,e} = \{s + 2, \ldots, e - 1\}$ for the
continuous piecewise-linear GLR contrast on $(s, e]$. -/
def plCandidateSet (s e : ℕ) : Finset ℕ :=
  Finset.Icc (s + 2) (e - 1)

/-- Definitional unfolding lemma for `plCandidateSet`. -/
theorem plCandidateSet_def (s e : ℕ) : plCandidateSet s e = Finset.Icc (s + 2) (e - 1) :=
  rfl

/-- Membership characterization for `plCandidateSet s e`. -/
@[simp, grind =]
theorem mem_plCandidateSet {s e b : ℕ} : b ∈ plCandidateSet s e ↔ s + 2 ≤ b ∧ b + 1 ≤ e := by
  rw [plCandidateSet, Finset.mem_Icc]
  omega

/-- Every element of `plCandidateSet s e` lies strictly inside $(s, e)$. -/
theorem plCandidateSet_subset_Ioo (s e : ℕ) : plCandidateSet s e ⊆ Finset.Ioo s e := by
  intro b hb
  rw [mem_plCandidateSet] at hb
  rw [Finset.mem_Ioo]
  omega

/-- Every element of `plCandidateSet s e` lies in `windowSet s e`. -/
theorem plCandidateSet_subset_windowSet (s e : ℕ) : plCandidateSet s e ⊆ windowSet s e := by
  intro b hb
  rw [mem_plCandidateSet] at hb
  rw [mem_windowSet]
  omega

/-- The valid change-point candidate set $\{s + 1, \ldots, e - 1\}$ for the CUSUM contrast
on $(s, e]$. -/
def cusumCandidateSet (s e : ℕ) : Finset ℕ :=
  Finset.Icc (s + 1) (e - 1)

/-- Definitional unfolding lemma for `cusumCandidateSet`. -/
theorem cusumCandidateSet_def (s e : ℕ) :
    cusumCandidateSet s e = Finset.Icc (s + 1) (e - 1) :=
  rfl

/-- Membership characterization for `cusumCandidateSet s e`. -/
@[simp, grind =]
theorem mem_cusumCandidateSet {s e b : ℕ} :
    b ∈ cusumCandidateSet s e ↔ s + 1 ≤ b ∧ b + 1 ≤ e := by
  rw [cusumCandidateSet, Finset.mem_Icc]
  omega

/-- Every element of `cusumCandidateSet s e` lies strictly inside $(s, e)$. -/
theorem cusumCandidateSet_subset_Ioo (s e : ℕ) : cusumCandidateSet s e ⊆ Finset.Ioo s e := by
  intro b hb
  rw [mem_cusumCandidateSet] at hb
  rw [Finset.mem_Ioo]
  omega

/-- Every piecewise-linear candidate location is also a CUSUM candidate location. -/
theorem plCandidateSet_subset_cusumCandidateSet (s e : ℕ) :
    plCandidateSet s e ⊆ cusumCandidateSet s e := by
  intro b hb
  rw [mem_plCandidateSet] at hb
  rw [mem_cusumCandidateSet]
  omega

/-- The distance $\min(b - s, e + 1 - b)$ of a candidate location $b \in B_{s,e}$ from the
nearer endpoint of the window $\{s + 1, \ldots, e\}$, and $0$ if $b \notin B_{s,e}$. -/
def edgeDist (s e b : ℕ) : ℕ :=
  if b ∈ plCandidateSet s e then min (b - s) (e + 1 - b) else 0

/-- Definitional unfolding lemma for `edgeDist`. -/
theorem edgeDist_def (s e b : ℕ) :
    edgeDist s e b = if b ∈ plCandidateSet s e then min (b - s) (e + 1 - b) else 0 :=
  rfl

/-- Explicit formula for `edgeDist s e b` when $b \in B_{s,e}$. -/
theorem edgeDist_of_mem {s e b : ℕ} (hb : b ∈ plCandidateSet s e) :
    edgeDist s e b = min (b - s) (e + 1 - b) :=
  ite_eq_left hb

/-- Vanishing of `edgeDist s e b` outside `plCandidateSet s e`. -/
@[simp, grind =]
theorem edgeDist_eq_zero_of_notMem {s e b : ℕ} (hb : b ∉ plCandidateSet s e) :
    edgeDist s e b = 0 :=
  ite_eq_right hb

/-- Any candidate $b \in B_{s,e}$ has edge distance at least $2$. -/
theorem two_le_edgeDist_of_mem {s e b : ℕ} (hb : b ∈ plCandidateSet s e) :
    2 ≤ edgeDist s e b := by
  rw [edgeDist_of_mem hb]
  rw [mem_plCandidateSet] at hb
  omega

/-- The discrete hinge function $(t - b)_+ = \max(t - b, 0)$ with knot at $b$. -/
def hinge (b t : ℕ) : ℝ :=
  max ((t : ℝ) - (b : ℝ)) 0

/-- Definitional unfolding lemma for `hinge`. -/
theorem hinge_def (b t : ℕ) : hinge b t = max ((t : ℝ) - (b : ℝ)) 0 :=
  rfl

/-- Vanishing of `hinge b t` for $t \le b$. -/
@[simp, grind =]
theorem hinge_eq_zero_of_le {b t : ℕ} (h : t ≤ b) : hinge b t = 0 := by
  rw [hinge, max_eq_right]
  have ht : (t : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr h
  linarith

/-- Linear evaluation of `hinge b t` for $b < t$. -/
@[simp, grind =]
theorem hinge_of_lt {b t : ℕ} (h : b < t) : hinge b t = (t : ℝ) - (b : ℝ) := by
  rw [hinge, max_eq_left]
  have ht : (b : ℝ) < (t : ℝ) := Nat.cast_lt.mpr h
  linarith

/-- Evaluates `hinge b t` when $b \le t$. -/
theorem hinge_of_le {b t : ℕ} (h : b ≤ t) : hinge b t = (t : ℝ) - (b : ℝ) := by
  rw [hinge, max_eq_left]
  have ht : (b : ℝ) ≤ (t : ℝ) := Nat.cast_le.mpr h
  linarith

/-- Non-negativity of the discrete hinge function. -/
theorem hinge_nonneg (b t : ℕ) : 0 ≤ hinge b t :=
  le_max_right _ _

end IndexSets

section PiecewiseLinearModel

/-- Left endpoint $\tau_j$ (with $\tau_0 = 0$) of the $j$-th linear segment
$(\tau_j, \tau_{j+1}]$ of a continuous piecewise-linear signal with $N$ knots. -/
def segStart {N : ℕ} (τ : Fin N → ℕ) (j : Fin (N + 1)) : ℕ :=
  Fin.cases 0 τ j

/-- Right endpoint $\tau_{j+1}$ (with $\tau_{N+1} = n$) of the $j$-th linear segment
$(\tau_j, \tau_{j+1}]$ of a continuous piecewise-linear signal on $\{1, \ldots, n\}$. -/
def segEnd {N : ℕ} (τ : Fin N → ℕ) (n : ℕ) (j : Fin (N + 1)) : ℕ :=
  Fin.lastCases n τ j

/-- Initial segment left endpoint $\tau_0 = 0$. -/
@[simp, grind =]
theorem segStart_zero {N : ℕ} (τ : Fin N → ℕ) : segStart τ 0 = 0 :=
  rfl

/-- Interior segment left endpoint $\tau_{j+1}$. -/
@[simp, grind =]
theorem segStart_succ {N : ℕ} (τ : Fin N → ℕ) (j : Fin N) : segStart τ j.succ = τ j :=
  rfl

/-- Final segment right endpoint $\tau_{N+1} = n$. -/
@[simp, grind =]
theorem segEnd_last {N : ℕ} (τ : Fin N → ℕ) (n : ℕ) : segEnd τ n (Fin.last N) = n :=
  Fin.lastCases_last

/-- Interior segment right endpoint $\tau_{j+1}$. -/
@[simp, grind =]
theorem segEnd_castSucc {N : ℕ} (τ : Fin N → ℕ) (n : ℕ) (j : Fin N) :
    segEnd τ n j.castSucc = τ j :=
  Fin.lastCases_castSucc j

/-- Predicate asserting that $f : \mathbb{N} \to \mathbb{R}$ is a continuous piecewise-linear
signal on $\{1, \ldots, n\}$ with $N$ strictly increasing change-points
$1 < \tau_0 < \cdots < \tau_{N-1} < n$, segment parameters $(\theta_{1,j}, \theta_{2,j})$,
continuity at each knot, and non-zero slope changes. -/
def IsContinuousPiecewiseLinear (f : ℕ → ℝ) (n N : ℕ) (τ : Fin N → ℕ)
    (θ₁ θ₂ : Fin (N + 1) → ℝ) : Prop :=
  StrictMono τ ∧
    (∀ j, 1 < τ j ∧ τ j < n) ∧
    (∀ j : Fin N,
      θ₁ j.castSucc + θ₂ j.castSucc * (τ j : ℝ) = θ₁ j.succ + θ₂ j.succ * (τ j : ℝ)) ∧
    (∀ j : Fin N, θ₂ j.castSucc ≠ θ₂ j.succ) ∧
    (∀ j : Fin (N + 1), ∀ t,
      segStart τ j < t → t ≤ segEnd τ n j → f t = θ₁ j + θ₂ j * (t : ℝ))

private lemma segStart_prefix {M : ℕ} (τ : Fin (M + 1) → ℕ) (j : Fin (M + 1)) :
    segStart (fun k : Fin M ↦ τ k.castSucc) j = segStart τ j.castSucc := by
  induction j using Fin.cases with
  | zero => rfl
  | succ k => rfl

private lemma segEnd_prefix {M : ℕ} (τ : Fin (M + 1) → ℕ) (n : ℕ) (j : Fin (M + 1)) :
    segEnd (fun k : Fin M ↦ τ k.castSucc) (τ (Fin.last M)) j = segEnd τ n j.castSucc := by
  induction j using Fin.lastCases with
  | last =>
      rw [segEnd_last, segEnd_castSucc]
  | cast k =>
      rw [segEnd_castSucc, segEnd_castSucc]

private lemma sum_slope_jumps_telescope {N : ℕ} (θ₂ : Fin (N + 1) → ℝ) :
    ∑ j : Fin N, (θ₂ j.succ - θ₂ j.castSucc) = θ₂ (Fin.last N) - θ₂ 0 := by
  induction N with
  | zero =>
      simp
  | succ M ih =>
      rw [Fin.sum_univ_castSucc]
      have hM : (∑ k : Fin M, (θ₂ k.castSucc.succ - θ₂ k.castSucc.castSucc)) =
          θ₂ (Fin.last M).castSucc - θ₂ 0 := by
        simpa [Fin.castSucc_succ] using ih (fun j ↦ θ₂ j.castSucc)
      rw [hM, show (Fin.last M).succ = Fin.last (M + 1) from rfl]
      ring

/-- Every continuous piecewise-linear signal on $\{1, \ldots, n\}$ admits a global
representation as an initial affine function plus a linear combination of discrete hinges
at its knots $\tau_j$ weighted by the slope jumps $\theta_{2,j+1} - \theta_{2,j}$. -/
theorem IsContinuousPiecewiseLinear.eq_affine_add_hinges {f : ℕ → ℝ} {n N : ℕ}
    {τ : Fin N → ℕ} {θ₁ θ₂ : Fin (N + 1) → ℝ}
    (h : IsContinuousPiecewiseLinear f n N τ θ₁ θ₂) {t : ℕ} (ht1 : 1 ≤ t) (htn : t ≤ n) :
    f t = θ₁ 0 + θ₂ 0 * (t : ℝ) +
      ∑ j : Fin N, (θ₂ j.succ - θ₂ j.castSucc) * hinge (τ j) t := by
  induction N generalizing n t with
  | zero =>
      rcases h with ⟨_, _, _, _, hseg⟩
      have h0 := hseg 0 t (by rw [segStart_zero]; exact ht1)
        (by rw [show (0 : Fin 1) = Fin.last 0 from rfl, segEnd_last]; exact htn)
      simpa using h0
  | succ M ih =>
      rcases h with ⟨hmono, hbounds, hcont, hjump, hseg⟩
      set τ' : Fin M → ℕ := fun k ↦ τ k.castSucc
      set θ₁' : Fin (M + 1) → ℝ := fun j ↦ θ₁ j.castSucc
      set θ₂' : Fin (M + 1) → ℝ := fun j ↦ θ₂ j.castSucc
      set n' : ℕ := τ (Fin.last M)
      have h' : IsContinuousPiecewiseLinear f n' M τ' θ₁' θ₂' := by
        refine ⟨fun a b hab ↦ hmono hab, fun k ↦ ?_, fun k ↦ ?_, fun k ↦ ?_, fun j u hu1 hu2 ↦ ?_⟩
        · exact ⟨(hbounds k.castSucc).1, hmono (Fin.castSucc_lt_last k)⟩
        · simpa [τ', θ₁', θ₂', Fin.castSucc_succ] using hcont k.castSucc
        · simpa [θ₂', Fin.castSucc_succ] using hjump k.castSucc
        · rw [segStart_prefix] at hu1
          rw [segEnd_prefix (n := n)] at hu2
          exact hseg j.castSucc u hu1 hu2
      by_cases hle : t ≤ n'
      · have ih_t := ih h' ht1 hle
        rw [Fin.sum_univ_castSucc, hinge_eq_zero_of_le hle, mul_zero, add_zero]
        simpa [τ', θ₁', θ₂', Fin.castSucc_succ] using ih_t
      · have hgt : n' < t := Nat.lt_of_not_ge hle
        have hn1 : 1 ≤ n' := Nat.le_of_lt (hbounds (Fin.last M)).1
        have ih_n' := ih h' hn1 le_rfl
        have hfn' : f n' = θ₁ (Fin.last M).castSucc + θ₂ (Fin.last M).castSucc * (n' : ℝ) := by
          apply hseg (Fin.last M).castSucc n'
          · cases M with
            | zero =>
                rw [show (Fin.last 0).castSucc = (0 : Fin 2) from rfl, segStart_zero]
                exact lt_trans Nat.zero_lt_one (hbounds 0).1
            | succ K =>
                rw [show (Fin.last (K + 1)).castSucc = (Fin.last K).castSucc.succ from rfl,
                  segStart_succ]
                exact hmono (Fin.castSucc_lt_last (Fin.last K))
          · rw [segEnd_castSucc]
        have hft : f t = θ₁ (Fin.last (M + 1)) + θ₂ (Fin.last (M + 1)) * (t : ℝ) := by
          apply hseg (Fin.last (M + 1)) t
          · rw [show Fin.last (M + 1) = (Fin.last M).succ from rfl, segStart_succ]
            exact hgt
          · rw [segEnd_last]
            exact htn
        have hcont_last : θ₁ (Fin.last M).castSucc + θ₂ (Fin.last M).castSucc * (n' : ℝ) =
            θ₁ (Fin.last (M + 1)) + θ₂ (Fin.last (M + 1)) * (n' : ℝ) := by
          simpa [n'] using hcont (Fin.last M)
        have hhinge_split : ∀ k : Fin M,
            hinge (τ' k) t = ((t : ℝ) - (n' : ℝ)) + hinge (τ' k) n' := by
          intro k
          have hk_lt : τ' k < n' := hmono (Fin.castSucc_lt_last k)
          rw [hinge_of_lt (lt_trans hk_lt hgt), hinge_of_lt hk_lt]
          ring
        rw [Fin.sum_univ_castSucc]
        have hsum_split :
            (∑ k : Fin M, (θ₂ k.castSucc.succ - θ₂ k.castSucc.castSucc) * hinge (τ' k) t) =
              (∑ k : Fin M, (θ₂ k.castSucc.succ - θ₂ k.castSucc.castSucc)) *
                ((t : ℝ) - (n' : ℝ)) +
              (∑ k : Fin M, (θ₂ k.castSucc.succ - θ₂ k.castSucc.castSucc) * hinge (τ' k) n') := by
          simp_rw [hhinge_split, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
        rw [hsum_split, hinge_of_lt hgt]
        have htele := sum_slope_jumps_telescope θ₂'
        simp only [θ₂', Fin.castSucc_succ, Fin.castSucc_zero] at htele
        rw [htele]
        have hsum_n' :
            (∑ k : Fin M, (θ₂ k.castSucc.succ - θ₂ k.castSucc.castSucc) * hinge (τ' k) n') =
              f n' - (θ₁ 0 + θ₂ 0 * (n' : ℝ)) := by
          have hsub : (∑ k : Fin M, (θ₂ k.castSucc.succ - θ₂ k.castSucc.castSucc) *
              hinge (τ' k) n') =
              ∑ k : Fin M, (θ₂' k.succ - θ₂' k.castSucc) * hinge (τ' k) n' := by
            simp [θ₂', Fin.castSucc_succ]
          simp only [θ₁', θ₂', Fin.castSucc_zero, Fin.castSucc_succ] at ih_n'
          rw [hsub]
          linarith [ih_n']
        rw [hsum_n', hfn', hcont_last, hft, show (Fin.last M).succ = Fin.last (M + 1) from rfl]
        ring

/-- Segment intercepts associated with an initial affine part and hinge jump weights. -/
def plIntercept (a₀ : ℝ) {N : ℕ} (τ : Fin N → ℕ) (δ : Fin N → ℝ) (j : Fin (N + 1)) : ℝ :=
  a₀ - ∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ k.1 < j.1), δ k * (τ k : ℝ)

/-- Segment slopes associated with an initial slope and hinge jump weights. -/
def plSlope (a₁ : ℝ) {N : ℕ} (δ : Fin N → ℝ) (j : Fin (N + 1)) : ℝ :=
  a₁ + ∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ k.1 < j.1), δ k

private lemma filter_lt_succ {N : ℕ} (j : Fin N) :
    Finset.univ.filter (fun k : Fin N ↦ k.1 < j.succ.1) =
      insert j (Finset.univ.filter (fun k : Fin N ↦ k.1 < j.castSucc.1)) := by
  ext k
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Fin.val_succ, Fin.val_castSucc, Fin.ext_iff]
  omega

private lemma segStart_lt_segEnd_pos {n N : ℕ} {τ : Fin N → ℕ}
    (hbounds : ∀ k : Fin N, 1 < τ k ∧ τ k < n) (j : Fin (N + 1)) {t : ℕ}
    (ht1 : segStart τ j < t) (ht2 : t ≤ segEnd τ n j) : 1 ≤ t ∧ t ≤ n := by
  have hlow : 1 ≤ t := by
    induction j using Fin.cases with
    | zero =>
        rw [segStart_zero] at ht1
        omega
    | succ k =>
        rw [segStart_succ] at ht1
        exact Nat.le_of_lt (lt_trans (hbounds k).1 ht1)
  have hhigh : t ≤ n := by
    induction j using Fin.lastCases with
    | last =>
        rwa [segEnd_last] at ht2
    | cast k =>
        rw [segEnd_castSucc] at ht2
        exact le_trans ht2 (Nat.le_of_lt (hbounds k).2)
  exact ⟨hlow, hhigh⟩

/-- Conversely, any function on $\{1, \ldots, n\}$ given by an affine baseline plus non-zero
hinges at strictly increasing interior knots $1 < \tau_0 < \cdots < \tau_{N-1} < n$ satisfies
`IsContinuousPiecewiseLinear`. -/
theorem isContinuousPiecewiseLinear_of_affine_add_hinges {f : ℕ → ℝ} {n N : ℕ}
    {τ : Fin N → ℕ} (a₀ a₁ : ℝ) (δ : Fin N → ℝ)
    (hτ : StrictMono τ) (hbounds : ∀ j : Fin N, 1 < τ j ∧ τ j < n)
    (hδ : ∀ j : Fin N, δ j ≠ 0)
    (hf : ∀ t : ℕ, 1 ≤ t → t ≤ n →
      f t = a₀ + a₁ * (t : ℝ) + ∑ j : Fin N, δ j * hinge (τ j) t) :
    ∃ θ₁ θ₂ : Fin (N + 1) → ℝ, IsContinuousPiecewiseLinear f n N τ θ₁ θ₂ := by
  refine ⟨plIntercept a₀ τ δ, plSlope a₁ δ, hτ, hbounds, ?_, ?_, ?_⟩
  · intro j
    have hj_not : j ∉ Finset.univ.filter (fun k : Fin N ↦ k.1 < j.castSucc.1) := by
      simp
    rw [plIntercept, plSlope, plIntercept, plSlope, filter_lt_succ,
      Finset.sum_insert hj_not, Finset.sum_insert hj_not]
    ring
  · intro j
    have hj_not : j ∉ Finset.univ.filter (fun k : Fin N ↦ k.1 < j.castSucc.1) := by
      simp
    rw [plSlope, plSlope, filter_lt_succ, Finset.sum_insert hj_not]
    intro heq
    have hzero : δ j = 0 := by linarith
    exact hδ j hzero
  · intro j t ht1 ht2
    rcases segStart_lt_segEnd_pos hbounds j ht1 ht2 with ⟨hlow, hhigh⟩
    rw [hf t hlow hhigh, plIntercept, plSlope]
    set S := Finset.univ.filter (fun k : Fin N ↦ k.1 < j.1)
    have hsplit : (∑ k : Fin N, δ k * hinge (τ k) t) =
        (∑ k ∈ S, δ k * hinge (τ k) t) + (∑ k ∈ Sᶜ, δ k * hinge (τ k) t) := by
      rw [← Finset.sum_sdiff (Finset.subset_univ S), add_comm]
      simp [S, Finset.sdiff_eq_inter_compl]
    have hactive : ∑ k ∈ S, δ k * hinge (τ k) t =
        (∑ k ∈ S, δ k) * (t : ℝ) - ∑ k ∈ S, δ k * (τ k : ℝ) := by
      have hterm : ∀ k ∈ S, δ k * hinge (τ k) t = δ k * (t : ℝ) - δ k * (τ k : ℝ) := by
        intro k hk
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hk
        have hkt : τ k < t := by
          induction j using Fin.cases with
          | zero =>
              simp at hk
          | succ m =>
              rw [segStart_succ] at ht1
              have hkm : k ≤ m := Fin.le_iff_val_le_val.mpr (by simp at hk ⊢; omega)
              exact lt_of_le_of_lt (hτ.monotone hkm) ht1
        rw [hinge_of_lt hkt]
        ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.sum_mul]
    have hinactive : ∑ k ∈ Sᶜ, δ k * hinge (τ k) t = 0 := by
      apply Finset.sum_eq_zero
      intro k hk
      simp only [S, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hk
      have htk : t ≤ τ k := by
        induction j using Fin.lastCases with
        | last =>
            simp at hk
            omega
        | cast m =>
            rw [segEnd_castSucc] at ht2
            have hmk : m ≤ k := Fin.le_iff_val_le_val.mpr (by simp at hk ⊢; omega)
            exact le_trans ht2 (hτ.monotone hmk)
      rw [hinge_eq_zero_of_le htk, mul_zero]
    rw [hsplit, hactive, hinactive]
    ring

/-- The two-kink continuous piecewise-linear "trap" signal on $\{1, \ldots, \tau_3\}$ with
change-points at $\tau_1$ and $\tau_2$, rising linearly from $0$ to $1$ on $[0, \tau_1]$,
staying constant at $1$ on $[\tau_1, \tau_2]$, and falling linearly to $0$ on $[\tau_2, \tau_3]$. -/
def trapSignal (τ₁ τ₂ τ₃ t : ℕ) : ℝ :=
  if t ≤ τ₁ then (t : ℝ) / (τ₁ : ℝ)
  else if t ≤ τ₂ then 1
  else ((τ₃ : ℝ) - (t : ℝ)) / ((τ₃ : ℝ) - (τ₂ : ℝ))

/-- Definitional unfolding lemma for `trapSignal`. -/
theorem trapSignal_def (τ₁ τ₂ τ₃ t : ℕ) :
    trapSignal τ₁ τ₂ τ₃ t =
      if t ≤ τ₁ then (t : ℝ) / (τ₁ : ℝ)
      else if t ≤ τ₂ then 1
      else ((τ₃ : ℝ) - (t : ℝ)) / ((τ₃ : ℝ) - (τ₂ : ℝ)) :=
  rfl

/-- For $1 < \tau_1 < \tau_2 < \tau_3$, `trapSignal τ₁ τ₂ τ₃` is a continuous
piecewise-linear signal on $\{1, \ldots, \tau_3\}$ with $2$ change-points at $\tau_1$ and
$\tau_2$. -/
theorem isContinuousPiecewiseLinear_trapSignal {τ₁ τ₂ τ₃ : ℕ}
    (h₁ : 1 < τ₁) (h₂ : τ₁ < τ₂) (h₃ : τ₂ < τ₃) :
    ∃ θ₁ θ₂ : Fin 3 → ℝ,
      IsContinuousPiecewiseLinear (trapSignal τ₁ τ₂ τ₃) τ₃ 2 ![τ₁, τ₂] θ₁ θ₂ := by
  refine ⟨![0, 1, (τ₃ : ℝ) / ((τ₃ : ℝ) - (τ₂ : ℝ))],
    ![1 / (τ₁ : ℝ), 0, -1 / ((τ₃ : ℝ) - (τ₂ : ℝ))], ?_⟩
  have hτ₁_ne : (τ₁ : ℝ) ≠ 0 := by positivity
  have hdiff_pos : (0 : ℝ) < (τ₃ : ℝ) - (τ₂ : ℝ) := by
    have h23 : (τ₂ : ℝ) < (τ₃ : ℝ) := Nat.cast_lt.mpr h₃
    linarith
  have hdiff_ne : (τ₃ : ℝ) - (τ₂ : ℝ) ≠ 0 := ne_of_gt hdiff_pos
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro a b hab
    induction a using Fin.cases with
    | zero =>
        induction b using Fin.cases with
        | zero => exact absurd hab (lt_irrefl _)
        | succ b =>
            induction b using Fin.cases with
            | zero => exact h₂
            | succ b => exact b.elim0
    | succ a =>
        induction a using Fin.cases with
        | zero =>
            induction b using Fin.cases with
            | zero => exact absurd hab (Nat.not_lt_zero _)
            | succ b =>
                induction b using Fin.cases with
                | zero => exact absurd hab (lt_irrefl _)
                | succ b => exact b.elim0
        | succ a => exact a.elim0
  · intro j
    induction j using Fin.cases with
    | zero => exact ⟨h₁, lt_trans h₂ h₃⟩
    | succ j =>
        induction j using Fin.cases with
        | zero => exact ⟨lt_trans h₁ h₂, h₃⟩
        | succ j => exact j.elim0
  · intro j
    induction j using Fin.cases with
    | zero =>
        dsimp
        field_simp
        ring
    | succ j =>
        induction j using Fin.cases with
        | zero =>
            dsimp
            field_simp
            ring
        | succ j => exact j.elim0
  · intro j
    induction j using Fin.cases with
    | zero =>
        dsimp
        simp [hτ₁_ne]
    | succ j =>
        induction j using Fin.cases with
        | zero =>
            dsimp
            exact (div_ne_zero (by norm_num) hdiff_ne).symm
        | succ j => exact j.elim0
  · intro j t ht1 ht2
    induction j using Fin.cases with
    | zero =>
        rw [segStart_zero] at ht1
        rw [show (0 : Fin 3) = (0 : Fin 2).castSucc from rfl, segEnd_castSucc] at ht2
        dsimp at ht2 ⊢
        rw [trapSignal]
        split_ifs
        ring
    | succ j =>
        induction j using Fin.cases with
        | zero =>
            rw [segStart_succ] at ht1
            rw [show (0 : Fin 2).succ = (1 : Fin 2).castSucc from rfl, segEnd_castSucc] at ht2
            dsimp at ht1 ht2 ⊢
            rw [trapSignal]
            split_ifs
            · omega
            · ring
        | succ j =>
            induction j using Fin.cases with
            | zero =>
                rw [show (0 : Fin 1).succ.succ = (1 : Fin 2).succ from rfl, segStart_succ] at ht1
                rw [show (0 : Fin 1).succ.succ = Fin.last 2 from rfl, segEnd_last] at ht2
                dsimp at ht1 ht2 ⊢
                rw [trapSignal]
                split_ifs
                · omega
                · omega
                · ring
            | succ j => exact j.elim0

end PiecewiseLinearModel

section Contrasts

/-- The CUSUM contrast statistic $\mathcal{C}^{\mathrm{CUSUM}}_{s,e}(b)$ on window $(s, e]$
at candidate split $b \in \{s + 1, \ldots, e - 1\}$, returning $0$ outside the candidate set. -/
def cusumContrast (X : ℕ → ℝ) (s e b : ℕ) : ℝ :=
  if b ∈ cusumCandidateSet s e then
    Real.sqrt (((e - b : ℕ) : ℝ) * ((b - s : ℕ) : ℝ) / ((e - s : ℕ) : ℝ)) *
      |((1 : ℝ) / ((b - s : ℕ) : ℝ)) * (∑ t ∈ Finset.Icc (s + 1) b, X t) -
       ((1 : ℝ) / ((e - b : ℕ) : ℝ)) * (∑ t ∈ Finset.Icc (b + 1) e, X t)|
  else 0

/-- Definitional unfolding lemma for `cusumContrast`. -/
theorem cusumContrast_def (X : ℕ → ℝ) (s e b : ℕ) :
    cusumContrast X s e b =
      if b ∈ cusumCandidateSet s e then
        Real.sqrt (((e - b : ℕ) : ℝ) * ((b - s : ℕ) : ℝ) / ((e - s : ℕ) : ℝ)) *
          |((1 : ℝ) / ((b - s : ℕ) : ℝ)) * (∑ t ∈ Finset.Icc (s + 1) b, X t) -
           ((1 : ℝ) / ((e - b : ℕ) : ℝ)) * (∑ t ∈ Finset.Icc (b + 1) e, X t)|
      else 0 :=
  rfl

/-- Vanishing of `cusumContrast X s e b` outside `cusumCandidateSet s e`. -/
@[simp, grind =]
theorem cusumContrast_eq_zero_of_notMem (X : ℕ → ℝ) {s e b : ℕ}
    (hb : b ∉ cusumCandidateSet s e) : cusumContrast X s e b = 0 :=
  ite_eq_right hb

/-- Non-negativity of the CUSUM contrast statistic. -/
theorem cusumContrast_nonneg (X : ℕ → ℝ) (s e b : ℕ) : 0 ≤ cusumContrast X s e b := by
  rw [cusumContrast]
  split_ifs
  · positivity
  · exact le_rfl

/-- The first normalizing factor $\alpha^b_{(s,e]}$ of the continuous piecewise-linear GLR
contrast vector at candidate knot $b \in B_{s,e}$. -/
def contrastAlpha (s e b : ℕ) : ℝ :=
  if b ∈ plCandidateSet s e then
    let l : ℝ := ((e - s : ℕ) : ℝ)
    Real.sqrt (6 / (l * (l ^ 2 - 1) *
      (1 + (((e - b + 1 : ℕ) : ℝ)) * (((b - s : ℕ) : ℝ)) +
        (((e - b : ℕ) : ℝ)) * (((b - s - 1 : ℕ) : ℝ)))))
  else 0

/-- Definitional unfolding lemma for `contrastAlpha`. -/
theorem contrastAlpha_def (s e b : ℕ) :
    contrastAlpha s e b =
      if b ∈ plCandidateSet s e then
        let l : ℝ := ((e - s : ℕ) : ℝ)
        Real.sqrt (6 / (l * (l ^ 2 - 1) *
          (1 + (((e - b + 1 : ℕ) : ℝ)) * (((b - s : ℕ) : ℝ)) +
            (((e - b : ℕ) : ℝ)) * (((b - s - 1 : ℕ) : ℝ)))))
      else 0 :=
  rfl

/-- Vanishing of `contrastAlpha s e b` outside `plCandidateSet s e`. -/
@[simp, grind =]
theorem contrastAlpha_eq_zero_of_notMem {s e b : ℕ} (hb : b ∉ plCandidateSet s e) :
    contrastAlpha s e b = 0 :=
  ite_eq_right hb

/-- Strict positivity of `contrastAlpha s e b` for $b \in B_{s,e}$. -/
theorem contrastAlpha_pos_of_mem {s e b : ℕ} (hb : b ∈ plCandidateSet s e) :
    0 < contrastAlpha s e b := by
  rw [contrastAlpha, ite_eq_left hb]
  rw [mem_plCandidateSet] at hb
  have hl : (3 : ℝ) ≤ ((e - s : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 3 ≤ e - s)
  have hl2 : (0 : ℝ) < ((e - s : ℕ) : ℝ) ^ 2 - 1 := by nlinarith
  have hden : 0 < ((e - s : ℕ) : ℝ) * (((e - s : ℕ) : ℝ) ^ 2 - 1) *
      (1 + (((e - b + 1 : ℕ) : ℝ)) * (((b - s : ℕ) : ℝ)) +
        (((e - b : ℕ) : ℝ)) * (((b - s - 1 : ℕ) : ℝ))) := by
    positivity
  exact Real.sqrt_pos.mpr (div_pos (by norm_num) hden)

/-- The second normalizing factor $\beta^b_{(s,e]}$ of the continuous piecewise-linear GLR
contrast vector at candidate knot $b \in B_{s,e}$. -/
def contrastBeta (s e b : ℕ) : ℝ :=
  if b ∈ plCandidateSet s e then
    Real.sqrt (((((e - b + 1 : ℕ) : ℝ)) * (((e - b : ℕ) : ℝ))) /
      ((((b - s - 1 : ℕ) : ℝ)) * (((b - s : ℕ) : ℝ))))
  else 0

/-- Definitional unfolding lemma for `contrastBeta`. -/
theorem contrastBeta_def (s e b : ℕ) :
    contrastBeta s e b =
      if b ∈ plCandidateSet s e then
        Real.sqrt (((((e - b + 1 : ℕ) : ℝ)) * (((e - b : ℕ) : ℝ))) /
          ((((b - s - 1 : ℕ) : ℝ)) * (((b - s : ℕ) : ℝ))))
      else 0 :=
  rfl

/-- Vanishing of `contrastBeta s e b` outside `plCandidateSet s e`. -/
@[simp, grind =]
theorem contrastBeta_eq_zero_of_notMem {s e b : ℕ} (hb : b ∉ plCandidateSet s e) :
    contrastBeta s e b = 0 :=
  ite_eq_right hb

/-- Strict positivity of `contrastBeta s e b` for $b \in B_{s,e}$. -/
theorem contrastBeta_pos_of_mem {s e b : ℕ} (hb : b ∈ plCandidateSet s e) :
    0 < contrastBeta s e b := by
  rw [contrastBeta, ite_eq_left hb]
  rw [mem_plCandidateSet] at hb
  have h1 : (1 : ℝ) ≤ ((e - b + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ e - b + 1)
  have h2 : (1 : ℝ) ≤ ((e - b : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ e - b)
  have h3 : (1 : ℝ) ≤ ((b - s - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ b - s - 1)
  have h4 : (1 : ℝ) ≤ ((b - s : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ b - s)
  positivity

/-- The continuous piecewise-linear GLR contrast vector $\phi^b_{(s,e]}(t)$ on $(s, e]$
with knot at $b \in B_{s,e}$, extended by zero outside $W_{s,e}$. -/
def contrastVec (s e b t : ℕ) : ℝ :=
  if s + 1 ≤ t ∧ t ≤ b then
    contrastAlpha s e b * contrastBeta s e b *
      ((3 * ((b - s : ℕ) : ℝ) + ((e - b : ℕ) : ℝ) - 1) * (t : ℝ) -
        ((b : ℝ) * ((e - s - 1 : ℕ) : ℝ) + 2 * ((s + 1 : ℕ) : ℝ) * ((b - s : ℕ) : ℝ)))
  else if b + 1 ≤ t ∧ t ≤ e then
    -(contrastAlpha s e b / contrastBeta s e b) *
      ((3 * ((e - b : ℕ) : ℝ) + ((b - s : ℕ) : ℝ) + 1) * (t : ℝ) -
        ((b : ℝ) * ((e - s - 1 : ℕ) : ℝ) + 2 * (e : ℝ) * ((e - b + 1 : ℕ) : ℝ)))
  else 0

/-- Definitional unfolding lemma for `contrastVec`. -/
theorem contrastVec_def (s e b t : ℕ) :
    contrastVec s e b t =
      if s + 1 ≤ t ∧ t ≤ b then
        contrastAlpha s e b * contrastBeta s e b *
          ((3 * ((b - s : ℕ) : ℝ) + ((e - b : ℕ) : ℝ) - 1) * (t : ℝ) -
            ((b : ℝ) * ((e - s - 1 : ℕ) : ℝ) + 2 * ((s + 1 : ℕ) : ℝ) * ((b - s : ℕ) : ℝ)))
      else if b + 1 ≤ t ∧ t ≤ e then
        -(contrastAlpha s e b / contrastBeta s e b) *
          ((3 * ((e - b : ℕ) : ℝ) + ((b - s : ℕ) : ℝ) + 1) * (t : ℝ) -
            ((b : ℝ) * ((e - s - 1 : ℕ) : ℝ) + 2 * (e : ℝ) * ((e - b + 1 : ℕ) : ℝ)))
      else 0 :=
  rfl

/-- Vanishing of `contrastVec s e b t` when $b \notin B_{s,e}$. -/
@[simp, grind =]
theorem contrastVec_eq_zero_of_notMem_cand {s e b t : ℕ} (hb : b ∉ plCandidateSet s e) :
    contrastVec s e b t = 0 := by
  simp [contrastVec, hb]

/-- Vanishing of `contrastVec s e b t` when $t \notin W_{s,e}$. -/
@[simp, grind =]
theorem contrastVec_eq_zero_of_notMem {s e b t : ℕ} (ht : t ∉ windowSet s e) :
    contrastVec s e b t = 0 := by
  by_cases hb : b ∈ plCandidateSet s e
  · rw [mem_plCandidateSet] at hb
    rw [mem_windowSet] at ht
    rw [contrastVec]
    split_ifs <;> first | omega | rfl
  · exact contrastVec_eq_zero_of_notMem_cand hb

/-- The continuous piecewise-linear GLR contrast statistic
$\mathcal{C}^{\mathrm{lin}}_{s,e}(b) = |\langle X, \phi^b_{(s,e]} \rangle|$ on window $(s, e]$
at candidate location $b$. -/
def linContrast (X : ℕ → ℝ) (s e b : ℕ) : ℝ :=
  |∑ t ∈ windowSet s e, X t * contrastVec s e b t|

/-- Definitional unfolding lemma for `linContrast`. -/
theorem linContrast_def (X : ℕ → ℝ) (s e b : ℕ) :
    linContrast X s e b = |∑ t ∈ windowSet s e, X t * contrastVec s e b t| :=
  rfl

/-- Non-negativity of the continuous piecewise-linear GLR contrast statistic. -/
theorem linContrast_nonneg (X : ℕ → ℝ) (s e b : ℕ) : 0 ≤ linContrast X s e b :=
  abs_nonneg _

/-- Vanishing of `linContrast X s e b` outside `plCandidateSet s e`. -/
@[simp, grind =]
theorem linContrast_eq_zero_of_notMem (X : ℕ → ℝ) {s e b : ℕ}
    (hb : b ∉ plCandidateSet s e) : linContrast X s e b = 0 := by
  simp [linContrast, hb]

end Contrasts

section DiscreteProjection

/-- The constant all-ones vector $\mathbf{1} \in \mathbb{R}^m$ on a local window of size $m$. -/
def windowConstVec (m : ℕ) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (fun _ : Fin m ↦ (1 : ℝ))

/-- Coordinate evaluation of `windowConstVec m`. -/
@[simp]
theorem windowConstVec_apply (m : ℕ) (i : Fin m) : windowConstVec m i = 1 :=
  rfl

/-- The linear coordinate vector $(1, 2, \ldots, m) \in \mathbb{R}^m$ on a local window of
size $m$. -/
def windowLinVec (m : ℕ) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (fun i : Fin m ↦ ((i.1 + 1 : ℕ) : ℝ))

/-- Coordinate evaluation of `windowLinVec m`. -/
@[simp]
theorem windowLinVec_apply (m : ℕ) (i : Fin m) :
    windowLinVec m i = ((i.1 + 1 : ℕ) : ℝ) :=
  rfl

/-- The two-dimensional subspace $\mathrm{span}\{\mathbf{1}, t\} \subseteq \mathbb{R}^m$ of
affine functions on a local window of size $m$. -/
def windowAffineSubspace (m : ℕ) : Submodule ℝ (EuclideanSpace ℝ (Fin m)) :=
  Submodule.span ℝ {windowConstVec m, windowLinVec m}

/-- Definitional unfolding lemma for `windowAffineSubspace`. -/
theorem windowAffineSubspace_def (m : ℕ) :
    windowAffineSubspace m = Submodule.span ℝ {windowConstVec m, windowLinVec m} :=
  rfl

/-- The local discrete hinge vector $i \mapsto (i + 1 - k)_+$ in $\mathbb{R}^m$. -/
def localHingeVec (m k : ℕ) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (fun i : Fin m ↦ max (((i.1 + 1 : ℕ) : ℝ) - (k : ℝ)) 0)

/-- Coordinate evaluation of `localHingeVec m k`. -/
@[simp]
theorem localHingeVec_apply (m k : ℕ) (i : Fin m) :
    localHingeVec m k i = max (((i.1 + 1 : ℕ) : ℝ) - (k : ℝ)) 0 :=
  rfl

/-- The orthogonal projection $\psi_k = \Pi^\perp_W[(t - k)_+]$ of the local hinge vector onto
the orthogonal complement of `windowAffineSubspace m`. -/
def projHingeVec (m k : ℕ) : EuclideanSpace ℝ (Fin m) :=
  (windowAffineSubspace m)ᗮ.starProjection (localHingeVec m k)

/-- Definitional unfolding lemma for `projHingeVec`. -/
theorem projHingeVec_def (m k : ℕ) :
    projHingeVec m k = (windowAffineSubspace m)ᗮ.starProjection (localHingeVec m k) :=
  rfl

private lemma sum_fin_id (m : ℕ) :
    ∑ i : Fin m, ((i.1 + 1 : ℕ) : ℝ) = (m : ℝ) * ((m : ℝ) + 1) / 2 := by
  induction m with
  | zero =>
      simp
  | succ m ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih]
      push_cast
      ring

private lemma sum_fin_sq (m : ℕ) :
    ∑ i : Fin m, ((i.1 + 1 : ℕ) : ℝ) ^ 2 =
      (m : ℝ) * ((m : ℝ) + 1) * (2 * (m : ℝ) + 1) / 6 := by
  induction m with
  | zero =>
      simp
  | succ m ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih]
      push_cast
      ring

private lemma hinge_add_one_right (k k' : ℕ) :
    max ((((k + k') + 1 : ℕ) : ℝ) - (k : ℝ)) 0 = (k' : ℝ) + 1 := by
  rw [max_eq_left]
  · push_cast
    ring
  · push_cast
    linarith

private lemma sum_fin_hinge (k k' : ℕ) :
    ∑ i : Fin (k + k'), max (((i.1 + 1 : ℕ) : ℝ) - (k : ℝ)) 0 =
      (k' : ℝ) * ((k' : ℝ) + 1) / 2 := by
  induction k' with
  | zero =>
      rw [Finset.sum_eq_zero]
      · norm_num
      · intro i _
        rw [max_eq_right]
        have hi : ((i.1 + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast i.2
        linarith
  | succ k' ih =>
      rw [show k + (k' + 1) = (k + k') + 1 from rfl, Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih, hinge_add_one_right]
      push_cast
      ring

private lemma sum_fin_mul_hinge (k k' : ℕ) :
    ∑ i : Fin (k + k'), ((i.1 + 1 : ℕ) : ℝ) * max (((i.1 + 1 : ℕ) : ℝ) - (k : ℝ)) 0 =
      (k' : ℝ) * ((k' : ℝ) + 1) * (3 * (k : ℝ) + 2 * (k' : ℝ) + 1) / 6 := by
  induction k' with
  | zero =>
      rw [Finset.sum_eq_zero]
      · norm_num
      · intro i _
        have hi : ((i.1 + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast i.2
        rw [max_eq_right (by linarith), mul_zero]
  | succ k' ih =>
      rw [show k + (k' + 1) = (k + k') + 1 from rfl, Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih, hinge_add_one_right]
      push_cast
      ring

private lemma sum_fin_hinge_sq (k k' : ℕ) :
    ∑ i : Fin (k + k'), (max (((i.1 + 1 : ℕ) : ℝ) - (k : ℝ)) 0) ^ 2 =
      (k' : ℝ) * ((k' : ℝ) + 1) * (2 * (k' : ℝ) + 1) / 6 := by
  induction k' with
  | zero =>
      rw [Finset.sum_eq_zero]
      · norm_num
      · intro i _
        have hi : ((i.1 + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast i.2
        rw [max_eq_right (by linarith)]
        norm_num
  | succ k' ih =>
      rw [show k + (k' + 1) = (k + k') + 1 from rfl, Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih, hinge_add_one_right]
      push_cast
      ring

private lemma inner_windowConst_self (m : ℕ) :
    inner ℝ (windowConstVec m) (windowConstVec m) = (m : ℝ) := by
  rw [PiLp.inner_apply]
  simp

private lemma inner_windowConst_windowLin (m : ℕ) :
    inner ℝ (windowConstVec m) (windowLinVec m) = (m : ℝ) * ((m : ℝ) + 1) / 2 := by
  rw [PiLp.inner_apply]
  simp only [windowConstVec_apply, windowLinVec_apply, RCLike.inner_apply, conj_trivial, mul_one]
  exact sum_fin_id m

private lemma inner_windowLin_windowConst (m : ℕ) :
    inner ℝ (windowLinVec m) (windowConstVec m) = (m : ℝ) * ((m : ℝ) + 1) / 2 := by
  rw [real_inner_comm, inner_windowConst_windowLin]

private lemma inner_windowLin_self (m : ℕ) :
    inner ℝ (windowLinVec m) (windowLinVec m) =
      (m : ℝ) * ((m : ℝ) + 1) * (2 * (m : ℝ) + 1) / 6 := by
  simp only [PiLp.inner_apply, windowLinVec_apply, RCLike.inner_apply, conj_trivial, ← sq]
  exact sum_fin_sq m

private lemma inner_localHinge_windowConst {m k : ℕ} (hk : k ≤ m) :
    inner ℝ (localHingeVec m k) (windowConstVec m) =
      ((m - k : ℕ) : ℝ) * (((m - k : ℕ) : ℝ) + 1) / 2 := by
  obtain ⟨k', rfl⟩ : ∃ k', m = k + k' := ⟨m - k, by omega⟩
  rw [Nat.add_sub_cancel_left]
  simp only [PiLp.inner_apply, localHingeVec_apply, windowConstVec_apply, RCLike.inner_apply,
    conj_trivial, one_mul]
  exact sum_fin_hinge k k'

private lemma inner_localHinge_windowLin {m k : ℕ} (hk : k ≤ m) :
    inner ℝ (localHingeVec m k) (windowLinVec m) =
      ((m - k : ℕ) : ℝ) * (((m - k : ℕ) : ℝ) + 1) *
        (3 * (k : ℝ) + 2 * ((m - k : ℕ) : ℝ) + 1) / 6 := by
  obtain ⟨k', rfl⟩ : ∃ k', m = k + k' := ⟨m - k, by omega⟩
  rw [Nat.add_sub_cancel_left]
  simp only [PiLp.inner_apply, localHingeVec_apply, windowLinVec_apply, RCLike.inner_apply,
    conj_trivial]
  exact sum_fin_mul_hinge k k'

private lemma normSq_localHinge {m k : ℕ} (hk : k ≤ m) :
    ‖localHingeVec m k‖ ^ 2 =
      ((m - k : ℕ) : ℝ) * (((m - k : ℕ) : ℝ) + 1) * (2 * ((m - k : ℕ) : ℝ) + 1) / 6 := by
  obtain ⟨k', rfl⟩ : ∃ k', m = k + k' := ⟨m - k, by omega⟩
  rw [Nat.add_sub_cancel_left, EuclideanSpace.real_norm_sq_eq]
  simp only [localHingeVec_apply]
  exact sum_fin_hinge_sq k k'

private lemma projHingeVec_eq_sub {m k : ℕ} (hk2 : 2 ≤ k) (hkm : k ≤ m - 1) :
    let k' : ℝ := ((m - k : ℕ) : ℝ)
    let c₀ : ℝ := -((k : ℝ) * k' * (k' + 1)) / ((m : ℝ) * ((m : ℝ) - 1))
    let c₁ : ℝ := (k' * (k' + 1) * (3 * (k : ℝ) + k' - 1)) / ((m : ℝ) * ((m : ℝ) ^ 2 - 1))
    projHingeVec m k = localHingeVec m k - (c₀ • windowConstVec m + c₁ • windowLinVec m) := by
  intro k' c₀ c₁
  set w := c₀ • windowConstVec m + c₁ • windowLinVec m
  have hw_mem : w ∈ windowAffineSubspace m := by
    refine Submodule.add_mem _ (Submodule.smul_mem _ _ ?_) (Submodule.smul_mem _ _ ?_)
    · exact Submodule.subset_span (by simp)
    · exact Submodule.subset_span (by simp)
  have hm3 : 3 ≤ m := by omega
  have hkm_le : k ≤ m := by omega
  have hm_cast : (m : ℝ) = (k : ℝ) + k' := by
    dsimp [k']
    exact_mod_cast (by omega : m = k + (m - k))
  have hm_ne : (m : ℝ) ≠ 0 := by positivity
  have hm1_ne : (m : ℝ) - 1 ≠ 0 := by
    have : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm3
    linarith
  have hm2_ne : (m : ℝ) ^ 2 - 1 ≠ 0 := by
    have : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm3
    nlinarith
  have horth_const : inner ℝ (localHingeVec m k - w) (windowConstVec m) = 0 := by
    rw [inner_sub_left, inner_add_left, inner_smul_left, inner_smul_left,
      inner_localHinge_windowConst hkm_le, inner_windowConst_self, inner_windowLin_windowConst]
    simp only [c₀, c₁, conj_trivial]
    field_simp
    rw [hm_cast]
    ring
  have horth_lin : inner ℝ (localHingeVec m k - w) (windowLinVec m) = 0 := by
    rw [inner_sub_left, inner_add_left, inner_smul_left, inner_smul_left,
      inner_localHinge_windowLin hkm_le, inner_windowConst_windowLin, inner_windowLin_self]
    simp only [c₀, c₁, conj_trivial]
    field_simp
    rw [hm_cast]
    ring
  have hstar : (windowAffineSubspace m).starProjection (localHingeVec m k) = w := by
    refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero hw_mem fun y hy ↦ ?_
    rw [windowAffineSubspace, Submodule.mem_span_pair] at hy
    rcases hy with ⟨a, b, rfl⟩
    rw [inner_add_right, inner_smul_right, inner_smul_right, horth_const, horth_lin]
    ring
  rw [projHingeVec, Submodule.starProjection_orthogonal_val, hstar]

/-- Closed-form coordinate formula for `projHingeVec m k` when $2 \le k \le m - 1$. -/
theorem projHingeVec_apply {m k : ℕ} (hk2 : 2 ≤ k) (hkm : k ≤ m - 1) (i : Fin m) :
    projHingeVec m k i =
      max (((i.1 + 1 : ℕ) : ℝ) - (k : ℝ)) 0 +
        ((k : ℝ) * ((m - k : ℕ) : ℝ) * (((m - k : ℕ) : ℝ) + 1)) /
          ((m : ℝ) * ((m : ℝ) - 1)) -
        (((m - k : ℕ) : ℝ) * (((m - k : ℕ) : ℝ) + 1) *
          (3 * (k : ℝ) + ((m - k : ℕ) : ℝ) - 1)) /
          ((m : ℝ) * ((m : ℝ) ^ 2 - 1)) * ((i.1 + 1 : ℕ) : ℝ) := by
  rw [projHingeVec_eq_sub hk2 hkm]
  simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, localHingeVec_apply,
    windowConstVec_apply, windowLinVec_apply, smul_eq_mul, mul_one]
  ring

/-- Simplified coordinate formula for `projHingeVec m k` on the left piece $i + 1 \le k$. -/
theorem projHingeVec_apply_of_le {m k : ℕ} (hk2 : 2 ≤ k) (hkm : k ≤ m - 1)
    {i : Fin m} (hi : i.1 + 1 ≤ k) :
    projHingeVec m k i =
      -(((m - k : ℕ) : ℝ) * (((m - k : ℕ) : ℝ) + 1) *
        ((3 * (k : ℝ) + ((m - k : ℕ) : ℝ) - 1) * ((i.1 + 1 : ℕ) : ℝ) -
          (k : ℝ) * ((m : ℝ) + 1))) / ((m : ℝ) * ((m : ℝ) ^ 2 - 1)) := by
  rw [projHingeVec_apply hk2 hkm, ← hinge_def, hinge_eq_zero_of_le hi]
  have hm3 : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 3 ≤ m)
  have hm_ne : (m : ℝ) ≠ 0 := by positivity
  have hm1_ne : (m : ℝ) - 1 ≠ 0 := by linarith
  have hm2_ne : (m : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
  field_simp
  ring

/-- Simplified coordinate formula for `projHingeVec m k` on the right piece $k < i + 1$. -/
theorem projHingeVec_apply_of_lt {m k : ℕ} (hk2 : 2 ≤ k) (hkm : k ≤ m - 1)
    {i : Fin m} (hi : k < i.1 + 1) :
    projHingeVec m k i =
      ((k : ℝ) * ((k : ℝ) - 1) *
        ((3 * ((m - k : ℕ) : ℝ) + (k : ℝ) + 1) * ((i.1 + 1 : ℕ) : ℝ) -
          ((k : ℝ) + 2 * ((m - k : ℕ) : ℝ)) * ((m : ℝ) + 1))) /
        ((m : ℝ) * ((m : ℝ) ^ 2 - 1)) := by
  rw [projHingeVec_apply hk2 hkm, ← hinge_def, hinge_of_lt hi]
  have hm3 : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 3 ≤ m)
  have hm_ne : (m : ℝ) ≠ 0 := by positivity
  have hm1_ne : (m : ℝ) - 1 ≠ 0 := by linarith
  have hm2_ne : (m : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
  have hm_cast : (m : ℝ) = (k : ℝ) + ((m - k : ℕ) : ℝ) := by
    exact_mod_cast (by omega : m = k + (m - k))
  field_simp
  rw [hm_cast]
  ring

/-- Exact squared Euclidean norm of the projected discrete hinge vector `projHingeVec m k`
for $2 \le k \le m - 1$. -/
theorem normSq_projHingeVec_eq {m k : ℕ} (hk2 : 2 ≤ k) (hkm : k ≤ m - 1) :
    ‖projHingeVec m k‖ ^ 2 =
      ((k : ℝ) * ((m - k + 1 : ℕ) : ℝ) * ((k : ℝ) - 1) * (((m - k + 1 : ℕ) : ℝ) - 1) *
        (2 * (k : ℝ) * ((m - k + 1 : ℕ) : ℝ) - (k : ℝ) - ((m - k + 1 : ℕ) : ℝ) + 2)) /
        (6 * ((k : ℝ) + ((m - k + 1 : ℕ) : ℝ) - 2) *
          ((k : ℝ) + ((m - k + 1 : ℕ) : ℝ) - 1) *
          ((k : ℝ) + ((m - k + 1 : ℕ) : ℝ))) := by
  set k' : ℝ := ((m - k : ℕ) : ℝ)
  set c₀ : ℝ := -((k : ℝ) * k' * (k' + 1)) / ((m : ℝ) * ((m : ℝ) - 1))
  set c₁ : ℝ := (k' * (k' + 1) * (3 * (k : ℝ) + k' - 1)) / ((m : ℝ) * ((m : ℝ) ^ 2 - 1))
  set w : EuclideanSpace ℝ (Fin m) := c₀ • windowConstVec m + c₁ • windowLinVec m
  have hw_mem : w ∈ windowAffineSubspace m := by
    refine Submodule.add_mem _ (Submodule.smul_mem _ _ ?_) (Submodule.smul_mem _ _ ?_)
    · exact Submodule.subset_span (by simp)
    · exact Submodule.subset_span (by simp)
  have hproj_mem : projHingeVec m k ∈ (windowAffineSubspace m)ᗮ :=
    Submodule.starProjection_apply_mem _ _
  have horth_w : inner ℝ (projHingeVec m k) w = 0 :=
    (Submodule.mem_orthogonal' _ _).1 hproj_mem w hw_mem
  have hsub : projHingeVec m k = localHingeVec m k - w := projHingeVec_eq_sub hk2 hkm
  have hnorm_inner : ‖projHingeVec m k‖ ^ 2 = inner ℝ (projHingeVec m k) (localHingeVec m k) := by
    rw [← real_inner_self_eq_norm_sq]
    conv_rhs => rw [← sub_add_cancel (localHingeVec m k) w, ← hsub]
    rw [inner_add_right, horth_w, add_zero]
  rw [hnorm_inner, hsub, inner_sub_left, inner_add_left, inner_smul_left, inner_smul_left,
    real_inner_self_eq_norm_sq, real_inner_comm (localHingeVec m k) (windowConstVec m),
    real_inner_comm (localHingeVec m k) (windowLinVec m), normSq_localHinge (by omega),
    inner_localHinge_windowConst (by omega), inner_localHinge_windowLin (by omega)]
  have hb_cast : ((m - k + 1 : ℕ) : ℝ) = k' + 1 := by
    push_cast
    ring
  have hm_cast : (m : ℝ) = (k : ℝ) + k' := by
    dsimp [k']
    exact_mod_cast (by omega : m = k + (m - k))
  have hm3 : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 3 ≤ m)
  have hm_ne : (m : ℝ) ≠ 0 := by positivity
  have hm1_ne : (m : ℝ) - 1 ≠ 0 := by linarith
  have hm2_ne : (m : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
  have hk_ge : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
  have hk'_ge : (1 : ℝ) ≤ k' := by
    dsimp [k']
    exact_mod_cast (by omega : 1 ≤ m - k)
  have hd1 : (0 : ℝ) < (k : ℝ) + (k' + 1) - 2 := by linarith
  have hd2 : (0 : ℝ) < (k : ℝ) + (k' + 1) - 1 := by linarith
  have hd3 : (0 : ℝ) < (k : ℝ) + (k' + 1) := by linarith
  rw [hb_cast]
  simp only [c₀, c₁, conj_trivial]
  field_simp
  rw [hm_cast]
  ring

private lemma norm_projHingeVec_pos {m k : ℕ} (hk2 : 2 ≤ k) (hkm : k ≤ m - 1) :
    0 < ‖projHingeVec m k‖ := by
  have hsq : 0 < ‖projHingeVec m k‖ ^ 2 := by
    rw [normSq_projHingeVec_eq hk2 hkm]
    have ha : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
    have hb : (2 : ℝ) ≤ ((m - k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ m - k + 1)
    have h1 : (0 : ℝ) < (k : ℝ) - 1 := by linarith
    have h2 : (0 : ℝ) < ((m - k + 1 : ℕ) : ℝ) - 1 := by linarith
    have h3 : (0 : ℝ) < 2 * (k : ℝ) * ((m - k + 1 : ℕ) : ℝ) -
        (k : ℝ) - ((m - k + 1 : ℕ) : ℝ) + 2 := by nlinarith
    have h4 : (0 : ℝ) < (k : ℝ) + ((m - k + 1 : ℕ) : ℝ) - 2 := by linarith
    have h5 : (0 : ℝ) < (k : ℝ) + ((m - k + 1 : ℕ) : ℝ) - 1 := by linarith
    have h6 : (0 : ℝ) < (k : ℝ) + ((m - k + 1 : ℕ) : ℝ) := by linarith
    positivity
  exact sq_pos_iff.mp hsq |>.lt_of_le' (norm_nonneg _)

/-- On $W_{s,e} = \{s + 1, \ldots, e\}$ with $b \in B_{s,e}$, the contrast vector
$\phi^b_{(s,e]}(s + i + 1)$ equals the negated unit-norm projected hinge
$-\psi_{b-s}(i) / \|\psi_{b-s}\|$. -/
theorem contrastVec_eq_neg_unitProjHingeVec {s e b : ℕ} (hb : b ∈ plCandidateSet s e)
    (i : Fin (e - s)) :
    contrastVec s e b (s + i.1 + 1) =
      -(projHingeVec (e - s) (b - s) i / ‖projHingeVec (e - s) (b - s)‖) := by
  have hb' := hb
  rw [mem_plCandidateSet] at hb'
  have hk2 : 2 ≤ b - s := by omega
  have hkm : b - s ≤ (e - s) - 1 := by omega
  have hnorm_pos : 0 < ‖projHingeVec (e - s) (b - s)‖ := norm_projHingeVec_pos hk2 hkm
  have hnorm_ne : ‖projHingeVec (e - s) (b - s)‖ ≠ 0 := ne_of_gt hnorm_pos
  have hcast_eb1 : ((e - b + 1 : ℕ) : ℝ) = (e : ℝ) - (b : ℝ) + 1 := by
    rw [Nat.cast_add, Nat.cast_sub (by omega)]
    ring
  have hcast_eb : ((e - b : ℕ) : ℝ) = (e : ℝ) - (b : ℝ) := by
    rw [Nat.cast_sub (by omega)]
  have hcast_bs : ((b - s : ℕ) : ℝ) = (b : ℝ) - (s : ℝ) := by
    rw [Nat.cast_sub (by omega)]
  have hcast_bs1 : ((b - s - 1 : ℕ) : ℝ) = (b : ℝ) - (s : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    ring
  have hcast_es : ((e - s : ℕ) : ℝ) = (e : ℝ) - (s : ℝ) := by
    rw [Nat.cast_sub (by omega)]
  have hcast_es1 : ((e - s - 1 : ℕ) : ℝ) = (e : ℝ) - (s : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    ring
  have hcast_mk1 : (((e - s) - (b - s) + 1 : ℕ) : ℝ) = (e : ℝ) - (b : ℝ) + 1 := by
    rw [show (e - s) - (b - s) + 1 = e - b + 1 from by omega]
    exact hcast_eb1
  have hcast_mk : (((e - s) - (b - s) : ℕ) : ℝ) = (e : ℝ) - (b : ℝ) := by
    rw [show (e - s) - (b - s) = e - b from by omega]
    exact hcast_eb
  have hden_es : (0 : ℝ) < ((e : ℝ) - (s : ℝ)) * (((e : ℝ) - (s : ℝ)) ^ 2 - 1) := by
    have hes_ge : (3 : ℝ) ≤ (e : ℝ) - (s : ℝ) := by
      rw [← hcast_es]
      exact_mod_cast (by omega : 3 ≤ e - s)
    nlinarith
  have hprod_sq :
      (contrastAlpha s e b * contrastBeta s e b * ‖projHingeVec (e - s) (b - s)‖) ^ 2 =
        (((e : ℝ) - (b : ℝ) + 1) * ((e : ℝ) - (b : ℝ)) /
          (((e : ℝ) - (s : ℝ)) * (((e : ℝ) - (s : ℝ)) ^ 2 - 1))) ^ 2 := by
    have heb_pos : (0 : ℝ) < (e : ℝ) - (b : ℝ) := by
      rw [← hcast_eb]
      exact_mod_cast (by omega : 0 < e - b)
    have hbs_gt : (1 : ℝ) < (b : ℝ) - (s : ℝ) := by
      rw [← hcast_bs]
      exact_mod_cast (by omega : 1 < b - s)
    have hes_ge : (3 : ℝ) ≤ (e : ℝ) - (s : ℝ) := by
      rw [← hcast_es]
      exact_mod_cast (by omega : 3 ≤ e - s)
    rw [mul_pow, mul_pow, normSq_projHingeVec_eq hk2 hkm,
      contrastAlpha, ite_eq_left hb, contrastBeta, ite_eq_left hb]
    rw [Real.sq_sqrt (by rw [hcast_eb1, hcast_eb, hcast_bs, hcast_bs1, hcast_es]; positivity)]
    rw [Real.sq_sqrt (by rw [hcast_eb1, hcast_eb, hcast_bs, hcast_bs1]; positivity)]
    have hcast_ad :
        ((b - s : ℕ) : ℝ) + (((e - s) - (b - s) + 1 : ℕ) : ℝ) = (e : ℝ) - (s : ℝ) + 1 := by
      rw [hcast_bs, hcast_mk1]
      ring
    rw [hcast_ad, hcast_eb1, hcast_eb, hcast_bs, hcast_bs1, hcast_es, hcast_mk1,
      div_pow, mul_pow]
    have hden1 : (0 : ℝ) < 1 + ((e : ℝ) - (b : ℝ) + 1) * ((b : ℝ) - (s : ℝ)) +
        ((e : ℝ) - (b : ℝ)) * ((b : ℝ) - (s : ℝ) - 1) := by nlinarith
    have hd1 : (0 : ℝ) < (e : ℝ) - (s : ℝ) + 1 - 2 := by linarith
    have hd2 : (0 : ℝ) < (e : ℝ) - (s : ℝ) + 1 - 1 := by linarith
    have hd3 : (0 : ℝ) < (e : ℝ) - (s : ℝ) + 1 := by linarith
    have hes_ne : (e : ℝ) - (s : ℝ) ≠ 0 := by linarith
    have hes2_ne : ((e : ℝ) - (s : ℝ)) ^ 2 - 1 ≠ 0 := by nlinarith
    have hbs1_ne : (b : ℝ) - (s : ℝ) - 1 ≠ 0 := by linarith
    have hbs_ne : (b : ℝ) - (s : ℝ) ≠ 0 := by linarith
    have hden1_ne : 1 + ((e : ℝ) - (b : ℝ) + 1) * ((b : ℝ) - (s : ℝ)) +
        ((e : ℝ) - (b : ℝ)) * ((b : ℝ) - (s : ℝ) - 1) ≠ 0 := ne_of_gt hden1
    have hd1_ne : (e : ℝ) - (s : ℝ) + 1 - 2 ≠ 0 := ne_of_gt hd1
    have hd2_ne : (e : ℝ) - (s : ℝ) + 1 - 1 ≠ 0 := ne_of_gt hd2
    have hd3_ne : (e : ℝ) - (s : ℝ) + 1 ≠ 0 := ne_of_gt hd3
    field_simp
    ring
  have hprod :
      contrastAlpha s e b * contrastBeta s e b * ‖projHingeVec (e - s) (b - s)‖ =
        ((e : ℝ) - (b : ℝ) + 1) * ((e : ℝ) - (b : ℝ)) /
          (((e : ℝ) - (s : ℝ)) * (((e : ℝ) - (s : ℝ)) ^ 2 - 1)) := by
    have hα_pos : 0 < contrastAlpha s e b := contrastAlpha_pos_of_mem hb
    have hβ_pos : 0 < contrastBeta s e b := contrastBeta_pos_of_mem hb
    have heb_pos : (0 : ℝ) < (e : ℝ) - (b : ℝ) := by
      rw [← hcast_eb]
      exact_mod_cast (by omega : 0 < e - b)
    exact (sq_eq_sq₀ (by positivity) (by positivity)).mp hprod_sq
  have hdiv :
      (contrastAlpha s e b / contrastBeta s e b) * ‖projHingeVec (e - s) (b - s)‖ =
        ((b : ℝ) - (s : ℝ)) * ((b : ℝ) - (s : ℝ) - 1) /
          (((e : ℝ) - (s : ℝ)) * (((e : ℝ) - (s : ℝ)) ^ 2 - 1)) := by
    have heb_pos : (0 : ℝ) < (e : ℝ) - (b : ℝ) := by
      rw [← hcast_eb]
      exact_mod_cast (by omega : 0 < e - b)
    have hbs_gt : (1 : ℝ) < (b : ℝ) - (s : ℝ) := by
      rw [← hcast_bs]
      exact_mod_cast (by omega : 1 < b - s)
    have hβ_sq : contrastBeta s e b ^ 2 =
        ((e : ℝ) - (b : ℝ) + 1) * ((e : ℝ) - (b : ℝ)) /
          (((b : ℝ) - (s : ℝ) - 1) * ((b : ℝ) - (s : ℝ))) := by
      rw [contrastBeta, ite_eq_left hb, hcast_eb1, hcast_eb, hcast_bs, hcast_bs1,
        Real.sq_sqrt (by positivity)]
    have hrel : (contrastAlpha s e b / contrastBeta s e b) * ‖projHingeVec (e - s) (b - s)‖ =
        (contrastAlpha s e b * contrastBeta s e b * ‖projHingeVec (e - s) (b - s)‖) /
          contrastBeta s e b ^ 2 := by
      field_simp
    rw [hrel, hprod, hβ_sq]
    field_simp
  rw [eq_neg_iff_add_eq_zero]
  apply mul_right_cancel₀ hnorm_ne
  rw [zero_mul, add_mul, div_mul_cancel₀ _ hnorm_ne]
  by_cases hi : i.1 + 1 ≤ b - s
  · have hbranch : s + 1 ≤ s + i.1 + 1 ∧ s + i.1 + 1 ≤ b := by omega
    rw [contrastVec, ite_eq_left hbranch]
    have hterm_eq :
        contrastAlpha s e b * contrastBeta s e b *
            ((3 * ((b - s : ℕ) : ℝ) + ((e - b : ℕ) : ℝ) - 1) * ((s + i.1 + 1 : ℕ) : ℝ) -
              ((b : ℝ) * ((e - s - 1 : ℕ) : ℝ) + 2 * ((s + 1 : ℕ) : ℝ) * ((b - s : ℕ) : ℝ))) *
            ‖projHingeVec (e - s) (b - s)‖ =
          (contrastAlpha s e b * contrastBeta s e b * ‖projHingeVec (e - s) (b - s)‖) *
            ((3 * ((b - s : ℕ) : ℝ) + ((e - b : ℕ) : ℝ) - 1) * ((s + i.1 + 1 : ℕ) : ℝ) -
              ((b : ℝ) * ((e - s - 1 : ℕ) : ℝ) +
                2 * ((s + 1 : ℕ) : ℝ) * ((b - s : ℕ) : ℝ))) := by
      ring
    rw [hterm_eq, hprod, projHingeVec_apply_of_le hk2 hkm hi,
      hcast_eb, hcast_bs, hcast_es, hcast_es1, hcast_mk]
    push_cast
    field_simp
    ring
  · have hi_lt : b - s < i.1 + 1 := Nat.lt_of_not_ge hi
    have hbranch1 : ¬(s + 1 ≤ s + i.1 + 1 ∧ s + i.1 + 1 ≤ b) := by omega
    have hbranch2 : b + 1 ≤ s + i.1 + 1 ∧ s + i.1 + 1 ≤ e := by omega
    rw [contrastVec, ite_eq_right hbranch1, ite_eq_left hbranch2]
    have hterm_eq :
        -(contrastAlpha s e b / contrastBeta s e b) *
            ((3 * ((e - b : ℕ) : ℝ) + ((b - s : ℕ) : ℝ) + 1) * ((s + i.1 + 1 : ℕ) : ℝ) -
              ((b : ℝ) * ((e - s - 1 : ℕ) : ℝ) + 2 * (e : ℝ) * ((e - b + 1 : ℕ) : ℝ))) *
            ‖projHingeVec (e - s) (b - s)‖ =
          -((contrastAlpha s e b / contrastBeta s e b) * ‖projHingeVec (e - s) (b - s)‖) *
            ((3 * ((e - b : ℕ) : ℝ) + ((b - s : ℕ) : ℝ) + 1) * ((s + i.1 + 1 : ℕ) : ℝ) -
              ((b : ℝ) * ((e - s - 1 : ℕ) : ℝ) +
                2 * (e : ℝ) * ((e - b + 1 : ℕ) : ℝ))) := by
      ring
    rw [hterm_eq, hdiv, projHingeVec_apply_of_lt hk2 hkm hi_lt,
      hcast_eb1, hcast_eb, hcast_bs, hcast_es, hcast_es1, hcast_mk]
    push_cast
    field_simp
    ring

/-- Unit $\ell^2$-norm property $\sum_{t \in W_{s,e}} \phi^b_{(s,e]}(t)^2 = 1$ for every
candidate location $b \in B_{s,e}$. -/
theorem sum_sq_contrastVec_eq_one {s e b : ℕ} (hb : b ∈ plCandidateSet s e) :
    ∑ t ∈ windowSet s e, contrastVec s e b t ^ 2 = 1 := by
  rw [sum_windowSet_eq_sum_fin]
  have hterm : ∀ i : Fin (e - s),
      contrastVec s e b (s + i.1 + 1) ^ 2 =
        projHingeVec (e - s) (b - s) i ^ 2 / ‖projHingeVec (e - s) (b - s)‖ ^ 2 := by
    intro i
    rw [contrastVec_eq_neg_unitProjHingeVec hb i]
    ring
  rw [Finset.sum_congr rfl fun i _ ↦ hterm i, ← Finset.sum_div,
    ← EuclideanSpace.real_norm_sq_eq]
  rw [mem_plCandidateSet] at hb
  have hnorm_pos : 0 < ‖projHingeVec (e - s) (b - s)‖ :=
    norm_projHingeVec_pos (by omega) (by omega)
  exact div_self (pow_ne_zero 2 (ne_of_gt hnorm_pos))

/-- Zero-mean orthogonality $\sum_{t \in W_{s,e}} \phi^b_{(s,e]}(t) = 0$ of the contrast
vector to constant signals. -/
theorem sum_contrastVec_eq_zero (s e b : ℕ) :
    ∑ t ∈ windowSet s e, contrastVec s e b t = 0 := by
  by_cases hb : b ∈ plCandidateSet s e
  · rw [sum_windowSet_eq_sum_fin]
    have hterm : ∀ i : Fin (e - s),
        contrastVec s e b (s + i.1 + 1) =
          -(projHingeVec (e - s) (b - s) i * windowConstVec (e - s) i) /
            ‖projHingeVec (e - s) (b - s)‖ := by
      intro i
      rw [contrastVec_eq_neg_unitProjHingeVec hb i, windowConstVec_apply, mul_one, neg_div]
    rw [Finset.sum_congr rfl fun i _ ↦ hterm i, ← Finset.sum_div, Finset.sum_neg_distrib]
    have hproj_mem : projHingeVec (e - s) (b - s) ∈ (windowAffineSubspace (e - s))ᗮ :=
      Submodule.starProjection_apply_mem _ _
    have hconst_mem : windowConstVec (e - s) ∈ windowAffineSubspace (e - s) :=
      Submodule.subset_span (by simp)
    have horth : inner ℝ (projHingeVec (e - s) (b - s)) (windowConstVec (e - s)) = 0 :=
      (Submodule.mem_orthogonal' _ _).1 hproj_mem _ hconst_mem
    have hsum_inner :
        (∑ i : Fin (e - s), projHingeVec (e - s) (b - s) i * windowConstVec (e - s) i) = 0 := by
      simpa [PiLp.inner_apply] using horth
    rw [hsum_inner, neg_zero, zero_div]
  · simp [hb]

/-- Linear-trend orthogonality $\sum_{t \in W_{s,e}} t\,\phi^b_{(s,e]}(t) = 0$ of the
contrast vector. -/
theorem sum_mul_contrastVec_eq_zero (s e b : ℕ) :
    ∑ t ∈ windowSet s e, (t : ℝ) * contrastVec s e b t = 0 := by
  by_cases hb : b ∈ plCandidateSet s e
  · rw [sum_windowSet_eq_sum_fin]
    have hsplit :
        (∑ i : Fin (e - s), ((s + i.1 + 1 : ℕ) : ℝ) * contrastVec s e b (s + i.1 + 1)) =
          (s : ℝ) * (∑ i : Fin (e - s), contrastVec s e b (s + i.1 + 1)) +
          ∑ i : Fin (e - s), ((i.1 + 1 : ℕ) : ℝ) * contrastVec s e b (s + i.1 + 1) := by
      have hterm : ∀ i : Fin (e - s),
          ((s + i.1 + 1 : ℕ) : ℝ) * contrastVec s e b (s + i.1 + 1) =
            (s : ℝ) * contrastVec s e b (s + i.1 + 1) +
              ((i.1 + 1 : ℕ) : ℝ) * contrastVec s e b (s + i.1 + 1) := by
        intro i
        push_cast
        ring
      rw [Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hfirst : (∑ i : Fin (e - s), contrastVec s e b (s + i.1 + 1)) = 0 := by
      rw [← sum_windowSet_eq_sum_fin]
      exact sum_contrastVec_eq_zero s e b
    have hterm2 : ∀ i : Fin (e - s),
        ((i.1 + 1 : ℕ) : ℝ) * contrastVec s e b (s + i.1 + 1) =
          -(projHingeVec (e - s) (b - s) i * windowLinVec (e - s) i) /
            ‖projHingeVec (e - s) (b - s)‖ := by
      intro i
      rw [contrastVec_eq_neg_unitProjHingeVec hb i, windowLinVec_apply]
      ring
    have hproj_mem : projHingeVec (e - s) (b - s) ∈ (windowAffineSubspace (e - s))ᗮ :=
      Submodule.starProjection_apply_mem _ _
    have hlin_mem : windowLinVec (e - s) ∈ windowAffineSubspace (e - s) :=
      Submodule.subset_span (by simp)
    have horth : inner ℝ (projHingeVec (e - s) (b - s)) (windowLinVec (e - s)) = 0 :=
      (Submodule.mem_orthogonal' _ _).1 hproj_mem _ hlin_mem
    have hsum_inner :
        (∑ i : Fin (e - s), projHingeVec (e - s) (b - s) i * windowLinVec (e - s) i) = 0 := by
      simpa [PiLp.inner_apply, mul_comm] using horth
    rw [hsplit, hfirst, mul_zero, zero_add, Finset.sum_congr rfl fun i _ ↦ hterm2 i,
      ← Finset.sum_div, Finset.sum_neg_distrib, hsum_inner, neg_zero, zero_div]
  · simp [hb]

/-- Invariance of `linContrast` under adding an arbitrary affine signal $c_0 + c_1 t$. -/
theorem linContrast_add_affine (X : ℕ → ℝ) (c₀ c₁ : ℝ) (s e b : ℕ) :
    linContrast (fun t ↦ X t + c₀ + c₁ * (t : ℝ)) s e b = linContrast X s e b := by
  rw [linContrast, linContrast]
  congr 1
  calc
    ∑ t ∈ windowSet s e, (X t + c₀ + c₁ * (t : ℝ)) * contrastVec s e b t
      = ∑ t ∈ windowSet s e,
          (X t * contrastVec s e b t + c₀ * contrastVec s e b t +
            c₁ * ((t : ℝ) * contrastVec s e b t)) := by
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          ring
    _ = (∑ t ∈ windowSet s e, X t * contrastVec s e b t) +
          c₀ * (∑ t ∈ windowSet s e, contrastVec s e b t) +
          c₁ * (∑ t ∈ windowSet s e, (t : ℝ) * contrastVec s e b t) := by
          simp only [Finset.sum_add_distrib, Finset.mul_sum]
    _ = ∑ t ∈ windowSet s e, X t * contrastVec s e b t := by
          rw [sum_contrastVec_eq_zero, sum_mul_contrastVec_eq_zero]
          ring

/-- Vanishing of `linContrast` on any purely affine signal $c_0 + c_1 t$. -/
theorem linContrast_affine (c₀ c₁ : ℝ) (s e b : ℕ) :
    linContrast (fun t ↦ c₀ + c₁ * (t : ℝ)) s e b = 0 := by
  have h := linContrast_add_affine (fun _ ↦ 0) c₀ c₁ s e b
  simp only [zero_add] at h
  rw [h, linContrast]
  simp

end DiscreteProjection

end Papers.arxiv_2608_21122

end

end
