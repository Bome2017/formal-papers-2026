module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timothy Duff, Kisun Lee, "Certifying
   Galois/monodromy Actions via Homotopy Graphs", arXiv:2603.17288,
   https://arxiv.org/abs/2603.17288v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_17288.Krawczyk
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow

import Mathlib.Topology.Connected.Basic

/-!
# Certified Homotopy Path Tracking and Cubic Hermite Predictor

This module formalizes certified homotopy path tracking (`\label{subsec:certified-track}` and
`Algorithm 3`) and the cubic Hermite predictor from Section 2.3 and Section 4 of Duff and Lee
(`arXiv:2603.17288`).

## Main declarations

- `KrawczykTimeIntervalCert`: uniform Krawczyk box certification of a homotopy $H(x, t)$ over a
  time interval $[t_0, t_1]$.
- `KrawczykTimeIntervalCert.existsUnique_root` and `KrawczykTimeIntervalCert.no_path_jumping`:
  slice-wise root uniqueness and topological connectedness confinement proving that any continuous
  solution path entering the certified box stays strictly inside $x_{\mathrm{mid}} + r\tau B$ and
  cannot jump to another solution branch.
- `CertifiedTube` and `CertifiedTube.tracks_unique_path`: multi-step certified tube covering
  $[0, 1]$ and preserving uniqueness of continuous solution paths from $t = 0$ to $t = 1$.
- `CertifiedTrackState`, `CertifiedTrackStepData`, `CertifiedTrackRun`, and
  `certifiedTrackRun_postcondition`: formalization and end-to-end soundness of `CertifiedTrack`
  (`Algorithm 3`).
- `hermitePredictor` and `hermitePredictor_unique`: explicit cubic Hermite predictor and proof
  that it is the unique cubic polynomial matching
  $(x, v)$ at $\eta = 0$ and $(x_{\mathrm{prev}}, v_{\mathrm{prev}})$ at
  $\eta = -h_{\mathrm{prev}}$.

## Source correspondence

- Section 2.3 (`certified-galois.tex`, lines 248–269 & 313–353):
  `KrawczykTimeIntervalCert`, `no_path_jumping`, `CertifiedTube`, and `CertifiedTrackRun`.
- Section 4 (`certified-galois.tex`, lines 564–569):
  `hermitePredictor` and `hermitePredictor_unique`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2603_17288

/-! ### Uniform time-interval Krawczyk certification & non-jumping theorem -/

/-- Uniform Krawczyk box certification of a parametric homotopy $H(x; t)$ over a time
subinterval $[t_0, t_1]$ with spatial center $x_{\mathrm{mid}}$, radius $r > 0$,
preconditioner $A$, and tolerance $\tau \in (0, 1)$. -/
structure KrawczykTimeIntervalCert {n : ℕ} (H : (Fin n → ℂ) → ℝ → (Fin n → ℂ))
    (JH : (Fin n → ℂ) → ℝ → Matrix (Fin n) (Fin n) ℂ) (t₀ t₁ : ℝ) where
  /-- Left endpoint precedes right endpoint: $t_0 \le t_1$. -/
  ht_le : t₀ ≤ t₁
  /-- Center of the spatial interval box on $[t_0, t_1]$. -/
  xMid : Fin n → ℂ
  /-- Spatial certification radius $r > 0$. -/
  r : ℝ
  /-- Positivity of the spatial radius. -/
  hr : 0 < r
  /-- Invertible preconditioner matrix $A \approx \partial_x H(x_{\mathrm{mid}}; t)^{-1}$. -/
  A : Matrix (Fin n) (Fin n) ℂ
  /-- Invertibility of $A$. -/
  hA : IsUnit A
  /-- Krawczyk contraction tolerance $\tau \in (0, 1)$. -/
  τ : ℝ
  /-- Positivity of $\tau$. -/
  hτ0 : 0 < τ
  /-- Contraction bound $\tau < 1$. -/
  hτ1 : τ < 1
  /-- Jacobian enclosure $\square \partial_x H(x_{\mathrm{mid}} + rB; t)$ for each $t$. -/
  JBox : ℝ → Set (Matrix (Fin n) (Fin n) ℂ)
  /-- Spatial differentiability of $H(\cdot; t)$ on the box for every $t \in [t_0, t_1]$. -/
  hF : ∀ t ∈ Set.Icc t₀ t₁, ∀ z ∈ closedRectBox xMid r,
    HasFDerivAt (fun y => H y t) (matrixRealCLM (JH z t)) z
  /-- Continuity of the spatial Jacobian on the box for every $t \in [t_0, t_1]$. -/
  hJF : ∀ t ∈ Set.Icc t₀ t₁, ContinuousOn (fun z => JH z t) (closedRectBox xMid r)
  /-- Enclosure validity on the box for every $t \in [t_0, t_1]$. -/
  hJBox : ∀ t ∈ Set.Icc t₀ t₁, ∀ z ∈ closedRectBox xMid r, JH z t ∈ JBox t
  /-- Uniform Krawczyk test across the entire time subinterval $[t_0, t_1]$. -/
  hTest : ∀ t ∈ Set.Icc t₀ t₁,
    krawczykTest (fun y => H y t) xMid r A (JBox t) τ

/-- Slice-wise existence and uniqueness: under `KrawczykTimeIntervalCert`, for every
$t \in [t_0, t_1]$, $H(\cdot; t) = 0$ has a unique solution $x^*(t)$ in $x_{\mathrm{mid}} + rB$,
and $\|x_{\mathrm{mid}} - x^*(t)\| \le r\tau$. -/
theorem KrawczykTimeIntervalCert.existsUnique_root {n : ℕ}
    {H : (Fin n → ℂ) → ℝ → (Fin n → ℂ)}
    {JH : (Fin n → ℂ) → ℝ → Matrix (Fin n) (Fin n) ℂ} {t₀ t₁ : ℝ}
    (cert : KrawczykTimeIntervalCert H JH t₀ t₁) {t : ℝ} (ht : t ∈ Set.Icc t₀ t₁) :
    (∃! xStar ∈ closedRectBox cert.xMid cert.r, H xStar t = 0) ∧
      ∀ xStar ∈ closedRectBox cert.xMid cert.r, H xStar t = 0 →
        rectInfNorm (cert.xMid - xStar) ≤ cert.r * cert.τ := by
  have hsub : krawczykOperator (fun y => H y t) cert.xMid cert.r cert.A (cert.JBox t) ⊆
      closedRectBox 0 (cert.r * cert.τ) :=
    (krawczykTest_iff_subset cert.hr cert.hτ0 cert.hτ1).mp (cert.hTest t ht)
  obtain ⟨_, _, hMaps, xStar, ⟨hxStar_box, hxStar_sol, _⟩, hxStar_uniq⟩ :=
    krawczyk_unique_root cert.hr cert.hτ1 cert.hA (cert.hF t ht) (cert.hJF t ht)
      (cert.hJBox t ht) hsub
  have hbound : ∀ y ∈ closedRectBox cert.xMid cert.r, H y t = 0 →
      rectInfNorm (cert.xMid - y) ≤ cert.r * cert.τ := by
    intro y hy_box hy_sol
    have hy_map := hMaps y hy_box
    rw [mem_closedRectBox_iff] at hy_map
    have hfix : quasiNewtonMap cert.A (fun z => H z t) y = y := by
      simp [quasiNewtonMap_apply, hy_sol]
    rw [hfix, ← rectInfNorm_neg (y - cert.xMid), neg_sub] at hy_map
    exact hy_map
  refine ⟨⟨xStar, ⟨hxStar_box, hxStar_sol⟩, fun y hy =>
    hxStar_uniq y ⟨hy.1, hy.2, hbound y hy.1 hy.2⟩⟩, hbound⟩

/-- **Non-jumping theorem**: if $x : \mathbb{R} \to \mathbb{C}^n$
is any continuous solution path of $H(x(t); t) = 0$ on $[t_0, t_1]$ whose initial point $x(t_0)$
lies in $x_{\mathrm{mid}} + rB$, then $x(t)$ remains confined inside the strictly smaller box
$x_{\mathrm{mid}} + r\tau B \subset x_{\mathrm{mid}} + rB$ for all $t \in [t_0, t_1]$ and agrees
with the unique certified root at every time $t$. -/
theorem KrawczykTimeIntervalCert.no_path_jumping {n : ℕ}
    {H : (Fin n → ℂ) → ℝ → (Fin n → ℂ)}
    {JH : (Fin n → ℂ) → ℝ → Matrix (Fin n) (Fin n) ℂ} {t₀ t₁ : ℝ}
    (cert : KrawczykTimeIntervalCert H JH t₀ t₁) {x : ℝ → Fin n → ℂ}
    (hx_cont : ContinuousOn x (Set.Icc t₀ t₁))
    (hx_sol : ∀ t ∈ Set.Icc t₀ t₁, H (x t) t = 0)
    (hx_init : x t₀ ∈ closedRectBox cert.xMid cert.r) :
    ∀ t ∈ Set.Icc t₀ t₁,
      rectInfNorm (x t - cert.xMid) ≤ cert.r * cert.τ ∧
      ∀ y ∈ closedRectBox cert.xMid cert.r, H y t = 0 → y = x t := by
  let S : Set (Set.Icc t₀ t₁) := {s | rectInfNorm (x s.1 - cert.xMid) ≤ cert.r}
  have hS_ne : S.Nonempty := ⟨⟨t₀, Set.left_mem_Icc.mpr cert.ht_le⟩, hx_init⟩
  have hnorm_cont : Continuous fun s : Set.Icc t₀ t₁ => rectInfNorm (x s.1 - cert.xMid) :=
    continuous_rectInfNorm.comp
      ((continuousOn_iff_continuous_domRestrict.mp hx_cont).sub continuous_const)
  have hS_closed : IsClosed S := isClosed_le hnorm_cont continuous_const
  have hS_eq_lt : S = {s : Set.Icc t₀ t₁ | rectInfNorm (x s.1 - cert.xMid) < cert.r} := by
    ext s
    constructor
    · intro hs
      have hdist : rectInfNorm (x s.1 - cert.xMid) ≤ cert.r * cert.τ := by
        rw [← rectInfNorm_neg (x s.1 - cert.xMid), neg_sub]
        exact (cert.existsUnique_root s.2).2 (x s.1) hs (hx_sol s.1 s.2)
      exact hdist.trans_lt (mul_lt_of_lt_one_right cert.hr cert.hτ1)
    · intro hs
      exact le_of_lt (show rectInfNorm (x s.1 - cert.xMid) < cert.r from hs)
  have hS_open : IsOpen S := by
    rw [hS_eq_lt]
    exact isOpen_lt hnorm_cont continuous_const
  have : ConnectedSpace (Set.Icc t₀ t₁) :=
    Subtype.connectedSpace (isConnected_Icc cert.ht_le)
  have hS_univ : S = Set.univ :=
    IsClopen.eq_univ ⟨hS_closed, hS_open⟩ hS_ne
  intro t ht
  have ht_in : (⟨t, ht⟩ : Set.Icc t₀ t₁) ∈ S := by
    rw [hS_univ]
    trivial
  obtain ⟨⟨xStar, ⟨_, _⟩, hxStar_uniq⟩, hbound⟩ := cert.existsUnique_root ht
  have hxt_eq : x t = xStar := hxStar_uniq (x t) ⟨ht_in, hx_sol t ht⟩
  refine ⟨?_, ?_⟩
  · rw [← rectInfNorm_neg (x t - cert.xMid), neg_sub]
    exact hbound (x t) ht_in (hx_sol t ht)
  · intro y hy_box hy_sol
    exact (hxStar_uniq y ⟨hy_box, hy_sol⟩).trans hxt_eq.symm

/-! ### Multi-step certified tube over `[0, 1]` -/

/-- A multi-step certified tube covering $[0, 1]$ by subintervals $[t_i, t_{i+1}]$ and interval
boxes $x_{\mathrm{mid}, i} + r_i B$ (`\label{subsec:certified-track}`, lines 255–256). -/
structure CertifiedTube {n : ℕ} (H : (Fin n → ℂ) → ℝ → (Fin n → ℂ))
    (JH : (Fin n → ℂ) → ℝ → Matrix (Fin n) (Fin n) ℂ) where
  /-- Number of time steps $k \ge 1$. -/
  steps : ℕ
  /-- At least one step is taken so $t_0 = 0$ and $t_k = 1$ are distinct endpoints. -/
  steps_pos : 0 < steps
  /-- Partition grid $0 = t_0 \le t_1 \le \cdots \le t_k = 1$. -/
  times : Fin (steps + 1) → ℝ
  /-- Initial time $t_0 = 0$. -/
  times_zero : times 0 = 0
  /-- Final time $t_k = 1$. -/
  times_last : times (Fin.last steps) = 1
  /-- Monotonicity of time steps $t_i \le t_{i+1}$. -/
  times_mono : Monotone times
  /-- Box certification on each subinterval $[t_i, t_{i+1}]$. -/
  stepCert : ∀ i : Fin steps, KrawczykTimeIntervalCert H JH (times i.castSucc) (times i.succ)
  /-- Overlap/gluing condition: the certified root at the end of step $i$ lies inside the
  spatial box of step $i + 1$. -/
  glued : ∀ (i : ℕ) (hi : i + 1 < steps),
    let i₀ : Fin steps := ⟨i, Nat.lt_of_succ_lt hi⟩
    let i₁ : Fin steps := ⟨i + 1, hi⟩
    ∀ xStar ∈ closedRectBox (stepCert i₀).xMid (stepCert i₀).r,
      H xStar (times i₀.succ) = 0 →
      xStar ∈ closedRectBox (stepCert i₁).xMid (stepCert i₁).r

/-- **Global path-tracking theorem**: if $x : \mathbb{R} \to
\mathbb{C}^n$ is a continuous solution path of $H(x(t); t) = 0$ on $[0, 1]$ starting inside the
initial box of a `CertifiedTube`, then $x(t)$ remains inside the certified box on every
subinterval $[t_i, t_{i+1}]$ and arrives at the unique certified root $x^*(1)$ of the target
system $H(\cdot; 1) = 0$. -/
theorem CertifiedTube.tracks_unique_path {n : ℕ}
    {H : (Fin n → ℂ) → ℝ → (Fin n → ℂ)}
    {JH : (Fin n → ℂ) → ℝ → Matrix (Fin n) (Fin n) ℂ}
    (tube : CertifiedTube H JH) {x : ℝ → Fin n → ℂ}
    (hx_cont : ContinuousOn x (Set.Icc (0 : ℝ) 1))
    (hx_sol : ∀ t ∈ Set.Icc (0 : ℝ) 1, H (x t) t = 0)
    (hx_init : x 0 ∈ closedRectBox (tube.stepCert ⟨0, tube.steps_pos⟩).xMid
      (tube.stepCert ⟨0, tube.steps_pos⟩).r) :
    (∀ i : Fin tube.steps,
      x (tube.times i.castSucc) ∈ closedRectBox (tube.stepCert i).xMid (tube.stepCert i).r ∧
      x (tube.times i.succ) ∈ closedRectBox (tube.stepCert i).xMid (tube.stepCert i).r) ∧
    (∀ y ∈ closedRectBox
        (tube.stepCert ⟨tube.steps - 1, Nat.sub_lt tube.steps_pos zero_lt_one⟩).xMid
        (tube.stepCert ⟨tube.steps - 1, Nat.sub_lt tube.steps_pos zero_lt_one⟩).r,
      H y 1 = 0 → y = x 1) := by
  have hsub_Icc : ∀ i : Fin tube.steps,
      Set.Icc (tube.times i.castSucc) (tube.times i.succ) ⊆ Set.Icc (0 : ℝ) 1 := by
    intro i t ht
    refine ⟨?_, ?_⟩
    · calc
        (0 : ℝ) = tube.times 0 := tube.times_zero.symm
        _ ≤ tube.times i.castSucc := tube.times_mono (Fin.zero_le _)
        _ ≤ t := ht.1
    · calc
        t ≤ tube.times i.succ := ht.2
        _ ≤ tube.times (Fin.last tube.steps) := tube.times_mono (Fin.le_last _)
        _ = 1 := tube.times_last
  have hstep_entry : ∀ (k : ℕ) (hk : k < tube.steps),
      x (tube.times (⟨k, hk⟩ : Fin tube.steps).castSucc) ∈
        closedRectBox (tube.stepCert ⟨k, hk⟩).xMid (tube.stepCert ⟨k, hk⟩).r := by
    intro k
    induction k with
    | zero =>
      intro hk
      have h0 : tube.times (⟨0, hk⟩ : Fin tube.steps).castSucc = 0 := tube.times_zero
      exact (congrArg (fun t => x t ∈
        closedRectBox (tube.stepCert ⟨0, hk⟩).xMid (tube.stepCert ⟨0, hk⟩).r) h0).mpr hx_init
    | succ k ih =>
      intro hk
      let i₀ : Fin tube.steps := ⟨k, Nat.lt_of_succ_lt hk⟩
      have hentry₀ := ih (Nat.lt_of_succ_lt hk)
      have hnj₀ := (tube.stepCert i₀).no_path_jumping
        (hx_cont.mono (hsub_Icc i₀))
        (fun t ht => hx_sol t (hsub_Icc i₀ ht))
        hentry₀
      have hright_mem :
          tube.times i₀.succ ∈ Set.Icc (tube.times i₀.castSucc) (tube.times i₀.succ) :=
        Set.right_mem_Icc.mpr (tube.stepCert i₀).ht_le
      have hbox_end : x (tube.times i₀.succ) ∈
          closedRectBox (tube.stepCert i₀).xMid (tube.stepCert i₀).r :=
        (hnj₀ (tube.times i₀.succ) hright_mem).1.trans
          (mul_le_of_le_one_right (tube.stepCert i₀).hr.le (tube.stepCert i₀).hτ1.le)
      have hsol_end : H (x (tube.times i₀.succ)) (tube.times i₀.succ) = 0 :=
        hx_sol _ (hsub_Icc i₀ hright_mem)
      exact tube.glued k hk (x (tube.times i₀.succ)) hbox_end hsol_end
  have hboth : ∀ i : Fin tube.steps,
      x (tube.times i.castSucc) ∈ closedRectBox (tube.stepCert i).xMid (tube.stepCert i).r ∧
      x (tube.times i.succ) ∈ closedRectBox (tube.stepCert i).xMid (tube.stepCert i).r := by
    intro i
    have hentry := hstep_entry i.1 i.2
    have hnj := (tube.stepCert i).no_path_jumping
      (hx_cont.mono (hsub_Icc i))
      (fun t ht => hx_sol t (hsub_Icc i ht))
      hentry
    have hright_mem : tube.times i.succ ∈ Set.Icc (tube.times i.castSucc) (tube.times i.succ) :=
      Set.right_mem_Icc.mpr (tube.stepCert i).ht_le
    refine ⟨hentry, ?_⟩
    exact (hnj (tube.times i.succ) hright_mem).1.trans
      (mul_le_of_le_one_right (tube.stepCert i).hr.le (tube.stepCert i).hτ1.le)
  refine ⟨hboth, ?_⟩
  let ilast : Fin tube.steps := ⟨tube.steps - 1, Nat.sub_lt tube.steps_pos zero_lt_one⟩
  have hlast_eq : ilast.succ = Fin.last tube.steps := by
    ext
    exact Nat.succ_pred_eq_of_pos tube.steps_pos
  have ht_last : tube.times ilast.succ = 1 := by
    rw [hlast_eq, tube.times_last]
  have hnj_last := (tube.stepCert ilast).no_path_jumping
    (hx_cont.mono (hsub_Icc ilast))
    (fun t ht => hx_sol t (hsub_Icc ilast ht))
    (hboth ilast).1
  intro y hy_box hy_sol
  have hright_last : tube.times ilast.succ ∈
      Set.Icc (tube.times ilast.castSucc) (tube.times ilast.succ) :=
    Set.right_mem_Icc.mpr (tube.stepCert ilast).ht_le
  have huniq := (hnj_last (tube.times ilast.succ) hright_last).2 y hy_box (ht_last ▸ hy_sol)
  rwa [ht_last] at huniq

/-! ### `CertifiedTrack` (`Algorithm 3`) -/

/-- State $(t, x, r, A, h)$ maintained by `CertifiedTrack`
(`Algorithm 3`). -/
structure CertifiedTrackState (n : ℕ) where
  /-- Current homotopy parameter $t \in [0, 1]$. -/
  t : ℝ
  /-- Current approximate root $x \in \mathbb{C}^n$. -/
  x : Fin n → ℂ
  /-- Current certification radius $r > 0$. -/
  r : ℝ
  /-- Current preconditioner matrix $A \approx \partial_x H(x; t)^{-1}$. -/
  A : Matrix (Fin n) (Fin n) ℂ
  /-- Current step size $h > 0$. -/
  h : ℝ

/-- Terminating execution trace of `CertifiedTrack` (`Algorithm 3`): a `CertifiedTube` produced
by alternating `Refine`
and adaptive predictor-corrector step sizing, followed by a final `Refine` call at $t = 1$. -/
structure CertifiedTrackRun {n : ℕ} (H : (Fin n → ℂ) → ℝ → (Fin n → ℂ))
    (JH : (Fin n → ℂ) → ℝ → Matrix (Fin n) (Fin n) ℂ)
    (enclosure : (Fin n → ℂ) → ℝ → ℝ → Set (Matrix (Fin n) (Fin n) ℂ))
    (g ρ τ : ℝ) (init : CertifiedTrackState n) where
  /-- Certified tube covering $[0, 1]$ constructed by the outer loop (`line 330`). -/
  tube : CertifiedTube H JH
  /-- Terminal state before the final `Refine` call at $t = 1$ (`line 338`). -/
  preFinal : RefineState n
  /-- Terminal state lies in the final certified tube box at $t = 1$. -/
  preFinal_in_last :
    let ilast : Fin tube.steps := ⟨tube.steps - 1, Nat.sub_lt tube.steps_pos zero_lt_one⟩
    preFinal.x ∈ closedRectBox (tube.stepCert ilast).xMid (tube.stepCert ilast).r
  /-- Positive radius before the final `Refine` call. -/
  preFinal_r_pos : 0 < preFinal.r
  /-- Invertible preconditioner before the final `Refine` call. -/
  preFinal_A_unit : IsUnit preFinal.A
  /-- Final `Refine` run at $t = 1$ (`line 338`). -/
  finalRefine : RefineRun (fun y => H y 1) (fun y => JH y 1)
    (fun y r => enclosure y 1 r) g ρ preFinal
  /-- Differentiability of $H(\cdot; 1)$ on the final refined box. -/
  hF_one : ∀ z ∈ closedRectBox finalRefine.output.x finalRefine.output.r,
    HasFDerivAt (fun y => H y 1) (matrixRealCLM (JH z 1)) z
  /-- Continuity of $\partial_x H(\cdot; 1)$ on the final refined box. -/
  hJF_one : ContinuousOn (fun z => JH z 1)
    (closedRectBox finalRefine.output.x finalRefine.output.r)
  /-- Enclosure validity on the final refined box. -/
  hJBox_one : ∀ z ∈ closedRectBox finalRefine.output.x finalRefine.output.r,
    JH z 1 ∈ enclosure finalRefine.output.x 1 finalRefine.output.r

/-- **End-to-end soundness of `CertifiedTrack` (`Algorithm 3`)**: a terminating run certifies a
$\rho$-approximate root
$x_{\mathrm{out}}$ of the target system $H(x; 1) = 0$ with unique solution $x^*(1)$ in
$x_{\mathrm{out}} + r_{\mathrm{out}} B$ and $\|x_{\mathrm{out}} - x^*(1)\| \le
r_{\mathrm{out}} \rho$. -/
theorem certifiedTrackRun_postcondition {n : ℕ}
    {H : (Fin n → ℂ) → ℝ → (Fin n → ℂ)}
    {JH : (Fin n → ℂ) → ℝ → Matrix (Fin n) (Fin n) ℂ}
    {enclosure : (Fin n → ℂ) → ℝ → ℝ → Set (Matrix (Fin n) (Fin n) ℂ)}
    {g ρ τ : ℝ} {init : CertifiedTrackState n}
    (run : CertifiedTrackRun H JH enclosure g ρ τ init) :
    let out := run.finalRefine.output
    0 < out.r ∧ IsUnit out.A ∧
      ∃! xStar ∈ closedRectBox out.x out.r,
        H xStar 1 = 0 ∧ rectInfNorm (out.x - xStar) ≤ out.r * ρ := by
  intro out
  obtain ⟨hr, hA, htest⟩ :=
    refineRun_postcondition run.preFinal_r_pos run.preFinal_A_unit run.finalRefine
  have hsub := (krawczykTest_iff_subset hr htest.2.1 htest.2.2.1).mp htest
  have hkr := krawczyk_unique_root hr htest.2.2.1 hA run.hF_one run.hJF_one run.hJBox_one hsub
  exact ⟨hr, hA, hkr.2.2.2⟩

/-! ### Cubic Hermite predictor -/

/-- The cubic Hermite predictor (`\label{eq:hermite-predictor}`, line 568):
$$X(\eta) = x + v\eta + \left(\frac{2v + v_{\mathrm{prev}}}{h_{\mathrm{prev}}} -
\frac{3(x - x_{\mathrm{prev}})}{h_{\mathrm{prev}}^2}\right)\eta^2 +
\left(\frac{v + v_{\mathrm{prev}}}{h_{\mathrm{prev}}^2} -
\frac{2(x - x_{\mathrm{prev}})}{h_{\mathrm{prev}}^3}\right)\eta^3.$$ -/
noncomputable def hermitePredictor {n : ℕ} (x x_prev v v_prev : Fin n → ℂ)
    (h_prev η : ℝ) : Fin n → ℂ :=
  x + η • v +
    (η ^ 2) • ((h_prev⁻¹) • ((2 : ℝ) • v + v_prev) - ((3 : ℝ) / h_prev ^ 2) • (x - x_prev)) +
    (η ^ 3) • ((h_prev ^ 2)⁻¹ • (v + v_prev) - ((2 : ℝ) / h_prev ^ 3) • (x - x_prev))

@[simp]
theorem hermitePredictor_zero {n : ℕ} (x x_prev v v_prev : Fin n → ℂ) (h_prev : ℝ) :
    hermitePredictor x x_prev v v_prev h_prev 0 = x := by
  simp [hermitePredictor]

theorem hermitePredictor_neg_h {n : ℕ} (x x_prev v v_prev : Fin n → ℂ)
    {h_prev : ℝ} (hh : h_prev ≠ 0) :
    hermitePredictor x x_prev v v_prev h_prev (-h_prev) = x_prev := by
  ext i
  simp only [hermitePredictor, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Complex.real_smul,
    Complex.ofReal_neg, Complex.ofReal_pow, Complex.ofReal_inv, Complex.ofReal_div,
    Complex.ofReal_ofNat]
  have hhC : (h_prev : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh
  field_simp [hhC]
  ring

/-- Derivative of the cubic Hermite predictor with respect to $\eta$. -/
theorem hasDerivAt_hermitePredictor {n : ℕ} (x x_prev v v_prev : Fin n → ℂ)
    (h_prev η : ℝ) :
    HasDerivAt (hermitePredictor x x_prev v v_prev h_prev)
      (v + (2 * η) • ((h_prev⁻¹) • ((2 : ℝ) • v + v_prev) -
          ((3 : ℝ) / h_prev ^ 2) • (x - x_prev)) +
        (3 * η ^ 2) • ((h_prev ^ 2)⁻¹ • (v + v_prev) -
          ((2 : ℝ) / h_prev ^ 3) • (x - x_prev))) η := by
  let c₂ : Fin n → ℂ :=
    (h_prev⁻¹) • ((2 : ℝ) • v + v_prev) - ((3 : ℝ) / h_prev ^ 2) • (x - x_prev)
  let c₃ : Fin n → ℂ :=
    (h_prev ^ 2)⁻¹ • (v + v_prev) - ((2 : ℝ) / h_prev ^ 3) • (x - x_prev)
  have h0 : HasDerivAt (fun _ : ℝ => x) 0 η := hasDerivAt_const η x
  have h1 : HasDerivAt (fun s : ℝ => s • v) ((1 : ℝ) • v) η :=
    (hasDerivAt_id η).smul_const v
  have h2 : HasDerivAt (fun s : ℝ => (s ^ 2) • c₂) ((2 * η ^ 1) • c₂) η :=
    (hasDerivAt_pow 2 η).smul_const c₂
  have h3 : HasDerivAt (fun s : ℝ => (s ^ 3) • c₃) ((3 * η ^ 2) • c₃) η :=
    (hasDerivAt_pow 3 η).smul_const c₃
  convert ((h0.add h1).add h2).add h3
  · ext s
    simp [hermitePredictor, c₂, c₃]
  · simp
  · simp

theorem hermitePredictor_deriv_zero {n : ℕ} (x x_prev v v_prev : Fin n → ℂ) (h_prev : ℝ) :
    deriv (hermitePredictor x x_prev v v_prev h_prev) 0 = v := by
  rw [(hasDerivAt_hermitePredictor x x_prev v v_prev h_prev 0).deriv]
  simp

theorem hermitePredictor_deriv_neg_h {n : ℕ} (x x_prev v v_prev : Fin n → ℂ)
    {h_prev : ℝ} (hh : h_prev ≠ 0) :
    deriv (hermitePredictor x x_prev v v_prev h_prev) (-h_prev) = v_prev := by
  rw [(hasDerivAt_hermitePredictor x x_prev v v_prev h_prev (-h_prev)).deriv]
  ext i
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Complex.real_smul,
    Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_pow, Complex.ofReal_inv,
    Complex.ofReal_div, Complex.ofReal_ofNat]
  have hhC : (h_prev : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh
  field_simp [hhC]
  ring

/-- **Uniqueness of the cubic Hermite predictor** (`\label{eq:hermite-predictor}`, line 564):
any cubic polynomial $P(\eta) = a_0 + a_1 \eta + a_2 \eta^2 + a_3 \eta^3$ satisfying
$P(0) = x$, $P(-h_{\mathrm{prev}}) = x_{\mathrm{prev}}$, $P'(0) = v$, and
$P'(-h_{\mathrm{prev}}) = v_{\mathrm{prev}}$ for $h_{\mathrm{prev}} \ne 0$ equals
`hermitePredictor x x_prev v v_prev h_prev`. -/
theorem hermitePredictor_unique {n : ℕ} {x x_prev v v_prev a₀ a₁ a₂ a₃ : Fin n → ℂ}
    {h_prev : ℝ} (hh : h_prev ≠ 0)
    (h0 : a₀ = x)
    (h1 : a₁ = v)
    (hneg : a₀ + (-h_prev) • a₁ + ((-h_prev) ^ 2) • a₂ + ((-h_prev) ^ 3) • a₃ = x_prev)
    (hdneg : a₁ + (2 * (-h_prev)) • a₂ + (3 * (-h_prev) ^ 2) • a₃ = v_prev) :
    ∀ η : ℝ, a₀ + η • a₁ + (η ^ 2) • a₂ + (η ^ 3) • a₃ =
      hermitePredictor x x_prev v v_prev h_prev η := by
  subst a₀ a₁
  intro η
  ext i
  have hneg_i := congrFun hneg i
  have hdneg_i := congrFun hdneg i
  simp only [hermitePredictor, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Complex.real_smul,
    Complex.ofReal_neg, Complex.ofReal_pow, Complex.ofReal_inv, Complex.ofReal_div,
    Complex.ofReal_mul, Complex.ofReal_ofNat] at hneg_i hdneg_i ⊢
  have hhC : (h_prev : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh
  have ha₂ : a₂ i =
      ((2 * v i + v_prev i) / (h_prev : ℂ) - 3 * (x i - x_prev i) / (h_prev : ℂ) ^ 2) := by
    field_simp [hhC]
    linear_combination 3 * hneg_i + (h_prev : ℂ) * hdneg_i
  have ha₃ : a₃ i =
      ((v i + v_prev i) / (h_prev : ℂ) ^ 2 - 2 * (x i - x_prev i) / (h_prev : ℂ) ^ 3) := by
    field_simp [hhC]
    linear_combination 2 * hneg_i + (h_prev : ℂ) * hdneg_i
  rw [ha₂, ha₃]
  field_simp [hhC]

end Papers.arxiv_2603_17288
