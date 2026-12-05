module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinghua Deng, Jianfeng Hou, "Fixed-density
   profiles for the semi-induced 4-vertex star", arXiv:2606.23351,
   https://arxiv.org/abs/2606.23351. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_23351.LowerStaircaseSmall

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.LocalExtr

/-!
# Large-Length Staircase Exclusions and Finite-Dimensional Lower Bound

Exclusion of interior ($x_r < 1$) and boundary-face ($x_r = 1$) strict closed staircase local
minimizers below $M(\beta_r(\mathbf{x}))$ for arbitrary pattern length $r$, together with the
assembled finite-dimensional weak closed staircase inequality
$M(\beta_r(\mathbf{x})) \le F_r(\mathbf{x})$ in `arXiv:2606.23351` (*Fixed-density profiles for the
semi-induced 4-vertex star* by Jinghua Deng and Jianfeng Hou). All results are proved under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2606_23351.no_interior_min_xr_lt_one`: every interior strict closed staircase
  local minimizer with $x_r < 1$ satisfies $M(\beta_r(\mathbf{x})) \le F_r(\mathbf{x})$.
* `Papers.arxiv_2606_23351.no_interior_min_xr_eq_one`: every relative-interior strict closed
  staircase local minimizer on the boundary face $x_r = 1$ satisfies
  $M(\beta_r(\mathbf{x})) \le F_r(\mathbf{x})$.
* `Papers.arxiv_2606_23351.mBeta_le_staircaseF`: finite-dimensional weak closed staircase lower
  bound $M(\beta_r(\mathbf{x})) \le F_r(\mathbf{x})$ for all $r \ge 0$ and all weak closed
  staircase patterns $\mathbf{x}$.

## Source correspondence

* `main.tex`, Section 4:
  * Lemma 4.10 (`\label{lem:no-interior-xrless1}`,
    `\eqref{eq:x1-derivs}`--`\eqref{eq:F-ge-beta-square}`): `no_interior_min_xr_lt_one`.
  * Lemma 4.11 (`\label{lem:no-interior-xreq1}`,
    `\eqref{eq:four-beta}`--`\eqref{eq:six-second}`): `no_interior_min_xr_eq_one`.
  * Finite-dimensional weak staircase estimate (`\eqref{eq:finite-dimensional-estimate}`,
    `main.tex` lines 2994--3011): `mBeta_le_staircaseF`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_23351

open Filter Topology

/-! ### 1. Calculus, Monotonicity, and Curve-Pullback Helpers -/

private lemma hasDerivAt_psiDeriv (t : ℝ) : HasDerivAt psiDeriv (2 - 6 * t) t := by
  rw [psiDeriv_def]
  have h1 : HasDerivAt (fun x : ℝ ↦ 2 * x) (2 * 1) t := (hasDerivAt_id t).const_mul 2
  have h2 : HasDerivAt (fun x : ℝ ↦ 3 * x ^ 2) (3 * (2 * t ^ 1)) t :=
    (hasDerivAt_pow 2 t).const_mul 3
  exact (h1.sub h2).congr_deriv (by ring)

private lemma psiDeriv_lt_psiDeriv {a b : ℝ} (hab : a < b) (hb : b ≤ 1 / 3) :
    psiDeriv a < psiDeriv b := by
  rw [psiDeriv_apply, psiDeriv_apply]
  have hdiff : (2 * b - 3 * b ^ 2) - (2 * a - 3 * a ^ 2) = (b - a) * (2 - 3 * a - 3 * b) := by
    ring
  have hpos : 0 < (b - a) * (2 - 3 * a - 3 * b) := mul_pos (by linarith) (by linarith)
  linarith

private lemma secantA_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b < 1) :
    0 < secantA a b := by
  rw [secantA_apply]
  have hid : a + b - a ^ 2 - a * b - b ^ 2 = (a + b) * (1 - (a + b)) + a * b := by ring
  rw [hid]
  have h1 : 0 < 1 - (a + b) := by linarith
  positivity

private lemma secantA_one_neg {a : ℝ} (ha : 0 < a) : secantA a 1 < 0 := by
  rw [secantA_apply]
  have hid : a + 1 - a ^ 2 - a * 1 - 1 ^ 2 = -a ^ 2 := by ring
  rw [hid]
  have hpos : 0 < a ^ 2 := by positivity
  linarith

private lemma hasDerivAt_div_shift (c a : ℝ) {t : ℝ} (h : t - a ≠ 0) :
    HasDerivAt (fun s : ℝ ↦ c / (s - a)) (-c / (t - a) ^ 2) t := by
  refine ((hasDerivAt_const t c).div ((hasDerivAt_id t).sub_const a) h).congr_deriv ?_
  simp only [id_eq]; field_simp [h]; ring

private lemma hasDerivAt_div_sq_shift (c a : ℝ) {t : ℝ} (h : t - a ≠ 0) :
    HasDerivAt (fun s : ℝ ↦ c / (s - a) ^ 2) (-2 * c / (t - a) ^ 3) t := by
  have h2 : (t - a) ^ 2 ≠ 0 := pow_ne_zero 2 h
  refine ((hasDerivAt_const t c).div (((hasDerivAt_id t).sub_const a).pow 2) h2).congr_deriv ?_
  simp only [Pi.pow_apply, id_eq]; field_simp [h]; ring

private lemma hasDerivAt_div_cube_shift (c a : ℝ) {t : ℝ} (h : t - a ≠ 0) :
    HasDerivAt (fun s : ℝ ↦ c / (s - a) ^ 3) (-3 * c / (t - a) ^ 4) t := by
  have h3 : (t - a) ^ 3 ≠ 0 := pow_ne_zero 3 h
  refine ((hasDerivAt_const t c).div (((hasDerivAt_id t).sub_const a).pow 3) h3).congr_deriv ?_
  simp only [Pi.pow_apply, id_eq]; field_simp [h]; ring

private lemma second_deriv_nonneg_of_localMin_hasDerivAt {G G' : ℝ → ℝ} {t₀ G'' δ : ℝ}
    (hδ : 0 < δ) (hmin : IsLocalMin G t₀)
    (hdG : ∀ t ∈ Set.Ioo (t₀ - δ) (t₀ + δ), HasDerivAt G (G' t) t)
    (hdG' : HasDerivAt G' G'' t₀) :
    0 ≤ G'' := by
  have ht₀ : t₀ ∈ Set.Ioo (t₀ - δ) (t₀ + δ) := ⟨by linarith, by linarith⟩
  have hG'0 : G' t₀ = 0 := by
    rw [← (hdG t₀ ht₀).deriv]
    exact hmin.deriv_eq_zero
  exact second_deriv_nonneg_of_isLocalMin hδ hmin hdG hG'0 hdG'

private lemma isLocalMin_of_curve {r : ℕ} {x : Fin (r + 1) → ℝ}
    (hx : IsStrictStaircase r x) {P : (Fin (r + 1) → ℝ) → Prop}
    (hmin : IsLocalMinOn (staircaseF r)
      {y | IsStrictStaircase r y ∧ P y ∧ staircaseBeta r y = staircaseBeta r x} x)
    {γ : ℝ → Fin (r + 1) → ℝ} {G : ℝ → ℝ} {t₀ δ C : ℝ} (hδ : 0 < δ)
    (hγ0 : γ t₀ = x) (hγ_cont : ContinuousAt γ t₀)
    (hγ_zero : ∀ t ∈ Set.Ioo (t₀ - δ) (t₀ + δ), γ t 0 = 0)
    (hγ_last : ∀ t ∈ Set.Ioo (t₀ - δ) (t₀ + δ), γ t (Fin.last r) ≤ 1)
    (hγ_P : ∀ᶠ t in 𝓝 t₀, t ∈ Set.Ioo (t₀ - δ) (t₀ + δ) → P (γ t))
    (hγ_beta : ∀ t ∈ Set.Ioo (t₀ - δ) (t₀ + δ), staircaseBeta r (γ t) = staircaseBeta r x)
    (hFG : ∀ t ∈ Set.Ioo (t₀ - δ) (t₀ + δ), staircaseF r (γ t) = G t + C) :
    IsLocalMin G t₀ := by
  have hx_strict : StrictMono x := (isStrictStaircase_iff.mp hx).2.1
  have ht₀ : t₀ ∈ Set.Ioo (t₀ - δ) (t₀ + δ) := ⟨by linarith, by linarith⟩
  have hcoord : ∀ a : Fin (r + 1), ContinuousAt (fun t ↦ γ t a) t₀ := fun a ↦
    (continuousAt_pi.mp hγ_cont) a
  have hev_mono : ∀ᶠ t in 𝓝 t₀, StrictMono (γ t) := by
    simp_rw [Fin.strictMono_iff_lt_succ]
    refine eventually_all.mpr fun i ↦ ?_
    have hlt : γ t₀ i.castSucc < γ t₀ i.succ := by
      rw [hγ0]; exact hx_strict Fin.castSucc_lt_succ
    exact (hcoord i.castSucc).eventually_lt (hcoord i.succ) hlt
  have hγ_tend : Tendsto γ (𝓝 t₀) (𝓝 x) := hγ0 ▸ hγ_cont.tendsto
  have hev_min : ∀ᶠ t in 𝓝 t₀,
      (IsStrictStaircase r (γ t) ∧ P (γ t) ∧ staircaseBeta r (γ t) = staircaseBeta r x) →
      staircaseF r x ≤ staircaseF r (γ t) :=
    hγ_tend.eventually (eventually_nhdsWithin_iff.mp hmin)
  rw [IsLocalMin, IsMinFilter]
  filter_upwards [hev_mono, hγ_P, hev_min, Ioo_mem_nhds ht₀.1 ht₀.2] with
    t hmono hP hle hIoo
  have hstrict_t : IsStrictStaircase r (γ t) :=
    isStrictStaircase_iff.mpr ⟨hγ_zero t hIoo, hmono, hγ_last t hIoo⟩
  have hF_le : staircaseF r (γ t₀) ≤ staircaseF r (γ t) := by
    rw [hγ0]; exact hle ⟨hstrict_t, hP hIoo, hγ_beta t hIoo⟩
  linarith [hFG t₀ ht₀, hFG t hIoo]

private lemma isLocalMin_of_interior_curve {r : ℕ} {x : Fin (r + 1) → ℝ}
    (hx : IsStrictStaircase r x) (hxr : x (Fin.last r) < 1)
    (hmin : IsLocalMinOn (staircaseF r)
      {y | IsStrictStaircase r y ∧ y (Fin.last r) < 1 ∧ staircaseBeta r y = staircaseBeta r x} x)
    {γ : ℝ → Fin (r + 1) → ℝ} {G : ℝ → ℝ} {t₀ δ C : ℝ} (hδ : 0 < δ)
    (hγ0 : γ t₀ = x) (hγ_cont : ContinuousAt γ t₀)
    (hγ_zero : ∀ t ∈ Set.Ioo (t₀ - δ) (t₀ + δ), γ t 0 = 0)
    (hγ_beta : ∀ t ∈ Set.Ioo (t₀ - δ) (t₀ + δ), staircaseBeta r (γ t) = staircaseBeta r x)
    (hFG : ∀ t ∈ Set.Ioo (t₀ - δ) (t₀ + δ), staircaseF r (γ t) = G t + C) :
    IsLocalMin G t₀ := by
  have hcoord : ContinuousAt (fun t ↦ γ t (Fin.last r)) t₀ :=
    (continuousAt_pi.mp hγ_cont) (Fin.last r)
  have hev_last : ∀ᶠ t in 𝓝 t₀, γ t (Fin.last r) < 1 :=
    hcoord.eventually_lt continuousAt_const (by rwa [hγ0])
  have hx_strict : StrictMono x := (isStrictStaircase_iff.mp hx).2.1
  have ht₀ : t₀ ∈ Set.Ioo (t₀ - δ) (t₀ + δ) := ⟨by linarith, by linarith⟩
  have hcoord_all : ∀ a : Fin (r + 1), ContinuousAt (fun t ↦ γ t a) t₀ := fun a ↦
    (continuousAt_pi.mp hγ_cont) a
  have hev_mono : ∀ᶠ t in 𝓝 t₀, StrictMono (γ t) := by
    simp_rw [Fin.strictMono_iff_lt_succ]
    refine eventually_all.mpr fun i ↦ ?_
    exact (hcoord_all i.castSucc).eventually_lt (hcoord_all i.succ)
      (by rw [hγ0]; exact hx_strict Fin.castSucc_lt_succ)
  have hγ_tend : Tendsto γ (𝓝 t₀) (𝓝 x) := hγ0 ▸ hγ_cont.tendsto
  have hev_min : ∀ᶠ t in 𝓝 t₀,
      (IsStrictStaircase r (γ t) ∧ γ t (Fin.last r) < 1 ∧
        staircaseBeta r (γ t) = staircaseBeta r x) →
      staircaseF r x ≤ staircaseF r (γ t) :=
    hγ_tend.eventually (eventually_nhdsWithin_iff.mp hmin)
  rw [IsLocalMin, IsMinFilter]
  filter_upwards [hev_mono, hev_last, hev_min, Ioo_mem_nhds ht₀.1 ht₀.2] with
    t hmono hlast hle hIoo
  have hstrict_t : IsStrictStaircase r (γ t) :=
    isStrictStaircase_iff.mpr ⟨hγ_zero t hIoo, hmono, hlast.le⟩
  have hF_le : staircaseF r (γ t₀) ≤ staircaseF r (γ t) := by
    rw [hγ0]; exact hle ⟨hstrict_t, hlast, hγ_beta t hIoo⟩
  linarith [hFG t₀ ht₀, hFG t hIoo]

private lemma isLocalMin_of_boundary_curve {r : ℕ} {x : Fin (r + 1) → ℝ}
    (hx : IsStrictStaircase r x)
    (hmin : IsLocalMinOn (staircaseF r)
      {y | IsStrictStaircase r y ∧ y (Fin.last r) = 1 ∧ staircaseBeta r y = staircaseBeta r x} x)
    {γ : ℝ → Fin (r + 1) → ℝ} {G : ℝ → ℝ} {t₀ δ C : ℝ} (hδ : 0 < δ)
    (hγ0 : γ t₀ = x) (hγ_cont : ContinuousAt γ t₀)
    (hγ_zero : ∀ t ∈ Set.Ioo (t₀ - δ) (t₀ + δ), γ t 0 = 0)
    (hγ_last : ∀ t ∈ Set.Ioo (t₀ - δ) (t₀ + δ), γ t (Fin.last r) = 1)
    (hγ_beta : ∀ t ∈ Set.Ioo (t₀ - δ) (t₀ + δ), staircaseBeta r (γ t) = staircaseBeta r x)
    (hFG : ∀ t ∈ Set.Ioo (t₀ - δ) (t₀ + δ), staircaseF r (γ t) = G t + C) :
    IsLocalMin G t₀ :=
  isLocalMin_of_curve hx hmin hδ hγ0 hγ_cont hγ_zero
    (fun t ht ↦ (hγ_last t ht).le) (Eventually.of_forall hγ_last) hγ_beta hFG

private lemma sum_staircase_gaps (r : ℕ) (x : Fin (r + 1) → ℝ) :
    ∑ i : Fin r, (x i.succ - x i.castSucc) = x (Fin.last r) - x 0 := by
  induction r with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    have hstep := ih (fun j : Fin (n + 1) ↦ x j.castSucc)
    simp only [Fin.castSucc_zero] at hstep
    have hsucc : ∀ i : Fin n, i.castSucc.succ = i.succ.castSucc := fun _ ↦ rfl
    simp_rw [hsucc]
    rw [hstep]
    simp only [Fin.succ_last]
    ring

/-! ### 2. Interior Local Minimizers ($x_r < 1$) -/

private noncomputable def interiorCurve {r : ℕ} (hr : 4 ≤ r) (x : Fin (r + 1) → ℝ) (t : ℝ) :
    Fin (r + 1) → ℝ :=
  let K := x ⟨1, by omega⟩ * (x (Fin.last r) - x ⟨r - 1, by omega⟩)
  fun k ↦
    if k = ⟨1, by omega⟩ then K / (t - x ⟨r - 1, by omega⟩)
    else if k = Fin.last r then t
    else x k

private lemma interiorCurve_eq_of_ne {r : ℕ} (hr : 4 ≤ r) (x : Fin (r + 1) → ℝ) (t : ℝ)
    {k : Fin (r + 1)} (hk1 : k.1 ≠ 1) (hkr : k.1 ≠ r) :
    interiorCurve hr x t k = x k := by
  have h1 : k ≠ ⟨1, by omega⟩ := fun h ↦ hk1 (congrArg Fin.val h)
  have h2 : k ≠ Fin.last r := fun h ↦ hkr (congrArg Fin.val h)
  dsimp [interiorCurve]
  rw [ite_eq_right_iff.mpr (fun h ↦ (h1 h).elim), ite_eq_right_iff.mpr (fun h ↦ (h2 h).elim)]

private lemma interiorCurve_last {r : ℕ} (hr : 4 ≤ r) (x : Fin (r + 1) → ℝ) (t : ℝ) :
    interiorCurve hr x t (Fin.last r) = t := by
  have h1 : Fin.last r ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]; omega
  dsimp [interiorCurve]
  rw [ite_eq_right_iff.mpr (fun h ↦ (h1 h).elim), ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)]

private lemma interiorCurve_one {r : ℕ} (hr : 4 ≤ r) (x : Fin (r + 1) → ℝ) (t : ℝ) :
    interiorCurve hr x t ⟨1, by omega⟩ =
      (x ⟨1, by omega⟩ * (x (Fin.last r) - x ⟨r - 1, by omega⟩)) /
        (t - x ⟨r - 1, by omega⟩) := by
  simp [interiorCurve]

private lemma interiorCurve_genSum_sub {r : ℕ} (hr : 4 ≤ r) (f : ℝ → ℝ)
    (x : Fin (r + 1) → ℝ) (hx0 : x 0 = 0) (t : ℝ) :
    (∑ i : Fin r,
        (interiorCurve hr x t i.succ - interiorCurve hr x t i.castSucc) *
          f (interiorCurve hr x t ⟨r - i.1, by omega⟩)) -
      (∑ i : Fin r, (x i.succ - x i.castSucc) * f (x ⟨r - i.1, by omega⟩)) =
    let u := (x ⟨1, by omega⟩ * (x (Fin.last r) - x ⟨r - 1, by omega⟩)) /
      (t - x ⟨r - 1, by omega⟩)
    (u * f t + (x ⟨2, by omega⟩ - u) * f (x ⟨r - 1, by omega⟩) +
        (t - x ⟨r - 1, by omega⟩) * f u) -
      (x ⟨1, by omega⟩ * f (x (Fin.last r)) +
        (x ⟨2, by omega⟩ - x ⟨1, by omega⟩) * f (x ⟨r - 1, by omega⟩) +
        (x (Fin.last r) - x ⟨r - 1, by omega⟩) * f (x ⟨1, by omega⟩)) := by
  let y := interiorCurve hr x t
  let term : (Fin (r + 1) → ℝ) → Fin r → ℝ := fun z i ↦
    (z i.succ - z i.castSucc) * f (z ⟨r - i.1, by omega⟩)
  have hy_eq : ∀ k : Fin (r + 1), k.1 ≠ 1 → k.1 ≠ r → y k = x k := fun k hk1 hkr ↦
    interiorCurve_eq_of_ne hr x t hk1 hkr
  change (∑ i : Fin r, term y i) - (∑ i : Fin r, term x i) = _
  rw [← Finset.sum_sub_distrib]
  let i₀ : Fin r := ⟨0, by omega⟩
  let i₁ : Fin r := ⟨1, by omega⟩
  let i₂ : Fin r := ⟨r - 1, by omega⟩
  let S : Finset (Fin r) := {i₀, i₁, i₂}
  have hzero : ∀ i ∈ Finset.univ, i ∉ S → term y i - term x i = 0 := by
    intro i _ hiS
    have hne0 : i.1 ≠ 0 := fun h ↦ hiS (by simp [S, i₀, Fin.ext_iff, h])
    have hne1 : i.1 ≠ 1 := fun h ↦ hiS (by simp [S, i₁, Fin.ext_iff, h])
    have hner : i.1 ≠ r - 1 := fun h ↦ hiS (by simp [S, i₂, Fin.ext_iff, h])
    have hi_lt : i.1 < r := i.2
    dsimp only [term]
    rw [hy_eq i.succ (by dsimp; omega) (by dsimp; omega),
      hy_eq i.castSucc (by dsimp; omega) (by dsimp; omega),
      hy_eq ⟨r - i.1, by omega⟩ (by dsimp; omega) (by dsimp; omega), sub_self]
  rw [← Finset.sum_subset (Finset.subset_univ S) hzero]
  have h012 : i₀ ∉ ({i₁, i₂} : Finset (Fin r)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, i₀, i₁, i₂, Fin.ext_iff]; omega
  have h12 : i₁ ≠ i₂ := by simp only [ne_eq, i₁, i₂, Fin.ext_iff]; omega
  rw [show S = Insert.insert i₀ {i₁, i₂} from rfl, Finset.sum_insert h012, Finset.sum_pair h12]
  have hy1 : y ⟨1, by omega⟩ =
      (x ⟨1, by omega⟩ * (x (Fin.last r) - x ⟨r - 1, by omega⟩)) /
        (t - x ⟨r - 1, by omega⟩) := interiorCurve_one hr x t
  have hyr : y (Fin.last r) = t := interiorCurve_last hr x t
  have hd0 : term y i₀ - term x i₀ =
      y ⟨1, by omega⟩ * f (y (Fin.last r)) - x ⟨1, by omega⟩ * f (x (Fin.last r)) := by
    dsimp only [term]
    have hs : i₀.succ = ⟨1, by omega⟩ := rfl
    have hc : i₀.castSucc = 0 := rfl
    have hl : (⟨r - i₀.1, by omega⟩ : Fin (r + 1)) = Fin.last r := by ext; simp [i₀]
    rw [hs, hc, hl, hy_eq 0 (by rw [Fin.val_zero]; omega) (by rw [Fin.val_zero]; omega),
      hx0, sub_zero, sub_zero]
  have hd1 : term y i₁ - term x i₁ =
      (x ⟨2, by omega⟩ - y ⟨1, by omega⟩) * f (x ⟨r - 1, by omega⟩) -
        (x ⟨2, by omega⟩ - x ⟨1, by omega⟩) * f (x ⟨r - 1, by omega⟩) := by
    dsimp only [term]
    have hs : i₁.succ = ⟨2, by omega⟩ := rfl
    have hc : i₁.castSucc = ⟨1, by omega⟩ := rfl
    have hl : (⟨r - i₁.1, by omega⟩ : Fin (r + 1)) = ⟨r - 1, by omega⟩ := rfl
    rw [hs, hc, hl, hy_eq ⟨2, by omega⟩ (by dsimp; omega) (by dsimp; omega),
      hy_eq ⟨r - 1, by omega⟩ (by dsimp; omega) (by dsimp; omega)]
  have hd2 : term y i₂ - term x i₂ =
      (y (Fin.last r) - x ⟨r - 1, by omega⟩) * f (y ⟨1, by omega⟩) -
        (x (Fin.last r) - x ⟨r - 1, by omega⟩) * f (x ⟨1, by omega⟩) := by
    dsimp only [term]
    have hs : i₂.succ = Fin.last r := by ext; dsimp [i₂]; omega
    have hc : i₂.castSucc = ⟨r - 1, by omega⟩ := rfl
    have hl : (⟨r - i₂.1, by omega⟩ : Fin (r + 1)) = ⟨1, by omega⟩ := by ext; dsimp [i₂]; omega
    rw [hs, hc, hl, hy_eq ⟨r - 1, by omega⟩ (by dsimp; omega) (by dsimp; omega)]
  rw [hd0, hd1, hd2, hy1, hyr]
  ring

private lemma interior_xr_lt_half {r : ℕ} (hr : 4 ≤ r) {x : Fin (r + 1) → ℝ}
    (hx : IsStrictStaircase r x) (hxr : x (Fin.last r) < 1)
    (hmin : IsLocalMinOn (staircaseF r)
      {y | IsStrictStaircase r y ∧ y (Fin.last r) < 1 ∧ staircaseBeta r y = staircaseBeta r x} x) :
    x (Fin.last r) < 1 / 2 := by
  obtain ⟨hx0, hstrict, _⟩ := isStrictStaircase_iff.mp hx
  set a : ℝ := x ⟨r - 1, by omega⟩
  set b : ℝ := x (Fin.last r)
  set c : ℝ := x ⟨1, by omega⟩
  have hc_pos : 0 < c := hx0 ▸ hstrict (by simp [Fin.lt_def])
  have hab : a < b := hstrict (by simp [Fin.lt_def]; omega)
  have hgap_pos : 0 < b - a := sub_pos.mpr hab
  set K : ℝ := c * (b - a) with hK_def
  set δ : ℝ := (b - a) / 2 with hδ_def
  have hδ : 0 < δ := half_pos hgap_pos
  let γ := interiorCurve hr x
  let G : ℝ → ℝ := fun t ↦
    -K ^ 3 / (t - a) ^ 2 + K ^ 2 / (t - a) + K * (2 * a - 3 * a ^ 2) +
      K * (1 - 3 * a) * (t - a) - K * (t - a) ^ 2
  let G' : ℝ → ℝ := fun t ↦
    2 * K ^ 3 / (t - a) ^ 3 - K ^ 2 / (t - a) ^ 2 + K * (1 - 3 * a) - 2 * K * (t - a)
  have hγ0 : γ b = x := by
    ext k
    dsimp [γ]
    by_cases hk1 : k = ⟨1, by omega⟩
    · subst hk1; rw [interiorCurve_one]; change K / (b - a) = c
      rw [hK_def, mul_div_cancel_right₀ _ hgap_pos.ne']
    · by_cases hkl : k = Fin.last r
      · subst hkl; exact interiorCurve_last hr x b
      · exact interiorCurve_eq_of_ne hr x b (fun h ↦ hk1 (Fin.ext h))
          (fun h ↦ hkl (Fin.ext h))
  have hγ_cont : ContinuousAt γ b := by
    rw [continuousAt_pi]; intro k; dsimp [γ, interiorCurve]; split_ifs
    · exact continuousAt_const.div (continuousAt_id.sub continuousAt_const) hgap_pos.ne'
    · exact continuousAt_id
    · exact continuousAt_const
  have hγ_zero : ∀ t ∈ Set.Ioo (b - δ) (b + δ), γ t 0 = 0 := fun t _ ↦ by
    have h := interiorCurve_eq_of_ne hr x t (by rw [Fin.val_zero]; omega)
      (by rw [Fin.val_zero]; omega)
    dsimp [γ]; rw [h, hx0]
  have hγ_beta : ∀ t ∈ Set.Ioo (b - δ) (b + δ), staircaseBeta r (γ t) = staircaseBeta r x := by
    intro t ht
    have hta : t - a ≠ 0 := by linarith [ht.1, hδ_def]
    have hdiff := interiorCurve_genSum_sub hr id x hx0 t
    simp only [id_eq] at hdiff
    have hrhs0 :
        ((K / (t - a)) * t + (x ⟨2, by omega⟩ - K / (t - a)) * a + (t - a) * (K / (t - a))) -
          (c * b + (x ⟨2, by omega⟩ - c) * a + (b - a) * c) = 0 := by
      rw [hK_def]; field_simp [hta]; ring
    exact sub_eq_zero.mp (by rw [staircaseBeta_def, staircaseBeta_def]; exact hdiff.trans hrhs0)
  have hFG : ∀ t ∈ Set.Ioo (b - δ) (b + δ),
      staircaseF r (γ t) = G t + (staircaseF r x - G b) := by
    intro t ht
    have hta : t - a ≠ 0 := by linarith [ht.1, hδ_def]
    have hdiff := interiorCurve_genSum_sub hr psi x hx0 t
    have hGt : ∀ s : ℝ, s - a ≠ 0 →
        (K / (s - a)) * psi s + (x ⟨2, by omega⟩ - K / (s - a)) * psi a +
          (s - a) * psi (K / (s - a)) = G s + x ⟨2, by omega⟩ * psi a := by
      intro s hsa; dsimp [G]; rw [psi_apply, psi_apply, psi_apply]; field_simp [hsa]; ring
    have hF_sub : staircaseF r (γ t) - staircaseF r x = G t - G b := by
      rw [staircaseF_def, staircaseF_def, hdiff]
      have ht_eq := hGt t hta
      have hKb : K / (b - a) = c := by rw [hK_def, mul_div_cancel_right₀ _ hgap_pos.ne']
      have hb_eq := hGt b hgap_pos.ne'; rw [hKb] at hb_eq
      change ((K / (t - a)) * psi t + (x ⟨2, by omega⟩ - K / (t - a)) * psi a +
          (t - a) * psi (K / (t - a))) -
        (c * psi b + (x ⟨2, by omega⟩ - c) * psi a + (b - a) * psi c) = G t - G b
      linarith
    linarith
  have hminG : IsLocalMin G b :=
    isLocalMin_of_interior_curve hx hxr hmin hδ hγ0 hγ_cont hγ_zero hγ_beta hFG
  have hdG : ∀ t ∈ Set.Ioo (b - δ) (b + δ), HasDerivAt G (G' t) t := by
    intro t ht
    have hta : t - a ≠ 0 := by linarith [ht.1, hδ_def]
    have h1 := hasDerivAt_div_sq_shift (-K ^ 3) a hta
    have h2 := hasDerivAt_div_shift (K ^ 2) a hta
    have h3 := hasDerivAt_const t (K * (2 * a - 3 * a ^ 2))
    have h4 := ((hasDerivAt_id t).sub_const a).const_mul (K * (1 - 3 * a))
    have h5 := (((hasDerivAt_id t).sub_const a).pow 2).const_mul K
    exact ((((h1.add h2).add h3).add h4).sub h5).congr_deriv (by dsimp [G']; ring)
  have hdG' : HasDerivAt G' (2 * c * (3 * c ^ 2 - c + (b - a) ^ 2) / (a - b)) b := by
    have hba : b - a ≠ 0 := hgap_pos.ne'
    have hab_ne : a - b ≠ 0 := sub_ne_zero.mpr hab.ne
    have h1 := hasDerivAt_div_cube_shift (2 * K ^ 3) a hba
    have h2 := hasDerivAt_div_sq_shift (K ^ 2) a hba
    have h3 := hasDerivAt_const b (K * (1 - 3 * a))
    have h4 := ((hasDerivAt_id b).sub_const a).const_mul (2 * K)
    refine (((h1.sub h2).add h3).sub h4).congr_deriv ?_
    rw [hK_def]; field_simp [hba, hab_ne]; ring
  have hG''_nn := second_deriv_nonneg_of_localMin_hasDerivAt hδ hminG hdG hdG'
  have hout_le : 3 * c ^ 2 - c + (b - a) ^ 2 ≤ 0 := by
    by_contra! hpos
    have hnum_pos : 0 < 2 * c * (3 * c ^ 2 - c + (b - a) ^ 2) := by positivity
    linarith [div_neg_of_pos_of_neg hnum_pos (by linarith : a - b < 0)]
  have hc_lt_third : c < 1 / 3 := by
    by_contra! hc_ge
    have h1 : 0 ≤ c * (3 * c - 1) := mul_nonneg hc_pos.le (by linarith)
    have h2 : 0 < (b - a) ^ 2 := by positivity
    linarith [show 3 * c ^ 2 - c = c * (3 * c - 1) by ring]
  have hgap_lt_half : b - a < 1 / 2 := by
    have hmax : c - 3 * c ^ 2 = 1 / 12 - 3 * (c - 1 / 6) ^ 2 := by ring
    nlinarith [sq_nonneg (c - 1 / 6)]
  obtain ⟨Λ, hΛ⟩ := first_variation_interior hx hxr hmin
  have hbal0 := hΛ ⟨0, by omega⟩
  have hbalr := hΛ ⟨r - 1, by omega⟩
  have hbal_eq : secantA a b + psiDeriv c = secantA 0 c + psiDeriv b := by
    have h0a : (⟨r - 1 - 0, by omega⟩ : Fin (r + 1)) = ⟨r - 1, by omega⟩ := by ext; simp
    have h0b : (⟨r - 0, by omega⟩ : Fin (r + 1)) = Fin.last r := by ext; simp
    have hr0 : (⟨r - 1 - (r - 1), by omega⟩ : Fin (r + 1)) = 0 := by ext; dsimp; omega
    have hr1 : (⟨r - (r - 1), by omega⟩ : Fin (r + 1)) = ⟨1, by omega⟩ := by ext; dsimp; omega
    have hrs : (⟨r - 1, by omega⟩ : Fin r).succ = Fin.last r := by ext; dsimp; omega
    rw [h0a, h0b] at hbal0
    rw [hr0, hr1, hrs, hx0] at hbalr
    exact hbal0.trans hbalr.symm
  have hbal_simp : (b - a) * (1 - 3 * b + (b - a)) = c * (1 - 2 * c) := by
    rw [secantA_apply, secantA_apply, psiDeriv_apply, psiDeriv_apply] at hbal_eq
    have hid : (b - a) * (1 - 3 * b + (b - a)) - c * (1 - 2 * c) =
        -((a + b - a ^ 2 - a * b - b ^ 2 + (2 * c - 3 * c ^ 2)) -
          (0 + c - 0 ^ 2 - 0 * c - c ^ 2 + (2 * b - 3 * b ^ 2))) := by
      ring
    linarith
  have hrhs_pos : 0 < c * (1 - 2 * c) := mul_pos hc_pos (by linarith)
  have hlin_pos : 0 < 1 - 3 * b + (b - a) := by nlinarith
  linarith

private lemma mBeta_le_staircaseF_of_xr_lt_half {r : ℕ} (hr : 1 ≤ r) {x : Fin (r + 1) → ℝ}
    (hx : IsStrictStaircase r x) (hxr : x (Fin.last r) < 1 / 2) :
    mBeta (staircaseBeta r x) ≤ staircaseF r x := by
  have hweak := hx.isWeakStaircase
  have hβ_mem := staircaseBeta_mem_Icc hweak
  have hβ_pos := staircaseBeta_pos hr hx
  obtain ⟨hx0, hmono, _⟩ := isWeakStaircase_iff.mp hweak
  obtain ⟨_, hstrict, _⟩ := isStrictStaircase_iff.mp hx
  set xr : ℝ := x (Fin.last r)
  have hxr_pos : 0 < xr := hx0 ▸ hstrict (by simp [Fin.lt_def]; omega)
  let Δ : Fin r → ℝ := fun i ↦ x i.succ - x i.castSucc
  let u : Fin r → ℝ := fun i ↦ x ⟨r - i.1, by omega⟩
  have hΔ_nn : ∀ i : Fin r, 0 ≤ Δ i := fun i ↦ sub_nonneg.mpr (hmono (Fin.castSucc_le_succ i))
  have hsum_Δ : ∑ i : Fin r, Δ i = xr := by
    simpa [Δ, xr, hx0] using sum_staircase_gaps r x
  set S : ℝ := ∑ i : Fin r, Δ i * u i ^ 2
  have hF_ge : (1 - xr) * S ≤ staircaseF r x := by
    rw [staircaseF_def, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    change (1 - xr) * (Δ i * u i ^ 2) ≤ Δ i * psi (u i)
    rw [psi_apply]
    have h1 : 1 - xr ≤ 1 - u i := by linarith [hmono (Fin.le_last (⟨r - i.1, by omega⟩ : Fin _))]
    have h2 : 0 ≤ Δ i * u i ^ 2 := mul_nonneg (hΔ_nn i) (sq_nonneg _)
    calc (1 - xr) * (Δ i * u i ^ 2) = (Δ i * u i ^ 2) * (1 - xr) := by ring
      _ ≤ (Δ i * u i ^ 2) * (1 - u i) := mul_le_mul_of_nonneg_left h1 h2
      _ = Δ i * (u i ^ 2 * (1 - u i)) := by ring
  have hcs_raw := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i : Fin r ↦ √(Δ i)) (fun i : Fin r ↦ √(Δ i) * u i)
  have hcs_lhs : (∑ i : Fin r, √(Δ i) * (√(Δ i) * u i)) = staircaseBeta r x := by
    rw [staircaseBeta_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    calc √(Δ i) * (√(Δ i) * u i) = (√(Δ i)) ^ 2 * u i := by ring
      _ = Δ i * u i := by rw [Real.sq_sqrt (hΔ_nn i)]
  have hcs_rhs1 : (∑ i : Fin r, (√(Δ i)) ^ 2) = xr := by
    rw [← hsum_Δ]; exact Finset.sum_congr rfl fun i _ ↦ Real.sq_sqrt (hΔ_nn i)
  have hcs_rhs2 : (∑ i : Fin r, (√(Δ i) * u i) ^ 2) = S :=
    Finset.sum_congr rfl fun i _ ↦ by rw [mul_pow, Real.sq_sqrt (hΔ_nn i)]
  rw [hcs_lhs, hcs_rhs1, hcs_rhs2] at hcs_raw
  have hF_gt_sq : (staircaseBeta r x) ^ 2 < staircaseF r x := by
    have h1 : (1 - xr) * (staircaseBeta r x) ^ 2 ≤ (1 - xr) * (xr * S) :=
      mul_le_mul_of_nonneg_left hcs_raw (by linarith)
    have h2 : (1 - xr) * (xr * S) ≤ xr * staircaseF r x := by
      have := mul_le_mul_of_nonneg_left hF_ge hxr_pos.le; linarith
    have hβ2_pos : 0 < (staircaseBeta r x) ^ 2 := by positivity
    have h3 : xr * (staircaseBeta r x) ^ 2 < (1 - xr) * (staircaseBeta r x) ^ 2 :=
      mul_lt_mul_of_pos_right (by linarith) hβ2_pos
    nlinarith
  have hm_le : mBeta (staircaseBeta r x) ≤ (staircaseBeta r x) ^ 2 / 4 :=
    (mBeta_le_quasiStarProfile hβ_mem).trans (quasiStarProfile_le_sq_div_four hβ_mem)
  have hβ2_pos : 0 < (staircaseBeta r x) ^ 2 := by positivity
  linarith

/-- Every interior strict closed staircase local minimizer with $x_r < 1$ satisfies
$M(\beta_r(\mathbf{x})) \le F_r(\mathbf{x})$. -/
theorem no_interior_min_xr_lt_one {r : ℕ} {x : Fin (r + 1) → ℝ}
    (hx : IsStrictStaircase r x) (hxr : x (Fin.last r) < 1)
    (hmin : IsLocalMinOn (staircaseF r)
      {y | IsStrictStaircase r y ∧ y (Fin.last r) < 1 ∧ staircaseBeta r y = staircaseBeta r x} x) :
    mBeta (staircaseBeta r x) ≤ staircaseF r x := by
  rcases le_or_gt r 3 with hr3 | hr4
  · exact mBeta_le_staircaseF_of_le_three hr3 hx
  · exact mBeta_le_staircaseF_of_xr_lt_half (by omega) hx (interior_xr_lt_half hr4 hx hxr hmin)

/-! ### 3. Relative-Interior Local Minimizers on the Boundary Face ($x_r = 1$) -/

private lemma boundary_four_gaps {x : Fin 5 → ℝ}
    (hx : IsStrictStaircase 4 x) (hxr : x (Fin.last 4) = 1)
    (hmin : IsLocalMinOn (staircaseF 4)
      {y | IsStrictStaircase 4 y ∧ y (Fin.last 4) = 1 ∧ staircaseBeta 4 y = staircaseBeta 4 x} x) :
    1 / 3 < x 2 ∧ 0 < x 3 - x 2 ∧ 0 < (x 2 - x 1) - (x 3 - x 2) ∧
      ((x 2 - x 1) - (x 3 - x 2)) * (3 * x 2 - 1) = (x 2 - x 1) ^ 2 + 2 * (x 3 - x 2) ^ 2 := by
  obtain ⟨hx0, hstrict, _⟩ := isStrictStaircase_iff.mp hx
  have hx1_pos : 0 < x 1 := hx0 ▸ hstrict (by decide : (0 : Fin 5) < 1)
  have hx12 : x 1 < x 2 := hstrict (by decide : (1 : Fin 5) < 2)
  have hx23 : x 2 < x 3 := hstrict (by decide : (2 : Fin 5) < 3)
  obtain ⟨Λ, hΛ⟩ := first_variation_boundary hx hxr hmin
  have hb0 := hΛ ⟨0, by decide⟩; have hb1 := hΛ ⟨1, by decide⟩; have hb2 := hΛ ⟨2, by decide⟩
  change secantA (x 3) (x 4) + psiDeriv (x 1) = Λ at hb0
  change secantA (x 2) (x 3) + psiDeriv (x 2) = Λ at hb1
  change secantA (x 1) (x 2) + psiDeriv (x 3) = Λ at hb2
  have hbal01 : secantA (x 3) 1 + psiDeriv (x 1) = secantA (x 2) (x 3) + psiDeriv (x 2) := by
    rw [← (hxr : x 4 = 1)]; exact hb0.trans hb1.symm
  have hbal12 : secantA (x 2) (x 3) + psiDeriv (x 2) = secantA (x 1) (x 2) + psiDeriv (x 3) :=
    hb1.trans hb2.symm
  have hx2_third_eq : x 3 * (1 - x 2) = 2 * x 1 - 3 * (x 1) ^ 2 + 4 * (x 2) ^ 2 - 3 * x 2 := by
    rw [secantA_apply, secantA_apply, psiDeriv_apply, psiDeriv_apply] at hbal01; linarith
  have hx2_gt_third : 1 / 3 < x 2 := by
    by_contra! hx2_le
    have hpsi_lt := psiDeriv_lt_psiDeriv hx12 hx2_le
    rw [psiDeriv_apply, psiDeriv_apply] at hpsi_lt
    have hx2_sq : (x 2) ^ 2 - x 2 < 0 := by nlinarith [hx1_pos.trans hx12]
    have hlhs_pos : 0 < x 3 * (1 - x 2) := mul_pos ((hx1_pos.trans hx12).trans hx23) (by linarith)
    linarith
  have hEdiff : ((x 2 - x 1) - (x 3 - x 2)) * (3 * x 2 - 1) =
      (x 2 - x 1) ^ 2 + 2 * (x 3 - x 2) ^ 2 := by
    rw [secantA_apply, secantA_apply, psiDeriv_apply, psiDeriv_apply] at hbal12
    have hid : ((x 2 - x 1) - (x 3 - x 2)) * (3 * x 2 - 1) -
        ((x 2 - x 1) ^ 2 + 2 * (x 3 - x 2) ^ 2) =
      -((x 2 + x 3 - (x 2) ^ 2 - x 2 * x 3 - (x 3) ^ 2 + (2 * x 2 - 3 * (x 2) ^ 2)) -
        (x 1 + x 2 - (x 1) ^ 2 - x 1 * x 2 - (x 2) ^ 2 + (2 * x 3 - 3 * (x 3) ^ 2))) := by
      ring
    linarith
  have hΔ₃_pos : 0 < x 3 - x 2 := sub_pos.mpr hx23
  have hdiff_pos : 0 < (x 2 - x 1) - (x 3 - x 2) := by
    have hrhs : 0 < (x 2 - x 1) ^ 2 + 2 * (x 3 - x 2) ^ 2 := by positivity
    have hfac : 0 < 3 * x 2 - 1 := by linarith
    nlinarith
  exact ⟨hx2_gt_third, hΔ₃_pos, hdiff_pos, hEdiff⟩

private lemma not_boundary_min_four {x : Fin 5 → ℝ}
    (hx : IsStrictStaircase 4 x) (hxr : x (Fin.last 4) = 1)
    (hmin : IsLocalMinOn (staircaseF 4)
      {y | IsStrictStaircase 4 y ∧ y (Fin.last 4) = 1 ∧ staircaseBeta 4 y = staircaseBeta 4 x} x) :
    False := by
  obtain ⟨hx0, hstrict, _⟩ := isStrictStaircase_iff.mp hx
  have hx4 : x 4 = 1 := hxr
  obtain ⟨_, hΔ₃_pos, hΔ_diff_pos, hEdiff⟩ := boundary_four_gaps hx hxr hmin
  set Δ₂ : ℝ := x 2 - x 1 with hΔ₂_def
  set Δ₃ : ℝ := x 3 - x 2 with hΔ₃_def
  have hΔ₂_pos : 0 < Δ₂ := sub_pos.mpr (hstrict (by decide : (1 : Fin 5) < 2))
  set κ : ℝ := Δ₂ ^ 2 + 2 * Δ₂ * Δ₃ with hκ_def
  set δ : ℝ := Δ₂ / 2 with hδ_def
  have hδ : 0 < δ := half_pos hΔ₂_pos
  let d3 : ℝ → ℝ := fun s ↦ (κ / 2) / (s - 0) - (1 / 2) * s
  let d3' : ℝ → ℝ := fun s ↦ -(κ / 2) / (s - 0) ^ 2 - 1 / 2
  let y2 : ℝ → ℝ := fun s ↦ x 1 + s
  let y3 : ℝ → ℝ := fun s ↦ x 1 + s + d3 s
  let y3' : ℝ → ℝ := fun s ↦ 1 + d3' s
  let γ : ℝ → Fin 5 → ℝ := fun s k ↦
    if k = 0 then 0 else if k = 1 then x 1 else if k = 2 then y2 s
    else if k = 3 then y3 s else 1
  let G : ℝ → ℝ := fun s ↦ d3 s * psi (y2 s) + (1 - y3 s) * psi (x 1) + s * psi (y3 s)
  let G' : ℝ → ℝ := fun s ↦
    d3' s * psi (y2 s) + d3 s * psiDeriv (y2 s) - y3' s * psi (x 1) +
      psi (y3 s) + s * (psiDeriv (y3 s) * y3' s)
  have hd3_at : d3 Δ₂ = Δ₃ := by dsimp [d3]; rw [hκ_def]; field_simp [hΔ₂_pos.ne']; ring
  have hγ0 : γ Δ₂ = x := by
    ext k; fin_cases k
    · simp [γ, hx0]
    · simp [γ]
    · dsimp [γ, y2]; linarith [hΔ₂_def]
    · dsimp [γ, y3]; rw [hd3_at]; linarith [hΔ₂_def, hΔ₃_def]
    · simp [γ, hx4]
  have hγ_cont : ContinuousAt γ Δ₂ := by
    rw [continuousAt_pi]; intro k; fin_cases k
    · exact continuousAt_const
    · exact continuousAt_const
    · exact continuousAt_const.add continuousAt_id
    · exact (continuousAt_const.add continuousAt_id).add
        ((continuousAt_const.div (continuousAt_id.sub continuousAt_const)
          (by simpa using hΔ₂_pos.ne')).sub (continuousAt_const.mul continuousAt_id))
    · exact continuousAt_const
  have hγ_beta : ∀ s ∈ Set.Ioo (Δ₂ - δ) (Δ₂ + δ), staircaseBeta 4 (γ s) = staircaseBeta 4 x := by
    intro s hs; have hs_ne : s ≠ 0 := by linarith [hs.1, hδ_def]
    rw [staircaseBeta_four, staircaseBeta_four, hx0, hx4]
    change (x 1 - 0) * 1 + (y2 s - x 1) * y3 s + (y3 s - y2 s) * y2 s + (1 - y3 s) * x 1 = _
    dsimp [y2, y3, d3]; rw [hκ_def, hΔ₂_def, hΔ₃_def]; field_simp [hs_ne]; ring
  have hFG : ∀ s ∈ Set.Ioo (Δ₂ - δ) (Δ₂ + δ), staircaseF 4 (γ s) = G s + 0 := by
    intro s _; rw [staircaseF_four, add_zero]
    change (x 1 - 0) * psi 1 + (y2 s - x 1) * psi (y3 s) + (y3 s - y2 s) * psi (y2 s) +
      (1 - y3 s) * psi (x 1) = G s
    dsimp [G, y2, y3]; have hpsi1 : psi 1 = 0 := by simp [psi_apply]
    rw [hpsi1]; ring
  have hminG : IsLocalMin G Δ₂ :=
    isLocalMin_of_boundary_curve hx hmin hδ hγ0 hγ_cont
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) hγ_beta hFG
  have hdG : ∀ s ∈ Set.Ioo (Δ₂ - δ) (Δ₂ + δ), HasDerivAt G (G' s) s := by
    intro s hs; have hs0 : s - 0 ≠ 0 := by linarith [hs.1, hδ_def]
    have hd_d3 : HasDerivAt d3 (d3' s) s :=
      ((hasDerivAt_div_shift (κ / 2) 0 hs0).sub
        ((hasDerivAt_id s).const_mul (1 / 2 : ℝ))).congr_deriv (by dsimp [d3']; ring)
    have hd_y2 : HasDerivAt y2 1 s :=
      ((hasDerivAt_const s (x 1)).add (hasDerivAt_id s)).congr_deriv (zero_add _)
    have hd_y3 : HasDerivAt y3 (y3' s) s := hd_y2.add hd_d3
    have hd_py2 : HasDerivAt (fun t ↦ psi (y2 t)) (psiDeriv (y2 s)) s :=
      ((hasDerivAt_psi (y2 s)).comp s hd_y2).congr_deriv (mul_one _)
    have hd_py3 : HasDerivAt (fun t ↦ psi (y3 t)) (psiDeriv (y3 s) * y3' s) s :=
      (hasDerivAt_psi (y3 s)).comp s hd_y3
    exact (((hd_d3.mul hd_py2).add
      (((hasDerivAt_const s 1).sub hd_y3).mul_const (psi (x 1)))).add
      ((hasDerivAt_id s).mul hd_py3)).congr_deriv (by dsimp [G']; ring)
  have hdG' : HasDerivAt G'
      (-Δ₃ * (3 * Δ₂ ^ 3 + Δ₂ ^ 2 * Δ₃ + 7 * Δ₂ * Δ₃ ^ 2 - 2 * Δ₃ ^ 3) /
        (Δ₂ * (Δ₂ - Δ₃))) Δ₂ := by
    have hs0 : Δ₂ - 0 ≠ 0 := by simpa using hΔ₂_pos.ne'
    have hd_d3 : HasDerivAt d3 (d3' Δ₂) Δ₂ :=
      ((hasDerivAt_div_shift (κ / 2) 0 hs0).sub
        ((hasDerivAt_id Δ₂).const_mul (1 / 2 : ℝ))).congr_deriv (by dsimp [d3']; ring)
    have hd_d3' : HasDerivAt d3' (κ / (Δ₂ - 0) ^ 3) Δ₂ :=
      ((hasDerivAt_div_sq_shift (-(κ / 2)) 0 hs0).sub
        (hasDerivAt_const Δ₂ (1 / 2 : ℝ))).congr_deriv (by ring)
    have hd_y2 : HasDerivAt y2 1 Δ₂ :=
      ((hasDerivAt_const Δ₂ (x 1)).add (hasDerivAt_id Δ₂)).congr_deriv (zero_add _)
    have hd_y3 : HasDerivAt y3 (y3' Δ₂) Δ₂ := hd_y2.add hd_d3
    have hd_y3' : HasDerivAt y3' (κ / (Δ₂ - 0) ^ 3) Δ₂ :=
      ((hasDerivAt_const Δ₂ (1 : ℝ)).add hd_d3').congr_deriv (zero_add _)
    have hd_py2 : HasDerivAt (fun t ↦ psi (y2 t)) (psiDeriv (y2 Δ₂)) Δ₂ :=
      ((hasDerivAt_psi (y2 Δ₂)).comp Δ₂ hd_y2).congr_deriv (mul_one _)
    have hd_pdy2 : HasDerivAt (fun t ↦ psiDeriv (y2 t)) (2 - 6 * y2 Δ₂) Δ₂ :=
      ((hasDerivAt_psiDeriv (y2 Δ₂)).comp Δ₂ hd_y2).congr_deriv (mul_one _)
    have hd_py3 : HasDerivAt (fun t ↦ psi (y3 t)) (psiDeriv (y3 Δ₂) * y3' Δ₂) Δ₂ :=
      (hasDerivAt_psi (y3 Δ₂)).comp Δ₂ hd_y3
    have hd_pdy3 : HasDerivAt (fun t ↦ psiDeriv (y3 t)) ((2 - 6 * y3 Δ₂) * y3' Δ₂) Δ₂ :=
      (hasDerivAt_psiDeriv (y3 Δ₂)).comp Δ₂ hd_y3
    refine (((((hd_d3'.mul hd_py2).add (hd_d3.mul hd_pdy2)).sub
      (hd_y3'.mul_const (psi (x 1)))).add hd_py3).add
      ((hasDerivAt_id Δ₂).mul (hd_pdy3.mul hd_y3'))).congr_deriv ?_
    have hx1_eq : x 1 = ((Δ₂ ^ 2 + 2 * Δ₃ ^ 2) / (Δ₂ - Δ₃) + 1 - 3 * Δ₂) / 3 := by
      have h3x2 : 3 * x 2 - 1 = (Δ₂ ^ 2 + 2 * Δ₃ ^ 2) / (Δ₂ - Δ₃) := by
        rw [eq_div_iff hΔ_diff_pos.ne']; linarith [hEdiff]
      linarith [hΔ₂_def]
    dsimp [y2, y3, y3', d3, d3']
    simp only [psi_apply, psiDeriv_apply, hκ_def, hx1_eq]
    have hΔ₂_ne : Δ₂ ≠ 0 := hΔ₂_pos.ne'; have hdiff_ne : Δ₂ - Δ₃ ≠ 0 := hΔ_diff_pos.ne'
    field_simp [hΔ₂_ne, hdiff_ne]; ring
  have hG''_nn := second_deriv_nonneg_of_localMin_hasDerivAt hδ hminG hdG hdG'
  have hbrack_pos : 0 < 3 * Δ₂ ^ 3 + Δ₂ ^ 2 * Δ₃ + 7 * Δ₂ * Δ₃ ^ 2 - 2 * Δ₃ ^ 3 := by
    have hid : 3 * Δ₂ ^ 3 + Δ₂ ^ 2 * Δ₃ + 7 * Δ₂ * Δ₃ ^ 2 - 2 * Δ₃ ^ 3 =
        3 * Δ₂ ^ 3 + Δ₂ ^ 2 * Δ₃ + 5 * Δ₂ * Δ₃ ^ 2 + 2 * Δ₃ ^ 2 * (Δ₂ - Δ₃) := by ring
    rw [hid]; positivity
  have hG''_neg :
      -Δ₃ * (3 * Δ₂ ^ 3 + Δ₂ ^ 2 * Δ₃ + 7 * Δ₂ * Δ₃ ^ 2 - 2 * Δ₃ ^ 3) /
        (Δ₂ * (Δ₂ - Δ₃)) < 0 :=
    div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hΔ₃_pos) hbrack_pos)
      (mul_pos hΔ₂_pos hΔ_diff_pos)
  linarith

private lemma not_boundary_min_five {x : Fin 6 → ℝ}
    (hx : IsStrictStaircase 5 x) (hxr : x (Fin.last 5) = 1)
    (hmin : IsLocalMinOn (staircaseF 5)
      {y | IsStrictStaircase 5 y ∧ y (Fin.last 5) = 1 ∧ staircaseBeta 5 y = staircaseBeta 5 x} x) :
    False := by
  obtain ⟨hx0, hstrict, _⟩ := isStrictStaircase_iff.mp hx
  have hx5 : x 5 = 1 := hxr
  have hx1_pos : 0 < x 1 := hx0 ▸ hstrict (by decide : (0 : Fin 6) < 1)
  have hx12 : x 1 < x 2 := hstrict (by decide : (1 : Fin 6) < 2)
  have hx23 : x 2 < x 3 := hstrict (by decide : (2 : Fin 6) < 3)
  have hx34 : x 3 < x 4 := hstrict (by decide : (3 : Fin 6) < 4)
  obtain ⟨Λ, hΛ⟩ := first_variation_boundary hx hxr hmin
  have hb0 := hΛ ⟨0, by decide⟩; have hb2 := hΛ ⟨2, by decide⟩
  change secantA (x 4) (x 5) + psiDeriv (x 1) = Λ at hb0
  change secantA (x 2) (x 3) + psiDeriv (x 3) = Λ at hb2
  have hbal : secantA (x 4) 1 + psiDeriv (x 1) = secantA (x 2) (x 3) + psiDeriv (x 3) := by
    rw [← hx5]; exact hb0.trans hb2.symm
  have hx3_gt_third : 1 / 3 < x 3 := by
    by_contra! hx3_le
    have hpsi_lt := psiDeriv_lt_psiDeriv (hx12.trans hx23) hx3_le
    have hA_pos := secantA_pos (hx1_pos.trans hx12) ((hx1_pos.trans hx12).trans hx23) (by linarith)
    have hA1_neg := secantA_one_neg (((hx1_pos.trans hx12).trans hx23).trans hx34)
    linarith
  have hx4_gt_third : 1 / 3 < x 4 := hx3_gt_third.trans hx34
  have hgap21 : 0 < x 2 - x 1 := sub_pos.mpr hx12
  have hgap43 : 0 < x 4 - x 3 := sub_pos.mpr hx34
  set M : ℝ := (x 2 - x 1) * (x 4 - x 3) with hM_def
  set δ : ℝ := (x 2 - x 1) / 2 with hδ_def
  have hδ : 0 < δ := half_pos hgap21
  let y4 : ℝ → ℝ := fun s ↦ x 3 + M / (s - x 1)
  let y4' : ℝ → ℝ := fun s ↦ -M / (s - x 1) ^ 2
  let γ : ℝ → Fin 6 → ℝ := fun s k ↦
    if k = 0 then 0 else if k = 1 then x 1 else if k = 2 then s
    else if k = 3 then x 3 else if k = 4 then y4 s else 1
  let G : ℝ → ℝ := fun s ↦
    (s - x 1) * psi (y4 s) + (x 3 - s) * psi (x 3) + (y4 s - x 3) * psi s +
      (1 - y4 s) * psi (x 1)
  let G' : ℝ → ℝ := fun s ↦
    psi (y4 s) + (s - x 1) * (psiDeriv (y4 s) * y4' s) - psi (x 3) +
      y4' s * psi s + (y4 s - x 3) * psiDeriv s - y4' s * psi (x 1)
  have hy4_at : y4 (x 2) = x 4 := by
    dsimp [y4]; rw [hM_def, mul_div_cancel_left₀ _ hgap21.ne']; ring
  have hγ0 : γ (x 2) = x := by
    ext k; fin_cases k <;> simp [γ, hx0, hy4_at, hx5]
  have hγ_cont : ContinuousAt γ (x 2) := by
    rw [continuousAt_pi]; intro k; fin_cases k
    · exact continuousAt_const
    · exact continuousAt_const
    · exact continuousAt_id
    · exact continuousAt_const
    · exact continuousAt_const.add
        (continuousAt_const.div (continuousAt_id.sub continuousAt_const) hgap21.ne')
    · exact continuousAt_const
  have hγ_beta : ∀ s ∈ Set.Ioo (x 2 - δ) (x 2 + δ), staircaseBeta 5 (γ s) = staircaseBeta 5 x := by
    intro s hs; have hs_ne : s - x 1 ≠ 0 := by linarith [hs.1, hδ_def]
    rw [staircaseBeta_five, staircaseBeta_five, hx0, hx5]
    change (x 1 - 0) * 1 + (s - x 1) * y4 s + (x 3 - s) * x 3 + (y4 s - x 3) * s +
      (1 - y4 s) * x 1 = _
    dsimp [y4]; rw [hM_def]; field_simp [hs_ne]; ring
  have hFG : ∀ s ∈ Set.Ioo (x 2 - δ) (x 2 + δ), staircaseF 5 (γ s) = G s + 0 := by
    intro s _; rw [staircaseF_five, add_zero]
    change (x 1 - 0) * psi 1 + (s - x 1) * psi (y4 s) + (x 3 - s) * psi (x 3) +
      (y4 s - x 3) * psi s + (1 - y4 s) * psi (x 1) = G s
    dsimp [G]; have hpsi1 : psi 1 = 0 := by simp [psi_apply]
    rw [hpsi1]; ring
  have hminG : IsLocalMin G (x 2) :=
    isLocalMin_of_boundary_curve hx hmin hδ hγ0 hγ_cont
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) hγ_beta hFG
  have hdG : ∀ s ∈ Set.Ioo (x 2 - δ) (x 2 + δ), HasDerivAt G (G' s) s := by
    intro s hs; have hs_ne : s - x 1 ≠ 0 := by linarith [hs.1, hδ_def]
    have hd_y4 : HasDerivAt y4 (y4' s) s :=
      ((hasDerivAt_const s (x 3)).add (hasDerivAt_div_shift M (x 1) hs_ne)).congr_deriv
        (zero_add _)
    have hd_py4 : HasDerivAt (fun t ↦ psi (y4 t)) (psiDeriv (y4 s) * y4' s) s :=
      (hasDerivAt_psi (y4 s)).comp s hd_y4
    exact ((((((hasDerivAt_id s).sub_const (x 1)).mul hd_py4).add
      (((hasDerivAt_const s (x 3)).sub (hasDerivAt_id s)).mul_const (psi (x 3)))).add
      ((hd_y4.sub_const (x 3)).mul (hasDerivAt_psi s))).add
      (((hasDerivAt_const s 1).sub hd_y4).mul_const (psi (x 1)))).congr_deriv
      (by dsimp [G']; ring)
  have hdG' : HasDerivAt G'
      (-(2 * (x 4 - x 3) / (x 2 - x 1)) *
        ((x 2 - x 1) ^ 2 + (x 4 - x 3) * (3 * x 4 - 1))) (x 2) := by
    have hs_ne : x 2 - x 1 ≠ 0 := hgap21.ne'
    have hd_y4 : HasDerivAt y4 (y4' (x 2)) (x 2) :=
      ((hasDerivAt_const (x 2) (x 3)).add (hasDerivAt_div_shift M (x 1) hs_ne)).congr_deriv
        (zero_add _)
    have hd_y4' : HasDerivAt y4' (2 * M / (x 2 - x 1) ^ 3) (x 2) :=
      (hasDerivAt_div_sq_shift (-M) (x 1) hs_ne).congr_deriv (by ring)
    have hd_py4 : HasDerivAt (fun t ↦ psi (y4 t)) (psiDeriv (y4 (x 2)) * y4' (x 2)) (x 2) :=
      (hasDerivAt_psi (y4 (x 2))).comp (x 2) hd_y4
    have hd_pdy4 : HasDerivAt (fun t ↦ psiDeriv (y4 t))
        ((2 - 6 * y4 (x 2)) * y4' (x 2)) (x 2) :=
      (hasDerivAt_psiDeriv (y4 (x 2))).comp (x 2) hd_y4
    refine (((((hd_py4.add
      (((hasDerivAt_id (x 2)).sub_const (x 1)).mul (hd_pdy4.mul hd_y4'))).sub
      (hasDerivAt_const (x 2) (psi (x 3)))).add (hd_y4'.mul (hasDerivAt_psi (x 2)))).add
      ((hd_y4.sub_const (x 3)).mul (hasDerivAt_psiDeriv (x 2)))).sub
      (hd_y4'.mul_const (psi (x 1)))).congr_deriv ?_
    simp only [Pi.mul_apply, id_eq]; rw [hy4_at]; dsimp [y4']
    simp only [psi_apply, psiDeriv_apply, hM_def]; field_simp [hs_ne]; ring
  have hG''_nn := second_deriv_nonneg_of_localMin_hasDerivAt hδ hminG hdG hdG'
  have h3x4_pos : 0 < 3 * x 4 - 1 := by linarith
  have hfac1 : 0 < 2 * (x 4 - x 3) / (x 2 - x 1) := by positivity
  have hfac2 : 0 < (x 2 - x 1) ^ 2 + (x 4 - x 3) * (3 * x 4 - 1) := by positivity
  linarith [show -(2 * (x 4 - x 3) / (x 2 - x 1)) *
    ((x 2 - x 1) ^ 2 + (x 4 - x 3) * (3 * x 4 - 1)) < 0 by nlinarith]

private def highBoundaryCurve {r : ℕ} (hr : 6 ≤ r) (x : Fin (r + 1) → ℝ) (t : ℝ) :
    Fin (r + 1) → ℝ :=
  let Δ₂ := x ⟨2, by omega⟩ - x ⟨1, by omega⟩
  let Δ₃ := x ⟨3, by omega⟩ - x ⟨2, by omega⟩
  fun k ↦
    if k = ⟨r - 2, by omega⟩ then x ⟨r - 2, by omega⟩ + t * Δ₂
    else if k = ⟨r - 1, by omega⟩ then x ⟨r - 1, by omega⟩ - t * Δ₃
    else x k

private lemma highBoundaryCurve_eq_of_ne {r : ℕ} (hr : 6 ≤ r) (x : Fin (r + 1) → ℝ) (t : ℝ)
    {k : Fin (r + 1)} (h1 : k.1 ≠ r - 2) (h2 : k.1 ≠ r - 1) :
    highBoundaryCurve hr x t k = x k := by
  have ha : k ≠ ⟨r - 2, by omega⟩ := fun h ↦ h1 (congrArg Fin.val h)
  have hb : k ≠ ⟨r - 1, by omega⟩ := fun h ↦ h2 (congrArg Fin.val h)
  dsimp [highBoundaryCurve]
  rw [ite_eq_right_iff.mpr (fun h ↦ (ha h).elim), ite_eq_right_iff.mpr (fun h ↦ (hb h).elim)]

private lemma highBoundaryCurve_r2 {r : ℕ} (hr : 6 ≤ r) (x : Fin (r + 1) → ℝ) (t : ℝ) :
    highBoundaryCurve hr x t ⟨r - 2, by omega⟩ =
      x ⟨r - 2, by omega⟩ + t * (x ⟨2, by omega⟩ - x ⟨1, by omega⟩) := by
  dsimp [highBoundaryCurve]; exact ite_eq_left_iff.mpr fun h ↦ (h rfl).elim

private lemma highBoundaryCurve_r1 {r : ℕ} (hr : 6 ≤ r) (x : Fin (r + 1) → ℝ) (t : ℝ) :
    highBoundaryCurve hr x t ⟨r - 1, by omega⟩ =
      x ⟨r - 1, by omega⟩ - t * (x ⟨3, by omega⟩ - x ⟨2, by omega⟩) := by
  have ha : (⟨r - 1, by omega⟩ : Fin (r + 1)) ≠ ⟨r - 2, by omega⟩ := by simp [Fin.ext_iff]; omega
  dsimp [highBoundaryCurve]
  rw [ite_eq_right_iff.mpr (fun h ↦ (ha h).elim), ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)]

private lemma highBoundaryCurve_genSum_sub {r : ℕ} (hr : 6 ≤ r) (f : ℝ → ℝ)
    (x : Fin (r + 1) → ℝ) (t : ℝ) :
    (∑ i : Fin r,
        (highBoundaryCurve hr x t i.succ - highBoundaryCurve hr x t i.castSucc) *
          f (highBoundaryCurve hr x t ⟨r - i.1, by omega⟩)) -
      (∑ i : Fin r, (x i.succ - x i.castSucc) * f (x ⟨r - i.1, by omega⟩)) =
    let Δ₂ := x ⟨2, by omega⟩ - x ⟨1, by omega⟩
    let Δ₃ := x ⟨3, by omega⟩ - x ⟨2, by omega⟩
    Δ₂ * (f (x ⟨r - 1, by omega⟩ - t * Δ₃) - f (x ⟨r - 1, by omega⟩)) +
      Δ₃ * (f (x ⟨r - 2, by omega⟩ + t * Δ₂) - f (x ⟨r - 2, by omega⟩)) +
      t * (Δ₂ * f (x ⟨3, by omega⟩) - (Δ₂ + Δ₃) * f (x ⟨2, by omega⟩) +
        Δ₃ * f (x ⟨1, by omega⟩)) := by
  let y := highBoundaryCurve hr x t
  let term : (Fin (r + 1) → ℝ) → Fin r → ℝ := fun z i ↦
    (z i.succ - z i.castSucc) * f (z ⟨r - i.1, by omega⟩)
  have hy_eq : ∀ k : Fin (r + 1), k.1 ≠ r - 2 → k.1 ≠ r - 1 → y k = x k := fun k h1 h2 ↦
    highBoundaryCurve_eq_of_ne hr x t h1 h2
  change (∑ i : Fin r, term y i) - (∑ i : Fin r, term x i) = _
  rw [← Finset.sum_sub_distrib]
  let i₁ : Fin r := ⟨1, by omega⟩; let i₂ : Fin r := ⟨2, by omega⟩
  let i₃ : Fin r := ⟨r - 3, by omega⟩; let i₄ : Fin r := ⟨r - 2, by omega⟩
  let i₅ : Fin r := ⟨r - 1, by omega⟩
  let S : Finset (Fin r) := {i₁, i₂, i₃, i₄, i₅}
  have hzero : ∀ i ∈ Finset.univ, i ∉ S → term y i - term x i = 0 := by
    intro i _ hiS
    have hn1 : i.1 ≠ 1 := fun h ↦ hiS (by simp [S, i₁, Fin.ext_iff, h])
    have hn2 : i.1 ≠ 2 := fun h ↦ hiS (by simp [S, i₂, Fin.ext_iff, h])
    have hn3 : i.1 ≠ r - 3 := fun h ↦ hiS (by simp [S, i₃, Fin.ext_iff, h])
    have hn4 : i.1 ≠ r - 2 := fun h ↦ hiS (by simp [S, i₄, Fin.ext_iff, h])
    have hn5 : i.1 ≠ r - 1 := fun h ↦ hiS (by simp [S, i₅, Fin.ext_iff, h])
    have hi_lt : i.1 < r := i.2
    dsimp only [term]
    rw [hy_eq i.succ (by dsimp; omega) (by dsimp; omega),
      hy_eq i.castSucc (by dsimp; omega) (by dsimp; omega),
      hy_eq ⟨r - i.1, by omega⟩ (by dsimp; omega) (by dsimp; omega), sub_self]
  rw [← Finset.sum_subset (Finset.subset_univ S) hzero]
  have hm1 : i₁ ∉ ({i₂, i₃, i₄, i₅} : Finset (Fin r)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, i₁, i₂, i₃, i₄, i₅, Fin.ext_iff]; omega
  have hm2 : i₂ ∉ ({i₃, i₄, i₅} : Finset (Fin r)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, i₂, i₃, i₄, i₅, Fin.ext_iff]; omega
  have hm3 : i₃ ∉ ({i₄, i₅} : Finset (Fin r)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, i₃, i₄, i₅, Fin.ext_iff]; omega
  have hm4 : i₄ ≠ i₅ := by simp only [ne_eq, i₄, i₅, Fin.ext_iff]; omega
  rw [show S = Insert.insert i₁ {i₂, i₃, i₄, i₅} from rfl, Finset.sum_insert hm1,
    show ({i₂, i₃, i₄, i₅} : Finset (Fin r)) = Insert.insert i₂ {i₃, i₄, i₅} from rfl,
    Finset.sum_insert hm2,
    show ({i₃, i₄, i₅} : Finset (Fin r)) = Insert.insert i₃ {i₄, i₅} from rfl,
    Finset.sum_insert hm3, Finset.sum_pair hm4]
  have hyr2 : y ⟨r - 2, by omega⟩ =
      x ⟨r - 2, by omega⟩ + t * (x ⟨2, by omega⟩ - x ⟨1, by omega⟩) :=
    highBoundaryCurve_r2 hr x t
  have hyr1 : y ⟨r - 1, by omega⟩ =
      x ⟨r - 1, by omega⟩ - t * (x ⟨3, by omega⟩ - x ⟨2, by omega⟩) :=
    highBoundaryCurve_r1 hr x t
  have hd1 : term y i₁ - term x i₁ =
      (x ⟨2, by omega⟩ - x ⟨1, by omega⟩) *
        (f (x ⟨r - 1, by omega⟩ - t * (x ⟨3, by omega⟩ - x ⟨2, by omega⟩)) -
          f (x ⟨r - 1, by omega⟩)) := by
    dsimp only [term]
    have hs : i₁.succ = ⟨2, by omega⟩ := rfl
    have hc : i₁.castSucc = ⟨1, by omega⟩ := rfl
    have hl : (⟨r - i₁.1, by omega⟩ : Fin (r + 1)) = ⟨r - 1, by omega⟩ := rfl
    rw [hs, hc, hl, hy_eq ⟨2, by omega⟩ (by dsimp; omega) (by dsimp; omega),
      hy_eq ⟨1, by omega⟩ (by dsimp; omega) (by dsimp; omega), hyr1]; ring
  have hd2 : term y i₂ - term x i₂ =
      (x ⟨3, by omega⟩ - x ⟨2, by omega⟩) *
        (f (x ⟨r - 2, by omega⟩ + t * (x ⟨2, by omega⟩ - x ⟨1, by omega⟩)) -
          f (x ⟨r - 2, by omega⟩)) := by
    dsimp only [term]
    have hs : i₂.succ = ⟨3, by omega⟩ := rfl
    have hc : i₂.castSucc = ⟨2, by omega⟩ := rfl
    have hl : (⟨r - i₂.1, by omega⟩ : Fin (r + 1)) = ⟨r - 2, by omega⟩ := rfl
    rw [hs, hc, hl, hy_eq ⟨3, by omega⟩ (by dsimp; omega) (by dsimp; omega),
      hy_eq ⟨2, by omega⟩ (by dsimp; omega) (by dsimp; omega), hyr2]; ring
  have hd3 : term y i₃ - term x i₃ =
      t * (x ⟨2, by omega⟩ - x ⟨1, by omega⟩) * f (x ⟨3, by omega⟩) := by
    dsimp only [term]
    have hs : i₃.succ = ⟨r - 2, by omega⟩ := by ext; dsimp [i₃]; omega
    have hc : i₃.castSucc = ⟨r - 3, by omega⟩ := rfl
    have hl : (⟨r - i₃.1, by omega⟩ : Fin (r + 1)) = ⟨3, by omega⟩ := by ext; dsimp [i₃]; omega
    rw [hs, hc, hl, hyr2, hy_eq ⟨r - 3, by omega⟩ (by dsimp; omega) (by dsimp; omega),
      hy_eq ⟨3, by omega⟩ (by dsimp; omega) (by dsimp; omega)]; ring
  have hd4 : term y i₄ - term x i₄ =
      -t * ((x ⟨2, by omega⟩ - x ⟨1, by omega⟩) + (x ⟨3, by omega⟩ - x ⟨2, by omega⟩)) *
        f (x ⟨2, by omega⟩) := by
    dsimp only [term]
    have hs : i₄.succ = ⟨r - 1, by omega⟩ := by ext; dsimp [i₄]; omega
    have hc : i₄.castSucc = ⟨r - 2, by omega⟩ := rfl
    have hl : (⟨r - i₄.1, by omega⟩ : Fin (r + 1)) = ⟨2, by omega⟩ := by ext; dsimp [i₄]; omega
    rw [hs, hc, hl, hyr1, hyr2, hy_eq ⟨2, by omega⟩ (by dsimp; omega) (by dsimp; omega)]; ring
  have hd5 : term y i₅ - term x i₅ =
      t * (x ⟨3, by omega⟩ - x ⟨2, by omega⟩) * f (x ⟨1, by omega⟩) := by
    dsimp only [term]
    have hs : i₅.succ = ⟨r, by omega⟩ := by ext; dsimp [i₅]; omega
    have hc : i₅.castSucc = ⟨r - 1, by omega⟩ := rfl
    have hl : (⟨r - i₅.1, by omega⟩ : Fin (r + 1)) = ⟨1, by omega⟩ := by ext; dsimp [i₅]; omega
    rw [hs, hc, hl, hy_eq ⟨r, by omega⟩ (by dsimp; omega) (by dsimp; omega), hyr1,
      hy_eq ⟨1, by omega⟩ (by dsimp; omega) (by dsimp; omega)]; ring
  rw [hd1, hd2, hd3, hd4, hd5]; ring

private lemma not_boundary_min_ge_six {r : ℕ} (hr : 6 ≤ r) {x : Fin (r + 1) → ℝ}
    (hx : IsStrictStaircase r x) (hxr : x (Fin.last r) = 1)
    (hmin : IsLocalMinOn (staircaseF r)
      {y | IsStrictStaircase r y ∧ y (Fin.last r) = 1 ∧ staircaseBeta r y = staircaseBeta r x} x) :
    False := by
  obtain ⟨hx0, hstrict, _⟩ := isStrictStaircase_iff.mp hx
  have hx1_pos : 0 < x ⟨1, by omega⟩ := hx0 ▸ hstrict (by simp [Fin.lt_def])
  have hx12 : x ⟨1, by omega⟩ < x ⟨2, by omega⟩ := hstrict (by simp [Fin.lt_def])
  have hx23 : x ⟨2, by omega⟩ < x ⟨3, by omega⟩ := hstrict (by simp [Fin.lt_def])
  have hx3_r2 : x ⟨3, by omega⟩ < x ⟨r - 2, by omega⟩ := hstrict (by simp [Fin.lt_def]; omega)
  have hxr2_r1 : x ⟨r - 2, by omega⟩ < x ⟨r - 1, by omega⟩ :=
    hstrict (by simp [Fin.lt_def]; omega)
  obtain ⟨Λ, hΛ⟩ := first_variation_boundary hx hxr hmin
  have hb0 := hΛ ⟨0, by omega⟩; have hbr := hΛ ⟨r - 3, by omega⟩
  have hbal :
      secantA (x ⟨r - 1, by omega⟩) 1 + psiDeriv (x ⟨1, by omega⟩) =
        secantA (x ⟨2, by omega⟩) (x ⟨3, by omega⟩) + psiDeriv (x ⟨r - 2, by omega⟩) := by
    have h0a : (⟨r - 1 - 0, by omega⟩ : Fin (r + 1)) = ⟨r - 1, by omega⟩ := by ext; simp
    have h0b : (⟨r - 0, by omega⟩ : Fin (r + 1)) = Fin.last r := by ext; simp
    have h0c : (⟨0 + 1, by omega⟩ : Fin (r + 1)) = ⟨1, by omega⟩ := rfl
    have hra : (⟨r - 1 - (r - 3), by omega⟩ : Fin (r + 1)) = ⟨2, by omega⟩ := by ext; dsimp; omega
    have hrb : (⟨r - (r - 3), by omega⟩ : Fin (r + 1)) = ⟨3, by omega⟩ := by ext; dsimp; omega
    have hrc : (⟨(r - 3) + 1, by omega⟩ : Fin (r + 1)) = ⟨r - 2, by omega⟩ := by ext; dsimp; omega
    rw [h0a, h0b, h0c, hxr] at hb0; rw [hra, hrb, hrc] at hbr; exact hb0.trans hbr.symm
  have hxr2_gt_third : 1 / 3 < x ⟨r - 2, by omega⟩ := by
    by_contra! hle
    have hpsi_lt := psiDeriv_lt_psiDeriv ((hx12.trans hx23).trans hx3_r2) hle
    have hA_pos := secantA_pos (hx1_pos.trans hx12) ((hx1_pos.trans hx12).trans hx23) (by linarith)
    have hA1_neg := secantA_one_neg
      ((((hx1_pos.trans hx12).trans hx23).trans hx3_r2).trans hxr2_r1)
    linarith
  have hxr1_gt_third : 1 / 3 < x ⟨r - 1, by omega⟩ := hxr2_gt_third.trans hxr2_r1
  set Δ₂ : ℝ := x ⟨2, by omega⟩ - x ⟨1, by omega⟩
  set Δ₃ : ℝ := x ⟨3, by omega⟩ - x ⟨2, by omega⟩
  have hΔ₂_pos : 0 < Δ₂ := sub_pos.mpr hx12
  have hΔ₃_pos : 0 < Δ₃ := sub_pos.mpr hx23
  let γ := highBoundaryCurve hr x
  set L : ℝ :=
    Δ₂ * psi (x ⟨3, by omega⟩) - (Δ₂ + Δ₃) * psi (x ⟨2, by omega⟩) + Δ₃ * psi (x ⟨1, by omega⟩)
  let G : ℝ → ℝ := fun t ↦
    Δ₂ * psi (x ⟨r - 1, by omega⟩ - t * Δ₃) + Δ₃ * psi (x ⟨r - 2, by omega⟩ + t * Δ₂) + t * L
  let G' : ℝ → ℝ := fun t ↦
    -Δ₂ * Δ₃ * psiDeriv (x ⟨r - 1, by omega⟩ - t * Δ₃) +
      Δ₃ * Δ₂ * psiDeriv (x ⟨r - 2, by omega⟩ + t * Δ₂) + L
  have hγ0 : γ 0 = x := by ext k; dsimp [γ, highBoundaryCurve]; split_ifs <;> simp_all
  have hγ_cont : ContinuousAt γ 0 := by
    rw [continuousAt_pi]; intro k; dsimp [γ, highBoundaryCurve]; split_ifs
    · exact continuousAt_const.add (continuousAt_id.mul continuousAt_const)
    · exact continuousAt_const.sub (continuousAt_id.mul continuousAt_const)
    · exact continuousAt_const
  have hγ_zero : ∀ t ∈ Set.Ioo (0 - 1) (0 + 1), γ t 0 = 0 := fun t _ ↦ by
    have h := highBoundaryCurve_eq_of_ne hr x t (by rw [Fin.val_zero]; omega)
      (by rw [Fin.val_zero]; omega)
    dsimp [γ]; rw [h, hx0]
  have hγ_last : ∀ t ∈ Set.Ioo (0 - 1) (0 + 1), γ t (Fin.last r) = 1 := fun t _ ↦ by
    have h := highBoundaryCurve_eq_of_ne hr x t (by rw [Fin.val_last]; omega)
      (by rw [Fin.val_last]; omega)
    dsimp [γ]; rw [h, hxr]
  have hγ_beta : ∀ t ∈ Set.Ioo (0 - 1) (0 + 1), staircaseBeta r (γ t) = staircaseBeta r x := by
    intro t _; have hdiff := highBoundaryCurve_genSum_sub hr id x t; simp only [id_eq] at hdiff
    exact sub_eq_zero.mp (by rw [staircaseBeta_def, staircaseBeta_def]; exact hdiff.trans (by ring))
  have hFG : ∀ t ∈ Set.Ioo (0 - 1) (0 + 1),
      staircaseF r (γ t) = G t + (staircaseF r x - G 0) := by
    intro t _; have hdiff := highBoundaryCurve_genSum_sub hr psi x t
    have hsub : staircaseF r (γ t) - staircaseF r x = G t - G 0 := by
      rw [staircaseF_def, staircaseF_def, hdiff]; dsimp [G, L, Δ₂, Δ₃]
      simp only [zero_mul, sub_zero, add_zero]; ring
    linarith
  have hminG : IsLocalMin G 0 :=
    isLocalMin_of_boundary_curve hx hmin zero_lt_one hγ0 hγ_cont hγ_zero hγ_last hγ_beta hFG
  have hdG : ∀ t ∈ Set.Ioo (0 - 1) (0 + 1), HasDerivAt G (G' t) t := by
    intro t _
    have hin1 : HasDerivAt (fun s ↦ x ⟨r - 1, by omega⟩ - s * Δ₃) (-Δ₃) t :=
      ((hasDerivAt_const t _).sub ((hasDerivAt_id t).mul_const Δ₃)).congr_deriv (by ring)
    have hin2 : HasDerivAt (fun s ↦ x ⟨r - 2, by omega⟩ + s * Δ₂) Δ₂ t :=
      ((hasDerivAt_const t _).add ((hasDerivAt_id t).mul_const Δ₂)).congr_deriv (by ring)
    exact ((((hasDerivAt_psi _).comp t hin1).const_mul Δ₂).add
      (((hasDerivAt_psi _).comp t hin2).const_mul Δ₃)).add
      ((hasDerivAt_id t).mul_const L) |>.congr_deriv (by dsimp [G']; ring)
  have hdG' : HasDerivAt G'
      (Δ₃ * (2 - 6 * x ⟨r - 2, by omega⟩) * Δ₂ ^ 2 +
        Δ₂ * (2 - 6 * x ⟨r - 1, by omega⟩) * Δ₃ ^ 2) 0 := by
    have hin1 : HasDerivAt (fun s : ℝ ↦ x ⟨r - 1, by omega⟩ - s * Δ₃) (-Δ₃) 0 :=
      ((hasDerivAt_const (0 : ℝ) _).sub ((hasDerivAt_id (0 : ℝ)).mul_const Δ₃)).congr_deriv
        (by ring)
    have hin2 : HasDerivAt (fun s : ℝ ↦ x ⟨r - 2, by omega⟩ + s * Δ₂) Δ₂ 0 :=
      ((hasDerivAt_const (0 : ℝ) _).add ((hasDerivAt_id (0 : ℝ)).mul_const Δ₂)).congr_deriv
        (by ring)
    have hp1 := ((hasDerivAt_psiDeriv _).comp 0 hin1).const_mul (-Δ₂ * Δ₃)
    have hp2 := ((hasDerivAt_psiDeriv _).comp 0 hin2).const_mul (Δ₃ * Δ₂)
    exact ((hp1.add hp2).add (hasDerivAt_const (0 : ℝ) L)).congr_deriv (by ring)
  have hG''_nn := second_deriv_nonneg_of_localMin_hasDerivAt zero_lt_one hminG hdG hdG'
  have ht1_neg : Δ₃ * (2 - 6 * x ⟨r - 2, by omega⟩) * Δ₂ ^ 2 < 0 := by
    have hneg : 2 - 6 * x ⟨r - 2, by omega⟩ < 0 := by linarith
    have hpos : 0 < Δ₃ * Δ₂ ^ 2 := by positivity
    nlinarith
  have ht2_neg : Δ₂ * (2 - 6 * x ⟨r - 1, by omega⟩) * Δ₃ ^ 2 < 0 := by
    have hneg : 2 - 6 * x ⟨r - 1, by omega⟩ < 0 := by linarith
    have hpos : 0 < Δ₂ * Δ₃ ^ 2 := by positivity
    nlinarith
  linarith

/-- Every relative-interior strict closed staircase local minimizer on the boundary face $x_r = 1$
satisfies $M(\beta_r(\mathbf{x})) \le F_r(\mathbf{x})$. -/
theorem no_interior_min_xr_eq_one {r : ℕ} {x : Fin (r + 1) → ℝ}
    (hx : IsStrictStaircase r x) (hxr : x (Fin.last r) = 1)
    (hmin : IsLocalMinOn (staircaseF r)
      {y | IsStrictStaircase r y ∧ y (Fin.last r) = 1 ∧ staircaseBeta r y = staircaseBeta r x} x) :
    mBeta (staircaseBeta r x) ≤ staircaseF r x := by
  rcases le_or_gt r 3 with hr3 | hr4
  · exact mBeta_le_staircaseF_of_le_three_eq_one hr3 hx hxr
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hr4) with rfl | hr5
    · exact (not_boundary_min_four hx hxr hmin).elim
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hr5) with rfl | hr6
      · exact (not_boundary_min_five hx hxr hmin).elim
      · exact (not_boundary_min_ge_six (Nat.succ_le_of_lt hr6) hx hxr hmin).elim

/-! ### 4. Finite-Dimensional Weak Closed Staircase Lower Bound -/

/-- Finite-dimensional weak closed staircase lower bound
(`\eqref{eq:finite-dimensional-estimate}`): for every $r \ge 0$ and every weak closed staircase
pattern $\mathbf{x}$, $M(\beta_r(\mathbf{x})) \le F_r(\mathbf{x})$. -/
theorem mBeta_le_staircaseF {r : ℕ} {x : Fin (r + 1) → ℝ} (hx : IsWeakStaircase r x) :
    mBeta (staircaseBeta r x) ≤ staircaseF r x := by
  revert x
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro x hx
    let W : Set (Fin (r + 1) → ℝ) := {y | IsWeakStaircase r y}
    let D : (Fin (r + 1) → ℝ) → ℝ := fun y ↦ staircaseF r y - mBeta (staircaseBeta r y)
    have hmaps : Set.MapsTo (staircaseBeta r) W (Set.Icc 0 1) :=
      fun _ hy ↦ staircaseBeta_mem_Icc hy
    have hD_cont : ContinuousOn D W :=
      (continuous_staircaseF r).continuousOn.sub
        (continuousOn_mBeta.comp (continuous_staircaseBeta r).continuousOn hmaps)
    obtain ⟨z, hzW, hz_min⟩ := (isCompact_weakStaircaseSet r).exists_isMinOn ⟨x, hx⟩ hD_cont
    have hz_le : D z ≤ D x := hz_min hx
    suffices hDz : mBeta (staircaseBeta r z) ≤ staircaseF r z by
      dsimp [D] at hz_le; linarith
    by_cases hstrict : IsStrictStaircase r z
    · have hzr_le : z (Fin.last r) ≤ 1 := (isStrictStaircase_iff.mp hstrict).2.2
      rcases eq_or_lt_of_le hzr_le with hzr_eq | hzr_lt
      · refine no_interior_min_xr_eq_one hstrict hzr_eq ?_
        refine IsMinOn.isLocalMinOn fun y hy ↦ ?_
        have hle : D z ≤ D y := hz_min hy.1.isWeakStaircase
        dsimp [D] at hle; rw [hy.2.2] at hle
        exact (sub_le_sub_iff_right _).mp hle
      · refine no_interior_min_xr_lt_one hstrict hzr_lt ?_
        refine IsMinOn.isLocalMinOn fun y hy ↦ ?_
        have hle : D z ≤ D y := hz_min hy.1.isWeakStaircase
        dsimp [D] at hle; rw [hy.2.2] at hle
        exact (sub_le_sub_iff_right _).mp hle
    · obtain ⟨r', y, hr', hy, hβ, hF⟩ := exists_shorter_weakStaircase_of_zero_gap hzW hstrict
      have hih := ih r' hr' hy
      rwa [hβ, hF] at hih

end Papers.arxiv_2606_23351

end
