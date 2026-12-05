module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alper Ferudun, "Equilibria of
   Inverse-Square Repulsion on the Line Are Arithmetic Progressions", arXiv:2610.06944 (v1),
   https://arxiv.org/abs/2610.06944. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_06944.Equilibrium
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Topology.Algebra.InfiniteSum.Group
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Order.IntermediateValue

/-!
# Gap Ratio Bounds, Conductances, and Harmonicity

This module formalizes the structural gap estimates and long-range harmonic network for
Riesz $s$-equilibria on $\mathbb{R}$, proved under standard Lean axioms.

Subtracting consecutive force-balance equations expresses the gap sequence $g_n = a_{n+1} - a_n$
as a positive harmonic function for explicit positive symmetric divided-difference conductances
$c(n, j)$ on $\mathbb{Z}$. Moreover, consecutive gap ratios $g_n / g_{n-1}$ lie in
$[r_s^{-1}, r_s]$ where $r_s > 1$ is the unique positive root of $2 r^{-s} + (1 + r)^{-s} = 1$,
which yields the uniform conductance comparison bound $c(n, j) \le K_s |a_j - a_n|^{-s-1}$ and
summability $\sum_{j \in \mathbb{Z}} c(n, j) < \infty$.

## Main declarations

* `Papers.«arxiv-2610.06944».gapRatioAux`, `Papers.«arxiv-2610.06944».gapRatioBound`: auxiliary
  function $h_s(r) = 2 r^{-s} + (1 + r)^{-s}$ and its unique positive root $r_s$, bounding
  consecutive gap ratios (`gapSeq_ratio_bounds`).
* `Papers.«arxiv-2610.06944».gapConductance`, `Papers.«arxiv-2610.06944».gapConductanceConst`:
  divided-difference conductances $c(n, j)$, upper-bound constant $K_s = s (1 + r_s)^{s+1}$,
  summability of $c(n, \cdot)$, and harmonicity of `gapSeq`.
* `Papers.«arxiv-2610.06944».gapSeq_eq_of_isMax`,
  `Papers.«arxiv-2610.06944».gapSeq_eq_of_isMax_generalForce`: maximum and minimum principles
  for consecutive gaps under $d^{-s}$ and under general strictly decreasing force laws on
  $(0, \infty)$.

## Source correspondence

* `lem:ratio`: `gapRatioAux`, `existsUnique_gapRatioBound`, `gapRatioBound`,
  `one_lt_gapRatioBound`, `gapSeq_ratio_bounds`, `gapRatioBound_two_bounds`.
* `lem:harmonic` (`eq:harmonic`): `gapConductance`, `gapConductance_symm`,
  `gapConductance_pos_of_ne`, `gapConductance_two_of_ne`, `summable_gapConductance_mul_sub`,
  `tsum_gapConductance_mul_sub_eq_zero`.
* `lem:comparison` (`eq:cbound`): `gapConductanceConst`, `min_dist_next_ge_of_ratio_bound`,
  `min_dist_next_ge`, `gapConductance_le_of_ratio_bound`, `gapConductance_le`,
  `gapConductance_two_le`, `gapConductance_two_const_bounds`, `summable_gapConductance`,
  `tsum_gapConductance_mul_gapSeq`.
* `rem:max` and `rem:generalF`: `gapSeq_eq_of_isMax`, `gapSeq_eq_of_isMin`,
  `gapSeq_eq_of_isMax_generalForce`, `gapSeq_eq_of_isMin_generalForce`.
-/

@[expose] public section

namespace Papers.arxiv_2610_06944

/-! ### Ratios of consecutive gaps (`lem:ratio`) -/

/-- Auxiliary strictly decreasing function $h_s(r) = 2 r^{-s} + (1 + r)^{-s}$ governing the
consecutive-gap ratio bound. -/
noncomputable def gapRatioAux (s r : ℝ) : ℝ :=
  2 * r ^ (-s) + (1 + r) ^ (-s)

/-- Unfolding characterization of `gapRatioAux`. -/
theorem gapRatioAux_def (s r : ℝ) :
    gapRatioAux s r = 2 * r ^ (-s) + (1 + r) ^ (-s) :=
  rfl

@[simp, grind =]
theorem gapRatioAux_apply (s r : ℝ) :
    gapRatioAux s r = 2 * r ^ (-s) + (1 + r) ^ (-s) :=
  rfl

/-- On $(0, \infty)$, the function $r \mapsto 2 r^{-s} + (1 + r)^{-s}$ is strictly decreasing
whenever $s > 0$. -/
theorem strictAntiOn_gapRatioAux {s : ℝ} (hs : 0 < s) :
    StrictAntiOn (gapRatioAux s) (Set.Ioi 0) := by
  intro r₁ hr₁ r₂ hr₂ hlt
  rw [Set.mem_Ioi] at hr₁ hr₂
  simp only [gapRatioAux_apply]
  have h1 : r₂ ^ (-s) < r₁ ^ (-s) := by
    rw [Real.rpow_neg hr₂.le, Real.rpow_neg hr₁.le]
    exact inv_strictAnti₀ (Real.rpow_pos_of_pos hr₁ s) (Real.rpow_lt_rpow hr₁.le hlt hs)
  have h2 : (1 + r₂) ^ (-s) < (1 + r₁) ^ (-s) := by
    have h1r₁ : 0 < 1 + r₁ := by linarith
    have h1r₂ : 0 < 1 + r₂ := by linarith
    rw [Real.rpow_neg h1r₂.le, Real.rpow_neg h1r₁.le]
    exact inv_strictAnti₀ (Real.rpow_pos_of_pos h1r₁ s)
      (Real.rpow_lt_rpow h1r₁.le (by linarith) hs)
  linarith

private lemma continuousOn_gapRatioAux {s : ℝ} :
    ContinuousOn (gapRatioAux s) (Set.Ioi 0) := fun r hr ↦ by
  rw [Set.mem_Ioi] at hr
  have h1 : ContinuousAt (fun t : ℝ ↦ (2 : ℝ) * t ^ (-s)) r :=
    continuousAt_const.mul (Real.continuousAt_rpow_const r (-s) (Or.inl hr.ne'))
  have h2 : ContinuousAt (fun t : ℝ ↦ (1 + t) ^ (-s)) r :=
    (Real.continuousAt_rpow_const (1 + r) (-s) (Or.inl (by linarith))).comp
      (continuousAt_const.add continuousAt_id)
  exact (h1.add h2).continuousWithinAt

/-- For every $s > 0$, there is a unique $r > 0$ solving $2 r^{-s} + (1 + r)^{-s} = 1$. -/
theorem existsUnique_gapRatioBound_of_pos {s : ℝ} (hs : 0 < s) :
    ∃! r : ℝ, 0 < r ∧ gapRatioAux s r = 1 := by
  have hanti := strictAntiOn_gapRatioAux hs
  have h1 : 1 < gapRatioAux s 1 := by
    rw [gapRatioAux_apply, Real.one_rpow]
    linarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 1 + 1) (-s)]
  let b : ℝ := max 2 ((4 : ℝ) ^ (1 / s))
  have hb_pos : 0 < b := lt_of_lt_of_le (by norm_num) (le_max_left 2 _)
  have hb_gt1 : 1 < b := lt_of_lt_of_le (by norm_num) (le_max_left 2 _)
  have hb_pow : (4 : ℝ) ≤ b ^ s := by
    calc
      (4 : ℝ) = ((4 : ℝ) ^ (1 / s)) ^ s := by
        rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel hs.ne', Real.rpow_one]
      _ ≤ b ^ s := Real.rpow_le_rpow (by positivity) (le_max_right 2 _) hs.le
  have hb_val : gapRatioAux s b < 1 := by
    rw [gapRatioAux_apply]
    have h1b_pos : 0 < 1 + b := by linarith
    have hbs_inv : b ^ (-s) ≤ 1 / 4 := by
      rw [Real.rpow_neg hb_pos.le, one_div]; exact inv_anti₀ (by norm_num) hb_pow
    have h1bs_lt : (1 + b) ^ (-s) < b ^ (-s) := by
      rw [Real.rpow_neg h1b_pos.le, Real.rpow_neg hb_pos.le]
      exact inv_strictAnti₀ (Real.rpow_pos_of_pos hb_pos s)
        (Real.rpow_lt_rpow hb_pos.le (by linarith) hs)
    linarith
  obtain ⟨r, hrIcc, hr_eq⟩ := intermediate_value_Icc' hb_gt1.le
    (continuousOn_gapRatioAux.mono fun _ hx ↦ lt_of_lt_of_le zero_lt_one hx.1) ⟨hb_val.le, h1.le⟩
  have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one hrIcc.1
  refine ⟨r, ⟨hr_pos, hr_eq⟩, fun r' ⟨hr'_pos, hr'_eq⟩ ↦ ?_⟩
  rcases lt_trichotomy r' r with hlt | rfl | hgt
  · linarith [hanti hr'_pos hr_pos hlt]
  · rfl
  · linarith [hanti hr_pos hr'_pos hgt]

/-- For every $s > 1$, there is a unique $r > 0$ solving $2 r^{-s} + (1 + r)^{-s} = 1$. -/
theorem existsUnique_gapRatioBound {s : ℝ} (hs : 1 < s) :
    ∃! r : ℝ, 0 < r ∧ gapRatioAux s r = 1 :=
  existsUnique_gapRatioBound_of_pos (zero_lt_one.trans hs)

/-- The unique positive solution $r_s$ of $2 r^{-s} + (1 + r)^{-s} = 1$ for $s > 0$ (and $0$ when
$s \le 0$). -/
noncomputable def gapRatioBound (s : ℝ) : ℝ :=
  if hs : 0 < s then (existsUnique_gapRatioBound_of_pos hs).choose else 0

/-- Unfolding characterization of `gapRatioBound`. -/
theorem gapRatioBound_def (s : ℝ) :
    gapRatioBound s =
      if hs : 0 < s then (existsUnique_gapRatioBound_of_pos hs).choose else 0 :=
  rfl

/-- For $s > 0$, the consecutive-gap ratio bound $r_s$ is strictly positive. -/
theorem gapRatioBound_pos {s : ℝ} (hs : 0 < s) : 0 < gapRatioBound s := by
  rw [gapRatioBound_def, dite_eq_left hs]
  exact (existsUnique_gapRatioBound_of_pos hs).choose_spec.1.1

/-- Defining equation $2 r_s^{-s} + (1 + r_s)^{-s} = 1$ for $s > 0$. -/
theorem gapRatioBound_spec {s : ℝ} (hs : 0 < s) : gapRatioAux s (gapRatioBound s) = 1 := by
  rw [gapRatioBound_def, dite_eq_left hs]
  exact (existsUnique_gapRatioBound_of_pos hs).choose_spec.1.2

/-- Uniqueness of the positive root $r_s$ of $2 r^{-s} + (1 + r)^{-s} = 1$ for $s > 0$. -/
theorem gapRatioBound_unique {s r : ℝ} (hs : 0 < s) (hr : 0 < r) (heq : gapRatioAux s r = 1) :
    r = gapRatioBound s := by
  rw [gapRatioBound_def, dite_eq_left hs]
  exact (existsUnique_gapRatioBound_of_pos hs).choose_spec.2 r ⟨hr, heq⟩

/-- Monotonicity comparison with $r_s$: for $s > 0$ and $r > 0$, we have $r \le r_s$ if and only
if $1 \le 2 r^{-s} + (1 + r)^{-s}$. -/
theorem le_gapRatioBound_iff {s r : ℝ} (hs : 0 < s) (hr : 0 < r) :
    r ≤ gapRatioBound s ↔ 1 ≤ gapRatioAux s r := by
  have hrs_pos := gapRatioBound_pos hs
  have hrs_eq := gapRatioBound_spec hs
  have hanti := strictAntiOn_gapRatioAux hs
  refine ⟨fun hle ↦ ?_, fun hge ↦ ?_⟩
  · rcases hle.eq_or_lt with rfl | hlt
    · exact hrs_eq.symm.le
    · exact (hrs_eq ▸ hanti hr hrs_pos hlt).le
  · by_contra! hgt
    linarith [hanti hrs_pos hr hgt]

/-- Lower monotonicity comparison with $r_s$: for $s > 0$ and $r > 0$, we have $r_s \le r$ if and
only if $2 r^{-s} + (1 + r)^{-s} \le 1$. -/
theorem gapRatioBound_le_iff {s r : ℝ} (hs : 0 < s) (hr : 0 < r) :
    gapRatioBound s ≤ r ↔ gapRatioAux s r ≤ 1 := by
  have hrs_pos := gapRatioBound_pos hs
  have hrs_eq := gapRatioBound_spec hs
  have hanti := strictAntiOn_gapRatioAux hs
  refine ⟨fun hle ↦ ?_, fun hle ↦ ?_⟩
  · rcases hle.eq_or_lt with rfl | hlt
    · exact hrs_eq.le
    · exact (hrs_eq ▸ hanti hrs_pos hr hlt).le
  · by_contra! hgt
    linarith [hanti hr hrs_pos hgt]

/-- Strict upper comparison with $r_s$: for $s > 0$ and $r > 0$, $r < r_s$ iff
$1 < 2 r^{-s} + (1 + r)^{-s}$. -/
theorem lt_gapRatioBound_iff {s r : ℝ} (hs : 0 < s) (hr : 0 < r) :
    r < gapRatioBound s ↔ 1 < gapRatioAux s r := by
  rw [← not_le, gapRatioBound_le_iff hs hr, not_le]

/-- Strict lower comparison with $r_s$: for $s > 0$ and $r > 0$, $r_s < r$ iff
$2 r^{-s} + (1 + r)^{-s} < 1$. -/
theorem gapRatioBound_lt_iff {s r : ℝ} (hs : 0 < s) (hr : 0 < r) :
    gapRatioBound s < r ↔ gapRatioAux s r < 1 := by
  rw [← not_le, le_gapRatioBound_iff hs hr, not_le]

/-- For every $s > 0$, the consecutive-gap ratio bound satisfies $1 < r_s$. -/
theorem one_lt_gapRatioBound {s : ℝ} (hs : 0 < s) : 1 < gapRatioBound s := by
  rw [lt_gapRatioBound_iff hs zero_lt_one, gapRatioAux_apply, Real.one_rpow]
  linarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 1 + 1) (-s)]

/-- Sharp numerical enclosure $1.538615 < r_2 < 1.538616$ for the inverse-square exponent $s = 2$.
-/
theorem gapRatioBound_two_bounds :
    (1.538615 : ℝ) < gapRatioBound 2 ∧ gapRatioBound 2 < (1.538616 : ℝ) := by
  have hs : (0 : ℝ) < 2 := by norm_num
  have eval_two : ∀ r : ℝ, 0 < r → gapRatioAux 2 r = 2 / r ^ 2 + 1 / (1 + r) ^ 2 := fun r hr ↦ by
    have h1r : 0 < 1 + r := by linarith
    rw [gapRatioAux_apply, Real.rpow_neg hr.le, Real.rpow_neg h1r.le, Real.rpow_two, Real.rpow_two]
    ring
  exact ⟨by rw [lt_gapRatioBound_iff hs (by norm_num), eval_two _ (by norm_num)]; norm_num,
    by rw [gapRatioBound_lt_iff hs (by norm_num), eval_two _ (by norm_num)]; norm_num⟩

private lemma rightForce_le_gap_add_succ {s : ℝ} {X : Set ℝ} {a : ℤ → ℝ}
    (hs : 0 < s) (hX : IsSEquilibrium s X) (ha : IsIncreasingEnumeration X a) (n : ℤ) :
    rightForce s a n ≤ (gapSeq a n) ^ (-s) + rightForce s a (n + 1) := by
  have hsum_n := summable_rightForce hX ha n
  have hsum_n1 := summable_rightForce hX ha (n + 1)
  let i₀ : {i : ℤ // n < i} := ⟨n + 1, lt_add_one n⟩
  rw [rightForce_apply, ← hsum_n.sum_add_tsum_subtype_compl ({i₀} : Finset _),
    Finset.sum_singleton, show (a i₀.1 - a n) ^ (-s) = (gapSeq a n) ^ (-s) from rfl]
  gcongr
  let e : {j : {i : ℤ // n < i} // j ∉ ({i₀} : Finset _)} ≃ {k : ℤ // n + 1 < k} :=
    { toFun := fun j ↦ ⟨j.1.1, by
        have hne : j.1.1 ≠ n + 1 := fun h ↦ Finset.notMem_singleton.mp j.2 (Subtype.ext h)
        have hgt := j.1.2; omega⟩
      invFun := fun k ↦ ⟨⟨k.1, by omega⟩, Finset.notMem_singleton.mpr fun h ↦ by
        have hk : k.1 = n + 1 := congrArg Subtype.val h; have hgt := k.2; omega⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [rightForce_apply, ← e.tsum_eq]
  refine (hsum_n.subtype _).tsum_le_tsum (fun j ↦ ?_) (e.summable_iff.mpr hsum_n1)
  have h1 : 0 < a j.1.1 - a (n + 1) := sub_pos.mpr (ha.strictMono (e j).2)
  have h2 : a j.1.1 - a (n + 1) ≤ a j.1.1 - a n := by linarith [ha.strictMono (lt_add_one n)]
  have h3 : 0 < a j.1.1 - a n := lt_of_lt_of_le h1 h2
  change (a j.1.1 - a n) ^ (-s) ≤ (a j.1.1 - a (n + 1)) ^ (-s)
  rw [Real.rpow_neg h3.le, Real.rpow_neg h1.le]
  exact inv_anti₀ (Real.rpow_pos_of_pos h1 s) (Real.rpow_le_rpow h1.le h2 hs.le)

private lemma leftForce_succ_le {s : ℝ} {X : Set ℝ} {a : ℤ → ℝ}
    (hs : 0 < s) (hX : IsSEquilibrium s X) (ha : IsIncreasingEnumeration X a) (n : ℤ) :
    leftForce s a (n + 1) ≤
      (gapSeq a n) ^ (-s) + (gapSeq a (n - 1) + gapSeq a n) ^ (-s) +
        leftForce s a n - (gapSeq a (n - 1)) ^ (-s) := by
  have hsum_n1 := summable_leftForce hX ha (n + 1)
  have hsum_n := summable_leftForce hX ha n
  let j₁ : {i : ℤ // i < n + 1} := ⟨n, lt_add_one n⟩
  let j₂ : {i : ℤ // i < n + 1} := ⟨n - 1, by omega⟩
  have hj_ne : j₁ ≠ j₂ := fun h ↦ by
    have heq : n = n - 1 := congrArg Subtype.val h
    omega
  let F₁₂ : Finset {i : ℤ // i < n + 1} := {j₁, j₂}
  have hsplit1 : leftForce s a (n + 1) =
      (gapSeq a n) ^ (-s) + (gapSeq a (n - 1) + gapSeq a n) ^ (-s) +
        ∑' j : {i : {i : ℤ // i < n + 1} // i ∉ F₁₂}, (a (n + 1) - a j.1.1) ^ (-s) := by
    rw [leftForce_apply, ← hsum_n1.sum_add_tsum_subtype_compl F₁₂, Finset.sum_pair hj_ne]
    have hd2 : a (n + 1) - a j₂.1 = gapSeq a (n - 1) + gapSeq a n := by
      change a (n + 1) - a (n - 1) = a (n - 1 + 1) - a (n - 1) + (a (n + 1) - a n)
      rw [show n - 1 + 1 = n by omega]; ring
    rw [hd2]; rfl
  let k₀ : {i : ℤ // i < n} := ⟨n - 1, by omega⟩
  have hsplit2 : leftForce s a n =
      (gapSeq a (n - 1)) ^ (-s) +
        ∑' k : {i : {i : ℤ // i < n} // i ∉ ({k₀} : Finset _)}, (a n - a k.1.1) ^ (-s) := by
    rw [leftForce_apply, ← hsum_n.sum_add_tsum_subtype_compl ({k₀} : Finset _),
      Finset.sum_singleton]
    have hk₀ : a n - a k₀.1 = gapSeq a (n - 1) := by
      change a n - a (n - 1) = a (n - 1 + 1) - a (n - 1)
      rw [show n - 1 + 1 = n by omega]
    rw [hk₀]
  let e : {i : {i : ℤ // i < n + 1} // i ∉ F₁₂} ≃
      {i : {i : ℤ // i < n} // i ∉ ({k₀} : Finset _)} :=
    { toFun := fun j ↦ ⟨⟨j.1.1, by
        have hlt := j.1.2
        have hne : j.1.1 ≠ n := fun h ↦ j.2 (by
          have hj₁ : j.1 = j₁ := Subtype.ext h
          simp [F₁₂, hj₁])
        omega⟩, Finset.notMem_singleton.mpr fun h ↦ j.2 (by
        have hj₂_eq : j.1 = j₂ := Subtype.ext (congrArg (fun q : {i : ℤ // i < n} ↦ q.1) h)
        simp [F₁₂, hj₂_eq])⟩
      invFun := fun k ↦ ⟨⟨k.1.1, by have hlt := k.1.2; omega⟩, fun h ↦ by
        simp only [F₁₂, Finset.mem_insert, Finset.mem_singleton] at h
        rcases h with h1 | h2
        · have heq : k.1.1 = n := congrArg Subtype.val h1
          have hlt := k.1.2; omega
        · have heq : k.1.1 = n - 1 := congrArg Subtype.val h2
          exact (Finset.notMem_singleton.mp k.2) (Subtype.ext heq)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have htail_le :
      (∑' j : {i : {i : ℤ // i < n + 1} // i ∉ F₁₂}, (a (n + 1) - a j.1.1) ^ (-s)) ≤
        ∑' k : {i : {i : ℤ // i < n} // i ∉ ({k₀} : Finset _)}, (a n - a k.1.1) ^ (-s) := by
    rw [← e.tsum_eq]
    refine (hsum_n1.subtype _).tsum_le_tsum (fun j ↦ ?_) (e.summable_iff.mpr (hsum_n.subtype _))
    have h1 : 0 < a n - a j.1.1 := sub_pos.mpr (ha.strictMono (e j).1.2)
    have h2 : a n - a j.1.1 ≤ a (n + 1) - a j.1.1 := by linarith [ha.strictMono (lt_add_one n)]
    have h3 : 0 < a (n + 1) - a j.1.1 := lt_of_lt_of_le h1 h2
    change (a (n + 1) - a j.1.1) ^ (-s) ≤ (a n - a j.1.1) ^ (-s)
    rw [Real.rpow_neg h3.le, Real.rpow_neg h1.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos h1 s) (Real.rpow_le_rpow h1.le h2 hs.le)
  linarith

private lemma gapSeq_upper_ratio_of_pos {s : ℝ} {X : Set ℝ} {a : ℤ → ℝ}
    (hs : 0 < s) (hX : IsSEquilibrium s X) (ha : IsIncreasingEnumeration X a) (n : ℤ) :
    gapSeq a n ≤ gapRatioBound s * gapSeq a (n - 1) := by
  let u := gapSeq a (n - 1)
  let v := gapSeq a n
  have hu_pos : 0 < u := gapSeq_pos ha.strictMono (n - 1)
  have hv_pos : 0 < v := gapSeq_pos ha.strictMono n
  have hineq : u ^ (-s) ≤ 2 * v ^ (-s) + (u + v) ^ (-s) := by
    linarith [leftForce_eq_rightForce hX ha n, leftForce_eq_rightForce hX ha (n + 1),
      rightForce_le_gap_add_succ hs hX ha n, leftForce_succ_le hs hX ha n]
  have haux_ge1 : 1 ≤ gapRatioAux s (v / u) := by
    have hmul := mul_le_mul_of_nonneg_left hineq (Real.rpow_pos_of_pos hu_pos s).le
    have h_lhs : u ^ s * u ^ (-s) = 1 := by
      rw [← Real.rpow_add hu_pos, add_neg_cancel, Real.rpow_zero]
    have h_term1 : u ^ s * v ^ (-s) = (v / u) ^ (-s) := by
      rw [Real.div_rpow hv_pos.le hu_pos.le, Real.rpow_neg hu_pos.le, div_inv_eq_mul, mul_comm]
    have h_term2 : u ^ s * (u + v) ^ (-s) = (1 + v / u) ^ (-s) := by
      rw [show 1 + v / u = (u + v) / u by field_simp [hu_pos.ne'],
        Real.div_rpow (by positivity) hu_pos.le, Real.rpow_neg hu_pos.le, div_inv_eq_mul, mul_comm]
    rw [gapRatioAux_apply]; linarith
  exact (div_le_iff₀ hu_pos).mp
    ((le_gapRatioBound_iff hs (div_pos hv_pos hu_pos)).mpr haux_ge1)

/-- Two-sided ratio bound $r_s^{-1} g_{n-1} \le g_n \le r_s g_{n-1}$ for consecutive gaps of an
$s$-equilibrium ($s > 0$). -/
theorem gapSeq_ratio_bounds_of_pos {s : ℝ} {X : Set ℝ} {a : ℤ → ℝ}
    (hs : 0 < s) (hX : IsSEquilibrium s X) (ha : IsIncreasingEnumeration X a) (n : ℤ) :
    (gapRatioBound s)⁻¹ * gapSeq a (n - 1) ≤ gapSeq a n ∧
      gapSeq a n ≤ gapRatioBound s * gapSeq a (n - 1) := by
  refine ⟨?_, gapSeq_upper_ratio_of_pos hs hX ha n⟩
  have href := gapSeq_upper_ratio_of_pos hs hX.neg ha.neg (-n)
  rw [gapSeq_neg, show - -n - 1 = n - 1 by omega,
    gapSeq_neg, show -(-n - 1) - 1 = n by omega] at href
  exact (inv_mul_le_iff₀ (gapRatioBound_pos hs)).mpr href

/-- Two-sided ratio bound $r_s^{-1} g_{n-1} \le g_n \le r_s g_{n-1}$ for consecutive gaps of an
$s$-equilibrium with $s > 1$. -/
theorem gapSeq_ratio_bounds {s : ℝ} {X : Set ℝ} {a : ℤ → ℝ}
    (hs : 1 < s) (hX : IsSEquilibrium s X) (ha : IsIncreasingEnumeration X a) (n : ℤ) :
    (gapRatioBound s)⁻¹ * gapSeq a (n - 1) ≤ gapSeq a n ∧
      gapSeq a n ≤ gapRatioBound s * gapSeq a (n - 1) :=
  gapSeq_ratio_bounds_of_pos (zero_lt_one.trans hs) hX ha n

/-! ### Harmonicity of the gap sequence (`lem:harmonic`) -/

/-- Divided-difference conductance $c(n, j)$ between indices $n, j \in \mathbb{Z}$ for the
configuration $a : \mathbb{Z} \to \mathbb{R}$ and exponent $s$, with $c(n, n) = 0$. -/
noncomputable def gapConductance (s : ℝ) (a : ℤ → ℝ) (n j : ℤ) : ℝ :=
  if n = j then 0
  else
    let D := |a j - a n|
    let D' := |a (j + 1) - a (n + 1)|
    if D = D' then s * D ^ (-s - 1) else (D ^ (-s) - D' ^ (-s)) / (D' - D)

/-- Unfolding characterization of `gapConductance`. -/
theorem gapConductance_def (s : ℝ) (a : ℤ → ℝ) (n j : ℤ) :
    gapConductance s a n j =
      if n = j then 0
      else
        let D := |a j - a n|
        let D' := |a (j + 1) - a (n + 1)|
        if D = D' then s * D ^ (-s - 1) else (D ^ (-s) - D' ^ (-s)) / (D' - D) :=
  rfl

/-- Diagonal conductances $c(n, n)$ vanish. -/
@[simp, grind =]
theorem gapConductance_self (s : ℝ) (a : ℤ → ℝ) (n : ℤ) :
    gapConductance s a n n = 0 := by
  simp [gapConductance_def]

/-- Symmetry $c(n, j) = c(j, n)$ of the gap conductances. -/
theorem gapConductance_symm (s : ℝ) (a : ℤ → ℝ) (n j : ℤ) :
    gapConductance s a n j = gapConductance s a j n := by
  by_cases hnj : n = j
  · subst hnj; rfl
  · have hjn : j ≠ n := Ne.symm hnj
    simp only [gapConductance_def, ite_eq_right hnj, ite_eq_right hjn]
    rw [abs_sub_comm (a j) (a n), abs_sub_comm (a (j + 1)) (a (n + 1))]

/-- Off-diagonal gap conductances are strictly positive whenever $s > 0$ and $a$ is strictly
increasing. -/
theorem gapConductance_pos_of_ne {s : ℝ} {a : ℤ → ℝ} (hs : 0 < s) (ha : StrictMono a)
    {n j : ℤ} (hnj : n ≠ j) :
    0 < gapConductance s a n j := by
  rw [gapConductance_def, ite_eq_right hnj]
  dsimp only
  have hD_pos : 0 < |a j - a n| := abs_pos.mpr (sub_ne_zero.mpr (ha.injective.ne hnj.symm))
  have hnj1 : n + 1 ≠ j + 1 := by omega
  have hD'_pos : 0 < |a (j + 1) - a (n + 1)| :=
    abs_pos.mpr (sub_ne_zero.mpr (ha.injective.ne hnj1.symm))
  split_ifs with hDD'
  · exact mul_pos hs (Real.rpow_pos_of_pos hD_pos (-s - 1))
  · rcases lt_or_gt_of_ne hDD' with hlt | hgt
    · have hnum : 0 < |a j - a n| ^ (-s) - |a (j + 1) - a (n + 1)| ^ (-s) := by
        rw [sub_pos, Real.rpow_neg hD'_pos.le, Real.rpow_neg hD_pos.le]
        exact inv_strictAnti₀ (Real.rpow_pos_of_pos hD_pos s)
          (Real.rpow_lt_rpow hD_pos.le hlt hs)
      exact div_pos hnum (sub_pos.mpr hlt)
    · have hnum : |a j - a n| ^ (-s) - |a (j + 1) - a (n + 1)| ^ (-s) < 0 := by
        rw [sub_neg, Real.rpow_neg hD'_pos.le, Real.rpow_neg hD_pos.le]
        exact inv_strictAnti₀ (Real.rpow_pos_of_pos hD'_pos s)
          (Real.rpow_lt_rpow hD'_pos.le hgt hs)
      exact div_pos_of_neg_of_neg hnum (sub_neg.mpr hgt)

/-- Nonnegativity of $c(n, j)$ for $s \ge 0$ and strictly increasing $a$. -/
theorem gapConductance_nonneg {s : ℝ} {a : ℤ → ℝ} (hs : 0 ≤ s) (ha : StrictMono a)
    (n j : ℤ) :
    0 ≤ gapConductance s a n j := by
  by_cases hnj : n = j
  · subst hnj; simp
  · rcases hs.eq_or_lt with rfl | hs_pos
    · rw [gapConductance_def, ite_eq_right hnj]
      dsimp only
      split_ifs <;> simp
    · exact (gapConductance_pos_of_ne hs_pos ha hnj).le

/-- Explicit algebraic formula $c(n, j) = (D + D') / (D^2 D'^2)$ for the inverse-square exponent
$s = 2$ and $n \ne j$. -/
theorem gapConductance_two_of_ne {a : ℤ → ℝ} (ha : StrictMono a) {n j : ℤ} (hnj : n ≠ j) :
    gapConductance 2 a n j =
      (|a j - a n| + |a (j + 1) - a (n + 1)|) /
        (|a j - a n| ^ 2 * |a (j + 1) - a (n + 1)| ^ 2) := by
  rw [gapConductance_def, ite_eq_right hnj]
  dsimp only
  set D := |a j - a n|
  set D' := |a (j + 1) - a (n + 1)|
  have hD : 0 < D := abs_pos.mpr (sub_ne_zero.mpr (ha.injective.ne hnj.symm))
  have hnj1 : n + 1 ≠ j + 1 := by omega
  have hD' : 0 < D' := abs_pos.mpr (sub_ne_zero.mpr (ha.injective.ne hnj1.symm))
  split_ifs with hDD'
  · rw [hDD', show (-2 - 1 : ℝ) = -(3 : ℕ) by norm_num, Real.rpow_neg hD'.le, Real.rpow_natCast]
    field_simp [hD'.ne']; ring
  · have hsub : D' - D ≠ 0 := sub_ne_zero.mpr (Ne.symm hDD')
    rw [Real.rpow_neg hD.le, Real.rpow_neg hD'.le, Real.rpow_two, Real.rpow_two]
    field_simp [hD.ne', hD'.ne', hsub]; ring

private lemma gapConductance_mul_sub_eq_signed_diff {a : ℤ → ℝ} (ha : StrictMono a)
    (s : ℝ) (n j : ℤ) :
    gapConductance s a n j * (gapSeq a j - gapSeq a n) =
      (if j = n then 0 else Real.sign (a j - a n) * |a j - a n| ^ (-s)) -
        (if j = n then 0 else Real.sign (a (j + 1) - a (n + 1)) *
          |a (j + 1) - a (n + 1)| ^ (-s)) := by
  by_cases hjn : j = n
  · subst hjn; simp
  · have hnj : n ≠ j := Ne.symm hjn
    rw [ite_eq_right hjn, ite_eq_right hjn, gapConductance_def, ite_eq_right hnj]
    dsimp only
    set D := |a j - a n|
    set D' := |a (j + 1) - a (n + 1)|
    rcases lt_or_gt_of_ne hjn with hlt | hgt
    · have hlt1 : j + 1 < n + 1 := by omega
      have hD_eq : D = a n - a j := by
        dsimp [D]; rw [abs_sub_comm, abs_of_pos (sub_pos.mpr (ha hlt))]
      have hD'_eq : D' = a (n + 1) - a (j + 1) := by
        dsimp [D']; rw [abs_sub_comm, abs_of_pos (sub_pos.mpr (ha hlt1))]
      have hg_diff : gapSeq a j - gapSeq a n = D - D' := by
        rw [gapSeq_apply, gapSeq_apply, hD_eq, hD'_eq]; ring
      rw [Real.sign_of_neg (sub_neg.mpr (ha hlt)), Real.sign_of_neg (sub_neg.mpr (ha hlt1)),
        hg_diff]
      split_ifs with hDD'
      · rw [hDD']; ring
      · have hne : D' - D ≠ 0 := sub_ne_zero.mpr (Ne.symm hDD')
        field_simp [hne]; ring
    · have hgt1 : n + 1 < j + 1 := by omega
      have hD_eq : D = a j - a n := abs_of_pos (sub_pos.mpr (ha hgt))
      have hD'_eq : D' = a (j + 1) - a (n + 1) := abs_of_pos (sub_pos.mpr (ha hgt1))
      have hg_diff : gapSeq a j - gapSeq a n = D' - D := by
        rw [gapSeq_apply, gapSeq_apply, hD_eq, hD'_eq]; ring
      rw [Real.sign_of_pos (sub_pos.mpr (ha hgt)), Real.sign_of_pos (sub_pos.mpr (ha hgt1)),
        hg_diff]
      split_ifs with hDD'
      · rw [hDD']; ring
      · have hne : D' - D ≠ 0 := sub_ne_zero.mpr (Ne.symm hDD')
        field_simp [hne]

private def notMemSingletonEquivNe (n : ℤ) :
    {i : ℤ // i ∉ ({n} : Finset ℤ)} ≃ {j : ℤ // j ≠ n} where
  toFun i := ⟨i.1, Finset.notMem_singleton.mp i.2⟩
  invFun j := ⟨j.1, Finset.notMem_singleton.mpr j.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
private lemma notMemSingletonEquivNe_coe_val (n : ℤ) (i : {i : ℤ // i ∉ ({n} : Finset ℤ)}) :
    (notMemSingletonEquivNe n i).1 = i.1 :=
  rfl

private lemma summable_int_signed_force {s : ℝ} {X : Set ℝ} {a : ℤ → ℝ}
    (hX : IsSEquilibrium s X) (ha : IsIncreasingEnumeration X a) (m : ℤ) :
    Summable (fun i : ℤ ↦ if i = m then 0 else Real.sign (a i - a m) * |a i - a m| ^ (-s)) ∧
      (∑' i : ℤ, if i = m then 0 else Real.sign (a i - a m) * |a i - a m| ^ (-s)) = 0 := by
  let φ : ℤ → ℝ := fun i ↦ if i = m then 0 else Real.sign (a i - a m) * |a i - a m| ^ (-s)
  let e := notMemSingletonEquivNe m
  have hcompl : Summable fun j : {i : ℤ // i ∉ ({m} : Finset ℤ)} ↦ φ j.1 := by
    refine (e.summable_iff.mpr (summable_ne_signed_force hX ha m)).congr fun j ↦ ?_
    simp [φ, e, ite_eq_right (Finset.notMem_singleton.mp j.2)]
  have hsum : Summable φ := (Finset.summable_compl_iff ({m} : Finset ℤ)).mp hcompl
  refine ⟨hsum, ?_⟩
  rw [← hsum.sum_add_tsum_subtype_compl ({m} : Finset ℤ), Finset.sum_singleton,
    (by simp [φ] : φ m = 0), zero_add, ← tsum_ne_signed_force_eq_zero hX ha m, ← e.tsum_eq]
  refine tsum_congr fun j ↦ ?_
  simp [φ, e, ite_eq_right (Finset.notMem_singleton.mp j.2)]

/-- Absolute summability over $\mathbb{Z}$ of the harmonic difference series
$j \mapsto c(n, j) (g_j - g_n)$ for an $s$-equilibrium. -/
theorem summable_gapConductance_mul_sub {s : ℝ} {X : Set ℝ} {a : ℤ → ℝ}
    (hX : IsSEquilibrium s X) (ha : IsIncreasingEnumeration X a) (n : ℤ) :
    Summable fun j : ℤ ↦ gapConductance s a n j * (gapSeq a j - gapSeq a n) := by
  have h₁ := (summable_int_signed_force hX ha n).1
  have h₂_raw := (summable_int_signed_force hX ha (n + 1)).1
  have h₂ : Summable fun j : ℤ ↦
      if j = n then 0 else Real.sign (a (j + 1) - a (n + 1)) * |a (j + 1) - a (n + 1)| ^ (-s) := by
    refine ((Equiv.addRight (1 : ℤ)).summable_iff.mpr h₂_raw).congr fun j ↦ ?_
    change (if j + 1 = n + 1 then 0 else _) = _
    by_cases hjn : j = n
    · subst hjn; simp
    · simp [hjn, show j + 1 ≠ n + 1 by omega]
  exact (h₁.sub h₂).congr fun j ↦ (gapConductance_mul_sub_eq_signed_diff ha.strictMono s n j).symm

/-- Absolute summability over $\{j \in \mathbb{Z} : j \ne n\}$ of $c(n, j) (g_j - g_n)$. -/
theorem summable_ne_gapConductance_mul_sub {s : ℝ} {X : Set ℝ} {a : ℤ → ℝ}
    (hX : IsSEquilibrium s X) (ha : IsIncreasingEnumeration X a) (n : ℤ) :
    Summable fun j : {j : ℤ // j ≠ n} ↦
      gapConductance s a n j.1 * (gapSeq a j.1 - gapSeq a n) :=
  (summable_gapConductance_mul_sub hX ha n).subtype _

/-- Harmonicity identity $\sum_{j \in \mathbb{Z}} c(n, j) (g_j - g_n) = 0$ for the gaps of an
$s$-equilibrium. -/
theorem tsum_gapConductance_mul_sub_eq_zero {s : ℝ} {X : Set ℝ} {a : ℤ → ℝ}
    (hX : IsSEquilibrium s X) (ha : IsIncreasingEnumeration X a) (n : ℤ) :
    (∑' j : ℤ, gapConductance s a n j * (gapSeq a j - gapSeq a n)) = 0 := by
  obtain ⟨h₁, hz₁⟩ := summable_int_signed_force hX ha n
  obtain ⟨h₂_raw, hz₂_raw⟩ := summable_int_signed_force hX ha (n + 1)
  let ψ : ℤ → ℝ := fun j ↦
    if j = n then 0 else Real.sign (a (j + 1) - a (n + 1)) * |a (j + 1) - a (n + 1)| ^ (-s)
  have hψ_congr : ∀ j : ℤ,
      (if j + 1 = n + 1 then 0
        else Real.sign (a (j + 1) - a (n + 1)) * |a (j + 1) - a (n + 1)| ^ (-s)) = ψ j := fun j ↦ by
    by_cases hjn : j = n
    · subst hjn; simp [ψ]
    · simp [ψ, hjn, show j + 1 ≠ n + 1 by omega]
  have h₂ : Summable ψ := ((Equiv.addRight (1 : ℤ)).summable_iff.mpr h₂_raw).congr hψ_congr
  have hz₂ : ∑' j : ℤ, ψ j = 0 :=
    (tsum_congr hψ_congr).symm.trans (((Equiv.addRight (1 : ℤ)).tsum_eq _).trans hz₂_raw)
  have hcongr : (fun j : ℤ ↦ gapConductance s a n j * (gapSeq a j - gapSeq a n)) =
      fun j : ℤ ↦ (if j = n then 0 else Real.sign (a j - a n) * |a j - a n| ^ (-s)) - ψ j := by
    ext j; exact gapConductance_mul_sub_eq_signed_diff ha.strictMono s n j
  rw [hcongr, h₁.tsum_sub h₂, hz₁, hz₂, sub_zero]

/-- Harmonicity identity $\sum_{j \ne n} c(n, j) (g_j - g_n) = 0$ over off-diagonal indices. -/
theorem tsum_ne_gapConductance_mul_sub_eq_zero {s : ℝ} {X : Set ℝ} {a : ℤ → ℝ}
    (hX : IsSEquilibrium s X) (ha : IsIncreasingEnumeration X a) (n : ℤ) :
    (∑' j : {j : ℤ // j ≠ n}, gapConductance s a n j.1 * (gapSeq a j.1 - gapSeq a n)) = 0 := by
  have hsum := summable_gapConductance_mul_sub hX ha n
  have hzero := tsum_gapConductance_mul_sub_eq_zero hX ha n
  rw [← hsum.sum_add_tsum_subtype_compl ({n} : Finset ℤ), Finset.sum_singleton,
    gapConductance_self, zero_mul, zero_add] at hzero
  exact ((notMemSingletonEquivNe n).tsum_eq (fun j : {j : ℤ // j ≠ n} ↦
    gapConductance s a n j.1 * (gapSeq a j.1 - gapSeq a n))).symm.trans hzero

/-! ### Conductance upper bounds and summability (`lem:comparison`) -/

/-- Upper-bound constant $K_s = s (1 + r_s)^{s+1}$ for the divided-difference conductances. -/
noncomputable def gapConductanceConst (s : ℝ) : ℝ :=
  s * (1 + gapRatioBound s) ^ (s + 1)

/-- Unfolding characterization of `gapConductanceConst`. -/
theorem gapConductanceConst_def (s : ℝ) :
    gapConductanceConst s = s * (1 + gapRatioBound s) ^ (s + 1) :=
  rfl

@[simp, grind =]
theorem gapConductanceConst_apply (s : ℝ) :
    gapConductanceConst s = s * (1 + gapRatioBound s) ^ (s + 1) :=
  rfl

/-- Positivity of $K_s$ for $s > 0$. -/
theorem gapConductanceConst_pos {s : ℝ} (hs : 0 < s) : 0 < gapConductanceConst s := by
  rw [gapConductanceConst_apply]
  exact mul_pos hs (Real.rpow_pos_of_pos (by linarith [gapRatioBound_pos hs]) (s + 1))

private lemma dist_next_ge_of_lt {r : ℝ} {a : ℤ → ℝ}
    (hr_pos : 0 < r) (ha : StrictMono a)
    (hratio : ∀ k : ℤ, r⁻¹ * gapSeq a (k - 1) ≤ gapSeq a k)
    {n j : ℤ} (hnj : n < j) :
    |a j - a n| / (1 + r) ≤ |a (j + 1) - a (n + 1)| := by
  have h1r_pos : 0 < 1 + r := by linarith
  have hlt1 : n + 1 < j + 1 := by omega
  rw [abs_of_pos (sub_pos.mpr (ha hnj)), abs_of_pos (sub_pos.mpr (ha hlt1))]
  by_cases hj1 : j = n + 1
  · subst hj1
    change gapSeq a n / (1 + r) ≤ gapSeq a (n + 1)
    have hrat := hratio (n + 1)
    rw [show n + 1 - 1 = n by omega] at hrat
    have hgn_pos : 0 < gapSeq a n := gapSeq_pos ha n
    have hdiv_le : gapSeq a n / (1 + r) ≤ r⁻¹ * gapSeq a n := by
      rw [div_eq_mul_inv, mul_comm (gapSeq a n) (1 + r)⁻¹]
      exact mul_le_mul_of_nonneg_right (inv_anti₀ hr_pos (by linarith)) hgn_pos.le
    exact hdiv_le.trans hrat
  · have hj2 : n + 2 ≤ j := by omega
    have haj : a (n + 2) ≤ a j := ha.monotone hj2
    have hsum_gaps : gapSeq a n + gapSeq a (n + 1) ≤ a j - a n := by
      have : a (n + 2) - a n = gapSeq a n + gapSeq a (n + 1) := by
        rw [gapSeq_apply, gapSeq_apply, show n + 1 + 1 = n + 2 by omega]; ring
      linarith
    have hrat := hratio (n + 1)
    rw [show n + 1 - 1 = n by omega] at hrat
    have hgn_bound : (1 + r⁻¹) * gapSeq a n ≤ a j - a n := by linarith
    have h1rinv : (1 + r⁻¹) * gapSeq a n = (1 + r) * gapSeq a n / r := by
      field_simp [hr_pos.ne']; ring
    rw [h1rinv] at hgn_bound
    have hgn_le : gapSeq a n ≤ r * (a j - a n) / (1 + r) := by
      have h1 : (1 + r) * gapSeq a n ≤ r * (a j - a n) := by
        calc
          (1 + r) * gapSeq a n = ((1 + r) * gapSeq a n / r) * r := by field_simp [hr_pos.ne']
          _ ≤ (a j - a n) * r := mul_le_mul_of_nonneg_right hgn_bound hr_pos.le
          _ = r * (a j - a n) := mul_comm _ _
      exact (le_div_iff₀ h1r_pos).mpr (by linarith)
    have hgj_pos : 0 < gapSeq a j := gapSeq_pos ha j
    have hD'_decomp : a (j + 1) - a (n + 1) = (a j - a n) + gapSeq a j - gapSeq a n := by
      rw [gapSeq_apply, gapSeq_apply]; ring
    have h1 : (a j - a n) / (1 + r) = (a j - a n) - r * (a j - a n) / (1 + r) := by
      field_simp [h1r_pos.ne']; ring
    linarith

/-- Shifted-distance lower bound $\min\{D, D'\} \ge D / (1 + r)$ for $n \ne j$ and any strictly
increasing sequence whose consecutive gaps satisfy $r^{-1} g_{k-1} \le g_k$. -/
theorem min_dist_next_ge_of_ratio_bound {r : ℝ} {a : ℤ → ℝ}
    (hr : 0 < r) (ha : StrictMono a)
    (hratio : ∀ k : ℤ, r⁻¹ * gapSeq a (k - 1) ≤ gapSeq a k)
    {n j : ℤ} (hnj : n ≠ j) :
    |a j - a n| / (1 + r) ≤ min |a j - a n| |a (j + 1) - a (n + 1)| := by
  refine le_min (div_le_self (abs_nonneg _) (by linarith)) ?_
  rcases lt_or_gt_of_ne hnj with hlt | hgt
  · exact dist_next_ge_of_lt hr ha hratio hlt
  · rw [abs_sub_comm (a j) (a n), abs_sub_comm (a (j + 1)) (a (n + 1))]
    exact dist_next_ge_of_lt hr ha hratio hgt

/-- Shifted-distance lower bound $\min\{D, D'\} \ge D / (1 + r_s)$ for $n \ne j$. -/
theorem min_dist_next_ge {s : ℝ} {X : Set ℝ} {a : ℤ → ℝ}
    (hs : 1 < s) (hX : IsSEquilibrium s X) (ha : IsIncreasingEnumeration X a)
    {n j : ℤ} (hnj : n ≠ j) :
    |a j - a n| / (1 + gapRatioBound s) ≤ min |a j - a n| |a (j + 1) - a (n + 1)| :=
  have hs0 : 0 < s := zero_lt_one.trans hs
  min_dist_next_ge_of_ratio_bound (gapRatioBound_pos hs0) ha.strictMono
    (fun k ↦ (gapSeq_ratio_bounds_of_pos hs0 hX ha k).1) hnj

private lemma divided_diff_rpow_le_min {s u v : ℝ} (hs : 0 < s) (hu : 0 < u) (huv : u < v) :
    (u ^ (-s) - v ^ (-s)) / (v - u) ≤ s * u ^ (-s - 1) := by
  have hcont : ContinuousOn (fun t : ℝ ↦ t ^ (-s)) (Set.Icc u v) := fun t ht ↦
    (Real.continuousAt_rpow_const t (-s) (Or.inl (lt_of_lt_of_le hu ht.1).ne')).continuousWithinAt
  have hderiv : ∀ t ∈ Set.Ioo u v,
      HasDerivAt (fun x : ℝ ↦ x ^ (-s)) (-s * t ^ (-s - 1)) t := fun t ht ↦
    Real.hasDerivAt_rpow_const (Or.inl (hu.trans ht.1).ne')
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun x : ℝ ↦ x ^ (-s))
    (fun t : ℝ ↦ -s * t ^ (-s - 1)) huv hcont hderiv
  have hc_pos : 0 < c := hu.trans hc.1
  have hdiv_eq : (u ^ (-s) - v ^ (-s)) / (v - u) = s * c ^ (-s - 1) := by
    have hne : v - u ≠ 0 := sub_ne_zero.mpr huv.ne'
    have hneg : (u ^ (-s) - v ^ (-s)) / (v - u) = -((v ^ (-s) - u ^ (-s)) / (v - u)) := by ring
    rw [hneg, ← hslope]; ring
  rw [hdiv_eq]
  refine mul_le_mul_of_nonneg_left ?_ hs.le
  rw [show -s - 1 = -(s + 1) by ring, Real.rpow_neg hc_pos.le, Real.rpow_neg hu.le]
  exact inv_anti₀ (Real.rpow_pos_of_pos hu (s + 1))
    (Real.rpow_le_rpow hu.le hc.1.le (by linarith))

/-- Conductance upper bound $c(n, j) \le s (1 + r)^{s+1} |a_j - a_n|^{-s-1}$ for $n \ne j$ and any
strictly increasing sequence whose consecutive gaps satisfy $r^{-1} g_{k-1} \le g_k$. -/
theorem gapConductance_le_of_ratio_bound {s r : ℝ} {a : ℤ → ℝ}
    (hs : 0 < s) (hr : 0 < r) (ha : StrictMono a)
    (hratio : ∀ k : ℤ, r⁻¹ * gapSeq a (k - 1) ≤ gapSeq a k)
    {n j : ℤ} (hnj : n ≠ j) :
    gapConductance s a n j ≤ s * (1 + r) ^ (s + 1) * |a j - a n| ^ (-s - 1) := by
  set D := |a j - a n|
  set D' := |a (j + 1) - a (n + 1)|
  have hD_pos : 0 < D := abs_pos.mpr (sub_ne_zero.mpr (ha.injective.ne hnj.symm))
  have hnj1 : n + 1 ≠ j + 1 := by omega
  have hD'_pos : 0 < D' := abs_pos.mpr (sub_ne_zero.mpr (ha.injective.ne hnj1.symm))
  have hc_le_min : gapConductance s a n j ≤ s * (min D D') ^ (-s - 1) := by
    rw [gapConductance_def, ite_eq_right hnj]
    dsimp only
    split_ifs with hDD'
    · change s * D ^ (-s - 1) ≤ s * (min D D') ^ (-s - 1)
      have hDD'' : D = D' := hDD'
      have hmin : min D D' = D := by rw [← hDD'', min_self]
      rw [hmin]
    · rcases lt_or_gt_of_ne hDD' with hlt | hgt
      · rw [min_eq_left hlt.le]
        exact divided_diff_rpow_le_min hs hD_pos hlt
      · rw [min_eq_right hgt.le,
          show (D ^ (-s) - D' ^ (-s)) / (D' - D) = (D' ^ (-s) - D ^ (-s)) / (D - D') by
            have h1 : D' - D ≠ 0 := sub_ne_zero.mpr hgt.ne
            have h2 : D - D' ≠ 0 := sub_ne_zero.mpr hgt.ne'
            field_simp [h1, h2]; ring]
        exact divided_diff_rpow_le_min hs hD'_pos hgt
  have hmin_ge := min_dist_next_ge_of_ratio_bound hr ha hratio hnj
  have h1r_pos : 0 < 1 + r := by linarith
  have hdiv_pos : 0 < D / (1 + r) := div_pos hD_pos h1r_pos
  have hmin_pos : 0 < min D D' := lt_min hD_pos hD'_pos
  have hpow_le : (min D D') ^ (-s - 1) ≤ (D / (1 + r)) ^ (-s - 1) := by
    rw [show -s - 1 = -(s + 1) by ring, Real.rpow_neg hmin_pos.le, Real.rpow_neg hdiv_pos.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hdiv_pos (s + 1))
      (Real.rpow_le_rpow hdiv_pos.le hmin_ge (by linarith))
  have hrhs_eq : s * (D / (1 + r)) ^ (-s - 1) =
      s * (1 + r) ^ (s + 1) * D ^ (-s - 1) := by
    rw [Real.div_rpow hD_pos.le h1r_pos.le, show -s - 1 = -(s + 1) by ring,
      Real.rpow_neg h1r_pos.le, div_inv_eq_mul]
    ring
  exact hc_le_min.trans ((mul_le_mul_of_nonneg_left hpow_le hs.le).trans_eq hrhs_eq)

/-- Conductance upper bound $c(n, j) \le K_s |a_j - a_n|^{-s-1}$ for $n \ne j$. -/
theorem gapConductance_le {s : ℝ} {X : Set ℝ} {a : ℤ → ℝ}
    (hs : 1 < s) (hX : IsSEquilibrium s X) (ha : IsIncreasingEnumeration X a)
    {n j : ℤ} (hnj : n ≠ j) :
    gapConductance s a n j ≤ gapConductanceConst s * |a j - a n| ^ (-s - 1) := by
  have hs0 : 0 < s := zero_lt_one.trans hs
  rw [gapConductanceConst_apply]
  exact gapConductance_le_of_ratio_bound hs0 (gapRatioBound_pos hs0) ha.strictMono
    (fun k ↦ (gapSeq_ratio_bounds_of_pos hs0 hX ha k).1) hnj

/-- Sharper $s = 2$ conductance bound $c(n, j) \le (1 + r_2)(2 + r_2) |a_j - a_n|^{-3}$ for
$n \ne j$. -/
theorem gapConductance_two_le {X : Set ℝ} {a : ℤ → ℝ}
    (hX : IsSEquilibrium 2 X) (ha : IsIncreasingEnumeration X a) {n j : ℤ} (hnj : n ≠ j) :
    gapConductance 2 a n j ≤
      (1 + gapRatioBound 2) * (2 + gapRatioBound 2) * |a j - a n| ^ (-3 : ℝ) := by
  rw [gapConductance_two_of_ne ha.strictMono hnj]
  set D := |a j - a n|
  set D' := |a (j + 1) - a (n + 1)|
  set r := gapRatioBound 2
  have hD_pos : 0 < D := abs_pos.mpr (sub_ne_zero.mpr (ha.strictMono.injective.ne hnj.symm))
  have hnj1 : n + 1 ≠ j + 1 := by omega
  have hD'_pos : 0 < D' := abs_pos.mpr (sub_ne_zero.mpr (ha.strictMono.injective.ne hnj1.symm))
  have h1r_pos : 0 < 1 + r := by linarith [gapRatioBound_pos (by norm_num : (0 : ℝ) < 2)]
  have hmin := (le_min_iff.mp (min_dist_next_ge one_lt_two hX ha hnj)).2
  have hinv : D'⁻¹ ≤ (1 + r) * D⁻¹ := by
    calc
      D'⁻¹ ≤ (D / (1 + r))⁻¹ := inv_anti₀ (div_pos hD_pos h1r_pos) hmin
      _ = (1 + r) * D⁻¹ := by rw [inv_div, div_eq_mul_inv]
  have hinv_sq : (D' ^ 2)⁻¹ ≤ (1 + r) ^ 2 * (D ^ 2)⁻¹ := by
    rw [← inv_pow, ← inv_pow, ← mul_pow]
    exact pow_le_pow_left₀ (inv_nonneg.mpr hD'_pos.le) hinv 2
  have hlhs : (D + D') / (D ^ 2 * D' ^ 2) = D⁻¹ * (D' ^ 2)⁻¹ + (D ^ 2)⁻¹ * D'⁻¹ := by
    field_simp [hD_pos.ne', hD'_pos.ne']
  have hrpow3 : D ^ (-3 : ℝ) = (D ^ 3)⁻¹ := by
    rw [show (-3 : ℝ) = -(3 : ℕ) by norm_num, Real.rpow_neg hD_pos.le, Real.rpow_natCast]
  rw [hlhs, hrpow3]
  have ht1 : D⁻¹ * (D' ^ 2)⁻¹ ≤ D⁻¹ * ((1 + r) ^ 2 * (D ^ 2)⁻¹) :=
    mul_le_mul_of_nonneg_left hinv_sq (inv_nonneg.mpr hD_pos.le)
  have ht2 : (D ^ 2)⁻¹ * D'⁻¹ ≤ (D ^ 2)⁻¹ * ((1 + r) * D⁻¹) :=
    mul_le_mul_of_nonneg_left hinv (inv_nonneg.mpr (sq_nonneg D))
  have hcomb : D⁻¹ * ((1 + r) ^ 2 * (D ^ 2)⁻¹) + (D ^ 2)⁻¹ * ((1 + r) * D⁻¹) =
      (1 + r) * (2 + r) * (D ^ 3)⁻¹ := by
    field_simp [hD_pos.ne']; ring
  linarith

/-- Numerical enclosure $8.983 < (1 + r_2)(2 + r_2) < 8.984$ for the sharp $s = 2$ comparison
constant. -/
theorem gapConductance_two_const_bounds :
    (8.983 : ℝ) < (1 + gapRatioBound 2) * (2 + gapRatioBound 2) ∧
      (1 + gapRatioBound 2) * (2 + gapRatioBound 2) < (8.984 : ℝ) := by
  obtain ⟨hl, hu⟩ := gapRatioBound_two_bounds
  exact ⟨by nlinarith, by nlinarith⟩

private lemma min_adj_gap_le_dist {a : ℤ → ℝ} (ha : StrictMono a) {n j : ℤ} (hjn : j ≠ n) :
    min (gapSeq a (n - 1)) (gapSeq a n) ≤ |a j - a n| := by
  rcases lt_or_gt_of_ne hjn with hlt | hgt
  · have haj : a j ≤ a (n - 1) := ha.monotone (by omega)
    have habs : |a j - a n| = a n - a j := by
      rw [abs_sub_comm, abs_of_pos (sub_pos.mpr (ha hlt))]
    have hg : gapSeq a (n - 1) = a n - a (n - 1) := by
      rw [gapSeq_apply, show n - 1 + 1 = n by omega]
    exact (min_le_left _ _).trans (by linarith)
  · have haj : a (n + 1) ≤ a j := ha.monotone (by omega)
    have habs : |a j - a n| = a j - a n := abs_of_pos (sub_pos.mpr (ha hgt))
    exact (min_le_right _ _).trans (by rw [gapSeq_apply, habs]; linarith)

/-- Summability of the off-diagonal conductances $j \mapsto c(n, j)$ at every vertex $n \in
\mathbb{Z}$. -/
theorem summable_ne_gapConductance {s : ℝ} {X : Set ℝ} {a : ℤ → ℝ}
    (hs : 1 < s) (hX : IsSEquilibrium s X) (ha : IsIncreasingEnumeration X a) (n : ℤ) :
    Summable fun j : {j : ℤ // j ≠ n} ↦ gapConductance s a n j.1 := by
  let δ : ℝ := min (gapSeq a (n - 1)) (gapSeq a n)
  have hδ_pos : 0 < δ := lt_min (gapSeq_pos ha.strictMono (n - 1)) (gapSeq_pos ha.strictMono n)
  have hdom : Summable fun j : {j : ℤ // j ≠ n} ↦
      (gapConductanceConst s * δ⁻¹) * |a j.1 - a n| ^ (-s) :=
    (summable_ne_dist_rpow hX ha n).mul_left _
  have hs0 : 0 ≤ s := (zero_lt_one.trans hs).le
  refine Summable.of_nonneg_of_le (fun j ↦ gapConductance_nonneg hs0 ha.strictMono n j.1)
    (fun j ↦ ?_) hdom
  have hnj : n ≠ j.1 := j.2.symm
  have hD_ge : δ ≤ |a j.1 - a n| := min_adj_gap_le_dist ha.strictMono j.2
  have hD_pos : 0 < |a j.1 - a n| := lt_of_lt_of_le hδ_pos hD_ge
  have hinv_le : |a j.1 - a n|⁻¹ ≤ δ⁻¹ := inv_anti₀ hδ_pos hD_ge
  have hrpow_split : |a j.1 - a n| ^ (-s - 1) = |a j.1 - a n|⁻¹ * |a j.1 - a n| ^ (-s) := by
    rw [show (-s - 1 : ℝ) = (-1 : ℝ) + (-s) by ring, Real.rpow_add hD_pos, Real.rpow_neg_one]
  have hK_pos : 0 ≤ gapConductanceConst s := (gapConductanceConst_pos (zero_lt_one.trans hs)).le
  calc
    gapConductance s a n j.1
        ≤ gapConductanceConst s * |a j.1 - a n| ^ (-s - 1) := gapConductance_le hs hX ha hnj
    _ = gapConductanceConst s * (|a j.1 - a n|⁻¹ * |a j.1 - a n| ^ (-s)) := by rw [hrpow_split]
    _ ≤ gapConductanceConst s * (δ⁻¹ * |a j.1 - a n| ^ (-s)) := by gcongr
    _ = (gapConductanceConst s * δ⁻¹) * |a j.1 - a n| ^ (-s) := by ring

/-- Summability of the full conductance kernel $j \mapsto c(n, j)$ over $\mathbb{Z}$
($\pi(n) < \infty$). -/
theorem summable_gapConductance {s : ℝ} {X : Set ℝ} {a : ℤ → ℝ}
    (hs : 1 < s) (hX : IsSEquilibrium s X) (ha : IsIncreasingEnumeration X a) (n : ℤ) :
    Summable (gapConductance s a n) := by
  rw [← Finset.summable_compl_iff ({n} : Finset ℤ)]
  exact (notMemSingletonEquivNe n).summable_iff.mpr (summable_ne_gapConductance hs hX ha n)

/-- Equality $\sum_{j \in \mathbb{Z}} c(n, j) = \sum_{j \ne n} c(n, j)$ since $c(n, n) = 0$. -/
theorem tsum_ne_gapConductance_eq {s : ℝ} {X : Set ℝ} {a : ℤ → ℝ}
    (hs : 1 < s) (hX : IsSEquilibrium s X) (ha : IsIncreasingEnumeration X a) (n : ℤ) :
    (∑' j : {j : ℤ // j ≠ n}, gapConductance s a n j.1) = ∑' j : ℤ, gapConductance s a n j := by
  have hsum := summable_gapConductance hs hX ha n
  rw [← hsum.sum_add_tsum_subtype_compl ({n} : Finset ℤ), Finset.sum_singleton,
    gapConductance_self, zero_add]
  exact ((notMemSingletonEquivNe n).tsum_eq
    (fun j : {j : ℤ // j ≠ n} ↦ gapConductance s a n j.1)).symm

/-- Strict positivity $\pi(n) = \sum_{j \in \mathbb{Z}} c(n, j) > 0$ of the stationary weight at
every vertex $n \in \mathbb{Z}$. -/
theorem pos_tsum_gapConductance {s : ℝ} {X : Set ℝ} {a : ℤ → ℝ}
    (hs : 1 < s) (hX : IsSEquilibrium s X) (ha : IsIncreasingEnumeration X a) (n : ℤ) :
    0 < ∑' j : ℤ, gapConductance s a n j := by
  have hs0 : 0 < s := zero_lt_one.trans hs
  exact (summable_gapConductance hs hX ha n).tsum_pos
    (fun j ↦ gapConductance_nonneg hs0.le ha.strictMono n j) (n + 1)
    (gapConductance_pos_of_ne hs0 ha.strictMono (by omega))

/-- Summability of $j \mapsto c(n, j) g_j$ over $\mathbb{Z}$ for an $s$-equilibrium ($s > 1$). -/
theorem summable_gapConductance_mul_gapSeq {s : ℝ} {X : Set ℝ} {a : ℤ → ℝ}
    (hs : 1 < s) (hX : IsSEquilibrium s X) (ha : IsIncreasingEnumeration X a) (n : ℤ) :
    Summable fun j : ℤ ↦ gapConductance s a n j * gapSeq a j := by
  have h₁ := summable_gapConductance_mul_sub hX ha n
  have h₂ := (summable_gapConductance hs hX ha n).mul_right (gapSeq a n)
  refine (h₁.add h₂).congr fun j ↦ ?_
  ring

/-- Summability of $j \mapsto c(n, j) g_j$ over $\{j \in \mathbb{Z} : j \ne n\}$. -/
theorem summable_ne_gapConductance_mul_gapSeq {s : ℝ} {X : Set ℝ} {a : ℤ → ℝ}
    (hs : 1 < s) (hX : IsSEquilibrium s X) (ha : IsIncreasingEnumeration X a) (n : ℤ) :
    Summable fun j : {j : ℤ // j ≠ n} ↦ gapConductance s a n j.1 * gapSeq a j.1 :=
  (summable_gapConductance_mul_gapSeq hs hX ha n).subtype _

/-- Harmonic mean-value equation $\sum_{j \in \mathbb{Z}} c(n, j) g_j = \pi(n) g_n$ for `gapSeq`. -/
theorem tsum_gapConductance_mul_gapSeq {s : ℝ} {X : Set ℝ} {a : ℤ → ℝ}
    (hs : 1 < s) (hX : IsSEquilibrium s X) (ha : IsIncreasingEnumeration X a) (n : ℤ) :
    (∑' j : ℤ, gapConductance s a n j * gapSeq a j) =
      (∑' j : ℤ, gapConductance s a n j) * gapSeq a n := by
  have h₁ := summable_gapConductance_mul_sub hX ha n
  have h₂ := (summable_gapConductance hs hX ha n).mul_right (gapSeq a n)
  have hcongr : (fun j : ℤ ↦ gapConductance s a n j * gapSeq a j) =
      fun j : ℤ ↦ gapConductance s a n j * (gapSeq a j - gapSeq a n) +
        gapConductance s a n j * gapSeq a n := by
    ext j; ring
  rw [hcongr, h₁.tsum_add h₂, tsum_gapConductance_mul_sub_eq_zero hX ha n, zero_add, tsum_mul_right]

/-- Off-diagonal harmonic equation $\sum_{j \ne n} c(n, j) g_j = (\sum_{j \ne n} c(n, j)) g_n$. -/
theorem tsum_ne_gapConductance_mul_gapSeq {s : ℝ} {X : Set ℝ} {a : ℤ → ℝ}
    (hs : 1 < s) (hX : IsSEquilibrium s X) (ha : IsIncreasingEnumeration X a) (n : ℤ) :
    (∑' j : {j : ℤ // j ≠ n}, gapConductance s a n j.1 * gapSeq a j.1) =
      (∑' j : {j : ℤ // j ≠ n}, gapConductance s a n j.1) * gapSeq a n := by
  have hsum := summable_gapConductance_mul_gapSeq hs hX ha n
  have heq := tsum_gapConductance_mul_gapSeq hs hX ha n
  rw [← hsum.sum_add_tsum_subtype_compl ({n} : Finset ℤ), Finset.sum_singleton,
    gapConductance_self, zero_mul, zero_add, ← tsum_ne_gapConductance_eq hs hX ha n] at heq
  exact ((notMemSingletonEquivNe n).tsum_eq (fun j : {j : ℤ // j ≠ n} ↦
    gapConductance s a n j.1 * gapSeq a j.1)).symm.trans heq

/-! ### Maximum and minimum principles for consecutive gaps (`rem:max`, `rem:generalF`) -/

/-- Maximum principle for $s$-equilibria ($s > 0$): if some gap $g_n$ has maximal length among all
consecutive gaps, then all consecutive gaps are equal. -/
theorem gapSeq_eq_of_isMax {s : ℝ} {X : Set ℝ} {a : ℤ → ℝ}
    (hs : 0 < s) (hX : IsSEquilibrium s X) (ha : IsIncreasingEnumeration X a)
    {n : ℤ} (hmax : ∀ j : ℤ, gapSeq a j ≤ gapSeq a n) :
    ∀ j : ℤ, gapSeq a j = gapSeq a n := by
  have hsum_neg : Summable fun j : ℤ ↦ gapConductance s a n j * (gapSeq a n - gapSeq a j) := by
    refine (summable_gapConductance_mul_sub hX ha n).neg.congr fun j ↦ ?_
    ring
  have hnonneg : ∀ j : ℤ, 0 ≤ gapConductance s a n j * (gapSeq a n - gapSeq a j) := fun j ↦
    mul_nonneg (gapConductance_nonneg hs.le ha.strictMono n j) (sub_nonneg.mpr (hmax j))
  have htsum_zero : (∑' j : ℤ, gapConductance s a n j * (gapSeq a n - gapSeq a j)) = 0 := by
    have hcongr : (fun j : ℤ ↦ gapConductance s a n j * (gapSeq a n - gapSeq a j)) =
        fun j : ℤ ↦ -(gapConductance s a n j * (gapSeq a j - gapSeq a n)) := by
      ext j; ring
    rw [hcongr, tsum_neg, tsum_gapConductance_mul_sub_eq_zero hX ha n, neg_zero]
  intro j
  by_cases hnj : n = j
  · subst hnj; rfl
  · by_contra hne
    have hlt : gapSeq a j < gapSeq a n := lt_of_le_of_ne (hmax j) hne
    have hpos := hsum_neg.tsum_pos hnonneg j
      (mul_pos (gapConductance_pos_of_ne hs ha.strictMono hnj) (sub_pos.mpr hlt))
    linarith

/-- Minimum principle for $s$-equilibria ($s > 0$): if some gap $g_n$ has minimal length among all
consecutive gaps, then all consecutive gaps are equal. -/
theorem gapSeq_eq_of_isMin {s : ℝ} {X : Set ℝ} {a : ℤ → ℝ}
    (hs : 0 < s) (hX : IsSEquilibrium s X) (ha : IsIncreasingEnumeration X a)
    {n : ℤ} (hmin : ∀ j : ℤ, gapSeq a n ≤ gapSeq a j) :
    ∀ j : ℤ, gapSeq a j = gapSeq a n := by
  have hsum := summable_gapConductance_mul_sub hX ha n
  have hnonneg : ∀ j : ℤ, 0 ≤ gapConductance s a n j * (gapSeq a j - gapSeq a n) := fun j ↦
    mul_nonneg (gapConductance_nonneg hs.le ha.strictMono n j) (sub_nonneg.mpr (hmin j))
  have htsum_zero := tsum_gapConductance_mul_sub_eq_zero hX ha n
  intro j
  by_cases hnj : n = j
  · subst hnj; rfl
  · by_contra hne
    have hgt : gapSeq a n < gapSeq a j := lt_of_le_of_ne (hmin j) (Ne.symm hne)
    have hpos := hsum.tsum_pos hnonneg j
      (mul_pos (gapConductance_pos_of_ne hs ha.strictMono hnj) (sub_pos.mpr hgt))
    linarith

/-- Divided-difference conductance associated with a general force law $F : \mathbb{R} \to
\mathbb{R}$ on $(0, \infty)$: $c_F(n, j) = (F(D) - F(D')) / (D' - D)$ when $D \ne D'$, $1$ when
$n \ne j$ and $D = D'$, and $0$ when $n = j$. -/
noncomputable def generalForceConductance (F : ℝ → ℝ) (a : ℤ → ℝ) (n j : ℤ) : ℝ :=
  if n = j then 0
  else
    let D := |a j - a n|
    let D' := |a (j + 1) - a (n + 1)|
    if D = D' then 1 else (F D - F D') / (D' - D)

/-- Unfolding characterization of `generalForceConductance`. -/
theorem generalForceConductance_def (F : ℝ → ℝ) (a : ℤ → ℝ) (n j : ℤ) :
    generalForceConductance F a n j =
      if n = j then 0
      else
        let D := |a j - a n|
        let D' := |a (j + 1) - a (n + 1)|
        if D = D' then 1 else (F D - F D') / (D' - D) :=
  rfl

@[simp, grind =]
theorem generalForceConductance_self (F : ℝ → ℝ) (a : ℤ → ℝ) (n : ℤ) :
    generalForceConductance F a n n = 0 := by
  simp [generalForceConductance_def]

/-- Symmetry $c_F(n, j) = c_F(j, n)$ of `generalForceConductance`. -/
theorem generalForceConductance_symm (F : ℝ → ℝ) (a : ℤ → ℝ) (n j : ℤ) :
    generalForceConductance F a n j = generalForceConductance F a j n := by
  by_cases hnj : n = j
  · subst hnj; rfl
  · have hjn : j ≠ n := Ne.symm hnj
    simp only [generalForceConductance_def, ite_eq_right hnj, ite_eq_right hjn]
    rw [abs_sub_comm (a j) (a n), abs_sub_comm (a (j + 1)) (a (n + 1))]

/-- Positivity of `generalForceConductance` off the diagonal for any strictly decreasing force law
on $(0, \infty)$. -/
theorem generalForceConductance_pos_of_ne {F : ℝ → ℝ} {a : ℤ → ℝ}
    (hF : StrictAntiOn F (Set.Ioi 0)) (ha : StrictMono a) {n j : ℤ} (hnj : n ≠ j) :
    0 < generalForceConductance F a n j := by
  rw [generalForceConductance_def, ite_eq_right hnj]
  dsimp only
  have hD_pos : 0 < |a j - a n| := abs_pos.mpr (sub_ne_zero.mpr (ha.injective.ne hnj.symm))
  have hnj1 : n + 1 ≠ j + 1 := by omega
  have hD'_pos : 0 < |a (j + 1) - a (n + 1)| :=
    abs_pos.mpr (sub_ne_zero.mpr (ha.injective.ne hnj1.symm))
  split_ifs with hDD'
  · exact zero_lt_one
  · rcases lt_or_gt_of_ne hDD' with hlt | hgt
    · exact div_pos (sub_pos.mpr (hF hD_pos hD'_pos hlt)) (sub_pos.mpr hlt)
    · exact div_pos_of_neg_of_neg (sub_neg.mpr (hF hD'_pos hD_pos hgt)) (sub_neg.mpr hgt)

/-- Nonnegativity of `generalForceConductance` for any strictly decreasing force law on
$(0, \infty)$. -/
theorem generalForceConductance_nonneg {F : ℝ → ℝ} {a : ℤ → ℝ}
    (hF : StrictAntiOn F (Set.Ioi 0)) (ha : StrictMono a) (n j : ℤ) :
    0 ≤ generalForceConductance F a n j := by
  by_cases hnj : n = j
  · subst hnj; simp
  · exact (generalForceConductance_pos_of_ne hF ha hnj).le

private lemma generalForceConductance_mul_sub_eq {F : ℝ → ℝ} {a : ℤ → ℝ} (ha : StrictMono a)
    (n j : ℤ) :
    generalForceConductance F a n j * (gapSeq a j - gapSeq a n) =
      (if j = n then 0 else Real.sign (a j - a n) * F |a j - a n|) -
        (if j = n then 0 else Real.sign (a (j + 1) - a (n + 1)) * F |a (j + 1) - a (n + 1)|) := by
  by_cases hjn : j = n
  · subst hjn; simp
  · have hnj : n ≠ j := Ne.symm hjn
    rw [ite_eq_right hjn, ite_eq_right hjn, generalForceConductance_def, ite_eq_right hnj]
    dsimp only
    set D := |a j - a n|
    set D' := |a (j + 1) - a (n + 1)|
    rcases lt_or_gt_of_ne hjn with hlt | hgt
    · have hlt1 : j + 1 < n + 1 := by omega
      have hD_eq : D = a n - a j := by
        dsimp [D]; rw [abs_sub_comm, abs_of_pos (sub_pos.mpr (ha hlt))]
      have hD'_eq : D' = a (n + 1) - a (j + 1) := by
        dsimp [D']; rw [abs_sub_comm, abs_of_pos (sub_pos.mpr (ha hlt1))]
      have hg_diff : gapSeq a j - gapSeq a n = D - D' := by
        rw [gapSeq_apply, gapSeq_apply, hD_eq, hD'_eq]; ring
      rw [Real.sign_of_neg (sub_neg.mpr (ha hlt)), Real.sign_of_neg (sub_neg.mpr (ha hlt1)),
        hg_diff]
      split_ifs with hDD'
      · rw [hDD']; ring
      · have hne : D' - D ≠ 0 := sub_ne_zero.mpr (Ne.symm hDD')
        field_simp [hne]; ring
    · have hgt1 : n + 1 < j + 1 := by omega
      have hD_eq : D = a j - a n := abs_of_pos (sub_pos.mpr (ha hgt))
      have hD'_eq : D' = a (j + 1) - a (n + 1) := abs_of_pos (sub_pos.mpr (ha hgt1))
      have hg_diff : gapSeq a j - gapSeq a n = D' - D := by
        rw [gapSeq_apply, gapSeq_apply, hD_eq, hD'_eq]; ring
      rw [Real.sign_of_pos (sub_pos.mpr (ha hgt)), Real.sign_of_pos (sub_pos.mpr (ha hgt1)),
        hg_diff]
      split_ifs with hDD'
      · rw [hDD']; ring
      · have hne : D' - D ≠ 0 := sub_ne_zero.mpr (Ne.symm hDD')
        field_simp [hne]

private lemma summable_int_generalForce_signed {F : ℝ → ℝ} {a : ℤ → ℝ} (ha : StrictMono a)
    (hsumL : ∀ m : ℤ, Summable fun i : {i : ℤ // i < m} ↦ F (a m - a i.1))
    (hsumR : ∀ m : ℤ, Summable fun i : {i : ℤ // m < i} ↦ F (a i.1 - a m))
    (heqLR : ∀ m : ℤ, (∑' i : {i : ℤ // i < m}, F (a m - a i.1)) =
      ∑' i : {i : ℤ // m < i}, F (a i.1 - a m))
    (m : ℤ) :
    Summable (fun i : ℤ ↦ if i = m then 0 else Real.sign (a i - a m) * F |a i - a m|) ∧
      (∑' i : ℤ, if i = m then 0 else Real.sign (a i - a m) * F |a i - a m|) = 0 := by
  let ψsum : ({i : ℤ // i < m} ⊕ {i : ℤ // m < i}) → ℝ :=
    fun x ↦ Real.sign (a (neEquivLtSumGt m x).1 - a m) * F |a (neEquivLtSumGt m x).1 - a m|
  have hL : Summable (ψsum ∘ Sum.inl) := by
    refine (hsumL m).neg.congr fun i ↦ ?_
    change -(F (a m - a i.1)) = Real.sign (a i.1 - a m) * F |a i.1 - a m|
    have hlt := ha i.2
    rw [Real.sign_of_neg (sub_neg.mpr hlt), abs_sub_comm, abs_of_pos (sub_pos.mpr hlt),
      neg_one_mul]
  have hR : Summable (ψsum ∘ Sum.inr) := by
    refine (hsumR m).congr fun i ↦ ?_
    change F (a i.1 - a m) = Real.sign (a i.1 - a m) * F |a i.1 - a m|
    have hgt := ha i.2
    rw [Real.sign_of_pos (sub_pos.mpr hgt), abs_of_pos (sub_pos.mpr hgt), one_mul]
  have hne_sum : Summable fun j : {j : ℤ // j ≠ m} ↦
      Real.sign (a j.1 - a m) * F |a j.1 - a m| :=
    (neEquivLtSumGt m).summable_iff.mp (Summable.sum ψsum hL hR)
  have hne_tsum : (∑' j : {j : ℤ // j ≠ m},
      Real.sign (a j.1 - a m) * F |a j.1 - a m|) = 0 := by
    rw [← (neEquivLtSumGt m).tsum_eq]
    change ∑' x, ψsum x = 0
    rw [hL.tsum_sum hR]
    have hL_val : (∑' i : {i : ℤ // i < m}, ψsum (.inl i)) =
        -(∑' i : {i : ℤ // i < m}, F (a m - a i.1)) := by
      rw [← tsum_neg]
      refine tsum_congr fun i ↦ ?_
      change Real.sign (a i.1 - a m) * F |a i.1 - a m| = -(F (a m - a i.1))
      have hlt := ha i.2
      rw [Real.sign_of_neg (sub_neg.mpr hlt), abs_sub_comm, abs_of_pos (sub_pos.mpr hlt),
        neg_one_mul]
    have hR_val : (∑' i : {i : ℤ // m < i}, ψsum (.inr i)) =
        ∑' i : {i : ℤ // m < i}, F (a i.1 - a m) := by
      refine tsum_congr fun i ↦ ?_
      change Real.sign (a i.1 - a m) * F |a i.1 - a m| = F (a i.1 - a m)
      have hgt := ha i.2
      rw [Real.sign_of_pos (sub_pos.mpr hgt), abs_of_pos (sub_pos.mpr hgt), one_mul]
    linarith [heqLR m]
  let φ : ℤ → ℝ := fun i ↦ if i = m then 0 else Real.sign (a i - a m) * F |a i - a m|
  let e := notMemSingletonEquivNe m
  have hcompl : Summable fun j : {i : ℤ // i ∉ ({m} : Finset ℤ)} ↦ φ j.1 := by
    refine (e.summable_iff.mpr hne_sum).congr fun j ↦ ?_
    simp [φ, e, ite_eq_right (Finset.notMem_singleton.mp j.2)]
  have hsum : Summable φ := (Finset.summable_compl_iff ({m} : Finset ℤ)).mp hcompl
  refine ⟨hsum, ?_⟩
  rw [← hsum.sum_add_tsum_subtype_compl ({m} : Finset ℤ), Finset.sum_singleton,
    (by simp [φ] : φ m = 0), zero_add, ← hne_tsum, ← e.tsum_eq]
  refine tsum_congr fun j ↦ ?_
  simp [φ, e, ite_eq_right (Finset.notMem_singleton.mp j.2)]

/-- Harmonicity identity $\sum_{j \in \mathbb{Z}} c_F(n, j) (g_j - g_n) = 0$ (with summable series)
for any strictly increasing configuration whose one-sided forces under $F$ are finite and equal at
every particle. -/
theorem summable_and_tsum_generalForceConductance_mul_sub_eq_zero {F : ℝ → ℝ} {a : ℤ → ℝ}
    (ha : StrictMono a)
    (hsumL : ∀ m : ℤ, Summable fun i : {i : ℤ // i < m} ↦ F (a m - a i.1))
    (hsumR : ∀ m : ℤ, Summable fun i : {i : ℤ // m < i} ↦ F (a i.1 - a m))
    (heqLR : ∀ m : ℤ, (∑' i : {i : ℤ // i < m}, F (a m - a i.1)) =
      ∑' i : {i : ℤ // m < i}, F (a i.1 - a m))
    (n : ℤ) :
    Summable (fun j : ℤ ↦ generalForceConductance F a n j * (gapSeq a j - gapSeq a n)) ∧
      (∑' j : ℤ, generalForceConductance F a n j * (gapSeq a j - gapSeq a n)) = 0 := by
  obtain ⟨h₁, hz₁⟩ := summable_int_generalForce_signed ha hsumL hsumR heqLR n
  obtain ⟨h₂_raw, hz₂_raw⟩ := summable_int_generalForce_signed ha hsumL hsumR heqLR (n + 1)
  let ψ : ℤ → ℝ := fun j ↦
    if j = n then 0 else Real.sign (a (j + 1) - a (n + 1)) * F |a (j + 1) - a (n + 1)|
  have hψ_congr : ∀ j : ℤ,
      (if j + 1 = n + 1 then 0
        else Real.sign (a (j + 1) - a (n + 1)) * F |a (j + 1) - a (n + 1)|) = ψ j := fun j ↦ by
    by_cases hjn : j = n
    · subst hjn; simp [ψ]
    · have hjn1 : j + 1 ≠ n + 1 := by omega
      simp [ψ, hjn, hjn1]
  have h₂ : Summable ψ := ((Equiv.addRight (1 : ℤ)).summable_iff.mpr h₂_raw).congr hψ_congr
  have hz₂ : ∑' j : ℤ, ψ j = 0 :=
    (tsum_congr hψ_congr).symm.trans (((Equiv.addRight (1 : ℤ)).tsum_eq _).trans hz₂_raw)
  have hcongr : (fun j : ℤ ↦ generalForceConductance F a n j * (gapSeq a j - gapSeq a n)) =
      fun j : ℤ ↦ (if j = n then 0 else Real.sign (a j - a n) * F |a j - a n|) - ψ j := by
    ext j; exact generalForceConductance_mul_sub_eq ha n j
  refine ⟨hcongr ▸ h₁.sub h₂, ?_⟩
  rw [hcongr, h₁.tsum_sub h₂, hz₁, hz₂, sub_zero]

/-- Maximum principle for general force laws $F : \mathbb{R} \to \mathbb{R}$ strictly decreasing on
$(0, \infty)$ with finite equal one-sided forces: if $g_n$ is maximal among all consecutive gaps,
then all consecutive gaps are equal. -/
theorem gapSeq_eq_of_isMax_generalForce {F : ℝ → ℝ} {a : ℤ → ℝ}
    (hF : StrictAntiOn F (Set.Ioi 0)) (ha : StrictMono a)
    (hsumL : ∀ m : ℤ, Summable fun i : {i : ℤ // i < m} ↦ F (a m - a i.1))
    (hsumR : ∀ m : ℤ, Summable fun i : {i : ℤ // m < i} ↦ F (a i.1 - a m))
    (heqLR : ∀ m : ℤ, (∑' i : {i : ℤ // i < m}, F (a m - a i.1)) =
      ∑' i : {i : ℤ // m < i}, F (a i.1 - a m))
    {n : ℤ} (hmax : ∀ j : ℤ, gapSeq a j ≤ gapSeq a n) :
    ∀ j : ℤ, gapSeq a j = gapSeq a n := by
  obtain ⟨hsum, hzero⟩ :=
    summable_and_tsum_generalForceConductance_mul_sub_eq_zero ha hsumL hsumR heqLR n
  have hsum_neg : Summable fun j : ℤ ↦
      generalForceConductance F a n j * (gapSeq a n - gapSeq a j) := by
    refine hsum.neg.congr fun j ↦ ?_; ring
  have hnonneg : ∀ j : ℤ, 0 ≤ generalForceConductance F a n j * (gapSeq a n - gapSeq a j) :=
    fun j ↦ mul_nonneg (generalForceConductance_nonneg hF ha n j) (sub_nonneg.mpr (hmax j))
  have htsum_zero :
      (∑' j : ℤ, generalForceConductance F a n j * (gapSeq a n - gapSeq a j)) = 0 := by
    have hcongr : (fun j : ℤ ↦ generalForceConductance F a n j * (gapSeq a n - gapSeq a j)) =
        fun j : ℤ ↦ -(generalForceConductance F a n j * (gapSeq a j - gapSeq a n)) := by
      ext j; ring
    rw [hcongr, tsum_neg, hzero, neg_zero]
  intro j
  by_cases hnj : n = j
  · subst hnj; rfl
  · by_contra hne
    have hlt : gapSeq a j < gapSeq a n := lt_of_le_of_ne (hmax j) hne
    have hpos := hsum_neg.tsum_pos hnonneg j
      (mul_pos (generalForceConductance_pos_of_ne hF ha hnj) (sub_pos.mpr hlt))
    linarith

/-- Minimum principle for general force laws $F : \mathbb{R} \to \mathbb{R}$ strictly decreasing on
$(0, \infty)$ with finite equal one-sided forces: if $g_n$ is minimal among all consecutive gaps,
then all consecutive gaps are equal. -/
theorem gapSeq_eq_of_isMin_generalForce {F : ℝ → ℝ} {a : ℤ → ℝ}
    (hF : StrictAntiOn F (Set.Ioi 0)) (ha : StrictMono a)
    (hsumL : ∀ m : ℤ, Summable fun i : {i : ℤ // i < m} ↦ F (a m - a i.1))
    (hsumR : ∀ m : ℤ, Summable fun i : {i : ℤ // m < i} ↦ F (a i.1 - a m))
    (heqLR : ∀ m : ℤ, (∑' i : {i : ℤ // i < m}, F (a m - a i.1)) =
      ∑' i : {i : ℤ // m < i}, F (a i.1 - a m))
    {n : ℤ} (hmin : ∀ j : ℤ, gapSeq a n ≤ gapSeq a j) :
    ∀ j : ℤ, gapSeq a j = gapSeq a n := by
  obtain ⟨hsum, hzero⟩ :=
    summable_and_tsum_generalForceConductance_mul_sub_eq_zero ha hsumL hsumR heqLR n
  have hnonneg : ∀ j : ℤ, 0 ≤ generalForceConductance F a n j * (gapSeq a j - gapSeq a n) :=
    fun j ↦ mul_nonneg (generalForceConductance_nonneg hF ha n j) (sub_nonneg.mpr (hmin j))
  intro j
  by_cases hnj : n = j
  · subst hnj; rfl
  · by_contra hne
    have hgt : gapSeq a n < gapSeq a j := lt_of_le_of_ne (hmin j) (Ne.symm hne)
    have hpos := hsum.tsum_pos hnonneg j
      (mul_pos (generalForceConductance_pos_of_ne hF ha hnj) (sub_pos.mpr hgt))
    linarith

end Papers.arxiv_2610_06944
