module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tolibjon Ismoilov, "Sharp sign uncertainty
   for trigonometric polynomials", arXiv:2606.02299, https://arxiv.org/abs/2606.02299. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_02299.PolynomialReduction

import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Lukács's Theorem on `[0, 1]`

Formalizes Lemma `lem:lukacs-theorem` (Section 5.3.1, lines 1305–1314 of Tolibjon Ismoilov,
*Sharp sign uncertainty for trigonometric polynomials*, `arXiv:2606.02299v1`), characterizing
univariate real polynomials nonnegative on `[0, 1]` in both odd and even degree.

## Main declarations

* `Papers.«arxiv-2606.02299».lukacs_odd`: odd-degree representation `q = X * a^2 + (1 - X) * b^2`.
* `Papers.«arxiv-2606.02299».lukacs_even`: even-degree representation `q = c^2 + X * (1 - X) * d^2`.

## Source correspondence

* Lemma `\ref{lem:lukacs-theorem}` (Section 5.3.1, lines 1305–1314 of `arXiv:2606.02299v1`):
  `lukacs_odd`, `lukacs_even`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2606_02299

open Set Finset Polynomial

private lemma nonneg_on_Icc_of_Ioo_lukacs {g : ℝ[X]}
    (hIoo : ∀ x ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ g.eval x) :
    ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ g.eval x := by
  have hcl : Set.Icc (0 : ℝ) 1 ⊆ closure (Set.Ioo (0 : ℝ) 1) := by rw [closure_Ioo zero_ne_one]
  exact fun x hx ↦ (isClosed_Ici.preimage g.continuous).closure_subset_iff.mpr hIoo (hcl hx)

private lemma lukacs_odd_mul_odd (a₁ b₁ a₂ b₂ : ℝ[X]) :
    (X * a₁ ^ 2 + (1 - X) * b₁ ^ 2) * (X * a₂ ^ 2 + (1 - X) * b₂ ^ 2) =
      (X * a₁ * a₂ - (1 - X) * b₁ * b₂) ^ 2 + X * (1 - X) * (a₁ * b₂ + b₁ * a₂) ^ 2 := by ring

private lemma lukacs_odd_mul_even (a₁ b₁ c₂ d₂ : ℝ[X]) :
    (X * a₁ ^ 2 + (1 - X) * b₁ ^ 2) * (c₂ ^ 2 + X * (1 - X) * d₂ ^ 2) =
      X * (a₁ * c₂ - (1 - X) * b₁ * d₂) ^ 2 + (1 - X) * (b₁ * c₂ + X * a₁ * d₂) ^ 2 := by ring

private lemma lukacs_even_mul_even (c₁ d₁ c₂ d₂ : ℝ[X]) :
    (c₁ ^ 2 + X * (1 - X) * d₁ ^ 2) * (c₂ ^ 2 + X * (1 - X) * d₂ ^ 2) =
      (c₁ * c₂ - X * (1 - X) * d₁ * d₂) ^ 2 + X * (1 - X) * (c₁ * d₂ + d₁ * c₂) ^ 2 := by ring

private lemma lukacs_even_mul_odd (c₁ d₁ a₂ b₂ : ℝ[X]) :
    (c₁ ^ 2 + X * (1 - X) * d₁ ^ 2) * (X * a₂ ^ 2 + (1 - X) * b₂ ^ 2) =
      X * (a₂ * c₁ - (1 - X) * b₂ * d₁) ^ 2 + (1 - X) * (b₂ * c₁ + X * a₂ * d₁) ^ 2 := by ring

private lemma lukacs_odd_even_deg {a₁ b₁ c₂ d₂ : ℝ[X]} {k m : ℕ}
    (ha₁ : a₁.natDegree ≤ k) (hb₁ : b₁.natDegree ≤ k)
    (hc₂ : c₂.natDegree ≤ m) (hd₂ : d₂.natDegree ≤ m - 1) (hm : 1 ≤ m) :
    (a₁ * c₂ - (1 - X) * b₁ * d₂).natDegree ≤ k + m ∧
      (b₁ * c₂ + X * a₁ * d₂).natDegree ≤ k + m := by
  have h1X : (1 - X : ℝ[X]).natDegree ≤ 1 := by compute_degree!
  refine ⟨(natDegree_sub_le _ _).trans (max_le (natDegree_mul_le.trans (by omega)) ?_),
    (natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (by omega)) ?_)⟩
  · exact natDegree_mul_le.trans ((Nat.add_le_add_right natDegree_mul_le _).trans (by omega))
  · exact natDegree_mul_le.trans
      ((Nat.add_le_add_right natDegree_mul_le _).trans (by rw [natDegree_X]; omega))

private lemma lukacs_extract_factor {r : ℝ[X]} {n : ℕ} (hn : 2 ≤ n) (hr_eq : r.natDegree = n)
    (hr_nn : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ r.eval x) :
    (∃ a₁ b₁ r₁ : ℝ[X], r = (X * a₁ ^ 2 + (1 - X) * b₁ ^ 2) * r₁ ∧
      a₁.natDegree = 0 ∧ b₁.natDegree = 0 ∧ r₁.natDegree = n - 1 ∧
      ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ r₁.eval x) ∨
    (∃ c₁ d₁ r₂ : ℝ[X], r = (c₁ ^ 2 + X * (1 - X) * d₁ ^ 2) * r₂ ∧
      c₁.natDegree ≤ 1 ∧ d₁.natDegree = 0 ∧ r₂.natDegree = n - 2 ∧
      ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ r₂.eval x) := by
  have hr0 : r ≠ 0 := fun h0 ↦ by simp [h0] at hr_eq; omega
  let rC : ℂ[X] := r.map (algebraMap ℝ ℂ)
  have hrC_deg : rC.natDegree = n := by
    rw [natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective, hr_eq]
  have hrC0 : rC ≠ 0 := fun h0 ↦ hr0 (Polynomial.map_injective _ (algebraMap ℝ ℂ).injective
    (by simpa [rC] using h0))
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root rC (by
    rw [degree_eq_natDegree hrC0, hrC_deg]
    exact (WithBot.coe_pos.mpr (by omega : 0 < n)).ne')
  by_cases hzim : z.im = 0
  · let α : ℝ := z.re
    have hz_re : (α : ℂ) = z := Complex.ext rfl hzim.symm
    have hrα : r.eval α = 0 := (algebraMap ℝ ℂ).injective (by
      rw [map_zero, ← eval₂_at_apply, ← eval_map]
      change rC.eval ((α : ℝ) : ℂ) = 0
      rw [hz_re]; exact hz)
    obtain ⟨r₁, hr₁⟩ := dvd_iff_isRoot.mpr hrα
    have hr₁_ne : r₁ ≠ 0 := fun h0 ↦ hr0 (by rw [hr₁, h0, mul_zero])
    have hr₁_deg : r₁.natDegree = n - 1 := by
      have : r.natDegree = 1 + r₁.natDegree := by
        rw [hr₁, natDegree_mul (X_sub_C_ne_zero α) hr₁_ne, natDegree_X_sub_C]
      omega
    by_cases hα0 : α ≤ 0
    · left; refine ⟨C (Real.sqrt (1 - α)), C (Real.sqrt (-α)), r₁, ?_, by simp, by simp,
        hr₁_deg, ?_⟩
      · have hlin : X - C α =
            X * C (Real.sqrt (1 - α)) ^ 2 + (1 - X) * C (Real.sqrt (-α)) ^ 2 := by
          rw [← C_pow, ← C_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt (neg_nonneg.mpr hα0),
            map_sub, map_neg, map_one]; ring
        rw [hr₁, hlin]
      · exact nonneg_on_Icc_of_Ioo_lukacs fun x hx ↦ nonneg_of_mul_nonneg_right
          (by simpa [hr₁] using hr_nn x ⟨hx.1.le, hx.2.le⟩) (by linarith [hx.1])
    · push Not at hα0
      by_cases hα1 : 1 ≤ α
      · left; refine ⟨C (Real.sqrt (α - 1)), C (Real.sqrt α), -r₁, ?_, by simp, by simp,
          by rwa [natDegree_neg], ?_⟩
        · have hlin : C α - X =
              X * C (Real.sqrt (α - 1)) ^ 2 + (1 - X) * C (Real.sqrt α) ^ 2 := by
            rw [← C_pow, ← C_pow, Real.sq_sqrt (sub_nonneg.mpr hα1),
              Real.sq_sqrt hα0.le, map_sub, map_one]; ring
          rw [← hlin, hr₁]; ring
        · exact nonneg_on_Icc_of_Ioo_lukacs fun x hx ↦ by
            have hnn := hr_nn x ⟨hx.1.le, hx.2.le⟩
            rw [hr₁, eval_mul, eval_sub, eval_X, eval_C] at hnn
            have hrew : (x - α) * r₁.eval x = (α - x) * (-r₁).eval x := by simp; ring
            rw [hrew] at hnn; exact nonneg_of_mul_nonneg_right hnn (by linarith [hx.2])
      · push Not at hα1; right
        have heven_α := even_rootMultiplicity_of_nonneg_on_Ioo hr0
          (fun x hx ↦ hr_nn x ⟨hx.1.le, hx.2.le⟩) ⟨hα0, hα1⟩
        have hpos_α := (rootMultiplicity_pos hr0).mpr hrα
        obtain ⟨k, hk⟩ := heven_α
        obtain ⟨r₂, hr₂⟩ := (pow_dvd_pow (X - C α) (by omega : 2 ≤ r.rootMultiplicity α)).trans
          (pow_rootMultiplicity_dvd r α)
        have hr₂_ne : r₂ ≠ 0 := fun h0 ↦ hr0 (by rw [hr₂, h0, mul_zero])
        have hsq_deg : ((X - C α) ^ 2 : ℝ[X]).natDegree = 2 := by
          rw [natDegree_pow, natDegree_X_sub_C]
        have hr₂_deg : r₂.natDegree = n - 2 := by
          have : r.natDegree = 2 + r₂.natDegree := by
            rw [hr₂, natDegree_mul ((monic_X_sub_C α).pow 2).ne_zero hr₂_ne, hsq_deg]
          omega
        have hr₂_nn : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ r₂.eval x :=
          nonneg_on_Icc_of_Ioo_lukacs fun x hx ↦ by
            by_cases hxa : x = α
            · rw [hxa]; by_contra hneg; push Not at hneg
              obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp
                (r₂.continuous.continuousAt (x := α)) (-r₂.eval α / 2) (by linarith)
              let y : ℝ := min ((α + 1) / 2) (α + δ / 2)
              have hy_gt : α < y := lt_min (by linarith) (by linarith)
              have hy_lt : y < 1 := (min_le_left _ _).trans_lt (by linarith)
              have hval := hδ (by
                rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hy_gt)]
                have : y ≤ α + δ / 2 := min_le_right _ _; linarith)
              rw [Real.dist_eq] at hval
              have hry_neg : r₂.eval y < 0 := by linarith [le_abs_self (r₂.eval y - r₂.eval α)]
              have hr_neg : r.eval y < 0 := by
                rw [hr₂, eval_mul, eval_pow, eval_sub, eval_X, eval_C]
                exact mul_neg_of_pos_of_neg (sq_pos_of_ne_zero (sub_ne_zero.mpr hy_gt.ne')) hry_neg
              linarith [hr_nn y ⟨(hα0.trans hy_gt).le, hy_lt.le⟩]
            · have hnn := hr_nn x ⟨hx.1.le, hx.2.le⟩
              rw [hr₂, eval_mul, eval_pow, eval_sub, eval_X, eval_C] at hnn
              exact nonneg_of_mul_nonneg_right hnn (sq_pos_of_ne_zero (sub_ne_zero.mpr hxa))
        refine ⟨X - C α, 0, r₂, ?_, by compute_degree!, by simp, hr₂_deg, hr₂_nn⟩
        rw [hr₂]; ring
  · right
    let α : ℝ := z.re
    let β : ℝ := z.im
    let f : ℝ[X] := (X - C α) ^ 2 + C (β ^ 2)
    have hf_mon : f.Monic := ((monic_X_sub_C α).pow 2).add_of_left
      (by rw [degree_pow, degree_X_sub_C]; exact degree_C_le.trans_lt (by decide))
    have hf_deg : f.natDegree = 2 := by
      have h1 : ((X - C α) ^ 2 : ℝ[X]).natDegree = 2 := by rw [natDegree_pow, natDegree_X_sub_C]
      rw [natDegree_add_eq_left_of_natDegree_lt (by rw [h1, natDegree_C]; decide), h1]
    have hz_conj : rC.eval (starRingEnd ℂ z) = 0 := by
      have h1 : aeval (starRingEnd ℂ z) r = starRingEnd ℂ (aeval z r) := aeval_conj r z
      have h2 : aeval z r = 0 := by rwa [aeval_def, ← eval_map]
      dsimp [rC]; rw [eval_map, ← aeval_def, h1, h2, map_zero]
    have hne_conj : z ≠ starRingEnd ℂ z := fun h ↦ hzim (by
      have him := congrArg Complex.im h; simp at him; linarith)
    have hfC_eq : f.map (algebraMap ℝ ℂ) = (X - C z) * (X - C (starRingEnd ℂ z)) := by
      have hsum : (algebraMap ℝ ℂ) α + (algebraMap ℝ ℂ) α = z + starRingEnd ℂ z := by
        apply Complex.ext <;> simp [α]
      have hprod : (algebraMap ℝ ℂ) (α ^ 2 + β ^ 2) = z * starRingEnd ℂ z := by
        rw [Complex.coe_algebraMap]
        apply Complex.ext
        · simp [α, β, pow_two, Complex.mul_re]
        · simp [α, β, pow_two, Complex.mul_im]; ring
      simp only [f, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_sub,
        Polynomial.map_X, Polynomial.map_C]
      have hlin1 : (X - C ((algebraMap ℝ ℂ) α)) ^ 2 + C ((algebraMap ℝ ℂ) (β ^ 2)) =
          X ^ 2 - C ((algebraMap ℝ ℂ) α + (algebraMap ℝ ℂ) α) * X +
            C ((algebraMap ℝ ℂ) (α ^ 2 + β ^ 2)) := by
        simp only [map_add, map_pow]; ring
      rw [hlin1, hsum, hprod, map_add, map_mul]; ring
    have hdvdC : f.map (algebraMap ℝ ℂ) ∣ rC := by
      rw [hfC_eq]
      exact (isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr hne_conj).isUnit).mul_dvd
        (dvd_iff_isRoot.mpr hz) (dvd_iff_isRoot.mpr hz_conj)
    have hmod0 : r %ₘ f = 0 := Polynomial.map_injective (algebraMap ℝ ℂ) (algebraMap ℝ ℂ).injective
      (by rw [Polynomial.map_modByMonic (algebraMap ℝ ℂ) hf_mon, Polynomial.map_zero]
          exact (Polynomial.modByMonic_eq_zero_iff_dvd (hf_mon.map (algebraMap ℝ ℂ))).mpr hdvdC)
    obtain ⟨r₂, hr₂⟩ := (Polynomial.modByMonic_eq_zero_iff_dvd hf_mon).mp hmod0
    have hr₂_ne : r₂ ≠ 0 := fun h0 ↦ hr0 (by rw [hr₂, h0, mul_zero])
    have hr₂_deg : r₂.natDegree = n - 2 := by
      have : r.natDegree = 2 + r₂.natDegree := by
        rw [hr₂, natDegree_mul hf_mon.ne_zero hr₂_ne, hf_deg]
      omega
    have hf_pos : ∀ x : ℝ, 0 < f.eval x := fun x ↦ by
      simp only [f, eval_add, eval_pow, eval_sub, eval_X, eval_C]
      have := sq_pos_of_ne_zero hzim; nlinarith [sq_nonneg (x - α)]
    let w : ℝ := Real.sqrt (α ^ 2 + β ^ 2)
    let s : ℝ := Real.sqrt ((α - 1) ^ 2 + β ^ 2)
    let v : ℝ := -(w + s)
    have hw_sq : w ^ 2 = α ^ 2 + β ^ 2 := Real.sq_sqrt (by positivity)
    have hs_sq : s ^ 2 = (α - 1) ^ 2 + β ^ 2 := Real.sq_sqrt (by positivity)
    have hv_gt_one : 1 < v ^ 2 := by
      have hws_nonneg : 0 ≤ w * s := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      have hws_sq : (β ^ 2 - α * (α - 1)) ^ 2 ≤ (w * s) ^ 2 := by
        rw [mul_pow, hw_sq, hs_sq]; nlinarith [sq_nonneg (β * (2 * α - 1))]
      have hws_ge : β ^ 2 - α * (α - 1) ≤ w * s := by nlinarith
      have := sq_pos_of_ne_zero hzim; dsimp [v]; nlinarith [hw_sq, hs_sq]
    let u : ℝ := Real.sqrt (v ^ 2 - 1)
    have hu_sq : u ^ 2 = v ^ 2 - 1 := Real.sq_sqrt (by linarith)
    refine ⟨C v * X + C w, C u, r₂, ?_, by compute_degree!, by simp, hr₂_deg,
      fun x hx ↦ nonneg_of_mul_nonneg_right (by simpa [hr₂] using hr_nn x hx) (hf_pos x)⟩
    have hv_eq : v ^ 2 - u ^ 2 = 1 := by linarith
    have h2vw : 2 * v * w + u ^ 2 = -2 * α := by dsimp [v]; linarith
    have hpoly_eq : (C v * X + C w) ^ 2 + X * (1 - X) * C u ^ 2 =
        C (v ^ 2 - u ^ 2) * X ^ 2 + C (2 * v * w + u ^ 2) * X + C (w ^ 2) := by
      simp only [map_sub, map_add, map_mul, map_pow, map_ofNat]; ring
    have hf_eq : f = C 1 * X ^ 2 + C (-2 * α) * X + C (α ^ 2 + β ^ 2) := by
      dsimp only [f]
      simp only [map_add, map_mul, map_pow, map_neg, map_ofNat, C_1]; ring
    rw [hr₂]; congr 1
    rw [hpoly_eq, hf_eq, hv_eq, h2vw, hw_sq]

private lemma lukacs_combined :
    ∀ (m : ℕ) (q : ℝ[X]),
      (q.natDegree ≤ 2 * m + 1 → (∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ q.eval x) →
        ∃ a b : ℝ[X], q = X * a ^ 2 + (1 - X) * b ^ 2 ∧ a.natDegree ≤ m ∧ b.natDegree ≤ m) ∧
      (q.natDegree ≤ 2 * m → (∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ q.eval x) →
        ∃ c d : ℝ[X], q = c ^ 2 + X * (1 - X) * d ^ 2 ∧
          c.natDegree ≤ m ∧ (m = 0 → d = 0) ∧ d.natDegree ≤ m - 1) := by
  have h1X_deg : (1 - X : ℝ[X]).natDegree ≤ 1 := by compute_degree!
  have hX1X_deg : (X * (1 - X) : ℝ[X]).natDegree ≤ 2 :=
    natDegree_mul_le.trans (by rw [natDegree_X]; omega)
  intro m; induction m with
  | zero =>
    intro q
    refine ⟨fun hdeg hq ↦ ?_, fun hdeg hq ↦ ?_⟩
    · refine ⟨C (Real.sqrt (q.eval 1)), C (Real.sqrt (q.eval 0)), ?_, by simp, by simp⟩
      rw [← C_pow, ← C_pow, Real.sq_sqrt (hq 1 ⟨zero_le_one, le_rfl⟩),
        Real.sq_sqrt (hq 0 ⟨le_rfl, zero_le_one⟩)]
      have hev0 : q.eval 0 = q.coeff 0 := by
        rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg), Finset.sum_range_succ,
          Finset.sum_range_one]
        simp
      have hev1 : q.eval 1 = q.coeff 0 + q.coeff 1 := by
        rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg), Finset.sum_range_succ,
          Finset.sum_range_one]
        simp
      have hdeg_rhs : (X * C (q.eval 1) + (1 - X) * C (q.eval 0)).natDegree ≤ 1 := by
        compute_degree!
      ext i; rcases i with _ | _ | i
      · simp [hev0]
      · simp [hev0, hev1, coeff_one]
      · rw [coeff_eq_zero_of_natDegree_lt (by omega : q.natDegree < i + 2),
          coeff_eq_zero_of_natDegree_lt (by omega :
            (X * C (q.eval 1) + (1 - X) * C (q.eval 0)).natDegree < i + 2)]
    · have hconst := Polynomial.eq_C_of_natDegree_eq_zero (p := q) (by omega)
      refine ⟨C (Real.sqrt (q.eval 0)), 0, ?_, by simp, fun _ ↦ rfl, by simp⟩
      rw [← C_pow, Real.sq_sqrt (hq 0 ⟨le_rfl, zero_le_one⟩), hconst]; simp
  | succ m ih =>
    intro q
    have hstep_even : ∀ r : ℝ[X], r.natDegree ≤ 2 * (m + 1) →
        (∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ r.eval x) →
        ∃ c d : ℝ[X], r = c ^ 2 + X * (1 - X) * d ^ 2 ∧
          c.natDegree ≤ m + 1 ∧ (m + 1 = 0 → d = 0) ∧ d.natDegree ≤ m := by
      intro r hr_deg hr_nn
      by_cases hle : r.natDegree ≤ 2 * m + 1
      · obtain ⟨a, b, hr_rep, ha, hb⟩ := (ih r).1 hle hr_nn
        refine ⟨X * a - (1 - X) * b, a + b, ?_, ?_, fun h ↦ by omega,
          (natDegree_add_le _ _).trans (max_le ha hb)⟩
        · have := lukacs_odd_mul_odd a b 1 1; rw [← hr_rep] at this; simpa using this
        · refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
          · exact natDegree_mul_le.trans (by rw [natDegree_X]; omega)
          · exact natDegree_mul_le.trans (by omega)
      · rcases lukacs_extract_factor (by omega) (by omega : r.natDegree = 2 * (m + 1)) hr_nn with
          ⟨a₁, b₁, r₁, hr_fac, ha₁, hb₁, hr₁_deg, hr₁_nn⟩ |
          ⟨c₁, d₁, r₂, hr_fac, hc₁, hd₁, hr₂_deg, hr₂_nn⟩
        · obtain ⟨a₂, b₂, hr₁_rep, ha₂, hb₂⟩ := (ih r₁).1 (by omega) hr₁_nn
          refine ⟨X * a₁ * a₂ - (1 - X) * b₁ * b₂, a₁ * b₂ + b₁ * a₂, ?_, ?_,
            fun h ↦ by omega, ?_⟩
          · rw [hr_fac, hr₁_rep, lukacs_odd_mul_odd]
          · refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
            · have hXa : (X * a₁).natDegree ≤ 1 :=
                natDegree_mul_le.trans (by rw [natDegree_X]; omega)
              exact natDegree_mul_le.trans (by omega)
            · have hb₁₂ : (b₁ * b₂).natDegree ≤ m := natDegree_mul_le.trans (by omega)
              rw [mul_assoc]; exact natDegree_mul_le.trans (by omega)
          · refine (natDegree_add_le _ _).trans (max_le ?_ ?_) <;>
              exact natDegree_mul_le.trans (by omega)
        · obtain ⟨c₂, d₂, hr₂_rep, hc₂, hd₂0, hd₂⟩ := (ih r₂).2 (by omega) hr₂_nn
          refine ⟨c₁ * c₂ - X * (1 - X) * d₁ * d₂, c₁ * d₂ + d₁ * c₂, ?_, ?_,
            fun h ↦ by omega, ?_⟩
          · rw [hr_fac, hr₂_rep, lukacs_even_mul_even]
          · cases m with
            | zero =>
              rw [hd₂0 rfl, mul_zero, sub_zero]
              exact natDegree_mul_le.trans (by omega)
            | succ m' =>
              refine (natDegree_sub_le _ _).trans (max_le (natDegree_mul_le.trans (by omega)) ?_)
              have hd₁₂ : (d₁ * d₂).natDegree ≤ m' := natDegree_mul_le.trans (by omega)
              rw [mul_assoc (X * (1 - X)) d₁ d₂]
              exact natDegree_mul_le.trans (by omega)
          · cases m with
            | zero =>
              rw [hd₂0 rfl, mul_zero, zero_add]
              exact natDegree_mul_le.trans (by omega)
            | succ m' =>
              refine (natDegree_add_le _ _).trans (max_le
                (natDegree_mul_le.trans (by omega)) (natDegree_mul_le.trans (by omega)))
    refine ⟨fun hdeg hq ↦ ?_, hstep_even q⟩
    by_cases hle : q.natDegree ≤ 2 * (m + 1)
    · obtain ⟨c, d, hq_rep, hc, _, hd⟩ := hstep_even q hle hq
      have hdeg_pair := lukacs_odd_even_deg (a₁ := 1) (b₁ := 1) (k := 0) (m := m + 1)
        (by simp) (by simp) hc hd (by omega)
      refine ⟨1 * c - (1 - X) * 1 * d, 1 * c + X * 1 * d, ?_,
        by simpa only [zero_add] using hdeg_pair.1, by simpa only [zero_add] using hdeg_pair.2⟩
      have := lukacs_odd_mul_even 1 1 c d; rw [← hq_rep] at this; simpa using this
    · rcases lukacs_extract_factor (by omega) (by omega : q.natDegree = 2 * (m + 1) + 1) hq with
        ⟨a₁, b₁, q₁, hq_fac, ha₁, hb₁, hq₁_deg, hq₁_nn⟩ |
        ⟨c₁, d₁, q₂, hq_fac, hc₁, hd₁, hq₂_deg, hq₂_nn⟩
      · obtain ⟨c₂, d₂, hq₁_rep, hc₂, _, hd₂⟩ := hstep_even q₁ (by omega) hq₁_nn
        have hdeg_pair := lukacs_odd_even_deg (a₁ := a₁) (b₁ := b₁) (c₂ := c₂) (d₂ := d₂)
          (k := 0) (m := m + 1) (by omega) (by omega) hc₂ hd₂ (by omega)
        refine ⟨a₁ * c₂ - (1 - X) * b₁ * d₂, b₁ * c₂ + X * a₁ * d₂, ?_,
          by simpa only [zero_add] using hdeg_pair.1, by simpa only [zero_add] using hdeg_pair.2⟩
        rw [hq_fac, hq₁_rep, lukacs_odd_mul_even]
      · obtain ⟨a₂, b₂, hq₂_rep, ha₂, hb₂⟩ := (ih q₂).1 (by omega) hq₂_nn
        have hdeg_pair := lukacs_odd_even_deg (a₁ := a₂) (b₁ := b₂) (c₂ := c₁) (d₂ := d₁)
          (k := m) (m := 1) ha₂ hb₂ hc₁ (by omega) (by omega)
        refine ⟨a₂ * c₁ - (1 - X) * b₂ * d₁, b₂ * c₁ + X * a₂ * d₁, ?_, hdeg_pair.1, hdeg_pair.2⟩
        rw [hq_fac, hq₂_rep, lukacs_even_mul_odd]

/-- **Theorem of Lukács, odd degree** (`lem:lukacs-theorem`). -/
theorem lukacs_odd {q : ℝ[X]} (hk : Odd q.natDegree) (hq : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ q.eval x) :
    ∃ a b : ℝ[X], q = X * a ^ 2 + (1 - X) * b ^ 2 ∧
      (X * a ^ 2).natDegree ≤ q.natDegree ∧ ((1 - X) * b ^ 2).natDegree ≤ q.natDegree := by
  obtain ⟨m, hm⟩ := hk
  obtain ⟨a, b, hrep, ha, hb⟩ := (lukacs_combined m q).1 (by omega) hq
  have h1X : (1 - X : ℝ[X]).natDegree ≤ 1 := by compute_degree!
  have ha2 : (a ^ 2).natDegree ≤ 2 * m := natDegree_pow_le.trans (by omega)
  have hb2 : (b ^ 2).natDegree ≤ 2 * m := natDegree_pow_le.trans (by omega)
  have hdeg_a : (X * a ^ 2).natDegree ≤ q.natDegree :=
    natDegree_mul_le.trans (by rw [natDegree_X]; omega)
  have hdeg_b : ((1 - X) * b ^ 2).natDegree ≤ q.natDegree :=
    natDegree_mul_le.trans (by omega)
  exact ⟨a, b, hrep, hdeg_a, hdeg_b⟩

/-- **Theorem of Lukács, even degree** (`lem:lukacs-theorem`). -/
theorem lukacs_even {q : ℝ[X]} (hk : Even q.natDegree)
    (hq : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ q.eval x) :
    ∃ c d : ℝ[X], q = c ^ 2 + X * (1 - X) * d ^ 2 ∧
      (c ^ 2).natDegree ≤ q.natDegree ∧ (X * (1 - X) * d ^ 2).natDegree ≤ q.natDegree := by
  obtain ⟨m, hm⟩ := hk
  obtain ⟨c, d, hrep, hc, hd0, hd⟩ := (lukacs_combined m q).2 (by omega) hq
  have hc2 : (c ^ 2).natDegree ≤ 2 * m := natDegree_pow_le.trans (by omega)
  refine ⟨c, d, hrep, by omega, ?_⟩
  cases m with
  | zero => simp [hd0 rfl]
  | succ m' =>
    have h1X : (1 - X : ℝ[X]).natDegree ≤ 1 := by compute_degree!
    have hd2 : (d ^ 2).natDegree ≤ 2 * m' := natDegree_pow_le.trans (by omega)
    exact natDegree_mul_le.trans ((Nat.add_le_add_right natDegree_mul_le _).trans
      (by rw [natDegree_X]; omega))

end Papers.arxiv_2606_02299
