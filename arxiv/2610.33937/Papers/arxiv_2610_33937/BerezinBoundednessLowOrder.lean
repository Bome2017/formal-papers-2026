module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Borichev, Gérard Fantolini,
   El-Hassan Youssfi, "Berezin Transform Commutators", arXiv:2610.33937,
   https://arxiv.org/abs/2610.33937. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_33937.BerezinBoundedness
public import Papers.arxiv_2610_33937.FockSeries

import PaperLib.Analysis.SpecialFunctions.StirlingGamma
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.Gamma
import Papers.arxiv_2610_33937.Compactness
import TauCeti.MeasureTheory.Integral.PolarCoord

/-!
# Low-Order Boundedness of the Berezin Transform (`0 < m < 2`)

Extends $L^2(\mathbb C, dA)$ boundedness of $\mathcal B_{m,\alpha}$ and
$[\mathcal B_{m,\alpha}, \mathcal B_{m,\beta}]$ from $m \ge 2$ (`BerezinBoundedness.lean`) to all
$m > 0$ via polar Parseval and a Stirling Schur test when $0 < m < 2$.

## Main declarations

- `berezinTransformCLMOfPos`, `coeFn_berezinTransformCLMOfPos`, `norm_berezinTransformCLMOfPos_le`
- `berezinCommutatorOfPos`, `berezinCommutatorOfPos_def`, `berezinCommutatorOfPos_two_eq_zero`
- `berezinTransformCLMOfPos_eq_berezinTransformCLM`, `berezinCommutatorOfPos_eq_berezinCommutator`

## Source correspondence

From `BFY2-l.tex` (`arXiv:2610.33937`), Prop. 4.1 (`bdd:Ber`),
extended to `0 < m < 2` for Thms. 1.2 (`thm:main2`) and 6.1 (`thm:finite-rank`).
-/

namespace Papers.arxiv_2610_33937

noncomputable section

open scoped Topology ENNReal NNReal Real ComplexConjugate
open Filter Function MeasureTheory Set

/-! ### 1. Elementary Calculus and Uniform Stirling-Type Series Bounds -/

private lemma div_sub_one_sub_log_ge_sq_div_four {s : ℝ} (hs : 0 < s) (hs2 : s ≤ 2) :
    (s - 1) ^ 2 / 4 ≤ s - 1 - Real.log s := by
  let g : ℝ → ℝ := fun x ↦ x - 1 - Real.log x - (x - 1) ^ 2 / 4
  have hd : ∀ x ≠ 0, HasDerivAt g ((x - 1) * (2 - x) / (2 * x)) x := fun x hx ↦
    ((((hasDerivAt_id' x).sub_const 1).sub (Real.hasDerivAt_log hx)).sub
      ((((hasDerivAt_id' x).sub_const 1).pow 2).div_const 4)).congr_deriv
      (by norm_num; field_simp [hx]; ring)
  have hc : ContinuousOn g (Ioi 0) := fun x hx ↦
    (((continuousAt_id.sub continuousAt_const).sub (Real.continuousAt_log hx.ne')).sub
      (((continuousAt_id.sub continuousAt_const).pow 2).div_const 4)).continuousWithinAt
  have hg1 : g 1 = 0 := by simp [g]
  suffices 0 ≤ g s by dsimp only [g] at this; linarith
  rcases lt_trichotomy s 1 with hs1 | rfl | hs1
  · obtain ⟨c, hc', heq⟩ := exists_hasDerivAt_eq_slope g _ hs1 (hc.mono fun _ h ↦
      lt_of_lt_of_le hs h.1) (fun x hx ↦ hd x (by linarith [hx.1]))
    have h0 : (c - 1) * (2 - c) / (2 * c) ≤ 0 := div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (by linarith [hc'.2]) (by linarith [hc'.2]))
      (by linarith [hc'.1])
    rw [eq_div_iff (sub_pos.mpr hs1).ne'] at heq; nlinarith [hc'.1, hc'.2]
  · exact hg1.ge
  · obtain ⟨c, hc', heq⟩ := exists_hasDerivAt_eq_slope g _ hs1 (hc.mono fun _ h ↦
      lt_of_lt_of_le zero_lt_one h.1) (fun x hx ↦ hd x (by linarith [hx.1]))
    have h0 : 0 ≤ (c - 1) * (2 - c) / (2 * c) := div_nonneg (mul_nonneg
      (by linarith [hc'.1]) (by linarith [hc'.2])) (by linarith [hc'.1])
    rw [eq_div_iff (sub_pos.mpr hs1).ne'] at heq; nlinarith [hc'.1, hc'.2]

private lemma div_sub_one_sub_log_ge_div_eight {s : ℝ} (hs2 : 2 ≤ s) :
    s / 8 ≤ s - 1 - Real.log s := by
  let h : ℝ → ℝ := fun x ↦ (7 / 8 : ℝ) * x - 1 - Real.log x; rcases eq_or_lt_of_le hs2 with
    rfl | hs2'
  · linarith [Real.log_two_lt_d9]
  · have hd : ∀ x ≠ 0, HasDerivAt h (7 / 8 - x⁻¹) x := fun x hx ↦
      ((((hasDerivAt_id' x).const_mul (7 / 8 : ℝ)).sub_const 1).congr_deriv (by ring)).sub
        (Real.hasDerivAt_log hx)
    obtain ⟨c, hc', heq⟩ := exists_hasDerivAt_eq_slope h _ hs2' (fun x hx ↦
      (((continuousAt_const.mul continuousAt_id).sub continuousAt_const).sub
        (Real.continuousAt_log (by linarith [hx.1]))).continuousWithinAt)
      (fun x hx ↦ hd x (by linarith [hx.1]))
    have hpos : 0 ≤ 7 / 8 - c⁻¹ := by linarith [inv_anti₀ zero_lt_two hc'.1.le]
    rw [eq_div_iff (sub_pos.mpr hs2').ne'] at heq
    have hs0 : 0 ≤ h s := by dsimp only [h] at heq ⊢; nlinarith [Real.log_two_lt_d9]
    dsimp only [h] at hs0; linarith

private lemma exp_neg_mul_rpow_eq {u y : ℝ} (hu : 0 < u) (hy : 0 < y) :
    Real.exp (-y) * (Real.exp 1 * y / u) ^ u = Real.exp (-u * (y / u - 1 - Real.log (y / u))) :=
  by rw [Real.rpow_def_of_pos (by positivity), ← Real.exp_add]; congr 1
     rw [Real.log_div (by positivity) hu.ne', Real.log_mul (Real.exp_pos 1).ne' hy.ne',
       Real.log_exp, Real.log_div hy.ne' hu.ne']; field_simp [hu.ne']; ring

private lemma sum_inv_one_add_sq_le {y : ℝ} (hy : 1 < y) (N : ℕ) :
    ∑ k ∈ Finset.range N, (1 + (k : ℝ) ^ 2 / (8 * y))⁻¹ ≤ 18 * Real.sqrt y := by
  let f : ℕ → ℝ := fun k ↦ (1 + (k : ℝ) ^ 2 / (8 * y))⁻¹; let m := ⌊Real.sqrt y⌋₊
  have hm1 : (1 : ℝ) ≤ m := mod_cast Nat.le_floor (by
    simpa using ((Real.lt_sqrt zero_le_one).mpr (by linarith)).le)
  have hm_le : (m : ℝ) ≤ Real.sqrt y := Nat.floor_le (Real.sqrt_nonneg y)
  have hf1 : ∀ k : ℕ, f k ≤ 1 := fun _ ↦
    inv_le_one_of_one_le₀ (le_add_of_nonneg_right (by positivity))
  rcases le_or_gt N (m + 1) with hN | hN
  · exact ((Finset.sum_le_sum fun k _ ↦ hf1 k).trans_eq (by simp)).trans
      ((Nat.cast_le.mpr hN).trans (by push_cast; linarith))
  · have h1 : ∑ k ∈ Finset.range (m + 1), f k ≤ (m : ℝ) + 1 :=
      (Finset.sum_le_sum fun k _ ↦ hf1 k).trans_eq (by simp)
    have hterm : ∀ i : ℕ, f (m + 1 + i) ≤
        8 * y * (((m + i : ℕ) : ℝ)⁻¹ - ((m + (i + 1) : ℕ) : ℝ)⁻¹) := fun i ↦ by
      have hi0 : (1 : ℝ) ≤ (m + i : ℕ) := by push_cast; linarith
      dsimp only [f]; rw [inv_eq_one_div, inv_eq_one_div, inv_eq_one_div,
        div_sub_div _ _ (by linarith) (by positivity), mul_div_assoc',
        div_le_div_iff₀ (by positivity) (by positivity)]
      push_cast; nlinarith [mul_div_cancel₀ (((m : ℝ) + 1 + i) ^ 2) (by positivity : 8 * y ≠ 0)]
    have h2 : ∑ k ∈ Finset.Ico (m + 1) N, f k ≤ 16 * Real.sqrt y := by
      rw [Finset.sum_Ico_eq_sum_range]
      calc ∑ i ∈ Finset.range (N - (m + 1)), f (m + 1 + i) ≤ 8 * y * ∑ i ∈ Finset.range
            (N - (m + 1)), (((m + i : ℕ) : ℝ)⁻¹ - ((m + (i + 1) : ℕ) : ℝ)⁻¹) :=
            (Finset.sum_le_sum fun i _ ↦ hterm i).trans_eq (Finset.mul_sum _ _ _).symm
        _ ≤ 8 * y * (m : ℝ)⁻¹ := by gcongr; simpa [Nat.add_zero] using (Finset.sum_range_sub'
            (fun j ↦ ((m + j : ℕ) : ℝ)⁻¹) (N - (m + 1))).trans_le (sub_le_self _ (by positivity))
        _ ≤ 16 * Real.sqrt y := (mul_inv_le_iff₀ (by linarith)).mpr <| by
            nlinarith [Nat.lt_floor_add_one (Real.sqrt y),
              Real.mul_self_sqrt (by linarith : 0 ≤ y)]
    rw [← Finset.sum_range_add_sum_Ico f hN.le]; linarith

private lemma exists_uniform_exp_sum_bound {a : ℝ} (ha : 1 < a) : ∃ C_u > 0, ∀ y > 0,
      Summable (fun n : ℕ ↦ Real.exp (-y) * (Real.exp 1 * y / (a * ((n + 1 : ℕ) : ℝ))) ^
          (a * ((n + 1 : ℕ) : ℝ)) * (a * ((n + 1 : ℕ) : ℝ)) ^ (-(1 / 2 : ℝ))) ∧
      ∑' n : ℕ, Real.exp (-y) * (Real.exp 1 * y / (a * ((n + 1 : ℕ) : ℝ))) ^
          (a * ((n + 1 : ℕ) : ℝ)) * (a * ((n + 1 : ℕ) : ℝ)) ^ (-(1 / 2 : ℝ)) ≤ C_u := by
  have ha0 : 0 < a := lt_trans zero_lt_one ha; let T : ℝ → ℕ → ℝ := fun y n ↦ Real.exp (-y) *
    (Real.exp 1 * y / (a * (n : ℝ))) ^ (a * (n : ℝ)) * (a * (n : ℝ)) ^ (-(1 / 2 : ℝ))
  let r₃ := Real.exp (-(a / 16)); have hr₃_lt1 : r₃ < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  let C₁ := 4 / a; let C₂ := max (2 / a) (36 * Real.sqrt 2); let C₃ := 1 / (1 - r₃)
  refine ⟨C₁ + C₂ + C₃, by positivity, fun y hy ↦ ?_⟩
  have hT_eq : ∀ {n : ℕ}, 1 ≤ n → T y n = Real.exp (-(a * (n : ℝ)) * (y / (a * (n : ℝ)) - 1 -
      Real.log (y / (a * (n : ℝ))))) * (a * (n : ℝ)) ^ (-(1 / 2 : ℝ)) := fun {n} hn ↦ by
    dsimp only [T]; rw [exp_neg_mul_rpow_eq (mul_pos ha0 (Nat.cast_pos.mpr hn)) hy]
  have hurpow_le1 : ∀ {n : ℕ}, 1 ≤ n → (a * (n : ℝ)) ^ (-(1 / 2 : ℝ)) ≤ 1 := fun {n} hn ↦
    Real.rpow_le_one_of_one_le_of_nonpos (one_le_mul_of_one_le_of_one_le ha.le
      (by exact_mod_cast hn)) (by norm_num)
  let N₁ := ⌊y / (2 * a)⌋₊; let N₂ := ⌊2 * y / a⌋₊
  have hN₁₂ : N₁ ≤ N₂ := Nat.floor_mono (by rw [div_le_div_iff₀ (by positivity) ha0]; nlinarith)
  have hS₁ : ∑ n ∈ Finset.range N₁, T y (n + 1) ≤ C₁ := by
    have hterm : ∀ n ∈ Finset.range N₁, T y (n + 1) ≤ Real.exp (-(y / 8)) := fun n hn ↦ by
      let u := a * ((n + 1 : ℕ) : ℝ); have hu : 0 < u := by positivity
      have hua : u ≤ y / 2 := (mul_le_mul_of_nonneg_left ((Nat.cast_le.mpr
        (Finset.mem_range.mp hn)).trans (Nat.floor_le (by positivity))) ha0.le).trans_eq
        (by field_simp [ha0.ne'])
      have hmul : y / 8 ≤ u * (y / u - 1 - Real.log (y / u)) := (mul_le_mul_of_nonneg_left
        (div_sub_one_sub_log_ge_div_eight ((le_div_iff₀ hu).mpr (by linarith))) hu.le).trans_eq'
        (by field_simp [hu.ne'])
      rw [hT_eq (by omega : 1 ≤ n + 1)]; exact (mul_le_mul (Real.exp_le_exp.mpr (by linarith))
        (hurpow_le1 (by omega)) (by positivity) (Real.exp_pos _).le).trans_eq (mul_one _)
    calc ∑ n ∈ Finset.range N₁, T y (n + 1) ≤ (N₁ : ℝ) * Real.exp (-(y / 8)) := by
          simpa using Finset.sum_le_sum hterm
      _ ≤ C₁ * ((y / 8) * Real.exp (-(y / 8))) := (mul_le_mul_of_nonneg_right
          (Nat.floor_le (by positivity)) (by positivity)).trans_eq (by dsimp only [C₁]; ring)
      _ ≤ C₁ := mul_le_of_le_one_right (by positivity) <| by
          rw [Real.exp_neg, ← div_eq_mul_inv]
          exact div_le_one_of_le₀ (by linarith [Real.add_one_le_exp (y / 8)]) (by positivity)
  have hS₂ : ∑ n ∈ Finset.Ico N₁ N₂, T y (n + 1) ≤ C₂ := by
    rcases le_or_gt y 1 with hy1 | hy1
    · have hle : ∀ n : ℕ, T y (n + 1) ≤ 1 := fun n ↦ by
        let u := a * ((n + 1 : ℕ) : ℝ); have hpos : 0 < u := by positivity
        rw [hT_eq (by omega : 1 ≤ n + 1)]
        exact (mul_le_mul (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
          (neg_nonpos.mpr hpos.le) (by linarith [Real.log_le_sub_one_of_pos (div_pos hy hpos)])))
          (hurpow_le1 (by omega)) (by positivity) zero_le_one).trans_eq (one_mul _)
      refine ((Finset.sum_le_sum fun n _ ↦ hle n).trans_eq
        (by rw [Finset.sum_const, nsmul_eq_mul, mul_one, Nat.card_Ico])).trans
        (le_max_of_le_left (((Nat.cast_le.mpr (Nat.sub_le N₂ N₁)).trans (Nat.floor_le
          (by positivity))).trans (div_le_div_of_nonneg_right (by linarith) ha0.le)))
    · let q : ℕ → ℝ := fun k ↦ (1 + (k : ℝ) ^ 2 / (8 * y))⁻¹
      let g : ℕ → ℝ := fun n ↦ (1 + |a * ((n + 1 : ℕ) : ℝ) - y| ^ 2 / (8 * y))⁻¹
      have hT_inv : ∀ n ∈ Finset.Ico N₁ N₂,
          T y (n + 1) ≤ Real.sqrt 2 * y ^ (-(1 / 2 : ℝ)) * g n := fun n hn ↦ by
        let u := a * ((n + 1 : ℕ) : ℝ); have hu : 0 < u := by positivity
        have hlo : y / 2 < u := by
          have := ((div_lt_iff₀ (by positivity : 0 < 2 * a)).mp
            (Nat.lt_floor_add_one (y / (2 * a)))).trans_le (mul_le_mul_of_nonneg_right
            (by exact_mod_cast Nat.succ_le_succ (Finset.mem_Ico.mp hn).1 :
              (N₁ : ℝ) + 1 ≤ ((n + 1 : ℕ) : ℝ)) (by positivity)); dsimp only [u] at *; linarith
        have hhi : u ≤ 2 * y := (mul_le_mul_of_nonneg_left ((by exact_mod_cast
          (Finset.mem_Ico.mp hn).2 : ((n + 1 : ℕ) : ℝ) ≤ N₂).trans (Nat.floor_le (by positivity)))
          ha0.le).trans_eq (mul_div_cancel₀ _ ha0.ne')
        have hurpow : u ^ (-(1 / 2 : ℝ)) ≤ Real.sqrt 2 * y ^ (-(1 / 2 : ℝ)) :=
          (Real.rpow_le_rpow_of_nonpos (half_pos hy) hlo.le (by norm_num)).trans_eq (by
            rw [Real.rpow_neg (half_pos hy).le, Real.div_rpow hy.le zero_le_two, inv_div,
              ← Real.sqrt_eq_rpow, div_eq_mul_inv, ← Real.rpow_neg hy.le, mul_comm])
        have hexp_le : |u - y| ^ 2 / (8 * y) ≤ u * (y / u - 1 - Real.log (y / u)) := by
          rw [sq_abs]; refine (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
            (by linarith : 4 * u ≤ 8 * y)).trans ?_
          linarith [mul_le_mul_of_nonneg_left (div_sub_one_sub_log_ge_sq_div_four (s := y / u)
            (by positivity) ((div_le_iff₀ hu).mpr (by linarith))) hu.le,
            show (u - y) ^ 2 / (4 * u) = u * ((y / u - 1) ^ 2 / 4) by field_simp [hu.ne']; ring]
        have hexp_inv : Real.exp (-(u * (y / u - 1 - Real.log (y / u)))) ≤ g n := by
          rw [Real.exp_neg]; exact inv_anti₀ (by positivity) (by
            linarith [hexp_le, Real.add_one_le_exp (u * (y / u - 1 - Real.log (y / u)))])
        rw [hT_eq (by omega : 1 ≤ n + 1), neg_mul]
        exact (mul_le_mul hexp_inv hurpow (by positivity) (by positivity)).trans_eq (by ring)
      have hhalf : ∀ (S : Finset ℕ) (h : ℕ → ℕ) (N : ℕ), Set.InjOn h S →
          (∀ n ∈ S, h n < N ∧ (h n : ℝ) ≤ |a * ((n + 1 : ℕ) : ℝ) - y|) →
          ∑ n ∈ S, g n ≤ 18 * Real.sqrt y := fun S h N hinj hh ↦ calc
        ∑ n ∈ S, g n ≤ ∑ n ∈ S, q (h n) := Finset.sum_le_sum fun n hn ↦ inv_anti₀ (by positivity)
            (add_le_add le_rfl (div_le_div_of_nonneg_right (sq_le_sq' ((neg_nonpos.mpr
              (abs_nonneg _)).trans (Nat.cast_nonneg _)) (hh n hn).2) (by positivity)))
        _ = ∑ k ∈ S.image h, q k := (Finset.sum_image fun _ hx _ hz h' ↦ hinj hx hz h').symm
        _ ≤ ∑ k ∈ Finset.range N, q k := Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.image_subset_iff.mpr fun n hn ↦ Finset.mem_range.mpr (hh n hn).1)
            (fun _ _ _ ↦ by positivity)
        _ ≤ 18 * Real.sqrt y := sum_inv_one_add_sq_le hy1 N
      let m₀ := ⌊y / a⌋₊; have hm₀_le : a * (m₀ : ℝ) ≤ y := (mul_le_mul_of_nonneg_left
        (Nat.floor_le (by positivity)) ha0.le).trans_eq (mul_div_cancel₀ y ha0.ne')
      have hy_lt : y < a * ((m₀ + 1 : ℕ) : ℝ) := by
        simpa [mul_comm] using (div_lt_iff₀ ha0).mp (Nat.lt_floor_add_one (y / a))
      have hP₁ := hhalf ((Finset.Ico N₁ N₂).filter (· + 1 ≤ m₀)) (fun n ↦ m₀ - (n + 1)) (m₀ + 1)
        (fun _ hx _ hz h ↦ by
          have := (Finset.mem_filter.mp hx).2; have := (Finset.mem_filter.mp hz).2
          dsimp only at h; omega) fun n hn ↦ ⟨by have := (Finset.mem_filter.mp hn).2; omega, by
          have hn1 := (Finset.mem_filter.mp hn).2; rw [Nat.cast_sub hn1]
          nlinarith [(show ((n + 1 : ℕ) : ℝ) ≤ m₀ by exact_mod_cast hn1),
            neg_le_abs (a * ((n + 1 : ℕ) : ℝ) - y)]⟩
      have hP₂ := hhalf ((Finset.Ico N₁ N₂).filter (fun n ↦ ¬ n + 1 ≤ m₀))
        (fun n ↦ n + 1 - (m₀ + 1)) (N₂ + 1) (fun _ hx _ hz h ↦ by
          have := (Finset.mem_filter.mp hx).2; have := (Finset.mem_filter.mp hz).2
          dsimp only at h; omega) fun n hn ↦ by
          simp only [Finset.mem_filter, Finset.mem_Ico] at hn; refine ⟨by omega, ?_⟩
          have hn2 : m₀ + 1 ≤ n + 1 := by omega
          rw [Nat.cast_sub hn2]; nlinarith [le_abs_self (a * ((n + 1 : ℕ) : ℝ) - y),
            (show ((m₀ + 1 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) by exact_mod_cast hn2)]
      have h1 : Real.sqrt y * y ^ (-(1 / 2 : ℝ)) = 1 := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add hy]; norm_num
      calc ∑ n ∈ Finset.Ico N₁ N₂, T y (n + 1)
          ≤ Real.sqrt 2 * y ^ (-(1 / 2 : ℝ)) * ∑ n ∈ Finset.Ico N₁ N₂, g n :=
            (Finset.sum_le_sum hT_inv).trans_eq (Finset.mul_sum _ _ _).symm
        _ ≤ Real.sqrt 2 * y ^ (-(1 / 2 : ℝ)) * (36 * Real.sqrt y) := by
            gcongr; rw [← Finset.sum_filter_add_sum_filter_not _ (· + 1 ≤ m₀)]; linarith
        _ ≤ C₂ := (le_max_right _ _).trans_eq' (by
            rw [show Real.sqrt 2 * y ^ (-(1 / 2 : ℝ)) * (36 * Real.sqrt y) =
              36 * Real.sqrt 2 * (Real.sqrt y * y ^ (-(1 / 2 : ℝ))) by ring, h1, mul_one])
  have htail : ∀ k : ℕ, T y (k + N₂ + 1) ≤ r₃ ^ k := fun k ↦ by
    let u := a * ((k + N₂ + 1 : ℕ) : ℝ); have hu : 0 < u := by positivity
    have h2y : 2 * y < u := ((div_lt_iff₀ ha0).mp ((Nat.lt_floor_add_one _).trans_le
      (by exact_mod_cast (by omega : N₂ + 1 ≤ k + N₂ + 1)))).trans_eq (mul_comm _ _)
    have hg := div_sub_one_sub_log_ge_sq_div_four (s := y / u) (by positivity)
      ((div_le_iff₀ hu).mpr (by linarith))
    have : (1 / 16 : ℝ) ≤ (y / u - 1) ^ 2 / 4 := by
      nlinarith [(div_lt_iff₀ hu).mpr (by linarith : y < 1 / 2 * u)]
    rw [hT_eq (by omega : 1 ≤ k + N₂ + 1)]
    exact ((mul_le_mul (by rw [show r₃ ^ (k + N₂ + 1) = Real.exp (-u / 16) by
      dsimp only [r₃, u]; rw [← Real.exp_nat_mul]; congr 1; ring, Real.exp_le_exp]; nlinarith)
      (hurpow_le1 (by omega)) (by positivity) (by positivity)).trans_eq (mul_one _)).trans
      (pow_le_pow_of_le_one (Real.exp_pos _).le hr₃_lt1.le (by omega))
  have hs_r₃ := (hasSum_geometric_of_lt_one (Real.exp_pos _).le hr₃_lt1).summable
  have hs_tail := Summable.of_nonneg_of_le (fun _ ↦ by dsimp only [T]; positivity) htail hs_r₃
  have hs_all : Summable (fun n : ℕ ↦ T y (n + 1)) := (summable_nat_add_iff N₂).mp hs_tail
  refine ⟨hs_all, ?_⟩; change ∑' n : ℕ, T y (n + 1) ≤ C₁ + C₂ + C₃
  rw [← hs_all.sum_add_tsum_nat_add N₂, ← Finset.sum_range_add_sum_Ico _ hN₁₂]
  have htsum_tail : ∑' k : ℕ, T y (k + N₂ + 1) ≤ C₃ := (hs_tail.tsum_le_tsum htail hs_r₃).trans_eq
    ((tsum_geometric_of_lt_one (Real.exp_pos _).le hr₃_lt1).trans (one_div _).symm); linarith

/-! ### 2. Stirling Lower Bound on `fockEntireSeries m α (r^2)` -/

private lemma fockEntireSeries_re_sq_term {m α r : ℝ} (hm : 0 < m) (hα : 0 < α) (hr : 0 ≤ r)
    (k : ℕ) : (r ^ 2) ^ k / stieltjesMoment m α k =
      (α * r ^ m) ^ ((2 / m) * (k : ℝ)) / Real.Gamma ((2 / m) * ((k : ℝ) + 1)) := by
  rw [stieltjesMoment_def, Real.rpow_neg hα.le,
    show (2 * (k : ℝ) + 2) / m = (2 / m) * ((k : ℝ) + 1) by ring]
  have hnum : α ^ (2 * (k : ℝ) / m) * (r ^ 2) ^ k = (α * r ^ m) ^ ((2 / m) * (k : ℝ)) := by
    rcases eq_or_ne k 0 with rfl | hk0; · simp
    rcases eq_or_lt_of_le hr with rfl | _
    · simp [hk0, Real.zero_rpow (by positivity : (2 / m) * (k : ℝ) ≠ 0), Real.zero_rpow hm.ne']
    · rw [Real.mul_rpow hα.le (Real.rpow_nonneg hr _), ← Real.rpow_mul hr, ← pow_mul,
        ← Real.rpow_natCast r (2 * k), Nat.cast_mul, Nat.cast_ofNat,
        show 2 * (k : ℝ) / m = 2 / m * (k : ℝ) by ring,
        show m * (2 / m * (k : ℝ)) = 2 * (k : ℝ) by field_simp [hm.ne']]
  rw [← hnum]; field_simp [(Real.Gamma_pos_of_pos (by positivity)).ne',
    (Real.rpow_pos_of_pos hα _).ne']

private lemma exists_fockEntireSeries_re_sq_ge {m α : ℝ} (hm : 0 < m) (hm2 : m < 2)
    (hα : 0 < α) : ∃ c' > 0, ∀ r : ℝ, 0 ≤ r →
      c' * (1 + α * r ^ m) ^ (1 - 2 / m) * Real.exp (α * r ^ m) ≤
        (fockEntireSeries m α ((r ^ 2 : ℝ) : ℂ)).re := by
  let a := 2 / m; have ha : 1 < a := (one_lt_div hm).mpr hm2; have ha0 : 0 < a := by linarith
  let X₀ := max (4 * a ^ 2) 4; let R := Real.sqrt (2 * Real.pi) * Real.exp (13 / 12)
  let c' := min ((Real.Gamma a)⁻¹ * Real.exp (-X₀)) (1 / (2 * a * R))
  have hGa_pos := Real.Gamma_pos_of_pos ha0; have hc₁ : 0 < 1 / (2 * a * R) := by positivity
  refine ⟨c', lt_min (by positivity) hc₁, fun r hr ↦ ?_⟩
  let x := α * r ^ m; have hx_nn : 0 ≤ x := by positivity
  rcases le_or_gt x X₀ with hx | hx
  · exact ((mul_le_mul_of_nonneg_right (mul_le_mul (min_le_left _ _)
      (Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)) (by positivity)
      (by positivity)) (Real.exp_pos _).le).trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr hx) (by positivity))).trans_eq (by rw [mul_one, mul_assoc,
      Real.exp_neg, inv_mul_cancel₀ (Real.exp_pos _).ne', mul_one]) |>.trans
      (inv_Gamma_le_fockEntireSeries_re hm hα (sq_nonneg r))
  · have hx_pos : 0 < x := lt_of_lt_of_le (by positivity) (hx.le.trans' (le_max_right _ _))
    have hsqx_gt : 2 * a < Real.sqrt x :=
      (Real.lt_sqrt (by positivity)).mpr (by nlinarith [lt_of_le_of_lt (le_max_left _ 4) hx])
    have hxa : 1 < x / a := (one_lt_div ha0).mpr
      (by nlinarith [sq_nonneg (a - 1), lt_of_le_of_lt (le_max_left (4 * a ^ 2) 4) hx])
    let k₀ := ⌈x / a - 1⌉₊; let k₁ := ⌊(x + Real.sqrt x) / a - 1⌋₊
    have hcard_ge : Real.sqrt x / (2 * a) ≤ (k₁ : ℝ) + 1 - (k₀ : ℝ) := by
      linarith [Nat.ceil_lt_add_one (show 0 ≤ x / a - 1 by linarith),
        Nat.lt_floor_add_one ((x + Real.sqrt x) / a - 1),
        (one_lt_div (by positivity : 0 < 2 * a)).mpr hsqx_gt,
        show (x + Real.sqrt x) / a - 1 - x / a = Real.sqrt x / a - 1 by ring,
        show Real.sqrt x / a = 2 * (Real.sqrt x / (2 * a)) by ring]
    have hk₀_le_k₁ : k₀ ≤ k₁ + 1 := mod_cast (by
      linarith [show (0 : ℝ) < Real.sqrt x / (2 * a) by positivity] : (k₀ : ℝ) ≤ (k₁ : ℝ) + 1)
    have hterm_ge : ∀ k ∈ Finset.Icc k₀ k₁,
        R⁻¹ * x ^ (1 / 2 - a) * Real.exp x ≤ (r ^ 2) ^ k / stieltjesMoment m α k := fun k hk ↦ by
      rw [fockEntireSeries_re_sq_term hm hα hr k]; have hk0_le : x / a - 1 ≤ (k : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast (Finset.mem_Icc.mp hk).1)
      have hk1_le : (k : ℝ) ≤ (x + Real.sqrt x) / a - 1 := (by exact_mod_cast
        (Finset.mem_Icc.mp hk).2 : (k : ℝ) ≤ (k₁ : ℝ)).trans (Nat.floor_le (by
          have : 0 ≤ Real.sqrt x / a := by positivity
          linarith [show (x + Real.sqrt x) / a = x / a + Real.sqrt x / a by ring]))
      let t := a * ((k : ℝ) + 1); have ht_lo : x ≤ t :=
        ((div_le_iff₀ ha0).mp (by linarith)).trans_eq (mul_comm _ a)
      have ht_hi : t ≤ x + Real.sqrt x := (mul_le_mul_of_nonneg_left (by linarith)
        ha0.le).trans_eq (mul_div_cancel₀ _ ha0.ne'); have ht_pos : 0 < t := by linarith
      have hGamma_le : Real.Gamma t ≤ R * x ^ (-(1 / 2 : ℝ)) * x ^ t * Real.exp (-x) := by
        have hbd : (t / x) ^ t * Real.exp (-t) ≤ Real.exp (1 - x) := by
          have hsq : (t - x) ^ 2 / x ≤ 1 := (div_le_one hx_pos).mpr
            ((sq_le_sq' (by linarith) (by linarith)).trans_eq (Real.sq_sqrt hx_pos.le))
          rw [Real.rpow_def_of_pos (div_pos ht_pos hx_pos), ← Real.exp_add, Real.exp_le_exp]
          linarith [mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos ht_pos hx_pos))
            ht_pos.le, show t * (t / x - 1) - t = (t - x) ^ 2 / x - x by
            field_simp [hx_pos.ne']; ring]
        have hsp : t ^ (t - 1 / 2) * Real.exp (-t) ≤
            x ^ (-(1 / 2 : ℝ)) * x ^ t * Real.exp (1 - x) := by
          rw [show t - 1 / 2 = -(1 / 2 : ℝ) + t by ring, Real.rpow_add ht_pos,
            show t ^ t = x ^ t * (t / x) ^ t by
              rw [Real.div_rpow ht_pos.le hx_pos.le]; field_simp [hx_pos.ne']]
          have hinv := Real.rpow_le_rpow_of_nonpos hx_pos ht_lo (by norm_num : -(1 / 2 : ℝ) ≤ 0)
          calc t ^ (-(1 / 2 : ℝ)) * (x ^ t * (t / x) ^ t) * Real.exp (-t)
              = (t ^ (-(1 / 2 : ℝ)) * x ^ t) * ((t / x) ^ t * Real.exp (-t)) := by ring
            _ ≤ (x ^ (-(1 / 2 : ℝ)) * x ^ t) * Real.exp (1 - x) := by gcongr
        have hG_t : Real.Gamma t ≤
            Real.sqrt (2 * Real.pi) * (t ^ (t - 1 / 2) * Real.exp (-t)) * Real.exp (1 / 12) :=
          (Real.Gamma_lt_sqrt_two_pi_mul_rpow_exp ht_pos).le.trans (by
            rw [mul_assoc (Real.sqrt _)]
            exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (div_le_div_of_nonneg_left
              zero_le_one (by positivity)
              (by linarith [lt_of_le_of_lt (le_max_right (4 * a ^ 2) 4) hx]))) (by positivity))
        refine (hG_t.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsp
          (Real.sqrt_nonneg _)) (by positivity))).trans_eq ?_
        rw [show Real.sqrt (2 * Real.pi) * (x ^ (-(1 / 2 : ℝ)) * x ^ t * Real.exp (1 - x)) *
            Real.exp (1 / 12) = Real.sqrt (2 * Real.pi) * Real.exp (1 - x + 1 / 12) *
              x ^ (-(1 / 2 : ℝ)) * x ^ t by rw [Real.exp_add]; ring,
          show 1 - x + 1 / 12 = 13 / 12 + -x by ring, Real.exp_add]; dsimp only [R]; ring
      change R⁻¹ * x ^ (1 / 2 - a) * Real.exp x ≤ x ^ (a * (k : ℝ)) / Real.Gamma t
      rw [le_div_iff₀ (Real.Gamma_pos_of_pos ht_pos)]
      refine (mul_le_mul_of_nonneg_left hGamma_le (by positivity)).trans_eq ?_
      rw [show (R⁻¹ * x ^ (1 / 2 - a) * Real.exp x) * (R * x ^ (-(1 / 2 : ℝ)) * x ^ t *
          Real.exp (-x)) = (R⁻¹ * R) * (x ^ (1 / 2 - a) * x ^ (-(1 / 2 : ℝ))) *
          (Real.exp x * Real.exp (-x)) * x ^ t by ring, inv_mul_cancel₀ (by positivity), one_mul,
        ← Real.rpow_add hx_pos, show 1 / 2 - a + -(1 / 2 : ℝ) = -a by ring, ← Real.exp_add,
        add_neg_cancel, Real.exp_zero, mul_one, ← Real.rpow_add hx_pos]
      congr 1; dsimp only [t]; ring
    calc c' * (1 + x) ^ (1 - a) * Real.exp x ≤ (1 / (2 * a * R)) * x ^ (1 - a) * Real.exp x :=
          mul_le_mul_of_nonneg_right (mul_le_mul (min_le_right _ _) (Real.rpow_le_rpow_of_nonpos
            hx_pos (by linarith) (by linarith)) (by positivity) hc₁.le) (Real.exp_pos _).le
      _ = (Real.sqrt x / (2 * a)) * (R⁻¹ * x ^ (1 / 2 - a) * Real.exp x) := by
          rw [Real.sqrt_eq_rpow, show x ^ (1 - a) = x ^ (1 / 2 : ℝ) * x ^ (1 / 2 - a) by
            rw [← Real.rpow_add hx_pos]; congr 1; ring]; ring
      _ ≤ ((Finset.Icc k₀ k₁).card : ℝ) * (R⁻¹ * x ^ (1 / 2 - a) * Real.exp x) := by
          rw [Nat.card_Icc, Nat.cast_sub hk₀_le_k₁, Nat.cast_add, Nat.cast_one]
          exact mul_le_mul_of_nonneg_right hcard_ge (by positivity)
      _ ≤ ∑ k ∈ Finset.Icc k₀ k₁, (r ^ 2) ^ k / stieltjesMoment m α k := by
          simpa only [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum hterm_ge
      _ ≤ (fockEntireSeries m α ((r ^ 2 : ℝ) : ℂ)).re := by
          rw [fockEntireSeries_ofReal_eq_tsum m α (r ^ 2), Complex.ofReal_re]
          exact (summable_rpow_div_stieltjesMoment hm hα (sq_nonneg r)).sum_le_tsum _ fun k _ ↦
            div_nonneg (pow_nonneg (sq_nonneg r) k) (stieltjesMoment_pos hm hα k).le

/-! ### 3. Stirling Gamma-Ratio Bounds and Radial Integral -/

private lemma exists_gamma_ratio_bound {a : ℝ} (ha : 1 < a) : ∃ C_g > 0, ∀ n : ℕ, 1 ≤ n →
      1 / Real.Gamma (a * ((n : ℝ) + 1)) +
          Real.Gamma (a * ((n : ℝ) + 1) + a - 1) / Real.Gamma (a * ((n : ℝ) + 1)) ^ 2 ≤
        C_g * (Real.exp 1 / (a * (n : ℝ))) ^ (a * (n : ℝ)) * (a * (n : ℝ)) ^ (-(1 / 2 : ℝ)) := by
  have ha0 : 0 < a := lt_trans zero_lt_one ha; let d := a - 1; have hd : 0 < d := sub_pos.mpr ha
  let K_d := max 1 ((1 + d) ^ (d - 1 / 2)); let R := Real.sqrt (2 * Real.pi)
  have hR_pos : 0 < R := by positivity
  let C₁ := Real.exp a / R; let C₂ := Real.exp (1 / 12 + a) * K_d / R
  refine ⟨C₁ + C₂, by positivity, fun n hn ↦ ?_⟩
  let u := a * (n : ℝ); have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hu1 : 1 ≤ u := by dsimp only [u]; nlinarith
  have hu_pos : 0 < u := lt_of_lt_of_le zero_lt_one hu1
  let t := a * ((n : ℝ) + 1); have ht_pos : 0 < t := by dsimp only [t]; positivity
  have hG_st := Real.sqrt_two_pi_mul_rpow_lt_Gamma ht_pos
  have hterm1 : 1 / Real.Gamma t ≤ C₁ * (Real.exp 1 / u) ^ u * u ^ (-(1 / 2 : ℝ)) := by
    have ht_rpow : u ^ (u + 1 / 2) ≤ t ^ (t - 1 / 2) := (Real.rpow_le_rpow_of_exponent_le hu1
      (by dsimp only [t, u]; linarith)).trans (Real.rpow_le_rpow hu_pos.le
        (by dsimp only [t, u]; linarith) (by linarith))
    have hlow : R * u ^ (u + 1 / 2) * Real.exp (-a) * Real.exp (-u) ≤ Real.Gamma t := by
      rw [mul_assoc _ (Real.exp (-a)), ← Real.exp_add,
        show -a + -u = -t by dsimp only [t, u]; ring]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht_rpow hR_pos.le)
        (by positivity)).trans hG_st.le
    refine (one_div_le_one_div_of_le (by positivity) hlow).trans_eq ?_; dsimp only [C₁]
    rw [Real.div_rpow (Real.exp_pos 1).le hu_pos.le, Real.exp_one_rpow, Real.rpow_neg hu_pos.le,
      Real.rpow_add hu_pos, show u ^ (1 / 2 : ℝ) = (u ^ (-(1 / 2 : ℝ)))⁻¹ by
        rw [Real.rpow_neg hu_pos.le, inv_inv], Real.exp_neg a, Real.exp_neg u]
    field_simp [hR_pos.ne', (Real.exp_pos a).ne', (Real.exp_pos u).ne',
      (Real.rpow_pos_of_pos hu_pos _).ne']
  have hterm2 : Real.Gamma (t + d) / Real.Gamma t ^ 2 ≤
      C₂ * (Real.exp 1 / u) ^ u * u ^ (-(1 / 2 : ℝ)) := by
    have h1dt_pos : 0 < 1 + d / t := by positivity
    have h1dt_t : (1 + d / t) ^ t ≤ Real.exp d := (Real.rpow_le_rpow (y := Real.exp (d / t))
      h1dt_pos.le (by linarith [Real.add_one_le_exp (d / t)]) ht_pos.le).trans_eq
      (by rw [← Real.exp_mul, div_mul_cancel₀ d ht_pos.ne'])
    have h1dt_rem : (1 + d / t) ^ (d - 1 / 2) ≤ K_d := by
      rcases le_or_gt 0 (d - 1 / 2) with hdm | hdm
      · exact (Real.rpow_le_rpow h1dt_pos.le (by
          linarith [div_le_self hd.le (show 1 ≤ t by dsimp only [t]; linarith)]) hdm).trans
          (le_max_right _ _)
      · exact (Real.rpow_le_one_of_one_le_of_nonpos
          (by linarith [show 0 ≤ d / t by positivity]) hdm.le).trans (le_max_left _ _)
    have hnum_le : Real.Gamma (t + d) ≤
        R * Real.exp (1 / 12) * K_d * t ^ (t + d - 1 / 2) * Real.exp (-t) := by
      have htd : (t + d) ^ (t + d - 1 / 2) =
          t ^ (t + d - 1 / 2) * (1 + d / t) ^ t * (1 + d / t) ^ (d - 1 / 2) := by
        conv_lhs => arg 1; rw [show t + d = t * (1 + d / t) by field_simp [ht_pos.ne']]
        rw [Real.mul_rpow ht_pos.le h1dt_pos.le, show t + d - 1 / 2 = t + (d - 1 / 2) by ring,
          Real.rpow_add h1dt_pos, mul_assoc]
      have hGtd := (Real.Gamma_lt_sqrt_two_pi_mul_rpow_exp (by linarith : 0 < t + d)).le.trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (div_le_div_of_nonneg_left zero_le_one
          (by positivity) (show (12 : ℝ) ≤ 12 * (t + d) by linarith))) (by positivity))
      rw [htd] at hGtd
      have hGtd' : Real.Gamma (t + d) ≤ R * (t ^ (t + d - 1 / 2) * Real.exp d * K_d) *
          Real.exp (-(t + d)) * Real.exp (1 / 12) := hGtd.trans (by dsimp only [R]; gcongr)
      refine hGtd'.trans_eq ?_
      rw [show R * (t ^ (t + d - 1 / 2) * Real.exp d * K_d) * Real.exp (-(t + d)) *
          Real.exp (1 / 12) = R * Real.exp (1 / 12) * K_d * t ^ (t + d - 1 / 2) *
            (Real.exp (-(t + d)) * Real.exp d) by ring, ← Real.exp_add]; congr 2; ring
    have hden_ge : R ^ 2 * t ^ (2 * t - 1) * Real.exp (-2 * t) ≤ Real.Gamma t ^ 2 := by
      have hsq := pow_le_pow_left₀ (by positivity) hG_st.le 2
      rw [mul_pow, mul_pow, ← Real.rpow_natCast (t ^ (t - 1 / 2)) 2, ← Real.rpow_mul ht_pos.le,
        ← Real.exp_nat_mul] at hsq
      exact hsq.trans_eq' (by rw [show (t - 1 / 2) * (2 : ℕ) = 2 * t - 1 by push_cast; ring,
        show (2 : ℕ) * -t = -2 * t by push_cast; ring])
    calc Real.Gamma (t + d) / Real.Gamma t ^ 2 ≤
          (R * Real.exp (1 / 12) * K_d * t ^ (t + d - 1 / 2) * Real.exp (-t)) /
            (R ^ 2 * t ^ (2 * t - 1) * Real.exp (-2 * t)) :=
          div_le_div₀ (by positivity) hnum_le (by positivity) hden_ge
      _ = (Real.exp (1 / 12) * K_d / R) * t ^ (-u - 1 / 2) * (Real.exp a * Real.exp u) := by
          rw [show (R * Real.exp (1 / 12) * K_d * t ^ (t + d - 1 / 2) * Real.exp (-t)) /
              (R ^ 2 * t ^ (2 * t - 1) * Real.exp (-2 * t)) = (Real.exp (1 / 12) * K_d / R) *
                (t ^ (t + d - 1 / 2) / t ^ (2 * t - 1)) * (Real.exp (-t) / Real.exp (-2 * t))
            by field_simp [hR_pos.ne'], ← Real.rpow_sub ht_pos,
            show t + d - 1 / 2 - (2 * t - 1) = -u - 1 / 2 by dsimp only [t, u, d]; linarith,
            ← Real.exp_sub, ← Real.exp_add,
            show -t - -2 * t = a + u by dsimp only [t, u]; linarith]
      _ ≤ (Real.exp (1 / 12) * K_d / R) * u ^ (-u - 1 / 2) * (Real.exp a * Real.exp u) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos
            hu_pos (by dsimp only [t, u]; linarith) (by linarith))
            (by positivity)) (by positivity)
      _ = C₂ * (Real.exp 1 / u) ^ u * u ^ (-(1 / 2 : ℝ)) := by
          dsimp only [C₂]; rw [Real.div_rpow (Real.exp_pos 1).le hu_pos.le, Real.exp_one_rpow,
            show -u - 1 / 2 = -u + -(1 / 2 : ℝ) by ring, Real.rpow_add hu_pos,
            Real.rpow_neg hu_pos.le, ← Real.exp_add, Real.exp_add (1 / 12) a, Real.exp_add a u]
          ring
  rw [show a * ((n : ℝ) + 1) + a - 1 = t + d by dsimp only [t, d]; ring]; exact (add_le_add
    hterm1 hterm2).trans_eq (by ring)

private lemma radial_r_lintegral_le {m α c' : ℝ} (hm : 0 < m) (hm2 : m < 2) (hα : 0 < α)
    (hc' : 0 < c') (hH : ∀ r : ℝ, 0 ≤ r →
      c' * (1 + α * r ^ m) ^ (1 - 2 / m) * Real.exp (α * r ^ m) ≤
        (fockEntireSeries m α ((r ^ 2 : ℝ) : ℂ)).re) (w : ℂ) (n : ℕ) :
    ENNReal.ofReal (m * α ^ (2 / m) * Real.exp (-α * ‖w‖ ^ m) *
        (‖w‖ ^ (2 * n) / stieltjesMoment m α n ^ 2)) * ∫⁻ r in Ioi (0 : ℝ),
        ENNReal.ofReal (r ^ (2 * n + 1) / (fockEntireSeries m α ((r ^ 2 : ℝ) : ℂ)).re) ∂volume ≤
      ENNReal.ofReal ((2 ^ (2 / m - 1) / c') * Real.exp (-(α * ‖w‖ ^ m)) *
        (α * ‖w‖ ^ m) ^ ((2 / m) * (n : ℝ)) * (1 / Real.Gamma ((2 / m) * ((n : ℝ) + 1)) +
          Real.Gamma ((2 / m) * ((n : ℝ) + 1) + 2 / m - 1) /
            Real.Gamma ((2 / m) * ((n : ℝ) + 1)) ^ 2)) := by
  let a := 2 / m; have ha : 1 < a := (one_lt_div hm).mpr hm2; have ha1 : 0 < a - 1 := by linarith
  let F : ℝ → ℝ := fun r ↦ (2 ^ (a - 1) / c') * (r ^ (2 * (n : ℝ) + 1) * Real.exp (-α * r ^ m) +
    α ^ (a - 1) * (r ^ (2 * (n : ℝ) + 3 - m) * Real.exp (-α * r ^ m)))
  have h1 : ∀ r ∈ Ioi (0 : ℝ), ENNReal.ofReal
      (r ^ (2 * n + 1) / (fockEntireSeries m α ((r ^ 2 : ℝ) : ℂ)).re) ≤ ENNReal.ofReal (F r) := by
    intro r hr; rw [mem_Ioi] at hr; refine ENNReal.ofReal_le_ofReal ?_
    let u := α * r ^ m; have hu_nn : 0 ≤ u := by positivity
    have hpow_1u : (1 + u) ^ (a - 1) ≤ 2 ^ (a - 1) * (1 + u ^ (a - 1)) := by
      rcases le_total 1 u with h | h
      · exact ((Real.rpow_le_rpow (by linarith) (by linarith : 1 + u ≤ 2 * u) ha1.le).trans_eq
          (Real.mul_rpow zero_le_two hu_nn)).trans (by gcongr; linarith)
      · exact (Real.rpow_le_rpow (by linarith) (by linarith : 1 + u ≤ 2) ha1.le).trans
          (le_mul_of_one_le_right (by positivity) (by linarith [Real.rpow_nonneg hu_nn (a - 1)]))
    have hinv_H : (fockEntireSeries m α ((r ^ 2 : ℝ) : ℂ)).re⁻¹ ≤
        c'⁻¹ * (2 ^ (a - 1) * (1 + u ^ (a - 1))) * Real.exp (-u) := ((inv_anti₀ (by positivity)
      (hH r hr.le)).trans_eq (by rw [mul_inv, mul_inv, ← Real.rpow_neg (by linarith), neg_sub,
        ← Real.exp_neg])).trans (by gcongr)
    have hu_rpow : r ^ (2 * n + 1) * u ^ (a - 1) = α ^ (a - 1) * r ^ (2 * (n : ℝ) + 3 - m) := by
      dsimp only [u]; rw [Real.mul_rpow hα.le (Real.rpow_nonneg hr.le m), ← Real.rpow_mul hr.le,
        ← Real.rpow_natCast r (2 * n + 1), Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
        Nat.cast_one, show m * (a - 1) = 2 - m by dsimp only [a]; field_simp [hm.ne'],
        mul_left_comm, ← Real.rpow_add hr]; congr 2; ring
    refine ((div_eq_mul_inv _ _).le.trans (mul_le_mul_of_nonneg_left hinv_H
      (by positivity))).trans_eq ?_
    rw [show r ^ (2 * n + 1) * (c'⁻¹ * (2 ^ (a - 1) * (1 + u ^ (a - 1))) * Real.exp (-u)) =
        (2 ^ (a - 1) * c'⁻¹) * (r ^ (2 * n + 1) * Real.exp (-u) + (r ^ (2 * n + 1) * u ^ (a - 1))
          * Real.exp (-u)) by ring, hu_rpow, show r ^ (2 * n + 1) = r ^ (2 * (n : ℝ) + 1) by
          rw [← Real.rpow_natCast r (2 * n + 1)]; push_cast; rfl]
    dsimp only [F, u]; rw [div_eq_mul_inv, show -α * r ^ m = -(α * r ^ m) by ring]; ring
  have hint_q : ∀ q : ℝ, -1 < q →
      IntegrableOn (fun r : ℝ ↦ r ^ q * Real.exp (-α * r ^ m)) (Ioi 0) volume := fun q hq ↦ by
    refine Integrable.of_integral_ne_zero ?_
    rw [_root_.integral_rpow_mul_exp_neg_mul_rpow hm hq hα]
    have hG : 0 < Real.Gamma ((q + 1) / m) := Real.Gamma_pos_of_pos (div_pos (by linarith) hm)
    have ha_p : 0 < α ^ (-(q + 1) / m) := Real.rpow_pos_of_pos hα _; positivity
  have hq1 : (-1 : ℝ) < 2 * (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hq2 : (-1 : ℝ) < 2 * (n : ℝ) + 3 - m := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hint1 := hint_q _ hq1; have hint2 := hint_q _ hq2
  have hlint_le : (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal
        (r ^ (2 * n + 1) / (fockEntireSeries m α ((r ^ 2 : ℝ) : ℂ)).re) ∂volume) ≤
      ENNReal.ofReal (∫ r in Ioi (0 : ℝ), F r ∂volume) :=
    (setLIntegral_mono' measurableSet_Ioi h1).trans_eq (ofReal_integral_eq_lintegral_ofReal
      ((hint1.add (hint2.const_mul _)).const_mul _) (ae_restrict_of_forall_mem measurableSet_Ioi
        fun r hr ↦ by rw [mem_Ioi] at hr; change 0 ≤ F r; dsimp only [F]; positivity)).symm
  have hprod_eq : (m * α ^ (2 / m) * Real.exp (-α * ‖w‖ ^ m) *
        (‖w‖ ^ (2 * n) / stieltjesMoment m α n ^ 2)) * (∫ r in Ioi (0 : ℝ), F r) =
      (2 ^ (a - 1) / c') * Real.exp (-(α * ‖w‖ ^ m)) * (α * ‖w‖ ^ m) ^ (a * (n : ℝ)) *
        (1 / Real.Gamma (a * ((n : ℝ) + 1)) +
          Real.Gamma (a * ((n : ℝ) + 1) + a - 1) / Real.Gamma (a * ((n : ℝ) + 1)) ^ 2) := by
    have hF_eval : (∫ r in Ioi (0 : ℝ), F r) = (2 ^ (a - 1) / c') *
        (α ^ (-(2 * (n : ℝ) + 2) / m) * (1 / m) * Real.Gamma (a * ((n : ℝ) + 1)) +
          α ^ (-(2 * (n : ℝ) + 2) / m) * (1 / m) * Real.Gamma (a * ((n : ℝ) + 1) + a - 1)) := by
      dsimp only [F]; rw [integral_const_mul, integral_add hint1 (hint2.const_mul _),
        integral_const_mul, _root_.integral_rpow_mul_exp_neg_mul_rpow hm hq1 hα,
        _root_.integral_rpow_mul_exp_neg_mul_rpow hm hq2 hα,
        show (2 * (n : ℝ) + 1 + 1) / m = a * ((n : ℝ) + 1) by dsimp only [a]; ring,
        show (2 * (n : ℝ) + 3 - m + 1) / m = a * ((n : ℝ) + 1) + a - 1 by
          dsimp only [a]; field_simp [hm.ne']; ring,
        show -(2 * (n : ℝ) + 1 + 1) / m = -(2 * (n : ℝ) + 2) / m by ring,
        show -(2 * (n : ℝ) + 3 - m + 1) / m = -(2 * (n : ℝ) + 4 - m) / m by ring,
        ← mul_assoc (α ^ (a - 1)), ← mul_assoc (α ^ (a - 1)), ← Real.rpow_add hα,
        show a - 1 + -(2 * (n : ℝ) + 4 - m) / m = -(2 * (n : ℝ) + 2) / m by
          dsimp only [a]; field_simp [hm.ne']; ring]
    have hα_cancel : α ^ (2 / m) * α ^ (-(2 * (n : ℝ) + 2) / m) / (α ^ (-(2 * (n : ℝ) / m))) ^ 2 =
        α ^ (2 * (n : ℝ) / m) := by
      rw [← Real.rpow_natCast (α ^ _), ← Real.rpow_mul hα.le, ← Real.rpow_add hα,
        ← Real.rpow_sub hα]; congr 1; ring
    have hy_pow : α ^ (2 * (n : ℝ) / m) * ‖w‖ ^ (2 * n) = (α * ‖w‖ ^ m) ^ (a * (n : ℝ)) := by
      rcases eq_or_ne n 0 with rfl | hn0; · simp
      rcases eq_or_lt_of_le (norm_nonneg w) with hw0 | hw_pos
      · simp [← hw0, hn0, Real.zero_rpow hm.ne', Real.zero_rpow (by positivity : a * (n : ℝ) ≠ 0)]
      · rw [Real.mul_rpow hα.le (Real.rpow_nonneg hw_pos.le m), ← Real.rpow_mul hw_pos.le,
          ← Real.rpow_natCast ‖w‖ (2 * n), Nat.cast_mul, Nat.cast_ofNat,
          show 2 * (n : ℝ) / m = a * (n : ℝ) by dsimp only [a]; ring,
          show 2 * (n : ℝ) = m * (a * (n : ℝ)) by dsimp only [a]; field_simp [hm.ne']]
    rw [hF_eval, stieltjesMoment_def, show (2 * (n : ℝ) + 2) / m = a * ((n : ℝ) + 1) by
        dsimp only [a]; ring, show -α * ‖w‖ ^ m = -(α * ‖w‖ ^ m) by ring]
    calc _ = (2 ^ (a - 1) / c') * Real.exp (-(α * ‖w‖ ^ m)) * ((m * (1 / m)) *
          (α ^ (2 / m) * α ^ (-(2 * (n : ℝ) + 2) / m) / (α ^ (-(2 * (n : ℝ) / m))) ^ 2) *
          ‖w‖ ^ (2 * n)) * (1 / Real.Gamma (a * ((n : ℝ) + 1)) +
          Real.Gamma (a * ((n : ℝ) + 1) + a - 1) / Real.Gamma (a * ((n : ℝ) + 1)) ^ 2) := by
          field_simp [hm.ne', (Real.Gamma_pos_of_pos (by positivity)).ne',
            (Real.rpow_pos_of_pos hα _).ne']
      _ = _ := by rw [mul_one_div_cancel hm.ne', one_mul, hα_cancel, hy_pow]
  exact (mul_le_mul_of_nonneg_left hlint_le zero_le).trans_eq
    (by rw [← ENNReal.ofReal_mul (by positivity), hprod_eq])

/-! ### 4. Circular Parseval and Low-Order Schur Bound -/

private lemma summable_rpow_sq_div_stieltjesMoment_sq {m α r : ℝ} (hm : 0 < m) (hα : 0 < α)
    (hr : 0 ≤ r) (w : ℂ) :
    Summable fun n : ℕ ↦ (r ^ 2 * ‖w‖ ^ 2) ^ n / stieltjesMoment m α n ^ 2 := by
  let c : ℕ → ℂ := fun n ↦ ((r : ℂ) * starRingEnd ℂ w) ^ n / (stieltjesMoment m α n : ℂ)
  have hsc := (summable_fockEntireSeries_term hm hα ((r : ℂ) * starRingEnd ℂ w)).congr fun _ ↦ rfl
  have hsq : ∀ n, ‖c n‖ ^ 2 = (r ^ 2 * ‖w‖ ^ 2) ^ n / stieltjesMoment m α n ^ 2 := fun n ↦ by
    dsimp only [c]; rw [norm_div, norm_pow, norm_mul, Complex.norm_real, Complex.norm_conj,
      Real.norm_of_nonneg hr, Complex.norm_real,
      Real.norm_of_nonneg (stieltjesMoment_pos hm hα n).le, div_pow, ← pow_mul, mul_comm n 2,
      pow_mul, mul_pow]
  simp_rw [← hsq]; exact Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun n ↦ (sq (‖c n‖)).symm
    ▸ mul_le_mul_of_nonneg_right (hsc.le_tsum n fun _ _ ↦ norm_nonneg _) (norm_nonneg _))
    (hsc.mul_left (∑' k : ℕ, ‖c k‖))

private lemma circleIntegral_normSq_fockEntireSeries {m α : ℝ} (hm : 0 < m) (hα : 0 < α)
    (r : ℝ) (hr : 0 ≤ r) (w : ℂ) : (∫ θ in -Real.pi..Real.pi,
      ‖fockEntireSeries m α (circleMap 0 r θ * starRingEnd ℂ w)‖ ^ 2) =
      2 * Real.pi * ∑' n : ℕ, (r ^ 2 * ‖w‖ ^ 2) ^ n / stieltjesMoment m α n ^ 2 := by
  let c : ℕ → ℂ := fun n ↦ ((r : ℂ) * starRingEnd ℂ w) ^ n / (stieltjesMoment m α n : ℂ)
  let S : ℕ → ℝ → ℂ := fun N θ ↦ ∑ n ∈ Finset.range N, c n * Complex.exp ((n : ℂ) * Complex.I * θ)
  have hterm : ∀ n θ, (circleMap 0 r θ * starRingEnd ℂ w) ^ n / (stieltjesMoment m α n : ℂ) =
      c n * Complex.exp ((n : ℂ) * Complex.I * θ) := fun n θ ↦ by
    dsimp only [c]; rw [circleMap, zero_add, mul_right_comm, mul_pow, ← Complex.exp_nat_mul,
      div_mul_eq_mul_div, mul_assoc (n : ℂ), mul_comm (θ : ℂ)]
  have hs_norm := (summable_fockEntireSeries_term hm hα ((r : ℂ) * starRingEnd ℂ w)).congr
    fun _ ↦ rfl
  let M := ∑' n : ℕ, ‖c n‖; have hM_nn : 0 ≤ M := tsum_nonneg fun n ↦ norm_nonneg (c n)
  have hS_bd : ∀ N θ, ‖‖S N θ‖ ^ 2‖ ≤ M ^ 2 := fun N θ ↦ by
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact sq_le_sq' (by linarith [norm_nonneg (S N θ), hM_nn]) <|
      (norm_sum_le _ _).trans ((Finset.sum_congr rfl fun n _ ↦ by
        rw [norm_mul, show (n : ℂ) * Complex.I * θ = ((n : ℝ) * θ : ℝ) * Complex.I by
          push_cast; ring, Complex.norm_exp_ofReal_mul_I, mul_one]).trans_le
        (hs_norm.sum_le_tsum (Finset.range N) (fun _ _ ↦ norm_nonneg _)))
  have hpi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have hlim_int : Tendsto (fun N : ℕ ↦ ∫ θ in -Real.pi..Real.pi, ‖S N θ‖ ^ 2) atTop
      (𝓝 (∫ θ in -Real.pi..Real.pi,
        ‖fockEntireSeries m α (circleMap 0 r θ * starRingEnd ℂ w)‖ ^ 2)) := by
    simp_rw [intervalIntegral.integral_of_le hpi]
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ M ^ 2)
      (Eventually.of_forall fun N ↦ ((by fun_prop : Continuous fun θ : ℝ ↦
        ∑ n ∈ Finset.range N, c n * Complex.exp ((n : ℂ) * Complex.I * θ)).norm.pow
          2).aestronglyMeasurable) (Eventually.of_forall fun N ↦ ae_of_all _ (hS_bd N))
      (integrableOn_const (hs := by simp)) (ae_of_all _ fun θ ↦
        ((continuous_norm.pow 2).tendsto _).comp (by
          rw [fockEntireSeries_def]; simp_rw [S, ← hterm]
          exact (Summable.of_norm
            (summable_fockEntireSeries_term hm hα _)).hasSum.tendsto_sum_nat))
  have hS_int : ∀ N : ℕ, (∫ θ in -Real.pi..Real.pi, ‖S N θ‖ ^ 2) =
      2 * Real.pi * ∑ n ∈ Finset.range N, (r ^ 2 * ‖w‖ ^ 2) ^ n / stieltjesMoment m α n ^ 2 := by
    intro N; apply Complex.ofReal_injective
    rw [intervalIntegral.integral_of_le hpi, ← RCLike.ofReal_eq_complex_ofReal, ← integral_ofReal,
      ← intervalIntegral.integral_of_le hpi]; simp_rw [RCLike.ofReal_eq_complex_ofReal]
    let E : ℕ → ℕ → ℝ → ℂ := fun j k θ ↦
      c j * starRingEnd ℂ (c k) * Complex.exp ((((j : ℤ) - (k : ℤ) : ℤ) : ℂ) * Complex.I * θ)
    have hexp : ∀ θ : ℝ, ((‖S N θ‖ ^ 2 : ℝ) : ℂ) =
        ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N, E j k θ := fun θ ↦ by
      rw [Complex.ofReal_pow, ← Complex.mul_conj']; dsimp only [S]; rw [map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_; dsimp only [E]
      rw [map_mul, ← Complex.exp_conj, map_mul, map_mul, Complex.conj_natCast, Complex.conj_I,
        Complex.conj_ofReal, mul_mul_mul_comm, ← Complex.exp_add]; congr 2; push_cast; ring
    have hint_jk : ∀ j k, IntervalIntegrable (E j k) volume (-Real.pi) Real.pi := fun j k ↦
      (by dsimp only [E]; fun_prop : Continuous (E j k)).intervalIntegrable _ _
    simp_rw [hexp]; rw [intervalIntegral.integral_finsetSum fun j _ ↦ (by ext θ; simp :
      (∑ k ∈ Finset.range N, E j k) = fun θ ↦ ∑ k ∈ Finset.range N, E j k θ) ▸
        IntervalIntegrable.sum (Finset.range N) fun k _ ↦ hint_jk j k]
    have hdiag : ∀ j ∈ Finset.range N, (∫ θ in -Real.pi..Real.pi, ∑ k ∈ Finset.range N, E j k θ) =
        ((2 * Real.pi : ℝ) : ℂ) *
          (((r ^ 2 * ‖w‖ ^ 2) ^ j / stieltjesMoment m α j ^ 2 : ℝ) : ℂ) := fun j hj ↦ by
      rw [intervalIntegral.integral_finsetSum fun k _ ↦ hint_jk j k, Finset.sum_eq_single j]
      · have hc_sq : c j * starRingEnd ℂ (c j) =
            (((r ^ 2 * ‖w‖ ^ 2) ^ j / stieltjesMoment m α j ^ 2 : ℝ) : ℂ) := by
          dsimp only [c]; rw [map_div₀, Complex.conj_ofReal, map_pow, map_mul,
            Complex.conj_ofReal, starRingEnd_self_apply, div_mul_div_comm, ← mul_pow,
            show ((r : ℂ) * starRingEnd ℂ w) * ((r : ℂ) * w) = ((r ^ 2 * ‖w‖ ^ 2 : ℝ) : ℂ) by
              rw [show ((r : ℂ) * starRingEnd ℂ w) * ((r : ℂ) * w) =
                (r : ℂ) ^ 2 * (w * starRingEnd ℂ w) by ring, Complex.mul_conj']; push_cast; rfl]
          simp only [Complex.ofReal_div, Complex.ofReal_pow, ← sq]
        dsimp only [E]; simp_rw [sub_self, Int.cast_zero, zero_mul, Complex.exp_zero, mul_one,
          intervalIntegral.integral_const, sub_neg_eq_add, ← two_mul, Complex.real_smul, hc_sq]
      · intro k _ hkj; dsimp only [E]
        rw [intervalIntegral.integral_const_mul, integral_exp_mul_complex (mul_ne_zero
          (Int.cast_ne_zero.mpr (by omega)) Complex.I_ne_zero), show Complex.exp
            ((((j : ℤ) - (k : ℤ) : ℤ) : ℂ) * Complex.I * (Real.pi : ℂ)) = Complex.exp
            ((((j : ℤ) - (k : ℤ) : ℤ) : ℂ) * Complex.I * ((-Real.pi : ℝ) : ℂ)) from
            Complex.exp_eq_exp_iff_exists_int.mpr ⟨(j : ℤ) - (k : ℤ), by push_cast; ring⟩,
          sub_self, zero_div, mul_zero]
      · exact fun hjn ↦ absurd hj hjn
    rw [Finset.sum_congr rfl hdiag, ← Finset.mul_sum]; push_cast; rfl
  simp_rw [hS_int] at hlim_int; exact tendsto_nhds_unique hlim_int (tendsto_const_nhds.mul
    (summable_rpow_sq_div_stieltjesMoment_sq hm hα hr w).hasSum.tendsto_sum_nat)

private lemma angular_lintegral_berezinKernel {m α : ℝ} (hm : 0 < m) (hα : 0 < α) {r : ℝ}
    (hr : 0 < r) (w : ℂ) : (∫⁻ θ in Ioo (-Real.pi) Real.pi, ENNReal.ofReal r *
        ENNReal.ofReal (berezinKernel m α (Complex.polarCoord.symm (r, θ)) w)) =
      ∑' n : ℕ, ENNReal.ofReal ((m * α ^ (2 / m) * Real.exp (-α * ‖w‖ ^ m) *
          (‖w‖ ^ (2 * n) / stieltjesMoment m α n ^ 2)) *
        (r ^ (2 * n + 1) / (fockEntireSeries m α ((r ^ 2 : ℝ) : ℂ)).re)) := by
  let H := (fockEntireSeries m α ((r ^ 2 : ℝ) : ℂ)).re
  let Cw := r * (m * α ^ (2 / m) / (2 * Real.pi)) * Real.exp (-α * ‖w‖ ^ m) / H
  have heq_Ioc : (∫⁻ θ in Ioo (-Real.pi) Real.pi, ENNReal.ofReal r *
        ENNReal.ofReal (berezinKernel m α (Complex.polarCoord.symm (r, θ)) w)) =
      ∫⁻ θ in Ioc (-Real.pi) Real.pi,
        ENNReal.ofReal (r * berezinKernel m α (circleMap 0 r θ) w) :=
    (setLIntegral_congr Ioo_ae_eq_Ioc).trans <| setLIntegral_congr_fun measurableSet_Ioc
      fun θ _ ↦ by rw [← zero_add (Complex.polarCoord.symm (r, θ)),
        TauCeti.add_polarCoord_symm_eq_circleMap 0 (r, θ), ENNReal.ofReal_mul hr.le]
  have hcont_θ : Continuous (fun θ : ℝ ↦ r * berezinKernel m α (circleMap 0 r θ) w) := by
    have := berezinKernel_continuous hm hα
    have hcm : Continuous (fun θ : ℝ ↦ circleMap 0 r θ) := by
      change Continuous fun θ : ℝ ↦ (0 : ℂ) + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
      fun_prop
    fun_prop
  have hint_θ : IntegrableOn (fun θ : ℝ ↦ r * berezinKernel m α (circleMap 0 r θ) w)
      (Ioc (-Real.pi) Real.pi) volume :=
    hcont_θ.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hker_eq : (fun θ : ℝ ↦ r * berezinKernel m α (circleMap 0 r θ) w) =
      fun θ ↦ Cw * ‖fockEntireSeries m α (circleMap 0 r θ * starRingEnd ℂ w)‖ ^ 2 := funext
    fun θ ↦ by rw [berezinKernel_eq_fockEntireSeries hm hα (circleMap 0 r θ) w,
      norm_circleMap_zero, abs_of_pos hr, ← Complex.ofReal_pow]; dsimp only [Cw, H]; ring
  have htsum_eq : Cw * (2 * Real.pi * ∑' n : ℕ, (r ^ 2 * ‖w‖ ^ 2) ^ n / stieltjesMoment m α n ^ 2)
      = ∑' n : ℕ, (m * α ^ (2 / m) * Real.exp (-α * ‖w‖ ^ m) *
          (‖w‖ ^ (2 * n) / stieltjesMoment m α n ^ 2)) * (r ^ (2 * n + 1) / H) := by
    rw [← mul_assoc, ← tsum_mul_left]; refine tsum_congr fun n ↦ ?_; dsimp only [Cw]
    rw [mul_pow, ← pow_mul, pow_succ r (2 * n), pow_mul ‖w‖ 2 n]; field_simp [Real.pi_pos.ne']
  rw [heq_Ioc, ← ofReal_integral_eq_lintegral_ofReal hint_θ (ae_of_all _ fun θ ↦
      mul_nonneg hr.le (berezinKernel_nonneg hm hα _ _)),
    ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi),
    hker_eq, intervalIntegral.integral_const_mul,
    circleIntegral_normSq_fockEntireSeries hm hα r hr.le w, htsum_eq]
  refine ENNReal.ofReal_tsum_of_nonneg (fun n ↦ ?_) ?_
  · have := fockEntireSeries_re_pos_of_nonneg hm hα (sq_nonneg r); dsimp only [H]; positivity
  · rw [show (fun n : ℕ ↦ (m * α ^ (2 / m) * Real.exp (-α * ‖w‖ ^ m) *
          (‖w‖ ^ (2 * n) / stieltjesMoment m α n ^ 2)) * (r ^ (2 * n + 1) / H)) = fun n ↦
        (m * α ^ (2 / m) * Real.exp (-α * ‖w‖ ^ m) * r / H) *
          ((r ^ 2 * ‖w‖ ^ 2) ^ n / stieltjesMoment m α n ^ 2) from funext fun n ↦ by
        rw [mul_pow, ← pow_mul, pow_succ r (2 * n)]; ring]
    exact (summable_rpow_sq_div_stieltjesMoment_sq hm hα hr.le w).mul_left _

private lemma lintegral_berezinKernel_left_eq_tsum {m α : ℝ} (hm : 0 < m) (hα : 0 < α) (w : ℂ) :
    (∫⁻ z : ℂ, ENNReal.ofReal (berezinKernel m α z w) ∂volume) =
      ∑' n : ℕ, ENNReal.ofReal (m * α ^ (2 / m) * Real.exp (-α * ‖w‖ ^ m) *
          (‖w‖ ^ (2 * n) / stieltjesMoment m α n ^ 2)) *
        ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (2 * n + 1) /
          (fockEntireSeries m α ((r ^ 2 : ℝ) : ℂ)).re) ∂volume := by
  let H : ℝ → ℝ := fun r ↦ (fockEntireSeries m α ((r ^ 2 : ℝ) : ℂ)).re
  let cw : ℕ → ℝ := fun n ↦
    m * α ^ (2 / m) * Real.exp (-α * ‖w‖ ^ m) * (‖w‖ ^ (2 * n) / stieltjesMoment m α n ^ 2)
  have hpolar_cont : Continuous (fun p : ℝ × ℝ ↦ (Complex.polarCoord.symm p : ℂ)) := by
    rw [show (fun p : ℝ × ℝ ↦ (Complex.polarCoord.symm p : ℂ)) = fun p ↦
      (p.1 : ℂ) * (Real.cos p.2 + Real.sin p.2 * Complex.I) from
      funext Complex.polarCoord_symm_apply]; fun_prop
  have hmeas_z : Measurable (fun p : ℝ × ℝ ↦
      ENNReal.ofReal p.1 * ENNReal.ofReal (berezinKernel m α (Complex.polarCoord.symm p) w)) :=
    measurable_fst.ennreal_ofReal.mul (((berezinKernel_continuous hm hα).comp
      (hpolar_cont.prodMk continuous_const)).measurable.ennreal_ofReal)
  have hsmul : (fun p : ℝ × ℝ ↦ ENNReal.ofReal p.1 •
        ENNReal.ofReal (berezinKernel m α (Complex.polarCoord.symm p) w)) = fun p : ℝ × ℝ ↦
      ENNReal.ofReal p.1 * ENNReal.ofReal (berezinKernel m α (Complex.polarCoord.symm p) w) :=
    funext fun p ↦ smul_eq_mul _ _
  rw [← Complex.lintegral_comp_polarCoord_symm, hsmul, polarCoord_target, Measure.volume_eq_prod,
    MeasureTheory.setLIntegral_prod _ hmeas_z.aemeasurable]; dsimp only
  have hH_cont : Continuous H := Complex.continuous_re.comp ((differentiable_fockEntireSeries
    hm hα).continuous.comp (Complex.continuous_ofReal.comp (continuous_id.pow 2)))
  have hmeas_n : ∀ n : ℕ, Measurable (fun r : ℝ ↦ r ^ (2 * n + 1) / H r) := fun n ↦
    ((continuous_pow (2 * n + 1)).div hH_cont fun r ↦ (fockEntireSeries_re_pos_of_nonneg hm hα
      (sq_nonneg r)).ne').measurable
  rw [setLIntegral_congr_fun measurableSet_Ioi fun r hr ↦
      angular_lintegral_berezinKernel hm hα (mem_Ioi.mp hr) w,
    lintegral_tsum fun n ↦ ((hmeas_n n).const_mul (cw n)).ennreal_ofReal.aemeasurable]
  refine tsum_congr fun n ↦ ?_; have hcw_nn : 0 ≤ cw n := by dsimp only [cw]; positivity
  simp_rw [ENNReal.ofReal_mul hcw_nn]; exact lintegral_const_mul _ (hmeas_n n).ennreal_ofReal

private def berezinOpKernel (m α : ℝ) (z w : ℂ) : ℂ →L[ℂ] ℂ :=
  (berezinKernel m α z w : ℂ) • ContinuousLinearMap.id ℂ ℂ

private lemma aestronglyMeasurable_berezinOpKernel {m α : ℝ} (hm : 0 < m) (hα : 0 < α) :
    AEStronglyMeasurable (Function.uncurry (berezinOpKernel m α)) (volume.prod volume) :=
  ((Complex.continuous_ofReal.comp (berezinKernel_continuous hm hα)).smul
    continuous_const).aestronglyMeasurable

private lemma enorm_berezinOpKernel {m α : ℝ} (hm : 0 < m) (hα : 0 < α) (z w : ℂ) :
    ‖berezinOpKernel m α z w‖ₑ = ENNReal.ofReal (berezinKernel m α z w) := by
  rw [berezinOpKernel, eNorm_eq_nnNorm, nnNorm_smul, ContinuousLinearMap.nnNorm_id, mul_one,
    Complex.nnNorm_real, Real.nnNorm_of_nonneg (berezinKernel_nonneg hm hα z w),
    ENNReal.ofReal_eq_coe_nnreal (berezinKernel_nonneg hm hα z w)]

private lemma exists_berezinKernel_row_col_bound_lowOrder {m α : ℝ} (hm : 0 < m) (hm2 : m < 2)
    (hα : 0 < α) : ∃ C : ℝ≥0, 0 < C ∧
      (∀ z : ℂ, ∫⁻ w : ℂ, ‖berezinOpKernel m α z w‖ₑ ∂volume ≤ C) ∧
      (∀ w : ℂ, ∫⁻ z : ℂ, ‖berezinOpKernel m α z w‖ₑ ∂volume ≤ C) := by
  let a := 2 / m; have ha : 1 < a := (one_lt_div hm).mpr hm2
  obtain ⟨c', hc', hH⟩ := exists_fockEntireSeries_re_sq_ge hm hm2 hα
  obtain ⟨C_g, hC_g, hG_ratio⟩ := exists_gamma_ratio_bound ha
  obtain ⟨C_u, hC_u, hU⟩ := exists_uniform_exp_sum_bound ha
  let b₀ := 1 / Real.Gamma a + Real.Gamma (2 * a - 1) / Real.Gamma a ^ 2
  have hb₀ : 0 < b₀ := by
    have := Real.Gamma_pos_of_pos (by linarith : 0 < a)
    have := Real.Gamma_pos_of_pos (by linarith : 0 < 2 * a - 1); positivity
  let C_left := (2 ^ (a - 1) / c') * (b₀ + C_g * C_u); let C_max := max 1 C_left
  let C : ℝ≥0 := Real.toNNReal C_max; have hC_coe : (C : ℝ) = C_max :=
    Real.coe_toNNReal C_max (by positivity)
  refine ⟨C, Real.toNNReal_pos.mpr (by positivity), fun z ↦ ?_, fun w ↦ ?_⟩
  · simp_rw [enorm_berezinOpKernel hm hα]
    rw [← ofReal_integral_eq_lintegral_ofReal (integrable_berezinKernel_right hm hα z)
      (ae_of_all _ fun w ↦ berezinKernel_nonneg hm hα z w), integral_berezinKernel_right hm hα z,
      ← ENNReal.ofReal_coe_nnreal, hC_coe]; exact ENNReal.ofReal_le_ofReal (le_max_left 1 C_left)
  · simp_rw [enorm_berezinOpKernel hm hα, lintegral_berezinKernel_left_eq_tsum hm hα w]
    let y := α * ‖w‖ ^ m; let B : ℕ → ℝ := fun n ↦ (2 ^ (a - 1) / c') * Real.exp (-y) *
      y ^ (a * (n : ℝ)) * (1 / Real.Gamma (a * ((n : ℝ) + 1)) +
        Real.Gamma (a * ((n : ℝ) + 1) + a - 1) / Real.Gamma (a * ((n : ℝ) + 1)) ^ 2)
    have hB_nn : ∀ n : ℕ, 0 ≤ B n := fun n ↦ by
      dsimp only [B]; have := Real.Gamma_pos_of_pos (by positivity : 0 < a * ((n : ℝ) + 1))
      have := Real.Gamma_pos_of_pos (by nlinarith [Nat.cast_nonneg (α := ℝ) n] :
        0 < a * ((n : ℝ) + 1) + a - 1); positivity
    have hB_sum : Summable B ∧ ∑' n : ℕ, B n ≤ C_left := by
      rcases eq_or_lt_of_le (by positivity : 0 ≤ y) with hy0 | hy_pos
      · have hB_s : ∀ n, B (n + 1) = 0 := fun n ↦ by
          dsimp only [B]; rw [← hy0, Real.zero_rpow (by positivity), mul_zero, zero_mul]
        have hs : Summable B := (summable_nat_add_iff 1).mp <| by simp [hB_s]
        refine ⟨hs, ?_⟩; rw [hs.tsum_eq_zero_add, show ∑' n, B (n + 1) = 0 by simp [hB_s],
          add_zero, show B 0 = (2 ^ (a - 1) / c') * b₀ by
            dsimp only [B, b₀]; rw [← hy0, neg_zero, Real.exp_zero, Nat.cast_zero, mul_zero,
              Real.rpow_zero, zero_add]; simp only [mul_one, show a + a - 1 = 2 * a - 1 by ring]]
        dsimp only [C_left]
        nlinarith [show 0 ≤ 2 ^ (a - 1) / c' by positivity, mul_pos hC_g hC_u]
      · obtain ⟨hU_sum, hU_le⟩ := hU y hy_pos
        have hB0_le : B 0 ≤ (2 ^ (a - 1) / c') * b₀ := by
          dsimp only [B, b₀]; rw [Nat.cast_zero, mul_zero, Real.rpow_zero, zero_add, mul_one,
            mul_one, show a + a - 1 = 2 * a - 1 by ring]
          exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr
            (by linarith)) (by positivity)) hb₀.le).trans_eq (by ring)
        have hB_s : ∀ n : ℕ, B (n + 1) ≤ ((2 ^ (a - 1) / c') * C_g) *
            (Real.exp (-y) * (Real.exp 1 * y / (a * ((n + 1 : ℕ) : ℝ))) ^
              (a * ((n + 1 : ℕ) : ℝ)) * (a * ((n + 1 : ℕ) : ℝ)) ^ (-(1 / 2 : ℝ))) := fun n ↦ by
          let u := a * ((n + 1 : ℕ) : ℝ)
          refine (mul_le_mul_of_nonneg_left (hG_ratio (n + 1) (by omega))
            (by positivity)).trans_eq ?_
          change (2 ^ (a - 1) / c') * Real.exp (-y) * y ^ u * (C_g * (Real.exp 1 / u) ^ u *
            u ^ (-(1 / 2 : ℝ))) = ((2 ^ (a - 1) / c') * C_g) *
              (Real.exp (-y) * (Real.exp 1 * y / u) ^ u * u ^ (-(1 / 2 : ℝ)))
          rw [show (Real.exp 1 * y / u) ^ u = y ^ u * (Real.exp 1 / u) ^ u by
            rw [← Real.mul_rpow hy_pos.le (by positivity)]; congr 1; ring]; ring
        have hs_s := Summable.of_nonneg_of_le (fun n ↦ hB_nn (n + 1)) hB_s (hU_sum.mul_left _)
        have hs := (summable_nat_add_iff 1).mp hs_s; refine ⟨hs, ?_⟩; rw [hs.tsum_eq_zero_add]
        have hsum_s : ∑' n : ℕ, B (n + 1) ≤ (2 ^ (a - 1) / c') * (C_g * C_u) :=
          ((hs_s.tsum_le_tsum hB_s (hU_sum.mul_left _)).trans_eq tsum_mul_left).trans
            ((mul_le_mul_of_nonneg_left hU_le (by positivity)).trans_eq (by ring))
        exact (add_le_add hB0_le hsum_s).trans_eq (by dsimp only [C_left]; ring)
    calc _ ≤ ∑' n : ℕ, ENNReal.ofReal (B n) := tsum_le_tsum fun n ↦
          radial_r_lintegral_le hm hm2 hα hc' hH w n
      _ = ENNReal.ofReal (∑' n : ℕ, B n) := (ENNReal.ofReal_tsum_of_nonneg hB_nn hB_sum.1).symm
      _ ≤ ENNReal.ofReal C_max := ENNReal.ofReal_le_ofReal (hB_sum.2.trans (le_max_right 1 _))
      _ = C := by rw [← hC_coe, ENNReal.ofReal_coe_nnreal]

private def lowOrderBerezinTransformCLM (m α : ℝ) (hm : 0 < m) (hm2 : m < 2) (hα : 0 < α) :
    MeasureTheory.Lp ℂ 2 (volume : Measure ℂ) →L[ℂ] MeasureTheory.Lp ℂ 2 (volume : Measure ℂ) :=
  TauCeti.integralOperatorLp (berezinOpKernel m α) 2 (aestronglyMeasurable_berezinOpKernel hm hα)
    (ae_of_all _ (exists_berezinKernel_row_col_bound_lowOrder hm hm2 hα).choose_spec.2.1)
    (ae_of_all _ (exists_berezinKernel_row_col_bound_lowOrder hm hm2 hα).choose_spec.2.2)

/-! ### 5. Public Operators on `L²(ℂ, dA)` for All `m > 0` and `m = 2` Commutativity -/
public section

/-- The Berezin transform `ℬ_{m,α}` as a bounded linear operator on `L²(ℂ, dA)` for all
`m > 0` and `α > 0`. -/
def berezinTransformCLMOfPos (m α : ℝ) (hm : 0 < m) (hα : 0 < α) :
    MeasureTheory.Lp ℂ 2 (volume : Measure ℂ) →L[ℂ] MeasureTheory.Lp ℂ 2 (volume : Measure ℂ) :=
  if hm2 : 2 ≤ m then berezinTransformCLM m α hm2 hα
  else lowOrderBerezinTransformCLM m α hm (lt_of_not_ge hm2) hα

/-- Almost-everywhere evaluation of `berezinTransformCLMOfPos` agrees with `berezinTransform`. -/
theorem coeFn_berezinTransformCLMOfPos (m α : ℝ) (hm : 0 < m) (hα : 0 < α)
    (u : MeasureTheory.Lp ℂ 2 (volume : Measure ℂ)) :
    berezinTransformCLMOfPos m α hm hα u =ᵐ[volume] berezinTransform m α u := by
  dsimp only [berezinTransformCLMOfPos]; split_ifs with hm2
  · exact coeFn_berezinTransformCLM m α hm2 hα u
  · dsimp only [lowOrderBerezinTransformCLM]
    filter_upwards [TauCeti.coeFn_integralOperatorLp (K := berezinOpKernel m α) u] with z hz
    rw [hz, berezinTransform_def]
    exact integral_congr_ae (ae_of_all _ fun w ↦ by simp [berezinOpKernel])

/-- Explicit Schur-test operator norm bound for `berezinTransformCLMOfPos`. -/
theorem norm_berezinTransformCLMOfPos_le (m α : ℝ) (hm : 0 < m) (hα : 0 < α) :
    ∃ C > 0, ‖berezinTransformCLMOfPos m α hm hα‖ ≤ C := by
  dsimp only [berezinTransformCLMOfPos]; split_ifs with hm2
  · exact norm_berezinTransformCLM_le m α hm2 hα
  · let hrc := exists_berezinKernel_row_col_bound_lowOrder hm (lt_of_not_ge hm2) hα
    refine ⟨(hrc.choose : ℝ), NNReal.coe_pos.mpr hrc.choose_spec.1, ?_⟩
    dsimp only [lowOrderBerezinTransformCLM]
    simpa only [max_self] using TauCeti.norm_integralOperatorLp_le_max (p := (2 : ℝ≥0∞))
      (hK := aestronglyMeasurable_berezinOpKernel hm hα) (hA := ae_of_all _ hrc.choose_spec.2.1)
      (hB := ae_of_all _ hrc.choose_spec.2.2)

/-- The Berezin transform commutator `[ℬ_{m,α}, ℬ_{m,β}]` on `L²(ℂ, dA)` for all `m > 0`. -/
def berezinCommutatorOfPos (m α β : ℝ) (hm : 0 < m) (hα : 0 < α) (hβ : 0 < β) :
    MeasureTheory.Lp ℂ 2 (volume : Measure ℂ) →L[ℂ] MeasureTheory.Lp ℂ 2 (volume : Measure ℂ) :=
  (berezinTransformCLMOfPos m α hm hα).comp (berezinTransformCLMOfPos m β hm hβ) -
    (berezinTransformCLMOfPos m β hm hβ).comp (berezinTransformCLMOfPos m α hm hα)

/-- Definitional unfolding of `berezinCommutatorOfPos`. -/
theorem berezinCommutatorOfPos_def (m α β : ℝ) (hm : 0 < m) (hα : 0 < α) (hβ : 0 < β) :
    berezinCommutatorOfPos m α β hm hα hβ = (berezinTransformCLMOfPos m α hm hα).comp
      (berezinTransformCLMOfPos m β hm hβ) - (berezinTransformCLMOfPos m β hm hβ).comp
        (berezinTransformCLMOfPos m α hm hα) := by rw [berezinCommutatorOfPos]

/-- Agreement of `berezinTransformCLMOfPos` with `berezinTransformCLM` when `2 ≤ m`. -/
theorem berezinTransformCLMOfPos_eq_berezinTransformCLM {m α : ℝ} (hm : 2 ≤ m) (hα : 0 < α) :
    berezinTransformCLMOfPos m α (by linarith) hα = berezinTransformCLM m α hm hα := by
  simp [berezinTransformCLMOfPos, hm]

/-- Agreement of `berezinCommutatorOfPos` with `berezinCommutator` when `2 ≤ m`. -/
theorem berezinCommutatorOfPos_eq_berezinCommutator {m α β : ℝ} (hm : 2 ≤ m) (hα : 0 < α)
    (hβ : 0 < β) : berezinCommutatorOfPos m α β (by linarith) hα hβ =
      berezinCommutator m α β hm hα hβ := by
  simp only [berezinCommutatorOfPos_def, berezinCommutator_def,
    berezinTransformCLMOfPos_eq_berezinTransformCLM hm]

/-- At `m = 2`, `berezinCommutatorOfPos` vanishes identically on `L²(ℂ, dA)`. -/
theorem berezinCommutatorOfPos_two_eq_zero {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    berezinCommutatorOfPos 2 α β zero_lt_two hα hβ = 0 := by rw
  [berezinCommutatorOfPos_eq_berezinCommutator le_rfl hα hβ, berezinCommutator_two_eq_zero hα hβ]
end
end
end Papers.arxiv_2610_33937
