module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nangao Zhang, "Stability threshold of the
   Poiseuille flow in 2D Navier-Stokes Boussinesq equations", arXiv:2610.07598,
   https://arxiv.org/abs/2610.07598. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2610.07598/README.md.
-/

public import Papers.arxiv_2610_07598.FunctionalInequalities

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.PSeries
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# `A₁ / A₂` Frequency Partition, `p`-Series Bounds (`m > 1 / 2`), and Discrete Convolutions

Frequency-partition bounds for `\eqref{A1}`, integer `p`-series convergence for `m > 1 / 2`,
conjugate-symmetry norms of horizontal Fourier modes, and discrete Cauchy-Schwarz / Hölder / Young
convolution inequalities on `ℤ \ {0}` for Nangao Zhang, *Stability threshold of the Poiseuille flow
in 2D Navier-Stokes Boussinesq equations* (`arXiv:2610.07598`, `arXiv:2610.07598v1`), under
standard Lean axioms.

## Main declarations

* `inFreqA1_or_inFreqA2`, `InFreqA1.abs_le`, `InFreqA1.le_abs`, `InFreqA2.lt_abs`,
  `InFreqA2.abs_lt_three`: frequency-partition bounds on `A₁` and `A₂`.
* `summable_abs_int_rpow`: convergence of `∑'_{k ≠ 0} |k|^{-2m}` for `m > 1 / 2`.
* `yNorm_xMode_neg`, `yNorm_dyFun_xMode_neg`, `yNorm_y_xMode_neg`: `(-k)` symmetry of mode norms.
* `tsum_cauchySchwarz_nonzero`, `tsum_l1_le_pSeries_mul_sobolev`, `tsum_holder_one_third`,
  `tsum_young_l2_l2_l1`, `tsum_young_l2_l1_l2`: discrete harmonic analysis estimates on `ℤ \ {0}`.

## Source correspondence

Corresponds to `arXiv:2610.07598` (`arXiv:2610.07598v1`):
* Section 4, frequency decomposition `\eqref{A1}`, discrete Young / Cauchy-Schwarz convolution
  estimates, and `m > 1 / 2` Sobolev embeddings.
-/

public section

namespace Papers.arxiv_2610_07598

open MeasureTheory Set Complex

/-! ### `A₁ / A₂` Frequency Partition, `p`-Series (`m > 1/2`), and Discrete Young Bounds -/

theorem inFreqA1_or_inFreqA2 {k l : ℤ} (hk : k ≠ 0) (hl : l ≠ 0) (hkl : k ≠ l) :
    InFreqA1 k l ∨ InFreqA2 k l := by
  rcases le_or_gt (2 * |k - l|) |l| with h | h
  · exact Or.inl (inFreqA1_iff k l |>.mpr ⟨hk, hl, hkl, h⟩)
  · exact Or.inr (inFreqA2_iff k l |>.mpr ⟨hk, hl, hkl, h⟩)

theorem InFreqA1.abs_le {k l : ℤ} (h : InFreqA1 k l) :
    |(k : ℝ)| ≤ (3 / 2 : ℝ) * |(l : ℝ)| := by
  have h2 : 2 * |k - l| ≤ |l| := (inFreqA1_iff k l |>.mp h).2.2.2
  have h2R : (2 : ℝ) * |(k : ℝ) - (l : ℝ)| ≤ |(l : ℝ)| := by exact_mod_cast h2
  have htri : |(k : ℝ)| ≤ |(k : ℝ) - (l : ℝ)| + |(l : ℝ)| := by
    simpa [sub_add_cancel] using abs_add_le ((k : ℝ) - (l : ℝ)) (l : ℝ)
  linarith

theorem InFreqA1.le_abs {k l : ℤ} (h : InFreqA1 k l) :
    |(l : ℝ)| ≤ 2 * |(k : ℝ)| := by
  have h2 : 2 * |k - l| ≤ |l| := (inFreqA1_iff k l |>.mp h).2.2.2
  have h2R : (2 : ℝ) * |(k : ℝ) - (l : ℝ)| ≤ |(l : ℝ)| := by exact_mod_cast h2
  have htri : |(l : ℝ)| ≤ |(k : ℝ) - (l : ℝ)| + |(k : ℝ)| := by
    have htri0 : |(l : ℝ)| ≤ |(l : ℝ) - (k : ℝ)| + |(k : ℝ)| := by
      simpa [sub_add_cancel] using abs_add_le ((l : ℝ) - (k : ℝ)) (k : ℝ)
    rwa [abs_sub_comm] at htri0
  linarith

theorem InFreqA2.lt_abs {k l : ℤ} (h : InFreqA2 k l) :
    |(l : ℝ)| < 2 * |((k - l : ℤ) : ℝ)| := by
  have hlt : |l| < 2 * |k - l| := (inFreqA2_iff k l |>.mp h).2.2.2
  exact_mod_cast hlt

theorem InFreqA2.abs_lt_three {k l : ℤ} (h : InFreqA2 k l) :
    |(k : ℝ)| < 3 * |((k - l : ℤ) : ℝ)| := by
  have hlt : |(l : ℝ)| < 2 * |((k - l : ℤ) : ℝ)| := h.lt_abs
  have htri : |(k : ℝ)| ≤ |((k - l : ℤ) : ℝ)| + |(l : ℝ)| := by
    push_cast
    simpa [sub_add_cancel] using abs_add_le ((k : ℝ) - (l : ℝ)) (l : ℝ)
  linarith

/-- Convergent `p`-series `∑'_{k ≠ 0} |k|^{-2m}` for `m > 1 / 2`. -/
theorem summable_abs_int_rpow {m : ℝ} (hm : 1 / 2 < m) :
    Summable (fun k : {k : ℤ // k ≠ 0} ↦ |(k.1 : ℝ)| ^ (-2 * m)) := by
  have hp : 1 < 2 * m := by linarith
  have hnat : Summable (fun n : ℕ ↦ ((n : ℝ) ^ (2 * m))⁻¹) :=
    Real.summable_nat_rpow_inv.mpr hp
  have hint : Summable (fun k : ℤ ↦ |(k : ℝ)| ^ (-2 * m)) := by
    rw [summable_int_iff_summable_nat_and_neg]
    refine ⟨?_, ?_⟩
    · refine hnat.congr fun n ↦ ?_
      push_cast
      rw [abs_of_nonneg (Nat.cast_nonneg n), ← Real.rpow_neg (Nat.cast_nonneg n)]
      ring_nf
    · refine hnat.congr fun n ↦ ?_
      push_cast
      rw [abs_neg, abs_of_nonneg (Nat.cast_nonneg n), ← Real.rpow_neg (Nat.cast_nonneg n)]
      ring_nf
  exact hint.subtype (fun k : ℤ ↦ k ≠ 0)

theorem yNorm_xMode_neg (D : VerticalDomain) (f : Torus2Pi → ℝ → ℝ) (k : ℤ) :
    yNorm D (xMode f (-k)) = yNorm D (xMode f k) := by
  rw [yNorm_def, yNorm_def, yNormSq_def, yNormSq_def]
  congr 2
  ext y
  rw [xMode_neg f k y, Complex.norm_conj]

theorem yNorm_dyFun_xMode_neg (D : VerticalDomain) (f : Torus2Pi → ℝ → ℝ) (k : ℤ) :
    yNorm D (dyFun (xMode f (-k))) = yNorm D (dyFun (xMode f k)) := by
  rw [yNorm_def, yNorm_def, yNormSq_def, yNormSq_def]
  congr 2
  ext y
  rw [dyFun_xMode_neg f k y, Complex.norm_conj]

theorem yNorm_y_xMode_neg (D : VerticalDomain) (f : Torus2Pi → ℝ → ℝ) (k : ℤ) :
    yNorm D (fun y ↦ (y : ℂ) * xMode f (-k) y) = yNorm D (fun y ↦ (y : ℂ) * xMode f k y) := by
  rw [yNorm_def, yNorm_def, yNormSq_def, yNormSq_def]
  congr 2
  ext y
  rw [xMode_neg f k y, norm_mul, norm_mul, Complex.norm_conj]

/-- Cauchy-Schwarz inequality on `ℤ \ {0}`:
`∑'_{k ≠ 0} x(k) y(k) ≤ √(∑'_{k ≠ 0} x(k)²) √(∑'_{k ≠ 0} y(k)²)`. -/
theorem tsum_cauchySchwarz_nonzero {x y : {k : ℤ // k ≠ 0} → ℝ}
    (hx : ∀ k, 0 ≤ x k) (hy : ∀ k, 0 ≤ y k)
    (hx2 : Summable fun k ↦ x k ^ 2) (hy2 : Summable fun k ↦ y k ^ 2) :
    Summable (fun k ↦ x k * y k) ∧
      ∑' k, x k * y k ≤ Real.sqrt (∑' k, x k ^ 2) * Real.sqrt (∑' k, y k ^ 2) := by
  have h := Real.summable_and_inner_le_Lp_mul_Lq_tsum_of_nonneg Real.HolderConjugate.two_two hx hy
    (by simpa using hx2) (by simpa using hy2)
  refine ⟨h.1, ?_⟩
  simpa [Real.sqrt_eq_rpow] using h.2

/-- Sobolev `ℓ¹ ↪ ℓ^{2,m}` embedding on `ℤ \ {0}` for `m > 1 / 2`. -/
theorem tsum_l1_le_pSeries_mul_sobolev {m : ℝ} (hm : 1 / 2 < m)
    {c : ℤ → ℝ} (hc : ∀ k, 0 ≤ c k)
    (hc_sum : Summable fun k : {k : ℤ // k ≠ 0} ↦ |(k.1 : ℝ)| ^ (2 * m) * c k.1 ^ 2) :
    Summable (fun k : {k : ℤ // k ≠ 0} ↦ c k.1) ∧
      ∑' k : {k : ℤ // k ≠ 0}, c k.1 ≤
        Real.sqrt (∑' k : {k : ℤ // k ≠ 0}, |(k.1 : ℝ)| ^ (-2 * m)) *
          Real.sqrt (∑' k : {k : ℤ // k ≠ 0}, |(k.1 : ℝ)| ^ (2 * m) * c k.1 ^ 2) := by
  let x : {k : ℤ // k ≠ 0} → ℝ := fun k ↦ |(k.1 : ℝ)| ^ (-m)
  let y : {k : ℤ // k ≠ 0} → ℝ := fun k ↦ |(k.1 : ℝ)| ^ m * c k.1
  have hx : ∀ k, 0 ≤ x k := fun k ↦ by positivity
  have hy : ∀ k, 0 ≤ y k := fun k ↦ mul_nonneg (by positivity) (hc k.1)
  have hx_eq : (fun k : {k : ℤ // k ≠ 0} ↦ x k ^ 2) = fun k ↦ |(k.1 : ℝ)| ^ (-2 * m) := by
    ext k
    dsimp [x]
    rw [← Real.rpow_natCast (|(k.1 : ℝ)| ^ (-m)) 2, Nat.cast_ofNat, ← Real.rpow_mul (abs_nonneg _)]
    ring_nf
  have hy_eq : (fun k : {k : ℤ // k ≠ 0} ↦ y k ^ 2) =
      fun k ↦ |(k.1 : ℝ)| ^ (2 * m) * c k.1 ^ 2 := by
    ext k
    dsimp [y]
    rw [mul_pow, ← Real.rpow_natCast (|(k.1 : ℝ)| ^ m) 2, Nat.cast_ofNat,
      ← Real.rpow_mul (abs_nonneg _), mul_comm m 2]
  have hx2 : Summable fun k ↦ x k ^ 2 := hx_eq ▸ summable_abs_int_rpow hm
  have hy2 : Summable fun k ↦ y k ^ 2 := hy_eq ▸ hc_sum
  have hcs := tsum_cauchySchwarz_nonzero hx hy hx2 hy2
  have hprod_eq : (fun k : {k : ℤ // k ≠ 0} ↦ x k * y k) = fun k ↦ c k.1 := by
    ext k
    have hk_pos : 0 < |(k.1 : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr k.2)
    dsimp [x, y]
    rw [← mul_assoc, ← Real.rpow_add hk_pos, neg_add_cancel, Real.rpow_zero, one_mul]
  rw [hprod_eq, hx_eq, hy_eq] at hcs
  exact hcs

/-- Discrete Hölder interpolation `∑ (u k)^(1/3) (v k)^(2/3) ≤ (∑ u k)^(1/3) (∑ v k)^(2/3)`
on `ℤ \ {0}`. -/
theorem tsum_holder_one_third {u v : {k : ℤ // k ≠ 0} → ℝ}
    (hu : ∀ k, 0 ≤ u k) (hv : ∀ k, 0 ≤ v k)
    (hu_sum : Summable u) (hv_sum : Summable v) :
    Summable (fun k ↦ u k ^ (1 / 3 : ℝ) * v k ^ (2 / 3 : ℝ)) ∧
      ∑' k, u k ^ (1 / 3 : ℝ) * v k ^ (2 / 3 : ℝ) ≤
        (∑' k, u k) ^ (1 / 3 : ℝ) * (∑' k, v k) ^ (2 / 3 : ℝ) := by
  have hpq : Real.HolderConjugate 3 (3 / 2 : ℝ) := by
    rw [Real.holderConjugate_iff]
    norm_num
  let f : {k : ℤ // k ≠ 0} → ℝ := fun k ↦ u k ^ (1 / 3 : ℝ)
  let g : {k : ℤ // k ≠ 0} → ℝ := fun k ↦ v k ^ (2 / 3 : ℝ)
  have hf : ∀ k, 0 ≤ f k := fun k ↦ Real.rpow_nonneg (hu k) _
  have hg : ∀ k, 0 ≤ g k := fun k ↦ Real.rpow_nonneg (hv k) _
  have hf3 : (fun k ↦ f k ^ (3 : ℝ)) = u := by
    ext k
    dsimp [f]
    rw [← Real.rpow_mul (hu k)]
    norm_num
  have hg32 : (fun k ↦ g k ^ (3 / 2 : ℝ)) = v := by
    ext k
    dsimp [g]
    rw [← Real.rpow_mul (hv k)]
    norm_num
  have h := Real.summable_and_inner_le_Lp_mul_Lq_tsum_of_nonneg hpq hf hg
    (hf3.symm ▸ hu_sum) (hg32.symm ▸ hv_sum)
  refine ⟨h.1, ?_⟩
  have h2 := h.2
  simp only [f, g] at h2
  have hr1 : (fun i : {k : ℤ // k ≠ 0} ↦ (u i ^ (1 / 3 : ℝ)) ^ (3 : ℝ)) = u := hf3
  have hr2 : (fun i : {k : ℤ // k ≠ 0} ↦ (v i ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ)) = v := hg32
  rw [hr1, hr2] at h2
  simpa only [one_div, show (3 / 2 : ℝ)⁻¹ = 2 / 3 by norm_num] using h2

/-- Discrete Young convolution inequality `ℓ² * ℓ² * ℓ¹` on `(k, l) ∈ (ℤ \ {0})²` with `k ≠ l`:
`∑_{k ≠ l} a(k) b(l) c(k - l) ≤ (∑_{r ≠ 0} c(r)) √(∑ a(k)²) √(∑ b(l)²)`. -/
theorem tsum_young_l2_l2_l1 {a b c : ℤ → ℝ}
    (ha : ∀ k, 0 ≤ a k) (hb : ∀ l, 0 ≤ b l) (hc : ∀ r, 0 ≤ c r)
    (ha2 : Summable fun k : {k : ℤ // k ≠ 0} ↦ a k.1 ^ 2)
    (hb2 : Summable fun l : {l : ℤ // l ≠ 0} ↦ b l.1 ^ 2)
    (hc1 : Summable fun r : {r : ℤ // r ≠ 0} ↦ c r.1) :
    Summable (fun p : {k : ℤ // k ≠ 0} × {l : ℤ // l ≠ 0} ↦
        if p.1.1 = p.2.1 then 0 else a p.1.1 * b p.2.1 * c (p.1.1 - p.2.1)) ∧
      ∑' p : {k : ℤ // k ≠ 0} × {l : ℤ // l ≠ 0},
          (if p.1.1 = p.2.1 then 0 else a p.1.1 * b p.2.1 * c (p.1.1 - p.2.1)) ≤
        (∑' r : {r : ℤ // r ≠ 0}, c r.1) *
          Real.sqrt (∑' k : {k : ℤ // k ≠ 0}, a k.1 ^ 2) *
            Real.sqrt (∑' l : {l : ℤ // l ≠ 0}, b l.1 ^ 2) := by
  let NZ := {k : ℤ // k ≠ 0}
  let F : NZ × NZ → ℝ := fun p ↦
    if p.1.1 = p.2.1 then 0 else a p.1.1 * b p.2.1 * c (p.1.1 - p.2.1)
  have hF_nonneg : ∀ p, 0 ≤ F p := fun p ↦ by
    dsimp [F]
    split_ifs <;> positivity [ha p.1.1, hb p.2.1, hc (p.1.1 - p.2.1)]
  let S2 : NZ × NZ → ℝ := fun q ↦
    c q.1.1 * (if q.1.1 + q.2.1 = 0 then 0 else a (q.1.1 + q.2.1) * b q.2.1)
  have hS2_nn : ∀ q, 0 ≤ S2 q := fun q ↦ by
    dsimp [S2]
    split_ifs <;> positivity [hc q.1.1, ha (q.1.1 + q.2.1), hb q.2.1]
  have hS2_row : ∀ r : NZ,
      Summable (fun l : NZ ↦ S2 (r, l)) ∧
        ∑' l : NZ, S2 (r, l) ≤
          c r.1 * (Real.sqrt (∑' k : NZ, a k.1 ^ 2) * Real.sqrt (∑' l : NZ, b l.1 ^ 2)) := by
    intro r
    let aShift : NZ → ℝ := fun l ↦ if r.1 + l.1 = 0 then 0 else a (r.1 + l.1)
    have haShift_nn : ∀ l, 0 ≤ aShift l := fun l ↦ by
      dsimp [aShift]; split_ifs <;> [exact le_rfl; exact ha _]
    let sR : Set NZ := {l : NZ | r.1 + l.1 ≠ 0}
    let inc : sR ↪ NZ :=
      { toFun := fun l ↦ ⟨r.1 + l.1.1, l.2⟩
        inj' := fun l₁ l₂ h ↦ by
          ext1; ext1
          have hval := congrArg Subtype.val h
          dsimp at hval
          linarith }
    have haShift_sub : Summable ((fun l : NZ ↦ aShift l ^ 2) ∘ Subtype.val : sR → ℝ) := by
      have h1 := ha2.comp_injective inc.injective
      refine h1.congr fun l ↦ ?_
      change a (r.1 + l.1.1) ^ 2 = aShift l.1 ^ 2
      dsimp [aShift]
      rw [ite_eq_right l.2]
    have haShift2 : Summable fun l : NZ ↦ aShift l ^ 2 := by
      refine ((summable_subtype_iff_indicator (s := sR)).mp haShift_sub).congr fun l ↦ ?_
      by_cases h0 : r.1 + l.1 = 0 <;> simp [sR, aShift, Set.indicator, h0]
    have haShift_sum_le : ∑' l : NZ, aShift l ^ 2 ≤ ∑' k : NZ, a k.1 ^ 2 := by
      refine Real.tsum_le_of_sum_le (fun _ ↦ sq_nonneg _) fun s ↦ ?_
      classical
      let f_inc : NZ → NZ := fun l ↦ if h : r.1 + l.1 = 0 then l else ⟨r.1 + l.1, h⟩
      let s₁ : Finset NZ := s.filter fun l ↦ r.1 + l.1 ≠ 0
      have hinj : ∀ l₁ ∈ s₁, ∀ l₂ ∈ s₁, f_inc l₁ = f_inc l₂ → l₁ = l₂ := by
        intro l₁ hl₁ l₂ hl₂ heq
        have h1 : r.1 + l₁.1 ≠ 0 := (Finset.mem_filter.mp hl₁).2
        have h2 : r.1 + l₂.1 ≠ 0 := (Finset.mem_filter.mp hl₂).2
        have hval := congrArg Subtype.val heq
        dsimp [f_inc] at hval
        rw [dite_eq_right h1, dite_eq_right h2] at hval
        ext1
        linarith
      calc
        ∑ l ∈ s, aShift l ^ 2 = ∑ l ∈ s₁, aShift l ^ 2 := by
          rw [← Finset.sum_filter_add_sum_filter_not s (fun l ↦ r.1 + l.1 ≠ 0)]
          have h0 : ∑ l ∈ s.filter (fun l ↦ ¬ r.1 + l.1 ≠ 0), aShift l ^ 2 = 0 := by
            refine Finset.sum_eq_zero fun l hl ↦ ?_
            have hl0 : r.1 + l.1 = 0 := not_not.mp (Finset.mem_filter.mp hl).2
            dsimp [aShift]; simp [hl0]
          rw [h0, add_zero]
        _ = ∑ l ∈ s₁, a (f_inc l).1 ^ 2 := by
          refine Finset.sum_congr rfl fun l hl ↦ ?_
          have hne : r.1 + l.1 ≠ 0 := (Finset.mem_filter.mp hl).2
          dsimp [aShift, f_inc]
          split_ifs with h0
          · exact (hne h0).elim
          · rfl
        _ = ∑ k ∈ s₁.image f_inc, a k.1 ^ 2 :=
          (Finset.sum_image (f := fun k : NZ ↦ a k.1 ^ 2) hinj).symm
        _ ≤ ∑' k : NZ, a k.1 ^ 2 := ha2.sum_le_tsum (s₁.image f_inc) (fun _ _ ↦ sq_nonneg _)
    have hcs := tsum_cauchySchwarz_nonzero haShift_nn (fun l ↦ hb l.1) haShift2 hb2
    have hS2_eq : (fun l : NZ ↦ S2 (r, l)) = fun l ↦ c r.1 * (aShift l * b l.1) := by
      ext l
      dsimp [S2, aShift]
      split_ifs <;> ring
    rw [hS2_eq]
    refine ⟨hcs.1.mul_left (c r.1), ?_⟩
    rw [tsum_mul_left]
    refine mul_le_mul_of_nonneg_left ?_ (hc r.1)
    refine hcs.2.trans ?_
    gcongr
  have hS2_col_sum : Summable fun r : NZ ↦ ∑' l : NZ, S2 (r, l) := by
    have hdom : ∀ r : NZ,
        ‖∑' l : NZ, S2 (r, l)‖ ≤
          c r.1 * (Real.sqrt (∑' k : NZ, a k.1 ^ 2) * Real.sqrt (∑' l : NZ, b l.1 ^ 2)) := by
      intro r
      rw [Real.norm_of_nonneg (tsum_nonneg fun l ↦ hS2_nn (r, l))]
      exact (hS2_row r).2
    exact Summable.of_norm_bounded
      (hc1.mul_right (Real.sqrt (∑' k : NZ, a k.1 ^ 2) * Real.sqrt (∑' l : NZ, b l.1 ^ 2)))
      hdom
  have hS2_prod : Summable S2 :=
    (summable_prod_of_nonneg hS2_nn).mpr ⟨fun r ↦ (hS2_row r).1, hS2_col_sum⟩
  have hS2_bound : ∑' q : NZ × NZ, S2 q ≤
      (∑' r : NZ, c r.1) * Real.sqrt (∑' k : NZ, a k.1 ^ 2) *
        Real.sqrt (∑' l : NZ, b l.1 ^ 2) := by
    rw [hS2_prod.tsum_prod' fun r ↦ (hS2_row r).1]
    have hle : ∑' r : NZ, ∑' l : NZ, S2 (r, l) ≤
        ∑' r : NZ, c r.1 *
          (Real.sqrt (∑' k : NZ, a k.1 ^ 2) * Real.sqrt (∑' l : NZ, b l.1 ^ 2)) :=
      Summable.tsum_mono hS2_col_sum
        (hc1.mul_right (Real.sqrt (∑' k : NZ, a k.1 ^ 2) * Real.sqrt (∑' l : NZ, b l.1 ^ 2)))
        fun r ↦ (hS2_row r).2
    rw [tsum_mul_right] at hle
    linarith [hle]
  have hF_sum_eq : Summable F ∧ ∑' p : NZ × NZ, F p = ∑' q : NZ × NZ, S2 q := by
    let s₁ : Set (NZ × NZ) := {p : NZ × NZ | p.1.1 ≠ p.2.1}
    let s₂ : Set (NZ × NZ) := {q : NZ × NZ | q.1.1 + q.2.1 ≠ 0}
    let e : s₁ ≃ s₂ :=
      { toFun := fun p ↦ ⟨⟨⟨p.1.1.1 - p.1.2.1, sub_ne_zero.mpr p.2⟩, p.1.2⟩, by
          change (p.1.1.1 - p.1.2.1) + p.1.2.1 ≠ 0
          simpa [sub_add_cancel] using p.1.1.2⟩
        invFun := fun q ↦ ⟨⟨⟨q.1.1.1 + q.1.2.1, q.2⟩, q.1.2⟩, by
          change q.1.1.1 + q.1.2.1 ≠ q.1.2.1
          intro heq
          apply q.1.1.2
          linarith⟩
        left_inv := fun ⟨⟨⟨k, hk⟩, ⟨l, hl⟩⟩, hkl⟩ ↦ by ext <;> simp
        right_inv := fun ⟨⟨⟨r, hr⟩, ⟨l, hl⟩⟩, hrl⟩ ↦ by ext <;> simp }
    have hS2_sub : Summable (S2 ∘ Subtype.val : s₂ → ℝ) := hS2_prod.subtype (· ∈ s₂)
    have hF_sub : Summable (F ∘ Subtype.val : s₁ → ℝ) := by
      refine (e.summable_iff.mpr hS2_sub).congr fun p ↦ ?_
      change S2 (e p).1 = F p.1
      dsimp [F, S2, e]
      have hne1 : p.1.1.1 ≠ p.1.2.1 := p.2
      have hne2 : (p.1.1.1 - p.1.2.1) + p.1.2.1 ≠ 0 := by
        simpa [sub_add_cancel] using p.1.1.2
      rw [ite_eq_right hne1, ite_eq_right hne2, sub_add_cancel]
      ring
    have hF_summ : Summable F := by
      refine ((summable_subtype_iff_indicator (s := s₁)).mp hF_sub).congr fun p ↦ ?_
      by_cases hkl : p.1.1 = p.2.1 <;> simp [s₁, F, Set.indicator, hkl]
    have hF_tsum : ∑' p : NZ × NZ, F p = ∑' p : s₁, F p.1 := by
      rw [tsum_subtype s₁ F]
      congr 1; ext p
      by_cases hkl : p.1.1 = p.2.1 <;> simp [s₁, F, Set.indicator, hkl]
    have hS2_tsum : ∑' q : NZ × NZ, S2 q = ∑' q : s₂, S2 q.1 := by
      rw [tsum_subtype s₂ S2]
      congr 1; ext q
      by_cases h0 : q.1.1 + q.2.1 = 0 <;> simp [s₂, S2, Set.indicator, h0]
    have he_tsum : ∑' p : s₁, F p.1 = ∑' q : s₂, S2 q.1 := by
      rw [← e.tsum_eq (fun q : s₂ ↦ S2 q.1)]
      congr 1; ext p
      dsimp [F, S2, e]
      have hne1 : p.1.1.1 ≠ p.1.2.1 := p.2
      have hne2 : (p.1.1.1 - p.1.2.1) + p.1.2.1 ≠ 0 := by
        simpa [sub_add_cancel] using p.1.1.2
      rw [ite_eq_right hne1, ite_eq_right hne2, sub_add_cancel]
      ring
    exact ⟨hF_summ, hF_tsum.trans (he_tsum.trans hS2_tsum.symm)⟩
  exact ⟨hF_sum_eq.1, hF_sum_eq.2 ▸ hS2_bound⟩

/-- Symmetric discrete Young convolution inequality `ℓ² * ℓ¹ * ℓ²` on `(k, l) ∈ (ℤ \ {0})²` with
`k ≠ l`: `∑_{k ≠ l} a(k) b(l) c(k - l) ≤ (∑_{l ≠ 0} b(l)) √(∑ a(k)²) √(∑ c(r)²)`. -/
theorem tsum_young_l2_l1_l2 {a b c : ℤ → ℝ}
    (ha : ∀ k, 0 ≤ a k) (hb : ∀ l, 0 ≤ b l) (hc : ∀ r, 0 ≤ c r)
    (ha2 : Summable fun k : {k : ℤ // k ≠ 0} ↦ a k.1 ^ 2)
    (hb1 : Summable fun l : {l : ℤ // l ≠ 0} ↦ b l.1)
    (hc2 : Summable fun r : {r : ℤ // r ≠ 0} ↦ c r.1 ^ 2) :
    Summable (fun p : {k : ℤ // k ≠ 0} × {l : ℤ // l ≠ 0} ↦
        if p.1.1 = p.2.1 then 0 else a p.1.1 * b p.2.1 * c (p.1.1 - p.2.1)) ∧
      ∑' p : {k : ℤ // k ≠ 0} × {l : ℤ // l ≠ 0},
          (if p.1.1 = p.2.1 then 0 else a p.1.1 * b p.2.1 * c (p.1.1 - p.2.1)) ≤
        (∑' l : {l : ℤ // l ≠ 0}, b l.1) *
          Real.sqrt (∑' k : {k : ℤ // k ≠ 0}, a k.1 ^ 2) *
            Real.sqrt (∑' r : {r : ℤ // r ≠ 0}, c r.1 ^ 2) := by
  let NZ := {k : ℤ // k ≠ 0}
  let F : NZ × NZ → ℝ := fun p ↦
    if p.1.1 = p.2.1 then 0 else a p.1.1 * b p.2.1 * c (p.1.1 - p.2.1)
  let G : NZ × NZ → ℝ := fun q ↦
    if q.1.1 = q.2.1 then 0 else a q.1.1 * c q.2.1 * b (q.1.1 - q.2.1)
  have hY := tsum_young_l2_l2_l1 ha hc hb ha2 hc2 hb1
  let s₁ : Set (NZ × NZ) := {p : NZ × NZ | p.1.1 ≠ p.2.1}
  let s₂ : Set (NZ × NZ) := {q : NZ × NZ | q.1.1 ≠ q.2.1}
  let e : s₁ ≃ s₂ :=
    { toFun := fun p ↦ ⟨⟨p.1.1, ⟨p.1.1.1 - p.1.2.1, sub_ne_zero.mpr p.2⟩⟩, by
        change p.1.1.1 ≠ p.1.1.1 - p.1.2.1
        intro heq; apply p.1.2.2; linarith⟩
      invFun := fun q ↦ ⟨⟨q.1.1, ⟨q.1.1.1 - q.1.2.1, sub_ne_zero.mpr q.2⟩⟩, by
        change q.1.1.1 ≠ q.1.1.1 - q.1.2.1
        intro heq; apply q.1.2.2; linarith⟩
      left_inv := fun ⟨⟨⟨k, hk⟩, ⟨l, hl⟩⟩, hkl⟩ ↦ by ext <;> simp
      right_inv := fun ⟨⟨⟨k, hk⟩, ⟨r, hr⟩⟩, hkr⟩ ↦ by ext <;> simp }
  have hG_sub : Summable (G ∘ Subtype.val : s₂ → ℝ) := hY.1.subtype (· ∈ s₂)
  have hF_sub : Summable (F ∘ Subtype.val : s₁ → ℝ) := by
    refine (e.summable_iff.mpr hG_sub).congr fun p ↦ ?_
    change G (e p).1 = F p.1
    dsimp [F, G, e]
    have hne1 : p.1.1.1 ≠ p.1.2.1 := p.2
    have hne2 : p.1.1.1 ≠ p.1.1.1 - p.1.2.1 := by
      intro heq; apply p.1.2.2; linarith
    rw [ite_eq_right hne1, ite_eq_right hne2]
    have hsub : p.1.1.1 - (p.1.1.1 - p.1.2.1) = p.1.2.1 := by ring
    rw [hsub]
    ring
  have hF_summ : Summable F := by
    refine ((summable_subtype_iff_indicator (s := s₁)).mp hF_sub).congr fun p ↦ ?_
    by_cases hkl : p.1.1 = p.2.1 <;> simp [s₁, F, Set.indicator, hkl]
  have hF_eq_G : ∑' p : NZ × NZ, F p = ∑' q : NZ × NZ, G q := by
    have h1 : ∑' p : NZ × NZ, F p = ∑' p : s₁, F p.1 := by
      rw [tsum_subtype s₁ F]
      congr 1; ext p
      by_cases hkl : p.1.1 = p.2.1 <;> simp [s₁, F, Set.indicator, hkl]
    have h2 : ∑' q : NZ × NZ, G q = ∑' q : s₂, G q.1 := by
      rw [tsum_subtype s₂ G]
      congr 1; ext q
      by_cases hkr : q.1.1 = q.2.1 <;> simp [s₂, G, Set.indicator, hkr]
    have h3 : ∑' p : s₁, F p.1 = ∑' q : s₂, G q.1 := by
      rw [← e.tsum_eq (fun q : s₂ ↦ G q.1)]
      congr 1; ext p
      dsimp [F, G, e]
      have hne1 : p.1.1.1 ≠ p.1.2.1 := p.2
      have hne2 : p.1.1.1 ≠ p.1.1.1 - p.1.2.1 := by
        intro heq; apply p.1.2.2; linarith
      rw [ite_eq_right hne1, ite_eq_right hne2]
      have hsub : p.1.1.1 - (p.1.1.1 - p.1.2.1) = p.1.2.1 := by ring
      rw [hsub]
      ring
    exact h1.trans (h3.trans h2.symm)
  exact ⟨hF_summ, hF_eq_G ▸ hY.2⟩

end Papers.arxiv_2610_07598
