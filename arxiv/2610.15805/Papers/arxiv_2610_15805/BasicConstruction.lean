module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yingying Cai, Cole Jeznach, Xavier Tolsa,
   "Failure of dimension drop for harmonic measure on Ahlfors regular flat boundaries",
   arXiv:2610.15805, https://arxiv.org/abs/2610.15805. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.HarmonicMeasure.ExteriorHarmonicMeasure
public import PaperLib.MeasureTheory.Geometric.MeasureDimension
public import Papers.arxiv_2610_15805.CorrectedGeometry

import Papers.arxiv_2610_15805.Delta12Profiles

/-!
# Basic Construction for the Range $0 < s < 1/3$ and Harmonic-Measure Bridge

Formalization of Section 3 of Cai--Jeznach--Tolsa (`arXiv:2610.15805`): the uncorrected $N$-adic
Chebyshev tree construction (`idDef`), the basic DJJ error bounds (`lemma_basic_error`,
`lem:basic-error`), the key induction lemma (`lemma_basic_ind`, `lem:basic-ind`), the shared
potential-to-harmonic-measure bridge (`treeLimitSet_harmonicMeasure_equiv_and_dim`) identifying
`treeLimitMeasure` with `Complex.exteriorHarmonicMeasureInf` and establishing Borel equivalence
with $\mathcal{H}^s|_K$ and exact Hausdorff dimension $s$, and Theorem `thm:one-third`
(`theorem_one_third`). All results use standard Lean axioms.
-/

public section

namespace Papers.arxiv_2610_15805

open Complex Filter MeasureTheory Real Set
open scoped ENNReal MeasureTheory Topology

/-! ### Uncorrected Deformation and Basic Error Bounds (`lem:basic-error`) -/

section BasicError

/-- The trivial (identity) deformation family `Q n w t = t` for the basic construction. -/
def idDef (N : ℕ) : ∀ k, (Fin k → Fin N) → ℝ → ℝ := fun _ _ t ↦ t

/-- Definitional formula for `idDef`. -/
@[simp] theorem idDef_apply (N k : ℕ) (w : Fin k → Fin N) (t : ℝ) : idDef N k w t = t := by rfl

private lemma idDef_bdd (N : ℕ) (k : ℕ) (w : Fin k → Fin N) (j : Fin N) :
    |idDef N k w (chebNode N j)| ≤ 2 :=
  (abs_chebNode_le_one j).trans (by norm_num)

private lemma idDef_bilip (N : ℕ) (k : ℕ) (w : Fin k → Fin N) (j l : Fin N) :
    |chebNode N j - chebNode N l| / 2 ≤
        |idDef N k w (chebNode N j) - idDef N k w (chebNode N l)| ∧
      |idDef N k w (chebNode N j) - idDef N k w (chebNode N l)| ≤
        2 * |chebNode N j - chebNode N l| := by
  simp only [idDef_apply]
  exact ⟨by linarith [abs_nonneg (chebNode N j - chebNode N l)],
    by linarith [abs_nonneg (chebNode N j - chebNode N l)]⟩

private lemma abs_log_abs_one_add_sub_le {u : ℝ} (hu : |u| ≤ 1 / 2) :
    |Real.log |1 + u| - u| ≤ 2 * u ^ 2 := by
  have h := abs_log_abs_one_add_sub_sum_le (K := 1) hu
  simpa [Finset.Icc_self, Finset.sum_singleton, sq_abs] using h

private lemma abs_log_abs_one_add_le {u : ℝ} (hu : |u| ≤ 1 / 2) :
    |(Real.log |1 + u|)| ≤ 2 * |u| := by
  have h1 := abs_log_abs_one_add_sub_le hu
  have h2 := abs_add_le (Real.log |1 + u| - u) u
  rw [sub_add_cancel] at h2
  have hsq : u ^ 2 ≤ (1 / 2) * |u| := by
    rw [← sq_abs u, sq]
    exact mul_le_mul_of_nonneg_right hu (abs_nonneg u)
  linarith

private lemma exists_large_N_one_third {s C : ℝ} (hs0 : 0 < s) (hs1 : s < 1 / 3) (hC : 0 < C) :
    ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ {N : ℕ}, N₀ ≤ N → ∀ {r : ℝ}, 0 < r → (N : ℝ) * r ^ s = 1 →
      (N : ℝ) ^ 3 * r ≤ C := by
  have hα : 0 < 1 / s - 3 := by
    have : 3 < 1 / s := (lt_div_iff₀ hs0).mpr (by linarith)
    linarith
  have htend : Tendsto (fun N : ℕ ↦ (N : ℝ) ^ (-(1 / s - 3))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hα).comp tendsto_natCast_atTop_atTop
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp ((tendsto_order.mp htend).2 C hC)
  refine ⟨max 2 N₁, le_max_left _ _, fun {N} hN {r} hr0 hr ↦ ?_⟩
  have hN2 : 2 ≤ N := (le_max_left _ _).trans hN
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hreq : (N : ℝ) ^ 3 * r = (N : ℝ) ^ (-(1 / s - 3)) := by
    rw [r_eq_rpow_neg_inv hN2 hs0 hr0 hr, ← Real.rpow_natCast (N : ℝ) 3,
      ← Real.rpow_add hNpos]
    congr 1; push_cast; ring
  rw [hreq]
  exact (hN₁ N ((le_max_right _ _).trans hN)).le

private lemma ncaShell_one_eq_image_snoc {N m : ℕ} (p : Fin (m + 1) → Fin N) :
    ncaShell p 1 = (Finset.univ.erase (p (Fin.last m))).image (Fin.snoc (Fin.init p)) := by
  ext y
  rw [mem_ncaShell_iff le_rfl (Nat.succ_pos m), Finset.mem_image]
  constructor
  · rintro ⟨hpre, hne⟩
    refine ⟨y (Fin.last m), Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, ?_⟩
    · simpa [Fin.last] using hne
    · refine (show Fin.snoc (Fin.init p) (y (Fin.last m)) =
          Fin.snoc (Fin.init y) (y (Fin.last m)) by
        congr 1; funext i
        exact (hpre ⟨i.1, by omega⟩ (by dsimp; omega)).symm).trans (Fin.snoc_init_self y)
  · rintro ⟨ℓ, hℓ, rfl⟩
    refine ⟨fun i hi ↦ ?_, ?_⟩
    · have hi' : i.1 < m := by omega
      have hcast : i = Fin.castSucc ⟨i.1, hi'⟩ := Fin.ext rfl
      rw [hcast, Fin.snoc_castSucc, Fin.init_def]
    · have hlast : (⟨m + 1 - 1, by omega⟩ : Fin (m + 1)) = Fin.last m := Fin.ext (by simp)
      rw [hlast, Fin.snoc_last]
      exact (Finset.mem_erase.mp hℓ).1

private lemma sum_ncaShell_one {N m : ℕ} (p : Fin (m + 1) → Fin N) (f : (Fin (m + 1) → Fin N) → ℝ) :
    ∑ y ∈ ncaShell p 1, f y =
      ∑ ℓ ∈ Finset.univ.erase (p (Fin.last m)), f (Fin.snoc (Fin.init p) ℓ) := by
  rw [ncaShell_one_eq_image_snoc, Finset.sum_image]
  intro a _ b _ hab
  have := congrFun hab (Fin.last m)
  simpa using this

private lemma one_le_abs_fin_sub {N : ℕ} {j ℓ : Fin N} (hne : ℓ ≠ j) :
    (1 : ℝ) ≤ |(j : ℝ) - (ℓ : ℝ)| := by
  have hnat : (j : ℕ) ≠ (ℓ : ℕ) := fun h ↦ hne (Fin.ext h.symm)
  rcases lt_or_gt_of_ne hnat with hlt | hgt
  · have hlt' : ((j : ℕ) : ℝ) < ((ℓ : ℕ) : ℝ) := Nat.cast_lt.mpr hlt
    rw [abs_of_neg (sub_neg.mpr hlt')]
    have : ((j : ℕ) : ℝ) + 1 ≤ ((ℓ : ℕ) : ℝ) := by exact_mod_cast hlt
    linarith
  · have hgt' : ((ℓ : ℕ) : ℝ) < ((j : ℕ) : ℝ) := Nat.cast_lt.mpr hgt
    rw [abs_of_pos (sub_pos.mpr hgt')]
    have : ((ℓ : ℕ) : ℝ) + 1 ≤ ((j : ℕ) : ℝ) := by exact_mod_cast hgt
    linarith

private lemma sum_geom_Icc_le {q : ℝ} (hq0 : 0 ≤ q) (hq : q ≤ 1 / 2) (n : ℕ) :
    ∑ ℓ ∈ Finset.Icc 2 n, q ^ ℓ ≤ 2 * q ^ 2 := by
  by_cases hn : n < 2
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]; positivity
  · push Not at hn
    have hsub : ∑ ℓ ∈ Finset.Icc 2 n, q ^ ℓ = q ^ 2 * ∑ k ∈ Finset.range (n - 1), q ^ k := by
      rw [Finset.mul_sum]
      refine Finset.sum_nbij (fun ℓ ↦ ℓ - 2) (fun ℓ hℓ ↦ ?_) (fun a ha b hb hab ↦ ?_)
        (fun k hk ↦ ⟨k + 2, Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hk; omega⟩,
          by dsimp only; omega⟩) (fun ℓ hℓ ↦ ?_)
      · simp only [Finset.mem_Icc] at hℓ; exact Finset.mem_range.mpr (by omega)
      · simp only [Finset.mem_coe, Finset.mem_Icc] at ha hb; dsimp only at hab; omega
      · have hℓ2 : 2 ≤ ℓ := (Finset.mem_Icc.mp hℓ).1
        rw [← pow_add, show 2 + (ℓ - 2) = ℓ by omega]
    rw [hsub]
    have hgeom : ∑ k ∈ Finset.range (n - 1), q ^ k ≤ 2 := by
      have h1 : (1 - q) * ∑ k ∈ Finset.range (n - 1), q ^ k = 1 - q ^ (n - 1) := by
        rw [mul_comm, geom_sum_mul_neg]
      have hnn : 0 ≤ ∑ k ∈ Finset.range (n - 1), q ^ k :=
        Finset.sum_nonneg fun _ _ ↦ pow_nonneg hq0 _
      have hpow : 0 ≤ q ^ (n - 1) := pow_nonneg hq0 _
      nlinarith
    nlinarith [sq_nonneg q]

private lemma delta3_one_parent_le {N m : ℕ} (hN1 : 1 ≤ N) {r : ℝ}
    {a : ∀ k, (Fin k → Fin N) → ℝ} (x : ℝ) (y : Fin (m + 1) → Fin N)
    (hρy_pos : 0 < treeScale r a (m + 1) y)
    (hxy_ne : x - treePt r a (idDef N) (m + 1) y ≠ 0)
    (hrat : treeScale r a (m + 1) y / |x - treePt r a (idDef N) (m + 1) y| ≤ 1 / 2) :
    |∑ l : Fin N, (Real.log |x - treePt r a (idDef N) (m + 2) (Fin.snoc y l)| -
        Real.log |x - treePt r a (idDef N) (m + 1) y|)| ≤
      2 * (N : ℝ) * (treeScale r a (m + 1) y) ^ 2 /
        |x - treePt r a (idDef N) (m + 1) y| ^ 2 := by
  let v : ℝ := x - treePt r a (idDef N) (m + 1) y
  let u : Fin N → ℝ := fun l ↦ -(treeScale r a (m + 1) y * chebNode N l / v)
  have hu_le : ∀ l : Fin N, |u l| ≤ 1 / 2 := fun l ↦ by
    dsimp only [u]; rw [abs_neg, abs_div, abs_mul, abs_of_pos hρy_pos]
    calc treeScale r a (m + 1) y * |chebNode N l| / |v|
        ≤ treeScale r a (m + 1) y * 1 / |v| :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left (abs_chebNode_le_one l) hρy_pos.le) (abs_nonneg v)
      _ = treeScale r a (m + 1) y / |v| := by rw [mul_one]
      _ ≤ 1 / 2 := hrat
  have hlog_eq : ∀ l : Fin N,
      Real.log |x - treePt r a (idDef N) (m + 2) (Fin.snoc y l)| - Real.log |v| =
        Real.log |1 + u l| := fun l ↦ by
    have h1u_ne : 1 + u l ≠ 0 := by have := hu_le l; have := neg_abs_le (u l); linarith
    have hfac : x - treePt r a (idDef N) (m + 2) (Fin.snoc y l) = v * (1 + u l) := by
      rw [treePt_snoc_eq_add_treeScale, idDef_apply]
      dsimp only [v, u]; field_simp [hxy_ne]; ring
    rw [hfac, abs_mul, Real.log_mul (abs_ne_zero.mpr hxy_ne) (abs_ne_zero.mpr h1u_ne),
      add_sub_cancel_left]
  have hu_sum : ∑ l : Fin N, u l = 0 := by
    dsimp only [u]
    have : ∑ l : Fin N, -(treeScale r a (m + 1) y * chebNode N l / v) =
        -(treeScale r a (m + 1) y / v) * ∑ l : Fin N, chebNode N l := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [this, sum_chebNode_eq_zero hN1, mul_zero]
  have hrew : ∑ l : Fin N, (Real.log |x - treePt r a (idDef N) (m + 2) (Fin.snoc y l)| -
        Real.log |v|) = ∑ l : Fin N, (Real.log |1 + u l| - u l) := by
    calc ∑ l : Fin N, (Real.log |x - treePt r a (idDef N) (m + 2) (Fin.snoc y l)| - Real.log |v|)
        = ∑ l : Fin N, Real.log |1 + u l| := Finset.sum_congr rfl fun l _ ↦ hlog_eq l
      _ = ∑ l : Fin N, Real.log |1 + u l| - ∑ l : Fin N, u l := by rw [hu_sum, sub_zero]
      _ = ∑ l : Fin N, (Real.log |1 + u l| - u l) := (Finset.sum_sub_distrib _ _).symm
  rw [hrew]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ l : Fin N, |Real.log |1 + u l| - u l|
      ≤ ∑ l : Fin N, 2 * (u l) ^ 2 :=
        Finset.sum_le_sum fun l _ ↦ abs_log_abs_one_add_sub_le (hu_le l)
    _ ≤ ∑ _l : Fin N, 2 * (treeScale r a (m + 1) y) ^ 2 / |v| ^ 2 := by
        refine Finset.sum_le_sum fun l _ ↦ ?_
        dsimp only [u]; rw [neg_sq, div_pow, mul_pow, ← sq_abs v]
        have hq2 : chebNode N l ^ 2 ≤ 1 := by
          rw [← sq_abs]; nlinarith [abs_chebNode_le_one l, abs_nonneg (chebNode N l)]
        have h1 : (treeScale r a (m + 1) y) ^ 2 * chebNode N l ^ 2 ≤
            (treeScale r a (m + 1) y) ^ 2 * 1 :=
          mul_le_mul_of_nonneg_left hq2 (sq_nonneg _)
        rw [mul_one] at h1
        rw [show 2 * ((treeScale r a (m + 1) y) ^ 2 * chebNode N l ^ 2 / |v| ^ 2) =
          2 * ((treeScale r a (m + 1) y) ^ 2 * chebNode N l ^ 2) / |v| ^ 2 by ring]
        exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
    _ = 2 * (N : ℝ) * (treeScale r a (m + 1) y) ^ 2 / |v| ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

private lemma basic_child_displacement {N m : ℕ} {r : ℝ}
    {a : ∀ k, (Fin k → Fin N) → ℝ} (p : Fin (m + 1) → Fin N) (k : Fin N) :
    treePt r a (idDef N) (m + 2) (Fin.snoc p k) - treePt r a (idDef N) (m + 1) p =
      treeScale r a (m + 1) p * chebNode N k := by
  rw [treePt_snoc_eq_add_treeScale, idDef_apply]; ring

private lemma basic_abs_child_displacement_le {N m : ℕ} {r C₁ : ℝ}
    {a : ∀ k, (Fin k → Fin N) → ℝ} (p : Fin (m + 1) → Fin N) (k : Fin N)
    (hN1 : 1 ≤ N) (hC₁ : 0 < C₁) (hr0 : 0 < r) (ha_lo : 1 ≤ a (m + 1) p)
    (ha_hi : a (m + 1) p ≤ C₁ * (N : ℝ) * Real.sin (chebAngle N (p (Fin.last m)))) :
    |treePt r a (idDef N) (m + 2) (Fin.snoc p k) - treePt r a (idDef N) (m + 1) p| ≤
      C₁ * (N : ℝ) * r ^ (m + 1) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hρp_pos : 0 < treeScale r a (m + 1) p := treeScale_pos hr0 (by linarith)
  rw [basic_child_displacement, abs_mul, abs_of_pos hρp_pos, treeScale_def]
  have ha_crude : a (m + 1) p ≤ C₁ * (N : ℝ) := ha_hi.trans (by
    have := Real.sin_le_one (chebAngle N (p (Fin.last m))); nlinarith [mul_pos hC₁ hNpos])
  calc a (m + 1) p * r ^ (m + 1) * |chebNode N k|
      ≤ a (m + 1) p * r ^ (m + 1) * 1 :=
        mul_le_mul_of_nonneg_left (abs_chebNode_le_one k) (by positivity)
    _ = a (m + 1) p * r ^ (m + 1) := mul_one _
    _ ≤ C₁ * (N : ℝ) * r ^ (m + 1) := mul_le_mul_of_nonneg_right ha_crude (by positivity)

private lemma basic_error_delta2 {s C₁ : ℝ} (hs0 : 0 < s) (hs1 : s < 1 / 3) (hC₁ : 0 < C₁) :
    ∃ C₂ > 0, ∃ N₀ : ℕ, 2 ≤ N₀ ∧
      ∀ {N : ℕ}, N₀ ≤ N → ∀ {r : ℝ}, 0 < r → (N : ℝ) * r ^ s = 1 →
        ∀ {n : ℕ} {a : ∀ k, (Fin k → Fin N) → ℝ} (p : Fin n → Fin N) (k : Fin N),
          (∀ w : Fin 0 → Fin N, a 0 w = 1) →
          (∀ m ≤ n, ∀ w : Fin m → Fin N, 1 ≤ a m w) →
          (∀ m, m + 1 ≤ n → ∀ w : Fin (m + 1) → Fin N,
            a (m + 1) w ≤ C₁ * (N : ℝ) * Real.sin (chebAngle N (w (Fin.last m)))) →
          |djjDelta2 r a (idDef N) n p k| ≤ C₂ * ((N : ℝ) ^ 3 * r + (N : ℝ) ^ 6 * r ^ 2) := by
  obtain ⟨Csq, hCsq_pos, hCsq⟩ := sum_inv_chebNode_sub_sq_le
  have hcpos := chebGapConst_pos
  have hM1 : 0 < max C₁ 1 := lt_of_lt_of_le hC₁ (le_max_left _ _)
  have hs_half : s < 1 / 2 := by linarith
  set ε_small : ℝ := min (1 / 2) (chebGapConst / (48 * max C₁ 1))
  have hε_pos : 0 < ε_small := lt_min (by norm_num) (by positivity)
  obtain ⟨N₀, hN₀_ge, hN₀⟩ := exists_large_N_one_third hs0 hs1 hε_pos
  set C₂ : ℝ := (C₁ / 2 + 2 * Csq * C₁ ^ 2) + 16 * C₁ / chebGapConst
  refine ⟨C₂, by positivity, N₀, hN₀_ge, fun {N} hN {r} hr0 hr {n a} p k ha0 ha_lo ha_hi ↦ ?_⟩
  have hN2 : 2 ≤ N := hN₀_ge.trans hN
  have hN1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hNge1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN1
  have hN3r : (N : ℝ) ^ 3 * r ≤ ε_small := hN₀ hN hr0 hr
  have hN3r_half : (N : ℝ) ^ 3 * r ≤ 1 / 2 := hN3r.trans (min_le_left _ _)
  have hN3r_gap : (N : ℝ) ^ 3 * r ≤ chebGapConst / (48 * max C₁ 1) := hN3r.trans (min_le_right _ _)
  have hsmall : 48 * max C₁ 1 * (N : ℝ) ^ 2 * r ≤ chebGapConst := by
    have h1 : 48 * max C₁ 1 * ((N : ℝ) ^ 3 * r) ≤ chebGapConst :=
      (mul_le_mul_of_nonneg_left hN3r_gap (by positivity)).trans_eq (by field_simp [hM1.ne'])
    have h2 : (N : ℝ) ^ 2 * r ≤ (N : ℝ) ^ 3 * r := by
      have := pow_le_pow_right₀ hNge1 (show 2 ≤ 3 by omega); nlinarith
    nlinarith
  have hr_le : r ≤ (N : ℝ)⁻¹ ∧ r ≤ 1 / 2 := r_le_inv_and_half hN2 hs0 hs_half hr0 hr
  have hNr_half : (N : ℝ) * r ≤ 1 / 2 := by
    have : (N : ℝ) * r ≤ (N : ℝ) ^ 3 * r := by
      have : (N : ℝ) ≤ (N : ℝ) ^ 3 := by
        simpa using pow_le_pow_right₀ hNge1 (show 1 ≤ 3 by omega)
      nlinarith
    exact this.trans hN3r_half
  cases n with
  | zero =>
    have hempty : (Finset.univ.erase p : Finset (Fin 0 → Fin N)) = ∅ := by
      ext y; simp [Subsingleton.elim y p]
    rw [djjDelta2_def, hempty, Finset.sum_empty, mul_zero, abs_zero]; positivity
  | succ m =>
    let q : Fin m → Fin N := Fin.init p
    let j : Fin N := p (Fin.last m)
    have hsinj : 0 < Real.sin (chebAngle N j) := sin_chebAngle_pos hN1 j
    have ha_p_lo : 1 ≤ a (m + 1) p := ha_lo (m + 1) le_rfl p
    have ha_p_hi : a (m + 1) p ≤ C₁ * (N : ℝ) * Real.sin (chebAngle N j) := ha_hi m le_rfl p
    have ha_q_lo : 1 ≤ a m q := ha_lo m (Nat.le_succ m) q
    have hρp_pos : 0 < treeScale r a (m + 1) p := treeScale_pos hr0 (by linarith)
    have hρq_pos : 0 < treeScale r a m q := treeScale_pos hr0 (by linarith)
    set x : ℝ := treePt r a (idDef N) (m + 2) (Fin.snoc p k)
    set xp : ℝ := treePt r a (idDef N) (m + 1) p
    set h : ℝ := x - xp
    have hh_eq : h = treeScale r a (m + 1) p * chebNode N k := basic_child_displacement p k
    have hh_crude : |h| ≤ C₁ * (N : ℝ) * r ^ (m + 1) :=
      basic_abs_child_displacement_le p k hN1 hC₁ hr0 ha_p_lo ha_p_hi
    have hsep_nca : ∀ {ℓ : ℕ}, 1 ≤ ℓ → ℓ ≤ m + 1 → ∀ {y : Fin (m + 1) → Fin N},
        y ∈ ncaShell p ℓ →
        (chebGapConst / 4) * (N : ℝ) ^ (-2 : ℤ) * r ^ (m + 1 - ℓ) ≤
          |xp - treePt r a (idDef N) (m + 1) y| := fun {ℓ} hℓ1 hℓm {y} hy ↦
      (treePt_sep_nca_prefix hN2 hs0 hs_half hC₁ hr0 hr ha0 ha_lo ha_hi
        (fun k _ w j ↦ idDef_bdd N k w j) (fun k _ w j l ↦ idDef_bilip N k w j l) hsmall
        le_rfl hℓ1 hℓm hy).1
    have hsep_ge2_u : ∀ {ℓ : ℕ}, 2 ≤ ℓ → ℓ ≤ m + 1 → ∀ {y : Fin (m + 1) → Fin N},
        y ∈ ncaShell p ℓ →
        |h / (xp - treePt r a (idDef N) (m + 1) y)| ≤
          (4 * C₁ / chebGapConst) * (N : ℝ) ^ 3 * r ^ ℓ := fun {ℓ} hℓ2 hℓm {y} hy ↦ by
      have hlow := hsep_nca (by omega) hℓm hy
      have hlow_pos : 0 < (chebGapConst / 4) * (N : ℝ) ^ (-2 : ℤ) * r ^ (m + 1 - ℓ) := by
        rw [zpow_neg, zpow_two]; positivity
      rw [abs_div]
      calc |h| / |xp - treePt r a (idDef N) (m + 1) y|
          ≤ (C₁ * (N : ℝ) * r ^ (m + 1)) /
              ((chebGapConst / 4) * (N : ℝ) ^ (-2 : ℤ) * r ^ (m + 1 - ℓ)) :=
            div_le_div₀ (by positivity) hh_crude hlow_pos hlow
        _ = (4 * C₁ / chebGapConst) * (N : ℝ) ^ 3 * r ^ ℓ := by
            have hrpow : r ^ (m + 1) = r ^ (m + 1 - ℓ) * r ^ ℓ := by
              rw [← pow_add, show m + 1 - ℓ + ℓ = m + 1 by omega]
            rw [hrpow, zpow_neg, zpow_two]
            field_simp [hcpos.ne', hNpos.ne', (pow_pos hr0 (m + 1 - ℓ)).ne']
    have h4C1_N3r_half : (4 * C₁ / chebGapConst) * (N : ℝ) ^ 3 * r ≤ 1 / 2 := by
      have hC1_le : C₁ ≤ max C₁ 1 := le_max_left _ _
      have h1 : (4 * C₁ / chebGapConst) * ((N : ℝ) ^ 3 * r) ≤
          (4 * max C₁ 1 / chebGapConst) * (chebGapConst / (48 * max C₁ 1)) :=
        mul_le_mul (by gcongr) hN3r_gap (by positivity) (by positivity)
      have h2 : (4 * max C₁ 1 / chebGapConst) * (chebGapConst / (48 * max C₁ 1)) = 1 / 12 := by
        field_simp [hcpos.ne', hM1.ne']; ring
      linarith
    have hp_eq : xp = treePt r a (idDef N) m q + treeScale r a m q * chebNode N j := by
      dsimp only [xp, q, j]; conv_lhs => rw [← Fin.snoc_init_self p]
      rw [treePt_snoc_eq_add_treeScale, idDef_apply]
    have hpy_sib : ∀ ℓ : Fin N, xp - treePt r a (idDef N) (m + 1) (Fin.snoc q ℓ) =
        treeScale r a m q * (chebNode N j - chebNode N ℓ) := fun ℓ ↦ by
      rw [hp_eq, treePt_snoc_eq_add_treeScale, idDef_apply]; ring
    set tx : ℝ := r * (a (m + 1) p / a m q) * chebNode N k
    have htx_le : |tx| ≤ C₁ * r * (N : ℝ) * Real.sin (chebAngle N j) := by
      dsimp only [tx]
      rw [abs_mul, abs_mul, abs_div, abs_of_pos hr0, abs_of_pos (by linarith : 0 < a (m + 1) p),
        abs_of_pos (by linarith : 0 < a m q)]
      have hdiv : a (m + 1) p / a m q ≤ C₁ * (N : ℝ) * Real.sin (chebAngle N j) :=
        (div_le_self (by linarith) ha_q_lo).trans ha_p_hi
      calc r * (a (m + 1) p / a m q) * |chebNode N k|
          ≤ r * (C₁ * (N : ℝ) * Real.sin (chebAngle N j)) * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_left hdiv hr0.le) (abs_chebNode_le_one k)
              (abs_nonneg _) (by positivity)
        _ = C₁ * r * (N : ℝ) * Real.sin (chebAngle N j) := by ring
    have htx_div_le : ∀ ℓ ∈ Finset.univ.erase j, |tx / (chebNode N j - chebNode N ℓ)| ≤ 1 / 2 :=
      fun ℓ hℓ ↦ by
        have hℓne : ℓ ≠ j := (Finset.mem_erase.mp hℓ).1
        have hgap := abs_chebNode_sub_ge_chebGapConst hN2 j ℓ
        have hji : (1 : ℝ) ≤ |(j : ℝ) - (ℓ : ℝ)| := one_le_abs_fin_sub hℓne
        have hgap_lo : chebGapConst * Real.sin (chebAngle N j) / (N : ℝ) ≤
            |chebNode N j - chebNode N ℓ| := by
          have hmax : Real.sin (chebAngle N j) ≤
              max (Real.sin (chebAngle N j)) (Real.sin (chebAngle N ℓ)) := le_max_left _ _
          have h1 : chebGapConst * Real.sin (chebAngle N j) * (1 / (N : ℝ)) ≤
              chebGapConst * max (Real.sin (chebAngle N j)) (Real.sin (chebAngle N ℓ)) *
                (|(j : ℝ) - (ℓ : ℝ)| / (N : ℝ)) := by gcongr
          calc chebGapConst * Real.sin (chebAngle N j) / (N : ℝ)
              = chebGapConst * Real.sin (chebAngle N j) * (1 / (N : ℝ)) := by ring
            _ ≤ |chebNode N j - chebNode N ℓ| := h1.trans hgap
        rw [abs_div]
        calc |tx| / |chebNode N j - chebNode N ℓ|
            ≤ (C₁ * r * (N : ℝ) * Real.sin (chebAngle N j)) /
                (chebGapConst * Real.sin (chebAngle N j) / (N : ℝ)) :=
              div_le_div₀ (by positivity) htx_le (by positivity) hgap_lo
          _ = (C₁ / chebGapConst) * ((N : ℝ) ^ 2 * r) := by
              field_simp [hcpos.ne', hsinj.ne', hNpos.ne']
          _ ≤ (4 * C₁ / chebGapConst) * (N : ℝ) ^ 3 * r := by
              have hN23 : (N : ℝ) ^ 2 * r ≤ (N : ℝ) ^ 3 * r := by
                have := pow_le_pow_right₀ hNge1 (show 2 ≤ 3 by omega); nlinarith
              have h4 : C₁ / chebGapConst ≤ 4 * C₁ / chebGapConst := by
                have hpos := div_pos hC₁ hcpos
                rw [show 4 * C₁ / chebGapConst = 4 * (C₁ / chebGapConst) by ring]; linarith
              calc (C₁ / chebGapConst) * ((N : ℝ) ^ 2 * r)
                  ≤ (4 * C₁ / chebGapConst) * ((N : ℝ) ^ 3 * r) :=
                    mul_le_mul h4 hN23 (by positivity) (by positivity)
                _ = (4 * C₁ / chebGapConst) * (N : ℝ) ^ 3 * r := by ring
          _ ≤ 1 / 2 := h4C1_N3r_half
    have hx_sub_y_sib : ∀ ℓ ∈ Finset.univ.erase j,
        x - treePt r a (idDef N) (m + 1) (Fin.snoc q ℓ) =
          (xp - treePt r a (idDef N) (m + 1) (Fin.snoc q ℓ)) *
            (1 + tx / (chebNode N j - chebNode N ℓ)) := fun ℓ hℓ ↦ by
      have hne : chebNode N j - chebNode N ℓ ≠ 0 :=
        sub_ne_zero.mpr ((chebNode_inj hN1).ne (Finset.mem_erase.mp hℓ).1.symm)
      have haq_ne : a m q ≠ 0 := (by linarith : 0 < a m q).ne'
      have hrpow_ne : r ^ m ≠ 0 := (pow_pos hr0 m).ne'
      have h1 : x - treePt r a (idDef N) (m + 1) (Fin.snoc q ℓ) =
          (xp - treePt r a (idDef N) (m + 1) (Fin.snoc q ℓ)) + h := by dsimp only [h]; ring
      rw [h1, hpy_sib ℓ, hh_eq, treeScale_def, treeScale_def, pow_succ]
      dsimp only [tx]; field_simp [hne, haq_ne, hrpow_ne]
    have hΔ2_split : djjDelta2 r a (idDef N) (m + 1) p k =
        (N : ℝ) * (∑ y ∈ ncaShell p 1,
            (Real.log |x - treePt r a (idDef N) (m + 1) y| -
              Real.log |xp - treePt r a (idDef N) (m + 1) y|)) +
        (N : ℝ) * (∑ ℓ ∈ Finset.Icc 2 (m + 1), ∑ y ∈ ncaShell p ℓ,
            (Real.log |x - treePt r a (idDef N) (m + 1) y| -
              Real.log |xp - treePt r a (idDef N) (m + 1) y|)) := by
      rw [djjDelta2_def, erase_univ_eq_biUnion_ncaShell p, Finset.sum_biUnion
        (fun ℓ₁ _ ℓ₂ _ hne ↦ pairwise_disjoint_ncaShell p hne),
        show Finset.Icc 1 (m + 1) = insert 1 (Finset.Icc 2 (m + 1)) by
          ext ℓ; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
        Finset.sum_insert (by simp), mul_add]
    have hΔ2_one : |(N : ℝ) * (∑ y ∈ ncaShell p 1,
          (Real.log |x - treePt r a (idDef N) (m + 1) y| -
            Real.log |xp - treePt r a (idDef N) (m + 1) y|))| ≤
        (C₁ / 2 + 2 * Csq * C₁ ^ 2) * ((N : ℝ) ^ 3 * r + (N : ℝ) ^ 6 * r ^ 2) := by
      rw [sum_ncaShell_one]
      have hlog_eq : ∑ ℓ ∈ Finset.univ.erase j,
            (Real.log |x - treePt r a (idDef N) (m + 1) (Fin.snoc q ℓ)| -
              Real.log |xp - treePt r a (idDef N) (m + 1) (Fin.snoc q ℓ)|) =
          ∑ ℓ ∈ Finset.univ.erase j, Real.log |1 + tx / (chebNode N j - chebNode N ℓ)| := by
        refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
        have hne_py : xp - treePt r a (idDef N) (m + 1) (Fin.snoc q ℓ) ≠ 0 := by
          rw [hpy_sib ℓ]
          exact mul_ne_zero hρq_pos.ne'
            (sub_ne_zero.mpr ((chebNode_inj hN1).ne (Finset.mem_erase.mp hℓ).1.symm))
        have h1u_ne : 1 + tx / (chebNode N j - chebNode N ℓ) ≠ 0 := by
          have := htx_div_le ℓ hℓ
          have := neg_abs_le (tx / (chebNode N j - chebNode N ℓ)); linarith
        rw [hx_sub_y_sib ℓ hℓ, abs_mul, Real.log_mul (abs_ne_zero.mpr hne_py)
          (abs_ne_zero.mpr h1u_ne), add_sub_cancel_left]
      rw [hlog_eq, abs_mul, abs_of_pos hNpos]
      have hdiff_le : |∑ ℓ ∈ Finset.univ.erase j,
            Real.log |1 + tx / (chebNode N j - chebNode N ℓ)| -
          tx * ∑ ℓ ∈ Finset.univ.erase j, (chebNode N j - chebNode N ℓ)⁻¹| ≤
          2 * Csq * C₁ ^ 2 * ((N : ℝ) ^ 4 * r ^ 2) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc _ ≤ ∑ ℓ ∈ Finset.univ.erase j,
              2 * (tx / (chebNode N j - chebNode N ℓ)) ^ 2 :=
            Finset.sum_le_sum fun ℓ hℓ ↦ by
              rw [← div_eq_mul_inv]; exact abs_log_abs_one_add_sub_le (htx_div_le ℓ hℓ)
          _ = 2 * tx ^ 2 * ∑ ℓ ∈ Finset.univ.erase j, |chebNode N j - chebNode N ℓ|⁻¹ ^ 2 := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
              rw [div_pow, inv_pow, sq_abs, div_eq_mul_inv]; ring
          _ ≤ 2 * (C₁ * r * (N : ℝ) * Real.sin (chebAngle N j)) ^ 2 *
                (Csq * (N : ℝ) ^ 2 / Real.sin (chebAngle N j) ^ 2) := by
              have htx_sq : tx ^ 2 ≤ (C₁ * r * (N : ℝ) * Real.sin (chebAngle N j)) ^ 2 := by
                rw [← sq_abs tx]; exact pow_le_pow_left₀ (abs_nonneg _) htx_le 2
              exact mul_le_mul (mul_le_mul_of_nonneg_left htx_sq zero_le_two) (hCsq hN2 j)
                (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)
          _ = 2 * Csq * C₁ ^ 2 * ((N : ℝ) ^ 4 * r ^ 2) := by field_simp [hsinj.ne']
      have hlin_le : |tx * ∑ ℓ ∈ Finset.univ.erase j, (chebNode N j - chebNode N ℓ)⁻¹| ≤
          (C₁ / 2) * ((N : ℝ) ^ 2 * r) := by
        rw [sum_inv_chebNode_sub hN2 j, one_sub_chebNode_sq j, abs_mul, abs_div,
          abs_of_pos (by positivity : 0 < 2 * Real.sin (chebAngle N j) ^ 2)]
        have h1 : |chebNode N j| / (2 * Real.sin (chebAngle N j) ^ 2) ≤
            1 / (2 * Real.sin (chebAngle N j) ^ 2) :=
          div_le_div_of_nonneg_right (abs_chebNode_le_one j) (by positivity)
        have hsin_inv : (Real.sin (chebAngle N j))⁻¹ ≤ (N : ℝ) :=
          (inv_le_comm₀ hsinj hNpos).mpr (sin_chebAngle_ge_inv hN1 j)
        calc |tx| * (|chebNode N j| / (2 * Real.sin (chebAngle N j) ^ 2))
            ≤ (C₁ * r * (N : ℝ) * Real.sin (chebAngle N j)) *
                (1 / (2 * Real.sin (chebAngle N j) ^ 2)) :=
              mul_le_mul htx_le h1 (by positivity) (by positivity)
          _ = (C₁ / 2) * r * (N : ℝ) * (Real.sin (chebAngle N j))⁻¹ := by
              field_simp [hsinj.ne']
          _ ≤ (C₁ / 2) * r * (N : ℝ) * (N : ℝ) := by gcongr
          _ = (C₁ / 2) * ((N : ℝ) ^ 2 * r) := by ring
      have htot := (abs_add_le
        (∑ ℓ ∈ Finset.univ.erase j, Real.log |1 + tx / (chebNode N j - chebNode N ℓ)| -
          tx * ∑ ℓ ∈ Finset.univ.erase j, (chebNode N j - chebNode N ℓ)⁻¹)
        (tx * ∑ ℓ ∈ Finset.univ.erase j, (chebNode N j - chebNode N ℓ)⁻¹)).trans
        (add_le_add hdiff_le hlin_le)
      rw [sub_add_cancel] at htot
      calc (N : ℝ) * |(∑ ℓ ∈ Finset.univ.erase j,
              Real.log |1 + tx / (chebNode N j - chebNode N ℓ)|)|
          ≤ (N : ℝ) * (2 * Csq * C₁ ^ 2 * ((N : ℝ) ^ 4 * r ^ 2) +
              (C₁ / 2) * ((N : ℝ) ^ 2 * r)) := mul_le_mul_of_nonneg_left htot hNpos.le
        _ = (C₁ / 2) * ((N : ℝ) ^ 3 * r) + (2 * Csq * C₁ ^ 2) * ((N : ℝ) ^ 5 * r ^ 2) := by ring
        _ ≤ (C₁ / 2) * ((N : ℝ) ^ 3 * r) + (2 * Csq * C₁ ^ 2) * ((N : ℝ) ^ 6 * r ^ 2) := by
            have : (N : ℝ) ^ 5 ≤ (N : ℝ) ^ 6 := pow_le_pow_right₀ hNge1 (by omega); gcongr
        _ ≤ (C₁ / 2 + 2 * Csq * C₁ ^ 2) * ((N : ℝ) ^ 3 * r + (N : ℝ) ^ 6 * r ^ 2) := by
            have h1 : 0 ≤ (C₁ / 2) * ((N : ℝ) ^ 6 * r ^ 2) := by positivity
            have h2 : 0 ≤ (2 * Csq * C₁ ^ 2) * ((N : ℝ) ^ 3 * r) := by positivity
            linarith
    have hΔ2_shell : ∀ ℓ ∈ Finset.Icc 2 (m + 1),
        |∑ y ∈ ncaShell p ℓ, (Real.log |x - treePt r a (idDef N) (m + 1) y| -
            Real.log |xp - treePt r a (idDef N) (m + 1) y|)| ≤
          (N : ℝ) ^ ℓ * (2 * ((4 * C₁ / chebGapConst) * (N : ℝ) ^ 3 * r ^ ℓ)) := fun ℓ hℓ ↦ by
      obtain ⟨hℓ2, hℓm⟩ := Finset.mem_Icc.mp hℓ
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hterm : ∀ y ∈ ncaShell p ℓ,
          |(Real.log |x - treePt r a (idDef N) (m + 1) y| -
            Real.log |xp - treePt r a (idDef N) (m + 1) y|)| ≤
            2 * ((4 * C₁ / chebGapConst) * (N : ℝ) ^ 3 * r ^ ℓ) := fun y hy ↦ by
        have hu := hsep_ge2_u hℓ2 hℓm hy
        have hu_half : |h / (xp - treePt r a (idDef N) (m + 1) y)| ≤ 1 / 2 := by
          have hrpow : r ^ ℓ ≤ r := by
            have := pow_le_pow_of_le_one hr0.le (hr_le.2.trans (by norm_num)) (show 1 ≤ ℓ by omega)
            simpa using this
          exact hu.trans ((by gcongr : (4 * C₁ / chebGapConst) * (N : ℝ) ^ 3 * r ^ ℓ ≤
            (4 * C₁ / chebGapConst) * (N : ℝ) ^ 3 * r).trans h4C1_N3r_half)
        have hne_py : xp - treePt r a (idDef N) (m + 1) y ≠ 0 := by
          have := hsep_nca (by omega) hℓm hy
          have hpos : 0 < (chebGapConst / 4) * (N : ℝ) ^ (-2 : ℤ) * r ^ (m + 1 - ℓ) := by
            rw [zpow_neg, zpow_two]; positivity
          exact abs_pos.mp (lt_of_lt_of_le hpos this)
        have h1u_ne : 1 + h / (xp - treePt r a (idDef N) (m + 1) y) ≠ 0 := by
          have := neg_abs_le (h / (xp - treePt r a (idDef N) (m + 1) y)); linarith
        have hxy : x - treePt r a (idDef N) (m + 1) y =
            (xp - treePt r a (idDef N) (m + 1) y) *
              (1 + h / (xp - treePt r a (idDef N) (m + 1) y)) := by
          have : x - treePt r a (idDef N) (m + 1) y =
              (xp - treePt r a (idDef N) (m + 1) y) + h := by dsimp only [h]; ring
          rw [this]; field_simp [hne_py]
        rw [hxy, abs_mul, Real.log_mul (abs_ne_zero.mpr hne_py) (abs_ne_zero.mpr h1u_ne),
          add_sub_cancel_left]
        exact (abs_log_abs_one_add_le hu_half).trans (mul_le_mul_of_nonneg_left hu zero_le_two)
      calc ∑ y ∈ ncaShell p ℓ, _
          ≤ ∑ _y ∈ ncaShell p ℓ, 2 * ((4 * C₁ / chebGapConst) * (N : ℝ) ^ 3 * r ^ ℓ) :=
            Finset.sum_le_sum hterm
        _ = ((ncaShell p ℓ).card : ℝ) *
              (2 * ((4 * C₁ / chebGapConst) * (N : ℝ) ^ 3 * r ^ ℓ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (N : ℝ) ^ ℓ * (2 * ((4 * C₁ / chebGapConst) * (N : ℝ) ^ 3 * r ^ ℓ)) := by
            gcongr; rw [card_ncaShell (by omega) hℓm p]
            exact_mod_cast (show (N - 1) * N ^ (ℓ - 1) ≤ N ^ ℓ by
              calc (N - 1) * N ^ (ℓ - 1)
                  ≤ N * N ^ (ℓ - 1) := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
                _ = N ^ ℓ := by rw [← pow_succ', show ℓ - 1 + 1 = ℓ by omega])
    have hΔ2_tail : |(N : ℝ) * (∑ ℓ ∈ Finset.Icc 2 (m + 1), ∑ y ∈ ncaShell p ℓ,
          (Real.log |x - treePt r a (idDef N) (m + 1) y| -
            Real.log |xp - treePt r a (idDef N) (m + 1) y|))| ≤
        (16 * C₁ / chebGapConst) * ((N : ℝ) ^ 6 * r ^ 2) := by
      rw [abs_mul, abs_of_pos hNpos]
      calc (N : ℝ) * |∑ ℓ ∈ Finset.Icc 2 (m + 1), ∑ y ∈ ncaShell p ℓ,
              (Real.log |x - treePt r a (idDef N) (m + 1) y| -
                Real.log |xp - treePt r a (idDef N) (m + 1) y|)|
          ≤ (N : ℝ) * ∑ ℓ ∈ Finset.Icc 2 (m + 1),
              (N : ℝ) ^ ℓ * (2 * ((4 * C₁ / chebGapConst) * (N : ℝ) ^ 3 * r ^ ℓ)) :=
            mul_le_mul_of_nonneg_left
              ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hΔ2_shell)) hNpos.le
        _ = (8 * C₁ / chebGapConst) * (N : ℝ) ^ 4 *
              ∑ ℓ ∈ Finset.Icc 2 (m + 1), ((N : ℝ) * r) ^ ℓ := by
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun ℓ _ ↦ ?_; rw [mul_pow]; ring
        _ ≤ (8 * C₁ / chebGapConst) * (N : ℝ) ^ 4 * (2 * ((N : ℝ) * r) ^ 2) := by
            gcongr; exact sum_geom_Icc_le (by positivity) hNr_half (m + 1)
        _ = (16 * C₁ / chebGapConst) * ((N : ℝ) ^ 6 * r ^ 2) := by ring
    rw [hΔ2_split]
    refine (abs_add_le _ _).trans ((add_le_add hΔ2_one hΔ2_tail).trans ?_)
    have h1 : 0 ≤ (16 * C₁ / chebGapConst) * ((N : ℝ) ^ 3 * r) := by positivity
    dsimp only [C₂]; linarith

private lemma basic_error_delta3_shell_one {N m : ℕ} {r C₁ Cw : ℝ}
    {a : ∀ k, (Fin k → Fin N) → ℝ} (p : Fin (m + 1) → Fin N) (k : Fin N)
    (hN2 : 2 ≤ N) (hC₁ : 0 < C₁) (hr0 : 0 < r)
    (hCw : ∑ i ∈ Finset.univ.erase (p (Fin.last m)),
      Real.sin (chebAngle N i) ^ 2 / |chebNode N (p (Fin.last m)) - chebNode N i| ^ 2 ≤
        Cw * (N : ℝ) ^ 2)
    (h4C1_N3r_half : (4 * C₁ / chebGapConst) * (N : ℝ) ^ 3 * r ≤ 1 / 2)
    (ha_lo : ∀ m' ≤ m + 1, ∀ w : Fin m' → Fin N, 1 ≤ a m' w)
    (ha_hi : ∀ m', m' + 1 ≤ m + 1 → ∀ w : Fin (m' + 1) → Fin N,
      a (m' + 1) w ≤ C₁ * (N : ℝ) * Real.sin (chebAngle N (w (Fin.last m')))) :
    |∑ y ∈ ncaShell p 1, ∑ l : Fin N,
      (Real.log |treePt r a (idDef N) (m + 2) (Fin.snoc p k) -
          treePt r a (idDef N) (m + 2) (Fin.snoc y l)| -
        Real.log |treePt r a (idDef N) (m + 2) (Fin.snoc p k) -
          treePt r a (idDef N) (m + 1) y|)| ≤
      (8 * C₁ ^ 2 * Cw) * ((N : ℝ) ^ 5 * r ^ 2) := by
  have hN1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hNge1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN1
  have hcpos := chebGapConst_pos
  let q : Fin m → Fin N := Fin.init p
  let j : Fin N := p (Fin.last m)
  have hsinj : 0 < Real.sin (chebAngle N j) := sin_chebAngle_pos hN1 j
  have ha_p_hi : a (m + 1) p ≤ C₁ * (N : ℝ) * Real.sin (chebAngle N j) := ha_hi m le_rfl p
  have ha_q_lo : 1 ≤ a m q := ha_lo m (Nat.le_succ m) q
  have hρp_pos : 0 < treeScale r a (m + 1) p :=
    treeScale_pos hr0 (lt_of_lt_of_le one_pos (ha_lo (m + 1) le_rfl p))
  have hρq_pos : 0 < treeScale r a m q := treeScale_pos hr0 (by linarith)
  set x : ℝ := treePt r a (idDef N) (m + 2) (Fin.snoc p k)
  set xp : ℝ := treePt r a (idDef N) (m + 1) p
  set h : ℝ := x - xp
  have hh_eq : h = treeScale r a (m + 1) p * chebNode N k := basic_child_displacement p k
  have hp_eq : xp = treePt r a (idDef N) m q + treeScale r a m q * chebNode N j := by
    dsimp only [xp, q, j]; conv_lhs => rw [← Fin.snoc_init_self p]
    rw [treePt_snoc_eq_add_treeScale, idDef_apply]
  have hpy_sib : ∀ ℓ : Fin N, xp - treePt r a (idDef N) (m + 1) (Fin.snoc q ℓ) =
      treeScale r a m q * (chebNode N j - chebNode N ℓ) := fun ℓ ↦ by
    rw [hp_eq, treePt_snoc_eq_add_treeScale, idDef_apply]; ring
  have hh_le_j : |h| ≤ C₁ * (N : ℝ) * Real.sin (chebAngle N j) * r ^ (m + 1) := by
    rw [hh_eq, abs_mul, abs_of_pos hρp_pos, treeScale_def]
    calc a (m + 1) p * r ^ (m + 1) * |chebNode N k|
        ≤ a (m + 1) p * r ^ (m + 1) * 1 :=
          mul_le_mul_of_nonneg_left (abs_chebNode_le_one k)
            (by have := ha_lo (m + 1) le_rfl p; positivity)
      _ = a (m + 1) p * r ^ (m + 1) := mul_one _
      _ ≤ C₁ * (N : ℝ) * Real.sin (chebAngle N j) * r ^ (m + 1) :=
          mul_le_mul_of_nonneg_right ha_p_hi (by positivity)
  have h2N2r_half : (2 * C₁ / chebGapConst) * ((N : ℝ) ^ 2 * r) ≤ 1 / 2 := by
    have hN23 : (N : ℝ) ^ 2 * r ≤ (N : ℝ) ^ 3 * r := by
      have := pow_le_pow_right₀ hNge1 (show 2 ≤ 3 by omega); nlinarith
    have h24 : 2 * C₁ / chebGapConst ≤ 4 * C₁ / chebGapConst := by
      have hpos := div_pos hC₁ hcpos
      rw [show 2 * C₁ / chebGapConst = 2 * (C₁ / chebGapConst) by ring,
        show 4 * C₁ / chebGapConst = 4 * (C₁ / chebGapConst) by ring]; linarith
    calc (2 * C₁ / chebGapConst) * ((N : ℝ) ^ 2 * r)
        ≤ (4 * C₁ / chebGapConst) * ((N : ℝ) ^ 3 * r) :=
          mul_le_mul h24 hN23 (by positivity) (by positivity)
      _ = (4 * C₁ / chebGapConst) * (N : ℝ) ^ 3 * r := by ring
      _ ≤ 1 / 2 := h4C1_N3r_half
  rw [sum_ncaShell_one]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm1 : ∀ i ∈ Finset.univ.erase j,
      |∑ l : Fin N, (Real.log |x - treePt r a (idDef N) (m + 2) (Fin.snoc (Fin.snoc q i) l)| -
          Real.log |x - treePt r a (idDef N) (m + 1) (Fin.snoc q i)|)| ≤
        8 * C₁ ^ 2 * (N : ℝ) ^ 3 * r ^ 2 *
          (Real.sin (chebAngle N i) ^ 2 / |chebNode N j - chebNode N i| ^ 2) := fun i hi ↦ by
    have hine : i ≠ j := (Finset.mem_erase.mp hi).1
    have hsini : 0 < Real.sin (chebAngle N i) := sin_chebAngle_pos hN1 i
    have hgap_pos : 0 < |chebNode N j - chebNode N i| :=
      abs_pos.mpr (sub_ne_zero.mpr ((chebNode_inj hN1).ne hine.symm))
    have hgap_base := abs_chebNode_sub_ge_chebGapConst hN2 j i
    have hji := one_le_abs_fin_sub hine
    have hgap_j : chebGapConst * Real.sin (chebAngle N j) / (N : ℝ) ≤
        |chebNode N j - chebNode N i| := by
      have h1 : chebGapConst * Real.sin (chebAngle N j) * (1 / (N : ℝ)) ≤
          chebGapConst * max (Real.sin (chebAngle N j)) (Real.sin (chebAngle N i)) *
            (|(j : ℝ) - (i : ℝ)| / (N : ℝ)) := by gcongr; exact le_max_left _ _
      exact (by ring : chebGapConst * Real.sin (chebAngle N j) / (N : ℝ) = _).trans_le
        (h1.trans hgap_base)
    have hgap_i : chebGapConst * Real.sin (chebAngle N i) / (N : ℝ) ≤
        |chebNode N j - chebNode N i| := by
      have h1 : chebGapConst * Real.sin (chebAngle N i) * (1 / (N : ℝ)) ≤
          chebGapConst * max (Real.sin (chebAngle N j)) (Real.sin (chebAngle N i)) *
            (|(j : ℝ) - (i : ℝ)| / (N : ℝ)) := by gcongr; exact le_max_right _ _
      exact (by ring : chebGapConst * Real.sin (chebAngle N i) / (N : ℝ) = _).trans_le
        (h1.trans hgap_base)
    have hpy_lo : r ^ m * |chebNode N j - chebNode N i| ≤
        |xp - treePt r a (idDef N) (m + 1) (Fin.snoc q i)| := by
      rw [hpy_sib i, abs_mul, abs_of_pos hρq_pos, treeScale_def]
      exact mul_le_mul_of_nonneg_right (by nlinarith [pow_pos hr0 m]) (abs_nonneg _)
    have hh_half_py : |h| ≤ (1 / 2) * |xp - treePt r a (idDef N) (m + 1) (Fin.snoc q i)| := by
      have hpy_pos : 0 < |xp - treePt r a (idDef N) (m + 1) (Fin.snoc q i)| :=
        lt_of_lt_of_le (by positivity) hpy_lo
      refine (div_le_iff₀ hpy_pos).mp ?_
      have hden : r ^ m * (chebGapConst * Real.sin (chebAngle N j) / (N : ℝ)) ≤
          |xp - treePt r a (idDef N) (m + 1) (Fin.snoc q i)| :=
        (mul_le_mul_of_nonneg_left hgap_j (pow_nonneg hr0.le m)).trans hpy_lo
      calc |h| / |xp - treePt r a (idDef N) (m + 1) (Fin.snoc q i)|
          ≤ (C₁ * (N : ℝ) * Real.sin (chebAngle N j) * r ^ (m + 1)) /
              (r ^ m * (chebGapConst * Real.sin (chebAngle N j) / (N : ℝ))) :=
            div_le_div₀ (by positivity) hh_le_j (by positivity) hden
        _ = (C₁ / chebGapConst) * ((N : ℝ) ^ 2 * r) := by
            rw [pow_succ]; field_simp [hcpos.ne', hsinj.ne', hNpos.ne', (pow_pos hr0 m).ne']
        _ ≤ (2 * C₁ / chebGapConst) * ((N : ℝ) ^ 2 * r) := by
            have hpos := div_pos hC₁ hcpos
            have : C₁ / chebGapConst ≤ 2 * C₁ / chebGapConst := by
              rw [show 2 * C₁ / chebGapConst = 2 * (C₁ / chebGapConst) by ring]; linarith
            exact mul_le_mul_of_nonneg_right this (by positivity)
        _ ≤ 1 / 2 := h2N2r_half
    have hxy_lo : (1 / 2) * r ^ m * |chebNode N j - chebNode N i| ≤
        |x - treePt r a (idDef N) (m + 1) (Fin.snoc q i)| := by
      have htri := abs_sub_abs_le_abs_sub
        (xp - treePt r a (idDef N) (m + 1) (Fin.snoc q i)) (-h)
      rw [sub_neg_eq_add, abs_neg, show xp - treePt r a (idDef N) (m + 1) (Fin.snoc q i) + h =
        x - treePt r a (idDef N) (m + 1) (Fin.snoc q i) by dsimp only [h]; ring] at htri
      linarith
    have hxy_ne : x - treePt r a (idDef N) (m + 1) (Fin.snoc q i) ≠ 0 :=
      abs_pos.mp (lt_of_lt_of_le (by positivity) hxy_lo)
    have hρyi_pos : 0 < treeScale r a (m + 1) (Fin.snoc q i) :=
      treeScale_pos hr0 (lt_of_lt_of_le one_pos (ha_lo (m + 1) le_rfl (Fin.snoc q i)))
    have hρyi_le : treeScale r a (m + 1) (Fin.snoc q i) ≤
        C₁ * (N : ℝ) * Real.sin (chebAngle N i) * r ^ (m + 1) := by
      rw [treeScale_def]
      exact mul_le_mul_of_nonneg_right (by simpa using ha_hi m le_rfl (Fin.snoc q i))
        (pow_nonneg hr0.le _)
    have hrat : treeScale r a (m + 1) (Fin.snoc q i) /
        |x - treePt r a (idDef N) (m + 1) (Fin.snoc q i)| ≤ 1 / 2 := by
      have hden_lo : (1 / 2) * r ^ m * (chebGapConst * Real.sin (chebAngle N i) / (N : ℝ)) ≤
          |x - treePt r a (idDef N) (m + 1) (Fin.snoc q i)| :=
        (mul_le_mul_of_nonneg_left hgap_i (by positivity)).trans hxy_lo
      calc treeScale r a (m + 1) (Fin.snoc q i) /
            |x - treePt r a (idDef N) (m + 1) (Fin.snoc q i)|
          ≤ (C₁ * (N : ℝ) * Real.sin (chebAngle N i) * r ^ (m + 1)) /
              ((1 / 2) * r ^ m * (chebGapConst * Real.sin (chebAngle N i) / (N : ℝ))) :=
            div_le_div₀ (by positivity) hρyi_le (by positivity) hden_lo
        _ = (2 * C₁ / chebGapConst) * ((N : ℝ) ^ 2 * r) := by
            rw [pow_succ]; field_simp [hcpos.ne', hsini.ne', hNpos.ne', (pow_pos hr0 m).ne']
        _ ≤ 1 / 2 := h2N2r_half
    refine (delta3_one_parent_le hN1 x (Fin.snoc q i) hρyi_pos hxy_ne hrat).trans ?_
    calc 2 * (N : ℝ) * (treeScale r a (m + 1) (Fin.snoc q i)) ^ 2 /
          |x - treePt r a (idDef N) (m + 1) (Fin.snoc q i)| ^ 2
        ≤ 2 * (N : ℝ) * (C₁ * (N : ℝ) * Real.sin (chebAngle N i) * r ^ (m + 1)) ^ 2 /
            ((1 / 2) * r ^ m * |chebNode N j - chebNode N i|) ^ 2 := by
          have hnum := pow_le_pow_left₀ hρyi_pos.le hρyi_le 2
          have hden := pow_le_pow_left₀ (by positivity) hxy_lo 2
          exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hnum (by positivity))
            (by positivity) hden
      _ = 8 * C₁ ^ 2 * (N : ℝ) ^ 3 * r ^ 2 *
            (Real.sin (chebAngle N i) ^ 2 / |chebNode N j - chebNode N i| ^ 2) := by
          rw [pow_succ]; field_simp [(pow_pos hr0 m).ne', hgap_pos.ne']; ring
  calc ∑ i ∈ Finset.univ.erase j, _
      ≤ ∑ i ∈ Finset.univ.erase j,
          8 * C₁ ^ 2 * (N : ℝ) ^ 3 * r ^ 2 *
            (Real.sin (chebAngle N i) ^ 2 / |chebNode N j - chebNode N i| ^ 2) :=
        Finset.sum_le_sum hterm1
    _ = 8 * C₁ ^ 2 * (N : ℝ) ^ 3 * r ^ 2 *
          ∑ i ∈ Finset.univ.erase j,
            Real.sin (chebAngle N i) ^ 2 / |chebNode N j - chebNode N i| ^ 2 := by
        rw [Finset.mul_sum]
    _ ≤ 8 * C₁ ^ 2 * (N : ℝ) ^ 3 * r ^ 2 * (Cw * (N : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left hCw (by positivity)
    _ = (8 * C₁ ^ 2 * Cw) * ((N : ℝ) ^ 5 * r ^ 2) := by ring

private lemma basic_error_delta3_tail {N m : ℕ} {r C₁ : ℝ}
    {a : ∀ k, (Fin k → Fin N) → ℝ} (p : Fin (m + 1) → Fin N) (k : Fin N)
    (hN2 : 2 ≤ N) (hC₁ : 0 < C₁) (hr0 : 0 < r) (hr_half : r ≤ 1 / 2)
    (hNr2_half : (N : ℝ) * r ^ 2 ≤ 1 / 2)
    (h4C1_N3r_half : (4 * C₁ / chebGapConst) * (N : ℝ) ^ 3 * r ≤ 1 / 2)
    (ha_lo : ∀ m' ≤ m + 1, ∀ w : Fin m' → Fin N, 1 ≤ a m' w)
    (ha_hi : ∀ m', m' + 1 ≤ m + 1 → ∀ w : Fin (m' + 1) → Fin N,
      a (m' + 1) w ≤ C₁ * (N : ℝ) * Real.sin (chebAngle N (w (Fin.last m'))))
    (hsep_nca : ∀ {ℓ : ℕ}, 1 ≤ ℓ → ℓ ≤ m + 1 → ∀ {y : Fin (m + 1) → Fin N},
      y ∈ ncaShell p ℓ →
      (chebGapConst / 4) * (N : ℝ) ^ (-2 : ℤ) * r ^ (m + 1 - ℓ) ≤
        |treePt r a (idDef N) (m + 1) p - treePt r a (idDef N) (m + 1) y|) :
    |∑ ℓ ∈ Finset.Icc 2 (m + 1), ∑ y ∈ ncaShell p ℓ, ∑ l : Fin N,
      (Real.log |treePt r a (idDef N) (m + 2) (Fin.snoc p k) -
          treePt r a (idDef N) (m + 2) (Fin.snoc y l)| -
        Real.log |treePt r a (idDef N) (m + 2) (Fin.snoc p k) -
          treePt r a (idDef N) (m + 1) y|)| ≤
      (256 * C₁ ^ 2 / chebGapConst ^ 2) * ((N : ℝ) ^ 9 * r ^ 4) := by
  have hN1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hcpos := chebGapConst_pos
  set x : ℝ := treePt r a (idDef N) (m + 2) (Fin.snoc p k)
  set xp : ℝ := treePt r a (idDef N) (m + 1) p
  set h : ℝ := x - xp
  have hh_eq : h = treeScale r a (m + 1) p * chebNode N k := basic_child_displacement p k
  have hρp_pos : 0 < treeScale r a (m + 1) p :=
    treeScale_pos hr0 (lt_of_lt_of_le one_pos (ha_lo (m + 1) le_rfl p))
  have hh_crude : |h| ≤ C₁ * (N : ℝ) * r ^ (m + 1) :=
    basic_abs_child_displacement_le p k hN1 hC₁ hr0 (ha_lo (m + 1) le_rfl p) (ha_hi m le_rfl p)
  have hΔ3_shell : ∀ ℓ ∈ Finset.Icc 2 (m + 1),
      |∑ y ∈ ncaShell p ℓ, ∑ l : Fin N,
        (Real.log |x - treePt r a (idDef N) (m + 2) (Fin.snoc y l)| -
          Real.log |x - treePt r a (idDef N) (m + 1) y|)| ≤
        (N : ℝ) ^ ℓ * ((128 * C₁ ^ 2 / chebGapConst ^ 2) * (N : ℝ) ^ 7 * r ^ (2 * ℓ)) := by
    intro ℓ hℓ
    obtain ⟨hℓ2, hℓm⟩ := Finset.mem_Icc.mp hℓ
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hterm2 : ∀ y ∈ ncaShell p ℓ,
        |∑ l : Fin N, (Real.log |x - treePt r a (idDef N) (m + 2) (Fin.snoc y l)| -
            Real.log |x - treePt r a (idDef N) (m + 1) y|)| ≤
          (128 * C₁ ^ 2 / chebGapConst ^ 2) * (N : ℝ) ^ 7 * r ^ (2 * ℓ) := fun y hy ↦ by
      have hlow := hsep_nca (by omega) hℓm hy
      have hlow_pos : 0 < (chebGapConst / 4) * (N : ℝ) ^ (-2 : ℤ) * r ^ (m + 1 - ℓ) := by
        rw [zpow_neg, zpow_two]; positivity
      have hpy_pos : 0 < |xp - treePt r a (idDef N) (m + 1) y| := lt_of_lt_of_le hlow_pos hlow
      have hu_half : |h| / |xp - treePt r a (idDef N) (m + 1) y| ≤ 1 / 2 := by
        have hrpow : r ^ ℓ ≤ r := by
          have := pow_le_pow_of_le_one hr0.le (hr_half.trans (by norm_num)) (show 1 ≤ ℓ by omega)
          simpa using this
        calc |h| / |xp - treePt r a (idDef N) (m + 1) y|
            ≤ (C₁ * (N : ℝ) * r ^ (m + 1)) /
                ((chebGapConst / 4) * (N : ℝ) ^ (-2 : ℤ) * r ^ (m + 1 - ℓ)) :=
              div_le_div₀ (by positivity) hh_crude hlow_pos hlow
          _ = (4 * C₁ / chebGapConst) * (N : ℝ) ^ 3 * r ^ ℓ := by
              have hsplit : r ^ (m + 1) = r ^ (m + 1 - ℓ) * r ^ ℓ := by
                rw [← pow_add, show m + 1 - ℓ + ℓ = m + 1 by omega]
              rw [hsplit, zpow_neg, zpow_two]
              field_simp [hcpos.ne', hNpos.ne', (pow_pos hr0 (m + 1 - ℓ)).ne']
          _ ≤ (4 * C₁ / chebGapConst) * (N : ℝ) ^ 3 * r := by gcongr
          _ ≤ 1 / 2 := h4C1_N3r_half
      have hh_le_half : |h| ≤ (1 / 2) * |xp - treePt r a (idDef N) (m + 1) y| :=
        (div_le_iff₀ hpy_pos).mp hu_half
      have hxy_ge_half : (1 / 2) * |xp - treePt r a (idDef N) (m + 1) y| ≤
          |x - treePt r a (idDef N) (m + 1) y| := by
        have htri := abs_sub_abs_le_abs_sub (xp - treePt r a (idDef N) (m + 1) y) (-h)
        rw [sub_neg_eq_add, abs_neg,
          show xp - treePt r a (idDef N) (m + 1) y + h =
            x - treePt r a (idDef N) (m + 1) y by dsimp only [h]; ring] at htri
        linarith
      have hxy_lo : (chebGapConst / 8) * (N : ℝ) ^ (-2 : ℤ) * r ^ (m + 1 - ℓ) ≤
          |x - treePt r a (idDef N) (m + 1) y| := by linarith
      have hxy_lo_pos : 0 < (chebGapConst / 8) * (N : ℝ) ^ (-2 : ℤ) * r ^ (m + 1 - ℓ) := by
        rw [zpow_neg, zpow_two]; positivity
      have hxy_ne : x - treePt r a (idDef N) (m + 1) y ≠ 0 :=
        abs_pos.mp (lt_of_lt_of_le hxy_lo_pos hxy_lo)
      have hρy_pos : 0 < treeScale r a (m + 1) y :=
        treeScale_pos hr0 (lt_of_lt_of_le one_pos (ha_lo (m + 1) le_rfl y))
      have hρy_le : treeScale r a (m + 1) y ≤ C₁ * (N : ℝ) * r ^ (m + 1) := by
        rw [treeScale_def]
        have ha_y : a (m + 1) y ≤ C₁ * (N : ℝ) := (ha_hi m le_rfl y).trans (by
          have := Real.sin_le_one (chebAngle N (y (Fin.last m)))
          nlinarith [mul_pos hC₁ hNpos])
        exact mul_le_mul_of_nonneg_right ha_y (pow_nonneg hr0.le _)
      have hrat_bound : treeScale r a (m + 1) y / |x - treePt r a (idDef N) (m + 1) y| ≤
          (8 * C₁ / chebGapConst) * (N : ℝ) ^ 3 * r ^ ℓ := by
        calc treeScale r a (m + 1) y / |x - treePt r a (idDef N) (m + 1) y|
            ≤ (C₁ * (N : ℝ) * r ^ (m + 1)) /
                ((chebGapConst / 8) * (N : ℝ) ^ (-2 : ℤ) * r ^ (m + 1 - ℓ)) :=
              div_le_div₀ (by positivity) hρy_le hxy_lo_pos hxy_lo
          _ = (8 * C₁ / chebGapConst) * (N : ℝ) ^ 3 * r ^ ℓ := by
              have hsplit : r ^ (m + 1) = r ^ (m + 1 - ℓ) * r ^ ℓ := by
                rw [← pow_add, show m + 1 - ℓ + ℓ = m + 1 by omega]
              rw [hsplit, zpow_neg, zpow_two]
              field_simp [hcpos.ne', hNpos.ne', (pow_pos hr0 (m + 1 - ℓ)).ne']
      have hrat : treeScale r a (m + 1) y / |x - treePt r a (idDef N) (m + 1) y| ≤ 1 / 2 := by
        have hrpow : r ^ ℓ ≤ r ^ 2 :=
          pow_le_pow_of_le_one hr0.le (hr_half.trans (by norm_num)) hℓ2
        have hr2 : r ^ 2 ≤ (1 / 2) * r := by rw [sq]; nlinarith [hr_half]
        calc _ ≤ (8 * C₁ / chebGapConst) * (N : ℝ) ^ 3 * r ^ ℓ := hrat_bound
          _ ≤ (8 * C₁ / chebGapConst) * (N : ℝ) ^ 3 * ((1 / 2) * r) := by
              gcongr; exact hrpow.trans hr2
          _ = (4 * C₁ / chebGapConst) * (N : ℝ) ^ 3 * r := by ring
          _ ≤ 1 / 2 := h4C1_N3r_half
      refine (delta3_one_parent_le hN1 x y hρy_pos hxy_ne hrat).trans ?_
      rw [mul_div_assoc, ← div_pow]
      calc 2 * (N : ℝ) * (treeScale r a (m + 1) y / |x - treePt r a (idDef N) (m + 1) y|) ^ 2
          ≤ 2 * (N : ℝ) * ((8 * C₁ / chebGapConst) * (N : ℝ) ^ 3 * r ^ ℓ) ^ 2 := by gcongr
        _ = (128 * C₁ ^ 2 / chebGapConst ^ 2) * (N : ℝ) ^ 7 * r ^ (2 * ℓ) := by
            rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm ℓ 2]; ring
    calc ∑ y ∈ ncaShell p ℓ, _
        ≤ ∑ _y ∈ ncaShell p ℓ, (128 * C₁ ^ 2 / chebGapConst ^ 2) * (N : ℝ) ^ 7 * r ^ (2 * ℓ) :=
          Finset.sum_le_sum hterm2
      _ = ((ncaShell p ℓ).card : ℝ) *
            ((128 * C₁ ^ 2 / chebGapConst ^ 2) * (N : ℝ) ^ 7 * r ^ (2 * ℓ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (N : ℝ) ^ ℓ * ((128 * C₁ ^ 2 / chebGapConst ^ 2) * (N : ℝ) ^ 7 * r ^ (2 * ℓ)) := by
          gcongr; rw [card_ncaShell (by omega) hℓm p]
          exact_mod_cast (show (N - 1) * N ^ (ℓ - 1) ≤ N ^ ℓ by
            calc (N - 1) * N ^ (ℓ - 1) ≤ N * N ^ (ℓ - 1) := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
              _ = N ^ ℓ := by rw [← pow_succ', show ℓ - 1 + 1 = ℓ by omega])
  calc |∑ ℓ ∈ Finset.Icc 2 (m + 1), ∑ y ∈ ncaShell p ℓ, ∑ l : Fin N,
          (Real.log |x - treePt r a (idDef N) (m + 2) (Fin.snoc y l)| -
            Real.log |x - treePt r a (idDef N) (m + 1) y|)|
      ≤ ∑ ℓ ∈ Finset.Icc 2 (m + 1),
          (N : ℝ) ^ ℓ * ((128 * C₁ ^ 2 / chebGapConst ^ 2) * (N : ℝ) ^ 7 * r ^ (2 * ℓ)) :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hΔ3_shell)
    _ = (128 * C₁ ^ 2 / chebGapConst ^ 2) * (N : ℝ) ^ 7 *
          ∑ ℓ ∈ Finset.Icc 2 (m + 1), ((N : ℝ) * r ^ 2) ^ ℓ := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
        rw [mul_pow, ← pow_mul, mul_comm 2 ℓ]; ring
    _ ≤ (128 * C₁ ^ 2 / chebGapConst ^ 2) * (N : ℝ) ^ 7 *
          (2 * ((N : ℝ) * r ^ 2) ^ 2) := by
        gcongr; exact sum_geom_Icc_le (by positivity) hNr2_half (m + 1)
    _ = (256 * C₁ ^ 2 / chebGapConst ^ 2) * ((N : ℝ) ^ 9 * r ^ 4) := by ring

private lemma basic_error_delta3 {s C₁ : ℝ} (hs0 : 0 < s) (hs1 : s < 1 / 3) (hC₁ : 0 < C₁) :
    ∃ C₃ > 0, ∃ N₀ : ℕ, 2 ≤ N₀ ∧
      ∀ {N : ℕ}, N₀ ≤ N → ∀ {r : ℝ}, 0 < r → (N : ℝ) * r ^ s = 1 →
        ∀ {n : ℕ} {a : ∀ k, (Fin k → Fin N) → ℝ} (p : Fin n → Fin N) (k : Fin N),
          (∀ w : Fin 0 → Fin N, a 0 w = 1) →
          (∀ m ≤ n, ∀ w : Fin m → Fin N, 1 ≤ a m w) →
          (∀ m, m + 1 ≤ n → ∀ w : Fin (m + 1) → Fin N,
            a (m + 1) w ≤ C₁ * (N : ℝ) * Real.sin (chebAngle N (w (Fin.last m)))) →
          |djjDelta3 r a (idDef N) n p k| ≤ C₃ * ((N : ℝ) ^ 5 * r ^ 2 + (N : ℝ) ^ 9 * r ^ 4) := by
  obtain ⟨Cw, hCw_pos, hCw⟩ := sum_sin_rpow_div_chebNode_sub_pow_le (m := 2) le_rfl
  have hcpos := chebGapConst_pos
  have hM1 : 0 < max C₁ 1 := lt_of_lt_of_le hC₁ (le_max_left _ _)
  have hs_half : s < 1 / 2 := by linarith
  set ε_small : ℝ := min (1 / 2) (chebGapConst / (48 * max C₁ 1))
  have hε_pos : 0 < ε_small := lt_min (by norm_num) (by positivity)
  obtain ⟨N₀, hN₀_ge, hN₀⟩ := exists_large_N_one_third hs0 hs1 hε_pos
  set C₃ : ℝ := 8 * C₁ ^ 2 * Cw + 256 * C₁ ^ 2 / chebGapConst ^ 2
  refine ⟨C₃, by positivity, N₀, hN₀_ge, fun {N} hN {r} hr0 hr {n a} p k ha0 ha_lo ha_hi ↦ ?_⟩
  have hN2 : 2 ≤ N := hN₀_ge.trans hN
  have hN1 : 1 ≤ N := by omega
  have hNge1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN1
  have hN3r : (N : ℝ) ^ 3 * r ≤ ε_small := hN₀ hN hr0 hr
  have hN3r_half : (N : ℝ) ^ 3 * r ≤ 1 / 2 := hN3r.trans (min_le_left _ _)
  have hN3r_gap : (N : ℝ) ^ 3 * r ≤ chebGapConst / (48 * max C₁ 1) := hN3r.trans (min_le_right _ _)
  have hsmall : 48 * max C₁ 1 * (N : ℝ) ^ 2 * r ≤ chebGapConst := by
    have h1 : 48 * max C₁ 1 * ((N : ℝ) ^ 3 * r) ≤ chebGapConst :=
      (mul_le_mul_of_nonneg_left hN3r_gap (by positivity)).trans_eq (by field_simp [hM1.ne'])
    have h2 : (N : ℝ) ^ 2 * r ≤ (N : ℝ) ^ 3 * r := by
      have := pow_le_pow_right₀ hNge1 (show 2 ≤ 3 by omega); nlinarith
    nlinarith
  have hr_le : r ≤ (N : ℝ)⁻¹ ∧ r ≤ 1 / 2 := r_le_inv_and_half hN2 hs0 hs_half hr0 hr
  have hNr2_half : (N : ℝ) * r ^ 2 ≤ 1 / 2 := by
    have h1 : (N : ℝ) * r ≤ (N : ℝ) ^ 3 * r := by
      have : (N : ℝ) ≤ (N : ℝ) ^ 3 := by
        simpa using pow_le_pow_right₀ hNge1 (show 1 ≤ 3 by omega)
      nlinarith
    have h2 : (N : ℝ) * r ^ 2 ≤ (N : ℝ) * r := by rw [sq]; nlinarith [hr_le.2]
    exact h2.trans (h1.trans hN3r_half)
  have h4C1_N3r_half : (4 * C₁ / chebGapConst) * (N : ℝ) ^ 3 * r ≤ 1 / 2 := by
    have hC1_le : C₁ ≤ max C₁ 1 := le_max_left _ _
    have h1 : (4 * C₁ / chebGapConst) * ((N : ℝ) ^ 3 * r) ≤
        (4 * max C₁ 1 / chebGapConst) * (chebGapConst / (48 * max C₁ 1)) :=
      mul_le_mul (by gcongr) hN3r_gap (by positivity) (by positivity)
    have h2 : (4 * max C₁ 1 / chebGapConst) * (chebGapConst / (48 * max C₁ 1)) = 1 / 12 := by
      field_simp [hcpos.ne', hM1.ne']; ring
    linarith
  cases n with
  | zero =>
    have hempty : (Finset.univ.erase p : Finset (Fin 0 → Fin N)) = ∅ := by
      ext y; simp [Subsingleton.elim y p]
    rw [djjDelta3_def, hempty, Finset.sum_empty, abs_zero]; positivity
  | succ m =>
    have hΔ3_split : djjDelta3 r a (idDef N) (m + 1) p k =
        (∑ y ∈ ncaShell p 1, ∑ l : Fin N,
          (Real.log |treePt r a (idDef N) (m + 2) (Fin.snoc p k) -
              treePt r a (idDef N) (m + 2) (Fin.snoc y l)| -
            Real.log |treePt r a (idDef N) (m + 2) (Fin.snoc p k) -
              treePt r a (idDef N) (m + 1) y|)) +
        (∑ ℓ ∈ Finset.Icc 2 (m + 1), ∑ y ∈ ncaShell p ℓ, ∑ l : Fin N,
          (Real.log |treePt r a (idDef N) (m + 2) (Fin.snoc p k) -
              treePt r a (idDef N) (m + 2) (Fin.snoc y l)| -
            Real.log |treePt r a (idDef N) (m + 2) (Fin.snoc p k) -
              treePt r a (idDef N) (m + 1) y|)) := by
      rw [djjDelta3_def, erase_univ_eq_biUnion_ncaShell p, Finset.sum_biUnion
        (fun ℓ₁ _ ℓ₂ _ hne ↦ pairwise_disjoint_ncaShell p hne),
        show Finset.Icc 1 (m + 1) = insert 1 (Finset.Icc 2 (m + 1)) by
          ext ℓ; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
        Finset.sum_insert (by simp)]
    have hCw_j : ∑ i ∈ Finset.univ.erase (p (Fin.last m)),
        Real.sin (chebAngle N i) ^ 2 / |chebNode N (p (Fin.last m)) - chebNode N i| ^ 2 ≤
          Cw * (N : ℝ) ^ 2 := by
      have hw := hCw hN2 (a := 2) (by norm_num) (by norm_num) (p (Fin.last m))
      simpa only [Nat.cast_ofNat, sub_self, Real.rpow_zero, div_one, Real.rpow_two] using hw
    have hΔ3_one := basic_error_delta3_shell_one p k hN2 hC₁ hr0 hCw_j h4C1_N3r_half ha_lo ha_hi
    have hsep_nca : ∀ {ℓ : ℕ}, 1 ≤ ℓ → ℓ ≤ m + 1 → ∀ {y : Fin (m + 1) → Fin N},
        y ∈ ncaShell p ℓ →
        (chebGapConst / 4) * (N : ℝ) ^ (-2 : ℤ) * r ^ (m + 1 - ℓ) ≤
          |treePt r a (idDef N) (m + 1) p - treePt r a (idDef N) (m + 1) y| :=
      fun {ℓ} hℓ1 hℓm {y} hy ↦
        (treePt_sep_nca_prefix hN2 hs0 hs_half hC₁ hr0 hr ha0 ha_lo ha_hi
          (fun k _ w j ↦ idDef_bdd N k w j) (fun k _ w j l ↦ idDef_bilip N k w j l) hsmall
          le_rfl hℓ1 hℓm hy).1
    have hΔ3_tail := basic_error_delta3_tail p k hN2 hC₁ hr0 hr_le.2 hNr2_half h4C1_N3r_half
      ha_lo ha_hi hsep_nca
    rw [hΔ3_split]
    refine (abs_add_le _ _).trans ((add_le_add hΔ3_one hΔ3_tail).trans ?_)
    have h1 : 0 ≤ (8 * C₁ ^ 2 * Cw) * ((N : ℝ) ^ 9 * r ^ 4) := by positivity
    have h2 : 0 ≤ (256 * C₁ ^ 2 / chebGapConst ^ 2) * ((N : ℝ) ^ 5 * r ^ 2) := by positivity
    dsimp only [C₃]; linarith

/-- **Basic error estimate** (`lem:basic-error`, Section 3): for `0 < s < 1 / 3` and
`1 ≤ a_k(w) ≤ C₁ * N * sin θ_{j(w)}`, for all sufficiently large `N` (depending on `s` and `C₁`),
the DJJ error terms at generation `n + 1` satisfy
`|Δ₂| ≤ C₂ * (N ^ 3 * r + N ^ 6 * r ^ 2)` and `|Δ₃| ≤ C₃ * (N ^ 5 * r ^ 2 + N ^ 9 * r ^ 4)`. -/
theorem lemma_basic_error {s C₁ : ℝ} (hs0 : 0 < s) (hs1 : s < 1 / 3) (hC₁ : 0 < C₁) :
    ∃ C₂ > 0, ∃ C₃ > 0, ∃ N₀ : ℕ, 2 ≤ N₀ ∧
      ∀ {N : ℕ}, N₀ ≤ N → ∀ {r : ℝ}, 0 < r → (N : ℝ) * r ^ s = 1 →
        ∀ {n : ℕ} {a : ∀ k, (Fin k → Fin N) → ℝ} (p : Fin n → Fin N) (k : Fin N),
          (∀ w : Fin 0 → Fin N, a 0 w = 1) →
          (∀ m ≤ n, ∀ w : Fin m → Fin N, 1 ≤ a m w) →
          (∀ m, m + 1 ≤ n → ∀ w : Fin (m + 1) → Fin N,
            a (m + 1) w ≤ C₁ * (N : ℝ) * Real.sin (chebAngle N (w (Fin.last m)))) →
          |djjDelta2 r a (idDef N) n p k| ≤ C₂ * ((N : ℝ) ^ 3 * r + (N : ℝ) ^ 6 * r ^ 2) ∧
          |djjDelta3 r a (idDef N) n p k| ≤ C₃ * ((N : ℝ) ^ 5 * r ^ 2 + (N : ℝ) ^ 9 * r ^ 4) := by
  obtain ⟨C₂, hC₂, N₁, hN₁, h2⟩ := basic_error_delta2 hs0 hs1 hC₁
  obtain ⟨C₃, hC₃, N₂, hN₂, h3⟩ := basic_error_delta3 hs0 hs1 hC₁
  exact ⟨C₂, hC₂, C₃, hC₃, max N₁ N₂, hN₁.trans (le_max_left _ _),
    fun {N} hN {r} hr0 hr {n a} p k ha0 ha_lo ha_hi ↦
      ⟨h2 ((le_max_left _ _).trans hN) hr0 hr p k ha0 ha_lo ha_hi,
       h3 ((le_max_right _ _).trans hN) hr0 hr p k ha0 ha_lo ha_hi⟩⟩

end BasicError

/-! ### Key Induction Lemma for $0 < s < 1/3$ (`lem:basic-ind`) -/

section BasicInduction

/-- Inductive prefix of scale factors for the uncorrected $s < 1/3$ construction. -/
noncomputable def basicScalePrefix (N : ℕ) (r η : ℝ) :
    ℕ → (∀ k, (Fin k → Fin N) → ℝ)
  | 0 => fun _ _ ↦ 1
  | n + 1 =>
    let prev := basicScalePrefix N r η n
    fun k w ↦ if h : k = n + 1 then
      let w' : Fin (n + 1) → Fin N := h ▸ w
      let e := (N : ℝ) ^ (n + 1) *
        (treeDiscretePotential r prev (idDef N) (n + 1) w' - potConstSeq N r η (n + 1)) -
        chebProfile N (w' (Fin.last n))
      scaleChoice N η (w' (Fin.last n)) e
    else prev k w

/-- Scale factor family `a_k(w)` for the uncorrected $s < 1/3$ construction. -/
noncomputable def basicScale (N : ℕ) (r η : ℝ) (k : ℕ) (w : Fin k → Fin N) : ℝ :=
  basicScalePrefix N r η k k w

/-- Definitional formula for `basicScale`. -/
theorem basicScale_def (N : ℕ) (r η : ℝ) (k : ℕ) (w : Fin k → Fin N) :
    basicScale N r η k w = basicScalePrefix N r η k k w := by rfl

private lemma basicScalePrefix_eq_of_le (N : ℕ) (r η : ℝ) {m n : ℕ} (hmn : m ≤ n) :
    ∀ {k : ℕ}, k ≤ m → ∀ w : Fin k → Fin N,
      basicScalePrefix N r η n k w = basicScalePrefix N r η m k w := by
  induction n with
  | zero =>
    obtain rfl : m = 0 := by omega
    intro k _ w; rfl
  | succ n' ih =>
    rcases eq_or_lt_of_le hmn with rfl | hlt
    · intro k _ w; rfl
    · intro k hk w
      have hne : k ≠ n' + 1 := by omega
      simp only [basicScalePrefix, hne, ↓reduceDIte]
      exact ih (by omega) hk w

private lemma basicScalePrefix_eq_basicScale (N : ℕ) (r η : ℝ) {k n : ℕ} (hkn : k ≤ n)
    (w : Fin k → Fin N) :
    basicScalePrefix N r η n k w = basicScale N r η k w := by
  rw [basicScale_def]
  exact basicScalePrefix_eq_of_le N r η hkn le_rfl w

/-- Generation-`0` scale factor equals `1`. -/
theorem basicScale_zero (N : ℕ) (r η : ℝ) (w : Fin 0 → Fin N) :
    basicScale N r η 0 w = 1 := by
  rfl

/-- Generation-`n + 1` recursive formula for `basicScale`. -/
theorem basicScale_succ (N : ℕ) (r η : ℝ) (n : ℕ) (w : Fin (n + 1) → Fin N) :
    basicScale N r η (n + 1) w =
      scaleChoice N η (w (Fin.last n))
        ((N : ℝ) ^ (n + 1) *
          (treeDiscretePotential r (basicScale N r η) (idDef N) (n + 1) w -
            potConstSeq N r η (n + 1)) -
          chebProfile N (w (Fin.last n))) := by
  rw [basicScale_def]
  simp only [basicScalePrefix, ↓reduceDIte]
  congr 4
  exact treeDiscretePotential_congr_lt r
    (fun k hk u ↦ basicScalePrefix_eq_basicScale N r η (by omega) u)
    (fun _ _ _ _ ↦ rfl) w

/-- **Key induction lemma for $0 < s < 1/3$** (`lem:basic-ind`, Section 3): for every `η > 0`
and `0 < s < 1 / 3`, for all sufficiently large `N` (with `N * r ^ s = 1`), the scale family
`a = basicScale N r η` satisfies `a 0 = 1`, `1 ≤ a k w ≤ C₁ * N * sin θ_{j(w)}`, and
`g_n(w) = c_n + N^{-n} (β_{j(w)} + e_n(w))` with `|e_n(w)| ≤ η` for all `n ≥ 1`, where
`c_n = potConstSeq N r η n` converges to a finite limit. -/
theorem lemma_basic_ind {s η : ℝ} (hs0 : 0 < s) (hs1 : s < 1 / 3) (hη : 0 < η) :
    ∃ C₁ > 0, ∃ N₀ : ℕ, 2 ≤ N₀ ∧
      ∀ {N : ℕ}, N₀ ≤ N → ∀ {r : ℝ}, 0 < r → (N : ℝ) * r ^ s = 1 →
        let a := basicScale N r η
        let c := potConstSeq N r η
        (∀ w : Fin 0 → Fin N, a 0 w = 1) ∧
        (∀ n (w : Fin n → Fin N), 1 ≤ a n w) ∧
        (∀ k (w : Fin (k + 1) → Fin N),
          a (k + 1) w ≤ C₁ * (N : ℝ) * Real.sin (chebAngle N (w (Fin.last k)))) ∧
        (∀ k (w : Fin (k + 1) → Fin N),
          |(N : ℝ) ^ (k + 1) * (treeDiscretePotential r a (idDef N) (k + 1) w - c (k + 1)) -
            chebProfile N (w (Fin.last k))| ≤ η) ∧
        ∃ c_inf : ℝ, Tendsto c atTop (𝓝 c_inf) := by
  set C₁ : ℝ := 2 * Real.exp (4 * η)
  have hC₁ : 0 < C₁ := by positivity
  obtain ⟨C₂, hC₂, C₃, hC₃, N₁, hN₁_ge, herr⟩ := lemma_basic_error hs0 hs1 hC₁
  set ε : ℝ := min 1 (η / (2 * (C₂ + C₃)))
  have hε : 0 < ε := lt_min one_pos (by positivity)
  obtain ⟨N₂, hN₂_ge, hN₂⟩ := exists_large_N_one_third hs0 hs1 hε
  refine ⟨C₁, hC₁, max N₁ N₂, hN₁_ge.trans (le_max_left _ _), fun {N} hN {r} hr0 hr ↦ ?_⟩
  have hN1_le : N₁ ≤ N := (le_max_left _ _).trans hN
  have hN2_le : N₂ ≤ N := (le_max_right _ _).trans hN
  have hN2 : 2 ≤ N := hN₁_ge.trans hN1_le
  have hN1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hNge1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN1
  have hN3r : (N : ℝ) ^ 3 * r ≤ ε := hN₂ hN2_le hr0 hr
  have hN3r_le1 : (N : ℝ) ^ 3 * r ≤ 1 := hN3r.trans (min_le_left _ _)
  have hN3r_η : (N : ℝ) ^ 3 * r ≤ η / (2 * (C₂ + C₃)) := hN3r.trans (min_le_right _ _)
  let a := basicScale N r η
  let c := potConstSeq N r η
  let err : ∀ k, (Fin (k + 1) → Fin N) → ℝ := fun k w ↦
    (N : ℝ) ^ (k + 1) * (treeDiscretePotential r a (idDef N) (k + 1) w - c (k + 1)) -
      chebProfile N (w (Fin.last k))
  have ha0 : ∀ w : Fin 0 → Fin N, a 0 w = 1 := basicScale_zero N r η
  -- Main induction on `k : ℕ`: error bound `|err k w| ≤ η` for all `k` and `w`.
  have herr_ind : ∀ k : ℕ, (∀ m ≤ k, ∀ w : Fin (m + 1) → Fin N, |err m w| ≤ η) := by
    intro k
    induction k with
    | zero =>
      intro m hm w
      obtain rfl : m = 0 := by omega
      have hg1 : treeDiscretePotential r a (idDef N) 1 w =
          ((N : ℝ))⁻¹ * chebInteraction N (w 0) := by
        rw [treeDiscretePotential_def, pow_one]
        congr 1
        rw [chebInteraction_def]
        refine Finset.sum_bij (fun u _ ↦ u 0)
          (fun u hu ↦ Finset.mem_erase.mpr ⟨fun heq ↦ (Finset.mem_erase.mp hu).1
            (funext fun i ↦ by rw [Subsingleton.elim i 0]; exact heq), Finset.mem_univ _⟩)
          (fun u₁ _ u₂ _ h ↦ funext fun i ↦ by rw [Subsingleton.elim i 0]; exact h)
          (fun l hl ↦ ⟨fun _ ↦ l, Finset.mem_erase.mpr ⟨fun heq ↦
            (Finset.mem_erase.mp hl).1 (congrFun heq 0), Finset.mem_univ _⟩, rfl⟩)
          (fun u _ ↦ ?_)
        have hpt : ∀ v : Fin 1 → Fin N, treePt r a (idDef N) 1 v = chebNode N (v 0) := fun v ↦ by
          conv_lhs => rw [← Fin.snoc_init_self v]
          rw [treePt_snoc_eq_add_treeScale, treePt_zero, treeScale_def, ha0, pow_zero, mul_one,
            one_mul, zero_add, idDef_apply]
          rfl
        rw [hpt w, hpt u]
      have hzero : err 0 w = 0 := by
        dsimp only [err, c]
        rw [pow_one, hg1, potConstSeq_one, chebProfile_def]
        have hlast : w (Fin.last 0) = w 0 := rfl
        rw [hlast]; field_simp [hNpos.ne']; ring
      rw [hzero, abs_zero]; exact hη.le
    | succ k ih =>
      intro m hm w
      rcases eq_or_lt_of_le hm with rfl | hlt
      · -- Step `k + 1`: `w = Fin.snoc p l` with `p : Fin (k + 1) → Fin N`, `l : Fin N`
        let p : Fin (k + 1) → Fin N := Fin.init w
        let l : Fin N := w (Fin.last (k + 1))
        have hw_eq : w = Fin.snoc p l := (Fin.snoc_init_self w).symm
        have ha_lo_k : ∀ t ≤ k + 1, ∀ u : Fin t → Fin N, 1 ≤ a t u := by
          rintro (_ | t) ht u
          · rw [ha0 u]
          · rw [show a (t + 1) u = scaleChoice N η (u (Fin.last t)) (err t u) from
              basicScale_succ N r η t u]
            exact one_le_scaleChoice hN2 (ih t (by omega) u) _
        have ha_hi_k : ∀ t, t + 1 ≤ k + 1 → ∀ u : Fin (t + 1) → Fin N,
            a (t + 1) u ≤ C₁ * (N : ℝ) * Real.sin (chebAngle N (u (Fin.last t))) := by
          intro t ht u
          rw [show a (t + 1) u = scaleChoice N η (u (Fin.last t)) (err t u) from
            basicScale_succ N r η t u]
          exact scaleChoice_le hN2 (ih t (by omega) u) _
        have hΔ1 : djjDelta1 r a (idDef N) (k + 1) p l =
            ((N : ℝ) - 1) * (Real.log (a (k + 1) p) + ((k + 1 : ℕ) : ℝ) * Real.log r) +
              chebInteractionMax N + chebProfile N l := by
          have hap_pos : 0 < a (k + 1) p := lt_of_lt_of_le one_pos (ha_lo_k (k + 1) le_rfl p)
          have hρp_pos : 0 < treeScale r a (k + 1) p := treeScale_pos hr0 hap_pos
          have h1 := djjDelta1_eq_of_id hN1 (r := r) (a := a) (Q := idDef N) (n := k + 1)
            (p := p) (k := l) hρp_pos (fun _ ↦ rfl)
          rw [h1, treeScale_def, Real.log_mul hap_pos.ne' (pow_pos hr0 (k + 1)).ne',
            Real.log_pow]
        have hstep := treeDiscretePotential_sub_parent (r := r) (a := a) (Q := idDef N) hN1
          (k + 1) p l
        have hcancel : (N : ℝ) * (chebProfile N (p (Fin.last k)) + err k p) +
            ((N : ℝ) - 1) * Real.log (a (k + 1) p) = (N : ℝ) * η := by
          rw [show a (k + 1) p = scaleChoice N η (p (Fin.last k)) (err k p) from
            basicScale_succ N r η k p]
          exact scaleChoice_cancel hN2 η (p (Fin.last k)) (err k p)
        have hgp : treeDiscretePotential r a (idDef N) (k + 1) p =
            c (k + 1) + ((N : ℝ) ^ (k + 1))⁻¹ * (chebProfile N (p (Fin.last k)) + err k p) := by
          dsimp only [err]
          have hne : (N : ℝ) ^ (k + 1) ≠ 0 := (pow_pos hNpos (k + 1)).ne'
          field_simp [hne]; ring
        have herr_eq : err (k + 1) w =
            djjDelta2 r a (idDef N) (k + 1) p l + djjDelta3 r a (idDef N) (k + 1) p l := by
          have hlast : w (Fin.last (k + 1)) = l := rfl
          dsimp only [err]
          rw [hlast, hw_eq]
          have hgw : treeDiscretePotential r a (idDef N) (k + 2) (Fin.snoc p l) =
              treeDiscretePotential r a (idDef N) (k + 1) p +
                ((N : ℝ) ^ (k + 2))⁻¹ * (djjDelta1 r a (idDef N) (k + 1) p l +
                  djjDelta2 r a (idDef N) (k + 1) p l + djjDelta3 r a (idDef N) (k + 1) p l) := by
            linarith [hstep]
          rw [hgw, hgp, hΔ1, show c (k + 2) = c (k + 1) + ((N : ℝ) ^ (k + 2))⁻¹ *
            (((N : ℝ) - 1) * ((k + 1 : ℕ) : ℝ) * Real.log r + chebInteractionMax N +
              (N : ℝ) * η) from potConstSeq_succ_succ N r η k]
          have hne1 : (N : ℝ) ^ (k + 1) ≠ 0 := (pow_pos hNpos (k + 1)).ne'
          have hne2 : (N : ℝ) ^ (k + 2) ≠ 0 := (pow_pos hNpos (k + 2)).ne'
          have hpow : (N : ℝ) ^ (k + 2) = (N : ℝ) ^ (k + 1) * (N : ℝ) := pow_succ _ _
          have hdiff : (N : ℝ) ^ (k + 2) *
              (c (k + 1) + ((N : ℝ) ^ (k + 1))⁻¹ * (chebProfile N (p (Fin.last k)) + err k p) +
                ((N : ℝ) ^ (k + 2))⁻¹ *
                  ((((N : ℝ) - 1) * (Real.log (a (k + 1) p) + ((k + 1 : ℕ) : ℝ) * Real.log r) +
                    chebInteractionMax N + chebProfile N l) +
                    djjDelta2 r a (idDef N) (k + 1) p l + djjDelta3 r a (idDef N) (k + 1) p l) -
                (c (k + 1) + ((N : ℝ) ^ (k + 2))⁻¹ *
                  (((N : ℝ) - 1) * ((k + 1 : ℕ) : ℝ) * Real.log r + chebInteractionMax N +
                    (N : ℝ) * η))) =
              ((N : ℝ) * (chebProfile N (p (Fin.last k)) + err k p) +
                ((N : ℝ) - 1) * Real.log (a (k + 1) p) - (N : ℝ) * η) +
              chebProfile N l +
              djjDelta2 r a (idDef N) (k + 1) p l + djjDelta3 r a (idDef N) (k + 1) p l := by
            field_simp [hne1, hne2]
            rw [hpow]; ring
          rw [hdiff, hcancel]; ring
        obtain ⟨hΔ2, hΔ3⟩ := herr hN1_le hr0 hr p l ha0 ha_lo_k ha_hi_k
        have hN6r2 : (N : ℝ) ^ 6 * r ^ 2 ≤ (N : ℝ) ^ 3 * r := by
          have : (N : ℝ) ^ 6 * r ^ 2 = ((N : ℝ) ^ 3 * r) ^ 2 := by ring
          rw [this, sq]
          exact mul_le_of_le_one_right (by positivity) hN3r_le1
        have hN5r2 : (N : ℝ) ^ 5 * r ^ 2 ≤ (N : ℝ) ^ 3 * r := by
          have : (N : ℝ) ^ 5 * r ^ 2 ≤ (N : ℝ) ^ 6 * r ^ 2 := by
            have := pow_le_pow_right₀ hNge1 (show 5 ≤ 6 by omega); gcongr
          exact this.trans hN6r2
        have hN9r4 : (N : ℝ) ^ 9 * r ^ 4 ≤ (N : ℝ) ^ 3 * r := by
          have hr1 : r ≤ 1 := (r_le_inv_and_half hN2 hs0 (by linarith) hr0 hr).2.trans (by norm_num)
          have h1 : (N : ℝ) ^ 9 * r ^ 4 ≤ ((N : ℝ) ^ 3 * r) ^ 3 := by
            calc (N : ℝ) ^ 9 * r ^ 4 = ((N : ℝ) ^ 9 * r ^ 3) * r := by ring
              _ ≤ ((N : ℝ) ^ 9 * r ^ 3) * 1 :=
                mul_le_mul_of_nonneg_left hr1 (by positivity)
              _ = ((N : ℝ) ^ 3 * r) ^ 3 := by ring
          have h3 : ((N : ℝ) ^ 3 * r) ^ 3 ≤ (N : ℝ) ^ 3 * r := by
            have := pow_le_pow_of_le_one (by positivity : 0 ≤ (N : ℝ) ^ 3 * r) hN3r_le1
              (show 1 ≤ 3 by omega)
            simpa using this
          exact h1.trans h3
        rw [herr_eq]
        calc |djjDelta2 r a (idDef N) (k + 1) p l + djjDelta3 r a (idDef N) (k + 1) p l|
            ≤ |djjDelta2 r a (idDef N) (k + 1) p l| + |djjDelta3 r a (idDef N) (k + 1) p l| :=
              abs_add_le _ _
          _ ≤ C₂ * ((N : ℝ) ^ 3 * r + (N : ℝ) ^ 6 * r ^ 2) +
                C₃ * ((N : ℝ) ^ 5 * r ^ 2 + (N : ℝ) ^ 9 * r ^ 4) := add_le_add hΔ2 hΔ3
          _ ≤ C₂ * ((N : ℝ) ^ 3 * r + (N : ℝ) ^ 3 * r) +
                C₃ * ((N : ℝ) ^ 3 * r + (N : ℝ) ^ 3 * r) := by gcongr
          _ = 2 * (C₂ + C₃) * ((N : ℝ) ^ 3 * r) := by ring
          _ ≤ 2 * (C₂ + C₃) * (η / (2 * (C₂ + C₃))) :=
              mul_le_mul_of_nonneg_left hN3r_η (by positivity)
          _ = η := by field_simp [(by positivity : (0 : ℝ) < 2 * (C₂ + C₃)).ne']
      · exact ih m (by omega) w
  have herr_all : ∀ k (w : Fin (k + 1) → Fin N), |err k w| ≤ η := fun k w ↦ herr_ind k k le_rfl w
  refine ⟨ha0, ?_, ?_, herr_all, exists_tendsto_potConstSeq hN2 r η⟩
  · rintro (_ | k) w
    · rw [basicScale_zero]
    · rw [basicScale_succ]
      exact one_le_scaleChoice hN2 (herr_all k w) _
  · intro k w
    rw [basicScale_succ]
    exact scaleChoice_le hN2 (herr_all k w) _

end BasicInduction

/-! ### Harmonic-Measure Identification and Theorem `thm:one-third` -/

section HarmonicMeasureBridge

/-- Shared potential-to-harmonic-measure bridge for separated $N$-adic Chebyshev trees:
if the tree parameters `(a, Q)` satisfy the Ahlfors separation hypotheses and the discrete
logarithmic potentials satisfy the Chebyshev-profile approximation
`|N^{k+1} * (g_{k+1}(w) - c_{k+1}) - β_{w_k}| ≤ η` with `c_n → c_inf`, then the compact limit set
`K = treeLimitSetℂ r a Q ⊆ ℝ ⊂ ℂ` is nonempty, $s$-Ahlfors regular, and Dirichlet-regular, and its
exterior harmonic measure `ω = exteriorHarmonicMeasureInf K hreg hKne` coincides with
`treeLimitMeasure r a Q`, is equivalent on all Borel subsets of `K` to `μH[s].restrict K`, and
has exact Hausdorff dimension `ENNReal.ofReal s`. -/
theorem treeLimitSet_harmonicMeasure_equiv_and_dim {N : ℕ} {s C₁ r η : ℝ}
    {a : ∀ n, (Fin n → Fin N) → ℝ} {Q : ∀ n, (Fin n → Fin N) → ℝ → ℝ} {c : ℕ → ℝ} {c_inf : ℝ}
    (hN : 2 ≤ N) (hs0 : 0 < s) (hs1 : s < 1 / 2) (hC₁ : 0 < C₁)
    (hr0 : 0 < r) (hr : (N : ℝ) * r ^ s = 1)
    (ha0 : ∀ w : Fin 0 → Fin N, a 0 w = 1)
    (ha_lo : ∀ n (w : Fin n → Fin N), 1 ≤ a n w)
    (ha_hi : ∀ k (w : Fin (k + 1) → Fin N),
      a (k + 1) w ≤ C₁ * (N : ℝ) * Real.sin (chebAngle N (w (Fin.last k))))
    (hQ_bdd : ∀ n (w : Fin n → Fin N) (j : Fin N), |Q n w (chebNode N j)| ≤ 2)
    (hsmall : 48 * C₁ * (N : ℝ) ^ 2 * r ≤ chebGapConst)
    (hQ_bilip : ∀ n (w : Fin n → Fin N) (j k : Fin N),
      |chebNode N j - chebNode N k| / 2 ≤ |Q n w (chebNode N j) - Q n w (chebNode N k)| ∧
        |Q n w (chebNode N j) - Q n w (chebNode N k)| ≤ 2 * |chebNode N j - chebNode N k|)
    (hc : Tendsto c atTop (𝓝 c_inf))
    (herr : ∀ k (w : Fin (k + 1) → Fin N),
      |(N : ℝ) ^ (k + 1) * (treeDiscretePotential r a Q (k + 1) w - c (k + 1)) -
        chebProfile N (w (Fin.last k))| ≤ η) :
    let K : Set ℂ := treeLimitSetℂ r a Q
    ∃ (hreg : IsDirichletRegularCompact K) (hKne : K.Nonempty),
      IsCompact K ∧ (∀ z ∈ K, z.im = 0) ∧ IsAhlforsDavidRegularSet s K ∧
      exteriorHarmonicMeasureInf K hreg hKne = treeLimitMeasure r a Q ∧
      (∃ C : ℝ, 1 ≤ C ∧ ∀ F : Set ℂ, MeasurableSet F → F ⊆ K →
        ENNReal.ofReal C⁻¹ * (μH[s].restrict K) F ≤ exteriorHarmonicMeasureInf K hreg hKne F ∧
        exteriorHarmonicMeasureInf K hreg hKne F ≤ ENNReal.ofReal C * (μH[s].restrict K) F) ∧
      HasMeasureHausdorffDim (exteriorHarmonicMeasureInf K hreg hKne) (ENNReal.ofReal s) ∧
      measureHausdorffDim (exteriorHarmonicMeasureInf K hreg hKne) = ENNReal.ofReal s := by
  classical
  have hN1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  set K : Set ℂ := treeLimitSetℂ r a Q
  set μ : Measure ℂ := treeLimitMeasure r a Q
  have hK_comp : IsCompact K :=
    isCompact_treeLimitSetℂ hN hs0 hs1 hC₁ hr0 hr ha0 ha_lo ha_hi hQ_bdd
  have hK_im : ∀ z ∈ K, z.im = 0 := fun _ hz ↦ im_eq_zero_of_mem_treeLimitSetℂ r a Q hz
  have hK_ne : K.Nonempty := treeLimitSetℂ_nonempty r a Q hN1
  have hμ_prob : IsProbabilityMeasure μ :=
    isProbabilityMeasure_treeLimitMeasure hN hs0 hs1 hC₁ hr0 hr ha0 ha_lo ha_hi hQ_bdd
  have hμ_compl : μ Kᶜ = 0 :=
    treeLimitMeasure_compl_eq_zero hN hs0 hs1 hC₁ hr0 hr ha0 ha_lo ha_hi hQ_bdd
  set c₁ : ℝ := (N : ℝ)⁻¹ * (10 * C₁ * (N : ℝ)) ^ (-s)
  set c₂ : ℝ := (chebGapConst / 4 * (N : ℝ) ^ (-2 : ℤ)) ^ (-s)
  have hahlf : IsAhlforsRegularUpTo μ s c₁ c₂ (ENNReal.ofReal (20 * C₁ * (N : ℝ))) K :=
    isAhlforsRegularUpTo_treeLimitMeasure hN hs0 hs1 hC₁ hr0 hr ha0 ha_lo ha_hi
      hQ_bdd hsmall hQ_bilip
  have hreg : IsDirichletRegularCompact K :=
    isDirichletRegularCompact_of_isAhlforsRegularUpTo hs0 hK_comp hμ_compl hahlf
  have hpot_cont : Continuous (planarLogPotential μ) :=
    continuous_planarLogPotential_of_isAhlforsRegularUpTo hs0 hK_comp hμ_compl hahlf
  have happrox : ∀ (k : ℕ) (w : Fin (k + 1) → Fin N),
      |treeDiscretePotential r a Q (k + 1) w - c (k + 1) -
          ((N : ℝ) ^ (k + 1))⁻¹ * chebProfile N (w (Fin.last k))| ≤
        ((N : ℝ) ^ (k + 1))⁻¹ * η := fun k w ↦ by
    have hpow_pos : (0 : ℝ) < (N : ℝ) ^ (k + 1) := pow_pos hNpos (k + 1)
    have hmul := mul_le_mul_of_nonneg_left (herr k w) (inv_nonneg.mpr hpow_pos.le)
    have heq : treeDiscretePotential r a Q (k + 1) w - c (k + 1) -
          ((N : ℝ) ^ (k + 1))⁻¹ * chebProfile N (w (Fin.last k)) =
        ((N : ℝ) ^ (k + 1))⁻¹ *
          ((N : ℝ) ^ (k + 1) * (treeDiscretePotential r a Q (k + 1) w - c (k + 1)) -
            chebProfile N (w (Fin.last k))) := by
      field_simp [hpow_pos.ne']
    rw [heq, abs_mul, abs_of_pos (inv_pos.mpr hpow_pos)]
    exact hmul
  have hpot_const : EqOn (planarLogPotential μ) (fun _ ↦ c_inf) K :=
    planarLogPotential_eqOn_const_of_chebProfile_approx hN hs0 hs1 hC₁ hr0 hr ha0 ha_lo ha_hi
      hQ_bdd hsmall hQ_bilip hc happrox
  have hω_eq : exteriorHarmonicMeasureInf K hreg hK_ne = μ :=
    (exteriorHarmonicMeasureInf_eq_of_planarLogPotential_eqOn hreg hK_ne hμ_compl hpot_cont
      ⟨c_inf, hpot_const⟩).symm
  have _ : IsProbabilityMeasure (exteriorHarmonicMeasureInf K hreg hK_ne) :=
    isProbabilityMeasure_exteriorHarmonicMeasureInf K hreg hK_ne
  -- Two-sided Borel equivalence between `μ` and `μH[s].restrict K`.
  have hμ_le_H : ∀ F : Set ℂ, MeasurableSet F → F ⊆ K →
      μ F ≤ ENNReal.ofReal c₂ * (μH[s].restrict K) F := by
    intro F hF hFK
    rw [Measure.restrict_apply hF, Set.inter_eq_left.mpr hFK]
    exact hahlf.measure_le_hausdorffMeasure hFK
  have hH_le_μ : ∀ F : Set ℂ, MeasurableSet F → F ⊆ K →
      (μH[s].restrict K) F ≤ ENNReal.ofReal (10 ^ s / c₁) * μ F := by
    intro F hF hFK
    rw [Measure.restrict_apply hF, Set.inter_eq_left.mpr hFK]
    have houter : μ F = ⨅ (U : Set ℂ) (_ : F ⊆ U) (_ : IsOpen U), μ U :=
      Set.measure_eq_iInf_isOpen F μ
    have hmul_inf : ENNReal.ofReal (10 ^ s / c₁) * μ F =
        ⨅ (U : Set ℂ) (_ : F ⊆ U) (_ : IsOpen U), ENNReal.ofReal (10 ^ s / c₁) * μ U := by
      rw [houter]
      have hne : ENNReal.ofReal (10 ^ s / c₁) ≠ ⊤ := ENNReal.ofReal_ne_top
      simp_rw [ENNReal.mul_iInf_of_ne (ENNReal.ofReal_pos.mpr
        (div_pos (Real.rpow_pos_of_pos (by norm_num) s) hahlf.c₁_pos)).ne' hne]
    rw [hmul_inf]
    refine le_iInf fun U ↦ le_iInf fun hFU ↦ le_iInf fun hU ↦ ?_
    exact (hahlf.hausdorffMeasure_le_measure_inter_of_isOpen hFK hU hFU).trans
      (mul_le_mul_of_nonneg_left (measure_mono inter_subset_right) zero_le)
  set C : ℝ := max 1 (max c₂ (10 ^ s / c₁))
  have hC_ge1 : 1 ≤ C := le_max_left _ _
  have hC_pos : 0 < C := lt_of_lt_of_le one_pos hC_ge1
  have hc2_le : c₂ ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have h10_le : 10 ^ s / c₁ ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  have hCinv_le : ∀ F : Set ℂ, MeasurableSet F → F ⊆ K →
      ENNReal.ofReal C⁻¹ * (μH[s].restrict K) F ≤ μ F ∧
      μ F ≤ ENNReal.ofReal C * (μH[s].restrict K) F := fun F hF hFK ↦ by
    refine ⟨?_, (hμ_le_H F hF hFK).trans (mul_le_mul_of_nonneg_right
      (ENNReal.ofReal_le_ofReal hc2_le) zero_le)⟩
    have h1 := (hH_le_μ F hF hFK).trans (mul_le_mul_of_nonneg_right
      (ENNReal.ofReal_le_ofReal h10_le) zero_le)
    have hmul := mul_le_mul_of_nonneg_left h1 (zero_le : 0 ≤ ENNReal.ofReal C⁻¹)
    rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hC_pos.le),
      inv_mul_cancel₀ hC_pos.ne', ENNReal.ofReal_one, one_mul] at hmul
    exact hmul
  -- Exact Hausdorff dimension `HasMeasureHausdorffDim μ (ENNReal.ofReal s)`.
  have hdimH_K : dimH K = ENNReal.ofReal s := hahlf.dimH_eq hK_ne (measure_ne_top μ K)
  have hup_le : upperMeasureHausdorffDim μ ≤ ENNReal.ofReal s :=
    (upperMeasureHausdorffDim_le_of_compl_eq_zero hμ_compl).trans_eq hdimH_K
  have hlo_ge : ENNReal.ofReal s ≤ lowerMeasureHausdorffDim μ := by
    rw [lowerMeasureHausdorffDim_def]
    refine le_iInf fun B ↦ le_iInf fun hB ↦ le_iInf fun hμB ↦ ?_
    have hBK_pos : 0 < μ (B ∩ K) := by
      refine pos_iff_ne_zero.mpr fun h0 ↦ hμB.ne' (le_antisymm ?_ zero_le)
      calc μ B ≤ μ (B ∩ K ∪ Kᶜ) := measure_mono fun z hz ↦
            if hzK : z ∈ K then Or.inl ⟨hz, hzK⟩ else Or.inr hzK
        _ ≤ μ (B ∩ K) + μ Kᶜ := measure_union_le _ _
        _ = 0 := by simp [h0, hμ_compl]
    have hH_BK_pos : 0 < μH[s] (B ∩ K) := by
      have hle := hahlf.measure_le_hausdorffMeasure (inter_subset_right : B ∩ K ⊆ K)
      refine pos_iff_ne_zero.mpr fun h0 ↦ hBK_pos.ne' (le_antisymm ?_ zero_le)
      simpa [h0] using hle
    have hH_B_pos : 0 < μH[s] B := hH_BK_pos.trans_le (measure_mono inter_subset_left)
    have hs_nonneg : 0 ≤ s := hs0.le
    let s₀ : NNReal := Real.toNNReal s
    have hs₀ : (s₀ : ℝ) = s := Real.coe_toNNReal s hs_nonneg
    have hle_dimH : (s₀ : ℝ≥0∞) ≤ dimH B :=
      le_dimH_of_hausdorffMeasure_ne_zero (by rw [hs₀]; exact hH_B_pos.ne')
    exact hle_dimH
  have hμ_ne0 : μ ≠ 0 := IsProbabilityMeasure.ne_zero μ
  have hle_lu := lowerMeasureHausdorffDim_le_upperMeasureHausdorffDim hμ_ne0
  have hhas : HasMeasureHausdorffDim μ (ENNReal.ofReal s) :=
    ⟨le_antisymm (hle_lu.trans hup_le) hlo_ge, le_antisymm hup_le (hlo_ge.trans hle_lu)⟩
  have hhas_ω : HasMeasureHausdorffDim (exteriorHarmonicMeasureInf K hreg hK_ne)
      (ENNReal.ofReal s) := by rw [hω_eq]; exact hhas
  exact ⟨hreg, hK_ne, hK_comp, hK_im, hahlf.isUnifLocAhlforsRegularOn.isAhlforsDavidRegularSet,
    hω_eq, ⟨C, hC_ge1, fun F hF hFK ↦ by rw [hω_eq]; exact hCinv_le F hF hFK⟩,
    hhas_ω, hhas_ω.measureHausdorffDim_eq⟩

/-- **Theorem `thm:one-third`** (Section 3): for every $0 < s < 1/3$, there exists a nonempty
compact $s$-Ahlfors regular subset $K \subset \mathbb{R} \subset \mathbb{C}$ (hence
Dirichlet-regular) such that the exterior harmonic measure $\omega^\infty$ of
$\mathbb{C} \setminus K$ with pole at infinity is equivalent on all Borel subsets of $K$ to
$\mathcal{H}^s|_K$, and in particular $\dim_{\mathcal{H}} \omega^\infty = s$. -/
theorem theorem_one_third {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1 / 3) :
    ∃ (K : Set ℂ) (hreg : IsDirichletRegularCompact K) (hKne : K.Nonempty),
      IsCompact K ∧ (∀ z ∈ K, z.im = 0) ∧ IsAhlforsDavidRegularSet s K ∧
      (∃ C : ℝ, 1 ≤ C ∧ ∀ F : Set ℂ, MeasurableSet F → F ⊆ K →
        ENNReal.ofReal C⁻¹ * (μH[s].restrict K) F ≤ exteriorHarmonicMeasureInf K hreg hKne F ∧
        exteriorHarmonicMeasureInf K hreg hKne F ≤ ENNReal.ofReal C * (μH[s].restrict K) F) ∧
      HasMeasureHausdorffDim (exteriorHarmonicMeasureInf K hreg hKne) (ENNReal.ofReal s) ∧
      measureHausdorffDim (exteriorHarmonicMeasureInf K hreg hKne) = ENNReal.ofReal s := by
  have hs_half : s < 1 / 2 := by linarith
  obtain ⟨C₁, hC₁, N₁, hN₁_ge, hind⟩ := lemma_basic_ind hs0 hs1 one_pos
  obtain ⟨N₂, hN₂_ge, htree⟩ := exists_tree_large_N hs0 hs_half hC₁
  set N : ℕ := max N₁ N₂
  have hN1 : N₁ ≤ N := le_max_left _ _
  have hN2 : N₂ ≤ N := le_max_right _ _
  have hN_ge2 : 2 ≤ N := hN₁_ge.trans hN1
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  set r : ℝ := (N : ℝ) ^ (-(1 / s))
  have hr0 : 0 < r := Real.rpow_pos_of_pos hNpos _
  have hr : (N : ℝ) * r ^ s = 1 := by
    dsimp only [r]
    rw [← Real.rpow_mul hNpos.le, neg_mul, one_div_mul_cancel hs0.ne',
      Real.rpow_neg_one, mul_inv_cancel₀ hNpos.ne']
  obtain ⟨ha0, ha_lo, ha_hi, herr, ⟨c_inf, hc⟩⟩ := hind hN1 hr0 hr
  have hsmall := htree hN2 hr0 hr
  obtain ⟨hreg, hKne, hcomp, him, hadr, _, hequiv, hhas, hdim⟩ :=
    treeLimitSet_harmonicMeasure_equiv_and_dim hN_ge2 hs0 hs_half hC₁ hr0 hr ha0 ha_lo ha_hi
      (idDef_bdd N) hsmall (idDef_bilip N) hc herr
  exact ⟨treeLimitSetℂ r (basicScale N r 1) (idDef N), hreg, hKne, hcomp, him, hadr, hequiv,
    hhas, hdim⟩

end HarmonicMeasureBridge

end Papers.arxiv_2610_15805
