module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yiming Ding, Wolfgang Steiner, Yun Sun,
   "Open dynamical systems in topologically expansive decreasing Lorenz maps", arXiv:2610.03327,
   https://arxiv.org/abs/2610.03327. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2610_03327/README.md.
-/

public import Papers.arxiv_2610_03327.CircleCovering

import Mathlib.Order.CountableDenseLinearOrder

/-!
# Maximal Collapsed Intervals and Cantor–Moore Monotone Quotient

This module constructs and develops, in Lean with standard axioms, the Cantor–Moore monotone
quotient associated with a decreasing-admissible pair $(k_-, k_+)$ satisfying
$\pi_{-2}(k_-) < \pi_{-2}(k_+)$:
- the family `collapsedIntervals` of closures in $(0, 1)$ of connected preimage components of
  $J_0 = (A, B)$ under iterates $m_{-2}^n$;
- the maximal elements $\mathcal{M}$ (`maximalCollapsedIntervals`), pairwise disjointness,
  membership of $[A, B]$, existence/uniqueness of maximal hull, and density in $(0, 1)$;
- the countable dense unbounded linear order on $\mathcal{M}$ and the Cantor–Moore monotone
  quotient $Q : \mathbb{R} \to \mathbb{R}$ built via Cantor's back-and-forth isomorphism theorem;
- continuity, surjectivity onto $[0, 1]$, fiber characterization, critical fiber $[A, B]$,
  branch invariance of fibers under $x \mapsto 1 - 2x$ and $x \mapsto 2 - 2x$, and the automatic
  upward-jump inequality $Q(1 - 2A) < Q(2 - 2B)$.

## Main declarations

* `Papers.arxiv_2610_03327.collapsedIntervals`,
  `Papers.arxiv_2610_03327.maximalCollapsedIntervals`: collapsed preimage closures and maximal
  collapsed intervals $\mathcal{M}$ in $(0, 1)$.
* `Papers.arxiv_2610_03327.cantorMooreQuotient`: the Cantor–Moore monotone quotient map $Q$.
* `Papers.arxiv_2610_03327.IsDecreasingAdmissible.continuous_cantorMooreQuotient`,
  `IsDecreasingAdmissible.cantorMooreQuotient_eq_iff`,
  `IsDecreasingAdmissible.inter_preimage_cantorMooreQuotient_piNegTwo`,
  `IsDecreasingAdmissible.cantorMooreQuotient_leftBranch_eq_iff`,
  `IsDecreasingAdmissible.cantorMooreQuotient_rightBranch_eq_iff`: regularity, fibers, and
  branch invariance of $Q$.
* `Papers.arxiv_2610_03327.IsDecreasingAdmissible.cantorMooreQuotient_automatic_jump`:
  $Q(1 - 2\pi_{-2}(k_-)) < Q(2 - 2\pi_{-2}(k_+))$.

## Source correspondence

* `revised.tex` (`arXiv:2610.03327`):
  - Section 3.2: `collapsedIntervals`,
    `maximalCollapsedIntervals`, `cantorMooreQuotient`,
    `IsDecreasingAdmissible.cantorMooreQuotient_eq_iff`,
    `IsDecreasingAdmissible.cantorMooreQuotient_automatic_jump`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_03327

open Filter Function Set SymbolicDynamics.FullShift

/-- Family of closures in `(0, 1)` of connected components of preimages of
`J₀ = circleIoo (piNegTwo kNeg) (piNegTwo kPos)` under `mNegTwo^[n]` (`n ≥ 0`). -/
def collapsedIntervals (kNeg kPos : ℕ → Sym) : Set (Set ℝ) :=
  {K : Set ℝ | ∃ (n : ℕ) (x : ℝ), x ∈ Ioo (0 : ℝ) 1 ∧
    mNegTwo^[n] (x : UnitAddCircle) ∈ Dynamics.circleIoo (piNegTwo kNeg) (piNegTwo kPos) ∧
    K = closure (connectedComponentIn
      {y ∈ Ioo (0 : ℝ) 1 | mNegTwo^[n] (y : UnitAddCircle) ∈
        Dynamics.circleIoo (piNegTwo kNeg) (piNegTwo kPos)} x)}

theorem collapsedIntervals_def (kNeg kPos : ℕ → Sym) :
    collapsedIntervals kNeg kPos = {K : Set ℝ | ∃ (n : ℕ) (x : ℝ), x ∈ Ioo (0 : ℝ) 1 ∧
      mNegTwo^[n] (x : UnitAddCircle) ∈ Dynamics.circleIoo (piNegTwo kNeg) (piNegTwo kPos) ∧
      K = closure (connectedComponentIn
        {y ∈ Ioo (0 : ℝ) 1 | mNegTwo^[n] (y : UnitAddCircle) ∈
          Dynamics.circleIoo (piNegTwo kNeg) (piNegTwo kPos)} x)} := rfl

@[simp, grind =] theorem mem_collapsedIntervals_iff {kNeg kPos : ℕ → Sym} {K : Set ℝ} :
    K ∈ collapsedIntervals kNeg kPos ↔ ∃ (n : ℕ) (x : ℝ), x ∈ Ioo (0 : ℝ) 1 ∧
      mNegTwo^[n] (x : UnitAddCircle) ∈ Dynamics.circleIoo (piNegTwo kNeg) (piNegTwo kPos) ∧
      K = closure (connectedComponentIn
        {y ∈ Ioo (0 : ℝ) 1 | mNegTwo^[n] (y : UnitAddCircle) ∈
          Dynamics.circleIoo (piNegTwo kNeg) (piNegTwo kPos)} x) := Iff.rfl

/-- Family `𝓜` of maximal collapsed closed subintervals of `(0, 1)` with respect to `⊆`. -/
def maximalCollapsedIntervals (kNeg kPos : ℕ → Sym) : Set (Set ℝ) :=
  {M ∈ collapsedIntervals kNeg kPos | ∀ K ∈ collapsedIntervals kNeg kPos, M ⊆ K → M = K}

theorem maximalCollapsedIntervals_def (kNeg kPos : ℕ → Sym) :
    maximalCollapsedIntervals kNeg kPos =
      {M ∈ collapsedIntervals kNeg kPos | ∀ K ∈ collapsedIntervals kNeg kPos, M ⊆ K → M = K} := rfl

@[simp, grind =] theorem mem_maximalCollapsedIntervals_iff {kNeg kPos : ℕ → Sym} {M : Set ℝ} :
    M ∈ maximalCollapsedIntervals kNeg kPos ↔
      M ∈ collapsedIntervals kNeg kPos ∧ ∀ K ∈ collapsedIntervals kNeg kPos, M ⊆ K → M = K :=
  Iff.rfl

private theorem mem_collapsedIntervals_iff_preimage {kNeg kPos : ℕ → Sym}
    (h : IsDecreasingAdmissible kNeg kPos) (hlt : piNegTwo kNeg < piNegTwo kPos) {K : Set ℝ} :
    K ∈ collapsedIntervals kNeg kPos ↔ ∃ (n : ℕ) (m : ℤ),
      K = Icc (preimageLeft (piNegTwo kNeg) (piNegTwo kPos) n m)
        (preimageRight (piNegTwo kNeg) (piNegTwo kPos) n m) ∧ K ⊆ Ioo (0 : ℝ) 1 := by
  set A := piNegTwo kNeg; set B := piNegTwo kPos
  refine ⟨fun ⟨n, x, hx01, hxJ, hK⟩ ↦ ?_, fun ⟨n, m, hK, hsub⟩ ↦ ?_⟩
  · obtain ⟨m, _, hsub, hC⟩ := exists_preimage_interval_of_mem_Ioo
      h.piNegTwo_kNeg_pos hlt h.piNegTwo_kPos_lt_one hx01 hxJ
    rw [hC, closure_Ioo (preimageLeft_lt_preimageRight hlt n m).ne] at hK
    exact ⟨n, m, hK, hK ▸ hsub⟩
  · set u := preimageLeft A B n m; set v := preimageRight A B n m
    have huv := preimageLeft_lt_preimageRight hlt n m
    let x := (u + v) / 2
    have hx_uv : x ∈ Ioo u v := ⟨by dsimp [x]; linarith, by dsimp [x]; linarith⟩
    have hx01 : x ∈ Ioo (0 : ℝ) 1 := hsub (hK ▸ Ioo_subset_Icc_self hx_uv)
    have hxJ : mNegTwo^[n] (x : UnitAddCircle) ∈ Dynamics.circleIoo A B := by
      rw [mNegTwo_iterate_coe]; exact (Dynamics.mem_circleIoo_iff A B _).mpr
        ⟨(-2 : ℝ) ^ n * x - m, (mem_Ioo_preimage_iff A B n m x).mp hx_uv,
          UnitAddCircle.coe_sub_int _ m⟩
    obtain ⟨m', hx_uv', _, hC⟩ := exists_preimage_interval_of_mem_Ioo
      h.piNegTwo_kNeg_pos hlt h.piNegTwo_kPos_lt_one hx01 hxJ
    have hm_eq := eq_of_Icc_preimage_inter_nonempty h.piNegTwo_kNeg_pos h.piNegTwo_kPos_lt_one
      ⟨x, Ioo_subset_Icc_self hx_uv, Ioo_subset_Icc_self hx_uv'⟩
    subst hm_eq; exact ⟨n, x, hx01, hxJ, by rw [hC, closure_Ioo huv.ne, hK]⟩

private theorem collapsedIntervals_shape_exists {kNeg kPos : ℕ → Sym}
    (h : IsDecreasingAdmissible kNeg kPos) (hlt : piNegTwo kNeg < piNegTwo kPos)
    {K : Set ℝ} (hK : K ∈ collapsedIntervals kNeg kPos) :
    ∃ a b : ℝ, 0 < a ∧ a < b ∧ b < 1 ∧ K = Icc a b ∧ K ⊆ Ioo (0 : ℝ) 1 := by
  obtain ⟨n, m, rfl, hsub⟩ := (mem_collapsedIntervals_iff_preimage h hlt).mp hK
  have huv := preimageLeft_lt_preimageRight hlt n m
  exact ⟨_, _, (hsub ⟨le_rfl, huv.le⟩).1, huv, (hsub ⟨huv.le, le_rfl⟩).2, rfl, hsub⟩

private theorem collapsedIntervals_shape {kNeg kPos : ℕ → Sym}
    (h : IsDecreasingAdmissible kNeg kPos) (hlt : piNegTwo kNeg < piNegTwo kPos)
    {K : Set ℝ} (hK : K ∈ collapsedIntervals kNeg kPos) :
    0 < sInf K ∧ sInf K < sSup K ∧ sSup K < 1 ∧ K = Icc (sInf K) (sSup K) ∧ K ⊆ Ioo (0 : ℝ) 1 := by
  obtain ⟨a, b, ha, hab, hb, hKeq, hsub⟩ := collapsedIntervals_shape_exists h hlt hK
  have hinf : sInf K = a := by rw [hKeq, csInf_Icc hab.le]
  have hsup : sSup K = b := by rw [hKeq, csSup_Icc hab.le]
  rw [hinf, hsup]; exact ⟨ha, hab, hb, hKeq, hsub⟩

/-- Every maximal collapsed interval is a nontrivial closed subinterval
`[sInf M, sSup M] ⊆ (0, 1)`. -/
theorem IsDecreasingAdmissible.eq_Icc_sInf_sSup_of_mem_maximalCollapsedIntervals
    {kNeg kPos : ℕ → Sym} (h : IsDecreasingAdmissible kNeg kPos)
    (hlt : piNegTwo kNeg < piNegTwo kPos) {M : Set ℝ}
    (hM : M ∈ maximalCollapsedIntervals kNeg kPos) :
    0 < sInf M ∧ sInf M < sSup M ∧ sSup M < 1 ∧ M = Icc (sInf M) (sSup M) ∧ M ⊆ Ioo (0 : ℝ) 1 :=
  collapsedIntervals_shape h hlt hM.1

private theorem collapsedIntervals_trichotomy {kNeg kPos : ℕ → Sym}
    (h : IsDecreasingAdmissible kNeg kPos) (hlt : piNegTwo kNeg < piNegTwo kPos)
    {K₁ K₂ : Set ℝ} (hK₁ : K₁ ∈ collapsedIntervals kNeg kPos)
    (hK₂ : K₂ ∈ collapsedIntervals kNeg kPos) : K₁ ⊆ K₂ ∨ K₂ ⊆ K₁ ∨ Disjoint K₁ K₂ := by
  obtain ⟨n₁, m₁, rfl, _⟩ := (mem_collapsedIntervals_iff_preimage h hlt).mp hK₁
  obtain ⟨n₂, m₂, rfl, _⟩ := (mem_collapsedIntervals_iff_preimage h hlt).mp hK₂
  rcases nested_or_disjoint_preimage_intervals h hlt n₁ n₂ m₁ m₂ with h1 | h2 | h3
  · rw [← closure_Ioo (preimageLeft_lt_preimageRight hlt n₁ m₁).ne,
      ← closure_Ioo (preimageLeft_lt_preimageRight hlt n₂ m₂).ne]
    exact Or.inl (closure_mono h1)
  · rw [← closure_Ioo (preimageLeft_lt_preimageRight hlt n₁ m₁).ne,
      ← closure_Ioo (preimageLeft_lt_preimageRight hlt n₂ m₂).ne]
    exact Or.inr (Or.inl (closure_mono h2))
  · exact Or.inr (Or.inr h3)

/-- Distinct maximal collapsed intervals are pairwise disjoint (sharing not even an endpoint). -/
theorem IsDecreasingAdmissible.disjoint_of_mem_maximalCollapsedIntervals
    {kNeg kPos : ℕ → Sym} (h : IsDecreasingAdmissible kNeg kPos)
    (hlt : piNegTwo kNeg < piNegTwo kPos) {M₁ M₂ : Set ℝ}
    (hM₁ : M₁ ∈ maximalCollapsedIntervals kNeg kPos)
    (hM₂ : M₂ ∈ maximalCollapsedIntervals kNeg kPos) (hne : M₁ ≠ M₂) : Disjoint M₁ M₂ := by
  rcases collapsedIntervals_trichotomy h hlt hM₁.1 hM₂.1 with h1 | h2 | h3
  exacts [(hne (hM₁.2 M₂ hM₂.1 h1)).elim, (hne (hM₂.2 M₁ hM₁.1 h2).symm).elim, h3]

/-- `[piNegTwo kNeg, piNegTwo kPos]` belongs to `maximalCollapsedIntervals kNeg kPos`. -/
theorem IsDecreasingAdmissible.Icc_piNegTwo_mem_maximalCollapsedIntervals
    {kNeg kPos : ℕ → Sym} (h : IsDecreasingAdmissible kNeg kPos)
    (hlt : piNegTwo kNeg < piNegTwo kPos) :
    Icc (piNegTwo kNeg) (piNegTwo kPos) ∈ maximalCollapsedIntervals kNeg kPos := by
  set A := piNegTwo kNeg; set B := piNegTwo kPos
  have h0_eq : Icc A B = Icc (preimageLeft A B 0 0) (preimageRight A B 0 0) := by
    simp only [preimageLeft_zero_zero, preimageRight_zero_zero]
  have hmem : Icc A B ∈ collapsedIntervals kNeg kPos :=
    (mem_collapsedIntervals_iff_preimage h hlt).mpr ⟨0, 0, h0_eq, fun x hx ↦
      ⟨h.piNegTwo_kNeg_pos.trans_le hx.1, hx.2.trans_lt h.piNegTwo_kPos_lt_one⟩⟩
  refine ⟨hmem, fun K hK hsub ↦ ?_⟩
  obtain ⟨n, m, rfl, _⟩ := (mem_collapsedIntervals_iff_preimage h hlt).mp hK
  have hlen : B - A ≤ (B - A) / (2 : ℝ) ^ n := by
    rw [← preimageRight_sub_preimageLeft A B n m]
    linarith [(hsub ⟨le_rfl, hlt.le⟩).1, (hsub ⟨hlt.le, le_rfl⟩).2]
  have hn0 : n = 0 := by
    by_contra hn; have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ n := by
      have : 1 ≤ n := Nat.pos_of_ne_zero hn
      simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) this
    have : B - A < (B - A) * (2 : ℝ) ^ n := lt_mul_of_one_lt_right (sub_pos.mpr hlt) (by linarith)
    linarith [(le_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ n)).mp hlen]
  subst hn0
  have hm0 : (0 : ℤ) = m := eq_of_Icc_preimage_inter_nonempty h.piNegTwo_kNeg_pos
    h.piNegTwo_kPos_lt_one ⟨A, h0_eq ▸ ⟨le_rfl, hlt.le⟩, hsub ⟨le_rfl, hlt.le⟩⟩
  subst hm0; exact h0_eq

private theorem IsDecreasingAdmissible.Icc_sInf_sSup_mem {kNeg kPos : ℕ → Sym}
    (h : IsDecreasingAdmissible kNeg kPos) (hlt : piNegTwo kNeg < piNegTwo kPos) {M : Set ℝ}
    (hM : M ∈ maximalCollapsedIntervals kNeg kPos) :
    sInf M ∈ M ∧ sSup M ∈ M := by
  obtain ⟨a, b, _, hab, _, hMeq, _⟩ := collapsedIntervals_shape_exists h hlt hM.1
  have hinf : sInf M = a := by rw [hMeq, csInf_Icc hab.le]
  have hsup : sSup M = b := by rw [hMeq, csSup_Icc hab.le]
  rw [hinf, hsup, hMeq]; exact ⟨⟨le_rfl, hab.le⟩, ⟨hab.le, le_rfl⟩⟩

private theorem IsDecreasingAdmissible.mem_maximal_iff_le_ge {kNeg kPos : ℕ → Sym}
    (h : IsDecreasingAdmissible kNeg kPos) (hlt : piNegTwo kNeg < piNegTwo kPos) {M : Set ℝ}
    (hM : M ∈ maximalCollapsedIntervals kNeg kPos) {z : ℝ} :
    z ∈ M ↔ sInf M ≤ z ∧ z ≤ sSup M := by
  obtain ⟨a, b, _, hab, _, hMeq, _⟩ := collapsedIntervals_shape_exists h hlt hM.1
  have hinf : sInf M = a := by rw [hMeq, csInf_Icc hab.le]
  have hsup : sSup M = b := by rw [hMeq, csSup_Icc hab.le]
  rw [hinf, hsup, hMeq]; exact Iff.rfl

/-- Every collapsed interval `K` is contained in a unique `M ∈ maximalCollapsedIntervals kNeg kPos`.
-/
theorem IsDecreasingAdmissible.existsUnique_mem_maximalCollapsedIntervals
    {kNeg kPos : ℕ → Sym} (h : IsDecreasingAdmissible kNeg kPos)
    (hlt : piNegTwo kNeg < piNegTwo kPos) {K : Set ℝ} (hK : K ∈ collapsedIntervals kNeg kPos) :
    ∃! M : Set ℝ, M ∈ maximalCollapsedIntervals kNeg kPos ∧ K ⊆ M := by
  set A := piNegTwo kNeg; set B := piNegTwo kPos
  obtain ⟨a, b, _, hab, _, hK_eq, _⟩ := collapsedIntervals_shape_exists h hlt hK
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one
    (div_pos (sub_pos.mpr hab) (sub_pos.mpr hlt)) (by norm_num : (1 / 2 : ℝ) < 1)
  let Fset : Set (Set ℝ) := {L ∈ collapsedIntervals kNeg kPos | K ⊆ L}
  have hF_sub : Fset ⊆ (fun n : ℕ ↦ Icc (preimageLeft A B n ⌊(-2 : ℝ) ^ n * a⌋)
      (preimageRight A B n ⌊(-2 : ℝ) ^ n * a⌋)) '' (Finset.range N : Set ℕ) := by
    intro L ⟨hL, hKL⟩
    obtain ⟨n, m, rfl, _⟩ := (mem_collapsedIntervals_iff_preimage h hlt).mp hL
    have ha_in : a ∈ Icc (preimageLeft A B n m) (preimageRight A B n m) :=
      hKL (by rw [hK_eq]; exact ⟨le_rfl, hab.le⟩)
    have hb_in : b ∈ Icc (preimageLeft A B n m) (preimageRight A B n m) :=
      hKL (by rw [hK_eq]; exact ⟨hab.le, le_rfl⟩)
    have hn_lt : n < N := by
      by_contra! hNle
      have hlen : b - a ≤ (B - A) * (1 / 2 : ℝ) ^ n := by
        rw [one_div, inv_pow, ← div_eq_mul_inv, ← preimageRight_sub_preimageLeft A B n m]
        linarith [ha_in.1, hb_in.2]
      have hpow_le : (1 / 2 : ℝ) ^ n ≤ (1 / 2 : ℝ) ^ N :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hNle
      have hlt' : (B - A) * (1 / 2 : ℝ) ^ N < b - a := by
        have := (lt_div_iff₀ (sub_pos.mpr hlt)).mp hN; linarith
      nlinarith [sub_pos.mpr hlt]
    rcases (mem_Icc_preimage_iff A B n m a).mp ha_in with ⟨hm1, hm2⟩
    have hm_eq : m = ⌊(-2 : ℝ) ^ n * a⌋ := (Int.floor_eq_iff.mpr
      ⟨by linarith [h.piNegTwo_kNeg_pos], by linarith [h.piNegTwo_kPos_lt_one]⟩).symm
    exact ⟨n, Finset.mem_coe.mpr (Finset.mem_range.mpr hn_lt), by rw [hm_eq]⟩
  have hF_fin : Fset.Finite := ((Finset.finite_toSet _).image _).subset hF_sub
  obtain ⟨M, hM_mem, hM_max⟩ := Finset.exists_max_image hF_fin.toFinset (fun L ↦ sSup L - sInf L)
    ⟨K, hF_fin.mem_toFinset.mpr ⟨hK, Subset.rfl⟩⟩
  obtain ⟨hM_col, hKM⟩ := hF_fin.mem_toFinset.mp hM_mem
  have hM_max' : M ∈ maximalCollapsedIntervals kNeg kPos := ⟨hM_col, fun L hL hML ↦ by
    have hLF : L ∈ hF_fin.toFinset := hF_fin.mem_toFinset.mpr ⟨hL, hKM.trans hML⟩
    have hle := hM_max L hLF
    obtain ⟨am, bm, _, hMab, _, hMeq, _⟩ := collapsedIntervals_shape_exists h hlt hM_col
    obtain ⟨al, bl, _, hLab, _, hLeq, _⟩ := collapsedIntervals_shape_exists h hlt hL
    have hinf_M : am ∈ Icc al bl := by
      rw [← hLeq]; exact hML (by rw [hMeq]; exact ⟨le_rfl, hMab.le⟩)
    have hsup_M : bm ∈ Icc al bl := by
      rw [← hLeq]; exact hML (by rw [hMeq]; exact ⟨hMab.le, le_rfl⟩)
    have hinf_eq_m : sInf M = am := by rw [hMeq, csInf_Icc hMab.le]
    have hsup_eq_m : sSup M = bm := by rw [hMeq, csSup_Icc hMab.le]
    have hinf_eq_l : sInf L = al := by rw [hLeq, csInf_Icc hLab.le]
    have hsup_eq_l : sSup L = bl := by rw [hLeq, csSup_Icc hLab.le]
    rw [hinf_eq_m, hsup_eq_m, hinf_eq_l, hsup_eq_l] at hle
    have heq_a : am = al := by linarith [hinf_M.1, hsup_M.2]
    have heq_b : bm = bl := by linarith [hinf_M.1, hsup_M.2]
    rw [hMeq, hLeq, heq_a, heq_b]⟩
  refine ⟨M, ⟨hM_max', hKM⟩, fun M' ⟨hM'max, hKM'⟩ ↦ ?_⟩
  by_contra hne
  have haK : a ∈ K := by rw [hK_eq]; exact ⟨le_rfl, hab.le⟩
  exact Set.disjoint_left.mp (h.disjoint_of_mem_maximalCollapsedIntervals hlt hM'max hM_max' hne)
    (hKM' haK) (hKM haK)

/-- Every nonempty open interval `(u, v) ⊆ (0, 1)` contains a collapsed preimage closure. -/
theorem IsDecreasingAdmissible.exists_collapsedIntervals_subset_Ioo
    {kNeg kPos : ℕ → Sym} (h : IsDecreasingAdmissible kNeg kPos)
    (hlt : piNegTwo kNeg < piNegTwo kPos) {u v : ℝ} (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ 1) :
    ∃ K ∈ collapsedIntervals kNeg kPos, K ⊆ Ioo u v := by
  set A := piNegTwo kNeg; set B := piNegTwo kPos
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (half_pos (sub_pos.mpr huv))
    (by norm_num : (1 / 4 : ℝ) < 1)
  let n := 2 * k
  have hpow : (2 : ℝ) ^ n = (4 : ℝ) ^ k := by dsimp [n]; rw [pow_mul]; norm_num
  have hpos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hspan : 2 < (2 : ℝ) ^ n * (v - u) := by
    have h1 := mul_lt_mul_of_pos_left hk (by positivity : (0 : ℝ) < (4 : ℝ) ^ k)
    have h2 : (4 : ℝ) ^ k * (1 / 4 : ℝ) ^ k = 1 := by rw [← mul_pow]; norm_num
    rw [hpow]; linarith
  let m : ℤ := ⌊(2 : ℝ) ^ n * u⌋ + 1
  have hm_gt : (2 : ℝ) ^ n * u < m := by
    dsimp [m]; push_cast; exact Int.lt_floor_add_one _
  have hm_le : (m : ℝ) ≤ (2 : ℝ) ^ n * u + 1 := by
    dsimp [m]; push_cast; linarith [Int.floor_le ((2 : ℝ) ^ n * u)]
  have hL : u < preimageLeft A B n m := by
    rw [preimageLeft_def]; dsimp [n]; simp only [even_two_mul, ↓reduceIte]
    exact (lt_div_iff₀ hpos).mpr (by linarith [h.piNegTwo_kNeg_pos])
  have hR : preimageRight A B n m < v := by
    rw [preimageRight_def]; dsimp [n]; simp only [even_two_mul, ↓reduceIte]
    exact (div_lt_iff₀ hpos).mpr (by linarith [h.piNegTwo_kPos_lt_one])
  have hsub_uv : Icc (preimageLeft A B n m) (preimageRight A B n m) ⊆ Ioo u v :=
    fun x hx ↦ ⟨hL.trans_le hx.1, hx.2.trans_lt hR⟩
  exact ⟨_, (mem_collapsedIntervals_iff_preimage h hlt).mpr
    ⟨n, m, rfl, fun x hx ↦ ⟨hu.trans_lt (hsub_uv hx).1, (hsub_uv hx).2.trans_le hv⟩⟩, hsub_uv⟩

/-- Two points `x < y` in `[0, 1]` do not lie in a common maximal collapsed interval iff `(x, y)`
contains a maximal collapsed interval. -/
theorem IsDecreasingAdmissible.exists_maximalCollapsedIntervals_subset_Ioo_iff
    {kNeg kPos : ℕ → Sym} (h : IsDecreasingAdmissible kNeg kPos)
    (hlt : piNegTwo kNeg < piNegTwo kPos) {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (hy : y ∈ Icc (0 : ℝ) 1) (hxy : x < y) :
    (¬ ∃ M ∈ maximalCollapsedIntervals kNeg kPos, x ∈ M ∧ y ∈ M) ↔
      ∃ M ∈ maximalCollapsedIntervals kNeg kPos, M ⊆ Ioo x y := by
  refine ⟨fun hnot ↦ ?_, fun ⟨M, hM, hsub⟩ ⟨M', hM', hxM', hyM'⟩ ↦ ?_⟩
  · classical
    let u' : ℝ := if h₁ : ∃ M₁ ∈ maximalCollapsedIntervals kNeg kPos, x ∈ M₁
      then sSup (Classical.choose h₁) else x
    let v' : ℝ := if h₂ : ∃ M₂ ∈ maximalCollapsedIntervals kNeg kPos, y ∈ M₂
      then sInf (Classical.choose h₂) else y
    have hu'_ge : x ≤ u' := by
      dsimp [u']; split_ifs with h₁
      · obtain ⟨hM₁, hxM₁⟩ := Classical.choose_spec h₁
        exact ((h.mem_maximal_iff_le_ge hlt hM₁).mp hxM₁).2
      · exact le_rfl
    have hv'_le : v' ≤ y := by
      dsimp [v']; split_ifs with h₂
      · obtain ⟨hM₂, hyM₂⟩ := Classical.choose_spec h₂
        exact ((h.mem_maximal_iff_le_ge hlt hM₂).mp hyM₂).1
      · exact le_rfl
    have huv' : u' < v' := by
      dsimp [u', v']; by_cases h₁ : ∃ M₁ ∈ maximalCollapsedIntervals kNeg kPos, x ∈ M₁
      · rw [dite_eq_left_of_eq_true (eq_true h₁)]
        by_cases h₂ : ∃ M₂ ∈ maximalCollapsedIntervals kNeg kPos, y ∈ M₂
        · rw [dite_eq_left_of_eq_true (eq_true h₂)]
          obtain ⟨hM₁, hxM₁⟩ := Classical.choose_spec h₁
          obtain ⟨hM₂, hyM₂⟩ := Classical.choose_spec h₂
          have hne : Classical.choose h₁ ≠ Classical.choose h₂ := fun heq ↦
            hnot ⟨_, hM₁, hxM₁, heq ▸ hyM₂⟩
          have hdisj := h.disjoint_of_mem_maximalCollapsedIntervals hlt hM₁ hM₂ hne
          have hx1 := (h.mem_maximal_iff_le_ge hlt hM₁).mp hxM₁
          have hy2 := (h.mem_maximal_iff_le_ge hlt hM₂).mp hyM₂
          by_contra! hle
          rcases le_total (sSup (Classical.choose h₁)) (sSup (Classical.choose h₂)) with hss | hss
          · exact Set.disjoint_left.mp hdisj
              (h.Icc_sInf_sSup_mem hlt hM₁).2
              ((h.mem_maximal_iff_le_ge hlt hM₂).mpr ⟨hle, hss⟩)
          · exact Set.disjoint_left.mp hdisj
              ((h.mem_maximal_iff_le_ge hlt hM₁).mpr ⟨by linarith [hxy, hx1.1, hy2.1], hss⟩)
              (h.Icc_sInf_sSup_mem hlt hM₂).2
        · rw [dite_eq_right_of_eq_false (eq_false h₂)]
          obtain ⟨hM₁, hxM₁⟩ := Classical.choose_spec h₁
          have hx1 := (h.mem_maximal_iff_le_ge hlt hM₁).mp hxM₁
          refine lt_of_not_ge fun hge ↦ hnot ⟨_, hM₁, hxM₁, ?_⟩
          exact (h.mem_maximal_iff_le_ge hlt hM₁).mpr ⟨hx1.1.trans hxy.le, hge⟩
      · rw [dite_eq_right_of_eq_false (eq_false h₁)]
        by_cases h₂ : ∃ M₂ ∈ maximalCollapsedIntervals kNeg kPos, y ∈ M₂
        · rw [dite_eq_left_of_eq_true (eq_true h₂)]
          obtain ⟨hM₂, hyM₂⟩ := Classical.choose_spec h₂
          have hy2 := (h.mem_maximal_iff_le_ge hlt hM₂).mp hyM₂
          refine lt_of_not_ge fun hge ↦ hnot ⟨_, hM₂, ?_, hyM₂⟩
          exact (h.mem_maximal_iff_le_ge hlt hM₂).mpr ⟨hge, hxy.le.trans hy2.2⟩
        · rw [dite_eq_right_of_eq_false (eq_false h₂)]; exact hxy
    obtain ⟨K, hK, hK_sub⟩ := h.exists_collapsedIntervals_subset_Ioo hlt
      (hx.1.trans hu'_ge) huv' (hv'_le.trans hy.2)
    obtain ⟨M, ⟨hM, hKM⟩, _⟩ := h.existsUnique_mem_maximalCollapsedIntervals hlt hK
    obtain ⟨ak, bk, _, hKab, _, hKeq, _⟩ := collapsedIntervals_shape_exists h hlt hK
    have hk₀ : ak ∈ K := by rw [hKeq]; exact ⟨le_rfl, hKab.le⟩
    have hu'_not : u' ∉ M := by
      dsimp [u']; split_ifs with h₁
      · obtain ⟨hM₁, _⟩ := Classical.choose_spec h₁; intro huM
        have heq : M = Classical.choose h₁ := by
          by_contra hne
          exact Set.disjoint_left.mp
            (h.disjoint_of_mem_maximalCollapsedIntervals hlt hM hM₁ hne) huM
            (h.Icc_sInf_sSup_mem hlt hM₁).2
        have hmem1 := (h.mem_maximal_iff_le_ge hlt hM₁).mp (heq ▸ hKM hk₀)
        have hlt_ak : u' < ak := (hK_sub hk₀).1
        have hu'_eq : u' = sSup (Classical.choose h₁) := by
          dsimp [u']; rw [dite_eq_left_of_eq_true (eq_true h₁)]
        linarith [hmem1.2]
      · exact fun huM ↦ h₁ ⟨M, hM, huM⟩
    have hv'_not : v' ∉ M := by
      dsimp [v']; split_ifs with h₂
      · obtain ⟨hM₂, _⟩ := Classical.choose_spec h₂; intro hvM
        have heq : M = Classical.choose h₂ := by
          by_contra hne
          exact Set.disjoint_left.mp
            (h.disjoint_of_mem_maximalCollapsedIntervals hlt hM hM₂ hne) hvM
            (h.Icc_sInf_sSup_mem hlt hM₂).1
        have hmem2 := (h.mem_maximal_iff_le_ge hlt hM₂).mp (heq ▸ hKM hk₀)
        have hlt_ak : ak < v' := (hK_sub hk₀).2
        have hv'_eq : v' = sInf (Classical.choose h₂) := by
          dsimp [v']; rw [dite_eq_left_of_eq_true (eq_true h₂)]
        linarith [hmem2.1]
      · exact fun hvM ↦ h₂ ⟨M, hM, hvM⟩
    have hK_M := (h.mem_maximal_iff_le_ge hlt hM).mp (hKM hk₀)
    have hu'_lt_inf : u' < sInf M := by
      by_contra! hle
      exact hu'_not ((h.mem_maximal_iff_le_ge hlt hM).mpr ⟨hle, (hK_sub hk₀).1.le.trans hK_M.2⟩)
    have hsup_lt_v' : sSup M < v' := by
      by_contra! hge
      exact hv'_not ((h.mem_maximal_iff_le_ge hlt hM).mpr ⟨hK_M.1.trans (hK_sub hk₀).2.le, hge⟩)
    exact ⟨M, hM, fun z hz ↦ by
      have hz' := (h.mem_maximal_iff_le_ge hlt hM).mp hz
      exact ⟨hu'_ge.trans_lt (hu'_lt_inf.trans_le hz'.1),
        hz'.2.trans_lt (hsup_lt_v'.trans_le hv'_le)⟩⟩
  · have hx' := (h.mem_maximal_iff_le_ge hlt hM').mp hxM'
    have hy' := (h.mem_maximal_iff_le_ge hlt hM').mp hyM'
    have hsubM' : M ⊆ M' := fun z hz ↦ (h.mem_maximal_iff_le_ge hlt hM').mpr
      ⟨hx'.1.trans (hsub hz).1.le, (hsub hz).2.le.trans hy'.2⟩
    have heq : M = M' := hM.2 M' hM'.1 hsubM'
    exact (hsub (heq ▸ hxM')).1.ne rfl

private abbrev RatIoo01 := {q : ℚ // (0 : ℚ) < q ∧ q < 1}

private instance : Nonempty RatIoo01 := ⟨⟨1 / 2, by norm_num, by norm_num⟩⟩
private instance : DenselyOrdered RatIoo01 := ⟨fun a b hab ↦
  ⟨⟨(a.1 + b.1) / 2, by linarith [a.2.1, b.2.1], by linarith [a.2.2, b.2.2]⟩,
    Subtype.mk_lt_mk.mpr (by linarith [Subtype.mk_lt_mk.mp hab]),
    Subtype.mk_lt_mk.mpr (by linarith [Subtype.mk_lt_mk.mp hab])⟩⟩
private instance : NoMinOrder RatIoo01 := ⟨fun a ↦
  ⟨⟨a.1 / 2, by linarith [a.2.1], by linarith [a.2.1, a.2.2]⟩,
    Subtype.mk_lt_mk.mpr (by linarith [a.2.1])⟩⟩
private instance : NoMaxOrder RatIoo01 := ⟨fun a ↦
  ⟨⟨(a.1 + 1) / 2, by linarith [a.2.1], by linarith [a.2.2]⟩,
    Subtype.mk_lt_mk.mpr (by linarith [a.2.2])⟩⟩

private theorem exists_cantorMooreVal {kNeg kPos : ℕ → Sym}
    (h : IsDecreasingAdmissible kNeg kPos) (hlt : piNegTwo kNeg < piNegTwo kPos) :
    ∃ val : Set ℝ → ℝ,
      (∀ M ∈ maximalCollapsedIntervals kNeg kPos, val M ∈ Ioo (0 : ℝ) 1) ∧
      (∀ M₁ ∈ maximalCollapsedIntervals kNeg kPos,
        ∀ M₂ ∈ maximalCollapsedIntervals kNeg kPos, sInf M₁ < sInf M₂ → val M₁ < val M₂) ∧
      (∀ q : ℚ, (0 : ℝ) < q → (q : ℝ) < 1 →
        ∃ M ∈ maximalCollapsedIntervals kNeg kPos, val M = q) := by
  let Sinf : Set ℝ := sInf '' maximalCollapsedIntervals kNeg kPos
  have hS_ne : Nonempty Sinf :=
    ⟨⟨_, _, h.Icc_piNegTwo_mem_maximalCollapsedIntervals hlt, rfl⟩⟩
  have hS_cnt : Countable Sinf := by
    have hrat : ∀ x : Sinf, ∃ q : ℚ,
        (q : ℝ) ∈ Classical.choose x.2 := fun x ↦ by
      obtain ⟨hM, _⟩ := Classical.choose_spec x.2
      obtain ⟨_, hs, _, heq, _⟩ := h.eq_Icc_sInf_sSup_of_mem_maximalCollapsedIntervals hlt hM
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hs
      exact ⟨q, by rw [heq]; exact ⟨hq1.le, hq2.le⟩⟩
    choose rq hrq using hrat
    refine Function.Injective.countable (f := rq) fun x y hxy ↦ Subtype.ext ?_
    obtain ⟨hMx, hinfx⟩ := Classical.choose_spec x.2
    obtain ⟨hMy, hinfy⟩ := Classical.choose_spec y.2
    have hMeq : Classical.choose x.2 = Classical.choose y.2 := by
      by_contra hne
      exact Set.disjoint_left.mp (h.disjoint_of_mem_maximalCollapsedIntervals hlt hMx hMy hne)
        (hrq x) (hxy ▸ hrq y)
    rw [← hinfx, ← hinfy, hMeq]
  have hS_dense : DenselyOrdered Sinf := ⟨fun a b hab ↦ by
    obtain ⟨M₁, hM₁, ha⟩ := a.2; obtain ⟨M₂, hM₂, hb⟩ := b.2
    have hlt_inf : sInf M₁ < sInf M₂ := by rw [ha, hb]; exact Subtype.mk_lt_mk.mp hab
    have hne : M₁ ≠ M₂ := fun heq ↦ hlt_inf.ne (heq ▸ rfl)
    obtain ⟨hp₁, hs₁, h1₁, _, _⟩ := h.eq_Icc_sInf_sSup_of_mem_maximalCollapsedIntervals hlt hM₁
    obtain ⟨hp₂, hs₂, h1₂, _, _⟩ := h.eq_Icc_sInf_sSup_of_mem_maximalCollapsedIntervals hlt hM₂
    have hsup_lt : sSup M₁ < sInf M₂ := by
      by_contra! hle
      exact Set.disjoint_left.mp (h.disjoint_of_mem_maximalCollapsedIntervals hlt hM₁ hM₂ hne)
        ((h.mem_maximal_iff_le_ge hlt hM₁).mpr ⟨hlt_inf.le, hle⟩)
        (h.Icc_sInf_sSup_mem hlt hM₂).1
    have hnot_com : ¬ ∃ M ∈ maximalCollapsedIntervals kNeg kPos, sSup M₁ ∈ M ∧ sInf M₂ ∈ M := by
      rintro ⟨M, hM, h1, h2⟩
      have he1 : M = M₁ := by
        by_contra hne1
        exact Set.disjoint_left.mp (h.disjoint_of_mem_maximalCollapsedIntervals hlt hM hM₁ hne1)
          h1 (h.Icc_sInf_sSup_mem hlt hM₁).2
      have he2 : M = M₂ := by
        by_contra hne2
        exact Set.disjoint_left.mp (h.disjoint_of_mem_maximalCollapsedIntervals hlt hM hM₂ hne2)
          h2 (h.Icc_sInf_sSup_mem hlt hM₂).1
      exact hne (he1.symm.trans he2)
    obtain ⟨M₃, hM₃, hsub₃⟩ := (h.exists_maximalCollapsedIntervals_subset_Ioo_iff hlt
      ⟨(hp₁.trans hs₁).le, h1₁.le⟩ ⟨hp₂.le, (hs₂.trans h1₂).le⟩ hsup_lt).mp hnot_com
    have h3_in := hsub₃ (h.Icc_sInf_sSup_mem hlt hM₃).1
    exact ⟨⟨sInf M₃, M₃, hM₃, rfl⟩, Subtype.mk_lt_mk.mpr (ha ▸ hs₁.trans h3_in.1),
      Subtype.mk_lt_mk.mpr (hb ▸ h3_in.2)⟩⟩
  have hS_nomin : NoMinOrder Sinf := ⟨fun a ↦ by
    obtain ⟨M₁, hM₁, ha⟩ := a.2
    obtain ⟨hp₁, hs₁, h1₁, _, _⟩ := h.eq_Icc_sInf_sSup_of_mem_maximalCollapsedIntervals hlt hM₁
    have hp_le1 : sInf M₁ ≤ 1 := (hs₁.trans h1₁).le
    obtain ⟨K, hK, hKsub⟩ := h.exists_collapsedIntervals_subset_Ioo hlt le_rfl hp₁ hp_le1
    obtain ⟨M₀, ⟨hM₀, hKM₀⟩, _⟩ := h.existsUnique_mem_maximalCollapsedIntervals hlt hK
    obtain ⟨ak, bk, _, hKab, _, hKeq, _⟩ := collapsedIntervals_shape_exists h hlt hK
    have hk_in : ak ∈ K := by rw [hKeq]; exact ⟨le_rfl, hKab.le⟩
    have hmem₀ := (h.mem_maximal_iff_le_ge hlt hM₀).mp (hKM₀ hk_in)
    have hlt₀ : sInf M₀ < sInf M₁ := hmem₀.1.trans_lt (hKsub hk_in).2
    exact ⟨⟨sInf M₀, M₀, hM₀, rfl⟩, Subtype.mk_lt_mk.mpr (ha ▸ hlt₀)⟩⟩
  have hS_nomax : NoMaxOrder Sinf := ⟨fun a ↦ by
    obtain ⟨M₁, hM₁, ha⟩ := a.2
    obtain ⟨hp₁, hs₁, h1₁, _, _⟩ := h.eq_Icc_sInf_sSup_of_mem_maximalCollapsedIntervals hlt hM₁
    obtain ⟨K, hK, hKsub⟩ := h.exists_collapsedIntervals_subset_Ioo hlt
      (hp₁.trans hs₁).le h1₁ le_rfl
    obtain ⟨M₂, ⟨hM₂, hKM₂⟩, _⟩ := h.existsUnique_mem_maximalCollapsedIntervals hlt hK
    obtain ⟨ak, bk, _, hKab, _, hKeq, _⟩ := collapsedIntervals_shape_exists h hlt hK
    have hk_in : ak ∈ K := by rw [hKeq]; exact ⟨le_rfl, hKab.le⟩
    have hne : M₁ ≠ M₂ := fun heq ↦ by
      have hmem₁ := (h.mem_maximal_iff_le_ge hlt hM₁).mp (heq ▸ hKM₂ hk_in)
      exact ((hKsub hk_in).1).not_ge hmem₁.2
    have hmem₂ := (h.mem_maximal_iff_le_ge hlt hM₂).mp (hKM₂ hk_in)
    have hlt₂ : sInf M₁ < sInf M₂ := by
      by_contra! hle
      have hdisj := h.disjoint_of_mem_maximalCollapsedIntervals hlt hM₁ hM₂ hne
      exact Set.disjoint_left.mp hdisj (h.Icc_sInf_sSup_mem hlt hM₁).1
        ((h.mem_maximal_iff_le_ge hlt hM₂).mpr ⟨hle, (hs₁.trans (hKsub hk_in).1).le.trans hmem₂.2⟩)
    exact ⟨⟨sInf M₂, M₂, hM₂, rfl⟩, Subtype.mk_lt_mk.mpr (ha ▸ hlt₂)⟩⟩
  obtain ⟨iso⟩ := @Order.iso_of_countable_dense Sinf RatIoo01 _ _
    hS_cnt hS_dense hS_nomin hS_nomax hS_ne _ _ _ _ _
  classical
  let valFun : Set ℝ → ℝ := fun M ↦ if hM : M ∈ maximalCollapsedIntervals kNeg kPos
    then ((iso ⟨sInf M, M, hM, rfl⟩).1 : ℝ) else 0
  have hvalFun : ∀ {M} (hM : M ∈ maximalCollapsedIntervals kNeg kPos),
      valFun M = ((iso ⟨sInf M, M, hM, rfl⟩).1 : ℝ) := fun {M} hM ↦
    dite_eq_left_of_eq_true (eq_true hM)
  refine ⟨valFun, ?_, ?_, ?_⟩
  · intro M hM; rw [hvalFun hM]
    exact ⟨by exact_mod_cast (iso ⟨sInf M, M, hM, rfl⟩).2.1,
      by exact_mod_cast (iso ⟨sInf M, M, hM, rfl⟩).2.2⟩
  · intro M₁ hM₁ M₂ hM₂ hlt₁₂; rw [hvalFun hM₁, hvalFun hM₂]
    exact_mod_cast Subtype.mk_lt_mk.mp (iso.strictMono (Subtype.mk_lt_mk.mpr hlt₁₂))
  · intro q hq0 hq1
    let qr : RatIoo01 := ⟨q, by exact_mod_cast hq0, by exact_mod_cast hq1⟩
    obtain ⟨M, hM, hinf⟩ := (iso.symm qr).2
    refine ⟨M, hM, ?_⟩
    rw [hvalFun hM]
    have hsub : (⟨sInf M, M, hM, rfl⟩ : Sinf) = iso.symm qr := Subtype.ext hinf
    rw [hsub, iso.apply_symm_apply]

/-- The Cantor–Moore monotone quotient map `Q : ℝ → ℝ` collapsing every maximal collapsed interval
`M ∈ maximalCollapsedIntervals kNeg kPos` to a single point while preserving order on `[0, 1]`. -/
noncomputable def cantorMooreQuotient (kNeg kPos : ℕ → Sym) (x : ℝ) : ℝ :=
  @dite _
    (∃ val : Set ℝ → ℝ,
      (∀ M ∈ maximalCollapsedIntervals kNeg kPos, val M ∈ Ioo (0 : ℝ) 1) ∧
      (∀ M₁ ∈ maximalCollapsedIntervals kNeg kPos,
        ∀ M₂ ∈ maximalCollapsedIntervals kNeg kPos, sInf M₁ < sInf M₂ → val M₁ < val M₂) ∧
      (∀ q : ℚ, (0 : ℝ) < q → (q : ℝ) < 1 →
        ∃ M ∈ maximalCollapsedIntervals kNeg kPos, val M = q))
    (Classical.propDecidable _)
    (fun hex ↦ sSup ({(0 : ℝ)} ∪
      (Classical.choose hex '' {M ∈ maximalCollapsedIntervals kNeg kPos | sInf M ≤ x})))
    (fun _ ↦ max 0 (min 1 x))

theorem cantorMooreQuotient_def (kNeg kPos : ℕ → Sym) (x : ℝ) :
    cantorMooreQuotient kNeg kPos x = @dite _
      (∃ val : Set ℝ → ℝ,
        (∀ M ∈ maximalCollapsedIntervals kNeg kPos, val M ∈ Ioo (0 : ℝ) 1) ∧
        (∀ M₁ ∈ maximalCollapsedIntervals kNeg kPos,
          ∀ M₂ ∈ maximalCollapsedIntervals kNeg kPos, sInf M₁ < sInf M₂ → val M₁ < val M₂) ∧
        (∀ q : ℚ, (0 : ℝ) < q → (q : ℝ) < 1 →
          ∃ M ∈ maximalCollapsedIntervals kNeg kPos, val M = q))
      (Classical.propDecidable _)
      (fun hex ↦ sSup ({(0 : ℝ)} ∪
        (Classical.choose hex '' {M ∈ maximalCollapsedIntervals kNeg kPos | sInf M ≤ x})))
      (fun _ ↦ max 0 (min 1 x)) := rfl

private theorem cantorMooreSet_bddAbove {kNeg kPos : ℕ → Sym} {val : Set ℝ → ℝ}
    (hval : ∀ M ∈ maximalCollapsedIntervals kNeg kPos, val M ∈ Ioo (0 : ℝ) 1) (x : ℝ) :
    BddAbove ({(0 : ℝ)} ∪ (val '' {M ∈ maximalCollapsedIntervals kNeg kPos | sInf M ≤ x})) := by
  refine ⟨1, ?_⟩; rintro r (rfl | ⟨M, ⟨hM, _⟩, rfl⟩)
  exacts [zero_le_one, (hval M hM).2.le]

/-- `cantorMooreQuotient kNeg kPos` takes values in `[0, 1]` for all `x : ℝ`. -/
theorem cantorMooreQuotient_mem_Icc (kNeg kPos : ℕ → Sym) (x : ℝ) :
    cantorMooreQuotient kNeg kPos x ∈ Icc (0 : ℝ) 1 := by
  classical rw [cantorMooreQuotient_def]; split_ifs with hex
  · obtain ⟨hmem, _, _⟩ := Classical.choose_spec hex
    refine ⟨le_csSup (cantorMooreSet_bddAbove hmem x) (Or.inl rfl), csSup_le ⟨0, Or.inl rfl⟩ ?_⟩
    rintro r (rfl | ⟨M, ⟨hM, _⟩, rfl⟩)
    exacts [zero_le_one, (hmem M hM).2.le]
  · exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

/-- `cantorMooreQuotient kNeg kPos` maps `[0, 1]` into `[0, 1]`. -/
theorem mapsTo_cantorMooreQuotient_Icc (kNeg kPos : ℕ → Sym) :
    MapsTo (cantorMooreQuotient kNeg kPos) (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1) :=
  fun x _ ↦ cantorMooreQuotient_mem_Icc kNeg kPos x

/-- `cantorMooreQuotient kNeg kPos` is monotone on `ℝ`. -/
theorem monotone_cantorMooreQuotient (kNeg kPos : ℕ → Sym) :
    Monotone (cantorMooreQuotient kNeg kPos) := fun x y hxy ↦ by
  classical rw [cantorMooreQuotient_def, cantorMooreQuotient_def]; split_ifs with hex
  · obtain ⟨hmem, _, _⟩ := Classical.choose_spec hex
    refine csSup_le_csSup (cantorMooreSet_bddAbove hmem y) ⟨0, Or.inl rfl⟩ ?_
    rintro r (rfl | ⟨M, ⟨hM, hMx⟩, rfl⟩)
    exacts [Or.inl rfl, Or.inr ⟨M, ⟨hM, hMx.trans hxy⟩, rfl⟩]
  · exact max_le_max_left 0 (min_le_min_left 1 hxy)

/-- For decreasing-admissible `(kNeg, kPos)` with `piNegTwo kNeg < piNegTwo kPos`, `Q 0 = 0`. -/
@[simp] theorem IsDecreasingAdmissible.cantorMooreQuotient_zero {kNeg kPos : ℕ → Sym}
    (h : IsDecreasingAdmissible kNeg kPos) (hlt : piNegTwo kNeg < piNegTwo kPos) :
    cantorMooreQuotient kNeg kPos 0 = 0 := by
  classical rw [cantorMooreQuotient_def,
    dite_eq_left_of_eq_true (eq_true (exists_cantorMooreVal h hlt))]
  refine le_antisymm (csSup_le ⟨0, Or.inl rfl⟩ ?_)
    (le_csSup (cantorMooreSet_bddAbove (Classical.choose_spec (exists_cantorMooreVal h hlt)).1 0)
      (Or.inl rfl))
  rintro r (rfl | ⟨M, ⟨hM, hM0⟩, rfl⟩)
  · exact le_rfl
  · linarith [(h.eq_Icc_sInf_sSup_of_mem_maximalCollapsedIntervals hlt hM).1]

/-- For decreasing-admissible `(kNeg, kPos)` with `piNegTwo kNeg < piNegTwo kPos`, `Q 1 = 1`. -/
@[simp] theorem IsDecreasingAdmissible.cantorMooreQuotient_one {kNeg kPos : ℕ → Sym}
    (h : IsDecreasingAdmissible kNeg kPos) (hlt : piNegTwo kNeg < piNegTwo kPos) :
    cantorMooreQuotient kNeg kPos 1 = 1 := by
  refine le_antisymm (cantorMooreQuotient_mem_Icc kNeg kPos 1).2 ?_
  by_contra! hlt1
  obtain ⟨q, hq_gt, hq_lt⟩ := exists_rat_btwn
    (max_lt (by norm_num : (0 : ℝ) < 1) hlt1)
  have hq0 : (0 : ℝ) < q := (le_max_left 0 _).trans_lt hq_gt
  classical
  have hex := exists_cantorMooreVal h hlt
  obtain ⟨hmem, _, hrat⟩ := Classical.choose_spec hex
  obtain ⟨M, hM, hvM⟩ := hrat q hq0 hq_lt
  obtain ⟨_, hsM, hsup1, _, _⟩ := h.eq_Icc_sInf_sSup_of_mem_maximalCollapsedIntervals hlt hM
  have hle : (q : ℝ) ≤ cantorMooreQuotient kNeg kPos 1 := by
    rw [cantorMooreQuotient_def, dite_eq_left_of_eq_true (eq_true hex), ← hvM]
    exact le_csSup (cantorMooreSet_bddAbove hmem 1) (Or.inr ⟨M, ⟨hM, (hsM.trans hsup1).le⟩, rfl⟩)
  linarith [le_max_right 0 (cantorMooreQuotient kNeg kPos 1)]

private theorem IsDecreasingAdmissible.cantorMooreQuotient_eq_val_of_mem
    {kNeg kPos : ℕ → Sym} (h : IsDecreasingAdmissible kNeg kPos)
    (hlt : piNegTwo kNeg < piNegTwo kPos) {M : Set ℝ}
    (hM : M ∈ maximalCollapsedIntervals kNeg kPos) {x : ℝ} (hx : x ∈ M) :
    cantorMooreQuotient kNeg kPos x = Classical.choose (exists_cantorMooreVal h hlt) M := by
  classical
  have hex := exists_cantorMooreVal h hlt
  obtain ⟨hmem, hmono, _⟩ := Classical.choose_spec hex
  obtain ⟨_, hsM, _, heqM, _⟩ := h.eq_Icc_sInf_sSup_of_mem_maximalCollapsedIntervals hlt hM
  have hx' : x ∈ Icc (sInf M) (sSup M) := by rwa [← heqM]
  rw [cantorMooreQuotient_def, dite_eq_left_of_eq_true (eq_true hex)]
  refine le_antisymm (csSup_le ⟨0, Or.inl rfl⟩ ?_)
    (le_csSup (cantorMooreSet_bddAbove hmem x) (Or.inr ⟨M, ⟨hM, hx'.1⟩, rfl⟩))
  rintro r (rfl | ⟨M', ⟨hM', hM'x⟩, rfl⟩)
  · exact (hmem M hM).1.le
  · by_cases heq : M' = M
    · rw [heq]
    · refine (hmono M' hM' M hM ?_).le
      by_contra! hle
      obtain ⟨_, hsM', _, heqM', _⟩ := h.eq_Icc_sInf_sSup_of_mem_maximalCollapsedIntervals hlt hM'
      exact Set.disjoint_left.mp (h.disjoint_of_mem_maximalCollapsedIntervals hlt hM' hM heq)
        (by rw [heqM']; exact ⟨le_rfl, hsM'.le⟩) (by rw [heqM]; exact ⟨hle, hM'x.trans hx'.2⟩)

/-- `cantorMooreQuotient kNeg kPos` is continuous on `ℝ`. -/
theorem IsDecreasingAdmissible.continuous_cantorMooreQuotient {kNeg kPos : ℕ → Sym}
    (h : IsDecreasingAdmissible kNeg kPos) (hlt : piNegTwo kNeg < piNegTwo kPos) :
    Continuous (cantorMooreQuotient kNeg kPos) := by
  set Q := cantorMooreQuotient kNeg kPos
  have hmono := monotone_cantorMooreQuotient kNeg kPos
  have hrat_hit : ∀ q : ℚ, (0 : ℝ) < q → (q : ℝ) < 1 → ∃ t : ℝ, Q t = q := fun q hq0 hq1 ↦ by
    obtain ⟨M, hM, hvM⟩ := (Classical.choose_spec (exists_cantorMooreVal h hlt)).2.2 q hq0 hq1
    exact ⟨sInf M, (h.cantorMooreQuotient_eq_val_of_mem hlt hM
      (h.Icc_sInf_sSup_mem hlt hM).1).trans hvM⟩
  rw [continuous_iff_continuousAt]; intro x₀
  rw [Metric.continuousAt_iff']; intro ε hε
  have hlow : ∀ᶠ y in nhds x₀, Q x₀ - ε < Q y := by
    by_cases h0 : Q x₀ ≤ 0
    · exact Eventually.of_forall fun y ↦ by linarith [(cantorMooreQuotient_mem_Icc kNeg kPos y).1]
    · push Not at h0
      obtain ⟨q₁, hq₁a, hq₁b⟩ := exists_rat_btwn (max_lt h0 (sub_lt_self (Q x₀) (half_pos hε)))
      obtain ⟨x₁, hx₁⟩ := hrat_hit q₁ ((le_max_left _ _).trans_lt hq₁a)
        (hq₁b.trans_le (cantorMooreQuotient_mem_Icc kNeg kPos x₀).2)
      have hx₁_lt : x₁ < x₀ := lt_of_not_ge fun hge ↦ (hx₁ ▸ hq₁b).not_ge (hmono hge)
      filter_upwards [isOpen_Ioi.mem_nhds hx₁_lt] with y hy
      have := hmono (le_of_lt hy)
      linarith [le_max_right 0 (Q x₀ - ε / 2)]
  have hhigh : ∀ᶠ y in nhds x₀, Q y < Q x₀ + ε := by
    by_cases h1 : 1 ≤ Q x₀
    · exact Eventually.of_forall fun y ↦ by linarith [(cantorMooreQuotient_mem_Icc kNeg kPos y).2]
    · push Not at h1
      obtain ⟨q₂, hq₂a, hq₂b⟩ := exists_rat_btwn
        (lt_min h1 (lt_add_of_pos_right (Q x₀) (half_pos hε)))
      obtain ⟨x₂, hx₂⟩ := hrat_hit q₂
        ((cantorMooreQuotient_mem_Icc kNeg kPos x₀).1.trans_lt hq₂a)
        (hq₂b.trans_le (min_le_left _ _))
      have hx₂_gt : x₀ < x₂ := lt_of_not_ge fun hle ↦ (hx₂ ▸ hq₂a).not_ge (hmono hle)
      filter_upwards [isOpen_Iio.mem_nhds hx₂_gt] with y hy
      have := hmono (le_of_lt hy)
      linarith [min_le_right 1 (Q x₀ + ε / 2)]
  filter_upwards [hlow, hhigh] with y hy1 hy2
  rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩

/-- `cantorMooreQuotient kNeg kPos` maps `[0, 1]` surjectively onto `[0, 1]`. -/
theorem IsDecreasingAdmissible.image_cantorMooreQuotient_Icc {kNeg kPos : ℕ → Sym}
    (h : IsDecreasingAdmissible kNeg kPos) (hlt : piNegTwo kNeg < piNegTwo kPos) :
    cantorMooreQuotient kNeg kPos '' Icc (0 : ℝ) 1 = Icc (0 : ℝ) 1 := by
  refine Subset.antisymm (mapsTo_cantorMooreQuotient_Icc kNeg kPos).image_subset fun y hy ↦ ?_
  rw [← h.cantorMooreQuotient_zero hlt, ← h.cantorMooreQuotient_one hlt] at hy
  exact intermediate_value_Icc zero_le_one (h.continuous_cantorMooreQuotient hlt).continuousOn hy

/-- **Fiber characterization of `cantorMooreQuotient` on `[0, 1]`**: two points `x, y ∈ [0, 1]`
have equal image under `Q` iff `x = y` or both belong to a common maximal collapsed interval. -/
theorem IsDecreasingAdmissible.cantorMooreQuotient_eq_iff {kNeg kPos : ℕ → Sym}
    (h : IsDecreasingAdmissible kNeg kPos) (hlt : piNegTwo kNeg < piNegTwo kPos)
    {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    cantorMooreQuotient kNeg kPos x = cantorMooreQuotient kNeg kPos y ↔
      x = y ∨ ∃ M ∈ maximalCollapsedIntervals kNeg kPos, x ∈ M ∧ y ∈ M := by
  refine ⟨fun heq ↦ ?_, ?_⟩
  · by_cases hxy : x = y
    · exact Or.inl hxy
    · refine Or.inr ?_; by_contra hnot
      wlog hlt_xy : x < y generalizing x y
      · exact this hy hx heq.symm (Ne.symm hxy)
          (fun ⟨M, hM, hyM, hxM⟩ ↦ hnot ⟨M, hM, hxM, hyM⟩)
          (lt_of_le_of_ne (not_lt.mp hlt_xy) (Ne.symm hxy))
      obtain ⟨M₁, hM₁, hsub₁⟩ :=
        (h.exists_maximalCollapsedIntervals_subset_Ioo_iff hlt hx hy hlt_xy).mp hnot
      obtain ⟨hp₁, hs₁, h1₁, _, _⟩ := h.eq_Icc_sInf_sSup_of_mem_maximalCollapsedIntervals hlt hM₁
      have hsup₁_lt_y : sSup M₁ < y := (hsub₁ (h.Icc_sInf_sSup_mem hlt hM₁).2).2
      have hnot₂ : ¬ ∃ M ∈ maximalCollapsedIntervals kNeg kPos, sSup M₁ ∈ M ∧ y ∈ M := by
        rintro ⟨M, hM, h1, h2⟩
        have heqM : M = M₁ := by
          by_contra hne
          exact Set.disjoint_left.mp (h.disjoint_of_mem_maximalCollapsedIntervals hlt hM hM₁ hne)
            h1 (h.Icc_sInf_sSup_mem hlt hM₁).2
        have h2' := (h.mem_maximal_iff_le_ge hlt hM₁).mp (heqM ▸ h2)
        linarith [h2'.2]
      obtain ⟨M₂, hM₂, hsub₂⟩ := (h.exists_maximalCollapsedIntervals_subset_Ioo_iff hlt
        ⟨(hp₁.trans hs₁).le, h1₁.le⟩ hy hsup₁_lt_y).mp hnot₂
      have hx_le_inf₁ : x ≤ sInf M₁ := (hsub₁ (h.Icc_sInf_sSup_mem hlt hM₁).1).1.le
      have hsup₂_le_y : sSup M₂ ≤ y := (hsub₂ (h.Icc_sInf_sSup_mem hlt hM₂).2).2.le
      have hinf₁_lt_inf₂ : sInf M₁ < sInf M₂ :=
        hs₁.trans (hsub₂ (h.Icc_sInf_sSup_mem hlt hM₂).1).1
      have hQ₁ := h.cantorMooreQuotient_eq_val_of_mem hlt hM₁ (h.Icc_sInf_sSup_mem hlt hM₁).1
      have hQ₂ := h.cantorMooreQuotient_eq_val_of_mem hlt hM₂ (h.Icc_sInf_sSup_mem hlt hM₂).2
      have hv_lt := (Classical.choose_spec (exists_cantorMooreVal h hlt)).2.1
        M₁ hM₁ M₂ hM₂ hinf₁_lt_inf₂
      have hle₁ := monotone_cantorMooreQuotient kNeg kPos hx_le_inf₁
      have hle₂ := monotone_cantorMooreQuotient kNeg kPos hsup₂_le_y
      linarith
  · rintro (rfl | ⟨M, hM, hxM, hyM⟩)
    · rfl
    · rw [h.cantorMooreQuotient_eq_val_of_mem hlt hM hxM,
        h.cantorMooreQuotient_eq_val_of_mem hlt hM hyM]

/-- Singleton fiber at `0`: `Icc 0 1 ∩ Q ⁻¹' {0} = {0}`. -/
theorem IsDecreasingAdmissible.inter_preimage_cantorMooreQuotient_zero {kNeg kPos : ℕ → Sym}
    (h : IsDecreasingAdmissible kNeg kPos) (hlt : piNegTwo kNeg < piNegTwo kPos) :
    Icc (0 : ℝ) 1 ∩ cantorMooreQuotient kNeg kPos ⁻¹' {0} = {0} := by
  ext x; simp only [mem_inter_iff, mem_preimage, mem_singleton_iff]
  refine ⟨fun ⟨hx, hQx⟩ ↦ ?_, ?_⟩
  · rw [← h.cantorMooreQuotient_zero hlt, h.cantorMooreQuotient_eq_iff hlt hx ⟨le_rfl, zero_le_one⟩]
      at hQx
    rcases hQx with rfl | ⟨M, hM, _, h0M⟩
    · rfl
    · linarith [((h.eq_Icc_sInf_sSup_of_mem_maximalCollapsedIntervals hlt hM).2.2.2.2 h0M).1]
  · rintro rfl; exact ⟨⟨le_rfl, zero_le_one⟩, h.cantorMooreQuotient_zero hlt⟩

/-- Singleton fiber at `1`: `Icc 0 1 ∩ Q ⁻¹' {1} = {1}`. -/
theorem IsDecreasingAdmissible.inter_preimage_cantorMooreQuotient_one {kNeg kPos : ℕ → Sym}
    (h : IsDecreasingAdmissible kNeg kPos) (hlt : piNegTwo kNeg < piNegTwo kPos) :
    Icc (0 : ℝ) 1 ∩ cantorMooreQuotient kNeg kPos ⁻¹' {1} = {1} := by
  ext x; simp only [mem_inter_iff, mem_preimage, mem_singleton_iff]
  refine ⟨fun ⟨hx, hQx⟩ ↦ ?_, ?_⟩
  · rw [← h.cantorMooreQuotient_one hlt, h.cantorMooreQuotient_eq_iff hlt hx ⟨zero_le_one, le_rfl⟩]
      at hQx
    rcases hQx with rfl | ⟨M, hM, _, h1M⟩
    · rfl
    · linarith [((h.eq_Icc_sInf_sSup_of_mem_maximalCollapsedIntervals hlt hM).2.2.2.2 h1M).2]
  · rintro rfl; exact ⟨⟨zero_le_one, le_rfl⟩, h.cantorMooreQuotient_one hlt⟩

/-- Critical endpoints collapse to the same point `c = Q (piNegTwo kNeg) = Q (piNegTwo kPos)`. -/
theorem IsDecreasingAdmissible.cantorMooreQuotient_piNegTwo_eq {kNeg kPos : ℕ → Sym}
    (h : IsDecreasingAdmissible kNeg kPos) (hlt : piNegTwo kNeg < piNegTwo kPos) :
    cantorMooreQuotient kNeg kPos (piNegTwo kNeg) =
      cantorMooreQuotient kNeg kPos (piNegTwo kPos) :=
  (h.cantorMooreQuotient_eq_iff hlt (piNegTwo_mem_Icc _) (piNegTwo_mem_Icc _)).mpr
    (Or.inr ⟨_, h.Icc_piNegTwo_mem_maximalCollapsedIntervals hlt,
      ⟨le_rfl, hlt.le⟩, ⟨hlt.le, le_rfl⟩⟩)

/-- The critical point `c = Q (piNegTwo kNeg)` lies strictly inside `(0, 1)`. -/
theorem IsDecreasingAdmissible.cantorMooreQuotient_piNegTwo_mem_Ioo {kNeg kPos : ℕ → Sym}
    (h : IsDecreasingAdmissible kNeg kPos) (hlt : piNegTwo kNeg < piNegTwo kPos) :
    cantorMooreQuotient kNeg kPos (piNegTwo kNeg) ∈ Ioo (0 : ℝ) 1 := by
  rw [h.cantorMooreQuotient_eq_val_of_mem hlt (h.Icc_piNegTwo_mem_maximalCollapsedIntervals hlt)
    ⟨le_rfl, hlt.le⟩]
  exact (Classical.choose_spec (exists_cantorMooreVal h hlt)).1 _
    (h.Icc_piNegTwo_mem_maximalCollapsedIntervals hlt)

/-- Exact critical fiber:
`Icc 0 1 ∩ Q ⁻¹' {Q (piNegTwo kNeg)} = Icc (piNegTwo kNeg) (piNegTwo kPos)`. -/
theorem IsDecreasingAdmissible.inter_preimage_cantorMooreQuotient_piNegTwo {kNeg kPos : ℕ → Sym}
    (h : IsDecreasingAdmissible kNeg kPos) (hlt : piNegTwo kNeg < piNegTwo kPos) :
    Icc (0 : ℝ) 1 ∩
      cantorMooreQuotient kNeg kPos ⁻¹' {cantorMooreQuotient kNeg kPos (piNegTwo kNeg)} =
        Icc (piNegTwo kNeg) (piNegTwo kPos) := by
  have hM₀ := h.Icc_piNegTwo_mem_maximalCollapsedIntervals hlt
  ext x; simp only [mem_inter_iff, mem_preimage, mem_singleton_iff]
  refine ⟨fun ⟨hx, hQx⟩ ↦ ?_, fun hx ↦ ⟨⟨h.piNegTwo_kNeg_pos.le.trans hx.1,
    hx.2.trans h.piNegTwo_kPos_lt_one.le⟩,
    (h.cantorMooreQuotient_eq_iff hlt ⟨h.piNegTwo_kNeg_pos.le.trans hx.1,
      hx.2.trans h.piNegTwo_kPos_lt_one.le⟩ (piNegTwo_mem_Icc _)).mpr
        (Or.inr ⟨_, hM₀, hx, ⟨le_rfl, hlt.le⟩⟩)⟩⟩
  rcases (h.cantorMooreQuotient_eq_iff hlt hx (piNegTwo_mem_Icc _)).mp hQx with
    rfl | ⟨M, hM, hxM, hAM⟩
  · exact ⟨le_rfl, hlt.le⟩
  · have heq : M = Icc (piNegTwo kNeg) (piNegTwo kPos) := by
      by_contra hne
      exact Set.disjoint_left.mp (h.disjoint_of_mem_maximalCollapsedIntervals hlt hM hM₀ hne)
        hAM ⟨le_rfl, hlt.le⟩
    exact heq ▸ hxM

private theorem image_leftInv_mem_collapsedIntervals {kNeg kPos : ℕ → Sym}
    (h : IsDecreasingAdmissible kNeg kPos) (hlt : piNegTwo kNeg < piNegTwo kPos)
    {K : Set ℝ} (hK : K ∈ collapsedIntervals kNeg kPos) :
    (fun y : ℝ ↦ (1 - y) / 2) '' K ∈ collapsedIntervals kNeg kPos := by
  set A := piNegTwo kNeg; set B := piNegTwo kPos
  obtain ⟨n, m, rfl, hsub⟩ := (mem_collapsedIntervals_iff_preimage h hlt).mp hK
  let m' : ℤ := m - (-2 : ℤ) ^ n
  have himg : (fun y : ℝ ↦ (1 - y) / 2) '' Icc (preimageLeft A B n m) (preimageRight A B n m) =
      Icc (preimageLeft A B (n + 1) m') (preimageRight A B (n + 1) m') := by
    ext t; simp only [mem_image, mem_Icc_preimage_iff]
    refine ⟨fun ⟨y, hy, hty⟩ ↦ ?_, fun ht ↦ ⟨1 - 2 * t, ?_, by ring⟩⟩
    · subst hty; dsimp [m']; push_cast; rw [pow_succ']
      rwa [show -2 * (-2 : ℝ) ^ n * ((1 - y) / 2) - ((m : ℝ) - (-2 : ℝ) ^ n) =
        (-2 : ℝ) ^ n * y - m by ring]
    · dsimp [m'] at ht; push_cast at ht; rw [pow_succ'] at ht
      rwa [show (-2 : ℝ) ^ n * (1 - 2 * t) - m =
        -2 * (-2 : ℝ) ^ n * t - ((m : ℝ) - (-2 : ℝ) ^ n) by ring]
  rw [himg]; refine (mem_collapsedIntervals_iff_preimage h hlt).mpr ⟨n + 1, m', rfl, ?_⟩
  rw [← himg]; rintro _ ⟨y, hy, rfl⟩
  exact ⟨by linarith [(hsub hy).2], by linarith [(hsub hy).1]⟩

private theorem image_rightInv_mem_collapsedIntervals {kNeg kPos : ℕ → Sym}
    (h : IsDecreasingAdmissible kNeg kPos) (hlt : piNegTwo kNeg < piNegTwo kPos)
    {K : Set ℝ} (hK : K ∈ collapsedIntervals kNeg kPos) :
    (fun y : ℝ ↦ (2 - y) / 2) '' K ∈ collapsedIntervals kNeg kPos := by
  set A := piNegTwo kNeg; set B := piNegTwo kPos
  obtain ⟨n, m, rfl, hsub⟩ := (mem_collapsedIntervals_iff_preimage h hlt).mp hK
  let m' : ℤ := m - 2 * (-2 : ℤ) ^ n
  have himg : (fun y : ℝ ↦ (2 - y) / 2) '' Icc (preimageLeft A B n m) (preimageRight A B n m) =
      Icc (preimageLeft A B (n + 1) m') (preimageRight A B (n + 1) m') := by
    ext t; simp only [mem_image, mem_Icc_preimage_iff]
    refine ⟨fun ⟨y, hy, hty⟩ ↦ ?_, fun ht ↦ ⟨2 - 2 * t, ?_, by ring⟩⟩
    · subst hty; dsimp [m']; push_cast; rw [pow_succ']
      rwa [show -2 * (-2 : ℝ) ^ n * ((2 - y) / 2) - ((m : ℝ) - 2 * (-2 : ℝ) ^ n) =
        (-2 : ℝ) ^ n * y - m by ring]
    · dsimp [m'] at ht; push_cast at ht; rw [pow_succ'] at ht
      rwa [show (-2 : ℝ) ^ n * (2 - 2 * t) - m =
        -2 * (-2 : ℝ) ^ n * t - ((m : ℝ) - 2 * (-2 : ℝ) ^ n) by ring]
  rw [himg]; refine (mem_collapsedIntervals_iff_preimage h hlt).mpr ⟨n + 1, m', rfl, ?_⟩
  rw [← himg]; rintro _ ⟨y, hy, rfl⟩
  exact ⟨by linarith [(hsub hy).2], by linarith [(hsub hy).1]⟩

/-- Left-branch invariance of `cantorMooreQuotient` fibers on `[0, piNegTwo kNeg)`:
`Q x = Q y ↔ Q (1 - 2x) = Q (1 - 2y)`. -/
theorem IsDecreasingAdmissible.cantorMooreQuotient_leftBranch_eq_iff {kNeg kPos : ℕ → Sym}
    (h : IsDecreasingAdmissible kNeg kPos) (hlt : piNegTwo kNeg < piNegTwo kPos)
    {x y : ℝ} (hx : x ∈ Ico (0 : ℝ) (piNegTwo kNeg)) (hy : y ∈ Ico (0 : ℝ) (piNegTwo kNeg)) :
    cantorMooreQuotient kNeg kPos x = cantorMooreQuotient kNeg kPos y ↔
      cantorMooreQuotient kNeg kPos (1 - 2 * x) = cantorMooreQuotient kNeg kPos (1 - 2 * y) := by
  set A := piNegTwo kNeg; set B := piNegTwo kPos
  have hx01 : x ∈ Icc (0 : ℝ) 1 := ⟨hx.1, hx.2.le.trans (hlt.le.trans h.piNegTwo_kPos_lt_one.le)⟩
  have hy01 : y ∈ Icc (0 : ℝ) 1 := ⟨hy.1, hy.2.le.trans (hlt.le.trans h.piNegTwo_kPos_lt_one.le)⟩
  have hx' : 1 - 2 * x ∈ Icc (0 : ℝ) 1 :=
    ⟨by linarith [hx.2, h.piNegTwo_kNeg_le_half], by linarith [hx.1]⟩
  have hy' : 1 - 2 * y ∈ Icc (0 : ℝ) 1 :=
    ⟨by linarith [hy.2, h.piNegTwo_kNeg_le_half], by linarith [hy.1]⟩
  rw [h.cantorMooreQuotient_eq_iff hlt hx01 hy01, h.cantorMooreQuotient_eq_iff hlt hx' hy']
  refine ⟨?_, ?_⟩
  · rintro (rfl | ⟨M, hM, hxM, hyM⟩)
    · exact Or.inl rfl
    · have hne0 : M ≠ Icc A B := fun heq ↦ hx.2.not_ge (heq ▸ hxM).1
      obtain ⟨n, m, hMeq, hsub01⟩ := (mem_collapsedIntervals_iff_preimage h hlt).mp hM.1
      cases n with
      | zero =>
        exfalso
        have h1 := (mem_Icc_preimage_iff A B 0 m x).mp (hMeq ▸ hxM)
        have hm0 : m = 0 := by
          have hlo : (-1 : ℤ) < m := by exact_mod_cast (show (-1 : ℝ) < m by
            simp at h1; linarith [hx01.1, h.piNegTwo_kPos_lt_one])
          have hhi : m < (1 : ℤ) := by exact_mod_cast (show (m : ℝ) < 1 by
            simp at h1; linarith [hx01.2, h.piNegTwo_kNeg_pos])
          omega
        subst hm0
        have hMeq0 : M = Icc A B := by
          simpa only [preimageLeft_zero_zero, preimageRight_zero_zero] using hMeq
        exact hne0 hMeq0
      | succ k =>
        let m₁ : ℤ := m + (-2 : ℤ) ^ k
        let K₁ := Icc (preimageLeft A B k m₁) (preimageRight A B k m₁)
        have hmap : ∀ t ∈ M, 1 - 2 * t ∈ K₁ := fun t ht ↦ by
          have ht' := (mem_Icc_preimage_iff A B (k + 1) m t).mp (hMeq ▸ ht)
          refine (mem_Icc_preimage_iff A B k m₁ (1 - 2 * t)).mpr ?_
          dsimp [m₁]; push_cast; rw [pow_succ'] at ht'
          rwa [show (-2 : ℝ) ^ k * (1 - 2 * t) - ((m : ℝ) + (-2 : ℝ) ^ k) =
            -2 * (-2 : ℝ) ^ k * t - m by ring]
        have hK₁_sub : K₁ ⊆ Ioo (0 : ℝ) 1 :=
          Icc_preimage_subset_Ioo_of_inter_Icc h.piNegTwo_kNeg_pos h.piNegTwo_kPos_lt_one
            ⟨1 - 2 * x, hmap x hxM, hx'⟩
        obtain ⟨M', ⟨hM', hK₁M'⟩, _⟩ := h.existsUnique_mem_maximalCollapsedIntervals hlt
          ((mem_collapsedIntervals_iff_preimage h hlt).mpr ⟨k, m₁, rfl, hK₁_sub⟩)
        exact Or.inr ⟨M', hM', hK₁M' (hmap x hxM), hK₁M' (hmap y hyM)⟩
  · rintro (heq | ⟨M, hM, hxM, hyM⟩)
    · exact Or.inl (by linarith)
    · obtain ⟨M', ⟨hM', hsub'⟩, _⟩ := h.existsUnique_mem_maximalCollapsedIntervals hlt
        (image_leftInv_mem_collapsedIntervals h hlt hM.1)
      exact Or.inr ⟨M', hM',
        by simpa using hsub' ⟨1 - 2 * x, hxM, by ring⟩,
        by simpa using hsub' ⟨1 - 2 * y, hyM, by ring⟩⟩

/-- Right-branch invariance of `cantorMooreQuotient` fibers on `(piNegTwo kPos, 1]`:
`Q x = Q y ↔ Q (2 - 2x) = Q (2 - 2y)`. -/
theorem IsDecreasingAdmissible.cantorMooreQuotient_rightBranch_eq_iff {kNeg kPos : ℕ → Sym}
    (h : IsDecreasingAdmissible kNeg kPos) (hlt : piNegTwo kNeg < piNegTwo kPos)
    {x y : ℝ} (hx : x ∈ Ioc (piNegTwo kPos) 1) (hy : y ∈ Ioc (piNegTwo kPos) 1) :
    cantorMooreQuotient kNeg kPos x = cantorMooreQuotient kNeg kPos y ↔
      cantorMooreQuotient kNeg kPos (2 - 2 * x) = cantorMooreQuotient kNeg kPos (2 - 2 * y) := by
  set A := piNegTwo kNeg; set B := piNegTwo kPos
  have hx01 : x ∈ Icc (0 : ℝ) 1 := ⟨(h.piNegTwo_kNeg_pos.trans hlt).le.trans hx.1.le, hx.2⟩
  have hy01 : y ∈ Icc (0 : ℝ) 1 := ⟨(h.piNegTwo_kNeg_pos.trans hlt).le.trans hy.1.le, hy.2⟩
  have hx' : 2 - 2 * x ∈ Icc (0 : ℝ) 1 :=
    ⟨by linarith [hx.2], by linarith [hx.1, h.half_le_piNegTwo_kPos]⟩
  have hy' : 2 - 2 * y ∈ Icc (0 : ℝ) 1 :=
    ⟨by linarith [hy.2], by linarith [hy.1, h.half_le_piNegTwo_kPos]⟩
  rw [h.cantorMooreQuotient_eq_iff hlt hx01 hy01, h.cantorMooreQuotient_eq_iff hlt hx' hy']
  refine ⟨?_, ?_⟩
  · rintro (rfl | ⟨M, hM, hxM, hyM⟩)
    · exact Or.inl rfl
    · have hne0 : M ≠ Icc A B := fun heq ↦ hx.1.not_ge (heq ▸ hxM).2
      obtain ⟨n, m, hMeq, _⟩ := (mem_collapsedIntervals_iff_preimage h hlt).mp hM.1
      cases n with
      | zero =>
        exfalso
        have h1 := (mem_Icc_preimage_iff A B 0 m x).mp (hMeq ▸ hxM)
        have hm0 : m = 0 := by
          have hlo : (-1 : ℤ) < m := by exact_mod_cast (show (-1 : ℝ) < m by
            simp at h1; linarith [hx01.1, h.piNegTwo_kPos_lt_one])
          have hhi : m < (1 : ℤ) := by exact_mod_cast (show (m : ℝ) < 1 by
            simp at h1; linarith [hx01.2, h.piNegTwo_kNeg_pos])
          omega
        subst hm0
        have hMeq0 : M = Icc A B := by
          simpa only [preimageLeft_zero_zero, preimageRight_zero_zero] using hMeq
        exact hne0 hMeq0
      | succ k =>
        let m₁ : ℤ := m + 2 * (-2 : ℤ) ^ k
        let K₁ := Icc (preimageLeft A B k m₁) (preimageRight A B k m₁)
        have hmap : ∀ t ∈ M, 2 - 2 * t ∈ K₁ := fun t ht ↦ by
          have ht' := (mem_Icc_preimage_iff A B (k + 1) m t).mp (hMeq ▸ ht)
          refine (mem_Icc_preimage_iff A B k m₁ (2 - 2 * t)).mpr ?_
          dsimp [m₁]; push_cast; rw [pow_succ'] at ht'
          rwa [show (-2 : ℝ) ^ k * (2 - 2 * t) - ((m : ℝ) + 2 * (-2 : ℝ) ^ k) =
            -2 * (-2 : ℝ) ^ k * t - m by ring]
        have hK₁_sub : K₁ ⊆ Ioo (0 : ℝ) 1 :=
          Icc_preimage_subset_Ioo_of_inter_Icc h.piNegTwo_kNeg_pos h.piNegTwo_kPos_lt_one
            ⟨2 - 2 * x, hmap x hxM, hx'⟩
        obtain ⟨M', ⟨hM', hK₁M'⟩, _⟩ := h.existsUnique_mem_maximalCollapsedIntervals hlt
          ((mem_collapsedIntervals_iff_preimage h hlt).mpr ⟨k, m₁, rfl, hK₁_sub⟩)
        exact Or.inr ⟨M', hM', hK₁M' (hmap x hxM), hK₁M' (hmap y hyM)⟩
  · rintro (heq | ⟨M, hM, hxM, hyM⟩)
    · exact Or.inl (by linarith)
    · obtain ⟨M', ⟨hM', hsub'⟩, _⟩ := h.existsUnique_mem_maximalCollapsedIntervals hlt
        (image_rightInv_mem_collapsedIntervals h hlt hM.1)
      exact Or.inr ⟨M', hM',
        by simpa using hsub' ⟨2 - 2 * x, hxM, by ring⟩,
        by simpa using hsub' ⟨2 - 2 * y, hyM, by ring⟩⟩

/-- Every nonempty open interval `(α, β) ⊆ [0, 1]` in the quotient target contains the image of
some maximal collapsed interval `M ⊆ (0, 1) ∩ Q ⁻¹' (α, β)`. -/
theorem IsDecreasingAdmissible.exists_maximalCollapsedIntervals_subset_preimage_Ioo
    {kNeg kPos : ℕ → Sym} (h : IsDecreasingAdmissible kNeg kPos)
    (hlt : piNegTwo kNeg < piNegTwo kPos) {α β : ℝ} (hα : 0 ≤ α) (hαβ : α < β) (hβ : β ≤ 1) :
    ∃ M ∈ maximalCollapsedIntervals kNeg kPos,
      M ⊆ Ioo (0 : ℝ) 1 ∩ cantorMooreQuotient kNeg kPos ⁻¹' Ioo α β := by
  obtain ⟨q, hqα, hqβ⟩ := exists_rat_btwn hαβ
  obtain ⟨M, hM, hvM⟩ := (Classical.choose_spec (exists_cantorMooreVal h hlt)).2.2 q
    (hα.trans_lt hqα) (hqβ.trans_le hβ)
  refine ⟨M, hM, fun x hx ↦
    ⟨(h.eq_Icc_sInf_sSup_of_mem_maximalCollapsedIntervals hlt hM).2.2.2.2 hx, ?_⟩⟩
  change cantorMooreQuotient kNeg kPos x ∈ Ioo α β
  rw [h.cantorMooreQuotient_eq_val_of_mem hlt hM hx, hvM]; exact ⟨hqα, hqβ⟩

/-- **Automatic upward jump**: for every decreasing-admissible pair `(kNeg, kPos)` with
`piNegTwo kNeg < piNegTwo kPos`,
`cantorMooreQuotient kNeg kPos (1 - 2 * piNegTwo kNeg) <
 cantorMooreQuotient kNeg kPos (2 - 2 * piNegTwo kPos)`. -/
theorem IsDecreasingAdmissible.cantorMooreQuotient_automatic_jump {kNeg kPos : ℕ → Sym}
    (h : IsDecreasingAdmissible kNeg kPos) (hlt : piNegTwo kNeg < piNegTwo kPos) :
    cantorMooreQuotient kNeg kPos (1 - 2 * piNegTwo kNeg) <
      cantorMooreQuotient kNeg kPos (2 - 2 * piNegTwo kPos) := by
  set A := piNegTwo kNeg; set B := piNegTwo kPos
  set tNeg := 1 - 2 * A; set tPos := 2 - 2 * B
  have htNeg_eq : tNeg = piNegTwo (shift 1 kNeg) := by
    have hhead := piNegTwo_eq_head_shift kNeg; rw [h.1] at hhead; dsimp at hhead
    dsimp [tNeg, A]; linarith
  have htPos_eq : tPos = piNegTwo (shift 1 kPos) := by
    have hhead := piNegTwo_eq_head_shift kPos; rw [h.2.1] at hhead; dsimp at hhead
    dsimp [tPos, B]; linarith
  have ht_lt : tNeg < tPos := by
    rw [htNeg_eq, htPos_eq]
    exact (h.altLt_iff_piNegTwo_lt hlt
      (mapsTo_shift_omegaSpace kNeg kPos 1 h.isWeakAdmissible.1)
      (mapsTo_shift_omegaSpace kNeg kPos 1 h.isWeakAdmissible.2)).mp h.2.2.1
  refine lt_of_le_of_ne (monotone_cantorMooreQuotient kNeg kPos ht_lt.le) fun heq ↦ ?_
  have htNeg_01 : tNeg ∈ Icc (0 : ℝ) 1 := htNeg_eq ▸ piNegTwo_mem_Icc _
  have htPos_01 : tPos ∈ Icc (0 : ℝ) 1 := htPos_eq ▸ piNegTwo_mem_Icc _
  rcases (h.cantorMooreQuotient_eq_iff hlt htNeg_01 htPos_01).mp heq with hteq | ⟨M, hM, h1M, h2M⟩
  · exact ht_lt.ne hteq
  · obtain ⟨n, m, hMeq, _⟩ := (mem_collapsedIntervals_iff_preimage h hlt).mp hM.1
    set u := preimageLeft A B n m; set v := preimageRight A B n m
    have htNeg_not : tNeg ∉ Ioo u v := fun hin ↦ by
      have hm_n : mNegTwo^[n] (tNeg : UnitAddCircle) ∈ Dynamics.circleIoo A B := by
        rw [mNegTwo_iterate_coe]; exact (Dynamics.mem_circleIoo_iff A B _).mpr
          ⟨(-2 : ℝ) ^ n * tNeg - m, (mem_Ioo_preimage_iff A B n m tNeg).mp hin,
            UnitAddCircle.coe_sub_int _ m⟩
      rw [htNeg_eq, ← circleAddr_def, mNegTwo_iterate_circleAddr, ← shift_add, add_comm] at hm_n
      exact (h.circleAddr_notMem_circleIoo_of_mem_omegaSpace
        (mapsTo_shift_omegaSpace kNeg kPos (n + 1) h.isWeakAdmissible.1)) hm_n
    have htPos_not : tPos ∉ Ioo u v := fun hin ↦ by
      have hm_n : mNegTwo^[n] (tPos : UnitAddCircle) ∈ Dynamics.circleIoo A B := by
        rw [mNegTwo_iterate_coe]; exact (Dynamics.mem_circleIoo_iff A B _).mpr
          ⟨(-2 : ℝ) ^ n * tPos - m, (mem_Ioo_preimage_iff A B n m tPos).mp hin,
            UnitAddCircle.coe_sub_int _ m⟩
      rw [htPos_eq, ← circleAddr_def, mNegTwo_iterate_circleAddr, ← shift_add, add_comm] at hm_n
      exact (h.circleAddr_notMem_circleIoo_of_mem_omegaSpace
        (mapsTo_shift_omegaSpace kNeg kPos (n + 1) h.isWeakAdmissible.2)) hm_n
    have h1_uv : tNeg ∈ Icc u v := hMeq ▸ h1M
    have h2_uv : tPos ∈ Icc u v := hMeq ▸ h2M
    have htNeg_u : tNeg = u := by
      rcases eq_or_lt_of_le h1_uv.1 with heq_u | hgt_u
      · exact heq_u.symm
      · exfalso
        have htNeg_v : tNeg = v :=
          le_antisymm h1_uv.2 (not_lt.mp fun hlt_v ↦ htNeg_not ⟨hgt_u, hlt_v⟩)
        linarith [h2_uv.2]
    have hL := neg_two_pow_mul_preimageLeft A B n m
    have hm_tNeg : mNegTwo^[n] (tNeg : UnitAddCircle) =
        ((if Even n then A else B : ℝ) : UnitAddCircle) := by
      rw [htNeg_u, mNegTwo_iterate_coe, ← hL]; exact (UnitAddCircle.coe_sub_int _ m).symm
    have hm_kNeg : mNegTwo^[n + 1] (A : UnitAddCircle) = mNegTwo^[n] (tNeg : UnitAddCircle) := by
      rw [Function.iterate_succ_apply, ← circleAddr_def, mNegTwo_circleAddr, circleAddr_def,
        htNeg_eq]
    rcases Nat.even_or_odd n with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · simp only [even_two_mul, ↓reduceIte, ← two_mul] at hm_tNeg hm_kNeg
      exact (h.not_mNegTwo_odd_endpoint_fix hlt ⟨j, rfl⟩).1 (hm_kNeg.trans hm_tNeg)
    · have hno : ¬ Even (2 * j + 1) := Nat.not_even_iff_odd.mpr ⟨j, rfl⟩
      simp only [hno, ↓reduceIte] at hm_tNeg
      have hev : Even ((2 * j + 1) + 1) := ⟨j + 1, by omega⟩
      exact (h.not_mNegTwo_even_endpoint_swap hlt hev).1 (hm_kNeg.trans hm_tNeg)

/-- Non-vacuity benchmark: `(ellZero, consSym .two ellZero)` is decreasing-admissible with
`piNegTwo ellZero < piNegTwo (consSym .two ellZero)` (`1 / 2 < 3 / 4`), witnessing joint
hypothesis satisfiability of the strict-gap Cantor–Moore quotient theorems. -/
theorem isDecreasingAdmissible_ellZero_consSym_two_ellZero :
    IsDecreasingAdmissible ellZero (consSym .two ellZero) ∧
      piNegTwo ellZero < piNegTwo (consSym .two ellZero) := by
  have hpi1 : piNegTwo ellZero = 1 / 2 := piNegTwo_ellZero
  have hpi2 : piNegTwo (consSym .two ellZero) = 3 / 4 := by
    have h := piNegTwo_eq_head_shift (consSym .two ellZero)
    rw [consSym_zero, shift_one_consSym, hpi1] at h; dsimp at h; linarith
  have hlt : piNegTwo ellZero < piNegTwo (consSym .two ellZero) := by linarith
  have hk_lt : altLt ellZero (consSym .two ellZero) :=
    altLt_of_head_one_two ellZero_zero (consSym_zero .two ellZero)
  have heZero_lt : altLt eZero ellZero := not_altLe_iff_altLt.mp fun hle ↦ by
    have := piNegTwo_mono hle; rw [piNegTwo_eZero, hpi1] at this; norm_num at this
  have heOne_gt : altLt (consSym .two ellZero) eOne := not_altLe_iff_altLt.mp fun hle ↦ by
    have := piNegTwo_mono hle; rw [hpi2, piNegTwo_eOne] at this; norm_num at this
  have hshift_ell : ∀ m ≥ 1, shift m ellZero = eZero ∨ shift m ellZero = eOne := fun m hm ↦ by
    obtain ⟨t, rfl⟩ : ∃ t, m = t + 1 := ⟨m - 1, by omega⟩
    rw [show t + 1 = 1 + t by omega, shift_add, shift_one_ellZero]
    exact shift_eZero_eq_or t
  have hout : ∀ w : ℕ → Sym, (w = eZero ∨ w = eOne) →
      ¬ inAltIoc ellZero (consSym .two ellZero) w ∧
        ¬ inAltIco ellZero (consSym .two ellZero) w := by
    rintro w (rfl | rfl)
    · exact ⟨fun h ↦ (altLt_asymm heZero_lt h.1).elim,
        fun h ↦ (not_altLe_iff_altLt.mpr heZero_lt h.1).elim⟩
    · exact ⟨fun h ↦ (not_altLe_iff_altLt.mpr heOne_gt h.2).elim,
        fun h ↦ (altLt_asymm heOne_gt h.2).elim⟩
  refine ⟨⟨ellZero_zero, consSym_zero _ _, ?_, fun j ↦ ?_⟩, hlt⟩
  · rw [shift_one_ellZero, shift_one_consSym]; exact heZero_lt
  · refine ⟨?_, ?_, ?_, ?_⟩
    · rcases eq_or_ne j 0 with rfl | hj
      · rw [mul_zero, shift_zero, inAltIoc_iff]
        exact fun ⟨h, _⟩ ↦ altLt_irrefl _ h
      · exact (hout _ (hshift_ell (2 * j) (by omega))).1
    · rcases eq_or_ne j 0 with rfl | hj
      · rw [mul_zero, shift_zero, inAltIco_iff]
        exact fun ⟨_, h⟩ ↦ altLt_irrefl _ h
      · rw [show 2 * j = (2 * j - 1) + 1 by omega, shift_succ_consSym]
        exact (hout _ (hshift_ell (2 * j - 1) (by omega))).2
    · exact (hout _ (hshift_ell (2 * j + 1) (by omega))).2
    · rw [shift_succ_consSym]
      rcases eq_or_ne j 0 with rfl | hj
      · rw [mul_zero, shift_zero, inAltIoc_iff]
        exact fun ⟨h, _⟩ ↦ altLt_irrefl _ h
      · exact (hout _ (hshift_ell (2 * j) (by omega))).1

end Papers.arxiv_2610_03327
