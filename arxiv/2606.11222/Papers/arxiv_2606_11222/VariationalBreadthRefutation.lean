module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Dmitriy Kompaneets,
"A Geometric Profile of Semantic Information in Text: Frame-Conditional Uniqueness and a
Trade-Off Triangle for Scalar Summaries", arXiv:2606.11222 (v1),
https://arxiv.org/abs/2606.11222.
Original paper copyright (c) 2026 Dmitriy Kompaneets, licensed under Creative Commons
Attribution 4.0 International (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2606_11222.VariationalBreadth

/-!
# Theorem 3(iv), Corollary 4, and Case-2 Refutations (`arXiv:2606.11222`, §9)

Formalization of the sound parts and refutations of **Theorem 3(iv)** (`\label{thm:dpp-breadth}`,
lines 348 and 359–363) and **Corollary 4** (`\label{cor:dpp}`, lines 366–375) of Dmitriy
Kompaneets, *"A Geometric Profile of Semantic Information in Text: Frame-Conditional Uniqueness and
a Trade-Off Triangle for Scalar Summaries"* (`arXiv:2606.11222v1`), proved under standard Lean
axioms.

## Main declarations

- **Universal isotropic functions and sound properties**: `dppIsoLogDet`, `dppIsoBreadth`,
  `dppGramBreadth`, `log_det_equicorrGram_eq_dppIsoLogDet`, `semanticBreadth_of_equicorr`,
  `dppGramBreadth_of_equicorr`, `dppIsoLogDet_strictAnti_corr`, `dppIsoBreadth_strictAnti_corr`,
  `dppIsoBreadth_zero_strictMono`, `dppIsoBreadth_strictMono_size`, `dppIsoLogDet_succ_sub`,
  `dppIsoLogDet_strictAnti_size`, `dppIsoWeightedLogDet`, `dppIsoWeightedLogDet_lt_succ_iff`,
  `dppIsoWeightedLogDet_eq_log_det`.
- **Corollary 4 sound invariances and DPP-MAP optimality**: `dppLogVolume`,
  `dppLogVolume_eq_log_det_gram`, `dppLogVolume_of_equicorr`, `dppLogVolume_comp_perm`,
  `det_dppGramMatrix_eq_zero_of_eq`, `det_dppQualityKernel_eq_zero_of_eq`, `IsDPPMAPOptimal`.
- **Refutations and non-vacuity witness**:
  - `dppIsoLogDet_one_half_two_lt_one`, `refute_dppBreadth_part_iv_mono` — refutes the claim that
    $h(|S|, c) = \log \det G^{\mathrm{iso}}_{|S|}(c)$ is strictly increasing in $|S|$ for
    $c \in [0, 1)$.
  - `perturbedTwoCloud`, `refute_dppBreadth_part_iv_multError` — refutes the multiplicative
    $h(|S|, c) (1 + O(\varepsilon))$ error form at $c = 0$.
  - `dppBaselineMu0`, `dppCloudA`, `dppCloudB`, `dppCloudC`, `dppQualityOfCloud`,
    `dppVariational_nonvacuity_witness`, `refute_cor_dpp_monotonic_recovery` — constructs three
    exact-isotropy ($\varepsilon = 0$) unit-vector clouds in $\mathbb{R}^3$ satisfying all standing
    hypotheses (unit norms, nonnegative cosines, $\sigma > 0$, genuine line-324 qualities,
    $S^* = \mathrm{univ}$ strictly DPP-MAP optimal) for which $V(B) < V(A)$ while $B_S(A) < B_S(B)$
    and $V(C) < V(A)$ while $B_S(C) < B_S(A)$, refuting monotonic (or antitone) recovery of breadth
    from $V(T)$ even up to an error band $\delta = 1/50$.
-/

public section

open scoped BigOperators Matrix RealInnerProductSpace

noncomputable section

namespace Papers.arxiv_2606_11222

/-!
### Section 9.6: Theorem 3(iv) — Universal Functions $h(|S|, c)$ and $h'(|S|, c)$
-/

/-- Universal log-determinant function $h(m, c) = \log(1 + (m - 1) c) + (m - 1) \log(1 - c)$
(Section 9, Theorem 3(iv) and line 361). -/
def dppIsoLogDet (m : ℕ) (c : ℝ) : ℝ :=
  Real.log (1 + ((m : ℝ) - 1) * c) + ((m : ℝ) - 1) * Real.log (1 - c)

/-- Definitional expansion of `dppIsoLogDet`. -/
theorem dppIsoLogDet_def (m : ℕ) (c : ℝ) :
    dppIsoLogDet m c = Real.log (1 + ((m : ℝ) - 1) * c) + ((m : ℝ) - 1) * Real.log (1 - c) := by
  rfl

@[simp, grind =]
theorem dppIsoLogDet_zero (m : ℕ) : dppIsoLogDet m 0 = 0 := by
  simp [dppIsoLogDet_def]

@[simp, grind =]
theorem dppIsoLogDet_one_size (c : ℝ) : dppIsoLogDet 1 c = 0 := by
  simp [dppIsoLogDet_def]

/-- Universal isotropic breadth function $h'(m, c) = D_{\mathrm{eff}}(G^{\mathrm{iso}}_m(c)) \cdot
R^{\mathrm{iso}}(m, c)$ (Section 9, Theorem 3(iv), line 348). -/
def dppIsoBreadth (m : ℕ) (c : ℝ) : ℝ :=
  isoEffectiveRank m c * isoRadialSpread m c

/-- Definitional expansion of `dppIsoBreadth`. -/
theorem dppIsoBreadth_def (m : ℕ) (c : ℝ) :
    dppIsoBreadth m c = isoEffectiveRank m c * isoRadialSpread m c := by
  rfl

/-- Gram-matrix breadth $B_S := D_{\mathrm{eff}}(G_S) \cdot R(S)$ evaluated directly on the genuine
Hermitian cosine Gram matrix `dppGramMatrix x` (Section 9, Theorem 3(iv), line 348). -/
def dppGramBreadth {m n : ℕ} (x : Fin m → EuclideanSpace ℝ (Fin n)) : ℝ :=
  matrixEffectiveRank (dppGramMatrix x) (isSymm_dppGramMatrix x) * radialCosineSpread x

/-- Definitional expansion of `dppGramBreadth`. -/
theorem dppGramBreadth_def {m n : ℕ} (x : Fin m → EuclideanSpace ℝ (Fin n)) :
    dppGramBreadth x =
      matrixEffectiveRank (dppGramMatrix x) (isSymm_dppGramMatrix x) * radialCosineSpread x := by
  rfl

private lemma matrixEffectiveRank_congr {m : ℕ} {A B : Matrix (Fin m) (Fin m) ℝ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (h : A = B) :
    matrixEffectiveRank A hA = matrixEffectiveRank B hB := by
  subst h; rfl

/-- Realization of $h(m, c)$ as $\log \det G^{\mathrm{iso}}_m(c)$ for $m \ge 1$ and
$c \in [0, 1)$. -/
theorem log_det_equicorrGram_eq_dppIsoLogDet {m : ℕ} [NeZero m] {c : ℝ}
    (hc0 : 0 ≤ c) (hc1 : c < 1) :
    Real.log (equicorrGram m c).det = dppIsoLogDet m c :=
  (log_det_equicorrGram hc0 hc1).1

/-- Exact realization of $h'(m, c)$ as `semanticBreadth (equicorrEigenvalues m c) x` for
equicorrelated unit vectors. -/
theorem semanticBreadth_of_equicorr {m n : ℕ} {c : ℝ}
    (x : Fin m → EuclideanSpace ℝ (Fin n)) (hunit : ∀ i, ‖x i‖ = 1)
    (hinner : ∀ i j, i ≠ j → inner ℝ (x i) (x j) = c) :
    semanticBreadth (equicorrEigenvalues m c) x = dppIsoBreadth m c := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [semanticBreadth_subsingleton (Nat.zero_le 1), dppIsoBreadth_def, isoEffectiveRank_def,
      effectiveRank_of_sum_nonpos (by simp), zero_mul]
  · have : NeZero m := ⟨Nat.ne_of_gt hm⟩
    rw [semanticBreadth_def, radialCosineSpread_of_equicorr hunit hinner, dppIsoBreadth_def,
      isoEffectiveRank_def]

/-- Exact realization of $B_S = h'(m, c)$ on genuine `dppGramBreadth x` for equicorrelated unit
vectors with $c \ge 0$. -/
theorem dppGramBreadth_of_equicorr {m n : ℕ} [NeZero m] {c : ℝ} (hc0 : 0 ≤ c)
    {x : Fin m → EuclideanSpace ℝ (Fin n)} (hunit : ∀ i, ‖x i‖ = 1)
    (hinner : ∀ i j, i ≠ j → inner ℝ (x i) (x j) = c) :
    dppGramBreadth x = dppIsoBreadth m c := by
  have hG : dppGramMatrix x = equicorrGram m c := by
    ext i j
    rw [dppGramMatrix_apply, equicorrGram_apply]
    split_ifs with hij
    · subst hij; rw [real_inner_self_eq_norm_sq, hunit i, one_pow]
    · exact hinner i j hij
  rw [dppGramBreadth_def, dppIsoBreadth_def,
    matrixEffectiveRank_congr (isSymm_dppGramMatrix x) (isHermitian_equicorrGram m c) hG,
    matrixEffectiveRank_equicorrGram hc0, radialCosineSpread_of_equicorr hunit hinner]

/-- For $m \ge 2$, `dppIsoLogDet m c` is strictly decreasing in correlation $c \in [0, 1)$
(Section 9, Theorem 3(iv), lines 348 and 363). -/
theorem dppIsoLogDet_strictAnti_corr {m : ℕ} (hm : 2 ≤ m) {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁)
    (hc : c₁ < c₂) (hc₂ : c₂ < 1) :
    dppIsoLogDet m c₂ < dppIsoLogDet m c₁ := by
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (m : ℝ) := Nat.ofNat_le_cast.mpr hm; linarith
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hcont : ContinuousOn (dppIsoLogDet m) (Set.Ico 0 1) := by
    intro c hc_mem
    have ha_pos : 0 < 1 + ((m : ℝ) - 1) * c := by nlinarith [hc_mem.1]
    have hb_pos : 0 < 1 - c := sub_pos.mpr hc_mem.2
    have hfun : dppIsoLogDet m = fun x ↦
        Real.log (1 + ((m : ℝ) - 1) * x) + ((m : ℝ) - 1) * Real.log (1 - x) :=
      funext (dppIsoLogDet_def m)
    rw [hfun]
    exact ((ContinuousAt.log (f := fun x ↦ 1 + ((m : ℝ) - 1) * x) (by fun_prop) ha_pos.ne').add
      (continuousAt_const.mul
        (ContinuousAt.log (f := fun x ↦ 1 - x) (by fun_prop) hb_pos.ne'))).continuousWithinAt
  have hanti : StrictAntiOn (dppIsoLogDet m) (Set.Ico 0 1) := by
    refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Ico 0 1) hcont
      (f' := fun c ↦ -((m : ℝ) * ((m : ℝ) - 1) * c) /
        ((1 + ((m : ℝ) - 1) * c) * (1 - c))) ?_ ?_
    · intro c hc_int
      rw [interior_Ico] at hc_int
      have ha_pos : 0 < 1 + ((m : ℝ) - 1) * c := by nlinarith [hc_int.1]
      have hb_pos : 0 < 1 - c := sub_pos.mpr hc_int.2
      have hfun : dppIsoLogDet m = fun x ↦
          Real.log (1 + ((m : ℝ) - 1) * x) + ((m : ℝ) - 1) * Real.log (1 - x) :=
        funext (dppIsoLogDet_def m)
      rw [hfun]
      have hd1 := ((((hasDerivAt_id' c).const_mul ((m : ℝ) - 1)).const_add 1).log ha_pos.ne')
      have hd2 := (((hasDerivAt_id' c).const_sub 1).log hb_pos.ne').const_mul ((m : ℝ) - 1)
      refine (hd1.add hd2).congr_deriv ?_ |>.hasDerivWithinAt
      field_simp; ring
    · intro c hc_int
      rw [interior_Ico] at hc_int
      have ha_pos : 0 < 1 + ((m : ℝ) - 1) * c := by nlinarith [hc_int.1]
      exact div_neg_of_neg_of_pos (neg_neg_of_pos (mul_pos (mul_pos hm_pos hm1_pos) hc_int.1))
        (mul_pos ha_pos (sub_pos.mpr hc_int.2))
  exact hanti ⟨hc₁, hc.trans hc₂⟩ ⟨hc₁.trans hc.le, hc₂⟩ hc

/-- For $m \ge 2$, the universal breadth function `dppIsoBreadth m c` is strictly decreasing in
correlation $c \in [0, 1)$ (Section 9, Theorem 3(iv), line 348). -/
theorem dppIsoBreadth_strictAnti_corr {m : ℕ} (hm : 2 ≤ m) {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁)
    (hc : c₁ < c₂) (hc₂ : c₂ < 1) :
    dppIsoBreadth m c₂ < dppIsoBreadth m c₁ := by
  have : NeZero m := ⟨by omega⟩
  have hr₂_pos : 0 < isoEffectiveRank m c₂ :=
    lt_of_lt_of_le zero_lt_one (one_le_isoEffectiveRank (hc₁.trans hc.le) hc₂)
  have hs₂_pos : 0 < isoRadialSpread m c₂ := isoRadialSpread_pos hm hc₂
  rw [dppIsoBreadth_def, dppIsoBreadth_def]
  exact mul_lt_mul' (isoEffectiveRank_strictAnti_corr hm hc₁ hc hc₂).le
    (isoRadialSpread_strictAnti_corr hm hc₁ hc) hs₂_pos.le
    (lt_of_lt_of_le hr₂_pos (isoEffectiveRank_strictAnti_corr hm hc₁ hc hc₂).le)

/-- At zero correlation ($c = 0$), `dppIsoBreadth m 0 = m (1 - \sqrt{1/m})` is strictly
increasing for $1 \le m_1 < m_2$. -/
theorem dppIsoBreadth_zero_strictMono {m₁ m₂ : ℕ} (hm₁ : 1 ≤ m₁) (hm : m₁ < m₂) :
    dppIsoBreadth m₁ 0 < dppIsoBreadth m₂ 0 := by
  have : NeZero m₁ := ⟨by omega⟩
  have : NeZero m₂ := ⟨by omega⟩
  have hrad₁_nn : 0 ≤ isoRadialSpread m₁ 0 := isoRadialSpread_nonneg zero_le_one
  rw [dppIsoBreadth_def, dppIsoBreadth_def, isoEffectiveRank_zero, isoEffectiveRank_zero]
  exact mul_lt_mul' (Nat.cast_lt.mpr hm).le
    (isoRadialSpread_strictMono_size hm₁ hm le_rfl zero_lt_one) hrad₁_nn
    (Nat.cast_pos.mpr (hm₁.trans hm.le))

/-- For any fixed correlation $c \in [0, 1)$, the universal breadth function `dppIsoBreadth m c` is
strictly increasing in subset size $m \ge 1$ (Section 9, Theorem 3(iv), line 348). -/
theorem dppIsoBreadth_strictMono_size {m₁ m₂ : ℕ} (hm₁ : 1 ≤ m₁) (hm : m₁ < m₂) {c : ℝ}
    (hc0 : 0 ≤ c) (hc1 : c < 1) :
    dppIsoBreadth m₁ c < dppIsoBreadth m₂ c := by
  have : NeZero m₁ := ⟨by omega⟩
  have : NeZero m₂ := ⟨by omega⟩
  have hrad₁_nn : 0 ≤ isoRadialSpread m₁ c := isoRadialSpread_nonneg hc1.le
  have hrank₂_pos : 0 < isoEffectiveRank m₂ c :=
    lt_of_lt_of_le zero_lt_one (one_le_isoEffectiveRank hc0 hc1)
  rw [dppIsoBreadth_def, dppIsoBreadth_def]
  exact mul_lt_mul' (isoEffectiveRank_strictMono_size hm₁ hm hc0 hc1).le
    (isoRadialSpread_strictMono_size hm₁ hm hc0 hc1) hrad₁_nn hrank₂_pos

/-- Exact increment identity for $h(m, c)$ in size $m \ge 1$ for $c \in [0, 1)$:
$h(m + 1, c) - h(m, c) = \log\!\left(1 - \frac{m c^2}{1 + (m - 1) c}\right)$. -/
theorem dppIsoLogDet_succ_sub {m : ℕ} [NeZero m] {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) :
    dppIsoLogDet (m + 1) c - dppIsoLogDet m c =
      Real.log (1 - (m : ℝ) * c ^ 2 / (1 + ((m : ℝ) - 1) * c)) := by
  have hm : 1 ≤ m := NeZero.pos m
  have hm1_nn : (0 : ℝ) ≤ (m : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm; linarith
  have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hden_pos : 0 < 1 + ((m : ℝ) - 1) * c := by nlinarith
  have hnum_pos : 0 < 1 + (m : ℝ) * c := by nlinarith
  have h1c_pos : 0 < 1 - c := sub_pos.mpr hc1
  have hquot : 1 - (m : ℝ) * c ^ 2 / (1 + ((m : ℝ) - 1) * c) =
      (1 + (m : ℝ) * c) * (1 - c) / (1 + ((m : ℝ) - 1) * c) := by
    field_simp; ring
  rw [dppIsoLogDet_def, dppIsoLogDet_def, Nat.cast_add, Nat.cast_one, add_sub_cancel_right, hquot,
    Real.log_div (mul_pos hnum_pos h1c_pos).ne' hden_pos.ne',
    Real.log_mul hnum_pos.ne' h1c_pos.ne']
  ring

/-- For any positive correlation $c \in (0, 1)$, $h(m, c)$ is strictly decreasing (not increasing)
in subset size $m \ge 1$. -/
theorem dppIsoLogDet_strictAnti_size {m₁ m₂ : ℕ} (hm₁ : 1 ≤ m₁) (hm : m₁ < m₂) {c : ℝ}
    (hc0 : 0 < c) (hc1 : c < 1) :
    dppIsoLogDet m₂ c < dppIsoLogDet m₁ c := by
  have hstep : ∀ k : ℕ, 1 ≤ k → dppIsoLogDet (k + 1) c < dppIsoLogDet k c := by
    intro k hk
    have : NeZero k := ⟨by omega⟩
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have hk1_nn : (0 : ℝ) ≤ (k : ℝ) - 1 := by
      have : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk; linarith
    have hden_pos : 0 < 1 + ((k : ℝ) - 1) * c := by nlinarith
    have hnum_pos : 0 < 1 + (k : ℝ) * c := by nlinarith
    have hpos : 0 < 1 - (k : ℝ) * c ^ 2 / (1 + ((k : ℝ) - 1) * c) := by
      rw [show 1 - (k : ℝ) * c ^ 2 / (1 + ((k : ℝ) - 1) * c) =
        (1 + (k : ℝ) * c) * (1 - c) / (1 + ((k : ℝ) - 1) * c) by field_simp; ring]
      exact div_pos (mul_pos hnum_pos (sub_pos.mpr hc1)) hden_pos
    have hlt1 : 1 - (k : ℝ) * c ^ 2 / (1 + ((k : ℝ) - 1) * c) < 1 :=
      sub_lt_self _ (div_pos (mul_pos hk_pos (sq_pos_of_pos hc0)) hden_pos)
    rw [← sub_lt_zero, dppIsoLogDet_succ_sub hc0.le hc1]
    exact Real.log_neg hpos hlt1
  induction m₂, hm using Nat.le_induction with
  | base => exact hstep m₁ hm₁
  | succ k hk ih => exact (hstep k (hm₁.trans (Nat.le_of_succ_le hk))).trans ih

/-- Quality-weighted isotropic DPP log-determinant objective
$\log \det L_S = 2 |S| \log q + h(|S|, c)$ for uniform quality $q_i = q > 0$
(Section 9, Theorem 3). -/
def dppIsoWeightedLogDet (q : ℝ) (m : ℕ) (c : ℝ) : ℝ :=
  2 * (m : ℝ) * Real.log q + dppIsoLogDet m c

/-- Definitional expansion of `dppIsoWeightedLogDet`. -/
theorem dppIsoWeightedLogDet_def (q : ℝ) (m : ℕ) (c : ℝ) :
    dppIsoWeightedLogDet q m c = 2 * (m : ℝ) * Real.log q + dppIsoLogDet m c := by
  rfl

/-- Monotonicity threshold for the quality-weighted isotropic DPP objective: adding an
$(m + 1)$-th item strictly increases `dppIsoWeightedLogDet` iff the greedy marginal log-gain
$2 \log q + (h(m + 1, c) - h(m, c))$ is strictly positive. -/
theorem dppIsoWeightedLogDet_lt_succ_iff (q : ℝ) (m : ℕ) (c : ℝ) :
    dppIsoWeightedLogDet q m c < dppIsoWeightedLogDet q (m + 1) c ↔
      0 < 2 * Real.log q + (dppIsoLogDet (m + 1) c - dppIsoLogDet m c) := by
  rw [dppIsoWeightedLogDet_def, dppIsoWeightedLogDet_def, Nat.cast_add, Nat.cast_one]
  constructor <;> intro h <;> linarith

/-- Realization of `dppIsoWeightedLogDet q m c` as the actual log-determinant
$\log \det L_S$ of the quality-weighted DPP kernel with uniform quality $q > 0$ and equicorrelated
cosine Gram matrix $G_S = G^{\mathrm{iso}}_m(c)$. -/
theorem dppIsoWeightedLogDet_eq_log_det {m n : ℕ} [NeZero m] {q c : ℝ} (hq : 0 < q)
    (hc0 : 0 ≤ c) (hc1 : c < 1) (x : Fin m → EuclideanSpace ℝ (Fin n))
    (hG : dppGramMatrix x = equicorrGram m c) :
    Real.log (dppQualityKernel (fun _ ↦ q) x).det = dppIsoWeightedLogDet q m c := by
  have hdet_ne : (dppGramMatrix x).det ≠ 0 := by rw [hG]; exact (det_equicorrGram_pos hc0 hc1).ne'
  rw [log_det_dppQualityKernel (fun _ ↦ q) x (fun _ ↦ hq) hdet_ne, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hG,
    log_det_equicorrGram_eq_dppIsoLogDet hc0 hc1, dppIsoWeightedLogDet_def]
  ring

/-!
### Section 9.7: Corollary 4 — Parameter-Free Log-Volume, Invariances, and DPP-MAP Optimality
-/

/-- DPP-MAP log-volume $V(S) = \log \det L_S - 2 \sum_{i \in S} \log q_i$
(Section 9, Corollary 4, line 369). -/
def dppLogVolume {m n : ℕ} (q : Fin m → ℝ) (x : Fin m → EuclideanSpace ℝ (Fin n)) : ℝ :=
  Real.log (dppQualityKernel q x).det - 2 * ∑ i : Fin m, Real.log (q i)

/-- Definitional expansion of `dppLogVolume`. -/
theorem dppLogVolume_def {m n : ℕ} (q : Fin m → ℝ) (x : Fin m → EuclideanSpace ℝ (Fin n)) :
    dppLogVolume q x = Real.log (dppQualityKernel q x).det - 2 * ∑ i : Fin m, Real.log (q i) := by
  rfl

/-- Parameter-free reduction of DPP-MAP log-volume (Corollary 4, line 369): when $q_i > 0$ and
$\det G_S \neq 0$, `dppLogVolume q x` reduces to $\log \det G_S$, completely independent of the
quality weights $q$ and any profile weights $(\alpha, \beta, \gamma)$. -/
theorem dppLogVolume_eq_log_det_gram {m n : ℕ} (q : Fin m → ℝ)
    (x : Fin m → EuclideanSpace ℝ (Fin n)) (hq : ∀ i, 0 < q i)
    (hG : (dppGramMatrix x).det ≠ 0) :
    dppLogVolume q x = Real.log (dppGramMatrix x).det := by
  rw [dppLogVolume_def, log_det_dppQualityKernel q x hq hG]; ring

/-- In the equicorrelated regime $G_S = G^{\mathrm{iso}}_m(c)$ with $c \in [0, 1)$ and $q_i > 0$,
`dppLogVolume q x` equals $h(m, c) = \mathrm{dppIsoLogDet}\, m\, c$. -/
theorem dppLogVolume_of_equicorr {m n : ℕ} (q : Fin m → ℝ)
    (x : Fin m → EuclideanSpace ℝ (Fin n)) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1)
    (hq : ∀ i, 0 < q i) (hG : dppGramMatrix x = equicorrGram m c) :
    dppLogVolume q x = dppIsoLogDet m c := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [dppLogVolume_def, dppIsoLogDet_def, Matrix.det_fin_zero, Real.log_one,
      Finset.univ_eq_empty, Finset.sum_empty, mul_zero, sub_zero, Nat.cast_zero, zero_sub,
      neg_one_mul]
    rw [show 1 + -c = 1 - c by ring, add_neg_cancel]
  · have : NeZero m := ⟨Nat.ne_of_gt hm⟩
    have hdet_ne : (dppGramMatrix x).det ≠ 0 := by rw [hG]; exact (det_equicorrGram_pos hc0 hc1).ne'
    rw [dppLogVolume_eq_log_det_gram q x hq hdet_ne, hG,
      log_det_equicorrGram_eq_dppIsoLogDet hc0 hc1]

/-- Zero permutation drift of DPP-MAP log-volume (Section 9, line 374): permuting the segments and
qualities by $\sigma \in S_m$ leaves `dppLogVolume` unchanged. -/
theorem dppLogVolume_comp_perm {m n : ℕ} (q : Fin m → ℝ)
    (x : Fin m → EuclideanSpace ℝ (Fin n)) (σ : Equiv.Perm (Fin m)) :
    dppLogVolume (q ∘ σ) (x ∘ σ) = dppLogVolume q x := by
  have hsub : dppQualityKernel (q ∘ σ) (x ∘ σ) = (dppQualityKernel q x).submatrix σ σ := by
    ext i j; simp
  rw [dppLogVolume_def, dppLogVolume_def, hsub, Matrix.det_submatrix_equiv_self]
  simp only [Function.comp_apply, Equiv.sum_comp σ (fun i ↦ Real.log (q i))]

/-- Duplicate collapse in the cosine Gram matrix (Section 9, line 374): if two distinct indices
carry the same embedding ($x_i = x_j$, $i \neq j$), then $\det G_S = 0$. -/
theorem det_dppGramMatrix_eq_zero_of_eq {m n : ℕ} (x : Fin m → EuclideanSpace ℝ (Fin n))
    {i j : Fin m} (hij : i ≠ j) (hx : x i = x j) :
    (dppGramMatrix x).det = 0 :=
  Matrix.det_zero_of_row_eq hij (by ext k; simp [hx])

/-- Duplicate collapse in the quality-weighted DPP kernel (Section 9, line 374): if two distinct
indices carry the same embedding ($x_i = x_j$, $i \neq j$), then $\det L_S = 0$. -/
theorem det_dppQualityKernel_eq_zero_of_eq {m n : ℕ} (q : Fin m → ℝ)
    (x : Fin m → EuclideanSpace ℝ (Fin n)) {i j : Fin m} (hij : i ≠ j) (hx : x i = x j) :
    (dppQualityKernel q x).det = 0 := by
  rw [det_dppQualityKernel, det_dppGramMatrix_eq_zero_of_eq x hij hx, mul_zero]

/-- DPP-MAP subset optimality predicate (Section 9, line 334): $S \subseteq [n]$ is nonempty and
maximizes $\log \det L_T$ over all nonempty subsets $T \subseteq [n]$. -/
def IsDPPMAPOptimal {n d : ℕ} (q : Fin n → ℝ) (x : Fin n → EuclideanSpace ℝ (Fin d))
    (S : Finset (Fin n)) : Prop :=
  S.Nonempty ∧
    ∀ T : Finset (Fin n), T.Nonempty →
      Real.log (dppQualityKernel (fun i : Fin T.card ↦ q (T.orderEmbOfFin rfl i))
        (fun i : Fin T.card ↦ x (T.orderEmbOfFin rfl i))).det ≤
      Real.log (dppQualityKernel (fun i : Fin S.card ↦ q (S.orderEmbOfFin rfl i))
        (fun i : Fin S.card ↦ x (S.orderEmbOfFin rfl i))).det

/-- Definitional expansion of `IsDPPMAPOptimal`. -/
theorem IsDPPMAPOptimal_def {n d : ℕ} (q : Fin n → ℝ) (x : Fin n → EuclideanSpace ℝ (Fin d))
    (S : Finset (Fin n)) :
    IsDPPMAPOptimal q x S ↔
      S.Nonempty ∧
        ∀ T : Finset (Fin n), T.Nonempty →
          Real.log (dppQualityKernel (fun i : Fin T.card ↦ q (T.orderEmbOfFin rfl i))
            (fun i : Fin T.card ↦ x (T.orderEmbOfFin rfl i))).det ≤
          Real.log (dppQualityKernel (fun i : Fin S.card ↦ q (S.orderEmbOfFin rfl i))
            (fun i : Fin S.card ↦ x (S.orderEmbOfFin rfl i))).det := by
  rfl

private lemma det_dppGramMatrix_le_one_of_unit {k d : ℕ}
    {y : Fin k → EuclideanSpace ℝ (Fin d)} (hunit : ∀ i, ‖y i‖ = 1) :
    (dppGramMatrix y).det ≤ 1 := by
  have hpsd := dppGramMatrix_posSemidef y
  have hdet_prod : (dppGramMatrix y).det = ∏ i : Fin k, hpsd.1.eigenvalues i :=
    hpsd.1.det_eq_prod_eigenvalues
  by_cases hzero : ∃ i : Fin k, hpsd.1.eigenvalues i = 0
  · rcases hzero with ⟨i₀, hi₀⟩
    rw [hdet_prod, Finset.prod_eq_zero (Finset.mem_univ i₀) hi₀]
    exact zero_le_one
  · push Not at hzero
    have heig_pos : ∀ i : Fin k, 0 < hpsd.1.eigenvalues i := fun i ↦
      lt_of_le_of_ne (hpsd.eigenvalues_nonneg i) (Ne.symm (hzero i))
    have hdet_pos : 0 < (dppGramMatrix y).det := by
      rw [hdet_prod]; exact Finset.prod_pos fun i _ ↦ heig_pos i
    have hlog_le : Real.log (dppGramMatrix y).det ≤ 0 := by
      rw [hdet_prod, Real.log_prod fun i _ ↦ (heig_pos i).ne']
      calc ∑ i : Fin k, Real.log (hpsd.1.eigenvalues i)
          ≤ ∑ i : Fin k, (hpsd.1.eigenvalues i - 1) :=
            Finset.sum_le_sum fun i _ ↦ Real.log_le_sub_one_of_pos (heig_pos i)
        _ = (∑ i : Fin k, hpsd.1.eigenvalues i) - (k : ℝ) := by
            rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul, mul_one]
        _ = (dppGramMatrix y).trace - (k : ℝ) := by
            have htr : ∑ i : Fin k, hpsd.1.eigenvalues i = (dppGramMatrix y).trace :=
              sum_eigenvalues_eq_trace hpsd.1
            rw [htr]
        _ = 0 := by
            have htr : (dppGramMatrix y).trace = (k : ℝ) := by
              simp [Matrix.trace, Matrix.diag, hunit]
            rw [htr, sub_self]
    have hexp := Real.exp_le_exp.mpr hlog_le
    rwa [Real.exp_log hdet_pos, Real.exp_zero] at hexp

private lemma det_dppQualityKernel_univ_orderEmb {n d : ℕ} (q : Fin n → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    (dppQualityKernel (fun i : Fin (Finset.univ : Finset (Fin n)).card ↦
        q ((Finset.univ : Finset (Fin n)).orderEmbOfFin rfl i))
      (fun i : Fin (Finset.univ : Finset (Fin n)).card ↦
        x ((Finset.univ : Finset (Fin n)).orderEmbOfFin rfl i))).det =
      (dppQualityKernel q x).det := by
  let eEmb := (Finset.univ : Finset (Fin n)).orderEmbOfFin rfl
  have hbij : Function.Bijective eEmb := by
    have hcard : Fintype.card (Fin (Finset.univ : Finset (Fin n)).card) = Fintype.card (Fin n) := by
      simp
    exact (Fintype.bijective_iff_injective_and_card eEmb).mpr ⟨eEmb.injective, hcard⟩
  let e : Fin (Finset.univ : Finset (Fin n)).card ≃ Fin n := Equiv.ofBijective eEmb hbij
  have hsub : dppQualityKernel (fun i ↦ q (eEmb i)) (fun i ↦ x (eEmb i)) =
      (dppQualityKernel q x).submatrix e e := by
    ext i j
    rw [dppQualityKernel_apply, Matrix.submatrix_apply, dppQualityKernel_apply]
    simp only [e, Equiv.ofBijective_apply]
  rw [hsub, Matrix.det_submatrix_equiv_self]

private lemma isDPPMAPOptimal_univ_of_quality_dom {n d : ℕ} [NeZero n]
    {q : Fin n → ℝ} {x : Fin n → EuclideanSpace ℝ (Fin d)}
    (hunit : ∀ i, ‖x i‖ = 1) (hq_pos : ∀ i, 0 < q i) (hq_ge : ∀ i, 1 ≤ q i)
    (hdet_pos : 0 < (dppGramMatrix x).det)
    (hdom : ∀ i, -Real.log (dppGramMatrix x).det ≤ 2 * Real.log (q i)) :
    IsDPPMAPOptimal q x Finset.univ := by
  refine ⟨Finset.univ_nonempty, fun T _ ↦ ?_⟩
  rw [det_dppQualityKernel_univ_orderEmb]
  by_cases hTu : T = Finset.univ
  · subst hTu; rw [det_dppQualityKernel_univ_orderEmb]
  · have hex : ∃ i₀ : Fin n, i₀ ∉ T := by
      by_contra hall; push Not at hall
      exact hTu (Finset.eq_univ_of_forall hall)
    rcases hex with ⟨i₀, hi₀⟩
    let eT := T.orderEmbOfFin rfl
    let qT : Fin T.card → ℝ := fun i ↦ q (eT i)
    let xT : Fin T.card → EuclideanSpace ℝ (Fin d) := fun i ↦ x (eT i)
    have hlog_nn : ∀ j : Fin n, 0 ≤ Real.log (q j) := fun j ↦ Real.log_nonneg (hq_ge j)
    have hsumT : ∑ i : Fin T.card, Real.log (qT i) = ∑ j ∈ T, Real.log (q j) := by
      refine Finset.sum_bij (fun i _ ↦ eT i) (fun i _ ↦ Finset.orderEmbOfFin_mem T rfl i)
        (fun i₁ _ i₂ _ h ↦ eT.injective h) ?_ (fun _ _ ↦ rfl)
      intro j hj
      have hmem : j ∈ Set.range eT := by rwa [Finset.range_orderEmbOfFin T rfl]
      rcases hmem with ⟨i, rfl⟩
      exact ⟨i, Finset.mem_univ i, rfl⟩
    have hsum_ge : ∑ j ∈ T, Real.log (q j) + Real.log (q i₀) ≤ ∑ j : Fin n, Real.log (q j) := by
      have hsub : insert i₀ T ⊆ Finset.univ := Finset.subset_univ _
      have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ ↦ hlog_nn j
      rw [Finset.sum_insert hi₀] at hle
      linarith
    have huniv_log : Real.log (dppQualityKernel q x).det =
        2 * ∑ j : Fin n, Real.log (q j) + Real.log (dppGramMatrix x).det :=
      log_det_dppQualityKernel q x hq_pos hdet_pos.ne'
    by_cases hGT : (dppGramMatrix xT).det = 0
    · have hLT : (dppQualityKernel qT xT).det = 0 := by
        rw [det_dppQualityKernel, hGT, mul_zero]
      rw [hLT, Real.log_zero, huniv_log]
      have hsumT_nn : 0 ≤ ∑ j ∈ T, Real.log (q j) := Finset.sum_nonneg fun j _ ↦ hlog_nn j
      linarith [hdom i₀]
    · have hGT_pos : 0 < (dppGramMatrix xT).det := by
        have hpsd := dppGramMatrix_posSemidef xT
        have hnn : 0 ≤ (dppGramMatrix xT).det := by
          rw [hpsd.1.det_eq_prod_eigenvalues]
          exact Finset.prod_nonneg fun i _ ↦ hpsd.eigenvalues_nonneg i
        exact lt_of_le_of_ne hnn (Ne.symm hGT)
      have hGT_le : (dppGramMatrix xT).det ≤ 1 :=
        det_dppGramMatrix_le_one_of_unit fun i ↦ hunit (eT i)
      have hlogGT : Real.log (dppGramMatrix xT).det ≤ 0 :=
        Real.log_nonpos hGT_pos.le hGT_le
      rw [log_det_dppQualityKernel qT xT (fun i ↦ hq_pos (eT i)) hGT, hsumT, huniv_log]
      linarith [hdom i₀]

/-!
### Refutation #1: Theorem 3(iv) — Non-Monotonicity of Bare Gram Log-Det in $|S|$
-/

/-- Concrete counterexample to the claim that $h(|S|, c)$ is strictly increasing in $|S|$ for
$c \in [0, 1)$: at $c = 1/2$, $h(2, 1/2) = \log(3/4) < 0 = h(1, 1/2)$
(Section 9, Theorem 3(iv), lines 348 and 361–363). -/
theorem dppIsoLogDet_one_half_two_lt_one :
    dppIsoLogDet 2 (1 / 2) < dppIsoLogDet 1 (1 / 2) :=
  dppIsoLogDet_strictAnti_size le_rfl (by omega) (by norm_num) (by norm_num)

/-- **Case-2 Refutation of Theorem 3(iv) ($|S|$-monotonicity of $h$)**: no function
$h : \mathbb{N} \to \mathbb{R} \to \mathbb{R}$ matching $\log \det G^{\mathrm{iso}}_m(c)$ for all
$m \ge 1$ and $c \in [0, 1)$ can be strictly increasing in $m$ on $c \in [0, 1)$ (in fact, it is
constant at $c = 0$ and strictly decreasing in $m$ for every $c \in (0, 1)$). -/
theorem refute_dppBreadth_part_iv_mono :
    ¬ ∃ h : ℕ → ℝ → ℝ,
      (∀ (m : ℕ) [NeZero m] (c : ℝ), 0 ≤ c → c < 1 →
        h m c = Real.log (equicorrGram m c).det) ∧
      (∀ c : ℝ, 0 ≤ c → c < 1 →
        ∀ m₁ m₂ : ℕ, 1 ≤ m₁ → m₁ < m₂ → h m₁ c < h m₂ c) := by
  rintro ⟨h, hmatch, hmono⟩
  have h1 : h 1 (1 / 2) = dppIsoLogDet 1 (1 / 2) := by
    rw [hmatch 1 (1 / 2) (by norm_num) (by norm_num),
      log_det_equicorrGram_eq_dppIsoLogDet (by norm_num) (by norm_num)]
  have h2 : h 2 (1 / 2) = dppIsoLogDet 2 (1 / 2) := by
    rw [hmatch 2 (1 / 2) (by norm_num) (by norm_num),
      log_det_equicorrGram_eq_dppIsoLogDet (by norm_num) (by norm_num)]
  have hlt := hmono (1 / 2) (by norm_num) (by norm_num) 1 2 le_rfl (by omega)
  linarith [dppIsoLogDet_one_half_two_lt_one]

/-!
### Refutation #2: Theorem 3(iv) — Failure of Multiplicative $O(\varepsilon)$ Error at $c = 0$
-/

/-- Perturbed 2-vector unit cloud in $\mathbb{R}^2$ with inner product $\varepsilon \in (0, 1)$:
$x_0 = (1, 0)$ and $x_1 = (\varepsilon, \sqrt{1 - \varepsilon^2})$. -/
def perturbedTwoCloud (ε : ℝ) : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
  ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![ε, Real.sqrt (1 - ε ^ 2)]]

/-- Definitional expansion of `perturbedTwoCloud`. -/
theorem perturbedTwoCloud_def (ε : ℝ) :
    perturbedTwoCloud ε = ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![ε, Real.sqrt (1 - ε ^ 2)]] := by
  rfl

/-- **Case-2 Refutation of Theorem 3(iv) (multiplicative $O(\varepsilon)$ error at $c = 0$)**:
for every constant $C \in \mathbb{R}$ and every $\varepsilon \in (0, 1)$, there exists a 2-vector
unit cloud in $\mathbb{R}^2$ satisfying $|\langle x_i, x_j \rangle - 0| \le \varepsilon$ ($i \neq
j$)
and $\det G_S > 0$, yet $\log \det G_S = \log(1 - \varepsilon^2) < 0$ while $h(2, 0) = 0$, so
$C \varepsilon |h(2, 0)| < |\log \det G_S - h(2, 0)|$. -/
theorem refute_dppBreadth_part_iv_multError :
    ∀ (C ε : ℝ), 0 < ε → ε < 1 →
      ∃ x : Fin 2 → EuclideanSpace ℝ (Fin 2),
        (∀ i, ‖x i‖ = 1) ∧
        (∀ i j, i ≠ j → |inner ℝ (x i) (x j) - 0| ≤ ε) ∧
        0 < (dppGramMatrix x).det ∧
        Real.log (dppGramMatrix x).det = Real.log (1 - ε ^ 2) ∧
        C * ε * |dppIsoLogDet 2 0| <
          |Real.log (dppGramMatrix x).det - dppIsoLogDet 2 0| := by
  intro C ε hε0 hε1
  have h1m_pos : 0 < 1 - ε ^ 2 := by nlinarith
  have h01 : inner ℝ (perturbedTwoCloud ε 0) (perturbedTwoCloud ε 1) = ε := by
    rw [perturbedTwoCloud_def]
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  have hdet : (dppGramMatrix (perturbedTwoCloud ε)).det = 1 - ε ^ 2 := by
    rw [Matrix.det_fin_two]
    simp only [dppGramMatrix_apply, perturbedTwoCloud_def, Matrix.cons_val_zero,
      Matrix.cons_val_one, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
      star_trivial, mul_zero, zero_mul, add_zero, one_mul, mul_one]
    have hsq : Real.sqrt (1 - ε ^ 2) * Real.sqrt (1 - ε ^ 2) = 1 - ε ^ 2 :=
      Real.mul_self_sqrt h1m_pos.le
    nlinarith
  refine ⟨perturbedTwoCloud ε, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · simp [perturbedTwoCloud_def, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    · simp only [Fin.mk_one, perturbedTwoCloud_def, Matrix.cons_val_one, Matrix.cons_val_zero,
        EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
      rw [Real.sq_sqrt h1m_pos.le]
      norm_num
  · intro i j hij
    fin_cases i <;> fin_cases j
    · exact False.elim (hij rfl)
    · simp [h01, abs_of_pos hε0]
    · simp [real_inner_comm, h01, abs_of_pos hε0]
    · exact False.elim (hij rfl)
  · linarith
  · rw [hdet]
  · rw [hdet, dppIsoLogDet_zero, abs_zero, mul_zero, sub_zero]
    have hlog_neg : Real.log (1 - ε ^ 2) < 0 := Real.log_neg h1m_pos (by nlinarith)
    exact abs_pos.mpr hlog_neg.ne

/-!
### Refutation #3: Corollary 4 — Failure of Monotonic Recovery of Breadth & Non-Vacuity Witness
-/

/-- Common neutral baseline mean $\mu_0 = (-10, 0, 0) \in \mathbb{R}^3$ used to witness all
standing hypotheses of Theorem 3 and Corollary 4 with identity precision $P = I_3$. -/
def dppBaselineMu0 : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![-10, 0, 0]

/-- Definitional expansion of `dppBaselineMu0`. -/
theorem dppBaselineMu0_def :
    dppBaselineMu0 = WithLp.toLp 2 ![-10, 0, 0] := by
  rfl

/-- Concrete Cloud A ($m = 2, c = 0, \varepsilon = 0$): orthonormal pair
$x_0 = (1, 0, 0)$, $x_1 = (0, 1, 0)$ in $\mathbb{R}^3$. -/
def dppCloudA : Fin 2 → EuclideanSpace ℝ (Fin 3) :=
  ![WithLp.toLp 2 ![1, 0, 0], WithLp.toLp 2 ![0, 1, 0]]

/-- Definitional expansion of `dppCloudA`. -/
theorem dppCloudA_def :
    dppCloudA = ![WithLp.toLp 2 ![1, 0, 0], WithLp.toLp 2 ![0, 1, 0]] := by
  rfl

/-- Concrete Cloud B ($m = 3, c = 2912/9801, \varepsilon = 0$): equicorrelated unit triple
in $\mathbb{R}^3$ with coordinates permutations of $(97/99, 14/99, 14/99)$. -/
def dppCloudB : Fin 3 → EuclideanSpace ℝ (Fin 3) :=
  ![WithLp.toLp 2 ![97 / 99, 14 / 99, 14 / 99],
    WithLp.toLp 2 ![14 / 99, 97 / 99, 14 / 99],
    WithLp.toLp 2 ![14 / 99, 14 / 99, 97 / 99]]

/-- Definitional expansion of `dppCloudB`. -/
theorem dppCloudB_def :
    dppCloudB =
      ![WithLp.toLp 2 ![97 / 99, 14 / 99, 14 / 99],
        WithLp.toLp 2 ![14 / 99, 97 / 99, 14 / 99],
        WithLp.toLp 2 ![14 / 99, 14 / 99, 97 / 99]] := by
  rfl

/-- Concrete Cloud C ($m = 2, c = 3/5, \varepsilon = 0$): unit pair
$x_0 = (1, 0, 0)$, $x_1 = (3/5, 4/5, 0)$ in $\mathbb{R}^3$. -/
def dppCloudC : Fin 2 → EuclideanSpace ℝ (Fin 3) :=
  ![WithLp.toLp 2 ![1, 0, 0], WithLp.toLp 2 ![3 / 5, 4 / 5, 0]]

/-- Definitional expansion of `dppCloudC`. -/
theorem dppCloudC_def :
    dppCloudC = ![WithLp.toLp 2 ![1, 0, 0], WithLp.toLp 2 ![3 / 5, 4 / 5, 0]] := by
  rfl

/-- Genuine line-324 quality weights $q_i = \exp(\|x_i - \mu_0\|_M / \sigma)$ for a segment cloud
in $\mathbb{R}^3$ relative to baseline `dppBaselineMu0` and identity precision $P = I_3$. -/
def dppQualityOfCloud {m : ℕ} (x : Fin m → EuclideanSpace ℝ (Fin 3)) (i : Fin m) : ℝ :=
  dppQuality (x i) dppBaselineMu0 1 (dppMahalanobisStd x dppBaselineMu0 1)

/-- Definitional expansion of `dppQualityOfCloud`. -/
theorem dppQualityOfCloud_def {m : ℕ} (x : Fin m → EuclideanSpace ℝ (Fin 3)) (i : Fin m) :
    dppQualityOfCloud x i =
      dppQuality (x i) dppBaselineMu0 1 (dppMahalanobisStd x dppBaselineMu0 1) := by
  rfl

private lemma dppQualityOfCloud_pos {m : ℕ} (x : Fin m → EuclideanSpace ℝ (Fin 3)) (i : Fin m) :
    0 < dppQualityOfCloud x i := by
  rw [dppQualityOfCloud_def]; exact dppQuality_pos _ _ _ _

private lemma norm_dppBaselineMu0 : ‖dppBaselineMu0‖ = 10 := by
  rw [dppBaselineMu0_def, EuclideanSpace.norm_eq, Fin.sum_univ_three]
  norm_num
  rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

private lemma mahalanobisShift_unit_mem_Icc {u : EuclideanSpace ℝ (Fin 3)} (hu : ‖u‖ = 1) :
    9 ≤ mahalanobisShift u dppBaselineMu0 1 ∧ mahalanobisShift u dppBaselineMu0 1 ≤ 11 := by
  rw [mahalanobisShift_one]
  have hlo : ‖dppBaselineMu0‖ - ‖u‖ ≤ ‖u - dppBaselineMu0‖ := by
    have h := norm_sub_norm_le dppBaselineMu0 u
    rwa [norm_sub_rev] at h
  have hhi : ‖u - dppBaselineMu0‖ ≤ ‖u‖ + ‖dppBaselineMu0‖ := norm_sub_le u dppBaselineMu0
  rw [hu, norm_dppBaselineMu0] at hlo hhi
  exact ⟨by linarith, by linarith⟩

private lemma isDPPMAPOptimal_of_unit_cloud {m : ℕ} [NeZero m]
    {x : Fin m → EuclideanSpace ℝ (Fin 3)}
    (hunit : ∀ i, ‖x i‖ = 1) (hσ_pos : 0 < dppMahalanobisStd x dppBaselineMu0 1)
    (hdet_ge : (1 / 2 : ℝ) ≤ (dppGramMatrix x).det) :
    IsDPPMAPOptimal (dppQualityOfCloud x) x Finset.univ := by
  have hσ_le : dppMahalanobisStd x dppBaselineMu0 1 ≤ 2 := by
    have h := dppMahalanobisStd_le_of_mem_Icc (x := x) (μ₀ := dppBaselineMu0) (P := 1)
      (a := 9) (b := 11) (by norm_num) (fun j ↦ mahalanobisShift_unit_mem_Icc (hunit j))
    linarith
  have hdet_pos : 0 < (dppGramMatrix x).det := lt_of_lt_of_le (by norm_num) hdet_ge
  have hlog_half : -(1 : ℝ) ≤ Real.log (1 / 2) := by
    rw [one_div, Real.log_inv, neg_le_neg_iff]
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hlog2 := Real.log_le_log (by norm_num) h2
    rwa [Real.log_exp] at hlog2
  have hlog_det : -(1 : ℝ) ≤ Real.log (dppGramMatrix x).det :=
    hlog_half.trans (Real.log_le_log (by norm_num) hdet_ge)
  refine isDPPMAPOptimal_univ_of_quality_dom hunit
    (dppQualityOfCloud_pos x) (fun i ↦ ?_) hdet_pos (fun i ↦ ?_)
  · rw [dppQualityOfCloud_def, dppQuality_def, Real.one_le_exp_iff]
    exact div_nonneg (mahalanobisShift_nonneg _ _ _) hσ_pos.le
  · rw [dppQualityOfCloud_def, log_dppQuality]
    have h9 : (9 : ℝ) ≤ mahalanobisShift (x i) dppBaselineMu0 1 :=
      (mahalanobisShift_unit_mem_Icc (hunit i)).1
    have hdiv : (9 : ℝ) / 2 ≤ mahalanobisShift (x i) dppBaselineMu0 1 /
        dppMahalanobisStd x dppBaselineMu0 1 :=
      div_le_div₀ (by linarith) h9 hσ_pos hσ_le
    linarith

private lemma dppCloudA_unit : ∀ i, ‖dppCloudA i‖ = 1 := by
  intro i; fin_cases i <;>
    simp [dppCloudA_def, EuclideanSpace.norm_eq, Fin.sum_univ_three]

private lemma dppCloudA_inner : ∀ i j, i ≠ j → inner ℝ (dppCloudA i) (dppCloudA j) = 0 := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · simp [dppCloudA_def, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
  · simp [dppCloudA_def, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
  · exact False.elim (hij rfl)

private lemma dppCloudA_gram : dppGramMatrix dppCloudA = equicorrGram 2 0 := by
  ext i j
  rw [dppGramMatrix_apply, equicorrGram_apply]
  split_ifs with hij
  · subst hij; rw [real_inner_self_eq_norm_sq, dppCloudA_unit i, one_pow]
  · exact dppCloudA_inner i j hij

private lemma dppCloudA_std_pos : 0 < dppMahalanobisStd dppCloudA dppBaselineMu0 1 := by
  refine dppMahalanobisStd_pos_of_ne (i := 0) (j := 1) ?_
  intro heq
  have hsq : ‖dppCloudA 0 - dppBaselineMu0‖ ^ 2 = ‖dppCloudA 1 - dppBaselineMu0‖ ^ 2 := by
    rw [← mahalanobisShift_one, ← mahalanobisShift_one, heq]
  have h0 : ‖dppCloudA 0 - dppBaselineMu0‖ ^ 2 = 121 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp [dppCloudA_def, dppBaselineMu0_def]; norm_num
  have h1 : ‖dppCloudA 1 - dppBaselineMu0‖ ^ 2 = 101 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp [dppCloudA_def, dppBaselineMu0_def]; norm_num
  linarith

private lemma dppCloudB_unit : ∀ i, ‖dppCloudB i‖ = 1 := by
  intro i; fin_cases i <;>
    (simp [dppCloudB_def, EuclideanSpace.norm_eq, Fin.sum_univ_three]; norm_num)

private lemma dppCloudB_inner :
    ∀ i j, i ≠ j → inner ℝ (dppCloudB i) (dppCloudB j) = 2912 / 9801 := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · simp [dppCloudB_def, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
    norm_num
  · simp [dppCloudB_def, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
    norm_num
  · simp [dppCloudB_def, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
    norm_num
  · exact False.elim (hij rfl)
  · simp [dppCloudB_def, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
    norm_num
  · simp [dppCloudB_def, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
    norm_num
  · simp [dppCloudB_def, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
    norm_num
  · exact False.elim (hij rfl)

private lemma dppCloudB_gram : dppGramMatrix dppCloudB = equicorrGram 3 (2912 / 9801) := by
  ext i j
  rw [dppGramMatrix_apply, equicorrGram_apply]
  split_ifs with hij
  · subst hij; rw [real_inner_self_eq_norm_sq, dppCloudB_unit i, one_pow]
  · exact dppCloudB_inner i j hij

private lemma dppCloudB_std_pos : 0 < dppMahalanobisStd dppCloudB dppBaselineMu0 1 := by
  refine dppMahalanobisStd_pos_of_ne (i := 0) (j := 1) ?_
  intro heq
  have hsq : ‖dppCloudB 0 - dppBaselineMu0‖ ^ 2 = ‖dppCloudB 1 - dppBaselineMu0‖ ^ 2 := by
    rw [← mahalanobisShift_one, ← mahalanobisShift_one, heq]
  have h0 : ‖dppCloudB 0 - dppBaselineMu0‖ ^ 2 = 11939 / 99 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp [dppCloudB_def, dppBaselineMu0_def]; norm_num
  have h1 : ‖dppCloudB 1 - dppBaselineMu0‖ ^ 2 = 10279 / 99 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp [dppCloudB_def, dppBaselineMu0_def]; norm_num
  linarith

private lemma dppCloudC_unit : ∀ i, ‖dppCloudC i‖ = 1 := by
  intro i
  fin_cases i
  · simp [dppCloudC_def, EuclideanSpace.norm_eq, Fin.sum_univ_three]
  · simp [dppCloudC_def, EuclideanSpace.norm_eq, Fin.sum_univ_three]; norm_num

private lemma dppCloudC_inner : ∀ i j, i ≠ j → inner ℝ (dppCloudC i) (dppCloudC j) = 3 / 5 := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · simp [dppCloudC_def, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
  · simp [dppCloudC_def, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
  · exact False.elim (hij rfl)

private lemma dppCloudC_gram : dppGramMatrix dppCloudC = equicorrGram 2 (3 / 5) := by
  ext i j
  rw [dppGramMatrix_apply, equicorrGram_apply]
  split_ifs with hij
  · subst hij; rw [real_inner_self_eq_norm_sq, dppCloudC_unit i, one_pow]
  · exact dppCloudC_inner i j hij

private lemma dppCloudC_std_pos : 0 < dppMahalanobisStd dppCloudC dppBaselineMu0 1 := by
  refine dppMahalanobisStd_pos_of_ne (i := 0) (j := 1) ?_
  intro heq
  have hsq : ‖dppCloudC 0 - dppBaselineMu0‖ ^ 2 = ‖dppCloudC 1 - dppBaselineMu0‖ ^ 2 := by
    rw [← mahalanobisShift_one, ← mahalanobisShift_one, heq]
  have h0 : ‖dppCloudC 0 - dppBaselineMu0‖ ^ 2 = 121 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp [dppCloudC_def, dppBaselineMu0_def]; norm_num
  have h1 : ‖dppCloudC 1 - dppBaselineMu0‖ ^ 2 = 113 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp [dppCloudC_def, dppBaselineMu0_def]; norm_num
  linarith

private lemma dppCloudA_nonneg_inner : ∀ i j, 0 ≤ inner ℝ (dppCloudA i) (dppCloudA j) := by
  intro i j
  by_cases hij : i = j
  · subst hij; rw [real_inner_self_eq_norm_sq, dppCloudA_unit i]; norm_num
  · rw [dppCloudA_inner i j hij]

private lemma dppCloudB_nonneg_inner : ∀ i j, 0 ≤ inner ℝ (dppCloudB i) (dppCloudB j) := by
  intro i j
  by_cases hij : i = j
  · subst hij; rw [real_inner_self_eq_norm_sq, dppCloudB_unit i]; norm_num
  · rw [dppCloudB_inner i j hij]; norm_num

private lemma dppCloudC_nonneg_inner : ∀ i j, 0 ≤ inner ℝ (dppCloudC i) (dppCloudC j) := by
  intro i j
  by_cases hij : i = j
  · subst hij; rw [real_inner_self_eq_norm_sq, dppCloudC_unit i]; norm_num
  · rw [dppCloudC_inner i j hij]; norm_num

private lemma dppCloudA_optimal :
    IsDPPMAPOptimal (dppQualityOfCloud dppCloudA) dppCloudA Finset.univ := by
  refine isDPPMAPOptimal_of_unit_cloud dppCloudA_unit dppCloudA_std_pos ?_
  rw [dppCloudA_gram, det_equicorrGram]; norm_num

private lemma dppCloudB_optimal :
    IsDPPMAPOptimal (dppQualityOfCloud dppCloudB) dppCloudB Finset.univ := by
  refine isDPPMAPOptimal_of_unit_cloud dppCloudB_unit dppCloudB_std_pos ?_
  rw [dppCloudB_gram, det_equicorrGram]; norm_num

private lemma dppCloudC_optimal :
    IsDPPMAPOptimal (dppQualityOfCloud dppCloudC) dppCloudC Finset.univ := by
  refine isDPPMAPOptimal_of_unit_cloud dppCloudC_unit dppCloudC_std_pos ?_
  rw [dppCloudC_gram, det_equicorrGram]; norm_num

private lemma dppCloudA_breadth_bounds :
    (58 / 100 : ℝ) < dppGramBreadth dppCloudA ∧ dppGramBreadth dppCloudA < 59 / 100 := by
  have hB : dppGramBreadth dppCloudA = 2 * (1 - Real.sqrt (1 / 2)) := by
    rw [dppGramBreadth_of_equicorr le_rfl dppCloudA_unit dppCloudA_inner,
      dppIsoBreadth_def, isoEffectiveRank_zero, isoRadialSpread_def]
    norm_num
  have hsqrt_lo : (705 / 1000 : ℝ) < Real.sqrt (1 / 2) := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hsqrt_hi : Real.sqrt (1 / 2) < 71 / 100 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  rw [hB]
  exact ⟨by linarith, by linarith⟩

private lemma dppCloudB_breadth_gt : (66 / 100 : ℝ) < dppGramBreadth dppCloudB := by
  have hkl := card_sub_matrixEffectiveRank_dppGramMatrix_le (c := 2912 / 9801) (ε := 0)
    (by norm_num) dppCloudB_unit (fun i j hij ↦ by rw [dppCloudB_inner i j hij, sub_self, abs_zero])
  have hDeff : (247 / 100 : ℝ) <
      matrixEffectiveRank (dppGramMatrix dppCloudB) (isSymm_dppGramMatrix dppCloudB) := by
    have h2 : (3 : ℝ) -
        matrixEffectiveRank (dppGramMatrix dppCloudB) (isSymm_dppGramMatrix dppCloudB) ≤
          (3 : ℝ) * ((3 : ℝ) - 1) * (2912 / 9801 + 0) ^ 2 := by
      simpa using hkl.2
    linarith [show (3 : ℝ) * ((3 : ℝ) - 1) * (2912 / 9801 + 0) ^ 2 < 53 / 100 by norm_num]
  have hR_eq : radialCosineSpread dppCloudB = 1 - Real.sqrt (15625 / 29403) := by
    rw [radialCosineSpread_of_equicorr dppCloudB_unit dppCloudB_inner, isoRadialSpread_def]
    congr 2; norm_num
  have hsqrt_hi : Real.sqrt (15625 / 29403) < 73 / 100 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hR : (27 / 100 : ℝ) < radialCosineSpread dppCloudB := by linarith
  rw [dppGramBreadth_def]
  nlinarith

private lemma dppCloudC_breadth_lt : dppGramBreadth dppCloudC < 22 / 100 := by
  have hB : dppGramBreadth dppCloudC = dppIsoBreadth 2 (3 / 5) :=
    dppGramBreadth_of_equicorr (by norm_num) dppCloudC_unit dppCloudC_inner
  have hDeff_le : isoEffectiveRank 2 (3 / 5) ≤ 2 := by
    simpa using isoEffectiveRank_le_card (m := 2) (c := 3 / 5) (by norm_num) (by norm_num)
  have hDeff_nn : 0 ≤ isoEffectiveRank 2 (3 / 5) := by
    linarith [one_le_isoEffectiveRank (m := 2) (c := 3 / 5) (by norm_num) (by norm_num)]
  have hR_eq : isoRadialSpread 2 (3 / 5) = 1 - Real.sqrt (4 / 5) := by
    rw [isoRadialSpread_def]; congr 2; norm_num
  have hsqrt_lo : (89 / 100 : ℝ) < Real.sqrt (4 / 5) := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hR_nn : 0 ≤ isoRadialSpread 2 (3 / 5) := isoRadialSpread_nonneg (m := 2) (by norm_num)
  rw [hB, dppIsoBreadth_def]
  nlinarith

/-- Standing-hypothesis non-vacuity witness for Theorem 3 and Corollary 4: confirms that all
standing hypotheses (unit norms, exact isotropy $\varepsilon = 0$ with $c \in [0, 1)$, nonnegative
pairwise cosines so `dppTruncatedKernel = dppQualityKernel`, strictly positive empirical
Mahalanobis std $\sigma > 0$, strictly positive line-324 qualities $q_i > 0$, positive Gram
determinant, and $S^* = \mathrm{univ}$ DPP-MAP optimality) hold simultaneously on concrete clouds
`dppCloudA`, `dppCloudB`, and `dppCloudC` in $\mathbb{R}^3$. -/
theorem dppVariational_nonvacuity_witness :
    ((∀ i, ‖dppCloudA i‖ = 1) ∧
      (∀ i j, i ≠ j → inner ℝ (dppCloudA i) (dppCloudA j) = 0) ∧
      0 < dppMahalanobisStd dppCloudA dppBaselineMu0 1 ∧
      (∀ i, 0 < dppQualityOfCloud dppCloudA i) ∧
      dppTruncatedKernel (dppQualityOfCloud dppCloudA) dppCloudA =
        dppQualityKernel (dppQualityOfCloud dppCloudA) dppCloudA ∧
      0 < (dppGramMatrix dppCloudA).det ∧
      IsDPPMAPOptimal (dppQualityOfCloud dppCloudA) dppCloudA Finset.univ) ∧
    ((∀ i, ‖dppCloudB i‖ = 1) ∧
      (∀ i j, i ≠ j → inner ℝ (dppCloudB i) (dppCloudB j) = 2912 / 9801) ∧
      0 < dppMahalanobisStd dppCloudB dppBaselineMu0 1 ∧
      (∀ i, 0 < dppQualityOfCloud dppCloudB i) ∧
      dppTruncatedKernel (dppQualityOfCloud dppCloudB) dppCloudB =
        dppQualityKernel (dppQualityOfCloud dppCloudB) dppCloudB ∧
      0 < (dppGramMatrix dppCloudB).det ∧
      IsDPPMAPOptimal (dppQualityOfCloud dppCloudB) dppCloudB Finset.univ) ∧
    ((∀ i, ‖dppCloudC i‖ = 1) ∧
      (∀ i j, i ≠ j → inner ℝ (dppCloudC i) (dppCloudC j) = 3 / 5) ∧
      0 < dppMahalanobisStd dppCloudC dppBaselineMu0 1 ∧
      (∀ i, 0 < dppQualityOfCloud dppCloudC i) ∧
      dppTruncatedKernel (dppQualityOfCloud dppCloudC) dppCloudC =
        dppQualityKernel (dppQualityOfCloud dppCloudC) dppCloudC ∧
      0 < (dppGramMatrix dppCloudC).det ∧
      IsDPPMAPOptimal (dppQualityOfCloud dppCloudC) dppCloudC Finset.univ) := by
  refine ⟨⟨dppCloudA_unit, dppCloudA_inner, dppCloudA_std_pos,
      dppQualityOfCloud_pos dppCloudA,
      dppTruncatedKernel_eq_dppQualityKernel_of_nonneg _ _ dppCloudA_nonneg_inner,
      by rw [dppCloudA_gram, det_equicorrGram]; norm_num, dppCloudA_optimal⟩,
    ⟨dppCloudB_unit, dppCloudB_inner, dppCloudB_std_pos,
      dppQualityOfCloud_pos dppCloudB,
      dppTruncatedKernel_eq_dppQualityKernel_of_nonneg _ _ dppCloudB_nonneg_inner,
      by rw [dppCloudB_gram, det_equicorrGram]; norm_num, dppCloudB_optimal⟩,
    ⟨dppCloudC_unit, dppCloudC_inner, dppCloudC_std_pos,
      dppQualityOfCloud_pos dppCloudC,
      dppTruncatedKernel_eq_dppQualityKernel_of_nonneg _ _ dppCloudC_nonneg_inner,
      by rw [dppCloudC_gram, det_equicorrGram]; norm_num, dppCloudC_optimal⟩⟩

/-- **Case-2 Refutation of Corollary 4 (`\label{cor:dpp}`, monotonic recovery of breadth)**:
on the three exact-isotropy ($\varepsilon = 0$) DPP-MAP optimal clouds `dppCloudA`, `dppCloudB`,
and `dppCloudC` with genuine line-324 qualities,
- $V(B) < V(A)$ while $B_S(A) < B_S(B)$, ruling out every monotone (non-decreasing) function
  $f : \mathbb{R} \to \mathbb{R}$ recovering $B_S$ from $V$,
- $V(C) < V(A)$ while $B_S(C) < B_S(A)$, ruling out every antitone (non-increasing) function
  $f : \mathbb{R} \to \mathbb{R}$ recovering $B_S$ from $V$, and
- even allowing a uniform approximation tolerance $\delta = 1/50$, no monotone or antitone function
  $f : \mathbb{R} \to \mathbb{R}$ satisfies $|f(V(X)) - B_S(X)| \le 1/50$ across $\{A, B, C\}$. -/
theorem refute_cor_dpp_monotonic_recovery :
    let vA := dppLogVolume (dppQualityOfCloud dppCloudA) dppCloudA
    let vB := dppLogVolume (dppQualityOfCloud dppCloudB) dppCloudB
    let vC := dppLogVolume (dppQualityOfCloud dppCloudC) dppCloudC
    let bA := dppGramBreadth dppCloudA
    let bB := dppGramBreadth dppCloudB
    let bC := dppGramBreadth dppCloudC
    vB < vA ∧ bA < bB ∧
    vC < vA ∧ bC < bA ∧
    (¬ ∃ f : ℝ → ℝ, Monotone f ∧ f vA = bA ∧ f vB = bB) ∧
    (¬ ∃ f : ℝ → ℝ, Antitone f ∧ f vA = bA ∧ f vC = bC) ∧
    (¬ ∃ f : ℝ → ℝ, (Monotone f ∨ Antitone f) ∧
      |f vA - bA| ≤ 1 / 50 ∧ |f vB - bB| ≤ 1 / 50 ∧ |f vC - bC| ≤ 1 / 50) := by
  dsimp only
  have hvA : dppLogVolume (dppQualityOfCloud dppCloudA) dppCloudA = 0 := by
    rw [dppLogVolume_of_equicorr _ _ le_rfl zero_lt_one (dppQualityOfCloud_pos dppCloudA)
      dppCloudA_gram, dppIsoLogDet_zero]
  have hvB_lt : dppLogVolume (dppQualityOfCloud dppCloudB) dppCloudB <
      dppLogVolume (dppQualityOfCloud dppCloudA) dppCloudA := by
    rw [hvA, dppLogVolume_of_equicorr _ _ (by norm_num) (by norm_num)
      (dppQualityOfCloud_pos dppCloudB) dppCloudB_gram, ← dppIsoLogDet_zero 3]
    exact dppIsoLogDet_strictAnti_corr (by omega) le_rfl (by norm_num) (by norm_num)
  have hvC_lt : dppLogVolume (dppQualityOfCloud dppCloudC) dppCloudC <
      dppLogVolume (dppQualityOfCloud dppCloudA) dppCloudA := by
    rw [hvA, dppLogVolume_of_equicorr _ _ (by norm_num) (by norm_num)
      (dppQualityOfCloud_pos dppCloudC) dppCloudC_gram, ← dppIsoLogDet_zero 2]
    exact dppIsoLogDet_strictAnti_corr le_rfl le_rfl (by norm_num) (by norm_num)
  have hbA := dppCloudA_breadth_bounds
  have hbB := dppCloudB_breadth_gt
  have hbC := dppCloudC_breadth_lt
  refine ⟨hvB_lt, by linarith, hvC_lt, by linarith, ?_, ?_, ?_⟩
  · rintro ⟨f, hmono, hfA, hfB⟩
    have hle := hmono hvB_lt.le
    linarith
  · rintro ⟨f, hanti, hfA, hfC⟩
    have hle := hanti hvC_lt.le
    linarith
  · rintro ⟨f, hmono | hanti, hA, hB, hC⟩
    · have hle := hmono hvB_lt.le
      have hA' := (abs_le.mp hA).2
      have hB' := (abs_le.mp hB).1
      linarith
    · have hle := hanti hvC_lt.le
      have hA' := (abs_le.mp hA).1
      have hC' := (abs_le.mp hC).2
      linarith

end Papers.arxiv_2606_11222

end
