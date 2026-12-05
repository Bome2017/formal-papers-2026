module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aiswarya T, Srijanani Anurag Prasad,
   "Construction and Box-counting Dimension of the Edelstein Hidden Variable Fractal
   Interpolation Function", arXiv:2601.15658, https://arxiv.org/abs/2601.15658. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_15658.Preliminaries
public import Papers.arxiv_2601_15658.Setup

/-!
# Statement Discrepancies and Sharp Repairs for EHVFIF Smoothness and Box Dimension

Formalization of two statement discrepancies in Sections 4–5 of Aiswarya T and Srijanani Anurag
Prasad, *Construction and Box-counting Dimension of the Edelstein Hidden Variable Fractal
Interpolation Function* (`arXiv:2601.15658v1`), verified on concrete two-subinterval ($N = 2$)
Section 3 EHVFIF instances satisfying every standing and local assumption of the paper, together
with the corresponding sharp repaired formulations.

1. **Diagonal specialization in Equation (4.1) (, lines 184–187)**:
   Equation (4.1) states that for positive real numbers $K > 0$ and $\alpha > 0$,
   $|f_1(t) - f_1(t')| < K |t - t'|^\alpha$ for all $t, t' \in I$. Specializing to $t = t' \in I$
   evaluates to $0 < K \cdot 0^\alpha = 0$ (since $0^\alpha = 0$ in standard real arithmetic for
   every $\alpha > 0$). We refute the literal all-pairs strict inequality universally across all
   continuous paths on $[t_0, t_N]$ and specifically on a non-constant $N = 2$ Section 3 EHVFIF
   (`Papers.arxiv_2601_15658.ehvfifNonconstFixedPt`) whose matrix entries are all nonzero, whose
   vertical maps use the nonlinear non-Banach Edelstein contraction
   `Papers.arxiv_2601_15658.realEdelsteinMap`, and whose first component $f_1$ satisfies the
   repaired non-strict Hölder bound ($\le$) on all of $I \times I$ and the off-diagonal strict
   Hölder bound ($<$) for all $t \ne t'$ in $I$. We also prove the exact equivalence between the
   existential non-strict ($\le$) formulation and the existential off-diagonal strict ($<$)
   formulation for every $\alpha > 0$.

2. **Exponent bound $\alpha \le 1$ between Section 4 (, lines 184–187) and
   Section 5 (lines 190–193)**:
   Section 4 states only $K > 0$ and $\alpha > 0$ without recording $\alpha \le 1$, while Section 5
   asserts $\overline{\dim}_{\mathrm{B}}(G(f_1)) \le 2 - \alpha$ for the $\alpha$ of Section 4. On
   a concrete $N = 2$ Section 3 EHVFIF (`Papers.arxiv_2601_15658.ehvfifZeroFirstFixedPt`) over
   $I = [0, 2]$ with strict and nonvanishing column bounds, nonlinear non-Banach Edelstein
   contractions `Papers.arxiv_2601_15658.realEdelsteinMap`, compact forward-invariant vertical
   set $\overline{B}_1(0, 2)$, and non-constant hidden-variable data $w = (0, 1, 0)$, the unique
   Read–Bajraktarević fixed point $f \in C_d(I)$ is non-constant while $f_1 \equiv 0$ on
   $[0, 2]$: thus $K = 1 > 0$ and $\alpha = 2 > 0$ satisfy
   $|f_1(t) - f_1(t')| < K |t - t'|^\alpha$ for all $t \ne t'$ in $I$ (and $\le$ on $I \times I$),
   yet $\overline{\dim}_{\mathrm{B}}(G(f_1)) = 1 > 0 = 2 - \alpha$ under both
   `Papers.arxiv_2601_15658.meshUpperBoxDim` and `Metric.realUpperBoxDim`. Conversely,
   normalizing the Hölder exponent to $\alpha \in (0, 1]$ yields
   $\overline{\dim}_{\mathrm{B}}(G(g)) \le 2 - \alpha$ unconditionally on every compact interval
   $[a, b]$.

## Main declarations

- `Papers.arxiv_2601_15658.isBanachContraction_ehvfifRBOp_of_isStrictColumnBounded`,
  `Papers.arxiv_2601_15658.existsUnique_fixedPt_ehvfifRBOp_of_isStrictColumnBounded`,
  `Papers.arxiv_2601_15658.eq_of_ehvfifRBOp_fixedPt_of_isWeakColumnBounded`: Banach contractivity
  and unique fixed point of the Read–Bajraktarević operator on $C_e(I)$ (landing in $C_d(I)$)
  under strict column bounds, and unconditional fixed-point uniqueness under weak column bounds.
- `Papers.arxiv_2601_15658.ehvfifErrataNodes`, `Papers.arxiv_2601_15658.ehvfifZeroFirstData`,
  `Papers.arxiv_2601_15658.ehvfifTentData`, `Papers.arxiv_2601_15658.ehvfifConstEntry`,
  `Papers.arxiv_2601_15658.ehvfifNonlinearScale`, `Papers.arxiv_2601_15658.ehvfifConstRBOp`,
  `Papers.arxiv_2601_15658.ehvfifZeroFirstShiftP`,
  `Papers.arxiv_2601_15658.ehvfifZeroFirstShiftQ`,
  `Papers.arxiv_2601_15658.ehvfifZeroFirstRBOp`,
  `Papers.arxiv_2601_15658.ehvfifZeroFirstFixedPt`,
  `Papers.arxiv_2601_15658.ehvfifNonconstShiftP`,
  `Papers.arxiv_2601_15658.ehvfifNonconstShiftQ`,
  `Papers.arxiv_2601_15658.ehvfifNonconstRBOp`,
  `Papers.arxiv_2601_15658.ehvfifNonconstFixedPt`: concrete $N = 2$ Section 3 EHVFIF data,
  shifts, Read–Bajraktarević operators, and unique fixed points in $C_d([0, 2])$.
- `Papers.arxiv_2601_15658.not_forall_strict_holder_fst`,
  `Papers.arxiv_2601_15658.not_forall_strict_holder_ehvfifExtend_fst`,
  `Papers.arxiv_2601_15658.not_exists_strict_holder_ehvfifNonconstFixedPt`,
  `Papers.arxiv_2601_15658.exists_nonstrict_holder_iff_exists_offDiag_strict_holder`,
  `Papers.arxiv_2601_15658.nonstrict_holder_ehvfifNonconstFixedPt_fst`,
  `Papers.arxiv_2601_15658.offDiag_strict_holder_ehvfifNonconstFixedPt_fst`: refutation of
  all-pairs strict inequality in Equation (4.1) and verification of the sharp repaired
  formulations.
- `Papers.arxiv_2601_15658.one_le_meshUpperBoxDim_planarGraphVec_Icc`,
  `Papers.arxiv_2601_15658.not_meshUpperBoxDim_planarGraphVec_le_two_sub_of_one_lt`,
  `Papers.arxiv_2601_15658.ehvfifZeroFirstFixedPt_counterexample_boxDim_of_one_lt`,
  `Papers.arxiv_2601_15658.exists_holder_exponent_in_Ioc_zero_one`,
  `Papers.arxiv_2601_15658.meshUpperBoxDim_planarGraphVec_le_two_sub_of_nonstrict_holder_le_one`,
  `Papers.arxiv_2601_15658.realUpperBoxDim_graph_le_two_sub_of_nonstrict_holder_le_one`:
  refutation of $\overline{\dim}_{\mathrm{B}}(G(f_1)) \le 2 - \alpha$ for $\alpha > 1$ and proof
  of the sharp repaired $\alpha \in (0, 1]$ box-dimension upper bound.

## Source correspondence

- `main.tex` (`arXiv:2601.15658v1`):
  - Section `\ref{smoothness}`, , Eq. `\eqref{holderf_1}` (lines 183–188):
    `Papers.arxiv_2601_15658.not_forall_strict_holder_fst`,
    `Papers.arxiv_2601_15658.not_exists_strict_holder_ehvfifNonconstFixedPt`,
    `Papers.arxiv_2601_15658.exists_nonstrict_holder_iff_exists_offDiag_strict_holder`,
    `Papers.arxiv_2601_15658.nonstrict_holder_ehvfifNonconstFixedPt_fst`,
    `Papers.arxiv_2601_15658.offDiag_strict_holder_ehvfifNonconstFixedPt_fst`,
    `Papers.arxiv_2601_15658.exists_holder_exponent_in_Ioc_zero_one`.
  - Section `\ref{boxdimn}` (lines 190–193):
    `Papers.arxiv_2601_15658.one_le_meshUpperBoxDim_planarGraphVec_Icc`,
    `Papers.arxiv_2601_15658.not_meshUpperBoxDim_planarGraphVec_le_two_sub_of_one_lt`,
    `Papers.arxiv_2601_15658.ehvfifZeroFirstFixedPt_counterexample_boxDim_of_one_lt`,
    `Papers.arxiv_2601_15658.meshUpperBoxDim_planarGraphVec_le_two_sub_of_nonstrict_holder_le_one`
    and `Papers.arxiv_2601_15658.realUpperBoxDim_graph_le_two_sub_of_nonstrict_holder_le_one`.

## Formalization Notes

1. `arXiv:2601.15658v1`, Section 4, Theorem 3 (, Eq. `\eqref{holderf_1}`,
   lines 184–187): Equation (4.1) writes strict inequality $|f_1(t) - f_1(t')| < K |t - t'|^\alpha$
   for all $t, t' \in I$ with $K > 0$ and $\alpha > 0$, which fails on the diagonal $t = t' \in I$
   ($0 < 0$). Replacing $<$ by $\le$ on $I \times I$ (or restricting $<$ to $t \ne t'$ in $I$)
   repairs the statement equivalently.
2. `arXiv:2601.15658v1`, Section 4, Theorem 3 (, lines 184–187) and
   Section 5, Theorem 4 (lines 190–193): Theorem 3 states only $\alpha > 0$ without recording
   $\alpha \le 1$, whereas Theorem 4 asserts $\overline{\dim}_{\mathrm{B}}(G(f_1)) \le 2 - \alpha$
   for the $\alpha$ of Theorem 3. When $f_1$ is smooth (for instance $f_1 \equiv 0$ on a concrete
   $N = 2$ Section 3 EHVFIF with non-constant hidden component $f_2$), $\alpha = 2 > 0$ satisfies
   Theorem 3's repaired Hölder bound while $\overline{\dim}_{\mathrm{B}}(G(f_1)) = 1 > 0 = 2 - 2$.
   Recording $\alpha \in (0, 1]$ in Theorem 3 makes Theorem 4 hold unconditionally.
-/

@[expose] public section

namespace Papers.arxiv_2601_15658

open Dynamics

/-! ### Fixed-Point Existence and Uniqueness Under Strict and Weak Column Bounds -/

section StrictColumnFixedPoint

open Set

variable {N : ℕ} [NeZero N] {t v w : Fin (N + 1) → ℝ} {b c d e s r p q : Fin N → ℝ → ℝ}

private lemma dist_L1_eq_abs_sum (u u' : WithLp 1 (ℝ × ℝ)) :
    dist u u' = |u.fst - u'.fst| + |u.snd - u'.snd| := by
  rw [WithLp.prod_dist_eq_of_L1, Real.dist_eq, Real.dist_eq]

private lemma isCompact_closedBall_withLp_one (R : ℝ) :
    IsCompact (Metric.closedBall (0 : WithLp 1 (ℝ × ℝ)) R) := by
  let box : Set (WithLp 1 (ℝ × ℝ)) :=
    (fun p : ℝ × ℝ ↦ WithLp.toLp 1 p) '' (Icc (-R) R ×ˢ Icc (-R) R)
  have hbox : IsCompact box :=
    (isCompact_Icc.prod isCompact_Icc).image (WithLp.prod_continuous_toLp 1 ℝ ℝ)
  refine hbox.of_isClosed_subset Metric.isClosed_closedBall fun u hu ↦ ?_
  rw [Metric.mem_closedBall, dist_L1_eq_abs_sum, WithLp.zero_fst, WithLp.zero_snd,
    sub_zero, sub_zero] at hu
  refine ⟨(u.fst, u.snd), ⟨abs_le.mp (by linarith [abs_nonneg u.snd]),
    abs_le.mp (by linarith [abs_nonneg u.fst])⟩, ?_⟩
  apply (WithLp.equiv 1 (ℝ × ℝ)).injective
  rfl

/-- Under `IsWeakColumnBounded` and Edelstein-contractive vertical maps $s_j, r_j$, the
Read–Bajraktarević operator on $C_e(I)$ admits at most one fixed point. -/
theorem eq_of_ehvfifRBOp_fixedPt_of_isWeakColumnBounded (ht : StrictMono t)
    (hb : ∀ j, ContinuousOn (b j) (Icc (t 0) (t (Fin.last N))))
    (hc : ∀ j, ContinuousOn (c j) (Icc (t 0) (t (Fin.last N))))
    (hd : ∀ j, ContinuousOn (d j) (Icc (t 0) (t (Fin.last N))))
    (he : ∀ j, ContinuousOn (e j) (Icc (t 0) (t (Fin.last N))))
    (hs : ∀ j, IsEdelsteinContractive (s j)) (hr : ∀ j, IsEdelsteinContractive (r j))
    (hp : ∀ j, ContinuousOn (p j) (Icc (t 0) (t (Fin.last N))))
    (hq : ∀ j, ContinuousOn (q j) (Icc (t 0) (t (Fin.last N))))
    (hjoin : IsEHVFIFJoined t v w b c d e s r p q)
    (hcol : IsWeakColumnBounded (Icc (t 0) (t (Fin.last N))) b c d e)
    {f g : ehvfifEndpointSpace t v w}
    (hf : ehvfifRBOp ht hb hc hd he (fun j ↦ (hs j).continuous) (fun j ↦ (hr j).continuous) hp hq
      hjoin f = f.1)
    (hg : ehvfifRBOp ht hb hc hd he (fun j ↦ (hs j).continuous) (fun j ↦ (hr j).continuous) hp hq
      hjoin g = g.1) :
    f = g := by
  let I : Set ℝ := Icc (t 0) (t (Fin.last N))
  have : Nonempty I := ⟨⟨t 0, left_mem_Icc.mpr (ht.monotone (Fin.zero_le _))⟩⟩
  have hcont_dist : Continuous fun x : I ↦ dist (f.1 x) (g.1 x) :=
    f.1.continuous.dist g.1.continuous
  obtain ⟨x₀, _, hx₀_max⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hcont_dist.continuousOn
  have hx₀_cov : x₀.1 ∈ ⋃ j : Fin N, Icc (t j.castSucc) (t j.succ) := by
    rw [iUnion_Icc_eq_Icc ht.monotone]; exact x₀.2
  obtain ⟨j, hj⟩ := mem_iUnion.mp hx₀_cov
  let y₀ : I := ⟨fifSubInvMap t j x₀.1, fifSubInvMap_mapsTo_Icc ht j hj⟩
  have hbr_f : f.1 x₀ = ehvfifVerticalMap b c d e s r p q j y₀.1 (f.1 y₀) := by
    rw [← DFunLike.congr_fun hf x₀, ehvfifRBOp_eq_branch ht hb hc hd he _ _ hp hq hjoin f hj]
  have hbr_g : g.1 x₀ = ehvfifVerticalMap b c d e s r p q j y₀.1 (g.1 y₀) := by
    rw [← DFunLike.congr_fun hg x₀, ehvfifRBOp_eq_branch ht hb hc hd he _ _ hp hq hjoin g hj]
  have hed := hcol.isEdelsteinContractive_ehvfifVerticalMap (p := p) (q := q)
    isCompact_Icc hb hc hd he hs hr j y₀.2
  have hy₀_eq : f.1 y₀ = g.1 y₀ := by
    by_contra hne_y
    have hlt : dist (f.1 x₀) (g.1 x₀) < dist (f.1 y₀) (g.1 y₀) := by
      rw [hbr_f, hbr_g]; exact hed.dist_lt hne_y
    have hle : dist (f.1 y₀) (g.1 y₀) ≤ dist (f.1 x₀) (g.1 x₀) := hx₀_max (mem_univ y₀)
    exact lt_irrefl _ (hlt.trans_le hle)
  have hmax_zero : dist (f.1 x₀) (g.1 x₀) = 0 := by rw [hbr_f, hbr_g, hy₀_eq, dist_self]
  ext x : 2
  exact dist_le_zero.mp (hmax_zero ▸ hx₀_max (mem_univ x))

/-- Under `IsStrictColumnBounded` and Edelstein-contractive maps $s_j, r_j$, the bundled
Read–Bajraktarević self-map on `ehvfifEndpointSpace t v w` is a Banach contraction. -/
theorem isBanachContraction_ehvfifRBOp_of_isStrictColumnBounded (ht : StrictMono t)
    (hb : ∀ j, ContinuousOn (b j) (Icc (t 0) (t (Fin.last N))))
    (hc : ∀ j, ContinuousOn (c j) (Icc (t 0) (t (Fin.last N))))
    (hd : ∀ j, ContinuousOn (d j) (Icc (t 0) (t (Fin.last N))))
    (he : ∀ j, ContinuousOn (e j) (Icc (t 0) (t (Fin.last N))))
    (hs : ∀ j, IsEdelsteinContractive (s j)) (hr : ∀ j, IsEdelsteinContractive (r j))
    (hp : ∀ j, ContinuousOn (p j) (Icc (t 0) (t (Fin.last N))))
    (hq : ∀ j, ContinuousOn (q j) (Icc (t 0) (t (Fin.last N))))
    (hjoin : IsEHVFIFJoined t v w b c d e s r p q)
    (hcol : IsStrictColumnBounded (Icc (t 0) (t (Fin.last N))) b c d e) :
    IsBanachContraction (fun h : ehvfifEndpointSpace t v w ↦
      (⟨ehvfifRBOp ht hb hc hd he (fun j ↦ (hs j).continuous) (fun j ↦ (hr j).continuous)
          hp hq hjoin h,
        ehvfifRBOp_mem_endpointSpace ht hb hc hd he (fun j ↦ (hs j).continuous)
          (fun j ↦ (hr j).continuous) hp hq hjoin h⟩ : ehvfifEndpointSpace t v w)) := by
  let I : Set ℝ := Icc (t 0) (t (Fin.last N))
  let colBound : Fin N → ℝ := fun j ↦
    max (supNormOn I (b j) + supNormOn I (d j)) (supNormOn I (c j) + supNormOn I (e j))
  let γ : ℝ := Finset.univ.sup' Finset.univ_nonempty colBound
  have hγ_nonneg : 0 ≤ γ :=
    ((add_nonneg (supNormOn_nonneg I (b 0)) (supNormOn_nonneg I (d 0))).trans
      (le_max_left _ _)).trans (Finset.le_sup' colBound (Finset.mem_univ 0))
  have hγ_lt_one : γ < 1 :=
    (Finset.sup'_lt_iff Finset.univ_nonempty).mpr fun j _ ↦ max_lt (hcol j).1 (hcol j).2
  rw [isBanachContraction_iff]
  refine ⟨γ, hγ_nonneg, hγ_lt_one, fun h₁ h₂ ↦ ?_⟩
  rw [Subtype.dist_eq]
  refine (ContinuousMap.dist_le (mul_nonneg hγ_nonneg dist_nonneg)).mpr fun x ↦ ?_
  have hx_cov : x.1 ∈ ⋃ j : Fin N, Icc (t j.castSucc) (t j.succ) := by
    rw [iUnion_Icc_eq_Icc ht.monotone]; exact x.2
  obtain ⟨j, hj⟩ := mem_iUnion.mp hx_cov
  let y : I := ⟨fifSubInvMap t j x.1, fifSubInvMap_mapsTo_Icc ht j hj⟩
  rw [ehvfifRBOp_eq_branch ht hb hc hd he _ _ hp hq hjoin h₁ hj,
    ehvfifRBOp_eq_branch ht hb hc hd he _ _ hp hq hjoin h₂ hj]
  have hbd_le : |b j y.1| + |d j y.1| ≤ γ :=
    ((add_le_add (abs_le_supNormOn isCompact_Icc (hb j) y.2)
      (abs_le_supNormOn isCompact_Icc (hd j) y.2)).trans (le_max_left _ _)).trans
      (Finset.le_sup' colBound (Finset.mem_univ j))
  have hce_le : |c j y.1| + |e j y.1| ≤ γ :=
    ((add_le_add (abs_le_supNormOn isCompact_Icc (hc j) y.2)
      (abs_le_supNormOn isCompact_Icc (he j) y.2)).trans (le_max_right _ _)).trans
      (Finset.le_sup' colBound (Finset.mem_univ j))
  have hs_le : |s j (h₁.1 y).fst - s j (h₂.1 y).fst| ≤ |(h₁.1 y).fst - (h₂.1 y).fst| := by
    simpa only [Real.dist_eq] using (hs j).dist_le (h₁.1 y).fst (h₂.1 y).fst
  have hr_le : |r j (h₁.1 y).snd - r j (h₂.1 y).snd| ≤ |(h₁.1 y).snd - (h₂.1 y).snd| := by
    simpa only [Real.dist_eq] using (hr j).dist_le (h₁.1 y).snd (h₂.1 y).snd
  calc
    dist (ehvfifVerticalMap b c d e s r p q j y.1 (h₁.1 y))
        (ehvfifVerticalMap b c d e s r p q j y.1 (h₂.1 y))
      ≤ (|b j y.1| + |d j y.1|) * |s j (h₁.1 y).fst - s j (h₂.1 y).fst| +
          (|c j y.1| + |e j y.1|) * |r j (h₁.1 y).snd - r j (h₂.1 y).snd| :=
        dist_ehvfifVerticalMap_le_column_sum b c d e s r p q j y.1 (h₁.1 y) (h₂.1 y)
    _ ≤ γ * |(h₁.1 y).fst - (h₂.1 y).fst| + γ * |(h₁.1 y).snd - (h₂.1 y).snd| :=
        add_le_add (mul_le_mul hbd_le hs_le (abs_nonneg _) hγ_nonneg)
          (mul_le_mul hce_le hr_le (abs_nonneg _) hγ_nonneg)
    _ = γ * dist (h₁.1 y) (h₂.1 y) := by rw [dist_L1_eq_abs_sum]; ring
    _ ≤ γ * dist h₁ h₂ := by
        rw [Subtype.dist_eq]
        exact mul_le_mul_of_nonneg_left (ContinuousMap.dist_apply_le_dist y) hγ_nonneg

/-- Under `IsStrictColumnBounded` and Edelstein-contractive maps $s_j, r_j$, the
Read–Bajraktarević operator possesses a unique fixed point in $C_e(I)$, and this fixed point
belongs to $C_d(I)$. -/
theorem existsUnique_fixedPt_ehvfifRBOp_of_isStrictColumnBounded (ht : StrictMono t)
    (hb : ∀ j, ContinuousOn (b j) (Icc (t 0) (t (Fin.last N))))
    (hc : ∀ j, ContinuousOn (c j) (Icc (t 0) (t (Fin.last N))))
    (hd : ∀ j, ContinuousOn (d j) (Icc (t 0) (t (Fin.last N))))
    (he : ∀ j, ContinuousOn (e j) (Icc (t 0) (t (Fin.last N))))
    (hs : ∀ j, IsEdelsteinContractive (s j)) (hr : ∀ j, IsEdelsteinContractive (r j))
    (hp : ∀ j, ContinuousOn (p j) (Icc (t 0) (t (Fin.last N))))
    (hq : ∀ j, ContinuousOn (q j) (Icc (t 0) (t (Fin.last N))))
    (hjoin : IsEHVFIFJoined t v w b c d e s r p q)
    (hcol : IsStrictColumnBounded (Icc (t 0) (t (Fin.last N))) b c d e) :
    ∃! f : ehvfifEndpointSpace t v w,
      ehvfifRBOp ht hb hc hd he (fun j ↦ (hs j).continuous) (fun j ↦ (hr j).continuous)
        hp hq hjoin f = f.1 := by
  have : Nonempty (ehvfifEndpointSpace t v w) := nonempty_ehvfifEndpointSpace ht v w
  have hbanach :=
    isBanachContraction_ehvfifRBOp_of_isStrictColumnBounded ht hb hc hd he hs hr hp hq hjoin hcol
  obtain ⟨f, hf_fix, hf_uniq⟩ := hbanach.existsUnique_fixedPt
  exact ⟨f, congrArg Subtype.val hf_fix, fun g hg ↦ hf_uniq g (Subtype.ext hg)⟩

end StrictColumnFixedPoint

/-! ### Concrete Two-Subinterval ($N = 2$) EHVFIF Carriers on $[0, 2]$ -/

section ConcreteCarriers

open Set
open scoped NNReal

/-- Uniform three-node partition $t = (0, 1, 2)$ of $[0, 2]$ ($N = 2$). -/
def ehvfifErrataNodes : Fin 3 → ℝ := ![0, 1, 2]

lemma ehvfifErrataNodes_def : ehvfifErrataNodes = ![0, 1, 2] := rfl

@[simp, grind =] lemma ehvfifErrataNodes_zero : ehvfifErrataNodes 0 = 0 := rfl
@[simp, grind =] lemma ehvfifErrataNodes_one : ehvfifErrataNodes 1 = 1 := rfl
@[simp, grind =] lemma ehvfifErrataNodes_two : ehvfifErrataNodes 2 = 2 := rfl
@[simp, grind =] lemma ehvfifErrataNodes_last : ehvfifErrataNodes (Fin.last 2) = 2 := rfl

/-- The partition `ehvfifErrataNodes` is strictly increasing: $0 < 1 < 2$. -/
theorem strictMono_ehvfifErrataNodes : StrictMono ehvfifErrataNodes := by
  intro i j hij; fin_cases i <;> fin_cases j <;> simp at hij ⊢

/-- For each subinterval $j \in \mathrm{Fin}\,2$, the affine map
`Dynamics.fifSubMap ehvfifErrataNodes j` is a strict contraction with scaling factor $1 / 2$. -/
theorem contractingWith_fifSubMap_ehvfifErrataNodes (j : Fin 2) :
    ContractingWith
      ⟨fifScaleCoeff ehvfifErrataNodes j,
        (fifScaleCoeff_pos strictMono_ehvfifErrataNodes j).le⟩
      (fifSubMap ehvfifErrataNodes j) :=
  contractingWith_fifSubMap (by decide : 2 ≤ 2) strictMono_ehvfifErrataNodes j

/-- Zero first-coordinate interpolation values $v = (0, 0, 0)$. -/
def ehvfifZeroFirstData : Fin 3 → ℝ := ![0, 0, 0]

lemma ehvfifZeroFirstData_def : ehvfifZeroFirstData = ![0, 0, 0] := rfl

@[simp, grind =]
lemma ehvfifZeroFirstData_apply (k : Fin 3) : ehvfifZeroFirstData k = 0 := by
  fin_cases k <;> rfl

/-- Non-constant tent interpolation values $(0, 1, 0)$ on the three nodes. -/
def ehvfifTentData : Fin 3 → ℝ := ![0, 1, 0]

lemma ehvfifTentData_def : ehvfifTentData = ![0, 1, 0] := rfl

@[simp, grind =] lemma ehvfifTentData_zero : ehvfifTentData 0 = 0 := rfl
@[simp, grind =] lemma ehvfifTentData_one : ehvfifTentData 1 = 1 := rfl
@[simp, grind =] lemma ehvfifTentData_two : ehvfifTentData 2 = 0 := rfl
@[simp, grind =] lemma ehvfifTentData_last : ehvfifTentData (Fin.last 2) = 0 := rfl

/-- Constant matrix entry family equal to `val` on every subinterval. -/
def ehvfifConstEntry (val : ℝ) : Fin 2 → ℝ → ℝ := fun _ _ ↦ val

lemma ehvfifConstEntry_def (val : ℝ) : ehvfifConstEntry val = fun _ _ ↦ val := rfl

@[simp, grind =]
lemma ehvfifConstEntry_apply (val : ℝ) (j : Fin 2) (x : ℝ) :
    ehvfifConstEntry val j x = val := rfl

/-- Continuity of `ehvfifConstEntry` on any subset $I \subseteq \mathbb{R}$. -/
theorem continuousOn_ehvfifConstEntry (val : ℝ) (I : Set ℝ) (j : Fin 2) :
    ContinuousOn (ehvfifConstEntry val j) I :=
  continuousOn_const

/-- Nonlinear non-Banach Edelstein contraction family $u \mapsto u / (1 + |u|)$ on $\mathbb{R}$. -/
noncomputable def ehvfifNonlinearScale : Fin 2 → ℝ → ℝ := fun _ ↦ realEdelsteinMap

lemma ehvfifNonlinearScale_def : ehvfifNonlinearScale = fun _ ↦ realEdelsteinMap := rfl

@[simp, grind =]
lemma ehvfifNonlinearScale_apply (j : Fin 2) (u : ℝ) :
    ehvfifNonlinearScale j u = realEdelsteinMap u := rfl

/-- Continuity of `ehvfifNonlinearScale` on $\mathbb{R}$. -/
theorem continuous_ehvfifNonlinearScale (j : Fin 2) :
    Continuous (ehvfifNonlinearScale j) :=
  isEdelsteinContractive_realEdelsteinMap.continuous

/-- Edelstein contractivity of `ehvfifNonlinearScale` for each $j \in \mathrm{Fin}\,2$. -/
theorem isEdelsteinContractive_ehvfifNonlinearScale (j : Fin 2) :
    IsEdelsteinContractive (ehvfifNonlinearScale j) :=
  isEdelsteinContractive_realEdelsteinMap

/-- Each map in `ehvfifNonlinearScale` is Edelstein contractive without being a Banach
contraction on $\mathbb{R}$. -/
theorem isEdelsteinContractive_and_not_banach_ehvfifNonlinearScale (j : Fin 2) :
    IsEdelsteinContractive (ehvfifNonlinearScale j) ∧
      ¬ IsBanachContraction (ehvfifNonlinearScale j) :=
  ⟨isEdelsteinContractive_realEdelsteinMap, not_isBanachContraction_realEdelsteinMap⟩

/-- Read–Bajraktarević operator on $C_e([0, 2])$ for constant matrix entries $(b_0, c_0, d_0, e_0)$,
nonlinear contractions `ehvfifNonlinearScale`, and canonical join-up shifts on
`ehvfifErrataNodes`. -/
noncomputable def ehvfifConstRBOp (v w : Fin 3 → ℝ) (b₀ c₀ d₀ e₀ : ℝ)
    (h : ehvfifEndpointSpace ehvfifErrataNodes v w) :
    C(Icc (ehvfifErrataNodes 0) (ehvfifErrataNodes (Fin.last 2)), WithLp 1 (ℝ × ℝ)) :=
  ehvfifRBOp
    strictMono_ehvfifErrataNodes
    (continuousOn_ehvfifConstEntry b₀ _) (continuousOn_ehvfifConstEntry c₀ _)
    (continuousOn_ehvfifConstEntry d₀ _) (continuousOn_ehvfifConstEntry e₀ _)
    (fun j ↦ (isEdelsteinContractive_ehvfifNonlinearScale j).continuous)
    (fun j ↦ (isEdelsteinContractive_ehvfifNonlinearScale j).continuous)
    (fun j ↦ (continuous_ehvfifJoinP ehvfifErrataNodes v w
      (ehvfifConstEntry b₀) (ehvfifConstEntry c₀)
      ehvfifNonlinearScale ehvfifNonlinearScale j).continuousOn)
    (fun j ↦ (continuous_ehvfifJoinQ ehvfifErrataNodes v w
      (ehvfifConstEntry d₀) (ehvfifConstEntry e₀)
      ehvfifNonlinearScale ehvfifNonlinearScale j).continuousOn)
    (isEHVFIFJoined_ehvfifJoin strictMono_ehvfifErrataNodes v w
      (ehvfifConstEntry b₀) (ehvfifConstEntry c₀)
      (ehvfifConstEntry d₀) (ehvfifConstEntry e₀)
      ehvfifNonlinearScale ehvfifNonlinearScale) h

lemma ehvfifConstRBOp_def (v w : Fin 3 → ℝ) (b₀ c₀ d₀ e₀ : ℝ)
    (h : ehvfifEndpointSpace ehvfifErrataNodes v w) :
    ehvfifConstRBOp v w b₀ c₀ d₀ e₀ h =
      ehvfifRBOp
        strictMono_ehvfifErrataNodes
        (continuousOn_ehvfifConstEntry b₀ _) (continuousOn_ehvfifConstEntry c₀ _)
        (continuousOn_ehvfifConstEntry d₀ _) (continuousOn_ehvfifConstEntry e₀ _)
        (fun j ↦ (isEdelsteinContractive_ehvfifNonlinearScale j).continuous)
        (fun j ↦ (isEdelsteinContractive_ehvfifNonlinearScale j).continuous)
        (fun j ↦ (continuous_ehvfifJoinP ehvfifErrataNodes v w
          (ehvfifConstEntry b₀) (ehvfifConstEntry c₀)
          ehvfifNonlinearScale ehvfifNonlinearScale j).continuousOn)
        (fun j ↦ (continuous_ehvfifJoinQ ehvfifErrataNodes v w
          (ehvfifConstEntry d₀) (ehvfifConstEntry e₀)
          ehvfifNonlinearScale ehvfifNonlinearScale j).continuousOn)
        (isEHVFIFJoined_ehvfifJoin strictMono_ehvfifErrataNodes v w
          (ehvfifConstEntry b₀) (ehvfifConstEntry c₀)
          (ehvfifConstEntry d₀) (ehvfifConstEntry e₀)
          ehvfifNonlinearScale ehvfifNonlinearScale) h := rfl

@[grind =]
lemma ehvfifConstRBOp_apply (v w : Fin 3 → ℝ) (b₀ c₀ d₀ e₀ : ℝ)
    (h : ehvfifEndpointSpace ehvfifErrataNodes v w)
    (x : Icc (ehvfifErrataNodes 0) (ehvfifErrataNodes (Fin.last 2))) :
    ehvfifConstRBOp v w b₀ c₀ d₀ e₀ h x =
      ehvfifRBFun ehvfifErrataNodes (ehvfifConstEntry b₀) (ehvfifConstEntry c₀)
        (ehvfifConstEntry d₀) (ehvfifConstEntry e₀)
        ehvfifNonlinearScale ehvfifNonlinearScale
        (ehvfifJoinP ehvfifErrataNodes v w (ehvfifConstEntry b₀) (ehvfifConstEntry c₀)
          ehvfifNonlinearScale ehvfifNonlinearScale)
        (ehvfifJoinQ ehvfifErrataNodes v w (ehvfifConstEntry d₀) (ehvfifConstEntry e₀)
          ehvfifNonlinearScale ehvfifNonlinearScale)
        (ehvfifExtend ehvfifErrataNodes h.1) x.1 := by
  rw [ehvfifConstRBOp_def, ehvfifRBOp_apply]

private lemma ehvfifConstRBOp_eq_branch (v w : Fin 3 → ℝ) (b₀ c₀ d₀ e₀ : ℝ)
    (h : ehvfifEndpointSpace ehvfifErrataNodes v w) {j : Fin 2}
    {x : Icc (ehvfifErrataNodes 0) (ehvfifErrataNodes (Fin.last 2))}
    (hx : x.1 ∈ Icc (ehvfifErrataNodes j.castSucc) (ehvfifErrataNodes j.succ)) :
    ehvfifConstRBOp v w b₀ c₀ d₀ e₀ h x =
      ehvfifVerticalMap (ehvfifConstEntry b₀) (ehvfifConstEntry c₀)
        (ehvfifConstEntry d₀) (ehvfifConstEntry e₀)
        ehvfifNonlinearScale ehvfifNonlinearScale
        (ehvfifJoinP ehvfifErrataNodes v w (ehvfifConstEntry b₀) (ehvfifConstEntry c₀)
          ehvfifNonlinearScale ehvfifNonlinearScale)
        (ehvfifJoinQ ehvfifErrataNodes v w (ehvfifConstEntry d₀) (ehvfifConstEntry e₀)
          ehvfifNonlinearScale ehvfifNonlinearScale)
        j (fifSubInvMap ehvfifErrataNodes j x.1)
        (h.1 ⟨fifSubInvMap ehvfifErrataNodes j x.1,
          fifSubInvMap_mapsTo_Icc strictMono_ehvfifErrataNodes j hx⟩) := by
  rw [ehvfifConstRBOp_def, ehvfifRBOp_eq_branch _ _ _ _ _ _ _ _ _ _ h hx]

private lemma ehvfifConstRBOp_mem_endpointSpace (v w : Fin 3 → ℝ) (b₀ c₀ d₀ e₀ : ℝ)
    (h : ehvfifEndpointSpace ehvfifErrataNodes v w) :
    ehvfifConstRBOp v w b₀ c₀ d₀ e₀ h ∈ ehvfifEndpointSpace ehvfifErrataNodes v w := by
  rw [ehvfifConstRBOp_def]
  exact ehvfifRBOp_mem_endpointSpace _ _ _ _ _ _ _ _ _ _ h

private lemma isBanachContraction_ehvfifConstRBOp {v w : Fin 3 → ℝ} {b₀ c₀ d₀ e₀ : ℝ}
    (hcol : IsStrictColumnBounded
      (Icc (ehvfifErrataNodes 0) (ehvfifErrataNodes (Fin.last 2)))
      (ehvfifConstEntry b₀) (ehvfifConstEntry c₀)
      (ehvfifConstEntry d₀) (ehvfifConstEntry e₀)) :
    IsBanachContraction (fun h : ehvfifEndpointSpace ehvfifErrataNodes v w ↦
      (⟨ehvfifConstRBOp v w b₀ c₀ d₀ e₀ h,
        ehvfifConstRBOp_mem_endpointSpace v w b₀ c₀ d₀ e₀ h⟩ :
          ehvfifEndpointSpace ehvfifErrataNodes v w)) :=
  isBanachContraction_ehvfifRBOp_of_isStrictColumnBounded
    strictMono_ehvfifErrataNodes
    (continuousOn_ehvfifConstEntry b₀ _) (continuousOn_ehvfifConstEntry c₀ _)
    (continuousOn_ehvfifConstEntry d₀ _) (continuousOn_ehvfifConstEntry e₀ _)
    isEdelsteinContractive_ehvfifNonlinearScale
    isEdelsteinContractive_ehvfifNonlinearScale
    (fun j ↦ (continuous_ehvfifJoinP ehvfifErrataNodes v w
      (ehvfifConstEntry b₀) (ehvfifConstEntry c₀)
      ehvfifNonlinearScale ehvfifNonlinearScale j).continuousOn)
    (fun j ↦ (continuous_ehvfifJoinQ ehvfifErrataNodes v w
      (ehvfifConstEntry d₀) (ehvfifConstEntry e₀)
      ehvfifNonlinearScale ehvfifNonlinearScale j).continuousOn)
    (isEHVFIFJoined_ehvfifJoin strictMono_ehvfifErrataNodes v w
      (ehvfifConstEntry b₀) (ehvfifConstEntry c₀)
      (ehvfifConstEntry d₀) (ehvfifConstEntry e₀)
      ehvfifNonlinearScale ehvfifNonlinearScale) hcol

private lemma existsUnique_fixedPt_ehvfifConstRBOp {v w : Fin 3 → ℝ} {b₀ c₀ d₀ e₀ : ℝ}
    (hcol : IsStrictColumnBounded
      (Icc (ehvfifErrataNodes 0) (ehvfifErrataNodes (Fin.last 2)))
      (ehvfifConstEntry b₀) (ehvfifConstEntry c₀)
      (ehvfifConstEntry d₀) (ehvfifConstEntry e₀)) :
    ∃! f : ehvfifEndpointSpace ehvfifErrataNodes v w,
      ehvfifConstRBOp v w b₀ c₀ d₀ e₀ f = f.1 := by
  have : Nonempty (ehvfifEndpointSpace ehvfifErrataNodes v w) :=
    nonempty_ehvfifEndpointSpace strictMono_ehvfifErrataNodes v w
  obtain ⟨f, hf_fix, hf_uniq⟩ :=
    (isBanachContraction_ehvfifConstRBOp (v := v) (w := w) hcol).existsUnique_fixedPt
  exact ⟨f, congrArg Subtype.val hf_fix, fun g hg ↦ hf_uniq g (Subtype.ext hg)⟩

/-- Canonical first-component join-up shift for the $(v, w) = ((0,0,0), (0,1,0))$ EHVFIF. -/
noncomputable def ehvfifZeroFirstShiftP : Fin 2 → ℝ → ℝ :=
  ehvfifJoinP ehvfifErrataNodes ehvfifZeroFirstData ehvfifTentData
    (ehvfifConstEntry (1 / 4)) (ehvfifConstEntry 0) ehvfifNonlinearScale ehvfifNonlinearScale

lemma ehvfifZeroFirstShiftP_def :
    ehvfifZeroFirstShiftP =
      ehvfifJoinP ehvfifErrataNodes ehvfifZeroFirstData ehvfifTentData
        (ehvfifConstEntry (1 / 4)) (ehvfifConstEntry 0)
        ehvfifNonlinearScale ehvfifNonlinearScale := rfl

@[simp, grind =]
lemma ehvfifZeroFirstShiftP_apply (j : Fin 2) (x : ℝ) :
    ehvfifZeroFirstShiftP j x = 0 := by
  rw [ehvfifZeroFirstShiftP_def, ehvfifJoinP_apply]
  simp only [ehvfifZeroFirstData_apply, ehvfifConstEntry_apply, ehvfifNonlinearScale_apply,
    realEdelsteinMap_zero]
  ring

/-- Canonical second-component join-up shift for the $(v, w) = ((0,0,0), (0,1,0))$ EHVFIF. -/
noncomputable def ehvfifZeroFirstShiftQ : Fin 2 → ℝ → ℝ :=
  ehvfifJoinQ ehvfifErrataNodes ehvfifZeroFirstData ehvfifTentData
    (ehvfifConstEntry (1 / 4)) (ehvfifConstEntry (1 / 4))
    ehvfifNonlinearScale ehvfifNonlinearScale

lemma ehvfifZeroFirstShiftQ_def :
    ehvfifZeroFirstShiftQ =
      ehvfifJoinQ ehvfifErrataNodes ehvfifZeroFirstData ehvfifTentData
        (ehvfifConstEntry (1 / 4)) (ehvfifConstEntry (1 / 4))
        ehvfifNonlinearScale ehvfifNonlinearScale := rfl

private lemma ehvfifZeroFirstShiftQ_abs_le_one (j : Fin 2) {x : ℝ}
    (hx : x ∈ Icc (ehvfifErrataNodes 0) (ehvfifErrataNodes (Fin.last 2))) :
    |ehvfifZeroFirstShiftQ j x| ≤ 1 := by
  have hx02 : 0 ≤ x ∧ x ≤ 2 :=
    mem_Icc.mp (by simpa only [ehvfifErrataNodes_zero, ehvfifErrataNodes_last] using hx)
  rw [ehvfifZeroFirstShiftQ_def, ehvfifJoinQ_apply]
  fin_cases j
  · simp only [Fin.zero_eta, Fin.castSucc_zero, Fin.succ_zero_eq_one, ehvfifTentData_zero,
      ehvfifTentData_one, ehvfifTentData_last, ehvfifZeroFirstData_apply, ehvfifErrataNodes_zero,
      ehvfifErrataNodes_last, ehvfifConstEntry_apply, ehvfifNonlinearScale_apply,
      realEdelsteinMap_zero]
    rw [abs_le]; exact ⟨by linarith [hx02.1], by linarith [hx02.2]⟩
  · simp only [Fin.mk_one, Fin.castSucc_one, Fin.succ_one_eq_two, ehvfifTentData_zero,
      ehvfifTentData_one, ehvfifTentData_two, ehvfifTentData_last, ehvfifZeroFirstData_apply,
      ehvfifErrataNodes_zero, ehvfifErrataNodes_last, ehvfifConstEntry_apply,
      ehvfifNonlinearScale_apply, realEdelsteinMap_zero]
    rw [abs_le]; exact ⟨by linarith [hx02.2], by linarith [hx02.1]⟩

/-- Strict, weak, Lipschitz, and nonvanishing column bounds for the matrix entries
$(b, c, d, e) = (1/4, 0, 1/4, 1/4)$ on $I = [0, 2]$. -/
theorem isStrict_and_nonvanishing_ehvfifZeroFirstMatrix :
    let I := Icc (ehvfifErrataNodes 0) (ehvfifErrataNodes (Fin.last 2))
    (∀ j : Fin 2, LipschitzOnWith 0 (ehvfifConstEntry (1 / 4) j) I ∧
      LipschitzOnWith 0 (ehvfifConstEntry 0 j) I) ∧
    IsStrictColumnBounded I (ehvfifConstEntry (1 / 4)) (ehvfifConstEntry 0)
      (ehvfifConstEntry (1 / 4)) (ehvfifConstEntry (1 / 4)) ∧
    IsWeakColumnBounded I (ehvfifConstEntry (1 / 4)) (ehvfifConstEntry 0)
      (ehvfifConstEntry (1 / 4)) (ehvfifConstEntry (1 / 4)) ∧
    IsNonvanishingColumnBounded I (ehvfifConstEntry (1 / 4)) (ehvfifConstEntry 0)
      (ehvfifConstEntry (1 / 4)) (ehvfifConstEntry (1 / 4)) := by
  let I := Icc (ehvfifErrataNodes 0) (ehvfifErrataNodes (Fin.last 2))
  have hq : ∀ j : Fin 2, supNormOn I (ehvfifConstEntry (1 / 4) j) ≤ 1 / 4 := fun j ↦
    supNormOn_le_of_forall_abs_le (by norm_num) fun x _ ↦ by
      rw [ehvfifConstEntry_apply]; norm_num
  have hz : ∀ j : Fin 2, supNormOn I (ehvfifConstEntry 0 j) ≤ 0 := fun j ↦
    supNormOn_le_of_forall_abs_le le_rfl fun x _ ↦ by simp
  have hstrict : IsStrictColumnBounded I (ehvfifConstEntry (1 / 4)) (ehvfifConstEntry 0)
      (ehvfifConstEntry (1 / 4)) (ehvfifConstEntry (1 / 4)) := by
    rw [isStrictColumnBounded_iff]
    exact fun j ↦ ⟨by linarith [hq j], by linarith [hz j, hq j]⟩
  refine ⟨fun _ ↦ ⟨(LipschitzWith.const' (1 / 4)).lipschitzOnWith,
      (LipschitzWith.const' 0).lipschitzOnWith⟩,
    hstrict, hstrict.isWeakColumnBounded, ?_⟩
  rw [isNonvanishingColumnBounded_iff]
  exact fun _ ↦ ⟨fun _ _ ↦ by simp only [ehvfifConstEntry_apply]; norm_num,
    fun _ _ ↦ ⟨Or.inl (by simp), Or.inr (by simp)⟩⟩

/-- Compactness, data-node containment, and forward invariance of the Manhattan closed ball
$K = \overline{B}_1(0, 2) \subseteq \mathbb{R}^2$ for the $(v, w) = ((0,0,0), (0,1,0))$ EHVFIF. -/
theorem invariant_closedBall_ehvfifZeroFirst :
    let I := Icc (ehvfifErrataNodes 0) (ehvfifErrataNodes (Fin.last 2))
    let K : Set (WithLp 1 (ℝ × ℝ)) := Metric.closedBall 0 2
    IsCompact K ∧
    (∀ k : Fin 3, WithLp.toLp 1 (ehvfifZeroFirstData k, ehvfifTentData k) ∈ K) ∧
    (∀ (j : Fin 2), ∀ x ∈ I, ∀ u ∈ K,
      ehvfifVerticalMap (ehvfifConstEntry (1 / 4)) (ehvfifConstEntry 0)
        (ehvfifConstEntry (1 / 4)) (ehvfifConstEntry (1 / 4))
        ehvfifNonlinearScale ehvfifNonlinearScale
        ehvfifZeroFirstShiftP ehvfifZeroFirstShiftQ j x u ∈ K) := by
  refine ⟨isCompact_closedBall_withLp_one 2, fun k ↦ ?_, fun j x hx u _ ↦ ?_⟩
  · rw [Metric.mem_closedBall, dist_L1_eq_abs_sum]
    fin_cases k <;> simp
  · rw [Metric.mem_closedBall, dist_L1_eq_abs_sum]
    simp only [WithLp.zero_fst, WithLp.zero_snd, sub_zero, ehvfifVerticalMap_fst,
      ehvfifVerticalMap_snd, ehvfifConstEntry_apply, ehvfifNonlinearScale_apply,
      ehvfifZeroFirstShiftP_apply, zero_mul, add_zero]
    have hs1 : |realEdelsteinMap u.fst| ≤ 1 := (abs_realEdelsteinMap_lt_one u.fst).le
    have hr1 : |realEdelsteinMap u.snd| ≤ 1 := (abs_realEdelsteinMap_lt_one u.snd).le
    have hq1 : |ehvfifZeroFirstShiftQ j x| ≤ 1 := ehvfifZeroFirstShiftQ_abs_le_one j hx
    have hf1 : |1 / 4 * realEdelsteinMap u.fst| ≤ 1 / 4 := by
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]; linarith
    have hf2 : |1 / 4 * realEdelsteinMap u.fst + 1 / 4 * realEdelsteinMap u.snd +
        ehvfifZeroFirstShiftQ j x| ≤ 7 / 4 := by
      have htri1 := abs_add_le
        (1 / 4 * realEdelsteinMap u.fst + 1 / 4 * realEdelsteinMap u.snd)
        (ehvfifZeroFirstShiftQ j x)
      have htri2 := abs_add_le (1 / 4 * realEdelsteinMap u.fst) (1 / 4 * realEdelsteinMap u.snd)
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)] at htri2
      linarith
    linarith

/-- Read–Bajraktarević operator on $C_e([0, 2])$ for the $(v, w) = ((0,0,0), (0,1,0))$ EHVFIF. -/
noncomputable def ehvfifZeroFirstRBOp
    (h : ehvfifEndpointSpace ehvfifErrataNodes ehvfifZeroFirstData ehvfifTentData) :
    C(Icc (ehvfifErrataNodes 0) (ehvfifErrataNodes (Fin.last 2)), WithLp 1 (ℝ × ℝ)) :=
  ehvfifConstRBOp ehvfifZeroFirstData ehvfifTentData (1 / 4) 0 (1 / 4) (1 / 4) h

lemma ehvfifZeroFirstRBOp_def
    (h : ehvfifEndpointSpace ehvfifErrataNodes ehvfifZeroFirstData ehvfifTentData) :
    ehvfifZeroFirstRBOp h =
      ehvfifConstRBOp ehvfifZeroFirstData ehvfifTentData (1 / 4) 0 (1 / 4) (1 / 4) h := rfl

@[grind =]
lemma ehvfifZeroFirstRBOp_apply
    (h : ehvfifEndpointSpace ehvfifErrataNodes ehvfifZeroFirstData ehvfifTentData)
    (x : Icc (ehvfifErrataNodes 0) (ehvfifErrataNodes (Fin.last 2))) :
    ehvfifZeroFirstRBOp h x =
      ehvfifRBFun ehvfifErrataNodes (ehvfifConstEntry (1 / 4)) (ehvfifConstEntry 0)
        (ehvfifConstEntry (1 / 4)) (ehvfifConstEntry (1 / 4))
        ehvfifNonlinearScale ehvfifNonlinearScale
        ehvfifZeroFirstShiftP ehvfifZeroFirstShiftQ
        (ehvfifExtend ehvfifErrataNodes h.1) x.1 := by
  rw [ehvfifZeroFirstRBOp_def, ehvfifConstRBOp_apply, ehvfifZeroFirstShiftP_def,
    ehvfifZeroFirstShiftQ_def]

/-- Existence and uniqueness of the Read–Bajraktarević fixed point for
`ehvfifZeroFirstRBOp` in $C_e([0, 2])$. -/
theorem existsUnique_fixedPt_ehvfifZeroFirstRBOp :
    ∃! f : ehvfifEndpointSpace ehvfifErrataNodes ehvfifZeroFirstData ehvfifTentData,
      ehvfifZeroFirstRBOp f = f.1 :=
  existsUnique_fixedPt_ehvfifConstRBOp isStrict_and_nonvanishing_ehvfifZeroFirstMatrix.2.1

/-- Unique Read–Bajraktarević fixed point $f \in C_d([0, 2])$ of the $(v, w) = ((0,0,0), (0,1,0))$
EHVFIF. -/
noncomputable def ehvfifZeroFirstFixedPt :
    C(Icc (ehvfifErrataNodes 0) (ehvfifErrataNodes (Fin.last 2)), WithLp 1 (ℝ × ℝ)) :=
  existsUnique_fixedPt_ehvfifZeroFirstRBOp.choose.1

lemma ehvfifZeroFirstFixedPt_def :
    ehvfifZeroFirstFixedPt = existsUnique_fixedPt_ehvfifZeroFirstRBOp.choose.1 := rfl

/-- `ehvfifZeroFirstFixedPt` belongs to the node-interpolating space $C_d([0, 2])$ and is
fixed by `ehvfifZeroFirstRBOp`. -/
theorem ehvfifZeroFirstFixedPt_spec :
    ehvfifZeroFirstFixedPt ∈
      ehvfifInterpSpace ehvfifErrataNodes ehvfifZeroFirstData ehvfifTentData ∧
    ehvfifZeroFirstRBOp
      ⟨ehvfifZeroFirstFixedPt, existsUnique_fixedPt_ehvfifZeroFirstRBOp.choose.2⟩ =
        ehvfifZeroFirstFixedPt := by
  have hfix : ehvfifZeroFirstRBOp existsUnique_fixedPt_ehvfifZeroFirstRBOp.choose =
      ehvfifZeroFirstFixedPt := existsUnique_fixedPt_ehvfifZeroFirstRBOp.choose_spec.1
  refine ⟨?_, hfix⟩
  rw [← hfix, ehvfifZeroFirstRBOp_def, ehvfifConstRBOp_def]
  exact ehvfifRBOp_mem_interpSpace _ _ _ _ _ _ _ _ _ _ _

/-- Uniqueness of `ehvfifZeroFirstFixedPt` among all fixed points of
`ehvfifZeroFirstRBOp` in $C_e([0, 2])$. -/
theorem eq_ehvfifZeroFirstFixedPt_of_fixedPt
    (g : ehvfifEndpointSpace ehvfifErrataNodes ehvfifZeroFirstData ehvfifTentData)
    (hg : ehvfifZeroFirstRBOp g = g.1) :
    g.1 = ehvfifZeroFirstFixedPt := by
  rw [ehvfifZeroFirstFixedPt_def]
  exact congrArg Subtype.val (existsUnique_fixedPt_ehvfifZeroFirstRBOp.choose_spec.2 g hg)

/-- `ehvfifZeroFirstFixedPt` is non-constant on $[0, 2]$: its hidden second component
evaluates to $0$ at $t_0 = 0$ and to $1$ at $t_1 = 1$. -/
theorem ehvfifZeroFirstFixedPt_nonconstant :
    (ehvfifExtend ehvfifErrataNodes ehvfifZeroFirstFixedPt 0).snd = 0 ∧
      (ehvfifExtend ehvfifErrataNodes ehvfifZeroFirstFixedPt 1).snd = 1 ∧
      ehvfifExtend ehvfifErrataNodes ehvfifZeroFirstFixedPt 1 ≠
        ehvfifExtend ehvfifErrataNodes ehvfifZeroFirstFixedPt 0 := by
  have hinterp := mem_ehvfifInterpSpace_iff.mp ehvfifZeroFirstFixedPt_spec.1
  have h0 : (0 : ℝ) ∈ Icc (ehvfifErrataNodes 0) (ehvfifErrataNodes (Fin.last 2)) := by simp
  have h1 : (1 : ℝ) ∈ Icc (ehvfifErrataNodes 0) (ehvfifErrataNodes (Fin.last 2)) := by simp
  have hv0 : (ehvfifExtend ehvfifErrataNodes ehvfifZeroFirstFixedPt 0).snd = 0 := by
    rw [ehvfifExtend_of_mem _ _ h0]; simpa using congrArg WithLp.snd (hinterp 0 h0)
  have hv1 : (ehvfifExtend ehvfifErrataNodes ehvfifZeroFirstFixedPt 1).snd = 1 := by
    rw [ehvfifExtend_of_mem _ _ h1]; simpa using congrArg WithLp.snd (hinterp 1 h1)
  exact ⟨hv0, hv1, fun heq ↦ by linarith [congrArg WithLp.snd heq]⟩

/-- The first component of `ehvfifZeroFirstFixedPt` vanishes identically on $[0, 2]$. -/
@[grind =]
theorem ehvfifZeroFirstFixedPt_fst
    (x : Icc (ehvfifErrataNodes 0) (ehvfifErrataNodes (Fin.last 2))) :
    (ehvfifZeroFirstFixedPt x).fst = 0 := by
  let I := Icc (ehvfifErrataNodes 0) (ehvfifErrataNodes (Fin.last 2))
  have : Nonempty I := ⟨⟨ehvfifErrataNodes 0, by simp [I]⟩⟩
  have hcont : Continuous fun z : I ↦ |(ehvfifZeroFirstFixedPt z).fst| :=
    continuous_abs.comp ((WithLp.continuous_fst 1 ℝ ℝ).comp ehvfifZeroFirstFixedPt.continuous)
  obtain ⟨x₀, _, hx₀_max⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hcont.continuousOn
  have hx₀_cov : x₀.1 ∈ ⋃ j : Fin 2, Icc (ehvfifErrataNodes j.castSucc)
      (ehvfifErrataNodes j.succ) := by
    rw [iUnion_Icc_eq_Icc strictMono_ehvfifErrataNodes.monotone]; exact x₀.2
  obtain ⟨j, hj⟩ := mem_iUnion.mp hx₀_cov
  let y₀ : I := ⟨fifSubInvMap ehvfifErrataNodes j x₀.1,
    fifSubInvMap_mapsTo_Icc strictMono_ehvfifErrataNodes j hj⟩
  have hfix := ehvfifZeroFirstFixedPt_spec.2
  have hbr : ehvfifZeroFirstFixedPt x₀ =
      ehvfifVerticalMap (ehvfifConstEntry (1 / 4)) (ehvfifConstEntry 0)
        (ehvfifConstEntry (1 / 4)) (ehvfifConstEntry (1 / 4))
        ehvfifNonlinearScale ehvfifNonlinearScale
        ehvfifZeroFirstShiftP ehvfifZeroFirstShiftQ j y₀.1 (ehvfifZeroFirstFixedPt y₀) := by
    rw [← DFunLike.congr_fun hfix x₀, ehvfifZeroFirstRBOp_def,
      ehvfifConstRBOp_eq_branch _ _ _ _ _ _ _ hj, ehvfifZeroFirstShiftP_def,
      ehvfifZeroFirstShiftQ_def]
  have hy₀_le : |(ehvfifZeroFirstFixedPt y₀).fst| ≤ |(ehvfifZeroFirstFixedPt x₀).fst| :=
    hx₀_max (mem_univ y₀)
  have hx₀_le : |(ehvfifZeroFirstFixedPt x₀).fst| ≤
      (1 / 4) * |(ehvfifZeroFirstFixedPt x₀).fst| := calc
    |(ehvfifZeroFirstFixedPt x₀).fst|
      = |(1 / 4) * realEdelsteinMap (ehvfifZeroFirstFixedPt y₀).fst| := by
          rw [hbr]; simp [ehvfifZeroFirstShiftP_apply]
    _ = (1 / 4) * |realEdelsteinMap (ehvfifZeroFirstFixedPt y₀).fst| := by
          rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]
    _ ≤ (1 / 4) * |(ehvfifZeroFirstFixedPt y₀).fst| :=
          mul_le_mul_of_nonneg_left (abs_realEdelsteinMap_le _) (by norm_num)
    _ ≤ (1 / 4) * |(ehvfifZeroFirstFixedPt x₀).fst| :=
          mul_le_mul_of_nonneg_left hy₀_le (by norm_num)
  have hx₀_zero : |(ehvfifZeroFirstFixedPt x₀).fst| = 0 := by
    linarith [abs_nonneg (ehvfifZeroFirstFixedPt x₀).fst]
  have hx_le : |(ehvfifZeroFirstFixedPt x).fst| ≤ |(ehvfifZeroFirstFixedPt x₀).fst| :=
    hx₀_max (mem_univ x)
  exact abs_nonpos_iff.mp (hx₀_zero ▸ hx_le)

/-- Canonical first-component join-up shift for the non-constant $v = w = (0, 1, 0)$ EHVFIF with
all matrix entries equal to $1 / 8$. -/
noncomputable def ehvfifNonconstShiftP : Fin 2 → ℝ → ℝ :=
  ehvfifJoinP ehvfifErrataNodes ehvfifTentData ehvfifTentData
    (ehvfifConstEntry (1 / 8)) (ehvfifConstEntry (1 / 8))
    ehvfifNonlinearScale ehvfifNonlinearScale

lemma ehvfifNonconstShiftP_def :
    ehvfifNonconstShiftP =
      ehvfifJoinP ehvfifErrataNodes ehvfifTentData ehvfifTentData
        (ehvfifConstEntry (1 / 8)) (ehvfifConstEntry (1 / 8))
        ehvfifNonlinearScale ehvfifNonlinearScale := rfl

/-- Canonical second-component join-up shift for the non-constant $v = w = (0, 1, 0)$ EHVFIF with
all matrix entries equal to $1 / 8$. -/
noncomputable def ehvfifNonconstShiftQ : Fin 2 → ℝ → ℝ :=
  ehvfifJoinQ ehvfifErrataNodes ehvfifTentData ehvfifTentData
    (ehvfifConstEntry (1 / 8)) (ehvfifConstEntry (1 / 8))
    ehvfifNonlinearScale ehvfifNonlinearScale

lemma ehvfifNonconstShiftQ_def :
    ehvfifNonconstShiftQ =
      ehvfifJoinQ ehvfifErrataNodes ehvfifTentData ehvfifTentData
        (ehvfifConstEntry (1 / 8)) (ehvfifConstEntry (1 / 8))
        ehvfifNonlinearScale ehvfifNonlinearScale := rfl

private lemma ehvfifNonconstShiftP_eq_Q (j : Fin 2) (x : ℝ) :
    ehvfifNonconstShiftP j x = ehvfifNonconstShiftQ j x := rfl

private lemma ehvfifNonconstShiftP_diff_le (j : Fin 2) (x y : ℝ) :
    |ehvfifNonconstShiftP j x - ehvfifNonconstShiftP j y| ≤ (1 / 2) * |x - y| := by
  fin_cases j
  · simp only [Fin.zero_eta]
    have h0 : ehvfifNonconstShiftP 0 x - ehvfifNonconstShiftP 0 y = (1 / 2) * (x - y) := by
      rw [ehvfifNonconstShiftP_def, ehvfifJoinP_apply, ehvfifJoinP_apply]
      simp only [Fin.castSucc_zero, Fin.succ_zero_eq_one, ehvfifTentData_zero,
        ehvfifTentData_one, ehvfifTentData_last, ehvfifErrataNodes_zero, ehvfifErrataNodes_last,
        ehvfifConstEntry_apply, ehvfifNonlinearScale_apply, realEdelsteinMap_zero]
      ring
    rw [h0, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  · simp only [Fin.mk_one]
    have h1 : ehvfifNonconstShiftP 1 x - ehvfifNonconstShiftP 1 y = -(1 / 2) * (x - y) := by
      rw [ehvfifNonconstShiftP_def, ehvfifJoinP_apply, ehvfifJoinP_apply]
      simp only [Fin.castSucc_one, Fin.succ_one_eq_two, ehvfifTentData_zero,
        ehvfifTentData_one, ehvfifTentData_two, ehvfifTentData_last, ehvfifErrataNodes_zero,
        ehvfifErrataNodes_last, ehvfifConstEntry_apply, ehvfifNonlinearScale_apply,
        realEdelsteinMap_zero]
      ring
    rw [h1, abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]

private lemma ehvfifNonconstShiftP_abs_le_one (j : Fin 2) {x : ℝ}
    (hx : x ∈ Icc (ehvfifErrataNodes 0) (ehvfifErrataNodes (Fin.last 2))) :
    |ehvfifNonconstShiftP j x| ≤ 1 := by
  have hx02 : 0 ≤ x ∧ x ≤ 2 :=
    mem_Icc.mp (by simpa only [ehvfifErrataNodes_zero, ehvfifErrataNodes_last] using hx)
  rw [ehvfifNonconstShiftP_def, ehvfifJoinP_apply]
  fin_cases j
  · simp only [Fin.zero_eta, Fin.castSucc_zero, Fin.succ_zero_eq_one, ehvfifTentData_zero,
      ehvfifTentData_one, ehvfifTentData_last, ehvfifErrataNodes_zero, ehvfifErrataNodes_last,
      ehvfifConstEntry_apply, ehvfifNonlinearScale_apply, realEdelsteinMap_zero]
    rw [abs_le]; exact ⟨by linarith [hx02.1], by linarith [hx02.2]⟩
  · simp only [Fin.mk_one, Fin.castSucc_one, Fin.succ_one_eq_two, ehvfifTentData_zero,
      ehvfifTentData_one, ehvfifTentData_two, ehvfifTentData_last, ehvfifErrataNodes_zero,
      ehvfifErrataNodes_last, ehvfifConstEntry_apply, ehvfifNonlinearScale_apply,
      realEdelsteinMap_zero]
    rw [abs_le]; exact ⟨by linarith [hx02.2], by linarith [hx02.1]⟩

/-- Strict, weak, Lipschitz, and nonvanishing column bounds (with all four entries nonzero) plus
forward invariance of $K = \overline{B}_1(0, 3)$ for the $v = w = (0, 1, 0)$ EHVFIF. -/
theorem isStrict_and_invariant_ehvfifNonconst :
    let I := Icc (ehvfifErrataNodes 0) (ehvfifErrataNodes (Fin.last 2))
    let K : Set (WithLp 1 (ℝ × ℝ)) := Metric.closedBall 0 3
    (∀ j : Fin 2, LipschitzOnWith 0 (ehvfifConstEntry (1 / 8) j) I) ∧
    IsStrictColumnBounded I (ehvfifConstEntry (1 / 8)) (ehvfifConstEntry (1 / 8))
      (ehvfifConstEntry (1 / 8)) (ehvfifConstEntry (1 / 8)) ∧
    IsWeakColumnBounded I (ehvfifConstEntry (1 / 8)) (ehvfifConstEntry (1 / 8))
      (ehvfifConstEntry (1 / 8)) (ehvfifConstEntry (1 / 8)) ∧
    IsNonvanishingColumnBounded I (ehvfifConstEntry (1 / 8)) (ehvfifConstEntry (1 / 8))
      (ehvfifConstEntry (1 / 8)) (ehvfifConstEntry (1 / 8)) ∧
    IsCompact K ∧
    (∀ k : Fin 3, WithLp.toLp 1 (ehvfifTentData k, ehvfifTentData k) ∈ K) ∧
    (∀ (j : Fin 2), ∀ x ∈ I, ∀ u ∈ K,
      ehvfifVerticalMap (ehvfifConstEntry (1 / 8)) (ehvfifConstEntry (1 / 8))
        (ehvfifConstEntry (1 / 8)) (ehvfifConstEntry (1 / 8))
        ehvfifNonlinearScale ehvfifNonlinearScale
        ehvfifNonconstShiftP ehvfifNonconstShiftQ j x u ∈ K) := by
  let I := Icc (ehvfifErrataNodes 0) (ehvfifErrataNodes (Fin.last 2))
  have he8 : ∀ j : Fin 2, supNormOn I (ehvfifConstEntry (1 / 8) j) ≤ 1 / 8 := fun j ↦
    supNormOn_le_of_forall_abs_le (by norm_num) fun x _ ↦ by
      rw [ehvfifConstEntry_apply]; norm_num
  have hstrict : IsStrictColumnBounded I (ehvfifConstEntry (1 / 8)) (ehvfifConstEntry (1 / 8))
      (ehvfifConstEntry (1 / 8)) (ehvfifConstEntry (1 / 8)) := by
    rw [isStrictColumnBounded_iff]
    exact fun j ↦ ⟨by linarith [he8 j], by linarith [he8 j]⟩
  refine ⟨fun _ ↦ (LipschitzWith.const' (1 / 8)).lipschitzOnWith, hstrict,
    hstrict.isWeakColumnBounded, ?_, isCompact_closedBall_withLp_one 3,
    fun k ↦ ?_, fun j x hx u _ ↦ ?_⟩
  · rw [isNonvanishingColumnBounded_iff]
    exact fun _ ↦ ⟨fun _ _ ↦ by simp only [ehvfifConstEntry_apply]; norm_num,
      fun _ _ ↦ ⟨Or.inl (by simp), Or.inl (by simp)⟩⟩
  · rw [Metric.mem_closedBall, dist_L1_eq_abs_sum]
    fin_cases k <;> simp; norm_num
  · rw [Metric.mem_closedBall, dist_L1_eq_abs_sum]
    simp only [WithLp.zero_fst, WithLp.zero_snd, sub_zero, ehvfifVerticalMap_fst,
      ehvfifVerticalMap_snd, ehvfifConstEntry_apply, ehvfifNonlinearScale_apply,
      ← ehvfifNonconstShiftP_eq_Q]
    have hs1 : |realEdelsteinMap u.fst| ≤ 1 := (abs_realEdelsteinMap_lt_one u.fst).le
    have hr1 : |realEdelsteinMap u.snd| ≤ 1 := (abs_realEdelsteinMap_lt_one u.snd).le
    have hp1 : |ehvfifNonconstShiftP j x| ≤ 1 := ehvfifNonconstShiftP_abs_le_one j hx
    have hcomp : |1 / 8 * realEdelsteinMap u.fst + 1 / 8 * realEdelsteinMap u.snd +
        ehvfifNonconstShiftP j x| ≤ 5 / 4 := by
      have htri1 := abs_add_le
        (1 / 8 * realEdelsteinMap u.fst + 1 / 8 * realEdelsteinMap u.snd)
        (ehvfifNonconstShiftP j x)
      have htri2 := abs_add_le (1 / 8 * realEdelsteinMap u.fst) (1 / 8 * realEdelsteinMap u.snd)
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 8)] at htri2
      linarith
    linarith

/-- Read–Bajraktarević operator on $C_e([0, 2])$ for the non-constant $v = w = (0, 1, 0)$ EHVFIF
with all matrix entries equal to $1 / 8$. -/
noncomputable def ehvfifNonconstRBOp
    (h : ehvfifEndpointSpace ehvfifErrataNodes ehvfifTentData ehvfifTentData) :
    C(Icc (ehvfifErrataNodes 0) (ehvfifErrataNodes (Fin.last 2)), WithLp 1 (ℝ × ℝ)) :=
  ehvfifConstRBOp ehvfifTentData ehvfifTentData (1 / 8) (1 / 8) (1 / 8) (1 / 8) h

lemma ehvfifNonconstRBOp_def
    (h : ehvfifEndpointSpace ehvfifErrataNodes ehvfifTentData ehvfifTentData) :
    ehvfifNonconstRBOp h =
      ehvfifConstRBOp ehvfifTentData ehvfifTentData (1 / 8) (1 / 8) (1 / 8) (1 / 8) h := rfl

@[grind =]
lemma ehvfifNonconstRBOp_apply
    (h : ehvfifEndpointSpace ehvfifErrataNodes ehvfifTentData ehvfifTentData)
    (x : Icc (ehvfifErrataNodes 0) (ehvfifErrataNodes (Fin.last 2))) :
    ehvfifNonconstRBOp h x =
      ehvfifRBFun ehvfifErrataNodes (ehvfifConstEntry (1 / 8)) (ehvfifConstEntry (1 / 8))
        (ehvfifConstEntry (1 / 8)) (ehvfifConstEntry (1 / 8))
        ehvfifNonlinearScale ehvfifNonlinearScale
        ehvfifNonconstShiftP ehvfifNonconstShiftQ
        (ehvfifExtend ehvfifErrataNodes h.1) x.1 := by
  rw [ehvfifNonconstRBOp_def, ehvfifConstRBOp_apply, ehvfifNonconstShiftP_def,
    ehvfifNonconstShiftQ_def]

/-- Existence and uniqueness of the Read–Bajraktarević fixed point for
`ehvfifNonconstRBOp` in $C_e([0, 2])$. -/
theorem existsUnique_fixedPt_ehvfifNonconstRBOp :
    ∃! f : ehvfifEndpointSpace ehvfifErrataNodes ehvfifTentData ehvfifTentData,
      ehvfifNonconstRBOp f = f.1 :=
  existsUnique_fixedPt_ehvfifConstRBOp isStrict_and_invariant_ehvfifNonconst.2.1

/-- Unique Read–Bajraktarević fixed point $f \in C_d([0, 2])$ of the non-constant
$v = w = (0, 1, 0)$ EHVFIF with all matrix entries equal to $1 / 8$. -/
noncomputable def ehvfifNonconstFixedPt :
    C(Icc (ehvfifErrataNodes 0) (ehvfifErrataNodes (Fin.last 2)), WithLp 1 (ℝ × ℝ)) :=
  existsUnique_fixedPt_ehvfifNonconstRBOp.choose.1

lemma ehvfifNonconstFixedPt_def :
    ehvfifNonconstFixedPt = existsUnique_fixedPt_ehvfifNonconstRBOp.choose.1 := rfl

/-- `ehvfifNonconstFixedPt` belongs to $C_d([0, 2])$ and is fixed by
`ehvfifNonconstRBOp`. -/
theorem ehvfifNonconstFixedPt_spec :
    ehvfifNonconstFixedPt ∈
      ehvfifInterpSpace ehvfifErrataNodes ehvfifTentData ehvfifTentData ∧
    ehvfifNonconstRBOp
      ⟨ehvfifNonconstFixedPt, existsUnique_fixedPt_ehvfifNonconstRBOp.choose.2⟩ =
        ehvfifNonconstFixedPt := by
  have hfix : ehvfifNonconstRBOp existsUnique_fixedPt_ehvfifNonconstRBOp.choose =
      ehvfifNonconstFixedPt := existsUnique_fixedPt_ehvfifNonconstRBOp.choose_spec.1
  refine ⟨?_, hfix⟩
  rw [← hfix, ehvfifNonconstRBOp_def, ehvfifConstRBOp_def]
  exact ehvfifRBOp_mem_interpSpace _ _ _ _ _ _ _ _ _ _ _

/-- The first component EHVFIF of `ehvfifNonconstFixedPt` is non-constant on $[0, 2]$,
evaluating to $0$ at $t_0 = 0$ and to $1$ at $t_1 = 1$. -/
theorem ehvfifNonconstFixedPt_fst_nonconstant :
    (ehvfifExtend ehvfifErrataNodes ehvfifNonconstFixedPt 0).fst = 0 ∧
      (ehvfifExtend ehvfifErrataNodes ehvfifNonconstFixedPt 1).fst = 1 ∧
      (ehvfifExtend ehvfifErrataNodes ehvfifNonconstFixedPt 1).fst ≠
        (ehvfifExtend ehvfifErrataNodes ehvfifNonconstFixedPt 0).fst := by
  have hinterp := mem_ehvfifInterpSpace_iff.mp ehvfifNonconstFixedPt_spec.1
  have h0 : (0 : ℝ) ∈ Icc (ehvfifErrataNodes 0) (ehvfifErrataNodes (Fin.last 2)) := by simp
  have h1 : (1 : ℝ) ∈ Icc (ehvfifErrataNodes 0) (ehvfifErrataNodes (Fin.last 2)) := by simp
  have hv0 : (ehvfifExtend ehvfifErrataNodes ehvfifNonconstFixedPt 0).fst = 0 := by
    rw [ehvfifExtend_of_mem _ _ h0]; simpa using congrArg WithLp.fst (hinterp 0 h0)
  have hv1 : (ehvfifExtend ehvfifErrataNodes ehvfifNonconstFixedPt 1).fst = 1 := by
    rw [ehvfifExtend_of_mem _ _ h1]; simpa using congrArg WithLp.fst (hinterp 1 h1)
  exact ⟨hv0, hv1, by linarith⟩

end ConcreteCarriers

/-! ### Discrepancy 1: Diagonal Specialization in Equation (4.1) and Sharp Repairs -/

section DiscrepancyOneDiagonal

open Set
open scoped NNReal

/-- For any strictly increasing partition $t_0 < \dots < t_N$, any continuous path
$f \in C([t_0, t_N], \mathbb{R}^2)$, any real constant $K$, and any positive exponent $\alpha > 0$,
the strict all-pairs inequality $|f_1(x) - f_1(x')| < K |x - x'|^\alpha$ fails at $x = x' = t_0$. -/
theorem not_forall_strict_holder_fst {N : ℕ} {t : Fin (N + 1) → ℝ} (ht : StrictMono t)
    (f : C(Icc (t 0) (t (Fin.last N)), WithLp 1 (ℝ × ℝ))) (K : ℝ) {α : ℝ} (hα : 0 < α) :
    ¬ ∀ x x' : Icc (t 0) (t (Fin.last N)),
      |(f x).fst - (f x').fst| < K * |x.1 - x'.1| ^ α := by
  intro hall
  let x₀ : Icc (t 0) (t (Fin.last N)) := ⟨t 0, left_mem_Icc.mpr (ht.monotone (Fin.zero_le _))⟩
  have hdiag := hall x₀ x₀
  rw [sub_self, sub_self, abs_zero, Real.zero_rpow hα.ne', mul_zero] at hdiag
  exact lt_irrefl 0 hdiag

/-- Refutation of the all-pairs strict Hölder inequality for `ehvfifExtend` over
$I = [t_0, t_N]$ for every real $K$ and positive $\alpha > 0$. -/
theorem not_forall_strict_holder_ehvfifExtend_fst {N : ℕ} {t : Fin (N + 1) → ℝ}
    (ht : StrictMono t) (f : C(Icc (t 0) (t (Fin.last N)), WithLp 1 (ℝ × ℝ)))
    (K : ℝ) {α : ℝ} (hα : 0 < α) :
    ¬ ∀ x ∈ Icc (t 0) (t (Fin.last N)), ∀ x' ∈ Icc (t 0) (t (Fin.last N)),
      |(ehvfifExtend t f x).fst - (ehvfifExtend t f x').fst| < K * |x - x'| ^ α := by
  intro hall
  have hx₀ : t 0 ∈ Icc (t 0) (t (Fin.last N)) := left_mem_Icc.mpr (ht.monotone (Fin.zero_le _))
  have hdiag := hall (t 0) hx₀ (t 0) hx₀
  rw [sub_self, sub_self, abs_zero, Real.zero_rpow hα.ne', mul_zero] at hdiag
  exact lt_irrefl 0 hdiag

/-- Concrete two-subinterval ($N = 2$) EHVFIF refutation: on the non-constant Read–Bajraktarević
fixed point `ehvfifNonconstFixedPt` (satisfying all EHVFIF standing and strict column-sum
hypotheses), no positive reals $K > 0$ and $\alpha > 0$ satisfy
$|f_1(x) - f_1(x')| < K |x - x'|^\alpha$ for all $x, x' \in [0, 2]$. -/
theorem not_exists_strict_holder_ehvfifNonconstFixedPt :
    ¬ ∃ K : ℝ, 0 < K ∧ ∃ α : ℝ, 0 < α ∧
      ∀ x x' : Icc (ehvfifErrataNodes 0) (ehvfifErrataNodes (Fin.last 2)),
        |(ehvfifNonconstFixedPt x).fst - (ehvfifNonconstFixedPt x').fst| <
          K * |x.1 - x'.1| ^ α := by
  rintro ⟨K, _, α, hα, hall⟩
  exact not_forall_strict_holder_fst strictMono_ehvfifErrataNodes ehvfifNonconstFixedPt K hα hall

/-- Sharp repaired equivalence: for any subset $I \subseteq \mathbb{R}$, function $g : \mathbb{R}
\to \mathbb{R}$, and exponent $\alpha > 0$, existence of $K > 0$ satisfying the non-strict bound
$|g(x) - g(x')| \le K |x - x'|^\alpha$ for all $x, x' \in I$ is equivalent to existence of $K > 0$
satisfying the strict off-diagonal bound $|g(x) - g(x')| < K |x - x'|^\alpha$ for all $x \ne x'$ in
$I$. -/
theorem exists_nonstrict_holder_iff_exists_offDiag_strict_holder (I : Set ℝ) (g : ℝ → ℝ)
    {α : ℝ} (hα : 0 < α) :
    (∃ K : ℝ, 0 < K ∧ ∀ x ∈ I, ∀ x' ∈ I, |g x - g x'| ≤ K * |x - x'| ^ α) ↔
      (∃ K : ℝ, 0 < K ∧ ∀ x ∈ I, ∀ x' ∈ I, x ≠ x' → |g x - g x'| < K * |x - x'| ^ α) := by
  constructor
  · rintro ⟨K, hK, hle⟩
    refine ⟨2 * K, by linarith, fun x hx x' hx' hne ↦ ?_⟩
    have hrpow_pos : 0 < |x - x'| ^ α :=
      Real.rpow_pos_of_pos (abs_pos.mpr (sub_ne_zero.mpr hne)) α
    exact (hle x hx x' hx').trans_lt (by nlinarith)
  · rintro ⟨K, hK, hlt⟩
    refine ⟨K, hK, fun x hx x' hx' ↦ ?_⟩
    rcases eq_or_ne x x' with rfl | hne
    · rw [sub_self, sub_self, abs_zero, Real.zero_rpow hα.ne', mul_zero]
    · exact (hlt x hx x' hx' hne).le

private lemma fifSubInvMap_ehvfifErrataNodes_diff (j : Fin 2) (x y : ℝ) :
    |fifSubInvMap ehvfifErrataNodes j x - fifSubInvMap ehvfifErrataNodes j y| = 2 * |x - y| := by
  have hscale : fifScaleCoeff ehvfifErrataNodes j = 1 / 2 := by
    rw [fifScaleCoeff_apply]; fin_cases j <;> norm_num
  rw [fifSubInvMap_apply, fifSubInvMap_apply, hscale]
  rw [show (ehvfifErrataNodes 0 + (x - ehvfifErrataNodes j.castSucc) / (1 / 2)) -
      (ehvfifErrataNodes 0 + (y - ehvfifErrataNodes j.castSucc) / (1 / 2)) = 2 * (x - y) by ring,
    abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]

private lemma rbOp_preserves_lipschitz_four
    {h : ehvfifEndpointSpace ehvfifErrataNodes ehvfifTentData ehvfifTentData}
    (hh : ∀ x y : Icc (ehvfifErrataNodes 0) (ehvfifErrataNodes (Fin.last 2)),
      dist (h.1 x) (h.1 y) ≤ 4 * |x.1 - y.1|)
    (x y : Icc (ehvfifErrataNodes 0) (ehvfifErrataNodes (Fin.last 2))) :
    dist (ehvfifNonconstRBOp h x) (ehvfifNonconstRBOp h y) ≤ 4 * |x.1 - y.1| := by
  have hbranch : ∀ (j : Fin 2)
      {u v : Icc (ehvfifErrataNodes 0) (ehvfifErrataNodes (Fin.last 2))},
      u.1 ∈ Icc (ehvfifErrataNodes j.castSucc) (ehvfifErrataNodes j.succ) →
      v.1 ∈ Icc (ehvfifErrataNodes j.castSucc) (ehvfifErrataNodes j.succ) →
      dist (ehvfifNonconstRBOp h u) (ehvfifNonconstRBOp h v) ≤ 4 * |u.1 - v.1| := by
    intro j u v hu hv
    let u' : Icc (ehvfifErrataNodes 0) (ehvfifErrataNodes (Fin.last 2)) :=
      ⟨fifSubInvMap ehvfifErrataNodes j u.1,
        fifSubInvMap_mapsTo_Icc strictMono_ehvfifErrataNodes j hu⟩
    let v' : Icc (ehvfifErrataNodes 0) (ehvfifErrataNodes (Fin.last 2)) :=
      ⟨fifSubInvMap ehvfifErrataNodes j v.1,
        fifSubInvMap_mapsTo_Icc strictMono_ehvfifErrataNodes j hv⟩
    let F := ehvfifVerticalMap (ehvfifConstEntry (1 / 8)) (ehvfifConstEntry (1 / 8))
      (ehvfifConstEntry (1 / 8)) (ehvfifConstEntry (1 / 8))
      ehvfifNonlinearScale ehvfifNonlinearScale ehvfifNonconstShiftP ehvfifNonconstShiftQ j
    have hRu : ehvfifNonconstRBOp h u = F u'.1 (h.1 u') :=
      ehvfifConstRBOp_eq_branch _ _ _ _ _ _ h hu
    have hRv : ehvfifNonconstRBOp h v = F v'.1 (h.1 v') :=
      ehvfifConstRBOp_eq_branch _ _ _ _ _ _ h hv
    rw [hRu, hRv]
    have htri := dist_triangle (F u'.1 (h.1 u')) (F u'.1 (h.1 v')) (F v'.1 (h.1 v'))
    have hcol_d := dist_ehvfifVerticalMap_le_column_sum
      (ehvfifConstEntry (1 / 8)) (ehvfifConstEntry (1 / 8))
      (ehvfifConstEntry (1 / 8)) (ehvfifConstEntry (1 / 8))
      ehvfifNonlinearScale ehvfifNonlinearScale ehvfifNonconstShiftP ehvfifNonconstShiftQ
      j u'.1 (h.1 u') (h.1 v')
    simp only [ehvfifConstEntry_apply, ehvfifNonlinearScale_apply] at hcol_d
    rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 8)] at hcol_d
    have hs_le : |realEdelsteinMap (h.1 u').fst - realEdelsteinMap (h.1 v').fst| ≤
        |(h.1 u').fst - (h.1 v').fst| := by
      simpa only [Real.dist_eq] using
        isEdelsteinContractive_realEdelsteinMap.dist_le (h.1 u').fst (h.1 v').fst
    have hr_le : |realEdelsteinMap (h.1 u').snd - realEdelsteinMap (h.1 v').snd| ≤
        |(h.1 u').snd - (h.1 v').snd| := by
      simpa only [Real.dist_eq] using
        isEdelsteinContractive_realEdelsteinMap.dist_le (h.1 u').snd (h.1 v').snd
    have hvert : dist (F u'.1 (h.1 u')) (F u'.1 (h.1 v')) ≤ (1 / 4) * dist (h.1 u') (h.1 v') := by
      dsimp only [F]
      rw [dist_L1_eq_abs_sum (h.1 u') (h.1 v')]
      linarith
    have hspat : dist (F u'.1 (h.1 v')) (F v'.1 (h.1 v')) ≤ |u'.1 - v'.1| := by
      dsimp only [F]
      rw [dist_L1_eq_abs_sum]
      simp only [ehvfifVerticalMap_fst, ehvfifVerticalMap_snd, ehvfifConstEntry_apply,
        ← ehvfifNonconstShiftP_eq_Q]
      have hsub : ∀ a b' c' : ℝ, (a + b') - (a + c') = b' - c' := fun _ _ _ ↦ by ring
      rw [hsub]
      linarith [ehvfifNonconstShiftP_diff_le j u'.1 v'.1]
    have huv' : |u'.1 - v'.1| = 2 * |u.1 - v.1| :=
      fifSubInvMap_ehvfifErrataNodes_diff j u.1 v.1
    linarith [hh u' v']
  wlog hle : x.1 ≤ y.1 generalizing x y
  · rw [dist_comm, abs_sub_comm]; exact this y x (le_of_not_ge hle)
  have hx_bounds : 0 ≤ x.1 ∧ x.1 ≤ 2 :=
    mem_Icc.mp (by simpa only [ehvfifErrataNodes_zero, ehvfifErrataNodes_last] using x.2)
  have hy_bounds : 0 ≤ y.1 ∧ y.1 ≤ 2 :=
    mem_Icc.mp (by simpa only [ehvfifErrataNodes_zero, ehvfifErrataNodes_last] using y.2)
  rcases le_or_gt y.1 1 with hy1 | hy1
  · exact hbranch 0 ⟨hx_bounds.1, hle.trans hy1⟩ ⟨hy_bounds.1, hy1⟩
  · rcases le_or_gt 1 x.1 with hx1 | hx1
    · exact hbranch 1 ⟨hx1, hx_bounds.2⟩ ⟨hx1.trans hle, hy_bounds.2⟩
    · let m1 : Icc (ehvfifErrataNodes 0) (ehvfifErrataNodes (Fin.last 2)) := ⟨1, by simp⟩
      have hm1_0 : m1.1 ∈ Icc (ehvfifErrataNodes (0 : Fin 2).castSucc)
          (ehvfifErrataNodes (0 : Fin 2).succ) := by change (1 : ℝ) ∈ Icc 0 1; norm_num
      have hm1_1 : m1.1 ∈ Icc (ehvfifErrataNodes (1 : Fin 2).castSucc)
          (ehvfifErrataNodes (1 : Fin 2).succ) := by change (1 : ℝ) ∈ Icc 1 2; norm_num
      have hd1 := hbranch 0 ⟨hx_bounds.1, hx1.le⟩ hm1_0
      have hd2 := hbranch 1 hm1_1 ⟨hy1.le, hy_bounds.2⟩
      have htri := dist_triangle (ehvfifNonconstRBOp h x) (ehvfifNonconstRBOp h m1)
        (ehvfifNonconstRBOp h y)
      change dist (ehvfifNonconstRBOp h x) (ehvfifNonconstRBOp h m1) ≤ 4 * |x.1 - 1| at hd1
      change dist (ehvfifNonconstRBOp h m1) (ehvfifNonconstRBOp h y) ≤ 4 * |1 - y.1| at hd2
      rw [abs_of_nonpos (by linarith : x.1 - 1 ≤ 0)] at hd1
      rw [abs_of_nonpos (by linarith : 1 - y.1 ≤ 0)] at hd2
      rw [abs_of_nonpos (by linarith : x.1 - y.1 ≤ 0)]
      linarith

/-- On `ehvfifNonconstFixedPt`, the repaired non-strict Hölder smoothness inequality holds
with $K = 4 > 0$ and $\alpha = 1 \in (0, 1]$ across all $x, x' \in [0, 2]$. -/
theorem nonstrict_holder_ehvfifNonconstFixedPt_fst :
    ∀ x x' : Icc (ehvfifErrataNodes 0) (ehvfifErrataNodes (Fin.last 2)),
      |(ehvfifNonconstFixedPt x).fst - (ehvfifNonconstFixedPt x').fst| ≤
        4 * |x.1 - x'.1| ^ (1 : ℝ) := by
  let I := Icc (ehvfifErrataNodes 0) (ehvfifErrataNodes (Fin.last 2))
  let E := ehvfifEndpointSpace ehvfifErrataNodes ehvfifTentData ehvfifTentData
  let T : E → E := fun h ↦
    ⟨ehvfifNonconstRBOp h,
      ehvfifConstRBOp_mem_endpointSpace ehvfifTentData ehvfifTentData
        (1 / 8) (1 / 8) (1 / 8) (1 / 8) h⟩
  let h₀ : E := ⟨ContinuousMap.const I (WithLp.toLp 1 (0, 0)), by
    rw [mem_ehvfifEndpointSpace_iff]; exact ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩⟩
  have : Nonempty E := ⟨h₀⟩
  have hbanach : IsBanachContraction T :=
    isBanachContraction_ehvfifConstRBOp isStrict_and_invariant_ehvfifNonconst.2.1
  obtain ⟨k, hk⟩ := isBanachContraction_iff_exists_contractingWith.mp hbanach
  have hiter_lip : ∀ (n : ℕ) (x x' : I),
      dist ((T^[n] h₀).1 x) ((T^[n] h₀).1 x') ≤ 4 * |x.1 - x'.1| := by
    intro n
    induction n with
    | zero =>
        intro x x'
        dsimp only [Function.iterate_zero, id_eq, h₀]
        rw [ContinuousMap.const_apply, ContinuousMap.const_apply, dist_self]
        positivity
    | succ n ih =>
        intro x x'
        rw [Function.iterate_succ_apply']
        exact rbOp_preserves_lipschitz_four ih x x'
  have htend : Filter.Tendsto (fun n ↦ T^[n] h₀) Filter.atTop
      (nhds existsUnique_fixedPt_ehvfifNonconstRBOp.choose) := by
    have hfp : hk.fixedPoint T = existsUnique_fixedPt_ehvfifNonconstRBOp.choose :=
      existsUnique_fixedPt_ehvfifNonconstRBOp.choose_spec.2 (hk.fixedPoint T)
        (congrArg Subtype.val hk.fixedPoint_isFixedPt)
    exact hfp ▸ hk.tendsto_iterate_fixedPoint h₀
  intro x x'
  have heval_x : Filter.Tendsto (fun n ↦ (T^[n] h₀).1 x) Filter.atTop
      (nhds (ehvfifNonconstFixedPt x)) :=
    (continuous_eval_const x).tendsto _ |>.comp (continuous_subtype_val.tendsto _ |>.comp htend)
  have heval_x' : Filter.Tendsto (fun n ↦ (T^[n] h₀).1 x') Filter.atTop
      (nhds (ehvfifNonconstFixedPt x')) :=
    (continuous_eval_const x').tendsto _ |>.comp (continuous_subtype_val.tendsto _ |>.comp htend)
  have hdist_le : dist (ehvfifNonconstFixedPt x) (ehvfifNonconstFixedPt x') ≤ 4 * |x.1 - x'.1| :=
    le_of_tendsto (heval_x.dist heval_x') (Filter.Eventually.of_forall fun n ↦ hiter_lip n x x')
  rw [Real.rpow_one]
  have hfst_le : |(ehvfifNonconstFixedPt x).fst - (ehvfifNonconstFixedPt x').fst| ≤
      dist (ehvfifNonconstFixedPt x) (ehvfifNonconstFixedPt x') := by
    rw [dist_L1_eq_abs_sum]
    linarith [abs_nonneg ((ehvfifNonconstFixedPt x).snd - (ehvfifNonconstFixedPt x').snd)]
  exact hfst_le.trans hdist_le

/-- On `ehvfifNonconstFixedPt`, the repaired off-diagonal strict Hölder inequality holds
with $K = 8 > 0$ and $\alpha = 1 \in (0, 1]$ for all $x \ne x'$ in $[0, 2]$. -/
theorem offDiag_strict_holder_ehvfifNonconstFixedPt_fst :
    ∀ x x' : Icc (ehvfifErrataNodes 0) (ehvfifErrataNodes (Fin.last 2)), x ≠ x' →
      |(ehvfifNonconstFixedPt x).fst - (ehvfifNonconstFixedPt x').fst| <
        8 * |x.1 - x'.1| ^ (1 : ℝ) := by
  intro x x' hne
  have hpos : 0 < |x.1 - x'.1| ^ (1 : ℝ) := by
    rw [Real.rpow_one]
    exact abs_pos.mpr (sub_ne_zero.mpr fun h ↦ hne (Subtype.ext h))
  linarith [nonstrict_holder_ehvfifNonconstFixedPt_fst x x']

end DiscrepancyOneDiagonal

/-! ### Discrepancy 2: Exponent Range $\alpha \le 1$ and Repaired Box-Dimension Bounds -/

section BoxDimensionBoundsAndRepair

open Bornology Metric Set

/-- For every nondegenerate closed interval $[a, b] \subseteq \mathbb{R}$ ($a < b$) and every
continuous function $g : \mathbb{R} \to \mathbb{R}$ on $[a, b]$, the upper box-counting dimension
of the planar graph $G(g)$ over $[a, b]$ is at least $1$. -/
theorem one_le_meshUpperBoxDim_planarGraphVec_Icc {a b : ℝ} (hab : a < b) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc a b)) :
    1 ≤ meshUpperBoxDim (planarGraphVec (Icc a b) g) := by
  let G : Set (ℝ × ℝ) := (fun x ↦ (x, g x)) '' Icc a b
  have hG_cpct : IsCompact G := isCompact_Icc.image_of_continuousOn (continuousOn_id.prodMk hg)
  obtain ⟨R, hGR⟩ := (hG_cpct.image continuous_snd).isBounded.subset_closedBall (0 : ℝ)
  have hG_sub : G ⊆ Icc a b ×ˢ Icc (-R) R := by
    rintro _ ⟨x, hx, rfl⟩
    have hxR : g x ∈ closedBall (0 : ℝ) R := hGR ⟨(x, g x), ⟨x, hx, rfl⟩, rfl⟩
    rw [Real.closedBall_eq_Icc, zero_sub, zero_add] at hxR
    exact ⟨hx, hxR⟩
  have hG_fin : HasFiniteUpperBoxDim G :=
    ((hasFiniteUpperBoxDim_Icc a b).prod (hasFiniteUpperBoxDim_Icc (-R) R)).mono hG_sub
  have hproj : Prod.fst '' G = Icc a b := by ext x; simp [G]
  have hle_dim : realUpperBoxDim (Prod.fst '' G) ≤ 1⁻¹ * realUpperBoxDim G :=
    realUpperBoxDim_image_le_of_dist_le_mul_rpow zero_le_one zero_lt_one
      (fun p _ q _ ↦ by
        rw [Real.rpow_one, one_mul]; exact le_max_left (dist p.1 q.1) (dist p.2 q.2)) hG_fin
  rw [hproj, realUpperBoxDim_Icc hab, inv_one, one_mul] at hle_dim
  rwa [meshUpperBoxDim_planarGraphVec hG_cpct.isBounded]

/-- Whenever $a < b$, $g$ is continuous on $[a, b]$, and $\alpha > 1$, the upper box-counting
dimension inequality $\overline{\dim}_{\mathrm{B}}(G(g)) \le 2 - \alpha$ is false. -/
theorem not_meshUpperBoxDim_planarGraphVec_le_two_sub_of_one_lt {a b α : ℝ} (hab : a < b)
    {g : ℝ → ℝ} (hg : ContinuousOn g (Icc a b)) (hα : 1 < α) :
    ¬ meshUpperBoxDim (planarGraphVec (Icc a b) g) ≤ 2 - α := by
  linarith [one_le_meshUpperBoxDim_planarGraphVec_Icc hab hg]

private lemma isBounded_graph_Icc_of_nonstrict_holder {a b K α : ℝ} (hab : a ≤ b) (hK : 0 < K)
    (hα₀ : 0 < α) {g : ℝ → ℝ}
    (hhold : ∀ x ∈ Icc a b, ∀ x' ∈ Icc a b, |g x - g x'| ≤ K * |x - x'| ^ α) :
    IsBounded ((fun x ↦ (x, g x)) '' Icc a b) := by
  have ha_mem : a ∈ Icc a b := left_mem_Icc.mpr hab
  let M : ℝ := K * (b - a) ^ α
  refine ((isBounded_Icc a b).prod (isBounded_Icc (g a - M) (g a + M))).subset ?_
  rintro _ ⟨x, hx, rfl⟩
  have hxa : |x - a| ≤ b - a := by
    rw [abs_of_nonneg (sub_nonneg.mpr hx.1)]; linarith [hx.2]
  have hg_diff : |g x - g a| ≤ M :=
    (hhold x hx a ha_mem).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) hxa hα₀.le) hK.le)
  rw [abs_sub_le_iff] at hg_diff
  exact ⟨hx, by linarith [hg_diff.2], by linarith [hg_diff.1]⟩

/-- Sharp repaired box-dimension upper bound: for any $a \le b$, any $g : \mathbb{R} \to
\mathbb{R}$, any $K > 0$, and any Hölder exponent $\alpha \in (0, 1]$ satisfying
$|g(x) - g(x')| \le K |x - x'|^\alpha$ for all $x, x' \in [a, b]$, the mesh-cube upper box-counting
dimension of $G(g)$ over $[a, b]$ satisfies $\overline{\dim}_{\mathrm{B}}(G(g)) \le 2 - \alpha$. -/
theorem meshUpperBoxDim_planarGraphVec_le_two_sub_of_nonstrict_holder_le_one {a b K α : ℝ}
    (hab : a ≤ b) (hK : 0 < K) (hα₀ : 0 < α) (hα₁ : α ≤ 1) {g : ℝ → ℝ}
    (hhold : ∀ x ∈ Icc a b, ∀ x' ∈ Icc a b, |g x - g x'| ≤ K * |x - x'| ^ α) :
    meshUpperBoxDim (planarGraphVec (Icc a b) g) ≤ 2 - α := by
  let F : Set (Fin 2 → ℝ) := planarGraphVec (Icc a b) g
  have hG_bdd := isBounded_graph_Icc_of_nonstrict_holder hab hK hα₀ hhold
  have hlip_emb : LipschitzWith 1 (fun p : ℝ × ℝ ↦ ![p.1, p.2]) :=
    LipschitzWith.of_dist_le_mul fun p q ↦ by simp [dist_pi_def, Fin.univ_succ, Prod.dist_eq]
  have hF_bdd : IsBounded F := by
    have heq : F = (fun p : ℝ × ℝ ↦ ![p.1, p.2]) '' ((fun x ↦ (x, g x)) '' Icc a b) := by
      dsimp only [F]; rw [planarGraphVec_eq_image_graphOn, Set.graphOn]
    exact heq ▸ hlip_emb.isBounded_image hG_bdd
  let C : ℝ := (b - a + 2) * (2 * K + 2)
  refine meshUpperBoxDim_le_of_rpow hF_bdd (mul_pos (by linarith) (by linarith) : 0 < C)
    (by linarith : 0 ≤ 2 - α) zero_lt_one fun ε hε0 hε1 ↦ ?_
  classical
  let A : Finset ℤ := Finset.Icc ⌈a / ε - 1⌉ ⌊b / ε⌋
  let slice : ℤ → Set ℝ := fun m₀ ↦ Icc a b ∩ Icc ((m₀ : ℝ) * ε) (((m₀ : ℝ) + 1) * ε)
  let B : ℤ → Finset ℤ := fun m₀ ↦
    if hne : (slice m₀).Nonempty then
      Finset.Icc ⌈(g hne.some - K * ε ^ α) / ε - 1⌉ ⌊(g hne.some + K * ε ^ α) / ε⌋
    else ∅
  let T : Finset (Fin 2 → ℤ) := A.biUnion fun m₀ ↦ (B m₀).image fun m₁ ↦ ![m₀, m₁]
  have hsub : {m : Fin 2 → ℤ | (meshCube ε m ∩ F).Nonempty} ⊆ (T : Set (Fin 2 → ℤ)) := by
    rintro m ⟨p, hpm, hpF⟩
    obtain ⟨x, hx, rfl⟩ := mem_planarGraphVec_iff.mp hpF
    rw [mem_meshCube_iff] at hpm
    have hm0 := hpm 0; have hm1 := hpm 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hm0 hm1
    have hm0_A : m 0 ∈ A := by
      have h1 : a / ε ≤ (m 0 : ℝ) + 1 := (div_le_iff₀ hε0).mpr (hx.1.trans hm0.2)
      have hhi : (m 0 : ℝ) ≤ b / ε := (le_div_iff₀ hε0).mpr (hm0.1.trans hx.2)
      exact Finset.mem_Icc.mpr ⟨Int.ceil_le.mpr (by linarith), Int.le_floor.mpr hhi⟩
    have hne : (slice (m 0)).Nonempty := ⟨x, hx, hm0⟩
    have hx₀ := hne.some_mem
    have hdx : |x - hne.some| ≤ ε :=
      abs_sub_le_iff.mpr ⟨by linarith [hm0.2, hx₀.2.1], by linarith [hx₀.2.2, hm0.1]⟩
    have hdg : |g x - g hne.some| ≤ K * ε ^ α :=
      (hhold x hx hne.some hx₀.1).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) hdx hα₀.le) hK.le)
    rw [abs_sub_le_iff] at hdg
    have hm1_B : m 1 ∈ B (m 0) := by
      dsimp only [B]; rw [dite_eq_left hne]
      have h1 : (g hne.some - K * ε ^ α) / ε ≤ (m 1 : ℝ) + 1 :=
        (div_le_iff₀ hε0).mpr (by linarith [hdg.2, hm1.2])
      have hhi : (m 1 : ℝ) ≤ (g hne.some + K * ε ^ α) / ε :=
        (le_div_iff₀ hε0).mpr (by linarith [hm1.1, hdg.1])
      exact Finset.mem_Icc.mpr ⟨Int.ceil_le.mpr (by linarith), Int.le_floor.mpr hhi⟩
    rw [Finset.mem_coe, Finset.mem_biUnion]
    exact ⟨m 0, hm0_A, Finset.mem_image.mpr ⟨m 1, hm1_B, funext fun i ↦ by fin_cases i <;> rfl⟩⟩
  have hcard_Icc_bound : ∀ {u v : ℝ}, u ≤ v →
      ((Finset.Icc ⌈u / ε - 1⌉ ⌊v / ε⌋).card : ℝ) ≤ (v - u) * ε⁻¹ + 2 := by
    intro u v huv
    let p : ℤ := ⌈u / ε - 1⌉; let q : ℤ := ⌊v / ε⌋
    have hp_lt : (p : ℝ) < u / ε := by simpa [p] using Int.ceil_lt_add_one (u / ε - 1)
    have hq_gt : v / ε - 1 < (q : ℝ) := Int.sub_one_lt_floor (v / ε)
    have huv_div : u / ε ≤ v / ε := div_le_div_of_nonneg_right huv hε0.le
    have hpq_int : p < q + 1 := by exact_mod_cast (by linarith : (p : ℝ) < (q : ℝ) + 1)
    have hcard_r : ((Finset.Icc p q).card : ℝ) = (q : ℝ) + 1 - (p : ℝ) := by
      exact_mod_cast Int.card_Icc_of_le p q (by omega)
    rw [hcard_r]
    have hp_ge : u / ε - 1 ≤ (p : ℝ) := Int.le_ceil (u / ε - 1)
    have hq_le : (q : ℝ) ≤ v / ε := Int.floor_le (v / ε)
    calc
      (q : ℝ) + 1 - (p : ℝ) ≤ v / ε + 1 - (u / ε - 1) := by linarith
      _ = (v - u) * ε⁻¹ + 2 := by rw [div_eq_mul_inv, div_eq_mul_inv]; ring
  have hA_le : (A.card : ℝ) ≤ (b - a + 2) * ε⁻¹ := by
    linarith [hcard_Icc_bound hab, (one_le_inv₀ hε0).mpr hε1.le]
  have hB_le : ∀ m₀ : ℤ, ((B m₀).card : ℝ) ≤ (2 * K + 2) * ε ^ (α - 1) := by
    intro m₀
    have h1_rpow : 1 ≤ ε ^ (α - 1) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos hε0 hε1.le (by linarith)
    dsimp only [B]
    split_ifs with hne
    · have hrpow_pos : 0 < K * ε ^ α := mul_pos hK (Real.rpow_pos_of_pos hε0 α)
      have hbase := hcard_Icc_bound
        (by linarith : g hne.some - K * ε ^ α ≤ g hne.some + K * ε ^ α)
      have hsimp : ((g hne.some + K * ε ^ α) - (g hne.some - K * ε ^ α)) * ε⁻¹ =
          2 * K * ε ^ (α - 1) := by
        rw [show (g hne.some + K * ε ^ α) - (g hne.some - K * ε ^ α) = 2 * K * ε ^ α by ring,
          mul_assoc, ← Real.rpow_neg_one ε, ← Real.rpow_add hε0, show α + -1 = α - 1 by ring]
      rw [hsimp] at hbase; linarith
    · rw [Finset.card_empty, Nat.cast_zero]; positivity
  have hT_nat : T.card ≤ ∑ m₀ ∈ A, (B m₀).card :=
    Finset.card_biUnion_le.trans (Finset.sum_le_sum fun m₀ _ ↦ Finset.card_image_le)
  have hT_real : (T.card : ℝ) ≤ C * ε ^ (-(2 - α)) := by
    calc
      (T.card : ℝ) ≤ ∑ m₀ ∈ A, ((B m₀).card : ℝ) := by exact_mod_cast hT_nat
      _ ≤ ∑ _m₀ ∈ A, (2 * K + 2) * ε ^ (α - 1) := Finset.sum_le_sum fun m₀ _ ↦ hB_le m₀
      _ = (A.card : ℝ) * ((2 * K + 2) * ε ^ (α - 1)) := by simp
      _ ≤ ((b - a + 2) * ε⁻¹) * ((2 * K + 2) * ε ^ (α - 1)) :=
          mul_le_mul_of_nonneg_right hA_le (by positivity)
      _ = C * (ε ^ (-1 : ℝ) * ε ^ (α - 1)) := by dsimp only [C]; rw [Real.rpow_neg_one]; ring
      _ = C * ε ^ (-(2 - α)) := by
          rw [← Real.rpow_add hε0, show (-1 : ℝ) + (α - 1) = -(2 - α) by ring]
  have hcount_le : meshCubeCount ε F ≤ T.card := by
    rw [meshCubeCount_def]
    exact (Set.ncard_le_ncard hsub T.finite_toSet).trans_eq (Set.ncard_coe_finset T)
  exact (Nat.cast_le.mpr hcount_le).trans hT_real

/-- Real upper box-counting dimension counterpart on $\mathbb{R} \times \mathbb{R}$: under
$a \le b$, $K > 0$, $\alpha \in (0, 1]$, and $|g(x) - g(x')| \le K |x - x'|^\alpha$ on $[a, b]$,
`Metric.realUpperBoxDim ((fun x ↦ (x, g x)) '' Icc a b) ≤ 2 - α`. -/
theorem realUpperBoxDim_graph_le_two_sub_of_nonstrict_holder_le_one {a b K α : ℝ}
    (hab : a ≤ b) (hK : 0 < K) (hα₀ : 0 < α) (hα₁ : α ≤ 1) {g : ℝ → ℝ}
    (hhold : ∀ x ∈ Icc a b, ∀ x' ∈ Icc a b, |g x - g x'| ≤ K * |x - x'| ^ α) :
    realUpperBoxDim ((fun x ↦ (x, g x)) '' Icc a b) ≤ 2 - α := by
  rw [← meshUpperBoxDim_planarGraphVec (isBounded_graph_Icc_of_nonstrict_holder hab hK hα₀ hhold)]
  exact meshUpperBoxDim_planarGraphVec_le_two_sub_of_nonstrict_holder_le_one
    hab hK hα₀ hα₁ hhold

end BoxDimensionBoundsAndRepair

section DiscrepancyTwoCounterexampleAndNormalization

open Bornology Set

/-- Concrete two-subinterval ($N = 2$) EHVFIF counterexample for $\alpha > 1$: on the unique
Read–Bajraktarević fixed point `ehvfifZeroFirstFixedPt` over $I = [0, 2]$ (whose underlying system
satisfies all EHVFIF standing and strict column-sum hypotheses and whose vector fixed point is
non-constant), there exist $K = 1 > 0$ and $\alpha = 2 > 0$ satisfying both the off-diagonal
strict Hölder inequality and the full non-strict Hölder inequality on $I$, while
$\overline{\dim}_{\mathrm{B}}(G(f_1)) = 1$ and $\overline{\dim}_{\mathrm{B}}(G(f_1)) \le 2 - \alpha$
fails under both `meshUpperBoxDim` and `Metric.realUpperBoxDim`. -/
theorem ehvfifZeroFirstFixedPt_counterexample_boxDim_of_one_lt :
    let I := Icc (ehvfifErrataNodes 0) (ehvfifErrataNodes (Fin.last 2))
    let f₁ : ℝ → ℝ := fun x ↦ (ehvfifExtend ehvfifErrataNodes ehvfifZeroFirstFixedPt x).fst
    ∃ K : ℝ, 0 < K ∧ ∃ α : ℝ, 0 < α ∧
      (∀ x ∈ I, ∀ x' ∈ I, x ≠ x' → |f₁ x - f₁ x'| < K * |x - x'| ^ α) ∧
      (∀ x ∈ I, ∀ x' ∈ I, |f₁ x - f₁ x'| ≤ K * |x - x'| ^ α) ∧
      meshUpperBoxDim (planarGraphVec I f₁) = 1 ∧
      Metric.realUpperBoxDim ((fun x ↦ (x, f₁ x)) '' I) = 1 ∧
      ¬ meshUpperBoxDim (planarGraphVec I f₁) ≤ 2 - α ∧
      ¬ Metric.realUpperBoxDim ((fun x ↦ (x, f₁ x)) '' I) ≤ 2 - α := by
  intro I f₁
  have hf₁_zero : ∀ x ∈ I, f₁ x = 0 := fun x hx ↦ by
    dsimp only [f₁]; rw [ehvfifExtend_of_mem _ _ hx, ehvfifZeroFirstFixedPt_fst]
  have hI_eq : I = Icc (0 : ℝ) 2 := by
    dsimp only [I]; rw [ehvfifErrataNodes_zero, ehvfifErrataNodes_last]
  have hcont : ContinuousOn f₁ I := continuousOn_const.congr fun x hx ↦ hf₁_zero x hx
  have hlo : 1 ≤ meshUpperBoxDim (planarGraphVec I f₁) := by
    rw [hI_eq] at hcont ⊢
    exact one_le_meshUpperBoxDim_planarGraphVec_Icc (by norm_num) hcont
  have hhi : meshUpperBoxDim (planarGraphVec I f₁) ≤ 1 := by
    rw [hI_eq]
    have hle := meshUpperBoxDim_planarGraphVec_le_two_sub_of_nonstrict_holder_le_one
      (a := 0) (b := 2) (K := 1) (α := 1) (g := f₁)
      (by norm_num) zero_lt_one zero_lt_one le_rfl
      (fun x hx x' hx' ↦ by
        rw [hf₁_zero x (hI_eq ▸ hx), hf₁_zero x' (hI_eq ▸ hx'), sub_self, abs_zero]; positivity)
    linarith
  have hdim_mesh : meshUpperBoxDim (planarGraphVec I f₁) = 1 := le_antisymm hhi hlo
  have hG_bdd : IsBounded ((fun x ↦ (x, f₁ x)) '' I) := by
    have hcpct : IsCompact I := by rw [hI_eq]; exact isCompact_Icc
    exact (hcpct.image_of_continuousOn (continuousOn_id.prodMk hcont)).isBounded
  have hdim_real : Metric.realUpperBoxDim ((fun x ↦ (x, f₁ x)) '' I) = 1 := by
    rw [← meshUpperBoxDim_planarGraphVec hG_bdd, hdim_mesh]
  refine ⟨1, zero_lt_one, 2, by norm_num, ?_, ?_, hdim_mesh, hdim_real, ?_, ?_⟩
  · intro x hx x' hx' hne
    rw [hf₁_zero x hx, hf₁_zero x' hx', sub_self, abs_zero, one_mul]
    exact Real.rpow_pos_of_pos (abs_pos.mpr (sub_ne_zero.mpr hne)) 2
  · intro x hx x' hx'
    rw [hf₁_zero x hx, hf₁_zero x' hx', sub_self, abs_zero]; positivity
  · rw [hdim_mesh]; norm_num
  · rw [hdim_real]; norm_num

/-- Repaired exponent normalization on bounded domains: whenever $I \subseteq \mathbb{R}$ is
bounded and $g : \mathbb{R} \to \mathbb{R}$ satisfies $|g(x) - g(x')| \le K |x - x'|^\alpha$ on $I$
for some $K > 0$ and $\alpha > 0$, setting $\alpha' = \min(\alpha, 1) \in (0, 1]$ yields a constant
$K' > 0$ satisfying $|g(x) - g(x')| \le K' |x - x'|^{\alpha'}$ on $I$. -/
theorem exists_holder_exponent_in_Ioc_zero_one {I : Set ℝ} (hI : IsBounded I) {g : ℝ → ℝ}
    {K α : ℝ} (hK : 0 < K) (hα : 0 < α)
    (hhold : ∀ x ∈ I, ∀ x' ∈ I, |g x - g x'| ≤ K * |x - x'| ^ α) :
    ∃ α' : ℝ, 0 < α' ∧ α' ≤ 1 ∧ ∃ K' : ℝ, 0 < K' ∧
      ∀ x ∈ I, ∀ x' ∈ I, |g x - g x'| ≤ K' * |x - x'| ^ α' := by
  rcases le_or_gt α 1 with hα1 | hα1
  · exact ⟨α, hα, hα1, K, hK, hhold⟩
  · obtain ⟨D, hD⟩ := isBounded_iff_forall_norm_le.mp hI
    let M : ℝ := max (2 * D) 1
    have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    refine ⟨1, zero_lt_one, le_rfl, K * M ^ (α - 1), mul_pos hK (Real.rpow_pos_of_pos hM_pos _),
      fun x hx x' hx' ↦ ?_⟩
    rcases eq_or_ne x x' with rfl | hne
    · rw [sub_self, abs_zero]; positivity
    · have hdist_pos : 0 < |x - x'| := abs_pos.mpr (sub_ne_zero.mpr hne)
      have hdist_le : |x - x'| ≤ M := by
        have htri : |x - x'| ≤ |x| + |x'| := abs_sub x x'
        have hxD : |x| ≤ D := by simpa only [Real.norm_eq_abs] using hD x hx
        have hx'D : |x'| ≤ D := by simpa only [Real.norm_eq_abs] using hD x' hx'
        exact (htri.trans (by linarith)).trans (le_max_left _ _)
      have hrpow_le : |x - x'| ^ α ≤ M ^ (α - 1) * |x - x'| ^ (1 : ℝ) := by
        calc
          |x - x'| ^ α = |x - x'| ^ (α - 1) * |x - x'| ^ (1 : ℝ) := by
              rw [← Real.rpow_add hdist_pos, show α - 1 + 1 = α by ring]
          _ ≤ M ^ (α - 1) * |x - x'| ^ (1 : ℝ) :=
              mul_le_mul_of_nonneg_right
                (Real.rpow_le_rpow hdist_pos.le hdist_le (by linarith))
                (Real.rpow_nonneg hdist_pos.le 1)
      calc
        |g x - g x'| ≤ K * |x - x'| ^ α := hhold x hx x' hx'
        _ ≤ K * (M ^ (α - 1) * |x - x'| ^ (1 : ℝ)) := mul_le_mul_of_nonneg_left hrpow_le hK.le
        _ = K * M ^ (α - 1) * |x - x'| ^ (1 : ℝ) := by ring

end DiscrepancyTwoCounterexampleAndNormalization

end Papers.arxiv_2601_15658

end
