module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maksym Levchenko, Olesia Zavarzina, "On the
   plasticity of the unit spheres of $\ell_1$, $\ell_{\infty}$, $c$, and Hilbert spaces",
   arXiv:2605.06622, https://arxiv.org/abs/2605.06622. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_06622.LInftyAndCSphere

/-!
# Counterexamples for Statement and Proof Discrepancies in `arXiv:2605.06622`

This module provides self-contained, compiling counterexamples on the genuine intended carriers
$S_{\ell_\infty}$ (`Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) ∞) 1`) and $S_c$
(`Metric.sphere (0 : SequenceSpace.ConvergentSeq ℝ) 1`) documenting every mathematical discrepancy
recorded in `README.md#formalization-notes` for `arXiv:2605.06622` (`SpheresPlasticity.tex`):

1. **Composition order in $F_1$ (Section 4, line 294)**: The paper defines
   $F_1^{\mathrm{paper}} = T_{F^{-1}(e)} \circ F$ and claims $F_1^{\mathrm{paper}}(e) = e$. On both
   $S_{\ell_\infty}$ and $S_c$, the bijective isometry
   $F(x^0, x^1, x^2, \dots) = (-x^1, x^0, x^2, \dots)$ satisfies
   $(T_{F^{-1}(e)} \circ F)(e) = (-1, -1, 1, \dots) \ne e$, whereas the repaired composition
   $F_1 = F \circ T_{F^{-1}(e)}$ fixes $e$.
2. **Coordinate permutation direction in $P_F$ (Section 4, lines 320–322)**: For
   $F_1(e_k) = e_{\sigma_F(k)}$, the paper sets $(P_F^{\mathrm{paper}}(x))^k = x^{\sigma_F^{-1}(k)}$
   and claims $(P_F^{\mathrm{paper}} \circ F_1)(x) = x$ for every $x \in E$. On the 3-cycle
   isometry $F(x^0, x^1, x^2, x^3, \dots) = (x^2, x^0, x^1, x^3, \dots)$ fixing $e$, we have
   $F_1 = F$, $\sigma_F = (0\;1\;2)$, and $(P_F^{\mathrm{paper}} \circ F_1)(e_0) = e_2 \ne e_0$,
   whereas $(P_F(x))^k = x^{\sigma_F(k)}$ yields $(P_F \circ F_1)(e_k) = e_k$.
3. **Non-convergence of full-support sign vector in Lemma 4.7 (Section 4, line 346)**: In the proof
   of Lemma 4.7 for $X = c$, the paper picks $p \in \mathrm{ext}(B_c)$ with
   $p^j = \mathrm{sgn}(x^j)$ for all $j \in \mathrm{supp}(x)$. For
   $x = (1, -1/2, 1/3, -1/4, \dots) \in S_c$, every coordinate is nonzero so
   $p^j = (-1)^j$, which diverges and thus cannot belong to $c$ (let alone $\mathrm{ext}(B_c)$).
4. **Signed level values and $r_n = 0$ boundary cases in Lemma 4.8 (Section 4, lines 371–396)**:
   - Line 371 asserts that for $x \in M_1$ there exists $r \in (-1, 1)$ with $x^k = r$ for all
     $k \ne N$, omitting absolute values; $x = (1, -1/2, 1/2, 1/2, \dots) \in M_1 \cap S_c$ has
     $|x^k| = 1/2$ for all $k \ge 1$ while no single $r$ satisfies $x^k = r$ for all $k \ge 1$.
   - Lines 373–376 merge $A_{k-1} \sqcup A_k$ at $\frac{1}{2}(r_{k-1} + r_k)$ when $n = 2$ and
     $r_2 = 0$; on $x = (1, 1/2, 0, 0, \dots) \in M_2 \cap S_c$, the merged sequence $\tilde{x}$
     equals $0$ on $k \ge 2$ because $\mathrm{sgn}(0) = 0$, leaving two distinct levels $\{1/4, 0\}$
     outside $\{0\}$ so $\tilde{x} \notin M_1$.
   - Lines 393–396 set $\tilde{p}^j = \mathrm{sgn}(p^j)$ and
     $\tilde{p}^l = (\lambda + \varepsilon)\,\mathrm{sgn}(x^l)$ on
     $A_0 \sqcup A_1 \sqcup (A_2 \setminus \{j\})$; when $r_2 = 0$ on
     $p = (1, 3/4, 0, 0, \dots) \in M_2 \cap S_c$ with $j = 2 \in A_2$ and $\varepsilon = 1/8$,
     $\mathrm{sgn}(0) = 0$ gives $\tilde{p} = (7/8, 7/8, 0, 0, \dots)$, so
     $\|\tilde{p}\|_\infty = 7/8 < 1$ and $\tilde{p} \notin S_X$.

## Main declarations

- `Papers.arxiv_2605_06622.erratum_F1_paper_order_lInfty`,
  `Papers.arxiv_2605_06622.erratum_F1_paper_order_convergentSeq`: disproof of
  $(T_{F^{-1}(e)} \circ F)(e) = e$ on $S_{\ell_\infty}$ and $S_c$.
- `Papers.arxiv_2605_06622.erratum_PF_paper_direction_lInfty`,
  `Papers.arxiv_2605_06622.erratum_PF_paper_direction_convergentSeq`: disproof of
  $(P_F^{\mathrm{paper}} \circ F_1)(e_0) = e_0$ on $S_{\ell_\infty}$ and $S_c$.
- `Papers.arxiv_2605_06622.erratum_linf7_no_extremePoint_matching_signs_in_c`: disproof of the
  existence of $p \in \mathrm{ext}(B_c)$ matching $\mathrm{sgn}(x^j)$ on $\mathrm{supp}(x)$ for an
  alternating sequence in $S_c$.
- `Papers.arxiv_2605_06622.erratum_lem_main_M1_not_constant_without_abs`: counterexample in
  $M_1 \cap S_c$ showing $x^k = r$ fails without $|x^k| = r$.
- `Papers.arxiv_2605_06622.erratum_lem_main_xtilde_not_in_M1_when_r2_zero`: counterexample in
  $M_2 \cap S_c$ with $r_2 = 0$ where the paper's $\tilde{x}$ fails to lie in $M_1$.
- `Papers.arxiv_2605_06622.erratum_lem_main_ptilde_not_on_sphere_when_rn_zero`: counterexample in
  $M_2 \cap S_c$ with $r_2 = 0$ where the paper's $\tilde{p}$ has norm $7/8 < 1$.

## Source correspondence

- `SpheresPlasticity.tex`, Section 4: lines 294,
  320–322, 346, 371, 373–376, and 393–396.

## Formalization Notes

See `README.md#formalization-notes` for full mathematical exposition of each item.
-/

public section

namespace Papers.arxiv_2605_06622

open Filter Function Set Metric
open scoped ENNReal NNReal Topology

/-! ### 1. Composition Order in $F_1 = F \circ T_{F^{-1}(e)}$ vs. $T_{F^{-1}(e)} \circ F$ -/

section ErratumF1Order

private noncomputable def swapNegZeroOneLp (x : lp (fun _ : ℕ ↦ ℝ) ∞) : lp (fun _ : ℕ ↦ ℝ) ∞ :=
  ⟨fun k ↦ if k = 0 then -(x 1) else if k = 1 then x 0 else x k,
    memℓp_infty ⟨‖x‖, by
      rintro _ ⟨k, rfl⟩
      dsimp only
      split_ifs
      · rw [norm_neg]; exact lp.norm_apply_le_norm ENNReal.top_ne_zero x 1
      · exact lp.norm_apply_le_norm ENNReal.top_ne_zero x 0
      · exact lp.norm_apply_le_norm ENNReal.top_ne_zero x k⟩⟩

private noncomputable def swapNegZeroOneInvLp (x : lp (fun _ : ℕ ↦ ℝ) ∞) : lp (fun _ : ℕ ↦ ℝ) ∞ :=
  ⟨fun k ↦ if k = 0 then x 1 else if k = 1 then -(x 0) else x k,
    memℓp_infty ⟨‖x‖, by
      rintro _ ⟨k, rfl⟩
      dsimp only
      split_ifs
      · exact lp.norm_apply_le_norm ENNReal.top_ne_zero x 1
      · rw [norm_neg]; exact lp.norm_apply_le_norm ENNReal.top_ne_zero x 0
      · exact lp.norm_apply_le_norm ENNReal.top_ne_zero x k⟩⟩

private lemma norm_swapNegZeroOneLp (x : lp (fun _ : ℕ ↦ ℝ) ∞) :
    ‖swapNegZeroOneLp x‖ = ‖x‖ := by
  apply le_antisymm
  · refine lp.norm_le_of_forall_le (norm_nonneg x) fun k ↦ ?_
    change ‖if k = 0 then -(x 1) else if k = 1 then x 0 else x k‖ ≤ ‖x‖
    split_ifs
    · rw [norm_neg]; exact lp.norm_apply_le_norm ENNReal.top_ne_zero x 1
    · exact lp.norm_apply_le_norm ENNReal.top_ne_zero x 0
    · exact lp.norm_apply_le_norm ENNReal.top_ne_zero x k
  · refine lp.norm_le_of_forall_le (norm_nonneg _) fun k ↦ ?_
    by_cases hk0 : k = 0
    · subst hk0
      simpa [swapNegZeroOneLp] using
        lp.norm_apply_le_norm ENNReal.top_ne_zero (swapNegZeroOneLp x) 1
    · by_cases hk1 : k = 1
      · subst hk1
        have h := lp.norm_apply_le_norm ENNReal.top_ne_zero (swapNegZeroOneLp x) 0
        simpa [swapNegZeroOneLp] using h
      · simpa [swapNegZeroOneLp, hk0, hk1] using
          lp.norm_apply_le_norm ENNReal.top_ne_zero (swapNegZeroOneLp x) k

private lemma swapNegZeroOne_mem_sub {X : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) ∞)}
    (hX : IsPiecewiseSeqSubspace X) {x : lp (fun _ : ℕ ↦ ℝ) ∞} (hx : x ∈ X) :
    swapNegZeroOneLp x ∈ X ∧ swapNegZeroOneInvLp x ∈ X := by
  have he0 := ((isPiecewiseSeqSubspace_iff X).mp hX).1 0
  have he1 := ((isPiecewiseSeqSubspace_iff X).mp hX).1 1
  have h1 : swapNegZeroOneLp x =
      x + (-x 1 - x 0) • lp.single (E := fun _ : ℕ ↦ ℝ) ∞ 0 1 +
        (x 0 - x 1) • lp.single (E := fun _ : ℕ ↦ ℝ) ∞ 1 1 := by
    ext k
    simp only [swapNegZeroOneLp, lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, lp.single_apply, Pi.single_apply]
    by_cases hk0 : k = 0
    · subst hk0; simp
    · by_cases hk1 : k = 1
      · subst hk1; simp
      · simp [hk0, hk1]
  have h2 : swapNegZeroOneInvLp x =
      x + (x 1 - x 0) • lp.single (E := fun _ : ℕ ↦ ℝ) ∞ 0 1 +
        (-x 0 - x 1) • lp.single (E := fun _ : ℕ ↦ ℝ) ∞ 1 1 := by
    ext k
    simp only [swapNegZeroOneInvLp, lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, lp.single_apply, Pi.single_apply]
    by_cases hk0 : k = 0
    · subst hk0; simp
    · by_cases hk1 : k = 1
      · subst hk1; simp
      · simp [hk0, hk1]
  exact ⟨h1 ▸ X.add_mem (X.add_mem hx (X.smul_mem _ he0)) (X.smul_mem _ he1),
    h2 ▸ X.add_mem (X.add_mem hx (X.smul_mem _ he0)) (X.smul_mem _ he1)⟩

private noncomputable def swapNegSubSphere {X : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) ∞)}
    (hX : IsPiecewiseSeqSubspace X) (x : Metric.sphere (0 : X) 1) : Metric.sphere (0 : X) 1 :=
  ⟨⟨swapNegZeroOneLp x.1, (swapNegZeroOne_mem_sub hX x.1.2).1⟩, by
    rw [mem_sphere_zero_iff_norm]
    change ‖swapNegZeroOneLp (x.1 : lp (fun _ : ℕ ↦ ℝ) ∞)‖ = 1
    rw [norm_swapNegZeroOneLp]
    exact mem_sphere_zero_iff_norm.mp x.2⟩

private lemma swapNegSubSphere_bijective_isometry {X : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) ∞)}
    (hX : IsPiecewiseSeqSubspace X) :
    Function.Bijective (swapNegSubSphere hX) ∧ Isometry (swapNegSubSphere hX) := by
  have hiso : Isometry (swapNegSubSphere hX) := Isometry.of_dist_eq fun x y ↦ by
    rw [Subtype.dist_eq, dist_eq_norm, Subtype.dist_eq, dist_eq_norm]
    change ‖swapNegZeroOneLp (x.1 : lp (fun _ : ℕ ↦ ℝ) ∞) - swapNegZeroOneLp y.1‖ =
      ‖(x.1 : lp (fun _ : ℕ ↦ ℝ) ∞) - y.1‖
    have hdiff : swapNegZeroOneLp (x.1 : lp (fun _ : ℕ ↦ ℝ) ∞) - swapNegZeroOneLp y.1 =
        swapNegZeroOneLp ((x.1 : lp (fun _ : ℕ ↦ ℝ) ∞) - y.1) := by
      ext k; simp only [swapNegZeroOneLp, lp.coeFn_sub, Pi.sub_apply]; split_ifs <;> ring
    rw [hdiff, norm_swapNegZeroOneLp]
  refine ⟨⟨hiso.injective, fun y ↦ ?_⟩, hiso⟩
  have hinv_norm : ‖swapNegZeroOneInvLp (y.1 : lp (fun _ : ℕ ↦ ℝ) ∞)‖ = 1 := by
    have h2 : swapNegZeroOneLp (swapNegZeroOneInvLp (y.1 : lp (fun _ : ℕ ↦ ℝ) ∞)) = y.1 := by
      ext k
      change (if k = 0 then -(swapNegZeroOneInvLp y.1 1)
        else if k = 1 then swapNegZeroOneInvLp y.1 0
        else swapNegZeroOneInvLp y.1 k) = (y.1 : lp (fun _ : ℕ ↦ ℝ) ∞) k
      by_cases hk0 : k = 0
      · subst hk0; simp [swapNegZeroOneInvLp]
      · by_cases hk1 : k = 1
        · subst hk1; simp [swapNegZeroOneInvLp]
        · simp [swapNegZeroOneInvLp, hk0, hk1]
    rw [← norm_swapNegZeroOneLp, h2]
    exact mem_sphere_zero_iff_norm.mp y.2
  refine ⟨⟨⟨swapNegZeroOneInvLp y.1, (swapNegZeroOne_mem_sub hX y.1.2).2⟩,
    mem_sphere_zero_iff_norm.mpr hinv_norm⟩, ?_⟩
  apply Subtype.ext; apply Subtype.ext; ext k
  by_cases hk0 : k = 0
  · subst hk0; simp [swapNegSubSphere, swapNegZeroOneLp, swapNegZeroOneInvLp]
  · by_cases hk1 : k = 1
    · subst hk1; simp [swapNegSubSphere, swapNegZeroOneLp, swapNegZeroOneInvLp]
    · simp [swapNegSubSphere, swapNegZeroOneLp, swapNegZeroOneInvLp, hk0, hk1]

/-- Disproof of the post-composed normalization order $T_{F^{-1}(e)} \circ F$ on
$S_{\ell_\infty}$: there exists a bijective isometry $F : S_{\ell_\infty} \to S_{\ell_\infty}$ for
which $(T_{F^{-1}(e)} \circ F)(e) \ne e$. -/
theorem erratum_F1_paper_order_lInfty :
    ∃ (F : Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) ∞) 1 →
        Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) ∞) 1)
      (hbij : Function.Bijective F),
      Isometry F ∧
      ∀ (ha : (((Equiv.ofBijective F hbij).symm lInftyConstOneSphere :
          Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) ∞) 1) : lp (fun _ : ℕ ↦ ℝ) ∞) ∈
        (Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) ∞) 1).extremePoints ℝ),
        lInftySignMulSphereIsometry ha (F lInftyConstOneSphere) ≠ lInftyConstOneSphere := by
  let G := swapNegSubSphere isPiecewiseSeqSubspace_top
  obtain ⟨hG_bij, hG_iso⟩ := swapNegSubSphere_bijective_isometry isPiecewiseSeqSubspace_top
  let F : Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) ∞) 1 →
      Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) ∞) 1 :=
    fun x ↦ topSphereIsometryEquiv (G (topSphereIsometryEquiv.symm x))
  have hbij : Function.Bijective F :=
    topSphereIsometryEquiv.bijective.comp (hG_bij.comp topSphereIsometryEquiv.symm.bijective)
  have hiso : Isometry F :=
    topSphereIsometryEquiv.isometry.comp (hG_iso.comp topSphereIsometryEquiv.symm.isometry)
  refine ⟨F, hbij, hiso, fun ha heq ↦ ?_⟩
  let a := (Equiv.ofBijective F hbij).symm lInftyConstOneSphere
  have hFa : F a = lInftyConstOneSphere := (Equiv.ofBijective F hbij).apply_symm_apply _
  have ha1 : (a : lp (fun _ : ℕ ↦ ℝ) ∞) 1 = -1 := by
    have hc := congrArg (fun v : Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) ∞) 1 ↦
      (v : lp (fun _ : ℕ ↦ ℝ) ∞) 0) hFa
    dsimp only [F, G] at hc
    rw [coe_topSphereIsometryEquiv, coe_lInftyConstOneSphere, lInftyConstOne_apply] at hc
    change swapNegZeroOneLp ((topSphereIsometryEquiv.symm a).1 : lp (fun _ : ℕ ↦ ℝ) ∞) 0 = 1 at hc
    rw [coe_topSphereIsometryEquiv_symm] at hc
    change -((a : lp (fun _ : ℕ ↦ ℝ) ∞) 1) = 1 at hc
    linarith
  have hc1 := congrArg (fun v : Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) ∞) 1 ↦
    (v : lp (fun _ : ℕ ↦ ℝ) ∞) 1) heq
  have hFe1 : (F lInftyConstOneSphere : lp (fun _ : ℕ ↦ ℝ) ∞) 1 = 1 := by
    simp [F, G, swapNegSubSphere, swapNegZeroOneLp]
  rw [lInftySignMulSphereIsometry_apply, ha1, hFe1, coe_lInftyConstOneSphere,
    lInftyConstOne_apply] at hc1
  norm_num at hc1

/-- Disproof of the post-composed normalization order $T_{F^{-1}(e)} \circ F$ on $S_c$: there
exists a bijective isometry $F : S_c \to S_c$ for which $(T_{F^{-1}(e)} \circ F)(e) \ne e$. -/
theorem erratum_F1_paper_order_convergentSeq :
    ∃ (F : Metric.sphere (0 : SequenceSpace.ConvergentSeq ℝ) 1 →
        Metric.sphere (0 : SequenceSpace.ConvergentSeq ℝ) 1)
      (hbij : Function.Bijective F),
      Isometry F ∧
      ∀ (ha : ((Equiv.ofBijective F hbij).symm convergentSeqConstOneSphere).1 ∈
        (Metric.closedBall (0 : SequenceSpace.ConvergentSeq ℝ) 1).extremePoints ℝ),
        convergentSeqSignMulSphereIsometry ha (F convergentSeqConstOneSphere) ≠
          convergentSeqConstOneSphere := by
  let F := swapNegSubSphere isPiecewiseSeqSubspace_convergentSeq
  obtain ⟨hbij, hiso⟩ := swapNegSubSphere_bijective_isometry isPiecewiseSeqSubspace_convergentSeq
  refine ⟨F, hbij, hiso, fun ha heq ↦ ?_⟩
  let a := (Equiv.ofBijective F hbij).symm convergentSeqConstOneSphere
  have hFa : F a = convergentSeqConstOneSphere := (Equiv.ofBijective F hbij).apply_symm_apply _
  have ha1 : (a.1 : lp (fun _ : ℕ ↦ ℝ) ∞) 1 = -1 := by
    have hc := congrArg (fun v : Metric.sphere (0 : SequenceSpace.ConvergentSeq ℝ) 1 ↦
      (v.1 : lp (fun _ : ℕ ↦ ℝ) ∞) 0) hFa
    rw [coe_convergentSeqConstOneSphere, lInftyConstOne_apply] at hc
    change -((a.1 : lp (fun _ : ℕ ↦ ℝ) ∞) 1) = 1 at hc
    linarith
  have hc1 := congrArg (fun v : Metric.sphere (0 : SequenceSpace.ConvergentSeq ℝ) 1 ↦
    (v.1 : lp (fun _ : ℕ ↦ ℝ) ∞) 1) heq
  have hFe1 : ((F convergentSeqConstOneSphere).1 : lp (fun _ : ℕ ↦ ℝ) ∞) 1 = 1 := by
    simp [F, swapNegSubSphere, swapNegZeroOneLp]
  rw [convergentSeqSignMulSphereIsometry_apply, ha1, hFe1, coe_convergentSeqConstOneSphere,
    lInftyConstOne_apply] at hc1
  norm_num at hc1

end ErratumF1Order

/-! ### 2. Permutation Direction in $P_F(x)^k = x^{\sigma_F^{-1}(k)}$ vs. $x^{\sigma_F(k)}$ -/

section ErratumPFDirection

private def threeCyclePerm : Equiv.Perm ℕ :=
  Equiv.swap 0 1 * Equiv.swap 1 2

private lemma threeCyclePerm_zero : threeCyclePerm 0 = 1 := by decide
private lemma threeCyclePerm_symm_zero : threeCyclePerm.symm 0 = 2 := by decide

private noncomputable def threeCycleSubSphere {X : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) ∞)}
    (hX : IsPiecewiseSeqSubspace X) (x : Metric.sphere (0 : X) 1) : Metric.sphere (0 : X) 1 :=
  ⟨⟨lInftyPermute threeCyclePerm x.1,
    ((isPiecewiseSeqSubspace_iff X).mp hX).2.2.2.1 threeCyclePerm x.1 x.1.2⟩, by
    rw [mem_sphere_zero_iff_norm]
    change ‖lInftyPermute threeCyclePerm (x.1 : lp (fun _ : ℕ ↦ ℝ) ∞)‖ = 1
    rw [norm_lInftyPermute]
    exact mem_sphere_zero_iff_norm.mp x.2⟩

private lemma threeCycleSubSphere_bijective_isometry {X : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) ∞)}
    (hX : IsPiecewiseSeqSubspace X) :
    Function.Bijective (threeCycleSubSphere hX) ∧ Isometry (threeCycleSubSphere hX) := by
  have hiso : Isometry (threeCycleSubSphere hX) := Isometry.of_dist_eq fun x y ↦ by
    rw [Subtype.dist_eq, dist_eq_norm, Subtype.dist_eq, dist_eq_norm]
    change ‖lInftyPermute threeCyclePerm (x.1 : lp (fun _ : ℕ ↦ ℝ) ∞) -
      lInftyPermute threeCyclePerm y.1‖ = ‖(x.1 : lp (fun _ : ℕ ↦ ℝ) ∞) - y.1‖
    have hdiff : lInftyPermute threeCyclePerm (x.1 : lp (fun _ : ℕ ↦ ℝ) ∞) -
        lInftyPermute threeCyclePerm y.1 =
        lInftyPermute threeCyclePerm ((x.1 : lp (fun _ : ℕ ↦ ℝ) ∞) - y.1) := by
      ext k; simp [lInftyPermute_apply]
    rw [hdiff, norm_lInftyPermute]
  refine ⟨⟨hiso.injective, fun y ↦ ?_⟩, hiso⟩
  refine ⟨⟨⟨lInftyPermute threeCyclePerm.symm y.1,
      ((isPiecewiseSeqSubspace_iff X).mp hX).2.2.2.1 threeCyclePerm.symm y.1 y.1.2⟩, by
      rw [mem_sphere_zero_iff_norm]
      change ‖lInftyPermute threeCyclePerm.symm (y.1 : lp (fun _ : ℕ ↦ ℝ) ∞)‖ = 1
      rw [norm_lInftyPermute]
      exact mem_sphere_zero_iff_norm.mp y.2⟩, ?_⟩
  apply Subtype.ext; apply Subtype.ext; ext k
  simp [threeCycleSubSphere, lInftyPermute_apply]

/-- Disproof of the inverse permutation direction $x \mapsto (x^{\sigma_F^{-1}(k)})$ on
$S_{\ell_\infty}$: for the 3-cycle coordinate isometry, applying `lInftyPermute σ_F` to $F_1(e_0)$
sends $e_0$ to $e_2 \ne e_0$. -/
theorem erratum_PF_paper_direction_lInfty :
    ∃ (F : Metric.sphere (0 : (⊤ : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) ∞))) 1 →
        Metric.sphere (0 : (⊤ : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) ∞))) 1)
      (hbij : Function.Bijective F)
      (hne : ∀ x y, dist (F x) (F y) ≤ dist x y),
      Isometry F ∧
      lInftyPermute (subBasisPerm isPiecewiseSeqSubspace_top hbij hne)
        ((subNormalizedMap isPiecewiseSeqSubspace_top hbij hne
          (subBasisSphere isPiecewiseSeqSubspace_top 0)).1 : lp (fun _ : ℕ ↦ ℝ) ∞) ≠
        ((subBasisSphere isPiecewiseSeqSubspace_top 0).1 : lp (fun _ : ℕ ↦ ℝ) ∞) := by
  let F := threeCycleSubSphere isPiecewiseSeqSubspace_top
  obtain ⟨hbij, hiso⟩ := threeCycleSubSphere_bijective_isometry isPiecewiseSeqSubspace_top
  have hne : ∀ x y, dist (F x) (F y) ≤ dist x y := fun x y ↦ (hiso.dist_eq x y).le
  refine ⟨F, hbij, hne, hiso, ?_⟩
  have hFe : F (subConstOneSphere isPiecewiseSeqSubspace_top) =
      subConstOneSphere isPiecewiseSeqSubspace_top := by
    apply Subtype.ext; apply Subtype.ext; ext k
    simp [F, threeCycleSubSphere, lInftyPermute_apply, coe_subConstOneSphere]
  have hsymm_e : (Equiv.ofBijective F hbij).symm (subConstOneSphere isPiecewiseSeqSubspace_top) =
      subConstOneSphere isPiecewiseSeqSubspace_top := by
    apply (Equiv.ofBijective F hbij).injective
    rw [(Equiv.ofBijective F hbij).apply_symm_apply]
    exact hFe.symm
  have hF1_e0 : subNormalizedMap isPiecewiseSeqSubspace_top hbij hne
      (subBasisSphere isPiecewiseSeqSubspace_top 0) =
      subBasisSphere isPiecewiseSeqSubspace_top 1 := by
    rw [subNormalizedMap_eq_of_symm_constOne isPiecewiseSeqSubspace_top hbij hne hsymm_e]
    apply Subtype.ext; apply Subtype.ext; ext k
    rw [coe_subBasisSphere]
    change (F (subBasisSphere isPiecewiseSeqSubspace_top 0)).1.1 k = _
    simp only [F, threeCycleSubSphere, lInftyPermute_apply, coe_subBasisSphere, lp.single_apply,
      Pi.single_apply]
    have hk_iff : threeCyclePerm.symm k = 0 ↔ k = 1 := by
      constructor
      · intro h; rw [← threeCyclePerm.apply_symm_apply k, h, threeCyclePerm_zero]
      · rintro rfl; exact threeCyclePerm.symm_apply_eq.mpr threeCyclePerm_zero.symm
    simp [hk_iff]
  have hF1_e1 : subNormalizedMap isPiecewiseSeqSubspace_top hbij hne
      (subBasisSphere isPiecewiseSeqSubspace_top 1) =
      subBasisSphere isPiecewiseSeqSubspace_top 2 := by
    rw [subNormalizedMap_eq_of_symm_constOne isPiecewiseSeqSubspace_top hbij hne hsymm_e]
    apply Subtype.ext; apply Subtype.ext; ext k
    rw [coe_subBasisSphere]
    change (F (subBasisSphere isPiecewiseSeqSubspace_top 1)).1.1 k = _
    simp only [F, threeCycleSubSphere, lInftyPermute_apply, coe_subBasisSphere, lp.single_apply,
      Pi.single_apply]
    have hk_iff : threeCyclePerm.symm k = 1 ↔ k = 2 := by
      constructor
      · intro h
        rw [← threeCyclePerm.apply_symm_apply k, h]
        decide
      · rintro rfl; decide
    simp [hk_iff]
  have hσ0 : subBasisPerm isPiecewiseSeqSubspace_top hbij hne 0 = 1 := by
    have hb := subNormalizedMap_basis isPiecewiseSeqSubspace_top hbij hne 0
    rw [hF1_e0] at hb
    by_contra hne1
    have hc := congrArg (fun v : Metric.sphere (0 : (⊤ : Submodule ℝ (lp _ ∞))) 1 ↦
      (v.1 : lp (fun _ : ℕ ↦ ℝ) ∞) 1) hb
    simp [coe_subBasisSphere, lp.single_apply, Pi.single_eq_of_ne (M := fun _ : ℕ ↦ ℝ)
      (Ne.symm hne1)] at hc
  have hσ1 : subBasisPerm isPiecewiseSeqSubspace_top hbij hne 1 = 2 := by
    have hb := subNormalizedMap_basis isPiecewiseSeqSubspace_top hbij hne 1
    rw [hF1_e1] at hb
    by_contra hne2
    have hc := congrArg (fun v : Metric.sphere (0 : (⊤ : Submodule ℝ (lp _ ∞))) 1 ↦
      (v.1 : lp (fun _ : ℕ ↦ ℝ) ∞) 2) hb
    simp [coe_subBasisSphere, lp.single_apply, Pi.single_eq_of_ne (M := fun _ : ℕ ↦ ℝ)
      (Ne.symm hne2)] at hc
  intro heq
  rw [subNormalizedMap_basis, hσ0, coe_subBasisSphere, coe_subBasisSphere] at heq
  have hc0 := congrArg (fun v : lp (fun _ : ℕ ↦ ℝ) ∞ ↦ v 0) heq
  simp only [lInftyPermute_apply, lp.single_apply, Pi.single_eq_same] at hc0
  have hsym0_ne1 : (subBasisPerm isPiecewiseSeqSubspace_top hbij hne).symm 0 ≠ 1 := by
    intro h1
    have happ := congrArg (subBasisPerm isPiecewiseSeqSubspace_top hbij hne) h1
    rw [(subBasisPerm isPiecewiseSeqSubspace_top hbij hne).apply_symm_apply, hσ1] at happ
    omega
  rw [Pi.single_eq_of_ne (M := fun _ : ℕ ↦ ℝ) hsym0_ne1] at hc0
  norm_num at hc0

/-- Disproof of the inverse permutation direction $x \mapsto (x^{\sigma_F^{-1}(k)})$ on $S_c$: for
the 3-cycle coordinate isometry, applying `lInftyPermute σ_F` to $F_1(e_0)$ does not fix $e_0$. -/
theorem erratum_PF_paper_direction_convergentSeq :
    ∃ (F : Metric.sphere (0 : SequenceSpace.ConvergentSeq ℝ) 1 →
        Metric.sphere (0 : SequenceSpace.ConvergentSeq ℝ) 1)
      (hbij : Function.Bijective F)
      (hne : ∀ x y, dist (F x) (F y) ≤ dist x y),
      Isometry F ∧
      lInftyPermute (subBasisPerm isPiecewiseSeqSubspace_convergentSeq hbij hne)
        ((subNormalizedMap isPiecewiseSeqSubspace_convergentSeq hbij hne
          (convergentSeqBasisSphere 0)).1 : lp (fun _ : ℕ ↦ ℝ) ∞) ≠
        ((convergentSeqBasisSphere 0).1 : lp (fun _ : ℕ ↦ ℝ) ∞) := by
  let F := threeCycleSubSphere isPiecewiseSeqSubspace_convergentSeq
  obtain ⟨hbij, hiso⟩ := threeCycleSubSphere_bijective_isometry isPiecewiseSeqSubspace_convergentSeq
  have hne : ∀ x y, dist (F x) (F y) ≤ dist x y := fun x y ↦ (hiso.dist_eq x y).le
  refine ⟨F, hbij, hne, hiso, ?_⟩
  have hFe : F (subConstOneSphere isPiecewiseSeqSubspace_convergentSeq) =
      subConstOneSphere isPiecewiseSeqSubspace_convergentSeq := by
    apply Subtype.ext; apply Subtype.ext; ext k
    simp [F, threeCycleSubSphere, lInftyPermute_apply, coe_subConstOneSphere]
  have hsymm_e : (Equiv.ofBijective F hbij).symm
      (subConstOneSphere isPiecewiseSeqSubspace_convergentSeq) =
      subConstOneSphere isPiecewiseSeqSubspace_convergentSeq := by
    apply (Equiv.ofBijective F hbij).injective
    rw [(Equiv.ofBijective F hbij).apply_symm_apply]
    exact hFe.symm
  have hF1_e0 : subNormalizedMap isPiecewiseSeqSubspace_convergentSeq hbij hne
      (subBasisSphere isPiecewiseSeqSubspace_convergentSeq 0) =
      subBasisSphere isPiecewiseSeqSubspace_convergentSeq 1 := by
    rw [subNormalizedMap_eq_of_symm_constOne isPiecewiseSeqSubspace_convergentSeq hbij hne hsymm_e]
    apply Subtype.ext; apply Subtype.ext; ext k
    rw [coe_subBasisSphere]
    change (F (subBasisSphere isPiecewiseSeqSubspace_convergentSeq 0)).1.1 k = _
    simp only [F, threeCycleSubSphere, lInftyPermute_apply, coe_subBasisSphere, lp.single_apply,
      Pi.single_apply]
    have hk_iff : threeCyclePerm.symm k = 0 ↔ k = 1 := by
      constructor
      · intro h; rw [← threeCyclePerm.apply_symm_apply k, h, threeCyclePerm_zero]
      · rintro rfl; exact threeCyclePerm.symm_apply_eq.mpr threeCyclePerm_zero.symm
    simp [hk_iff]
  have hF1_e1 : subNormalizedMap isPiecewiseSeqSubspace_convergentSeq hbij hne
      (subBasisSphere isPiecewiseSeqSubspace_convergentSeq 1) =
      subBasisSphere isPiecewiseSeqSubspace_convergentSeq 2 := by
    rw [subNormalizedMap_eq_of_symm_constOne isPiecewiseSeqSubspace_convergentSeq hbij hne hsymm_e]
    apply Subtype.ext; apply Subtype.ext; ext k
    rw [coe_subBasisSphere]
    change (F (subBasisSphere isPiecewiseSeqSubspace_convergentSeq 1)).1.1 k = _
    simp only [F, threeCycleSubSphere, lInftyPermute_apply, coe_subBasisSphere, lp.single_apply,
      Pi.single_apply]
    have hk_iff : threeCyclePerm.symm k = 1 ↔ k = 2 := by
      constructor
      · intro h; rw [← threeCyclePerm.apply_symm_apply k, h]; decide
      · rintro rfl; decide
    simp [hk_iff]
  have hσ0 : subBasisPerm isPiecewiseSeqSubspace_convergentSeq hbij hne 0 = 1 := by
    have hb := subNormalizedMap_basis isPiecewiseSeqSubspace_convergentSeq hbij hne 0
    rw [hF1_e0] at hb
    by_contra hne1
    have hc := congrArg (fun v : Metric.sphere (0 : SequenceSpace.ConvergentSeq ℝ) 1 ↦
      (v.1 : lp (fun _ : ℕ ↦ ℝ) ∞) 1) hb
    simp [coe_subBasisSphere, lp.single_apply, Pi.single_eq_of_ne (M := fun _ : ℕ ↦ ℝ)
      (Ne.symm hne1)] at hc
  have hσ1 : subBasisPerm isPiecewiseSeqSubspace_convergentSeq hbij hne 1 = 2 := by
    have hb := subNormalizedMap_basis isPiecewiseSeqSubspace_convergentSeq hbij hne 1
    rw [hF1_e1] at hb
    by_contra hne2
    have hc := congrArg (fun v : Metric.sphere (0 : SequenceSpace.ConvergentSeq ℝ) 1 ↦
      (v.1 : lp (fun _ : ℕ ↦ ℝ) ∞) 2) hb
    simp [coe_subBasisSphere, lp.single_apply, Pi.single_eq_of_ne (M := fun _ : ℕ ↦ ℝ)
      (Ne.symm hne2)] at hc
  intro heq
  rw [convergentSeqBasisSphere_def, subNormalizedMap_basis, hσ0, coe_subBasisSphere,
    coe_subBasisSphere] at heq
  have hc0 := congrArg (fun v : lp (fun _ : ℕ ↦ ℝ) ∞ ↦ v 0) heq
  simp only [lInftyPermute_apply, lp.single_apply, Pi.single_eq_same] at hc0
  have hsym0_ne1 : (subBasisPerm isPiecewiseSeqSubspace_convergentSeq hbij hne).symm 0 ≠ 1 := by
    intro h1
    have happ := congrArg (subBasisPerm isPiecewiseSeqSubspace_convergentSeq hbij hne) h1
    rw [(subBasisPerm isPiecewiseSeqSubspace_convergentSeq hbij hne).apply_symm_apply, hσ1] at happ
    omega
  rw [Pi.single_eq_of_ne (M := fun _ : ℕ ↦ ℝ) hsym0_ne1] at hc0
  norm_num at hc0

end ErratumPFDirection

/-! ### 3. Non-Existence of Sign-Matching $p \in \mathrm{ext}(B_c)$ in Lemma 4.7 -/

section ErratumLinf7Sign

/-- There exists $x \in S_c$ (namely $x^j = (-1)^j / (j + 1)$) for which no $p \in c$ (and hence no
$p \in \mathrm{ext}(B_c)$) satisfies $p^j = \mathrm{sgn}(x^j)$ for every $j$ in the support of
$x$. -/
theorem erratum_linf7_no_extremePoint_matching_signs_in_c :
    ∃ x : Metric.sphere (0 : SequenceSpace.ConvergentSeq ℝ) 1,
      ¬ ∃ p : SequenceSpace.ConvergentSeq ℝ,
        p ∈ (Metric.closedBall (0 : SequenceSpace.ConvergentSeq ℝ) 1).extremePoints ℝ ∧
        ∀ j : ℕ, (x.1 : lp (fun _ : ℕ ↦ ℝ) ∞) j ≠ 0 →
          (p : lp (fun _ : ℕ ↦ ℝ) ∞) j = Real.sign ((x.1 : lp (fun _ : ℕ ↦ ℝ) ∞) j) := by
  let xFun : ℕ → ℝ := fun j ↦ (-1 : ℝ) ^ j / ((j : ℝ) + 1)
  have hx_abs_le : ∀ j : ℕ, |xFun j| ≤ 1 := fun j ↦ by
    dsimp only [xFun]
    rw [abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_pos (by positivity)]
    exact div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) j]) (by positivity)
  let x_lp : lp (fun _ : ℕ ↦ ℝ) ∞ :=
    ⟨xFun, memℓp_infty ⟨1, by rintro _ ⟨j, rfl⟩; simpa [Real.norm_eq_abs] using hx_abs_le j⟩⟩
  have hx_mem_c : x_lp ∈ SequenceSpace.ConvergentSeq ℝ := by
    rw [SequenceSpace.mem_convergentSeq_iff, SequenceSpace.memConvergentSeq_def]
    refine ⟨0, ?_⟩
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [Real.dist_eq, sub_zero]
    change |xFun n| < ε
    dsimp only [xFun]
    rw [abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_pos (by positivity)]
    have hle : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)
    exact hle.trans_lt hN
  have hx_norm : ‖(⟨x_lp, hx_mem_c⟩ : SequenceSpace.ConvergentSeq ℝ)‖ = 1 := by
    change ‖x_lp‖ = 1
    apply le_antisymm
    · exact lp.norm_le_of_forall_le zero_le_one fun j ↦ by
        rw [Real.norm_eq_abs]; exact hx_abs_le j
    · have hk0 := lp.norm_apply_le_norm ENNReal.top_ne_zero x_lp 0
      have hx0 : |x_lp 0| = 1 := by change |xFun 0| = 1; norm_num [xFun]
      rwa [Real.norm_eq_abs, hx0] at hk0
  refine ⟨⟨⟨x_lp, hx_mem_c⟩, mem_sphere_zero_iff_norm.mpr hx_norm⟩, ?_⟩
  rintro ⟨p, hp_ext, hp_sign⟩
  rw [extremePoints_closedBall_convergentSeq_iff_eventually_const] at hp_ext
  rcases hp_ext with ⟨_, N, hN⟩
  have hxN_ne : xFun (2 * N) ≠ 0 := by
    dsimp only [xFun]
    exact div_ne_zero (by norm_num) (by positivity)
  have hxN1_ne : xFun (2 * N + 1) ≠ 0 := by
    dsimp only [xFun]
    exact div_ne_zero (by norm_num) (by positivity)
  have hxN_pos : 0 < xFun (2 * N) := by
    dsimp only [xFun]
    have hp2 : (-1 : ℝ) ^ (2 * N) = 1 := by rw [pow_mul]; norm_num
    rw [hp2]
    exact div_pos one_pos (by positivity)
  have hxN1_neg : xFun (2 * N + 1) < 0 := by
    dsimp only [xFun]
    have hp21 : (-1 : ℝ) ^ (2 * N + 1) = -1 := by rw [pow_add, pow_mul]; norm_num
    rw [hp21]
    exact div_neg_of_neg_of_pos (by norm_num) (by positivity)
  have hp_even : (p : lp (fun _ : ℕ ↦ ℝ) ∞) (2 * N) = 1 := by
    rw [hp_sign (2 * N) hxN_ne]
    exact Real.sign_of_pos hxN_pos
  have hp_odd : (p : lp (fun _ : ℕ ↦ ℝ) ∞) (2 * N + 1) = -1 := by
    rw [hp_sign (2 * N + 1) hxN1_ne]
    exact Real.sign_of_neg hxN1_neg
  have h1 : (p : lp (fun _ : ℕ ↦ ℝ) ∞) (2 * N) = (p : lp (fun _ : ℕ ↦ ℝ) ∞) N :=
    hN (2 * N) (by omega)
  have h2 : (p : lp (fun _ : ℕ ↦ ℝ) ∞) (2 * N + 1) = (p : lp (fun _ : ℕ ↦ ℝ) ∞) N :=
    hN (2 * N + 1) (by omega)
  linarith

end ErratumLinf7Sign

/-! ### 4. Proof Discrepancies in Lemma 4.8: Signs on $M_1$ and $r_n = 0$ -/

section ErratumLemMain

/-- Elements of $M_1 \cap S_c$ need not be constant outside a single coordinate without taking
absolute values: $x = (1, -1/2, 1/2, 1/2, \dots) \in M_1 \cap S_c$ satisfies $|x^k| = 1/2$ for all
$k \ne 0$, yet no scalar $r \in \mathbb{R}$ and index $N \in \mathbb{N}$ satisfy $x^k = r$ for
every $k \ne N$. -/
theorem erratum_lem_main_M1_not_constant_without_abs :
    ∃ x : Metric.sphere (0 : SequenceSpace.ConvergentSeq ℝ) 1,
      x ∈ convergentSeqPosLevelSet 1 ∧
      x ∈ convergentSeqLevelSet 1 ∧
      ¬ ∃ (N : ℕ) (r : ℝ), ∀ k : ℕ, k ≠ N → (x.1 : lp (fun _ : ℕ ↦ ℝ) ∞) k = r := by
  let xFun : ℕ → ℝ := fun k ↦ if k = 0 then 1 else if k = 1 then -(1 / 2) else 1 / 2
  have hx_abs_le : ∀ k : ℕ, |xFun k| ≤ 1 := fun k ↦ by
    dsimp only [xFun]; split_ifs <;> norm_num
  let x_lp : lp (fun _ : ℕ ↦ ℝ) ∞ :=
    ⟨xFun, memℓp_infty ⟨1, by rintro _ ⟨k, rfl⟩; simpa [Real.norm_eq_abs] using hx_abs_le k⟩⟩
  have hx_mem_c : x_lp ∈ SequenceSpace.ConvergentSeq ℝ := by
    rw [SequenceSpace.mem_convergentSeq_iff, SequenceSpace.memConvergentSeq_def]
    refine ⟨1 / 2, tendsto_const_nhds.congr' ?_⟩
    filter_upwards [eventually_ge_atTop 2] with k hk
    change (1 / 2 : ℝ) = xFun k
    have hk0 : k ≠ 0 := by omega
    have hk1 : k ≠ 1 := by omega
    simp [xFun, hk0, hk1]
  have hx_norm : ‖(⟨x_lp, hx_mem_c⟩ : SequenceSpace.ConvergentSeq ℝ)‖ = 1 := by
    change ‖x_lp‖ = 1
    apply le_antisymm
    · exact lp.norm_le_of_forall_le zero_le_one fun k ↦ by
        rw [Real.norm_eq_abs]; exact hx_abs_le k
    · have hk0 := lp.norm_apply_le_norm ENNReal.top_ne_zero x_lp 0
      rwa [Real.norm_eq_abs, show |x_lp 0| = 1 by change |xFun 0| = 1; norm_num [xFun]] at hk0
  let x : Metric.sphere (0 : SequenceSpace.ConvergentSeq ℝ) 1 :=
    ⟨⟨x_lp, hx_mem_c⟩, mem_sphere_zero_iff_norm.mpr hx_norm⟩
  have hx_pos : x ∈ convergentSeqPosLevelSet 1 := by
    rw [convergentSeqPosLevelSet_def, mem_subPosLevelSet_iff]
    refine ⟨0, fun _ ↦ {k : ℕ | k ≠ 0}, fun _ ↦ 1 / 2, zero_lt_one,
      fun _ ↦ ⟨by norm_num, by norm_num⟩,
      fun a b hab ↦ (hab.ne (Subsingleton.elim a b)).elim,
      fun _ h0 ↦ h0 rfl,
      fun a b hne ↦ (hne (Subsingleton.elim a b)).elim,
      fun i hi ↦ ⟨0, hi⟩, ?_, ?_⟩
    · ext k
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      change |xFun k| = 1 ↔ k = 0
      by_cases hk0 : k = 0
      · subst hk0; norm_num [xFun]
      · by_cases hk1 : k = 1
        · subst hk1; norm_num [xFun]
        · simp [xFun, hk0, hk1]
    · intro _ k hk0
      have hk0_ne : k ≠ 0 := hk0
      change |xFun k| = 1 / 2
      by_cases hk1 : k = 1
      · subst hk1; norm_num [xFun]
      · simp [xFun, hk0_ne, hk1]
  have hx_lev : x ∈ convergentSeqLevelSet 1 := by
    rw [convergentSeqLevelSet_def]
    rw [convergentSeqPosLevelSet_def] at hx_pos
    exact subPosLevelSet_subset_subLevelSet _ 1 hx_pos
  refine ⟨x, hx_pos, hx_lev, ?_⟩
  rintro ⟨N, r, hr⟩
  by_cases hN0 : N = 0
  · subst hN0
    have h1 := hr 1 (by omega)
    have h2 := hr 2 (by omega)
    change xFun 1 = r at h1
    change xFun 2 = r at h2
    norm_num [xFun] at h1 h2
    linarith
  · by_cases hN1 : N = 1
    · subst hN1
      have h0 := hr 0 (by omega)
      have h2 := hr 2 (by omega)
      change xFun 0 = r at h0
      change xFun 2 = r at h2
      norm_num [xFun] at h0 h2
      linarith
    · have h0 := hr 0 (Ne.symm hN0)
      have h1 := hr 1 (Ne.symm hN1)
      change xFun 0 = r at h0
      change xFun 1 = r at h1
      norm_num [xFun] at h0 h1
      linarith

/-- When the lowest level is $r_1 = 0$, merging the two blocks of an $M_2$-partition via
$\tilde{x}^i = \mathrm{sgn}(x^i) \frac{1}{2}(r_0 + r_1)$ (for $i \ne i_0$) need not produce an
element of $M_1$: there exist $x \in M_2 \cap S_c$ and its explicit $M_2$-partition $(i_0, A, r)$
with $r_1 = 0$ whose merged sequence $\tilde{x} \in S_c$ does **not** belong to $M_1$. -/
theorem erratum_lem_main_xtilde_not_in_M1_when_r2_zero :
    ∃ (x xtilde : Metric.sphere (0 : SequenceSpace.ConvergentSeq ℝ) 1)
      (i₀ : ℕ) (A : Fin 2 → Set ℕ) (r : Fin 2 → ℝ),
      (∀ k : Fin 2, 0 ≤ r k ∧ r k < 1) ∧
      StrictAnti r ∧
      (∀ k : Fin 2, i₀ ∉ A k) ∧
      Pairwise (Function.onFun Disjoint A) ∧
      (∀ i : ℕ, i ≠ i₀ → ∃ k : Fin 2, i ∈ A k) ∧
      {i : ℕ | |(x.1 : lp (fun _ : ℕ ↦ ℝ) ∞) i| = 1} = {i₀} ∧
      (∀ (k : Fin 2) (i : ℕ), i ∈ A k → |(x.1 : lp (fun _ : ℕ ↦ ℝ) ∞) i| = r k) ∧
      x ∈ convergentSeqLevelSet 2 ∧
      r 1 = 0 ∧
      (∀ i : ℕ, (xtilde.1 : lp (fun _ : ℕ ↦ ℝ) ∞) i =
        if i = i₀ then (x.1 : lp (fun _ : ℕ ↦ ℝ) ∞) i
        else Real.sign ((x.1 : lp (fun _ : ℕ ↦ ℝ) ∞) i) * ((r 0 + r 1) / 2)) ∧
      xtilde ∉ convergentSeqLevelSet 1 := by
  let xFun : ℕ → ℝ := fun i ↦ if i = 0 then 1 else if i = 1 then 1 / 2 else 0
  let xtildeFun : ℕ → ℝ := fun i ↦ if i = 0 then 1 else if i = 1 then 1 / 4 else 0
  have hx_abs_le : ∀ i : ℕ, |xFun i| ≤ 1 := fun i ↦ by
    dsimp only [xFun]; split_ifs <;> norm_num
  have hxt_abs_le : ∀ i : ℕ, |xtildeFun i| ≤ 1 := fun i ↦ by
    dsimp only [xtildeFun]; split_ifs <;> norm_num
  let x_lp : lp (fun _ : ℕ ↦ ℝ) ∞ :=
    ⟨xFun, memℓp_infty ⟨1, by rintro _ ⟨i, rfl⟩; simpa [Real.norm_eq_abs] using hx_abs_le i⟩⟩
  let xt_lp : lp (fun _ : ℕ ↦ ℝ) ∞ :=
    ⟨xtildeFun, memℓp_infty ⟨1, by rintro _ ⟨i, rfl⟩; simpa [Real.norm_eq_abs] using hxt_abs_le i⟩⟩
  have hx_mem_c : x_lp ∈ SequenceSpace.ConvergentSeq ℝ := by
    rw [SequenceSpace.mem_convergentSeq_iff, SequenceSpace.memConvergentSeq_def]
    refine ⟨0, tendsto_const_nhds.congr' ?_⟩
    filter_upwards [eventually_ge_atTop 2] with i hi
    change (0 : ℝ) = xFun i
    have hi0 : i ≠ 0 := by omega
    have hi1 : i ≠ 1 := by omega
    simp [xFun, hi0, hi1]
  have hxt_mem_c : xt_lp ∈ SequenceSpace.ConvergentSeq ℝ := by
    rw [SequenceSpace.mem_convergentSeq_iff, SequenceSpace.memConvergentSeq_def]
    refine ⟨0, tendsto_const_nhds.congr' ?_⟩
    filter_upwards [eventually_ge_atTop 2] with i hi
    change (0 : ℝ) = xtildeFun i
    have hi0 : i ≠ 0 := by omega
    have hi1 : i ≠ 1 := by omega
    simp [xtildeFun, hi0, hi1]
  have hx_norm : ‖(⟨x_lp, hx_mem_c⟩ : SequenceSpace.ConvergentSeq ℝ)‖ = 1 := by
    change ‖x_lp‖ = 1
    apply le_antisymm
    · exact lp.norm_le_of_forall_le zero_le_one fun i ↦ by rw [Real.norm_eq_abs]; exact hx_abs_le i
    · have hk0 := lp.norm_apply_le_norm ENNReal.top_ne_zero x_lp 0
      rwa [Real.norm_eq_abs, show |x_lp 0| = 1 by change |xFun 0| = 1; norm_num [xFun]] at hk0
  have hxt_norm : ‖(⟨xt_lp, hxt_mem_c⟩ : SequenceSpace.ConvergentSeq ℝ)‖ = 1 := by
    change ‖xt_lp‖ = 1
    apply le_antisymm
    · exact lp.norm_le_of_forall_le zero_le_one fun i ↦ by rw [Real.norm_eq_abs]; exact hxt_abs_le i
    · have hk0 := lp.norm_apply_le_norm ENNReal.top_ne_zero xt_lp 0
      rwa [Real.norm_eq_abs, show |xt_lp 0| = 1 by change |xtildeFun 0| = 1; norm_num [xtildeFun]]
        at hk0
  let x : Metric.sphere (0 : SequenceSpace.ConvergentSeq ℝ) 1 :=
    ⟨⟨x_lp, hx_mem_c⟩, mem_sphere_zero_iff_norm.mpr hx_norm⟩
  let xtilde : Metric.sphere (0 : SequenceSpace.ConvergentSeq ℝ) 1 :=
    ⟨⟨xt_lp, hxt_mem_c⟩, mem_sphere_zero_iff_norm.mpr hxt_norm⟩
  let A : Fin 2 → Set ℕ := fun k ↦ if k.1 = 0 then {1} else {i : ℕ | 2 ≤ i}
  let r : Fin 2 → ℝ := fun k ↦ if k.1 = 0 then 1 / 2 else 0
  have hr_bounds : ∀ k : Fin 2, 0 ≤ r k ∧ r k < 1 := fun k ↦ by
    dsimp only [r]; split_ifs <;> norm_num
  have hr_anti : StrictAnti r := fun k₁ k₂ hk ↦ by
    have hk1 : k₁.1 = 0 := by omega
    have hk2 : k₂.1 ≠ 0 := by omega
    simp only [r, ite_eq_left hk1, ite_eq_right hk2]
    norm_num
  have hi₀_not : ∀ k : Fin 2, (0 : ℕ) ∉ A k := fun k ↦ by
    dsimp only [A]; split_ifs <;> simp
  have hdisj : Pairwise (Function.onFun Disjoint A) :=
    fun k₁ k₂ hne ↦ Set.disjoint_left.mpr fun i hi₁ hi₂ ↦ hne (by
      apply Fin.ext
      dsimp only [A] at hi₁ hi₂
      by_cases hk1 : k₁.1 = 0 <;> by_cases hk2 : k₂.1 = 0 <;>
        simp_all only [ite_true, ite_false, Set.mem_singleton_iff, Set.mem_ofPred_eq] <;>
        omega)
  have hcov : ∀ i : ℕ, i ≠ 0 → ∃ k : Fin 2, i ∈ A k := fun i hi0 ↦ by
    by_cases hi1 : i = 1
    · exact ⟨0, by simp [A, hi1]⟩
    · refine ⟨1, ?_⟩
      dsimp only [A]; simp; omega
  have hones : {i : ℕ | |(x.1 : lp (fun _ : ℕ ↦ ℝ) ∞) i| = 1} = {0} := by
    ext i
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    change |xFun i| = 1 ↔ i = 0
    by_cases hi0 : i = 0
    · subst hi0; norm_num [xFun]
    · by_cases hi1 : i = 1
      · subst hi1; norm_num [xFun]
      · simp [xFun, hi0, hi1]
  have hval : ∀ (k : Fin 2) (i : ℕ), i ∈ A k → |(x.1 : lp (fun _ : ℕ ↦ ℝ) ∞) i| = r k := by
    intro k i hi
    change |xFun i| = r k
    dsimp only [A, r] at hi ⊢
    split_ifs at hi ⊢ with hk0
    · simp only [Set.mem_singleton_iff] at hi
      subst hi; norm_num [xFun]
    · simp only [Set.mem_ofPred_eq] at hi
      have hi0 : i ≠ 0 := by omega
      have hi1 : i ≠ 1 := by omega
      simp [xFun, hi0, hi1]
  have hx_mem_M2 : x ∈ convergentSeqLevelSet 2 := by
    rw [convergentSeqLevelSet_def, mem_subLevelSet_iff]
    exact ⟨0, A, r, by omega, hr_bounds, hr_anti, hi₀_not, hdisj, hcov, hones, hval⟩
  refine ⟨x, xtilde, 0, A, r, hr_bounds, hr_anti, hi₀_not, hdisj, hcov, hones, hval, hx_mem_M2,
    rfl, ?_, ?_⟩
  · intro i
    change xtildeFun i = if i = 0 then xFun i else Real.sign (xFun i) * ((1 / 2 + 0) / 2)
    by_cases hi0 : i = 0
    · subst hi0; simp [xtildeFun, xFun]
    · by_cases hi1 : i = 1
      · subst hi1
        simp only [xtildeFun, xFun, ite_eq_right (by omega : (1 : ℕ) ≠ 0)]
        rw [Real.sign_of_pos (by norm_num)]
        norm_num
      · simp [xtildeFun, xFun, hi0, hi1]
  · intro hmem
    rw [convergentSeqLevelSet_def, mem_subLevelSet_iff] at hmem
    rcases hmem with ⟨i₀', A', r', _, _, _, _, _, hcov', hones', hval'⟩
    have hi₀_eq : i₀' = 0 := by
      have h0 : (0 : ℕ) ∈ {i : ℕ | |xtildeFun i| = 1} := by
        simp only [Set.mem_ofPred_eq]; norm_num [xtildeFun]
      change (0 : ℕ) ∈ {i : ℕ | |(xtilde.1 : lp (fun _ : ℕ ↦ ℝ) ∞) i| = 1} at h0
      rw [hones', Set.mem_singleton_iff] at h0
      exact h0.symm
    subst hi₀_eq
    obtain ⟨k1, hk1⟩ := hcov' 1 one_ne_zero
    obtain ⟨k2, hk2⟩ := hcov' 2 (by omega)
    rw [Subsingleton.elim k1 0] at hk1
    rw [Subsingleton.elim k2 0] at hk2
    have hv1 := hval' 0 1 hk1
    have hv2 := hval' 0 2 hk2
    change |xtildeFun 1| = r' 0 at hv1
    change |xtildeFun 2| = r' 0 at hv2
    norm_num [xtildeFun] at hv1 hv2
    linarith

/-- When the lowest level is $r_1 = 0$ and $j \in A_1$, the lifted sequence $\tilde{p}$ defined by
$\tilde{p}^j = \mathrm{sgn}(p^j)$ and $\tilde{p}^l = (r_0 + \varepsilon)\,\mathrm{sgn}(p^l)$ for
$l \ne j$ need not lie on the unit sphere: for $p = (1, 3/4, 0, 0, \dots) \in M_2 \cap S_c$
($r_0 = 3/4$, $r_1 = 0$), $j = 2 \in A_1$, and $\varepsilon = 1/8 \in (0, 1 - r_0)$, we obtain
$\tilde{p} = (7/8, 7/8, 0, 0, \dots)$ with $\|\tilde{p}\|_\infty = 7/8 \ne 1$, so
$\tilde{p} \notin S_c$. -/
theorem erratum_lem_main_ptilde_not_on_sphere_when_rn_zero :
    ∃ (p : Metric.sphere (0 : SequenceSpace.ConvergentSeq ℝ) 1)
      (ptilde : SequenceSpace.ConvergentSeq ℝ)
      (i₀ j : ℕ) (A : Fin 2 → Set ℕ) (r : Fin 2 → ℝ) (ε : ℝ),
      (∀ k : Fin 2, 0 ≤ r k ∧ r k < 1) ∧
      StrictAnti r ∧
      (∀ k : Fin 2, i₀ ∉ A k) ∧
      Pairwise (Function.onFun Disjoint A) ∧
      (∀ l : ℕ, l ≠ i₀ → ∃ k : Fin 2, l ∈ A k) ∧
      {l : ℕ | |(p.1 : lp (fun _ : ℕ ↦ ℝ) ∞) l| = 1} = {i₀} ∧
      (∀ (k : Fin 2) (l : ℕ), l ∈ A k → |(p.1 : lp (fun _ : ℕ ↦ ℝ) ∞) l| = r k) ∧
      p ∈ convergentSeqLevelSet 2 ∧
      r 1 = 0 ∧
      j ∈ A 1 ∧
      (0 < ε ∧ ε < 1 - r 0) ∧
      (∀ l : ℕ, (ptilde : lp (fun _ : ℕ ↦ ℝ) ∞) l =
        if l = j then Real.sign ((p.1 : lp (fun _ : ℕ ↦ ℝ) ∞) l)
        else (r 0 + ε) * Real.sign ((p.1 : lp (fun _ : ℕ ↦ ℝ) ∞) l)) ∧
      ‖ptilde‖ = 7 / 8 ∧
      ptilde ∉ Metric.sphere (0 : SequenceSpace.ConvergentSeq ℝ) 1 := by
  let pFun : ℕ → ℝ := fun l ↦ if l = 0 then 1 else if l = 1 then 3 / 4 else 0
  let ptildeFun : ℕ → ℝ := fun l ↦ if l = 0 ∨ l = 1 then 7 / 8 else 0
  have hp_abs_le : ∀ l : ℕ, |pFun l| ≤ 1 := fun l ↦ by
    dsimp only [pFun]; split_ifs <;> norm_num
  have hpt_abs_le : ∀ l : ℕ, |ptildeFun l| ≤ 7 / 8 := fun l ↦ by
    dsimp only [ptildeFun]; split_ifs <;> norm_num
  let p_lp : lp (fun _ : ℕ ↦ ℝ) ∞ :=
    ⟨pFun, memℓp_infty ⟨1, by rintro _ ⟨l, rfl⟩; simpa [Real.norm_eq_abs] using hp_abs_le l⟩⟩
  let pt_lp : lp (fun _ : ℕ ↦ ℝ) ∞ :=
    ⟨ptildeFun, memℓp_infty ⟨7 / 8, by
      rintro _ ⟨l, rfl⟩; simpa [Real.norm_eq_abs] using hpt_abs_le l⟩⟩
  have hp_mem_c : p_lp ∈ SequenceSpace.ConvergentSeq ℝ := by
    rw [SequenceSpace.mem_convergentSeq_iff, SequenceSpace.memConvergentSeq_def]
    refine ⟨0, tendsto_const_nhds.congr' ?_⟩
    filter_upwards [eventually_ge_atTop 2] with l hl
    change (0 : ℝ) = pFun l
    have hl0 : l ≠ 0 := by omega
    have hl1 : l ≠ 1 := by omega
    simp [pFun, hl0, hl1]
  have hpt_mem_c : pt_lp ∈ SequenceSpace.ConvergentSeq ℝ := by
    rw [SequenceSpace.mem_convergentSeq_iff, SequenceSpace.memConvergentSeq_def]
    refine ⟨0, tendsto_const_nhds.congr' ?_⟩
    filter_upwards [eventually_ge_atTop 2] with l hl
    change (0 : ℝ) = ptildeFun l
    have hnot : ¬ (l = 0 ∨ l = 1) := by omega
    simp [ptildeFun, hnot]
  have hp_norm : ‖(⟨p_lp, hp_mem_c⟩ : SequenceSpace.ConvergentSeq ℝ)‖ = 1 := by
    change ‖p_lp‖ = 1
    apply le_antisymm
    · exact lp.norm_le_of_forall_le zero_le_one fun l ↦ by rw [Real.norm_eq_abs]; exact hp_abs_le l
    · have hk0 := lp.norm_apply_le_norm ENNReal.top_ne_zero p_lp 0
      rwa [Real.norm_eq_abs, show |p_lp 0| = 1 by change |pFun 0| = 1; norm_num [pFun]] at hk0
  let p : Metric.sphere (0 : SequenceSpace.ConvergentSeq ℝ) 1 :=
    ⟨⟨p_lp, hp_mem_c⟩, mem_sphere_zero_iff_norm.mpr hp_norm⟩
  let ptilde : SequenceSpace.ConvergentSeq ℝ := ⟨pt_lp, hpt_mem_c⟩
  have hpt_norm : ‖ptilde‖ = 7 / 8 := by
    change ‖pt_lp‖ = 7 / 8
    apply le_antisymm
    · exact lp.norm_le_of_forall_le (by norm_num) fun l ↦ by
        rw [Real.norm_eq_abs]; exact hpt_abs_le l
    · have hk0 := lp.norm_apply_le_norm ENNReal.top_ne_zero pt_lp 0
      rwa [Real.norm_eq_abs,
        show |pt_lp 0| = 7 / 8 by change |ptildeFun 0| = 7 / 8; norm_num [ptildeFun]] at hk0
  let A : Fin 2 → Set ℕ := fun k ↦ if k.1 = 0 then {1} else {l : ℕ | 2 ≤ l}
  let r : Fin 2 → ℝ := fun k ↦ if k.1 = 0 then 3 / 4 else 0
  have hr_bounds : ∀ k : Fin 2, 0 ≤ r k ∧ r k < 1 := fun k ↦ by
    dsimp only [r]; split_ifs <;> norm_num
  have hr_anti : StrictAnti r := fun k₁ k₂ hk ↦ by
    have hk1 : k₁.1 = 0 := by omega
    have hk2 : k₂.1 ≠ 0 := by omega
    simp only [r, ite_eq_left hk1, ite_eq_right hk2]
    norm_num
  have hi₀_not : ∀ k : Fin 2, (0 : ℕ) ∉ A k := fun k ↦ by
    dsimp only [A]; split_ifs <;> simp
  have hdisj : Pairwise (Function.onFun Disjoint A) :=
    fun k₁ k₂ hne ↦ Set.disjoint_left.mpr fun l hl₁ hl₂ ↦ hne (by
      apply Fin.ext
      dsimp only [A] at hl₁ hl₂
      by_cases hk1 : k₁.1 = 0 <;> by_cases hk2 : k₂.1 = 0 <;>
        simp_all only [ite_true, ite_false, Set.mem_singleton_iff, Set.mem_ofPred_eq] <;>
        omega)
  have hcov : ∀ l : ℕ, l ≠ 0 → ∃ k : Fin 2, l ∈ A k := fun l hl0 ↦ by
    by_cases hl1 : l = 1
    · exact ⟨0, by simp [A, hl1]⟩
    · refine ⟨1, ?_⟩
      dsimp only [A]; simp; omega
  have hones : {l : ℕ | |(p.1 : lp (fun _ : ℕ ↦ ℝ) ∞) l| = 1} = {0} := by
    ext l
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    change |pFun l| = 1 ↔ l = 0
    by_cases hl0 : l = 0
    · subst hl0; norm_num [pFun]
    · by_cases hl1 : l = 1
      · subst hl1; norm_num [pFun]
      · simp [pFun, hl0, hl1]
  have hval : ∀ (k : Fin 2) (l : ℕ), l ∈ A k → |(p.1 : lp (fun _ : ℕ ↦ ℝ) ∞) l| = r k := by
    intro k l hl
    change |pFun l| = r k
    dsimp only [A, r] at hl ⊢
    split_ifs at hl ⊢ with hk0
    · simp only [Set.mem_singleton_iff] at hl
      subst hl; norm_num [pFun]
    · simp only [Set.mem_ofPred_eq] at hl
      have hl0 : l ≠ 0 := by omega
      have hl1 : l ≠ 1 := by omega
      simp [pFun, hl0, hl1]
  have hp_mem_M2 : p ∈ convergentSeqLevelSet 2 := by
    rw [convergentSeqLevelSet_def, mem_subLevelSet_iff]
    exact ⟨0, A, r, by omega, hr_bounds, hr_anti, hi₀_not, hdisj, hcov, hones, hval⟩
  refine ⟨p, ptilde, 0, 2, A, r, 1 / 8, hr_bounds, hr_anti, hi₀_not, hdisj, hcov, hones, hval,
    hp_mem_M2, rfl, by simp [A], ⟨by norm_num, by dsimp only [r]; norm_num⟩, ?_, hpt_norm, ?_⟩
  · intro l
    change ptildeFun l =
      if l = 2 then Real.sign (pFun l) else (3 / 4 + 1 / 8) * Real.sign (pFun l)
    by_cases hl0 : l = 0
    · subst hl0
      simp only [ptildeFun, pFun, true_or, ite_true, ite_eq_right (by omega : (0 : ℕ) ≠ 2)]
      rw [Real.sign_of_pos one_pos]
      norm_num
    · by_cases hl1 : l = 1
      · subst hl1
        simp only [ptildeFun, pFun, or_true, ite_true, ite_eq_right (by omega : (1 : ℕ) ≠ 2),
          ite_eq_right (by omega : (1 : ℕ) ≠ 0)]
        rw [Real.sign_of_pos (by norm_num)]
        norm_num
      · by_cases hl2 : l = 2
        · subst hl2; simp [ptildeFun, pFun]
        · simp [ptildeFun, pFun, hl0, hl1, hl2]
  · rw [mem_sphere_zero_iff_norm, hpt_norm]
    norm_num

end ErratumLemMain

end Papers.arxiv_2605_06622
