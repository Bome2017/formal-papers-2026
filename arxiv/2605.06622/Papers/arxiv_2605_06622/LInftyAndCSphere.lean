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

public import Papers.arxiv_2605_06622.LInftyAndCDensity
public import Papers.arxiv_2605_06622.LInftyAndCNormalization

/-!
# Fixed Points of $I_F$ on $M^+$ and $M$, and Plasticity of $S_{\ell_\infty}$ and $S_c$

This module completes the formalization of Section 4 of Maksym Levchenko and Olesia Zavarzina,
*On the plasticity of the unit spheres of $\ell_1$, $\ell_{\infty}$, $c$, and Hilbert spaces*
(`arXiv:2605.06622`), proving Lemma 4.8 on the strictly positive partition
classes $M_n^+$, extending $I_F = \mathrm{id}$ by density to all of $S_{\ell_\infty}$ and $S_c$
(and thus also to all of $M_n$ and $M$ including $r_{n-1} = 0$), deducing Theorem 4.1 on the
expand-contract plasticity of $S_{\ell_\infty}$ and $S_c$, and providing intended-domain
non-total-boundedness witnesses on both unit spheres.

## Main declarations

- `Papers.arxiv_2605_06622.subNormalizedConjMap_eq_self_of_mem_subPosLevelSet`,
  `Papers.arxiv_2605_06622.subNormalizedConjMap_eq_self_of_mem_subMPos`: Lemma 4.8 on $M_n^+$
  and $M^+$.
- `Papers.arxiv_2605_06622.subNormalizedConjMap_eq_self_of_dense_subMPos`: density extension
  showing $I_F = \mathrm{id}$ on $S_X$ whenever $M^+$ is dense in $S_X$.
- `Papers.arxiv_2605_06622.lInftyNormalizedConjMap_eq_self`,
  `Papers.arxiv_2605_06622.convergentSeqNormalizedConjMap_eq_self`: $I_F = \mathrm{id}$ on all
  of $S_{\ell_\infty}$ and $S_c$.
- `Papers.arxiv_2605_06622.lInftyNormalizedConjMap_eqOn_lInftyM`,
  `Papers.arxiv_2605_06622.convergentSeqNormalizedConjMap_eqOn_convergentSeqM`:
  Lemma 4.8 on the full level-set unions $M \subseteq S_{\ell_\infty}$ and
  $M \subseteq S_c$ (allowing $r_{n-1} = 0$).
- `Papers.arxiv_2605_06622.isometry_of_bijective_nonexpansive_lInftySphere`,
  `Papers.arxiv_2605_06622.isPlastic_lInftySphere`,
  `Papers.arxiv_2605_06622.isometry_of_bijective_nonexpansive_convergentSeqSphere`,
  `Papers.arxiv_2605_06622.isPlastic_convergentSeqSphere`: Theorem 4.1 establishing plasticity of
  $S_{\ell_\infty}$ and $S_c$.
- `Papers.arxiv_2605_06622.not_totallyBounded_lInftySphere`,
  `Papers.arxiv_2605_06622.not_totallyBounded_convergentSeqSphere`: intended-domain witnesses
  showing $S_{\ell_\infty}$ and $S_c$ are not totally bounded.

## Source correspondence

- `SpheresPlasticity.tex`, Section 4:
  - `\label{lem_main}` (lines 366–420):
    `subNormalizedConjMap_eq_self_of_mem_subPosLevelSet`,
    `subNormalizedConjMap_eq_self_of_mem_subMPos`,
    `lInftyNormalizedConjMap_eqOn_lInftyM`,
    `convergentSeqNormalizedConjMap_eqOn_convergentSeqM`.
  - Theorem 4.1 (lines 421–425): `lInftyNormalizedConjMap_eq_self`,
    `convergentSeqNormalizedConjMap_eq_self`,
    `isometry_of_bijective_nonexpansive_lInftySphere`, `isPlastic_lInftySphere`,
    `isometry_of_bijective_nonexpansive_convergentSeqSphere`, `isPlastic_convergentSeqSphere`.
  - Non-total-boundedness of $S_{\ell_\infty}$ and $S_c$ (line 84):
    `not_totallyBounded_lInftySphere`, `not_totallyBounded_convergentSeqSphere`.

## Formalization Notes

- In `\label{lem_main}`, line 371 writes $x^k = r$ instead of $|x^k| = r$ on $M_1$, and allowing
  $r_n = 0$ leaves $\tilde{x} \notin M_1$ at line 373 (for $n = 2$) and $\|\tilde{p}\| < 1$ at
  line 393 (when $j \in A_n$ has $p^j = 0$ so $\mathrm{sgn}(p^j) = 0$). Working first on $M_n^+$
  ($r_k > 0$) makes every $\tilde{x}$ and $\tilde{p}$ lie in $M_{n-1}^+ \subseteq S_X$, and
  density of $M^+$ then yields $I_F = \mathrm{id}$ on all of $S_X$ (hence on all of $M$).
-/

public section

namespace Papers.arxiv_2605_06622

open Filter Function Set Metric
open scoped ENNReal NNReal Topology

/-! ### Coordinate Sign Helpers and Subspace Piecewise Closure -/

section SignAndPiecewiseHelpers

variable {X : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) ∞)}

private lemma sphere_dist_eq_norm' {x y : Metric.sphere (0 : X) 1} :
    dist x y = ‖x.1 - y.1‖ := by
  rw [Subtype.dist_eq, dist_eq_norm]

private lemma abs_coord_le_one' (x : Metric.sphere (0 : X) 1) (k : ℕ) :
    |(x.1 : lp (fun _ : ℕ ↦ ℝ) ∞) k| ≤ 1 := by
  have hx : ‖(x.1 : lp (fun _ : ℕ ↦ ℝ) ∞)‖ = 1 := mem_sphere_zero_iff_norm.mp x.2
  have h := lp.norm_apply_le_norm ENNReal.top_ne_zero (x.1 : lp (fun _ : ℕ ↦ ℝ) ∞) k
  rwa [Real.norm_eq_abs, hx] at h

private lemma abs_sign_of_abs_pos {t : ℝ} (ht : 0 < |t|) : |Real.sign t| = 1 := by
  rcases Real.sign_apply_eq_of_ne_zero t (abs_pos.mp ht) with hs | hs <;> simp [hs]

private lemma sign_mul_abs_eq_self (t : ℝ) : Real.sign t * |t| = t := by
  rcases lt_trichotomy t 0 with hneg | rfl | hpos
  · rw [Real.sign_of_neg hneg, abs_of_neg hneg]; ring
  · simp
  · rw [Real.sign_of_pos hpos, abs_of_pos hpos, one_mul]

private lemma real_sign_pos_mul {c t : ℝ} (hc : 0 < c) : Real.sign (c * t) = Real.sign t := by
  rcases lt_trichotomy t 0 with ht_neg | rfl | ht_pos
  · rw [Real.sign_of_neg (mul_neg_of_pos_of_neg hc ht_neg), Real.sign_of_neg ht_neg]
  · simp
  · rw [Real.sign_of_pos (mul_pos hc ht_pos), Real.sign_of_pos ht_pos]

private lemma real_sign_sign (t : ℝ) : Real.sign (Real.sign t) = Real.sign t := by
  rcases lt_trichotomy t 0 with ht_neg | rfl | ht_pos
  · rw [Real.sign_of_neg ht_neg, Real.sign_of_neg (by norm_num)]
  · simp
  · rw [Real.sign_of_pos ht_pos, Real.sign_of_pos one_pos]

private lemma sign_eq_of_sign_mul_sign_nonneg {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hprod : 0 ≤ Real.sign a * Real.sign b) : Real.sign b = Real.sign a := by
  rcases lt_trichotomy a 0 with haneg | ha0 | hapos
  · rw [Real.sign_of_neg haneg] at hprod ⊢
    rcases lt_trichotomy b 0 with hbneg | hb0 | hbpos
    · exact Real.sign_of_neg hbneg
    · exact (hb hb0).elim
    · rw [Real.sign_of_pos hbpos] at hprod; norm_num at hprod
  · exact (ha ha0).elim
  · rw [Real.sign_of_pos hapos] at hprod ⊢
    rcases lt_trichotomy b 0 with hbneg | hb0 | hbpos
    · rw [Real.sign_of_neg hbneg] at hprod; norm_num at hprod
    · exact (hb hb0).elim
    · exact Real.sign_of_pos hbpos

private lemma eq_of_abs_eq_and_sign_mul_nonneg {a b : ℝ} (habs : |b| = |a|)
    (hsign : 0 ≤ Real.sign a * Real.sign b) : b = a := by
  by_cases ha0 : a = 0
  · subst ha0
    rw [abs_zero] at habs
    exact abs_eq_zero.mp habs
  · have hb0 : b ≠ 0 := by
      intro hb0
      rw [hb0, abs_zero] at habs
      exact ha0 (abs_eq_zero.mp habs.symm)
    have hs := sign_eq_of_sign_mul_sign_nonneg ha0 hb0 hsign
    calc b = Real.sign b * |b| := (sign_mul_abs_eq_self b).symm
      _ = Real.sign a * |a| := by rw [hs, habs]
      _ = a := sign_mul_abs_eq_self a

private lemma abs_sign_mul_sub_coord {x_i y_i c : ℝ} (hx_ne : x_i ≠ 0)
    (hsign : 0 ≤ Real.sign x_i * Real.sign y_i) :
    |c * Real.sign x_i - y_i| = abs (c - |y_i|) := by
  rcases lt_trichotomy x_i 0 with hxneg | hx0 | hxpos
  · have hy_nonpos : y_i ≤ 0 := by
      by_contra! hypos
      rw [Real.sign_of_neg hxneg, Real.sign_of_pos hypos] at hsign
      norm_num at hsign
    rw [Real.sign_of_neg hxneg, abs_of_nonpos hy_nonpos]
    have hsub : c * (-1) - y_i = -(c - -y_i) := by ring
    rw [hsub, abs_neg]
  · exact (hx_ne hx0).elim
  · have hy_nonneg : 0 ≤ y_i := by
      by_contra! hyneg
      rw [Real.sign_of_pos hxpos, Real.sign_of_neg hyneg] at hsign
      norm_num at hsign
    rw [Real.sign_of_pos hxpos, mul_one, abs_of_nonneg hy_nonneg]

private lemma mem_subspace_of_eventually_level_dep (hX : IsPiecewiseSeqSubspace X)
    {x : Metric.sphere (0 : X) 1} {n : ℕ} (hx : x ∈ subPosLevelSet X n)
    {y : lp (fun _ : ℕ ↦ ℝ) ∞}
    (N : ℕ) (f : ℝ → ℝ) (hf : ∀ i ≥ N, y i = f ((x.1 : lp (fun _ : ℕ ↦ ℝ) ∞) i)) :
    y ∈ X := by
  have hfin := finite_range_abs_of_mem_subLevelSet (subPosLevelSet_subset_subLevelSet X n hx)
  refine ((isPiecewiseSeqSubspace_iff X).mp hX).2.2.2.2 x.1 y x.1.2 hfin ⟨N, fun k hk ↦ ?_⟩
  exact ⟨f ((x.1 : lp (fun _ : ℕ ↦ ℝ) ∞) k), fun j hj hxj ↦ by rw [hf j hj, hxj]⟩

/-! ### Base Case ($M_1^+$) and Inductive Step ($M_{n+2}^+$) on Strictly Positive Level Sets -/

/-- Base case on $M_1^+$: every element of $M_1^+$ is fixed by $I_F$. -/
private lemma subNormalizedConjMap_eq_self_of_mem_subPosLevelSet_one
    (hX : IsPiecewiseSeqSubspace X)
    {F : Metric.sphere (0 : X) 1 → Metric.sphere (0 : X) 1}
    (hbij : Function.Bijective F) (hne : ∀ x y, dist (F x) (F y) ≤ dist x y)
    {x : Metric.sphere (0 : X) 1} (hx : x ∈ subPosLevelSet X 1) :
    subNormalizedConjMap hX hbij hne x = x := by
  have hx' := hx
  rw [mem_subPosLevelSet_iff] at hx'
  rcases hx' with ⟨i₀, _, r, _, hr, _, _, _, hcov, hones, hval⟩
  let y := subNormalizedConjMap hX hbij hne x
  have hcoord_le := fun k ↦ abs_apply_subNormalizedConjMap_le hX hbij hne x k
  have hsign := fun k ↦ sign_mul_subNormalizedConjMap_nonneg hX hbij hne x k
  have hxi₀_abs : |(x.1 : lp (fun _ : ℕ ↦ ℝ) ∞) i₀| = 1 := by
    have hmem : i₀ ∈ ({i₀} : Set ℕ) := rfl
    rw [← hones] at hmem
    exact hmem
  have hx_other : ∀ i : ℕ, i ≠ i₀ → |(x.1 : lp (fun _ : ℕ ↦ ℝ) ∞) i| = r 0 := fun i hi ↦ by
    obtain ⟨k, hk⟩ := hcov i hi
    rw [Subsingleton.elim k 0] at hk
    exact hval 0 i hk
  have hx_ne0 : ∀ i : ℕ, (x.1 : lp (fun _ : ℕ ↦ ℝ) ∞) i ≠ 0 := fun i ↦ by
    by_cases hi : i = i₀
    · subst hi; exact abs_pos.mp (by rw [hxi₀_abs]; norm_num)
    · exact abs_pos.mp (by rw [hx_other i hi]; exact (hr 0).1)
  have hy_other_le : ∀ i : ℕ, i ≠ i₀ → |(y.1 : lp (fun _ : ℕ ↦ ℝ) ∞) i| ≤ r 0 := fun i hi ↦
    (hcoord_le i).trans_eq (hx_other i hi)
  have hyi₀_abs : |(y.1 : lp (fun _ : ℕ ↦ ℝ) ∞) i₀| = 1 := by
    refine le_antisymm (abs_coord_le_one' y i₀) ?_
    by_contra! hlt
    set M : ℝ := max |(y.1 : lp (fun _ : ℕ ↦ ℝ) ∞) i₀| (r 0)
    have hM_lt : M < 1 := max_lt hlt (hr 0).2
    have hM_nonneg : 0 ≤ M := le_trans (hr 0).1.le (le_max_right _ _)
    have hynorm : ‖(y.1 : lp (fun _ : ℕ ↦ ℝ) ∞)‖ ≤ M :=
      lp.norm_le_of_forall_le hM_nonneg fun i ↦ by
        rw [Real.norm_eq_abs]
        by_cases hi : i = i₀
        · subst hi; exact le_max_left _ _
        · exact (hy_other_le i hi).trans (le_max_right _ _)
    have hynorm1 : ‖(y.1 : lp (fun _ : ℕ ↦ ℝ) ∞)‖ = 1 := mem_sphere_zero_iff_norm.mp y.2
    linarith
  let pFun : ℕ → ℝ := fun i ↦ Real.sign ((x.1 : lp (fun _ : ℕ ↦ ℝ) ∞) i)
  have hp_abs : ∀ i : ℕ, |pFun i| = 1 := fun i ↦
    abs_sign_of_abs_pos (abs_pos.mpr (hx_ne0 i))
  let p_lp : lp (fun _ : ℕ ↦ ℝ) ∞ :=
    ⟨pFun, memℓp_infty ⟨1, by rintro _ ⟨i, rfl⟩; simp [Real.norm_eq_abs, hp_abs i]⟩⟩
  have hp_mem_X : p_lp ∈ X :=
    mem_subspace_of_eventually_level_dep hX hx 0 Real.sign (fun _ _ ↦ rfl)
  have hp_norm : ‖(⟨p_lp, hp_mem_X⟩ : X)‖ = 1 := by
    change ‖p_lp‖ = 1
    apply le_antisymm
    · exact lp.norm_le_of_forall_le zero_le_one fun i ↦ by rw [Real.norm_eq_abs, hp_abs i]
    · have h0 := lp.norm_apply_le_norm ENNReal.top_ne_zero p_lp 0
      rwa [Real.norm_eq_abs, show |p_lp 0| = 1 from hp_abs 0] at h0
  let p : Metric.sphere (0 : X) 1 := ⟨⟨p_lp, hp_mem_X⟩, mem_sphere_zero_iff_norm.mpr hp_norm⟩
  have hp_ext : p.1 ∈ (Metric.closedBall (0 : X) 1).extremePoints ℝ := by
    rw [sub_extremePoints_closedBall hX]
    exact hp_abs
  have hp_fix : subNormalizedConjMap hX hbij hne p = p :=
    subNormalizedConjMap_eq_self_of_mem_extremePoints hX hbij hne hp_ext
  have hpx_le : ‖p.1 - x.1‖ ≤ 1 - r 0 := by
    change ‖p_lp - (x.1 : lp (fun _ : ℕ ↦ ℝ) ∞)‖ ≤ 1 - r 0
    refine lp.norm_le_of_forall_le (by linarith [(hr 0).2]) fun i ↦ ?_
    rw [lp.coeFn_sub, Pi.sub_apply, Real.norm_eq_abs]
    change |pFun i - (x.1 : lp (fun _ : ℕ ↦ ℝ) ∞) i| ≤ 1 - r 0
    have h1mul : pFun i = 1 * Real.sign ((x.1 : lp (fun _ : ℕ ↦ ℝ) ∞) i) := (one_mul _).symm
    rw [h1mul, abs_sign_mul_sub_coord (hx_ne0 i) (by rw [← sq]; exact sq_nonneg _)]
    by_cases hi : i = i₀
    · subst hi; rw [hxi₀_abs, sub_self, abs_zero]; linarith [(hr 0).2]
    · rw [hx_other i hi, abs_of_pos (sub_pos.mpr (hr 0).2)]
  have hpy_le : ‖p.1 - y.1‖ ≤ 1 - r 0 := by
    have hd := dist_subNormalizedConjMap_le hX hbij hne p x
    rw [hp_fix, sphere_dist_eq_norm', sphere_dist_eq_norm'] at hd
    exact hd.trans hpx_le
  apply Subtype.ext; apply Subtype.ext; ext i
  change (y.1 : lp (fun _ : ℕ ↦ ℝ) ∞) i = (x.1 : lp (fun _ : ℕ ↦ ℝ) ∞) i
  refine eq_of_abs_eq_and_sign_mul_nonneg ?_ (hsign i)
  by_cases hi : i = i₀
  · subst hi; exact hyi₀_abs.trans hxi₀_abs.symm
  · rw [hx_other i hi]
    refine le_antisymm (hy_other_le i hi) ?_
    have hk := (lp.norm_apply_le_norm ENNReal.top_ne_zero
      (((p.1 - y.1 : X) : lp (fun _ : ℕ ↦ ℝ) ∞)) i).trans hpy_le
    rw [Submodule.coe_sub, lp.coeFn_sub, Pi.sub_apply, Real.norm_eq_abs] at hk
    change |pFun i - (y.1 : lp (fun _ : ℕ ↦ ℝ) ∞) i| ≤ 1 - r 0 at hk
    have h1mul : pFun i = 1 * Real.sign ((x.1 : lp (fun _ : ℕ ↦ ℝ) ∞) i) := (one_mul _).symm
    rw [h1mul, abs_sign_mul_sub_coord (hx_ne0 i) (hsign i),
      abs_of_nonneg (sub_nonneg.mpr (abs_coord_le_one' y i))] at hk
    linarith

/-- Merging adjacent level blocks $A_{k-1}$ and $A_k$ ($1 \le k < m + 2$) at their midpoint
$\frac{1}{2}(r_{k-1} + r_k)$ shows $(I_F(x))^i = x^i$ at $i_0$ and on every block $A_k$ with
$k \ge 1$. -/
private lemma subNormalizedConjMap_eq_on_lower_levels
    (hX : IsPiecewiseSeqSubspace X)
    {F : Metric.sphere (0 : X) 1 → Metric.sphere (0 : X) 1}
    (hbij : Function.Bijective F) (hne : ∀ x y, dist (F x) (F y) ≤ dist x y)
    {m : ℕ} (ih : ∀ z ∈ subPosLevelSet X (m + 1), subNormalizedConjMap hX hbij hne z = z)
    {x : Metric.sphere (0 : X) 1}
    {i₀ : ℕ} {A : Fin (m + 2) → Set ℕ} {r : Fin (m + 2) → ℝ}
    (hr : ∀ k, 0 < r k ∧ r k < 1) (hanti : StrictAnti r)
    (hi₀ : ∀ k, i₀ ∉ A k) (hdisj : Pairwise (Function.onFun Disjoint A))
    (hcov : ∀ i, i ≠ i₀ → ∃ k, i ∈ A k)
    (hones : {i : ℕ | |(x.1 : lp (fun _ : ℕ ↦ ℝ) ∞) i| = 1} = {i₀})
    (hval : ∀ k i, i ∈ A k → |(x.1 : lp (fun _ : ℕ ↦ ℝ) ∞) i| = r k) :
    ((subNormalizedConjMap hX hbij hne x).1 : lp (fun _ : ℕ ↦ ℝ) ∞) i₀ =
        (x.1 : lp (fun _ : ℕ ↦ ℝ) ∞) i₀ ∧
      ∀ (k : Fin (m + 2)), (0 : ℕ) < k.1 → ∀ i ∈ A k,
        ((subNormalizedConjMap hX hbij hne x).1 : lp (fun _ : ℕ ↦ ℝ) ∞) i =
          (x.1 : lp (fun _ : ℕ ↦ ℝ) ∞) i := by
  let y := subNormalizedConjMap hX hbij hne x
  have hcoord_le := fun j ↦ abs_apply_subNormalizedConjMap_le hX hbij hne x j
  have hsign := fun j ↦ sign_mul_subNormalizedConjMap_nonneg hX hbij hne x j
  have hx_pos : x ∈ subPosLevelSet X (m + 2) := by
    rw [mem_subPosLevelSet_iff]
    exact ⟨i₀, A, r, Nat.succ_pos _, hr, hanti, hi₀, hdisj, hcov, hones, hval⟩
  have hxi₀_abs : |(x.1 : lp (fun _ : ℕ ↦ ℝ) ∞) i₀| = 1 := by
    have hm : i₀ ∈ ({i₀} : Set ℕ) := rfl
    rw [← hones] at hm
    exact hm
  have hx_ne0 : ∀ j : ℕ, (x.1 : lp (fun _ : ℕ ↦ ℝ) ∞) j ≠ 0 := fun j ↦ by
    by_cases hj : j = i₀
    · subst hj; exact abs_pos.mp (by rw [hxi₀_abs]; norm_num)
    · obtain ⟨t, ht⟩ := hcov j hj
      exact abs_pos.mp (by rw [hval t j ht]; exact (hr t).1)
  have hyi₀_eq : (y.1 : lp (fun _ : ℕ ↦ ℝ) ∞) i₀ = (x.1 : lp (fun _ : ℕ ↦ ℝ) ∞) i₀ := by
    refine eq_of_abs_eq_and_sign_mul_nonneg ?_ (hsign i₀)
    rw [hxi₀_abs]
    refine le_antisymm (abs_coord_le_one' y i₀) ?_
    by_contra! hlt
    set M : ℝ := max |(y.1 : lp (fun _ : ℕ ↦ ℝ) ∞) i₀| (r 0)
    have hM_lt : M < 1 := max_lt hlt (hr 0).2
    have hM_nonneg : 0 ≤ M := le_trans (hr 0).1.le (le_max_right _ _)
    have hynorm : ‖(y.1 : lp (fun _ : ℕ ↦ ℝ) ∞)‖ ≤ M :=
      lp.norm_le_of_forall_le hM_nonneg fun j ↦ by
        rw [Real.norm_eq_abs]
        by_cases hj : j = i₀
        · subst hj; exact le_max_left _ _
        · obtain ⟨t, ht⟩ := hcov j hj
          have hr_le : r t ≤ r 0 := hanti.antitone (Fin.zero_le t)
          exact ((hcoord_le j).trans_eq (hval t j ht)).trans (hr_le.trans (le_max_right _ _))
    have hynorm1 : ‖(y.1 : lp (fun _ : ℕ ↦ ℝ) ∞)‖ = 1 := mem_sphere_zero_iff_norm.mp y.2
    linarith
  refine ⟨hyi₀_eq, fun k hk_pos i hi_Ak ↦ ?_⟩
  let km1 : Fin (m + 2) := ⟨k.1 - 1, by omega⟩
  have hkm1_lt : km1 < k := Fin.mk_lt_mk.mpr (by omega)
  have hr_gt : r k < r km1 := hanti hkm1_lt
  set mid : ℝ := (r km1 + r k) / 2
  have hmid_pos : 0 < mid := by dsimp only [mid]; linarith [(hr km1).1, (hr k).1]
  have hmid_lt1 : mid < 1 := by dsimp only [mid]; linarith [(hr km1).2, (hr k).2]
  let B : Fin (m + 1) → Set ℕ := fun t ↦
    if t.1 < k.1 - 1 then A ⟨t.1, by omega⟩
    else if t.1 = k.1 - 1 then A km1 ∪ A k
    else A ⟨t.1 + 1, by omega⟩
  let s : Fin (m + 1) → ℝ := fun t ↦
    if t.1 < k.1 - 1 then r ⟨t.1, by omega⟩
    else if t.1 = k.1 - 1 then mid
    else r ⟨t.1 + 1, by omega⟩
  let xtildeFun : ℕ → ℝ := fun j ↦
    if |(x.1 : lp (fun _ : ℕ ↦ ℝ) ∞) j| = r km1 ∨ |(x.1 : lp (fun _ : ℕ ↦ ℝ) ∞) j| = r k then
      mid * Real.sign ((x.1 : lp (fun _ : ℕ ↦ ℝ) ∞) j)
    else (x.1 : lp (fun _ : ℕ ↦ ℝ) ∞) j
  have hmem_union_iff : ∀ j : ℕ,
      (|(x.1 : lp (fun _ : ℕ ↦ ℝ) ∞) j| = r km1 ∨ |(x.1 : lp (fun _ : ℕ ↦ ℝ) ∞) j| = r k) ↔
        j ∈ A km1 ∪ A k := by
    intro j
    constructor
    · intro hor
      have hj_ne : j ≠ i₀ := by
        rintro rfl
        rcases hor with h1 | h2
        · linarith [hxi₀_abs, (hr km1).2]
        · linarith [hxi₀_abs, (hr k).2]
      obtain ⟨t, ht⟩ := hcov j hj_ne
      have hxt := hval t j ht
      rcases hor with h1 | h2
      · left; rwa [hanti.injective (hxt.symm.trans h1)] at ht
      · right; rwa [hanti.injective (hxt.symm.trans h2)] at ht
    · rintro (hj1 | hj2)
      · exact Or.inl (hval km1 j hj1)
      · exact Or.inr (hval k j hj2)
  have hxtilde_abs_le : ∀ j : ℕ, |xtildeFun j| ≤ 1 := fun j ↦ by
    dsimp only [xtildeFun]
    split_ifs
    · rw [abs_mul, abs_of_pos hmid_pos, abs_sign_of_abs_pos (abs_pos.mpr (hx_ne0 j)), mul_one]
      exact hmid_lt1.le
    · exact abs_coord_le_one' x j
  let xtilde_lp : lp (fun _ : ℕ ↦ ℝ) ∞ :=
    ⟨xtildeFun, memℓp_infty ⟨1, by
      rintro _ ⟨j, rfl⟩
      simpa [Real.norm_eq_abs] using hxtilde_abs_le j⟩⟩
  have hxtilde_mem_X : xtilde_lp ∈ X :=
    mem_subspace_of_eventually_level_dep hX hx_pos 0
      (fun v ↦ if |v| = r km1 ∨ |v| = r k then mid * Real.sign v else v)
      (fun _ _ ↦ rfl)
  have hxtilde_norm : ‖(⟨xtilde_lp, hxtilde_mem_X⟩ : X)‖ = 1 := by
    change ‖xtilde_lp‖ = 1
    apply le_antisymm
    · exact lp.norm_le_of_forall_le zero_le_one fun j ↦ by
        rw [Real.norm_eq_abs]; exact hxtilde_abs_le j
    · have hk0 := lp.norm_apply_le_norm ENNReal.top_ne_zero xtilde_lp i₀
      have hnot_u : i₀ ∉ A km1 ∪ A k := by
        rintro (h1 | h2)
        · exact hi₀ km1 h1
        · exact hi₀ k h2
      have hnot_or : ¬ (|(x.1 : lp (fun _ : ℕ ↦ ℝ) ∞) i₀| = r km1 ∨
          |(x.1 : lp (fun _ : ℕ ↦ ℝ) ∞) i₀| = r k) :=
        fun h ↦ hnot_u ((hmem_union_iff i₀).mp h)
      have hval_i₀ : |xtilde_lp i₀| = 1 := by
        change |xtildeFun i₀| = 1
        simp only [xtildeFun, ite_eq_right hnot_or, hxi₀_abs]
      rwa [Real.norm_eq_abs, hval_i₀] at hk0
  let xtilde : Metric.sphere (0 : X) 1 :=
    ⟨⟨xtilde_lp, hxtilde_mem_X⟩, mem_sphere_zero_iff_norm.mpr hxtilde_norm⟩
  have hs_bounds : ∀ t : Fin (m + 1), 0 < s t ∧ s t < 1 := fun t ↦ by
    dsimp only [s]
    split_ifs
    · exact hr _
    · exact ⟨hmid_pos, hmid_lt1⟩
    · exact hr _
  have hs_anti : StrictAnti s := by
    intro t₁ t₂ ht
    have ht_val : t₁.1 < t₂.1 := ht
    by_cases h1 : t₁.1 < k.1 - 1
    · have hs1 : s t₁ = r ⟨t₁.1, by omega⟩ := by dsimp only [s]; rw [ite_eq_left h1]
      rw [hs1]
      by_cases h2 : t₂.1 < k.1 - 1
      · have hs2 : s t₂ = r ⟨t₂.1, by omega⟩ := by dsimp only [s]; rw [ite_eq_left h2]
        rw [hs2]
        exact hanti (Fin.mk_lt_mk.mpr ht_val)
      · by_cases h2eq : t₂.1 = k.1 - 1
        · have hs2 : s t₂ = mid := by
            dsimp only [s]; rw [ite_eq_right h2, ite_eq_left h2eq]
          rw [hs2]
          have hr_lt : r km1 < r ⟨t₁.1, by omega⟩ :=
            hanti (Fin.mk_lt_mk.mpr h1)
          dsimp only [mid]; linarith
        · have hs2 : s t₂ = r ⟨t₂.1 + 1, by omega⟩ := by
            dsimp only [s]; rw [ite_eq_right h2, ite_eq_right h2eq]
          rw [hs2]
          exact hanti (Fin.mk_lt_mk.mpr (by omega))
    · by_cases h1eq : t₁.1 = k.1 - 1
      · have hs1 : s t₁ = mid := by
          dsimp only [s]; rw [ite_eq_right h1, ite_eq_left h1eq]
        have h2 : ¬ t₂.1 < k.1 - 1 := by omega
        have h2ne : t₂.1 ≠ k.1 - 1 := by omega
        have hs2 : s t₂ = r ⟨t₂.1 + 1, by omega⟩ := by
          dsimp only [s]; rw [ite_eq_right h2, ite_eq_right h2ne]
        rw [hs1, hs2]
        have hr_le : r ⟨t₂.1 + 1, by omega⟩ ≤ r k :=
          hanti.antitone (Fin.mk_le_mk.mpr (by omega))
        dsimp only [mid]; linarith
      · have hs1 : s t₁ = r ⟨t₁.1 + 1, by omega⟩ := by
          dsimp only [s]; rw [ite_eq_right h1, ite_eq_right h1eq]
        have h2 : ¬ t₂.1 < k.1 - 1 := by omega
        have h2ne : t₂.1 ≠ k.1 - 1 := by omega
        have hs2 : s t₂ = r ⟨t₂.1 + 1, by omega⟩ := by
          dsimp only [s]; rw [ite_eq_right h2, ite_eq_right h2ne]
        rw [hs1, hs2]
        exact hanti (Fin.mk_lt_mk.mpr (by omega))
  have hval_B : ∀ (t : Fin (m + 1)) (j : ℕ), j ∈ B t → |xtildeFun j| = s t := by
    intro t j hjt
    dsimp only [B, s] at hjt ⊢
    split_ifs at hjt ⊢ with hc1 hc2
    · have hnot : j ∉ A km1 ∪ A k := by
        rintro (h1 | h2)
        · exact Set.disjoint_left.mp (hdisj (by
            intro he
            have hv : t.1 = k.1 - 1 := congrArg Fin.val he
            omega)) hjt h1
        · exact Set.disjoint_left.mp (hdisj (by
            intro he
            have hv : t.1 = k.1 := congrArg Fin.val he
            omega)) hjt h2
      have hnor := mt (hmem_union_iff j).mp hnot
      simp only [xtildeFun, ite_eq_right hnor]
      exact hval _ j hjt
    · have hor := (hmem_union_iff j).mpr hjt
      simp only [xtildeFun, ite_eq_left hor, abs_mul, abs_of_pos hmid_pos,
        abs_sign_of_abs_pos (abs_pos.mpr (hx_ne0 j)), mul_one]
    · have hnot : j ∉ A km1 ∪ A k := by
        rintro (h1 | h2)
        · exact Set.disjoint_left.mp (hdisj (by
            intro he
            have hv : t.1 + 1 = k.1 - 1 := congrArg Fin.val he
            omega)) hjt h1
        · exact Set.disjoint_left.mp (hdisj (by
            intro he
            have hv : t.1 + 1 = k.1 := congrArg Fin.val he
            omega)) hjt h2
      have hnor := mt (hmem_union_iff j).mp hnot
      simp only [xtildeFun, ite_eq_right hnor]
      exact hval _ j hjt
  have hxtilde_pos : xtilde ∈ subPosLevelSet X (m + 1) := by
    rw [mem_subPosLevelSet_iff]
    refine ⟨i₀, B, s, Nat.succ_pos m, hs_bounds, hs_anti, ?_, ?_, ?_, ?_, hval_B⟩
    · intro t
      dsimp only [B]
      split_ifs
      · exact hi₀ _
      · rintro (h1 | h2)
        · exact hi₀ km1 h1
        · exact hi₀ k h2
      · exact hi₀ _
    · intro t₁ t₂ hne_t
      exact Set.disjoint_left.mpr fun j hj₁ hj₂ ↦
        hne_t (hs_anti.injective ((hval_B t₁ j hj₁).symm.trans (hval_B t₂ j hj₂)))
    · intro j hj_ne
      obtain ⟨t, ht⟩ := hcov j hj_ne
      by_cases hlt : t.1 < k.1 - 1
      · refine ⟨⟨t.1, by omega⟩, ?_⟩
        dsimp only [B]; rw [ite_eq_left hlt]; exact ht
      · by_cases heq1 : t.1 = k.1 - 1
        · refine ⟨⟨k.1 - 1, by omega⟩, ?_⟩
          have h1 : ¬ k.1 - 1 < k.1 - 1 := lt_irrefl _
          dsimp only [B]; rw [ite_eq_right h1, ite_eq_left rfl]
          have hteq : t = km1 := Fin.ext heq1
          exact Or.inl (hteq ▸ ht)
        · by_cases heq2 : t.1 = k.1
          · refine ⟨⟨k.1 - 1, by omega⟩, ?_⟩
            have h1 : ¬ k.1 - 1 < k.1 - 1 := lt_irrefl _
            dsimp only [B]; rw [ite_eq_right h1, ite_eq_left rfl]
            have hteq : t = k := Fin.ext heq2
            exact Or.inr (hteq ▸ ht)
          · refine ⟨⟨t.1 - 1, by omega⟩, ?_⟩
            have h1 : ¬ t.1 - 1 < k.1 - 1 := by omega
            have h2 : t.1 - 1 ≠ k.1 - 1 := by omega
            dsimp only [B]; rw [ite_eq_right h1, ite_eq_right h2]
            have hteq : (⟨t.1 - 1 + 1, by omega⟩ : Fin (m + 2)) = t :=
              Fin.ext (by dsimp only; omega)
            exact hteq.symm ▸ ht
    · ext j
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      change |xtildeFun j| = 1 ↔ j = i₀
      by_cases hj : j = i₀
      · subst hj
        have hnot_u : j ∉ A km1 ∪ A k := by
          rintro (h1 | h2)
          · exact hi₀ km1 h1
          · exact hi₀ k h2
        have hnor := mt (hmem_union_iff j).mp hnot_u
        simp only [xtildeFun, ite_eq_right hnor, hxi₀_abs]
      · refine iff_of_false ?_ hj
        dsimp only [xtildeFun]
        split_ifs
        · rw [abs_mul, abs_of_pos hmid_pos, abs_sign_of_abs_pos (abs_pos.mpr (hx_ne0 j)), mul_one]
          exact hmid_lt1.ne
        · obtain ⟨t, ht⟩ := hcov j hj
          rw [hval t j ht]
          exact (hr t).2.ne
  have hxtilde_fix : subNormalizedConjMap hX hbij hne xtilde = xtilde := ih xtilde hxtilde_pos
  have hnorm_diff : ‖xtilde.1 - x.1‖ ≤ (r km1 - r k) / 2 := by
    change ‖xtilde_lp - (x.1 : lp (fun _ : ℕ ↦ ℝ) ∞)‖ ≤ (r km1 - r k) / 2
    refine lp.norm_le_of_forall_le (by linarith) fun j ↦ ?_
    rw [lp.coeFn_sub, Pi.sub_apply, Real.norm_eq_abs]
    change |xtildeFun j - (x.1 : lp (fun _ : ℕ ↦ ℝ) ∞) j| ≤ (r km1 - r k) / 2
    dsimp only [xtildeFun]
    split_ifs with hor
    · rw [abs_sign_mul_sub_coord (hx_ne0 j) (by rw [← sq]; exact sq_nonneg _)]
      rcases hor with h1 | h2
      · rw [h1]; dsimp only [mid]
        have hsub : (r km1 + r k) / 2 - r km1 = -((r km1 - r k) / 2) := by ring
        rw [hsub, abs_neg, abs_of_pos (by linarith)]
      · rw [h2]; dsimp only [mid]
        have hsub : (r km1 + r k) / 2 - r k = (r km1 - r k) / 2 := by ring
        rw [hsub, abs_of_pos (by linarith)]
    · rw [sub_self, abs_zero]; linarith
  have hdist_y : ‖xtilde.1 - y.1‖ ≤ (r km1 - r k) / 2 := by
    have hd := dist_subNormalizedConjMap_le hX hbij hne xtilde x
    rw [hxtilde_fix, sphere_dist_eq_norm', sphere_dist_eq_norm'] at hd
    exact hd.trans hnorm_diff
  have hi_coord' : |xtildeFun i - (y.1 : lp (fun _ : ℕ ↦ ℝ) ∞) i| ≤ (r km1 - r k) / 2 := by
    have hk0 := (lp.norm_apply_le_norm ENNReal.top_ne_zero
      (((xtilde.1 - y.1 : X) : lp (fun _ : ℕ ↦ ℝ) ∞)) i).trans hdist_y
    rwa [Submodule.coe_sub, lp.coeFn_sub, Pi.sub_apply, Real.norm_eq_abs] at hk0
  have hor_i : |(x.1 : lp (fun _ : ℕ ↦ ℝ) ∞) i| = r km1 ∨
      |(x.1 : lp (fun _ : ℕ ↦ ℝ) ∞) i| = r k := Or.inr (hval k i hi_Ak)
  have hxtilde_i : xtildeFun i = mid * Real.sign ((x.1 : lp (fun _ : ℕ ↦ ℝ) ∞) i) := by
    simp only [xtildeFun, ite_eq_left hor_i]
  rw [hxtilde_i, abs_sign_mul_sub_coord (hx_ne0 i) (hsign i)] at hi_coord'
  have hyi_le_rk : |(y.1 : lp (fun _ : ℕ ↦ ℝ) ∞) i| ≤ r k :=
    (hcoord_le i).trans_eq (hval k i hi_Ak)
  have hmid_sub_nonneg : 0 ≤ mid - |(y.1 : lp (fun _ : ℕ ↦ ℝ) ∞) i| := by
    dsimp only [mid]; linarith
  rw [abs_of_nonneg hmid_sub_nonneg] at hi_coord'
  have hyi_abs_eq : |(y.1 : lp (fun _ : ℕ ↦ ℝ) ∞) i| = |(x.1 : lp (fun _ : ℕ ↦ ℝ) ∞) i| := by
    rw [hval k i hi_Ak]
    dsimp only [mid] at hi_coord'
    linarith
  exact eq_of_abs_eq_and_sign_mul_nonneg hyi_abs_eq (hsign i)

/-- Single downward-induction step for the top level $A_0$: given $p \in M_{m+2}^+$ obtained from
$x$ by lifting $A_0$ to $\lambda \in (r_0, 1)$, if $q = I_F^{-1}(p)$ already agrees with $p$ on
all blocks $A_t$ with $t > k$ ($1 \le k < m + 2$), then $q$ also agrees with $p$ on $A_k$. -/
private lemma inv_coord_eq_on_block_of_gt
    (hX : IsPiecewiseSeqSubspace X)
    {F : Metric.sphere (0 : X) 1 → Metric.sphere (0 : X) 1}
    (hbij : Function.Bijective F) (hne : ∀ x y, dist (F x) (F y) ≤ dist x y)
    {m : ℕ} (ih : ∀ z ∈ subPosLevelSet X (m + 1), subNormalizedConjMap hX hbij hne z = z)
    {p q : Metric.sphere (0 : X) 1}
    (hq_apply : subNormalizedConjMap hX hbij hne q = p)
    {i₀ : ℕ} {A : Fin (m + 2) → Set ℕ} {rp : Fin (m + 2) → ℝ}
    (hrp : ∀ t, 0 < rp t ∧ rp t < 1) (hanti : StrictAnti rp)
    (hi₀ : ∀ t, i₀ ∉ A t) (hdisj : Pairwise (Function.onFun Disjoint A))
    (hcov : ∀ l, l ≠ i₀ → ∃ t, l ∈ A t)
    (hones : {l : ℕ | |(p.1 : lp (fun _ : ℕ ↦ ℝ) ∞) l| = 1} = {i₀})
    (hval : ∀ t l, l ∈ A t → |(p.1 : lp (fun _ : ℕ ↦ ℝ) ∞) l| = rp t)
    {k : Fin (m + 2)} (hk_pos : 0 < k.1)
    (hgt : ∀ t : Fin (m + 2), k < t → ∀ l ∈ A t,
      (q.1 : lp (fun _ : ℕ ↦ ℝ) ∞) l = (p.1 : lp (fun _ : ℕ ↦ ℝ) ∞) l) :
    ∀ j ∈ A k, (q.1 : lp (fun _ : ℕ ↦ ℝ) ∞) j = (p.1 : lp (fun _ : ℕ ↦ ℝ) ∞) j := by
  intro j hj_Ak
  have hp_pos : p ∈ subPosLevelSet X (m + 2) := by
    rw [mem_subPosLevelSet_iff]
    exact ⟨i₀, A, rp, Nat.succ_pos _, hrp, hanti, hi₀, hdisj, hcov, hones, hval⟩
  have hpi₀_abs : |(p.1 : lp (fun _ : ℕ ↦ ℝ) ∞) i₀| = 1 := by
    have hm : i₀ ∈ ({i₀} : Set ℕ) := rfl
    rw [← hones] at hm
    exact hm
  have hp_ne0 : ∀ l : ℕ, (p.1 : lp (fun _ : ℕ ↦ ℝ) ∞) l ≠ 0 := fun l ↦ by
    by_cases hl : l = i₀
    · subst hl; exact abs_pos.mp (by rw [hpi₀_abs]; norm_num)
    · obtain ⟨t, ht⟩ := hcov l hl
      exact abs_pos.mp (by rw [hval t l ht]; exact (hrp t).1)
  have hp_le_q : ∀ l : ℕ,
      |(p.1 : lp (fun _ : ℕ ↦ ℝ) ∞) l| ≤ |(q.1 : lp (fun _ : ℕ ↦ ℝ) ∞) l| := fun l ↦ by
    have h := abs_apply_subNormalizedConjMap_le hX hbij hne q l
    rwa [hq_apply] at h
  have hsign_qp : ∀ l : ℕ,
      0 ≤ Real.sign ((p.1 : lp (fun _ : ℕ ↦ ℝ) ∞) l) *
        Real.sign ((q.1 : lp (fun _ : ℕ ↦ ℝ) ∞) l) := fun l ↦ by
    have h := sign_mul_subNormalizedConjMap_nonneg hX hbij hne q l
    rwa [hq_apply, mul_comm] at h
  let idx1 : Fin (m + 2) := ⟨1, by omega⟩
  have hk_ge1 : idx1 ≤ k := Fin.mk_le_mk.mpr hk_pos
  have hrp_k_le1 : rp k ≤ rp idx1 := hanti.antitone hk_ge1
  have hrp1_lt0 : rp idx1 < rp 0 := hanti (Fin.mk_lt_mk.mpr zero_lt_one)
  set ε : ℝ := (1 - rp 0) / 2
  have hε_pos : 0 < ε := by dsimp only [ε]; linarith [(hrp 0).2]
  have h0_add_lt1 : rp 0 + ε < 1 := by dsimp only [ε]; linarith [(hrp 0).2]
  let B : Fin (m + 1) → Set ℕ := fun t ↦
    if ht : t.1 = 0 then ({i₀} ∪ A 0 ∪ (A idx1 \ {j}))
    else A ⟨t.1 + 1, by omega⟩ \ {j}
  let s : Fin (m + 1) → ℝ := fun t ↦
    if ht : t.1 = 0 then rp 0 + ε
    else rp ⟨t.1 + 1, by omega⟩ + ε
  let ptildeFun : ℕ → ℝ := fun l ↦
    if l = j then Real.sign ((p.1 : lp (fun _ : ℕ ↦ ℝ) ∞) j)
    else if l = i₀ ∨ |(p.1 : lp (fun _ : ℕ ↦ ℝ) ∞) l| = rp 0 ∨
        |(p.1 : lp (fun _ : ℕ ↦ ℝ) ∞) l| = rp idx1 then
      (rp 0 + ε) * Real.sign ((p.1 : lp (fun _ : ℕ ↦ ℝ) ∞) l)
    else (|(p.1 : lp (fun _ : ℕ ↦ ℝ) ∞) l| + ε) * Real.sign ((p.1 : lp (fun _ : ℕ ↦ ℝ) ∞) l)
  have hj_ne_i₀ : j ≠ i₀ := fun h ↦ hi₀ k (h ▸ hj_Ak)
  have hmem_top_iff : ∀ (l : ℕ), l ≠ j →
      ((l = i₀ ∨ |(p.1 : lp (fun _ : ℕ ↦ ℝ) ∞) l| = rp 0 ∨
        |(p.1 : lp (fun _ : ℕ ↦ ℝ) ∞) l| = rp idx1) ↔
        l ∈ ({i₀} : Set ℕ) ∪ A 0 ∪ (A idx1 \ {j})) := fun l hlj ↦ by
    constructor
    · rintro (rfl | h0 | h1)
      · exact Or.inl (Or.inl rfl)
      · have hli₀ : l ≠ i₀ := by rintro rfl; linarith [hpi₀_abs, (hrp 0).2]
        obtain ⟨t, ht⟩ := hcov l hli₀
        have heqt : t = 0 := hanti.injective ((hval t l ht).symm.trans h0)
        exact Or.inl (Or.inr (heqt ▸ ht))
      · have hli₀ : l ≠ i₀ := by rintro rfl; linarith [hpi₀_abs, (hrp idx1).2]
        obtain ⟨t, ht⟩ := hcov l hli₀
        have heqt : t = idx1 := hanti.injective ((hval t l ht).symm.trans h1)
        exact Or.inr ⟨heqt ▸ ht, hlj⟩
    · rintro ((rfl | hA0) | ⟨hA1, _⟩)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl (hval 0 l hA0))
      · exact Or.inr (Or.inr (hval idx1 l hA1))
  have hs_bounds : ∀ t : Fin (m + 1), 0 < s t ∧ s t < 1 := fun t ↦ by
    dsimp only [s]
    split_ifs with ht0
    · exact ⟨by linarith [(hrp 0).1], h0_add_lt1⟩
    · have hle0 : rp ⟨t.1 + 1, by omega⟩ ≤ rp 0 := hanti.antitone (Fin.zero_le _)
      exact ⟨by linarith [(hrp ⟨t.1 + 1, by omega⟩).1], by linarith⟩
  have hs_anti : StrictAnti s := by
    intro t₁ t₂ ht
    have ht_val : t₁.1 < t₂.1 := ht
    by_cases h1 : t₁.1 = 0
    · have h2 : t₂.1 ≠ 0 := by omega
      dsimp only [s]
      rw [dite_eq_left h1, dite_eq_right h2]
      have hr_lt : rp ⟨t₂.1 + 1, by omega⟩ < rp 0 :=
        hanti (Fin.mk_lt_mk.mpr (Nat.succ_pos t₂.1))
      linarith
    · have h2 : t₂.1 ≠ 0 := by omega
      dsimp only [s]
      rw [dite_eq_right h1, dite_eq_right h2]
      have hr_lt : rp ⟨t₂.1 + 1, by omega⟩ < rp ⟨t₁.1 + 1, by omega⟩ :=
        hanti (Fin.mk_lt_mk.mpr (by omega))
      linarith
  have hptilde_abs : ∀ l : ℕ, l ≠ j → 0 < |ptildeFun l| ∧ |ptildeFun l| < 1 := fun l hlj ↦ by
    dsimp only [ptildeFun]
    rw [ite_eq_right hlj]
    split_ifs with htop
    · rw [abs_mul, abs_of_pos (by linarith [(hrp 0).1]),
        abs_sign_of_abs_pos (abs_pos.mpr (hp_ne0 l)), mul_one]
      exact ⟨by linarith [(hrp 0).1], h0_add_lt1⟩
    · push Not at htop
      obtain ⟨t, ht⟩ := hcov l htop.1
      have hle0 : rp t ≤ rp 0 := hanti.antitone (Fin.zero_le t)
      rw [hval t l ht, abs_mul, abs_of_pos (by linarith [(hrp t).1]),
        abs_sign_of_abs_pos (abs_pos.mpr (hp_ne0 l)), mul_one]
      exact ⟨by linarith [(hrp t).1], by linarith⟩
  have hptilde_abs_j : |ptildeFun j| = 1 := by
    simp only [ptildeFun, ite_eq_left rfl, abs_sign_of_abs_pos (abs_pos.mpr (hp_ne0 j))]
  have hptilde_abs_le : ∀ l : ℕ, |ptildeFun l| ≤ 1 := fun l ↦ by
    by_cases hlj : l = j
    · subst hlj; exact hptilde_abs_j.le
    · exact (hptilde_abs l hlj).2.le
  let ptilde_lp : lp (fun _ : ℕ ↦ ℝ) ∞ :=
    ⟨ptildeFun, memℓp_infty ⟨1, by
      rintro _ ⟨l, rfl⟩
      simpa [Real.norm_eq_abs] using hptilde_abs_le l⟩⟩
  have hptilde_mem_X : ptilde_lp ∈ X := by
    refine mem_subspace_of_eventually_level_dep hX hp_pos (max j i₀ + 1)
      (fun v ↦ if |v| = rp 0 ∨ |v| = rp idx1 then (rp 0 + ε) * Real.sign v
        else (|v| + ε) * Real.sign v)
      (fun l hl ↦ ?_)
    have hlj : l ≠ j := by omega
    have hli₀ : l ≠ i₀ := by omega
    change ptildeFun l = _
    simp only [ptildeFun, ite_eq_right hlj, hli₀, false_or]
  have hptilde_norm : ‖(⟨ptilde_lp, hptilde_mem_X⟩ : X)‖ = 1 := by
    change ‖ptilde_lp‖ = 1
    apply le_antisymm
    · exact lp.norm_le_of_forall_le zero_le_one fun l ↦ by
        rw [Real.norm_eq_abs]; exact hptilde_abs_le l
    · have hkj := lp.norm_apply_le_norm ENNReal.top_ne_zero ptilde_lp j
      rwa [Real.norm_eq_abs, show |ptilde_lp j| = 1 from hptilde_abs_j] at hkj
  let ptilde : Metric.sphere (0 : X) 1 :=
    ⟨⟨ptilde_lp, hptilde_mem_X⟩, mem_sphere_zero_iff_norm.mpr hptilde_norm⟩
  have hval_B : ∀ (t : Fin (m + 1)) (l : ℕ), l ∈ B t → |ptildeFun l| = s t := by
    intro t l hlt
    by_cases ht0 : t.1 = 0
    · dsimp only [B] at hlt
      rw [dite_eq_left ht0] at hlt
      dsimp only [s]
      rw [dite_eq_left ht0]
      have hlj : l ≠ j := by
        rcases hlt with (rfl | hA0) | ⟨_, hnej⟩
        · exact hj_ne_i₀.symm
        · intro heq; subst heq
          exact Set.disjoint_left.mp (hdisj (by
            intro he; exact hk_pos.ne (congrArg Fin.val he))) hA0 hj_Ak
        · exact hnej
      have htop : l = i₀ ∨ |(p.1 : lp (fun _ : ℕ ↦ ℝ) ∞) l| = rp 0 ∨
          |(p.1 : lp (fun _ : ℕ ↦ ℝ) ∞) l| = rp idx1 :=
        (hmem_top_iff l hlj).mpr hlt
      simp only [ptildeFun, ite_eq_right hlj, ite_eq_left htop, abs_mul,
        abs_of_pos (add_pos (hrp 0).1 hε_pos),
        abs_sign_of_abs_pos (abs_pos.mpr (hp_ne0 l)), mul_one]
    · dsimp only [B] at hlt
      rw [dite_eq_right ht0] at hlt
      dsimp only [s]
      rw [dite_eq_right ht0]
      have hlj : l ≠ j := hlt.2
      have hnot_top : ¬ (l = i₀ ∨ |(p.1 : lp (fun _ : ℕ ↦ ℝ) ∞) l| = rp 0 ∨
          |(p.1 : lp (fun _ : ℕ ↦ ℝ) ∞) l| = rp idx1) := by
        intro htop
        rcases (hmem_top_iff l hlj).mp htop with (rfl | hA0) | ⟨hA1, _⟩
        · exact hi₀ _ hlt.1
        · exact Set.disjoint_left.mp (hdisj (by
            intro he
            have hv : (0 : ℕ) = t.1 + 1 := congrArg Fin.val he
            omega)) hA0 hlt.1
        · exact Set.disjoint_left.mp (hdisj (by
            intro he
            have hv : (1 : ℕ) = t.1 + 1 := congrArg Fin.val he
            omega)) hA1 hlt.1
      dsimp only [ptildeFun]
      rw [ite_eq_right hlj, ite_eq_right hnot_top, hval _ l hlt.1, abs_mul,
        abs_of_pos (add_pos (hrp ⟨t.1 + 1, by omega⟩).1 hε_pos),
        abs_sign_of_abs_pos (abs_pos.mpr (hp_ne0 l)), mul_one]
  have hptilde_pos : ptilde ∈ subPosLevelSet X (m + 1) := by
    rw [mem_subPosLevelSet_iff]
    refine ⟨j, B, s, Nat.succ_pos m, hs_bounds, hs_anti, ?_, ?_, ?_, ?_, hval_B⟩
    · intro t hjt
      dsimp only [B] at hjt
      split_ifs at hjt with ht0
      · rcases hjt with (heq | hA0) | ⟨_, hnej⟩
        · exact hj_ne_i₀ heq
        · exact Set.disjoint_left.mp (hdisj (by
            intro he; exact hk_pos.ne (congrArg Fin.val he))) hA0 hj_Ak
        · exact hnej rfl
      · exact hjt.2 rfl
    · intro t₁ t₂ hne_t
      exact Set.disjoint_left.mpr fun l hl₁ hl₂ ↦
        hne_t (hs_anti.injective ((hval_B t₁ l hl₁).symm.trans (hval_B t₂ l hl₂)))
    · intro l hlj
      by_cases hli₀ : l = i₀
      · subst hli₀
        refine ⟨⟨0, Nat.succ_pos m⟩, ?_⟩
        dsimp only [B]; rw [dite_eq_left rfl]; exact Or.inl (Or.inl rfl)
      · obtain ⟨t, ht⟩ := hcov l hli₀
        by_cases ht0 : t.1 = 0
        · refine ⟨⟨0, Nat.succ_pos m⟩, ?_⟩
          dsimp only [B]; rw [dite_eq_left rfl]
          have ht_eq : t = 0 := Fin.ext ht0
          exact Or.inl (Or.inr (ht_eq ▸ ht))
        · by_cases ht1 : t.1 = 1
          · refine ⟨⟨0, Nat.succ_pos m⟩, ?_⟩
            dsimp only [B]; rw [dite_eq_left rfl]
            have ht_eq : t = idx1 := Fin.ext ht1
            exact Or.inr ⟨ht_eq ▸ ht, hlj⟩
          · refine ⟨⟨t.1 - 1, by omega⟩, ?_⟩
            have hne0 : t.1 - 1 ≠ 0 := by omega
            dsimp only [B]; rw [dite_eq_right hne0]
            have hteq : (⟨t.1 - 1 + 1, by omega⟩ : Fin (m + 2)) = t :=
              Fin.ext (by dsimp only; omega)
            exact ⟨hteq.symm ▸ ht, hlj⟩
    · ext l
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      change |ptildeFun l| = 1 ↔ l = j
      by_cases hlj : l = j
      · subst hlj; simp only [hptilde_abs_j]
      · exact iff_of_false (hptilde_abs l hlj).2.ne hlj
  have hptilde_fix : subNormalizedConjMap hX hbij hne ptilde = ptilde := ih ptilde hptilde_pos
  have hp_ptilde_norm : ‖p.1 - ptilde.1‖ ≤ 1 - rp k := by
    change ‖(p.1 : lp (fun _ : ℕ ↦ ℝ) ∞) - ptilde_lp‖ ≤ 1 - rp k
    refine lp.norm_le_of_forall_le (by linarith [(hrp k).2]) fun l ↦ ?_
    rw [lp.coeFn_sub, Pi.sub_apply, Real.norm_eq_abs, abs_sub_comm]
    change |ptildeFun l - (p.1 : lp (fun _ : ℕ ↦ ℝ) ∞) l| ≤ 1 - rp k
    by_cases hlj : l = j
    · subst hlj
      have h1 : ptildeFun l = 1 * Real.sign ((p.1 : lp (fun _ : ℕ ↦ ℝ) ∞) l) := by
        simp only [ptildeFun, ite_eq_left rfl, one_mul]
      rw [h1, abs_sign_mul_sub_coord (hp_ne0 l) (by rw [← sq]; exact sq_nonneg _),
        hval k l hj_Ak, abs_of_pos (sub_pos.mpr (hrp k).2)]
    · dsimp only [ptildeFun]
      rw [ite_eq_right hlj]
      split_ifs with htop
      · rw [abs_sign_mul_sub_coord (hp_ne0 l) (by rw [← sq]; exact sq_nonneg _)]
        rcases htop with rfl | h0 | h1
        · rw [hpi₀_abs]
          have hsub : rp 0 + ε - 1 = -(1 - rp 0 - ε) := by ring
          rw [hsub, abs_neg, abs_of_pos (by dsimp only [ε]; linarith [(hrp 0).2])]
          dsimp only [ε]; linarith [hrp_k_le1]
        · rw [h0]
          have hsub : rp 0 + ε - rp 0 = ε := by ring
          rw [hsub, abs_of_pos hε_pos]
          dsimp only [ε]; linarith [hrp_k_le1]
        · rw [h1, abs_of_pos (by linarith)]
          dsimp only [ε]; linarith [hrp_k_le1]
      · rw [abs_sign_mul_sub_coord (hp_ne0 l) (by rw [← sq]; exact sq_nonneg _)]
        have hsub : |(p.1 : lp (fun _ : ℕ ↦ ℝ) ∞) l| + ε -
            |(p.1 : lp (fun _ : ℕ ↦ ℝ) ∞) l| = ε := by ring
        rw [hsub, abs_of_pos hε_pos]
        dsimp only [ε]; linarith [hrp_k_le1]
  have hp_ptilde_eq : ‖p.1 - ptilde.1‖ = 1 - rp k := by
    refine le_antisymm hp_ptilde_norm ?_
    have hkj := lp.norm_apply_le_norm ENNReal.top_ne_zero
      (((p.1 - ptilde.1 : X) : lp (fun _ : ℕ ↦ ℝ) ∞)) j
    rw [Submodule.coe_sub, lp.coeFn_sub, Pi.sub_apply, Real.norm_eq_abs, abs_sub_comm] at hkj
    have h1 : ptildeFun j = 1 * Real.sign ((p.1 : lp (fun _ : ℕ ↦ ℝ) ∞) j) := by
      simp only [ptildeFun, ite_eq_left rfl, one_mul]
    change |ptildeFun j - (p.1 : lp (fun _ : ℕ ↦ ℝ) ∞) j| ≤ ‖p.1 - ptilde.1‖ at hkj
    rw [h1, abs_sign_mul_sub_coord (hp_ne0 j) (by rw [← sq]; exact sq_nonneg _),
      hval k j hj_Ak, abs_of_pos (sub_pos.mpr (hrp k).2)] at hkj
    exact hkj
  refine eq_of_abs_eq_and_sign_mul_nonneg ?_ (hsign_qp j)
  refine le_antisymm ?_ (hp_le_q j)
  by_contra! hlt_qj
  rw [hval k j hj_Ak] at hlt_qj
  set M : ℝ := max (1 - |(q.1 : lp (fun _ : ℕ ↦ ℝ) ∞) j|)
    (max (rp 0 + ε - rp idx1) (1 - rp k - ε))
  have hM_lt : M < 1 - rp k := by
    refine max_lt (by linarith) (max_lt ?_ (by linarith))
    dsimp only [ε]
    linarith [hrp_k_le1]
  have hM_nonneg : 0 ≤ M :=
    le_trans (sub_nonneg.mpr (abs_coord_le_one' q j)) (le_max_left _ _)
  have hM_ge1 : rp 0 + ε - rp idx1 ≤ M :=
    (le_max_left (rp 0 + ε - rp idx1) (1 - rp k - ε)).trans (le_max_right _ _)
  have hM_ge2 : 1 - rp k - ε ≤ M :=
    (le_max_right (rp 0 + ε - rp idx1) (1 - rp k - ε)).trans (le_max_right _ _)
  have hq_ptilde_le : ‖q.1 - ptilde.1‖ ≤ M := by
    change ‖(q.1 : lp (fun _ : ℕ ↦ ℝ) ∞) - ptilde_lp‖ ≤ M
    refine lp.norm_le_of_forall_le hM_nonneg fun l ↦ ?_
    rw [lp.coeFn_sub, Pi.sub_apply, Real.norm_eq_abs, abs_sub_comm]
    change |ptildeFun l - (q.1 : lp (fun _ : ℕ ↦ ℝ) ∞) l| ≤ M
    by_cases hlj : l = j
    · subst hlj
      have h1 : ptildeFun l = 1 * Real.sign ((p.1 : lp (fun _ : ℕ ↦ ℝ) ∞) l) := by
        simp only [ptildeFun, ite_eq_left rfl, one_mul]
      rw [h1, abs_sign_mul_sub_coord (hp_ne0 l) (hsign_qp l),
        abs_of_nonneg (sub_nonneg.mpr (abs_coord_le_one' q l))]
      exact le_max_left _ _
    · dsimp only [ptildeFun]
      rw [ite_eq_right hlj]
      have hql_le1 := abs_coord_le_one' q l
      have hpl_le_ql := hp_le_q l
      split_ifs with htop
      · rw [abs_sign_mul_sub_coord (hp_ne0 l) (hsign_qp l)]
        rcases htop with rfl | h0 | h1
        · have hqi₀_ge : 1 ≤ |(q.1 : lp (fun _ : ℕ ↦ ℝ) ∞) l| := by
            linarith [hpi₀_abs, hpl_le_ql]
          have hqi₀_eq : |(q.1 : lp (fun _ : ℕ ↦ ℝ) ∞) l| = 1 :=
            le_antisymm hql_le1 hqi₀_ge
          rw [hqi₀_eq, abs_le]
          have hε_def : ε = (1 - rp 0) / 2 := rfl
          refine ⟨?_, ?_⟩ <;> linarith [hM_ge2, hrp_k_le1, (hrp k).2, (hrp 0).2, hε_def]
        · rw [h0] at hpl_le_ql
          rw [abs_le]
          have hε_def : ε = (1 - rp 0) / 2 := rfl
          refine ⟨?_, ?_⟩ <;> linarith [hM_ge2, hrp_k_le1, hε_pos, (hrp k).2, hε_def]
        · rw [h1] at hpl_le_ql
          rw [abs_le]
          have hε_def : ε = (1 - rp 0) / 2 := rfl
          refine ⟨?_, ?_⟩
          · linarith [hM_ge2, hrp_k_le1, hε_def]
          · linarith [hM_ge1]
      · push Not at htop
        obtain ⟨t, ht⟩ := hcov l htop.1
        by_cases htk : k < t
        · have hql_eq := hgt t htk l ht
          rw [hql_eq, abs_sign_mul_sub_coord (hp_ne0 l) (by rw [← sq]; exact sq_nonneg _)]
          have hsub : |(p.1 : lp (fun _ : ℕ ↦ ℝ) ∞) l| + ε -
              |(p.1 : lp (fun _ : ℕ ↦ ℝ) ∞) l| = ε := by ring
          rw [hsub, abs_of_pos hε_pos]
          have hε_le : ε ≤ 1 - rp k - ε := by dsimp only [ε]; linarith [hrp_k_le1]
          exact hε_le.trans hM_ge2
        · have htle : t ≤ k := not_lt.mp htk
          have hrp_ge : rp k ≤ rp t := hanti.antitone htle
          rw [abs_sign_mul_sub_coord (hp_ne0 l) (hsign_qp l), hval t l ht]
          rw [hval t l ht] at hpl_le_ql
          rw [abs_le]
          have hε_def : ε = (1 - rp 0) / 2 := rfl
          refine ⟨?_, ?_⟩ <;> linarith [hM_ge2, hε_pos, hrp_k_le1, hε_def]
  have hd := dist_subNormalizedConjMap_le hX hbij hne q ptilde
  rw [hq_apply, hptilde_fix, sphere_dist_eq_norm', sphere_dist_eq_norm', hp_ptilde_eq] at hd
  linarith

/-- Inductive step on strictly positive level sets: if $I_F$ fixes $M_{m+1}^+$, then $I_F$ fixes
$M_{m+2}^+$. -/
private lemma subNormalizedConjMap_eq_self_of_mem_subPosLevelSet_succ
    (hX : IsPiecewiseSeqSubspace X)
    {F : Metric.sphere (0 : X) 1 → Metric.sphere (0 : X) 1}
    (hbij : Function.Bijective F) (hne : ∀ x y, dist (F x) (F y) ≤ dist x y)
    {m : ℕ} (ih : ∀ z ∈ subPosLevelSet X (m + 1), subNormalizedConjMap hX hbij hne z = z)
    {x : Metric.sphere (0 : X) 1} (hx : x ∈ subPosLevelSet X (m + 2)) :
    subNormalizedConjMap hX hbij hne x = x := by
  have hx' := hx
  rw [mem_subPosLevelSet_iff] at hx'
  rcases hx' with ⟨i₀, A, r, _, hr, hanti, hi₀, hdisj, hcov, hones, hval⟩
  let y := subNormalizedConjMap hX hbij hne x
  obtain ⟨hyi₀, hy_lower⟩ :=
    subNormalizedConjMap_eq_on_lower_levels hX hbij hne ih hr hanti hi₀ hdisj hcov hones hval
  have hcoord_le := fun j ↦ abs_apply_subNormalizedConjMap_le hX hbij hne x j
  have hsign := fun j ↦ sign_mul_subNormalizedConjMap_nonneg hX hbij hne x j
  have hxi₀_abs : |(x.1 : lp (fun _ : ℕ ↦ ℝ) ∞) i₀| = 1 := by
    have hm : i₀ ∈ ({i₀} : Set ℕ) := rfl
    rw [← hones] at hm
    exact hm
  have hx_ne0 : ∀ j : ℕ, (x.1 : lp (fun _ : ℕ ↦ ℝ) ∞) j ≠ 0 := fun j ↦ by
    by_cases hj : j = i₀
    · subst hj; exact abs_pos.mp (by rw [hxi₀_abs]; norm_num)
    · obtain ⟨t, ht⟩ := hcov j hj
      exact abs_pos.mp (by rw [hval t j ht]; exact (hr t).1)
  suffices hA0 : ∀ i ∈ A 0, (y.1 : lp (fun _ : ℕ ↦ ℝ) ∞) i = (x.1 : lp (fun _ : ℕ ↦ ℝ) ∞) i by
    apply Subtype.ext; apply Subtype.ext; ext j
    by_cases hj : j = i₀
    · subst hj; exact hyi₀
    · obtain ⟨t, ht⟩ := hcov j hj
      rcases Nat.eq_zero_or_pos t.1 with ht0 | ht_pos
      · have hteq : t = 0 := Fin.ext ht0
        exact hA0 j (hteq ▸ ht)
      · exact hy_lower t ht_pos j ht
  intro i hi_A0
  refine eq_of_abs_eq_and_sign_mul_nonneg ?_ (hsign i)
  refine le_antisymm (hcoord_le i) ?_
  by_contra! hlt_yi
  have hxi_r0 : |(x.1 : lp (fun _ : ℕ ↦ ℝ) ∞) i| = r 0 := hval 0 i hi_A0
  set gap : ℝ := |(x.1 : lp (fun _ : ℕ ↦ ℝ) ∞) i| - |(y.1 : lp (fun _ : ℕ ↦ ℝ) ∞) i|
  have hgap_pos : 0 < gap := sub_pos.mpr hlt_yi
  set lam : ℝ := max ((r 0 + 1) / 2) (1 - gap / 2)
  have hlam_gt_r0 : r 0 < lam :=
    lt_of_lt_of_le (by linarith [(hr 0).2]) (le_max_left _ _)
  have hlam_lt1 : lam < 1 :=
    max_lt (by linarith [(hr 0).2]) (by linarith)
  have hlam_pos : 0 < lam := lt_trans (hr 0).1 hlam_gt_r0
  have h1_sub_lam_lt : 1 - lam < gap := by
    have hle : 1 - gap / 2 ≤ lam := le_max_right _ _
    linarith
  let rp : Fin (m + 2) → ℝ := fun t ↦ if t = 0 then lam else r t
  have hrp_bounds : ∀ t : Fin (m + 2), 0 < rp t ∧ rp t < 1 := fun t ↦ by
    dsimp only [rp]
    split_ifs
    · exact ⟨hlam_pos, hlam_lt1⟩
    · exact hr t
  have hrp_anti : StrictAnti rp := by
    intro t₁ t₂ ht
    by_cases h1 : t₁ = 0
    · subst h1
      have h2 : t₂ ≠ 0 := ht.ne'
      simp only [rp, ite_eq_left rfl, ite_eq_right h2]
      exact lt_trans (hanti ht) hlam_gt_r0
    · have h2 : t₂ ≠ 0 := by
        intro h20; subst h20; exact Nat.not_lt_zero _ ht
      simp only [rp, ite_eq_right h1, ite_eq_right h2]
      exact hanti ht
  let pFun : ℕ → ℝ := fun j ↦
    if |(x.1 : lp (fun _ : ℕ ↦ ℝ) ∞) j| = r 0 then
      lam * Real.sign ((x.1 : lp (fun _ : ℕ ↦ ℝ) ∞) j)
    else (x.1 : lp (fun _ : ℕ ↦ ℝ) ∞) j
  have hmem_A0_iff : ∀ j : ℕ, |(x.1 : lp (fun _ : ℕ ↦ ℝ) ∞) j| = r 0 ↔ j ∈ A 0 := by
    intro j
    constructor
    · intro hj0
      have hj_ne : j ≠ i₀ := by rintro rfl; linarith [hxi₀_abs, (hr 0).2]
      obtain ⟨t, ht⟩ := hcov j hj_ne
      rwa [hanti.injective ((hval t j ht).symm.trans hj0)] at ht
    · exact hval 0 j
  have hp_abs_le : ∀ j : ℕ, |pFun j| ≤ 1 := fun j ↦ by
    dsimp only [pFun]
    split_ifs
    · rw [abs_mul, abs_of_pos hlam_pos, abs_sign_of_abs_pos (abs_pos.mpr (hx_ne0 j)), mul_one]
      exact hlam_lt1.le
    · exact abs_coord_le_one' x j
  let p_lp : lp (fun _ : ℕ ↦ ℝ) ∞ :=
    ⟨pFun, memℓp_infty ⟨1, by
      rintro _ ⟨j, rfl⟩
      simpa [Real.norm_eq_abs] using hp_abs_le j⟩⟩
  have hp_mem_X : p_lp ∈ X :=
    mem_subspace_of_eventually_level_dep hX hx 0
      (fun v ↦ if |v| = r 0 then lam * Real.sign v else v)
      (fun _ _ ↦ rfl)
  have hp_norm : ‖(⟨p_lp, hp_mem_X⟩ : X)‖ = 1 := by
    change ‖p_lp‖ = 1
    apply le_antisymm
    · exact lp.norm_le_of_forall_le zero_le_one fun j ↦ by
        rw [Real.norm_eq_abs]; exact hp_abs_le j
    · have hk0 := lp.norm_apply_le_norm ENNReal.top_ne_zero p_lp i₀
      have hnor : |(x.1 : lp (fun _ : ℕ ↦ ℝ) ∞) i₀| ≠ r 0 :=
        mt (hmem_A0_iff i₀).mp (hi₀ 0)
      have hpi₀ : |p_lp i₀| = 1 := by
        change |pFun i₀| = 1
        simp only [pFun, ite_eq_right hnor, hxi₀_abs]
      rwa [Real.norm_eq_abs, hpi₀] at hk0
  let p : Metric.sphere (0 : X) 1 :=
    ⟨⟨p_lp, hp_mem_X⟩, mem_sphere_zero_iff_norm.mpr hp_norm⟩
  have hp_ones : {j : ℕ | |(p.1 : lp (fun _ : ℕ ↦ ℝ) ∞) j| = 1} = {i₀} := by
    ext j
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    change |pFun j| = 1 ↔ j = i₀
    by_cases hj : j = i₀
    · subst hj
      have hnor : |(x.1 : lp (fun _ : ℕ ↦ ℝ) ∞) j| ≠ r 0 := mt (hmem_A0_iff j).mp (hi₀ 0)
      simp only [pFun, ite_eq_right hnor, hxi₀_abs]
    · refine iff_of_false ?_ hj
      dsimp only [pFun]
      split_ifs
      · rw [abs_mul, abs_of_pos hlam_pos, abs_sign_of_abs_pos (abs_pos.mpr (hx_ne0 j)), mul_one]
        exact hlam_lt1.ne
      · obtain ⟨t, ht⟩ := hcov j hj
        rw [hval t j ht]
        exact (hr t).2.ne
  have hp_val : ∀ t j, j ∈ A t → |(p.1 : lp (fun _ : ℕ ↦ ℝ) ∞) j| = rp t := by
    intro t j hjt
    change |pFun j| = rp t
    by_cases ht0 : t = 0
    · subst ht0
      have hj0 := hval 0 j hjt
      simp only [pFun, rp, ite_eq_left hj0, ite_eq_left rfl, abs_mul, abs_of_pos hlam_pos,
        abs_sign_of_abs_pos (abs_pos.mpr (hx_ne0 j)), mul_one]
    · have hj_not0 : j ∉ A 0 := Set.disjoint_left.mp (hdisj ht0) hjt
      have hnor := mt (hmem_A0_iff j).mp hj_not0
      simp only [pFun, rp, ite_eq_right hnor, ite_eq_right ht0]
      exact hval t j hjt
  let eIF := Equiv.ofBijective (subNormalizedConjMap hX hbij hne)
    (bijective_subNormalizedConjMap hX hbij hne)
  let q := eIF.symm p
  have hq_apply : subNormalizedConjMap hX hbij hne q = p := eIF.apply_symm_apply p
  have hqp_blocks : ∀ (d : ℕ) (k : Fin (m + 2)), m + 1 - k.1 = d → 0 < k.1 →
      ∀ j ∈ A k, (q.1 : lp (fun _ : ℕ ↦ ℝ) ∞) j = (p.1 : lp (fun _ : ℕ ↦ ℝ) ∞) j := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ihd =>
      intro k hkd hk_pos
      refine inv_coord_eq_on_block_of_gt hX hbij hne ih hq_apply hrp_bounds hrp_anti
        hi₀ hdisj hcov hp_ones hp_val hk_pos fun t hkt l hl ↦ ?_
      have hkt_val : k.1 < t.1 := hkt
      exact ihd (m + 1 - t.1) (by omega) t rfl (by omega) l hl
  have hqi₀_eq : (q.1 : lp (fun _ : ℕ ↦ ℝ) ∞) i₀ = (p.1 : lp (fun _ : ℕ ↦ ℝ) ∞) i₀ := by
    have hsign_i₀ : 0 ≤ Real.sign ((p.1 : lp (fun _ : ℕ ↦ ℝ) ∞) i₀) *
        Real.sign ((q.1 : lp (fun _ : ℕ ↦ ℝ) ∞) i₀) := by
      have h := sign_mul_subNormalizedConjMap_nonneg hX hbij hne q i₀
      rwa [hq_apply, mul_comm] at h
    refine eq_of_abs_eq_and_sign_mul_nonneg ?_ hsign_i₀
    have hpi₀_1 : |(p.1 : lp (fun _ : ℕ ↦ ℝ) ∞) i₀| = 1 := by
      have hm : i₀ ∈ ({i₀} : Set ℕ) := rfl
      rw [← hp_ones] at hm
      exact hm
    have hle1 := abs_coord_le_one' q i₀
    have hge1 : |(p.1 : lp (fun _ : ℕ ↦ ℝ) ∞) i₀| ≤ |(q.1 : lp (fun _ : ℕ ↦ ℝ) ∞) i₀| := by
      have h := abs_apply_subNormalizedConjMap_le hX hbij hne q i₀
      rwa [hq_apply] at h
    linarith
  have hqp_norm : ‖q.1 - p.1‖ ≤ 1 - lam := by
    change ‖(q.1 : lp (fun _ : ℕ ↦ ℝ) ∞) - p_lp‖ ≤ 1 - lam
    refine lp.norm_le_of_forall_le (by linarith) fun j ↦ ?_
    rw [lp.coeFn_sub, Pi.sub_apply, Real.norm_eq_abs]
    by_cases hj : j = i₀
    · subst hj
      change |(q.1 : lp (fun _ : ℕ ↦ ℝ) ∞) j - (p.1 : lp (fun _ : ℕ ↦ ℝ) ∞) j| ≤ 1 - lam
      rw [hqi₀_eq, sub_self, abs_zero]
      linarith
    · obtain ⟨t, ht⟩ := hcov j hj
      rcases Nat.eq_zero_or_pos t.1 with ht0 | ht_pos
      · have hteq : t = 0 := Fin.ext ht0
        have hj0 : j ∈ A 0 := hteq ▸ ht
        have hpj_eq : pFun j = lam * Real.sign ((x.1 : lp (fun _ : ℕ ↦ ℝ) ∞) j) := by
          simp only [pFun, ite_eq_left (hval 0 j hj0)]
        have hpj_sign : Real.sign ((p.1 : lp (fun _ : ℕ ↦ ℝ) ∞) j) =
            Real.sign ((x.1 : lp (fun _ : ℕ ↦ ℝ) ∞) j) := by
          change Real.sign (pFun j) = _
          rw [hpj_eq, real_sign_pos_mul hlam_pos, real_sign_sign]
        have hsign_j : 0 ≤ Real.sign ((x.1 : lp (fun _ : ℕ ↦ ℝ) ∞) j) *
            Real.sign ((q.1 : lp (fun _ : ℕ ↦ ℝ) ∞) j) := by
          have h := sign_mul_subNormalizedConjMap_nonneg hX hbij hne q j
          rwa [hq_apply, mul_comm, hpj_sign] at h
        have hqj_ge : lam ≤ |(q.1 : lp (fun _ : ℕ ↦ ℝ) ∞) j| := by
          have h := abs_apply_subNormalizedConjMap_le hX hbij hne q j
          rw [hq_apply, hp_val 0 j hj0] at h
          simpa only [rp, ite_eq_left rfl] using h
        have hqj_le1 := abs_coord_le_one' q j
        rw [abs_sub_comm]
        change |pFun j - (q.1 : lp (fun _ : ℕ ↦ ℝ) ∞) j| ≤ 1 - lam
        rw [hpj_eq, abs_sign_mul_sub_coord (hx_ne0 j) hsign_j, abs_le]
        exact ⟨by linarith, by linarith⟩
      · change |(q.1 : lp (fun _ : ℕ ↦ ℝ) ∞) j - (p.1 : lp (fun _ : ℕ ↦ ℝ) ∞) j| ≤ 1 - lam
        rw [hqp_blocks (m + 1 - t.1) t rfl ht_pos j ht, sub_self, abs_zero]
        linarith
  have hpx_norm : ‖p.1 - x.1‖ ≤ lam - r 0 := by
    change ‖p_lp - (x.1 : lp (fun _ : ℕ ↦ ℝ) ∞)‖ ≤ lam - r 0
    refine lp.norm_le_of_forall_le (by linarith) fun j ↦ ?_
    rw [lp.coeFn_sub, Pi.sub_apply, Real.norm_eq_abs]
    change |pFun j - (x.1 : lp (fun _ : ℕ ↦ ℝ) ∞) j| ≤ lam - r 0
    dsimp only [pFun]
    split_ifs with hj0
    · rw [abs_sign_mul_sub_coord (hx_ne0 j) (by rw [← sq]; exact sq_nonneg _), hj0,
        abs_of_pos (by linarith)]
    · rw [sub_self, abs_zero]; linarith
  have hpy_ge : gap + (lam - r 0) ≤ ‖p.1 - y.1‖ := by
    have hki := lp.norm_apply_le_norm ENNReal.top_ne_zero
      (((p.1 - y.1 : X) : lp (fun _ : ℕ ↦ ℝ) ∞)) i
    rw [Submodule.coe_sub, lp.coeFn_sub, Pi.sub_apply, Real.norm_eq_abs] at hki
    change |pFun i - (y.1 : lp (fun _ : ℕ ↦ ℝ) ∞) i| ≤ ‖p.1 - y.1‖ at hki
    have hpi : pFun i = lam * Real.sign ((x.1 : lp (fun _ : ℕ ↦ ℝ) ∞) i) := by
      simp only [pFun, ite_eq_left hxi_r0]
    have hyi_lt_lam : |(y.1 : lp (fun _ : ℕ ↦ ℝ) ∞) i| < lam := by
      linarith [hcoord_le i]
    rw [hpi, abs_sign_mul_sub_coord (hx_ne0 i) (hsign i),
      abs_of_pos (sub_pos.mpr hyi_lt_lam)] at hki
    have heq_lhs : gap + (lam - r 0) = lam - |(y.1 : lp (fun _ : ℕ ↦ ℝ) ∞) i| := by
      dsimp only [gap]; rw [hxi_r0]; ring
    rwa [← heq_lhs] at hki
  have hqx_le : ‖q.1 - x.1‖ ≤ (1 - lam) + (lam - r 0) :=
    (norm_sub_le_norm_sub_add_norm_sub q.1 p.1 x.1).trans (add_le_add hqp_norm hpx_norm)
  have hd := dist_subNormalizedConjMap_le hX hbij hne q x
  rw [hq_apply, sphere_dist_eq_norm', sphere_dist_eq_norm'] at hd
  linarith

end SignAndPiecewiseHelpers

/-! ### Main Fixed-Point Theorems on $M^+$, $M$, and $S_X$, and Plasticity of $S_{\ell_\infty}, S_c$
-/

section MainFixedPointsAndPlasticity

/-- Every element of the strictly positive $n$-level partition class $M_n^+ \subseteq S_X$ is a
fixed point of $I_F$. -/
theorem subNormalizedConjMap_eq_self_of_mem_subPosLevelSet
    {X : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) ∞)} (hX : IsPiecewiseSeqSubspace X)
    {F : Metric.sphere (0 : X) 1 → Metric.sphere (0 : X) 1}
    (hbij : Function.Bijective F) (hne : ∀ x y, dist (F x) (F y) ≤ dist x y) :
    ∀ {n : ℕ} {x : Metric.sphere (0 : X) 1}, x ∈ subPosLevelSet X n →
      subNormalizedConjMap hX hbij hne x = x
  | 0, x, hx => by rw [subPosLevelSet_zero] at hx; exact hx.elim
  | 1, _, hx => subNormalizedConjMap_eq_self_of_mem_subPosLevelSet_one hX hbij hne hx
  | m + 2, _, hx =>
    subNormalizedConjMap_eq_self_of_mem_subPosLevelSet_succ hX hbij hne
      (fun _ hz ↦ subNormalizedConjMap_eq_self_of_mem_subPosLevelSet hX hbij hne hz) hx

/-- Every element of $M^+ = \bigcup_{n \ge 1} M_n^+ \subseteq S_X$ is fixed by $I_F$. -/
theorem subNormalizedConjMap_eq_self_of_mem_subMPos
    {X : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) ∞)} (hX : IsPiecewiseSeqSubspace X)
    {F : Metric.sphere (0 : X) 1 → Metric.sphere (0 : X) 1}
    (hbij : Function.Bijective F) (hne : ∀ x y, dist (F x) (F y) ≤ dist x y)
    {x : Metric.sphere (0 : X) 1} (hx : x ∈ subMPos X) :
    subNormalizedConjMap hX hbij hne x = x := by
  obtain ⟨n, hn⟩ := mem_subMPos_iff.mp hx
  exact subNormalizedConjMap_eq_self_of_mem_subPosLevelSet hX hbij hne hn

/-- If $M^+$ is dense in $S_X$, then $I_F = \mathrm{id}$ on all of $S_X$. -/
theorem subNormalizedConjMap_eq_self_of_dense_subMPos
    {X : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) ∞)} (hX : IsPiecewiseSeqSubspace X)
    (hdense : Dense (subMPos X))
    {F : Metric.sphere (0 : X) 1 → Metric.sphere (0 : X) 1}
    (hbij : Function.Bijective F) (hne : ∀ x y, dist (F x) (F y) ≤ dist x y)
    (x : Metric.sphere (0 : X) 1) :
    subNormalizedConjMap hX hbij hne x = x := by
  by_contra hne_x
  set d : ℝ := dist (subNormalizedConjMap hX hbij hne x) x
  have hd_pos : 0 < d := dist_pos.mpr hne_x
  obtain ⟨z, hz_ball, hz_mem⟩ := Metric.dense_iff.mp hdense x (d / 3) (by positivity)
  have hz_fix := subNormalizedConjMap_eq_self_of_mem_subMPos hX hbij hne hz_mem
  have hxz : dist x z < d / 3 := by rwa [Metric.mem_ball, dist_comm] at hz_ball
  have hIz : dist (subNormalizedConjMap hX hbij hne x) z ≤ dist x z := by
    simpa only [hz_fix] using dist_subNormalizedConjMap_le hX hbij hne x z
  have htri : d ≤ dist (subNormalizedConjMap hX hbij hne x) z + dist z x :=
    dist_triangle _ z x
  rw [dist_comm z x] at htri
  linarith

/-- For every non-expansive bijection $F : S_{\ell_\infty} \to S_{\ell_\infty}$, the conjugate map
$I_F$ is the identity on all of $S_{\ell_\infty}$. -/
theorem lInftyNormalizedConjMap_eq_self
    {F : Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) ∞) 1 →
      Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) ∞) 1}
    (hbij : Function.Bijective F) (hne : ∀ x y, dist (F x) (F y) ≤ dist x y)
    (x : Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) ∞) 1) :
    lInftyNormalizedConjMap hbij hne x = x := by
  have heq := congrFun (lInftyNormalizedConjMap_def hbij hne) x
  rw [heq, subNormalizedConjMap_eq_self_of_dense_subMPos isPiecewiseSeqSubspace_top
    dense_subMPos_top (conjTopMap_bijective hbij) (conjTopMap_nonexp hne)]
  exact topSphereIsometryEquiv.apply_symm_apply x

/-- For every non-expansive bijection $F : S_c \to S_c$, the conjugate map $I_F$ is the identity
on all of $S_c$. -/
theorem convergentSeqNormalizedConjMap_eq_self
    {F : Metric.sphere (0 : SequenceSpace.ConvergentSeq ℝ) 1 →
      Metric.sphere (0 : SequenceSpace.ConvergentSeq ℝ) 1}
    (hbij : Function.Bijective F) (hne : ∀ x y, dist (F x) (F y) ≤ dist x y)
    (x : Metric.sphere (0 : SequenceSpace.ConvergentSeq ℝ) 1) :
    convergentSeqNormalizedConjMap hbij hne x = x := by
  have hd : Dense (subMPos (SequenceSpace.ConvergentSeq ℝ)) := by
    rw [← convergentSeqMPos_def]; exact dense_convergentSeqMPos
  rw [convergentSeqNormalizedConjMap_def]
  exact subNormalizedConjMap_eq_self_of_dense_subMPos isPiecewiseSeqSubspace_convergentSeq
    hd hbij hne x

/-- On the full level-set union $M \subseteq S_{\ell_\infty}$ (including vectors with lowest level
$r_{n-1} = 0$), the conjugate map $I_F$ coincides with the identity map. -/
theorem lInftyNormalizedConjMap_eqOn_lInftyM
    {F : Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) ∞) 1 →
      Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) ∞) 1}
    (hbij : Function.Bijective F) (hne : ∀ x y, dist (F x) (F y) ≤ dist x y) :
    Set.EqOn (lInftyNormalizedConjMap hbij hne) id lInftyM :=
  fun x _ ↦ lInftyNormalizedConjMap_eq_self hbij hne x

/-- On the full level-set union $M \subseteq S_c$ (including vectors with lowest level
$r_{n-1} = 0$), the conjugate map $I_F$ coincides with the identity map. -/
theorem convergentSeqNormalizedConjMap_eqOn_convergentSeqM
    {F : Metric.sphere (0 : SequenceSpace.ConvergentSeq ℝ) 1 →
      Metric.sphere (0 : SequenceSpace.ConvergentSeq ℝ) 1}
    (hbij : Function.Bijective F) (hne : ∀ x y, dist (F x) (F y) ≤ dist x y) :
    Set.EqOn (convergentSeqNormalizedConjMap hbij hne) id convergentSeqM :=
  fun x _ ↦ convergentSeqNormalizedConjMap_eq_self hbij hne x

/-- Every non-expansive bijection $F : S_{\ell_\infty} \to S_{\ell_\infty}$ is an isometry. -/
theorem isometry_of_bijective_nonexpansive_lInftySphere
    {F : Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) ∞) 1 →
      Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) ∞) 1}
    (hbij : Function.Bijective F) (hne : ∀ x y, dist (F x) (F y) ≤ dist x y) :
    Isometry F :=
  isometry_of_lInftyNormalizedConjMap_eq_id hbij hne
    (subNormalizedConjMap_eq_self_of_dense_subMPos isPiecewiseSeqSubspace_top dense_subMPos_top
      (conjTopMap_bijective hbij) (conjTopMap_nonexp hne))

/-- The unit sphere $S_{\ell_\infty}$ of $\ell_\infty$ is expand-contract plastic. -/
theorem isPlastic_lInftySphere :
    PaperLib.Metric.IsPlastic (Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) ∞) 1) := by
  rw [PaperLib.Metric.isPlastic_iff]
  intro F hbij hne x y
  exact (isometry_of_bijective_nonexpansive_lInftySphere hbij hne).dist_eq x y

/-- Every non-expansive bijection $F : S_c \to S_c$ is an isometry. -/
theorem isometry_of_bijective_nonexpansive_convergentSeqSphere
    {F : Metric.sphere (0 : SequenceSpace.ConvergentSeq ℝ) 1 →
      Metric.sphere (0 : SequenceSpace.ConvergentSeq ℝ) 1}
    (hbij : Function.Bijective F) (hne : ∀ x y, dist (F x) (F y) ≤ dist x y) :
    Isometry F :=
  isometry_of_convergentSeqNormalizedConjMap_eq_id hbij hne
    (convergentSeqNormalizedConjMap_eq_self hbij hne)

/-- The unit sphere $S_c$ of the space $c$ of convergent sequences is expand-contract plastic. -/
theorem isPlastic_convergentSeqSphere :
    PaperLib.Metric.IsPlastic (Metric.sphere (0 : SequenceSpace.ConvergentSeq ℝ) 1) := by
  rw [PaperLib.Metric.isPlastic_iff]
  intro F hbij hne x y
  exact (isometry_of_bijective_nonexpansive_convergentSeqSphere hbij hne).dist_eq x y

/-! ### Non-Total-Boundedness Witnesses on $S_{\ell_\infty}$ and $S_c$ -/

private lemma not_totallyBounded_subSphere {X : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) ∞)}
    (hX : IsPiecewiseSeqSubspace X) :
    ¬ TotallyBounded (Set.univ : Set (Metric.sphere (0 : X) 1)) := by
  intro htb
  obtain ⟨t, htfin, htcov⟩ := Metric.totallyBounded_iff.mp htb (1 / 2) (by positivity)
  have hmem : ∀ k : ℕ, ∃ z ∈ t, subBasisSphere hX k ∈ Metric.ball z (1 / 2) := fun k ↦ by
    simpa only [Set.mem_iUnion, exists_prop] using htcov (Set.mem_univ (subBasisSphere hX k))
  let center : ℕ → ↥t := fun k ↦
    ⟨Classical.choose (hmem k), (Classical.choose_spec (hmem k)).1⟩
  have hdist_lt : ∀ k : ℕ, dist (subBasisSphere hX k) (center k).1 < 1 / 2 := fun k ↦
    (Classical.choose_spec (hmem k)).2
  have _ : Finite ↥t := htfin
  obtain ⟨j, k, hjk, hcenter⟩ := Finite.exists_ne_map_eq_of_infinite center
  have hlt1 : dist (subBasisSphere hX j) (subBasisSphere hX k) < 1 := by
    have h1 : dist (subBasisSphere hX j) (center k).1 < 1 / 2 := by
      rw [← congrArg Subtype.val hcenter]
      exact hdist_lt j
    have h2 : dist (center k).1 (subBasisSphere hX k) < 1 / 2 := by
      rw [dist_comm]
      exact hdist_lt k
    linarith [dist_triangle (subBasisSphere hX j) (center k).1 (subBasisSphere hX k)]
  have hge1 : 1 ≤ dist (subBasisSphere hX j) (subBasisSphere hX k) := by
    rw [Subtype.dist_eq, dist_eq_norm]
    have hkj := lp.norm_apply_le_norm ENNReal.top_ne_zero
      ((((subBasisSphere hX j).1 - (subBasisSphere hX k).1 : X) : lp (fun _ : ℕ ↦ ℝ) ∞)) j
    have hv : ((((subBasisSphere hX j).1 - (subBasisSphere hX k).1 : X) :
        lp (fun _ : ℕ ↦ ℝ) ∞)) j = 1 := by
      simp [coe_subBasisSphere, lp.single_apply, Pi.single_eq_of_ne (M := fun _ : ℕ ↦ ℝ) hjk]
    rwa [hv, norm_one] at hkj
  linarith

/-- The unit sphere $S_{\ell_\infty}$ of $\ell_\infty$ is not totally bounded. -/
theorem not_totallyBounded_lInftySphere :
    ¬ TotallyBounded (Set.univ : Set (Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) ∞) 1)) := by
  intro htb
  refine not_totallyBounded_subSphere isPiecewiseSeqSubspace_top ?_
  have himg : topSphereIsometryEquiv.symm '' Set.univ = Set.univ :=
    Set.image_univ_of_surjective topSphereIsometryEquiv.symm.surjective
  rw [← himg]
  exact htb.image topSphereIsometryEquiv.symm.isometry.uniformContinuous

/-- The unit sphere $S_c$ of $c$ is not totally bounded. -/
theorem not_totallyBounded_convergentSeqSphere :
    ¬ TotallyBounded (Set.univ : Set (Metric.sphere (0 : SequenceSpace.ConvergentSeq ℝ) 1)) :=
  not_totallyBounded_subSphere isPiecewiseSeqSubspace_convergentSeq

end MainFixedPointsAndPlasticity

end Papers.arxiv_2605_06622
