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

public import PaperLib.Topology.MetricSpace.QuasiMetric.Plasticity
public import Papers.arxiv_2605_06622.LInftyAndCPrimitives

import Mathlib.Basic.Real.Sign

/-!
# Metric Characterizations of Coordinate Vectors and Extreme Points on $S_{\ell_\infty}$ and $S_c$

This module formalizes Lemmas 4.1–4.3 and Corollary 4.1 of Section 4 of Maksym Levchenko and Olesia
Zavarzina, *On the plasticity of the unit spheres of $\ell_1$, $\ell_{\infty}$, $c$, and Hilbert
spaces* (`arXiv:2605.06622`), establishing the metric characterizations and bijective non-expansive
preservation of $E = \{\pm e_k\}_{k \in \mathbb{N}}$ and $\mathrm{ext}(B_X)$ for both
$X = \ell_\infty$ and $X = c$.

## Main declarations

- `Papers.arxiv_2605_06622.mem_pm_single_and_neg_of_forall_norm_sub_le_one_lInfty`,
  `Papers.arxiv_2605_06622.mem_pm_single_and_neg_of_forall_norm_sub_le_one_convergentSeq`:
  Lemma 4.1 characterizing antipodal signed basis pairs $p \in E$, $q = -p$ via distance $\le 1$.
- `Papers.arxiv_2605_06622.map_mem_pm_single_and_neg_lInftySphere`,
  `Papers.arxiv_2605_06622.map_mem_pm_single_and_neg_convergentSeqSphere`:
  Lemma 4.2 showing non-expansive bijections map $E$ into $E$ with $F(-x) = -F(x)$.
- `Papers.arxiv_2605_06622.mem_extremePoints_and_neg_of_forall_norm_sub_eq_two_lInfty`,
  `Papers.arxiv_2605_06622.mem_extremePoints_and_neg_of_forall_norm_sub_eq_two_convergentSeq`:
  Lemma 4.3 characterizing antipodal extreme-point pairs $p \in \mathrm{ext}(B_X)$, $q = -p$ via
  distance $2$.
- `Papers.arxiv_2605_06622.symm_mem_extremePoints_and_neg_lInftySphere`,
  `Papers.arxiv_2605_06622.symm_mem_extremePoints_and_neg_convergentSeqSphere`:
  Corollary 4.1 showing $F^{-1}$ preserves $\mathrm{ext}(B_X)$ and antipodal pairs on
  $\mathrm{ext}(B_X)$.

## Source correspondence

- `SpheresPlasticity.tex`, Section 4:
  - `\label{linf1}` (lines 247–253):
    `mem_pm_single_and_neg_of_forall_norm_sub_le_one_lInfty`,
    `mem_pm_single_and_neg_of_forall_norm_sub_le_one_convergentSeq`.
  - `\label{linf2}` (lines 260–262):
    `map_mem_pm_single_and_neg_lInftySphere`,
    `map_mem_pm_single_and_neg_convergentSeqSphere`.
  - `\label{linf3}` (lines 271–277):
    `mem_extremePoints_and_neg_of_forall_norm_sub_eq_two_lInfty`,
    `mem_extremePoints_and_neg_of_forall_norm_sub_eq_two_convergentSeq`.
  - Corollary 4.1 (lines 283–285):
    `symm_mem_extremePoints_and_neg_lInftySphere`,
    `symm_mem_extremePoints_and_neg_convergentSeqSphere`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_06622

open Filter Function Set Metric
open scoped ENNReal NNReal Topology

/-! ### Generic Piecewise Subspace Lemmas (Lemmas 4.1–4.3 and Corollary 4.1) -/

section GenericSubspace

variable {X : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) ∞)}

private lemma sphere_dist_eq {x y : Metric.sphere (0 : X) 1} :
    dist x y = ‖x.1 - y.1‖ := by
  rw [Subtype.dist_eq, dist_eq_norm]

private lemma sphere_coe_norm {x : Metric.sphere (0 : X) 1} :
    ‖(x.1 : lp (fun _ : ℕ ↦ ℝ) ∞)‖ = 1 :=
  mem_sphere_zero_iff_norm.mp x.2

private lemma sphere_abs_apply_le_one (x : Metric.sphere (0 : X) 1) (k : ℕ) :
    |(x.1 : lp (fun _ : ℕ ↦ ℝ) ∞) k| ≤ 1 := by
  have h := lp.norm_apply_le_norm ENNReal.top_ne_zero (x.1 : lp (fun _ : ℕ ↦ ℝ) ∞) k
  rwa [Real.norm_eq_abs, sphere_coe_norm] at h

private lemma sub_apply_eq_zero_of_forall_norm_sub_le_one (hX : IsPiecewiseSeqSubspace X)
    {p q : Metric.sphere (0 : X) 1}
    (h : ∀ x : Metric.sphere (0 : X) 1, ‖x.1 - p.1‖ ≤ 1 ∨ ‖x.1 - q.1‖ ≤ 1)
    {k j : ℕ} (hkj : k ≠ j) (hpk : (p.1 : lp (fun _ : ℕ ↦ ℝ) ∞) k ≠ 0) :
    (q.1 : lp (fun _ : ℕ ↦ ℝ) ∞) j = 0 := by
  by_contra hqj
  let sk : ℝ := -Real.sign ((p.1 : lp (fun _ : ℕ ↦ ℝ) ∞) k)
  let sj : ℝ := -Real.sign ((q.1 : lp (fun _ : ℕ ↦ ℝ) ∞) j)
  have hsk_abs : |sk| = 1 := by
    rcases Real.sign_apply_eq_of_ne_zero _ hpk with hs | hs <;> simp [sk, hs]
  have hsj_abs : |sj| = 1 := by
    rcases Real.sign_apply_eq_of_ne_zero _ hqj with hs | hs <;> simp [sj, hs]
  let v : X := sk • (subBasisSphere hX k).1 + sj • (subBasisSphere hX j).1
  have hv_apply : ∀ m : ℕ, (v : lp (fun _ : ℕ ↦ ℝ) ∞) m =
      sk * (if m = k then 1 else 0) + sj * (if m = j then 1 else 0) := fun m ↦ by
    dsimp only [v]
    rw [Submodule.coe_add, Submodule.coe_smul, Submodule.coe_smul, coe_subBasisSphere,
      coe_subBasisSphere, lp.coeFn_add, lp.coeFn_smul, lp.coeFn_smul, Pi.add_apply,
      Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, lp.coeFn_single, lp.coeFn_single,
      Pi.single_apply, Pi.single_apply]
  have hv_norm : ‖v‖ = 1 := by
    change ‖(v : lp (fun _ : ℕ ↦ ℝ) ∞)‖ = 1
    apply le_antisymm
    · refine lp.norm_le_of_forall_le zero_le_one fun m ↦ ?_
      rw [Real.norm_eq_abs, hv_apply m]
      by_cases hmk : m = k
      · subst hmk; simp [hkj, hsk_abs]
      · by_cases hmj : m = j
        · subst hmj; simp [hkj.symm, hsj_abs]
        · simp [hmk, hmj]
    · have hk_le := lp.norm_apply_le_norm ENNReal.top_ne_zero (v : lp (fun _ : ℕ ↦ ℝ) ∞) k
      have hvk : (v : lp (fun _ : ℕ ↦ ℝ) ∞) k = sk := by simp [hv_apply k, hkj]
      rwa [hvk, Real.norm_eq_abs, hsk_abs] at hk_le
  let x : Metric.sphere (0 : X) 1 := ⟨v, mem_sphere_zero_iff_norm.mpr hv_norm⟩
  have hxp : 1 < ‖x.1 - p.1‖ := by
    have hk_le :=
      lp.norm_apply_le_norm ENNReal.top_ne_zero ((x.1 - p.1 : X) : lp (fun _ : ℕ ↦ ℝ) ∞) k
    have hvk : (x.1 : lp (fun _ : ℕ ↦ ℝ) ∞) k = sk := by simp [x, hv_apply k, hkj]
    have habs_gt : 1 < |sk - (p.1 : lp (fun _ : ℕ ↦ ℝ) ∞) k| := by
      rcases lt_trichotomy ((p.1 : lp (fun _ : ℕ ↦ ℝ) ∞) k) 0 with hneg | hzero | hpos
      · have hs : sk = 1 := by simp [sk, Real.sign_of_neg hneg]
        rw [hs, abs_of_pos (by linarith)]
        linarith
      · exact (hpk hzero).elim
      · have hs : sk = -1 := by simp [sk, Real.sign_of_pos hpos]
        rw [hs, abs_of_neg (by linarith)]
        linarith
    have hcoord : ((x.1 - p.1 : X) : lp (fun _ : ℕ ↦ ℝ) ∞) k =
        sk - (p.1 : lp (fun _ : ℕ ↦ ℝ) ∞) k := by
      simp [hvk]
    rw [hcoord, Real.norm_eq_abs] at hk_le
    exact habs_gt.trans_le hk_le
  have hxq : 1 < ‖x.1 - q.1‖ := by
    have hj_le :=
      lp.norm_apply_le_norm ENNReal.top_ne_zero ((x.1 - q.1 : X) : lp (fun _ : ℕ ↦ ℝ) ∞) j
    have hvj : (x.1 : lp (fun _ : ℕ ↦ ℝ) ∞) j = sj := by simp [x, hv_apply j, hkj.symm]
    have habs_gt : 1 < |sj - (q.1 : lp (fun _ : ℕ ↦ ℝ) ∞) j| := by
      rcases lt_trichotomy ((q.1 : lp (fun _ : ℕ ↦ ℝ) ∞) j) 0 with hneg | hzero | hpos
      · have hs : sj = 1 := by simp [sj, Real.sign_of_neg hneg]
        rw [hs, abs_of_pos (by linarith)]
        linarith
      · exact (hqj hzero).elim
      · have hs : sj = -1 := by simp [sj, Real.sign_of_pos hpos]
        rw [hs, abs_of_neg (by linarith)]
        linarith
    have hcoord : ((x.1 - q.1 : X) : lp (fun _ : ℕ ↦ ℝ) ∞) j =
        sj - (q.1 : lp (fun _ : ℕ ↦ ℝ) ∞) j := by
      simp [hvj]
    rw [hcoord, Real.norm_eq_abs] at hj_le
    exact habs_gt.trans_le hj_le
  rcases h x with hp1 | hq1 <;> linarith

/-- In any piecewise sequence subspace $X \subseteq \ell_\infty$, if $p, q \in S_X$ satisfy
$\|x - p\| \le 1$ or $\|x - q\| \le 1$ for every $x \in S_X$, then $p$ is a signed standard
coordinate vector $\pm e_k$ and $q = -p$. -/
theorem sub_mem_pm_single_and_neg_of_forall_norm_sub_le_one (hX : IsPiecewiseSeqSubspace X)
    {p q : Metric.sphere (0 : X) 1}
    (h : ∀ x : Metric.sphere (0 : X) 1, ‖x.1 - p.1‖ ≤ 1 ∨ ‖x.1 - q.1‖ ≤ 1) :
    (∃ k : ℕ, p = subBasisSphere hX k ∨ p = -subBasisSphere hX k) ∧ q = -p := by
  have hp_ne : (p.1 : lp (fun _ : ℕ ↦ ℝ) ∞) ≠ 0 := by
    intro h0; have hn := sphere_coe_norm (x := p); rw [h0, norm_zero] at hn; norm_num at hn
  have hq_ne : (q.1 : lp (fun _ : ℕ ↦ ℝ) ∞) ≠ 0 := by
    intro h0; have hn := sphere_coe_norm (x := q); rw [h0, norm_zero] at hn; norm_num at hn
  obtain ⟨k, hpk⟩ : ∃ k : ℕ, (p.1 : lp (fun _ : ℕ ↦ ℝ) ∞) k ≠ 0 := by
    by_contra! hall; exact hp_ne (lp.ext (funext hall))
  obtain ⟨m, hqm⟩ : ∃ m : ℕ, (q.1 : lp (fun _ : ℕ ↦ ℝ) ∞) m ≠ 0 := by
    by_contra! hall; exact hq_ne (lp.ext (funext hall))
  have hm_eq_k : m = k := by
    by_contra hmk
    exact hqm (sub_apply_eq_zero_of_forall_norm_sub_le_one hX h (Ne.symm hmk) hpk)
  rcases hm_eq_k.symm with rfl
  have hsym : ∀ x : Metric.sphere (0 : X) 1, ‖x.1 - q.1‖ ≤ 1 ∨ ‖x.1 - p.1‖ ≤ 1 :=
    fun x ↦ (h x).symm
  have hp_other : ∀ j : ℕ, j ≠ k → (p.1 : lp (fun _ : ℕ ↦ ℝ) ∞) j = 0 :=
    fun j hjk ↦ sub_apply_eq_zero_of_forall_norm_sub_le_one hX hsym hjk.symm hqm
  have hq_other : ∀ j : ℕ, j ≠ k → (q.1 : lp (fun _ : ℕ ↦ ℝ) ∞) j = 0 :=
    fun j hjk ↦ sub_apply_eq_zero_of_forall_norm_sub_le_one hX h hjk.symm hpk
  have hp_single : (p.1 : lp (fun _ : ℕ ↦ ℝ) ∞) =
      lp.single (E := fun _ : ℕ ↦ ℝ) ∞ k ((p.1 : lp (fun _ : ℕ ↦ ℝ) ∞) k) := by
    ext j
    by_cases hjk : j = k
    · subst hjk; simp
    · simp [hp_other j hjk, Pi.single_eq_of_ne (M := fun _ : ℕ ↦ ℝ) hjk]
  have hq_single : (q.1 : lp (fun _ : ℕ ↦ ℝ) ∞) =
      lp.single (E := fun _ : ℕ ↦ ℝ) ∞ k ((q.1 : lp (fun _ : ℕ ↦ ℝ) ∞) k) := by
    ext j
    by_cases hjk : j = k
    · subst hjk; simp
    · simp [hq_other j hjk, Pi.single_eq_of_ne (M := fun _ : ℕ ↦ ℝ) hjk]
  have hpk_abs : |(p.1 : lp (fun _ : ℕ ↦ ℝ) ∞) k| = 1 := by
    have hn := (congrArg norm hp_single).symm
    rwa [sphere_coe_norm (x := p), lp.norm_single ENNReal.zero_lt_top, Real.norm_eq_abs] at hn
  have hqk_abs : |(q.1 : lp (fun _ : ℕ ↦ ℝ) ∞) k| = 1 := by
    have hn := (congrArg norm hq_single).symm
    rwa [sphere_coe_norm (x := q), lp.norm_single ENNReal.zero_lt_top, Real.norm_eq_abs] at hn
  have hp_pm : p = subBasisSphere hX k ∨ p = -subBasisSphere hX k := by
    rcases eq_or_eq_neg_of_abs_eq hpk_abs with h1 | hneg1
    · left; apply Subtype.ext; apply Subtype.ext
      rw [hp_single, h1, coe_subBasisSphere]
    · right; apply Subtype.ext; apply Subtype.ext
      rw [hp_single, hneg1, lp.single_neg, coe_neg_sphere, Submodule.coe_neg,
        coe_subBasisSphere]
  have hq_pm : q = subBasisSphere hX k ∨ q = -subBasisSphere hX k := by
    rcases eq_or_eq_neg_of_abs_eq hqk_abs with h1 | hneg1
    · left; apply Subtype.ext; apply Subtype.ext
      rw [hq_single, h1, coe_subBasisSphere]
    · right; apply Subtype.ext; apply Subtype.ext
      rw [hq_single, hneg1, lp.single_neg, coe_neg_sphere, Submodule.coe_neg,
        coe_subBasisSphere]
  have hqp_ne : q ≠ p := by
    intro hqp
    rw [hqp] at h
    have hn : ‖((-p : Metric.sphere (0 : X) 1) : X) - p.1‖ = 2 := by
      rw [coe_neg_sphere, ← neg_add', norm_neg, ← two_smul ℝ p.1, norm_smul,
        Real.norm_of_nonneg (by positivity), mem_sphere_zero_iff_norm.mp p.2, mul_one]
    rcases h (-p) with h1 | h1 <;> linarith
  refine ⟨⟨k, hp_pm⟩, ?_⟩
  rcases hp_pm with rfl | rfl <;> rcases hq_pm with rfl | rfl
  · exact (hqp_ne rfl).elim
  · rfl
  · exact (neg_neg (subBasisSphere hX k)).symm
  · exact (hqp_ne rfl).elim

/-- In any piecewise sequence subspace $X \subseteq \ell_\infty$, every non-expansive bijection
$F : S_X \to S_X$ maps signed standard coordinate vectors $E = \{\pm e_k\}_{k \in \mathbb{N}}$ into
$E$ and satisfies $F(-x) = -F(x)$ for $x \in E$. -/
theorem sub_map_mem_pm_single_and_neg (hX : IsPiecewiseSeqSubspace X)
    {F : Metric.sphere (0 : X) 1 → Metric.sphere (0 : X) 1}
    (hbij : Function.Bijective F) (hne : ∀ x y, dist (F x) (F y) ≤ dist x y)
    {x : Metric.sphere (0 : X) 1}
    (hx : ∃ k : ℕ, x = subBasisSphere hX k ∨ x = -subBasisSphere hX k) :
    (∃ k : ℕ, F x = subBasisSphere hX k ∨ F x = -subBasisSphere hX k) ∧ F (-x) = -F x := by
  have hcover : ∀ y : Metric.sphere (0 : X) 1, ‖y.1 - x.1‖ ≤ 1 ∨ ‖y.1 - (-x).1‖ ≤ 1 := by
    intro y
    rcases hx with ⟨k, rfl | rfl⟩
    · rcases le_total 0 ((y.1 : lp (fun _ : ℕ ↦ ℝ) ∞) k) with hyk | hyk
      · left
        change ‖(y.1 : lp (fun _ : ℕ ↦ ℝ) ∞) - (subBasisSphere hX k).1‖ ≤ 1
        rw [coe_subBasisSphere]
        refine lp.norm_le_of_forall_le zero_le_one fun j ↦ ?_
        rw [lp.coeFn_sub, Pi.sub_apply, lp.coeFn_single, Real.norm_eq_abs]
        by_cases hjk : j = k
        · subst hjk
          simp only [Pi.single_eq_same]
          have hle1 := sphere_abs_apply_le_one y j
          rw [abs_le] at hle1 ⊢
          constructor <;> linarith
        · simp [Pi.single_eq_of_ne (M := fun _ : ℕ ↦ ℝ) hjk, sphere_abs_apply_le_one y j]
      · right
        change ‖(y.1 : lp (fun _ : ℕ ↦ ℝ) ∞) - ((-subBasisSphere hX k :
          Metric.sphere (0 : X) 1).1 : lp (fun _ : ℕ ↦ ℝ) ∞)‖ ≤ 1
        rw [coe_neg_sphere, Submodule.coe_neg, coe_subBasisSphere, sub_neg_eq_add]
        refine lp.norm_le_of_forall_le zero_le_one fun j ↦ ?_
        rw [lp.coeFn_add, Pi.add_apply, lp.coeFn_single, Real.norm_eq_abs]
        by_cases hjk : j = k
        · subst hjk
          simp only [Pi.single_eq_same]
          have hle1 := sphere_abs_apply_le_one y j
          rw [abs_le] at hle1 ⊢
          constructor <;> linarith
        · simp [Pi.single_eq_of_ne (M := fun _ : ℕ ↦ ℝ) hjk, sphere_abs_apply_le_one y j]
    · rcases le_total ((y.1 : lp (fun _ : ℕ ↦ ℝ) ∞) k) 0 with hyk | hyk
      · left
        change ‖(y.1 : lp (fun _ : ℕ ↦ ℝ) ∞) - ((-subBasisSphere hX k :
          Metric.sphere (0 : X) 1).1 : lp (fun _ : ℕ ↦ ℝ) ∞)‖ ≤ 1
        rw [coe_neg_sphere, Submodule.coe_neg, coe_subBasisSphere, sub_neg_eq_add]
        refine lp.norm_le_of_forall_le zero_le_one fun j ↦ ?_
        rw [lp.coeFn_add, Pi.add_apply, lp.coeFn_single, Real.norm_eq_abs]
        by_cases hjk : j = k
        · subst hjk
          simp only [Pi.single_eq_same]
          have hle1 := sphere_abs_apply_le_one y j
          rw [abs_le] at hle1 ⊢
          constructor <;> linarith
        · simp [Pi.single_eq_of_ne (M := fun _ : ℕ ↦ ℝ) hjk, sphere_abs_apply_le_one y j]
      · right
        rw [neg_neg]
        change ‖(y.1 : lp (fun _ : ℕ ↦ ℝ) ∞) - (subBasisSphere hX k).1‖ ≤ 1
        rw [coe_subBasisSphere]
        refine lp.norm_le_of_forall_le zero_le_one fun j ↦ ?_
        rw [lp.coeFn_sub, Pi.sub_apply, lp.coeFn_single, Real.norm_eq_abs]
        by_cases hjk : j = k
        · subst hjk
          simp only [Pi.single_eq_same]
          have hle1 := sphere_abs_apply_le_one y j
          rw [abs_le] at hle1 ⊢
          constructor <;> linarith
        · simp [Pi.single_eq_of_ne (M := fun _ : ℕ ↦ ℝ) hjk, sphere_abs_apply_le_one y j]
  have hFcover :
      ∀ z : Metric.sphere (0 : X) 1, ‖z.1 - (F x).1‖ ≤ 1 ∨ ‖z.1 - (F (-x)).1‖ ≤ 1 := by
    intro z
    obtain ⟨y, rfl⟩ := hbij.surjective z
    rcases hcover y with h1 | h2
    · left
      have hd := hne y x
      rw [sphere_dist_eq, sphere_dist_eq] at hd
      exact hd.trans h1
    · right
      have hd := hne y (-x)
      rw [sphere_dist_eq, sphere_dist_eq] at hd
      exact hd.trans h2
  exact sub_mem_pm_single_and_neg_of_forall_norm_sub_le_one hX hFcover

/-- In any piecewise sequence subspace $X \subseteq \ell_\infty$, if $p, q \in S_X$ satisfy
$\|x - p\| = 2$ or $\|x - q\| = 2$ for every $x \in S_X$, then $p \in \mathrm{ext}(B_X)$ and
$q = -p$. -/
theorem sub_mem_extremePoints_and_neg_of_forall_norm_sub_eq_two (hX : IsPiecewiseSeqSubspace X)
    {p q : Metric.sphere (0 : X) 1}
    (h : ∀ x : Metric.sphere (0 : X) 1, ‖x.1 - p.1‖ = 2 ∨ ‖x.1 - q.1‖ = 2) :
    p.1 ∈ (Metric.closedBall (0 : X) 1).extremePoints ℝ ∧ q = -p := by
  have habs_one : ∀ r s : Metric.sphere (0 : X) 1,
      (∀ x : Metric.sphere (0 : X) 1, ‖x.1 - r.1‖ = 2 ∨ ‖x.1 - s.1‖ = 2) →
      ∀ k : ℕ, |(r.1 : lp (fun _ : ℕ ↦ ℝ) ∞) k| = 1 := by
    intro r s hrs k
    refine le_antisymm (sphere_abs_apply_le_one r k) ?_
    by_contra! hlt
    have hr_pos_le : ‖(subBasisSphere hX k).1 - r.1‖ < 2 := by
      change ‖((subBasisSphere hX k).1 : lp (fun _ : ℕ ↦ ℝ) ∞) -
        (r.1 : lp (fun _ : ℕ ↦ ℝ) ∞)‖ < 2
      rw [coe_subBasisSphere]
      set M : ℝ := max 1 (1 + |(r.1 : lp (fun _ : ℕ ↦ ℝ) ∞) k|)
      have hM_lt : M < 2 := max_lt (by norm_num) (by linarith)
      refine (lp.norm_le_of_forall_le (by positivity) fun j ↦ ?_).trans_lt hM_lt
      rw [lp.coeFn_sub, Pi.sub_apply, lp.coeFn_single, Real.norm_eq_abs]
      by_cases hjk : j = k
      · subst hjk
        simp only [Pi.single_eq_same]
        exact (abs_sub_le 1 0 _).trans (by
          rw [sub_zero, zero_sub, abs_neg, abs_one]
          exact le_max_right _ _)
      · simp only [Pi.single_eq_of_ne (M := fun _ : ℕ ↦ ℝ) hjk, zero_sub, abs_neg]
        exact (sphere_abs_apply_le_one r j).trans (le_max_left _ _)
    have hr_neg_le : ‖(-subBasisSphere hX k).1 - r.1‖ < 2 := by
      change ‖((-subBasisSphere hX k : Metric.sphere (0 : X) 1).1 : lp (fun _ : ℕ ↦ ℝ) ∞) -
        (r.1 : lp (fun _ : ℕ ↦ ℝ) ∞)‖ < 2
      rw [coe_neg_sphere, Submodule.coe_neg, coe_subBasisSphere]
      set M : ℝ := max 1 (1 + |(r.1 : lp (fun _ : ℕ ↦ ℝ) ∞) k|)
      have hM_lt : M < 2 := max_lt (by norm_num) (by linarith)
      refine (lp.norm_le_of_forall_le (by positivity) fun j ↦ ?_).trans_lt hM_lt
      rw [lp.coeFn_sub, Pi.sub_apply, lp.coeFn_neg, Pi.neg_apply, lp.coeFn_single,
        Real.norm_eq_abs]
      by_cases hjk : j = k
      · subst hjk
        simp only [Pi.single_eq_same]
        have htri := abs_sub_le (-1 : ℝ) 0 ((r.1 : lp (fun _ : ℕ ↦ ℝ) ∞) j)
        rw [sub_zero, zero_sub, abs_neg, abs_neg, abs_one] at htri
        exact htri.trans (le_max_right _ _)
      · simp only [Pi.single_eq_of_ne (M := fun _ : ℕ ↦ ℝ) hjk, neg_zero, zero_sub, abs_neg]
        exact (sphere_abs_apply_le_one r j).trans (le_max_left _ _)
    have hs_pos : ‖(subBasisSphere hX k).1 - s.1‖ = 2 := by
      rcases hrs (subBasisSphere hX k) with h1 | h2
      · linarith
      · exact h2
    have hs_neg : ‖(-subBasisSphere hX k).1 - s.1‖ = 2 := by
      rcases hrs (-subBasisSphere hX k) with h1 | h2
      · linarith
      · exact h2
    have hsk_pos : 2 ≤ |1 - (s.1 : lp (fun _ : ℕ ↦ ℝ) ∞) k| := by
      by_contra! hsk
      set M : ℝ := max 1 |1 - (s.1 : lp (fun _ : ℕ ↦ ℝ) ∞) k|
      have hM_lt : M < 2 := max_lt (by norm_num) hsk
      have hle : ‖(subBasisSphere hX k).1 - s.1‖ ≤ M := by
        change ‖((subBasisSphere hX k).1 : lp (fun _ : ℕ ↦ ℝ) ∞) -
          (s.1 : lp (fun _ : ℕ ↦ ℝ) ∞)‖ ≤ M
        rw [coe_subBasisSphere]
        refine lp.norm_le_of_forall_le (by positivity) fun j ↦ ?_
        rw [lp.coeFn_sub, Pi.sub_apply, lp.coeFn_single, Real.norm_eq_abs]
        by_cases hjk : j = k
        · subst hjk; simp [M]
        · simp [M, Pi.single_eq_of_ne (M := fun _ : ℕ ↦ ℝ) hjk, sphere_abs_apply_le_one s j]
      linarith
    have hsk_neg : 2 ≤ |(-1 : ℝ) - (s.1 : lp (fun _ : ℕ ↦ ℝ) ∞) k| := by
      by_contra! hsk
      set M : ℝ := max 1 |(-1 : ℝ) - (s.1 : lp (fun _ : ℕ ↦ ℝ) ∞) k|
      have hM_lt : M < 2 := max_lt (by norm_num) hsk
      have hle : ‖(-subBasisSphere hX k).1 - s.1‖ ≤ M := by
        change ‖((-subBasisSphere hX k : Metric.sphere (0 : X) 1).1 : lp (fun _ : ℕ ↦ ℝ) ∞) -
          (s.1 : lp (fun _ : ℕ ↦ ℝ) ∞)‖ ≤ M
        rw [coe_neg_sphere, Submodule.coe_neg, coe_subBasisSphere]
        refine lp.norm_le_of_forall_le (by positivity) fun j ↦ ?_
        rw [lp.coeFn_sub, Pi.sub_apply, lp.coeFn_neg, Pi.neg_apply, lp.coeFn_single,
          Real.norm_eq_abs]
        by_cases hjk : j = k
        · subst hjk; simp [M]
        · simp [M, Pi.single_eq_of_ne (M := fun _ : ℕ ↦ ℝ) hjk, sphere_abs_apply_le_one s j]
      linarith
    have hsk_le1 := sphere_abs_apply_le_one s k
    rw [abs_le] at hsk_le1
    rcases le_abs.mp hsk_pos with h1 | h1 <;> rcases le_abs.mp hsk_neg with h2 | h2 <;> linarith
  have hp_abs := habs_one p q h
  have hq_abs := habs_one q p (fun x ↦ (h x).symm)
  refine ⟨?_, ?_⟩
  · rw [sub_extremePoints_closedBall hX]
    exact hp_abs
  apply Subtype.ext
  apply Subtype.ext
  ext k
  have hne_coord : (p.1 : lp (fun _ : ℕ ↦ ℝ) ∞) k ≠ (q.1 : lp (fun _ : ℕ ↦ ℝ) ∞) k := by
    intro heq
    have hpk1 : |(p.1 : lp (fun _ : ℕ ↦ ℝ) ∞) k| = 1 := hp_abs k
    let x : Metric.sphere (0 : X) 1 :=
      ⟨(p.1 : lp (fun _ : ℕ ↦ ℝ) ∞) k • (subBasisSphere hX k).1, by
        rw [mem_sphere_zero_iff_norm]
        change ‖(p.1 : lp (fun _ : ℕ ↦ ℝ) ∞) k • ((subBasisSphere hX k).1 :
          lp (fun _ : ℕ ↦ ℝ) ∞)‖ = 1
        rw [norm_smul, Real.norm_eq_abs, hpk1, one_mul, coe_subBasisSphere,
          lp.norm_single ENNReal.zero_lt_top, norm_one]⟩
    have hxp : ‖x.1 - p.1‖ ≤ 1 := by
      change ‖(x.1 : lp (fun _ : ℕ ↦ ℝ) ∞) - (p.1 : lp (fun _ : ℕ ↦ ℝ) ∞)‖ ≤ 1
      refine lp.norm_le_of_forall_le zero_le_one fun j ↦ ?_
      rw [lp.coeFn_sub, Pi.sub_apply, Real.norm_eq_abs]
      have hxj : (x.1 : lp (fun _ : ℕ ↦ ℝ) ∞) j =
          (p.1 : lp (fun _ : ℕ ↦ ℝ) ∞) k * (if j = k then 1 else 0) := by
        simp [x, coe_subBasisSphere, lp.single_apply, Pi.single_apply]
      by_cases hjk : j = k
      · subst hjk; simp [hxj]
      · simp [hxj, hjk, sphere_abs_apply_le_one p j]
    have hxq : ‖x.1 - q.1‖ ≤ 1 := by
      change ‖(x.1 : lp (fun _ : ℕ ↦ ℝ) ∞) - (q.1 : lp (fun _ : ℕ ↦ ℝ) ∞)‖ ≤ 1
      refine lp.norm_le_of_forall_le zero_le_one fun j ↦ ?_
      rw [lp.coeFn_sub, Pi.sub_apply, Real.norm_eq_abs]
      have hxj : (x.1 : lp (fun _ : ℕ ↦ ℝ) ∞) j =
          (p.1 : lp (fun _ : ℕ ↦ ℝ) ∞) k * (if j = k then 1 else 0) := by
        simp [x, coe_subBasisSphere, lp.single_apply, Pi.single_apply]
      by_cases hjk : j = k
      · subst hjk; simp [hxj, heq]
      · simp [hxj, hjk, sphere_abs_apply_le_one q j]
    rcases h x with h1 | h2 <;> linarith
  have hk_neg : (q.1 : lp (fun _ : ℕ ↦ ℝ) ∞) k = -(p.1 : lp (fun _ : ℕ ↦ ℝ) ∞) k := by
    rcases eq_or_eq_neg_of_abs_eq (hp_abs k) with h1 | h1 <;>
      rcases eq_or_eq_neg_of_abs_eq (hq_abs k) with h2 | h2
    · exact (hne_coord (h1.trans h2.symm)).elim
    · rw [h1, h2]
    · rw [h1, h2, neg_neg]
    · exact (hne_coord (h1.trans h2.symm)).elim
  simpa only [coe_neg_sphere, Submodule.coe_neg, lp.coeFn_neg, Pi.neg_apply] using hk_neg

/-- In any piecewise sequence subspace $X \subseteq \ell_\infty$, the inverse of any non-expansive
bijection $F : S_X \to S_X$ preserves $\mathrm{ext}(B_X)$ and satisfies $F^{-1}(-x) = -F^{-1}(x)$
for every $x \in \mathrm{ext}(B_X)$. -/
theorem sub_symm_mem_extremePoints_and_neg (hX : IsPiecewiseSeqSubspace X)
    {F : Metric.sphere (0 : X) 1 → Metric.sphere (0 : X) 1}
    (hbij : Function.Bijective F) (hne : ∀ x y, dist (F x) (F y) ≤ dist x y)
    {x : Metric.sphere (0 : X) 1} (hx : x.1 ∈ (Metric.closedBall (0 : X) 1).extremePoints ℝ) :
    ((Equiv.ofBijective F hbij).symm x).1 ∈ (Metric.closedBall (0 : X) 1).extremePoints ℝ ∧
      (Equiv.ofBijective F hbij).symm (-x) = -(Equiv.ofBijective F hbij).symm x := by
  let e := Equiv.ofBijective F hbij
  have hx_abs : ∀ k : ℕ, |(x.1 : lp (fun _ : ℕ ↦ ℝ) ∞) k| = 1 := by
    rw [sub_extremePoints_closedBall hX] at hx
    exact hx
  have hex_antipodal :
      ∀ y : Metric.sphere (0 : X) 1, ‖y.1 - x.1‖ = 2 ∨ ‖y.1 - (-x).1‖ = 2 := by
    intro y
    have hy_le : ‖y.1 - x.1‖ ≤ 2 := by
      calc ‖y.1 - x.1‖ ≤ ‖y.1‖ + ‖x.1‖ := norm_sub_le _ _
        _ = 2 := by rw [mem_sphere_zero_iff_norm.mp y.2, mem_sphere_zero_iff_norm.mp x.2]; norm_num
    have hny_le : ‖y.1 - (-x).1‖ ≤ 2 := by
      calc ‖y.1 - (-x).1‖ ≤ ‖y.1‖ + ‖(-x).1‖ := norm_sub_le _ _
        _ = 2 := by
          rw [mem_sphere_zero_iff_norm.mp y.2, mem_sphere_zero_iff_norm.mp (-x).2]; norm_num
    by_contra! hnot
    have hlt1 : ‖y.1 - x.1‖ < 2 := lt_of_le_of_ne hy_le hnot.1
    have hlt2 : ‖y.1 - (-x).1‖ < 2 := lt_of_le_of_ne hny_le hnot.2
    set M : ℝ := max ‖y.1 - x.1‖ ‖y.1 - (-x).1‖
    have hM_lt : M < 2 := max_lt hlt1 hlt2
    have hcoord_le : ∀ k : ℕ, |(y.1 : lp (fun _ : ℕ ↦ ℝ) ∞) k| ≤ M - 1 := fun k ↦ by
      have h1 : |(y.1 : lp (fun _ : ℕ ↦ ℝ) ∞) k - (x.1 : lp (fun _ : ℕ ↦ ℝ) ∞) k| ≤ M := by
        have hk := lp.norm_apply_le_norm ENNReal.top_ne_zero ((y.1 - x.1 : X) :
          lp (fun _ : ℕ ↦ ℝ) ∞) k
        rw [Submodule.coe_sub, lp.coeFn_sub, Pi.sub_apply, Real.norm_eq_abs] at hk
        exact hk.trans (le_max_left _ _)
      have h2 : |(y.1 : lp (fun _ : ℕ ↦ ℝ) ∞) k + (x.1 : lp (fun _ : ℕ ↦ ℝ) ∞) k| ≤ M := by
        have hk := lp.norm_apply_le_norm ENNReal.top_ne_zero ((y.1 + x.1 : X) :
          lp (fun _ : ℕ ↦ ℝ) ∞) k
        rw [Submodule.coe_add, lp.coeFn_add, Pi.add_apply, Real.norm_eq_abs] at hk
        have hM_right : ‖y.1 + x.1‖ ≤ M := by
          have hr : ‖y.1 - (-x).1‖ ≤ M := le_max_right _ _
          rwa [coe_neg_sphere, sub_neg_eq_add] at hr
        exact hk.trans hM_right
      rw [abs_le] at h1 h2 ⊢
      rcases eq_or_eq_neg_of_abs_eq (hx_abs k) with hxk | hxk
      · rw [hxk] at h1 h2
        exact ⟨by linarith, by linarith⟩
      · rw [hxk] at h1 h2
        exact ⟨by linarith, by linarith⟩
    have hM_ge1 : 0 ≤ M - 1 := (abs_nonneg _).trans (hcoord_le 0)
    have hy_norm_le : ‖(y.1 : lp (fun _ : ℕ ↦ ℝ) ∞)‖ ≤ M - 1 :=
      lp.norm_le_of_forall_le hM_ge1 fun k ↦ by
        rw [Real.norm_eq_abs]
        exact hcoord_le k
    have hy_norm : ‖(y.1 : lp (fun _ : ℕ ↦ ℝ) ∞)‖ = 1 := sphere_coe_norm
    linarith
  have hmax : ∀ z : Metric.sphere (0 : X) 1,
      ‖z.1 - (e.symm x).1‖ = 2 ∨ ‖z.1 - (e.symm (-x)).1‖ = 2 := by
    intro z
    have htri_pos : ‖z.1 - (e.symm x).1‖ ≤ 2 := by
      calc ‖z.1 - (e.symm x).1‖ ≤ ‖z.1‖ + ‖(e.symm x).1‖ := norm_sub_le _ _
        _ = 2 := by
          rw [mem_sphere_zero_iff_norm.mp z.2, mem_sphere_zero_iff_norm.mp (e.symm x).2]
          norm_num
    have htri_neg : ‖z.1 - (e.symm (-x)).1‖ ≤ 2 := by
      calc ‖z.1 - (e.symm (-x)).1‖ ≤ ‖z.1‖ + ‖(e.symm (-x)).1‖ := norm_sub_le _ _
        _ = 2 := by
          rw [mem_sphere_zero_iff_norm.mp z.2, mem_sphere_zero_iff_norm.mp (e.symm (-x)).2]
          norm_num
    rcases hex_antipodal (F z) with hFz | hFz
    · left
      have hge : 2 ≤ ‖z.1 - (e.symm x).1‖ := by
        have h1 := hne z (e.symm x)
        have hFe : F (e.symm x) = x := e.apply_symm_apply x
        rw [sphere_dist_eq, sphere_dist_eq, hFe, hFz] at h1
        exact h1
      linarith
    · right
      have hge : 2 ≤ ‖z.1 - (e.symm (-x)).1‖ := by
        have h1 := hne z (e.symm (-x))
        have hFe : F (e.symm (-x)) = -x := e.apply_symm_apply (-x)
        rw [sphere_dist_eq, sphere_dist_eq, hFe, hFz] at h1
        exact h1
      linarith
  exact sub_mem_extremePoints_and_neg_of_forall_norm_sub_eq_two hX hmax

end GenericSubspace

/-! ### Instantiations on $S_{\ell_\infty}$ and $S_c$ -/

section ConcreteSpaces

private noncomputable def conjTopSphere
    (F : Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) ∞) 1 →
      Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) ∞) 1) :
    Metric.sphere (0 : (⊤ : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) ∞))) 1 →
      Metric.sphere (0 : (⊤ : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) ∞))) 1 :=
  fun x ↦ topSphereIsometryEquiv.symm (F (topSphereIsometryEquiv x))

private lemma conjTopSphere_apply
    (F : Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) ∞) 1 →
      Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) ∞) 1)
    (x : Metric.sphere (0 : (⊤ : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) ∞))) 1) :
    conjTopSphere F x = topSphereIsometryEquiv.symm (F (topSphereIsometryEquiv x)) := rfl

private lemma conjTopSphere_bijective
    {F : Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) ∞) 1 →
      Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) ∞) 1}
    (hbij : Function.Bijective F) : Function.Bijective (conjTopSphere F) :=
  topSphereIsometryEquiv.symm.bijective.comp (hbij.comp topSphereIsometryEquiv.bijective)

private lemma conjTopSphere_nonexp
    {F : Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) ∞) 1 →
      Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) ∞) 1}
    (hne : ∀ x y, dist (F x) (F y) ≤ dist x y) :
    ∀ x y, dist (conjTopSphere F x) (conjTopSphere F y) ≤ dist x y := fun x y ↦ by
  dsimp only [conjTopSphere]
  rw [topSphereIsometryEquiv.symm.dist_eq, ← topSphereIsometryEquiv.dist_eq x y]
  exact hne _ _

private lemma conjTopSphere_symm
    {F : Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) ∞) 1 →
      Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) ∞) 1}
    (hbij : Function.Bijective F) (x : Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) ∞) 1) :
    (Equiv.ofBijective (conjTopSphere F) (conjTopSphere_bijective hbij)).symm
        (topSphereIsometryEquiv.symm x) =
      topSphereIsometryEquiv.symm ((Equiv.ofBijective F hbij).symm x) := by
  let eC := Equiv.ofBijective (conjTopSphere F) (conjTopSphere_bijective hbij)
  apply eC.injective
  change eC (eC.symm _) =
    conjTopSphere F (topSphereIsometryEquiv.symm ((Equiv.ofBijective F hbij).symm x))
  rw [eC.apply_symm_apply]
  dsimp only [conjTopSphere]
  have h1 : F (topSphereIsometryEquiv (topSphereIsometryEquiv.symm
      ((Equiv.ofBijective F hbij).symm x))) = x := by
    rw [topSphereIsometryEquiv.apply_symm_apply]
    exact (Equiv.ofBijective F hbij).apply_symm_apply x
  rw [h1]

private lemma topSphereIsometryEquiv_neg
    (x : Metric.sphere (0 : (⊤ : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) ∞))) 1) :
    topSphereIsometryEquiv (-x) = -topSphereIsometryEquiv x := by
  apply Subtype.ext
  rw [coe_neg_sphere, coe_topSphereIsometryEquiv, coe_topSphereIsometryEquiv,
    coe_neg_sphere, Submodule.coe_neg]

private lemma topSphereIsometryEquiv_symm_neg
    (x : Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) ∞) 1) :
    topSphereIsometryEquiv.symm (-x) = -topSphereIsometryEquiv.symm x := by
  apply Subtype.ext
  apply Subtype.ext
  rw [coe_neg_sphere, Submodule.coe_neg, coe_topSphereIsometryEquiv_symm,
    coe_topSphereIsometryEquiv_symm, coe_neg_sphere]

/-- If $p, q \in S_{\ell_\infty}$ satisfy $\|x - p\| \le 1$ or $\|x - q\| \le 1$ for every
$x \in S_{\ell_\infty}$, then $p \in \{\pm e_k\}_{k \in \mathbb{N}}$ and $q = -p$. -/
theorem mem_pm_single_and_neg_of_forall_norm_sub_le_one_lInfty
    {p q : Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) ∞) 1}
    (h : ∀ x : Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) ∞) 1,
      ‖(x : lp (fun _ : ℕ ↦ ℝ) ∞) - p‖ ≤ 1 ∨ ‖(x : lp (fun _ : ℕ ↦ ℝ) ∞) - q‖ ≤ 1) :
    (∃ k : ℕ, p = lInftyBasisSphere k ∨ p = -lInftyBasisSphere k) ∧ q = -p := by
  have hsub : ∀ x : Metric.sphere (0 : (⊤ : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) ∞))) 1,
      ‖x.1 - (topSphereIsometryEquiv.symm p).1‖ ≤ 1 ∨
        ‖x.1 - (topSphereIsometryEquiv.symm q).1‖ ≤ 1 := by
    intro x
    change ‖(x.1 : lp (fun _ : ℕ ↦ ℝ) ∞) -
        ((topSphereIsometryEquiv.symm p).1 : lp (fun _ : ℕ ↦ ℝ) ∞)‖ ≤ 1 ∨
      ‖(x.1 : lp (fun _ : ℕ ↦ ℝ) ∞) -
        ((topSphereIsometryEquiv.symm q).1 : lp (fun _ : ℕ ↦ ℝ) ∞)‖ ≤ 1
    rw [coe_topSphereIsometryEquiv_symm, coe_topSphereIsometryEquiv_symm,
      ← coe_topSphereIsometryEquiv x]
    exact h (topSphereIsometryEquiv x)
  obtain ⟨⟨k, hpm⟩, hneg⟩ :=
    sub_mem_pm_single_and_neg_of_forall_norm_sub_le_one isPiecewiseSeqSubspace_top hsub
  refine ⟨⟨k, ?_⟩, ?_⟩
  · rcases hpm with h1 | h2
    · left
      have h1' := congrArg topSphereIsometryEquiv h1
      simpa only [topSphereIsometryEquiv.apply_symm_apply,
        topSphereIsometryEquiv_subBasisSphere] using h1'
    · right
      have h2' := congrArg topSphereIsometryEquiv h2
      simpa only [topSphereIsometryEquiv.apply_symm_apply, topSphereIsometryEquiv_neg,
        topSphereIsometryEquiv_subBasisSphere] using h2'
  · have hneg' := congrArg topSphereIsometryEquiv hneg
    simpa only [topSphereIsometryEquiv.apply_symm_apply, topSphereIsometryEquiv_neg] using hneg'

/-- If $p, q \in S_c$ satisfy $\|x - p\| \le 1$ or $\|x - q\| \le 1$ for every $x \in S_c$, then
$p \in \{\pm e_k\}_{k \in \mathbb{N}}$ and $q = -p$. -/
theorem mem_pm_single_and_neg_of_forall_norm_sub_le_one_convergentSeq
    {p q : Metric.sphere (0 : SequenceSpace.ConvergentSeq ℝ) 1}
    (h : ∀ x : Metric.sphere (0 : SequenceSpace.ConvergentSeq ℝ) 1,
      ‖x.1 - p.1‖ ≤ 1 ∨ ‖x.1 - q.1‖ ≤ 1) :
    (∃ k : ℕ, p = convergentSeqBasisSphere k ∨ p = -convergentSeqBasisSphere k) ∧ q = -p := by
  simpa only [convergentSeqBasisSphere_def] using
    sub_mem_pm_single_and_neg_of_forall_norm_sub_le_one isPiecewiseSeqSubspace_convergentSeq h

/-- Any non-expansive bijection $F : S_{\ell_\infty} \to S_{\ell_\infty}$ maps
$E = \{\pm e_k\}_{k \in \mathbb{N}}$ into $E$ and satisfies $F(-x) = -F(x)$ for $x \in E$. -/
theorem map_mem_pm_single_and_neg_lInftySphere
    {F : Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) ∞) 1 →
      Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) ∞) 1}
    (hbij : Function.Bijective F) (hne : ∀ x y, dist (F x) (F y) ≤ dist x y)
    {x : Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) ∞) 1}
    (hx : ∃ k : ℕ, x = lInftyBasisSphere k ∨ x = -lInftyBasisSphere k) :
    (∃ k : ℕ, F x = lInftyBasisSphere k ∨ F x = -lInftyBasisSphere k) ∧ F (-x) = -F x := by
  have hx_top : ∃ k : ℕ,
      topSphereIsometryEquiv.symm x = subBasisSphere isPiecewiseSeqSubspace_top k ∨
        topSphereIsometryEquiv.symm x = -subBasisSphere isPiecewiseSeqSubspace_top k := by
    rcases hx with ⟨k, rfl | rfl⟩
    · refine ⟨k, Or.inl (topSphereIsometryEquiv.injective ?_)⟩
      rw [topSphereIsometryEquiv.apply_symm_apply, topSphereIsometryEquiv_subBasisSphere]
    · refine ⟨k, Or.inr (topSphereIsometryEquiv.injective ?_)⟩
      rw [topSphereIsometryEquiv_neg, topSphereIsometryEquiv_subBasisSphere,
        topSphereIsometryEquiv.apply_symm_apply]
  obtain ⟨⟨k, hFk⟩, hFneg⟩ := sub_map_mem_pm_single_and_neg isPiecewiseSeqSubspace_top
    (conjTopSphere_bijective hbij) (conjTopSphere_nonexp hne) hx_top
  refine ⟨⟨k, ?_⟩, ?_⟩
  · rcases hFk with h1 | h2
    · left
      have h1' := congrArg topSphereIsometryEquiv h1
      simpa only [conjTopSphere_apply, topSphereIsometryEquiv.apply_symm_apply,
        topSphereIsometryEquiv_subBasisSphere] using h1'
    · right
      have h2' := congrArg topSphereIsometryEquiv h2
      simpa only [conjTopSphere_apply, topSphereIsometryEquiv.apply_symm_apply,
        topSphereIsometryEquiv_neg, topSphereIsometryEquiv_subBasisSphere] using h2'
  · have hneg' := congrArg topSphereIsometryEquiv hFneg
    simpa only [conjTopSphere_apply, topSphereIsometryEquiv_symm_neg,
      topSphereIsometryEquiv.apply_symm_apply, topSphereIsometryEquiv_neg] using hneg'

/-- Any non-expansive bijection $F : S_c \to S_c$ maps $E = \{\pm e_k\}_{k \in \mathbb{N}}$ into
$E$ and satisfies $F(-x) = -F(x)$ for $x \in E$. -/
theorem map_mem_pm_single_and_neg_convergentSeqSphere
    {F : Metric.sphere (0 : SequenceSpace.ConvergentSeq ℝ) 1 →
      Metric.sphere (0 : SequenceSpace.ConvergentSeq ℝ) 1}
    (hbij : Function.Bijective F) (hne : ∀ x y, dist (F x) (F y) ≤ dist x y)
    {x : Metric.sphere (0 : SequenceSpace.ConvergentSeq ℝ) 1}
    (hx : ∃ k : ℕ, x = convergentSeqBasisSphere k ∨ x = -convergentSeqBasisSphere k) :
    (∃ k : ℕ, F x = convergentSeqBasisSphere k ∨ F x = -convergentSeqBasisSphere k) ∧
      F (-x) = -F x := by
  simp only [convergentSeqBasisSphere_def] at hx ⊢
  exact sub_map_mem_pm_single_and_neg isPiecewiseSeqSubspace_convergentSeq hbij hne hx

/-- If $p, q \in S_{\ell_\infty}$ satisfy $\|x - p\| = 2$ or $\|x - q\| = 2$ for every
$x \in S_{\ell_\infty}$, then $p \in \mathrm{ext}(B_{\ell_\infty})$ and $q = -p$. -/
theorem mem_extremePoints_and_neg_of_forall_norm_sub_eq_two_lInfty
    {p q : Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) ∞) 1}
    (h : ∀ x : Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) ∞) 1,
      ‖(x : lp (fun _ : ℕ ↦ ℝ) ∞) - p‖ = 2 ∨ ‖(x : lp (fun _ : ℕ ↦ ℝ) ∞) - q‖ = 2) :
    (p : lp (fun _ : ℕ ↦ ℝ) ∞) ∈
        (Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) ∞) 1).extremePoints ℝ ∧
      q = -p := by
  have hsub : ∀ x : Metric.sphere (0 : (⊤ : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) ∞))) 1,
      ‖x.1 - (topSphereIsometryEquiv.symm p).1‖ = 2 ∨
        ‖x.1 - (topSphereIsometryEquiv.symm q).1‖ = 2 := by
    intro x
    change ‖(x.1 : lp (fun _ : ℕ ↦ ℝ) ∞) -
        ((topSphereIsometryEquiv.symm p).1 : lp (fun _ : ℕ ↦ ℝ) ∞)‖ = 2 ∨
      ‖(x.1 : lp (fun _ : ℕ ↦ ℝ) ∞) -
        ((topSphereIsometryEquiv.symm q).1 : lp (fun _ : ℕ ↦ ℝ) ∞)‖ = 2
    rw [coe_topSphereIsometryEquiv_symm, coe_topSphereIsometryEquiv_symm,
      ← coe_topSphereIsometryEquiv x]
    exact h (topSphereIsometryEquiv x)
  obtain ⟨hp_ext, hneg⟩ :=
    sub_mem_extremePoints_and_neg_of_forall_norm_sub_eq_two isPiecewiseSeqSubspace_top hsub
  rw [sub_extremePoints_closedBall isPiecewiseSeqSubspace_top] at hp_ext
  refine ⟨?_, ?_⟩
  · rw [extremePoints_closedBall_lInfty]
    intro k
    simpa [coe_topSphereIsometryEquiv_symm] using hp_ext k
  · have hneg' := congrArg topSphereIsometryEquiv hneg
    simpa only [topSphereIsometryEquiv.apply_symm_apply, topSphereIsometryEquiv_neg] using hneg'

/-- If $p, q \in S_c$ satisfy $\|x - p\| = 2$ or $\|x - q\| = 2$ for every $x \in S_c$, then
$p \in \mathrm{ext}(B_c)$ and $q = -p$. -/
theorem mem_extremePoints_and_neg_of_forall_norm_sub_eq_two_convergentSeq
    {p q : Metric.sphere (0 : SequenceSpace.ConvergentSeq ℝ) 1}
    (h : ∀ x : Metric.sphere (0 : SequenceSpace.ConvergentSeq ℝ) 1,
      ‖x.1 - p.1‖ = 2 ∨ ‖x.1 - q.1‖ = 2) :
    p.1 ∈ (Metric.closedBall (0 : SequenceSpace.ConvergentSeq ℝ) 1).extremePoints ℝ ∧ q = -p :=
  sub_mem_extremePoints_and_neg_of_forall_norm_sub_eq_two isPiecewiseSeqSubspace_convergentSeq h

/-- For any non-expansive bijection $F : S_{\ell_\infty} \to S_{\ell_\infty}$ and
$x \in \mathrm{ext}(B_{\ell_\infty})$, we have $F^{-1}(x) \in \mathrm{ext}(B_{\ell_\infty})$ and
$F^{-1}(-x) = -F^{-1}(x)$. -/
theorem symm_mem_extremePoints_and_neg_lInftySphere
    {F : Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) ∞) 1 →
      Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) ∞) 1}
    (hbij : Function.Bijective F) (hne : ∀ x y, dist (F x) (F y) ≤ dist x y)
    {x : Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) ∞) 1}
    (hx : (x : lp (fun _ : ℕ ↦ ℝ) ∞) ∈
      (Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) ∞) 1).extremePoints ℝ) :
    (((Equiv.ofBijective F hbij).symm x : Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) ∞) 1) :
        lp (fun _ : ℕ ↦ ℝ) ∞) ∈
        (Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) ∞) 1).extremePoints ℝ ∧
      (Equiv.ofBijective F hbij).symm (-x) = -(Equiv.ofBijective F hbij).symm x := by
  rw [extremePoints_closedBall_lInfty] at hx ⊢
  have hx_top : (topSphereIsometryEquiv.symm x).1 ∈
      (Metric.closedBall (0 : (⊤ : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) ∞))) 1).extremePoints ℝ := by
    rw [sub_extremePoints_closedBall isPiecewiseSeqSubspace_top]
    intro k
    simpa [coe_topSphereIsometryEquiv_symm] using hx k
  obtain ⟨hsymm_ext, hsymm_neg⟩ := sub_symm_mem_extremePoints_and_neg isPiecewiseSeqSubspace_top
    (conjTopSphere_bijective hbij) (conjTopSphere_nonexp hne) hx_top
  rw [sub_extremePoints_closedBall isPiecewiseSeqSubspace_top,
    conjTopSphere_symm hbij x] at hsymm_ext
  refine ⟨fun k ↦ by simpa [coe_topSphereIsometryEquiv_symm] using hsymm_ext k, ?_⟩
  rw [← topSphereIsometryEquiv_symm_neg x] at hsymm_neg
  rw [conjTopSphere_symm hbij (-x), conjTopSphere_symm hbij x] at hsymm_neg
  have hneg' := congrArg topSphereIsometryEquiv hsymm_neg
  simpa only [topSphereIsometryEquiv.apply_symm_apply, topSphereIsometryEquiv_neg] using hneg'

/-- For any non-expansive bijection $F : S_c \to S_c$ and $x \in \mathrm{ext}(B_c)$, we have
$F^{-1}(x) \in \mathrm{ext}(B_c)$ and $F^{-1}(-x) = -F^{-1}(x)$. -/
theorem symm_mem_extremePoints_and_neg_convergentSeqSphere
    {F : Metric.sphere (0 : SequenceSpace.ConvergentSeq ℝ) 1 →
      Metric.sphere (0 : SequenceSpace.ConvergentSeq ℝ) 1}
    (hbij : Function.Bijective F) (hne : ∀ x y, dist (F x) (F y) ≤ dist x y)
    {x : Metric.sphere (0 : SequenceSpace.ConvergentSeq ℝ) 1}
    (hx : x.1 ∈ (Metric.closedBall (0 : SequenceSpace.ConvergentSeq ℝ) 1).extremePoints ℝ) :
    ((Equiv.ofBijective F hbij).symm x).1 ∈
        (Metric.closedBall (0 : SequenceSpace.ConvergentSeq ℝ) 1).extremePoints ℝ ∧
      (Equiv.ofBijective F hbij).symm (-x) = -(Equiv.ofBijective F hbij).symm x :=
  sub_symm_mem_extremePoints_and_neg isPiecewiseSeqSubspace_convergentSeq hbij hne hx

end ConcreteSpaces

end Papers.arxiv_2605_06622
