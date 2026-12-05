module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hailiang Liu, Laura Zinnel,
   "A Primal-Dual Level Set Method for Computing Geodesic Distances",
   arXiv:2601.23244 (v1), https://arxiv.org/abs/2601.23244.
   Original paper copyright (c) 2026 Hailiang Liu, Laura Zinnel, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2601_23244.Defs
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
public import TauCeti.Analysis.PDE.HeatKernel.CauchyPotential
public import TauCeti.Analysis.PDE.HeatKernel.DuhamelPotential.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Analytical Helpers for Local Classical PDHG PDE Existence

Odd $2$-periodic reflection, $1$-dimensional Laplacian identification $\Delta f = f''$, symmetry
preservation by the Cauchy and Duhamel heat potentials, and joint continuity/Lipschitz estimates
supporting `Papers.arxiv_2601_23244.pdhgPde_exists_local_classical`.
-/

public section

namespace Papers.arxiv_2601_23244

open EuclideanGeometry Filter MeasureTheory Set TauCeti
open scoped Convolution InnerProductSpace Laplacian NNReal RealInnerProductSpace Topology

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### 1. One-dimensional Laplacian and odd 2-periodic reflection -/

/-- On $\mathbb{R}$, the Euclidean Laplacian of a $C^2$ curve equals its second iterated
derivative. -/
theorem laplacian_eq_deriv_deriv {f : ℝ → ℝ³} (hf : ContDiff ℝ 2 f) (x : ℝ) :
    Δ f x = deriv (deriv f) x := by
  let v := stdOrthonormalBasis ℝ ℝ
  have hf1 : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (m := 1) (by norm_num)
  rw [laplacian_eq_sum_fderiv_fderiv_apply v (hf1.contDiffAt.differentiableAt one_ne_zero)]
  have hterm : ∀ i : Fin (Module.finrank ℝ ℝ),
      fderiv ℝ (fun y ↦ fderiv ℝ f y (v i)) x (v i) = deriv (deriv f) x := by
    intro i
    have hvi_norm : ‖v i‖ = 1 := v.orthonormal.1 i
    have hvi_sq : (v i) ^ 2 = 1 := by
      have habs : |v i| = 1 := by rwa [Real.norm_eq_abs] at hvi_norm
      nlinarith [sq_abs (v i)]
    have heq : (fun y ↦ fderiv ℝ f y (v i)) = fun y ↦ (v i) • deriv f y := by
      funext y
      have hlin : fderiv ℝ f y (v i) = fderiv ℝ f y ((v i) • (1 : ℝ)) := by simp
      rw [hlin, map_smul, fderiv_apply_one_eq_deriv]
    rw [heq]
    have hd : DifferentiableAt ℝ (deriv f) x :=
      ((ContinuousLinearMap.apply ℝ ℝ³ (1 : ℝ)).contDiff.comp hf1).contDiffAt.differentiableAt
        one_ne_zero
    have hfd : fderiv ℝ (fun y ↦ (v i) • deriv f y) x = (v i) • fderiv ℝ (deriv f) x :=
      (hd.hasFDerivAt.const_smul (v i)).fderiv
    rw [hfd, smul_apply]
    have hvi_mul : v i * v i = 1 := by simpa [sq] using hvi_sq
    have hlin2 : fderiv ℝ (deriv f) x (v i) = fderiv ℝ (deriv f) x ((v i) • (1 : ℝ)) := by simp
    rw [hlin2, map_smul, fderiv_apply_one_eq_deriv, smul_smul, hvi_mul, one_smul]
  simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, Module.finrank_self,
    one_smul]

/-- Odd $2$-periodic extension of a function defined on $[0, 1]$ to all of $\mathbb{R}$. -/
noncomputable def oddTwoPeriodic {F : Type*} [NormedAddCommGroup F]
    (f : ℝ → F) (t : ℝ) : F :=
  let r := t - 2 * (⌊t / 2⌋ : ℝ)
  if r ≤ 1 then f r else -f (2 - r)

/-- Odd $2$-periodic extension agrees with the original function on $[0, 1]$. -/
lemma oddTwoPeriodic_eq_of_mem_Icc {F : Type*} [NormedAddCommGroup F]
    (f : ℝ → F) {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    oddTwoPeriodic f t = f t := by
  have hfl : ⌊t / 2⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
  simp [oddTwoPeriodic, hfl, ht.2]

/-- Odd $2$-periodic extension is $2$-periodic. -/
lemma oddTwoPeriodic_add_two {F : Type*} [NormedAddCommGroup F]
    (f : ℝ → F) (t : ℝ) :
    oddTwoPeriodic f (t + 2) = oddTwoPeriodic f t := by
  have hdiv : (t + 2) / 2 = t / 2 + 1 := by ring
  have hfl : ⌊(t + 2) / 2⌋ = ⌊t / 2⌋ + 1 := by rw [hdiv, Int.floor_add_one]
  have hr : (t + 2) - 2 * (⌊(t + 2) / 2⌋ : ℝ) = t - 2 * (⌊t / 2⌋ : ℝ) := by
    rw [hfl]; push_cast; ring
  simp only [oddTwoPeriodic, hr]

/-- Odd $2$-periodic extension is linear under pointwise subtraction. -/
lemma oddTwoPeriodic_sub {F : Type*} [NormedAddCommGroup F]
    (f g : ℝ → F) (t : ℝ) :
    oddTwoPeriodic f t - oddTwoPeriodic g t = oddTwoPeriodic (fun x ↦ f x - g x) t := by
  set r : ℝ := t - 2 * (⌊t / 2⌋ : ℝ)
  simp only [oddTwoPeriodic, show t - 2 * (⌊t / 2⌋ : ℝ) = r from rfl]
  split_ifs <;> module

private lemma oddTwoPeriodic_add_two_mul_int {F : Type*} [NormedAddCommGroup F]
    (f : ℝ → F) (t : ℝ) (k : ℤ) :
    oddTwoPeriodic f (t + 2 * (k : ℝ)) = oddTwoPeriodic f t := by
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih =>
    have h : t + 2 * ((k + 1 : ℤ) : ℝ) = (t + 2 * (k : ℝ)) + 2 := by push_cast; ring
    rw [h, oddTwoPeriodic_add_two]
    push_cast at ih ⊢
    exact ih
  | pred k ih =>
    have h : (t + 2 * ((-k - 1 : ℤ) : ℝ)) + 2 = t + 2 * ((-k : ℤ) : ℝ) := by push_cast; ring
    rw [← oddTwoPeriodic_add_two, h]
    push_cast at ih ⊢
    exact ih

/-- Odd $2$-periodic extension of a function vanishing at $0$ and $1$ is odd. -/
lemma oddTwoPeriodic_neg {F : Type*} [NormedAddCommGroup F]
    {f : ℝ → F} (hf0 : f 0 = 0) (hf1 : f 1 = 0) (t : ℝ) :
    oddTwoPeriodic f (-t) = -oddTwoPeriodic f t := by
  set k : ℤ := ⌊t / 2⌋
  set r : ℝ := t - 2 * (k : ℝ)
  have hr0 : 0 ≤ r := by have := Int.floor_le (t / 2); linarith
  have hr2 : r < 2 := by have := Int.lt_floor_add_one (t / 2); linarith
  rcases eq_or_lt_of_le hr0 with hr_eq0 | hr_pos
  · have ht : t = 2 * (k : ℝ) := by linarith
    have hfl_neg : ⌊(-t) / 2⌋ = -k := by
      rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
    have hr_neg : (-t) - 2 * (⌊(-t) / 2⌋ : ℝ) = 0 := by rw [hfl_neg]; push_cast; linarith
    simp only [oddTwoPeriodic, show t - 2 * (⌊t / 2⌋ : ℝ) = r from rfl, ← hr_eq0,
      ↓reduceIte, hr_neg, zero_le_one, hf0, neg_zero]
  · have hfl_neg : ⌊(-t) / 2⌋ = -k - 1 := by
      rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
    have hr_neg : (-t) - 2 * (⌊(-t) / 2⌋ : ℝ) = 2 - r := by
      rw [hfl_neg]; push_cast; linarith
    rcases lt_trichotomy r 1 with hr_lt1 | hr_eq1 | hr_gt1
    · have hnot : ¬ (2 - r ≤ 1) := by linarith
      simp only [oddTwoPeriodic, show t - 2 * (⌊t / 2⌋ : ℝ) = r from rfl, hr_lt1.le, ↓reduceIte,
        hr_neg, hnot, sub_sub_cancel]
    · simp only [oddTwoPeriodic, show t - 2 * (⌊t / 2⌋ : ℝ) = r from rfl, hr_eq1, le_refl,
        ↓reduceIte, hr_neg, show (2 : ℝ) - 1 = 1 by norm_num, hf1, neg_zero]
    · have hle : 2 - r ≤ 1 := by linarith
      have hnot : ¬ (r ≤ 1) := by linarith
      simp only [oddTwoPeriodic, show t - 2 * (⌊t / 2⌋ : ℝ) = r from rfl, hnot, ↓reduceIte,
        hr_neg, hle, neg_neg]

private lemma oddTwoPeriodic_eq_shift_even {F : Type*} [NormedAddCommGroup F]
    (f : ℝ → F) (k : ℤ) {x : ℝ} (hx : x ∈ Set.Icc (2 * (k : ℝ)) (2 * (k : ℝ) + 1)) :
    oddTwoPeriodic f x = f (x - 2 * (k : ℝ)) := by
  have heq : x = (x - 2 * (k : ℝ)) + 2 * (k : ℝ) := by ring
  conv_lhs => rw [heq]
  rw [oddTwoPeriodic_add_two_mul_int,
    oddTwoPeriodic_eq_of_mem_Icc f ⟨by linarith [hx.1], by linarith [hx.2]⟩]

private lemma oddTwoPeriodic_eq_neg_shift_odd {F : Type*} [NormedAddCommGroup F]
    {f : ℝ → F} (hf0 : f 0 = 0) (hf1 : f 1 = 0) (k : ℤ) {x : ℝ}
    (hx : x ∈ Set.Icc (2 * (k : ℝ) + 1) (2 * (k : ℝ) + 2)) :
    oddTwoPeriodic f x = -f (2 * (k : ℝ) + 2 - x) := by
  have heq : x = -(2 * (k : ℝ) + 2 - x) + 2 * ((k + 1 : ℤ) : ℝ) := by push_cast; ring
  conv_lhs => rw [heq]
  rw [oddTwoPeriodic_add_two_mul_int, oddTwoPeriodic_neg hf0 hf1,
    oddTwoPeriodic_eq_of_mem_Icc f ⟨by linarith [hx.2], by linarith [hx.1]⟩]

/-- Uniform bound on $[0, 1]$ extends to the odd $2$-periodic reflection on $\mathbb{R}$. -/
lemma norm_oddTwoPeriodic_le {F : Type*} [NormedAddCommGroup F]
    {f : ℝ → F} {M : ℝ} (hM : ∀ x ∈ Set.Icc (0 : ℝ) 1, ‖f x‖ ≤ M) (t : ℝ) :
    ‖oddTwoPeriodic f t‖ ≤ M := by
  set k : ℤ := ⌊t / 2⌋
  set r : ℝ := t - 2 * (k : ℝ)
  have hr0 : 0 ≤ r := by have := Int.floor_le (t / 2); linarith
  have hr2 : r < 2 := by have := Int.lt_floor_add_one (t / 2); linarith
  simp only [oddTwoPeriodic, show t - 2 * (⌊t / 2⌋ : ℝ) = r from rfl]
  split_ifs with hr1
  · exact hM r ⟨hr0, hr1⟩
  · rw [norm_neg]; exact hM (2 - r) ⟨by linarith, by linarith⟩

private lemma continuousOn_oddTwoPeriodic_unit {X F : Type*} [TopologicalSpace X]
    [NormedAddCommGroup F] {G : X → ℝ → F}
    (hG : Continuous (Function.uncurry G))
    (hG0 : ∀ p, G p 0 = 0) (hG1 : ∀ p, G p 1 = 0) (n : ℤ) :
    ContinuousOn (fun z : X × ℝ ↦ oddTwoPeriodic (G z.1) z.2)
      (Set.univ ×ˢ Set.Icc (n : ℝ) ((n : ℝ) + 1)) := by
  rcases Int.even_or_odd n with ⟨m, hm⟩ | ⟨m, hm⟩
  · have hn : (n : ℝ) = 2 * (m : ℝ) := by
      have hcast := congrArg (Int.cast (R := ℝ)) hm; push_cast at hcast; linarith
    have heq : Set.EqOn (fun z : X × ℝ ↦ oddTwoPeriodic (G z.1) z.2)
        (fun z : X × ℝ ↦ G z.1 (z.2 - 2 * (m : ℝ)))
        (Set.univ ×ˢ Set.Icc (n : ℝ) ((n : ℝ) + 1)) := by
      rintro ⟨q, x⟩ ⟨_, hx⟩
      rw [hn] at hx
      exact oddTwoPeriodic_eq_shift_even (G q) m hx
    exact (hG.comp (continuous_fst.prodMk
      (continuous_snd.sub continuous_const))).continuousOn.congr heq
  · have hn : (n : ℝ) = 2 * (m : ℝ) + 1 := by
      have hcast := congrArg (Int.cast (R := ℝ)) hm; push_cast at hcast; linarith
    have heq : Set.EqOn (fun z : X × ℝ ↦ oddTwoPeriodic (G z.1) z.2)
        (fun z : X × ℝ ↦ -G z.1 (2 * (m : ℝ) + 2 - z.2))
        (Set.univ ×ˢ Set.Icc (n : ℝ) ((n : ℝ) + 1)) := by
      rintro ⟨q, x⟩ ⟨_, hx⟩
      rw [hn] at hx
      exact oddTwoPeriodic_eq_neg_shift_odd (hG0 q) (hG1 q) m ⟨hx.1, by linarith [hx.2]⟩
    exact (hG.comp (continuous_fst.prodMk
      (continuous_const.sub continuous_snd))).neg.continuousOn.congr heq

/-- Joint continuity of parameter-dependent odd $2$-periodic extensions vanishing at $0, 1$. -/
lemma continuous_oddTwoPeriodic_param {X F : Type*} [TopologicalSpace X]
    [NormedAddCommGroup F] {G : X → ℝ → F}
    (hG : Continuous (Function.uncurry G))
    (hG0 : ∀ p, G p 0 = 0) (hG1 : ∀ p, G p 1 = 0) :
    Continuous fun z : X × ℝ ↦ oddTwoPeriodic (G z.1) z.2 := by
  rw [continuous_iff_continuousAt]
  rintro ⟨p, t⟩
  set k : ℤ := ⌊t⌋
  have h1 := continuousOn_oddTwoPeriodic_unit hG hG0 hG1 k
  have h2 : ContinuousOn (fun z : X × ℝ ↦ oddTwoPeriodic (G z.1) z.2)
      (Set.univ ×ˢ Set.Icc ((k : ℝ) - 1) (k : ℝ)) := by
    simpa [Int.cast_sub, Int.cast_one] using continuousOn_oddTwoPeriodic_unit hG hG0 hG1 (k - 1)
  have hunion := h1.union_of_isClosed h2 (isClosed_univ.prod isClosed_Icc)
    (isClosed_univ.prod isClosed_Icc)
  have hnhds : (Set.univ ×ˢ Set.Icc (k : ℝ) ((k : ℝ) + 1) ∪
      Set.univ ×ˢ Set.Icc ((k : ℝ) - 1) (k : ℝ)) ∈ 𝓝 (p, t) := by
    have hmem : Set.Ioo ((k : ℝ) - 1) ((k : ℝ) + 1) ∈ 𝓝 t :=
      mem_nhds_iff.mpr ⟨Set.Ioo ((k : ℝ) - 1) ((k : ℝ) + 1), Subset.rfl, isOpen_Ioo,
        ⟨by linarith [Int.floor_le t], Int.lt_floor_add_one t⟩⟩
    have huniv : (Set.univ : Set X) ∈ 𝓝 p := Filter.univ_mem
    rw [nhds_prod_eq]
    refine Filter.mem_of_superset (Filter.prod_mem_prod huniv hmem) ?_
    rintro ⟨q, x⟩ ⟨_, hx1, hx2⟩
    rcases le_total (k : ℝ) x with hkx | hxk
    · exact Or.inl ⟨trivial, hkx, hx2.le⟩
    · exact Or.inr ⟨trivial, hx1.le, hxk⟩
  exact hunion.continuousAt hnhds

private lemma lipschitzWith_of_unit_Icc {F : Type*} [NormedAddCommGroup F]
    {L : ℝ≥0} {g : ℝ → F}
    (hunit : ∀ m : ℤ, LipschitzOnWith L g (Set.Icc (m : ℝ) (m + 1))) :
    LipschitzWith L g := by
  rw [lipschitzWith_iff_norm_sub_le]
  suffices hle : ∀ x y : ℝ, x ≤ y → ‖g y - g x‖ ≤ L * (y - x) by
    intro x y
    rcases le_total x y with hxy | hyx
    · rw [norm_sub_rev, Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hxy)]
      exact hle x y hxy
    · rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hyx)]
      exact hle y x hyx
  intro x y hxy
  set m : ℤ := ⌊x⌋
  have hm : (m : ℝ) ≤ x := Int.floor_le x
  have hxm1 : x < (m : ℝ) + 1 := Int.lt_floor_add_one x
  obtain ⟨d, hd⟩ := Int.exists_add_of_le (Int.floor_mono hxy)
  have hy_bound : y ≤ (m : ℝ) + (d : ℝ) + 1 := by
    have : y < (⌊y⌋ : ℝ) + 1 := Int.lt_floor_add_one y
    rw [hd] at this; push_cast at this; linarith
  have h_ind : ∀ (d : ℕ) (y : ℝ), x ≤ y → y ≤ (m : ℝ) + (d : ℝ) + 1 →
      ‖g y - g x‖ ≤ L * (y - x) := by
    intro d
    induction d with
    | zero =>
      intro y hxy hyb
      simp only [Nat.cast_zero, add_zero] at hyb
      have hlip := (hunit m).norm_sub_le ⟨hm.trans hxy, hyb⟩ ⟨hm, hxm1.le⟩
      rwa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hxy)] at hlip
    | succ d ih =>
      intro y hxy hyb
      set z : ℝ := (m : ℝ) + (d : ℝ) + 1
      have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
      rcases le_or_gt y z with hyz | hzy
      · exact ih y hxy hyz
      · have hxz : x ≤ z := by dsimp only [z]; linarith
        have hz_eq : ((m + (d : ℤ) + 1 : ℤ) : ℝ) = z := by push_cast; rfl
        have hy_mem : y ∈ Set.Icc (((m + (d : ℤ) + 1 : ℤ) : ℝ))
            (((m + (d : ℤ) + 1 : ℤ) : ℝ) + 1) := by
          rw [hz_eq]; refine ⟨hzy.le, ?_⟩; push_cast at hyb; dsimp only [z]; linarith
        have hz_mem : z ∈ Set.Icc (((m + (d : ℤ) + 1 : ℤ) : ℝ))
            (((m + (d : ℤ) + 1 : ℤ) : ℝ) + 1) := by
          rw [hz_eq]; exact ⟨le_rfl, by linarith⟩
        have h1 : ‖g y - g z‖ ≤ (L : ℝ) * (y - z) := by
          have hraw := (hunit (m + (d : ℤ) + 1)).norm_sub_le hy_mem hz_mem
          rwa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hzy.le)] at hraw
        have h2 := ih z hxz le_rfl
        calc ‖g y - g x‖ = ‖(g y - g z) + (g z - g x)‖ := by rw [sub_add_sub_cancel]
          _ ≤ ‖g y - g z‖ + ‖g z - g x‖ := norm_add_le _ _
          _ ≤ (L : ℝ) * (y - z) + (L : ℝ) * (z - x) := add_le_add h1 h2
          _ = (L : ℝ) * (y - x) := by ring
  exact h_ind d y hxy hy_bound

/-- Global Lipschitz bound for odd $2$-periodic extensions of Lipschitz functions vanishing at
$0, 1$. -/
lemma lipschitzWith_oddTwoPeriodic {F : Type*} [NormedAddCommGroup F]
    {L : ℝ≥0} {f : ℝ → F} (hf : LipschitzOnWith L f (Set.Icc 0 1))
    (hf0 : f 0 = 0) (hf1 : f 1 = 0) :
    LipschitzWith L (oddTwoPeriodic f) := by
  refine lipschitzWith_of_unit_Icc fun m ↦ ?_
  rw [lipschitzOnWith_iff_norm_sub_le]
  intro x hx y hy
  rcases Int.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · push_cast at hx hy
    have hx' : x ∈ Set.Icc (2 * (k : ℝ)) (2 * (k : ℝ) + 1) :=
      ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hy' : y ∈ Set.Icc (2 * (k : ℝ)) (2 * (k : ℝ) + 1) :=
      ⟨by linarith [hy.1], by linarith [hy.2]⟩
    rw [oddTwoPeriodic_eq_shift_even f k hx', oddTwoPeriodic_eq_shift_even f k hy']
    have h : ‖f (x - 2 * (k : ℝ)) - f (y - 2 * (k : ℝ))‖ ≤
        L * ‖(x - 2 * (k : ℝ)) - (y - 2 * (k : ℝ))‖ :=
      hf.norm_sub_le ⟨by linarith [hx'.1], by linarith [hx'.2]⟩
        ⟨by linarith [hy'.1], by linarith [hy'.2]⟩
    rwa [show ‖(x - 2 * (k : ℝ)) - (y - 2 * (k : ℝ))‖ = ‖x - y‖ by ring_nf] at h
  · push_cast at hx hy
    have hx' : x ∈ Set.Icc (2 * (k : ℝ) + 1) (2 * (k : ℝ) + 2) :=
      ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hy' : y ∈ Set.Icc (2 * (k : ℝ) + 1) (2 * (k : ℝ) + 2) :=
      ⟨by linarith [hy.1], by linarith [hy.2]⟩
    rw [oddTwoPeriodic_eq_neg_shift_odd hf0 hf1 k hx',
      oddTwoPeriodic_eq_neg_shift_odd hf0 hf1 k hy', neg_sub_neg]
    have h : ‖f (2 * (k : ℝ) + 2 - y) - f (2 * (k : ℝ) + 2 - x)‖ ≤
        L * ‖(2 * (k : ℝ) + 2 - y) - (2 * (k : ℝ) + 2 - x)‖ :=
      hf.norm_sub_le ⟨by linarith [hy'.2], by linarith [hy'.1]⟩
        ⟨by linarith [hx'.2], by linarith [hx'.1]⟩
    rwa [show ‖(2 * (k : ℝ) + 2 - y) - (2 * (k : ℝ) + 2 - x)‖ = ‖x - y‖ by ring_nf] at h

private lemma hasDerivAt_of_Icc_glue {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g f₁ f₂ : ℝ → F} {x₀ : ℝ} {v : F}
    (hf₁ : HasDerivWithinAt f₁ v (Set.Ici x₀) x₀)
    (hf₂ : HasDerivWithinAt f₂ v (Set.Iic x₀) x₀)
    (hg₁ : ∀ x ∈ Set.Ico x₀ (x₀ + 1), g x = f₁ x)
    (hg₂ : ∀ x ∈ Set.Ioc (x₀ - 1) x₀, g x = f₂ x) :
    HasDerivAt g v x₀ := by
  have h1 : HasDerivWithinAt g v (Set.Ico x₀ (x₀ + 1)) x₀ :=
    (hf₁.mono Set.Ico_subset_Ici_self).congr hg₁ (hg₁ x₀ ⟨le_rfl, by linarith⟩)
  have h2 : HasDerivWithinAt g v (Set.Ioc (x₀ - 1) x₀) x₀ :=
    (hf₂.mono Set.Ioc_subset_Iic_self).congr hg₂ (hg₂ x₀ ⟨by linarith, le_rfl⟩)
  have hu : HasDerivWithinAt g v (Set.Ioc (x₀ - 1) x₀ ∪ Set.Ico x₀ (x₀ + 1)) x₀ := h2.union h1
  have hsub : Set.Ioo (x₀ - 1) (x₀ + 1) ⊆ Set.Ioc (x₀ - 1) x₀ ∪ Set.Ico x₀ (x₀ + 1) := by
    intro x hx
    rcases le_or_gt x x₀ with hle | hgt
    · exact Or.inl ⟨hx.1, hle⟩
    · exact Or.inr ⟨hgt.le, hx.2⟩
  exact (hu.mono hsub).hasDerivAt (Ioo_mem_nhds (by linarith) (by linarith))

private lemma hasDerivAt_piecewise_Ioo {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {h fL fM fR dL dM dR : ℝ → F}
    (hfL : ∀ x ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt fL (dL x) (Set.Icc 0 1) x)
    (hfM : ∀ x ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt fM (dM x) (Set.Icc 0 1) x)
    (hfR : ∀ x ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt fR (dR x) (Set.Icc 0 1) x)
    (hhL : ∀ x ∈ Set.Ioc (-1 : ℝ) 0, h x = fL (-x))
    (hhM : ∀ x ∈ Set.Icc (0 : ℝ) 1, h x = fM x)
    (hhR : ∀ x ∈ Set.Ico (1 : ℝ) 2, h x = fR (2 - x))
    (hmatch0 : -dL 0 = dM 0) (hmatch1 : -dR 1 = dM 1) :
    ∀ x ∈ Set.Ioo (-1 : ℝ) 2, HasDerivAt h
      (if x ≤ 0 then -dL (-x) else if x ≤ 1 then dM x else -dR (2 - x)) x := by
  have hIoc_nhds : Set.Ioc (-1 : ℝ) 0 ∈ 𝓝[≤] (0 : ℝ) :=
    mem_nhdsWithin.mpr ⟨Set.Ioo (-1) 1, isOpen_Ioo, ⟨by norm_num, by norm_num⟩,
      fun y hy ↦ ⟨hy.1.1, hy.2⟩⟩
  have hIco_nhds : Set.Ico (1 : ℝ) 2 ∈ 𝓝[≥] (1 : ℝ) :=
    mem_nhdsWithin.mpr ⟨Set.Ioo 0 2, isOpen_Ioo, ⟨by norm_num, by norm_num⟩,
      fun y hy ↦ ⟨hy.2, hy.1.2⟩⟩
  intro x hx
  rcases lt_trichotomy x 0 with hx0 | rfl | hx0
  · have hev : h =ᶠ[𝓝 x] fun y ↦ fL (-y) := by
      filter_upwards [Ioo_mem_nhds hx.1 hx0] with y hy using hhL y ⟨hy.1, hy.2.le⟩
    have hat : HasDerivAt fL (dL (-x)) (-x) :=
      (hfL (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩).hasDerivAt
        (Icc_mem_nhds (by linarith [hx.2]) (by linarith [hx.1]))
    have hcomp : HasDerivAt (fun y ↦ fL (-y)) (-dL (-x)) x :=
      (hat.scomp x (hasDerivAt_neg x)).congr_deriv (by simp)
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hx0.le h)]
    exact hcomp.congr_of_eventuallyEq hev
  · simp only [le_refl, ↓reduceIte, neg_zero, hmatch0]
    have hmap : MapsTo (fun y : ℝ ↦ -y) (Set.Ioc (-1 : ℝ) 0) (Set.Icc 0 1) :=
      fun y hy ↦ ⟨by linarith [hy.2], by linarith [hy.1]⟩
    have hd_neg0 : HasDerivWithinAt fL (dL (-0)) (Set.Icc 0 1) (-0) := by
      simpa using hfL 0 ⟨le_rfl, zero_le_one⟩
    have hd_loc : HasDerivWithinAt (fun y ↦ fL (-y)) (dM 0) (Set.Ioc (-1 : ℝ) 0) 0 :=
      (hd_neg0.scomp 0 (hasDerivAt_neg (0 : ℝ)).hasDerivWithinAt hmap).congr_deriv
        (by simp [hmatch0])
    refine hasDerivAt_of_Icc_glue (f₁ := fM) (f₂ := fun y ↦ fL (-y))
      ((hfM 0 ⟨le_rfl, zero_le_one⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE zero_lt_one))
      (hd_loc.mono_of_mem_nhdsWithin hIoc_nhds)
      (fun y hy ↦ hhM y ⟨hy.1, by linarith [hy.2]⟩)
      (fun y hy ↦ hhL y ⟨by linarith [hy.1], hy.2⟩)
  · rcases lt_trichotomy x 1 with hx1 | rfl | hx1
    · have hev : h =ᶠ[𝓝 x] fM := by
        filter_upwards [Ioo_mem_nhds hx0 hx1] with y hy using hhM y ⟨hy.1.le, hy.2.le⟩
      have hat : HasDerivAt fM (dM x) x :=
        (hfM x ⟨hx0.le, hx1.le⟩).hasDerivAt (Icc_mem_nhds hx0 hx1)
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hx0)),
        ite_eq_left_iff.mpr (fun h ↦ absurd hx1.le h)]
      exact hat.congr_of_eventuallyEq hev
    · simp only [show ¬ ((1 : ℝ) ≤ 0) by norm_num, le_refl, ↓reduceIte]
      have hmap : MapsTo (fun y : ℝ ↦ 2 - y) (Set.Ico (1 : ℝ) 2) (Set.Icc 0 1) :=
        fun y hy ↦ ⟨by linarith [hy.2], by linarith [hy.1]⟩
      have hd_2m1 : HasDerivWithinAt fR (dR (2 - 1)) (Set.Icc 0 1) (2 - 1) := by
        norm_num; exact hfR 1 ⟨zero_le_one, le_rfl⟩
      have hsub : HasDerivAt (fun y : ℝ ↦ 2 - y) (-1) 1 := by
        simpa using (hasDerivAt_id (1 : ℝ)).const_sub 2
      have hd_loc : HasDerivWithinAt (fun y ↦ fR (2 - y)) (dM 1) (Set.Ico (1 : ℝ) 2) 1 :=
        (hd_2m1.scomp 1 hsub.hasDerivWithinAt hmap).congr_deriv (by norm_num [hmatch1])
      refine hasDerivAt_of_Icc_glue (f₁ := fun y ↦ fR (2 - y)) (f₂ := fM)
        (hd_loc.mono_of_mem_nhdsWithin hIco_nhds)
        ((hfM 1 ⟨zero_le_one, le_rfl⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsLE zero_lt_one))
        (fun y hy ↦ hhR y ⟨hy.1, by linarith [hy.2]⟩)
        (fun y hy ↦ hhM y ⟨by linarith [hy.1], hy.2⟩)
    · have hev : h =ᶠ[𝓝 x] fun y ↦ fR (2 - y) := by
        filter_upwards [Ioo_mem_nhds hx1 hx.2] with y hy using hhR y ⟨hy.1.le, hy.2⟩
      have hat : HasDerivAt fR (dR (2 - x)) (2 - x) :=
        (hfR (2 - x) ⟨by linarith [hx.2], by linarith [hx1]⟩).hasDerivAt
          (Icc_mem_nhds (by linarith [hx.2]) (by linarith [hx1]))
      have hsub : HasDerivAt (fun y : ℝ ↦ 2 - y) (-1) x := by
        simpa using (hasDerivAt_id x).const_sub 2
      have hcomp : HasDerivAt (fun y ↦ fR (2 - y)) (-dR (2 - x)) x :=
        (hat.scomp x hsub).congr_deriv (by simp)
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hx0)),
        ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hx1))]
      exact hcomp.congr_of_eventuallyEq hev

/-- Odd $2$-periodic reflection preserves $C^2$ regularity when values and accelerations vanish at
$t = 0, 1$. -/
theorem contDiff_oddTwoPeriodic_curve {w₀ : ℝ → ℝ³}
    (hw₀ : ContDiffOn ℝ 2 w₀ (Set.Icc 0 1)) (hw₀_0 : w₀ 0 = 0) (hw₀_1 : w₀ 1 = 0)
    (hacc0 : curveAccel w₀ 0 = 0) (hacc1 : curveAccel w₀ 1 = 0) :
    ContDiff ℝ 2 (oddTwoPeriodic w₀) := by
  set g : ℝ → ℝ³ := oddTwoPeriodic w₀
  set v : ℝ → ℝ³ := curveVel w₀
  set a : ℝ → ℝ³ := curveAccel w₀
  have hv_C1 : ContDiffOn ℝ 1 v (Set.Icc 0 1) := contDiffOn_curveVel hw₀
  have ha_cont : ContinuousOn a (Set.Icc 0 1) := continuousOn_curveAccel hw₀
  have hw_hd : ∀ x ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt w₀ (v x) (Set.Icc 0 1) x :=
    fun x hx ↦ ((hw₀ x hx).differentiableWithinAt (by norm_num)).hasDerivWithinAt
  have hv_hd : ∀ x ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt v (a x) (Set.Icc 0 1) x :=
    fun x hx ↦ ((hv_C1 x hx).differentiableWithinAt one_ne_zero).hasDerivWithinAt
  let g' : ℝ → ℝ³ := fun x ↦
    if x ≤ 0 then v (-x) else if x ≤ 1 then v x else v (2 - x)
  let g'' : ℝ → ℝ³ := fun x ↦
    if x ≤ 0 then -a (-x) else if x ≤ 1 then a x else -a (2 - x)
  have hg'_deriv : ∀ x ∈ Set.Ioo (-1 : ℝ) 2, HasDerivAt g (g' x) x := by
    have h := hasDerivAt_piecewise_Ioo (h := g) (fL := fun y ↦ -w₀ y) (fM := w₀)
      (fR := fun y ↦ -w₀ y) (dL := fun y ↦ -v y) (dM := v) (dR := fun y ↦ -v y)
      (fun x hx ↦ (hw_hd x hx).neg) hw_hd (fun x hx ↦ (hw_hd x hx).neg)
      (fun y hy ↦ by
        rw [show g y = oddTwoPeriodic w₀ y from rfl,
          oddTwoPeriodic_eq_neg_shift_odd hw₀_0 hw₀_1 (-1)
            ⟨by push_cast; linarith [hy.1], by push_cast; linarith [hy.2]⟩]
        congr 1; norm_num)
      (fun y hy ↦ oddTwoPeriodic_eq_of_mem_Icc w₀ hy)
      (fun y hy ↦ by
        rw [show g y = oddTwoPeriodic w₀ y from rfl,
          oddTwoPeriodic_eq_neg_shift_odd hw₀_0 hw₀_1 0
            ⟨by push_cast; linarith [hy.1], by push_cast; linarith [hy.2]⟩]
        congr 1; norm_num)
      (by simp) (by simp)
    simpa only [g', neg_neg] using h
  have hg''_deriv : ∀ x ∈ Set.Ioo (-1 : ℝ) 2, HasDerivAt g' (g'' x) x :=
    hasDerivAt_piecewise_Ioo (h := g') (fL := v) (fM := v) (fR := v)
      (dL := a) (dM := a) (dR := a) hv_hd hv_hd hv_hd
      (fun y hy ↦ by simp [g', hy.2])
      (fun y hy ↦ by
        rcases eq_or_lt_of_le hy.1 with rfl | hy0
        · simp [g']
        · simp [g', not_le.mpr hy0, hy.2])
      (fun y hy ↦ by
        rcases eq_or_lt_of_le hy.1 with rfl | hy1
        · norm_num [g']
        · simp [g', not_le.mpr (by linarith : (0 : ℝ) < y), not_le.mpr hy1])
      (by simp [a, hacc0]) (by simp [a, hacc1])
  have hg''_cont : ContinuousOn g'' (Set.Ioo (-1 : ℝ) 2) := by
    have c1 : ContinuousOn g'' (Set.Icc (-1 : ℝ) 0) :=
      (ha_cont.comp continuous_neg.continuousOn
        (fun y hy ↦ ⟨by linarith [hy.2], by linarith [hy.1]⟩)).neg.congr
        (fun y hy ↦ by simp [g'', hy.2])
    have c2 : ContinuousOn g'' (Set.Icc (0 : ℝ) 1) :=
      ha_cont.congr (fun y hy ↦ by
        rcases eq_or_lt_of_le hy.1 with rfl | hy0
        · simp [g'', a, hacc0]
        · simp [g'', not_le.mpr hy0, hy.2])
    have c3 : ContinuousOn g'' (Set.Icc (1 : ℝ) 2) :=
      (ha_cont.comp (continuous_const.sub continuous_id).continuousOn
        (fun y hy ↦ by
          change 0 ≤ 2 - y ∧ 2 - y ≤ 1
          exact ⟨by linarith [hy.2], by linarith [hy.1]⟩)).neg.congr
        (fun y hy ↦ by
          rcases eq_or_lt_of_le hy.1 with rfl | hy1
          · norm_num [g'', a, hacc1]
          · simp [g'', not_le.mpr (by linarith [hy.1] : (0 : ℝ) < y), not_le.mpr hy1])
    refine ((c1.union_of_isClosed c2 isClosed_Icc isClosed_Icc).union_of_isClosed
      c3 (isClosed_Icc.union isClosed_Icc) isClosed_Icc).mono ?_
    intro x hx
    rcases le_total x 0 with hx0 | hx0
    · exact Or.inl (Or.inl ⟨hx.1.le, hx0⟩)
    · rcases le_total x 1 with hx1 | hx1
      · exact Or.inl (Or.inr ⟨hx0, hx1⟩)
      · exact Or.inr ⟨hx1, hx.2.le⟩
  have hg'_C1 : ContDiffOn ℝ 1 g' (Set.Ioo (-1 : ℝ) 2) := by
    rw [show (1 : WithTop ℕ∞) = (0 : ℕ) + 1 from rfl,
      contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
    refine ⟨fun x hx ↦ (hg''_deriv x hx).differentiableAt.differentiableWithinAt,
      fun h ↦ absurd h (by simp), ?_⟩
    rw [show ((0 : ℕ) : WithTop ℕ∞) = 0 from rfl, contDiffOn_zero]
    exact hg''_cont.congr (fun x hx ↦ (hg''_deriv x hx).deriv)
  have hg_C2 : ContDiffOn ℝ 2 g (Set.Ioo (-1 : ℝ) 2) := by
    rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 from rfl,
      contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
    refine ⟨fun x hx ↦ (hg'_deriv x hx).differentiableAt.differentiableWithinAt,
      fun h ↦ absurd h (by simp), ?_⟩
    exact hg'_C1.congr (fun x hx ↦ (hg'_deriv x hx).deriv)
  rw [contDiff_iff_contDiffAt]
  intro t
  set k : ℤ := ⌊t / 2⌋
  have hshift_mem : t - 2 * (k : ℝ) ∈ Set.Ioo (-1 : ℝ) 2 := by
    have h1 : (k : ℝ) ≤ t / 2 := Int.floor_le (t / 2)
    have h2 : t / 2 < (k : ℝ) + 1 := Int.lt_floor_add_one (t / 2)
    exact ⟨by linarith, by linarith⟩
  have hcat : ContDiffAt ℝ 2 g (t - 2 * (k : ℝ)) :=
    (hg_C2 _ hshift_mem).contDiffAt (Ioo_mem_nhds hshift_mem.1 hshift_mem.2)
  have heq_fun : g = fun x ↦ g (x - 2 * (k : ℝ)) := by
    funext x
    have hx : x = (x - 2 * (k : ℝ)) + 2 * (k : ℝ) := by ring
    conv_lhs => rw [hx]
    exact oddTwoPeriodic_add_two_mul_int w₀ _ k
  rw [heq_fun]
  exact hcat.comp t (contDiff_id.sub contDiff_const).contDiffAt

private lemma exists_mem_Icc_zero_two_of_periodic {F : Type*} (h : ℝ → F)
    (hh : ∀ t, h (t + 2) = h t) (y : ℝ) :
    ∃ r ∈ Set.Icc (0 : ℝ) 2, h y = h r := by
  set k : ℤ := ⌊y / 2⌋
  refine ⟨y - 2 * (k : ℝ), ⟨by have := Int.floor_le (y / 2); linarith,
    by have := Int.lt_floor_add_one (y / 2); linarith⟩, ?_⟩
  have hshift : ∀ m : ℤ, h (y + 2 * (m : ℝ)) = h y := by
    intro m
    induction m using Int.induction_on with
    | zero => simp
    | succ m ih =>
      have h1 : y + 2 * ((m + 1 : ℤ) : ℝ) = (y + 2 * (m : ℝ)) + 2 := by push_cast; ring
      rw [h1, hh]; push_cast at ih ⊢; exact ih
    | pred m ih =>
      have h1 : (y + 2 * ((-m - 1 : ℤ) : ℝ)) + 2 = y + 2 * ((-m : ℤ) : ℝ) := by push_cast; ring
      rw [← hh, h1]; push_cast at ih ⊢; exact ih
  have hy : y - 2 * (k : ℝ) = y + 2 * ((-k : ℤ) : ℝ) := by push_cast; ring
  rw [hy, hshift]

private lemma fderiv_periodic_two {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : ℝ → F} (hg : Differentiable ℝ g) (hper : ∀ t, g (t + 2) = g t) (t : ℝ) :
    fderiv ℝ g (t + 2) = fderiv ℝ g t := by
  have hcomp : fderiv ℝ (fun x ↦ g (x + 2)) t = fderiv ℝ g (t + 2) := by
    simpa [Function.comp_def] using
      ((hg (t + 2)).hasFDerivAt.comp t ((hasFDerivAt_id t).add_const 2)).fderiv
  rw [← hcomp, show (fun x ↦ g (x + 2)) = g from funext hper]

/-- Global uniform bounds on a $2$-periodic $C^2$ curve and its first two Fréchet derivatives. -/
theorem exists_bounds_contDiff_two_periodic {g : ℝ → ℝ³} (hg : ContDiff ℝ 2 g)
    (hper : ∀ t, g (t + 2) = g t) :
    ∃ M₀ M₁ M₂ : ℝ, 0 ≤ M₀ ∧ 0 ≤ M₁ ∧ 0 ≤ M₂ ∧
      (∀ y, ‖g y‖ ≤ M₀) ∧ (∀ y, ‖fderiv ℝ g y‖ ≤ M₁) ∧ (∀ y, ‖fderiv ℝ (fderiv ℝ g) y‖ ≤ M₂) := by
  have hf1 : ContDiff ℝ 1 (fderiv ℝ g) := hg.fderiv_right (m := 1) (by norm_num)
  have hper1 := fderiv_periodic_two (hg.differentiable (by norm_num)) hper
  have hper2 := fderiv_periodic_two (hf1.differentiable one_ne_zero) hper1
  obtain ⟨B₀, hB₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hg.continuous.continuousOn
  obtain ⟨B₁, hB₁⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hg.continuous_fderiv (by norm_num)).continuousOn
  obtain ⟨B₂, hB₂⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2)).exists_bound_of_continuousOn
    (hf1.continuous_fderiv one_ne_zero).continuousOn
  refine ⟨max B₀ 0, max B₁ 0, max B₂ 0, le_max_right _ _, le_max_right _ _, le_max_right _ _,
    fun y ↦ ?_, fun y ↦ ?_, fun y ↦ ?_⟩
  · obtain ⟨r, hr, hy⟩ := exists_mem_Icc_zero_two_of_periodic g hper y
    rw [hy]; exact (hB₀ r hr).trans (le_max_left _ _)
  · obtain ⟨r, hr, hy⟩ := exists_mem_Icc_zero_two_of_periodic (fderiv ℝ g) hper1 y
    rw [hy]; exact (hB₁ r hr).trans (le_max_left _ _)
  · obtain ⟨r, hr, hy⟩ := exists_mem_Icc_zero_two_of_periodic (fderiv ℝ (fderiv ℝ g)) hper2 y
    rw [hy]; exact (hB₂ r hr).trans (le_max_left _ _)

/-- The heat Cauchy potential preserves oddness and $2$-periodicity. -/
theorem heatCauchyPotential_odd_twoPeriodic {g : ℝ → ℝ³} (hodd : ∀ y, g (-y) = -g y)
    (hper : ∀ y, g (y + 2) = g y) (s : ℝ) :
    (∀ x, heatCauchyPotential g s (-x) = -heatCauchyPotential g s x) ∧
      (∀ x, heatCauchyPotential g s (x + 2) = heatCauchyPotential g s x) := by
  refine ⟨fun x ↦ ?_, fun x ↦ ?_⟩
  · simp only [heatCauchyPotential_def]
    have hneg := MeasureTheory.integral_neg_eq_self
      (fun y : ℝ ↦ heatKernel 1 y • g (-x - √s • y)) (volume : Measure ℝ)
    rw [← hneg, ← integral_neg]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only
    rw [heatKernel_neg 1 y]
    have harg : -x - √s • (-y) = -(x - √s • y) := by simp [sub_eq_add_neg, add_comm]
    rw [harg, hodd, smul_neg]
  · simp only [heatCauchyPotential_def]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only; congr 1
    rw [show (x + 2) - √s • y = (x - √s • y) + 2 by ring, hper]

/-- The heat Duhamel potential preserves spatial oddness and $2$-periodicity. -/
theorem heatDuhamelPotential_odd_twoPeriodic {F : ℝ → ℝ → ℝ³}
    (hodd : ∀ r y, F r (-y) = -F r y) (hper : ∀ r y, F r (y + 2) = F r y)
    {s : ℝ} (hs : 0 ≤ s) :
    (∀ x, heatDuhamelPotential F s (-x) = -heatDuhamelPotential F s x) ∧
      (∀ x, heatDuhamelPotential F s (x + 2) = heatDuhamelPotential F s x) := by
  rcases hs.eq_or_lt with rfl | hs_pos
  · simp
  refine ⟨fun x ↦ ?_, fun x ↦ ?_⟩
  · simp only [heatDuhamelPotential_def]
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr_ae_restrict ?_
    rw [uIoc_of_le hs_pos.le, ← restrict_Ioo_eq_restrict_Ioc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    have hsr : 0 < s - r := sub_pos.mpr hr.2
    rw [← heatCauchyPotential_eq_convolution (F r) hsr (-x),
      ← heatCauchyPotential_eq_convolution (F r) hsr x]
    exact (heatCauchyPotential_odd_twoPeriodic (hodd r) (hper r) (s - r)).1 x
  · simp only [heatDuhamelPotential_def]
    refine intervalIntegral.integral_congr_ae_restrict ?_
    rw [uIoc_of_le hs_pos.le, ← restrict_Ioo_eq_restrict_Ioc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    have hsr : 0 < s - r := sub_pos.mpr hr.2
    rw [← heatCauchyPotential_eq_convolution (F r) hsr (x + 2),
      ← heatCauchyPotential_eq_convolution (F r) hsr x]
    exact (heatCauchyPotential_odd_twoPeriodic (hodd r) (hper r) (s - r)).2 x

/-! ### 2. Joint continuity and exponential/regularity helpers -/

/-- Exponential damping factor bound on $[0, T]$. -/
lemma exp_neg_mul_le_exp_abs_mul {ε T u : ℝ} (hu0 : 0 ≤ u) (huT : u ≤ T) :
    Real.exp (-ε * u) ≤ Real.exp (|ε| * T) := by
  apply Real.exp_le_exp.mpr
  calc -ε * u = -(ε * u) := by ring
    _ ≤ |ε * u| := neg_le_abs _
    _ = |ε| * |u| := abs_mul _ _
    _ ≤ |ε| * T := mul_le_mul_of_nonneg_left (by rwa [abs_of_nonneg hu0]) (abs_nonneg _)

/-- Triangle bound for the extrapolated PDHG forcing scalar
$(1 - \alpha\varepsilon)a + \alpha b$. -/
lemma abs_extrapolated_le {ε α R M_φ a b : ℝ} (ha : |a| ≤ R) (hb : |b| ≤ M_φ) :
    |(1 - α * ε) * a + α * b| ≤ |1 - α * ε| * R + |α| * M_φ := by
  calc |(1 - α * ε) * a + α * b| ≤ |(1 - α * ε) * a| + |α * b| := abs_add_le _ _
    _ = |1 - α * ε| * |a| + |α| * |b| := by rw [abs_mul, abs_mul]
    _ ≤ |1 - α * ε| * R + |α| * M_φ := by gcongr

/-- Bilinear difference estimate for scalar-vector products. -/
lemma norm_smul_sub_smul_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (c₁ c₂ : ℝ) (g₁ g₂ : F) :
    ‖c₁ • g₁ - c₂ • g₂‖ ≤ |c₁ - c₂| * ‖g₁‖ + |c₂| * ‖g₁ - g₂‖ := by
  have hsplit : c₁ • g₁ - c₂ • g₂ = (c₁ - c₂) • g₁ + c₂ • (g₁ - g₂) := by module
  rw [hsplit]
  calc ‖(c₁ - c₂) • g₁ + c₂ • (g₁ - g₂)‖ ≤ ‖(c₁ - c₂) • g₁‖ + ‖c₂ • (g₁ - g₂)‖ := norm_add_le _ _
    _ = |c₁ - c₂| * ‖g₁‖ + |c₂| * ‖g₁ - g₂‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]

/-- Spatial $C^2$ regularity of the heat Cauchy potential for bounded $C^2$ initial data. -/
theorem contDiff_heatCauchyPotential_two {g : ℝ → ℝ³} (hg : ContDiff ℝ 2 g)
    {M₁ M₂ : ℝ} (hM₁ : ∀ y, ‖fderiv ℝ g y‖ ≤ M₁)
    (hM₂ : ∀ y, ‖fderiv ℝ (fderiv ℝ g) y‖ ≤ M₂) (s : ℝ) :
    ContDiff ℝ 2 (heatCauchyPotential g s) := by
  have hcd1 : ContDiff ℝ 1 (heatCauchyPotential g s) := by
    refine contDiff_one_iff_fderiv.mpr ⟨fun x ↦ (hasFDerivAt_heatCauchyPotential
      (fun y ↦ (hg.contDiffAt.differentiableAt (by norm_num)).hasFDerivAt)
      (hg.continuous_fderiv (by norm_num)) hM₁ s x).differentiableAt, ?_⟩
    rw [fderiv_heatCauchyPotential (hg.of_le one_le_two) hM₁ s]
    exact (continuous_heatCauchyPotential (hg.continuous_fderiv (by norm_num)) hM₁).comp
      (continuous_const.prodMk continuous_id)
  rw [show (2 : WithTop ℕ∞) = ((1 : ℕ) : WithTop ℕ∞) + 1 from rfl, contDiff_succ_iff_fderiv]
  refine ⟨hcd1.differentiable one_ne_zero, fun h ↦ absurd h (by simp), ?_⟩
  rw [fderiv_heatCauchyPotential (hg.of_le one_le_two) hM₁ s]
  have hf1 : ContDiff ℝ 1 (fderiv ℝ g) := hg.fderiv_right (m := 1) (by norm_num)
  refine contDiff_one_iff_fderiv.mpr ⟨fun x ↦ (hasFDerivAt_heatCauchyPotential
    (fun y ↦ (hf1.contDiffAt.differentiableAt one_ne_zero).hasFDerivAt)
    (hf1.continuous_fderiv one_ne_zero) hM₂ s x).differentiableAt, ?_⟩
  rw [fderiv_heatCauchyPotential hf1 hM₂ s]
  exact (continuous_heatCauchyPotential (hf1.continuous_fderiv one_ne_zero) hM₂).comp
    (continuous_const.prodMk continuous_id)

/-- Uniform spatial Lipschitz constant for the heat Duhamel potential on $[0, T]$. -/
theorem lipschitzWith_heatDuhamelPotential {T M : ℝ} (hM_nn : 0 ≤ M)
    {F : ℝ → ℝ → ℝ³} (hF_cont : Continuous (Function.uncurry F))
    (hF_bound : ∀ r y, ‖F r y‖ ≤ M) :
    ∃ L_x : ℝ≥0, ∀ s ∈ Set.Icc (0 : ℝ) T, LipschitzWith L_x (heatDuhamelPotential F s) := by
  obtain ⟨C_d, hC_d⟩ := exists_norm_fderiv_heatDuhamelPotential_le (E := ℝ) (F := ℝ³)
  refine ⟨(|C_d| * M * √T).toNNReal, fun s hs ↦ ?_⟩
  rcases hs.1.eq_or_lt with rfl | hs_pos
  · rw [heatDuhamelPotential_zero]; exact (LipschitzWith.const (α := ℝ) (0 : ℝ³)).weaken zero_le
  · have hcd := contDiff_heatDuhamelPotential hF_cont.stronglyMeasurable
      (ae_of_all _ fun r ↦ ae_of_all _ fun y ↦ hF_bound r y) hs_pos
    refine lipschitzWith_of_nnNorm_fderiv_le (hcd.differentiable one_ne_zero) fun x ↦ ?_
    rw [← NNReal.coe_le_coe, coe_nnNorm]
    have h1 := hC_d hF_cont.stronglyMeasurable
      (ae_of_all _ fun r ↦ ae_of_all _ fun y ↦ hF_bound r y) hs_pos x
    have h2 : C_d * M * √s ≤ |C_d| * M * √T := by
      calc C_d * M * √s = C_d * (M * √s) := by ring
        _ ≤ |C_d| * (M * √s) := mul_le_mul_of_nonneg_right (le_abs_self C_d)
            (mul_nonneg hM_nn (Real.sqrt_nonneg s))
        _ = |C_d| * M * √s := by ring
        _ ≤ |C_d| * M * √T := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hs.2)
            (mul_nonneg (abs_nonneg _) hM_nn)
    exact (h1.trans h2).trans (Real.le_coe_toNNReal _)

private lemma continuous_joint_of_lip_x {X F : Type*} [PseudoMetricSpace X] [PseudoMetricSpace F]
    {f : X → ℝ → F} {L_x : ℝ≥0} (hlip_x : ∀ s, LipschitzWith L_x (f s))
    (hcont_s : ∀ t₀, Continuous fun s ↦ f s t₀) :
    Continuous fun z : X × ℝ ↦ f z.1 z.2 := by
  have hL_pos : 0 < (L_x : ℝ) + 1 := by positivity
  rw [Metric.continuous_iff]
  rintro ⟨s₀, t₀⟩ ε₀ hε₀
  obtain ⟨δ₁, hδ₁, hs_near⟩ := Metric.eventually_nhds_iff.mp
    (Metric.tendsto_nhds.mp ((hcont_s t₀).tendsto s₀) (ε₀ / 2) (half_pos hε₀))
  refine ⟨min δ₁ ((ε₀ / 2) / ((L_x : ℝ) + 1)), lt_min hδ₁ (by positivity), ?_⟩
  rintro ⟨s, t⟩ hdist
  rw [Prod.dist_eq, max_lt_iff] at hdist
  have h1 : dist (f s t) (f s t₀) ≤ (L_x : ℝ) * dist t t₀ := (hlip_x s).dist_le_mul t t₀
  have h2 : (L_x : ℝ) * dist t t₀ < ε₀ / 2 := by
    calc (L_x : ℝ) * dist t t₀ ≤ ((L_x : ℝ) + 1) * dist t t₀ :=
          mul_le_mul_of_nonneg_right (lt_add_one _).le dist_nonneg
      _ < ((L_x : ℝ) + 1) * ((ε₀ / 2) / ((L_x : ℝ) + 1)) :=
          (mul_lt_mul_iff_of_pos_left hL_pos).mpr (lt_of_lt_of_le hdist.2 (min_le_right _ _))
      _ = ε₀ / 2 := mul_div_cancel₀ _ hL_pos.ne'
  calc dist (f s t) (f s₀ t₀) ≤ dist (f s t) (f s t₀) + dist (f s t₀) (f s₀ t₀) :=
        dist_triangle _ _ _
    _ < ε₀ / 2 + ε₀ / 2 := add_lt_add (h1.trans_lt h2)
        (hs_near (lt_of_lt_of_le hdist.1 (min_le_left _ _)))
    _ = ε₀ := add_halves ε₀

/-- Joint space-time continuity of the heat Duhamel potential on $[0, T] \times \mathbb{R}$. -/
theorem continuous_heatDuhamelPotential_Icc {T M : ℝ} (hT : 0 < T) (hM_nn : 0 ≤ M)
    {F : ℝ → ℝ → ℝ³} (hF_cont : Continuous (Function.uncurry F))
    (hF_bound : ∀ r y, ‖F r y‖ ≤ M) :
    Continuous fun z : Set.Icc (0 : ℝ) T × ℝ ↦ heatDuhamelPotential F (z.1 : ℝ) z.2 := by
  obtain ⟨L_x, hlip_x⟩ := lipschitzWith_heatDuhamelPotential hM_nn hF_cont hF_bound
  refine continuous_joint_of_lip_x (fun s : Set.Icc (0 : ℝ) T ↦ hlip_x (s : ℝ) s.2) fun t₀ ↦ ?_
  rw [continuous_iff_continuousAt]
  intro s₀
  have heq_ind : ∀ s : Set.Icc (0 : ℝ) T,
      heatDuhamelPotential F (s : ℝ) t₀ =
        ∫ r in (0 : ℝ)..T, (Set.Ioc 0 (s : ℝ)).indicator
          (fun r ↦ heatCauchyPotential (F r) ((s : ℝ) - r) t₀) r := by
    intro s
    rw [heatDuhamelPotential_def]
    have h1 : (∫ r in (0 : ℝ)..(s : ℝ), (heatKernel ((s : ℝ) - r) ⋆ F r) t₀) =
        ∫ r in (0 : ℝ)..(s : ℝ), heatCauchyPotential (F r) ((s : ℝ) - r) t₀ := by
      refine intervalIntegral.integral_congr_ae_restrict ?_
      rw [uIoc_of_le s.2.1, ← restrict_Ioo_eq_restrict_Ioc]
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
      exact (heatCauchyPotential_eq_convolution (F r) (sub_pos.mpr hr.2) t₀).symm
    rw [h1, intervalIntegral.integral_of_le s.2.1, intervalIntegral.integral_of_le hT.le,
      MeasureTheory.integral_indicator measurableSet_Ioc,
      MeasureTheory.Measure.restrict_restrict measurableSet_Ioc,
      Set.inter_eq_left.mpr (Set.Ioc_subset_Ioc_right s.2.2)]
  simp_rw [heq_ind]
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ M) ?_ ?_
    intervalIntegrable_const ?_
  · refine Eventually.of_forall fun s ↦ ?_
    have hcont_r : Continuous fun r : ℝ ↦ heatCauchyPotential (F r) ((s : ℝ) - r) t₀ := by
      have hy_cont : ∀ y : ℝ,
          Continuous fun q : ℝ × ℝ ↦ heatKernel 1 y • F q.1 (t₀ - √q.2 • y) := fun y ↦
        (continuous_const (y := heatKernel 1 y)).smul
          (hF_cont.comp (continuous_fst.prodMk
            ((continuous_const (y := t₀)).sub
              ((Real.continuous_sqrt.comp continuous_snd).smul (continuous_const (y := y))))))
      have hcomp : Continuous fun q : ℝ × ℝ ↦ heatCauchyPotential (F q.1) q.2 t₀ := by
        simp_rw [heatCauchyPotential_def]
        refine continuous_of_dominated
          (F := fun (q : ℝ × ℝ) (y : ℝ) ↦ heatKernel 1 y • F q.1 (t₀ - √q.2 • y))
          (bound := fun y ↦ heatKernel 1 y * M)
          (fun q ↦ ((contDiff_heatKernel (k := 0) 1).continuous.smul
            (hF_cont.comp ((continuous_const (y := q.1)).prodMk
              ((continuous_const (y := t₀)).sub
                ((continuous_const (y := √q.2)).smul continuous_id))))).aestronglyMeasurable)
          (fun q ↦ ae_of_all _ fun y ↦ ?_) ((integrable_heatKernel one_pos).mul_const M)
          (ae_of_all _ hy_cont)
        rw [norm_smul, Real.norm_of_nonneg (heatKernel_pos one_pos y).le]
        exact mul_le_mul_of_nonneg_left (hF_bound _ _) (heatKernel_pos one_pos y).le
      exact hcomp.comp (continuous_id.prodMk (continuous_const.sub continuous_id))
    exact (hcont_r.aestronglyMeasurable.indicator measurableSet_Ioc).restrict
  · refine Eventually.of_forall fun s ↦ ae_of_all _ fun r _ ↦ ?_
    by_cases hr : r ∈ Set.Ioc (0 : ℝ) (s : ℝ)
    · rw [Set.indicator_of_mem hr]; exact norm_heatCauchyPotential_le (hF_bound r) _ t₀
    · rw [Set.indicator_of_notMem hr, norm_zero]; exact hM_nn
  · have hne : ∀ᵐ r ∂volume, r ≠ (s₀ : ℝ) := ae_iff.mpr (by simp [measure_singleton])
    filter_upwards [hne] with r hr_ne _
    rcases lt_or_gt_of_ne hr_ne with hr_lt | hr_gt
    · rcases le_or_gt r 0 with hr0 | hr_pos
      · rw [Set.indicator_of_notMem (s := Set.Ioc 0 (s₀ : ℝ)) (fun h ↦ not_le.mpr h.1 hr0)]
        refine tendsto_const_nhds.congr' (Eventually.of_forall fun s ↦ ?_)
        dsimp only
        rw [Set.indicator_of_notMem (s := Set.Ioc 0 (s : ℝ)) (fun h ↦ not_le.mpr h.1 hr0)]
      · rw [Set.indicator_of_mem (s := Set.Ioc 0 (s₀ : ℝ)) ⟨hr_pos, hr_lt.le⟩]
        have hev_mem : ∀ᶠ s : Set.Icc (0 : ℝ) T in 𝓝 s₀, r ∈ Set.Ioc (0 : ℝ) (s : ℝ) := by
          filter_upwards [continuous_subtype_val.continuousAt.tendsto (Ioi_mem_nhds hr_lt)]
            with s hs using ⟨hr_pos, hs.le⟩
        have hFr_cont : Continuous (F r) := hF_cont.comp (continuous_const.prodMk continuous_id)
        have harg : Tendsto (fun s : Set.Icc (0 : ℝ) T ↦ ((s : ℝ) - r, t₀))
            (𝓝 s₀) (𝓝 (((s₀ : ℝ) - r), t₀)) :=
          ((continuous_subtype_val.sub continuous_const).prodMk continuous_const).tendsto s₀
        have hlim : Tendsto (fun s : Set.Icc (0 : ℝ) T ↦
            heatCauchyPotential (F r) ((s : ℝ) - r) t₀) (𝓝 s₀)
            (𝓝 (heatCauchyPotential (F r) ((s₀ : ℝ) - r) t₀)) :=
          ((continuous_heatCauchyPotential hFr_cont (hF_bound r)).tendsto
            (((s₀ : ℝ) - r), t₀)).comp harg
        refine hlim.congr' ?_
        filter_upwards [hev_mem] with s hs
        rw [Set.indicator_of_mem hs]
    · rw [Set.indicator_of_notMem (s := Set.Ioc 0 (s₀ : ℝ)) (fun h ↦ not_lt.mpr h.2 hr_gt)]
      have hev_not : ∀ᶠ s : Set.Icc (0 : ℝ) T in 𝓝 s₀, r ∉ Set.Ioc (0 : ℝ) (s : ℝ) := by
        filter_upwards [continuous_subtype_val.continuousAt.tendsto (Iio_mem_nhds hr_gt)]
          with s hs hmem using not_lt.mpr hmem.2 hs
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hev_not] with s hs
      rw [Set.indicator_of_notMem hs]

/-- Joint continuity of the exponential Duhamel integral
$\int_0^s e^{-\varepsilon(s-r)}\Phi(r, t)\,dr$ on $[0, T] \times \mathbb{R}$. -/
theorem continuous_exp_duhamel_Icc {T ε M : ℝ} (hM_nn : 0 ≤ M)
    {Phi : ℝ → ℝ → ℝ} (hPhi_cont : Continuous (Function.uncurry Phi))
    (hPhi_bound : ∀ r t, |Phi r t| ≤ M) :
    Continuous fun z : Set.Icc (0 : ℝ) T × ℝ ↦
      ∫ r in (0 : ℝ)..(z.1 : ℝ), Real.exp (-ε * ((z.1 : ℝ) - r)) * Phi r z.2 := by
  let B : ℝ := Real.exp (|ε| * T) * M
  have hB_nn : 0 ≤ B := by positivity
  have hcont_g : ∀ t, Continuous fun r : ℝ ↦ Real.exp (ε * r) * Phi r t := fun t ↦
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      (hPhi_cont.comp (continuous_id.prodMk continuous_const))
  have hg_bound : ∀ r ∈ Set.Icc (0 : ℝ) T, ∀ t, ‖Real.exp (ε * r) * Phi r t‖ ≤ B := fun r hr t ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have h1 : Real.exp (ε * r) ≤ Real.exp (|ε| * T) := by
      simpa using exp_neg_mul_le_exp_abs_mul (ε := -ε) (T := T) hr.1 hr.2
    exact mul_le_mul h1 (hPhi_bound r t) (abs_nonneg _) (Real.exp_pos _).le
  have h_int_cont : Continuous fun z : Set.Icc (0 : ℝ) T × ℝ ↦
      ∫ r in (0 : ℝ)..(z.1 : ℝ), Real.exp (ε * r) * Phi r z.2 := by
    have hcont_x : ∀ s : Set.Icc (0 : ℝ) T,
        Continuous fun t : ℝ ↦ ∫ r in (0 : ℝ)..(s : ℝ), Real.exp (ε * r) * Phi r t := by
      intro s
      refine intervalIntegral.continuous_of_dominated_interval (bound := fun _ ↦ B)
        (fun t ↦ (hcont_g t).aestronglyMeasurable)
        (fun t ↦ ae_of_all _ fun r hr ↦ by
          rw [uIoc_of_le s.2.1] at hr; exact hg_bound r ⟨hr.1.le, hr.2.trans s.2.2⟩ t)
        intervalIntegrable_const
        (ae_of_all _ fun r _ ↦
          continuous_const.mul (hPhi_cont.comp (continuous_const.prodMk continuous_id)))
    rw [Metric.continuous_iff]
    rintro ⟨s₀, t₀⟩ ε₀ hε₀
    obtain ⟨δ₁, hδ₁, ht_near⟩ := Metric.eventually_nhds_iff.mp
      (Metric.tendsto_nhds.mp ((hcont_x s₀).tendsto t₀) (ε₀ / 2) (half_pos hε₀))
    refine ⟨min δ₁ ((ε₀ / 2) / (B + 1)), lt_min hδ₁ (by positivity), ?_⟩
    rintro ⟨s, t⟩ hdist
    rw [Prod.dist_eq, max_lt_iff] at hdist
    have h1 : dist (∫ r in (0 : ℝ)..(s : ℝ), Real.exp (ε * r) * Phi r t)
        (∫ r in (0 : ℝ)..(s₀ : ℝ), Real.exp (ε * r) * Phi r t) < ε₀ / 2 := by
      have hadj := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        ((hcont_g t).intervalIntegrable 0 (s₀ : ℝ))
        ((hcont_g t).intervalIntegrable (s₀ : ℝ) (s : ℝ))
      rw [Real.dist_eq, show (∫ r in (0 : ℝ)..(s : ℝ), Real.exp (ε * r) * Phi r t) -
          (∫ r in (0 : ℝ)..(s₀ : ℝ), Real.exp (ε * r) * Phi r t) =
          ∫ r in (s₀ : ℝ)..(s : ℝ), Real.exp (ε * r) * Phi r t by rw [← hadj, add_sub_cancel_left]]
      have h := intervalIntegral.norm_integral_le_of_norm_le_const (C := B)
        (a := (s₀ : ℝ)) (b := (s : ℝ)) fun r hr ↦
          hg_bound r ((Set.uIoc_subset_uIcc.trans (Set.uIcc_subset_Icc s₀.2 s.2)) hr) t
      rw [Real.norm_eq_abs] at h
      calc |∫ r in (s₀ : ℝ)..(s : ℝ), Real.exp (ε * r) * Phi r t|
          ≤ (B + 1) * dist s s₀ := by
            rw [Subtype.dist_eq, Real.dist_eq]; nlinarith [abs_nonneg ((s : ℝ) - (s₀ : ℝ))]
        _ < (B + 1) * ((ε₀ / 2) / (B + 1)) :=
            (mul_lt_mul_iff_of_pos_left (by positivity)).mpr
              (lt_of_lt_of_le hdist.1 (min_le_right _ _))
        _ = ε₀ / 2 := mul_div_cancel₀ _ (by positivity)
    calc dist (∫ r in (0 : ℝ)..(s : ℝ), Real.exp (ε * r) * Phi r t)
          (∫ r in (0 : ℝ)..(s₀ : ℝ), Real.exp (ε * r) * Phi r t₀)
        ≤ dist (∫ r in (0 : ℝ)..(s : ℝ), Real.exp (ε * r) * Phi r t)
            (∫ r in (0 : ℝ)..(s₀ : ℝ), Real.exp (ε * r) * Phi r t) +
          dist (∫ r in (0 : ℝ)..(s₀ : ℝ), Real.exp (ε * r) * Phi r t)
            (∫ r in (0 : ℝ)..(s₀ : ℝ), Real.exp (ε * r) * Phi r t₀) :=
          dist_triangle _ _ _
      _ < ε₀ / 2 + ε₀ / 2 := add_lt_add h1
          (ht_near (lt_of_lt_of_le hdist.2 (min_le_left _ _)))
      _ = ε₀ := add_halves ε₀
  have heq : (fun z : Set.Icc (0 : ℝ) T × ℝ ↦
      ∫ r in (0 : ℝ)..(z.1 : ℝ), Real.exp (-ε * ((z.1 : ℝ) - r)) * Phi r z.2) =
      fun z ↦ Real.exp (-ε * (z.1 : ℝ)) *
        ∫ r in (0 : ℝ)..(z.1 : ℝ), Real.exp (ε * r) * Phi r z.2 := by
    funext z
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun r _ ↦ by rw [← mul_assoc, ← Real.exp_add]; ring_nf
  rw [heq]
  exact ((Real.continuous_exp.comp (continuous_const.mul continuous_subtype_val)).comp
    continuous_fst).mul h_int_cont

/-- Regularity, constant velocity, and zero acceleration of the straight-line interpolation
curve `lineInitCurve p q`. -/
lemma lineInitCurve_properties (p q : ℝ³) :
    ContDiff ℝ 2 (lineInitCurve p q) ∧
      (∀ t, deriv (lineInitCurve p q) t = q - p) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, curveAccel (lineInitCurve p q) t = 0) := by
  have hC2 : ContDiff ℝ 2 (lineInitCurve p q) :=
    ((contDiff_const.sub contDiff_id).smul contDiff_const).add (contDiff_id.smul contDiff_const)
  have hvel : ∀ t, deriv (lineInitCurve p q) t = q - p := by
    intro t
    have hd : HasDerivAt (lineInitCurve p q) ((-1 : ℝ) • p + (1 : ℝ) • q) t :=
      (((hasDerivAt_id t).const_sub 1).smul_const p).congr_deriv (by simp) |>.add
        ((hasDerivAt_id t).smul_const q)
    rw [hd.deriv, neg_one_smul, one_smul, sub_eq_add_neg, add_comm]
  refine ⟨hC2, hvel, fun t ht ↦ ?_⟩
  rw [curveAccel_eq_deriv_deriv_of_contDiff ht hC2, funext hvel]; exact deriv_const t (q - p)

/-- Uniform $L^\infty$ estimate for the exponentially damped Duhamel integral on $[0, s] \subseteq
[0, T]$ with $T \le 1$. -/
lemma abs_integral_exp_mul_le {ε T s B : ℝ} (hs0 : 0 ≤ s) (hsT : s ≤ T) (hT1 : T ≤ 1)
    (hB : 0 ≤ B) {g : ℝ → ℝ} (hg : ∀ r ∈ Set.Ioc 0 s, |g r| ≤ B) :
    |∫ r in (0 : ℝ)..s, Real.exp (-ε * (s - r)) * g r| ≤ T * Real.exp |ε| * B := by
  have h : ‖∫ r in (0 : ℝ)..s, Real.exp (-ε * (s - r)) * g r‖ ≤ (Real.exp |ε| * B) * |s - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun r hr ↦ ?_
    rw [uIoc_of_le hs0] at hr
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hexp : Real.exp (-ε * (s - r)) ≤ Real.exp |ε| := by
      simpa using exp_neg_mul_le_exp_abs_mul (ε := ε) (T := 1)
        (sub_nonneg.mpr hr.2) (by linarith [hr.1, hsT, hT1])
    exact mul_le_mul hexp (hg r hr) (abs_nonneg _) (Real.exp_pos _).le
  rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg hs0] at h
  calc |∫ r in (0 : ℝ)..s, Real.exp (-ε * (s - r)) * g r|
      ≤ Real.exp |ε| * B * s := h
    _ ≤ Real.exp |ε| * B * T := mul_le_mul_of_nonneg_left hsT (by positivity)
    _ = T * Real.exp |ε| * B := by ring

/-! ### 3. Boundary-lifting helpers and second-derivative symmetry -/

/-- Any $C^2$ odd $2$-periodic curve $f : \mathbb{R} \to \mathbb{R}^3$ has vanishing second
derivative at $0$ and $1$. -/
theorem deriv_deriv_eq_zero_of_odd_twoPeriodic {f : ℝ → ℝ³} (hf : ContDiff ℝ 2 f)
    (hodd : ∀ t, f (-t) = -f t) (hper : ∀ t, f (t + 2) = f t) :
    deriv (deriv f) 0 = 0 ∧ deriv (deriv f) 1 = 0 := by
  have zero_of_odd : ∀ {g : ℝ → ℝ³}, ContDiff ℝ 2 g → (∀ t, g (-t) = -g t) →
      deriv (deriv g) 0 = 0 := by
    intro g hg hg_odd
    have hg_diff : Differentiable ℝ g := hg.differentiable (by norm_num)
    have hg1 : ContDiff ℝ 1 (deriv g) :=
      ((ContinuousLinearMap.apply ℝ ℝ³ (1 : ℝ)).contDiff).comp
        (hg.fderiv_right (m := 1) (by norm_num))
    have hg1_diff : Differentiable ℝ (deriv g) := hg1.differentiable one_ne_zero
    have hderiv_even : ∀ x, deriv g (-x) = deriv g x := by
      intro x
      have h1 : HasDerivAt (g ∘ Neg.neg) (-deriv g (-x)) x := by
        simpa using (hg_diff (-x)).hasDerivAt.scomp x (hasDerivAt_neg x)
      change HasDerivAt (fun t ↦ g (-t)) (-deriv g (-x)) x at h1
      have h2 : HasDerivAt (fun t ↦ -g t) (-deriv g x) x := (hg_diff x).hasDerivAt.neg
      have hfun : (fun t ↦ g (-t)) = fun t ↦ -g t := funext hg_odd
      rw [hfun] at h1
      exact neg_inj.mp (h1.unique h2)
    have h1 : HasDerivAt ((deriv g) ∘ Neg.neg) (-deriv (deriv g) (-0)) 0 := by
      simpa using (hg1_diff (-0)).hasDerivAt.scomp 0 (hasDerivAt_neg 0)
    change HasDerivAt (fun t ↦ deriv g (-t)) (-deriv (deriv g) (-0)) 0 at h1
    have h2 : HasDerivAt (deriv g) (deriv (deriv g) 0) 0 := (hg1_diff 0).hasDerivAt
    have hfun : (fun t ↦ deriv g (-t)) = deriv g := funext hderiv_even
    rw [hfun] at h1
    have hneg : -deriv (deriv g) 0 = deriv (deriv g) 0 := by simpa using h1.unique h2
    have htwo : (2 : ℝ) • deriv (deriv g) 0 = 0 := by
      rw [two_smul]
      conv_lhs => rhs; rw [← hneg]
      exact add_neg_cancel _
    exact (smul_eq_zero.mp htwo).resolve_left (by norm_num)
  refine ⟨zero_of_odd hf hodd, ?_⟩
  let g : ℝ → ℝ³ := fun t ↦ f (1 + t)
  have hg_C2 : ContDiff ℝ 2 g := hf.comp (contDiff_const.add contDiff_id)
  have hg_odd : ∀ t, g (-t) = -g t := fun t ↦ by
    dsimp only [g]
    have h1 : 1 + -t = (-1 - t) + 2 := by ring
    rw [h1, hper, show (-1 - t : ℝ) = -(1 + t) by ring, hodd]
  have hg0 : deriv (deriv g) 0 = 0 := zero_of_odd hg_C2 hg_odd
  have hf_diff : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hderiv_g : deriv g = fun t ↦ deriv f (1 + t) := funext fun t ↦ by
    have hd : HasDerivAt (f ∘ HAdd.hAdd 1) (deriv f (1 + t)) t := by
      simpa using (hf_diff (1 + t)).hasDerivAt.scomp t ((hasDerivAt_id t).const_add 1)
    exact hd.deriv
  have hf1 : ContDiff ℝ 1 (deriv f) :=
    ((ContinuousLinearMap.apply ℝ ℝ³ (1 : ℝ)).contDiff).comp
      (hf.fderiv_right (m := 1) (by norm_num))
  have hf1_diff : Differentiable ℝ (deriv f) := hf1.differentiable one_ne_zero
  have hd2 : HasDerivAt (fun t ↦ deriv f (1 + t)) (deriv (deriv f) 1) 0 := by
    have hd : HasDerivAt ((deriv f) ∘ HAdd.hAdd 1) (deriv (deriv f) 1) 0 := by
      simpa using (hf1_diff (1 + 0)).hasDerivAt.scomp 0 ((hasDerivAt_id 0).const_add 1)
    exact hd
  rw [hderiv_g] at hg0
  exact hd2.deriv.symm.trans hg0

/-- On $[0, 1 / 2]$, $\exp(x) \le 1 + 2x$. -/
lemma exp_le_one_add_two_mul {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.exp x ≤ 1 + 2 * x := by
  have hpos : 0 < 1 - x := by linarith
  have h1 : 1 - x ≤ Real.exp (-x) := by
    simpa [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-x)
  rw [Real.exp_neg] at h1
  have h2 : Real.exp x ≤ (1 - x)⁻¹ := by
    rw [← inv_inv (Real.exp x)]
    exact inv_anti₀ hpos h1
  have h3 : (1 - x)⁻¹ ≤ 1 + 2 * x := by
    rw [inv_le_iff_one_le_mul₀ hpos]
    nlinarith
  exact h2.trans h3

/-- Exponentially damped linear boundary lift for the dual variable $\lambda$. -/
noncomputable def dualBoundaryLift (ε a₀ a₁ s t : ℝ) : ℝ :=
  Real.exp (-ε * s) * ((1 - t) * a₀ + t * a₁)

lemma dualBoundaryLift_apply (ε a₀ a₁ s t : ℝ) :
    dualBoundaryLift ε a₀ a₁ s t = Real.exp (-ε * s) * ((1 - t) * a₀ + t * a₁) := by
  simp only [dualBoundaryLift]

lemma dualBoundaryLift_zero_s (ε a₀ a₁ t : ℝ) :
    dualBoundaryLift ε a₀ a₁ 0 t = (1 - t) * a₀ + t * a₁ := by
  simp [dualBoundaryLift]

lemma dualBoundaryLift_zero_t (ε a₀ a₁ s : ℝ) :
    dualBoundaryLift ε a₀ a₁ s 0 = Real.exp (-ε * s) * a₀ := by
  simp [dualBoundaryLift]

lemma dualBoundaryLift_one_t (ε a₀ a₁ s : ℝ) :
    dualBoundaryLift ε a₀ a₁ s 1 = Real.exp (-ε * s) * a₁ := by
  simp [dualBoundaryLift]

lemma continuous_dualBoundaryLift (ε a₀ a₁ : ℝ) :
    Continuous (fun z : ℝ × ℝ ↦ dualBoundaryLift ε a₀ a₁ z.1 z.2) :=
  (Real.continuous_exp.comp (continuous_const.mul continuous_fst)).mul
    (((continuous_const.sub continuous_snd).mul continuous_const).add
      (continuous_snd.mul continuous_const))

lemma hasDerivAt_dualBoundaryLift (ε a₀ a₁ s t : ℝ) :
    HasDerivAt (fun s' ↦ dualBoundaryLift ε a₀ a₁ s' t)
      (-ε * dualBoundaryLift ε a₀ a₁ s t) s := by
  have h := (((hasDerivAt_id s).const_mul (-ε)).exp.mul_const ((1 - t) * a₀ + t * a₁))
  refine h.congr_deriv ?_
  simp only [id_eq, dualBoundaryLift]
  ring

lemma abs_dualBoundaryLift_le {ε a₀ a₁ M : ℝ} (ha₀ : |a₀| ≤ M) (ha₁ : |a₁| ≤ M)
    (s : ℝ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    |dualBoundaryLift ε a₀ a₁ s t| ≤ Real.exp (-ε * s) * M := by
  rw [dualBoundaryLift, abs_mul, abs_of_pos (Real.exp_pos _)]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  calc |(1 - t) * a₀ + t * a₁| ≤ |(1 - t) * a₀| + |t * a₁| := abs_add_le _ _
    _ = (1 - t) * |a₀| + t * |a₁| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by linarith [ht.2]), abs_of_nonneg ht.1]
    _ ≤ (1 - t) * M + t * M := add_le_add
        (mul_le_mul_of_nonneg_left ha₀ (by linarith [ht.2]))
        (mul_le_mul_of_nonneg_left ha₁ ht.1)
    _ = M := by ring

lemma lipschitzWith_dualBoundaryLift (ε a₀ a₁ s : ℝ) :
    LipschitzWith (Real.exp (-ε * s) * |a₁ - a₀|).toNNReal (dualBoundaryLift ε a₀ a₁ s) := by
  rw [lipschitzWith_iff_norm_sub_le]
  intro x y
  rw [Real.norm_eq_abs, Real.norm_eq_abs]
  have hsplit : dualBoundaryLift ε a₀ a₁ s x - dualBoundaryLift ε a₀ a₁ s y =
      Real.exp (-ε * s) * (a₁ - a₀) * (x - y) := by
    simp only [dualBoundaryLift]; ring
  rw [hsplit, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal _) (abs_nonneg _)

/-- Cubic boundary basis function $\psi_0(t) = -\frac{1}{6} t(1 - t)(2 - t)$ with
$\psi_0(0) = \psi_0(1) = 0$ and $\psi_0''(t) = 1 - t$. -/
noncomputable def psi0 (t : ℝ) : ℝ := -(1 / 6 : ℝ) * t * (1 - t) * (2 - t)

/-- Cubic boundary basis function $\psi_1(t) = -\frac{1}{6} t(1 - t)(1 + t)$ with
$\psi_1(0) = \psi_1(1) = 0$ and $\psi_1''(t) = t$. -/
noncomputable def psi1 (t : ℝ) : ℝ := -(1 / 6 : ℝ) * t * (1 - t) * (1 + t)

lemma psi0_apply (t : ℝ) : psi0 t = -(1 / 6 : ℝ) * t * (1 - t) * (2 - t) := by simp only [psi0]
lemma psi1_apply (t : ℝ) : psi1 t = -(1 / 6 : ℝ) * t * (1 - t) * (1 + t) := by simp only [psi1]

lemma psi0_zero : psi0 0 = 0 := by simp [psi0]
lemma psi0_one : psi0 1 = 0 := by simp [psi0]
lemma psi1_zero : psi1 0 = 0 := by simp [psi1]
lemma psi1_one : psi1 1 = 0 := by simp [psi1]

lemma contDiff_psi0 : ContDiff ℝ 2 psi0 :=
  (((contDiff_const.mul contDiff_id).mul (contDiff_const.sub contDiff_id)).mul
    (contDiff_const.sub contDiff_id))

lemma contDiff_psi1 : ContDiff ℝ 2 psi1 :=
  (((contDiff_const.mul contDiff_id).mul (contDiff_const.sub contDiff_id)).mul
    (contDiff_const.add contDiff_id))

private lemma psi0_poly (t : ℝ) :
    psi0 t = -(1 / 6 : ℝ) * (2 * t - 3 * t ^ 2 + t ^ 3) := by
  simp only [psi0]; ring

private lemma psi1_poly (t : ℝ) :
    psi1 t = -(1 / 6 : ℝ) * (t - t ^ 3) := by
  simp only [psi1]; ring

lemma hasDerivAt_psi0 (t : ℝ) :
    HasDerivAt psi0 (-(1 / 6 : ℝ) * (2 - 6 * t + 3 * t ^ 2)) t := by
  have heq : psi0 = fun x ↦ -(1 / 6 : ℝ) * (2 * x - 3 * x ^ 2 + x ^ 3) := funext psi0_poly
  rw [heq]
  have hd : HasDerivAt (fun x : ℝ ↦ -(1 / 6 : ℝ) * (2 * x - 3 * x ^ 2 + x ^ 3))
      (-(1 / 6 : ℝ) * (2 * 1 - 3 * (2 * t ^ 1) + 3 * t ^ 2)) t := by
    simpa using ((((hasDerivAt_id t).const_mul 2).sub
      ((hasDerivAt_pow 2 t).const_mul 3)).add (hasDerivAt_pow 3 t)).const_mul (-(1 / 6 : ℝ))
  refine hd.congr_deriv ?_
  ring

lemma hasDerivAt_psi1 (t : ℝ) :
    HasDerivAt psi1 (-(1 / 6 : ℝ) * (1 - 3 * t ^ 2)) t := by
  have heq : psi1 = fun x ↦ -(1 / 6 : ℝ) * (x - x ^ 3) := funext psi1_poly
  rw [heq]
  have hd : HasDerivAt (fun x : ℝ ↦ -(1 / 6 : ℝ) * (x - x ^ 3))
      (-(1 / 6 : ℝ) * (1 - 3 * t ^ 2)) t := by
    simpa using ((hasDerivAt_id t).sub (hasDerivAt_pow 3 t)).const_mul (-(1 / 6 : ℝ))
  exact hd

lemma deriv_deriv_psi0 (t : ℝ) : deriv (deriv psi0) t = 1 - t := by
  have h1 : deriv psi0 = fun x ↦ -(1 / 6 : ℝ) * (2 - 6 * x + 3 * x ^ 2) :=
    funext fun x ↦ (hasDerivAt_psi0 x).deriv
  rw [h1]
  have h2 : HasDerivAt (fun x : ℝ ↦ -(1 / 6 : ℝ) * (2 - 6 * x + 3 * x ^ 2))
      (-(1 / 6 : ℝ) * (0 - 6 * 1 + 3 * (2 * t ^ 1))) t := by
    simpa using ((((hasDerivAt_const t (2 : ℝ)).sub ((hasDerivAt_id t).const_mul 6)).add
      ((hasDerivAt_pow 2 t).const_mul 3))).const_mul (-(1 / 6 : ℝ))
  exact h2.deriv.trans (by ring)

lemma deriv_deriv_psi1 (t : ℝ) : deriv (deriv psi1) t = t := by
  have h1 : deriv psi1 = fun x ↦ -(1 / 6 : ℝ) * (1 - 3 * x ^ 2) :=
    funext fun x ↦ (hasDerivAt_psi1 x).deriv
  rw [h1]
  have h2 : HasDerivAt (fun x : ℝ ↦ -(1 / 6 : ℝ) * (1 - 3 * x ^ 2))
      (-(1 / 6 : ℝ) * (0 - 3 * (2 * t ^ 1))) t := by
    simpa using
      ((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).const_mul 3)).const_mul (-(1 / 6 : ℝ))
  exact h2.deriv.trans (by ring)

lemma abs_psi0_le_one {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : |psi0 t| ≤ 1 := by
  have hnn : 0 ≤ t * ((1 - t) * (2 - t)) :=
    mul_nonneg ht.1 (mul_nonneg (by linarith [ht.2]) (by linarith [ht.2]))
  have h1 : t * (1 - t) ≤ 1 :=
    (mul_le_mul_of_nonneg_left (by linarith [ht.1] : 1 - t ≤ 1) ht.1).trans (by linarith [ht.2])
  have hle : t * ((1 - t) * (2 - t)) ≤ 2 := by
    have := mul_le_mul h1 (by linarith [ht.1] : 2 - t ≤ 2) (by linarith [ht.2]) zero_le_one
    linarith
  rw [psi0, mul_assoc, mul_assoc, abs_mul, abs_of_neg (by norm_num : -(1 / 6 : ℝ) < 0),
    abs_of_nonneg hnn]
  linarith

lemma abs_psi1_le_one {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : |psi1 t| ≤ 1 := by
  have hnn : 0 ≤ t * ((1 - t) * (1 + t)) :=
    mul_nonneg ht.1 (mul_nonneg (by linarith [ht.2]) (by linarith [ht.1]))
  have h1 : t * (1 - t) ≤ 1 :=
    (mul_le_mul_of_nonneg_left (by linarith [ht.1] : 1 - t ≤ 1) ht.1).trans (by linarith [ht.2])
  have hle : t * ((1 - t) * (1 + t)) ≤ 2 := by
    have := mul_le_mul h1 (by linarith [ht.2] : 1 + t ≤ 2) (by linarith [ht.1]) zero_le_one
    linarith
  rw [psi1, mul_assoc, mul_assoc, abs_mul, abs_of_neg (by norm_num : -(1 / 6 : ℝ) < 0),
    abs_of_nonneg hnn]
  linarith

lemma abs_deriv_psi0_le_one {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : |deriv psi0 t| ≤ 1 := by
  rw [(hasDerivAt_psi0 t).deriv, abs_mul, abs_of_neg (by norm_num : -(1 / 6 : ℝ) < 0), neg_neg]
  have h : |2 - 6 * t + 3 * t ^ 2| ≤ 2 :=
    abs_le.mpr ⟨by nlinarith [ht.1, ht.2], by nlinarith [ht.1, ht.2]⟩
  linarith

lemma abs_deriv_psi1_le_one {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : |deriv psi1 t| ≤ 1 := by
  rw [(hasDerivAt_psi1 t).deriv, abs_mul, abs_of_neg (by norm_num : -(1 / 6 : ℝ) < 0), neg_neg]
  have h : |1 - 3 * t ^ 2| ≤ 2 := abs_le.mpr ⟨by nlinarith [ht.1, ht.2], by nlinarith [ht.1, ht.2]⟩
  linarith

lemma lipschitzOnWith_one_psi0 : LipschitzOnWith 1 psi0 (Set.Icc 0 1) := by
  refine (convex_Icc (0 : ℝ) 1).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
    (fun x _ ↦ (hasDerivAt_psi0 x).hasDerivWithinAt) fun x hx ↦ ?_
  rw [← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_one, Real.norm_eq_abs,
    ← (hasDerivAt_psi0 x).deriv]
  exact abs_deriv_psi0_le_one hx

lemma lipschitzOnWith_one_psi1 : LipschitzOnWith 1 psi1 (Set.Icc 0 1) := by
  refine (convex_Icc (0 : ℝ) 1).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
    (fun x _ ↦ (hasDerivAt_psi1 x).hasDerivWithinAt) fun x hx ↦ ?_
  rw [← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_one, Real.norm_eq_abs,
    ← (hasDerivAt_psi1 x).deriv]
  exact abs_deriv_psi1_le_one hx

/-- Boundary lift for the primal curve $\gamma$. -/
noncomputable def primalBoundaryLift (g₀ g₁ : ℝ → ℝ³) (s t : ℝ) : ℝ³ :=
  psi0 t • g₀ s + psi1 t • g₁ s

lemma primalBoundaryLift_apply (g₀ g₁ : ℝ → ℝ³) (s t : ℝ) :
    primalBoundaryLift g₀ g₁ s t = psi0 t • g₀ s + psi1 t • g₁ s := by
  simp only [primalBoundaryLift]

lemma continuous_primalBoundaryLift {g₀ g₁ : ℝ → ℝ³} (hg₀ : Continuous g₀) (hg₁ : Continuous g₁) :
    Continuous fun z : ℝ × ℝ ↦ primalBoundaryLift g₀ g₁ z.1 z.2 :=
  ((contDiff_psi0.continuous.comp continuous_snd).smul (hg₀.comp continuous_fst)).add
    ((contDiff_psi1.continuous.comp continuous_snd).smul (hg₁.comp continuous_fst))

lemma primalBoundaryLift_zero (g₀ g₁ : ℝ → ℝ³) (s : ℝ) :
    primalBoundaryLift g₀ g₁ s 0 = 0 := by
  simp [primalBoundaryLift, psi0_zero, psi1_zero]

lemma primalBoundaryLift_one (g₀ g₁ : ℝ → ℝ³) (s : ℝ) :
    primalBoundaryLift g₀ g₁ s 1 = 0 := by
  simp [primalBoundaryLift, psi0_one, psi1_one]

lemma contDiff_primalBoundaryLift (g₀ g₁ : ℝ → ℝ³) (s : ℝ) :
    ContDiff ℝ 2 (primalBoundaryLift g₀ g₁ s) :=
  (contDiff_psi0.smul contDiff_const).add (contDiff_psi1.smul contDiff_const)

lemma curveAccel_primalBoundaryLift (g₀ g₁ : ℝ → ℝ³) (s : ℝ) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    curveAccel (primalBoundaryLift g₀ g₁ s) t = (1 - t) • g₀ s + t • g₁ s := by
  have hC2 := contDiff_primalBoundaryLift g₀ g₁ s
  rw [curveAccel_eq_deriv_deriv_of_contDiff ht hC2]
  have hd1 : deriv (primalBoundaryLift g₀ g₁ s) =
      fun x ↦ deriv psi0 x • g₀ s + deriv psi1 x • g₁ s := funext fun x ↦ by
    have h := (((contDiff_psi0.differentiable (by norm_num) x).hasDerivAt.smul_const (g₀ s)).add
      ((contDiff_psi1.differentiable (by norm_num) x).hasDerivAt.smul_const (g₁ s)))
    exact h.deriv
  rw [hd1]
  have hd0_diff : DifferentiableAt ℝ (deriv psi0) t :=
    (((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.comp
      (contDiff_psi0.fderiv_right (m := 1) (by norm_num))).differentiable one_ne_zero) t
  have hd1_diff : DifferentiableAt ℝ (deriv psi1) t :=
    (((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.comp
      (contDiff_psi1.fderiv_right (m := 1) (by norm_num))).differentiable one_ne_zero) t
  have h : HasDerivAt (fun x ↦ deriv psi0 x • g₀ s + deriv psi1 x • g₁ s)
      (deriv (deriv psi0) t • g₀ s + deriv (deriv psi1) t • g₁ s) t :=
    (hd0_diff.hasDerivAt.smul_const (g₀ s)).add (hd1_diff.hasDerivAt.smul_const (g₁ s))
  rw [h.deriv, deriv_deriv_psi0, deriv_deriv_psi1]

lemma lipschitzOnWith_primalBoundaryLift (g₀ g₁ : ℝ → ℝ³) (s : ℝ) :
    LipschitzOnWith (‖g₀ s‖ + ‖g₁ s‖).toNNReal (primalBoundaryLift g₀ g₁ s) (Set.Icc 0 1) := by
  rw [lipschitzOnWith_iff_norm_sub_le]
  intro x hx y hy
  have h0 := lipschitzOnWith_one_psi0.norm_sub_le hx hy
  have h1 := lipschitzOnWith_one_psi1.norm_sub_le hx hy
  rw [NNReal.coe_one, one_mul, Real.norm_eq_abs, Real.norm_eq_abs] at h0 h1
  have hsplit : primalBoundaryLift g₀ g₁ s x - primalBoundaryLift g₀ g₁ s y =
      (psi0 x - psi0 y) • g₀ s + (psi1 x - psi1 y) • g₁ s := by
    simp only [primalBoundaryLift]; module
  rw [hsplit]
  have htri : ‖(psi0 x - psi0 y) • g₀ s + (psi1 x - psi1 y) • g₁ s‖ ≤
      |psi0 x - psi0 y| * ‖g₀ s‖ + |psi1 x - psi1 y| * ‖g₁ s‖ := by
    calc ‖(psi0 x - psi0 y) • g₀ s + (psi1 x - psi1 y) • g₁ s‖
        ≤ ‖(psi0 x - psi0 y) • g₀ s‖ + ‖(psi1 x - psi1 y) • g₁ s‖ := norm_add_le _ _
      _ = |psi0 x - psi0 y| * ‖g₀ s‖ + |psi1 x - psi1 y| * ‖g₁ s‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
  have hmul : |psi0 x - psi0 y| * ‖g₀ s‖ + |psi1 x - psi1 y| * ‖g₁ s‖ ≤
      (‖g₀ s‖ + ‖g₁ s‖) * |x - y| := by
    have ha := mul_le_mul_of_nonneg_right h0 (norm_nonneg (g₀ s))
    have hb := mul_le_mul_of_nonneg_right h1 (norm_nonneg (g₁ s))
    linarith
  rw [Real.norm_eq_abs]
  exact (htri.trans hmul).trans
    (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal _) (abs_nonneg _))

lemma hasDerivAt_primalBoundaryLift {g₀ g₁ : ℝ → ℝ³} {ε s t : ℝ}
    (hg₀ : HasDerivAt g₀ (-ε • g₀ s) s) (hg₁ : HasDerivAt g₁ (-ε • g₁ s) s) :
    HasDerivAt (fun s' ↦ primalBoundaryLift g₀ g₁ s' t)
      ((-ε * psi0 t) • g₀ s + (-ε * psi1 t) • g₁ s) s := by
  have h := (hg₀.const_smul (psi0 t)).add (hg₁.const_smul (psi1 t))
  refine h.congr_deriv ?_
  rw [smul_smul, smul_smul, mul_comm (psi0 t), mul_comm (psi1 t)]

/-- Explicit $7$-term time-step choice for `pdhgPde_local_step_on_set` and all required contraction
and barrier inequalities. -/
lemma pdhgPde_choose_T_explicit (ε M_lam₀ M_φ M_F M_g L_F : ℝ)
    (hM_lam₀_nn : 0 ≤ M_lam₀) (hM_φ_nn : 0 ≤ M_φ) (hM_F_nn : 0 ≤ M_F)
    (hM_g_nn : 0 ≤ M_g) (hL_F_nn : 0 ≤ L_F) :
    let T : ℝ := min 1 (min (1 / (2 * (|ε| + 1))) (min (1 / (16 * (|ε| * M_lam₀ + 1)))
      (min (1 / (4 * (Real.exp |ε| * M_φ + 1))) (min (1 / (2 * (M_F + 1)))
        (min (1 / (2 * (Real.exp |ε| * M_g + 1))) (1 / (2 * (L_F + 1))))))))
    0 < T ∧ T ≤ 1 ∧
      Real.exp (|ε| * T) * (2 * M_lam₀) ≤ 2 * M_lam₀ + 1 / 4 ∧
      Real.exp (|ε| * T) * M_lam₀ ≤ M_lam₀ + 1 / 4 ∧
      T * Real.exp |ε| * M_φ ≤ 1 / 4 ∧
      M_F * T ≤ 1 / 2 ∧
      T * Real.exp |ε| * M_g ≤ 1 / 2 ∧
      L_F * T ≤ 1 / 2 := by
  intro T
  have mul_inv_bd : ∀ {a b T' : ℝ}, 0 ≤ a → 0 < b → 0 ≤ T' →
      T' ≤ 1 / (b * (a + 1)) → T' * a ≤ 1 / b := fun {a b T'} ha hb hT' hle ↦ by
    have hpos : 0 < b * (a + 1) := mul_pos hb (by linarith)
    have h1 : T' * (b * (a + 1)) ≤ 1 := (le_div_iff₀ hpos).mp hle
    have h2 : T' * (b * a) ≤ T' * (b * (a + 1)) := by nlinarith
    exact (le_div_iff₀ hb).mpr (by linarith)
  have hT_pos : 0 < T := by
    refine lt_min one_pos (lt_min (div_pos one_pos (mul_pos two_pos (by positivity)))
      (lt_min (div_pos one_pos (mul_pos (by norm_num) (by positivity)))
        (lt_min (div_pos one_pos (mul_pos (by norm_num)
            (add_pos_of_nonneg_of_pos (mul_nonneg (Real.exp_pos _).le hM_φ_nn) one_pos)))
          (lt_min (div_pos one_pos (mul_pos two_pos (by linarith)))
            (lt_min (div_pos one_pos (mul_pos two_pos
                (add_pos_of_nonneg_of_pos (mul_nonneg (Real.exp_pos _).le hM_g_nn) one_pos)))
              (div_pos one_pos (mul_pos two_pos (by linarith))))))))
  have hT_1 : T ≤ 1 := min_le_left _ _
  have hT_2 : T ≤ 1 / (2 * (|ε| + 1)) := (min_le_right _ _).trans (min_le_left _ _)
  have hT_3 : T ≤ 1 / (16 * (|ε| * M_lam₀ + 1)) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hT_4 : T ≤ 1 / (4 * (Real.exp |ε| * M_φ + 1)) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _)))
  have hT_5 : T ≤ 1 / (2 * (M_F + 1)) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _))))
  have hT_6 : T ≤ 1 / (2 * (Real.exp |ε| * M_g + 1)) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))
  have hT_7 : T ≤ 1 / (2 * (L_F + 1)) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))))
  have h_epsT : |ε| * T ≤ 1 / 2 := by
    rw [mul_comm]
    exact mul_inv_bd (abs_nonneg ε) two_pos hT_pos.le hT_2
  have hexp_bd : Real.exp (|ε| * T) ≤ 1 + 2 * (|ε| * T) :=
    exp_le_one_add_two_mul (mul_nonneg (abs_nonneg _) hT_pos.le) h_epsT
  have h_epsM : |ε| * M_lam₀ * T ≤ 1 / 16 := by
    rw [mul_comm (|ε| * M_lam₀) T]
    exact mul_inv_bd (mul_nonneg (abs_nonneg _) hM_lam₀_nn) (by norm_num) hT_pos.le hT_3
  refine ⟨hT_pos, hT_1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h1 : Real.exp (|ε| * T) * (2 * M_lam₀) ≤ (1 + 2 * (|ε| * T)) * (2 * M_lam₀) :=
      mul_le_mul_of_nonneg_right hexp_bd (by linarith)
    nlinarith
  · have h1 : Real.exp (|ε| * T) * M_lam₀ ≤ (1 + 2 * (|ε| * T)) * M_lam₀ :=
      mul_le_mul_of_nonneg_right hexp_bd hM_lam₀_nn
    nlinarith
  · rw [mul_assoc]
    exact mul_inv_bd (mul_nonneg (Real.exp_pos _).le hM_φ_nn) (by norm_num) hT_pos.le hT_4
  · rw [mul_comm]
    exact mul_inv_bd hM_F_nn two_pos hT_pos.le hT_5
  · rw [mul_assoc]
    exact mul_inv_bd (mul_nonneg (Real.exp_pos _).le hM_g_nn) two_pos hT_pos.le hT_6
  · rw [mul_comm]
    exact mul_inv_bd hL_F_nn two_pos hT_pos.le hT_7

end Papers.arxiv_2601_23244
