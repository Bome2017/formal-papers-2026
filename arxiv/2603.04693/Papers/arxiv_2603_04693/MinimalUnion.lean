module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Su Gao, Steve Jackson, "On regulated
   partitions", arXiv:2603.04693 (arXiv:2603.04693v1), https://arxiv.org/abs/2603.04693v1. Original
   paper copyright (c) 2026 Su Gao, Steve Jackson, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of CC BY
   4.0; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Topology.Homeomorph.Defs
public import Papers.arxiv_2603_04693.MinimalTree

import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Constructions
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Unions of Subfamilies of Minimal Locally Regulated Partitions

Formalizes Theorem `\label{union}` from Section 3 of Su Gao and Steve Jackson,
*On regulated partitions* (`arXiv:2603.04693v1`): for any minimal locally regulated partition
$\mathcal{P}$ of an $n$-dimensional rectangle $R$ about $x \in \mathrm{Int}(R)$ and any nonempty
subfamily $\mathcal{A} \subseteq \mathcal{P}$, the union $\bigcup \mathcal{A}$ is homeomorphic to
$[-1, 1]^n$ (and hence to an $n$-dimensional rectangle in $\mathbb{R}^n$).

## Proof strategy

We prove a stronger support-respecting pair statement on `unitBox n` by strong induction on the
boundary rank `boundaryRank Ps 0`: for any nonempty proper subfamily `A ⊂ Ps`, there exist a
coordinate `c ∈ boundaryVecs Ps 0` and a self-homeomorphism `Φ` of `Box.Icc (unitBox n)` moving
only coordinates in `boundaryVecs Ps 0` that maps `⋃ Q ∈ A, Box.Icc Q` onto
`{y ∈ Box.Icc (unitBox n) | y c ≤ 0}`. Splitting along the root coordinate `j₀ = idx 0` of the
tree representation (`thm:minimalrep`) yields orthogonal minimal projections on the two sides of
`y j₀ = 0`, whose disjoint supports let the two inductive self-homeomorphisms commute and reduce the
inductive step to explicit positively 1-homogeneous homeomorphisms of `Fin 2 → ℝ` and `Fin 3 → ℝ`
radialized to preserve the `L∞` norm `‖·‖`.

## Source correspondence

- `RegulatedPartitions20260304.tex` (`arXiv:2603.04693v1`),
  Section 3: `\label{union}`.
-/

public section

namespace Papers.arxiv_2603_04693

open BoxIntegral Set Filter

/-! ### 1. Positively 1-Homogeneous Radialization on `Fin d → ℝ` -/

section RadialHomeomorphisms

private noncomputable def radializeFun {d : ℕ} (H : (Fin d → ℝ) ≃ₜ (Fin d → ℝ))
    (v : Fin d → ℝ) : Fin d → ℝ :=
  by classical exact if v = 0 then 0 else (‖v‖ / ‖H v‖) • H v

private lemma radializeFun_zero {d : ℕ} (H : (Fin d → ℝ) ≃ₜ (Fin d → ℝ)) :
    radializeFun H 0 = 0 := by
  classical simp [radializeFun]

private lemma radializeFun_ne_zero {d : ℕ} (H : (Fin d → ℝ) ≃ₜ (Fin d → ℝ))
    {v : Fin d → ℝ} (hv : v ≠ 0) :
    radializeFun H v = (‖v‖ / ‖H v‖) • H v := by
  classical simp [radializeFun, hv]

private lemma radializeFun_norm {d : ℕ} (H : (Fin d → ℝ) ≃ₜ (Fin d → ℝ)) (h0 : H 0 = 0)
    (v : Fin d → ℝ) : ‖radializeFun H v‖ = ‖v‖ := by
  by_cases hv : v = 0
  · subst hv; simp [radializeFun_zero]
  · rw [radializeFun_ne_zero H hv, norm_smul, Real.norm_eq_abs]
    have hqpos : 0 < ‖H v‖ := norm_pos_iff.mpr fun h ↦ hv (H.injective (h.trans h0.symm))
    rw [abs_of_nonneg (div_nonneg (norm_nonneg v) hqpos.le), div_mul_cancel₀ _ hqpos.ne']

private lemma continuous_radializeFun {d : ℕ} (H : (Fin d → ℝ) ≃ₜ (Fin d → ℝ)) (h0 : H 0 = 0) :
    Continuous (radializeFun H) := by
  rw [continuous_iff_continuousAt]
  intro v₀
  by_cases hv₀ : v₀ = 0
  · subst hv₀
    rw [ContinuousAt, radializeFun_zero, tendsto_zero_iff_norm_tendsto_zero]
    rw [show (fun v ↦ ‖radializeFun H v‖) = fun v ↦ ‖v‖ from funext (radializeFun_norm H h0)]
    simpa using (continuous_norm.continuousAt (x := (0 : Fin d → ℝ))).tendsto
  · have hqne : ‖H v₀‖ ≠ 0 := norm_ne_zero_iff.mpr fun h ↦ hv₀ (H.injective (h.trans h0.symm))
    have hcont : ContinuousAt (fun v : Fin d → ℝ ↦ (‖v‖ / ‖H v‖) • H v) v₀ :=
      (continuous_norm.continuousAt.div
        (continuous_norm.comp H.continuous).continuousAt hqne).smul H.continuous.continuousAt
    refine hcont.congr ?_
    filter_upwards [isOpen_ne.mem_nhds hv₀] with v hv
    exact (radializeFun_ne_zero H hv).symm

private lemma radializeFun_left_inv {d : ℕ} (F : (Fin d → ℝ) ≃ₜ (Fin d → ℝ))
    (h0 : F 0 = 0) (hsymm : ∀ {c : ℝ}, 0 ≤ c → ∀ w, F.symm (c • w) = c • F.symm w)
    (v : Fin d → ℝ) : radializeFun F.symm (radializeFun F v) = v := by
  by_cases hv : v = 0
  · subst hv; simp [radializeFun_zero]
  · have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have hqpos : 0 < ‖F v‖ := norm_pos_iff.mpr fun h ↦ hv (F.injective (h.trans h0.symm))
    have hrpos : 0 < ‖v‖ / ‖F v‖ := div_pos hvpos hqpos
    have hyne : radializeFun F v ≠ 0 := fun h ↦
      hvpos.ne' (by rw [← radializeFun_norm F h0 v, h, norm_zero])
    rw [radializeFun_ne_zero F.symm hyne, radializeFun_norm F h0 v, radializeFun_ne_zero F hv,
      hsymm hrpos.le, F.symm_apply_apply, norm_smul, Real.norm_eq_abs, abs_of_pos hrpos, smul_smul]
    have h1 : ‖v‖ / (‖v‖ / ‖F v‖ * ‖v‖) * (‖v‖ / ‖F v‖) = 1 := by
      field_simp [hvpos.ne', hqpos.ne']
    rw [h1, one_smul]

private noncomputable def radializeHomeo {d : ℕ} (H : (Fin d → ℝ) ≃ₜ (Fin d → ℝ))
    (hH : ∀ {c : ℝ}, 0 ≤ c → ∀ v, H (c • v) = c • H v) :
    (Fin d → ℝ) ≃ₜ (Fin d → ℝ) where
  toFun := radializeFun H
  invFun := radializeFun H.symm
  left_inv := radializeFun_left_inv H (by simpa using hH le_rfl 0) fun hc w ↦
    H.injective (by rw [H.apply_symm_apply, hH hc, H.apply_symm_apply])
  right_inv := radializeFun_left_inv H.symm
    (by
      have h0 : H 0 = 0 := by simpa using hH le_rfl 0
      calc H.symm 0 = H.symm (H 0) := by rw [h0]
      _ = 0 := H.symm_apply_apply 0)
    (fun hc u ↦ by simpa using hH hc u)
  continuous_toFun := continuous_radializeFun H (by simpa using hH le_rfl 0)
  continuous_invFun := continuous_radializeFun H.symm (by
    have h0 : H 0 = 0 := by simpa using hH le_rfl 0
    calc H.symm 0 = H.symm (H 0) := by rw [h0]
    _ = 0 := H.symm_apply_apply 0)

private lemma radializeHomeo_norm {d : ℕ} (H : (Fin d → ℝ) ≃ₜ (Fin d → ℝ))
    (hH : ∀ {c : ℝ}, 0 ≤ c → ∀ v, H (c • v) = c • H v) (v : Fin d → ℝ) :
    ‖radializeHomeo H hH v‖ = ‖v‖ :=
  radializeFun_norm H (by simpa using hH le_rfl 0) v

private lemma radializeHomeo_coord_nonpos_iff {d : ℕ} (H : (Fin d → ℝ) ≃ₜ (Fin d → ℝ))
    (hH : ∀ {c : ℝ}, 0 ≤ c → ∀ v, H (c • v) = c • H v) (v : Fin d → ℝ) (i : Fin d) :
    radializeHomeo H hH v i ≤ 0 ↔ H v i ≤ 0 := by
  have h0 : H 0 = 0 := by simpa using hH le_rfl 0
  by_cases hv : v = 0
  · subst hv; change radializeFun H 0 i ≤ 0 ↔ _; rw [radializeFun_zero, h0]
  · change radializeFun H v i ≤ 0 ↔ _
    rw [radializeFun_ne_zero H hv, Pi.smul_apply, smul_eq_mul]
    have hrpos : 0 < ‖v‖ / ‖H v‖ := div_pos (norm_pos_iff.mpr hv)
      (norm_pos_iff.mpr fun h ↦ hv (H.injective (h.trans h0.symm)))
    exact ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩

private lemma radializeHomeo_coord_neg_iff {d : ℕ} (H : (Fin d → ℝ) ≃ₜ (Fin d → ℝ))
    (hH : ∀ {c : ℝ}, 0 ≤ c → ∀ v, H (c • v) = c • H v) (v : Fin d → ℝ) (i : Fin d) :
    radializeHomeo H hH v i < 0 ↔ H v i < 0 := by
  have h0 : H 0 = 0 := by simpa using hH le_rfl 0
  by_cases hv : v = 0
  · subst hv; change radializeFun H 0 i < 0 ↔ _; rw [radializeFun_zero, h0]
  · change radializeFun H v i < 0 ↔ _
    rw [radializeFun_ne_zero H hv, Pi.smul_apply, smul_eq_mul]
    have hrpos : 0 < ‖v‖ / ‖H v‖ := div_pos (norm_pos_iff.mpr hv)
      (norm_pos_iff.mpr fun h ↦ hv (H.injective (h.trans h0.symm)))
    exact ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩

/-! ### 2. Explicit 2D Quadrant and 3D Twisted-Half Homeomorphisms -/

private def quadConeFwd (v : Fin 2 → ℝ) (i : Fin 2) : ℝ :=
  if i = 0 then max (-v 0) (v 1) else v 0 + v 1

private def quadConeInv (w : Fin 2 → ℝ) (i : Fin 2) : ℝ :=
  if i = 0 then max (w 1) 0 - w 0 else min (w 1) 0 + w 0

private def quadConeHomeo : (Fin 2 → ℝ) ≃ₜ (Fin 2 → ℝ) where
  toFun := quadConeFwd
  invFun := quadConeInv
  left_inv v := funext fun i ↦ by
    fin_cases i
    · change max (v 0 + v 1) 0 - max (-v 0) (v 1) = v 0
      rcases le_total 0 (v 0 + v 1) with h | h
      · rw [max_eq_left h, max_eq_right (by linarith)]; ring
      · rw [max_eq_right h, max_eq_left (by linarith)]; ring
    · change min (v 0 + v 1) 0 + max (-v 0) (v 1) = v 1
      rcases le_total 0 (v 0 + v 1) with h | h
      · rw [min_eq_right h, max_eq_right (by linarith)]; ring
      · rw [min_eq_left h, max_eq_left (by linarith)]; ring
  right_inv w := funext fun i ↦ by
    fin_cases i
    · change max (-(max (w 1) 0 - w 0)) (min (w 1) 0 + w 0) = w 0
      rcases le_total 0 (w 1) with h | h
      · rw [max_eq_left h, min_eq_right h, max_eq_right (by linarith)]; ring
      · rw [max_eq_right h, min_eq_left h, max_eq_left (by linarith)]; ring
    · change (max (w 1) 0 - w 0) + (min (w 1) 0 + w 0) = w 1
      rcases le_total 0 (w 1) with h | h
      · rw [max_eq_left h, min_eq_right h]; ring
      · rw [max_eq_right h, min_eq_left h]; ring
  continuous_toFun := continuous_pi fun i ↦ by
    fin_cases i
    · exact (continuous_apply 0).neg.max (continuous_apply 1)
    · exact (continuous_apply 0).add (continuous_apply 1)
  continuous_invFun := continuous_pi fun i ↦ by
    fin_cases i
    · exact ((continuous_apply 1).max continuous_const).sub (continuous_apply 0)
    · exact ((continuous_apply 1).min continuous_const).add (continuous_apply 0)

private lemma quadConeHomeo_smul {c : ℝ} (hc : 0 ≤ c) (v : Fin 2 → ℝ) :
    quadConeHomeo (c • v) = c • quadConeHomeo v := funext fun i ↦ by
  fin_cases i
  · change max (-(c * v 0)) (c * v 1) = c * max (-v 0) (v 1)
    rw [← mul_neg, ← mul_max_of_nonneg _ _ hc]
  · change c * v 0 + c * v 1 = c * (v 0 + v 1); ring

private noncomputable def quadCubeHomeo : (Fin 2 → ℝ) ≃ₜ (Fin 2 → ℝ) :=
  radializeHomeo quadConeHomeo quadConeHomeo_smul

private lemma quadCubeHomeo_norm (v : Fin 2 → ℝ) : ‖quadCubeHomeo v‖ = ‖v‖ :=
  radializeHomeo_norm quadConeHomeo quadConeHomeo_smul v

private lemma quadCubeHomeo_zero_nonpos_iff (v : Fin 2 → ℝ) :
    quadCubeHomeo v 0 ≤ 0 ↔ 0 ≤ v 0 ∧ v 1 ≤ 0 := by
  refine (radializeHomeo_coord_nonpos_iff quadConeHomeo quadConeHomeo_smul v 0).trans ?_
  change max (-v 0) (v 1) ≤ 0 ↔ _
  simp [max_le_iff]

private lemma quadCubeHomeo_zero_neg_iff (v : Fin 2 → ℝ) :
    quadCubeHomeo v 0 < 0 ↔ 0 < v 0 ∧ v 1 < 0 := by
  refine (radializeHomeo_coord_neg_iff quadConeHomeo quadConeHomeo_smul v 0).trans ?_
  change max (-v 0) (v 1) < 0 ↔ _
  simp [max_lt_iff]

private noncomputable def shear3D (x y : ℝ) : ℝ :=
  if x = 0 ∧ y = 0 then 0 else -(x * y) / (|x| + |y|)

private lemma shear3D_zero_right (x : ℝ) : shear3D x 0 = 0 := by
  unfold shear3D; split_ifs <;> simp

private lemma shear3D_neg_right (x y : ℝ) : shear3D x (-y) = -shear3D x y := by
  unfold shear3D
  by_cases h : x = 0 ∧ y = 0
  · obtain ⟨rfl, rfl⟩ := h; simp
  · have h' : ¬ (x = 0 ∧ -y = 0) := fun ⟨hx, hy⟩ ↦ h ⟨hx, neg_eq_zero.mp hy⟩
    rw [ite_eq_right_iff.mpr (fun ha ↦ absurd ha h'),
      ite_eq_right_iff.mpr (fun ha ↦ absurd ha h), abs_neg]; ring

private lemma shear3D_smul {c : ℝ} (hc : 0 ≤ c) (x y : ℝ) :
    shear3D (c * x) (c * y) = c * shear3D x y := by
  unfold shear3D
  rcases eq_or_lt_of_le hc with rfl | hcpos
  · simp
  · by_cases h : x = 0 ∧ y = 0
    · obtain ⟨rfl, rfl⟩ := h; simp
    · have h' : ¬ (c * x = 0 ∧ c * y = 0) := fun ⟨h1, h2⟩ ↦
        h ⟨(mul_eq_zero.mp h1).resolve_left hcpos.ne', (mul_eq_zero.mp h2).resolve_left hcpos.ne'⟩
      have hden : |x| + |y| ≠ 0 := fun h0 ↦ by
        have hx0 : |x| = 0 := by linarith [abs_nonneg x, abs_nonneg y]
        have hy0 : |y| = 0 := by linarith [abs_nonneg x, abs_nonneg y]
        exact h ⟨abs_eq_zero.mp hx0, abs_eq_zero.mp hy0⟩
      rw [ite_eq_right_iff.mpr (fun ha ↦ absurd ha h'),
        ite_eq_right_iff.mpr (fun ha ↦ absurd ha h), abs_mul, abs_mul, abs_of_pos hcpos]
      field_simp [hcpos.ne', hden]

private lemma abs_shear3D_le (x y : ℝ) : |shear3D x y| ≤ |x| := by
  unfold shear3D
  split_ifs with h
  · simp
  · have hden : 0 < |x| + |y| := by
      rcases not_and_or.mp h with hx | hy
      · linarith [abs_pos.mpr hx, abs_nonneg y]
      · linarith [abs_nonneg x, abs_pos.mpr hy]
    rw [abs_div, abs_neg, abs_mul, abs_of_pos hden, div_le_iff₀ hden]
    nlinarith [abs_nonneg x, abs_nonneg y]

private lemma continuous_shear3D : Continuous fun p : ℝ × ℝ ↦ shear3D p.1 p.2 := by
  rw [continuous_iff_continuousAt]
  intro p₀
  by_cases hp₀ : p₀ = (0, 0)
  · subst hp₀
    rw [ContinuousAt, shear3D_zero_right, tendsto_zero_iff_norm_tendsto_zero]
    have hlim : Tendsto (fun p : ℝ × ℝ ↦ |p.1|) (nhds (0, 0)) (nhds 0) :=
      ((continuous_abs.comp continuous_fst).continuousAt
        (x := ((0 : ℝ), (0 : ℝ)))).tendsto.mono_right (le_of_eq (congr_arg nhds abs_zero))
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun p ↦ ?_) hlim
    simpa [Real.norm_eq_abs] using abs_shear3D_le p.1 p.2
  · have hden : |p₀.1| + |p₀.2| ≠ 0 := fun h0 ↦ hp₀ (Prod.ext
      (abs_eq_zero.mp (by linarith [abs_nonneg p₀.1, abs_nonneg p₀.2]))
      (abs_eq_zero.mp (by linarith [abs_nonneg p₀.1, abs_nonneg p₀.2])))
    have hcont : ContinuousAt (fun p : ℝ × ℝ ↦ -(p.1 * p.2) / (|p.1| + |p.2|)) p₀ :=
      (continuous_fst.mul continuous_snd).neg.continuousAt.div
        ((continuous_abs.comp continuous_fst).add
          (continuous_abs.comp continuous_snd)).continuousAt hden
    refine hcont.congr ?_
    filter_upwards [isOpen_ne.mem_nhds hp₀] with p hp
    have hnot : ¬ (p.1 = 0 ∧ p.2 = 0) := fun ⟨h1, h2⟩ ↦ hp (Prod.ext h1 h2)
    unfold shear3D; rw [ite_eq_right_iff.mpr (fun ha ↦ absurd ha hnot)]

private lemma shear3D_strictAnti_of_pos {y : ℝ} (hy : 0 < y) : StrictAnti fun x ↦ shear3D x y := by
  intro x₁ x₂ hlt; dsimp only
  have h1 : ¬ (x₁ = 0 ∧ y = 0) := fun h ↦ hy.ne' h.2
  have h2 : ¬ (x₂ = 0 ∧ y = 0) := fun h ↦ hy.ne' h.2
  unfold shear3D
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h2), ite_eq_right_iff.mpr (fun h ↦ absurd h h1)]
  have hd1 : 0 < |x₁| + |y| := by linarith [abs_nonneg x₁, abs_pos.mpr hy.ne']
  have hd2 : 0 < |x₂| + |y| := by linarith [abs_nonneg x₂, abs_pos.mpr hy.ne']
  rw [div_lt_div_iff₀ hd2 hd1, abs_of_pos hy]
  have hy2 : 0 < y * y := mul_pos hy hy
  rcases le_total 0 x₁ with hx1 | hx1 <;> rcases le_total 0 x₂ with hx2 | hx2
  · rw [abs_of_nonneg hx1, abs_of_nonneg hx2]; nlinarith
  · linarith
  · rw [abs_of_nonpos hx1, abs_of_nonneg hx2]
    rcases lt_or_eq_of_le hx1 with hx1' | rfl
    · nlinarith [mul_neg_of_neg_of_pos hx1' hy, mul_nonneg hx2 hy.le]
    · nlinarith
  · rw [abs_of_nonpos hx1, abs_of_nonpos hx2]; nlinarith

private noncomputable def phi3D (t' y : ℝ) : ℝ :=
  if |y| / 2 ≤ t' then -y
  else if t' ≤ -(|y| / 2) then y
  else -(t' * y) / (|y| - |t'|)

private lemma phi3D_zero_right (t' : ℝ) : phi3D t' 0 = 0 := by
  unfold phi3D; split_ifs <;> simp

private lemma phi3D_neg_neg (t' y : ℝ) : phi3D (-t') (-y) = phi3D t' y := by
  unfold phi3D; rw [abs_neg, abs_neg]
  by_cases h1 : |y| / 2 ≤ t'
  · by_cases h0 : y = 0
    · subst h0; simp
    · have hypos : 0 < |y| := abs_pos.mpr h0
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd h1 h),
        ite_eq_right_iff.mpr (fun h ↦ by linarith),
        ite_eq_left_iff.mpr (fun h ↦ by linarith)]
  · by_cases h2 : t' ≤ -(|y| / 2)
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1), ite_eq_left_iff.mpr (fun h ↦ absurd h2 h),
        ite_eq_left_iff.mpr (fun h ↦ by linarith), neg_neg]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1), ite_eq_right_iff.mpr (fun h ↦ absurd h h2),
        ite_eq_right_iff.mpr (fun h ↦ by linarith), ite_eq_right_iff.mpr (fun h ↦ by linarith)]
      ring

private lemma phi3D_smul {c : ℝ} (hc : 0 ≤ c) (t' y : ℝ) :
    phi3D (c * t') (c * y) = c * phi3D t' y := by
  rcases eq_or_lt_of_le hc with rfl | hcpos
  · simp [phi3D_zero_right]
  · unfold phi3D; rw [abs_mul, abs_mul, abs_of_pos hcpos]
    have h1 : c * |y| / 2 ≤ c * t' ↔ |y| / 2 ≤ t' := by
      rw [mul_div_assoc]; exact mul_le_mul_iff_right₀ hcpos
    have h2 : c * t' ≤ -(c * |y| / 2) ↔ t' ≤ -(|y| / 2) := by
      rw [mul_div_assoc, ← mul_neg]; exact mul_le_mul_iff_right₀ hcpos
    by_cases ha : |y| / 2 ≤ t'
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd (h1.mpr ha) h),
        ite_eq_left_iff.mpr (fun h ↦ absurd ha h)]; ring
    · by_cases hb : t' ≤ -(|y| / 2)
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd (h1.mp h) ha),
          ite_eq_left_iff.mpr (fun h ↦ absurd (h2.mpr hb) h),
          ite_eq_right_iff.mpr (fun h ↦ absurd h ha), ite_eq_left_iff.mpr (fun h ↦ absurd hb h)]
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd (h1.mp h) ha),
          ite_eq_right_iff.mpr (fun h ↦ absurd (h2.mp h) hb),
          ite_eq_right_iff.mpr (fun h ↦ absurd h ha), ite_eq_right_iff.mpr (fun h ↦ absurd h hb)]
        have hden : |y| - |t'| ≠ 0 := by
          have : |t'| < |y| / 2 := abs_lt.mpr ⟨by linarith, by linarith⟩
          linarith [abs_nonneg y]
        field_simp [hcpos.ne', hden]

private lemma abs_phi3D_le (t' y : ℝ) : |phi3D t' y| ≤ |y| := by
  unfold phi3D
  split_ifs with h1 h2
  · rw [abs_neg]
  · exact le_rfl
  · have hlt : |t'| < |y| / 2 := abs_lt.mpr ⟨by linarith, by linarith⟩
    have hden : 0 < |y| - |t'| := by linarith [abs_nonneg t']
    rw [abs_div, abs_neg, abs_mul, abs_of_pos hden, div_le_iff₀ hden]
    nlinarith [abs_nonneg y]

private lemma phi3D_eq_clamped {t' y : ℝ} (hy : y ≠ 0) :
    let u := max (-(|y| / 2)) (min (|y| / 2) t')
    phi3D t' y = -(u * y) / (|y| - |u|) := by
  intro u
  have hypos : 0 < |y| := abs_pos.mpr hy
  unfold phi3D
  by_cases h1 : |y| / 2 ≤ t'
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd h1 h)]
    have hu : u = |y| / 2 := by
      dsimp only [u]; rw [min_eq_left h1, max_eq_right (by linarith)]
    rw [hu, abs_of_pos (div_pos hypos two_pos)]; field_simp [hypos.ne']; ring
  · by_cases h2 : t' ≤ -(|y| / 2)
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1), ite_eq_left_iff.mpr (fun h ↦ absurd h2 h)]
      have hu : u = -(|y| / 2) := by
        dsimp only [u]; rw [min_eq_right (by linarith), max_eq_left (by linarith)]
      rw [hu, abs_neg, abs_of_pos (div_pos hypos two_pos)]; field_simp [hypos.ne']; ring
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1), ite_eq_right_iff.mpr (fun h ↦ absurd h h2)]
      have hu : u = t' := by
        dsimp only [u]; rw [min_eq_right (by linarith), max_eq_right (by linarith)]
      rw [hu]

private lemma continuous_phi3D : Continuous fun p : ℝ × ℝ ↦ phi3D p.1 p.2 := by
  rw [continuous_iff_continuousAt]
  intro p₀
  by_cases hy : p₀.2 = 0
  · rw [ContinuousAt, hy, phi3D_zero_right, tendsto_zero_iff_norm_tendsto_zero]
    have hlim : Tendsto (fun p : ℝ × ℝ ↦ |p.2|) (nhds p₀) (nhds 0) := by
      rw [← abs_zero, ← hy]
      exact ((continuous_abs.comp continuous_snd).continuousAt (x := p₀)).tendsto
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun p ↦ ?_) hlim
    simpa [Real.norm_eq_abs] using abs_phi3D_le p.1 p.2
  · let u : ℝ × ℝ → ℝ := fun p ↦ max (-(|p.2| / 2)) (min (|p.2| / 2) p.1)
    have hu_cont : Continuous u :=
      (((continuous_abs.comp continuous_snd).div_const 2).neg).max
        (((continuous_abs.comp continuous_snd).div_const 2).min continuous_fst)
    have hden : |p₀.2| - |u p₀| ≠ 0 := by
      have hypos : 0 < |p₀.2| := abs_pos.mpr hy
      have hule : |u p₀| ≤ |p₀.2| / 2 := abs_le.mpr
        ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
      linarith
    have hcont : ContinuousAt (fun p : ℝ × ℝ ↦ -(u p * p.2) / (|p.2| - |u p|)) p₀ :=
      (hu_cont.mul continuous_snd).neg.continuousAt.div
        ((continuous_abs.comp continuous_snd).sub (continuous_abs.comp hu_cont)).continuousAt hden
    refine hcont.congr ?_
    filter_upwards [(isOpen_ne.preimage continuous_snd).mem_nhds hy] with p hp
    exact (phi3D_eq_clamped hp).symm

private lemma phi3D_shear3D_eq {x y : ℝ} (hxy : |x| ≤ |y|) :
    phi3D (shear3D x y) y = x := by
  by_cases hy0 : y = 0
  · subst hy0; simp only [abs_zero, abs_nonpos_iff] at hxy; rw [hxy, phi3D_zero_right]
  · have hypos : 0 < |y| := abs_pos.mpr hy0
    have hnot : ¬ (x = 0 ∧ y = 0) := fun h ↦ hy0 h.2
    have hsh : shear3D x y = -(x * y) / (|x| + |y|) := by
      unfold shear3D; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot)]
    rcases eq_or_lt_of_le hxy with heq | hlt
    · rcases abs_eq_abs.mp heq with rfl | rfl
      · have hs : shear3D x x = -(|x| / 2) := by
          rw [hsh, ← sq, ← sq_abs]; field_simp [hypos.ne']; ring
        rw [hs]; unfold phi3D
        rw [ite_eq_right_iff.mpr (fun h ↦ by linarith),
          ite_eq_left_iff.mpr (fun h ↦ absurd le_rfl h)]
      · have hs : shear3D (-y) y = |y| / 2 := by
          rw [hsh, abs_neg, neg_mul, neg_neg, ← sq, ← sq_abs]; field_simp [hypos.ne']; ring
        rw [hs]; unfold phi3D; rw [ite_eq_left_iff.mpr (fun h ↦ absurd le_rfl h)]
    · have hsum : 0 < |x| + |y| := by linarith [abs_nonneg x]
      have habs : |shear3D x y| < |y| / 2 := by
        rw [hsh, abs_div, abs_neg, abs_mul, abs_of_pos hsum, div_lt_div_iff₀ hsum two_pos]
        nlinarith [abs_nonneg x]
      have ⟨hgt, hlt'⟩ := abs_lt.mp habs
      unfold phi3D
      rw [ite_eq_right_iff.mpr (fun h ↦ by linarith), ite_eq_right_iff.mpr (fun h ↦ by linarith),
        hsh, abs_div, abs_neg, abs_mul, abs_of_pos hsum]
      have hden1 : |y| - |x| * |y| / (|x| + |y|) = |y| ^ 2 / (|x| + |y|) := by
        field_simp [hsum.ne']; ring
      rw [hden1]; field_simp [hsum.ne', hypos.ne']; rw [sq_abs]

private lemma phi3D_lt_of_pos {y t₁ t₂ : ℝ} (hy : 0 < y) (hlt : t₁ < t₂)
    (ht₁ : t₁ < y / 2) (ht₂ : -(y / 2) < t₂) :
    phi3D t₂ y < phi3D t₁ y := by
  have hyabs : |y| = y := abs_of_pos hy
  let u := fun t ↦ max (-(y / 2)) (min (y / 2) t)
  have hu : ∀ t, phi3D t y = -(u t * y) / (y - |u t|) := fun t ↦ by
    simpa only [hyabs, u] using phi3D_eq_clamped (t' := t) hy.ne'
  rw [hu t₂, hu t₁]
  have hu1 : u t₁ < u t₂ := by
    dsimp only [u]
    rcases le_total (-(y / 2)) t₁ with h1 | h1 <;> rcases le_total t₂ (y / 2) with h2 | h2
    · rw [min_eq_right ht₁.le, max_eq_right h1, min_eq_right h2, max_eq_right (by linarith)]
      exact hlt
    · rw [min_eq_right ht₁.le, max_eq_right h1, min_eq_left h2, max_eq_right (by linarith)]
      exact ht₁
    · rw [min_eq_right ht₁.le, max_eq_left h1, min_eq_right h2, max_eq_right ht₂.le]
      exact ht₂
    · rw [min_eq_right ht₁.le, max_eq_left h1, min_eq_left h2, max_eq_right (by linarith)]
      linarith
  have hle1 : |u t₁| ≤ y / 2 := abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hle2 : |u t₂| ≤ y / 2 := abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hd1 : 0 < y - |u t₁| := by linarith
  have hd2 : 0 < y - |u t₂| := by linarith
  rcases le_total 0 (u t₁) with ha | ha <;> rcases le_total 0 (u t₂) with hb | hb
  · rw [div_lt_div_iff₀ hd2 hd1, abs_of_nonneg ha, abs_of_nonneg hb]; nlinarith [mul_pos hy hy]
  · linarith
  · rcases lt_or_eq_of_le ha with ha' | ha'
    · exact lt_of_le_of_lt (div_nonpos_of_nonpos_of_nonneg (by nlinarith) hd2.le)
        (div_pos (by nlinarith) hd1)
    · exact lt_of_lt_of_le (div_neg_of_neg_of_pos (by nlinarith) hd2)
        (div_nonneg (by nlinarith) hd1.le)
  · rw [div_lt_div_iff₀ hd2 hd1, abs_of_nonpos ha, abs_of_nonpos hb]; nlinarith [mul_pos hy hy]

private lemma phi3D_antitone_of_pos {y : ℝ} (hy : 0 < y) : Antitone fun t' ↦ phi3D t' y := by
  intro t₁ t₂ hle; dsimp only
  rcases eq_or_lt_of_le hle with rfl | hlt
  · exact le_rfl
  · by_cases h1 : y / 2 ≤ t₁
    · have h2 : y / 2 ≤ t₂ := le_trans h1 hle
      unfold phi3D; rw [abs_of_pos hy, ite_eq_left_iff.mpr (fun h ↦ absurd h2 h),
        ite_eq_left_iff.mpr (fun h ↦ absurd h1 h)]
    · by_cases h2 : t₂ ≤ -(y / 2)
      · have h1' : t₁ ≤ -(y / 2) := le_trans hle h2
        unfold phi3D
        rw [abs_of_pos hy, ite_eq_right_iff.mpr (fun h ↦ by linarith),
          ite_eq_left_iff.mpr (fun h ↦ absurd h2 h),
          ite_eq_right_iff.mpr (fun h ↦ absurd h h1),
          ite_eq_left_iff.mpr (fun h ↦ absurd h1' h)]
      · exact (phi3D_lt_of_pos hy hlt (lt_of_not_ge h1) (lt_of_not_ge h2)).le

private lemma phi3D_monotone_of_neg {y : ℝ} (hy : y < 0) : Monotone fun t' ↦ phi3D t' y := by
  intro t₁ t₂ hle; dsimp only
  have h : phi3D (-t₁) (-y) ≤ phi3D (-t₂) (-y) :=
    phi3D_antitone_of_pos (neg_pos.mpr hy) (neg_le_neg hle)
  rwa [phi3D_neg_neg, phi3D_neg_neg] at h

private lemma twisted3D_iff_aux {t x y : ℝ} (ht : 0 < t) :
    x + y ≤ 0 ↔ x ≤ phi3D (t + shear3D x y) y := by
  rcases lt_trichotomy y 0 with hyneg | rfl | hypos
  · have hyabs : |y| = -y := abs_of_neg hyneg
    constructor
    · intro hxy
      by_cases hx : x ≤ y
      · linarith [(abs_le.mp (abs_phi3D_le (t + shear3D x y) y)).1]
      · have h1 : phi3D (shear3D x y) y = x :=
          phi3D_shear3D_eq (abs_le.mpr ⟨by linarith, by linarith⟩)
        have h2 := phi3D_monotone_of_neg hyneg (show shear3D x y ≤ t + shear3D x y by linarith)
        linarith
    · intro hle; linarith [(abs_le.mp (abs_phi3D_le (t + shear3D x y) y)).2]
  · rw [shear3D_zero_right, phi3D_zero_right, add_zero]
  · have hyabs : |y| = y := abs_of_pos hypos
    have hsy_neg : shear3D (-y) y = y / 2 := by
      have hnot : ¬ (-y = 0 ∧ y = 0) := fun h ↦ hypos.ne' h.2
      unfold shear3D; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot), abs_neg, hyabs]
      field_simp [hypos.ne']; ring
    have hsy_pos : shear3D y y = -(y / 2) := by
      have hnot : ¬ (y = 0 ∧ y = 0) := fun h ↦ hypos.ne' h.2
      unfold shear3D; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot), hyabs]
      field_simp [hypos.ne']; ring
    constructor
    · intro hxy
      have hs : y / 2 ≤ shear3D x y := by
        rw [← hsy_neg]
        rcases eq_or_lt_of_le (show x ≤ -y by linarith) with rfl | hlt
        · exact le_rfl
        · exact (shear3D_strictAnti_of_pos hypos hlt).le
      have hge : |y| / 2 ≤ t + shear3D x y := by rw [hyabs]; linarith
      unfold phi3D; rw [ite_eq_left_iff.mpr (fun h ↦ absurd hge h)]; linarith
    · intro hle; by_contra hgt; push Not at hgt
      by_cases hxy : y < x
      · linarith [(abs_le.mp (abs_phi3D_le (t + shear3D x y) y)).2]
      · have h1 : phi3D (shear3D x y) y = x :=
          phi3D_shear3D_eq (abs_le.mpr ⟨by linarith, by linarith⟩)
        have hs1 : shear3D x y < y / 2 := by
          rw [← hsy_neg]; exact shear3D_strictAnti_of_pos hypos (by linarith)
        have hs2 : -(y / 2) ≤ shear3D x y := by
          rw [← hsy_pos]
          rcases eq_or_lt_of_le (le_of_not_gt hxy) with rfl | hlt
          · exact le_rfl
          · exact (shear3D_strictAnti_of_pos hypos hlt).le
        have h2 := phi3D_lt_of_pos hypos (show shear3D x y < t + shear3D x y by linarith)
          hs1 (by linarith)
        linarith

private lemma twisted3D_iff (t u v : ℝ) :
    (0 ≤ t ∧ u ≤ 0) ∨ (t ≤ 0 ∧ v ≤ 0) ↔
      u + v ≤ phi3D (t + shear3D (u + v) (u - v)) (u - v) := by
  set x := u + v; set y := u - v
  have hxy1 : x + y ≤ 0 ↔ u ≤ 0 := by dsimp [x, y]; constructor <;> intro h <;> linarith
  have hxy2 : x - y ≤ 0 ↔ v ≤ 0 := by dsimp [x, y]; constructor <;> intro h <;> linarith
  rcases lt_trichotomy t 0 with htneg | rfl | htpos
  · have h1 : ((0 ≤ t ∧ u ≤ 0) ∨ (t ≤ 0 ∧ v ≤ 0)) ↔ v ≤ 0 := by
      constructor
      · rintro (⟨h, _⟩ | ⟨_, hv⟩)
        · linarith
        · exact hv
      · intro hv; exact Or.inr ⟨htneg.le, hv⟩
    rw [h1, ← hxy2]
    have haux := twisted3D_iff_aux (x := x) (y := -y) (neg_pos.mpr htneg)
    rw [shear3D_neg_right, show -t + -shear3D x y = -(t + shear3D x y) by ring,
      phi3D_neg_neg] at haux
    simpa [sub_eq_add_neg] using haux
  · have h1 : ((0 ≤ (0 : ℝ) ∧ u ≤ 0) ∨ ((0 : ℝ) ≤ 0 ∧ v ≤ 0)) ↔ x ≤ |y| := by
      simp only [le_refl, true_and, ← hxy1, ← hxy2]
      rcases le_total 0 y with hy | hy
      · rw [abs_of_nonneg hy]; constructor
        · rintro (h | h) <;> linarith
        · intro h; exact Or.inr (by linarith)
      · rw [abs_of_nonpos hy]; constructor
        · rintro (h | h) <;> linarith
        · intro h; exact Or.inl (by linarith)
    rw [h1, zero_add]
    constructor
    · intro hxle
      by_cases hlow : x ≤ -|y|
      · linarith [(abs_le.mp (abs_phi3D_le (shear3D x y) y)).1]
      · rw [phi3D_shear3D_eq (abs_le.mpr ⟨by linarith, hxle⟩)]
    · intro hle; linarith [(abs_le.mp (abs_phi3D_le (shear3D x y) y)).2]
  · have h1 : ((0 ≤ t ∧ u ≤ 0) ∨ (t ≤ 0 ∧ v ≤ 0)) ↔ u ≤ 0 := by
      constructor
      · rintro (⟨_, hu⟩ | ⟨h, _⟩)
        · exact hu
        · linarith
      · intro hu; exact Or.inl ⟨htpos.le, hu⟩
    rw [h1, ← hxy1]
    exact twisted3D_iff_aux htpos

private noncomputable def twistedConeFwd (p : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  let x := p 1 + p 2
  let y := p 1 - p 2
  let t' := p 0 + shear3D x y
  if i = 0 then x - phi3D t' y else if i = 1 then t' else y

private noncomputable def twistedConeInv (q : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  let x := q 0 + phi3D (q 1) (q 2)
  let t := q 1 - shear3D x (q 2)
  if i = 0 then t else if i = 1 then (x + q 2) / 2 else (x - q 2) / 2

private noncomputable def twistedConeHomeo : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ) where
  toFun := twistedConeFwd
  invFun := twistedConeInv
  left_inv p := funext fun i ↦ by
    fin_cases i
    · change p 0 + shear3D (p 1 + p 2) (p 1 - p 2) -
        shear3D (p 1 + p 2 - phi3D (p 0 + shear3D (p 1 + p 2) (p 1 - p 2)) (p 1 - p 2) +
          phi3D (p 0 + shear3D (p 1 + p 2) (p 1 - p 2)) (p 1 - p 2)) (p 1 - p 2) = p 0
      rw [sub_add_cancel]; ring
    · change (p 1 + p 2 - phi3D (p 0 + shear3D (p 1 + p 2) (p 1 - p 2)) (p 1 - p 2) +
        phi3D (p 0 + shear3D (p 1 + p 2) (p 1 - p 2)) (p 1 - p 2) + (p 1 - p 2)) / 2 = p 1
      ring
    · change (p 1 + p 2 - phi3D (p 0 + shear3D (p 1 + p 2) (p 1 - p 2)) (p 1 - p 2) +
        phi3D (p 0 + shear3D (p 1 + p 2) (p 1 - p 2)) (p 1 - p 2) - (p 1 - p 2)) / 2 = p 2
      ring
  right_inv q := funext fun i ↦ by
    have hx : (q 0 + phi3D (q 1) (q 2) + q 2) / 2 + (q 0 + phi3D (q 1) (q 2) - q 2) / 2 =
        q 0 + phi3D (q 1) (q 2) := by ring
    have hy : (q 0 + phi3D (q 1) (q 2) + q 2) / 2 - (q 0 + phi3D (q 1) (q 2) - q 2) / 2 =
        q 2 := by ring
    fin_cases i
    · change (q 0 + phi3D (q 1) (q 2) + q 2) / 2 + (q 0 + phi3D (q 1) (q 2) - q 2) / 2 -
        phi3D (q 1 - shear3D (q 0 + phi3D (q 1) (q 2)) (q 2) +
          shear3D ((q 0 + phi3D (q 1) (q 2) + q 2) / 2 + (q 0 + phi3D (q 1) (q 2) - q 2) / 2)
            ((q 0 + phi3D (q 1) (q 2) + q 2) / 2 - (q 0 + phi3D (q 1) (q 2) - q 2) / 2))
          ((q 0 + phi3D (q 1) (q 2) + q 2) / 2 - (q 0 + phi3D (q 1) (q 2) - q 2) / 2) = q 0
      rw [hx, hy, sub_add_cancel]; ring
    · change q 1 - shear3D (q 0 + phi3D (q 1) (q 2)) (q 2) +
        shear3D ((q 0 + phi3D (q 1) (q 2) + q 2) / 2 + (q 0 + phi3D (q 1) (q 2) - q 2) / 2)
          ((q 0 + phi3D (q 1) (q 2) + q 2) / 2 - (q 0 + phi3D (q 1) (q 2) - q 2) / 2) = q 1
      rw [hx, hy, sub_add_cancel]
    · change (q 0 + phi3D (q 1) (q 2) + q 2) / 2 - (q 0 + phi3D (q 1) (q 2) - q 2) / 2 = q 2
      exact hy
  continuous_toFun := by
    have hx : Continuous fun p : Fin 3 → ℝ ↦ p 1 + p 2 :=
      (continuous_apply 1).add (continuous_apply 2)
    have hy : Continuous fun p : Fin 3 → ℝ ↦ p 1 - p 2 :=
      (continuous_apply 1).sub (continuous_apply 2)
    have hsh : Continuous fun p : Fin 3 → ℝ ↦ shear3D (p 1 + p 2) (p 1 - p 2) :=
      continuous_shear3D.comp (hx.prodMk hy)
    have ht' : Continuous fun p : Fin 3 → ℝ ↦ p 0 + shear3D (p 1 + p 2) (p 1 - p 2) :=
      (continuous_apply 0).add hsh
    have hphi : Continuous fun p : Fin 3 → ℝ ↦
        phi3D (p 0 + shear3D (p 1 + p 2) (p 1 - p 2)) (p 1 - p 2) :=
      continuous_phi3D.comp (ht'.prodMk hy)
    refine continuous_pi fun i ↦ ?_
    fin_cases i
    · exact hx.sub hphi
    · exact ht'
    · exact hy
  continuous_invFun := by
    have hphi : Continuous fun q : Fin 3 → ℝ ↦ phi3D (q 1) (q 2) :=
      continuous_phi3D.comp
        ((continuous_apply (A := fun _ : Fin 3 ↦ ℝ) 1).prodMk (continuous_apply 2))
    have hx : Continuous fun q : Fin 3 → ℝ ↦ q 0 + phi3D (q 1) (q 2) :=
      (continuous_apply 0).add hphi
    have hsh : Continuous fun q : Fin 3 → ℝ ↦ shear3D (q 0 + phi3D (q 1) (q 2)) (q 2) :=
      continuous_shear3D.comp (hx.prodMk (continuous_apply 2))
    refine continuous_pi fun i ↦ ?_
    fin_cases i
    · exact (continuous_apply 1).sub hsh
    · exact (hx.add (continuous_apply 2)).div_const 2
    · exact (hx.sub (continuous_apply 2)).div_const 2

private lemma twistedConeHomeo_smul {c : ℝ} (hc : 0 ≤ c) (p : Fin 3 → ℝ) :
    twistedConeHomeo (c • p) = c • twistedConeHomeo p := funext fun i ↦ by
  fin_cases i
  · change c * p 1 + c * p 2 -
        phi3D (c * p 0 + shear3D (c * p 1 + c * p 2) (c * p 1 - c * p 2)) (c * p 1 - c * p 2) =
      c * (p 1 + p 2 - phi3D (p 0 + shear3D (p 1 + p 2) (p 1 - p 2)) (p 1 - p 2))
    rw [← mul_add, ← mul_sub, shear3D_smul hc, ← mul_add, phi3D_smul hc, ← mul_sub]
  · change c * p 0 + shear3D (c * p 1 + c * p 2) (c * p 1 - c * p 2) =
      c * (p 0 + shear3D (p 1 + p 2) (p 1 - p 2))
    rw [← mul_add, ← mul_sub, shear3D_smul hc, ← mul_add]
  · change c * p 1 - c * p 2 = c * (p 1 - p 2); ring

private noncomputable def twistedCubeHomeo : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ) :=
  radializeHomeo twistedConeHomeo twistedConeHomeo_smul

private lemma twistedCubeHomeo_norm (p : Fin 3 → ℝ) : ‖twistedCubeHomeo p‖ = ‖p‖ :=
  radializeHomeo_norm twistedConeHomeo twistedConeHomeo_smul p

private lemma twistedCubeHomeo_zero_nonpos_iff (p : Fin 3 → ℝ) :
    twistedCubeHomeo p 0 ≤ 0 ↔ (0 ≤ p 0 ∧ p 1 ≤ 0) ∨ (p 0 ≤ 0 ∧ p 2 ≤ 0) := by
  refine (radializeHomeo_coord_nonpos_iff twistedConeHomeo twistedConeHomeo_smul p 0).trans ?_
  change p 1 + p 2 - phi3D (p 0 + shear3D (p 1 + p 2) (p 1 - p 2)) (p 1 - p 2) ≤ 0 ↔ _
  rw [sub_nonpos, ← twisted3D_iff]

end RadialHomeomorphisms

/-! ### 3. Coordinatewise Cube Homeomorphisms and Support-Respecting Induction -/

section UnitBoxInduction

private lemma mem_unitBox_iff {n : ℕ} {y : Fin n → ℝ} :
    y ∈ Box.Icc (unitBox n) ↔ ∀ i : Fin n, -1 ≤ y i ∧ y i ≤ 1 := by
  simp [mem_boxIcc_iff]

private lemma norm_le_one_iff_unitBox {d : ℕ} {v : Fin d → ℝ} :
    ‖v‖ ≤ 1 ↔ ∀ i : Fin d, -1 ≤ v i ∧ v i ≤ 1 := by
  simp [pi_norm_le_iff_of_nonneg zero_le_one, Real.norm_eq_abs, abs_le]

private def flipCoordHomeo {n : ℕ} (j : Fin n) :
    Box.Icc (unitBox n) ≃ₜ Box.Icc (unitBox n) where
  toFun y := ⟨fun i ↦ if i = j then -y.1 j else y.1 i, mem_unitBox_iff.mpr fun i ↦ by
    have hi := mem_unitBox_iff.mp y.2 i
    split_ifs with hij
    · subst hij; constructor <;> linarith
    · exact hi⟩
  invFun y := ⟨fun i ↦ if i = j then -y.1 j else y.1 i, mem_unitBox_iff.mpr fun i ↦ by
    have hi := mem_unitBox_iff.mp y.2 i
    split_ifs with hij
    · subst hij; constructor <;> linarith
    · exact hi⟩
  left_inv y := Subtype.ext (funext fun i ↦ by by_cases h : i = j <;> simp [h])
  right_inv y := Subtype.ext (funext fun i ↦ by by_cases h : i = j <;> simp [h])
  continuous_toFun := Continuous.subtype_mk (continuous_pi fun i ↦ by
    by_cases h : i = j
    · simp only [h, ↓reduceIte]; exact ((continuous_apply j).comp continuous_subtype_val).neg
    · simp only [h, ↓reduceIte]; exact (continuous_apply i).comp continuous_subtype_val) _
  continuous_invFun := Continuous.subtype_mk (continuous_pi fun i ↦ by
    by_cases h : i = j
    · simp only [h, ↓reduceIte]; exact ((continuous_apply j).comp continuous_subtype_val).neg
    · simp only [h, ↓reduceIte]; exact (continuous_apply i).comp continuous_subtype_val) _

private lemma flipCoordHomeo_apply {n : ℕ} (j : Fin n) (y : Box.Icc (unitBox n)) (i : Fin n) :
    (flipCoordHomeo j y).1 i = if i = j then -y.1 j else y.1 i := rfl

private noncomputable def applyFinFun {n d : ℕ} (coords : Fin d → Fin n)
    (f : (Fin d → ℝ) ≃ₜ (Fin d → ℝ)) (hf : ∀ v, ‖f v‖ = ‖v‖)
    (y : Box.Icc (unitBox n)) : Box.Icc (unitBox n) :=
  ⟨fun c ↦ by
      classical
      exact if h : ∃ r : Fin d, coords r = c then f (y.1 ∘ coords) h.choose else y.1 c,
    mem_unitBox_iff.mpr fun c ↦ by
      classical
      split_ifs with h
      · have hle : ‖f (y.1 ∘ coords)‖ ≤ 1 := by
          rw [hf, norm_le_one_iff_unitBox]
          exact fun r ↦ mem_unitBox_iff.mp y.2 (coords r)
        exact norm_le_one_iff_unitBox.mp hle h.choose
      · exact mem_unitBox_iff.mp y.2 c⟩

private lemma applyFinFun_coord {n d : ℕ} (coords : Fin d → Fin n)
    (hcoords : Function.Injective coords) (f : (Fin d → ℝ) ≃ₜ (Fin d → ℝ))
    (hf : ∀ v, ‖f v‖ = ‖v‖) (y : Box.Icc (unitBox n)) (r : Fin d) :
    (applyFinFun coords f hf y).1 (coords r) = f (y.1 ∘ coords) r := by
  classical
  dsimp only [applyFinFun]
  split_ifs with h'
  · exact congr_arg _ (hcoords h'.choose_spec)
  · exact absurd ⟨r, rfl⟩ h'

private lemma applyFinFun_of_notMem {n d : ℕ} (coords : Fin d → Fin n)
    (f : (Fin d → ℝ) ≃ₜ (Fin d → ℝ)) (hf : ∀ v, ‖f v‖ = ‖v‖)
    (y : Box.Icc (unitBox n)) {c : Fin n} (hc : c ∉ Set.range coords) :
    (applyFinFun coords f hf y).1 c = y.1 c := by
  classical
  dsimp only [applyFinFun]
  exact dite_eq_right_iff.mpr (fun h ↦ absurd h hc)

private lemma continuous_applyFinFun {n d : ℕ} (coords : Fin d → Fin n)
    (f : (Fin d → ℝ) ≃ₜ (Fin d → ℝ)) (hf : ∀ v, ‖f v‖ = ‖v‖) :
    Continuous (applyFinFun coords f hf) := by
  classical
  have hcomp : Continuous fun y : Box.Icc (unitBox n) ↦ f (y.1 ∘ coords) :=
    f.continuous.comp (continuous_pi fun r ↦
      (continuous_apply (coords r)).comp continuous_subtype_val)
  refine Continuous.subtype_mk (continuous_pi fun c ↦ ?_) _
  by_cases h : ∃ r : Fin d, coords r = c
  · simp only [h, ↓reduceDIte]; exact (continuous_apply h.choose).comp hcomp
  · simp only [h, ↓reduceDIte]; exact (continuous_apply c).comp continuous_subtype_val

private noncomputable def applyFinHomeo {n d : ℕ} (coords : Fin d → Fin n)
    (hcoords : Function.Injective coords) (f : (Fin d → ℝ) ≃ₜ (Fin d → ℝ))
    (hf : ∀ v, ‖f v‖ = ‖v‖) :
    Box.Icc (unitBox n) ≃ₜ Box.Icc (unitBox n) :=
  have hfs : ∀ w, ‖f.symm w‖ = ‖w‖ := fun w ↦ by
    have := hf (f.symm w); rw [f.apply_symm_apply] at this; exact this.symm
  { toFun := applyFinFun coords f hf
    invFun := applyFinFun coords f.symm hfs
    left_inv := fun y ↦ Subtype.ext (funext fun c ↦ by
      by_cases h : ∃ r : Fin d, coords r = c
      · obtain ⟨r, rfl⟩ := h
        rw [applyFinFun_coord coords hcoords f.symm hfs,
          show (applyFinFun coords f hf y).1 ∘ coords = f (y.1 ∘ coords) from
            funext fun s ↦ applyFinFun_coord coords hcoords f hf y s,
          f.symm_apply_apply]; rfl
      · rw [applyFinFun_of_notMem coords f.symm hfs _ h,
          applyFinFun_of_notMem coords f hf _ h])
    right_inv := fun y ↦ Subtype.ext (funext fun c ↦ by
      by_cases h : ∃ r : Fin d, coords r = c
      · obtain ⟨r, rfl⟩ := h
        rw [applyFinFun_coord coords hcoords f hf,
          show (applyFinFun coords f.symm hfs y).1 ∘ coords = f.symm (y.1 ∘ coords) from
            funext fun s ↦ applyFinFun_coord coords hcoords f.symm hfs y s,
          f.apply_symm_apply]; rfl
      · rw [applyFinFun_of_notMem coords f hf _ h,
          applyFinFun_of_notMem coords f.symm hfs _ h])
    continuous_toFun := continuous_applyFinFun coords f hf
    continuous_invFun := continuous_applyFinFun coords f.symm hfs }

private lemma applyFinHomeo_coord {n d : ℕ} (coords : Fin d → Fin n)
    (hcoords : Function.Injective coords) (f : (Fin d → ℝ) ≃ₜ (Fin d → ℝ))
    (hf : ∀ v, ‖f v‖ = ‖v‖) (y : Box.Icc (unitBox n)) (r : Fin d) :
    (applyFinHomeo coords hcoords f hf y).1 (coords r) = f (y.1 ∘ coords) r :=
  applyFinFun_coord coords hcoords f hf y r

private lemma applyFinHomeo_of_notMem {n d : ℕ} (coords : Fin d → Fin n)
    (hcoords : Function.Injective coords) (f : (Fin d → ℝ) ≃ₜ (Fin d → ℝ))
    (hf : ∀ v, ‖f v‖ = ‖v‖) (y : Box.Icc (unitBox n)) {c : Fin n} (hc : c ∉ Set.range coords) :
    (applyFinHomeo coords hcoords f hf y).1 c = y.1 c :=
  applyFinFun_of_notMem coords f hf y hc

private def projFaceBox {m : ℕ} (j₀ : Fin (m + 1)) (y : Box.Icc (unitBox (m + 1))) :
    Box.Icc (unitBox m) :=
  ⟨fun a ↦ y.1 (j₀.succAbove a),
    mem_unitBox_iff.mpr fun a ↦ mem_unitBox_iff.mp y.2 (j₀.succAbove a)⟩

private def liftFaceFun {m : ℕ} (j₀ : Fin (m + 1))
    (Φ : Box.Icc (unitBox m) ≃ₜ Box.Icc (unitBox m)) (y : Box.Icc (unitBox (m + 1))) :
    Box.Icc (unitBox (m + 1)) :=
  ⟨j₀.insertNth (α := fun _ ↦ ℝ) (y.1 j₀) (Φ (projFaceBox j₀ y)).1, mem_unitBox_iff.mpr fun c ↦ by
    cases c using j₀.succAboveCases with
    | x => rw [Fin.insertNth_apply_same (α := fun _ ↦ ℝ)]; exact mem_unitBox_iff.mp y.2 j₀
    | p a =>
      rw [Fin.insertNth_apply_succAbove (α := fun _ ↦ ℝ)]
      exact mem_unitBox_iff.mp (Φ (projFaceBox j₀ y)).2 a⟩

private lemma continuous_liftFaceFun {m : ℕ} (j₀ : Fin (m + 1))
    (Φ : Box.Icc (unitBox m) ≃ₜ Box.Icc (unitBox m)) : Continuous (liftFaceFun j₀ Φ) := by
  have hproj : Continuous (projFaceBox j₀) := Continuous.subtype_mk
    (continuous_pi fun a ↦ (continuous_apply (j₀.succAbove a)).comp
      (continuous_subtype_val (p := fun y : Fin (m + 1) → ℝ ↦ y ∈ Box.Icc (unitBox (m + 1))))) _
  refine Continuous.subtype_mk (continuous_pi fun c ↦ ?_) _
  cases c using j₀.succAboveCases with
  | x =>
    simp only [Fin.insertNth_apply_same (α := fun _ ↦ ℝ)]
    exact (continuous_apply j₀).comp continuous_subtype_val
  | p a =>
    simp only [Fin.insertNth_apply_succAbove (α := fun _ ↦ ℝ)]
    exact (continuous_apply a).comp (continuous_subtype_val.comp (Φ.continuous.comp hproj))

private lemma projFaceBox_liftFaceFun {m : ℕ} (j₀ : Fin (m + 1))
    (Φ : Box.Icc (unitBox m) ≃ₜ Box.Icc (unitBox m)) (y : Box.Icc (unitBox (m + 1))) :
    projFaceBox j₀ (liftFaceFun j₀ Φ y) = Φ (projFaceBox j₀ y) :=
  Subtype.ext (funext fun a ↦
    Fin.insertNth_apply_succAbove (α := fun _ ↦ ℝ) j₀ (y.1 j₀) (Φ (projFaceBox j₀ y)).1 a)

private def liftFaceHomeo {m : ℕ} (j₀ : Fin (m + 1))
    (Φ : Box.Icc (unitBox m) ≃ₜ Box.Icc (unitBox m)) :
    Box.Icc (unitBox (m + 1)) ≃ₜ Box.Icc (unitBox (m + 1)) where
  toFun := liftFaceFun j₀ Φ
  invFun := liftFaceFun j₀ Φ.symm
  left_inv y := Subtype.ext (funext fun c ↦ by
    change j₀.insertNth (α := fun _ ↦ ℝ) ((liftFaceFun j₀ Φ y).1 j₀)
      (Φ.symm (projFaceBox j₀ (liftFaceFun j₀ Φ y))).1 c = y.1 c
    rw [projFaceBox_liftFaceFun, Φ.symm_apply_apply]
    have hsame : (liftFaceFun j₀ Φ y).1 j₀ = y.1 j₀ :=
      Fin.insertNth_apply_same (α := fun _ ↦ ℝ) j₀ _ _
    rw [hsame]
    cases c using j₀.succAboveCases with
    | x => rw [Fin.insertNth_apply_same (α := fun _ ↦ ℝ)]
    | p a => rw [Fin.insertNth_apply_succAbove (α := fun _ ↦ ℝ)]; rfl)
  right_inv y := Subtype.ext (funext fun c ↦ by
    change j₀.insertNth (α := fun _ ↦ ℝ) ((liftFaceFun j₀ Φ.symm y).1 j₀)
      (Φ (projFaceBox j₀ (liftFaceFun j₀ Φ.symm y))).1 c = y.1 c
    rw [projFaceBox_liftFaceFun, Φ.apply_symm_apply]
    have hsame : (liftFaceFun j₀ Φ.symm y).1 j₀ = y.1 j₀ :=
      Fin.insertNth_apply_same (α := fun _ ↦ ℝ) j₀ _ _
    rw [hsame]
    cases c using j₀.succAboveCases with
    | x => rw [Fin.insertNth_apply_same (α := fun _ ↦ ℝ)]
    | p a => rw [Fin.insertNth_apply_succAbove (α := fun _ ↦ ℝ)]; rfl)
  continuous_toFun := continuous_liftFaceFun j₀ Φ
  continuous_invFun := continuous_liftFaceFun j₀ Φ.symm

private lemma liftFaceHomeo_same {m : ℕ} (j₀ : Fin (m + 1))
    (Φ : Box.Icc (unitBox m) ≃ₜ Box.Icc (unitBox m)) (y : Box.Icc (unitBox (m + 1))) :
    (liftFaceHomeo j₀ Φ y).1 j₀ = y.1 j₀ := by
  change j₀.insertNth (α := fun _ ↦ ℝ) (y.1 j₀) (Φ (projFaceBox j₀ y)).1 j₀ = y.1 j₀
  exact Fin.insertNth_apply_same (α := fun _ ↦ ℝ) j₀ _ _

private lemma liftFaceHomeo_succAbove {m : ℕ} (j₀ : Fin (m + 1))
    (Φ : Box.Icc (unitBox m) ≃ₜ Box.Icc (unitBox m)) (y : Box.Icc (unitBox (m + 1))) (a : Fin m) :
    (liftFaceHomeo j₀ Φ y).1 (j₀.succAbove a) = (Φ (projFaceBox j₀ y)).1 a := by
  change j₀.insertNth (α := fun _ ↦ ℝ) (y.1 j₀) (Φ (projFaceBox j₀ y)).1 (j₀.succAbove a) = _
  exact Fin.insertNth_apply_succAbove (α := fun _ ↦ ℝ) j₀ _ _ a

private lemma mem_boxIcc_of_eq_on_boundaryVecs {n : ℕ} {Ps : Finset (Box (Fin n))}
    (hcov : IsLocallyRegulatedCover (unitBox n) Ps) (hab : IsAbout (unitBox n) 0 Ps)
    {Q : Box (Fin n)} (hQ : Q ∈ Ps) {y z : Box.Icc (unitBox n)}
    (heq : ∀ i ∈ boundaryVecs (Ps : Set (Box (Fin n))) 0, y.1 i = z.1 i) :
    y.1 ∈ Box.Icc Q ↔ z.1 ∈ Box.Icc Q := by
  simp only [mem_boxIcc_iff]
  refine forall_congr' fun i ↦ ?_
  by_cases hi : i ∈ boundaryVecs (Ps : Set (Box (Fin n))) 0
  · rw [heq i hi]
  · have h0 : boundaryIncidence Q 0 i = 0 := by
      by_contra hne
      exact hi ((mem_boundaryVecs_iff_of_isAbout hcov hab i).mpr ⟨Q, hQ, hne⟩)
    obtain ⟨hlo, hup⟩ := (coords_of_boundaryIncidence hcov hab hQ i).2.2 h0
    simp only [unitBox_lower, unitBox_upper] at hlo hup
    rw [hlo, hup]
    exact ⟨fun _ ↦ mem_unitBox_iff.mp z.2 i, fun _ ↦ mem_unitBox_iff.mp y.2 i⟩

private lemma unitBox_face_eq {m : ℕ} (j₀ : Fin (m + 1)) :
    (unitBox (m + 1)).face j₀ = unitBox m :=
  box_ext (fun _ ↦ by simp) (fun _ ↦ by simp)

private lemma exists_treePartition_of_isMinimalAbout_eq {n k : ℕ} {R : Box (Fin n)} {x : Fin n → ℝ}
    {Ps : Finset (Box (Fin n))} (hmin : IsMinimalAbout R x Ps)
    (hk : boundaryRank (Ps : Set (Box (Fin n))) x = k) :
    ∃ (idx : Fin k → Fin n) (T : LabelledFullSimpleTree k),
      Function.Injective idx ∧ Ps = treePartition R x hmin.mem_boxIoo idx T := by
  subst hk; exact exists_treePartition_of_isMinimalAbout hmin

private lemma pair_injective {n : ℕ} {a b : Fin n} (hab : a ≠ b) :
    Function.Injective ![a, b] := fun i j h ↦ by
  fin_cases i <;> fin_cases j
  · rfl
  · exact absurd h hab
  · exact absurd h.symm hab
  · rfl

private lemma triple_injective {n : ℕ} {a b c : Fin n} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Function.Injective ![a, b, c] := fun i j h ↦ by
  fin_cases i <;> fin_cases j
  · rfl
  · exact absurd h hab
  · exact absurd h hac
  · exact absurd h.symm hab
  · rfl
  · exact absurd h hbc
  · exact absurd h.symm hac
  · exact absurd h.symm hbc
  · rfl

/-- Support-respecting self-homeomorphism theorem on `unitBox n`: for every minimal locally
regulated partition `Ps` of `unitBox n` about `0` and every nonempty proper subset `A ⊂ Ps`,
there exist `c ∈ boundaryVecs Ps 0` and a self-homeomorphism `Φ` of `Box.Icc (unitBox n)` fixing
all coordinates outside `boundaryVecs Ps 0` such that `y ∈ ⋃ Q ∈ A, Box.Icc Q ↔ (Φ y).1 c ≤ 0`. -/
private theorem exists_selfHomeo_unitBox_support :
    ∀ k : ℕ, ∀ {n : ℕ} {Ps : Finset (Box (Fin n))},
      IsMinimalAbout (unitBox n) 0 Ps →
      boundaryRank (Ps : Set (Box (Fin n))) 0 = k →
      ∀ {A : Finset (Box (Fin n))}, A.Nonempty → A ⊂ Ps →
      ∃ (c : Fin n) (Φ : Box.Icc (unitBox n) ≃ₜ Box.Icc (unitBox n)),
        c ∈ boundaryVecs (Ps : Set (Box (Fin n))) 0 ∧
        (∀ (y : Box.Icc (unitBox n)) (i : Fin n),
          i ∉ boundaryVecs (Ps : Set (Box (Fin n))) 0 → (Φ y).1 i = y.1 i) ∧
        (∀ y : Box.Icc (unitBox n),
          y.1 ∈ ⋃ Q ∈ A, Box.Icc Q ↔ (Φ y).1 c ≤ 0) := by
  intro k; induction k using Nat.strongRecOn with
  | ind k ih =>
    intro n Ps hmin hk A hAne hAssub; classical
    have hk_pos : 0 < k := by
      have h1 : 1 ≤ A.card := Finset.card_pos.mpr hAne
      have h2 : A.card < Ps.card := Finset.card_lt_card hAssub
      have := hmin.card_eq_boundaryRank_add_one; omega
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    obtain ⟨idx, T, hidx, hPsEq⟩ := exists_treePartition_of_isMinimalAbout_eq hmin hk
    have hn_pos : 0 < n := by
      by_contra h0; push Not at h0
      have hn0 : n = 0 := Nat.eq_zero_of_le_zero h0
      subst hn0; exact Fin.elim0 (idx 0)
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    set j₀ : Fin (m + 1) := idx 0
    obtain ⟨hnozero, horth, hpos_icc, hneg_icc, hsplit⟩ := treePartition_unitBox_decomp hidx T
    rw [← hPsEq] at hnozero horth hpos_icc hneg_icc hsplit
    have hj₀_in : j₀ ∈ boundaryVecs (Ps : Set (Box (Fin (m + 1)))) 0 := by
      obtain ⟨Q₀, hQ₀⟩ := hmin.isPartition.isCover.nonempty
      exact (mem_boundaryVecs_iff_of_isAbout hmin.isPartition.isCover hmin.isAbout j₀).mpr
        ⟨Q₀, hQ₀, hnozero Q₀ hQ₀⟩
    have hface_eq : (unitBox (m + 1)).face j₀ = unitBox m := unitBox_face_eq j₀
    have hzero_comp : (0 : Fin (m + 1) → ℝ) ∘ j₀.succAbove = 0 := rfl
    set PsPos := projBoxesPos Ps 0 j₀
    set PsNeg := projBoxesNeg Ps 0 j₀
    have hminPos : IsMinimalAbout (unitBox m) 0 PsPos := by
      have h := isMinimalAbout_projBoxesPos hmin j₀; rwa [hface_eq, hzero_comp] at h
    have hminNeg : IsMinimalAbout (unitBox m) 0 PsNeg := by
      have h := isMinimalAbout_projBoxesNeg hmin j₀; rwa [hface_eq, hzero_comp] at h
    have hdisjS : Disjoint (boundaryVecs (PsPos : Set (Box (Fin m))) 0)
        (boundaryVecs (PsNeg : Set (Box (Fin m))) 0) := by
      have h := horth.disjoint_boundaryVecs; rwa [hzero_comp] at h
    have hSpos_sub : ∀ a ∈ boundaryVecs (PsPos : Set (Box (Fin m))) 0,
        j₀.succAbove a ∈ boundaryVecs (Ps : Set (Box (Fin (m + 1)))) 0 := fun a ha ↦ by
      obtain ⟨F, hF, hne⟩ :=
        (mem_boundaryVecs_iff_of_isAbout hminPos.isPartition.isCover hminPos.isAbout a).mp ha
      obtain ⟨Q, hQpos, rfl⟩ := mem_projBoxesPos_iff.mp hF
      change boundaryIncidence (Q.face j₀) ((0 : Fin (m + 1) → ℝ) ∘ j₀.succAbove) a ≠ 0 at hne
      rw [boundaryIncidence_boxFace] at hne
      exact (mem_boundaryVecs_iff_of_isAbout hmin.isPartition.isCover hmin.isAbout _).mpr
        ⟨Q, (mem_boxesPos_iff.mp hQpos).1, hne⟩
    have hSneg_sub : ∀ a ∈ boundaryVecs (PsNeg : Set (Box (Fin m))) 0,
        j₀.succAbove a ∈ boundaryVecs (Ps : Set (Box (Fin (m + 1)))) 0 := fun a ha ↦ by
      obtain ⟨F, hF, hne⟩ :=
        (mem_boundaryVecs_iff_of_isAbout hminNeg.isPartition.isCover hminNeg.isAbout a).mp ha
      obtain ⟨Q, hQneg, rfl⟩ := mem_projBoxesNeg_iff.mp hF
      change boundaryIncidence (Q.face j₀) ((0 : Fin (m + 1) → ℝ) ∘ j₀.succAbove) a ≠ 0 at hne
      rw [boundaryIncidence_boxFace] at hne
      exact (mem_boundaryVecs_iff_of_isAbout hmin.isPartition.isCover hmin.isAbout _).mpr
        ⟨Q, (mem_boxesNeg_iff.mp hQneg).1, hne⟩
    have hrank_lt : ∀ (S : Finset (Box (Fin m))),
        (∀ a ∈ boundaryVecs (S : Set (Box (Fin m))) 0,
          j₀.succAbove a ∈ boundaryVecs (Ps : Set (Box (Fin (m + 1)))) 0) →
        boundaryRank (S : Set (Box (Fin m))) 0 < k' + 1 := fun S hS ↦ by
      have hle := Finset.card_le_card (show (boundaryVecs (S : Set (Box (Fin m))) 0).image
          j₀.succAbove ⊆ (boundaryVecs (Ps : Set (Box (Fin (m + 1)))) 0).erase j₀ from fun c hc ↦
        let ⟨a, ha, hEq⟩ := Finset.mem_image.mp hc
        hEq ▸ Finset.mem_erase.mpr ⟨j₀.succAbove_ne a, hS a ha⟩)
      rw [Finset.card_image_of_injective _ j₀.succAbove_right_injective,
        Finset.card_erase_of_mem hj₀_in, ← boundaryRank_def, ← boundaryRank_def, hk] at hle
      omega
    have hrankPos_lt := hrank_lt PsPos hSpos_sub
    have hrankNeg_lt := hrank_lt PsNeg hSneg_sub
    set Apos := A ∩ boxesPos Ps 0 j₀; set Aneg := A ∩ boxesNeg Ps 0 j₀
    set Fpos := Apos.image (Box.face · j₀); set Fneg := Aneg.image (Box.face · j₀)
    have hFpos_sub : Fpos ⊆ PsPos := fun F hF ↦
      let ⟨Q, hQ, hEq⟩ := Finset.mem_image.mp hF
      hEq ▸ mem_projBoxesPos_iff.mpr ⟨Q, (Finset.mem_inter.mp hQ).2, rfl⟩
    have hFneg_sub : Fneg ⊆ PsNeg := fun F hF ↦
      let ⟨Q, hQ, hEq⟩ := Finset.mem_image.mp hF
      hEq ▸ mem_projBoxesNeg_iff.mpr ⟨Q, (Finset.mem_inter.mp hQ).2, rfl⟩
    have hA_eq : A = Apos ∪ Aneg := by
      ext Q; simp only [Apos, Aneg, Finset.mem_union, Finset.mem_inter]
      exact ⟨fun hQ ↦ (Finset.mem_union.mp (hsplit ▸ hAssub.subset hQ)).elim
        (fun h ↦ Or.inl ⟨hQ, h⟩) (fun h ↦ Or.inr ⟨hQ, h⟩),
        fun h ↦ h.elim And.left And.left⟩
    have hmem_union : ∀ y : Box.Icc (unitBox (m + 1)),
        y.1 ∈ ⋃ Q ∈ A, Box.Icc Q ↔
          (0 ≤ y.1 j₀ ∧ (projFaceBox j₀ y).1 ∈ ⋃ F ∈ Fpos, Box.Icc F) ∨
          (y.1 j₀ ≤ 0 ∧ (projFaceBox j₀ y).1 ∈ ⋃ F ∈ Fneg, Box.Icc F) := fun y ↦ by
      simp only [Set.mem_iUnion, exists_prop, projFaceBox]
      constructor
      · rintro ⟨Q, hQA, hyQ⟩
        rcases Finset.mem_union.mp (hA_eq ▸ hQA) with hQp | hQn
        · rw [hpos_icc Q (Finset.mem_inter.mp hQp).2] at hyQ
          exact Or.inl ⟨hyQ.2.2, Q.face j₀, Finset.mem_image.mpr ⟨Q, hQp, rfl⟩, hyQ.2.1⟩
        · rw [hneg_icc Q (Finset.mem_inter.mp hQn).2] at hyQ
          exact Or.inr ⟨hyQ.2.2, Q.face j₀, Finset.mem_image.mpr ⟨Q, hQn, rfl⟩, hyQ.2.1⟩
      · rintro (⟨h0y, F, hF, hyF⟩ | ⟨hy0, F, hF, hyF⟩)
        · obtain ⟨Q, hQp, rfl⟩ := Finset.mem_image.mp hF
          exact ⟨Q, (Finset.mem_inter.mp hQp).1,
            by rw [hpos_icc Q (Finset.mem_inter.mp hQp).2]; exact ⟨y.2, hyF, h0y⟩⟩
        · obtain ⟨Q, hQn, rfl⟩ := Finset.mem_image.mp hF
          exact ⟨Q, (Finset.mem_inter.mp hQn).1,
            by rw [hneg_icc Q (Finset.mem_inter.mp hQn).2]; exact ⟨y.2, hyF, hy0⟩⟩
    have hFpos_full : Fpos = PsPos → ∀ y : Box.Icc (unitBox (m + 1)),
        (projFaceBox j₀ y).1 ∈ ⋃ F ∈ Fpos, Box.Icc F := fun hEq y ↦ by
      rw [hEq, hminPos.isPartition.isCover.biUnion_Icc]; exact (projFaceBox j₀ y).2
    have hFneg_full : Fneg = PsNeg → ∀ y : Box.Icc (unitBox (m + 1)),
        (projFaceBox j₀ y).1 ∈ ⋃ F ∈ Fneg, Box.Icc F := fun hEq y ↦ by
      rw [hEq, hminNeg.isPartition.isCover.biUnion_Icc]; exact (projFaceBox j₀ y).2
    have hnot_both_full : ¬ (Fpos = PsPos ∧ Fneg = PsNeg) := by
      rintro ⟨hfp, hfn⟩
      have hApEq : Apos = boxesPos Ps 0 j₀ := Finset.eq_of_subset_of_card_le
        Finset.inter_subset_right (by
          have hinj := (isLocallyRegulatedPartition_projBoxesPos
            hmin.isPartition hmin.isAbout j₀).2
          have h1 : Fpos.card = Apos.card :=
            Finset.card_image_of_injOn (hinj.mono fun Q hQ ↦ (Finset.mem_inter.mp hQ).2)
          rw [← h1, hfp, card_projBoxesPos_eq hmin.isPartition hmin.isAbout j₀])
      have hAnEq : Aneg = boxesNeg Ps 0 j₀ := Finset.eq_of_subset_of_card_le
        Finset.inter_subset_right (by
          have hinj := (isLocallyRegulatedPartition_projBoxesNeg
            hmin.isPartition hmin.isAbout j₀).2
          have h1 : Fneg.card = Aneg.card :=
            Finset.card_image_of_injOn (hinj.mono fun Q hQ ↦ (Finset.mem_inter.mp hQ).2)
          rw [← h1, hfn, card_projBoxesNeg_eq hmin.isPartition hmin.isAbout j₀])
      exact hAssub.ne (by rw [hA_eq, hApEq, hAnEq, ← hsplit])
    by_cases hFp_ne : Fpos.Nonempty
    · by_cases hFn_ne : Fneg.Nonempty
      · by_cases hFp_eq : Fpos = PsPos
        · have hFn_ssub : Fneg ⊂ PsNeg :=
            Finset.ssubset_iff_subset_ne.mpr ⟨hFneg_sub, fun h ↦ hnot_both_full ⟨hFp_eq, h⟩⟩
          obtain ⟨c₂, Φ₂, hc₂, hΦ₂_fix, hΦ₂_iff⟩ := ih _ hrankNeg_lt hminNeg rfl hFn_ne hFn_ssub
          set i₂ := j₀.succAbove c₂
          have hi₂_ne : j₀ ≠ i₂ := (j₀.succAbove_ne c₂).symm
          let Ψ : Box.Icc (unitBox (m + 1)) ≃ₜ Box.Icc (unitBox (m + 1)) :=
            (((liftFaceHomeo j₀ Φ₂).trans (flipCoordHomeo j₀)).trans (flipCoordHomeo i₂)).trans
              ((applyFinHomeo ![j₀, i₂] (pair_injective hi₂_ne) quadCubeHomeo
                quadCubeHomeo_norm).trans (flipCoordHomeo j₀))
          refine ⟨j₀, Ψ, hj₀_in, fun y i hi ↦ ?_, fun y ↦ ?_⟩
          · have hij0 : i ≠ j₀ := fun h ↦ hi (h ▸ hj₀_in)
            have hii2 : i ≠ i₂ := fun h ↦ hi (h ▸ hSneg_sub c₂ hc₂)
            have hnr : i ∉ Set.range ![j₀, i₂] := by
              rintro ⟨r, rfl⟩; fin_cases r <;> first | exact hij0 rfl | exact hii2 rfl
            obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq hij0
            simp only [Ψ, Homeomorph.trans_apply, flipCoordHomeo_apply, hij0, ↓reduceIte]
            rw [applyFinHomeo_of_notMem _ _ _ _ _ hnr]
            simp only [flipCoordHomeo_apply, hij0, hii2, ↓reduceIte, liftFaceHomeo_succAbove]
            exact hΦ₂_fix _ a fun h ↦ hi (hSneg_sub a h)
          · rw [hmem_union y, hΦ₂_iff (projFaceBox j₀ y)]
            simp only [hFpos_full hFp_eq y, and_true]
            set z := liftFaceHomeo j₀ Φ₂ y
            have hz0 : z.1 j₀ = y.1 j₀ := liftFaceHomeo_same j₀ Φ₂ y
            have hzi2 : z.1 i₂ = (Φ₂ (projFaceBox j₀ y)).1 c₂ := liftFaceHomeo_succAbove j₀ Φ₂ y c₂
            have hΨ : (Ψ y).1 j₀ = -(quadCubeHomeo ![-z.1 j₀, -z.1 i₂] 0) := by
              have hstep := applyFinHomeo_coord ![j₀, i₂] (pair_injective hi₂_ne) quadCubeHomeo
                quadCubeHomeo_norm (flipCoordHomeo i₂ (flipCoordHomeo j₀ z)) 0
              have hvec : (flipCoordHomeo i₂ (flipCoordHomeo j₀ z)).1 ∘ ![j₀, i₂] =
                  ![-z.1 j₀, -z.1 i₂] := funext fun r ↦ by
                fin_cases r <;> simp [flipCoordHomeo_apply, hi₂_ne, hi₂_ne.symm]
              simp only [Ψ, z, Homeomorph.trans_apply, flipCoordHomeo_apply, ↓reduceIte]
              change -(applyFinHomeo ![j₀, i₂] (pair_injective hi₂_ne) quadCubeHomeo
                quadCubeHomeo_norm (flipCoordHomeo i₂ (flipCoordHomeo j₀ z))).1 (![j₀, i₂] 0) = _
              rw [hstep, hvec]
            rw [hΨ, ← hz0, ← hzi2, neg_nonpos,
              show (0 ≤ quadCubeHomeo ![-z.1 j₀, -z.1 i₂] 0) ↔
                ¬ (quadCubeHomeo ![-z.1 j₀, -z.1 i₂] 0 < 0) from not_lt.symm,
              quadCubeHomeo_zero_neg_iff]
            change 0 ≤ z.1 j₀ ∨ z.1 j₀ ≤ 0 ∧ z.1 i₂ ≤ 0 ↔ ¬ (0 < -z.1 j₀ ∧ -z.1 i₂ < 0)
            constructor
            · rintro (h | ⟨_, h⟩) ⟨h1, h2⟩ <;> linarith
            · intro h; rcases lt_or_ge (z.1 j₀) 0 with h0 | h0
              · refine Or.inr ⟨h0.le, ?_⟩; by_contra hgt; push Not at hgt
                exact h ⟨by linarith, by linarith⟩
              · exact Or.inl h0
        · by_cases hFn_eq : Fneg = PsNeg
          · have hFp_ssub : Fpos ⊂ PsPos := Finset.ssubset_iff_subset_ne.mpr ⟨hFpos_sub, hFp_eq⟩
            obtain ⟨c₁, Φ₁, hc₁, hΦ₁_fix, hΦ₁_iff⟩ := ih _ hrankPos_lt hminPos rfl hFp_ne hFp_ssub
            set i₁ := j₀.succAbove c₁
            have hi₁_ne : j₀ ≠ i₁ := (j₀.succAbove_ne c₁).symm
            let Ψ : Box.Icc (unitBox (m + 1)) ≃ₜ Box.Icc (unitBox (m + 1)) :=
              ((liftFaceHomeo j₀ Φ₁).trans (flipCoordHomeo i₁)).trans
                ((applyFinHomeo ![j₀, i₁] (pair_injective hi₁_ne) quadCubeHomeo
                  quadCubeHomeo_norm).trans (flipCoordHomeo j₀))
            refine ⟨j₀, Ψ, hj₀_in, fun y i hi ↦ ?_, fun y ↦ ?_⟩
            · have hij0 : i ≠ j₀ := fun h ↦ hi (h ▸ hj₀_in)
              have hii1 : i ≠ i₁ := fun h ↦ hi (h ▸ hSpos_sub c₁ hc₁)
              have hnr : i ∉ Set.range ![j₀, i₁] := by
                rintro ⟨r, rfl⟩; fin_cases r <;> first | exact hij0 rfl | exact hii1 rfl
              obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq hij0
              simp only [Ψ, Homeomorph.trans_apply, flipCoordHomeo_apply, hij0, ↓reduceIte]
              rw [applyFinHomeo_of_notMem _ _ _ _ _ hnr]
              simp only [flipCoordHomeo_apply, hii1, ↓reduceIte, liftFaceHomeo_succAbove]
              exact hΦ₁_fix _ a fun h ↦ hi (hSpos_sub a h)
            · rw [hmem_union y, hΦ₁_iff (projFaceBox j₀ y)]
              simp only [hFneg_full hFn_eq y, and_true]
              set z := liftFaceHomeo j₀ Φ₁ y
              have hz0 : z.1 j₀ = y.1 j₀ := liftFaceHomeo_same j₀ Φ₁ y
              have hzi1 : z.1 i₁ = (Φ₁ (projFaceBox j₀ y)).1 c₁ :=
                liftFaceHomeo_succAbove j₀ Φ₁ y c₁
              have hΨ : (Ψ y).1 j₀ = -(quadCubeHomeo ![z.1 j₀, -z.1 i₁] 0) := by
                have hstep := applyFinHomeo_coord ![j₀, i₁] (pair_injective hi₁_ne) quadCubeHomeo
                  quadCubeHomeo_norm (flipCoordHomeo i₁ z) 0
                have hvec : (flipCoordHomeo i₁ z).1 ∘ ![j₀, i₁] = ![z.1 j₀, -z.1 i₁] :=
                  funext fun r ↦ by fin_cases r <;> simp [flipCoordHomeo_apply, hi₁_ne]
                simp only [Ψ, z, Homeomorph.trans_apply, flipCoordHomeo_apply, ↓reduceIte]
                change -(applyFinHomeo ![j₀, i₁] (pair_injective hi₁_ne) quadCubeHomeo
                  quadCubeHomeo_norm (flipCoordHomeo i₁ z)).1 (![j₀, i₁] 0) = _
                rw [hstep, hvec]
              rw [hΨ, ← hz0, ← hzi1, neg_nonpos,
                show (0 ≤ quadCubeHomeo ![z.1 j₀, -z.1 i₁] 0) ↔
                  ¬ (quadCubeHomeo ![z.1 j₀, -z.1 i₁] 0 < 0) from not_lt.symm,
                quadCubeHomeo_zero_neg_iff]
              change 0 ≤ z.1 j₀ ∧ z.1 i₁ ≤ 0 ∨ z.1 j₀ ≤ 0 ↔ ¬ (0 < z.1 j₀ ∧ -z.1 i₁ < 0)
              constructor
              · rintro (⟨_, h⟩ | h) ⟨h1, h2⟩ <;> linarith
              · intro h; rcases le_or_gt (z.1 j₀) 0 with h0 | h0
                · exact Or.inr h0
                · refine Or.inl ⟨h0.le, ?_⟩; by_contra hgt; push Not at hgt
                  exact h ⟨h0, by linarith⟩
          · have hFp_ssub : Fpos ⊂ PsPos := Finset.ssubset_iff_subset_ne.mpr ⟨hFpos_sub, hFp_eq⟩
            have hFn_ssub : Fneg ⊂ PsNeg := Finset.ssubset_iff_subset_ne.mpr ⟨hFneg_sub, hFn_eq⟩
            obtain ⟨c₁, Φ₁, hc₁, hΦ₁_fix, hΦ₁_iff⟩ := ih _ hrankPos_lt hminPos rfl hFp_ne hFp_ssub
            obtain ⟨c₂, Φ₂, hc₂, hΦ₂_fix, hΦ₂_iff⟩ := ih _ hrankNeg_lt hminNeg rfl hFn_ne hFn_ssub
            set i₁ := j₀.succAbove c₁; set i₂ := j₀.succAbove c₂
            have hi₁_ne : j₀ ≠ i₁ := (j₀.succAbove_ne c₁).symm
            have hi₂_ne : j₀ ≠ i₂ := (j₀.succAbove_ne c₂).symm
            have hi₁₂_ne : i₁ ≠ i₂ := fun h ↦
              Finset.disjoint_left.mp hdisjS hc₁ ((j₀.succAbove_right_injective h) ▸ hc₂)
            let Φ₁₂ : Box.Icc (unitBox m) ≃ₜ Box.Icc (unitBox m) := Φ₁.trans Φ₂
            let Ψ : Box.Icc (unitBox (m + 1)) ≃ₜ Box.Icc (unitBox (m + 1)) :=
              (liftFaceHomeo j₀ Φ₁₂).trans
                (applyFinHomeo ![j₀, i₁, i₂] (triple_injective hi₁_ne hi₂_ne hi₁₂_ne)
                  twistedCubeHomeo twistedCubeHomeo_norm)
            refine ⟨j₀, Ψ, hj₀_in, fun y i hi ↦ ?_, fun y ↦ ?_⟩
            · have hij0 : i ≠ j₀ := fun h ↦ hi (h ▸ hj₀_in)
              have hii1 : i ≠ i₁ := fun h ↦ hi (h ▸ hSpos_sub c₁ hc₁)
              have hii2 : i ≠ i₂ := fun h ↦ hi (h ▸ hSneg_sub c₂ hc₂)
              have hnr : i ∉ Set.range ![j₀, i₁, i₂] := by
                rintro ⟨r, rfl⟩
                fin_cases r <;> first | exact hij0 rfl | exact hii1 rfl | exact hii2 rfl
              obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq hij0
              simp only [Ψ, Homeomorph.trans_apply]
              rw [applyFinHomeo_of_notMem _ _ _ _ _ hnr, liftFaceHomeo_succAbove]
              simp only [Φ₁₂, Homeomorph.trans_apply]
              rw [hΦ₂_fix _ a fun h ↦ hi (hSneg_sub a h), hΦ₁_fix _ a fun h ↦ hi (hSpos_sub a h)]
              rfl
            · rw [hmem_union y]
              let yF := projFaceBox j₀ y
              set z := liftFaceHomeo j₀ Φ₁₂ y
              have hz0 : z.1 j₀ = y.1 j₀ := liftFaceHomeo_same j₀ Φ₁₂ y
              have hzi1 : yF.1 ∈ ⋃ F ∈ Fpos, Box.Icc F ↔ z.1 i₁ ≤ 0 := by
                rw [hΦ₁_iff yF]
                have hEq : z.1 i₁ = (Φ₁ yF).1 c₁ := by
                  rw [show z.1 i₁ = (Φ₂ (Φ₁ yF)).1 c₁ from liftFaceHomeo_succAbove j₀ Φ₁₂ y c₁]
                  exact hΦ₂_fix (Φ₁ yF) c₁ (Finset.disjoint_left.mp hdisjS hc₁)
                rw [hEq]
              have hzi2 : yF.1 ∈ ⋃ F ∈ Fneg, Box.Icc F ↔ z.1 i₂ ≤ 0 := by
                have hinv : yF.1 ∈ ⋃ F ∈ Fneg, Box.Icc F ↔ (Φ₁ yF).1 ∈ ⋃ F ∈ Fneg, Box.Icc F := by
                  simp only [Set.mem_iUnion, exists_prop]
                  exact exists_congr fun F ↦ and_congr_right fun hF ↦
                    mem_boxIcc_of_eq_on_boundaryVecs hminNeg.isPartition.isCover hminNeg.isAbout
                      (hFneg_sub hF) fun a ha ↦ (hΦ₁_fix yF a
                        (Finset.disjoint_right.mp hdisjS ha)).symm
                rw [hinv, hΦ₂_iff (Φ₁ yF),
                  show (Φ₂ (Φ₁ yF)).1 c₂ = z.1 i₂ from (liftFaceHomeo_succAbove j₀ Φ₁₂ y c₂).symm]
              change (0 ≤ y.1 j₀ ∧ yF.1 ∈ ⋃ F ∈ Fpos, Box.Icc F) ∨
                (y.1 j₀ ≤ 0 ∧ yF.1 ∈ ⋃ F ∈ Fneg, Box.Icc F) ↔ _
              rw [hzi1, hzi2, ← hz0]
              have hΨ : (Ψ y).1 j₀ = twistedCubeHomeo ![z.1 j₀, z.1 i₁, z.1 i₂] 0 :=
                (applyFinHomeo_coord ![j₀, i₁, i₂] (triple_injective hi₁_ne hi₂_ne hi₁₂_ne)
                  twistedCubeHomeo twistedCubeHomeo_norm z 0).trans
                  (congr_fun (congr_arg twistedCubeHomeo (funext fun r ↦ by fin_cases r <;> rfl)) 0)
              rw [hΨ, twistedCubeHomeo_zero_nonpos_iff]; rfl
      · have hFn_empty : Fneg = ∅ := Finset.not_nonempty_iff_eq_empty.mp hFn_ne
        by_cases hFp_eq : Fpos = PsPos
        · refine ⟨j₀, flipCoordHomeo j₀, hj₀_in, fun y i hi ↦ ?_, fun y ↦ ?_⟩
          · have hij0 : i ≠ j₀ := fun h ↦ hi (h ▸ hj₀_in)
            simp [flipCoordHomeo_apply, hij0]
          · rw [hmem_union y, hFn_empty]
            simp [hFpos_full hFp_eq y, flipCoordHomeo_apply]
        · have hFp_ssub : Fpos ⊂ PsPos := Finset.ssubset_iff_subset_ne.mpr ⟨hFpos_sub, hFp_eq⟩
          obtain ⟨c₁, Φ₁, hc₁, hΦ₁_fix, hΦ₁_iff⟩ := ih _ hrankPos_lt hminPos rfl hFp_ne hFp_ssub
          set i₁ := j₀.succAbove c₁
          have hi₁_ne : j₀ ≠ i₁ := (j₀.succAbove_ne c₁).symm
          let Ψ : Box.Icc (unitBox (m + 1)) ≃ₜ Box.Icc (unitBox (m + 1)) :=
            (liftFaceHomeo j₀ Φ₁).trans
              (applyFinHomeo ![j₀, i₁] (pair_injective hi₁_ne) quadCubeHomeo quadCubeHomeo_norm)
          refine ⟨j₀, Ψ, hj₀_in, fun y i hi ↦ ?_, fun y ↦ ?_⟩
          · have hij0 : i ≠ j₀ := fun h ↦ hi (h ▸ hj₀_in)
            have hii1 : i ≠ i₁ := fun h ↦ hi (h ▸ hSpos_sub c₁ hc₁)
            have hnr : i ∉ Set.range ![j₀, i₁] := by
              rintro ⟨r, rfl⟩; fin_cases r <;> first | exact hij0 rfl | exact hii1 rfl
            obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq hij0
            simp only [Ψ, Homeomorph.trans_apply]
            rw [applyFinHomeo_of_notMem _ _ _ _ _ hnr, liftFaceHomeo_succAbove]
            exact hΦ₁_fix _ a fun h ↦ hi (hSpos_sub a h)
          · rw [hmem_union y, hFn_empty, hΦ₁_iff (projFaceBox j₀ y)]
            simp only [Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty,
              Set.mem_empty_iff_false, and_false, or_false]
            set z := liftFaceHomeo j₀ Φ₁ y
            have hz0 : z.1 j₀ = y.1 j₀ := liftFaceHomeo_same j₀ Φ₁ y
            have hzi1 : z.1 i₁ = (Φ₁ (projFaceBox j₀ y)).1 c₁ := liftFaceHomeo_succAbove j₀ Φ₁ y c₁
            have hΨ : (Ψ y).1 j₀ = quadCubeHomeo ![z.1 j₀, z.1 i₁] 0 :=
              (applyFinHomeo_coord ![j₀, i₁] (pair_injective hi₁_ne) quadCubeHomeo
                quadCubeHomeo_norm z 0).trans
                (congr_fun (congr_arg quadCubeHomeo (funext fun r ↦ by fin_cases r <;> rfl)) 0)
            rw [hΨ, ← hz0, ← hzi1, quadCubeHomeo_zero_nonpos_iff]; rfl
    · have hFp_empty : Fpos = ∅ := Finset.not_nonempty_iff_eq_empty.mp hFp_ne
      have hFn_ne : Fneg.Nonempty := by
        obtain ⟨Q, hQA⟩ := hAne
        rcases Finset.mem_union.mp (hA_eq ▸ hQA) with hQp | hQn
        · exfalso; exact hFp_ne ⟨Q.face j₀, Finset.mem_image.mpr ⟨Q, hQp, rfl⟩⟩
        · exact ⟨Q.face j₀, Finset.mem_image.mpr ⟨Q, hQn, rfl⟩⟩
      by_cases hFn_eq : Fneg = PsNeg
      · refine ⟨j₀, Homeomorph.refl _, hj₀_in, fun _ _ _ ↦ rfl, fun y ↦ ?_⟩
        rw [hmem_union y, hFp_empty]; simp [hFneg_full hFn_eq y]
      · have hFn_ssub : Fneg ⊂ PsNeg := Finset.ssubset_iff_subset_ne.mpr ⟨hFneg_sub, hFn_eq⟩
        obtain ⟨c₂, Φ₂, hc₂, hΦ₂_fix, hΦ₂_iff⟩ := ih _ hrankNeg_lt hminNeg rfl hFn_ne hFn_ssub
        set i₂ := j₀.succAbove c₂
        have hi₂_ne : j₀ ≠ i₂ := (j₀.succAbove_ne c₂).symm
        let Ψ : Box.Icc (unitBox (m + 1)) ≃ₜ Box.Icc (unitBox (m + 1)) :=
          ((liftFaceHomeo j₀ Φ₂).trans (flipCoordHomeo j₀)).trans
            (applyFinHomeo ![j₀, i₂] (pair_injective hi₂_ne) quadCubeHomeo quadCubeHomeo_norm)
        refine ⟨j₀, Ψ, hj₀_in, fun y i hi ↦ ?_, fun y ↦ ?_⟩
        · have hij0 : i ≠ j₀ := fun h ↦ hi (h ▸ hj₀_in)
          have hii2 : i ≠ i₂ := fun h ↦ hi (h ▸ hSneg_sub c₂ hc₂)
          have hnr : i ∉ Set.range ![j₀, i₂] := by
            rintro ⟨r, rfl⟩; fin_cases r <;> first | exact hij0 rfl | exact hii2 rfl
          obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq hij0
          simp only [Ψ, Homeomorph.trans_apply]
          rw [applyFinHomeo_of_notMem _ _ _ _ _ hnr]
          simp only [flipCoordHomeo_apply, hij0, ↓reduceIte, liftFaceHomeo_succAbove]
          exact hΦ₂_fix _ a fun h ↦ hi (hSneg_sub a h)
        · rw [hmem_union y, hFp_empty, hΦ₂_iff (projFaceBox j₀ y)]
          simp only [Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty,
            Set.mem_empty_iff_false, and_false, false_or]
          set z := liftFaceHomeo j₀ Φ₂ y
          have hz0 : z.1 j₀ = y.1 j₀ := liftFaceHomeo_same j₀ Φ₂ y
          have hzi2 : z.1 i₂ = (Φ₂ (projFaceBox j₀ y)).1 c₂ := liftFaceHomeo_succAbove j₀ Φ₂ y c₂
          have hΨ : (Ψ y).1 j₀ = quadCubeHomeo ![-z.1 j₀, z.1 i₂] 0 :=
            (applyFinHomeo_coord ![j₀, i₂] (pair_injective hi₂_ne) quadCubeHomeo
              quadCubeHomeo_norm (flipCoordHomeo j₀ z) 0).trans
              (congr_fun (congr_arg quadCubeHomeo (funext fun r ↦ by
                fin_cases r <;> simp [flipCoordHomeo_apply, hi₂_ne.symm])) 0)
          rw [hΨ, ← hz0, ← hzi2, quadCubeHomeo_zero_nonpos_iff]
          change z.1 j₀ ≤ 0 ∧ z.1 i₂ ≤ 0 ↔ 0 ≤ -z.1 j₀ ∧ z.1 i₂ ≤ 0
          rw [neg_nonneg]

end UnitBoxInduction

/-! ### 4. Coordinate Normalization Homeomorphism and Theorem -/

section MainTheorem

variable {n : ℕ}

private lemma continuous_normalizeCoord (R : Box (Fin n)) (x : Fin n → ℝ) (i : Fin n) :
    Continuous (normalizeCoord R x i) := by
  have hfn : normalizeCoord R x i = fun t ↦
      if t ≤ x i then (t - x i) / (x i - R.lower i) else (t - x i) / (R.upper i - x i) :=
    funext fun t ↦ normalizeCoord_def R x i t
  rw [hfn]
  exact Continuous.if_le ((continuous_id.sub continuous_const).div_const _)
    ((continuous_id.sub continuous_const).div_const _) continuous_id continuous_const
    (fun t ht ↦ by simp [ht])

private lemma continuous_denormalizeCoord (R : Box (Fin n)) (x : Fin n → ℝ) (i : Fin n) :
    Continuous (denormalizeCoord R x i) := by
  have hfn : denormalizeCoord R x i = fun s ↦
      if s ≤ 0 then x i + s * (x i - R.lower i) else x i + s * (R.upper i - x i) :=
    funext fun s ↦ denormalizeCoord_def R x i s
  rw [hfn]
  exact Continuous.if_le (continuous_const.add (continuous_id.mul continuous_const))
    (continuous_const.add (continuous_id.mul continuous_const)) continuous_id continuous_const
    (fun s hs ↦ by simp [hs])

private lemma normalizeCoord_denormalizeCoord' {R : Box (Fin n)} {x : Fin n → ℝ}
    (hx : x ∈ Box.Ioo R) (i : Fin n) (s : ℝ) :
    normalizeCoord R x i (denormalizeCoord R x i s) = s := by
  have hxi := mem_boxIoo_iff.mp hx i
  have hd₁ : 0 < x i - R.lower i := sub_pos.mpr hxi.1
  have hd₂ : 0 < R.upper i - x i := sub_pos.mpr hxi.2
  rw [normalizeCoord_def, denormalizeCoord_def]
  split_ifs with hs hle hle
  · field_simp [hd₁.ne']; ring
  · exfalso; exact hle (by nlinarith)
  · exfalso; nlinarith
  · field_simp [hd₂.ne']; ring

private lemma denormalizeCoord_normalizeCoord' {R : Box (Fin n)} {x : Fin n → ℝ}
    (hx : x ∈ Box.Ioo R) (i : Fin n) (t : ℝ) :
    denormalizeCoord R x i (normalizeCoord R x i t) = t := by
  have hxi := mem_boxIoo_iff.mp hx i
  have hd₁ : 0 < x i - R.lower i := sub_pos.mpr hxi.1
  have hd₂ : 0 < R.upper i - x i := sub_pos.mpr hxi.2
  rw [denormalizeCoord_def, normalizeCoord_def]
  split_ifs with ht hle hle
  · field_simp [hd₁.ne']; ring
  · exfalso; exact hle (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) hd₁.le)
  · exfalso; linarith [div_pos (sub_pos.mpr (lt_of_not_ge ht)) hd₂]
  · field_simp [hd₂.ne']; ring

/-- The piecewise-linear coordinatewise self-homeomorphism of `Fin n → ℝ` sending `R` to
`unitBox n` and `x ∈ Box.Ioo R` to `0`. -/
noncomputable def normalizeHomeo (R : Box (Fin n)) (x : Fin n → ℝ) (hx : x ∈ Box.Ioo R) :
    (Fin n → ℝ) ≃ₜ (Fin n → ℝ) where
  toFun y i := normalizeCoord R x i (y i)
  invFun z i := denormalizeCoord R x i (z i)
  left_inv y := funext fun i ↦ denormalizeCoord_normalizeCoord' hx i (y i)
  right_inv z := funext fun i ↦ normalizeCoord_denormalizeCoord' hx i (z i)
  continuous_toFun := continuous_pi fun i ↦
    (continuous_normalizeCoord R x i).comp (continuous_apply i)
  continuous_invFun := continuous_pi fun i ↦
    (continuous_denormalizeCoord R x i).comp (continuous_apply i)

@[simp] lemma normalizeHomeo_apply (R : Box (Fin n)) (x : Fin n → ℝ) (hx : x ∈ Box.Ioo R)
    (y : Fin n → ℝ) (i : Fin n) :
    normalizeHomeo R x hx y i = normalizeCoord R x i (y i) := by rfl

private lemma normalizeHomeo_mem_boxIcc_iff {R : Box (Fin n)} {x : Fin n → ℝ} (hx : x ∈ Box.Ioo R)
    (Q : Box (Fin n)) (y : Fin n → ℝ) :
    normalizeHomeo R x hx y ∈ Box.Icc (normalizeBoxEquiv R x hx Q) ↔ y ∈ Box.Icc Q := by
  simp only [mem_boxIcc_iff, normalizeHomeo_apply, normalizeBoxEquiv_lower, normalizeBoxEquiv_upper]
  refine forall_congr' fun i ↦ ?_
  rw [(normalizeCoord_strictMono hx i).le_iff_le, (normalizeCoord_strictMono hx i).le_iff_le]

/-- Every closed box `Box.Icc B` in `ℝ^n` is homeomorphic to `Box.Icc (unitBox n)`. -/
theorem boxIcc_homeomorph_unitBox (B : Box (Fin n)) :
    Nonempty (Box.Icc B ≃ₜ Box.Icc (unitBox n)) := by
  obtain ⟨m, hm⟩ := exists_mem_boxIoo B
  let h := normalizeHomeo B m hm
  have hmem : ∀ y, y ∈ Box.Icc B ↔ h y ∈ Box.Icc (unitBox n) := fun y ↦ by
    rw [← normalizeBoxEquiv_self B m hm]; exact (normalizeHomeo_mem_boxIcc_iff hm B y).symm
  exact ⟨Homeomorph.subtype h hmem⟩

/-- Theorem (`union`, Section 3): if `Ps` is a minimal locally regulated partition of `R` about
`x ∈ Box.Ioo R` and `A ⊆ Ps` is nonempty, then `⋃ Q ∈ A, Box.Icc Q` is homeomorphic to
`Box.Icc (unitBox n)`. -/
theorem union_homeomorph_unitBox {R : Box (Fin n)} {x : Fin n → ℝ}
    {Ps : Finset (Box (Fin n))} (hmin : IsMinimalAbout R x Ps)
    {A : Finset (Box (Fin n))} (hAsub : A ⊆ Ps) (hAne : A.Nonempty) :
    Nonempty ((⋃ Q ∈ A, Box.Icc Q) ≃ₜ Box.Icc (unitBox n)) := by
  classical
  have hx := hmin.mem_boxIoo
  have h0 : (0 : Fin n → ℝ) ∈ Box.Ioo (unitBox n) := mem_boxIoo_iff.mpr fun _ ↦ by simp
  let Ps₀ := normalizeCover R x hx Ps
  let A₀ := normalizeCover R x hx A
  have hmin₀ : IsMinimalAbout (unitBox n) 0 Ps₀ := by
    obtain ⟨idx, T, hidx, hEq⟩ := exists_treePartition_of_isMinimalAbout hmin
    have hPs₀ : Ps₀ = treePartition (unitBox n) 0 h0 idx T := by
      dsimp only [Ps₀]
      rw [← normalizeCover_treePartition R x hx idx T]
      exact congr_arg (normalizeCover R x hx) hEq
    rw [hPs₀]; exact isMinimalAbout_treePartition (unitBox n) 0 h0 hidx T
  have hA₀_sub : A₀ ⊆ Ps₀ := fun B hB ↦ by
    dsimp only [A₀, Ps₀] at hB ⊢
    rw [normalizeCover_def, Finset.mem_map] at hB ⊢
    obtain ⟨Q, hQ, rfl⟩ := hB; exact ⟨Q, hAsub hQ, rfl⟩
  have hA₀_ne : A₀.Nonempty := by
    obtain ⟨Q, hQ⟩ := hAne
    refine ⟨normalizeBoxEquiv R x hx Q, ?_⟩
    dsimp only [A₀]; rw [normalizeCover_def, Finset.mem_map]; exact ⟨Q, hQ, rfl⟩
  have hnorm_homeo : (⋃ Q ∈ A, Box.Icc Q) ≃ₜ (⋃ Q ∈ A₀, Box.Icc Q) := by
    refine Homeomorph.subtype (normalizeHomeo R x hx) fun y ↦ ?_
    simp only [Set.mem_iUnion, exists_prop, A₀, normalizeCover_def, Finset.mem_map,
      Equiv.coe_toEmbedding]
    exact ⟨fun ⟨Q, hQA, hy⟩ ↦ ⟨normalizeBoxEquiv R x hx Q, ⟨Q, hQA, rfl⟩,
        (normalizeHomeo_mem_boxIcc_iff hx Q y).mpr hy⟩,
      fun ⟨_, ⟨Q, hQA, rfl⟩, hy⟩ ↦ ⟨Q, hQA, (normalizeHomeo_mem_boxIcc_iff hx Q y).mp hy⟩⟩
  by_cases hfull : A₀ = Ps₀
  · have hEq : (⋃ Q ∈ A₀, Box.Icc Q) = Box.Icc (unitBox n) := by
      rw [hfull]; exact hmin₀.isPartition.isCover.biUnion_Icc
    exact ⟨hnorm_homeo.trans (Homeomorph.setCongr hEq)⟩
  · have hssub : A₀ ⊂ Ps₀ := Finset.ssubset_iff_subset_ne.mpr ⟨hA₀_sub, hfull⟩
    obtain ⟨c, Φ, _, _, hΦ_iff⟩ := exists_selfHomeo_unitBox_support _ hmin₀ rfl hA₀_ne hssub
    set H := halfBoxNeg (unitBox n) 0 h0 (unitBox n) c
    have hH_eq : Box.Icc H = {y ∈ Box.Icc (unitBox n) | y c ≤ 0} := by
      ext y; simp only [Set.mem_ofPred_eq, mem_boxIcc_iff, H,
        halfBoxNeg_lower, halfBoxNeg_upper, unitBox_lower, unitBox_upper, Pi.zero_apply]
      constructor
      · intro hy
        refine ⟨fun i ↦ ?_, by simpa using (hy c).2⟩
        have hi := hy i; split_ifs at hi with hic
        · subst hic; exact ⟨hi.1, by linarith⟩
        · exact hi
      · rintro ⟨hy, hyc⟩ i; split_ifs with hic
        · subst hic; exact ⟨(hy i).1, hyc⟩
        · exact hy i
    have hA₀_subU : (⋃ Q ∈ A₀, Box.Icc Q) ⊆ Box.Icc (unitBox n) := by
      rw [← hmin₀.isPartition.isCover.biUnion_Icc]
      exact Set.biUnion_subset_biUnion_left fun Q hQ ↦ hA₀_sub hQ
    let hSubU : (⋃ Q ∈ A₀, Box.Icc Q) ≃ₜ
        ({y : Box.Icc (unitBox n) | y.1 ∈ ⋃ Q ∈ A₀, Box.Icc Q} : Set (Box.Icc (unitBox n))) :=
      { toFun := fun y ↦ ⟨⟨y.1, hA₀_subU y.2⟩, y.2⟩
        invFun := fun y ↦ ⟨y.1.1, y.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        continuous_toFun := Continuous.subtype_mk
          (Continuous.subtype_mk continuous_subtype_val _) _
        continuous_invFun := Continuous.subtype_mk
          (continuous_subtype_val.comp continuous_subtype_val) _ }
    let hΦ_sub : ({y : Box.Icc (unitBox n) | y.1 ∈ ⋃ Q ∈ A₀, Box.Icc Q} :
        Set (Box.Icc (unitBox n))) ≃ₜ
        ({z : Box.Icc (unitBox n) | z.1 c ≤ 0} : Set (Box.Icc (unitBox n))) :=
      Homeomorph.subtype Φ fun y ↦ hΦ_iff y
    let hToH : ({z : Box.Icc (unitBox n) | z.1 c ≤ 0} : Set (Box.Icc (unitBox n))) ≃ₜ Box.Icc H :=
      { toFun := fun z ↦ ⟨z.1.1, by rw [hH_eq]; exact ⟨z.1.2, z.2⟩⟩
        invFun := fun y ↦
          ⟨⟨y.1, ((Set.ext_iff.mp hH_eq y.1).mp y.2).1⟩, ((Set.ext_iff.mp hH_eq y.1).mp y.2).2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        continuous_toFun := Continuous.subtype_mk
          (continuous_subtype_val.comp continuous_subtype_val)
          (fun z ↦ by rw [hH_eq]; exact ⟨z.1.2, z.2⟩)
        continuous_invFun := Continuous.subtype_mk
          (Continuous.subtype_mk continuous_subtype_val _) _ }
    obtain ⟨hH_unit⟩ := boxIcc_homeomorph_unitBox H
    exact ⟨(((hnorm_homeo.trans hSubU).trans hΦ_sub).trans hToH).trans hH_unit⟩

/-- Corollary of Theorem (`union`): for any minimal locally regulated partition `Ps` of `R` about
`x ∈ Box.Ioo R` and any nonempty `A ⊆ Ps`, `⋃ Q ∈ A, Box.Icc Q` is homeomorphic to an
`n`-dimensional rectangle `Box.Icc B` in `ℝ^n`. -/
theorem union_homeomorph_box {R : Box (Fin n)} {x : Fin n → ℝ}
    {Ps : Finset (Box (Fin n))} (hmin : IsMinimalAbout R x Ps)
    {A : Finset (Box (Fin n))} (hAsub : A ⊆ Ps) (hAne : A.Nonempty) :
    ∃ B : Box (Fin n), Nonempty ((⋃ Q ∈ A, Box.Icc Q) ≃ₜ Box.Icc B) :=
  ⟨unitBox n, union_homeomorph_unitBox hmin hAsub hAne⟩

end MainTheorem

end Papers.arxiv_2603_04693
