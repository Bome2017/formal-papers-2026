module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongyu Cheng, Yinghao Zheng, Marco
   Molinaro, Amitabh Basu, "Sample Complexity of Stochastic Optimization with Integer
   Variables", arXiv:2605.07239 (v1), https://arxiv.org/abs/2605.07239v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_07239.Defs
public import Papers.arxiv_2605_07239.TentPackingLower
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Papers.arxiv_2605_07239.SubgaussianChaining
import Papers.arxiv_2605_07239.TestingAndPacking
import PaperLib.Statistics.HighDimensional.SparsePacking
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Sample Complexity over Euclidean Integer Lattice Balls

Tight anchored uniform convergence upper bound and optimal proper-algorithm lower bound for
$1$-Lipschitz stochastic optimization over the Euclidean integer ball $X_R^{(2)} = B_R^{(2)} \cap
\mathbb{Z}^d$ (`Theorem 4.2`).

## Main declarations

- `Papers.arxiv_2605_07239.l2_int_anchoredUC_upper`: anchored uniform convergence sample
  complexity bound $O((R^2 / \varepsilon^2)(H_2(d, R) + \log(1/\delta)))$ on $X_R^{(2)}$.
- `Papers.arxiv_2605_07239.l2_int_opt_lower`: proper-algorithm sample complexity lower bound
  $\Omega((R^2 / \varepsilon^2)(H_2(d, R) + \log(1/\delta)))$ on $X_R^{(2)}$.
- `Papers.arxiv_2605_07239.thm_l2_integer_sampleComplexity`: combined Theorem 4.2 statement.

## Source correspondence

Corresponds to `arXiv.tex` (`arXiv:2605.07239v1`), proved under
standard Lean axioms:
- Theorem 4.2: `l2_int_anchoredUC_upper`, `l2_int_opt_lower`,
  `thm_l2_integer_sampleComplexity`.
- Imports and re-exports Lemma D.3 (`tent_opt_lower_of_packing`) and Theorem 4.1
  (`l2_continuous_anchoredUC_upper`, `l2_continuous_opt_lower`, `thm_l2_continuous_nonconvex`)
  from `Papers.arxiv_2605_07239.TentPackingLower`.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Set
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2605_07239

/-! ### 1. Euclidean Integer Ball Sample Complexity (`thm:l2-uc-upper`) -/

section L2Integer

private lemma l2IntBall_eq_singleton_zero_of_lt_one {d : ℕ} {R : ℝ} (hR0 : 0 ≤ R)
    (hR1 : R < 1) : l2IntBall d R = {0} := by
  refine Subset.antisymm (fun x hx ↦ ?_) (singleton_subset_iff.mpr (zero_mem_l2IntBall hR0))
  rw [mem_l2IntBall_iff] at hx
  ext i
  obtain ⟨z, hz⟩ := hx.2 i
  have hnorm_sq : ‖x‖ ^ 2 ≤ R ^ 2 := by nlinarith [norm_nonneg x]
  have hterm : ‖x i‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖x j‖) (Finset.mem_univ i)
  have hz2 : ((z ^ 2 : ℤ) : ℝ) < 1 := by
    have h1 : (x i) ^ 2 ≤ R ^ 2 := by simpa [Real.norm_eq_abs, sq_abs] using hterm.trans hnorm_sq
    have hR2 : R ^ 2 < 1 := by nlinarith
    push_cast; rw [← hz]; linarith
  have hz_int : z ^ 2 < 1 := by exact_mod_cast hz2
  have hz0 : z = 0 := by nlinarith
  simp [hz, hz0]

private noncomputable def l2IntFinset (d : ℕ) (R : ℝ) :
    Finset (EuclideanSpace ℝ (Fin d)) :=
  let M : ℕ := ⌊R⌋₊
  (Finset.univ : Finset (Fin d → Set.Icc (-(M : ℤ)) (M : ℤ))).image
    fun g ↦ (WithLp.equiv 2 (Fin d → ℝ)).symm fun i ↦ ((g i).1 : ℝ)

private lemma mem_l2IntBall_mem_l2IntFinset {d : ℕ} {R : ℝ} (hR : 0 ≤ R)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ l2IntBall d R) :
    x ∈ l2IntFinset d R := by
  rw [mem_l2IntBall_iff] at hx
  let M : ℕ := ⌊R⌋₊
  have hg : ∀ i : Fin d, ∃ z : ℤ, x i = z ∧ |z| ≤ (M : ℤ) := fun i ↦ by
    obtain ⟨z, hz⟩ := hx.2 i
    have hxi : |x i| ≤ R := by
      have h1 : ‖x i‖ ^ 2 ≤ ‖x‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        exact Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖x j‖) (Finset.mem_univ i)
      have h2 : |x i| ^ 2 ≤ R ^ 2 := by
        simpa [Real.norm_eq_abs, sq_abs] using h1.trans (by nlinarith [norm_nonneg x])
      nlinarith [abs_nonneg (x i)]
    have hz_nat : z.natAbs ≤ M := by
      refine Nat.le_floor ?_
      have habs : ((z.natAbs : ℕ) : ℝ) = |x i| := by
        rw [hz, ← Int.cast_abs, Int.abs_eq_natAbs]; rfl
      exact habs.symm ▸ hxi
    refine ⟨z, hz, ?_⟩
    rw [Int.abs_eq_natAbs]
    exact_mod_cast hz_nat
  choose z hz_eq hz_bnd using hg
  refine Finset.mem_image.mpr ⟨fun i ↦ ⟨z i, Set.mem_Icc.mpr (abs_le.mp (hz_bnd i))⟩,
    Finset.mem_univ _, ?_⟩
  ext i; simp [hz_eq i]

private noncomputable def l2IntBallFinset (d : ℕ) (R : ℝ) :
    Finset (EuclideanSpace ℝ (Fin d)) := by
  classical
  exact (l2IntFinset d R).filter fun y ↦ y ∈ l2IntBall d R

private lemma coe_l2IntBallFinset_eq {d : ℕ} {R : ℝ} (hR : 0 ≤ R) :
    (l2IntBallFinset d R : Set (EuclideanSpace ℝ (Fin d))) = l2IntBall d R := by
  classical
  ext x; simp only [l2IntBallFinset, Finset.mem_coe, Finset.mem_filter]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨mem_l2IntBall_mem_l2IntFinset hR h, h⟩⟩

private lemma l2IntBall_isCompact (d : ℕ) (R : ℝ) : IsCompact (l2IntBall d R) := by
  by_cases hR : 0 ≤ R
  · rw [← coe_l2IntBallFinset_eq hR]
    exact (l2IntBallFinset d R).finite_toSet.isCompact
  · have hempty : l2IntBall d R = ∅ := by
      ext x; simp only [Set.mem_empty_iff_false, iff_false, mem_l2IntBall_iff]
      intro ⟨hx, _⟩; linarith [norm_nonneg x]
    rw [hempty]; exact isCompact_empty

private lemma card_pos_int_sum_le {k s : ℕ} (hks : k ≤ s) :
    (Finset.univ.filter fun a : Fin k → Fin (s + 1) ↦
      (∀ i, 1 ≤ (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ≤ s).card ≤ s.choose k := by
  let S : Finset (Fin k → Fin (s + 1)) :=
    Finset.univ.filter fun a ↦ (∀ i, 1 ≤ (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ≤ s
  let T : Finset (Finset (Fin s)) := (Finset.univ : Finset (Fin s)).powersetCard k
  let psum : (Fin k → Fin (s + 1)) → Fin k → ℕ := fun a i ↦
    ∑ j ∈ Finset.Iic i, (a j : ℕ)
  let φ : (Fin k → Fin (s + 1)) → Finset (Fin s) := fun a ↦
    Finset.univ.image fun i : Fin k ↦
      ⟨min (psum a i - 1) (s - 1), by
        rcases Nat.eq_zero_or_pos s with rfl | hs
        · obtain rfl : k = 0 := Nat.le_zero.mp hks; exact i.elim0
        · exact Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (Nat.sub_lt hs Nat.one_pos)⟩
  have hmaps : Set.MapsTo φ S T := fun a ha ↦ by
    rw [Finset.mem_coe, Finset.mem_powersetCard]
    refine ⟨Finset.subset_univ _, ?_⟩
    have ha_cond := (Finset.mem_filter.mp ha).2
    have hps_le : ∀ i : Fin k, psum a i ≤ s := fun i ↦
      (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _).trans ha_cond.2
    have hps_pos : ∀ i : Fin k, 1 ≤ psum a i := fun i ↦
      (ha_cond.1 i).trans (Finset.single_le_sum (f := fun j : Fin k ↦ (a j : ℕ))
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_Iic.mpr le_rfl))
    have hinj : Function.Injective fun i : Fin k ↦
        (⟨min (psum a i - 1) (s - 1), by
          rcases Nat.eq_zero_or_pos s with rfl | hs
          · obtain rfl : k = 0 := Nat.le_zero.mp hks; exact i.elim0
          · exact Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (Nat.sub_lt hs Nat.one_pos)⟩ :
          Fin s) := by
      have hstrict : StrictMono fun i : Fin k ↦ psum a i - 1 := fun i₁ i₂ hlt ↦ by
        have hsub : Finset.Iic i₁ ⊂ Finset.Iic i₂ :=
          ⟨Finset.Iic_subset_Iic.mpr hlt.le, fun hnot ↦
            hlt.not_ge (Finset.mem_Iic.mp (hnot (Finset.mem_Iic.mpr le_rfl)))⟩
        have hi₂_mem : i₂ ∈ Finset.Iic i₂ \ Finset.Iic i₁ :=
          Finset.mem_sdiff.mpr
            ⟨Finset.mem_Iic.mpr le_rfl, fun h ↦ hlt.not_ge (Finset.mem_Iic.mp h)⟩
        have hdiff_ge : 1 ≤ ∑ j ∈ Finset.Iic i₂ \ Finset.Iic i₁, (a j : ℕ) :=
          (ha_cond.1 i₂).trans (Finset.single_le_sum (f := fun j : Fin k ↦ (a j : ℕ))
            (fun _ _ ↦ Nat.zero_le _) hi₂_mem)
        have hsum_eq : psum a i₁ + ∑ j ∈ Finset.Iic i₂ \ Finset.Iic i₁, (a j : ℕ) =
            psum a i₂ := by
          dsimp [psum]; rw [add_comm, Finset.sum_sdiff hsub.subset]
        have h1 := hps_pos i₁
        dsimp only; omega
      intro i₁ i₂ hEq
      have hval := congrArg Fin.val hEq
      dsimp only at hval
      have hmin₁ : min (psum a i₁ - 1) (s - 1) = psum a i₁ - 1 :=
        min_eq_left (by have := hps_le i₁; have := hps_pos i₁; omega)
      have hmin₂ : min (psum a i₂ - 1) (s - 1) = psum a i₂ - 1 :=
        min_eq_left (by have := hps_le i₂; have := hps_pos i₂; omega)
      rw [hmin₁, hmin₂] at hval
      exact hstrict.injective hval
    have hφ_eq : φ a = Finset.univ.image _ := rfl
    rw [hφ_eq, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have hinjOn : (S : Set (Fin k → Fin (s + 1))).InjOn φ := by
    intro a₁ ha₁ a₂ ha₂ hEq
    have h1_cond := (Finset.mem_filter.mp (Finset.mem_coe.mp ha₁)).2
    have h2_cond := (Finset.mem_filter.mp (Finset.mem_coe.mp ha₂)).2
    have hps_le₁ : ∀ i : Fin k, psum a₁ i ≤ s := fun i ↦
      (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _).trans h1_cond.2
    have hps_le₂ : ∀ i : Fin k, psum a₂ i ≤ s := fun i ↦
      (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _).trans h2_cond.2
    have hps_pos₁ : ∀ i : Fin k, 1 ≤ psum a₁ i := fun i ↦
      (h1_cond.1 i).trans (Finset.single_le_sum (f := fun j : Fin k ↦ (a₁ j : ℕ))
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_Iic.mpr le_rfl))
    have hps_pos₂ : ∀ i : Fin k, 1 ≤ psum a₂ i := fun i ↦
      (h2_cond.1 i).trans (Finset.single_le_sum (f := fun j : Fin k ↦ (a₂ j : ℕ))
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_Iic.mpr le_rfl))
    let f₁ : Fin k → ℕ := fun i ↦ psum a₁ i - 1
    let f₂ : Fin k → ℕ := fun i ↦ psum a₂ i - 1
    have hf₁_mono : StrictMono f₁ := fun i₁ i₂ hlt ↦ by
      have hsub : Finset.Iic i₁ ⊂ Finset.Iic i₂ :=
        ⟨Finset.Iic_subset_Iic.mpr hlt.le, fun hnot ↦
          hlt.not_ge (Finset.mem_Iic.mp (hnot (Finset.mem_Iic.mpr le_rfl)))⟩
      have hi₂_mem : i₂ ∈ Finset.Iic i₂ \ Finset.Iic i₁ :=
        Finset.mem_sdiff.mpr
          ⟨Finset.mem_Iic.mpr le_rfl, fun h ↦ hlt.not_ge (Finset.mem_Iic.mp h)⟩
      have hdiff_ge : 1 ≤ ∑ j ∈ Finset.Iic i₂ \ Finset.Iic i₁, (a₁ j : ℕ) :=
        (h1_cond.1 i₂).trans (Finset.single_le_sum (f := fun j : Fin k ↦ (a₁ j : ℕ))
          (fun _ _ ↦ Nat.zero_le _) hi₂_mem)
      have hsum_eq : psum a₁ i₁ + ∑ j ∈ Finset.Iic i₂ \ Finset.Iic i₁, (a₁ j : ℕ) =
          psum a₁ i₂ := by
        dsimp [psum]; rw [add_comm, Finset.sum_sdiff hsub.subset]
      have h1 := hps_pos₁ i₁
      dsimp [f₁]; omega
    have hf₂_mono : StrictMono f₂ := fun i₁ i₂ hlt ↦ by
      have hsub : Finset.Iic i₁ ⊂ Finset.Iic i₂ :=
        ⟨Finset.Iic_subset_Iic.mpr hlt.le, fun hnot ↦
          hlt.not_ge (Finset.mem_Iic.mp (hnot (Finset.mem_Iic.mpr le_rfl)))⟩
      have hi₂_mem : i₂ ∈ Finset.Iic i₂ \ Finset.Iic i₁ :=
        Finset.mem_sdiff.mpr
          ⟨Finset.mem_Iic.mpr le_rfl, fun h ↦ hlt.not_ge (Finset.mem_Iic.mp h)⟩
      have hdiff_ge : 1 ≤ ∑ j ∈ Finset.Iic i₂ \ Finset.Iic i₁, (a₂ j : ℕ) :=
        (h2_cond.1 i₂).trans (Finset.single_le_sum (f := fun j : Fin k ↦ (a₂ j : ℕ))
          (fun _ _ ↦ Nat.zero_le _) hi₂_mem)
      have hsum_eq : psum a₂ i₁ + ∑ j ∈ Finset.Iic i₂ \ Finset.Iic i₁, (a₂ j : ℕ) =
          psum a₂ i₂ := by
        dsimp [psum]; rw [add_comm, Finset.sum_sdiff hsub.subset]
      have h1 := hps_pos₂ i₁
      dsimp [f₂]; omega
    have hset_eq : (Finset.univ.image f₁) = (Finset.univ.image f₂) := by
      have hval := congrArg (Finset.image Fin.val) hEq
      dsimp only [φ] at hval
      rw [Finset.image_image, Finset.image_image] at hval
      simp only [Function.comp_def] at hval
      have heq1 : (Finset.univ.image fun i : Fin k ↦
          min (psum a₁ i - 1) (s - 1)) = Finset.univ.image f₁ :=
        Finset.image_congr fun i _ ↦ min_eq_left (Nat.sub_le_sub_right (hps_le₁ i) 1)
      have heq2 : (Finset.univ.image fun i : Fin k ↦
          min (psum a₂ i - 1) (s - 1)) = Finset.univ.image f₂ :=
        Finset.image_congr fun i _ ↦ min_eq_left (Nat.sub_le_sub_right (hps_le₂ i) 1)
      rw [heq1, heq2] at hval
      exact hval
    have hps_eq : ∀ i : Fin k, psum a₁ i = psum a₂ i := by
      have hf_eq : ∀ i : Fin k, f₁ i = f₂ i := fun i ↦ by
        have hind : ∀ n : ℕ, ∀ j : Fin k, j.val = n → f₁ j = f₂ j := by
          intro n
          induction n using Nat.strong_induction_on with
          | _ n ih =>
            intro j hjn
            have hmem1 : f₁ j ∈ Finset.univ.image f₂ :=
              hset_eq ▸ Finset.mem_image_of_mem f₁ (Finset.mem_univ j)
            have hmem2 : f₂ j ∈ Finset.univ.image f₁ :=
              hset_eq.symm ▸ Finset.mem_image_of_mem f₂ (Finset.mem_univ j)
            obtain ⟨j₂, _, hj₂⟩ := Finset.mem_image.mp hmem1
            obtain ⟨j₁, _, hj₁⟩ := Finset.mem_image.mp hmem2
            rcases lt_trichotomy j₂ j with hlt | rfl | hgt
            · have heq := ih j₂.val (by omega) j₂ rfl
              have hlt1 : f₁ j₂ < f₁ j := hf₁_mono hlt
              rw [heq, hj₂] at hlt1
              exact absurd hlt1 (lt_irrefl _)
            · exact hj₂.symm
            · rcases lt_trichotomy j₁ j with hlt₁ | rfl | hgt₁
              · have heq := ih j₁.val (by omega) j₁ rfl
                have hlt2 : f₂ j₁ < f₂ j := hf₂_mono hlt₁
                rw [← heq, hj₁] at hlt2
                exact absurd hlt2 (lt_irrefl _)
              · exact hj₁
              · have hge1 : f₁ j < f₁ j₁ := hf₁_mono hgt₁
                have hge2 : f₂ j < f₂ j₂ := hf₂_mono hgt
                omega
        exact hind i.val i rfl
      intro i; have h1 := hps_pos₁ i; have h2 := hps_pos₂ i; have := hf_eq i
      dsimp [f₁, f₂] at this; omega
    funext i
    apply Fin.ext
    induction k with
    | zero => exact i.elim0
    | succ k' _ =>
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
      · have hz := hps_eq 0
        have hIic0 : Finset.Iic (0 : Fin (k' + 1)) = {0} := by
          ext j'; simp
        simpa [psum, hIic0] using hz
      · have hsucc := hps_eq j.succ
        have hcast := hps_eq j.castSucc
        have hIic : Finset.Iic j.succ = insert j.succ (Finset.Iic j.castSucc) := by
          ext j'; simp only [Finset.mem_Iic, Finset.mem_insert, Fin.ext_iff, Fin.le_def,
            Fin.val_succ, Fin.val_castSucc]; omega
        have hnot : j.succ ∉ Finset.Iic j.castSucc := by
          simp [Finset.mem_Iic, Fin.le_def, Fin.val_succ, Fin.val_castSucc]
        dsimp [psum] at hsucc hcast
        rw [hIic, Finset.sum_insert hnot, Finset.sum_insert hnot] at hsucc
        omega
  refine (Finset.card_le_card_of_injOn φ hmaps hinjOn).trans ?_
  simp [T, Finset.card_powersetCard, Fintype.card_fin]

private lemma card_l2IntBall_le_sum {d : ℕ} {R : ℝ} (hR : 1 ≤ R)
    (hs_lt : ⌊R ^ 2⌋₊ < d) :
    (l2IntBallFinset d R).card ≤
      1 + ∑ k ∈ Finset.Icc 1 ⌊R ^ 2⌋₊, d.choose k * 2 ^ k * ⌊R ^ 2⌋₊.choose k := by
  classical
  set s : ℕ := ⌊R ^ 2⌋₊
  have hs1 : 1 ≤ s := Nat.le_floor (by push_cast; nlinarith)
  let supp : EuclideanSpace ℝ (Fin d) → Finset (Fin d) := fun x ↦
    Finset.univ.filter fun i ↦ x i ≠ 0
  let B0 : Finset (EuclideanSpace ℝ (Fin d)) :=
    (l2IntBallFinset d R).filter fun x ↦ supp x = ∅
  let Bk : ℕ → Finset (EuclideanSpace ℝ (Fin d)) := fun k ↦
    (l2IntBallFinset d R).filter fun x ↦ (supp x).card = k
  have hmem_ball : ∀ x ∈ l2IntBallFinset d R, x ∈ l2IntBall d R := fun x hx ↦ by
    have := Finset.mem_coe.mpr hx
    rwa [coe_l2IntBallFinset_eq (by linarith)] at this
  have hsupp_le : ∀ x ∈ l2IntBallFinset d R, (supp x).card ≤ s := fun x hx ↦ by
    have hxb := mem_l2IntBall_iff.mp (hmem_ball x hx)
    have hnorm_sq : ‖x‖ ^ 2 ≤ R ^ 2 := by nlinarith [norm_nonneg x]
    have hsum_ge : ((supp x).card : ℝ) ≤ ∑ i ∈ supp x, ‖x i‖ ^ 2 := by
      have hterm : ∀ i ∈ supp x, (1 : ℝ) ≤ ‖x i‖ ^ 2 := fun i hi ↦ by
        have hne : x i ≠ 0 := (Finset.mem_filter.mp hi).2
        obtain ⟨z, hz⟩ := hxb.2 i
        have hzne : z ≠ 0 := fun h0 ↦ hne (by simp [hz, h0])
        have hz1 : (1 : ℝ) ≤ (z : ℝ) ^ 2 := by
          have : (1 : ℤ) ≤ z ^ 2 := by
            rcases Int.lt_trichotomy z 0 with hneg | rfl | hpos
            · nlinarith
            · exact absurd rfl hzne
            · nlinarith
          exact_mod_cast this
        simpa [Real.norm_eq_abs, sq_abs, hz] using hz1
      simpa using Finset.sum_le_sum hterm
    have hsub_sum : ∑ i ∈ supp x, ‖x i‖ ^ 2 ≤ ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun _ _ _ ↦ sq_nonneg _
    exact Nat.le_floor (hsum_ge.trans (hsub_sum.trans hnorm_sq))
  have hcover : l2IntBallFinset d R ⊆
      B0 ∪ (Finset.Icc 1 s).biUnion Bk := fun x hx ↦ by
    by_cases h0 : (supp x).card = 0
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx, Finset.card_eq_zero.mp h0⟩)
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨(supp x).card, Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero h0, hsupp_le x hx⟩,
          Finset.mem_filter.mpr ⟨hx, rfl⟩⟩)
  have hB0_card : B0.card ≤ 1 := by
    refine Finset.card_le_one.mpr fun x hx y hy ↦ ?_
    have hx0 := (Finset.filter_eq_empty_iff.mp (Finset.mem_filter.mp hx).2)
    have hy0 := (Finset.filter_eq_empty_iff.mp (Finset.mem_filter.mp hy).2)
    ext i
    have hxi : x i = 0 := not_ne_iff.mp (hx0 (Finset.mem_univ i))
    have hyi : y i = 0 := not_ne_iff.mp (hy0 (Finset.mem_univ i))
    rw [hxi, hyi]
  have hBk_card : ∀ k ∈ Finset.Icc 1 s,
      (Bk k).card ≤ d.choose k * 2 ^ k * s.choose k := fun k hk ↦ by
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hks : k ≤ s := (Finset.mem_Icc.mp hk).2
    have hkd : k ≤ d := hks.trans hs_lt.le
    rw [Finset.card_eq_sum_card_fiberwise (f := supp)
      (t := (Finset.univ : Finset (Fin d)).powersetCard k)
      fun x hx ↦ Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _, (Finset.mem_filter.mp hx).2⟩]
    have hfib : ∀ I ∈ (Finset.univ : Finset (Fin d)).powersetCard k,
        ((Bk k).filter fun x ↦ supp x = I).card ≤ 2 ^ k * s.choose k := fun I hI ↦ by
      have hIcard : I.card = k := (Finset.mem_powersetCard.mp hI).2
      let emb : Fin k ≃o I := I.orderIsoOfFin hIcard
      let A : Finset (Fin k → Fin (s + 1)) :=
        Finset.univ.filter fun a ↦ (∀ i, 1 ≤ (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ≤ s
      let enc : EuclideanSpace ℝ (Fin d) → (Fin k → Bool) × (Fin k → Fin (s + 1)) := fun x ↦
        (fun i ↦ decide (0 < x (emb i).1),
         fun i ↦ ⟨min (Int.natAbs (Int.floor (x (emb i).1)) ^ 2) s,
           Nat.lt_succ_of_le (min_le_right _ _)⟩)
      have henc_maps : Set.MapsTo enc ((Bk k).filter fun x ↦ supp x = I)
          ((Finset.univ : Finset (Fin k → Bool)) ×ˢ A : Finset _) := fun x hx ↦ by
        rw [Finset.mem_coe, Finset.mem_product]
        refine ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩⟩
        · have hxBk := (Finset.mem_filter.mp hx).1
          have hx_ball := mem_l2IntBall_iff.mp (hmem_ball x (Finset.mem_filter.mp hxBk).1)
          have hx_supp : supp x = I := (Finset.mem_filter.mp hx).2
          have hnorm_sq : ‖x‖ ^ 2 ≤ R ^ 2 := by nlinarith [norm_nonneg x]
          have hcoord_sq : ∀ i : Fin k,
              1 ≤ (Int.natAbs (Int.floor (x (emb i).1))) ^ 2 ∧
                (Int.natAbs (Int.floor (x (emb i).1))) ^ 2 ≤ s := fun i ↦ by
            have hmemI : (emb i).1 ∈ I := (emb i).2
            have hne : x (emb i).1 ≠ 0 := by
              have hmem : (emb i).1 ∈ supp x := by rw [hx_supp]; exact (emb i).2
              exact (Finset.mem_filter.mp hmem).2
            obtain ⟨z, hz⟩ := hx_ball.2 (emb i).1
            have hfl : Int.floor (x (emb i).1) = z := by rw [hz]; exact Int.floor_intCast z
            have hzne : z ≠ 0 := fun h0 ↦ hne (by simp [hz, h0])
            have hz1 : 1 ≤ z.natAbs ^ 2 := by
              have : 1 ≤ z.natAbs := Int.natAbs_pos.mpr hzne
              nlinarith
            have hle_norm : ((z.natAbs ^ 2 : ℕ) : ℝ) ≤ R ^ 2 := by
              have h1 : ‖x (emb i).1‖ ^ 2 ≤ ‖x‖ ^ 2 := by
                rw [EuclideanSpace.norm_sq_eq]
                exact Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖x j‖) (Finset.mem_univ _)
              have hcast : ((z.natAbs ^ 2 : ℕ) : ℝ) = (x (emb i).1) ^ 2 := by
                have hsq : ((z.natAbs ^ 2 : ℕ) : ℝ) = (z : ℝ) ^ 2 := by
                  norm_cast; simp
                rw [hsq, hz]
              rw [hcast]
              simpa [Real.norm_eq_abs, sq_abs] using h1.trans hnorm_sq
            rw [hfl]
            exact ⟨hz1, Nat.le_floor hle_norm⟩
          · intro i
            dsimp [enc]
            rw [min_eq_left (hcoord_sq i).2]
            exact (hcoord_sq i).1
        · have hxBk := (Finset.mem_filter.mp hx).1
          have hx_ball := mem_l2IntBall_iff.mp (hmem_ball x (Finset.mem_filter.mp hxBk).1)
          have hnorm_sq : ‖x‖ ^ 2 ≤ R ^ 2 := by nlinarith [norm_nonneg x]
          have hsum_le : ((∑ i : Fin k, ((enc x).2 i : ℕ) : ℕ) : ℝ) ≤ R ^ 2 := by
            have hterm : ∀ i : Fin k, ((enc x).2 i : ℕ) ≤
                (Int.natAbs (Int.floor (x (emb i).1))) ^ 2 := fun i ↦ by
              dsimp [enc]; exact min_le_left _ _
            have hcast : ∀ i : Fin k,
                (((Int.natAbs (Int.floor (x (emb i).1))) ^ 2 : ℕ) : ℝ) =
                  ‖x (emb i).1‖ ^ 2 := fun i ↦ by
              obtain ⟨z, hz⟩ := hx_ball.2 (emb i).1
              have hfl : Int.floor (x (emb i).1) = z := by rw [hz]; exact Int.floor_intCast z
              rw [hfl]
              have hsq : ((z.natAbs ^ 2 : ℕ) : ℝ) = (z : ℝ) ^ 2 := by
                norm_cast; simp
              rw [hsq, ← hz]
              simp [Real.norm_eq_abs, sq_abs]
            have hle_sum : ((∑ i : Fin k, ((enc x).2 i : ℕ) : ℕ) : ℝ) ≤
                ∑ i : Fin k, ‖x (emb i).1‖ ^ 2 := by
              push_cast
              refine Finset.sum_le_sum fun i _ ↦ ?_
              rw [← hcast i]
              exact_mod_cast hterm i
            have hemb_sum : ∑ i : Fin k, ‖x (emb i).1‖ ^ 2 = ∑ j ∈ I, ‖x j‖ ^ 2 := by
              rw [← Finset.sum_coe_sort I fun j ↦ ‖x j‖ ^ 2]
              exact Fintype.sum_equiv emb.toEquiv _ _ fun _ ↦ rfl
            have hsub : ∑ j ∈ I, ‖x j‖ ^ 2 ≤ ‖x‖ ^ 2 := by
              rw [EuclideanSpace.norm_sq_eq]
              exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                fun _ _ _ ↦ sq_nonneg _
            exact hle_sum.trans (hemb_sum.symm ▸ hsub.trans hnorm_sq)
          exact Nat.le_floor hsum_le
      have henc_inj : (((Bk k).filter fun x ↦ supp x = I : Finset _) :
          Set (EuclideanSpace ℝ (Fin d))).InjOn enc := fun x hx y hy hEq ↦ by
        have hx_mem := Finset.mem_filter.mp (Finset.mem_coe.mp hx)
        have hy_mem := Finset.mem_filter.mp (Finset.mem_coe.mp hy)
        have hx_ball := mem_l2IntBall_iff.mp (hmem_ball x (Finset.mem_filter.mp hx_mem.1).1)
        have hy_ball := mem_l2IntBall_iff.mp (hmem_ball y (Finset.mem_filter.mp hy_mem.1).1)
        have hx_supp : supp x = I := hx_mem.2
        have hy_supp : supp y = I := hy_mem.2
        have hx_norm : ‖x‖ ^ 2 ≤ R ^ 2 := by nlinarith [norm_nonneg x]
        have hy_norm : ‖y‖ ^ 2 ≤ R ^ 2 := by nlinarith [norm_nonneg y]
        ext j
        by_cases hj : j ∈ I
        · obtain ⟨i, hi⟩ := emb.toEquiv.surjective ⟨j, hj⟩
          have hj_eq : (emb i).1 = j := congrArg Subtype.val hi
          have hsign : decide (0 < x j) = decide (0 < y j) := by
            simpa [enc, hj_eq] using congrFun (congrArg Prod.fst hEq) i
          have hmag : ((enc x).2 i : ℕ) = ((enc y).2 i : ℕ) := by
            simpa using congrArg Fin.val (congrFun (congrArg Prod.snd hEq) i)
          obtain ⟨zx, hzx⟩ := hx_ball.2 j
          obtain ⟨zy, hzy⟩ := hy_ball.2 j
          have hflx : Int.floor (x j) = zx := by rw [hzx]; exact Int.floor_intCast zx
          have hfly : Int.floor (y j) = zy := by rw [hzy]; exact Int.floor_intCast zy
          have hle_sx : zx.natAbs ^ 2 ≤ s := by
            refine Nat.le_floor ?_
            have h1 : ‖x j‖ ^ 2 ≤ ‖x‖ ^ 2 := by
              rw [EuclideanSpace.norm_sq_eq]
              exact Finset.single_le_sum (f := fun t : Fin d ↦ ‖x t‖ ^ 2)
                (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)
            have hcast : ((zx.natAbs ^ 2 : ℕ) : ℝ) = ‖x j‖ ^ 2 := by
              have hsq : ((zx.natAbs ^ 2 : ℕ) : ℝ) = (zx : ℝ) ^ 2 := by
                norm_cast; simp
              rw [hsq, ← hzx]; simp [Real.norm_eq_abs, sq_abs]
            rw [hcast]; exact h1.trans hx_norm
          have hle_sy : zy.natAbs ^ 2 ≤ s := by
            refine Nat.le_floor ?_
            have h1 : ‖y j‖ ^ 2 ≤ ‖y‖ ^ 2 := by
              rw [EuclideanSpace.norm_sq_eq]
              exact Finset.single_le_sum (f := fun t : Fin d ↦ ‖y t‖ ^ 2)
                (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)
            have hcast : ((zy.natAbs ^ 2 : ℕ) : ℝ) = ‖y j‖ ^ 2 := by
              have hsq : ((zy.natAbs ^ 2 : ℕ) : ℝ) = (zy : ℝ) ^ 2 := by
                norm_cast; simp
              rw [hsq, ← hzy]; simp [Real.norm_eq_abs, sq_abs]
            rw [hcast]; exact h1.trans hy_norm
          have hsq_eq : zx.natAbs ^ 2 = zy.natAbs ^ 2 := by
            dsimp [enc] at hmag
            rw [hj_eq, hflx, hfly, min_eq_left hle_sx, min_eq_left hle_sy] at hmag
            exact hmag
          have habs_eq : zx.natAbs = zy.natAbs :=
            Nat.pow_left_injective (by norm_num : 2 ≠ 0) hsq_eq
          have hx_ne : x j ≠ 0 := by
            have hjx : j ∈ supp x := hx_supp.symm ▸ hj
            exact (Finset.mem_filter.mp hjx).2
          have hy_ne : y j ≠ 0 := by
            have hjy : j ∈ supp y := hy_supp.symm ▸ hj
            exact (Finset.mem_filter.mp hjy).2
          have hzx_ne : zx ≠ 0 := fun h0 ↦ hx_ne (by simp [hzx, h0])
          have hzy_ne : zy ≠ 0 := fun h0 ↦ hy_ne (by simp [hzy, h0])
          rcases Int.natAbs_eq zx with hpx | hnx <;> rcases Int.natAbs_eq zy with hpy | hny
          · have : zx = zy := by omega
            rw [hzx, hzy, this]
          · have hxp : 0 < x j := by rw [hzx]; exact_mod_cast (by omega : 0 < zx)
            have hyp : ¬ 0 < y j := by rw [hzy]; exact_mod_cast (by omega : ¬ 0 < zy)
            simp [hxp, hyp] at hsign
          · have hxp : ¬ 0 < x j := by rw [hzx]; exact_mod_cast (by omega : ¬ 0 < zx)
            have hyp : 0 < y j := by rw [hzy]; exact_mod_cast (by omega : 0 < zy)
            simp [hxp, hyp] at hsign
          · have : zx = zy := by omega
            rw [hzx, hzy, this]
        · have hx0 : x j = 0 := not_ne_iff.mp fun hne ↦ hj (hx_supp ▸
            Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩)
          have hy0 : y j = 0 := not_ne_iff.mp fun hne ↦ hj (hy_supp ▸
            Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩)
          rw [hx0, hy0]
      refine (Finset.card_le_card_of_injOn enc henc_maps henc_inj).trans ?_
      rw [Finset.card_product]
      change (Finset.univ : Finset (Fin k → Bool)).card * A.card ≤ 2 ^ k * s.choose k
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      exact Nat.mul_le_mul_left _ (card_pos_int_sum_le hks)
    calc ∑ I ∈ (Finset.univ : Finset (Fin d)).powersetCard k,
            ((Bk k).filter fun x ↦ supp x = I).card
        ≤ ∑ _I ∈ (Finset.univ : Finset (Fin d)).powersetCard k, (2 ^ k * s.choose k) :=
          Finset.sum_le_sum hfib
      _ = d.choose k * (2 ^ k * s.choose k) := by
          rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
            smul_eq_mul]
      _ = d.choose k * 2 ^ k * s.choose k := by ring
  calc (l2IntBallFinset d R).card
      ≤ (B0 ∪ (Finset.Icc 1 s).biUnion Bk).card := Finset.card_le_card hcover
    _ ≤ B0.card + ((Finset.Icc 1 s).biUnion Bk).card := Finset.card_union_le _ _
    _ ≤ 1 + ∑ k ∈ Finset.Icc 1 s, (Bk k).card :=
        Nat.add_le_add hB0_card Finset.card_biUnion_le
    _ ≤ 1 + ∑ k ∈ Finset.Icc 1 s, d.choose k * 2 ^ k * s.choose k :=
        Nat.add_le_add_left (Finset.sum_le_sum hBk_card) 1

private lemma log_card_l2IntBall_le {d : ℕ} {R : ℝ} (hR : 1 ≤ R)
    (hs_lt : ⌊R ^ 2⌋₊ < d) :
    Real.log ((l2IntBallFinset d R).card : ℝ) ≤ 5 * l2IntEntropy d R := by
  set s : ℕ := ⌊R ^ 2⌋₊
  have hs1 : 1 ≤ s := Nat.le_floor (by push_cast; nlinarith)
  have hs_pos : (0 : ℝ) < s := by exact_mod_cast hs1
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hsd : (s : ℝ) < d := by exact_mod_cast hs_lt
  have hH2 : l2IntEntropy d R = (s : ℝ) * Real.log (Real.exp 1 * (d : ℝ) / (s : ℝ)) := by
    rw [l2IntEntropy_of_one_le hR, Nat.min_eq_right hs_lt.le]
  have hH2_ge_s : (s : ℝ) ≤ l2IntEntropy d R := by
    rw [hH2]
    have hlog1 : 1 ≤ Real.log (Real.exp 1 * (d : ℝ) / (s : ℝ)) := by
      conv_lhs => rw [← Real.log_exp 1]
      refine Real.log_le_log (Real.exp_pos 1) ?_
      rw [mul_div_assoc]
      exact le_mul_of_one_le_right (Real.exp_pos 1).le ((one_le_div hs_pos).mpr hsd.le)
    exact le_mul_of_one_le_right hs_pos.le hlog1
  have hterm : ∀ k ∈ Finset.Icc 1 s,
      ((d.choose k * 2 ^ k * s.choose k : ℕ) : ℝ) ≤ Real.exp (4 * l2IntEntropy d R) := by
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hks : k ≤ s := (Finset.mem_Icc.mp hk).2
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk1
    have hks_r : (k : ℝ) ≤ s := by exact_mod_cast hks
    have hc1 : (d.choose k : ℝ) ≤ (Real.exp 1 * (d : ℝ) / (k : ℝ)) ^ k :=
      ProbabilityTheory.choose_le_exp_mul_div_pow hk1
    have hc2 : (s.choose k : ℝ) ≤ (Real.exp 1 * (s : ℝ) / (k : ℝ)) ^ k :=
      ProbabilityTheory.choose_le_exp_mul_div_pow hk1
    have hprod : ((d.choose k * 2 ^ k * s.choose k : ℕ) : ℝ) ≤
        (2 * Real.exp 1 ^ 2 * (d : ℝ) * (s : ℝ) / (k : ℝ) ^ 2) ^ k := by
      push_cast
      have hrhs : (2 * Real.exp 1 ^ 2 * (d : ℝ) * (s : ℝ) / (k : ℝ) ^ 2) ^ k =
          (Real.exp 1 * (d : ℝ) / (k : ℝ)) ^ k * (2 : ℝ) ^ k *
            (Real.exp 1 * (s : ℝ) / (k : ℝ)) ^ k := by
        rw [← mul_pow, ← mul_pow]; congr 1; ring
      rw [hrhs]
      exact mul_le_mul (mul_le_mul hc1 le_rfl (by positivity) (by positivity))
        hc2 (by positivity) (by positivity)
    have hlog_k : (k : ℝ) * Real.log (2 * Real.exp 1 ^ 2 * (d : ℝ) * (s : ℝ) / (k : ℝ) ^ 2) ≤
        4 * l2IntEntropy d R := by
      have hsplit : 2 * Real.exp 1 ^ 2 * (d : ℝ) * (s : ℝ) / (k : ℝ) ^ 2 =
          (Real.exp 1 * (d : ℝ) / (s : ℝ)) * (2 * Real.exp 1 * ((s : ℝ) / (k : ℝ)) ^ 2) := by
        field_simp [hs_pos.ne', hk_pos.ne']
      rw [hsplit, Real.log_mul (by positivity) (by positivity), mul_add]
      have h1 : (k : ℝ) * Real.log (Real.exp 1 * (d : ℝ) / (s : ℝ)) ≤ l2IntEntropy d R := by
        rw [hH2]
        have hlog_nn : 0 ≤ Real.log (Real.exp 1 * (d : ℝ) / (s : ℝ)) := by
          apply Real.log_nonneg; rw [one_le_div hs_pos]
          nlinarith [Real.one_le_exp zero_le_one]
        exact mul_le_mul_of_nonneg_right hks_r hlog_nn
      have h2 : (k : ℝ) * Real.log (2 * Real.exp 1 * ((s : ℝ) / (k : ℝ)) ^ 2) ≤ 3 * (s : ℝ) := by
        have hlog2e : Real.log (2 * Real.exp 1) ≤ 2 := by
          rw [Real.log_mul two_ne_zero (Real.exp_pos 1).ne', Real.log_exp]
          have h2le : Real.log 2 ≤ 1 :=
            (Real.log_le_iff_le_exp zero_lt_two).mpr (by linarith [Real.add_one_le_exp (1 : ℝ)])
          linarith
        have hlog_sk : Real.log (((s : ℝ) / (k : ℝ)) ^ 2) ≤ 2 * ((s : ℝ) / (k : ℝ) - 1) := by
          rw [Real.log_pow, Nat.cast_ofNat]
          have hle1 : Real.log ((s : ℝ) / (k : ℝ)) ≤ (s : ℝ) / (k : ℝ) - 1 :=
            Real.log_le_sub_one_of_pos (div_pos hs_pos hk_pos)
          linarith
        rw [Real.log_mul (by positivity) (by positivity)]
        have hk_sum : (k : ℝ) * (2 + 2 * ((s : ℝ) / (k : ℝ) - 1)) = 2 * (s : ℝ) := by
          field_simp [hk_pos.ne']; ring
        have hstep : (k : ℝ) * (Real.log (2 * Real.exp 1) + Real.log (((s : ℝ) / (k : ℝ)) ^ 2)) ≤
            (k : ℝ) * (2 + 2 * ((s : ℝ) / (k : ℝ) - 1)) :=
          mul_le_mul_of_nonneg_left (by linarith) hk_pos.le
        linarith [hk_sum, hstep]
      linarith [h1, h2, hH2_ge_s]
    have hpow_le : (2 * Real.exp 1 ^ 2 * (d : ℝ) * (s : ℝ) / (k : ℝ) ^ 2) ^ k ≤
        Real.exp (4 * l2IntEntropy d R) := by
      have hbase_pos : 0 < 2 * Real.exp 1 ^ 2 * (d : ℝ) * (s : ℝ) / (k : ℝ) ^ 2 := by positivity
      rw [← Real.exp_log hbase_pos, ← Real.exp_nat_mul]
      exact Real.exp_le_exp.mpr hlog_k
    exact hprod.trans hpow_le
  have hsum_le : ((l2IntBallFinset d R).card : ℝ) ≤
      1 + (s : ℝ) * Real.exp (4 * l2IntEntropy d R) := by
    have hnat : ((l2IntBallFinset d R).card : ℝ) ≤
        1 + ∑ k ∈ Finset.Icc 1 s, ((d.choose k * 2 ^ k * s.choose k : ℕ) : ℝ) := by
      exact_mod_cast card_l2IntBall_le_sum hR hs_lt
    have hsum_r : ∑ k ∈ Finset.Icc 1 s, ((d.choose k * 2 ^ k * s.choose k : ℕ) : ℝ) ≤
        (s : ℝ) * Real.exp (4 * l2IntEntropy d R) := by
      calc ∑ k ∈ Finset.Icc 1 s, ((d.choose k * 2 ^ k * s.choose k : ℕ) : ℝ)
          ≤ ∑ _k ∈ Finset.Icc 1 s, Real.exp (4 * l2IntEntropy d R) := Finset.sum_le_sum hterm
        _ = (s : ℝ) * Real.exp (4 * l2IntEntropy d R) := by
            rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]; congr 1
    linarith
  have hexp_ge1 : (1 : ℝ) ≤ Real.exp (4 * l2IntEntropy d R) :=
    Real.one_le_exp (by linarith [hH2_ge_s])
  have hfin_le : ((l2IntBallFinset d R).card : ℝ) ≤ Real.exp (5 * l2IntEntropy d R) := by
    have h1s : 1 + (s : ℝ) ≤ Real.exp (l2IntEntropy d R) := by
      have hadd := Real.add_one_le_exp (s : ℝ)
      have hexp_mono : Real.exp (s : ℝ) ≤ Real.exp (l2IntEntropy d R) :=
        Real.exp_le_exp.mpr hH2_ge_s
      linarith
    calc ((l2IntBallFinset d R).card : ℝ)
        ≤ 1 + (s : ℝ) * Real.exp (4 * l2IntEntropy d R) := hsum_le
      _ ≤ (1 + (s : ℝ)) * Real.exp (4 * l2IntEntropy d R) := by nlinarith
      _ ≤ Real.exp (l2IntEntropy d R) * Real.exp (4 * l2IntEntropy d R) :=
          mul_le_mul_of_nonneg_right h1s (Real.exp_pos _).le
      _ = Real.exp (5 * l2IntEntropy d R) := by rw [← Real.exp_add]; congr 1; ring
  have hcard_pos : (0 : ℝ) < (l2IntBallFinset d R).card := by
    have h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ l2IntBallFinset d R := by
      rw [← Finset.mem_coe, coe_l2IntBallFinset_eq (by linarith)]
      exact zero_mem_l2IntBall (by linarith)
    exact Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨0, h0⟩)
  exact (Real.log_le_log hcard_pos hfin_le).trans_eq (Real.log_exp _)

/-- Anchored uniform convergence sample complexity upper bound on $X_R^{(2)} = B_R^{(2)} \cap
\mathbb{Z}^d$:
$m_{X_R^{(2)}}^{\mathrm{a-UC}}(\varepsilon, \delta; \mathfrak{D}) \le
\lceil C (R^2 / \varepsilon^2) (H_2(d, R) + \log(1/\delta)) \rceil$ for all $d \in \mathbb{N}$,
$R > 0$, $\varepsilon > 0$, and $\delta \in (0, 1)$. -/
theorem l2_int_anchoredUC_upper :
    ∃ C : ℝ, 0 < C ∧
      ∀ (d : ℕ) {R : ℝ}, 0 < R → ∀ {Z : Type*} [MeasurableSpace Z]
        {f : EuclideanSpace ℝ (Fin d) → Z → ℝ},
        (∀ x ∈ l2IntBall d R, Measurable (f x)) →
        (∀ z : Z, LipschitzOnWith 1 (fun x ↦ f x z) (l2IntBall d R)) →
        ∀ (𝔇 : Set (Measure Z)), (∀ D ∈ 𝔇, IsProbabilityMeasure D) →
        ∀ {ε δ : ℝ}, 0 < ε → 0 < δ → δ < 1 →
          anchoredUCSampleComplexity (l2IntBall d R) f ε δ 𝔇 ≤
            Nat.ceil (C * (R ^ 2 / ε ^ 2) * (l2IntEntropy d R + Real.log (1 / δ))) := by
  obtain ⟨Ccov, hCcov_pos, hcov_uc⟩ := anchoredUCSampleComplexity_le_of_covering
  refine ⟨5 * Ccov, by positivity, ?_⟩
  intro d R hR Z _ f hmeas hlip 𝔇 hprob ε δ hε hδ0 hδ1
  let C : ℝ := 5 * Ccov
  have hlog_pos : 0 < Real.log (1 / δ) := Real.log_pos ((one_lt_div hδ0).mpr hδ1)
  have hH2_nn : 0 ≤ l2IntEntropy d R := l2IntEntropy_nonneg d R
  by_cases htriv : R < 1 ∨ d = 0
  · have hsing : l2IntBall d R = {0} := by
      rcases htriv with hR1 | rfl
      · exact l2IntBall_eq_singleton_zero_of_lt_one hR.le hR1
      · refine Subset.antisymm (fun x _ ↦ Subsingleton.elim x 0)
          (singleton_subset_iff.mpr (zero_mem_l2IntBall hR.le))
    have hceil_pos : 1 ≤ Nat.ceil (C * (R ^ 2 / ε ^ 2) * (l2IntEntropy d R + Real.log (1 / δ))) :=
      Nat.ceil_pos.mpr (by positivity)
    refine (anchoredUCSampleComplexity_le_of_isUCSampleSize ?_).trans
      (by exact_mod_cast hceil_pos)
    refine isUCSampleSize_iff.mpr ⟨Nat.one_pos, fun D hD ↦ ?_⟩
    have _ : IsProbabilityMeasure D := hprob D hD
    have huniv : {S : Fin 1 → Z | ∀ x ∈ l2IntBall d R,
        |populationLoss (anchoredLoss f) D x - empiricalLoss (anchoredLoss f) S x| ≤ ε} =
        Set.univ := by
      ext S; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      intro x hx
      rw [hsing, Set.mem_singleton_iff] at hx
      rw [hx, populationLoss_anchoredLoss_zero, empiricalLoss_anchoredLoss_zero, sub_self,
        abs_zero]
      exact hε.le
    rw [huniv, probReal_univ]; linarith
  · push Not at htriv
    obtain ⟨hR1, hd0⟩ := htriv
    have hd1 : 1 ≤ d := Nat.pos_of_ne_zero hd0
    have hK_comp : IsCompact (l2IntBall d R) := l2IntBall_isCompact d R
    have h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ l2IntBall d R := zero_mem_l2IntBall hR.le
    have hK_rad : ∀ x ∈ l2IntBall d R, ‖x‖ ≤ R := fun x hx ↦ (mem_l2IntBall_iff.mp hx).1
    by_cases hlarge : d ≤ ⌊R ^ 2⌋₊
    · have hH2_eq : l2IntEntropy d R = d := l2IntEntropy_eq_d_of_le_floor_sq hd1 hR1 hlarge
      have hcov : ∀ η : ℝ, 0 < η → η < 1 →
          (Metric.externalCoveringNumber (Real.toNNReal (η * R)) (l2IntBall d R) : ℝ≥0∞) ≤
            ENNReal.ofReal ((3 / η) ^ (d : ℝ)) := fun η hη0 hη1 ↦ by
        have hmono := ENat.toENNReal_le.mpr
          (Metric.externalCoveringNumber_mono_set (l2IntBall_subset_l2Ball d R)
            (ε := Real.toNNReal (η * R)))
        have hvol := externalCoveringNumber_le_volumetric (K := l2Ball d R)
          ⟨0, zero_mem_l2Ball hR.le⟩ (fun _ hx ↦ mem_l2Ball_iff.mp hx) (mul_pos hη0 hR)
        rw [finrank_euclideanSpace_fin] at hvol
        have h12 : 1 + 2 * R / (η * R) ≤ 3 / η := by
          rw [show 1 + 2 * R / (η * R) = 1 + 2 / η by field_simp [hR.ne', hη0.ne']]
          have h1 : 1 ≤ 1 / η := (one_le_div hη0).mpr hη1.le
          linarith [show (3 / η : ℝ) = 1 / η + 2 / η by ring]
        exact (hmono.trans hvol).trans (ENNReal.ofReal_le_ofReal
          ((pow_le_pow_left₀ (by positivity) h12 d).trans_eq (Real.rpow_natCast _ d).symm))
      have huc := hcov_uc hK_comp h0 hR hK_rad hmeas hlip (by exact_mod_cast hd1 : (1 : ℝ) ≤ d)
        hcov 𝔇 hprob hε hδ0 hδ1
      rw [hH2_eq]
      refine huc.trans ?_
      have hle_arg : Ccov * (R ^ 2 / ε ^ 2) * ((d : ℝ) + Real.log (1 / δ)) ≤
          C * (R ^ 2 / ε ^ 2) * ((d : ℝ) + Real.log (1 / δ)) := by
        have hC_ge : Ccov ≤ C := by dsimp [C]; linarith
        have hmul1 : Ccov * (R ^ 2 / ε ^ 2) * ((d : ℝ) + Real.log (1 / δ)) =
            (R ^ 2 / ε ^ 2) * ((d : ℝ) + Real.log (1 / δ)) * Ccov := by ring
        have hmul2 : C * (R ^ 2 / ε ^ 2) * ((d : ℝ) + Real.log (1 / δ)) =
            (R ^ 2 / ε ^ 2) * ((d : ℝ) + Real.log (1 / δ)) * C := by ring
        rw [hmul1, hmul2]
        exact mul_le_mul_of_nonneg_left hC_ge (by positivity)
      exact_mod_cast Nat.ceil_mono hle_arg
    · push Not at hlarge
      have hs1 : 1 ≤ ⌊R ^ 2⌋₊ := Nat.le_floor (by push_cast; nlinarith)
      have hH2_ge1 : 1 ≤ l2IntEntropy d R := by
        rw [l2IntEntropy_of_one_le hR1, Nat.min_eq_right hlarge.le]
        have hs_pos : (0 : ℝ) < ⌊R ^ 2⌋₊ := by exact_mod_cast hs1
        have hsd : (⌊R ^ 2⌋₊ : ℝ) ≤ d := by exact_mod_cast hlarge.le
        have hlog1 : 1 ≤ Real.log (Real.exp 1 * (d : ℝ) / (⌊R ^ 2⌋₊ : ℝ)) := by
          conv_lhs => rw [← Real.log_exp 1]
          refine Real.log_le_log (Real.exp_pos 1) ?_
          rw [mul_div_assoc]
          exact le_mul_of_one_le_right (Real.exp_pos 1).le ((one_le_div hs_pos).mpr hsd)
        have hs_r : (1 : ℝ) ≤ ⌊R ^ 2⌋₊ := by exact_mod_cast hs1
        nlinarith
      have hcov : ∀ η : ℝ, 0 < η → η < 1 →
          (Metric.externalCoveringNumber (Real.toNNReal (η * R)) (l2IntBall d R) : ℝ≥0∞) ≤
            ENNReal.ofReal ((3 / η) ^ (5 * l2IntEntropy d R)) := fun η hη0 hη1 ↦ by
        have hcard : (Metric.externalCoveringNumber (Real.toNNReal (η * R))
            (l2IntBall d R) : ℝ≥0∞) ≤ (l2IntBall d R).encard :=
          ENat.toENNReal_le.mpr (Metric.externalCoveringNumber_le_encard_self _)
        have henc : (l2IntBall d R).encard = ((l2IntBallFinset d R).card : ℝ≥0∞) := by
          rw [← coe_l2IntBallFinset_eq hR.le, Set.encard_coe_eq_coe_finsetCard]; simp
        have hcard_le : ((l2IntBallFinset d R).card : ℝ≥0∞) ≤
            ENNReal.ofReal ((3 / η) ^ (5 * l2IntEntropy d R)) := by
          have hfin_pos : (0 : ℝ) < (l2IntBallFinset d R).card := by
            have h0m : (0 : EuclideanSpace ℝ (Fin d)) ∈ l2IntBallFinset d R := by
              rw [← Finset.mem_coe, coe_l2IntBallFinset_eq hR.le]; exact h0
            exact Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨0, h0m⟩)
          have hlog_card := log_card_l2IntBall_le hR1 hlarge
          have h3η : (3 : ℝ) ≤ 3 / η := by
            rw [le_div_iff₀ hη0]; linarith
          have hlog3 : 1 ≤ Real.log (3 / η) := by
            have he3 : Real.exp 1 ≤ 3 := Real.exp_one_lt_three.le
            rw [← Real.log_exp 1]
            exact Real.log_le_log (Real.exp_pos 1) (he3.trans h3η)
          have hlog_pow : Real.log ((l2IntBallFinset d R).card : ℝ) ≤
              (5 * l2IntEntropy d R) * Real.log (3 / η) :=
            hlog_card.trans (le_mul_of_one_le_right (by linarith) hlog3)
          rw [← Real.log_rpow (by positivity : 0 < 3 / η)] at hlog_pow
          have hr_le : ((l2IntBallFinset d R).card : ℝ) ≤ (3 / η) ^ (5 * l2IntEntropy d R) :=
            (Real.log_le_log_iff hfin_pos (by positivity)).mp hlog_pow
          simpa using ENNReal.ofReal_le_ofReal hr_le
        exact hcard.trans (henc ▸ hcard_le)
      have huc := hcov_uc hK_comp h0 hR hK_rad hmeas hlip (by linarith : 1 ≤ 5 * l2IntEntropy d R)
        hcov 𝔇 hprob hε hδ0 hδ1
      refine huc.trans ?_
      have hle_arg : Ccov * (R ^ 2 / ε ^ 2) * (5 * l2IntEntropy d R + Real.log (1 / δ)) ≤
          C * (R ^ 2 / ε ^ 2) * (l2IntEntropy d R + Real.log (1 / δ)) := by
        have h5 : Ccov * (5 * l2IntEntropy d R + Real.log (1 / δ)) ≤
            5 * Ccov * (l2IntEntropy d R + Real.log (1 / δ)) := by
          linarith [mul_nonneg hCcov_pos.le hlog_pos.le]
        have hmul1 : Ccov * (R ^ 2 / ε ^ 2) * (5 * l2IntEntropy d R + Real.log (1 / δ)) =
            (R ^ 2 / ε ^ 2) * (Ccov * (5 * l2IntEntropy d R + Real.log (1 / δ))) := by ring
        have hmul2 : C * (R ^ 2 / ε ^ 2) * (l2IntEntropy d R + Real.log (1 / δ)) =
            (R ^ 2 / ε ^ 2) * (5 * Ccov * (l2IntEntropy d R + Real.log (1 / δ))) := by
          dsimp [C]; ring
        rw [hmul1, hmul2]
        exact mul_le_mul_of_nonneg_left h5 (by positivity)
      exact_mod_cast Nat.ceil_mono hle_arg

/-- Optimal proper-algorithm sample complexity lower bound on $X_R^{(2)} = B_R^{(2)} \cap
\mathbb{Z}^d$:
for every $d \ge 1$ and $R \ge 1$, there is a family $\mathfrak{D}$ of distributions over
$1$-Lipschitz anchored losses on $\mathbb{R}^d$ such that for all $0 < \varepsilon \le c_0 R$ and
$0 < \delta \le 1 / 4$,
$m_{X_R^{(2)}}^\star(\varepsilon, \delta; \mathfrak{D}) \ge c \frac{R^2}{\varepsilon^2}
(H_2(d, R) + \log(1/\delta))$. -/
theorem l2_int_opt_lower :
    ∃ c c₀ : ℝ, 0 < c ∧ 0 < c₀ ∧
      ∀ (d : ℕ) {R : ℝ}, 1 ≤ d → 1 ≤ R →
        ∃ (Z : Type) (_ : MeasurableSpace Z) (_ : Fintype Z)
          (f : EuclideanSpace ℝ (Fin d) → Z → ℝ) (𝔇 : Set (Measure Z)),
          (∀ x, Measurable (f x)) ∧
          (∀ D ∈ 𝔇, IsProbabilityMeasure D) ∧
          (∀ z : Z, LipschitzOnWith 1 (fun x ↦ f x z) (l2Ball d R)) ∧
          (∀ z : Z, f 0 z = 0) ∧
          ∀ {ε δ : ℝ}, 0 < ε → ε ≤ c₀ * R → 0 < δ → δ ≤ 1 / 4 →
            ENNReal.ofReal (c * (R ^ 2 / ε ^ 2) * (l2IntEntropy d R + Real.log (1 / δ))) ≤
              (optSampleComplexity (l2IntBall d R) f ε δ 𝔇 : ℝ≥0∞) := by
  obtain ⟨c₁, hc₁, hpack⟩ := exists_l2_integer_packing
  obtain ⟨c₂, hc₂, htent⟩ := tent_opt_lower_of_packing
  refine ⟨c₂ * min c₁ 1 / 4, 1 / 32, by positivity, by norm_num, fun d R hd hR ↦ ?_⟩
  obtain ⟨W, r, hW_sub, hW2, hr_lo, hr_hi, hW_norm, _, hW_sep_sq, hW_log⟩ := hpack d R hd hR
  have hR_pos : 0 < R := by linarith
  have hr_pos : 0 < r := by linarith
  have hW_sep : ∀ w ∈ W, ∀ w' ∈ W, w ≠ w' → r ≤ ‖w - w'‖ := fun w hw w' hw' hne ↦
    (Real.le_sqrt_of_sq_le (hW_sep_sq w hw w' hw' hne)).trans_eq (Real.sqrt_sq (norm_nonneg _))
  obtain ⟨Z, _, _, f, 𝔇, hf_meas, hprob, hlip, hf0, hopt⟩ :=
    htent hR_pos (l2IntBall_subset_l2Ball d R) hr_pos hW_sub hW2 hW_norm hW_sep
  refine ⟨Z, inferInstance, inferInstance, f, 𝔇, hf_meas, hprob, hlip, hf0, ?_⟩
  intro ε δ hε hεR hδ0 hδ1
  have hlogd_nn : 0 ≤ Real.log (1 / δ) :=
    Real.log_nonneg ((one_le_div hδ0).mpr (by linarith))
  have hH2_nn : 0 ≤ l2IntEntropy d R := l2IntEntropy_nonneg d R
  have hmin_le : min c₁ 1 * (l2IntEntropy d R + Real.log (1 / δ)) ≤
      Real.log W.card + Real.log (1 / δ) := by
    have h1 : min c₁ 1 * l2IntEntropy d R ≤ Real.log W.card :=
      (mul_le_mul_of_nonneg_right (min_le_left c₁ 1) hH2_nn).trans hW_log
    have h2 : min c₁ 1 * Real.log (1 / δ) ≤ Real.log (1 / δ) :=
      mul_le_of_le_one_left hlogd_nn (min_le_right c₁ 1)
    linarith
  have hr2_ge : R ^ 2 / 4 ≤ r ^ 2 := by nlinarith
  have hscaled : (c₂ * min c₁ 1 / 4) * (R ^ 2 / ε ^ 2) * (l2IntEntropy d R + Real.log (1 / δ)) ≤
      c₂ * (r ^ 2 / ε ^ 2) * (Real.log W.card + Real.log (1 / δ)) := by
    have hr_ratio : (R ^ 2 / 4) / ε ^ 2 ≤ r ^ 2 / ε ^ 2 :=
      div_le_div_of_nonneg_right hr2_ge (sq_nonneg ε)
    have hstep1 :
        c₂ * (min c₁ 1 * (l2IntEntropy d R + Real.log (1 / δ))) * ((R ^ 2 / 4) / ε ^ 2) ≤
          c₂ * (Real.log W.card + Real.log (1 / δ)) * (r ^ 2 / ε ^ 2) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hmin_le hc₂.le) hr_ratio
        (by positivity) (by positivity)
    linarith [show (c₂ * min c₁ 1 / 4) * (R ^ 2 / ε ^ 2) * (l2IntEntropy d R + Real.log (1 / δ)) =
      c₂ * (min c₁ 1 * (l2IntEntropy d R + Real.log (1 / δ))) * ((R ^ 2 / 4) / ε ^ 2) by ring,
      show c₂ * (r ^ 2 / ε ^ 2) * (Real.log W.card + Real.log (1 / δ)) =
      c₂ * (Real.log W.card + Real.log (1 / δ)) * (r ^ 2 / ε ^ 2) by ring]
  exact (ENNReal.ofReal_le_ofReal hscaled).trans (hopt hε (by linarith) hδ0 hδ1)

/-- **Theorem 4.2**: Combined tight anchored uniform convergence
upper bound and proper-algorithm lower bound for $1$-Lipschitz stochastic optimization over the
Euclidean integer ball $X_R^{(2)} = B_R^{(2)} \cap \mathbb{Z}^d$. -/
theorem thm_l2_integer_sampleComplexity :
    (∃ C : ℝ, 0 < C ∧
      ∀ (d : ℕ) {R : ℝ}, 0 < R → ∀ {Z : Type*} [MeasurableSpace Z]
        {f : EuclideanSpace ℝ (Fin d) → Z → ℝ},
        (∀ x ∈ l2IntBall d R, Measurable (f x)) →
        (∀ z : Z, LipschitzOnWith 1 (fun x ↦ f x z) (l2IntBall d R)) →
        ∀ (𝔇 : Set (Measure Z)), (∀ D ∈ 𝔇, IsProbabilityMeasure D) →
        ∀ {ε δ : ℝ}, 0 < ε → 0 < δ → δ < 1 / 2 →
          anchoredUCSampleComplexity (l2IntBall d R) f ε δ 𝔇 ≤
            Nat.ceil (C * (R ^ 2 / ε ^ 2) * (l2IntEntropy d R + Real.log (1 / δ)))) ∧
    (∃ c c₀ : ℝ, 0 < c ∧ 0 < c₀ ∧
      ∀ (d : ℕ) {R : ℝ}, 1 ≤ d → 1 ≤ R →
        ∃ (Z : Type) (_ : MeasurableSpace Z) (_ : Fintype Z)
          (f : EuclideanSpace ℝ (Fin d) → Z → ℝ) (𝔇 : Set (Measure Z)),
          (∀ x, Measurable (f x)) ∧
          (∀ D ∈ 𝔇, IsProbabilityMeasure D) ∧
          (∀ z : Z, LipschitzOnWith 1 (fun x ↦ f x z) (l2Ball d R)) ∧
          (∀ z : Z, f 0 z = 0) ∧
          ∀ {ε δ : ℝ}, 0 < ε → ε ≤ c₀ * R → 0 < δ → δ ≤ 1 / 4 →
            ENNReal.ofReal (c * (R ^ 2 / ε ^ 2) * (l2IntEntropy d R + Real.log (1 / δ))) ≤
              (optSampleComplexity (l2IntBall d R) f ε δ 𝔇 : ℝ≥0∞)) := by
  obtain ⟨C, hC_pos, hup⟩ := l2_int_anchoredUC_upper
  exact ⟨⟨C, hC_pos, fun d R hR Z _ f hm hl 𝔇 hp ε δ hε hδ0 hδ1 ↦
    hup d hR hm hl 𝔇 hp hε hδ0 (by linarith)⟩, l2_int_opt_lower⟩

end L2Integer

end Papers.arxiv_2605_07239
