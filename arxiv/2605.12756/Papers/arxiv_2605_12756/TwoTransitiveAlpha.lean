module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhehang Du, Hangfeng He, Weijie Su,
   "Uncovering Symmetry Transfer in Large Language Models via Layer-Peeled Optimization",
   arXiv:2605.12756 (v1), https://arxiv.org/abs/2605.12756. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Papers.arxiv_2605_12756.FactorConstruction
public import Papers.arxiv_2605_12756.TwoTransitiveSVD
public import Papers.arxiv_2605_12756.GroupOrbits

import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Variational Problem and Closed Alpha System for Two-Transitive Symmetry Transfer

Dual variational problem $\phi(\boldsymbol{\alpha})$ over `simplexProd nBlk m` and first-order
Lagrange optimality system `IsAlphaSystemSol` for single- and multi-block two-transitive actions.

## Main declarations

- `simplexProd`, `isCompact_simplexProd`, `convex_simplexProd`.
- `gammaMulti`, `gammaMulti_pos_of_ne`, `convexOn_gammaMulti`, `phiMulti`,
  `strictConcaveOn_simplexProd_phiMulti`, `exists_unique_isMaxOn_phiMulti`,
  `pos_of_isMaxOn_phiMulti`.
- `IsAlphaSystemSol`, `ne_of_isNonuniformDist_of_isAlphaSystemSol`,
  `isMaxOn_of_isAlphaSystemSol`, `eq_of_isAlphaSystemSol`, `isAlphaSystemSol_of_isMaxOn_ne`,
  `ne_of_isMaxOn_phiMulti_of_isNonRealizable`, `exists_unique_isAlphaSystemSol_of_isNonRealizable`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2605.12756`):
- Step 3 of `\label{thm:single_block_perm}` (`\label{eq:phi_def}`, `\label{eq:alpha_eq1}`,
  `\label{eq:alpha_eq2}`) and `\label{pf:2_transitive_multiblock}`
  (`\label{eq:alpha_system_2trans}`): `gammaMulti`, `phiMulti`, `IsAlphaSystemSol`,
  `exists_unique_isAlphaSystemSol_of_isNonRealizable`.

## Formalization notes

At the exact realizability threshold $\sqrt{E_W E_H} = \|Z_0\|_*$ when all $y_{b,i} > 0$,
`HasActiveConstraints` holds yet the unique maximizer of $\phi$ is $\boldsymbol{\alpha}^* =
\boldsymbol{y}$ where $\gamma = 0$; assuming `IsNonRealizable` guarantees
$\boldsymbol{\alpha}^* \neq \boldsymbol{y}$ (`ne_of_isMaxOn_phiMulti_of_isNonRealizable`).
See `Papers/arxiv-2605.12756/README.md`.
-/

@[expose] public section

namespace Papers.arxiv_2605_12756

open Matrix
open scoped Matrix InnerProductSpace

private lemma hm1_pos_of_two_le {m : ℕ} (hm : 2 ≤ m) : (0 : ℝ) < (m : ℝ) - 1 := by
  have hm_r : (2 : ℝ) ≤ m := by exact_mod_cast hm
  linarith

private lemma hasDerivAt_sqrt_comp {S : ℝ → ℝ} {S' : ℝ} (hS0 : 0 < S 0) (hS : HasDerivAt S S' 0) :
    HasDerivAt (fun t ↦ Real.sqrt (S t)) (S' / (2 * Real.sqrt (S 0))) 0 := by
  have hsq : HasDerivAt Real.sqrt (2 * Real.sqrt (S 0))⁻¹ (S 0) :=
    HasDerivAt.of_local_left_inverse Real.continuous_sqrt.continuousAt
      (by simpa using hasDerivAt_pow 2 (Real.sqrt (S 0)))
      (mul_ne_zero two_ne_zero (Real.sqrt_pos.mpr hS0).ne')
      (Filter.Eventually.mono (Ioi_mem_nhds hS0) fun y hy ↦ Real.sq_sqrt hy.le)
  exact (hsq.comp 0 hS).congr_deriv (by ring)

private lemma hasDerivAt_affine_mul_log {a c : ℝ} (ha : a ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ (a + t * c) * Real.log (a + t * c)) ((Real.log a + 1) * c) 0 := by
  have haff : HasDerivAt (fun t : ℝ ↦ a + t * c) c 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const c).const_add a
  have hlog : HasDerivAt (fun x ↦ x * Real.log x) (Real.log a + 1)
      ((fun t : ℝ ↦ a + t * c) 0) := by
    simpa using Real.hasDerivAt_mul_log ha
  exact hlog.comp 0 haff

/-! ### 1. Product of Probability Simplices -/

section SimplexProd

/-- Product of `nBlk` copies of the probability simplex on `Fin m`. -/
def simplexProd (nBlk m : ℕ) : Set (Fin nBlk → Fin m → ℝ) :=
  {α | ∀ b : Fin nBlk, (∀ i : Fin m, 0 ≤ α b i) ∧ ∑ i : Fin m, α b i = 1}

lemma simplexProd_def (nBlk m : ℕ) : simplexProd nBlk m =
    {α | ∀ b : Fin nBlk, (∀ i : Fin m, 0 ≤ α b i) ∧ ∑ i : Fin m, α b i = 1} := rfl

@[simp, grind =] lemma mem_simplexProd_iff {nBlk m : ℕ} {α : Fin nBlk → Fin m → ℝ} :
    α ∈ simplexProd nBlk m ↔
      ∀ b : Fin nBlk, (∀ i : Fin m, 0 ≤ α b i) ∧ ∑ i : Fin m, α b i = 1 := Iff.rfl

/-- Any family of `Finset.univ` simplex weights lies in `simplexProd nBlk m`. -/
theorem mem_simplexProd_of_isSimplexWeightOn {nBlk m : ℕ} {α : Fin nBlk → Fin m → ℝ}
    (h : ∀ b : Fin nBlk, Finset.univ.IsSimplexWeightOn (α b)) : α ∈ simplexProd nBlk m :=
  fun b ↦ ⟨fun i ↦ (h b).1 i (Finset.mem_univ i), (h b).2⟩

/-- `simplexProd nBlk m` is compact in `Fin nBlk → Fin m → ℝ`. -/
theorem isCompact_simplexProd (nBlk m : ℕ) : IsCompact (simplexProd nBlk m) := by
  have hc (b : Fin nBlk) (i : Fin m) : Continuous fun α : Fin nBlk → Fin m → ℝ ↦ α b i :=
    (continuous_apply i).comp (continuous_apply b)
  have hcl : IsClosed (simplexProd nBlk m) := by
    have hset : simplexProd nBlk m =
        (⋂ b : Fin nBlk, ⋂ i : Fin m, {α : Fin nBlk → Fin m → ℝ | (0 : ℝ) ≤ α b i}) ∩
          (⋂ b : Fin nBlk, {α : Fin nBlk → Fin m → ℝ | ∑ i : Fin m, α b i = (1 : ℝ)}) := by
      ext α; simp [simplexProd_def, forall_and]
    rw [hset]
    exact (isClosed_iInter fun b ↦ isClosed_iInter fun i ↦
      isClosed_le continuous_const (hc b i)).inter
      (isClosed_iInter fun b ↦
        isClosed_eq (continuous_finsetSum Finset.univ fun i _ ↦ hc b i) continuous_const)
  refine (isCompact_univ_pi fun _ : Fin nBlk ↦ isCompact_univ_pi fun _ : Fin m ↦
    isCompact_Icc (a := (0 : ℝ)) (b := 1)).of_isClosed_subset hcl
      fun α hα b _ i _ ↦ ⟨(hα b).1 i, ?_⟩
  linarith [Finset.single_le_sum (f := α b) (fun j _ ↦ (hα b).1 j) (Finset.mem_univ i), (hα b).2]

/-- `simplexProd nBlk m` is convex. -/
theorem convex_simplexProd (nBlk m : ℕ) : Convex ℝ (simplexProd nBlk m) := by
  intro α hα β hβ a b ha hb hab blk
  refine ⟨fun i ↦ add_nonneg (mul_nonneg ha ((hα blk).1 i)) (mul_nonneg hb ((hβ blk).1 i)), ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
    (hα blk).2, (hβ blk).2, mul_one, hab]

end SimplexProd

/-! ### 2. Multi-Block `gammaMulti` and Variational Objective `phiMulti` -/

section GammaAndPhi

/-- Weighted Euclidean distance functional
`gammaMulti w y α = √((∑ b, w b * ∑ i, (α b i - y b i)^2) / (m - 1))`. -/
noncomputable def gammaMulti {nBlk m : ℕ} (w : Fin nBlk → ℝ) (y α : Fin nBlk → Fin m → ℝ) : ℝ :=
  Real.sqrt ((∑ b : Fin nBlk, w b * ∑ i : Fin m, (α b i - y b i) ^ 2) / ((m : ℝ) - 1))

lemma gammaMulti_def {nBlk m : ℕ} (w : Fin nBlk → ℝ) (y α : Fin nBlk → Fin m → ℝ) :
    gammaMulti w y α =
      Real.sqrt ((∑ b : Fin nBlk, w b * ∑ i : Fin m, (α b i - y b i) ^ 2) / ((m : ℝ) - 1)) := rfl

/-- `gammaMulti` is always nonnegative. -/
theorem gammaMulti_nonneg {nBlk m : ℕ} (w : Fin nBlk → ℝ) (y α : Fin nBlk → Fin m → ℝ) :
    0 ≤ gammaMulti w y α := Real.sqrt_nonneg _

/-- Whenever `2 ≤ m`, all weights `w b` are positive, and `α ≠ y`, `gammaMulti w y α > 0`. -/
theorem gammaMulti_pos_of_ne {nBlk m : ℕ} (hm : 2 ≤ m) {w : Fin nBlk → ℝ}
    (hw : ∀ b, 0 < w b) {y α : Fin nBlk → Fin m → ℝ} (hne : α ≠ y) : 0 < gammaMulti w y α := by
  rw [gammaMulti_def, Real.sqrt_pos]
  obtain ⟨b₀, hb₀⟩ : ∃ b, α b ≠ y b := Function.ne_iff.mp hne
  obtain ⟨i₀, hi₀⟩ : ∃ i, α b₀ i ≠ y b₀ i := Function.ne_iff.mp hb₀
  refine div_pos (lt_of_lt_of_le (mul_pos (hw b₀) (lt_of_lt_of_le
      (sq_pos_of_ne_zero (sub_ne_zero.mpr hi₀)) (Finset.single_le_sum
        (f := fun i ↦ (α b₀ i - y b₀ i) ^ 2) (fun i _ ↦ sq_nonneg _) (Finset.mem_univ i₀))))
    (Finset.single_le_sum (f := fun b ↦ w b * ∑ i : Fin m, (α b i - y b i) ^ 2)
      (fun b _ ↦ mul_nonneg (hw b).le (Finset.sum_nonneg fun i _ ↦ sq_nonneg _))
      (Finset.mem_univ b₀))) (hm1_pos_of_two_le hm)

/-- `α ↦ gammaMulti w y α` is continuous. -/
theorem continuous_gammaMulti {nBlk m : ℕ} (w : Fin nBlk → ℝ) (y : Fin nBlk → Fin m → ℝ) :
    Continuous (gammaMulti w y) := by
  have hc (b : Fin nBlk) (i : Fin m) :
      Continuous fun α : Fin nBlk → Fin m → ℝ ↦ (α b i - y b i) ^ 2 := by
    have h1 : Continuous fun α : Fin nBlk → Fin m → ℝ ↦ α b i :=
      (continuous_apply i).comp (continuous_apply b)
    exact (continuous_pow 2).comp (h1.sub continuous_const)
  exact Real.continuous_sqrt.comp ((continuous_finsetSum Finset.univ fun b _ ↦ continuous_const.mul
    (continuous_finsetSum Finset.univ fun i _ ↦ hc b i)).div_const _)

private noncomputable def gammaMultiEmbed {nBlk m : ℕ} (w : Fin nBlk → ℝ)
    (y α : Fin nBlk → Fin m → ℝ) : EuclideanSpace ℝ (Fin nBlk × Fin m) :=
  WithLp.toLp 2 fun p : Fin nBlk × Fin m ↦
    Real.sqrt (w p.1 / ((m : ℝ) - 1)) * (α p.1 p.2 - y p.1 p.2)

private lemma norm_gammaMultiEmbed {nBlk m : ℕ} (hm : 2 ≤ m) {w : Fin nBlk → ℝ}
    (hw : ∀ b, 0 ≤ w b) (y α : Fin nBlk → Fin m → ℝ) :
    ‖gammaMultiEmbed w y α‖ = gammaMulti w y α := by
  have hm1 := hm1_pos_of_two_le hm
  refine (sq_eq_sq₀ (norm_nonneg _) (gammaMulti_nonneg w y α)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  simp_rw [show ∀ (b : Fin nBlk) (i : Fin m), ‖gammaMultiEmbed w y α (b, i)‖ ^ 2 =
      (w b / ((m : ℝ) - 1)) * (α b i - y b i) ^ 2 from fun b i ↦ by
    change ‖Real.sqrt (w b / ((m : ℝ) - 1)) * (α b i - y b i)‖ ^ 2 = _
    rw [Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt (div_nonneg (hw b) hm1.le)],
    ← Finset.mul_sum, div_mul_eq_mul_div, ← Finset.sum_div, gammaMulti_def, Real.sq_sqrt
      (div_nonneg (Finset.sum_nonneg fun b _ ↦
        mul_nonneg (hw b) (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)) hm1.le)]

/-- When all weights `w b` are nonnegative, `gammaMulti w y` is convex on `Set.univ`. -/
theorem convexOn_gammaMulti {nBlk m : ℕ} {w : Fin nBlk → ℝ} (hw : ∀ b, 0 ≤ w b)
    (y : Fin nBlk → Fin m → ℝ) : ConvexOn ℝ Set.univ (gammaMulti w y) := by
  refine ⟨convex_univ, fun α _ β _ a b ha hb hab ↦ ?_⟩
  by_cases hm : 2 ≤ m
  · have haff : gammaMultiEmbed w y (a • α + b • β) =
        a • gammaMultiEmbed w y α + b • gammaMultiEmbed w y β := by
      ext ⟨blk, i⟩
      change Real.sqrt (w blk / ((m : ℝ) - 1)) * (a * α blk i + b * β blk i - y blk i) =
        a * (Real.sqrt (w blk / ((m : ℝ) - 1)) * (α blk i - y blk i)) +
          b * (Real.sqrt (w blk / ((m : ℝ) - 1)) * (β blk i - y blk i))
      have hlin : a * α blk i + b * β blk i - y blk i =
          a * (α blk i - y blk i) + b * (β blk i - y blk i) := by
        calc a * α blk i + b * β blk i - y blk i
            = a * α blk i + b * β blk i - (a + b) * y blk i := by rw [hab, one_mul]
          _ = a * (α blk i - y blk i) + b * (β blk i - y blk i) := by ring
      rw [hlin]; ring
    rw [← norm_gammaMultiEmbed hm hw, ← norm_gammaMultiEmbed hm hw,
      ← norm_gammaMultiEmbed hm hw, haff]
    simpa only [norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb, smul_eq_mul] using
      norm_add_le (a • gammaMultiEmbed w y α) (b • gammaMultiEmbed w y β)
  · have hzero (γ : Fin nBlk → Fin m → ℝ) : gammaMulti w y γ = 0 := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by omega : m ≤ 1) with rfl | rfl <;>
        simp [gammaMulti_def]
    simp only [hzero, smul_eq_mul, mul_zero, add_zero, le_refl]

/-- Variational objective
`phiMulti E_W E_H w y α = -√(E_W * E_H) * gammaMulti w y α - ∑ b, w b * ∑ i, α b i * log (α b i)`.
-/
noncomputable def phiMulti {nBlk m : ℕ} (E_W E_H : ℝ) (w : Fin nBlk → ℝ)
    (y α : Fin nBlk → Fin m → ℝ) : ℝ := -Real.sqrt (E_W * E_H) * gammaMulti w y α -
    ∑ b : Fin nBlk, w b * ∑ i : Fin m, α b i * Real.log (α b i)

lemma phiMulti_def {nBlk m : ℕ} (E_W E_H : ℝ) (w : Fin nBlk → ℝ) (y α : Fin nBlk → Fin m → ℝ) :
    phiMulti E_W E_H w y α = -Real.sqrt (E_W * E_H) * gammaMulti w y α -
        ∑ b : Fin nBlk, w b * ∑ i : Fin m, α b i * Real.log (α b i) := rfl

/-- `α ↦ phiMulti E_W E_H w y α` is continuous. -/
theorem continuous_phiMulti {nBlk m : ℕ} (E_W E_H : ℝ) (w : Fin nBlk → ℝ)
    (y : Fin nBlk → Fin m → ℝ) : Continuous (phiMulti E_W E_H w y) :=
  (continuous_const.mul (continuous_gammaMulti w y)).sub
    (continuous_finsetSum Finset.univ fun b _ ↦ continuous_const.mul
      (continuous_finsetSum Finset.univ fun i _ ↦
        Real.Continuous.mul_log ((continuous_apply i).comp (continuous_apply b))))

/-- When all weights `w b` are positive, `phiMulti E_W E_H w y` is strictly concave on
`simplexProd nBlk m`. -/
theorem strictConcaveOn_simplexProd_phiMulti {nBlk m : ℕ} (E_W E_H : ℝ)
    {w : Fin nBlk → ℝ} (hw : ∀ b, 0 < w b) (y : Fin nBlk → Fin m → ℝ) :
    StrictConcaveOn ℝ (simplexProd nBlk m) (phiMulti E_W E_H w y) := by
  have hconv2 : StrictConcaveOn ℝ (simplexProd nBlk m)
      (fun α ↦ -(∑ b : Fin nBlk, w b * ∑ i : Fin m, α b i * Real.log (α b i))) := by
    refine ⟨convex_simplexProd nBlk m, fun α hα β hβ hne a b ha hb hab ↦ ?_⟩
    obtain ⟨b₀, hb₀⟩ : ∃ blk, α blk ≠ β blk := Function.ne_iff.mp hne
    obtain ⟨i₀, hi₀⟩ : ∃ i, α b₀ i ≠ β b₀ i := Function.ne_iff.mp hb₀
    have hle_pt (blk : Fin nBlk) (i : Fin m) :
        (a • α + b • β) blk i * Real.log ((a • α + b • β) blk i) ≤
          a * (α blk i * Real.log (α blk i)) + b * (β blk i * Real.log (β blk i)) := by
      simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using Real.convexOn_mul_log.2
        (Set.mem_Ici.mpr ((hα blk).1 i)) (Set.mem_Ici.mpr ((hβ blk).1 i)) ha.le hb.le hab
    have hlt_pt :
        (a • α + b • β) b₀ i₀ * Real.log ((a • α + b • β) b₀ i₀) <
          a * (α b₀ i₀ * Real.log (α b₀ i₀)) + b * (β b₀ i₀ * Real.log (β b₀ i₀)) := by
      simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using Real.strictConvexOn_mul_log.2
        (Set.mem_Ici.mpr ((hα b₀).1 i₀)) (Set.mem_Ici.mpr ((hβ b₀).1 i₀)) hi₀ ha hb hab
    have hlt_b₀ : w b₀ * ∑ i : Fin m, (a • α + b • β) b₀ i * Real.log ((a • α + b • β) b₀ i) <
        w b₀ * ∑ i : Fin m, (a * (α b₀ i * Real.log (α b₀ i)) + b * (β b₀ i * Real.log (β b₀ i))) :=
      mul_lt_mul_of_pos_left
        (Finset.sum_lt_sum (fun i _ ↦ hle_pt b₀ i) ⟨i₀, Finset.mem_univ i₀, hlt_pt⟩) (hw b₀)
    have hsum_lt := Finset.sum_lt_sum (fun blk _ ↦ mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun i _ ↦ hle_pt blk i) (hw blk).le) ⟨b₀, Finset.mem_univ b₀, hlt_b₀⟩
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, mul_add] at hsum_lt
    simp_rw [mul_left_comm _ a, mul_left_comm _ b, ← Finset.mul_sum] at hsum_lt
    dsimp only; simp only [smul_eq_mul]; linarith
  have hconv1 : ConcaveOn ℝ (simplexProd nBlk m)
      (fun α ↦ -Real.sqrt (E_W * E_H) * gammaMulti w y α) := by
    simpa only [Pi.neg_apply, smul_eq_mul, neg_mul, mul_neg] using
      (((convexOn_gammaMulti (fun b ↦ (hw b).le) y).subset
        (Set.subset_univ _) (convex_simplexProd nBlk m)).neg).smul (Real.sqrt_nonneg (E_W * E_H))
  have hsum_eq : phiMulti E_W E_H w y =
      (fun α ↦ -Real.sqrt (E_W * E_H) * gammaMulti w y α) +
        (fun α ↦ -(∑ b : Fin nBlk, w b * ∑ i : Fin m, α b i * Real.log (α b i))) := by
    ext α; simp [phiMulti_def, sub_eq_add_neg]
  rw [hsum_eq]
  exact hconv1.add_strictConcaveOn hconv2

private lemma eq_of_isMaxOn_phiMulti {nBlk m : ℕ} {E_W E_H : ℝ} {w : Fin nBlk → ℝ}
    (hw : ∀ b, 0 < w b) {y α₁ α₂ : Fin nBlk → Fin m → ℝ} (hα₁ : α₁ ∈ simplexProd nBlk m)
    (hmax₁ : IsMaxOn (phiMulti E_W E_H w y) (simplexProd nBlk m) α₁) (hα₂ : α₂ ∈ simplexProd nBlk m)
    (hmax₂ : IsMaxOn (phiMulti E_W E_H w y) (simplexProd nBlk m) α₂) : α₁ = α₂ := by
  by_contra hne
  have hmid := (convex_simplexProd nBlk m) hα₁ hα₂
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hsc := (strictConcaveOn_simplexProd_phiMulti E_W E_H hw y).2 hα₁ hα₂ hne
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have h1 := Set.mem_ofPred.mp (hmax₁ hmid); have h2 := Set.mem_ofPred.mp (hmax₂ hmid)
  simp only [smul_eq_mul] at hsc; linarith

/-- Whenever `0 < m` and all weights `w b` are positive, `phiMulti E_W E_H w y` admits a unique
maximizer on `simplexProd nBlk m`. -/
theorem exists_unique_isMaxOn_phiMulti {nBlk m : ℕ} (hm : 0 < m) (E_W E_H : ℝ)
    {w : Fin nBlk → ℝ} (hw : ∀ b, 0 < w b) (y : Fin nBlk → Fin m → ℝ) :
    ∃! α : Fin nBlk → Fin m → ℝ,
      α ∈ simplexProd nBlk m ∧ IsMaxOn (phiMulti E_W E_H w y) (simplexProd nBlk m) α := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  obtain ⟨α, hα, hmax⟩ := (isCompact_simplexProd nBlk m).exists_isMaxOn
    ⟨fun _ _ ↦ (m : ℝ)⁻¹, fun _ ↦ ⟨fun _ ↦ inv_nonneg.mpr hm_pos.le,
      by simp [Finset.sum_const, hm_pos.ne']⟩⟩
    (continuous_phiMulti E_W E_H w y).continuousOn
  exact ⟨α, ⟨hα, hmax⟩, fun β ⟨hβ, hmaxβ⟩ ↦ eq_of_isMaxOn_phiMulti hw hβ hmaxβ hα hmax⟩

end GammaAndPhi

/-! ### 3. Strict Positivity of the Variational Maximizer -/

section InteriorPositivity

/-- Every maximizer of `phiMulti E_W E_H w y` on `simplexProd nBlk m` has strictly positive
entries whenever `2 ≤ m`, `0 < E_W`, `0 < E_H`, and all weights `w b` are positive. -/
theorem pos_of_isMaxOn_phiMulti {nBlk m : ℕ} (hm : 2 ≤ m) {E_W E_H : ℝ}
    (hEW : 0 < E_W) (hEH : 0 < E_H) {w : Fin nBlk → ℝ} (hw : ∀ b, 0 < w b)
    {y α : Fin nBlk → Fin m → ℝ} (hα : α ∈ simplexProd nBlk m)
    (hmax : IsMaxOn (phiMulti E_W E_H w y) (simplexProd nBlk m) α) : ∀ b i, 0 < α b i := by
  intro b i; by_contra hnot
  have hα_bi : α b i = 0 := le_antisymm (not_lt.mp hnot) ((hα b).1 i)
  obtain ⟨j, hj⟩ : ∃ j : Fin m, 0 < α b j := by
    by_contra hnone; push Not at hnone
    linarith [Finset.sum_nonpos (s := Finset.univ) (f := α b) fun k _ ↦ hnone k, (hα b).2]
  have hij : i ≠ j := fun h ↦ by subst h; linarith
  let a : ℝ := α b j; have hm1 := hm1_pos_of_two_le hm
  let L : ℝ := Real.sqrt (E_W * E_H) * Real.sqrt (2 * w b / ((m : ℝ) - 1)); let B : ℝ := L / w b
  have hB_pos : 0 < B := div_pos (mul_pos (Real.sqrt_pos.mpr (mul_pos hEW hEH))
    (Real.sqrt_pos.mpr (div_pos (mul_pos two_pos (hw b)) hm1))) (hw b)
  let δ : ℝ := a * Real.exp (-B) / 2
  have hδ0 : 0 < δ := div_pos (mul_pos hj (Real.exp_pos _)) two_pos
  have hδa : δ < a := by
    have := mul_lt_mul_of_pos_left (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hB_pos)) hj
    dsimp only [δ]; linarith
  let α' : Fin nBlk → Fin m → ℝ := fun b' k ↦
    if b' = b then α b k + (if k = i then δ else 0) - (if k = j then δ else 0) else α b' k
  have hα'_mem : α' ∈ simplexProd nBlk m := fun b' ↦ by
    by_cases hbb' : b' = b
    · subst hbb'; refine ⟨fun k ↦ ?_, ?_⟩
      · by_cases hki : k = i
        · subst hki; simp [α', hij, hα_bi, hδ0.le]
        · by_cases hkj : k = j
          · subst hkj; have : α' b' k = a - δ := by simp [α', Ne.symm hij, a]
            linarith
          · simp [α', hki, hkj, (hα b').1 k]
      · simp only [α', ↓reduceIte, Finset.sum_sub_distrib, Finset.sum_add_distrib,
          Finset.sum_ite_eq', Finset.mem_univ]; linarith [(hα b').2]
    · simp only [α', hbb', ↓reduceIte]; exact hα b'
  have hgam_diff : gammaMulti w y α' - gammaMulti w y α ≤
      Real.sqrt (2 * w b / ((m : ℝ) - 1)) * δ := by
    have htri : gammaMulti w y α' - gammaMulti w y α ≤
        ‖gammaMultiEmbed w y α' - gammaMultiEmbed w y α‖ := by
      rw [← norm_gammaMultiEmbed hm fun b' ↦ (hw b').le,
        ← norm_gammaMultiEmbed hm fun b' ↦ (hw b').le]
      exact sub_le_iff_le_add.mpr
        ((norm_le_norm_add_norm_sub' _ _).trans_eq (add_comm _ _))
    refine htri.trans_eq
      ((sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hδ0.le)).mp ?_)
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Finset.sum_eq_single b
      (fun b' _ hb' ↦ Finset.sum_eq_zero fun k _ ↦ by simp [gammaMultiEmbed, α', hb'])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp_rw [show ∀ k : Fin m, ‖(gammaMultiEmbed w y α' - gammaMultiEmbed w y α) (b, k)‖ ^ 2 =
        if k = i ∨ k = j then (w b / ((m : ℝ) - 1)) * δ ^ 2 else 0 from fun k ↦ by
      rw [show (gammaMultiEmbed w y α' - gammaMultiEmbed w y α) (b, k) =
          Real.sqrt (w b / ((m : ℝ) - 1)) * (α' b k - α b k) by
        change Real.sqrt (w b / ((m : ℝ) - 1)) * (α' b k - y b k) -
          Real.sqrt (w b / ((m : ℝ) - 1)) * (α b k - y b k) = _; ring,
        Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt (div_nonneg (hw b).le hm1.le)]
      by_cases hki : k = i
      · subst hki; simp [α', hij]
      · by_cases hkj : k = j
        · subst hkj; simp [α', Ne.symm hij]
        · simp [α', hki, hkj],
      Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
      show (Finset.univ.filter fun k : Fin m ↦ k = i ∨ k = j).card = 2 by
        rw [show (Finset.univ.filter fun k : Fin m ↦ k = i ∨ k = j) = {i, j} from by ext k; simp,
          Finset.card_pair hij],
      nsmul_eq_mul, mul_pow, Real.sq_sqrt (div_nonneg (mul_nonneg two_pos.le (hw b).le) hm1.le)]
    ring
  have hent_diff : (∑ b' : Fin nBlk, w b' * ∑ k : Fin m, α b' k * Real.log (α b' k)) -
      (∑ b' : Fin nBlk, w b' * ∑ k : Fin m, α' b' k * Real.log (α' b' k)) =
      w b * (a * Real.log a - δ * Real.log δ - (a - δ) * Real.log (a - δ)) := by
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single b
      (fun b' _ hb' ↦ by simp [α', hb']) (fun h ↦ absurd (Finset.mem_univ _) h),
      ← mul_sub, ← Finset.sum_sub_distrib]; congr 1
    simp_rw [show ∀ k : Fin m, α b k * Real.log (α b k) - α' b k * Real.log (α' b k) =
        (if k = i then -(δ * Real.log δ) else 0) +
          (if k = j then a * Real.log a - (a - δ) * Real.log (a - δ) else 0) from fun k ↦ by
      by_cases hki : k = i
      · subst hki; simp [α', hij, hα_bi]
      · by_cases hkj : k = j
        · subst hkj; simp [α', Ne.symm hij, a]
        · simp [α', hki, hkj], Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ]
    simp only [↓reduceIte]; ring
  have hlog_gt : B < Real.log (a / δ) := by
    rw [show a / δ = 2 * Real.exp B by dsimp only [δ]; rw [div_div_eq_mul_div, mul_comm a 2,
      mul_div_assoc, div_mul_eq_div_div, div_self hj.ne', one_div, Real.exp_neg, inv_inv],
      Real.log_mul two_ne_zero (Real.exp_ne_zero B), Real.log_exp]
    linarith [Real.log_pos one_lt_two]
  have hmul_log_bd : δ * Real.log (a / δ) ≤
      a * Real.log a - δ * Real.log δ - (a - δ) * Real.log (a - δ) := by
    have had : 0 < a - δ := sub_pos.mpr hδa
    have hle_a : a - δ ≤ a := by linarith
    rw [show a * Real.log a - δ * Real.log δ - (a - δ) * Real.log (a - δ) =
        δ * (Real.log a - Real.log δ) + (a - δ) * (Real.log a - Real.log (a - δ)) by ring,
      Real.log_div hj.ne' hδ0.ne']
    linarith [mul_nonneg had.le (sub_nonneg.mpr (Real.log_le_log had hle_a))]
  have hphi_lt : phiMulti E_W E_H w y α < phiMulti E_W E_H w y α' := by
    have h1 := mul_le_mul_of_nonneg_left hgam_diff (Real.sqrt_nonneg (E_W * E_H))
    have hwbB : w b * (δ * B) = L * δ := by
      dsimp only [B]; rw [mul_left_comm, mul_div_cancel₀ _ (hw b).ne', mul_comm]
    have h3 := (hwbB ▸ mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hlog_gt hδ0) (hw b)).trans_le
      (mul_le_mul_of_nonneg_left hmul_log_bd (hw b).le)
    simp only [phiMulti_def, L] at *; linarith
  exact not_lt_of_ge (hmax hα'_mem) hphi_lt

end InteriorPositivity

/-! ### 4. Closed First-Order System `IsAlphaSystemSol` -/

section AlphaSystem

/-- Closed optimality system characterizing the interior maximizer $\boldsymbol{\alpha}^*$
of $\phi(\boldsymbol{\alpha})$ over `simplexProd nBlk m`. -/
def IsAlphaSystemSol {nBlk m : ℕ} (E_W E_H : ℝ) (w : Fin nBlk → ℝ)
    (y α : Fin nBlk → Fin m → ℝ) : Prop :=
  (∀ b : Fin nBlk, (∀ i : Fin m, 0 < α b i) ∧ ∑ i : Fin m, α b i = 1) ∧ let γ := gammaMulti w y α
    let k := Real.sqrt (E_W * E_H) / (((m : ℝ) - 1) * γ)
    ∀ b i, k * (α b i - y b i) + Real.log (α b i) = (m : ℝ)⁻¹ * ∑ r : Fin m, Real.log (α b r)

lemma isAlphaSystemSol_def {nBlk m : ℕ} (E_W E_H : ℝ) (w : Fin nBlk → ℝ)
    (y α : Fin nBlk → Fin m → ℝ) : IsAlphaSystemSol E_W E_H w y α =
      ((∀ b : Fin nBlk, (∀ i : Fin m, 0 < α b i) ∧ ∑ i : Fin m, α b i = 1) ∧
        let γ := gammaMulti w y α; let k := Real.sqrt (E_W * E_H) / (((m : ℝ) - 1) * γ)
        ∀ b i, k * (α b i - y b i) + Real.log (α b i) =
          (m : ℝ)⁻¹ * ∑ r : Fin m, Real.log (α b r)) := rfl

@[simp, grind =] lemma isAlphaSystemSol_iff {nBlk m : ℕ} {E_W E_H : ℝ} {w : Fin nBlk → ℝ}
    {y α : Fin nBlk → Fin m → ℝ} : IsAlphaSystemSol E_W E_H w y α ↔
      (∀ b : Fin nBlk, (∀ i : Fin m, 0 < α b i) ∧ ∑ i : Fin m, α b i = 1) ∧
        let γ := gammaMulti w y α; let k := Real.sqrt (E_W * E_H) / (((m : ℝ) - 1) * γ)
        ∀ b i, k * (α b i - y b i) + Real.log (α b i) =
          (m : ℝ)⁻¹ * ∑ r : Fin m, Real.log (α b r) := Iff.rfl

private lemma mem_simplexProd_of_isAlphaSystemSol {nBlk m : ℕ} {E_W E_H : ℝ} {w : Fin nBlk → ℝ}
    {y α : Fin nBlk → Fin m → ℝ} (hsol : IsAlphaSystemSol E_W E_H w y α) :
    α ∈ simplexProd nBlk m := fun b ↦ ⟨fun i ↦ ((hsol.1 b).1 i).le, (hsol.1 b).2⟩

/-- Any solution `α` to `IsAlphaSystemSol` satisfies `α b ≠ y b` (and hence `α ≠ y`) whenever
`y b` is a nonuniform distribution. -/
theorem ne_of_isNonuniformDist_of_isAlphaSystemSol {nBlk m : ℕ} {E_W E_H : ℝ}
    {w : Fin nBlk → ℝ} {y α : Fin nBlk → Fin m → ℝ}
    (hsol : IsAlphaSystemSol E_W E_H w y α) {b : Fin nBlk} (hyb : IsNonuniformDist (y b)) :
    α b ≠ y b ∧ α ≠ y := by
  have hne_b : α b ≠ y b := by
    intro heq; obtain ⟨i, j, hij⟩ := hyb.2
    have hi := hsol.2 b i; have hj := hsol.2 b j
    rw [heq, sub_self, mul_zero, zero_add] at hi hj
    exact hij ((Real.log_injOn_pos (heq ▸ (hsol.1 b).1 i) (heq ▸ (hsol.1 b).1 j)) (by linarith))
  exact ⟨hne_b, fun h ↦ hne_b (congrFun h b)⟩

private lemma hasDerivAt_phiMulti_line {nBlk m : ℕ} (hm : 2 ≤ m) (E_W E_H : ℝ)
    {w : Fin nBlk → ℝ} (hw : ∀ b, 0 < w b) {y α : Fin nBlk → Fin m → ℝ}
    (hpos : ∀ b i, 0 < α b i) (hne : α ≠ y) (u : Fin nBlk → Fin m → ℝ) :
    let γ := gammaMulti w y α; let k := Real.sqrt (E_W * E_H) / (((m : ℝ) - 1) * γ)
    HasDerivAt (fun t : ℝ ↦ phiMulti E_W E_H w y (α + t • u))
      (-∑ b : Fin nBlk, w b * ∑ i : Fin m, (k * (α b i - y b i) + Real.log (α b i) + 1) * u b i)
      0 := by
  intro γ k; have hm1_pos := hm1_pos_of_two_le hm
  have hγ_pos : 0 < γ := gammaMulti_pos_of_ne hm hw hne
  let S : ℝ → ℝ := fun t ↦
    (∑ b : Fin nBlk, w b * ∑ i : Fin m, (α b i + t * u b i - y b i) ^ 2) / ((m : ℝ) - 1)
  have hS0 : S 0 = γ ^ 2 := by
    simp only [S, zero_mul, add_zero, γ, gammaMulti_def]
    rw [Real.sq_sqrt (div_nonneg (Finset.sum_nonneg fun b _ ↦
      mul_nonneg (hw b).le (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)) hm1_pos.le)]
  have hS_deriv : HasDerivAt S
      ((∑ b : Fin nBlk, w b * ∑ i : Fin m, 2 * (α b i - y b i) * u b i) / ((m : ℝ) - 1)) 0 :=
    (HasDerivAt.fun_sum fun b _ ↦ (HasDerivAt.fun_sum fun i _ ↦ ((by simpa using
      (((hasDerivAt_id (0 : ℝ)).mul_const (u b i)).const_add (α b i)).sub_const (y b i) :
      HasDerivAt (fun t : ℝ ↦ α b i + t * u b i - y b i) (u b i) 0).fun_pow 2).congr_deriv
      (by simp)).const_mul (w b)).div_const ((m : ℝ) - 1)
  have hgam_deriv : HasDerivAt (fun t : ℝ ↦ -Real.sqrt (E_W * E_H) * gammaMulti w y (α + t • u))
      (-∑ b : Fin nBlk, w b * ∑ i : Fin m, k * (α b i - y b i) * u b i) 0 := by
    refine (((hasDerivAt_sqrt_comp (hS0 ▸ pow_pos hγ_pos 2) hS_deriv).const_mul
      (-Real.sqrt (E_W * E_H))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
    rw [show Real.sqrt (S 0) = γ by rw [hS0, Real.sqrt_sq hγ_pos.le],
      show (∑ b : Fin nBlk, w b * ∑ i : Fin m, 2 * (α b i - y b i) * u b i) / ((m : ℝ) - 1) =
        2 * ((∑ b : Fin nBlk, w b * ∑ i : Fin m, (α b i - y b i) * u b i) / ((m : ℝ) - 1)) by
        simp only [mul_assoc, ← Finset.mul_sum, mul_left_comm (w _) 2, mul_div_assoc],
      show -Real.sqrt (E_W * E_H) *
        (2 * ((∑ b : Fin nBlk, w b * ∑ i : Fin m, (α b i - y b i) * u b i) / ((m : ℝ) - 1)) /
          (2 * γ)) = -(k * ∑ b : Fin nBlk, w b * ∑ i : Fin m, (α b i - y b i) * u b i) by
        dsimp only [k]; field_simp [hm1_pos.ne', hγ_pos.ne'], Finset.mul_sum]
    refine congrArg Neg.neg (Finset.sum_congr rfl fun b _ ↦ ?_)
    rw [mul_left_comm _ (w b), Finset.mul_sum]
    exact congrArg (w b * ·) (Finset.sum_congr rfl fun i _ ↦ by ring)
  refine (hgam_deriv.sub (HasDerivAt.fun_sum fun b _ ↦ (HasDerivAt.fun_sum fun i _ ↦ by
      simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using
        hasDerivAt_affine_mul_log (c := u b i) (hpos b i).ne').const_mul (w b))).congr_deriv ?_
  rw [← neg_add', ← Finset.sum_add_distrib]; congr 1; refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [← mul_add, ← Finset.sum_add_distrib]
  exact congrArg (w b * ·) (Finset.sum_congr rfl fun i _ ↦ by ring)

/-- Any solution `α` to `IsAlphaSystemSol` is a maximizer of `phiMulti E_W E_H w y` on
`simplexProd nBlk m`. -/
theorem isMaxOn_of_isAlphaSystemSol {nBlk m : ℕ} (hm : 2 ≤ m) (E_W E_H : ℝ)
    {w : Fin nBlk → ℝ} (hw : ∀ b, 0 < w b) {y α : Fin nBlk → Fin m → ℝ}
    (hsol : IsAlphaSystemSol E_W E_H w y α) :
    IsMaxOn (phiMulti E_W E_H w y) (simplexProd nBlk m) α := by
  have hα_mem := mem_simplexProd_of_isAlphaSystemSol hsol; intro β hβ_mem
  by_cases hne : α = y
  · have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    have hα_unif (b : Fin nBlk) : α b = fun _ ↦ (m : ℝ)⁻¹ := by
      have heq (i : Fin m) :
          Real.log (α b i) = (m : ℝ)⁻¹ * ∑ r : Fin m, Real.log (α b r) := by
        have hi := hsol.2 b i
        rwa [show α b i - y b i = 0 by rw [hne, sub_self], mul_zero, zero_add] at hi
      have hconst (i : Fin m) : α b i = Real.exp ((m : ℝ)⁻¹ * ∑ r : Fin m, Real.log (α b r)) := by
        rw [← heq i, Real.exp_log ((hsol.1 b).1 i)]
      have hsum : (m : ℝ) * Real.exp ((m : ℝ)⁻¹ * ∑ r : Fin m, Real.log (α b r)) = 1 := by
        calc (m : ℝ) * Real.exp _ = ∑ _ : Fin m, Real.exp _ := by simp
          _ = ∑ i : Fin m, α b i := Finset.sum_congr rfl fun i _ ↦ (hconst i).symm
          _ = 1 := (hsol.1 b).2
      ext i; rw [hconst i, eq_inv_of_mul_eq_one_right hsum]
    have hent_le (b : Fin nBlk) :
        ∑ i : Fin m, α b i * Real.log (α b i) ≤ ∑ i : Fin m, β b i * Real.log (β b i) := by
      have hsum_pt := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
        Real.self_sub_one_le_mul_log (mul_nonneg hm_pos.le ((hβ_mem b).1 i))
      simp_rw [Finset.sum_sub_distrib,
        show ∀ i : Fin m, (m : ℝ) * β b i * Real.log ((m : ℝ) * β b i) =
          (m : ℝ) * (β b i * Real.log (β b i) - β b i * Real.log (m : ℝ)⁻¹) from fun i ↦ by
        by_cases hbi : β b i = 0
        · simp [hbi]
        · rw [Real.log_mul hm_pos.ne' hbi, Real.log_inv]; ring, ← Finset.mul_sum,
        Finset.sum_sub_distrib, ← Finset.sum_mul, (hβ_mem b).2, one_mul, Finset.sum_const,
        Finset.card_fin, nsmul_eq_mul, mul_one] at hsum_pt
      have hnn : 0 ≤ ∑ i : Fin m, β b i * Real.log (β b i) - Real.log (m : ℝ)⁻¹ :=
        nonneg_of_mul_nonneg_right (by linarith) hm_pos
      have hα_ent : ∑ i : Fin m, α b i * Real.log (α b i) = Real.log (m : ℝ)⁻¹ := by
        simp_rw [hα_unif b, ← Finset.sum_mul, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
          mul_inv_cancel₀ hm_pos.ne', one_mul]
      linarith
    simp only [phiMulti_def, show gammaMulti w y α = 0 by simp [gammaMulti_def, hne], mul_zero]
    exact sub_le_sub (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Real.sqrt_nonneg _))
      (gammaMulti_nonneg w y β)) (Finset.sum_le_sum fun b _ ↦
        mul_le_mul_of_nonneg_left (hent_le b) (hw b).le)
  · let f : ℝ → ℝ := fun t ↦ phiMulti E_W E_H w y (α + t • (β - α))
    have hderiv0 : HasDerivAt f 0 0 := by
      refine (hasDerivAt_phiMulti_line hm E_W E_H hw (fun b i ↦ (hsol.1 b).1 i) hne (β - α))
        |>.congr_deriv ?_
      rw [neg_eq_zero]; refine Finset.sum_eq_zero fun b _ ↦ mul_eq_zero_of_right _ ?_
      simp_rw [show ∀ i : Fin m, (Real.sqrt (E_W * E_H) / (((m : ℝ) - 1) * gammaMulti w y α) *
          (α b i - y b i) + Real.log (α b i) + 1) * (β - α) b i =
          ((m : ℝ)⁻¹ * ∑ r : Fin m, Real.log (α b r) + 1) * (β b i - α b i) from fun i ↦ by
        rw [hsol.2 b i]; rfl, ← Finset.mul_sum, Finset.sum_sub_distrib, (hβ_mem b).2,
        (hsol.1 b).2, sub_self, mul_zero]
    have hslope_ge : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0), f 1 - f 0 ≤ t⁻¹ * (f t - f 0) := by
      filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with t ht
      have hineq := (strictConcaveOn_simplexProd_phiMulti E_W E_H hw y).concaveOn.2 hα_mem hβ_mem
        (sub_nonneg.mpr ht.2.le) ht.1.le (by ring)
      rw [show (1 - t) • α + t • β = α + t • (β - α) by
        ext b i; simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring] at hineq
      simp only [f, zero_smul, add_zero, one_smul, add_sub_cancel, smul_eq_mul] at hineq ⊢
      exact (le_inv_mul_iff₀ ht.1).mpr (by linarith)
    have hlim : f 1 - f 0 ≤ 0 :=
      ge_of_tendsto (by simpa using hderiv0.tendsto_slope_zero_right) hslope_ge
    simp only [f, zero_smul, add_zero, one_smul, add_sub_cancel] at hlim
    exact sub_nonpos.mp hlim

/-- Uniqueness of solutions to `IsAlphaSystemSol` for `2 ≤ m` and positive weights `w b`. -/
theorem eq_of_isAlphaSystemSol {nBlk m : ℕ} (hm : 2 ≤ m) {E_W E_H : ℝ} {w : Fin nBlk → ℝ}
    (hw : ∀ b, 0 < w b) {y α₁ α₂ : Fin nBlk → Fin m → ℝ}
    (h₁ : IsAlphaSystemSol E_W E_H w y α₁) (h₂ : IsAlphaSystemSol E_W E_H w y α₂) :
    α₁ = α₂ := eq_of_isMaxOn_phiMulti hw (mem_simplexProd_of_isAlphaSystemSol h₁)
    (isMaxOn_of_isAlphaSystemSol hm E_W E_H hw h₁)
    (mem_simplexProd_of_isAlphaSystemSol h₂) (isMaxOn_of_isAlphaSystemSol hm E_W E_H hw h₂)

/-- Any maximizer `α` of `phiMulti E_W E_H w y` on `simplexProd nBlk m` with `α ≠ y` solves
`IsAlphaSystemSol`. -/
theorem isAlphaSystemSol_of_isMaxOn_ne {nBlk m : ℕ} (hm : 2 ≤ m) {E_W E_H : ℝ}
    (hEW : 0 < E_W) (hEH : 0 < E_H) {w : Fin nBlk → ℝ} (hw : ∀ b, 0 < w b)
    {y : Fin nBlk → Fin m → ℝ} (hy : ∀ b, ∑ i : Fin m, y b i = 1)
    {α : Fin nBlk → Fin m → ℝ} (hα : α ∈ simplexProd nBlk m)
    (hmax : IsMaxOn (phiMulti E_W E_H w y) (simplexProd nBlk m) α) (hne : α ≠ y) :
    IsAlphaSystemSol E_W E_H w y α := by
  have hpos := pos_of_isMaxOn_phiMulti hm hEW hEH hw hα hmax
  refine ⟨fun b ↦ ⟨hpos b, (hα b).2⟩, fun b i ↦ ?_⟩
  let γ := gammaMulti w y α; let k := Real.sqrt (E_W * E_H) / (((m : ℝ) - 1) * γ)
  have heq_coord (j : Fin m) :
      k * (α b i - y b i) + Real.log (α b i) = k * (α b j - y b j) + Real.log (α b j) := by
    by_cases hij : i = j
    · subst hij; rfl
    · let dir : Fin nBlk → Fin m → ℝ := fun b' r ↦
        if b' = b then (if r = i then 1 else 0) - (if r = j then 1 else 0) else 0
      have hloc : IsLocalMax (fun t : ℝ ↦ phiMulti E_W E_H w y (α + t • dir)) 0 := by
        refine Filter.Eventually.mono
          (Metric.ball_mem_nhds (0 : ℝ) (lt_min (hpos b i) (hpos b j))) fun t ht ↦ ?_
        rw [Real.dist_eq, sub_zero, abs_lt] at ht
        have hmem_t : α + t • dir ∈ simplexProd nBlk m := fun b' ↦ by
          by_cases hbb' : b' = b
          · subst hbb'; refine ⟨fun r ↦ ?_, ?_⟩
            · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, dir, ↓reduceIte]
              by_cases hri : r = i
              · subst hri; simp only [↓reduceIte, hij, sub_zero, mul_one]
                linarith [ht.1, min_le_left (α b' r) (α b' j)]
              · by_cases hrj : r = j
                · subst hrj; simp only [hri, ↓reduceIte, zero_sub, mul_neg, mul_one]
                  linarith [ht.2, min_le_right (α b' i) (α b' r)]
                · simp only [hri, hrj, ↓reduceIte, sub_self, mul_zero, add_zero]; exact (hα b').1 r
            · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, dir, ↓reduceIte,
                Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
                Finset.sum_ite_eq', Finset.mem_univ, sub_self, mul_zero, add_zero]; exact (hα b').2
          · simpa [dir, hbb'] using hα b'
        simpa only [zero_smul, add_zero] using Set.mem_ofPred.mp (hmax hmem_t)
      have hzero := hloc.hasDerivAt_eq_zero (hasDerivAt_phiMulti_line hm E_W E_H hw hpos hne dir)
      change -(∑ b' : Fin nBlk, w b' * ∑ r : Fin m,
          (k * (α b' r - y b' r) + Real.log (α b' r) + 1) * dir b' r) = 0 at hzero
      rw [Finset.sum_eq_single b (fun b' _ hb' ↦ by simp [dir, hb'])
        (fun h ↦ absurd (Finset.mem_univ _) h)] at hzero
      have hterm (r : Fin m) : (k * (α b r - y b r) + Real.log (α b r) + 1) * dir b r =
          (if r = i then k * (α b i - y b i) + Real.log (α b i) + 1 else 0) -
            (if r = j then k * (α b j - y b j) + Real.log (α b j) + 1 else 0) := by
        by_cases hri : r = i
        · subst hri; simp [dir, hij]
        · by_cases hrj : r = j
          · subst hrj; simp [dir, Ne.symm hij]
          · simp [dir, hri, hrj]
      simp_rw [hterm] at hzero
      simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hzero
      linarith [(mul_eq_zero.mp (neg_eq_zero.mp hzero)).resolve_left (hw b).ne']
  have hsum := Finset.sum_congr rfl fun j (_ : j ∈ Finset.univ) ↦ heq_coord j
  simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, Finset.sum_add_distrib,
    ← Finset.mul_sum, Finset.sum_sub_distrib, (hα b).2, hy b, sub_self, mul_zero, zero_add] at hsum
  exact (eq_inv_mul_iff_mul_eq₀ (Nat.cast_ne_zero.mpr (by omega))).mpr hsum

/-- When `multiBlockOrbitMatrixFin G enum y` is non-realizable at `(E_W, E_H, d)` (`m ≤ d`,
`0 < nBlk`, `2 ≤ m`), no maximizer of `phiMulti` equals `y`. -/
theorem ne_of_isMaxOn_phiMulti_of_isNonRealizable {nBlk m d : ℕ}
    (G : Fin nBlk → Type*) [∀ b, Group (G b)] [∀ b, Fintype (G b)]
    [∀ b, MulAction (G b) (Fin m)] [∀ b, MulAction.IsMultiplyPretransitive (G b) (Fin m) 2]
    (enum : ∀ b : Fin nBlk, Fin (Fintype.card (G b)) ≃ G b)
    (hnBlk : 0 < nBlk) (hm : 2 ≤ m) (hmd : m ≤ d) {E_W E_H : ℝ} (hEW : 0 < E_W) (hEH : 0 < E_H)
    {y : Fin nBlk → Fin m → ℝ} (hy : ∀ b, Finset.univ.IsSimplexWeightOn (y b))
    (hnr : IsNonRealizable (multiBlockOrbitMatrixFin G enum y) E_W E_H d)
    {α : Fin nBlk → Fin m → ℝ} (hα : α ∈ simplexProd nBlk m)
    (hmax : IsMaxOn (phiMulti E_W E_H (fun b ↦ (Fintype.card (G b) : ℝ)) y)
      (simplexProd nBlk m) α) : α ≠ y := by
  intro hα_eq; subst α
  let w : Fin nBlk → ℝ := fun b ↦ (Fintype.card (G b) : ℝ)
  have hcard_ge (b : Fin nBlk) : m ≤ Fintype.card (G b) := le_card_of_two_pretransitive hm
  have hw : ∀ b, 0 < w b := fun b ↦ Nat.cast_pos.mpr (lt_of_lt_of_le (by omega) (hcard_ge b))
  have hy_pos : ∀ b i, 0 < y b i := pos_of_isMaxOn_phiMulti hm hEW hEH hw hα hmax
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega); have hm1_pos := hm1_pos_of_two_le hm
  let v : Fin nBlk → Fin m → ℝ := fun b i ↦
    Real.log (y b i) - (m : ℝ)⁻¹ * ∑ r : Fin m, Real.log (y b r)
  have hv_sum (b : Fin nBlk) : ∑ i : Fin m, v b i = 0 := by
    simp [v, Finset.sum_sub_distrib, mul_inv_cancel_left₀ hm0]
  let Z₀ := multiBlockOrbitMatrixFin G enum v
  have hsoftmax : softmaxCols Z₀ = multiBlockOrbitMatrixFin G enum y := by
    ext i k; obtain ⟨⟨b, j⟩, rfl⟩ := finSigmaFinEquiv.surjective k
    rw [softmaxCols_apply, multiBlockOrbitMatrixFin_apply, permActionVec_apply,
      show (fun r ↦ Z₀ r (finSigmaFinEquiv ⟨b, j⟩)) =
        fun r ↦ Real.log (y b ((enum b j)⁻¹ • r)) +
          (-((m : ℝ)⁻¹ * ∑ r : Fin m, Real.log (y b r))) by
      ext r; simp only [Z₀, multiBlockOrbitMatrixFin_apply, permActionVec_apply, v,
        sub_eq_add_neg], Finset.softmax_add_const, Finset.softmax_apply]
    simp_rw [Real.exp_log (hy_pos b _)]
    rw [show ∑ r : Fin m, y b ((enum b j)⁻¹ • r) = 1 by
      simpa only [permActionVec_apply] using (sum_permActionVec (enum b j) (y b)).trans (hy b).2,
      div_one]
  let γ₀ : ℝ := Real.sqrt ((∑ b : Fin nBlk, w b * ∑ i : Fin m, v b i ^ 2) / ((m : ℝ) - 1))
  have hγ₀_nn : 0 ≤ γ₀ := Real.sqrt_nonneg _
  have hγ₀_sq : γ₀ ^ 2 = (∑ b : Fin nBlk, w b * ∑ i : Fin m, v b i ^ 2) / ((m : ℝ) - 1) :=
    Real.sq_sqrt (div_nonneg (Finset.sum_nonneg fun b _ ↦
      mul_nonneg (hw b).le (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)) hm1_pos.le)
  have hgram : Z₀ * Z₀ᵀ = (γ₀ ^ 2) • ((1 : Matrix (Fin m) (Fin m) ℝ) -
      (m : ℝ)⁻¹ • Matrix.allOnesMatrix (Fin m) (Fin m)) := by
    rw [show Z₀ * Z₀ᵀ = ∑ b : Fin nBlk, orbitMat (G := G b) (v b) * (orbitMat (G := G b) (v b))ᵀ by
      ext i₁ i₂; rw [Matrix.sum_apply, Matrix.mul_apply, Fintype.sum_equiv finSigmaFinEquiv.symm _
        (fun p : Σ b : Fin nBlk, Fin (Fintype.card (G b)) ↦
          Z₀ i₁ (finSigmaFinEquiv p) * Z₀ i₂ (finSigmaFinEquiv p)) (fun _ ↦ by simp),
        Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun b _ ↦ Fintype.sum_equiv (enum b) _ _ fun j ↦ ?_
      simp [Z₀, Matrix.transpose_apply, multiBlockOrbitMatrixFin_apply, orbitMat_apply,
        permActionVec_apply]]
    simp_rw [gram_orbitMat_real_eq hm (hv_sum _)]
    rw [← Finset.sum_smul]
    congr 1; rw [hγ₀_sq, Finset.sum_div]; refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [show v b ⬝ᵥ v b = ∑ i : Fin m, v b i ^ 2 from
      Finset.sum_congr rfl fun i _ ↦ (sq (v b i)).symm]; dsimp only [w]; ring
  obtain ⟨U, hU, hUsum, _⟩ := exists_zeroSum_orthonormal_cols (m := m) (by omega)
  have hsv := singularValues_of_zeroSum_proj_gram (by omega) hγ₀_nn hU hUsum hgram
  have hnn_eq : nuclearNorm Z₀ = ((m : ℝ) - 1) * γ₀ := by
    rw [nuclearNorm_eq_sum_singularValues,
      Fintype.sum_equiv (finCongr (Fintype.card_fin (∑ b, Fintype.card (G b))))
        (fun i ↦ (Matrix.toEuclideanLin Z₀).singularValues i)
        (fun i ↦ if i.1 < m - 1 then γ₀ else 0) (fun i ↦ by simp [hsv]),
      Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, Fin.card_filter_val_lt,
      min_eq_right ((Nat.sub_le m 1).trans ((hcard_ge ⟨0, hnBlk⟩).trans
        (Finset.single_le_sum (f := fun b ↦ Fintype.card (G b))
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ (⟨0, hnBlk⟩ : Fin nBlk))))),
      nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
  let ψ : ℝ → ℝ := fun t ↦ -t * Real.sqrt (E_W * E_H) * γ₀ -
    ∑ b : Fin nBlk, w b * ∑ i : Fin m, (y b i - t * v b i) * Real.log (y b i - t * v b i)
  have hphi_eq {t : ℝ} (ht : 0 ≤ t) : phiMulti E_W E_H w y (y - t • v) = ψ t := by
    rw [phiMulti_def, show gammaMulti w y (y - t • v) = t * γ₀ by
      rw [gammaMulti_def, show (∑ b : Fin nBlk, w b * ∑ i : Fin m, ((y - t • v) b i - y b i) ^ 2) /
          ((m : ℝ) - 1) =
          t ^ 2 * ((∑ b : Fin nBlk, w b * ∑ i : Fin m, v b i ^ 2) / ((m : ℝ) - 1)) by
        simp_rw [show ∀ b i, ((y - t • v) b i - y b i) ^ 2 = t ^ 2 * v b i ^ 2 from fun b i ↦ by
          simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring, ← Finset.mul_sum,
          mul_left_comm (w _) (t ^ 2), ← Finset.mul_sum, mul_div_assoc],
        Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht]]
    simp only [ψ, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hev_mem : ∀ᶠ t : ℝ in nhds 0, (y - t • v) ∈ simplexProd nBlk m := by
    filter_upwards [Filter.eventually_all.mpr fun b ↦ Filter.eventually_all.mpr fun i ↦
      (continuous_const.sub (continuous_id.mul continuous_const)).continuousAt.eventually
        (le_mem_nhds (by simpa using hy_pos b i))] with t ht b
    exact ⟨ht b, by simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_sub_distrib,
      ← Finset.mul_sum, hv_sum b, (hy b).2, mul_zero, sub_zero]⟩
  have hent_deriv : HasDerivAt
      (fun t : ℝ ↦ ∑ b : Fin nBlk, w b * ∑ i : Fin m,
        (y b i - t * v b i) * Real.log (y b i - t * v b i))
      (-(((m : ℝ) - 1) * γ₀ ^ 2)) 0 := by
    refine (HasDerivAt.fun_sum fun b _ ↦ (HasDerivAt.fun_sum fun i _ ↦ by
      have hd := hasDerivAt_affine_mul_log (a := y b i) (c := -v b i) (hy_pos b i).ne'
      exact hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ by
        simp [sub_eq_add_neg])).const_mul (w b)).congr_deriv ?_
    have hsum_b (b : Fin nBlk) :
        ∑ i : Fin m, (Real.log (y b i) + 1) * (-v b i) = -∑ i : Fin m, v b i ^ 2 := by
      simp_rw [show ∀ i : Fin m, (Real.log (y b i) + 1) * (-v b i) =
        -(v b i ^ 2) - ((m : ℝ)⁻¹ * ∑ r : Fin m, Real.log (y b r) + 1) * v b i from fun i ↦ by
        dsimp only [v]; ring]
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hv_sum b, mul_zero, sub_zero,
        Finset.sum_neg_distrib]
    simp_rw [hsum_b, mul_neg, Finset.sum_neg_distrib]
    have htot : ∑ b : Fin nBlk, w b * ∑ i : Fin m, v b i ^ 2 = ((m : ℝ) - 1) * γ₀ ^ 2 := by
      have := (div_eq_iff hm1_pos.ne').mp hγ₀_sq.symm
      linarith
    rw [htot]
  have hlin_deriv : HasDerivAt (fun t : ℝ ↦ -t * Real.sqrt (E_W * E_H) * γ₀)
      (-Real.sqrt (E_W * E_H) * γ₀) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).neg.mul_const (Real.sqrt (E_W * E_H))).mul_const γ₀)
  have hψ_deriv : HasDerivAt ψ (((m : ℝ) - 1) * γ₀ ^ 2 - Real.sqrt (E_W * E_H) * γ₀) 0 :=
    (hlin_deriv.sub hent_deriv).congr_deriv (by ring)
  have hev_le : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0), t⁻¹ * (ψ t - ψ 0) ≤ 0 := by
    filter_upwards [nhdsWithin_le_nhds hev_mem, self_mem_nhdsWithin] with t ht_mem ht_pos
    have hle : phiMulti E_W E_H w y (y - t • v) ≤ phiMulti E_W E_H w y y := hmax ht_mem
    rw [hphi_eq ht_pos.le, show phiMulti E_W E_H w y y = ψ 0 by simpa using hphi_eq le_rfl] at hle
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr ht_pos.le) (sub_nonpos.mpr hle)
  have hderiv_le := le_of_tendsto (by simpa using hψ_deriv.tendsto_slope_zero_right) hev_le
  have hnn_le : nuclearNorm Z₀ ≤ Real.sqrt (E_W * E_H) := by
    rw [hnn_eq]; by_cases h0 : γ₀ = 0
    · rw [h0, mul_zero]; exact Real.sqrt_nonneg _
    · exact le_of_mul_le_mul_right (by linarith : ((m : ℝ) - 1) * γ₀ * γ₀ ≤
        Real.sqrt (E_W * E_H) * γ₀) (lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm h0))
  obtain ⟨W, H, hfeas, hWH⟩ :=
    exists_feasiblePair_of_nuclearNorm_le_of_le_rows Z₀ hmd hEW hEH hnn_le
  exact hnr ⟨W, H, hfeas, by rw [hWH, hsoftmax]⟩

/-- Under non-realizability of `multiBlockOrbitMatrixFin G enum y` (`0 < nBlk`, `2 ≤ m ≤ d`,
`0 < E_W, E_H`), there exists a unique solution `αStar` to `IsAlphaSystemSol`, and `αStar`
uniquely maximizes `phiMulti` over `simplexProd nBlk m`. -/
theorem exists_unique_isAlphaSystemSol_of_isNonRealizable {nBlk m d : ℕ}
    (G : Fin nBlk → Type*) [∀ b, Group (G b)] [∀ b, Fintype (G b)]
    [∀ b, MulAction (G b) (Fin m)] [∀ b, MulAction.IsMultiplyPretransitive (G b) (Fin m) 2]
    (enum : ∀ b : Fin nBlk, Fin (Fintype.card (G b)) ≃ G b)
    (hnBlk : 0 < nBlk) (hm : 2 ≤ m) (hmd : m ≤ d) {E_W E_H : ℝ} (hEW : 0 < E_W) (hEH : 0 < E_H)
    {y : Fin nBlk → Fin m → ℝ} (hy : ∀ b, Finset.univ.IsSimplexWeightOn (y b))
    (hnr : IsNonRealizable (multiBlockOrbitMatrixFin G enum y) E_W E_H d) :
    ∃! αStar : Fin nBlk → Fin m → ℝ,
      IsAlphaSystemSol E_W E_H (fun b ↦ (Fintype.card (G b) : ℝ)) y αStar ∧
        IsMaxOn (phiMulti E_W E_H (fun b ↦ (Fintype.card (G b) : ℝ)) y)
          (simplexProd nBlk m) αStar := by
  let w : Fin nBlk → ℝ := fun b ↦ (Fintype.card (G b) : ℝ)
  have hw : ∀ b, 0 < w b := fun b ↦
    Nat.cast_pos.mpr (lt_of_lt_of_le (by omega) (le_card_of_two_pretransitive hm))
  obtain ⟨αStar, ⟨hmem, hmax⟩, _⟩ := exists_unique_isMaxOn_phiMulti (by omega : 0 < m) E_W E_H hw y
  have hsol := isAlphaSystemSol_of_isMaxOn_ne hm hEW hEH hw (fun b ↦ (hy b).2) hmem hmax
    (ne_of_isMaxOn_phiMulti_of_isNonRealizable G enum hnBlk hm hmd hEW hEH hy hnr hmem hmax)
  exact ⟨αStar, ⟨hsol, hmax⟩, fun α ⟨hsol', _⟩ ↦ eq_of_isAlphaSystemSol hm hw hsol' hsol⟩

end AlphaSystem

end Papers.arxiv_2605_12756
