module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yingying Cai, Cole Jeznach, Xavier Tolsa,
   "Failure of dimension drop for harmonic measure on Ahlfors regular flat boundaries",
   arXiv:2610.15805, https://arxiv.org/abs/2610.15805. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2610_15805.CorrectionOperator
public import Papers.arxiv_2610_15805.TreeAhlfors

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Corrected Tree Geometry, DJJ Decomposition, and Previous-Generation Estimates

Formalization of the scaling parameter $\tau = N^2 r$, the general DJJ decomposition of
$g_{n+1}(x_k) - g_n(p)$, the discrete fields $F_{n,d}$ and $\Lambda_{n,d}$, quantitative
$C^1([-1, 1])$ deformation bounds, finite-prefix truncation and separation, the
previous-generation relative-scale and geometric-sum bounds (`lemma_prev_estimates`), and the
shared scale-choice (`scaleChoice`) and constant-sequence (`potConstSeq`) induction helpers.
All results use standard Lean axioms.
-/

public section

namespace Papers.arxiv_2610_15805

open Filter Polynomial Real Set
open scoped Topology

/-! ### Parameters, DJJ Decomposition, and Discrete Fields -/

section ParametersAndDJJ

/-- Natural scaling parameter `τ = N ^ 2 * r`. -/
noncomputable def tauParam (N : ℕ) (r : ℝ) : ℝ := (N : ℝ) ^ 2 * r
/-- Definitional formula for `tauParam`. -/
theorem tauParam_def (N : ℕ) (r : ℝ) : tauParam N r = (N : ℝ) ^ 2 * r := by rfl
/-- `tauParam N r` is strictly positive whenever `1 ≤ N` and `0 < r`. -/
theorem tauParam_pos {N : ℕ} (hN : 1 ≤ N) {r : ℝ} (hr : 0 < r) : 0 < tauParam N r := by
  have : (0 : ℝ) < N := Nat.cast_pos.mpr hN; rw [tauParam_def]; positivity
/-- `tauParam N r` is nonnegative whenever `0 ≤ r`. -/
theorem tauParam_nonneg (N : ℕ) {r : ℝ} (hr : 0 ≤ r) : 0 ≤ tauParam N r := by
  rw [tauParam_def]; positivity

private lemma tauParam_eq_inv_rpow {N : ℕ} (hN : 2 ≤ N) {s r : ℝ} (hs0 : 0 < s)
    (hr0 : 0 < r) (hr : (N : ℝ) * r ^ s = 1) : tauParam N r = ((N : ℝ) ^ (1 / s - 2))⁻¹ := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  rw [tauParam_def, r_eq_rpow_neg_inv hN hs0 hr0 hr, ← Real.rpow_natCast (N : ℝ) 2,
    ← Real.rpow_add hNpos, ← Real.rpow_neg hNpos.le]; congr 1; push_cast; ring

/-- For `0 < s < 1 / 2` and `ε > 0`, `tauParam N r ≤ ε` for large `N` with `N * r ^ s = 1`. -/
theorem exists_tauParam_le {s ε : ℝ} (hs0 : 0 < s) (hs1 : s < 1 / 2) (hε : 0 < ε) :
    ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ {N : ℕ}, N₀ ≤ N → ∀ {r : ℝ}, 0 < r → (N : ℝ) * r ^ s = 1 →
      tauParam N r ≤ ε := by
  have hα : 0 < 1 / s - 2 := by linarith [(lt_div_iff₀ hs0).mpr (by linarith : 2 * s < 1)]
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp
    (((tendsto_rpow_atTop hα).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop ε⁻¹)
  refine ⟨max M 2, le_max_right M 2, fun {N} hN {r} hr0 hr ↦ ?_⟩
  rw [tauParam_eq_inv_rpow ((le_max_right M 2).trans hN) hs0 hr0 hr, ← inv_inv ε]
  exact inv_anti₀ (inv_pos.mpr hε) (hM N ((le_max_left M 2).trans hN))
/-- For `0 < s < 1 / 2` and `ε > 0`, `tauParam N r * log N ≤ ε` for large `N`. -/
theorem exists_tauParam_mul_log_le {s ε : ℝ} (hs0 : 0 < s) (hs1 : s < 1 / 2) (hε : 0 < ε) :
    ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ {N : ℕ}, N₀ ≤ N → ∀ {r : ℝ}, 0 < r → (N : ℝ) * r ^ s = 1 →
      tauParam N r * Real.log (N : ℝ) ≤ ε := by
  set α : ℝ := (1 / s - 2) / 2
  have hα : 0 < α := half_pos (by linarith [(lt_div_iff₀ hs0).mpr (by linarith : 2 * s < 1)])
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp
    (((tendsto_rpow_atTop hα).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (α * ε)⁻¹)
  refine ⟨max M 2, le_max_right M 2, fun {N} hN {r} hr0 hr ↦ ?_⟩
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hNα : 0 < (N : ℝ) ^ α := Real.rpow_pos_of_pos hNpos α
  have hlog : Real.log (N : ℝ) ≤ (N : ℝ) ^ α / α := by
    rw [le_div_iff₀ hα, mul_comm, ← Real.log_rpow hNpos]
    linarith [Real.log_le_sub_one_of_pos hNα]
  have htau : tauParam N r = ((N : ℝ) ^ α * (N : ℝ) ^ α)⁻¹ := by
    rw [tauParam_eq_inv_rpow ((le_max_right M 2).trans hN) hs0 hr0 hr, ← Real.rpow_add hNpos]
    congr 2; dsimp only [α]; ring
  have hmul := mul_le_mul_of_nonneg_left (hM N ((le_max_left M 2).trans hN)) hα.le
  rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ hα.ne', one_mul] at hmul
  exact ((mul_le_mul_of_nonneg_left hlog (tauParam_nonneg N hr0.le)).trans_eq
    (show tauParam N r * ((N : ℝ) ^ α / α) = (α * (N : ℝ) ^ α)⁻¹ by
      rw [htau]; field_simp [hα.ne', hNα.ne'])).trans
    (by rw [← inv_inv ε]; exact inv_anti₀ (inv_pos.mpr hε) hmul)
section TreeFields
variable {N : ℕ} (r : ℝ) (a : ∀ n, (Fin n → Fin N) → ℝ) (Q : ∀ n, (Fin n → Fin N) → ℝ → ℝ)

/-- Local tree scale `ρ_p = a_n(p) * r ^ n` at generation `n` and node `p : Fin n → Fin N`. -/
noncomputable def treeScale (n : ℕ) (p : Fin n → Fin N) : ℝ := a n p * r ^ n
/-- Definitional formula for `treeScale`. -/
theorem treeScale_def (n : ℕ) (p : Fin n → Fin N) : treeScale r a n p = a n p * r ^ n := by rfl
/-- `treeScale r a n p` is strictly positive whenever `0 < r` and `0 < a n p`. -/
theorem treeScale_pos {r : ℝ} {a : ∀ n, (Fin n → Fin N) → ℝ} {n : ℕ} {p : Fin n → Fin N}
    (hr : 0 < r) (ha : 0 < a n p) : 0 < treeScale r a n p := by rw [treeScale_def]; positivity
/-- Child-coordinate formula expressed in terms of `treeScale`. -/
theorem treePt_snoc_eq_add_treeScale (n : ℕ) (p : Fin n → Fin N) (k : Fin N) :
    treePt r a Q (n + 1) (Fin.snoc p k) =
      treePt r a Q n p + treeScale r a n p * Q n p (chebNode N k) := by
  rw [treePt_snoc, treeScale_def]
/-- Sibling logarithmic interaction term `Δ₁` in the potential increment decomposition. -/
noncomputable def djjDelta1 (n : ℕ) (p : Fin n → Fin N) (k : Fin N) : ℝ :=
  ∑ m ∈ Finset.univ.erase k,
    Real.log |treePt r a Q (n + 1) (Fin.snoc p k) - treePt r a Q (n + 1) (Fin.snoc p m)|
/-- Parent-displacement term `Δ₂` in the potential increment decomposition. -/
noncomputable def djjDelta2 (n : ℕ) (p : Fin n → Fin N) (k : Fin N) : ℝ :=
  (N : ℝ) * ∑ y ∈ Finset.univ.erase p,
    (Real.log |treePt r a Q (n + 1) (Fin.snoc p k) - treePt r a Q n y| -
      Real.log |treePt r a Q n p - treePt r a Q n y|)
/-- Non-sibling child-displacement term `Δ₃` in the potential increment decomposition. -/
noncomputable def djjDelta3 (n : ℕ) (p : Fin n → Fin N) (k : Fin N) : ℝ :=
  ∑ y ∈ Finset.univ.erase p, ∑ m : Fin N,
    (Real.log |treePt r a Q (n + 1) (Fin.snoc p k) - treePt r a Q (n + 1) (Fin.snoc y m)| -
      Real.log |treePt r a Q (n + 1) (Fin.snoc p k) - treePt r a Q n y|)
/-- Definitional formula for `djjDelta1`. -/
theorem djjDelta1_def (n : ℕ) (p : Fin n → Fin N) (k : Fin N) : djjDelta1 r a Q n p k =
    ∑ m ∈ Finset.univ.erase k,
      Real.log |treePt r a Q (n + 1) (Fin.snoc p k) - treePt r a Q (n + 1) (Fin.snoc p m)| := by
  rfl
/-- Definitional formula for `djjDelta2`. -/
theorem djjDelta2_def (n : ℕ) (p : Fin n → Fin N) (k : Fin N) : djjDelta2 r a Q n p k =
    (N : ℝ) * ∑ y ∈ Finset.univ.erase p,
      (Real.log |treePt r a Q (n + 1) (Fin.snoc p k) - treePt r a Q n y| -
        Real.log |treePt r a Q n p - treePt r a Q n y|) := by rfl
/-- Definitional formula for `djjDelta3`. -/
theorem djjDelta3_def (n : ℕ) (p : Fin n → Fin N) (k : Fin N) : djjDelta3 r a Q n p k =
    ∑ y ∈ Finset.univ.erase p, ∑ m : Fin N,
      (Real.log |treePt r a Q (n + 1) (Fin.snoc p k) - treePt r a Q (n + 1) (Fin.snoc y m)| -
        Real.log |treePt r a Q (n + 1) (Fin.snoc p k) - treePt r a Q n y|) := by rfl
/-- Scale-separation formula for the sibling interaction term `djjDelta1`. -/
theorem djjDelta1_eq_log_scale_add {r : ℝ} {a : ∀ n, (Fin n → Fin N) → ℝ}
    {Q : ∀ n, (Fin n → Fin N) → ℝ → ℝ} {n : ℕ} {p : Fin n → Fin N} {k : Fin N}
    (hρ : 0 < treeScale r a n p)
    (hQ : ∀ m ∈ Finset.univ.erase k, Q n p (chebNode N k) ≠ Q n p (chebNode N m)) :
    djjDelta1 r a Q n p k = ((N : ℝ) - 1) * Real.log (treeScale r a n p) +
      ∑ m ∈ Finset.univ.erase k, Real.log |Q n p (chebNode N k) - Q n p (chebNode N m)| := by
  rw [djjDelta1_def, Finset.sum_congr rfl fun m hm ↦ by
    rw [treePt_snoc_eq_add_treeScale, treePt_snoc_eq_add_treeScale, add_sub_add_left_eq_sub,
      ← mul_sub, abs_mul, abs_of_pos hρ,
      Real.log_mul hρ.ne' (abs_ne_zero.mpr (sub_ne_zero.mpr (hQ m hm)))],
    Finset.sum_add_distrib, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ k),
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub k.pos, Nat.cast_one]
/-- Exact sibling interaction formula when the deformation fixes the Chebyshev nodes. -/
theorem djjDelta1_eq_of_id (hN : 1 ≤ N) {r : ℝ} {a : ∀ n, (Fin n → Fin N) → ℝ}
    {Q : ∀ n, (Fin n → Fin N) → ℝ → ℝ} {n : ℕ} {p : Fin n → Fin N} {k : Fin N}
    (hρ : 0 < treeScale r a n p) (hQ : ∀ j : Fin N, Q n p (chebNode N j) = chebNode N j) :
    djjDelta1 r a Q n p k = ((N : ℝ) - 1) * Real.log (treeScale r a n p) +
      chebInteractionMax N + chebProfile N k := by
  have hsum : ∑ m ∈ Finset.univ.erase k, Real.log |Q n p (chebNode N k) - Q n p (chebNode N m)| =
      chebInteraction N k := by
    rw [chebInteraction_def]; exact Finset.sum_congr rfl fun m _ ↦ by rw [hQ k, hQ m]
  rw [djjDelta1_eq_log_scale_add hρ fun m hm ↦ by
      rw [hQ k, hQ m]; exact (chebNode_inj hN).ne (Finset.mem_erase.mp hm).1.symm,
    hsum, chebProfile_def]; ring
/-- Potential increment identity decomposing `g_{n+1}(x_k) - g_n(p)` into `Δ₁ + Δ₂ + Δ₃`. -/
theorem treeDiscretePotential_sub_parent (hN : 1 ≤ N) (n : ℕ) (p : Fin n → Fin N) (k : Fin N) :
    treeDiscretePotential r a Q (n + 1) (Fin.snoc p k) - treeDiscretePotential r a Q n p =
      ((N : ℝ) ^ (n + 1))⁻¹ *
        (djjDelta1 r a Q n p k + djjDelta2 r a Q n p k + djjDelta3 r a Q n p k) := by
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let f : (Fin (n + 1) → Fin N) → ℝ :=
    fun w ↦ Real.log |treePt r a Q (n + 1) (Fin.snoc p k) - treePt r a Q (n + 1) w|
  let e : (Fin n → Fin N) × Fin N ≃ (Fin (n + 1) → Fin N) :=
    ⟨fun ym ↦ Fin.snoc ym.1 ym.2, fun w ↦ (Fin.init w, w (Fin.last n)),
      fun _ ↦ by simp, fun _ ↦ by simp⟩
  have hsplit : ∑ w ∈ Finset.univ.erase (Fin.snoc p k), f w =
      (∑ m ∈ Finset.univ.erase k, f (Fin.snoc p m)) +
        ∑ y ∈ Finset.univ.erase p, ∑ m : Fin N, f (Fin.snoc y m) := by
    have h2 := Equiv.sum_comp e f
    rw [Fintype.sum_prod_type] at h2; simp only [e, Equiv.coe_fn_mk] at h2
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ p),
      ← Finset.add_sum_erase Finset.univ (fun m ↦ f (Fin.snoc p m)) (Finset.mem_univ k)] at h2
    linarith [Finset.add_sum_erase Finset.univ f (Finset.mem_univ (Fin.snoc p k))]
  have hsum23 : djjDelta2 r a Q n p k + djjDelta3 r a Q n p k =
      (∑ y ∈ Finset.univ.erase p, ∑ m : Fin N, f (Fin.snoc y m)) -
        (N : ℝ) * ∑ y ∈ Finset.univ.erase p, Real.log |treePt r a Q n p - treePt r a Q n y| := by
    rw [djjDelta2_def, djjDelta3_def]
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum, mul_sub]; dsimp only [f]; ring
  rw [treeDiscretePotential_def, treeDiscretePotential_def, add_assoc, hsum23,
    show djjDelta1 r a Q n p k = ∑ m ∈ Finset.univ.erase k, f (Fin.snoc p m) from rfl,
    ← add_sub_assoc, ← hsplit, pow_succ]; dsimp only [f]; field_simp [hNne]
/-- Discrete inverse-power field `F_{n,d}(p) = ∑_{y ≠ p} ((x_n(p) - x_n(y)) ^ d)⁻¹`. -/
noncomputable def discreteField (n d : ℕ) (p : Fin n → Fin N) : ℝ :=
  ∑ y ∈ Finset.univ.erase p, ((treePt r a Q n p - treePt r a Q n y) ^ d)⁻¹
/-- Definitional formula for `discreteField`. -/
theorem discreteField_def (n d : ℕ) (p : Fin n → Fin N) : discreteField r a Q n d p =
    ∑ y ∈ Finset.univ.erase p, ((treePt r a Q n p - treePt r a Q n y) ^ d)⁻¹ := by rfl
/-- At generation `0`, `discreteField` vanishes identically. -/
@[simp] theorem discreteField_zero (d : ℕ) (p : Fin 0 → Fin N) :
    discreteField r a Q 0 d p = 0 := by
  rw [discreteField_def]
  exact Finset.sum_eq_zero fun y hy ↦ absurd (Subsingleton.elim y p) (Finset.mem_erase.mp hy).1
/-- Rescaled discrete field `Λ_{n,d}(p) = N * ρ_p ^ d * F_{n,d}(p)`. -/
noncomputable def scaledDiscreteField (n d : ℕ) (p : Fin n → Fin N) : ℝ :=
  (N : ℝ) * (treeScale r a n p) ^ d * discreteField r a Q n d p
/-- Definitional formula for `scaledDiscreteField`. -/
theorem scaledDiscreteField_def (n d : ℕ) (p : Fin n → Fin N) : scaledDiscreteField r a Q n d p =
    (N : ℝ) * (treeScale r a n p) ^ d * discreteField r a Q n d p := by rfl
/-- At generation `0`, `scaledDiscreteField` vanishes identically. -/
@[simp] theorem scaledDiscreteField_zero (d : ℕ) (p : Fin 0 → Fin N) :
    scaledDiscreteField r a Q 0 d p = 0 := by
  rw [scaledDiscreteField_def, discreteField_zero, mul_zero]
end TreeFields
end ParametersAndDJJ

/-! ### Quantitative `C^1([-1, 1])` Deformation Consequences -/

section DeformationBounds
/-- Regularity and derivative closeness to `1` for `X + P` in terms of `polyC1IccNorm P`. -/
theorem deriv_eval_sub_one_le_of_polyC1IccNorm (P : ℝ[X]) :
    ContinuousOn (fun t : ℝ ↦ (Polynomial.X + P).eval t) (Set.Icc (-1 : ℝ) 1) ∧
    DifferentiableOn ℝ (fun t : ℝ ↦ (Polynomial.X + P).eval t) (Set.Ioo (-1 : ℝ) 1) ∧
    ∀ t ∈ Set.Ioo (-1 : ℝ) 1,
      |deriv (fun t : ℝ ↦ (Polynomial.X + P).eval t) t - 1| ≤ polyC1IccNorm P := by
  refine ⟨(Polynomial.X + P).differentiable.continuous.continuousOn,
    (Polynomial.X + P).differentiable.differentiableOn, fun t ht ↦ ?_⟩
  have hd : deriv (fun x : ℝ ↦ (Polynomial.X + P).eval x) t = _ :=
    ((Polynomial.X + P).hasDerivAt t).deriv
  rw [hd, Polynomial.derivative_add, Polynomial.derivative_X, Polynomial.eval_add,
    Polynomial.eval_one, add_sub_cancel_left]
  exact abs_deriv_eval_le_polyC1IccNorm (Set.Ioo_subset_Icc_self ht)
variable {f : ℝ → ℝ} {δ : ℝ} (hcont : ContinuousOn f (Set.Icc (-1 : ℝ) 1))
  (hdiff : DifferentiableOn ℝ f (Set.Ioo (-1 : ℝ) 1)) (hδ : 0 ≤ δ)
  (hderiv : ∀ t ∈ Set.Ioo (-1 : ℝ) 1, |deriv f t - 1| ≤ δ)
include hcont hdiff hδ hderiv
/-- Lipschitz perturbation bound `|(f u - f v) - (u - v)| ≤ δ * |u - v|` on `[-1, 1]`. -/
theorem abs_sub_sub_le_of_deriv_sub_one_le {u v : ℝ}
    (hu : u ∈ Set.Icc (-1 : ℝ) 1) (hv : v ∈ Set.Icc (-1 : ℝ) 1) :
    |(f u - f v) - (u - v)| ≤ δ * |u - v| := by
  let g : ℝ → ℝ := fun t ↦ f t - t
  have hord {a b : ℝ} (ha : a ∈ Set.Icc (-1 : ℝ) 1) (hb : b ∈ Set.Icc (-1 : ℝ) 1) (hab : a < b) :
      |g b - g a| ≤ δ * (b - a) := by
    have hoo : Set.Ioo a b ⊆ Set.Ioo (-1 : ℝ) 1 :=
      fun _ ht ↦ ⟨lt_of_le_of_lt ha.1 ht.1, lt_of_lt_of_le ht.2 hb.2⟩
    obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope g hab
      ((hcont.sub continuousOn_id).mono (Set.Icc_subset_Icc ha.1 hb.2))
      ((hdiff.sub differentiableOn_id).mono hoo)
    have hdg : HasDerivAt g (deriv f c - 1) c :=
      (hdiff.differentiableAt (isOpen_Ioo.mem_nhds (hoo hc))).hasDerivAt.sub (hasDerivAt_id c)
    have hba : 0 < b - a := sub_pos.mpr hab
    rw [← (eq_div_iff hba.ne').mp hslope, abs_mul, abs_of_pos hba, hdg.deriv]
    exact mul_le_mul (hderiv c (hoo hc)) le_rfl hba.le hδ
  rcases lt_trichotomy u v with huv | rfl | hvu
  · rw [show (f u - f v) - (u - v) = -(g v - g u) by dsimp only [g]; ring, abs_neg,
      abs_of_neg (sub_neg.mpr huv), neg_sub]; exact hord hu hv huv
  · simp
  · rw [show (f u - f v) - (u - v) = g u - g v by dsimp only [g]; ring,
      abs_of_pos (sub_pos.mpr hvu)]; exact hord hv hu hvu
/-- Uniform bi-Lipschitz estimate on `[-1, 1]` when `|deriv f - 1| ≤ δ ≤ 1 / 2`. -/
theorem bilip_of_deriv_sub_one_le (hδ1 : δ ≤ 1 / 2) {u v : ℝ}
    (hu : u ∈ Set.Icc (-1 : ℝ) 1) (hv : v ∈ Set.Icc (-1 : ℝ) 1) :
    |u - v| / 2 ≤ |f u - f v| ∧ |f u - f v| ≤ 2 * |u - v| := by
  have hhalf := (abs_sub_sub_le_of_deriv_sub_one_le hcont hdiff hδ hderiv hu hv).trans
    (mul_le_mul_of_nonneg_right hδ1 (abs_nonneg _))
  have h1 := (abs_sub_abs_le_abs_sub (u - v) (f u - f v)).trans_eq (abs_sub_comm _ _)
  have h2 := abs_sub_abs_le_abs_sub (f u - f v) (u - v)
  exact ⟨by linarith, by linarith [abs_nonneg (u - v)]⟩
/-- Distance to the identity `|f t - t| ≤ 2 * δ` on `[-1, 1]` under zero Chebyshev mean. -/
theorem abs_sub_id_le_of_deriv_sub_one_le {N : ℕ} (hN : 1 ≤ N)
    (hbary : ∑ k : Fin N, f (chebNode N k) = 0) {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    |f t - t| ≤ 2 * δ := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hsum : (N : ℝ) * (f t - t) =
      ∑ k : Fin N, ((f t - f (chebNode N k)) - (t - chebNode N k)) := by
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, hbary, sum_chebNode_eq_zero hN, sub_zero]; ring
  have habs := congrArg abs hsum; rw [abs_mul, abs_of_pos hNpos] at habs
  refine le_of_mul_le_mul_left ((habs.trans_le ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun k _ ↦
      (abs_sub_sub_le_of_deriv_sub_one_le hcont hdiff hδ hderiv ht (chebNode_mem_Icc k)).trans
        ((mul_le_mul_of_nonneg_left ((abs_sub t _).trans
          (by linarith [abs_le.mpr ht, abs_chebNode_le_one k])) hδ).trans_eq
          (mul_comm δ 2))))).trans_eq (by simp)) hNpos
/-- Uniform bound `|f t| ≤ 2` on `[-1, 1]` when `|deriv f - 1| ≤ δ ≤ 1 / 2` and mean is `0`. -/
theorem abs_le_two_of_deriv_sub_one_le (hδ1 : δ ≤ 1 / 2) {N : ℕ} (hN : 1 ≤ N)
    (hbary : ∑ k : Fin N, f (chebNode N k) = 0) {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    |f t| ≤ 2 := by
  have h1 := abs_sub_id_le_of_deriv_sub_one_le hcont hdiff hδ hderiv hN hbary ht
  have h3 : |f t| ≤ |f t - t| + |t| := by simpa using abs_add_le (f t - t) t
  linarith [abs_le.mpr ht]

end DeformationBounds

/-! ### Finite-Prefix Truncation and Prefix Congruence -/

section PrefixTruncation
variable {N : ℕ}
/-- Truncated scale family agreeing with `a` through generation `n`, equal to `1` thereafter. -/
def truncScale (n : ℕ) (a : ∀ k, (Fin k → Fin N) → ℝ) (k : ℕ) (w : Fin k → Fin N) : ℝ :=
  if k ≤ n then a k w else 1
/-- Definitional formula for `truncScale`. -/
theorem truncScale_def (n : ℕ) (a : ∀ k, (Fin k → Fin N) → ℝ) (k : ℕ) (w : Fin k → Fin N) :
    truncScale n a k w = if k ≤ n then a k w else 1 := by rfl
/-- Truncated deformation family agreeing with `Q` before generation `n`, identity thereafter. -/
def truncDef (n : ℕ) (Q : ∀ k, (Fin k → Fin N) → ℝ → ℝ) (k : ℕ) (w : Fin k → Fin N) (t : ℝ) : ℝ :=
  if k < n then Q k w t else t
/-- Definitional formula for `truncDef`. -/
theorem truncDef_def (n : ℕ) (Q : ∀ k, (Fin k → Fin N) → ℝ → ℝ) (k : ℕ) (w : Fin k → Fin N)
    (t : ℝ) : truncDef n Q k w t = if k < n then Q k w t else t := by rfl
section PrefixCongr
variable (r : ℝ) {a a' : ∀ k, (Fin k → Fin N) → ℝ} {Q Q' : ∀ k, (Fin k → Fin N) → ℝ → ℝ}

/-- Prefix congruence for `treePt` on levels `< m`. -/
theorem treePt_congr_lt : ∀ {m : ℕ}, (∀ k < m, ∀ w : Fin k → Fin N, a k w = a' k w) →
    (∀ k < m, ∀ w : Fin k → Fin N, ∀ t : ℝ, Q k w t = Q' k w t) →
    ∀ w : Fin m → Fin N, treePt r a Q m w = treePt r a' Q' m w
  | 0, _, _, _ => by simp [treePt_zero]
  | m + 1, ha, hQ, w => by
    rw [treePt_succ, treePt_succ, treePt_congr_lt (fun k hk ↦ ha k (Nat.lt_succ_of_lt hk))
        (fun k hk ↦ hQ k (Nat.lt_succ_of_lt hk)) (Fin.init w),
      ha m (Nat.lt_succ_self m) (Fin.init w),
      hQ m (Nat.lt_succ_self m) (Fin.init w) (chebNode N (w (Fin.last m)))]
/-- Prefix congruence for `treeDiscretePotential` on levels `< m`. -/
theorem treeDiscretePotential_congr_lt {m : ℕ} (ha : ∀ k < m, ∀ w : Fin k → Fin N, a k w = a' k w)
    (hQ : ∀ k < m, ∀ w : Fin k → Fin N, ∀ t : ℝ, Q k w t = Q' k w t) (w : Fin m → Fin N) :
    treeDiscretePotential r a Q m w = treeDiscretePotential r a' Q' m w := by
  rw [treeDiscretePotential_def, treeDiscretePotential_def]
  exact congrArg _ (Finset.sum_congr rfl fun u _ ↦ by
    rw [treePt_congr_lt r ha hQ w, treePt_congr_lt r ha hQ u])
/-- Prefix congruence for `discreteField` on levels `< m`. -/
theorem discreteField_congr_lt {m : ℕ} (ha : ∀ k < m, ∀ w : Fin k → Fin N, a k w = a' k w)
    (hQ : ∀ k < m, ∀ w : Fin k → Fin N, ∀ t : ℝ, Q k w t = Q' k w t) (d : ℕ) (p : Fin m → Fin N) :
    discreteField r a Q m d p = discreteField r a' Q' m d p := by
  rw [discreteField_def, discreteField_def]
  exact Finset.sum_congr rfl fun y _ ↦ by
    rw [treePt_congr_lt r ha hQ p, treePt_congr_lt r ha hQ y]
/-- Truncating scales and deformations at generation `n` leaves `treePt` unchanged for `m ≤ n`. -/
theorem treePt_trunc_eq (a : ∀ k, (Fin k → Fin N) → ℝ) (Q : ∀ k, (Fin k → Fin N) → ℝ → ℝ)
    {m n : ℕ} (hmn : m ≤ n) (w : Fin m → Fin N) :
    treePt r (truncScale n a) (truncDef n Q) m w = treePt r a Q m w :=
  treePt_congr_lt r
    (fun k hk _ ↦ by rw [truncScale_def, ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h])
    (fun k hk _ _ ↦ by rw [truncDef_def, ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h]) w
end PrefixCongr

section PrefixGeometry
variable {N : ℕ} (hN : 2 ≤ N) {s C₁ r : ℝ}
  (hs0 : 0 < s) (hs1 : s < 1 / 2) (hC₁ : 0 < C₁) (hr0 : 0 < r) (hr : (N : ℝ) * r ^ s = 1)
  {n : ℕ} {a : ∀ k, (Fin k → Fin N) → ℝ} {Q : ∀ k, (Fin k → Fin N) → ℝ → ℝ}
  (ha0 : ∀ w : Fin 0 → Fin N, a 0 w = 1) (ha_lo : ∀ k ≤ n, ∀ w : Fin k → Fin N, 1 ≤ a k w)
  (ha_hi : ∀ k, k + 1 ≤ n → ∀ w : Fin (k + 1) → Fin N,
    a (k + 1) w ≤ C₁ * (N : ℝ) * Real.sin (chebAngle N (w (Fin.last k))))
  (hQ_bdd : ∀ k < n, ∀ w : Fin k → Fin N, ∀ j : Fin N, |Q k w (chebNode N j)| ≤ 2)
  (hQ_bilip : ∀ k < n, ∀ w : Fin k → Fin N, ∀ j l : Fin N,
    |chebNode N j - chebNode N l| / 2 ≤ |Q k w (chebNode N j) - Q k w (chebNode N l)| ∧
      |Q k w (chebNode N j) - Q k w (chebNode N l)| ≤ 2 * |chebNode N j - chebNode N l|)
  (hsmall : 48 * max C₁ 1 * (N : ℝ) ^ 2 * r ≤ chebGapConst)
include hN hs0 hs1 hC₁ hr0 hr ha0 ha_lo ha_hi hQ_bdd hQ_bilip hsmall

/-- Finite-prefix sharp separation estimate on nearest-common-ancestor shells for `m ≤ n`. -/
theorem treePt_sep_sharp_prefix {m ℓ : ℕ} (hmn : m ≤ n) (hℓ1 : 1 ≤ ℓ) (hℓm : ℓ ≤ m)
    {w u : Fin m → Fin N} (hu : u ∈ ncaShell w ℓ) :
    (chebGapConst / 4) * r ^ (m - ℓ) *
        max (Real.sin (chebAngle N (w ⟨m - ℓ, by omega⟩)))
          (Real.sin (chebAngle N (u ⟨m - ℓ, by omega⟩))) / N ≤
        |treePt r a Q m w - treePt r a Q m u| ∧
      |treePt r a Q m w - treePt r a Q m u| ≤ 10 * C₁ * (N : ℝ) * r ^ (m - ℓ) := by
  have hN1 : 1 ≤ N := by omega
  simpa only [treePt_trunc_eq r a Q hmn] using treePt_sep_sharp (a := truncScale n a)
    (Q := truncDef n Q) hN hs0 hs1 hC₁ hr0 hr
    (fun w ↦ by rw [truncScale_def, ite_eq_left_iff.mpr (by omega), ha0 w])
    (fun k w ↦ by rw [truncScale_def]; split_ifs with hk; exacts [ha_lo k hk w, le_rfl])
    (fun k w ↦ by
      rw [truncScale_def]; split_ifs with hk
      · exact ha_hi k hk w
      · let w0 : Fin 1 → Fin N := fun _ ↦ ⟨0, hN1⟩
        exact ((ha_lo 1 (by omega) w0).trans (by simpa [w0, Fin.last] using ha_hi 0 (by omega) w0)
          ).trans (mul_le_mul_of_nonneg_left (sin_chebAngle_zero_le hN1 _) (by positivity)))
    (fun k w j ↦ by
      rw [truncDef_def]; split_ifs with hk
      exacts [hQ_bdd k hk w j, (abs_chebNode_le_one j).trans (by norm_num)])
    ((by have := le_max_left C₁ 1; gcongr : _ ≤ 48 * max C₁ 1 * (N : ℝ) ^ 2 * r).trans hsmall)
    (fun k w j l ↦ by
      rw [truncDef_def, truncDef_def]; split_ifs with hk
      exacts [hQ_bilip k hk w j l, ⟨by linarith [abs_nonneg (chebNode N j - chebNode N l)],
        by linarith [abs_nonneg (chebNode N j - chebNode N l)]⟩]) hℓ1 hℓm hu
/-- Finite-prefix two-sided separation estimate on nearest-common-ancestor shells for `m ≤ n`. -/
theorem treePt_sep_nca_prefix {m ℓ : ℕ} (hmn : m ≤ n) (hℓ1 : 1 ≤ ℓ) (hℓm : ℓ ≤ m)
    {w u : Fin m → Fin N} (hu : u ∈ ncaShell w ℓ) :
    (chebGapConst / 4) * (N : ℝ) ^ (-2 : ℤ) * r ^ (m - ℓ) ≤
        |treePt r a Q m w - treePt r a Q m u| ∧
      |treePt r a Q m w - treePt r a Q m u| ≤ 10 * C₁ * (N : ℝ) * r ^ (m - ℓ) := by
  have hsep := treePt_sep_sharp_prefix hN hs0 hs1 hC₁ hr0 hr ha0 ha_lo ha_hi hQ_bdd hQ_bilip
    hsmall hmn hℓ1 hℓm hu
  refine ⟨(le_trans ?_ hsep.1), hsep.2⟩
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega); have hcpos := chebGapConst_pos
  have hsin : (N : ℝ)⁻¹ ≤ max (Real.sin (chebAngle N (w ⟨m - ℓ, by omega⟩)))
      (Real.sin (chebAngle N (u ⟨m - ℓ, by omega⟩))) :=
    (sin_chebAngle_ge_inv (by omega) _).trans (le_max_left _ _)
  exact (show _ = (chebGapConst / 4) * r ^ (m - ℓ) * (N : ℝ)⁻¹ / N by
    rw [zpow_neg, zpow_two]; field_simp [hNpos.ne']).trans_le (by gcongr)
/-- Finite-prefix injectivity of `treePt r a Q m` for `m ≤ n`. -/
theorem treePt_inj_prefix {m : ℕ} (hmn : m ≤ n) : Function.Injective (treePt r a Q m) := by
  intro w u heq; by_contra hne
  obtain ⟨ℓ, hℓ, hu⟩ := Finset.mem_biUnion.mp (by
    rw [← erase_univ_eq_biUnion_ncaShell]
    exact Finset.mem_erase.mpr ⟨Ne.symm hne, Finset.mem_univ _⟩)
  have hsep := (treePt_sep_nca_prefix hN hs0 hs1 hC₁ hr0 hr ha0 ha_lo ha_hi hQ_bdd hQ_bilip
    hsmall hmn (Finset.mem_Icc.mp hℓ).1 (Finset.mem_Icc.mp hℓ).2 hu).1
  have hpos : 0 < (chebGapConst / 4) * (N : ℝ) ^ (-2 : ℤ) * r ^ (m - ℓ) := by
    have : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega); have := chebGapConst_pos; positivity
  rw [heq, sub_self, abs_zero] at hsep; linarith

/-! ### Previous-Generation Geometric Estimates -/

/-- Relative-scale estimate `(ρ_p + ρ_y) / |x_n(p) - x_n(y)| ≤ (8 * C₁ / c) * τ` for distinct
generation-`n` nodes `p ≠ y`, with constant independent of the deformation constant. -/
theorem treeScale_add_div_abs_sub_le {p y : Fin n → Fin N} (hy : y ≠ p) :
    (treeScale r a n p + treeScale r a n y) / |treePt r a Q n p - treePt r a Q n y| ≤
      (8 * C₁ / chebGapConst) * tauParam N r := by
  have hN1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1; have hcpos := chebGapConst_pos
  have ⟨hr_inv, hr_half⟩ := r_le_inv_and_half hN hs0 hs1 hr0 hr
  obtain ⟨ℓ, hℓ_icc, hy_shell⟩ := Finset.mem_biUnion.mp (by
    rw [← erase_univ_eq_biUnion_ncaShell]; exact Finset.mem_erase.mpr ⟨hy, Finset.mem_univ y⟩)
  obtain ⟨hℓ1, hℓn⟩ := Finset.mem_Icc.mp hℓ_icc
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
  have hnum : ∀ u : Fin (m + 1) → Fin N, treeScale r a (m + 1) u ≤
      C₁ * (N : ℝ) * Real.sin (chebAngle N (u (Fin.last m))) * r ^ (m + 1) := fun u ↦ by
    rw [treeScale_def]; exact mul_le_mul_of_nonneg_right (ha_hi m le_rfl u) (by positivity)
  rcases eq_or_lt_of_le hℓ1 with rfl | hℓ2
  · have hsep := (treePt_sep_sharp_prefix hN hs0 hs1 hC₁ hr0 hr ha0 ha_lo ha_hi hQ_bdd hQ_bilip
      hsmall le_rfl le_rfl hℓn hy_shell).1
    set Msin := max (Real.sin (chebAngle N (p (Fin.last m))))
      (Real.sin (chebAngle N (y (Fin.last m))))
    have hMsin : 0 < Msin := lt_of_lt_of_le (sin_chebAngle_pos hN1 _) (le_max_left _ _)
    simp only [Nat.add_sub_cancel] at hsep
    change (chebGapConst / 4) * r ^ m * Msin / N ≤ _ at hsep
    have hle (u : Fin (m + 1) → Fin N) (hu : Real.sin (chebAngle N (u (Fin.last m))) ≤ Msin) :
        treeScale r a (m + 1) u ≤ C₁ * (N : ℝ) * Msin * r ^ (m + 1) := (hnum u).trans (by gcongr)
    have hpy : treeScale r a (m + 1) p + treeScale r a (m + 1) y ≤
        2 * C₁ * (N : ℝ) * Msin * r ^ (m + 1) := by
      linarith [hle p (le_max_left _ _), hle y (le_max_right _ _)]
    refine (div_le_div₀ (by positivity) hpy (by positivity) hsep).trans_eq ?_
    rw [tauParam_def, pow_succ]; field_simp [hcpos.ne', hr0.ne', hMsin.ne', hNpos.ne']; ring
  · have hsep := (treePt_sep_nca_prefix hN hs0 hs1 hC₁ hr0 hr ha0 ha_lo ha_hi hQ_bdd hQ_bilip
      hsmall le_rfl hℓ1 hℓn hy_shell).1
    have h1 (u : Fin (m + 1) → Fin N) : treeScale r a (m + 1) u ≤ C₁ * (N : ℝ) * r ^ (m + 1) :=
      (hnum u).trans (by
        have := Real.sin_le_one (chebAngle N (u (Fin.last m)))
        exact (by gcongr : _ ≤ C₁ * (N : ℝ) * 1 * r ^ (m + 1)).trans_eq (by ring))
    have hNr_le : (N : ℝ) * r ≤ 1 :=
      (mul_le_mul_of_nonneg_left hr_inv hNpos.le).trans_eq (mul_inv_cancel₀ hNpos.ne')
    have hrℓ : r ^ ℓ ≤ r ^ 2 := pow_le_pow_of_le_one hr0.le (by linarith) hℓ2
    have htau_nn := tauParam_nonneg N hr0.le
    calc _ ≤ (2 * C₁ * (N : ℝ) * r ^ (m + 1)) /
            ((chebGapConst / 4) * (N : ℝ) ^ (-2 : ℤ) * r ^ (m + 1 - ℓ)) :=
          div_le_div₀ (by positivity) (by linarith [h1 p, h1 y]) (by positivity) hsep
      _ = (8 * C₁ / chebGapConst) * ((N : ℝ) ^ 3 * r ^ ℓ) := by
          rw [show r ^ (m + 1) = r ^ (m + 1 - ℓ) * r ^ ℓ by
            rw [← pow_add, Nat.sub_add_cancel hℓn], zpow_neg, zpow_two]
          field_simp [hcpos.ne', hNpos.ne', hr0.ne']; ring
      _ ≤ (8 * C₁ / chebGapConst) * tauParam N r := by
          gcongr; exact ((show (N : ℝ) ^ 3 * r ^ ℓ ≤ (N : ℝ) ^ 3 * r ^ 2 by gcongr).trans_eq
            (by rw [tauParam_def]; ring : _ = (N : ℝ) * r * tauParam N r)).trans
            ((mul_le_mul_of_nonneg_right hNr_le htau_nn).trans_eq (one_mul _))

end PrefixGeometry
end PrefixTruncation

section GeometricSumAndWrapper

private lemma sum_Icc_geom_le_two_mul_sq {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1 / 2) (n : ℕ) :
    ∑ ℓ ∈ Finset.Icc 2 n, q ^ ℓ ≤ 2 * q ^ 2 := by
  by_cases hn : n < 2
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]; positivity
  · have htele : (q - 1) * ∑ ℓ ∈ Finset.Icc 2 n, q ^ ℓ = q ^ (n + 1) - q ^ 2 := by
      rw [Finset.mul_sum, show Finset.Icc 2 n = Finset.Ico 2 (n + 1) from rfl]
      exact (Finset.sum_congr rfl fun ℓ _ ↦ by rw [pow_succ]; ring).trans
        (Finset.sum_Ico_sub (f := fun ℓ ↦ q ^ ℓ) (by omega))
    nlinarith [Finset.sum_nonneg (s := Finset.Icc 2 n) fun ℓ _ ↦ pow_nonneg hq0 ℓ,
      pow_nonneg hq0 (n + 1)]
private lemma ncaShell_one_eq_image {N m : ℕ} (p : Fin (m + 1) → Fin N) :
    ncaShell p 1 = (Finset.univ.erase (p (Fin.last m))).image (Fin.snoc (Fin.init p)) := by
  ext y; simp only [mem_ncaShell_iff le_rfl (Nat.succ_pos m), Finset.mem_image, Finset.mem_erase,
    Finset.mem_univ, and_true]
  have hlast : (⟨m + 1 - 1, by omega⟩ : Fin (m + 1)) = Fin.last m :=
    Fin.ext (Nat.add_sub_cancel m 1)
  refine ⟨fun ⟨hpre, hne⟩ ↦ ⟨y (Fin.last m), by rwa [hlast] at hne, ?_⟩, fun ⟨i, hi, hy⟩ ↦ ?_⟩
  · funext t; rcases lt_or_eq_of_le (Nat.le_of_lt_succ t.isLt) with hlt | hlast'
    · rw [show t = Fin.castSucc ⟨t.1, hlt⟩ from Fin.ext rfl, Fin.snoc_castSucc]
      exact (hpre _ (by simp; omega)).symm
    · rw [show t = Fin.last m from Fin.ext hlast', Fin.snoc_last]
  · subst hy; refine ⟨fun t ht ↦ ?_, by rw [hlast, Fin.snoc_last]; exact hi⟩
    rw [show t = Fin.castSucc ⟨t.1, by omega⟩ from Fin.ext rfl, Fin.snoc_castSucc]; rfl
/-- Weighted geometric-sum estimate over distinct nodes `y ≠ p`, with constant only in `d, C₁`. -/
theorem sum_treeScale_pow_div_abs_sub_pow_le {d : ℕ} (hd : 2 ≤ d) {C₁ : ℝ} (hC₁ : 0 < C₁) :
    ∃ C > 0, ∀ {N : ℕ}, 2 ≤ N → ∀ {s r : ℝ}, 0 < s → s < 1 / 2 → 0 < r →
      (N : ℝ) * r ^ s = 1 → tauParam N r ≤ 1 →
      ∀ (n : ℕ) {a : ∀ k, (Fin k → Fin N) → ℝ} {Q : ∀ k, (Fin k → Fin N) → ℝ → ℝ},
        (∀ w : Fin 0 → Fin N, a 0 w = 1) → (∀ k ≤ n, ∀ w : Fin k → Fin N, 1 ≤ a k w) →
        (∀ k, k + 1 ≤ n → ∀ w : Fin (k + 1) → Fin N,
          a (k + 1) w ≤ C₁ * (N : ℝ) * Real.sin (chebAngle N (w (Fin.last k)))) →
        (∀ k < n, ∀ w : Fin k → Fin N, ∀ j : Fin N, |Q k w (chebNode N j)| ≤ 2) →
        (∀ k < n, ∀ w : Fin k → Fin N, ∀ j l : Fin N,
          |chebNode N j - chebNode N l| / 2 ≤ |Q k w (chebNode N j) - Q k w (chebNode N l)| ∧
            |Q k w (chebNode N j) - Q k w (chebNode N l)| ≤ 2 * |chebNode N j - chebNode N l|) →
        48 * max C₁ 1 * (N : ℝ) ^ 2 * r ≤ chebGapConst → ∀ a_exp ≤ d, ∀ p : Fin n → Fin N,
          ∑ y ∈ Finset.univ.erase p,
            (treeScale r a n p) ^ (d - a_exp) * (treeScale r a n y) ^ a_exp /
              |treePt r a Q n p - treePt r a Q n y| ^ d ≤ C * (tauParam N r) ^ d := by
  obtain ⟨C_w, hCw_pos, hweighted⟩ := sum_sin_rpow_div_bilip_chebNode_sub_pow_le hd
  have hcpos := chebGapConst_pos
  refine ⟨C₁ ^ d * C_w * 2 ^ d + 2 * (4 * C₁ / chebGapConst) ^ d, by positivity,
    fun {N} hN {s r} hs0 hs1 hr0 hr htau1 n {a Q} ha0 ha_lo ha_hi hQ_bdd hQ_bilip hsmall
      a_exp ha_exp p ↦ ?_⟩
  have hN1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1; have htau_nn := tauParam_nonneg N hr0.le
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · rw [show (Finset.univ.erase p : Finset (Fin 0 → Fin N)) = ∅ by
      ext y; simp [Subsingleton.elim y p], Finset.sum_empty]; positivity
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
  let F : (Fin (m + 1) → Fin N) → ℝ := fun y ↦ (treeScale r a (m + 1) p) ^ (d - a_exp) *
    (treeScale r a (m + 1) y) ^ a_exp / |treePt r a Q (m + 1) p - treePt r a Q (m + 1) y| ^ d
  change ∑ y ∈ Finset.univ.erase p, F y ≤ _
  rw [erase_univ_eq_biUnion_ncaShell, Finset.sum_biUnion fun _ _ _ _ hne ↦
      pairwise_disjoint_ncaShell p hne,
    show Finset.Icc 1 (m + 1) = insert 1 (Finset.Icc 2 (m + 1)) by
      ext ℓ; simp only [Finset.mem_Icc, Finset.mem_insert]; omega, Finset.sum_insert (by simp)]
  have hsc : ∀ u : Fin (m + 1) → Fin N, 0 ≤ treeScale r a (m + 1) u ∧ treeScale r a (m + 1) u ≤
      C₁ * (N : ℝ) * Real.sin (chebAngle N (u (Fin.last m))) * r ^ (m + 1) := fun u ↦
    ⟨by rw [treeScale_def]; have := ha_lo (m + 1) le_rfl u; positivity,
      by rw [treeScale_def]; exact mul_le_mul_of_nonneg_right (ha_hi m le_rfl u) (by positivity)⟩
  have hpartA : ∑ y ∈ ncaShell p 1, F y ≤ (C₁ ^ d * C_w * 2 ^ d) * (tauParam N r) ^ d := by
    let q : Fin m → Fin N := Fin.init p; let j : Fin N := p (Fin.last m)
    have hsinj := sin_chebAngle_pos hN1 j
    rw [ncaShell_one_eq_image p, Finset.sum_image fun _ _ _ _ h ↦ by
      simpa [Fin.snoc_last] using congrArg (· (Fin.last m)) h]
    have htermA : ∀ i ∈ Finset.univ.erase j, F (Fin.snoc q i) ≤
        (C₁ ^ d * ((N : ℝ) * r) ^ d * Real.sin (chebAngle N j) ^ (d - a_exp)) *
          (Real.sin (chebAngle N i) ^ (a_exp : ℝ) /
            |Q m q (chebNode N j) - Q m q (chebNode N i)| ^ d) := fun i hi ↦ by
      have hsini := (sin_chebAngle_pos hN1 i).le
      have hQgap : 0 < |Q m q (chebNode N j) - Q m q (chebNode N i)| := lt_of_lt_of_le (half_pos
        (abs_pos.mpr (sub_ne_zero.mpr ((chebNode_inj hN1).ne (Finset.mem_erase.mp hi).1.symm))))
        (hQ_bilip m (Nat.lt_succ_self m) q j i).1
      have hden_ge : (r ^ m * |Q m q (chebNode N j) - Q m q (chebNode N i)|) ^ d ≤
          |treePt r a Q (m + 1) p - treePt r a Q (m + 1) (Fin.snoc q i)| ^ d := by
        have ham : 1 ≤ a m q := ha_lo m (Nat.le_succ m) q
        rw [treePt_succ, treePt_snoc, add_sub_add_left_eq_sub, ← mul_sub, abs_mul,
          abs_of_nonneg (mul_nonneg (zero_le_one.trans ham) (by positivity))]
        exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right
          (le_mul_of_one_le_left (by positivity) ham) (abs_nonneg _)) d
      have hi_ub := (hsc (Fin.snoc q i)).2; simp only [Fin.snoc_last] at hi_ub
      have hnum_le : (treeScale r a (m + 1) p) ^ (d - a_exp) *
          (treeScale r a (m + 1) (Fin.snoc q i)) ^ a_exp ≤ (C₁ * (N : ℝ) * r ^ (m + 1)) ^ d *
            Real.sin (chebAngle N j) ^ (d - a_exp) * Real.sin (chebAngle N i) ^ a_exp := by
        refine (mul_le_mul (pow_le_pow_left₀ (hsc p).1 (hsc p).2 _)
          (pow_le_pow_left₀ (hsc _).1 hi_ub _) (pow_nonneg (hsc _).1 _)
          (by positivity)).trans_eq ?_
        have hpa := pow_add (C₁ * (N : ℝ) * r ^ (m + 1)) (d - a_exp) a_exp
        rw [Nat.sub_add_cancel ha_exp] at hpa; rw [hpa]; simp only [mul_pow]; ring
      refine (div_le_div₀ (by positivity) hnum_le (by positivity) hden_ge).trans_eq ?_
      rw [Real.rpow_natCast, pow_succ r m]; simp only [mul_pow]; field_simp [hr0.ne', hQgap.ne']
    have hw := hweighted hN (Nat.cast_nonneg a_exp) (Nat.cast_le.mpr ha_exp) j (Q := Q m q)
      (by norm_num : (0 : ℝ) < 1 / 2)
      fun i _ ↦ by linarith [(hQ_bilip m (Nat.lt_succ_self m) q j i).1]
    rw [← Nat.cast_sub ha_exp, Real.rpow_natCast] at hw
    exact (((Finset.sum_le_sum htermA).trans_eq (Finset.mul_sum _ _ _).symm).trans
      (mul_le_mul_of_nonneg_left hw (by positivity))).trans_eq (by
        have hne : Real.sin (chebAngle N j) ^ (d - a_exp) ≠ 0 := (pow_pos hsinj _).ne'
        rw [tauParam_def, one_div, inv_pow, div_inv_eq_mul]; field_simp [hne]; ring)
  have hpartB : ∑ ℓ ∈ Finset.Icc 2 (m + 1), ∑ y ∈ ncaShell p ℓ, F y ≤
      (2 * (4 * C₁ / chebGapConst) ^ d) * (tauParam N r) ^ d := by
    have ⟨hr_inv, hr_half⟩ := r_le_inv_and_half hN hs0 hs1 hr0 hr
    set K : ℝ := (4 * C₁ / chebGapConst) ^ d
    have hq_le : (N : ℝ) * r ^ d ≤ 1 / 2 := by
      have h1 := (mul_le_mul_of_nonneg_left hr_inv hNpos.le).trans_eq (mul_inv_cancel₀ hNpos.ne')
      have h2 := ((pow_le_pow_of_le_one hr0.le (by linarith) (by omega : 1 ≤ d - 1)).trans_eq
        (pow_one r)).trans hr_half
      rw [show (N : ℝ) * r ^ d = (N : ℝ) * r * r ^ (d - 1) by
        rw [mul_assoc, ← pow_succ', Nat.sub_add_cancel (by omega)]]
      nlinarith [pow_nonneg hr0.le (d - 1)]
    have hscale (u : Fin (m + 1) → Fin N) : treeScale r a (m + 1) u ≤ C₁ * N * r ^ (m + 1) :=
      (hsc u).2.trans (by
        have := Real.sin_le_one (chebAngle N (u (Fin.last m)))
        exact (by gcongr : _ ≤ C₁ * (N : ℝ) * 1 * r ^ (m + 1)).trans_eq (by ring))
    have hshell : ∀ ℓ ∈ Finset.Icc 2 (m + 1),
        ∑ y ∈ ncaShell p ℓ, F y ≤ (K * (N : ℝ) ^ (3 * d)) * ((N : ℝ) * r ^ d) ^ ℓ := fun ℓ hℓ ↦ by
      rw [Finset.mem_Icc] at hℓ
      have htermB : ∀ y ∈ ncaShell p ℓ, F y ≤ K * (N : ℝ) ^ (3 * d) * (r ^ d) ^ ℓ := fun y hy ↦ by
        have hsep := (treePt_sep_nca_prefix hN hs0 hs1 hC₁ hr0 hr ha0 ha_lo ha_hi hQ_bdd hQ_bilip
          hsmall le_rfl (by omega) hℓ.2 hy).1
        have hnum_le := (mul_le_mul (pow_le_pow_left₀ (hsc p).1 (hscale p) (d - a_exp))
          (pow_le_pow_left₀ (hsc y).1 (hscale y) a_exp) (pow_nonneg (hsc y).1 _)
          (by positivity)).trans_eq (by rw [← pow_add, Nat.sub_add_cancel ha_exp])
        refine (div_le_div₀ (by positivity) hnum_le (by positivity)
          (pow_le_pow_left₀ (by positivity) hsep d)).trans_eq ?_
        rw [← div_pow, show (C₁ * (N : ℝ) * r ^ (m + 1)) /
            ((chebGapConst / 4) * (N : ℝ) ^ (-2 : ℤ) * r ^ (m + 1 - ℓ)) =
            (4 * C₁ / chebGapConst) * (N : ℝ) ^ 3 * r ^ ℓ by
          rw [show r ^ (m + 1) = r ^ (m + 1 - ℓ) * r ^ ℓ by
            rw [← pow_add, Nat.sub_add_cancel hℓ.2], zpow_neg, zpow_two]
          field_simp [hcpos.ne', hNpos.ne', hr0.ne'], mul_pow, mul_pow, ← pow_mul, ← pow_mul r,
          mul_comm ℓ d, pow_mul r]
      have hcard_le : ((ncaShell p ℓ).card : ℝ) ≤ (N : ℝ) ^ ℓ := by
        rw [card_ncaShell (by omega) hℓ.2 p]
        exact_mod_cast (Nat.mul_le_mul_right _ (Nat.sub_le N 1)).trans_eq
          (by rw [← pow_succ', Nat.sub_add_cancel (by omega)])
      exact (((Finset.sum_le_sum htermB).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])).trans
        (mul_le_mul_of_nonneg_right hcard_le (by positivity))).trans_eq (by rw [mul_pow]; ring)
    have hpow_le : (N : ℝ) ^ (3 * d) * ((N : ℝ) * r ^ d) ^ 2 ≤ (tauParam N r) ^ d := calc
      _ = (N : ℝ) ^ (3 * d + 2) * r ^ (2 * d) := by
          rw [mul_pow, ← pow_mul, mul_comm d 2, pow_add]; ring
      _ ≤ (N : ℝ) ^ (4 * d) * r ^ (2 * d) := mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ (Nat.one_le_cast.mpr hN1) (by omega)) (by positivity)
      _ = (tauParam N r) ^ d * (tauParam N r) ^ d := by
          rw [← pow_add, ← two_mul, tauParam_def, mul_pow, ← pow_mul]; ring_nf
      _ ≤ (tauParam N r) ^ d :=
          mul_le_of_le_one_right (pow_nonneg htau_nn d) (pow_le_one₀ htau_nn htau1)
    exact ((((Finset.sum_le_sum hshell).trans_eq (Finset.mul_sum _ _ _).symm).trans
      (mul_le_mul_of_nonneg_left (sum_Icc_geom_le_two_mul_sq (by positivity) hq_le (m + 1))
        (by positivity))).trans_eq (by ring)).trans
      (mul_le_mul_of_nonneg_left hpow_le (by positivity))
  linarith
/-- Previous-generation relative-scale and weighted geometric-sum estimates under `C^1([-1, 1])`
closeness to the identity, with constants depending only on `C₁` and `d` (never on `C_Q`). -/
theorem lemma_prev_estimates {s C₁ : ℝ} (hs0 : 0 < s) (hs1 : s < 1 / 2) (hC₁ : 0 < C₁)
    {d : ℕ} (hd : 2 ≤ d) :
    ∃ C_rel > 0, ∃ C_sum > 0,
      ∀ {C_Q : ℝ}, 0 < C_Q → ∃ N₀ : ℕ, 2 ≤ N₀ ∧
        ∀ {N : ℕ}, N₀ ≤ N → ∀ {r : ℝ}, 0 < r → (N : ℝ) * r ^ s = 1 →
          ∀ (n : ℕ) {a : ∀ k, (Fin k → Fin N) → ℝ} {Q : ∀ k, (Fin k → Fin N) → ℝ → ℝ},
            (∀ w : Fin 0 → Fin N, a 0 w = 1) → (∀ k ≤ n, ∀ w : Fin k → Fin N, 1 ≤ a k w) →
            (∀ k, k + 1 ≤ n → ∀ w : Fin (k + 1) → Fin N,
              a (k + 1) w ≤ C₁ * (N : ℝ) * Real.sin (chebAngle N (w (Fin.last k)))) →
            (∀ k < n, ∀ w : Fin k → Fin N, ContinuousOn (Q k w) (Set.Icc (-1 : ℝ) 1)) →
            (∀ k < n, ∀ w : Fin k → Fin N, DifferentiableOn ℝ (Q k w) (Set.Ioo (-1 : ℝ) 1)) →
            (∀ k < n, ∀ w : Fin k → Fin N, ∀ t ∈ Set.Ioo (-1 : ℝ) 1,
              |deriv (Q k w) t - 1| ≤ C_Q * tauParam N r) →
            (∀ k < n, ∀ w : Fin k → Fin N, ∑ j : Fin N, Q k w (chebNode N j) = 0) →
            (∀ p y : Fin n → Fin N, y ≠ p →
              (treeScale r a n p + treeScale r a n y) /
                |treePt r a Q n p - treePt r a Q n y| ≤ C_rel * tauParam N r) ∧
            (∀ a_exp ≤ d, ∀ p : Fin n → Fin N,
              ∑ y ∈ Finset.univ.erase p,
                (treeScale r a n p) ^ (d - a_exp) * (treeScale r a n y) ^ a_exp /
                  |treePt r a Q n p - treePt r a Q n y| ^ d ≤ C_sum * (tauParam N r) ^ d) := by
  have hcpos := chebGapConst_pos
  obtain ⟨C_sum, hCsum_pos, hsum_est⟩ := sum_treeScale_pow_div_abs_sub_pow_le hd hC₁
  refine ⟨8 * C₁ / chebGapConst, by positivity, C_sum, hCsum_pos, fun {C_Q} hCQ ↦ ?_⟩
  have hM_pos : 0 < max C₁ 1 := lt_of_lt_of_le hC₁ (le_max_left C₁ 1)
  set ε := min (min (1 / (2 * C_Q)) (chebGapConst / (48 * max C₁ 1))) 1
  obtain ⟨N₀, hN₀, htau_le⟩ :=
    exists_tauParam_le hs0 hs1 (lt_min (lt_min (by positivity) (by positivity)) one_pos : 0 < ε)
  refine ⟨N₀, hN₀, fun {N} hN {r} hr0 hr n {a Q} ha0 ha_lo ha_hi hQ_cont hQ_diff hQ_deriv
    hQ_bary ↦ ?_⟩
  have hN2 : 2 ≤ N := hN₀.trans hN; have hN1 : 1 ≤ N := by omega
  have htau := htau_le hN hr0 hr
  have hδ0 : 0 ≤ C_Q * tauParam N r := mul_nonneg hCQ.le (tauParam_nonneg N hr0.le)
  have hδ1 : C_Q * tauParam N r ≤ 1 / 2 := (mul_le_mul_of_nonneg_left
    (htau.trans ((min_le_left _ _).trans (min_le_left _ _))) hCQ.le).trans_eq
      (by field_simp [hCQ.ne'])
  have hsmall : 48 * max C₁ 1 * (N : ℝ) ^ 2 * r ≤ chebGapConst :=
    (show _ = (48 * max C₁ 1) * tauParam N r by rw [tauParam_def]; ring).trans_le
      ((mul_le_mul_of_nonneg_left (htau.trans ((min_le_left _ _).trans (min_le_right _ _)))
        (by positivity)).trans_eq (mul_div_cancel₀ _ (by positivity)))
  have hQ_bdd := fun k hk w (j : Fin N) ↦ abs_le_two_of_deriv_sub_one_le (hQ_cont k hk w)
    (hQ_diff k hk w) hδ0 (hQ_deriv k hk w) hδ1 hN1 (hQ_bary k hk w) (chebNode_mem_Icc j)
  have hQ_bilip := fun k hk w (j l : Fin N) ↦ bilip_of_deriv_sub_one_le (hQ_cont k hk w)
    (hQ_diff k hk w) hδ0 (hQ_deriv k hk w) hδ1 (chebNode_mem_Icc j) (chebNode_mem_Icc l)
  exact ⟨fun p y hy ↦ treeScale_add_div_abs_sub_le hN2 hs0 hs1 hC₁ hr0 hr ha0 ha_lo ha_hi
      hQ_bdd hQ_bilip hsmall hy,
    fun a_exp ha_exp p ↦ hsum_est hN2 hs0 hs1 hr0 hr (htau.trans (min_le_right _ _)) n
      ha0 ha_lo ha_hi hQ_bdd hQ_bilip hsmall a_exp ha_exp p⟩

end GeometricSumAndWrapper

/-! ### Shared Induction Helpers -/

section InductionHelpers

/-- Scale factor `a = exp ((N / (N - 1)) * (η - β_j - e))` cancelling profile and error. -/
noncomputable def scaleChoice (N : ℕ) (η : ℝ) (j : Fin N) (e : ℝ) : ℝ :=
  Real.exp (((N : ℝ) / ((N : ℝ) - 1)) * (η - chebProfile N j - e))
/-- Definitional formula for `scaleChoice`. -/
theorem scaleChoice_def (N : ℕ) (η : ℝ) (j : Fin N) (e : ℝ) :
    scaleChoice N η j e = Real.exp (((N : ℝ) / ((N : ℝ) - 1)) * (η - chebProfile N j - e)) := by
  rfl
/-- Lower bound `1 ≤ scaleChoice N η j e` whenever `2 ≤ N` and `|e| ≤ η`. -/
theorem one_le_scaleChoice {N : ℕ} (hN : 2 ≤ N) {η e : ℝ} (he : |e| ≤ η) (j : Fin N) :
    1 ≤ scaleChoice N η j e := by
  rw [scaleChoice_def]; have hN2 : (2 : ℝ) ≤ N := Nat.cast_le.mpr hN
  exact Real.one_le_exp (mul_nonneg (div_nonneg (by linarith) (by linarith))
    (by linarith [chebProfile_le_zero hN j, le_abs_self e]))
private lemma nat_le_two_pow_sub_one : ∀ {N : ℕ}, 2 ≤ N → N ≤ 2 ^ (N - 1)
  | 0, h | 1, h => by omega
  | 2, _ => by norm_num
  | k + 3, _ => by
    have := nat_le_two_pow_sub_one (N := k + 2) (by omega)
    rw [show k + 3 - 1 = (k + 2 - 1) + 1 by omega, pow_succ']; omega
/-- Upper bound `scaleChoice N η j e ≤ (2 * exp (4 * η)) * N * sin θ_j` for `2 ≤ N`, `|e| ≤ η`. -/
theorem scaleChoice_le {N : ℕ} (hN : 2 ≤ N) {η e : ℝ} (he : |e| ≤ η) (j : Fin N) :
    scaleChoice N η j e ≤ (2 * Real.exp (4 * η)) * (N : ℝ) * Real.sin (chebAngle N j) := by
  have hN1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1; have hN2 : (2 : ℝ) ≤ N := Nat.cast_le.mpr hN
  have hden : 0 < (N : ℝ) - 1 := by linarith
  set α := (N : ℝ) / ((N : ℝ) - 1); set s0 := Real.sin (chebAngle N ⟨0, by omega⟩)
  set sj := Real.sin (chebAngle N j); set R := sj / s0
  have hs0 : 0 < s0 := sin_chebAngle_pos hN1 ⟨0, by omega⟩
  have hsj : 0 < sj := sin_chebAngle_pos hN1 j; have hR : 0 < R := div_pos hsj hs0
  have hηe : α * (η - e) ≤ 4 * η := (mul_le_mul ((div_le_iff₀ hden).mpr (by linarith))
    (show η - e ≤ 2 * η by linarith [neg_abs_le e]) (by linarith [le_abs_self e])
    zero_le_two).trans_eq (by ring)
  have hR_Nsin : R ≤ (N : ℝ) * sj := (div_le_iff₀ hs0).mpr
    ((show sj = (N : ℝ) * sj * (N : ℝ)⁻¹ by field_simp [hNpos.ne']).trans_le
      (mul_le_mul_of_nonneg_left (sin_chebAngle_ge_inv hN1 ⟨0, by omega⟩) (by positivity)))
  have hR_pow : R ^ (((N : ℝ) - 1)⁻¹) ≤ 2 := by
    have hnat : (N : ℝ) ≤ ((2 ^ (N - 1) : ℕ) : ℝ) := Nat.cast_le.mpr (nat_le_two_pow_sub_one hN)
    rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast (2 : ℝ), Nat.cast_sub hN1,
      Nat.cast_one] at hnat
    exact (Real.rpow_le_rpow hR.le ((hR_Nsin.trans (mul_le_of_le_one_right hNpos.le
      (Real.sin_le_one _))).trans hnat) (inv_nonneg.mpr hden.le)).trans_eq
      (by rw [← Real.rpow_mul zero_le_two, mul_inv_cancel₀ hden.ne', Real.rpow_one])
  have hexp_β : Real.exp (α * (-chebProfile N j)) = R * R ^ (((N : ℝ) - 1)⁻¹) := by
    rw [show -chebProfile N j = Real.log R by
      rw [chebProfile_eq hN j, Real.log_div hs0.ne' hsj.ne', Real.log_div hsj.ne' hs0.ne']; ring,
      mul_comm, ← Real.rpow_def_of_pos hR, show α = 1 + ((N : ℝ) - 1)⁻¹ by
        dsimp only [α]; field_simp [hden.ne']; ring, Real.rpow_add hR, Real.rpow_one]
  exact ((show scaleChoice N η j e = Real.exp (α * (η - e)) * (R * R ^ (((N : ℝ) - 1)⁻¹)) by
      rw [← hexp_β, scaleChoice_def, ← Real.exp_add]; congr 1; ring).trans_le
    (mul_le_mul (Real.exp_le_exp.mpr hηe) (mul_le_mul hR_Nsin hR_pow
      (Real.rpow_nonneg hR.le _) (by positivity)) (by positivity) (Real.exp_pos _).le)).trans_eq
    (by ring)
/-- Exact algebraic cancellation identity for `scaleChoice`. -/
theorem scaleChoice_cancel {N : ℕ} (hN : 2 ≤ N) (η : ℝ) (j : Fin N) (e : ℝ) :
    (N : ℝ) * (chebProfile N j + e) + ((N : ℝ) - 1) * Real.log (scaleChoice N η j e) =
      (N : ℝ) * η := by
  have hden : (N : ℝ) - 1 ≠ 0 := by have : (2 : ℝ) ≤ N := Nat.cast_le.mpr hN; linarith
  rw [scaleChoice_def, Real.log_exp]; field_simp [hden]; ring
/-- Target constant sequence `c_n` for the generation-`n` discrete logarithmic potential. -/
noncomputable def potConstSeq (N : ℕ) (r η : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => chebInteractionMax N / (N : ℝ)
  | n + 2 => potConstSeq N r η (n + 1) + ((N : ℝ) ^ (n + 2))⁻¹ *
      (((N : ℝ) - 1) * ((n + 1 : ℕ) : ℝ) * Real.log r + chebInteractionMax N + (N : ℝ) * η)
/-- Generation-`0` value of `potConstSeq`. -/
@[simp] theorem potConstSeq_zero (N : ℕ) (r η : ℝ) : potConstSeq N r η 0 = 0 := by rfl
/-- Generation-`1` value of `potConstSeq`. -/
@[simp] theorem potConstSeq_one (N : ℕ) (r η : ℝ) :
    potConstSeq N r η 1 = chebInteractionMax N / (N : ℝ) := by rfl
/-- Recursive step `n + 2` for `potConstSeq`. -/
theorem potConstSeq_succ_succ (N : ℕ) (r η : ℝ) (n : ℕ) :
    potConstSeq N r η (n + 2) = potConstSeq N r η (n + 1) + ((N : ℝ) ^ (n + 2))⁻¹ *
      (((N : ℝ) - 1) * ((n + 1 : ℕ) : ℝ) * Real.log r + chebInteractionMax N + (N : ℝ) * η) := by
  rfl
private lemma nat_cast_le_three_halves_pow : ∀ n : ℕ, (n : ℝ) ≤ (3 / 2 : ℝ) ^ n
  | 0 | 1 | 2 => by norm_num
  | n + 3 => by
    have ih := nat_cast_le_three_halves_pow (n + 2); rw [pow_succ']; push_cast at ih ⊢; nlinarith
/-- For `2 ≤ N`, the constant sequence `potConstSeq N r η` converges to a finite limit. -/
theorem exists_tendsto_potConstSeq {N : ℕ} (hN : 2 ≤ N) (r η : ℝ) :
    ∃ c_inf : ℝ, Filter.Tendsto (potConstSeq N r η) Filter.atTop (nhds c_inf) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hinv_le : (N : ℝ)⁻¹ ≤ 1 / 2 :=
    (one_div (2 : ℝ)).symm ▸ inv_anti₀ two_pos (Nat.cast_le.mpr hN)
  let Δ : ℕ → ℝ := fun k ↦ potConstSeq N r η (k + 1) - potConstSeq N r η k
  have hpartial : ∀ n : ℕ, potConstSeq N r η n = ∑ k ∈ Finset.range n, Δ k :=
    Nat.rec (by simp) fun n ih ↦ by rw [Finset.sum_range_succ, ← ih]; dsimp only [Δ]; ring
  set A := |((N : ℝ) - 1) * Real.log r|; set B := |chebInteractionMax N + (N : ℝ) * η|
  have hgeom : Summable (fun n : ℕ ↦ (A + B) * (3 / 4 : ℝ) ^ (n + 1)) := by
    simpa only [pow_succ, mul_assoc] using ((summable_geometric_of_lt_one (by norm_num)
      (by norm_num : (3 / 4 : ℝ) < 1)).mul_right (3 / 4 : ℝ)).mul_left (A + B)
  have hsumm : Summable (fun n : ℕ ↦ Δ (n + 1)) := Summable.of_norm_bounded hgeom fun n ↦ by
    have hn1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
    rw [Real.norm_eq_abs, show Δ (n + 1) = ((N : ℝ)⁻¹) ^ (n + 2) *
        ((((N : ℝ) - 1) * Real.log r) * ((n + 1 : ℕ) : ℝ) + (chebInteractionMax N + (N : ℝ) * η))
        by dsimp only [Δ]; rw [potConstSeq_succ_succ, add_sub_cancel_left, inv_pow]; ring,
      abs_mul, abs_of_nonneg (pow_nonneg (inv_nonneg.mpr hNpos.le) _)]
    have hterm1 : ((N : ℝ)⁻¹) ^ (n + 2) * ((n + 1 : ℕ) : ℝ) ≤ (3 / 4 : ℝ) ^ (n + 1) :=
      ((show _ ≤ ((N : ℝ)⁻¹) ^ (n + 1) * 1 * (3 / 2 : ℝ) ^ (n + 1) by
        rw [pow_succ]
        exact mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
          (nat_cast_le_three_halves_pow _) (by positivity) (by positivity)).trans_eq
        (show _ = ((N : ℝ)⁻¹ * (3 / 2 : ℝ)) ^ (n + 1) by rw [mul_one, mul_pow])).trans
        (by gcongr; linarith)
    have habs : |((N : ℝ) - 1) * Real.log r * ((n + 1 : ℕ) : ℝ) +
        (chebInteractionMax N + (N : ℝ) * η)| ≤ (A + B) * ((n + 1 : ℕ) : ℝ) :=
      ((abs_add_le _ _).trans (add_le_add (by
        rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ))])
        (le_mul_of_one_le_right (abs_nonneg _) hn1))).trans_eq (by ring)
    exact ((mul_le_mul_of_nonneg_left habs (by positivity)).trans_eq (by ring)).trans
      (mul_le_mul_of_nonneg_left hterm1 (add_nonneg (abs_nonneg _) (abs_nonneg _)))
  exact ⟨∑' k, Δ k, by
    simpa only [← hpartial] using ((summable_nat_add_iff 1).mp hsumm).hasSum.tendsto_sum_nat⟩

end InductionHelpers
end Papers.arxiv_2610_15805
