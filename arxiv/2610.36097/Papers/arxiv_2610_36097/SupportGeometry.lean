module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jack J. Mayo, "Minimax-Optimal Small-Loss
   Bounds for Online Linear Optimisation on $\ell_p$ Balls", arXiv:2610.36097 (v1),
   https://arxiv.org/abs/2610.36097. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Papers.arxiv_2610_36097.Defs

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Analysis.Convex.Differentiability
import TauCeti.Analysis.Convex.EffectiveDomain
import TauCeti.Analysis.Convex.FenchelMoreau
import TauCeti.Analysis.Convex.Subdifferential

/-!
# Support Geometry, Bounded Regularisers, and Transverse Normalisation

Formalization of $\ell_p$-ball norm duality, protocol identities, `lem:bounded-regulariser`, and
`lem:support-curvature` part (a) from Jack J. Mayo, *Minimax-Optimal Small-Loss Bounds for Online
Linear Optimisation on $\ell_p$ Balls* (`arXiv:2610.36097v1`, `olo_paper_protocol.tex` and
`olo_paper_lp_proofs.tex:1-118`).
-/

public section

noncomputable section

open Filter Finset Set Topology
open scoped BigOperators ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2610_36097

/-! ### 1. Core `primalNorm`, `lpBall`, `supportFun`, `ftlSelect`, and Protocol Helpers -/

section NormAndBall

private lemma lpVecNorm_two_eq_norm {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    Convex.lpVecNorm 2 x.ofLp = ‖x‖ := by
  rw [Convex.lpVecNorm_apply, EuclideanSpace.norm_eq]
  have h : ∑ i : Fin d, |x.ofLp i| ^ (2 : ℝ) = ∑ i : Fin d, ‖x i‖ ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [Real.norm_eq_abs, ← Real.rpow_natCast |x.ofLp i| 2, Nat.cast_ofNat]
  rw [h, Real.sqrt_eq_rpow, one_div]

private lemma lpVecNorm_le_of_le {ι : Type*} [Fintype ι] {r s : ℝ} (hr : 0 < r) (hrs : r ≤ s)
    (v : ι → ℝ) : Convex.lpVecNorm s v ≤ Convex.lpVecNorm r v := by
  have hs : 0 < s := hr.trans_le hrs
  by_cases hv : v = 0
  · subst hv; simp [hr.ne', hs.ne']
  have hM : 0 < Convex.lpVecNorm r v := (Convex.lpVecNorm_pos_iff hr v).mpr hv
  have hsum : ∑ i : ι, |((Convex.lpVecNorm r v)⁻¹ • v) i| ^ s ≤ 1 := by
    calc ∑ i : ι, |((Convex.lpVecNorm r v)⁻¹ • v) i| ^ s
        ≤ ∑ i : ι, |((Convex.lpVecNorm r v)⁻¹ • v) i| ^ r := Finset.sum_le_sum fun i _ ↦ by
          have hle : |((Convex.lpVecNorm r v)⁻¹ • v) i| ≤ 1 := by
            simpa [Convex.lpVecNorm_smul hr, abs_of_pos (inv_pos.mpr hM),
              inv_mul_cancel₀ hM.ne'] using
              Convex.abs_le_lpVecNorm hr ((Convex.lpVecNorm r v)⁻¹ • v) i
          exact Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg _) hle hr.le hrs
      _ = Convex.lpVecNorm r ((Convex.lpVecNorm r v)⁻¹ • v) ^ r :=
          (Convex.lpVecNorm_rpow hr.ne' _).symm
      _ = 1 := by
          rw [Convex.lpVecNorm_smul hr, abs_of_pos (inv_pos.mpr hM), inv_mul_cancel₀ hM.ne',
            Real.one_rpow]
  have hnorm1 : Convex.lpVecNorm s ((Convex.lpVecNorm r v)⁻¹ • v) ≤ 1 := by
    rw [Convex.lpVecNorm_apply]
    exact Real.rpow_le_one (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) s) hsum
      (one_div_nonneg.mpr hs.le)
  rw [Convex.lpVecNorm_smul hs, abs_of_pos (inv_pos.mpr hM)] at hnorm1
  exact (inv_mul_le_one₀ hM).mp hnorm1

private lemma lpVecNorm_le_card_rpow_mul {ι : Type*} [Fintype ι] {a b : ℝ} (ha : 0 < a)
    (hab : a ≤ b) (v : ι → ℝ) :
    Convex.lpVecNorm a v ≤ (Fintype.card ι : ℝ) ^ (1 / a - 1 / b) * Convex.lpVecNorm b v := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  have hb : 0 < b := ha.trans hlt
  by_cases hcard : Fintype.card ι = 0
  · have he : IsEmpty ι := Fintype.card_eq_zero_iff.mp hcard
    have hsum0 : ∀ f : ι → ℝ, ∑ i : ι, f i = 0 := fun f ↦ Finset.sum_eq_zero fun i _ ↦ he.elim i
    rw [Convex.lpVecNorm_apply, Convex.lpVecNorm_apply, hsum0, hsum0, hcard, Nat.cast_zero,
      Real.zero_rpow (one_div_ne_zero ha.ne'), Real.zero_rpow (one_div_ne_zero hb.ne'), mul_zero]
  let q : ℝ := b / a
  have hq : 1 < q := (one_lt_div ha).2 hlt
  have hconj : q.HolderConjugate (q / (q - 1)) := by
    refine Real.holderConjugate_iff.2 ⟨hq, ?_⟩
    have hq0 : q ≠ 0 := (zero_lt_one.trans hq).ne'
    have hq1 : q - 1 ≠ 0 := sub_ne_zero.2 hq.ne'
    field_simp; ring
  have hholder := Convex.sum_mul_le_lpVecNorm_mul_lpVecNorm hconj (fun _ : ι ↦ (1 : ℝ))
    (fun i ↦ |v i| ^ a)
  have h1 : Convex.lpVecNorm (q / (q - 1)) (fun _ : ι ↦ (1 : ℝ)) =
      (Fintype.card ι : ℝ) ^ (a * (1 / a - 1 / b)) := by
    rw [Convex.lpVecNorm_apply]
    simp only [abs_one, Real.one_rpow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    congr 1; simp only [q]; field_simp [ha.ne', hb.ne']
  have h2 : Convex.lpVecNorm q (fun i ↦ |v i| ^ a) = Convex.lpVecNorm b v ^ a := by
    rw [Convex.lpVecNorm_apply, Convex.lpVecNorm_apply,
      ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) b),
      show (1 / b) * a = 1 / q by simp only [q]; field_simp [ha.ne', hb.ne']]
    refine congrArg (· ^ (1 / q)) (Finset.sum_congr rfl fun i _ ↦ ?_)
    rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) a), ← Real.rpow_mul (abs_nonneg _),
      show a * q = b by simp only [q]; field_simp [ha.ne']]
  have hpow : Convex.lpVecNorm a v ^ a ≤
      (Fintype.card ι : ℝ) ^ (a * (1 / a - 1 / b)) * Convex.lpVecNorm b v ^ a := by
    rw [Convex.lpVecNorm_rpow ha.ne' v]; simpa only [one_mul, h1, h2] using hholder
  have hrhs := Real.rpow_le_rpow (Real.rpow_nonneg (Convex.lpVecNorm_nonneg a v) a) hpow
    (one_div_nonneg.mpr ha.le)
  rw [← Real.rpow_mul (Convex.lpVecNorm_nonneg a v), mul_one_div_cancel ha.ne', Real.rpow_one,
    Real.mul_rpow (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      (Real.rpow_nonneg (Convex.lpVecNorm_nonneg b v) a),
    ← Real.rpow_mul (Nat.cast_nonneg _), ← Real.rpow_mul (Convex.lpVecNorm_nonneg b v),
    mul_one_div_cancel ha.ne', Real.rpow_one,
    show a * (1 / a - 1 / b) * (1 / a) = 1 / a - 1 / b by field_simp [ha.ne']] at hrhs
  exact hrhs

/-- Nonnegativity of `primalNorm`. -/
theorem primalNorm_nonneg {d : ℕ} (p : ℝ) (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ primalNorm p x := by
  rw [primalNorm_apply]; exact Convex.lpVecNorm_nonneg p x.ofLp

/-- `primalNorm p 0 = 0` for `p ≠ 0`. -/
@[simp]
theorem primalNorm_zero {d : ℕ} {p : ℝ} (hp : p ≠ 0) : primalNorm (d := d) p 0 = 0 := by
  rw [primalNorm_apply]; exact Convex.lpVecNorm_zero hp

/-- Definiteness of `primalNorm p` for `0 < p`. -/
theorem primalNorm_eq_zero_iff {d : ℕ} {p : ℝ} (hp : 0 < p) (x : EuclideanSpace ℝ (Fin d)) :
    primalNorm p x = 0 ↔ x = 0 := by
  rw [primalNorm_apply, Convex.lpVecNorm_eq_zero_iff hp]
  exact ⟨fun h ↦ WithLp.ofLp_injective 2 h, fun h ↦ congrArg WithLp.ofLp h⟩

/-- Evenness of `primalNorm`. -/
@[simp]
theorem primalNorm_neg {d : ℕ} (p : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    primalNorm p (-x) = primalNorm p x := by
  rw [primalNorm_apply, primalNorm_apply]; exact Convex.lpVecNorm_neg p x.ofLp

/-- Homogeneity of `primalNorm` for `0 < p`. -/
theorem primalNorm_smul {d : ℕ} {p : ℝ} (hp : 0 < p) (c : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    primalNorm p (c • x) = |c| * primalNorm p x := by
  rw [primalNorm_apply, primalNorm_apply]; exact Convex.lpVecNorm_smul hp c x.ofLp

/-- Triangle inequality for `primalNorm` when `1 ≤ p`. -/
theorem primalNorm_add_le {d : ℕ} {p : ℝ} (hp : 1 ≤ p) (x y : EuclideanSpace ℝ (Fin d)) :
    primalNorm p (x + y) ≤ primalNorm p x + primalNorm p y := by
  rw [primalNorm_apply, primalNorm_apply, primalNorm_apply]
  exact Convex.lpVecNorm_add_le hp x.ofLp y.ofLp

/-- Nonnegativity of `supportFun`. -/
theorem supportFun_nonneg {d : ℕ} (p : ℝ) (y : EuclideanSpace ℝ (Fin d)) : 0 ≤ supportFun p y := by
  rw [supportFun_apply]; exact Convex.lpVecNorm_nonneg (dualExp p) y.ofLp

/-- `supportFun p 0 = 0` for `1 < p`. -/
theorem supportFun_zero {d : ℕ} {p : ℝ} (hp : 1 < p) : supportFun (d := d) p 0 = 0 := by
  rw [supportFun_apply]; exact Convex.lpVecNorm_zero (dualExp_holderConjugate hp).symm.ne_zero

/-- Definiteness of `supportFun p` for `1 < p`. -/
theorem supportFun_eq_zero_iff {d : ℕ} {p : ℝ} (hp : 1 < p) (y : EuclideanSpace ℝ (Fin d)) :
    supportFun p y = 0 ↔ y = 0 := by
  rw [supportFun_apply, Convex.lpVecNorm_eq_zero_iff (dualExp_holderConjugate hp).symm.pos]
  exact ⟨fun h ↦ WithLp.ofLp_injective 2 h, fun h ↦ congrArg WithLp.ofLp h⟩

/-- Positivity of `supportFun p` for `1 < p`. -/
theorem supportFun_pos_iff {d : ℕ} {p : ℝ} (hp : 1 < p) (y : EuclideanSpace ℝ (Fin d)) :
    0 < supportFun p y ↔ y ≠ 0 := by
  rw [lt_iff_le_and_ne, and_iff_right (supportFun_nonneg p y), ne_comm]
  simp only [ne_eq, supportFun_eq_zero_iff hp y]

/-- Evenness of `supportFun`. -/
@[simp]
theorem supportFun_neg {d : ℕ} (p : ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    supportFun p (-y) = supportFun p y := by
  rw [supportFun_apply, supportFun_apply]; exact Convex.lpVecNorm_neg (dualExp p) y.ofLp

/-- Homogeneity of `supportFun` for `1 < p`. -/
theorem supportFun_smul {d : ℕ} {p : ℝ} (hp : 1 < p) (c : ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    supportFun p (c • y) = |c| * supportFun p y := by
  rw [supportFun_apply, supportFun_apply]
  exact Convex.lpVecNorm_smul (dualExp_holderConjugate hp).symm.pos c y.ofLp

/-- Triangle inequality for `supportFun` when `1 < p`. -/
theorem supportFun_add_le {d : ℕ} {p : ℝ} (hp : 1 < p) (y₁ y₂ : EuclideanSpace ℝ (Fin d)) :
    supportFun p (y₁ + y₂) ≤ supportFun p y₁ + supportFun p y₂ := by
  rw [supportFun_apply, supportFun_apply, supportFun_apply]
  exact Convex.lpVecNorm_add_le (dualExp_holderConjugate hp).symm.lt.le y₁.ofLp y₂.ofLp

/-- At `p = 2`, `supportFun 2 x = ‖x‖`. -/
theorem supportFun_two {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) : supportFun 2 x = ‖x‖ := by
  rw [supportFun_apply, dualExp_two, lpVecNorm_two_eq_norm]

/-- Hölder inequality `|⟪x, y⟫| ≤ ‖x‖_p * h(y)` for `1 < p`. -/
theorem abs_inner_le_primalNorm_mul_supportFun {d : ℕ} {p : ℝ} (hp : 1 < p)
    (x y : EuclideanSpace ℝ (Fin d)) : |⟪x, y⟫_ℝ| ≤ primalNorm p x * supportFun p y := by
  have hle : ∀ u : EuclideanSpace ℝ (Fin d),
      ⟪u, y⟫_ℝ ≤ primalNorm p u * supportFun p y := fun u ↦ by
    rw [show ⟪u, y⟫_ℝ = ∑ i : Fin d, u.ofLp i * y.ofLp i by simp [PiLp.inner_apply, mul_comm],
      primalNorm_apply, supportFun_apply]
    exact Convex.sum_mul_le_lpVecNorm_mul_lpVecNorm (dualExp_holderConjugate hp).symm u.ofLp y.ofLp
  have hneg := hle (-x)
  simp only [inner_neg_left, primalNorm_neg] at hneg
  exact abs_le.mpr ⟨by linarith, hle x⟩

/-- If `x ∈ lpBall d p`, then `⟪x, y⟫ ≤ supportFun p y` (for `1 < p`). -/
theorem inner_le_supportFun_of_mem_lpBall {d : ℕ} {p : ℝ} (hp : 1 < p)
    {x y : EuclideanSpace ℝ (Fin d)} (hx : x ∈ lpBall d p) : ⟪x, y⟫_ℝ ≤ supportFun p y :=
  ((abs_le.mp (abs_inner_le_primalNorm_mul_supportFun hp x y)).2).trans
    (mul_le_of_le_one_left (supportFun_nonneg p y) (mem_lpBall_iff.mp hx))

/-- Euclidean norm comparison `‖y‖_2 ≤ h(y)` for `2 ≤ p`. -/
theorem norm_le_supportFun {d : ℕ} {p : ℝ} (hp : 2 ≤ p) (y : EuclideanSpace ℝ (Fin d)) :
    ‖y‖ ≤ supportFun p y := by
  rw [← lpVecNorm_two_eq_norm, supportFun_apply]
  have h := one_lt_dualExp_le_two hp
  exact lpVecNorm_le_of_le (zero_lt_one.trans h.1) h.2 y.ofLp

/-- Euclidean norm comparison `‖x‖_p ≤ ‖x‖_2` for `2 ≤ p`. -/
theorem primalNorm_le_norm {d : ℕ} {p : ℝ} (hp : 2 ≤ p) (x : EuclideanSpace ℝ (Fin d)) :
    primalNorm p x ≤ ‖x‖ := by
  rw [← lpVecNorm_two_eq_norm, primalNorm_apply]
  exact lpVecNorm_le_of_le zero_lt_two hp x.ofLp

/-- Dimension comparison `h(y) ≤ d ^ (1 / 2 - 1 / p) * ‖y‖_2` for `2 ≤ p`. -/
theorem supportFun_le_dim_mul_norm {d : ℕ} {p : ℝ} (hp : 2 ≤ p) (y : EuclideanSpace ℝ (Fin d)) :
    supportFun p y ≤ (d : ℝ) ^ (1 / 2 - 1 / p) * ‖y‖ := by
  have h := one_lt_dualExp_le_two hp
  have hexp : 1 / dualExp p - 1 / 2 = 1 / 2 - 1 / p := by
    have hp0 : p ≠ 0 := by linarith
    have hp1 : p - 1 ≠ 0 := by linarith
    rw [dualExp_apply]; field_simp; ring
  rw [supportFun_apply, ← lpVecNorm_two_eq_norm, ← hexp]
  simpa using lpVecNorm_le_card_rpow_mul (zero_lt_one.trans h.1) h.2 y.ofLp

/-- Dimension comparison `‖x‖_2 ≤ d ^ (1 / 2 - 1 / p) * ‖x‖_p` for `2 ≤ p`. -/
theorem norm_le_dim_mul_primalNorm {d : ℕ} {p : ℝ} (hp : 2 ≤ p) (x : EuclideanSpace ℝ (Fin d)) :
    ‖x‖ ≤ (d : ℝ) ^ (1 / 2 - 1 / p) * primalNorm p x := by
  rw [← lpVecNorm_two_eq_norm, primalNorm_apply]
  simpa using lpVecNorm_le_card_rpow_mul zero_lt_two hp x.ofLp

/-- Dual characterization `h(y) = sup_{x ∈ B_p^d} ⟪x, y⟫` for `1 < p`. -/
theorem supportFun_eq_sSup_lpBall {d : ℕ} {p : ℝ} (hp : 1 < p) (y : EuclideanSpace ℝ (Fin d)) :
    supportFun p y = sSup ((fun x ↦ ⟪x, y⟫_ℝ) '' lpBall d p) := by
  have hdual := Convex.lpVecNorm_eq_dual (dualExp_holderConjugate hp).symm y.ofLp
  have him : (fun x ↦ ⟪x, y⟫_ℝ) '' lpBall d p =
      (fun w : Fin d → ℝ ↦ ∑ i : Fin d, w i * y.ofLp i) '' {w | Convex.lpVecNorm p w ≤ 1} := by
    ext t; constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨x.ofLp, ?_, by simp [PiLp.inner_apply, mul_comm]⟩
      simpa only [Set.mem_ofPred_eq, ← primalNorm_apply, ← mem_lpBall_iff] using hx
    · rintro ⟨w, hw, rfl⟩
      exact ⟨WithLp.toLp 2 w, mem_lpBall_iff.mpr (by rw [primalNorm_apply]; exact hw),
        by simp [PiLp.inner_apply, mul_comm]⟩
  rw [← him, ← supportFun_apply] at hdual
  exact hdual.csSup_eq.symm

private lemma continuous_primalNorm {d : ℕ} {p : ℝ} (hp : 0 < p) :
    Continuous (primalNorm (d := d) p) := by
  rw [primalNorm_def]; simp only [Convex.lpVecNorm_def]
  refine Continuous.rpow_const ?_ (fun _ ↦ Or.inr (by positivity))
  have hsum : ∀ s : Finset (Fin d),
      Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ ∑ i ∈ s, |x.ofLp i| ^ p) := by
    intro s
    refine Finset.induction_on s continuous_const fun i s hi hs ↦ ?_
    simp_rw [Finset.sum_insert hi]
    have hterm : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ |x.ofLp i| ^ p) :=
      (continuous_abs.comp ((continuous_apply i).comp (PiLp.continuous_ofLp 2 _))).rpow_const
        fun _ ↦ Or.inr hp.le
    exact continuous_add.comp (hterm.prodMk hs)
  exact hsum Finset.univ

/-- `lpBall d p` is closed for `0 < p`. -/
theorem isClosed_lpBall {d : ℕ} {p : ℝ} (hp : 0 < p) : IsClosed (lpBall d p) := by
  have hpre : lpBall d p = primalNorm p ⁻¹' Set.Iic 1 := by ext x; simp [mem_lpBall_iff]
  rw [hpre]; exact isClosed_Iic.preimage (continuous_primalNorm hp)

/-- `lpBall d p` is compact for `0 < p`. -/
theorem isCompact_lpBall {d : ℕ} {p : ℝ} (hp : 0 < p) : IsCompact (lpBall d p) := by
  refine Metric.isCompact_of_isClosed_isBounded (isClosed_lpBall hp)
    (isBounded_iff_forall_norm_le.mpr ⟨Real.sqrt d, fun x hx ↦ ?_⟩)
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt ?_
  calc ∑ i : Fin d, ‖x.ofLp i‖ ^ 2 ≤ ∑ _i : Fin d, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ ?_
    _ = d := by simp
  have hi : |x.ofLp i| ≤ 1 :=
    (Convex.abs_le_lpVecNorm hp x.ofLp i).trans
      (by rw [← primalNorm_apply]; exact mem_lpBall_iff.mp hx)
  rw [Real.norm_eq_abs]; nlinarith [abs_nonneg (x.ofLp i)]

/-- `lpBall d p` is convex for `1 ≤ p`. -/
theorem convex_lpBall {d : ℕ} {p : ℝ} (hp : 1 ≤ p) : Convex ℝ (lpBall d p) := by
  intro x hx y hy a b ha hb hab; rw [mem_lpBall_iff] at hx hy ⊢
  calc primalNorm p (a • x + b • y) ≤ primalNorm p (a • x) + primalNorm p (b • y) :=
        primalNorm_add_le hp _ _
    _ = a * primalNorm p x + b * primalNorm p y := by
        rw [primalNorm_smul (zero_lt_one.trans_le hp), primalNorm_smul (zero_lt_one.trans_le hp),
          abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ a * 1 + b * 1 := add_le_add (mul_le_mul_of_nonneg_left hx ha)
        (mul_le_mul_of_nonneg_left hy hb)
    _ = 1 := by linarith

/-- `0 ∈ lpBall d p` for `p ≠ 0`. -/
theorem zero_mem_lpBall {d : ℕ} {p : ℝ} (hp : p ≠ 0) :
    (0 : EuclideanSpace ℝ (Fin d)) ∈ lpBall d p := by simp [mem_lpBall_iff, primalNorm_zero hp]

/-- Interior characterization `x ∈ interior (lpBall d p) ↔ primalNorm p x < 1` for `0 < p`. -/
theorem mem_interior_lpBall_iff {d : ℕ} {p : ℝ} (hp : 0 < p) {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ interior (lpBall d p) ↔ primalNorm p x < 1 := by
  constructor
  · intro hx
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
    refine lt_of_le_of_ne (mem_lpBall_iff.mp (interior_subset hx)) fun heq ↦ ?_
    have hx0 : x ≠ 0 := fun h ↦ by rw [h, primalNorm_zero hp.ne'] at heq; norm_num at heq
    have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    set t : ℝ := ε / (2 * ‖x‖)
    have ht : 0 < t := by positivity
    have hmem : (1 + t) • x ∈ Metric.ball x ε := by
      rw [Metric.mem_ball, dist_eq_norm, show (1 + t) • x - x = t • x by module, norm_smul,
        Real.norm_of_nonneg ht.le, show t * ‖x‖ = ε / 2 by simp [t]; field_simp]
      exact half_lt_self hε
    have hpz := mem_lpBall_iff.mp (hball hmem)
    rw [primalNorm_smul hp, abs_of_pos (by linarith), heq, mul_one] at hpz
    linarith
  · intro hx
    exact mem_interior_iff_mem_nhds.mpr
      (Filter.mem_of_superset ((isOpen_Iio.preimage (continuous_primalNorm hp)).mem_nhds hx)
        fun _ hz ↦ mem_lpBall_iff.mpr hz.le)

end NormAndBall

section SelectionAndProtocol

private lemma real_sign_pos_mul {c x : ℝ} (hc : 0 < c) : Real.sign (c * x) = Real.sign x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [Real.sign_of_neg hx, Real.sign_of_neg (mul_neg_of_pos_of_neg hc hx)]
  · simp
  · rw [Real.sign_of_pos hx, Real.sign_of_pos (mul_pos hc hx)]

/-- `ftlSelect p 0 = 0`. -/
@[simp]
theorem ftlSelect_zero {d : ℕ} (p : ℝ) : ftlSelect (d := d) p 0 = 0 := by
  ext i; simp [ftlSelect_apply]

/-- Norming identity `⟪ftlSelect p y, y⟫ = supportFun p y` for `1 < p`. -/
theorem inner_ftlSelect_self {d : ℕ} {p : ℝ} (hp : 1 < p) (y : EuclideanSpace ℝ (Fin d)) :
    ⟪ftlSelect p y, y⟫_ℝ = supportFun p y := by
  simp only [ftlSelect_apply, supportFun_apply, PiLp.inner_apply, RCLike.inner_apply,
    conj_trivial]
  simpa only [mul_comm] using
    Convex.inner_lpVecNormGrad_self (dualExp_holderConjugate hp).symm.pos y.ofLp

/-- Unit primal norm `primalNorm p (ftlSelect p y) = 1` for `y ≠ 0` and `1 < p`. -/
theorem primalNorm_ftlSelect_eq_one {d : ℕ} {p : ℝ} (hp : 1 < p)
    {y : EuclideanSpace ℝ (Fin d)} (hy : y ≠ 0) : primalNorm p (ftlSelect p y) = 1 := by
  rw [primalNorm_apply, ftlSelect_apply, WithLp.ofLp_toLp]
  exact Convex.lpVecNorm_lpVecNormGrad_eq_one (dualExp_holderConjugate hp).symm
    (fun h ↦ hy (WithLp.ofLp_injective 2 h))

/-- `ftlSelect p y ∈ lpBall d p` for `1 < p`. -/
theorem ftlSelect_mem_lpBall {d : ℕ} {p : ℝ} (hp : 1 < p) (y : EuclideanSpace ℝ (Fin d)) :
    ftlSelect p y ∈ lpBall d p := by
  by_cases hy : y = 0
  · subst hy; rw [ftlSelect_zero]; exact zero_mem_lpBall (zero_lt_one.trans hp).ne'
  · rw [mem_lpBall_iff, primalNorm_ftlSelect_eq_one hp hy]

/-- Positive scale invariance `ftlSelect p (c • y) = ftlSelect p y` for `c > 0` and `1 < p`. -/
theorem ftlSelect_smul_pos {d : ℕ} {p : ℝ} (hp : 1 < p) {c : ℝ} (hc : 0 < c)
    (y : EuclideanSpace ℝ (Fin d)) : ftlSelect p (c • y) = ftlSelect p y := by
  have hr : 0 < dualExp p := (dualExp_holderConjugate hp).symm.pos
  ext i
  simp only [ftlSelect_apply, WithLp.ofLp_toLp, Convex.lpVecNormGrad_apply, WithLp.ofLp_smul,
    Pi.smul_apply, smul_eq_mul]
  rw [Convex.lpVecNorm_smul hr c y.ofLp, abs_of_pos hc,
    Real.mul_rpow hc.le (Convex.lpVecNorm_nonneg _ _), Convex.lpPowerDeriv_eq_sign_mul,
    Convex.lpPowerDeriv_eq_sign_mul, real_sign_pos_mul hc, abs_mul, abs_of_pos hc,
    Real.mul_rpow hc.le (abs_nonneg _), mul_left_comm]
  exact mul_div_mul_left _ _ (Real.rpow_pos_of_pos hc _).ne'

/-- Oddness `ftlSelect p (-y) = -ftlSelect p y`. -/
@[simp]
theorem ftlSelect_neg {d : ℕ} (p : ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    ftlSelect p (-y) = -ftlSelect p y := by
  ext i
  simp only [ftlSelect_apply, WithLp.ofLp_toLp, WithLp.ofLp_neg, Pi.neg_apply,
    Convex.lpVecNormGrad_apply, Convex.lpPowerDeriv_neg, Convex.lpVecNorm_neg, neg_div]

/-- Nonnegativity of `supportBregman` for `1 < p`. -/
theorem supportBregman_nonneg {d : ℕ} {p : ℝ} (hp : 1 < p) (a b : EuclideanSpace ℝ (Fin d)) :
    0 ≤ supportBregman p a b := by
  rw [supportBregman_apply, sub_nonneg]
  exact inner_le_supportFun_of_mem_lpBall hp (ftlSelect_mem_lpBall hp b)

/-- Standard Bregman form `supportBregman p a b = h(a) - h(b) - ⟪f(b), a - b⟫` for `1 < p`. -/
theorem supportBregman_eq_sub {d : ℕ} {p : ℝ} (hp : 1 < p) (a b : EuclideanSpace ℝ (Fin d)) :
    supportBregman p a b = supportFun p a - supportFun p b - ⟪ftlSelect p b, a - b⟫_ℝ := by
  rw [supportBregman_apply, inner_sub_right, inner_ftlSelect_self hp b]; ring

/-- Nonnegativity of `shiftedLoss` for `x ∈ lpBall d p` and `1 < p`. -/
theorem shiftedLoss_nonneg {d : ℕ} {p : ℝ} (hp : 1 < p) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ lpBall d p) (θ : EuclideanSpace ℝ (Fin d)) : 0 ≤ shiftedLoss p x θ := by
  rw [shiftedLoss_apply]
  have h := inner_le_supportFun_of_mem_lpBall hp (y := -θ) hx
  rw [inner_neg_right, supportFun_neg] at h; linarith

/-- Upper bound `shiftedLoss p x θ ≤ 2 * supportFun p θ` for `x ∈ lpBall d p` and `1 < p`. -/
theorem shiftedLoss_le_two_mul_supportFun {d : ℕ} {p : ℝ} (hp : 1 < p)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ lpBall d p) (θ : EuclideanSpace ℝ (Fin d)) :
    shiftedLoss p x θ ≤ 2 * supportFun p θ := by
  rw [shiftedLoss_apply]; linarith [inner_le_supportFun_of_mem_lpBall hp (y := θ) hx]

/-- Nonnegativity of `slack` for `1 < p`. -/
theorem slack_nonneg {d : ℕ} {p : ℝ} (hp : 1 < p) (θ : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    0 ≤ slack p θ t := by
  rw [slack_apply, sub_nonneg, cumLossNorm_apply, negCumLoss_apply, supportFun_neg]
  induction t with
  | zero => simp [supportFun_zero hp]
  | succ k ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    exact (supportFun_add_le hp _ _).trans (by gcongr)

/-- Monotonicity of `slack` in the horizon for `1 < p`. -/
theorem slack_mono {d : ℕ} {p : ℝ} (hp : 1 < p) (θ : ℕ → EuclideanSpace ℝ (Fin d)) :
    Monotone (slack p θ) := by
  refine monotone_nat_of_le_succ fun k ↦ ?_
  rw [slack_apply, slack_apply, cumLossNorm_succ, negCumLoss_succ]
  have htri : supportFun p (negCumLoss θ k - θ k) ≤
      supportFun p (negCumLoss θ k) + supportFun p (θ k) := by
    simpa [sub_eq_add_neg, supportFun_neg] using supportFun_add_le hp (negCumLoss θ k) (-θ k)
  linarith

/-- At horizon `0`, `ftlRegret p θ 0 = 0` for `1 < p`. -/
theorem ftlRegret_zero {d : ℕ} {p : ℝ} (hp : 1 < p) (θ : ℕ → EuclideanSpace ℝ (Fin d)) :
    ftlRegret p θ 0 = 0 := by simp [ftlRegret_apply, regret_apply, supportFun_zero hp]

/-- Increment identity `ftlRegret p θ (t + 1) - ftlRegret p θ t = D_h(Y_{t+1}, Y_t)`. -/
theorem ftlRegret_succ {d : ℕ} {p : ℝ} (hp : 1 < p) (θ : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    ftlRegret p θ (t + 1) - ftlRegret p θ t =
      supportBregman p (negCumLoss θ (t + 1)) (negCumLoss θ t) := by
  rw [ftlRegret_apply, ftlRegret_apply, regret_apply, regret_apply, Finset.sum_range_succ,
    ftlSeq_apply, supportBregman_apply]
  have hinner : ⟪ftlSelect p (negCumLoss θ t), θ t⟫_ℝ =
      supportFun p (negCumLoss θ t) -
        ⟪ftlSelect p (negCumLoss θ t), negCumLoss θ (t + 1)⟫_ℝ := by
    rw [negCumLoss_succ, inner_sub_right, inner_ftlSelect_self hp]; ring
  linarith

/-- Nonnegativity of `ftlRegret` for `1 < p`. -/
theorem ftlRegret_nonneg {d : ℕ} {p : ℝ} (hp : 1 < p) (θ : ℕ → EuclideanSpace ℝ (Fin d)) (T : ℕ) :
    0 ≤ ftlRegret p θ T := by
  induction T with
  | zero => rw [ftlRegret_zero hp]
  | succ k ih =>
    have hb := supportBregman_nonneg hp (negCumLoss θ (k + 1)) (negCumLoss θ k)
    linarith [ftlRegret_succ hp θ k]

/-- A constant feasible action `u ∈ lpBall d p` has nonnegative regret. -/
theorem regret_nonneg_of_mem {d : ℕ} {p : ℝ} (hp : 1 < p) {u : EuclideanSpace ℝ (Fin d)}
    (hu : u ∈ lpBall d p) (θ : ℕ → EuclideanSpace ℝ (Fin d)) (T : ℕ) :
    0 ≤ regret p (fun _ ↦ u) θ T := by
  rw [regret_apply, show ∑ t ∈ Finset.range T, ⟪u, θ t⟫_ℝ = -⟪u, negCumLoss θ T⟫_ℝ by
    rw [negCumLoss_apply, inner_neg_right, neg_neg, inner_sum]]
  linarith [inner_le_supportFun_of_mem_lpBall hp (y := negCumLoss θ T) hu]

/-- Comparator regret is bounded by `regret` for any `u ∈ lpBall d p`. -/
theorem regretVs_le_regret_of_mem {d : ℕ} {p : ℝ} (hp : 1 < p)
    (x : ℕ → EuclideanSpace ℝ (Fin d)) {u : EuclideanSpace ℝ (Fin d)} (hu : u ∈ lpBall d p)
    (θ : ℕ → EuclideanSpace ℝ (Fin d)) (T : ℕ) : regretVs x u θ T ≤ regret p x θ T := by
  have hdecomp : regretVs x u θ T =
      (∑ t ∈ Finset.range T, ⟪x t, θ t⟫_ℝ) + ⟪u, negCumLoss θ T⟫_ℝ := by
    rw [regretVs_apply]
    simp only [inner_sub_left, Finset.sum_sub_distrib, negCumLoss_apply, inner_neg_right,
      inner_sum]
    rw [sub_eq_add_neg]
  rw [hdecomp, regret_apply]
  linarith [inner_le_supportFun_of_mem_lpBall hp (y := negCumLoss θ T) hu]

/-- Worst-case comparator characterization `regret p x θ T = sup_{u ∈ B_p^d} regretVs x u θ T`. -/
theorem regret_eq_sSup_lpBall {d : ℕ} {p : ℝ} (hp : 1 < p)
    (x θ : ℕ → EuclideanSpace ℝ (Fin d)) (T : ℕ) :
    regret p x θ T = sSup ((fun u ↦ regretVs x u θ T) '' lpBall d p) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
  have hne : ((fun u ↦ regretVs x u θ T) '' lpBall d p).Nonempty :=
    ⟨regretVs x 0 θ T, 0, zero_mem_lpBall hp0, rfl⟩
  have hbdd : BddAbove ((fun u ↦ regretVs x u θ T) '' lpBall d p) :=
    ⟨regret p x θ T, by rintro _ ⟨u, hu, rfl⟩; exact regretVs_le_regret_of_mem hp x hu θ T⟩
  refine le_antisymm ?_ (csSup_le hne fun _ ⟨u, hu, h⟩ ↦ h ▸ regretVs_le_regret_of_mem hp x hu θ T)
  have hsub : regret p x θ T - ∑ t ∈ Finset.range T, ⟪x t, θ t⟫_ℝ ≤
      sSup ((fun u ↦ regretVs x u θ T) '' lpBall d p) - ∑ t ∈ Finset.range T, ⟪x t, θ t⟫_ℝ := by
    rw [regret_apply, add_sub_cancel_left, supportFun_eq_sSup_lpBall hp]
    refine csSup_le ⟨⟪0, negCumLoss θ T⟫_ℝ, 0, zero_mem_lpBall hp0, rfl⟩ ?_
    rintro _ ⟨u, hu, rfl⟩
    have hle := le_csSup hbdd ⟨u, hu, rfl⟩
    have hdec : regretVs x u θ T =
        (∑ t ∈ Finset.range T, ⟪x t, θ t⟫_ℝ) + ⟪u, negCumLoss θ T⟫_ℝ := by
      rw [regretVs_apply]
      simp only [inner_sub_left, Finset.sum_sub_distrib, negCumLoss_apply, inner_neg_right,
        inner_sum]
      rw [sub_eq_add_neg]
    linarith
  linarith

/-- Excess regret over FTL: `regret p x θ T - ftlRegret p θ T = ∑ t < T, ⟪x t - f(Y_t), θ_t⟫`. -/
theorem regret_sub_ftlRegret {d : ℕ} (p : ℝ) (x θ : ℕ → EuclideanSpace ℝ (Fin d)) (T : ℕ) :
    regret p x θ T - ftlRegret p θ T = ∑ t ∈ Finset.range T, ⟪x t - ftlSeq p θ t, θ t⟫_ℝ := by
  simp only [ftlRegret_apply, regret_apply, inner_sub_left, Finset.sum_sub_distrib]; ring

end SelectionAndProtocol

/-! ### 2. Bounded Regularisers (`lem:bounded-regulariser`) -/

section BoundedRegulariser

/-- Lemma `lem:bounded-regulariser`: for any bounded regulariser `F` on a compact set `K`
containing `0` with cap `C` and any `β > 0`, `Φ_β = (β F)^*` satisfies `∇Φ_β(y) ∈ K`,
`Φ_β(0) = 0`, and `0 ≤ sup_{x ∈ K} ⟪x, y⟫ - Φ_β(y) ≤ C * β`. -/
theorem boundedRegulariser_spec {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    (hKc : IsCompact K) (hK0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ K) {C : ℝ}
    {F : EuclideanSpace ℝ (Fin d) → EReal} (hF : IsBoundedRegulariser K C F)
    {β : ℝ} (hβ : 0 < β) (y : EuclideanSpace ℝ (Fin d)) :
    gradient (potential F β) y ∈ K ∧ potential F β 0 = 0 ∧
      0 ≤ sSup ((fun x ↦ ⟪x, y⟫_ℝ) '' K) - potential F β y ∧
      sSup ((fun x ↦ ⟪x, y⟫_ℝ) '' K) - potential F β y ≤ C * β := by
  obtain ⟨hF0, hFgamma, hFdom, hFz, hFcap, hFdiff⟩ := (isBoundedRegulariser_def K C F).mp hF
  let g : EuclideanSpace ℝ (Fin d) → EReal := fun x ↦ (β : EReal) * F x
  have hKcl : IsClosed K := hKc.isClosed
  have hKconv : Convex ℝ K := by
    have hdom : K = {x | F x ≠ ⊤} := by ext x; exact (hFdom x).symm
    exact hdom ▸ TauCeti.convex_setOf_ne_top hFgamma.2.1
  have hg_nonneg : ∀ x, (0 : EReal) ≤ g x := fun x ↦
    mul_nonneg (EReal.coe_nonneg.mpr hβ.le) (hF0 x)
  have hg_zero : g 0 = 0 := by simp [g, hFz]
  have hg_top : ∀ x ∉ K, g x = ⊤ := fun x hx ↦ by
    have hFx : F x = ⊤ := by_contra fun h ↦ hx ((hFdom x).mp h)
    simp only [g, hFx]; exact EReal.coe_mul_top_of_pos hβ
  have hsup_bdd : ∀ z : EuclideanSpace ℝ (Fin d), BddAbove ((fun x ↦ ⟪x, z⟫_ℝ) '' K) := fun z ↦
    (hKc.image (continuous_id.inner continuous_const)).bddAbove
  have hconj_ne_bot : ∀ z, TauCeti.fenchelConjugate (innerₗ _) g z ≠ ⊥ := fun z ↦
    TauCeti.fenchelConjugate_ne_bot (innerₗ _) (x := 0) (by simp [hg_zero]) z
  have hle_sub : ∀ (x z : EuclideanSpace ℝ (Fin d)),
      (⟪x, z⟫_ℝ : EReal) - g x ≤ (⟪x, z⟫_ℝ : EReal) := by
    intro x z
    by_cases htop : g x = ⊤
    · rw [htop, EReal.sub_top]; exact bot_le
    · have hbot : g x ≠ ⊥ := fun h ↦ by have := hg_nonneg x; simp [h] at this
      have h0 : 0 ≤ (g x).toReal := EReal.toReal_nonneg (hg_nonneg x)
      rw [← EReal.coe_toReal htop hbot, ← EReal.coe_sub, EReal.coe_le_coe_iff]
      linarith
  have hconj_le_sSup : ∀ z, TauCeti.fenchelConjugate (innerₗ _) g z ≤
      ((sSup ((fun x ↦ ⟪x, z⟫_ℝ) '' K) : ℝ) : EReal) := fun z ↦
    TauCeti.fenchelConjugate_le (innerₗ _) fun x ↦ by
      by_cases hx : x ∈ K
      · refine (hle_sub x z).trans ?_
        rw [EReal.coe_le_coe_iff]
        exact le_csSup (hsup_bdd z) ⟨x, hx, rfl⟩
      · rw [hg_top x hx, EReal.sub_top]; exact bot_le
  have hconj_ne_top : ∀ z, TauCeti.fenchelConjugate (innerₗ _) g z ≠ ⊤ := fun z ↦
    ne_top_of_le_ne_top (EReal.coe_ne_top _) (hconj_le_sSup z)
  have hgrad : gradient (potential F β) y ∈ K := by
    have hdiff' : DifferentiableAt ℝ (fun x' ↦
        (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin d))) g x').toReal) y := by
      dsimp only [g]; rw [← potential_def]; exact hFdiff β hβ y
    have hmem := TauCeti.gradient_toReal_mem_subdifferential
      (TauCeti.convex_epigraph_fenchelConjugate (innerₗ _) g) hconj_ne_bot (hconj_ne_top y)
      hdiff'
    dsimp only [g] at hmem
    rw [← potential_def] at hmem
    exact TauCeti.subdifferential_fenchelConjugate_subset_of_eq_top hKconv hKcl hg_top y hmem
  have hpot0 : potential F β 0 = 0 := by
    have hle0 := TauCeti.fenchelConjugate_le (innerₗ _) (f := g) (y := 0) (a := 0) fun x ↦ by
      simp only [innerₗ_apply_apply, inner_zero_right, EReal.coe_zero, zero_sub, EReal.neg_le_zero]
      exact hg_nonneg x
    have hge0 : (0 : EReal) ≤ TauCeti.fenchelConjugate (innerₗ _) g 0 := by
      simpa [hg_zero] using TauCeti.sub_le_fenchelConjugate (innerₗ _) g 0 0
    have h0 : TauCeti.fenchelConjugate (innerₗ _) g 0 = 0 := le_antisymm hle0 hge0
    rw [potential_apply, h0, EReal.toReal_zero]
  have hlow : 0 ≤ sSup ((fun x ↦ ⟪x, y⟫_ℝ) '' K) - potential F β y := by
    have hle := EReal.toReal_le_toReal (hconj_le_sSup y) (hconj_ne_bot y) (EReal.coe_ne_top _)
    rw [EReal.toReal_coe, ← potential_apply] at hle; exact sub_nonneg.mpr hle
  have hupp : sSup ((fun x ↦ ⟪x, y⟫_ℝ) '' K) - potential F β y ≤ C * β := by
    refine sub_le_iff_le_add'.mpr (csSup_le ⟨⟪0, y⟫_ℝ, 0, hK0, rfl⟩ ?_)
    rintro _ ⟨x, hx, rfl⟩
    have hFx_top : F x ≠ ⊤ := (hFdom x).mpr hx
    have hFx_bot : F x ≠ ⊥ := fun h ↦ by have := hF0 x; simp [h] at this
    have hFx_le : (F x).toReal ≤ C := by
      simpa using EReal.toReal_le_toReal (hFcap x hx) hFx_bot (EReal.coe_ne_top _)
    have hgx_top : g x ≠ ⊤ := by
      simp only [g]; rw [← EReal.coe_toReal hFx_top hFx_bot, ← EReal.coe_mul]
      exact EReal.coe_ne_top _
    have hfy := TauCeti.le_toReal_add_toReal_fenchelConjugate (innerₗ _) (f := g) (x := x) (y := y)
      hgx_top (hconj_ne_top y)
    have hg_real : (g x).toReal = β * (F x).toReal := by
      calc (g x).toReal = ((β : EReal) * ((F x).toReal : EReal)).toReal := by
            simp [g, EReal.coe_toReal hFx_top hFx_bot]
        _ = β * (F x).toReal := by rw [← EReal.coe_mul, EReal.toReal_coe]
    rw [innerₗ_apply_apply, hg_real, ← potential_apply] at hfy
    nlinarith [mul_le_mul_of_nonneg_left hFx_le hβ.le]
  exact ⟨hgrad, hpot0, hlow, hupp⟩

/-- Specialization of `boundedRegulariser_spec` to `K = lpBall d p` (`1 < p`). -/
theorem boundedRegulariser_lpBall_spec {d : ℕ} {p : ℝ} (hp : 1 < p) {C : ℝ}
    {F : EuclideanSpace ℝ (Fin d) → EReal} (hF : IsBoundedRegulariser (lpBall d p) C F)
    {β : ℝ} (hβ : 0 < β) (y : EuclideanSpace ℝ (Fin d)) :
    gradient (potential F β) y ∈ lpBall d p ∧ potential F β 0 = 0 ∧
      0 ≤ supportFun p y - potential F β y ∧ supportFun p y - potential F β y ≤ C * β := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  simpa only [← supportFun_eq_sSup_lpBall hp y] using
    boundedRegulariser_spec (isCompact_lpBall hp0) (zero_mem_lpBall hp0.ne') hF hβ y

end BoundedRegulariser

/-! ### 3. Transverse Geometry (`lem:support-curvature` part (a)) -/

section SupportCurvaturePartA

/-- `transverseProj p a a = 0` for `a ≠ 0` and `1 < p`. -/
theorem transverseProj_self {d : ℕ} {p : ℝ} (hp : 1 < p) {a : EuclideanSpace ℝ (Fin d)}
    (ha : a ≠ 0) : transverseProj p a a = 0 := by
  have hpos : 0 < supportFun p a := (supportFun_pos_iff hp a).mpr ha
  rw [transverseProj_apply, inner_ftlSelect_self hp a, div_self hpos.ne', one_smul, sub_self]

/-- `⟪ftlSelect p a, transverseProj p a z⟫ = 0` for `a ≠ 0` and `1 < p`. -/
theorem inner_ftlSelect_transverseProj {d : ℕ} {p : ℝ} (hp : 1 < p)
    {a : EuclideanSpace ℝ (Fin d)} (ha : a ≠ 0) (z : EuclideanSpace ℝ (Fin d)) :
    ⟪ftlSelect p a, transverseProj p a z⟫_ℝ = 0 := by
  have hpos : 0 < supportFun p a := (supportFun_pos_iff hp a).mpr ha
  rw [transverseProj_apply, inner_sub_right, inner_smul_right, inner_ftlSelect_self hp a,
    div_mul_cancel₀ _ hpos.ne', sub_self]

/-- `transverseProj p a` fixes vectors orthogonal to `ftlSelect p a`. -/
theorem transverseProj_fixed_of_inner_eq_zero {d : ℕ} (p : ℝ)
    {a z : EuclideanSpace ℝ (Fin d)} (hz : ⟪ftlSelect p a, z⟫_ℝ = 0) :
    transverseProj p a z = z := by simp [transverseProj_apply, hz]

/-- Stability bound `h(Π_a z) ≤ 2 * h(z)` for `1 < p`. -/
theorem supportFun_transverseProj_le {d : ℕ} {p : ℝ} (hp : 1 < p)
    (a z : EuclideanSpace ℝ (Fin d)) :
    supportFun p (transverseProj p a z) ≤ 2 * supportFun p z := by
  by_cases ha : a = 0
  · subst ha; simp [transverseProj_apply]; linarith [supportFun_nonneg p z]
  have hpos : 0 < supportFun p a := (supportFun_pos_iff hp a).mpr ha
  rw [transverseProj_apply, sub_eq_add_neg]
  calc supportFun p (z + -((⟪ftlSelect p a, z⟫_ℝ / supportFun p a) • a))
      ≤ supportFun p z + supportFun p (-((⟪ftlSelect p a, z⟫_ℝ / supportFun p a) • a)) :=
        supportFun_add_le hp _ _
    _ = supportFun p z + |⟪ftlSelect p a, z⟫_ℝ| := by
        rw [supportFun_neg, supportFun_smul hp, abs_div, abs_of_pos hpos,
          div_mul_cancel₀ _ hpos.ne']
    _ ≤ supportFun p z + primalNorm p (ftlSelect p a) * supportFun p z := by
        gcongr; exact abs_inner_le_primalNorm_mul_supportFun hp _ _
    _ = 2 * supportFun p z := by rw [primalNorm_ftlSelect_eq_one hp ha, one_mul]; ring

/-- Left normalisation `D_h(z, a) = A * D_h(z / A, a / h(a))` for `A = ⟪f(a), z⟫ > 0`. -/
theorem supportBregman_normalisation_left {d : ℕ} {p : ℝ} (hp : 1 < p)
    {a z : EuclideanSpace ℝ (Fin d)} (ha : a ≠ 0) (hA : 0 < ⟪ftlSelect p a, z⟫_ℝ) :
    let A := ⟪ftlSelect p a, z⟫_ℝ
    supportBregman p z a = A * supportBregman p (A⁻¹ • z) ((supportFun p a)⁻¹ • a) := by
  have hpos : 0 < supportFun p a := (supportFun_pos_iff hp a).mpr ha
  dsimp only
  rw [supportBregman_apply, supportBregman_apply, supportFun_smul hp, abs_of_pos (inv_pos.mpr hA),
    ftlSelect_smul_pos hp (inv_pos.mpr hpos), inner_smul_right, mul_sub,
    mul_inv_cancel_left₀ hA.ne', mul_inv_cancel_left₀ hA.ne']

/-- Right normalisation `D_h(a, z) = h(a) * D_h(a / h(a), z / A)` for `A = ⟪f(a), z⟫ > 0`. -/
theorem supportBregman_normalisation_right {d : ℕ} {p : ℝ} (hp : 1 < p)
    {a z : EuclideanSpace ℝ (Fin d)} (ha : a ≠ 0) (hA : 0 < ⟪ftlSelect p a, z⟫_ℝ) :
    let A := ⟪ftlSelect p a, z⟫_ℝ
    supportBregman p a z =
      supportFun p a * supportBregman p ((supportFun p a)⁻¹ • a) (A⁻¹ • z) := by
  have hpos : 0 < supportFun p a := (supportFun_pos_iff hp a).mpr ha
  dsimp only
  rw [supportBregman_apply, supportBregman_apply, supportFun_smul hp, abs_of_pos (inv_pos.mpr hpos),
    ftlSelect_smul_pos hp (inv_pos.mpr hA), inner_smul_right, mul_sub,
    mul_inv_cancel_left₀ hpos.ne', mul_inv_cancel_left₀ hpos.ne']

end SupportCurvaturePartA

end Papers.arxiv_2610_36097
