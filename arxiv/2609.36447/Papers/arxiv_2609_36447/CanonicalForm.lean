module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: ByoungSeon Choi, M. Y. Choi, "Derivation of
   the General Solution of the Black-Scholes Boundary-Value Problem", arXiv:2609.36447 (v1),
   https://arxiv.org/abs/2609.36447. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_36447.Basic
public import Papers.arxiv_2609_36447.Hermite
public import Papers.arxiv_2609_36447.HeatKernelSolution
public import Papers.arxiv_2609_36447.ExplicitFormulas

/-!
# Canonical Hermite Expansion `w^{\pmb{\zeta}}` of the General Black–Scholes Solution

This module formalizes Section 2 (Eqs. (25)–(28)) and Appendix D (Eqs. (D.1)–(D.5)) of
ByoungSeon Choi and M. Y. Choi, *Derivation of the General Solution of the Black-Scholes
Boundary-Value Problem* (`arXiv:2609.36447v1`). All results are proved under standard Lean axioms.

## Main declarations

- `canonicalCoeffB`: triangular transformation coefficients `b_{l,i}` (Eq. (26)).
- `He_neg_d1_eq`, `He_neg_d2_eq`: shifted Hermite expansion of `He_k(-d_1)` and `He_k(-d_2)`
  (Appendix D, Eq. (D.1)).
- `homogTermB_eq_canonical`: canonical Hermite decomposition of `B_l(x_t, t)` (Eq. (25) and
  Appendix D, Eqs. (D.2)–(D.5)).
- `basisMode`: canonical basis mode `c_m(x_t, t)` (Eq. (28)).
- `wZeta`, `zetaOfEta`, `wEta_eq_wZeta`: canonical representation `w^{\pmb{\zeta}}(x_t, t)`
  (Eq. (27)) and exact equivalence `w^{\pmb{\eta}} = w^{\pmb{\zeta}}`.
- `basisMode_isBlackScholesSolution`, `wZeta_isBlackScholesSolution`: verification that every
  basis mode `c_m` and every canonical combination `w^{\pmb{\zeta}}` solves the Black–Scholes PDE
  on `(0, ∞) × (-∞, T)`.
-/

@[expose] public section

open Filter Topology
open scoped Topology

namespace Papers.arxiv_2609_36447

/-! ### Canonical coefficients `b_{l,i}` and Appendix D identities -/

/-- Canonical triangular transformation coefficients `b_{l,i}` (Eq. (26)). -/
noncomputable def canonicalCoeffB (l i : ℕ) (r v : ℝ) : ℝ :=
  ∑ j ∈ Finset.Icc (i + 1) l,
    (l.choose j : ℝ) * ((j - 1).choose i : ℝ) * (-1 : ℝ) ^ (j - 1) *
      ((r / v ^ 2 + 1 / 2) ^ (l - 1 - i) - (r / v ^ 2 - 1 / 2) ^ (l - 1 - i))

/-- Unfolding lemma for `canonicalCoeffB`. -/
theorem canonicalCoeffB_def (l i : ℕ) (r v : ℝ) :
    canonicalCoeffB l i r v =
      ∑ j ∈ Finset.Icc (i + 1) l,
        (l.choose j : ℝ) * ((j - 1).choose i : ℝ) * (-1 : ℝ) ^ (j - 1) *
          ((r / v ^ 2 + 1 / 2) ^ (l - 1 - i) - (r / v ^ 2 - 1 / 2) ^ (l - 1 - i)) :=
  rfl

/-- Expansion of `He_k(-d_1)` in terms of `He_i((v \sqrt{\tau})^{-1} \ln(x_t / K))`
(Appendix D, Eq. (D.1)). -/
theorem He_neg_d1_eq {r v K T x t : ℝ} (hv : 0 < v) (ht : t < T) (k : ℕ) :
    He k (-d1 r v K T x t) =
      (-1 : ℝ) ^ k *
        ∑ i ∈ Finset.range (k + 1),
          (k.choose i : ℝ) * ((r / v ^ 2 + 1 / 2) * (v * Real.sqrt (T - t))) ^ (k - i) *
            He i ((1 / (v * Real.sqrt (T - t))) * Real.log (x / K)) := by
  have hτ : 0 < T - t := sub_pos.2 ht
  have hsne : v * Real.sqrt (T - t) ≠ 0 := by positivity
  have hd :
      d1 r v K T x t =
        (1 / (v * Real.sqrt (T - t))) * Real.log (x / K) +
          (r / v ^ 2 + 1 / 2) * (v * Real.sqrt (T - t)) := by
    rw [d1_eq]
    field_simp [hv.ne', hsne]
    rw [Real.sq_sqrt hτ.le]
  rw [He_neg, hd, He_add]

/-- Expansion of `He_k(-d_2)` in terms of `He_i((v \sqrt{\tau})^{-1} \ln(x_t / K))`
(Appendix D, Eq. (D.1) variant for `d_2`). -/
theorem He_neg_d2_eq {r v K T x t : ℝ} (hv : 0 < v) (ht : t < T) (k : ℕ) :
    He k (-d2 r v K T x t) =
      (-1 : ℝ) ^ k *
        ∑ i ∈ Finset.range (k + 1),
          (k.choose i : ℝ) * ((r / v ^ 2 - 1 / 2) * (v * Real.sqrt (T - t))) ^ (k - i) *
            He i ((1 / (v * Real.sqrt (T - t))) * Real.log (x / K)) := by
  have hτ : 0 < T - t := sub_pos.2 ht
  have hsne : v * Real.sqrt (T - t) ≠ 0 := by positivity
  have hd :
      d2 r v K T x t =
        (1 / (v * Real.sqrt (T - t))) * Real.log (x / K) +
          (r / v ^ 2 - 1 / 2) * (v * Real.sqrt (T - t)) := by
    rw [d2_eq]
    field_simp [hv.ne', hsne]
    rw [Real.sq_sqrt hτ.le]
  rw [He_neg, hd, He_add]

private lemma homogTermB_one_sided_eq (a s z : ℝ) (hs : s ≠ 0) (l : ℕ) :
    (∑ j ∈ Finset.Icc 1 l,
      (l.choose j : ℝ) * (1 / s ^ j) * a ^ (l - j) *
        ((-1 : ℝ) ^ (j - 1) *
          ∑ i ∈ Finset.range j,
            ((j - 1).choose i : ℝ) * (a * s) ^ (j - 1 - i) * He i z)) =
      ∑ i ∈ Finset.range l,
        (∑ j ∈ Finset.Icc (i + 1) l,
          (l.choose j : ℝ) * ((j - 1).choose i : ℝ) * (-1 : ℝ) ^ (j - 1) *
            a ^ (l - 1 - i)) *
          (1 / s ^ (i + 1)) * He i z := by
  have hrow :
      ∀ j ∈ Finset.Icc 1 l,
        (l.choose j : ℝ) * (1 / s ^ j) * a ^ (l - j) *
          ((-1 : ℝ) ^ (j - 1) *
            ∑ i ∈ Finset.range j,
              ((j - 1).choose i : ℝ) * (a * s) ^ (j - 1 - i) * He i z) =
          ∑ i ∈ Finset.range l,
            if i < j then
              (l.choose j : ℝ) * ((j - 1).choose i : ℝ) * (-1 : ℝ) ^ (j - 1) *
                a ^ (l - 1 - i) * (1 / s ^ (i + 1)) * He i z
            else 0 := by
    intro j hj
    rcases Finset.mem_Icc.mp hj with ⟨hj1, hjl⟩
    have hfilt : Finset.range j = (Finset.range l).filter (· < j) := by
      ext i
      simp only [Finset.mem_range, Finset.mem_filter]
      omega
    have hsf :
        (∑ i ∈ (Finset.range l).filter (· < j),
          (l.choose j : ℝ) * (1 / s ^ j) * a ^ (l - j) *
            ((-1 : ℝ) ^ (j - 1) * (((j - 1).choose i : ℝ) * (a * s) ^ (j - 1 - i) * He i z))) =
          ∑ i ∈ Finset.range l,
            if i < j then
              (l.choose j : ℝ) * (1 / s ^ j) * a ^ (l - j) *
                ((-1 : ℝ) ^ (j - 1) * (((j - 1).choose i : ℝ) * (a * s) ^ (j - 1 - i) * He i z))
            else 0 := Finset.sum_filter _ _
    rw [hfilt, Finset.mul_sum, Finset.mul_sum, hsf]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs with hij
    · have hexp_a : l - 1 - i = (l - j) + (j - 1 - i) := by omega
      have hexp_s : j = (i + 1) + (j - 1 - i) := by omega
      have ha_pow : a ^ (l - 1 - i) = a ^ (l - j) * a ^ (j - 1 - i) := by
        rw [hexp_a, pow_add]
      have hs_pow : s ^ j = s ^ (i + 1) * s ^ (j - 1 - i) := by
        rw [← pow_add]
        congr 1
      rw [ha_pow, hs_pow, mul_pow]
      field_simp [hs]
    · ring
  rw [Finset.sum_congr rfl hrow, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hil : i < l := Finset.mem_range.mp hi
  have hcol : (Finset.Icc 1 l).filter (fun j ↦ i < j) = Finset.Icc (i + 1) l := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_Icc]
    omega
  rw [← Finset.sum_filter, hcol, Finset.sum_mul, Finset.sum_mul]

/-- Canonical Hermite expansion of `B_l(x_t, t)` (Eq. (25) and Appendix D, Eq. (D.5)). -/
theorem homogTermB_eq_canonical {r v K T x t : ℝ} (hv : 0 < v) (ht : t < T) (l : ℕ) :
    homogTermB l r v K T x t =
      ∑ i ∈ Finset.range l,
        canonicalCoeffB l i r v *
          (1 / (v * Real.sqrt (T - t)) ^ (i + 1)) *
          He i ((1 / (v * Real.sqrt (T - t))) * Real.log (x / K)) := by
  have hτ : 0 < T - t := sub_pos.2 ht
  have hsne : v * Real.sqrt (T - t) ≠ 0 := by positivity
  let s : ℝ := v * Real.sqrt (T - t)
  let z : ℝ := (1 / s) * Real.log (x / K)
  have h1 :
      (∑ j ∈ Finset.Icc 1 l,
        (l.choose j : ℝ) * (1 / s ^ j) * (r / v ^ 2 + 1 / 2) ^ (l - j) *
          He (j - 1) (-d1 r v K T x t)) =
        ∑ i ∈ Finset.range l,
          (∑ j ∈ Finset.Icc (i + 1) l,
            (l.choose j : ℝ) * ((j - 1).choose i : ℝ) * (-1 : ℝ) ^ (j - 1) *
              (r / v ^ 2 + 1 / 2) ^ (l - 1 - i)) *
            (1 / s ^ (i + 1)) * He i z := by
    have hcongr :
        (∑ j ∈ Finset.Icc 1 l,
          (l.choose j : ℝ) * (1 / s ^ j) * (r / v ^ 2 + 1 / 2) ^ (l - j) *
            He (j - 1) (-d1 r v K T x t)) =
          ∑ j ∈ Finset.Icc 1 l,
            (l.choose j : ℝ) * (1 / s ^ j) * (r / v ^ 2 + 1 / 2) ^ (l - j) *
              ((-1 : ℝ) ^ (j - 1) *
                ∑ i ∈ Finset.range j,
                  ((j - 1).choose i : ℝ) * ((r / v ^ 2 + 1 / 2) * s) ^ (j - 1 - i) * He i z) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      rw [He_neg_d1_eq hv ht (j - 1), Nat.sub_add_cancel hj1]
    rw [hcongr]
    exact homogTermB_one_sided_eq (r / v ^ 2 + 1 / 2) s z hsne l
  have h2 :
      (∑ j ∈ Finset.Icc 1 l,
        (l.choose j : ℝ) * (1 / s ^ j) * (r / v ^ 2 - 1 / 2) ^ (l - j) *
          He (j - 1) (-d2 r v K T x t)) =
        ∑ i ∈ Finset.range l,
          (∑ j ∈ Finset.Icc (i + 1) l,
            (l.choose j : ℝ) * ((j - 1).choose i : ℝ) * (-1 : ℝ) ^ (j - 1) *
              (r / v ^ 2 - 1 / 2) ^ (l - 1 - i)) *
            (1 / s ^ (i + 1)) * He i z := by
    have hcongr :
        (∑ j ∈ Finset.Icc 1 l,
          (l.choose j : ℝ) * (1 / s ^ j) * (r / v ^ 2 - 1 / 2) ^ (l - j) *
            He (j - 1) (-d2 r v K T x t)) =
          ∑ j ∈ Finset.Icc 1 l,
            (l.choose j : ℝ) * (1 / s ^ j) * (r / v ^ 2 - 1 / 2) ^ (l - j) *
              ((-1 : ℝ) ^ (j - 1) *
                ∑ i ∈ Finset.range j,
                  ((j - 1).choose i : ℝ) * ((r / v ^ 2 - 1 / 2) * s) ^ (j - 1 - i) * He i z) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      rw [He_neg_d2_eq hv ht (j - 1), Nat.sub_add_cancel hj1]
    rw [hcongr]
    exact homogTermB_one_sided_eq (r / v ^ 2 - 1 / 2) s z hsne l
  rw [homogTermB_def]
  change (∑ j ∈ Finset.Icc 1 l,
    (l.choose j : ℝ) * (1 / s ^ j) *
      ((r / v ^ 2 + 1 / 2) ^ (l - j) * He (j - 1) (-d1 r v K T x t) -
        (r / v ^ 2 - 1 / 2) ^ (l - j) * He (j - 1) (-d2 r v K T x t))) =
    ∑ i ∈ Finset.range l, canonicalCoeffB l i r v * (1 / s ^ (i + 1)) * He i z
  have hsplit :
      (∑ j ∈ Finset.Icc 1 l,
        (l.choose j : ℝ) * (1 / s ^ j) *
          ((r / v ^ 2 + 1 / 2) ^ (l - j) * He (j - 1) (-d1 r v K T x t) -
            (r / v ^ 2 - 1 / 2) ^ (l - j) * He (j - 1) (-d2 r v K T x t))) =
        (∑ j ∈ Finset.Icc 1 l,
          (l.choose j : ℝ) * (1 / s ^ j) * (r / v ^ 2 + 1 / 2) ^ (l - j) *
            He (j - 1) (-d1 r v K T x t)) -
          (∑ j ∈ Finset.Icc 1 l,
            (l.choose j : ℝ) * (1 / s ^ j) * (r / v ^ 2 - 1 / 2) ^ (l - j) *
              He (j - 1) (-d2 r v K T x t)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hsplit, h1, h2, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [canonicalCoeffB_def]
  simp_rw [mul_sub, Finset.sum_sub_distrib, sub_mul]

/-! ### Canonical basis modes `c_m` and general solution `w^{\pmb{\zeta}}` (Eqs. (27)–(28)) -/

/-- Canonical Hermite basis mode `c_m(x_t, t)` (Eq. (28)). -/
noncomputable def basisMode (m : ℕ) (r v K T x t : ℝ) : ℝ :=
  (1 / (v * Real.sqrt (T - t)) ^ (m + 1)) *
    He m ((1 / (v * Real.sqrt (T - t))) * Real.log (x / K)) *
    Real.exp (-r * (T - t)) * stdNormalPDF (d2 r v K T x t)

/-- Unfolding lemma for `basisMode`. -/
theorem basisMode_def (m : ℕ) (r v K T x t : ℝ) :
    basisMode m r v K T x t =
      (1 / (v * Real.sqrt (T - t)) ^ (m + 1)) *
        He m ((1 / (v * Real.sqrt (T - t))) * Real.log (x / K)) *
        Real.exp (-r * (T - t)) * stdNormalPDF (d2 r v K T x t) :=
  rfl

/-- General Black–Scholes solution `w^{\pmb{\zeta}}(x_t, t)` in canonical `\pmb{\zeta}`-form
(Eq. (27)). -/
noncomputable def wZeta (M : ℕ) (ζ : Fin (M + 1) → ℝ) (r v K T x t : ℝ) : ℝ :=
  wBS r v K T x t + ∑ m : Fin (M + 1), ζ m * basisMode m.1 r v K T x t

/-- Unfolding lemma for `wZeta`. -/
theorem wZeta_def (M : ℕ) (ζ : Fin (M + 1) → ℝ) (r v K T x t : ℝ) :
    wZeta M ζ r v K T x t =
      wBS r v K T x t + ∑ m : Fin (M + 1), ζ m * basisMode m.1 r v K T x t :=
  rfl

/-- Linear parameter map `\pmb{\eta} \mapsto \pmb{\zeta}` relating Eq. (24) and Eq. (27). -/
noncomputable def zetaOfEta (M : ℕ) (η : Fin (M + 1) → ℝ) (r v K : ℝ) (i : Fin (M + 1)) : ℝ :=
  K * ∑ m ∈ (Finset.univ : Finset (Fin (M + 1))).filter (fun m ↦ i.1 ≤ m.1),
    η m * canonicalCoeffB (m.1 + 1) i.1 r v

/-- Unfolding lemma for `zetaOfEta`. -/
theorem zetaOfEta_def (M : ℕ) (η : Fin (M + 1) → ℝ) (r v K : ℝ) (i : Fin (M + 1)) :
    zetaOfEta M η r v K i =
      K * ∑ m ∈ (Finset.univ : Finset (Fin (M + 1))).filter (fun m ↦ i.1 ≤ m.1),
        η m * canonicalCoeffB (m.1 + 1) i.1 r v :=
  rfl

/-- Exact equivalence `w^{\pmb{\eta}}(x_t, t) = w^{\pmb{\zeta}}(x_t, t)` between Eq. (24) and
Eq. (27) (Section 2, lines 301–307). -/
theorem wEta_eq_wZeta (M : ℕ) (η : Fin (M + 1) → ℝ) {r v K T x t : ℝ}
    (hv : 0 < v) (ht : t < T) :
    wEta M η r v K T x t = wZeta M (zetaOfEta M η r v K) r v K T x t := by
  rw [wEta_def, wZeta_def]
  congr 1
  have hrow :
      ∀ m ∈ (Finset.univ : Finset (Fin (M + 1))),
        η m * homogTermB (m.1 + 1) r v K T x t * K * Real.exp (-r * (T - t)) *
          stdNormalPDF (d2 r v K T x t) =
          ∑ i : Fin (M + 1),
            if i.1 ≤ m.1 then
              K * (η m * canonicalCoeffB (m.1 + 1) i.1 r v) * basisMode i.1 r v K T x t
            else 0 := by
    intro m _
    rw [homogTermB_eq_canonical hv ht (m.1 + 1)]
    have hrange :
        Finset.range (m.1 + 1) =
          ((Finset.univ : Finset (Fin (M + 1))).filter (fun i ↦ i.1 ≤ m.1)).image Fin.val := by
      ext k
      simp only [Finset.mem_range, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hk
        exact ⟨⟨k, by omega⟩, by simp; omega, rfl⟩
      · rintro ⟨i, hi, rfl⟩
        omega
    rw [hrange, Finset.sum_image (fun a _ b _ h ↦ Fin.ext h),
      Finset.mul_sum, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs
    · rw [basisMode_def]
      ring
    · ring
  rw [Finset.sum_congr rfl hrow, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [zetaOfEta_def]
  conv_lhs => rw [← Finset.sum_filter]
  rw [Finset.mul_sum, Finset.sum_mul]

/-! ### Black–Scholes PDE verification for `c_m` and `w^{\pmb{\zeta}}` -/

private lemma kernelMode_zero_isHeatSolution {v : ℝ} (hv : 0 < v) (m : ℕ) :
    IsHeatSolution v (kernelMode m v 0) := by
  intro h τ hτ
  have hτ' : 0 < τ := hτ.2
  refine ⟨(hasDerivAt_kernelMode_tau hv hτ' m 0 h).differentiableAt,
    (hasDerivAt_kernelMode_h hv hτ' m 0 h).differentiableAt, ?_, ?_⟩
  · have hfun : deriv (fun h' ↦ kernelMode m v 0 h' τ) =
        fun h' ↦ kernelMode (m + 1) v 0 h' τ :=
      funext fun h' ↦ (hasDerivAt_kernelMode_h hv hτ' m 0 h').deriv
    rw [hfun]
    exact (hasDerivAt_kernelMode_h hv hτ' (m + 1) 0 h).differentiableAt
  · rw [kfpPdeResidual_def, kernelMode_heat_pde hv hτ' m 0 h, sub_self]

private lemma wOfY_kernelMode_zero_eq_basisMode {r v K T x t : ℝ}
    (hv : 0 < v) (ht : t < T) (m : ℕ) :
    wOfY r v K T (fun h τ ↦ (-1 : ℝ) ^ m * kernelMode m v 0 h τ) x t =
      K * basisMode m r v K T x t := by
  have hτ : 0 < T - t := sub_pos.2 ht
  have hsne : v * Real.sqrt (T - t) ≠ 0 := by positivity
  rw [wOfY_def, basisMode_def, kernelMode_eq_stdNormal hv hτ m 0 (Real.log (x / K))]
  have harg :
      (0 - Real.log (x / K)) / (v * Real.sqrt (T - t)) =
        -((1 / (v * Real.sqrt (T - t))) * Real.log (x / K)) := by
    ring
  rw [harg, He_neg]
  have hsign : (-1 : ℝ) ^ m * (-1 : ℝ) ^ m = 1 := by
    rw [← mul_pow]
    norm_num
  have hexp :
      Real.exp (-((kParam r v - 1) / 2) * Real.log (x / K) -
          (kParam r v + 1) ^ 2 / 8 * v ^ 2 * (T - t)) *
        stdNormalPDF (-((1 / (v * Real.sqrt (T - t))) * Real.log (x / K))) =
        Real.exp (-r * (T - t)) * stdNormalPDF (d2 r v K T x t) := by
    rw [stdNormalPDF_def, stdNormalPDF_def, TauCeti.Probability.gaussianPDFReal_zero_one,
      TauCeti.Probability.gaussianPDFReal_zero_one]
    have hmul :
        Real.exp (-((kParam r v - 1) / 2) * Real.log (x / K) -
            (kParam r v + 1) ^ 2 / 8 * v ^ 2 * (T - t)) *
          ((Real.sqrt (2 * Real.pi))⁻¹ *
            Real.exp (-((-((1 / (v * Real.sqrt (T - t))) * Real.log (x / K))) ^ 2 / 2))) =
          (Real.sqrt (2 * Real.pi))⁻¹ *
            (Real.exp (-((kParam r v - 1) / 2) * Real.log (x / K) -
                (kParam r v + 1) ^ 2 / 8 * v ^ 2 * (T - t)) *
              Real.exp (-((-((1 / (v * Real.sqrt (T - t))) * Real.log (x / K))) ^ 2 / 2))) := by
      ring
    rw [hmul, ← Real.exp_add]
    have hrhs :
        Real.exp (-r * (T - t)) *
          ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(d2 r v K T x t ^ 2 / 2))) =
          (Real.sqrt (2 * Real.pi))⁻¹ *
            (Real.exp (-r * (T - t)) * Real.exp (-(d2 r v K T x t ^ 2 / 2))) := by ring
    rw [hrhs, ← Real.exp_add]
    congr 2
    rw [d2_eq, kParam_def]
    field_simp [hv.ne', hsne]
    rw [Real.sq_sqrt hτ.le]
    ring
  calc
    K * Real.exp (-((kParam r v - 1) / 2) * Real.log (x / K) -
          (kParam r v + 1) ^ 2 / 8 * v ^ 2 * (T - t)) *
        ((-1 : ℝ) ^ m *
          ((1 / (v * Real.sqrt (T - t)) ^ (m + 1)) *
            ((-1 : ℝ) ^ m * He m ((1 / (v * Real.sqrt (T - t))) * Real.log (x / K))) *
            stdNormalPDF (-((1 / (v * Real.sqrt (T - t))) * Real.log (x / K)))))
      = K * (1 / (v * Real.sqrt (T - t)) ^ (m + 1)) *
          ((-1 : ℝ) ^ m * (-1 : ℝ) ^ m) *
          He m ((1 / (v * Real.sqrt (T - t))) * Real.log (x / K)) *
          (Real.exp (-((kParam r v - 1) / 2) * Real.log (x / K) -
              (kParam r v + 1) ^ 2 / 8 * v ^ 2 * (T - t)) *
            stdNormalPDF (-((1 / (v * Real.sqrt (T - t))) * Real.log (x / K)))) := by ring
    _ = K * ((1 / (v * Real.sqrt (T - t)) ^ (m + 1)) *
          He m ((1 / (v * Real.sqrt (T - t))) * Real.log (x / K)) *
          Real.exp (-r * (T - t)) * stdNormalPDF (d2 r v K T x t)) := by
        rw [hsign, hexp]
        ring

private lemma bsSolutionAt_congr_of_eventuallyEq' {r v x t : ℝ} {w₁ w₂ : ℝ → ℝ → ℝ}
    (hw₁ : IsBlackScholesSolutionAt r v w₁ x t)
    (heq : (fun p : ℝ × ℝ ↦ w₁ p.1 p.2) =ᶠ[𝓝 (x, t)] fun p : ℝ × ℝ ↦ w₂ p.1 p.2) :
    IsBlackScholesSolutionAt r v w₂ x t := by
  rcases hw₁ with ⟨ht₁, hx₁, hxx₁, hpde₁⟩
  have hval : w₁ x t = w₂ x t := heq.self_of_nhds
  have het : (fun u ↦ w₁ x u) =ᶠ[𝓝 t] fun u ↦ w₂ x u :=
    (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds heq
  have hex : (fun y ↦ w₁ y t) =ᶠ[𝓝 x] fun y ↦ w₂ y t :=
    (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds heq
  have hexx : deriv (fun y ↦ w₁ y t) =ᶠ[𝓝 x] deriv (fun y ↦ w₂ y t) := hex.deriv
  refine ⟨het.differentiableAt_iff.1 ht₁, hex.differentiableAt_iff.1 hx₁,
    hexx.differentiableAt_iff.1 hxx₁, ?_⟩
  rw [bsPdeResidual_def, ← hval, ← het.deriv_eq, ← hex.deriv_eq, ← hexx.deriv_eq]
  exact hpde₁

/-- Each canonical basis mode `c_m(x_t, t)` solves the Black–Scholes PDE on
`(0, ∞) × (-∞, T)` (Section 2, Eqs. (27)–(28)). -/
theorem basisMode_isBlackScholesSolution {r v K T : ℝ} (hK : 0 < K) (hv : 0 < v) (m : ℕ) :
    IsBlackScholesSolution r v T (basisMode m r v K T) := by
  have hsol :
      IsBlackScholesSolution r v T
        (fun x t ↦ K⁻¹ * wOfY r v K T (fun h τ ↦ (-1 : ℝ) ^ m * kernelMode m v 0 h τ) x t) :=
    (wOfY_isBlackScholesSolution_of_isHeatSolution hK hv.ne'
      ((kernelMode_zero_isHeatSolution hv m).const_mul ((-1 : ℝ) ^ m))).const_mul K⁻¹
  intro x t ⟨hx, ht⟩
  have heq :
      (fun p : ℝ × ℝ ↦
        K⁻¹ * wOfY r v K T (fun h τ ↦ (-1 : ℝ) ^ m * kernelMode m v 0 h τ) p.1 p.2) =ᶠ[𝓝 (x, t)]
        fun p : ℝ × ℝ ↦ basisMode m r v K T p.1 p.2 := by
    filter_upwards [(isOpen_Ioi.prod isOpen_Iio).mem_nhds ⟨hx, ht⟩] with p ⟨_, ht'⟩
    rw [wOfY_kernelMode_zero_eq_basisMode hv ht' m, inv_mul_cancel_left₀ hK.ne']
  exact bsSolutionAt_congr_of_eventuallyEq' (hsol x t ⟨hx, ht⟩) heq

/-- The canonical general solution `w^{\pmb{\zeta}}(x_t, t)` solves the Black–Scholes PDE on
`(0, ∞) × (-∞, T)` for every `M` and every `\pmb{\zeta}` (Eq. (27)). -/
theorem wZeta_isBlackScholesSolution (M : ℕ) (ζ : Fin (M + 1) → ℝ) {r v K T : ℝ}
    (hK : 0 < K) (hv : 0 < v) :
    IsBlackScholesSolution r v T (wZeta M ζ r v K T) := by
  have hsum :
      IsBlackScholesSolution r v T
        (fun x t ↦ wBS r v K T x t + ∑ m : Fin (M + 1), ζ m * basisMode m.1 r v K T x t) :=
    (wBS_isBlackScholesSolution hK hv.ne').add
      (IsBlackScholesSolution.sum fun m _ ↦
        (basisMode_isBlackScholesSolution hK hv m.1).const_mul (ζ m))
  have heq :
      wZeta M ζ r v K T =
        fun x t ↦ wBS r v K T x t + ∑ m : Fin (M + 1), ζ m * basisMode m.1 r v K T x t := by
    ext x t
    exact wZeta_def M ζ r v K T x t
  rw [heq]
  exact hsum

end Papers.arxiv_2609_36447
