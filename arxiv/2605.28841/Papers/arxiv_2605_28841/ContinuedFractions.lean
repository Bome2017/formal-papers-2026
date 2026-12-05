module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dipika Sarkar, S. N. Fathima, "On
   Ramanujan's $q$-Continued Fractions of Order Thirty-Four and Sixty-Eight", arXiv:2605.28841,
   https://arxiv.org/abs/2605.28841. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_28841.Defs
public import PaperLib.NumberTheory.QSeries.RamanujanEntry12

import Mathlib.Algebra.ContinuedFractions.ContinuantsRecurrence

/-!
# Section 1 Continued Fractions of Order 34 and 68

Formalizes all continued-fraction convergence identities in Section 1 of Sarkar--Fathima
(arXiv:2605.28841), completely under standard Lean axioms:

* **Eq. (1.8)** (`eq_1_8_rogers_ramanujan`, `eq_1_8_rogers_ramanujan_fifth_root`,
  `eq_1_8_rogers_ramanujan_real`): the Rogers--Ramanujan continued fraction $R(q)$ linked via
  `QSeries.tendsto_convs_rogersRamanujanDenomContFract`.
* **Eq. (1.9)** (`eq_1_9_ramanujan_entry12`): Ramanujan's general continued fraction identity
  (Entry 12), linked directly from `QSeries.tendsto_convs_ramanujanEntry12ContFract`.
* **Eqs. (1.10)--(1.17)** (`tendsto_convs_XContFract`, `tendsto_convs_XContFract_real`, and
  `eq_1_10_X1` through `eq_1_17_X8`): convergence of the eight order-34 continued fractions
  $X_1, \dots, X_8$ derived from Ramanujan's Entry 12
  (`QSeries.tendsto_convs_ramanujanEntry12ContFract_of_norm_lt_one`) by specializing
  $q \mapsto u^{34}$, $a = u^{2i+1}$, $b = u^{33-2i}$ (with $u = q^{1/4}$) and applying the
  shift identity $(q^{42-i}; q^{34})_\infty = (q^{8-i}; q^{34})_\infty / (1 - q^{8-i})$.
* **Eqs. (1.18)--(1.25)** (`tendsto_convs_YContFract` and `eq_1_18_Y1` through `eq_1_25_Y8`):
  convergence of the eight order-68 continued fractions $Y_1, \dots, Y_8$ derived from
  Ramanujan's Entry 12 by specializing $q \mapsto q^{17}$, $a = q^{i+1}$, $b = q^{16-i}$ and
  applying $(q^{83-2i}; q^{68})_\infty = (q^{15-2i}; q^{68})_\infty / (1 - q^{15-2i})$.
* **Concrete non-vacuity witness** (`section_1_continued_fractions_witness`): certifies nonzero
  limits and convergence of $X_1(1/16)$ ($u = 1/2$) and $Y_1(1/2)$ ($q = 1/2$).
-/

public section

namespace Papers.arxiv_2605_28841

open QSeries TauCeti Filter Topology

/-! ### 1. Private helpers for continued-fraction scaling and norm bounds -/

private lemma norm_pow_lt_one_of_pos {z : ℂ} (hz : ‖z‖ < 1) {n : ℕ} (hn : n ≠ 0) :
    ‖z ^ n‖ < 1 := by
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg z) hz hn

/-- Scaling only the $0$-th partial numerator of a generalized continued fraction with $h = 0$
by a scalar $c$ multiplies every numerator by $c$ and leaves every denominator unchanged. -/
private lemma nums_dens_eq_of_scale_zero {K : Type*} [Field K]
    {g₁ g₂ : GenContFract K} {c a₀ b₀ : K}
    (hh₁ : g₁.h = 0) (hh₂ : g₂.h = 0)
    (hs0₁ : g₁.s.get? 0 = some ⟨c * a₀, b₀⟩) (hs0₂ : g₂.s.get? 0 = some ⟨a₀, b₀⟩)
    (hsucc : ∀ m : ℕ, ∃ gp, g₁.s.get? (m + 1) = some gp ∧ g₂.s.get? (m + 1) = some gp) :
    ∀ n : ℕ, g₁.nums n = c * g₂.nums n ∧ g₁.dens n = g₂.dens n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 =>
      simp [hh₁, hh₂]
    | 1 =>
      refine ⟨?_, ?_⟩
      · rw [GenContFract.first_num_eq hs0₁, GenContFract.first_num_eq hs0₂, hh₁, hh₂]
        ring
      · rw [GenContFract.first_den_eq hs0₁, GenContFract.first_den_eq hs0₂]
    | m + 2 =>
      obtain ⟨⟨a, b⟩, h1, h2⟩ := hsucc m
      obtain ⟨hnum1, hden1⟩ := ih (m + 1) (by omega)
      obtain ⟨hnum0, hden0⟩ := ih m (by omega)
      refine ⟨?_, ?_⟩
      · rw [GenContFract.nums_recurrence h1 rfl rfl, GenContFract.nums_recurrence h2 rfl rfl,
          hnum1, hnum0]
        ring
      · rw [GenContFract.dens_recurrence h1 rfl rfl, GenContFract.dens_recurrence h2 rfl rfl,
          hden1, hden0]

/-- Scaling only the $0$-th partial numerator of a generalized continued fraction with $h = 0$
by a scalar $c$ scales every convergent by $c$. -/
private lemma convs_eq_const_mul_of_scale_zero {K : Type*} [Field K]
    {g₁ g₂ : GenContFract K} {c a₀ b₀ : K}
    (hh₁ : g₁.h = 0) (hh₂ : g₂.h = 0)
    (hs0₁ : g₁.s.get? 0 = some ⟨c * a₀, b₀⟩) (hs0₂ : g₂.s.get? 0 = some ⟨a₀, b₀⟩)
    (hsucc : ∀ m : ℕ, ∃ gp, g₁.s.get? (m + 1) = some gp ∧ g₂.s.get? (m + 1) = some gp)
    (n : ℕ) :
    g₁.convs n = c * g₂.convs n := by
  obtain ⟨hnum, hden⟩ := nums_dens_eq_of_scale_zero hh₁ hh₂ hs0₁ hs0₂ hsucc n
  rw [GenContFract.conv_eq_num_div_den, GenContFract.conv_eq_num_div_den, hnum, hden,
    mul_div_assoc]

/-! ### 2. Rogers--Ramanujan continued fraction (Eq. (1.8)) -/

/-- Equation (1.8) (normalized quotient form): for all $q \in \mathbb{C}$ with
$\lVert q \rVert < 1$, the Rogers--Ramanujan $q$-product quotient equals
$f(-q, -q^4) / f(-q^2, -q^3)$ and is the limit of the reciprocal convergents of
`QSeries.rogersRamanujanDenomContFract q`. -/
theorem eq_1_8_rogers_ramanujan {q : ℂ} (hq : ‖q‖ < 1) :
    (TauCeti.qPochhammerInf q (q ^ 5) * TauCeti.qPochhammerInf (q ^ 4) (q ^ 5)) /
        (TauCeti.qPochhammerInf (q ^ 2) (q ^ 5) * TauCeti.qPochhammerInf (q ^ 3) (q ^ 5)) =
      QSeries.ramanujanF (-q) (-q ^ 4) / QSeries.ramanujanF (-q ^ 2) (-q ^ 3) ∧
    Filter.Tendsto (fun n ↦ ((QSeries.rogersRamanujanDenomContFract q).convs n)⁻¹)
      Filter.atTop
      (nhds (QSeries.ramanujanF (-q) (-q ^ 4) / QSeries.ramanujanF (-q ^ 2) (-q ^ 3))) := by
  have hquot := QSeries.ramanujanF_rogers_ramanujan_quotient hq
  have hinv_quot :
      (TauCeti.qPochhammerInf q (q ^ 5) * TauCeti.qPochhammerInf (q ^ 4) (q ^ 5)) /
          (TauCeti.qPochhammerInf (q ^ 2) (q ^ 5) * TauCeti.qPochhammerInf (q ^ 3) (q ^ 5)) =
        QSeries.ramanujanF (-q) (-q ^ 4) / QSeries.ramanujanF (-q ^ 2) (-q ^ 3) := by
    have h := congrArg Inv.inv hquot
    simpa [inv_div] using h.symm
  have hne_num : QSeries.ramanujanF (-q ^ 2) (-q ^ 3) ≠ 0 :=
    QSeries.ramanujanF_ne_zero_of_norm_lt_one
      (by simpa using norm_pow_lt_one_of_pos hq (n := 2) (by decide))
      (by simpa using norm_pow_lt_one_of_pos hq (n := 3) (by decide))
  have hne_den : QSeries.ramanujanF (-q) (-q ^ 4) ≠ 0 :=
    QSeries.ramanujanF_ne_zero_of_norm_lt_one
      (by simpa using hq)
      (by simpa using norm_pow_lt_one_of_pos hq (n := 4) (by decide))
  have hlim := (QSeries.tendsto_convs_rogersRamanujanDenomContFract hq).inv₀
    (div_ne_zero hne_num hne_den)
  rw [inv_div] at hlim
  exact ⟨hinv_quot, hlim⟩

/-- Equation (1.8) with fifth-root parameter $v = q^{1/5}$: for all $v \in \mathbb{C}$ with
$\lVert v \rVert < 1$,
$$v \frac{(v^5, v^{20}; v^{25})_\infty}{(v^{10}, v^{15}; v^{25})_\infty}
  = v \frac{f(-v^5, -v^{20})}{f(-v^{10}, -v^{15})}
  = \lim_{n \to \infty} \frac{v}{(\mathrm{rogersRamanujanDenomContFract}(v^5)).\mathrm{convs}(n)}.$$
-/
theorem eq_1_8_rogers_ramanujan_fifth_root {v : ℂ} (hv : ‖v‖ < 1) :
    v * ((TauCeti.qPochhammerInf (v ^ 5) (v ^ 25) *
          TauCeti.qPochhammerInf (v ^ 20) (v ^ 25)) /
        (TauCeti.qPochhammerInf (v ^ 10) (v ^ 25) *
          TauCeti.qPochhammerInf (v ^ 15) (v ^ 25))) =
      v * (QSeries.ramanujanF (-(v ^ 5)) (-(v ^ 20)) /
        QSeries.ramanujanF (-(v ^ 10)) (-(v ^ 15))) ∧
    Filter.Tendsto
      (fun n ↦ v / (QSeries.rogersRamanujanDenomContFract (v ^ 5)).convs n)
      Filter.atTop
      (nhds (v * (QSeries.ramanujanF (-(v ^ 5)) (-(v ^ 20)) /
        QSeries.ramanujanF (-(v ^ 10)) (-(v ^ 15))))) := by
  have hq : ‖v ^ 5‖ < 1 := norm_pow_lt_one_of_pos hv (by decide)
  obtain ⟨hquot, hlim⟩ := eq_1_8_rogers_ramanujan hq
  have hp2 : (v ^ 5) ^ 2 = v ^ 10 := by ring
  have hp3 : (v ^ 5) ^ 3 = v ^ 15 := by ring
  have hp4 : (v ^ 5) ^ 4 = v ^ 20 := by ring
  have hp5 : (v ^ 5) ^ 5 = v ^ 25 := by ring
  rw [hp2, hp3, hp4, hp5] at hquot
  rw [hp2, hp3, hp4] at hlim
  refine ⟨congrArg (fun x ↦ v * x) hquot, ?_⟩
  simpa only [div_eq_mul_inv] using hlim.const_mul v

/-- Equation (1.8) for real $q \in [0, 1)$ with real fifth root $q^{1/5}$. -/
theorem eq_1_8_rogers_ramanujan_real {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Filter.Tendsto
      (fun n ↦ ((q ^ ((1 : ℝ) / 5) : ℝ) : ℂ) /
        (QSeries.rogersRamanujanDenomContFract (q : ℂ)).convs n)
      Filter.atTop
      (nhds (((q ^ ((1 : ℝ) / 5) : ℝ) : ℂ) *
        (QSeries.ramanujanF (-(q : ℂ)) (-(q : ℂ) ^ 4) /
          QSeries.ramanujanF (-(q : ℂ) ^ 2) (-(q : ℂ) ^ 3)))) := by
  have hq_norm : ‖(q : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg hq0]
    exact hq1
  have hlim := (eq_1_8_rogers_ramanujan hq_norm).2
  simpa only [div_eq_mul_inv] using hlim.const_mul ((q ^ ((1 : ℝ) / 5) : ℝ) : ℂ)

/-- Equation (1.9): Ramanujan's general continued fraction identity (Entry 12) for complex
$a, b, q$ with $\lVert q \rVert < 1$, $\lVert a b \rVert < 1$, and nonvanishing denominator. -/
theorem eq_1_9_ramanujan_entry12 {a b q : ℂ} (hq : ‖q‖ < 1) (hab : ‖a * b‖ < 1)
    (hden : TauCeti.qPochhammerInf (a ^ 2 * q) (q ^ 4) *
      TauCeti.qPochhammerInf (b ^ 2 * q) (q ^ 4) ≠ 0) :
    Filter.Tendsto (QSeries.ramanujanEntry12ContFract a b q).convs Filter.atTop
      (nhds ((TauCeti.qPochhammerInf (a ^ 2 * q ^ 3) (q ^ 4) *
          TauCeti.qPochhammerInf (b ^ 2 * q ^ 3) (q ^ 4)) /
        (TauCeti.qPochhammerInf (a ^ 2 * q) (q ^ 4) *
          TauCeti.qPochhammerInf (b ^ 2 * q) (q ^ 4)))) :=
  QSeries.tendsto_convs_ramanujanEntry12ContFract hq hab hden

/-! ### 3. Order-34 continued fractions $X_1, \dots, X_8$ (Eqs. (1.10)--(1.17)) -/

/-- Exact convergent-by-convergent scaling relation between `XContFract i u` and Ramanujan's
Entry 12 continued fraction at $a = u^{2i+1}$, $b = u^{33-2i}$, $Q = u^{34}$. -/
theorem convs_XContFract_eq (i : Fin 8) (u : ℂ) (n : ℕ) :
    (XContFract i u).convs n =
      u ^ (2 * i.val + 1) * (1 - u ^ (4 * (8 - i.val))) *
        (QSeries.ramanujanEntry12ContFract
          (u ^ (2 * i.val + 1)) (u ^ (33 - 2 * i.val)) (u ^ 34)).convs n := by
  have hi : i.val < 8 := i.isLt
  have hab : u ^ (2 * i.val + 1) * u ^ (33 - 2 * i.val) = u ^ 34 := by
    rw [← pow_add]
    congr 1
    omega
  refine convs_eq_const_mul_of_scale_zero
    (c := u ^ (2 * i.val + 1) * (1 - u ^ (4 * (8 - i.val))))
    (a₀ := 1) (b₀ := 1 - u ^ 34)
    (XContFract_h i u)
    (QSeries.ramanujanEntry12ContFract_h _ _ _)
    ?_ ?_ ?_ n
  · rw [XContFract_s_zero, mul_one]
  · rw [QSeries.ramanujanEntry12ContFract_s_get?_zero, hab]
  · intro m
    refine ⟨_, XContFract_s_succ i u m, ?_⟩
    rw [QSeries.ramanujanEntry12ContFract_s_get?_succ, hab]
    refine congrArg some (congrArg₂ GenContFract.Pair.mk ?_ ?_)
    · have hfac1 :
          u ^ (2 * i.val + 1) - u ^ (33 - 2 * i.val) * (u ^ 34) ^ (2 * m + 1) =
            u ^ (2 * i.val + 1) * (1 - u ^ (68 * m + 2 * (33 - 2 * i.val))) := by
        rw [← pow_mul, ← pow_add, mul_sub, mul_one, ← pow_add]
        congr 2
        omega
      have hfac2 :
          u ^ (33 - 2 * i.val) - u ^ (2 * i.val + 1) * (u ^ 34) ^ (2 * m + 1) =
            u ^ (33 - 2 * i.val) * (1 - u ^ (68 * m + 2 * (2 * i.val + 1))) := by
        rw [← pow_mul, ← pow_add, mul_sub, mul_one, ← pow_add]
        congr 2
        omega
      rw [hfac1, hfac2, ← hab]
      ring
    · rw [← pow_mul, show 34 * (2 * (m + 1)) = 68 * (m + 1) by omega, add_comm]

/-- Uniform convergence theorem for the eight order-34 continued fractions $X_1, \dots, X_8$
(Eqs. (1.10)--(1.17)): for every `i : Fin 8` and every $u \in \mathbb{C}$ with
$\lVert u \rVert < 1$, the convergents of `XContFract i u` converge to `XVal i u`. -/
theorem tendsto_convs_XContFract (i : Fin 8) {u : ℂ} (hu : ‖u‖ < 1) :
    Filter.Tendsto (XContFract i u).convs Filter.atTop (nhds (XVal i u)) := by
  have hi : i.val < 8 := i.isLt
  set a : ℂ := u ^ (2 * i.val + 1)
  set b : ℂ := u ^ (33 - 2 * i.val)
  set Q : ℂ := u ^ 34
  have hQ : ‖Q‖ < 1 := norm_pow_lt_one_of_pos hu (by decide)
  have hab_eq : a * b = u ^ 34 := by
    simp only [a, b, ← pow_add]
    congr 1
    omega
  have hab : ‖a * b‖ < 1 := hab_eq.symm ▸ hQ
  have haq_eq : a ^ 2 * Q = (u ^ 4) ^ (9 + i.val) := by
    simp only [a, Q, ← pow_mul, ← pow_add]
    congr 1
    omega
  have hbq_eq : b ^ 2 * Q = (u ^ 4) ^ (25 - i.val) := by
    simp only [b, Q, ← pow_mul, ← pow_add]
    congr 1
    omega
  have haq3_eq : a ^ 2 * Q ^ 3 = (u ^ 4) ^ (26 + i.val) := by
    simp only [a, Q, ← pow_mul, ← pow_add]
    congr 1
    omega
  have hbq3_eq : b ^ 2 * Q ^ 3 = (u ^ 4) ^ (42 - i.val) := by
    simp only [b, Q, ← pow_mul, ← pow_add]
    congr 1
    omega
  have hQ4_eq : Q ^ 4 = (u ^ 4) ^ 34 := by
    simp only [Q, ← pow_mul]
  have hu4 : ‖u ^ 4‖ < 1 := norm_pow_lt_one_of_pos hu (by decide)
  have hu136 : ‖(u ^ 4) ^ 34‖ < 1 := norm_pow_lt_one_of_pos hu4 (by decide)
  have haq : ‖a ^ 2 * Q‖ < 1 := by
    rw [haq_eq]
    exact norm_pow_lt_one_of_pos hu4 (by omega)
  have hbq : ‖b ^ 2 * Q‖ < 1 := by
    rw [hbq_eq]
    exact norm_pow_lt_one_of_pos hu4 (by omega)
  have hentry := QSeries.tendsto_convs_ramanujanEntry12ContFract_of_norm_lt_one hQ hab haq hbq
  have hscaled := hentry.const_mul (u ^ (2 * i.val + 1) * (1 - u ^ (4 * (8 - i.val))))
  have hconvs_eq :
      (fun n ↦ u ^ (2 * i.val + 1) * (1 - u ^ (4 * (8 - i.val))) *
          (QSeries.ramanujanEntry12ContFract a b Q).convs n) =
        (XContFract i u).convs := by
    ext n
    exact (convs_XContFract_eq i u n).symm
  rw [hconvs_eq] at hscaled
  have hshift :
      (1 - (u ^ 4) ^ (8 - i.val)) *
          TauCeti.qPochhammerInf ((u ^ 4) ^ (42 - i.val)) ((u ^ 4) ^ 34) =
        TauCeti.qPochhammerInf ((u ^ 4) ^ (8 - i.val)) ((u ^ 4) ^ 34) := by
    rw [TauCeti.qPochhammerInf_eq_mul_shift hu136 ((u ^ 4) ^ (8 - i.val))]
    congr 2
    rw [← pow_add]
    congr 1
    omega
  have hlim_eq :
      u ^ (2 * i.val + 1) * (1 - u ^ (4 * (8 - i.val))) *
          ((TauCeti.qPochhammerInf (a ^ 2 * Q ^ 3) (Q ^ 4) *
              TauCeti.qPochhammerInf (b ^ 2 * Q ^ 3) (Q ^ 4)) /
            (TauCeti.qPochhammerInf (a ^ 2 * Q) (Q ^ 4) *
              TauCeti.qPochhammerInf (b ^ 2 * Q) (Q ^ 4))) =
        XVal i u := by
    rw [haq3_eq, hbq3_eq, haq_eq, hbq_eq, hQ4_eq, XVal_def, XStar_def]
    rw [show u ^ (4 * (8 - i.val)) = (u ^ 4) ^ (8 - i.val) by rw [← pow_mul]]
    rw [mul_assoc, mul_div_assoc', ← hshift]
    ring
  rwa [hlim_eq] at hscaled

/-- Real-parameter corollary of `tendsto_convs_XContFract` matching the paper's fractional power
notation $q^{1/4}$ for real $q \in [0, 1)$. -/
theorem tendsto_convs_XContFract_real (i : Fin 8) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Filter.Tendsto (XContFract i ((q ^ ((1 : ℝ) / 4) : ℝ) : ℂ)).convs Filter.atTop
      (nhds (XReal i q)) := by
  have hu_nonneg : 0 ≤ q ^ ((1 : ℝ) / 4) := Real.rpow_nonneg hq0 _
  have hu_lt : q ^ ((1 : ℝ) / 4) < 1 := Real.rpow_lt_one hq0 hq1 (by norm_num)
  have hu_norm : ‖((q ^ ((1 : ℝ) / 4) : ℝ) : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg hu_nonneg]
    exact hu_lt
  rw [XReal_def]
  exact tendsto_convs_XContFract i hu_norm

/-- Equation (1.10): convergence of the order-34 continued fraction for $X_1(u^4)$. -/
theorem eq_1_10_X1 {u : ℂ} (hu : ‖u‖ < 1) :
    Filter.Tendsto (XContFract 0 u).convs Filter.atTop (nhds (X1 u)) :=
  tendsto_convs_XContFract 0 hu

/-- Equation (1.11): convergence of the order-34 continued fraction for $X_2(u^4)$. -/
theorem eq_1_11_X2 {u : ℂ} (hu : ‖u‖ < 1) :
    Filter.Tendsto (XContFract 1 u).convs Filter.atTop (nhds (X2 u)) :=
  tendsto_convs_XContFract 1 hu

/-- Equation (1.12): convergence of the order-34 continued fraction for $X_3(u^4)$. -/
theorem eq_1_12_X3 {u : ℂ} (hu : ‖u‖ < 1) :
    Filter.Tendsto (XContFract 2 u).convs Filter.atTop (nhds (X3 u)) :=
  tendsto_convs_XContFract 2 hu

/-- Equation (1.13): convergence of the order-34 continued fraction for $X_4(u^4)$. -/
theorem eq_1_13_X4 {u : ℂ} (hu : ‖u‖ < 1) :
    Filter.Tendsto (XContFract 3 u).convs Filter.atTop (nhds (X4 u)) :=
  tendsto_convs_XContFract 3 hu

/-- Equation (1.14): convergence of the order-34 continued fraction for $X_5(u^4)$. -/
theorem eq_1_14_X5 {u : ℂ} (hu : ‖u‖ < 1) :
    Filter.Tendsto (XContFract 4 u).convs Filter.atTop (nhds (X5 u)) :=
  tendsto_convs_XContFract 4 hu

/-- Equation (1.15): convergence of the order-34 continued fraction for $X_6(u^4)$. -/
theorem eq_1_15_X6 {u : ℂ} (hu : ‖u‖ < 1) :
    Filter.Tendsto (XContFract 5 u).convs Filter.atTop (nhds (X6 u)) :=
  tendsto_convs_XContFract 5 hu

/-- Equation (1.16): convergence of the order-34 continued fraction for $X_7(u^4)$. -/
theorem eq_1_16_X7 {u : ℂ} (hu : ‖u‖ < 1) :
    Filter.Tendsto (XContFract 6 u).convs Filter.atTop (nhds (X7 u)) :=
  tendsto_convs_XContFract 6 hu

/-- Equation (1.17): convergence of the order-34 continued fraction for $X_8(u^4)$. -/
theorem eq_1_17_X8 {u : ℂ} (hu : ‖u‖ < 1) :
    Filter.Tendsto (XContFract 7 u).convs Filter.atTop (nhds (X8 u)) :=
  tendsto_convs_XContFract 7 hu

/-! ### 4. Order-68 continued fractions $Y_1, \dots, Y_8$ (Eqs. (1.18)--(1.25)) -/

/-- Exact convergent-by-convergent scaling relation between `YContFract i q` and Ramanujan's
Entry 12 continued fraction at $a = q^{i+1}$, $b = q^{16-i}$, $Q = q^{17}$. -/
theorem convs_YContFract_eq (i : Fin 8) (q : ℂ) (n : ℕ) :
    (YContFract i q).convs n =
      q ^ (i.val + 1) * (1 - q ^ (15 - 2 * i.val)) *
        (QSeries.ramanujanEntry12ContFract
          (q ^ (i.val + 1)) (q ^ (16 - i.val)) (q ^ 17)).convs n := by
  have hi : i.val < 8 := i.isLt
  have hab : q ^ (i.val + 1) * q ^ (16 - i.val) = q ^ 17 := by
    rw [← pow_add]
    congr 1
    omega
  refine convs_eq_const_mul_of_scale_zero
    (c := q ^ (i.val + 1) * (1 - q ^ (15 - 2 * i.val)))
    (a₀ := 1) (b₀ := 1 - q ^ 17)
    (YContFract_h i q)
    (QSeries.ramanujanEntry12ContFract_h _ _ _)
    ?_ ?_ ?_ n
  · rw [YContFract_s_zero, mul_one]
  · rw [QSeries.ramanujanEntry12ContFract_s_get?_zero, hab]
  · intro m
    refine ⟨_, YContFract_s_succ i q m, ?_⟩
    rw [QSeries.ramanujanEntry12ContFract_s_get?_succ, hab]
    refine congrArg some (congrArg₂ GenContFract.Pair.mk ?_ ?_)
    · have hfac1 :
          q ^ (i.val + 1) - q ^ (16 - i.val) * (q ^ 17) ^ (2 * m + 1) =
            q ^ (i.val + 1) * (1 - q ^ (34 * m + (32 - 2 * i.val))) := by
        rw [← pow_mul, ← pow_add, mul_sub, mul_one, ← pow_add]
        congr 2
        omega
      have hfac2 :
          q ^ (16 - i.val) - q ^ (i.val + 1) * (q ^ 17) ^ (2 * m + 1) =
            q ^ (16 - i.val) * (1 - q ^ (34 * m + (2 * i.val + 2))) := by
        rw [← pow_mul, ← pow_add, mul_sub, mul_one, ← pow_add]
        congr 2
        omega
      rw [hfac1, hfac2, ← hab]
      ring
    · rw [← pow_mul, show 17 * (2 * (m + 1)) = 34 * (m + 1) by omega, add_comm]

/-- Uniform convergence theorem for the eight order-68 continued fractions $Y_1, \dots, Y_8$
(Eqs. (1.18)--(1.25)): for every `i : Fin 8` and every $q \in \mathbb{C}$ with
$\lVert q \rVert < 1$, the convergents of `YContFract i q` converge to `YVal i q`. -/
theorem tendsto_convs_YContFract (i : Fin 8) {q : ℂ} (hq : ‖q‖ < 1) :
    Filter.Tendsto (YContFract i q).convs Filter.atTop (nhds (YVal i q)) := by
  have hi : i.val < 8 := i.isLt
  set a : ℂ := q ^ (i.val + 1)
  set b : ℂ := q ^ (16 - i.val)
  set Q : ℂ := q ^ 17
  have hQ : ‖Q‖ < 1 := norm_pow_lt_one_of_pos hq (by decide)
  have hab_eq : a * b = q ^ 17 := by
    simp only [a, b, ← pow_add]
    congr 1
    omega
  have hab : ‖a * b‖ < 1 := hab_eq.symm ▸ hQ
  have haq_eq : a ^ 2 * Q = q ^ (19 + 2 * i.val) := by
    simp only [a, Q, ← pow_mul, ← pow_add]
    congr 1
    omega
  have hbq_eq : b ^ 2 * Q = q ^ (49 - 2 * i.val) := by
    simp only [b, Q, ← pow_mul, ← pow_add]
    congr 1
    omega
  have haq3_eq : a ^ 2 * Q ^ 3 = q ^ (53 + 2 * i.val) := by
    simp only [a, Q, ← pow_mul, ← pow_add]
    congr 1
    omega
  have hbq3_eq : b ^ 2 * Q ^ 3 = q ^ (83 - 2 * i.val) := by
    simp only [b, Q, ← pow_mul, ← pow_add]
    congr 1
    omega
  have hQ4_eq : Q ^ 4 = q ^ 68 := by
    simp only [Q, ← pow_mul]
  have hq68 : ‖q ^ 68‖ < 1 := norm_pow_lt_one_of_pos hq (by decide)
  have haq : ‖a ^ 2 * Q‖ < 1 := by
    rw [haq_eq]
    exact norm_pow_lt_one_of_pos hq (by omega)
  have hbq : ‖b ^ 2 * Q‖ < 1 := by
    rw [hbq_eq]
    exact norm_pow_lt_one_of_pos hq (by omega)
  have hentry := QSeries.tendsto_convs_ramanujanEntry12ContFract_of_norm_lt_one hQ hab haq hbq
  have hscaled := hentry.const_mul (q ^ (i.val + 1) * (1 - q ^ (15 - 2 * i.val)))
  have hconvs_eq :
      (fun n ↦ q ^ (i.val + 1) * (1 - q ^ (15 - 2 * i.val)) *
          (QSeries.ramanujanEntry12ContFract a b Q).convs n) =
        (YContFract i q).convs := by
    ext n
    exact (convs_YContFract_eq i q n).symm
  rw [hconvs_eq] at hscaled
  have hshift :
      (1 - q ^ (15 - 2 * i.val)) *
          TauCeti.qPochhammerInf (q ^ (83 - 2 * i.val)) (q ^ 68) =
        TauCeti.qPochhammerInf (q ^ (15 - 2 * i.val)) (q ^ 68) := by
    rw [TauCeti.qPochhammerInf_eq_mul_shift hq68 (q ^ (15 - 2 * i.val))]
    congr 2
    rw [← pow_add]
    congr 1
    omega
  have hlim_eq :
      q ^ (i.val + 1) * (1 - q ^ (15 - 2 * i.val)) *
          ((TauCeti.qPochhammerInf (a ^ 2 * Q ^ 3) (Q ^ 4) *
              TauCeti.qPochhammerInf (b ^ 2 * Q ^ 3) (Q ^ 4)) /
            (TauCeti.qPochhammerInf (a ^ 2 * Q) (Q ^ 4) *
              TauCeti.qPochhammerInf (b ^ 2 * Q) (Q ^ 4))) =
        YVal i q := by
    rw [haq3_eq, hbq3_eq, haq_eq, hbq_eq, hQ4_eq, YVal_def, YStar_def]
    rw [mul_assoc, mul_div_assoc', ← hshift]
    ring
  rwa [hlim_eq] at hscaled

/-- Equation (1.18): convergence of the order-68 continued fraction for $Y_1(q)$. -/
theorem eq_1_18_Y1 {q : ℂ} (hq : ‖q‖ < 1) :
    Filter.Tendsto (YContFract 0 q).convs Filter.atTop (nhds (Y1 q)) :=
  tendsto_convs_YContFract 0 hq

/-- Equation (1.19): convergence of the order-68 continued fraction for $Y_2(q)$. -/
theorem eq_1_19_Y2 {q : ℂ} (hq : ‖q‖ < 1) :
    Filter.Tendsto (YContFract 1 q).convs Filter.atTop (nhds (Y2 q)) :=
  tendsto_convs_YContFract 1 hq

/-- Equation (1.20): convergence of the order-68 continued fraction for $Y_3(q)$. -/
theorem eq_1_20_Y3 {q : ℂ} (hq : ‖q‖ < 1) :
    Filter.Tendsto (YContFract 2 q).convs Filter.atTop (nhds (Y3 q)) :=
  tendsto_convs_YContFract 2 hq

/-- Equation (1.21): convergence of the order-68 continued fraction for $Y_4(q)$. -/
theorem eq_1_21_Y4 {q : ℂ} (hq : ‖q‖ < 1) :
    Filter.Tendsto (YContFract 3 q).convs Filter.atTop (nhds (Y4 q)) :=
  tendsto_convs_YContFract 3 hq

/-- Equation (1.22): convergence of the order-68 continued fraction for $Y_5(q)$. -/
theorem eq_1_22_Y5 {q : ℂ} (hq : ‖q‖ < 1) :
    Filter.Tendsto (YContFract 4 q).convs Filter.atTop (nhds (Y5 q)) :=
  tendsto_convs_YContFract 4 hq

/-- Equation (1.23): convergence of the order-68 continued fraction for $Y_6(q)$. -/
theorem eq_1_23_Y6 {q : ℂ} (hq : ‖q‖ < 1) :
    Filter.Tendsto (YContFract 5 q).convs Filter.atTop (nhds (Y6 q)) :=
  tendsto_convs_YContFract 5 hq

/-- Equation (1.24): convergence of the order-68 continued fraction for $Y_7(q)$. -/
theorem eq_1_24_Y7 {q : ℂ} (hq : ‖q‖ < 1) :
    Filter.Tendsto (YContFract 6 q).convs Filter.atTop (nhds (Y7 q)) :=
  tendsto_convs_YContFract 6 hq

/-- Equation (1.25): convergence of the order-68 continued fraction for $Y_8(q)$. -/
theorem eq_1_25_Y8 {q : ℂ} (hq : ‖q‖ < 1) :
    Filter.Tendsto (YContFract 7 q).convs Filter.atTop (nhds (Y8 q)) :=
  tendsto_convs_YContFract 7 hq

/-! ### 5. Concrete non-vacuity witness -/

/-- Non-vacuity witness for the Section 1 continued fractions at $u = 1/2$ and $q = 1/2$:
both $X_1(1/16)$ and $Y_1(1/2)$ are nonzero and are the limits of `XContFract 0 (1 / 2)` and
`YContFract 0 (1 / 2)`, respectively. -/
theorem section_1_continued_fractions_witness :
    X1 (1 / 2 : ℂ) ≠ 0 ∧
    Filter.Tendsto (XContFract 0 (1 / 2 : ℂ)).convs Filter.atTop (nhds (X1 (1 / 2 : ℂ))) ∧
    Y1 (1 / 2 : ℂ) ≠ 0 ∧
    Filter.Tendsto (YContFract 0 (1 / 2 : ℂ)).convs Filter.atTop (nhds (Y1 (1 / 2 : ℂ))) := by
  have hh : ‖(1 / 2 : ℂ)‖ < 1 := by norm_num
  have hq4 : ‖(1 / 2 : ℂ) ^ 4‖ < 1 := norm_pow_lt_one_of_pos hh (by decide)
  have hq136 : ‖((1 / 2 : ℂ) ^ 4) ^ 34‖ < 1 := norm_pow_lt_one_of_pos hq4 (by decide)
  have hq68 : ‖(1 / 2 : ℂ) ^ 68‖ < 1 := norm_pow_lt_one_of_pos hh (by decide)
  have hX1_ne : X1 (1 / 2 : ℂ) ≠ 0 := by
    change XVal 0 (1 / 2 : ℂ) ≠ 0
    rw [XVal_def, XStar_def]
    exact mul_ne_zero (by norm_num)
      (div_ne_zero
        (mul_ne_zero
          (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq136
            (norm_pow_lt_one_of_pos hq4 (by decide)))
          (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq136
            (norm_pow_lt_one_of_pos hq4 (by decide))))
        (mul_ne_zero
          (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq136
            (norm_pow_lt_one_of_pos hq4 (by decide)))
          (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq136
            (norm_pow_lt_one_of_pos hq4 (by decide)))))
  have hY1_ne : Y1 (1 / 2 : ℂ) ≠ 0 := by
    change YVal 0 (1 / 2 : ℂ) ≠ 0
    rw [YVal_def, YStar_def]
    exact mul_ne_zero (by norm_num)
      (div_ne_zero
        (mul_ne_zero
          (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq68
            (norm_pow_lt_one_of_pos hh (by decide)))
          (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq68
            (norm_pow_lt_one_of_pos hh (by decide))))
        (mul_ne_zero
          (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq68
            (norm_pow_lt_one_of_pos hh (by decide)))
          (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq68
            (norm_pow_lt_one_of_pos hh (by decide)))))
  exact ⟨hX1_ne, eq_1_10_X1 hh, hY1_ne, eq_1_18_Y1 hh⟩

end Papers.arxiv_2605_28841
