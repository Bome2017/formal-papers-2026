module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yichuan Cao, Ruyong Feng, Yunfei Li, and
   Ruichen Qiu, "The Equivalence Problem for Generalized Airy Operators", arXiv:2607.00359 (v1),
   https://arxiv.org/abs/2607.00359. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_00359.DifferentialAction

/-!
# Logarithmic Derivatives, Bell Differential Polynomials, and Degree Obstructions

This module formalizes Section 3 of `arXiv:2607.00359v1`, establishing the valuation-theoretic
degree obstructions between equivalent generalized Airy operators of type $(n, m)$:

1. **Logarithmic derivatives and polynomial differences**:
   `one_le_addVal_dxDerivation_div` and `addVal_dxDerivation_div_eq_one_iff` prove that for any
   nonconstant Puiseux series $w$, $\mathrm{ord}_t(\delta(w)/w) \ge 1$ with equality if and only
   if $\mathrm{ord}_t(w) \ne 0$. `exists_aeval_add_sub_eq` establishes the first-order expansion
   $P(w + \Delta) - P(w) = n w^{n-1} \Delta + M$ with
   $\mathrm{ord}_t(M) > (n - 1)\mathrm{ord}_t(w) + \mathrm{ord}_t(\Delta)$ when
   $\mathrm{ord}_t(w) < 0$ and $\mathrm{ord}_t(\Delta) > \mathrm{ord}_t(w)$.
2. **Logarithmic contact order and Bell differential polynomials**:
   `contactOrder` defines
   $\mu_{z,\mathcal{T}} = \mathrm{ord}_t(\delta(\mathcal{T}(z))/\mathcal{T}(z) - \delta(z)/z)$
   and evaluates it when $\mathcal{T}(z) = z g$. `bellDiffPoly` and `bellDiffCorrection`
   formalize $B_j(u)$ and $C_j(u) = B_j(u) - u^j$, proving the operator expansion
   $\mathcal{L}(z)/z = \sum_{i=0}^n a_i B_i(\delta(z)/z)$ (`act_div_eq_sum_bellDiffPoly`) and the
   valuation estimates `mul_addVal_lt_addVal_bellDiffCorrection` and
   `lt_addVal_bellDiffCorrection_sub`.
3. **Minimal valuation terms and the degree obstruction theorem**:
   `minimalOrderInL2` decomposes $\mathcal{L}_2(\mathcal{T}(z))/\mathcal{T}(z)$ into
   $(Q_2 - Q_1) + (P_2(\alpha) - P_1(\alpha)) + (P_2(\beta) - P_2(\alpha)) + M$ with strictly
   larger remainder valuation, and `degree_obstruction` proves that for distinct equivalent
   generalized Airy operators of type $(n, m)$ ($nm \ne 0$), at least one of
   $ns = rm$, $n(s + \mu_{z,\mathcal{T}}) = (n - 1)m$, or $n\mu_{z,\mathcal{T}} = (n - 1 - r)m$
   holds, together with the forced cases when $P_1 = P_2$ or $Q_1 = Q_2$.

## Main declarations

- `one_le_addVal_dxDerivation_div`, `addVal_dxDerivation_div_eq_one_iff`: logarithmic derivative
  valuation bounds for nonconstant Puiseux series (Lemma 3.1).
- `exists_aeval_add_sub_eq`, `addVal_aeval_add_sub_eq`, `addVal_aeval_of_lt_zero`: valuation
  asymptotics of polynomial differences and evaluations at negative-order Puiseux series
  (Lemma 3.2).
- `contactOrder`, `contactOrder_def`, `contactOrder_eq_addVal_dxDerivation_div`: logarithmic
  contact order $\mu_{z,\mathcal{T}}$ (Definition 3.3).
- `bellDiffPoly`, `bellDiffPolyExt`, `bellDiffCorrection`, `act_div_eq_sum_bellDiffPoly`,
  `mul_addVal_lt_addVal_bellDiffCorrection`, `lt_addVal_bellDiffCorrection_sub`: Bell differential
  polynomials $B_j$, corrections $C_j$, operator expansion, and valuation estimates (Lemmas 3.4,
  3.5, and 3.6).
- `minimalOrderInL2`: decomposition and strict remainder bound for
  $\mathcal{L}_2(\mathcal{T}(z))/\mathcal{T}(z)$ (Lemma 3.7).
- `degree_obstruction`: main degree obstruction theorem for generalized Airy operators of type
  $(n, m)$ (Theorem 3.8).

## Source correspondence

In `equivalenceofAiryoperators.tex` (`arXiv:2607.00359v1`):

- Lemma 3.1, `\label{LM:logderivative}` (lines 518--548): `one_le_addVal_dxDerivation_div`,
  `addVal_dxDerivation_div_eq_one_iff`.
- Lemma 3.2, `\label{LM:order-polynomialdifference}` (lines 550--568): `exists_aeval_add_sub_eq`,
  `addVal_aeval_add_sub_eq`.
- Definition 3.3, `\label{DEF:contact_order}` (lines 570--581): `contactOrder`,
  `contactOrder_def`, `contactOrder_eq_addVal_dxDerivation_div`.
- Equations on lines 582--587: `bellDiffPoly`, `bellDiffPolyExt`, `bellDiffCorrection`.
- Lemma 3.4, `\label{LM:Bellformula}` (lines 588--605): `act_div_eq_sum_bellDiffPoly`.
- Lemma 3.5, `\label{LM:orderofBell1}` (lines 606--632): `mul_addVal_lt_addVal_bellDiffCorrection`.
- Lemma 3.6, `\label{LM:orderofBell2}` (lines 633--674): `lt_addVal_bellDiffCorrection_sub`.
- Lemma 3.7, `\label{LM:minimalorderinL2}` (lines 676--830): `minimalOrderInL2`.
- Theorem 3.8, `\label{THM:degreeobstruction}` (lines 833--888): `degree_obstruction`.
-/

public section

open scoped Polynomial

namespace Papers.arxiv_2607_00359

open RatFunc TauCeti.puiseuxField

/-! ### 1. Logarithmic derivatives of Puiseux series (Lemma 3.1) -/

section LogDerivative

variable {k : Type*} [Field k]

private theorem single_zero_eq_algebraMap (c : k) :
    single k 0 c = algebraMap k (TauCeti.puiseuxField k) c := by
  apply Subtype.ext
  simp [coe_single, HahnSeries.algebraMap_apply']

private theorem zero_le_addVal_algebraMap (c : k) :
    (0 : WithTop ℚ) ≤ addVal k (algebraMap k (TauCeti.puiseuxField k) c) := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · rw [← single_zero_eq_algebraMap, addVal_single 0 hc, WithTop.coe_zero]

private theorem addVal_algebraMap_smul_eq {c : k} (hc : c ≠ 0) (x : TauCeti.puiseuxField k) :
    addVal k (c • x) = addVal k x := by
  rw [Algebra.smul_def, AddValuation.map_mul, ← single_zero_eq_algebraMap, addVal_single 0 hc,
    WithTop.coe_zero, zero_add]

private theorem single_mul_single_puiseux (q₁ q₂ : ℚ) (a₁ a₂ : k) :
    single k q₁ a₁ * single k q₂ a₂ = single k (q₁ + q₂) (a₁ * a₂) := by
  apply Subtype.ext
  simp [coe_single, HahnSeries.single_mul_single]

section CharZeroLogDeriv

variable [CharZero k]

private theorem logDeriv_puiseux_decomp {w : TauCeti.puiseuxField k}
    (hw : w ∉ Set.range (algebraMap k (TauCeti.puiseuxField k))) :
    ∃ (lam : ℚ) (U : TauCeti.puiseuxField k),
      addVal k w = (lam : WithTop ℚ) ∧
      (0 : WithTop ℚ) < addVal k U ∧
      1 + U ≠ 0 ∧
      dxDerivation k w / w = single k 1 (-lam) + dxDerivation k U / (1 + U) := by
  have hw0 : w ≠ 0 := fun h0 ↦ hw ⟨0, by rw [map_zero, h0]⟩
  set wh : HahnSeries ℚ k := (w : HahnSeries ℚ k)
  have hwh0 : wh ≠ 0 := by simpa [wh] using hw0
  set lam : ℚ := wh.order
  set c : k := wh.coeff lam
  have hc0 : c ≠ 0 := by
    dsimp only [c, lam]
    rw [← HahnSeries.leadingCoeff_eq]
    exact HahnSeries.leadingCoeff_ne_zero.mpr hwh0
  have hord_w : addVal k w = (lam : WithTop ℚ) := by
    rw [addVal_apply, ← HahnSeries.order_eq_orderTop_of_ne_zero hwh0]
  set U : TauCeti.puiseuxField k := single k (-lam) c⁻¹ * w - 1
  have hU_coeff_le : ∀ q ≤ (0 : ℚ), (U : HahnSeries ℚ k).coeff q = 0 := by
    intro q hq
    have hmul_coeff :
        ((single k (-lam) c⁻¹ * w : TauCeti.puiseuxField k) : HahnSeries ℚ k).coeff q =
          c⁻¹ * wh.coeff (q + lam) := by
      rw [MulMemClass.coe_mul, coe_single, HahnSeries.coeff_single_mul, sub_neg_eq_add]
    rcases lt_or_eq_of_le hq with hlt | rfl
    · have hwh_q : wh.coeff (q + lam) = 0 :=
        HahnSeries.coeff_eq_zero_of_lt_order (by linarith)
      have h1_q : (1 : HahnSeries ℚ k).coeff q = 0 := by
        rw [← HahnSeries.single_zero_one, HahnSeries.coeff_single_of_ne (ne_of_lt hlt)]
      simp only [U, AddSubgroupClass.coe_sub, HahnSeries.coeff_sub, hmul_coeff, hwh_q, mul_zero,
        OneMemClass.coe_one, h1_q, sub_self]
    · have h1_0 : (1 : HahnSeries ℚ k).coeff 0 = 1 := by
        rw [← HahnSeries.single_zero_one, HahnSeries.coeff_single_same]
      simp only [U, AddSubgroupClass.coe_sub, HahnSeries.coeff_sub, hmul_coeff, zero_add,
        OneMemClass.coe_one, h1_0]
      dsimp only [c]
      rw [inv_mul_cancel₀ hc0, sub_self]
  have hU_pos : (0 : WithTop ℚ) < addVal k U := by
    rcases eq_or_ne U 0 with hU0 | hU_ne
    · rw [hU0, AddValuation.map_zero (addVal k), ← WithTop.coe_zero]
      exact WithTop.coe_lt_top 0
    · set Uh : HahnSeries ℚ k := (U : HahnSeries ℚ k)
      have hUh0 : Uh ≠ 0 := by simpa [Uh] using hU_ne
      have hlead : Uh.coeff Uh.order ≠ 0 := by
        rw [← HahnSeries.leadingCoeff_eq]
        exact HahnSeries.leadingCoeff_ne_zero.mpr hUh0
      have horder_pos : (0 : ℚ) < Uh.order := by
        by_contra! hle
        exact hlead (hU_coeff_le Uh.order hle)
      rw [addVal_apply, ← HahnSeries.order_eq_orderTop_of_ne_zero hUh0, ← WithTop.coe_zero,
        WithTop.coe_lt_coe]
      exact horder_pos
  have h1U_ne : 1 + U ≠ 0 := by
    intro h0
    have hU_eq : U = -1 := eq_neg_of_add_eq_zero_right h0
    have hval : addVal k U = 0 := by
      rw [hU_eq, AddValuation.map_neg, AddValuation.map_one (addVal k)]
    rw [hval] at hU_pos
    exact lt_irrefl _ hU_pos
  have hsingle_ne : single k lam c ≠ 0 := mt single_eq_zero_iff.mp hc0
  have hinv_prod : single k lam c * single k (-lam) c⁻¹ = 1 := by
    rw [single_mul_single_puiseux, add_neg_cancel, mul_inv_cancel₀ hc0,
      single_zero_eq_algebraMap, map_one]
  have hw_fac : w = single k lam c * (1 + U) := by
    dsimp only [U]
    rw [add_sub_cancel, ← mul_assoc, hinv_prod, one_mul]
  have hdx_1U : dxDerivation k (1 + U) = dxDerivation k U := by
    rw [map_add, Derivation.map_one_eq_zero, zero_add]
  have hdx_single_div :
      dxDerivation k (single k lam c) / single k lam c = single k 1 (-lam) := by
    rw [dxDerivation_single, div_eq_mul_inv, inv_single, single_mul_single_puiseux,
      Rat.smul_def]
    congr 1
    · ring
    · rw [mul_assoc, mul_inv_cancel₀ hc0, mul_one, Rat.cast_neg]
  have hdiv : dxDerivation k w / w = single k 1 (-lam) + dxDerivation k U / (1 + U) := by
    conv_lhs => rw [hw_fac]
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, hdx_1U,
      show (single k lam c * dxDerivation k U + (1 + U) * dxDerivation k (single k lam c)) /
          (single k lam c * (1 + U)) =
        dxDerivation k (single k lam c) / single k lam c + dxDerivation k U / (1 + U) by
          field_simp [hsingle_ne, h1U_ne]
          ring,
      hdx_single_div]
  exact ⟨lam, U, hord_w, hU_pos, h1U_ne, hdiv⟩

/-- **Lemma 3.1 (`\label{LM:logderivative}`, lower bound)**: for every nonconstant Puiseux series
$w \in \bigcup_{r \ge 1} k((t^{1/r})) \setminus k$, the logarithmic derivative $\delta(w)/w$ has
$t$-adic valuation at least $1$. -/
theorem one_le_addVal_dxDerivation_div {w : TauCeti.puiseuxField k}
    (hw : w ∉ Set.range (algebraMap k (TauCeti.puiseuxField k))) :
    (1 : WithTop ℚ) ≤ addVal k (dxDerivation k w / w) := by
  obtain ⟨lam, U, _, hU_pos, h1U_ne, hdiv⟩ := logDeriv_puiseux_decomp hw
  have h1U_val : addVal k (1 + U) = 0 := by
    have hlt : addVal k (1 : TauCeti.puiseuxField k) < addVal k U := by simpa using hU_pos
    simpa using AddValuation.map_add_eq_of_lt_left (addVal k) hlt
  have hdxU_gt : (1 : WithTop ℚ) < addVal k (dxDerivation k U / (1 + U)) := by
    have hmul : addVal k (dxDerivation k U / (1 + U)) + addVal k (1 + U) =
        addVal k (dxDerivation k U) := by
      rw [← AddValuation.map_mul, div_mul_cancel₀ _ h1U_ne]
    rw [h1U_val, add_zero] at hmul
    rw [hmul]
    calc
      (1 : WithTop ℚ) = (0 : WithTop ℚ) + 1 := (zero_add 1).symm
      _ < addVal k U + 1 := WithTop.add_lt_add_right WithTop.one_ne_top hU_pos
      _ ≤ addVal k (dxDerivation k U) := addVal_add_one_le_addVal_dxDerivation U
  have hterm1 : (1 : WithTop ℚ) ≤ addVal k (single k 1 (-lam)) := by
    rcases eq_or_ne lam 0 with rfl | hlam
    · simp
    · rw [addVal_single 1 (neg_ne_zero.mpr (Rat.cast_ne_zero.mpr hlam))]
      rfl
  rw [hdiv]
  exact (le_min hterm1 hdxU_gt.le).trans (AddValuation.map_add (addVal k) _ _)

/-- **Lemma 3.1 (`\label{LM:logderivative}`, equality criterion)**: for a nonconstant Puiseux
series $w \notin k$, $\mathrm{ord}_t(\delta(w)/w) = 1$ if and only if $\mathrm{ord}_t(w) \ne 0$. -/
theorem addVal_dxDerivation_div_eq_one_iff {w : TauCeti.puiseuxField k}
    (hw : w ∉ Set.range (algebraMap k (TauCeti.puiseuxField k))) :
    addVal k (dxDerivation k w / w) = (1 : WithTop ℚ) ↔ addVal k w ≠ 0 := by
  obtain ⟨lam, U, hord_w, hU_pos, h1U_ne, hdiv⟩ := logDeriv_puiseux_decomp hw
  have h1U_val : addVal k (1 + U) = 0 := by
    have hlt : addVal k (1 : TauCeti.puiseuxField k) < addVal k U := by simpa using hU_pos
    simpa using AddValuation.map_add_eq_of_lt_left (addVal k) hlt
  have hdxU_gt : (1 : WithTop ℚ) < addVal k (dxDerivation k U / (1 + U)) := by
    have hmul : addVal k (dxDerivation k U / (1 + U)) + addVal k (1 + U) =
        addVal k (dxDerivation k U) := by
      rw [← AddValuation.map_mul, div_mul_cancel₀ _ h1U_ne]
    rw [h1U_val, add_zero] at hmul
    rw [hmul]
    calc
      (1 : WithTop ℚ) = (0 : WithTop ℚ) + 1 := (zero_add 1).symm
      _ < addVal k U + 1 := WithTop.add_lt_add_right WithTop.one_ne_top hU_pos
      _ ≤ addVal k (dxDerivation k U) := addVal_add_one_le_addVal_dxDerivation U
  have hord_ne : addVal k w ≠ 0 ↔ lam ≠ 0 := by
    rw [hord_w, ← WithTop.coe_zero, ne_eq, WithTop.coe_inj]
  rw [hord_ne]
  refine ⟨fun h1 hlam ↦ ?_, fun hlam ↦ ?_⟩
  · subst hlam
    rw [hdiv, Rat.cast_zero, neg_zero] at h1
    have hs0 : single k 1 (0 : k) = 0 := single_eq_zero_iff.mpr rfl
    rw [hs0, zero_add] at h1
    exact ne_of_gt hdxU_gt h1
  · have hs_val : addVal k (single k 1 (-lam)) = (1 : WithTop ℚ) := by
      rw [addVal_single 1 (neg_ne_zero.mpr (Rat.cast_ne_zero.mpr hlam))]
      rfl
    have hlt : addVal k (single k 1 (-lam)) < addVal k (dxDerivation k U / (1 + U)) := by
      rwa [hs_val]
    rw [hdiv, AddValuation.map_add_eq_of_lt_left (addVal k) hlt, hs_val]

end CharZeroLogDeriv

end LogDerivative

/-! ### 2. Order of polynomial differences (Lemma 3.2) -/

section PolynomialDifference

variable {k : Type*} [Field k]

private theorem add_pow_sub_pow_eq_sum (w Δ : TauCeti.puiseuxField k) (j : ℕ) :
    (w + Δ) ^ j - w ^ j =
      ∑ i ∈ Finset.range j, (j.choose i : k) • (w ^ i * Δ ^ (j - i)) := by
  rw [add_pow, Finset.sum_range_succ]
  simp only [Nat.choose_self, Nat.sub_self, pow_zero, mul_one, Nat.cast_one, add_sub_cancel_right]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Algebra.smul_def, map_natCast, mul_comm]

private theorem addVal_pow_mul_eq (w Δ : TauCeti.puiseuxField k) (m : ℕ) :
    addVal k (w ^ m * Δ) = m • addVal k w + addVal k Δ := by
  rw [AddValuation.map_mul, AddValuation.map_pow]

/-- **Lemma 3.2 (`\label{LM:order-polynomialdifference}`)**: for any monic polynomial $P \in k[X]$
of degree $n$ and Puiseux series $w, \Delta$ with $\mathrm{ord}_t(w) < 0$,
$\mathrm{ord}_t(w) < \mathrm{ord}_t(\Delta)$, and $\Delta \ne 0$, one has
$P(w + \Delta) - P(w) = n w^{n-1} \Delta + M$ with
$\mathrm{ord}_t(M) > (n - 1)\mathrm{ord}_t(w) + \mathrm{ord}_t(\Delta)$. -/
theorem exists_aeval_add_sub_eq {P : k[X]} {n : ℕ} (hP : P.Monic)
    (hPn : P.degree = (n : WithBot ℕ)) {w Δ : TauCeti.puiseuxField k}
    (hw : addVal k w < 0) (hΔ : addVal k w < addVal k Δ) (hΔ0 : Δ ≠ 0) :
    ∃ M : TauCeti.puiseuxField k,
      Polynomial.aeval (w + Δ) P - Polynomial.aeval w P =
        (n : k) • (w ^ (n - 1) * Δ) + M ∧
      (n - 1) • addVal k w + addVal k Δ < addVal k M := by
  obtain ⟨rw, hrw'⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt hw)
  obtain ⟨rΔ, hrΔ'⟩ := WithTop.ne_top_iff_exists.mp ((AddValuation.ne_top_iff (addVal k)).mpr hΔ0)
  have hrw : addVal k w = (rw : WithTop ℚ) := hrw'.symm
  have hrΔ : addVal k Δ = (rΔ : WithTop ℚ) := hrΔ'.symm
  have hrw_neg : rw < 0 := by
    rw [hrw, ← WithTop.coe_zero, WithTop.coe_lt_coe] at hw
    exact hw
  have hrw_lt_rΔ : rw < rΔ := by
    rw [hrw, hrΔ, WithTop.coe_lt_coe] at hΔ
    exact hΔ
  have hPdeg : P.natDegree = n := Polynomial.natDegree_eq_of_degree_eq_some hPn
  let thresh : WithTop ℚ := (n - 1) • addVal k w + addVal k Δ
  have hthresh_eq : thresh = ((((n - 1 : ℕ) : ℚ) * rw + rΔ : ℚ) : WithTop ℚ) := by
    simp only [thresh, hrw, hrΔ, ← WithTop.coe_nsmul, nsmul_eq_mul, ← WithTop.coe_add]
  have hthresh_lt_top : thresh < ⊤ := by
    rw [hthresh_eq]
    exact WithTop.coe_lt_top _
  let M : TauCeti.puiseuxField k :=
    Polynomial.aeval (w + Δ) P - Polynomial.aeval w P - (n : k) • (w ^ (n - 1) * Δ)
  refine ⟨M, by simp [M], ?_⟩
  have hP_expand :
      Polynomial.aeval (w + Δ) P - Polynomial.aeval w P =
        ((w + Δ) ^ n - w ^ n) +
          ∑ j ∈ Finset.range n,
            algebraMap k (TauCeti.puiseuxField k) (P.coeff j) * ((w + Δ) ^ j - w ^ j) := by
    have has : P = ∑ j ∈ Finset.range (n + 1), Polynomial.monomial j (P.coeff j) := by
      rw [← hPdeg]
      exact Polynomial.as_sum_range P
    conv_lhs => rw [has, map_sum, map_sum, ← Finset.sum_sub_distrib, Finset.sum_range_succ,
      add_comm]
    simp only [Polynomial.aeval_monomial, ← mul_sub]
    have hcoeff_n : P.coeff n = 1 := by
      rw [← hPdeg, Polynomial.coeff_natDegree, hP.leadingCoeff]
    rw [hcoeff_n, map_one, one_mul]
  have hlow_gt :
      thresh <
        addVal k
          (∑ j ∈ Finset.range n,
            algebraMap k (TauCeti.puiseuxField k) (P.coeff j) * ((w + Δ) ^ j - w ^ j)) := by
    refine AddValuation.map_lt_sum' (addVal k) hthresh_lt_top fun j hj ↦ ?_
    have hj_lt : j < n := Finset.mem_range.mp hj
    rw [AddValuation.map_mul, add_pow_sub_pow_eq_sum]
    have hsum_gt :
        thresh < addVal k (∑ i ∈ Finset.range j, (j.choose i : k) • (w ^ i * Δ ^ (j - i))) := by
      refine AddValuation.map_lt_sum' (addVal k) hthresh_lt_top fun i hi ↦ ?_
      have hi_lt : i < j := Finset.mem_range.mp hi
      have hterm_ge : i • addVal k w + (j - i) • addVal k Δ ≤
          addVal k ((j.choose i : k) • (w ^ i * Δ ^ (j - i))) := by
        rw [Algebra.smul_def, AddValuation.map_mul, AddValuation.map_mul, AddValuation.map_pow,
          AddValuation.map_pow]
        exact le_add_of_nonneg_of_le (zero_le_addVal_algebraMap _) le_rfl
      refine lt_of_lt_of_le ?_ hterm_ge
      rw [hthresh_eq, hrw, hrΔ, ← WithTop.coe_nsmul, ← WithTop.coe_nsmul, nsmul_eq_mul,
        nsmul_eq_mul, ← WithTop.coe_add, WithTop.coe_lt_coe]
      have hji_ge : (1 : ℚ) ≤ ((j - i : ℕ) : ℚ) := by exact_mod_cast (by omega : 1 ≤ j - i)
      have hj_le : ((j : ℕ) : ℚ) ≤ ((n - 1 : ℕ) : ℚ) := by exact_mod_cast (by omega : j ≤ n - 1)
      have hdiff_pos : 0 < rΔ - rw := sub_pos.mpr hrw_lt_rΔ
      have hid : ((i : ℕ) : ℚ) * rw + ((j - i : ℕ) : ℚ) * rΔ =
          ((j : ℕ) : ℚ) * rw + ((j - i : ℕ) : ℚ) * (rΔ - rw) := by
        have hcast : ((j : ℕ) : ℚ) = ((i : ℕ) : ℚ) + ((j - i : ℕ) : ℚ) := by
          exact_mod_cast (Nat.add_sub_of_le hi_lt.le).symm
        rw [hcast]
        ring
      rw [hid]
      nlinarith
    calc
      thresh < addVal k (∑ i ∈ Finset.range j, (j.choose i : k) • (w ^ i * Δ ^ (j - i))) :=
        hsum_gt
      _ = 0 + addVal k (∑ i ∈ Finset.range j, (j.choose i : k) • (w ^ i * Δ ^ (j - i))) :=
        (zero_add _).symm
      _ ≤ addVal k (algebraMap k (TauCeti.puiseuxField k) (P.coeff j)) +
            addVal k (∑ i ∈ Finset.range j, (j.choose i : k) • (w ^ i * Δ ^ (j - i))) :=
        add_le_add_left (zero_le_addVal_algebraMap _) _
  have htop_gt : thresh < addVal k ((w + Δ) ^ n - w ^ n - (n : k) • (w ^ (n - 1) * Δ)) := by
    cases n with
    | zero =>
      simp only [pow_zero, sub_self, Nat.cast_zero, zero_smul]
      rw [AddValuation.map_zero (addVal k)]
      exact hthresh_lt_top
    | succ m =>
      rw [add_pow_sub_pow_eq_sum, Finset.sum_range_succ, Nat.choose_succ_self_right,
        Nat.add_sub_cancel_left, pow_one, Nat.add_sub_cancel_right, add_sub_cancel_right]
      refine AddValuation.map_lt_sum' (addVal k) hthresh_lt_top fun i hi ↦ ?_
      have hi_lt : i < m := Finset.mem_range.mp hi
      have hterm_ge : i • addVal k w + (m + 1 - i) • addVal k Δ ≤
          addVal k (((m + 1).choose i : k) • (w ^ i * Δ ^ (m + 1 - i))) := by
        rw [Algebra.smul_def, AddValuation.map_mul, AddValuation.map_mul, AddValuation.map_pow,
          AddValuation.map_pow]
        exact le_add_of_nonneg_of_le (zero_le_addVal_algebraMap _) le_rfl
      refine lt_of_lt_of_le ?_ hterm_ge
      rw [hthresh_eq, Nat.add_sub_cancel_right, hrw, hrΔ, ← WithTop.coe_nsmul,
        ← WithTop.coe_nsmul, nsmul_eq_mul, nsmul_eq_mul, ← WithTop.coe_add, WithTop.coe_lt_coe]
      have hmi_ge : (2 : ℚ) ≤ ((m + 1 - i : ℕ) : ℚ) := by
        exact_mod_cast (by omega : 2 ≤ m + 1 - i)
      have hdiff_pos : 0 < rΔ - rw := sub_pos.mpr hrw_lt_rΔ
      have hid : ((i : ℕ) : ℚ) * rw + ((m + 1 - i : ℕ) : ℚ) * rΔ =
          ((m : ℕ) : ℚ) * rw + rΔ + (((m + 1 - i : ℕ) : ℚ) - 1) * (rΔ - rw) := by
        have hcast : ((m : ℕ) : ℚ) + 1 = ((i : ℕ) : ℚ) + ((m + 1 - i : ℕ) : ℚ) := by
          exact_mod_cast (Nat.add_sub_of_le (by omega : i ≤ m + 1)).symm
        linear_combination -rw * hcast
      rw [hid]
      nlinarith
  have hM_eq :
      M = ((w + Δ) ^ n - w ^ n - (n : k) • (w ^ (n - 1) * Δ)) +
        ∑ j ∈ Finset.range n,
          algebraMap k (TauCeti.puiseuxField k) (P.coeff j) * ((w + Δ) ^ j - w ^ j) := by
    dsimp only [M]
    rw [hP_expand]
    abel
  rw [hM_eq]
  exact AddValuation.map_lt_add (addVal k) htop_gt hlow_gt

/-- Valuation of $P(w + \Delta) - P(w)$ for a monic polynomial $P$ of positive degree $n$ in
characteristic zero when $\mathrm{ord}_t(w) < 0$, $\mathrm{ord}_t(w) < \mathrm{ord}_t(\Delta)$,
and $\Delta \ne 0$. -/
theorem addVal_aeval_add_sub_eq [CharZero k] {P : k[X]} {n : ℕ} (hP : P.Monic)
    (hPn : P.degree = (n : WithBot ℕ)) (hn : n ≠ 0) {w Δ : TauCeti.puiseuxField k}
    (hw : addVal k w < 0) (hΔ : addVal k w < addVal k Δ) (hΔ0 : Δ ≠ 0) :
    addVal k (Polynomial.aeval (w + Δ) P - Polynomial.aeval w P) =
      (n - 1) • addVal k w + addVal k Δ := by
  obtain ⟨M, hdecomp, hM⟩ := exists_aeval_add_sub_eq hP hPn hw hΔ hΔ0
  have hn_ne : (n : k) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hlead_val : addVal k ((n : k) • (w ^ (n - 1) * Δ)) = (n - 1) • addVal k w + addVal k Δ := by
    rw [addVal_algebraMap_smul_eq hn_ne, addVal_pow_mul_eq]
  rw [hdecomp, AddValuation.map_add_eq_of_lt_left (addVal k) (hlead_val ▸ hM), hlead_val]

/-- Evaluating any nonzero polynomial $R \in k[X]$ of degree $r$ at a Puiseux series $\alpha$ with
$\mathrm{ord}_t(\alpha) < 0$ yields $t$-adic valuation $r \, \mathrm{ord}_t(\alpha)$. -/
theorem addVal_aeval_of_lt_zero {R : k[X]} {r : ℕ} (hR : R.degree = (r : WithBot ℕ))
    {α : TauCeti.puiseuxField k} (hα : addVal k α < 0) :
    addVal k (Polynomial.aeval α R) = r • addVal k α := by
  have hR0 : R ≠ 0 := fun h0 ↦ by simp [h0] at hR
  have hdeg : R.natDegree = r := Polynomial.natDegree_eq_of_degree_eq_some hR
  obtain ⟨rα, hrα'⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt hα)
  have hrα : addVal k α = (rα : WithTop ℚ) := hrα'.symm
  have hrα_neg : rα < 0 := by
    rw [hrα, ← WithTop.coe_zero, WithTop.coe_lt_coe] at hα
    exact hα
  have hlc : R.coeff r ≠ 0 := by
    rw [← hdeg]
    exact Polynomial.leadingCoeff_ne_zero.mpr hR0
  have hsplit :
      Polynomial.aeval α R =
        (R.coeff r) • (α ^ r) + ∑ i ∈ Finset.range r, (R.coeff i) • (α ^ i) := by
    rw [Polynomial.aeval_eq_sum_range, hdeg, Finset.sum_range_succ, add_comm]
  have hlead_val : addVal k ((R.coeff r) • (α ^ r)) = r • addVal k α := by
    rw [addVal_algebraMap_smul_eq hlc, AddValuation.map_pow]
  have htail_gt : r • addVal k α < addVal k (∑ i ∈ Finset.range r, (R.coeff i) • (α ^ i)) := by
    have hlt_top : r • addVal k α < ⊤ := by
      rw [hrα, ← WithTop.coe_nsmul]
      exact WithTop.coe_lt_top _
    refine AddValuation.map_lt_sum' (addVal k) hlt_top fun i hi ↦ ?_
    have hi_lt : (i : ℚ) < (r : ℚ) := Nat.cast_lt.mpr (Finset.mem_range.mp hi)
    rw [Algebra.smul_def, AddValuation.map_mul, AddValuation.map_pow, hrα,
      ← WithTop.coe_nsmul, ← WithTop.coe_nsmul, nsmul_eq_mul, nsmul_eq_mul]
    calc
      (((r : ℚ) * rα : ℚ) : WithTop ℚ) < (((i : ℚ) * rα : ℚ) : WithTop ℚ) :=
        WithTop.coe_lt_coe.mpr (mul_lt_mul_of_neg_right hi_lt hrα_neg)
      _ = 0 + (((i : ℚ) * rα : ℚ) : WithTop ℚ) := (zero_add _).symm
      _ ≤ addVal k (algebraMap k (TauCeti.puiseuxField k) (R.coeff i)) +
            (((i : ℚ) * rα : ℚ) : WithTop ℚ) :=
        add_le_add_left (zero_le_addVal_algebraMap _) _
  rw [hsplit, AddValuation.map_add_eq_of_lt_left (addVal k) (hlead_val ▸ htail_gt), hlead_val]

end PolynomialDifference

/-! ### 3. Logarithmic contact order (Definition 3.3) -/

section ContactOrder

variable {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]

/-- **Definition 3.3 (`\label{DEF:contact_order}`)**: the logarithmic contact order
$\mu_{z,\mathcal{T}} = \mathrm{ord}_t\!\left(\frac{\delta(\mathcal{T}(z))}{\mathcal{T}(z)} -
\frac{\delta z}{z}\right)$ of $z \in \mathrm{ExpDiffExt}\; k$ with respect to
$\mathcal{T} \in k(x)[\partial]$. -/
@[expose] noncomputable def contactOrder (T : DiffOp k) (z : ExpDiffExt k) : WithTop ℚ :=
  ExpDiffExt.ordT k
    (ExpDiffExt.derivation k (ExpDiffExt.act T z) / ExpDiffExt.act T z -
      ExpDiffExt.derivation k z / z)

/-- Definitional unfolding of `contactOrder`. -/
theorem contactOrder_def (T : DiffOp k) (z : ExpDiffExt k) :
    contactOrder T z =
      ExpDiffExt.ordT k
        (ExpDiffExt.derivation k (ExpDiffExt.act T z) / ExpDiffExt.act T z -
          ExpDiffExt.derivation k z / z) :=
  rfl

/-- When $\mathcal{T}(z) = z g$ with $z \ne 0$ and $g \in \mathrm{puiseuxField}\; k$ nonzero,
the logarithmic contact order $\mu_{z,\mathcal{T}}$ equals $\mathrm{ord}_t(\delta(g)/g)$. -/
theorem contactOrder_eq_addVal_dxDerivation_div {T : DiffOp k} {z : ExpDiffExt k} (hz : z ≠ 0)
    {g : TauCeti.puiseuxField k} (hg : g ≠ 0)
    (hTz : ExpDiffExt.act T z = z * algebraMap (TauCeti.puiseuxField k) (ExpDiffExt k) g) :
    contactOrder T z = addVal k (dxDerivation k g / g) := by
  have hG : algebraMap (TauCeti.puiseuxField k) (ExpDiffExt k) g ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap (TauCeti.puiseuxField k) (ExpDiffExt k)).injective).mpr hg
  have hdiff :
      ExpDiffExt.derivation k (ExpDiffExt.act T z) / ExpDiffExt.act T z -
          ExpDiffExt.derivation k z / z =
        algebraMap (TauCeti.puiseuxField k) (ExpDiffExt k) (dxDerivation k g / g) := by
    rw [hTz, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
      ExpDiffExt.derivation_algebraMap_puiseux, map_div₀]
    field_simp [hz, hG]
    ring
  rw [contactOrder_def, hdiff, ExpDiffExt.ordT_algebraMap_puiseux]

/-- Specialization of `contactOrder_eq_addVal_dxDerivation_div` to an exponential-Puiseux product
$z = \exp(\int \eta\,dx) h$ with $h \ne 0$. -/
theorem contactOrder_expInt_mul_eq_addVal_dxDerivation_div {T : DiffOp k}
    {η h g : TauCeti.puiseuxField k} (hh : h ≠ 0) (hg : g ≠ 0)
    (hTz :
      ExpDiffExt.act T
          (ExpDiffExt.expInt η * algebraMap (TauCeti.puiseuxField k) (ExpDiffExt k) h) =
        (ExpDiffExt.expInt η * algebraMap (TauCeti.puiseuxField k) (ExpDiffExt k) h) *
          algebraMap (TauCeti.puiseuxField k) (ExpDiffExt k) g) :
    contactOrder T
        (ExpDiffExt.expInt η * algebraMap (TauCeti.puiseuxField k) (ExpDiffExt k) h) =
      addVal k (dxDerivation k g / g) := by
  have hz : ExpDiffExt.expInt η * algebraMap (TauCeti.puiseuxField k) (ExpDiffExt k) h ≠ 0 :=
    mul_ne_zero (ExpDiffExt.expInt_ne_zero η)
      ((map_ne_zero_iff _ (algebraMap (TauCeti.puiseuxField k) (ExpDiffExt k)).injective).mpr hh)
  exact contactOrder_eq_addVal_dxDerivation_div hz hg hTz

end ContactOrder

/-! ### 4. Bell differential polynomials and valuation bounds (Lemmas 3.4, 3.5, 3.6) -/

section BellPolynomials

section PuiseuxBell

variable {k : Type*} [Field k] [CharZero k]

/-- The $j$-th Bell differential polynomial $B_j(u)$ on `TauCeti.puiseuxField k`, defined
recursively by $B_0(u) = 1$ and $B_{j+1}(u) = \delta(B_j(u)) + u B_j(u)$. -/
@[expose] noncomputable def bellDiffPoly : ℕ → TauCeti.puiseuxField k → TauCeti.puiseuxField k
  | 0, _ => 1
  | j + 1, u => dxDerivation k (bellDiffPoly j u) + u * bellDiffPoly j u

@[simp, grind =]
theorem bellDiffPoly_zero (u : TauCeti.puiseuxField k) : bellDiffPoly 0 u = 1 := rfl

@[simp, grind =]
theorem bellDiffPoly_succ (j : ℕ) (u : TauCeti.puiseuxField k) :
    bellDiffPoly (j + 1) u = dxDerivation k (bellDiffPoly j u) + u * bellDiffPoly j u := rfl

/-- First Bell differential polynomial: $B_1(u) = u$. -/
@[grind =]
theorem bellDiffPoly_one (u : TauCeti.puiseuxField k) : bellDiffPoly 1 u = u := by
  rw [bellDiffPoly_succ, bellDiffPoly_zero, Derivation.map_one_eq_zero, zero_add, mul_one]

/-- The Bell correction polynomial $C_j(u) = B_j(u) - u^j$ on `TauCeti.puiseuxField k`. -/
@[expose] noncomputable def bellDiffCorrection (j : ℕ) (u : TauCeti.puiseuxField k) :
    TauCeti.puiseuxField k :=
  bellDiffPoly j u - u ^ j

/-- Definitional unfolding of `bellDiffCorrection`. -/
theorem bellDiffCorrection_def (j : ℕ) (u : TauCeti.puiseuxField k) :
    bellDiffCorrection j u = bellDiffPoly j u - u ^ j := rfl

@[simp, grind =]
theorem bellDiffCorrection_zero (u : TauCeti.puiseuxField k) :
    bellDiffCorrection 0 u = 0 := by
  simp [bellDiffCorrection_def]

@[simp, grind =]
theorem bellDiffCorrection_one (u : TauCeti.puiseuxField k) :
    bellDiffCorrection 1 u = 0 := by
  simp [bellDiffCorrection_def]

/-- Inductive recurrence $C_{j+1}(u) = \delta(u^j) + \delta(C_j(u)) + u C_j(u)$ for the Bell
correction polynomials. -/
theorem bellDiffCorrection_succ (j : ℕ) (u : TauCeti.puiseuxField k) :
    bellDiffCorrection (j + 1) u =
      dxDerivation k (u ^ j) + dxDerivation k (bellDiffCorrection j u) +
        u * bellDiffCorrection j u := by
  have hB : bellDiffPoly j u = u ^ j + bellDiffCorrection j u := by
    rw [bellDiffCorrection_def]
    ring
  rw [bellDiffCorrection_def, bellDiffPoly_succ, hB, map_add, mul_add, ← pow_succ']
  ring

/-- **Lemma 3.5 (`\label{LM:orderofBell1}`)**: if $\mathrm{ord}_t(w) < 1$, then
$\mathrm{ord}_t(C_j(w)) > j \, \mathrm{ord}_t(w)$ for every $j \in \mathbb{N}$. -/
theorem mul_addVal_lt_addVal_bellDiffCorrection {w : TauCeti.puiseuxField k}
    (hw : addVal k w < 1) (j : ℕ) :
    j • addVal k w < addVal k (bellDiffCorrection j w) := by
  obtain ⟨rw, hrw'⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt hw)
  have hrw : addVal k w = (rw : WithTop ℚ) := hrw'.symm
  have hrw_lt_one : rw < 1 := by
    rw [hrw, ← WithTop.coe_one, WithTop.coe_lt_coe] at hw
    exact hw
  induction j with
  | zero =>
    simp
  | succ l ih =>
    rcases eq_or_ne l 0 with rfl | hl0
    · rw [bellDiffCorrection_one, AddValuation.map_zero (addVal k), one_nsmul]
      exact lt_of_lt_of_le hw le_top
    · rw [bellDiffCorrection_succ]
      have hterm1 : (l + 1) • addVal k w < addVal k (dxDerivation k (w ^ l)) := by
        calc
          (l + 1) • addVal k w = ((((l + 1 : ℕ) : ℚ) * rw : ℚ) : WithTop ℚ) := by
            rw [hrw, ← WithTop.coe_nsmul, nsmul_eq_mul]
          _ < ((((l : ℕ) : ℚ) * rw + 1 : ℚ) : WithTop ℚ) := by
            rw [WithTop.coe_lt_coe, Nat.cast_succ]
            linarith
          _ = addVal k (w ^ l) + 1 := by
            rw [AddValuation.map_pow, hrw, ← WithTop.coe_nsmul, nsmul_eq_mul, ← WithTop.coe_one,
              ← WithTop.coe_add]
          _ ≤ addVal k (dxDerivation k (w ^ l)) := addVal_add_one_le_addVal_dxDerivation (w ^ l)
      have hterm2 : (l + 1) • addVal k w < addVal k (dxDerivation k (bellDiffCorrection l w)) := by
        calc
          (l + 1) • addVal k w = ((((l + 1 : ℕ) : ℚ) * rw : ℚ) : WithTop ℚ) := by
            rw [hrw, ← WithTop.coe_nsmul, nsmul_eq_mul]
          _ < ((((l : ℕ) : ℚ) * rw + 1 : ℚ) : WithTop ℚ) := by
            rw [WithTop.coe_lt_coe, Nat.cast_succ]
            linarith
          _ = l • addVal k w + 1 := by
            rw [hrw, ← WithTop.coe_nsmul, nsmul_eq_mul, ← WithTop.coe_one, ← WithTop.coe_add]
          _ < addVal k (bellDiffCorrection l w) + 1 :=
            WithTop.add_lt_add_right WithTop.one_ne_top ih
          _ ≤ addVal k (dxDerivation k (bellDiffCorrection l w)) :=
            addVal_add_one_le_addVal_dxDerivation (bellDiffCorrection l w)
      have hterm3 : (l + 1) • addVal k w < addVal k (w * bellDiffCorrection l w) := by
        rw [AddValuation.map_mul, succ_nsmul']
        have hw_ne_top : addVal k w ≠ ⊤ := by rw [hrw]; exact WithTop.coe_ne_top
        exact WithTop.add_lt_add_left hw_ne_top ih
      exact AddValuation.map_lt_add (addVal k)
        (AddValuation.map_lt_add (addVal k) hterm1 hterm2) hterm3

/-- **Lemma 3.6 (`\label{LM:orderofBell2}`)**: if $\mathrm{ord}_t(w_1) < 0$,
$\mathrm{ord}_t(w_1) < \mathrm{ord}_t(w_2)$, and $w_2 \ne 0$, then for every $j \in \mathbb{N}$,
$\mathrm{ord}_t(C_j(w_1 + w_2) - C_j(w_1)) > (j - 1)\mathrm{ord}_t(w_1) + \mathrm{ord}_t(w_2)$. -/
theorem lt_addVal_bellDiffCorrection_sub {w₁ w₂ : TauCeti.puiseuxField k}
    (hw₁ : addVal k w₁ < 0) (hw₁₂ : addVal k w₁ < addVal k w₂) (hw₂ : w₂ ≠ 0) (j : ℕ) :
    (j - 1) • addVal k w₁ + addVal k w₂ <
      addVal k (bellDiffCorrection j (w₁ + w₂) - bellDiffCorrection j w₁) := by
  obtain ⟨r₁, hr₁'⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt hw₁)
  obtain ⟨r₂, hr₂'⟩ := WithTop.ne_top_iff_exists.mp ((AddValuation.ne_top_iff (addVal k)).mpr hw₂)
  have hr₁ : addVal k w₁ = (r₁ : WithTop ℚ) := hr₁'.symm
  have hr₂ : addVal k w₂ = (r₂ : WithTop ℚ) := hr₂'.symm
  have hr₁_neg : r₁ < 0 := by
    rw [hr₁, ← WithTop.coe_zero, WithTop.coe_lt_coe] at hw₁
    exact hw₁
  have hsum_val : addVal k (w₁ + w₂) = addVal k w₁ :=
    AddValuation.map_add_eq_of_lt_left (addVal k) hw₁₂
  induction j with
  | zero =>
    simp [hw₂]
  | succ l ih =>
    rcases eq_or_ne l 0 with rfl | hl0
    · simp [hw₂]
    · rw [Nat.add_sub_cancel]
      have hl_ge : 1 ≤ l := Nat.pos_of_ne_zero hl0
      have hdecomp :
          bellDiffCorrection (l + 1) (w₁ + w₂) - bellDiffCorrection (l + 1) w₁ =
            (dxDerivation k ((w₁ + w₂) ^ l - w₁ ^ l) +
              dxDerivation k (bellDiffCorrection l (w₁ + w₂) - bellDiffCorrection l w₁)) +
              ((w₁ + w₂) * (bellDiffCorrection l (w₁ + w₂) - bellDiffCorrection l w₁) +
                w₂ * bellDiffCorrection l w₁) := by
        rw [bellDiffCorrection_succ, bellDiffCorrection_succ, map_sub, map_sub]
        ring
      have hA1 :
          l • addVal k w₁ + addVal k w₂ < addVal k (dxDerivation k ((w₁ + w₂) ^ l - w₁ ^ l)) := by
        have hpow_diff :
            (l - 1) • addVal k w₁ + addVal k w₂ ≤ addVal k ((w₁ + w₂) ^ l - w₁ ^ l) := by
          have h := addVal_aeval_add_sub_eq (Polynomial.monic_X_pow l)
            (Polynomial.degree_X_pow l) hl0 hw₁ hw₁₂ hw₂
          simpa only [Polynomial.aeval_X_pow] using h.ge
        calc
          l • addVal k w₁ + addVal k w₂ = ((((l : ℕ) : ℚ) * r₁ + r₂ : ℚ) : WithTop ℚ) := by
            rw [hr₁, hr₂, ← WithTop.coe_nsmul, nsmul_eq_mul, ← WithTop.coe_add]
          _ < ((((l - 1 : ℕ) : ℚ) * r₁ + r₂ + 1 : ℚ) : WithTop ℚ) := by
            rw [WithTop.coe_lt_coe]
            have hcast : ((l : ℕ) : ℚ) = ((l - 1 : ℕ) : ℚ) + 1 := by
              exact_mod_cast (Nat.sub_add_cancel hl_ge).symm
            rw [hcast]
            linarith
          _ = ((l - 1) • addVal k w₁ + addVal k w₂) + 1 := by
            rw [hr₁, hr₂, ← WithTop.coe_nsmul, nsmul_eq_mul, ← WithTop.coe_add, ← WithTop.coe_one,
              ← WithTop.coe_add]
          _ ≤ addVal k ((w₁ + w₂) ^ l - w₁ ^ l) + 1 := add_le_add_left hpow_diff 1
          _ ≤ addVal k (dxDerivation k ((w₁ + w₂) ^ l - w₁ ^ l)) :=
            addVal_add_one_le_addVal_dxDerivation _
      have hA2 :
          l • addVal k w₁ + addVal k w₂ <
            addVal k
              (dxDerivation k (bellDiffCorrection l (w₁ + w₂) - bellDiffCorrection l w₁)) := by
        calc
          l • addVal k w₁ + addVal k w₂ = ((((l : ℕ) : ℚ) * r₁ + r₂ : ℚ) : WithTop ℚ) := by
            rw [hr₁, hr₂, ← WithTop.coe_nsmul, nsmul_eq_mul, ← WithTop.coe_add]
          _ < ((((l - 1 : ℕ) : ℚ) * r₁ + r₂ + 1 : ℚ) : WithTop ℚ) := by
            rw [WithTop.coe_lt_coe]
            have hcast : ((l : ℕ) : ℚ) = ((l - 1 : ℕ) : ℚ) + 1 := by
              exact_mod_cast (Nat.sub_add_cancel hl_ge).symm
            rw [hcast]
            linarith
          _ = ((l - 1) • addVal k w₁ + addVal k w₂) + 1 := by
            rw [hr₁, hr₂, ← WithTop.coe_nsmul, nsmul_eq_mul, ← WithTop.coe_add, ← WithTop.coe_one,
              ← WithTop.coe_add]
          _ < addVal k (bellDiffCorrection l (w₁ + w₂) - bellDiffCorrection l w₁) + 1 :=
            WithTop.add_lt_add_right WithTop.one_ne_top ih
          _ ≤ addVal k
                (dxDerivation k (bellDiffCorrection l (w₁ + w₂) - bellDiffCorrection l w₁)) :=
            addVal_add_one_le_addVal_dxDerivation _
      have hA3 :
          l • addVal k w₁ + addVal k w₂ <
            addVal k ((w₁ + w₂) * (bellDiffCorrection l (w₁ + w₂) - bellDiffCorrection l w₁)) := by
        rw [AddValuation.map_mul, hsum_val]
        have hl_eq : l • addVal k w₁ + addVal k w₂ =
            addVal k w₁ + ((l - 1) • addVal k w₁ + addVal k w₂) := by
          rw [← add_assoc, ← succ_nsmul', Nat.sub_add_cancel hl_ge]
        rw [hl_eq]
        have hw₁_ne_top : addVal k w₁ ≠ ⊤ := by rw [hr₁]; exact WithTop.coe_ne_top
        exact WithTop.add_lt_add_left hw₁_ne_top ih
      have hA4 :
          l • addVal k w₁ + addVal k w₂ < addVal k (w₂ * bellDiffCorrection l w₁) := by
        rw [AddValuation.map_mul, add_comm]
        have hw₂_ne_top : addVal k w₂ ≠ ⊤ := by rw [hr₂]; exact WithTop.coe_ne_top
        exact WithTop.add_lt_add_left hw₂_ne_top
          (mul_addVal_lt_addVal_bellDiffCorrection (lt_trans hw₁ zero_lt_one) l)
      rw [hdecomp]
      exact AddValuation.map_lt_add (addVal k)
        (AddValuation.map_lt_add (addVal k) hA1 hA2)
        (AddValuation.map_lt_add (addVal k) hA3 hA4)

end PuiseuxBell

section ExpDiffExtBell

variable {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]

/-- The $j$-th Bell differential polynomial $B_j(u)$ on `ExpDiffExt k`, defined recursively by
$B_0(u) = 1$ and $B_{j+1}(u) = \delta(B_j(u)) + u B_j(u)$. -/
@[expose] noncomputable def bellDiffPolyExt : ℕ → ExpDiffExt k → ExpDiffExt k
  | 0, _ => 1
  | j + 1, u => ExpDiffExt.derivation k (bellDiffPolyExt j u) + u * bellDiffPolyExt j u

@[simp, grind =]
theorem bellDiffPolyExt_zero (u : ExpDiffExt k) : bellDiffPolyExt 0 u = 1 := rfl

@[simp, grind =]
theorem bellDiffPolyExt_succ (j : ℕ) (u : ExpDiffExt k) :
    bellDiffPolyExt (j + 1) u =
      ExpDiffExt.derivation k (bellDiffPolyExt j u) + u * bellDiffPolyExt j u := rfl

/-- First Bell differential polynomial on `ExpDiffExt k`: $B_1(u) = u$. -/
@[grind =]
theorem bellDiffPolyExt_one (u : ExpDiffExt k) : bellDiffPolyExt 1 u = u := by
  rw [bellDiffPolyExt_succ, bellDiffPolyExt_zero, Derivation.map_one_eq_zero, zero_add, mul_one]

/-- Compatibility of `bellDiffPolyExt` with `bellDiffPoly` along
`algebraMap (TauCeti.puiseuxField k) (ExpDiffExt k)`. -/
@[simp, grind =]
theorem bellDiffPolyExt_algebraMap_puiseux (j : ℕ) (u : TauCeti.puiseuxField k) :
    bellDiffPolyExt j (algebraMap (TauCeti.puiseuxField k) (ExpDiffExt k) u) =
      algebraMap (TauCeti.puiseuxField k) (ExpDiffExt k) (bellDiffPoly j u) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [bellDiffPolyExt_succ, bellDiffPoly_succ, ih, ExpDiffExt.derivation_algebraMap_puiseux,
      map_add, map_mul]

/-- Iterated logarithmic derivative identity $\delta^j(z) / z = B_j(\delta(z)/z)$ for every
nonzero $z \in \mathrm{ExpDiffExt}\; k$ and $j \in \mathbb{N}$. -/
theorem iter_derivation_div_eq_bellDiffPolyExt {z : ExpDiffExt k} (hz : z ≠ 0) (j : ℕ) :
    (ExpDiffExt.derivation k)^[j] z / z =
      bellDiffPolyExt j (ExpDiffExt.derivation k z / z) := by
  induction j with
  | zero =>
    simp [div_self hz]
  | succ j ih =>
    have hw : (ExpDiffExt.derivation k)^[j] z =
        bellDiffPolyExt j (ExpDiffExt.derivation k z / z) * z :=
      (div_eq_iff hz).mp ih
    rw [Function.iterate_succ_apply', hw, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
      bellDiffPolyExt_succ]
    field_simp [hz]
    ring

/-- **Lemma 3.4 (`\label{LM:Bellformula}`)**: for any $L \in k(x)[\partial]$ of order $\le n$ and
any nonzero $z \in \mathrm{ExpDiffExt}\; k$,
$\frac{L(z)}{z} = \sum_{i=0}^n a_i B_i(\delta(z)/z)$. -/
theorem act_div_eq_sum_bellDiffPoly (L : DiffOp k) {n : ℕ} (hn : diffOpOrder L ≤ n)
    {z : ExpDiffExt k} (hz : z ≠ 0) :
    ExpDiffExt.act L z / z =
      ∑ i ∈ Finset.range (n + 1),
        ExpDiffExt.ofRatFunc k (L.coeff i) *
          bellDiffPolyExt i (ExpDiffExt.derivation k z / z) := by
  have hsum_ext :
      ExpDiffExt.act L z =
        ∑ i ∈ Finset.range (n + 1),
          ExpDiffExt.ofRatFunc k (L.coeff i) * (ExpDiffExt.derivation k)^[i] z := by
    rw [ExpDiffExt.act_eq_sum]
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun i _ hi ↦ ?_
    have hgt : L.natDegree < i := by
      have hnot : ¬ i < diffOpOrder L + 1 := by simpa using hi
      change ¬ i < L.natDegree + 1 at hnot
      omega
    rw [TauCeti.OreExtension.coeff_eq_zero_of_natDegree_lt hgt, map_zero, zero_mul]
  rw [hsum_ext, div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mul_assoc, ← div_eq_mul_inv, iter_derivation_div_eq_bellDiffPolyExt hz i]

/-- Specialization of `act_div_eq_sum_bellDiffPoly` at `n = diffOpOrder L`. -/
theorem act_div_eq_sum_bellDiffPoly_of_diffOpOrder (L : DiffOp k) {z : ExpDiffExt k} (hz : z ≠ 0) :
    ExpDiffExt.act L z / z =
      ∑ i ∈ Finset.range (diffOpOrder L + 1),
        ExpDiffExt.ofRatFunc k (L.coeff i) *
          bellDiffPolyExt i (ExpDiffExt.derivation k z / z) :=
  act_div_eq_sum_bellDiffPoly L le_rfl hz

/-- For every differential operator $T \in k(x)[\partial]$ and every exponential-Puiseux product
$z = \exp(\int \eta\,dx) h$ ($h \ne 0$), the quotient $T(z)/z$ lies in the image of
`TauCeti.puiseuxField k`. -/
theorem exists_act_div_eq_algebraMap_puiseux (T : DiffOp k) {η h : TauCeti.puiseuxField k}
    (hh : h ≠ 0) :
    ∃ g : TauCeti.puiseuxField k,
      ExpDiffExt.act T
          (ExpDiffExt.expInt η * algebraMap (TauCeti.puiseuxField k) (ExpDiffExt k) h) /
        (ExpDiffExt.expInt η * algebraMap (TauCeti.puiseuxField k) (ExpDiffExt k) h) =
        algebraMap (TauCeti.puiseuxField k) (ExpDiffExt k) g := by
  set z : ExpDiffExt k :=
    ExpDiffExt.expInt η * algebraMap (TauCeti.puiseuxField k) (ExpDiffExt k) h
  have hz : z ≠ 0 :=
    mul_ne_zero (ExpDiffExt.expInt_ne_zero η)
      ((map_ne_zero_iff _ (algebraMap (TauCeti.puiseuxField k) (ExpDiffExt k)).injective).mpr hh)
  refine ⟨∑ i ∈ Finset.range (diffOpOrder T + 1),
      toPuiseuxInf k (T.coeff i) * bellDiffPoly i (η + dxDerivation k h / h), ?_⟩
  rw [act_div_eq_sum_bellDiffPoly_of_diffOpOrder T hz, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_mul (algebraMap (TauCeti.puiseuxField k) (ExpDiffExt k)),
    ExpDiffExt.ofRatFunc_eq_algebraMap_toPuiseuxInf,
    ExpDiffExt.logDeriv_expInt_mul hh, bellDiffPolyExt_algebraMap_puiseux]

end ExpDiffExtBell

end BellPolynomials

/-! ### 5. Minimal valuation terms in $\mathcal{L}_2(\mathcal{T}(z)) / \mathcal{T}(z)$ -/

section MinimalOrderInL2

variable {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]

/-- **Lemma 3.7 (`\label{LM:minimalorderinL2}`)**: let $\mathcal{L}_1 = P_1(\partial) + Q_1(x)$ and
$\mathcal{L}_2 = P_2(\partial) + Q_2(x)$ be generalized Airy operators of type $(n, m)$ with
$nm \ne 0$, let $z = \exp(\int \eta\,dx) h$ ($\eta, h \in \mathrm{puiseuxField}\; k$, $h \ne 0$)
satisfy $\mathcal{L}_1(z) = 0$ and $P_1(\eta) + Q_1(x) = 0$, and let $T \in k(x)[\partial]$
satisfy $T(z)/z \notin k$. Writing $\alpha = \eta + \delta(h)/h = \delta(z)/z$ and
$\beta = \alpha + \delta(g)/g = \delta(T(z))/T(z)$ where $T(z)/z = g$, there exists
$M \in \mathrm{puiseuxField}\; k$ such that:
1. $\mathrm{ord}_t(P_2(\beta) - P_2(\alpha)) = (n - 1)\mathrm{ord}_t(\alpha) +
   \mathrm{ord}_t(\beta - \alpha)$;
2. $T(z) \ne 0$ and $\frac{\mathcal{L}_2(T(z))}{T(z)} = (Q_2 - Q_1) + (P_2(\alpha) - P_1(\alpha)) +
   (P_2(\beta) - P_2(\alpha)) + M$;
3. $\mathrm{ord}_t(M) > \min\{\mathrm{ord}_t(P_2(\alpha) - P_1(\alpha)), \mathrm{ord}_t(Q_2 - Q_1),
   \mathrm{ord}_t(P_2(\beta) - P_2(\alpha))\}$. -/
theorem minimalOrderInL2 {P₁ Q₁ P₂ Q₂ : k[X]} {n m : ℕ}
    (hP₁ : P₁.Monic) (hP₁n : P₁.degree = (n : WithBot ℕ)) (hQ₁m : Q₁.degree = (m : WithBot ℕ))
    (hP₂ : P₂.Monic) (hP₂n : P₂.degree = (n : WithBot ℕ))
    (hn : n ≠ 0) (hm : m ≠ 0)
    {η h : TauCeti.puiseuxField k} (hh : h ≠ 0)
    (hη : Polynomial.aeval η P₁ + toPuiseuxInf k (algebraMap k[X] (RatFunc k) Q₁) = 0)
    (hL₁z :
      ExpDiffExt.act (airyOp P₁ Q₁)
        (ExpDiffExt.expInt η * algebraMap (TauCeti.puiseuxField k) (ExpDiffExt k) h) = 0)
    {T : DiffOp k}
    (hT :
      ExpDiffExt.act T
          (ExpDiffExt.expInt η * algebraMap (TauCeti.puiseuxField k) (ExpDiffExt k) h) /
        (ExpDiffExt.expInt η * algebraMap (TauCeti.puiseuxField k) (ExpDiffExt k) h) ∉
        Set.range (algebraMap k (ExpDiffExt k))) :
    let z : ExpDiffExt k :=
      ExpDiffExt.expInt η * algebraMap (TauCeti.puiseuxField k) (ExpDiffExt k) h
    let α : TauCeti.puiseuxField k := η + dxDerivation k h / h
    let g : TauCeti.puiseuxField k :=
      (exists_act_div_eq_algebraMap_puiseux (η := η) T hh).choose
    let β : TauCeti.puiseuxField k := α + dxDerivation k g / g
    ExpDiffExt.act T z ≠ 0 ∧
      ∃ M : TauCeti.puiseuxField k,
        addVal k (Polynomial.aeval β P₂ - Polynomial.aeval α P₂) =
          (n - 1) • addVal k α + addVal k (β - α) ∧
        ExpDiffExt.act (airyOp P₂ Q₂) (ExpDiffExt.act T z) / ExpDiffExt.act T z =
          algebraMap (TauCeti.puiseuxField k) (ExpDiffExt k)
            (toPuiseuxInf k (algebraMap k[X] (RatFunc k) (Q₂ - Q₁)) +
              (Polynomial.aeval α P₂ - Polynomial.aeval α P₁) +
              (Polynomial.aeval β P₂ - Polynomial.aeval α P₂) + M) ∧
        min (addVal k (Polynomial.aeval α P₂ - Polynomial.aeval α P₁))
          (min (addVal k (toPuiseuxInf k (algebraMap k[X] (RatFunc k) (Q₂ - Q₁))))
            (addVal k (Polynomial.aeval β P₂ - Polynomial.aeval α P₂))) <
          addVal k M := by
  intro z α g β
  have hz : z ≠ 0 :=
    mul_ne_zero (ExpDiffExt.expInt_ne_zero η)
      ((map_ne_zero_iff _ (algebraMap (TauCeti.puiseuxField k) (ExpDiffExt k)).injective).mpr hh)
  have hg_eq : ExpDiffExt.act T z / z = algebraMap (TauCeti.puiseuxField k) (ExpDiffExt k) g :=
    (exists_act_div_eq_algebraMap_puiseux (η := η) T hh).choose_spec
  have hTz_ne : ExpDiffExt.act T z ≠ 0 := by
    intro h0
    apply hT
    refine ⟨0, ?_⟩
    rw [map_zero, h0, zero_div]
  have hg_ne : g ≠ 0 := by
    intro hg0
    apply hTz_ne
    have hdiv0 : ExpDiffExt.act T z / z = 0 := by rw [hg_eq, hg0, map_zero]
    exact (div_eq_zero_iff.mp hdiv0).resolve_right hz
  have hg_nonconst : g ∉ Set.range (algebraMap k (TauCeti.puiseuxField k)) := by
    rintro ⟨c, hc⟩
    apply hT
    refine ⟨c, ?_⟩
    rw [hg_eq, ← hc, ← IsScalarTower.algebraMap_apply k (TauCeti.puiseuxField k) (ExpDiffExt k)]
  have hTz_fac :
      ExpDiffExt.act T z = z * algebraMap (TauCeti.puiseuxField k) (ExpDiffExt k) g :=
    ((div_eq_iff hz).mp hg_eq).trans (mul_comm _ _)
  have hG_ne : algebraMap (TauCeti.puiseuxField k) (ExpDiffExt k) g ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap (TauCeti.puiseuxField k) (ExpDiffExt k)).injective).mpr hg_ne
  have hlog_z : ExpDiffExt.derivation k z / z =
      algebraMap (TauCeti.puiseuxField k) (ExpDiffExt k) α :=
    ExpDiffExt.logDeriv_expInt_mul hh
  have hlog_Tz : ExpDiffExt.derivation k (ExpDiffExt.act T z) / ExpDiffExt.act T z =
      algebraMap (TauCeti.puiseuxField k) (ExpDiffExt k) β := by
    rw [hTz_fac, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
      ExpDiffExt.derivation_algebraMap_puiseux]
    have hsplit :
        (z * algebraMap (TauCeti.puiseuxField k) (ExpDiffExt k) (dxDerivation k g) +
            algebraMap (TauCeti.puiseuxField k) (ExpDiffExt k) g * ExpDiffExt.derivation k z) /
          (z * algebraMap (TauCeti.puiseuxField k) (ExpDiffExt k) g) =
        ExpDiffExt.derivation k z / z +
          algebraMap (TauCeti.puiseuxField k) (ExpDiffExt k) (dxDerivation k g) /
            algebraMap (TauCeti.puiseuxField k) (ExpDiffExt k) g := by
      field_simp [hz, hG_ne]
      ring
    rw [hsplit, hlog_z, ← map_div₀, ← map_add]
  have hη_val : addVal k η = (-(m : ℚ) / (n : ℚ) : WithTop ℚ) :=
    addVal_eq_neg_div_of_aeval_add_eq_zero hP₁ hP₁n hQ₁m hn hm hη
  have hη_neg : addVal k η < 0 := by
    rw [hη_val, ← WithTop.coe_zero, WithTop.coe_lt_coe]
    have hn_pos : (0 : ℚ) < (n : ℚ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hm_pos : (0 : ℚ) < (m : ℚ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
    exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hm_pos) hn_pos
  have hh_gt_η : addVal k η < addVal k (dxDerivation k h / h) := by
    by_cases hh_const : h ∈ Set.range (algebraMap k (TauCeti.puiseuxField k))
    · rw [dxDerivation_eq_zero_iff.mpr hh_const, zero_div, AddValuation.map_zero (addVal k)]
      exact lt_of_lt_of_le hη_neg le_top
    · have h1_le : (1 : WithTop ℚ) ≤ addVal k (dxDerivation k h / h) :=
        one_le_addVal_dxDerivation_div hh_const
      have h0_lt_1 : (0 : WithTop ℚ) < (1 : WithTop ℚ) := by
        rw [← WithTop.coe_zero, ← WithTop.coe_one, WithTop.coe_lt_coe]
        norm_num
      exact lt_of_lt_of_le (lt_trans hη_neg h0_lt_1) h1_le
  have hα_val : addVal k α = addVal k η :=
    AddValuation.map_add_eq_of_lt_left (addVal k) hh_gt_η
  have hα_neg : addVal k α < 0 := hα_val ▸ hη_neg
  have hβα_eq : β - α = dxDerivation k g / g := add_sub_cancel_left α (dxDerivation k g / g)
  have hβα_ne : β - α ≠ 0 := by
    rw [hβα_eq]
    exact div_ne_zero (mt dxDerivation_eq_zero_iff.mp hg_nonconst) hg_ne
  have hβα_ge_one : (1 : WithTop ℚ) ≤ addVal k (β - α) := by
    rw [hβα_eq]
    exact one_le_addVal_dxDerivation_div hg_nonconst
  have hα_lt_βα : addVal k α < addVal k (β - α) := by
    have h0_lt_1 : (0 : WithTop ℚ) < (1 : WithTop ℚ) := by
      rw [← WithTop.coe_zero, ← WithTop.coe_one, WithTop.coe_lt_coe]
      norm_num
    exact lt_of_lt_of_le (lt_trans hα_neg h0_lt_1) hβα_ge_one
  have hpart1 :
      addVal k (Polynomial.aeval β P₂ - Polynomial.aeval α P₂) =
        (n - 1) • addVal k α + addVal k (β - α) := by
    have hβ_eq : β = α + (β - α) := (add_sub_cancel α β).symm
    conv_lhs => rw [hβ_eq]
    exact addVal_aeval_add_sub_eq hP₂ hP₂n hn hα_neg hα_lt_βα hβα_ne
  let q₁ : TauCeti.puiseuxField k := toPuiseuxInf k (algebraMap k[X] (RatFunc k) Q₁)
  let q₂ : TauCeti.puiseuxField k := toPuiseuxInf k (algebraMap k[X] (RatFunc k) Q₂)
  have hL_id : ∀ (P Q : k[X]) (hPn : P.degree = (n : WithBot ℕ)) (w : ExpDiffExt k)
      (u : TauCeti.puiseuxField k),
      w ≠ 0 → ExpDiffExt.derivation k w / w =
        algebraMap (TauCeti.puiseuxField k) (ExpDiffExt k) u →
      ExpDiffExt.act (airyOp P Q) w / w =
        algebraMap (TauCeti.puiseuxField k) (ExpDiffExt k)
          (toPuiseuxInf k (algebraMap k[X] (RatFunc k) Q) + Polynomial.aeval u P +
            ∑ j ∈ Finset.range (n + 1),
              algebraMap k (TauCeti.puiseuxField k) (P.coeff j) * bellDiffCorrection j u) := by
    intro P Q hPn w u hw hlog
    have hP_deg : P.natDegree = n := Polynomial.natDegree_eq_of_degree_eq_some hPn
    rw [act_div_eq_sum_bellDiffPoly (airyOp P Q) (by rw [diffOpOrder_airyOp hPn]) hw,
      Finset.sum_range_succ', coeff_airyOp_zero, map_add, hlog, bellDiffPolyExt_zero, mul_one,
      ExpDiffExt.ofRatFunc_eq_algebraMap_toPuiseuxInf,
      ExpDiffExt.ofRatFunc_eq_algebraMap_toPuiseuxInf, toPuiseuxInf_C]
    have htail :
        (∑ x ∈ Finset.range n,
            ExpDiffExt.ofRatFunc k ((airyOp P Q).coeff (x + 1)) *
              bellDiffPolyExt (x + 1) (algebraMap (TauCeti.puiseuxField k) (ExpDiffExt k) u)) =
          algebraMap (TauCeti.puiseuxField k) (ExpDiffExt k)
            (∑ x ∈ Finset.range n,
              algebraMap k (TauCeti.puiseuxField k) (P.coeff (x + 1)) *
                bellDiffPoly (x + 1) u) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [coeff_airyOp_succ, ExpDiffExt.ofRatFunc_eq_algebraMap_toPuiseuxInf, toPuiseuxInf_C,
        bellDiffPolyExt_algebraMap_puiseux, map_mul]
    rw [htail, ← map_add, ← map_add]
    congr 1
    have hP_eval :
        Polynomial.aeval u P =
          algebraMap k (TauCeti.puiseuxField k) (P.coeff 0) * u ^ 0 +
            ∑ x ∈ Finset.range n,
              algebraMap k (TauCeti.puiseuxField k) (P.coeff (x + 1)) * u ^ (x + 1) := by
      have has : P = ∑ j ∈ Finset.range (n + 1), Polynomial.monomial j (P.coeff j) := by
        rw [← hP_deg]
        exact Polynomial.as_sum_range P
      conv_lhs => rw [has, map_sum, Finset.sum_range_succ']
      simp [Polynomial.aeval_monomial, add_comm]
    have hbell_split :
        (∑ j ∈ Finset.range (n + 1),
            algebraMap k (TauCeti.puiseuxField k) (P.coeff j) * bellDiffCorrection j u) =
          algebraMap k (TauCeti.puiseuxField k) (P.coeff 0) * bellDiffCorrection 0 u +
            ∑ x ∈ Finset.range n,
              algebraMap k (TauCeti.puiseuxField k) (P.coeff (x + 1)) *
                bellDiffCorrection (x + 1) u := by
      rw [Finset.sum_range_succ', add_comm]
    rw [hP_eval, hbell_split]
    simp only [bellDiffCorrection_def, pow_zero, bellDiffPoly_zero, sub_self, mul_zero,
      mul_one, mul_sub, Finset.sum_sub_distrib]
    ring
  have h1_zero :
      q₁ + Polynomial.aeval α P₁ +
        ∑ j ∈ Finset.range (n + 1),
          algebraMap k (TauCeti.puiseuxField k) (P₁.coeff j) * bellDiffCorrection j α = 0 := by
    apply (algebraMap (TauCeti.puiseuxField k) (ExpDiffExt k)).injective
    rw [map_zero, ← hL_id P₁ Q₁ hP₁n z α hz hlog_z, hL₁z, zero_div]
  let M₁ : TauCeti.puiseuxField k :=
    ∑ j ∈ Finset.range (n + 1),
      algebraMap k (TauCeti.puiseuxField k) (P₂.coeff j - P₁.coeff j) * bellDiffCorrection j α
  let M₂ : TauCeti.puiseuxField k :=
    ∑ j ∈ Finset.range (n + 1),
      algebraMap k (TauCeti.puiseuxField k) (P₂.coeff j) *
        (bellDiffCorrection j β - bellDiffCorrection j α)
  refine ⟨hTz_ne, M₁ + M₂, hpart1, ?_, ?_⟩
  · rw [hL_id P₂ Q₂ hP₂n (ExpDiffExt.act T z) β hTz_ne hlog_Tz]
    congr 1
    have hq_sub : toPuiseuxInf k (algebraMap k[X] (RatFunc k) (Q₂ - Q₁)) = q₂ - q₁ := by
      simp [q₁, q₂]
    rw [hq_sub, ← sub_zero (q₂ + Polynomial.aeval β P₂ + _)]
    conv_lhs => rhs; rw [← h1_zero]
    dsimp only [M₁, M₂]
    simp only [map_sub, sub_mul, mul_sub, Finset.sum_sub_distrib]
    ring
  · have hM₂_gt :
        addVal k (Polynomial.aeval β P₂ - Polynomial.aeval α P₂) < addVal k M₂ := by
      rw [hpart1]
      obtain ⟨rα, hrα'⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt hα_neg)
      obtain ⟨rβα, hrβα'⟩ :=
        WithTop.ne_top_iff_exists.mp ((AddValuation.ne_top_iff (addVal k)).mpr hβα_ne)
      have hrα : addVal k α = (rα : WithTop ℚ) := hrα'.symm
      have hrβα : addVal k (β - α) = (rβα : WithTop ℚ) := hrβα'.symm
      have hrα_neg : rα < 0 := by
        rw [hrα, ← WithTop.coe_zero, WithTop.coe_lt_coe] at hα_neg
        exact hα_neg
      have hlt_top : (n - 1) • addVal k α + addVal k (β - α) < ⊤ := by
        rw [hrα, hrβα, ← WithTop.coe_nsmul, ← WithTop.coe_add]
        exact WithTop.coe_lt_top _
      refine AddValuation.map_lt_sum' (addVal k) hlt_top fun j hj ↦ ?_
      have hj_le : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [AddValuation.map_mul]
      have hbell := lt_addVal_bellDiffCorrection_sub hα_neg hα_lt_βα hβα_ne j
      have hβ_eq : α + (β - α) = β := add_sub_cancel α β
      rw [hβ_eq] at hbell
      have hmono :
          (n - 1) • addVal k α + addVal k (β - α) ≤ (j - 1) • addVal k α + addVal k (β - α) := by
        rw [hrα, hrβα, ← WithTop.coe_nsmul, ← WithTop.coe_nsmul, nsmul_eq_mul, nsmul_eq_mul,
          ← WithTop.coe_add, ← WithTop.coe_add, WithTop.coe_le_coe]
        have hle_cast : ((j - 1 : ℕ) : ℚ) ≤ ((n - 1 : ℕ) : ℚ) := by
          exact_mod_cast (by omega : j - 1 ≤ n - 1)
        nlinarith
      calc
        (n - 1) • addVal k α + addVal k (β - α) ≤
            (j - 1) • addVal k α + addVal k (β - α) := hmono
        _ < addVal k (bellDiffCorrection j β - bellDiffCorrection j α) := hbell
        _ = 0 + addVal k (bellDiffCorrection j β - bellDiffCorrection j α) := (zero_add _).symm
        _ ≤ addVal k (algebraMap k (TauCeti.puiseuxField k) (P₂.coeff j)) +
              addVal k (bellDiffCorrection j β - bellDiffCorrection j α) :=
          add_le_add_left (zero_le_addVal_algebraMap _) _
    by_cases hPeq : P₁ = P₂
    · have hM₁0 : M₁ = 0 := by simp [M₁, hPeq]
      rw [hM₁0, zero_add]
      exact (min_le_right _ _).trans_lt ((min_le_right _ _).trans_lt hM₂_gt)
    · have hPdiff_ne : P₂ - P₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm hPeq)
      set r : ℕ := (P₂ - P₁).natDegree
      have hr_deg : (P₂ - P₁).degree = (r : WithBot ℕ) := Polynomial.degree_eq_natDegree hPdiff_ne
      have hPdiff_val :
          addVal k (Polynomial.aeval α P₂ - Polynomial.aeval α P₁) = r • addVal k α := by
        rw [← map_sub]
        exact addVal_aeval_of_lt_zero hr_deg hα_neg
      have hM₁_gt :
          addVal k (Polynomial.aeval α P₂ - Polynomial.aeval α P₁) < addVal k M₁ := by
        rw [hPdiff_val]
        obtain ⟨rα, hrα'⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt hα_neg)
        have hrα : addVal k α = (rα : WithTop ℚ) := hrα'.symm
        have hrα_neg : rα < 0 := by
          rw [hrα, ← WithTop.coe_zero, WithTop.coe_lt_coe] at hα_neg
          exact hα_neg
        have hlt_top : r • addVal k α < ⊤ := by
          rw [hrα, ← WithTop.coe_nsmul]
          exact WithTop.coe_lt_top _
        refine AddValuation.map_lt_sum' (addVal k) hlt_top fun j _ ↦ ?_
        by_cases hjr : r < j
        · have hc0 : P₂.coeff j - P₁.coeff j = 0 := by
            rw [← Polynomial.coeff_sub]
            exact Polynomial.coeff_eq_zero_of_natDegree_lt hjr
          rw [hc0, map_zero, zero_mul, AddValuation.map_zero (addVal k)]
          exact hlt_top
        · have hj_le_r : j ≤ r := Nat.le_of_not_gt hjr
          rw [AddValuation.map_mul]
          have hmono : r • addVal k α ≤ j • addVal k α := by
            rw [hrα, ← WithTop.coe_nsmul, ← WithTop.coe_nsmul, nsmul_eq_mul, nsmul_eq_mul,
              WithTop.coe_le_coe]
            have hle_cast : ((j : ℕ) : ℚ) ≤ ((r : ℕ) : ℚ) := Nat.cast_le.mpr hj_le_r
            nlinarith
          have h0_lt_1 : (0 : WithTop ℚ) < (1 : WithTop ℚ) := by
            rw [← WithTop.coe_zero, ← WithTop.coe_one, WithTop.coe_lt_coe]
            norm_num
          calc
            r • addVal k α ≤ j • addVal k α := hmono
            _ < addVal k (bellDiffCorrection j α) :=
              mul_addVal_lt_addVal_bellDiffCorrection (lt_trans hα_neg h0_lt_1) j
            _ = 0 + addVal k (bellDiffCorrection j α) := (zero_add _).symm
            _ ≤ addVal k (algebraMap k (TauCeti.puiseuxField k) (P₂.coeff j - P₁.coeff j)) +
                  addVal k (bellDiffCorrection j α) :=
              add_le_add_left (zero_le_addVal_algebraMap _) _
      have hmin_lt₁ :
          min (addVal k (Polynomial.aeval α P₂ - Polynomial.aeval α P₁))
              (min (addVal k (toPuiseuxInf k (algebraMap k[X] (RatFunc k) (Q₂ - Q₁))))
                (addVal k (Polynomial.aeval β P₂ - Polynomial.aeval α P₂))) <
            addVal k M₁ :=
        lt_of_le_of_lt (min_le_left _ _) hM₁_gt
      have hmin_lt₂ :
          min (addVal k (Polynomial.aeval α P₂ - Polynomial.aeval α P₁))
              (min (addVal k (toPuiseuxInf k (algebraMap k[X] (RatFunc k) (Q₂ - Q₁))))
                (addVal k (Polynomial.aeval β P₂ - Polynomial.aeval α P₂))) <
            addVal k M₂ :=
        lt_of_le_of_lt ((min_le_right _ _).trans (min_le_right _ _)) hM₂_gt
      exact AddValuation.map_lt_add (addVal k) hmin_lt₁ hmin_lt₂

end MinimalOrderInL2

/-! ### 6. Degree obstruction theorem for generalized Airy operators (Theorem 3.8) -/

section DegreeObstruction

variable {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]

/-- If $z = \exp(\int \eta\,dx) h$ ($h \ne 0$) and $T(z)/z \notin k$, then the logarithmic contact
order $\mu_{z,T} = \mathrm{contactOrder}\; T\; z$ is a rational number $\mu \ge 1$. -/
theorem exists_contactOrder_eq_coe {η h : TauCeti.puiseuxField k} (hh : h ≠ 0) {T : DiffOp k}
    (hT :
      ExpDiffExt.act T
          (ExpDiffExt.expInt η * algebraMap (TauCeti.puiseuxField k) (ExpDiffExt k) h) /
        (ExpDiffExt.expInt η * algebraMap (TauCeti.puiseuxField k) (ExpDiffExt k) h) ∉
        Set.range (algebraMap k (ExpDiffExt k))) :
    ∃ μ : ℚ,
      contactOrder T
          (ExpDiffExt.expInt η * algebraMap (TauCeti.puiseuxField k) (ExpDiffExt k) h) =
        (μ : WithTop ℚ) ∧
      1 ≤ μ := by
  set z : ExpDiffExt k :=
    ExpDiffExt.expInt η * algebraMap (TauCeti.puiseuxField k) (ExpDiffExt k) h
  have hz : z ≠ 0 :=
    mul_ne_zero (ExpDiffExt.expInt_ne_zero η)
      ((map_ne_zero_iff _ (algebraMap (TauCeti.puiseuxField k) (ExpDiffExt k)).injective).mpr hh)
  obtain ⟨g, hg_eq⟩ := exists_act_div_eq_algebraMap_puiseux (η := η) T hh
  have hTz_ne : ExpDiffExt.act T z ≠ 0 := by
    intro h0
    apply hT
    exact ⟨0, by rw [map_zero, h0, zero_div]⟩
  have hg_ne : g ≠ 0 := by
    intro hg0
    apply hTz_ne
    have hdiv0 : ExpDiffExt.act T z / z = 0 := by rw [hg_eq, hg0, map_zero]
    exact (div_eq_zero_iff.mp hdiv0).resolve_right hz
  have hg_nonconst : g ∉ Set.range (algebraMap k (TauCeti.puiseuxField k)) := by
    rintro ⟨c, hc⟩
    apply hT
    exact ⟨c, by
      rw [hg_eq, ← hc, ← IsScalarTower.algebraMap_apply k (TauCeti.puiseuxField k) (ExpDiffExt k)]⟩
  have hTz_fac :
      ExpDiffExt.act T z = z * algebraMap (TauCeti.puiseuxField k) (ExpDiffExt k) g :=
    ((div_eq_iff hz).mp hg_eq).trans (mul_comm _ _)
  have hdiv_ne : dxDerivation k g / g ≠ 0 :=
    div_ne_zero (mt dxDerivation_eq_zero_iff.mp hg_nonconst) hg_ne
  obtain ⟨μ, hμ'⟩ :=
    WithTop.ne_top_iff_exists.mp ((AddValuation.ne_top_iff (addVal k)).mpr hdiv_ne)
  have hμ : contactOrder T z = (μ : WithTop ℚ) := by
    rw [contactOrder_eq_addVal_dxDerivation_div hz hg_ne hTz_fac, hμ']
  have hge1 : (1 : WithTop ℚ) ≤ (μ : WithTop ℚ) := by
    rw [hμ']
    exact one_le_addVal_dxDerivation_div hg_nonconst
  rw [← WithTop.coe_one, WithTop.coe_le_coe] at hge1
  exact ⟨μ, hμ, hge1⟩

/-- **Theorem 3.8 (`\label{THM:degreeobstruction}`)**: let
$\mathcal{L}_1 = P_1(\partial) + Q_1(x)$ and $\mathcal{L}_2 = P_2(\partial) + Q_2(x)$ be distinct
generalized Airy operators of type $(n, m)$ with $nm \ne 0$. Suppose
$z = \exp(\int \eta\,dx) h$ ($\eta, h \in \mathrm{puiseuxField}\; k$, $h \ne 0$) satisfies
$P_1(\eta) + Q_1(x) = 0$ and $\mathcal{L}_1(z) = 0$, and $T \in k(x)[\partial]$ satisfies
$T(z)/z \notin k$ and $\mathcal{L}_2(T(z)) = 0$. Letting $\mu = \mu_{z,T} \in \mathbb{Q}$ be the
logarithmic contact order (`contactOrder T z = (μ : WithTop ℚ)`), $r = \deg(P_1 - P_2)$, and
$s = \deg(Q_1 - Q_2)$ (with $\deg(0) = -\infty$):
- At least one of $ns = rm$, $n(s + \mu) = (n - 1)m$, or $n\mu = (n - 1 - r)m$ holds;
- Moreover, if $P_1 = P_2$, then $Q_1 \ne Q_2$ and $n(s + \mu) = (n - 1)m$;
- Moreover, if $Q_1 = Q_2$, then $P_1 \ne P_2$ and $n\mu = (n - 1 - r)m$. -/
theorem degree_obstruction {P₁ Q₁ P₂ Q₂ : k[X]} {n m : ℕ}
    (hP₁ : P₁.Monic) (hP₁n : P₁.degree = (n : WithBot ℕ)) (hQ₁m : Q₁.degree = (m : WithBot ℕ))
    (hQ₁0 : Q₁.eval 0 = 0)
    (hP₂ : P₂.Monic) (hP₂n : P₂.degree = (n : WithBot ℕ)) (hQ₂m : Q₂.degree = (m : WithBot ℕ))
    (hQ₂0 : Q₂.eval 0 = 0)
    (hn : n ≠ 0) (hm : m ≠ 0)
    (hLneq : airyOp P₁ Q₁ ≠ airyOp P₂ Q₂)
    {η h : TauCeti.puiseuxField k} (hh : h ≠ 0)
    (hη : Polynomial.aeval η P₁ + toPuiseuxInf k (algebraMap k[X] (RatFunc k) Q₁) = 0)
    (hL₁z :
      ExpDiffExt.act (airyOp P₁ Q₁)
        (ExpDiffExt.expInt η * algebraMap (TauCeti.puiseuxField k) (ExpDiffExt k) h) = 0)
    {T : DiffOp k}
    (hT :
      ExpDiffExt.act T
          (ExpDiffExt.expInt η * algebraMap (TauCeti.puiseuxField k) (ExpDiffExt k) h) /
        (ExpDiffExt.expInt η * algebraMap (TauCeti.puiseuxField k) (ExpDiffExt k) h) ∉
        Set.range (algebraMap k (ExpDiffExt k)))
    (hL₂Tz :
      ExpDiffExt.act (airyOp P₂ Q₂)
        (ExpDiffExt.act T
          (ExpDiffExt.expInt η * algebraMap (TauCeti.puiseuxField k) (ExpDiffExt k) h)) = 0)
    {μ : ℚ}
    (hμ :
      contactOrder T
          (ExpDiffExt.expInt η * algebraMap (TauCeti.puiseuxField k) (ExpDiffExt k) h) =
        (μ : WithTop ℚ)) :
    ((P₁ ≠ P₂ ∧ Q₁ ≠ Q₂ ∧
        (n : ℚ) * ((Q₁ - Q₂).natDegree : ℚ) = ((P₁ - P₂).natDegree : ℚ) * (m : ℚ)) ∨
      (Q₁ ≠ Q₂ ∧
        (n : ℚ) * (((Q₁ - Q₂).natDegree : ℚ) + μ) = ((n : ℚ) - 1) * (m : ℚ)) ∨
      (P₁ ≠ P₂ ∧
        (n : ℚ) * μ = ((n : ℚ) - 1 - ((P₁ - P₂).natDegree : ℚ)) * (m : ℚ))) ∧
    (P₁ = P₂ →
      Q₁ ≠ Q₂ ∧ (n : ℚ) * (((Q₁ - Q₂).natDegree : ℚ) + μ) = ((n : ℚ) - 1) * (m : ℚ)) ∧
    (Q₁ = Q₂ →
      P₁ ≠ P₂ ∧ (n : ℚ) * μ = ((n : ℚ) - 1 - ((P₁ - P₂).natDegree : ℚ)) * (m : ℚ)) := by
  have _ := hQ₁0
  have _ := hQ₂0
  have _ := hQ₂m
  set z : ExpDiffExt k :=
    ExpDiffExt.expInt η * algebraMap (TauCeti.puiseuxField k) (ExpDiffExt k) h
  set α : TauCeti.puiseuxField k := η + dxDerivation k h / h
  set g : TauCeti.puiseuxField k := (exists_act_div_eq_algebraMap_puiseux (η := η) T hh).choose
  set β : TauCeti.puiseuxField k := α + dxDerivation k g / g
  have hz : z ≠ 0 :=
    mul_ne_zero (ExpDiffExt.expInt_ne_zero η)
      ((map_ne_zero_iff _ (algebraMap (TauCeti.puiseuxField k) (ExpDiffExt k)).injective).mpr hh)
  have hg_eq : ExpDiffExt.act T z / z = algebraMap (TauCeti.puiseuxField k) (ExpDiffExt k) g :=
    (exists_act_div_eq_algebraMap_puiseux (η := η) T hh).choose_spec
  obtain ⟨hTz_ne, M, hpart1, hpart2, hpart3⟩ :=
    minimalOrderInL2 hP₁ hP₁n hQ₁m hP₂ hP₂n hn hm hh hη hL₁z hT
  have hg_ne : g ≠ 0 := by
    intro hg0
    apply hTz_ne
    have hdiv0 : ExpDiffExt.act T z / z = 0 := by rw [hg_eq, hg0, map_zero]
    exact (div_eq_zero_iff.mp hdiv0).resolve_right hz
  have hTz_fac :
      ExpDiffExt.act T z = z * algebraMap (TauCeti.puiseuxField k) (ExpDiffExt k) g :=
    ((div_eq_iff hz).mp hg_eq).trans (mul_comm _ _)
  have hβα_val : addVal k (β - α) = (μ : WithTop ℚ) := by
    have hβα_eq : β - α = dxDerivation k g / g := add_sub_cancel_left α (dxDerivation k g / g)
    rw [hβα_eq, ← contactOrder_eq_addVal_dxDerivation_div hz hg_ne hTz_fac, hμ]
  have hη_val : addVal k η = (-(m : ℚ) / (n : ℚ) : WithTop ℚ) :=
    addVal_eq_neg_div_of_aeval_add_eq_zero hP₁ hP₁n hQ₁m hn hm hη
  have hη_neg : addVal k η < 0 := by
    rw [hη_val, ← WithTop.coe_zero, WithTop.coe_lt_coe]
    have hn_pos : (0 : ℚ) < (n : ℚ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hm_pos : (0 : ℚ) < (m : ℚ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
    exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hm_pos) hn_pos
  have hh_gt_η : addVal k η < addVal k (dxDerivation k h / h) := by
    by_cases hh_const : h ∈ Set.range (algebraMap k (TauCeti.puiseuxField k))
    · rw [dxDerivation_eq_zero_iff.mpr hh_const, zero_div, AddValuation.map_zero (addVal k)]
      exact lt_of_lt_of_le hη_neg le_top
    · have h1_le : (1 : WithTop ℚ) ≤ addVal k (dxDerivation k h / h) :=
        one_le_addVal_dxDerivation_div hh_const
      have h0_lt_1 : (0 : WithTop ℚ) < (1 : WithTop ℚ) := by
        rw [← WithTop.coe_zero, ← WithTop.coe_one, WithTop.coe_lt_coe]
        norm_num
      exact lt_of_lt_of_le (lt_trans hη_neg h0_lt_1) h1_le
  have hα_val : addVal k α = (-(m : ℚ) / (n : ℚ) : WithTop ℚ) := by
    rw [AddValuation.map_add_eq_of_lt_left (addVal k) hh_gt_η, hη_val]
  have hα_neg : addVal k α < 0 := by
    rw [hα_val, ← WithTop.coe_zero, WithTop.coe_lt_coe]
    have hn_pos : (0 : ℚ) < (n : ℚ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hm_pos : (0 : ℚ) < (m : ℚ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
    exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hm_pos) hn_pos
  let t₁ : TauCeti.puiseuxField k := toPuiseuxInf k (algebraMap k[X] (RatFunc k) (Q₂ - Q₁))
  let t₂ : TauCeti.puiseuxField k := Polynomial.aeval α P₂ - Polynomial.aeval α P₁
  let t₃ : TauCeti.puiseuxField k := Polynomial.aeval β P₂ - Polynomial.aeval α P₂
  have hsum_zero : t₁ + t₂ + t₃ + M = 0 := by
    apply (algebraMap (TauCeti.puiseuxField k) (ExpDiffExt k)).injective
    rw [map_zero, ← hpart2, hL₂Tz, zero_div]
  have ht₃_val :
      addVal k t₃ = ((-(((n : ℚ) - 1) * (m : ℚ)) / (n : ℚ) + μ : ℚ) : WithTop ℚ) := by
    have hn_ge : 1 ≤ n := Nat.pos_of_ne_zero hn
    rw [show t₃ = Polynomial.aeval β P₂ - Polynomial.aeval α P₂ from rfl, hpart1, hα_val,
      hβα_val, ← WithTop.coe_nsmul, nsmul_eq_mul, ← WithTop.coe_add, Nat.cast_sub hn_ge,
      Nat.cast_one]
    congr 1
    ring
  have ht₃_ne_top : addVal k t₃ ≠ ⊤ := by
    rw [ht₃_val]
    exact WithTop.coe_ne_top
  have ht₁_val_of_ne : Q₁ ≠ Q₂ → addVal k t₁ = (-((Q₁ - Q₂).natDegree : ℚ) : WithTop ℚ) := by
    intro hQne
    have hQdiff_ne : Q₂ - Q₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm hQne)
    have hdeg : (Q₂ - Q₁).degree = (((Q₁ - Q₂).natDegree : ℕ) : WithBot ℕ) := by
      rw [Polynomial.degree_eq_natDegree hQdiff_ne, ← neg_sub Q₁ Q₂, Polynomial.natDegree_neg]
    exact addVal_toPuiseuxInf_poly hdeg
  have ht₂_val_of_ne :
      P₁ ≠ P₂ → addVal k t₂ = (-(((P₁ - P₂).natDegree : ℚ) * (m : ℚ)) / (n : ℚ) : WithTop ℚ) := by
    intro hPne
    have hPdiff_ne : P₂ - P₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm hPne)
    have hdeg : (P₂ - P₁).degree = (((P₁ - P₂).natDegree : ℕ) : WithBot ℕ) := by
      rw [Polynomial.degree_eq_natDegree hPdiff_ne, ← neg_sub P₁ P₂, Polynomial.natDegree_neg]
    have haeval_sub : t₂ = Polynomial.aeval α (P₂ - P₁) := (map_sub _ P₂ P₁).symm
    rw [haeval_sub, addVal_aeval_of_lt_zero hdeg hα_neg, hα_val, ← WithTop.coe_nsmul,
      nsmul_eq_mul]
    congr 1
    ring
  have htwo_eq :
      addVal k t₁ = addVal k t₂ ∨ addVal k t₁ = addVal k t₃ ∨ addVal k t₂ = addVal k t₃ := by
    by_contra! hdistinct
    obtain ⟨h12, h13, h23⟩ := hdistinct
    have hmin_lt : min (addVal k t₂) (min (addVal k t₁) (addVal k t₃)) < addVal k M := by
      change min (addVal k t₂) (min (addVal k t₁) (addVal k t₃)) < addVal k M at hpart3
      exact hpart3
    have hnot_top : addVal k (t₁ + t₂ + t₃ + M) ≠ ⊤ := by
      rcases lt_trichotomy (addVal k t₁) (addVal k t₂) with h1_lt_2 | h1_eq_2 | h2_lt_1
      · rcases lt_trichotomy (addVal k t₁) (addVal k t₃) with h1_lt_3 | h1_eq_3 | h3_lt_1
        · have h1_lt_M : addVal k t₁ < addVal k M :=
            (le_min h1_lt_2.le (le_min le_rfl h1_lt_3.le)).trans_lt hmin_lt
          have h1_lt_rest : addVal k t₁ < addVal k (t₂ + t₃ + M) :=
            AddValuation.map_lt_add (addVal k)
              (AddValuation.map_lt_add (addVal k) h1_lt_2 h1_lt_3) h1_lt_M
          have hrew : t₁ + t₂ + t₃ + M = t₁ + (t₂ + t₃ + M) := by abel
          rw [hrew, AddValuation.map_add_eq_of_lt_left (addVal k) h1_lt_rest]
          exact ne_top_of_lt h1_lt_3
        · exact False.elim (h13 h1_eq_3)
        · have h3_lt_M : addVal k t₃ < addVal k M :=
            (le_min (lt_trans h3_lt_1 h1_lt_2).le (le_min h3_lt_1.le le_rfl)).trans_lt hmin_lt
          have h3_lt_rest : addVal k t₃ < addVal k (t₁ + t₂ + M) :=
            AddValuation.map_lt_add (addVal k)
              (AddValuation.map_lt_add (addVal k) h3_lt_1 (lt_trans h3_lt_1 h1_lt_2)) h3_lt_M
          have hrew : t₁ + t₂ + t₃ + M = t₃ + (t₁ + t₂ + M) := by abel
          rw [hrew, AddValuation.map_add_eq_of_lt_left (addVal k) h3_lt_rest]
          exact ht₃_ne_top
      · exact False.elim (h12 h1_eq_2)
      · rcases lt_trichotomy (addVal k t₂) (addVal k t₃) with h2_lt_3 | h2_eq_3 | h3_lt_2
        · have h2_lt_M : addVal k t₂ < addVal k M :=
            (le_min le_rfl (le_min h2_lt_1.le h2_lt_3.le)).trans_lt hmin_lt
          have h2_lt_rest : addVal k t₂ < addVal k (t₁ + t₃ + M) :=
            AddValuation.map_lt_add (addVal k)
              (AddValuation.map_lt_add (addVal k) h2_lt_1 h2_lt_3) h2_lt_M
          have hrew : t₁ + t₂ + t₃ + M = t₂ + (t₁ + t₃ + M) := by abel
          rw [hrew, AddValuation.map_add_eq_of_lt_left (addVal k) h2_lt_rest]
          exact ne_top_of_lt h2_lt_3
        · exact False.elim (h23 h2_eq_3)
        · have h3_lt_M : addVal k t₃ < addVal k M :=
            (le_min h3_lt_2.le (le_min (lt_trans h3_lt_2 h2_lt_1).le le_rfl)).trans_lt hmin_lt
          have h3_lt_rest : addVal k t₃ < addVal k (t₁ + t₂ + M) :=
            AddValuation.map_lt_add (addVal k)
              (AddValuation.map_lt_add (addVal k) (lt_trans h3_lt_2 h2_lt_1) h3_lt_2) h3_lt_M
          have hrew : t₁ + t₂ + t₃ + M = t₃ + (t₁ + t₂ + M) := by abel
          rw [hrew, AddValuation.map_add_eq_of_lt_left (addVal k) h3_lt_rest]
          exact ht₃_ne_top
    rw [hsum_zero, AddValuation.map_zero (addVal k)] at hnot_top
    exact hnot_top rfl
  have hn_ne_q : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hrel12 : P₁ ≠ P₂ → Q₁ ≠ Q₂ → addVal k t₁ = addVal k t₂ →
      (n : ℚ) * ((Q₁ - Q₂).natDegree : ℚ) = ((P₁ - P₂).natDegree : ℚ) * (m : ℚ) := by
    intro hPne hQne heq
    rw [ht₁_val_of_ne hQne, ht₂_val_of_ne hPne] at heq
    have heq' :
        -((Q₁ - Q₂).natDegree : ℚ) = -(((P₁ - P₂).natDegree : ℚ) * (m : ℚ)) / (n : ℚ) :=
      WithTop.coe_inj.mp heq
    have hmul := congrArg (fun x : ℚ ↦ (n : ℚ) * x) heq'
    rw [mul_div_cancel₀ _ hn_ne_q] at hmul
    linarith
  have hrel13 : Q₁ ≠ Q₂ → addVal k t₁ = addVal k t₃ →
      (n : ℚ) * (((Q₁ - Q₂).natDegree : ℚ) + μ) = ((n : ℚ) - 1) * (m : ℚ) := by
    intro hQne heq
    rw [ht₁_val_of_ne hQne, ht₃_val] at heq
    have heq' :
        -((Q₁ - Q₂).natDegree : ℚ) = -(((n : ℚ) - 1) * (m : ℚ)) / (n : ℚ) + μ :=
      WithTop.coe_inj.mp heq
    have hmul := congrArg (fun x : ℚ ↦ (n : ℚ) * x) heq'
    rw [mul_add, mul_div_cancel₀ _ hn_ne_q] at hmul
    linarith
  have hrel23 : P₁ ≠ P₂ → addVal k t₂ = addVal k t₃ →
      (n : ℚ) * μ = ((n : ℚ) - 1 - ((P₁ - P₂).natDegree : ℚ)) * (m : ℚ) := by
    intro hPne heq
    rw [ht₂_val_of_ne hPne, ht₃_val, WithTop.coe_inj] at heq
    have hmul := congrArg (fun x : ℚ ↦ (n : ℚ) * x) heq
    rw [mul_add, mul_div_cancel₀ _ hn_ne_q, mul_div_cancel₀ _ hn_ne_q] at hmul
    linarith
  have hPeq_case : P₁ = P₂ →
      Q₁ ≠ Q₂ ∧ (n : ℚ) * (((Q₁ - Q₂).natDegree : ℚ) + μ) = ((n : ℚ) - 1) * (m : ℚ) := by
    intro hPeq
    have hQne : Q₁ ≠ Q₂ := fun hQeq ↦ hLneq (by rw [hPeq, hQeq])
    have ht₂_top : addVal k t₂ = ⊤ := by
      simp [t₂, hPeq, AddValuation.map_zero (addVal k)]
    have ht₁_ne_top : addVal k t₁ ≠ ⊤ := by rw [ht₁_val_of_ne hQne]; exact WithTop.coe_ne_top
    have h13 : addVal k t₁ = addVal k t₃ := by
      rcases htwo_eq with h12 | h13 | h23
      · exact False.elim (ht₁_ne_top (h12.trans ht₂_top))
      · exact h13
      · exact False.elim (ht₃_ne_top (h23.symm.trans ht₂_top))
    exact ⟨hQne, hrel13 hQne h13⟩
  have hQeq_case : Q₁ = Q₂ →
      P₁ ≠ P₂ ∧ (n : ℚ) * μ = ((n : ℚ) - 1 - ((P₁ - P₂).natDegree : ℚ)) * (m : ℚ) := by
    intro hQeq
    have hPne : P₁ ≠ P₂ := fun hPeq ↦ hLneq (by rw [hPeq, hQeq])
    have ht₁_top : addVal k t₁ = ⊤ := by
      simp [t₁, hQeq, AddValuation.map_zero (addVal k)]
    have ht₂_ne_top : addVal k t₂ ≠ ⊤ := by rw [ht₂_val_of_ne hPne]; exact WithTop.coe_ne_top
    have h23 : addVal k t₂ = addVal k t₃ := by
      rcases htwo_eq with h12 | h13 | h23
      · exact False.elim (ht₂_ne_top (h12.symm.trans ht₁_top))
      · exact False.elim (ht₃_ne_top (h13.symm.trans ht₁_top))
      · exact h23
    exact ⟨hPne, hrel23 hPne h23⟩
  refine ⟨?_, hPeq_case, hQeq_case⟩
  by_cases hPeq : P₁ = P₂
  · obtain ⟨hQne, hrel⟩ := hPeq_case hPeq
    exact Or.inr (Or.inl ⟨hQne, hrel⟩)
  · by_cases hQeq : Q₁ = Q₂
    · obtain ⟨hPne, hrel⟩ := hQeq_case hQeq
      exact Or.inr (Or.inr ⟨hPne, hrel⟩)
    · rcases htwo_eq with h12 | h13 | h23
      · exact Or.inl ⟨hPeq, hQeq, hrel12 hPeq hQeq h12⟩
      · exact Or.inr (Or.inl ⟨hQeq, hrel13 hQeq h13⟩)
      · exact Or.inr (Or.inr ⟨hPeq, hrel23 hPeq h23⟩)

end DegreeObstruction

end Papers.arxiv_2607_00359
