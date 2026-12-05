module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vu Trung Hieu, "A connectedness result for
   convex polynomial multi-objective optimization without boundedness", arXiv:2610.01029,
   https://arxiv.org/abs/2610.01029. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_01029.Defs

import Mathlib.Analysis.Convex.Slope
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Recession Behaviour of Convex Polynomials and the Frank–Wolfe Attainment Theorem

This module formalizes Section 2 (`\label{sec:pre}`) and the hyperplane-splitting machinery of
Section 3.3 (`\label{subs:deg}`) of `arXiv:2610.01029`:

- Univariate polynomial restriction `linePoly` along a ray `x + σ • d`, proving `lm_lindec`
  (`\label{lm:lindec}`: finite recession value implies exact affine behaviour along `d`),
  `cor_dicho` (`\label{cor:dicho}`: dichotomy between constancy and divergence to `+∞` along `d`),
  and `cor_constr` (`\label{cor:constr}`: linear decrease `g_j(x + σ d) = g_j(x) - γ_j σ` with
  `γ_j ≥ 0` for every constraint along a recession direction `d ∈ K_∞`).
- Orthogonal hyperplane decomposition along a nonzero direction `d ∈ D \ {0}` (`orthHyperplane`,
  `orthProj`, `dirCoord`, `orthHyperplaneEquiv`, and `restrictPoly`) and `prop_split`
  (`\label{prop:split}` parts (i)–(v)).
- Extraction of a nonzero recession direction from any unbounded nonempty closed convex subset of
  `Fin n → ℝ`, yielding `thm_FW` (`\label{thm:FW}`, Belousov–Klatte's Frank–Wolfe-type attainment
  theorem for convex polynomial programs) by induction on the ambient dimension `n`.
- Presentation of `Θ(ξ)` as a convex polynomial system (`\label{eq:Thetasys}`) and convexity of the
  effective domain `Λ` (`\label{eq:Lconvex}`).

## Main declarations

- `Papers.«arxiv-2610.01029».lm_lindec`
- `Papers.«arxiv-2610.01029».cor_dicho`
- `Papers.«arxiv-2610.01029».cor_constr`
- `Papers.«arxiv-2610.01029».orthHyperplane`
- `Papers.«arxiv-2610.01029».orthProj`
- `Papers.«arxiv-2610.01029».dirCoord`
- `Papers.«arxiv-2610.01029».orthHyperplaneEquiv`
- `Papers.«arxiv-2610.01029».restrictPoly`
- `Papers.«arxiv-2610.01029».prop_split`
- `Papers.«arxiv-2610.01029».exists_ne_zero_mem_recessionCone_of_not_isBounded`
- `Papers.«arxiv-2610.01029».thm_FW`
- `Papers.«arxiv-2610.01029».scalarSolutionMap_eq_polyConstraintSet`
- `Papers.«arxiv-2610.01029».convex_effectiveDomain`

## Source correspondence

- `\label{lm:lindec}` (`connected.tex:156-167`): `lm_lindec`.
- `\label{cor:dicho}` (`connected.tex:173-179`): `cor_dicho`.
- `\label{cor:constr}` (`connected.tex:186-189`): `cor_constr`.
- `\label{prop:split}` (`connected.tex:329-351`): `prop_split_mem_iff`, `prop_split_threshold`,
  `prop_split_add_span_eq`, `prop_split_image_orthProj`, `prop_split_inf_eq`,
  `prop_split_isConvexPoly_restrict`.
- `\label{thm:FW}` (`connected.tex:197-199`, Belousov–Klatte 2002): `thm_FW`.
- `\label{eq:Thetasys}` (`connected.tex:202-205`): `scalarSolutionMap_eq_polyConstraintSet`.
- `\label{eq:Lconvex}` (`connected.tex:208-210`): `convex_effectiveDomain`.
-/

@[expose] public section

namespace Papers.arxiv_2610_01029

open Set Filter Topology MvPolynomial

/-! ### Univariate Ray Polynomials and Recession Dichotomy -/

section RecessionLemmas

variable {n s : ℕ}

/-- Restriction of `p : MvPolynomial (Fin n) ℝ` to the line `σ ↦ x + σ • d` as a univariate
polynomial in `ℝ[X]`. -/
noncomputable def linePoly (p : MvPolynomial (Fin n) ℝ) (x d : Fin n → ℝ) : Polynomial ℝ :=
  MvPolynomial.aeval (fun i ↦ Polynomial.C (x i) + Polynomial.C (d i) * Polynomial.X) p

/-- Evaluating `linePoly p x d` at `σ : ℝ` gives `polyEval p (x + σ • d)`. -/
@[simp]
theorem eval_linePoly (p : MvPolynomial (Fin n) ℝ) (x d : Fin n → ℝ) (σ : ℝ) :
    (linePoly p x d).eval σ = polyEval p (x + σ • d) := by
  have hcomp : Polynomial.evalRingHom σ (linePoly p x d) =
      MvPolynomial.eval₂ ((Polynomial.evalRingHom σ).comp (algebraMap ℝ (Polynomial ℝ)))
        (fun i ↦ Polynomial.evalRingHom σ
          (Polynomial.C (x i) + Polynomial.C (d i) * Polynomial.X)) p :=
    MvPolynomial.hom_eval₂ p (algebraMap ℝ (Polynomial ℝ)) (Polynomial.evalRingHom σ) _
  have hring : (Polynomial.evalRingHom σ).comp (algebraMap ℝ (Polynomial ℝ)) = RingHom.id ℝ := by
    ext r; simp
  rw [hring] at hcomp
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X] at hcomp
  change Polynomial.eval σ (linePoly p x d) = MvPolynomial.eval (x + σ • d) p
  rw [hcomp]
  simp only [MvPolynomial.eval]
  congr 1
  ext i
  simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- If `p` is convex on `ℝ^n`, then `σ ↦ (linePoly p x d).eval σ` is convex on `ℝ`. -/
theorem convexOn_eval_linePoly {p : MvPolynomial (Fin n) ℝ} (hp : IsConvexPoly p)
    (x d : Fin n → ℝ) : ConvexOn ℝ Set.univ (fun σ : ℝ ↦ (linePoly p x d).eval σ) := by
  refine ⟨convex_univ, fun σ₁ _ σ₂ _ a b ha hb hab ↦ ?_⟩
  simp only [eval_linePoly, smul_eq_mul]
  have hlin : x + (a * σ₁ + b * σ₂) • d = a • (x + σ₁ • d) + b • (x + σ₂ • d) := by
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc x i + (a * σ₁ + b * σ₂) * d i
        = (a + b) * x i + (a * σ₁ + b * σ₂) * d i := by rw [hab, one_mul]
      _ = a * (x i + σ₁ * d i) + b * (x i + σ₂ * d i) := by ring
  rw [hlin]
  exact hp.2 (mem_univ _) (mem_univ _) ha hb hab

/-- A univariate polynomial of degree `≥ 1` with strictly negative leading coefficient tends to
`-∞` as `σ → +∞`. -/
private lemma tendsto_atBot_of_leadingCoeff_neg {q : Polynomial ℝ}
    (hdeg : 1 ≤ q.natDegree) (hlc : q.leadingCoeff < 0) :
    Tendsto (fun σ : ℝ ↦ q.eval σ) atTop atBot := by
  have hdeg' : 0 < q.degree := by
    have hq0 : q ≠ 0 := by intro h0; simp [h0] at hdeg
    rw [Polynomial.degree_eq_natDegree hq0]
    exact_mod_cast (by omega : 0 < q.natDegree)
  exact Polynomial.tendsto_atBot_of_leadingCoeff_nonpos hdeg' hlc.le

/-- For a univariate polynomial `q` of degree `≥ 2` with positive leading coefficient, the
difference quotient `(q(σ) - q(0)) / σ` tends to `+∞` as `σ → +∞`. -/
private lemma tendsto_div_sub_atTop_of_two_le_natDegree {q : Polynomial ℝ}
    (hdeg : 2 ≤ q.natDegree) (hlc : 0 < q.leadingCoeff) :
    Tendsto (fun σ : ℝ ↦ (q.eval σ - q.eval 0) / σ) atTop atTop := by
  let P : Polynomial ℝ := q - Polynomial.C (q.eval 0)
  let Q : Polynomial ℝ := Polynomial.X
  have hq_ne : q ≠ 0 := by intro h0; simp [h0] at hdeg
  have hC_deg : (Polynomial.C (q.eval 0)).natDegree < q.natDegree := by
    rw [Polynomial.natDegree_C]; omega
  have hP_eq : P = q + -Polynomial.C (q.eval 0) := sub_eq_add_neg _ _
  have hP_natDeg : P.natDegree = q.natDegree := by
    rw [hP_eq]
    refine Polynomial.natDegree_add_eq_left_of_natDegree_lt ?_
    rwa [Polynomial.natDegree_neg]
  have hP_ne : P ≠ 0 := by
    intro hP0; rw [hP0, Polynomial.natDegree_zero] at hP_natDeg; omega
  have hP_lc : P.leadingCoeff = q.leadingCoeff := by
    rw [hP_eq, add_comm]
    refine Polynomial.leadingCoeff_add_of_degree_lt ?_
    rw [Polynomial.degree_neg, Polynomial.degree_eq_natDegree hq_ne]
    have hC0 : (Polynomial.C (q.eval 0)).degree ≤ (0 : WithBot ℕ) := Polynomial.degree_C_le
    exact hC0.trans_lt (by exact_mod_cast (by omega : 0 < q.natDegree))
  have hdeg_gt : Q.degree < P.degree := by
    have hQX : Q.degree = 1 := Polynomial.degree_X
    rw [hQX, Polynomial.degree_eq_natDegree hP_ne, hP_natDeg]
    exact_mod_cast (by omega : 1 < q.natDegree)
  have hdiv := Polynomial.div_tendsto_atTop_of_degree_gt' (P := P) (Q := Q) hdeg_gt
    (by rw [hP_lc, Polynomial.leadingCoeff_X (R := ℝ), div_one]; exact hlc)
  simpa [P, Q, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X] using hdiv

/-- Any convex univariate polynomial whose forward difference quotients `(q(σ) - q(0)) / σ` are
bounded above for `σ > 0` has degree at most `1`. -/
private lemma natDegree_le_one_of_convexOn_of_bddAbove {q : Polynomial ℝ}
    (hq : ConvexOn ℝ Set.univ (fun σ : ℝ ↦ q.eval σ))
    (hbdd : ∃ B : ℝ, ∀ σ : ℝ, 0 < σ → (q.eval σ - q.eval 0) / σ ≤ B) :
    q.natDegree ≤ 1 := by
  by_contra hgt
  have hdeg2 : 2 ≤ q.natDegree := by omega
  have hq_ne : q ≠ 0 := by intro h0; simp [h0] at hdeg2
  have hlc_ne : q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hq_ne
  rcases lt_or_gt_of_ne hlc_ne with hlc_neg | hlc_pos
  · have hge : ∀ σ : ℝ, 1 ≤ σ → q.eval 1 - q.eval 0 ≤ (q.eval σ - q.eval 0) / σ := by
      intro σ hσ
      rcases eq_or_lt_of_le hσ with rfl | h1σ
      · simp
      · have hs := hq.secant_mono_aux1 (mem_univ (0 : ℝ)) (mem_univ σ)
          (by norm_num : (0 : ℝ) < 1) h1σ
        rw [sub_zero, sub_zero] at hs
        rw [le_div_iff₀ (by linarith)]
        linarith
    have hlow : ∀ σ : ℝ, 1 ≤ σ → q.eval 0 + (q.eval 1 - q.eval 0) * σ ≤ q.eval σ := by
      intro σ hσ
      have := hge σ hσ
      rw [le_div_iff₀ (by linarith)] at this
      linarith
    let lin : Polynomial ℝ :=
      Polynomial.C (q.eval 0) + Polynomial.C (q.eval 1 - q.eval 0) * Polynomial.X
    let q' : Polynomial ℝ := q - lin
    have hlin_deg : (-lin).natDegree ≤ 1 := by
      rw [Polynomial.natDegree_neg]
      exact (Polynomial.natDegree_add_le _ _).trans (max_le (by simp)
        ((Polynomial.natDegree_mul_le).trans (by simp)))
    have hq'_eq : q' = q + -lin := sub_eq_add_neg _ _
    have hq'_deg : q'.natDegree = q.natDegree := by
      rw [hq'_eq]
      exact Polynomial.natDegree_add_eq_left_of_natDegree_lt (by omega)
    have hq'_lc : q'.leadingCoeff = q.leadingCoeff := by
      rw [hq'_eq, add_comm]
      apply Polynomial.leadingCoeff_add_of_degree_lt
      rw [Polynomial.degree_eq_natDegree hq_ne]
      calc (-lin).degree ≤ (1 : ℕ) := Polynomial.degree_le_iff_coeff_zero _ _ |>.mpr fun m hm ↦ by
            have hm1 : 1 < m := WithBot.coe_lt_coe.mp hm
            have : (-lin).natDegree < m := by omega
            exact Polynomial.coeff_eq_zero_of_natDegree_lt this
        _ < q.natDegree := by exact_mod_cast (by omega : 1 < q.natDegree)
    have hq'_bot : Tendsto (fun σ : ℝ ↦ q'.eval σ) atTop atBot :=
      tendsto_atBot_of_leadingCoeff_neg (q := q') (by omega) (by linarith)
    obtain ⟨σ, hσneg, hσ1⟩ :=
      ((hq'_bot.eventually (eventually_lt_atBot 0)).and (eventually_ge_atTop (1 : ℝ))).exists
    have hval : q'.eval σ = q.eval σ - (q.eval 0 + (q.eval 1 - q.eval 0) * σ) := by
      simp [q', lin]
    linarith [hlow σ hσ1]
  · obtain ⟨B, hB⟩ := hbdd
    have htop := tendsto_div_sub_atTop_of_two_le_natDegree hdeg2 hlc_pos
    obtain ⟨σ, hσgt, hσ0⟩ :=
      ((htop.eventually (eventually_gt_atTop B)).and (eventually_gt_atTop (0 : ℝ))).exists
    linarith [hB σ hσ0]

/-- Evaluation formula for univariate polynomials of degree at most `1`. -/
private lemma eval_eq_of_natDegree_le_one {q : Polynomial ℝ} (hdeg : q.natDegree ≤ 1) (σ : ℝ) :
    q.eval σ = q.eval 0 + q.coeff 1 * σ := by
  have hq := Polynomial.eq_X_add_C_of_natDegree_le_one hdeg
  have h0 : q.eval 0 = q.coeff 0 := by
    conv_lhs => rw [hq]
    simp
  conv_lhs => rw [hq]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, h0]
  ring

/-- `polyRecessionFun p d` is never `⊥`. -/
theorem polyRecessionFun_ne_bot (p : MvPolynomial (Fin n) ℝ) (d : Fin n → ℝ) :
    polyRecessionFun p d ≠ ⊥ := by
  have hprop : TauCeti.IsProper (fun x : Fin n → ℝ ↦ (polyEval p x : EReal)) :=
    TauCeti.isProper_coe _
  exact hprop.recessionFun_ne_bot d

/-- **Lemma `\label{lm:lindec}` (affine along `d`)**: If `p` is a convex polynomial on `ℝ^n` and
`p^∞(d) < +∞`, then `p(x + σ d) = p(x) + p^∞(d) · σ` for all `x ∈ ℝ^n` and `σ ∈ ℝ`. -/
theorem lm_lindec {p : MvPolynomial (Fin n) ℝ} (hp : IsConvexPoly p)
    {d : Fin n → ℝ} (hd : polyRecessionFun p d < ⊤) (x : Fin n → ℝ) (σ : ℝ) :
    polyEval p (x + σ • d) = polyEval p x + (polyRecessionFun p d).toReal * σ := by
  let c : ℝ := (polyRecessionFun p d).toReal
  have hc_coe : (c : EReal) = polyRecessionFun p d :=
    EReal.coe_toReal hd.ne (polyRecessionFun_ne_bot p d)
  let q : Polynomial ℝ := linePoly p x d
  have hbdd : ∃ B : ℝ, ∀ t : ℝ, 0 < t → (q.eval t - q.eval 0) / t ≤ B := by
    refine ⟨c, fun t ht ↦ ?_⟩
    have hle := TauCeti.mul_sub_toReal_le_recessionFun
      (f := fun y : Fin n → ℝ ↦ (polyEval p y : EReal)) (x := x) (d := d)
      (EReal.coe_ne_top _) (EReal.coe_ne_bot _) ht
    rw [← polyRecessionFun_def, ← hc_coe] at hle
    have hcast : ((t⁻¹ * (polyEval p (x + t • d) - polyEval p x) : ℝ) : EReal) ≤
        (c : EReal) := by
      simpa [EReal.coe_sub, EReal.coe_mul] using hle
    have hr := EReal.coe_le_coe_iff.mp hcast
    simpa [q, div_eq_inv_mul] using hr
  have hdeg : q.natDegree ≤ 1 :=
    natDegree_le_one_of_convexOn_of_bddAbove (convexOn_eval_linePoly hp x d) hbdd
  have hslope : q.coeff 1 = c := by
    have h1 := TauCeti.mul_sub_toReal_le_recessionFun
      (f := fun y : Fin n → ℝ ↦ (polyEval p y : EReal)) (x := x) (d := d)
      (EReal.coe_ne_top _) (EReal.coe_ne_bot _) zero_lt_one
    rw [← polyRecessionFun_def, ← hc_coe] at h1
    have h1r : polyEval p (x + (1 : ℝ) • d) - polyEval p x ≤ c := by
      have hcast : (((1 : ℝ)⁻¹ * (polyEval p (x + (1 : ℝ) • d) - polyEval p x) : ℝ) : EReal) ≤
          (c : EReal) := by
        simpa [EReal.coe_sub, EReal.coe_mul] using h1
      simpa using EReal.coe_le_coe_iff.mp hcast
    have hev1 : polyEval p (x + (1 : ℝ) • d) = polyEval p x + q.coeff 1 := by
      have := eval_eq_of_natDegree_le_one hdeg 1
      simpa [q] using this
    have hle_c : q.coeff 1 ≤ c := by linarith
    have hge_c : c ≤ q.coeff 1 := by
      rw [← EReal.coe_le_coe_iff, hc_coe, polyRecessionFun_def, TauCeti.recessionFun_def]
      refine sSup_le ?_
      rintro _ ⟨y, _, _, t, ht, rfl⟩
      have hq_y : (linePoly p y d).natDegree ≤ 1 := by
        refine natDegree_le_one_of_convexOn_of_bddAbove (convexOn_eval_linePoly hp y d)
          ⟨c, fun s hs ↦ ?_⟩
        have hle := TauCeti.mul_sub_toReal_le_recessionFun
          (f := fun z : Fin n → ℝ ↦ (polyEval p z : EReal)) (x := y) (d := d)
          (EReal.coe_ne_top _) (EReal.coe_ne_bot _) hs
        rw [← polyRecessionFun_def, ← hc_coe] at hle
        have hcast : ((s⁻¹ * (polyEval p (y + s • d) - polyEval p y) : ℝ) : EReal) ≤
            (c : EReal) := by
          simpa [EReal.coe_sub, EReal.coe_mul] using hle
        simpa [div_eq_inv_mul] using EReal.coe_le_coe_iff.mp hcast
      have hconv_xy : (linePoly p y d).coeff 1 = q.coeff 1 := by
        let Cxy : ℝ := |polyEval p x + polyEval p ((2 : ℝ) • y - x) - 2 * polyEval p y|
        have hCxy : 0 ≤ Cxy := abs_nonneg _
        have hdiff : ∀ s : ℝ, 0 < s →
            s * (linePoly p y d).coeff 1 ≤ s * q.coeff 1 + Cxy := by
          intro s hs
          have hmid := hp.2 (mem_univ (x + (2 * s) • d)) (mem_univ ((2 : ℝ) • y - x))
            (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
          have hpt : (1 / 2 : ℝ) • (x + (2 * s) • d) + (1 / 2 : ℝ) • ((2 : ℝ) • y - x) =
              y + s • d := by
            ext i; simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
          rw [hpt] at hmid
          simp only [smul_eq_mul] at hmid
          have hy_lin : polyEval p (y + s • d) = polyEval p y + (linePoly p y d).coeff 1 * s := by
            simpa using eval_eq_of_natDegree_le_one hq_y s
          have hx_lin : polyEval p (x + (2 * s) • d) = polyEval p x + q.coeff 1 * (2 * s) := by
            simpa [q] using eval_eq_of_natDegree_le_one hdeg (2 * s)
          have habs : polyEval p x + polyEval p ((2 : ℝ) • y - x) - 2 * polyEval p y ≤ Cxy :=
            le_abs_self _
          linarith
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt2
        · let Cyx : ℝ := |polyEval p y + polyEval p ((2 : ℝ) • x - y) - 2 * polyEval p x|
          have hCyx : 0 ≤ Cyx := abs_nonneg _
          have hdiff' : ∀ s : ℝ, 0 < s →
              s * q.coeff 1 ≤ s * (linePoly p y d).coeff 1 + Cyx := by
            intro s hs
            have hmid := hp.2 (mem_univ (y + (2 * s) • d)) (mem_univ ((2 : ℝ) • x - y))
              (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
            have hpt : (1 / 2 : ℝ) • (y + (2 * s) • d) + (1 / 2 : ℝ) • ((2 : ℝ) • x - y) =
                x + s • d := by
              ext i; simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
            rw [hpt] at hmid
            simp only [smul_eq_mul] at hmid
            have hy_lin : polyEval p (y + (2 * s) • d) =
                polyEval p y + (linePoly p y d).coeff 1 * (2 * s) := by
              simpa using eval_eq_of_natDegree_le_one hq_y (2 * s)
            have hx_lin : polyEval p (x + s • d) = polyEval p x + q.coeff 1 * s := by
              simpa [q] using eval_eq_of_natDegree_le_one hdeg s
            have habs : polyEval p y + polyEval p ((2 : ℝ) • x - y) - 2 * polyEval p x ≤ Cyx :=
              le_abs_self _
            linarith
          let s := (Cyx + 1) / (q.coeff 1 - (linePoly p y d).coeff 1)
          have hs : 0 < s := div_pos (by positivity) (sub_pos.mpr hlt)
          have h1 := hdiff' s hs
          have h2 : s * (q.coeff 1 - (linePoly p y d).coeff 1) = Cyx + 1 :=
            div_mul_cancel₀ _ (sub_ne_zero.mpr (ne_of_gt hlt))
          linarith
        · let s := (Cxy + 1) / ((linePoly p y d).coeff 1 - q.coeff 1)
          have hs : 0 < s := div_pos (by positivity) (sub_pos.mpr hgt2)
          have h1 := hdiff s hs
          have h2 : s * ((linePoly p y d).coeff 1 - q.coeff 1) = Cxy + 1 :=
            div_mul_cancel₀ _ (sub_ne_zero.mpr (ne_of_gt hgt2))
          linarith
      have hy_val : polyEval p (y + t • d) - polyEval p y = q.coeff 1 * t := by
        have := eval_eq_of_natDegree_le_one hq_y t
        rw [hconv_xy] at this
        have h0 : (linePoly p y d).eval 0 = polyEval p y := by simp
        rw [eval_linePoly, h0] at this
        linarith
      have hquot : ((t⁻¹ : ℝ) : EReal) *
          ((polyEval p (y + t • d) : EReal) - ((polyEval p y : EReal).toReal : EReal)) =
          (q.coeff 1 : EReal) := by
        rw [EReal.toReal_coe, ← EReal.coe_sub, ← EReal.coe_mul, hy_val,
          mul_comm (q.coeff 1), ← mul_assoc, inv_mul_cancel₀ ht.ne', one_mul]
      rw [hquot]
    exact le_antisymm hle_c hge_c
  have hfin := eval_eq_of_natDegree_le_one hdeg σ
  rw [hslope] at hfin
  simpa [q] using hfin

/-- **Corollary `\label{cor:dicho}` (dichotomy)**: If a convex polynomial `p` is bounded from
below on some ray `{x₀ + t • d | t ≥ 0}`, then either `p` is constant along `d` or
`p(x + σ • d) → +∞` as `σ → +∞` for every `x`. -/
theorem cor_dicho {p : MvPolynomial (Fin n) ℝ} (hp : IsConvexPoly p) {d : Fin n → ℝ}
    (hbdd : ∃ (x₀ : Fin n → ℝ) (M : ℝ), ∀ t : ℝ, 0 ≤ t → M ≤ polyEval p (x₀ + t • d)) :
    Xor (∀ (x : Fin n → ℝ) (σ : ℝ), polyEval p (x + σ • d) = polyEval p x)
      (∀ x : Fin n → ℝ, Tendsto (fun σ : ℝ ↦ polyEval p (x + σ • d)) atTop atTop) := by
  have hnonneg : (0 : EReal) ≤ polyRecessionFun p d := by
    by_contra hlt
    rw [not_le] at hlt
    have hfin : polyRecessionFun p d < ⊤ := hlt.trans (EReal.coe_lt_top 0)
    have hc_neg : (polyRecessionFun p d).toReal < 0 := by
      have hcoe : (((polyRecessionFun p d).toReal : ℝ) : EReal) = polyRecessionFun p d :=
        EReal.coe_toReal hfin.ne (polyRecessionFun_ne_bot p d)
      rw [← hcoe] at hlt
      exact EReal.coe_lt_coe_iff.mp hlt
    obtain ⟨x₀, M, hM⟩ := hbdd
    let σ := max 0 ((M - 1 - polyEval p x₀) / (polyRecessionFun p d).toReal)
    have hσ0 : 0 ≤ σ := le_max_left _ _
    have hlin := lm_lindec hp hfin x₀ σ
    have hge : (M - 1 - polyEval p x₀) / (polyRecessionFun p d).toReal ≤ σ := le_max_right _ _
    have hmul : (polyRecessionFun p d).toReal * σ ≤ M - 1 - polyEval p x₀ := by
      have := mul_le_mul_of_nonpos_left hge hc_neg.le
      rwa [mul_div_cancel₀ _ hc_neg.ne] at this
    linarith [hM σ hσ0]
  rcases eq_or_lt_of_le hnonneg with hzero | hpos
  · left
    refine ⟨fun x σ ↦ ?_, fun hall ↦ ?_⟩
    · have hfin : polyRecessionFun p d < ⊤ := by rw [← hzero]; exact EReal.coe_lt_top 0
      rw [lm_lindec hp hfin x σ, ← hzero]
      simp
    · have h0 := hall 0
      have hconst : (fun σ : ℝ ↦ polyEval p (0 + σ • d)) = fun _ ↦ polyEval p 0 := by
        ext σ
        have hfin : polyRecessionFun p d < ⊤ := by rw [← hzero]; exact EReal.coe_lt_top 0
        rw [lm_lindec hp hfin 0 σ, ← hzero]
        simp
      rw [hconst] at h0
      exact not_tendsto_nhds_of_tendsto_atTop h0 (polyEval p 0) tendsto_const_nhds
  · right
    refine ⟨fun x ↦ ?_, fun hconst ↦ ?_⟩
    · by_cases hfin : polyRecessionFun p d < ⊤
      · have hc_pos : 0 < (polyRecessionFun p d).toReal := by
          have hcoe : (((polyRecessionFun p d).toReal : ℝ) : EReal) = polyRecessionFun p d :=
            EReal.coe_toReal hfin.ne (polyRecessionFun_ne_bot p d)
          rw [← hcoe] at hpos
          exact EReal.coe_lt_coe_iff.mp hpos
        have heq : (fun σ : ℝ ↦ polyEval p (x + σ • d)) =
            fun σ : ℝ ↦ polyEval p x + (polyRecessionFun p d).toReal * σ := by
          ext σ; exact lm_lindec hp hfin x σ
        rw [heq]
        exact Filter.tendsto_atTop_add_const_left atTop (polyEval p x)
          (Tendsto.const_mul_atTop hc_pos tendsto_id)
      · rw [not_lt, top_le_iff] at hfin
        have hprop : TauCeti.IsProper (fun y : Fin n → ℝ ↦ (polyEval p y : EReal)) :=
          TauCeti.isProper_coe _
        have hconv_epi : Convex ℝ {q : (Fin n → ℝ) × ℝ | (polyEval p q.1 : EReal) ≤ q.2} := by
          have heq : {q : (Fin n → ℝ) × ℝ | (polyEval p q.1 : EReal) ≤ q.2} =
              {q : (Fin n → ℝ) × ℝ | q.1 ∈ Set.univ ∧ polyEval p q.1 ≤ q.2} := by
            ext q; simp
          rw [heq]
          exact hp.convex_epigraph
        have hlsc : LowerSemicontinuous (fun y : Fin n → ℝ ↦ (polyEval p y : EReal)) :=
          EReal.continuous_coe_iff.mpr (continuous_polyEval p) |>.lowerSemicontinuous
        have hlim := TauCeti.tendsto_recessionQuotient_atTop_recessionFun hprop hconv_epi hlsc
          (EReal.coe_ne_top (polyEval p x)) d
        rw [← polyRecessionFun_def, hfin] at hlim
        rw [tendsto_atTop]
        intro B
        let M := max 1 (|B - polyEval p x| + 1)
        obtain ⟨R, hR⟩ :=
          eventually_atTop.mp ((tendsto_order.mp hlim).1 (M : EReal) (EReal.coe_lt_top M))
        rw [eventually_atTop]
        refine ⟨max 1 R, fun σ hσ ↦ ?_⟩
        have hσR : R ≤ σ := (le_max_right 1 R).trans hσ
        have hσ1 : 1 ≤ σ := (le_max_left 1 R).trans hσ
        have hσ0 : 0 < σ := by linarith
        have hgt := hR σ hσR
        have hcast : (M : EReal) <
            ((σ⁻¹ * (polyEval p (x + σ • d) - polyEval p x) : ℝ) : EReal) := by
          simpa [EReal.coe_sub, EReal.coe_mul] using hgt
        have hr := EReal.coe_lt_coe_iff.mp hcast
        rw [inv_mul_eq_div, lt_div_iff₀ hσ0] at hr
        have hM1 : 1 ≤ M := le_max_left _ _
        have hM2 : B - polyEval p x + 1 ≤ M := by
          have := le_abs_self (B - polyEval p x)
          linarith [le_max_right (1 : ℝ) (|B - polyEval p x| + 1)]
        have hMσ : M ≤ M * σ := le_mul_of_one_le_right (by linarith) hσ1
        linarith
    · have hle0 : polyRecessionFun p d ≤ 0 := by
        rw [polyRecessionFun_def, TauCeti.recessionFun_def]
        refine sSup_le ?_
        rintro _ ⟨y, _, _, t, ht, rfl⟩
        rw [hconst y t, EReal.toReal_coe, ← EReal.coe_sub, sub_self, EReal.coe_zero, mul_zero]
      exact not_lt_of_ge hle0 hpos

/-- **Corollary `\label{cor:constr}` (constraints)**: For every recession direction `d ∈ K_∞`
and every constraint `g_j`, there exists `γ_j ≥ 0` such that
`g_j(x + σ • d) = g_j(x) - γ_j * σ` for all `x` and `σ`. -/
theorem cor_constr {g : Fin s → MvPolynomial (Fin n) ℝ} (hg : ∀ j, IsConvexPoly (g j))
    (hK : (polyConstraintSet g).Nonempty) {d : Fin n → ℝ}
    (hd : d ∈ Set.recessionCone ℝ (polyConstraintSet g)) (j : Fin s) :
    ∃ γ : ℝ, 0 ≤ γ ∧
      ∀ (x : Fin n → ℝ) (σ : ℝ), polyEval (g j) (x + σ • d) = polyEval (g j) x - γ * σ := by
  obtain ⟨x₀, hx₀⟩ := hK
  have hle_zero : polyRecessionFun (g j) d ≤ 0 := by
    by_contra hpos
    rw [not_le] at hpos
    have hprop : TauCeti.IsProper (fun y : Fin n → ℝ ↦ (polyEval (g j) y : EReal)) :=
      TauCeti.isProper_coe _
    have hconv_epi : Convex ℝ {q : (Fin n → ℝ) × ℝ | (polyEval (g j) q.1 : EReal) ≤ q.2} := by
      have heq : {q : (Fin n → ℝ) × ℝ | (polyEval (g j) q.1 : EReal) ≤ q.2} =
          {q : (Fin n → ℝ) × ℝ | q.1 ∈ Set.univ ∧ polyEval (g j) q.1 ≤ q.2} := by
        ext q; simp
      rw [heq]
      exact (hg j).convex_epigraph
    have hlsc : LowerSemicontinuous (fun y : Fin n → ℝ ↦ (polyEval (g j) y : EReal)) :=
      EReal.continuous_coe_iff.mpr (continuous_polyEval (g j)) |>.lowerSemicontinuous
    have hlim := TauCeti.tendsto_recessionQuotient_atTop_recessionFun hprop hconv_epi hlsc
      (EReal.coe_ne_top (polyEval (g j) x₀)) d
    rw [← polyRecessionFun_def] at hlim
    have hg0_le : polyEval (g j) x₀ ≤ 0 := hx₀ j
    obtain ⟨c, hc_pos, hc_lt⟩ :
        ∃ c : ℝ, 0 < c ∧ (c : EReal) < polyRecessionFun (g j) d := by
      rcases eq_or_lt_of_le (le_top : polyRecessionFun (g j) d ≤ ⊤) with htop | hfin
      · exact ⟨1, zero_lt_one, htop ▸ EReal.coe_lt_top 1⟩
      · have hcoe : (((polyRecessionFun (g j) d).toReal : ℝ) : EReal) =
            polyRecessionFun (g j) d :=
          EReal.coe_toReal hfin.ne (polyRecessionFun_ne_bot (g j) d)
        rw [← hcoe] at hpos
        have hposr := EReal.coe_lt_coe_iff.mp hpos
        refine ⟨(polyRecessionFun (g j) d).toReal / 2, half_pos hposr, ?_⟩
        rw [← hcoe]
        exact EReal.coe_lt_coe_iff.mpr (half_lt_self hposr)
    obtain ⟨σ', hσ'_gt, hσ'_lim⟩ :=
      ((eventually_gt_atTop (max 1 ((-polyEval (g j) x₀ + 1) / c))).and
        ((tendsto_order.mp hlim).1 (c : EReal) hc_lt)).exists
    have hσ'0 : 0 < σ' :=
      lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hσ'_gt.le)
    have hcast' : (c : EReal) <
        ((σ'⁻¹ * (polyEval (g j) (x₀ + σ' • d) - polyEval (g j) x₀) : ℝ) : EReal) := by
      simpa [EReal.coe_sub, EReal.coe_mul] using hσ'_lim
    have hr' := EReal.coe_lt_coe_iff.mp hcast'
    rw [inv_mul_eq_div, lt_div_iff₀ hσ'0] at hr'
    have hmem' : x₀ + σ' • d ∈ polyConstraintSet g :=
      Set.mem_recessionCone.mp hd x₀ hx₀ σ' hσ'0.le
    have hg_le' : polyEval (g j) (x₀ + σ' • d) ≤ 0 := hmem' j
    have hgt_div : (-polyEval (g j) x₀ + 1) / c < σ' :=
      lt_of_le_of_lt (le_max_right _ _) hσ'_gt
    have hmul' : -polyEval (g j) x₀ + 1 < σ' * c := by
      rwa [div_lt_iff₀ hc_pos] at hgt_div
    linarith
  have hfin : polyRecessionFun (g j) d < ⊤ :=
    lt_of_le_of_lt hle_zero (EReal.coe_lt_top 0)
  have hc_nonpos : (polyRecessionFun (g j) d).toReal ≤ 0 := by
    have hcoe : (((polyRecessionFun (g j) d).toReal : ℝ) : EReal) = polyRecessionFun (g j) d :=
      EReal.coe_toReal hfin.ne (polyRecessionFun_ne_bot (g j) d)
    rw [← hcoe] at hle_zero
    exact EReal.coe_le_coe_iff.mp hle_zero
  refine ⟨-(polyRecessionFun (g j) d).toReal, neg_nonneg.mpr hc_nonpos, fun x σ ↦ ?_⟩
  rw [lm_lindec (hg j) hfin x σ]
  ring

end RecessionLemmas

/-! ### Orthogonal Hyperplane Splitting (`\label{prop:split}`) -/

section HyperplaneSplitting

variable {n s : ℕ}

/-- Standard Euclidean dot product on `Fin n → ℝ`. -/
def euclidDot (x y : Fin n → ℝ) : ℝ :=
  ∑ i, x i * y i

/-- Definitional equality for `euclidDot`. -/
theorem euclidDot_def (x y : Fin n → ℝ) : euclidDot x y = ∑ i, x i * y i := rfl

@[simp]
theorem euclidDot_zero_left (y : Fin n → ℝ) : euclidDot 0 y = 0 := by
  simp [euclidDot]

@[simp]
theorem euclidDot_zero_right (x : Fin n → ℝ) : euclidDot x 0 = 0 := by
  simp [euclidDot]

theorem euclidDot_comm (x y : Fin n → ℝ) : euclidDot x y = euclidDot y x := by
  simp only [euclidDot, mul_comm]

theorem euclidDot_add_right (d x y : Fin n → ℝ) :
    euclidDot d (x + y) = euclidDot d x + euclidDot d y := by
  simp [euclidDot, mul_add, Finset.sum_add_distrib]

theorem euclidDot_smul_right (d x : Fin n → ℝ) (c : ℝ) :
    euclidDot d (c • x) = c * euclidDot d x := by
  simp only [euclidDot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ by ring

theorem euclidDot_self_nonneg (d : Fin n → ℝ) : 0 ≤ euclidDot d d :=
  Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (d i)

theorem euclidDot_self_pos {d : Fin n → ℝ} (hd : d ≠ 0) : 0 < euclidDot d d := by
  refine lt_of_le_of_ne (euclidDot_self_nonneg d) (fun h0 ↦ hd ?_)
  have hall := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ mul_self_nonneg (d i)).mp h0.symm
  ext i
  exact mul_self_eq_zero.mp (hall i (Finset.mem_univ i))

/-- Linear functional `x ↦ euclidDot d x` on `Fin n → ℝ`. -/
def euclidDotLinear (d : Fin n → ℝ) : (Fin n → ℝ) →ₗ[ℝ] ℝ where
  toFun := euclidDot d
  map_add' := euclidDot_add_right d
  map_smul' c x := by simp [euclidDot_smul_right]

/-- The orthogonal hyperplane `H = d^\perp = {x | euclidDot d x = 0}` (`\label{prop:split}`). -/
def orthHyperplane (d : Fin n → ℝ) : Submodule ℝ (Fin n → ℝ) :=
  LinearMap.ker (euclidDotLinear d)

@[simp]
theorem mem_orthHyperplane_iff {d x : Fin n → ℝ} :
    x ∈ orthHyperplane d ↔ euclidDot d x = 0 := Iff.rfl

/-- Scalar coordinate `π_d(x) = ⟨d, x⟩ / ⟨d, d⟩` along `d`. -/
noncomputable def dirCoord (d x : Fin n → ℝ) : ℝ :=
  euclidDot d x / euclidDot d d

/-- Definitional equality for `dirCoord`. -/
theorem dirCoord_def (d x : Fin n → ℝ) : dirCoord d x = euclidDot d x / euclidDot d d := rfl

/-- Orthogonal projection `π_H(x) = x - π_d(x) • d` onto `H = d^\perp`. -/
noncomputable def orthProj (d x : Fin n → ℝ) : Fin n → ℝ :=
  x - dirCoord d x • d

/-- Definitional equality for `orthProj`. -/
theorem orthProj_def (d x : Fin n → ℝ) : orthProj d x = x - dirCoord d x • d := rfl

theorem orthProj_mem_orthHyperplane {d : Fin n → ℝ} (hd : d ≠ 0) (x : Fin n → ℝ) :
    orthProj d x ∈ orthHyperplane d := by
  have hne : euclidDot d d ≠ 0 := (euclidDot_self_pos hd).ne'
  rw [mem_orthHyperplane_iff, orthProj, sub_eq_add_neg, euclidDot_add_right, ← neg_smul,
    euclidDot_smul_right, dirCoord, neg_mul, div_mul_cancel₀ _ hne]
  ring

theorem orthProj_add_dirCoord_smul (d x : Fin n → ℝ) :
    orthProj d x + dirCoord d x • d = x :=
  sub_add_cancel x _

theorem dirCoord_add_smul {d : Fin n → ℝ} (hd : d ≠ 0) (x : Fin n → ℝ) (σ : ℝ) :
    dirCoord d (x + σ • d) = dirCoord d x + σ := by
  have hne : euclidDot d d ≠ 0 := (euclidDot_self_pos hd).ne'
  simp only [dirCoord, euclidDot_add_right, euclidDot_smul_right]
  rw [add_div, mul_div_cancel_right₀ _ hne]

theorem orthProj_add_smul {d : Fin n → ℝ} (hd : d ≠ 0) (x : Fin n → ℝ) (σ : ℝ) :
    orthProj d (x + σ • d) = orthProj d x := by
  simp only [orthProj, dirCoord_add_smul hd, add_smul]
  abel

theorem orthProj_eq_self {d z : Fin n → ℝ} (hz : z ∈ orthHyperplane d) :
    orthProj d z = z := by
  simp [orthProj, dirCoord, mem_orthHyperplane_iff.mp hz]

theorem dirCoord_eq_zero {d z : Fin n → ℝ} (hz : z ∈ orthHyperplane d) :
    dirCoord d z = 0 := by
  simp [dirCoord, mem_orthHyperplane_iff.mp hz]

theorem dirCoord_smul_self {d : Fin n → ℝ} (hd : d ≠ 0) (σ : ℝ) :
    dirCoord d (σ • d) = σ := by
  have hne : euclidDot d d ≠ 0 := (euclidDot_self_pos hd).ne'
  simp [dirCoord, euclidDot_smul_right, mul_div_cancel_right₀ _ hne]

theorem continuous_dirCoord (d : Fin n → ℝ) : Continuous (dirCoord d) :=
  (LinearMap.continuous_of_finiteDimensional (euclidDotLinear d)).div_const _

theorem continuous_orthProj (d : Fin n → ℝ) : Continuous (orthProj d) :=
  continuous_id.sub ((continuous_dirCoord d).smul continuous_const)

/-- For `d ≠ 0`, `dim(d^\perp) = n - 1` and `1 ≤ n`. -/
theorem finrank_orthHyperplane {d : Fin n → ℝ} (hd : d ≠ 0) :
    1 ≤ n ∧ Module.finrank ℝ (orthHyperplane d) = n - 1 := by
  have hne : euclidDot d d ≠ 0 := (euclidDot_self_pos hd).ne'
  have hsurj : Function.Surjective (euclidDotLinear d) := fun r ↦
    ⟨(r / euclidDot d d) • d, by
      simp only [euclidDotLinear, LinearMap.coe_mk, AddHom.coe_mk, euclidDot_smul_right,
        div_mul_cancel₀ _ hne]⟩
  have hrange : LinearMap.range (euclidDotLinear d) = ⊤ :=
    LinearMap.range_eq_top.mpr hsurj
  have hrk := LinearMap.finrank_range_add_finrank_ker (euclidDotLinear d)
  rw [hrange, finrank_top, Module.finrank_self, Module.finrank_pi, Fintype.card_fin] at hrk
  change 1 + Module.finrank ℝ (orthHyperplane d) = n at hrk
  exact ⟨by omega, by omega⟩

/-- Linear equivalence `orthHyperplane d ≃ₗ[ℝ] (Fin (n - 1) → ℝ)` for `d ≠ 0`. -/
noncomputable def orthHyperplaneEquiv {d : Fin n → ℝ} (hd : d ≠ 0) :
    orthHyperplane d ≃ₗ[ℝ] (Fin (n - 1) → ℝ) :=
  LinearEquiv.ofFinrankEq (orthHyperplane d) (Fin (n - 1) → ℝ)
    (by rw [(finrank_orthHyperplane hd).2, Module.finrank_pi, Fintype.card_fin])

/-- Homeomorphism `orthHyperplane d ≃ₜ (Fin (n - 1) → ℝ)` for `d ≠ 0`. -/
noncomputable def orthHyperplaneHomeomorph {d : Fin n → ℝ} (hd : d ≠ 0) :
    orthHyperplane d ≃ₜ (Fin (n - 1) → ℝ) :=
  (orthHyperplaneEquiv hd).toContinuousLinearEquiv.toHomeomorph

/-- Pullback of a multivariate polynomial `p : MvPolynomial (Fin n) ℝ` along a linear map
`L : (Fin k → ℝ) →ₗ[ℝ] (Fin n → ℝ)`. -/
noncomputable def restrictPoly {k : ℕ} (L : (Fin k → ℝ) →ₗ[ℝ] (Fin n → ℝ))
    (p : MvPolynomial (Fin n) ℝ) : MvPolynomial (Fin k) ℝ :=
  MvPolynomial.aeval (fun i ↦ ∑ r : Fin k, L (Pi.single r 1) i • MvPolynomial.X r) p

@[simp]
theorem polyEval_restrictPoly {k : ℕ} (L : (Fin k → ℝ) →ₗ[ℝ] (Fin n → ℝ))
    (p : MvPolynomial (Fin n) ℝ) (y : Fin k → ℝ) :
    polyEval (restrictPoly L p) y = polyEval p (L y) := by
  have hcomp : MvPolynomial.eval₂Hom (RingHom.id ℝ) y (restrictPoly L p) =
      MvPolynomial.eval₂ ((MvPolynomial.eval₂Hom (RingHom.id ℝ) y).comp (algebraMap ℝ _))
        (fun i ↦ MvPolynomial.eval₂Hom (RingHom.id ℝ) y
          (∑ r : Fin k, L (Pi.single r 1) i • MvPolynomial.X r)) p :=
    MvPolynomial.hom_eval₂ p (algebraMap ℝ (MvPolynomial (Fin k) ℝ))
      (MvPolynomial.eval₂Hom (RingHom.id ℝ) y) _
  have hring : (MvPolynomial.eval₂Hom (RingHom.id ℝ) y).comp (algebraMap ℝ _) = RingHom.id ℝ := by
    ext r; simp
  rw [hring] at hcomp
  change MvPolynomial.eval₂Hom (RingHom.id ℝ) y (restrictPoly L p) = polyEval p (L y)
  rw [hcomp]
  simp only [polyEval_def, MvPolynomial.eval]
  congr 1
  ext i
  have hy : y = ∑ r : Fin k, y r • Pi.single r (1 : ℝ) := by
    ext r'; simp [Pi.single_apply]
  conv_rhs => rw [hy, map_sum]
  simp [smul_eq_mul, mul_comm]

theorem IsConvexPoly.restrictPoly {k : ℕ} (L : (Fin k → ℝ) →ₗ[ℝ] (Fin n → ℝ))
    {p : MvPolynomial (Fin n) ℝ} (hp : IsConvexPoly p) :
    IsConvexPoly (Papers.arxiv_2610_01029.restrictPoly L p) := by
  rw [isConvexPoly_iff] at hp ⊢
  have hfun : polyEval (Papers.arxiv_2610_01029.restrictPoly L p) = polyEval p ∘ L := by
    ext y; simp
  rw [hfun]
  exact hp.comp_linearMap L

/-- **Proposition `\label{prop:split}` (splitting `K` along `d`)**:
Given `d ∈ K_∞ \ {0}` and `γ_j ≥ 0` from `cor_constr` (`g_j(x + σ d) = g_j(x) - γ_j σ`), let
`J = {j | γ_j = 0}`, `K_J = {x | ∀ j ∈ J, g_j(x) ≤ 0}`, and `K' = K_J ∩ d^\perp`.
This structure packages the decomposition constants `γ` and proves parts (i)–(v). -/
structure SplitData (g : Fin s → MvPolynomial (Fin n) ℝ) (d : Fin n → ℝ) where
  /-- Linear decay rates `γ_j ≥ 0` along `d` (`\label{cor:constr}`). -/
  rate : Fin s → ℝ
  /-- Nonnegativity `0 ≤ γ_j`. -/
  rate_nonneg : ∀ j, 0 ≤ rate j
  /-- Affine behaviour `g_j(x + σ d) = g_j(x) - γ_j σ` along `d`. -/
  eval_add_smul : ∀ (j : Fin s) (x : Fin n → ℝ) (σ : ℝ),
    polyEval (g j) (x + σ • d) = polyEval (g j) x - rate j * σ

/-- Existence of `SplitData` for any `d ∈ K_∞` when `K` is nonempty (`\label{cor:constr}`). -/
noncomputable def mkSplitData {g : Fin s → MvPolynomial (Fin n) ℝ} (hg : ∀ j, IsConvexPoly (g j))
    (hK : (polyConstraintSet g).Nonempty) {d : Fin n → ℝ}
    (hd : d ∈ Set.recessionCone ℝ (polyConstraintSet g)) : SplitData g d where
  rate j := (cor_constr hg hK hd j).choose
  rate_nonneg j := (cor_constr hg hK hd j).choose_spec.1
  eval_add_smul j := (cor_constr hg hK hd j).choose_spec.2

namespace SplitData

variable {g : Fin s → MvPolynomial (Fin n) ℝ} {d : Fin n → ℝ} (sd : SplitData g d)

/-- The index set `J = {j | γ_j = 0}` of constraints constant along `d`. -/
noncomputable def constIdx : Finset (Fin s) :=
  Finset.univ.filter fun j ↦ sd.rate j = 0

/-- The complement index set `J^c = {j | γ_j ≠ 0}` of strictly decreasing constraints. -/
noncomputable def activeIdx : Finset (Fin s) :=
  Finset.univ.filter fun j ↦ sd.rate j ≠ 0

/-- The relaxed feasible set `K_J = {x | ∀ j ∈ J, g_j(x) ≤ 0}`. -/
def relaxedSet : Set (Fin n → ℝ) :=
  {x | ∀ j ∈ sd.constIdx, polyEval (g j) x ≤ 0}

/-- Definitional equality for `SplitData.relaxedSet`. -/
theorem relaxedSet_def : sd.relaxedSet = {x | ∀ j ∈ sd.constIdx, polyEval (g j) x ≤ 0} := rfl

/-- The hyperplane slice `K' = K_J ∩ d^\perp`. -/
def sliceSet : Set (Fin n → ℝ) :=
  sd.relaxedSet ∩ (orthHyperplane d : Set (Fin n → ℝ))

/-- Definitional equality for `SplitData.sliceSet`. -/
theorem sliceSet_def : sd.sliceSet = sd.relaxedSet ∩ (orthHyperplane d : Set (Fin n → ℝ)) := rfl

/-- The threshold function `τ(x) = max_{j ∈ J^c} g_j(x) / γ_j` (defined when `J^c ≠ ∅`). -/
noncomputable def threshold (hne : sd.activeIdx.Nonempty) (x : Fin n → ℝ) : ℝ :=
  sd.activeIdx.sup' hne fun j ↦ polyEval (g j) x / sd.rate j

/-- `Proposition \label{prop:split}(i)` (inclusion): `K ⊆ K_J`. -/
theorem subset_relaxedSet : polyConstraintSet g ⊆ sd.relaxedSet :=
  fun _ hx j _ ↦ hx j

/-- `Proposition \label{prop:split}(i)` (`ℝ d`-invariance of `K_J`). -/
theorem mem_relaxedSet_add_smul_iff (x : Fin n → ℝ) (σ : ℝ) :
    x + σ • d ∈ sd.relaxedSet ↔ x ∈ sd.relaxedSet := by
  refine forall₂_congr fun j hj ↦ ?_
  have hrate : sd.rate j = 0 := (Finset.mem_filter.mp hj).2
  rw [sd.eval_add_smul, hrate, zero_mul, sub_zero]

/-- `Proposition \label{prop:split}(i)` (`K_J = K' ⊕ ℝ d`). -/
theorem mem_relaxedSet_iff_orthProj_mem (hd : d ≠ 0) (x : Fin n → ℝ) :
    x ∈ sd.relaxedSet ↔ orthProj d x ∈ sd.sliceSet := by
  have hproj_H : orthProj d x ∈ (orthHyperplane d : Set (Fin n → ℝ)) :=
    orthProj_mem_orthHyperplane hd x
  have hdecomp : orthProj d x + dirCoord d x • d = x := orthProj_add_dirCoord_smul d x
  constructor
  · intro hx
    refine ⟨?_, hproj_H⟩
    rw [← sd.mem_relaxedSet_add_smul_iff (orthProj d x) (dirCoord d x), hdecomp]
    exact hx
  · intro ⟨hproj, _⟩
    rw [← hdecomp, sd.mem_relaxedSet_add_smul_iff]
    exact hproj

/-- `Proposition \label{prop:split}(i)` (`K' ≠ ∅` when `K ≠ ∅`). -/
theorem sliceSet_nonempty (hd : d ≠ 0) (hK : (polyConstraintSet g).Nonempty) :
    sd.sliceSet.Nonempty := by
  obtain ⟨x₀, hx₀⟩ := hK
  exact ⟨orthProj d x₀, (sd.mem_relaxedSet_iff_orthProj_mem hd x₀).mp (sd.subset_relaxedSet hx₀)⟩

/-- `Proposition \label{prop:split}(ii)` (case `J^c = ∅`): `K = K_J`. -/
theorem polyConstraintSet_eq_relaxedSet_of_activeIdx_eq_empty (hempty : sd.activeIdx = ∅) :
    polyConstraintSet g = sd.relaxedSet := by
  ext x
  refine ⟨fun hx j _ ↦ hx j, fun hx j ↦ hx j ?_⟩
  rw [constIdx, Finset.mem_filter]
  refine ⟨Finset.mem_univ j, ?_⟩
  by_contra hne
  have : j ∈ sd.activeIdx := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩
  rw [hempty] at this
  exact Finset.notMem_empty j this

/-- `Proposition \label{prop:split}(ii)` (continuity of `τ`). -/
theorem continuous_threshold (hne : sd.activeIdx.Nonempty) : Continuous (sd.threshold hne) := by
  have heq : sd.threshold hne = sd.activeIdx.sup' hne fun j x ↦ polyEval (g j) x / sd.rate j := by
    ext x
    simp [threshold, Finset.sup'_apply]
  rw [heq]
  exact Continuous.finset_sup' hne fun j _ ↦ (continuous_polyEval (g j)).div_const _

/-- `Proposition \label{prop:split}(ii)` (ray entry criterion `x + σ d ∈ K ↔ σ ≥ τ(x)`). -/
theorem add_smul_mem_polyConstraintSet_iff (hne : sd.activeIdx.Nonempty)
    {x : Fin n → ℝ} (hx : x ∈ sd.relaxedSet) (σ : ℝ) :
    x + σ • d ∈ polyConstraintSet g ↔ sd.threshold hne x ≤ σ := by
  rw [mem_polyConstraintSet_iff, threshold, Finset.sup'_le_iff]
  constructor
  · intro h j hj
    have hrate_ne : sd.rate j ≠ 0 := (Finset.mem_filter.mp hj).2
    have hrate_pos : 0 < sd.rate j := lt_of_le_of_ne (sd.rate_nonneg j) (Ne.symm hrate_ne)
    have hgj := h j
    rw [sd.eval_add_smul] at hgj
    rw [div_le_iff₀ hrate_pos]
    linarith
  · intro h j
    by_cases hj : sd.rate j = 0
    · rw [sd.eval_add_smul, hj, zero_mul, sub_zero]
      exact hx j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)
    · have hj_act : j ∈ sd.activeIdx := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
      have hrate_pos : 0 < sd.rate j := lt_of_le_of_ne (sd.rate_nonneg j) (Ne.symm hj)
      have hdiv := h j hj_act
      rw [div_le_iff₀ hrate_pos] at hdiv
      rw [sd.eval_add_smul]
      linarith

/-- `Proposition \label{prop:split}(iii)` (`K_J = K + ℝ d`). -/
theorem mem_relaxedSet_iff_exists_add_smul :
    ∀ x : Fin n → ℝ, x ∈ sd.relaxedSet ↔ ∃ (y : Fin n → ℝ) (σ : ℝ),
      y ∈ polyConstraintSet g ∧ x = y + σ • d := by
  intro x
  constructor
  · intro hx
    by_cases hact : sd.activeIdx.Nonempty
    · refine ⟨x + sd.threshold hact x • d, -sd.threshold hact x, ?_, ?_⟩
      · exact (sd.add_smul_mem_polyConstraintSet_iff hact hx _).mpr le_rfl
      · rw [add_assoc, ← add_smul, add_neg_cancel, zero_smul, add_zero]
    · rw [Finset.not_nonempty_iff_eq_empty] at hact
      refine ⟨x, 0, ?_, by simp⟩
      rwa [sd.polyConstraintSet_eq_relaxedSet_of_activeIdx_eq_empty hact]
  · rintro ⟨y, σ, hy, rfl⟩
    rw [sd.mem_relaxedSet_add_smul_iff]
    exact sd.subset_relaxedSet hy

/-- `Proposition \label{prop:split}(iii)` (`K' = π_H(K)`). -/
theorem orthProj_image_eq_sliceSet (hd : d ≠ 0) :
    orthProj d '' polyConstraintSet g = sd.sliceSet := by
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (sd.mem_relaxedSet_iff_orthProj_mem hd x).mp (sd.subset_relaxedSet hx)
  · intro hz
    obtain ⟨y, σ, hy, hzy⟩ := (sd.mem_relaxedSet_iff_exists_add_smul z).mp hz.1
    refine ⟨y, hy, ?_⟩
    have hz_proj : orthProj d z = z := orthProj_eq_self hz.2
    rw [← hz_proj, hzy, orthProj_add_smul hd]

/-- `Proposition \label{prop:split}(iv)` (equality of infima on `K` and `K_J`). -/
theorem bddBelow_relaxedSet_iff {φ : (Fin n → ℝ) → ℝ}
    (hφ : ∀ (x : Fin n → ℝ) (σ : ℝ), φ (x + σ • d) = φ x) :
    BddBelow (φ '' sd.relaxedSet) ↔ BddBelow (φ '' polyConstraintSet g) := by
  constructor
  · intro h; exact h.mono (Set.image_mono sd.subset_relaxedSet)
  · rintro ⟨M, hM⟩
    refine ⟨M, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, σ, hy, rfl⟩ := (sd.mem_relaxedSet_iff_exists_add_smul x).mp hx
    rw [hφ]
    exact hM ⟨y, hy, rfl⟩

/-- `Proposition \label{prop:split}(iv)` (`argmin_K φ = argmin_{K_J} φ ∩ K`). -/
theorem argminSet_eq_argminSet_relaxedSet_inter {φ : (Fin n → ℝ) → ℝ}
    (hφ : ∀ (x : Fin n → ℝ) (σ : ℝ), φ (x + σ • d) = φ x) :
    argminSet (polyConstraintSet g) φ = argminSet sd.relaxedSet φ ∩ polyConstraintSet g := by
  ext x
  simp only [mem_argminSet_iff, mem_inter_iff]
  constructor
  · rintro ⟨hxK, hmin⟩
    refine ⟨⟨sd.subset_relaxedSet hxK, fun z hz ↦ ?_⟩, hxK⟩
    obtain ⟨y, σ, hy, rfl⟩ := (sd.mem_relaxedSet_iff_exists_add_smul z).mp hz
    change φ x ≤ φ (y + σ • d)
    rw [hφ]
    exact hmin hy
  · rintro ⟨⟨_, hminJ⟩, hxK⟩
    exact ⟨hxK, fun y hy ↦ hminJ (sd.subset_relaxedSet hy)⟩

end SplitData

end HyperplaneSplitting

/-! ### Frank–Wolfe-Type Attainment Theorem (`\label{thm:FW}`) -/

section FrankWolfe

variable {n s : ℕ}

/-- Every unbounded nonempty closed convex subset `S ⊆ Fin n → ℝ` admits a nonzero recession
direction `d ∈ Set.recessionCone ℝ S` (`\label{lm:Kc}` / `\label{thm:FW}`). -/
theorem exists_ne_zero_mem_recessionCone_of_not_isBounded {S : Set (Fin n → ℝ)}
    (hconv : Convex ℝ S) (hclosed : IsClosed S) (hne : S.Nonempty)
    (hunbdd : ¬ Bornology.IsBounded S) :
    ∃ d : Fin n → ℝ, d ≠ 0 ∧ d ∈ Set.recessionCone ℝ S := by
  obtain ⟨x₀, hx₀⟩ := hne
  have hex : ∀ k : ℕ, ∃ y ∈ S, (k : ℝ) + 1 ≤ ‖y - x₀‖ := by
    intro k
    by_contra hall
    push Not at hall
    apply hunbdd
    rw [Metric.isBounded_iff_subset_closedBall x₀]
    refine ⟨(k : ℝ) + 1, fun y hy ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact (hall y hy).le
  choose y hyS hynorm using hex
  let u : ℕ → Fin n → ℝ := fun k ↦ ‖y k - x₀‖⁻¹ • (y k - x₀)
  have hu_mem : ∀ k : ℕ, u k ∈ Metric.sphere (0 : Fin n → ℝ) 1 := by
    intro k
    have hpos : 0 < ‖y k - x₀‖ := lt_of_lt_of_le (by positivity) (hynorm k)
    rw [mem_sphere_zero_iff_norm]
    simp [u, norm_smul, inv_mul_cancel₀ hpos.ne']
  have hcomp : IsCompact (Metric.sphere (0 : Fin n → ℝ) 1) := isCompact_sphere 0 1
  obtain ⟨d, hd_sph, φ, hφ_mono, hφ_lim⟩ := hcomp.tendsto_subseq hu_mem
  have hd_ne : d ≠ 0 := by
    intro h0
    rw [h0, mem_sphere_zero_iff_norm, norm_zero] at hd_sph
    norm_num at hd_sph
  refine ⟨d, hd_ne, ?_⟩
  have hray : ∀ t : ℝ, 0 ≤ t → x₀ + t • d ∈ S := by
    intro t ht
    have hlim_pt : Tendsto (fun k : ℕ ↦ x₀ + t • u (φ k)) atTop (𝓝 (x₀ + t • d)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.smul hφ_lim)
    refine hclosed.mem_of_tendsto hlim_pt ?_
    filter_upwards [eventually_ge_atTop (Nat.ceil t)] with k hk
    have hk_le : (Nat.ceil t : ℝ) ≤ (φ k : ℝ) := Nat.cast_le.mpr (hk.trans (hφ_mono.id_le k))
    have ht_le_norm : t ≤ ‖y (φ k) - x₀‖ :=
      (Nat.le_ceil t).trans (hk_le.trans (by linarith [hynorm (φ k)]))
    have hnorm_pos : 0 < ‖y (φ k) - x₀‖ := lt_of_lt_of_le (by positivity) (hynorm (φ k))
    let α : ℝ := t * ‖y (φ k) - x₀‖⁻¹
    have hα0 : 0 ≤ α := mul_nonneg ht (inv_nonneg.mpr hnorm_pos.le)
    have hα1 : α ≤ 1 := by
      rw [mul_inv_le_iff₀ hnorm_pos]
      simpa using ht_le_norm
    have hcomb := hconv hx₀ (hyS (φ k)) (sub_nonneg.mpr hα1) hα0 (sub_add_cancel 1 α)
    have heq : (1 - α) • x₀ + α • y (φ k) = x₀ + t • u (φ k) := by
      simp only [u, α, sub_smul, one_smul, smul_sub, smul_smul]
      abel
    rwa [heq] at hcomb
  rw [Set.mem_recessionCone]
  intro x hx t ht
  have hlim_eps : Tendsto (fun m : ℕ ↦
      (1 - ((m : ℝ) + 1)⁻¹) • x + ((m : ℝ) + 1)⁻¹ • x₀ + t • d) atTop (𝓝 (x + t • d)) := by
    have hinv : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have h1 : Tendsto (fun m : ℕ ↦ 1 - ((m : ℝ) + 1)⁻¹) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub hinv
    rw [sub_zero] at h1
    have h2 : Tendsto (fun m : ℕ ↦
        (1 - ((m : ℝ) + 1)⁻¹) • x + ((m : ℝ) + 1)⁻¹ • x₀) atTop
          (𝓝 ((1 : ℝ) • x + (0 : ℝ) • x₀)) :=
      (h1.smul tendsto_const_nhds).add (hinv.smul tendsto_const_nhds)
    rw [one_smul, zero_smul, add_zero] at h2
    exact h2.add tendsto_const_nhds
  refine hclosed.mem_of_tendsto hlim_eps (Eventually.of_forall fun m ↦ ?_)
  let ε : ℝ := ((m : ℝ) + 1)⁻¹
  have hε_pos : 0 < ε := by positivity
  have hε_le : ε ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) m])
  have hray_m := hray (t / ε) (div_nonneg ht hε_pos.le)
  have hcomb := hconv hx hray_m (sub_nonneg.mpr hε_le) hε_pos.le (sub_add_cancel 1 ε)
  have heq : (1 - ε) • x + ε • (x₀ + (t / ε) • d) =
      (1 - ε) • x + ε • x₀ + t • d := by
    rw [smul_add, smul_smul, mul_div_cancel₀ _ hε_pos.ne', ← add_assoc]
  rwa [heq] at hcomb

/-- **Theorem `\label{thm:FW}` (Belousov–Klatte Frank–Wolfe-type attainment theorem)**:
Let `p, g_1, …, g_s` be convex polynomials on `ℝ^n` and `K = {x | ∀ j, g_j(x) ≤ 0}` be nonempty.
If `p` is bounded from below on `K`, then `p` attains its minimum on `K`. -/
theorem thm_FW : ∀ (n : ℕ) {s : ℕ} {g : Fin s → MvPolynomial (Fin n) ℝ}
    (_hg : ∀ j, IsConvexPoly (g j)) (_hK : (polyConstraintSet g).Nonempty)
    {p : MvPolynomial (Fin n) ℝ} (_hp : IsConvexPoly p)
    (_hbdd : BddBelow (polyEval p '' polyConstraintSet g)),
    ∃ xStar ∈ polyConstraintSet g, IsMinOn (polyEval p) (polyConstraintSet g) xStar := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro s g hg hK p hp hbdd
    by_cases hD : ∃ d : Fin n → ℝ, d ≠ 0 ∧ d ∈ commonConstancyCone (polyConstraintSet g) p p
    · obtain ⟨d, hd_ne, hd_mem⟩ := hD
      rw [mem_commonConstancyCone_iff] at hd_mem
      obtain ⟨hdK, hp_const, _⟩ := hd_mem
      let sd := mkSplitData hg hK hdK
      have hn1 : 1 ≤ n := (finrank_orthHyperplane hd_ne).1
      let e := orthHyperplaneEquiv hd_ne
      let L : (Fin (n - 1) → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
        (orthHyperplane d).subtype ∘ₗ e.symm.toLinearMap
      let k := Fintype.card sd.constIdx
      let eIdx : Fin k ≃ sd.constIdx := (Fintype.equivFin sd.constIdx).symm
      let g' : Fin k → MvPolynomial (Fin (n - 1)) ℝ := fun r ↦ restrictPoly L (g (eIdx r).1)
      let p' : MvPolynomial (Fin (n - 1)) ℝ := restrictPoly L p
      have hg' : ∀ r, IsConvexPoly (g' r) := fun r ↦ (hg (eIdx r).1).restrictPoly L
      have hp' : IsConvexPoly p' := hp.restrictPoly L
      have hK'_eq : polyConstraintSet g' = e '' (Subtype.val ⁻¹' sd.sliceSet) := by
        ext y
        simp only [mem_polyConstraintSet_iff, g', polyEval_restrictPoly, mem_image, mem_preimage,
          SplitData.sliceSet, SplitData.relaxedSet, mem_inter_iff, SetLike.mem_coe]
        constructor
        · intro hy
          refine ⟨e.symm y, ⟨fun j hj ↦ ?_, (e.symm y).2⟩, e.apply_symm_apply y⟩
          have hr := hy (eIdx.symm ⟨j, hj⟩)
          simpa [L, eIdx.apply_symm_apply] using hr
        · rintro ⟨z, ⟨hz1, _⟩, rfl⟩ r
          simpa [L, e.symm_apply_apply] using hz1 (eIdx r).1 (eIdx r).2
      have hK'_ne : (polyConstraintSet g').Nonempty := by
        obtain ⟨z₀, hz₀⟩ := sd.sliceSet_nonempty hd_ne hK
        rw [hK'_eq]
        exact ⟨e ⟨z₀, hz₀.2⟩, ⟨z₀, hz₀.2⟩, hz₀, rfl⟩
      have hbdd' : BddBelow (polyEval p' '' polyConstraintSet g') := by
        obtain ⟨M, hM⟩ := (sd.bddBelow_relaxedSet_iff hp_const).mpr hbdd
        refine ⟨M, ?_⟩
        rintro _ ⟨y, hy, rfl⟩
        rw [hK'_eq] at hy
        obtain ⟨z, hz, rfl⟩ := hy
        simpa [p', L, e.symm_apply_apply] using hM ⟨z.1, hz.1, rfl⟩
      obtain ⟨yStar, hyStarK', hyStarMin⟩ :=
        ih (n - 1) (by omega) hg' hK'_ne hp' hbdd'
      rw [hK'_eq] at hyStarK'
      obtain ⟨zStar, hzStar, rfl⟩ := hyStarK'
      have hlift : ∃ σ : ℝ, zStar.1 + σ • d ∈ polyConstraintSet g := by
        by_cases hact : sd.activeIdx.Nonempty
        · exact ⟨sd.threshold hact zStar.1,
            (sd.add_smul_mem_polyConstraintSet_iff hact hzStar.1 _).mpr le_rfl⟩
        · rw [Finset.not_nonempty_iff_eq_empty] at hact
          refine ⟨0, ?_⟩
          rw [zero_smul, add_zero, sd.polyConstraintSet_eq_relaxedSet_of_activeIdx_eq_empty hact]
          exact hzStar.1
      obtain ⟨σ, hσ⟩ := hlift
      refine ⟨zStar.1 + σ • d, hσ, fun x hx ↦ ?_⟩
      have hproj_x := (sd.mem_relaxedSet_iff_orthProj_mem hd_ne x).mp (sd.subset_relaxedSet hx)
      have hy_x : e ⟨orthProj d x, hproj_x.2⟩ ∈ polyConstraintSet g' := by
        rw [hK'_eq]
        exact ⟨⟨orthProj d x, hproj_x.2⟩, hproj_x, rfl⟩
      have hmin : polyEval p zStar.1 ≤ polyEval p (orthProj d x) := by
        have h1 := hyStarMin hy_x
        simp only [mem_ofPred_eq, p', polyEval_restrictPoly, L, LinearMap.comp_apply,
          Submodule.subtype_apply, LinearEquiv.coe_coe, e.symm_apply_apply] at h1
        exact h1
      have hx_decomp := orthProj_add_dirCoord_smul d x
      change polyEval p (zStar.1 + σ • d) ≤ polyEval p x
      rw [hp_const zStar.1 σ, ← hx_decomp, hp_const (orthProj d x) (dirCoord d x)]
      exact hmin
    · push Not at hD
      obtain ⟨x₀, hx₀⟩ := hK
      let S : Set (Fin n → ℝ) := polyConstraintSet g ∩ {x | polyEval p x ≤ polyEval p x₀}
      have hx₀S : x₀ ∈ S := ⟨hx₀, show polyEval p x₀ ≤ polyEval p x₀ from le_rfl⟩
      have hS_ne : S.Nonempty := ⟨x₀, hx₀S⟩
      have hS_closed : IsClosed S :=
        (isClosed_polyConstraintSet g).inter
          (isClosed_le (continuous_polyEval p) continuous_const)
      have hS_conv : Convex ℝ S := by
        refine (convex_polyConstraintSet hg).inter ?_
        have hle := hp.convex_le (polyEval p x₀)
        simpa only [mem_univ, true_and] using hle
      have hS_bdd : Bornology.IsBounded S := by
        by_contra hunbdd
        obtain ⟨d, hd_ne, hdS⟩ :=
          exists_ne_zero_mem_recessionCone_of_not_isBounded hS_conv hS_closed hS_ne hunbdd
        have hray0 : ∀ t : ℝ, 0 ≤ t → x₀ + t • d ∈ polyConstraintSet g :=
          fun t ht ↦ (Set.mem_recessionCone.mp hdS x₀ hx₀S t ht).1
        have hp_const : ∀ (y : Fin n → ℝ) (σ : ℝ), polyEval p (y + σ • d) = polyEval p y := by
          obtain ⟨M, hM⟩ := hbdd
          have hdicho := cor_dicho hp ⟨x₀, M, fun t ht ↦ hM ⟨x₀ + t • d, hray0 t ht, rfl⟩⟩
          refine (hdicho.resolve_right fun hall ↦ ?_).1
          obtain ⟨t, htgt, ht0⟩ :=
            (((hall.1 x₀).eventually (eventually_gt_atTop (polyEval p x₀))).and
              (eventually_ge_atTop (0 : ℝ))).exists
          have hle : polyEval p (x₀ + t • d) ≤ polyEval p x₀ :=
            (Set.mem_recessionCone.mp hdS x₀ hx₀S t ht0).2
          linarith
        have hdK : d ∈ Set.recessionCone ℝ (polyConstraintSet g) := by
          rw [Set.mem_recessionCone]
          intro x hx t ht
          have hg_ray : ∀ j (t : ℝ), 0 ≤ t → polyEval (g j) (x₀ + t • d) ≤ 0 :=
            fun j t ht ↦ hray0 t ht j
          have hgj_dec : ∀ j : Fin s, polyEval (g j) (x + t • d) ≤ polyEval (g j) x := by
            intro j
            have hle_zero : polyRecessionFun (g j) d ≤ 0 := by
              by_contra hpos
              rw [not_le] at hpos
              have hprop : TauCeti.IsProper (fun y : Fin n → ℝ ↦ (polyEval (g j) y : EReal)) :=
                TauCeti.isProper_coe _
              have hconv_epi :
                  Convex ℝ {q : (Fin n → ℝ) × ℝ | (polyEval (g j) q.1 : EReal) ≤ q.2} := by
                have heq : {q : (Fin n → ℝ) × ℝ | (polyEval (g j) q.1 : EReal) ≤ q.2} =
                    {q : (Fin n → ℝ) × ℝ | q.1 ∈ Set.univ ∧ polyEval (g j) q.1 ≤ q.2} := by
                  ext q; simp
                rw [heq]
                exact (hg j).convex_epigraph
              have hlsc : LowerSemicontinuous (fun y : Fin n → ℝ ↦ (polyEval (g j) y : EReal)) :=
                EReal.continuous_coe_iff.mpr (continuous_polyEval (g j)) |>.lowerSemicontinuous
              have hlim := TauCeti.tendsto_recessionQuotient_atTop_recessionFun hprop hconv_epi hlsc
                (EReal.coe_ne_top (polyEval (g j) x₀)) d
              rw [← polyRecessionFun_def] at hlim
              obtain ⟨c, hc_pos, hc_lt⟩ :
                  ∃ c : ℝ, 0 < c ∧ (c : EReal) < polyRecessionFun (g j) d := by
                rcases eq_or_lt_of_le (le_top : polyRecessionFun (g j) d ≤ ⊤) with htop | hfin
                · exact ⟨1, zero_lt_one, htop ▸ EReal.coe_lt_top 1⟩
                · have hcoe : (((polyRecessionFun (g j) d).toReal : ℝ) : EReal) =
                      polyRecessionFun (g j) d :=
                    EReal.coe_toReal hfin.ne (polyRecessionFun_ne_bot (g j) d)
                  rw [← hcoe] at hpos
                  have hposr := EReal.coe_lt_coe_iff.mp hpos
                  refine ⟨(polyRecessionFun (g j) d).toReal / 2, half_pos hposr, ?_⟩
                  rw [← hcoe]
                  exact EReal.coe_lt_coe_iff.mpr (half_lt_self hposr)
              obtain ⟨σ', hσ'_gt, hσ'_lim⟩ :=
                ((eventually_gt_atTop (max 1 ((-polyEval (g j) x₀ + 1) / c))).and
                  ((tendsto_order.mp hlim).1 (c : EReal) hc_lt)).exists
              have hσ'0 : 0 < σ' :=
                lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hσ'_gt.le)
              have hcast' : (c : EReal) <
                  ((σ'⁻¹ * (polyEval (g j) (x₀ + σ' • d) - polyEval (g j) x₀) : ℝ) : EReal) := by
                simpa [EReal.coe_sub, EReal.coe_mul] using hσ'_lim
              have hr' := EReal.coe_lt_coe_iff.mp hcast'
              rw [inv_mul_eq_div, lt_div_iff₀ hσ'0] at hr'
              have hgt_div : (-polyEval (g j) x₀ + 1) / c < σ' :=
                lt_of_le_of_lt (le_max_right _ _) hσ'_gt
              have hmul' : -polyEval (g j) x₀ + 1 < σ' * c := by
                rwa [div_lt_iff₀ hc_pos] at hgt_div
              linarith [hg_ray j σ' hσ'0.le]
            have hfin : polyRecessionFun (g j) d < ⊤ :=
              lt_of_le_of_lt hle_zero (EReal.coe_lt_top 0)
            have hc_nonpos : (polyRecessionFun (g j) d).toReal ≤ 0 := by
              have hcoe : (((polyRecessionFun (g j) d).toReal : ℝ) : EReal) =
                  polyRecessionFun (g j) d :=
                EReal.coe_toReal hfin.ne (polyRecessionFun_ne_bot (g j) d)
              rw [← hcoe] at hle_zero
              exact EReal.coe_le_coe_iff.mp hle_zero
            rw [lm_lindec (hg j) hfin x t]
            nlinarith
          intro j
          exact (hgj_dec j).trans (hx j)
        exact hD d hd_ne ⟨hdK, hp_const, hp_const⟩
      have hS_comp : IsCompact S := Metric.isCompact_iff_isClosed_bounded.mpr ⟨hS_closed, hS_bdd⟩
      obtain ⟨xStar, hxStarS, hxStarMin⟩ :=
        hS_comp.exists_isMinOn hS_ne (continuous_polyEval p).continuousOn
      refine ⟨xStar, hxStarS.1, fun x hx ↦ ?_⟩
      by_cases hle : polyEval p x ≤ polyEval p x₀
      · exact hxStarMin ⟨hx, hle⟩
      · push Not at hle
        exact (hxStarMin hx₀S).trans hle.le

/-! ### System Presentation of `Θ(ξ)` and Convexity of `Λ` -/

/-- **Equation `\label{eq:Thetasys}`**: For `ξ ∈ Λ` and any `x₀ ∈ Θ(ξ)`, `Θ(ξ)` is defined by the
convex polynomial system `g_1, …, g_s, f_ξ - f_ξ(x₀)`. -/
theorem scalarSolutionMap_eq_polyConstraintSet {m : ℕ} {f : Fin m → MvPolynomial (Fin n) ℝ}
    {g : Fin s → MvPolynomial (Fin n) ℝ} {ξ : Fin m → ℝ}
    {x₀ : Fin n → ℝ} (hx₀ : x₀ ∈ scalarSolutionMap (polyConstraintSet g) f ξ) :
    scalarSolutionMap (polyConstraintSet g) f ξ =
      polyConstraintSet (Fin.snoc g (weightedPoly ξ f - C (polyEval (weightedPoly ξ f) x₀))) := by
  ext x
  simp only [mem_scalarSolutionMap_iff, mem_polyConstraintSet_iff]
  constructor
  · rintro ⟨hxK, hmin⟩ j
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · simp only [Fin.snoc_last, polyEval_sub, polyEval_C, sub_nonpos]
      exact hmin hx₀.1
    · simp only [Fin.snoc_castSucc]
      exact hxK i
  · intro hsnoc
    refine ⟨fun i ↦ ?_, fun y hy ↦ ?_⟩
    · have hi := hsnoc i.castSucc
      simpa only [Fin.snoc_castSucc] using hi
    · have hlast := hsnoc (Fin.last s)
      simp only [Fin.snoc_last, polyEval_sub, polyEval_C, sub_nonpos] at hlast
      exact hlast.trans (hx₀.2 hy)

/-- **Equation `\label{eq:Lconvex}`**: The effective domain `Λ` is convex. -/
theorem convex_effectiveDomain {m : ℕ} {f : Fin m → MvPolynomial (Fin n) ℝ}
    (hf : ∀ i, IsConvexPoly (f i)) {g : Fin s → MvPolynomial (Fin n) ℝ}
    (hg : ∀ j, IsConvexPoly (g j)) (hK : (polyConstraintSet g).Nonempty) :
    Convex ℝ (effectiveDomain (polyConstraintSet g) f) := by
  intro ξ₁ hξ₁ ξ₂ hξ₂ a b ha hb hab
  rw [mem_effectiveDomain_iff] at hξ₁ hξ₂ ⊢
  have hξ_mem : a • ξ₁ + b • ξ₂ ∈ Multiobjective.stdSimplexSet m :=
    (Multiobjective.convex_stdSimplexSet m) hξ₁.1 hξ₂.1 ha hb hab
  refine ⟨hξ_mem, ?_⟩
  obtain ⟨x₁, hx₁⟩ := hξ₁.2
  obtain ⟨x₂, hx₂⟩ := hξ₂.2
  let M : ℝ := min (polyEval (weightedPoly ξ₁ f) x₁) (polyEval (weightedPoly ξ₂ f) x₂)
  have hbdd :
      BddBelow (polyEval (weightedPoly (a • ξ₁ + b • ξ₂) f) '' polyConstraintSet g) := by
    refine ⟨M, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    have h1 : polyEval (weightedPoly ξ₁ f) x₁ ≤ polyEval (weightedPoly ξ₁ f) x := hx₁.2 hx
    have h2 : polyEval (weightedPoly ξ₂ f) x₂ ≤ polyEval (weightedPoly ξ₂ f) x := hx₂.2 hx
    have heval : polyEval (weightedPoly (a • ξ₁ + b • ξ₂) f) x =
        a * polyEval (weightedPoly ξ₁ f) x + b * polyEval (weightedPoly ξ₂ f) x := by
      simp [weightedPoly_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul,
        Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
    rw [heval]
    calc M = (a + b) * M := by rw [hab, one_mul]
      _ = a * M + b * M := add_mul a b M
      _ ≤ a * polyEval (weightedPoly ξ₁ f) x + b * polyEval (weightedPoly ξ₂ f) x :=
          add_le_add (mul_le_mul_of_nonneg_left ((min_le_left _ _).trans h1) ha)
            (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans h2) hb)
  exact thm_FW n hg hK (isConvexPoly_weightedPoly hξ_mem hf) hbdd

end FrankWolfe

end Papers.arxiv_2610_01029
