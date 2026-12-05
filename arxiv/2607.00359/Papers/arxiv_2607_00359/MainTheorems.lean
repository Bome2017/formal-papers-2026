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

public import Papers.arxiv_2607_00359.DegreeObstructions
public import Papers.arxiv_2607_00359.FormalSolutions
public import Papers.arxiv_2607_00359.TransformerCoefficients

/-!
# Non-Resonant Image Gap, Katz's Equivalence Problem, and Self-Duality

This module formalizes the main theorems of Section 4 of `arXiv:2607.00359v1`:

1. **Newton polygon slopes at $t = 0$ (`IsNewtonPolygonSlope`)**:
   characterizes slopes $\sigma \in \mathbb{Q}$ of the Newton polygon of $L \in k(x)[\partial]$ at
   $t = 0$ ($x = \infty$) via supporting lines $y = \sigma j + b$ passing through at least two
   distinct active points $(j, \mathrm{ord}_t(L_j))$, and proves that for $T \in k[x][\partial]$
   every Newton polygon slope has denominator at most $\mathrm{ord}(T)$
   (`den_le_diffOpOrder_of_isNewtonPolygonSlope`).
2. **Non-resonant image gap (`addVal_act_div_lt_zero_of_not_slope`,
   `addVal_act_div_lt_zero_of_diffOpOrder_lt_den`)**:
   proves Lemma 4.1 (`\label{LM:non-resonant-image-gap}`) and Corollary 4.2
   (`\label{COR:non-resonant-image-gap}`): when $z = \exp(\int \eta\,dx)\, h$ has
   $\alpha = \delta(z)/z$ of negative valuation $r < 0$ and $T \in k[x][\partial] \setminus k$
   either lacks $-r$ as a Newton polygon slope or satisfies $\mathrm{ord}(T) < \mathrm{den}(r)$
   with $T(z)/z \notin k$, the Puiseux quotient $g = T(z)/z$ satisfies $\mathrm{ord}_t(g) < 0$
   (and in particular $\mathrm{ord}_t(g) \ne 0$).
3. **Affirmative answer to Katz's equivalence question
   (`eq_of_isGeneralizedAiryOfType_of_isEquivalent`)**:
   proves Theorem 4.4 (`\label{THM:Katzproblem}`), answering Question 1.3 (`\label{Ques:Katz}`):
   over an algebraically closed field $k$ of characteristic zero, any two equivalent generalized
   Airy operators of the same type $(n, m)$ with $nm \ne 0$ and $\gcd(n, m) = 1$ are equal.
4. **Characterization of self-dual generalized Airy operators
   (`isSelfDual_iff_even_and_exists_comp_X_sq`)**:
   proves Theorem 4.6 (`\label{THM:self-dual}`): a generalized Airy operator
   $\mathcal{L} = P(\partial) + Q(x)$ of type $(n, m)$ with $nm \ne 0$ and $\gcd(n, m) = 1$ is
   self-dual if and only if $n$ is even and $P(Y) = S(Y^2)$ for some $S \in k[Y]$.

## Main declarations

- `IsNewtonPolygonSlope`, `isNewtonPolygonSlope_def`, `isNewtonPolygonSlope_iff`,
  `den_le_diffOpOrder_of_isNewtonPolygonSlope`: Newton polygon slopes at $t = 0$ and denominator
  bound by operator order.
- `addVal_act_div_lt_zero_of_not_slope`, `addVal_act_div_ne_zero_of_not_slope`: non-resonant image
  gap (Lemma 4.1).
- `addVal_act_div_lt_zero_of_diffOpOrder_lt_den`,
  `addVal_act_div_ne_zero_of_diffOpOrder_lt_den`: low-order non-resonance corollary (Corollary 4.2).
- `eq_of_isGeneralizedAiryOfType_of_isEquivalent`: rigidity of equivalent generalized Airy
  operators of coprime positive type $(n, m)$ (Theorem 4.4).
- `isSelfDual_iff_even_and_exists_comp_X_sq`: characterization of self-dual generalized Airy
  operators of coprime positive type $(n, m)$ (Theorem 4.6).

## Source correspondence

In `equivalenceofAiryoperators.tex` (`arXiv:2607.00359v1`):

- Section 4, lines 891--898: `IsNewtonPolygonSlope`, `isNewtonPolygonSlope_def`,
  `isNewtonPolygonSlope_iff`, `den_le_diffOpOrder_of_isNewtonPolygonSlope`.
- Lemma 4.1, `\label{LM:non-resonant-image-gap}` (lines 899--933):
  `addVal_act_div_lt_zero_of_not_slope`, `addVal_act_div_ne_zero_of_not_slope`.
- Corollary 4.2, `\label{COR:non-resonant-image-gap}` (lines 935--946):
  `addVal_act_div_lt_zero_of_diffOpOrder_lt_den`,
  `addVal_act_div_ne_zero_of_diffOpOrder_lt_den`.
- Theorem 4.4, `\label{THM:Katzproblem}` (lines 974--1030):
  `eq_of_isGeneralizedAiryOfType_of_isEquivalent`.
- Theorem 4.6, `\label{THM:self-dual}` (lines 1040--1055):
  `isSelfDual_iff_even_and_exists_comp_X_sq`.
-/

public section

noncomputable section

open scoped Polynomial

namespace Papers.arxiv_2607_00359

open RatFunc TauCeti.puiseuxField

/-! ### 1. Newton polygon slopes at $t = 0$ -/

section NewtonPolygon

variable {k : Type*} [Field k]

/-- A rational number $\sigma \in \mathbb{Q}$ is a slope of the Newton polygon of a differential
operator $L \in k(x)[\partial]$ at $t = 0$ ($x = \infty$) if there exists a supporting line
$y = \sigma j + b$ ($b \in \mathbb{Q}$) passing through at least two distinct active points
$(j_1, \mathrm{ord}_t(L_{j_1}))$ and $(j_2, \mathrm{ord}_t(L_{j_2}))$ ($L_{j_1}, L_{j_2} \ne 0$)
such that every active point $(j, \mathrm{ord}_t(L_j))$ ($L_j \ne 0$) lies on or above the line.
-/
@[expose] def IsNewtonPolygonSlope (L : DiffOp k) (σ : ℚ) : Prop :=
  ∃ (j₁ j₂ : ℕ) (b : ℚ),
    j₁ ≠ j₂ ∧
    L.coeff j₁ ≠ 0 ∧
    L.coeff j₂ ≠ 0 ∧
    addVal k (toPuiseuxInf k (L.coeff j₁)) = (σ * (j₁ : ℚ) + b : WithTop ℚ) ∧
    addVal k (toPuiseuxInf k (L.coeff j₂)) = (σ * (j₂ : ℚ) + b : WithTop ℚ) ∧
    ∀ j : ℕ, L.coeff j ≠ 0 →
      (σ * (j : ℚ) + b : WithTop ℚ) ≤ addVal k (toPuiseuxInf k (L.coeff j))

/-- Definitional unfolding of `IsNewtonPolygonSlope`. -/
theorem isNewtonPolygonSlope_def (L : DiffOp k) (σ : ℚ) :
    IsNewtonPolygonSlope L σ =
      (∃ (j₁ j₂ : ℕ) (b : ℚ),
        j₁ ≠ j₂ ∧
        L.coeff j₁ ≠ 0 ∧
        L.coeff j₂ ≠ 0 ∧
        addVal k (toPuiseuxInf k (L.coeff j₁)) = (σ * (j₁ : ℚ) + b : WithTop ℚ) ∧
        addVal k (toPuiseuxInf k (L.coeff j₂)) = (σ * (j₂ : ℚ) + b : WithTop ℚ) ∧
        ∀ j : ℕ, L.coeff j ≠ 0 →
          (σ * (j : ℚ) + b : WithTop ℚ) ≤ addVal k (toPuiseuxInf k (L.coeff j))) :=
  rfl

@[simp, grind =]
theorem isNewtonPolygonSlope_iff {L : DiffOp k} {σ : ℚ} :
    IsNewtonPolygonSlope L σ ↔
      ∃ (j₁ j₂ : ℕ) (b : ℚ),
        j₁ ≠ j₂ ∧
        L.coeff j₁ ≠ 0 ∧
        L.coeff j₂ ≠ 0 ∧
        addVal k (toPuiseuxInf k (L.coeff j₁)) = (σ * (j₁ : ℚ) + b : WithTop ℚ) ∧
        addVal k (toPuiseuxInf k (L.coeff j₂)) = (σ * (j₂ : ℚ) + b : WithTop ℚ) ∧
        ∀ j : ℕ, L.coeff j ≠ 0 →
          (σ * (j : ℚ) + b : WithTop ℚ) ≤ addVal k (toPuiseuxInf k (L.coeff j)) :=
  Iff.rfl

private theorem addVal_toPuiseuxInf_coeff_of_mem_polyDiffOpSubalgebra {T : DiffOp k}
    (hT : T ∈ polyDiffOpSubalgebra k) {j : ℕ} (hj : T.coeff j ≠ 0) :
    ∃ p : k[X],
      algebraMap k[X] (RatFunc k) p = T.coeff j ∧
      addVal k (toPuiseuxInf k (T.coeff j)) = (((-(p.natDegree : ℚ) : ℚ) : WithTop ℚ)) := by
  obtain ⟨p, hp⟩ := mem_polyDiffOpSubalgebra_iff.mp hT j
  have hp0 : p ≠ 0 := by
    rintro rfl
    rw [map_zero] at hp
    exact hj hp.symm
  refine ⟨p, hp, ?_⟩
  rw [← hp]
  exact addVal_toPuiseuxInf_poly (Polynomial.degree_eq_natDegree hp0)

/-- Every slope $\sigma \in \mathbb{Q}$ of the Newton polygon at $t = 0$ of a polynomial-coefficient
differential operator $T \in k[x][\partial]$ has reduced denominator $\sigma.\mathrm{den} \le
\mathrm{ord}(T)$. -/
theorem den_le_diffOpOrder_of_isNewtonPolygonSlope {T : DiffOp k}
    (hT : T ∈ polyDiffOpSubalgebra k) {σ : ℚ} (hσ : IsNewtonPolygonSlope T σ) :
    σ.den ≤ diffOpOrder T := by
  obtain ⟨j₁, j₂, b, hj₁₂, hj₁_ne, hj₂_ne, hy₁, hy₂, _⟩ := hσ
  have hj₁_le : j₁ ≤ diffOpOrder T := TauCeti.OreExtension.le_natDegree_of_ne_zero hj₁_ne
  have hj₂_le : j₂ ≤ diffOpOrder T := TauCeti.OreExtension.le_natDegree_of_ne_zero hj₂_ne
  obtain ⟨p₁, _, hp₁_val⟩ := addVal_toPuiseuxInf_coeff_of_mem_polyDiffOpSubalgebra hT hj₁_ne
  obtain ⟨p₂, _, hp₂_val⟩ := addVal_toPuiseuxInf_coeff_of_mem_polyDiffOpSubalgebra hT hj₂_ne
  have hline₁ : σ * (j₁ : ℚ) + b = -(p₁.natDegree : ℚ) :=
    WithTop.coe_inj.mp (hy₁.symm.trans hp₁_val)
  have hline₂ : σ * (j₂ : ℚ) + b = -(p₂.natDegree : ℚ) :=
    WithTop.coe_inj.mp (hy₂.symm.trans hp₂_val)
  set d : ℤ := (j₂ : ℤ) - (j₁ : ℤ)
  set y : ℤ := (p₁.natDegree : ℤ) - (p₂.natDegree : ℤ)
  have hd_ne : d ≠ 0 := by
    dsimp only [d]
    omega
  have hσd : σ * (d : ℚ) = (y : ℚ) := by
    dsimp only [d, y]
    push_cast
    linarith
  have hnum_den : (σ.num : ℚ) * (d : ℚ) = (y : ℚ) * (σ.den : ℚ) := by
    have hden_ne : (σ.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr σ.den_nz
    have hnd : (σ.num : ℚ) / (σ.den : ℚ) = σ := Rat.num_div_den σ
    rw [← hnd, div_mul_eq_mul_div] at hσd
    exact (div_eq_iff hden_ne).mp hσd
  have hnum_den_int : σ.num * d = y * (σ.den : ℤ) := by
    exact_mod_cast hnum_den
  have hdvd_mul : σ.den ∣ σ.num.natAbs * d.natAbs := by
    have hdvd_int : (σ.den : ℤ) ∣ σ.num * d := ⟨y, by linarith⟩
    have hdvd_nat : σ.den ∣ (σ.num * d).natAbs := Int.ofNat_dvd_left.mp hdvd_int
    rwa [Int.natAbs_mul] at hdvd_nat
  have hdvd_d : σ.den ∣ d.natAbs :=
    σ.reduced.symm.dvd_of_dvd_mul_left hdvd_mul
  have hd_pos : 0 < d.natAbs := Int.natAbs_pos.mpr hd_ne
  have hd_le : d.natAbs ≤ diffOpOrder T := by
    dsimp only [d]
    omega
  exact (Nat.le_of_dvd hd_pos hdvd_d).trans hd_le

end NewtonPolygon

/-! ### 2. Non-resonant image gap (Lemma 4.1 and Corollary 4.2) -/

section NonResonantImageGap

variable {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]

/-- **Lemma 4.1 (`\label{LM:non-resonant-image-gap}`)**: let
$z = \exp(\int \eta\,dx)\, h$ ($\eta, h \in \mathrm{puiseuxField}\; k$, $h \ne 0$) satisfy
$\mathrm{ord}_t(\delta(z)/z) < 0$, and let $T \in k[x][\partial] \setminus k$. If
$-\mathrm{ord}_t(\delta(z)/z)$ is not a slope of the Newton polygon of $T$ at $t = 0$, then the
Puiseux quotient $g = T(z)/z$ satisfies $\mathrm{ord}_t(g) < 0$. -/
theorem addVal_act_div_lt_zero_of_not_slope {η h : TauCeti.puiseuxField k} (hh : h ≠ 0)
    (hα : addVal k (η + dxDerivation k h / h) < 0)
    {T : DiffOp k} (hT_poly : T ∈ polyDiffOpSubalgebra k)
    (hT_not_const : T ∉ Set.range (TauCeti.OreExtension.C ∘ RatFunc.C))
    (hslope : ∀ r : ℚ,
      addVal k (η + dxDerivation k h / h) = (r : WithTop ℚ) → ¬ IsNewtonPolygonSlope T (-r)) :
    addVal k (exists_act_div_eq_algebraMap_puiseux (η := η) T hh).choose < 0 := by
  classical
  set z : ExpDiffExt k :=
    ExpDiffExt.expInt η * algebraMap (TauCeti.puiseuxField k) (ExpDiffExt k) h
  set α : TauCeti.puiseuxField k := η + dxDerivation k h / h
  set g : TauCeti.puiseuxField k := (exists_act_div_eq_algebraMap_puiseux (η := η) T hh).choose
  have hz : z ≠ 0 :=
    mul_ne_zero (ExpDiffExt.expInt_ne_zero η)
      ((map_ne_zero_iff _ (algebraMap (TauCeti.puiseuxField k) (ExpDiffExt k)).injective).mpr hh)
  have hg_eq : ExpDiffExt.act T z / z = algebraMap (TauCeti.puiseuxField k) (ExpDiffExt k) g :=
    (exists_act_div_eq_algebraMap_puiseux (η := η) T hh).choose_spec
  have hg_sum :
      g = ∑ j ∈ Finset.range (diffOpOrder T + 1),
        toPuiseuxInf k (T.coeff j) * bellDiffPoly j α := by
    apply (algebraMap (TauCeti.puiseuxField k) (ExpDiffExt k)).injective
    rw [← hg_eq, act_div_eq_sum_bellDiffPoly_of_diffOpOrder T hz, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_mul (algebraMap (TauCeti.puiseuxField k) (ExpDiffExt k)),
      ExpDiffExt.ofRatFunc_eq_algebraMap_toPuiseuxInf,
      ExpDiffExt.logDeriv_expInt_mul hh, bellDiffPolyExt_algebraMap_puiseux]
  obtain ⟨rα, hrα'⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt hα)
  have hrα : addVal k α = (rα : WithTop ℚ) := hrα'.symm
  have hrα_neg : rα < 0 := by
    rw [hrα, ← WithTop.coe_zero, WithTop.coe_lt_coe] at hα
    exact hα
  have hnot_slope : ¬ IsNewtonPolygonSlope T (-rα) := hslope rα hrα
  have h0_lt_1 : (0 : WithTop ℚ) < (1 : WithTop ℚ) := by
    rw [← WithTop.coe_zero, ← WithTop.coe_one, WithTop.coe_lt_coe]
    norm_num
  have hbell_val : ∀ j : ℕ,
      addVal k (bellDiffPoly j α) = ((((j : ℚ) * rα : ℚ) : WithTop ℚ)) := by
    intro j
    have hsplit : bellDiffPoly j α = α ^ j + bellDiffCorrection j α := by
      rw [bellDiffCorrection_def]
      ring
    have hpow_val : addVal k (α ^ j) = ((((j : ℚ) * rα : ℚ) : WithTop ℚ)) := by
      rw [AddValuation.map_pow, hrα, ← WithTop.coe_nsmul, nsmul_eq_mul]
    have hlt : addVal k (α ^ j) < addVal k (bellDiffCorrection j α) := by
      rw [AddValuation.map_pow]
      exact mul_addVal_lt_addVal_bellDiffCorrection (lt_trans hα h0_lt_1) j
    rw [hsplit, AddValuation.map_add_eq_of_lt_left (addVal k) hlt, hpow_val]
  let u : ℕ → TauCeti.puiseuxField k := fun j ↦ toPuiseuxInf k (T.coeff j) * bellDiffPoly j α
  have hterm_val : ∀ {j : ℕ} (hj : T.coeff j ≠ 0),
      ∃ p : k[X],
        algebraMap k[X] (RatFunc k) p = T.coeff j ∧
        addVal k (u j) = (((-(p.natDegree : ℚ) + (j : ℚ) * rα : ℚ) : WithTop ℚ)) := by
    intro j hj
    obtain ⟨p, hp, hp_val⟩ := addVal_toPuiseuxInf_coeff_of_mem_polyDiffOpSubalgebra hT_poly hj
    refine ⟨p, hp, ?_⟩
    dsimp only [u]
    rw [AddValuation.map_mul, hp_val, hbell_val j, ← WithTop.coe_add]
  have hT_ne : T ≠ 0 := by
    rintro rfl
    exact hT_not_const ⟨0, by dsimp only [Function.comp_apply]; rw [map_zero, map_zero]⟩
  have hex_neg_term : ∃ j ∈ Finset.range (diffOpOrder T + 1),
      T.coeff j ≠ 0 ∧ addVal k (u j) < 0 := by
    by_cases hord0 : diffOpOrder T = 0
    · have hc0_ne : T.coeff 0 ≠ 0 := by
        have hlead : T.leadingCoeff ≠ 0 := TauCeti.OreExtension.leadingCoeff_eq_zero.not.mpr hT_ne
        rwa [TauCeti.OreExtension.leadingCoeff_def, show T.natDegree = 0 from hord0] at hlead
      obtain ⟨p₀, hp₀, hu₀⟩ := hterm_val hc0_ne
      have hp₀_deg : p₀.natDegree ≠ 0 := by
        intro hdeg0
        apply hT_not_const
        refine ⟨p₀.coeff 0, ?_⟩
        ext i
        cases i with
        | zero =>
          dsimp only [Function.comp_apply]
          rw [TauCeti.OreExtension.coeff_C, ite_eq_left rfl, ← hp₀,
            Polynomial.eq_C_of_natDegree_eq_zero hdeg0, RatFunc.algebraMap_C]
          simp
        | succ m =>
          have hgt : T.natDegree < m + 1 := by
            change diffOpOrder T < m + 1
            omega
          simp [TauCeti.OreExtension.coeff_eq_zero_of_natDegree_lt hgt]
      refine ⟨0, Finset.mem_range.mpr (Nat.succ_pos _), hc0_ne, ?_⟩
      rw [hu₀, ← WithTop.coe_zero, WithTop.coe_lt_coe, Nat.cast_zero, zero_mul, add_zero]
      have hdeg_pos : (0 : ℚ) < (p₀.natDegree : ℚ) :=
        Nat.cast_pos.mpr (Nat.pos_of_ne_zero hp₀_deg)
      linarith
    · set nT : ℕ := diffOpOrder T
      have hnT_ne : T.coeff nT ≠ 0 := by
        rw [← TauCeti.OreExtension.leadingCoeff_def]
        exact TauCeti.OreExtension.leadingCoeff_eq_zero.not.mpr hT_ne
      obtain ⟨pN, _, huN⟩ := hterm_val hnT_ne
      refine ⟨nT, Finset.mem_range.mpr (Nat.lt_succ_self nT), hnT_ne, ?_⟩
      rw [huN, ← WithTop.coe_zero, WithTop.coe_lt_coe]
      have hnT_pos : (0 : ℚ) < (nT : ℚ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hord0)
      have hmul_neg : (nT : ℚ) * rα < 0 := mul_neg_of_pos_of_neg hnT_pos hrα_neg
      have hpN_nonneg : (0 : ℚ) ≤ (pN.natDegree : ℚ) := Nat.cast_nonneg _
      linarith
  let S : Finset ℕ := (Finset.range (diffOpOrder T + 1)).filter (fun j ↦ T.coeff j ≠ 0)
  have hS_ne : S.Nonempty := by
    obtain ⟨j₀, hj₀_mem, hj₀_ne, _⟩ := hex_neg_term
    exact ⟨j₀, Finset.mem_filter.mpr ⟨hj₀_mem, hj₀_ne⟩⟩
  have hg_sum_S : g = ∑ j ∈ S, u j := by
    rw [hg_sum]
    dsimp only [S]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs with hj
    · rfl
    · rw [not_not.mp hj, map_zero, zero_mul]
  let valRat : ℕ → ℚ := fun j ↦
    if hj : T.coeff j ≠ 0 then
      -((addVal_toPuiseuxInf_coeff_of_mem_polyDiffOpSubalgebra hT_poly hj).choose.natDegree : ℚ) +
        (j : ℚ) * rα
    else 0
  have hu_valRat : ∀ {j : ℕ} (hj : T.coeff j ≠ 0),
      addVal k (u j) = (valRat j : WithTop ℚ) := by
    intro j hj
    have hspec := (addVal_toPuiseuxInf_coeff_of_mem_polyDiffOpSubalgebra hT_poly hj).choose_spec.2
    dsimp only [valRat, u]
    rw [dite_eq_left hj, AddValuation.map_mul]
    rw (occs := .pos [1]) [hspec]
    rw [hbell_val j, ← WithTop.coe_add]
  set b : ℚ := S.inf' hS_ne valRat
  obtain ⟨j₁, hj₁_S, hj₁_eq⟩ := Finset.exists_mem_eq_inf' hS_ne valRat
  have hj₁_ne : T.coeff j₁ ≠ 0 := (Finset.mem_filter.mp hj₁_S).2
  have hb_neg : b < 0 := by
    obtain ⟨j₀, hj₀_mem, hj₀_ne, hu₀_neg⟩ := hex_neg_term
    have hj₀_S : j₀ ∈ S := Finset.mem_filter.mpr ⟨hj₀_mem, hj₀_ne⟩
    have hle : b ≤ valRat j₀ := Finset.inf'_le valRat hj₀_S
    rw [hu_valRat hj₀_ne, ← WithTop.coe_zero, WithTop.coe_lt_coe] at hu₀_neg
    exact lt_of_le_of_lt hle hu₀_neg
  have hunique_min : ∀ j ∈ S, j ≠ j₁ → b < valRat j := by
    intro j hj_S hjj₁
    have hj_ne : T.coeff j ≠ 0 := (Finset.mem_filter.mp hj_S).2
    have hle : b ≤ valRat j := Finset.inf'_le valRat hj_S
    refine lt_of_le_of_ne hle ?_
    intro heq_val
    apply hnot_slope
    refine ⟨j₁, j, b, hjj₁.symm, hj₁_ne, hj_ne, ?_, ?_, ?_⟩
    · have hspec₁ :=
        (addVal_toPuiseuxInf_coeff_of_mem_polyDiffOpSubalgebra hT_poly hj₁_ne).choose_spec.2
      rw [hspec₁, ← WithTop.coe_mul, ← WithTop.coe_add, WithTop.coe_inj]
      have hv₁ : valRat j₁ = b := hj₁_eq.symm
      dsimp only [valRat] at hv₁
      rw [dite_eq_left hj₁_ne] at hv₁
      linarith
    · have hspec :=
        (addVal_toPuiseuxInf_coeff_of_mem_polyDiffOpSubalgebra hT_poly hj_ne).choose_spec.2
      rw [hspec, ← WithTop.coe_mul, ← WithTop.coe_add, WithTop.coe_inj]
      have hv : valRat j = b := heq_val.symm
      dsimp only [valRat] at hv
      rw [dite_eq_left hj_ne] at hv
      linarith
    · intro i hi_ne
      have hi_S : i ∈ S := Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr
          (Nat.lt_succ_of_le (TauCeti.OreExtension.le_natDegree_of_ne_zero hi_ne)), hi_ne⟩
      have hbi_le : b ≤ valRat i := Finset.inf'_le valRat hi_S
      have hspec_i :=
        (addVal_toPuiseuxInf_coeff_of_mem_polyDiffOpSubalgebra hT_poly hi_ne).choose_spec.2
      rw [hspec_i, ← WithTop.coe_mul, ← WithTop.coe_add, WithTop.coe_le_coe]
      dsimp only [valRat] at hbi_le
      rw [dite_eq_left hi_ne] at hbi_le
      linarith
  have hrest_gt : addVal k (u j₁) < addVal k (∑ j ∈ S.erase j₁, u j) := by
    rw [hu_valRat hj₁_ne, hj₁_eq.symm]
    refine AddValuation.map_lt_sum (addVal k) WithTop.coe_ne_top fun j hj_erase ↦ ?_
    obtain ⟨hjj₁, hj_S⟩ := Finset.mem_erase.mp hj_erase
    have hj_ne : T.coeff j ≠ 0 := (Finset.mem_filter.mp hj_S).2
    rw [hu_valRat hj_ne, WithTop.coe_lt_coe]
    exact hunique_min j hj_S hjj₁
  have hg_split : g = u j₁ + ∑ j ∈ S.erase j₁, u j := by
    rw [hg_sum_S, Finset.add_sum_erase S u hj₁_S]
  rw [hg_split, AddValuation.map_add_eq_of_lt_left (addVal k) hrest_gt, hu_valRat hj₁_ne,
    hj₁_eq.symm, ← WithTop.coe_zero, WithTop.coe_lt_coe]
  exact hb_neg

/-- Nonvanishing valuation consequence of Lemma 4.1 (`\label{LM:non-resonant-image-gap}`): under
the hypotheses of `addVal_act_div_lt_zero_of_not_slope`, $\mathrm{ord}_t(T(z)/z) \ne 0$. -/
theorem addVal_act_div_ne_zero_of_not_slope {η h : TauCeti.puiseuxField k} (hh : h ≠ 0)
    (hα : addVal k (η + dxDerivation k h / h) < 0)
    {T : DiffOp k} (hT_poly : T ∈ polyDiffOpSubalgebra k)
    (hT_not_const : T ∉ Set.range (TauCeti.OreExtension.C ∘ RatFunc.C))
    (hslope : ∀ r : ℚ,
      addVal k (η + dxDerivation k h / h) = (r : WithTop ℚ) → ¬ IsNewtonPolygonSlope T (-r)) :
    addVal k (exists_act_div_eq_algebraMap_puiseux (η := η) T hh).choose ≠ 0 :=
  ne_of_lt (addVal_act_div_lt_zero_of_not_slope hh hα hT_poly hT_not_const hslope)

/-- **Corollary 4.2 (`\label{COR:non-resonant-image-gap}`)**: let
$z = \exp(\int \eta\,dx)\, h$ ($\eta, h \in \mathrm{puiseuxField}\; k$, $h \ne 0$) have
$\mathrm{ord}_t(\delta(z)/z) = r < 0$. For any $T \in k[x][\partial]$ with
$\mathrm{ord}(T) < \mathrm{den}(r)$, if $T(z)/z \notin k$, then the Puiseux quotient
$g = T(z)/z$ satisfies $\mathrm{ord}_t(g) < 0$. -/
theorem addVal_act_div_lt_zero_of_diffOpOrder_lt_den {η h : TauCeti.puiseuxField k} (hh : h ≠ 0)
    {r : ℚ} (hr_neg : r < 0)
    (hα : addVal k (η + dxDerivation k h / h) = (r : WithTop ℚ))
    {T : DiffOp k} (hT_poly : T ∈ polyDiffOpSubalgebra k)
    (hord : diffOpOrder T < r.den)
    (hTz_not_const :
      ExpDiffExt.act T
          (ExpDiffExt.expInt η * algebraMap (TauCeti.puiseuxField k) (ExpDiffExt k) h) /
        (ExpDiffExt.expInt η * algebraMap (TauCeti.puiseuxField k) (ExpDiffExt k) h) ∉
        Set.range (algebraMap k (ExpDiffExt k))) :
    addVal k (exists_act_div_eq_algebraMap_puiseux (η := η) T hh).choose < 0 := by
  have hα_lt : addVal k (η + dxDerivation k h / h) < 0 := by
    rw [hα, ← WithTop.coe_zero, WithTop.coe_lt_coe]
    exact hr_neg
  have hT_not_const : T ∉ Set.range (TauCeti.OreExtension.C ∘ RatFunc.C) := by
    rintro ⟨c, rfl⟩
    set z : ExpDiffExt k :=
      ExpDiffExt.expInt η * algebraMap (TauCeti.puiseuxField k) (ExpDiffExt k) h
    have hz : z ≠ 0 :=
      mul_ne_zero (ExpDiffExt.expInt_ne_zero η)
        ((map_ne_zero_iff _ (algebraMap (TauCeti.puiseuxField k) (ExpDiffExt k)).injective).mpr hh)
    apply hTz_not_const
    refine ⟨c, ?_⟩
    dsimp only [Function.comp_apply]
    rw [ExpDiffExt.act_C, ExpDiffExt.ofRatFunc_eq_algebraMap_toPuiseuxInf, toPuiseuxInf_C,
      ← IsScalarTower.algebraMap_apply k (TauCeti.puiseuxField k) (ExpDiffExt k),
      mul_div_cancel_right₀ _ hz]
  refine addVal_act_div_lt_zero_of_not_slope hh hα_lt hT_poly hT_not_const fun r' hr' hslope ↦ ?_
  have hr'_eq : r' = r := WithTop.coe_inj.mp (hr'.symm.trans hα)
  subst hr'_eq
  have hden_le := den_le_diffOpOrder_of_isNewtonPolygonSlope hT_poly hslope
  rw [Rat.neg_den] at hden_le
  omega

/-- Nonvanishing valuation consequence of Corollary 4.2 (`\label{COR:non-resonant-image-gap}`):
under the hypotheses of `addVal_act_div_lt_zero_of_diffOpOrder_lt_den`,
$\mathrm{ord}_t(T(z)/z) \ne 0$. -/
theorem addVal_act_div_ne_zero_of_diffOpOrder_lt_den {η h : TauCeti.puiseuxField k} (hh : h ≠ 0)
    {r : ℚ} (hr_neg : r < 0)
    (hα : addVal k (η + dxDerivation k h / h) = (r : WithTop ℚ))
    {T : DiffOp k} (hT_poly : T ∈ polyDiffOpSubalgebra k)
    (hord : diffOpOrder T < r.den)
    (hTz_not_const :
      ExpDiffExt.act T
          (ExpDiffExt.expInt η * algebraMap (TauCeti.puiseuxField k) (ExpDiffExt k) h) /
        (ExpDiffExt.expInt η * algebraMap (TauCeti.puiseuxField k) (ExpDiffExt k) h) ∉
        Set.range (algebraMap k (ExpDiffExt k))) :
    addVal k (exists_act_div_eq_algebraMap_puiseux (η := η) T hh).choose ≠ 0 :=
  ne_of_lt (addVal_act_div_lt_zero_of_diffOpOrder_lt_den hh hr_neg hα hT_poly hord hTz_not_const)

end NonResonantImageGap

/-! ### 3. Affirmative answer to Katz's equivalence question (Theorem 4.4) -/

section KatzRigidity

variable {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]

private theorem den_neg_div_eq_of_gcd_eq_one {n m : ℕ} (hn : n ≠ 0) (hgcd : Nat.gcd n m = 1) :
    (-(m : ℚ) / (n : ℚ)).den = n := by
  set r : ℚ := -(m : ℚ) / (n : ℚ)
  have hnum_den : (r.num : ℚ) * (n : ℚ) = -(m : ℚ) * (r.den : ℚ) := by
    have hn_ne : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    have hden_ne : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_nz
    have hnd : (r.num : ℚ) / (r.den : ℚ) = -(m : ℚ) / (n : ℚ) := Rat.num_div_den r
    rw [div_eq_div_iff hden_ne hn_ne] at hnd
    exact hnd
  have hnum_den_int : r.num * (n : ℤ) = -(m : ℤ) * (r.den : ℤ) := by
    exact_mod_cast hnum_den
  have hdvd_den : r.den ∣ n := by
    have hdvd_int : (r.den : ℤ) ∣ r.num * (n : ℤ) := ⟨-(m : ℤ), by linarith⟩
    have hdvd_nat : r.den ∣ (r.num * (n : ℤ)).natAbs := Int.ofNat_dvd_left.mp hdvd_int
    rw [Int.natAbs_mul, Int.natAbs_natCast] at hdvd_nat
    exact r.reduced.symm.dvd_of_dvd_mul_left hdvd_nat
  have hdvd_n : n ∣ r.den := by
    have hdvd_int : (n : ℤ) ∣ (m : ℤ) * (r.den : ℤ) := ⟨-r.num, by linarith⟩
    have hdvd_nat : n ∣ ((m : ℤ) * (r.den : ℤ)).natAbs := Int.ofNat_dvd_left.mp hdvd_int
    rw [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast] at hdvd_nat
    exact (Nat.coprime_iff_gcd_eq_one.mpr hgcd).dvd_of_dvd_mul_left hdvd_nat
  exact Nat.dvd_antisymm hdvd_den hdvd_n

omit [IsAlgClosed k] [CharZero k] in
private theorem natDegree_sub_lt_of_monic_degree_eq {P₁ P₂ : k[X]} {n : ℕ}
    (hP₁ : P₁.Monic) (hP₁n : P₁.degree = (n : WithBot ℕ))
    (hP₂ : P₂.Monic) (hP₂n : P₂.degree = (n : WithBot ℕ))
    (hne : P₁ ≠ P₂) :
    (P₁ - P₂).natDegree < n := by
  have hdeg₁ : P₁.natDegree = n := Polynomial.natDegree_eq_of_degree_eq_some hP₁n
  have hdeg₂ : P₂.natDegree = n := Polynomial.natDegree_eq_of_degree_eq_some hP₂n
  by_contra! hge
  have hlead_ne : (P₁ - P₂).coeff (P₁ - P₂).natDegree ≠ 0 :=
    Polynomial.leadingCoeff_ne_zero.mpr (sub_ne_zero.mpr hne)
  apply hlead_ne
  rw [Polynomial.coeff_sub]
  rcases eq_or_lt_of_le hge with heq | hgt
  · rw [← heq, ← hdeg₁, Polynomial.coeff_natDegree, hP₁.leadingCoeff,
      hdeg₁, ← hdeg₂, Polynomial.coeff_natDegree, hP₂.leadingCoeff, sub_self]
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hdeg₁.symm ▸ hgt),
      Polynomial.coeff_eq_zero_of_natDegree_lt (hdeg₂.symm ▸ hgt), sub_self]

/-- **Theorem 4.4 (`\label{THM:Katzproblem}`, affirmative answer to Katz's Question 1.3)**:
over an algebraically closed field $k$ of characteristic zero, any two equivalent generalized Airy
operators $L_1, L_2 \in k(x)[\partial]$ of the same type $(n, m)$ with $nm \ne 0$ and
$\gcd(n, m) = 1$ are equal. -/
theorem eq_of_isGeneralizedAiryOfType_of_isEquivalent {L₁ L₂ : DiffOp k} {n m : ℕ}
    (hL₁ : IsGeneralizedAiryOfType L₁ n m) (hL₂ : IsGeneralizedAiryOfType L₂ n m)
    (hnm : n * m ≠ 0) (hgcd : Nat.gcd n m = 1) (heq : IsEquivalent L₁ L₂) :
    L₁ = L₂ := by
  have hn : n ≠ 0 := (Nat.mul_ne_zero_iff.mp hnm).1
  have hm : m ≠ 0 := (Nat.mul_ne_zero_iff.mp hnm).2
  have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
  have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
  obtain ⟨P₁, Q₁, hP₁, hP₁n, hQ₁m, hQ₁0, rfl⟩ := hL₁
  obtain ⟨P₂, Q₂, hP₂, hP₂n, hQ₂m, hQ₂0, rfl⟩ := hL₂
  have hL₁_type : IsGeneralizedAiryOfType (airyOp P₁ Q₁) n m :=
    ⟨P₁, Q₁, hP₁, hP₁n, hQ₁m, hQ₁0, rfl⟩
  have hL₂_type : IsGeneralizedAiryOfType (airyOp P₂ Q₂) n m :=
    ⟨P₂, Q₂, hP₂, hP₂n, hQ₂m, hQ₂0, rfl⟩
  obtain ⟨P₁', Q₁', η, h, _, _, _, _, hQ₁'0, hL₁_eq, hη_inj, _, hη_root, hh_ne, _, _, hh_sol, _⟩ :=
    exists_basis_solutionSubmodule_of_isGeneralizedAiryOfType hL₁_type hn
  obtain ⟨rfl, rfl⟩ := (airyOp_eq_iff hQ₁0 hQ₁'0).mp hL₁_eq
  let z : Fin n → ExpDiffExt k := fun i ↦
    ExpDiffExt.expInt (η i) * algebraMap (TauCeti.puiseuxField k) (ExpDiffExt k) (h i)
  have hz_ne : ∀ i : Fin n, z i ≠ 0 := fun i ↦
    mul_ne_zero (ExpDiffExt.expInt_ne_zero (η i))
      ((map_ne_zero_iff _ (algebraMap (TauCeti.puiseuxField k) (ExpDiffExt k)).injective).mpr
        (hh_ne i))
  have hlin : LinearIndependent k z :=
    linearIndependent_expInt_mul_of_roots hP₁ hP₁n hQ₁m hn hm hη_inj hη_root hh_ne hh_sol
  have hsol₁ : ∀ i : Fin n, ExpDiffExt.act (airyOp P₁ Q₁) (z i) = 0 := fun i ↦
    (ExpDiffExt.act_airyOp_expInt_mul_eq_zero_iff P₁ Q₁ (η i) (h i)).mpr (hh_sol i)
  have hord₁_pos : 1 ≤ diffOpOrder (airyOp P₁ Q₁) := by
    rw [diffOpOrder_airyOp hP₁n]
    exact hn_pos
  obtain ⟨T, hT, hT_ord⟩ := exists_transformsInto_lt heq hord₁_pos
  rw [diffOpOrder_airyOp hP₁n] at hT_ord
  have hT_poly : T ∈ polyDiffOpSubalgebra k :=
    mem_polyDiffOpSubalgebra_of_transformsInto hL₁_type hL₂_type hnm hT hT_ord
  have hsol₂ : ∀ i : Fin n, ExpDiffExt.act (airyOp P₂ Q₂) (ExpDiffExt.act T (z i)) = 0 := fun i ↦
    ExpDiffExt.mem_solutionSubmodule_iff.mp
      (ExpDiffExt.act_mem_solutionSubmodule_of_transformsInto hT
        (ExpDiffExt.mem_solutionSubmodule_iff.mpr (hsol₁ i)))
  have hTz_ne : ∀ i : Fin n, ExpDiffExt.act T (z i) ≠ 0 := fun i ↦
    ExpDiffExt.act_ne_zero_of_transformsInto hT
      (ExpDiffExt.mem_solutionSubmodule_iff.mpr (hsol₁ i)) (hz_ne i)
  by_cases hall_const :
      ∀ i : Fin n, ExpDiffExt.act T (z i) / z i ∈ Set.range (algebraMap k (ExpDiffExt k))
  · have hsol₂' : ∀ i : Fin n, ExpDiffExt.act (airyOp P₂ Q₂) (z i) = 0 := by
      intro i
      obtain ⟨c, hc⟩ := hall_const i
      have hTz_eq : ExpDiffExt.act T (z i) = c • z i := by
        rw [Algebra.smul_def, hc, div_mul_cancel₀ _ (hz_ne i)]
      have hc0 : c ≠ 0 := by
        rintro rfl
        rw [zero_smul] at hTz_eq
        exact hTz_ne i hTz_eq
      have hsmul0 : c • ExpDiffExt.act (airyOp P₂ Q₂) (z i) = 0 := by
        rw [← ExpDiffExt.act_smul, ← hTz_eq, hsol₂ i]
      exact (smul_eq_zero.mp hsmul0).resolve_left hc0
    exact ExpDiffExt.eq_of_monic_act_eq_zero_of_linearIndependent
      (airyOp_monic hP₁ hP₁n hn) (airyOp_monic hP₂ hP₂n hn)
      (diffOpOrder_airyOp hP₁n) (diffOpOrder_airyOp hP₂n) hlin hsol₁ hsol₂'
  · push Not at hall_const
    obtain ⟨ρ, hTρ⟩ := hall_const
    by_contra hLneq
    let r : ℚ := -(m : ℚ) / (n : ℚ)
    have hr_neg : r < 0 :=
      div_neg_of_neg_of_pos (neg_lt_zero.mpr (Nat.cast_pos.mpr hm_pos)) (Nat.cast_pos.mpr hn_pos)
    have hη_val : addVal k (η ρ) = (r : WithTop ℚ) :=
      addVal_eq_neg_div_of_aeval_add_eq_zero hP₁ hP₁n hQ₁m hn hm (hη_root ρ)
    have hη_neg : addVal k (η ρ) < 0 := by
      rw [hη_val, ← WithTop.coe_zero, WithTop.coe_lt_coe]
      exact hr_neg
    have hh_gt_η : addVal k (η ρ) < addVal k (dxDerivation k (h ρ) / h ρ) := by
      by_cases hh_const : h ρ ∈ Set.range (algebraMap k (TauCeti.puiseuxField k))
      · rw [dxDerivation_eq_zero_iff.mpr hh_const, zero_div, AddValuation.map_zero (addVal k)]
        exact lt_of_lt_of_le hη_neg le_top
      · have h1_le : (1 : WithTop ℚ) ≤ addVal k (dxDerivation k (h ρ) / h ρ) :=
          one_le_addVal_dxDerivation_div hh_const
        have h0_lt_1 : (0 : WithTop ℚ) < (1 : WithTop ℚ) := by
          rw [← WithTop.coe_zero, ← WithTop.coe_one, WithTop.coe_lt_coe]
          norm_num
        exact lt_of_lt_of_le (lt_trans hη_neg h0_lt_1) h1_le
    have hα_val : addVal k (η ρ + dxDerivation k (h ρ) / h ρ) = (r : WithTop ℚ) := by
      rw [AddValuation.map_add_eq_of_lt_left (addVal k) hh_gt_η, hη_val]
    have hr_den : r.den = n := den_neg_div_eq_of_gcd_eq_one hn hgcd
    have hord_lt_den : diffOpOrder T < r.den := hr_den.symm ▸ hT_ord
    set g : TauCeti.puiseuxField k :=
      (exists_act_div_eq_algebraMap_puiseux (η := η ρ) T (hh_ne ρ)).choose
    have hg_eq :
        ExpDiffExt.act T (z ρ) / z ρ = algebraMap (TauCeti.puiseuxField k) (ExpDiffExt k) g :=
      (exists_act_div_eq_algebraMap_puiseux (η := η ρ) T (hh_ne ρ)).choose_spec
    have hg_val_ne : addVal k g ≠ 0 :=
      addVal_act_div_ne_zero_of_diffOpOrder_lt_den (hh_ne ρ) hr_neg hα_val hT_poly
        hord_lt_den hTρ
    have hg_nonconst : g ∉ Set.range (algebraMap k (TauCeti.puiseuxField k)) := by
      rintro ⟨c, hc⟩
      apply hTρ
      refine ⟨c, ?_⟩
      rw [hg_eq, ← hc,
        ← IsScalarTower.algebraMap_apply k (TauCeti.puiseuxField k) (ExpDiffExt k)]
    have hTzρ_fac :
        ExpDiffExt.act T (z ρ) = z ρ * algebraMap (TauCeti.puiseuxField k) (ExpDiffExt k) g :=
      ((div_eq_iff (hz_ne ρ)).mp hg_eq).trans (mul_comm _ _)
    have hμ : contactOrder T (z ρ) = ((1 : ℚ) : WithTop ℚ) := by
      rw [contactOrder_expInt_mul_eq_addVal_dxDerivation_div (hh_ne ρ)
        (fun hg0 ↦ hTρ ⟨0, by rw [hg_eq, hg0, map_zero, map_zero]⟩) hTzρ_fac]
      exact (addVal_dxDerivation_div_eq_one_iff hg_nonconst).mpr hg_val_ne
    obtain ⟨hcases, -, -⟩ := degree_obstruction hP₁ hP₁n hQ₁m hQ₁0 hP₂ hP₂n hQ₂m hQ₂0 hn hm
      hLneq (hh_ne ρ) (hη_root ρ) (hsol₁ ρ) hTρ (hsol₂ ρ) hμ
    have hcop : Nat.Coprime n m := Nat.coprime_iff_gcd_eq_one.mpr hgcd
    rcases hcases with ⟨hPne, hQne, hrel1⟩ | ⟨hQne, hrel2⟩ | ⟨hPne, hrel3⟩
    · have hr_lt : (P₁ - P₂).natDegree < n :=
        natDegree_sub_lt_of_monic_degree_eq hP₁ hP₁n hP₂ hP₂n hPne
      have hs_pos : 0 < (Q₁ - Q₂).natDegree := by
        by_contra! hs0
        apply hQne
        have hQC : Q₁ - Q₂ = Polynomial.C ((Q₁ - Q₂).coeff 0) :=
          Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hs0)
        have hev0 : (Q₁ - Q₂).eval 0 = 0 := by simp [hQ₁0, hQ₂0]
        rw [hQC, Polynomial.eval_C] at hev0
        have hzero : Q₁ - Q₂ = 0 := by rw [hQC, hev0, map_zero]
        exact sub_eq_zero.mp hzero
      have hnat1 : n * (Q₁ - Q₂).natDegree = (P₁ - P₂).natDegree * m := by
        exact_mod_cast hrel1
      have hdvd_r : n ∣ (P₁ - P₂).natDegree :=
        hcop.dvd_of_dvd_mul_right ⟨(Q₁ - Q₂).natDegree, hnat1.symm⟩
      have hr0 : (P₁ - P₂).natDegree = 0 := Nat.eq_zero_of_dvd_of_lt hdvd_r hr_lt
      rw [hr0, zero_mul, Nat.mul_eq_zero] at hnat1
      omega
    · have hnsub : ((n : ℚ) - 1) = ((n - 1 : ℕ) : ℚ) := (Nat.cast_sub hn_pos).symm
      rw [hnsub] at hrel2
      have hnat2 : n * ((Q₁ - Q₂).natDegree + 1) = (n - 1) * m := by
        exact_mod_cast hrel2
      have hdvd_n1 : n ∣ n - 1 :=
        hcop.dvd_of_dvd_mul_right ⟨(Q₁ - Q₂).natDegree + 1, hnat2.symm⟩
      have hn1_zero : n - 1 = 0 := Nat.eq_zero_of_dvd_of_lt hdvd_n1 (by omega)
      rw [hn1_zero, zero_mul, Nat.mul_eq_zero] at hnat2
      omega
    · have hr_lt : (P₁ - P₂).natDegree < n :=
        natDegree_sub_lt_of_monic_degree_eq hP₁ hP₁n hP₂ hP₂n hPne
      have hnsub : (n : ℚ) - 1 - ((P₁ - P₂).natDegree : ℚ) =
          ((n - 1 - (P₁ - P₂).natDegree : ℕ) : ℚ) := by
        have hle1 : 1 ≤ n := hn_pos
        have hle2 : (P₁ - P₂).natDegree ≤ n - 1 := by omega
        rw [Nat.cast_sub hle2, Nat.cast_sub hle1, Nat.cast_one]
      rw [hnsub, mul_one] at hrel3
      have hnat3 : n = (n - 1 - (P₁ - P₂).natDegree) * m := by
        exact_mod_cast hrel3
      have hdvd_rem : n ∣ n - 1 - (P₁ - P₂).natDegree :=
        hcop.dvd_of_dvd_mul_right ⟨1, by linarith⟩
      have hrem0 : n - 1 - (P₁ - P₂).natDegree = 0 :=
        Nat.eq_zero_of_dvd_of_lt hdvd_rem (by omega)
      rw [hrem0, zero_mul] at hnat3
      exact hn hnat3

end KatzRigidity

/-! ### 4. Characterization of self-dual generalized Airy operators (Theorem 4.6) -/

section SelfDualityCharacterization

variable {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]

omit [IsAlgClosed k] [CharZero k] in
private theorem finset_sum_coeff_poly {ι : Type*} (s : Finset ι) (f : ι → k[X]) (d : ℕ) :
    (∑ j ∈ s, f j).coeff d = ∑ j ∈ s, (f j).coeff d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih => rw [Finset.sum_insert hj, Polynomial.coeff_add, ih, Finset.sum_insert hj]

omit [IsAlgClosed k] in
private theorem exists_comp_X_sq_of_adjointPoly_eq {P : k[X]} {ℓ : ℕ}
    (hPn : P.degree = ((2 * ℓ : ℕ) : WithBot ℕ)) (hPadj : P = adjointPoly P) :
    ∃ S : k[X], P = S.comp (Polynomial.X ^ 2) := by
  have hPnat : P.natDegree = 2 * ℓ := Polynomial.natDegree_eq_of_degree_eq_some hPn
  have hodd : ∀ m : ℕ, P.coeff (2 * m + 1) = 0 := by
    intro m
    by_cases hgt : 2 * ℓ < 2 * m + 1
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt (hPnat.symm ▸ hgt)
    · have hsub_odd : Odd (2 * ℓ - (2 * m + 1)) := ⟨ℓ - m - 1, by omega⟩
      have hcoeff_eq := congrArg (fun p : k[X] ↦ p.coeff (2 * m + 1)) hPadj
      rw [coeff_adjointPoly hPn, hsub_odd.neg_one_pow, neg_one_mul] at hcoeff_eq
      have htwo : (2 : k) * P.coeff (2 * m + 1) = 0 := by
        linear_combination hcoeff_eq
      have htwo_ne : (2 : k) ≠ 0 := two_ne_zero
      exact (mul_eq_zero.mp htwo).resolve_left htwo_ne
  refine ⟨∑ i ∈ Finset.range (ℓ + 1), Polynomial.monomial i (P.coeff (2 * i)), ?_⟩
  ext d
  simp only [Polynomial.sum_comp, finset_sum_coeff_poly]
  rcases Nat.even_or_odd d with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hm2 : m + m = 2 * m := by ring
    rw [hm2]
    by_cases hm_le : m ≤ ℓ
    · rw [Finset.sum_eq_single m]
      · simp [Polynomial.monomial_comp, ← pow_mul, mul_comm 2 m]
      · intro i _ him
        simp [Polynomial.monomial_comp, ← pow_mul]
        omega
      · intro hnot
        exact False.elim (hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le hm_le)))
    · have hgt : P.natDegree < 2 * m := by omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, Finset.sum_eq_zero]
      intro i hi
      have hi_lt : i < ℓ + 1 := Finset.mem_range.mp hi
      simp [Polynomial.monomial_comp, ← pow_mul]
      omega
  · rw [hodd m, Finset.sum_eq_zero]
    intro i _
    simp [Polynomial.monomial_comp, ← pow_mul]
    omega

/-- **Theorem 4.6 (`\label{THM:self-dual}`)**: let $\mathcal{L} = P(\partial) + Q(x)$ be a
generalized Airy operator of type $(n, m)$ with $nm \ne 0$ and $\gcd(n, m) = 1$ over an
algebraically closed field $k$ of characteristic zero. Then $\mathcal{L}$ is self-dual if and only
if $n$ is even and $P(Y) = S(Y^2)$ for some $S \in k[Y]$. -/
theorem isSelfDual_iff_even_and_exists_comp_X_sq {P Q : k[X]} {n m : ℕ}
    (hP : P.Monic) (hPn : P.degree = (n : WithBot ℕ)) (hQm : Q.degree = (m : WithBot ℕ))
    (hQ0 : Q.eval 0 = 0) (hnm : n * m ≠ 0) (hgcd : Nat.gcd n m = 1) :
    IsSelfDual (airyOp P Q) ↔ Even n ∧ ∃ S : k[X], P = S.comp (Polynomial.X ^ 2) := by
  have hL : IsGeneralizedAiryOfType (airyOp P Q) n m :=
    ⟨P, Q, hP, hPn, hQm, hQ0, rfl⟩
  refine ⟨fun hsd ↦ ?_, fun ⟨hEven, S, hP_eq⟩ ↦ ?_⟩
  · have hEq : airyOp P Q = adjointDiffOp (airyOp P Q) :=
      eq_of_isGeneralizedAiryOfType_of_isEquivalent hL hL.adjointDiffOp hnm hgcd hsd
    rw [adjointDiffOp_airyOp hPn] at hEq
    have hQ0' : ((-1 : k) ^ n • Q).eval 0 = 0 := by
      rw [Polynomial.eval_smul, hQ0, smul_zero]
    obtain ⟨hPadj, hQadj⟩ := (airyOp_eq_iff hQ0 hQ0').mp hEq
    have hEven : Even n := by
      by_contra hnot_even
      rw [Nat.not_even_iff_odd] at hnot_even
      rw [hnot_even.neg_one_pow, neg_one_smul] at hQadj
      have htwoQ : (2 : k) • Q = 0 := by
        have hadd : Q + Q = 0 := by
          conv_lhs => rhs; rw [hQadj]
          exact add_neg_cancel Q
        rwa [two_smul]
      have hQ_zero : Q = 0 := (smul_eq_zero.mp htwoQ).resolve_left two_ne_zero
      rw [hQ_zero, Polynomial.degree_zero] at hQm
      exact WithBot.bot_ne_coe hQm
    obtain ⟨ℓ, h2ℓ⟩ := hEven
    have hPn' : P.degree = ((2 * ℓ : ℕ) : WithBot ℕ) := by
      rw [hPn]
      congr 1
      omega
    exact ⟨⟨ℓ, h2ℓ⟩, exists_comp_X_sq_of_adjointPoly_eq hPn' hPadj⟩
  · apply IsSelfDual.of_eq hL.ne_zero
    rw [adjointDiffOp_airyOp hPn, hP_eq, adjointPoly_comp_X_sq, hEven.neg_one_pow, one_smul]

end SelfDualityCharacterization

end Papers.arxiv_2607_00359
