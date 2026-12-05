module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anton Malandii, Stan Uryasev, "Biased Mean
   Quadrangle and Applications", arXiv:2603.26901 (v1), https://arxiv.org/abs/2603.26901.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.UniformOn
public import Papers.arxiv_2603_26901.BMQMinimax
public import Papers.arxiv_2603_26901.Regression
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Counterexamples for the Biased Mean Quadrangle

This module formalizes explicit counterexamples to claims in the source preprint
`arXiv:2603.26901` (v1) across Sections 2–4 (Definition 2.9, Proposition 3.1, Proposition 3.7,
Corollary 3.8, Example 3.1, Theorem 4.1, and Example 4.1 Question B). See
`Papers/arxiv_2603_26901/RegressionCounterexamples.lean` for Section 4 conditional-quantile and
flat-CDF regression counterexamples, and `Papers/arxiv_2603_26901/Witnesses.lean` for joint
non-vacuity witnesses.

## Main declarations

* `Papers.arxiv_2603_26901.bmqError_proj_nonunique_witness`,
  `Papers.arxiv_2603_26901.bmqError_proj_nonunique_isMinOn`,
  `Papers.arxiv_2603_26901.bmqStatistic_singleton_ne_argmin_bmqError_witness`,
  `Papers.arxiv_2603_26901.bmq_subregular_domain_swap_witness`: counterexamples to the necessity
  of branch equality and `(Q4)` singleton statistic `{S_x(X)}` in Proposition 3.1 for `x ≠ 0`,
  and to the swapped positivity domains in Definition 2.9 (`main.tex:541`).
* `Papers.arxiv_2603_26901.fin2ProbMeasure`, `Papers.arxiv_2603_26901.fin2Lp`: uniform
  probability measure on `Fin 2` and two-point `L¹` random variables.
* `Papers.arxiv_2603_26901.bmq_cvar_deviation_argmin_strict_subset_witness`,
  `Papers.arxiv_2603_26901.bmq_cvar_deviation_argmin_ne_witness`: counterexample on a compact
  convex segment in `L¹(Fin 2)` showing that `argmin_{X ∈ 𝒳} D_x(X)` can strictly contain
  `argmin_{X ∈ 𝒳} D_α(X)` rather than coincide with it.
* `Papers.arxiv_2603_26901.portfolio_risk_open_alpha_counterexample`: counterexample to
  Corollary 3.8 and Example 3.1 showing
  that no interior `α ∈ (0, 1)` gives `argmin_{𝒳_{w, μ}} R_x = argmin_{𝒳_{w, μ}} R_α` on a
  compact convex portfolio slice with `μ = 1 > 0` and `x = 2`.
* `Papers.arxiv_2603_26901.bmr_qr_inclusion_boundary_counterexample`,
  `bmr_qr_nonconvex_counterexample`: counterexamples to Theorem 4.1 and Example 4.1 showing
  that `α* ∈ [ℙ(Z_{f*} < 0), ℙ(Z_{f*} ≤ 0)]` fails when `α* = 1` (atom at `0`, undefined
  `δ = γ / (1 - α*)`) or when `𝒞` is non-convex (`𝒞` omits the convex assumption in Theorem 4.1).

## Source correspondence

* Definition 2.9 (`main.tex:541`): `bmq_subregular_domain_swap_witness`.
* Proposition 3.1 (`main.tex:660-661, 681-687`): `bmqError_proj_nonunique_witness`,
  `bmqError_proj_nonunique_isMinOn`, `bmqStatistic_singleton_ne_argmin_bmqError_witness`.
* Proposition 3.7 (`main.tex:835-859`): `bmq_cvar_deviation_argmin_strict_subset_witness`,
  `bmq_cvar_deviation_argmin_ne_witness`.
* Corollary 3.8 & Example 3.1 (`main.tex:870, 883`):
  `portfolio_risk_open_alpha_counterexample`.
* Theorem 4.1 & Example 4.1 (`main.tex:923-940, 986-993`):
  `bmr_qr_inclusion_boundary_counterexample`, `bmr_qr_nonconvex_counterexample`.

## Formalization notes

See `Papers/arxiv_2603_26901/README.md` (`## Formalization Notes`):

1. In Definition 2.9 (`main.tex:541`), the strict positivity domains for `D` and `V` are swapped:
   `l1Const P 1 ≠ 0` yet `bmqDeviation P x (lam • l1Const P 1) = 0` for every `lam > 0`. In the
   proof and statement of Proposition 3.1 (`main.tex:660-661, 681-687`), `{S_x(X)} = argmin_C
   E_x(X - C)` and branch-equality necessity both fail for `x ≠ 0`: for `x = 1` and `X = 0`,
   `C = 1 / 2 ≠ 1 = S_1(0)` also minimizes `E_1(0 - c)`.
2. In Proposition 3.7 (`main.tex:835-859`), it is stated that for any `x ∈ ℝ` and
   `X* ∈ argmin_{X ∈ 𝒳} D_x(X)`, every `α ∈ [ℙ(X* < x + 𝔼[X*]), ℙ(X* ≤ x + 𝔼[X*])]` realizes the
   set equality `argmin_{X ∈ 𝒳} D_x(X) = argmin_{X ∈ 𝒳} D_α(X)`. On the compact convex segment
   `𝒳 = conv{(0, 2), (0, 4)}` in `L¹(Fin 2)` with `x = 3 / 2`, `X* = (0, 3)` minimizes `D_{3/2}`
   and `α = 1 / 2` lies in `[1 / 2, 1]`, yet `argmin_{X ∈ 𝒳} D_{1/2}(X) = {(0, 2)}` is a proper
   subset of `argmin_{X ∈ 𝒳} D_{3/2}(X) = conv{(0, 2), (0, 3)}`.
3. In Corollary 3.8 (`main.tex:870`) and Example 3.1 (`main.tex:883`), it is claimed that for
   every `x ∈ ℝ` there exists an open-interval level `α ∈ (0, 1)` with equal argmin sets
   `argmin_{𝒳_{w, μ}} R_x = argmin_{𝒳_{w, μ}} R_α`. For `μ = 1 > 0`, `x = 2`, and the compact
   convex portfolio slice generated by assets `A₁ = (1, 1)` and `A₂ = (0, 2)` with `w ∈ [0, 1]`
   on `(Fin 2, fin2ProbMeasure)`, `R_2` is constant (`-1`) on `𝒳_{w, μ}` while `R_α` is
   strictly increasing in `w₂` for every `α ∈ (0, 1)`, so `argmin R_2 ≠ argmin R_α`.
4. In Theorem 4.1 (`main.tex:923-940`) and Example 4.1 (`main.tex:986-993`), the unguarded claim
   that a BMR minimizer `f*` solves QR for *any* `α* ∈ [ℙ(Z_{f*} < 0), ℙ(Z_{f*} ≤ 0)]` omits both
   convexity of `𝒞` (needed for minimax duality) and the open-interval condition `α* ∈ (0, 1)`:
   for `d = 1`, `𝒞 = Lin(ℝ¹)`, `X ≡ 0`, `Y = (0, 2)`, and `x = 2`, `f* = const 3` minimizes `E_2`
   with `bmqError P 2 Z_{f*} = 0`, yet `ℙ(Z_{f*} < 0) = ℙ(Z_{f*} ≤ 0) = 1 ∉ (0, 1)` (leaving
   `δ = γ / (1 - α*)` in Example 4.1 with zero denominator and `f* = const 3` non-optimal for
   `E_α` at every `α ∈ (0, 1)`). Without convexity of `𝒞`, on the three-point class
   `𝒞 = {f*, f₁, f₂}` (`Y = 0`, `X(ω) = ω` on `Fin 2`, `f*(0) = 3, f*(1) = -3`, `f₁ ≡ -2`,
   `f₂ ≡ 2`) at `x = 0`, `f*` minimizes `E_0` while failing QR optimality at *every* `α ∈ [0, 1]`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2603_26901

/-! ### Counterexample 1: Non-uniqueness of error projection for `x ≠ 0` -/

section ErrorProjectionCounterexample

private lemma l1PosPartMean_neg_l1Const {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (c : ℝ) :
    l1PosPartMean P ((0 : Lp ℝ 1 P) - l1Const P c) = negPart c := by
  rw [l1PosPartMean_apply]
  have hae : (fun ω ↦ posPart (((0 : Lp ℝ 1 P) - l1Const P c) ω)) =ᵐ[P] fun _ ↦ negPart c := by
    filter_upwards [Lp.coeFn_sub (0 : Lp ℝ 1 P) (l1Const P c), Lp.coeFn_zero ℝ 1 P,
      Lp.coeFn_const 1 P c] with ω hsub h0 hc
    simp only [l1Const_apply] at hsub ⊢
    rw [hsub, Pi.sub_apply, h0, Pi.zero_apply, hc, Function.const_apply, zero_sub, posPart_neg]
  rw [integral_congr_ae hae, integral_const, probReal_univ, one_smul]

private lemma l1NegPartMean_neg_l1Const {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (c : ℝ) :
    l1NegPartMean P ((0 : Lp ℝ 1 P) - l1Const P c) = posPart c := by
  rw [l1NegPartMean_apply]
  have hae : (fun ω ↦ negPart (((0 : Lp ℝ 1 P) - l1Const P c) ω)) =ᵐ[P] fun _ ↦ posPart c := by
    filter_upwards [Lp.coeFn_sub (0 : Lp ℝ 1 P) (l1Const P c), Lp.coeFn_zero ℝ 1 P,
      Lp.coeFn_const 1 P c] with ω hsub h0 hc
    simp only [l1Const_apply] at hsub ⊢
    rw [hsub, Pi.sub_apply, h0, Pi.zero_apply, hc, Function.const_apply, zero_sub, negPart_neg]
  rw [integral_congr_ae hae, integral_const, probReal_univ, one_smul]

/-- Counterexample to the necessity of branch equality and uniqueness of `C = S_x(X)` in the
error projection formula (`main.tex:681-687`): for `X = 0`, `x = 1`, and `C = 1 / 2 ≠ 1 = S_1(0)`,
`E_1(0 - 1 / 2) = 0 = D_1(0)` even though `𝔼[(0 - 1 / 2)₋] - 1₊ = -1 / 2 ≠ 0`. -/
theorem bmqError_proj_nonunique_witness {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] :
    let X : Lp ℝ 1 P := 0
    bmqStatistic P 1 X = 1 ∧
    bmqDeviation P 1 X = 0 ∧
    bmqError P 1 (X - l1Const P (1 / 2)) = bmqDeviation P 1 X ∧
    l1NegPartMean P (X - l1Const P (1 / 2)) - posPart 1 ≠
      l1PosPartMean P (X - l1Const P (1 / 2)) - negPart 1 := by
  dsimp only
  have hstat : bmqStatistic P 1 (0 : Lp ℝ 1 P) = 1 := by
    rw [bmqStatistic_apply, l1Mean_zero, add_zero]
  have hdev : bmqDeviation P 1 (0 : Lp ℝ 1 P) = 0 := by
    rw [bmqDeviation_apply, l1Mean_zero, zero_add, l1PosPartMean_neg_l1Const]
    simp [negPart_apply]
  have hpos : l1PosPartMean P ((0 : Lp ℝ 1 P) - l1Const P (1 / 2)) = 0 := by
    rw [l1PosPartMean_neg_l1Const]
    simp [negPart_apply]
  have hneg : l1NegPartMean P ((0 : Lp ℝ 1 P) - l1Const P (1 / 2)) = 1 / 2 := by
    rw [l1NegPartMean_neg_l1Const]
    simp [posPart_apply]
  refine ⟨hstat, hdev, ?_, ?_⟩
  · rw [bmqError_apply, hpos, hneg, hdev]
    simp [posPart_apply, negPart_apply]
    norm_num
  · rw [hpos, hneg]
    simp [posPart_apply, negPart_apply]
    norm_num

/-- In the setting of `bmqError_proj_nonunique_witness`, `C = 1 / 2` is a genuine global
minimizer of `c ↦ bmqError P 1 (0 - l1Const P c)` on `ℝ`. -/
theorem bmqError_proj_nonunique_isMinOn {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] :
    IsMinOn (fun c : ℝ ↦ bmqError P 1 ((0 : Lp ℝ 1 P) - l1Const P c)) Set.univ (1 / 2) := by
  rw [isMinOn_iff]
  intro c _
  have hhalf : bmqError P 1 ((0 : Lp ℝ 1 P) - l1Const P (1 / 2)) = 0 := by
    have hw := bmqError_proj_nonunique_witness P
    dsimp only at hw
    rw [hw.2.2.1, hw.2.1]
  rw [hhalf, bmqError_apply, l1PosPartMean_neg_l1Const]
  exact le_max_of_le_right (by simp [negPart_apply])

/-- Refutes Proposition 3.1 (`\label{Regularity of BMQ}`, `main.tex:660-661`) for singleton
`{S_x(X)}` under exact `(Q4)` set equality when `x ≠ 0`: for `x = 1` and `X = 0`,
`1 / 2` minimizes `c ↦ E_1(0 - c)` so `{S_1(0)} ≠ argmin_c E_1(0 - c)`. -/
theorem bmqStatistic_singleton_ne_argmin_bmqError_witness {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] :
    ({bmqStatistic P 1 (0 : Lp ℝ 1 P)} : Set ℝ) ≠
      {C : ℝ | IsMinOn (fun c : ℝ ↦ bmqError P 1 ((0 : Lp ℝ 1 P) - l1Const P c))
        Set.univ C} := by
  intro hEq
  have hmem : (1 / 2 : ℝ) ∈
      {C : ℝ | IsMinOn (fun c : ℝ ↦ bmqError P 1 ((0 : Lp ℝ 1 P) - l1Const P c))
        Set.univ C} :=
    bmqError_proj_nonunique_isMinOn P
  rw [← hEq, Set.mem_singleton_iff, (bmqError_proj_nonunique_witness P).1] at hmem
  norm_num at hmem

/-- Refutes the swapped positivity domain in Definition 2.9 (`main.tex:541`):
`l1Const P 1 ≠ 0` (its `L¹` norm is `1`), yet `bmqDeviation P x (lam • l1Const P 1) = 0` for
every `lam > 0`. -/
theorem bmq_subregular_domain_swap_witness {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (x : ℝ) :
    l1Const P 1 ≠ 0 ∧ ∀ lam : ℝ, 0 < lam → bmqDeviation P x (lam • l1Const P 1) = 0 := by
  refine ⟨fun h0 ↦ ?_, fun lam _ ↦ ?_⟩
  · have hnorm := norm_l1Const P 1
    rw [h0, norm_zero, abs_one] at hnorm
    norm_num at hnorm
  · rw [← l1Const_eq_smul_one, bmqDeviation_l1Const]

end ErrorProjectionCounterexample

/-! ### Two-point uniform probability space calculus on `Fin 2` -/

section Fin2Calculus

/-- Uniform probability measure on `Fin 2`. -/
noncomputable def fin2ProbMeasure : Measure (Fin 2) :=
  uniformOn (Set.univ : Set (Fin 2))

/-- Definitional equality for `fin2ProbMeasure`. -/
lemma fin2ProbMeasure_def : fin2ProbMeasure = uniformOn (Set.univ : Set (Fin 2)) := by rfl

/-- Evaluation of `fin2ProbMeasure` on a measurable set. -/
@[simp, grind =] lemma fin2ProbMeasure_apply (s : Set (Fin 2)) :
    fin2ProbMeasure s = uniformOn (Set.univ : Set (Fin 2)) s := by rfl

/-- `fin2ProbMeasure` is a probability measure. -/
noncomputable scoped instance instIsProbabilityMeasureFin2ProbMeasure :
    IsProbabilityMeasure fin2ProbMeasure where
  measure_univ := by
    rw [fin2ProbMeasure_apply]
    exact uniformOn_of_univ (Set.toFinite _) Set.univ_nonempty

lemma fin2ProbMeasure_singleton_real (ω : Fin 2) :
    fin2ProbMeasure.real {ω} = 1 / 2 := by
  rw [Measure.real, fin2ProbMeasure_apply, ← Finset.coe_univ,
    Finset.uniformOn_coe_finset_apply_singleton]
  simp only [Finset.mem_univ, ↓reduceIte, Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat]
  norm_num

/-- Two-point random variable `(a, b)` in `Lp ℝ 1 fin2ProbMeasure`. -/
noncomputable def fin2Lp (a b : ℝ) : Lp ℝ 1 fin2ProbMeasure :=
  MemLp.toLp ![a, b] MemLp.of_discrete

/-- Definitional equality for `fin2Lp`. -/
lemma fin2Lp_def (a b : ℝ) :
    fin2Lp a b = MemLp.toLp ![a, b] MemLp.of_discrete := by rfl

private lemma fin2Lp_ae_eq (a b : ℝ) : (fin2Lp a b : Fin 2 → ℝ) =ᵐ[fin2ProbMeasure] ![a, b] :=
  MemLp.coeFn_toLp MemLp.of_discrete

lemma fin2_ae_eq_iff (f g : Fin 2 → ℝ) :
    f =ᵐ[fin2ProbMeasure] g ↔ ∀ ω : Fin 2, f ω = g ω := by
  refine ⟨fun hae ω ↦ ?_, fun h ↦ ae_of_all _ h⟩
  by_contra hne
  have hsub : ({ω} : Set (Fin 2)) ⊆ {ω' | ¬ f ω' = g ω'} :=
    Set.singleton_subset_iff.mpr hne
  have hpos : (0 : ℝ≥0∞) < fin2ProbMeasure {ω} := by
    have hreal : 0 < (fin2ProbMeasure {ω}).toReal := by
      rw [← Measure.real, fin2ProbMeasure_singleton_real]
      norm_num
    exact (ENNReal.toReal_pos_iff.mp hreal).1
  have hzero : fin2ProbMeasure {ω} = 0 :=
    le_antisymm ((measure_mono hsub).trans (ae_iff.mp hae).le) bot_le
  exact hpos.ne' hzero

/-- Value of `fin2Lp a b` at `0 : Fin 2`. -/
@[simp, grind =] lemma fin2Lp_apply_zero (a b : ℝ) : fin2Lp a b 0 = a := by
  simpa using (fin2_ae_eq_iff _ _).mp (fin2Lp_ae_eq a b) 0

/-- Value of `fin2Lp a b` at `1 : Fin 2`. -/
@[simp, grind =] lemma fin2Lp_apply_one (a b : ℝ) : fin2Lp a b 1 = b := by
  simpa using (fin2_ae_eq_iff _ _).mp (fin2Lp_ae_eq a b) 1

lemma fin2Lp_ext {X Y : Lp ℝ 1 fin2ProbMeasure} (h0 : X 0 = Y 0) (h1 : X 1 = Y 1) : X = Y := by
  rw [Lp.ext_iff, fin2_ae_eq_iff]
  intro ω
  fin_cases ω <;> assumption

lemma l1Const_fin2ProbMeasure (c : ℝ) : l1Const fin2ProbMeasure c = fin2Lp c c := by
  apply fin2Lp_ext <;> simp [l1Const_apply]

lemma fin2Lp_sub_l1Const (a b c : ℝ) :
    fin2Lp a b - l1Const fin2ProbMeasure c = fin2Lp (a - c) (b - c) := by
  apply fin2Lp_ext
  · have h := (fin2_ae_eq_iff _ _).mp (Lp.coeFn_sub (fin2Lp a b) (l1Const fin2ProbMeasure c)) 0
    simp only [Pi.sub_apply, fin2Lp_apply_zero] at h
    rw [h, l1Const_fin2ProbMeasure, fin2Lp_apply_zero, fin2Lp_apply_zero]
  · have h := (fin2_ae_eq_iff _ _).mp (Lp.coeFn_sub (fin2Lp a b) (l1Const fin2ProbMeasure c)) 1
    simp only [Pi.sub_apply, fin2Lp_apply_one] at h
    rw [h, l1Const_fin2ProbMeasure, fin2Lp_apply_one, fin2Lp_apply_one]

lemma fin2Lp_smul_add_smul (s t a₀ b₀ a₁ b₁ : ℝ) :
    s • fin2Lp a₀ b₀ + t • fin2Lp a₁ b₁ = fin2Lp (s * a₀ + t * a₁) (s * b₀ + t * b₁) := by
  apply fin2Lp_ext
  · have hadd := (fin2_ae_eq_iff _ _).mp
      (Lp.coeFn_add (s • fin2Lp a₀ b₀) (t • fin2Lp a₁ b₁)) 0
    have hs := (fin2_ae_eq_iff _ _).mp (Lp.coeFn_smul s (fin2Lp a₀ b₀)) 0
    have ht := (fin2_ae_eq_iff _ _).mp (Lp.coeFn_smul t (fin2Lp a₁ b₁)) 0
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, fin2Lp_apply_zero] at hadd hs ht ⊢
    rw [hadd, hs, ht]
  · have hadd := (fin2_ae_eq_iff _ _).mp
      (Lp.coeFn_add (s • fin2Lp a₀ b₀) (t • fin2Lp a₁ b₁)) 1
    have hs := (fin2_ae_eq_iff _ _).mp (Lp.coeFn_smul s (fin2Lp a₀ b₀)) 1
    have ht := (fin2_ae_eq_iff _ _).mp (Lp.coeFn_smul t (fin2Lp a₁ b₁)) 1
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, fin2Lp_apply_one] at hadd hs ht ⊢
    rw [hadd, hs, ht]

lemma fin2Lp_ne_l1Const_of_ne {a b : ℝ} (hab : a ≠ b) (C : ℝ) :
    fin2Lp a b ≠ l1Const fin2ProbMeasure C := by
  intro hEq
  rw [l1Const_fin2ProbMeasure] at hEq
  have h0 : fin2Lp a b 0 = fin2Lp C C 0 := congrArg (fun Z : Lp ℝ 1 fin2ProbMeasure ↦ Z 0) hEq
  have h1 : fin2Lp a b 1 = fin2Lp C C 1 := congrArg (fun Z : Lp ℝ 1 fin2ProbMeasure ↦ Z 1) hEq
  simp only [fin2Lp_apply_zero, fin2Lp_apply_one] at h0 h1
  exact hab (h0.trans h1.symm)

private lemma integral_fin2 (f : Fin 2 → ℝ) :
    ∫ ω, f ω ∂fin2ProbMeasure = (f 0 + f 1) / 2 := by
  rw [integral_fintype Integrable.of_finite, Fin.sum_univ_two]
  simp only [fin2ProbMeasure_singleton_real, smul_eq_mul]
  ring

lemma l1Mean_fin2Lp (a b : ℝ) : l1Mean fin2ProbMeasure (fin2Lp a b) = (a + b) / 2 := by
  rw [l1Mean_apply, integral_fin2]
  simp

lemma l1PosPartMean_fin2Lp (a b : ℝ) :
    l1PosPartMean fin2ProbMeasure (fin2Lp a b) = (posPart a + posPart b) / 2 := by
  rw [l1PosPartMean_apply, integral_fin2]
  simp

lemma l1NegPartMean_fin2Lp (a b : ℝ) :
    l1NegPartMean fin2ProbMeasure (fin2Lp a b) = (negPart a + negPart b) / 2 := by
  rw [l1NegPartMean_apply, integral_fin2]
  simp

private lemma rockafellarUryasevObj_map_fin2Lp_half (a b t : ℝ) :
    rockafellarUryasevObj (fin2ProbMeasure.map (fin2Lp a b)) (1 / 2) t =
      t + max (a - t) 0 + max (b - t) 0 := by
  rw [rockafellarUryasevObj_apply,
    integral_map (L1.aemeasurable_coeFn _) (Continuous.aestronglyMeasurable (by fun_prop)),
    integral_fin2]
  simp only [fin2Lp_apply_zero, fin2Lp_apply_one]
  ring

lemma cvar_half_fin2Lp_of_le {a b : ℝ} (hab : a ≤ b) :
    cvar fin2ProbMeasure (1 / 2) (fin2Lp a b) = b := by
  let μ := fin2ProbMeasure.map (fin2Lp a b)
  have hprob : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff (L1.aemeasurable_coeFn _)).mpr inferInstance
  have hint : Integrable id μ :=
    (integrable_map_measure aestronglyMeasurable_id (L1.aemeasurable_coeFn _)).mpr
      (L1.integrable_coeFn _)
  have hβ : (1 / 2 : ℝ) ∈ Set.Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  have hleast1 := isLeast_range_rockafellarUryasevObj hint hβ
  have hleast2 : IsLeast (Set.range (rockafellarUryasevObj μ (1 / 2))) b := by
    refine ⟨⟨b, ?_⟩, ?_⟩
    · rw [rockafellarUryasevObj_map_fin2Lp_half]
      simp [max_eq_right (sub_nonpos.mpr hab)]
    · rintro _ ⟨t, rfl⟩
      rw [rockafellarUryasevObj_map_fin2Lp_half]
      have ha0 : 0 ≤ max (a - t) 0 := le_max_right _ _
      have hb1 : b - t ≤ max (b - t) 0 := le_max_left _ _
      linarith
  rw [cvar_apply, l1ExpectedShortfall_apply, rvExpectedShortfall_apply]
  exact hleast1.unique hleast2

lemma quantileDeviation_half_fin2Lp_of_le {a b : ℝ} (hab : a ≤ b) :
    quantileDeviation fin2ProbMeasure (1 / 2) (fin2Lp a b) = (b - a) / 2 := by
  rw [quantileDeviation_apply, cvar_half_fin2Lp_of_le hab, l1Mean_fin2Lp]
  ring

lemma bmqDeviation_fin2Lp (x a b : ℝ) :
    bmqDeviation fin2ProbMeasure x (fin2Lp a b) =
      (posPart (a - ((a + b) / 2 + x)) + posPart (b - ((a + b) / 2 + x))) / 2 - negPart x := by
  rw [bmqDeviation_apply, l1Mean_fin2Lp, fin2Lp_sub_l1Const, l1PosPartMean_fin2Lp]

lemma bmqError_fin2Lp (x a b : ℝ) :
    bmqError fin2ProbMeasure x (fin2Lp a b) =
      max ((negPart a + negPart b) / 2 - posPart x) ((posPart a + posPart b) / 2 - negPart x) := by
  rw [bmqError_apply, l1NegPartMean_fin2Lp, l1PosPartMean_fin2Lp]

end Fin2Calculus

/-! ### Counterexample 2: Strict inclusion vs. equality of `argmin D_x` and `argmin D_α` -/

section ArgminEqualityCounterexample

private lemma fin2_segment_eq_range (Y₀ Y₁ : Lp ℝ 1 fin2ProbMeasure) :
    {Y : Lp ℝ 1 fin2ProbMeasure | ∃ t ∈ Set.Icc (0 : ℝ) 1, Y = (1 - t) • Y₀ + t • Y₁} =
      (fun t : ℝ ↦ (1 - t) • Y₀ + t • Y₁) '' Set.Icc (0 : ℝ) 1 := by
  ext Y
  simp [eq_comm]

/-- Counterexample to Proposition 3.7 (`main.tex:835-859`): on the compact convex segment
`𝒳 = conv{(0, 2), (0, 4)}` in `L¹(Fin 2)` with `x = 3 / 2`, `X* = (0, 3)` minimizes `D_{3/2}` on
`𝒳` and `α = 1 / 2` lies in `[ℙ(X* < x + 𝔼[X*]), ℙ(X* ≤ x + 𝔼[X*])] ∩ (0, 1)`, yet `(0, 2)`
minimizes `D_{1/2}` on `𝒳` whereas `X*` does not (`D_{1/2}(0, 2) = 1 < 3 / 2 = D_{1/2}(X*)`). -/
theorem bmq_cvar_deviation_argmin_strict_subset_witness :
    let P := fin2ProbMeasure
    let Y₀ : Lp ℝ 1 P := fin2Lp 0 2
    let Y₁ : Lp ℝ 1 P := fin2Lp 0 4
    let 𝒳 : Set (Lp ℝ 1 P) :=
      {Y : Lp ℝ 1 P | ∃ t ∈ Set.Icc (0 : ℝ) 1, Y = (1 - t) • Y₀ + t • Y₁}
    let Xstar : Lp ℝ 1 P := (1 / 2 : ℝ) • Y₀ + (1 / 2 : ℝ) • Y₁
    (Convex ℝ 𝒳 ∧ IsCompact 𝒳) ∧
    (Xstar ∈ 𝒳 ∧ IsMinOn (bmqDeviation P (3 / 2)) 𝒳 Xstar) ∧
    ((1 / 2 : ℝ) ∈ Set.Icc (P.real {ω | Xstar ω < 3 / 2 + l1Mean P Xstar})
        (P.real {ω | Xstar ω ≤ 3 / 2 + l1Mean P Xstar}) ∧
      (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1) ∧
    (IsMinOn (quantileDeviation P (1 / 2)) 𝒳 Y₀ ∧
      IsMinOn (bmqDeviation P (3 / 2)) 𝒳 Y₀ ∧
      ¬ IsMinOn (quantileDeviation P (1 / 2)) 𝒳 Xstar) := by
  dsimp only
  set P := fin2ProbMeasure
  set Y₀ : Lp ℝ 1 P := fin2Lp 0 2
  set Y₁ : Lp ℝ 1 P := fin2Lp 0 4
  set 𝒳 : Set (Lp ℝ 1 P) :=
    {Y : Lp ℝ 1 P | ∃ t ∈ Set.Icc (0 : ℝ) 1, Y = (1 - t) • Y₀ + t • Y₁}
  set Xstar : Lp ℝ 1 P := (1 / 2 : ℝ) • Y₀ + (1 / 2 : ℝ) • Y₁
  have hYt : ∀ t : ℝ, (1 - t) • Y₀ + t • Y₁ = fin2Lp 0 (2 + 2 * t) := by
    intro t
    dsimp only [Y₀, Y₁]
    rw [fin2Lp_smul_add_smul]
    congr 1 <;> ring
  have hXstar_eq : Xstar = fin2Lp 0 3 := by
    dsimp only [Xstar]
    rw [show (1 / 2 : ℝ) • Y₀ + (1 / 2 : ℝ) • Y₁ = (1 - (1 / 2 : ℝ)) • Y₀ + (1 / 2 : ℝ) • Y₁ by
      norm_num, hYt]
    congr 1; norm_num
  have hY₀_mem : Y₀ ∈ 𝒳 := ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩
  have hXstar_mem : Xstar ∈ 𝒳 :=
    ⟨1 / 2, ⟨by norm_num, by norm_num⟩, by dsimp only [Xstar]; norm_num⟩
  have hbmq_t : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      bmqDeviation P (3 / 2) ((1 - t) • Y₀ + t • Y₁) = posPart (t - 1 / 2) / 2 := by
    intro t ht
    rw [hYt, bmqDeviation_fin2Lp]
    have h0 : posPart (0 - ((0 + (2 + 2 * t)) / 2 + 3 / 2)) = 0 := by
      simp only [posPart_apply]
      apply max_eq_left
      have h32 : (0 : ℝ) ≤ 3 / 2 := by norm_num
      linarith [ht.1]
    have h1 : posPart (2 + 2 * t - ((0 + (2 + 2 * t)) / 2 + 3 / 2)) = posPart (t - 1 / 2) := by
      congr 1; ring
    have hx : negPart (3 / 2) = 0 := by simp only [negPart_apply]; norm_num
    rw [h0, h1, hx]
    ring
  have hbmq_Xstar : bmqDeviation P (3 / 2) Xstar = 0 := by
    rw [show Xstar = (1 - (1 / 2 : ℝ)) • Y₀ + (1 / 2 : ℝ) • Y₁ by dsimp only [Xstar]; norm_num,
      hbmq_t (1 / 2) ⟨by norm_num, by norm_num⟩]
    simp
  have hbmq_Y₀ : bmqDeviation P (3 / 2) Y₀ = 0 := by
    rw [show Y₀ = (1 - (0 : ℝ)) • Y₀ + (0 : ℝ) • Y₁ by simp,
      hbmq_t 0 ⟨le_rfl, zero_le_one⟩]
    simp [posPart_apply]
  have hq_t : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      quantileDeviation P (1 / 2) ((1 - t) • Y₀ + t • Y₁) = 1 + t := by
    intro t ht
    rw [hYt, quantileDeviation_half_fin2Lp_of_le (by linarith [ht.1])]
    ring
  have hq_Y₀ : quantileDeviation P (1 / 2) Y₀ = 1 := by
    rw [show Y₀ = (1 - (0 : ℝ)) • Y₀ + (0 : ℝ) • Y₁ by simp, hq_t 0 ⟨le_rfl, zero_le_one⟩]
    ring
  have hq_Xstar : quantileDeviation P (1 / 2) Xstar = 3 / 2 := by
    rw [show Xstar = (1 - (1 / 2 : ℝ)) • Y₀ + (1 / 2 : ℝ) • Y₁ by dsimp only [Xstar]; norm_num,
      hq_t (1 / 2) ⟨by norm_num, by norm_num⟩]
    norm_num
  refine ⟨⟨?_, ?_⟩, ⟨hXstar_mem, ?_⟩, ⟨?_, ⟨by norm_num, by norm_num⟩⟩, ⟨?_, ?_, ?_⟩⟩
  · intro X hX Y hY a b ha hb hab
    rcases hX with ⟨t₁, ht₁, rfl⟩
    rcases hY with ⟨t₂, ht₂, rfl⟩
    refine ⟨a * t₁ + b * t₂, ⟨by nlinarith [ht₁.1, ht₂.1], by nlinarith [ht₁.2, ht₂.2]⟩, ?_⟩
    have hcoeff : a * (1 - t₁) + b * (1 - t₂) = 1 - (a * t₁ + b * t₂) := by linarith
    calc a • ((1 - t₁) • Y₀ + t₁ • Y₁) + b • ((1 - t₂) • Y₀ + t₂ • Y₁)
        = (a * (1 - t₁) + b * (1 - t₂)) • Y₀ + (a * t₁ + b * t₂) • Y₁ := by module
      _ = (1 - (a * t₁ + b * t₂)) • Y₀ + (a * t₁ + b * t₂) • Y₁ := by rw [hcoeff]
  · dsimp only [𝒳]
    rw [fin2_segment_eq_range]
    exact isCompact_Icc.image (by fun_prop)
  · rw [isMinOn_iff]
    rintro Y ⟨t, ht, rfl⟩
    rw [hbmq_Xstar, hbmq_t t ht]
    exact div_nonneg (posPart_nonneg _) (by norm_num)
  · have hmean : 3 / 2 + l1Mean P Xstar = 3 := by
      rw [hXstar_eq, l1Mean_fin2Lp]; norm_num
    have hlt_set : {ω : Fin 2 | Xstar ω < 3} = ({0} : Set (Fin 2)) := by
      ext ω
      fin_cases ω <;> simp [hXstar_eq]
    have hle_set : {ω : Fin 2 | Xstar ω ≤ 3} = Set.univ := by
      ext ω
      fin_cases ω <;> simp [hXstar_eq]
    rw [hmean, hlt_set, hle_set, fin2ProbMeasure_singleton_real, probReal_univ]
    exact ⟨le_rfl, by norm_num⟩
  · rw [isMinOn_iff]
    rintro Y ⟨t, ht, rfl⟩
    rw [hq_Y₀, hq_t t ht]
    linarith [ht.1]
  · rw [isMinOn_iff]
    rintro Y ⟨t, ht, rfl⟩
    rw [hbmq_Y₀, hbmq_t t ht]
    exact div_nonneg (posPart_nonneg _) (by norm_num)
  · rw [isMinOn_iff]
    intro hmin
    have hle := hmin Y₀ hY₀_mem
    rw [hq_Xstar, hq_Y₀] at hle
    norm_num at hle

/-- Corollary of `bmq_cvar_deviation_argmin_strict_subset_witness`: the argmin sets of
`bmqDeviation P (3 / 2)` and `quantileDeviation P (1 / 2)` on `𝒳` are distinct. -/
theorem bmq_cvar_deviation_argmin_ne_witness :
    let P := fin2ProbMeasure
    let Y₀ : Lp ℝ 1 P := fin2Lp 0 2
    let Y₁ : Lp ℝ 1 P := fin2Lp 0 4
    let 𝒳 : Set (Lp ℝ 1 P) :=
      {Y : Lp ℝ 1 P | ∃ t ∈ Set.Icc (0 : ℝ) 1, Y = (1 - t) • Y₀ + t • Y₁}
    {Y ∈ 𝒳 | IsMinOn (bmqDeviation P (3 / 2)) 𝒳 Y} ≠
      {Y ∈ 𝒳 | IsMinOn (quantileDeviation P (1 / 2)) 𝒳 Y} := by
  dsimp only
  have hw := bmq_cvar_deviation_argmin_strict_subset_witness
  dsimp only at hw
  intro hEq
  have hmem :
      ((1 / 2 : ℝ) • fin2Lp 0 2 + (1 / 2 : ℝ) • fin2Lp 0 4) ∈
        {Y ∈ {Y : Lp ℝ 1 fin2ProbMeasure |
          ∃ t ∈ Set.Icc (0 : ℝ) 1, Y = (1 - t) • fin2Lp 0 2 + t • fin2Lp 0 4} |
          IsMinOn (bmqDeviation fin2ProbMeasure (3 / 2))
            {Y : Lp ℝ 1 fin2ProbMeasure |
              ∃ t ∈ Set.Icc (0 : ℝ) 1, Y = (1 - t) • fin2Lp 0 2 + t • fin2Lp 0 4} Y} :=
    ⟨hw.2.1.1, hw.2.1.2⟩
  rw [hEq] at hmem
  exact hw.2.2.2.2.2 hmem.2

end ArgminEqualityCounterexample

/-! ### Counterexamples 3 & 4: Boundary `α = 1`, Portfolio `α ∈ (0, 1)`, and Non-Convexity -/

section RegressionAndPortfolioCounterexamples

private lemma expectedShortfall_map_fin2Lp_strict_gt {a b α : ℝ} (hab : a < b)
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    (a + b) / 2 < cvar fin2ProbMeasure α (fin2Lp a b) := by
  let P := fin2ProbMeasure
  let X := fin2Lp a b
  let μ := P.map X
  have hprob : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff (L1.aemeasurable_coeFn _)).mpr inferInstance
  have hint : Integrable id μ :=
    (integrable_map_measure aestronglyMeasurable_id (L1.aemeasurable_coeFn _)).mpr
      (L1.integrable_coeFn _)
  have hcdf_a : cdf μ a = 1 / 2 := by
    rw [Measure.cdf_map P X (L1.aemeasurable_coeFn X) a]
    have hset : (X : Fin 2 → ℝ) ⁻¹' Set.Iic a = ({0} : Set (Fin 2)) := by
      ext ω; fin_cases ω <;> simp [X, not_le.mpr hab]
    rw [hset, fin2ProbMeasure_singleton_real]
  have hcdf_lt_a : ∀ y < a, cdf μ y = 0 := by
    intro y hy
    rw [Measure.cdf_map P X (L1.aemeasurable_coeFn X) y]
    have hset : (X : Fin 2 → ℝ) ⁻¹' Set.Iic y = (∅ : Set (Fin 2)) := by
      ext ω; fin_cases ω <;> simp [X, not_le.mpr hy, not_le.mpr (hy.trans hab)]
    rw [hset, measureReal_empty]
  have hq_val : ∀ u ∈ Set.Ioo (0 : ℝ) 1, μ.quantile u = if u ≤ 1 / 2 then a else b := by
    intro u hu
    split_ifs with hu12
    · apply le_antisymm
      · exact (μ.quantile_le_iff hu.1 hu.2).mpr (hcdf_a ▸ hu12)
      · refine le_of_not_gt fun hlt ↦ ?_
        have h1 : u ≤ cdf μ (μ.quantile u) := by
          have := (μ.quantile_le_iff hu.1 hu.2).mp le_rfl
          exact this
        have hlt_a : cdf μ (μ.quantile u) = 0 := hcdf_lt_a (μ.quantile u) hlt
        rw [hlt_a] at h1
        linarith [hu.1]
    · push Not at hu12
      apply le_antisymm
      · refine (μ.quantile_le_iff hu.1 hu.2).mpr ?_
        rw [Measure.cdf_map P X (L1.aemeasurable_coeFn X) b]
        have hset : (X : Fin 2 → ℝ) ⁻¹' Set.Iic b = Set.univ := by
          ext ω; fin_cases ω <;> simp [X, hab.le]
        rw [hset, probReal_univ]; exact hu.2.le
      · refine le_of_not_gt fun hlt ↦ ?_
        have h1 : u ≤ cdf μ (μ.quantile u) := (μ.quantile_le_iff hu.1 hu.2).mp le_rfl
        have hcdf_lt_b : cdf μ (μ.quantile u) ≤ 1 / 2 := by
          rw [Measure.cdf_map P X (L1.aemeasurable_coeFn X) (μ.quantile u)]
          have hsub : (X : Fin 2 → ℝ) ⁻¹' Set.Iic (μ.quantile u) ⊆ ({0} : Set (Fin 2)) := by
            intro ω hω; fin_cases ω
            · exact Set.mem_singleton 0
            · exfalso
              have hle : b ≤ μ.quantile u := by simpa [X] using hω
              linarith
          calc P.real ((X : Fin 2 → ℝ) ⁻¹' Set.Iic (μ.quantile u))
              ≤ P.real ({0} : Set (Fin 2)) := measureReal_mono hsub
            _ = 1 / 2 := fin2ProbMeasure_singleton_real 0
        linarith
  rw [cvar_apply, l1ExpectedShortfall_apply, rvExpectedShortfall_apply, expectedShortfall_apply]
  rcases le_total α (1 / 2) with hα12 | hα12
  · have hae_split : (Set.Ioo α 1 : Set ℝ) =ᵐ[volume]
        Set.Ioo α (1 / 2) ∪ Set.Ioo (1 / 2) 1 := by
      rw [ae_eq_set]
      refine ⟨measure_mono_null (fun u hu ↦ ?_) (measure_singleton (1 / 2 : ℝ)),
        measure_mono_null (fun u hu ↦ ?_) (measure_singleton (1 / 2 : ℝ))⟩
      · simp only [Set.mem_sdiff, Set.mem_Ioo, Set.mem_union] at hu
        by_contra hne
        have hne' : u ≠ 1 / 2 := fun h ↦ hne (Set.mem_singleton_iff.mpr h)
        rcases lt_trichotomy u (1 / 2) with h1 | h1 | h2
        · exact hu.2 (Or.inl ⟨hu.1.1, h1⟩)
        · exact hne' h1
        · exact hu.2 (Or.inr ⟨h2, hu.1.2⟩)
      · simp only [Set.mem_sdiff, Set.mem_union, Set.mem_Ioo] at hu
        exfalso
        rcases hu.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact hu.2 ⟨h1, h2.trans (by norm_num)⟩
        · exact hu.2 ⟨hα12.trans_lt h1, h2⟩
    have hq_int : IntegrableOn μ.quantile (Set.Ioo (0 : ℝ) 1) :=
      (μ.integrableOn_quantile_iff).mpr hint
    have hint1 : ∫ u in Set.Ioo α (1 / 2), μ.quantile u = (1 / 2 - α) * a := by
      have hcongr : ∫ u in Set.Ioo α (1 / 2), μ.quantile u = ∫ _ in Set.Ioo α (1 / 2), a :=
        setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ by
          rw [hq_val u ⟨hα.1.trans hu.1, hu.2.trans (by norm_num)⟩]
          split_ifs with hle
          · rfl
          · exact absurd hu.2.le hle
      rw [hcongr, setIntegral_const, Measure.real, Real.volume_Ioo,
        ENNReal.toReal_ofReal (sub_nonneg.mpr hα12), smul_eq_mul]
    have hint2 : ∫ u in Set.Ioo (1 / 2) 1, μ.quantile u = (1 / 2) * b := by
      have hcongr : ∫ u in Set.Ioo (1 / 2 : ℝ) 1, μ.quantile u =
          ∫ _ in Set.Ioo (1 / 2 : ℝ) 1, b :=
        setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ by
          rw [hq_val u ⟨lt_trans (by norm_num) hu.1, hu.2⟩]
          split_ifs with hle
          · exact absurd hu.1 (not_lt.mpr hle)
          · rfl
      rw [hcongr, setIntegral_const, Measure.real, Real.volume_Ioo,
        ENNReal.toReal_ofReal (by norm_num), smul_eq_mul]
      ring
    have hsum : ∫ u in Set.Ioo α 1, μ.quantile u = (1 / 2 - α) * a + (1 / 2) * b := by
      have hdisj : Disjoint (Set.Ioo α (1 / 2)) (Set.Ioo (1 / 2) 1) :=
        Set.disjoint_left.mpr fun u hu1 hu2 ↦ not_lt_of_gt hu1.2 hu2.1
      rw [setIntegral_congr_set hae_split,
        setIntegral_union hdisj measurableSet_Ioo
          (hq_int.mono_set (Set.Ioo_subset_Ioo hα.1.le (by norm_num)))
          (hq_int.mono_set (Set.Ioo_subset_Ioo (by norm_num) le_rfl)), hint1, hint2]
    rw [hsum]
    have h1α : 0 < 1 - α := sub_pos.mpr hα.2
    rw [← div_eq_inv_mul, lt_div_iff₀ h1α]
    nlinarith [hα.1]
  · have hcongr : ∫ u in Set.Ioo α 1, μ.quantile u = ∫ _ in Set.Ioo α 1, b :=
      setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ by
        rw [hq_val u ⟨hα.1.trans hu.1, hu.2⟩]
        split_ifs with hle
        · exact absurd (hα12.trans_lt hu.1) (not_lt.mpr hle)
        · rfl
    rw [hcongr, setIntegral_const, Measure.real, Real.volume_Ioo,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hα.2.le), smul_eq_mul,
      inv_mul_cancel_left₀ (sub_ne_zero.mpr (ne_of_gt hα.2))]
    linarith

private lemma fin2ProbMeasure_singleton (ω : Fin 2) :
    fin2ProbMeasure {ω} = (1 / 2 : ℝ≥0∞) := by
  have hr := fin2ProbMeasure_singleton_real ω
  rw [Measure.real] at hr
  have hfin : fin2ProbMeasure {ω} ≠ ⊤ := measure_ne_top _ _
  have h12 : (1 / 2 : ℝ≥0∞) ≠ ⊤ := by norm_num
  rw [← ENNReal.toReal_eq_toReal_iff' hfin h12, hr]
  norm_num

lemma fin2ProbMeasure_map_swap (a b : ℝ) :
    fin2ProbMeasure.map (fin2Lp a b) = fin2ProbMeasure.map (fin2Lp b a) := by
  classical
  ext s hs
  rw [Measure.map_apply_of_aemeasurable (L1.aemeasurable_coeFn _) hs,
    Measure.map_apply_of_aemeasurable (L1.aemeasurable_coeFn _) hs]
  have h1 : fin2ProbMeasure ((fin2Lp a b : Fin 2 → ℝ) ⁻¹' s) =
      if a ∈ s ∧ b ∈ s then 1 else if a ∈ s ∨ b ∈ s then (1 / 2 : ℝ≥0∞) else 0 := by
    by_cases ha : a ∈ s <;> by_cases hb : b ∈ s
    · have hset : (fin2Lp a b : Fin 2 → ℝ) ⁻¹' s = Set.univ := by
        ext ω; fin_cases ω <;> simp [ha, hb]
      simp [ha, hb, hset]
    · have hset : (fin2Lp a b : Fin 2 → ℝ) ⁻¹' s = {0} := by
        ext ω; fin_cases ω <;> simp [ha, hb]
      simp [ha, hb, hset, fin2ProbMeasure_singleton 0]
    · have hset : (fin2Lp a b : Fin 2 → ℝ) ⁻¹' s = {1} := by
        ext ω; fin_cases ω <;> simp [ha, hb]
      simp [ha, hb, hset, fin2ProbMeasure_singleton 1]
    · have hset : (fin2Lp a b : Fin 2 → ℝ) ⁻¹' s = ∅ := by
        ext ω; fin_cases ω <;> simp [ha, hb]
      simp [ha, hb, hset]
  have h2 : fin2ProbMeasure ((fin2Lp b a : Fin 2 → ℝ) ⁻¹' s) =
      if a ∈ s ∧ b ∈ s then 1 else if a ∈ s ∨ b ∈ s then (1 / 2 : ℝ≥0∞) else 0 := by
    by_cases ha : a ∈ s <;> by_cases hb : b ∈ s
    · have hset : (fin2Lp b a : Fin 2 → ℝ) ⁻¹' s = Set.univ := by
        ext ω; fin_cases ω <;> simp [ha, hb]
      simp [ha, hb, hset]
    · have hset : (fin2Lp b a : Fin 2 → ℝ) ⁻¹' s = {1} := by
        ext ω; fin_cases ω <;> simp [ha, hb]
      simp [ha, hb, hset, fin2ProbMeasure_singleton 1]
    · have hset : (fin2Lp b a : Fin 2 → ℝ) ⁻¹' s = {0} := by
        ext ω; fin_cases ω <;> simp [ha, hb]
      simp [ha, hb, hset, fin2ProbMeasure_singleton 0]
    · have hset : (fin2Lp b a : Fin 2 → ℝ) ⁻¹' s = ∅ := by
        ext ω; fin_cases ω <;> simp [ha, hb]
      simp [ha, hb, hset]
  rw [h1, h2]

private lemma cvar_fin2Lp_ge_strict {a b α : ℝ} (hne : a ≠ b) (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    (a + b) / 2 < cvar fin2ProbMeasure α (fin2Lp a b) := by
  rcases lt_or_gt_of_ne hne with hab | hba
  · exact expectedShortfall_map_fin2Lp_strict_gt hab hα
  · have hlt := expectedShortfall_map_fin2Lp_strict_gt hba hα
    rw [cvar_apply, l1ExpectedShortfall_apply, rvExpectedShortfall_apply,
      fin2ProbMeasure_map_swap a b]
    rw [cvar_apply, l1ExpectedShortfall_apply, rvExpectedShortfall_apply] at hlt
    linarith

/-- **Counterexample to Corollary 3.8 & Example 3.1 (`α ∈ (0, 1)` open-interval failure)**
(`main.tex:870, 883`):
With `μ = 1 > 0`, `x = 2`, and the compact convex portfolio slice `𝒳_{w, 1}` on `Fin 2`
generated by assets `A₁ = (1, 1)` and `A₂ = (0, 2)` (with `w ∈ [0, 1]`), every portfolio
in `𝒳_{w, 1}` satisfies `𝔼[-X] = 1` and `bmqRisk P 2 ≡ -1`, so `argmin_{𝒳_{w, 1}} R_2 = 𝒳_{w, 1}`;
however for *every* `α ∈ (0, 1)`, `quantileRisk P α` strictly achieves its minimum only at `-A₁`,
failing `argmin_{𝒳_{w, 1}} R_2 = argmin_{𝒳_{w, 1}} R_α`. -/
theorem portfolio_risk_open_alpha_counterexample :
    let P := fin2ProbMeasure
    let assets : Fin 2 → Lp ℝ 1 P := ![fin2Lp 1 1, fin2Lp 0 2]
    let 𝒳 : Set (Lp ℝ 1 P) :=
      {X : Lp ℝ 1 P | ∃ t ∈ Set.Icc (0 : ℝ) 1, X = (1 - t) • (-assets 0) + t • (-assets 1)}
    let 𝒳w := portfolioSlice P 𝒳 assets 1
    (Convex ℝ 𝒳 ∧ IsCompact 𝒳 ∧ 𝒳w = 𝒳) ∧
    (∀ X ∈ 𝒳w, IsMinOn (bmqRisk P 2) 𝒳w X) ∧
    (∀ α ∈ Set.Ioo (0 : ℝ) 1, ¬ IsMinOn (quantileRisk P α) 𝒳w (-assets 1)) := by
  dsimp only
  set P := fin2ProbMeasure
  set assets : Fin 2 → Lp ℝ 1 P := ![fin2Lp 1 1, fin2Lp 0 2]
  set 𝒳 : Set (Lp ℝ 1 P) :=
    {X : Lp ℝ 1 P | ∃ t ∈ Set.Icc (0 : ℝ) 1, X = (1 - t) • (-assets 0) + t • (-assets 1)}
  set 𝒳w := portfolioSlice P 𝒳 assets 1
  have hneg0 : -assets 0 = fin2Lp (-1) (-1) := by
    apply fin2Lp_ext
    · have h := (fin2_ae_eq_iff _ _).mp (Lp.coeFn_neg (assets 0)) 0
      simpa [assets] using h
    · have h := (fin2_ae_eq_iff _ _).mp (Lp.coeFn_neg (assets 0)) 1
      simpa [assets] using h
  have hneg1 : -assets 1 = fin2Lp 0 (-2) := by
    apply fin2Lp_ext
    · have h := (fin2_ae_eq_iff _ _).mp (Lp.coeFn_neg (assets 1)) 0
      simpa [assets] using h
    · have h := (fin2_ae_eq_iff _ _).mp (Lp.coeFn_neg (assets 1)) 1
      simpa [assets] using h
  have hXt : ∀ t : ℝ, (1 - t) • (-assets 0) + t • (-assets 1) = fin2Lp (-(1 - t)) (-(1 + t)) := by
    intro t; rw [hneg0, hneg1, fin2Lp_smul_add_smul]; congr 1 <;> ring
  have hslice_eq : 𝒳w = 𝒳 := by
    refine Set.Subset.antisymm (fun X hX ↦ ((mem_portfolioSlice_iff P).mp hX).1.1) fun X hX ↦ ?_
    rcases hX with ⟨t, ht, rfl⟩
    refine (mem_portfolioSlice_iff P).mpr ⟨⟨⟨t, ht, rfl⟩, ?_⟩, ![1 - t, t], ?_, ?_⟩
    · rw [hXt, l1Mean_fin2Lp]; ring
    · simp [Fin.sum_univ_two]
    · simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, neg_add_rev,
        smul_neg, ← neg_smul]; abel
  have hconv : Convex ℝ 𝒳 := by
    intro X hX Y hY a b ha hb hab
    rcases hX with ⟨t₁, ht₁, rfl⟩; rcases hY with ⟨t₂, ht₂, rfl⟩
    refine ⟨a * t₁ + b * t₂, ⟨by nlinarith [ht₁.1, ht₂.1], by nlinarith [ht₁.2, ht₂.2]⟩, ?_⟩
    have hcoeff : a * (1 - t₁) + b * (1 - t₂) = 1 - (a * t₁ + b * t₂) := by linarith
    calc a • ((1 - t₁) • (-assets 0) + t₁ • (-assets 1)) +
          b • ((1 - t₂) • (-assets 0) + t₂ • (-assets 1))
        = (a * (1 - t₁) + b * (1 - t₂)) • (-assets 0) + (a * t₁ + b * t₂) • (-assets 1) := by
          module
      _ = (1 - (a * t₁ + b * t₂)) • (-assets 0) + (a * t₁ + b * t₂) • (-assets 1) := by rw [hcoeff]
  have hcomp : IsCompact 𝒳 := by
    have himg : 𝒳 = (fun t : ℝ ↦ (1 - t) • (-assets 0) + t • (-assets 1)) '' Set.Icc 0 1 := by
      ext X; simp [𝒳, eq_comm]
    rw [himg]; exact isCompact_Icc.image (by fun_prop)
  have hR2_const : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      bmqRisk P 2 ((1 - t) • (-assets 0) + t • (-assets 1)) = -1 := by
    intro t ht
    rw [hXt, bmqRisk_apply, l1Mean_fin2Lp, bmqDeviation_fin2Lp]
    have hmean : (-(1 - t) + -(1 + t)) / 2 = -1 := by ring
    have h0 : posPart (-(1 - t) - (-1 + 2)) = 0 := by
      rw [posPart_apply]; exact max_eq_left (by linarith [ht.2])
    have h1 : posPart (-(1 + t) - (-1 + 2)) = 0 := by
      rw [posPart_apply]; exact max_eq_left (by linarith [ht.1])
    have hx : negPart 2 = 0 := by rw [negPart_apply]; norm_num
    rw [hmean, h0, h1, hx]; ring
  refine ⟨⟨hconv, hcomp, hslice_eq⟩, ?_, ?_⟩
  · intro X hX
    rw [hslice_eq] at hX ⊢
    rcases hX with ⟨t, ht, rfl⟩
    rw [isMinOn_iff]; rintro Y ⟨s, hs, rfl⟩
    rw [hR2_const t ht, hR2_const s hs]
  · intro α hα hmin
    rw [isMinOn_iff] at hmin
    have hmem0 : -assets 0 ∈ 𝒳w := by
      rw [hslice_eq]; exact ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩
    have hle := hmin (-assets 0) hmem0
    have hr0 : quantileRisk P α (-assets 0) = -1 := by
      have hc : -assets 0 = l1Const P (-1) := by rw [hneg0, l1Const_fin2ProbMeasure]
      rw [hc, quantileRisk_apply, cvar_apply, l1Const_eq_smul_one P (-1), l1Const_apply]
      exact (isCoherentRiskMeasure_l1ExpectedShortfall (P := P) hα).map_smul_unit (-1)
    have hr1 : (-1 : ℝ) < quantileRisk P α (-assets 1) := by
      rw [quantileRisk_apply, hneg1]
      simpa using cvar_fin2Lp_ge_strict (a := 0) (b := -2) (by norm_num) hα
    linarith

lemma regResidual_fin2_const {d : ℕ} (Xvec : Fin 2 → (Fin d → ℝ)) (y₀ y₁ c : ℝ) :
    let P := fin2ProbMeasure
    let Y : Lp ℝ 1 P := fin2Lp y₀ y₁
    let f : (Fin d → ℝ) → ℝ := fun _ ↦ c
    let hf : MemLp (fun ω ↦ f (Xvec ω)) 1 P := memLp_const c
    regResidual P Y Xvec f hf = fin2Lp (y₀ - c) (y₁ - c) := by
  intro P Y f hf
  apply fin2Lp_ext
  · have h := (fin2_ae_eq_iff _ _).mp (regResidual_coeFn P Y Xvec f hf) 0
    simp only [Y, f] at h ⊢
    rw [h, fin2Lp_apply_zero, fin2Lp_apply_zero]
  · have h := (fin2_ae_eq_iff _ _).mp (regResidual_coeFn P Y Xvec f hf) 1
    simp only [Y, f] at h ⊢
    rw [h, fin2Lp_apply_one, fin2Lp_apply_one]

/-- **Counterexample to Theorem 4.1 & Example 4.1 (`α* = 1` boundary atom and undefined price)**
(`main.tex:923-940, 986-993`):
For `d = 1`, `𝒞 = linClass 1`, `X ≡ 0`, `Y = (0, 2)` on `(Fin 2, fin2ProbMeasure)`, and `x = 2`:
`f*(u) = 3` is BMR-optimal at `x = 2` (with `bmqError P 2 Z_{f*} = 0`), yet
`ℙ(Z_{f*} < 0) = ℙ(Z_{f*} ≤ 0) = 1 ∉ (0, 1)`, so neither the normalized Koenker–Bassett error
`E_{α*}` nor the newsvendor selling price `δ = γ / (1 - α*)` is valid at `α* = 1`, and moreover
`f* = 3` is not QR-optimal at any `α ∈ (0, 1)` (`E_α(Z_{f*}) = 2 > 1 = E_α(Z_{const 2})`). -/
theorem bmr_qr_inclusion_boundary_counterexample :
    let P := fin2ProbMeasure
    let Xvec : Fin 2 → (Fin 1 → ℝ) := fun _ _ ↦ 0
    let Y : Lp ℝ 1 P := fin2Lp 0 2
    let fStar : (Fin 1 → ℝ) → ℝ := fun _ ↦ 3
    isBMROptimal P Y Xvec (linClass 1) 2 fStar ∧
    P.real {ω | (regResidual P Y Xvec fStar (memLp_const 3)) ω < 0} = 1 ∧
    P.real {ω | (regResidual P Y Xvec fStar (memLp_const 3)) ω ≤ 0} = 1 ∧
    (∀ α ∈ Set.Ioo (0 : ℝ) 1, ¬ isQROptimal P Y Xvec (linClass 1) α fStar) := by
  dsimp only
  set P := fin2ProbMeasure
  set Xvec : Fin 2 → (Fin 1 → ℝ) := fun _ _ ↦ 0
  set Y : Lp ℝ 1 P := fin2Lp 0 2
  set fStar : (Fin 1 → ℝ) → ℝ := fun _ ↦ 3
  have hfStar_mem : fStar ∈ linClass 1 :=
    mem_linClass_iff.mpr ⟨3, 0, funext fun _ ↦ by simp [fStar, affineFn_apply]⟩
  have hres3 : regResidual P Y Xvec fStar (memLp_const 3) = fin2Lp (-3) (-1) := by
    have h := regResidual_fin2_const Xvec 0 2 3
    convert h using 2 <;> norm_num
  have hbmr : isBMROptimal P Y Xvec (linClass 1) 2 fStar := by
    refine (isBMROptimal_iff P Y Xvec (linClass 1) 2 fStar).mpr
      ⟨hfStar_mem, memLp_const 3, fun f _ hf ↦ ?_⟩
    have h0 : bmqError P 2 (regResidual P Y Xvec fStar (memLp_const 3)) = 0 := by
      rw [hres3, bmqError_fin2Lp]
      simp [posPart_apply, negPart_apply]
      norm_num
    rw [h0]
    exact bmqError_nonneg P 2 _
  have hlt1 : P.real {ω | (regResidual P Y Xvec fStar (memLp_const 3)) ω < 0} = 1 := by
    have hset : {ω : Fin 2 | (regResidual P Y Xvec fStar (memLp_const 3)) ω < 0} = Set.univ := by
      ext ω; fin_cases ω <;> simp [hres3]
    rw [hset, probReal_univ]
  have hle1 : P.real {ω | (regResidual P Y Xvec fStar (memLp_const 3)) ω ≤ 0} = 1 := by
    have hset : {ω : Fin 2 | (regResidual P Y Xvec fStar (memLp_const 3)) ω ≤ 0} = Set.univ := by
      ext ω; fin_cases ω <;> simp [hres3]
    rw [hset, probReal_univ]
  refine ⟨hbmr, hlt1, hle1, fun α hα hqr ↦ ?_⟩
  let g : (Fin 1 → ℝ) → ℝ := fun _ ↦ 2
  have hg_mem : g ∈ linClass 1 :=
    mem_linClass_iff.mpr ⟨2, 0, funext fun _ ↦ by simp [g, affineFn_apply]⟩
  have hle := ((isQROptimal_iff P Y Xvec (linClass 1) α fStar).mp hqr).2.choose_spec
    g hg_mem (memLp_const 2)
  have hres2 : regResidual P Y Xvec g (memLp_const 2) = fin2Lp (-2) 0 := by
    have h := regResidual_fin2_const Xvec 0 2 2
    convert h using 2 <;> norm_num
  have hq3 : quantileError P α (fin2Lp (-3) (-1)) = 2 := by
    rw [quantileError_apply, l1PosPartMean_fin2Lp, l1NegPartMean_fin2Lp]
    simp [posPart_apply, negPart_apply]
    norm_num
  have hq2 : quantileError P α (fin2Lp (-2) 0) = 1 := by
    rw [quantileError_apply, l1PosPartMean_fin2Lp, l1NegPartMean_fin2Lp]
    simp [posPart_apply, negPart_apply]
  rw [hres3, hres2, hq3, hq2] at hle
  norm_num at hle

/-- **Counterexample to Theorem 4.1 without convexity of `𝒞`** (`main.tex:923-940`):
Theorem 4.1 omits convexity of the hypothesis class `𝒞`. On `Ω = Fin 2` with `Y = 0` and
`X(ω) = (ω : ℝ)`, over the three-point class `𝒞 = {f*, f₁, f₂}` where `f*(0) = 3, f*(1) = -3`,
`f₁ ≡ -2`, and `f₂ ≡ 2`:
`f*` uniquely minimizes `E_0(Z_f)` (`E_0(Z_{f*}) = 3 / 2 < 2 = E_0(Z_{f₁}) = E_0(Z_{f₂})`),
yet for *every* `α ∈ [0, 1]` either `f₁` (`α ≤ 1 / 2`) or `f₂` (`1 / 2 ≤ α`) achieves a strictly
smaller unnormalized pinball loss `α 𝔼[Z₊] + (1 - α) 𝔼[Z₋] ≤ 1 < 3 / 2`, so no `α ∈ [0, 1]`
makes `f*` QR-optimal on `𝒞`. -/
theorem bmr_qr_nonconvex_counterexample :
    let P := fin2ProbMeasure
    let Xvec : Fin 2 → (Fin 1 → ℝ) := fun ω _ ↦ if ω = 0 then 0 else 1
    let Y : Lp ℝ 1 P := 0
    let fStar : (Fin 1 → ℝ) → ℝ := fun u ↦ if u 0 = 0 then 3 else -3
    let f₁ : (Fin 1 → ℝ) → ℝ := fun _ ↦ -2
    let f₂ : (Fin 1 → ℝ) → ℝ := fun _ ↦ 2
    let 𝒞 : Set ((Fin 1 → ℝ) → ℝ) := {fStar, f₁, f₂}
    ¬ Convex ℝ 𝒞 ∧
    isBMROptimal P Y Xvec 𝒞 0 fStar ∧
    ∀ α ∈ Set.Icc (0 : ℝ) 1,
      ∃ f ∈ 𝒞, ∃ hf : MemLp (fun ω ↦ f (Xvec ω)) 1 P,
        α * l1PosPartMean P (regResidual P Y Xvec f hf) +
            (1 - α) * l1NegPartMean P (regResidual P Y Xvec f hf) <
          α * l1PosPartMean P (regResidual P Y Xvec fStar (MemLp.of_discrete (μ := P))) +
            (1 - α) * l1NegPartMean P
              (regResidual P Y Xvec fStar (MemLp.of_discrete (μ := P))) := by
  dsimp only
  set P := fin2ProbMeasure
  set Xvec : Fin 2 → (Fin 1 → ℝ) := fun ω _ ↦ if ω = 0 then 0 else 1
  set Y : Lp ℝ 1 P := 0
  set fStar : (Fin 1 → ℝ) → ℝ := fun u ↦ if u 0 = 0 then 3 else -3
  set f₁ : (Fin 1 → ℝ) → ℝ := fun _ ↦ -2
  set f₂ : (Fin 1 → ℝ) → ℝ := fun _ ↦ 2
  set 𝒞 : Set ((Fin 1 → ℝ) → ℝ) := {fStar, f₁, f₂}
  have hfStar_memLp : MemLp (fun ω ↦ fStar (Xvec ω)) 1 P := MemLp.of_discrete (μ := P)
  have hY0 : (0 : Lp ℝ 1 P) = fin2Lp 0 0 := by
    rw [← l1Const_fin2ProbMeasure 0]; apply fin2Lp_ext <;> simp [l1Const_apply]
  have hres_star : regResidual P Y Xvec fStar hfStar_memLp = fin2Lp (-3) 3 := by
    apply fin2Lp_ext
    · have h := (fin2_ae_eq_iff _ _).mp (regResidual_coeFn P Y Xvec fStar hfStar_memLp) 0
      have hY := (fin2_ae_eq_iff _ _).mp (Lp.coeFn_zero ℝ 1 P) 0
      simp only [Y, fStar, Xvec, hY, Pi.zero_apply, ↓reduceIte, zero_sub] at h ⊢
      simpa using h
    · have h := (fin2_ae_eq_iff _ _).mp (regResidual_coeFn P Y Xvec fStar hfStar_memLp) 1
      have hY := (fin2_ae_eq_iff _ _).mp (Lp.coeFn_zero ℝ 1 P) 1
      simp only [Y, fStar, Xvec, hY, Pi.zero_apply] at h ⊢
      have h01 : (1 : Fin 2) ≠ 0 := by decide
      simp [h01] at h ⊢
      linarith
  have hres_1 : regResidual P Y Xvec f₁ (memLp_const (-2)) = fin2Lp 2 2 := by
    have h := regResidual_fin2_const Xvec 0 0 (-2)
    have hsub : regResidual P Y Xvec f₁ (memLp_const (-2)) = fin2Lp (0 - (-2)) (0 - (-2)) := by
      convert h using 2
    rw [hsub]; congr 1 <;> norm_num
  have hres_2 : regResidual P Y Xvec f₂ (memLp_const 2) = fin2Lp (-2) (-2) := by
    have h := regResidual_fin2_const Xvec 0 0 2
    have hsub : regResidual P Y Xvec f₂ (memLp_const 2) = fin2Lp (0 - 2) (0 - 2) := by
      convert h using 2
    rw [hsub]; congr 1 <;> norm_num
  have hnot_conv : ¬ Convex ℝ 𝒞 := by
    intro hconv
    have hmid : ((1 / 2 : ℝ) • f₁ + (1 / 2 : ℝ) • f₂) ∈ 𝒞 :=
      hconv (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) (by norm_num) (by norm_num) (by norm_num)
    rcases hmid with hEq | hEq | hEq
    · have hv := congrArg (fun g : (Fin 1 → ℝ) → ℝ ↦ g (fun _ ↦ 0)) hEq
      simp [fStar] at hv; norm_num at hv
    · have hv := congrArg (fun g : (Fin 1 → ℝ) → ℝ ↦ g (fun _ ↦ 0)) hEq
      simp [f₁, f₂] at hv
    · have hv := congrArg (fun g : (Fin 1 → ℝ) → ℝ ↦ g (fun _ ↦ 0)) hEq
      simp [f₁, f₂] at hv
  have herr_star : bmqError P 0 (regResidual P Y Xvec fStar hfStar_memLp) = 3 / 2 := by
    rw [hres_star, bmqError_fin2Lp]; simp [posPart_apply, negPart_apply]
  have herr_1 : bmqError P 0 (regResidual P Y Xvec f₁ (memLp_const (-2))) = 2 := by
    rw [hres_1, bmqError_fin2Lp]; simp [posPart_apply, negPart_apply]
  have herr_2 : bmqError P 0 (regResidual P Y Xvec f₂ (memLp_const 2)) = 2 := by
    rw [hres_2, bmqError_fin2Lp]; simp [posPart_apply, negPart_apply]
  have hbmr : isBMROptimal P Y Xvec 𝒞 0 fStar := by
    refine (isBMROptimal_iff P Y Xvec 𝒞 0 fStar).mpr
      ⟨Or.inl rfl, hfStar_memLp, fun f hfMem hf ↦ ?_⟩
    rcases hfMem with rfl | rfl | rfl
    · exact le_rfl
    · rw [herr_star, herr_1]; norm_num
    · rw [herr_star, herr_2]; norm_num
  refine ⟨hnot_conv, hbmr, fun α hα ↦ ?_⟩
  have hL_star : α * l1PosPartMean P (regResidual P Y Xvec fStar hfStar_memLp) +
      (1 - α) * l1NegPartMean P (regResidual P Y Xvec fStar hfStar_memLp) = 3 / 2 := by
    rw [hres_star, l1PosPartMean_fin2Lp, l1NegPartMean_fin2Lp]
    simp only [posPart_apply, negPart_apply]
    norm_num; ring
  rcases le_total α (1 / 2) with hle | hge
  · refine ⟨f₁, Or.inr (Or.inl rfl), memLp_const (-2), ?_⟩
    rw [hres_1, l1PosPartMean_fin2Lp, l1NegPartMean_fin2Lp, hL_star]
    simp only [posPart_apply, negPart_apply]; norm_num; linarith
  · refine ⟨f₂, Or.inr (Or.inr rfl), memLp_const 2, ?_⟩
    rw [hres_2, l1PosPartMean_fin2Lp, l1NegPartMean_fin2Lp, hL_star]
    simp only [posPart_apply, negPart_apply]; norm_num; linarith

end RegressionAndPortfolioCounterexamples

end Papers.arxiv_2603_26901
