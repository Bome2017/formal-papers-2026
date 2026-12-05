module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziyue Chen, David Šiška, Lukasz Szpruch,
   "Global linear convergence of entropy-regularized softmax policy gradient beyond tabular
   MDPs", arXiv:2605.24939 (v1), https://arxiv.org/abs/2605.24939v1. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Analytic.ZeroSet
public import PaperLib.Analysis.Polynomial.Bernstein
public import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan
public import Papers.arxiv_2605_24939.ConvergenceAffine
public import Papers.arxiv_2605_24939.ConvergenceSimplex

import Mathlib.MeasureTheory.VectorMeasure.Integral
import Mathlib.MeasureTheory.VectorMeasure.Operations
import Mathlib.MeasureTheory.VectorMeasure.Variation.Basic

/-!
# Bernstein Polynomial Features, Linear MDPs, and Affine Discount Compatibility

Formalization of:
1. Bernstein polynomial simplex features (`ex:Bernstein_Poly_MDP`, `L469–508`) satisfying
   `AspSimplexMaxSet`.
2. Linear MDPs (`L291–297`) with linearly independent feature coordinates satisfying
   `QRealizability`.
3. Positive-discount incompatibility between full-class `QRealizability` and `AspAffineMaxSet`.

## Main declarations

- `Papers.arxiv_2605_24939.bernsteinTildeH`, `Papers.arxiv_2605_24939.bernsteinNormH`,
  `Papers.arxiv_2605_24939.bernsteinMDPFeatures`,
  `Papers.arxiv_2605_24939.exists_min_max_bernsteinTildeH`,
  `Papers.arxiv_2605_24939.aspSimplexMaxSet_bernsteinMDPFeatures`,
  `Papers.arxiv_2605_24939.exists_bernsteinMDPFeatures_aspSimplexMaxSet`: Bernstein polynomial
  feature map and verification of `AspSimplexMaxSet` (`ex:Bernstein_Poly_MDP`).
- `Papers.arxiv_2605_24939.IsLinearMDP`,
  `Papers.arxiv_2605_24939.linearIndependent_featureCoords_iff`,
  `Papers.arxiv_2605_24939.qRealizability_of_isLinearMDP`: linear MDP decomposition and
  derivation of `QRealizability` under coordinate linear independence.
- `Papers.arxiv_2605_24939.not_qRealizability_and_aspAffineMaxSet_of_pos_gamma`: structural
  obstruction showing `QRealizability` and `AspAffineMaxSet` cannot hold jointly when `γ > 0`.

## Source correspondence & errata

Corresponds to `log_lin_conv_arxiv.tex` (`arXiv:2605.24939v1`):
- Linear MDPs (`L291–297`): `IsLinearMDP`, `qRealizability_of_isLinearMDP`. Note that `L291–297`
  asserts uniqueness in `QRealizability` without requiring linear independence of feature
  coordinates (see `ErrataCounterexamples.lean` for the literal counterexample).
- `ex:Bernstein_Poly_MDP` (`L469–508`): `bernsteinMDPFeatures`, `exists_min_max_bernsteinTildeH`,
  `aspSimplexMaxSet_bernsteinMDPFeatures`, `exists_bernsteinMDPFeatures_aspSimplexMaxSet`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory Filter Topology Set
open scoped ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2605_24939

/-! ### Bernstein Polynomial Simplex Features (`ex:Bernstein_Poly_MDP`) -/

section BernsteinFeatures

/-- Linear-in-action scalar projection `q(s) + uᵀ a` used to construct Bernstein features
(`L472`). -/
def bernsteinTildeH {d₁ d₂ : ℕ} (q : (Fin d₁ → ℝ) → ℝ) (u : Fin d₂ → ℝ)
    (sa : (Fin d₁ → ℝ) × (Fin d₂ → ℝ)) : ℝ :=
  q sa.1 + ∑ r : Fin d₂, u r * sa.2 r

theorem bernsteinTildeH_def {d₁ d₂ : ℕ} (q : (Fin d₁ → ℝ) → ℝ) (u : Fin d₂ → ℝ)
    (sa : (Fin d₁ → ℝ) × (Fin d₂ → ℝ)) :
    bernsteinTildeH q u sa = q sa.1 + ∑ r : Fin d₂, u r * sa.2 r := by rfl

@[simp]
theorem bernsteinTildeH_apply {d₁ d₂ : ℕ} (q : (Fin d₁ → ℝ) → ℝ) (u : Fin d₂ → ℝ)
    (s : Fin d₁ → ℝ) (a : Fin d₂ → ℝ) :
    bernsteinTildeH q u (s, a) = q s + ∑ r : Fin d₂, u r * a r := by rfl

private lemma continuous_sum_fin_bm {X ι : Type*} [TopologicalSpace X] [Fintype ι]
    (f : ι → X → ℝ) (hf : ∀ i, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i : ι, f i x) := by
  classical
  have hsum : ∀ s : Finset ι, Continuous (fun x ↦ ∑ i ∈ s, f i x) := fun s ↦ by
    induction s using Finset.induction with
    | empty => simp only [Finset.sum_empty]; exact continuous_const
    | @insert a s ha ih =>
      have hfun : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x :=
        funext fun x ↦ Finset.sum_insert ha
      rw [hfun]
      exact (hf a).add ih
  exact hsum Finset.univ

private lemma continuousOn_bernsteinTildeH {d₁ d₂ : ℕ} {S : Set (Fin d₁ → ℝ)}
    {A : Set (Fin d₂ → ℝ)} {q : (Fin d₁ → ℝ) → ℝ} (hq : ContinuousOn q S) (u : Fin d₂ → ℝ) :
    ContinuousOn (bernsteinTildeH q u) (S ×ˢ A) := by
  have h1 : ContinuousOn (fun sa : (Fin d₁ → ℝ) × (Fin d₂ → ℝ) ↦ q sa.1) (S ×ˢ A) :=
    hq.comp continuousOn_fst (fun _ h ↦ h.1)
  have h2 : Continuous (fun sa : (Fin d₁ → ℝ) × (Fin d₂ → ℝ) ↦ ∑ r : Fin d₂, u r * sa.2 r) :=
    continuous_sum_fin_bm (fun r (sa : (Fin d₁ → ℝ) × (Fin d₂ → ℝ)) ↦ u r * sa.2 r) fun r ↦
      continuous_const.mul ((continuous_apply r).comp continuous_snd)
  rw [show bernsteinTildeH q u = (fun sa ↦ q sa.1) + (fun sa ↦ ∑ r : Fin d₂, u r * sa.2 r) from
    funext (bernsteinTildeH_def q u)]
  exact h1.add h2.continuousOn

/-- On nonempty compact `S × A` where `A` has nonempty interior and `u ≠ 0`, `bernsteinTildeH`
attains strictly distinct global minimum and maximum `m_h < M_h` (`L474–480`). -/
theorem exists_min_max_bernsteinTildeH {d₁ d₂ : ℕ}
    {S : Set (Fin d₁ → ℝ)} {A : Set (Fin d₂ → ℝ)}
    (hS : IsCompact S) (hS_ne : S.Nonempty) (hA : IsCompact A)
    (hA_int : ∃ a₀ ∈ A, ∃ r > 0, Metric.ball a₀ r ⊆ A)
    {q : (Fin d₁ → ℝ) → ℝ} (hq : ContinuousOn q S) {u : Fin d₂ → ℝ} (hu : u ≠ 0) :
    ∃ m_h M_h : ℝ, m_h < M_h ∧
      ∀ s ∈ S, ∀ a ∈ A,
        m_h ≤ bernsteinTildeH q u (s, a) ∧ bernsteinTildeH q u (s, a) ≤ M_h := by
  obtain ⟨a₀, ha₀, r, hr, hball⟩ := hA_int
  have hSA_comp : IsCompact (S ×ˢ A) := hS.prod hA
  have hSA_ne : (S ×ˢ A).Nonempty := hS_ne.prod ⟨a₀, ha₀⟩
  have hcont : ContinuousOn (bernsteinTildeH q u) (S ×ˢ A) := continuousOn_bernsteinTildeH hq u
  obtain ⟨sa_min, _, hsa_min⟩ := hSA_comp.exists_isMinOn hSA_ne hcont
  obtain ⟨sa_max, _, hsa_max⟩ := hSA_comp.exists_isMaxOn hSA_ne hcont
  let m_h : ℝ := bernsteinTildeH q u sa_min
  let M_h : ℝ := bernsteinTildeH q u sa_max
  have hbounds : ∀ s ∈ S, ∀ a ∈ A,
      m_h ≤ bernsteinTildeH q u (s, a) ∧ bernsteinTildeH q u (s, a) ≤ M_h := fun s hs a ha ↦
    ⟨hsa_min (Set.mk_mem_prod hs ha), hsa_max (Set.mk_mem_prod hs ha)⟩
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  let c : ℝ := r / (2 * ‖u‖)
  have hc_pos : 0 < c := by positivity
  let aPlus : Fin d₂ → ℝ := a₀ + c • u
  let aMinus : Fin d₂ → ℝ := a₀ - c • u
  have haPlus : aPlus ∈ A := hball (by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg hc_pos.le]
    have hcalc : c * ‖u‖ = r / 2 := by dsimp only [c]; field_simp [hu_pos.ne']
    rw [hcalc]
    linarith)
  have haMinus : aMinus ∈ A := hball (by
    rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
      Real.norm_of_nonneg hc_pos.le]
    have hcalc : c * ‖u‖ = r / 2 := by dsimp only [c]; field_simp [hu_pos.ne']
    rw [hcalc]
    linarith)
  obtain ⟨s₀, hs₀⟩ := hS_ne
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hu
  have hsum_pos : 0 < ∑ j : Fin d₂, u j ^ 2 := by
    have hj_pos : 0 < u j₀ ^ 2 := sq_pos_of_ne_zero hj₀
    exact hj_pos.trans_le (Finset.single_le_sum (fun j _ ↦ sq_nonneg (u j)) (Finset.mem_univ j₀))
  have hdiff : bernsteinTildeH q u (s₀, aPlus) - bernsteinTildeH q u (s₀, aMinus) =
      2 * c * ∑ j : Fin d₂, u j ^ 2 := by
    simp only [bernsteinTildeH_apply, aPlus, aMinus, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul]
    rw [← sub_add_sub_comm, sub_self, zero_add, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hlt : bernsteinTildeH q u (s₀, aMinus) < bernsteinTildeH q u (s₀, aPlus) := by
    have hpos : 0 < 2 * c * ∑ j : Fin d₂, u j ^ 2 := mul_pos (mul_pos two_pos hc_pos) hsum_pos
    linarith
  have hm_lt : m_h < M_h :=
    lt_of_le_of_lt (hbounds s₀ hs₀ aMinus haMinus).1
      (lt_of_lt_of_le hlt (hbounds s₀ hs₀ aPlus haPlus).2)
  exact ⟨m_h, M_h, hm_lt, hbounds⟩

/-- Normalized scalar function `h(s, a) = (h̃(s, a) - m_h) / (M_h - m_h)` (`L481`). -/
def bernsteinNormH {d₁ d₂ : ℕ} (q : (Fin d₁ → ℝ) → ℝ) (u : Fin d₂ → ℝ) (m_h M_h : ℝ)
    (sa : (Fin d₁ → ℝ) × (Fin d₂ → ℝ)) : ℝ :=
  (bernsteinTildeH q u sa - m_h) / (M_h - m_h)

theorem bernsteinNormH_def {d₁ d₂ : ℕ} (q : (Fin d₁ → ℝ) → ℝ) (u : Fin d₂ → ℝ) (m_h M_h : ℝ)
    (sa : (Fin d₁ → ℝ) × (Fin d₂ → ℝ)) :
    bernsteinNormH q u m_h M_h sa = (bernsteinTildeH q u sa - m_h) / (M_h - m_h) := by rfl

theorem bernsteinNormH_mem_Icc {d₁ d₂ : ℕ} {q : (Fin d₁ → ℝ) → ℝ} {u : Fin d₂ → ℝ}
    {m_h M_h : ℝ} (hmM : m_h < M_h) {sa : (Fin d₁ → ℝ) × (Fin d₂ → ℝ)}
    (hlo : m_h ≤ bernsteinTildeH q u sa) (hhi : bernsteinTildeH q u sa ≤ M_h) :
    bernsteinNormH q u m_h M_h sa ∈ Set.Icc (0 : ℝ) 1 := by
  have hden : 0 < M_h - m_h := sub_pos.mpr hmM
  rw [bernsteinNormH_def, Set.mem_Icc]
  exact ⟨div_nonneg (sub_nonneg.mpr hlo) hden.le, (div_le_one hden).mpr (sub_le_sub_right hhi m_h)⟩

/-- Degree-`k` Bernstein polynomial feature vector `(b_{0,k}(h(s,a)), ..., b_{k,k}(h(s,a)))`
(`L484–485`). -/
def bernsteinMDPFeatures {d₁ d₂ : ℕ} (k : ℕ) (q : (Fin d₁ → ℝ) → ℝ) (u : Fin d₂ → ℝ)
    (m_h M_h : ℝ) (sa : (Fin d₁ → ℝ) × (Fin d₂ → ℝ)) : EuclideanSpace ℝ (Fin (k + 1)) :=
  WithLp.toLp 2 (fun ℓ : Fin (k + 1) ↦
    (bernsteinPolynomial ℝ k ℓ.1).eval (bernsteinNormH q u m_h M_h sa))

theorem bernsteinMDPFeatures_def {d₁ d₂ : ℕ} (k : ℕ) (q : (Fin d₁ → ℝ) → ℝ) (u : Fin d₂ → ℝ)
    (m_h M_h : ℝ) (sa : (Fin d₁ → ℝ) × (Fin d₂ → ℝ)) :
    bernsteinMDPFeatures k q u m_h M_h sa = WithLp.toLp 2 (fun ℓ : Fin (k + 1) ↦
      (bernsteinPolynomial ℝ k ℓ.1).eval (bernsteinNormH q u m_h M_h sa)) := by rfl

@[simp]
theorem bernsteinMDPFeatures_apply {d₁ d₂ : ℕ} (k : ℕ) (q : (Fin d₁ → ℝ) → ℝ) (u : Fin d₂ → ℝ)
    (m_h M_h : ℝ) (sa : (Fin d₁ → ℝ) × (Fin d₂ → ℝ)) (ℓ : Fin (k + 1)) :
    bernsteinMDPFeatures k q u m_h M_h sa ℓ =
      (bernsteinPolynomial ℝ k ℓ.1).eval (bernsteinNormH q u m_h M_h sa) := by
  rw [bernsteinMDPFeatures_def]

theorem sum_bernsteinMDPFeatures_eq_one {d₁ d₂ : ℕ} (k : ℕ) (q : (Fin d₁ → ℝ) → ℝ)
    (u : Fin d₂ → ℝ) (m_h M_h : ℝ) (sa : (Fin d₁ → ℝ) × (Fin d₂ → ℝ)) :
    ∑ ℓ : Fin (k + 1), bernsteinMDPFeatures k q u m_h M_h sa ℓ = 1 := by
  simp_rw [bernsteinMDPFeatures_apply]
  rw [Fin.sum_univ_eq_sum_range
      (fun ν ↦ (bernsteinPolynomial ℝ k ν).eval (bernsteinNormH q u m_h M_h sa)),
    ← Polynomial.eval_finsetSum, bernsteinPolynomial.sum, Polynomial.eval_one]

theorem bernsteinMDPFeatures_nonneg {d₁ d₂ : ℕ} (k : ℕ) {q : (Fin d₁ → ℝ) → ℝ} {u : Fin d₂ → ℝ}
    {m_h M_h : ℝ} (hmM : m_h < M_h) {sa : (Fin d₁ → ℝ) × (Fin d₂ → ℝ)}
    (hlo : m_h ≤ bernsteinTildeH q u sa) (hhi : bernsteinTildeH q u sa ≤ M_h) (ℓ : Fin (k + 1)) :
    0 ≤ bernsteinMDPFeatures k q u m_h M_h sa ℓ := by
  have hmem := bernsteinNormH_mem_Icc hmM hlo hhi
  rw [bernsteinMDPFeatures_apply]
  exact Polynomial.bernsteinPolynomial_eval_nonneg hmem.1 hmem.2

theorem norm_bernsteinMDPFeatures_le_one {d₁ d₂ : ℕ} (k : ℕ) {q : (Fin d₁ → ℝ) → ℝ}
    {u : Fin d₂ → ℝ} {m_h M_h : ℝ} (hmM : m_h < M_h) {sa : (Fin d₁ → ℝ) × (Fin d₂ → ℝ)}
    (hlo : m_h ≤ bernsteinTildeH q u sa) (hhi : bernsteinTildeH q u sa ≤ M_h) :
    ‖bernsteinMDPFeatures k q u m_h M_h sa‖ ≤ 1 := by
  have hnn : ∀ ℓ : Fin (k + 1), 0 ≤ bernsteinMDPFeatures k q u m_h M_h sa ℓ :=
    bernsteinMDPFeatures_nonneg k hmM hlo hhi
  have hsum : ∑ ℓ : Fin (k + 1), bernsteinMDPFeatures k q u m_h M_h sa ℓ = 1 :=
    sum_bernsteinMDPFeatures_eq_one k q u m_h M_h sa
  have hsq : ‖bernsteinMDPFeatures k q u m_h M_h sa‖ ^ 2 ≤ 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc ∑ ℓ : Fin (k + 1), ‖bernsteinMDPFeatures k q u m_h M_h sa ℓ‖ ^ 2
        = ∑ ℓ : Fin (k + 1), bernsteinMDPFeatures k q u m_h M_h sa ℓ ^ 2 :=
          Finset.sum_congr rfl fun ℓ _ ↦ by rw [Real.norm_of_nonneg (hnn ℓ)]
      _ ≤ ∑ ℓ : Fin (k + 1), bernsteinMDPFeatures k q u m_h M_h sa ℓ := by
          refine Finset.sum_le_sum fun ℓ _ ↦ ?_
          have hle : bernsteinMDPFeatures k q u m_h M_h sa ℓ ≤ 1 :=
            (Finset.single_le_sum (fun ℓ' _ ↦ hnn ℓ') (Finset.mem_univ ℓ)).trans_eq hsum
          nlinarith [hnn ℓ]
      _ = 1 := hsum
  nlinarith [norm_nonneg (bernsteinMDPFeatures k q u m_h M_h sa)]

theorem continuous_bernsteinMDPFeatures_action {d₁ d₂ : ℕ} (k : ℕ) (q : (Fin d₁ → ℝ) → ℝ)
    (u : Fin d₂ → ℝ) (m_h M_h : ℝ) (s : Fin d₁ → ℝ) :
    Continuous (fun a : Fin d₂ → ℝ ↦ bernsteinMDPFeatures k q u m_h M_h (s, a)) := by
  rw [show (fun a : Fin d₂ → ℝ ↦ bernsteinMDPFeatures k q u m_h M_h (s, a)) =
      fun a ↦ WithLp.toLp 2 (fun ℓ : Fin (k + 1) ↦
        (bernsteinPolynomial ℝ k ℓ.1).eval (bernsteinNormH q u m_h M_h (s, a))) from
      funext fun a ↦ bernsteinMDPFeatures_def k q u m_h M_h (s, a)]
  refine (PiLp.continuous_toLp 2 (fun _ : Fin (k + 1) ↦ ℝ)).comp (continuous_pi fun ℓ ↦ ?_)
  refine (bernsteinPolynomial ℝ k ℓ.1).continuous.comp ?_
  have hsum : Continuous (fun a : Fin d₂ → ℝ ↦ ∑ r : Fin d₂, u r * a r) :=
    continuous_sum_fin_bm (fun r (a : Fin d₂ → ℝ) ↦ u r * a r) fun r ↦
      continuous_const.mul (continuous_apply r)
  have hnorm : Continuous (fun a : Fin d₂ → ℝ ↦ bernsteinNormH q u m_h M_h (s, a)) := by
    simp only [bernsteinNormH_def, bernsteinTildeH_apply]
    exact ((continuous_const.add hsum).sub continuous_const).div_const _
  exact hnorm

theorem continuous_bernsteinMDPFeatures_subtype {d₁ d₂ : ℕ} {S : Set (Fin d₁ → ℝ)}
    {A : Set (Fin d₂ → ℝ)} (k : ℕ) {q : (Fin d₁ → ℝ) → ℝ} (hq : ContinuousOn q S)
    (u : Fin d₂ → ℝ) (m_h M_h : ℝ) :
    Continuous (fun sa : S × A ↦ bernsteinMDPFeatures k q u m_h M_h (sa.1.1, sa.2.1)) := by
  rw [show (fun sa : S × A ↦ bernsteinMDPFeatures k q u m_h M_h (sa.1.1, sa.2.1)) =
      fun sa ↦ WithLp.toLp 2 (fun ℓ : Fin (k + 1) ↦
        (bernsteinPolynomial ℝ k ℓ.1).eval
          (bernsteinNormH q u m_h M_h (sa.1.1, sa.2.1))) from
      funext fun sa ↦ bernsteinMDPFeatures_def k q u m_h M_h (sa.1.1, sa.2.1)]
  refine (PiLp.continuous_toLp 2 (fun _ : Fin (k + 1) ↦ ℝ)).comp (continuous_pi fun ℓ ↦ ?_)
  refine (bernsteinPolynomial ℝ k ℓ.1).continuous.comp ?_
  have hq_cont : Continuous (fun s : S ↦ q s.1) :=
    hq.comp_continuous continuous_subtype_val Subtype.prop
  have hsum : Continuous (fun a : A ↦ ∑ r : Fin d₂, u r * a.1 r) :=
    continuous_sum_fin_bm (fun r (a : A) ↦ u r * a.1 r) fun r ↦
      continuous_const.mul ((continuous_apply r).comp continuous_subtype_val)
  simp only [bernsteinNormH_def, bernsteinTildeH_apply]
  exact (((hq_cont.comp continuous_fst).add (hsum.comp continuous_snd)).sub
    continuous_const).div_const _

private lemma iterate_derivative_sum_smul {ι : Type*} (s : Finset ι) (c : ι → ℝ)
    (P : ι → Polynomial ℝ) :
    ∀ n : ℕ, (Polynomial.derivative^[n] (∑ i ∈ s, c i • P i)) =
      ∑ i ∈ s, c i • (Polynomial.derivative^[n] (P i))
  | 0 => by simp
  | n + 1 => by
      simp only [Function.iterate_succ_apply', iterate_derivative_sum_smul s c P n,
        Polynomial.derivative_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Polynomial.derivative_smul]

private lemma linearIndependent_bernsteinPolynomial_real (k : ℕ) :
    LinearIndependent ℝ (fun ℓ : Fin (k + 1) ↦ bernsteinPolynomial ℝ k ℓ.1) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hstrong : ∀ j : ℕ, ∀ hj : j < k + 1, c ⟨j, hj⟩ = 0 := by
    intro j
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      intro hj
      have hderiv := congrArg
        (fun P : Polynomial ℝ ↦ (Polynomial.derivative^[j] P).eval 0) hc
      have hz : (Polynomial.derivative^[j] (0 : Polynomial ℝ)) = 0 :=
        Function.iterate_fixed Polynomial.derivative_zero j
      rw [iterate_derivative_sum_smul, Polynomial.eval_finsetSum, hz, Polynomial.eval_zero]
        at hderiv
      simp only [Polynomial.eval_smul, smul_eq_mul] at hderiv
      rw [Finset.sum_eq_single ⟨j, hj⟩] at hderiv
      · have hne : (Polynomial.derivative^[j] (bernsteinPolynomial ℝ k j)).eval 0 ≠ 0 :=
          bernsteinPolynomial.iterate_derivative_at_0_ne_zero ℝ k j (Nat.lt_succ_iff.mp hj)
        exact (mul_eq_zero.mp hderiv).resolve_right hne
      · intro ℓ _ hne_ℓ
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne_ℓ) with hlt | hgt
        · rw [ih ℓ.1 hlt ℓ.2, zero_mul]
        · rw [bernsteinPolynomial.iterate_derivative_at_0_eq_zero_of_lt ℝ k hgt, mul_zero]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
  exact fun ℓ ↦ hstrong ℓ.1 ℓ.2

private lemma nonconst_poly_of_perpOnes_bernstein {k : ℕ}
    {θ : EuclideanSpace ℝ (Fin (k + 1))} (hθ_ne : θ ≠ 0) (hθ_orth : ⟪θ, onesVec (k + 1)⟫_ℝ = 0)
    (M : ℝ) :
    (∑ ℓ : Fin (k + 1), Polynomial.C (θ ℓ) * bernsteinPolynomial ℝ k ℓ.1) -
      Polynomial.C M ≠ 0 := by
  intro hzero
  have h1 : (∑ ℓ : Fin (k + 1), bernsteinPolynomial ℝ k ℓ.1) = 1 := by
    rw [Fin.sum_univ_eq_sum_range (fun ν ↦ bernsteinPolynomial ℝ k ν),
      bernsteinPolynomial.sum]
  have hM : Polynomial.C M =
      ∑ ℓ : Fin (k + 1), Polynomial.C M * bernsteinPolynomial ℝ k ℓ.1 := by
    rw [← Finset.mul_sum, h1, mul_one]
  have hlin : ∑ ℓ : Fin (k + 1),
      (θ ℓ - M) • bernsteinPolynomial ℝ k ℓ.1 = 0 := by
    rw [hM, ← Finset.sum_sub_distrib] at hzero
    refine hzero.symm.trans (Finset.sum_congr rfl fun ℓ _ ↦ ?_) |>.symm
    rw [← sub_mul, ← map_sub, Polynomial.smul_eq_C_mul]
  have hcoeff := Fintype.linearIndependent_iff.mp (linearIndependent_bernsteinPolynomial_real k)
    (fun ℓ ↦ θ ℓ - M) hlin
  have hθ_eq : ∀ ℓ : Fin (k + 1), θ ℓ = M := fun ℓ ↦ sub_eq_zero.mp (hcoeff ℓ)
  have hsum0 : ∑ ℓ : Fin (k + 1), θ ℓ = 0 := by
    simpa only [inner_onesVec_right] using hθ_orth
  have hsumM : ∑ ℓ : Fin (k + 1), θ ℓ = ((k : ℝ) + 1) * M := by
    simp only [hθ_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_add, Nat.cast_one]
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  have hM0 : M = 0 := (mul_eq_zero.mp (hsumM.symm.trans hsum0)).resolve_left hk1
  apply hθ_ne
  ext ℓ
  rw [hθ_eq ℓ, hM0, PiLp.zero_apply]

private lemma volume_affineHyperplane_eq_zero {d₂ : ℕ} {u : Fin d₂ → ℝ} (hu : u ≠ 0) (c : ℝ) :
    (volume : Measure (Fin d₂ → ℝ)) {a : Fin d₂ → ℝ | (∑ r : Fin d₂, u r * a r) - c = 0} = 0 := by
  let f : (Fin d₂ → ℝ) → ℝ := fun a ↦ (∑ r : Fin d₂, u r * a r) - c
  have hf_ana : AnalyticOnNhd ℝ f Set.univ := fun a _ ↦ by
    have hsum : ∀ s : Finset (Fin d₂),
        AnalyticAt ℝ (fun x : Fin d₂ → ℝ ↦ ∑ r ∈ s, u r * x r) a := fun s ↦ by
      classical
      induction s using Finset.induction with
      | empty => simp only [Finset.sum_empty]; exact analyticAt_const
      | @insert r s hrs ih =>
        have hfun : (fun x : Fin d₂ → ℝ ↦ ∑ i ∈ insert r s, u i * x i) =
            fun x ↦ u r * x r + ∑ i ∈ s, u i * x i :=
          funext fun x ↦ Finset.sum_insert hrs
        rw [hfun]
        exact (analyticAt_const.mul
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d₂ ↦ ℝ) r).analyticAt a)).add ih
    exact (hsum Finset.univ).sub analyticAt_const
  have hf_ne : ∃ a ∈ (Set.univ : Set (Fin d₂ → ℝ)), f a ≠ 0 := by
    obtain ⟨r₀, hr₀⟩ := Function.ne_iff.mp hu
    by_cases h0 : f 0 = 0
    · refine ⟨Pi.single r₀ 1, Set.mem_univ _, fun h1 ↦ hr₀ ?_⟩
      have hdiff : f (Pi.single r₀ 1) - f 0 = u r₀ := by
        simp [f, Pi.single_apply]
      rw [h1, h0, sub_zero] at hdiff
      exact hdiff.symm
    · exact ⟨0, Set.mem_univ _, h0⟩
  simpa only [Set.mem_univ, true_and] using
    hf_ana.volume_setOf_eq_zero_pi isPreconnected_univ hf_ne

/-- Bernstein polynomial features satisfy `AspSimplexMaxSet` for any compact `A ⊂ ℝ^{d₂}`,
`u ≠ 0`, `m_h < M_h` bounding `bernsteinTildeH` on `S × A`, and probability measure `μ` whose
pushforward is Lebesgue-absolutely-continuous (`ex:Bernstein_Poly_MDP`, `L469–508`). -/
theorem aspSimplexMaxSet_bernsteinMDPFeatures {d₁ d₂ : ℕ}
    {S : Set (Fin d₁ → ℝ)} {A : Set (Fin d₂ → ℝ)} (hA : IsCompact A)
    (k : ℕ) (q : (Fin d₁ → ℝ) → ℝ) {u : Fin d₂ → ℝ} (hu : u ≠ 0)
    {m_h M_h : ℝ} (hmM : m_h < M_h)
    (hbound : ∀ s ∈ S, ∀ a ∈ A,
      m_h ≤ bernsteinTildeH q u (s, a) ∧ bernsteinTildeH q u (s, a) ≤ M_h)
    (μ : Measure A) (hμ_ac : μ.map Subtype.val ≪ volume) :
    AspSimplexMaxSet μ
      (fun sa : S × A ↦ bernsteinMDPFeatures k q u m_h M_h (sa.1.1, sa.2.1)) := by
  rw [aspSimplexMaxSet_iff]
  refine ⟨fun s a ↦ sum_bernsteinMDPFeatures_eq_one k q u m_h M_h (s.1, a.1),
    fun s a ℓ ↦ bernsteinMDPFeatures_nonneg k hmM
      (hbound s.1 s.2 a.1 a.2).1 (hbound s.1 s.2 a.1 a.2).2 ℓ,
    fun s ↦ (continuous_bernsteinMDPFeatures_action k q u m_h M_h s.1).comp continuous_subtype_val,
    fun s v hv_ne hv_orth ↦ ?_⟩
  let g : S × A → EuclideanSpace ℝ (Fin (k + 1)) :=
    fun sa ↦ bernsteinMDPFeatures k q u m_h M_h (sa.1.1, sa.2.1)
  by_cases hne : (argmaxFeatureSet g s v).Nonempty
  · obtain ⟨a₀, ha₀⟩ := hne
    let M : ℝ := ⟪v, g (s, a₀)⟫_ℝ
    let P : Polynomial ℝ :=
      (∑ ℓ : Fin (k + 1), Polynomial.C (v ℓ) * bernsteinPolynomial ℝ k ℓ.1) -
        Polynomial.C M
    have hP_ne : P ≠ 0 := nonconst_poly_of_perpOnes_bernstein hv_ne hv_orth M
    have heval : ∀ a : Fin d₂ → ℝ,
        P.eval (bernsteinNormH q u m_h M_h (s.1, a)) =
          ⟪v, bernsteinMDPFeatures k q u m_h M_h (s.1, a)⟫_ℝ - M := fun a ↦ by
      simp only [P, Polynomial.eval_sub, Polynomial.eval_finsetSum, Polynomial.eval_mul,
        Polynomial.eval_C, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
        bernsteinMDPFeatures_apply, mul_comm]
    let H : Set (Fin d₂ → ℝ) :=
      A ∩ ⋃ w ∈ (P.roots.toFinset : Set ℝ),
        {a : Fin d₂ → ℝ | (∑ r : Fin d₂, u r * a r) - (m_h + (M_h - m_h) * w - q s.1) = 0}
    have hpre : argmaxFeatureSet g s v ⊆ Subtype.val ⁻¹' H := by
      intro a ha
      rw [mem_argmaxFeatureSet_iff] at ha
      have heq_M : ⟪v, g (s, a)⟫_ℝ = M :=
        le_antisymm ((mem_argmaxFeatureSet_iff g s v a₀).mp ha₀ a) (ha a₀)
      have hroot : P.eval (bernsteinNormH q u m_h M_h (s.1, a.1)) = 0 := by
        rw [heval a.1]; exact sub_eq_zero.mpr heq_M
      have hw_mem : bernsteinNormH q u m_h M_h (s.1, a.1) ∈ (P.roots.toFinset : Set ℝ) :=
        Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP_ne).mpr hroot)
      refine ⟨a.2, Set.mem_biUnion hw_mem ?_⟩
      rw [Set.mem_ofPred_eq, bernsteinNormH_def, bernsteinTildeH_apply]
      have hne_den : M_h - m_h ≠ 0 := (sub_pos.mpr hmM).ne'
      have hmul : (q s.1 + ∑ r : Fin d₂, u r * a.1 r - m_h) =
          (M_h - m_h) * ((q s.1 + ∑ r : Fin d₂, u r * a.1 r - m_h) / (M_h - m_h)) :=
        (mul_div_cancel₀ _ hne_den).symm
      linarith
    have hH_vol : volume H = 0 := by
      refine measure_mono_null Set.inter_subset_right ?_
      refine (measure_biUnion_null_iff (Finset.countable_toSet P.roots.toFinset)).mpr fun w _ ↦ ?_
      exact volume_affineHyperplane_eq_zero hu (m_h + (M_h - m_h) * w - q s.1)
    have hH_closed : IsClosed H := by
      refine hA.isClosed.inter (isClosed_biUnion_finset fun w _ ↦ ?_)
      have hcont : Continuous (fun a : Fin d₂ → ℝ ↦
          (∑ r : Fin d₂, u r * a r) - (m_h + (M_h - m_h) * w - q s.1)) :=
        (continuous_sum_fin_bm (fun r (a : Fin d₂ → ℝ) ↦ u r * a r) fun r ↦
          continuous_const.mul (continuous_apply r)).sub continuous_const
      exact isClosed_singleton.preimage hcont
    have hmap : (μ.map Subtype.val) H = 0 := hμ_ac hH_vol
    rw [Measure.map_apply measurable_subtype_coe hH_closed.measurableSet] at hmap
    exact measure_mono_null hpre hmap
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    rw [hne, measure_empty]

/-- Bundled construction and `AspSimplexMaxSet` verification for `ex:Bernstein_Poly_MDP`
(`L469–508`). -/
theorem exists_bernsteinMDPFeatures_aspSimplexMaxSet {d₁ d₂ : ℕ}
    {S : Set (Fin d₁ → ℝ)} {A : Set (Fin d₂ → ℝ)}
    (hS : IsCompact S) (hS_ne : S.Nonempty) (hA : IsCompact A)
    (hA_int : ∃ a₀ ∈ A, ∃ r > 0, Metric.ball a₀ r ⊆ A)
    (k : ℕ) {q : (Fin d₁ → ℝ) → ℝ} (hq : ContinuousOn q S)
    {u : Fin d₂ → ℝ} (hu : u ≠ 0)
    (μ : Measure A) (hμ_ac : μ.map Subtype.val ≪ volume) :
    ∃ m_h M_h : ℝ, m_h < M_h ∧
      (∀ s ∈ S, ∀ a ∈ A, m_h ≤ bernsteinTildeH q u (s, a) ∧ bernsteinTildeH q u (s, a) ≤ M_h) ∧
      let g : S × A → EuclideanSpace ℝ (Fin (k + 1)) :=
        fun sa ↦ bernsteinMDPFeatures k q u m_h M_h (sa.1.1, sa.2.1)
      Measurable g ∧ (∀ s a, ‖g (s, a)‖ ≤ 1) ∧ AspSimplexMaxSet μ g := by
  obtain ⟨m_h, M_h, hmM, hbound⟩ :=
    exists_min_max_bernsteinTildeH hS hS_ne hA hA_int hq hu
  refine ⟨m_h, M_h, hmM, hbound, ?_, ?_, ?_⟩
  · exact (continuous_bernsteinMDPFeatures_subtype k hq u m_h M_h).measurable
  · exact fun s a ↦ norm_bernsteinMDPFeatures_le_one k hmM
      (hbound s.1 s.2 a.1 a.2).1 (hbound s.1 s.2 a.1 a.2).2
  · exact aspSimplexMaxSet_bernsteinMDPFeatures hA k q hu hmM hbound μ hμ_ac

end BernsteinFeatures

/-! ### Linear MDPs and `QRealizability` (`L291–297`) -/

section LinearMDP

/-- Linear MDP decomposition (`L291–297`): cost `c(s, a) = ⟨w, g(s, a)⟩` and transition kernel
`P(ds'|s, a) = ∑ i, g_i(s, a) ψ_i(ds')` for signed measures `ψ_i ∈ M(S)`. -/
def IsLinearMDP {S A : Type*} {p : ℕ} [MeasurableSpace S] [MeasurableSpace A]
    (P : Kernel (S × A) S) [IsMarkovKernel P] (c : BoundedBorelMap (S × A) ℝ)
    (g : S × A → EuclideanSpace ℝ (Fin p)) (w : EuclideanSpace ℝ (Fin p))
    (ψ : Fin p → SignedMeasure S) : Prop :=
  (∀ s a, c (s, a) = ⟪w, g (s, a)⟫_ℝ) ∧
    ∀ s a, (P (s, a)).toSignedMeasure = ∑ i : Fin p, g (s, a) i • ψ i

theorem isLinearMDP_def {S A : Type*} {p : ℕ} [MeasurableSpace S] [MeasurableSpace A]
    (P : Kernel (S × A) S) [IsMarkovKernel P] (c : BoundedBorelMap (S × A) ℝ)
    (g : S × A → EuclideanSpace ℝ (Fin p)) (w : EuclideanSpace ℝ (Fin p))
    (ψ : Fin p → SignedMeasure S) :
    IsLinearMDP P c g w ψ =
      ((∀ s a, c (s, a) = ⟪w, g (s, a)⟫_ℝ) ∧
        ∀ s a, (P (s, a)).toSignedMeasure = ∑ i : Fin p, g (s, a) i • ψ i) := by rfl

/-- Coordinate functions `i ↦ ((s, a) ↦ g (s, a) i)` are linearly independent over `ℝ` iff
`⟪v, g (s, a)⟫_ℝ = 0` for all `(s, a)` implies `v = 0`. -/
theorem linearIndependent_featureCoords_iff {S A : Type*} {p : ℕ}
    (g : S × A → EuclideanSpace ℝ (Fin p)) :
    LinearIndependent ℝ (fun i : Fin p ↦ fun sa : S × A ↦ g sa i) ↔
      ∀ v : EuclideanSpace ℝ (Fin p), (∀ s a, ⟪v, g (s, a)⟫_ℝ = 0) → v = 0 := by
  rw [Fintype.linearIndependent_iff]
  constructor
  · intro hli v hv
    have hzero : (∑ i : Fin p, v i • fun sa : S × A ↦ g sa i) = 0 := by
      ext ⟨s, a⟩
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      have hin : ∑ i : Fin p, v i * g (s, a) i = ⟪v, g (s, a)⟫_ℝ := by
        rw [PiLp.inner_apply]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [mul_comm]
      rw [hin, hv s a]
    ext i
    exact hli (fun j ↦ v j) hzero i
  · intro h v hv i
    let v' : EuclideanSpace ℝ (Fin p) := WithLp.toLp 2 v
    have hv' : ∀ s a, ⟪v', g (s, a)⟫_ℝ = 0 := fun s a ↦ by
      have hev := congrFun hv (s, a)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hev
      rw [PiLp.inner_apply]
      simpa only [RCLike.inner_apply, conj_trivial, v', WithLp.ofLp_toLp, mul_comm] using hev
    exact congrArg (fun x : EuclideanSpace ℝ (Fin p) ↦ x i) (h v' hv')

private lemma isFiniteMeasure_variation {S : Type*} [MeasurableSpace S] (ν : SignedMeasure S) :
    IsFiniteMeasure ν.variation := by
  have hle : ν.variation ≤ ν.toJordanDecomposition.posPart + ν.toJordanDecomposition.negPart := by
    conv_lhs => rw [← ν.toSignedMeasure_toJordanDecomposition, JordanDecomposition.toSignedMeasure]
    refine VectorMeasure.variation_sub_le.trans ?_
    rw [Measure.variation_toSignedMeasure, Measure.variation_toSignedMeasure]
  exact isFiniteMeasure_of_le (ν.toJordanDecomposition.posPart + ν.toJordanDecomposition.negPart)
    hle

/-- Every linear MDP with linearly independent feature coordinate functions satisfies
`QRealizability` (`L291–297`, with the linear-independence hypothesis needed for uniqueness). -/
theorem qRealizability_of_isLinearMDP {S A : Type*} {p : ℕ}
    [MeasurableSpace S] [MeasurableSpace A]
    (P : Kernel (S × A) S) [IsMarkovKernel P] (c : BoundedBorelMap (S × A) ℝ)
    (γ τ : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (μ : Measure A) [IsProbabilityMeasure μ]
    (g : S × A → EuclideanSpace ℝ (Fin p)) (w : EuclideanSpace ℝ (Fin p))
    (ψ : Fin p → SignedMeasure S) (hlin : IsLinearMDP P c g w ψ)
    (hg_li : LinearIndependent ℝ (fun i : Fin p ↦ fun sa : S × A ↦ g sa i)) :
    QRealizability P c γ τ hγ₀ hγ₁ μ g := by
  rw [qRealizability_def]
  intro f
  let V : BoundedBorelMap S ℝ := valueFun P c γ τ hγ₀ hγ₁ μ f
  have hV_int : ∀ i : Fin p, (ψ i).Integrable V := fun i ↦ by
    have : IsFiniteMeasure (ψ i).variation := isFiniteMeasure_variation (ψ i)
    exact V.integrable (ψ i).variation
  let θ : EuclideanSpace ℝ (Fin p) :=
    WithLp.toLp 2 (fun i : Fin p ↦ -τ⁻¹ * (w i + γ * ∫ᵛ s', V s' ∂<•(ψ i)))
  have hreal : ∀ s a, ⟪θ, g (s, a)⟫_ℝ = -τ⁻¹ * qValueFun P c γ τ hγ₀ hγ₁ μ f (s, a) := by
    intro s a
    have hP_int : ∫ s', V s' ∂(P (s, a)) = ∑ i : Fin p, g (s, a) i * ∫ᵛ s', V s' ∂<•(ψ i) := by
      rw [← VectorMeasure.integral_toSignedMeasure (μ := P (s, a)) (f := V), hlin.2 s a,
        VectorMeasure.integral_finsetSum_vectorMeasure
          (fun i _ ↦ (hV_int i).smul_vectorMeasure (g (s, a) i))]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [VectorMeasure.integral_smul_vectorMeasure, smul_eq_mul]
    rw [qValueFun_apply, hlin.1 s a, hP_int, PiLp.inner_apply, PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial, θ]
    rw [mul_add, Finset.mul_sum, ← mul_assoc, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  refine ⟨θ, hreal, fun θ' hθ' ↦ ?_⟩
  have hzero : ∀ s a, ⟪θ' - θ, g (s, a)⟫_ℝ = 0 := fun s a ↦ by
    rw [inner_sub_left, hθ' s a, hreal s a, sub_self]
  exact sub_eq_zero.mp ((linearIndependent_featureCoords_iff g).mp hg_li (θ' - θ) hzero)

end LinearMDP

/-! ### Incompatibility of `QRealizability` and `AspAffineMaxSet` for `γ > 0` -/

section PositiveGammaAffineObstruction

private lemma nonempty_of_isProb {A : Type*} [MeasurableSpace A]
    (μ : Measure A) [IsProbabilityMeasure μ] : Nonempty A := by
  by_contra h
  have : IsEmpty A := not_nonempty_iff.mp h
  have h1 : μ Set.univ = 1 := measure_univ
  rw [Set.univ_eq_empty_iff.mpr this, measure_empty] at h1
  exact zero_ne_one h1

/-- Full-class `QRealizability` and `AspAffineMaxSet` cannot hold simultaneously on a nonempty
state space when `0 < γ < 1` and `τ > 0` (since state-independent logits drive `Q^π_τ` to `+∞`
while keeping action oscillations uniformly bounded). -/
theorem not_qRealizability_and_aspAffineMaxSet_of_pos_gamma {S A : Type*} {p : ℕ}
    [MeasurableSpace S] [Nonempty S]
    [TopologicalSpace A] [CompactSpace A] [MeasurableSpace A] [BorelSpace A]
    [Nonempty (Fin p)] (P : Kernel (S × A) S) [IsMarkovKernel P]
    (c : BoundedBorelMap (S × A) ℝ) {γ τ : ℝ} (hγ_pos : 0 < γ) (hγ₁ : γ < 1) (hτ : 0 < τ)
    (μ : Measure A) [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure]
    (g : S × A → EuclideanSpace ℝ (Fin p)) (hg : Measurable g) (hg_bdd : ∀ s a, ‖g (s, a)‖ ≤ 1) :
    ¬ (QRealizability P c γ τ hγ_pos.le hγ₁ μ g ∧ AspAffineMaxSet μ g) := by
  rintro ⟨hQ, h_asp⟩
  obtain ⟨s₀⟩ := ‹Nonempty S›
  obtain ⟨a₀⟩ := nonempty_of_isProb μ
  obtain ⟨i₀⟩ := ‹Nonempty (Fin p)›
  let e₀ : EuclideanSpace ℝ (Fin p) := EuclideanSpace.single i₀ 1
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  let fSeq : ℕ → BoundedBorelMap (S × A) ℝ := fun n ↦
    BoundedBorelMap.ofFunction (fun sa : S × A ↦ ⟪(n : ℝ) • e₀, g (s₀, sa.2)⟫_ℝ)
      ((continuous_const.inner continuous_id).measurable.comp
        (hg.comp (measurable_const.prodMk measurable_snd)))
      ⟨n, Nat.cast_nonneg n, fun sa ↦ by
        rw [Real.norm_eq_abs]
        calc |⟪(n : ℝ) • e₀, g (s₀, sa.2)⟫_ℝ|
            ≤ ‖(n : ℝ) • e₀‖ * ‖g (s₀, sa.2)‖ := abs_real_inner_le_norm _ _
          _ ≤ (n : ℝ) * 1 := by
            refine mul_le_mul ?_ (hg_bdd s₀ sa.2) (norm_nonneg _) (Nat.cast_nonneg n)
            rw [norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg n), he₀_norm, mul_one]
          _ = n := mul_one _⟩
  have hfSeq_apply : ∀ (n : ℕ) (s : S) (a : A),
      fSeq n (s, a) = featureScore g hg hg_bdd ((n : ℝ) • e₀) (s₀, a) := fun n s a ↦ by
    rw [BoundedBorelMap.ofFunction_apply, featureScore_apply]
  have hpi_eq : ∀ (n : ℕ) (s : S),
      softmaxPolicy μ (fSeq n) s = piTheta μ g hg hg_bdd ((n : ℝ) • e₀) s₀ := fun n s ↦ by
    have hpart : softmaxPartition μ (fSeq n) s =
        softmaxPartition μ (featureScore g hg hg_bdd ((n : ℝ) • e₀)) s₀ := by
      rw [softmaxPartition_def, softmaxPartition_def]
      exact integral_congr_ae (.of_forall fun a ↦ by simp only [hfSeq_apply])
    rw [piTheta_def, softmaxPolicy_apply, softmaxPolicy_apply]
    congr 1; ext a
    simp only [softmaxDensity_def, hpart, hfSeq_apply]
  let K : ℕ → ℝ := fun n ↦ (klDiv (piTheta μ g hg hg_bdd ((n : ℝ) • e₀) s₀) μ).toReal
  have hV_diff_bound : ∀ (n : ℕ) (s : S),
      |valueFun P c γ τ hγ_pos.le hγ₁ μ (fSeq n) s - (1 - γ)⁻¹ * (τ * K n)| ≤
        (1 - γ)⁻¹ * ‖c‖ := by
    intro n s
    let π_n := softmaxPolicy μ (fSeq n)
    let d_n := occupancyKernel P γ π_n s
    have : IsMarkovKernel (occupancyKernel P γ π_n) :=
      isMarkovKernel_occupancyKernel P hγ_pos.le hγ₁ π_n
    let step_n := policyExpectedStepCost c τ μ (fSeq n)
    have hstep_diff : ∀ s' : S, |step_n s' - τ * K n| ≤ ‖c‖ := fun s' ↦ by
      rw [policyExpectedStepCost_apply]
      have hc_int : Integrable (fun a ↦ c (s', a)) (π_n s') :=
        ((BoundedBorelMap.compL (fun a ↦ (s', a)) (measurable_const.prodMk measurable_id)
          c).integrable _).congr (.of_forall fun a ↦ BoundedBorelMap.compL_apply _ _ _ a)
      have hl_int : Integrable (fun a ↦ τ * logSoftmaxDensity μ (fSeq n) (s', a)) (π_n s') :=
        ((BoundedBorelMap.compL (fun a ↦ (s', a)) (measurable_const.prodMk measurable_id)
          (τ • logSoftmaxDensity μ (fSeq n))).integrable _).congr
          (.of_forall fun a ↦ by simp)
      have hkl_eq : ∫ a, τ * logSoftmaxDensity μ (fSeq n) (s', a) ∂(π_n s') = τ * K n := by
        rw [integral_const_mul, ← toReal_klDiv_softmaxPolicy_mu μ (fSeq n) s',
          show softmaxPolicy μ (fSeq n) s' = piTheta μ g hg hg_bdd ((n : ℝ) • e₀) s₀ from
            hpi_eq n s']
      rw [integral_add hc_int hl_int, hkl_eq, add_sub_cancel_right]
      exact abs_integral_le_integral_abs.trans
        ((integral_mono hc_int.abs (integrable_const _) fun a ↦ by
          simpa only [Real.norm_eq_abs] using c.norm_coe_le_norm (s', a)).trans_eq (by simp))
    have h1g : 0 < 1 - γ := sub_pos.mpr hγ₁
    rw [valueFun_apply]
    have hsub : (1 - γ)⁻¹ * ∫ s', step_n s' ∂d_n - (1 - γ)⁻¹ * (τ * K n) =
        (1 - γ)⁻¹ * ∫ s', (step_n s' - τ * K n) ∂d_n := by
      rw [integral_sub (step_n.integrable d_n) (integrable_const _), integral_const, probReal_univ,
        smul_eq_mul, one_mul, mul_sub]
    rw [hsub, abs_mul, abs_of_pos (inv_pos.mpr h1g)]
    refine mul_le_mul_of_nonneg_left ?_ (inv_pos.mpr h1g).le
    exact abs_integral_le_integral_abs.trans
      ((integral_mono ((step_n.integrable d_n).sub (integrable_const _)).abs (integrable_const _)
        hstep_diff).trans_eq (by simp))
  have hQ_osc : ∀ (n : ℕ) (a₁ a₂ : A),
      |qValueFun P c γ τ hγ_pos.le hγ₁ μ (fSeq n) (s₀, a₁) -
          qValueFun P c γ τ hγ_pos.le hγ₁ μ (fSeq n) (s₀, a₂)| ≤
        2 * (1 - γ)⁻¹ * ‖c‖ := by
    intro n a₁ a₂
    let V_n := valueFun P c γ τ hγ_pos.le hγ₁ μ (fSeq n)
    let off_n : ℝ := (1 - γ)⁻¹ * (τ * K n)
    have hq_sub : qValueFun P c γ τ hγ_pos.le hγ₁ μ (fSeq n) (s₀, a₁) -
          qValueFun P c γ τ hγ_pos.le hγ₁ μ (fSeq n) (s₀, a₂) =
        (c (s₀, a₁) - c (s₀, a₂)) +
          γ * (∫ s', (V_n s' - off_n) ∂(P (s₀, a₁)) - ∫ s', (V_n s' - off_n) ∂(P (s₀, a₂))) := by
      rw [qValueFun_apply, qValueFun_apply]
      have h1 : ∫ s', V_n s' ∂(P (s₀, a₁)) = ∫ s', (V_n s' - off_n) ∂(P (s₀, a₁)) + off_n := by
        rw [integral_sub (V_n.integrable _) (integrable_const _), integral_const, probReal_univ,
          smul_eq_mul, one_mul, sub_add_cancel]
      have h2 : ∫ s', V_n s' ∂(P (s₀, a₂)) = ∫ s', (V_n s' - off_n) ∂(P (s₀, a₂)) + off_n := by
        rw [integral_sub (V_n.integrable _) (integrable_const _), integral_const, probReal_univ,
          smul_eq_mul, one_mul, sub_add_cancel]
      rw [h1, h2]; ring
    have hc₁ : |c (s₀, a₁)| ≤ ‖c‖ := by
      simpa only [Real.norm_eq_abs] using c.norm_coe_le_norm (s₀, a₁)
    have hc₂ : |c (s₀, a₂)| ≤ ‖c‖ := by
      simpa only [Real.norm_eq_abs] using c.norm_coe_le_norm (s₀, a₂)
    have hint_le : ∀ a : A, |∫ s', (V_n s' - off_n) ∂(P (s₀, a))| ≤ (1 - γ)⁻¹ * ‖c‖ := fun a ↦
      abs_integral_le_integral_abs.trans
        ((integral_mono ((V_n.integrable _).sub (integrable_const _)).abs (integrable_const _)
          (hV_diff_bound n)).trans_eq (by simp))
    have h1g : 0 < 1 - γ := sub_pos.mpr hγ₁
    rw [hq_sub]
    calc |(c (s₀, a₁) - c (s₀, a₂)) +
            γ * (∫ s', (V_n s' - off_n) ∂(P (s₀, a₁)) - ∫ s', (V_n s' - off_n) ∂(P (s₀, a₂)))|
        ≤ |c (s₀, a₁) - c (s₀, a₂)| +
            |γ * (∫ s', (V_n s' - off_n) ∂(P (s₀, a₁)) - ∫ s', (V_n s' - off_n) ∂(P (s₀, a₂)))| :=
          abs_add_le _ _
      _ ≤ (|c (s₀, a₁)| + |c (s₀, a₂)|) +
            γ * (|∫ s', (V_n s' - off_n) ∂(P (s₀, a₁))| +
              |∫ s', (V_n s' - off_n) ∂(P (s₀, a₂))|) := by
          rw [abs_mul, abs_of_nonneg hγ_pos.le]
          exact add_le_add (abs_sub _ _)
            (mul_le_mul_of_nonneg_left (abs_sub _ _) hγ_pos.le)
      _ ≤ (‖c‖ + ‖c‖) + γ * ((1 - γ)⁻¹ * ‖c‖ + (1 - γ)⁻¹ * ‖c‖) :=
          add_le_add (add_le_add hc₁ hc₂)
            (mul_le_mul_of_nonneg_left (add_le_add (hint_le a₁) (hint_le a₂)) hγ_pos.le)
      _ = 2 * (1 - γ)⁻¹ * ‖c‖ := by field_simp [h1g.ne']; ring
  have hQ_low : ∀ n : ℕ, -(1 - γ)⁻¹ * ‖c‖ + γ * (1 - γ)⁻¹ * τ * K n ≤
      qValueFun P c γ τ hγ_pos.le hγ₁ μ (fSeq n) (s₀, a₀) := fun n ↦ by
    let V_n := valueFun P c γ τ hγ_pos.le hγ₁ μ (fSeq n)
    let off_n : ℝ := (1 - γ)⁻¹ * (τ * K n)
    have hV_low : ∀ s' : S, off_n - (1 - γ)⁻¹ * ‖c‖ ≤ V_n s' := fun s' ↦ by
      linarith [(abs_le.mp (hV_diff_bound n s')).1]
    have hc_low : -‖c‖ ≤ c (s₀, a₀) := by
      have h : |c (s₀, a₀)| ≤ ‖c‖ := by
        simpa only [Real.norm_eq_abs] using c.norm_coe_le_norm (s₀, a₀)
      linarith [(abs_le.mp h).1]
    have hint_V : off_n - (1 - γ)⁻¹ * ‖c‖ ≤ ∫ s', V_n s' ∂(P (s₀, a₀)) := by
      have hle := integral_mono (integrable_const (μ := P (s₀, a₀)) (off_n - (1 - γ)⁻¹ * ‖c‖))
        (V_n.integrable _) hV_low
      simpa using hle
    have h1g : 0 < 1 - γ := sub_pos.mpr hγ₁
    rw [qValueFun_apply]
    have hlin : -(1 - γ)⁻¹ * ‖c‖ + γ * (1 - γ)⁻¹ * τ * K n =
        -‖c‖ + γ * (off_n - (1 - γ)⁻¹ * ‖c‖) := by
      dsimp only [off_n]; field_simp [h1g.ne']; ring
    linarith [mul_le_mul_of_nonneg_left hint_V hγ_pos.le]
  rw [qRealizability_def] at hQ
  choose θSeq hθSeq_spec using fun n : ℕ ↦ hQ (fSeq n)
  have hK_tendsto : Tendsto K atTop atTop := by
    have hnorm_tendsto : Tendsto (fun n : ℕ ↦ ‖(n : ℝ) • e₀‖) atTop atTop := by
      have heq : (fun n : ℕ ↦ ‖(n : ℝ) • e₀‖) = fun n : ℕ ↦ (n : ℝ) := funext fun n ↦ by
        rw [norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg n), he₀_norm, mul_one]
      rw [heq]
      exact tendsto_natCast_atTop_atTop
    exact (tendsto_klDiv_piTheta_affine μ g hg hg_bdd h_asp s₀).comp
      (Filter.tendsto_comap_iff.mpr hnorm_tendsto)
  have hθ_tendsto : Tendsto (fun n : ℕ ↦ ‖θSeq n‖) atTop atTop := by
    rw [Filter.tendsto_atTop] at hK_tendsto ⊢
    intro M
    have h1g : 0 < 1 - γ := sub_pos.mpr hγ₁
    have hcoef_pos : 0 < γ * (1 - γ)⁻¹ * τ := by positivity
    let L : ℝ := (τ * M + (1 - γ)⁻¹ * ‖c‖) / (γ * (1 - γ)⁻¹ * τ)
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hK_tendsto L)
    refine Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
    have hKL : L ≤ K n := hN n hn
    have hM_le : M ≤ τ⁻¹ * qValueFun P c γ τ hγ_pos.le hγ₁ μ (fSeq n) (s₀, a₀) := by
      have h1 : τ * M ≤ -(1 - γ)⁻¹ * ‖c‖ + γ * (1 - γ)⁻¹ * τ * K n := by
        have hmul := mul_le_mul_of_nonneg_left hKL hcoef_pos.le
        have hcalc : (γ * (1 - γ)⁻¹ * τ) * L = τ * M + (1 - γ)⁻¹ * ‖c‖ := by
          dsimp only [L]; field_simp [hcoef_pos.ne']
        linarith
      have h2 := h1.trans (hQ_low n)
      exact (le_inv_mul_iff₀ hτ).mpr h2
    have hinner : |⟪θSeq n, g (s₀, a₀)⟫_ℝ| ≤ ‖θSeq n‖ :=
      (abs_real_inner_le_norm _ _).trans
        ((mul_le_mul_of_nonneg_left (hg_bdd s₀ a₀) (norm_nonneg _)).trans_eq (mul_one _))
    have hneg : ⟪θSeq n, g (s₀, a₀)⟫_ℝ =
        -τ⁻¹ * qValueFun P c γ τ hγ_pos.le hγ₁ μ (fSeq n) (s₀, a₀) := (hθSeq_spec n).1 s₀ a₀
    have hfin : M ≤ |⟪θSeq n, g (s₀, a₀)⟫_ℝ| := by
      calc M ≤ τ⁻¹ * qValueFun P c γ τ hγ_pos.le hγ₁ μ (fSeq n) (s₀, a₀) := hM_le
        _ ≤ |τ⁻¹ * qValueFun P c γ τ hγ_pos.le hγ₁ μ (fSeq n) (s₀, a₀)| := le_abs_self _
        _ = |-τ⁻¹ * qValueFun P c γ τ hγ_pos.le hγ₁ μ (fSeq n) (s₀, a₀)| := by
          rw [neg_mul, abs_neg]
        _ = |⟪θSeq n, g (s₀, a₀)⟫_ℝ| := by rw [hneg]
    exact hfin.trans hinner
  let uSeq : ℕ → EuclideanSpace ℝ (Fin p) := fun n ↦
    if θSeq n = 0 then e₀ else ‖θSeq n‖⁻¹ • θSeq n
  have hu_mem : ∀ n : ℕ, uSeq n ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1 := fun n ↦ by
    dsimp only [uSeq]
    split_ifs with h0
    · simpa only [mem_sphere_zero_iff_norm] using he₀_norm
    · have hpos : 0 < ‖θSeq n‖ := norm_pos_iff.mpr h0
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
        inv_mul_cancel₀ hpos.ne']
  obtain ⟨uStar, huStar_mem, φ, hφ_mono, hφ_lim⟩ :=
    (isCompact_sphere (0 : EuclideanSpace ℝ (Fin p)) 1).tendsto_subseq hu_mem
  have hconst : ∀ a : A, ⟪uStar, g (s₀, a)⟫_ℝ = ⟪uStar, g (s₀, a₀)⟫_ℝ := fun a ↦ by
    have hdiff_lim : Tendsto
        (fun m : ℕ ↦ ⟪uSeq (φ m), g (s₀, a) - g (s₀, a₀)⟫_ℝ) atTop
        (𝓝 ⟪uStar, g (s₀, a) - g (s₀, a₀)⟫_ℝ) :=
      (hφ_lim.inner tendsto_const_nhds)
    have hnorm_sub : Tendsto (fun m : ℕ ↦ ‖θSeq (φ m)‖) atTop atTop :=
      hθ_tendsto.comp hφ_mono.tendsto_atTop
    have hdiff_zero : Tendsto (fun m : ℕ ↦ ⟪uSeq (φ m), g (s₀, a) - g (s₀, a₀)⟫_ℝ) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_
        (by simpa only [zero_mul] using
          (tendsto_inv_atTop_zero.comp hnorm_sub).mul_const (τ⁻¹ * (2 * (1 - γ)⁻¹ * ‖c‖)))
      obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp ((Filter.tendsto_atTop.mp hnorm_sub) 1)
      refine Filter.eventually_atTop.mpr ⟨M, fun m hm ↦ ?_⟩
      have hge1 : 1 ≤ ‖θSeq (φ m)‖ := hM m hm
      have hne0 : θSeq (φ m) ≠ 0 := by intro h0; rw [h0, norm_zero] at hge1; linarith
      have hu_eq : uSeq (φ m) = ‖θSeq (φ m)‖⁻¹ • θSeq (φ m) := by
        dsimp only [uSeq]
        exact ite_eq_right fun h0 ↦ absurd h0 hne0
      rw [hu_eq, real_inner_smul_left, inner_sub_right, (hθSeq_spec (φ m)).1 s₀ a,
        (hθSeq_spec (φ m)).1 s₀ a₀, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        show -τ⁻¹ * qValueFun P c γ τ hγ_pos.le hγ₁ μ (fSeq (φ m)) (s₀, a) -
            -τ⁻¹ * qValueFun P c γ τ hγ_pos.le hγ₁ μ (fSeq (φ m)) (s₀, a₀) =
          -τ⁻¹ * (qValueFun P c γ τ hγ_pos.le hγ₁ μ (fSeq (φ m)) (s₀, a) -
            qValueFun P c γ τ hγ_pos.le hγ₁ μ (fSeq (φ m)) (s₀, a₀)) by ring,
        abs_mul, abs_neg, abs_of_pos (inv_pos.mpr hτ)]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hQ_osc (φ m) a a₀) (inv_pos.mpr hτ).le)
        (inv_nonneg.mpr (norm_nonneg _))
    have h0 : ⟪uStar, g (s₀, a) - g (s₀, a₀)⟫_ℝ = 0 := tendsto_nhds_unique hdiff_lim hdiff_zero
    rw [inner_sub_right] at h0
    exact sub_eq_zero.mp h0
  exact (h_asp.fullAffineSpan s₀).1 uStar huStar_mem ⟨⟪uStar, g (s₀, a₀)⟫_ℝ, hconst⟩

end PositiveGammaAffineObstruction

end Papers.arxiv_2605_24939

end
