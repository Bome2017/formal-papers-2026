module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shao-Ting Chiu, Siu Wun Cheung, Ulisses
   Braga-Neto, Chak Shing Lee, Rui Peng Li, "Free-RBF-KAN: Kolmogorov-Arnold Networks with
   Adaptive Radial Basis Functions for Efficient Function Learning", arXiv:2601.07760 (v3),
   https://arxiv.org/abs/2601.07760. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Approximation.KolmogorovSuperposition.Defs
public import PaperLib.Analysis.Approximation.KolmogorovSuperposition.Superposition
public import Mathlib.Topology.ContinuousMap.Compact
public import Papers.arxiv_2601_07760.PinkusDensity

import Mathlib.Topology.Order.ProjIcc

/-!
# Univariate Shift-Scale Density and Universal Approximation of Non-Polynomial KAN (NP-KAN)

This module formalizes Section 3.1 (`arxiv.tex:120-122`), Section 4.3 Lemma 4.1
(`arxiv.tex:310-317`, Eq. (5) `\label{eq:KART}`), Lemma 4.3
(`arxiv.tex:337-345`, Eq. (7) `\label{eq:S}`), Remark 4.4
(`arxiv.tex:347-354`), and Theorem 4.5 (`arxiv.tex:359-389`, Eqs. (8)–(9)
`\label{eq:f-g}`; full proof in Appendix A, `arxiv.tex:1038-1106`) of Chiu et al.
(`arXiv:2601.07760v3`):

* **Section 3.1 (`arxiv.tex:120-122`) & Section 4.3 Lemma 4.1 (`\label{lemma:KART}`, Eq. (5)
  `\label{eq:KART}`)**: Kolmogorov–Arnold representation on `C(Fin d → unitInterval, ℝ)`
  (`exists_kolmogorov_arnold_superposition`) and on $[0, 1]^d$
  (`exists_kolmogorov_arnold_representation`,
  `exists_kolmogorov_arnold_representation_continuous`).
* **Section 4.3 Lemma 4.3 (`\label{lemma:Leshno}`, Eq. (7) `\label{eq:S}`, `arxiv.tex:337-345`)
  & Remark 4.4 (`arxiv.tex:347-354`)**: univariate shift-scale density equivalence on compact
  intervals $[a, b] \subset \mathbb{R}$ deduced under standard Lean axioms from Theorem 4.2
  ($n = 1$) (`shiftScaleSpan`, `posShiftScaleSpan`,
  `leshno_shiftScaleSpan_dense_of_not_polynomial`,
  `leshno_shiftScaleSpan_dense_iff_not_polynomial`,
  `leshno_shiftScaleSpan_dense_all_intervals_iff_not_polynomial`,
  `leshno_posShiftScaleSpan_dense_of_even_of_not_polynomial`).
* **Section 4.3 Theorem 4.5 (`\label{thm:np-kan}`, Eqs. (8)–(9) `\label{eq:f-g}`,
  `arxiv.tex:359-389`)**: Universal Approximation Theorem for Non-Polynomial KAN (NP-KAN) on
  $[0, 1]^d$, proved step-by-step following Appendix A (`arxiv.tex:1038-1106`) both pointwise on
  $[0, 1]^d$ (`exists_npKan_uniform_approx`, `exists_npKan_uniform_approx_of_continuous`) and in
  the Banach-space supremum norm `‖f - g‖ < ε` on `C(Fin d → unitInterval, ℝ)`
  (`exists_npKan_norm_sub_lt`).

## Formalization notes

See `Papers/arxiv_2601_07760/README.md` (`## Formalization Notes`, Item 3) for the unthickened
Heine–Cantor interval gap in the proof of Theorem 4.5 (`arxiv.tex:1054-1082`) and the compiling
witness `exists_perturbed_innerSum_not_mem_image`.
-/

public section

open Filter Function Metric Set Topology

namespace Papers.arxiv_2601_07760

private lemma continuous_sum_real {ι X : Type*} [TopologicalSpace X] (s : Finset ι)
    {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have ha_cont := hf a (Finset.mem_insert_self a s)
    have hs_cont := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have heq : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x :=
      funext fun x ↦ Finset.sum_insert ha
    rw [heq]
    exact ha_cont.add hs_cont

/-! ### 1. Section 3.1 & Section 4.3 Lemma 4.1: Kolmogorov–Arnold Representation Theorem -/

/-- **Kolmogorov–Arnold Representation Theorem on `C(Fin d → unitInterval, ℝ)`** (`arxiv.tex`
Section 3.1 `arxiv.tex:120-122` and Section 4.3 Lemma 4.1, `arxiv.tex:310-317`, Eq. (5)
`\label{eq:KART}`):
every continuous function $f \in C([0, 1]^d)$ equals `ContinuousMap.kolmogorovSuperposition Φ φ`
for $2d + 1$ continuous outer functions $\Phi^{(q)} \in C(\mathbb{R}, \mathbb{R})$ and
$d(2d + 1)$ continuous inner functions $\phi^{(p,q)} \in C([0, 1], \mathbb{R})$. -/
theorem exists_kolmogorov_arnold_superposition {d : ℕ} (f : C(Fin d → unitInterval, ℝ)) :
    ∃ (Φ : Fin (2 * d + 1) → C(ℝ, ℝ)) (φ : Fin (2 * d + 1) → Fin d → C(unitInterval, ℝ)),
      f = ContinuousMap.kolmogorovSuperposition Φ φ :=
  ContinuousMap.kolmogorov_arnold_superposition f

/-- **Kolmogorov–Arnold Representation Theorem on $[0, 1]^d \subseteq \mathbb{R}^d$**
(`arxiv.tex` Section 3.1 `arxiv.tex:120-122` and Section 4.3 Lemma 4.1, `arxiv.tex:310-317`, Eq.
(5) `\label{eq:KART}`):
for every continuous function $f : [0, 1]^d \to \mathbb{R}$, there exist $2d + 1$ continuous outer
univariate functions $\Phi^{(q)} : \mathbb{R} \to \mathbb{R}$ and $d(2d + 1)$ continuous inner
univariate functions $\phi^{(p,q)} : \mathbb{R} \to \mathbb{R}$ such that for all
$x = (x_1, \dots, x_d) \in [0, 1]^d$,
$f(x_1, \dots, x_d) = \sum_{q=1}^{2d+1} \Phi^{(q)}\left(\sum_{p=1}^d \phi^{(p,q)}(x_p)\right)$. -/
theorem exists_kolmogorov_arnold_representation {d : ℕ} {f : (Fin d → ℝ) → ℝ}
    (hf : ContinuousOn f {x : Fin d → ℝ | ∀ p, x p ∈ Icc (0 : ℝ) 1}) :
    ∃ (Φ : Fin (2 * d + 1) → ℝ → ℝ) (φ : Fin (2 * d + 1) → Fin d → ℝ → ℝ),
      (∀ q, Continuous (Φ q)) ∧ (∀ q p, Continuous (φ q p)) ∧
      ∀ x : Fin d → ℝ, (∀ p, x p ∈ Icc (0 : ℝ) 1) →
        f x = ∑ q : Fin (2 * d + 1), Φ q (∑ p : Fin d, φ q p (x p)) := by
  simpa only [ContinuousMap.kolmogorovEval_apply] using
    ContinuousMap.exists_kolmogorovEval_eq_on_unitCube hf

/-- Global-continuity specialization of Lemma 4.1 (`\label{lemma:KART}`, `arxiv.tex:310-317`). -/
theorem exists_kolmogorov_arnold_representation_continuous {d : ℕ} {f : (Fin d → ℝ) → ℝ}
    (hf : Continuous f) :
    ∃ (Φ : Fin (2 * d + 1) → ℝ → ℝ) (φ : Fin (2 * d + 1) → Fin d → ℝ → ℝ),
      (∀ q, Continuous (Φ q)) ∧ (∀ q p, Continuous (φ q p)) ∧
      ∀ x : Fin d → ℝ, (∀ p, x p ∈ Icc (0 : ℝ) 1) →
        f x = ∑ q : Fin (2 * d + 1), Φ q (∑ p : Fin d, φ q p (x p)) := by
  simpa only [ContinuousMap.kolmogorovEval_apply] using
    ContinuousMap.exists_kolmogorovEval_eq_of_continuous hf

/-! ### 2. Section 4.3 Lemma 4.3 & Remark 4.4: Univariate Shift-Scale Density -/

/-- The univariate shift-and-scale span $\mathcal{S}$ of a kernel $K : \mathbb{R} \to \mathbb{R}$
(`arxiv.tex` Section 4.3 Lemma 4.3, `arxiv.tex:337-345`, Eq. (7)
`\label{eq:S}`):
$\mathcal{S} = \mathrm{span}\{x \mapsto K((x - c)/\sigma) :
c, \sigma \in \mathbb{R}, \sigma \neq 0\}$. -/
def shiftScaleSpan (K : ℝ → ℝ) : Submodule ℝ (ℝ → ℝ) :=
  Submodule.span ℝ
    {g : ℝ → ℝ | ∃ (c σ : ℝ), σ ≠ 0 ∧ g = fun x ↦ K ((x - c) / σ)}

lemma shiftScaleSpan_def (K : ℝ → ℝ) :
    shiftScaleSpan K =
      Submodule.span ℝ
        {g : ℝ → ℝ | ∃ (c σ : ℝ), σ ≠ 0 ∧ g = fun x ↦ K ((x - c) / σ)} := by
  rfl

/-- The positive-smoothness univariate shift-and-scale span of a kernel
$K : \mathbb{R} \to \mathbb{R}$ corresponding to single-layer 1D RBF expansions
(`arxiv.tex` Section 3.2 Eq. (1), and Section 4.2 (`arxiv.tex:281`),
$\sigma = \exp(\tilde{\sigma}) > 0$):
$\mathcal{S}_+ = \mathrm{span}\{x \mapsto K((x - c)/\sigma) :
c, \sigma \in \mathbb{R}, \sigma > 0\}$. -/
def posShiftScaleSpan (K : ℝ → ℝ) : Submodule ℝ (ℝ → ℝ) :=
  Submodule.span ℝ
    {g : ℝ → ℝ | ∃ (c σ : ℝ), 0 < σ ∧ g = fun x ↦ K ((x - c) / σ)}

lemma posShiftScaleSpan_def (K : ℝ → ℝ) :
    posShiftScaleSpan K =
      Submodule.span ℝ
        {g : ℝ → ℝ | ∃ (c σ : ℝ), 0 < σ ∧ g = fun x ↦ K ((x - c) / σ)} := by
  rfl

/-- Every element of `shiftScaleSpan K` is continuous when `K` is continuous. -/
theorem continuous_of_mem_shiftScaleSpan {K : ℝ → ℝ} (hK : Continuous K) {g : ℝ → ℝ}
    (hg : g ∈ shiftScaleSpan K) : Continuous g := by
  rw [shiftScaleSpan_def] at hg
  induction hg using Submodule.span_induction with
  | mem _ h =>
    rcases h with ⟨c, σ, _, rfl⟩
    exact hK.comp ((continuous_id.sub continuous_const).div_const σ)
  | zero => exact continuous_zero
  | add _ _ _ _ h1 h2 => exact h1.add h2
  | smul c _ _ ih => exact continuous_const.smul ih

/-- Every positive-scale RBF span is a submodule of the nonzero-scale span $\mathcal{S}$. -/
theorem posShiftScaleSpan_le_shiftScaleSpan (K : ℝ → ℝ) :
    posShiftScaleSpan K ≤ shiftScaleSpan K :=
  Submodule.span_mono fun _ ⟨c, σ, hσ, hg⟩ ↦ ⟨c, σ, hσ.ne', hg⟩

/-- Every element of `posShiftScaleSpan K` is continuous when `K` is continuous. -/
theorem continuous_of_mem_posShiftScaleSpan {K : ℝ → ℝ} (hK : Continuous K) {g : ℝ → ℝ}
    (hg : g ∈ posShiftScaleSpan K) : Continuous g :=
  continuous_of_mem_shiftScaleSpan hK (posShiftScaleSpan_le_shiftScaleSpan K hg)

/-- For any even kernel $K$ ($K(-t) = K(t)$), `posShiftScaleSpan K` coincides with
`shiftScaleSpan K`. -/
theorem posShiftScaleSpan_eq_shiftScaleSpan_of_even {K : ℝ → ℝ} (heven : ∀ t : ℝ, K (-t) = K t) :
    posShiftScaleSpan K = shiftScaleSpan K := by
  refine le_antisymm (posShiftScaleSpan_le_shiftScaleSpan K) (Submodule.span_mono ?_)
  rintro _ ⟨c, σ, hσ, rfl⟩
  rcases lt_or_gt_of_ne hσ with hlt | hgt
  · refine ⟨c, -σ, neg_pos.mpr hlt, funext fun x ↦ ?_⟩
    rw [div_neg, heven]
  · exact ⟨c, σ, hgt, rfl⟩

/-- **Remark 4.4 (`arxiv.tex:347-354`) deduction of Sufficiency in Lemma 4.3
(`arxiv.tex:337-345`) from Theorem 4.2 ($n = 1$)**: for any continuous non-polynomial kernel
$K : \mathbb{R} \to \mathbb{R}$ and any compact interval $[a, b] \subset \mathbb{R}$, the
shift-and-scale span $\mathcal{S} = \mathrm{shiftScaleSpan}(K)$ is uniformly dense in
$C([a, b])$. -/
theorem leshno_shiftScaleSpan_dense_of_not_polynomial {K : ℝ → ℝ} (hK : Continuous K)
    (hnp : ¬ ∃ P : Polynomial ℝ, ∀ t : ℝ, K t = P.eval t)
    (a b : ℝ) {f : ℝ → ℝ} (hf : ContinuousOn f (Icc a b)) {ε : ℝ} (hε : 0 < ε) :
    ∃ g ∈ shiftScaleSpan K, ∀ x ∈ Icc a b, |f x - g x| < ε := by
  have hridge_approx : ∀ (w θ : ℝ) {η : ℝ}, 0 < η →
      ∃ g ∈ shiftScaleSpan K, ∀ x ∈ Icc a b, |g x - K (w * x - θ)| < η := by
    intro w θ η hη
    rcases ne_or_eq w 0 with hw | rfl
    · refine ⟨fun x ↦ K ((x - θ / w) / w⁻¹),
        Submodule.subset_span ⟨θ / w, w⁻¹, inv_ne_zero hw, rfl⟩, fun x _ ↦ ?_⟩
      have heq : (x - θ / w) / w⁻¹ = w * x - θ := by field_simp [hw]
      dsimp only
      rw [heq, sub_self, abs_zero]
      exact hη
    · obtain ⟨δ, hδpos, hδ⟩ :=
        Metric.continuousAt_iff.mp (hK.continuousAt (x := -θ)) η hη
      let M : ℝ := max (|a| + 1) (|b| + 1)
      have hM_pos : 0 < M := lt_max_of_lt_left (by positivity)
      let σ : ℝ := M / (δ / 2)
      have hσ_pos : 0 < σ := div_pos hM_pos (half_pos hδpos)
      let c : ℝ := σ * θ
      refine ⟨fun x ↦ K ((x - c) / σ),
        Submodule.subset_span ⟨c, σ, hσ_pos.ne', rfl⟩, fun x hx ↦ ?_⟩
      have hx_le : |x| < M := by
        rcases abs_cases x with ⟨h1, _⟩ | ⟨h1, _⟩
        · have hxb : x < |b| + 1 :=
            hx.2.trans_lt (lt_of_le_of_lt (le_abs_self b) (lt_add_one |b|))
          exact (h1 ▸ hxb).trans_le (le_max_right _ _)
        · have hxa : -x < |a| + 1 := by
            have := neg_le_neg hx.1
            exact this.trans_lt (lt_of_le_of_lt (neg_le_abs a) (lt_add_one |a|))
          exact (h1 ▸ hxa).trans_le (le_max_left _ _)
      have hdist : dist ((x - c) / σ) (-θ) < δ := by
        rw [Real.dist_eq]
        have hdiv : (x - c) / σ - -θ = x / σ := by
          dsimp [c]; field_simp [hσ_pos.ne']; ring
        rw [hdiv, abs_div, abs_of_pos hσ_pos]
        calc
          |x| / σ < M / σ := div_lt_div_of_pos_right hx_le hσ_pos
          _ = δ / 2 := by dsimp [σ]; field_simp [hM_pos.ne', hδpos.ne']
          _ < δ := half_lt_self hδpos
      have hK_lt := hδ hdist
      simpa [Real.dist_eq, zero_mul, zero_sub] using hK_lt
  have hspan_approx : ∀ u ∈ ridgeSpan 1 K, ∀ {η : ℝ}, 0 < η →
      ∃ g ∈ shiftScaleSpan K, ∀ x ∈ Icc a b, |g x - u (fun _ ↦ x)| < η := by
    intro u hu
    rw [ridgeSpan_def] at hu
    induction hu using Submodule.span_induction with
    | mem _ h =>
      rcases h with ⟨w, θ, rfl⟩
      intro η hη
      simpa using hridge_approx (w 0) θ hη
    | zero =>
      intro η hη
      exact ⟨0, Submodule.zero_mem _, fun x _ ↦ by simpa using hη⟩
    | add u₁ u₂ _ _ ih₁ ih₂ =>
      intro η hη
      obtain ⟨g₁, hg₁, h1⟩ := ih₁ (half_pos hη)
      obtain ⟨g₂, hg₂, h2⟩ := ih₂ (half_pos hη)
      refine ⟨g₁ + g₂, Submodule.add_mem _ hg₁ hg₂, fun x hx ↦ ?_⟩
      have hsplit : (g₁ + g₂) x - (u₁ + u₂) (fun _ ↦ x) =
          (g₁ x - u₁ (fun _ ↦ x)) + (g₂ x - u₂ (fun _ ↦ x)) := by simp [Pi.add_apply]; ring
      rw [hsplit]
      exact (abs_add_le _ _).trans_lt (by linarith [h1 x hx, h2 x hx])
    | smul c u₀ _ ih =>
      intro η hη
      have hcden : 0 < |c| + 1 := by positivity
      obtain ⟨g₀, hg₀, h0⟩ := ih (div_pos hη hcden)
      refine ⟨c • g₀, Submodule.smul_mem _ c hg₀, fun x hx ↦ ?_⟩
      have hsplit : (c • g₀) x - (c • u₀) (fun _ ↦ x) = c * (g₀ x - u₀ (fun _ ↦ x)) := by
        simp [Pi.smul_apply, smul_eq_mul]; ring
      rw [hsplit, abs_mul]
      calc
        |c| * |g₀ x - u₀ (fun _ ↦ x)|
          ≤ |c| * (η / (|c| + 1)) := mul_le_mul_of_nonneg_left (h0 x hx).le (abs_nonneg c)
        _ < (|c| + 1) * (η / (|c| + 1)) :=
          mul_lt_mul_of_pos_right (lt_add_one |c|) (div_pos hη hcden)
        _ = η := mul_div_cancel₀ η hcden.ne'
  let ι : ℝ → (Fin 1 → ℝ) := fun x _ ↦ x
  have hι_cont : Continuous ι := by dsimp [ι]; fun_prop
  let f₁ : (Fin 1 → ℝ) → ℝ := fun y ↦ f (y 0)
  have hf₁ : ContinuousOn f₁ (ι '' Icc a b) := by
    refine hf.comp (continuous_apply 0).continuousOn ?_
    rintro _ ⟨x, hx, rfl⟩
    exact hx
  obtain ⟨u, hu, hu_approx⟩ := pinkus_ridgeSpan_dense_of_not_polynomial (n := 1) hK hnp
    (isCompact_Icc.image hι_cont) hf₁ (half_pos hε)
  obtain ⟨g, hg, hg_approx⟩ := hspan_approx u hu (half_pos hε)
  refine ⟨g, hg, fun x hx ↦ ?_⟩
  have h1 : |f x - u (fun _ ↦ x)| < ε / 2 := by
    simpa [f₁, ι] using hu_approx (ι x) (mem_image_of_mem ι hx)
  have h2 : |u (fun _ ↦ x) - g x| < ε / 2 := by
    rw [abs_sub_comm]
    exact hg_approx x hx
  have htri : |f x - g x| ≤ |f x - u (fun _ ↦ x)| + |u (fun _ ↦ x) - g x| :=
    abs_sub_le (f x) (u (fun _ ↦ x)) (g x)
  linarith

/-- **Univariate Shift-Scale Density Lemma — Fixed Non-Degenerate Interval Form**:
for any continuous kernel $K : \mathbb{R} \to \mathbb{R}$ and any non-degenerate compact interval
$[a, b] \subset \mathbb{R}$ ($a < b$), `shiftScaleSpan K` is uniformly dense in $C([a, b])$ if and
only if $K$ is not a polynomial. -/
theorem leshno_shiftScaleSpan_dense_iff_not_polynomial {K : ℝ → ℝ} (hK : Continuous K)
    {a b : ℝ} (hab : a < b) :
    (∀ f : ℝ → ℝ, ContinuousOn f (Icc a b) → ∀ ε > 0,
      ∃ g ∈ shiftScaleSpan K, ∀ x ∈ Icc a b, |f x - g x| < ε) ↔
      ¬ ∃ P : Polynomial ℝ, ∀ t : ℝ, K t = P.eval t := by
  refine ⟨fun hdense hP ↦ ?_, fun hnp f hf ε hε ↦
    leshno_shiftScaleSpan_dense_of_not_polynomial hK hnp a b hf hε⟩
  have hsub : shiftScaleSpan K ≤
      Submodule.span ℝ {g : ℝ → ℝ | ∃ w θ : ℝ, g = fun t ↦ K (w * t - θ)} := by
    refine Submodule.span_mono ?_
    rintro _ ⟨c, σ, _, rfl⟩
    refine ⟨σ⁻¹, c / σ, funext fun t ↦ ?_⟩
    congr 1; ring
  exact not_dense_Icc_of_polynomial hP hab fun f hf ε hε ↦ by
    obtain ⟨g, hg, happrox⟩ := hdense f hf ε hε
    exact ⟨g, hsub hg, happrox⟩

/-- **Univariate Shift-Scale Density Lemma — Verbatim Quantified-Interval Form**
(`arxiv.tex` Section 4.3 Lemma 4.3, `arxiv.tex:337-345`, Eq. (7)
`\label{eq:S}`; Leshno et al. 1993, *Neural Networks* **6**(6), 861–867):
for any continuous function $K : \mathbb{R} \to \mathbb{R}$, the shift-and-scale span
$\mathcal{S} = \mathrm{span}\{K((x - c)/\sigma) : c, \sigma \in \mathbb{R}, \sigma \neq 0\}$
is uniformly dense in $C([a, b])$ for every compact interval $[a, b] \subset \mathbb{R}$ if and
only if $K$ is not a polynomial. -/
theorem leshno_shiftScaleSpan_dense_all_intervals_iff_not_polynomial
    {K : ℝ → ℝ} (hK : Continuous K) :
    (∀ (a b : ℝ), ∀ f : ℝ → ℝ, ContinuousOn f (Icc a b) → ∀ ε > 0,
      ∃ g ∈ shiftScaleSpan K, ∀ x ∈ Icc a b, |f x - g x| < ε) ↔
      ¬ ∃ P : Polynomial ℝ, ∀ t : ℝ, K t = P.eval t := by
  refine ⟨fun hdense ↦ (leshno_shiftScaleSpan_dense_iff_not_polynomial hK zero_lt_one).mp
      (hdense 0 1),
    fun hnp a b f hf ε hε ↦ leshno_shiftScaleSpan_dense_of_not_polynomial hK hnp a b hf hε⟩

/-- **Univariate Shift-Scale Density Lemma in the Banach space `C(Icc a b, ℝ)`** (`arxiv.tex`
Section 4.3 Lemma 4.3, `arxiv.tex:337-345`, Eq. (7) `\label{eq:S}`):
for any continuous kernel $K : \mathbb{R} \to \mathbb{R}$ and any non-degenerate compact interval
$[a, b]$ ($a < b$), `shiftScaleSpan K` (restricted to $[a, b]$) is dense in `C(Icc a b, ℝ)` under
the supremum norm `‖f - g‖ < ε` if and only if $K$ is not a polynomial. -/
theorem leshno_shiftScaleSpan_dense_continuousMap_iff_not_polynomial {K : ℝ → ℝ}
    (hK : Continuous K) {a b : ℝ} (hab : a < b) :
    (∀ f : C(Icc a b, ℝ), ∀ ε > 0,
      ∃ g ∈ shiftScaleSpan K, ∃ gC : C(Icc a b, ℝ),
        (∀ x : Icc a b, gC x = g x) ∧ ‖f - gC‖ < ε) ↔
      ¬ ∃ P : Polynomial ℝ, ∀ t : ℝ, K t = P.eval t := by
  rw [← leshno_shiftScaleSpan_dense_iff_not_polynomial hK hab]
  refine ⟨fun hdense f hf ε hε ↦ ?_, fun hdense f ε hε ↦ ?_⟩
  · let fC : C(Icc a b, ℝ) :=
      ⟨(Icc a b).domRestrict f, continuousOn_iff_continuous_domRestrict.mp hf⟩
    obtain ⟨g, hg, gC, hgC, hnorm⟩ := hdense fC ε hε
    refine ⟨g, hg, fun x hx ↦ ?_⟩
    have hlt := (ContinuousMap.norm_lt_iff (fC - gC) hε).mp hnorm ⟨x, hx⟩
    simpa [fC, hgC ⟨x, hx⟩, Real.norm_eq_abs] using hlt
  · let ext_f : ℝ → ℝ := fun x ↦ f (Set.projIcc a b hab.le x)
    have hext : Continuous ext_f := f.continuous.comp continuous_projIcc
    obtain ⟨g, hg, happrox⟩ := hdense ext_f hext.continuousOn ε hε
    have hg_cont : Continuous (fun x : Icc a b ↦ g x) :=
      (continuous_of_mem_shiftScaleSpan hK hg).comp continuous_subtype_val
    let gC : C(Icc a b, ℝ) := ⟨fun x ↦ g x, hg_cont⟩
    refine ⟨g, hg, gC, fun _ ↦ rfl, ?_⟩
    rw [ContinuousMap.norm_lt_iff (f - gC) hε]
    intro x
    have hx_eq : ext_f x = f x := by
      dsimp [ext_f]
      congr 1
      exact Set.projIcc_of_mem hab.le x.2
    have h1 := happrox x x.2
    rw [hx_eq] at h1
    simpa [gC, Real.norm_eq_abs] using h1

/-- For any continuous, even, non-polynomial kernel $K : \mathbb{R} \to \mathbb{R}$, the
positive-scale span `posShiftScaleSpan K` is uniformly dense in $C([a, b])$ on every compact
interval $[a, b] \subset \mathbb{R}$. -/
theorem leshno_posShiftScaleSpan_dense_of_even_of_not_polynomial {K : ℝ → ℝ}
    (hK : Continuous K) (heven : ∀ t : ℝ, K (-t) = K t)
    (hnp : ¬ ∃ P : Polynomial ℝ, ∀ t : ℝ, K t = P.eval t)
    (a b : ℝ) {f : ℝ → ℝ} (hf : ContinuousOn f (Icc a b)) {ε : ℝ} (hε : 0 < ε) :
    ∃ g ∈ posShiftScaleSpan K, ∀ x ∈ Icc a b, |f x - g x| < ε := by
  rw [posShiftScaleSpan_eq_shiftScaleSpan_of_even heven]
  exact leshno_shiftScaleSpan_dense_of_not_polynomial hK hnp a b hf hε

/-! ### 3. Section 4.3 Theorem 4.5 & Appendix A: Universal Approximation of NP-KAN -/

/-- **Universal Approximation Theorem for Non-Polynomial KAN (NP-KAN)**
(`arxiv.tex` Section 4.3 Theorem 4.5, `arxiv.tex:359-389`, Eqs. (8)–(9)
`\label{eq:f-g}`, proved step-by-step following Appendix A, `arxiv.tex:1038-1106`):
let $K : \mathbb{R} \to \mathbb{R}$ be a continuous, non-polynomial kernel. For every continuous
function $f : [0, 1]^d \to \mathbb{R}$ and every $\varepsilon > 0$, there exist $2d + 1$ outer
univariate functions $\widehat{\Phi}^{(q)} \in \mathcal{S} = \mathrm{shiftScaleSpan}(K)$ and
$d(2d + 1)$ inner univariate functions
$\widehat{\phi}^{(p,q)} \in \mathcal{S} = \mathrm{shiftScaleSpan}(K)$ such that the NP-KAN network
$g(x_1, \dots, x_d) = \sum_{q=1}^{2d+1}
  \widehat{\Phi}^{(q)}\left(\sum_{p=1}^d \widehat{\phi}^{(p,q)}(x_p)\right)$
satisfies $|f(x) - g(x)| < \varepsilon$ for all $x \in [0, 1]^d$. -/
theorem exists_npKan_uniform_approx {d : ℕ} {K : ℝ → ℝ} (hK : Continuous K)
    (hnp : ¬ ∃ P : Polynomial ℝ, ∀ t : ℝ, K t = P.eval t)
    {f : (Fin d → ℝ) → ℝ} (hf : ContinuousOn f {x : Fin d → ℝ | ∀ p, x p ∈ Icc (0 : ℝ) 1})
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (Φ_hat : Fin (2 * d + 1) → ℝ → ℝ) (φ_hat : Fin (2 * d + 1) → Fin d → ℝ → ℝ),
      (∀ q, Φ_hat q ∈ shiftScaleSpan K) ∧
      (∀ q p, φ_hat q p ∈ shiftScaleSpan K) ∧
      ∀ x : Fin d → ℝ, (∀ p, x p ∈ Icc (0 : ℝ) 1) →
        |f x - ∑ q : Fin (2 * d + 1), Φ_hat q (∑ p : Fin d, φ_hat q p (x p))| < ε := by
  -- Step 1 (Appendix A, arxiv.tex:1042-1046): Kolmogorov–Arnold representation (Lemma 4.1)
  obtain ⟨Φ, φ, hΦ, hφ, hfeq⟩ := exists_kolmogorov_arnold_representation hf
  let U : Set (Fin d → ℝ) := Set.pi Set.univ fun _ ↦ Icc (0 : ℝ) 1
  have hU_compact : IsCompact U := isCompact_univ_pi fun _ ↦ isCompact_Icc
  let Q : ℝ := 2 * (d : ℝ) + 1
  have hQ_pos : 0 < Q := by positivity
  let η : ℝ := ε / (2 * Q)
  have hη_pos : 0 < η := div_pos hε (by positivity)
  -- Step 2 (Appendix A, arxiv.tex:1048-1099): per-branch outer/inner Leshno & Heine–Cantor
  let S (q : Fin (2 * d + 1)) (x : Fin d → ℝ) : ℝ := ∑ p : Fin d, φ q p (x p)
  have hbranch (q : Fin (2 * d + 1)) :
      ∃ (Φ_q : ℝ → ℝ) (φ_q : Fin d → ℝ → ℝ),
        Φ_q ∈ shiftScaleSpan K ∧ (∀ p, φ_q p ∈ shiftScaleSpan K) ∧
        ∀ x : Fin d → ℝ, (∀ p, x p ∈ Icc (0 : ℝ) 1) →
          |Φ q (S q x) - Φ_q (∑ p : Fin d, φ_q p (x p))| < ε / Q := by
    have hS_cont : Continuous (S q) :=
      continuous_sum_real Finset.univ fun p _ ↦ (hφ q p).comp (continuous_apply p)
    obtain ⟨R, hR⟩ := (hU_compact.image hS_cont).isBounded.subset_closedBall (0 : ℝ)
    let B : ℝ := max R 0 + 1
    -- Heine–Cantor uniform continuity (`\label{eq:unif_cont}`, `arxiv.tex:1055-1060`)
    have huc : UniformContinuousOn (Φ q) (Icc (-B) B) :=
      isCompact_Icc.uniformContinuousOn_of_continuous (hΦ q).continuousOn
    obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.uniformContinuousOn_iff.mp huc η hη_pos
    let δ : ℝ := min δ₀ 1
    have hδ_pos : 0 < δ := lt_min hδ₀_pos one_pos
    have hδ_le_δ₀ : δ ≤ δ₀ := min_le_left _ _
    have hδ_le_one : δ ≤ 1 := min_le_right _ _
    -- Inner univariate Leshno approximation (`\label{eq:inner_approx}`, `arxiv.tex:1061-1065`)
    have hd1_pos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
    choose φ_q hφ_q_mem hφ_q_err using fun p : Fin d ↦
      leshno_shiftScaleSpan_dense_of_not_polynomial hK hnp 0 1 (hφ q p).continuousOn
        (div_pos hδ_pos hd1_pos)
    -- Outer univariate Leshno approximation (`\label{eq:outer_approx_val}`, `arxiv.tex:1086-1090`)
    obtain ⟨Φ_q, hΦ_q_mem, hΦ_q_err⟩ :=
      leshno_shiftScaleSpan_dense_of_not_polynomial hK hnp (-B) B (hΦ q).continuousOn hη_pos
    refine ⟨Φ_q, φ_q, hΦ_q_mem, hφ_q_mem, fun x hx ↦ ?_⟩
    have hxU : x ∈ U := fun p _ ↦ hx p
    have hSx_le : |S q x| ≤ max R 0 := by
      have hmem : S q x ∈ Metric.closedBall (0 : ℝ) R := hR (mem_image_of_mem (S q) hxU)
      exact (by simpa [Real.dist_eq] using hmem : |S q x| ≤ R).trans (le_max_left R 0)
    have hSx_Icc : S q x ∈ Icc (-B) B := by
      have hlt : |S q x| ≤ B := by dsimp [B]; linarith
      exact abs_le.mp hlt
    let S_hat_x : ℝ := ∑ p : Fin d, φ_q p (x p)
    have hdiff_S : |S q x - S_hat_x| < δ := by
      have hsum_le : |S q x - S_hat_x| ≤ ∑ p : Fin d, |φ q p (x p) - φ_q p (x p)| := by
        dsimp [S, S_hat_x]
        rw [← Finset.sum_sub_distrib]
        exact Finset.abs_sum_le_sum_abs _ _
      have hsum_bound : ∑ p : Fin d, |φ q p (x p) - φ_q p (x p)| ≤
          ∑ _p : Fin d, δ / ((d : ℝ) + 1) :=
        Finset.sum_le_sum fun p _ ↦ (hφ_q_err p (x p) (hx p)).le
      have hcard : (∑ _p : Fin d, δ / ((d : ℝ) + 1)) < δ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        calc
          (d : ℝ) * (δ / ((d : ℝ) + 1))
            < ((d : ℝ) + 1) * (δ / ((d : ℝ) + 1)) :=
              mul_lt_mul_of_pos_right (lt_add_one (d : ℝ)) (div_pos hδ_pos hd1_pos)
          _ = δ := mul_div_cancel₀ δ hd1_pos.ne'
      exact (hsum_le.trans hsum_bound).trans_lt hcard
    have hShat_Icc : S_hat_x ∈ Icc (-B) B := by
      have habs : |S_hat_x| ≤ B := by
        have htri : |S_hat_x| ≤ |S q x - S_hat_x| + |S q x| := by
          simpa [abs_sub_comm] using abs_sub_le S_hat_x (S q x) 0
        dsimp [B]
        linarith
      exact abs_le.mp habs
    -- Estimate `\label{eq:inner_approx_val}` (`arxiv.tex:1078-1082`)
    have hinner_val : |Φ q (S q x) - Φ q S_hat_x| < η := by
      have hdist : dist (S q x) S_hat_x < δ₀ := by
        rw [Real.dist_eq]
        exact hdiff_S.trans_le hδ_le_δ₀
      simpa [Real.dist_eq] using hδ₀ (S q x) hSx_Icc S_hat_x hShat_Icc hdist
    -- Estimate `\label{eq:outer_approx_val}` (`arxiv.tex:1088-1090`)
    have houter_val : |Φ q S_hat_x - Φ_q S_hat_x| < η := hΦ_q_err S_hat_x hShat_Icc
    have htri : |Φ q (S q x) - Φ_q S_hat_x| ≤
        |Φ q (S q x) - Φ q S_hat_x| + |Φ q S_hat_x - Φ_q S_hat_x| :=
      abs_sub_le _ _ _
    have htwo_η : η + η = ε / Q := by
      dsimp [η]
      field_simp [hQ_pos.ne']
      ring
    linarith
  choose Φ_hat φ_hat hΦ_hat hφ_hat hbranch_lt using hbranch
  -- Step 3 (Appendix A, arxiv.tex:1100-1105): sum over $q = 1, \dots, 2d + 1$
  refine ⟨Φ_hat, φ_hat, hΦ_hat, hφ_hat, fun x hx ↦ ?_⟩
  rw [hfeq x hx]
  have hsum_le :
      |(∑ q : Fin (2 * d + 1), Φ q (∑ p : Fin d, φ q p (x p))) -
          ∑ q : Fin (2 * d + 1), Φ_hat q (∑ p : Fin d, φ_hat q p (x p))| ≤
        ∑ q : Fin (2 * d + 1),
          |Φ q (S q x) - Φ_hat q (∑ p : Fin d, φ_hat q p (x p))| := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.abs_sum_le_sum_abs _ _
  have hne : (Finset.univ : Finset (Fin (2 * d + 1))).Nonempty :=
    ⟨⟨0, Nat.succ_pos _⟩, Finset.mem_univ _⟩
  have hsum_lt :
      (∑ q : Fin (2 * d + 1), |Φ q (S q x) - Φ_hat q (∑ p : Fin d, φ_hat q p (x p))|) <
        ∑ _q : Fin (2 * d + 1), ε / Q :=
    Finset.sum_lt_sum_of_nonempty hne fun q _ ↦ hbranch_lt q x hx
  have hsum_eq : (∑ _q : Fin (2 * d + 1), ε / Q) = ε := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hcast : ((2 * d + 1 : ℕ) : ℝ) = Q := by dsimp [Q]; push_cast; ring
    rw [hcast, mul_div_cancel₀ ε hQ_pos.ne']
  linarith

/-- **Counterexample for the unthickened domain in the proof of Theorem 4.5 (Appendix A,
`arxiv.tex:1054-1082`)**: even for
$d = 1$ with exact constant inner function $\phi = 0$ (whose exact image is $I_q = \{0\}$), an
inner approximant $\widehat{\phi} \in \mathrm{shiftScaleSpan}(K)$ uniformly within $\delta > 0$
of $\phi$ on $[0, 1]$ can take values strictly outside $I_q$. -/
theorem exists_perturbed_innerSum_not_mem_image {K : ℝ → ℝ} (hK : Continuous K)
    (hnp : ¬ ∃ P : Polynomial ℝ, ∀ t : ℝ, K t = P.eval t) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (φ_hat : ℝ → ℝ),
      φ_hat ∈ shiftScaleSpan K ∧
      (∀ t ∈ Icc (0 : ℝ) 1, |0 - φ_hat t| < δ) ∧
      φ_hat 0 ∉ ((fun _ : ℝ ↦ (0 : ℝ)) '' Icc (0 : ℝ) 1) := by
  obtain ⟨φ_hat, hmem, happrox⟩ :=
    leshno_shiftScaleSpan_dense_of_not_polynomial hK hnp 0 1
      (continuous_const (y := δ / 2)).continuousOn (half_pos hδ)
  refine ⟨φ_hat, hmem, fun t ht ↦ ?_, fun h0 ↦ ?_⟩
  · have ht_err : |δ / 2 - φ_hat t| < δ / 2 := happrox t ht
    have htri : |φ_hat t| ≤ |φ_hat t - δ / 2| + |δ / 2| := by
      simpa using abs_sub_le (φ_hat t) (δ / 2) 0
    rw [abs_sub_comm, abs_of_pos (half_pos hδ)] at htri
    rw [zero_sub, abs_neg]
    linarith
  · rcases h0 with ⟨_, _, hzero⟩
    have h0_err : |δ / 2 - φ_hat 0| < δ / 2 := happrox 0 ⟨le_rfl, zero_le_one⟩
    rw [← hzero, sub_zero, abs_of_pos (half_pos hδ)] at h0_err
    exact lt_irrefl (δ / 2) h0_err

/-- Global-continuity specialization of Theorem 4.5 (`\label{thm:np-kan}`, `arxiv.tex:359-389`). -/
theorem exists_npKan_uniform_approx_of_continuous {d : ℕ} {K : ℝ → ℝ} (hK : Continuous K)
    (hnp : ¬ ∃ P : Polynomial ℝ, ∀ t : ℝ, K t = P.eval t)
    {f : (Fin d → ℝ) → ℝ} (hf : Continuous f) {ε : ℝ} (hε : 0 < ε) :
    ∃ (Φ_hat : Fin (2 * d + 1) → ℝ → ℝ) (φ_hat : Fin (2 * d + 1) → Fin d → ℝ → ℝ),
      (∀ q, Φ_hat q ∈ shiftScaleSpan K) ∧
      (∀ q p, φ_hat q p ∈ shiftScaleSpan K) ∧
      ∀ x : Fin d → ℝ, (∀ p, x p ∈ Icc (0 : ℝ) 1) →
        |f x - ∑ q : Fin (2 * d + 1), Φ_hat q (∑ p : Fin d, φ_hat q p (x p))| < ε :=
  exists_npKan_uniform_approx hK hnp hf.continuousOn hε

/-- **Theorem 4.5 (`\label{thm:np-kan}`, Eqs. (8)–(9) `\label{eq:f-g}`, `arxiv.tex:359-389`,
Banach-Space Supremum Norm Form on `C(Fin d → unitInterval, ℝ)`)**:
for any continuous, non-polynomial kernel $K : \mathbb{R} \to \mathbb{R}$, any $f \in C([0, 1]^d)$,
and any $\varepsilon > 0$, there exist $\widehat{\Phi}^{(q)}, \widehat{\phi}^{(p,q)} \in
\mathrm{shiftScaleSpan}(K)$ defining $g \in C([0, 1]^d)$ with $\|f - g\|_{C([0,1]^d)} <
\varepsilon$. -/
theorem exists_npKan_norm_sub_lt {d : ℕ} {K : ℝ → ℝ} (hK : Continuous K)
    (hnp : ¬ ∃ P : Polynomial ℝ, ∀ t : ℝ, K t = P.eval t)
    (f : C(Fin d → unitInterval, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (Φ_hat : Fin (2 * d + 1) → ℝ → ℝ) (φ_hat : Fin (2 * d + 1) → Fin d → ℝ → ℝ)
      (g : C(Fin d → unitInterval, ℝ)),
      (∀ q, Φ_hat q ∈ shiftScaleSpan K) ∧
      (∀ q p, φ_hat q p ∈ shiftScaleSpan K) ∧
      (∀ y : Fin d → unitInterval,
        g y = ∑ q : Fin (2 * d + 1), Φ_hat q (∑ p : Fin d, φ_hat q p (y p))) ∧
      ‖f - g‖ < ε := by
  let ext_f : (Fin d → ℝ) → ℝ := fun x ↦ f (fun p ↦ Set.projIcc (0 : ℝ) 1 zero_le_one (x p))
  have hext_cont : Continuous ext_f :=
    f.continuous.comp (continuous_pi fun p ↦ continuous_projIcc.comp (continuous_apply p))
  obtain ⟨Φ_hat, φ_hat, hΦ_hat, hφ_hat, happrox⟩ :=
    exists_npKan_uniform_approx_of_continuous hK hnp hext_cont hε
  have hg_cont : Continuous (fun y : Fin d → unitInterval ↦
      ∑ q : Fin (2 * d + 1), Φ_hat q (∑ p : Fin d, φ_hat q p (y p))) := by
    refine continuous_sum_real Finset.univ fun q _ ↦
      (continuous_of_mem_shiftScaleSpan hK (hΦ_hat q)).comp ?_
    refine continuous_sum_real Finset.univ fun p _ ↦
      (continuous_of_mem_shiftScaleSpan hK (hφ_hat q p)).comp ?_
    exact continuous_subtype_val.comp (continuous_apply p)
  let g : C(Fin d → unitInterval, ℝ) :=
    ⟨fun y ↦ ∑ q : Fin (2 * d + 1), Φ_hat q (∑ p : Fin d, φ_hat q p (y p)), hg_cont⟩
  refine ⟨Φ_hat, φ_hat, g, hΦ_hat, hφ_hat, fun _ ↦ rfl, ?_⟩
  rw [ContinuousMap.norm_lt_iff (f - g) hε]
  intro y
  have hy_eq : ext_f (fun p ↦ (y p : ℝ)) = f y := by
    dsimp [ext_f]
    congr 1
    ext p
    exact congrArg Subtype.val (Set.projIcc_of_mem zero_le_one (y p).2)
  have h1 := happrox (fun p ↦ (y p : ℝ)) (fun p ↦ (y p).2)
  rw [hy_eq] at h1
  simpa [g, Real.norm_eq_abs] using h1

end Papers.arxiv_2601_07760
