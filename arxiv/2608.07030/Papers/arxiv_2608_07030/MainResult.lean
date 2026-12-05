module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. A. Perelmuter, "A short note on Meyers'
   theorem", arXiv:2608.07030, https://arxiv.org/abs/2608.07030. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.MeyersRegularity
public import Papers.arxiv_2608_07030.Interpolation
public import Papers.arxiv_2608_07030.RieszBounds

/-!
# Main Result: Improved Dimension-Free Meyers Interval

Following the whole-space reduction $\Omega = \mathbb{R}^d$ fixed at line 59 of
`MeyersImprove.tex` (after the abstract and lines 34--57 introduce the Dirichlet problem on
bounded $C^2$ domains), this module assembles the results of M. A. Perelmuter, *"A short note on
Meyers' theorem"* (`arXiv:2608.07030`), combining the Riesz tensor bounds (`RieszBounds`), the
Riesz--Thorin interpolation estimates (`Interpolation`), and the Iwaniec--Sbordone whole-space
Meyers regularity criterion (`PaperLib.Analysis.PDE.MeyersRegularity`).

Main declarations in `namespace Papers.arxiv_2608_07030`:
* `MeyersIntervalConjecture`: Conjecture 1, predicting the optimal whole-space
  Meyers interval $(2K/(K+1), 2K/(K-1))$.
* `rieszReflection_L2_isometry`, `rieszReflection_opNorm_two`: $L^2$-isometry of
  $\mathbf{T} = \mathbf{I} + 2(\mathcal{R} \otimes \mathcal{R})$ (Section 1).
* `iwaniecSbordone_meyers_criterion`: the Iwaniec--Sbordone criterion `\eqref{KBound}`
  ($\|\mathbf{T}\|_{p,p} < (K+1)/(K-1) \implies p$ is a Meyers exponent), proved unconditionally
  under standard Lean axioms.
* `lemma1_rieszReflection_bound`: Lemma 1, deriving
  $\|\mathbf{T}\|_{p,p} \le \frac{13}{5}(p^* - 2) + 1$ unconditionally under standard Lean axioms.
* `theorem1_meyers_interval`, `theorem1_gradient_estimate`, `theorem1_higher_integrability`:
  Theorem 1, showing unconditionally under standard Lean axioms that the
  whole-space Meyers interval contains
  $\bigl(\frac{26K - 16}{13K - 3}, \frac{26K - 16}{13K - 13}\bigr)$.
* `remark1_bound_lt_ellipticRatio_iff`, `remark2_rieszReflection_interpol_255`,
  `remark2_meyers_interval`: Remark 1 algebraic threshold equivalence for `\eqref{ISpK}` (using
  the duality-repaired $7p^* - 13$ bound; see `README.md`) and Remark 2 (refined constant
  $2.55 = 51/20$), proved unconditionally under standard Lean axioms.
* `perelmuter_interval_strict_improvement`: strict containment of the Iwaniec--Sbordone interval
  `\eqref{ISpK}` inside the interval of Theorem 1, and of Theorem 1 inside the conjectured optimal
  interval.
* `exists_nontrivial_weakDivSolution`: non-vacuity witness with a genuinely anisotropic symmetric
  $K$-elliptic coefficient field and nontrivial $W^{1,p}$ weak solution.
-/

public section

noncomputable section

namespace Papers.arxiv_2608_07030

open MeasureTheory TopologicalSpace
open scoped ENNReal NNReal

/-! ### Section 1 recalls: Conjecture 1, $L^2$-isometry, and `\eqref{KBound}` -/

/-- **Conjecture 1** of Perelmuter's note (`MeyersImprove.tex`): the optimal
Meyers interval is $\bigl(\frac{2K}{K+1}, \frac{2K}{K-1}\bigr)$. -/
abbrev MeyersIntervalConjecture : Prop :=
  EllipticPDE.MeyersIntervalConjecture

/-- The real Riesz reflection $\mathbf{T} = \mathbf{I} + 2(\mathcal{R} \otimes \mathcal{R})$ is an
isometry on $L^2(\mathbb{R}^d, \mathbb{R}^d)$ (Section 1 of `MeyersImprove.tex`). -/
theorem rieszReflection_L2_isometry (d : ℕ) (hd : 2 ≤ d)
    (hp : (1 : ℝ≥0∞) < 2) (hp_top : (2 : ℝ≥0∞) ≠ ∞)
    (F : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    ‖MeasureTheory.rieszReflectionLp d hd 2 hp hp_top F‖ = ‖F‖ :=
  MeasureTheory.norm_rieszReflectionLp_two_apply d hd hp hp_top F

/-- The $L^2$ operator norm of the real Riesz reflection is $\|\mathbf{T}\|_{2,2} = 1$
(Sections 1--2 of `MeyersImprove.tex`). -/
theorem rieszReflection_opNorm_two (d : ℕ) (hd : 2 ≤ d)
    (hp : (1 : ℝ≥0∞) < 2) (hp_top : (2 : ℝ≥0∞) ≠ ∞) :
    ‖MeasureTheory.rieszReflectionLp d hd 2 hp hp_top‖ = 1 :=
  MeasureTheory.opNorm_rieszReflectionLp_two d hd hp hp_top

/-- **Iwaniec--Sbordone criterion `\eqref{KBound}`** (Section 1 of `MeyersImprove.tex`, citing
Iwaniec--Sbordone 2001, Section 11): if $\|\mathbf{T}\|_{p,p} < \frac{K + 1}{K - 1}$, then $p$
belongs to the Meyers interval for $(d, K)$. Proved unconditionally under standard Lean axioms. -/
theorem iwaniecSbordone_meyers_criterion (d : ℕ) (hd : 2 ≤ d)
    {K : ℝ} (hK : 1 < K) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ∞)
    (hT : ‖MeasureTheory.rieszReflectionLp d hd p hp hp_top‖ < (K + 1) / (K - 1)) :
    EllipticPDE.IsMeyersExponent d K p :=
  EllipticPDE.isMeyersExponent_of_opNorm_rieszReflectionLp_lt d hd hK p hp hp_top hT

/-! ### Private algebraic interval-to-norm-bound conversion -/

private theorem conjugateMax_lt_iff_mem_Ioo {p pK : ℝ} (hp1 : 1 < p) (hpK : 2 < pK) :
    MeasureTheory.conjugateMax p < pK ↔ p ∈ Set.Ioo (pK / (pK - 1)) pK := by
  have hp1_pos : 0 < p - 1 := by linarith
  have hpK1_pos : 0 < pK - 1 := by linarith
  have hqK_lt2 : pK / (pK - 1) < 2 := by
    rw [div_lt_iff₀ hpK1_pos]
    linarith
  by_cases hp2 : 2 ≤ p
  · rw [MeasureTheory.conjugateMax_of_ge_two hp2]
    exact ⟨fun h ↦ ⟨hqK_lt2.trans_le hp2, h⟩, fun h ↦ h.2⟩
  · push Not at hp2
    rw [MeasureTheory.conjugateMax_of_le_two hp1 hp2.le]
    constructor
    · intro h
      have hmul : p < pK * (p - 1) := (div_lt_iff₀ hp1_pos).1 h
      have hlo : pK / (pK - 1) < p := by
        rw [div_lt_iff₀ hpK1_pos]
        linarith
      exact ⟨hlo, hp2.trans hpK⟩
    · intro h
      have hmul : pK < p * (pK - 1) := (div_lt_iff₀ hpK1_pos).1 h.1
      rw [div_lt_iff₀ hp1_pos]
      linarith

private theorem ennreal_one_lt_and_ne_top_of_one_lt_toReal {p : ℝ≥0∞} (h : 1 < p.toReal) :
    1 < p ∧ p ≠ ∞ := by
  have hne : p ≠ ∞ := by
    intro htop
    rw [htop, ENNReal.toReal_top] at h
    linarith
  have hlt : 1 < p := by
    rw [← ENNReal.ofReal_toReal hne, ← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 h
  exact ⟨hlt, hne⟩

private theorem linear_conjugateMax_lt_ellipticRatio_iff {A K p : ℝ}
    (hA : 0 < A) (hK : 1 < K) (hp1 : 1 < p) :
    A * (MeasureTheory.conjugateMax p - 2) + 1 < (K + 1) / (K - 1) ↔
      p ∈ Set.Ioo
        ((2 * A * K - 2 * A + 2) / (A * K - A + 2))
        ((2 * A * K - 2 * A + 2) / (A * K - A)) := by
  have hKm1 : 0 < K - 1 := by linarith
  have hAKm : 0 < A * K - A := by nlinarith
  let pK : ℝ := (2 * A * K - 2 * A + 2) / (A * K - A)
  have hpK_gt2 : 2 < pK := by
    dsimp only [pK]
    rw [lt_div_iff₀ hAKm]
    linarith
  have hqK_eq : pK / (pK - 1) = (2 * A * K - 2 * A + 2) / (A * K - A + 2) := by
    dsimp only [pK]
    have hpK_sub : (2 * A * K - 2 * A + 2) / (A * K - A) - 1 =
        (A * K - A + 2) / (A * K - A) := by
      field_simp [hAKm.ne']
      ring
    rw [hpK_sub, div_div_div_cancel_right₀ hAKm.ne']
  have hineq : A * (MeasureTheory.conjugateMax p - 2) + 1 < (K + 1) / (K - 1) ↔
      MeasureTheory.conjugateMax p < pK := by
    dsimp only [pK]
    constructor
    · intro h
      have h1 : (A * (MeasureTheory.conjugateMax p - 2) + 1) * (K - 1) < K + 1 :=
        (lt_div_iff₀ hKm1).1 h
      rw [lt_div_iff₀ hAKm]
      nlinarith
    · intro h
      have h1 : MeasureTheory.conjugateMax p * (A * K - A) < 2 * A * K - 2 * A + 2 :=
        (lt_div_iff₀ hAKm).1 h
      rw [lt_div_iff₀ hKm1]
      nlinarith
  rw [hineq, conjugateMax_lt_iff_mem_Ioo hp1 hpK_gt2, hqK_eq]

/-! ### Lemma 1, Remark 1, Remark 2, and Theorem 1 -/

/-- **Lemma 1** of Perelmuter's note (`MeyersImprove.tex`): for every
dimension $d \ge 2$ and every $1 < p < \infty$,
$\|\mathbf{T}\|_{p,p} \le \frac{13}{5}(p^* - 2) + 1$, proved unconditionally under standard Lean
axioms. -/
theorem lemma1_rieszReflection_bound (d : ℕ) (hd : 2 ≤ d)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ∞) :
    ‖MeasureTheory.rieszReflectionLp d hd p hp hp_top‖ ≤
      (13 / 5 : ℝ) * (MeasureTheory.conjugateMax p.toReal - 2) + 1 :=
  rieszReflection_interpol_26_of_complex_bound d hd
    (fun r _ hr hr_top ↦ rieszReflectionComplex_triangle_bound d hd r hr hr_top)
    p hp hp_top

/-- Exact algebraic equivalence between the Lemma 1 threshold
$\frac{13}{5}(p^* - 2) + 1 < \frac{K + 1}{K - 1}$ and membership of $p$ in the interval
$\bigl(\frac{26K - 16}{13K - 3}, \frac{26K - 16}{13K - 13}\bigr)$ of Theorem 1. -/
theorem lemma1_bound_lt_ellipticRatio_iff {K p : ℝ} (hK : 1 < K) (hp1 : 1 < p) :
    (13 / 5 : ℝ) * (MeasureTheory.conjugateMax p - 2) + 1 < (K + 1) / (K - 1) ↔
      p ∈ Set.Ioo ((26 * K - 16) / (13 * K - 3)) ((26 * K - 16) / (13 * K - 13)) := by
  have h := linear_conjugateMax_lt_ellipticRatio_iff (A := 13 / 5) (K := K) (p := p)
    (by norm_num) hK hp1
  have hlo : (2 * (13 / 5 : ℝ) * K - 2 * (13 / 5) + 2) / ((13 / 5) * K - (13 / 5) + 2) =
      (26 * K - 16) / (13 * K - 3) := by
    have h1 : (13 / 5 : ℝ) * K - (13 / 5) + 2 ≠ 0 := by linarith
    have h2 : 13 * K - 3 ≠ 0 := by linarith
    field_simp [h1, h2]
    ring
  have hhi : (2 * (13 / 5 : ℝ) * K - 2 * (13 / 5) + 2) / ((13 / 5) * K - (13 / 5)) =
      (26 * K - 16) / (13 * K - 13) := by
    have h1 : (13 / 5 : ℝ) * K - (13 / 5) ≠ 0 := by linarith
    have h2 : 13 * K - 13 ≠ 0 := by linarith
    field_simp [h1, h2]
    ring
  rwa [hlo, hhi] at h

/-- **Theorem 1** of Perelmuter's note (`MeyersImprove.tex`): for every
dimension $d \ge 2$ and ellipticity constant $K > 1$, every exponent
$p \in \bigl(\frac{26K - 16}{13K - 3}, \frac{26K - 16}{13K - 13}\bigr)$ belongs to the Meyers
interval for $(d, K)$, proved unconditionally under standard Lean axioms. -/
theorem theorem1_meyers_interval (d : ℕ) (hd : 2 ≤ d) {K : ℝ} (hK : 1 < K)
    (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp_mem : p.toReal ∈ Set.Ioo ((26 * K - 16) / (13 * K - 3)) ((26 * K - 16) / (13 * K - 13))) :
    EllipticPDE.IsMeyersExponent d K p := by
  have hlo_gt1 : 1 < (26 * K - 16) / (13 * K - 3) := by
    rw [one_lt_div (by linarith)]
    linarith
  have hp_real : 1 < p.toReal := hlo_gt1.trans hp_mem.1
  have ⟨hp, hp_top⟩ := ennreal_one_lt_and_ne_top_of_one_lt_toReal hp_real
  have hT_lt : ‖MeasureTheory.rieszReflectionLp d hd p hp hp_top‖ < (K + 1) / (K - 1) :=
    (lemma1_rieszReflection_bound d hd p hp hp_top).trans_lt
      ((lemma1_bound_lt_ellipticRatio_iff hK hp_real).2 hp_mem)
  exact iwaniecSbordone_meyers_criterion d hd hK p hp hp_top hT_lt

/-- Explicit whole-space ($\Omega = \mathbb{R}^d$) $L^p$ gradient estimate form of **Theorem 1**
(cf. Abstract and `\eqref{Meyers1}` under the $\Omega = \mathbb{R}^d$ reduction of line 59 of
`MeyersImprove.tex`): for every
$p \in \bigl(\frac{26K - 16}{13K - 3}, \frac{26K - 16}{13K - 13}\bigr)$, there exists a uniform
constant $C > 0$ such that every $W^{1,p}(\mathbb{R}^d)$ weak solution of
$\mathrm{div}(M \nabla u) = \mathrm{div}\, F$ with measurable symmetric $K$-elliptic $M$ satisfies
$\|\nabla u\|_p \le C \|F\|_p$, proved unconditionally under standard Lean axioms. -/
theorem theorem1_gradient_estimate (d : ℕ) (hd : 2 ≤ d) {K : ℝ} (hK : 1 < K)
    (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp_mem : p.toReal ∈ Set.Ioo ((26 * K - 16) / (13 * K - 3)) ((26 * K - 16) / (13 * K - 13))) :
    ∃ C > 0, ∀ (M : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
      (F : Lp (EuclideanSpace ℝ (Fin d)) p (volume : Measure (EuclideanSpace ℝ (Fin d))))
      (u : TauCeti.W1p (volume : Measure (EuclideanSpace ℝ (Fin d)))
        (⊤ : Opens (EuclideanSpace ℝ (Fin d))) p),
      EllipticPDE.IsSymmetricUniformlyElliptic K M →
      EllipticPDE.IsWeakDivSolution M F u →
        ‖TauCeti.W1p.gradient u‖ ≤ C * ‖F‖ := by
  obtain ⟨_, C, hC_pos, h_apriori, _⟩ :=
    (EllipticPDE.isMeyersExponent_iff d K p).1
      (theorem1_meyers_interval d hd hK p hp_mem)
  exact ⟨C, hC_pos, h_apriori⟩

/-- Explicit whole-space ($\Omega = \mathbb{R}^d$) $L^2 \to L^p$ higher-integrability form of
**Theorem 1**: for every $p \in \bigl(\frac{26K - 16}{13K - 3}, \frac{26K - 16}{13K - 13}\bigr)$,
there exists $C > 0$ such that every $W^{1,2}(\mathbb{R}^d)$ weak solution of
$\mathrm{div}(M \nabla u) = \mathrm{div}\, F$ with $F \in L^2 \cap L^p$ satisfies
$\nabla u \in L^p$ and $\|\nabla u\|_p \le C \|F\|_p$, proved unconditionally under standard Lean
axioms. -/
theorem theorem1_higher_integrability (d : ℕ) (hd : 2 ≤ d) {K : ℝ} (hK : 1 < K)
    (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp_mem : p.toReal ∈ Set.Ioo ((26 * K - 16) / (13 * K - 3)) ((26 * K - 16) / (13 * K - 13))) :
    ∃ C > 0, ∀ (M : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
      (F : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
      (u : TauCeti.W1p (volume : Measure (EuclideanSpace ℝ (Fin d)))
        (⊤ : Opens (EuclideanSpace ℝ (Fin d))) 2),
      EllipticPDE.IsSymmetricUniformlyElliptic K M →
      MemLp (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) p volume →
      EllipticPDE.IsWeakDivSolution M F u →
        MemLp (TauCeti.W1p.gradient u :
          EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) p volume ∧
        (eLpNorm (TauCeti.W1p.gradient u :
          EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) p volume).toReal ≤
          C * (eLpNorm (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
            p volume).toReal := by
  obtain ⟨_, C, hC_pos, _, h_hi⟩ :=
    (EllipticPDE.isMeyersExponent_iff d K p).1
      (theorem1_meyers_interval d hd hK p hp_mem)
  exact ⟨C, hC_pos, h_hi⟩

/-- **Remark 2** (`MeyersImprove.tex`, lines 155--157): refining the upper Riesz--Thorin
interpolation endpoint to $L^{13/2}$ improves the constant $2.6 = \frac{13}{5}$ in Lemma 1 to
$2.55 = \frac{51}{20}$: $\|\mathbf{T}\|_{p,p} \le \frac{51}{20}(p^* - 2) + 1$ for every
$1 < p < \infty$, proved unconditionally under standard Lean axioms. -/
theorem remark2_rieszReflection_interpol_255 (d : ℕ) (hd : 2 ≤ d)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ∞) :
    ‖MeasureTheory.rieszReflectionLp d hd p hp hp_top‖ ≤
      (51 / 20 : ℝ) * (MeasureTheory.conjugateMax p.toReal - 2) + 1 :=
  remark2_rieszReflection_interpol_255_of_complex_bound d hd
    (fun r _ hr hr_top ↦ rieszReflectionComplex_triangle_bound d hd r hr hr_top)
    p hp hp_top

/-- Meyers interval corresponding to the refined constant $2.55 = \frac{51}{20}$ of **Remark 2**:
for every $d \ge 2$ and $K > 1$, every
$p \in \bigl(\frac{102K - 62}{51K - 11}, \frac{102K - 62}{51K - 51}\bigr)$ is a Meyers exponent,
proved unconditionally under standard Lean axioms. -/
theorem remark2_meyers_interval (d : ℕ) (hd : 2 ≤ d) {K : ℝ} (hK : 1 < K)
    (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp_mem : p.toReal ∈
      Set.Ioo ((102 * K - 62) / (51 * K - 11)) ((102 * K - 62) / (51 * K - 51))) :
    EllipticPDE.IsMeyersExponent d K p := by
  have hlo_gt1 : 1 < (102 * K - 62) / (51 * K - 11) := by
    rw [one_lt_div (by linarith)]
    linarith
  have hp_real : 1 < p.toReal := hlo_gt1.trans hp_mem.1
  have ⟨hp, hp_top⟩ := ennreal_one_lt_and_ne_top_of_one_lt_toReal hp_real
  have hlin := linear_conjugateMax_lt_ellipticRatio_iff (A := 51 / 20) (K := K) (p := p.toReal)
    (by norm_num) hK hp_real
  have hlo : (2 * (51 / 20 : ℝ) * K - 2 * (51 / 20) + 2) / ((51 / 20) * K - (51 / 20) + 2) =
      (102 * K - 62) / (51 * K - 11) := by
    have h1 : (51 / 20 : ℝ) * K - (51 / 20) + 2 ≠ 0 := by linarith
    have h2 : 51 * K - 11 ≠ 0 := by linarith
    field_simp [h1, h2]
    ring
  have hhi : (2 * (51 / 20 : ℝ) * K - 2 * (51 / 20) + 2) / ((51 / 20) * K - (51 / 20)) =
      (102 * K - 62) / (51 * K - 51) := by
    have h1 : (51 / 20 : ℝ) * K - (51 / 20) ≠ 0 := by linarith
    have h2 : 51 * K - 51 ≠ 0 := by linarith
    field_simp [h1, h2]
    ring
  rw [hlo, hhi] at hlin
  have hT_lt : ‖MeasureTheory.rieszReflectionLp d hd p hp hp_top‖ < (K + 1) / (K - 1) :=
    (remark2_rieszReflection_interpol_255 d hd p hp hp_top).trans_lt (hlin.2 hp_mem)
  exact iwaniecSbordone_meyers_criterion d hd hK p hp hp_top hT_lt

/-- **Remark 1 threshold equivalence for `\eqref{ISpK}`** (`MeyersImprove.tex`, lines 53--57,
79--83): for every $K > 1$ and $1 < p < \infty$, the duality-symmetric Iwaniec--Sbordone linear
threshold $7 p^* - 13 < \frac{K + 1}{K - 1}$ is algebraically equivalent to membership of $p$ in
the interval $\bigl(\frac{14K - 12}{7K - 5}, \frac{14K - 12}{7K - 7}\bigr)$ of `\eqref{ISpK}`.
(See `remark1_literal_bound_false` and `README.md` for the literal $7p - 13$ discrepancy at line
81.) -/
theorem remark1_bound_lt_ellipticRatio_iff {K p : ℝ} (hK : 1 < K) (hp1 : 1 < p) :
    7 * MeasureTheory.conjugateMax p - 13 < (K + 1) / (K - 1) ↔
      p ∈ Set.Ioo ((14 * K - 12) / (7 * K - 5)) ((14 * K - 12) / (7 * K - 7)) := by
  have h := linear_conjugateMax_lt_ellipticRatio_iff (A := 7) (K := K) (p := p)
    (by norm_num) hK hp1
  have hlo : (2 * (7 : ℝ) * K - 2 * 7 + 2) / (7 * K - 7 + 2) =
      (14 * K - 12) / (7 * K - 5) := by ring
  have hhi : (2 * (7 : ℝ) * K - 2 * 7 + 2) / (7 * K - 7) =
      (14 * K - 12) / (7 * K - 7) := by ring
  have hlhs : 7 * (MeasureTheory.conjugateMax p - 2) + 1 =
      7 * MeasureTheory.conjugateMax p - 13 := by ring
  rwa [hlo, hhi, hlhs] at h

/-- **Conjecture 2 implies the optimal Meyers interval inclusion**: assuming
`IwaniecSbordoneConjecture91`, every exponent $p \in \bigl(\frac{2K}{K + 1}, \frac{2K}{K - 1}\bigr)$
belongs to the Meyers interval for every $d \ge 2$ and $K > 1$. -/
theorem conjecture91_implies_optimal_meyers_inclusion
    (hConj : IwaniecSbordoneConjecture91) (d : ℕ) (hd : 2 ≤ d)
    {K : ℝ} (hK : 1 < K) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp_mem : p.toReal ∈ Set.Ioo (2 * K / (K + 1)) (2 * K / (K - 1))) :
    EllipticPDE.IsMeyersExponent d K p := by
  have hlo_gt1 : 1 < 2 * K / (K + 1) := by
    rw [one_lt_div (by linarith)]
    linarith
  have hp_real : 1 < p.toReal := hlo_gt1.trans hp_mem.1
  have ⟨hp, hp_top⟩ := ennreal_one_lt_and_ne_top_of_one_lt_toReal hp_real
  have hlin := linear_conjugateMax_lt_ellipticRatio_iff (A := 1) (K := K) (p := p.toReal)
    (by norm_num) hK hp_real
  have hlo : (2 * (1 : ℝ) * K - 2 * 1 + 2) / (1 * K - 1 + 2) = 2 * K / (K + 1) := by ring
  have hhi : (2 * (1 : ℝ) * K - 2 * 1 + 2) / (1 * K - 1) = 2 * K / (K - 1) := by ring
  rw [hlo, hhi] at hlin
  have hnorm : ‖MeasureTheory.rieszReflectionLp d hd p hp hp_top‖ =
      MeasureTheory.conjugateMax p.toReal - 1 :=
    MeasureTheory.IwaniecSbordoneConjecture91_def.1 hConj d hd p hp hp_top
  have hT_lt : ‖MeasureTheory.rieszReflectionLp d hd p hp hp_top‖ < (K + 1) / (K - 1) := by
    have hlt := hlin.2 hp_mem
    linarith
  exact iwaniecSbordone_meyers_criterion d hd hK p hp hp_top hT_lt

/-- **Strict interval improvement** (Section 1, line 84 of `MeyersImprove.tex`): for every $K > 1$,
the interval of Theorem 1 strictly contains the Iwaniec--Sbordone interval `\eqref{ISpK}` and is
strictly contained in the conjectured optimal Meyers interval of Conjecture 1. -/
theorem perelmuter_interval_strict_improvement {K : ℝ} (hK : 1 < K) :
    Set.Ioo ((14 * K - 12) / (7 * K - 5)) ((14 * K - 12) / (7 * K - 7)) ⊂
      Set.Ioo ((26 * K - 16) / (13 * K - 3)) ((26 * K - 16) / (13 * K - 13)) ∧
    Set.Ioo ((26 * K - 16) / (13 * K - 3)) ((26 * K - 16) / (13 * K - 13)) ⊂
      Set.Ioo (2 * K / (K + 1)) (2 * K / (K - 1)) := by
  have hlo1 : (26 * K - 16) / (13 * K - 3) < (14 * K - 12) / (7 * K - 5) := by
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  have hhi1 : (14 * K - 12) / (7 * K - 7) < (26 * K - 16) / (13 * K - 13) := by
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  have hlo2 : 2 * K / (K + 1) < (26 * K - 16) / (13 * K - 3) := by
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  have hhi2 : (26 * K - 16) / (13 * K - 13) < 2 * K / (K - 1) := by
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  have hmid1 : (14 * K - 12) / (7 * K - 5) < (14 * K - 12) / (7 * K - 7) := by
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  constructor
  · refine ⟨fun x hx ↦ ⟨hlo1.trans hx.1, hx.2.trans hhi1⟩, fun hsub ↦ ?_⟩
    have hmem : (14 * K - 12) / (7 * K - 7) ∈
        Set.Ioo ((26 * K - 16) / (13 * K - 3)) ((26 * K - 16) / (13 * K - 13)) :=
      ⟨hlo1.trans hmid1, hhi1⟩
    exact lt_irrefl _ (hsub hmem).2
  · refine ⟨fun x hx ↦ ⟨hlo2.trans hx.1, hx.2.trans hhi2⟩, fun hsub ↦ ?_⟩
    have hmid2 : (26 * K - 16) / (13 * K - 3) < (26 * K - 16) / (13 * K - 13) :=
      hlo1.trans (hmid1.trans hhi1)
    have hmem : (26 * K - 16) / (13 * K - 13) ∈ Set.Ioo (2 * K / (K + 1)) (2 * K / (K - 1)) :=
      ⟨hlo2.trans hmid2, hhi2⟩
    exact lt_irrefl _ (hsub hmem).2

/-- **Remark 2 strict interval refinement** (`MeyersImprove.tex`, lines 155--157): for every
$K > 1$, the $2.55$-refined interval strictly contains the Theorem 1 interval and remains strictly
contained in the conjectured optimal Meyers interval of Conjecture 1. -/
theorem remark2_interval_strict_improvement {K : ℝ} (hK : 1 < K) :
    Set.Ioo ((26 * K - 16) / (13 * K - 3)) ((26 * K - 16) / (13 * K - 13)) ⊂
      Set.Ioo ((102 * K - 62) / (51 * K - 11)) ((102 * K - 62) / (51 * K - 51)) ∧
    Set.Ioo ((102 * K - 62) / (51 * K - 11)) ((102 * K - 62) / (51 * K - 51)) ⊂
      Set.Ioo (2 * K / (K + 1)) (2 * K / (K - 1)) := by
  have hlo1 : (102 * K - 62) / (51 * K - 11) < (26 * K - 16) / (13 * K - 3) := by
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  have hhi1 : (26 * K - 16) / (13 * K - 13) < (102 * K - 62) / (51 * K - 51) := by
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  have hlo2 : 2 * K / (K + 1) < (102 * K - 62) / (51 * K - 11) := by
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  have hhi2 : (102 * K - 62) / (51 * K - 51) < 2 * K / (K - 1) := by
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  have hmid1 : (26 * K - 16) / (13 * K - 3) < (26 * K - 16) / (13 * K - 13) := by
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  constructor
  · refine ⟨fun x hx ↦ ⟨hlo1.trans hx.1, hx.2.trans hhi1⟩, fun hsub ↦ ?_⟩
    have hmem : (26 * K - 16) / (13 * K - 13) ∈
        Set.Ioo ((102 * K - 62) / (51 * K - 11)) ((102 * K - 62) / (51 * K - 51)) :=
      ⟨hlo1.trans hmid1, hhi1⟩
    exact lt_irrefl _ (hsub hmem).2
  · refine ⟨fun x hx ↦ ⟨hlo2.trans hx.1, hx.2.trans hhi2⟩, fun hsub ↦ ?_⟩
    have hmid2 : (102 * K - 62) / (51 * K - 11) < (102 * K - 62) / (51 * K - 51) :=
      hlo1.trans (hmid1.trans hhi1)
    have hmem : (102 * K - 62) / (51 * K - 51) ∈ Set.Ioo (2 * K / (K + 1)) (2 * K / (K - 1)) :=
      ⟨hlo2.trans hmid2, hhi2⟩
    exact lt_irrefl _ (hsub hmem).2

/-- **Non-vacuity**: for every dimension $d \ge 2$, ellipticity ratio $K > 1$, and exponent
$1 \le p \le \infty$, there exist a genuinely anisotropic symmetric uniformly $K$-elliptic
coefficient field $M$, a nonzero forcing term $F \in L^p(\mathbb{R}^d, \mathbb{R}^d)$, and a
weak solution $u \in W^{1,p}(\mathbb{R}^d)$ with $\nabla u \neq 0$ satisfying
$\mathrm{div}(M \nabla u) = \mathrm{div}\, F$. -/
theorem exists_nontrivial_weakDivSolution (d : ℕ) (hd : 2 ≤ d)
    {K : ℝ} (hK : 1 < K) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ∃ (M : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
      (F : Lp (EuclideanSpace ℝ (Fin d)) p (volume : Measure (EuclideanSpace ℝ (Fin d))))
      (u : TauCeti.W1p (volume : Measure (EuclideanSpace ℝ (Fin d)))
        (⊤ : Opens (EuclideanSpace ℝ (Fin d))) p),
      EllipticPDE.IsSymmetricUniformlyElliptic K M ∧ F ≠ 0 ∧ TauCeti.W1p.gradient u ≠ 0 ∧
        EllipticPDE.IsWeakDivSolution M F u :=
  EllipticPDE.exists_nontrivial_weakDivSolution d hd hK p

end Papers.arxiv_2608_07030

end
