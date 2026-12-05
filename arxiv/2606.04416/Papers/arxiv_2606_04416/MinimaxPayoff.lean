module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William Bekerman, Anurag Mehta, Rebecca E.
   Hasson, Leah E. Robinson, Dylan S. Small, Colin B. Fogarty, "Powerful Multivariate
   Sensitivity Analysis via Sample Splitting in an Observational Study of the Effects of Poverty
   on Cardiovascular Disease Risk Factors", arXiv:2606.04416 (v1),
   https://arxiv.org/abs/2606.04416. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_04416.ExtendedPayoff
public import Papers.arxiv_2606_04416.SimplexUniform

/-!
# Extended-Real Minimax Theorem, Orthant/Simplex Duality, and Basis Counterexample

Formalization of Theorem 1 ( parts (i)–(iii)), Corollary 1 (
parts (a)–(b)), the punctured orthant rescaling bridge, the weak minimax inequality
(`\eqref{minmax-inequality}`), and an explicit matched-pair strict minimax gap on the standard
basis vectors from Sections 3.3, 4.2–4.3, and Appendices A.2 and B of Bekerman, Mehta, Hasson,
Robinson, Small, and Fogarty (`arXiv:2606.04416v1`), proved under standard Lean axioms.

## Main declarations

- **Minimax theorem and attainment on $\mathcal{P}_\Gamma$ (Theorem 1)**
  (`convex_sSup_extendedPayoff`, `toReal_sSup_extendedPayoff_convex_le`,
  `convexOn_toReal_sSup_extendedPayoff`, `lowerSemicontinuousOn_sSup_extendedPayoff`,
  `exists_isMinOn_sSup_extendedPayoff`, `minimax_extendedPayoff_chain`, `minimax_extendedPayoff`,
  `exists_minimax_extendedPayoff`): convexity and lower semicontinuity of
  $\varrho \mapsto \sup_{\lambda \in \Lambda} F(\lambda, \varrho)$, outer minimum attainment on
  $\mathcal{P}_\Gamma$, and the 4-way minimax equality chain via Sion's minimax theorem.
- **Orthant and simplex corollaries (Corollary 1 & rescaling bridge)**
  (`minimax_extendedPayoff_nonnegOrthant`, `minimax_extendedPayoff_probSimplex`,
  `convex_nonnegOrthant_ne_zero`, `minimax_extendedPayoff_nonnegOrthant_ne_zero`,
  `minimax_nonnegOrthant_ne_zero_eq_probSimplex`): minimax duality on $\Lambda^+$, $\Delta_+$,
  and $\Lambda^+ \setminus \{0\}$, and scale-invariance equality between the
  $\Lambda^+ \setminus \{0\}$ minimax value and the $\Delta_+$ maximin value.
- **Weak minimax inequality and strict basis counterexample** (`weak_minimax_extendedPayoff`,
  `exists_strict_minimax_gap_on_basis`): general weak minimax inequality for arbitrary $\Lambda$
  and an explicit $I = 2, n = (2, 2), K = 2, \Gamma = 2$ matched-pair witness on
  $\Lambda = \{\mathbf{e}_0, \mathbf{e}_1\}$ with strict minimax gap.

## Source correspondence

- `main.tex` (`arXiv:2606.04416v1`):
  - Section 3.3 (`\eqref{cohen-sensanalysis}`, line 292):
    `minimax_extendedPayoff_nonnegOrthant_ne_zero`.
  - Section 4.2 (`\eqref{minmax-inequality}`, lines 375--395): `weak_minimax_extendedPayoff`.
  - Section 4.2 & Appendix A.2 (lines 402--403, 622--625): `exists_strict_minimax_gap_on_basis`.
  - Section 4.3 (`Theorem \ref{minmax-thm}`, lines 418--448; `Corollary \ref{corr1}`,
    `\eqref{minimax-eq-posorth}`, `\eqref{minimax-eq-simplex}`, lines 453--474):
    `minimax_extendedPayoff`, `exists_minimax_extendedPayoff`,
    `minimax_extendedPayoff_nonnegOrthant`, `minimax_extendedPayoff_probSimplex`.
  - Appendix B (`Theorem \ref{minmax-thm}` parts (i)--(iii), lines 826--1055, and line 1904):
    `convex_sSup_extendedPayoff`, `lowerSemicontinuousOn_sSup_extendedPayoff`,
    `exists_isMinOn_sSup_extendedPayoff`, `minimax_extendedPayoff_chain`,
    `minimax_nonnegOrthant_ne_zero_eq_probSimplex`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2606_04416

@[expose] public section

open Finset Metric Set Topology
open scoped BigOperators InnerProductSpace

private lemma continuous_sum_finset {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-! ### 1. Convexity, Lower Semicontinuity, Attainment, and Minimax Theorem -/

section MinimaxTheorem

variable {I K : ℕ} {n : Fin I → ℕ}

private lemma continuous_quadraticPayoff_right
    (q : ∀ i : Fin I, Fin (n i) → Fin K → ℝ)
    (t B : EuclideanSpace ℝ (Fin K)) :
    Continuous (fun ϱ : ∀ i : Fin I, Fin (n i) → ℝ ↦ quadraticPayoff q t B ϱ) := by
  simp_rw [quadraticPayoff_apply]
  exact (continuous_const.mul (continuous_const.inner
    (continuous_const.sub (continuous_nullMean q)))).sub (continuous_quadFormCov q B)

private lemma continuous_quadraticPayoff_left
    (q : ∀ i : Fin I, Fin (n i) → Fin K → ℝ)
    (t : EuclideanSpace ℝ (Fin K))
    (ϱ : ∀ i : Fin I, Fin (n i) → ℝ) :
    Continuous (fun B : EuclideanSpace ℝ (Fin K) ↦ quadraticPayoff q t B ϱ) := by
  simp_rw [quadraticPayoff_apply, quadFormCov_eq_sum_variance]
  refine (continuous_const.mul (continuous_id.inner continuous_const)).sub ?_
  refine continuous_sum_finset Finset.univ fun i _ ↦ ?_
  refine (continuous_sum_finset Finset.univ fun j _ ↦ ?_).sub
    ((continuous_sum_finset Finset.univ fun j _ ↦ ?_).pow 2)
  · exact continuous_const.mul
      ((continuous_sum_finset Finset.univ fun k _ ↦
        (EuclideanSpace.proj k).continuous.mul continuous_const).pow 2)
  · exact continuous_const.mul
      (continuous_sum_finset Finset.univ fun k _ ↦
        (EuclideanSpace.proj k).continuous.mul continuous_const)

private lemma convexOn_quadraticPayoff_sensitivityPolyhedron
    (q : ∀ i : Fin I, Fin (n i) → Fin K → ℝ)
    (t B : EuclideanSpace ℝ (Fin K)) (Γ : ℝ) :
    ConvexOn ℝ (sensitivityPolyhedron I n Γ)
      (fun ϱ ↦ quadraticPayoff q t B ϱ) := by
  refine ⟨convex_sensitivityPolyhedron Γ, fun ϱ₁ hϱ₁ ϱ₂ hϱ₂ a b ha hb hab ↦ ?_⟩
  dsimp only
  simp_rw [quadraticPayoff_apply, smul_eq_mul]
  have hmean : ⟪B, t - nullMean q (a • ϱ₁ + b • ϱ₂)⟫_ℝ =
      a * ⟪B, t - nullMean q ϱ₁⟫_ℝ + b * ⟪B, t - nullMean q ϱ₂⟫_ℝ := by
    rw [nullMean_convex_comb]
    have hsplit : t - (a • nullMean q ϱ₁ + b • nullMean q ϱ₂) =
        a • (t - nullMean q ϱ₁) + b • (t - nullMean q ϱ₂) := by
      calc t - (a • nullMean q ϱ₁ + b • nullMean q ϱ₂)
          = (1 : ℝ) • t - (a • nullMean q ϱ₁ + b • nullMean q ϱ₂) := by rw [one_smul]
        _ = (a + b) • t - (a • nullMean q ϱ₁ + b • nullMean q ϱ₂) := by rw [hab]
        _ = a • (t - nullMean q ϱ₁) + b • (t - nullMean q ϱ₂) := by
          rw [add_smul, smul_sub, smul_sub]; abel
    rw [hsplit, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  have hcov : a * quadFormCov q ϱ₁ B + b * quadFormCov q ϱ₂ B ≤
      quadFormCov q (a • ϱ₁ + b • ϱ₂) B :=
    (concaveOn_quadFormCov_sensitivityPolyhedron q Γ B).2 hϱ₁ hϱ₂ ha hb hab
  linarith

private lemma concaveOn_quadraticPayoff_of_nonneg
    (q : ∀ i : Fin I, Fin (n i) → Fin K → ℝ)
    (t : EuclideanSpace ℝ (Fin K))
    {ϱ : ∀ i : Fin I, Fin (n i) → ℝ}
    (hnonneg : ∀ B : EuclideanSpace ℝ (Fin K), 0 ≤ quadFormCov q ϱ B)
    {S : Set (EuclideanSpace ℝ (Fin K))} (hS : Convex ℝ S) :
    ConcaveOn ℝ S (fun B ↦ quadraticPayoff q t B ϱ) := by
  refine ⟨hS, fun B₁ _ B₂ _ a b ha hb hab ↦ ?_⟩
  dsimp only
  simp_rw [quadraticPayoff_apply, smul_eq_mul]
  have hlin : ⟪a • B₁ + b • B₂, t - nullMean q ϱ⟫_ℝ =
      a * ⟪B₁, t - nullMean q ϱ⟫_ℝ + b * ⟪B₂, t - nullMean q ϱ⟫_ℝ := by
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
  have hcov_diff : a * quadFormCov q ϱ B₁ + b * quadFormCov q ϱ B₂ -
      quadFormCov q ϱ (a • B₁ + b • B₂) =
      a * b * quadFormCov q ϱ (B₁ - B₂) :=
    quadFormCov_convex_comb q ϱ B₁ B₂ hab
  have hcov_nonneg : 0 ≤ a * b * quadFormCov q ϱ (B₁ - B₂) :=
    mul_nonneg (mul_nonneg ha hb) (hnonneg (B₁ - B₂))
  linarith

private lemma neg_iSup_ereal {ι : Sort*} (f : ι → EReal) :
    -(⨆ i, f i) = ⨅ i, -f i := by
  refine le_antisymm ?_ ?_
  · refine le_iInf (α := EReal) fun i ↦ ?_
    rw [EReal.neg_le, neg_neg]
    exact le_iSup (α := EReal) f i
  · rw [EReal.le_neg]
    refine iSup_le (α := EReal) fun i ↦ ?_
    rw [EReal.le_neg]
    exact iInf_le (α := EReal) (fun j ↦ -f j) i

private lemma neg_iInf_ereal {ι : Sort*} (f : ι → EReal) :
    -(⨅ i, f i) = ⨆ i, -f i := by
  have h := neg_iSup_ereal (fun i ↦ -f i)
  simp only [neg_neg] at h
  rw [← h, neg_neg]

/-- Convexity of $\varrho \mapsto \sup_{\lambda \in \Lambda} F(\lambda, \varrho)$ on
`sensitivityPolyhedron I n Γ` in `EReal`. -/
theorem convex_sSup_extendedPayoff
    (q : ∀ i : Fin I, Fin (n i) → Fin K → ℝ)
    (t : EuclideanSpace ℝ (Fin K))
    (Λ : Set (EuclideanSpace ℝ (Fin K)))
    (Γ : ℝ) :
    ∀ ϱ₁ ∈ sensitivityPolyhedron I n Γ,
      ∀ ϱ₂ ∈ sensitivityPolyhedron I n Γ,
        ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
          sSup ((fun w ↦ extendedPayoff q t w (a • ϱ₁ + b • ϱ₂)) '' Λ) ≤
            (a : EReal) * sSup ((fun w ↦ extendedPayoff q t w ϱ₁) '' Λ) +
              (b : EReal) * sSup ((fun w ↦ extendedPayoff q t w ϱ₂) '' Λ) := by
  intro ϱ₁ hϱ₁ ϱ₂ hϱ₂ a b ha hb hab
  have hcomb : a • ϱ₁ + b • ϱ₂ ∈ sensitivityPolyhedron I n Γ :=
    convex_sensitivityPolyhedron Γ hϱ₁ hϱ₂ ha hb hab
  rw [sSup_extendedPayoff_eq_sSup_conicHull_of_mem_sensitivityPolyhedron q t Λ hcomb,
    sSup_extendedPayoff_eq_sSup_conicHull_of_mem_sensitivityPolyhedron q t Λ hϱ₁,
    sSup_extendedPayoff_eq_sSup_conicHull_of_mem_sensitivityPolyhedron q t Λ hϱ₂]
  refine sSup_le ?_
  rintro _ ⟨B, hB, rfl⟩
  have hreal : quadraticPayoff q t B (a • ϱ₁ + b • ϱ₂) ≤
      a * quadraticPayoff q t B ϱ₁ + b * quadraticPayoff q t B ϱ₂ :=
    (convexOn_quadraticPayoff_sensitivityPolyhedron q t B Γ).2 hϱ₁ hϱ₂ ha hb hab
  have hereal : ((quadraticPayoff q t B (a • ϱ₁ + b • ϱ₂) : ℝ) : EReal) ≤
      (a : EReal) * ((quadraticPayoff q t B ϱ₁ : ℝ) : EReal) +
        (b : EReal) * ((quadraticPayoff q t B ϱ₂ : ℝ) : EReal) := by
    have hcoe : ((a * quadraticPayoff q t B ϱ₁ + b * quadraticPayoff q t B ϱ₂ : ℝ) : EReal) =
        (a : EReal) * ((quadraticPayoff q t B ϱ₁ : ℝ) : EReal) +
          (b : EReal) * ((quadraticPayoff q t B ϱ₂ : ℝ) : EReal) := by
      simp [EReal.coe_add, EReal.coe_mul]
    exact hcoe ▸ EReal.coe_le_coe_iff.mpr hreal
  have h1 : ((quadraticPayoff q t B ϱ₁ : ℝ) : EReal) ≤
      sSup ((fun B' ↦ ((quadraticPayoff q t B' ϱ₁ : ℝ) : EReal)) '' conicHull Λ) :=
    le_sSup ⟨B, hB, rfl⟩
  have h2 : ((quadraticPayoff q t B ϱ₂ : ℝ) : EReal) ≤
      sSup ((fun B' ↦ ((quadraticPayoff q t B' ϱ₂ : ℝ) : EReal)) '' conicHull Λ) :=
    le_sSup ⟨B, hB, rfl⟩
  have ha0 : (0 : EReal) ≤ (a : EReal) := EReal.coe_nonneg.mpr ha
  have hb0 : (0 : EReal) ≤ (b : EReal) := EReal.coe_nonneg.mpr hb
  exact hereal.trans (add_le_add (mul_le_mul_of_nonneg_left h1 ha0)
    (mul_le_mul_of_nonneg_left h2 hb0))

private lemma sSup_extendedPayoff_comb_lt_top
    (q : ∀ i : Fin I, Fin (n i) → Fin K → ℝ)
    (t : EuclideanSpace ℝ (Fin K))
    (Λ : Set (EuclideanSpace ℝ (Fin K)))
    (Γ : ℝ)
    {ϱ₁ ϱ₂ : ∀ i : Fin I, Fin (n i) → ℝ}
    (hϱ₁ : ϱ₁ ∈ sensitivityPolyhedron I n Γ)
    (hϱ₂ : ϱ₂ ∈ sensitivityPolyhedron I n Γ)
    (hfin₁ : sSup ((fun w ↦ extendedPayoff q t w ϱ₁) '' Λ) < ⊤)
    (hfin₂ : sSup ((fun w ↦ extendedPayoff q t w ϱ₂) '' Λ) < ⊤)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    sSup ((fun w ↦ extendedPayoff q t w (a • ϱ₁ + b • ϱ₂)) '' Λ) < ⊤ ∧
      (sSup ((fun w ↦ extendedPayoff q t w (a • ϱ₁ + b • ϱ₂)) '' Λ)).toReal ≤
        a * (sSup ((fun w ↦ extendedPayoff q t w ϱ₁) '' Λ)).toReal +
          b * (sSup ((fun w ↦ extendedPayoff q t w ϱ₂) '' Λ)).toReal := by
  set φ : (∀ i : Fin I, Fin (n i) → ℝ) → EReal :=
    fun ϱ ↦ sSup ((fun w ↦ extendedPayoff q t w ϱ) '' Λ)
  rcases Set.eq_empty_or_nonempty Λ with hΛ | ⟨w₀, hw₀⟩
  · rw [hΛ]
    simp
  · have hnonneg : ∀ ϱ, 0 ≤ φ ϱ := fun ϱ ↦
      (extendedPayoff_nonneg q t w₀ ϱ).trans (le_sSup ⟨w₀, hw₀, rfl⟩)
    have hbot₁ : φ ϱ₁ ≠ ⊥ :=
      (lt_of_lt_of_le (EReal.bot_lt_coe 0) (hnonneg ϱ₁)).ne'
    have hbot₂ : φ ϱ₂ ≠ ⊥ :=
      (lt_of_lt_of_le (EReal.bot_lt_coe 0) (hnonneg ϱ₂)).ne'
    have hbot_comb : φ (a • ϱ₁ + b • ϱ₂) ≠ ⊥ :=
      (lt_of_lt_of_le (EReal.bot_lt_coe 0) (hnonneg _)).ne'
    have hcoe₁ : ((φ ϱ₁).toReal : EReal) = φ ϱ₁ := EReal.coe_toReal hfin₁.ne hbot₁
    have hcoe₂ : ((φ ϱ₂).toReal : EReal) = φ ϱ₂ := EReal.coe_toReal hfin₂.ne hbot₂
    have hle := convex_sSup_extendedPayoff q t Λ Γ ϱ₁ hϱ₁ ϱ₂ hϱ₂ a b ha hb hab
    change φ (a • ϱ₁ + b • ϱ₂) ≤ (a : EReal) * φ ϱ₁ + (b : EReal) * φ ϱ₂ at hle
    rw [← hcoe₁, ← hcoe₂] at hle
    have hsum_coe : (a : EReal) * ((φ ϱ₁).toReal : EReal) +
        (b : EReal) * ((φ ϱ₂).toReal : EReal) =
        ((a * (φ ϱ₁).toReal + b * (φ ϱ₂).toReal : ℝ) : EReal) := by
      simp [EReal.coe_add, EReal.coe_mul]
    rw [hsum_coe] at hle
    have hlt_comb : φ (a • ϱ₁ + b • ϱ₂) < ⊤ := lt_of_le_of_lt hle (EReal.coe_lt_top _)
    have hcoe_comb : ((φ (a • ϱ₁ + b • ϱ₂)).toReal : EReal) = φ (a • ϱ₁ + b • ϱ₂) :=
      EReal.coe_toReal hlt_comb.ne hbot_comb
    rw [← hcoe_comb, EReal.coe_le_coe_iff] at hle
    exact ⟨hlt_comb, hle⟩

/-- Pointwise real-valued convexity inequality for `toReal` of
`sSup ((fun w ↦ extendedPayoff q t w ϱ) '' Λ)` on finite points of
`sensitivityPolyhedron I n Γ`. -/
theorem toReal_sSup_extendedPayoff_convex_le
    (q : ∀ i : Fin I, Fin (n i) → Fin K → ℝ)
    (t : EuclideanSpace ℝ (Fin K))
    (Λ : Set (EuclideanSpace ℝ (Fin K)))
    (Γ : ℝ)
    {ϱ₁ ϱ₂ : ∀ i : Fin I, Fin (n i) → ℝ}
    (hϱ₁ : ϱ₁ ∈ sensitivityPolyhedron I n Γ)
    (hϱ₂ : ϱ₂ ∈ sensitivityPolyhedron I n Γ)
    (hfin₁ : sSup ((fun w ↦ extendedPayoff q t w ϱ₁) '' Λ) < ⊤)
    (hfin₂ : sSup ((fun w ↦ extendedPayoff q t w ϱ₂) '' Λ) < ⊤)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    (sSup ((fun w ↦ extendedPayoff q t w (a • ϱ₁ + b • ϱ₂)) '' Λ)).toReal ≤
      a * (sSup ((fun w ↦ extendedPayoff q t w ϱ₁) '' Λ)).toReal +
        b * (sSup ((fun w ↦ extendedPayoff q t w ϱ₂) '' Λ)).toReal :=
  (sSup_extendedPayoff_comb_lt_top q t Λ Γ hϱ₁ hϱ₂ hfin₁ hfin₂ ha hb hab).2

/-- Real-valued convexity (`ConvexOn ℝ`) of `toReal ∘ (fun ϱ ↦ sSup ...)` on the finite-value
subset of `sensitivityPolyhedron I n Γ`. -/
theorem convexOn_toReal_sSup_extendedPayoff
    (q : ∀ i : Fin I, Fin (n i) → Fin K → ℝ)
    (t : EuclideanSpace ℝ (Fin K))
    (Λ : Set (EuclideanSpace ℝ (Fin K)))
    (Γ : ℝ) :
    ConvexOn ℝ
      { ϱ ∈ sensitivityPolyhedron I n Γ |
        sSup ((fun w ↦ extendedPayoff q t w ϱ) '' Λ) < ⊤ }
      (fun ϱ ↦ (sSup ((fun w ↦ extendedPayoff q t w ϱ) '' Λ)).toReal) := by
  refine ⟨?_, fun ϱ₁ hϱ₁ ϱ₂ hϱ₂ a b ha hb hab ↦
    toReal_sSup_extendedPayoff_convex_le q t Λ Γ hϱ₁.1 hϱ₂.1 hϱ₁.2 hϱ₂.2 ha hb hab⟩
  intro ϱ₁ hϱ₁ ϱ₂ hϱ₂ a b ha hb hab
  exact ⟨convex_sensitivityPolyhedron Γ hϱ₁.1 hϱ₂.1 ha hb hab,
    (sSup_extendedPayoff_comb_lt_top q t Λ Γ hϱ₁.1 hϱ₂.1 hϱ₁.2 hϱ₂.2 ha hb hab).1⟩

/-- Lower semicontinuity of $\varrho \mapsto \sup_{\lambda \in \Lambda} F(\lambda, \varrho)$ on
`sensitivityPolyhedron I n Γ`. -/
theorem lowerSemicontinuousOn_sSup_extendedPayoff
    (q : ∀ i : Fin I, Fin (n i) → Fin K → ℝ)
    (t : EuclideanSpace ℝ (Fin K))
    (Λ : Set (EuclideanSpace ℝ (Fin K)))
    (Γ : ℝ) :
    LowerSemicontinuousOn
      (fun ϱ ↦ sSup ((fun w ↦ extendedPayoff q t w ϱ) '' Λ))
      (sensitivityPolyhedron I n Γ) := by
  let g : (∀ i : Fin I, Fin (n i) → ℝ) → EReal :=
    fun ϱ ↦ ⨆ B : conicHull Λ, ((quadraticPayoff q t B.1 ϱ : ℝ) : EReal)
  have hg_lsc : LowerSemicontinuousOn g (sensitivityPolyhedron I n Γ) := by
    refine lowerSemicontinuousOn_iSup fun B ↦ ?_
    exact (continuous_coe_real_ereal.comp
      (continuous_quadraticPayoff_right q t B.1)).continuousOn.lowerSemicontinuousOn
  have heq : ∀ ϱ ∈ sensitivityPolyhedron I n Γ,
      g ϱ = sSup ((fun w ↦ extendedPayoff q t w ϱ) '' Λ) := by
    intro ϱ hϱ
    dsimp only [g]
    rw [sSup_extendedPayoff_eq_sSup_conicHull_of_mem_sensitivityPolyhedron q t Λ hϱ,
      sSup_image, iSup_subtype']
  intro ϱ hϱ y hy
  dsimp only at hy ⊢
  rw [← heq ϱ hϱ] at hy
  filter_upwards [hg_lsc ϱ hϱ y hy, self_mem_nhdsWithin] with ϱ' hlt hϱ'
  rwa [← heq ϱ' hϱ']

/-- Outer minimum attainment on `sensitivityPolyhedron I n Γ`: when `∀ i, 0 < n i` and `1 ≤ Γ`,
there exists `ϱStar ∈ sensitivityPolyhedron I n Γ` attaining the outer infimum of
`ϱ ↦ sSup ((fun w ↦ extendedPayoff q t w ϱ) '' Λ)`. -/
theorem exists_isMinOn_sSup_extendedPayoff
    (q : ∀ i : Fin I, Fin (n i) → Fin K → ℝ)
    (t : EuclideanSpace ℝ (Fin K))
    (Λ : Set (EuclideanSpace ℝ (Fin K)))
    (hI : ∀ i, 0 < n i) {Γ : ℝ} (hΓ : 1 ≤ Γ) :
    ∃ ϱStar ∈ sensitivityPolyhedron I n Γ,
      sSup ((fun w ↦ extendedPayoff q t w ϱStar) '' Λ) =
        sInf ((fun ϱ ↦ sSup ((fun w ↦ extendedPayoff q t w ϱ) '' Λ)) ''
          sensitivityPolyhedron I n Γ) := by
  have hlsc := lowerSemicontinuousOn_sSup_extendedPayoff q t Λ Γ
  obtain ⟨ϱStar, hϱStar, hmin⟩ := hlsc.exists_isMinOn
    (sensitivityPolyhedron_nonempty hΓ hI) (isCompact_sensitivityPolyhedron Γ)
  refine ⟨ϱStar, hϱStar, le_antisymm ?_ ?_⟩
  · refine le_sInf ?_
    rintro _ ⟨ϱ, hϱ, rfl⟩
    exact hmin hϱ
  · exact sInf_le ⟨ϱStar, hϱStar, rfl⟩

/-- Four-way minimax duality chain via the conic hull quadratic reformulation:
$\inf_{\varrho \in \mathcal{P}_\Gamma} \sup_{\lambda \in \Lambda} F(\lambda, \varrho) =
\inf_{\varrho \in \mathcal{P}_\Gamma} \sup_{B \in K_\Lambda} f(\varrho, B) =
\sup_{B \in K_\Lambda} \inf_{\varrho \in \mathcal{P}_\Gamma} f(\varrho, B) =
\sup_{\lambda \in \Lambda} \inf_{\varrho \in \mathcal{P}_\Gamma} F(\lambda, \varrho)$. -/
theorem minimax_extendedPayoff_chain
    (q : ∀ i : Fin I, Fin (n i) → Fin K → ℝ)
    (t : EuclideanSpace ℝ (Fin K))
    {Λ : Set (EuclideanSpace ℝ (Fin K))}
    (hΛ_ne : Λ.Nonempty) (hΛ_conv : Convex ℝ Λ)
    (hI : ∀ i, 0 < n i) {Γ : ℝ} (hΓ : 1 ≤ Γ) :
    sInf ((fun ϱ ↦ sSup ((fun w ↦ extendedPayoff q t w ϱ) '' Λ)) ''
        sensitivityPolyhedron I n Γ) =
      sInf ((fun ϱ ↦ sSup ((fun B ↦ ((quadraticPayoff q t B ϱ : ℝ) : EReal)) ''
        conicHull Λ)) '' sensitivityPolyhedron I n Γ) ∧
    sInf ((fun ϱ ↦ sSup ((fun B ↦ ((quadraticPayoff q t B ϱ : ℝ) : EReal)) ''
        conicHull Λ)) '' sensitivityPolyhedron I n Γ) =
      sSup ((fun B ↦ sInf ((fun ϱ ↦ ((quadraticPayoff q t B ϱ : ℝ) : EReal)) ''
        sensitivityPolyhedron I n Γ)) '' conicHull Λ) ∧
    sSup ((fun B ↦ sInf ((fun ϱ ↦ ((quadraticPayoff q t B ϱ : ℝ) : EReal)) ''
        sensitivityPolyhedron I n Γ)) '' conicHull Λ) =
      sSup ((fun w ↦ sInf ((fun ϱ ↦ extendedPayoff q t w ϱ) ''
        sensitivityPolyhedron I n Γ)) '' Λ) := by
  let P : Set (∀ i : Fin I, Fin (n i) → ℝ) := sensitivityPolyhedron I n Γ
  let KΛ : Set (EuclideanSpace ℝ (Fin K)) := conicHull Λ
  have _ : KΛ.Nonempty := nonempty_conicHull hΛ_ne
  have hP_ne : P.Nonempty := sensitivityPolyhedron_nonempty hΓ hI
  have hP_conv : Convex ℝ P := convex_sensitivityPolyhedron Γ
  have hP_comp : IsCompact P := isCompact_sensitivityPolyhedron Γ
  have hK_conv : Convex ℝ KΛ := convex_conicHull hΛ_conv
  have hEq1 :
      sInf ((fun ϱ ↦ sSup ((fun w ↦ extendedPayoff q t w ϱ) '' Λ)) '' P) =
        sInf ((fun ϱ ↦ sSup ((fun B ↦ ((quadraticPayoff q t B ϱ : ℝ) : EReal)) '' KΛ)) '' P) := by
    congr 1
    exact Set.image_congr fun ϱ hϱ ↦
      sSup_extendedPayoff_eq_sSup_conicHull_of_mem_sensitivityPolyhedron q t Λ hϱ
  have hEq2 :
      sInf ((fun ϱ ↦ sSup ((fun B ↦ ((quadraticPayoff q t B ϱ : ℝ) : EReal)) '' KΛ)) '' P) =
        sSup ((fun B ↦ sInf ((fun ϱ ↦ ((quadraticPayoff q t B ϱ : ℝ) : EReal)) '' P)) '' KΛ) := by
    let L : EuclideanSpace ℝ (Fin K) → (∀ i : Fin I, Fin (n i) → ℝ) → ℝ :=
      fun B ϱ ↦ -quadraticPayoff q t B ϱ
    have hsion := Optimization.iSup_iInf_eq_iInf_iSup_of_convexOn_concaveOn
      (X := KΛ) (Y := P) (L := L) hP_ne hP_conv hP_comp
      (fun ϱ _ ↦ (continuous_quadraticPayoff_left q t ϱ).neg.continuousOn)
      (fun ϱ hϱ ↦ (concaveOn_quadraticPayoff_of_nonneg q t
        (fun B ↦ quadFormCov_nonneg q hϱ.1 hϱ.2.1 B) hK_conv).neg)
      (fun B _ ↦ (continuous_quadraticPayoff_right q t B).neg.continuousOn)
      (fun B _ ↦ (convexOn_quadraticPayoff_sensitivityPolyhedron q t B Γ).neg)
    have hneg := congrArg Neg.neg hsion
    simp only [L, EReal.coe_neg] at hneg
    simp only [neg_iSup_ereal, neg_iInf_ereal, neg_neg] at hneg
    simpa only [sInf_image, sSup_image] using hneg
  have hray_swap : ∀ w : EuclideanSpace ℝ (Fin K),
      sInf ((fun ϱ ↦ extendedPayoff q t w ϱ) '' P) =
        sSup ((fun s : ℝ ↦ sInf ((fun ϱ ↦
          ((quadraticPayoff q t (s • w) ϱ : ℝ) : EReal)) '' P)) '' Set.Ici (0 : ℝ)) := by
    intro w
    let L : ℝ → (∀ i : Fin I, Fin (n i) → ℝ) → ℝ :=
      fun s ϱ ↦ -quadraticPayoff q t (s • w) ϱ
    have hsion := Optimization.iSup_iInf_eq_iInf_iSup_of_convexOn_concaveOn
      (X := Set.Ici (0 : ℝ)) (Y := P) (L := L) hP_ne hP_conv hP_comp
      (fun ϱ _ ↦ ((continuous_quadraticPayoff_left q t ϱ).comp
        (continuous_id.smul continuous_const)).neg.continuousOn)
      (fun ϱ hϱ ↦ ((concaveOn_quadraticPayoff_of_nonneg q t
        (fun B ↦ quadFormCov_nonneg q hϱ.1 hϱ.2.1 B) (convex_univ)).comp_linearMap
        ((LinearMap.id (R := ℝ)).smulRight w)).subset
        (fun _ _ ↦ trivial) (convex_Ici 0) |>.neg)
      (fun s _ ↦ (continuous_quadraticPayoff_right q t (s • w)).neg.continuousOn)
      (fun s _ ↦ (convexOn_quadraticPayoff_sensitivityPolyhedron q t (s • w) Γ).neg)
    have hneg := congrArg Neg.neg hsion
    simp only [L, EReal.coe_neg] at hneg
    simp only [neg_iSup_ereal, neg_iInf_ereal, neg_neg] at hneg
    have h1 : sInf ((fun ϱ ↦ extendedPayoff q t w ϱ) '' P) =
        sInf ((fun ϱ ↦ sSup ((fun s : ℝ ↦
          ((quadraticPayoff q t (s • w) ϱ : ℝ) : EReal)) '' Set.Ici (0 : ℝ))) '' P) := by
      congr 1
      exact Set.image_congr fun ϱ hϱ ↦
        extendedPayoff_eq_sSup_ray q t w (quadFormCov_nonneg q hϱ.1 hϱ.2.1 w)
    rw [h1]
    simpa only [sInf_image, sSup_image] using hneg
  have hEq3 :
      sSup ((fun B ↦ sInf ((fun ϱ ↦ ((quadraticPayoff q t B ϱ : ℝ) : EReal)) '' P)) '' KΛ) =
        sSup ((fun w ↦ sInf ((fun ϱ ↦ extendedPayoff q t w ϱ) '' P)) '' Λ) := by
    refine le_antisymm ?_ ?_
    · refine sSup_le ?_
      rintro _ ⟨B, ⟨w, hw, s, hs, rfl⟩, rfl⟩
      refine le_trans ?_ (le_sSup ⟨w, hw, rfl⟩)
      dsimp only
      rw [hray_swap w]
      exact le_sSup ⟨s, hs, rfl⟩
    · refine sSup_le ?_
      rintro _ ⟨w, hw, rfl⟩
      dsimp only
      rw [hray_swap w]
      refine sSup_le ?_
      rintro _ ⟨s, hs, rfl⟩
      exact le_sSup ⟨s • w, ⟨w, hw, s, hs, rfl⟩, rfl⟩
  exact ⟨hEq1, hEq2, hEq3⟩

/-- Extended-real minimax equality: for any nonempty convex set $\Lambda \subseteq \mathbb{R}^K$,
$\forall i, 0 < n_i$, and $1 \le \Gamma$,
$\inf_{\varrho \in \mathcal{P}_\Gamma} \sup_{\lambda \in \Lambda} F(\lambda, \varrho) =
\sup_{\lambda \in \Lambda} \inf_{\varrho \in \mathcal{P}_\Gamma} F(\lambda, \varrho)$. -/
theorem minimax_extendedPayoff
    (q : ∀ i : Fin I, Fin (n i) → Fin K → ℝ)
    (t : EuclideanSpace ℝ (Fin K))
    {Λ : Set (EuclideanSpace ℝ (Fin K))}
    (hΛ_ne : Λ.Nonempty) (hΛ_conv : Convex ℝ Λ)
    (hI : ∀ i, 0 < n i) {Γ : ℝ} (hΓ : 1 ≤ Γ) :
    sInf ((fun ϱ ↦ sSup ((fun w ↦ extendedPayoff q t w ϱ) '' Λ)) ''
        sensitivityPolyhedron I n Γ) =
      sSup ((fun w ↦ sInf ((fun ϱ ↦ extendedPayoff q t w ϱ) ''
        sensitivityPolyhedron I n Γ)) '' Λ) := by
  obtain ⟨h1, h2, h3⟩ := minimax_extendedPayoff_chain q t hΛ_ne hΛ_conv hI hΓ
  exact h1.trans (h2.trans h3)

/-- Joint outer-minimum attainment and extended-real minimax equality on
`sensitivityPolyhedron I n Γ`. -/
theorem exists_minimax_extendedPayoff
    (q : ∀ i : Fin I, Fin (n i) → Fin K → ℝ)
    (t : EuclideanSpace ℝ (Fin K))
    {Λ : Set (EuclideanSpace ℝ (Fin K))}
    (hΛ_ne : Λ.Nonempty) (hΛ_conv : Convex ℝ Λ)
    (hI : ∀ i, 0 < n i) {Γ : ℝ} (hΓ : 1 ≤ Γ) :
    ∃ ϱStar ∈ sensitivityPolyhedron I n Γ,
      sSup ((fun w ↦ extendedPayoff q t w ϱStar) '' Λ) =
        sInf ((fun ϱ ↦ sSup ((fun w ↦ extendedPayoff q t w ϱ) '' Λ)) ''
          sensitivityPolyhedron I n Γ) ∧
      sInf ((fun ϱ ↦ sSup ((fun w ↦ extendedPayoff q t w ϱ) '' Λ)) ''
          sensitivityPolyhedron I n Γ) =
        sSup ((fun w ↦ sInf ((fun ϱ ↦ extendedPayoff q t w ϱ) ''
          sensitivityPolyhedron I n Γ)) '' Λ) := by
  obtain ⟨ϱStar, hϱStar, hatt⟩ := exists_isMinOn_sSup_extendedPayoff q t Λ hI hΓ
  exact ⟨ϱStar, hϱStar, hatt, minimax_extendedPayoff q t hΛ_ne hΛ_conv hI hΓ⟩

end MinimaxTheorem

/-! ### 2. Orthant and Simplex Corollaries and Ray-Rescaling Bridge -/

section Corollaries

variable {I K : ℕ} {n : Fin I → ℕ}

/-- Minimax equality for `extendedPayoff` over the nonnegative orthant `nonnegOrthant K`. -/
theorem minimax_extendedPayoff_nonnegOrthant
    (q : ∀ i : Fin I, Fin (n i) → Fin K → ℝ)
    (t : EuclideanSpace ℝ (Fin K))
    (hI : ∀ i, 0 < n i) {Γ : ℝ} (hΓ : 1 ≤ Γ) :
    sInf ((fun ϱ ↦ sSup ((fun w ↦ extendedPayoff q t w ϱ) '' nonnegOrthant K)) ''
        sensitivityPolyhedron I n Γ) =
      sSup ((fun w ↦ sInf ((fun ϱ ↦ extendedPayoff q t w ϱ) ''
        sensitivityPolyhedron I n Γ)) '' nonnegOrthant K) :=
  minimax_extendedPayoff q t ⟨0, fun _ ↦ le_rfl⟩ (convex_nonnegOrthant K) hI hΓ

/-- Minimax equality for `extendedPayoff` over the probability simplex `probSimplex K`
(for `0 < K`). -/
theorem minimax_extendedPayoff_probSimplex
    (q : ∀ i : Fin I, Fin (n i) → Fin K → ℝ)
    (t : EuclideanSpace ℝ (Fin K))
    (hK : 0 < K) (hI : ∀ i, 0 < n i) {Γ : ℝ} (hΓ : 1 ≤ Γ) :
    sInf ((fun ϱ ↦ sSup ((fun w ↦ extendedPayoff q t w ϱ) '' probSimplex K)) ''
        sensitivityPolyhedron I n Γ) =
      sSup ((fun w ↦ sInf ((fun ϱ ↦ extendedPayoff q t w ϱ) ''
        sensitivityPolyhedron I n Γ)) '' probSimplex K) :=
  minimax_extendedPayoff q t (probSimplex_nonempty hK) (convex_probSimplex K) hI hΓ

/-- The punctured nonnegative orthant `nonnegOrthant K \ {0}` is convex over `ℝ`. -/
theorem convex_nonnegOrthant_ne_zero (K : ℕ) :
    Convex ℝ (nonnegOrthant K \ {0}) := by
  rintro u ⟨hu, hu0⟩ v ⟨hv, hv0⟩ a b ha hb hab
  refine ⟨convex_nonnegOrthant K hu hv ha hb hab, fun hzero ↦ ?_⟩
  have hsum_u : 0 < ∑ k : Fin K, u k := sum_pos_of_mem_nonnegOrthant_ne_zero hu hu0
  have hsum_v : 0 < ∑ k : Fin K, v k := sum_pos_of_mem_nonnegOrthant_ne_zero hv hv0
  have hsum_comb : a * (∑ k : Fin K, u k) + b * (∑ k : Fin K, v k) = 0 := by
    have hzero' : a • u + b • v = 0 := hzero
    have h0 : ∑ k : Fin K, (a • u + b • v) k = 0 := by
      simp [hzero']
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum] at h0
    exact h0
  rcases eq_or_lt_of_le ha with rfl | hapos
  · rw [zero_add] at hab
    rw [hab, one_mul, zero_mul, zero_add] at hsum_comb
    linarith
  · have hpos1 : 0 < a * ∑ k : Fin K, u k := mul_pos hapos hsum_u
    have hnonneg2 : 0 ≤ b * ∑ k : Fin K, v k := mul_nonneg hb hsum_v.le
    linarith

/-- Minimax equality for `extendedPayoff` over the punctured nonnegative orthant
`nonnegOrthant K \ {0}` (for `0 < K`). -/
theorem minimax_extendedPayoff_nonnegOrthant_ne_zero
    (q : ∀ i : Fin I, Fin (n i) → Fin K → ℝ)
    (t : EuclideanSpace ℝ (Fin K))
    (hK : 0 < K) (hI : ∀ i, 0 < n i) {Γ : ℝ} (hΓ : 1 ≤ Γ) :
    sInf ((fun ϱ ↦ sSup ((fun w ↦ extendedPayoff q t w ϱ) ''
        (nonnegOrthant K \ {0}))) '' sensitivityPolyhedron I n Γ) =
      sSup ((fun w ↦ sInf ((fun ϱ ↦ extendedPayoff q t w ϱ) ''
        sensitivityPolyhedron I n Γ)) '' (nonnegOrthant K \ {0})) := by
  have hne : (nonnegOrthant K \ {0}).Nonempty := by
    refine ⟨simplexVertex0 K,
      probSimplex_subset_nonnegOrthant K (simplexVertex0_mem_probSimplex hK),
      fun h0 ↦ ?_⟩
    have h0' : simplexVertex0 K = 0 := h0
    have hcoord := congrArg (fun x : EuclideanSpace ℝ (Fin K) ↦ x ⟨0, hK⟩) h0'
    simp [simplexVertex0_apply hK] at hcoord
  exact minimax_extendedPayoff q t hne (convex_nonnegOrthant_ne_zero K) hI hΓ

/-- Positive-homogeneity ray-rescaling bridge: the minimax value over `nonnegOrthant K \ {0}`
coincides with the maximin value over `probSimplex K` (for `0 < K`). -/
theorem minimax_nonnegOrthant_ne_zero_eq_probSimplex
    (q : ∀ i : Fin I, Fin (n i) → Fin K → ℝ)
    (t : EuclideanSpace ℝ (Fin K))
    (hK : 0 < K) (hI : ∀ i, 0 < n i) {Γ : ℝ} (hΓ : 1 ≤ Γ) :
    sInf ((fun ϱ ↦ sSup ((fun w ↦ extendedPayoff q t w ϱ) ''
        (nonnegOrthant K \ {0}))) '' sensitivityPolyhedron I n Γ) =
      sSup ((fun w ↦ sInf ((fun ϱ ↦ extendedPayoff q t w ϱ) ''
        sensitivityPolyhedron I n Γ)) '' probSimplex K) := by
  have himg : ∀ ϱ : ∀ i : Fin I, Fin (n i) → ℝ,
      (fun w ↦ extendedPayoff q t w ϱ) '' (nonnegOrthant K \ {0}) =
        (fun w ↦ extendedPayoff q t w ϱ) '' probSimplex K := by
    intro ϱ
    ext y
    constructor
    · rintro ⟨w, ⟨hw, hw0⟩, rfl⟩
      set c : ℝ := ∑ k : Fin K, w k
      have hc_pos : 0 < c := sum_pos_of_mem_nonnegOrthant_ne_zero hw hw0
      refine ⟨c⁻¹ • w, rescaled_mem_probSimplex hw hw0, ?_⟩
      exact extendedPayoff_smul_left q t w ϱ (inv_pos.mpr hc_pos)
    · rintro ⟨w, hw, rfl⟩
      refine ⟨w, ⟨probSimplex_subset_nonnegOrthant K hw, fun h0 ↦ ?_⟩, rfl⟩
      have h0' : w = 0 := h0
      have hsum := (mem_probSimplex_iff.mp hw).2
      rw [h0'] at hsum
      simp at hsum
  have hcone_eq :
      sInf ((fun ϱ ↦ sSup ((fun w ↦ extendedPayoff q t w ϱ) ''
          (nonnegOrthant K \ {0}))) '' sensitivityPolyhedron I n Γ) =
        sInf ((fun ϱ ↦ sSup ((fun w ↦ extendedPayoff q t w ϱ) '' probSimplex K)) ''
          sensitivityPolyhedron I n Γ) := by
    congr 1
    exact Set.image_congr fun ϱ _ ↦ congrArg sSup (himg ϱ)
  exact hcone_eq.trans (minimax_extendedPayoff_probSimplex q t hK hI hΓ)

end Corollaries

/-! ### 3. Weak Minimax Inequality and Strict Basis Counterexample -/

section WeakMinimaxAndCounterexample

variable {I K : ℕ} {n : Fin I → ℕ}

/-- General weak minimax inequality for `extendedPayoff` over an arbitrary (not necessarily convex)
set $\Lambda \subseteq \mathbb{R}^K$. -/
theorem weak_minimax_extendedPayoff
    (q : ∀ i : Fin I, Fin (n i) → Fin K → ℝ)
    (t : EuclideanSpace ℝ (Fin K))
    (Λ : Set (EuclideanSpace ℝ (Fin K)))
    (Γ : ℝ) :
    sSup ((fun w ↦ sInf ((fun ϱ ↦ extendedPayoff q t w ϱ) ''
        sensitivityPolyhedron I n Γ)) '' Λ) ≤
      sInf ((fun ϱ ↦ sSup ((fun w ↦ extendedPayoff q t w ϱ) '' Λ)) ''
        sensitivityPolyhedron I n Γ) := by
  simpa only [sSup_image, sInf_image] using
    Optimization.iSup_iInf_le_iInf_iSup
      (sensitivityPolyhedron I n Γ) Λ (fun ϱ w ↦ extendedPayoff q t w ϱ)

/-- Concrete $I = 2, n = (2, 2), K = 2, \Gamma = 2$ matched-pair counterexample on the non-convex
standard basis set $\Lambda = \{\mathbf{e}_0, \mathbf{e}_1\} \subset \mathbb{R}^2$: each
individual coordinate can be explained away in $\mathcal{P}_2$ ($\sup_{\lambda \in \Lambda}
\inf_{\varrho \in \mathcal{P}_2} F(\lambda, \varrho) = 0$), yet no single confounder
$\varrho \in \mathcal{P}_2$ simultaneously explains away both coordinates
($\inf_{\varrho \in \mathcal{P}_2} \sup_{\lambda \in \Lambda} F(\lambda, \varrho) > 0$),
demonstrating strict minimax inequality and sharpness of convexity of $\Lambda$. -/
theorem exists_strict_minimax_gap_on_basis :
    let n : Fin 2 → ℕ := fun _ ↦ 2
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    let Λ : Set (EuclideanSpace ℝ (Fin 2)) := {e₀, e₁}
    ∃ (q : ∀ i : Fin 2, Fin (n i) → Fin 2 → ℝ) (t : EuclideanSpace ℝ (Fin 2)),
      ¬ Convex ℝ Λ ∧
        (∀ w ∈ Λ, sInf ((fun ϱ ↦ extendedPayoff q t w ϱ) ''
          sensitivityPolyhedron 2 n 2) = 0) ∧
        sSup ((fun w ↦ sInf ((fun ϱ ↦ extendedPayoff q t w ϱ) ''
          sensitivityPolyhedron 2 n 2)) '' Λ) = 0 ∧
        0 < sInf ((fun ϱ ↦ sSup ((fun w ↦ extendedPayoff q t w ϱ) '' Λ)) ''
          sensitivityPolyhedron 2 n 2) ∧
        sSup ((fun w ↦ sInf ((fun ϱ ↦ extendedPayoff q t w ϱ) ''
          sensitivityPolyhedron 2 n 2)) '' Λ) <
          sInf ((fun ϱ ↦ sSup ((fun w ↦ extendedPayoff q t w ϱ) '' Λ)) ''
            sensitivityPolyhedron 2 n 2) := by
  intro n e₀ e₁ Λ
  let q : ∀ i : Fin 2, Fin 2 → Fin 2 → ℝ := fun i j k ↦
    if i = 0 ∧ j = 0 ∧ k = 0 then 1
    else if i = 0 ∧ j = 1 ∧ k = 1 then 1
    else if i = 1 ∧ j = 0 ∧ k = 0 then 1
    else if i = 1 ∧ j = 1 ∧ k = 1 then 2
    else 0
  let t : EuclideanSpace ℝ (Fin 2) :=
    (WithLp.equiv 2 (Fin 2 → ℝ)).symm fun k ↦
      if k = 0 then 4 / 3 else 2
  have ht0 : t 0 = 4 / 3 := rfl
  have ht1 : t 1 = 2 := rfl
  have he0_mem : e₀ ∈ Λ := Set.mem_insert e₀ {e₁}
  have he1_mem : e₁ ∈ Λ := Set.mem_insert_of_mem e₀ (Set.mem_singleton e₁)
  have hnonconv : ¬ Convex ℝ Λ := by
    intro hconv
    have hmid : (1 / 2 : ℝ) • e₀ + (1 / 2 : ℝ) • e₁ ∈ Λ :=
      hconv he0_mem he1_mem (by norm_num) (by norm_num) (by norm_num)
    rcases hmid with h | h
    · have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h
      simp [e₀, e₁] at h0
    · have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h
      simp [e₀, e₁] at h0
  have hmean_vals : ∀ ϱ : ∀ i : Fin 2, Fin 2 → ℝ,
      nullMean q ϱ 0 = ϱ 0 0 + ϱ 1 0 ∧ nullMean q ϱ 1 = ϱ 0 1 + 2 * ϱ 1 1 := by
    intro ϱ
    constructor
    · rw [nullMean_apply, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
      simp [q]
    · rw [nullMean_apply, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
      simp [q]
  have hcov_vals : ∀ ϱ : ∀ i : Fin 2, Fin 2 → ℝ,
      (∀ i, ∑ j, ϱ i j = 1) →
      quadFormCov q ϱ e₀ = ϱ 0 0 * ϱ 0 1 + ϱ 1 0 * ϱ 1 1 ∧
        quadFormCov q ϱ e₁ = ϱ 0 0 * ϱ 0 1 + 4 * (ϱ 1 0 * ϱ 1 1) := by
    intro ϱ hsum
    have hs0 : ϱ 0 0 + ϱ 0 1 = 1 := by have h := hsum 0; rw [Fin.sum_univ_two] at h; exact h
    have hs1 : ϱ 1 0 + ϱ 1 1 = 1 := by have h := hsum 1; rw [Fin.sum_univ_two] at h; exact h
    constructor
    · rw [quadFormCov_eq_sum_variance, Fin.sum_univ_two]
      have h0 : ∑ j : Fin 2, ϱ 0 j * (∑ k : Fin 2, e₀ k * q 0 j k) ^ 2 -
          (∑ j : Fin 2, ϱ 0 j * (∑ k : Fin 2, e₀ k * q 0 j k)) ^ 2 = ϱ 0 0 * ϱ 0 1 := by
        simp only [Fin.sum_univ_two, e₀, PiLp.single_apply, q]
        norm_num
        calc ϱ 0 0 - ϱ 0 0 ^ 2 = ϱ 0 0 * (1 - ϱ 0 0) := by ring
          _ = ϱ 0 0 * ϱ 0 1 := by rw [← hs0]; ring
      have h1 : ∑ j : Fin 2, ϱ 1 j * (∑ k : Fin 2, e₀ k * q 1 j k) ^ 2 -
          (∑ j : Fin 2, ϱ 1 j * (∑ k : Fin 2, e₀ k * q 1 j k)) ^ 2 = ϱ 1 0 * ϱ 1 1 := by
        simp only [Fin.sum_univ_two, e₀, PiLp.single_apply, q]
        norm_num
        calc ϱ 1 0 - ϱ 1 0 ^ 2 = ϱ 1 0 * (1 - ϱ 1 0) := by ring
          _ = ϱ 1 0 * ϱ 1 1 := by rw [← hs1]; ring
      exact congrArg₂ (· + ·) h0 h1
    · rw [quadFormCov_eq_sum_variance, Fin.sum_univ_two]
      have h0 : ∑ j : Fin 2, ϱ 0 j * (∑ k : Fin 2, e₁ k * q 0 j k) ^ 2 -
          (∑ j : Fin 2, ϱ 0 j * (∑ k : Fin 2, e₁ k * q 0 j k)) ^ 2 = ϱ 0 0 * ϱ 0 1 := by
        simp only [Fin.sum_univ_two, e₁, PiLp.single_apply, q]
        norm_num
        calc ϱ 0 1 - ϱ 0 1 ^ 2 = ϱ 0 1 * (1 - ϱ 0 1) := by ring
          _ = ϱ 0 0 * ϱ 0 1 := by rw [← hs0]; ring
      have h1 : ∑ j : Fin 2, ϱ 1 j * (∑ k : Fin 2, e₁ k * q 1 j k) ^ 2 -
          (∑ j : Fin 2, ϱ 1 j * (∑ k : Fin 2, e₁ k * q 1 j k)) ^ 2 = 4 * (ϱ 1 0 * ϱ 1 1) := by
        simp only [Fin.sum_univ_two, e₁, PiLp.single_apply, q]
        norm_num
        calc ϱ 1 1 * 4 - (ϱ 1 1 * 2) ^ 2 = 4 * (ϱ 1 1 * (1 - ϱ 1 1)) := by ring
          _ = 4 * (ϱ 1 0 * ϱ 1 1) := by rw [← hs1]; ring
      exact congrArg₂ (· + ·) h0 h1
  have hinner_vals : ∀ ϱ : ∀ i : Fin 2, Fin 2 → ℝ,
      ⟪e₀, t - nullMean q ϱ⟫_ℝ = 4 / 3 - (ϱ 0 0 + ϱ 1 0) ∧
        ⟪e₁, t - nullMean q ϱ⟫_ℝ = 2 - (ϱ 0 1 + 2 * ϱ 1 1) := by
    intro ϱ
    obtain ⟨hm0, hm1⟩ := hmean_vals ϱ
    constructor
    · rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
      simp only [Fin.isValue, PiLp.sub_apply, star_trivial, e₀, PiLp.single_apply,
        ↓reduceIte, mul_one, Fin.reduceEq, mul_zero, add_zero]
      rw [ht0, hm0]
    · rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
      simp only [Fin.isValue, PiLp.sub_apply, star_trivial, e₁, PiLp.single_apply,
        Fin.reduceEq, ↓reduceIte, mul_zero, mul_one, zero_add]
      rw [ht1, hm1]
  let ϱ₀ : ∀ i : Fin 2, Fin 2 → ℝ := fun _ j ↦ if j = 0 then 2 / 3 else 1 / 3
  have hϱ₀_mem : ϱ₀ ∈ sensitivityPolyhedron 2 n 2 := by
    refine ⟨fun i ↦ by rw [Fin.sum_univ_two]; norm_num [ϱ₀],
      fun i j ↦ by fin_cases j <;> norm_num [ϱ₀],
      fun i j j' ↦ by fin_cases j <;> fin_cases j' <;> norm_num [ϱ₀]⟩
  have hpayoff_e0 : extendedPayoff q t e₀ ϱ₀ = 0 := by
    have hV : quadFormCov q ϱ₀ e₀ = 4 / 9 := by
      rw [(hcov_vals ϱ₀ hϱ₀_mem.1).1]
      norm_num [ϱ₀]
    have ha : ⟪e₀, t - nullMean q ϱ₀⟫_ℝ = 0 := by
      rw [(hinner_vals ϱ₀).1]
      norm_num [ϱ₀]
    rw [extendedPayoff_of_pos (by rw [hV]; norm_num), ha]
    simp
  let ϱ₁ : ∀ i : Fin 2, Fin 2 → ℝ := fun _ j ↦ if j = 0 then 1 / 3 else 2 / 3
  have hϱ₁_mem : ϱ₁ ∈ sensitivityPolyhedron 2 n 2 := by
    refine ⟨fun i ↦ by rw [Fin.sum_univ_two]; norm_num [ϱ₁],
      fun i j ↦ by fin_cases j <;> norm_num [ϱ₁],
      fun i j j' ↦ by fin_cases j <;> fin_cases j' <;> norm_num [ϱ₁]⟩
  have hpayoff_e1 : extendedPayoff q t e₁ ϱ₁ = 0 := by
    have hV : quadFormCov q ϱ₁ e₁ = 10 / 9 := by
      rw [(hcov_vals ϱ₁ hϱ₁_mem.1).2]
      norm_num [ϱ₁]
    have ha : ⟪e₁, t - nullMean q ϱ₁⟫_ℝ = 0 := by
      rw [(hinner_vals ϱ₁).2]
      norm_num [ϱ₁]
    rw [extendedPayoff_of_pos (by rw [hV]; norm_num), ha]
    simp
  have hinf_each : ∀ w ∈ Λ,
      sInf ((fun ϱ ↦ extendedPayoff q t w ϱ) '' sensitivityPolyhedron 2 n 2) = 0 := by
    intro w hw
    refine le_antisymm ?_ (le_sInf fun y ⟨ϱ, _, hy⟩ ↦ hy ▸ extendedPayoff_nonneg q t w ϱ)
    rcases hw with rfl | rfl
    · exact hpayoff_e0 ▸ sInf_le ⟨ϱ₀, hϱ₀_mem, rfl⟩
    · exact hpayoff_e1 ▸ sInf_le ⟨ϱ₁, hϱ₁_mem, rfl⟩
  have hmaximin_zero :
      sSup ((fun w ↦ sInf ((fun ϱ ↦ extendedPayoff q t w ϱ) ''
        sensitivityPolyhedron 2 n 2)) '' Λ) = 0 := by
    refine le_antisymm ?_ ?_
    · refine sSup_le ?_
      rintro _ ⟨w, hw, rfl⟩
      exact (hinf_each w hw).le
    · exact (hinf_each e₀ he0_mem) ▸ le_sSup ⟨e₀, he0_mem, rfl⟩
  have hminimax_pos :
      0 < sInf ((fun ϱ ↦ sSup ((fun w ↦ extendedPayoff q t w ϱ) '' Λ)) ''
        sensitivityPolyhedron 2 n 2) := by
    have hlb : ((4 / 45 : ℝ) : EReal) ≤
        sInf ((fun ϱ ↦ sSup ((fun w ↦ extendedPayoff q t w ϱ) '' Λ)) ''
          sensitivityPolyhedron 2 n 2) := by
      refine le_sInf ?_
      rintro _ ⟨ϱ, hϱ, rfl⟩
      have hs0 : ϱ 0 0 + ϱ 0 1 = 1 := by
        have h := hϱ.1 0
        rw [Fin.sum_univ_two] at h
        exact h
      have hs1 : ϱ 1 0 + ϱ 1 1 = 1 := by
        have h := hϱ.1 1
        rw [Fin.sum_univ_two] at h
        exact h
      have h00_pos : 0 < ϱ 0 0 := sensitivityPolyhedron_pos_of_mem hϱ 0 0
      have h01_pos : 0 < ϱ 0 1 := sensitivityPolyhedron_pos_of_mem hϱ 0 1
      have h10_pos : 0 < ϱ 1 0 := sensitivityPolyhedron_pos_of_mem hϱ 1 0
      have h11_pos : 0 < ϱ 1 1 := sensitivityPolyhedron_pos_of_mem hϱ 1 1
      have h00_le : ϱ 0 0 ≤ 2 / 3 := by
        have hratio := hϱ.2.2 0 0 1
        linarith
      have hp0_le : ϱ 0 0 * ϱ 0 1 ≤ 1 / 4 := by
        nlinarith [sq_nonneg (ϱ 0 0 - 1 / 2)]
      have hp1_le : ϱ 1 0 * ϱ 1 1 ≤ 1 / 4 := by
        nlinarith [sq_nonneg (ϱ 1 0 - 1 / 2)]
      obtain ⟨ha0, ha1⟩ := hinner_vals ϱ
      obtain ⟨hv0, hv1⟩ := hcov_vals ϱ hϱ.1
      have hcomb_ge : 1 ≤ 2 * ⟪e₀, t - nullMean q ϱ⟫_ℝ + ⟪e₁, t - nullMean q ϱ⟫_ℝ := by
        linarith
      rcases le_or_gt (1 / 3 : ℝ) ⟪e₀, t - nullMean q ϱ⟫_ℝ with hge0 | hlt0
      · refine le_trans ?_ (le_sSup ⟨e₀, he0_mem, rfl⟩)
        dsimp only
        have hv0_pos : 0 < quadFormCov q ϱ e₀ := by
          rw [hv0]; positivity
        have hv0_le : quadFormCov q ϱ e₀ ≤ 1 / 2 := by
          rw [hv0]; linarith
        rw [extendedPayoff_of_pos hv0_pos, EReal.coe_le_coe_iff,
          max_eq_right (by linarith)]
        have hnum : (1 / 9 : ℝ) ≤ ⟪e₀, t - nullMean q ϱ⟫_ℝ ^ 2 := by nlinarith
        calc (4 / 45 : ℝ) ≤ 2 / 9 := by norm_num
          _ = (1 / 9 : ℝ) / (1 / 2 : ℝ) := by norm_num
          _ ≤ ⟪e₀, t - nullMean q ϱ⟫_ℝ ^ 2 / quadFormCov q ϱ e₀ :=
            div_le_div₀ (sq_nonneg _) hnum hv0_pos hv0_le
      · have hge1 : (1 / 3 : ℝ) ≤ ⟪e₁, t - nullMean q ϱ⟫_ℝ := by linarith
        refine le_trans ?_ (le_sSup ⟨e₁, he1_mem, rfl⟩)
        dsimp only
        have hv1_pos : 0 < quadFormCov q ϱ e₁ := by
          rw [hv1]; positivity
        have hv1_le : quadFormCov q ϱ e₁ ≤ 5 / 4 := by
          rw [hv1]; linarith
        rw [extendedPayoff_of_pos hv1_pos, EReal.coe_le_coe_iff,
          max_eq_right (by linarith)]
        have hnum : (1 / 9 : ℝ) ≤ ⟪e₁, t - nullMean q ϱ⟫_ℝ ^ 2 := by nlinarith
        calc (4 / 45 : ℝ) = (1 / 9 : ℝ) / (5 / 4 : ℝ) := by norm_num
          _ ≤ ⟪e₁, t - nullMean q ϱ⟫_ℝ ^ 2 / quadFormCov q ϱ e₁ :=
            div_le_div₀ (sq_nonneg _) hnum hv1_pos hv1_le
    exact lt_of_lt_of_le (EReal.coe_pos.mpr (by norm_num)) hlb
  exact ⟨q, t, hnonconv, hinf_each, hmaximin_zero, hminimax_pos, hmaximin_zero ▸ hminimax_pos⟩

end WeakMinimaxAndCounterexample

end

end Papers.arxiv_2606_04416
