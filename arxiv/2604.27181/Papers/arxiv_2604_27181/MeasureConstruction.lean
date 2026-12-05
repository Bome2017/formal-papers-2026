module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anna Kazakova, "Sidon-type inequalities for
   $p$-adic analogues of Rademacher chaos", arXiv:2604.27181, https://arxiv.org/abs/2604.27181.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.SidonChaos.VilenkinRiesz
public import Mathlib.LinearAlgebra.Lagrange
public import Papers.arxiv_2604_27181.Basic

/-!
# Riesz--Rademacher Product Measures and Chaos Selector Measures

Section 2 measure constructions for A. D. Kazakova, *"Sidon-type inequalities for $p$-adic
analogues of Rademacher chaos"* (`Sidon-property.tex`, lines
85–223): $L^1$-normalized generalized Riesz--Rademacher product densities, Lemma 1 single-sequence
selector measures for $J = (j_k)_{k=0}^\infty$ via Vandermonde/Lagrange interpolation independent
of $J$ and $p$, Lemma 2 chaos-level selector measures isolating $N_s$ within $\bigsqcup_{j=1}^d
N_j$, and explicit `p = 3, d = 2` non-vacuity witnesses.

## Main declarations

- `Papers.arxiv_2604_27181.integral_norm_rieszRademacherDensity`,
  `Papers.arxiv_2604_27181.rieszRademacherDensity_eq_genRademacher_ae`.
- `Papers.arxiv_2604_27181.lemmaOneRoot`, `Papers.arxiv_2604_27181.lemmaOneCoeffSeq`,
  `Papers.arxiv_2604_27181.lemmaOneBaseFunctional`, `Papers.arxiv_2604_27181.LemmaOneNode`,
  `Papers.arxiv_2604_27181.lemmaOneNodeVal`, `Papers.arxiv_2604_27181.card_lemmaOneNode`,
  `Papers.arxiv_2604_27181.lemmaOneNode_injective`,
  `Papers.arxiv_2604_27181.det_vandermonde_lemmaOneNodeVal`,
  `Papers.arxiv_2604_27181.lemmaOnePoly`, `Papers.arxiv_2604_27181.lemmaOnePoly_eval_zero`,
  `Papers.arxiv_2604_27181.lemmaOnePoly_coeff_zero`, `Papers.arxiv_2604_27181.lemmaOneVarBound`,
  `Papers.arxiv_2604_27181.lemmaOneMeasureFunctional`,
  `Papers.arxiv_2604_27181.norm_lemmaOneMeasureFunctional_le`,
  `Papers.arxiv_2604_27181.addFourierStieltjes_lemmaOneBase_mem`,
  `Papers.arxiv_2604_27181.addFourierStieltjes_lemmaOneMeasure`,
  `Papers.arxiv_2604_27181.exists_measure_selector_single_J`,
  `Papers.arxiv_2604_27181.exists_complexMeasure_selector_single_J`.
- `Papers.arxiv_2604_27181.lemmaTwoWeight`, `Papers.arxiv_2604_27181.lemmaTwoWeight_eq_ite`,
  `Papers.arxiv_2604_27181.lemmaTwoWeight_nonneg`, `Papers.arxiv_2604_27181.sum_lemmaTwoWeight`,
  `Papers.arxiv_2604_27181.vilenkinProdLocalCoeff_lemmaTwoWeight`,
  `Papers.arxiv_2604_27181.lemmaTwoBaseFunctional`,
  `Papers.arxiv_2604_27181.addFourierStieltjes_lemmaTwoBase_of_mem`,
  `Papers.arxiv_2604_27181.lemmaTwoNodeVal`, `Papers.arxiv_2604_27181.lemmaTwoNodeVal_injective`,
  `Papers.arxiv_2604_27181.lemmaTwoPoly`, `Papers.arxiv_2604_27181.lemmaTwoPoly_coeff_zero`,
  `Papers.arxiv_2604_27181.lemmaTwoVarBound`, `Papers.arxiv_2604_27181.lemmaTwoMeasureFunctional`,
  `Papers.arxiv_2604_27181.norm_lemmaTwoMeasureFunctional_le`,
  `Papers.arxiv_2604_27181.addFourierStieltjes_lemmaTwoMeasure`,
  `Papers.arxiv_2604_27181.exists_measure_level_selector`,
  `Papers.arxiv_2604_27181.exists_complexMeasure_level_selector`.
- `Papers.arxiv_2604_27181.lemmaOne_witness_three_two`,
  `Papers.arxiv_2604_27181.lemmaTwo_witness_three_two_one`.

## Source correspondence

- `Sidon-property.tex` (Section 2, lines 85–223):
  - `\eqref{28042248}` (93–96): `MeasureTheory.rieszRademacherFunctional`,
    `MeasureTheory.rieszRademacherFunctional_tendsto`,
    `Papers.arxiv_2604_27181.rieszRademacherDensity_eq_genRademacher_ae`.
  - `\eqref{ravenstvo}` (99–101): `Papers.arxiv_2604_27181.integral_norm_rieszRademacherDensity`.
  - `\label{lemma-1}` (104–193), `\eqref{mera}` (131–133), `\eqref{coef}` (136–138),
    `\eqref{var-nu}` (190–192): `Papers.arxiv_2604_27181.lemmaOneRoot`,
    `Papers.arxiv_2604_27181.lemmaOneCoeffSeq`,
    `Papers.arxiv_2604_27181.lemmaOneBaseFunctional`, `Papers.arxiv_2604_27181.LemmaOneNode`,
    `Papers.arxiv_2604_27181.lemmaOneNodeVal`, `Papers.arxiv_2604_27181.lemmaOneNode_injective`,
    `Papers.arxiv_2604_27181.det_vandermonde_lemmaOneNodeVal`,
    `Papers.arxiv_2604_27181.lemmaOnePoly`, `Papers.arxiv_2604_27181.lemmaOneVarBound`,
    `Papers.arxiv_2604_27181.lemmaOneMeasureFunctional`,
    `Papers.arxiv_2604_27181.norm_lemmaOneMeasureFunctional_le`,
    `Papers.arxiv_2604_27181.addFourierStieltjes_lemmaOneBase_mem`,
    `Papers.arxiv_2604_27181.addFourierStieltjes_lemmaOneMeasure`,
    `Papers.arxiv_2604_27181.exists_measure_selector_single_J`,
    `Papers.arxiv_2604_27181.exists_complexMeasure_selector_single_J`.
  - `\label{lemma-2}` (196–223): `Papers.arxiv_2604_27181.lemmaTwoWeight`,
    `Papers.arxiv_2604_27181.lemmaTwoBaseFunctional`,
    `Papers.arxiv_2604_27181.addFourierStieltjes_lemmaTwoBase_of_mem`,
    `Papers.arxiv_2604_27181.lemmaTwoNodeVal`, `Papers.arxiv_2604_27181.lemmaTwoNodeVal_injective`,
    `Papers.arxiv_2604_27181.lemmaTwoPoly`, `Papers.arxiv_2604_27181.lemmaTwoVarBound`,
    `Papers.arxiv_2604_27181.lemmaTwoMeasureFunctional`,
    `Papers.arxiv_2604_27181.norm_lemmaTwoMeasureFunctional_le`,
    `Papers.arxiv_2604_27181.addFourierStieltjes_lemmaTwoMeasure`,
    `Papers.arxiv_2604_27181.exists_measure_level_selector`,
    `Papers.arxiv_2604_27181.exists_complexMeasure_level_selector`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped BigOperators

namespace Papers.arxiv_2604_27181

/-! ### 1. Riesz--Rademacher Densities and Polynomial Functional Calculus -/

section RieszDensity

/-- Every partial Riesz--Rademacher density has $L^1$ norm and integral equal to `1` on
`VilenkinGroup p`. -/
theorem integral_norm_rieszRademacherDensity {p : ℕ} [NeZero p] {j : ℕ → ℕ} {a : ℕ → ℂ}
    (ha : ∀ k, ‖a k‖ ≤ 1) (hj : ∀ k, 1 ≤ j k ∧ j k < p) (n : ℕ) :
    ∫ g, ‖vilenkinProdDensity p (rieszRademacherWeight p j a) n g‖ ∂(vilenkinHaar p) = 1 ∧
      ∫ g, vilenkinProdDensity p (rieszRademacherWeight p j a) n g ∂(vilenkinHaar p) = 1 := by
  have hint1 : ∫ g, vilenkinProdDensity p (rieszRademacherWeight p j a) n g ∂(vilenkinHaar p) = 1 :=
    integral_vilenkinProdDensity_eq_one (fun k ↦ sum_rieszRademacherWeight a (hj k)) n
  have hnorm_eq : (fun g ↦ (‖vilenkinProdDensity p (rieszRademacherWeight p j a) n g‖ : ℂ)) =
      fun g ↦ vilenkinProdDensity p (rieszRademacherWeight p j a) n g := by
    ext g
    have hnn := vilenkinProdDensity_nonneg_im_zero
      (fun k x ↦ rieszRademacherWeight_nonneg j (ha k) x) n g
    rw [show vilenkinProdDensity p (rieszRademacherWeight p j a) n g =
      ((vilenkinProdDensity p (rieszRademacherWeight p j a) n g).re : ℂ) from
      Complex.ext rfl hnn.2, Complex.norm_real, Real.norm_of_nonneg hnn.1]
  have hc : ((∫ g, ‖vilenkinProdDensity p (rieszRademacherWeight p j a) n g‖
      ∂(vilenkinHaar p) : ℝ) : ℂ) = 1 := by rw [← integral_complex_ofReal, hnorm_eq, hint1]
  exact ⟨Complex.ofReal_injective hc, hint1⟩

/-- Almost-everywhere identification of the partial product density on `VilenkinGroup p` with the
pullback along `vilenkinToUnit p` of the generalized Rademacher partial product on `[0, 1)`. -/
theorem rieszRademacherDensity_eq_genRademacher_ae {p : ℕ} [NeZero p] (hp : 1 < p)
    (j : ℕ → ℕ) (a : ℕ → ℂ) (n : ℕ) :
    vilenkinProdDensity p (rieszRademacherWeight p j a) n =ᵐ[vilenkinHaar p]
      fun g ↦ ∏ k ∈ Finset.range n, (1 + (1 / 2 : ℂ) *
        (a k * genRademacher p k (vilenkinToUnit p g) ^ j k +
          star (a k * genRademacher p k (vilenkinToUnit p g) ^ j k))) := by
  filter_upwards [ae_vilenkinToUnit_mem_Ico_and_realDigit (p := p) hp] with g hg
  rw [vilenkinProdDensity_def]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  have hw := rieszRademacherWeight_eval_coord p j a k g
  have him : (1 + (1 / 2 : ℂ) * (a k * vilenkinCoordChar p k g ^ j k +
      star (a k * vilenkinCoordChar p k g ^ j k))).im = 0 := by
    simp only [Complex.add_im, Complex.one_im, Complex.mul_im, Complex.star_def, Complex.conj_im,
      Complex.conj_re, Complex.add_re]; norm_num
  have hre : (1 + (1 / 2 : ℂ) * (a k * vilenkinCoordChar p k g ^ j k +
      star (a k * vilenkinCoordChar p k g ^ j k))).re =
      1 + (a k * vilenkinCoordChar p k g ^ j k).re := by
    simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.star_def, Complex.conj_re]
    norm_num; ring
  rw [← show vilenkinCoordChar p k g = genRademacher p k (vilenkinToUnit p g) by
    rw [vilenkinCoordChar_eq_walshRoot_pow, genRademacher_eq_walshRoot (by omega) k hg.1.1, hg.2 k]]
  exact Complex.ext (by simpa [Complex.ofReal_re, hw] using hre.symm)
    (by simpa [Complex.ofReal_im] using him.symm)

private lemma addFourierStieltjes_poly_eval {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [CompactSpace G] (P : Polynomial ℂ)
    (ρ : StrongDual ℂ C(G, ℂ)) (γ : Additive (PontryaginDual (Multiplicative G))) :
    addFourierStieltjes
        (∑ m ∈ Finset.range (P.natDegree + 1), P.coeff m • radonConvPow ρ m) γ =
      P.eval (addFourierStieltjes ρ γ) := by
  simp only [addFourierStieltjes_eq_apply_conj, sum_apply, smul_apply, smul_eq_mul]
  rw [Polynomial.eval_eq_sum_range]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [← addFourierStieltjes_eq_apply_conj, ← addFourierStieltjes_eq_apply_conj,
    addFourierStieltjes_radonConvPow]

private lemma norm_poly_radonConvPow_le {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [CompactSpace G] (P : Polynomial ℂ)
    {ρ : StrongDual ℂ C(G, ℂ)} (hρ : ‖ρ‖ ≤ 1) :
    ‖∑ m ∈ Finset.range (P.natDegree + 1), P.coeff m • radonConvPow ρ m‖ ≤
      ∑ m ∈ Finset.range (P.natDegree + 1), ‖P.coeff m‖ := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ ↦ ?_)
  rw [norm_smul]
  exact mul_le_of_le_one_right (norm_nonneg _)
    ((norm_radonConvPow_le ρ m).trans (pow_le_one₀ (norm_nonneg _) hρ))

private lemma complexMeasure_variation_univ {p : ℕ} [NeZero p]
    (ν : StrongDual ℂ C(VilenkinGroup p, ℂ)) :
    ((ComplexRadon.toDualLinearIsometryEquiv (X := VilenkinGroup p)).symm ν :
      ComplexMeasure (VilenkinGroup p)).variation.real Set.univ = ‖ν‖ := by
  rw [← VectorMeasure.regularSubmodule.norm_def]
  exact (ComplexRadon.toDualLinearIsometryEquiv (X := VilenkinGroup p)).symm.norm_map ν

private lemma complexMeasure_integral_conj_vilenkinChar {p : ℕ} [NeZero p]
    (ν : StrongDual ℂ C(VilenkinGroup p, ℂ)) (n : ℕ) :
    ∫ᵛ g, star (vilenkinChar p n g)
        ∂[ContinuousLinearMap.mul ℝ ℂ;
          ((ComplexRadon.toDualLinearIsometryEquiv (X := VilenkinGroup p)).symm ν :
            ComplexMeasure (VilenkinGroup p))] =
      addFourierStieltjes ν (vilenkinDualChar p n) := by
  let μ := (ComplexRadon.toDualLinearIsometryEquiv (X := VilenkinGroup p)).symm ν
  let f : C(VilenkinGroup p, ℂ) :=
    ⟨fun g ↦ star (vilenkinChar p n g), (continuous_vilenkinChar p n).star⟩
  have h1 : ComplexRadon.toDualLinearIsometryEquiv μ f =
      ∫ᵛ g, star (vilenkinChar p n g) ∂[ContinuousLinearMap.mul ℝ ℂ; (μ : ComplexMeasure _)] :=
    ComplexRadon.toDualLinearIsometryEquiv_apply μ f
  have h2 : ComplexRadon.toDualLinearIsometryEquiv μ f =
      addFourierStieltjes ν (vilenkinDualChar p n) := by
    rw [ComplexRadon.toDualLinearIsometryEquiv.apply_symm_apply ν,
      addFourierStieltjes_eq_apply_conj]
    congr 1; ext g; simp [f, vilenkinDualChar_apply]
  exact h1.symm.trans h2

private lemma sum_walshRoot_mul_zmod_local {p : ℕ} [NeZero p] (m : ℕ) :
    ∑ x : ZMod p, QMC.walshRoot p ^ (m * x.val) = if p ∣ m then (p : ℂ) else 0 := by
  have hsum : ∑ x : ZMod p, QMC.walshRoot p ^ (m * x.val) =
      ∑ r ∈ Finset.range p, (QMC.walshRoot p ^ m) ^ r :=
    Finset.sum_nbij' (fun x : ZMod p ↦ x.val) (fun r : ℕ ↦ (r : ZMod p))
      (fun x _ ↦ Finset.mem_range.mpr (ZMod.val_lt x)) (fun _ _ ↦ Finset.mem_univ _)
      (fun x _ ↦ ZMod.natCast_zmod_val x)
      (fun r hr ↦ ZMod.val_natCast_of_lt (Finset.mem_range.mp hr)) fun _ _ ↦ by rw [pow_mul]
  rw [hsum]
  exact QMC.sum_walshRoot_pow (Nat.pos_of_ne_zero (NeZero.ne p))

end RieszDensity

/-! ### 2. Lemma 1: Single-Sequence Chaos Selector Measure (`\label{lemma-1}`) -/

section LemmaOne

/-- Primitive `(2d + 1)`-st root of unity `exp(2πi / (2d + 1))` used in Lemma 1. -/
def lemmaOneRoot (d : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / (2 * d + 1))

theorem lemmaOneRoot_def (d : ℕ) :
    lemmaOneRoot d = Complex.exp (2 * Real.pi * Complex.I / (2 * d + 1)) := rfl

/-- Identification of `lemmaOneRoot d` with `QMC.walshRoot (2 * d + 1)`. -/
theorem lemmaOneRoot_eq_walshRoot (d : ℕ) : lemmaOneRoot d = QMC.walshRoot (2 * d + 1) := by
  rw [lemmaOneRoot_def, QMC.walshRoot_def]; congr 2; push_cast; ring

/-- Every `lemmaOneRoot d` lies on the complex unit circle. -/
theorem norm_lemmaOneRoot (d : ℕ) : ‖lemmaOneRoot d‖ = 1 := by
  rw [lemmaOneRoot_eq_walshRoot]; exact QMC.norm_walshRoot (2 * d + 1)

/-- `lemmaOneRoot d` is nonzero for every `d : ℕ`. -/
theorem lemmaOneRoot_ne_zero (d : ℕ) : lemmaOneRoot d ≠ 0 := Complex.exp_ne_zero _

/-- Complex conjugate of `lemmaOneRoot d` equals `(lemmaOneRoot d)⁻¹`. -/
theorem star_lemmaOneRoot (d : ℕ) : star (lemmaOneRoot d) = (lemmaOneRoot d)⁻¹ := by
  have hmul : lemmaOneRoot d * star (lemmaOneRoot d) = 1 := by
    change lemmaOneRoot d * (starRingEnd ℂ) (lemmaOneRoot d) = 1
    rw [Complex.mul_conj', norm_lemmaOneRoot]; norm_num
  exact mul_left_cancel₀ (lemmaOneRoot_ne_zero d)
    (hmul.trans (mul_inv_cancel₀ (lemmaOneRoot_ne_zero d)).symm)

/-- Coefficient sequence `(a_k)_{k \ge 0}` for Lemma 1: `1` when `R_k^{j_k}` is real-valued
(`p ∣ 2 * j k`), and `lemmaOneRoot d` otherwise. -/
def lemmaOneCoeffSeq (p d : ℕ) (j : ℕ → ℕ) (k : ℕ) : ℂ :=
  if (2 * j k) % p = 0 then 1 else lemmaOneRoot d

theorem lemmaOneCoeffSeq_def (p d : ℕ) (j : ℕ → ℕ) (k : ℕ) :
    lemmaOneCoeffSeq p d j k = if (2 * j k) % p = 0 then 1 else lemmaOneRoot d := rfl

/-- Every entry of `lemmaOneCoeffSeq p d j` has modulus `1`. -/
theorem norm_lemmaOneCoeffSeq (p d : ℕ) (j : ℕ → ℕ) (k : ℕ) :
    ‖lemmaOneCoeffSeq p d j k‖ = 1 := by
  rw [lemmaOneCoeffSeq_def]; split_ifs <;> simp [norm_lemmaOneRoot]

/-- Base Riesz--Rademacher functional `ρ` on `VilenkinGroup p` for Lemma 1. -/
def lemmaOneBaseFunctional {p : ℕ} [NeZero p] (hp : 1 < p) (d : ℕ) {j : ℕ → ℕ}
    (hj : ∀ k, 1 ≤ j k ∧ j k < p) : StrongDual ℂ C(VilenkinGroup p, ℂ) :=
  rieszRademacherFunctional hp hj (fun k ↦ (norm_lemmaOneCoeffSeq p d j k).le)

theorem lemmaOneBaseFunctional_def {p : ℕ} [NeZero p] (hp : 1 < p) (d : ℕ) {j : ℕ → ℕ}
    (hj : ∀ k, 1 ≤ j k ∧ j k < p) :
    lemmaOneBaseFunctional hp d hj =
      rieszRademacherFunctional hp hj (fun k ↦ (norm_lemmaOneCoeffSeq p d j k).le) := rfl

@[simp, grind =]
theorem norm_lemmaOneBaseFunctional {p : ℕ} [NeZero p] (hp : 1 < p) (d : ℕ) {j : ℕ → ℕ}
    (hj : ∀ k, 1 ≤ j k ∧ j k < p) : ‖lemmaOneBaseFunctional hp d hj‖ = 1 :=
  norm_rieszRademacherFunctional hp hj _

/-- Finset of admissible index pairs `(l, i)` with `l ≤ d` and `i ≤ d - l`. -/
def lemmaOnePairFinset (d : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (d + 1) ×ˢ Finset.range (d + 1)).filter fun q ↦ q.1 ≤ d ∧ q.2 ≤ d - q.1

theorem lemmaOnePairFinset_def (d : ℕ) :
    lemmaOnePairFinset d =
      (Finset.range (d + 1) ×ˢ Finset.range (d + 1)).filter fun q ↦ q.1 ≤ d ∧ q.2 ≤ d - q.1 := rfl

@[simp, grind =]
theorem mem_lemmaOnePairFinset {d : ℕ} {q : ℕ × ℕ} :
    q ∈ lemmaOnePairFinset d ↔ q.1 ≤ d ∧ q.2 ≤ d - q.1 := by
  simp only [lemmaOnePairFinset, Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega

/-- Fintype instance on the subtype `{ q : ℕ × ℕ // q.1 ≤ d ∧ q.2 ≤ d - q.1 }` of admissible
Lemma 1 node index pairs. -/
instance instFintypeLemmaOnePair (d : ℕ) : Fintype { q : ℕ × ℕ // q.1 ≤ d ∧ q.2 ≤ d - q.1 } :=
  Fintype.subtype (lemmaOnePairFinset d) fun _ ↦ mem_lemmaOnePairFinset

/-- Index type for the `1 + (d + 1)(d + 2)/2` interpolation nodes of Lemma 1. -/
abbrev LemmaOneNode (d : ℕ) := Option { q : ℕ × ℕ // q.1 ≤ d ∧ q.2 ≤ d - q.1 }

/-- Cardinality of `LemmaOneNode d` equals `1 + (d + 1) * (d + 2) / 2`. -/
theorem card_lemmaOneNode (d : ℕ) : Fintype.card (LemmaOneNode d) = 1 + (d + 1) * (d + 2) / 2 := by
  let emb (l : ℕ) : ℕ ↪ ℕ × ℕ := ⟨fun i ↦ (l, i), fun _ _ h ↦ (Prod.ext_iff.mp h).2⟩
  have hdeq : lemmaOnePairFinset d =
      (Finset.range (d + 1)).biUnion fun l ↦ (Finset.range (d - l + 1)).map (emb l) := by
    ext ⟨l, i⟩
    simp only [mem_lemmaOnePairFinset, Finset.mem_biUnion, Finset.mem_map, Finset.mem_range, emb]
    refine ⟨fun h ↦ ⟨l, by omega, i, by omega, rfl⟩, fun ⟨l', hl', i', hi', h⟩ ↦ ?_⟩
    change (l', i') = (l, i) at h; obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp h; omega
  have hdisj : (Finset.range (d + 1) : Set ℕ).PairwiseDisjoint
      fun l ↦ (Finset.range (d - l + 1)).map (emb l) := by
    intro l₁ _ l₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_map, Finset.mem_range, emb] at hx1 hx2
    rcases hx1 with ⟨_, _, rfl⟩; rcases hx2 with ⟨_, _, h⟩
    exact hne (Prod.ext_iff.mp h).1.symm
  have hcard_pair : (lemmaOnePairFinset d).card = (d + 1) * (d + 2) / 2 := by
    rw [hdeq, Finset.card_biUnion hdisj]
    simp_rw [Finset.card_map, Finset.card_range]
    have href : ∑ l ∈ Finset.range (d + 1), (d - l + 1) =
        ∑ l ∈ Finset.range (d + 1), (l + 1) :=
      (Finset.sum_congr rfl fun _ _ ↦ by congr 2).trans
        (Finset.sum_range_reflect (fun l ↦ l + 1) (d + 1))
    rw [href, Finset.sum_add_distrib, Finset.sum_range_id, Finset.sum_const, Finset.card_range,
      smul_eq_mul, mul_one, show d + 1 - 1 = d by omega,
      show (d + 1) * (d + 2) = (d + 1) * d + 2 * (d + 1) by ring,
      Nat.add_mul_div_left _ _ (by decide : 0 < 2)]
  rw [Fintype.card_option, Fintype.card_of_subtype (lemmaOnePairFinset d)
    (fun _ ↦ mem_lemmaOnePairFinset), hcard_pair, Nat.add_comm]

/-- Canonical Vandermonde node `t_{l i} = a^{2i - (d - l)} / 2^{d - l}` (`0` at `none`). -/
def lemmaOneNodeVal (d : ℕ) : LemmaOneNode d → ℂ
  | none => 0
  | some ⟨(l, i), _⟩ => lemmaOneRoot d ^ ((2 * (i : ℤ)) - ((d - l : ℕ) : ℤ)) / (2 : ℂ) ^ (d - l)

theorem lemmaOneNodeVal_none (d : ℕ) : lemmaOneNodeVal d none = 0 := rfl

theorem lemmaOneNodeVal_some (d : ℕ) (q : { q : ℕ × ℕ // q.1 ≤ d ∧ q.2 ≤ d - q.1 }) :
    lemmaOneNodeVal d (some q) =
      lemmaOneRoot d ^ ((2 * (q.1.2 : ℤ)) - ((d - q.1.1 : ℕ) : ℤ)) / (2 : ℂ) ^ (d - q.1.1) := rfl

/-- All `1 + (d + 1)(d + 2)/2` interpolation nodes `lemmaOneNodeVal d` are pairwise distinct. -/
theorem lemmaOneNode_injective (d : ℕ) : Function.Injective (lemmaOneNodeVal d) := by
  have hne_some : ∀ q, lemmaOneNodeVal d (some q) ≠ 0 := fun q ↦ by
    rw [lemmaOneNodeVal_some]
    exact div_ne_zero (zpow_ne_zero _ (lemmaOneRoot_ne_zero d)) (pow_ne_zero _ two_ne_zero)
  rintro (_ | ⟨⟨l₁, i₁⟩, hl₁, hi₁⟩) (_ | ⟨⟨l₂, i₂⟩, hl₂, hi₂⟩) heq
  · rfl
  · exact absurd heq.symm (hne_some _)
  · exact absurd heq (hne_some _)
  · rw [lemmaOneNodeVal_some, lemmaOneNodeVal_some] at heq
    dsimp only at heq
    have hnorm : ∀ (l i : ℕ),
        ‖lemmaOneRoot d ^ ((2 * (i : ℤ)) - ((d - l : ℕ) : ℤ)) / (2 : ℂ) ^ (d - l)‖ =
          1 / (2 : ℝ) ^ (d - l) := fun l i ↦ by
      rw [norm_div, norm_zpow, norm_lemmaOneRoot, one_zpow, norm_pow, Complex.norm_ofNat]
    have hpow_real : (2 : ℝ) ^ (d - l₁) = (2 : ℝ) ^ (d - l₂) := by
      have hdiv := congrArg norm heq
      rwa [hnorm l₁ i₁, hnorm l₂ i₂, one_div, one_div, inv_inj] at hdiv
    have hdl :=
      pow_right_injective₀ (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1) hpow_real
    have hl : l₁ = l₂ := by omega
    subst hl
    have hzpow := (div_left_inj₀ (pow_ne_zero (d - l₁) (two_ne_zero (α := ℂ)))).mp heq
    have hnatpow : lemmaOneRoot d ^ (2 * i₁) = lemmaOneRoot d ^ (2 * i₂) := by
      have hmul := congrArg (· * lemmaOneRoot d ^ ((d - l₁ : ℕ) : ℤ)) hzpow
      rw [← zpow_add₀ (lemmaOneRoot_ne_zero d), ← zpow_add₀ (lemmaOneRoot_ne_zero d),
        sub_add_cancel, sub_add_cancel] at hmul; norm_cast at hmul
    have hnot : ∀ a b : ℕ, a < b → b ≤ d →
        lemmaOneRoot d ^ (2 * a) = lemmaOneRoot d ^ (2 * b) → False := fun a b hab hbd he ↦ by
      rw [show 2 * b = 2 * a + 2 * (b - a) by omega, pow_add] at he
      have h1 : lemmaOneRoot d ^ (2 * (b - a)) = 1 :=
        mul_left_cancel₀ (pow_ne_zero _ (lemmaOneRoot_ne_zero d)) (he.symm.trans (mul_one _).symm)
      rw [lemmaOneRoot_eq_walshRoot] at h1
      exact QMC.walshRoot_pow_ne_one (by omega) (by omega) h1
    rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
    · exact False.elim (hnot i₁ i₂ hlt (by omega) hnatpow)
    · rfl
    · exact False.elim (hnot i₂ i₁ hgt (by omega) hnatpow.symm)

/-- Nonsingularity of the Vandermonde matrix `T` at the nodes `lemmaOneNodeVal d` under any
enumeration of the `1 + (d + 1)(d + 2)/2` nodes. -/
theorem det_vandermonde_lemmaOneNodeVal (d : ℕ)
    (e : Fin (1 + (d + 1) * (d + 2) / 2) ≃ LemmaOneNode d) :
    Matrix.det (Matrix.vandermonde (lemmaOneNodeVal d ∘ e)) ≠ 0 :=
  Matrix.det_vandermonde_ne_zero_iff.mpr ((lemmaOneNode_injective d).comp e.injective)

/-- Target values for the Lemma 1 Lagrange interpolating polynomial (`0` at `none`, `1` at
`i = d - l`, and `0` otherwise). -/
def lemmaOneTarget (d : ℕ) : LemmaOneNode d → ℂ
  | none => 0
  | some ⟨(l, i), _⟩ => if i = d - l then 1 else 0

theorem lemmaOneTarget_none (d : ℕ) : lemmaOneTarget d none = 0 := rfl

theorem lemmaOneTarget_some (d : ℕ) (q : { q : ℕ × ℕ // q.1 ≤ d ∧ q.2 ≤ d - q.1 }) :
    lemmaOneTarget d (some q) = if q.1.2 = d - q.1.1 then 1 else 0 := rfl

/-- Lagrange interpolating polynomial `P` for Lemma 1, depending only on `d` (independent of `p`
and `j`). -/
def lemmaOnePoly (d : ℕ) : Polynomial ℂ :=
  Lagrange.interpolate Finset.univ (lemmaOneNodeVal d) (lemmaOneTarget d)

theorem lemmaOnePoly_def (d : ℕ) :
    lemmaOnePoly d = Lagrange.interpolate Finset.univ (lemmaOneNodeVal d) (lemmaOneTarget d) := rfl

/-- Evaluation of `lemmaOnePoly d` at any node `x : LemmaOneNode d`. -/
theorem lemmaOnePoly_eval_at_node (d : ℕ) (x : LemmaOneNode d) :
    (lemmaOnePoly d).eval (lemmaOneNodeVal d x) = lemmaOneTarget d x := by
  rw [lemmaOnePoly_def]
  exact Lagrange.eval_interpolate_at_node (lemmaOneTarget d)
    (lemmaOneNode_injective d).injOn (Finset.mem_univ x)

@[simp, grind =]
theorem lemmaOnePoly_eval_zero (d : ℕ) : (lemmaOnePoly d).eval 0 = 0 := by
  simpa [lemmaOneNodeVal_none, lemmaOneTarget_none] using lemmaOnePoly_eval_at_node d none

@[simp, grind =]
theorem lemmaOnePoly_coeff_zero (d : ℕ) : (lemmaOnePoly d).coeff 0 = 0 := by
  rw [Polynomial.coeff_zero_eq_eval_zero, lemmaOnePoly_eval_zero]

/-- Degree bound `(lemmaOnePoly d).natDegree ≤ (d + 1) * (d + 2) / 2`. -/
theorem lemmaOnePoly_natDegree_le (d : ℕ) : (lemmaOnePoly d).natDegree ≤ (d + 1) * (d + 2) / 2 := by
  refine Polynomial.natDegree_le_of_degree_le ?_
  have hdeg := Lagrange.degree_interpolate_le (lemmaOneTarget d)
    (s := (Finset.univ : Finset (LemmaOneNode d))) (lemmaOneNode_injective d).injOn
  rw [← lemmaOnePoly_def, Finset.card_univ, card_lemmaOneNode] at hdeg
  simpa [add_comm] using hdeg

/-- Verification of the Vandermonde linear system `T * c = b` (`\eqref{coef}`) for the
coefficients `c_m = (lemmaOnePoly d).coeff m`. -/
theorem vandermonde_lemmaOneNodeVal_mulVec_poly {d : ℕ}
    (e : Fin (1 + (d + 1) * (d + 2) / 2) ≃ LemmaOneNode d) :
    Matrix.mulVec (Matrix.vandermonde (lemmaOneNodeVal d ∘ e))
        (fun m : Fin (1 + (d + 1) * (d + 2) / 2) ↦ (lemmaOnePoly d).coeff m.1) =
      fun r ↦ lemmaOneTarget d (e r) := by
  ext r
  have hlt : (lemmaOnePoly d).natDegree < 1 + (d + 1) * (d + 2) / 2 := by
    have := lemmaOnePoly_natDegree_le d; omega
  simp only [Matrix.mulVec, dotProduct, Matrix.vandermonde_apply, Function.comp_apply]
  rw [← lemmaOnePoly_eval_at_node d (e r), Polynomial.eval_eq_sum_range' hlt,
    ← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- Uniform $\ell_1$ coefficient norm bound for `lemmaOnePoly d`, independent of `p` and `j`. -/
def lemmaOneVarBound (d : ℕ) : ℝ :=
  ∑ m ∈ Finset.range ((lemmaOnePoly d).natDegree + 1), ‖(lemmaOnePoly d).coeff m‖

theorem lemmaOneVarBound_def (d : ℕ) : lemmaOneVarBound d =
    ∑ m ∈ Finset.range ((lemmaOnePoly d).natDegree + 1), ‖(lemmaOnePoly d).coeff m‖ := rfl

/-- Total-variation bound `lemmaOneVarBound d` is nonnegative. -/
theorem lemmaOneVarBound_nonneg (d : ℕ) : 0 ≤ lemmaOneVarBound d :=
  Finset.sum_nonneg fun _ _ ↦ norm_nonneg _

/-- Convolution-polynomial selector functional `ν` on `VilenkinGroup p` for Lemma 1. -/
def lemmaOneMeasureFunctional {p : ℕ} [NeZero p] (hp : 1 < p) (d : ℕ) {j : ℕ → ℕ}
    (hj : ∀ k, 1 ≤ j k ∧ j k < p) : StrongDual ℂ C(VilenkinGroup p, ℂ) :=
  ∑ m ∈ Finset.range ((lemmaOnePoly d).natDegree + 1),
    (lemmaOnePoly d).coeff m • radonConvPow (lemmaOneBaseFunctional hp d hj) m

theorem lemmaOneMeasureFunctional_def {p : ℕ} [NeZero p] (hp : 1 < p) (d : ℕ) {j : ℕ → ℕ}
    (hj : ∀ k, 1 ≤ j k ∧ j k < p) : lemmaOneMeasureFunctional hp d hj =
      ∑ m ∈ Finset.range ((lemmaOnePoly d).natDegree + 1),
        (lemmaOnePoly d).coeff m • radonConvPow (lemmaOneBaseFunctional hp d hj) m := rfl

/-- Total-variation norm bound `‖ν‖ ≤ lemmaOneVarBound d` independent of `p` and `j`. -/
theorem norm_lemmaOneMeasureFunctional_le {p : ℕ} [NeZero p] (hp : 1 < p) (d : ℕ) {j : ℕ → ℕ}
    (hj : ∀ k, 1 ≤ j k ∧ j k < p) : ‖lemmaOneMeasureFunctional hp d hj‖ ≤ lemmaOneVarBound d := by
  rw [lemmaOneMeasureFunctional_def, lemmaOneVarBound_def]
  exact norm_poly_radonConvPow_le (lemmaOnePoly d) (norm_lemmaOneBaseFunctional hp d hj).le

/-- Evaluation formula `\eqref{coef}`: `addFourierStieltjes` of `lemmaOneMeasureFunctional` equals
`lemmaOnePoly d` evaluated at `addFourierStieltjes` of `lemmaOneBaseFunctional`. -/
theorem addFourierStieltjes_lemmaOneMeasure_eq_eval {p : ℕ} [NeZero p] (hp : 1 < p) (d : ℕ)
    {j : ℕ → ℕ} (hj : ∀ k, 1 ≤ j k ∧ j k < p)
    (γ : Additive (PontryaginDual (Multiplicative (VilenkinGroup p)))) :
    addFourierStieltjes (lemmaOneMeasureFunctional hp d hj) γ =
      (lemmaOnePoly d).eval (addFourierStieltjes (lemmaOneBaseFunctional hp d hj) γ) :=
  addFourierStieltjes_poly_eval (lemmaOnePoly d) (lemmaOneBaseFunctional hp d hj) γ

private lemma addFourierStieltjes_lemmaOneBase_prod {p : ℕ} [NeZero p] (hp : 1 < p) (d : ℕ)
    {j : ℕ → ℕ} (hj : ∀ k, 1 ≤ j k ∧ j k < p) (idx : ChaosIndex p d) :
    addFourierStieltjes (lemmaOneBaseFunctional hp d hj)
        (vilenkinDualChar p (paleyIndex p d idx)) =
      ∏ q : Fin d,
        rieszRademacherLocalCoeff p j (lemmaOneCoeffSeq p d j) (idx.1.1 q) (idx.2 q).1 := by
  rw [lemmaOneBaseFunctional_def, addFourierStieltjes_rieszRademacherFunctional,
    nonzeroDigitPositions_paleyIndex hp idx,
    Finset.prod_image (fun a _ b _ hab ↦ idx.1.2.injective hab)]
  exact Finset.prod_congr rfl fun q _ ↦ by rw [digit_paleyIndex_apply hp idx q]

private lemma rieszRademacherLocalCoeff_lemmaOne_cases {p d : ℕ} {j : ℕ → ℕ} (k l : ℕ) :
    ((2 * j k) % p = 0 →
      rieszRademacherLocalCoeff p j (lemmaOneCoeffSeq p d j) k l =
        if l = j k then 1 else 0) ∧
    ((2 * j k) % p ≠ 0 →
      rieszRademacherLocalCoeff p j (lemmaOneCoeffSeq p d j) k l =
        if l = j k then lemmaOneRoot d / 2
        else if (j k + l) % p = 0 then (lemmaOneRoot d)⁻¹ / 2 else 0) := by
  rw [rieszRademacherLocalCoeff_def, lemmaOneCoeffSeq_def]
  refine ⟨fun h2j ↦ by simp only [h2j, ↓reduceIte, Complex.one_re, Complex.ofReal_one],
    fun h2j ↦ ?_⟩
  simp only [h2j, ↓reduceIte, star_lemmaOneRoot]
  by_cases hlj : l = j k
  · subst hlj; simp [show (j k + j k) % p ≠ 0 by simpa [two_mul] using h2j]
  · simp only [hlj, ↓reduceIte, zero_add]

/-- Every Fourier--Vilenkin--Crestenson coefficient of `lemmaOneBaseFunctional` at a `d`-chaos
index belongs to the Lemma 1 node set (either `0` at a mismatch, or `lemmaOneNodeVal d (some _)`
with `i = d - l` if and only if all digits match `j`). -/
theorem addFourierStieltjes_lemmaOneBase_mem {p : ℕ} [NeZero p] (hp : 1 < p) (d : ℕ)
    {j : ℕ → ℕ} (hj : ∀ k, 1 ≤ j k ∧ j k < p) (idx : ChaosIndex p d) :
    (addFourierStieltjes (lemmaOneBaseFunctional hp d hj)
        (vilenkinDualChar p (paleyIndex p d idx)) = 0 ∧
      ¬ ∀ q : Fin d, (idx.2 q).1 = j (idx.1.1 q)) ∨
    ∃ (l i : ℕ) (hl : l ≤ d) (hi : i ≤ d - l),
      addFourierStieltjes (lemmaOneBaseFunctional hp d hj)
        (vilenkinDualChar p (paleyIndex p d idx)) =
        lemmaOneNodeVal d (some ⟨(l, i), ⟨hl, hi⟩⟩) ∧
      (i = d - l ↔ ∀ q : Fin d, (idx.2 q).1 = j (idx.1.1 q)) := by
  classical
  rw [addFourierStieltjes_lemmaOneBase_prod hp d hj idx]
  let f : Fin d → ℂ := fun q ↦
    rieszRademacherLocalCoeff p j (lemmaOneCoeffSeq p d j) (idx.1.1 q) (idx.2 q).1
  by_cases hzero : ∃ q : Fin d, f q = 0
  · rcases hzero with ⟨q₀, hq₀⟩
    left
    refine ⟨Finset.prod_eq_zero (Finset.mem_univ q₀) hq₀, fun hall ↦ ?_⟩
    have hcases := rieszRademacherLocalCoeff_lemmaOne_cases (p := p) (d := d) (j := j)
      (idx.1.1 q₀) (idx.2 q₀).1
    by_cases h2j : (2 * j (idx.1.1 q₀)) % p = 0
    · have h1 := hcases.1 h2j; simp only [f, hall q₀, ↓reduceIte] at hq₀ h1
      exact one_ne_zero (h1 ▸ hq₀)
    · have h1 := hcases.2 h2j; simp only [f, hall q₀, ↓reduceIte] at hq₀ h1
      exact div_ne_zero (lemmaOneRoot_ne_zero d) two_ne_zero (h1 ▸ hq₀)
  · right
    push Not at hzero
    let SA := Finset.univ.filter fun q : Fin d ↦ (2 * j (idx.1.1 q)) % p = 0
    let SB1 := Finset.univ.filter fun q : Fin d ↦
      (2 * j (idx.1.1 q)) % p ≠ 0 ∧ (idx.2 q).1 = j (idx.1.1 q)
    let SB2 := Finset.univ.filter fun q : Fin d ↦
      (2 * j (idx.1.1 q)) % p ≠ 0 ∧ (idx.2 q).1 ≠ j (idx.1.1 q)
    have hSA_eq : ∀ q ∈ SA, (idx.2 q).1 = j (idx.1.1 q) ∧ f q = 1 := fun q hq ↦ by
      have h1 := (rieszRademacherLocalCoeff_lemmaOne_cases (p := p) (d := d) (j := j)
        (idx.1.1 q) (idx.2 q).1).1 (Finset.mem_filter.mp hq).2
      by_cases hlj : (idx.2 q).1 = j (idx.1.1 q)
      · exact ⟨hlj, by simp [f, h1, hlj]⟩
      · exfalso; apply hzero q; simp [f, h1, hlj]
    have hSB1_eq : ∀ q ∈ SB1, f q = lemmaOneRoot d / 2 := fun q hq ↦ by
      obtain ⟨h2j, hlj⟩ := (Finset.mem_filter.mp hq).2
      simpa [f, hlj] using (rieszRademacherLocalCoeff_lemmaOne_cases (p := p) (d := d) (j := j)
        (idx.1.1 q) (idx.2 q).1).2 h2j
    have hSB2_eq : ∀ q ∈ SB2, f q = (lemmaOneRoot d)⁻¹ / 2 := fun q hq ↦ by
      obtain ⟨h2j, hlj⟩ := (Finset.mem_filter.mp hq).2
      have h1 := (rieszRademacherLocalCoeff_lemmaOne_cases (p := p) (d := d) (j := j)
        (idx.1.1 q) (idx.2 q).1).2 h2j
      simp only [hlj, ↓reduceIte] at h1
      by_cases hmod : (j (idx.1.1 q) + (idx.2 q).1) % p = 0
      · simpa [f, hmod] using h1
      · exfalso; apply hzero q; simp [f, h1, hmod]
    have hdisjA1 : Disjoint SA SB1 := Finset.disjoint_left.mpr fun q h1 h2 ↦
      (Finset.mem_filter.mp h2).2.1 (Finset.mem_filter.mp h1).2
    have hdisjA12 : Disjoint (SA ∪ SB1) SB2 := Finset.disjoint_left.mpr fun q h1 h2 ↦ by
      rcases Finset.mem_union.mp h1 with hA | hB1
      · exact (Finset.mem_filter.mp h2).2.1 (Finset.mem_filter.mp hA).2
      · exact (Finset.mem_filter.mp h2).2.2 (Finset.mem_filter.mp hB1).2.2
    have hunion : SA ∪ SB1 ∪ SB2 = Finset.univ := by
      ext q; simp only [SA, SB1, SB2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and, iff_true]
      by_cases h2j : (2 * j (idx.1.1 q)) % p = 0
      · exact Or.inl (Or.inl h2j)
      · by_cases hlj : (idx.2 q).1 = j (idx.1.1 q)
        · exact Or.inl (Or.inr ⟨h2j, hlj⟩)
        · exact Or.inr ⟨h2j, hlj⟩
    have hcard_sum : SA.card + SB1.card + SB2.card = d := by
      have hc := congrArg Finset.card hunion
      rwa [Finset.card_union_of_disjoint hdisjA12, Finset.card_union_of_disjoint hdisjA1,
        Finset.card_univ, Fintype.card_fin] at hc
    let l := SA.card; let i := SB1.card
    refine ⟨l, i, by omega, by omega, ?_, ?_⟩
    · have hprod_split : ∏ q : Fin d, f q =
          (∏ q ∈ SA, f q) * (∏ q ∈ SB1, f q) * (∏ q ∈ SB2, f q) := by
        rw [← Finset.prod_union hdisjA1, ← Finset.prod_union hdisjA12, hunion]
      have hA : ∏ q ∈ SA, f q = 1 := Finset.prod_eq_one fun q hq ↦ (hSA_eq q hq).2
      have hB1 : ∏ q ∈ SB1, f q = (lemmaOneRoot d / 2) ^ i := Finset.prod_eq_pow_card hSB1_eq
      have hB2 : ∏ q ∈ SB2, f q = ((lemmaOneRoot d)⁻¹ / 2) ^ (d - l - i) :=
        (show SB2.card = d - l - i by omega) ▸ Finset.prod_eq_pow_card hSB2_eq
      rw [hprod_split, hA, one_mul, hB1, hB2, lemmaOneNodeVal_some]
      dsimp only
      rw [div_pow, div_pow, inv_pow, ← zpow_natCast (lemmaOneRoot d) (d - l - i), ← zpow_neg,
        ← zpow_natCast (lemmaOneRoot d) i, div_mul_div_comm,
        ← zpow_add₀ (lemmaOneRoot_ne_zero d), ← pow_add, show i + (d - l - i) = d - l by omega,
        show (i : ℤ) + -((d - l - i : ℕ) : ℤ) = (2 * (i : ℤ)) - ((d - l : ℕ) : ℤ) by omega]
    · constructor
      · intro hid q
        have hB2_empty : SB2 = ∅ := Finset.card_eq_zero.mp (by omega)
        by_cases h2j : (2 * j (idx.1.1 q)) % p = 0
        · exact (hSA_eq q (Finset.mem_filter.mpr ⟨Finset.mem_univ q, h2j⟩)).1
        · by_contra hlj
          exact Finset.notMem_empty q (hB2_empty ▸
            Finset.mem_filter.mpr ⟨Finset.mem_univ q, h2j, hlj⟩)
      · intro hall
        have hB2_empty : SB2 = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun q hq ↦
          (Finset.mem_filter.mp hq).2.2 (hall q)
        have hB2_zero : SB2.card = 0 := hB2_empty ▸ Finset.card_empty
        omega

/-- Specialization of `addFourierStieltjes_lemmaOneBase_mem` when every digit matches `j`. -/
theorem addFourierStieltjes_lemmaOneBase_eq_of_forall {p : ℕ} [NeZero p] (hp : 1 < p) (d : ℕ)
    {j : ℕ → ℕ} (hj : ∀ k, 1 ≤ j k ∧ j k < p) (idx : ChaosIndex p d)
    (hmatch : ∀ q : Fin d, (idx.2 q).1 = j (idx.1.1 q)) :
    ∃ (l : ℕ) (hl : l ≤ d),
      addFourierStieltjes (lemmaOneBaseFunctional hp d hj)
          (vilenkinDualChar p (paleyIndex p d idx)) =
        lemmaOneNodeVal d (some ⟨(l, d - l), ⟨hl, le_rfl⟩⟩) := by
  rcases addFourierStieltjes_lemmaOneBase_mem hp d hj idx with ⟨_, hnot⟩ |
      ⟨l, i, hl, _, heq, hiff⟩
  · exact absurd hmatch hnot
  · have hid : i = d - l := hiff.mpr hmatch; subst hid; exact ⟨l, hl, heq⟩

/-- **Lemma 1** (`\label{lemma-1}`): the selector measure `lemmaOneMeasureFunctional hp d hj`
isolates the single-sequence $d$-th order chaos with digits `j (k_q)` inside all $d$-th order
chaos indices `ChaosIndex p d`. -/
theorem addFourierStieltjes_lemmaOneMeasure {p : ℕ} [NeZero p] (hp : 1 < p) (d : ℕ)
    {j : ℕ → ℕ} (hj : ∀ k, 1 ≤ j k ∧ j k < p) (idx : ChaosIndex p d) :
    addFourierStieltjes (lemmaOneMeasureFunctional hp d hj)
        (vilenkinDualChar p (paleyIndex p d idx)) =
      if ∀ q : Fin d, (idx.2 q).1 = j (idx.1.1 q) then 1 else 0 := by
  rw [addFourierStieltjes_lemmaOneMeasure_eq_eval]
  rcases addFourierStieltjes_lemmaOneBase_mem hp d hj idx with ⟨h0, hnot⟩ |
      ⟨l, i, _, _, heq, hiff⟩
  · rw [h0, lemmaOnePoly_eval_zero]
    exact (ite_eq_right_iff.mpr fun h ↦ absurd h hnot).symm
  · rw [heq, lemmaOnePoly_eval_at_node, lemmaOneTarget_some]
    dsimp only
    by_cases h1 : i = d - l <;> by_cases h2 : ∀ q : Fin d, (idx.2 q).1 = j (idx.1.1 q)
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd h1 h, ite_eq_left_iff.mpr fun h ↦ absurd h2 h]
    · exact absurd (hiff.mp h1) h2
    · exact absurd (hiff.mpr h2) h1
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1, ite_eq_right_iff.mpr fun h ↦ absurd h h2]

/-- Existential formulation of Lemma 1 in `StrongDual ℂ C(VilenkinGroup p, ℂ)`, with total
variation bounded by `lemmaOneVarBound d` independent of `p` and `j`. -/
theorem exists_measure_selector_single_J {p : ℕ} [NeZero p] (hp : 1 < p) (d : ℕ)
    {j : ℕ → ℕ} (hj : ∀ k, 1 ≤ j k ∧ j k < p) :
    ∃ ν : StrongDual ℂ C(VilenkinGroup p, ℂ), ‖ν‖ ≤ lemmaOneVarBound d ∧
      ∀ idx : ChaosIndex p d, addFourierStieltjes ν (vilenkinDualChar p (paleyIndex p d idx)) =
        if ∀ q : Fin d, (idx.2 q).1 = j (idx.1.1 q) then 1 else 0 :=
  ⟨lemmaOneMeasureFunctional hp d hj, norm_lemmaOneMeasureFunctional_le hp d hj,
    addFourierStieltjes_lemmaOneMeasure hp d hj⟩

/-- Regular complex Borel measure counterpart of Lemma 1 via Riesz--Markov--Kakutani
(`ComplexRadon.toDualLinearIsometryEquiv`). -/
theorem exists_complexMeasure_selector_single_J {p : ℕ} [NeZero p] (hp : 1 < p) (d : ℕ)
    {j : ℕ → ℕ} (hj : ∀ k, 1 ≤ j k ∧ j k < p) :
    ∃ μ : VectorMeasure.regularSubmodule (VilenkinGroup p) ℂ,
      (μ : ComplexMeasure (VilenkinGroup p)).variation.real Set.univ ≤ lemmaOneVarBound d ∧
      ∀ idx : ChaosIndex p d, ∫ᵛ g, star (vilenkinChaosChar p d idx g)
          ∂[ContinuousLinearMap.mul ℝ ℂ; (μ : ComplexMeasure (VilenkinGroup p))] =
        if ∀ q : Fin d, (idx.2 q).1 = j (idx.1.1 q) then 1 else 0 := by
  let ν := lemmaOneMeasureFunctional hp d hj
  refine ⟨(ComplexRadon.toDualLinearIsometryEquiv (X := VilenkinGroup p)).symm ν,
    (complexMeasure_variation_univ ν).symm ▸ norm_lemmaOneMeasureFunctional_le hp d hj,
    fun idx ↦ ?_⟩
  rw [show (fun g ↦ star (vilenkinChaosChar p d idx g)) =
    fun g ↦ star (vilenkinChar p (paleyIndex p d idx) g) from rfl,
    complexMeasure_integral_conj_vilenkinChar ν, addFourierStieltjes_lemmaOneMeasure hp d hj idx]

end LemmaOne

/-! ### 3. Lemma 2: Chaos-Level Selector Measure (`\label{lemma-2}`) -/

section LemmaTwo

/-- Coordinate weight `1 + p⁻¹ ∑_{l=1}^{p-1} exp(2πi l val(x) / p)` for Lemma 2. -/
def lemmaTwoWeight (p : ℕ) : ℕ → ZMod p → ℝ :=
  fun _ x ↦ (1 + ((p : ℂ)⁻¹ * ∑ l ∈ Finset.Ico 1 p, QMC.walshRoot p ^ (l * x.val))).re

theorem lemmaTwoWeight_def (p k : ℕ) (x : ZMod p) :
    lemmaTwoWeight p k x =
      (1 + ((p : ℂ)⁻¹ * ∑ l ∈ Finset.Ico 1 p, QMC.walshRoot p ^ (l * x.val))).re := rfl

/-- Explicit two-value evaluation of `lemmaTwoWeight` for `0 < p`: `2 - p⁻¹` at `x = 0` and
`1 - p⁻¹` at `x ≠ 0`. -/
theorem lemmaTwoWeight_eq_ite {p : ℕ} (hp : 0 < p) (k : ℕ) (x : ZMod p) :
    lemmaTwoWeight p k x = if x = 0 then 2 - (p : ℝ)⁻¹ else 1 - (p : ℝ)⁻¹ := by
  have hnz : NeZero p := ⟨hp.ne'⟩
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  have hsplit : Finset.range p = insert 0 (Finset.Ico 1 p) := by
    ext l; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
  have hsum_range : ∑ l ∈ Finset.range p, QMC.walshRoot p ^ (l * x.val) =
      if x = 0 then (p : ℂ) else 0 := by
    have hpow : ∑ l ∈ Finset.range p, QMC.walshRoot p ^ (l * x.val) =
        ∑ l ∈ Finset.range p, (QMC.walshRoot p ^ x.val) ^ l :=
      Finset.sum_congr rfl fun l _ ↦ by rw [mul_comm, pow_mul]
    rw [hpow, QMC.sum_walshRoot_pow hp]
    have hdvd_iff : p ∣ x.val ↔ x = 0 := by
      rw [← ZMod.val_eq_zero]
      refine ⟨fun ⟨q, hq⟩ ↦ ?_, fun hx0 ↦ hx0 ▸ dvd_zero p⟩
      have hlt : x.val < p := ZMod.val_lt x
      cases q with
      | zero => simpa using hq
      | succ q => nlinarith
    by_cases hx : x = 0
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd (hdvd_iff.mpr hx) h,
        ite_eq_left_iff.mpr fun h ↦ absurd hx h]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd (hdvd_iff.mp h) hx,
        ite_eq_right_iff.mpr fun h ↦ absurd h hx]
  have hsum_ico : ∑ l ∈ Finset.Ico 1 p, QMC.walshRoot p ^ (l * x.val) =
      (if x = 0 then (p : ℂ) else 0) - 1 := by
    have h0not : (0 : ℕ) ∉ Finset.Ico 1 p := by simp
    rw [hsplit, Finset.sum_insert h0not, zero_mul, pow_zero] at hsum_range
    exact eq_sub_of_add_eq' hsum_range
  rw [lemmaTwoWeight_def, hsum_ico]
  by_cases hx : x = 0
  · simp only [hx, ↓reduceIte]
    rw [mul_sub, inv_mul_cancel₀ hp0, mul_one, show (1 : ℂ) + (1 - (p : ℂ)⁻¹) =
      ((2 - (p : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_re]
  · simp only [hx, ↓reduceIte]
    rw [show (1 : ℂ) + (p : ℂ)⁻¹ * (0 - 1) = ((1 - (p : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; ring,
      Complex.ofReal_re]

/-- Nonnegativity of `lemmaTwoWeight` for `1 < p`. -/
theorem lemmaTwoWeight_nonneg {p : ℕ} (hp : 1 < p) (k : ℕ) (x : ZMod p) :
    0 ≤ lemmaTwoWeight p k x := by
  rw [lemmaTwoWeight_eq_ite (by omega) k x]
  have hle : (p : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hp.le)
  split_ifs <;> linarith

/-- Sum normalization `∑ x : ZMod p, lemmaTwoWeight p k x = p` for `[NeZero p]`. -/
theorem sum_lemmaTwoWeight {p : ℕ} [NeZero p] (k : ℕ) :
    ∑ x : ZMod p, lemmaTwoWeight p k x = p := by
  have hp : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  have hrew : ∀ x : ZMod p,
      lemmaTwoWeight p k x = (1 - (p : ℝ)⁻¹) + if x = 0 then 1 else 0 := fun x ↦ by
    rw [lemmaTwoWeight_eq_ite hp k x]; split_ifs <;> ring
  have hite : ∑ x : ZMod p, (if x = 0 then (1 : ℝ) else 0) = 1 := by rw [Finset.sum_ite_eq']; simp
  simp_rw [hrew, Finset.sum_add_distrib]
  rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, hite, mul_sub, mul_one,
    mul_inv_cancel₀ hp0]
  ring

/-- Local Fourier coefficient of `lemmaTwoWeight` equals `p⁻¹` at every nonzero digit
`1 ≤ l < p`. -/
theorem vilenkinProdLocalCoeff_lemmaTwoWeight {p : ℕ} [NeZero p] (k : ℕ) {l : ℕ}
    (hl : 1 ≤ l ∧ l < p) :
    vilenkinProdLocalCoeff p (lemmaTwoWeight p) k l = (p : ℂ)⁻¹ := by
  have hp : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  have hrew : ∀ x : ZMod p, ((lemmaTwoWeight p k x : ℝ) : ℂ) =
      (1 - (p : ℂ)⁻¹) + (if x = 0 then 1 else 0) := fun x ↦ by
    rw [lemmaTwoWeight_eq_ite hp k x]; split_ifs <;> push_cast <;> ring
  have hstar_sum : ∑ x : ZMod p, star (QMC.walshRoot p ^ (l * x.val)) = 0 := by
    rw [← star_sum, sum_walshRoot_mul_zmod_local l,
      ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.not_dvd_of_pos_of_lt hl.1 hl.2)), star_zero]
  rw [vilenkinProdLocalCoeff_eq_walshRoot]
  simp_rw [hrew, add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, hstar_sum, mul_zero, zero_add]
  have h0 : ∑ x : ZMod p, (if x = 0 then (1 : ℂ) else 0) *
      star (QMC.walshRoot p ^ (l * x.val)) = 1 := by
    rw [Finset.sum_eq_single (0 : ZMod p)]
    · simp
    · intro x _ hx; simp [hx]
    · intro h; exact absurd (Finset.mem_univ (0 : ZMod p)) h
  rw [h0, mul_one]

/-- Base product probability functional `ρ` on `VilenkinGroup p` for Lemma 2. -/
def lemmaTwoBaseFunctional {p : ℕ} [NeZero p] (hp : 1 < p) : StrongDual ℂ C(VilenkinGroup p, ℂ) :=
  vilenkinProdFunctional p hp (lemmaTwoWeight p) (lemmaTwoWeight_nonneg hp) sum_lemmaTwoWeight

theorem lemmaTwoBaseFunctional_def {p : ℕ} [NeZero p] (hp : 1 < p) :
    lemmaTwoBaseFunctional hp = vilenkinProdFunctional p hp (lemmaTwoWeight p)
      (lemmaTwoWeight_nonneg hp) sum_lemmaTwoWeight := rfl

@[simp, grind =]
theorem norm_lemmaTwoBaseFunctional {p : ℕ} [NeZero p] (hp : 1 < p) :
    ‖lemmaTwoBaseFunctional hp‖ = 1 :=
  norm_vilenkinProdFunctional hp (lemmaTwoWeight_nonneg hp) sum_lemmaTwoWeight

@[simp, grind =]
theorem lemmaTwoBaseFunctional_apply_one {p : ℕ} [NeZero p] (hp : 1 < p) :
    lemmaTwoBaseFunctional hp 1 = 1 :=
  vilenkinProdFunctional_apply_one hp (lemmaTwoWeight_nonneg hp) sum_lemmaTwoWeight

/-- For every `n ∈ paleyChaosIndices p j`, the Fourier--Vilenkin--Crestenson coefficient of
`lemmaTwoBaseFunctional hp` at `n` equals `(p : ℂ)⁻¹ ^ j`. -/
theorem addFourierStieltjes_lemmaTwoBase_of_mem {p : ℕ} [NeZero p] (hp : 1 < p) {j n : ℕ}
    (hn : n ∈ paleyChaosIndices p j) :
    addFourierStieltjes (lemmaTwoBaseFunctional hp) (vilenkinDualChar p n) =
      ((p : ℂ)⁻¹) ^ j := by
  rw [lemmaTwoBaseFunctional_def, addFourierStieltjes_vilenkinProdFunctional]
  have hterm : ∀ k ∈ QMC.nonzeroDigitPositions p n,
      vilenkinProdLocalCoeff p (lemmaTwoWeight p) k (QMC.digit p n k) = (p : ℂ)⁻¹ := fun k hk ↦
    vilenkinProdLocalCoeff_lemmaTwoWeight k
      ⟨Nat.pos_of_ne_zero ((QMC.mem_nonzeroDigitPositions hp).mp hk), QMC.digit_lt (by omega) n k⟩
  rw [Finset.prod_congr rfl hterm, Finset.prod_const, (mem_paleyChaosIndices_iff hp).mp hn]

/-- Interpolation nodes `{0, p⁻¹, ..., p⁻ᵈ}` for Lemma 2. -/
def lemmaTwoNodeVal (p d : ℕ) (j : Fin (d + 1)) : ℂ :=
  if j.1 = 0 then 0 else ((p : ℂ)⁻¹) ^ j.1

theorem lemmaTwoNodeVal_def (p d : ℕ) (j : Fin (d + 1)) :
    lemmaTwoNodeVal p d j = if j.1 = 0 then 0 else ((p : ℂ)⁻¹) ^ j.1 := rfl

/-- For `1 < p`, all `d + 1` nodes `lemmaTwoNodeVal p d j` are pairwise distinct. -/
theorem lemmaTwoNodeVal_injective {p : ℕ} (hp : 1 < p) (d : ℕ) :
    Function.Injective (lemmaTwoNodeVal p d) := by
  intro i j hij
  rw [lemmaTwoNodeVal_def, lemmaTwoNodeVal_def] at hij
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  by_cases hi : i.1 = 0 <;> by_cases hj : j.1 = 0
  · exact Fin.ext (hi.trans hj.symm)
  · simp only [hi, ↓reduceIte, hj] at hij; exact absurd hij.symm (pow_ne_zero _ (inv_ne_zero hp0))
  · simp only [hi, ↓reduceIte, hj] at hij; exact absurd hij (pow_ne_zero _ (inv_ne_zero hp0))
  · simp only [hi, ↓reduceIte, hj] at hij
    have hreal : ((p : ℝ)⁻¹) ^ i.1 = ((p : ℝ)⁻¹) ^ j.1 := by
      simpa [norm_pow, norm_inv, Complex.norm_natCast] using congrArg norm hij
    exact Fin.ext (pow_right_injective₀ (inv_pos.mpr (by exact_mod_cast (by omega : 0 < p)))
      (inv_lt_one_of_one_lt₀ (by exact_mod_cast hp)).ne hreal)

/-- Lagrange interpolating polynomial `P` of degree `≤ d` for Lemma 2: `P(0) = 0`,
`P(p⁻ˢ) = 1` for `1 ≤ s ≤ d`, and `P(p⁻ʲ) = 0` for `1 ≤ j ≤ d, j ≠ s`. -/
def lemmaTwoPoly (p d s : ℕ) : Polynomial ℂ :=
  Lagrange.interpolate Finset.univ (lemmaTwoNodeVal p d)
    (fun j : Fin (d + 1) ↦ if j.1 = s then (if s = 0 then 0 else 1) else 0)

theorem lemmaTwoPoly_def (p d s : ℕ) : lemmaTwoPoly p d s =
    Lagrange.interpolate Finset.univ (lemmaTwoNodeVal p d)
      (fun j : Fin (d + 1) ↦ if j.1 = s then (if s = 0 then 0 else 1) else 0) := rfl

/-- Evaluation of `lemmaTwoPoly p d s` at any node `j : Fin (d + 1)`. -/
theorem lemmaTwoPoly_eval_at_node {p : ℕ} (hp : 1 < p) (d s : ℕ) (j : Fin (d + 1)) :
    (lemmaTwoPoly p d s).eval (lemmaTwoNodeVal p d j) =
      if j.1 = s then (if s = 0 then 0 else 1) else 0 := by
  rw [lemmaTwoPoly_def]
  exact Lagrange.eval_interpolate_at_node _ (lemmaTwoNodeVal_injective hp d).injOn
    (Finset.mem_univ j)

@[simp, grind =]
theorem lemmaTwoPoly_eval_zero {p : ℕ} (hp : 1 < p) (d s : ℕ) :
    (lemmaTwoPoly p d s).eval 0 = 0 := by
  have h := lemmaTwoPoly_eval_at_node hp d s 0
  rw [lemmaTwoNodeVal_def] at h; simp only [Fin.val_zero, ↓reduceIte] at h
  split_ifs at h with hs <;> simp_all

@[simp, grind =]
theorem lemmaTwoPoly_coeff_zero {p : ℕ} (hp : 1 < p) (d s : ℕ) :
    (lemmaTwoPoly p d s).coeff 0 = 0 := by
  rw [Polynomial.coeff_zero_eq_eval_zero, lemmaTwoPoly_eval_zero hp]

/-- Degree bound `(lemmaTwoPoly p d s).natDegree ≤ d` for `1 < p`. -/
theorem lemmaTwoPoly_natDegree_le {p : ℕ} (hp : 1 < p) (d s : ℕ) :
    (lemmaTwoPoly p d s).natDegree ≤ d := by
  refine Polynomial.natDegree_le_of_degree_le ?_
  have hdeg := Lagrange.degree_interpolate_le
    (fun j : Fin (d + 1) ↦ if j.1 = s then (if s = 0 then 0 else 1) else 0)
    (s := (Finset.univ : Finset (Fin (d + 1)))) (lemmaTwoNodeVal_injective hp d).injOn
  rw [← lemmaTwoPoly_def] at hdeg; simpa using hdeg

/-- Total-variation bound `∑ m, ‖c_m‖` for Lemma 2. -/
def lemmaTwoVarBound (p d s : ℕ) : ℝ :=
  ∑ m ∈ Finset.range ((lemmaTwoPoly p d s).natDegree + 1), ‖(lemmaTwoPoly p d s).coeff m‖

theorem lemmaTwoVarBound_def (p d s : ℕ) : lemmaTwoVarBound p d s =
    ∑ m ∈ Finset.range ((lemmaTwoPoly p d s).natDegree + 1), ‖(lemmaTwoPoly p d s).coeff m‖ := rfl

/-- Convolution-polynomial level selector functional `ν` on `VilenkinGroup p` for Lemma 2. -/
def lemmaTwoMeasureFunctional {p : ℕ} [NeZero p] (hp : 1 < p) (d s : ℕ) :
    StrongDual ℂ C(VilenkinGroup p, ℂ) :=
  ∑ m ∈ Finset.range ((lemmaTwoPoly p d s).natDegree + 1),
    (lemmaTwoPoly p d s).coeff m • radonConvPow (lemmaTwoBaseFunctional hp) m

theorem lemmaTwoMeasureFunctional_def {p : ℕ} [NeZero p] (hp : 1 < p) (d s : ℕ) :
    lemmaTwoMeasureFunctional hp d s = ∑ m ∈ Finset.range ((lemmaTwoPoly p d s).natDegree + 1),
      (lemmaTwoPoly p d s).coeff m • radonConvPow (lemmaTwoBaseFunctional hp) m := rfl

/-- Since `coeff 0 = 0`, `lemmaTwoMeasureFunctional hp d s` reduces to the strictly positive
convolution powers `∑ m ∈ Finset.Ico 1 _, ...`. -/
theorem lemmaTwoMeasureFunctional_eq_sum_Ico {p : ℕ} [NeZero p] (hp : 1 < p) (d s : ℕ) :
    lemmaTwoMeasureFunctional hp d s = ∑ m ∈ Finset.Ico 1 ((lemmaTwoPoly p d s).natDegree + 1),
      (lemmaTwoPoly p d s).coeff m • radonConvPow (lemmaTwoBaseFunctional hp) m := by
  rw [lemmaTwoMeasureFunctional_def, Finset.range_eq_Ico,
    Finset.sum_eq_sum_Ico_succ_bot (Nat.zero_lt_succ _), lemmaTwoPoly_coeff_zero hp, zero_smul,
    zero_add]

/-- Total-variation norm bound `‖ν‖ ≤ lemmaTwoVarBound p d s` for Lemma 2. -/
theorem norm_lemmaTwoMeasureFunctional_le {p : ℕ} [NeZero p] (hp : 1 < p) (d s : ℕ) :
    ‖lemmaTwoMeasureFunctional hp d s‖ ≤ lemmaTwoVarBound p d s := by
  rw [lemmaTwoMeasureFunctional_def, lemmaTwoVarBound_def]
  exact norm_poly_radonConvPow_le (lemmaTwoPoly p d s) (norm_lemmaTwoBaseFunctional hp).le

/-- **Lemma 2** (`\label{lemma-2}`): for `1 ≤ s ≤ d`, `lemmaTwoMeasureFunctional hp d s` acts as
the identity on `paleyChaosIndices p s` and vanishes on `paleyChaosIndices p j` for all
`1 ≤ j ≤ d` with `j ≠ s`. -/
theorem addFourierStieltjes_lemmaTwoMeasure {p : ℕ} [NeZero p] (hp : 1 < p) {d s j : ℕ}
    (hs1 : 1 ≤ s) (hj1 : 1 ≤ j) (hjd : j ≤ d) {n : ℕ} (hn : n ∈ paleyChaosIndices p j) :
    addFourierStieltjes (lemmaTwoMeasureFunctional hp d s) (vilenkinDualChar p n) =
      if j = s then 1 else 0 := by
  rw [lemmaTwoMeasureFunctional_def, addFourierStieltjes_poly_eval,
    addFourierStieltjes_lemmaTwoBase_of_mem hp hn]
  let jFin : Fin (d + 1) := ⟨j, Nat.lt_succ_of_le hjd⟩
  have hjne : jFin.1 ≠ 0 := by dsimp [jFin]; omega
  rw [show ((p : ℂ)⁻¹) ^ j = lemmaTwoNodeVal p d jFin by
    rw [lemmaTwoNodeVal_def, ite_eq_right_iff.mpr fun h ↦ absurd h hjne],
    lemmaTwoPoly_eval_at_node hp d s jFin]
  dsimp only [jFin]; simp [show s ≠ 0 by omega]

/-- Existential formulation of Lemma 2 in `StrongDual ℂ C(VilenkinGroup p, ℂ)`. -/
theorem exists_measure_level_selector {p : ℕ} [NeZero p] (hp : 1 < p) {d s : ℕ} (hs1 : 1 ≤ s)
    (hsd : s ≤ d) :
    ∃ ν : StrongDual ℂ C(VilenkinGroup p, ℂ), ‖ν‖ ≤ lemmaTwoVarBound p d s ∧
      (∀ n ∈ paleyChaosIndices p s, addFourierStieltjes ν (vilenkinDualChar p n) = 1) ∧
      (∀ j ∈ Finset.Icc 1 d, j ≠ s →
        ∀ n ∈ paleyChaosIndices p j, addFourierStieltjes ν (vilenkinDualChar p n) = 0) :=
  ⟨lemmaTwoMeasureFunctional hp d s, norm_lemmaTwoMeasureFunctional_le hp d s,
    fun _ hn ↦ by simpa using addFourierStieltjes_lemmaTwoMeasure hp hs1 hs1 hsd hn,
    fun _ hj hjs _ hn ↦ by
      have hj_mem := Finset.mem_Icc.mp hj
      simpa [hjs] using addFourierStieltjes_lemmaTwoMeasure hp hs1 hj_mem.1 hj_mem.2 hn⟩

/-- Regular complex Borel measure counterpart of Lemma 2 via Riesz--Markov--Kakutani
(`ComplexRadon.toDualLinearIsometryEquiv`). -/
theorem exists_complexMeasure_level_selector {p : ℕ} [NeZero p] (hp : 1 < p) {d s : ℕ}
    (hs1 : 1 ≤ s) (hsd : s ≤ d) :
    ∃ μ : VectorMeasure.regularSubmodule (VilenkinGroup p) ℂ,
      (μ : ComplexMeasure (VilenkinGroup p)).variation.real Set.univ ≤ lemmaTwoVarBound p d s ∧
      (∀ n ∈ paleyChaosIndices p s, ∫ᵛ g, star (vilenkinChar p n g)
          ∂[ContinuousLinearMap.mul ℝ ℂ; (μ : ComplexMeasure (VilenkinGroup p))] = 1) ∧
      (∀ j ∈ Finset.Icc 1 d, j ≠ s → ∀ n ∈ paleyChaosIndices p j,
        ∫ᵛ g, star (vilenkinChar p n g)
            ∂[ContinuousLinearMap.mul ℝ ℂ; (μ : ComplexMeasure (VilenkinGroup p))] = 0) := by
  let ν := lemmaTwoMeasureFunctional hp d s
  refine ⟨(ComplexRadon.toDualLinearIsometryEquiv (X := VilenkinGroup p)).symm ν,
    (complexMeasure_variation_univ ν).symm ▸ norm_lemmaTwoMeasureFunctional_le hp d s,
    fun n hn ↦ by
      rw [complexMeasure_integral_conj_vilenkinChar ν n]
      simpa using addFourierStieltjes_lemmaTwoMeasure hp hs1 hs1 hsd hn,
    fun j hj hjs n hn ↦ by
      have hj_mem := Finset.mem_Icc.mp hj
      rw [complexMeasure_integral_conj_vilenkinChar ν n]
      simpa [hjs] using addFourierStieltjes_lemmaTwoMeasure hp hs1 hj_mem.1 hj_mem.2 hn⟩

end LemmaTwo

/-! ### 4. Non-Vacuity Witnesses (`p = 3, d = 2`) -/

section Witness

/-- Non-vacuity witness for Lemma 1 at `p = 3, d = 2` with non-constant selector sequence
`j(0) = 1, j(1) = 2`, checking node cardinality (`7`), vanishing constant term, uniform norm
bound, nonzero base Fourier coefficients at Paley indices `7` and `8`, and exact `{1, 0}`
selection on `ChaosIndex 3 2`. -/
theorem lemmaOne_witness_three_two :
    let hp : 1 < (3 : ℕ) := by decide
    let j : ℕ → ℕ := fun k ↦ if k % 2 = 0 then 1 else 2
    let hj : ∀ k, 1 ≤ j k ∧ j k < 3 := fun k ↦ by dsimp [j]; split_ifs <;> decide
    let ν := lemmaOneMeasureFunctional hp 2 hj
    let idxHit : ChaosIndex 3 2 := (⟨fun i : Fin 2 ↦ i.1, fun _ _ hab ↦ hab⟩,
      fun i : Fin 2 ↦ if i.1 = 0 then ⟨1, by decide⟩ else ⟨2, by decide⟩)
    let idxMiss : ChaosIndex 3 2 :=
      (⟨fun i : Fin 2 ↦ i.1, fun _ _ hab ↦ hab⟩, fun _ ↦ ⟨2, by decide⟩)
    Fintype.card (LemmaOneNode 2) = 7 ∧ (lemmaOnePoly 2).coeff 0 = 0 ∧
      ‖ν‖ ≤ lemmaOneVarBound 2 ∧ paleyIndex 3 2 idxHit = 7 ∧ paleyIndex 3 2 idxMiss = 8 ∧
      addFourierStieltjes (lemmaOneBaseFunctional hp 2 hj) (vilenkinDualChar 3 8) = (1 : ℂ) / 4 ∧
      addFourierStieltjes ν (vilenkinDualChar 3 7) = 1 ∧
      addFourierStieltjes ν (vilenkinDualChar 3 8) = 0 := by
  intro hp j hj ν idxHit idxMiss
  have hhit_val : paleyIndex 3 2 idxHit = 7 := by rw [paleyIndex_def, Fin.sum_univ_two]; decide
  have hmiss_val : paleyIndex 3 2 idxMiss = 8 := by rw [paleyIndex_def, Fin.sum_univ_two]; decide
  have h0_loc : rieszRademacherLocalCoeff 3 j (lemmaOneCoeffSeq 3 2 j) 0 2 =
      (lemmaOneRoot 2)⁻¹ / 2 := by
    simpa [j] using (rieszRademacherLocalCoeff_lemmaOne_cases (p := 3) (d := 2) (j := j) 0 2).2
      (by simp [j])
  have h1_loc : rieszRademacherLocalCoeff 3 j (lemmaOneCoeffSeq 3 2 j) 1 2 =
      lemmaOneRoot 2 / 2 := by
    simpa [j] using (rieszRademacherLocalCoeff_lemmaOne_cases (p := 3) (d := 2) (j := j) 1 2).2
      (by simp [j])
  have hbase8 : addFourierStieltjes (lemmaOneBaseFunctional hp 2 hj) (vilenkinDualChar 3 8) =
      (1 : ℂ) / 4 := by
    rw [← hmiss_val, addFourierStieltjes_lemmaOneBase_prod hp 2 hj idxMiss, Fin.prod_univ_two]
    change rieszRademacherLocalCoeff 3 j (lemmaOneCoeffSeq 3 2 j) 0 2 *
        rieszRademacherLocalCoeff 3 j (lemmaOneCoeffSeq 3 2 j) 1 2 = (1 : ℂ) / 4
    rw [h0_loc, h1_loc]; have hne := lemmaOneRoot_ne_zero 2; field_simp [hne]; norm_num
  have hhit : addFourierStieltjes ν (vilenkinDualChar 3 7) = 1 := by
    rw [← hhit_val]
    have hmatch : ∀ q : Fin 2, (idxHit.2 q).1 = j (idxHit.1.1 q) := fun q ↦ by
      fin_cases q <;> simp [idxHit, j]
    simpa [hmatch] using addFourierStieltjes_lemmaOneMeasure hp 2 hj idxHit
  have hmiss : addFourierStieltjes ν (vilenkinDualChar 3 8) = 0 := by
    rw [← hmiss_val]
    have hnot : ¬ ∀ q : Fin 2, (idxMiss.2 q).1 = j (idxMiss.1.1 q) := fun hall ↦ by
      have h0 := hall 0; simp [idxMiss, j] at h0
    simpa [hnot] using addFourierStieltjes_lemmaOneMeasure hp 2 hj idxMiss
  exact ⟨by rw [card_lemmaOneNode 2], lemmaOnePoly_coeff_zero 2,
    norm_lemmaOneMeasureFunctional_le hp 2 hj, hhit_val, hmiss_val, hbase8, hhit, hmiss⟩

/-- Non-vacuity witness for Lemma 2 at `p = 3, d = 2, s = 1`, verifying vanishing constant
term, total-variation norm bound, base-measure coefficients `3⁻¹` at level `1` (`n = 1`) and
`3⁻²` at level `2` (`n = 7`), and exact `{1, 0}` level selection. -/
theorem lemmaTwo_witness_three_two_one :
    let hp : 1 < (3 : ℕ) := by decide
    let ν := lemmaTwoMeasureFunctional hp 2 1
    1 ∈ paleyChaosIndices 3 1 ∧ 7 ∈ paleyChaosIndices 3 2 ∧
      (lemmaTwoPoly 3 2 1).coeff 0 = 0 ∧ ‖ν‖ ≤ lemmaTwoVarBound 3 2 1 ∧
      addFourierStieltjes (lemmaTwoBaseFunctional hp) (vilenkinDualChar 3 1) = (3 : ℂ)⁻¹ ∧
      addFourierStieltjes (lemmaTwoBaseFunctional hp) (vilenkinDualChar 3 7) = ((3 : ℂ)⁻¹) ^ 2 ∧
      addFourierStieltjes ν (vilenkinDualChar 3 1) = 1 ∧
      addFourierStieltjes ν (vilenkinDualChar 3 7) = 0 := by
  intro hp ν
  let idx1 : ChaosIndex 3 1 :=
    (⟨fun _ : Fin 1 ↦ 0, fun a b hab ↦ absurd hab (by omega)⟩, fun _ ↦ ⟨1, by decide⟩)
  have h1_mem : 1 ∈ paleyChaosIndices 3 1 := ⟨idx1, by rw [paleyIndex_def]; simp [idx1]⟩
  have h7_mem : 7 ∈ paleyChaosIndices 3 2 := paleyChaosIndices_witness_three_two.2.1
  have hv1 := addFourierStieltjes_lemmaTwoMeasure hp (s := 1) (j := 1) (d := 2)
    le_rfl le_rfl (by decide) h1_mem
  have hv7 := addFourierStieltjes_lemmaTwoMeasure hp (s := 1) (j := 2) (d := 2)
    le_rfl (by decide) le_rfl h7_mem
  exact ⟨h1_mem, h7_mem, lemmaTwoPoly_coeff_zero hp 2 1, norm_lemmaTwoMeasureFunctional_le hp 2 1,
    by simpa using addFourierStieltjes_lemmaTwoBase_of_mem hp h1_mem,
    addFourierStieltjes_lemmaTwoBase_of_mem hp h7_mem, by simpa [ν] using hv1,
    by simpa [ν] using hv7⟩

end Witness

end Papers.arxiv_2604_27181
