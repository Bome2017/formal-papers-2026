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

public import PaperLib.Analysis.Fourier.SidonChaos.ChaosSidon
public import Papers.arxiv_2604_27181.MeasureConstruction

/-!
# Sidon-Type Inequalities for $p$-Adic Analogues of Rademacher Chaos

Section 3 main theorems, union-chaos extension, level-projection counterexample, and concrete
non-vacuity witnesses for A. D. Kazakova, *"Sidon-type inequalities for $p$-adic analogues of
Rademacher chaos"* (`Sidon-property.tex`, lines 224–392):

1. **Single-sequence $p$-adic Rademacher chaos (`\label{nadolyche}`)**: for `1 < p`, `1 ≤ d`, and
   any sequence `j : ℕ → ℕ` with `j k ∈ {1, …, p - 1}`, `singleJChaosFunction p d j` is a
   `(2d / (d + 1), singleJChaosSidonConst d)`-Sidon system on `[0, 1)` with uniform constant
   `singleJChaosSidonConst d = 2 ^ d * bleiChaosConst d` independent of `p`, `N`, coefficients,
   and `j`.
2. **Full $d$-th order $p$-adic Rademacher chaos (`\label{mainS}`)**: via the Lemma 1 selector
   measure, Young's convolution inequality, and uniform fiber averaging over
   `{1, …, p - 1}^{N + 1}`, `chaosFunction p d` is a
   `(2d / (d + 1), padicChaosSidonConst p d)`-Sidon system on `[0, 1)`.
3. **Union of chaos levels up to order `d` (Remark 1)**: via the Lemma 2 level-selector measure and
   finite-sequence $\ell_q$ monotonicity (`2s / (s + 1) ≤ 2d / (d + 1)` for `1 ≤ s ≤ d`), the
   disjoint union `unionChaosFunction p d` is a `(2d / (d + 1), unionChaosSidonConst p d)`-Sidon
   system on `[0, 1)`.
4. **Sharpness of the level-selector variation factor and witnesses**: an explicit `p = 2, d = 3`
   union chaos polynomial with `‖Q‖_{L^∞([0, 1))} = 4` and `‖Q^{(1)}‖_{L^∞([0, 1))} = 5`, together
   with a joint `p = 3, d = 2` non-vacuity witness.

## Main declarations

- `Papers.arxiv_2604_27181.radonConvFun_vilenkinChaosPoly`,
  `Papers.arxiv_2604_27181.radonConvFun_vilenkinUnionChaosPoly`.
- `Papers.arxiv_2604_27181.singleJChaosSidonConst`,
  `Papers.arxiv_2604_27181.singleJChaosSidonConst_pos`, `Papers.arxiv_2604_27181.thmOneCoeffSeq`,
  `Papers.arxiv_2604_27181.norm_thmOneCoeffSeq_le_one`,
  `Papers.arxiv_2604_27181.addFourierStieltjes_thmOneFunctional`,
  `Papers.arxiv_2604_27181.singleJChaos_vilenkin_norm_bound`,
  `Papers.arxiv_2604_27181.singleJChaos_sidon_bound`,
  `Papers.arxiv_2604_27181.singleJChaos_sidon_bound_toReal`,
  `Papers.arxiv_2604_27181.singleJChaosFunction_isQSidonSystemWith`,
  `Papers.arxiv_2604_27181.singleJChaosFunction_isQSidonSystem`,
  `Papers.arxiv_2604_27181.exists_singleJChaos_uniform_sidonConst`.
- `Papers.arxiv_2604_27181.one_le_lemmaOneVarBound`,
  `Papers.arxiv_2604_27181.lemmaOneVarBound_pos`,
  `padicChaosSidonConst`, `padicChaosSidonConst_pos`,
  `Papers.arxiv_2604_27181.padicChaosSidonConst_eq_rpow`,
  `Papers.arxiv_2604_27181.sum_singleJ_eq_pow_smul_sum_chaosIndexBound`,
  `Papers.arxiv_2604_27181.chaos_decomposition_avg`,
  `Papers.arxiv_2604_27181.chaos_vilenkin_norm_bound`,
  `Papers.arxiv_2604_27181.chaos_sidon_bound`, `Papers.arxiv_2604_27181.chaos_sidon_bound_toReal`,
  `Papers.arxiv_2604_27181.chaosFunction_isQSidonSystemWith`,
  `Papers.arxiv_2604_27181.chaosFunction_isQSidonSystem`,
  `Papers.arxiv_2604_27181.vilenkinChaosChar_isQSidonSystemWith`,
  `Papers.arxiv_2604_27181.vilenkinChaosChar_isQSidonSystem`.
- `Papers.arxiv_2604_27181.one_le_lemmaTwoVarBound`,
  `Papers.arxiv_2604_27181.lemmaTwoVarBound_pos`,
  `Papers.arxiv_2604_27181.radonConvFun_vilenkinUnionChaosPoly_lemmaTwo`,
  `Papers.arxiv_2604_27181.norm_vilenkinChaosPoly_level_le`,
  `Papers.arxiv_2604_27181.eLpNormEssSup_chaos_level_le`,
  `Papers.arxiv_2604_27181.unionChaosSidonConst`,
  `Papers.arxiv_2604_27181.unionChaosSidonConst_pos`,
  `Papers.arxiv_2604_27181.unionChaosFunction_isQSidonSystemWith`,
  `Papers.arxiv_2604_27181.unionChaosFunction_isQSidonSystem`,
  `Papers.arxiv_2604_27181.vilenkinUnionChaosChar_isQSidonSystemWith`,
  `Papers.arxiv_2604_27181.vilenkinUnionChaosChar_isQSidonSystem`,
  `Papers.arxiv_2604_27181.unionChaos_sidon_bound`,
  `Papers.arxiv_2604_27181.unionChaos_sidon_bound_toReal`.
- `Papers.arxiv_2604_27181.remarkOne_eq_lemma2_counterexample`,
  `Papers.arxiv_2604_27181.not_forall_unionChaos_level_norm_le`,
  `Papers.arxiv_2604_27181.mainResults_witness_three_two`.

## Source correspondence

- `Sidon-property.tex` (Section 3, lines 224–392):
  - `\label{nadolyche}` (225–296): `Papers.arxiv_2604_27181.singleJChaosSidonConst`,
    `Papers.arxiv_2604_27181.thmOneCoeffSeq`,
    `Papers.arxiv_2604_27181.addFourierStieltjes_thmOneFunctional`,
    `Papers.arxiv_2604_27181.singleJChaos_sidon_bound`,
    `Papers.arxiv_2604_27181.singleJChaos_sidon_bound_toReal`,
    `Papers.arxiv_2604_27181.singleJChaosFunction_isQSidonSystemWith`,
    `Papers.arxiv_2604_27181.singleJChaosFunction_isQSidonSystem`,
    `Papers.arxiv_2604_27181.exists_singleJChaos_uniform_sidonConst`.
  - `\label{mainS}` (298–367), `\eqref{12}` (325–327), `\eqref{ayaya}` (329–331),
    `\eqref{13}` (334–336): `Papers.arxiv_2604_27181.padicChaosSidonConst`,
    `Papers.arxiv_2604_27181.padicChaosSidonConst_eq_rpow`,
    `Papers.arxiv_2604_27181.sum_singleJ_eq_pow_smul_sum_chaosIndexBound`,
    `Papers.arxiv_2604_27181.chaos_decomposition_avg`, `Papers.arxiv_2604_27181.chaos_sidon_bound`,
    `Papers.arxiv_2604_27181.chaos_sidon_bound_toReal`,
    `Papers.arxiv_2604_27181.chaosFunction_isQSidonSystemWith`,
    `Papers.arxiv_2604_27181.chaosFunction_isQSidonSystem`.
  - Remark 1 (375–392), `\eqref{lemma2}` (381–383), `\eqref{lemma2th2}` (385–387):
    `Papers.arxiv_2604_27181.norm_vilenkinChaosPoly_level_le`,
    `Papers.arxiv_2604_27181.eLpNormEssSup_chaos_level_le`,
    `Papers.arxiv_2604_27181.unionChaosSidonConst`,
    `Papers.arxiv_2604_27181.unionChaosFunction_isQSidonSystemWith`,
    `Papers.arxiv_2604_27181.unionChaosFunction_isQSidonSystem`,
    `Papers.arxiv_2604_27181.unionChaos_sidon_bound`,
    `Papers.arxiv_2604_27181.unionChaos_sidon_bound_toReal`,
    `Papers.arxiv_2604_27181.remarkOne_eq_lemma2_counterexample`,
    `Papers.arxiv_2604_27181.not_forall_unionChaos_level_norm_le`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped BigOperators ENNReal

namespace Papers.arxiv_2604_27181

/-! ### 1. Convolution Eigenfunction Identities for Vilenkin Chaos Polynomials -/

section ConvolutionPolynomials

/-- Convolving `vilenkinChaosPoly p d s c` with any Radon functional `ν` multiplies each chaos
coefficient `c idx` by `addFourierStieltjes ν (vilenkinDualChar p (paleyIndex p d idx))`. -/
theorem radonConvFun_vilenkinChaosPoly {p : ℕ} [NeZero p] (d : ℕ)
    (s : Finset (ChaosIndex p d)) (c : ChaosIndex p d → ℂ)
    (ν : StrongDual ℂ C(VilenkinGroup p, ℂ)) :
    radonConvFun (vilenkinChaosPoly p d s c) ν =
      vilenkinChaosPoly p d s
        (fun idx ↦ c idx * addFourierStieltjes ν (vilenkinDualChar p (paleyIndex p d idx))) := by
  have hpoly : vilenkinChaosPoly p d s c =
      ∑ idx ∈ s, c idx • addCharContinuousMap (vilenkinDualChar p (paleyIndex p d idx)) := by
    ext g
    simp only [vilenkinChaosPoly_apply, ContinuousMap.coe_sum, Finset.sum_apply,
      ContinuousMap.smul_apply, smul_eq_mul, addCharContinuousMap_apply, vilenkinDualChar_apply,
      vilenkinChaosChar_def]
  ext g
  rw [hpoly, radonConvFun_sum]
  simp only [ContinuousMap.coe_sum, Finset.sum_apply, radonConvFun_smul,
    ContinuousMap.smul_apply, smul_eq_mul, radonConvFun_char, addCharContinuousMap_apply,
    vilenkinDualChar_apply, vilenkinChaosPoly_apply, ← vilenkinChaosChar_def]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Convolving `vilenkinUnionChaosPoly p d S c` with any Radon functional `ν` multiplies each union
chaos coefficient `c u` by `addFourierStieltjes ν (vilenkinDualChar p (unionPaleyIndex p d u))`. -/
theorem radonConvFun_vilenkinUnionChaosPoly {p : ℕ} [NeZero p] (d : ℕ)
    (S : Finset (UnionChaosIndex p d)) (c : UnionChaosIndex p d → ℂ)
    (ν : StrongDual ℂ C(VilenkinGroup p, ℂ)) :
    radonConvFun (vilenkinUnionChaosPoly p d S c) ν =
      vilenkinUnionChaosPoly p d S
        (fun u ↦ c u * addFourierStieltjes ν (vilenkinDualChar p (unionPaleyIndex p d u))) := by
  have hpoly : vilenkinUnionChaosPoly p d S c =
      ∑ u ∈ S, c u • addCharContinuousMap (vilenkinDualChar p (unionPaleyIndex p d u)) := by
    ext g
    simp only [vilenkinUnionChaosPoly_apply, ContinuousMap.coe_sum, Finset.sum_apply,
      ContinuousMap.smul_apply, smul_eq_mul, addCharContinuousMap_apply, vilenkinDualChar_apply,
      vilenkinUnionChaosChar_def]
  ext g
  rw [hpoly, radonConvFun_sum]
  simp only [ContinuousMap.coe_sum, Finset.sum_apply, radonConvFun_smul,
    ContinuousMap.smul_apply, smul_eq_mul, radonConvFun_char, addCharContinuousMap_apply,
    vilenkinDualChar_apply, vilenkinUnionChaosPoly_apply, ← vilenkinUnionChaosChar_def]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

end ConvolutionPolynomials

/-! ### 2. Single-Sequence $p$-Adic Rademacher Chaos (`\label{nadolyche}`) -/

section SingleSequenceChaos

/-- Uniform $\ell_{2d/(d+1)}$-Sidon constant `(2 : ℝ) ^ d * bleiChaosConst d` for single-sequence
$p$-adic Rademacher chaos systems, independent of `p`, `N`, the polynomial, and `j`. -/
def singleJChaosSidonConst (d : ℕ) : ℝ :=
  (2 : ℝ) ^ d * bleiChaosConst d

theorem singleJChaosSidonConst_def (d : ℕ) :
    singleJChaosSidonConst d = (2 : ℝ) ^ d * bleiChaosConst d := rfl

/-- `singleJChaosSidonConst d` is strictly positive for every `d : ℕ`. -/
theorem singleJChaosSidonConst_pos (d : ℕ) : 0 < singleJChaosSidonConst d := by
  rw [singleJChaosSidonConst_def]
  exact mul_pos (by positivity) (bleiChaosConst_pos d)

/-- Coefficient sequence `a_k` for the Riesz--Rademacher product measure associated to `j : ℕ → ℕ`
and a bounded real sequence `r : ℕ → ℝ`: `(r k : ℂ) / 2` when `(2 * j k) % p = 0` (`R_k^{j_k}`
real-valued), and `(r k : ℂ)` otherwise. -/
def thmOneCoeffSeq (p : ℕ) (j : ℕ → ℕ) (r : ℕ → ℝ) (k : ℕ) : ℂ :=
  if (2 * j k) % p = 0 then (r k : ℂ) / 2 else (r k : ℂ)

theorem thmOneCoeffSeq_def (p : ℕ) (j : ℕ → ℕ) (r : ℕ → ℝ) (k : ℕ) :
    thmOneCoeffSeq p j r k = if (2 * j k) % p = 0 then (r k : ℂ) / 2 else (r k : ℂ) := rfl

/-- When `|r k| ≤ 1`, the Riesz--Rademacher coefficient `thmOneCoeffSeq p j r k` has norm at most
`1`. -/
theorem norm_thmOneCoeffSeq_le_one (p : ℕ) (j : ℕ → ℕ) {r : ℕ → ℝ} {k : ℕ} (hr : |r k| ≤ 1) :
    ‖thmOneCoeffSeq p j r k‖ ≤ 1 := by
  rw [thmOneCoeffSeq_def]
  split_ifs
  · rw [norm_div, Complex.norm_real, Real.norm_eq_abs, Complex.norm_ofNat]; linarith
  · simpa [Complex.norm_real] using hr

private lemma rieszRademacherLocalCoeff_thmOneCoeffSeq (p : ℕ) (j : ℕ → ℕ) (r : ℕ → ℝ) (k : ℕ) :
    rieszRademacherLocalCoeff p j (thmOneCoeffSeq p j r) k (j k) = (r k : ℂ) / 2 := by
  rw [rieszRademacherLocalCoeff_def, thmOneCoeffSeq_def]
  by_cases h2j : (2 * j k) % p = 0
  · simp only [h2j, ↓reduceIte]
    rw [show ((r k : ℂ) / 2) = ((r k / 2 : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_re]
  · have hjj : (j k + j k) % p ≠ 0 := by simpa [two_mul] using h2j
    simp [h2j, hjj]

/-- Fourier--Vilenkin--Crestenson coefficient formula `(∏ i, r (k_i)) / 2 ^ d` for the
Riesz--Rademacher measure with coefficients `thmOneCoeffSeq p j r` at the Paley index of
`ChaosFreq.toChaosIndex hj k`. -/
theorem addFourierStieltjes_thmOneFunctional {p d : ℕ} [NeZero p] (hp : 1 < p) {j : ℕ → ℕ}
    (hj : ∀ k, j k ∈ Finset.Ico 1 p) {r : ℕ → ℝ} (hr : ∀ k, |r k| ≤ 1) (k : ChaosFreq d) :
    addFourierStieltjes
        (rieszRademacherFunctional hp (fun m ↦ Finset.mem_Ico.mp (hj m))
          (fun m ↦ norm_thmOneCoeffSeq_le_one p j (hr m)))
        (vilenkinDualChar p (paleyIndex p d (ChaosFreq.toChaosIndex hj k))) =
      (∏ i : Fin d, (r (k.1 i) : ℂ)) / (2 : ℂ) ^ d := by
  let idx : ChaosIndex p d := ChaosFreq.toChaosIndex hj k
  rw [addFourierStieltjes_rieszRademacherFunctional, nonzeroDigitPositions_paleyIndex hp idx,
    Finset.prod_image fun a _ b _ hab ↦ idx.1.2.injective hab]
  calc ∏ i : Fin d,
        rieszRademacherLocalCoeff p j (thmOneCoeffSeq p j r) (idx.1.1 i)
          (QMC.digit p (paleyIndex p d idx) (idx.1.1 i))
      = ∏ i : Fin d, ((r (k.1 i) : ℂ) / 2) := Finset.prod_congr rfl fun i _ ↦ by
        rw [digit_paleyIndex_apply hp idx i, ChaosFreq.toChaosIndex_snd, ChaosFreq.toChaosIndex_fst,
          rieszRademacherLocalCoeff_thmOneCoeffSeq]
    _ = (∏ i : Fin d, (r (k.1 i) : ℂ)) / (2 : ℂ) ^ d := by
        rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Uniform-norm $\ell_{2d/(d+1)}$-Sidon bound on `VilenkinGroup p` for bounded single-sequence
$p$-adic Rademacher chaos polynomials. -/
theorem singleJChaos_vilenkin_norm_bound {p d : ℕ} [NeZero p] (hp : 1 < p) (hd : 1 ≤ d)
    {j : ℕ → ℕ} (hj : ∀ k, j k ∈ Finset.Ico 1 p) (N : ℕ) (C_coeff : ChaosFreqBound d N → ℂ) :
    let emb : ChaosFreqBound d N ↪ ChaosIndex p d :=
      ChaosFreqBound.toChaosFreq.trans (ChaosFreq.toChaosIndex hj)
    (∑ k : ChaosFreqBound d N, ‖C_coeff k‖ ^ (2 * (d : ℝ) / ((d : ℝ) + 1))) ^
        (((d : ℝ) + 1) / (2 * (d : ℝ))) ≤
      singleJChaosSidonConst d *
        ‖vilenkinChaosPoly p d (Finset.univ.map emb) (Function.extend emb C_coeff 0)‖ := by
  classical
  intro emb
  let sIdx : Finset (ChaosIndex p d) := Finset.univ.map emb
  let cIdx : ChaosIndex p d → ℂ := Function.extend emb C_coeff 0
  let Q : C(VilenkinGroup p, ℂ) := vilenkinChaosPoly p d sIdx cIdx
  have hcIdx : ∀ k : ChaosFreqBound d N, cIdx (emb k) = C_coeff k := fun k ↦
    emb.injective.extend_apply C_coeff 0 k
  have hsign_bd : ∀ ε : Fin (N + 1) → ℤˣ,
      ‖∑ k : ChaosFreqBound d N,
          (C_coeff k * vilenkinChaosChar p d (emb k) 0) *
            ∏ i : Fin d, ((ε (k.1 i) : ℤ) : ℂ)‖ ≤ (2 : ℝ) ^ d * ‖Q‖ := by
    intro ε
    let r : ℕ → ℝ := fun m ↦ if hm : m < N + 1 then ((ε ⟨m, hm⟩ : ℤ) : ℝ) else 1
    have hr : ∀ m, |r m| ≤ 1 := fun m ↦ by
      dsimp only [r]; split_ifs with hm
      · rcases Int.units_eq_one_or (ε ⟨m, hm⟩) with h | h <;> simp [h]
      · norm_num
    let ρ := rieszRademacherFunctional hp (fun m ↦ Finset.mem_Ico.mp (hj m))
      (fun m ↦ norm_thmOneCoeffSeq_le_one p j (hr m))
    have hconv0 : radonConvFun Q ρ 0 = ((2 : ℂ) ^ d)⁻¹ * ∑ k : ChaosFreqBound d N,
        (C_coeff k * vilenkinChaosChar p d (emb k) 0) * ∏ i : Fin d, ((ε (k.1 i) : ℤ) : ℂ) := by
      have hrc := DFunLike.congr_fun (radonConvFun_vilenkinChaosPoly d sIdx cIdx ρ) 0
      rw [hrc, vilenkinChaosPoly_apply, Finset.sum_map, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hemb_eq : emb k = ChaosFreq.toChaosIndex hj (ChaosFreqBound.toChaosFreq k) := rfl
      have hfour : addFourierStieltjes ρ (vilenkinDualChar p (paleyIndex p d (emb k))) =
          (∏ i : Fin d, ((ε (k.1 i) : ℤ) : ℂ)) / (2 : ℂ) ^ d := by
        rw [hemb_eq, addFourierStieltjes_thmOneFunctional hp hj hr]
        congr 1
        exact Finset.prod_congr rfl fun i _ ↦ by
          dsimp only [r]
          split_ifs with h
          · rfl
          · exact absurd (k.1 i).2 h
      rw [hcIdx k, hfour, div_eq_mul_inv]; ring
    have hnorm_conv : ‖radonConvFun Q ρ 0‖ ≤ ‖Q‖ :=
      ((radonConvFun Q ρ).norm_coe_le_norm 0).trans
        ((norm_radonConvFun_le Q ρ).trans_eq (by rw [norm_rieszRademacherFunctional, one_mul]))
    rw [hconv0, norm_mul, norm_inv, norm_pow, Complex.norm_ofNat] at hnorm_conv
    exact (inv_mul_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ d)).mp hnorm_conv
  have hblei := blei_rademacherChaos_complex_cube hd
    (fun k : ChaosFreqBound d N ↦ C_coeff k * vilenkinChaosChar p d (emb k) 0)
    (mul_nonneg (by positivity) (norm_nonneg Q)) hsign_bd
  have hnorm_eq : (∑ k : ChaosFreqBound d N,
      ‖C_coeff k * vilenkinChaosChar p d (emb k) 0‖ ^ (2 * (d : ℝ) / ((d : ℝ) + 1))) =
      ∑ k : ChaosFreqBound d N, ‖C_coeff k‖ ^ (2 * (d : ℝ) / ((d : ℝ) + 1)) :=
    Finset.sum_congr rfl fun k _ ↦ by rw [norm_mul, norm_vilenkinChaosChar, mul_one]
  rw [hnorm_eq] at hblei
  exact hblei.trans_eq (by rw [singleJChaosSidonConst_def]; ring)

private lemma eLpNormEssSup_singleJChaos_bound_eq {p d : ℕ} [NeZero p] (hp : 1 < p)
    {j : ℕ → ℕ} (hj : ∀ k, j k ∈ Finset.Ico 1 p) (N : ℕ) (C_coeff : ChaosFreqBound d N → ℂ) :
    let emb : ChaosFreqBound d N ↪ ChaosIndex p d :=
      ChaosFreqBound.toChaosFreq.trans (ChaosFreq.toChaosIndex hj)
    eLpNormEssSup
        (fun x ↦ ∑ k : ChaosFreqBound d N,
          C_coeff k * ∏ i : Fin d, genRademacher p ((k.1 i).1) x ^ j ((k.1 i).1))
        (volume.restrict (Set.Ico (0 : ℝ) 1)) =
      ENNReal.ofReal
        ‖vilenkinChaosPoly p d (Finset.univ.map emb) (Function.extend emb C_coeff 0)‖ := by
  classical
  intro emb
  have hfn : (fun x ↦ ∑ k : ChaosFreqBound d N,
        C_coeff k * ∏ i : Fin d, genRademacher p ((k.1 i).1) x ^ j ((k.1 i).1)) =
      fun x ↦ ∑ idx ∈ Finset.univ.map emb,
        Function.extend emb C_coeff 0 idx * chaosFunction p d idx x := by
    ext x; rw [Finset.sum_map]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [emb.injective.extend_apply C_coeff 0 k]; rfl
  rw [hfn, eLpNormEssSup_chaos_sum_eq_ofReal_norm hp d]

/-- Bounded-sum $\ell_{2d/(d+1)}$-Sidon inequality (`ℝ≥0∞` form) on `[0, 1)` for single-sequence
$p$-adic Rademacher chaos polynomials (`\label{nadolyche}`). -/
theorem singleJChaos_sidon_bound {p d : ℕ} (hp : 1 < p) (hd : 1 ≤ d)
    {j : ℕ → ℕ} (hj : ∀ k, j k ∈ Finset.Ico 1 p) (N : ℕ) (C_coeff : ChaosFreqBound d N → ℂ) :
    ENNReal.ofReal
        ((∑ k : ChaosFreqBound d N, ‖C_coeff k‖ ^ (2 * (d : ℝ) / ((d : ℝ) + 1))) ^
          (((d : ℝ) + 1) / (2 * (d : ℝ)))) ≤
      ENNReal.ofReal (singleJChaosSidonConst d) *
        eLpNormEssSup
          (fun x ↦ ∑ k : ChaosFreqBound d N,
            C_coeff k * ∏ i : Fin d, genRademacher p ((k.1 i).1) x ^ j ((k.1 i).1))
          (volume.restrict (Set.Ico (0 : ℝ) 1)) := by
  have hnz : NeZero p := ⟨by omega⟩
  rw [eLpNormEssSup_singleJChaos_bound_eq hp hj N C_coeff,
    ← ENNReal.ofReal_mul (singleJChaosSidonConst_pos d).le]
  exact ENNReal.ofReal_le_ofReal (singleJChaos_vilenkin_norm_bound hp hd hj N C_coeff)

/-- Real-valued `.toReal` bounded-sum $\ell_{2d/(d+1)}$-Sidon inequality on `[0, 1)` for
single-sequence $p$-adic Rademacher chaos polynomials (`\label{nadolyche}`). -/
theorem singleJChaos_sidon_bound_toReal {p d : ℕ} (hp : 1 < p) (hd : 1 ≤ d)
    {j : ℕ → ℕ} (hj : ∀ k, j k ∈ Finset.Ico 1 p) (N : ℕ) (C_coeff : ChaosFreqBound d N → ℂ) :
    ((∑ k : ChaosFreqBound d N, ‖C_coeff k‖ ^ (2 * (d : ℝ) / ((d : ℝ) + 1))) ^
        (((d : ℝ) + 1) / (2 * (d : ℝ)))) ≤
      singleJChaosSidonConst d *
        (eLpNormEssSup
          (fun x ↦ ∑ k : ChaosFreqBound d N,
            C_coeff k * ∏ i : Fin d, genRademacher p ((k.1 i).1) x ^ j ((k.1 i).1))
          (volume.restrict (Set.Ico (0 : ℝ) 1))).toReal := by
  have hnz : NeZero p := ⟨by omega⟩
  rw [eLpNormEssSup_singleJChaos_bound_eq hp hj N C_coeff, ENNReal.toReal_ofReal (norm_nonneg _)]
  exact singleJChaos_vilenkin_norm_bound hp hd hj N C_coeff

/-- For `1 < p`, `1 ≤ d`, and any sequence `j : ℕ → ℕ` with `j k ∈ {1, …, p - 1}`,
`singleJChaosFunction p d j` is a `(2d / (d + 1), singleJChaosSidonConst d)`-Sidon system on
`([0, 1), volume)` (`\label{nadolyche}`). -/
theorem singleJChaosFunction_isQSidonSystemWith {p d : ℕ} (hp : 1 < p) (hd : 1 ≤ d)
    {j : ℕ → ℕ} (hj : ∀ k, j k ∈ Finset.Ico 1 p) :
    IsQSidonSystemWith (2 * (d : ℝ) / ((d : ℝ) + 1)) (singleJChaosSidonConst d)
      (singleJChaosFunction p d j) (volume.restrict (Set.Ico (0 : ℝ) 1)) := by
  classical
  rw [isQSidonSystemWith_def]
  intro s a
  let q : ℝ := 2 * (d : ℝ) / ((d : ℝ) + 1)
  have hq_pos : 0 < q := by dsimp [q]; positivity
  let N : ℕ := s.sup fun k ↦ Finset.univ.sup k.1
  let s' : Finset (ChaosFreqBound d N) :=
    s.preimage ChaosFreqBound.toChaosFreq ChaosFreqBound.toChaosFreq.injective.injOn
  have hs_map : s'.map ChaosFreqBound.toChaosFreq = s := by
    ext k; rw [Finset.mem_map]
    refine ⟨fun ⟨_, hk', h⟩ ↦ h ▸ Finset.mem_preimage.mp hk', fun hk ↦ ?_⟩
    have hlt : ∀ i : Fin d, k.1 i < N + 1 := fun i ↦ by
      have h1 := Finset.le_sup (f := k.1) (Finset.mem_univ i)
      have h2 := Finset.le_sup (f := fun m : ChaosFreq d ↦ Finset.univ.sup m.1) hk
      omega
    let k' : ChaosFreqBound d N := ⟨fun i ↦ ⟨k.1 i, hlt i⟩, fun _ _ hab ↦ k.2 hab⟩
    have hto : ChaosFreqBound.toChaosFreq k' = k := by ext i; rfl
    exact ⟨k', Finset.mem_preimage.mpr (hto ▸ hk), hto⟩
  let C_coeff : ChaosFreqBound d N → ℂ :=
    fun k ↦ if k ∈ s' then a (ChaosFreqBound.toChaosFreq k) else 0
  have hsum_lhs : (∑ k : ChaosFreqBound d N, ‖C_coeff k‖ ^ q) = ∑ k ∈ s, ‖a k‖ ^ q := by
    rw [← hs_map, Finset.sum_map, ← Finset.sum_subset (Finset.subset_univ s')]
    · exact Finset.sum_congr rfl fun k hk ↦ by simp [C_coeff, hk]
    · intro k _ hk; simp [C_coeff, hk, Real.zero_rpow hq_pos.ne']
  have hsum_rhs : (fun x ↦ ∑ k : ChaosFreqBound d N,
        C_coeff k * ∏ i : Fin d, genRademacher p ((k.1 i).1) x ^ j ((k.1 i).1)) =
      fun x ↦ ∑ k ∈ s, a k * singleJChaosFunction p d j k x := by
    ext x; rw [← hs_map, Finset.sum_map, ← Finset.sum_subset (Finset.subset_univ s')]
    · exact Finset.sum_congr rfl fun k hk ↦ by simp [C_coeff, hk, singleJChaosFunction_def]
    · intro k _ hk; simp [C_coeff, hk]
  have hbd := singleJChaos_sidon_bound hp hd hj N C_coeff
  rwa [show 1 / q = ((d : ℝ) + 1) / (2 * (d : ℝ)) by dsimp [q]; rw [one_div_div],
    ← hsum_lhs, ← hsum_rhs]

/-- Every single-sequence $p$-adic Rademacher chaos system (`1 < p`, `1 ≤ d`,
`j k ∈ {1, …, p - 1}`) is an $\ell_{2d/(d+1)}$-Sidon system on `[0, 1)` (`\label{nadolyche}`). -/
theorem singleJChaosFunction_isQSidonSystem {p d : ℕ} (hp : 1 < p) (hd : 1 ≤ d)
    {j : ℕ → ℕ} (hj : ∀ k, j k ∈ Finset.Ico 1 p) :
    IsQSidonSystem (2 * (d : ℝ) / ((d : ℝ) + 1)) (singleJChaosFunction p d j)
      (volume.restrict (Set.Ico (0 : ℝ) 1)) :=
  (singleJChaosFunction_isQSidonSystemWith hp hd hj).isQSidonSystem (singleJChaosSidonConst_pos d)

/-- Uniform-in-`p`-and-`j` formulation of `\label{nadolyche}`: for every `1 ≤ d`, there exists a
single constant `C > 0` depending only on `d` that serves simultaneously for all bases `1 < p` and
all digit sequences `j : ℕ → ℕ` in `{1, …, p - 1}`. -/
theorem exists_singleJChaos_uniform_sidonConst {d : ℕ} (hd : 1 ≤ d) :
    ∃ C > 0, ∀ {p : ℕ}, 1 < p → ∀ {j : ℕ → ℕ}, (∀ k, j k ∈ Finset.Ico 1 p) →
      IsQSidonSystemWith (2 * (d : ℝ) / ((d : ℝ) + 1)) C (singleJChaosFunction p d j)
        (volume.restrict (Set.Ico (0 : ℝ) 1)) :=
  ⟨singleJChaosSidonConst d, singleJChaosSidonConst_pos d,
    fun hp _ hj ↦ singleJChaosFunction_isQSidonSystemWith hp hd hj⟩

end SingleSequenceChaos

/-! ### 3. Full $d$-th Order $p$-Adic Rademacher Chaos (`\label{mainS}`) -/

section FullChaos

/-- The Lemma 1 variation bound satisfies `1 ≤ lemmaOneVarBound d` for every `d : ℕ` (attained via
evaluation of `lemmaOnePoly d` at the node `1`). -/
theorem one_le_lemmaOneVarBound (d : ℕ) : 1 ≤ lemmaOneVarBound d := by
  let q₀ : { q : ℕ × ℕ // q.1 ≤ d ∧ q.2 ≤ d - q.1 } := ⟨(d, 0), ⟨le_rfl, by omega⟩⟩
  have hnode : lemmaOneNodeVal d (some q₀) = 1 := by rw [lemmaOneNodeVal_some]; simp [q₀]
  have heval1 : (lemmaOnePoly d).eval 1 = 1 := by
    have h := lemmaOnePoly_eval_at_node d (some q₀)
    simpa [hnode, lemmaOneTarget_some, q₀] using h
  calc (1 : ℝ)
      = ‖((lemmaOnePoly d).eval 1 : ℂ)‖ := by rw [heval1, norm_one]
    _ = ‖∑ m ∈ Finset.range ((lemmaOnePoly d).natDegree + 1),
          (lemmaOnePoly d).coeff m * (1 : ℂ) ^ m‖ := by rw [Polynomial.eval_eq_sum_range]
    _ ≤ ∑ m ∈ Finset.range ((lemmaOnePoly d).natDegree + 1),
          ‖(lemmaOnePoly d).coeff m * (1 : ℂ) ^ m‖ := norm_sum_le _ _
    _ = lemmaOneVarBound d := by
        rw [lemmaOneVarBound_def]
        exact Finset.sum_congr rfl fun m _ ↦ by rw [one_pow, mul_one]

/-- `lemmaOneVarBound d` is strictly positive for every `d : ℕ`. -/
theorem lemmaOneVarBound_pos (d : ℕ) : 0 < lemmaOneVarBound d :=
  zero_lt_one.trans_le (one_le_lemmaOneVarBound d)

/-- $\ell_{2d/(d+1)}$-Sidon constant for the full $d$-th order $p$-adic generalized Rademacher
chaos system `A_d` (`\label{mainS}`). -/
def padicChaosSidonConst (p d : ℕ) : ℝ :=
  lemmaOneVarBound d * singleJChaosSidonConst d *
    (((p - 1 : ℕ) : ℝ) ^ d) ^ (((d : ℝ) + 1) / (2 * (d : ℝ)))

theorem padicChaosSidonConst_def (p d : ℕ) :
    padicChaosSidonConst p d =
      lemmaOneVarBound d * singleJChaosSidonConst d *
        (((p - 1 : ℕ) : ℝ) ^ d) ^ (((d : ℝ) + 1) / (2 * (d : ℝ))) := rfl

/-- `padicChaosSidonConst p d` is strictly positive whenever `1 < p`. -/
theorem padicChaosSidonConst_pos {p : ℕ} (hp : 1 < p) (d : ℕ) :
    0 < padicChaosSidonConst p d := by
  rw [padicChaosSidonConst_def]
  have hp1 : (0 : ℝ) < ((p - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  exact mul_pos (mul_pos (lemmaOneVarBound_pos d) (singleJChaosSidonConst_pos d))
    (Real.rpow_pos_of_pos (pow_pos hp1 d) _)

/-- Equivalence of `padicChaosSidonConst p d` with the combined `(C_1 * C_2 * (p - 1) ^ d)` power
form from the proof of `\label{mainS}` (`1 ≤ d`). -/
theorem padicChaosSidonConst_eq_rpow {p d : ℕ} (hd : 1 ≤ d) :
    padicChaosSidonConst p d =
      ((lemmaOneVarBound d ^ (2 * (d : ℝ) / ((d : ℝ) + 1)) *
          singleJChaosSidonConst d ^ (2 * (d : ℝ) / ((d : ℝ) + 1)) *
          ((p - 1 : ℕ) : ℝ) ^ d) ^ (((d : ℝ) + 1) / (2 * (d : ℝ)))) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  let q : ℝ := 2 * (d : ℝ) / ((d : ℝ) + 1)
  have hinv : q * (((d : ℝ) + 1) / (2 * (d : ℝ))) = 1 := by dsimp [q]; field_simp
  have hc1 := (lemmaOneVarBound_pos d).le
  have hc2 := (singleJChaosSidonConst_pos d).le
  rw [padicChaosSidonConst_def, Real.mul_rpow (mul_nonneg (Real.rpow_nonneg hc1 _)
      (Real.rpow_nonneg hc2 _)) (by positivity),
    Real.mul_rpow (Real.rpow_nonneg hc1 _) (Real.rpow_nonneg hc2 _),
    ← Real.rpow_mul hc1, ← Real.rpow_mul hc2, hinv, Real.rpow_one, Real.rpow_one]

private lemma card_fiber_singleJ {p d N : ℕ} (k : ChaosFreqBound d N)
    (l : Fin d → ChaosDigit p) :
    (Finset.univ.filter
      (fun J : Fin (N + 1) → ChaosDigit p ↦ (fun i ↦ J (k.1 i)) = l)).card =
      (p - 1) ^ (N + 1 - d) := by
  classical
  let S : Finset (Fin (N + 1)) := Finset.univ.image k.1
  have hS_card : S.card = d := by
    rw [Finset.card_image_of_injective _ k.2.injective, Finset.card_fin]
  have hSc_card : (Sᶜ : Finset (Fin (N + 1))).card = N + 1 - d := by
    rw [Finset.card_compl, Fintype.card_fin, hS_card]
  let idxOf : ∀ m ∈ S, Fin d := fun m hm ↦ Classical.choose (Finset.mem_image.mp hm)
  have hidxOf_spec : ∀ m (hm : m ∈ S), k.1 (idxOf m hm) = m :=
    fun m hm ↦ (Classical.choose_spec (Finset.mem_image.mp hm)).2
  have hidxOf_apply : ∀ i : Fin d,
      idxOf (k.1 i) (Finset.mem_image_of_mem k.1 (Finset.mem_univ i)) = i :=
    fun i ↦ k.2.injective (hidxOf_spec (k.1 i) (Finset.mem_image_of_mem k.1 (Finset.mem_univ i)))
  let e : { J : Fin (N + 1) → ChaosDigit p // (fun i ↦ J (k.1 i)) = l } ≃
      (↥(Sᶜ) → ChaosDigit p) :=
    { toFun := fun J m ↦ J.1 m.1
      invFun := fun g ↦
        ⟨fun m ↦ if hm : m ∈ S then l (idxOf m hm) else g ⟨m, Finset.mem_compl.mpr hm⟩,
          funext fun i ↦ by
            have hm : k.1 i ∈ S := Finset.mem_image_of_mem k.1 (Finset.mem_univ i)
            simp [hm, hidxOf_apply i]⟩
      left_inv := fun ⟨J, hJ⟩ ↦ Subtype.ext (funext fun m ↦ by
        by_cases hm : m ∈ S
        · simp only [hm, ↓reduceDIte]
          rw [← congrFun hJ (idxOf m hm), hidxOf_spec m hm]
        · simp [hm])
      right_inv := fun g ↦ funext fun ⟨m, hm⟩ ↦ by simp [Finset.mem_compl.mp hm] }
  have hcard_sub : Fintype.card { J : Fin (N + 1) → ChaosDigit p // (fun i ↦ J (k.1 i)) = l } =
      (Finset.univ.filter (fun J : Fin (N + 1) → ChaosDigit p ↦ (fun i ↦ J (k.1 i)) = l)).card :=
    Fintype.card_of_subtype _ fun _ ↦ by simp
  rw [← hcard_sub, Fintype.card_congr e, Fintype.card_fun, card_chaosDigit, Fintype.card_coe,
    hSc_card]

/-- Combinatorial fiber-summation identity over all finite digit sequences
`J : Fin (N + 1) → ChaosDigit p`: every bounded `d`-chaos index `idx : ChaosIndexBound p d N`
is selected by `(p - 1) ^ (N + 1 - d)` sequences `J`. -/
theorem sum_singleJ_eq_pow_smul_sum_chaosIndexBound {p d N : ℕ} {M : Type*} [AddCommMonoid M]
    (F : ChaosIndexBound p d N → M) :
    (∑ J : Fin (N + 1) → ChaosDigit p, ∑ k : ChaosFreqBound d N, F (k, fun i ↦ J (k.1 i))) =
      (p - 1) ^ (N + 1 - d) • ∑ idx : ChaosIndexBound p d N, F idx := by
  classical
  rw [Finset.sum_comm, Fintype.sum_prod_type, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Finset.sum_fiberwise Finset.univ (fun J : Fin (N + 1) → ChaosDigit p ↦ fun i ↦ J (k.1 i))
    (fun J ↦ F (k, fun i ↦ J (k.1 i))), Finset.smul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hcongr : ∑ J ∈ Finset.univ.filter (fun J : Fin (N + 1) → ChaosDigit p ↦
        (fun i ↦ J (k.1 i)) = l), F (k, fun i ↦ J (k.1 i)) =
      ∑ _ ∈ Finset.univ.filter (fun J : Fin (N + 1) → ChaosDigit p ↦
        (fun i ↦ J (k.1 i)) = l), F (k, l) :=
    Finset.sum_congr rfl fun J hJ ↦ by rw [(Finset.mem_filter.mp hJ).2]
  rw [hcongr, Finset.sum_const, card_fiber_singleJ k l]

/-- Averaging decomposition `\eqref{12}` (`Sidon-property.tex`, lines 325–327): every bounded
$d$-th order $p$-adic chaos polynomial (`1 < p`) equals `(p - 1)^{-(N + 1 - d)}` times the sum of
its single-sequence projections `Q_J` over `J : Fin (N + 1) → ChaosDigit p`. -/
theorem chaos_decomposition_avg {p d N : ℕ} (hp : 1 < p)
    (C_coeff : ChaosFreqBound d N → (Fin d → ChaosDigit p) → ℂ) (x : ℝ) :
    (((p - 1 : ℕ) : ℂ) ^ (N + 1 - d))⁻¹ *
        ∑ J : Fin (N + 1) → ChaosDigit p, ∑ k : ChaosFreqBound d N,
          C_coeff k (fun i ↦ J (k.1 i)) *
            ∏ i : Fin d, genRademacher p ((k.1 i).1) x ^ (J (k.1 i)).1 =
      ∑ k : ChaosFreqBound d N, ∑ l : Fin d → ChaosDigit p,
        C_coeff k l * ∏ i : Fin d, genRademacher p ((k.1 i).1) x ^ (l i).1 := by
  have hp1_ne : ((p - 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsum := sum_singleJ_eq_pow_smul_sum_chaosIndexBound
    (fun idx : ChaosIndexBound p d N ↦
      C_coeff idx.1 idx.2 * ∏ i : Fin d, genRademacher p ((idx.1.1 i).1) x ^ (idx.2 i).1)
  rw [hsum, nsmul_eq_mul, Nat.cast_pow, Fintype.sum_prod_type,
    inv_mul_cancel_left₀ (pow_ne_zero _ hp1_ne)]

/-- Uniform-norm $\ell_{2d/(d+1)}$-Sidon bound on `VilenkinGroup p` for bounded $d$-th order
$p$-adic Rademacher chaos polynomials (`\label{mainS}`). -/
theorem chaos_vilenkin_norm_bound {p d : ℕ} [NeZero p] (hp : 1 < p) (hd : 1 ≤ d) (N : ℕ)
    (C_coeff : ChaosIndexBound p d N → ℂ) :
    let emb : ChaosIndexBound p d N ↪ ChaosIndex p d := ChaosIndexBound.toChaosIndex
    (∑ idx : ChaosIndexBound p d N, ‖C_coeff idx‖ ^ (2 * (d : ℝ) / ((d : ℝ) + 1))) ^
        (((d : ℝ) + 1) / (2 * (d : ℝ))) ≤
      padicChaosSidonConst p d *
        ‖vilenkinChaosPoly p d (Finset.univ.map emb) (Function.extend emb C_coeff 0)‖ := by
  classical
  intro emb
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  let q : ℝ := 2 * (d : ℝ) / ((d : ℝ) + 1)
  have hq_pos : 0 < q := by dsimp [q]; positivity
  let sIdx : Finset (ChaosIndex p d) := Finset.univ.map emb
  let cIdx : ChaosIndex p d → ℂ := Function.extend emb C_coeff 0
  let Q : C(VilenkinGroup p, ℂ) := vilenkinChaosPoly p d sIdx cIdx
  change (∑ idx : ChaosIndexBound p d N, ‖C_coeff idx‖ ^ q) ^ (((d : ℝ) + 1) / (2 * (d : ℝ))) ≤
    padicChaosSidonConst p d * ‖Q‖
  by_cases hempty : IsEmpty (ChaosFreqBound d N)
  · have hidx_empty : IsEmpty (ChaosIndexBound p d N) := inferInstance
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    rw [Real.zero_rpow (by positivity)]
    exact mul_nonneg (padicChaosSidonConst_pos hp d).le (norm_nonneg Q)
  · obtain ⟨k₀⟩ := not_isEmpty_iff.mp hempty
    have hdN : d ≤ N + 1 := by simpa using Fintype.card_le_of_injective k₀.1 k₀.2.injective
    have hcIdx : ∀ idx : ChaosIndexBound p d N, cIdx (emb idx) = C_coeff idx := fun idx ↦
      emb.injective.extend_apply C_coeff 0 idx
    have hJ_bound : ∀ J : Fin (N + 1) → ChaosDigit p,
        ∑ k : ChaosFreqBound d N, ‖C_coeff (k, fun i ↦ J (k.1 i))‖ ^ q ≤
          (lemmaOneVarBound d * singleJChaosSidonConst d) ^ q * ‖Q‖ ^ q := by
      intro J
      let jseq : ℕ → ℕ := fun m ↦ if hm : m < N + 1 then (J ⟨m, hm⟩).1 else 1
      have hjseq : ∀ m, jseq m ∈ Finset.Ico 1 p := fun m ↦ by
        dsimp only [jseq]; split_ifs with hm
        · exact (J ⟨m, hm⟩).2
        · exact Finset.mem_Ico.mpr ⟨le_rfl, hp⟩
      let ν := lemmaOneMeasureFunctional hp d (fun m ↦ Finset.mem_Ico.mp (hjseq m))
      let embJ : ChaosFreqBound d N ↪ ChaosIndex p d :=
        ChaosFreqBound.toChaosFreq.trans (ChaosFreq.toChaosIndex hjseq)
      let cJ : ChaosFreqBound d N → ℂ := fun k ↦ C_coeff (k, fun i ↦ J (k.1 i))
      let QJ : C(VilenkinGroup p, ℂ) :=
        vilenkinChaosPoly p d (Finset.univ.map embJ) (Function.extend embJ cJ 0)
      have hconv_eq : radonConvFun Q ν = QJ := by
        ext g
        rw [radonConvFun_vilenkinChaosPoly, vilenkinChaosPoly_apply, Finset.sum_map,
          Fintype.sum_prod_type]
        dsimp only [QJ]; rw [vilenkinChaosPoly_apply, Finset.sum_map]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hj_apply : ∀ i : Fin d, jseq (k.1 i).1 = (J (k.1 i)).1 := fun i ↦ by
          dsimp only [jseq]
          split_ifs with h
          · rfl
          · exact absurd (k.1 i).2 h
        have hmatch_iff : ∀ l : Fin d → ChaosDigit p,
            (∀ i : Fin d, ((emb (k, l)).2 i).1 = jseq ((emb (k, l)).1.1 i)) ↔
              l = fun i ↦ J (k.1 i) := fun l ↦ by
          refine ⟨fun hl ↦ funext fun i ↦ Subtype.ext ?_, fun h i ↦ ?_⟩
          · have hli := hl i
            rwa [ChaosIndexBound.toChaosIndex_snd, ChaosIndexBound.toChaosIndex_fst,
              ChaosFreqBound.toChaosFreq_apply, hj_apply i] at hli
          · subst h
            rw [ChaosIndexBound.toChaosIndex_snd, ChaosIndexBound.toChaosIndex_fst,
              ChaosFreqBound.toChaosFreq_apply, hj_apply i]
        have hinner : ∑ l : Fin d → ChaosDigit p,
              cIdx (emb (k, l)) *
                addFourierStieltjes ν (vilenkinDualChar p (paleyIndex p d (emb (k, l)))) *
                vilenkinChaosChar p d (emb (k, l)) g =
            cJ k * vilenkinChaosChar p d (embJ k) g := by
          rw [Finset.sum_eq_single (fun i ↦ J (k.1 i))]
          · have hm : ∀ i : Fin d,
                ((emb (k, fun r ↦ J (k.1 r))).2 i).1 =
                  jseq ((emb (k, fun r ↦ J (k.1 r))).1.1 i) := (hmatch_iff _).mpr rfl
            have hemb_eq : emb (k, fun i ↦ J (k.1 i)) = embJ k := by
              refine Prod.ext rfl (funext fun i ↦ Subtype.ext ?_)
              exact (hj_apply i).symm
            rw [hcIdx, addFourierStieltjes_lemmaOneMeasure]
            split_ifs
            rw [mul_one, hemb_eq]
          · intro l _ hne
            have hnm : ¬ ∀ i : Fin d, ((emb (k, l)).2 i).1 = jseq ((emb (k, l)).1.1 i) :=
              fun h ↦ hne ((hmatch_iff l).mp h)
            rw [addFourierStieltjes_lemmaOneMeasure]
            split_ifs
            simp
          · exact fun hnot ↦ absurd (Finset.mem_univ _) hnot
        rw [hinner, embJ.injective.extend_apply cJ 0 k]
      have hQJ_norm : ‖QJ‖ ≤ lemmaOneVarBound d * ‖Q‖ := by
        rw [← hconv_eq]
        exact (norm_radonConvFun_le Q ν).trans
          (mul_le_mul_of_nonneg_right (norm_lemmaOneMeasureFunctional_le hp d _) (norm_nonneg Q))
      have hle : (∑ k : ChaosFreqBound d N, ‖cJ k‖ ^ q) ^ (((d : ℝ) + 1) / (2 * (d : ℝ))) ≤
          (lemmaOneVarBound d * singleJChaosSidonConst d) * ‖Q‖ :=
        (singleJChaos_vilenkin_norm_bound hp hd hjseq N cJ).trans
          ((mul_le_mul_of_nonneg_left hQJ_norm (singleJChaosSidonConst_pos d).le).trans_eq
            (by ring))
      have hpow := Real.rpow_le_rpow
        (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity) _) hle hq_pos.le
      have hinv : (((d : ℝ) + 1) / (2 * (d : ℝ))) * q = 1 := by dsimp [q]; field_simp
      rwa [← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ by positivity), hinv, Real.rpow_one,
        Real.mul_rpow (mul_nonneg (lemmaOneVarBound_pos d).le (singleJChaosSidonConst_pos d).le)
          (norm_nonneg Q)] at hpow
    have hsum_J := Finset.sum_le_sum fun J (_ : J ∈ Finset.univ) ↦ hJ_bound J
    have hpow_split : ((p - 1 : ℕ) : ℝ) ^ (N + 1) =
        ((p - 1 : ℕ) : ℝ) ^ (N + 1 - d) * ((p - 1 : ℕ) : ℝ) ^ d := by
      rw [← pow_add, show N + 1 - d + d = N + 1 by omega]
    rw [sum_singleJ_eq_pow_smul_sum_chaosIndexBound (fun idx ↦ ‖C_coeff idx‖ ^ q),
      nsmul_eq_mul, Nat.cast_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
      card_chaosDigit, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, hpow_split,
      mul_assoc] at hsum_J
    have hp1_pos : (0 : ℝ) < ((p - 1 : ℕ) : ℝ) ^ (N + 1 - d) :=
      pow_pos (Nat.cast_pos.mpr (by omega)) _
    have hsum_idx := le_of_mul_le_mul_left hsum_J hp1_pos
    have hpow_inv := Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ by positivity) hsum_idx
      (by positivity : 0 ≤ ((d : ℝ) + 1) / (2 * (d : ℝ)))
    refine hpow_inv.trans_eq ?_
    have hq_cancel : q * (((d : ℝ) + 1) / (2 * (d : ℝ))) = 1 := by dsimp [q]; field_simp
    have hc_nn : 0 ≤ lemmaOneVarBound d * singleJChaosSidonConst d :=
      mul_nonneg (lemmaOneVarBound_pos d).le (singleJChaosSidonConst_pos d).le
    rw [Real.mul_rpow (by positivity) (mul_nonneg (Real.rpow_nonneg hc_nn _)
        (Real.rpow_nonneg (norm_nonneg Q) _)),
      Real.mul_rpow (Real.rpow_nonneg hc_nn _) (Real.rpow_nonneg (norm_nonneg Q) _),
      ← Real.rpow_mul hc_nn, ← Real.rpow_mul (norm_nonneg Q), hq_cancel, Real.rpow_one,
      Real.rpow_one, padicChaosSidonConst_def]
    ring

private lemma eLpNormEssSup_chaos_bound_eq {p d : ℕ} [NeZero p] (hp : 1 < p) (N : ℕ)
    (C_coeff : ChaosFreqBound d N → (Fin d → ChaosDigit p) → ℂ) :
    let emb : ChaosIndexBound p d N ↪ ChaosIndex p d := ChaosIndexBound.toChaosIndex
    let cFlat : ChaosIndexBound p d N → ℂ := fun idx ↦ C_coeff idx.1 idx.2
    eLpNormEssSup
        (fun x ↦ ∑ k : ChaosFreqBound d N, ∑ l : Fin d → ChaosDigit p,
          C_coeff k l * ∏ i : Fin d, genRademacher p ((k.1 i).1) x ^ (l i).1)
        (volume.restrict (Set.Ico (0 : ℝ) 1)) =
      ENNReal.ofReal
        ‖vilenkinChaosPoly p d (Finset.univ.map emb) (Function.extend emb cFlat 0)‖ := by
  classical
  intro emb cFlat
  have hfn : (fun x ↦ ∑ k : ChaosFreqBound d N, ∑ l : Fin d → ChaosDigit p,
        C_coeff k l * ∏ i : Fin d, genRademacher p ((k.1 i).1) x ^ (l i).1) =
      fun x ↦ ∑ idx ∈ Finset.univ.map emb,
        Function.extend emb cFlat 0 idx * chaosFunction p d idx x := by
    ext x; rw [Finset.sum_map, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    rw [emb.injective.extend_apply cFlat 0 (k, l)]; rfl
  rw [hfn, eLpNormEssSup_chaos_sum_eq_ofReal_norm hp d]

/-- Bounded-sum $\ell_{2d/(d+1)}$-Sidon inequality (`ℝ≥0∞` form) on `[0, 1)` for the full $d$-th
order $p$-adic Rademacher chaos system `A_d` (`\label{mainS}`). -/
theorem chaos_sidon_bound {p d : ℕ} (hp : 1 < p) (hd : 1 ≤ d) (N : ℕ)
    (C_coeff : ChaosFreqBound d N → (Fin d → ChaosDigit p) → ℂ) :
    ENNReal.ofReal
        ((∑ k : ChaosFreqBound d N, ∑ l : Fin d → ChaosDigit p,
            ‖C_coeff k l‖ ^ (2 * (d : ℝ) / ((d : ℝ) + 1))) ^
          (((d : ℝ) + 1) / (2 * (d : ℝ)))) ≤
      ENNReal.ofReal (padicChaosSidonConst p d) *
        eLpNormEssSup
          (fun x ↦ ∑ k : ChaosFreqBound d N, ∑ l : Fin d → ChaosDigit p,
            C_coeff k l * ∏ i : Fin d, genRademacher p ((k.1 i).1) x ^ (l i).1)
          (volume.restrict (Set.Ico (0 : ℝ) 1)) := by
  have hnz : NeZero p := ⟨by omega⟩
  rw [eLpNormEssSup_chaos_bound_eq hp N C_coeff,
    ← ENNReal.ofReal_mul (padicChaosSidonConst_pos hp d).le,
    ← Fintype.sum_prod_type' (fun k l ↦ ‖C_coeff k l‖ ^ (2 * (d : ℝ) / ((d : ℝ) + 1)))]
  exact ENNReal.ofReal_le_ofReal
    (chaos_vilenkin_norm_bound hp hd N (fun idx ↦ C_coeff idx.1 idx.2))

/-- Real-valued `.toReal` bounded-sum $\ell_{2d/(d+1)}$-Sidon inequality on `[0, 1)` for the full
$d$-th order $p$-adic Rademacher chaos system `A_d` (`\label{mainS}`). -/
theorem chaos_sidon_bound_toReal {p d : ℕ} (hp : 1 < p) (hd : 1 ≤ d) (N : ℕ)
    (C_coeff : ChaosFreqBound d N → (Fin d → ChaosDigit p) → ℂ) :
    ((∑ k : ChaosFreqBound d N, ∑ l : Fin d → ChaosDigit p,
        ‖C_coeff k l‖ ^ (2 * (d : ℝ) / ((d : ℝ) + 1))) ^
      (((d : ℝ) + 1) / (2 * (d : ℝ)))) ≤
      padicChaosSidonConst p d *
        (eLpNormEssSup
          (fun x ↦ ∑ k : ChaosFreqBound d N, ∑ l : Fin d → ChaosDigit p,
            C_coeff k l * ∏ i : Fin d, genRademacher p ((k.1 i).1) x ^ (l i).1)
          (volume.restrict (Set.Ico (0 : ℝ) 1))).toReal := by
  have hnz : NeZero p := ⟨by omega⟩
  rw [eLpNormEssSup_chaos_bound_eq hp N C_coeff, ENNReal.toReal_ofReal (norm_nonneg _),
    ← Fintype.sum_prod_type' (fun k l ↦ ‖C_coeff k l‖ ^ (2 * (d : ℝ) / ((d : ℝ) + 1)))]
  exact chaos_vilenkin_norm_bound hp hd N (fun idx ↦ C_coeff idx.1 idx.2)

/-- For `1 < p` and `1 ≤ d`, the $d$-th order $p$-adic generalized Rademacher chaos system
`chaosFunction p d` (`A_d`) is a `(2d / (d + 1), padicChaosSidonConst p d)`-Sidon system on
`([0, 1), volume)` (`\label{mainS}`). -/
theorem chaosFunction_isQSidonSystemWith {p d : ℕ} (hp : 1 < p) (hd : 1 ≤ d) :
    IsQSidonSystemWith (2 * (d : ℝ) / ((d : ℝ) + 1)) (padicChaosSidonConst p d)
      (chaosFunction p d) (volume.restrict (Set.Ico (0 : ℝ) 1)) := by
  classical
  rw [isQSidonSystemWith_def]
  intro s a
  let q : ℝ := 2 * (d : ℝ) / ((d : ℝ) + 1)
  have hq_pos : 0 < q := by dsimp [q]; positivity
  obtain ⟨N, s', hs'⟩ := exists_finset_chaosIndexBound s
  let C_coeff : ChaosFreqBound d N → (Fin d → ChaosDigit p) → ℂ :=
    fun k l ↦ if (k, l) ∈ s' then a (ChaosIndexBound.toChaosIndex (k, l)) else 0
  have hsum_lhs : (∑ k : ChaosFreqBound d N, ∑ l : Fin d → ChaosDigit p, ‖C_coeff k l‖ ^ q) =
      ∑ idx ∈ s, ‖a idx‖ ^ q := by
    rw [← Fintype.sum_prod_type' (fun k l ↦ ‖C_coeff k l‖ ^ q), ← hs', Finset.sum_map,
      ← Finset.sum_subset (Finset.subset_univ s')]
    · exact Finset.sum_congr rfl fun idx hidx ↦ by simp [C_coeff, hidx]
    · intro idx _ hidx; simp [C_coeff, hidx, Real.zero_rpow hq_pos.ne']
  have hsum_rhs : (fun x ↦ ∑ k : ChaosFreqBound d N, ∑ l : Fin d → ChaosDigit p,
        C_coeff k l * ∏ i : Fin d, genRademacher p ((k.1 i).1) x ^ (l i).1) =
      fun x ↦ ∑ idx ∈ s, a idx * chaosFunction p d idx x := by
    ext x
    rw [← Fintype.sum_prod_type' (fun k l ↦
        C_coeff k l * ∏ i : Fin d, genRademacher p ((k.1 i).1) x ^ (l i).1),
      ← hs', Finset.sum_map, ← Finset.sum_subset (Finset.subset_univ s')]
    · exact Finset.sum_congr rfl fun idx hidx ↦ by simp [C_coeff, hidx, chaosFunction_def]
    · intro idx _ hidx; simp [C_coeff, hidx]
  have hbd := chaos_sidon_bound hp hd N C_coeff
  rwa [show 1 / q = ((d : ℝ) + 1) / (2 * (d : ℝ)) by dsimp [q]; rw [one_div_div],
    ← hsum_lhs, ← hsum_rhs]

/-- For `1 < p` and `1 ≤ d`, the $d$-th order $p$-adic generalized Rademacher chaos system `A_d`
is an $\ell_{2d/(d+1)}$-Sidon system on `[0, 1)` (`\label{mainS}`). -/
theorem chaosFunction_isQSidonSystem {p d : ℕ} (hp : 1 < p) (hd : 1 ≤ d) :
    IsQSidonSystem (2 * (d : ℝ) / ((d : ℝ) + 1)) (chaosFunction p d)
      (volume.restrict (Set.Ico (0 : ℝ) 1)) :=
  (chaosFunction_isQSidonSystemWith hp hd).isQSidonSystem (padicChaosSidonConst_pos hp d)

/-- `VilenkinGroup p` counterpart of `chaosFunction_isQSidonSystemWith`. -/
theorem vilenkinChaosChar_isQSidonSystemWith {p d : ℕ} [NeZero p] (hp : 1 < p) (hd : 1 ≤ d) :
    IsQSidonSystemWith (2 * (d : ℝ) / ((d : ℝ) + 1)) (padicChaosSidonConst p d)
      (vilenkinChaosChar p d) (vilenkinHaar p) :=
  (isQSidonSystemWith_chaosFunction_iff_vilenkin hp).mp (chaosFunction_isQSidonSystemWith hp hd)

/-- `VilenkinGroup p` counterpart of `chaosFunction_isQSidonSystem`. -/
theorem vilenkinChaosChar_isQSidonSystem {p d : ℕ} [NeZero p] (hp : 1 < p) (hd : 1 ≤ d) :
    IsQSidonSystem (2 * (d : ℝ) / ((d : ℝ) + 1)) (vilenkinChaosChar p d) (vilenkinHaar p) :=
  (vilenkinChaosChar_isQSidonSystemWith hp hd).isQSidonSystem (padicChaosSidonConst_pos hp d)

end FullChaos

/-! ### 4. Extension to Unions of Chaos Levels up to Order `d` (Remark 1) -/

section UnionChaos

/-- For `1 < p` and `1 ≤ s ≤ d`, the Lemma 2 selector variation bound satisfies
`1 ≤ lemmaTwoVarBound p d s` (attained via evaluation of `lemmaTwoPoly p d s` at `p⁻ˢ`). -/
theorem one_le_lemmaTwoVarBound {p d s : ℕ} (hp : 1 < p) (hs1 : 1 ≤ s) (hsd : s ≤ d) :
    1 ≤ lemmaTwoVarBound p d s := by
  let j₀ : Fin (d + 1) := ⟨s, Nat.lt_succ_of_le hsd⟩
  have hnode : lemmaTwoNodeVal p d j₀ = ((p : ℂ)⁻¹) ^ s := by
    rw [lemmaTwoNodeVal_def]; simp [j₀, show s ≠ 0 by omega]
  have heval : (lemmaTwoPoly p d s).eval (((p : ℂ)⁻¹) ^ s) = 1 := by
    have h := lemmaTwoPoly_eval_at_node hp d s j₀
    simpa [hnode, j₀, show s ≠ 0 by omega] using h
  have hnorm_le : ‖((p : ℂ)⁻¹) ^ s‖ ≤ 1 := by
    rw [norm_pow, norm_inv, Complex.norm_natCast]
    exact pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by exact_mod_cast hp.le))
  calc (1 : ℝ)
      = ‖((lemmaTwoPoly p d s).eval (((p : ℂ)⁻¹) ^ s) : ℂ)‖ := by rw [heval, norm_one]
    _ = ‖∑ m ∈ Finset.range ((lemmaTwoPoly p d s).natDegree + 1),
          (lemmaTwoPoly p d s).coeff m * (((p : ℂ)⁻¹) ^ s) ^ m‖ := by
        rw [Polynomial.eval_eq_sum_range]
    _ ≤ ∑ m ∈ Finset.range ((lemmaTwoPoly p d s).natDegree + 1),
          ‖(lemmaTwoPoly p d s).coeff m * (((p : ℂ)⁻¹) ^ s) ^ m‖ := norm_sum_le _ _
    _ ≤ lemmaTwoVarBound p d s := by
        rw [lemmaTwoVarBound_def]
        refine Finset.sum_le_sum fun m _ ↦ ?_
        rw [norm_mul, norm_pow]
        exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hnorm_le)

/-- `lemmaTwoVarBound p d s` is strictly positive for `1 < p` and `1 ≤ s ≤ d`. -/
theorem lemmaTwoVarBound_pos {p d s : ℕ} (hp : 1 < p) (hs1 : 1 ≤ s) (hsd : s ≤ d) :
    0 < lemmaTwoVarBound p d s :=
  zero_lt_one.trans_le (one_le_lemmaTwoVarBound hp hs1 hsd)

/-- Convolving `vilenkinUnionChaosPoly p d S c` with `lemmaTwoMeasureFunctional hp d s`
(`s ∈ Finset.Icc 1 d`) projects onto the homogeneous `s`-chaos component. -/
theorem radonConvFun_vilenkinUnionChaosPoly_lemmaTwo {p d s : ℕ} [NeZero p] (hp : 1 < p)
    (hs : s ∈ Finset.Icc 1 d) (S : Finset (UnionChaosIndex p d)) (c : UnionChaosIndex p d → ℂ) :
    radonConvFun (vilenkinUnionChaosPoly p d S c) (lemmaTwoMeasureFunctional hp d s) =
      vilenkinChaosPoly p s
        (S.preimage (ChaosIndex.toUnion hs) (ChaosIndex.toUnion hs).injective.injOn)
        (fun idx ↦ c (ChaosIndex.toUnion hs idx)) := by
  classical
  have hs_mem := Finset.mem_Icc.mp hs
  ext g
  rw [radonConvFun_vilenkinUnionChaosPoly, vilenkinUnionChaosPoly_apply, vilenkinChaosPoly_apply]
  let S_s := S.preimage (ChaosIndex.toUnion hs) (ChaosIndex.toUnion hs).injective.injOn
  have hmap_sub : S_s.map (ChaosIndex.toUnion hs) ⊆ S := fun u hu ↦ by
    rcases Finset.mem_map.mp hu with ⟨idx, hidx, rfl⟩; exact Finset.mem_preimage.mp hidx
  rw [← Finset.sum_subset hmap_sub]
  · rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun idx _ ↦ ?_
    have hpaley : unionPaleyIndex p d (ChaosIndex.toUnion hs idx) ∈ paleyChaosIndices p s :=
      ⟨idx, rfl⟩
    rw [addFourierStieltjes_lemmaTwoMeasure hp hs_mem.1 hs_mem.1 hs_mem.2 hpaley]
    simp
  · rintro ⟨⟨r, hr⟩, idx⟩ hu hnot
    have hrs : r ≠ s := fun heq ↦ by
      subst heq; exact hnot (Finset.mem_map.mpr ⟨idx, Finset.mem_preimage.mpr hu, rfl⟩)
    have hr_mem := Finset.mem_Icc.mp hr
    have hpaley : unionPaleyIndex p d ⟨⟨r, hr⟩, idx⟩ ∈ paleyChaosIndices p r := ⟨idx, rfl⟩
    rw [addFourierStieltjes_lemmaTwoMeasure hp hs_mem.1 hr_mem.1 hr_mem.2 hpaley]
    simp [hrs]

/-- Repaired Lemma 2 uniform-norm projection bound on `VilenkinGroup p`: the uniform norm of the
`s`-chaos homogeneous component of any union chaos polynomial is bounded by
`lemmaTwoVarBound p d s` times the uniform norm of the full union chaos polynomial. -/
theorem norm_vilenkinChaosPoly_level_le {p d s : ℕ} [NeZero p] (hp : 1 < p)
    (hs : s ∈ Finset.Icc 1 d) (S : Finset (UnionChaosIndex p d)) (c : UnionChaosIndex p d → ℂ) :
    ‖vilenkinChaosPoly p s
        (S.preimage (ChaosIndex.toUnion hs) (ChaosIndex.toUnion hs).injective.injOn)
        (fun idx ↦ c (ChaosIndex.toUnion hs idx))‖ ≤
      lemmaTwoVarBound p d s * ‖vilenkinUnionChaosPoly p d S c‖ := by
  rw [← radonConvFun_vilenkinUnionChaosPoly_lemmaTwo hp hs S c]
  exact (norm_radonConvFun_le _ _).trans
    (mul_le_mul_of_nonneg_right (norm_lemmaTwoMeasureFunctional_le hp d s) (norm_nonneg _))

/-- Repaired Lemma 2 `L^∞([0, 1))` level-projection bound (replacing equation `\eqref{lemma2}` in
Remark 1): for `1 < p` and `s ∈ Finset.Icc 1 d`, the `L^∞([0, 1))` norm of the `s`-chaos slice
is bounded by `lemmaTwoVarBound p d s` times the `L^∞([0, 1))` norm of the union chaos sum. -/
theorem eLpNormEssSup_chaos_level_le {p d s : ℕ} (hp : 1 < p) (hs : s ∈ Finset.Icc 1 d)
    (t : (r : ↥(Finset.Icc 1 d)) → Finset (ChaosIndex p r.1))
    (c : (r : ↥(Finset.Icc 1 d)) → ChaosIndex p r.1 → ℂ) :
    eLpNormEssSup
        (fun x ↦ ∑ idx ∈ t ⟨s, hs⟩, c ⟨s, hs⟩ idx * chaosFunction p s idx x)
        (volume.restrict (Set.Ico (0 : ℝ) 1)) ≤
      ENNReal.ofReal (lemmaTwoVarBound p d s) *
        eLpNormEssSup
          (fun x ↦ ∑ r : ↥(Finset.Icc 1 d), ∑ idx ∈ t r, c r idx * chaosFunction p r.1 idx x)
          (volume.restrict (Set.Ico (0 : ℝ) 1)) := by
  have hnz : NeZero p := ⟨by omega⟩
  have hs_mem := Finset.mem_Icc.mp hs
  let S : Finset (UnionChaosIndex p d) := Finset.univ.sigma t
  let cU : UnionChaosIndex p d → ℂ := fun u ↦ c u.1 u.2
  have hpre : S.preimage (ChaosIndex.toUnion hs) (ChaosIndex.toUnion hs).injective.injOn =
      t ⟨s, hs⟩ := by ext idx; simp [S]
  rw [eLpNormEssSup_chaos_sum_eq_ofReal_norm hp s (t ⟨s, hs⟩) (c ⟨s, hs⟩),
    eLpNormEssSup_unionChaos_nested_sum_eq_ofReal_norm hp d t c,
    ← ENNReal.ofReal_mul (lemmaTwoVarBound_pos hp hs_mem.1 hs_mem.2).le]
  have hnorm := norm_vilenkinChaosPoly_level_le hp hs S cU
  rw [hpre] at hnorm
  exact ENNReal.ofReal_le_ofReal hnorm

/-- $\ell_{2d/(d+1)}$-Sidon constant for the union $\bigsqcup_{s=1}^d A_s$ of $p$-adic generalized
Rademacher chaos systems up to order `d` (Remark 1). -/
def unionChaosSidonConst (p d : ℕ) : ℝ :=
  (∑ s ∈ Finset.Icc 1 d,
    (padicChaosSidonConst p s * lemmaTwoVarBound p d s) ^
      (2 * (d : ℝ) / ((d : ℝ) + 1))) ^ (((d : ℝ) + 1) / (2 * (d : ℝ)))

theorem unionChaosSidonConst_def (p d : ℕ) :
    unionChaosSidonConst p d =
      (∑ s ∈ Finset.Icc 1 d,
        (padicChaosSidonConst p s * lemmaTwoVarBound p d s) ^
          (2 * (d : ℝ) / ((d : ℝ) + 1))) ^ (((d : ℝ) + 1) / (2 * (d : ℝ))) := rfl

/-- `unionChaosSidonConst p d` is strictly positive whenever `1 < p` and `1 ≤ d`. -/
theorem unionChaosSidonConst_pos {p d : ℕ} (hp : 1 < p) (hd : 1 ≤ d) :
    0 < unionChaosSidonConst p d := by
  rw [unionChaosSidonConst_def]
  have hne : (Finset.Icc 1 d).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hd⟩⟩
  refine Real.rpow_pos_of_pos (Finset.sum_pos (fun s hs ↦ ?_) hne) _
  have hs_mem := Finset.mem_Icc.mp hs
  exact Real.rpow_pos_of_pos
    (mul_pos (padicChaosSidonConst_pos hp s) (lemmaTwoVarBound_pos hp hs_mem.1 hs_mem.2)) _

private lemma unionChaos_vilenkin_norm_bound {p d : ℕ} [NeZero p] (hp : 1 < p) (hd : 1 ≤ d)
    (S : Finset (UnionChaosIndex p d)) (c : UnionChaosIndex p d → ℂ) :
    (∑ u ∈ S, ‖c u‖ ^ (2 * (d : ℝ) / ((d : ℝ) + 1))) ^ (((d : ℝ) + 1) / (2 * (d : ℝ))) ≤
      unionChaosSidonConst p d * ‖vilenkinUnionChaosPoly p d S c‖ := by
  classical
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  let qd : ℝ := 2 * (d : ℝ) / ((d : ℝ) + 1)
  have hqd_pos : 0 < qd := by dsimp [qd]; positivity
  let Q : C(VilenkinGroup p, ℂ) := vilenkinUnionChaosPoly p d S c
  have hslice_le : ∀ s : ↥(Finset.Icc 1 d),
      (∑ idx ∈ S.preimage (ChaosIndex.toUnion s.2) (ChaosIndex.toUnion s.2).injective.injOn,
          ‖c (ChaosIndex.toUnion s.2 idx)‖ ^ qd) ≤
        (padicChaosSidonConst p s.1 * lemmaTwoVarBound p d s.1) ^ qd * ‖Q‖ ^ qd := by
    intro ⟨s, hs⟩
    have hs_mem := Finset.mem_Icc.mp hs
    have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs_mem.1
    let qs : ℝ := 2 * (s : ℝ) / ((s : ℝ) + 1)
    have hqs_pos : 0 < qs := by dsimp [qs]; positivity
    have hqs_le_qd : qs ≤ qd := by
      dsimp only [qs, qd]; rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hsd_r : (s : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hs_mem.2
      nlinarith
    let Ss := S.preimage (ChaosIndex.toUnion hs) (ChaosIndex.toUnion hs).injective.injOn
    let cs : ChaosIndex p s → ℂ := fun idx ↦ c (ChaosIndex.toUnion hs idx)
    have hmono := rpow_sum_rpow_le_of_le Ss (fun idx _ ↦ norm_nonneg (cs idx)) hqs_pos hqs_le_qd
    have hsidon_s := vilenkinChaosChar_isQSidonSystemWith hp hs_mem.1 Ss cs
    rw [(eLpNormEssSup_chaos_sum_eq_vilenkin hp s Ss cs).2,
      ← ENNReal.ofReal_mul (padicChaosSidonConst_pos hp s).le,
      ENNReal.ofReal_le_ofReal_iff (mul_nonneg (padicChaosSidonConst_pos hp s).le
        (norm_nonneg _))] at hsidon_s
    have hcomb : (∑ idx ∈ Ss, ‖cs idx‖ ^ qd) ^ (1 / qd) ≤
        (padicChaosSidonConst p s * lemmaTwoVarBound p d s) * ‖Q‖ :=
      hmono.trans (hsidon_s.trans
        ((mul_le_mul_of_nonneg_left (norm_vilenkinChaosPoly_level_le hp hs S c)
          (padicChaosSidonConst_pos hp s).le).trans_eq (by ring)))
    have hpow := Real.rpow_le_rpow
      (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity) _) hcomb hqd_pos.le
    rwa [← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ by positivity),
      one_div_mul_cancel hqd_pos.ne', Real.rpow_one,
      Real.mul_rpow (mul_nonneg (padicChaosSidonConst_pos hp s).le
        (lemmaTwoVarBound_pos hp hs_mem.1 hs_mem.2).le) (norm_nonneg Q)] at hpow
  have hpart : (∑ u ∈ S, ‖c u‖ ^ qd) =
      ∑ s : ↥(Finset.Icc 1 d),
        ∑ idx ∈ S.preimage (ChaosIndex.toUnion s.2) (ChaosIndex.toUnion s.2).injective.injOn,
          ‖c (ChaosIndex.toUnion s.2 idx)‖ ^ qd := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := Sigma.fst)
      (f := fun u : UnionChaosIndex p d ↦ ‖c u‖ ^ qd)
      (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun ⟨s, hs⟩ _ ↦ ?_
    refine (Finset.sum_bij (fun idx _ ↦ ChaosIndex.toUnion hs idx)
      (fun idx hidx ↦ Finset.mem_filter.mpr ⟨Finset.mem_preimage.mp hidx, rfl⟩)
      (fun _ _ _ _ h ↦ (ChaosIndex.toUnion hs).injective h)
      (fun ⟨r, idx⟩ hu ↦ by
        obtain ⟨huS, hus⟩ := Finset.mem_filter.mp hu
        dsimp only at hus; subst hus
        exact ⟨idx, Finset.mem_preimage.mpr huS, rfl⟩)
      (fun _ _ ↦ rfl)).symm
  have hsum_all : (∑ u ∈ S, ‖c u‖ ^ qd) ≤
      (∑ s ∈ Finset.Icc 1 d,
        (padicChaosSidonConst p s * lemmaTwoVarBound p d s) ^ qd) * ‖Q‖ ^ qd := by
    rw [hpart, ← Finset.sum_coe_sort (Finset.Icc 1 d), Finset.sum_mul]
    exact Finset.sum_le_sum fun s _ ↦ hslice_le s
  have hpow_inv := Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ by positivity) hsum_all
    (by positivity : 0 ≤ ((d : ℝ) + 1) / (2 * (d : ℝ)))
  refine hpow_inv.trans_eq ?_
  have hqd_cancel : qd * (((d : ℝ) + 1) / (2 * (d : ℝ))) = 1 := by dsimp [qd]; field_simp
  have hsum_nn : 0 ≤ ∑ s ∈ Finset.Icc 1 d,
      (padicChaosSidonConst p s * lemmaTwoVarBound p d s) ^ qd :=
    Finset.sum_nonneg fun s hs ↦ Real.rpow_nonneg
      (mul_nonneg (padicChaosSidonConst_pos hp s).le
        (lemmaTwoVarBound_pos hp (Finset.mem_Icc.mp hs).1 (Finset.mem_Icc.mp hs).2).le) _
  rw [Real.mul_rpow hsum_nn (Real.rpow_nonneg (norm_nonneg Q) _),
    ← Real.rpow_mul (norm_nonneg Q), hqd_cancel, Real.rpow_one, unionChaosSidonConst_def]

/-- **Remark 1**: for `1 < p` and `1 ≤ d`, the union `unionChaosFunction p d` of $p$-adic
generalized Rademacher chaos systems of orders `1` through `d` is a
`(2d / (d + 1), unionChaosSidonConst p d)`-Sidon system on `([0, 1), volume)`. -/
theorem unionChaosFunction_isQSidonSystemWith {p d : ℕ} (hp : 1 < p) (hd : 1 ≤ d) :
    IsQSidonSystemWith (2 * (d : ℝ) / ((d : ℝ) + 1)) (unionChaosSidonConst p d)
      (unionChaosFunction p d) (volume.restrict (Set.Ico (0 : ℝ) 1)) := by
  have hnz : NeZero p := ⟨by omega⟩
  rw [isQSidonSystemWith_def]
  intro S c
  rw [eLpNormEssSup_unionChaos_sum_eq_ofReal_norm hp d S c,
    ← ENNReal.ofReal_mul (unionChaosSidonConst_pos hp hd).le,
    show 1 / (2 * (d : ℝ) / ((d : ℝ) + 1)) = ((d : ℝ) + 1) / (2 * (d : ℝ)) by rw [one_div_div]]
  exact ENNReal.ofReal_le_ofReal (unionChaos_vilenkin_norm_bound hp hd S c)

/-- **Remark 1**: for `1 < p` and `1 ≤ d`, `unionChaosFunction p d` is an $\ell_{2d/(d+1)}$-Sidon
system on `[0, 1)`. -/
theorem unionChaosFunction_isQSidonSystem {p d : ℕ} (hp : 1 < p) (hd : 1 ≤ d) :
    IsQSidonSystem (2 * (d : ℝ) / ((d : ℝ) + 1)) (unionChaosFunction p d)
      (volume.restrict (Set.Ico (0 : ℝ) 1)) :=
  (unionChaosFunction_isQSidonSystemWith hp hd).isQSidonSystem (unionChaosSidonConst_pos hp hd)

/-- `VilenkinGroup p` counterpart of `unionChaosFunction_isQSidonSystemWith`. -/
theorem vilenkinUnionChaosChar_isQSidonSystemWith {p d : ℕ} [NeZero p] (hp : 1 < p)
    (hd : 1 ≤ d) :
    IsQSidonSystemWith (2 * (d : ℝ) / ((d : ℝ) + 1)) (unionChaosSidonConst p d)
      (vilenkinUnionChaosChar p d) (vilenkinHaar p) :=
  (isQSidonSystemWith_unionChaos_iff_vilenkin hp).mp (unionChaosFunction_isQSidonSystemWith hp hd)

/-- `VilenkinGroup p` counterpart of `unionChaosFunction_isQSidonSystem`. -/
theorem vilenkinUnionChaosChar_isQSidonSystem {p d : ℕ} [NeZero p] (hp : 1 < p) (hd : 1 ≤ d) :
    IsQSidonSystem (2 * (d : ℝ) / ((d : ℝ) + 1)) (vilenkinUnionChaosChar p d) (vilenkinHaar p) :=
  (vilenkinUnionChaosChar_isQSidonSystemWith hp hd).isQSidonSystem (unionChaosSidonConst_pos hp hd)

private lemma eLpNormEssSup_unionChaos_bound_eq {p d : ℕ} [NeZero p] (hp : 1 < p) (N : ℕ)
    (C_coeff : (s : ↥(Finset.Icc 1 d)) → ChaosFreqBound s.1 N → (Fin s.1 → ChaosDigit p) → ℂ) :
    let t : (s : ↥(Finset.Icc 1 d)) → Finset (ChaosIndex p s.1) :=
      fun s ↦ Finset.univ.map (ChaosIndexBound.toChaosIndex (p := p) (d := s.1) (N := N))
    let c : (s : ↥(Finset.Icc 1 d)) → ChaosIndex p s.1 → ℂ := fun s ↦
      Function.extend (ChaosIndexBound.toChaosIndex (p := p) (d := s.1) (N := N))
        (fun idx : ChaosIndexBound p s.1 N ↦ C_coeff s idx.1 idx.2) 0
    eLpNormEssSup
        (fun x ↦ ∑ s : ↥(Finset.Icc 1 d), ∑ k : ChaosFreqBound s.1 N,
          ∑ l : Fin s.1 → ChaosDigit p,
            C_coeff s k l * ∏ i : Fin s.1, genRademacher p ((k.1 i).1) x ^ (l i).1)
        (volume.restrict (Set.Ico (0 : ℝ) 1)) =
      ENNReal.ofReal ‖vilenkinUnionChaosPoly p d (Finset.univ.sigma t) (fun u ↦ c u.1 u.2)‖ := by
  classical
  intro t c
  have hfn : (fun x ↦ ∑ s : ↥(Finset.Icc 1 d), ∑ k : ChaosFreqBound s.1 N,
        ∑ l : Fin s.1 → ChaosDigit p,
          C_coeff s k l * ∏ i : Fin s.1, genRademacher p ((k.1 i).1) x ^ (l i).1) =
      fun x ↦ ∑ s : ↥(Finset.Icc 1 d), ∑ idx ∈ t s, c s idx * chaosFunction p s.1 idx x := by
    ext x; refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finset.sum_map, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    simp [c, ChaosIndexBound.toChaosIndex.injective.extend_apply _ 0 (k, l), chaosFunction_def]
  rw [hfn, eLpNormEssSup_unionChaos_nested_sum_eq_ofReal_norm hp d t c]

/-- Explicit nested-sum $\ell_{2d/(d+1)}$-Sidon inequality (`ℝ≥0∞` form) on `[0, 1)` for bounded
unions of $s$-chaos polynomials over `1 ≤ s ≤ d` (Remark 1, lines 379–391). -/
theorem unionChaos_sidon_bound {p d : ℕ} (hp : 1 < p) (hd : 1 ≤ d) (N : ℕ)
    (C_coeff : (s : ↥(Finset.Icc 1 d)) → ChaosFreqBound s.1 N → (Fin s.1 → ChaosDigit p) → ℂ) :
    ENNReal.ofReal
        ((∑ s : ↥(Finset.Icc 1 d), ∑ k : ChaosFreqBound s.1 N, ∑ l : Fin s.1 → ChaosDigit p,
            ‖C_coeff s k l‖ ^ (2 * (d : ℝ) / ((d : ℝ) + 1))) ^
          (((d : ℝ) + 1) / (2 * (d : ℝ)))) ≤
      ENNReal.ofReal (unionChaosSidonConst p d) *
        eLpNormEssSup
          (fun x ↦ ∑ s : ↥(Finset.Icc 1 d), ∑ k : ChaosFreqBound s.1 N,
            ∑ l : Fin s.1 → ChaosDigit p,
              C_coeff s k l * ∏ i : Fin s.1, genRademacher p ((k.1 i).1) x ^ (l i).1)
          (volume.restrict (Set.Ico (0 : ℝ) 1)) := by
  classical
  have hnz : NeZero p := ⟨by omega⟩
  let t : (s : ↥(Finset.Icc 1 d)) → Finset (ChaosIndex p s.1) :=
    fun s ↦ Finset.univ.map (ChaosIndexBound.toChaosIndex (p := p) (d := s.1) (N := N))
  let c : (s : ↥(Finset.Icc 1 d)) → ChaosIndex p s.1 → ℂ := fun s ↦
    Function.extend (ChaosIndexBound.toChaosIndex (p := p) (d := s.1) (N := N))
      (fun idx : ChaosIndexBound p s.1 N ↦ C_coeff s idx.1 idx.2) 0
  have hsum_lhs : (∑ u ∈ Finset.univ.sigma t, ‖c u.1 u.2‖ ^ (2 * (d : ℝ) / ((d : ℝ) + 1))) =
      ∑ s : ↥(Finset.Icc 1 d), ∑ k : ChaosFreqBound s.1 N, ∑ l : Fin s.1 → ChaosDigit p,
        ‖C_coeff s k l‖ ^ (2 * (d : ℝ) / ((d : ℝ) + 1)) := by
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finset.sum_map, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    simp [c, ChaosIndexBound.toChaosIndex.injective.extend_apply _ 0 (k, l)]
  rw [eLpNormEssSup_unionChaos_bound_eq hp N C_coeff,
    ← ENNReal.ofReal_mul (unionChaosSidonConst_pos hp hd).le, ← hsum_lhs]
  exact ENNReal.ofReal_le_ofReal
    (unionChaos_vilenkin_norm_bound hp hd (Finset.univ.sigma t) (fun u ↦ c u.1 u.2))

/-- Real-valued `.toReal` nested-sum $\ell_{2d/(d+1)}$-Sidon inequality on `[0, 1)` for bounded
unions of $s$-chaos polynomials over `1 ≤ s ≤ d` (Remark 1, lines 379–391). -/
theorem unionChaos_sidon_bound_toReal {p d : ℕ} (hp : 1 < p) (hd : 1 ≤ d) (N : ℕ)
    (C_coeff : (s : ↥(Finset.Icc 1 d)) → ChaosFreqBound s.1 N → (Fin s.1 → ChaosDigit p) → ℂ) :
    ((∑ s : ↥(Finset.Icc 1 d), ∑ k : ChaosFreqBound s.1 N, ∑ l : Fin s.1 → ChaosDigit p,
        ‖C_coeff s k l‖ ^ (2 * (d : ℝ) / ((d : ℝ) + 1))) ^
      (((d : ℝ) + 1) / (2 * (d : ℝ)))) ≤
      unionChaosSidonConst p d *
        (eLpNormEssSup
          (fun x ↦ ∑ s : ↥(Finset.Icc 1 d), ∑ k : ChaosFreqBound s.1 N,
            ∑ l : Fin s.1 → ChaosDigit p,
              C_coeff s k l * ∏ i : Fin s.1, genRademacher p ((k.1 i).1) x ^ (l i).1)
          (volume.restrict (Set.Ico (0 : ℝ) 1))).toReal := by
  have hnz : NeZero p := ⟨by omega⟩
  have hbd := unionChaos_sidon_bound hp hd N C_coeff
  rw [eLpNormEssSup_unionChaos_bound_eq hp N C_coeff] at hbd ⊢
  rw [ENNReal.toReal_ofReal (norm_nonneg _),
    ← ENNReal.ofReal_le_ofReal_iff
      (mul_nonneg (unionChaosSidonConst_pos hp hd).le (norm_nonneg _)),
    ENNReal.ofReal_mul (unionChaosSidonConst_pos hp hd).le]
  exact hbd

end UnionChaos

/-! ### 5. Counterexample to Unscaled Level Projection (`\eqref{lemma2}`) and Witnesses -/

section CounterexampleAndWitnesses

private def mkChaosTwoOne (a : ℕ) : ChaosIndex 2 1 :=
  (⟨fun _ ↦ a, fun _ _ hab ↦ absurd hab (by omega)⟩, fun _ ↦ ⟨1, by decide⟩)

private def mkChaosTwoThree (a b c : ℕ) (hab : a < b) (hbc : b < c) : ChaosIndex 2 3 :=
  (⟨![a, b, c], fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all; omega⟩,
    fun _ ↦ ⟨1, by decide⟩)

private lemma paleyIndex_mkChaosTwoOne (a : ℕ) : paleyIndex 2 1 (mkChaosTwoOne a) = 2 ^ a := by
  rw [paleyIndex_def]; simp [mkChaosTwoOne]

private lemma paleyIndex_mkChaosTwoThree (a b c : ℕ) (hab : a < b) (hbc : b < c) :
    paleyIndex 2 3 (mkChaosTwoThree a b c hab hbc) = 2 ^ a + 2 ^ b + 2 ^ c := by
  rw [paleyIndex_def, Fin.sum_univ_three]; simp [mkChaosTwoThree, add_assoc]

private def zmodTwoSign (x : ZMod 2) : ℤ := if x = 0 then 1 else -1

private lemma neg_one_pow_zmod_two (x : ZMod 2) :
    (-1 : ℂ) ^ x.val = ((zmodTwoSign x : ℤ) : ℂ) := by
  have hlt : x.val < 2 := ZMod.val_lt x
  interval_cases hv : x.val
  · have hx0 : x = 0 := (ZMod.val_eq_zero x).mp hv
    subst hx0; simp [zmodTwoSign]
  · have hx0 : x ≠ 0 := fun h ↦ by rw [h, ZMod.val_zero] at hv; omega
    simp [zmodTwoSign, hx0]

private lemma zmodTwoSign_sq_and_bounds (x : ZMod 2) :
    zmodTwoSign x ^ 2 = 1 ∧ -1 ≤ zmodTwoSign x ∧ zmodTwoSign x ≤ 1 := by
  fin_cases x <;> decide

private lemma vilenkinCoordChar_two_eq (m : ℕ) (g : VilenkinGroup 2) :
    vilenkinCoordChar 2 m g = ((zmodTwoSign (g m) : ℤ) : ℂ) := by
  have hw2 : QMC.walshRoot 2 = -1 := by
    rw [QMC.walshRoot_def, show 2 * (Real.pi : ℂ) * Complex.I / ((2 : ℕ) : ℂ) =
      Real.pi * Complex.I by push_cast; ring, Complex.exp_pi_mul_I]
  rw [vilenkinCoordChar_eq_walshRoot_pow, hw2, neg_one_pow_zmod_two]

private lemma vilenkinChaosChar_mkChaosTwoOne (a : ℕ) (g : VilenkinGroup 2) :
    vilenkinChaosChar 2 1 (mkChaosTwoOne a) g = ((zmodTwoSign (g a) : ℤ) : ℂ) := by
  rw [vilenkinChaosChar_eq_prod (by decide : 1 < 2)]; simp [mkChaosTwoOne, vilenkinCoordChar_two_eq]

private lemma vilenkinChaosChar_mkChaosTwoThree (a b c : ℕ) (hab : a < b) (hbc : b < c)
    (g : VilenkinGroup 2) :
    vilenkinChaosChar 2 3 (mkChaosTwoThree a b c hab hbc) g =
      ((zmodTwoSign (g a) * zmodTwoSign (g b) * zmodTwoSign (g c) : ℤ) : ℂ) := by
  rw [vilenkinChaosChar_eq_prod (by decide : 1 < 2), Fin.prod_univ_three]
  simp only [mkChaosTwoThree, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons, pow_one, vilenkinCoordChar_two_eq]
  push_cast; ring

private lemma cubic_elem_symm_five {x₀ x₁ x₂ x₃ x₄ : ℝ}
    (h₀ : x₀ ^ 2 = 1) (h₁ : x₁ ^ 2 = 1) (h₂ : x₂ ^ 2 = 1) (h₃ : x₃ ^ 2 = 1) (h₄ : x₄ ^ 2 = 1) :
    let S := x₀ + x₁ + x₂ + x₃ + x₄
    let E₃ := x₀ * x₁ * x₂ + x₀ * x₁ * x₃ + x₀ * x₁ * x₄ + x₀ * x₂ * x₃ + x₀ * x₂ * x₄ +
      x₀ * x₃ * x₄ + x₁ * x₂ * x₃ + x₁ * x₂ * x₄ + x₁ * x₃ * x₄ + x₂ * x₃ * x₄
    S - (1 / 2 : ℝ) * E₃ = S * (25 - S ^ 2) / 12 := by
  intro S E₃
  have h6 : 6 * E₃ = S ^ 3 - 13 * S := by
    dsimp only [S, E₃]
    linear_combination
      -(3 * (x₀ + x₁ + x₂ + x₃ + x₄) - 2 * x₀) * h₀ -
        (3 * (x₀ + x₁ + x₂ + x₃ + x₄) - 2 * x₁) * h₁ -
        (3 * (x₀ + x₁ + x₂ + x₃ + x₄) - 2 * x₂) * h₂ -
        (3 * (x₀ + x₁ + x₂ + x₃ + x₄) - 2 * x₃) * h₃ -
        (3 * (x₀ + x₁ + x₂ + x₃ + x₄) - 2 * x₄) * h₄
  linarith

private lemma abs_cubic_poly_int_le_four {k : ℤ} (hlo : -5 ≤ k) (hhi : k ≤ 5) :
    |(k : ℝ) * (25 - (k : ℝ) ^ 2) / 12| ≤ 4 := by
  interval_cases k <;> norm_num

private def counterexampleListOne : List (ChaosIndex 2 1) :=
  [mkChaosTwoOne 0, mkChaosTwoOne 1, mkChaosTwoOne 2, mkChaosTwoOne 3, mkChaosTwoOne 4]

private def counterexampleListThree : List (ChaosIndex 2 3) :=
  [mkChaosTwoThree 0 1 2 (by decide) (by decide), mkChaosTwoThree 0 1 3 (by decide) (by decide),
    mkChaosTwoThree 0 1 4 (by decide) (by decide), mkChaosTwoThree 0 2 3 (by decide) (by decide),
    mkChaosTwoThree 0 2 4 (by decide) (by decide), mkChaosTwoThree 0 3 4 (by decide) (by decide),
    mkChaosTwoThree 1 2 3 (by decide) (by decide), mkChaosTwoThree 1 2 4 (by decide) (by decide),
    mkChaosTwoThree 1 3 4 (by decide) (by decide), mkChaosTwoThree 2 3 4 (by decide) (by decide)]

private def counterexampleSliceFinset : (n : ℕ) → Finset (ChaosIndex 2 n)
  | 1 => counterexampleListOne.toFinset
  | 3 => counterexampleListThree.toFinset
  | _ => ∅

/-- Explicit `p = 2, d = 3, s = 1` counterexample to the unscaled projection inequality
`\eqref{lemma2}` (`‖Q^{(s)}‖_∞ ≤ ‖Q‖_∞`) in the proof of Remark 1: for
`Q(x) = ∑_{k=0}^4 R_k(x) - (1 / 2) ∑_{0 ≤ k_1 < k_2 < k_3 ≤ 4} R_{k_1}(x) R_{k_2}(x) R_{k_3}(x)`
on `[0, 1)`, the `s = 1` homogeneous component `Q^{(1)}` has `L^∞([0, 1))` norm `5`, whereas `Q`
has `L^∞([0, 1))` norm `4`. -/
theorem remarkOne_eq_lemma2_counterexample :
    ∃ (t : (r : ↥(Finset.Icc 1 3)) → Finset (ChaosIndex 2 r.1))
      (c : (r : ↥(Finset.Icc 1 3)) → ChaosIndex 2 r.1 → ℂ),
      let hs1 : 1 ∈ Finset.Icc 1 3 := by decide
      let Q₁ : ℝ → ℂ := fun x ↦ ∑ idx ∈ t ⟨1, hs1⟩, c ⟨1, hs1⟩ idx * chaosFunction 2 1 idx x
      let Q : ℝ → ℂ := fun x ↦
        ∑ r : ↥(Finset.Icc 1 3), ∑ idx ∈ t r, c r idx * chaosFunction 2 r.1 idx x
      eLpNormEssSup Q₁ (volume.restrict (Set.Ico (0 : ℝ) 1)) = 5 ∧
        eLpNormEssSup Q (volume.restrict (Set.Ico (0 : ℝ) 1)) = 4 ∧
        ¬ (eLpNormEssSup Q₁ (volume.restrict (Set.Ico (0 : ℝ) 1)) ≤
            eLpNormEssSup Q (volume.restrict (Set.Ico (0 : ℝ) 1))) ∧
        ¬ ((eLpNormEssSup Q₁ (volume.restrict (Set.Ico (0 : ℝ) 1))).toReal ≤
            (eLpNormEssSup Q (volume.restrict (Set.Ico (0 : ℝ) 1))).toReal) := by
  classical
  let t : (r : ↥(Finset.Icc 1 3)) → Finset (ChaosIndex 2 r.1) :=
    fun r ↦ counterexampleSliceFinset r.1
  let c : (r : ↥(Finset.Icc 1 3)) → ChaosIndex 2 r.1 → ℂ :=
    fun r _ ↦ if r.1 = 1 then 1 else -(1 / 2 : ℂ)
  refine ⟨t, c, ?_⟩
  let hs1 : 1 ∈ Finset.Icc 1 3 := by decide
  let hs2 : 2 ∈ Finset.Icc 1 3 := by decide
  let hs3 : 3 ∈ Finset.Icc 1 3 := by decide
  have hnodup1 : counterexampleListOne.Nodup := by
    have hmap : List.map (paleyIndex 2 1) counterexampleListOne = [1, 2, 4, 8, 16] := by
      simp [counterexampleListOne, paleyIndex_mkChaosTwoOne]
    exact List.Nodup.of_map (paleyIndex 2 1) (hmap ▸ by decide)
  have hnodup3 : counterexampleListThree.Nodup := by
    have hmap : List.map (paleyIndex 2 3) counterexampleListThree =
        [7, 11, 19, 13, 21, 25, 14, 22, 26, 28] := by
      simp [counterexampleListThree, paleyIndex_mkChaosTwoThree]
    exact List.Nodup.of_map (paleyIndex 2 3) (hmap ▸ by decide)
  let P₁ : C(VilenkinGroup 2, ℂ) := vilenkinChaosPoly 2 1 (t ⟨1, hs1⟩) (c ⟨1, hs1⟩)
  let P : C(VilenkinGroup 2, ℂ) :=
    vilenkinUnionChaosPoly 2 3 (Finset.univ.sigma t) (fun u ↦ c u.1 u.2)
  have hsign_sum_bd : ∀ g : VilenkinGroup 2,
      -5 ≤ zmodTwoSign (g 0) + zmodTwoSign (g 1) + zmodTwoSign (g 2) +
          zmodTwoSign (g 3) + zmodTwoSign (g 4) ∧
        zmodTwoSign (g 0) + zmodTwoSign (g 1) + zmodTwoSign (g 2) +
          zmodTwoSign (g 3) + zmodTwoSign (g 4) ≤ 5 := fun g ↦ by
    have b0 := (zmodTwoSign_sq_and_bounds (g 0)).2
    have b1 := (zmodTwoSign_sq_and_bounds (g 1)).2
    have b2 := (zmodTwoSign_sq_and_bounds (g 2)).2
    have b3 := (zmodTwoSign_sq_and_bounds (g 3)).2
    have b4 := (zmodTwoSign_sq_and_bounds (g 4)).2
    omega
  have hP1_eval : ∀ g : VilenkinGroup 2,
      P₁ g = (((zmodTwoSign (g 0) + zmodTwoSign (g 1) + zmodTwoSign (g 2) +
        zmodTwoSign (g 3) + zmodTwoSign (g 4) : ℤ) : ℝ) : ℂ) := fun g ↦ by
    change vilenkinChaosPoly 2 1 (counterexampleSliceFinset 1) (c ⟨1, hs1⟩) g = _
    rw [vilenkinChaosPoly_apply]
    simp only [counterexampleSliceFinset, c, ↓reduceIte, one_mul]
    rw [List.sum_toFinset _ hnodup1]
    simp only [counterexampleListOne, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      vilenkinChaosChar_mkChaosTwoOne]
    push_cast; ring
  have hP1_norm : ‖P₁‖ = 5 := by
    refine le_antisymm ((ContinuousMap.norm_le P₁ (by norm_num)).mpr fun g ↦ ?_) ?_
    · rw [hP1_eval g, Complex.norm_real, Real.norm_eq_abs]
      exact abs_le.mpr ⟨by exact_mod_cast (hsign_sum_bd g).1, by exact_mod_cast (hsign_sum_bd g).2⟩
    · calc (5 : ℝ) = ‖P₁ 0‖ := by rw [hP1_eval 0]; simp [zmodTwoSign]
        _ ≤ ‖P₁‖ := P₁.norm_coe_le_norm 0
  have hIcc_univ : (Finset.univ : Finset ↥(Finset.Icc 1 3)) =
      {⟨1, hs1⟩, ⟨2, hs2⟩, ⟨3, hs3⟩} := by decide
  have hP_eval : ∀ g : VilenkinGroup 2,
      let k : ℤ := zmodTwoSign (g 0) + zmodTwoSign (g 1) + zmodTwoSign (g 2) +
        zmodTwoSign (g 3) + zmodTwoSign (g 4)
      P g = (((k : ℝ) * (25 - (k : ℝ) ^ 2) / 12 : ℝ) : ℂ) := fun g ↦ by
    intro k; dsimp only [P]
    rw [vilenkinUnionChaosPoly_apply, Finset.sum_sigma, hIcc_univ]
    have h12 : (⟨1, hs1⟩ : ↥(Finset.Icc 1 3)) ≠ ⟨2, hs2⟩ := by decide
    have h13 : (⟨1, hs1⟩ : ↥(Finset.Icc 1 3)) ≠ ⟨3, hs3⟩ := by decide
    have h23 : (⟨2, hs2⟩ : ↥(Finset.Icc 1 3)) ≠ ⟨3, hs3⟩ := by decide
    rw [Finset.sum_insert (by simp [h12, h13]), Finset.sum_insert (by simp [h23]),
      Finset.sum_singleton]
    change (∑ x ∈ counterexampleSliceFinset 1, c ⟨1, hs1⟩ x *
          vilenkinUnionChaosChar 2 3 ⟨⟨1, hs1⟩, x⟩ g) +
        ((∑ x ∈ counterexampleSliceFinset 2, c ⟨2, hs2⟩ x *
          vilenkinUnionChaosChar 2 3 ⟨⟨2, hs2⟩, x⟩ g) +
        ∑ x ∈ counterexampleSliceFinset 3, c ⟨3, hs3⟩ x *
          vilenkinUnionChaosChar 2 3 ⟨⟨3, hs3⟩, x⟩ g) = _
    simp only [counterexampleSliceFinset, Finset.sum_empty, zero_add, c, ↓reduceIte,
      show ¬ (3 : ℕ) = 1 by decide, one_mul, vilenkinUnionChaosChar_mk]
    rw [List.sum_toFinset _ hnodup1, List.sum_toFinset _ hnodup3]
    simp only [counterexampleListOne, counterexampleListThree, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, vilenkinChaosChar_mkChaosTwoOne,
      vilenkinChaosChar_mkChaosTwoThree]
    have hx : ∀ m : ℕ, ((zmodTwoSign (g m) : ℝ)) ^ 2 = 1 :=
      fun m ↦ by exact_mod_cast (zmodTwoSign_sq_and_bounds (g m)).1
    have hcub := cubic_elem_symm_five (hx 0) (hx 1) (hx 2) (hx 3) (hx 4)
    have hk_eq : (k : ℝ) = (zmodTwoSign (g 0) : ℝ) + (zmodTwoSign (g 1) : ℝ) +
        (zmodTwoSign (g 2) : ℝ) + (zmodTwoSign (g 3) : ℝ) + (zmodTwoSign (g 4) : ℝ) := by
      dsimp [k]; push_cast; rfl
    rw [hk_eq, ← hcub]; push_cast; ring
  have hP_norm : ‖P‖ = 4 := by
    refine le_antisymm ((ContinuousMap.norm_le P (by norm_num)).mpr fun g ↦ ?_) ?_
    · rw [hP_eval g, Complex.norm_real, Real.norm_eq_abs]
      exact abs_cubic_poly_int_le_four (hsign_sum_bd g).1 (hsign_sum_bd g).2
    · let g₁ : VilenkinGroup 2 := fun m ↦ if m = 0 then 1 else 0
      calc (4 : ℝ) = ‖P g₁‖ := by
            rw [hP_eval g₁]
            have hz0 : zmodTwoSign (g₁ 0) = -1 := by decide
            have hz1 : zmodTwoSign (g₁ 1) = 1 := by decide
            have hz2 : zmodTwoSign (g₁ 2) = 1 := by decide
            have hz3 : zmodTwoSign (g₁ 3) = 1 := by decide
            have hz4 : zmodTwoSign (g₁ 4) = 1 := by decide
            rw [hz0, hz1, hz2, hz3, hz4]; norm_num
        _ ≤ ‖P‖ := P.norm_coe_le_norm g₁
  have hess1 : eLpNormEssSup
      (fun x ↦ ∑ idx ∈ t ⟨1, hs1⟩, c ⟨1, hs1⟩ idx * chaosFunction 2 1 idx x)
      (volume.restrict (Set.Ico (0 : ℝ) 1)) = 5 := by
    rw [eLpNormEssSup_chaos_sum_eq_ofReal_norm (by decide : 1 < 2) 1, hP1_norm]; norm_num
  have hess : eLpNormEssSup
      (fun x ↦ ∑ r : ↥(Finset.Icc 1 3), ∑ idx ∈ t r, c r idx * chaosFunction 2 r.1 idx x)
      (volume.restrict (Set.Ico (0 : ℝ) 1)) = 4 := by
    rw [eLpNormEssSup_unionChaos_nested_sum_eq_ofReal_norm (by decide : 1 < 2) 3 t c, hP_norm]
    norm_num
  dsimp only; rw [hess1, hess]
  exact ⟨rfl, rfl, by norm_num, by norm_num⟩

/-- Universal negation of the unscaled level-projection inequality `\eqref{lemma2}`: it is not true
that `‖Q^{(s)}‖_{L^∞([0, 1))} ≤ ‖Q‖_{L^∞([0, 1))}` holds for all `1 < p`, `1 ≤ s ≤ d`, and union
chaos polynomials `Q`. -/
theorem not_forall_unionChaos_level_norm_le :
    ¬ ∀ (p d s : ℕ), 1 < p → (hs : s ∈ Finset.Icc 1 d) →
      ∀ (t : (r : ↥(Finset.Icc 1 d)) → Finset (ChaosIndex p r.1))
        (c : (r : ↥(Finset.Icc 1 d)) → ChaosIndex p r.1 → ℂ),
        eLpNormEssSup
            (fun x ↦ ∑ idx ∈ t ⟨s, hs⟩, c ⟨s, hs⟩ idx * chaosFunction p s idx x)
            (volume.restrict (Set.Ico (0 : ℝ) 1)) ≤
          eLpNormEssSup
            (fun x ↦ ∑ r : ↥(Finset.Icc 1 d), ∑ idx ∈ t r, c r idx * chaosFunction p r.1 idx x)
            (volume.restrict (Set.Ico (0 : ℝ) 1)) := by
  intro hall
  obtain ⟨t, c, _, _, hnot, _⟩ := remarkOne_eq_lemma2_counterexample
  exact hnot (hall 2 3 1 (by decide) (by decide) t c)

/-- Concrete joint non-vacuity witness at `p = 3, d = 2` (`q = 4 / 3`) instantiating the
single-sequence chaos Sidon theorem, the full `3`-adic `2`-chaos Sidon theorem, the union-chaos
Sidon theorem, and explicit nontrivial `L^∞([0, 1))` evaluation on a two-term `3`-adic `2`-chaos
polynomial. -/
theorem mainResults_witness_three_two :
    let j : ℕ → ℕ := fun k ↦ if k % 2 = 0 then 1 else 2
    let idx₁ : ChaosIndex 3 2 := paleyWitnessIdxThreeTwo
    let idx₂ : ChaosIndex 3 2 :=
      (⟨![0, 2], fun i k hik ↦ by fin_cases i <;> fin_cases k <;> simp_all⟩,
        fun _ ↦ ⟨1, by decide⟩)
    0 < singleJChaosSidonConst 2 ∧
      0 < padicChaosSidonConst 3 2 ∧
      0 < unionChaosSidonConst 3 2 ∧
      IsQSidonSystemWith (4 / 3 : ℝ) (singleJChaosSidonConst 2) (singleJChaosFunction 3 2 j)
        (volume.restrict (Set.Ico (0 : ℝ) 1)) ∧
      IsQSidonSystemWith (4 / 3 : ℝ) (padicChaosSidonConst 3 2) (chaosFunction 3 2)
        (volume.restrict (Set.Ico (0 : ℝ) 1)) ∧
      IsQSidonSystemWith (4 / 3 : ℝ) (unionChaosSidonConst 3 2) (unionChaosFunction 3 2)
        (volume.restrict (Set.Ico (0 : ℝ) 1)) ∧
      idx₁ ≠ idx₂ ∧
      eLpNormEssSup (fun x ↦ chaosFunction 3 2 idx₁ x + chaosFunction 3 2 idx₂ x)
          (volume.restrict (Set.Ico (0 : ℝ) 1)) = 2 ∧
      (2 : ℝ) ^ (3 / 4 : ℝ) ≤ padicChaosSidonConst 3 2 * 2 := by
  classical
  intro j idx₁ idx₂
  have hp : 1 < (3 : ℕ) := by decide
  have hd : 1 ≤ (2 : ℕ) := by decide
  have hj : ∀ k, j k ∈ Finset.Ico 1 3 := fun k ↦ by dsimp [j]; split_ifs <;> decide
  have hq : (2 * ((2 : ℕ) : ℝ) / (((2 : ℕ) : ℝ) + 1)) = (4 / 3 : ℝ) := by norm_num
  have h1 := hq ▸ singleJChaosFunction_isQSidonSystemWith hp hd hj
  have h2 := hq ▸ chaosFunction_isQSidonSystemWith hp hd
  have h3 := hq ▸ unionChaosFunction_isQSidonSystemWith hp hd
  have hne : idx₁ ≠ idx₂ := by
    intro heq
    have hp1 : paleyIndex 3 2 idx₁ = 7 := paleyChaosIndices_witness_three_two.1
    have hp2 : paleyIndex 3 2 idx₂ = 10 := by rw [paleyIndex_def, Fin.sum_univ_two]; decide
    rw [heq, hp2] at hp1; omega
  let P : C(VilenkinGroup 3, ℂ) := vilenkinChaosPoly 3 2 {idx₁, idx₂} (fun _ ↦ 1)
  have hchar0 : ∀ idx : ChaosIndex 3 2, vilenkinChaosChar 3 2 idx 0 = 1 := fun idx ↦ by
    rw [vilenkinChaosChar_eq_prod hp]
    exact Finset.prod_eq_one fun i _ ↦ by rw [vilenkinCoordChar_zero, one_pow]
  have hP_norm : ‖P‖ = 2 := by
    refine le_antisymm ((ContinuousMap.norm_le P (by norm_num)).mpr fun g ↦ ?_) ?_
    · rw [vilenkinChaosPoly_apply, Finset.sum_pair hne, one_mul, one_mul]
      exact (norm_add_le _ _).trans_eq
        (by rw [norm_vilenkinChaosChar, norm_vilenkinChaosChar]; norm_num)
    · calc (2 : ℝ)
          = ‖P 0‖ := by
            rw [vilenkinChaosPoly_apply, Finset.sum_pair hne, one_mul, one_mul, hchar0, hchar0]
            norm_num
        _ ≤ ‖P‖ := P.norm_coe_le_norm 0
  have hfn : (fun x ↦ chaosFunction 3 2 idx₁ x + chaosFunction 3 2 idx₂ x) =
      fun x ↦ ∑ idx ∈ ({idx₁, idx₂} : Finset (ChaosIndex 3 2)),
        (1 : ℂ) * chaosFunction 3 2 idx x := by
    ext x; rw [Finset.sum_pair hne, one_mul, one_mul]
  have hess : eLpNormEssSup (fun x ↦ chaosFunction 3 2 idx₁ x + chaosFunction 3 2 idx₂ x)
      (volume.restrict (Set.Ico (0 : ℝ) 1)) = 2 := by
    rw [hfn, eLpNormEssSup_chaos_sum_eq_ofReal_norm hp 2, hP_norm]; norm_num
  have hbound := h2 {idx₁, idx₂} (fun _ ↦ 1)
  rw [Finset.sum_pair hne, ← hfn, hess] at hbound
  have hreal_bd : (2 : ℝ) ^ (3 / 4 : ℝ) ≤ padicChaosSidonConst 3 2 * 2 := by
    simpa only [norm_one, Real.one_rpow, one_add_one_eq_two,
      show (1 : ℝ) / (4 / 3 : ℝ) = 3 / 4 by norm_num, ← ENNReal.ofReal_ofNat,
      ← ENNReal.ofReal_mul (padicChaosSidonConst_pos hp 2).le,
      ENNReal.ofReal_le_ofReal_iff
        (mul_nonneg (padicChaosSidonConst_pos hp 2).le zero_le_two)] using hbound
  exact ⟨singleJChaosSidonConst_pos 2, padicChaosSidonConst_pos hp 2,
    unionChaosSidonConst_pos hp hd, h1, h2, h3, hne, hess, hreal_bd⟩

end CounterexampleAndWitnesses

end Papers.arxiv_2604_27181
