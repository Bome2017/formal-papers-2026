module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peng Zhang, Jian Dang, Zaichen Zhang,
   "Code-Domain Grouped Index Modulation for Spectrally Efficient Spread-Spectrum
   Communications", arXiv:2608.24642 (v1), https://arxiv.org/abs/2608.24642. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.GaussianTail.CraigFormula
public import Mathlib.InformationTheory.Hamming
public import Papers.arxiv_2608_24642.GreedyDetector
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Transforms
public import TauCeti.Probability.Distributions.Nakagami.Basic

import PaperLib.Probability.Distributions.MonotonePushforward
import TauCeti.Probability.Distributions.Gamma.Sum

/-!
# CGIM Full-Pair PEP Analysis and BER Union Bound

Formalization of Section IV (Full-Pair Pairwise Error Probability Analysis) and the Section VI
equal-rate benchmark configurations of Code-Domain Grouped Index Modulation (CGIM) from
`CGIM.tex` (`arXiv:2608.24642v1`) under standard Lean axioms:

* Representative real branch states `v = (p, a)`, normalized amplitudes `α = a / √G`, noiseless
  branch responses `h α e_pᵀ`, and pairwise squared Euclidean distance `d_{v, v'}^2` with
  Frobenius identity `‖R̄(v) - R̄(v')‖_F^2 = Ω d_{v, v'}^2` (`frobenius_norm_sq_branch_diff`).
* Pairwise error event `ℰ_{v → v'}` and exact conditional PEP formula
  `P(v → v' | Ω) = Q(√(Ω d_{v, v'}^2 / (2 N₀)))` (`conditional_pep_eq_gaussianQ`).
* Unconditional PEP via Craig's MGF integral representation (`unconditionalPEP_eq_craig`).
* Maximal-ratio-combining gain laws, MGFs (`mgf_mrcChannelGain_rayleigh`,
  `mgf_mrcChannelGain_nakagami`, `mgf_nakagami_one_eq_rayleigh`, `mgf_mrcChannelGain_awgn`), and
  diversity-order upper bounds (`unconditionalPEP_rayleigh_le`, `unconditionalPEP_nakagami_le`).
* Chiani's two-exponential `Q`-function approximation and exact MGF expectation identity
  (`twoExpPEPApprox_eq_mgf`) with closed forms for Rayleigh, Nakagami-$m$, and AWGN channels.
* Bit-weighted full-pair BER union bound (`branchBER_le_unionBound`,
  `branchBER_le_fading_unionBound`, lifted to full multi-group CGIM blocks in `BlockBER.lean`)
  and Section VI benchmark instantiations `(G, P, M) ∈ {(1, 8, 1024), (2, 4, 16), (4, 2, 4)}`
  with `L = 8`, `B = 16`, `N_r ∈ {1, 3, 5}`, and `m = 2`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Matrix Matrix.Norms.Frobenius ComplexOrder NNReal ENNReal

namespace Papers.arxiv_2608_24642

/-! ### Branch States and Squared Euclidean Distance -/

/-- Representative real branch state `v = (p, a)` pairing a local spreading-code index `p : Fin P`
with a real PAM amplitude `a : ℝ`. -/
@[ext]
structure BranchState (P : ℕ) where
  /-- Local spreading-code index within the group codebook. -/
  code : Fin P
  /-- Real PAM symbol amplitude on the branch. -/
  amp : ℝ
  deriving DecidableEq

/-- Group-normalized PAM branch amplitude `α = a / √G`. -/
def normBranchAmp (G : ℕ) {P : ℕ} (v : BranchState P) : ℝ := v.amp / Real.sqrt G

/-- Definitional formula for `normBranchAmp`. -/
theorem normBranchAmp_def (G : ℕ) {P : ℕ} (v : BranchState P) :
    normBranchAmp G v = v.amp / Real.sqrt G := by rfl

/-- Evaluation lemma for `normBranchAmp`. -/
@[simp]
theorem normBranchAmp_apply (G : ℕ) {P : ℕ} (v : BranchState P) :
    normBranchAmp G v = v.amp / Real.sqrt G := by rfl

/-- Noiseless received branch response `h α e_pᵀ ∈ ℂ^{N_r × P}` for branch state `v = (p, a)`. -/
def noiselessBranchResponse (G : ℕ) {Nr P : ℕ} (h : Fin Nr → ℂ)
    (v : BranchState P) : Matrix (Fin Nr) (Fin P) ℂ :=
  Matrix.of fun r p ↦ h r * ((normBranchAmp G v : ℝ) : ℂ) * if p = v.code then 1 else 0

/-- Definitional formula for `noiselessBranchResponse`. -/
theorem noiselessBranchResponse_def (G : ℕ) {Nr P : ℕ} (h : Fin Nr → ℂ)
    (v : BranchState P) :
    noiselessBranchResponse G h v =
      Matrix.of fun r p ↦ h r * ((normBranchAmp G v : ℝ) : ℂ) * if p = v.code then 1 else 0 :=
  by rfl

/-- Entrywise evaluation of `noiselessBranchResponse`. -/
@[simp]
theorem noiselessBranchResponse_apply (G : ℕ) {Nr P : ℕ} (h : Fin Nr → ℂ)
    (v : BranchState P) (r : Fin Nr) (p : Fin P) :
    noiselessBranchResponse G h v r p =
      h r * ((normBranchAmp G v : ℝ) : ℂ) * if p = v.code then 1 else 0 := by rfl

/-- Pairwise squared Euclidean distance `d_{v, v'}^2` between two branch states. -/
def branchSquaredDistance (G : ℕ) {P : ℕ} (v v' : BranchState P) : ℝ :=
  if v.code = v'.code then
    (normBranchAmp G v - normBranchAmp G v') ^ 2
  else
    normBranchAmp G v ^ 2 + normBranchAmp G v' ^ 2

/-- Definitional formula for `branchSquaredDistance`. -/
theorem branchSquaredDistance_def (G : ℕ) {P : ℕ} (v v' : BranchState P) :
    branchSquaredDistance G v v' =
      if v.code = v'.code then
        (normBranchAmp G v - normBranchAmp G v') ^ 2
      else
        normBranchAmp G v ^ 2 + normBranchAmp G v' ^ 2 := by rfl

/-- Evaluation of `branchSquaredDistance` when the two branch states share the same code index. -/
theorem branchSquaredDistance_of_eq (G : ℕ) {P : ℕ} {v v' : BranchState P}
    (hcode : v.code = v'.code) :
    branchSquaredDistance G v v' = (normBranchAmp G v - normBranchAmp G v') ^ 2 := by
  simp [branchSquaredDistance_def, hcode]

/-- Evaluation of `branchSquaredDistance` when the two branch states use distinct code indices. -/
theorem branchSquaredDistance_of_ne (G : ℕ) {P : ℕ} {v v' : BranchState P}
    (hcode : v.code ≠ v'.code) :
    branchSquaredDistance G v v' = normBranchAmp G v ^ 2 + normBranchAmp G v' ^ 2 := by
  simp [branchSquaredDistance_def, hcode]

/-- Nonnegativity of `branchSquaredDistance`. -/
theorem branchSquaredDistance_nonneg (G : ℕ) {P : ℕ} (v v' : BranchState P) :
    0 ≤ branchSquaredDistance G v v' := by
  rw [branchSquaredDistance_def]; split_ifs <;> positivity

/-- Symmetry of `branchSquaredDistance`. -/
theorem branchSquaredDistance_symm (G : ℕ) {P : ℕ} (v v' : BranchState P) :
    branchSquaredDistance G v v' = branchSquaredDistance G v' v := by
  by_cases h : v.code = v'.code
  · rw [branchSquaredDistance_of_eq G h, branchSquaredDistance_of_eq G h.symm]; ring
  · rw [branchSquaredDistance_of_ne G h, branchSquaredDistance_of_ne G (Ne.symm h)]; ring

/-- Self-distance of a branch state vanishes. -/
@[simp]
theorem branchSquaredDistance_self (G : ℕ) {P : ℕ} (v : BranchState P) :
    branchSquaredDistance G v v = 0 := by simp [branchSquaredDistance_def G v v]

/-- Distinct branch states with nonzero PAM amplitudes have strictly positive squared distance
for any `G > 0`. -/
theorem branchSquaredDistance_pos_of_ne {G P : ℕ} (hG : 0 < G) {v v' : BranchState P}
    (hne : v ≠ v') (hv : v.amp ≠ 0) : 0 < branchSquaredDistance G v v' := by
  have hsqrt : Real.sqrt G ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hG)).ne'
  by_cases hcode : v.code = v'.code
  · rw [branchSquaredDistance_of_eq G hcode]
    have hamp : v.amp ≠ v'.amp := fun ha ↦ hne (BranchState.ext hcode ha)
    have hdiff : normBranchAmp G v - normBranchAmp G v' ≠ 0 := by
      simp only [normBranchAmp_apply, ne_eq, sub_eq_zero, div_eq_div_iff hsqrt hsqrt]
      exact fun h ↦ hamp (mul_right_cancel₀ hsqrt h)
    exact sq_pos_of_ne_zero hdiff
  · rw [branchSquaredDistance_of_ne G hcode]
    have ha : normBranchAmp G v ≠ 0 := div_ne_zero hv hsqrt
    positivity

private theorem sum_normSq_branch_row (G : ℕ) {P : ℕ} (v v' : BranchState P) :
    (∑ p : Fin P,
      Complex.normSq
        (((normBranchAmp G v : ℝ) : ℂ) * (if p = v.code then 1 else 0) -
          ((normBranchAmp G v' : ℝ) : ℂ) * (if p = v'.code then 1 else 0))) =
      branchSquaredDistance G v v' := by
  by_cases hcode : v.code = v'.code
  · rw [branchSquaredDistance_of_eq G hcode]
    have hterm : ∀ p : Fin P,
        Complex.normSq
          (((normBranchAmp G v : ℝ) : ℂ) * (if p = v.code then 1 else 0) -
            ((normBranchAmp G v' : ℝ) : ℂ) * (if p = v'.code then 1 else 0)) =
          if p = v.code then (normBranchAmp G v - normBranchAmp G v') ^ 2 else 0 := by
      intro p
      by_cases hp : p = v.code
      · subst hp
        simp only [hcode, ↓reduceIte, mul_one, ← Complex.ofReal_sub, Complex.normSq_ofReal, sq]
      · have hp' : p ≠ v'.code := fun h ↦ hp (h.trans hcode.symm)
        simp only [hp, hp', ↓reduceIte, mul_zero, sub_zero, map_zero]
    simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  · rw [branchSquaredDistance_of_ne G hcode]
    have hterm : ∀ p : Fin P,
        Complex.normSq
          (((normBranchAmp G v : ℝ) : ℂ) * (if p = v.code then 1 else 0) -
            ((normBranchAmp G v' : ℝ) : ℂ) * (if p = v'.code then 1 else 0)) =
          (if p = v.code then normBranchAmp G v ^ 2 else 0) +
            (if p = v'.code then normBranchAmp G v' ^ 2 else 0) := by
      intro p
      by_cases hp1 : p = v.code
      · subst hp1
        simp only [hcode, ↓reduceIte, mul_one, mul_zero, sub_zero, Complex.normSq_ofReal, sq,
          add_zero]
      · by_cases hp2 : p = v'.code
        · subst hp2
          simp only [hp1, ↓reduceIte, mul_one, mul_zero, zero_sub, Complex.normSq_neg,
            Complex.normSq_ofReal, sq, zero_add]
        · simp only [hp1, hp2, ↓reduceIte, mul_zero, sub_zero, map_zero, add_zero]
    simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Frobenius squared distance between two noiseless branch responses factors as
`‖h α e_pᵀ - h α' e_{p'}ᵀ‖_F^2 = (∑_r ‖h_r‖^2) d_{v, v'}^2`. -/
theorem frobenius_norm_sq_branch_diff (G : ℕ) {Nr P : ℕ} (h : Fin Nr → ℂ)
    (v v' : BranchState P) :
    ‖noiselessBranchResponse G h v - noiselessBranchResponse G h v'‖ ^ 2 =
      (∑ r : Fin Nr, ‖h r‖ ^ 2) * branchSquaredDistance G v v' := by
  rw [Matrix.frobenius_norm_sq_eq_sum_normSq]
  have hrow : ∀ r : Fin Nr,
      (∑ p : Fin P, Complex.normSq ((noiselessBranchResponse G h v -
        noiselessBranchResponse G h v') r p)) =
      ‖h r‖ ^ 2 * branchSquaredDistance G v v' := by
    intro r
    have hterm : ∀ p : Fin P,
        Complex.normSq ((noiselessBranchResponse G h v - noiselessBranchResponse G h v') r p) =
          ‖h r‖ ^ 2 * Complex.normSq
            (((normBranchAmp G v : ℝ) : ℂ) * (if p = v.code then 1 else 0) -
              ((normBranchAmp G v' : ℝ) : ℂ) * (if p = v'.code then 1 else 0)) := by
      intro p
      have hentry : (noiselessBranchResponse G h v - noiselessBranchResponse G h v') r p =
          h r * (((normBranchAmp G v : ℝ) : ℂ) * (if p = v.code then 1 else 0) -
            ((normBranchAmp G v' : ℝ) : ℂ) * (if p = v'.code then 1 else 0)) := by
        simp only [Matrix.sub_apply, noiselessBranchResponse_apply]; ring
      rw [hentry, map_mul, Complex.normSq_eq_norm_sq]
    simp_rw [hterm, ← Finset.mul_sum, sum_normSq_branch_row]
  simp_rw [hrow, ← Finset.sum_mul]

/-! ### Pairwise Error Event and Conditional PEP -/

/-- Directed pairwise error event `ℰ_{v → v'}` in which candidate `v'` achieves a smaller or
equal branch ML distance than the transmitted state `v` under noise `N_b`. -/
def pairwiseErrorEvent (G : ℕ) {Nr P : ℕ} (h : Fin Nr → ℂ) (v v' : BranchState P)
    (Nb : Matrix (Fin Nr) (Fin P) ℂ) : Prop :=
  ‖(noiselessBranchResponse G h v + Nb) - noiselessBranchResponse G h v'‖ ^ 2 ≤ ‖Nb‖ ^ 2

/-- Definitional characterization of `pairwiseErrorEvent`. -/
theorem pairwiseErrorEvent_def (G : ℕ) {Nr P : ℕ} (h : Fin Nr → ℂ) (v v' : BranchState P)
    (Nb : Matrix (Fin Nr) (Fin P) ℂ) :
    pairwiseErrorEvent G h v v' Nb ↔
      ‖(noiselessBranchResponse G h v + Nb) - noiselessBranchResponse G h v'‖ ^ 2 ≤ ‖Nb‖ ^ 2 :=
  Iff.rfl

private theorem normSq_add_eq (a b : ℂ) :
    Complex.normSq (a + b) = Complex.normSq a + Complex.normSq b + 2 * (star a * b).re := by
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

private theorem pairwiseErrorEvent_iff_re_dotProduct (G : ℕ) {Nr P : ℕ} (h : Fin Nr → ℂ)
    (v v' : BranchState P) (Nb : Matrix (Fin Nr) (Fin P) ℂ) :
    pairwiseErrorEvent G h v v' Nb ↔
      ‖noiselessBranchResponse G h v - noiselessBranchResponse G h v'‖ ^ 2 / 2 ≤
        (star (fun rp : Fin Nr × Fin P ↦
            -(noiselessBranchResponse G h v - noiselessBranchResponse G h v') rp.1 rp.2) ⬝ᵥ
          fun rp : Fin Nr × Fin P ↦ Nb rp.1 rp.2).re := by
  let D : Matrix (Fin Nr) (Fin P) ℂ :=
    noiselessBranchResponse G h v - noiselessBranchResponse G h v'
  have hrewrite :
      (noiselessBranchResponse G h v + Nb) - noiselessBranchResponse G h v' = D + Nb := by
    ext r p; simp only [D, Matrix.add_apply, Matrix.sub_apply]; ring
  rw [pairwiseErrorEvent_def, hrewrite, Matrix.frobenius_norm_sq_eq_sum_normSq,
    Matrix.frobenius_norm_sq_eq_sum_normSq, Matrix.frobenius_norm_sq_eq_sum_normSq]
  have hsum : (∑ r : Fin Nr, ∑ p : Fin P, Complex.normSq ((D + Nb) r p)) =
      (∑ r : Fin Nr, ∑ p : Fin P, Complex.normSq (D r p)) +
        (∑ r : Fin Nr, ∑ p : Fin P, Complex.normSq (Nb r p)) +
        2 * ∑ r : Fin Nr, ∑ p : Fin P, (star (D r p) * Nb r p).re := by
    simp only [Matrix.add_apply, normSq_add_eq, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hdot : (star (fun rp : Fin Nr × Fin P ↦ -D rp.1 rp.2) ⬝ᵥ
      fun rp : Fin Nr × Fin P ↦ Nb rp.1 rp.2).re =
      -(∑ r : Fin Nr, ∑ p : Fin P, (star (D r p) * Nb r p).re) := by
    simp only [dotProduct, Pi.star_apply, star_neg, neg_mul, Complex.re_sum, Complex.neg_re,
      Finset.sum_neg_distrib, Fintype.sum_prod_type]
  rw [hsum, hdot]
  constructor <;> intro hle <;> linarith

/-- **Conditional Pairwise Error Probability (CPEP)**: conditioned on the channel vector `h`,
when `N_b` is circularly symmetric complex Gaussian with covariance `N₀ I`, the probability of
`ℰ_{v → v'}` equals `Q(√((∑_r ‖h_r‖^2) d_{v, v'}^2 / (2 N₀)))`. -/
theorem conditional_pep_eq_gaussianQ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {G Nr P_dim : ℕ} {h : Fin Nr → ℂ} {v v' : BranchState P_dim}
    {N0 : ℝ} (hN0 : 0 < N0) (hh : 0 < ∑ r : Fin Nr, ‖h r‖ ^ 2)
    (hd : 0 < branchSquaredDistance G v v')
    {Nb : Ω → (Fin Nr × Fin P_dim) → ℂ}
    (hNb : HasLaw Nb
      (TauCeti.Probability.properComplexGaussianMeasure 0
        ((N0 : ℂ) • (1 : Matrix (Fin Nr × Fin P_dim) (Fin Nr × Fin P_dim) ℂ))) P) :
    P.real {ω | pairwiseErrorEvent G h v v' (Matrix.of fun r p ↦ Nb ω (r, p))} =
      ProbabilityTheory.gaussianQ
        (Real.sqrt ((∑ r : Fin Nr, ‖h r‖ ^ 2) * branchSquaredDistance G v v' / (2 * N0))) := by
  let D : Matrix (Fin Nr) (Fin P_dim) ℂ :=
    noiselessBranchResponse G h v - noiselessBranchResponse G h v'
  let q : Fin Nr × Fin P_dim → ℂ := fun rp ↦ -D rp.1 rp.2
  let C : Matrix (Fin Nr × Fin P_dim) (Fin Nr × Fin P_dim) ℂ := (N0 : ℂ) • 1
  have hC : C.PosSemidef := by
    have hCeq : C = N0 • (1 : Matrix (Fin Nr × Fin P_dim) (Fin Nr × Fin P_dim) ℂ) := by
      ext i j; simp [C, Complex.real_smul]
    rw [hCeq]
    exact Matrix.PosSemidef.one.smul hN0.le
  have hDsq : ‖D‖ ^ 2 = (∑ r : Fin Nr, ‖h r‖ ^ 2) * branchSquaredDistance G v v' :=
    frobenius_norm_sq_branch_diff G h v v'
  have hDsq_pos : 0 < ‖D‖ ^ 2 := by rw [hDsq]; exact mul_pos hh hd
  have hquad : (star q ⬝ᵥ C *ᵥ q).re / 2 = N0 * ‖D‖ ^ 2 / 2 := by
    have hCq : C *ᵥ q = (N0 : ℂ) • q := by ext rp; simp [C, Matrix.smul_mulVec]
    rw [hCq, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul]
    have hqq : (star q ⬝ᵥ q).re = ‖D‖ ^ 2 := by
      rw [Matrix.frobenius_norm_sq_eq_sum_normSq]
      simp only [q, dotProduct, Pi.star_apply, star_neg, neg_mul_neg, Complex.re_sum,
        Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun p _ ↦ ?_
      rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
    rw [hqq]
  let varNN : ℝ≥0 := ⟨N0 * ‖D‖ ^ 2 / 2, by positivity⟩
  have hW_law : HasLaw (fun ω ↦ (star q ⬝ᵥ Nb ω).re) (gaussianReal 0 varNN) P := by
    have h0 := hNb.re_dotProduct_properComplexGaussianMeasure hC q
    rw [dotProduct_zero, Complex.zero_re] at h0
    change HasLaw _ (gaussianReal 0 ((star q ⬝ᵥ C *ᵥ q).re / 2).toNNReal) P at h0
    have hv_eq : ((star q ⬝ᵥ C *ᵥ q).re / 2).toNNReal = varNN := by
      ext; simp [varNN, hquad, max_eq_left (by positivity : (0 : ℝ) ≤ N0 * ‖D‖ ^ 2 / 2)]; rfl
    rwa [hv_eq] at h0
  let σ : ℝ := Real.sqrt (N0 * ‖D‖ ^ 2 / 2)
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr (by positivity)
  have hσ_sq : σ ^ 2 = N0 * ‖D‖ ^ 2 / 2 := Real.sq_sqrt (by positivity)
  have hZ_law : HasLaw (fun ω ↦ (star q ⬝ᵥ Nb ω).re / σ) (gaussianReal 0 1) P := by
    have hdiv := gaussianReal_div_const hW_law σ
    have hmk : NNReal.mk (σ ^ 2) (sq_nonneg σ) = varNN := by
      ext; simp [varNN, hσ_sq]; rfl
    have hvar_pos : (0 : ℝ≥0) < varNN := by
      exact_mod_cast (by positivity : (0 : ℝ) < N0 * ‖D‖ ^ 2 / 2)
    rw [zero_div, hmk, div_self hvar_pos.ne'] at hdiv
    exact hdiv
  let thresh : ℝ := Real.sqrt ((∑ r : Fin Nr, ‖h r‖ ^ 2) * branchSquaredDistance G v v' / (2 * N0))
  have hthresh_eq : (‖D‖ ^ 2 / 2) / σ = thresh := by
    have h1 : 0 ≤ ‖D‖ ^ 2 / 2 := by positivity
    have h2 : (‖D‖ ^ 2 / 2) ^ 2 / (N0 * ‖D‖ ^ 2 / 2) =
        (∑ r : Fin Nr, ‖h r‖ ^ 2) * branchSquaredDistance G v v' / (2 * N0) := by
      rw [hDsq]; field_simp [hN0.ne', hh.ne', hd.ne']
    calc
      (‖D‖ ^ 2 / 2) / σ
          = Real.sqrt ((‖D‖ ^ 2 / 2) ^ 2) / Real.sqrt (N0 * ‖D‖ ^ 2 / 2) := by
              rw [Real.sqrt_sq h1]
      _ = Real.sqrt ((‖D‖ ^ 2 / 2) ^ 2 / (N0 * ‖D‖ ^ 2 / 2)) :=
              (Real.sqrt_div (sq_nonneg _) _).symm
      _ = thresh := by rw [h2]
  have hevent : {ω | pairwiseErrorEvent G h v v' (Matrix.of fun r p ↦ Nb ω (r, p))} =
      {ω | thresh ≤ (star q ⬝ᵥ Nb ω).re / σ} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    rw [pairwiseErrorEvent_iff_re_dotProduct]
    change ‖D‖ ^ 2 / 2 ≤ (star q ⬝ᵥ Nb ω).re ↔ thresh ≤ (star q ⬝ᵥ Nb ω).re / σ
    rw [← hthresh_eq, div_le_div_iff_of_pos_right hσ_pos]
  have hnull : NullSingletonClass (gaussianReal 0 1) :=
    nullSingletonClass_gaussianReal (by norm_num : (1 : ℝ≥0) ≠ 0)
  rw [hevent, hZ_law.measureReal_eq (p := fun z ↦ thresh ≤ z) measurableSet_Ici]
  change (gaussianReal 0 1).real (Set.Ici thresh) = _
  rw [measureReal_congr Ioi_ae_eq_Ici.symm, gaussianQ_eq_measureReal_Ioi]

/-! ### Unconditional PEP via Craig's Representation -/

/-- Unconditional pairwise error probability `𝔼_Ω[Q(√(Ω d_{v, v'}^2 / (2 N₀)))]` averaged over
the maximal-ratio-combining gain `Ω`. -/
def unconditionalPEP {α : Type*} [MeasurableSpace α] (Ω_rv : α → ℝ) (P : Measure α)
    (N0 dsq : ℝ) : ℝ :=
  ∫ ω, ProbabilityTheory.gaussianQ (Real.sqrt (Ω_rv ω * dsq / (2 * N0))) ∂P

/-- Definitional formula for `unconditionalPEP`. -/
theorem unconditionalPEP_def {α : Type*} [MeasurableSpace α] (Ω_rv : α → ℝ) (P : Measure α)
    (N0 dsq : ℝ) :
    unconditionalPEP Ω_rv P N0 dsq =
      ∫ ω, ProbabilityTheory.gaussianQ (Real.sqrt (Ω_rv ω * dsq / (2 * N0))) ∂P := by rfl

/-- **Craig's representation of the unconditional PEP**:
`P̄(v → v') = π⁻¹ ∫_0^{π/2} M_Ω(-d_{v, v'}^2 / (4 N₀ sin^2 θ)) dθ`. -/
theorem unconditionalPEP_eq_craig {α : Type*} [MeasurableSpace α] {P : Measure α}
    [IsProbabilityMeasure P] {Ω_rv : α → ℝ} (hΩm : AEMeasurable Ω_rv P)
    (hΩ : ∀ᵐ ω ∂P, 0 ≤ Ω_rv ω) {N0 dsq : ℝ} (hN0 : 0 < N0) (hdsq : 0 ≤ dsq) :
    unconditionalPEP Ω_rv P N0 dsq =
      Real.pi⁻¹ * ∫ θ in (0 : ℝ)..(Real.pi / 2),
        mgf Ω_rv P (-(dsq / (4 * N0 * Real.sin θ ^ 2))) := by
  have hc : 0 ≤ dsq / (2 * N0) := by positivity
  have hrew : ∀ ω : α, Ω_rv ω * dsq / (2 * N0) = (dsq / (2 * N0)) * Ω_rv ω := fun ω ↦ by ring
  simp_rw [unconditionalPEP_def, hrew]
  rw [ProbabilityTheory.integral_gaussianQ_sqrt_mul_eq_craig_mgf hΩm hΩ hc]
  congr 1
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  congr 2; ring

/-! ### Channel Gain Laws, MGFs, and Diversity-Order Bounds -/

/-- Maximal-ratio-combining (MRC) channel gain `Ω = ∑_{r=1}^{N_r} |h_r|^2`. -/
def mrcChannelGain {Nr : ℕ} (h : Fin Nr → ℂ) : ℝ := ∑ r : Fin Nr, ‖h r‖ ^ 2

/-- Definitional formula for `mrcChannelGain`. -/
theorem mrcChannelGain_def {Nr : ℕ} (h : Fin Nr → ℂ) :
    mrcChannelGain h = ∑ r : Fin Nr, ‖h r‖ ^ 2 := by rfl

/-- Evaluation lemma for `mrcChannelGain`. -/
@[simp]
theorem mrcChannelGain_apply {Nr : ℕ} (h : Fin Nr → ℂ) :
    mrcChannelGain h = ∑ r : Fin Nr, ‖h r‖ ^ 2 := by rfl

/-- Nonnegativity of `mrcChannelGain`. -/
theorem mrcChannelGain_nonneg {Nr : ℕ} (h : Fin Nr → ℂ) : 0 ≤ mrcChannelGain h :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Under i.i.d. Rayleigh fading `h ~ 𝒞𝒩(0, I_{N_r})` (`N_r > 0`), the MRC gain `Ω = ‖h‖_2^2`
follows `Gamma(N_r, 1)`. -/
theorem hasLaw_mrcChannelGain_rayleigh {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Nr : ℕ} (hNr : 0 < Nr) {h : Ω → Fin Nr → ℂ}
    (hh : HasLaw h
      (TauCeti.Probability.properComplexGaussianMeasure
        (0 : Fin Nr → ℂ) (1 : Matrix (Fin Nr) (Fin Nr) ℂ)) P) :
    HasLaw (fun ω ↦ mrcChannelGain (h ω)) (gammaMeasure (Nr : ℝ) 1) P := by
  have hne : Nonempty (Fin Nr) := Fin.pos_iff_nonempty.mp hNr
  have hmap : (TauCeti.Probability.properComplexGaussianMeasure
        (0 : Fin Nr → ℂ) (1 : Matrix (Fin Nr) (Fin Nr) ℂ)).map
      (fun z : Fin Nr → ℂ ↦ ∑ r : Fin Nr, ‖z r‖ ^ 2) = gammaMeasure (Nr : ℝ) 1 := by
    simpa only [Fintype.card_fin] using
      ProbabilityTheory.map_sum_norm_sq_properComplexGaussianMeasure (Fin Nr)
  have hcont : Continuous (fun z : Fin Nr → ℂ ↦ ∑ r : Fin Nr, ‖z r‖ ^ 2) := by fun_prop
  have h0 := (hasLaw_map (P := TauCeti.Probability.properComplexGaussianMeasure
    (0 : Fin Nr → ℂ) (1 : Matrix (Fin Nr) (Fin Nr) ℂ)) hcont.aemeasurable).comp hh
  rw [hmap] at h0
  exact h0

/-- MGF of the MRC gain under Rayleigh fading: `M_Ω^{Ray}(s) = (1 - s)^{-N_r}` for `s < 1`. -/
theorem mgf_mrcChannelGain_rayleigh {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Nr : ℕ} (hNr : 0 < Nr) {h : Ω → Fin Nr → ℂ}
    (hh : HasLaw h
      (TauCeti.Probability.properComplexGaussianMeasure
        (0 : Fin Nr → ℂ) (1 : Matrix (Fin Nr) (Fin Nr) ℂ)) P)
    {s : ℝ} (hs : s < 1) :
    mgf (fun ω ↦ mrcChannelGain (h ω)) P s = (1 - s) ^ (-(Nr : ℝ)) := by
  have hgain := hasLaw_mrcChannelGain_rayleigh hNr hh
  rw [← ProbabilityTheory.mgf_id_map hgain.aemeasurable, hgain.map_eq,
    TauCeti.Probability.mgf_id_gammaMeasure (Nat.cast_pos.mpr hNr) zero_lt_one hs, div_one]

/-- Exact Craig integral for the unconditional PEP under Rayleigh fading. -/
theorem unconditionalPEP_rayleigh_eq_craig {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Nr : ℕ} (hNr : 0 < Nr) {h : Ω → Fin Nr → ℂ}
    (hh : HasLaw h
      (TauCeti.Probability.properComplexGaussianMeasure
        (0 : Fin Nr → ℂ) (1 : Matrix (Fin Nr) (Fin Nr) ℂ)) P)
    {N0 dsq : ℝ} (hN0 : 0 < N0) (hdsq : 0 ≤ dsq) :
    unconditionalPEP (fun ω ↦ mrcChannelGain (h ω)) P N0 dsq =
      Real.pi⁻¹ * ∫ θ in (0 : ℝ)..(Real.pi / 2),
        (1 + dsq / (4 * N0 * Real.sin θ ^ 2)) ^ (-(Nr : ℝ)) := by
  have hgain := hasLaw_mrcChannelGain_rayleigh hNr hh
  rw [unconditionalPEP_eq_craig hgain.aemeasurable
    (Filter.Eventually.of_forall fun ω ↦ mrcChannelGain_nonneg (h ω)) hN0 hdsq]
  congr 1
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  have hs : -(dsq / (4 * N0 * Real.sin θ ^ 2)) < 1 := by
    have hnonneg : 0 ≤ dsq / (4 * N0 * Real.sin θ ^ 2) := by positivity
    linarith
  rw [mgf_mrcChannelGain_rayleigh hNr hh hs]
  ring_nf

/-- Under independent Nakagami-$m$ fading `|h_r| ~ Nakagami(m, 1)` (`m > 0`, `N_r > 0`), the MRC
gain `Ω = ‖h‖_2^2` follows `Gamma(m N_r, m)`. -/
theorem hasLaw_mrcChannelGain_nakagami {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m : ℝ} (hm : 0 < m) {Nr : ℕ} (hNr : 0 < Nr) {h : Ω → Fin Nr → ℂ}
    (hindep : iIndepFun (fun r ω ↦ ‖h ω r‖) P)
    (hlaw : ∀ r : Fin Nr, HasLaw (fun ω ↦ ‖h ω r‖) (TauCeti.Probability.nakagamiMeasure m 1) P) :
    HasLaw (fun ω ↦ mrcChannelGain (h ω)) (gammaMeasure (m * Nr) m) P := by
  have hne : (Finset.univ : Finset (Fin Nr)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hNr)
  have hindep_sq : iIndepFun (fun r ω ↦ ‖h ω r‖ ^ 2) P :=
    hindep.comp (fun _ x ↦ x ^ 2) (fun _ ↦ measurable_id.pow_const 2)
  have hlaw_sq : ∀ r : Fin Nr, HasLaw (fun ω ↦ ‖h ω r‖ ^ 2) (gammaMeasure m m) P := by
    intro r
    simpa only [div_one] using
      TauCeti.Probability.hasLaw_gammaMeasure_of_hasLaw_nakagamiMeasure hm zero_lt_one (hlaw r)
  have hsum := hindep_sq.hasLaw_sum_gammaMeasure (s := Finset.univ) hm hne
    (fun _ _ ↦ hm) (fun r _ ↦ hlaw_sq r)
  have hshape : (∑ _ : Fin Nr, m) = m * (Nr : ℝ) := by simp [mul_comm]
  rw [hshape] at hsum
  exact hsum

/-- MGF of the MRC gain under Nakagami-$m$ fading: `M_Ω^{Nak}(s) = (1 - s / m)^{-m N_r}` for
`s < m`. -/
theorem mgf_mrcChannelGain_nakagami {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m : ℝ} (hm : 0 < m) {Nr : ℕ} (hNr : 0 < Nr) {h : Ω → Fin Nr → ℂ}
    (hindep : iIndepFun (fun r ω ↦ ‖h ω r‖) P)
    (hlaw : ∀ r : Fin Nr, HasLaw (fun ω ↦ ‖h ω r‖) (TauCeti.Probability.nakagamiMeasure m 1) P)
    {s : ℝ} (hs : s < m) :
    mgf (fun ω ↦ mrcChannelGain (h ω)) P s = (1 - s / m) ^ (-(m * Nr)) := by
  have hgain := hasLaw_mrcChannelGain_nakagami hm hNr hindep hlaw
  rw [← ProbabilityTheory.mgf_id_map hgain.aemeasurable, hgain.map_eq]
  exact TauCeti.Probability.mgf_id_gammaMeasure (mul_pos hm (Nat.cast_pos.mpr hNr)) hm hs

/-- At `m = 1`, the Nakagami-$m$ MRC gain MGF coincides identically with the Rayleigh MGF. -/
theorem mgf_nakagami_one_eq_rayleigh (Nr : ℕ) (s : ℝ) :
    (1 - s / 1) ^ (-((1 : ℝ) * Nr)) = (1 - s) ^ (-(Nr : ℝ)) := by simp

/-- Exact Craig integral for the unconditional PEP under Nakagami-$m$ fading. -/
theorem unconditionalPEP_nakagami_eq_craig {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m : ℝ} (hm : 0 < m) {Nr : ℕ} (hNr : 0 < Nr) {h : Ω → Fin Nr → ℂ}
    (hindep : iIndepFun (fun r ω ↦ ‖h ω r‖) P)
    (hlaw : ∀ r : Fin Nr, HasLaw (fun ω ↦ ‖h ω r‖) (TauCeti.Probability.nakagamiMeasure m 1) P)
    {N0 dsq : ℝ} (hN0 : 0 < N0) (hdsq : 0 ≤ dsq) :
    unconditionalPEP (fun ω ↦ mrcChannelGain (h ω)) P N0 dsq =
      Real.pi⁻¹ * ∫ θ in (0 : ℝ)..(Real.pi / 2),
        (1 + dsq / (4 * m * N0 * Real.sin θ ^ 2)) ^ (-(m * Nr)) := by
  have hgain := hasLaw_mrcChannelGain_nakagami hm hNr hindep hlaw
  rw [unconditionalPEP_eq_craig hgain.aemeasurable
    (Filter.Eventually.of_forall fun ω ↦ mrcChannelGain_nonneg (h ω)) hN0 hdsq]
  congr 1
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  have hs : -(dsq / (4 * N0 * Real.sin θ ^ 2)) < m := by
    have hnonneg : 0 ≤ dsq / (4 * N0 * Real.sin θ ^ 2) := by positivity
    linarith
  rw [mgf_mrcChannelGain_nakagami hm hNr hindep hlaw hs]
  congr 1; ring

/-- Deterministic MRC gain `Ω = N_r` in the AWGN benchmark (`|h_r| = 1` for all `r`). -/
theorem mrcChannelGain_awgn {Nr : ℕ} {h : Fin Nr → ℂ} (hawgn : ∀ r : Fin Nr, ‖h r‖ = 1) :
    mrcChannelGain h = (Nr : ℝ) := by simp [hawgn]

/-- MGF of the MRC gain under AWGN: `M_Ω^{AWGN}(s) = exp(N_r s)`. -/
theorem mgf_mrcChannelGain_awgn {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Nr : ℕ} {h : Ω → Fin Nr → ℂ}
    (hawgn : ∀ ω (r : Fin Nr), ‖h ω r‖ = 1) (s : ℝ) :
    mgf (fun ω ↦ mrcChannelGain (h ω)) P s = Real.exp ((Nr : ℝ) * s) := by
  simp_rw [mgf, mrcChannelGain_awgn (hawgn _)]
  simp [integral_const, probReal_univ, mul_comm]

/-- Unconditional PEP under AWGN reduces directly to `Q(√(N_r d_{v, v'}^2 / (2 N₀)))`. -/
theorem unconditionalPEP_awgn_eq_gaussianQ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Nr : ℕ} {h : Ω → Fin Nr → ℂ}
    (hawgn : ∀ ω (r : Fin Nr), ‖h ω r‖ = 1) (N0 dsq : ℝ) :
    unconditionalPEP (fun ω ↦ mrcChannelGain (h ω)) P N0 dsq =
      ProbabilityTheory.gaussianQ (Real.sqrt ((Nr : ℝ) * dsq / (2 * N0))) := by
  simp_rw [unconditionalPEP_def, mrcChannelGain_awgn (hawgn _)]
  simp [integral_const, probReal_univ]

private theorem unconditionalPEP_le_half_mgf {α : Type*} [MeasurableSpace α] {P : Measure α}
    [IsProbabilityMeasure P] {Ω_rv : α → ℝ} (hΩm : AEMeasurable Ω_rv P)
    (hΩ : ∀ᵐ ω ∂P, 0 ≤ Ω_rv ω) {N0 dsq : ℝ} (hN0 : 0 < N0) (hdsq : 0 ≤ dsq) :
    unconditionalPEP Ω_rv P N0 dsq ≤ (1 / 2 : ℝ) * mgf Ω_rv P (-(dsq / (4 * N0))) := by
  have hint_lhs : Integrable
      (fun ω ↦ ProbabilityTheory.gaussianQ (Real.sqrt (Ω_rv ω * dsq / (2 * N0)))) P := by
    have haesm : AEStronglyMeasurable
        (fun ω ↦ ProbabilityTheory.gaussianQ (Real.sqrt (Ω_rv ω * dsq / (2 * N0)))) P :=
      (ProbabilityTheory.continuous_gaussianQ.measurable.comp_aemeasurable
        ((hΩm.mul_const dsq).div_const (2 * N0)).sqrt).aestronglyMeasurable
    refine MeasureTheory.Integrable.of_bound haesm 1 ?_
    filter_upwards with ω
    rw [Real.norm_of_nonneg (ProbabilityTheory.gaussianQ_nonneg _)]
    exact (ProbabilityTheory.gaussianQ_lt_one _).le
  have hint_rhs : Integrable (fun ω ↦ (1 / 2 : ℝ) * Real.exp (-(dsq / (4 * N0)) * Ω_rv ω)) P := by
    have haesm : AEStronglyMeasurable
        (fun ω ↦ (1 / 2 : ℝ) * Real.exp (-(dsq / (4 * N0)) * Ω_rv ω)) P :=
      (aemeasurable_const.mul ((aemeasurable_const.mul hΩm).exp)).aestronglyMeasurable
    refine MeasureTheory.Integrable.of_bound haesm (1 / 2) ?_
    filter_upwards [hΩ] with ω hω
    rw [Real.norm_of_nonneg (by positivity)]
    have hexp : Real.exp (-(dsq / (4 * N0)) * Ω_rv ω) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have hc : 0 ≤ dsq / (4 * N0) := by positivity
      nlinarith
    linarith
  have hpoint : (fun ω ↦ ProbabilityTheory.gaussianQ (Real.sqrt (Ω_rv ω * dsq / (2 * N0)))) ≤ᵐ[P]
      fun ω ↦ (1 / 2 : ℝ) * Real.exp (-(dsq / (4 * N0)) * Ω_rv ω) := by
    filter_upwards [hΩ] with ω hω
    have hnonneg : 0 ≤ Ω_rv ω * dsq / (2 * N0) := by positivity
    have hq := ProbabilityTheory.gaussianQ_le_half_mul_exp_neg_sq_div_two
      (Real.sqrt_nonneg (Ω_rv ω * dsq / (2 * N0)))
    rw [Real.sq_sqrt hnonneg] at hq
    convert hq using 2; ring_nf
  rw [unconditionalPEP_def, mgf, ← integral_const_mul]
  exact integral_mono_ae hint_lhs hint_rhs hpoint

/-- **Rayleigh diversity-order bound**: `P̄(v → v') ≤ (1/2)(1 + d_{v, v'}^2 / (4 N₀))^{-N_r}`,
showing diversity order `N_r`. -/
theorem unconditionalPEP_rayleigh_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Nr : ℕ} (hNr : 0 < Nr) {h : Ω → Fin Nr → ℂ}
    (hh : HasLaw h
      (TauCeti.Probability.properComplexGaussianMeasure
        (0 : Fin Nr → ℂ) (1 : Matrix (Fin Nr) (Fin Nr) ℂ)) P)
    {N0 dsq : ℝ} (hN0 : 0 < N0) (hdsq : 0 ≤ dsq) :
    unconditionalPEP (fun ω ↦ mrcChannelGain (h ω)) P N0 dsq ≤
      (1 / 2 : ℝ) * (1 + dsq / (4 * N0)) ^ (-(Nr : ℝ)) := by
  have hgain := hasLaw_mrcChannelGain_rayleigh hNr hh
  have hbound := unconditionalPEP_le_half_mgf hgain.aemeasurable
    (Filter.Eventually.of_forall fun ω ↦ mrcChannelGain_nonneg (h ω)) hN0 hdsq
  have hs : -(dsq / (4 * N0)) < 1 := by
    have hnonneg : 0 ≤ dsq / (4 * N0) := by positivity
    linarith
  rw [mgf_mrcChannelGain_rayleigh hNr hh hs] at hbound
  convert hbound using 3; ring

/-- **Nakagami-$m$ diversity-order bound**:
`P̄(v → v') ≤ (1/2)(1 + d_{v, v'}^2 / (4 m N₀))^{-m N_r}`, showing diversity order `m N_r`. -/
theorem unconditionalPEP_nakagami_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m : ℝ} (hm : 0 < m) {Nr : ℕ} (hNr : 0 < Nr) {h : Ω → Fin Nr → ℂ}
    (hindep : iIndepFun (fun r ω ↦ ‖h ω r‖) P)
    (hlaw : ∀ r : Fin Nr, HasLaw (fun ω ↦ ‖h ω r‖) (TauCeti.Probability.nakagamiMeasure m 1) P)
    {N0 dsq : ℝ} (hN0 : 0 < N0) (hdsq : 0 ≤ dsq) :
    unconditionalPEP (fun ω ↦ mrcChannelGain (h ω)) P N0 dsq ≤
      (1 / 2 : ℝ) * (1 + dsq / (4 * m * N0)) ^ (-(m * Nr)) := by
  have hgain := hasLaw_mrcChannelGain_nakagami hm hNr hindep hlaw
  have hbound := unconditionalPEP_le_half_mgf hgain.aemeasurable
    (Filter.Eventually.of_forall fun ω ↦ mrcChannelGain_nonneg (h ω)) hN0 hdsq
  have hs : -(dsq / (4 * N0)) < m := by
    have hnonneg : 0 ≤ dsq / (4 * N0) := by positivity
    linarith
  rw [mgf_mrcChannelGain_nakagami hm hNr hindep hlaw hs] at hbound
  convert hbound using 3; ring

/-! ### Two-Exponential Chiani Approximation -/

/-- Chiani's two-exponential approximation `Q(x) ≈ (1/12) e^{-x^2/2} + (1/4) e^{-2 x^2/3}`. -/
@[nolint defsWithUnderscore] def chianiQApprox (x : ℝ) : ℝ :=
  (1 / 12 : ℝ) * Real.exp (-x ^ 2 / 2) + (1 / 4 : ℝ) * Real.exp (-2 * x ^ 2 / 3)

/-- Definitional formula for `chianiQApprox`. -/
theorem chianiQApprox_def (x : ℝ) :
    chianiQApprox x =
      (1 / 12 : ℝ) * Real.exp (-x ^ 2 / 2) + (1 / 4 : ℝ) * Real.exp (-2 * x ^ 2 / 3) := by rfl

/-- Positivity of `chianiQApprox`. -/
theorem chianiQApprox_pos (x : ℝ) : 0 < chianiQApprox x := by rw [chianiQApprox_def]; positivity

/-- Value of `chianiQApprox` at `x = 0`. -/
@[simp]
theorem chianiQApprox_zero : chianiQApprox 0 = 1 / 3 := by simp [chianiQApprox_def]; norm_num

/-- Two-exponential MGF-based approximation to the unconditional PEP. -/
def twoExpPEPApprox {α : Type*} [MeasurableSpace α] (Ω_rv : α → ℝ) (P : Measure α)
    (N0 dsq : ℝ) : ℝ :=
  ∫ ω, chianiQApprox (Real.sqrt (Ω_rv ω * dsq / (2 * N0))) ∂P

/-- Definitional formula for `twoExpPEPApprox`. -/
theorem twoExpPEPApprox_def {α : Type*} [MeasurableSpace α] (Ω_rv : α → ℝ) (P : Measure α)
    (N0 dsq : ℝ) :
    twoExpPEPApprox Ω_rv P N0 dsq =
      ∫ ω, chianiQApprox (Real.sqrt (Ω_rv ω * dsq / (2 * N0))) ∂P := by rfl

private theorem integrable_exp_neg_const_mul {α : Type*} [MeasurableSpace α] {P : Measure α}
    [IsProbabilityMeasure P] {Ω_rv : α → ℝ} (hΩm : AEMeasurable Ω_rv P)
    (hΩ : ∀ᵐ ω ∂P, 0 ≤ Ω_rv ω) {c : ℝ} (hc : 0 ≤ c) :
    Integrable (fun ω ↦ Real.exp (-c * Ω_rv ω)) P := by
  have haesm : AEStronglyMeasurable (fun ω ↦ Real.exp (-c * Ω_rv ω)) P :=
    (aemeasurable_const.mul hΩm).exp.aestronglyMeasurable
  refine MeasureTheory.Integrable.of_bound haesm 1 ?_
  filter_upwards [hΩ] with ω hω
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
  nlinarith

/-- **Exact MGF expectation identity for the two-exponential PEP approximation**:
`𝔼[chianiQApprox(√(Ω d^2 / (2 N₀)))] = (1/12) M_Ω(-d^2 / (4 N₀)) + (1/4) M_Ω(-d^2 / (3 N₀))`. -/
theorem twoExpPEPApprox_eq_mgf {α : Type*} [MeasurableSpace α] {P : Measure α}
    [IsProbabilityMeasure P] {Ω_rv : α → ℝ} (hΩm : AEMeasurable Ω_rv P)
    (hΩ : ∀ᵐ ω ∂P, 0 ≤ Ω_rv ω) {N0 dsq : ℝ} (hN0 : 0 < N0) (hdsq : 0 ≤ dsq) :
    twoExpPEPApprox Ω_rv P N0 dsq =
      (1 / 12 : ℝ) * mgf Ω_rv P (-(dsq / (4 * N0))) +
        (1 / 4 : ℝ) * mgf Ω_rv P (-(dsq / (3 * N0))) := by
  have h1 := integrable_exp_neg_const_mul hΩm hΩ (by positivity : 0 ≤ dsq / (4 * N0))
  have h2 := integrable_exp_neg_const_mul hΩm hΩ (by positivity : 0 ≤ dsq / (3 * N0))
  have hae : (fun ω ↦ chianiQApprox (Real.sqrt (Ω_rv ω * dsq / (2 * N0)))) =ᵐ[P]
      fun ω ↦ (1 / 12 : ℝ) * Real.exp (-(dsq / (4 * N0)) * Ω_rv ω) +
        (1 / 4 : ℝ) * Real.exp (-(dsq / (3 * N0)) * Ω_rv ω) := by
    filter_upwards [hΩ] with ω hω
    have hnonneg : 0 ≤ Ω_rv ω * dsq / (2 * N0) := by positivity
    rw [chianiQApprox_def, Real.sq_sqrt hnonneg]
    congr 2 <;> ring
  rw [twoExpPEPApprox_def, integral_congr_ae hae, integral_add (h1.const_mul _) (h2.const_mul _),
    integral_const_mul, integral_const_mul]
  rfl

/-- Closed-form two-exponential PEP approximation under Rayleigh fading. -/
theorem twoExpPEPApprox_rayleigh_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Nr : ℕ} (hNr : 0 < Nr) {h : Ω → Fin Nr → ℂ}
    (hh : HasLaw h
      (TauCeti.Probability.properComplexGaussianMeasure
        (0 : Fin Nr → ℂ) (1 : Matrix (Fin Nr) (Fin Nr) ℂ)) P)
    {N0 dsq : ℝ} (hN0 : 0 < N0) (hdsq : 0 ≤ dsq) :
    twoExpPEPApprox (fun ω ↦ mrcChannelGain (h ω)) P N0 dsq =
      (1 / 12 : ℝ) * (1 + dsq / (4 * N0)) ^ (-(Nr : ℝ)) +
        (1 / 4 : ℝ) * (1 + dsq / (3 * N0)) ^ (-(Nr : ℝ)) := by
  have hgain := hasLaw_mrcChannelGain_rayleigh hNr hh
  rw [twoExpPEPApprox_eq_mgf hgain.aemeasurable
    (Filter.Eventually.of_forall fun ω ↦ mrcChannelGain_nonneg (h ω)) hN0 hdsq]
  have hs1 : -(dsq / (4 * N0)) < 1 := by
    have hpos : 0 ≤ dsq / (4 * N0) := by positivity
    linarith
  have hs2 : -(dsq / (3 * N0)) < 1 := by
    have hpos : 0 ≤ dsq / (3 * N0) := by positivity
    linarith
  rw [mgf_mrcChannelGain_rayleigh hNr hh hs1, mgf_mrcChannelGain_rayleigh hNr hh hs2]
  ring_nf

/-- Closed-form two-exponential PEP approximation under Nakagami-$m$ fading. -/
theorem twoExpPEPApprox_nakagami_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m : ℝ} (hm : 0 < m) {Nr : ℕ} (hNr : 0 < Nr) {h : Ω → Fin Nr → ℂ}
    (hindep : iIndepFun (fun r ω ↦ ‖h ω r‖) P)
    (hlaw : ∀ r : Fin Nr, HasLaw (fun ω ↦ ‖h ω r‖) (TauCeti.Probability.nakagamiMeasure m 1) P)
    {N0 dsq : ℝ} (hN0 : 0 < N0) (hdsq : 0 ≤ dsq) :
    twoExpPEPApprox (fun ω ↦ mrcChannelGain (h ω)) P N0 dsq =
      (1 / 12 : ℝ) * (1 + dsq / (4 * m * N0)) ^ (-(m * Nr)) +
        (1 / 4 : ℝ) * (1 + dsq / (3 * m * N0)) ^ (-(m * Nr)) := by
  have hgain := hasLaw_mrcChannelGain_nakagami hm hNr hindep hlaw
  rw [twoExpPEPApprox_eq_mgf hgain.aemeasurable
    (Filter.Eventually.of_forall fun ω ↦ mrcChannelGain_nonneg (h ω)) hN0 hdsq]
  have hs1 : -(dsq / (4 * N0)) < m := by
    have hpos : 0 ≤ dsq / (4 * N0) := by positivity
    linarith
  have hs2 : -(dsq / (3 * N0)) < m := by
    have hpos : 0 ≤ dsq / (3 * N0) := by positivity
    linarith
  rw [mgf_mrcChannelGain_nakagami hm hNr hindep hlaw hs1,
    mgf_mrcChannelGain_nakagami hm hNr hindep hlaw hs2]
  congr 2 <;> ring

/-- Closed-form two-exponential PEP approximation under AWGN. -/
theorem twoExpPEPApprox_awgn_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Nr : ℕ} {h : Ω → Fin Nr → ℂ}
    (hawgn : ∀ ω (r : Fin Nr), ‖h ω r‖ = 1) {N0 dsq : ℝ} (hN0 : 0 < N0) (hdsq : 0 ≤ dsq) :
    twoExpPEPApprox (fun ω ↦ mrcChannelGain (h ω)) P N0 dsq =
      (1 / 12 : ℝ) * Real.exp (-((Nr : ℝ) * dsq / (4 * N0))) +
        (1 / 4 : ℝ) * Real.exp (-((Nr : ℝ) * dsq / (3 * N0))) := by
  have hgain_eq : (fun ω ↦ mrcChannelGain (h ω)) = fun _ ↦ (Nr : ℝ) :=
    funext fun ω ↦ mrcChannelGain_awgn (hawgn ω)
  rw [twoExpPEPApprox_eq_mgf (by rw [hgain_eq]; exact aemeasurable_const)
    (Filter.Eventually.of_forall fun ω ↦ mrcChannelGain_nonneg (h ω)) hN0 hdsq,
    mgf_mrcChannelGain_awgn hawgn, mgf_mrcChannelGain_awgn hawgn]
  congr 2 <;> ring

/-! ### Full-Pair Bit Error Rate Union Bound -/

/-- Exact average bit error rate of a branch detector `det` over equiprobable branch states
`v ∈ states` labeled by `b_br`-bit vectors `label v`. -/
@[nolint defsWithUnderscore] def branchBER {Ω : Type*} [MeasurableSpace Ω] {P bbr : ℕ}
    (states : Finset (BranchState P)) (label : BranchState P → (Fin bbr → Bool))
    (P_tx : BranchState P → Measure Ω) (det : Ω → BranchState P) : ℝ :=
  ((states.card * bbr : ℕ) : ℝ)⁻¹ *
    ∑ v ∈ states, ∫ ω, (hammingDist (label v) (label (det ω)) : ℝ) ∂(P_tx v)

/-- Definitional formula for `branchBER`. -/
theorem branchBER_def {Ω : Type*} [MeasurableSpace Ω] {P bbr : ℕ}
    (states : Finset (BranchState P)) (label : BranchState P → (Fin bbr → Bool))
    (P_tx : BranchState P → Measure Ω) (det : Ω → BranchState P) :
    branchBER states label P_tx det =
      ((states.card * bbr : ℕ) : ℝ)⁻¹ *
        ∑ v ∈ states, ∫ ω, (hammingDist (label v) (label (det ω)) : ℝ) ∂(P_tx v) := by rfl

/-- Full-pair bit-weighted union bound `(Q_br b_br)⁻¹ ∑_v ∑_{v' ≠ v} d_H(b_v, b_{v'}) P(v → v')`. -/
def branchBERUnionBound {P bbr : ℕ} (states : Finset (BranchState P))
    (label : BranchState P → (Fin bbr → Bool))
    (pep : BranchState P → BranchState P → ℝ) : ℝ :=
  ((states.card * bbr : ℕ) : ℝ)⁻¹ *
    ∑ v ∈ states, ∑ v' ∈ states with v' ≠ v,
      (hammingDist (label v) (label v') : ℝ) * pep v v'

/-- Definitional formula for `branchBERUnionBound`. -/
theorem branchBERUnionBound_def {P bbr : ℕ} (states : Finset (BranchState P))
    (label : BranchState P → (Fin bbr → Bool))
    (pep : BranchState P → BranchState P → ℝ) :
    branchBERUnionBound states label pep =
      ((states.card * bbr : ℕ) : ℝ)⁻¹ *
        ∑ v ∈ states, ∑ v' ∈ states with v' ≠ v,
          (hammingDist (label v) (label v') : ℝ) * pep v v' := by rfl

/-- Monotonicity of `branchBERUnionBound` in the pairwise error probability table `pep`. -/
theorem branchBERUnionBound_mono {P bbr : ℕ} (states : Finset (BranchState P))
    (label : BranchState P → (Fin bbr → Bool))
    {pep₁ pep₂ : BranchState P → BranchState P → ℝ}
    (hle : ∀ v ∈ states, ∀ v' ∈ states, v' ≠ v → pep₁ v v' ≤ pep₂ v v') :
    branchBERUnionBound states label pep₁ ≤ branchBERUnionBound states label pep₂ := by
  rw [branchBERUnionBound_def states label, branchBERUnionBound_def states label]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg _))
  refine Finset.sum_le_sum fun v hv ↦ Finset.sum_le_sum fun v' hv' ↦ ?_
  rw [Finset.mem_filter] at hv'
  exact mul_le_mul_of_nonneg_left (hle v hv v' hv'.1 hv'.2) (Nat.cast_nonneg _)

private theorem integral_finset_sum_indicator {Ω ι : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (s : Finset ι) (w : ι → ℝ) (E : ι → Set Ω)
    (hE : ∀ i ∈ s, MeasurableSet (E i)) :
    Integrable (fun ω ↦ ∑ i ∈ s, w i * (E i).indicator (fun _ ↦ (1 : ℝ)) ω) μ ∧
      (∫ ω, ∑ i ∈ s, w i * (E i).indicator (fun _ ↦ (1 : ℝ)) ω ∂μ) =
        ∑ i ∈ s, w i * μ.real (E i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      have ha_m : MeasurableSet (E a) := hE a (Finset.mem_insert_self a s)
      have hs_m : ∀ i ∈ s, MeasurableSet (E i) :=
        fun i hi ↦ hE i (Finset.mem_insert_of_mem hi)
      obtain ⟨hint_s, heq_s⟩ := ih hs_m
      have hint_a : Integrable (fun ω ↦ w a * (E a).indicator (fun _ ↦ (1 : ℝ)) ω) μ :=
        ((integrable_const (1 : ℝ)).indicator ha_m).const_mul _
      refine ⟨?_, ?_⟩
      · simp only [Finset.sum_insert ha]; exact hint_a.add hint_s
      · simp only [Finset.sum_insert ha]
        rw [integral_add hint_a hint_s, heq_s, integral_const_mul,
          integral_indicator_const (1 : ℝ) ha_m, smul_eq_mul, mul_one]

/-- **Full-Pair BER Union Bound**: whenever any erroneous branch decision `det ω = v' ≠ v`
implies the pairwise error event `ω ∈ E v v'`, the exact branch BER is bounded above by the
full-pair Hamming-weighted union bound. -/
theorem branchBER_le_unionBound {Ω : Type*} [MeasurableSpace Ω] {P bbr : ℕ}
    (states : Finset (BranchState P)) (label : BranchState P → (Fin bbr → Bool))
    (P_tx : BranchState P → Measure Ω) [∀ v, IsProbabilityMeasure (P_tx v)]
    (det : Ω → BranchState P) (hdet_mem : ∀ ω, det ω ∈ states)
    (E : BranchState P → BranchState P → Set Ω)
    (hE_meas : ∀ v ∈ states, ∀ v' ∈ states, v' ≠ v → MeasurableSet (E v v'))
    (hdet_err : ∀ v ∈ states, ∀ v' ∈ states, v' ≠ v → ∀ ω, det ω = v' → ω ∈ E v v')
    (hint : ∀ v ∈ states, Integrable (fun ω ↦ (hammingDist (label v) (label (det ω)) : ℝ))
      (P_tx v)) :
    branchBER states label P_tx det ≤
      branchBERUnionBound states label (fun v v' ↦ (P_tx v).real (E v v')) := by
  rw [branchBER_def, branchBERUnionBound_def]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg _))
  refine Finset.sum_le_sum fun v hv ↦ ?_
  let sOff : Finset (BranchState P) := states.filter (fun v' ↦ v' ≠ v)
  have hpoint : ∀ ω : Ω, (hammingDist (label v) (label (det ω)) : ℝ) ≤
      ∑ v' ∈ sOff,
        (hammingDist (label v) (label v') : ℝ) * (E v v').indicator (fun _ ↦ (1 : ℝ)) ω := by
    intro ω
    by_cases heq : det ω = v
    · simp only [heq, hammingDist_self, CharP.cast_eq_zero]
      exact Finset.sum_nonneg fun v' _ ↦
        mul_nonneg (Nat.cast_nonneg _) (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
    · have hu_mem : det ω ∈ sOff := Finset.mem_filter.mpr ⟨hdet_mem ω, heq⟩
      have hind : (E v (det ω)).indicator (fun _ ↦ (1 : ℝ)) ω = 1 :=
        Set.indicator_of_mem (hdet_err v hv (det ω) (hdet_mem ω) heq ω rfl) _
      calc
        (hammingDist (label v) (label (det ω)) : ℝ)
            = (hammingDist (label v) (label (det ω)) : ℝ) *
                (E v (det ω)).indicator (fun _ ↦ (1 : ℝ)) ω := by rw [hind, mul_one]
        _ ≤ ∑ v' ∈ sOff,
              (hammingDist (label v) (label v') : ℝ) * (E v v').indicator (fun _ ↦ (1 : ℝ)) ω :=
            Finset.single_le_sum
              (f := fun v' ↦
                (hammingDist (label v) (label v') : ℝ) * (E v v').indicator (fun _ ↦ (1 : ℝ)) ω)
              (fun v' _ ↦
                mul_nonneg (Nat.cast_nonneg _) (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _))
              hu_mem
  obtain ⟨hint_rhs, heq_rhs⟩ := integral_finset_sum_indicator (P_tx v) sOff
    (fun v' ↦ (hammingDist (label v) (label v') : ℝ)) (E v)
    (fun v' hv' ↦ by
      rw [Finset.mem_filter] at hv'
      exact hE_meas v hv v' hv'.1 hv'.2)
  exact (integral_mono (hint v hv) hint_rhs hpoint).trans_eq heq_rhs

/-- Branch constellation `Fin P × 𝒜` of all `(code, amp)` states with `amp ∈ 𝒜`. -/
def branchStatesOfAlphabet (P : ℕ) (𝒜 : Finset ℝ) : Finset (BranchState P) :=
  (Finset.univ ×ˢ 𝒜).image fun pa ↦ ⟨pa.1, pa.2⟩

/-- Definitional formula for `branchStatesOfAlphabet`. -/
theorem branchStatesOfAlphabet_def (P : ℕ) (𝒜 : Finset ℝ) :
    branchStatesOfAlphabet P 𝒜 = (Finset.univ ×ˢ 𝒜).image fun pa ↦ ⟨pa.1, pa.2⟩ := by rfl

/-- Membership characterization for `branchStatesOfAlphabet`. -/
@[simp]
theorem mem_branchStatesOfAlphabet_iff {P : ℕ} {𝒜 : Finset ℝ} (v : BranchState P) :
    v ∈ branchStatesOfAlphabet P 𝒜 ↔ v.amp ∈ 𝒜 := by
  simp only [branchStatesOfAlphabet_def, Finset.mem_image, Finset.mem_product, Finset.mem_univ,
    true_and, Prod.exists]
  exact ⟨by rintro ⟨_, a, ha, rfl⟩; exact ha, fun hv ↦ ⟨v.code, v.amp, hv, rfl⟩⟩

/-- Nonemptiness of `branchStatesOfAlphabet` when `P > 0` and `𝒜` is nonempty. -/
theorem branchStatesOfAlphabet_nonempty {P : ℕ} [NeZero P] {𝒜 : Finset ℝ}
    (h𝒜 : 𝒜.Nonempty) : (branchStatesOfAlphabet P 𝒜).Nonempty :=
  let ⟨a, ha⟩ := h𝒜; ⟨⟨0, a⟩, (mem_branchStatesOfAlphabet_iff _).mpr ha⟩

/-- Cardinality of `branchStatesOfAlphabet P 𝒜` equals `P * 𝒜.card`. -/
theorem card_branchStatesOfAlphabet (P : ℕ) (𝒜 : Finset ℝ) :
    (branchStatesOfAlphabet P 𝒜).card = P * 𝒜.card := by
  rw [branchStatesOfAlphabet_def, Finset.card_image_of_injective]
  · simp [Finset.card_product]
  · intro a b hab; exact Prod.ext (congrArg BranchState.code hab) (congrArg BranchState.amp hab)

private theorem noiselessBranchResponse_eq_noiselessDespreadResponse
    (G : ℕ) {Nr P : ℕ} (h : Fin Nr → ℂ) (v : BranchState P) (pQ : Fin P) :
    noiselessBranchResponse G h v = noiselessDespreadResponse G h v.code pQ v.amp 0 := by
  ext r p
  simp only [noiselessBranchResponse_apply, noiselessDespreadResponse_apply, stdBasisVec_apply,
    normBranchAmp_apply, div_eq_mul_inv]
  split_ifs <;> simp <;> ring

private theorem expandedGroupMetric_branch (H : ℝ) (G : ℕ) {P : ℕ} (z : Fin P → ℂ)
    (v : BranchState P) (pQ : Fin P) :
    expandedGroupMetric H G z ⟨v.code, pQ, v.amp, 0⟩ =
      branchMLMetric H G (fun p ↦ (z p).re) v.code v.amp := by
  simp [expandedGroupMetric_apply, branchMLMetric_apply]

/-- Frobenius-norm expansion for a single representative branch response:
`‖R_b - R̄_b(v)‖_F² = ‖R_b‖_F² + branchMLMetric (‖h‖₂²) G (Re(hᴴ R_b)) v.code v.amp`. -/
theorem branch_frobenius_norm_sq_eq_add_branchMLMetric (G : ℕ) {Nr P : ℕ} (hG : 0 < G)
    (h : Fin Nr → ℂ) (Rb : Matrix (Fin Nr) (Fin P) ℂ) (v : BranchState P) :
    ‖Rb - noiselessBranchResponse G h v‖ ^ 2 =
      ‖Rb‖ ^ 2 +
        branchMLMetric (mrcChannelGain h) G (fun p ↦ (matchedFilterOutput h Rb p).re)
          v.code v.amp := by
  have hobj :=
    groupMLObjective_eq_norm_sq_add_expandedGroupMetric G hG h Rb ⟨v.code, v.code, v.amp, 0⟩
  rwa [groupMLObjective_def, ← noiselessBranchResponse_eq_noiselessDespreadResponse G h v v.code,
    expandedGroupMetric_branch] at hobj

/-- Concrete single-branch ML/GD detector mapping channel `h` and branch observation `R_b`
to the greedy decision `(p̂, â) ∈ Fin P × 𝒜`. -/
def branchGDDetector (G : ℕ) (𝒜 : Finset ℝ) (h𝒜 : 𝒜.Nonempty) {Nr P : ℕ} [NeZero P]
    (h : Fin Nr → ℂ) (Rb : Matrix (Fin Nr) (Fin P) ℂ) : BranchState P :=
  let d := gdBranchDecision (mrcChannelGain h) G 𝒜 h𝒜 (fun p ↦ (matchedFilterOutput h Rb p).re)
  ⟨d.1, d.2⟩

/-- Definitional formula for `branchGDDetector`. -/
theorem branchGDDetector_def (G : ℕ) (𝒜 : Finset ℝ) (h𝒜 : 𝒜.Nonempty) {Nr P : ℕ} [NeZero P]
    (h : Fin Nr → ℂ) (Rb : Matrix (Fin Nr) (Fin P) ℂ) :
    branchGDDetector G 𝒜 h𝒜 h Rb =
      let d := gdBranchDecision (mrcChannelGain h) G 𝒜 h𝒜
        (fun p ↦ (matchedFilterOutput h Rb p).re)
      ⟨d.1, d.2⟩ := by rfl

/-- The output of `branchGDDetector` always lies in `branchStatesOfAlphabet P 𝒜`. -/
theorem branchGDDetector_mem (G : ℕ) (𝒜 : Finset ℝ) (h𝒜 : 𝒜.Nonempty) {Nr P : ℕ} [NeZero P]
    (h : Fin Nr → ℂ) (Rb : Matrix (Fin Nr) (Fin P) ℂ) :
    branchGDDetector G 𝒜 h𝒜 h Rb ∈ branchStatesOfAlphabet P 𝒜 := by
  have hgd := isGDBranchDecision_gdBranchDecision (mrcChannelGain h) G 𝒜 h𝒜
    (fun p ↦ (matchedFilterOutput h Rb p).re)
  rw [isGDBranchDecision_def, isNearestPamSlicer_def] at hgd
  exact (mem_branchStatesOfAlphabet_iff _).mpr hgd.2.1

/-- `branchGDDetector` minimizes `‖R_b - R̄_b(v')‖_F²` over `v' ∈ branchStatesOfAlphabet P 𝒜`
whenever `0 < G`, `IsSymmetricZeroFreeAlphabet 𝒜`, and `0 < ‖h‖₂²`. -/
theorem branchGDDetector_minimizes_frobenius {G Nr P : ℕ} [NeZero P] (hG : 0 < G)
    {𝒜 : Finset ℝ} (hA : IsSymmetricZeroFreeAlphabet 𝒜) {h : Fin Nr → ℂ}
    (hh : 0 < mrcChannelGain h) (Rb : Matrix (Fin Nr) (Fin P) ℂ)
    {v' : BranchState P} (hv' : v' ∈ branchStatesOfAlphabet P 𝒜) :
    ‖Rb - noiselessBranchResponse G h (branchGDDetector G 𝒜 hA.nonempty h Rb)‖ ^ 2 ≤
      ‖Rb - noiselessBranchResponse G h v'‖ ^ 2 := by
  have hgd := isGDBranchDecision_gdBranchDecision (mrcChannelGain h) G 𝒜 hA.nonempty
    (fun p ↦ (matchedFilterOutput h Rb p).re)
  have hml := (isGDBranchDecision_iff_isBranchMLMinimizer hh hG hA
    (fun p ↦ (matchedFilterOutput h Rb p).re) _ _).mp hgd
  rw [isBranchMLMinimizer_def] at hml
  rw [branch_frobenius_norm_sq_eq_add_branchMLMetric G hG h Rb,
    branch_frobenius_norm_sq_eq_add_branchMLMetric G hG h Rb, branchGDDetector_def]
  exact add_le_add le_rfl (hml.2 v'.code v'.amp ((mem_branchStatesOfAlphabet_iff _).mp hv'))

/-- Any erroneous decision `branchGDDetector ... = v'` on `R_b = R̄_b(v) + N_b` implies the
pairwise error event `pairwiseErrorEvent G h v v' N_b`. -/
theorem pairwiseErrorEvent_of_branchGDDetector_eq {G Nr P : ℕ} [NeZero P] (hG : 0 < G)
    {𝒜 : Finset ℝ} (hA : IsSymmetricZeroFreeAlphabet 𝒜) (h : Fin Nr → ℂ)
    (Nb : Matrix (Fin Nr) (Fin P) ℂ) {v v' : BranchState P}
    (hv : v ∈ branchStatesOfAlphabet P 𝒜)
    (hdet : branchGDDetector G 𝒜 hA.nonempty h (noiselessBranchResponse G h v + Nb) = v') :
    pairwiseErrorEvent G h v v' Nb := by
  rw [pairwiseErrorEvent_def]
  by_cases hh : mrcChannelGain h = 0
  · have hzero : ∀ r : Fin Nr, h r = 0 := fun r ↦ norm_eq_zero.mp (sq_eq_zero_iff.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg (‖h i‖)).mp hh r (Finset.mem_univ r)))
    have hr0 : ∀ w : BranchState P, noiselessBranchResponse G h w = 0 := fun w ↦ by
      ext r p; simp [noiselessBranchResponse_apply, hzero r]
    simp [hr0]
  · have hhpos : 0 < mrcChannelGain h := lt_of_le_of_ne (mrcChannelGain_nonneg h) (Ne.symm hh)
    have hmin := branchGDDetector_minimizes_frobenius hG hA hhpos
      (noiselessBranchResponse G h v + Nb) hv
    rw [hdet] at hmin; simpa using hmin

private theorem choose_eq_of_pred_eq {α : Type*} {P Q : α → Prop}
    (hP : ∃ x, P x) (hQ : ∃ x, Q x) (heq : ∀ x, P x ↔ Q x) :
    Classical.choose hP = Classical.choose hQ := by
  have : P = Q := funext fun x ↦ propext (heq x)
  subst this; rfl

private theorem measurableSet_preimage_singleton_of_opt {Ω ι : Type*} [MeasurableSpace Ω]
    (s : Finset ι) (f : Ω → ι → ℝ) (hf : ∀ i ∈ s, Measurable (fun ω ↦ f ω i)) (sel : Ω → ι)
    (hcongr : ∀ ω₁ ω₂, (∀ i ∈ s, (∀ j ∈ s, f ω₁ i ≤ f ω₁ j) ↔ (∀ j ∈ s, f ω₂ i ≤ f ω₂ j)) →
      sel ω₁ = sel ω₂) (q : ι) : MeasurableSet (sel ⁻¹' {q}) := by
  classical
  let optSet (ω : Ω) : Finset ι := s.filter fun i ↦ ∀ j ∈ s, f ω i ≤ f ω j
  have hcell : ∀ A : Finset ι, MeasurableSet {ω : Ω | optSet ω = A} := fun A ↦ by
    by_cases hsub : A ⊆ s
    · have heq : {ω : Ω | optSet ω = A} = (⋂ i ∈ A, ⋂ j ∈ s, {ω : Ω | f ω i ≤ f ω j}) ∩
          (⋂ i ∈ (s \ A), ⋃ j ∈ s, {ω : Ω | f ω j < f ω i}) := by
        ext ω
        simp only [Set.mem_ofPred_eq, Finset.ext_iff, Set.mem_inter_iff,
          Set.mem_iInter, Set.mem_iUnion, Finset.mem_sdiff]
        constructor
        · intro h
          refine ⟨fun i hi j hj ↦ (Finset.mem_filter.mp ((h i).mpr hi)).2 j hj, fun i hi ↦ ?_⟩
          have hnot : ¬ (i ∈ s ∧ ∀ j ∈ s, f ω i ≤ f ω j) := by
            simpa [optSet] using (h i).not.mpr hi.2
          push Not at hnot; obtain ⟨j, hj, hlt⟩ := hnot hi.1; exact ⟨j, hj, hlt⟩
        · rintro ⟨h1, h2⟩ i
          refine ⟨fun hmem ↦ ?_, fun hiA ↦ Finset.mem_filter.mpr ⟨hsub hiA, h1 i hiA⟩⟩
          rw [Finset.mem_filter] at hmem
          by_contra hiA; obtain ⟨j, hj, hlt⟩ := h2 i ⟨hmem.1, hiA⟩
          exact (not_le.mpr hlt) (hmem.2 j hj)
      rw [heq]
      exact (Finset.measurableSet_biInter A fun i hi ↦
          Finset.measurableSet_biInter s fun j hj ↦
            measurableSet_le (hf i (hsub hi)) (hf j hj)).inter
        (Finset.measurableSet_biInter (s \ A) fun i hi ↦
          Finset.measurableSet_biUnion s fun j hj ↦
            measurableSet_lt (hf j hj) (hf i (Finset.mem_sdiff.mp hi).1))
    · have hempty : {ω : Ω | optSet ω = A} = ∅ := by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        exact fun h ↦ hsub (h ▸ Finset.filter_subset _ _)
      rw [hempty]; exact MeasurableSet.empty
  have hpre : sel ⁻¹' {q} =
      ⋃ (A ∈ s.powerset) (_ : ∃ ω₀, optSet ω₀ = A ∧ sel ω₀ = q), {ω : Ω | optSet ω = A} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, Set.mem_ofPred_eq,
      Finset.mem_powerset]
    refine ⟨fun hω ↦ ⟨optSet ω, Finset.filter_subset _ _, ⟨ω, rfl, hω⟩, rfl⟩, ?_⟩
    rintro ⟨A, _, ⟨ω₀, hω₀, hq⟩, hω⟩
    exact (hcongr ω ω₀ fun i hi ↦ by
      simpa [optSet, hi] using Finset.ext_iff.mp (hω.trans hω₀.symm) i).trans hq
  rw [hpre]
  exact Finset.measurableSet_biUnion _ fun A _ ↦ MeasurableSet.iUnion fun _ ↦ hcell A

private theorem measurable_gdActiveIndex {P : ℕ} [NeZero P] :
    Measurable (gdActiveIndex (P := P)) := by
  classical
  have hsingle : ∀ q : Fin P, MeasurableSet (gdActiveIndex (P := P) ⁻¹' {q}) :=
    measurableSet_preimage_singleton_of_opt Finset.univ (fun (y : Fin P → ℝ) p ↦ -|y p|)
      (fun p _ ↦ (continuous_abs.measurable.comp (measurable_pi_apply p)).neg) gdActiveIndex
      (fun _ _ heq ↦ by
        simp only [gdActiveIndex_def]
        exact choose_eq_of_pred_eq _ _ fun p ↦
          and_congr_right fun hp ↦ by simpa [neg_le_neg_iff] using heq p hp)
  intro s _
  rw [show gdActiveIndex (P := P) ⁻¹' s =
      ⋃ q ∈ Finset.univ.filter (· ∈ s), gdActiveIndex (P := P) ⁻¹' {q} by ext y; simp]
  exact Finset.measurableSet_biUnion _ fun q _ ↦ hsingle q

private theorem measurable_nearestPamSlice (𝒜 : Finset ℝ) (h𝒜 : 𝒜.Nonempty) :
    Measurable (nearestPamSlice 𝒜 h𝒜) := by
  classical
  have hsingle : ∀ a : ℝ, MeasurableSet (nearestPamSlice 𝒜 h𝒜 ⁻¹' {a}) :=
    measurableSet_preimage_singleton_of_opt 𝒜 (fun x a ↦ |x - a|)
      (fun a _ ↦ continuous_abs.measurable.comp (measurable_id.sub_const a)) (nearestPamSlice 𝒜 h𝒜)
      (fun _ _ heq ↦ by
        simp only [nearestPamSlice_def]
        exact choose_eq_of_pred_eq _ _ fun a ↦ and_congr_right fun ha ↦ heq a ha)
  intro s _
  have hs : nearestPamSlice 𝒜 h𝒜 ⁻¹' s =
      ⋃ a ∈ 𝒜.filter (· ∈ s), nearestPamSlice 𝒜 h𝒜 ⁻¹' {a} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_iUnion, Finset.mem_filter, Set.mem_singleton_iff]
    refine ⟨fun hx ↦ ?_, fun ⟨_, ⟨_, has⟩, hxa⟩ ↦ hxa ▸ has⟩
    have hmem := isNearestPamSlicer_nearestPamSlice 𝒜 h𝒜 x
    rw [isNearestPamSlicer_def] at hmem
    exact ⟨nearestPamSlice 𝒜 h𝒜 x, ⟨hmem.1, hx⟩, rfl⟩
  rw [hs]; exact Finset.measurableSet_biUnion _ fun a _ ↦ hsingle a

private theorem measurable_branchGDDetector_components {G Nr P : ℕ} [NeZero P]
    (𝒜 : Finset ℝ) (h𝒜 : 𝒜.Nonempty) :
    Measurable (fun obs : (Fin Nr → ℂ) × (Fin Nr → Fin P → ℂ) ↦
        (branchGDDetector G 𝒜 h𝒜 obs.1 (Matrix.of obs.2)).code) ∧
      Measurable (fun obs : (Fin Nr → ℂ) × (Fin Nr → Fin P → ℂ) ↦
        (branchGDDetector G 𝒜 h𝒜 obs.1 (Matrix.of obs.2)).amp) := by
  have hH : Measurable (fun obs : (Fin Nr → ℂ) × (Fin Nr → Fin P → ℂ) ↦ mrcChannelGain obs.1) :=
    Finset.measurable_sum _ fun r _ ↦ Measurable.pow_const
      (continuous_norm.measurable.comp ((measurable_pi_apply r).comp measurable_fst)) 2
  have hy : Measurable (fun obs : (Fin Nr → ℂ) × (Fin Nr → Fin P → ℂ) ↦
      fun p : Fin P ↦ (matchedFilterOutput obs.1 (Matrix.of obs.2) p).re) := by
    refine Measurable.of_eval fun p ↦ Complex.continuous_re.measurable.comp ?_
    rw [show (fun obs : (Fin Nr → ℂ) × (Fin Nr → Fin P → ℂ) ↦
        matchedFilterOutput obs.1 (Matrix.of obs.2) p) =
        fun obs ↦ ∑ r : Fin Nr, star (obs.1 r) * obs.2 r p by
      ext obs; simp [matchedFilterOutput_apply]]
    refine Finset.measurable_sum _ fun r _ ↦ ?_
    have h1 : Measurable (fun obs : (Fin Nr → ℂ) × (Fin Nr → Fin P → ℂ) ↦ obs.1 r) :=
      (measurable_pi_apply r).comp measurable_fst
    have h2 : Measurable (fun obs : (Fin Nr → ℂ) × (Fin Nr → Fin P → ℂ) ↦ obs.2 r p) :=
      (measurable_pi_apply p).comp ((measurable_pi_apply r).comp measurable_snd)
    exact (continuous_star.measurable.comp h1).mul h2
  have hcode : Measurable (fun obs : (Fin Nr → ℂ) × (Fin Nr → Fin P → ℂ) ↦
      (branchGDDetector G 𝒜 h𝒜 obs.1 (Matrix.of obs.2)).code) := by
    rw [show (fun obs : (Fin Nr → ℂ) × (Fin Nr → Fin P → ℂ) ↦
        (branchGDDetector G 𝒜 h𝒜 obs.1 (Matrix.of obs.2)).code) =
        fun obs ↦ gdActiveIndex (fun p ↦ (matchedFilterOutput obs.1 (Matrix.of obs.2) p).re) by
      ext obs; simp [branchGDDetector_def, gdBranchDecision_def]]
    exact (measurable_gdActiveIndex (P := P)).comp hy
  refine ⟨hcode, ?_⟩
  have hidx : Measurable (fun obs : (Fin Nr → ℂ) × (Fin Nr → Fin P → ℂ) ↦ fun p : Fin P ↦
      Real.sqrt G * (matchedFilterOutput obs.1 (Matrix.of obs.2) p).re / mrcChannelGain obs.1) :=
    Measurable.of_eval fun p ↦ (measurable_const.mul ((measurable_pi_apply p).comp hy)).div hH
  have heval : Measurable (fun obs : (Fin Nr → ℂ) × (Fin Nr → Fin P → ℂ) ↦
      Real.sqrt G * (matchedFilterOutput obs.1 (Matrix.of obs.2) (gdActiveIndex
        (fun p ↦ (matchedFilterOutput obs.1 (Matrix.of obs.2) p).re))).re /
        mrcChannelGain obs.1) := by
    rw [show (fun obs : (Fin Nr → ℂ) × (Fin Nr → Fin P → ℂ) ↦
        Real.sqrt G * (matchedFilterOutput obs.1 (Matrix.of obs.2) (gdActiveIndex
          (fun p ↦ (matchedFilterOutput obs.1 (Matrix.of obs.2) p).re))).re /
          mrcChannelGain obs.1) = fun obs ↦ ∑ q : Fin P,
        if gdActiveIndex (fun p ↦ (matchedFilterOutput obs.1 (Matrix.of obs.2) p).re) = q then
          Real.sqrt G * (matchedFilterOutput obs.1 (Matrix.of obs.2) q).re / mrcChannelGain obs.1
        else 0 by ext obs; simp [Finset.sum_ite_eq]]
    refine Finset.measurable_sum _ fun q _ ↦ Measurable.ite
      (((measurable_gdActiveIndex (P := P)).comp hy) (measurableSet_singleton q))
      ((measurable_pi_apply q).comp hidx) measurable_const
  rw [show (fun obs : (Fin Nr → ℂ) × (Fin Nr → Fin P → ℂ) ↦
      (branchGDDetector G 𝒜 h𝒜 obs.1 (Matrix.of obs.2)).amp) =
      fun obs ↦ nearestPamSlice 𝒜 h𝒜
        (Real.sqrt G * (matchedFilterOutput obs.1 (Matrix.of obs.2) (gdActiveIndex
          (fun p ↦ (matchedFilterOutput obs.1 (Matrix.of obs.2) p).re))).re /
          mrcChannelGain obs.1) by ext obs; simp [branchGDDetector_def, gdBranchDecision_def]]
  exact (measurable_nearestPamSlice 𝒜 h𝒜).comp heval

/-- Any function post-composed with the concrete branch detector `branchGDDetector` is
measurable on channel-and-branch observations. -/
theorem measurable_comp_branchGDDetector {G Nr P : ℕ} [NeZero P]
    {𝒜 : Finset ℝ} (h𝒜 : 𝒜.Nonempty) {β : Type*} [MeasurableSpace β] (f : BranchState P → β) :
    Measurable (fun obs : (Fin Nr → ℂ) × (Fin Nr → Fin P → ℂ) ↦
      f (branchGDDetector G 𝒜 h𝒜 obs.1 (Matrix.of obs.2))) := by
  classical
  obtain ⟨hcode, hamp⟩ := measurable_branchGDDetector_components (G := G) (Nr := Nr) (P := P) 𝒜 h𝒜
  intro s _
  let det : (Fin Nr → ℂ) × (Fin Nr → Fin P → ℂ) → BranchState P :=
    fun obs ↦ branchGDDetector G 𝒜 h𝒜 obs.1 (Matrix.of obs.2)
  have hpre : (fun obs ↦ f (det obs)) ⁻¹' s =
      ⋃ w ∈ (branchStatesOfAlphabet P 𝒜).filter (fun w ↦ f w ∈ s),
        ((fun obs ↦ (det obs).code) ⁻¹' {w.code}) ∩ ((fun obs ↦ (det obs).amp) ⁻¹' {w.amp}) := by
    ext obs
    simp only [Set.mem_preimage, Set.mem_iUnion, Finset.mem_filter, Set.mem_inter_iff,
      Set.mem_singleton_iff]
    refine ⟨fun hobs ↦ ⟨det obs, ⟨branchGDDetector_mem G 𝒜 h𝒜 obs.1 (Matrix.of obs.2), hobs⟩,
      rfl, rfl⟩, ?_⟩
    rintro ⟨w, ⟨_, hws⟩, h1, h2⟩; rwa [BranchState.ext h1 h2]
  rw [hpre]
  exact Finset.measurableSet_biUnion _ fun w _ ↦
    (hcode (measurableSet_singleton w.code)).inter (hamp (measurableSet_singleton w.amp))

private theorem measurable_branchResidualNormSq (G Nr P_dim : ℕ) (w : BranchState P_dim) :
    Measurable (fun obs : (Fin Nr → ℂ) × (Fin Nr → Fin P_dim → ℂ) ↦
      ‖Matrix.of obs.2 - noiselessBranchResponse G obs.1 w‖ ^ 2) := by
  rw [show (fun obs : (Fin Nr → ℂ) × (Fin Nr → Fin P_dim → ℂ) ↦
      ‖Matrix.of obs.2 - noiselessBranchResponse G obs.1 w‖ ^ 2) =
      fun obs ↦ ∑ r : Fin Nr, ∑ p : Fin P_dim,
        Complex.normSq (obs.2 r p - noiselessBranchResponse G obs.1 w r p) by
    ext obs; simp [Matrix.frobenius_norm_sq_eq_sum_normSq]]
  refine Finset.measurable_sum _ fun r _ ↦ Finset.measurable_sum _ fun p _ ↦
    Complex.continuous_normSq.measurable.comp ?_
  rw [show (fun obs : (Fin Nr → ℂ) × (Fin Nr → Fin P_dim → ℂ) ↦
      obs.2 r p - noiselessBranchResponse G obs.1 w r p) =
      fun obs ↦ obs.2 r p -
        obs.1 r * (((normBranchAmp G w : ℝ) : ℂ) * if p = w.code then 1 else 0) by
    ext obs; simp [noiselessBranchResponse_apply]]
  have h1 : Measurable (fun obs : (Fin Nr → ℂ) × (Fin Nr → Fin P_dim → ℂ) ↦ obs.1 r) :=
    (measurable_pi_apply r).comp measurable_fst
  have h2 : Measurable (fun obs : (Fin Nr → ℂ) × (Fin Nr → Fin P_dim → ℂ) ↦ obs.2 r p) :=
    (measurable_pi_apply p).comp ((measurable_pi_apply r).comp measurable_snd)
  exact h2.sub (h1.mul_const _)

/-- Received channel-and-branch observation `(h, R_b)` for transmitted branch state `v`. -/
@[nolint defsWithUnderscore] def branchObservation {Ωh Ωn : Type*} (G Nr P_dim : ℕ)
    (h : Ωh → Fin Nr → ℂ) (Nb : Ωn → (Fin Nr × Fin P_dim) → ℂ)
    (v : BranchState P_dim) (ω : Ωh × Ωn) : (Fin Nr → ℂ) × (Fin Nr → Fin P_dim → ℂ) :=
  (h ω.1, fun r p ↦ noiselessBranchResponse G (h ω.1) v r p + Nb ω.2 (r, p))

/-- Definitional formula for `branchObservation`. -/
theorem branchObservation_def {Ωh Ωn : Type*} (G Nr P_dim : ℕ)
    (h : Ωh → Fin Nr → ℂ) (Nb : Ωn → (Fin Nr × Fin P_dim) → ℂ)
    (v : BranchState P_dim) (ω : Ωh × Ωn) :
    branchObservation G Nr P_dim h Nb v ω =
      (h ω.1, fun r p ↦ noiselessBranchResponse G (h ω.1) v r p + Nb ω.2 (r, p)) := by rfl

private theorem measurable_branchObservation {Ωh Ωn : Type*} [MeasurableSpace Ωh]
    [MeasurableSpace Ωn] (G Nr P_dim : ℕ) {h : Ωh → Fin Nr → ℂ} (hm_h : Measurable h)
    {Nb : Ωn → (Fin Nr × Fin P_dim) → ℂ} (hm_Nb : Measurable Nb) (v : BranchState P_dim) :
    Measurable (branchObservation G Nr P_dim h Nb v) := by
  refine Measurable.prodMk (hm_h.comp measurable_fst)
    (Measurable.of_eval fun r ↦ Measurable.of_eval fun p ↦ ?_)
  rw [show (fun ω : Ωh × Ωn ↦ noiselessBranchResponse G (h ω.1) v r p + Nb ω.2 (r, p)) =
      fun ω ↦ h ω.1 r * (((normBranchAmp G v : ℝ) : ℂ) * if p = v.code then 1 else 0) +
        Nb ω.2 (r, p) by ext ω; simp [noiselessBranchResponse_apply]]
  exact (((measurable_pi_apply r).comp (hm_h.comp measurable_fst)).mul_const _).add
    ((measurable_pi_apply (r, p)).comp (hm_Nb.comp measurable_snd))

/-- **Unconditional PEP on a joint fading-and-noise product space**: when `h` and `N_b` are
independent (`P_h × P_n`), `N_b ~ 𝒞𝒩(0, N₀ I)`, and `‖h‖₂² > 0` almost surely, Fubini/Tonelli
integration of `conditional_pep_eq_gaussianQ` yields
`(P_h × P_n)(ℰ_{v → v'}) = 𝔼_h[Q(√(‖h‖₂² d_{v, v'}^2 / (2 N₀)))]`. -/
theorem prod_measureReal_pairwiseErrorEvent_eq_unconditionalPEP
    {Ωh Ωn : Type*} [MeasurableSpace Ωh] [MeasurableSpace Ωn]
    {Ph : Measure Ωh} {Pn : Measure Ωn} [IsProbabilityMeasure Pn]
    {G Nr P_dim : ℕ} {h : Ωh → Fin Nr → ℂ} (hm_h : Measurable h)
    (hh_pos : ∀ᵐ ωh ∂Ph, 0 < mrcChannelGain (h ωh))
    {v v' : BranchState P_dim} (hd : 0 < branchSquaredDistance G v v')
    {N0 : ℝ} (hN0 : 0 < N0)
    {Nb : Ωn → (Fin Nr × Fin P_dim) → ℂ} (hm_Nb : Measurable Nb)
    (hNb : HasLaw Nb
      (TauCeti.Probability.properComplexGaussianMeasure 0
        ((N0 : ℂ) • (1 : Matrix (Fin Nr × Fin P_dim) (Fin Nr × Fin P_dim) ℂ))) Pn) :
    (Ph.prod Pn).real
        {ω : Ωh × Ωn |
          pairwiseErrorEvent G (h ω.1) v v' (Matrix.of fun r p ↦ Nb ω.2 (r, p))} =
      unconditionalPEP (fun ωh ↦ mrcChannelGain (h ωh)) Ph N0 (branchSquaredDistance G v v') := by
  let S : Set (Ωh × Ωn) :=
    {ω : Ωh × Ωn | pairwiseErrorEvent G (h ω.1) v v' (Matrix.of fun r p ↦ Nb ω.2 (r, p))}
  have hS_meas : MeasurableSet S := by
    have hS_eq : S = branchObservation G Nr P_dim h Nb v ⁻¹'
        {obs | ‖Matrix.of obs.2 - noiselessBranchResponse G obs.1 v'‖ ^ 2 ≤
          ‖Matrix.of obs.2 - noiselessBranchResponse G obs.1 v‖ ^ 2} := by
      ext ω
      simp only [S, branchObservation_def, Set.mem_preimage, Set.mem_ofPred_eq,
        pairwiseErrorEvent_def]
      have hmat : Matrix.of (fun r p ↦ noiselessBranchResponse G (h ω.1) v r p + Nb ω.2 (r, p)) =
          noiselessBranchResponse G (h ω.1) v + Matrix.of fun r p ↦ Nb ω.2 (r, p) := by
        ext r p; simp
      rw [hmat, add_sub_cancel_left]
    rw [hS_eq]
    exact (measurable_branchObservation G Nr P_dim hm_h hm_Nb v)
      (measurableSet_le (measurable_branchResidualNormSq G Nr P_dim v')
        (measurable_branchResidualNormSq G Nr P_dim v))
  rw [measureReal_def, Measure.prod_apply hS_meas,
    ← integral_toReal (measurable_measure_prodMk_left hS_meas).aemeasurable
      (Filter.Eventually.of_forall fun _ ↦ measure_lt_top Pn _), unconditionalPEP_def]
  refine integral_congr_ae ?_
  filter_upwards [hh_pos] with ωh hωh
  exact conditional_pep_eq_gaussianQ hN0 hωh hd hNb

/-- Under Rayleigh fading `h ~ 𝒞𝒩(0, I_{N_r})` (`N_r > 0`), `mrcChannelGain h > 0`
almost surely. -/
theorem ae_mrcChannelGain_pos_rayleigh {Ωh : Type*} [MeasurableSpace Ωh] {Ph : Measure Ωh}
    {Nr : ℕ} (hNr : 0 < Nr) {h : Ωh → Fin Nr → ℂ}
    (hh : HasLaw h
      (TauCeti.Probability.properComplexGaussianMeasure
        (0 : Fin Nr → ℂ) (1 : Matrix (Fin Nr) (Fin Nr) ℂ)) Ph) :
    ∀ᵐ ωh ∂Ph, 0 < mrcChannelGain (h ωh) := by
  have hgain := hasLaw_mrcChannelGain_rayleigh hNr hh
  exact ae_of_ae_map hgain.aemeasurable
    (by rw [hgain.map_eq]; exact TauCeti.Probability.ae_pos_gammaMeasure (Nr : ℝ) 1)

/-- Under independent Nakagami-$m$ fading (`m > 0`, `N_r > 0`), `mrcChannelGain h > 0`
almost surely. -/
theorem ae_mrcChannelGain_pos_nakagami {Ωh : Type*} [MeasurableSpace Ωh] {Ph : Measure Ωh}
    {m : ℝ} (hm : 0 < m) {Nr : ℕ} (hNr : 0 < Nr) {h : Ωh → Fin Nr → ℂ}
    (hindep : iIndepFun (fun r ω ↦ ‖h ω r‖) Ph)
    (hlaw : ∀ r : Fin Nr, HasLaw (fun ω ↦ ‖h ω r‖) (TauCeti.Probability.nakagamiMeasure m 1) Ph) :
    ∀ᵐ ωh ∂Ph, 0 < mrcChannelGain (h ωh) := by
  have hgain := hasLaw_mrcChannelGain_nakagami hm hNr hindep hlaw
  exact ae_of_ae_map hgain.aemeasurable
    (by rw [hgain.map_eq]; exact TauCeti.Probability.ae_pos_gammaMeasure (m * Nr) m)

/-- Under AWGN (`N_r > 0`, `|h_r| = 1`), `mrcChannelGain h > 0` everywhere. -/
theorem ae_mrcChannelGain_pos_awgn {Ωh : Type*} [MeasurableSpace Ωh] {Ph : Measure Ωh}
    {Nr : ℕ} (hNr : 0 < Nr) {h : Ωh → Fin Nr → ℂ}
    (hawgn : ∀ ωh (r : Fin Nr), ‖h ωh r‖ = 1) :
    ∀ᵐ ωh ∂Ph, 0 < mrcChannelGain (h ωh) :=
  Filter.Eventually.of_forall fun ωh ↦ by
    rw [mrcChannelGain_awgn (hawgn ωh)]; exact Nat.cast_pos.mpr hNr

/-- **Fading-averaged full-pair BER union bound (`CGIM.tex` Eq. (16))**: on the joint
fading-and-noise product probability space `P_h × P_n`, the exact branch BER of the concrete
ML/GD branch detector `branchGDDetector` satisfies the bit-weighted full-pair union bound in
terms of `unconditionalPEP`, derived from `conditional_pep_eq_gaussianQ` via Fubini/Tonelli. -/
theorem branchBER_le_fading_unionBound
    {Ωh Ωn : Type*} [MeasurableSpace Ωh] [MeasurableSpace Ωn]
    {Ph : Measure Ωh} {Pn : Measure Ωn} [IsProbabilityMeasure Ph] [IsProbabilityMeasure Pn]
    {G Nr P_dim bbr : ℕ} (hG : 0 < G) [NeZero P_dim]
    {𝒜 : Finset ℝ} (hA : IsSymmetricZeroFreeAlphabet 𝒜)
    (label : BranchState P_dim → (Fin bbr → Bool))
    {h : Ωh → Fin Nr → ℂ} (hm_h : Measurable h) (hh_pos : ∀ᵐ ωh ∂Ph, 0 < mrcChannelGain (h ωh))
    {N0 : ℝ} (hN0 : 0 < N0) {Nb : Ωn → (Fin Nr × Fin P_dim) → ℂ} (hm_Nb : Measurable Nb)
    (hNb : HasLaw Nb
      (TauCeti.Probability.properComplexGaussianMeasure 0
        ((N0 : ℂ) • (1 : Matrix (Fin Nr × Fin P_dim) (Fin Nr × Fin P_dim) ℂ))) Pn) :
    branchBER (branchStatesOfAlphabet P_dim 𝒜) label
        (fun v ↦ (Ph.prod Pn).map (branchObservation G Nr P_dim h Nb v))
        (fun obs ↦ branchGDDetector G 𝒜 hA.nonempty obs.1 (Matrix.of obs.2)) ≤
      branchBERUnionBound (branchStatesOfAlphabet P_dim 𝒜) label
        (fun v v' ↦ unconditionalPEP (fun ωh ↦ mrcChannelGain (h ωh)) Ph N0
          (branchSquaredDistance G v v')) := by
  let states := branchStatesOfAlphabet P_dim 𝒜
  let P_tx : BranchState P_dim → Measure ((Fin Nr → ℂ) × (Fin Nr → Fin P_dim → ℂ)) :=
    fun v ↦ (Ph.prod Pn).map (branchObservation G Nr P_dim h Nb v)
  let det : (Fin Nr → ℂ) × (Fin Nr → Fin P_dim → ℂ) → BranchState P_dim :=
    fun obs ↦ branchGDDetector G 𝒜 hA.nonempty obs.1 (Matrix.of obs.2)
  let E : BranchState P_dim → BranchState P_dim →
      Set ((Fin Nr → ℂ) × (Fin Nr → Fin P_dim → ℂ)) :=
    fun v v' ↦
      {obs | ‖Matrix.of obs.2 - noiselessBranchResponse G obs.1 v'‖ ^ 2 ≤
        ‖Matrix.of obs.2 - noiselessBranchResponse G obs.1 v‖ ^ 2}
  have hprob : ∀ v, IsProbabilityMeasure (P_tx v) := fun v ↦
    ⟨by rw [Measure.map_apply (measurable_branchObservation G Nr P_dim hm_h hm_Nb v)
      MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hdet_mem : ∀ obs, det obs ∈ states :=
    fun obs ↦ branchGDDetector_mem G 𝒜 hA.nonempty obs.1 (Matrix.of obs.2)
  have hE_meas : ∀ v ∈ states, ∀ v' ∈ states, v' ≠ v → MeasurableSet (E v v') :=
    fun _ _ _ _ _ ↦ measurableSet_le
      (measurable_branchResidualNormSq G Nr P_dim _) (measurable_branchResidualNormSq G Nr P_dim _)
  have hdet_err : ∀ v ∈ states, ∀ v' ∈ states, v' ≠ v → ∀ obs, det obs = v' → obs ∈ E v v' := by
    intro v hv v' _ _ obs hobs
    dsimp only [E, Set.mem_ofPred_eq]
    have hpw := pairwiseErrorEvent_of_branchGDDetector_eq hG hA obs.1
      (Matrix.of obs.2 - noiselessBranchResponse G obs.1 v) hv (v' := v')
      (by
        rw [show noiselessBranchResponse G obs.1 v +
            (Matrix.of obs.2 - noiselessBranchResponse G obs.1 v) = Matrix.of obs.2 by
          ext r p; simp]
        exact hobs)
    simpa [pairwiseErrorEvent_def] using hpw
  have hint : ∀ v ∈ states,
      Integrable (fun obs ↦ (hammingDist (label v) (label (det obs)) : ℝ)) (P_tx v) := by
    intro v _
    refine Integrable.of_bound (measurable_comp_branchGDDetector (G := G) (Nr := Nr) hA.nonempty
      fun w ↦ (hammingDist (label v) (label w) : ℝ)).aestronglyMeasurable bbr ?_
    refine Filter.Eventually.of_forall fun obs ↦ ?_
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast (by simpa using (hammingDist_le_card_fintype :
      hammingDist (label v) (label (det obs)) ≤ Fintype.card (Fin bbr)) :
      hammingDist (label v) (label (det obs)) ≤ bbr)
  have hpep : ∀ v ∈ states, ∀ v' ∈ states, v' ≠ v →
      (P_tx v).real (E v v') =
        unconditionalPEP (fun ωh ↦ mrcChannelGain (h ωh)) Ph N0 (branchSquaredDistance G v v') := by
    intro v hv v' hv' hne
    have hv_amp : v.amp ≠ 0 :=
      fun h0 ↦ hA.zero_notMem (h0 ▸ (mem_branchStatesOfAlphabet_iff _).mp hv)
    have hd : 0 < branchSquaredDistance G v v' := branchSquaredDistance_pos_of_ne hG hne.symm hv_amp
    have hE_pre : branchObservation G Nr P_dim h Nb v ⁻¹' E v v' =
        {ω : Ωh × Ωn |
          pairwiseErrorEvent G (h ω.1) v v' (Matrix.of fun r p ↦ Nb ω.2 (r, p))} := by
      ext ω
      simp only [Set.mem_preimage, E, Set.mem_ofPred_eq, pairwiseErrorEvent_def,
        branchObservation_def]
      rw [show Matrix.of (fun r p ↦ noiselessBranchResponse G (h ω.1) v r p + Nb ω.2 (r, p)) =
          noiselessBranchResponse G (h ω.1) v + Matrix.of fun r p ↦ Nb ω.2 (r, p) by ext r p; simp,
        add_sub_cancel_left]
    rw [show P_tx v = (Ph.prod Pn).map (branchObservation G Nr P_dim h Nb v) from rfl,
      measureReal_def, Measure.map_apply (measurable_branchObservation G Nr P_dim hm_h hm_Nb v)
      (hE_meas v hv v' hv' hne), ← measureReal_def, hE_pre]
    exact prod_measureReal_pairwiseErrorEvent_eq_unconditionalPEP hm_h hh_pos hd hN0 hm_Nb hNb
  exact (branchBER_le_unionBound states label P_tx det hdet_mem E hE_meas hdet_err hint).trans
    (branchBERUnionBound_mono states label fun v hv v' hv' hne ↦ (hpep v hv v' hv' hne).le)

/-! ### Section VI Equal-Rate Benchmark Configurations -/

/-- Canonical branch state `(p, unitEnergyPamLevels kQ i)` indexed by `(p, i)`. -/
def branchStateOfIndex (kP kQ : ℕ) (pi : Fin (2 ^ kP) × Fin (2 ^ kQ)) : BranchState (2 ^ kP) :=
  ⟨pi.1, unitEnergyPamLevels kQ pi.2⟩

/-- Definitional formula for `branchStateOfIndex`. -/
theorem branchStateOfIndex_def (kP kQ : ℕ) (pi : Fin (2 ^ kP) × Fin (2 ^ kQ)) :
    branchStateOfIndex kP kQ pi = ⟨pi.1, unitEnergyPamLevels kQ pi.2⟩ := by rfl

/-- Injectivity of `branchStateOfIndex` for `kQ ≥ 1`. -/
theorem injective_branchStateOfIndex {kP kQ : ℕ} (hkQ : 1 ≤ kQ) :
    Function.Injective (branchStateOfIndex kP kQ) := by
  intro a b hab
  exact Prod.ext (congrArg BranchState.code hab)
    (unitEnergyPamLevels_injective hkQ (congrArg BranchState.amp hab))

/-- Canonical branch-state constellation of size `Q_br = 2^{kP + kQ}` formed by `2^{kP}` codes
and the unit-energy `2^{kQ}`-PAM alphabet. -/
def canonicalBranchStates (kP kQ : ℕ) : Finset (BranchState (2 ^ kP)) :=
  Finset.univ.image (branchStateOfIndex kP kQ)

/-- Cardinality of `canonicalBranchStates kP kQ` equals `2 ^ (kP + kQ)` for `kQ ≥ 1`. -/
theorem card_canonicalBranchStates {kP kQ : ℕ} (hkQ : 1 ≤ kQ) :
    (canonicalBranchStates kP kQ).card = 2 ^ (kP + kQ) := by
  dsimp only [canonicalBranchStates]
  rw [Finset.card_image_of_injective _ (injective_branchStateOfIndex hkQ),
    Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, ← pow_add]

/-- Gray-coded `(kP + kQ)`-bit branch label concatenating the code-index Gray label and the
PAM-amplitude Gray label. -/
def grayBranchLabel (kP kQ : ℕ) (pi : Fin (2 ^ kP) × Fin (2 ^ kQ)) : Fin (kP + kQ) → Bool :=
  fun j ↦
    if hj : j.1 < kP then
      grayCodeBits kP pi.1 ⟨j.1, hj⟩
    else
      grayCodeBits kQ pi.2 ⟨j.1 - kP, by omega⟩

/-- Injectivity of the joint Gray branch labeling `grayBranchLabel kP kQ`. -/
theorem injective_grayBranchLabel (kP kQ : ℕ) :
    Function.Injective (grayBranchLabel kP kQ) := by
  intro a b hab
  have h1 : grayCodeBits kP a.1 = grayCodeBits kP b.1 := by
    ext ⟨j, hj⟩
    have h := congrFun hab ⟨j, by omega⟩
    simpa [grayBranchLabel, hj] using h
  have h2 : grayCodeBits kQ a.2 = grayCodeBits kQ b.2 := by
    ext ⟨j, hj⟩
    have h := congrFun hab ⟨kP + j, by omega⟩
    have hnot : ¬ kP + j < kP := by omega
    simpa [grayBranchLabel, hnot] using h
  exact Prod.ext (injective_grayCodeBits kP h1) (injective_grayCodeBits kQ h2)

/-- Section VI equal-rate benchmark Hadamard code banks (`L = 8`, `G * P = 8`) for
GCIM `(1, 8, 1024)`, QCIM `(2, 4, 16)`, and CGIM `(4, 2, 4)`. -/
theorem benchmark_hadamardCodeBanks_valid :
    IsHadamardCodeBank (hadamardCodeBank 3 1 8 (by decide)) ∧
      IsHadamardCodeBank (hadamardCodeBank 3 2 4 (by decide)) ∧
      IsHadamardCodeBank (hadamardCodeBank 3 4 2 (by decide)) :=
  ⟨isHadamardCodeBank_hadamardCodeBank 3 1 8 (by decide),
    isHadamardCodeBank_hadamardCodeBank 3 2 4 (by decide),
    isHadamardCodeBank_hadamardCodeBank 3 4 2 (by decide)⟩

/-- Section VI branch state counts `Q_br = P √M` (`256` for GCIM, `16` for QCIM, `4` for CGIM)
and symmetric zero-free PAM alphabets for `B = 16` bits per block. -/
theorem benchmark_branchConstellations :
    (canonicalBranchStates 3 5).card = 256 ∧
      (canonicalBranchStates 2 2).card = 16 ∧
      (canonicalBranchStates 1 1).card = 4 ∧
      IsSymmetricZeroFreeAlphabet (unitEnergyPamAlphabet 5) ∧
      IsSymmetricZeroFreeAlphabet (unitEnergyPamAlphabet 2) ∧
      IsSymmetricZeroFreeAlphabet (unitEnergyPamAlphabet 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using card_canonicalBranchStates (kP := 3) (kQ := 5) (by decide)
  · simpa using card_canonicalBranchStates (kP := 2) (kQ := 2) (by decide)
  · simpa using card_canonicalBranchStates (kP := 1) (kQ := 1) (by decide)
  · exact isSymmetricZeroFreeAlphabet_unitEnergyPamAlphabet (by decide)
  · exact isSymmetricZeroFreeAlphabet_unitEnergyPamAlphabet (by decide)
  · exact isSymmetricZeroFreeAlphabet_unitEnergyPamAlphabet (by decide)

/-- Minimum squared branch distance in the Section VI CGIM `(G, P, M) = (4, 2, 4)` configuration:
every distinct pair of branch states `v ≠ v'` in `canonicalBranchStates 1 1` satisfies
`1 / 4 ≤ branchSquaredDistance 4 v v'`. -/
theorem cgim_benchmark_branchSquaredDistance_ge {v v' : BranchState 2}
    (hv : v ∈ canonicalBranchStates 1 1) (hv' : v' ∈ canonicalBranchStates 1 1)
    (hne : v ≠ v') :
    (1 / 4 : ℝ) ≤ branchSquaredDistance 4 v v' := by
  dsimp only [canonicalBranchStates] at hv hv'
  simp only [Finset.mem_image, Finset.mem_univ, true_and] at hv hv'
  obtain ⟨⟨p, i⟩, rfl⟩ := hv
  obtain ⟨⟨p', i'⟩, rfl⟩ := hv'
  have hsq4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsq2 : Real.sqrt (3 / (2 * (4 - 1))) = 1 / Real.sqrt 2 := by
    have hrew : (3 : ℝ) / (2 * (4 - 1)) = (1 / Real.sqrt 2) ^ 2 := by
      rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]; norm_num
    rw [hrew, Real.sqrt_sq (by positivity)]
  have hsq_two : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hamp_sq : ∀ (q : Fin 2) (j : Fin 2),
      normBranchAmp 4 (branchStateOfIndex 1 1 (q, j)) ^ 2 = 1 / 8 := by
    intro q j
    fin_cases j
    · simp only [branchStateOfIndex_def, normBranchAmp_apply, unitEnergyPamLevels_apply,
        pow_one, Nat.cast_ofNat, hsq4, hsq2, Fin.zero_eta, Fin.val_zero, Nat.cast_zero]
      calc
        (1 / Real.sqrt 2 * (2 * 0 + 1 - 2) / 2) ^ 2 = 1 / (4 * Real.sqrt 2 ^ 2) := by ring
        _ = 1 / 8 := by rw [hsq_two]; norm_num
    · simp only [branchStateOfIndex_def, normBranchAmp_apply, unitEnergyPamLevels_apply,
        pow_one, Nat.cast_ofNat, hsq4, hsq2, Fin.mk_one, Fin.val_one, Nat.cast_one]
      calc
        (1 / Real.sqrt 2 * (2 * 1 + 1 - 2) / 2) ^ 2 = 1 / (4 * Real.sqrt 2 ^ 2) := by ring
        _ = 1 / 8 := by rw [hsq_two]; norm_num
  by_cases hcode : p = p'
  · subst hcode
    rw [branchSquaredDistance_of_eq 4
      (by rfl : (branchStateOfIndex 1 1 (p, i)).code = (branchStateOfIndex 1 1 (p, i')).code)]
    have hi : i ≠ i' := fun h ↦ hne (by rw [h])
    fin_cases i <;> fin_cases i'
    · exact absurd rfl hi
    · simp only [branchStateOfIndex_def, normBranchAmp_apply, unitEnergyPamLevels_apply,
        pow_one, Nat.cast_ofNat, hsq4, hsq2, Fin.zero_eta, Fin.val_zero, Fin.mk_one, Fin.val_one,
        Nat.cast_zero, Nat.cast_one]
      calc
        (1 / Real.sqrt 2 * (2 * 0 + 1 - 2) / 2 - 1 / Real.sqrt 2 * (2 * 1 + 1 - 2) / 2) ^ 2
            = 1 / Real.sqrt 2 ^ 2 := by ring
        _ = 1 / 2 := by rw [hsq_two]
        _ ≥ 1 / 4 := by norm_num
    · simp only [branchStateOfIndex_def, normBranchAmp_apply, unitEnergyPamLevels_apply,
        pow_one, Nat.cast_ofNat, hsq4, hsq2, Fin.zero_eta, Fin.val_zero, Fin.mk_one, Fin.val_one,
        Nat.cast_zero, Nat.cast_one]
      calc
        (1 / Real.sqrt 2 * (2 * 1 + 1 - 2) / 2 - 1 / Real.sqrt 2 * (2 * 0 + 1 - 2) / 2) ^ 2
            = 1 / Real.sqrt 2 ^ 2 := by ring
        _ = 1 / 2 := by rw [hsq_two]
        _ ≥ 1 / 4 := by norm_num
    · exact absurd rfl hi
  · rw [branchSquaredDistance_of_ne 4 hcode]
    linarith [hamp_sq p i, hamp_sq p' i']

/-- Section VI diversity orders for `N_r ∈ {1, 3, 5}` under Nakagami-$m$ fading at `m = 2`
(`2 N_r ∈ {2, 6, 10}`), instantiated via the Nakagami-$m$ diversity-order upper bound. -/
theorem nakagami_m2_diversity_benchmarks {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Nr : ℕ} (hNr : Nr = 1 ∨ Nr = 3 ∨ Nr = 5)
    {h : Ω → Fin Nr → ℂ} (hindep : iIndepFun (fun r ω ↦ ‖h ω r‖) P)
    (hlaw : ∀ r : Fin Nr, HasLaw (fun ω ↦ ‖h ω r‖) (TauCeti.Probability.nakagamiMeasure 2 1) P)
    {N0 dsq : ℝ} (hN0 : 0 < N0) (hdsq : 0 ≤ dsq) :
    unconditionalPEP (fun ω ↦ mrcChannelGain (h ω)) P N0 dsq ≤
      (1 / 2 : ℝ) * (1 + dsq / (8 * N0)) ^ (-((2 * Nr : ℕ) : ℝ)) ∧
      (2 * Nr = 2 ∨ 2 * Nr = 6 ∨ 2 * Nr = 10) := by
  have hNr_pos : 0 < Nr := by omega
  have hle := unconditionalPEP_nakagami_le (by norm_num : (0 : ℝ) < 2) hNr_pos hindep hlaw hN0 hdsq
  refine ⟨?_, by omega⟩
  have hcast : ((2 * Nr : ℕ) : ℝ) = 2 * (Nr : ℝ) := by push_cast; ring
  rw [hcast]
  convert hle using 3
  ring

end Papers.arxiv_2608_24642

attribute [nolint defsWithUnderscore] Papers.arxiv_2608_24642.instDecidableEqBranchState
  Papers.arxiv_2608_24642.BranchState.code Papers.arxiv_2608_24642.BranchState.amp
  Papers.arxiv_2608_24642.instDecidableEqBranchState.decEq
  Papers.arxiv_2608_24642.normBranchAmp Papers.arxiv_2608_24642.noiselessBranchResponse
  Papers.arxiv_2608_24642.branchSquaredDistance Papers.arxiv_2608_24642.pairwiseErrorEvent
  Papers.arxiv_2608_24642.mrcChannelGain Papers.arxiv_2608_24642.unconditionalPEP
  Papers.arxiv_2608_24642.twoExpPEPApprox Papers.arxiv_2608_24642.branchBERUnionBound
  Papers.arxiv_2608_24642.branchStatesOfAlphabet Papers.arxiv_2608_24642.branchGDDetector
  Papers.arxiv_2608_24642.grayBranchLabel Papers.arxiv_2608_24642.branchStateOfIndex
  Papers.arxiv_2608_24642.canonicalBranchStates

end
