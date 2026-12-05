module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abraham Orinda, Geoffrey Mboya, Arvince
   Ogendi, "Hom--Lie Algebras and Explicit MSS Partition Bounds for $(6,3)$ Biangular Frames",
   arXiv:2609.00215, https://arxiv.org/abs/2609.00215. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_00215.Defs

import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Tight Frame Identities, Non-Vacuity Witnesses, and Graph Refutations

Formalizes the frame-operator and Gram-matrix identities (`HomLieMSS.tex:96-112`), explicit
non-vacuity witnesses for `(6, 3)` biangular tight frames (including a real-Gram witness and a
mutually unbiased bases witness), counterexamples showing Parseval/tight frames need not have
constant vector norms without an equal-norm hypothesis, and standard-Lean-axioms disproofs of the
strongly regular graph, Figure 1 (`fig:srg`), and `(1/2, 1/4)` angle claims
(`HomLieMSS.tex:130-202`).
-/

public section
noncomputable section

open scoped InnerProductSpace InnerProduct

namespace Papers.arxiv_2609_00215

/-! ### Tight Frame and Gram Matrix Identities -/

private theorem frameOperator_eq_smul_id_iff_sum_norm_inner_sq
    {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {A : ℝ} (Φ : ι → E) :
    TauCeti.frameOperator ℂ Φ = (A : ℂ) • (LinearMap.id : E →ₗ[ℂ] E) ↔
      ∀ x : E, ∑ i : ι, ‖⟪Φ i, x⟫_ℂ‖ ^ 2 = A * ‖x‖ ^ 2 := by
  constructor
  · intro h x
    have hr := TauCeti.re_inner_frameOperator_apply_self (𝕜 := ℂ) Φ x
    rw [h, LinearMap.smul_apply, LinearMap.id_apply, inner_smul_left,
      Complex.conj_ofReal, inner_self_eq_norm_sq_to_K] at hr
    rw [← hr]
    change ((((A : ℂ) * ((‖x‖ : ℂ) ^ 2)).re)) = A * ‖x‖ ^ 2
    simp only [sq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
    ring
  · intro h
    let T : E →ₗ[ℂ] E := TauCeti.frameOperator ℂ Φ - (A : ℂ) • LinearMap.id
    have hsym : T.IsSymmetric := fun x y => by
      simp only [T, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
        inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
        Complex.conj_ofReal]
      rw [TauCeti.isSymmetric_frameOperator Φ x y]
    have hzero : ∀ x : E, ⟪T x, x⟫_ℂ = 0 := fun x => by
      have hre : (⟪T x, x⟫_ℂ).re = 0 := by
        have hr : (⟪TauCeti.frameOperator ℂ Φ x, x⟫_ℂ).re = ∑ i : ι, ‖⟪Φ i, x⟫_ℂ‖ ^ 2 :=
          TauCeti.re_inner_frameOperator_apply_self (𝕜 := ℂ) Φ x
        have hs : (⟪x, x⟫_ℂ).re = ‖x‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) x
        simp only [T, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
          inner_sub_left, inner_smul_left, Complex.conj_ofReal, Complex.sub_re,
          Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
        rw [hr, hs, h x]
        ring
      have him : (⟪T x, x⟫_ℂ).im = 0 := by
        have hc : starRingEnd ℂ ⟪T x, x⟫_ℂ = ⟪T x, x⟫_ℂ := by
          rw [inner_conj_symm, hsym x x]
        have hci := congrArg Complex.im hc
        simp only [Complex.conj_im] at hci
        linarith
      exact Complex.ext hre him
    exact sub_eq_zero.mp ((inner_map_self_eq_zero T).mp hzero)

/-- Quadratic characterization of an `(M / m)`-tight frame (`HomLieMSS.tex:96-101`). -/
theorem isRatioTightFrame_iff_sum_norm_inner_sq {M m : ℕ}
    (Φ : Fin M → EuclideanSpace ℂ (Fin m)) :
    IsRatioTightFrame Φ ↔
      ∀ x : EuclideanSpace ℂ (Fin m),
        ∑ i : Fin M, ‖⟪Φ i, x⟫_ℂ‖ ^ 2 = ((M : ℝ) / (m : ℝ)) * ‖x‖ ^ 2 :=
  frameOperator_eq_smul_id_iff_sum_norm_inner_sq Φ

/-- Continuous-linear-map characterization of an `(M / m)`-tight frame
(`HomLieMSS.tex:96-101`). -/
theorem isRatioTightFrame_iff_frameOp_eq {M m : ℕ}
    (Φ : Fin M → EuclideanSpace ℂ (Fin m)) :
    IsRatioTightFrame Φ ↔
      (TauCeti.frameOperator ℂ Φ).toContinuousLinearMap =
        ((M : ℝ) / (m : ℝ)) •
          (1 : EuclideanSpace ℂ (Fin m) →L[ℂ] EuclideanSpace ℂ (Fin m)) := by
  constructor
  · intro h
    refine ContinuousLinearMap.ext fun x => ?_
    have h' : TauCeti.frameOperator ℂ Φ x = (((M : ℝ) / (m : ℝ) : ℝ) : ℂ) • x := by
      rw [isRatioTightFrame_def] at h
      rw [h, LinearMap.smul_apply, LinearMap.id_apply]
    change TauCeti.frameOperator ℂ Φ x = ((M : ℝ) / (m : ℝ)) • x
    rw [h']
    exact algebraMap_smul ℂ ((M : ℝ) / (m : ℝ)) x
  · intro h
    rw [isRatioTightFrame_def]
    refine LinearMap.ext fun x => ?_
    have hx : TauCeti.frameOperator ℂ Φ x = ((M : ℝ) / (m : ℝ)) • x :=
      congrFun (congrArg DFunLike.coe h) x
    rw [LinearMap.smul_apply, LinearMap.id_apply, hx]
    exact (algebraMap_smul ℂ ((M : ℝ) / (m : ℝ)) x).symm

/-- For any `A`-tight finite frame `Φ`, the Gram matrix satisfies `G * G = A • G`. -/
theorem gram_mul_self_of_isTight {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {A : ℝ} {Φ : ι → E}
    (hΦ : TauCeti.frameOperator ℂ Φ = (A : ℂ) • LinearMap.id) :
    Matrix.gram ℂ Φ * Matrix.gram ℂ Φ = (A : ℂ) • Matrix.gram ℂ Φ := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.gram_apply, Matrix.smul_apply, smul_eq_mul]
  have h := congrArg (fun T : E →ₗ[ℂ] E => ⟪Φ i, T (Φ j)⟫_ℂ) hΦ
  simp only [TauCeti.frameOperator_apply, inner_sum, inner_smul_right,
    LinearMap.smul_apply, LinearMap.id_apply] at h
  simpa [mul_comm] using h

/-- For an `(M / m)`-tight frame `Φ : Fin M → EuclideanSpace ℂ (Fin m)`, the Gram matrix satisfies
`G * G = (M / m) • G` (`eq:gram-square`, `HomLieMSS.tex:108-111`). -/
theorem gram_mul_self_of_isRatioTightFrame {M m : ℕ}
    {Φ : Fin M → EuclideanSpace ℂ (Fin m)} (hΦ : IsRatioTightFrame Φ) :
    Matrix.gram ℂ Φ * Matrix.gram ℂ Φ = ((M : ℝ) / (m : ℝ) : ℂ) • Matrix.gram ℂ Φ := by
  simpa using gram_mul_self_of_isTight hΦ

/-- Specialization of `eq:gram-square` to `M = 6, m = 3`: `G * G = 2 • G`
(`HomLieMSS.tex:108-111`). -/
theorem gram_mul_self_of_isRatioTightFrame_63 {Φ : Fin 6 → EuclideanSpace ℂ (Fin 3)}
    (hΦ : IsRatioTightFrame Φ) : Matrix.gram ℂ Φ * Matrix.gram ℂ Φ = (2 : ℂ) • Matrix.gram ℂ Φ := by
  have h := gram_mul_self_of_isRatioTightFrame hΦ; norm_num at h; exact h

/-- For any `A`-tight finite frame `Φ` in a finite-dimensional complex inner product space `E`,
`∑ i, ‖Φ i‖ ^ 2 = A * dim E`. -/
theorem sum_norm_sq_of_isTight {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] {A : ℝ} {Φ : ι → E}
    (hΦ : TauCeti.frameOperator ℂ Φ = (A : ℂ) • LinearMap.id) :
    ∑ i : ι, ‖Φ i‖ ^ 2 = A * (Module.finrank ℂ E : ℝ) := by
  let b := stdOrthonormalBasis ℂ E
  have hinner : ∀ k : Fin (Module.finrank ℂ E),
      ∑ i : ι, ‖⟪Φ i, b k⟫_ℂ‖ ^ 2 = A := fun k => by
    have hq := (frameOperator_eq_smul_id_iff_sum_norm_inner_sq Φ).mp hΦ (b k)
    rw [b.orthonormal.1 k, one_pow, mul_one] at hq
    exact hq
  calc ∑ i : ι, ‖Φ i‖ ^ 2
      = ∑ i : ι, ∑ k : Fin (Module.finrank ℂ E), ‖⟪b k, Φ i⟫_ℂ‖ ^ 2 :=
          Finset.sum_congr rfl fun i _ => (b.sum_sq_norm_inner_right (Φ i)).symm
    _ = ∑ k : Fin (Module.finrank ℂ E), ∑ i : ι, ‖⟪Φ i, b k⟫_ℂ‖ ^ 2 := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun k _ =>
            Finset.sum_congr rfl fun i _ => by rw [norm_inner_symm]
    _ = ∑ _k : Fin (Module.finrank ℂ E), A :=
          Finset.sum_congr rfl fun k _ => hinner k
    _ = A * (Module.finrank ℂ E : ℝ) := by simp [mul_comm]

/-- An equal-norm `(M / m)`-tight frame in `ℂ^m` has squared vector norms equal to `1`
(contrasting the `1`-tight Parseval norm `m / M` at `HomLieMSS.tex:102`). -/
theorem equalNorm_ratioTightFrame_norm_sq {M m : ℕ} (hM : 0 < M) (hm : 0 < m)
    {Φ : Fin M → EuclideanSpace ℂ (Fin m)} (hΦ : IsRatioTightFrame Φ)
    (heq : ∀ i j : Fin M, ‖Φ i‖ = ‖Φ j‖) (i : Fin M) : ‖Φ i‖ ^ 2 = 1 := by
  have hsum := sum_norm_sq_of_isTight hΦ; rw [finrank_euclideanSpace_fin] at hsum
  have hconst : ∑ j : Fin M, ‖Φ j‖ ^ 2 = (M : ℝ) * ‖Φ i‖ ^ 2 := by
    rw [Finset.sum_congr rfl fun j _ => by rw [heq j i]]; simp
  rw [hconst] at hsum
  have hM' : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  field_simp [hM', hm'] at hsum ⊢; nlinarith

/-- An equal-norm `(M / m)`-tight frame in `ℂ^m` consists of unit vectors. -/
theorem norm_eq_one_of_isRatioTightFrame_equalNorm {M m : ℕ} (hM : 0 < M) (hm : 0 < m)
    {Φ : Fin M → EuclideanSpace ℂ (Fin m)} (hΦ : IsRatioTightFrame Φ)
    (heq : ∀ i j : Fin M, ‖Φ i‖ = ‖Φ j‖) (i : Fin M) : ‖Φ i‖ = 1 := by
  nlinarith [equalNorm_ratioTightFrame_norm_sq hM hm hΦ heq i, norm_nonneg (Φ i)]

/-- An equal-norm `1`-tight Parseval frame in `ℂ^m` has squared vector norms equal to `m / M`
(`HomLieMSS.tex:102`). -/
theorem norm_sq_of_isParseval {M m : ℕ} (hM : 0 < M)
    {Φ : Fin M → EuclideanSpace ℂ (Fin m)} (hΦ : TauCeti.frameOperator ℂ Φ = LinearMap.id)
    (heq : ∀ i j : Fin M, ‖Φ i‖ = ‖Φ j‖) (i : Fin M) : ‖Φ i‖ ^ 2 = (m : ℝ) / (M : ℝ) := by
  have h1 : TauCeti.frameOperator ℂ Φ = (1 : ℂ) • LinearMap.id := by simpa using hΦ
  have hsum := sum_norm_sq_of_isTight h1
  rw [finrank_euclideanSpace_fin, one_mul] at hsum
  have hconst : ∑ j : Fin M, ‖Φ j‖ ^ 2 = (M : ℝ) * ‖Φ i‖ ^ 2 := by
    rw [Finset.sum_congr rfl fun j _ => by rw [heq j i]]; simp
  rw [hconst] at hsum
  have hM' : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  field_simp [hM']
  linarith

private def nonconstantParsevalFrame63 : Fin 6 → EuclideanSpace ℂ (Fin 3)
  | ⟨0, _⟩ => EuclideanSpace.single (0 : Fin 3) (1 : ℂ)
  | ⟨1, _⟩ => ((Real.sqrt 2)⁻¹ : ℂ) • EuclideanSpace.single (1 : Fin 3) (1 : ℂ)
  | ⟨2, _⟩ => ((Real.sqrt 2)⁻¹ : ℂ) • EuclideanSpace.single (1 : Fin 3) (1 : ℂ)
  | ⟨3, _⟩ => ((Real.sqrt 3)⁻¹ : ℂ) • EuclideanSpace.single (2 : Fin 3) (1 : ℂ)
  | ⟨4, _⟩ => ((Real.sqrt 3)⁻¹ : ℂ) • EuclideanSpace.single (2 : Fin 3) (1 : ℂ)
  | ⟨5, _⟩ => ((Real.sqrt 3)⁻¹ : ℂ) • EuclideanSpace.single (2 : Fin 3) (1 : ℂ)

/-- Counterexample to the unconditioned constant-norm claim (`HomLieMSS.tex:102`): there exists
an all-nonzero `1`-tight Parseval frame in `ℂ³` of size `6` whose squared vector norms are not
constant (`1`, `1/2`, and `1/3`, whereas `m / M = 1/2`). -/
theorem exists_isParseval_nonconstant_norm :
    ∃ Φ : Fin 6 → EuclideanSpace ℂ (Fin 3),
      TauCeti.frameOperator ℂ Φ = LinearMap.id ∧
        (∀ i : Fin 6, Φ i ≠ 0) ∧
        ‖Φ 0‖ ^ 2 = 1 ∧ ‖Φ 1‖ ^ 2 = 1 / 2 ∧ ‖Φ 3‖ ^ 2 = 1 / 3 ∧
        ‖Φ 0‖ ^ 2 ≠ (3 : ℝ) / 6 := by
  have hs2 : ‖((Real.sqrt 2)⁻¹ : ℂ)‖ ^ 2 = 1 / 2 := by
    rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, inv_pow, sq_abs, Real.sq_sqrt (by norm_num)]
    norm_num
  have hs3 : ‖((Real.sqrt 3)⁻¹ : ℂ)‖ ^ 2 = 1 / 3 := by
    rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, inv_pow, sq_abs, Real.sq_sqrt (by norm_num)]
    norm_num
  have hsingle : ∀ k : Fin 3, ‖EuclideanSpace.single k (1 : ℂ)‖ = 1 := fun k => by
    simp [PiLp.norm_single (2 : ENNReal) (fun _ : Fin 3 => ℂ) k (1 : ℂ)]
  refine ⟨nonconstantParsevalFrame63, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show (LinearMap.id : EuclideanSpace ℂ (Fin 3) →ₗ[ℂ] _) = ((1 : ℝ) : ℂ) • LinearMap.id by
      simp]
    rw [frameOperator_eq_smul_id_iff_sum_norm_inner_sq]
    intro x
    rw [Fin.sum_univ_six, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [nonconstantParsevalFrame63, inner_smul_left, EuclideanSpace.inner_single_left,
      map_one, one_mul, norm_mul, Complex.norm_conj, mul_pow, hs2, hs3]
    ring
  · intro i h0
    fin_cases i
    · have hc := congrFun (congrArg (fun v : EuclideanSpace ℂ (Fin 3) => v.ofLp) h0) 0
      simp [nonconstantParsevalFrame63] at hc
    · have hc := congrFun (congrArg (fun v : EuclideanSpace ℂ (Fin 3) => v.ofLp) h0) 1
      simp [nonconstantParsevalFrame63] at hc
    · have hc := congrFun (congrArg (fun v : EuclideanSpace ℂ (Fin 3) => v.ofLp) h0) 1
      simp [nonconstantParsevalFrame63] at hc
    · have hc := congrFun (congrArg (fun v : EuclideanSpace ℂ (Fin 3) => v.ofLp) h0) 2
      simp [nonconstantParsevalFrame63] at hc
    · have hc := congrFun (congrArg (fun v : EuclideanSpace ℂ (Fin 3) => v.ofLp) h0) 2
      simp [nonconstantParsevalFrame63] at hc
    · have hc := congrFun (congrArg (fun v : EuclideanSpace ℂ (Fin 3) => v.ofLp) h0) 2
      simp [nonconstantParsevalFrame63] at hc
  · simp [nonconstantParsevalFrame63, hsingle]
  · simp [nonconstantParsevalFrame63, norm_smul, hsingle]
  · simp [nonconstantParsevalFrame63, norm_smul, hsingle]
  · simp [nonconstantParsevalFrame63, hsingle]; norm_num

/-- Counterexample showing `(6, 3)`-tightness (`IsRatioTightFrame`) alone does not force unit or
constant vector norms (`HomLieMSS.tex:96-102`). -/
theorem exists_isRatioTightFrame_nonconstant_norm :
    ∃ Ψ : Fin 6 → EuclideanSpace ℂ (Fin 3),
      IsRatioTightFrame Ψ ∧
        (∀ i : Fin 6, Ψ i ≠ 0) ∧
        ‖Ψ 0‖ ^ 2 = 2 ∧ ‖Ψ 3‖ ^ 2 = 2 / 3 ∧ ‖Ψ 0‖ ^ 2 ≠ 1 := by
  obtain ⟨Φ, hΦ, hne, h0, _, h3, _⟩ := exists_isParseval_nonconstant_norm
  let Ψ : Fin 6 → EuclideanSpace ℂ (Fin 3) := fun i => (Real.sqrt 2 : ℂ) • Φ i
  have hr2 : ‖(Real.sqrt 2 : ℂ)‖ ^ 2 = 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (by norm_num)]
  refine ⟨Ψ, ?_, ?_, ?_, ?_, ?_⟩
  · rw [isRatioTightFrame_iff_sum_norm_inner_sq]
    intro x
    have hq := (frameOperator_eq_smul_id_iff_sum_norm_inner_sq (A := 1) Φ).mp
      (by simpa using hΦ) x
    have hterm : ∀ i : Fin 6, ‖⟪Ψ i, x⟫_ℂ‖ ^ 2 = 2 * ‖⟪Φ i, x⟫_ℂ‖ ^ 2 := fun i => by
      simp only [Ψ, inner_smul_left, Complex.conj_ofReal, norm_mul, mul_pow, hr2]
    simp_rw [hterm, ← Finset.mul_sum, hq]
    norm_num
  · intro i hi
    have h2 : (Real.sqrt 2 : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
    rcases smul_eq_zero.mp hi with hc | hfi
    · exact h2 hc
    · exact hne i hfi
  · simp only [Ψ, norm_smul, mul_pow, hr2, h0]; norm_num
  · simp only [Ψ, norm_smul, mul_pow, hr2, h3]; norm_num
  · simp only [Ψ, norm_smul, mul_pow, hr2, h0]; norm_num

/-! ### Adjacency and Gram Identities for `BiangularRealGram63` -/

private theorem adjMatrix_add_compl {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    G.adjMatrix ℝ + Gᶜ.adjMatrix ℝ = allOnesMat n ℝ - 1 := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp [SimpleGraph.adjMatrix_apply, Matrix.one_apply_eq]
  · by_cases hadj : G.Adj i j <;>
      simp [SimpleGraph.adjMatrix_apply, SimpleGraph.compl_adj, hij, hadj, Matrix.one_apply_ne]

private theorem adjMatrix_mul_allOnes_of_regular {n k : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree k) :
    G.adjMatrix ℝ * allOnesMat n ℝ = (k : ℝ) • allOnesMat n ℝ := by
  ext i j
  simp only [Matrix.mul_apply, allOnesMat_apply, mul_one, Matrix.smul_apply, smul_eq_mul,
    SimpleGraph.adjMatrix_apply]
  have hc : (Finset.univ.filter fun l => G.Adj i l).card = k := by
    rw [← hreg i, ← SimpleGraph.card_neighborFinset_eq_degree]
    congr 1; ext l; simp [SimpleGraph.mem_neighborFinset]
  rw [Finset.sum_boole, hc]

private theorem allOnes_mul_adjMatrix_of_regular {n k : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree k) :
    allOnesMat n ℝ * G.adjMatrix ℝ = (k : ℝ) • allOnesMat n ℝ := by
  have h := congrArg Matrix.transpose (adjMatrix_mul_allOnes_of_regular G hreg)
  have hJ : (allOnesMat n ℝ).transpose = allOnesMat n ℝ := by ext i j; rfl
  rwa [Matrix.transpose_mul, Matrix.transpose_smul, G.isSymm_adjMatrix.eq, hJ] at h

/-- Sum of complementary adjacency matrices `A₁ + A₂ = J - I` (`HomLieMSS.tex:117-120`). -/
theorem BiangularRealGram63.adjMat₁_add_adjMat₂ (Φ : BiangularRealGram63)
    [DecidableRel Φ.graph₁.Adj] : Φ.adjMat₁ + Φ.adjMat₂ = allOnesMat 6 ℝ - 1 :=
  adjMatrix_add_compl Φ.graph₁

private theorem adjMat₁_eq (Φ : BiangularRealGram63) [DecidableRel Φ.graph₁.Adj] :
    Φ.adjMat₁ = Φ.graph₁.adjMatrix ℝ := rfl
private theorem adjMat₂_eq (Φ : BiangularRealGram63) [DecidableRel Φ.graph₁.Adj] :
    Φ.adjMat₂ = Φ.graph₁ᶜ.adjMatrix ℝ := rfl
private theorem realGram_eq (Φ : BiangularRealGram63) [DecidableRel Φ.graph₁.Adj] :
    Φ.realGram = 1 + Φ.c₁ • Φ.adjMat₁ + Φ.c₂ • Φ.adjMat₂ := rfl
private theorem graph₁_eq (Φ : BiangularRealGram63) :
    Φ.graph₁ = twoDistanceGraph₁ Φ.frame Φ.c₁ := rfl

/-- Whenever `G₁` is regular, the complementary adjacency matrices `A₁` and `A₂` commute. -/
theorem BiangularRealGram63.adjMat₁_comm_adjMat₂_of_regular (Φ : BiangularRealGram63)
    [DecidableRel Φ.graph₁.Adj] {k : ℕ} (hreg : Φ.graph₁.IsRegularOfDegree k) :
    Φ.adjMat₁ * Φ.adjMat₂ = Φ.adjMat₂ * Φ.adjMat₁ := by
  have hA₂ : Φ.adjMat₂ = allOnesMat 6 ℝ - 1 - Φ.adjMat₁ :=
    eq_sub_of_add_eq' Φ.adjMat₁_add_adjMat₂
  rw [hA₂]
  simp only [mul_sub, sub_mul, mul_one, one_mul, adjMat₁_eq,
    adjMatrix_mul_allOnes_of_regular Φ.graph₁ hreg,
    allOnes_mul_adjMatrix_of_regular Φ.graph₁ hreg]

/-- The real Gram matrix of `Φ : BiangularRealGram63` satisfies `G * G = 2 • G`
(`eq:gram-square`, `HomLieMSS.tex:110`). -/
theorem BiangularRealGram63.realGram_mul_self (Φ : BiangularRealGram63)
    [DecidableRel Φ.graph₁.Adj] : Φ.realGram * Φ.realGram = (2 : ℝ) • Φ.realGram := by
  have hcast : ∀ (G : SimpleGraph (Fin 6)) [DecidableRel G.Adj] (i j : Fin 6),
      ((G.adjMatrix ℝ i j : ℝ) : ℂ) = if G.Adj i j then 1 else 0 := fun G _ i j => by
    rw [SimpleGraph.adjMatrix_apply]; split_ifs <;> simp
  have hGℂ : Matrix.gram ℂ Φ.frame = Φ.realGram.map Complex.ofReal := by
    rw [Φ.gram_eq]
    ext i j
    simp only [Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.map_apply, realGram_eq, adjMat₁_eq, adjMat₂_eq, Complex.ofReal_add,
      Complex.ofReal_mul]
    rw [hcast Φ.graph₁, hcast Φ.graph₁ᶜ, SimpleGraph.adjMatrix_apply, SimpleGraph.adjMatrix_apply]
    simp only [graph₁_eq]
    by_cases hij : i = j
    · subst hij; simp
    · by_cases hadj : (twoDistanceGraph₁ Φ.frame Φ.c₁).Adj i j <;>
        simp [SimpleGraph.compl_adj, hij]
  have hsq : Matrix.gram ℂ Φ.frame * Matrix.gram ℂ Φ.frame = (2 : ℂ) • Matrix.gram ℂ Φ.frame :=
    gram_mul_self_of_isTight Φ.isTight
  rw [hGℂ] at hsq
  ext i j
  have hij := congrFun (congrFun hsq i) j
  simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul] at hij ⊢
  exact Complex.ofReal_injective (by simpa [Complex.ofReal_sum, Complex.ofReal_mul] using hij)

/-- Diagonal entry identity for `G * G = 2 • G`: `∑ j, ‖⟪v_i, v_j⟫‖² = 2`. -/
theorem BiangularRealGram63.diag_gram_sq_eq (Φ : BiangularRealGram63) (i : Fin 6) :
    ∑ j : Fin 6, ‖⟪Φ.frame i, Φ.frame j⟫_ℂ‖ ^ 2 = 2 := by
  have h := (frameOperator_eq_smul_id_iff_sum_norm_inner_sq Φ.frame).mp Φ.isTight (Φ.frame i)
  rw [Φ.isUnitNorm i] at h
  have hsym : ∑ j : Fin 6, ‖⟪Φ.frame i, Φ.frame j⟫_ℂ‖ ^ 2 =
      ∑ j : Fin 6, ‖⟪Φ.frame j, Φ.frame i⟫_ℂ‖ ^ 2 :=
    Finset.sum_congr rfl fun j _ => by rw [norm_inner_symm]
  rw [hsym, h]; norm_num

/-- Off-diagonal squared inner product sum `∑ j ≠ i, ‖⟪v_i, v_j⟫‖² = 1`. -/
theorem BiangularRealGram63.sum_offdiag_gram_sq_eq (Φ : BiangularRealGram63) (i : Fin 6) :
    ∑ j ∈ Finset.univ.erase i, ‖⟪Φ.frame i, Φ.frame j⟫_ℂ‖ ^ 2 = 1 := by
  have htot := Φ.diag_gram_sq_eq i
  have hsplit := Finset.add_sum_erase Finset.univ
    (fun j : Fin 6 => ‖⟪Φ.frame i, Φ.frame j⟫_ℂ‖ ^ 2) (Finset.mem_univ i)
  have hself : ‖⟪Φ.frame i, Φ.frame i⟫_ℂ‖ ^ 2 = 1 := by
    rw [inner_self_eq_norm_sq_to_K, Φ.isUnitNorm i]; norm_num
  rw [hself, htot] at hsplit; linarith

/-- Whenever a graph `G` on `Fin 6` has at least one edge and at least one non-edge (such as
Figure 1's `figSrgGraph` or `repeatedOnbBiangular63.graph₁`), the matrices `{I, A₁, A₂}` are
linearly independent and span a `3`-dimensional space `𝒜` (`HomLieMSS.tex:125`). -/
theorem finrank_adjAlgebraSpan_eq_three (G : SimpleGraph (Fin 6)) [DecidableRel G.Adj]
    (hedge : ∃ a b : Fin 6, G.Adj a b) (hnonedge : ∃ c d : Fin 6, c ≠ d ∧ ¬ G.Adj c d) :
    Module.finrank ℝ (adjAlgebraSpan (G.adjMatrix ℝ) (Gᶜ.adjMatrix ℝ)) = 3 := by
  set A₁ := G.adjMatrix ℝ
  set A₂ := Gᶜ.adjMatrix ℝ
  rcases hedge with ⟨a, b, hab⟩
  rcases hnonedge with ⟨c, d, hcd, hncd⟩
  let v : Fin 3 → Matrix (Fin 6) (Fin 6) ℝ := ![1, A₁, A₂]
  have hli : LinearIndependent ℝ v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hdiag := congrFun (congrFun hg 0) 0
    have he := congrFun (congrFun hg a) b
    have hn := congrFun (congrFun hg c) d
    have hg0 : g 0 = 0 := by
      simpa [v, Fin.sum_univ_three, A₁, A₂, SimpleGraph.adjMatrix_apply] using hdiag
    have hg1 : g 1 = 0 := by
      have hab_ne : a ≠ b := G.ne_of_adj hab
      simpa [v, Fin.sum_univ_three, A₁, A₂, SimpleGraph.adjMatrix_apply, Matrix.one_apply_ne hab_ne,
        hab, SimpleGraph.compl_adj, hg0] using he
    have hg2 : g 2 = 0 := by
      simpa [v, Fin.sum_univ_three, A₁, A₂, SimpleGraph.adjMatrix_apply, Matrix.one_apply_ne hcd,
        hncd, SimpleGraph.compl_adj, hcd, hg0, hg1] using hn
    intro i; fin_cases i <;> assumption
  have hspan : adjAlgebraSpan A₁ A₂ = Submodule.span ℝ (Set.range v) := by
    rw [adjAlgebraSpan_def]
    congr 1; ext M
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range, Fin.exists_fin_succ,
      IsEmpty.exists_iff, or_false]
    simp [v, eq_comm]
  rw [hspan, finrank_span_eq_card hli, Fintype.card_fin]

/-- For Figure 1 (`figA₁`, `figA₂`), the adjacency span `𝒜 = span {I, A₁, A₂}` has dimension `3`
(`HomLieMSS.tex:125`). -/
theorem fig_finrank_adjAlgebraSpan_eq_three :
    Module.finrank ℝ (adjAlgebraSpan figA₁ figA₂) = 3 := by
  rw [figA₁_def, figA₂_def]
  exact finrank_adjAlgebraSpan_eq_three figSrgGraph ⟨0, 2, by decide⟩ ⟨0, 1, by decide, by decide⟩

/-! ### Non-Vacuity Witnesses for `(6, 3)` Biangular Tight Frames -/

/-- Two copies of the standard orthonormal basis of `ℂ³`. -/
@[expose] def repeatedOnbFrame63 (i : Fin 6) : EuclideanSpace ℂ (Fin 3) :=
  EuclideanSpace.single ⟨i.1 % 3, Nat.mod_lt i.1 (by decide)⟩ (1 : ℂ)

/-- Definitional equation for `repeatedOnbFrame63`. -/
theorem repeatedOnbFrame63_def :
    repeatedOnbFrame63 = fun i : Fin 6 =>
      EuclideanSpace.single ⟨i.1 % 3, Nat.mod_lt i.1 (by decide)⟩ (1 : ℂ) := rfl

@[simp]
theorem repeatedOnbFrame63_apply (i : Fin 6) :
    repeatedOnbFrame63 i =
      EuclideanSpace.single ⟨i.1 % 3, Nat.mod_lt i.1 (by decide)⟩ (1 : ℂ) := rfl

private theorem inner_repeatedOnbFrame63 (i j : Fin 6) :
    ⟪repeatedOnbFrame63 i, repeatedOnbFrame63 j⟫_ℂ =
      if i.1 % 3 = j.1 % 3 then (1 : ℂ) else 0 := by
  rw [repeatedOnbFrame63_apply, repeatedOnbFrame63_apply, EuclideanSpace.inner_single_left]
  simp only [map_one, one_mul, EuclideanSpace.single]
  by_cases h : i.1 % 3 = j.1 % 3 <;> simp [h]

/-- Explicit real-Gram `(6, 3)` biangular tight frame witness with `c₁ = 1, c₂ = 0`. -/
def repeatedOnbBiangular63 : BiangularRealGram63 where
  frame := repeatedOnbFrame63
  c₁ := 1; c₂ := 0; hc₁ := zero_le_one; hc₂ := le_rfl; hc_ne := one_ne_zero
  isUnitNorm i := by simp [repeatedOnbFrame63_apply]
  isTight := by
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, frameOperator_eq_smul_id_iff_sum_norm_inner_sq]
    intro x
    simp only [repeatedOnbFrame63_apply, EuclideanSpace.inner_single_left, map_one, one_mul]
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_six, Fin.sum_univ_three]; norm_num; ring
  isBiangular := by
    rw [isBiangularWith_iff]
    refine ⟨zero_le_one, le_rfl, fun i j _ => ?_⟩
    rw [inner_repeatedOnbFrame63]; split_ifs <;> simp
  gram_eq := by
    let := Classical.decRel (twoDistanceGraph₁ repeatedOnbFrame63 1).Adj
    ext i j
    simp only [Matrix.gram_apply, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply,
      smul_eq_mul, SimpleGraph.adjMatrix_apply, SimpleGraph.compl_adj, twoDistanceGraph₁_adj,
      Complex.ofReal_one, Complex.ofReal_zero, one_mul, zero_mul, add_zero,
      inner_repeatedOnbFrame63]
    by_cases hij : i = j
    · subst hij; simp
    · by_cases hmod : i.1 % 3 = j.1 % 3 <;> simp [hij, hmod]

/-- Non-vacuity of the standing `(6, 3)` real-Gram biangular frame structure. -/
theorem nonvacuity_biangularRealGram63 : Nonempty BiangularRealGram63 := ⟨repeatedOnbBiangular63⟩

/-- Explicit non-vacuity witness with distinct nonnegative angles `c₁ = 1` and `c₂ = 0`. -/
theorem exists_biangularRealGram63_witness :
    ∃ Φ : BiangularRealGram63, Φ.c₁ = 1 ∧ Φ.c₂ = 0 ∧ Φ.c₁ ≠ Φ.c₂ :=
  ⟨repeatedOnbBiangular63, rfl, rfl, one_ne_zero⟩

private def omega3 : ℂ := -(1 / 2 : ℂ) + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I
private def invSqrt3 : ℝ := (Real.sqrt 3)⁻¹

private theorem invSqrt3_sq : invSqrt3 ^ 2 = 1 / 3 := by
  rw [invSqrt3, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
private theorem omega3_re_im : omega3.re = -(1 / 2 : ℝ) ∧ omega3.im = Real.sqrt 3 / 2 := by
  constructor <;> simp [omega3]
private theorem omega3_sq : omega3 ^ 2 = star omega3 := by
  have ⟨hr, hi⟩ := omega3_re_im; apply Complex.ext
  · simp only [sq, Complex.mul_re, Complex.star_def, Complex.conj_re, hr, hi]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  · simp only [sq, Complex.mul_im, Complex.star_def, Complex.conj_im, hr, hi]; ring
private theorem omega3_add_star : omega3 + star omega3 = -1 := by
  have ⟨hr, hi⟩ := omega3_re_im; apply Complex.ext
  · simp only [Complex.add_re, Complex.star_def, Complex.conj_re, Complex.neg_re, Complex.one_re,
      hr]; norm_num
  · simp only [Complex.add_im, Complex.star_def, Complex.conj_im, Complex.neg_im, Complex.one_im,
      hi]; ring
private theorem omega3_mul_star : omega3 * star omega3 = 1 := by
  have ⟨hr, hi⟩ := omega3_re_im; apply Complex.ext
  · simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.one_re,
      hr, hi]; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  · simp only [Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.one_im,
      hr, hi]; ring
private theorem norm_omega3 : ‖omega3‖ = 1 := by
  have hsq : ‖omega3‖ ^ 2 = 1 := by
    have hre : (omega3 * star omega3).re = 1 := by rw [omega3_mul_star]; rfl
    rw [Complex.sq_norm, Complex.normSq_apply]; simpa [Complex.star_def, Complex.mul_re] using hre
  nlinarith [norm_nonneg omega3]

private def fourierVec (a b c : ℂ) : EuclideanSpace ℂ (Fin 3) :=
  (invSqrt3 : ℂ) • (a • EuclideanSpace.single (0 : Fin 3) (1 : ℂ) +
    b • EuclideanSpace.single (1 : Fin 3) (1 : ℂ) + c • EuclideanSpace.single (2 : Fin 3) (1 : ℂ))

/-- Mutually unbiased bases `(6, 3)` biangular 2-tight unit-norm frame in `ℂ³`:
the standard orthonormal basis together with the 3-point Fourier basis. -/
def mubFrame63 : Fin 6 → EuclideanSpace ℂ (Fin 3)
  | ⟨0, _⟩ => EuclideanSpace.single (0 : Fin 3) (1 : ℂ)
  | ⟨1, _⟩ => EuclideanSpace.single (1 : Fin 3) (1 : ℂ)
  | ⟨2, _⟩ => EuclideanSpace.single (2 : Fin 3) (1 : ℂ)
  | ⟨3, _⟩ => fourierVec 1 1 1
  | ⟨4, _⟩ => fourierVec 1 omega3 (star omega3)
  | ⟨5, _⟩ => fourierVec 1 (star omega3) omega3

private theorem fourierVec_apply (a b c : ℂ) :
    fourierVec a b c 0 = (invSqrt3 : ℂ) * a ∧ fourierVec a b c 1 = (invSqrt3 : ℂ) * b ∧
    fourierVec a b c 2 = (invSqrt3 : ℂ) * c := by refine ⟨?_, ?_, ?_⟩ <;> simp [fourierVec]
private theorem inner_fourierVec_left (a b c : ℂ) (x : EuclideanSpace ℂ (Fin 3)) :
    ⟪fourierVec a b c, x⟫_ℂ = (invSqrt3 : ℂ) * (star a * x 0 + star b * x 1 + star c * x 2) := by
  simp only [fourierVec, inner_smul_left, inner_add_left, EuclideanSpace.inner_single_left,
    Complex.conj_ofReal, map_one, one_mul, Complex.star_def, mul_add]
private theorem norm_fourierVec (a b c : ℂ) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) :
    ‖fourierVec a b c‖ = 1 := by
  have hsq : ‖fourierVec a b c‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    have ⟨h0, h1, h2⟩ := fourierVec_apply a b c; rw [h0, h1, h2]
    have hinv : ‖(invSqrt3 : ℂ)‖ ^ 2 = (1 / 3 : ℝ) := by
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, invSqrt3_sq]
    simp only [norm_mul, mul_pow, hinv, ha, hb, hc]; norm_num
  nlinarith [norm_nonneg (fourierVec a b c)]

/-- Every vector of `mubFrame63` has unit norm. -/
theorem mubFrame63_unit_norm (i : Fin 6) : ‖mubFrame63 i‖ = 1 := by
  fin_cases i
  · simp [mubFrame63]
  · simp [mubFrame63]
  · simp [mubFrame63]
  · exact norm_fourierVec 1 1 1 norm_one norm_one norm_one
  · exact norm_fourierVec 1 omega3 (star omega3) norm_one norm_omega3 (by simpa using norm_omega3)
  · exact norm_fourierVec 1 (star omega3) omega3 norm_one (by simpa using norm_omega3) norm_omega3

private theorem re_star_mul_self (z : ℂ) : (star z * z).re = ‖z‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply, Complex.star_def, Complex.mul_re]; simp

/-- `mubFrame63` is a `(6/3)`-tight (i.e. `2`-tight) frame in `ℂ³`. -/
theorem mubFrame63_isRatioTightFrame : IsRatioTightFrame mubFrame63 := by
  rw [isRatioTightFrame_iff_sum_norm_inner_sq]
  intro x
  rw [Fin.sum_univ_six, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  have h012 : ‖⟪mubFrame63 0, x⟫_ℂ‖ ^ 2 + ‖⟪mubFrame63 1, x⟫_ℂ‖ ^ 2 +
      ‖⟪mubFrame63 2, x⟫_ℂ‖ ^ 2 = ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 + ‖x 2‖ ^ 2 := by
    simp [mubFrame63, EuclideanSpace.inner_single_left]
  have h345 : ‖⟪mubFrame63 3, x⟫_ℂ‖ ^ 2 + ‖⟪mubFrame63 4, x⟫_ℂ‖ ^ 2 +
      ‖⟪mubFrame63 5, x⟫_ℂ‖ ^ 2 = ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 + ‖x 2‖ ^ 2 := by
    simp only [mubFrame63, inner_fourierVec_left, star_one, one_mul, star_star]
    have hinv : ‖(invSqrt3 : ℂ)‖ ^ 2 = (1 / 3 : ℝ) := by
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, invSqrt3_sq]
    simp only [norm_mul, mul_pow, hinv]
    suffices hsum : ‖x 0 + x 1 + x 2‖ ^ 2 +
        ‖x 0 + star omega3 * x 1 + omega3 * x 2‖ ^ 2 +
        ‖x 0 + omega3 * x 1 + star omega3 * x 2‖ ^ 2 =
        3 * (‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 + ‖x 2‖ ^ 2) by linarith
    have halg :
        star (x 0 + x 1 + x 2) * (x 0 + x 1 + x 2) +
        star (x 0 + star omega3 * x 1 + omega3 * x 2) * (x 0 + star omega3 * x 1 + omega3 * x 2) +
        star (x 0 + omega3 * x 1 + star omega3 * x 2) * (x 0 + omega3 * x 1 + star omega3 * x 2) =
        3 * (star (x 0) * x 0 + star (x 1) * x 1 + star (x 2) * x 2) := by
      simp only [star_add, star_mul, star_star]
      have h4 : (star omega3) ^ 2 = omega3 := by simpa [star_pow] using congrArg star omega3_sq
      linear_combination
        (star (x 0) * x 1 + star (x 1) * x 0 + star (x 0) * x 2 + star (x 2) * x 0) *
          omega3_add_star +
        (star (x 1) * x 1 + star (x 2) * x 2) * (2 * omega3_mul_star) +
        (star (x 1) * x 2 + star (x 2) * x 1) * (omega3_sq + h4 + omega3_add_star)
    have hre3 : ∀ z : ℂ, (3 * z).re = 3 * z.re := fun z => by simp [Complex.mul_re]
    have hre := congrArg Complex.re halg
    simp only [Complex.add_re, hre3, re_star_mul_self] at hre; exact hre
  have h63 : ((6 : ℕ) : ℝ) / ((3 : ℕ) : ℝ) = 2 := by norm_num
  rw [h63]; linarith

/-- `mubFrame63` is biangular with distinct nontrivial angles `0` and `1 / √3`. -/
theorem mubFrame63_isBiangularWith : IsBiangularWith ℂ mubFrame63 0 (1 / Real.sqrt 3) := by
  rw [isBiangularWith_iff]
  refine ⟨le_rfl, by positivity, fun i j hij => ?_⟩
  have h1 : 1 + omega3 + star omega3 = 0 := by linear_combination omega3_add_star
  have hsq' : (star omega3) ^ 2 = omega3 := by simpa [star_pow] using congrArg star omega3_sq
  have hinv_norm : ‖(invSqrt3 : ℂ)‖ = 1 / Real.sqrt 3 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by unfold invSqrt3; positivity),
      invSqrt3, one_div]
  fin_cases i <;> fin_cases j <;> try exact absurd rfl hij
  all_goals first
    | (left; simp [mubFrame63, EuclideanSpace.inner_single_left]; done)
    | (right; simp only [mubFrame63, EuclideanSpace.inner_single_left, fourierVec_apply,
        map_one, one_mul, norm_mul, norm_omega3, norm_star, hinv_norm, mul_one]; done)
    | (right; rw [norm_inner_symm]; simp only [mubFrame63, EuclideanSpace.inner_single_left,
        fourierVec_apply, map_one, one_mul, norm_mul, norm_omega3, norm_star,
        hinv_norm, mul_one]; done)
    | (left; simp only [mubFrame63, inner_fourierVec_left, fourierVec_apply, star_one, one_mul,
        star_star];
       have hz : ∀ u : ℂ, u = 0 → ‖(invSqrt3 : ℂ) * u‖ = 0 := fun u hu => by simp [hu];
       apply hz;
       first
         | linear_combination (invSqrt3 : ℂ) * h1
         | linear_combination (invSqrt3 : ℂ) * (h1 + omega3_sq + hsq'))

/-- The two angles `0` and `1 / √3` of `mubFrame63` are distinct. -/
theorem mubFrame63_angles_ne : (0 : ℝ) ≠ 1 / Real.sqrt 3 :=
  (by positivity : (0 : ℝ) < 1 / Real.sqrt 3).ne

/-- `mubFrame63` satisfies `IsBiangular ℂ` (existential biangularity). -/
theorem mubFrame63_isBiangular : IsBiangular ℂ mubFrame63 :=
  isBiangular_iff.mpr ⟨0, 1 / Real.sqrt 3, mubFrame63_isBiangularWith⟩

/-! ### Strongly Regular Graph and Angle Refutations (`fig:srg`, `eq:srg-params`, `eq:angles`) -/

/-- No strongly regular graph with parameters `(6, 2, 0, 1)` exists
(refuting `eq:srg-params`, `HomLieMSS.tex:145`). -/
theorem not_exists_srg_6_2_0_1 (G : SimpleGraph (Fin 6)) [DecidableRel G.Adj] :
    ¬ G.IsSRGWith 6 2 0 1 := fun h => by have := h.param_eq G (by decide : 0 < 6); omega

/-- No strongly regular graph with parameters `(6, 3, 1, 1)` exists
(refuting `eq:srg-params`, `HomLieMSS.tex:145`). -/
theorem not_exists_srg_6_3_1_1 (G : SimpleGraph (Fin 6)) [DecidableRel G.Adj] :
    ¬ G.IsSRGWith 6 3 1 1 := fun h => by have := h.param_eq G (by decide : 0 < 6); omega

/-- Figure 1's type-1 graph `figSrgGraph` is `2`-regular (`HomLieMSS.tex:148-184`). -/
theorem figSrgGraph_regular : figSrgGraph.IsRegularOfDegree 2 := by
  intro v; fin_cases v <;> decide

/-- Figure 1's complementary type-2 graph `figSrgGraphᶜ` is `3`-regular
(`HomLieMSS.tex:148-184`). -/
theorem figSrgGraph_compl_regular : figSrgGraphᶜ.IsRegularOfDegree 3 := by
  intro v; fin_cases v <;> decide

/-- Every adjacent pair in `figSrgGraph` has `0` common neighbors (`λ₁ = 0`). -/
theorem figSrgGraph_adj_commonNeighbors (u v : Fin 6) (h : figSrgGraph.Adj u v) :
    Fintype.card (figSrgGraph.commonNeighbors u v) = 0 := by revert u v h; decide

/-- Non-adjacent vertices `0` and `1` in `figSrgGraph` have `0` common neighbors. -/
theorem figSrgGraph_commonNeighbors_zero_one :
    (0 : Fin 6) ≠ 1 ∧ ¬ figSrgGraph.Adj 0 1 ∧
      Fintype.card (figSrgGraph.commonNeighbors 0 1) = 0 := by decide

/-- Non-adjacent vertices `0` and `4` in `figSrgGraph` have `1` common neighbor. -/
theorem figSrgGraph_commonNeighbors_zero_four :
    (0 : Fin 6) ≠ 4 ∧ ¬ figSrgGraph.Adj 0 4 ∧
      Fintype.card (figSrgGraph.commonNeighbors 0 4) = 1 := by decide

/-- Figure 1's graph `figSrgGraph` (the 6-cycle `C₆`) is NOT strongly regular
(refuting the caption of `fig:srg`, `HomLieMSS.tex:182`). -/
theorem figSrgGraph_not_srg : ¬ figSrgGraph.IsStronglyRegular := by
  rintro ⟨v, k, l, μ, h⟩
  have h01 := h.of_not_adj (by decide : (0 : Fin 6) ≠ 1) (by decide)
  have h04 := h.of_not_adj (by decide : (0 : Fin 6) ≠ 4) (by decide)
  have c01 : Fintype.card (figSrgGraph.commonNeighbors 0 1) = 0 := by decide
  have c04 : Fintype.card (figSrgGraph.commonNeighbors 0 4) = 1 := by decide
  omega

/-- The adjacency matrices `figA₁, figA₂` of Figure 1 violate both claimed strongly regular matrix
identities `A₁² = 2I + A₂` and `A₂² = 3I + A₂ + A₁` (refuting `eq:srg-id1`, `eq:srg-id2`,
`HomLieMSS.tex:190-193`). -/
theorem figA₁_sq_ne :
    figA₁ ^ 2 ≠ (2 : ℝ) • 1 + figA₂ ∧ figA₂ ^ 2 ≠ (3 : ℝ) • 1 + figA₂ + figA₁ := by
  have hcast : ∀ (G : SimpleGraph (Fin 6)) [DecidableRel G.Adj], ((G.adjMatrix ℝ) ^ 2) 0 1 =
      ((∑ k : Fin 6, (if G.Adj 0 k then (1 : ℕ) else 0) *
        (if G.Adj k 1 then 1 else 0) : ℕ) : ℝ) := fun G _ => by
    rw [sq, Matrix.mul_apply]; push_cast
    exact Finset.sum_congr rfl fun k _ => by simp only [SimpleGraph.adjMatrix_apply]
  have hne : (0 : Fin 6) ≠ 1 := by decide
  have hnadj : ¬ figSrgGraph.Adj 0 1 := by decide
  have hs1 : ∑ k : Fin 6, (if figSrgGraph.Adj 0 k then (1 : ℕ) else 0) *
      (if figSrgGraph.Adj k 1 then 1 else 0) = 0 := by decide
  have hs2 : ∑ k : Fin 6, (if figSrgGraphᶜ.Adj 0 k then (1 : ℕ) else 0) *
      (if figSrgGraphᶜ.Adj k 1 then 1 else 0) = 0 := by decide
  constructor <;> intro h <;> have h01 := congrFun (congrFun h (0 : Fin 6)) (1 : Fin 6)
  · rw [figA₁_def, figA₂_def, hcast figSrgGraph, hs1] at h01
    simp [Matrix.one_apply_ne hne, SimpleGraph.adjMatrix_apply, SimpleGraph.compl_adj,
      hne, hnadj] at h01
  · rw [figA₁_def, figA₂_def, hcast figSrgGraphᶜ, hs2] at h01
    simp [Matrix.one_apply_ne hne, SimpleGraph.adjMatrix_apply, SimpleGraph.compl_adj,
      hne, hnadj] at h01

/-- No unit-norm `(6, 3)` tight frame can realize angles `(c₁, c₂) = (1/2, 1/4)` on any
`2`-regular graph `G₁`, because the diagonal of `G² = 2G` forces `1 + 2(1/2)² + 3(1/4)² = 27/16 ≠ 2`
(refuting `eq:angles`, `HomLieMSS.tex:198-202`). -/
theorem not_exists_frame_with_degrees_half_quarter
    (Φ : Fin 6 → EuclideanSpace ℂ (Fin 3)) (hTight : IsRatioTightFrame Φ)
    (hUnit : ∀ i : Fin 6, ‖Φ i‖ = 1) (G₁ : SimpleGraph (Fin 6)) [DecidableRel G₁.Adj]
    (hReg : G₁.IsRegularOfDegree 2)
    (hAng : ∀ i j : Fin 6, i ≠ j →
      ‖⟪Φ i, Φ j⟫_ℂ‖ = if G₁.Adj i j then (1 / 2 : ℝ) else (1 / 4 : ℝ)) : False := by
  have hdiag : ∑ j : Fin 6, ‖⟪Φ 0, Φ j⟫_ℂ‖ ^ 2 = 2 := by
    have h := (isRatioTightFrame_iff_sum_norm_inner_sq Φ).mp hTight (Φ 0); rw [hUnit 0] at h
    have hsym : ∑ j : Fin 6, ‖⟪Φ 0, Φ j⟫_ℂ‖ ^ 2 = ∑ j : Fin 6, ‖⟪Φ j, Φ 0⟫_ℂ‖ ^ 2 :=
      Finset.sum_congr rfl fun j _ => by rw [norm_inner_symm]
    rw [hsym, h]; norm_num
  have hsplit := Finset.add_sum_erase Finset.univ
    (fun j : Fin 6 => ‖⟪Φ 0, Φ j⟫_ℂ‖ ^ 2) (Finset.mem_univ (0 : Fin 6))
  have hself : ‖⟪Φ 0, Φ 0⟫_ℂ‖ ^ 2 = 1 := by rw [inner_self_eq_norm_sq_to_K, hUnit 0]; norm_num
  let S : Finset (Fin 6) := Finset.univ.erase 0
  let N : Finset (Fin 6) := G₁.neighborFinset 0
  have hNsub : N ⊆ S := fun j hj => by
    have hadj : G₁.Adj 0 j := (SimpleGraph.mem_neighborFinset G₁ 0 j).mp hj
    exact Finset.mem_erase.mpr ⟨(G₁.ne_of_adj hadj).symm, Finset.mem_univ j⟩
  have hNcard : N.card = 2 := hReg 0
  have hDiffcard : (S \ N).card = 3 := by
    have hScard : S.card = 5 := by simp [S]
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hNsub, hScard, hNcard]
  have hsumS : ∑ j ∈ S, ‖⟪Φ 0, Φ j⟫_ℂ‖ ^ 2 =
      ∑ j ∈ N, ‖⟪Φ 0, Φ j⟫_ℂ‖ ^ 2 + ∑ j ∈ S \ N, ‖⟪Φ 0, Φ j⟫_ℂ‖ ^ 2 := by
    rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hNsub]
  have hsumN : ∑ j ∈ N, ‖⟪Φ 0, Φ j⟫_ℂ‖ ^ 2 = 1 / 2 := by
    have hcongr : ∑ j ∈ N, ‖⟪Φ 0, Φ j⟫_ℂ‖ ^ 2 = ∑ _j ∈ N, (1 / 2 : ℝ) ^ 2 :=
      Finset.sum_congr rfl fun j hj => by
        have hadj : G₁.Adj 0 j := (SimpleGraph.mem_neighborFinset G₁ 0 j).mp hj
        rw [hAng 0 j (G₁.ne_of_adj hadj), ite_eq_left_iff.mpr fun h => absurd hadj h]
    rw [hcongr, Finset.sum_const, hNcard, nsmul_eq_mul]; norm_num
  have hsumD : ∑ j ∈ S \ N, ‖⟪Φ 0, Φ j⟫_ℂ‖ ^ 2 = 3 / 16 := by
    have hcongr : ∑ j ∈ S \ N, ‖⟪Φ 0, Φ j⟫_ℂ‖ ^ 2 = ∑ _j ∈ S \ N, (1 / 4 : ℝ) ^ 2 :=
      Finset.sum_congr rfl fun j hj => by
        rw [Finset.mem_sdiff] at hj
        have hne : (0 : Fin 6) ≠ j := ((Finset.mem_erase.mp hj.1).1).symm
        have hnadj : ¬ G₁.Adj 0 j := fun hadj =>
          hj.2 ((SimpleGraph.mem_neighborFinset G₁ 0 j).mpr hadj)
        rw [hAng 0 j hne, ite_eq_right_iff.mpr fun h => absurd h hnadj]
    rw [hcongr, Finset.sum_const, hDiffcard, nsmul_eq_mul]; norm_num
  linarith

/-- No `Φ : BiangularRealGram63` can have angles `(1/2, 1/4)` with a `2`-regular type-1 graph
(refuting `eq:angles`, `HomLieMSS.tex:198-202`). -/
theorem not_exists_biangularRealGram63_half_quarter (Φ : BiangularRealGram63)
    [DecidableRel Φ.graph₁.Adj] :
    ¬ (Φ.c₁ = 1 / 2 ∧ Φ.c₂ = 1 / 4 ∧ Φ.graph₁.IsRegularOfDegree 2) := by
  rintro ⟨hc₁, hc₂, hreg⟩
  have hTight : IsRatioTightFrame Φ.frame := by
    rw [isRatioTightFrame_def]
    have h63 : ((((6 : ℕ) : ℝ) / ((3 : ℕ) : ℝ) : ℝ) : ℂ) = 2 := by norm_num
    rw [h63]; exact Φ.isTight
  refine not_exists_frame_with_degrees_half_quarter Φ.frame hTight Φ.isUnitNorm Φ.graph₁ hreg ?_
  intro i j hij; split_ifs with hadj
  · rw [← hc₁]; exact ((twoDistanceGraph₁_adj Φ.frame Φ.c₁).mp hadj).2
  · rw [← hc₂]
    rcases (isBiangularWith_iff.mp Φ.isBiangular).2.2 i j hij with h1 | h2
    · exact absurd ((twoDistanceGraph₁_adj Φ.frame Φ.c₁).mpr ⟨hij, h1⟩) hadj
    · exact h2

/-- No real `6 × 6` matrices `A₁, A₂` can simultaneously satisfy `A₁² = 2I + A₂`,
`A₂² = 3I + A₂ + A₁`, and `(I + (1/2)A₁ + (1/4)A₂)² = 2(I + (1/2)A₁ + (1/4)A₂)`
(algebraic inconsistency of `eq:srg-id1`, `eq:srg-id2`, `eq:gram-square`, and `eq:angles`). -/
theorem not_exists_matrices_srgId_gramSq (A₁ A₂ : Matrix (Fin 6) (Fin 6) ℝ) :
    ¬ (A₁ ^ 2 = (2 : ℝ) • 1 + A₂ ∧ A₂ ^ 2 = (3 : ℝ) • 1 + A₂ + A₁ ∧
       let G : Matrix (Fin 6) (Fin 6) ℝ := 1 + (1 / 2 : ℝ) • A₁ + (1 / 4 : ℝ) • A₂
       G ^ 2 = (2 : ℝ) • G) := by
  rintro ⟨h₁, h₂, hG⟩
  have hA₂ : A₂ = A₁ ^ 2 - (2 : ℝ) • 1 := eq_sub_of_add_eq' h₁.symm
  have hp : ∀ a b : ℕ, A₁ ^ a * A₁ ^ b = A₁ ^ (a + b) := fun a b => (pow_add A₁ a b).symm
  have h1r : ∀ a : ℕ, A₁ ^ a * A₁ = A₁ ^ (a + 1) := fun a => (pow_succ A₁ a).symm
  have h1l : ∀ a : ℕ, A₁ * A₁ ^ a = A₁ ^ (a + 1) := fun a => (pow_succ' A₁ a).symm
  have h2 : A₁ * A₁ = A₁ ^ 2 := (sq A₁).symm
  have hP : A₁ ^ 4 - (5 : ℝ) • A₁ ^ 2 - A₁ + (3 : ℝ) • 1 = 0 := by
    rw [hA₂] at h₂; have hsub := sub_eq_zero.mpr h₂; rw [sq] at hsub
    simp only [mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_one, one_mul, hp] at hsub
    rw [← hsub]; module
  have hQ : A₁ ^ 4 + (4 : ℝ) • A₁ ^ 3 - (8 : ℝ) • A₁ - (12 : ℝ) • 1 = 0 := by
    dsimp only at hG; rw [hA₂] at hG
    have hsub : (16 : ℝ) • ((1 + (1 / 2 : ℝ) • A₁ + (1 / 4 : ℝ) • (A₁ ^ 2 - (2 : ℝ) • 1)) ^ 2 -
        (2 : ℝ) • (1 + (1 / 2 : ℝ) • A₁ + (1 / 4 : ℝ) • (A₁ ^ 2 - (2 : ℝ) • 1))) = 0 := by
      rw [sub_eq_zero.mpr hG, smul_zero]
    rw [sq] at hsub
    simp only [add_mul, mul_add, mul_sub, sub_mul, smul_add, smul_sub,
      smul_mul_assoc, mul_smul_comm, mul_one, one_mul, hp, h1r, h1l, h2] at hsub
    rw [← hsub]; module
  have hR : (4 : ℝ) • A₁ ^ 3 + (5 : ℝ) • A₁ ^ 2 - (7 : ℝ) • A₁ - (15 : ℝ) • 1 = 0 := by
    have hdiff : (A₁ ^ 4 + (4 : ℝ) • A₁ ^ 3 - (8 : ℝ) • A₁ - (12 : ℝ) • 1) -
        (A₁ ^ 4 - (5 : ℝ) • A₁ ^ 2 - A₁ + (3 : ℝ) • 1) = 0 := by rw [hQ, hP, sub_self]
    rw [← hdiff]; module
  have hbez : ((131 : ℝ) • 1 + (23 : ℝ) • A₁ - (20 : ℝ) • A₁ ^ 2) *
        (A₁ ^ 4 - (5 : ℝ) • A₁ ^ 2 - A₁ + (3 : ℝ) • 1) +
      ((64 : ℝ) • 1 - (34 : ℝ) • A₁ - (12 : ℝ) • A₁ ^ 2 + (5 : ℝ) • A₁ ^ 3) *
        ((4 : ℝ) • A₁ ^ 3 + (5 : ℝ) • A₁ ^ 2 - (7 : ℝ) • A₁ - (15 : ℝ) • 1) =
      (-567 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℝ) := by
    simp only [add_mul, mul_add, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm,
      mul_one, one_mul, hp, h1r, h1l, h2]; module
  rw [hP, hR, mul_zero, mul_zero, add_zero] at hbez
  have h00 := congrFun (congrFun hbez (0 : Fin 6)) (0 : Fin 6)
  simp only [Matrix.zero_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h00
  norm_num at h00

end Papers.arxiv_2609_00215
end
end
