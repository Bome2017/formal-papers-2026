module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Kulpe, Giulio Malavolta, Simon
   Schmidt, Michael Walter, "The Grothendieck Game and Self-Testing Continuous Groups",
   arXiv:2610.06755 (v1), https://arxiv.org/abs/2610.06755. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_06755.SpinOperators
public import Papers.arxiv_2610_06755.MajoranaSelfTest

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Matrix.MeasurableSpace

/-!
# Robust Self-Testing for the Spin Representation

Formalizes Section 5.3 and Theorem 1.2 of Kulpe, Malavolta, Schmidt, and Walter
(`arXiv:2610.06755v1`),
under standard Lean axioms:

1. `spinRep_eq_pinSign_smul_prod_rot`: decomposition of $\Gamma(g)$ along the rotated
   decomposition of $h = \alpha_R^{-1}(g)$.
2. `spin_self_testing_of_majorana_bounds`: Haar rotation symmetrization and Fubini reduction
   lifting spherical Majorana self-testing and consistency bounds to `SO(2m) × Pin(2m)`.
3. `spin_self_testing`: full spin-representation self-test for
   `0 ≤ ε < 1` simultaneously with the Majorana self-testing bounds (`thm:self-testing`) for the
   same local isometries and auxiliary state.
4. `intro_spin_self_testing`: unconditional purification-norm
   formulation of Theorem 1.2 without restriction on `ε`.

## Source correspondence

* `self-testing.tex`:
  - Section 5.3, Theorem 5.11 (, lines 621–667):
    `spinRep_eq_pinSign_smul_prod_rot`, `spin_self_testing_of_majorana_bounds`,
    `spin_self_testing`.
* `intro.tex`:
  - Theorem 1.2 (, lines 103–109): `intro_spin_self_testing`.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Metric Set Matrix
open scoped ENNReal InnerProductSpace Kronecker Matrix

namespace Papers.arxiv_2610_06755

attribute [local instance] ClassicalStrategy.isProb
private abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)
private abbrev SOrth (n : ℕ) := Matrix.specialOrthogonalGroup (Fin n) ℝ

section PrivateHelpers

private lemma toEuclideanLin_mul_rect {d₁ d₂ d₃ : Type*} [Fintype d₂] [DecidableEq d₂]
    [Fintype d₃] [DecidableEq d₃]
    (M : Matrix d₁ d₂ ℂ) (N : Matrix d₂ d₃ ℂ) (v : EuclideanSpace ℂ d₃) :
    Matrix.toEuclideanLin (M * N) v =
      Matrix.toEuclideanLin M (Matrix.toEuclideanLin N v) := by
  classical
  ext; simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]

private lemma norm_toEuclideanLin_of_isComplexIsometry {dK dL : Type*} [Fintype dK] [DecidableEq dK]
    [Fintype dL] {W : Matrix dL dK ℂ} (hW : IsComplexIsometry W)
    (v : EuclideanSpace ℂ dK) : ‖Matrix.toEuclideanLin W v‖ = ‖v‖ := by
  classical
  have hW' : Wᴴ * W = 1 := isComplexIsometry_iff.mp hW
  have hinner : ⟪Matrix.toEuclideanLin W v, Matrix.toEuclideanLin W v⟫_ℂ = ⟪v, v⟫_ℂ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct_comm, dotProduct_comm v.ofLp]
    simp only [Matrix.toLpLin_apply, star_mulVec, dotProduct_mulVec, Matrix.vecMul_vecMul,
      hW', Matrix.vecMul_one]
  have hsq : ‖Matrix.toEuclideanLin W v‖ ^ 2 = ‖v‖ ^ 2 := by
    exact_mod_cast (by simpa using hinner :
      (‖Matrix.toEuclideanLin W v‖ : ℂ) ^ 2 = (‖v‖ : ℂ) ^ 2)
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private lemma majoranaVec_mem_unitaryGroup' (m : ℕ) (x : Sphere (2 * m)) :
    majoranaVec m (x : EuclideanSpace ℝ (Fin (2 * m))) ∈
      Matrix.unitaryGroup (Fin m → Bool) ℂ := by
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose, (majoranaVec_isHermitian m _).eq,
    majoranaVec_mul_self_of_mem_sphere]

private lemma majoranaVec_map_star_mem_unitaryGroup (m : ℕ) (x : Sphere (2 * m)) :
    (majoranaVec m (x : EuclideanSpace ℝ (Fin (2 * m)))).map star ∈
      Matrix.unitaryGroup (Fin m → Bool) ℂ :=
  map_star_mem_unitaryGroup_iff.mpr (majoranaVec_mem_unitaryGroup' m x)

private lemma strategy_A_mem_unitaryGroup {n : ℕ} {dA dB : Type*} [Fintype dA] [DecidableEq dA]
    [Fintype dB] [DecidableEq dB] (S : QuantumStrategy (Sphere n) (Sphere n) dA dB)
    (x : Sphere n) : S.A x ∈ Matrix.unitaryGroup dA ℂ :=
  ((mem_unitaryGroup_and_sq_eq_one_iff_isHermitian_and_sq_eq_one _).mpr
    ⟨S.isHermitian_A x, S.sq_A x⟩).1

private lemma strategy_B_mem_unitaryGroup {n : ℕ} {dA dB : Type*} [Fintype dA] [DecidableEq dA]
    [Fintype dB] [DecidableEq dB] (S : QuantumStrategy (Sphere n) (Sphere n) dA dB)
    (x : Sphere n) : S.B x ∈ Matrix.unitaryGroup dB ℂ :=
  ((mem_unitaryGroup_and_sq_eq_one_iff_isHermitian_and_sq_eq_one _).mpr
    ⟨S.isHermitian_B x, S.sq_B x⟩).1

private lemma list_prod_majorana_mem_unitaryGroup (m : ℕ) (xs : List (Sphere (2 * m))) :
    (xs.map fun x : Sphere (2 * m) ↦ majoranaVec m (x : Euc (2 * m))).prod ∈
      Matrix.unitaryGroup (Fin m → Bool) ℂ :=
  Submonoid.list_prod_mem _ fun _ hM ↦ by
    obtain ⟨x, _, hx⟩ := List.mem_map.mp hM; exact hx ▸ majoranaVec_mem_unitaryGroup' m x

private lemma list_prod_majorana_map_star_mem_unitaryGroup (m : ℕ)
    (xs : List (Sphere (2 * m))) :
    (xs.map fun x : Sphere (2 * m) ↦ (majoranaVec m (x : Euc (2 * m))).map star).prod ∈
      Matrix.unitaryGroup (Fin m → Bool) ℂ :=
  Submonoid.list_prod_mem _ fun _ hM ↦ by
    obtain ⟨x, _, hx⟩ := List.mem_map.mp hM
    exact hx ▸ majoranaVec_map_star_mem_unitaryGroup m x

private lemma measurable_dep_fin' {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {N : ℕ} {k : α → Fin N} (hk : Measurable k) {F : Fin N → α → β}
    (hF : ∀ c : Fin N, Measurable (F c)) : Measurable (fun a ↦ F (k a) a) := fun s hs ↦ by
  have hpre : (fun a ↦ F (k a) a) ⁻¹' s = ⋃ c : Fin N, k ⁻¹' {c} ∩ F c ⁻¹' s := by ext a; simp
  rw [hpre]
  exact MeasurableSet.iUnion fun c ↦
    (hk (MeasurableSingletonClass.measurableSet_singleton c)).inter (hF c hs)

private lemma measurable_matrix_list_prod' {α d : Type*} [MeasurableSpace α] [Fintype d]
    [DecidableEq d] {k : ℕ} {f : Fin k → α → Matrix d d ℂ} (hf : ∀ j, Measurable (f j)) :
    Measurable (fun a ↦ (List.ofFn fun j ↦ f j a).prod) := by
  induction k with
  | zero => simp [measurable_const]
  | succ k ih =>
    simp only [List.ofFn_succ, List.prod_cons]
    have htail := ih fun j ↦ hf j.succ
    refine Measurable.of_eval_matrix _ fun x y ↦ ?_
    simp only [Matrix.mul_apply]
    exact Finset.measurable_sum Finset.univ fun m _ ↦
      ((hf 0).eval_matrix (i := x) (j := m)).mul (htail.eval_matrix (i := m) (j := y))

private lemma matrix_map_star_one {d : Type*} [DecidableEq d] :
    (1 : Matrix d d ℂ).map star = 1 := by
  ext i j; simp [Matrix.one_apply]

private lemma matrix_map_star_mul {d₁ d₂ d₃ : Type*} [Fintype d₂]
    (A : Matrix d₁ d₂ ℂ) (B : Matrix d₂ d₃ ℂ) :
    (A * B).map star = A.map star * B.map star := by
  ext i j; simp [Matrix.mul_apply, map_sum, map_mul]

private lemma matrix_map_star_list_prod {d : Type*} [Fintype d] [DecidableEq d]
    (L : List (Matrix d d ℂ)) :
    L.prod.map star = (L.map fun M ↦ M.map star).prod := by
  induction L with
  | nil => rw [List.prod_nil, List.map_nil, List.prod_nil, matrix_map_star_one]
  | cons M L ih => rw [List.prod_cons, List.map_cons, List.prod_cons, matrix_map_star_mul, ih]

private lemma meas_mat_mul {Ω d₁ d₂ d₃ : Type*} [MeasurableSpace Ω] [Fintype d₂]
    {A : Ω → Matrix d₁ d₂ ℂ} {B : Ω → Matrix d₂ d₃ ℂ}
    (hA : Measurable A) (hB : Measurable B) : Measurable (fun ω ↦ A ω * B ω) :=
  Measurable.of_eval_matrix _ fun i j ↦
    Finset.measurable_sum Finset.univ fun k _ ↦
      (hA.eval_matrix (i := i) (j := k)).mul (hB.eval_matrix (i := k) (j := j))

private lemma meas_mat_sub {Ω d₁ d₂ : Type*} [MeasurableSpace Ω]
    {A B : Ω → Matrix d₁ d₂ ℂ} (hA : Measurable A) (hB : Measurable B) :
    Measurable (fun ω ↦ A ω - B ω) :=
  Measurable.of_eval_matrix _ fun i j ↦
    (hA.eval_matrix (i := i) (j := j)).sub (hB.eval_matrix (i := i) (j := j))

private lemma meas_mat_kron {Ω d₁ d₂ d₃ d₄ : Type*} [MeasurableSpace Ω]
    {A : Ω → Matrix d₁ d₂ ℂ} {B : Ω → Matrix d₃ d₄ ℂ}
    (hA : Measurable A) (hB : Measurable B) : Measurable (fun ω ↦ A ω ⊗ₖ B ω) :=
  Measurable.of_eval_matrix _ fun _ _ ↦ hA.eval_matrix.mul hB.eval_matrix

private lemma meas_mat_map_star {Ω d₁ d₂ : Type*} [MeasurableSpace Ω]
    {A : Ω → Matrix d₁ d₂ ℂ} (hA : Measurable A) :
    Measurable (fun ω ↦ (A ω).map star) :=
  Measurable.of_eval_matrix _ fun i j ↦
    Complex.continuous_conj.measurable.comp (hA.eval_matrix (i := i) (j := j))

private lemma meas_majoranaVec_sphere {Ω : Type*} [MeasurableSpace Ω] (m : ℕ)
    {x : Ω → Sphere (2 * m)} (hx : Measurable x) :
    Measurable (fun ω ↦ majoranaVec m (x ω : Euc (2 * m))) := by
  refine Measurable.of_eval_matrix _ fun a b ↦ ?_
  simp only [majoranaVec_def, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
  exact (Complex.continuous_ofReal.measurable.comp
    (((continuous_apply i).comp (PiLp.continuous_ofLp 2 _)).measurable.comp
      (measurable_subtype_coe.comp hx))).mul measurable_const

private lemma meas_stateSeminormSq {Ω dH dK : Type*} [MeasurableSpace Ω]
    [Fintype dH] [Fintype dK] (ρ : Matrix dH dH ℂ) {T : Ω → Matrix dK dH ℂ}
    (hT : Measurable T) : Measurable (fun ω ↦ stateSeminormSq ρ (T ω)) := by
  have hTH : Measurable (fun ω ↦ (T ω)ᴴ) :=
    Measurable.of_eval_matrix _ fun i j ↦
      Complex.continuous_conj.measurable.comp (hT.eval_matrix (i := j) (j := i))
  have hM : Measurable (fun ω ↦ (T ω)ᴴ * T ω * ρ) :=
    meas_mat_mul (meas_mat_mul hTH hT) (measurable_const (a := ρ))
  refine Complex.continuous_re.measurable.comp ?_
  exact Finset.measurable_sum Finset.univ fun i _ ↦ hM.eval_matrix (i := i) (j := i)

private lemma meas_eLin_norm_sq {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    {M : Ω → Matrix ι ι ℂ} (hM : Measurable M) (ψ : EuclideanSpace ℂ ι) :
    Measurable (fun ω ↦ ‖Matrix.toEuclideanLin (M ω) ψ‖ ^ 2) := by
  have hvec : Measurable (fun ω ↦ Matrix.toEuclideanLin (M ω) ψ) := by
    refine (PiLp.continuous_toLp 2 (fun _ : ι ↦ ℂ)).measurable.comp
      (measurable_pi_iff.mpr fun i ↦ ?_)
    change Measurable (fun ω ↦ ∑ j : ι, M ω i j * ψ.ofLp j)
    exact Finset.measurable_sum Finset.univ fun j _ ↦
      (hM.eval_matrix (i := i) (j := j)).mul measurable_const
  exact (continuous_norm.measurable.comp hvec).pow_const 2

private lemma stateSeminormSq_sub_le_four {dH dK : Type*} [Fintype dH] [DecidableEq dH]
    [Fintype dK] {ρ : Matrix dH dH ℂ} (hρ : IsDensityMatrix ρ)
    {X Y : Matrix dK dH ℂ} (hX : IsComplexIsometry X) (hY : IsComplexIsometry Y) :
    stateSeminormSq ρ (X - Y) ≤ 4 := by
  have h1 : ∀ {Z : Matrix dK dH ℂ}, IsComplexIsometry Z → stateSeminormSq ρ Z = 1 := by
    intro Z hZ
    rw [stateSeminormSq_def, isComplexIsometry_iff.mp hZ, Matrix.one_mul,
      (isDensityMatrix_iff.mp hρ).2, Complex.one_re]
  calc stateSeminormSq ρ (X - Y)
      ≤ 2 * stateSeminormSq ρ X + 2 * stateSeminormSq ρ Y :=
        stateSeminormSq_sub_le (isDensityMatrix_iff.mp hρ).1 X Y
    _ = 4 := by rw [h1 hX, h1 hY]; norm_num

end PrivateHelpers

/-! ### 1. Haar Symmetrization & Fubini Argument (`self-testing.tex:647-666`) -/

section HaarSymmetrization

/-- Expansion of `spinRep m g` along the rotated decomposition of `h = (pinRotAut R).symm g`
(`self-testing.tex:659`). -/
theorem spinRep_eq_pinSign_smul_prod_rot {m : ℕ} (hm : 1 ≤ m)
    (R : Matrix.specialOrthogonalGroup (Fin (2 * m)) ℝ) (g : PinGroup (2 * m)) :
    let h := (pinRotAut R).symm g
    spinRep m g = (pinSign h : ℂ) • (List.ofFn fun j : Fin (pinLen h).val ↦
      majoranaVec m (specialOrthActSphere R (pinVec h ⟨j.val,
        Nat.lt_of_lt_of_le j.isLt (Nat.lt_succ_iff.mp (pinLen h).isLt)⟩) :
        EuclideanSpace ℝ (Fin (2 * m)))).prod := by
  intro h
  conv_lhs => rw [pinDecomp_pinRotAut_symm R g]
  rw [map_mul, map_list_prod, List.map_ofFn]
  have hprod : (List.ofFn ((spinRep m) ∘ fun j : Fin (pinLen h).val ↦ pinGen
      ⟨Matrix.toEuclideanLin (R : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ)
        (pinVec h ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.lt_succ_iff.mp (pinLen h).isLt)⟩ :
          Euc (2 * m)),
      by rw [mem_sphere_zero_iff_norm, ← coe_specialOrthActSphere R, norm_coe_sphere]⟩)).prod =
      (List.ofFn fun j : Fin (pinLen h).val ↦ majoranaVec m (specialOrthActSphere R
        (pinVec h ⟨j.val, Nat.lt_of_lt_of_le j.isLt
          (Nat.lt_succ_iff.mp (pinLen h).isLt)⟩) : Euc (2 * m))).prod := by
    refine congrArg List.prod (List.ext_getElem (by simp) fun k _ _ ↦ ?_)
    simp [Function.comp_def, coe_specialOrthActSphere]
  rw [hprod]
  rcases pinSign_eq_one_or_neg_one h with hs | hs
  · rw [ite_eq_left_iff.mpr fun hne ↦ (hne hs).elim, map_one, one_mul, hs,
      Complex.ofReal_one, one_smul]
  · rw [ite_eq_right_iff.mpr fun h1 ↦ by linarith, spinRep_pinNegOne hm, hs,
      Complex.ofReal_neg, Complex.ofReal_one, neg_one_smul, neg_one_mul]

private lemma spinRep_map_star_eq_pinSign_smul_prod_rot {m : ℕ} (hm : 1 ≤ m)
    (R : SOrth (2 * m)) (g : PinGroup (2 * m)) :
    let h := (pinRotAut R).symm g
    (spinRep m g).map star = (pinSign h : ℂ) • (List.ofFn fun j : Fin (pinLen h).val ↦
      (majoranaVec m (specialOrthActSphere R (pinVec h ⟨j.val,
        Nat.lt_of_lt_of_le j.isLt (Nat.lt_succ_iff.mp (pinLen h).isLt)⟩) :
        Euc (2 * m))).map star).prod := by
  intro h
  have h1 := congrArg (fun M : Matrix (Fin m → Bool) (Fin m → Bool) ℂ ↦ M.map star)
    (spinRep_eq_pinSign_smul_prod_rot hm R g)
  have hsmul : ∀ (r : ℝ) (M : Matrix (Fin m → Bool) (Fin m → Bool) ℂ),
      ((r : ℂ) • M).map star = (r : ℂ) • M.map star := fun r M ↦ by ext i j; simp
  rw [hsmul, matrix_map_star_list_prod, List.map_ofFn] at h1
  exact h1

private lemma integral_list_map_specialOrthActSphere_le {n : ℕ} (hn : 2 ≤ n)
    {f : Sphere n → ℝ} (hf_meas : Measurable f) (hf_nonneg : ∀ x, 0 ≤ f x)
    (hf_bdd : ∀ x, f x ≤ 4) {B : ℝ} (hf_int : (∫ x : Sphere n, f x ∂sigmaMeasure n) ≤ B)
    (xs : List (Sphere n)) :
    Integrable (fun R : SOrth n ↦ (xs.map fun u ↦ f (specialOrthActSphere R u)).sum)
        (TauCeti.haarProb (SOrth n)) ∧
      (∫ R : SOrth n, (xs.map fun u ↦ f (specialOrthActSphere R u)).sum
        ∂TauCeti.haarProb (SOrth n)) ≤ (xs.length : ℝ) * B := by
  have : IsProbabilityMeasure (sigmaMeasure n) := isProbabilityMeasure_sigmaMeasure (by omega)
  have hf_sig : Integrable f (sigmaMeasure n) := Integrable.of_bound hf_meas.aestronglyMeasurable 4
    (ae_of_all _ fun x ↦ (Real.norm_eq_abs _).trans_le
      ((abs_of_nonneg (hf_nonneg x)).trans_le (hf_bdd x)))
  have hterm (u : Sphere n) : Integrable (fun R : SOrth n ↦ f (specialOrthActSphere R u))
      (TauCeti.haarProb (SOrth n)) ∧
      (∫ R : SOrth n, f (specialOrthActSphere R u) ∂TauCeti.haarProb (SOrth n)) ≤ B := by
    have hm : Measurable (fun R : SOrth n ↦ specialOrthActSphere R u) :=
      measurable_specialOrthActSphere.comp (measurable_id.prodMk measurable_const)
    have hmap : (TauCeti.haarProb (SOrth n)).map (fun R : SOrth n ↦ specialOrthActSphere R u) =
        sigmaMeasure n := haarProb_map_specialOrthActSphere hn u
    have hf' : Integrable f
        ((TauCeti.haarProb (SOrth n)).map (fun R : SOrth n ↦ specialOrthActSphere R u)) :=
      hmap.symm ▸ hf_sig
    refine ⟨(integrable_map_measure hf'.aestronglyMeasurable hm.aemeasurable).mp hf', ?_⟩
    rw [← integral_map hm.aemeasurable hf'.aestronglyMeasurable, hmap]
    exact hf_int
  induction xs with
  | nil => simp
  | cons u t ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    refine ⟨(hterm u).1.add ih.1, ?_⟩
    rw [integral_add (hterm u).1 ih.1]
    have hadd := add_le_add (hterm u).2 ih.2
    linarith

private noncomputable def pinVecList (n : ℕ) (h : PinGroup n) : List (Sphere n) :=
  List.ofFn fun j : Fin (pinLen h).val ↦ pinVec h ⟨j.val,
    Nat.lt_of_lt_of_le j.isLt (Nat.lt_succ_iff.mp (pinLen h).isLt)⟩

private lemma length_pinVecList_le (n : ℕ) (h : PinGroup n) :
    ((pinVecList n h).length : ℝ) ≤ (n : ℝ) := by
  simp only [pinVecList, List.length_ofFn]
  exact_mod_cast Nat.lt_succ_iff.mp (pinLen h).isLt

private lemma measurable_rotListProd {n : ℕ} {d : Type*} [Fintype d] [DecidableEq d]
    {M : Sphere n → Matrix d d ℂ} (hM : Measurable M) :
    Measurable (fun p : SOrth n × PinGroup n ↦
      ((pinVecList n p.2).map fun u ↦ M (specialOrthActSphere p.1 u)).prod) := by
  let G (c : Fin (n + 1)) (p : SOrth n × PinGroup n) : Matrix d d ℂ :=
    (List.ofFn fun j : Fin c.val ↦
      M (specialOrthActSphere p.1 (pinVec p.2 ⟨j.val, by omega⟩))).prod
  have hG (c : Fin (n + 1)) : Measurable (G c) :=
    measurable_matrix_list_prod' fun j ↦ hM.comp
      (measurable_specialOrthActSphere.comp (measurable_fst.prodMk
        ((measurable_pinVec ⟨j.val, by omega⟩).comp measurable_snd)))
  have heq : (fun p : SOrth n × PinGroup n ↦
      ((pinVecList n p.2).map fun u ↦ M (specialOrthActSphere p.1 u)).prod) =
      fun p ↦ G (pinLen p.2) p := by
    ext p a b; simp only [pinVecList, List.map_ofFn, G, Function.comp_def]
  rw [heq]
  exact measurable_dep_fin' (measurable_pinLen.comp measurable_snd) hG

private lemma double_haar_spin_bound {m : ℕ} (hm : 1 ≤ m)
    {ε C_cons C_obs : ℝ} (hε : 0 ≤ ε) (hC_cons : 0 ≤ C_cons) (hC_obs : 0 ≤ C_obs)
    (f F : SOrth (2 * m) → PinGroup (2 * m) → ℝ)
    (hf_eq : ∀ R g, f R g = F R ((pinRotAut R).symm g))
    (hF_meas : Measurable (Function.uncurry F))
    (hF_nonneg : ∀ R h, 0 ≤ F R h) (hF_bdd : ∀ R h, F R h ≤ 4)
    (obs cons : Sphere (2 * m) → ℝ)
    (hobs_meas : Measurable obs) (hobs_nonneg : ∀ x, 0 ≤ obs x) (hobs_bdd : ∀ x, obs x ≤ 4)
    (hobs_int : (∫ x : Sphere (2 * m), obs x ∂sigmaMeasure (2 * m)) ≤ C_obs * (2 * (m : ℝ)) * ε)
    (hcons_meas : Measurable cons) (hcons_nonneg : ∀ x, 0 ≤ cons x) (hcons_bdd : ∀ x, cons x ≤ 4)
    (hcons_int : (∫ x : Sphere (2 * m), cons x ∂sigmaMeasure (2 * m)) ≤ C_cons * ε)
    (hpt : ∀ R h, F R h ≤ 5 * ((pinVecList (2 * m) h).length : ℝ) *
      (((pinVecList (2 * m) h).map fun u ↦ obs (specialOrthActSphere R u)).sum +
        ((pinVecList (2 * m) h).map fun u ↦ cons (specialOrthActSphere R u)).sum)) :
    (∫ R : SOrth (2 * m), ∫ g : PinGroup (2 * m), f R g
      ∂TauCeti.haarProb (PinGroup (2 * m)) ∂TauCeti.haarProb (SOrth (2 * m))) ≤
        5 * (C_obs + C_cons) * (2 * (m : ℝ)) ^ 3 * ε := by
  let μSO := TauCeti.haarProb (SOrth (2 * m))
  let μPin := TauCeti.haarProb (PinGroup (2 * m))
  have hF_int : Integrable (Function.uncurry F) (μSO.prod μPin) :=
    Integrable.of_bound hF_meas.aestronglyMeasurable 4 (ae_of_all _ fun p ↦
      (Real.norm_eq_abs _).trans_le ((abs_of_nonneg (hF_nonneg p.1 p.2)).trans_le
        (hF_bdd p.1 p.2)))
  have hrot_eq (R : SOrth (2 * m)) :
      (∫ g : PinGroup (2 * m), f R g ∂μPin) = ∫ h : PinGroup (2 * m), F R h ∂μPin := by
    simp_rw [hf_eq R]
    have hmp := (pinRotAut_symm_measurePreserving R).map_eq
    have hm_aut : Measurable (pinRotAut R).symm :=
      measurable_pinRotAut_symm.comp (measurable_const.prodMk measurable_id)
    have hFR_meas : Measurable (F R) := hF_meas.of_uncurry_left
    have hFR_int : Integrable (F R) μPin := Integrable.of_bound hFR_meas.aestronglyMeasurable 4
      (ae_of_all _ fun h ↦ (Real.norm_eq_abs _).trans_le
        ((abs_of_nonneg (hF_nonneg R h)).trans_le (hF_bdd R h)))
    have hFR_int' : Integrable (F R) (μPin.map (pinRotAut R).symm) := hmp.symm ▸ hFR_int
    exact (integral_map hm_aut.aemeasurable hFR_int'.aestronglyMeasurable).symm.trans (by rw [hmp])
  have houter_bound (h : PinGroup (2 * m)) :
      (∫ R : SOrth (2 * m), F R h ∂μSO) ≤ 5 * (C_obs + C_cons) * (2 * (m : ℝ)) ^ 3 * ε := by
    have hm2 : 2 ≤ 2 * m := by omega
    have hxs_len : ((pinVecList (2 * m) h).length : ℝ) ≤ 2 * (m : ℝ) := by
      have hlen := length_pinVecList_le (2 * m) h
      push_cast at hlen
      exact hlen
    have hFR_meas : Measurable (fun R ↦ F R h) := hF_meas.of_uncurry_right
    have hFR_int : Integrable (fun R ↦ F R h) μSO := Integrable.of_bound
      hFR_meas.aestronglyMeasurable 4 (ae_of_all _ fun R ↦
        (Real.norm_eq_abs _).trans_le ((abs_of_nonneg (hF_nonneg R h)).trans_le (hF_bdd R h)))
    have hsum_obs := integral_list_map_specialOrthActSphere_le hm2 hobs_meas hobs_nonneg
      hobs_bdd hobs_int (pinVecList (2 * m) h)
    have hsum_cons := integral_list_map_specialOrthActSphere_le hm2 hcons_meas hcons_nonneg
      hcons_bdd hcons_int (pinVecList (2 * m) h)
    have hpt' (R : SOrth (2 * m)) : F R h ≤ 5 * (2 * (m : ℝ)) *
        ((pinVecList (2 * m) h).map fun u ↦ obs (specialOrthActSphere R u)).sum +
        5 * (2 * (m : ℝ)) *
        ((pinVecList (2 * m) h).map fun u ↦ cons (specialOrthActSphere R u)).sum := by
      have hnonneg_sum : 0 ≤
          ((pinVecList (2 * m) h).map fun u ↦ obs (specialOrthActSphere R u)).sum +
          ((pinVecList (2 * m) h).map fun u ↦ cons (specialOrthActSphere R u)).sum :=
        add_nonneg (List.sum_nonneg fun z hz ↦ by
          obtain ⟨u, _, rfl⟩ := List.mem_map.mp hz; exact hobs_nonneg _)
          (List.sum_nonneg fun z hz ↦ by
            obtain ⟨u, _, rfl⟩ := List.mem_map.mp hz; exact hcons_nonneg _)
      have h5 : 5 * ((pinVecList (2 * m) h).length : ℝ) ≤ 5 * (2 * (m : ℝ)) := by linarith
      have hbound := mul_le_mul_of_nonneg_right h5 hnonneg_sum
      linarith [hpt R h]
    have hrhs_int : Integrable (fun R : SOrth (2 * m) ↦ 5 * (2 * (m : ℝ)) *
        ((pinVecList (2 * m) h).map fun u ↦ obs (specialOrthActSphere R u)).sum +
        5 * (2 * (m : ℝ)) *
        ((pinVecList (2 * m) h).map fun u ↦ cons (specialOrthActSphere R u)).sum) μSO :=
      (hsum_obs.1.const_mul _).add (hsum_cons.1.const_mul _)
    have hint_le := integral_mono hFR_int hrhs_int hpt'
    rw [integral_add (hsum_obs.1.const_mul _) (hsum_cons.1.const_mul _),
      integral_const_mul, integral_const_mul] at hint_le
    have h1 : 5 * (2 * (m : ℝ)) * (∫ R : SOrth (2 * m),
        ((pinVecList (2 * m) h).map fun u ↦ obs (specialOrthActSphere R u)).sum ∂μSO) ≤
        5 * (2 * (m : ℝ)) * ((2 * (m : ℝ)) * (C_obs * (2 * (m : ℝ)) * ε)) :=
      mul_le_mul_of_nonneg_left (hsum_obs.2.trans (mul_le_mul_of_nonneg_right hxs_len
        (by positivity))) (by positivity)
    have h2 : 5 * (2 * (m : ℝ)) * (∫ R : SOrth (2 * m),
        ((pinVecList (2 * m) h).map fun u ↦ cons (specialOrthActSphere R u)).sum ∂μSO) ≤
        5 * (2 * (m : ℝ)) * ((2 * (m : ℝ)) * (C_cons * ε)) :=
      mul_le_mul_of_nonneg_left (hsum_cons.2.trans (mul_le_mul_of_nonneg_right hxs_len
        (by positivity))) (by positivity)
    have hm_real : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hgap : 5 * (C_obs + C_cons) * (2 * (m : ℝ)) ^ 3 * ε -
        (5 * (2 * (m : ℝ)) * ((2 * (m : ℝ)) * (C_obs * (2 * (m : ℝ)) * ε)) +
          5 * (2 * (m : ℝ)) * ((2 * (m : ℝ)) * (C_cons * ε))) =
        5 * (2 * (m : ℝ)) ^ 2 * C_cons * (2 * (m : ℝ) - 1) * ε := by ring
    have hnonneg_gap : 0 ≤ 5 * (2 * (m : ℝ)) ^ 2 * C_cons * (2 * (m : ℝ) - 1) * ε := by
      have hm21 : 0 ≤ 2 * (m : ℝ) - 1 := by linarith
      positivity
    linarith
  change (∫ R : SOrth (2 * m), ∫ g : PinGroup (2 * m), f R g ∂μPin ∂μSO) ≤ _
  simp_rw [hrot_eq]
  rw [integral_integral_swap hF_int]
  calc (∫ h : PinGroup (2 * m), ∫ R : SOrth (2 * m), F R h ∂μSO ∂μPin)
      ≤ ∫ _ : PinGroup (2 * m), 5 * (C_obs + C_cons) * (2 * (m : ℝ)) ^ 3 * ε ∂μPin :=
        integral_mono hF_int.integral_prod_right (integrable_const _) houter_bound
    _ = 5 * (C_obs + C_cons) * (2 * (m : ℝ)) ^ 3 * ε := by simp [μPin]

private lemma consistency_bdd_four {n : ℕ} {dA dB : Type*} [Fintype dA] [DecidableEq dA]
    [Fintype dB] [DecidableEq dB] (S : QuantumStrategy (Sphere n) (Sphere n) dA dB)
    (x : Sphere n) :
    ‖Matrix.toEuclideanLin (S.A x ⊗ₖ (1 : Matrix dB dB ℂ) -
      (1 : Matrix dA dA ℂ) ⊗ₖ S.B x) S.ψ‖ ^ 2 ≤ 4 := by
  have h1 : ‖Matrix.toEuclideanLin (S.A x ⊗ₖ (1 : Matrix dB dB ℂ)) S.ψ‖ = 1 := by
    rw [norm_toEuclideanLin_of_isComplexIsometry (isComplexIsometry_kronecker
      (isComplexIsometry_of_mem_unitaryGroup (strategy_A_mem_unitaryGroup S x))
      isComplexIsometry_one), S.norm_ψ]
  have h2 : ‖Matrix.toEuclideanLin ((1 : Matrix dA dA ℂ) ⊗ₖ S.B x) S.ψ‖ = 1 := by
    rw [norm_toEuclideanLin_of_isComplexIsometry (isComplexIsometry_kronecker
      isComplexIsometry_one (isComplexIsometry_of_mem_unitaryGroup
        (strategy_B_mem_unitaryGroup S x))), S.norm_ψ]
  have htri : ‖Matrix.toEuclideanLin (S.A x ⊗ₖ (1 : Matrix dB dB ℂ) -
      (1 : Matrix dA dA ℂ) ⊗ₖ S.B x) S.ψ‖ ≤ 2 := by
    rw [map_sub, LinearMap.sub_apply]
    exact (norm_sub_le _ _).trans (by rw [h1, h2]; norm_num)
  nlinarith [norm_nonneg (Matrix.toEuclideanLin (S.A x ⊗ₖ (1 : Matrix dB dB ℂ) -
    (1 : Matrix dA dA ℂ) ⊗ₖ S.B x) S.ψ)]

/-- Lifting Majorana self-testing and consistency bounds on `S^{2m-1}` to double Haar-averaged
spin-representation bounds on `SO(2m) × Pin(2m)` (`self-testing.tex:647-666`). -/
theorem spin_self_testing_of_majorana_bounds
    {m : ℕ} (hm : 1 ≤ m) {ε C_cons C_obs : ℝ} (hε : 0 ≤ ε)
    (hC_cons : 0 ≤ C_cons) (hC_obs : 0 ≤ C_obs)
    {dA dB dA_aux dB_aux : Type*}
    [Fintype dA] [DecidableEq dA] [Fintype dB] [DecidableEq dB]
    [Fintype dA_aux] [DecidableEq dA_aux] [Fintype dB_aux] [DecidableEq dB_aux]
    {S : QuantumStrategy (Sphere (2 * m)) (Sphere (2 * m)) dA dB}
    {ΦA : Matrix ((Fin m → Bool) × dA_aux) dA ℂ} (hΦA : IsComplexIsometry ΦA)
    {ΦB : Matrix ((Fin m → Bool) × dB_aux) dB ℂ} (hΦB : IsComplexIsometry ΦB)
    (hcons : (∫ x : Sphere (2 * m),
      ‖Matrix.toEuclideanLin (S.A x ⊗ₖ (1 : Matrix dB dB ℂ) -
        (1 : Matrix dA dA ℂ) ⊗ₖ S.B x) S.ψ‖ ^ 2 ∂sigmaMeasure (2 * m)) ≤ C_cons * ε)
    (hobsA : (∫ x : Sphere (2 * m),
      stateSeminormSq (reducedStateA S.ψ)
        (ΦA * S.A x - (majoranaVec m (x : EuclideanSpace ℝ (Fin (2 * m))) ⊗ₖ
          (1 : Matrix dA_aux dA_aux ℂ)) * ΦA) ∂sigmaMeasure (2 * m)) ≤
      C_obs * (2 * (m : ℝ)) * ε)
    (hobsB : (∫ y : Sphere (2 * m),
      stateSeminormSq (reducedStateB S.ψ)
        (ΦB * S.B y - ((majoranaVec m (y : EuclideanSpace ℝ (Fin (2 * m)))).map star ⊗ₖ
          (1 : Matrix dB_aux dB_aux ℂ)) * ΦB) ∂sigmaMeasure (2 * m)) ≤
      C_obs * (2 * (m : ℝ)) * ε) :
    (∫ R : Matrix.specialOrthogonalGroup (Fin (2 * m)) ℝ,
      ∫ g : PinGroup (2 * m),
        stateSeminormSq (reducedStateA S.ψ)
          (ΦA * aliceSpinOp S R g - (spinRep m g ⊗ₖ
            (1 : Matrix dA_aux dA_aux ℂ)) * ΦA)
        ∂TauCeti.haarProb (PinGroup (2 * m))
      ∂TauCeti.haarProb (Matrix.specialOrthogonalGroup (Fin (2 * m)) ℝ)) ≤
        5 * (C_obs + C_cons) * (2 * (m : ℝ)) ^ 3 * ε ∧
    (∫ R : Matrix.specialOrthogonalGroup (Fin (2 * m)) ℝ,
      ∫ g : PinGroup (2 * m),
        stateSeminormSq (reducedStateB S.ψ)
          (ΦB * bobSpinOp S R g - ((spinRep m g).map star ⊗ₖ
            (1 : Matrix dB_aux dB_aux ℂ)) * ΦB)
        ∂TauCeti.haarProb (PinGroup (2 * m))
      ∂TauCeti.haarProb (Matrix.specialOrthogonalGroup (Fin (2 * m)) ℝ)) ≤
        5 * (C_obs + C_cons) * (2 * (m : ℝ)) ^ 3 * ε := by
  let cons : Sphere (2 * m) → ℝ := fun x ↦
    ‖Matrix.toEuclideanLin (S.A x ⊗ₖ (1 : Matrix dB dB ℂ) -
      (1 : Matrix dA dA ℂ) ⊗ₖ S.B x) S.ψ‖ ^ 2
  have hcons_meas : Measurable cons :=
    meas_eLin_norm_sq (meas_mat_sub (meas_mat_kron S.measurable_A measurable_const)
      (meas_mat_kron measurable_const S.measurable_B)) S.ψ
  have hcons_nonneg (x : Sphere (2 * m)) : 0 ≤ cons x := sq_nonneg _
  have hcons_bdd (x : Sphere (2 * m)) : cons x ≤ 4 := consistency_bdd_four S x
  refine ⟨?_, ?_⟩
  · let PA (R : SOrth (2 * m)) (h : PinGroup (2 * m)) : Matrix dA dA ℂ :=
      ((pinVecList (2 * m) h).map (fun u ↦ S.A (specialOrthActSphere R u))).prod
    let PG (R : SOrth (2 * m)) (h : PinGroup (2 * m)) :
        Matrix (Fin m → Bool) (Fin m → Bool) ℂ :=
      ((pinVecList (2 * m) h).map fun u ↦
        majoranaVec m (specialOrthActSphere R u : Euc (2 * m))).prod
    let f : SOrth (2 * m) → PinGroup (2 * m) → ℝ := fun R g ↦
      stateSeminormSq (reducedStateA S.ψ) (ΦA * aliceSpinOp S R g -
        (spinRep m g ⊗ₖ (1 : Matrix dA_aux dA_aux ℂ)) * ΦA)
    let F : SOrth (2 * m) → PinGroup (2 * m) → ℝ := fun R h ↦
      stateSeminormSq (reducedStateA S.ψ) (ΦA * PA R h -
        (PG R h ⊗ₖ (1 : Matrix dA_aux dA_aux ℂ)) * ΦA)
    let obsA : Sphere (2 * m) → ℝ := fun x ↦
      stateSeminormSq (reducedStateA S.ψ) (ΦA * S.A x -
        (majoranaVec m (x : Euc (2 * m)) ⊗ₖ (1 : Matrix dA_aux dA_aux ℂ)) * ΦA)
    refine double_haar_spin_bound hm hε hC_cons hC_obs f F (fun R g ↦ ?_) ?_ ?_ ?_
      obsA cons ?_ (fun _ ↦ stateSeminormSq_nonneg (posSemidef_reducedStateA S.ψ) _)
      (fun x ↦ stateSeminormSq_sub_le_four (isDensityMatrix_reducedStateA S.norm_ψ)
        (isComplexIsometry_mul hΦA (isComplexIsometry_of_mem_unitaryGroup
          (strategy_A_mem_unitaryGroup S x)))
        (isComplexIsometry_mul (isComplexIsometry_kronecker (isComplexIsometry_of_mem_unitaryGroup
          (majoranaVec_mem_unitaryGroup' m x)) isComplexIsometry_one) hΦA))
      hobsA hcons_meas hcons_nonneg hcons_bdd hcons fun R h ↦ ?_
    · let h := (pinRotAut R).symm g
      have hPA : aliceSpinOp S R g = (pinSign h : ℂ) • PA R h := by
        rw [aliceSpinOp_def]; dsimp only [PA, pinVecList, h]; rw [List.map_ofFn]; rfl
      have hPG : spinRep m g = (pinSign h : ℂ) • PG R h := by
        rw [spinRep_eq_pinSign_smul_prod_rot hm R g]
        dsimp only [PG, pinVecList, h]; rw [List.map_ofFn]; rfl
      have hmat : ΦA * aliceSpinOp S R g -
          (spinRep m g ⊗ₖ (1 : Matrix dA_aux dA_aux ℂ)) * ΦA =
          (pinSign h : ℂ) • (ΦA * PA R h - (PG R h ⊗ₖ (1 : Matrix dA_aux dA_aux ℂ)) * ΦA) := by
        rw [hPA, hPG, Matrix.mul_smul, smul_kronecker, Matrix.smul_mul, smul_sub]
      have hnorm : ‖(pinSign h : ℂ)‖ ^ 2 = 1 := by
        rcases pinSign_eq_one_or_neg_one h with hs | hs <;> simp [hs]
      dsimp only [f, F]; rw [hmat, stateSeminormSq_smul, hnorm, one_mul]
    · have hPA_meas : Measurable (fun p : SOrth (2 * m) × PinGroup (2 * m) ↦ PA p.1 p.2) :=
        measurable_rotListProd S.measurable_A
      have hPG_meas : Measurable (fun p : SOrth (2 * m) × PinGroup (2 * m) ↦ PG p.1 p.2) :=
        measurable_rotListProd (meas_majoranaVec_sphere m measurable_id)
      exact meas_stateSeminormSq _ (meas_mat_sub (meas_mat_mul measurable_const hPA_meas)
        (meas_mat_mul (meas_mat_kron hPG_meas measurable_const) measurable_const))
    · intro R h; exact stateSeminormSq_nonneg (posSemidef_reducedStateA S.ψ) _
    · intro R h
      have hPA_u : PA R h ∈ Matrix.unitaryGroup dA ℂ :=
        Submonoid.list_prod_mem _ fun _ hM ↦ by
          obtain ⟨u, _, rfl⟩ := List.mem_map.mp hM
          exact strategy_A_mem_unitaryGroup S _
      have hPG_u : PG R h ∈ Matrix.unitaryGroup (Fin m → Bool) ℂ := by
        dsimp only [PG]
        rw [show (List.map (fun u ↦ majoranaVec m (specialOrthActSphere R u : Euc (2 * m)))
          (pinVecList (2 * m) h)).prod =
          ((pinVecList (2 * m) h).map (specialOrthActSphere R) |>.map
            fun x : Sphere (2 * m) ↦ majoranaVec m (x : Euc (2 * m))).prod by
          rw [List.map_map]; rfl]
        exact list_prod_majorana_mem_unitaryGroup m _
      exact stateSeminormSq_sub_le_four (isDensityMatrix_reducedStateA S.norm_ψ)
        (isComplexIsometry_mul hΦA (isComplexIsometry_of_mem_unitaryGroup hPA_u))
        (isComplexIsometry_mul (isComplexIsometry_kronecker
          (isComplexIsometry_of_mem_unitaryGroup hPG_u) isComplexIsometry_one) hΦA)
    · exact meas_stateSeminormSq _ (meas_mat_sub (meas_mat_mul measurable_const S.measurable_A)
        (meas_mat_mul (meas_mat_kron (meas_majoranaVec_sphere m measurable_id) measurable_const)
          measurable_const))
    · have hsq := alice_list_prod_error_sq_le S hΦA
        ((pinVecList (2 * m) h).map (specialOrthActSphere R))
      simpa only [List.length_map, List.map_map, Function.comp_def] using hsq
  · let PB (R : SOrth (2 * m)) (h : PinGroup (2 * m)) : Matrix dB dB ℂ :=
      ((pinVecList (2 * m) h).map (fun u ↦ S.B (specialOrthActSphere R u))).prod
    let PG (R : SOrth (2 * m)) (h : PinGroup (2 * m)) :
        Matrix (Fin m → Bool) (Fin m → Bool) ℂ :=
      ((pinVecList (2 * m) h).map fun u ↦
        (majoranaVec m (specialOrthActSphere R u : Euc (2 * m))).map star).prod
    let f : SOrth (2 * m) → PinGroup (2 * m) → ℝ := fun R g ↦
      stateSeminormSq (reducedStateB S.ψ) (ΦB * bobSpinOp S R g -
        ((spinRep m g).map star ⊗ₖ (1 : Matrix dB_aux dB_aux ℂ)) * ΦB)
    let F : SOrth (2 * m) → PinGroup (2 * m) → ℝ := fun R h ↦
      stateSeminormSq (reducedStateB S.ψ) (ΦB * PB R h -
        (PG R h ⊗ₖ (1 : Matrix dB_aux dB_aux ℂ)) * ΦB)
    let obsB : Sphere (2 * m) → ℝ := fun y ↦
      stateSeminormSq (reducedStateB S.ψ) (ΦB * S.B y -
        ((majoranaVec m (y : Euc (2 * m))).map star ⊗ₖ (1 : Matrix dB_aux dB_aux ℂ)) * ΦB)
    refine double_haar_spin_bound hm hε hC_cons hC_obs f F (fun R g ↦ ?_) ?_ ?_ ?_
      obsB cons ?_ (fun _ ↦ stateSeminormSq_nonneg (posSemidef_reducedStateB S.ψ) _)
      (fun y ↦ stateSeminormSq_sub_le_four (isDensityMatrix_reducedStateB S.norm_ψ)
        (isComplexIsometry_mul hΦB (isComplexIsometry_of_mem_unitaryGroup
          (strategy_B_mem_unitaryGroup S y)))
        (isComplexIsometry_mul (isComplexIsometry_kronecker (isComplexIsometry_of_mem_unitaryGroup
          (majoranaVec_map_star_mem_unitaryGroup m y)) isComplexIsometry_one) hΦB))
      hobsB hcons_meas hcons_nonneg hcons_bdd hcons fun R h ↦ ?_
    · let h := (pinRotAut R).symm g
      have hPB : bobSpinOp S R g = (pinSign h : ℂ) • PB R h := by
        rw [bobSpinOp_def]; dsimp only [PB, pinVecList, h]; rw [List.map_ofFn]; rfl
      have hPG : (spinRep m g).map star = (pinSign h : ℂ) • PG R h := by
        rw [spinRep_map_star_eq_pinSign_smul_prod_rot hm R g]
        dsimp only [PG, pinVecList, h]; rw [List.map_ofFn]; rfl
      have hmat : ΦB * bobSpinOp S R g -
          ((spinRep m g).map star ⊗ₖ (1 : Matrix dB_aux dB_aux ℂ)) * ΦB =
          (pinSign h : ℂ) • (ΦB * PB R h - (PG R h ⊗ₖ (1 : Matrix dB_aux dB_aux ℂ)) * ΦB) := by
        rw [hPB, hPG, Matrix.mul_smul, smul_kronecker, Matrix.smul_mul, smul_sub]
      have hnorm : ‖(pinSign h : ℂ)‖ ^ 2 = 1 := by
        rcases pinSign_eq_one_or_neg_one h with hs | hs <;> simp [hs]
      dsimp only [f, F]; rw [hmat, stateSeminormSq_smul, hnorm, one_mul]
    · have hPB_meas : Measurable (fun p : SOrth (2 * m) × PinGroup (2 * m) ↦ PB p.1 p.2) :=
        measurable_rotListProd S.measurable_B
      have hPG_meas : Measurable (fun p : SOrth (2 * m) × PinGroup (2 * m) ↦ PG p.1 p.2) :=
        measurable_rotListProd (meas_mat_map_star (meas_majoranaVec_sphere m measurable_id))
      exact meas_stateSeminormSq _ (meas_mat_sub (meas_mat_mul measurable_const hPB_meas)
        (meas_mat_mul (meas_mat_kron hPG_meas measurable_const) measurable_const))
    · intro R h; exact stateSeminormSq_nonneg (posSemidef_reducedStateB S.ψ) _
    · intro R h
      have hPB_u : PB R h ∈ Matrix.unitaryGroup dB ℂ :=
        Submonoid.list_prod_mem _ fun _ hM ↦ by
          obtain ⟨u, _, rfl⟩ := List.mem_map.mp hM
          exact strategy_B_mem_unitaryGroup S _
      have hPG_u : PG R h ∈ Matrix.unitaryGroup (Fin m → Bool) ℂ := by
        dsimp only [PG]
        rw [show (List.map (fun u ↦ (majoranaVec m (specialOrthActSphere R u : Euc (2 * m))).map
          star) (pinVecList (2 * m) h)).prod =
          ((pinVecList (2 * m) h).map (specialOrthActSphere R) |>.map
            fun x : Sphere (2 * m) ↦ (majoranaVec m (x : Euc (2 * m))).map star).prod by
          rw [List.map_map]; rfl]
        exact list_prod_majorana_map_star_mem_unitaryGroup m _
      exact stateSeminormSq_sub_le_four (isDensityMatrix_reducedStateB S.norm_ψ)
        (isComplexIsometry_mul hΦB (isComplexIsometry_of_mem_unitaryGroup hPB_u))
        (isComplexIsometry_mul (isComplexIsometry_kronecker
          (isComplexIsometry_of_mem_unitaryGroup hPG_u) isComplexIsometry_one) hΦB)
    · exact meas_stateSeminormSq _ (meas_mat_sub (meas_mat_mul measurable_const S.measurable_B)
        (meas_mat_mul (meas_mat_kron (meas_mat_map_star (meas_majoranaVec_sphere m measurable_id))
          measurable_const) measurable_const))
    · have hsq := bob_list_prod_error_sq_le S hΦB
        ((pinVecList (2 * m) h).map (specialOrthActSphere R))
      simpa only [List.length_map, List.map_map, Function.comp_def] using hsq

end HaarSymmetrization

/-! ### 2. Main Spin-Representation Self-Testing Theorems (`thm:spinselftest`,
`thm:intro-spinselftest`) -/

section SpinSelfTestTheorems

universe uA uB

private lemma prob_integral_le_const {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {f : α → ℝ} {C : ℝ} (hC : 0 ≤ C) (hf : ∀ x, f x ≤ C) :
    (∫ x, f x ∂μ) ≤ C := by
  by_cases hi : Integrable f μ
  · exact (integral_mono hi (integrable_const C) hf).trans_eq (by simp)
  · rw [integral_undef hi]; exact hC

private def embId (m : ℕ) (d : Type*) [DecidableEq d] : Matrix ((Fin m → Bool) × d) d ℂ :=
  Matrix.of fun p j ↦ if p.1 = (fun _ ↦ false) ∧ p.2 = j then 1 else 0

private lemma embId_isom (m : ℕ) (d : Type*) [Fintype d] [DecidableEq d] :
    IsComplexIsometry (embId m d) := by
  rw [isComplexIsometry_iff]; ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, embId, of_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single (fun _ ↦ false) (fun _ _ hb ↦ by simp [hb]) (by simp),
    Finset.sum_eq_single i (fun _ _ hki ↦ by simp [hki]) (by simp)]
  by_cases hij : i = j <;> simp [hij, Matrix.one_apply]

/-- **Theorem 5.11 (, `self-testing.tex:621-627`)**: for any $m \ge 1$,
$0 \le \varepsilon < 1$, and any $\varepsilon$-optimal quantum strategy $S$ for $G_{2m}$, the same
local isometries $\Phi_A, \Phi_B$ and auxiliary unit state $|\mathrm{aux}\rangle$ from Majorana
self-testing (`thm:self-testing`) also certify the rotated spin-group operators $A_R(g), B_R(g)$
against the spin representation $\Gamma(g)$ on average over
$(R, g) \sim \mathrm{Haar}(\mathrm{SO}(2m)) \times \mathrm{Haar}(\mathrm{Pin}(2m))$ within
$69920 (2m)^3 \varepsilon$. -/
theorem spin_self_testing {m : ℕ} (hm : 1 ≤ m) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    {dA : Type uA} {dB : Type uB} [Fintype dA] [DecidableEq dA] [Fintype dB] [DecidableEq dB]
    (S : QuantumStrategy (Sphere (2 * m)) (Sphere (2 * m)) dA dB)
    (hopt : (grothendieckGame (2 * m) (by omega)).IsEpsOptimalQuantum ε S) :
    ∃ (dA_aux : Type uA) (dB_aux : Type uB) (_ : Fintype dA_aux) (_ : DecidableEq dA_aux)
      (_ : Fintype dB_aux) (_ : DecidableEq dB_aux)
      (ΦA : Matrix ((Fin m → Bool) × dA_aux) dA ℂ)
      (ΦB : Matrix ((Fin m → Bool) × dB_aux) dB ℂ)
      (aux : EuclideanSpace ℂ (dA_aux × dB_aux)),
      IsComplexIsometry ΦA ∧ IsComplexIsometry ΦB ∧ ‖aux‖ = 1 ∧
        ‖regroupBipartiteVec (Matrix.toEuclideanLin (ΦA ⊗ₖ ΦB) S.ψ) -
            tensorVec (maxEntangledState m) aux‖ ^ 2 ≤
          27960 * (2 * (m : ℝ)) ^ 2 * ε ∧
        (∫ x : Sphere (2 * m),
          stateSeminormSq (reducedStateA S.ψ)
            (ΦA * S.A x -
              (majoranaVec m (x : EuclideanSpace ℝ (Fin (2 * m))) ⊗ₖ 1) * ΦA)
          ∂sigmaMeasure (2 * m)) ≤ 13980 * (2 * (m : ℝ)) * ε ∧
        (∫ y : Sphere (2 * m),
          stateSeminormSq (reducedStateB S.ψ)
            (ΦB * S.B y -
              ((majoranaVec m (y : EuclideanSpace ℝ (Fin (2 * m)))).map star ⊗ₖ 1) * ΦB)
          ∂sigmaMeasure (2 * m)) ≤ 13980 * (2 * (m : ℝ)) * ε ∧
        (∫ R : Matrix.specialOrthogonalGroup (Fin (2 * m)) ℝ,
          ∫ g : PinGroup (2 * m),
            stateSeminormSq (reducedStateA S.ψ)
              (ΦA * aliceSpinOp S R g -
                (spinRep m g ⊗ₖ (1 : Matrix dA_aux dA_aux ℂ)) * ΦA)
            ∂TauCeti.haarProb (PinGroup (2 * m))
          ∂TauCeti.haarProb (Matrix.specialOrthogonalGroup (Fin (2 * m)) ℝ)) ≤
            69920 * (2 * (m : ℝ)) ^ 3 * ε ∧
        (∫ R : Matrix.specialOrthogonalGroup (Fin (2 * m)) ℝ,
          ∫ g : PinGroup (2 * m),
            stateSeminormSq (reducedStateB S.ψ)
              (ΦB * bobSpinOp S R g -
                ((spinRep m g).map star ⊗ₖ (1 : Matrix dB_aux dB_aux ℂ)) * ΦB)
            ∂TauCeti.haarProb (PinGroup (2 * m))
          ∂TauCeti.haarProb (Matrix.specialOrthogonalGroup (Fin (2 * m)) ℝ)) ≤
            69920 * (2 * (m : ℝ)) ^ 3 * ε := by
  obtain ⟨dA_aux, dB_aux, h1, h2, h3, h4, ΦA, ΦB, aux, hΦA, hΦB, haux, hst, hobsA, hobsB⟩ :=
    majorana_self_testing hm hε0 hε1 S hopt
  have hcons := average_consistency_bound (by omega : 1 ≤ 2 * m) hopt
  obtain ⟨hspinA, hspinB⟩ := spin_self_testing_of_majorana_bounds hm hε0
    (by norm_num : (0 : ℝ) ≤ 4) (by norm_num : (0 : ℝ) ≤ 13980)
    hΦA hΦB hcons hobsA hobsB
  refine ⟨dA_aux, dB_aux, h1, h2, h3, h4, ΦA, ΦB, aux, hΦA, hΦB, haux, hst, hobsA, hobsB, ?_, ?_⟩
  · exact hspinA.trans_eq (by ring)
  · exact hspinB.trans_eq (by ring)

/-- **Theorem 1.2 (, `intro.tex:103-109`)**: there exist universal
constants $C_1, C_2, C_3 > 0$ such that for all $m \ge 1$ and every quantum strategy $S$ achieving
bias at least $(1 - \varepsilon)\beta_{\mathrm{q}}(G_{2m})$, local isometries $\Phi_A, \Phi_B$ and
a unit auxiliary state $|\mathrm{aux}\rangle$ satisfy the Majorana self-testing guarantees and
simultaneously certify the rotated spin-group operators $A_R(g), B_R(g)$ against $\Gamma(g)$ within
$C_3 (2m)^3 \varepsilon$ in purification norm. -/
theorem intro_spin_self_testing :
    ∃ C₁ > (0 : ℝ), ∃ C₂ > (0 : ℝ), ∃ C₃ > (0 : ℝ),
      ∀ {m : ℕ} (hm : 1 ≤ m) {ε : ℝ} {dA : Type uA} {dB : Type uB}
        [Fintype dA] [DecidableEq dA] [Fintype dB] [DecidableEq dB]
        (S : QuantumStrategy (Sphere (2 * m)) (Sphere (2 * m)) dA dB),
        (1 - ε) * (grothendieckGame (2 * m) (by omega)).optQuantumBias ≤
          (grothendieckGame (2 * m) (by omega)).quantumBias S →
        ∃ (dA_aux : Type uA) (dB_aux : Type uB) (_ : Fintype dA_aux) (_ : DecidableEq dA_aux)
          (_ : Fintype dB_aux) (_ : DecidableEq dB_aux)
          (ΦA : Matrix ((Fin m → Bool) × dA_aux) dA ℂ)
          (ΦB : Matrix ((Fin m → Bool) × dB_aux) dB ℂ)
          (aux : EuclideanSpace ℂ (dA_aux × dB_aux)),
          IsComplexIsometry ΦA ∧ IsComplexIsometry ΦB ∧ ‖aux‖ = 1 ∧
            ‖regroupBipartiteVec (Matrix.toEuclideanLin (ΦA ⊗ₖ ΦB) S.ψ) -
                tensorVec (maxEntangledState m) aux‖ ^ 2 ≤
              C₁ * (2 * (m : ℝ)) ^ 2 * ε ∧
            (∫ x : Sphere (2 * m),
              ‖Matrix.toEuclideanLin ((ΦA * S.A x -
                  (majoranaVec m (x : EuclideanSpace ℝ (Fin (2 * m))) ⊗ₖ 1) * ΦA) ⊗ₖ
                (1 : Matrix dB dB ℂ)) S.ψ‖ ^ 2
              ∂sigmaMeasure (2 * m)) ≤ C₂ * (2 * (m : ℝ)) * ε ∧
            (∫ y : Sphere (2 * m),
              ‖Matrix.toEuclideanLin ((1 : Matrix dA dA ℂ) ⊗ₖ
                (ΦB * S.B y -
                  ((majoranaVec m (y : EuclideanSpace ℝ (Fin (2 * m)))).map star ⊗ₖ 1) *
                    ΦB))
                S.ψ‖ ^ 2
              ∂sigmaMeasure (2 * m)) ≤ C₂ * (2 * (m : ℝ)) * ε ∧
            (∫ R : Matrix.specialOrthogonalGroup (Fin (2 * m)) ℝ,
              ∫ g : PinGroup (2 * m),
                ‖Matrix.toEuclideanLin ((ΦA * aliceSpinOp S R g -
                    (spinRep m g ⊗ₖ (1 : Matrix dA_aux dA_aux ℂ)) * ΦA) ⊗ₖ
                  (1 : Matrix dB dB ℂ)) S.ψ‖ ^ 2
                ∂TauCeti.haarProb (PinGroup (2 * m))
              ∂TauCeti.haarProb (Matrix.specialOrthogonalGroup (Fin (2 * m)) ℝ)) ≤
                C₃ * (2 * (m : ℝ)) ^ 3 * ε ∧
            (∫ R : Matrix.specialOrthogonalGroup (Fin (2 * m)) ℝ,
              ∫ g : PinGroup (2 * m),
                ‖Matrix.toEuclideanLin ((1 : Matrix dA dA ℂ) ⊗ₖ
                  (ΦB * bobSpinOp S R g -
                    ((spinRep m g).map star ⊗ₖ (1 : Matrix dB_aux dB_aux ℂ)) * ΦB)) S.ψ‖ ^ 2
                ∂TauCeti.haarProb (PinGroup (2 * m))
              ∂TauCeti.haarProb (Matrix.specialOrthogonalGroup (Fin (2 * m)) ℝ)) ≤
                C₃ * (2 * (m : ℝ)) ^ 3 * ε := by
  refine ⟨27960, by norm_num, 13980, by norm_num, 69920, by norm_num,
    fun {m} hm {ε} {dA dB} _ _ _ _ S hopt ↦ ?_⟩
  have hε0 : 0 ≤ ε := by
    have hq := (grothendieckGame (2 * m) (by omega)).quantumBias_le_optQuantumBias S
    have hp : 0 < (grothendieckGame (2 * m) (by omega)).optQuantumBias := by
      rw [grothendieckGame_optQuantumBias (by omega)]
      have := zConst_pos (by omega : 1 ≤ 2 * m); positivity
    nlinarith
  by_cases hε1 : ε < 1
  · obtain ⟨dA_aux, dB_aux, h1, h2, h3, h4, ΦA, ΦB, aux,
        hΦA, hΦB, haux, hst, ha, hb, hsa, hsb⟩ :=
      spin_self_testing hm hε0 hε1 S
        ((XORGame.isEpsOptimalQuantum_iff (grothendieckGame (2 * m) (by omega)) ε S).mpr hopt)
    simp_rw [← stateSeminormSq_reducedStateA, ← stateSeminormSq_reducedStateB]
    exact ⟨dA_aux, dB_aux, h1, h2, h3, h4, ΦA, ΦB, aux, hΦA, hΦB, haux, hst, ha, hb, hsa, hsb⟩
  · have hε_ge1 : 1 ≤ ε := not_lt.mp hε1
    have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have := isProbabilityMeasure_sigmaMeasure (by omega : 1 ≤ 2 * m)
    have hρA := isDensityMatrix_reducedStateA S.norm_ψ
    have hρB := isDensityMatrix_reducedStateB S.norm_ψ
    have hI := embId_isom m dA
    have hIB := embId_isom m dB
    refine ⟨dA, dB, inferInstance, inferInstance, inferInstance, inferInstance,
      embId m dA, embId m dB, S.ψ, hI, hIB, S.norm_ψ, ?_, ?_, ?_, ?_, ?_⟩
    · have htri : ‖regroupBipartiteVec (toEuclideanLin (embId m dA ⊗ₖ embId m dB) S.ψ) -
          tensorVec (maxEntangledState m) S.ψ‖ ≤ 2 := (norm_sub_le _ _).trans <| by
        rw [regroupBipartiteVec.norm_map, norm_toEuclideanLin_of_isComplexIsometry
          (isComplexIsometry_kronecker hI hIB) S.ψ, norm_tensorVec, norm_maxEntangledState,
          S.norm_ψ]
        norm_num
      nlinarith [norm_nonneg (regroupBipartiteVec
        (toEuclideanLin (embId m dA ⊗ₖ embId m dB) S.ψ) - tensorVec (maxEntangledState m) S.ψ)]
    · simp_rw [← stateSeminormSq_reducedStateA]
      have h4 := prob_integral_le_const (μ := sigmaMeasure (2 * m)) (by norm_num : (0 : ℝ) ≤ 4)
        fun x : Sphere (2 * m) ↦
          stateSeminormSq_sub_le_four hρA (isComplexIsometry_mul hI
            (isComplexIsometry_of_mem_unitaryGroup (strategy_A_mem_unitaryGroup S x)))
            (isComplexIsometry_mul (isComplexIsometry_kronecker
              (isComplexIsometry_of_mem_unitaryGroup (majoranaVec_mem_unitaryGroup' m x))
              isComplexIsometry_one) hI)
      nlinarith
    · simp_rw [← stateSeminormSq_reducedStateB]
      have h4 := prob_integral_le_const (μ := sigmaMeasure (2 * m)) (by norm_num : (0 : ℝ) ≤ 4)
        fun y : Sphere (2 * m) ↦
          stateSeminormSq_sub_le_four hρB (isComplexIsometry_mul hIB
            (isComplexIsometry_of_mem_unitaryGroup (strategy_B_mem_unitaryGroup S y)))
            (isComplexIsometry_mul (isComplexIsometry_kronecker
              (isComplexIsometry_of_mem_unitaryGroup (majoranaVec_map_star_mem_unitaryGroup m y))
              isComplexIsometry_one) hIB)
      nlinarith
    · simp_rw [← stateSeminormSq_reducedStateA]
      have h4 := prob_integral_le_const (μ := TauCeti.haarProb (SOrth (2 * m)))
        (by norm_num : (0 : ℝ) ≤ 4) fun R : SOrth (2 * m) ↦
          prob_integral_le_const (μ := TauCeti.haarProb (PinGroup (2 * m)))
            (by norm_num : (0 : ℝ) ≤ 4) fun g : PinGroup (2 * m) ↦
              stateSeminormSq_sub_le_four hρA (isComplexIsometry_mul hI
                (isComplexIsometry_of_mem_unitaryGroup (aliceSpinOp_mem_unitaryGroup S R g)))
                (isComplexIsometry_mul (isComplexIsometry_kronecker
                  (isComplexIsometry_of_mem_unitaryGroup (spinRep_mem_unitaryGroup m g))
                  isComplexIsometry_one) hI)
      have h2m3 : (1 : ℝ) ≤ (2 * (m : ℝ)) ^ 3 := one_le_pow₀ (by linarith)
      nlinarith
    · simp_rw [← stateSeminormSq_reducedStateB]
      have h4 := prob_integral_le_const (μ := TauCeti.haarProb (SOrth (2 * m)))
        (by norm_num : (0 : ℝ) ≤ 4) fun R : SOrth (2 * m) ↦
          prob_integral_le_const (μ := TauCeti.haarProb (PinGroup (2 * m)))
            (by norm_num : (0 : ℝ) ≤ 4) fun g : PinGroup (2 * m) ↦
              stateSeminormSq_sub_le_four hρB (isComplexIsometry_mul hIB
                (isComplexIsometry_of_mem_unitaryGroup (bobSpinOp_mem_unitaryGroup S R g)))
                (isComplexIsometry_mul (isComplexIsometry_kronecker
                  (isComplexIsometry_of_mem_unitaryGroup
                    (map_star_mem_unitaryGroup_iff.mpr (spinRep_mem_unitaryGroup m g)))
                  isComplexIsometry_one) hIB)
      have h2m3 : (1 : ℝ) ≤ (2 * (m : ℝ)) ^ 3 := one_le_pow₀ (by linarith)
      nlinarith

end SpinSelfTestTheorems

end Papers.arxiv_2610_06755
