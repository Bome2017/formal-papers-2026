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

public import Papers.arxiv_2610_06755.CliffordRelations
public import Papers.arxiv_2610_06755.PinSpinGroup

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Matrix.MeasurableSpace

/-!
# Rotated Spin-Group Operators and Telescoping Product Bounds

Formalizes the rotated operator extensions $A_R(g), B_R(g)$ on `PinGroup n` and the telescoping
product error bounds from Section 5.3
of Kulpe, Malavolta, Schmidt, and Walter (`arXiv:2610.06755v1`), lines 613–655, under standard
Lean axioms:

1. Rotated operator extensions `aliceSpinOp` ($A_R(g)$) and `bobSpinOp` ($B_R(g)$) on
   `PinGroup n`, unitarity (`aliceSpinOp_mem_unitaryGroup`, `bobSpinOp_mem_unitaryGroup`), and
   joint and marginal Borel measurability (`measurable_aliceSpinOp_uncurry`,
   `measurable_bobSpinOp_uncurry`, `measurable_aliceSpinOp`, `measurable_bobSpinOp`,
   `measurable_aliceSpinOp_left`, `measurable_bobSpinOp_left`).
2. List telescoping product error bounds (`alice_list_prod_error_le`, `bob_list_prod_error_le`)
   and their squared Cauchy–Schwarz forms (`alice_list_prod_error_sq_le`,
   `bob_list_prod_error_sq_le`).

## Source correspondence

* `self-testing.tex`, Section 5.3 (lines 613–655).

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

/-! ### 1. Rotated Spin-Group Operators `A_R(g)` and `B_R(g)` -/

section RotatedOperators

/-- Alice's rotated spin-group operator `A_R(g) = s(h) A(R x_1(h)) ⋯ A(R x_{k(h)}(h))`
with `h = α_R⁻¹(g)` (`self-testing.tex:613-616`). -/
noncomputable def aliceSpinOp {n : ℕ} {dA dB : Type*} [Fintype dA] [DecidableEq dA]
    [Fintype dB] [DecidableEq dB] (S : QuantumStrategy (Sphere n) (Sphere n) dA dB)
    (R : Matrix.specialOrthogonalGroup (Fin n) ℝ) (g : PinGroup n) : Matrix dA dA ℂ :=
  let h := (pinRotAut R).symm g
  (pinSign h : ℂ) • (List.ofFn fun j : Fin (pinLen h).val ↦
    S.A (specialOrthActSphere R (pinVec h ⟨j.val,
      Nat.lt_of_lt_of_le j.isLt (Nat.lt_succ_iff.mp (pinLen h).isLt)⟩))).prod

/-- Definitional expansion of `aliceSpinOp`. -/
theorem aliceSpinOp_def {n : ℕ} {dA dB : Type*} [Fintype dA] [DecidableEq dA]
    [Fintype dB] [DecidableEq dB] (S : QuantumStrategy (Sphere n) (Sphere n) dA dB)
    (R : Matrix.specialOrthogonalGroup (Fin n) ℝ) (g : PinGroup n) :
    aliceSpinOp S R g =
      let h := (pinRotAut R).symm g
      (pinSign h : ℂ) • (List.ofFn fun j : Fin (pinLen h).val ↦
        S.A (specialOrthActSphere R (pinVec h ⟨j.val,
          Nat.lt_of_lt_of_le j.isLt (Nat.lt_succ_iff.mp (pinLen h).isLt)⟩))).prod := by
  rw [aliceSpinOp]

/-- Bob's rotated spin-group operator `B_R(g) = s(h) B(R x_1(h)) ⋯ B(R x_{k(h)}(h))`
with `h = α_R⁻¹(g)` (`self-testing.tex:617`). -/
noncomputable def bobSpinOp {n : ℕ} {dA dB : Type*} [Fintype dA] [DecidableEq dA]
    [Fintype dB] [DecidableEq dB] (S : QuantumStrategy (Sphere n) (Sphere n) dA dB)
    (R : Matrix.specialOrthogonalGroup (Fin n) ℝ) (g : PinGroup n) : Matrix dB dB ℂ :=
  let h := (pinRotAut R).symm g
  (pinSign h : ℂ) • (List.ofFn fun j : Fin (pinLen h).val ↦
    S.B (specialOrthActSphere R (pinVec h ⟨j.val,
      Nat.lt_of_lt_of_le j.isLt (Nat.lt_succ_iff.mp (pinLen h).isLt)⟩))).prod

/-- Definitional expansion of `bobSpinOp`. -/
theorem bobSpinOp_def {n : ℕ} {dA dB : Type*} [Fintype dA] [DecidableEq dA]
    [Fintype dB] [DecidableEq dB] (S : QuantumStrategy (Sphere n) (Sphere n) dA dB)
    (R : Matrix.specialOrthogonalGroup (Fin n) ℝ) (g : PinGroup n) :
    bobSpinOp S R g =
      let h := (pinRotAut R).symm g
      (pinSign h : ℂ) • (List.ofFn fun j : Fin (pinLen h).val ↦
        S.B (specialOrthActSphere R (pinVec h ⟨j.val,
          Nat.lt_of_lt_of_le j.isLt (Nat.lt_succ_iff.mp (pinLen h).isLt)⟩))).prod := by
  rw [bobSpinOp]

private lemma sign_smul_mem_unitaryGroup {d : Type*} [Fintype d] [DecidableEq d]
    {s : ℝ} (hs : s = 1 ∨ s = -1) {U : Matrix d d ℂ} (hU : U ∈ Matrix.unitaryGroup d ℂ) :
    (s : ℂ) • U ∈ Matrix.unitaryGroup d ℂ := by
  rcases hs with rfl | rfl
  · simpa using hU
  · rw [Complex.ofReal_neg, Complex.ofReal_one, neg_one_smul, mem_unitaryGroup_iff',
      star_eq_conjTranspose, conjTranspose_neg, neg_mul_neg]
    exact mem_unitaryGroup_iff'.mp hU

/-- Every rotated operator `aliceSpinOp S R g` is unitary. -/
theorem aliceSpinOp_mem_unitaryGroup {n : ℕ} {dA dB : Type*} [Fintype dA] [DecidableEq dA]
    [Fintype dB] [DecidableEq dB] (S : QuantumStrategy (Sphere n) (Sphere n) dA dB)
    (R : Matrix.specialOrthogonalGroup (Fin n) ℝ) (g : PinGroup n) :
    aliceSpinOp S R g ∈ Matrix.unitaryGroup dA ℂ := by
  rw [aliceSpinOp_def]
  let h := (pinRotAut R).symm g
  refine sign_smul_mem_unitaryGroup (pinSign_eq_one_or_neg_one h)
    (Submonoid.list_prod_mem _ fun _ hM ↦ ?_)
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hM
  exact ((mem_unitaryGroup_and_sq_eq_one_iff_isHermitian_and_sq_eq_one _).mpr
    ⟨S.isHermitian_A _, S.sq_A _⟩).1

/-- Every rotated operator `bobSpinOp S R g` is unitary. -/
theorem bobSpinOp_mem_unitaryGroup {n : ℕ} {dA dB : Type*} [Fintype dA] [DecidableEq dA]
    [Fintype dB] [DecidableEq dB] (S : QuantumStrategy (Sphere n) (Sphere n) dA dB)
    (R : Matrix.specialOrthogonalGroup (Fin n) ℝ) (g : PinGroup n) :
    bobSpinOp S R g ∈ Matrix.unitaryGroup dB ℂ := by
  rw [bobSpinOp_def]
  let h := (pinRotAut R).symm g
  refine sign_smul_mem_unitaryGroup (pinSign_eq_one_or_neg_one h)
    (Submonoid.list_prod_mem _ fun _ hM ↦ ?_)
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hM
  exact ((mem_unitaryGroup_and_sq_eq_one_iff_isHermitian_and_sq_eq_one _).mpr
    ⟨S.isHermitian_B _, S.sq_B _⟩).1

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

private lemma measurable_pinSpinProd_of_op {n : ℕ} {d : Type*} [Fintype d] [DecidableEq d]
    {M : Sphere n → Matrix d d ℂ} (hM : Measurable M) :
    Measurable (fun p : SOrth n × PinGroup n ↦
      (pinSign ((pinRotAut p.1).symm p.2) : ℂ) •
        (List.ofFn fun j : Fin (pinLen ((pinRotAut p.1).symm p.2)).val ↦
          M (specialOrthActSphere p.1 (pinVec ((pinRotAut p.1).symm p.2) ⟨j.val,
            Nat.lt_of_lt_of_le j.isLt
              (Nat.lt_succ_iff.mp (pinLen ((pinRotAut p.1).symm p.2)).isLt)⟩))).prod) := by
  have hφ : Measurable (fun p : SOrth n × PinGroup n ↦ (pinRotAut p.1).symm p.2) :=
    measurable_pinRotAut_symm
  have hsgn : Measurable (fun p : SOrth n × PinGroup n ↦
      (pinSign ((pinRotAut p.1).symm p.2) : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp (measurable_pinSign.comp hφ)
  have hlen : Measurable (fun p : SOrth n × PinGroup n ↦
      pinLen ((pinRotAut p.1).symm p.2)) :=
    measurable_pinLen.comp hφ
  let F (c : Fin (n + 1)) (p : SOrth n × PinGroup n) : Matrix d d ℂ :=
    (List.ofFn fun j : Fin c.val ↦
      M (specialOrthActSphere p.1 (pinVec ((pinRotAut p.1).symm p.2) ⟨j.val, by omega⟩))).prod
  have hF (c : Fin (n + 1)) : Measurable (F c) := by
    refine measurable_matrix_list_prod' fun j ↦ ?_
    have hv : Measurable (fun p : SOrth n × PinGroup n ↦
        pinVec ((pinRotAut p.1).symm p.2) ⟨j.val, by omega⟩) :=
      (measurable_pinVec ⟨j.val, by omega⟩).comp hφ
    exact hM.comp (measurable_specialOrthActSphere.comp (measurable_fst.prodMk hv))
  have hprod : Measurable (fun p : SOrth n × PinGroup n ↦
      F (pinLen ((pinRotAut p.1).symm p.2)) p) :=
    measurable_dep_fin' hlen hF
  refine Measurable.of_eval_matrix _ fun a b ↦ ?_
  simp only [Matrix.smul_apply, smul_eq_mul]
  exact hsgn.mul (hprod.eval_matrix (i := a) (j := b))

/-- Joint Borel measurability of `(R, g) ↦ aliceSpinOp S R g` on `SO(n) × Pin(n)`. -/
@[fun_prop]
theorem measurable_aliceSpinOp_uncurry {n : ℕ} {dA dB : Type*} [Fintype dA] [DecidableEq dA]
    [Fintype dB] [DecidableEq dB] (S : QuantumStrategy (Sphere n) (Sphere n) dA dB) :
    Measurable (fun p : Matrix.specialOrthogonalGroup (Fin n) ℝ × PinGroup n ↦
      aliceSpinOp S p.1 p.2) := by
  have heq : (fun p : SOrth n × PinGroup n ↦ aliceSpinOp S p.1 p.2) = fun p ↦
      (pinSign ((pinRotAut p.1).symm p.2) : ℂ) •
        (List.ofFn fun j : Fin (pinLen ((pinRotAut p.1).symm p.2)).val ↦
          S.A (specialOrthActSphere p.1 (pinVec ((pinRotAut p.1).symm p.2) ⟨j.val,
            Nat.lt_of_lt_of_le j.isLt
              (Nat.lt_succ_iff.mp (pinLen ((pinRotAut p.1).symm p.2)).isLt)⟩))).prod := by
    ext p a b; rw [aliceSpinOp_def]
  rw [heq]
  exact measurable_pinSpinProd_of_op S.measurable_A

/-- Joint Borel measurability of `(R, g) ↦ bobSpinOp S R g` on `SO(n) × Pin(n)`. -/
@[fun_prop]
theorem measurable_bobSpinOp_uncurry {n : ℕ} {dA dB : Type*} [Fintype dA] [DecidableEq dA]
    [Fintype dB] [DecidableEq dB] (S : QuantumStrategy (Sphere n) (Sphere n) dA dB) :
    Measurable (fun p : Matrix.specialOrthogonalGroup (Fin n) ℝ × PinGroup n ↦
      bobSpinOp S p.1 p.2) := by
  have heq : (fun p : SOrth n × PinGroup n ↦ bobSpinOp S p.1 p.2) = fun p ↦
      (pinSign ((pinRotAut p.1).symm p.2) : ℂ) •
        (List.ofFn fun j : Fin (pinLen ((pinRotAut p.1).symm p.2)).val ↦
          S.B (specialOrthActSphere p.1 (pinVec ((pinRotAut p.1).symm p.2) ⟨j.val,
            Nat.lt_of_lt_of_le j.isLt
              (Nat.lt_succ_iff.mp (pinLen ((pinRotAut p.1).symm p.2)).isLt)⟩))).prod := by
    ext p a b; rw [bobSpinOp_def]
  rw [heq]
  exact measurable_pinSpinProd_of_op S.measurable_B

/-- Borel measurability of `g ↦ aliceSpinOp S R g` on `Pin(n)` for fixed `R ∈ SO(n)`. -/
@[fun_prop]
theorem measurable_aliceSpinOp {n : ℕ} {dA dB : Type*} [Fintype dA] [DecidableEq dA]
    [Fintype dB] [DecidableEq dB] (S : QuantumStrategy (Sphere n) (Sphere n) dA dB)
    (R : Matrix.specialOrthogonalGroup (Fin n) ℝ) :
    Measurable (fun g : PinGroup n ↦ aliceSpinOp S R g) :=
  (measurable_aliceSpinOp_uncurry S).comp (measurable_const.prodMk measurable_id)

/-- Borel measurability of `g ↦ bobSpinOp S R g` on `Pin(n)` for fixed `R ∈ SO(n)`. -/
@[fun_prop]
theorem measurable_bobSpinOp {n : ℕ} {dA dB : Type*} [Fintype dA] [DecidableEq dA]
    [Fintype dB] [DecidableEq dB] (S : QuantumStrategy (Sphere n) (Sphere n) dA dB)
    (R : Matrix.specialOrthogonalGroup (Fin n) ℝ) :
    Measurable (fun g : PinGroup n ↦ bobSpinOp S R g) :=
  (measurable_bobSpinOp_uncurry S).comp (measurable_const.prodMk measurable_id)

/-- Borel measurability of `R ↦ aliceSpinOp S R g` on `SO(n)` for fixed `g ∈ Pin(n)`. -/
@[fun_prop]
theorem measurable_aliceSpinOp_left {n : ℕ} {dA dB : Type*} [Fintype dA] [DecidableEq dA]
    [Fintype dB] [DecidableEq dB] (S : QuantumStrategy (Sphere n) (Sphere n) dA dB)
    (g : PinGroup n) :
    Measurable (fun R : Matrix.specialOrthogonalGroup (Fin n) ℝ ↦ aliceSpinOp S R g) :=
  (measurable_aliceSpinOp_uncurry S).comp (measurable_id.prodMk measurable_const)

/-- Borel measurability of `R ↦ bobSpinOp S R g` on `SO(n)` for fixed `g ∈ Pin(n)`. -/
@[fun_prop]
theorem measurable_bobSpinOp_left {n : ℕ} {dA dB : Type*} [Fintype dA] [DecidableEq dA]
    [Fintype dB] [DecidableEq dB] (S : QuantumStrategy (Sphere n) (Sphere n) dA dB)
    (g : PinGroup n) :
    Measurable (fun R : Matrix.specialOrthogonalGroup (Fin n) ℝ ↦ bobSpinOp S R g) :=
  (measurable_bobSpinOp_uncurry S).comp (measurable_id.prodMk measurable_const)

end RotatedOperators

/-! ### 2. Telescoping Product Error Bounds (`self-testing.tex:638-655`) -/

section TelescopingBounds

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

private lemma norm_toEuclideanLin_isometry_mul {d₁ d₂ d₃ : Type*} [Fintype d₁]
    [Fintype d₂] [DecidableEq d₂] [Fintype d₃] [DecidableEq d₃]
    {W : Matrix d₁ d₂ ℂ} (hW : IsComplexIsometry W) (M : Matrix d₂ d₃ ℂ)
    (v : EuclideanSpace ℂ d₃) :
    ‖Matrix.toEuclideanLin (W * M) v‖ = ‖Matrix.toEuclideanLin M v‖ := by
  classical
  rw [toEuclideanLin_mul_rect, norm_toEuclideanLin_of_isComplexIsometry hW]

private lemma sub_kron' {l m p q : Type*} (A₁ A₂ : Matrix l m ℂ) (B : Matrix p q ℂ) :
    (A₁ - A₂) ⊗ₖ B = A₁ ⊗ₖ B - A₂ ⊗ₖ B := by ext; simp [sub_mul]

private lemma kron_sub' {l m p q : Type*} (A : Matrix l m ℂ) (B₁ B₂ : Matrix p q ℂ) :
    A ⊗ₖ (B₁ - B₂) = A ⊗ₖ B₁ - A ⊗ₖ B₂ := by ext; simp [mul_sub]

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

private lemma list_prod_A_mem_unitaryGroup {n : ℕ} {dA dB : Type*} [Fintype dA] [DecidableEq dA]
    [Fintype dB] [DecidableEq dB] (S : QuantumStrategy (Sphere n) (Sphere n) dA dB)
    (xs : List (Sphere n)) : (xs.map S.A).prod ∈ Matrix.unitaryGroup dA ℂ :=
  Submonoid.list_prod_mem _ fun _ hM ↦ by
    obtain ⟨x, _, hx⟩ := List.mem_map.mp hM; exact hx ▸ strategy_A_mem_unitaryGroup S x

private lemma list_prod_B_mem_unitaryGroup {n : ℕ} {dA dB : Type*} [Fintype dA] [DecidableEq dA]
    [Fintype dB] [DecidableEq dB] (S : QuantumStrategy (Sphere n) (Sphere n) dA dB)
    (xs : List (Sphere n)) : (xs.map S.B).prod ∈ Matrix.unitaryGroup dB ℂ :=
  Submonoid.list_prod_mem _ fun _ hM ↦ by
    obtain ⟨x, _, hx⟩ := List.mem_map.mp hM; exact hx ▸ strategy_B_mem_unitaryGroup S x

private lemma swap_A_to_B_rev_le {n : ℕ} {dA dB : Type*} [Fintype dA] [DecidableEq dA]
    [Fintype dB] [DecidableEq dB] (S : QuantumStrategy (Sphere n) (Sphere n) dA dB)
    (xs : List (Sphere n)) :
    ‖Matrix.toEuclideanLin ((xs.map S.A).prod ⊗ₖ (1 : Matrix dB dB ℂ) -
        (1 : Matrix dA dA ℂ) ⊗ₖ (xs.reverse.map S.B).prod) S.ψ‖ ≤
      (xs.map fun x ↦ ‖Matrix.toEuclideanLin (S.A x ⊗ₖ (1 : Matrix dB dB ℂ) -
        (1 : Matrix dA dA ℂ) ⊗ₖ S.B x) S.ψ‖).sum := by
  induction xs with
  | nil => simp
  | cons y r ih =>
    let A_r := (r.map S.A).prod
    let B_r := (r.reverse.map S.B).prod
    have hB_rev : ((y :: r).reverse.map S.B).prod = B_r * S.B y := by
      simp [B_r, List.reverse_cons, List.map_append, List.prod_append]
    have hid : (S.A y * A_r) ⊗ₖ (1 : Matrix dB dB ℂ) - (1 : Matrix dA dA ℂ) ⊗ₖ (B_r * S.B y) =
        (S.A y ⊗ₖ (1 : Matrix dB dB ℂ)) * (A_r ⊗ₖ (1 : Matrix dB dB ℂ) -
          (1 : Matrix dA dA ℂ) ⊗ₖ B_r) +
        ((1 : Matrix dA dA ℂ) ⊗ₖ B_r) * (S.A y ⊗ₖ (1 : Matrix dB dB ℂ) -
          (1 : Matrix dA dA ℂ) ⊗ₖ S.B y) := by
      simp only [Matrix.mul_sub, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
      abel
    have hA_iso : IsComplexIsometry (S.A y ⊗ₖ (1 : Matrix dB dB ℂ)) :=
      isComplexIsometry_kronecker (isComplexIsometry_of_mem_unitaryGroup
        (strategy_A_mem_unitaryGroup S y)) isComplexIsometry_one
    have hB_iso : IsComplexIsometry ((1 : Matrix dA dA ℂ) ⊗ₖ B_r) :=
      isComplexIsometry_kronecker isComplexIsometry_one (isComplexIsometry_of_mem_unitaryGroup
        (list_prod_B_mem_unitaryGroup S r.reverse))
    simp only [List.map_cons, List.prod_cons, List.sum_cons, hB_rev]
    rw [show (S.A y * A_r) ⊗ₖ (1 : Matrix dB dB ℂ) - (1 : Matrix dA dA ℂ) ⊗ₖ (B_r * S.B y) =
      _ from hid, map_add, LinearMap.add_apply]
    refine (norm_add_le _ _).trans ?_
    rw [norm_toEuclideanLin_isometry_mul hA_iso, norm_toEuclideanLin_isometry_mul hB_iso]
    linarith [ih]

private lemma swap_B_to_A_rev_le {n : ℕ} {dA dB : Type*} [Fintype dA] [DecidableEq dA]
    [Fintype dB] [DecidableEq dB] (S : QuantumStrategy (Sphere n) (Sphere n) dA dB)
    (xs : List (Sphere n)) :
    ‖Matrix.toEuclideanLin ((1 : Matrix dA dA ℂ) ⊗ₖ (xs.map S.B).prod -
        (xs.reverse.map S.A).prod ⊗ₖ (1 : Matrix dB dB ℂ)) S.ψ‖ ≤
      (xs.map fun x ↦ ‖Matrix.toEuclideanLin (S.A x ⊗ₖ (1 : Matrix dB dB ℂ) -
        (1 : Matrix dA dA ℂ) ⊗ₖ S.B x) S.ψ‖).sum := by
  induction xs with
  | nil => simp
  | cons y r ih =>
    let B_r := (r.map S.B).prod
    let A_r := (r.reverse.map S.A).prod
    have hA_rev : ((y :: r).reverse.map S.A).prod = A_r * S.A y := by
      simp [A_r, List.reverse_cons, List.map_append, List.prod_append]
    have hid : (1 : Matrix dA dA ℂ) ⊗ₖ (S.B y * B_r) - (A_r * S.A y) ⊗ₖ (1 : Matrix dB dB ℂ) =
        ((1 : Matrix dA dA ℂ) ⊗ₖ S.B y) * ((1 : Matrix dA dA ℂ) ⊗ₖ B_r -
          A_r ⊗ₖ (1 : Matrix dB dB ℂ)) +
        (A_r ⊗ₖ (1 : Matrix dB dB ℂ)) * ((1 : Matrix dA dA ℂ) ⊗ₖ S.B y -
          S.A y ⊗ₖ (1 : Matrix dB dB ℂ)) := by
      simp only [Matrix.mul_sub, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
      abel
    have hB_iso : IsComplexIsometry ((1 : Matrix dA dA ℂ) ⊗ₖ S.B y) :=
      isComplexIsometry_kronecker isComplexIsometry_one (isComplexIsometry_of_mem_unitaryGroup
        (strategy_B_mem_unitaryGroup S y))
    have hA_iso : IsComplexIsometry (A_r ⊗ₖ (1 : Matrix dB dB ℂ)) :=
      isComplexIsometry_kronecker (isComplexIsometry_of_mem_unitaryGroup
        (list_prod_A_mem_unitaryGroup S r.reverse)) isComplexIsometry_one
    simp only [List.map_cons, List.prod_cons, List.sum_cons, hA_rev]
    rw [show (1 : Matrix dA dA ℂ) ⊗ₖ (S.B y * B_r) - (A_r * S.A y) ⊗ₖ (1 : Matrix dB dB ℂ) =
      _ from hid, map_add, LinearMap.add_apply]
    refine (norm_add_le _ _).trans ?_
    rw [norm_toEuclideanLin_isometry_mul hB_iso, norm_toEuclideanLin_isometry_mul hA_iso,
      show (1 : Matrix dA dA ℂ) ⊗ₖ S.B y - S.A y ⊗ₖ (1 : Matrix dB dB ℂ) =
        -(S.A y ⊗ₖ (1 : Matrix dB dB ℂ) - (1 : Matrix dA dA ℂ) ⊗ₖ S.B y) by abel,
      map_neg, LinearMap.neg_apply, norm_neg]
    linarith [ih]

private lemma norm_add3_le {E : Type*} [SeminormedAddGroup E] (a b c : E) :
    ‖a + b + c‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ :=
  (norm_add_le (a + b) c).trans (add_le_add (norm_add_le a b) le_rfl)

private lemma alice_tail_swap_le {m : ℕ} {dA dB dA_aux : Type*}
    [Fintype dA] [DecidableEq dA] [Fintype dB] [DecidableEq dB]
    [Fintype dA_aux] [DecidableEq dA_aux]
    (S : QuantumStrategy (Sphere (2 * m)) (Sphere (2 * m)) dA dB)
    {ΦA : Matrix ((Fin m → Bool) × dA_aux) dA ℂ} (hΦA : IsComplexIsometry ΦA)
    (r : List (Sphere (2 * m))) :
    ‖Matrix.toEuclideanLin (ΦA ⊗ₖ (r.reverse.map S.B).prod -
        (((r.map fun x : Sphere (2 * m) ↦ majoranaVec m (x : Euc (2 * m))).prod ⊗ₖ
          (1 : Matrix dA_aux dA_aux ℂ)) * ΦA) ⊗ₖ (1 : Matrix dB dB ℂ)) S.ψ‖ ≤
      (r.map fun x ↦ stateSeminorm (reducedStateA S.ψ)
        (ΦA * S.A x - (majoranaVec m (x : Euc (2 * m)) ⊗ₖ
          (1 : Matrix dA_aux dA_aux ℂ)) * ΦA)).sum +
      (r.map fun x ↦ ‖Matrix.toEuclideanLin
        (S.A x ⊗ₖ (1 : Matrix dB dB ℂ) - (1 : Matrix dA dA ℂ) ⊗ₖ S.B x) S.ψ‖).sum := by
  induction r with
  | nil => simp
  | cons y r' ih =>
    let B_r' := (r'.reverse.map S.B).prod
    let G_r' := (r'.map fun x : Sphere (2 * m) ↦ majoranaVec m (x : Euc (2 * m))).prod
    let γy := majoranaVec m (y : Euc (2 * m))
    let I_aux : Matrix dA_aux dA_aux ℂ := 1
    let I_A : Matrix dA dA ℂ := 1
    let I_B : Matrix dB dB ℂ := 1
    let I_K : Matrix ((Fin m → Bool) × dA_aux) ((Fin m → Bool) × dA_aux) ℂ := 1
    have hB_rev : ((y :: r').reverse.map S.B).prod = B_r' * S.B y := by
      simp [B_r', List.reverse_cons, List.map_append, List.prod_append]
    have hid : ΦA ⊗ₖ (B_r' * S.B y) - (((γy * G_r') ⊗ₖ I_aux) * ΦA) ⊗ₖ I_B =
        (ΦA ⊗ₖ B_r') * (I_A ⊗ₖ S.B y - S.A y ⊗ₖ I_B) +
        (I_K ⊗ₖ B_r') * ((ΦA * S.A y - (γy ⊗ₖ I_aux) * ΦA) ⊗ₖ I_B) +
        ((γy ⊗ₖ I_aux) ⊗ₖ I_B) * (ΦA ⊗ₖ B_r' - ((G_r' ⊗ₖ I_aux) * ΦA) ⊗ₖ I_B) := by
      have ht1 : (ΦA ⊗ₖ B_r') * (I_A ⊗ₖ S.B y - S.A y ⊗ₖ I_B) =
          ΦA ⊗ₖ (B_r' * S.B y) - (ΦA * S.A y) ⊗ₖ B_r' := by
        rw [Matrix.mul_sub, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
          Matrix.mul_one, Matrix.mul_one]
      have ht2 : (I_K ⊗ₖ B_r') * ((ΦA * S.A y - (γy ⊗ₖ I_aux) * ΦA) ⊗ₖ I_B) =
          (ΦA * S.A y) ⊗ₖ B_r' - ((γy ⊗ₖ I_aux) * ΦA) ⊗ₖ B_r' := by
        rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, sub_kron']
      have ht3 : ((γy ⊗ₖ I_aux) ⊗ₖ I_B) * (ΦA ⊗ₖ B_r' - ((G_r' ⊗ₖ I_aux) * ΦA) ⊗ₖ I_B) =
          ((γy ⊗ₖ I_aux) * ΦA) ⊗ₖ B_r' - (((γy * G_r') ⊗ₖ I_aux) * ΦA) ⊗ₖ I_B := by
        rw [Matrix.mul_sub, ← Matrix.mul_kronecker_mul, Matrix.one_mul, ← Matrix.mul_kronecker_mul,
          Matrix.one_mul, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
      rw [ht1, ht2, ht3]; abel
    have hΦB_iso : IsComplexIsometry (ΦA ⊗ₖ B_r') :=
      isComplexIsometry_kronecker hΦA (isComplexIsometry_of_mem_unitaryGroup
        (list_prod_B_mem_unitaryGroup S r'.reverse))
    have hKB_iso : IsComplexIsometry (I_K ⊗ₖ B_r') :=
      isComplexIsometry_kronecker isComplexIsometry_one (isComplexIsometry_of_mem_unitaryGroup
        (list_prod_B_mem_unitaryGroup S r'.reverse))
    have hγ_iso : IsComplexIsometry ((γy ⊗ₖ I_aux) ⊗ₖ I_B) :=
      isComplexIsometry_kronecker (isComplexIsometry_kronecker
        (isComplexIsometry_of_mem_unitaryGroup (majoranaVec_mem_unitaryGroup' m y))
        isComplexIsometry_one) isComplexIsometry_one
    simp only [List.map_cons, List.prod_cons, List.sum_cons, hB_rev]
    rw [show ΦA ⊗ₖ (B_r' * S.B y) - (((γy * G_r') ⊗ₖ I_aux) * ΦA) ⊗ₖ I_B = _ from hid,
      map_add, LinearMap.add_apply, map_add, LinearMap.add_apply]
    refine (norm_add3_le _ _ _).trans ?_
    rw [norm_toEuclideanLin_isometry_mul hΦB_iso, norm_toEuclideanLin_isometry_mul hKB_iso,
      norm_toEuclideanLin_isometry_mul hγ_iso,
      show I_A ⊗ₖ S.B y - S.A y ⊗ₖ I_B = -(S.A y ⊗ₖ I_B - I_A ⊗ₖ S.B y) by abel,
      map_neg, LinearMap.neg_apply, norm_neg, ← stateSeminorm_reducedStateA]
    linarith [ih]

private lemma bob_tail_swap_le {m : ℕ} {dA dB dB_aux : Type*}
    [Fintype dA] [DecidableEq dA] [Fintype dB] [DecidableEq dB]
    [Fintype dB_aux] [DecidableEq dB_aux]
    (S : QuantumStrategy (Sphere (2 * m)) (Sphere (2 * m)) dA dB)
    {ΦB : Matrix ((Fin m → Bool) × dB_aux) dB ℂ} (hΦB : IsComplexIsometry ΦB)
    (r : List (Sphere (2 * m))) :
    ‖Matrix.toEuclideanLin ((r.reverse.map S.A).prod ⊗ₖ ΦB -
        (1 : Matrix dA dA ℂ) ⊗ₖ (((r.map fun x : Sphere (2 * m) ↦
          (majoranaVec m (x : Euc (2 * m))).map star).prod ⊗ₖ
            (1 : Matrix dB_aux dB_aux ℂ)) * ΦB)) S.ψ‖ ≤
      (r.map fun x ↦ stateSeminorm (reducedStateB S.ψ)
        (ΦB * S.B x - ((majoranaVec m (x : Euc (2 * m))).map star ⊗ₖ
          (1 : Matrix dB_aux dB_aux ℂ)) * ΦB)).sum +
      (r.map fun x ↦ ‖Matrix.toEuclideanLin
        (S.A x ⊗ₖ (1 : Matrix dB dB ℂ) - (1 : Matrix dA dA ℂ) ⊗ₖ S.B x) S.ψ‖).sum := by
  induction r with
  | nil => simp
  | cons y r' ih =>
    let A_r' := (r'.reverse.map S.A).prod
    let G_r' := (r'.map fun x : Sphere (2 * m) ↦ (majoranaVec m (x : Euc (2 * m))).map star).prod
    let γy := (majoranaVec m (y : Euc (2 * m))).map star
    let I_aux : Matrix dB_aux dB_aux ℂ := 1
    let I_A : Matrix dA dA ℂ := 1
    let I_B : Matrix dB dB ℂ := 1
    let I_K : Matrix ((Fin m → Bool) × dB_aux) ((Fin m → Bool) × dB_aux) ℂ := 1
    have hA_rev : ((y :: r').reverse.map S.A).prod = A_r' * S.A y := by
      simp [A_r', List.reverse_cons, List.map_append, List.prod_append]
    have hid : (A_r' * S.A y) ⊗ₖ ΦB - I_A ⊗ₖ (((γy * G_r') ⊗ₖ I_aux) * ΦB) =
        (A_r' ⊗ₖ ΦB) * (S.A y ⊗ₖ I_B - I_A ⊗ₖ S.B y) +
        (A_r' ⊗ₖ I_K) * (I_A ⊗ₖ (ΦB * S.B y - (γy ⊗ₖ I_aux) * ΦB)) +
        (I_A ⊗ₖ (γy ⊗ₖ I_aux)) * (A_r' ⊗ₖ ΦB - I_A ⊗ₖ ((G_r' ⊗ₖ I_aux) * ΦB)) := by
      have ht1 : (A_r' ⊗ₖ ΦB) * (S.A y ⊗ₖ I_B - I_A ⊗ₖ S.B y) =
          (A_r' * S.A y) ⊗ₖ ΦB - A_r' ⊗ₖ (ΦB * S.B y) := by
        rw [Matrix.mul_sub, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
          Matrix.mul_one, Matrix.mul_one]
      have ht2 : (A_r' ⊗ₖ I_K) * (I_A ⊗ₖ (ΦB * S.B y - (γy ⊗ₖ I_aux) * ΦB)) =
          A_r' ⊗ₖ (ΦB * S.B y) - A_r' ⊗ₖ ((γy ⊗ₖ I_aux) * ΦB) := by
        rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, kron_sub']
      have ht3 : (I_A ⊗ₖ (γy ⊗ₖ I_aux)) * (A_r' ⊗ₖ ΦB - I_A ⊗ₖ ((G_r' ⊗ₖ I_aux) * ΦB)) =
          A_r' ⊗ₖ ((γy ⊗ₖ I_aux) * ΦB) - I_A ⊗ₖ (((γy * G_r') ⊗ₖ I_aux) * ΦB) := by
        rw [Matrix.mul_sub, ← Matrix.mul_kronecker_mul, Matrix.one_mul, ← Matrix.mul_kronecker_mul,
          Matrix.one_mul, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
      rw [ht1, ht2, ht3]; abel
    have hAΦ_iso : IsComplexIsometry (A_r' ⊗ₖ ΦB) :=
      isComplexIsometry_kronecker (isComplexIsometry_of_mem_unitaryGroup
        (list_prod_A_mem_unitaryGroup S r'.reverse)) hΦB
    have hAK_iso : IsComplexIsometry (A_r' ⊗ₖ I_K) :=
      isComplexIsometry_kronecker (isComplexIsometry_of_mem_unitaryGroup
        (list_prod_A_mem_unitaryGroup S r'.reverse)) isComplexIsometry_one
    have hγ_iso : IsComplexIsometry (I_A ⊗ₖ (γy ⊗ₖ I_aux)) :=
      isComplexIsometry_kronecker isComplexIsometry_one (isComplexIsometry_kronecker
        (isComplexIsometry_of_mem_unitaryGroup (majoranaVec_map_star_mem_unitaryGroup m y))
        isComplexIsometry_one)
    simp only [List.map_cons, List.prod_cons, List.sum_cons, hA_rev]
    rw [show (A_r' * S.A y) ⊗ₖ ΦB - I_A ⊗ₖ (((γy * G_r') ⊗ₖ I_aux) * ΦB) = _ from hid,
      map_add, LinearMap.add_apply, map_add, LinearMap.add_apply]
    refine (norm_add3_le _ _ _).trans ?_
    rw [norm_toEuclideanLin_isometry_mul hAΦ_iso, norm_toEuclideanLin_isometry_mul hAK_iso,
      norm_toEuclideanLin_isometry_mul hγ_iso, ← stateSeminorm_reducedStateB]
    linarith [ih]

/-- Telescoping product error bound for Alice (`self-testing.tex:638-646`). -/
theorem alice_list_prod_error_le {m : ℕ} {dA dB dA_aux : Type*}
    [Fintype dA] [DecidableEq dA] [Fintype dB] [DecidableEq dB]
    [Fintype dA_aux] [DecidableEq dA_aux]
    (S : QuantumStrategy (Sphere (2 * m)) (Sphere (2 * m)) dA dB)
    {ΦA : Matrix ((Fin m → Bool) × dA_aux) dA ℂ} (hΦA : IsComplexIsometry ΦA)
    (xs : List (Sphere (2 * m))) :
    ‖Matrix.toEuclideanLin ((ΦA * (xs.map S.A).prod -
        ((xs.map fun x : Sphere (2 * m) ↦
          majoranaVec m (x : EuclideanSpace ℝ (Fin (2 * m)))).prod ⊗ₖ
            (1 : Matrix dA_aux dA_aux ℂ)) * ΦA) ⊗ₖ (1 : Matrix dB dB ℂ)) S.ψ‖ ≤
      (xs.map fun x ↦ stateSeminorm (reducedStateA S.ψ)
        (ΦA * S.A x - (majoranaVec m (x : EuclideanSpace ℝ (Fin (2 * m))) ⊗ₖ
          (1 : Matrix dA_aux dA_aux ℂ)) * ΦA)).sum +
      2 * (xs.map fun x ↦ ‖Matrix.toEuclideanLin (S.A x ⊗ₖ (1 : Matrix dB dB ℂ) -
        (1 : Matrix dA dA ℂ) ⊗ₖ S.B x) S.ψ‖).sum := by
  cases xs with
  | nil => simp
  | cons x t =>
    let A_t := (t.map S.A).prod
    let B_t := (t.reverse.map S.B).prod
    let G_t := (t.map fun u : Sphere (2 * m) ↦ majoranaVec m (u : Euc (2 * m))).prod
    let γx := majoranaVec m (x : Euc (2 * m))
    let I_aux : Matrix dA_aux dA_aux ℂ := 1
    let I_A : Matrix dA dA ℂ := 1
    let I_B : Matrix dB dB ℂ := 1
    let I_K : Matrix ((Fin m → Bool) × dA_aux) ((Fin m → Bool) × dA_aux) ℂ := 1
    have hid : (ΦA * (S.A x * A_t) - ((γx * G_t) ⊗ₖ I_aux) * ΦA) ⊗ₖ I_B =
        ((ΦA * S.A x) ⊗ₖ I_B) * (A_t ⊗ₖ I_B - I_A ⊗ₖ B_t) +
        (I_K ⊗ₖ B_t) * ((ΦA * S.A x - (γx ⊗ₖ I_aux) * ΦA) ⊗ₖ I_B) +
        ((γx ⊗ₖ I_aux) ⊗ₖ I_B) * (ΦA ⊗ₖ B_t - ((G_t ⊗ₖ I_aux) * ΦA) ⊗ₖ I_B) := by
      have ht1 : ((ΦA * S.A x) ⊗ₖ I_B) * (A_t ⊗ₖ I_B - I_A ⊗ₖ B_t) =
          (ΦA * (S.A x * A_t)) ⊗ₖ I_B - (ΦA * S.A x) ⊗ₖ B_t := by
        rw [Matrix.mul_sub, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
          Matrix.mul_one, Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc]
      have ht2 : (I_K ⊗ₖ B_t) * ((ΦA * S.A x - (γx ⊗ₖ I_aux) * ΦA) ⊗ₖ I_B) =
          (ΦA * S.A x) ⊗ₖ B_t - ((γx ⊗ₖ I_aux) * ΦA) ⊗ₖ B_t := by
        rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, sub_kron']
      have ht3 : ((γx ⊗ₖ I_aux) ⊗ₖ I_B) * (ΦA ⊗ₖ B_t - ((G_t ⊗ₖ I_aux) * ΦA) ⊗ₖ I_B) =
          ((γx ⊗ₖ I_aux) * ΦA) ⊗ₖ B_t - (((γx * G_t) ⊗ₖ I_aux) * ΦA) ⊗ₖ I_B := by
        rw [Matrix.mul_sub, ← Matrix.mul_kronecker_mul, Matrix.one_mul, ← Matrix.mul_kronecker_mul,
          Matrix.one_mul, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
      rw [ht1, ht2, ht3, sub_kron']; abel
    have hΦA_iso : IsComplexIsometry ((ΦA * S.A x) ⊗ₖ I_B) :=
      isComplexIsometry_kronecker (isComplexIsometry_mul hΦA
        (isComplexIsometry_of_mem_unitaryGroup (strategy_A_mem_unitaryGroup S x)))
        isComplexIsometry_one
    have hKB_iso : IsComplexIsometry (I_K ⊗ₖ B_t) :=
      isComplexIsometry_kronecker isComplexIsometry_one (isComplexIsometry_of_mem_unitaryGroup
        (list_prod_B_mem_unitaryGroup S t.reverse))
    have hγ_iso : IsComplexIsometry ((γx ⊗ₖ I_aux) ⊗ₖ I_B) :=
      isComplexIsometry_kronecker (isComplexIsometry_kronecker
        (isComplexIsometry_of_mem_unitaryGroup (majoranaVec_mem_unitaryGroup' m x))
        isComplexIsometry_one) isComplexIsometry_one
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    rw [show (ΦA * (S.A x * A_t) - ((γx * G_t) ⊗ₖ I_aux) * ΦA) ⊗ₖ I_B = _ from hid,
      map_add, LinearMap.add_apply, map_add, LinearMap.add_apply]
    refine (norm_add3_le _ _ _).trans ?_
    rw [norm_toEuclideanLin_isometry_mul hΦA_iso, norm_toEuclideanLin_isometry_mul hKB_iso,
      norm_toEuclideanLin_isometry_mul hγ_iso, ← stateSeminorm_reducedStateA]
    have hswap := swap_A_to_B_rev_le S t
    have htail := alice_tail_swap_le S hΦA t
    have hpos : 0 ≤ ‖Matrix.toEuclideanLin (S.A x ⊗ₖ I_B - I_A ⊗ₖ S.B x) S.ψ‖ := norm_nonneg _
    linarith

/-- Telescoping product error bound for Bob (`self-testing.tex:638-646`). -/
theorem bob_list_prod_error_le {m : ℕ} {dA dB dB_aux : Type*}
    [Fintype dA] [DecidableEq dA] [Fintype dB] [DecidableEq dB]
    [Fintype dB_aux] [DecidableEq dB_aux]
    (S : QuantumStrategy (Sphere (2 * m)) (Sphere (2 * m)) dA dB)
    {ΦB : Matrix ((Fin m → Bool) × dB_aux) dB ℂ} (hΦB : IsComplexIsometry ΦB)
    (xs : List (Sphere (2 * m))) :
    ‖Matrix.toEuclideanLin ((1 : Matrix dA dA ℂ) ⊗ₖ (ΦB * (xs.map S.B).prod -
        ((xs.map fun x : Sphere (2 * m) ↦
          (majoranaVec m (x : EuclideanSpace ℝ (Fin (2 * m)))).map star).prod ⊗ₖ
            (1 : Matrix dB_aux dB_aux ℂ)) * ΦB)) S.ψ‖ ≤
      (xs.map fun x ↦ stateSeminorm (reducedStateB S.ψ)
        (ΦB * S.B x - ((majoranaVec m (x : EuclideanSpace ℝ (Fin (2 * m)))).map star ⊗ₖ
          (1 : Matrix dB_aux dB_aux ℂ)) * ΦB)).sum +
      2 * (xs.map fun x ↦ ‖Matrix.toEuclideanLin (S.A x ⊗ₖ (1 : Matrix dB dB ℂ) -
        (1 : Matrix dA dA ℂ) ⊗ₖ S.B x) S.ψ‖).sum := by
  cases xs with
  | nil => simp
  | cons x t =>
    let B_t := (t.map S.B).prod
    let A_t := (t.reverse.map S.A).prod
    let G_t := (t.map fun u : Sphere (2 * m) ↦ (majoranaVec m (u : Euc (2 * m))).map star).prod
    let γx := (majoranaVec m (x : Euc (2 * m))).map star
    let I_aux : Matrix dB_aux dB_aux ℂ := 1
    let I_A : Matrix dA dA ℂ := 1
    let I_B : Matrix dB dB ℂ := 1
    let I_K : Matrix ((Fin m → Bool) × dB_aux) ((Fin m → Bool) × dB_aux) ℂ := 1
    have hid : I_A ⊗ₖ (ΦB * (S.B x * B_t) - ((γx * G_t) ⊗ₖ I_aux) * ΦB) =
        (I_A ⊗ₖ (ΦB * S.B x)) * (I_A ⊗ₖ B_t - A_t ⊗ₖ I_B) +
        (A_t ⊗ₖ I_K) * (I_A ⊗ₖ (ΦB * S.B x - (γx ⊗ₖ I_aux) * ΦB)) +
        (I_A ⊗ₖ (γx ⊗ₖ I_aux)) * (A_t ⊗ₖ ΦB - I_A ⊗ₖ ((G_t ⊗ₖ I_aux) * ΦB)) := by
      have ht1 : (I_A ⊗ₖ (ΦB * S.B x)) * (I_A ⊗ₖ B_t - A_t ⊗ₖ I_B) =
          I_A ⊗ₖ (ΦB * (S.B x * B_t)) - A_t ⊗ₖ (ΦB * S.B x) := by
        rw [Matrix.mul_sub, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
          Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc]
      have ht2 : (A_t ⊗ₖ I_K) * (I_A ⊗ₖ (ΦB * S.B x - (γx ⊗ₖ I_aux) * ΦB)) =
          A_t ⊗ₖ (ΦB * S.B x) - A_t ⊗ₖ ((γx ⊗ₖ I_aux) * ΦB) := by
        rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, kron_sub']
      have ht3 : (I_A ⊗ₖ (γx ⊗ₖ I_aux)) * (A_t ⊗ₖ ΦB - I_A ⊗ₖ ((G_t ⊗ₖ I_aux) * ΦB)) =
          A_t ⊗ₖ ((γx ⊗ₖ I_aux) * ΦB) - I_A ⊗ₖ (((γx * G_t) ⊗ₖ I_aux) * ΦB) := by
        rw [Matrix.mul_sub, ← Matrix.mul_kronecker_mul, Matrix.one_mul, ← Matrix.mul_kronecker_mul,
          Matrix.one_mul, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
      rw [ht1, ht2, ht3, kron_sub']; abel
    have hBΦ_iso : IsComplexIsometry (I_A ⊗ₖ (ΦB * S.B x)) :=
      isComplexIsometry_kronecker isComplexIsometry_one (isComplexIsometry_mul hΦB
        (isComplexIsometry_of_mem_unitaryGroup (strategy_B_mem_unitaryGroup S x)))
    have hAK_iso : IsComplexIsometry (A_t ⊗ₖ I_K) :=
      isComplexIsometry_kronecker (isComplexIsometry_of_mem_unitaryGroup
        (list_prod_A_mem_unitaryGroup S t.reverse)) isComplexIsometry_one
    have hγ_iso : IsComplexIsometry (I_A ⊗ₖ (γx ⊗ₖ I_aux)) :=
      isComplexIsometry_kronecker isComplexIsometry_one (isComplexIsometry_kronecker
        (isComplexIsometry_of_mem_unitaryGroup (majoranaVec_map_star_mem_unitaryGroup m x))
        isComplexIsometry_one)
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    rw [show I_A ⊗ₖ (ΦB * (S.B x * B_t) - ((γx * G_t) ⊗ₖ I_aux) * ΦB) = _ from hid,
      map_add, LinearMap.add_apply, map_add, LinearMap.add_apply]
    refine (norm_add3_le _ _ _).trans ?_
    rw [norm_toEuclideanLin_isometry_mul hBΦ_iso, norm_toEuclideanLin_isometry_mul hAK_iso,
      norm_toEuclideanLin_isometry_mul hγ_iso, ← stateSeminorm_reducedStateB]
    have hswap := swap_B_to_A_rev_le S t
    have htail := bob_tail_swap_le S hΦB t
    have hpos : 0 ≤ ‖Matrix.toEuclideanLin (S.A x ⊗ₖ I_B - I_A ⊗ₖ S.B x) S.ψ‖ := norm_nonneg _
    linarith

private lemma sq_list_sum_le {α : Type*} (xs : List α) (f : α → ℝ) :
    (xs.map f).sum ^ 2 ≤ (xs.length : ℝ) * (xs.map fun x ↦ f x ^ 2).sum := by
  induction xs with
  | nil => simp
  | cons x t ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    cases t with
    | nil => simp
    | cons y r =>
      have hk : (0 : ℝ) < ((y :: r).length : ℝ) := by rw [List.length_cons]; positivity
      have hih : 0 ≤ ((y :: r).length : ℝ) * ((y :: r).map fun z ↦ f z ^ 2).sum -
          ((y :: r).map f).sum ^ 2 := sub_nonneg.mpr ih
      have hprod : 0 ≤ (((y :: r).length : ℝ) + 1) *
          (((y :: r).length : ℝ) * ((y :: r).map fun z ↦ f z ^ 2).sum -
            ((y :: r).map f).sum ^ 2) := mul_nonneg (by positivity) hih
      have hdiff : 0 ≤ ((y :: r).length : ℝ) * ((((y :: r).length : ℝ) + 1) *
          (f x ^ 2 + ((y :: r).map fun z ↦ f z ^ 2).sum) -
          (f x + ((y :: r).map f).sum) ^ 2) := by
        nlinarith [hprod, sq_nonneg (((y :: r).length : ℝ) * f x - ((y :: r).map f).sum)]
      linarith [nonneg_of_mul_nonneg_right hdiff hk]

/-- Squared Cauchy–Schwarz telescoping product error bound for Alice (`self-testing.tex:650-652`).
-/
theorem alice_list_prod_error_sq_le {m : ℕ} {dA dB dA_aux : Type*}
    [Fintype dA] [DecidableEq dA] [Fintype dB] [DecidableEq dB]
    [Fintype dA_aux] [DecidableEq dA_aux]
    (S : QuantumStrategy (Sphere (2 * m)) (Sphere (2 * m)) dA dB)
    {ΦA : Matrix ((Fin m → Bool) × dA_aux) dA ℂ} (hΦA : IsComplexIsometry ΦA)
    (xs : List (Sphere (2 * m))) :
    stateSeminormSq (reducedStateA S.ψ) (ΦA * (xs.map S.A).prod -
        ((xs.map fun x : Sphere (2 * m) ↦
          majoranaVec m (x : EuclideanSpace ℝ (Fin (2 * m)))).prod ⊗ₖ
            (1 : Matrix dA_aux dA_aux ℂ)) * ΦA) ≤
      5 * (xs.length : ℝ) *
        ((xs.map fun x ↦ stateSeminormSq (reducedStateA S.ψ)
          (ΦA * S.A x - (majoranaVec m (x : EuclideanSpace ℝ (Fin (2 * m))) ⊗ₖ
            (1 : Matrix dA_aux dA_aux ℂ)) * ΦA)).sum +
        (xs.map fun x ↦ ‖Matrix.toEuclideanLin (S.A x ⊗ₖ (1 : Matrix dB dB ℂ) -
          (1 : Matrix dA dA ℂ) ⊗ₖ S.B x) S.ψ‖ ^ 2).sum) := by
  let a : Sphere (2 * m) → ℝ := fun x ↦ stateSeminorm (reducedStateA S.ψ)
    (ΦA * S.A x - (majoranaVec m (x : Euc (2 * m)) ⊗ₖ (1 : Matrix dA_aux dA_aux ℂ)) * ΦA)
  let c : Sphere (2 * m) → ℝ := fun x ↦ ‖Matrix.toEuclideanLin
    (S.A x ⊗ₖ (1 : Matrix dB dB ℂ) - (1 : Matrix dA dA ℂ) ⊗ₖ S.B x) S.ψ‖
  have hlin := alice_list_prod_error_le S hΦA xs
  have hsq : stateSeminormSq (reducedStateA S.ψ) (ΦA * (xs.map S.A).prod -
      ((xs.map fun x : Sphere (2 * m) ↦ majoranaVec m (x : Euc (2 * m))).prod ⊗ₖ
        (1 : Matrix dA_aux dA_aux ℂ)) * ΦA) ≤ ((xs.map a).sum + 2 * (xs.map c).sum) ^ 2 := by
    rw [stateSeminormSq_reducedStateA]
    exact pow_le_pow_left₀ (norm_nonneg _) hlin 2
  have h25 : ((xs.map a).sum + 2 * (xs.map c).sum) ^ 2 ≤
      5 * ((xs.map a).sum ^ 2 + (xs.map c).sum ^ 2) := by
    nlinarith [sq_nonneg (2 * (xs.map a).sum - (xs.map c).sum)]
  have ha := sq_list_sum_le xs a
  have hc := sq_list_sum_le xs c
  have ha_eq : (xs.map fun x ↦ a x ^ 2) = xs.map fun x ↦ stateSeminormSq (reducedStateA S.ψ)
      (ΦA * S.A x - (majoranaVec m (x : Euc (2 * m)) ⊗ₖ (1 : Matrix dA_aux dA_aux ℂ)) * ΦA) :=
    List.map_congr_left fun x _ ↦ stateSeminorm_sq (posSemidef_reducedStateA S.ψ) _
  calc stateSeminormSq (reducedStateA S.ψ) _
      ≤ ((xs.map a).sum + 2 * (xs.map c).sum) ^ 2 := hsq
    _ ≤ 5 * ((xs.map a).sum ^ 2 + (xs.map c).sum ^ 2) := h25
    _ ≤ 5 * ((xs.length : ℝ) * (xs.map fun x ↦ a x ^ 2).sum +
          (xs.length : ℝ) * (xs.map fun x ↦ c x ^ 2).sum) := by linarith
    _ = 5 * (xs.length : ℝ) * ((xs.map fun x ↦ stateSeminormSq (reducedStateA S.ψ)
          (ΦA * S.A x - (majoranaVec m (x : Euc (2 * m)) ⊗ₖ
            (1 : Matrix dA_aux dA_aux ℂ)) * ΦA)).sum +
          (xs.map fun x ↦ c x ^ 2).sum) := by rw [ha_eq]; ring

/-- Squared Cauchy–Schwarz telescoping product error bound for Bob (`self-testing.tex:650-652`). -/
theorem bob_list_prod_error_sq_le {m : ℕ} {dA dB dB_aux : Type*}
    [Fintype dA] [DecidableEq dA] [Fintype dB] [DecidableEq dB]
    [Fintype dB_aux] [DecidableEq dB_aux]
    (S : QuantumStrategy (Sphere (2 * m)) (Sphere (2 * m)) dA dB)
    {ΦB : Matrix ((Fin m → Bool) × dB_aux) dB ℂ} (hΦB : IsComplexIsometry ΦB)
    (xs : List (Sphere (2 * m))) :
    stateSeminormSq (reducedStateB S.ψ) (ΦB * (xs.map S.B).prod -
        ((xs.map fun x : Sphere (2 * m) ↦
          (majoranaVec m (x : EuclideanSpace ℝ (Fin (2 * m)))).map star).prod ⊗ₖ
            (1 : Matrix dB_aux dB_aux ℂ)) * ΦB) ≤
      5 * (xs.length : ℝ) *
        ((xs.map fun x ↦ stateSeminormSq (reducedStateB S.ψ)
          (ΦB * S.B x - ((majoranaVec m (x : EuclideanSpace ℝ (Fin (2 * m)))).map star ⊗ₖ
            (1 : Matrix dB_aux dB_aux ℂ)) * ΦB)).sum +
        (xs.map fun x ↦ ‖Matrix.toEuclideanLin (S.A x ⊗ₖ (1 : Matrix dB dB ℂ) -
          (1 : Matrix dA dA ℂ) ⊗ₖ S.B x) S.ψ‖ ^ 2).sum) := by
  let b : Sphere (2 * m) → ℝ := fun x ↦ stateSeminorm (reducedStateB S.ψ)
    (ΦB * S.B x - ((majoranaVec m (x : Euc (2 * m))).map star ⊗ₖ
      (1 : Matrix dB_aux dB_aux ℂ)) * ΦB)
  let c : Sphere (2 * m) → ℝ := fun x ↦ ‖Matrix.toEuclideanLin
    (S.A x ⊗ₖ (1 : Matrix dB dB ℂ) - (1 : Matrix dA dA ℂ) ⊗ₖ S.B x) S.ψ‖
  have hlin := bob_list_prod_error_le S hΦB xs
  have hsq : stateSeminormSq (reducedStateB S.ψ) (ΦB * (xs.map S.B).prod -
      ((xs.map fun x : Sphere (2 * m) ↦
        (majoranaVec m (x : Euc (2 * m))).map star).prod ⊗ₖ
          (1 : Matrix dB_aux dB_aux ℂ)) * ΦB) ≤ ((xs.map b).sum + 2 * (xs.map c).sum) ^ 2 := by
    rw [stateSeminormSq_reducedStateB]
    exact pow_le_pow_left₀ (norm_nonneg _) hlin 2
  have h25 : ((xs.map b).sum + 2 * (xs.map c).sum) ^ 2 ≤
      5 * ((xs.map b).sum ^ 2 + (xs.map c).sum ^ 2) := by
    nlinarith [sq_nonneg (2 * (xs.map b).sum - (xs.map c).sum)]
  have hb := sq_list_sum_le xs b
  have hc := sq_list_sum_le xs c
  have hb_eq : (xs.map fun x ↦ b x ^ 2) = xs.map fun x ↦ stateSeminormSq (reducedStateB S.ψ)
      (ΦB * S.B x - ((majoranaVec m (x : Euc (2 * m))).map star ⊗ₖ
        (1 : Matrix dB_aux dB_aux ℂ)) * ΦB) :=
    List.map_congr_left fun x _ ↦ stateSeminorm_sq (posSemidef_reducedStateB S.ψ) _
  calc stateSeminormSq (reducedStateB S.ψ) _
      ≤ ((xs.map b).sum + 2 * (xs.map c).sum) ^ 2 := hsq
    _ ≤ 5 * ((xs.map b).sum ^ 2 + (xs.map c).sum ^ 2) := h25
    _ ≤ 5 * ((xs.length : ℝ) * (xs.map fun x ↦ b x ^ 2).sum +
          (xs.length : ℝ) * (xs.map fun x ↦ c x ^ 2).sum) := by linarith
    _ = 5 * (xs.length : ℝ) * ((xs.map fun x ↦ stateSeminormSq (reducedStateB S.ψ)
          (ΦB * S.B x - ((majoranaVec m (x : Euc (2 * m))).map star ⊗ₖ
            (1 : Matrix dB_aux dB_aux ℂ)) * ΦB)).sum +
          (xs.map fun x ↦ c x ^ 2).sum) := by rw [hb_eq]; ring

end TelescopingBounds

end Papers.arxiv_2610_06755
