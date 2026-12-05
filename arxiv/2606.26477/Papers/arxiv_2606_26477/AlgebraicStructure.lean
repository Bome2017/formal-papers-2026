module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leonel Bixano, Guillermo López-Alvarez,
   Victor Alberto Cruz-Barriguete, V. G. Ibarra-Sierra, José Luis Cardoso, Juan Carlos
   Sandoval-Santana, Alejandro Kunold, "Algebraic structures of the Lindblad equation",
   arXiv:2606.26477 (v1), https://arxiv.org/abs/2606.26477v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Papers.arxiv_2606_26477.StructureConstants
import Mathlib.Tactic.FinCases
import TauCeti.LinearAlgebra.Matrix.Pauli

/-!
# Algebraic Structure of the Structure-Constant and `X` Superoperators

This module formalizes Section 5 (`sec:algebraicstructure`) of `arXiv:2606.26477v1`, establishing
the Lie and Jordan commutation relations of the structure-constant matrices `CMat`, `BMat`,
`ZMat`, `(ZMat).map star`, and the four-trace generator matrices `XMat`, together with the
`(n - 1)`-dimensional unitary subalgebra arising when dissipative transition rates vanish.

## Main declarations

* `Papers.arxiv_2606_26477.ZMat_commutator`,
  `Papers.arxiv_2606_26477.ZMat_map_star_commutator`,
  `Papers.arxiv_2606_26477.ZMat_commute_ZMat_map_star`: decoupled Lie algebra relations for
  `{Z_i}` and `{Z_i^*}`.
* `Papers.arxiv_2606_26477.CMat_commutator`, `Papers.arxiv_2606_26477.BMat_commutator`,
  `Papers.arxiv_2606_26477.CMat_BMat_commutator`,
  `Papers.arxiv_2606_26477.BMat_CMat_commutator`: closed Lie algebra relations on `span {C_i}`
  and `span ({C_i} ∪ {B_j})`.
* `Papers.arxiv_2606_26477.trace_three_basis_swap12`,
  `Papers.arxiv_2606_26477.erratum_triple_trace_swap_paper_counterexample`: exact conjugate
  symmetry of triple basis traces and a counterexample to the literal minus sign in the paper.
* `Papers.arxiv_2606_26477.trace_five_basis_eq_sum_XMat`,
  `Papers.arxiv_2606_26477.XMat_mul_XMat`, `Papers.arxiv_2606_26477.XMat_commutator`,
  `Papers.arxiv_2606_26477.XMat_anticommutator`,
  `Papers.arxiv_2606_26477.span_range_XMat_eq_top`: quintuple-trace reduction, product law,
  Lie and Jordan algebras of `{X_{i,j}}`, and spanning of `Matrix ι ι ℂ`.
* `Papers.arxiv_2606_26477.unitarySubmodule`,
  `Papers.arxiv_2606_26477.unitarySubmodule_lie_closed`,
  `Papers.arxiv_2606_26477.linearIndependent_CMat_ne`,
  `Papers.arxiv_2606_26477.finrank_unitarySubmodule`,
  `Papers.arxiv_2606_26477.superopMatrix_liouvillian_zero_mem_unitarySubmodule`:
  when `b i0 = (1 / √m) • 1`, the `n - 1` matrices `{C_i | i ≠ i0}` are linearly independent,
  close under the Lie bracket, and contain the `γ = 0` von Neumann generator.

## Source correspondence

* Section 5 (`sec:algebraicstructure`): `eq:algcc00`--`eq:algbc01`, commutator relations for
  `{Z_i}` and `{Z_i^*}`, `eq:commuX00`, repaired `eq:zdef00` (triple trace swap), quintuple-trace
  decomposition, `eq:liextwoindex00`, `eq:jordanxtwoindex00`, and the `(n - 1)`-dimensional
  unitary `γ = 0` subalgebra.

## Formalization Notes

* In Section 5 (line 1022, repeated label `eq:zdef00`), the paper prints
  `tr[h_i h_{i'} h_k] = -tr[h_{i'} h_i h_k]`. The exact identity is complex conjugation
  `tr[h_i h_{i'} h_k] = star (tr[h_{i'} h_i h_k])` (`trace_three_basis_swap12`), and the literal
  minus sign fails even for a 1-dimensional basis (`erratum_triple_trace_swap_paper_counterexample`)
  and whenever `b i0 = (1 / √m) • 1` (`tr[h_{i0}^3] = 1 / √m ≠ -1 / √m`).
-/

public section
noncomputable section

namespace Papers.arxiv_2606_26477

open Complex Matrix

section ClosureHelpers

private lemma span_bilinear_closed {ι : Type*}
    (op : Matrix ι ι ℂ → Matrix ι ι ℂ → Matrix ι ι ℂ)
    (hop_add_r : ∀ x y z, op x (y + z) = op x y + op x z)
    (hop_smul_r : ∀ (c : ℂ) x y, op x (c • y) = c • op x y)
    (hop_add_l : ∀ x y z, op (x + y) z = op x z + op y z)
    (hop_smul_l : ∀ (c : ℂ) x y, op (c • x) y = c • op x y)
    (hop_zero_r : ∀ x, op x 0 = 0)
    (hop_zero_l : ∀ x, op 0 x = 0)
    (S : Set (Matrix ι ι ℂ))
    (hclosed : ∀ x ∈ S, ∀ y ∈ S, op x y ∈ Submodule.span ℂ S)
    {A B : Matrix ι ι ℂ} (hA : A ∈ Submodule.span ℂ S) (hB : B ∈ Submodule.span ℂ S) :
    op A B ∈ Submodule.span ℂ S := by
  let M : Submodule ℂ (Matrix ι ι ℂ) := Submodule.span ℂ S
  have hgen : ∀ x ∈ S, op x B ∈ M := fun x hx ↦
    Submodule.span_induction (fun y hy ↦ hclosed x hx y hy)
      (by rw [hop_zero_r]; exact M.zero_mem)
      (fun y z _ _ hy hz ↦ by rw [hop_add_r]; exact M.add_mem hy hz)
      (fun c y _ hy ↦ by rw [hop_smul_r]; exact M.smul_mem c hy) hB
  exact Submodule.span_induction hgen
    (by rw [hop_zero_l]; exact M.zero_mem)
    (fun x y _ _ hx hy ↦ by rw [hop_add_l]; exact M.add_mem hx hy)
    (fun c x _ hx ↦ by rw [hop_smul_l]; exact M.smul_mem c hx) hA

private lemma span_commutator_closed {ι : Type*} [Fintype ι]
    (S : Set (Matrix ι ι ℂ))
    (hclosed : ∀ x ∈ S, ∀ y ∈ S, x * y - y * x ∈ Submodule.span ℂ S)
    {A B : Matrix ι ι ℂ} (hA : A ∈ Submodule.span ℂ S) (hB : B ∈ Submodule.span ℂ S) :
    A * B - B * A ∈ Submodule.span ℂ S :=
  span_bilinear_closed (fun x y ↦ x * y - y * x)
    (fun x y z ↦ by simp only [mul_add, add_mul]; abel)
    (fun c x y ↦ by simp only [Matrix.mul_smul, Matrix.smul_mul, smul_sub])
    (fun x y z ↦ by simp only [add_mul, mul_add]; abel)
    (fun c x y ↦ by simp only [Matrix.smul_mul, Matrix.mul_smul, smul_sub])
    (fun x ↦ by simp) (fun x ↦ by simp) S hclosed hA hB

private lemma span_anticommutator_closed {ι : Type*} [Fintype ι]
    (S : Set (Matrix ι ι ℂ))
    (hclosed : ∀ x ∈ S, ∀ y ∈ S, x * y + y * x ∈ Submodule.span ℂ S)
    {A B : Matrix ι ι ℂ} (hA : A ∈ Submodule.span ℂ S) (hB : B ∈ Submodule.span ℂ S) :
    A * B + B * A ∈ Submodule.span ℂ S :=
  span_bilinear_closed (fun x y ↦ x * y + y * x)
    (fun x y z ↦ by simp only [mul_add, add_mul]; abel)
    (fun c x y ↦ by simp only [Matrix.mul_smul, Matrix.smul_mul, smul_add])
    (fun x y z ↦ by simp only [add_mul, mul_add]; abel)
    (fun c x y ↦ by simp only [Matrix.smul_mul, Matrix.mul_smul, smul_add])
    (fun x ↦ by simp) (fun x ↦ by simp) S hclosed hA hB

end ClosureHelpers

section StructureMatrixAlgebra

variable {κ ι : Type*} [Fintype κ] [Fintype ι] (b : HermitianBasis κ ι)

/-- Multiplication law for the combined structure-constant matrices:
`Z_i * Z_j = ∑ k, z_{i,j,k}^* • Z_k`. -/
theorem ZMat_mul_ZMat (i j : ι) :
    ZMat b i * ZMat b j = ∑ k, star (zConst b i j k) • ZMat b k := by
  ext α β
  rw [Matrix.mul_apply]
  have hterm : ∀ p : ι,
      ZMat b i α p * ZMat b j p β =
        (4 : ℂ) * ((b i * b α * b p).trace * (b β * b j * b p).trace) := by
    intro p
    rw [ZMat_apply, ZMat_apply, zConst_def, zConst_cycle2 b β j p, zConst_def]
    ring
  simp_rw [hterm, ← Finset.mul_sum]
  have hsum : ∑ p : ι, (b i * b α * b p).trace * (b β * b j * b p).trace =
      ((b j * b i) * (b α * b β)).trace := by
    rw [← b.trace_mul_eq_sum_trace (b i * b α) (b β * b j)]
    calc
      ((b i * b α) * (b β * b j)).trace
          = ((b i * b α * b β) * b j).trace := by simp only [Matrix.mul_assoc]
      _ = (b j * (b i * b α * b β)).trace := Matrix.trace_mul_comm _ _
      _ = ((b j * b i) * (b α * b β)).trace := by simp only [Matrix.mul_assoc]
  rw [hsum, basis_mul_eq_half_sum_zConst b j i, Matrix.smul_mul, Finset.sum_mul,
    Matrix.trace_smul, Matrix.trace_sum, smul_eq_mul, Finset.mul_sum, Finset.mul_sum]
  simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, ZMat_apply, Matrix.smul_mul,
    Matrix.trace_smul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [star_zConst_eq_swap12 b i j k, zConst_def, zConst_def, Matrix.mul_assoc, Matrix.mul_assoc]
  ring

/-- Multiplication law for the conjugate structure-constant matrices:
`Z_i^* * Z_j^* = ∑ k, z_{i,j,k} • Z_k^*`. -/
theorem ZMat_map_star_mul_ZMat_map_star (i j : ι) :
    (ZMat b i).map star * (ZMat b j).map star = ∑ k, zConst b i j k • (ZMat b k).map star := by
  ext α β
  have h := congrArg (fun M : Matrix ι ι ℂ ↦ star (M α β)) (ZMat_mul_ZMat b i j)
  simp only [Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, star_sum,
    star_mul, star_star] at h
  simpa only [Matrix.mul_apply, Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, mul_comm] using h

/-- Commutator of `ZMat`: `[Z_i, Z_j] = -2i ∑ k, c_{i,j,k} Z_k`. -/
theorem ZMat_commutator (i j : ι) :
    ZMat b i * ZMat b j - ZMat b j * ZMat b i =
      (-(2 : ℂ) * Complex.I) • ∑ k, (cConst b i j k : ℂ) • ZMat b k := by
  rw [ZMat_mul_ZMat, ZMat_mul_ZMat, ← Finset.sum_sub_distrib, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← sub_smul, smul_smul, star_zConst, star_zConst, bConst_swap12, cConst_swap12]
  congr 1
  push_cast
  ring

/-- Commutator of `(ZMat).map star`: `[Z_i^*, Z_j^*] = 2i ∑ k, c_{i,j,k} Z_k^*`. -/
theorem ZMat_map_star_commutator (i j : ι) :
    (ZMat b i).map star * (ZMat b j).map star - (ZMat b j).map star * (ZMat b i).map star =
      ((2 : ℂ) * Complex.I) • ∑ k, (cConst b i j k : ℂ) • (ZMat b k).map star := by
  rw [ZMat_map_star_mul_ZMat_map_star, ZMat_map_star_mul_ZMat_map_star,
    ← Finset.sum_sub_distrib, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← sub_smul, smul_smul, zConst_eq_bConst_add_I_mul_cConst,
    zConst_eq_bConst_add_I_mul_cConst, bConst_swap12, cConst_swap12]
  congr 1
  push_cast
  ring

/-- Every `Z_i` commutes with every `Z_j^*`: `Z_i Z_j^* - Z_j^* Z_i = 0`. -/
theorem ZMat_commute_ZMat_map_star (i j : ι) :
    ZMat b i * (ZMat b j).map star - (ZMat b j).map star * ZMat b i = 0 := by
  apply sub_eq_zero.mpr
  ext α β
  rw [Matrix.mul_apply, Matrix.mul_apply]
  have hlhs : ∑ k : ι, ZMat b i α k * (ZMat b j).map star k β =
      (4 : ℂ) * (b α * b j * b β * b i).trace := by
    have h4 := congrArg ((4 : ℂ) * ·) (trace_four_basis_eq_ZMat_mul b α j β i)
    have hmul : (4 : ℂ) * ((1 / 4 : ℂ) * (ZMat b i * (ZMat b j).map star) α β) =
        (ZMat b i * (ZMat b j).map star) α β := by ring
    rw [hmul] at h4
    rw [← Matrix.mul_apply, ← h4]
  have hrhs : ∑ k : ι, (ZMat b j).map star α k * ZMat b i k β =
      (4 : ℂ) * (b α * b j * b β * b i).trace := by
    have hterm : ∀ k : ι, (ZMat b j).map star α k * ZMat b i k β =
        (4 : ℂ) * ((b α * b j * b k).trace * (b β * b i * b k).trace) := by
      intro k
      rw [ZMat_map_star_apply, ZMat_apply, star_zConst_eq_swap23, zConst_cycle2 b α j k,
        zConst_cycle2 b β i k, zConst_def, zConst_def]
      ring
    simp_rw [hterm, ← Finset.mul_sum]
    rw [← b.trace_mul_eq_sum_trace (b α * b j) (b β * b i)]
    simp only [Matrix.mul_assoc]
  rw [hlhs, hrhs]

/-- Commutativity relation `Commute (ZMat b i) ((ZMat b j).map star)`. -/
theorem commute_ZMat_ZMat_map_star (i j : ι) :
    Commute (ZMat b i) ((ZMat b j).map star) :=
  sub_eq_zero.mp (ZMat_commute_ZMat_map_star b i j)

private lemma BMat_eq_half_ZMat_add (k : ι) :
    BMat b k = (1 / 2 : ℂ) • (ZMat b k + (ZMat b k).map star) := by
  ext α β
  rw [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, BMat_apply, ZMat_apply,
    ZMat_map_star_apply, star_zConst, zConst_eq_bConst_add_I_mul_cConst]
  ring

private lemma CMat_eq_neg_I_half_ZMat_sub (k : ι) :
    CMat b k = (-(Complex.I / 2)) • (ZMat b k - (ZMat b k).map star) := by
  ext α β
  rw [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, CMat_apply, ZMat_apply,
    ZMat_map_star_apply, star_zConst, zConst_eq_bConst_add_I_mul_cConst]
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  calc
    (cConst b k α β : ℂ)
        = (-(Complex.I * Complex.I)) * (cConst b k α β : ℂ) := by rw [hI]; ring
    _ = (-(Complex.I / 2)) *
          ((bConst b k α β : ℂ) + Complex.I * (cConst b k α β : ℂ) -
            ((bConst b k α β : ℂ) - Complex.I * (cConst b k α β : ℂ))) := by ring

/-- Lie algebra of the `C_i` structure-constant matrices:
`[C_i, C_j] = -∑ k, c_{i,j,k} C_k` (Paper Eq. `eq:algcc01`). -/
theorem CMat_commutator (i j : ι) :
    CMat b i * CMat b j - CMat b j * CMat b i =
      -∑ k, (cConst b i j k : ℂ) • CMat b k := by
  rw [CMat_eq_neg_I_half_ZMat_sub b i, CMat_eq_neg_I_half_ZMat_sub b j]
  have hcomm1 := sub_eq_zero.mp (ZMat_commute_ZMat_map_star b i j)
  have hcomm2 := sub_eq_zero.mp (ZMat_commute_ZMat_map_star b j i)
  have hexp :
      (-(Complex.I / 2) • (ZMat b i - (ZMat b i).map star)) *
          (-(Complex.I / 2) • (ZMat b j - (ZMat b j).map star)) -
        (-(Complex.I / 2) • (ZMat b j - (ZMat b j).map star)) *
          (-(Complex.I / 2) • (ZMat b i - (ZMat b i).map star)) =
        (-1 / 4 : ℂ) •
          ((ZMat b i * ZMat b j - ZMat b j * ZMat b i) +
            ((ZMat b i).map star * (ZMat b j).map star -
              (ZMat b j).map star * (ZMat b i).map star)) := by
    have hI2 : (-(Complex.I / 2)) * (-(Complex.I / 2)) = (-1 / 4 : ℂ) := by
      ring_nf
      rw [Complex.I_sq]
      ring
    simp only [Matrix.smul_mul, Matrix.mul_smul, sub_mul, mul_sub, smul_sub, smul_smul, hI2,
      hcomm1, hcomm2]
    module
  rw [hexp, ZMat_commutator, ZMat_map_star_commutator]
  ext α β
  simp only [CMat_eq_neg_I_half_ZMat_sub, Matrix.neg_apply, Matrix.sum_apply, Matrix.smul_apply,
    Matrix.add_apply, Matrix.sub_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring_nf

/-- Commutator of the Jordan structure-constant matrices:
`[B_i, B_j] = ∑ k, c_{i,j,k} C_k` (Paper Eq. `eq:algbb01`). -/
theorem BMat_commutator (i j : ι) :
    BMat b i * BMat b j - BMat b j * BMat b i =
      ∑ k, (cConst b i j k : ℂ) • CMat b k := by
  rw [BMat_eq_half_ZMat_add b i, BMat_eq_half_ZMat_add b j]
  have hcomm1 := sub_eq_zero.mp (ZMat_commute_ZMat_map_star b i j)
  have hcomm2 := sub_eq_zero.mp (ZMat_commute_ZMat_map_star b j i)
  have hexp :
      ((1 / 2 : ℂ) • (ZMat b i + (ZMat b i).map star)) *
          ((1 / 2 : ℂ) • (ZMat b j + (ZMat b j).map star)) -
        ((1 / 2 : ℂ) • (ZMat b j + (ZMat b j).map star)) *
          ((1 / 2 : ℂ) • (ZMat b i + (ZMat b i).map star)) =
        (1 / 4 : ℂ) •
          ((ZMat b i * ZMat b j - ZMat b j * ZMat b i) +
            ((ZMat b i).map star * (ZMat b j).map star -
              (ZMat b j).map star * (ZMat b i).map star)) := by
    have hq : (1 / 2 : ℂ) * (1 / 2 : ℂ) = (1 / 4 : ℂ) := by norm_num
    simp only [Matrix.smul_mul, Matrix.mul_smul, add_mul, mul_add, smul_add, smul_smul, hq,
      hcomm1, hcomm2]
    module
  rw [hexp, ZMat_commutator, ZMat_map_star_commutator]
  ext α β
  simp only [CMat_eq_neg_I_half_ZMat_sub, Matrix.sum_apply, Matrix.smul_apply, Matrix.add_apply,
    Matrix.sub_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring_nf

/-- Cross commutator `[C_i, B_j] = -∑ k, c_{i,j,k} B_k` (Paper Eq. `eq:algcb01`). -/
theorem CMat_BMat_commutator (i j : ι) :
    CMat b i * BMat b j - BMat b j * CMat b i =
      -∑ k, (cConst b i j k : ℂ) • BMat b k := by
  rw [CMat_eq_neg_I_half_ZMat_sub b i, BMat_eq_half_ZMat_add b j]
  have hcomm1 := sub_eq_zero.mp (ZMat_commute_ZMat_map_star b i j)
  have hcomm2 := sub_eq_zero.mp (ZMat_commute_ZMat_map_star b j i)
  have hexp :
      (-(Complex.I / 2) • (ZMat b i - (ZMat b i).map star)) *
          ((1 / 2 : ℂ) • (ZMat b j + (ZMat b j).map star)) -
        ((1 / 2 : ℂ) • (ZMat b j + (ZMat b j).map star)) *
          (-(Complex.I / 2) • (ZMat b i - (ZMat b i).map star)) =
        (-(Complex.I / 4)) •
          ((ZMat b i * ZMat b j - ZMat b j * ZMat b i) -
            ((ZMat b i).map star * (ZMat b j).map star -
              (ZMat b j).map star * (ZMat b i).map star)) := by
    have hq1 : (-(Complex.I / 2)) * (1 / 2 : ℂ) = -(Complex.I / 4) := by ring
    have hq2 : (1 / 2 : ℂ) * (-(Complex.I / 2)) = -(Complex.I / 4) := by ring
    simp only [Matrix.smul_mul, Matrix.mul_smul, add_mul, mul_add, sub_mul, mul_sub, smul_add,
      smul_sub, smul_smul, hq1, hq2, hcomm1, hcomm2]
    module
  rw [hexp, ZMat_commutator, ZMat_map_star_commutator]
  ext α β
  simp only [BMat_eq_half_ZMat_add, Matrix.neg_apply, Matrix.sum_apply, Matrix.smul_apply,
    Matrix.add_apply, Matrix.sub_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring_nf
  simp only [Complex.I_sq]
  ring

/-- Cross commutator `[B_i, C_j] = -∑ k, c_{i,j,k} B_k` (Paper Eq. `eq:algbc01`). -/
theorem BMat_CMat_commutator (i j : ι) :
    BMat b i * CMat b j - CMat b j * BMat b i =
      -∑ k, (cConst b i j k : ℂ) • BMat b k := by
  have h := congrArg Neg.neg (CMat_BMat_commutator b j i)
  have hneg : -(CMat b j * BMat b i - BMat b i * CMat b j) =
      BMat b i * CMat b j - CMat b j * BMat b i := by abel
  rw [hneg, neg_neg] at h
  rw [h, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [cConst_swap12, Complex.ofReal_neg, neg_smul]

/-- The `ℂ`-linear span of `{C_i}` is closed under the matrix commutator `A * B - B * A`. -/
theorem CMat_span_lie_closed {A B : Matrix ι ι ℂ}
    (hA : A ∈ Submodule.span ℂ (Set.range (CMat b)))
    (hB : B ∈ Submodule.span ℂ (Set.range (CMat b))) :
    A * B - B * A ∈ Submodule.span ℂ (Set.range (CMat b)) := by
  refine span_commutator_closed (Set.range (CMat b)) ?_ hA hB
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
  rw [CMat_commutator]
  exact Submodule.neg_mem _ (Submodule.sum_mem _ fun k _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩))

/-- The `ℂ`-linear span of `{C_i}` is closed under the Lie bracket `⁅A, B⁆`. -/
theorem CMat_span_bracket_closed {A B : Matrix ι ι ℂ}
    (hA : A ∈ Submodule.span ℂ (Set.range (CMat b)))
    (hB : B ∈ Submodule.span ℂ (Set.range (CMat b))) :
    ⁅A, B⁆ ∈ Submodule.span ℂ (Set.range (CMat b)) := by
  rw [Ring.lie_def]
  exact CMat_span_lie_closed b hA hB

/-- The `ℂ`-linear span of `{C_i} ∪ {B_j}` is closed under the matrix commutator `A * B - B * A`. -/
theorem CMat_BMat_span_lie_closed {A B : Matrix ι ι ℂ}
    (hA : A ∈ Submodule.span ℂ (Set.range (CMat b) ∪ Set.range (BMat b)))
    (hB : B ∈ Submodule.span ℂ (Set.range (CMat b) ∪ Set.range (BMat b))) :
    A * B - B * A ∈ Submodule.span ℂ (Set.range (CMat b) ∪ Set.range (BMat b)) := by
  let S := Set.range (CMat b) ∪ Set.range (BMat b)
  refine span_commutator_closed S ?_ hA hB
  have hC : ∀ k, CMat b k ∈ Submodule.span ℂ S := fun k ↦
    Submodule.subset_span (Or.inl ⟨k, rfl⟩)
  have hBmem : ∀ k, BMat b k ∈ Submodule.span ℂ S := fun k ↦
    Submodule.subset_span (Or.inr ⟨k, rfl⟩)
  rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩) _ (⟨j, rfl⟩ | ⟨j, rfl⟩)
  · rw [CMat_commutator]
    exact Submodule.neg_mem _ (Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (hC k))
  · rw [CMat_BMat_commutator]
    exact Submodule.neg_mem _ (Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (hBmem k))
  · rw [BMat_CMat_commutator]
    exact Submodule.neg_mem _ (Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (hBmem k))
  · rw [BMat_commutator]
    exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (hC k)

/-- The `ℂ`-linear span of `{C_i} ∪ {B_j}` is closed under the Lie bracket `⁅A, B⁆`. -/
theorem CMat_BMat_span_bracket_closed {A B : Matrix ι ι ℂ}
    (hA : A ∈ Submodule.span ℂ (Set.range (CMat b) ∪ Set.range (BMat b)))
    (hB : B ∈ Submodule.span ℂ (Set.range (CMat b) ∪ Set.range (BMat b))) :
    ⁅A, B⁆ ∈ Submodule.span ℂ (Set.range (CMat b) ∪ Set.range (BMat b)) := by
  rw [Ring.lie_def]
  exact CMat_BMat_span_lie_closed b hA hB

/-- The `ℂ`-linear span of `{Z_i}` is closed under the Lie bracket `⁅A, B⁆`. -/
theorem ZMat_span_lie_closed {A B : Matrix ι ι ℂ}
    (hA : A ∈ Submodule.span ℂ (Set.range (ZMat b)))
    (hB : B ∈ Submodule.span ℂ (Set.range (ZMat b))) :
    ⁅A, B⁆ ∈ Submodule.span ℂ (Set.range (ZMat b)) := by
  rw [Ring.lie_def]
  refine span_commutator_closed (Set.range (ZMat b)) ?_ hA hB
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
  rw [ZMat_commutator]
  exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun k _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩))

/-- The `ℂ`-linear span of `{Z_i^*}` is closed under the Lie bracket `⁅A, B⁆`. -/
theorem ZMat_map_star_span_lie_closed {A B : Matrix ι ι ℂ}
    (hA : A ∈ Submodule.span ℂ (Set.range fun k ↦ (ZMat b k).map star))
    (hB : B ∈ Submodule.span ℂ (Set.range fun k ↦ (ZMat b k).map star)) :
    ⁅A, B⁆ ∈ Submodule.span ℂ (Set.range fun k ↦ (ZMat b k).map star) := by
  rw [Ring.lie_def]
  refine span_commutator_closed (Set.range fun k ↦ (ZMat b k).map star) ?_ hA hB
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
  rw [ZMat_map_star_commutator]
  exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun k _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩))

end StructureMatrixAlgebra

section TripleTraceIdentity

variable {κ ι : Type*} [Fintype κ] [Fintype ι] (b : HermitianBasis κ ι)

/-- Exact triple-trace symmetry (repaired Eq. `eq:zdef00`):
`tr(h_i h_{i'} h_k) = star (tr(h_{i'} h_i h_k))`. -/
theorem trace_three_basis_swap12 (i i' k : ι) :
    (b i * b i' * b k).trace = star ((b i' * b i * b k).trace) := by
  have h1 : (b i * b i' * b k).trace = (1 / 2 : ℂ) * zConst b i i' k := by
    rw [zConst_def]
    ring
  have h2 : (b i' * b i * b k).trace = (1 / 2 : ℂ) * zConst b i' i k := by
    rw [zConst_def]
    ring
  rw [h1, h2, star_mul, star_zConst_eq_swap12]
  have hhalf : star (1 / 2 : ℂ) = (1 / 2 : ℂ) := by norm_num
  rw [hhalf, mul_comm]

/-- Triple-trace evaluation `tr(h_i h_{i'} h_k) = (1 / 2) z_{i,i',k}` (repaired `eq:zdef00`). -/
theorem trace_three_basis_eq_half_zConst (i i' k : ι) :
    (b i * b i' * b k).trace = (1 / 2 : ℂ) * zConst b i i' k := by
  rw [zConst_def]
  ring

/-- Triple-trace evaluation `tr(h_i h_{i'} h_k) = (1 / 2) (Z_k)_{i,i'}` (repaired `eq:zdef00`). -/
theorem trace_three_basis_eq_half_ZMat (i i' k : ι) :
    (b i * b i' * b k).trace = (1 / 2 : ℂ) * ZMat b k i i' := by
  rw [ZMat_apply, zConst_cycle1, trace_three_basis_eq_half_zConst]

/-- Counterexample to the literal minus-sign swap identity
`tr[h_i h_{i'} h_k] = -tr[h_{i'} h_i h_k]` (Eq. `eq:zdef00`): both for the `1 × 1` Hermitian
basis `b 0 = 1` (`tr(b 0^3) = 1 ≠ -1`) and for any `2 × 2` Hermitian basis with
`b 0 = (1 / √2) • 1` (`tr(b 0^3) = 1 / √2 ≠ -1 / √2`). -/
theorem erratum_triple_trace_swap_paper_counterexample :
    (let b : HermitianBasis (Fin 1) (Fin 1) :=
      { op := fun _ ↦ 1
        isHermitian := fun _ ↦ Matrix.isHermitian_one
        trace_mul_self := fun _ ↦ by simp
        trace_mul_ne := fun {i j} hij ↦ False.elim (hij (Subsingleton.elim i j))
        card_eq := by simp }
     (b 0 * b 0 * b 0).trace ≠ -(b 0 * b 0 * b 0).trace) ∧
    (∃ b₂ : HermitianBasis (Fin 2) (Fin 4),
      (b₂ 0 * b₂ 0 * b₂ 0).trace ≠ -(b₂ 0 * b₂ 0 * b₂ 0).trace ∧
      (b₂ 0 * b₂ 1 * b₂ 1).trace ≠ -(b₂ 1 * b₂ 0 * b₂ 1).trace) := by
  refine ⟨?_, ?_⟩
  · intro b h
    simp [b] at h
    norm_num at h
  · let b₂ : HermitianBasis (Fin 2) (Fin 4) :=
      { op
          | 0 => ((Real.sqrt 2)⁻¹ : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)
          | 1 => ((Real.sqrt 2)⁻¹ : ℂ) • TauCeti.pauli ![1, 0, 0]
          | 2 => ((Real.sqrt 2)⁻¹ : ℂ) • TauCeti.pauli ![0, 1, 0]
          | 3 => ((Real.sqrt 2)⁻¹ : ℂ) • TauCeti.pauli ![0, 0, 1]
        isHermitian i := by
          have hsmul : ∀ M : Matrix (Fin 2) (Fin 2) ℂ, M.IsHermitian →
              (((Real.sqrt 2)⁻¹ : ℂ) • M).IsHermitian := fun M hM ↦ by
            rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, hM.eq]
            congr 1; simp
          fin_cases i
          · exact hsmul _ isHermitian_one
          · exact hsmul _ (TauCeti.isHermitian_pauli _)
          · exact hsmul _ (TauCeti.isHermitian_pauli _)
          · exact hsmul _ (TauCeti.isHermitian_pauli _)
        trace_mul_self i := by
          have hsq : ((Real.sqrt 2)⁻¹ : ℂ) * ((Real.sqrt 2)⁻¹ : ℂ) = (1 / 2 : ℂ) := by
            rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
          fin_cases i <;>
            simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
              ← mul_assoc, hsq]
          · norm_num [Matrix.trace_one]
          all_goals
            rw [TauCeti.trace_pauli_mul_pauli]
            norm_num [dotProduct, Fin.sum_univ_three]
        trace_mul_ne {i j} hij := by
          have hsq : ((Real.sqrt 2)⁻¹ : ℂ) * ((Real.sqrt 2)⁻¹ : ℂ) = (1 / 2 : ℂ) := by
            rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
          fin_cases i <;> fin_cases j <;> try exact absurd rfl hij
          all_goals
            simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
              ← mul_assoc, hsq, Matrix.one_mul, Matrix.mul_one]
          any_goals rw [TauCeti.trace_pauli]; simp
          all_goals
            rw [TauCeti.trace_pauli_mul_pauli]
            norm_num [dotProduct, Fin.sum_univ_three]
        card_eq := rfl }
    have hb0 : b₂ 0 = ((Real.sqrt 2)⁻¹ : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := rfl
    have hne : ((Real.sqrt 2)⁻¹ : ℂ) ≠ 0 :=
      inv_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity))
    refine ⟨b₂, fun h ↦ ?_, fun h ↦ ?_⟩
    · have htr : (b₂ 0 * b₂ 0 * b₂ 0).trace = ((Real.sqrt 2)⁻¹ : ℂ) := by
        rw [Matrix.mul_assoc, hb0, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul,
          b₂.trace_mul_self 0, smul_eq_mul, mul_one]
      rw [htr] at h
      exact hne (by linear_combination h / 2)
    · have htr1 : (b₂ 0 * b₂ 1 * b₂ 1).trace = ((Real.sqrt 2)⁻¹ : ℂ) := by
        rw [Matrix.mul_assoc, hb0, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul,
          b₂.trace_mul_self 1, smul_eq_mul, mul_one]
      have htr2 : (b₂ 1 * b₂ 0 * b₂ 1).trace = ((Real.sqrt 2)⁻¹ : ℂ) := by
        rw [hb0, Matrix.mul_smul (b₂ 1), Matrix.mul_one, Matrix.smul_mul, Matrix.trace_smul,
          b₂.trace_mul_self 1, smul_eq_mul, mul_one]
      rw [htr1, htr2] at h
      exact hne (by linear_combination h / 2)

end TripleTraceIdentity

section XMatAlgebra

variable {κ ι : Type*} [Fintype κ] [Fintype ι] (b : HermitianBasis κ ι)

/-- Quintuple-trace decomposition into `zConst` and `XMat`:
`tr(h_k h_α h_j h_{j'} h_β) = (1/2) ∑ l, z_{j,j',l} (X_{k,l})_{α,β}`. -/
theorem trace_five_basis_eq_sum_XMat (k α j j' β : ι) :
    (b k * b α * b j * b j' * b β).trace =
      (1 / 2 : ℂ) * ∑ l, zConst b j j' l * XMat b k l α β := by
  have hcyc : (b k * b α * b j * b j' * b β).trace =
      ((b j * b j') * (b β * b k * b α)).trace := by
    calc
      (b k * b α * b j * b j' * b β).trace
          = ((b k * b α) * (b j * b j' * b β)).trace := by simp only [Matrix.mul_assoc]
      _ = ((b j * b j' * b β) * (b k * b α)).trace := Matrix.trace_mul_comm _ _
      _ = ((b j * b j') * (b β * b k * b α)).trace := by simp only [Matrix.mul_assoc]
  rw [hcyc, basis_mul_eq_half_sum_zConst b j j']
  simp only [Matrix.smul_mul, Finset.sum_mul, Matrix.trace_smul, Matrix.trace_sum, smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [XMat_apply_cycle]
  congr 1
  calc
    (b l * (b β * b k * b α)).trace
        = ((b l * b β) * (b k * b α)).trace := by simp only [Matrix.mul_assoc]
    _ = ((b k * b α) * (b l * b β)).trace := Matrix.trace_mul_comm _ _
    _ = (b k * b α * b l * b β).trace := by simp only [Matrix.mul_assoc]

/-- Multiplication law for the `X_{i,j}` generators:
`X_{i,j} * X_{i',j'} = (1 / 4) ∑ k l, (z_{i,i',k}^* z_{j,j',l}) • X_{k,l}`. -/
theorem XMat_mul_XMat (i j i' j' : ι) :
    XMat b i j * XMat b i' j' =
      (1 / 4 : ℂ) • ∑ k, ∑ l, (star (zConst b i i' k) * zConst b j j' l) • XMat b k l := by
  rw [XMat_def, XMat_def]
  have hassoc :
      ((1 / 4 : ℂ) • (ZMat b i * (ZMat b j).map star)) *
          ((1 / 4 : ℂ) • (ZMat b i' * (ZMat b j').map star)) =
        (1 / 16 : ℂ) •
          ((ZMat b i * ZMat b i') * ((ZMat b j).map star * (ZMat b j').map star)) := by
    have hcomm := sub_eq_zero.mp (ZMat_commute_ZMat_map_star b i' j)
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    have h16 : (1 / 4 : ℂ) * (1 / 4 : ℂ) = (1 / 16 : ℂ) := by norm_num
    rw [h16]
    congr 1
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc ((ZMat b j).map star) (ZMat b i') ((ZMat b j').map star), ← hcomm,
      Matrix.mul_assoc]
  rw [hassoc, ZMat_mul_ZMat, ZMat_map_star_mul_ZMat_map_star, Finset.sum_mul]
  simp only [Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  rw [XMat_def, smul_smul, smul_smul, smul_smul, smul_smul]
  congr 1
  ring

/-- Lie algebra structure constants of `{X_{i,j}}` (Paper Eq. `eq:liextwoindex00`):
`[X_{i,j}, X_{i',j'}] = (1/4) ∑ k l, (z_{i,i',k}^* z_{j,j',l} - z_{i,i',k} z_{j,j',l}^*) X_{k,l}`.
-/
theorem XMat_commutator (i j i' j' : ι) :
    XMat b i j * XMat b i' j' - XMat b i' j' * XMat b i j =
      (1 / 4 : ℂ) • ∑ k, ∑ l,
        (star (zConst b i i' k) * zConst b j j' l -
          zConst b i i' k * star (zConst b j j' l)) • XMat b k l := by
  rw [XMat_mul_XMat b i j i' j', XMat_mul_XMat b i' j' i j, ← smul_sub]
  congr 1
  simp only [← Finset.sum_sub_distrib, ← sub_smul, star_zConst_eq_swap12 b i' i,
    ← star_zConst_eq_swap12 b j j']

/-- Jordan algebra structure constants of `{X_{i,j}}` (Paper Eq. `eq:jordanxtwoindex00`):
`{X_{i,j}, X_{i',j'}} = (1/4) ∑ k l, (z_{i,i',k}^* z_{j,j',l} + z_{i,i',k} z_{j,j',l}^*) X_{k,l}`.
-/
theorem XMat_anticommutator (i j i' j' : ι) :
    XMat b i j * XMat b i' j' + XMat b i' j' * XMat b i j =
      (1 / 4 : ℂ) • ∑ k, ∑ l,
        (star (zConst b i i' k) * zConst b j j' l +
          zConst b i i' k * star (zConst b j j' l)) • XMat b k l := by
  rw [XMat_mul_XMat b i j i' j', XMat_mul_XMat b i' j' i j, ← smul_add]
  congr 1
  simp only [← Finset.sum_add_distrib, ← add_smul, star_zConst_eq_swap12 b i' i,
    ← star_zConst_eq_swap12 b j j']

/-- The `ℂ`-linear span of `{X_{i,j}}` is closed under the matrix commutator `A * B - B * A`. -/
theorem XMat_span_lie_closed {A B : Matrix ι ι ℂ}
    (hA : A ∈ Submodule.span ℂ (Set.range fun p : ι × ι ↦ XMat b p.1 p.2))
    (hB : B ∈ Submodule.span ℂ (Set.range fun p : ι × ι ↦ XMat b p.1 p.2)) :
    A * B - B * A ∈ Submodule.span ℂ (Set.range fun p : ι × ι ↦ XMat b p.1 p.2) := by
  refine span_commutator_closed (Set.range fun p : ι × ι ↦ XMat b p.1 p.2) ?_ hA hB
  rintro _ ⟨⟨i, j⟩, rfl⟩ _ ⟨⟨i', j'⟩, rfl⟩
  rw [XMat_commutator]
  exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun k _ ↦ Submodule.sum_mem _ fun l _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨(k, l), rfl⟩))

/-- The `ℂ`-linear span of `{X_{i,j}}` is closed under the Lie bracket `⁅A, B⁆`. -/
theorem XMat_span_bracket_closed {A B : Matrix ι ι ℂ}
    (hA : A ∈ Submodule.span ℂ (Set.range fun p : ι × ι ↦ XMat b p.1 p.2))
    (hB : B ∈ Submodule.span ℂ (Set.range fun p : ι × ι ↦ XMat b p.1 p.2)) :
    ⁅A, B⁆ ∈ Submodule.span ℂ (Set.range fun p : ι × ι ↦ XMat b p.1 p.2) := by
  rw [Ring.lie_def]
  exact XMat_span_lie_closed b hA hB

/-- The `ℂ`-linear span of `{X_{i,j}}` is closed under the anticommutator `A * B + B * A`. -/
theorem XMat_span_anticommutator_closed {A B : Matrix ι ι ℂ}
    (hA : A ∈ Submodule.span ℂ (Set.range fun p : ι × ι ↦ XMat b p.1 p.2))
    (hB : B ∈ Submodule.span ℂ (Set.range fun p : ι × ι ↦ XMat b p.1 p.2)) :
    A * B + B * A ∈ Submodule.span ℂ (Set.range fun p : ι × ι ↦ XMat b p.1 p.2) := by
  refine span_anticommutator_closed (Set.range fun p : ι × ι ↦ XMat b p.1 p.2) ?_ hA hB
  rintro _ ⟨⟨i, j⟩, rfl⟩ _ ⟨⟨i', j'⟩, rfl⟩
  rw [XMat_anticommutator]
  exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun k _ ↦ Submodule.sum_mem _ fun l _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨(k, l), rfl⟩))

/-- The generators `{X_{i,j}}` span the full superoperator matrix algebra `Matrix ι ι ℂ`. -/
theorem span_range_XMat_eq_top :
    Submodule.span ℂ (Set.range fun p : ι × ι ↦ XMat b p.1 p.2) = ⊤ := by
  rw [eq_top_iff]
  intro M _
  rw [← (XMatBasis b).expansion M]
  exact Submodule.sum_mem _ fun p _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, by simp⟩)

end XMatAlgebra

section UnitarySubalgebra

variable {κ ι : Type*} [Fintype κ] [Fintype ι] (b : HermitianBasis κ ι)

/-- When the basis element `b i0` is proportional to the identity matrix, `CMat b i0 = 0`. -/
theorem CMat_eq_zero_of_basis_one [DecidableEq κ] {i0 : ι}
    (hi0 : b i0 = ((Real.sqrt (Fintype.card κ))⁻¹ : ℂ) • (1 : Matrix κ κ ℂ)) :
    CMat b i0 = 0 := by
  ext i j
  rw [CMat_apply, Matrix.zero_apply, ofReal_cConst, hi0]
  simp [Matrix.trace_mul_comm (b i) (b j)]

/-- The `(n - 1)`-generated unitary Lie submodule spanned by `{C_i | i ≠ i0}`. -/
def unitarySubmodule (i0 : ι) : Submodule ℂ (Matrix ι ι ℂ) :=
  Submodule.span ℂ (Set.range fun i : {i : ι // i ≠ i0} ↦ CMat b i.1)

/-- Definitional formula for `unitarySubmodule`. -/
theorem unitarySubmodule_def (i0 : ι) :
    unitarySubmodule b i0 =
      Submodule.span ℂ (Set.range fun i : {i : ι // i ≠ i0} ↦ CMat b i.1) := by
  rfl

/-- Every `C_k` belongs to `unitarySubmodule b i0` whenever `b i0 = (1 / √m) • 1`. -/
theorem CMat_mem_unitarySubmodule [DecidableEq κ] {i0 : ι}
    (hi0 : b i0 = ((Real.sqrt (Fintype.card κ))⁻¹ : ℂ) • (1 : Matrix κ κ ℂ)) (k : ι) :
    CMat b k ∈ unitarySubmodule b i0 := by
  by_cases hk : k = i0
  · subst hk
    rw [CMat_eq_zero_of_basis_one b hi0]
    exact Submodule.zero_mem _
  · exact Submodule.subset_span ⟨⟨k, hk⟩, rfl⟩

/-- When `b i0 = (1 / √m) • 1`, `unitarySubmodule b i0` equals the full span of `{C_i}`. -/
theorem unitarySubmodule_eq_CMat_span [DecidableEq κ] {i0 : ι}
    (hi0 : b i0 = ((Real.sqrt (Fintype.card κ))⁻¹ : ℂ) • (1 : Matrix κ κ ℂ)) :
    unitarySubmodule b i0 = Submodule.span ℂ (Set.range (CMat b)) := by
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    exact Submodule.subset_span ⟨i.1, rfl⟩
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨k, rfl⟩
    exact CMat_mem_unitarySubmodule b hi0 k

/-- `unitarySubmodule b i0` is closed under the matrix commutator `A * B - B * A`. -/
theorem unitarySubmodule_lie_closed [DecidableEq κ] {i0 : ι}
    (hi0 : b i0 = ((Real.sqrt (Fintype.card κ))⁻¹ : ℂ) • (1 : Matrix κ κ ℂ))
    {A B : Matrix ι ι ℂ} (hA : A ∈ unitarySubmodule b i0) (hB : B ∈ unitarySubmodule b i0) :
    A * B - B * A ∈ unitarySubmodule b i0 := by
  rw [unitarySubmodule_eq_CMat_span b hi0] at hA hB ⊢
  exact CMat_span_lie_closed b hA hB

/-- `unitarySubmodule b i0` is closed under the Lie bracket `⁅A, B⁆`. -/
theorem unitarySubmodule_bracket_closed [DecidableEq κ] {i0 : ι}
    (hi0 : b i0 = ((Real.sqrt (Fintype.card κ))⁻¹ : ℂ) • (1 : Matrix κ κ ℂ))
    {A B : Matrix ι ι ℂ} (hA : A ∈ unitarySubmodule b i0) (hB : B ∈ unitarySubmodule b i0) :
    ⁅A, B⁆ ∈ unitarySubmodule b i0 := by
  rw [Ring.lie_def]
  exact unitarySubmodule_lie_closed b hi0 hA hB

private lemma card_pos_of_hermitianBasis (b : HermitianBasis κ ι) (i0 : ι) :
    0 < Fintype.card κ := by
  by_contra h
  have h0 : Fintype.card κ = 0 := Nat.eq_zero_of_not_pos h
  have hemp : IsEmpty κ := Fintype.card_eq_zero_iff.mp h0
  have htr : (b i0 * b i0).trace = 0 := by simp [Matrix.trace]
  rw [b.trace_mul_self i0] at htr
  exact one_ne_zero htr

/-- When `b i0 = (1 / √m) • 1`, the remaining `n - 1` structure-constant matrices
`{C_i | i ≠ i0}` are `ℂ`-linearly independent. -/
theorem linearIndependent_CMat_ne [DecidableEq κ] {i0 : ι}
    (hi0 : b i0 = ((Real.sqrt (Fintype.card κ))⁻¹ : ℂ) • (1 : Matrix κ κ ℂ)) :
    LinearIndependent ℂ (fun i : {i : ι // i ≠ i0} ↦ CMat b i.1) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro a ha
  let M : Matrix κ κ ℂ := ∑ i : {i : ι // i ≠ i0}, a i • b i.1
  have hcomm_basis : ∀ k : ι, M * b k = b k * M := by
    intro k
    apply sub_eq_zero.mp
    apply b.ext_trace_mul
    intro l
    rw [Matrix.zero_mul, Matrix.trace_zero, Matrix.trace_mul_comm _ (b l)]
    have htr : (b l * (M * b k - b k * M)).trace =
        Complex.I * (∑ i : {i : ι // i ≠ i0}, a i • CMat b i.1) k l := by
      rw [Matrix.mul_sub]
      simp only [M, Finset.sum_mul, Matrix.smul_mul, Matrix.mul_smul, ← Finset.sum_sub_distrib,
        Matrix.trace_sum, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, Matrix.sum_apply,
        Matrix.smul_apply, CMat_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hc : (b l * (b i.1 * b k)).trace - (b l * (b k * b i.1)).trace =
          Complex.I * (cConst b i.1 k l : ℂ) := by
        rw [← Matrix.trace_sub, ← Matrix.mul_sub, ← cConst_cycle1 b i.1 k l, ofReal_cConst]
        have hI2 : Complex.I * (-Complex.I) = 1 := by simp
        rw [← mul_assoc, hI2, one_mul]
      rw [← mul_sub, hc]
      ring
    rw [htr, ha, Matrix.zero_apply, mul_zero]
  have hcomm_all : ∀ A : Matrix κ κ ℂ, M * A = A * M := by
    intro A
    conv_lhs => rw [← b.expansion A]
    conv_rhs => rw [← b.expansion A]
    simp only [Matrix.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hcomm_basis k]
  have hκpos : 0 < Fintype.card κ := card_pos_of_hermitianBasis b i0
  obtain ⟨r0⟩ := Fintype.card_pos_iff.mp hκpos
  let c : ℂ := M r0 r0
  have hM_scalar : M = c • (1 : Matrix κ κ ℂ) := by
    ext r s
    have hE := congrArg (fun X : Matrix κ κ ℂ ↦ X r r0) (hcomm_all (Matrix.single s r0 1))
    rw [Matrix.mul_apply, Matrix.mul_apply] at hE
    have hL : ∑ x : κ, M r x * Matrix.single s r0 (1 : ℂ) x r0 = M r s := by
      rw [Finset.sum_eq_single s]
      · simp
      · intro x _ hxs
        simp [Ne.symm hxs]
      · intro hs
        exact False.elim (hs (Finset.mem_univ _))
    have hR : ∑ x : κ, Matrix.single s r0 (1 : ℂ) r x * M x r0 =
        if r = s then c else 0 := by
      by_cases hrs : r = s
      · subst hrs
        rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl)), Finset.sum_eq_single r0]
        · simp [c]
        · intro x _ hxr
          simp [Ne.symm hxr]
        · intro hr0
          exact False.elim (hr0 (Finset.mem_univ _))
      · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hrs h))]
        refine Finset.sum_eq_zero fun x _ ↦ ?_
        simp [Ne.symm hrs]
    rw [hL, hR] at hE
    simpa [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] using hE
  have htr_zero : (M * b i0).trace = 0 := by
    simp only [M, Finset.sum_mul, Matrix.smul_mul, Matrix.trace_sum, Matrix.trace_smul,
      smul_eq_mul]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [b.trace_mul_ne i.2, mul_zero]
  have htr_scalar : (M * b i0).trace = c * (Real.sqrt (Fintype.card κ) : ℂ) := by
    rw [hM_scalar, hi0, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul,
      Matrix.trace_smul, Matrix.trace_one, smul_eq_mul, smul_eq_mul]
    have hsqrt_ne : (Real.sqrt (Fintype.card κ) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr hκpos))
    have hsq : (Real.sqrt (Fintype.card κ) : ℂ) * (Real.sqrt (Fintype.card κ) : ℂ) =
        (Fintype.card κ : ℂ) := by
      exact_mod_cast Real.mul_self_sqrt (Nat.cast_nonneg _)
    calc
      c * ((Real.sqrt (Fintype.card κ) : ℂ)⁻¹ * (Fintype.card κ : ℂ))
          = c * (((Real.sqrt (Fintype.card κ) : ℂ)⁻¹ *
              (Real.sqrt (Fintype.card κ) : ℂ)) * (Real.sqrt (Fintype.card κ) : ℂ)) := by
              rw [← hsq, mul_assoc]
      _ = c * (Real.sqrt (Fintype.card κ) : ℂ) := by
              rw [inv_mul_cancel₀ hsqrt_ne, one_mul]
  have hsqrt_ne : (Real.sqrt (Fintype.card κ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr hκpos))
  have hc0 : c = 0 := (mul_eq_zero.mp (htr_scalar.symm.trans htr_zero)).resolve_right hsqrt_ne
  have hM0 : M = 0 := by
    rw [hM_scalar, hc0, zero_smul]
  have hli : LinearIndependent ℂ (fun i : {i : ι // i ≠ i0} ↦ b i.1) :=
    b.linearIndependent.comp Subtype.val Subtype.coe_injective
  exact (Fintype.linearIndependent_iff.mp hli) a hM0

/-- The unitary Lie subalgebra `unitarySubmodule b i0` has `ℂ`-dimension `n - 1`
(where `n = Fintype.card ι`). -/
theorem finrank_unitarySubmodule [DecidableEq κ] {i0 : ι}
    (hi0 : b i0 = ((Real.sqrt (Fintype.card κ))⁻¹ : ℂ) • (1 : Matrix κ κ ℂ)) :
    Module.finrank ℂ (unitarySubmodule b i0) = Fintype.card ι - 1 := by
  classical
  rw [unitarySubmodule_def, finrank_span_eq_card (linearIndependent_CMat_ne b hi0),
    Fintype.card_subtype_compl, Fintype.card_subtype_eq]

/-- The `ℂ`-linear span of `{C_i}` has dimension `n - 1` whenever `b i0 = (1 / √m) • 1`. -/
theorem finrank_CMat_span_eq_sub_one [DecidableEq κ] {i0 : ι}
    (hi0 : b i0 = ((Real.sqrt (Fintype.card κ))⁻¹ : ℂ) • (1 : Matrix κ κ ℂ)) :
    Module.finrank ℂ (Submodule.span ℂ (Set.range (CMat b))) = Fintype.card ι - 1 := by
  rw [← unitarySubmodule_eq_CMat_span b hi0]
  exact finrank_unitarySubmodule b hi0

private lemma superopMatrix_liouvilleH_eq [DecidableEq κ] (ℏ : ℝ) (H : Matrix κ κ ℂ) :
    b.superopMatrix (liouvilleH ℏ H) =
      (-(1 / (ℏ : ℂ))) • ∑ k, b.coord H k • CMat b k := by
  ext i j
  rw [HermitianBasis.superopMatrix_apply, liouvilleH_apply, Matrix.mul_smul, Matrix.trace_smul]
  conv_lhs =>
    arg 2; arg 1; arg 2
    rw [← b.expansion H]
  simp only [Finset.sum_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_sub,
    ← Finset.sum_sub_distrib, Matrix.trace_sum, Matrix.trace_sub, Matrix.trace_smul,
    Matrix.sum_apply, Matrix.smul_apply, CMat_apply, HermitianBasis.coord_apply, smul_eq_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hc : (b i * (b k * b j)).trace - (b i * (b j * b k)).trace =
      -Complex.I * (cConst b k i j : ℂ) := by
    rw [← Matrix.trace_sub, ← Matrix.mul_sub, cConst_swap12, Complex.ofReal_neg, ofReal_cConst]
    have hI2 : (-Complex.I) * (-Complex.I) = -1 := by
      ring_nf
      rw [Complex.I_sq]
    rw [mul_neg, ← mul_assoc, hI2]
    ring
  rw [← mul_sub, hc]
  ring_nf
  rw [Complex.I_sq]
  ring

/-- When transition rates vanish (`γ = 0`), the superoperator matrix of the full Liouvillian lies
in the Lie span of `{C_i}`. -/
theorem superopMatrix_liouvillian_zero_mem_CMat_span [DecidableEq κ] {μ : Type*} [Fintype μ]
    (ℏ : ℝ) (H : Matrix κ κ ℂ) (A : μ → Matrix κ κ ℂ) :
    b.superopMatrix (liouvillian ℏ H (0 : Matrix μ μ ℂ) A) ∈
      Submodule.span ℂ (Set.range (CMat b)) := by
  rw [liouvillian_zero_rates, superopMatrix_liouvilleH_eq]
  exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun k _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩))

/-- When transition rates vanish (`γ = 0`) and `b i0 = (1 / √m) • 1`, the superoperator matrix
of the full Liouvillian lies in the `(n - 1)`-dimensional unitary Lie subalgebra
`unitarySubmodule b i0`. -/
theorem superopMatrix_liouvillian_zero_mem_unitarySubmodule [DecidableEq κ]
    {μ : Type*} [Fintype μ] {i0 : ι}
    (hi0 : b i0 = ((Real.sqrt (Fintype.card κ))⁻¹ : ℂ) • (1 : Matrix κ κ ℂ))
    (ℏ : ℝ) (H : Matrix κ κ ℂ) (A : μ → Matrix κ κ ℂ) :
    b.superopMatrix (liouvillian ℏ H (0 : Matrix μ μ ℂ) A) ∈ unitarySubmodule b i0 := by
  rw [unitarySubmodule_eq_CMat_span b hi0]
  exact superopMatrix_liouvillian_zero_mem_CMat_span b ℏ H A

end UnitarySubalgebra

end Papers.arxiv_2606_26477
