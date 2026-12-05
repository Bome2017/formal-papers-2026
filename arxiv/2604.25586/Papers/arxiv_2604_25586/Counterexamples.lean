module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiarou Jin, Yanyong Hong, "Nilpotency and
   Frattini theory for transposed Poisson algebras", arXiv:2604.25586 (v2),
   https://arxiv.org/abs/2604.25586, DOI: https://doi.org/10.1142/s0219498828500144. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2604.25586/README.md.
-/

public import Papers.arxiv_2604_25586.BasicProperties
public import Mathlib.Data.Finsupp.Defs
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Source Discrepancy Counterexamples (Annihilators and Frattini Subalgebras)

This module formalizes three genuine counterexamples witnessing missing hypotheses in
`Jin_Hong_4_27__arxiv.tex` (`arXiv:2604.25586v2`), proved under
standard Lean axioms:

1. `Papers.«arxiv-2604.25586».counterexample_idealpro3_subalgebra`: `Ann_L(B)` need not be an ideal
   when `B` is merely a subalgebra (not an ideal) of a 2-dimensional transposed Poisson algebra.
2. `Papers.«arxiv-2604.25586».counterexample_Fpro1_c` and `counterexample_Fpro1_d`: in an
   infinite-dimensional transposed Poisson algebra `OpenUnitRatAlg` with zero bracket, there are no
   maximal subalgebras, so `F(P) = P`, refuting the finite-dimensionality-omitted parts `(c)` and
   `(d)` of Proposition `Fpro1`.
3. `Papers.«arxiv-2604.25586».counterexample_Frattiniideallem1`: in the infinite-dimensional
   semidirect dialgebra `EndSemidirect`, an ideal `I` satisfies `I ≤ F(C)` (with `C = I`) while
   `I ≰ F(P)`, refuting Lemma `Frattiniideallem1` without finite-dimensionality.

## Source correspondence

From `Jin_Hong_4_27__arxiv.tex` (`arXiv:2604.25586v2`):
- Proposition `idealpro3` (PDF Proposition 2.10, L501–503): `counterexample_idealpro3_subalgebra`.
- Proposition `Fpro1` (c), (d) (L748–756): `openUnitRatAlg_no_maximal_subalgebra`,
  `openUnitRatAlg_frattiniSubalgebra_eq_top`, `counterexample_Fpro1_c`, `counterexample_Fpro1_d`.
- Lemma `Frattiniideallem1` (PDF Lemma 4.16, L930–932): `counterexample_Frattiniideallem1`.

## Formalization notes

Each theorem in this module directly witnesses a missing hypothesis in the source manuscript
documented in `Papers/arxiv-2604.25586/README.md` (`## Formalization Notes`).
-/

@[expose] public section

namespace Papers.arxiv_2604_25586

/-! ### 1. Counterexample to Proposition `idealpro3` for a Non-Ideal Subalgebra -/

section Aff2Counterexample

/-- Two-dimensional transposed Poisson algebra over `ℚ` with zero associative product and
non-abelian 2-dimensional Lie bracket `[e₁, e₂] = e₂`. -/
@[ext]
structure Aff2TP where
  /-- First coordinate (along `e₁`). -/
  x : ℚ
  /-- Second coordinate (along `e₂`). -/
  y : ℚ

namespace Aff2TP

/-- `AddCommGroup` on `Aff2TP`. -/
instance instAddCommGroup : AddCommGroup Aff2TP where
  add u v := ⟨u.x + v.x, u.y + v.y⟩
  add_assoc u v w := Aff2TP.ext (add_assoc u.x v.x w.x) (add_assoc u.y v.y w.y)
  zero := ⟨0, 0⟩
  zero_add u := Aff2TP.ext (zero_add u.x) (zero_add u.y)
  add_zero u := Aff2TP.ext (add_zero u.x) (add_zero u.y)
  nsmul n u := ⟨n • u.x, n • u.y⟩
  nsmul_zero u := Aff2TP.ext (zero_nsmul u.x) (zero_nsmul u.y)
  nsmul_succ n u := Aff2TP.ext (succ_nsmul u.x n) (succ_nsmul u.y n)
  neg u := ⟨-u.x, -u.y⟩
  zsmul n u := ⟨n • u.x, n • u.y⟩
  zsmul_zero' u := Aff2TP.ext (zero_zsmul u.x) (zero_zsmul u.y)
  zsmul_succ' n u := Aff2TP.ext (SubNegMonoid.zsmul_succ' n u.x) (SubNegMonoid.zsmul_succ' n u.y)
  zsmul_neg' n u := Aff2TP.ext (SubNegMonoid.zsmul_neg' n u.x) (SubNegMonoid.zsmul_neg' n u.y)
  neg_add_cancel u := Aff2TP.ext (neg_add_cancel u.x) (neg_add_cancel u.y)
  add_comm u v := Aff2TP.ext (add_comm u.x v.x) (add_comm u.y v.y)

/-- `Module ℚ` on `Aff2TP`. -/
instance instModule : Module ℚ Aff2TP where
  smul c u := ⟨c * u.x, c * u.y⟩
  one_smul u := Aff2TP.ext (one_mul u.x) (one_mul u.y)
  mul_smul c₁ c₂ u := Aff2TP.ext (mul_assoc c₁ c₂ u.x) (mul_assoc c₁ c₂ u.y)
  smul_zero c := Aff2TP.ext (mul_zero c) (mul_zero c)
  smul_add c u v := Aff2TP.ext (mul_add c u.x v.x) (mul_add c u.y v.y)
  add_smul c₁ c₂ u := Aff2TP.ext (add_mul c₁ c₂ u.x) (add_mul c₁ c₂ u.y)
  zero_smul u := Aff2TP.ext (zero_mul u.x) (zero_mul u.y)

/-- Zero-product `NonUnitalCommRing` on `Aff2TP`. -/
instance instNonUnitalCommRing : NonUnitalCommRing Aff2TP where
  mul _ _ := 0
  left_distrib _ _ _ := (add_zero 0).symm
  right_distrib _ _ _ := (add_zero 0).symm
  zero_mul _ := rfl
  mul_zero _ := rfl
  mul_assoc _ _ _ := rfl
  mul_comm _ _ := rfl

/-- `IsScalarTower` on `Aff2TP`. -/
instance instIsScalarTower : IsScalarTower ℚ Aff2TP Aff2TP where
  smul_assoc _ _ _ := (smul_zero _).symm

/-- `SMulCommClass` on `Aff2TP`. -/
instance instSMulCommClass : SMulCommClass ℚ Aff2TP Aff2TP where
  smul_comm c _ _ := smul_zero c

@[simp] theorem zero_x : (0 : Aff2TP).x = 0 := rfl
@[simp] theorem zero_y : (0 : Aff2TP).y = 0 := rfl
@[simp] theorem add_x (u v : Aff2TP) : (u + v).x = u.x + v.x := rfl
@[simp] theorem add_y (u v : Aff2TP) : (u + v).y = u.y + v.y := rfl
@[simp] theorem smul_x (c : ℚ) (u : Aff2TP) : (c • u).x = c * u.x := rfl
@[simp] theorem smul_y (c : ℚ) (u : Aff2TP) : (c • u).y = c * u.y := rfl
@[simp] theorem mul_eq_zero (u v : Aff2TP) : u * v = 0 := rfl

end Aff2TP

/-- The 2-dimensional affine Lie bracket `[u, v] = ⟨0, u.x * v.y - u.y * v.x⟩` on `Aff2TP`. -/
def aff2Br : Aff2TP →ₗ[ℚ] Aff2TP →ₗ[ℚ] Aff2TP :=
  LinearMap.mk₂ ℚ
    (fun u v ↦ ⟨0, u.x * v.y - u.y * v.x⟩)
    (fun _ _ _ ↦ Aff2TP.ext (by simp) (by
      simp
      ring))
    (fun _ _ _ ↦ Aff2TP.ext (by simp) (by
      simp
      ring))
    (fun _ _ _ ↦ Aff2TP.ext (by simp) (by
      simp
      ring))
    (fun _ _ _ ↦ Aff2TP.ext (by simp) (by
      simp
      ring))

/-- Evaluation of `aff2Br`. -/
@[simp]
theorem aff2Br_apply (u v : Aff2TP) : aff2Br u v = ⟨0, u.x * v.y - u.y * v.x⟩ := by
  simp [aff2Br]

/-- `aff2Br` is a transposed Poisson bracket on `Aff2TP`. -/
theorem aff2Br_isTransposedPoissonBracket : aff2Br.IsTransposedPoissonBracket := by
  rw [LinearMap.isTransposedPoissonBracket_iff, LinearMap.isLieBracket_iff,
    LinearMap.isTransposedLeibniz_iff]
  refine ⟨⟨fun u ↦ ?_, fun u v w ↦ ?_⟩, fun u v w ↦ ?_⟩
  · apply Aff2TP.ext
    · simp
    · simp
      ring
  · apply Aff2TP.ext
    · simp
    · simp
      ring
  · apply Aff2TP.ext
    · simp
    · simp

/-- Counterexample to Proposition `idealpro3` (L501–503) when `B` is only a subalgebra (not an
ideal): for `B = ℚ · e₁` in `Aff2TP`, `Ann_L(B)` is not closed under the bracket with `Aff2TP`. -/
theorem counterexample_idealpro3_subalgebra :
    ∃ (B : DialgebraSubalgebra (LinearMap.mul ℚ Aff2TP) aff2Br),
      ¬ (∀ p : Aff2TP, ∀ x ∈ annL aff2Br B.toSubmodule,
        aff2Br p x ∈ annL aff2Br B.toSubmodule) := by
  let e1 : Aff2TP := ⟨1, 0⟩
  let e2 : Aff2TP := ⟨0, 1⟩
  let B : DialgebraSubalgebra (LinearMap.mul ℚ Aff2TP) aff2Br :=
    { toSubmodule := ℚ ∙ e1
      mul_mem' := fun _ _ ↦ by
        change _ * _ ∈ ℚ ∙ e1
        rw [Aff2TP.mul_eq_zero]
        exact Submodule.zero_mem _
      br_mem' := fun {u v} hu hv ↦ by
        rcases Submodule.mem_span_singleton.mp hu with ⟨a, rfl⟩
        rcases Submodule.mem_span_singleton.mp hv with ⟨b, rfl⟩
        have h0 : aff2Br (a • e1) (b • e1) = 0 := by
          apply Aff2TP.ext
          · simp [e1]
          · simp [e1]
        rw [h0]
        exact Submodule.zero_mem _ }
  refine ⟨B, fun h ↦ ?_⟩
  have he1_mem : e1 ∈ B.toSubmodule := Submodule.mem_span_singleton_self e1
  have he1_ann : e1 ∈ annL aff2Br B.toSubmodule := by
    rw [mem_annL]
    intro u hu
    rcases Submodule.mem_span_singleton.mp hu with ⟨a, rfl⟩
    apply Aff2TP.ext
    · simp [e1]
    · simp [e1]
  have h1 := h e2 e1 he1_ann
  rw [mem_annL] at h1
  have h0 := h1 e1 he1_mem
  have hy : (aff2Br (aff2Br e2 e1) e1).y = (0 : Aff2TP).y := congr_arg Aff2TP.y h0
  simp [e1, e2] at hy

end Aff2Counterexample

/-! ### 2. Counterexample to Proposition `Fpro1` (c), (d) in Infinite Dimension -/

section OpenUnitRatCounterexample

/-- The open rational unit interval `(0, 1) ∩ ℚ`. -/
abbrev RatUnit := {q : ℚ // 0 < q ∧ q < 1}

/-- The infinite-dimensional commutative associative `ℚ`-algebra spanned by `{e_q | q ∈ (0, 1) ∩ ℚ}`
with multiplication `e_q · e_r = e_{q+r}` if `q + r < 1` and `0` otherwise. -/
structure OpenUnitRatAlg where
  /-- Coordinate function on `RatUnit` with finite support. -/
  val : RatUnit →₀ ℚ

namespace OpenUnitRatAlg

/-- Extensionality for `OpenUnitRatAlg`. -/
@[ext]
theorem ext {x y : OpenUnitRatAlg} (h : x.val = y.val) : x = y := by
  cases x
  cases y
  congr

/-- Basis-scaled element `a • e_q` in `OpenUnitRatAlg`. -/
noncomputable def ofSingle (q : RatUnit) (a : ℚ) : OpenUnitRatAlg := ⟨Finsupp.single q a⟩

/-- Coordinate function of `ofSingle`. -/
theorem ofSingle_val (q : RatUnit) (a : ℚ) : (ofSingle q a).val = Finsupp.single q a := by
  rfl

/-- `AddCommGroup` on `OpenUnitRatAlg`. -/
noncomputable instance instAddCommGroup : AddCommGroup OpenUnitRatAlg where
  add x y := ⟨x.val + y.val⟩
  add_assoc x y z := ext (add_assoc x.val y.val z.val)
  zero := ⟨0⟩
  zero_add x := ext (zero_add x.val)
  add_zero x := ext (add_zero x.val)
  nsmul n x := ⟨n • x.val⟩
  nsmul_zero x := ext (zero_nsmul x.val)
  nsmul_succ n x := ext (succ_nsmul x.val n)
  neg x := ⟨-x.val⟩
  zsmul n x := ⟨n • x.val⟩
  zsmul_zero' x := ext (zero_zsmul x.val)
  zsmul_succ' n x := ext (SubNegMonoid.zsmul_succ' n x.val)
  zsmul_neg' n x := ext (SubNegMonoid.zsmul_neg' n x.val)
  neg_add_cancel x := ext (neg_add_cancel x.val)
  add_comm x y := ext (add_comm x.val y.val)

/-- `Module ℚ` on `OpenUnitRatAlg`. -/
noncomputable instance instModule : Module ℚ OpenUnitRatAlg where
  smul c x := ⟨c • x.val⟩
  one_smul x := ext (one_smul ℚ x.val)
  mul_smul c₁ c₂ x := ext (mul_smul c₁ c₂ x.val)
  smul_zero c := ext (smul_zero c)
  smul_add c x y := ext (smul_add c x.val y.val)
  add_smul c₁ c₂ x := ext (add_smul c₁ c₂ x.val)
  zero_smul x := ext (zero_smul ℚ x.val)

@[simp] theorem zero_val : (0 : OpenUnitRatAlg).val = 0 := rfl
@[simp] theorem add_val (x y : OpenUnitRatAlg) : (x + y).val = x.val + y.val := rfl
@[simp] theorem neg_val (x : OpenUnitRatAlg) : (-x).val = -x.val := rfl
@[simp] theorem sub_val (x y : OpenUnitRatAlg) : (x - y).val = x.val - y.val := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  rfl
@[simp] theorem smul_val (c : ℚ) (x : OpenUnitRatAlg) : (c • x).val = c • x.val := rfl

private noncomputable def mulSingle (q : RatUnit) (a : ℚ) (r : RatUnit) (b : ℚ) :
    RatUnit →₀ ℚ :=
  if h : q.1 + r.1 < 1 then
    Finsupp.single ⟨q.1 + r.1, add_pos q.2.1 r.2.1, h⟩ (a * b)
  else 0

private lemma mulSingle_zero_left (q r : RatUnit) (b : ℚ) : mulSingle q 0 r b = 0 := by
  unfold mulSingle
  split_ifs
  · simp
  · simp

private lemma mulSingle_zero_right (q r : RatUnit) (a : ℚ) : mulSingle q a r 0 = 0 := by
  unfold mulSingle
  split_ifs
  · simp
  · simp

private lemma mulSingle_add_left (q r : RatUnit) (a₁ a₂ b : ℚ) :
    mulSingle q (a₁ + a₂) r b = mulSingle q a₁ r b + mulSingle q a₂ r b := by
  unfold mulSingle
  split_ifs
  · rw [add_mul, Finsupp.single_add]
  · simp

private lemma mulSingle_add_right (q r : RatUnit) (a b₁ b₂ : ℚ) :
    mulSingle q a r (b₁ + b₂) = mulSingle q a r b₁ + mulSingle q a r b₂ := by
  unfold mulSingle
  split_ifs
  · rw [mul_add, Finsupp.single_add]
  · simp

private lemma mulSingle_smul_left (c : ℚ) (q r : RatUnit) (a b : ℚ) :
    mulSingle q (c * a) r b = c • mulSingle q a r b := by
  unfold mulSingle
  split_ifs
  · rw [mul_assoc, Finsupp.smul_single, smul_eq_mul]
  · simp

private lemma mulSingle_comm (q r : RatUnit) (a b : ℚ) :
    mulSingle q a r b = mulSingle r b q a := by
  unfold mulSingle
  have hiff : q.1 + r.1 < 1 ↔ r.1 + q.1 < 1 := by rw [add_comm]
  by_cases h : q.1 + r.1 < 1
  · have h' : r.1 + q.1 < 1 := hiff.mp h
    rw [dite_eq_left h, dite_eq_left h', mul_comm]
    congr 1
    exact Subtype.ext (add_comm q.1 r.1)
  · have h' : ¬ r.1 + q.1 < 1 := fun hc ↦ h (hiff.mpr hc)
    rw [dite_eq_right h, dite_eq_right h']

private noncomputable def mulFinsupp (f g : RatUnit →₀ ℚ) : RatUnit →₀ ℚ :=
  f.sum fun q a ↦ g.sum fun r b ↦ mulSingle q a r b

private lemma mulFinsupp_zero_left (g : RatUnit →₀ ℚ) : mulFinsupp 0 g = 0 := by
  unfold mulFinsupp
  simp

private lemma mulFinsupp_zero_right (f : RatUnit →₀ ℚ) : mulFinsupp f 0 = 0 := by
  unfold mulFinsupp
  simp

private lemma mulFinsupp_add_left (f₁ f₂ g : RatUnit →₀ ℚ) :
    mulFinsupp (f₁ + f₂) g = mulFinsupp f₁ g + mulFinsupp f₂ g := by
  unfold mulFinsupp
  rw [Finsupp.sum_add_index']
  · intro q
    simp [mulSingle_zero_left]
  · intro q a₁ a₂
    simp only [mulSingle_add_left, Finsupp.sum_add]

private lemma mulFinsupp_add_right (f g₁ g₂ : RatUnit →₀ ℚ) :
    mulFinsupp f (g₁ + g₂) = mulFinsupp f g₁ + mulFinsupp f g₂ := by
  unfold mulFinsupp
  have h : ∀ q a, (g₁ + g₂).sum (fun r b ↦ mulSingle q a r b) =
      g₁.sum (fun r b ↦ mulSingle q a r b) + g₂.sum (fun r b ↦ mulSingle q a r b) := by
    intro q a
    rw [Finsupp.sum_add_index']
    · intro r
      exact mulSingle_zero_right q r a
    · intro r b₁ b₂
      exact mulSingle_add_right q r a b₁ b₂
  simp only [h, Finsupp.sum_add]

private lemma mulFinsupp_comm (f g : RatUnit →₀ ℚ) : mulFinsupp f g = mulFinsupp g f := by
  unfold mulFinsupp
  rw [Finsupp.sum_comm]
  refine Finsupp.sum_congr fun r _ ↦ Finsupp.sum_congr fun q _ ↦ ?_
  exact mulSingle_comm q r _ _

private lemma mulFinsupp_single_left (q : RatUnit) (a : ℚ) (g : RatUnit →₀ ℚ) :
    mulFinsupp (Finsupp.single q a) g = g.sum fun r b ↦ mulSingle q a r b := by
  unfold mulFinsupp
  rw [Finsupp.sum_single_index]
  simp [mulSingle_zero_left]

private lemma mulFinsupp_single_single (q r : RatUnit) (a b : ℚ) :
    mulFinsupp (Finsupp.single q a) (Finsupp.single r b) = mulSingle q a r b := by
  rw [mulFinsupp_single_left, Finsupp.sum_single_index]
  exact mulSingle_zero_right q r a

private lemma mulFinsupp_smul_left (c : ℚ) (f g : RatUnit →₀ ℚ) :
    mulFinsupp (c • f) g = c • mulFinsupp f g := by
  induction f using Finsupp.induction_linear with
  | zero => simp [mulFinsupp_zero_left]
  | add f₁ f₂ ih₁ ih₂ =>
    rw [smul_add, mulFinsupp_add_left, mulFinsupp_add_left, smul_add, ih₁, ih₂]
  | single q a =>
    rw [Finsupp.smul_single, smul_eq_mul, mulFinsupp_single_left, mulFinsupp_single_left]
    simp only [mulSingle_smul_left, Finsupp.smul_sum]

private lemma mulFinsupp_smul_right (c : ℚ) (f g : RatUnit →₀ ℚ) :
    mulFinsupp f (c • g) = c • mulFinsupp f g := by
  rw [mulFinsupp_comm, mulFinsupp_smul_left, mulFinsupp_comm]

private lemma mulFinsupp_assoc_single (q r s : RatUnit) (a b c : ℚ) :
    mulFinsupp (mulSingle q a r b) (Finsupp.single s c) =
      mulFinsupp (Finsupp.single q a) (mulSingle r b s c) := by
  unfold mulSingle
  by_cases h1 : q.1 + r.1 < 1
  · by_cases h2 : r.1 + s.1 < 1
    · rw [dite_eq_left h1, dite_eq_left h2, mulFinsupp_single_single, mulFinsupp_single_single]
      unfold mulSingle
      by_cases h3 : q.1 + r.1 + s.1 < 1
      · have h3' : q.1 + (r.1 + s.1) < 1 := by linarith
        rw [dite_eq_left h3, dite_eq_left h3', mul_assoc]
        congr 1
        exact Subtype.ext (add_assoc q.1 r.1 s.1)
      · have h3' : ¬ q.1 + (r.1 + s.1) < 1 := by linarith
        rw [dite_eq_right h3, dite_eq_right h3']
    · rw [dite_eq_left h1, dite_eq_right h2, mulFinsupp_single_single, mulFinsupp_zero_right]
      unfold mulSingle
      have h3 : ¬ q.1 + r.1 + s.1 < 1 := by linarith [q.2.1]
      rw [dite_eq_right h3]
  · by_cases h2 : r.1 + s.1 < 1
    · rw [dite_eq_right h1, dite_eq_left h2, mulFinsupp_zero_left, mulFinsupp_single_single]
      unfold mulSingle
      have h3 : ¬ q.1 + (r.1 + s.1) < 1 := by linarith [s.2.1]
      rw [dite_eq_right h3]
    · rw [dite_eq_right h1, dite_eq_right h2, mulFinsupp_zero_left, mulFinsupp_zero_right]

private lemma mulFinsupp_assoc (f g h : RatUnit →₀ ℚ) :
    mulFinsupp (mulFinsupp f g) h = mulFinsupp f (mulFinsupp g h) := by
  induction f using Finsupp.induction_linear with
  | zero => simp [mulFinsupp_zero_left]
  | add f₁ f₂ ih₁ ih₂ =>
    rw [mulFinsupp_add_left, mulFinsupp_add_left, mulFinsupp_add_left, ih₁, ih₂]
  | single q a =>
    induction g using Finsupp.induction_linear with
    | zero => simp [mulFinsupp_zero_left, mulFinsupp_zero_right]
    | add g₁ g₂ ih₁ ih₂ =>
      rw [mulFinsupp_add_right, mulFinsupp_add_left, mulFinsupp_add_left, mulFinsupp_add_right,
        ih₁, ih₂]
    | single r b =>
      induction h using Finsupp.induction_linear with
      | zero => simp [mulFinsupp_zero_right]
      | add h₁ h₂ ih₁ ih₂ =>
        rw [mulFinsupp_add_right, mulFinsupp_add_right, mulFinsupp_add_right, ih₁, ih₂]
      | single s c =>
        rw [mulFinsupp_single_single, mulFinsupp_single_single]
        exact mulFinsupp_assoc_single q r s a b c

/-- `NonUnitalCommRing` on `OpenUnitRatAlg`. -/
noncomputable instance instNonUnitalCommRing : NonUnitalCommRing OpenUnitRatAlg where
  mul x y := ⟨x.val.sum fun q a ↦ y.val.sum fun r b ↦
    if h : q.1 + r.1 < 1 then
      Finsupp.single ⟨q.1 + r.1, add_pos q.2.1 r.2.1, h⟩ (a * b)
    else 0⟩
  left_distrib x y z := by exact ext (mulFinsupp_add_right x.val y.val z.val)
  right_distrib x y z := by exact ext (mulFinsupp_add_left x.val y.val z.val)
  zero_mul x := by exact ext (mulFinsupp_zero_left x.val)
  mul_zero x := by exact ext (mulFinsupp_zero_right x.val)
  mul_assoc x y z := by exact ext (mulFinsupp_assoc x.val y.val z.val)
  mul_comm x y := by exact ext (mulFinsupp_comm x.val y.val)

/-- `IsScalarTower` on `OpenUnitRatAlg`. -/
instance instIsScalarTower : IsScalarTower ℚ OpenUnitRatAlg OpenUnitRatAlg where
  smul_assoc c x y := ext (mulFinsupp_smul_left c x.val y.val)

/-- `SMulCommClass` on `OpenUnitRatAlg`. -/
instance instSMulCommClass : SMulCommClass ℚ OpenUnitRatAlg OpenUnitRatAlg where
  smul_comm c x y := (ext (mulFinsupp_smul_right c x.val y.val)).symm

private lemma mul_val (x y : OpenUnitRatAlg) : (x * y).val = mulFinsupp x.val y.val := rfl

private lemma mul_ofSingle_one (q r : RatUnit) (h : q.1 + r.1 < 1) :
    ofSingle q 1 * ofSingle r 1 = ofSingle ⟨q.1 + r.1, add_pos q.2.1 r.2.1, h⟩ 1 := by
  apply ext
  rw [mul_val, ofSingle_val, ofSingle_val, ofSingle_val, mulFinsupp_single_single]
  unfold mulSingle
  rw [dite_eq_left h, mul_one]

private lemma eq_sum_ofSingle (x : OpenUnitRatAlg) :
    x = ∑ q ∈ x.val.support, x.val q • ofSingle q 1 := by
  apply ext
  have hsum : (∑ q ∈ x.val.support, x.val q • ofSingle q 1).val =
      ∑ q ∈ x.val.support, x.val q • Finsupp.single q (1 : ℚ) := by
    induction x.val.support using Finset.cons_induction with
    | empty => simp
    | cons a t ha ih =>
      rw [Finset.sum_cons, Finset.sum_cons, add_val, smul_val, ofSingle_val, ih]
  rw [hsum]
  conv_lhs => rw [← Finsupp.sum_single x.val]
  rw [Finsupp.sum]
  congr 1
  ext q
  simp [Finsupp.smul_single]

private lemma support_mul_subset (x y : OpenUnitRatAlg) {s : RatUnit}
    (hs : s ∈ (x * y).val.support) :
    ∃ q ∈ x.val.support, ∃ r ∈ y.val.support, q.1 + r.1 = s.1 := by
  rw [mul_val] at hs
  have hne : (mulFinsupp x.val y.val) s ≠ 0 := Finsupp.mem_support_iff.mp hs
  unfold mulFinsupp at hne
  rw [Finsupp.sum_apply, Finsupp.sum] at hne
  obtain ⟨q, hq, hqne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  rw [Finsupp.sum_apply, Finsupp.sum] at hqne
  obtain ⟨r, hr, hrne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hqne
  refine ⟨q, hq, r, hr, ?_⟩
  unfold mulSingle at hrne
  split_ifs at hrne with hlt
  · by_contra hneq
    have hne' : s ≠ (⟨q.1 + r.1, add_pos q.2.1 r.2.1, hlt⟩ : RatUnit) :=
      fun heq ↦ hneq (congr_arg Subtype.val heq).symm
    exact hrne (Finsupp.single_eq_of_ne hne')
  · exact absurd rfl hrne

private lemma support_add_subset (x y : OpenUnitRatAlg) :
    (x + y).val.support ⊆ x.val.support ∪ y.val.support :=
  Finsupp.support_add

private lemma support_smul_subset (c : ℚ) (x : OpenUnitRatAlg) :
    (c • x).val.support ⊆ x.val.support :=
  Finsupp.support_smul

/-- Tail ideal `I_c = {x | ∀ q ∈ supp(x), c < q}`. -/
private def tailIdeal (c : ℚ) : DialgebraIdeal (LinearMap.mul ℚ OpenUnitRatAlg) 0 where
  carrier := {x : OpenUnitRatAlg | ∀ q ∈ x.val.support, c < q.1}
  zero_mem' q hq := by simp at hq
  add_mem' hx hy q hq := by
    rcases Finset.mem_union.mp (support_add_subset _ _ hq) with h | h
    · exact hx q h
    · exact hy q h
  smul_mem' c' x hx q hq := hx q (support_smul_subset c' x hq)
  mul_mem_left' p {x} hx s hs := by
    obtain ⟨r, _, q, hq, heq⟩ := support_mul_subset p x hs
    have h1 := hx q hq
    linarith [r.2.1]
  mul_mem_right' {x} p hx s hs := by
    obtain ⟨q, hq, r, _, heq⟩ := support_mul_subset x p hs
    have h1 := hx q hq
    linarith [r.2.1]
  br_mem_left' _ {_} _ q hq := by simp at hq
  br_mem_right' {_} _ _ q hq := by simp at hq

private lemma tailIdeal_mul_mem {c₁ c₂ : ℚ} {x y : OpenUnitRatAlg}
    (hx : x ∈ tailIdeal c₁) (hy : y ∈ tailIdeal c₂) :
    x * y ∈ tailIdeal (c₁ + c₂) := by
  intro s hs
  obtain ⟨q, hq, r, hr, heq⟩ := support_mul_subset x y hs
  linarith [hx q hq, hy r hr]

private lemma tailIdeal_anti {c₁ c₂ : ℚ} (h : c₁ ≤ c₂) : tailIdeal c₂ ≤ tailIdeal c₁ :=
  fun _ hx q hq ↦ lt_of_le_of_lt h (hx q hq)

private lemma tailIdeal_eq_bot_of_one_le {c : ℚ} (hc : 1 ≤ c) : tailIdeal c = ⊥ := by
  ext x
  simp only [DialgebraIdeal.mem_bot]
  constructor
  · intro hx
    apply ext
    ext q
    by_contra hne
    have hq : q ∈ x.val.support := Finsupp.mem_support_iff.mpr hne
    linarith [hx q hq, q.2.2]
  · rintro rfl
    exact (tailIdeal c).zero_mem

private lemma exists_pow_leftMulOp_eq_zero (x : OpenUnitRatAlg) :
    ∃ k : ℕ, ∀ v : OpenUnitRatAlg, (leftMulOp ℚ x ^ k) v = 0 := by
  by_cases hx0 : x = 0
  · refine ⟨1, fun v ↦ ?_⟩
    simp [hx0]
  · have hne : x.val.support.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      apply hx0
      apply ext
      ext q
      have : q ∉ x.val.support := by simp [hemp]
      exact Finsupp.notMem_support_iff.mp this
    let S := x.val.support.image Subtype.val
    have hSne : S.Nonempty := hne.image _
    let m : ℚ := S.min' hSne
    have hm_mem : m ∈ S := Finset.min'_mem S hSne
    obtain ⟨q₀, _, hq₀⟩ := Finset.mem_image.mp hm_mem
    have hm_pos : 0 < m := hq₀ ▸ q₀.2.1
    have hmin : ∀ q ∈ x.val.support, m ≤ q.1 := fun q hq ↦
      Finset.min'_le S q.1 (Finset.mem_image_of_mem _ hq)
    have hstep : ∀ n : ℕ, ∀ v : OpenUnitRatAlg,
        ∀ s ∈ ((leftMulOp ℚ x ^ n) v).val.support, (n : ℚ) * m < s.1 := by
      intro n
      induction n with
      | zero =>
        intro v s _
        simpa using s.2.1
      | succ n ih =>
        intro v s hs
        rw [pow_succ', mul_apply_eq_comp, leftMulOp_apply] at hs
        obtain ⟨q, hq, r, hr, heq⟩ := support_mul_subset x ((leftMulOp ℚ x ^ n) v) hs
        have hq' := hmin q hq
        have hr' := ih v r hr
        push_cast
        linarith
    obtain ⟨k, hk⟩ := exists_nat_gt (1 / m)
    have hkm : 1 ≤ (k : ℚ) * m := by
      have h1 : 1 / m * m < (k : ℚ) * m := mul_lt_mul_of_pos_right hk hm_pos
      rw [div_mul_cancel₀ _ (ne_of_gt hm_pos)] at h1
      exact le_of_lt h1
    refine ⟨k, fun v ↦ ?_⟩
    apply ext
    ext s
    by_contra hne'
    have hs : s ∈ ((leftMulOp ℚ x ^ k) v).val.support := Finsupp.mem_support_iff.mpr hne'
    linarith [hstep k v s hs, s.2.2]

private lemma nontrivial_elem :
    ofSingle ⟨1 / 2, by norm_num, by norm_num⟩ 1 ≠ (0 : OpenUnitRatAlg) := by
  intro h
  have h1 := congr_arg (fun z : OpenUnitRatAlg ↦ z.val ⟨1 / 2, by norm_num, by norm_num⟩) h
  simp [ofSingle_val] at h1

end OpenUnitRatAlg

/-- The infinite-dimensional algebra `OpenUnitRatAlg` (with zero bracket) has no maximal
subalgebras. -/
theorem openUnitRatAlg_no_maximal_subalgebra
    (M : DialgebraSubalgebra (LinearMap.mul ℚ OpenUnitRatAlg) 0) : ¬ IsCoatom M := by
  intro hM
  have hne : M ≠ ⊤ := hM.1
  have hex : ∃ x : OpenUnitRatAlg, x ∉ M := by
    by_contra hall
    push Not at hall
    exact hne (by
      ext x
      simp [hall x])
  obtain ⟨x₀, hx₀⟩ := hex
  have hexq : ∃ q ∈ x₀.val.support, OpenUnitRatAlg.ofSingle q 1 ∉ M := by
    by_contra hall
    push Not at hall
    apply hx₀
    rw [OpenUnitRatAlg.eq_sum_ofSingle x₀]
    exact M.toSubmodule.sum_mem fun q hq ↦ M.smul_mem _ (hall q hq)
  obtain ⟨q₀, _, hq₀M⟩ := hexq
  let d : ℚ := q₀.1 / 2
  have hd_pos : 0 < d := half_pos q₀.2.1
  have h1_not_le : ¬ (OpenUnitRatAlg.tailIdeal (1 * d)).toSubalgebra ≤ M := by
    intro hle
    apply hq₀M
    apply hle
    rw [DialgebraSubalgebra.mem_toSubmodule, DialgebraIdeal.mem_toSubalgebra]
    intro r hr
    rw [OpenUnitRatAlg.ofSingle_val] at hr
    have hrq : r = q₀ := Finset.mem_singleton.mp (Finsupp.support_single_subset hr)
    subst hrq
    dsimp [d]
    linarith [r.2.1]
  have hexN : ∃ n : ℕ, (OpenUnitRatAlg.tailIdeal ((n + 1 : ℕ) * d)).toSubalgebra ≤ M := by
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / d)
    refine ⟨N, ?_⟩
    have h1 : 1 ≤ ((N + 1 : ℕ) : ℚ) * d := by
      have h2 : 1 / d * d < (N : ℚ) * d := mul_lt_mul_of_pos_right hN hd_pos
      rw [div_mul_cancel₀ _ (ne_of_gt hd_pos)] at h2
      push_cast
      linarith
    rw [OpenUnitRatAlg.tailIdeal_eq_bot_of_one_le h1]
    intro x hx
    rw [DialgebraSubalgebra.mem_toSubmodule, DialgebraIdeal.mem_toSubalgebra,
      DialgebraIdeal.mem_bot] at hx
    subst hx
    exact M.zero_mem
  classical
  set k := Nat.find hexN
  have hk_spec : (OpenUnitRatAlg.tailIdeal ((k + 1 : ℕ) * d)).toSubalgebra ≤ M := Nat.find_spec hexN
  have hk_pos : 0 < k := by
    by_contra hk0
    have hkeq : k = 0 := Nat.eq_zero_of_not_pos hk0
    rw [hkeq] at hk_spec
    exact h1_not_le (by simpa using hk_spec)
  have hI_not_le : ¬ (OpenUnitRatAlg.tailIdeal ((k : ℚ) * d)).toSubalgebra ≤ M := by
    have hmin := Nat.find_min hexN (Nat.sub_lt hk_pos Nat.zero_lt_one)
    have hkeq : ((k - 1 + 1 : ℕ) : ℚ) = (k : ℚ) := by
      rw [Nat.sub_add_cancel hk_pos]
    change ¬ (OpenUnitRatAlg.tailIdeal ((k - 1 + 1 : ℕ) * d)).toSubalgebra ≤ M at hmin
    rwa [hkeq] at hmin
  let I := OpenUnitRatAlg.tailIdeal ((k : ℚ) * d)
  have hII : ∀ u ∈ I, ∀ v ∈ I, u * v ∈ M := by
    intro u hu v hv
    have huv : u * v ∈ OpenUnitRatAlg.tailIdeal ((k : ℚ) * d + (k : ℚ) * d) :=
      OpenUnitRatAlg.tailIdeal_mul_mem hu hv
    have hle_c : ((k + 1 : ℕ) : ℚ) * d ≤ (k : ℚ) * d + (k : ℚ) * d := by
      have hk1 : (1 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk_pos
      push_cast
      nlinarith
    exact hk_spec (DialgebraIdeal.mem_toSubalgebra.mpr (OpenUnitRatAlg.tailIdeal_anti hle_c huv))
  have hMI_top : M ⊔ I.toSubalgebra = ⊤ := by
    refine hM.2 (M ⊔ I.toSubalgebra) (lt_of_le_of_ne le_sup_left ?_)
    intro heq
    exact hI_not_le (le_sup_right.trans heq.symm.le)
  have hMI_sub : M.toSubmodule ⊔ I.toSubmodule = ⊤ := by
    have := congr_arg DialgebraSubalgebra.toSubmodule hMI_top
    simpa [DialgebraIdeal.toSubmodule_sup_toSubalgebra] using this
  have hPI_le_M : ∀ x : OpenUnitRatAlg, ∀ v ∈ I, x * v ∈ M := by
    intro x
    let W : DialgebraIdeal (LinearMap.mul ℚ OpenUnitRatAlg) 0 :=
      { carrier := {v : OpenUnitRatAlg | v ∈ I ∧ x * v ∈ M}
        zero_mem' := ⟨I.zero_mem, by simp [M.zero_mem]⟩
        add_mem' := fun ha hb ↦
          ⟨I.add_mem ha.1 hb.1, mul_add x _ _ ▸ M.add_mem ha.2 hb.2⟩
        smul_mem' := fun c v hv ↦
          ⟨I.smul_mem c hv.1, mul_smul_comm c x v ▸ M.smul_mem c hv.2⟩
        mul_mem_left' := fun p {v} hv ↦ by
          refine ⟨I.mul_mem_left p hv.1, ?_⟩
          have hp : p ∈ M.toSubmodule ⊔ I.toSubmodule := hMI_sub ▸ trivial
          rcases Submodule.mem_sup.mp hp with ⟨m, hm, i, hi, rfl⟩
          change x * ((m + i) * v) ∈ M
          have hrearr : x * ((m + i) * v) = m * (x * v) + i * (x * v) := by
            rw [add_mul, mul_add, mul_left_comm x m v, mul_left_comm x i v]
          rw [hrearr]
          exact M.add_mem (M.mul_mem hm hv.2) (hII i hi (x * v) (I.mul_mem_left x hv.1))
        mul_mem_right' := fun {v} p hv ↦ by
          refine ⟨I.mul_mem_right p hv.1, ?_⟩
          have hp : p ∈ M.toSubmodule ⊔ I.toSubmodule := hMI_sub ▸ trivial
          rcases Submodule.mem_sup.mp hp with ⟨m, hm, i, hi, rfl⟩
          change x * (v * (m + i)) ∈ M
          have hrearr : x * (v * (m + i)) = m * (x * v) + i * (x * v) := by
            rw [mul_comm v (m + i), add_mul, mul_add, mul_left_comm x m v, mul_left_comm x i v]
          rw [hrearr]
          exact M.add_mem (M.mul_mem hm hv.2) (hII i hi (x * v) (I.mul_mem_left x hv.1))
        br_mem_left' := fun _ {_} _ ↦ ⟨I.zero_mem, by simp [M.zero_mem]⟩
        br_mem_right' := fun {_} _ _ ↦ ⟨I.zero_mem, by simp [M.zero_mem]⟩ }
    have hMI_le_W : M.toSubmodule ⊓ I.toSubmodule ≤ W.toSubmodule := by
      intro v hv
      refine ⟨hv.2, ?_⟩
      have hx : x ∈ M.toSubmodule ⊔ I.toSubmodule := hMI_sub ▸ trivial
      rcases Submodule.mem_sup.mp hx with ⟨m, hm, i, hi, rfl⟩
      rw [add_mul]
      exact M.add_mem (M.mul_mem hm hv.1) (hII i hi v hv.2)
    by_cases hWM : W.toSubalgebra ≤ M
    · exfalso
      obtain ⟨n, hn⟩ := OpenUnitRatAlg.exists_pow_leftMulOp_eq_zero x
      have hind : ∀ r : ℕ, ∀ v ∈ I, (leftMulOp ℚ x ^ r) v ∈ M → v ∈ M := by
        intro r
        induction r with
        | zero =>
          intro v _ hv
          simpa using hv
        | succ r ih =>
          intro v hv hrv
          rw [pow_succ, mul_apply_eq_comp, leftMulOp_apply] at hrv
          have hxv : x * v ∈ M := ih (x * v) (I.mul_mem_left x hv) hrv
          exact hWM (DialgebraIdeal.mem_toSubalgebra.mpr ⟨hv, hxv⟩)
      apply hI_not_le
      intro v hv
      have hvI : v ∈ I :=
        DialgebraIdeal.mem_toSubalgebra.mp (DialgebraSubalgebra.mem_toSubmodule.mp hv)
      exact hind n v hvI (hn v ▸ M.zero_mem)
    · have hMW_top : M ⊔ W.toSubalgebra = ⊤ :=
        hM.2 (M ⊔ W.toSubalgebra) (lt_of_le_of_ne le_sup_left fun heq ↦
          hWM (le_sup_right.trans heq.symm.le))
      have hMW_sub : M.toSubmodule ⊔ W.toSubmodule = ⊤ := by
        have := congr_arg DialgebraSubalgebra.toSubmodule hMW_top
        simpa [DialgebraIdeal.toSubmodule_sup_toSubalgebra] using this
      intro v hv
      have hv_mem : v ∈ M.toSubmodule ⊔ W.toSubmodule := hMW_sub ▸ trivial
      rcases Submodule.mem_sup.mp hv_mem with ⟨m, hm, w, hw, rfl⟩
      have hmI : m ∈ I := by
        have : m = (m + w) - w := by abel
        rw [this]
        exact I.sub_mem hv hw.1
      have hmw : m ∈ W := hMI_le_W ⟨hm, hmI⟩
      exact (W.add_mem hmw hw).2
  apply hI_not_le
  intro v hv
  have hvI : v ∈ I :=
    DialgebraIdeal.mem_toSubalgebra.mp (DialgebraSubalgebra.mem_toSubmodule.mp hv)
  rw [OpenUnitRatAlg.eq_sum_ofSingle v]
  refine M.toSubmodule.sum_mem fun q hq ↦ M.smul_mem _ ?_
  have hqc : (k : ℚ) * d < q.1 := hvI q hq
  have hc_nonneg : 0 ≤ (k : ℚ) * d := mul_nonneg (Nat.cast_nonneg k) (le_of_lt hd_pos)
  let r1 : RatUnit := ⟨(q.1 - (k : ℚ) * d) / 2, by linarith, by linarith [q.2.2]⟩
  let r2 : RatUnit := ⟨(q.1 + (k : ℚ) * d) / 2, by linarith, by linarith [q.2.2]⟩
  have hsum_lt : r1.1 + r2.1 < 1 := by
    dsimp [r1, r2]
    linarith [q.2.2]
  have hprod : OpenUnitRatAlg.ofSingle r1 1 * OpenUnitRatAlg.ofSingle r2 1 =
      OpenUnitRatAlg.ofSingle q 1 := by
    rw [OpenUnitRatAlg.mul_ofSingle_one r1 r2 hsum_lt]
    congr 1
    ext
    dsimp [r1, r2]
    ring
  rw [← hprod]
  refine hPI_le_M (OpenUnitRatAlg.ofSingle r1 1) (OpenUnitRatAlg.ofSingle r2 1) ?_
  intro s hs
  rw [OpenUnitRatAlg.ofSingle_val] at hs
  have hsr : s = r2 := Finset.mem_singleton.mp (Finsupp.support_single_subset hs)
  subst hsr
  dsimp [r2]
  linarith

/-- The Frattini subalgebra of `OpenUnitRatAlg` (with zero bracket) is the whole algebra `⊤`. -/
theorem openUnitRatAlg_frattiniSubalgebra_eq_top :
    frattiniSubalgebra (LinearMap.mul ℚ OpenUnitRatAlg) 0 = ⊤ := by
  ext x
  simp only [mem_frattiniSubalgebra, DialgebraSubalgebra.mem_top, iff_true]
  intro A hA
  exact False.elim (openUnitRatAlg_no_maximal_subalgebra A hA)

/-- Counterexample to Proposition `Fpro1` (c) (L748–756) without finite-dimensionality:
`⊥ ⊔ F(P) = ⊤` while `⊥ ≠ ⊤`. -/
theorem counterexample_Fpro1_c :
    ∃ A : DialgebraSubalgebra (LinearMap.mul ℚ OpenUnitRatAlg) 0,
      A ⊔ frattiniSubalgebra (LinearMap.mul ℚ OpenUnitRatAlg) 0 = ⊤ ∧ A ≠ ⊤ := by
  refine ⟨⊥, ?_, ?_⟩
  · rw [openUnitRatAlg_frattiniSubalgebra_eq_top, bot_sup_eq]
  · intro h
    have hmem : OpenUnitRatAlg.ofSingle ⟨1 / 2, by norm_num, by norm_num⟩ 1 ∈
        (⊥ : DialgebraSubalgebra (LinearMap.mul ℚ OpenUnitRatAlg) 0) := by
      rw [h]
      exact DialgebraSubalgebra.mem_top _
    rw [DialgebraSubalgebra.mem_bot] at hmem
    exact OpenUnitRatAlg.nontrivial_elem hmem

/-- Counterexample to Proposition `Fpro1` (d) (L748–756) without finite-dimensionality:
for `I = ⊤`, `I ≤ F(P)` holds yet `I ⊔ ⊥ = ⊤` with `⊥ < ⊤`. -/
theorem counterexample_Fpro1_d :
    ∃ I : DialgebraIdeal (LinearMap.mul ℚ OpenUnitRatAlg) 0,
      ¬ (¬ I.toSubalgebra ≤ frattiniSubalgebra (LinearMap.mul ℚ OpenUnitRatAlg) 0 ↔
        ∃ B : DialgebraSubalgebra (LinearMap.mul ℚ OpenUnitRatAlg) 0,
          B < ⊤ ∧ I.toSubalgebra ⊔ B = ⊤) := by
  refine ⟨⊤, fun hiff ↦ ?_⟩
  have hrhs : ∃ B : DialgebraSubalgebra (LinearMap.mul ℚ OpenUnitRatAlg) 0,
      B < ⊤ ∧ (⊤ : DialgebraIdeal (LinearMap.mul ℚ OpenUnitRatAlg) 0).toSubalgebra ⊔ B = ⊤ := by
    refine ⟨⊥, lt_of_le_of_ne bot_le ?_, ?_⟩
    · intro h
      have hmem : OpenUnitRatAlg.ofSingle ⟨1 / 2, by norm_num, by norm_num⟩ 1 ∈
          (⊥ : DialgebraSubalgebra (LinearMap.mul ℚ OpenUnitRatAlg) 0) := by
        rw [h]
        exact DialgebraSubalgebra.mem_top _
      rw [DialgebraSubalgebra.mem_bot] at hmem
      exact OpenUnitRatAlg.nontrivial_elem hmem
    · ext x
      simp only [DialgebraSubalgebra.mem_top, iff_true]
      exact (le_sup_left :
        (⊤ : DialgebraIdeal (LinearMap.mul ℚ OpenUnitRatAlg) 0).toSubalgebra ≤ _)
        (DialgebraIdeal.mem_toSubalgebra.mpr (DialgebraIdeal.mem_top x))
  have hlhs := hiff.mpr hrhs
  rw [openUnitRatAlg_frattiniSubalgebra_eq_top] at hlhs
  exact hlhs le_top

end OpenUnitRatCounterexample

/-! ### 3. Counterexample to Lemma `Frattiniideallem1` in Infinite Dimension -/

section FrattiniIdealLem1Counterexample

/-- Semidirect dialgebra `End_ℚ(OpenUnitRatAlg) × OpenUnitRatAlg`. -/
abbrev EndSemidirect := Module.End ℚ OpenUnitRatAlg × OpenUnitRatAlg

/-- Bilinear product `(f, x) · (g, y) = (f ∘ g, f(y) + x * y)` on `EndSemidirect`. -/
noncomputable def endSemidirectMul : EndSemidirect →ₗ[ℚ] EndSemidirect →ₗ[ℚ] EndSemidirect :=
  LinearMap.mk₂ ℚ
    (fun a b ↦ (a.1 ∘ₗ b.1, a.1 b.2 + a.2 * b.2))
    (fun _ _ _ ↦ by
      apply Prod.ext
      · ext x
        simp
      · simp [add_mul]
        abel)
    (fun _ _ _ ↦ by
      apply Prod.ext
      · ext x
        simp
      · simp [smul_mul_assoc, smul_add])
    (fun _ _ _ ↦ by
      apply Prod.ext
      · ext x
        simp
      · simp [mul_add]
        abel)
    (fun _ _ _ ↦ by
      apply Prod.ext
      · ext x
        simp
      · simp [mul_smul_comm, smul_add])

/-- Evaluation of `endSemidirectMul`. -/
@[simp]
theorem endSemidirectMul_apply (a b : EndSemidirect) :
    endSemidirectMul a b = (a.1 ∘ₗ b.1, a.1 b.2 + a.2 * b.2) := by
  simp [endSemidirectMul]

/-- Counterexample to Lemma `Frattiniideallem1` (L930–932) without finite-dimensionality:
with `I = {0} × OpenUnitRatAlg` and `C = I`, `I ≤ F(C)` (in fact `F(C) = C`), yet `I ≰ F(P)`
because `S = End_ℚ(OpenUnitRatAlg) × {0}` is a maximal subalgebra of `EndSemidirect`. -/
theorem counterexample_Frattiniideallem1 :
    ∃ (C : DialgebraSubalgebra endSemidirectMul 0) (I : DialgebraIdeal endSemidirectMul 0),
      I.toSubalgebra ≤ C.mapSubtype (frattiniSubalgebra C.restrictMul C.restrictBr) ∧
      ¬ I.toSubalgebra ≤ frattiniSubalgebra endSemidirectMul 0 := by
  let I : DialgebraIdeal endSemidirectMul 0 :=
    { carrier := {a : EndSemidirect | a.1 = 0}
      zero_mem' := rfl
      add_mem' := fun ha hb ↦ by
        change _ + _ = 0
        rw [ha, hb, add_zero]
      smul_mem' := fun c _ ha ↦ by
        change c • _ = 0
        rw [ha, smul_zero]
      mul_mem_left' := fun p {_} ha ↦ by
        change (endSemidirectMul p _).1 = 0
        rw [endSemidirectMul_apply, ha]
        simp
      mul_mem_right' := fun {_} p ha ↦ by
        change (endSemidirectMul _ p).1 = 0
        rw [endSemidirectMul_apply, ha]
        simp
      br_mem_left' := fun _ {_} _ ↦ rfl
      br_mem_right' := fun {_} _ _ ↦ rfl }
  let C : DialgebraSubalgebra endSemidirectMul 0 := I.toSubalgebra
  let e : OpenUnitRatAlg ≃ₗ[ℚ] ↥C :=
    { toFun := fun x ↦ ⟨(0, x), DialgebraIdeal.mem_toSubalgebra.mpr rfl⟩
      map_add' := fun _ _ ↦ Subtype.ext (by simp)
      map_smul' := fun _ _ ↦ Subtype.ext (by simp)
      invFun := fun z ↦ z.1.2
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨⟨f, x⟩, hf⟩ ↦ by
        have hf0 : f = 0 := DialgebraIdeal.mem_toSubalgebra.mp hf
        subst hf0
        rfl }
  have he_mul : ∀ x y : OpenUnitRatAlg, C.restrictMul (e x) (e y) = e (x * y) := by
    intro x y
    apply Subtype.ext
    rw [DialgebraSubalgebra.coe_restrictMul]
    change endSemidirectMul (0, x) (0, y) = (0, x * y)
    simp
  have hC_no_max : ∀ M : DialgebraSubalgebra C.restrictMul C.restrictBr, ¬ IsCoatom M := by
    intro M hM
    let M' : DialgebraSubalgebra (LinearMap.mul ℚ OpenUnitRatAlg) 0 :=
      { toSubmodule := M.toSubmodule.comap e.toLinearMap
        mul_mem' := fun {x y} hx hy ↦ by
          change e (x * y) ∈ M
          rw [← he_mul x y]
          exact M.mul_mem hx hy
        br_mem' := fun _ _ ↦ M.zero_mem }
    apply openUnitRatAlg_no_maximal_subalgebra M'
    refine ⟨?_, fun T hT ↦ ?_⟩
    · intro htop
      apply hM.1
      ext z
      simp only [DialgebraSubalgebra.mem_top, iff_true]
      have hz : e.symm z ∈ M' := htop ▸ DialgebraSubalgebra.mem_top _
      have : e (e.symm z) ∈ M := hz
      simpa using this
    · let T' : DialgebraSubalgebra C.restrictMul C.restrictBr :=
        { toSubmodule := T.toSubmodule.map e.toLinearMap
          mul_mem' := by
            rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
            exact ⟨x * y, T.mul_mem hx hy, (he_mul x y).symm⟩
          br_mem' := fun {u v} _ _ ↦ by
            have h0 : C.restrictBr u v = 0 := by
              apply Subtype.ext
              rw [DialgebraSubalgebra.coe_restrictBr]
              rfl
            rw [h0]
            exact Submodule.zero_mem _ }
      have hMT' : M < T' := by
        refine lt_of_le_of_ne ?_ ?_
        · intro z hz
          refine ⟨e.symm z, hT.le ?_, e.apply_symm_apply z⟩
          change e (e.symm z) ∈ M
          simpa using hz
        · intro heq
          apply hT.ne
          ext x
          constructor
          · intro hx
            exact hT.le hx
          · intro hx
            have hex : e x ∈ T' := ⟨x, hx, rfl⟩
            rw [← heq] at hex
            exact hex
      have hT'_top : T' = ⊤ := hM.2 T' hMT'
      ext x
      simp only [DialgebraSubalgebra.mem_top, iff_true]
      have hx : e x ∈ T' := hT'_top ▸ DialgebraSubalgebra.mem_top _
      rcases hx with ⟨y, hy, hyeq⟩
      have hxy : y = x := e.injective hyeq
      rwa [← hxy]
  have hI_le_FC :
      I.toSubalgebra ≤ C.mapSubtype (frattiniSubalgebra C.restrictMul C.restrictBr) := by
    intro z hz
    rw [DialgebraSubalgebra.mem_toSubmodule, DialgebraSubalgebra.mem_mapSubtype]
    refine ⟨DialgebraSubalgebra.mem_toSubmodule.mp hz, ?_⟩
    rw [mem_frattiniSubalgebra]
    intro M hM
    exact False.elim (hC_no_max M hM)
  let S : DialgebraSubalgebra endSemidirectMul 0 :=
    { carrier := {a : EndSemidirect | a.2 = 0}
      zero_mem' := rfl
      add_mem' := fun ha hb ↦ by
        change _ + _ = 0
        rw [ha, hb, add_zero]
      smul_mem' := fun c _ ha ↦ by
        change c • _ = 0
        rw [ha, smul_zero]
      mul_mem' := fun {a b} ha hb ↦ by
        change (endSemidirectMul a b).2 = 0
        rw [endSemidirectMul_apply, ha, hb]
        simp
      br_mem' := fun _ _ ↦ rfl }
  have hS_coatom : IsCoatom S := by
    refine ⟨?_, fun T hT ↦ ?_⟩
    · intro htop
      have hmem : ((0, OpenUnitRatAlg.ofSingle ⟨1 / 2, by norm_num, by norm_num⟩ 1) :
          EndSemidirect) ∈ S := by
        rw [htop]
        exact DialgebraSubalgebra.mem_top _
      exact OpenUnitRatAlg.nontrivial_elem hmem
    · have hex : ∃ a ∈ T, a ∉ S := by
        by_contra hall
        push Not at hall
        exact hT.ne (le_antisymm hT.le hall)
      obtain ⟨⟨f, x⟩, hfxT, hfxS⟩ := hex
      have hx_ne : x ≠ 0 := hfxS
      have hf0 : ((f, 0) : EndSemidirect) ∈ T := hT.le rfl
      have h0x : ((0, x) : EndSemidirect) ∈ T := by
        have heq : ((0, x) : EndSemidirect) = (f, x) - (f, 0) := by simp
        rw [heq]
        exact T.sub_mem hfxT hf0
      have hqex : ∃ q : RatUnit, x.val q ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hx_ne (OpenUnitRatAlg.ext (Finsupp.ext hall))
      obtain ⟨q, hxq⟩ := hqex
      ext ⟨h, y⟩
      simp only [DialgebraSubalgebra.mem_top, iff_true]
      let g : Module.End ℚ OpenUnitRatAlg :=
        { toFun := fun z ↦ (z.val q / x.val q) • y
          map_add' := fun z₁ z₂ ↦ by
            simp only [OpenUnitRatAlg.add_val, Finsupp.add_apply, add_div, add_smul]
          map_smul' := fun c z ↦ by
            simp only [OpenUnitRatAlg.smul_val, Finsupp.smul_apply, smul_eq_mul,
              mul_div_assoc, mul_smul, RingHom.id_apply] }
      have hgx : g x = y := by
        change (x.val q / x.val q) • y = y
        rw [div_self hxq, one_smul]
      have hg0 : ((g, 0) : EndSemidirect) ∈ T := hT.le rfl
      have h0y : ((0, y) : EndSemidirect) ∈ T := by
        have hmul := T.mul_mem hg0 h0x
        have heq : endSemidirectMul (g, 0) (0, x) = (0, y) := by
          rw [endSemidirectMul_apply]
          apply Prod.ext
          · simp
          · simp [hgx]
        rwa [heq] at hmul
      have hh0 : ((h, 0) : EndSemidirect) ∈ T := hT.le rfl
      have heq : ((h, y) : EndSemidirect) = (h, 0) + (0, y) := by simp
      rw [heq]
      exact T.add_mem hh0 h0y
  refine ⟨C, I, hI_le_FC, fun hle ↦ ?_⟩
  have hmem : ((0, OpenUnitRatAlg.ofSingle ⟨1 / 2, by norm_num, by norm_num⟩ 1) :
      EndSemidirect) ∈ frattiniSubalgebra endSemidirectMul 0 :=
    hle (DialgebraIdeal.mem_toSubalgebra.mpr rfl)
  have hmemS : ((0, OpenUnitRatAlg.ofSingle ⟨1 / 2, by norm_num, by norm_num⟩ 1) :
      EndSemidirect) ∈ S := (mem_frattiniSubalgebra.mp hmem) S hS_coatom
  exact OpenUnitRatAlg.nontrivial_elem hmemS

end FrattiniIdealLem1Counterexample

end Papers.arxiv_2604_25586
