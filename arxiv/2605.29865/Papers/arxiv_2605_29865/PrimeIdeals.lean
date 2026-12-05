module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Calvin Tcheka, Guy R. Biyogmam, Bell Bogmis
   N. G, Batkam Mbatchou V. Jacky III, "Descending Chain Conditions on Leibniz Algebras",
   arXiv:2605.29865, https://arxiv.org/abs/2605.29865. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2605_29865/README.md.
-/

public import Papers.arxiv_2605_29865.SubidealsAndSocle
public import PaperLib.FieldTheory.RatFunc.Derivative
public import Mathlib.Algebra.Lie.Classical

/-!
# Prime Ideals, Prime Radicals, and Section 5 Counterexamples

Formalization of:
1. The semisimple Artinian Lie algebra `WittSl2RatFunc := sl₂(ℚ(X)) ⋊ ℚ ∂_X`, its classification
   of two-sided ideals and 2-step subideals, its socle `wittSl2Ideal ≠ ⊤`, and the refutation and
   standing non-vacuity of Proposition 5.5;
2. The non-split semisimple left Leibniz central extension `WittSl2CentralExt` showing that the
   splitting claimed in Remark 5.3(1) fails in general (`remark53_1_not_split_general`);
3. Remark 5.7(i)–(iv) (including `primeRadicalOver_eq_sInf_minimal`), Proposition 5.8 (including
   finiteness of minimal prime ideals over an ideal in a Noetherian left Leibniz algebra), and
   Proposition 5.9 directly on `primeRadicalOver` and `primeRadical`,

all under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2605_29865

open LeftLeibnizAlgebra LeftLeibnizIdeal

universe u v w

section Proposition55Counterexample

/-- The Lie algebra `sl₂(ℚ(X))` over the rational function field `ℚ(X)`. -/
noncomputable abbrev Sl2RatFunc := LieAlgebra.SpecialLinear.sl (Fin 2) (RatFunc ℚ)

private theorem sl2_ext {X Y : Sl2RatFunc} (h : ∀ i j, X.1 i j = Y.1 i j) : X = Y :=
  Subtype.ext (Matrix.ext h)

/-- Entrywise formal `X`-derivative on `sl₂(ℚ(X))`. -/
noncomputable def wittSl2Deriv : Sl2RatFunc →+ Sl2RatFunc where
  toFun X :=
    ⟨X.1.map RatFunc.deriv, by
      change Matrix.trace (X.1.map RatFunc.deriv) = 0
      rw [Matrix.trace_fin_two]
      simp only [Matrix.map_apply, ← RatFunc.deriv_add]
      have htr : X.1 0 0 + X.1 1 1 = 0 := by
        have h : Matrix.trace X.1 = 0 := X.2
        rw [Matrix.trace_fin_two] at h
        exact h
      rw [htr, RatFunc.deriv_zero]⟩
  map_zero' := sl2_ext fun i j => by
    change RatFunc.deriv (0 : RatFunc ℚ) = 0
    exact RatFunc.deriv_zero
  map_add' X Y := sl2_ext fun i j => RatFunc.deriv_add (X.1 i j) (Y.1 i j)

/-- `wittSl2Deriv` is a derivation of `sl₂(ℚ(X))`. -/
theorem wittSl2Deriv_lie (X Y : Sl2RatFunc) :
    wittSl2Deriv ⁅X, Y⁆ = ⁅wittSl2Deriv X, Y⁆ + ⁅X, wittSl2Deriv Y⁆ := by
  apply sl2_ext; intro i j
  change RatFunc.deriv (⁅X, Y⁆.1 i j) =
    (⁅wittSl2Deriv X, Y⁆).1 i j + (⁅X, wittSl2Deriv Y⁆).1 i j
  rw [LieAlgebra.SpecialLinear.sl_bracket, LieAlgebra.SpecialLinear.sl_bracket,
    LieAlgebra.SpecialLinear.sl_bracket]
  fin_cases i <;> fin_cases j <;>
    simp [wittSl2Deriv, Matrix.mul_apply, Fin.sum_univ_two,
      RatFunc.deriv_sub, RatFunc.deriv_add, RatFunc.deriv_mul] <;>
    ring

private theorem wittSl2Deriv_ratFunc_smul (f : RatFunc ℚ) (X : Sl2RatFunc) :
    wittSl2Deriv (f • X) = RatFunc.deriv f • X + f • wittSl2Deriv X :=
  sl2_ext fun i j => RatFunc.deriv_mul f (X.1 i j)

private theorem wittSl2Deriv_C_smul (c : ℚ) (X : Sl2RatFunc) :
    wittSl2Deriv (RatFunc.C c • X) = RatFunc.C c • wittSl2Deriv X := by
  rw [wittSl2Deriv_ratFunc_smul, RatFunc.deriv_C, zero_smul, zero_add]

/-- Semi-direct extension `sl₂(ℚ(X)) ⋊ ℚ ∂_X` over `ℚ`: an infinite-dimensional semisimple
Artinian and Noetherian Lie (hence left Leibniz) algebra whose simple ideal `sl₂(ℚ(X))` has
no ideal complement, refuting Proposition 5.5. -/
@[ext]
structure WittSl2RatFunc where
  /-- The `sl₂(ℚ(X))` component. -/
  sl : Sl2RatFunc
  /-- The derivation coefficient in `ℚ`. -/
  coeff : ℚ

noncomputable instance instAddCommGroupWittSl2RatFunc : AddCommGroup WittSl2RatFunc where
  zero := ⟨0, 0⟩
  add x y := ⟨x.sl + y.sl, x.coeff + y.coeff⟩
  neg x := ⟨-x.sl, -x.coeff⟩
  sub x y := ⟨x.sl - y.sl, x.coeff - y.coeff⟩
  nsmul n x := ⟨n • x.sl, n • x.coeff⟩
  zsmul n x := ⟨n • x.sl, n • x.coeff⟩
  add_assoc _ _ _ := WittSl2RatFunc.ext (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add _ := WittSl2RatFunc.ext (zero_add _) (zero_add _)
  add_zero _ := WittSl2RatFunc.ext (add_zero _) (add_zero _)
  nsmul_zero _ := WittSl2RatFunc.ext (zero_nsmul _) (zero_nsmul _)
  nsmul_succ n x := WittSl2RatFunc.ext (AddMonoid.nsmul_succ n x.sl)
    (AddMonoid.nsmul_succ n x.coeff)
  zsmul_zero' _ := WittSl2RatFunc.ext (zero_zsmul _) (zero_zsmul _)
  zsmul_succ' n x := WittSl2RatFunc.ext (SubNegMonoid.zsmul_succ' n x.sl)
    (SubNegMonoid.zsmul_succ' n x.coeff)
  zsmul_neg' n x := WittSl2RatFunc.ext (SubNegMonoid.zsmul_neg' n x.sl)
    (SubNegMonoid.zsmul_neg' n x.coeff)
  neg_add_cancel _ := WittSl2RatFunc.ext (neg_add_cancel _) (neg_add_cancel _)
  add_comm _ _ := WittSl2RatFunc.ext (add_comm _ _) (add_comm _ _)
  sub_eq_add_neg _ _ := WittSl2RatFunc.ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)

noncomputable instance instSMulRatWittSl2RatFunc : SMul ℚ WittSl2RatFunc :=
  ⟨fun c x => ⟨(RatFunc.C c) • x.sl, c * x.coeff⟩⟩

noncomputable instance instModuleRatWittSl2RatFunc : Module ℚ WittSl2RatFunc where
  one_smul x := WittSl2RatFunc.ext (by
    change (RatFunc.C (1 : ℚ)) • x.sl = x.sl
    rw [map_one, one_smul]) (one_mul x.coeff)
  mul_smul c d x := WittSl2RatFunc.ext (by
    change (RatFunc.C (c * d)) • x.sl = (RatFunc.C c) • ((RatFunc.C d) • x.sl)
    rw [map_mul, mul_smul]) (mul_assoc c d x.coeff)
  smul_zero c := WittSl2RatFunc.ext (by
    change (RatFunc.C c) • (0 : Sl2RatFunc) = 0
    rw [smul_zero]) (mul_zero c)
  smul_add c x y := WittSl2RatFunc.ext (by
    change (RatFunc.C c) • (x.sl + y.sl) = (RatFunc.C c) • x.sl + (RatFunc.C c) • y.sl
    rw [smul_add]) (mul_add c x.coeff y.coeff)
  add_smul c d x := WittSl2RatFunc.ext (by
    change (RatFunc.C (c + d)) • x.sl = (RatFunc.C c) • x.sl + (RatFunc.C d) • x.sl
    rw [map_add, add_smul]) (add_mul c d x.coeff)
  zero_smul x := WittSl2RatFunc.ext (by
    change (RatFunc.C (0 : ℚ)) • x.sl = 0
    rw [map_zero, zero_smul]) (zero_mul x.coeff)

noncomputable instance instBracketWittSl2RatFunc : Bracket WittSl2RatFunc WittSl2RatFunc :=
  ⟨fun x y =>
    ⟨⁅x.sl, y.sl⁆ + (RatFunc.C y.coeff) • wittSl2Deriv x.sl -
      (RatFunc.C x.coeff) • wittSl2Deriv y.sl, 0⟩⟩

@[simp] private theorem witt_zero_sl : (0 : WittSl2RatFunc).sl = 0 := rfl
@[simp] private theorem witt_zero_coeff : (0 : WittSl2RatFunc).coeff = 0 := rfl
@[simp] private theorem witt_add_sl (x y : WittSl2RatFunc) : (x + y).sl = x.sl + y.sl := rfl
@[simp] private theorem witt_add_coeff (x y : WittSl2RatFunc) :
    (x + y).coeff = x.coeff + y.coeff := rfl
@[simp] private theorem witt_neg_sl (x : WittSl2RatFunc) : (-x).sl = -x.sl := rfl
@[simp] private theorem witt_neg_coeff (x : WittSl2RatFunc) : (-x).coeff = -x.coeff := rfl
@[simp] private theorem witt_sub_sl (x y : WittSl2RatFunc) : (x - y).sl = x.sl - y.sl := rfl
@[simp] private theorem witt_sub_coeff (x y : WittSl2RatFunc) :
    (x - y).coeff = x.coeff - y.coeff := rfl
@[simp] private theorem witt_qsmul_sl (c : ℚ) (x : WittSl2RatFunc) :
    (c • x).sl = (RatFunc.C c) • x.sl := rfl
@[simp] private theorem witt_qsmul_coeff (c : ℚ) (x : WittSl2RatFunc) :
    (c • x).coeff = c * x.coeff := rfl
@[simp] private theorem witt_bracket_sl (x y : WittSl2RatFunc) :
    ⁅x, y⁆.sl = ⁅x.sl, y.sl⁆ + (RatFunc.C y.coeff) • wittSl2Deriv x.sl -
      (RatFunc.C x.coeff) • wittSl2Deriv y.sl := rfl
@[simp] private theorem witt_bracket_coeff (x y : WittSl2RatFunc) : ⁅x, y⁆.coeff = 0 := rfl

noncomputable instance instLieRingWittSl2RatFunc : LieRing WittSl2RatFunc where
  add_lie x y z := by
    apply WittSl2RatFunc.ext
    · simp only [witt_bracket_sl, witt_add_sl, witt_add_coeff, add_lie, map_add,
        smul_add, add_smul]
      abel
    · simp
  lie_add x y z := by
    apply WittSl2RatFunc.ext
    · simp only [witt_bracket_sl, witt_add_sl, witt_add_coeff, lie_add, map_add,
        add_smul, smul_add]
      abel
    · simp
  lie_self x := by apply WittSl2RatFunc.ext <;> simp
  leibniz_lie x y z := by
    apply WittSl2RatFunc.ext
    · simp only [witt_add_sl, witt_bracket_sl, witt_bracket_coeff, map_zero, zero_smul,
        add_zero, sub_zero, lie_add, lie_sub, add_lie, sub_lie, lie_smul, smul_lie,
        map_add, map_sub, wittSl2Deriv_lie, wittSl2Deriv_C_smul]
      rw [leibniz_lie x.sl y.sl z.sl, ← lie_skew (wittSl2Deriv x.sl) y.sl]
      simp only [smul_add, smul_sub, smul_neg, smul_smul]
      rw [mul_comm (RatFunc.C z.coeff) (RatFunc.C y.coeff),
        mul_comm (RatFunc.C z.coeff) (RatFunc.C x.coeff),
        mul_comm (RatFunc.C y.coeff) (RatFunc.C x.coeff)]
      abel
    · simp

noncomputable instance instLieAlgebraRatWittSl2RatFunc : LieAlgebra ℚ WittSl2RatFunc where
  lie_smul c x y := by
    apply WittSl2RatFunc.ext
    · simp only [witt_bracket_sl, witt_qsmul_sl, witt_qsmul_coeff, map_mul,
        lie_smul, wittSl2Deriv_C_smul, smul_add, smul_sub, smul_smul,
        mul_comm (RatFunc.C c) (RatFunc.C y.coeff), mul_comm (RatFunc.C c) (RatFunc.C x.coeff)]
    · simp

private noncomputable def sl2E : Sl2RatFunc :=
  ⟨!![0, 1; 0, 0], by change Matrix.trace !![(0 : RatFunc ℚ), 1; 0, 0] = 0; simp⟩

private noncomputable def sl2F : Sl2RatFunc :=
  ⟨!![0, 0; 1, 0], by change Matrix.trace !![(0 : RatFunc ℚ), 0; 1, 0] = 0; simp⟩

private noncomputable def sl2H : Sl2RatFunc :=
  ⟨!![1, 0; 0, -1], by change Matrix.trace !![(1 : RatFunc ℚ), 0; 0, -1] = 0; simp⟩

private theorem sl2E_ne_zero : sl2E ≠ 0 := by
  intro h
  have h01 := congrArg (fun X : Sl2RatFunc => X.1 0 1) h
  simp [sl2E] at h01

private theorem sl2_bracket_E_F : ⁅sl2E, sl2F⁆ = sl2H := by
  apply sl2_ext; intro i j
  rw [LieAlgebra.SpecialLinear.sl_bracket]
  fin_cases i <;> fin_cases j <;> simp [sl2E, sl2F, sl2H]

private theorem sl2_bracket_H_E : ⁅sl2H, sl2E⁆ = (2 : RatFunc ℚ) • sl2E := by
  apply sl2_ext; intro i j
  rw [LieAlgebra.SpecialLinear.sl_bracket]
  fin_cases i <;> fin_cases j <;> simp [sl2E, sl2H]
  ring

private theorem sl2_bracket_H_F : ⁅sl2H, sl2F⁆ = (-2 : RatFunc ℚ) • sl2F := by
  apply sl2_ext; intro i j
  rw [LieAlgebra.SpecialLinear.sl_bracket]
  fin_cases i <;> fin_cases j <;> simp [sl2F, sl2H]
  ring

private theorem sl2_decomp (X : Sl2RatFunc) :
    X = X.1 0 1 • sl2E + X.1 1 0 • sl2F + X.1 0 0 • sl2H := by
  have htr : X.1 1 1 = -X.1 0 0 := by
    have h : Matrix.trace X.1 = 0 := X.2
    rw [Matrix.trace_fin_two] at h
    exact eq_neg_of_add_eq_zero_right h
  apply sl2_ext; intro i j
  fin_cases i <;> fin_cases j <;> simp [sl2E, sl2F, sl2H, htr]

private theorem sl2_double_E (X : Sl2RatFunc) :
    ⁅sl2E, ⁅sl2E, X⁆⁆ = (-2 * X.1 1 0) • sl2E := by
  apply sl2_ext; intro i j
  rw [LieAlgebra.SpecialLinear.sl_bracket, LieAlgebra.SpecialLinear.sl_bracket]
  fin_cases i <;> fin_cases j <;>
    simp [sl2E, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  ring

private theorem sl2_double_F (X : Sl2RatFunc) :
    ⁅sl2F, ⁅sl2F, X⁆⁆ = (-2 * X.1 0 1) • sl2F := by
  apply sl2_ext; intro i j
  rw [LieAlgebra.SpecialLinear.sl_bracket, LieAlgebra.SpecialLinear.sl_bracket]
  fin_cases i <;> fin_cases j <;>
    simp [sl2F, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  ring

private theorem sl2_bracket_H_diag (X : Sl2RatFunc) (h01 : X.1 0 1 = 0) (h10 : X.1 1 0 = 0) :
    ⁅X, sl2E⁆ = (2 * X.1 0 0) • sl2E := by
  have htr : X.1 1 1 = -X.1 0 0 := by
    have h : Matrix.trace X.1 = 0 := X.2
    rw [Matrix.trace_fin_two] at h
    exact eq_neg_of_add_eq_zero_right h
  apply sl2_ext; intro i j
  rw [LieAlgebra.SpecialLinear.sl_bracket]
  fin_cases i <;> fin_cases j <;>
    simp [sl2E, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, h01, h10, htr];
    ring

private theorem wittSl2Deriv_sl2E : wittSl2Deriv sl2E = 0 := by
  apply sl2_ext; intro i j
  fin_cases i <;> fin_cases j <;> simp [wittSl2Deriv, sl2E]

private theorem sl2_mem_sl2E_of_smul_mem
    {J : Set Sl2RatFunc} (hJ_lie : ∀ (Y : Sl2RatFunc) {X : Sl2RatFunc}, X ∈ J → ⁅Y, X⁆ ∈ J)
    {f : RatFunc ℚ} (hf : f ≠ 0) (hmem : f • sl2E ∈ J) : sl2E ∈ J := by
  have h1 := hJ_lie (((2 : RatFunc ℚ)⁻¹ * f⁻¹) • sl2H) hmem
  rw [smul_lie, lie_smul, sl2_bracket_H_E, smul_smul, smul_smul] at h1
  have hc : (2 : RatFunc ℚ)⁻¹ * f⁻¹ * f * 2 = 1 := by
    have htwo : (2 : RatFunc ℚ) ≠ 0 := two_ne_zero
    field_simp
  rwa [hc, one_smul] at h1

private theorem sl2_ratIdeal_eq_top_of_mem_sl2E
    (J : Set Sl2RatFunc) (hJ_add : ∀ {X Y}, X ∈ J → Y ∈ J → X + Y ∈ J)
    (hJ_qsmul : ∀ (c : ℚ) {X}, X ∈ J → (RatFunc.C c) • X ∈ J)
    (hJ_lie : ∀ (Y : Sl2RatFunc) {X : Sl2RatFunc}, X ∈ J → ⁅Y, X⁆ ∈ J)
    (hE : sl2E ∈ J) : ∀ Z : Sl2RatFunc, Z ∈ J := by
  intro Z
  have hscaleE : ∀ f : RatFunc ℚ, f • sl2E ∈ J := by
    intro f
    have h1 := hJ_lie (((2 : RatFunc ℚ)⁻¹ * f) • sl2H) hE
    rw [smul_lie, sl2_bracket_H_E, smul_smul] at h1
    have h2 : ((2 : RatFunc ℚ)⁻¹ * f) * 2 = f := by
      have htwo : (2 : RatFunc ℚ) ≠ 0 := two_ne_zero
      field_simp
    rwa [h2] at h1
  have hscaleH : ∀ f : RatFunc ℚ, f • sl2H ∈ J := by
    intro f
    have h1 := hJ_lie sl2F (hscaleE (-f))
    rwa [lie_smul, ← lie_skew, sl2_bracket_E_F, neg_smul, smul_neg, neg_neg] at h1
  have hF_mem : sl2F ∈ J := by
    have hFH := hJ_lie sl2F (by simpa using hscaleH 1)
    rw [← lie_skew, sl2_bracket_H_F, neg_smul, neg_neg] at hFH
    have hhalf := hJ_qsmul (2⁻¹ : ℚ) hFH
    have htwoQ : (RatFunc.C (2⁻¹ : ℚ)) • ((2 : RatFunc ℚ) • sl2F) = sl2F :=
      sl2_ext fun i j => by
        change RatFunc.C (2⁻¹ : ℚ) * ((2 : RatFunc ℚ) * sl2F.1 i j) = sl2F.1 i j
        simp only [map_inv₀, map_ofNat]; ring
    rwa [htwoQ] at hhalf
  have hscaleF : ∀ f : RatFunc ℚ, f • sl2F ∈ J := by
    intro f
    have h1 := hJ_lie (((-2 : RatFunc ℚ)⁻¹ * f) • sl2H) hF_mem
    rw [smul_lie, sl2_bracket_H_F, smul_smul] at h1
    have h2 : ((-2 : RatFunc ℚ)⁻¹ * f) * (-2) = f := by
      have hntwo : (-2 : RatFunc ℚ) ≠ 0 := neg_ne_zero.mpr two_ne_zero
      field_simp
    rwa [h2] at h1
  rw [sl2_decomp Z]
  exact hJ_add (hJ_add (hscaleE _) (hscaleF _)) (hscaleH _)

private theorem sl2_ratIdeal_dichotomy
    (J : Set Sl2RatFunc) (hJ_add : ∀ {X Y}, X ∈ J → Y ∈ J → X + Y ∈ J)
    (hJ_qsmul : ∀ (c : ℚ) {X}, X ∈ J → (RatFunc.C c) • X ∈ J)
    (hJ_lie : ∀ (Y : Sl2RatFunc) {X : Sl2RatFunc}, X ∈ J → ⁅Y, X⁆ ∈ J) :
    (∀ X ∈ J, X = 0) ∨ (∀ Z : Sl2RatFunc, Z ∈ J) := by
  by_cases hall0 : ∀ X ∈ J, X = 0
  · exact Or.inl hall0
  · right
    push Not at hall0
    rcases hall0 with ⟨X, hXJ, hX0⟩
    have hex_E : sl2E ∈ J := by
      by_cases h10 : X.1 1 0 ≠ 0
      · have h1 := hJ_lie sl2E (hJ_lie sl2E hXJ)
        rw [sl2_double_E] at h1
        exact sl2_mem_sl2E_of_smul_mem hJ_lie
          (mul_ne_zero (neg_ne_zero.mpr two_ne_zero) h10) h1
      · push Not at h10
        by_cases h01 : X.1 0 1 ≠ 0
        · have h1 := hJ_lie sl2F (hJ_lie sl2F hXJ)
          rw [sl2_double_F] at h1
          have h2 := hJ_lie (((-2 * X.1 0 1)⁻¹ * (-2)⁻¹) • sl2H) h1
          rw [smul_lie, lie_smul, sl2_bracket_H_F, smul_smul, smul_smul] at h2
          have hc : (-2 * X.1 0 1)⁻¹ * (-2)⁻¹ * (-2 * X.1 0 1) * (-2) = 1 := by
            have hne : -2 * X.1 0 1 ≠ 0 := mul_ne_zero (neg_ne_zero.mpr two_ne_zero) h01
            have hntwo : (-2 : RatFunc ℚ) ≠ 0 := neg_ne_zero.mpr two_ne_zero
            field_simp
          rw [hc, one_smul] at h2
          have hH : sl2H ∈ J := by
            have h3 := hJ_lie sl2E h2; rwa [sl2_bracket_E_F] at h3
          have h4 := hJ_lie sl2E hH
          rw [← lie_skew, sl2_bracket_H_E] at h4
          have hhalf := hJ_qsmul (-2⁻¹ : ℚ) h4
          have heq : (RatFunc.C (-2⁻¹ : ℚ)) • (-((2 : RatFunc ℚ) • sl2E)) = sl2E :=
            sl2_ext fun i j => by
              change RatFunc.C (-2⁻¹ : ℚ) * (-((2 : RatFunc ℚ) * sl2E.1 i j)) = sl2E.1 i j
              simp only [map_neg, map_inv₀, map_ofNat]; ring
          rwa [heq] at hhalf
        · push Not at h01
          have h00 : X.1 0 0 ≠ 0 := fun h00 =>
            hX0 (by rw [sl2_decomp X, h01, h10, h00]; simp)
          have h1 := hJ_lie sl2E hXJ
          rw [← lie_skew, sl2_bracket_H_diag X h01 h10, ← neg_smul] at h1
          exact sl2_mem_sl2E_of_smul_mem hJ_lie
            (neg_ne_zero.mpr (mul_ne_zero two_ne_zero h00)) h1
    exact sl2_ratIdeal_eq_top_of_mem_sl2E J hJ_add hJ_qsmul hJ_lie hex_E

/-- The canonical ideal `sl₂(ℚ(X)) × {0}` inside `WittSl2RatFunc`. -/
noncomputable def wittSl2Ideal : LeftLeibnizIdeal ℚ WittSl2RatFunc where
  toSubmodule :=
    { carrier := {x : WittSl2RatFunc | x.coeff = 0}
      zero_mem' := rfl
      add_mem' := fun ha hb => by change _ + _ = (0 : ℚ); rw [ha, hb, add_zero]
      smul_mem' := fun c _ ha => by change c * _ = (0 : ℚ); rw [ha, mul_zero] }
  lie_mem_left' _ := rfl
  lie_mem_right' _ := rfl

/-- **Ideal classification for `WittSl2RatFunc`**: Its only two-sided ideals are `⊥`,
`wittSl2Ideal`, and `⊤`. -/
theorem wittSl2RatFunc_ideal_classification (I : LeftLeibnizIdeal ℚ WittSl2RatFunc) :
    I = ⊥ ∨ I = wittSl2Ideal ∨ I = ⊤ := by
  let J : Set Sl2RatFunc := {X : Sl2RatFunc | (⟨X, 0⟩ : WittSl2RatFunc) ∈ I}
  have hJ_add : ∀ {X Y}, X ∈ J → Y ∈ J → X + Y ∈ J := by
    intro X Y ha hb
    have h := add_mem ha hb
    have heq : (⟨X, 0⟩ : WittSl2RatFunc) + ⟨Y, 0⟩ = ⟨X + Y, 0⟩ := by
      apply WittSl2RatFunc.ext <;> simp
    rwa [heq] at h
  have hJ_qsmul : ∀ (c : ℚ) {X}, X ∈ J → (RatFunc.C c) • X ∈ J := by
    intro c X ha
    have hs := SMulMemClass.smul_mem c ha
    have heq : c • (⟨X, 0⟩ : WittSl2RatFunc) = ⟨(RatFunc.C c) • X, 0⟩ := by
      apply WittSl2RatFunc.ext <;> simp
    rwa [heq] at hs
  have hJ_lie : ∀ (Y : Sl2RatFunc) {X : Sl2RatFunc}, X ∈ J → ⁅Y, X⁆ ∈ J := by
    intro Y X hX
    have hbr := I.lie_mem_right (x := (⟨Y, 0⟩ : WittSl2RatFunc)) hX
    have heq : ⁅(⟨Y, 0⟩ : WittSl2RatFunc), (⟨X, 0⟩ : WittSl2RatFunc)⁆ = ⟨⁅Y, X⁆, 0⟩ := by
      apply WittSl2RatFunc.ext <;> simp
    rwa [heq] at hbr
  rcases sl2_ratIdeal_dichotomy J hJ_add hJ_qsmul hJ_lie with hJ_bot | hJ_top
  · left; rw [eq_bot_iff]; intro x hx; rw [LeftLeibnizIdeal.mem_bot]
    by_cases hc : x.coeff = 0
    · have hxeq : (⟨x.sl, 0⟩ : WittSl2RatFunc) = x := by apply WittSl2RatFunc.ext <;> simp [hc]
      have hxJ : x.sl ∈ J := by change (⟨x.sl, 0⟩ : WittSl2RatFunc) ∈ I; rwa [hxeq]
      have hx0 := hJ_bot x.sl hxJ
      apply WittSl2RatFunc.ext <;> simp [hx0, hc]
    · exfalso
      have hbr_eq : ∀ Y : Sl2RatFunc, ⁅x.sl, Y⁆ = (RatFunc.C x.coeff) • wittSl2Deriv Y := by
        intro Y
        have hbr := I.lie_mem_left (y := (⟨Y, 0⟩ : WittSl2RatFunc)) hx
        have heq : ⁅x, (⟨Y, 0⟩ : WittSl2RatFunc)⁆ =
            ⟨⁅x.sl, Y⁆ - (RatFunc.C x.coeff) • wittSl2Deriv Y, 0⟩ := by
          apply WittSl2RatFunc.ext <;> simp
        rw [heq] at hbr
        exact sub_eq_zero.mp (hJ_bot _ hbr)
      have hE0 : ⁅x.sl, sl2E⁆ = 0 := by rw [hbr_eq sl2E, wittSl2Deriv_sl2E, smul_zero]
      have hXE : ⁅x.sl, (RatFunc.X : RatFunc ℚ) • sl2E⁆ =
          (RatFunc.C x.coeff) • wittSl2Deriv ((RatFunc.X : RatFunc ℚ) • sl2E) := hbr_eq _
      rw [lie_smul, hE0, smul_zero, wittSl2Deriv_ratFunc_smul, RatFunc.deriv_X, one_smul,
        wittSl2Deriv_sl2E, smul_zero, add_zero] at hXE
      exact sl2E_ne_zero
        ((smul_eq_zero.mp hXE.symm).resolve_left ((map_ne_zero RatFunc.C).mpr hc))
  · right
    have hsl2_le : wittSl2Ideal ≤ I := by
      intro x hx
      have hxc : x.coeff = 0 := hx
      have hxJ : x.sl ∈ J := hJ_top x.sl
      have hxeq : (⟨x.sl, 0⟩ : WittSl2RatFunc) = x := by apply WittSl2RatFunc.ext <;> simp [hxc]
      rwa [← hxeq]
    by_cases hall0 : ∀ x ∈ I, x.coeff = 0
    · left; exact le_antisymm (fun x hx => hall0 x hx) hsl2_le
    · right
      push Not at hall0
      rcases hall0 with ⟨x, hxI, hxc⟩
      have hx0 : (⟨x.sl, 0⟩ : WittSl2RatFunc) ∈ I := hsl2_le rfl
      have hunit : (⟨0, 1⟩ : WittSl2RatFunc) ∈ I := by
        have hsmul := SMulMemClass.smul_mem x.coeff⁻¹ (sub_mem hxI hx0)
        have heq : x.coeff⁻¹ • (x - ⟨x.sl, 0⟩) = ⟨0, 1⟩ := by
          apply WittSl2RatFunc.ext <;> simp [inv_mul_cancel₀ hxc]
        rwa [heq] at hsmul
      rw [eq_top_iff]; intro y _
      have hy_decomp : y = ⟨y.sl, 0⟩ + y.coeff • ⟨0, 1⟩ := by
        apply WittSl2RatFunc.ext <;> simp
      rw [hy_decomp]
      exact add_mem (hsl2_le rfl) (SMulMemClass.smul_mem y.coeff hunit)

private theorem wittSl2Ideal_not_isSolvable : ¬ IsSolvable ℚ wittSl2Ideal := by
  let e : wittSl2Ideal := ⟨⟨sl2E, 0⟩, rfl⟩
  let f : wittSl2Ideal := ⟨⟨sl2F, 0⟩, rfl⟩
  let h : wittSl2Ideal := ⟨⟨sl2H, 0⟩, rfl⟩
  have hefh : ∀ k : ℕ,
      e ∈ LeftLeibnizAlgebra.derivedSeries ℚ wittSl2Ideal k ∧
      f ∈ LeftLeibnizAlgebra.derivedSeries ℚ wittSl2Ideal k ∧
      h ∈ LeftLeibnizAlgebra.derivedSeries ℚ wittSl2Ideal k := by
    intro k
    induction k with
    | zero => rw [LeftLeibnizAlgebra.derivedSeries_zero]; exact ⟨trivial, trivial, trivial⟩
    | succ k ih =>
      rcases ih with ⟨he, hf, hh⟩
      rw [LeftLeibnizAlgebra.derivedSeries_succ]
      set D := LeftLeibnizAlgebra.derivedSeries ℚ wittSl2Ideal k
      have hH_mem : h ∈ idealBracket D D := by
        have heq : ⁅e, f⁆ = h := by
          apply Subtype.ext; apply WittSl2RatFunc.ext
          · simp [e, f, h, sl2_bracket_E_F]
          · rfl
        rw [← heq]; exact lie_mem_idealBracket he hf
      have h2E : (2 : ℚ) • e ∈ idealBracket D D := by
        have heq : ⁅h, e⁆ = (2 : ℚ) • e := by
          apply Subtype.ext; apply WittSl2RatFunc.ext
          · change (⁅(⟨sl2H, 0⟩ : WittSl2RatFunc), (⟨sl2E, 0⟩ : WittSl2RatFunc)⁆).sl =
              (RatFunc.C (2 : ℚ)) • sl2E
            simp [sl2_bracket_H_E]
          · change (0 : ℚ) = (2 : ℚ) * 0; ring
        rw [← heq]; exact lie_mem_idealBracket hh he
      have hE_mem : e ∈ idealBracket D D := by
        have hsmul := SMulMemClass.smul_mem (2⁻¹ : ℚ) h2E
        rwa [smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul] at hsmul
      have hn2F : (-2 : ℚ) • f ∈ idealBracket D D := by
        have heq : ⁅h, f⁆ = (-2 : ℚ) • f := by
          apply Subtype.ext; apply WittSl2RatFunc.ext
          · change (⁅(⟨sl2H, 0⟩ : WittSl2RatFunc), (⟨sl2F, 0⟩ : WittSl2RatFunc)⁆).sl =
              (RatFunc.C (-2 : ℚ)) • sl2F
            simp [sl2_bracket_H_F]
          · change (0 : ℚ) = (-2 : ℚ) * 0; ring
        rw [← heq]; exact lie_mem_idealBracket hh hf
      have hF_mem : f ∈ idealBracket D D := by
        have hsmul := SMulMemClass.smul_mem ((-2 : ℚ)⁻¹) hn2F
        rwa [smul_smul, inv_mul_cancel₀ (neg_ne_zero.mpr two_ne_zero), one_smul] at hsmul
      exact ⟨hE_mem, hF_mem, hH_mem⟩
  intro hsol
  rcases LeftLeibnizAlgebra.isSolvable_def.mp hsol with ⟨k, hk⟩
  have hek := (hefh k).1
  rw [hk, LeftLeibnizIdeal.mem_bot] at hek
  exact sl2E_ne_zero (congrArg (fun x : wittSl2Ideal => x.1.sl) hek)

private theorem wittSl2RatFunc_finite_ideals :
    Finite (LeftLeibnizIdeal ℚ WittSl2RatFunc) := by
  classical
  have hsub : ∀ I : LeftLeibnizIdeal ℚ WittSl2RatFunc,
      I ∈ ({⊥, wittSl2Ideal, ⊤} : Finset (LeftLeibnizIdeal ℚ WittSl2RatFunc)) := by
    intro I; rcases wittSl2RatFunc_ideal_classification I with rfl | rfl | rfl <;> simp
  exact Finite.of_injective (fun I => (⟨I, hsub I⟩ : ({⊥, wittSl2Ideal, ⊤} :
    Finset (LeftLeibnizIdeal ℚ WittSl2RatFunc)))) (fun _ _ h => Subtype.mk.inj h)

/-- `WittSl2RatFunc` has only three two-sided ideals, hence is Artinian. -/
theorem wittSl2RatFunc_isArtinianLeibniz : IsArtinianLeibniz ℚ WittSl2RatFunc := by
  have : Finite (LeftLeibnizIdeal ℚ WittSl2RatFunc) := wittSl2RatFunc_finite_ideals
  rw [isArtinianLeibniz_def]
  infer_instance

/-- `WittSl2RatFunc` has only three two-sided ideals, hence is Noetherian. -/
theorem wittSl2RatFunc_isNoetherianLeibniz : IsNoetherianLeibniz ℚ WittSl2RatFunc := by
  have : Finite (LeftLeibnizIdeal ℚ WittSl2RatFunc) := wittSl2RatFunc_finite_ideals
  rw [isNoetherianLeibniz_def]
  infer_instance

/-- `WittSl2RatFunc` is a semisimple Lie (hence left Leibniz) algebra over `ℚ`. -/
theorem wittSl2RatFunc_isSemisimple : IsSemisimple ℚ WittSl2RatFunc := by
  have : Finite (LeftLeibnizIdeal ℚ WittSl2RatFunc) := wittSl2RatFunc_finite_ideals
  have hrad_sol : IsSolvable ℚ (solvableRadical ℚ WittSl2RatFunc) :=
    isSolvable_solvableRadical_of_wellFoundedGT
  have hker : leibnizKernelIdeal ℚ WittSl2RatFunc = ⊥ :=
    LeftLeibnizIdeal.toSubmodule_injective (leibnizKernel_eq_bot_of_lieAlgebra ℚ WittSl2RatFunc)
  rw [isSemisimple_def, hker]
  rcases wittSl2RatFunc_ideal_classification (solvableRadical ℚ WittSl2RatFunc) with
    hbot | hsl2 | htop
  · exact hbot
  · exfalso; apply wittSl2Ideal_not_isSolvable; rwa [hsl2] at hrad_sol
  · exfalso
    apply wittSl2Ideal_not_isSolvable
    rw [htop] at hrad_sol
    let φ : LeibnizHom ℚ (⊤ : LeftLeibnizIdeal ℚ WittSl2RatFunc) WittSl2RatFunc :=
      { toFun := fun x => x.1, map_add' := fun _ _ => rfl,
        map_smul' := fun _ _ => rfl, map_lie' := fun _ _ => rfl }
    have hφ : Function.Surjective φ := fun x => ⟨⟨x, trivial⟩, rfl⟩
    exact isSolvable_of_subalgebra wittSl2Ideal.toLeftLeibnizSubalgebra
      (isSolvable_of_surjective hφ hrad_sol)

/-- The simple ideal `wittSl2Ideal` has no complementary ideal in `WittSl2RatFunc`. -/
theorem wittSl2RatFunc_not_exists_compl_wittSl2Ideal :
    ¬ ∃ J : LeftLeibnizIdeal ℚ WittSl2RatFunc, IsCompl wittSl2Ideal J := by
  rintro ⟨J, hcompl⟩
  have h1_not : (⟨0, 1⟩ : WittSl2RatFunc) ∉ wittSl2Ideal := one_ne_zero
  have hE_mem : (⟨sl2E, 0⟩ : WittSl2RatFunc) ∈ wittSl2Ideal := rfl
  have hE_ne : (⟨sl2E, 0⟩ : WittSl2RatFunc) ≠ 0 := fun h =>
    sl2E_ne_zero (congrArg WittSl2RatFunc.sl h)
  rcases wittSl2RatFunc_ideal_classification J with rfl | rfl | rfl
  · have htop := hcompl.sup_eq_top; rw [sup_bot_eq] at htop; exact h1_not (htop ▸ trivial)
  · have hbot := hcompl.inf_eq_bot; rw [inf_idem] at hbot
    exact hE_ne ((LeftLeibnizIdeal.mem_bot).mp (hbot ▸ hE_mem))
  · have hbot := hcompl.inf_eq_bot; rw [inf_top_eq] at hbot
    exact hE_ne ((LeftLeibnizIdeal.mem_bot).mp (hbot ▸ hE_mem))

/-- The ideal `wittSl2Ideal` is a simple `ℚ`-Lie (hence left Leibniz) algebra. -/
theorem isSimple_wittSl2Ideal : IsSimple ℚ wittSl2Ideal := by
  rw [isSimple_def]
  refine ⟨⟨⟨⟨⟨sl2E, 0⟩, rfl⟩, 0, fun h =>
    sl2E_ne_zero (congrArg (fun x : wittSl2Ideal => x.1.sl) h)⟩⟩, fun I => ?_⟩
  let J : Set Sl2RatFunc := {X : Sl2RatFunc | (⟨⟨X, 0⟩, rfl⟩ : wittSl2Ideal) ∈ I}
  have hJ_add : ∀ {X Y}, X ∈ J → Y ∈ J → X + Y ∈ J := by
    intro X Y ha hb
    have h := add_mem ha hb
    have heq : (⟨⟨X, 0⟩, rfl⟩ : wittSl2Ideal) + ⟨⟨Y, 0⟩, rfl⟩ = ⟨⟨X + Y, 0⟩, rfl⟩ :=
      Subtype.ext (WittSl2RatFunc.ext rfl (by simp))
    rwa [heq] at h
  have hJ_qsmul : ∀ (c : ℚ) {X}, X ∈ J → (RatFunc.C c) • X ∈ J := by
    intro c X ha
    have hs := SMulMemClass.smul_mem c ha
    have heq : c • (⟨⟨X, 0⟩, rfl⟩ : wittSl2Ideal) = ⟨⟨(RatFunc.C c) • X, 0⟩, rfl⟩ :=
      Subtype.ext (WittSl2RatFunc.ext rfl (by simp))
    rwa [heq] at hs
  have hJ_lie : ∀ (Y : Sl2RatFunc) {X : Sl2RatFunc}, X ∈ J → ⁅Y, X⁆ ∈ J := by
    intro Y X hX
    have hbr := I.lie_mem_right (x := (⟨⟨Y, 0⟩, rfl⟩ : wittSl2Ideal)) hX
    have heq : ⁅(⟨⟨Y, 0⟩, rfl⟩ : wittSl2Ideal), (⟨⟨X, 0⟩, rfl⟩ : wittSl2Ideal)⁆ =
        ⟨⟨⁅Y, X⁆, 0⟩, rfl⟩ := by
      apply Subtype.ext; apply WittSl2RatFunc.ext
      · simp
      · rfl
    rwa [heq] at hbr
  rcases sl2_ratIdeal_dichotomy J hJ_add hJ_qsmul hJ_lie with hJ_bot | hJ_top
  · left; rw [eq_bot_iff]; intro x hx; rw [LeftLeibnizIdeal.mem_bot]
    have hxeq : (⟨⟨x.1.sl, 0⟩, rfl⟩ : wittSl2Ideal) = x :=
      Subtype.ext (WittSl2RatFunc.ext rfl x.2.symm)
    have hxJ : x.1.sl ∈ J := by
      change (⟨⟨x.1.sl, 0⟩, rfl⟩ : wittSl2Ideal) ∈ I; rwa [hxeq]
    have hx0 := hJ_bot x.1.sl hxJ
    exact Subtype.ext (WittSl2RatFunc.ext hx0 x.2)
  · right; rw [eq_top_iff]; intro x _
    have hxeq : (⟨⟨x.1.sl, 0⟩, rfl⟩ : wittSl2Ideal) = x :=
      Subtype.ext (WittSl2RatFunc.ext rfl x.2.symm)
    rw [← hxeq]
    exact hJ_top x.1.sl

/-- **2-step subideal classification for `WittSl2RatFunc`**: Its only 2-step subideals are `⊥`,
`wittSl2Ideal.toLeftLeibnizSubalgebra`, and `⊤`. -/
theorem wittSl2RatFunc_twoStepSubideal_classification
    (H : LeftLeibnizSubalgebra ℚ WittSl2RatFunc) (hH : IsTwoStepSubideal ℚ WittSl2RatFunc H) :
    H = ⊥ ∨ H = wittSl2Ideal.toLeftLeibnizSubalgebra ∨ H = ⊤ := by
  rcases (isTwoStepSubideal_iff_exists_ideal ℚ WittSl2RatFunc H).mp hH with ⟨K, J, rfl⟩
  rcases wittSl2RatFunc_ideal_classification K with rfl | rfl | rfl
  · left; ext x; rw [LeftLeibnizSubalgebra.mem_map, LeftLeibnizSubalgebra.mem_bot]
    refine ⟨?_, fun hx => ⟨0, zero_mem _, by rw [hx, map_zero]⟩⟩
    rintro ⟨y, _, rfl⟩
    have hy0 : (y : WittSl2RatFunc) = 0 := (LeftLeibnizIdeal.mem_bot).mp y.2
    rw [incl_apply, hy0]
  · rcases (isSimple_def ℚ wittSl2Ideal).mp isSimple_wittSl2Ideal |>.2 J with rfl | rfl
    · left; ext x; rw [LeftLeibnizSubalgebra.mem_map, LeftLeibnizSubalgebra.mem_bot]
      refine ⟨?_, fun hx => ⟨0, zero_mem _, by rw [hx, map_zero]⟩⟩
      rintro ⟨y, hy, rfl⟩
      rw [mem_toLeftLeibnizSubalgebra, LeftLeibnizIdeal.mem_bot] at hy
      rw [hy, map_zero]
    · right; left; ext x; rw [LeftLeibnizSubalgebra.mem_map, mem_toLeftLeibnizSubalgebra]
      exact ⟨fun ⟨y, _, hyx⟩ => hyx ▸ y.2, fun hx => ⟨⟨x, hx⟩, trivial, rfl⟩⟩
  · have hsurj : Function.Surjective (⊤ : LeftLeibnizIdeal ℚ WittSl2RatFunc).incl := fun x =>
      ⟨⟨x, trivial⟩, rfl⟩
    let K' : LeftLeibnizIdeal ℚ WittSl2RatFunc :=
      J.map (⊤ : LeftLeibnizIdeal ℚ WittSl2RatFunc).incl
    have hsub : J.toLeftLeibnizSubalgebra.map (⊤ : LeftLeibnizIdeal ℚ WittSl2RatFunc).incl =
        K'.toLeftLeibnizSubalgebra := by
      apply LeftLeibnizSubalgebra.toSubmodule_injective
      rw [toLeftLeibnizSubalgebra_toSubmodule, map_toSubmodule_of_surjective hsurj]
      rfl
    rw [hsub]
    rcases wittSl2RatFunc_ideal_classification K' with hbot | hsl2 | htop
    · left; rw [hbot]; rfl
    · right; left; rw [hsl2]
    · right; right; rw [htop]; rfl

private theorem wittSl2RatFunc_finite_twoStepSubideals :
    Finite {H : LeftLeibnizSubalgebra ℚ WittSl2RatFunc //
      IsTwoStepSubideal ℚ WittSl2RatFunc H} := by
  classical
  let S : Finset (LeftLeibnizSubalgebra ℚ WittSl2RatFunc) :=
    {⊥, wittSl2Ideal.toLeftLeibnizSubalgebra, ⊤}
  have hsub : ∀ H : {H : LeftLeibnizSubalgebra ℚ WittSl2RatFunc //
      IsTwoStepSubideal ℚ WittSl2RatFunc H}, H.1 ∈ S := by
    intro ⟨H, hH⟩
    rcases wittSl2RatFunc_twoStepSubideal_classification H hH with rfl | rfl | rfl <;> simp [S]
  exact Finite.of_injective (fun H => (⟨H.1, hsub H⟩ : S))
    (fun _ _ h => Subtype.ext (Subtype.mk.inj h))

/-- `WittSl2RatFunc` satisfies ACC on 2-step subideals. -/
theorem wittSl2RatFunc_hasAccTwoStepSubideals : HasAccTwoStepSubideals ℚ WittSl2RatFunc := by
  have : Finite {H : LeftLeibnizSubalgebra ℚ WittSl2RatFunc //
      IsTwoStepSubideal ℚ WittSl2RatFunc H} := wittSl2RatFunc_finite_twoStepSubideals
  rw [hasAccTwoStepSubideals_def]
  infer_instance

/-- `WittSl2RatFunc` satisfies DCC on 2-step subideals. -/
theorem wittSl2RatFunc_hasDccTwoStepSubideals : HasDccTwoStepSubideals ℚ WittSl2RatFunc := by
  have : Finite {H : LeftLeibnizSubalgebra ℚ WittSl2RatFunc //
      IsTwoStepSubideal ℚ WittSl2RatFunc H} := wittSl2RatFunc_finite_twoStepSubideals
  rw [hasDccTwoStepSubideals_def]
  infer_instance

/-- `WittSl2RatFunc` is nontrivial. -/
theorem wittSl2RatFunc_nontrivial : Nontrivial WittSl2RatFunc :=
  ⟨⟨⟨sl2E, 0⟩, 0, fun h => sl2E_ne_zero (congrArg WittSl2RatFunc.sl h)⟩⟩

/-- `WittSl2RatFunc` is infinite-dimensional over `ℚ`. -/
theorem wittSl2RatFunc_not_finiteDimensional : ¬ FiniteDimensional ℚ WittSl2RatFunc := by
  intro hfin
  let v : ℕ → WittSl2RatFunc := fun n => ⟨((RatFunc.X : RatFunc ℚ) ^ n) • sl2E, 0⟩
  let ev01 : WittSl2RatFunc →+ RatFunc ℚ :=
    { toFun := fun x => x.sl.1 0 1
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hev_smul : ∀ (c : ℚ) (x : WittSl2RatFunc), ev01 (c • x) = RatFunc.C c * ev01 x :=
    fun _ _ => rfl
  let m := Module.finrank ℚ WittSl2RatFunc + 1
  have hli : LinearIndependent ℚ (fun i : Fin m => v i.1) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hev : ev01 (∑ i : Fin m, g i • v i.1) = 0 := by rw [hg, map_zero]
    rw [map_sum] at hev
    have hpoly_eq : (∑ i : Fin m, ev01 (g i • v i.1)) =
        algebraMap (Polynomial ℚ) (RatFunc ℚ)
          (∑ i : Fin m, Polynomial.C (g i) * Polynomial.X ^ i.1) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hevi : ev01 (v i.1) = (RatFunc.X : RatFunc ℚ) ^ i.1 := by
        change ((RatFunc.X : RatFunc ℚ) ^ i.1) * sl2E.1 0 1 = _
        have h1 : sl2E.1 0 1 = 1 := rfl
        rw [h1, mul_one]
      rw [hev_smul, hevi, map_mul, map_pow, RatFunc.algebraMap_C, RatFunc.algebraMap_X]
    rw [hpoly_eq] at hev
    have hpoly0 : ∑ i : Fin m, Polynomial.C (g i) * Polynomial.X ^ i.1 = 0 :=
      (RatFunc.algebraMap_injective ℚ).eq_iff.mp (hev.trans (map_zero _).symm)
    intro i
    have hcoeff := congrArg (Polynomial.lcoeff ℚ i.1) hpoly0
    rw [map_sum, map_zero] at hcoeff
    change (∑ j : Fin m, (Polynomial.C (g j) * Polynomial.X ^ j.1).coeff i.1) = 0 at hcoeff
    simpa [Polynomial.coeff_C_mul_X_pow, ← Fin.ext_iff] using hcoeff
  have hcard := hli.fintype_card_le_finrank
  simp only [Fintype.card_fin] at hcard
  omega

/-- The Leibniz kernel ideal of `WittSl2RatFunc` is trivial. -/
theorem leibnizKernelIdeal_wittSl2RatFunc : leibnizKernelIdeal ℚ WittSl2RatFunc = ⊥ :=
  LeftLeibnizIdeal.toSubmodule_injective (leibnizKernel_eq_bot_of_lieAlgebra ℚ WittSl2RatFunc)

private theorem leibnizKernelSocle_wittSl2RatFunc :
    leibnizKernelSocle ℚ WittSl2RatFunc = ⊥ :=
  le_antisymm
    ((leibnizKernelSocle_le_leibnizKernelIdeal ℚ WittSl2RatFunc).trans
      (le_of_eq leibnizKernelIdeal_wittSl2RatFunc))
    bot_le

private theorem isCompl_top_leibnizKernelIdeal_wittSl2RatFunc :
    IsCompl (⊤ : LeftLeibnizSubalgebra ℚ WittSl2RatFunc).toSubmodule
      (leibnizKernelIdeal ℚ WittSl2RatFunc).toSubmodule := by
  rw [LeftLeibnizSubalgebra.top_toSubmodule, leibnizKernelIdeal_wittSl2RatFunc, bot_toSubmodule]
  exact isCompl_top_bot

private theorem eq_top_of_isCompl_leibnizKernelIdeal_wittSl2RatFunc
    (A : LeftLeibnizSubalgebra ℚ WittSl2RatFunc)
    (hcompl : IsCompl A.toSubmodule (leibnizKernelIdeal ℚ WittSl2RatFunc).toSubmodule) :
    A = ⊤ := by
  apply LeftLeibnizSubalgebra.toSubmodule_injective
  have hsup := hcompl.sup_eq_top
  rw [leibnizKernelIdeal_wittSl2RatFunc, bot_toSubmodule, sup_bot_eq] at hsup
  rw [hsup, LeftLeibnizSubalgebra.top_toSubmodule]

/-- **Socle of `WittSl2RatFunc`** (Definition 5.4): for the unique Lie complement `⊤` of
`Leib(WittSl2RatFunc) = ⊥`, `leibnizSocle ℚ WittSl2RatFunc ⊤` equals
`wittSl2Ideal.toLeftLeibnizSubalgebra`, which is strictly smaller than `⊤`. -/
theorem leibnizSocle_wittSl2RatFunc :
    leibnizSocle ℚ WittSl2RatFunc ⊤ = wittSl2Ideal.toLeftLeibnizSubalgebra := by
  let T : LeftLeibnizSubalgebra ℚ WittSl2RatFunc := ⊤
  let wittTop : LeftLeibnizIdeal ℚ ↥T := wittSl2Ideal.comap T.incl
  have hsimple_wittTop : IsSimple ℚ wittTop := by
    let φ : LeibnizHom ℚ wittTop wittSl2Ideal :=
      { toFun := fun x => ⟨x.1.1, x.2⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        map_lie' := fun _ _ => rfl }
    let ψ : LeibnizHom ℚ wittSl2Ideal wittTop :=
      { toFun := fun x => ⟨⟨x.1, trivial⟩, x.2⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        map_lie' := fun _ _ => rfl }
    rw [isSimple_def]
    refine ⟨⟨⟨⟨⟨sl2E, 0⟩, trivial⟩, rfl⟩, 0, fun h =>
      sl2E_ne_zero (congrArg (fun x : wittTop => x.1.1.sl) h)⟩, fun J => ?_⟩
    rcases ((isSimple_def ℚ wittSl2Ideal).mp isSimple_wittSl2Ideal).2 (J.comap ψ) with
        hbot | htop
    · left
      rw [eq_bot_iff]
      intro x hx
      have hx' : φ x ∈ J.comap ψ := hx
      rw [hbot, LeftLeibnizIdeal.mem_bot] at hx'
      exact LeftLeibnizIdeal.mem_bot.mpr
        (Subtype.ext (Subtype.ext (congrArg (Subtype.val : ↥wittSl2Ideal → WittSl2RatFunc) hx')))
    · right
      rw [eq_top_iff]
      intro x _
      have hx' : φ x ∈ J.comap ψ := htop ▸ LeftLeibnizIdeal.mem_top (φ x)
      exact hx'
  have hsSup_eq : sSup {I : LeftLeibnizIdeal ℚ ↥T | IsSimple ℚ I} = wittTop := by
    refine le_antisymm (sSup_le fun I hI => ?_) (le_sSup hsimple_wittTop)
    have hsurj : Function.Surjective T.incl := fun x => ⟨⟨x, trivial⟩, rfl⟩
    let I' : LeftLeibnizIdeal ℚ WittSl2RatFunc := I.map T.incl
    rcases wittSl2RatFunc_ideal_classification I' with hbot | hsl2 | htop
    · exfalso
      have : Nontrivial ↥I := ((isSimple_def ℚ ↥I).mp hI).1
      rcases exists_ne (0 : ↥I) with ⟨x, hx0⟩
      have hx' : T.incl x.1 ∈ I' := mem_map T.incl x.2
      rw [hbot, LeftLeibnizIdeal.mem_bot] at hx'
      exact hx0 (Subtype.ext (Subtype.ext hx'))
    · intro x hx
      have hx' : T.incl x ∈ I' := mem_map T.incl hx
      rw [hsl2] at hx'
      exact hx'
    · exfalso
      let K : LeftLeibnizIdeal ℚ ↥I := wittTop.comap I.incl
      have hI_top : ∀ y : ↥T, y ∈ I := fun y => by
        have hy' : T.incl y ∈ I' := htop ▸ LeftLeibnizIdeal.mem_top (T.incl y)
        rcases (mem_map_of_surjective hsurj).mp hy' with ⟨z, hzI, hzy⟩
        have hzeq : z = y := Subtype.ext hzy
        exact hzeq ▸ hzI
      rcases ((isSimple_def ℚ ↥I).mp hI).2 K with hKbot | hKtop
      · have hmem : (⟨⟨⟨sl2E, 0⟩, trivial⟩, hI_top _⟩ : ↥I) ∈ K := rfl
        rw [hKbot, LeftLeibnizIdeal.mem_bot] at hmem
        exact sl2E_ne_zero (congrArg (fun x : ↥I => x.1.1.sl) hmem)
      · have hmem : (⟨⟨⟨0, 1⟩, trivial⟩, hI_top _⟩ : ↥I) ∈ K := hKtop ▸ trivial
        exact one_ne_zero hmem
  apply LeftLeibnizSubalgebra.toSubmodule_injective
  rw [leibnizSocle_toSubmodule, leibnizKernelSocle_wittSl2RatFunc, bot_toSubmodule, sup_bot_eq]
  change (lieComplSocle ℚ WittSl2RatFunc T).toSubmodule = wittSl2Ideal.toSubmodule
  rw [lieComplSocle_def, hsSup_eq]
  ext x
  change x ∈ wittTop.toLeftLeibnizSubalgebra.map T.incl ↔ x ∈ wittSl2Ideal
  rw [LeftLeibnizSubalgebra.mem_map]
  refine ⟨?_, fun hx => ⟨⟨x, trivial⟩, hx, rfl⟩⟩
  rintro ⟨y, hy, rfl⟩
  exact hy

/-- For every Lie complement `A` of `Leib(WittSl2RatFunc)`, the Definition 5.4 socle
`leibnizSocle ℚ WittSl2RatFunc A` is strictly smaller than `⊤`. -/
theorem leibnizSocle_wittSl2RatFunc_ne_top (A : LeftLeibnizSubalgebra ℚ WittSl2RatFunc)
    (hcompl : IsCompl A.toSubmodule (leibnizKernelIdeal ℚ WittSl2RatFunc).toSubmodule) :
    leibnizSocle ℚ WittSl2RatFunc A ≠ ⊤ := by
  rw [eq_top_of_isCompl_leibnizKernelIdeal_wittSl2RatFunc A hcompl, leibnizSocle_wittSl2RatFunc]
  intro h
  exact (one_ne_zero : (1 : ℚ) ≠ 0)
    (show (⟨0, 1⟩ : WittSl2RatFunc) ∈ wittSl2Ideal from
      show (⟨0, 1⟩ : WittSl2RatFunc) ∈ wittSl2Ideal.toLeftLeibnizSubalgebra from h ▸ trivial)

private theorem not_isSimple_top_wittSl2RatFunc :
    ¬ IsSimple ℚ (⊤ : LeftLeibnizIdeal ℚ WittSl2RatFunc) := by
  intro hsim
  let T := (⊤ : LeftLeibnizIdeal ℚ WittSl2RatFunc)
  let K : LeftLeibnizIdeal ℚ ↥T := wittSl2Ideal.comap T.incl
  rcases (isSimple_def ℚ ↥T).mp hsim |>.2 K with hbot | htop
  · have hmem : (⟨⟨sl2E, 0⟩, trivial⟩ : ↥T) ∈ K := rfl
    rw [hbot, LeftLeibnizIdeal.mem_bot] at hmem
    exact sl2E_ne_zero (congrArg (fun x : ↥T => x.1.sl) hmem)
  · have hmem : (⟨⟨0, 1⟩, trivial⟩ : ↥T) ∈ K := htop ▸ trivial
    exact one_ne_zero hmem

/-- **Standing-hypothesis non-vacuity for Proposition 5.5**: `WittSl2RatFunc` witnesses that all
standing hypotheses (infinite-dimensional, semisimple, Artinian, Noetherian, ACC and DCC on
2-step subideals, and admitting a Lie complement `L = A ⊕ Leib(L)`) are jointly satisfied. -/
theorem proposition55_standing_nonvacuity :
    ∃ (L : Type) (_ : LeftLeibnizRing L) (_ : LeftLeibnizAlgebra ℚ L),
      Nontrivial L ∧ ¬ FiniteDimensional ℚ L ∧ IsSemisimple ℚ L ∧
        IsArtinianLeibniz ℚ L ∧ IsNoetherianLeibniz ℚ L ∧
        HasDccTwoStepSubideals ℚ L ∧ HasAccTwoStepSubideals ℚ L ∧
        (∃ A : LeftLeibnizSubalgebra ℚ L,
          IsCompl A.toSubmodule (leibnizKernelIdeal ℚ L).toSubmodule) :=
  ⟨WittSl2RatFunc, inferInstance, inferInstance, wittSl2RatFunc_nontrivial,
    wittSl2RatFunc_not_finiteDimensional, wittSl2RatFunc_isSemisimple,
    wittSl2RatFunc_isArtinianLeibniz, wittSl2RatFunc_isNoetherianLeibniz,
    wittSl2RatFunc_hasDccTwoStepSubideals, wittSl2RatFunc_hasAccTwoStepSubideals,
    ⟨⊤, isCompl_top_leibnizKernelIdeal_wittSl2RatFunc⟩⟩

/-- **Refutation of Proposition 5.5**: `WittSl2RatFunc` is an infinite-dimensional semisimple
Artinian left Leibniz algebra over `ℚ` satisfying DCC on 2-step subideals and admitting a Lie
complement `A` of `Leib(L)`, yet for every Lie complement `A` its Definition 5.4 socle
`leibnizSocle ℚ L A` is not `⊤` and `L` is not a finite supremum of simple ideals plus
`Leib(L)`. -/
theorem proposition55_refuted :
    ∃ (L : Type) (_ : LeftLeibnizRing L) (_ : LeftLeibnizAlgebra ℚ L),
      Nontrivial L ∧ ¬ FiniteDimensional ℚ L ∧ IsSemisimple ℚ L ∧
        IsArtinianLeibniz ℚ L ∧ HasDccTwoStepSubideals ℚ L ∧
        (∃ A : LeftLeibnizSubalgebra ℚ L,
          IsCompl A.toSubmodule (leibnizKernelIdeal ℚ L).toSubmodule) ∧
        (∀ A : LeftLeibnizSubalgebra ℚ L,
          IsCompl A.toSubmodule (leibnizKernelIdeal ℚ L).toSubmodule →
          leibnizSocle ℚ L A ≠ ⊤) ∧
        ¬ ∃ (n : ℕ) (S : Fin n → LeftLeibnizIdeal ℚ L),
          (∀ i, IsSimple ℚ (S i)) ∧
          (⨆ i, S i) ⊔ leibnizKernelIdeal ℚ L = ⊤ := by
  refine ⟨WittSl2RatFunc, inferInstance, inferInstance, wittSl2RatFunc_nontrivial,
    wittSl2RatFunc_not_finiteDimensional, wittSl2RatFunc_isSemisimple,
    wittSl2RatFunc_isArtinianLeibniz, wittSl2RatFunc_hasDccTwoStepSubideals,
    ⟨⊤, isCompl_top_leibnizKernelIdeal_wittSl2RatFunc⟩,
    leibnizSocle_wittSl2RatFunc_ne_top, ?_⟩
  rintro ⟨n, S, hS, hsup⟩
  have hle : (⨆ i, S i) ⊔ leibnizKernelIdeal ℚ WittSl2RatFunc ≤ wittSl2Ideal := by
    rw [leibnizKernelIdeal_wittSl2RatFunc, sup_bot_eq]
    refine iSup_le fun i => ?_
    rcases wittSl2RatFunc_ideal_classification (S i) with hbot | hsl2 | htop
    · rw [hbot]; exact bot_le
    · rw [hsl2]
    · exfalso
      have hsim := hS i
      rw [htop] at hsim
      exact not_isSimple_top_wittSl2RatFunc hsim
  rw [hsup] at hle
  exact one_ne_zero (hle trivial : (⟨0, 1⟩ : WittSl2RatFunc) ∈ wittSl2Ideal)

end Proposition55Counterexample

section Remark53Counterexample

/-- Central Leibniz extension `WittSl2CentralExt = WittSl2RatFunc × ℚ` with bracket
`⁅(x, a), (y, b)⁆ = (⁅x, y⁆, x.coeff * y.coeff)`, providing a semisimple left Leibniz algebra
whose Leibniz kernel admits no subalgebra complement (refuting Remark 5.3(1) in general). -/
@[ext]
structure WittSl2CentralExt where
  /-- The Lie quotient component in `WittSl2RatFunc`. -/
  fst : WittSl2RatFunc
  /-- The central extension coordinate in `ℚ`. -/
  snd : ℚ

noncomputable instance instAddCommGroupWittSl2CentralExt : AddCommGroup WittSl2CentralExt where
  zero := ⟨0, 0⟩
  add x y := ⟨x.fst + y.fst, x.snd + y.snd⟩
  neg x := ⟨-x.fst, -x.snd⟩
  sub x y := ⟨x.fst - y.fst, x.snd - y.snd⟩
  nsmul n x := ⟨n • x.fst, n • x.snd⟩
  zsmul n x := ⟨n • x.fst, n • x.snd⟩
  add_assoc _ _ _ := WittSl2CentralExt.ext (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add _ := WittSl2CentralExt.ext (zero_add _) (zero_add _)
  add_zero _ := WittSl2CentralExt.ext (add_zero _) (add_zero _)
  nsmul_zero _ := WittSl2CentralExt.ext (zero_nsmul _) (zero_nsmul _)
  nsmul_succ n x := WittSl2CentralExt.ext (AddMonoid.nsmul_succ n x.fst)
    (AddMonoid.nsmul_succ n x.snd)
  zsmul_zero' _ := WittSl2CentralExt.ext (zero_zsmul _) (zero_zsmul _)
  zsmul_succ' n x := WittSl2CentralExt.ext (SubNegMonoid.zsmul_succ' n x.fst)
    (SubNegMonoid.zsmul_succ' n x.snd)
  zsmul_neg' n x := WittSl2CentralExt.ext (SubNegMonoid.zsmul_neg' n x.fst)
    (SubNegMonoid.zsmul_neg' n x.snd)
  neg_add_cancel _ := WittSl2CentralExt.ext (neg_add_cancel _) (neg_add_cancel _)
  add_comm _ _ := WittSl2CentralExt.ext (add_comm _ _) (add_comm _ _)
  sub_eq_add_neg _ _ := WittSl2CentralExt.ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)

noncomputable instance instSMulRatWittSl2CentralExt : SMul ℚ WittSl2CentralExt :=
  ⟨fun c x => ⟨c • x.fst, c * x.snd⟩⟩

noncomputable instance instModuleRatWittSl2CentralExt : Module ℚ WittSl2CentralExt where
  one_smul x := WittSl2CentralExt.ext
    (by change (1 : ℚ) • x.fst = x.fst; rw [one_smul]) (one_mul x.snd)
  mul_smul c d x := WittSl2CentralExt.ext
    (by change (c * d) • x.fst = c • d • x.fst; rw [mul_smul]) (mul_assoc c d x.snd)
  smul_zero c := WittSl2CentralExt.ext
    (by change c • (0 : WittSl2RatFunc) = 0; rw [smul_zero]) (mul_zero c)
  smul_add c x y := WittSl2CentralExt.ext
    (by change c • (x.fst + y.fst) = c • x.fst + c • y.fst; rw [smul_add])
    (mul_add c x.snd y.snd)
  add_smul c d x := WittSl2CentralExt.ext
    (by change (c + d) • x.fst = c • x.fst + d • x.fst; rw [add_smul]) (add_mul c d x.snd)
  zero_smul x := WittSl2CentralExt.ext
    (by change (0 : ℚ) • x.fst = 0; rw [zero_smul]) (zero_mul x.snd)

noncomputable instance instBracketWittSl2CentralExt :
    Bracket WittSl2CentralExt WittSl2CentralExt :=
  ⟨fun x y => ⟨⁅x.fst, y.fst⁆, x.fst.coeff * y.fst.coeff⟩⟩

@[simp] private theorem ext_zero_fst : (0 : WittSl2CentralExt).fst = 0 := rfl
@[simp] private theorem ext_zero_snd : (0 : WittSl2CentralExt).snd = 0 := rfl
@[simp] private theorem ext_add_fst (x y : WittSl2CentralExt) :
    (x + y).fst = x.fst + y.fst := rfl
@[simp] private theorem ext_add_snd (x y : WittSl2CentralExt) :
    (x + y).snd = x.snd + y.snd := rfl
@[simp] private theorem ext_qsmul_fst (c : ℚ) (x : WittSl2CentralExt) :
    (c • x).fst = c • x.fst := rfl
@[simp] private theorem ext_qsmul_snd (c : ℚ) (x : WittSl2CentralExt) :
    (c • x).snd = c * x.snd := rfl
@[simp] private theorem ext_bracket_fst (x y : WittSl2CentralExt) :
    ⁅x, y⁆.fst = ⁅x.fst, y.fst⁆ := rfl
@[simp] private theorem ext_bracket_snd (x y : WittSl2CentralExt) :
    ⁅x, y⁆.snd = x.fst.coeff * y.fst.coeff := rfl

noncomputable instance instLeftLeibnizRingWittSl2CentralExt :
    LeftLeibnizRing WittSl2CentralExt where
  add_lie x y z := by
    apply WittSl2CentralExt.ext
    · simp [add_lie]
    · simp [add_mul]
  lie_add x y z := by
    apply WittSl2CentralExt.ext
    · simp [lie_add]
    · simp [mul_add]
  leibniz_lie x y z := by
    apply WittSl2CentralExt.ext
    · simp only [ext_add_fst, ext_bracket_fst]
      exact leibniz_lie x.fst y.fst z.fst
    · simp

noncomputable instance instLeftLeibnizAlgebraWittSl2CentralExt :
    LeftLeibnizAlgebra ℚ WittSl2CentralExt where
  smul_lie c x y := by
    apply WittSl2CentralExt.ext
    · simp only [ext_qsmul_fst, ext_bracket_fst]
      exact smul_lie c x.fst y.fst
    · simp [mul_assoc]
  lie_smul c x y := by
    apply WittSl2CentralExt.ext
    · simp only [ext_qsmul_fst, ext_bracket_fst]
      exact lie_smul c x.fst y.fst
    · simp [mul_left_comm]

/-- Membership characterization for `leibnizKernelIdeal ℚ WittSl2CentralExt`: it equals
`{p | p.fst = 0}`. -/
theorem mem_leibnizKernelIdeal_wittSl2CentralExt (p : WittSl2CentralExt) :
    p ∈ leibnizKernelIdeal ℚ WittSl2CentralExt ↔ p.fst = 0 := by
  rw [mem_leibnizKernelIdeal]
  constructor
  · intro hp
    let K : Submodule ℚ WittSl2CentralExt :=
      { carrier := {q | q.fst = 0}
        zero_mem' := rfl
        add_mem' := fun ha hb => by change _ + _ = (0 : WittSl2RatFunc); rw [ha, hb, add_zero]
        smul_mem' := fun c _ ha => by
          change c • _ = (0 : WittSl2RatFunc); rw [ha, smul_zero] }
    have hle : leibnizKernel ℚ WittSl2CentralExt ≤ K := by
      rw [leibnizKernel_def, Submodule.span_le]
      rintro _ ⟨x, rfl⟩
      change ⁅x.fst, x.fst⁆ = 0
      exact lie_self x.fst
    exact hle hp
  · intro hp
    let x₀ : WittSl2CentralExt := ⟨⟨0, 1⟩, 0⟩
    have hx0 : ⁅x₀, x₀⁆ ∈ leibnizKernel ℚ WittSl2CentralExt := lie_self_mem_leibnizKernel x₀
    have h01 : (⟨0, 1⟩ : WittSl2CentralExt) ∈ leibnizKernel ℚ WittSl2CentralExt := by
      have heq : ⁅x₀, x₀⁆ = ⟨0, 1⟩ := by
        apply WittSl2CentralExt.ext <;> simp [x₀]
      rwa [heq] at hx0
    have hp_eq : p = p.snd • ⟨0, 1⟩ := by
      apply WittSl2CentralExt.ext <;> simp [hp]
    rw [hp_eq]
    exact Submodule.smul_mem _ p.snd h01

/-- `WittSl2CentralExt` is a semisimple left Leibniz algebra over `ℚ`. -/
theorem wittSl2CentralExt_isSemisimple : IsSemisimple ℚ WittSl2CentralExt := by
  let π : LeibnizHom ℚ WittSl2CentralExt WittSl2RatFunc :=
    { toFun := WittSl2CentralExt.fst
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      map_lie' := fun _ _ => rfl }
  have hπ : Function.Surjective π := fun x => ⟨⟨x, 0⟩, rfl⟩
  have hsol_le : ∀ I : LeftLeibnizIdeal ℚ WittSl2CentralExt,
      IsSolvable ℚ I → I ≤ leibnizKernelIdeal ℚ WittSl2CentralExt := by
    intro I hI
    let I' : LeftLeibnizIdeal ℚ WittSl2RatFunc := I.map π
    let φ : LeibnizHom ℚ ↥I ↥I' :=
      { toFun := fun x => ⟨π x.1, mem_map π x.2⟩
        map_add' := fun _ _ => Subtype.ext rfl
        map_smul' := fun _ _ => Subtype.ext rfl
        map_lie' := fun _ _ => Subtype.ext rfl }
    have hφ : Function.Surjective φ := by
      rintro ⟨_, hq⟩
      rcases (mem_map_of_surjective hπ).mp hq with ⟨x, hx, rfl⟩
      exact ⟨⟨x, hx⟩, rfl⟩
    have hI'_sol : IsSolvable ℚ I' := isSolvable_of_surjective hφ hI
    have hI'_bot : I' = ⊥ := by
      have hle := le_solvableRadical_of_isSolvable hI'_sol
      rwa [(isSemisimple_def ℚ WittSl2RatFunc).mp wittSl2RatFunc_isSemisimple,
        leibnizKernelIdeal_wittSl2RatFunc, le_bot_iff] at hle
    intro p hp
    have hp' : π p ∈ I' := mem_map π hp
    rw [hI'_bot, LeftLeibnizIdeal.mem_bot] at hp'
    exact (mem_leibnizKernelIdeal_wittSl2CentralExt p).mpr hp'
  rw [isSemisimple_def, solvableRadical_def]
  exact le_antisymm (sSup_le hsol_le)
    (by rw [← solvableRadical_def]; exact leibnizKernelIdeal_le_solvableRadical)

/-- **Non-splitting counterexample to Remark 5.3(1)**: `WittSl2CentralExt` is a semisimple
left Leibniz algebra over `ℚ` whose Leibniz kernel admits no subalgebra complement. -/
theorem remark53_1_not_split_general :
    IsSemisimple ℚ WittSl2CentralExt ∧
      ¬ ∃ A : LeftLeibnizSubalgebra ℚ WittSl2CentralExt,
        IsCompl A.toSubmodule (leibnizKernelIdeal ℚ WittSl2CentralExt).toSubmodule := by
  refine ⟨wittSl2CentralExt_isSemisimple, ?_⟩
  rintro ⟨A, hcompl⟩
  let u : WittSl2CentralExt := ⟨⟨0, 1⟩, 0⟩
  have hu : u ∈ A.toSubmodule ⊔ (leibnizKernelIdeal ℚ WittSl2CentralExt).toSubmodule := by
    rw [hcompl.sup_eq_top]; trivial
  rcases Submodule.mem_sup.mp hu with ⟨a, ha, k, hk, hak⟩
  have hk_fst : k.fst = 0 := (mem_leibnizKernelIdeal_wittSl2CentralExt k).mp hk
  have ha_fst : a.fst = ⟨0, 1⟩ := by
    have h1 : a.fst + k.fst = u.fst := congrArg WittSl2CentralExt.fst hak
    rw [hk_fst, add_zero] at h1
    exact h1
  have hbr_eq : ⁅a, a⁆ = (⟨0, 1⟩ : WittSl2CentralExt) := by
    apply WittSl2CentralExt.ext
    · simp [ha_fst]
    · simp [ha_fst]
  have hbr_inf : ⁅a, a⁆ ∈ A.toSubmodule ⊓ (leibnizKernelIdeal ℚ WittSl2CentralExt).toSubmodule :=
    ⟨A.lie_mem ha ha, lie_self_mem_leibnizKernel a⟩
  rw [hcompl.inf_eq_bot, Submodule.mem_bot, hbr_eq] at hbr_inf
  exact one_ne_zero (congrArg WittSl2CentralExt.snd hbr_inf)

end Remark53Counterexample

section Remark57

variable {R : Type u} {L : Type v} [CommRing R] [LeftLeibnizRing L] [LeftLeibnizAlgebra R L]

/-- **Remark 5.7(i)**: `primeRadicalOver R L H` equals the intersection of all minimal prime
ideals over `H`. -/
theorem primeRadicalOver_eq_sInf_minimal (H : LeftLeibnizIdeal R L) :
    primeRadicalOver R L H = sInf {P : LeftLeibnizIdeal R L | P.IsMinimalPrimeOver H} :=
  LeftLeibnizAlgebra.primeRadicalOver_eq_sInf_minimal H

private theorem primeRadicalOver_mono {H K : LeftLeibnizIdeal R L} (hHK : H ≤ K) :
    primeRadicalOver R L H ≤ primeRadicalOver R L K := by
  rw [primeRadicalOver_def R L H, primeRadicalOver_def R L K]
  exact le_sInf fun _ ⟨hKP, hP⟩ => sInf_le ⟨hHK.trans hKP, hP⟩

/-- **Remark 5.7(ii) (first part)**: `primeRadicalOver R L (H ⊓ K)` equals
`primeRadicalOver R L H ⊓ primeRadicalOver R L K`. -/
theorem primeRadicalOver_inf (H K : LeftLeibnizIdeal R L) :
    primeRadicalOver R L (H ⊓ K) = primeRadicalOver R L H ⊓ primeRadicalOver R L K := by
  apply le_antisymm
  · exact le_inf (primeRadicalOver_mono inf_le_left) (primeRadicalOver_mono inf_le_right)
  · rw [primeRadicalOver_def R L (H ⊓ K), primeRadicalOver_def R L H, primeRadicalOver_def R L K]
    refine le_sInf fun P ⟨hHKP, hP⟩ => ?_
    have hbr : idealBracket H K ≤ P :=
      (le_inf (idealBracket_le_left H K) (idealBracket_le_right H K)).trans hHKP
    rcases ((isPrime_def P).mp hP).2 H K hbr with hHP | hKP
    · exact inf_le_of_left_le (sInf_le ⟨hHP, hP⟩)
    · exact inf_le_of_right_le (sInf_le ⟨hKP, hP⟩)

/-- **Remark 5.7(ii) (second part)**: If `H ≤ K ≤ primeRadicalOver R L H`, then
`primeRadicalOver R L H = primeRadicalOver R L K`. -/
theorem primeRadicalOver_eq_of_le_of_le_primeRadicalOver {H K : LeftLeibnizIdeal R L}
    (hHK : H ≤ K) (hKrad : K ≤ primeRadicalOver R L H) :
    primeRadicalOver R L H = primeRadicalOver R L K := by
  apply le_antisymm (primeRadicalOver_mono hHK)
  rw [primeRadicalOver_def R L H] at hKrad
  rw [primeRadicalOver_def R L H, primeRadicalOver_def R L K]
  exact le_sInf fun P ⟨hHP, hP⟩ => sInf_le ⟨hKrad.trans (sInf_le ⟨hHP, hP⟩), hP⟩

/-- **Remark 5.7(iii)**: The prime radical operator is idempotent. -/
theorem primeRadicalOver_idem (H : LeftLeibnizIdeal R L) :
    primeRadicalOver R L (primeRadicalOver R L H) = primeRadicalOver R L H :=
  (primeRadicalOver_eq_of_le_of_le_primeRadicalOver (le_primeRadicalOver H) le_rfl).symm

/-- **Remark 5.7(iv)**: The quotient `L ⧸ primeRadical R L` has trivial prime radical. -/
theorem primeRadical_quotient_primeRadical :
    primeRadical R (L ⧸ primeRadical R L) = ⊥ := by
  let Rad := primeRadical R L
  rw [eq_bot_iff]
  intro q hq
  rcases Rad.mkQ_surjective q with ⟨x, rfl⟩
  rw [LeftLeibnizIdeal.mem_bot, Rad.mkQ_eq_zero_iff]
  dsimp only [Rad]
  rw [primeRadical_def R L, primeRadicalOver_def R L ⊥]
  refine (mem_sInf).mpr fun P ⟨_, hP⟩ => ?_
  have hRadP : Rad ≤ P := by
    dsimp only [Rad]
    rw [primeRadical_def R L, primeRadicalOver_def R L ⊥]
    exact sInf_le ⟨bot_le, hP⟩
  let P' : LeftLeibnizIdeal R (L ⧸ Rad) := P.map Rad.mkQ
  have hP'_comap : P'.comap Rad.mkQ = P := by
    dsimp only [P']
    rw [comap_map_mkQ_eq_sup Rad P, sup_eq_left.mpr hRadP]
  have hP'_prime : P'.IsPrime := by
    rw [isPrime_def]
    refine ⟨fun htop => ((isPrime_def P).mp hP).1 (by
      rw [← hP'_comap, htop]; ext; trivial), fun I' J' hIJ' => ?_⟩
    have hbr : idealBracket (I'.comap Rad.mkQ) (J'.comap Rad.mkQ) ≤ P := by
      rw [← hP'_comap, ← map_le_iff_le_comap, map_idealBracket_of_surjective Rad.mkQ_surjective]
      exact (idealBracket_mono (by
        intro z hz
        rcases (mem_map_of_surjective Rad.mkQ_surjective).mp hz with ⟨y, hy, rfl⟩
        exact hy) (by
        intro z hz
        rcases (mem_map_of_surjective Rad.mkQ_surjective).mp hz with ⟨y, hy, rfl⟩
        exact hy)).trans hIJ'
    rcases ((isPrime_def P).mp hP).2 _ _ hbr with hIP | hJP
    · left; intro z hz; rcases Rad.mkQ_surjective z with ⟨y, rfl⟩
      rw [← mem_comap, hP'_comap]; exact hIP hz
    · right; intro z hz; rcases Rad.mkQ_surjective z with ⟨y, rfl⟩
      rw [← mem_comap, hP'_comap]; exact hJP hz
  have hq' : Rad.mkQ x ∈ primeRadical R (L ⧸ Rad) := hq
  rw [primeRadical_def R (L ⧸ Rad), primeRadicalOver_def R (L ⧸ Rad) ⊥] at hq'
  have hmemP' : Rad.mkQ x ∈ P' := (mem_sInf).mp hq' P' ⟨bot_le, hP'_prime⟩
  rwa [← mem_comap, hP'_comap] at hmemP'

end Remark57

section Proposition58

/-- **Proposition 5.8 (finite intersection form)**: In a Noetherian left Leibniz algebra `L`,
for every two-sided ideal `H` there exists a finite set `S` of prime ideals containing `H` whose
intersection equals `primeRadicalOver R L H`. -/
theorem exists_finset_prime_iInf_eq_primeRadicalOver
    {R : Type u} {L : Type v} [CommRing R] [LeftLeibnizRing L] [LeftLeibnizAlgebra R L]
    (hNoeth : IsNoetherianLeibniz R L) (H : LeftLeibnizIdeal R L) :
    ∃ S : Finset (LeftLeibnizIdeal R L),
      (∀ P ∈ S, P.IsPrime ∧ H ≤ P) ∧ primeRadicalOver R L H = ⨅ P ∈ S, P := by
  classical
  have hwf : WellFounded (fun A B : LeftLeibnizIdeal R L => B < A) :=
    (isNoetherianLeibniz_def R L).mp hNoeth
  induction H using hwf.induction with
  | h H ih =>
    by_cases htop : H = ⊤
    · subst htop
      refine ⟨∅, by simp, ?_⟩
      simp only [Finset.notMem_empty, iInf_of_empty, iInf_top, eq_top_iff]
      rw [primeRadicalOver_def R L ⊤]
      exact le_sInf fun P ⟨htopP, hP⟩ => False.elim (((isPrime_def P).mp hP).1 (top_unique htopP))
    · by_cases hprime : H.IsPrime
      · refine ⟨{H}, by simp [hprime], ?_⟩
        simp only [Finset.mem_singleton, iInf_iInf_eq_left]
        rw [primeRadicalOver_def R L H]
        exact le_antisymm (sInf_le ⟨le_rfl, hprime⟩) (le_sInf fun _ ⟨hHP, _⟩ => hHP)
      · have hnot : ¬ ∀ I J : LeftLeibnizIdeal R L, idealBracket I J ≤ H → I ≤ H ∨ J ≤ H :=
          fun h => hprime ((isPrime_def H).mpr ⟨htop, h⟩)
        push Not at hnot
        rcases hnot with ⟨I, J, hIJ, hnIH, hnJH⟩
        obtain ⟨S₁, hS₁, hrad₁⟩ :=
          ih (H ⊔ I) (lt_of_le_of_ne le_sup_left fun e => hnIH (e ▸ le_sup_right))
        obtain ⟨S₂, hS₂, hrad₂⟩ :=
          ih (H ⊔ J) (lt_of_le_of_ne le_sup_left fun e => hnJH (e ▸ le_sup_right))
        refine ⟨S₁ ∪ S₂, fun P hP => ?_, ?_⟩
        · rcases Finset.mem_union.mp hP with hP₁ | hP₂
          · exact ⟨(hS₁ P hP₁).1, le_sup_left.trans (hS₁ P hP₁).2⟩
          · exact ⟨(hS₂ P hP₂).1, le_sup_left.trans (hS₂ P hP₂).2⟩
        · have hsplit : primeRadicalOver R L H =
              primeRadicalOver R L (H ⊔ I) ⊓ primeRadicalOver R L (H ⊔ J) := by
            refine le_antisymm (le_inf (primeRadicalOver_mono le_sup_left)
              (primeRadicalOver_mono le_sup_left)) ?_
            rw [primeRadicalOver_def R L H, primeRadicalOver_def R L (H ⊔ I),
              primeRadicalOver_def R L (H ⊔ J)]
            refine le_sInf fun P ⟨hHP, hP⟩ => ?_
            rcases ((isPrime_def P).mp hP).2 I J (hIJ.trans hHP) with hIP | hJP
            · exact inf_le_of_left_le (sInf_le ⟨sup_le hHP hIP, hP⟩)
            · exact inf_le_of_right_le (sInf_le ⟨sup_le hHP hJP, hP⟩)
          rw [hsplit, hrad₁, hrad₂, Finset.iInf_union]

private theorem exists_le_of_iInf_le_isPrime
    {R : Type u} {L : Type v} [CommRing R] [LeftLeibnizRing L] [LeftLeibnizAlgebra R L]
    {P : LeftLeibnizIdeal R L} (hP : P.IsPrime) (T : Finset (LeftLeibnizIdeal R L))
    (hle : (⨅ Q ∈ T, Q) ≤ P) : ∃ Q ∈ T, Q ≤ P := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, iInf_of_empty, iInf_top] at hle
    exact False.elim (((isPrime_def P).mp hP).1 (top_unique hle))
  | insert Q T' _ ih =>
    rw [Finset.iInf_insert] at hle
    have hbr : idealBracket Q (⨅ R ∈ T', R) ≤ P :=
      ((le_inf (idealBracket_le_left _ _) (idealBracket_le_right _ _)).trans hle)
    rcases ((isPrime_def P).mp hP).2 _ _ hbr with hQ | hT'
    · exact ⟨Q, Finset.mem_insert_self _ _, hQ⟩
    · rcases ih hT' with ⟨R, hRT', hRP⟩
      exact ⟨R, Finset.mem_insert_of_mem hRT', hRP⟩

/-- **Proposition 5.8 (finiteness of minimal prime ideals)**: In a Noetherian left Leibniz algebra
`L`, every two-sided ideal `H` has only finitely many minimal prime ideals over `H`. -/
theorem finite_minimalPrimeOver_of_isNoetherian
    {R : Type u} {L : Type v} [CommRing R] [LeftLeibnizRing L] [LeftLeibnizAlgebra R L]
    (hNoeth : IsNoetherianLeibniz R L) (H : LeftLeibnizIdeal R L) :
    Set.Finite {P : LeftLeibnizIdeal R L | P.IsMinimalPrimeOver H} := by
  obtain ⟨S, hS, hrad⟩ := exists_finset_prime_iInf_eq_primeRadicalOver hNoeth H
  refine S.finite_toSet.subset fun P hP => ?_
  rw [Set.mem_ofPred_eq, isMinimalPrimeOver_def] at hP
  have hrad_le : (⨅ Q ∈ S, Q) ≤ P := by
    rw [← hrad, primeRadicalOver_def R L H]
    exact sInf_le hP.prop
  rcases exists_le_of_iInf_le_isPrime hP.prop.2 S hrad_le with ⟨Q, hQS, hQP⟩
  have hQ_min : P ≤ Q := hP.le_of_le ⟨(hS Q hQS).2, (hS Q hQS).1⟩ hQP
  rw [le_antisymm hQ_min hQP]
  exact hQS

end Proposition58

section Proposition59

/-- **Proposition 5.9**: In a semisimple Noetherian left Leibniz algebra `L`, the prime radical
`primeRadical R L` coincides with the Leibniz kernel ideal `leibnizKernelIdeal R L`. -/
theorem primeRadical_eq_leibnizKernelIdeal_of_isSemisimple_of_isNoetherian
    {R : Type u} {L : Type v} [CommRing R] [LeftLeibnizRing L] [LeftLeibnizAlgebra R L]
    (hss : IsSemisimple R L) (hNoeth : IsNoetherianLeibniz R L) :
    primeRadical R L = leibnizKernelIdeal R L := by
  let Rad := primeRadical R L
  apply le_antisymm
  · have hwf : WellFoundedGT (LeftLeibnizIdeal R L) := (isNoetherianLeibniz_def R L).mp hNoeth
    have hrad_sol : IsSolvable R Rad := by
      by_contra hnot_sol
      let M : Set (LeftLeibnizIdeal R L) :=
        {K : LeftLeibnizIdeal R L | ∀ n : ℕ, ¬ idealDerivedSeries Rad n ≤ K}
      have hbotM : ⊥ ∈ M := by
        intro n hle
        apply hnot_sol
        rw [LeftLeibnizAlgebra.isSolvable_def]
        refine ⟨n, eq_bot_iff.mpr fun x hx => ?_⟩
        have hx0 := hle ((mem_idealDerivedSeries_iff _ n x.1).mpr ⟨x.2, hx⟩)
        rw [LeftLeibnizIdeal.mem_bot] at hx0
        exact Subtype.ext hx0
      obtain ⟨Q, hQM, hmaxQ⟩ := hwf.has_min M ⟨⊥, hbotM⟩
      have hQ_prime : Q.IsPrime := by
        rw [isPrime_def]
        refine ⟨fun htop => hQM 0 (htop ▸ le_top), fun A B hAB => ?_⟩
        by_contra hnot
        push Not at hnot
        rcases hnot with ⟨hnAQ, hnBQ⟩
        have hnA : Q ⊔ A ∉ M := fun hm =>
          hmaxQ (Q ⊔ A) hm (lt_of_le_of_ne le_sup_left fun e => hnAQ (e ▸ le_sup_right))
        have hnB : Q ⊔ B ∉ M := fun hm =>
          hmaxQ (Q ⊔ B) hm (lt_of_le_of_ne le_sup_left fun e => hnBQ (e ▸ le_sup_right))
        simp only [M, Set.mem_ofPred_eq, not_forall, Classical.not_not] at hnA hnB
        rcases hnA with ⟨r, hr⟩
        rcases hnB with ⟨s, hs⟩
        apply hQM (max r s + 1)
        rw [idealDerivedSeries_succ]
        refine (idealBracket_mono ((idealDerivedSeries_antitone _ (le_max_left r s)).trans hr)
          ((idealDerivedSeries_antitone _ (le_max_right r s)).trans hs)).trans ?_
        rw [idealBracket_sup_left, idealBracket_sup_right, idealBracket_sup_right]
        exact sup_le (sup_le (idealBracket_le_left Q Q) (idealBracket_le_left Q B))
          (sup_le (idealBracket_le_right A Q) hAB)
      have hRadQ : Rad ≤ Q := by
        dsimp only [Rad]
        rw [primeRadical_def R L, primeRadicalOver_def R L ⊥]
        exact sInf_le ⟨bot_le, hQ_prime⟩
      exact hQM 0 (by rw [idealDerivedSeries_zero]; exact hRadQ)
    rw [← (isSemisimple_def R L).mp hss]
    exact le_solvableRadical_of_isSolvable hrad_sol
  · exact leibnizKernelIdeal_le_solvableRadical.trans solvableRadical_le_primeRadical

end Proposition59

end Papers.arxiv_2605_29865
