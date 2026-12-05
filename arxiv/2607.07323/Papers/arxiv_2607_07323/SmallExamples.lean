module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Chajda, Miroslav Kolařík, Helmut
   Länger, "Lattices and semilattices derived from commutative rings of characteristic 2
   satisfying the identity $x^{2^n}\approx x$", arXiv:2607.07323,
   https://arxiv.org/abs/2607.07323. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Data.ZMod.Defs
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.RingTheory.AdjoinRoot
public import Papers.arxiv_2607_07323.GeneralConstruction
public import Papers.arxiv_2607_07323.DerivedLattice

import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Polynomial.SpecificDegree

/-!
# Explicit Derived Boolean Algebras for the Varieties $\mathcal{V}_n$ ($n \le 5$)

This module formalizes Section 5 ("Examples for $n \le 5$", lines 482–553) of Chajda, Kolařík,
and Länger (`arXiv:2607.07323`), exhibiting explicit irreducible defining polynomials over
$\mathbb{Z}_2$, trace-dual normal bases in $\mathbb{F}_{2^n}$, explicit binary meet term
operations `infOp1` through `infOp5`, and the resulting `BooleanAlgebra` structures on every
unitary commutative ring in $\mathcal{V}_n$ for $1 \le n \le 5$.

## Main declarations

* `f2Poly`, `F2Quot`, `dualNormalBasis_n1`, `normalBasisInfOp_n1_eq`, `infOp1`,
  `booleanAlgebra_varietyV1`: Example 5.1 ($n = 1$), recovering the standard Boolean-ring meet
  `x ∧ y = x * y`.
* `f4Poly`, `F4Quot`, `dualNormalBasis_n2`, `normalBasisInfOp_n2_eq`, `infOp2`,
  `booleanAlgebra_varietyV2`: Example 5.2 ($n = 2$), giving
  `x ∧ y = x * y ^ 2 + x ^ 2 * y + x ^ 2 * y ^ 2`.
* `f8Poly`, `F8Quot`, `dualNormalBasis_n3`, `normalBasisInfOp_n3_eq`, `infOp3`,
  `booleanAlgebra_varietyV3`: Example 5.3 ($n = 3$), giving
  `x ∧ y = x * y ^ 2 + x ^ 2 * y + x ^ 2 * y ^ 4 + x ^ 4 * y ^ 2 + x ^ 4 * y ^ 4`.
* `f16Poly`, `F16Quot`, `dualNormalBasis_n4`, `normalBasisInfOp_n4_eq`, `infOp4`,
  `booleanAlgebra_varietyV4`: Example 5.4 ($n = 4$), using asymmetric dual normal basis
  generators `α = [x^3 + 1]` and `β = [x^3 + x^2 + x + 1]`.
* `f32Poly`, `F32Quot`, `dualNormalBasis_n5`, `normalBasisInfOp_n5_eq`, `infOp5`,
  `booleanAlgebra_varietyV5`: Example 5.5 ($n = 5$), giving the $9$-term meet operation on
  $\mathcal{V}_5$.
* `inVarietyV_zmod2_prod_f4Quot`, `booleanAlgebra_zmod2_prod_f4Quot`: concrete non-field,
  non-Boolean-ring witness `ZMod 2 × F4Quot` in $\mathcal{V}_2$.

## Source correspondence

* Example 5.1 (`Cha_Kol_Lae_Rings.tex`, lines 484–496): `f2Poly`, `F2Quot`,
  `dualNormalBasis_n1`, `normalBasisInfOp_n1_eq`, `infOp1`, `booleanAlgebra_varietyV1`.
* Example 5.2 (`Cha_Kol_Lae_Rings.tex`, lines 498–510): `f4Poly`, `F4Quot`,
  `dualNormalBasis_n2`, `normalBasisInfOp_n2_eq`, `infOp2`, `booleanAlgebra_varietyV2`.
* Example 5.3 (`Cha_Kol_Lae_Rings.tex`, lines 512–524): `f8Poly`, `F8Quot`,
  `dualNormalBasis_n3`, `normalBasisInfOp_n3_eq`, `infOp3`, `booleanAlgebra_varietyV3`.
* Example 5.4 (`Cha_Kol_Lae_Rings.tex`, lines 526–538): `f16Poly`, `F16Quot`,
  `dualNormalBasis_n4`, `normalBasisInfOp_n4_eq`, `infOp4`, `booleanAlgebra_varietyV4`.
* Example 5.5 (`Cha_Kol_Lae_Rings.tex`, lines 540–552): `f32Poly`, `F32Quot`,
  `dualNormalBasis_n5`, `normalBasisInfOp_n5_eq`, `infOp5`, `booleanAlgebra_varietyV5`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_07323

section SharedHelpers

private theorem zmod2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  rcases a with ⟨_ | _ | m, hlt⟩
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact absurd hlt (Nat.not_lt_of_ge (Nat.le_add_left 2 m))

private theorem poly_zmod2_two_eq_zero : (2 : Polynomial (ZMod 2)) = 0 := by
  change ((2 : ℕ) : Polynomial (ZMod 2)) = 0
  exact CharP.cast_eq_zero (Polynomial (ZMod 2)) 2

private theorem mul_two_eq_zero {R : Type*} [Semiring R] (hchar : IsCharTwo R) (x : R) :
    x * 2 = 0 := by
  rw [mul_two]; exact hchar x

private theorem two_eq_zero_of_isCharTwo {R : Type*} [Ring R] (hchar : IsCharTwo R) :
    (2 : R) = 0 := by
  rw [← one_add_one_eq_two]; exact hchar 1

private theorem three_eq_one_of_isCharTwo {R : Type*} [Ring R] (hchar : IsCharTwo R) :
    (3 : R) = 1 := by
  calc (3 : R) = 2 + 1 := by norm_num
    _ = 1 := by rw [← one_add_one_eq_two, hchar 1, zero_add]

private theorem card_adjoinRoot_eq {f : Polynomial (ZMod 2)} (hf : f.Monic)
    [Fact (Irreducible f)] [Fintype (AdjoinRoot f)] :
    Fintype.card (AdjoinRoot f) = 2 ^ f.natDegree := by
  rw [← FiniteField.pow_finrank_eq_card 2 (AdjoinRoot f),
    Module.finrank_eq_card_basis (AdjoinRoot.powerBasis' hf).basis, Fintype.card_fin,
    AdjoinRoot.powerBasis'_dim]

private theorem inVarietyV_of_fintype_card {n : ℕ} (hn : 0 < n) {F : Type*} [Field F]
    [Fintype F] (hcard : Fintype.card F = 2 ^ n) : InVarietyV n F :=
  inVarietyV_of_pow_eq_self hn fun x ↦ by rw [← hcard]; exact FiniteField.pow_card x

private theorem ffTrace_zmod2_smul {n : ℕ} {F : Type*} [CommRing F] [Algebra (ZMod 2) F]
    (a : ZMod 2) (x : F) : ffTrace n (a • x) = algebraMap (ZMod 2) F a * ffTrace n x := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl
  · rw [zero_smul, map_zero, zero_mul, ffTrace_zero]
  · rw [one_smul, map_one, one_mul]

private theorem ffTrace_sum {n : ℕ} {R : Type*} [CommRing R] (hchar : IsCharTwo R)
    {ι : Type*} (s : Finset ι) (f : ι → R) :
    ffTrace n (∑ i ∈ s, f i) = ∑ i ∈ s, ffTrace n (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, ffTrace_zero]
  | @insert a S ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ffTrace_add hchar, ih]

theorem dual_of_trace {n : ℕ} (hn : 0 < n) {F : Type*} [Field F]
    (hV : InVarietyV n F) {α β : F}
    (htrace : ∀ k : Fin n, ffTrace n (α * β ^ (2 ^ (k : ℕ))) = if (k : ℕ) = 0 then 1 else 0)
    (i j : Fin n) :
    ffTrace n (α ^ (2 ^ (i : ℕ)) * β ^ (2 ^ (j : ℕ))) = if i = j then 1 else 0 := by
  have hpow_n : ∀ (z : F) (q : ℕ), z ^ ((2 ^ n) ^ q) = z := fun z q ↦ by
    induction q with
    | zero => simp
    | succ q ihq => rw [pow_succ, pow_mul, ihq, hV.2 z]
  set m : ℕ := (j : ℕ) + n - (i : ℕ)
  let k : Fin n := ⟨m % n, Nat.mod_lt m hn⟩
  have hpow_eq :
      (α ^ (2 ^ (i : ℕ)) * β ^ (2 ^ (j : ℕ))) ^ (2 ^ (n - (i : ℕ))) =
        α * β ^ (2 ^ (k : ℕ)) := by
    rw [mul_pow, ← pow_mul, ← pow_add, ← pow_mul, ← pow_add]
    have h1 : (i : ℕ) + (n - (i : ℕ)) = n := by omega
    have h2 : (j : ℕ) + (n - (i : ℕ)) = (k : ℕ) + n * (m / n) := by
      have hmd := (Nat.mod_add_div m n).symm
      dsimp only [k, m] at hmd ⊢; omega
    rw [h1, hV.2 α, h2, pow_add, pow_mul, pow_mul, hpow_n]
  have hmod_iff : (k : ℕ) = 0 ↔ i = j := by
    simp only [k, Fin.ext_iff]
    refine ⟨fun h0 ↦ ?_, fun hij ↦ by
      have hm : m = n := by dsimp only [m]; omega
      rw [hm, Nat.mod_self]⟩
    rcases Nat.dvd_of_mod_eq_zero h0 with ⟨q, hq⟩
    have hm_pos : 0 < m := by dsimp only [m]; omega
    have hm_lt : m < 2 * n := by dsimp only [m]; omega
    have hq_ne0 : q ≠ 0 := fun hq0 ↦ by rw [hq0, mul_zero] at hq; omega
    have hq_lt2 : q < 2 := by
      by_contra hge
      have h2n : 2 * n ≤ n * q := by nlinarith
      omega
    have hq1 : q = 1 := by omega
    rw [hq1, mul_one] at hq; dsimp only [m] at hq; omega
  rw [← ffTrace_pow_two_pow hV _ (n - (i : ℕ)), hpow_eq, htrace k]
  by_cases hij : i = j
  · have hk0 : (k : ℕ) = 0 := hmod_iff.mpr hij
    simp [hij, hk0]
  · have hkne : (k : ℕ) ≠ 0 := fun h ↦ hij (hmod_iff.mp h)
    simp [hij, hkne]

theorem linearIndependent_of_trace {n : ℕ} (hn : 0 < n) {F : Type*} [Field F]
    [Algebra (ZMod 2) F] (hV : InVarietyV n F) {α β : F}
    (htrace : ∀ k : Fin n, ffTrace n (α * β ^ (2 ^ (k : ℕ))) = if (k : ℕ) = 0 then 1 else 0) :
    LinearIndependent (ZMod 2) (fun i : Fin n ↦ α ^ (2 ^ (i : ℕ))) ∧
      LinearIndependent (ZMod 2) (fun j : Fin n ↦ β ^ (2 ^ (j : ℕ))) := by
  have hd := dual_of_trace hn hV htrace
  refine ⟨Fintype.linearIndependent_iff.mpr fun c hc j ↦ ?_,
    Fintype.linearIndependent_iff.mpr fun c hc i ↦ ?_⟩
  · have hmul :
        ffTrace n ((∑ i : Fin n, c i • α ^ (2 ^ (i : ℕ))) * β ^ (2 ^ (j : ℕ))) = 0 := by
      rw [hc, zero_mul, ffTrace_zero]
    rw [Finset.sum_mul, ffTrace_sum hV.1] at hmul
    have hterm : ∀ i ∈ (Finset.univ : Finset (Fin n)),
        ffTrace n ((c i • α ^ (2 ^ (i : ℕ))) * β ^ (2 ^ (j : ℕ))) =
          if i = j then algebraMap (ZMod 2) F (c j) else 0 := fun i _ ↦ by
      rw [smul_mul_assoc, ffTrace_zmod2_smul, hd i j]
      by_cases hij : i = j <;> simp [hij]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq'] at hmul
    simp only [Finset.mem_univ, ↓reduceIte] at hmul
    rcases zmod2_eq_zero_or_one (c j) with h0 | h1
    · exact h0
    · rw [h1, map_one] at hmul; exact absurd hmul one_ne_zero
  · have hmul :
        ffTrace n (α ^ (2 ^ (i : ℕ)) * ∑ j : Fin n, c j • β ^ (2 ^ (j : ℕ))) = 0 := by
      rw [hc, mul_zero, ffTrace_zero]
    rw [Finset.mul_sum, ffTrace_sum hV.1] at hmul
    have hterm : ∀ j ∈ (Finset.univ : Finset (Fin n)),
        ffTrace n (α ^ (2 ^ (i : ℕ)) * (c j • β ^ (2 ^ (j : ℕ)))) =
          if j = i then algebraMap (ZMod 2) F (c i) else 0 := fun j _ ↦ by
      rw [mul_smul_comm, ffTrace_zmod2_smul, hd i j]
      by_cases hji : j = i
      · subst hji; simp
      · simp [hji, Ne.symm hji]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq'] at hmul
    simp only [Finset.mem_univ, ↓reduceIte] at hmul
    rcases zmod2_eq_zero_or_one (c i) with h0 | h1
    · exact h0
    · rw [h1, map_one] at hmul; exact absurd hmul one_ne_zero

private theorem lift_inf_laws_of_adjoinRoot {n : ℕ} (hn : 0 < n) {F : Type} [Field F] [Fintype F]
    [Algebra (ZMod 2) F] (hcard : Fintype.card F = 2 ^ n) (b : DualNormalBasis n F)
    (opF : F → F → F) (hop_agree : ∀ x y : F, opF x y = normalBasisInfOp n b.α b.β x y)
    {R : Type*} [CommRing R] (hVR : InVarietyV n R) (opR : R → R → R)
    (hop_map : ∀ (g : R →+* F) (x y : R), g (opR x y) = opF (g x) (g y)) :
    (∀ x : R, opR x x = x) ∧
      (∀ x y : R, opR x y = opR y x) ∧
      (∀ x y z : R, opR (opR x y) z = opR x (opR y z)) ∧
      (∀ x : R, opR x 1 = x) := by
  obtain ⟨I, g₀, hg₀⟩ := (varietyV_iff_embeds_pi_galoisField hn).mp hVR
  let e : GaloisField 2 n ≃+* F :=
    (GaloisField.algEquivGaloisFieldOfFintype (p := 2) (n := n) hcard).symm.toRingEquiv
  let g : R →+* (I → F) :=
    RingHom.pi fun idx ↦ e.toRingHom.comp ((Pi.evalRingHom _ idx).comp g₀)
  have hg : Function.Injective g := fun x y hxy ↦
    hg₀ (funext fun idx ↦ e.injective (congr_fun hxy idx))
  have heval : ∀ (idx : I) (x y : R),
      g (opR x y) idx = normalBasisInfOp n b.α b.β (g x idx) (g y idx) := by
    intro idx x y
    let ev : R →+* F := (Pi.evalRingHom (fun _ : I ↦ F) idx).comp g
    change ev (opR x y) = normalBasisInfOp n b.α b.β (ev x) (ev y)
    rw [hop_map ev x y, hop_agree]
  exact ⟨fun x ↦ hg (funext fun idx ↦ by rw [heval, normalBasisInfOp_idem hcard b]),
    fun x y ↦ hg (funext fun idx ↦ by rw [heval, heval, normalBasisInfOp_comm]),
    fun x y z ↦ hg (funext fun idx ↦ by
      rw [heval, heval, heval, heval, normalBasisInfOp_assoc hcard b]),
    fun x ↦ hg (funext fun idx ↦ by
      rw [heval, map_one, Pi.one_apply, normalBasisInfOp_inf_one hcard b])⟩

end SharedHelpers

section Example51

/-- Defining polynomial `x` of $\mathbb{F}_2 \cong \mathbb{Z}_2[x]/(x)$ (Example 5.1). -/
@[expose] noncomputable def f2Poly : Polynomial (ZMod 2) := Polynomial.X

/-- Quotient field $\mathbb{F}_2 \cong \mathbb{Z}_2[x]/(x)$ (Example 5.1). -/
abbrev F2Quot := AdjoinRoot f2Poly

theorem irreducible_f2Poly : Irreducible f2Poly := Polynomial.irreducible_X

instance instFactIrreducibleF2Poly : Fact (Irreducible f2Poly) := ⟨irreducible_f2Poly⟩

theorem monic_f2Poly : f2Poly.Monic := Polynomial.monic_X

noncomputable instance instFintypeF2Quot : Fintype F2Quot :=
  let _ : Finite F2Quot :=
    Finite.of_equiv _ (AdjoinRoot.powerBasis' monic_f2Poly).basis.repr.toEquiv.symm
  Fintype.ofFinite F2Quot

theorem fintype_card_f2Quot : Fintype.card F2Quot = 2 ^ 1 := by
  rw [card_adjoinRoot_eq monic_f2Poly, f2Poly, Polynomial.natDegree_X]

theorem inVarietyV_f2Quot : InVarietyV 1 F2Quot :=
  inVarietyV_of_fintype_card Nat.one_pos fintype_card_f2Quot

theorem trace_n1 (k : Fin 1) :
    ffTrace 1 ((1 : F2Quot) * (1 : F2Quot) ^ (2 ^ (k : ℕ))) = if (k : ℕ) = 0 then 1 else 0 := by
  fin_cases k; simp [ffTrace_apply]

/-- Trace-dual normal basis for $n = 1$ with $\alpha = \beta = [1]$ (Example 5.1). -/
@[expose] noncomputable def dualNormalBasis_n1 : DualNormalBasis 1 F2Quot where
  α := 1
  β := 1
  hα := (linearIndependent_of_trace Nat.one_pos inVarietyV_f2Quot trace_n1).1
  hβ := (linearIndependent_of_trace Nat.one_pos inVarietyV_f2Quot trace_n1).2
  hdual := dual_of_trace Nat.one_pos inVarietyV_f2Quot trace_n1

@[simp] theorem dualNormalBasis_n1_α : dualNormalBasis_n1.α = 1 := rfl
@[simp] theorem dualNormalBasis_n1_β : dualNormalBasis_n1.β = 1 := rfl

/-- Explicit meet formula `x ∧ y = x * y` on `F2Quot` (Example 5.1). -/
theorem normalBasisInfOp_n1_eq (x y : F2Quot) : normalBasisInfOp 1 1 1 x y = x * y := by
  have h := normalBasisInfOp_eq_diag_add_upper Nat.one_pos inVarietyV_f2Quot dualNormalBasis_n1 x y
  simp

/-- Derived meet operation `x ∧ y = x * y` for $\mathcal{V}_1$ (Example 5.1). -/
@[expose] def infOp1 {R : Type*} [Mul R] (x y : R) : R := x * y

theorem infOp1_def {R : Type*} [Mul R] : infOp1 (R := R) = fun x y ↦ x * y := rfl
@[simp] theorem infOp1_apply {R : Type*} [Mul R] (x y : R) : infOp1 x y = x * y := rfl

/-- Derived `BooleanAlgebra` structure on any ring $R \in \mathcal{V}_1$ (Example 5.1). -/
@[instance_reducible]
noncomputable def booleanAlgebra_varietyV1 {R : Type*} [CommRing R] (hV : InVarietyV 1 R) :
    BooleanAlgebra R :=
  have h := lift_inf_laws_of_adjoinRoot Nat.one_pos fintype_card_f2Quot dualNormalBasis_n1
    infOp1 (fun x y ↦ by
      rw [dualNormalBasis_n1_α, dualNormalBasis_n1_β]; exact (normalBasisInfOp_n1_eq x y).symm)
    hV infOp1 (fun g x y ↦ by simp [infOp1_apply, map_mul])
  derivedBooleanAlgebra hV.1 infOp1 h.1 h.2.1 h.2.2.1
    (fun a b c ↦ by simp [infOp1_apply, add_mul]) h.2.2.2

end Example51

section Example52

/-- Defining polynomial `x^2 + x + 1` of $\mathbb{F}_4 \cong \mathbb{Z}_2[x]/(x^2 + x + 1)$
(Example 5.2). -/
@[expose] noncomputable def f4Poly : Polynomial (ZMod 2) := Polynomial.X ^ 2 + Polynomial.X + 1

/-- Quotient field $\mathbb{F}_4 \cong \mathbb{Z}_2[x]/(x^2 + x + 1)$ (Example 5.2). -/
abbrev F4Quot := AdjoinRoot f4Poly

private theorem natDegree_f4Poly : f4Poly.natDegree = 2 := by unfold f4Poly; compute_degree!
theorem monic_f4Poly : f4Poly.Monic := by unfold f4Poly; monicity!

theorem irreducible_f4Poly : Irreducible f4Poly := by
  refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot ?_ fun x hx ↦ ?_
  · rw [natDegree_f4Poly]; decide
  · rcases zmod2_eq_zero_or_one x with rfl | rfl
    · simp [f4Poly, Polynomial.IsRoot] at hx
    · simp only [f4Poly, Polynomial.IsRoot, Polynomial.eval_add, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_one] at hx
      exact absurd hx (by decide)

instance instFactIrreducibleF4Poly : Fact (Irreducible f4Poly) := ⟨irreducible_f4Poly⟩

noncomputable instance instFintypeF4Quot : Fintype F4Quot :=
  let _ : Finite F4Quot :=
    Finite.of_equiv _ (AdjoinRoot.powerBasis' monic_f4Poly).basis.repr.toEquiv.symm
  Fintype.ofFinite F4Quot

theorem fintype_card_f4Quot : Fintype.card F4Quot = 2 ^ 2 := by
  rw [card_adjoinRoot_eq monic_f4Poly, natDegree_f4Poly]

theorem inVarietyV_f4Quot : InVarietyV 2 F4Quot :=
  inVarietyV_of_fintype_card (by decide) fintype_card_f4Quot

private theorem root_f4Poly_sq : (AdjoinRoot.root f4Poly) ^ 2 = AdjoinRoot.root f4Poly + 1 := by
  have h0 : AdjoinRoot.mk f4Poly (Polynomial.X ^ 2 + Polynomial.X + 1) = 0 := AdjoinRoot.mk_self
  rw [RingHom.map_add, RingHom.map_add, RingHom.map_pow, RingHom.map_one, AdjoinRoot.mk_X] at h0
  rw [← add_eq_zero_iff_eq_of_isCharTwo inVarietyV_f4Quot.1]
  simpa [add_assoc] using h0

private theorem ffTrace_f4Quot_linear (a b : ZMod 2) :
    ffTrace 2 (algebraMap (ZMod 2) F4Quot a * AdjoinRoot.root f4Poly +
      algebraMap (ZMod 2) F4Quot b) = algebraMap (ZMod 2) F4Quot a := by
  have hchar := inVarietyV_f4Quot.1
  have ha2 : algebraMap (ZMod 2) F4Quot a ^ 2 = algebraMap (ZMod 2) F4Quot a := by
    rcases zmod2_eq_zero_or_one a with rfl | rfl <;> simp
  have hb2 : algebraMap (ZMod 2) F4Quot b ^ 2 = algebraMap (ZMod 2) F4Quot b := by
    rcases zmod2_eq_zero_or_one b with rfl | rfl <;> simp
  simp only [ffTrace_apply, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero,
    pow_one]
  have hfrob :
      (algebraMap (ZMod 2) F4Quot a * AdjoinRoot.root f4Poly +
        algebraMap (ZMod 2) F4Quot b) ^ 2 =
      (algebraMap (ZMod 2) F4Quot a * AdjoinRoot.root f4Poly) ^ 2 +
        (algebraMap (ZMod 2) F4Quot b) ^ 2 := by
    simpa using add_pow_two_pow_of_isCharTwo hchar
      (algebraMap (ZMod 2) F4Quot a * AdjoinRoot.root f4Poly) (algebraMap (ZMod 2) F4Quot b) 1
  rw [hfrob, mul_pow, ha2, hb2, root_f4Poly_sq]
  ring_nf; simp only [mul_two_eq_zero hchar, add_zero]

theorem trace_n2 (k : Fin 2) :
    ffTrace 2 (AdjoinRoot.root f4Poly * (AdjoinRoot.root f4Poly) ^ (2 ^ (k : ℕ))) =
      if (k : ℕ) = 0 then 1 else 0 := by
  set ω : F4Quot := AdjoinRoot.root f4Poly
  have hchar := inVarietyV_f4Quot.1
  fin_cases k
  · have h0 : ω * ω ^ (2 ^ 0) =
        algebraMap (ZMod 2) F4Quot 1 * ω + algebraMap (ZMod 2) F4Quot 1 := by
      calc ω * ω ^ (2 ^ 0) = ω ^ 2 := by ring
        _ = ω + 1 := root_f4Poly_sq
        _ = algebraMap (ZMod 2) F4Quot 1 * ω + algebraMap (ZMod 2) F4Quot 1 := by simp
    rw [h0]; simpa using ffTrace_f4Quot_linear 1 1
  · have h1 : ω * ω ^ (2 ^ 1) =
        algebraMap (ZMod 2) F4Quot 0 * ω + algebraMap (ZMod 2) F4Quot 1 := by
      calc ω * ω ^ (2 ^ 1) = ω * ω ^ 2 := by ring
        _ = ω * (ω + 1) := by rw [root_f4Poly_sq]
        _ = ω ^ 2 + ω := by ring
        _ = (ω + 1) + ω := by rw [root_f4Poly_sq]
        _ = (ω + ω) + 1 := by abel
        _ = 1 := by rw [hchar ω, zero_add]
        _ = algebraMap (ZMod 2) F4Quot 0 * ω + algebraMap (ZMod 2) F4Quot 1 := by simp
    rw [h1]; simpa using ffTrace_f4Quot_linear 0 1

/-- Trace-dual normal basis for $n = 2$ with $\alpha = \beta = [x]$ (Example 5.2). -/
@[expose] noncomputable def dualNormalBasis_n2 : DualNormalBasis 2 F4Quot where
  α := AdjoinRoot.root f4Poly
  β := AdjoinRoot.root f4Poly
  hα := (linearIndependent_of_trace (by decide) inVarietyV_f4Quot trace_n2).1
  hβ := (linearIndependent_of_trace (by decide) inVarietyV_f4Quot trace_n2).2
  hdual := dual_of_trace (by decide) inVarietyV_f4Quot trace_n2

@[simp] theorem dualNormalBasis_n2_α : dualNormalBasis_n2.α = AdjoinRoot.root f4Poly := rfl
@[simp] theorem dualNormalBasis_n2_β : dualNormalBasis_n2.β = AdjoinRoot.root f4Poly := rfl

/-- Explicit meet formula `x ∧ y = x * y ^ 2 + x ^ 2 * y + x ^ 2 * y ^ 2` on `F4Quot`
(Example 5.2). -/
theorem normalBasisInfOp_n2_eq (x y : F4Quot) :
    normalBasisInfOp 2 (AdjoinRoot.root f4Poly) (AdjoinRoot.root f4Poly) x y =
      x * y ^ 2 + x ^ 2 * y + x ^ 2 * y ^ 2 := by
  have h := normalBasisInfOp_eq_diag_add_upper (by decide) inVarietyV_f4Quot dualNormalBasis_n2 x y
  simp only [dualNormalBasis_n2_α, dualNormalBasis_n2_β] at h
  have htr :
      ffTrace 2 (AdjoinRoot.root f4Poly * (AdjoinRoot.root f4Poly) ^ (2 ^ 0) *
        (AdjoinRoot.root f4Poly) ^ (2 ^ 1)) = 1 := by
    set ω : F4Quot := AdjoinRoot.root f4Poly
    have hpow : ω * ω ^ (2 ^ 0) * ω ^ (2 ^ 1) = ω ^ (2 ^ 2) := by ring
    rw [hpow, inVarietyV_f4Quot.2 ω]
    simpa using ffTrace_f4Quot_linear 1 0
  rw [h]
  simp only [pow_one, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have hioo0 : Finset.Ioo 0 2 = {1} := by decide
  have hioo1 : Finset.Ioo 1 2 = ∅ := by decide
  rw [hioo0, hioo1, Finset.sum_singleton, Finset.sum_empty, add_zero, htr, one_mul]; ring

/-- Derived meet operation `x ∧ y = x * y ^ 2 + x ^ 2 * y + x ^ 2 * y ^ 2` for $\mathcal{V}_2$
(Example 5.2). -/
@[expose] def infOp2 {R : Type*} [Ring R] (x y : R) : R :=
  x * y ^ 2 + x ^ 2 * y + x ^ 2 * y ^ 2

theorem infOp2_def {R : Type*} [Ring R] :
    infOp2 (R := R) = fun x y ↦ x * y ^ 2 + x ^ 2 * y + x ^ 2 * y ^ 2 := rfl

@[simp] theorem infOp2_apply {R : Type*} [Ring R] (x y : R) :
    infOp2 x y = x * y ^ 2 + x ^ 2 * y + x ^ 2 * y ^ 2 := rfl

/-- Derived `BooleanAlgebra` structure on any ring $R \in \mathcal{V}_2$ (Example 5.2). -/
@[instance_reducible]
noncomputable def booleanAlgebra_varietyV2 {R : Type*} [CommRing R] (hV : InVarietyV 2 R) :
    BooleanAlgebra R :=
  have h := lift_inf_laws_of_adjoinRoot (by decide) fintype_card_f4Quot dualNormalBasis_n2
    infOp2 (fun x y ↦ by
      rw [dualNormalBasis_n2_α, dualNormalBasis_n2_β]; exact (normalBasisInfOp_n2_eq x y).symm)
    hV infOp2 (fun g x y ↦ by simp [infOp2_apply, map_add, map_mul, map_pow])
  derivedBooleanAlgebra hV.1 infOp2 h.1 h.2.1 h.2.2.1
    (fun a b c ↦ by
      have ha2 : (a + b) ^ 2 = a ^ 2 + b ^ 2 := by
        simpa using add_pow_two_pow_of_isCharTwo hV.1 a b 1
      simp only [infOp2_apply, ha2]; ring) h.2.2.2

end Example52

section Example53

/-- Defining polynomial `x^3 + x + 1` of $\mathbb{F}_8 \cong \mathbb{Z}_2[x]/(x^3 + x + 1)$
(Example 5.3). -/
@[expose] noncomputable def f8Poly : Polynomial (ZMod 2) := Polynomial.X ^ 3 + Polynomial.X + 1

/-- Quotient field $\mathbb{F}_8 \cong \mathbb{Z}_2[x]/(x^3 + x + 1)$ (Example 5.3). -/
abbrev F8Quot := AdjoinRoot f8Poly

private theorem natDegree_f8Poly : f8Poly.natDegree = 3 := by unfold f8Poly; compute_degree!
theorem monic_f8Poly : f8Poly.Monic := by unfold f8Poly; monicity!

theorem irreducible_f8Poly : Irreducible f8Poly := by
  refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot ?_ fun x hx ↦ ?_
  · rw [natDegree_f8Poly]; decide
  · rcases zmod2_eq_zero_or_one x with rfl | rfl
    · simp [f8Poly, Polynomial.IsRoot] at hx
    · simp only [f8Poly, Polynomial.IsRoot, Polynomial.eval_add, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_one] at hx
      exact absurd hx (by decide)

instance instFactIrreducibleF8Poly : Fact (Irreducible f8Poly) := ⟨irreducible_f8Poly⟩

noncomputable instance instFintypeF8Quot : Fintype F8Quot :=
  let _ : Finite F8Quot :=
    Finite.of_equiv _ (AdjoinRoot.powerBasis' monic_f8Poly).basis.repr.toEquiv.symm
  Fintype.ofFinite F8Quot

theorem fintype_card_f8Quot : Fintype.card F8Quot = 2 ^ 3 := by
  rw [card_adjoinRoot_eq monic_f8Poly, natDegree_f8Poly]

theorem inVarietyV_f8Quot : InVarietyV 3 F8Quot :=
  inVarietyV_of_fintype_card (by decide) fintype_card_f8Quot

private theorem root_f8Poly_cube : (AdjoinRoot.root f8Poly) ^ 3 = AdjoinRoot.root f8Poly + 1 := by
  have h0 : AdjoinRoot.mk f8Poly (Polynomial.X ^ 3 + Polynomial.X + 1) = 0 := AdjoinRoot.mk_self
  rw [RingHom.map_add, RingHom.map_add, RingHom.map_pow, RingHom.map_one, AdjoinRoot.mk_X] at h0
  rw [← add_eq_zero_iff_eq_of_isCharTwo inVarietyV_f8Quot.1]
  simpa [add_assoc] using h0

private theorem f8Quot_pows :
    (AdjoinRoot.root f8Poly) ^ 3 = AdjoinRoot.root f8Poly + 1 ∧
    (AdjoinRoot.root f8Poly) ^ 4 = (AdjoinRoot.root f8Poly) ^ 2 + AdjoinRoot.root f8Poly ∧
    (AdjoinRoot.root f8Poly) ^ 5 = (AdjoinRoot.root f8Poly) ^ 2 + AdjoinRoot.root f8Poly + 1 ∧
    (AdjoinRoot.root f8Poly) ^ 6 = (AdjoinRoot.root f8Poly) ^ 2 + 1 ∧
    (AdjoinRoot.root f8Poly) ^ 7 = 1 := by
  set ω : F8Quot := AdjoinRoot.root f8Poly
  have hchar := inVarietyV_f8Quot.1
  have h3 : ω ^ 3 = ω + 1 := root_f8Poly_cube
  have h4 : ω ^ 4 = ω ^ 2 + ω := by calc ω ^ 4 = ω ^ 3 * ω := by ring
    _ = ω ^ 2 + ω := by rw [h3]; ring
  have h5 : ω ^ 5 = ω ^ 2 + ω + 1 := by calc ω ^ 5 = ω ^ 4 * ω := by ring
    _ = ω ^ 3 + ω ^ 2 := by rw [h4]; ring
    _ = ω ^ 2 + ω + 1 := by rw [h3]; ring
  have h6 : ω ^ 6 = ω ^ 2 + 1 := by calc ω ^ 6 = ω ^ 5 * ω := by ring
    _ = ω ^ 3 + ω ^ 2 + ω := by rw [h5]; ring
    _ = ω ^ 2 + 1 := by
      rw [h3]; dsimp only [ω]; ring_nf; simp only [mul_two_eq_zero hchar, add_zero]
  have h7 : ω ^ 7 = 1 := by calc ω ^ 7 = ω ^ 6 * ω := by ring
    _ = ω ^ 3 + ω := by rw [h6]; ring
    _ = 1 := by
      rw [h3]; dsimp only [ω]; ring_nf; simp only [mul_two_eq_zero hchar, add_zero]
  exact ⟨h3, h4, h5, h6, h7⟩

private theorem ffTrace_f8Quot_poly (a b c : ZMod 2) :
    ffTrace 3 (algebraMap (ZMod 2) F8Quot a * (AdjoinRoot.root f8Poly) ^ 2 +
      algebraMap (ZMod 2) F8Quot b * AdjoinRoot.root f8Poly +
      algebraMap (ZMod 2) F8Quot c) = algebraMap (ZMod 2) F8Quot c := by
  set ω : F8Quot := AdjoinRoot.root f8Poly
  obtain ⟨_, h4, _, _, _⟩ := f8Quot_pows
  have hchar := inVarietyV_f8Quot.1
  have htr1 : ffTrace 3 (1 : F8Quot) = 1 := by
    simp only [ffTrace_apply, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, one_pow]
    rw [hchar 1, zero_add]
  have htrω : ffTrace 3 ω = 0 := by
    simp only [ffTrace_apply, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero,
      pow_one]
    change ω + ω ^ 2 + ω ^ 4 = 0
    rw [h4]; dsimp only [ω]; ring_nf; simp only [mul_two_eq_zero hchar, add_zero]
  have htrω2 : ffTrace 3 (ω ^ 2) = 0 := by
    rw [← ffTrace_pow_two inVarietyV_f8Quot ω] at htrω; exact htrω
  rw [ffTrace_add hchar, ffTrace_add hchar]
  have ha : ffTrace 3 (algebraMap (ZMod 2) F8Quot a * ω ^ 2) = 0 := by
    rcases zmod2_eq_zero_or_one a with rfl | rfl
    · simp only [map_zero, zero_mul, ffTrace_zero]
    · simp only [map_one, one_mul, htrω2]
  have hb : ffTrace 3 (algebraMap (ZMod 2) F8Quot b * ω) = 0 := by
    rcases zmod2_eq_zero_or_one b with rfl | rfl
    · simp only [map_zero, zero_mul, ffTrace_zero]
    · simp only [map_one, one_mul, htrω]
  have hc : ffTrace 3 (algebraMap (ZMod 2) F8Quot c) = algebraMap (ZMod 2) F8Quot c := by
    rcases zmod2_eq_zero_or_one c with rfl | rfl
    · simp only [map_zero, ffTrace_zero]
    · simp only [map_one, htr1]
  rw [ha, hb, hc, zero_add, zero_add]

private theorem f8Quot_reduce_poly {x : F8Quot} (a b c : ZMod 2)
    (hx : x = algebraMap (ZMod 2) F8Quot a * (AdjoinRoot.root f8Poly) ^ 2 +
      algebraMap (ZMod 2) F8Quot b * AdjoinRoot.root f8Poly +
      algebraMap (ZMod 2) F8Quot c) :
    ffTrace 3 x = algebraMap (ZMod 2) F8Quot c := by
  rw [hx]; exact ffTrace_f8Quot_poly a b c

theorem trace_n3 (k : Fin 3) :
    ffTrace 3 ((AdjoinRoot.root f8Poly + 1) * (AdjoinRoot.root f8Poly + 1) ^ (2 ^ (k : ℕ))) =
      if (k : ℕ) = 0 then 1 else 0 := by
  set ω : F8Quot := AdjoinRoot.root f8Poly
  obtain ⟨h3, _, _, h6, h7⟩ := f8Quot_pows
  have hα : ω + 1 = ω ^ 3 := h3.symm
  fin_cases k
  · rw [hα]; have hp : ω ^ 3 * (ω ^ 3) ^ (2 ^ 0) = ω ^ 6 := by ring
    rw [hp, h6, f8Quot_reduce_poly 1 0 1 (by
      simp only [map_one, map_zero, one_mul, zero_mul, add_zero])]; simp
  · rw [hα]; have hp : ω ^ 3 * (ω ^ 3) ^ (2 ^ 1) = ω ^ 7 * ω ^ 2 := by ring
    rw [hp, h7, one_mul, f8Quot_reduce_poly 1 0 0 (by
      dsimp only [ω]; simp only [map_one, map_zero, one_mul, zero_mul, add_zero])]; simp
  · rw [hα]; have hp : ω ^ 3 * (ω ^ 3) ^ (2 ^ 2) = ω ^ 7 * (ω ^ 7 * ω) := by ring
    rw [hp, h7, one_mul, one_mul, f8Quot_reduce_poly 0 1 0 (by
      dsimp only [ω]; simp only [map_one, map_zero, one_mul, zero_mul, zero_add, add_zero])]; simp

/-- Trace-dual normal basis for $n = 3$ with $\alpha = \beta = [x + 1]$ (Example 5.3). -/
@[expose] noncomputable def dualNormalBasis_n3 : DualNormalBasis 3 F8Quot where
  α := AdjoinRoot.root f8Poly + 1
  β := AdjoinRoot.root f8Poly + 1
  hα := (linearIndependent_of_trace (by decide) inVarietyV_f8Quot trace_n3).1
  hβ := (linearIndependent_of_trace (by decide) inVarietyV_f8Quot trace_n3).2
  hdual := dual_of_trace (by decide) inVarietyV_f8Quot trace_n3

@[simp] theorem dualNormalBasis_n3_α : dualNormalBasis_n3.α = AdjoinRoot.root f8Poly + 1 := rfl
@[simp] theorem dualNormalBasis_n3_β : dualNormalBasis_n3.β = AdjoinRoot.root f8Poly + 1 := rfl

/-- Explicit meet formula on `F8Quot` (Example 5.3). -/
theorem normalBasisInfOp_n3_eq (x y : F8Quot) :
    normalBasisInfOp 3 (AdjoinRoot.root f8Poly + 1) (AdjoinRoot.root f8Poly + 1) x y =
      x * y ^ 2 + x ^ 2 * y + x ^ 2 * y ^ 4 + x ^ 4 * y ^ 2 + x ^ 4 * y ^ 4 := by
  set α : F8Quot := AdjoinRoot.root f8Poly + 1
  set ω : F8Quot := AdjoinRoot.root f8Poly
  obtain ⟨h3, h4, h5, _, h7⟩ := f8Quot_pows
  have hα : α = ω ^ 3 := h3.symm
  have ht01 : ffTrace 3 (α * α ^ (2 ^ 0) * α ^ (2 ^ 1)) = 1 := by
    rw [hα]; have hp : ω ^ 3 * (ω ^ 3) ^ (2 ^ 0) * (ω ^ 3) ^ (2 ^ 1) = ω ^ 7 * ω ^ 5 := by ring
    rw [hp, h7, one_mul, h5, f8Quot_reduce_poly 1 1 1 (by simp only [map_one, one_mul])]; simp
  have ht02 : ffTrace 3 (α * α ^ (2 ^ 0) * α ^ (2 ^ 2)) = 0 := by
    rw [hα]
    have hp : ω ^ 3 * (ω ^ 3) ^ (2 ^ 0) * (ω ^ 3) ^ (2 ^ 2) = ω ^ 7 * (ω ^ 7 * ω ^ 4) := by ring
    rw [hp, h7, one_mul, one_mul, h4, f8Quot_reduce_poly 1 1 0 (by
      simp only [map_one, map_zero, one_mul, add_zero])]; simp
  have ht12 : ffTrace 3 (α * α ^ (2 ^ 1) * α ^ (2 ^ 2)) = 1 := by
    rw [hα]
    have hp : ω ^ 3 * (ω ^ 3) ^ (2 ^ 1) * (ω ^ 3) ^ (2 ^ 2) = ω ^ 7 * (ω ^ 7 * ω ^ 7) := by ring
    rw [hp, h7, one_mul, one_mul, f8Quot_reduce_poly 0 0 1 (by
      simp only [map_one, map_zero, zero_mul, zero_add])]; simp
  have h := normalBasisInfOp_eq_diag_add_upper (by decide) inVarietyV_f8Quot dualNormalBasis_n3 x y
  simp only [dualNormalBasis_n3_α, dualNormalBasis_n3_β] at h
  rw [h]
  have hioo0 : Finset.Ioo 0 3 = {1, 2} := by decide
  have hioo1 : Finset.Ioo 1 3 = {2} := by decide
  have hioo2 : Finset.Ioo 2 3 = ∅ := by decide
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, hioo0, hioo1, hioo2,
    Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2} : Finset ℕ)), Finset.sum_singleton,
    Finset.sum_empty, add_zero]
  rw [ht01, ht02, ht12]; norm_num; ring

/-- Derived meet operation for $\mathcal{V}_3$ (Example 5.3). -/
@[expose] def infOp3 {R : Type*} [Ring R] (x y : R) : R :=
  x * y ^ 2 + x ^ 2 * y + x ^ 2 * y ^ 4 + x ^ 4 * y ^ 2 + x ^ 4 * y ^ 4

theorem infOp3_def {R : Type*} [Ring R] :
    infOp3 (R := R) = fun x y ↦
      x * y ^ 2 + x ^ 2 * y + x ^ 2 * y ^ 4 + x ^ 4 * y ^ 2 + x ^ 4 * y ^ 4 := rfl

@[simp] theorem infOp3_apply {R : Type*} [Ring R] (x y : R) :
    infOp3 x y = x * y ^ 2 + x ^ 2 * y + x ^ 2 * y ^ 4 + x ^ 4 * y ^ 2 + x ^ 4 * y ^ 4 := rfl

/-- Derived `BooleanAlgebra` structure on any ring $R \in \mathcal{V}_3$ (Example 5.3). -/
@[instance_reducible]
noncomputable def booleanAlgebra_varietyV3 {R : Type*} [CommRing R] (hV : InVarietyV 3 R) :
    BooleanAlgebra R :=
  have h := lift_inf_laws_of_adjoinRoot (by decide) fintype_card_f8Quot dualNormalBasis_n3
    infOp3 (fun x y ↦ by
      rw [dualNormalBasis_n3_α, dualNormalBasis_n3_β]; exact (normalBasisInfOp_n3_eq x y).symm)
    hV infOp3 (fun g x y ↦ by simp [infOp3_apply, map_add, map_mul, map_pow])
  derivedBooleanAlgebra hV.1 infOp3 h.1 h.2.1 h.2.2.1
    (fun a b c ↦ by
      have ha2 : (a + b) ^ 2 = a ^ 2 + b ^ 2 := by
        simpa using add_pow_two_pow_of_isCharTwo hV.1 a b 1
      have ha4 : (a + b) ^ 4 = a ^ 4 + b ^ 4 := by
        simpa using add_pow_two_pow_of_isCharTwo hV.1 a b 2
      simp only [infOp3_apply, ha2, ha4]; ring) h.2.2.2

end Example53

section Example54

/-- Defining polynomial `x^4 + x + 1` of $\mathbb{F}_{16} \cong \mathbb{Z}_2[x]/(x^4 + x + 1)$
(Example 5.4). -/
@[expose] noncomputable def f16Poly : Polynomial (ZMod 2) := Polynomial.X ^ 4 + Polynomial.X + 1

/-- Quotient field $\mathbb{F}_{16} \cong \mathbb{Z}_2[x]/(x^4 + x + 1)$ (Example 5.4). -/
abbrev F16Quot := AdjoinRoot f16Poly

private theorem natDegree_f16Poly : f16Poly.natDegree = 4 := by unfold f16Poly; compute_degree!
theorem monic_f16Poly : f16Poly.Monic := by unfold f16Poly; monicity!

theorem irreducible_f16Poly : Irreducible f16Poly := by
  refine Polynomial.Monic.irreducible_of_degree_le_five_of_not_isRoot_of_not_quadratic_dvd
    monic_f16Poly ?_ (fun x hx ↦ ?_) (fun a b hdvd ↦ ?_)
  · rw [natDegree_f16Poly]; decide
  · rcases zmod2_eq_zero_or_one x with rfl | rfl
    · simp [f16Poly, Polynomial.IsRoot] at hx
    · simp only [f16Poly, Polynomial.IsRoot, Polynomial.eval_add, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_one] at hx
      exact absurd hx (by decide)
  · rcases zmod2_eq_zero_or_one a with rfl | rfl <;> rcases zmod2_eq_zero_or_one b with rfl | rfl
    · have hev := congrArg (Polynomial.eval 0) hdvd.choose_spec; simp [f16Poly] at hev
    · have hev := congrArg (Polynomial.eval 1) hdvd.choose_spec
      simp only [f16Poly, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_one] at hev
      change (1 : ZMod 2) = 0 * _ at hev
      rw [zero_mul] at hev; exact one_ne_zero hev
    · have hev := congrArg (Polynomial.eval 0) hdvd.choose_spec; simp [f16Poly] at hev
    · have h2p := poly_zmod2_two_eq_zero
      have hdecomp :
          f16Poly = (Polynomial.X ^ 2 + Polynomial.C 1 * Polynomial.X + Polynomial.C 1) *
            (Polynomial.X ^ 2 + Polynomial.X) + 1 := by
        simp only [f16Poly, map_one, one_mul]
        linear_combination -(Polynomial.X ^ 3 + Polynomial.X ^ 2) * h2p
      rw [hdecomp, dvd_add_right (dvd_mul_right _ _)] at hdvd
      have hdeg := Polynomial.natDegree_le_of_dvd hdvd one_ne_zero
      rw [Polynomial.natDegree_one] at hdeg
      have hqdeg :
          (Polynomial.X ^ 2 + Polynomial.C (1 : ZMod 2) * Polynomial.X + Polynomial.C 1).natDegree =
            2 := by simp only [map_one, one_mul]; compute_degree!
      omega

instance instFactIrreducibleF16Poly : Fact (Irreducible f16Poly) := ⟨irreducible_f16Poly⟩

noncomputable instance instFintypeF16Quot : Fintype F16Quot :=
  let _ : Finite F16Quot :=
    Finite.of_equiv _ (AdjoinRoot.powerBasis' monic_f16Poly).basis.repr.toEquiv.symm
  Fintype.ofFinite F16Quot

theorem fintype_card_f16Quot : Fintype.card F16Quot = 2 ^ 4 := by
  rw [card_adjoinRoot_eq monic_f16Poly, natDegree_f16Poly]

theorem inVarietyV_f16Quot : InVarietyV 4 F16Quot :=
  inVarietyV_of_fintype_card (by decide) fintype_card_f16Quot

private theorem root_f16Poly_pow4 :
    (AdjoinRoot.root f16Poly) ^ 4 = AdjoinRoot.root f16Poly + 1 := by
  have h0 : AdjoinRoot.mk f16Poly (Polynomial.X ^ 4 + Polynomial.X + 1) = 0 := AdjoinRoot.mk_self
  rw [RingHom.map_add, RingHom.map_add, RingHom.map_pow, RingHom.map_one, AdjoinRoot.mk_X] at h0
  rw [← add_eq_zero_iff_eq_of_isCharTwo inVarietyV_f16Quot.1]
  simpa [add_assoc] using h0

private theorem f16Quot_pows :
    (AdjoinRoot.root f16Poly) ^ 4 = AdjoinRoot.root f16Poly + 1 ∧
    (AdjoinRoot.root f16Poly) ^ 8 = (AdjoinRoot.root f16Poly) ^ 2 + 1 ∧
    (AdjoinRoot.root f16Poly) ^ 12 =
      (AdjoinRoot.root f16Poly) ^ 3 + (AdjoinRoot.root f16Poly) ^ 2 + AdjoinRoot.root f16Poly + 1 ∧
    (AdjoinRoot.root f16Poly) ^ 14 = (AdjoinRoot.root f16Poly) ^ 3 + 1 ∧
    (AdjoinRoot.root f16Poly) ^ 15 = 1 := by
  set ω : F16Quot := AdjoinRoot.root f16Poly
  have hchar := inVarietyV_f16Quot.1
  have h4 : ω ^ 4 = ω + 1 := root_f16Poly_pow4
  have h8 : ω ^ 8 = ω ^ 2 + 1 := by calc ω ^ 8 = (ω ^ 4) ^ 2 := by ring
    _ = (ω + 1) ^ 2 := by rw [h4]
    _ = ω ^ 2 + 1 := by dsimp only [ω]; ring_nf; simp only [mul_two_eq_zero hchar, add_zero]
  have h12 : ω ^ 12 = ω ^ 3 + ω ^ 2 + ω + 1 := by calc ω ^ 12 = ω ^ 8 * ω ^ 4 := by ring
    _ = (ω ^ 2 + 1) * (ω + 1) := by rw [h8, h4]
    _ = ω ^ 3 + ω ^ 2 + ω + 1 := by ring
  have h14 : ω ^ 14 = ω ^ 3 + 1 := by calc ω ^ 14 = ω ^ 12 * ω ^ 2 := by ring
    _ = ω ^ 4 * ω + ω ^ 4 + ω ^ 3 + ω ^ 2 := by rw [h12]; ring
    _ = ω ^ 3 + 1 := by
      rw [h4]; dsimp only [ω]; ring_nf; simp only [mul_two_eq_zero hchar, add_zero]
  have h15 : ω ^ 15 = 1 := by calc ω ^ 15 = ω ^ 14 * ω := by ring
    _ = ω ^ 4 + ω := by rw [h14]; ring
    _ = 1 := by
      rw [h4]; dsimp only [ω]; ring_nf; simp only [mul_two_eq_zero hchar, add_zero]
  exact ⟨h4, h8, h12, h14, h15⟩

private theorem ffTrace_f16Quot_poly (a b c d : ZMod 2) :
    ffTrace 4 (algebraMap (ZMod 2) F16Quot a * (AdjoinRoot.root f16Poly) ^ 3 +
      algebraMap (ZMod 2) F16Quot b * (AdjoinRoot.root f16Poly) ^ 2 +
      algebraMap (ZMod 2) F16Quot c * AdjoinRoot.root f16Poly +
      algebraMap (ZMod 2) F16Quot d) = algebraMap (ZMod 2) F16Quot a := by
  set ω : F16Quot := AdjoinRoot.root f16Poly
  have hchar := inVarietyV_f16Quot.1
  obtain ⟨h4, h8, _, _, h15⟩ := f16Quot_pows
  have htr1 : ffTrace 4 (1 : F16Quot) = 0 := by
    simp only [ffTrace_apply, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, one_pow]
    calc (1 : F16Quot) + 1 + 1 + 1 = 2 * 2 := by ring
      _ = 0 := by rw [two_eq_zero_of_isCharTwo hchar, zero_mul]
  have htrω : ffTrace 4 ω = 0 := by
    simp only [ffTrace_apply, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero,
      pow_one]
    change ω + ω ^ 2 + ω ^ 4 + ω ^ 8 = 0
    rw [h4, h8]; dsimp only [ω]; ring_nf
    simp only [two_eq_zero_of_isCharTwo hchar, mul_zero, add_zero]
  have htrω2 : ffTrace 4 (ω ^ 2) = 0 := by
    rw [← ffTrace_pow_two inVarietyV_f16Quot ω] at htrω; exact htrω
  have htrω3 : ffTrace 4 (ω ^ 3) = 1 := by
    simp only [ffTrace_apply, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero,
      pow_one]
    have hp1 : (ω ^ 3) ^ 2 = ω ^ 4 * ω ^ 2 := by ring
    have hp2 : (ω ^ 3) ^ (2 ^ 2) = ω ^ 4 * ω ^ 4 * ω ^ 4 := by ring
    have hp3 : (ω ^ 3) ^ (2 ^ 3) = ω ^ 15 * ω ^ 4 * ω ^ 4 * ω := by ring
    rw [hp1, hp2, hp3, h15, h4]
    calc ω ^ 3 + (ω + 1) * ω ^ 2 + (ω + 1) * (ω + 1) * (ω + 1) + 1 * (ω + 1) * (ω + 1) * ω =
          2 * (2 * ω ^ 3 + 3 * ω ^ 2 + 2 * ω) + 1 := by ring
      _ = 1 := by rw [two_eq_zero_of_isCharTwo hchar, zero_mul, zero_add]
  rw [ffTrace_add hchar, ffTrace_add hchar, ffTrace_add hchar]
  have ha : ffTrace 4 (algebraMap (ZMod 2) F16Quot a * ω ^ 3) = algebraMap (ZMod 2) F16Quot a := by
    rcases zmod2_eq_zero_or_one a with rfl | rfl
    · simp only [map_zero, zero_mul, ffTrace_zero]
    · simp only [map_one, one_mul, htrω3]
  have hb : ffTrace 4 (algebraMap (ZMod 2) F16Quot b * ω ^ 2) = 0 := by
    rcases zmod2_eq_zero_or_one b with rfl | rfl
    · simp only [map_zero, zero_mul, ffTrace_zero]
    · simp only [map_one, one_mul, htrω2]
  have hc : ffTrace 4 (algebraMap (ZMod 2) F16Quot c * ω) = 0 := by
    rcases zmod2_eq_zero_or_one c with rfl | rfl
    · simp only [map_zero, zero_mul, ffTrace_zero]
    · simp only [map_one, one_mul, htrω]
  have hd : ffTrace 4 (algebraMap (ZMod 2) F16Quot d) = 0 := by
    rcases zmod2_eq_zero_or_one d with rfl | rfl
    · simp only [map_zero, ffTrace_zero]
    · simp only [map_one, htr1]
  rw [ha, hb, hc, hd, add_zero, add_zero, add_zero]

private theorem f16Quot_reduce_poly {x : F16Quot} (a b c d : ZMod 2)
    (hx : x = algebraMap (ZMod 2) F16Quot a * (AdjoinRoot.root f16Poly) ^ 3 +
      algebraMap (ZMod 2) F16Quot b * (AdjoinRoot.root f16Poly) ^ 2 +
      algebraMap (ZMod 2) F16Quot c * AdjoinRoot.root f16Poly +
      algebraMap (ZMod 2) F16Quot d) :
    ffTrace 4 x = algebraMap (ZMod 2) F16Quot a := by
  rw [hx]; exact ffTrace_f16Quot_poly a b c d

private theorem f16Quot_alpha_beta_pows :
    (AdjoinRoot.root f16Poly) ^ 3 + 1 = (AdjoinRoot.root f16Poly) ^ 14 ∧
    ((AdjoinRoot.root f16Poly) ^ 3 + (AdjoinRoot.root f16Poly) ^ 2 +
      AdjoinRoot.root f16Poly + 1) ^ (2 ^ 0) = (AdjoinRoot.root f16Poly) ^ 12 ∧
    ((AdjoinRoot.root f16Poly) ^ 3 + (AdjoinRoot.root f16Poly) ^ 2 +
      AdjoinRoot.root f16Poly + 1) ^ (2 ^ 1) = (AdjoinRoot.root f16Poly) ^ 9 ∧
    ((AdjoinRoot.root f16Poly) ^ 3 + (AdjoinRoot.root f16Poly) ^ 2 +
      AdjoinRoot.root f16Poly + 1) ^ (2 ^ 2) = (AdjoinRoot.root f16Poly) ^ 3 ∧
    ((AdjoinRoot.root f16Poly) ^ 3 + (AdjoinRoot.root f16Poly) ^ 2 +
      AdjoinRoot.root f16Poly + 1) ^ (2 ^ 3) = (AdjoinRoot.root f16Poly) ^ 6 := by
  set ω : F16Quot := AdjoinRoot.root f16Poly
  obtain ⟨_, _, h12, h14, h15⟩ := f16Quot_pows
  have hβ0 : (ω ^ 3 + ω ^ 2 + ω + 1) ^ (2 ^ 0) = ω ^ 12 := by rw [pow_zero, pow_one, h12]
  have hβ1 : (ω ^ 3 + ω ^ 2 + ω + 1) ^ (2 ^ 1) = ω ^ 9 := by
    calc (ω ^ 3 + ω ^ 2 + ω + 1) ^ (2 ^ 1) = ((ω ^ 3 + ω ^ 2 + ω + 1) ^ (2 ^ 0)) ^ 2 := by ring
      _ = ω ^ 15 * ω ^ 9 := by rw [hβ0]; ring
      _ = ω ^ 9 := by rw [h15, one_mul]
  have hβ2 : (ω ^ 3 + ω ^ 2 + ω + 1) ^ (2 ^ 2) = ω ^ 3 := by
    calc (ω ^ 3 + ω ^ 2 + ω + 1) ^ (2 ^ 2) = ((ω ^ 3 + ω ^ 2 + ω + 1) ^ (2 ^ 1)) ^ 2 := by ring
      _ = ω ^ 15 * ω ^ 3 := by rw [hβ1]; ring
      _ = ω ^ 3 := by rw [h15, one_mul]
  have hβ3 : (ω ^ 3 + ω ^ 2 + ω + 1) ^ (2 ^ 3) = ω ^ 6 := by
    calc (ω ^ 3 + ω ^ 2 + ω + 1) ^ (2 ^ 3) = ((ω ^ 3 + ω ^ 2 + ω + 1) ^ (2 ^ 2)) ^ 2 := by ring
      _ = ω ^ 6 := by rw [hβ2]; ring
  exact ⟨h14.symm, hβ0, hβ1, hβ2, hβ3⟩

theorem trace_n4 (k : Fin 4) :
    ffTrace 4 (((AdjoinRoot.root f16Poly) ^ 3 + 1) *
      ((AdjoinRoot.root f16Poly) ^ 3 + (AdjoinRoot.root f16Poly) ^ 2 +
        AdjoinRoot.root f16Poly + 1) ^ (2 ^ (k : ℕ))) =
      if (k : ℕ) = 0 then 1 else 0 := by
  set ω : F16Quot := AdjoinRoot.root f16Poly
  obtain ⟨h4, h8, _, _, h15⟩ := f16Quot_pows
  obtain ⟨hα, hβ0, hβ1, hβ2, hβ3⟩ := f16Quot_alpha_beta_pows
  fin_cases k
  · rw [hα, hβ0]
    have hp : ω ^ 14 * ω ^ 12 = ω ^ 8 * ω ^ 3 := by
      calc ω ^ 14 * ω ^ 12 = ω ^ 15 * (ω ^ 8 * ω ^ 3) := by ring
        _ = ω ^ 8 * ω ^ 3 := by rw [h15, one_mul]
    rw [hp, h8, f16Quot_reduce_poly 1 1 1 0 (by
      simp only [map_one, map_zero, one_mul, add_zero]
      calc (AdjoinRoot.root f16Poly ^ 2 + 1) * AdjoinRoot.root f16Poly ^ 3 =
            AdjoinRoot.root f16Poly ^ 4 * AdjoinRoot.root f16Poly +
              AdjoinRoot.root f16Poly ^ 3 := by ring
        _ = AdjoinRoot.root f16Poly ^ 3 + AdjoinRoot.root f16Poly ^ 2 +
              AdjoinRoot.root f16Poly := by rw [h4]; ring)]; simp
  · rw [hα, hβ1]
    have hp : ω ^ 14 * ω ^ 9 = ω ^ 8 := by
      calc ω ^ 14 * ω ^ 9 = ω ^ 15 * ω ^ 8 := by ring
        _ = ω ^ 8 := by rw [h15, one_mul]
    rw [hp, h8, f16Quot_reduce_poly 0 1 0 1 (by
      simp only [map_one, map_zero, one_mul, zero_mul, zero_add, add_zero])]; simp
  · rw [hα, hβ2]
    have hp : ω ^ 14 * ω ^ 3 = ω ^ 2 := by
      calc ω ^ 14 * ω ^ 3 = ω ^ 15 * ω ^ 2 := by ring
        _ = ω ^ 2 := by rw [h15, one_mul]
    rw [hp, f16Quot_reduce_poly 0 1 0 0 (by
      dsimp only [ω]; simp only [map_one, map_zero, one_mul, zero_mul, zero_add, add_zero])]; simp
  · rw [hα, hβ3]
    have hp : ω ^ 14 * ω ^ 6 = ω ^ 4 * ω := by
      calc ω ^ 14 * ω ^ 6 = ω ^ 15 * (ω ^ 4 * ω) := by ring
        _ = ω ^ 4 * ω := by rw [h15, one_mul]
    rw [hp, h4, f16Quot_reduce_poly 0 1 1 0 (by
      simp only [map_one, map_zero, one_mul, zero_mul, zero_add, add_zero]; ring)]; simp

/-- Trace-dual normal basis for $n = 4$ with $\alpha = [x^3 + 1]$ and
$\beta = [x^3 + x^2 + x + 1]$ (Example 5.4). -/
@[expose] noncomputable def dualNormalBasis_n4 : DualNormalBasis 4 F16Quot where
  α := (AdjoinRoot.root f16Poly) ^ 3 + 1
  β := (AdjoinRoot.root f16Poly) ^ 3 + (AdjoinRoot.root f16Poly) ^ 2 + AdjoinRoot.root f16Poly + 1
  hα := (linearIndependent_of_trace (by decide) inVarietyV_f16Quot trace_n4).1
  hβ := (linearIndependent_of_trace (by decide) inVarietyV_f16Quot trace_n4).2
  hdual := dual_of_trace (by decide) inVarietyV_f16Quot trace_n4

@[simp]
theorem dualNormalBasis_n4_α : dualNormalBasis_n4.α = (AdjoinRoot.root f16Poly) ^ 3 + 1 := rfl

@[simp]
theorem dualNormalBasis_n4_β :
    dualNormalBasis_n4.β =
      (AdjoinRoot.root f16Poly) ^ 3 + (AdjoinRoot.root f16Poly) ^ 2 + AdjoinRoot.root f16Poly + 1 :=
  rfl

/-- Explicit meet formula on `F16Quot` (Example 5.4). -/
theorem normalBasisInfOp_n4_eq (x y : F16Quot) :
    normalBasisInfOp 4 ((AdjoinRoot.root f16Poly) ^ 3 + 1)
      ((AdjoinRoot.root f16Poly) ^ 3 + (AdjoinRoot.root f16Poly) ^ 2 +
        AdjoinRoot.root f16Poly + 1) x y =
      x * y ^ 4 + x ^ 4 * y + x ^ 2 * y ^ 4 + x ^ 4 * y ^ 2 +
        x ^ 2 * y ^ 8 + x ^ 8 * y ^ 2 + x ^ 8 * y ^ 8 := by
  set α : F16Quot := (AdjoinRoot.root f16Poly) ^ 3 + 1
  set β : F16Quot :=
    (AdjoinRoot.root f16Poly) ^ 3 + (AdjoinRoot.root f16Poly) ^ 2 + AdjoinRoot.root f16Poly + 1
  set ω : F16Quot := AdjoinRoot.root f16Poly
  obtain ⟨h4, h8, _, _, h15⟩ := f16Quot_pows
  obtain ⟨hα, hβ0, hβ1, hβ2, hβ3⟩ := f16Quot_alpha_beta_pows
  have ht01 : ffTrace 4 (α * β ^ (2 ^ 0) * β ^ (2 ^ 1)) = 0 := by
    change ffTrace 4 (((ω ^ 3 + 1) * (ω ^ 3 + ω ^ 2 + ω + 1) ^ (2 ^ 0)) *
      (ω ^ 3 + ω ^ 2 + ω + 1) ^ (2 ^ 1)) = 0
    rw [hα, hβ0, hβ1]
    have hp : ω ^ 14 * ω ^ 12 * ω ^ 9 = ω ^ 4 * ω := by
      calc ω ^ 14 * ω ^ 12 * ω ^ 9 = ω ^ 15 * (ω ^ 15 * (ω ^ 4 * ω)) := by ring
        _ = ω ^ 4 * ω := by rw [h15, one_mul, one_mul]
    rw [hp, h4, f16Quot_reduce_poly 0 1 1 0 (by
      simp only [map_one, map_zero, one_mul, zero_mul, zero_add, add_zero]; ring)]; simp
  have ht02 : ffTrace 4 (α * β ^ (2 ^ 0) * β ^ (2 ^ 2)) = 1 := by
    change ffTrace 4 (((ω ^ 3 + 1) * (ω ^ 3 + ω ^ 2 + ω + 1) ^ (2 ^ 0)) *
      (ω ^ 3 + ω ^ 2 + ω + 1) ^ (2 ^ 2)) = 1
    rw [hα, hβ0, hβ2]
    have hp : ω ^ 14 * ω ^ 12 * ω ^ 3 = ω ^ 14 := by
      calc ω ^ 14 * ω ^ 12 * ω ^ 3 = ω ^ 15 * ω ^ 14 := by ring
        _ = ω ^ 14 := by rw [h15, one_mul]
    rw [hp, ← hα, f16Quot_reduce_poly 1 0 0 1 (by
      simp only [map_one, map_zero, one_mul, zero_mul, add_zero])]; simp
  have ht03 : ffTrace 4 (α * β ^ (2 ^ 0) * β ^ (2 ^ 3)) = 0 := by
    change ffTrace 4 (((ω ^ 3 + 1) * (ω ^ 3 + ω ^ 2 + ω + 1) ^ (2 ^ 0)) *
      (ω ^ 3 + ω ^ 2 + ω + 1) ^ (2 ^ 3)) = 0
    rw [hα, hβ0, hβ3]
    have hp : ω ^ 14 * ω ^ 12 * ω ^ 6 = ω ^ 2 := by
      calc ω ^ 14 * ω ^ 12 * ω ^ 6 = ω ^ 15 * (ω ^ 15 * ω ^ 2) := by ring
        _ = ω ^ 2 := by rw [h15, one_mul, one_mul]
    rw [hp, f16Quot_reduce_poly 0 1 0 0 (by
      dsimp only [ω]; simp only [map_one, map_zero, one_mul, zero_mul, zero_add, add_zero])]; simp
  have ht12 : ffTrace 4 (α * β ^ (2 ^ 1) * β ^ (2 ^ 2)) = 1 := by
    change ffTrace 4 (((ω ^ 3 + 1) * (ω ^ 3 + ω ^ 2 + ω + 1) ^ (2 ^ 1)) *
      (ω ^ 3 + ω ^ 2 + ω + 1) ^ (2 ^ 2)) = 1
    rw [hα, hβ1, hβ2]
    have hp : ω ^ 14 * ω ^ 9 * ω ^ 3 = ω ^ 8 * ω ^ 3 := by
      calc ω ^ 14 * ω ^ 9 * ω ^ 3 = ω ^ 15 * (ω ^ 8 * ω ^ 3) := by ring
        _ = ω ^ 8 * ω ^ 3 := by rw [h15, one_mul]
    rw [hp, h8, f16Quot_reduce_poly 1 1 1 0 (by
      simp only [map_one, map_zero, one_mul, add_zero]
      calc (AdjoinRoot.root f16Poly ^ 2 + 1) * AdjoinRoot.root f16Poly ^ 3 =
            AdjoinRoot.root f16Poly ^ 4 * AdjoinRoot.root f16Poly +
              AdjoinRoot.root f16Poly ^ 3 := by ring
        _ = AdjoinRoot.root f16Poly ^ 3 + AdjoinRoot.root f16Poly ^ 2 +
              AdjoinRoot.root f16Poly := by rw [h4]; ring)]; simp
  have ht13 : ffTrace 4 (α * β ^ (2 ^ 1) * β ^ (2 ^ 3)) = 1 := by
    change ffTrace 4 (((ω ^ 3 + 1) * (ω ^ 3 + ω ^ 2 + ω + 1) ^ (2 ^ 1)) *
      (ω ^ 3 + ω ^ 2 + ω + 1) ^ (2 ^ 3)) = 1
    rw [hα, hβ1, hβ3]
    have hp : ω ^ 14 * ω ^ 9 * ω ^ 6 = ω ^ 14 := by
      calc ω ^ 14 * ω ^ 9 * ω ^ 6 = ω ^ 15 * ω ^ 14 := by ring
        _ = ω ^ 14 := by rw [h15, one_mul]
    rw [hp, ← hα, f16Quot_reduce_poly 1 0 0 1 (by
      simp only [map_one, map_zero, one_mul, zero_mul, add_zero])]; simp
  have ht23 : ffTrace 4 (α * β ^ (2 ^ 2) * β ^ (2 ^ 3)) = 0 := by
    change ffTrace 4 (((ω ^ 3 + 1) * (ω ^ 3 + ω ^ 2 + ω + 1) ^ (2 ^ 2)) *
      (ω ^ 3 + ω ^ 2 + ω + 1) ^ (2 ^ 3)) = 0
    rw [hα, hβ2, hβ3]
    have hp : ω ^ 14 * ω ^ 3 * ω ^ 6 = ω ^ 8 := by
      calc ω ^ 14 * ω ^ 3 * ω ^ 6 = ω ^ 15 * ω ^ 8 := by ring
        _ = ω ^ 8 := by rw [h15, one_mul]
    rw [hp, h8, f16Quot_reduce_poly 0 1 0 1 (by
      simp only [map_one, map_zero, one_mul, zero_mul, zero_add, add_zero])]; simp
  have h := normalBasisInfOp_eq_diag_add_upper (by decide) inVarietyV_f16Quot dualNormalBasis_n4 x y
  simp only [dualNormalBasis_n4_α, dualNormalBasis_n4_β] at h
  rw [h]
  have hioo0 : Finset.Ioo 0 4 = {1, 2, 3} := by decide
  have hioo1 : Finset.Ioo 1 4 = {2, 3} := by decide
  have hioo2 : Finset.Ioo 2 4 = {3} := by decide
  have hioo3 : Finset.Ioo 3 4 = ∅ := by decide
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, hioo0, hioo1, hioo2, hioo3,
    Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3} : Finset ℕ)),
    Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3} : Finset ℕ)),
    Finset.sum_singleton, Finset.sum_empty, add_zero]
  rw [ht01, ht02, ht03, ht12, ht13, ht23]; norm_num; ring

/-- Derived meet operation for $\mathcal{V}_4$ (Example 5.4). -/
@[expose] def infOp4 {R : Type*} [Ring R] (x y : R) : R :=
  x * y ^ 4 + x ^ 4 * y + x ^ 2 * y ^ 4 + x ^ 4 * y ^ 2 +
    x ^ 2 * y ^ 8 + x ^ 8 * y ^ 2 + x ^ 8 * y ^ 8

theorem infOp4_def {R : Type*} [Ring R] :
    infOp4 (R := R) = fun x y ↦
      x * y ^ 4 + x ^ 4 * y + x ^ 2 * y ^ 4 + x ^ 4 * y ^ 2 +
        x ^ 2 * y ^ 8 + x ^ 8 * y ^ 2 + x ^ 8 * y ^ 8 := rfl

@[simp] theorem infOp4_apply {R : Type*} [Ring R] (x y : R) :
    infOp4 x y = x * y ^ 4 + x ^ 4 * y + x ^ 2 * y ^ 4 + x ^ 4 * y ^ 2 +
      x ^ 2 * y ^ 8 + x ^ 8 * y ^ 2 + x ^ 8 * y ^ 8 := rfl

/-- Derived `BooleanAlgebra` structure on any ring $R \in \mathcal{V}_4$ (Example 5.4). -/
@[instance_reducible]
noncomputable def booleanAlgebra_varietyV4 {R : Type*} [CommRing R] (hV : InVarietyV 4 R) :
    BooleanAlgebra R :=
  have h := lift_inf_laws_of_adjoinRoot (by decide) fintype_card_f16Quot dualNormalBasis_n4
    infOp4 (fun x y ↦ by
      rw [dualNormalBasis_n4_α, dualNormalBasis_n4_β]; exact (normalBasisInfOp_n4_eq x y).symm)
    hV infOp4 (fun g x y ↦ by simp [infOp4_apply, map_add, map_mul, map_pow])
  derivedBooleanAlgebra hV.1 infOp4 h.1 h.2.1 h.2.2.1
    (fun a b c ↦ by
      have ha2 : (a + b) ^ 2 = a ^ 2 + b ^ 2 := by
        simpa using add_pow_two_pow_of_isCharTwo hV.1 a b 1
      have ha4 : (a + b) ^ 4 = a ^ 4 + b ^ 4 := by
        simpa using add_pow_two_pow_of_isCharTwo hV.1 a b 2
      have ha8 : (a + b) ^ 8 = a ^ 8 + b ^ 8 := by
        simpa using add_pow_two_pow_of_isCharTwo hV.1 a b 3
      simp only [infOp4_apply, ha2, ha4, ha8]; ring) h.2.2.2

end Example54

section Example55

/-- Defining polynomial `x^5 + x^2 + 1` of $\mathbb{F}_{32} \cong \mathbb{Z}_2[x]/(x^5 + x^2 + 1)$
(Example 5.5). -/
@[expose] noncomputable def f32Poly : Polynomial (ZMod 2) := Polynomial.X ^ 5 + Polynomial.X ^ 2 + 1

/-- Quotient field $\mathbb{F}_{32} \cong \mathbb{Z}_2[x]/(x^5 + x^2 + 1)$ (Example 5.5). -/
abbrev F32Quot := AdjoinRoot f32Poly

private theorem natDegree_f32Poly : f32Poly.natDegree = 5 := by unfold f32Poly; compute_degree!
theorem monic_f32Poly : f32Poly.Monic := by unfold f32Poly; monicity!

theorem irreducible_f32Poly : Irreducible f32Poly := by
  refine Polynomial.Monic.irreducible_of_degree_le_five_of_not_isRoot_of_not_quadratic_dvd
    monic_f32Poly ?_ (fun x hx ↦ ?_) (fun a b hdvd ↦ ?_)
  · rw [natDegree_f32Poly]; decide
  · rcases zmod2_eq_zero_or_one x with rfl | rfl
    · simp [f32Poly, Polynomial.IsRoot] at hx
    · simp only [f32Poly, Polynomial.IsRoot, Polynomial.eval_add, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_one] at hx
      exact absurd hx (by decide)
  · rcases zmod2_eq_zero_or_one a with rfl | rfl <;> rcases zmod2_eq_zero_or_one b with rfl | rfl
    · have hev := congrArg (Polynomial.eval 0) hdvd.choose_spec; simp [f32Poly] at hev
    · have hev := congrArg (Polynomial.eval 1) hdvd.choose_spec
      simp only [f32Poly, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_one] at hev
      change (1 : ZMod 2) = 0 * _ at hev
      rw [zero_mul] at hev; exact one_ne_zero hev
    · have hev := congrArg (Polynomial.eval 0) hdvd.choose_spec; simp [f32Poly] at hev
    · have h2p := poly_zmod2_two_eq_zero
      have hdecomp :
          f32Poly = (Polynomial.X ^ 2 + Polynomial.C 1 * Polynomial.X + Polynomial.C 1) *
            (Polynomial.X ^ 3 + Polynomial.X ^ 2) + 1 := by
        simp only [f32Poly, map_one, one_mul]
        linear_combination -(Polynomial.X ^ 4 + Polynomial.X ^ 3) * h2p
      rw [hdecomp, dvd_add_right (dvd_mul_right _ _)] at hdvd
      have hdeg := Polynomial.natDegree_le_of_dvd hdvd one_ne_zero
      rw [Polynomial.natDegree_one] at hdeg
      have hqdeg :
          (Polynomial.X ^ 2 + Polynomial.C (1 : ZMod 2) * Polynomial.X + Polynomial.C 1).natDegree =
            2 := by simp only [map_one, one_mul]; compute_degree!
      omega

instance instFactIrreducibleF32Poly : Fact (Irreducible f32Poly) := ⟨irreducible_f32Poly⟩

noncomputable instance instFintypeF32Quot : Fintype F32Quot :=
  let _ : Finite F32Quot :=
    Finite.of_equiv _ (AdjoinRoot.powerBasis' monic_f32Poly).basis.repr.toEquiv.symm
  Fintype.ofFinite F32Quot

theorem fintype_card_f32Quot : Fintype.card F32Quot = 2 ^ 5 := by
  rw [card_adjoinRoot_eq monic_f32Poly, natDegree_f32Poly]

theorem inVarietyV_f32Quot : InVarietyV 5 F32Quot :=
  inVarietyV_of_fintype_card (by decide) fintype_card_f32Quot

private theorem root_f32Poly_pow5 :
    (AdjoinRoot.root f32Poly) ^ 5 = (AdjoinRoot.root f32Poly) ^ 2 + 1 := by
  have h0 : AdjoinRoot.mk f32Poly (Polynomial.X ^ 5 + Polynomial.X ^ 2 + 1) = 0 :=
    AdjoinRoot.mk_self
  rw [RingHom.map_add, RingHom.map_add, RingHom.map_pow, RingHom.map_pow, RingHom.map_one,
    AdjoinRoot.mk_X] at h0
  rw [← add_eq_zero_iff_eq_of_isCharTwo inVarietyV_f32Quot.1]
  simpa [add_assoc] using h0

private theorem f32Quot_pows_low :
    (AdjoinRoot.root f32Poly) ^ 5 = (AdjoinRoot.root f32Poly) ^ 2 + 1 ∧
    (AdjoinRoot.root f32Poly) ^ 6 = (AdjoinRoot.root f32Poly) ^ 3 + AdjoinRoot.root f32Poly ∧
    (AdjoinRoot.root f32Poly) ^ 7 = (AdjoinRoot.root f32Poly) ^ 4 + (AdjoinRoot.root f32Poly) ^ 2 ∧
    (AdjoinRoot.root f32Poly) ^ 8 =
      (AdjoinRoot.root f32Poly) ^ 3 + (AdjoinRoot.root f32Poly) ^ 2 + 1 ∧
    (AdjoinRoot.root f32Poly) ^ 9 =
      (AdjoinRoot.root f32Poly) ^ 4 + (AdjoinRoot.root f32Poly) ^ 3 + AdjoinRoot.root f32Poly ∧
    (AdjoinRoot.root f32Poly) ^ 10 = (AdjoinRoot.root f32Poly) ^ 4 + 1 := by
  set ω : F32Quot := AdjoinRoot.root f32Poly
  have hchar := inVarietyV_f32Quot.1
  have h5 : ω ^ 5 = ω ^ 2 + 1 := root_f32Poly_pow5
  have h6 : ω ^ 6 = ω ^ 3 + ω := by calc ω ^ 6 = ω ^ 5 * ω := by ring
    _ = ω ^ 3 + ω := by rw [h5]; ring
  have h7 : ω ^ 7 = ω ^ 4 + ω ^ 2 := by calc ω ^ 7 = ω ^ 6 * ω := by ring
    _ = ω ^ 4 + ω ^ 2 := by rw [h6]; ring
  have h8 : ω ^ 8 = ω ^ 3 + ω ^ 2 + 1 := by calc ω ^ 8 = ω ^ 7 * ω := by ring
    _ = ω ^ 5 + ω ^ 3 := by rw [h7]; ring
    _ = ω ^ 3 + ω ^ 2 + 1 := by rw [h5]; ring
  have h9 : ω ^ 9 = ω ^ 4 + ω ^ 3 + ω := by calc ω ^ 9 = ω ^ 8 * ω := by ring
    _ = ω ^ 4 + ω ^ 3 + ω := by rw [h8]; ring
  have h10 : ω ^ 10 = ω ^ 4 + 1 := by calc ω ^ 10 = (ω ^ 5) ^ 2 := by ring
    _ = (ω ^ 2 + 1) ^ 2 := by rw [h5]
    _ = ω ^ 4 + 1 := by dsimp only [ω]; ring_nf; simp only [mul_two_eq_zero hchar, add_zero]
  exact ⟨h5, h6, h7, h8, h9, h10⟩

private theorem f32Quot_pows_high :
    (AdjoinRoot.root f32Poly) ^ 12 =
      (AdjoinRoot.root f32Poly) ^ 3 + (AdjoinRoot.root f32Poly) ^ 2 + AdjoinRoot.root f32Poly ∧
    (AdjoinRoot.root f32Poly) ^ 14 =
      (AdjoinRoot.root f32Poly) ^ 4 + (AdjoinRoot.root f32Poly) ^ 3 +
        (AdjoinRoot.root f32Poly) ^ 2 + 1 ∧
    (AdjoinRoot.root f32Poly) ^ 15 =
      (AdjoinRoot.root f32Poly) ^ 4 + (AdjoinRoot.root f32Poly) ^ 3 +
        (AdjoinRoot.root f32Poly) ^ 2 + AdjoinRoot.root f32Poly + 1 ∧
    (AdjoinRoot.root f32Poly) ^ 16 =
      (AdjoinRoot.root f32Poly) ^ 4 + (AdjoinRoot.root f32Poly) ^ 3 +
        AdjoinRoot.root f32Poly + 1 ∧
    (AdjoinRoot.root f32Poly) ^ 17 =
      (AdjoinRoot.root f32Poly) ^ 4 + AdjoinRoot.root f32Poly + 1 ∧
    (AdjoinRoot.root f32Poly) ^ 18 = AdjoinRoot.root f32Poly + 1 ∧
    (AdjoinRoot.root f32Poly) ^ 20 =
      (AdjoinRoot.root f32Poly) ^ 3 + (AdjoinRoot.root f32Poly) ^ 2 ∧
    (AdjoinRoot.root f32Poly) ^ 23 =
      (AdjoinRoot.root f32Poly) ^ 3 + (AdjoinRoot.root f32Poly) ^ 2 +
        AdjoinRoot.root f32Poly + 1 ∧
    (AdjoinRoot.root f32Poly) ^ 25 =
      (AdjoinRoot.root f32Poly) ^ 4 + (AdjoinRoot.root f32Poly) ^ 3 + 1 ∧
    (AdjoinRoot.root f32Poly) ^ 27 =
      (AdjoinRoot.root f32Poly) ^ 3 + AdjoinRoot.root f32Poly + 1 ∧
    (AdjoinRoot.root f32Poly) ^ 28 =
      (AdjoinRoot.root f32Poly) ^ 4 + (AdjoinRoot.root f32Poly) ^ 2 + AdjoinRoot.root f32Poly ∧
    (AdjoinRoot.root f32Poly) ^ 31 = 1 := by
  set ω : F32Quot := AdjoinRoot.root f32Poly
  have hchar := inVarietyV_f32Quot.1
  obtain ⟨h5, h6, h7, h8, _, h10⟩ := f32Quot_pows_low
  have h12 : ω ^ 12 = ω ^ 3 + ω ^ 2 + ω := by calc ω ^ 12 = ω ^ 10 * ω ^ 2 := by ring
    _ = ω ^ 6 + ω ^ 2 := by rw [h10]; ring
    _ = ω ^ 3 + ω ^ 2 + ω := by rw [h6]; ring
  have h14 : ω ^ 14 = ω ^ 4 + ω ^ 3 + ω ^ 2 + 1 := by calc ω ^ 14 = ω ^ 10 * ω ^ 4 := by ring
    _ = ω ^ 8 + ω ^ 4 := by rw [h10]; ring
    _ = ω ^ 4 + ω ^ 3 + ω ^ 2 + 1 := by rw [h8]; ring
  have h15 : ω ^ 15 = ω ^ 4 + ω ^ 3 + ω ^ 2 + ω + 1 := by calc ω ^ 15 = ω ^ 14 * ω := by ring
    _ = ω ^ 5 + ω ^ 4 + ω ^ 3 + ω := by rw [h14]; ring
    _ = ω ^ 4 + ω ^ 3 + ω ^ 2 + ω + 1 := by rw [h5]; ring
  have h16 : ω ^ 16 = ω ^ 4 + ω ^ 3 + ω + 1 := by calc ω ^ 16 = ω ^ 15 * ω := by ring
    _ = ω ^ 5 + ω ^ 4 + ω ^ 3 + ω ^ 2 + ω := by rw [h15]; ring
    _ = ω ^ 4 + ω ^ 3 + ω + 1 := by
      rw [h5]; dsimp only [ω]; ring_nf; simp only [mul_two_eq_zero hchar, add_zero]
  have h17 : ω ^ 17 = ω ^ 4 + ω + 1 := by calc ω ^ 17 = ω ^ 16 * ω := by ring
    _ = ω ^ 5 + ω ^ 4 + ω ^ 2 + ω := by rw [h16]; ring
    _ = ω ^ 4 + ω + 1 := by
      rw [h5]; dsimp only [ω]; ring_nf; simp only [mul_two_eq_zero hchar, add_zero]
  have h18 : ω ^ 18 = ω + 1 := by calc ω ^ 18 = ω ^ 17 * ω := by ring
    _ = ω ^ 5 + ω ^ 2 + ω := by rw [h17]; ring
    _ = ω + 1 := by
      rw [h5]; dsimp only [ω]; ring_nf; simp only [mul_two_eq_zero hchar, add_zero]
  have h20 : ω ^ 20 = ω ^ 3 + ω ^ 2 := by calc ω ^ 20 = (ω ^ 10) ^ 2 := by ring
    _ = (ω ^ 4 + 1) ^ 2 := by rw [h10]
    _ = ω ^ 8 + 1 := by dsimp only [ω]; ring_nf; simp only [mul_two_eq_zero hchar, add_zero]
    _ = ω ^ 3 + ω ^ 2 := by
      dsimp only [ω]; rw [h8]; ring_nf; simp only [two_eq_zero_of_isCharTwo hchar, zero_add]
  have h23 : ω ^ 23 = ω ^ 3 + ω ^ 2 + ω + 1 := by calc ω ^ 23 = ω ^ 20 * ω ^ 3 := by ring
    _ = ω ^ 6 + ω ^ 5 := by rw [h20]; ring
    _ = ω ^ 3 + ω ^ 2 + ω + 1 := by rw [h6, h5]; ring
  have h25 : ω ^ 25 = ω ^ 4 + ω ^ 3 + 1 := by calc ω ^ 25 = ω ^ 20 * ω ^ 5 := by ring
    _ = ω ^ 8 + ω ^ 7 := by rw [h20]; ring
    _ = ω ^ 4 + ω ^ 3 + 1 := by
      dsimp only [ω]; rw [h8, h7]; ring_nf; simp only [mul_two_eq_zero hchar, add_zero]
  have h27 : ω ^ 27 = ω ^ 3 + ω + 1 := by calc ω ^ 27 = ω ^ 25 * ω ^ 2 := by ring
    _ = ω ^ 6 + ω ^ 5 + ω ^ 2 := by rw [h25]; ring
    _ = ω ^ 3 + ω + 1 := by
      rw [h6, h5]; dsimp only [ω]; ring_nf; simp only [mul_two_eq_zero hchar, add_zero]
  have h28 : ω ^ 28 = ω ^ 4 + ω ^ 2 + ω := by calc ω ^ 28 = ω ^ 27 * ω := by ring
    _ = ω ^ 4 + ω ^ 2 + ω := by rw [h27]; ring
  have h31 : ω ^ 31 = 1 := by calc ω ^ 31 = ω ^ 28 * ω ^ 3 := by ring
    _ = ω ^ 7 + ω ^ 5 + ω ^ 4 := by rw [h28]; ring
    _ = 1 := by
      rw [h7, h5]; dsimp only [ω]; ring_nf; simp only [mul_two_eq_zero hchar, add_zero]
  exact ⟨h12, h14, h15, h16, h17, h18, h20, h23, h25, h27, h28, h31⟩

private theorem ffTrace_f32Quot_poly (a b c d e : ZMod 2) :
    ffTrace 5 (algebraMap (ZMod 2) F32Quot a * (AdjoinRoot.root f32Poly) ^ 4 +
      algebraMap (ZMod 2) F32Quot b * (AdjoinRoot.root f32Poly) ^ 3 +
      algebraMap (ZMod 2) F32Quot c * (AdjoinRoot.root f32Poly) ^ 2 +
      algebraMap (ZMod 2) F32Quot d * AdjoinRoot.root f32Poly +
      algebraMap (ZMod 2) F32Quot e) =
      algebraMap (ZMod 2) F32Quot b + algebraMap (ZMod 2) F32Quot e := by
  set ω : F32Quot := AdjoinRoot.root f32Poly
  have hchar := inVarietyV_f32Quot.1
  obtain ⟨_, h6, _, h8, _, _⟩ := f32Quot_pows_low
  obtain ⟨h12, _, _, h16, h17, _, _, h23, _, _, _, h31⟩ := f32Quot_pows_high
  have htr1 : ffTrace 5 (1 : F32Quot) = 1 := by
    simp only [ffTrace_apply, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, one_pow]
    calc (1 : F32Quot) + 1 + 1 + 1 + 1 = 2 * 2 + 1 := by ring
      _ = 1 := by rw [two_eq_zero_of_isCharTwo hchar, zero_mul, zero_add]
  have htrω : ffTrace 5 ω = 0 := by
    simp only [ffTrace_apply, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero,
      pow_one]
    change ω + ω ^ 2 + ω ^ 4 + ω ^ 8 + ω ^ 16 = 0
    rw [h8, h16]; dsimp only [ω]; ring_nf
    simp only [two_eq_zero_of_isCharTwo hchar, mul_zero, add_zero]
  have htrω2 : ffTrace 5 (ω ^ 2) = 0 := by
    rw [← ffTrace_pow_two inVarietyV_f32Quot ω] at htrω; exact htrω
  have htrω4 : ffTrace 5 (ω ^ 4) = 0 := by
    rw [← ffTrace_pow_two inVarietyV_f32Quot (ω ^ 2)] at htrω2
    simpa [← pow_mul] using htrω2
  have htrω3 : ffTrace 5 (ω ^ 3) = 1 := by
    simp only [ffTrace_apply, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero,
      pow_one]
    have hp1 : (ω ^ 3) ^ 2 = ω ^ 6 := by ring
    have hp2 : (ω ^ 3) ^ (2 ^ 2) = ω ^ 12 := by ring
    have hp3 : (ω ^ 3) ^ (2 ^ 3) = ω ^ 23 * ω := by ring
    have hp4 : (ω ^ 3) ^ (2 ^ 4) = ω ^ 31 * ω ^ 17 := by ring
    rw [hp1, hp2, hp3, hp4, h31, one_mul, h6, h12, h23, h17]
    calc ω ^ 3 + (ω ^ 3 + ω) + (ω ^ 3 + ω ^ 2 + ω) +
          (ω ^ 3 + ω ^ 2 + ω + 1) * ω + (ω ^ 4 + ω + 1) =
          2 * (ω ^ 4 + 2 * ω ^ 3 + ω ^ 2 + 2 * ω) + 1 := by ring
      _ = 1 := by rw [two_eq_zero_of_isCharTwo hchar, zero_mul, zero_add]
  rw [ffTrace_add hchar, ffTrace_add hchar, ffTrace_add hchar, ffTrace_add hchar]
  have ha : ffTrace 5 (algebraMap (ZMod 2) F32Quot a * ω ^ 4) = 0 := by
    rcases zmod2_eq_zero_or_one a with rfl | rfl
    · simp only [map_zero, zero_mul, ffTrace_zero]
    · simp only [map_one, one_mul, htrω4]
  have hb : ffTrace 5 (algebraMap (ZMod 2) F32Quot b * ω ^ 3) = algebraMap (ZMod 2) F32Quot b := by
    rcases zmod2_eq_zero_or_one b with rfl | rfl
    · simp only [map_zero, zero_mul, ffTrace_zero]
    · simp only [map_one, one_mul, htrω3]
  have hc : ffTrace 5 (algebraMap (ZMod 2) F32Quot c * ω ^ 2) = 0 := by
    rcases zmod2_eq_zero_or_one c with rfl | rfl
    · simp only [map_zero, zero_mul, ffTrace_zero]
    · simp only [map_one, one_mul, htrω2]
  have hd : ffTrace 5 (algebraMap (ZMod 2) F32Quot d * ω) = 0 := by
    rcases zmod2_eq_zero_or_one d with rfl | rfl
    · simp only [map_zero, zero_mul, ffTrace_zero]
    · simp only [map_one, one_mul, htrω]
  have he : ffTrace 5 (algebraMap (ZMod 2) F32Quot e) = algebraMap (ZMod 2) F32Quot e := by
    rcases zmod2_eq_zero_or_one e with rfl | rfl
    · simp only [map_zero, ffTrace_zero]
    · simp only [map_one, htr1]
  rw [ha, hb, hc, hd, he, zero_add, add_zero, add_zero]

private theorem f32Quot_reduce_poly {x : F32Quot} (a b c d e : ZMod 2)
    (hx : x = algebraMap (ZMod 2) F32Quot a * (AdjoinRoot.root f32Poly) ^ 4 +
      algebraMap (ZMod 2) F32Quot b * (AdjoinRoot.root f32Poly) ^ 3 +
      algebraMap (ZMod 2) F32Quot c * (AdjoinRoot.root f32Poly) ^ 2 +
      algebraMap (ZMod 2) F32Quot d * AdjoinRoot.root f32Poly +
      algebraMap (ZMod 2) F32Quot e) :
    ffTrace 5 x = algebraMap (ZMod 2) F32Quot b + algebraMap (ZMod 2) F32Quot e := by
  rw [hx]; exact ffTrace_f32Quot_poly a b c d e

private theorem f32Quot_alpha_pows :
    (AdjoinRoot.root f32Poly + 1) ^ (2 ^ 0) = (AdjoinRoot.root f32Poly) ^ 18 ∧
    (AdjoinRoot.root f32Poly + 1) ^ (2 ^ 1) = (AdjoinRoot.root f32Poly) ^ 5 ∧
    (AdjoinRoot.root f32Poly + 1) ^ (2 ^ 2) = (AdjoinRoot.root f32Poly) ^ 10 ∧
    (AdjoinRoot.root f32Poly + 1) ^ (2 ^ 3) = (AdjoinRoot.root f32Poly) ^ 20 ∧
    (AdjoinRoot.root f32Poly + 1) ^ (2 ^ 4) = (AdjoinRoot.root f32Poly) ^ 9 := by
  set ω : F32Quot := AdjoinRoot.root f32Poly
  have hchar := inVarietyV_f32Quot.1
  obtain ⟨h5, _, _, _, _, _⟩ := f32Quot_pows_low
  obtain ⟨_, _, _, _, _, h18, _, _, _, _, _, h31⟩ := f32Quot_pows_high
  have h1 : (ω + 1) ^ (2 ^ 0) = ω ^ 18 := by rw [pow_zero, pow_one, h18]
  have h2p : (ω + 1) ^ (2 ^ 1) = ω ^ 5 := by
    rw [h5]; dsimp only [ω]; ring_nf; simp only [mul_two_eq_zero hchar, add_zero]
  have h4p : (ω + 1) ^ (2 ^ 2) = ω ^ 10 := by
    calc (ω + 1) ^ (2 ^ 2) = ((ω + 1) ^ (2 ^ 1)) ^ 2 := by ring
      _ = ω ^ 10 := by rw [h2p]; ring
  have h8p : (ω + 1) ^ (2 ^ 3) = ω ^ 20 := by
    calc (ω + 1) ^ (2 ^ 3) = ((ω + 1) ^ (2 ^ 2)) ^ 2 := by ring
      _ = ω ^ 20 := by rw [h4p]; ring
  have h16p : (ω + 1) ^ (2 ^ 4) = ω ^ 9 := by
    calc (ω + 1) ^ (2 ^ 4) = ((ω + 1) ^ (2 ^ 3)) ^ 2 := by ring
      _ = ω ^ 31 * ω ^ 9 := by rw [h8p]; ring
      _ = ω ^ 9 := by rw [h31, one_mul]
  exact ⟨h1, h2p, h4p, h8p, h16p⟩

theorem trace_n5 (k : Fin 5) :
    ffTrace 5 ((AdjoinRoot.root f32Poly + 1) * (AdjoinRoot.root f32Poly + 1) ^ (2 ^ (k : ℕ))) =
      if (k : ℕ) = 0 then 1 else 0 := by
  set ω : F32Quot := AdjoinRoot.root f32Poly
  obtain ⟨h5, _, h7, _, _, _⟩ := f32Quot_pows_low
  obtain ⟨_, _, _, _, _, h18, _, h23, _, h27, h28, h31⟩ := f32Quot_pows_high
  obtain ⟨h1, h2p, h4p, h8p, h16p⟩ := f32Quot_alpha_pows
  have h0 : ω + 1 = ω ^ 18 := h18.symm
  fin_cases k
  · rw [h1, h0]
    have hp : ω ^ 18 * ω ^ 18 = ω ^ 5 := by
      calc ω ^ 18 * ω ^ 18 = ω ^ 31 * ω ^ 5 := by ring
        _ = ω ^ 5 := by rw [h31, one_mul]
    rw [hp, h5, f32Quot_reduce_poly 0 0 1 0 1 (by
      simp only [map_one, map_zero, one_mul, zero_mul, zero_add, add_zero])]; simp
  · rw [h2p, h0]
    have hp : ω ^ 18 * ω ^ 5 = ω ^ 23 := by ring
    rw [hp, h23, f32Quot_reduce_poly 0 1 1 1 1 (by
      simp only [map_one, map_zero, one_mul, zero_mul, zero_add])]
    rw [map_one, inVarietyV_f32Quot.1 1]; simp
  · rw [h4p, h0]
    have hp : ω ^ 18 * ω ^ 10 = ω ^ 28 := by ring
    rw [hp, h28, f32Quot_reduce_poly 1 0 1 1 0 (by
      simp only [map_one, map_zero, one_mul, zero_mul, add_zero])]; simp
  · rw [h8p, h0]
    have hp : ω ^ 18 * ω ^ 20 = ω ^ 7 := by
      calc ω ^ 18 * ω ^ 20 = ω ^ 31 * ω ^ 7 := by ring
        _ = ω ^ 7 := by rw [h31, one_mul]
    rw [hp, h7, f32Quot_reduce_poly 1 0 1 0 0 (by
      simp only [map_one, map_zero, one_mul, zero_mul, add_zero])]; simp
  · rw [h16p, h0]
    have hp : ω ^ 18 * ω ^ 9 = ω ^ 27 := by ring
    rw [hp, h27, f32Quot_reduce_poly 0 1 0 1 1 (by
      simp only [map_one, map_zero, one_mul, zero_mul, zero_add, add_zero])]
    rw [map_one, inVarietyV_f32Quot.1 1]; simp

/-- Trace-dual normal basis for $n = 5$ with $\alpha = \beta = [x + 1]$ (Example 5.5). -/
@[expose] noncomputable def dualNormalBasis_n5 : DualNormalBasis 5 F32Quot where
  α := AdjoinRoot.root f32Poly + 1
  β := AdjoinRoot.root f32Poly + 1
  hα := (linearIndependent_of_trace (by decide) inVarietyV_f32Quot trace_n5).1
  hβ := (linearIndependent_of_trace (by decide) inVarietyV_f32Quot trace_n5).2
  hdual := dual_of_trace (by decide) inVarietyV_f32Quot trace_n5

@[simp] theorem dualNormalBasis_n5_α : dualNormalBasis_n5.α = AdjoinRoot.root f32Poly + 1 := rfl
@[simp] theorem dualNormalBasis_n5_β : dualNormalBasis_n5.β = AdjoinRoot.root f32Poly + 1 := rfl

/-- Explicit meet formula on `F32Quot` (Example 5.5). -/
theorem normalBasisInfOp_n5_eq (x y : F32Quot) :
    normalBasisInfOp 5 (AdjoinRoot.root f32Poly + 1) (AdjoinRoot.root f32Poly + 1) x y =
      x * y ^ 2 + x ^ 2 * y + x ^ 2 * y ^ 8 + x ^ 8 * y ^ 2 + x ^ 4 * y ^ 8 +
        x ^ 8 * y ^ 4 + x ^ 4 * y ^ 16 + x ^ 16 * y ^ 4 + x ^ 16 * y ^ 16 := by
  set α : F32Quot := AdjoinRoot.root f32Poly + 1
  set ω : F32Quot := AdjoinRoot.root f32Poly
  obtain ⟨_, h6, _, _, _, h10⟩ := f32Quot_pows_low
  obtain ⟨h12, h14, h15, h16, h17, h18, _, _, h25, _, _, h31⟩ := f32Quot_pows_high
  obtain ⟨hα1, hα2, hα4, hα8, hα16⟩ := f32Quot_alpha_pows
  have hα0 : α = ω ^ 18 := h18.symm
  have ht01 : ffTrace 5 (α * α ^ (2 ^ 0) * α ^ (2 ^ 1)) = 1 := by
    change ffTrace 5 (α * (ω + 1) ^ (2 ^ 0) * (ω + 1) ^ (2 ^ 1)) = 1
    rw [hα0, hα1, hα2]
    have hp : ω ^ 18 * ω ^ 18 * ω ^ 5 = ω ^ 10 := by
      calc ω ^ 18 * ω ^ 18 * ω ^ 5 = ω ^ 31 * ω ^ 10 := by ring
        _ = ω ^ 10 := by rw [h31, one_mul]
    rw [hp, h10, f32Quot_reduce_poly 1 0 0 0 1 (by
      simp only [map_one, map_zero, one_mul, zero_mul, add_zero])]; simp
  have ht02 : ffTrace 5 (α * α ^ (2 ^ 0) * α ^ (2 ^ 2)) = 0 := by
    change ffTrace 5 (α * (ω + 1) ^ (2 ^ 0) * (ω + 1) ^ (2 ^ 2)) = 0
    rw [hα0, hα1, hα4]
    have hp : ω ^ 18 * ω ^ 18 * ω ^ 10 = ω ^ 15 := by
      calc ω ^ 18 * ω ^ 18 * ω ^ 10 = ω ^ 31 * ω ^ 15 := by ring
        _ = ω ^ 15 := by rw [h31, one_mul]
    rw [hp, h15, f32Quot_reduce_poly 1 1 1 1 1 (by simp only [map_one, one_mul]),
      map_one, inVarietyV_f32Quot.1 1]
  have ht03 : ffTrace 5 (α * α ^ (2 ^ 0) * α ^ (2 ^ 3)) = 0 := by
    change ffTrace 5 (α * (ω + 1) ^ (2 ^ 0) * (ω + 1) ^ (2 ^ 3)) = 0
    rw [hα0, hα1, hα8]
    have hp : ω ^ 18 * ω ^ 18 * ω ^ 20 = ω ^ 25 := by
      calc ω ^ 18 * ω ^ 18 * ω ^ 20 = ω ^ 31 * ω ^ 25 := by ring
        _ = ω ^ 25 := by rw [h31, one_mul]
    rw [hp, h25, f32Quot_reduce_poly 1 1 0 0 1 (by
      simp only [map_one, map_zero, one_mul, zero_mul, add_zero]),
      map_one, inVarietyV_f32Quot.1 1]
  have ht04 : ffTrace 5 (α * α ^ (2 ^ 0) * α ^ (2 ^ 4)) = 0 := by
    change ffTrace 5 (α * (ω + 1) ^ (2 ^ 0) * (ω + 1) ^ (2 ^ 4)) = 0
    rw [hα0, hα1, hα16]
    have hp : ω ^ 18 * ω ^ 18 * ω ^ 9 = ω ^ 14 := by
      calc ω ^ 18 * ω ^ 18 * ω ^ 9 = ω ^ 31 * ω ^ 14 := by ring
        _ = ω ^ 14 := by rw [h31, one_mul]
    rw [hp, h14, f32Quot_reduce_poly 1 1 1 0 1 (by
      simp only [map_one, map_zero, one_mul, zero_mul, add_zero]),
      map_one, inVarietyV_f32Quot.1 1]
  have ht12 : ffTrace 5 (α * α ^ (2 ^ 1) * α ^ (2 ^ 2)) = 0 := by
    change ffTrace 5 (α * (ω + 1) ^ (2 ^ 1) * (ω + 1) ^ (2 ^ 2)) = 0
    rw [hα0, hα2, hα4]
    have hp : ω ^ 18 * ω ^ 5 * ω ^ 10 = ω ^ 2 := by
      calc ω ^ 18 * ω ^ 5 * ω ^ 10 = ω ^ 31 * ω ^ 2 := by ring
        _ = ω ^ 2 := by rw [h31, one_mul]
    rw [hp, f32Quot_reduce_poly 0 0 1 0 0 (by
      dsimp only [ω]; simp only [map_one, map_zero, one_mul, zero_mul, zero_add, add_zero])]; simp
  have ht13 : ffTrace 5 (α * α ^ (2 ^ 1) * α ^ (2 ^ 3)) = 1 := by
    change ffTrace 5 (α * (ω + 1) ^ (2 ^ 1) * (ω + 1) ^ (2 ^ 3)) = 1
    rw [hα0, hα2, hα8]
    have hp : ω ^ 18 * ω ^ 5 * ω ^ 20 = ω ^ 12 := by
      calc ω ^ 18 * ω ^ 5 * ω ^ 20 = ω ^ 31 * ω ^ 12 := by ring
        _ = ω ^ 12 := by rw [h31, one_mul]
    rw [hp, h12, f32Quot_reduce_poly 0 1 1 1 0 (by
      simp only [map_one, map_zero, one_mul, zero_mul, zero_add, add_zero])]; simp
  have ht14 : ffTrace 5 (α * α ^ (2 ^ 1) * α ^ (2 ^ 4)) = 0 := by
    change ffTrace 5 (α * (ω + 1) ^ (2 ^ 1) * (ω + 1) ^ (2 ^ 4)) = 0
    rw [hα0, hα2, hα16]
    have hp : ω ^ 18 * ω ^ 5 * ω ^ 9 = ω := by
      calc ω ^ 18 * ω ^ 5 * ω ^ 9 = ω ^ 31 * ω := by ring
        _ = ω := by rw [h31, one_mul]
    rw [hp, f32Quot_reduce_poly 0 0 0 1 0 (by
      dsimp only [ω]; simp only [map_one, map_zero, one_mul, zero_mul, zero_add, add_zero])]; simp
  have ht23 : ffTrace 5 (α * α ^ (2 ^ 2) * α ^ (2 ^ 3)) = 1 := by
    change ffTrace 5 (α * (ω + 1) ^ (2 ^ 2) * (ω + 1) ^ (2 ^ 3)) = 1
    rw [hα0, hα4, hα8]
    have hp : ω ^ 18 * ω ^ 10 * ω ^ 20 = ω ^ 17 := by
      calc ω ^ 18 * ω ^ 10 * ω ^ 20 = ω ^ 31 * ω ^ 17 := by ring
        _ = ω ^ 17 := by rw [h31, one_mul]
    rw [hp, h17, f32Quot_reduce_poly 1 0 0 1 1 (by
      simp only [map_one, map_zero, one_mul, zero_mul, add_zero])]; simp
  have ht24 : ffTrace 5 (α * α ^ (2 ^ 2) * α ^ (2 ^ 4)) = 1 := by
    change ffTrace 5 (α * (ω + 1) ^ (2 ^ 2) * (ω + 1) ^ (2 ^ 4)) = 1
    rw [hα0, hα4, hα16]
    have hp : ω ^ 18 * ω ^ 10 * ω ^ 9 = ω ^ 6 := by
      calc ω ^ 18 * ω ^ 10 * ω ^ 9 = ω ^ 31 * ω ^ 6 := by ring
        _ = ω ^ 6 := by rw [h31, one_mul]
    rw [hp, h6, f32Quot_reduce_poly 0 1 0 1 0 (by
      simp only [map_one, map_zero, one_mul, zero_mul, zero_add, add_zero])]; simp
  have ht34 : ffTrace 5 (α * α ^ (2 ^ 3) * α ^ (2 ^ 4)) = 0 := by
    change ffTrace 5 (α * (ω + 1) ^ (2 ^ 3) * (ω + 1) ^ (2 ^ 4)) = 0
    rw [hα0, hα8, hα16]
    have hp : ω ^ 18 * ω ^ 20 * ω ^ 9 = ω ^ 16 := by
      calc ω ^ 18 * ω ^ 20 * ω ^ 9 = ω ^ 31 * ω ^ 16 := by ring
        _ = ω ^ 16 := by rw [h31, one_mul]
    rw [hp, h16, f32Quot_reduce_poly 1 1 0 1 1 (by
      simp only [map_one, map_zero, one_mul, zero_mul, add_zero]),
      map_one, inVarietyV_f32Quot.1 1]
  have h := normalBasisInfOp_eq_diag_add_upper (by decide) inVarietyV_f32Quot dualNormalBasis_n5 x y
  simp only [dualNormalBasis_n5_α, dualNormalBasis_n5_β] at h
  rw [h]
  have hioo0 : Finset.Ioo 0 5 = {1, 2, 3, 4} := by decide
  have hioo1 : Finset.Ioo 1 5 = {2, 3, 4} := by decide
  have hioo2 : Finset.Ioo 2 5 = {3, 4} := by decide
  have hioo3 : Finset.Ioo 3 5 = {4} := by decide
  have hioo4 : Finset.Ioo 4 5 = ∅ := by decide
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, hioo0, hioo1, hioo2, hioo3,
    hioo4,
    Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3, 4} : Finset ℕ)),
    Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3, 4} : Finset ℕ)),
    Finset.sum_insert (by decide : (3 : ℕ) ∉ ({4} : Finset ℕ)),
    Finset.sum_singleton, Finset.sum_empty, add_zero]
  rw [ht01, ht02, ht03, ht04, ht12, ht13, ht14, ht23, ht24, ht34]; norm_num; ring

/-- Derived meet operation for $\mathcal{V}_5$ (Example 5.5). -/
@[expose] def infOp5 {R : Type*} [Ring R] (x y : R) : R :=
  x * y ^ 2 + x ^ 2 * y + x ^ 2 * y ^ 8 + x ^ 8 * y ^ 2 + x ^ 4 * y ^ 8 +
    x ^ 8 * y ^ 4 + x ^ 4 * y ^ 16 + x ^ 16 * y ^ 4 + x ^ 16 * y ^ 16

theorem infOp5_def {R : Type*} [Ring R] :
    infOp5 (R := R) = fun x y ↦
      x * y ^ 2 + x ^ 2 * y + x ^ 2 * y ^ 8 + x ^ 8 * y ^ 2 + x ^ 4 * y ^ 8 +
        x ^ 8 * y ^ 4 + x ^ 4 * y ^ 16 + x ^ 16 * y ^ 4 + x ^ 16 * y ^ 16 := rfl

@[simp] theorem infOp5_apply {R : Type*} [Ring R] (x y : R) :
    infOp5 x y = x * y ^ 2 + x ^ 2 * y + x ^ 2 * y ^ 8 + x ^ 8 * y ^ 2 + x ^ 4 * y ^ 8 +
      x ^ 8 * y ^ 4 + x ^ 4 * y ^ 16 + x ^ 16 * y ^ 4 + x ^ 16 * y ^ 16 := rfl

/-- Derived `BooleanAlgebra` structure on any ring $R \in \mathcal{V}_5$ (Example 5.5). -/
@[instance_reducible]
noncomputable def booleanAlgebra_varietyV5 {R : Type*} [CommRing R] (hV : InVarietyV 5 R) :
    BooleanAlgebra R :=
  have h := lift_inf_laws_of_adjoinRoot (by decide) fintype_card_f32Quot dualNormalBasis_n5
    infOp5 (fun x y ↦ by
      rw [dualNormalBasis_n5_α, dualNormalBasis_n5_β]; exact (normalBasisInfOp_n5_eq x y).symm)
    hV infOp5 (fun g x y ↦ by simp [infOp5_apply, map_add, map_mul, map_pow])
  derivedBooleanAlgebra hV.1 infOp5 h.1 h.2.1 h.2.2.1
    (fun a b c ↦ by
      have ha2 : (a + b) ^ 2 = a ^ 2 + b ^ 2 := by
        simpa using add_pow_two_pow_of_isCharTwo hV.1 a b 1
      have ha4 : (a + b) ^ 4 = a ^ 4 + b ^ 4 := by
        simpa using add_pow_two_pow_of_isCharTwo hV.1 a b 2
      have ha8 : (a + b) ^ 8 = a ^ 8 + b ^ 8 := by
        simpa using add_pow_two_pow_of_isCharTwo hV.1 a b 3
      have ha16 : (a + b) ^ 16 = a ^ 16 + b ^ 16 := by
        simpa using add_pow_two_pow_of_isCharTwo hV.1 a b 4
      simp only [infOp5_apply, ha2, ha4, ha8, ha16]; ring) h.2.2.2

end Example55

section ConcreteWitness

/-- The direct product `ZMod 2 × F4Quot` belongs to the variety $\mathcal{V}_2$. -/
theorem inVarietyV_zmod2_prod_f4Quot : InVarietyV 2 (ZMod 2 × F4Quot) := by
  refine ⟨fun ⟨a, b⟩ ↦ Prod.ext ?_ (inVarietyV_f4Quot.1 b),
    fun ⟨a, b⟩ ↦ Prod.ext ?_ (inVarietyV_f4Quot.2 b)⟩
  · simp only [Prod.fst_add, Prod.fst_zero]
    rcases zmod2_eq_zero_or_one a with rfl | rfl <;> decide
  · rcases zmod2_eq_zero_or_one a with rfl | rfl <;> simp [pow_succ]

/-- `ZMod 2 × F4Quot` is not a field (it has zero divisors `(1, 0) * (0, 1) = 0`). -/
theorem not_isField_zmod2_prod_f4Quot : ¬ IsField (ZMod 2 × F4Quot) := by
  intro hF
  have h10 : ((1 : ZMod 2), (0 : F4Quot)) ≠ 0 := fun h ↦ one_ne_zero (congrArg Prod.fst h)
  obtain ⟨u, hu⟩ := hF.mul_inv_cancel h10
  have hmul : ((1 : ZMod 2), (0 : F4Quot)) * ((0 : ZMod 2), (1 : F4Quot)) = 0 := by ext <;> simp
  have h01 : ((0 : ZMod 2), (1 : F4Quot)) = 0 := by
    calc ((0 : ZMod 2), (1 : F4Quot)) = 1 * ((0 : ZMod 2), (1 : F4Quot)) := (one_mul _).symm
      _ = (u * ((1 : ZMod 2), (0 : F4Quot))) * ((0 : ZMod 2), (1 : F4Quot)) := by
        rw [mul_comm u, hu]
      _ = u * (((1 : ZMod 2), (0 : F4Quot)) * ((0 : ZMod 2), (1 : F4Quot))) := mul_assoc _ _ _
      _ = 0 := by rw [hmul, mul_zero]
  exact one_ne_zero (congrArg Prod.snd h01)

/-- `ZMod 2 × F4Quot` is not a Boolean ring (the element `(0, [x])` satisfies `y ^ 2 ≠ y`). -/
theorem exists_sq_ne_self_zmod2_prod_f4Quot : ∃ y : ZMod 2 × F4Quot, y ^ 2 ≠ y := by
  refine ⟨((0 : ZMod 2), AdjoinRoot.root f4Poly), fun h ↦ ?_⟩
  have hsnd : (AdjoinRoot.root f4Poly) ^ 2 = AdjoinRoot.root f4Poly := congrArg Prod.snd h
  rw [root_f4Poly_sq] at hsnd
  have h1 : (1 : F4Quot) = 0 := add_left_cancel (hsnd.trans (add_zero _).symm)
  exact one_ne_zero h1

/-- Concrete `BooleanAlgebra` structure on the non-field, non-Boolean-ring witness
`ZMod 2 × F4Quot` induced by Example 5.2 (`booleanAlgebra_varietyV2`). -/
@[instance_reducible]
noncomputable def booleanAlgebra_zmod2_prod_f4Quot : BooleanAlgebra (ZMod 2 × F4Quot) :=
  booleanAlgebra_varietyV2 inVarietyV_zmod2_prod_f4Quot

end ConcreteWitness

end Papers.arxiv_2607_07323
