module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kanat Abdukhalikov, Gyanendra K. Verma,
   "Quasi-twisted codes and their connection with additive constacyclic codes over finite
   fields", arXiv:2603.06309 (v2), https://arxiv.org/abs/2603.06309. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.FieldTheory.Finite.Basic
public import Papers.arxiv_2603_06309.HermitianInner
public import Papers.arxiv_2603_06309.HermitianTraceBases
public import TauCeti.InformationTheory.Coding.MinimumDistance.Basic

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Additive Constacyclic Codes and Trace Pairings

Shared bridge infrastructure for Sections 8 and 9 of Abdukhalikov and Verma, *Quasi-twisted codes
and their connection with additive constacyclic codes over finite fields* (`arXiv:2603.06309v2`),
in Lean under standard Lean axioms.

## Main declarations

* `cquotAlgMap`, `IsAdditiveConstacyclicCode`, `isAdditiveConstacyclicCode_iff_additiveCode`,
  `additiveCodeSubmodule`.
* `phiBasis`, `phiBasis2`, `phiBasis_smul`, `phiBasis2_smul`, `reprPoly_phiBasis_coeff`,
  `reprPoly_phiBasis2_coeff`, `additiveCodeMapPhi`, `additiveCodeMapPhi2`, `qtCodeOfAdditive`,
  `qtCode2OfAdditive`, `additiveCodeMapPhi_qtCodeOfAdditive`,
  `qtCodeOfAdditive_additiveCodeMapPhi`, `additiveCodeMapPhi_injective`,
  `additiveCodeMapPhi2_qtCode2OfAdditive`, `qtCode2OfAdditive_additiveCodeMapPhi2`,
  `finrank_additiveCodeSubmodule_mapPhi2` (Lemma 8.1 and index-`l` correspondence).
* `symplecticWeight2`, `symplecticMinDist2`, `symplecticWeight2_eq_symplecticWeight`,
  `hammingNorm_constacyclicQuotEquivFun_phiBasis2`,
  `hammingMinDist_phiBasis2_eq_symplecticMinDist2`, `natCard_additiveCodeMapPhi`,
  `natCard_additiveCodeMapPhi2`, `additiveCodeMapPhi2_params_eq` (Remark 8.1).
* `traceEuclideanInner`, `traceHermitianInner`, `traceEuclideanInner_phiBasis`,
  `traceHermitianInner_phiBasis`, `traceEuclideanDual`, `traceHermitianDual`,
  `mem_traceEuclideanDual_iff`, `mem_traceHermitianDual_iff`,
  `isAdditiveConstacyclicCode_traceEuclideanDual`,
  `isAdditiveConstacyclicCode_traceHermitianDual`.

## Source correspondence

* Section 8: Definition 8.1, Lemma 8.1, Remark 8.1, definitions of trace Euclidean dual
  `C_A^{\perp_{te}}` and trace Hermitian dual `C_A^{\perp_{th}}`.
* Section 9: Definition 9.1 and general index-`l` correspondence.
-/

public section

open Finset Polynomial TauCeti Module

namespace Papers.arxiv_2603_06309

local notation "CQuot" => ConstacyclicQuot
local notation "toCQuot" => toConstacyclicQuot
local notation "QTMod" => QuasiTwistedModule
local notation "QTCode" => QuasiTwistedCode
local notation "QTCode2" => QuasiTwistedCode2

/-! #### Base-ring map, additive constacyclic codes, and `phiBasis` -/

section BaseMap

variable {F E : Type*} [CommRing F] [CommRing E] [Algebra F E]

variable (F E) in
/-- Canonical ring homomorphism `ConstacyclicQuot F m lam →+* ConstacyclicQuot E m (algebraMap F E
lam)` induced by coefficient inclusion `algebraMap F E`. -/
noncomputable def cquotAlgMap (m : ℕ)
    (lam : F) : CQuot F m lam →+* CQuot E m (algebraMap F E lam) :=
  Ideal.Quotient.lift (ConstacyclicPolyIdeal F m lam)
    ((toCQuot m (algebraMap F E lam)).comp (Polynomial.mapRingHom (algebraMap F E)))
    fun f hf ↦ by
      rw [Ideal.mem_span_singleton] at hf; obtain ⟨q, rfl⟩ := hf
      simp only [RingHom.comp_apply, coe_mapRingHom, Polynomial.map_sub, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_C, map_mul, toConstacyclicQuot_X_pow_sub_C, zero_mul]

/-- Evaluating `cquotAlgMap` on `toConstacyclicQuot m lam f`. -/
@[simp, grind =]
theorem cquotAlgMap_toConstacyclicQuot (m : ℕ) (lam : F) (f : F[X]) :
    cquotAlgMap F E m lam (toCQuot m lam f) =
      toCQuot m (algebraMap F E lam) (f.map (algebraMap F E)) := by
  rfl

/-- `cquotAlgMap` is `F`-linear on scalar multiplication. -/
theorem cquotAlgMap_smul (m : ℕ) (lam c : F) (r : CQuot F m lam) :
    cquotAlgMap F E m lam (c • r) = c • cquotAlgMap F E m lam r := by
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective r
  rw [← toConstacyclicQuot_C_mul, map_mul, cquotAlgMap_toConstacyclicQuot, Polynomial.map_C,
    toConstacyclicQuot_C_mul, algebraMap_smul]

/-- Canonical representative compatibility for `cquotAlgMap`. -/
@[simp, grind =]
theorem reprPoly_cquotAlgMap (m : ℕ) [NeZero m] (lam : F) (r : CQuot F m lam) :
    reprPoly m (algebraMap F E lam) (cquotAlgMap F E m lam r) =
      (reprPoly m lam r).map (algebraMap F E) := by
  have hproj : cquotAlgMap F E m lam r =
      toCQuot m (algebraMap F E lam) ((reprPoly m lam r).map (algebraMap F E)) := by
    conv_lhs => rw [← toConstacyclicQuot_reprPoly m lam r]
    rw [cquotAlgMap_toConstacyclicQuot]
  rw [hproj, reprPoly_toConstacyclicQuot_of_degree_lt
    (Polynomial.degree_map_le.trans_lt (degree_reprPoly_lt m lam r))]

/-- **Definitions 8.1 and 9.1**: An additive `lam`-constacyclic code of length `m` over `E / F`
is an additive subgroup `C_A` of `ConstacyclicQuot E m (algebraMap F E lam)` closed under
multiplication by `cquotAlgMap F E m lam r` for all `r : ConstacyclicQuot F m lam`. -/
def IsAdditiveConstacyclicCode (m : ℕ)
    (lam : F) (C_A : AddSubgroup (CQuot E m (algebraMap F E lam))) : Prop :=
  ∀ (r : CQuot F m lam) (a : CQuot E m (algebraMap F E lam)),
    a ∈ C_A → cquotAlgMap F E m lam r * a ∈ C_A

/-- Definitional expansion of `IsAdditiveConstacyclicCode`. -/
theorem isAdditiveConstacyclicCode_def (m : ℕ) (lam : F)
    (C_A : AddSubgroup (CQuot E m (algebraMap F E lam))) :
    IsAdditiveConstacyclicCode m lam C_A =
      (∀ (r : CQuot F m lam) (a : CQuot E m (algebraMap F E lam)),
        a ∈ C_A → cquotAlgMap F E m lam r * a ∈ C_A) := by
  rfl

/-- Simp characterization of `IsAdditiveConstacyclicCode`. -/
@[simp, grind =]
theorem isAdditiveConstacyclicCode_iff {m : ℕ} {lam : F}
    {C_A : AddSubgroup (CQuot E m (algebraMap F E lam))} :
    IsAdditiveConstacyclicCode m lam C_A ↔
      ∀ (r : CQuot F m lam) (a : CQuot E m (algebraMap F E lam)),
        a ∈ C_A → cquotAlgMap F E m lam r * a ∈ C_A := by
  exact Iff.rfl

/-- An additive subgroup `C_A` is an additive `lam`-constacyclic code iff it is closed under
`F`-scalar multiplication and multiplication by `X`. -/
theorem isAdditiveConstacyclicCode_iff_smul_and_X_mul {m : ℕ} {lam : F}
    {C_A : AddSubgroup (CQuot E m (algebraMap F E lam))} :
    IsAdditiveConstacyclicCode m lam C_A ↔
      (∀ (c : F) (a : CQuot E m (algebraMap F E lam)), a ∈ C_A → c • a ∈ C_A) ∧
      (∀ a : CQuot E m (algebraMap F E lam),
        a ∈ C_A → toCQuot m (algebraMap F E lam) X * a ∈ C_A) := by
  refine ⟨fun h ↦ ⟨fun c a ha ↦ ?_, fun a ha ↦ ?_⟩, fun ⟨hsmul, hX⟩ r a ha ↦ ?_⟩
  · simpa only [cquotAlgMap_toConstacyclicQuot, Polynomial.map_C, toConstacyclicQuot_C_mul,
      algebraMap_smul] using h (toCQuot m lam (C c)) a ha
  · simpa only [cquotAlgMap_toConstacyclicQuot, Polynomial.map_X] using h (toCQuot m lam X) a ha
  · obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective r
    induction f using Polynomial.induction_on generalizing a with
    | C c =>
      simpa only [cquotAlgMap_toConstacyclicQuot, Polynomial.map_C, toConstacyclicQuot_C_mul,
        algebraMap_smul] using hsmul c a ha
    | add p q hp hq =>
      rw [map_add, map_add, add_mul]; exact C_A.add_mem (hp a ha) (hq a ha)
    | monomial n c hn =>
      rw [pow_succ, ← mul_assoc, mul_comm _ X, map_mul, map_mul, cquotAlgMap_toConstacyclicQuot,
        Polynomial.map_X, mul_assoc]; exact hX _ (hn a ha)

/-- Bridge to `TauCeti.AdditiveCode E (Fin m)` and `TauCeti.constacyclicShift`. -/
theorem isAdditiveConstacyclicCode_iff_additiveCode {m : ℕ} [NeZero m] (c : Fˣ)
    (C_A : AddSubgroup (CQuot E m (algebraMap F E (c : F)))) :
    IsAdditiveConstacyclicCode m (c : F) C_A ↔
      let W : AdditiveCode E (Fin m) :=
        C_A.map (constacyclicQuotEquivFun E m (algebraMap F E (c : F))).toAddMonoidHom
      (∀ (a : F) (v : Fin m → E), v ∈ W → a • v ∈ W) ∧
        ∀ v ∈ W, constacyclicShift E m (Units.map (algebraMap F E).toMonoidHom c) v ∈ W := by
  let cE : Eˣ := ⟨algebraMap F E (c : F), algebraMap F E ((c⁻¹ : Fˣ) : F),
    by rw [← map_mul, Units.mul_inv, map_one], by rw [← map_mul, Units.inv_mul, map_one]⟩
  have hcE_eq : cE = Units.map (algebraMap F E).toMonoidHom c := Units.ext rfl
  let e := constacyclicQuotEquivFun E m (cE : E)
  rw [← hcE_eq, isAdditiveConstacyclicCode_iff_smul_and_X_mul]
  dsimp only; constructor
  · rintro ⟨hsmul, hX⟩; constructor
    · rintro a _ ⟨x, hx, rfl⟩; refine ⟨a • x, hsmul a x hx, ?_⟩
      change e (a • x) = a • e x
      rw [← algebraMap_smul E a x, map_smul, algebraMap_smul]
    · rintro _ ⟨x, hx, rfl⟩; refine ⟨toCQuot m (cE : E) X * x, hX x hx, ?_⟩
      change e (toCQuot m (cE : E) X * x) = constacyclicShift E m cE (e x)
      exact constacyclicQuotEquivFun_X_mul m cE x
  · rintro ⟨hsmul, hX⟩; constructor
    · intro a x hx
      obtain ⟨y, hy, hy_eq⟩ := hsmul a (e x) ⟨x, hx, rfl⟩
      have heq : e (a • x) = e y := by
        rw [← algebraMap_smul E a x, e.map_smul, algebraMap_smul]; exact hy_eq.symm
      rw [e.injective heq]; exact hy
    · intro x hx
      obtain ⟨y, hy, hy_eq⟩ := hX (e x) ⟨x, hx, rfl⟩
      have heq : e (toCQuot m (cE : E) X * x) = e y := by
        rw [constacyclicQuotEquivFun_X_mul m cE x]; exact hy_eq.symm
      rw [e.injective heq]; exact hy

/-- Upgrade an additive `lam`-constacyclic code `C_A` to an `F`-submodule of
`ConstacyclicQuot E m (algebraMap F E lam)`. -/
noncomputable def additiveCodeSubmodule (m : ℕ) (lam : F)
    (C_A : AddSubgroup (CQuot E m (algebraMap F E lam)))
    (hCA : IsAdditiveConstacyclicCode m lam C_A) :
    Submodule F (CQuot E m (algebraMap F E lam)) where
  carrier := C_A
  zero_mem' := C_A.zero_mem
  add_mem' := C_A.add_mem
  smul_mem' c _ hx := (isAdditiveConstacyclicCode_iff_smul_and_X_mul.mp hCA).1 c _ hx

/-- Membership in `additiveCodeSubmodule m lam C_A hCA` coincides with membership in `C_A`. -/
@[simp, grind =]
theorem mem_additiveCodeSubmodule {m : ℕ} {lam : F}
    {C_A : AddSubgroup (CQuot E m (algebraMap F E lam))}
    (hCA : IsAdditiveConstacyclicCode m lam C_A)
    {x : CQuot E m (algebraMap F E lam)} :
    x ∈ additiveCodeSubmodule m lam C_A hCA ↔ x ∈ C_A := by
  rfl

private noncomputable def coordPoly {l : ℕ} (w : Module.Basis (Fin l) F E) (i : Fin l)
    (f : E[X]) : F[X] :=
  ∑ k ∈ f.support, Polynomial.monomial k (w.coord i (f.coeff k))

private lemma coordPoly_coeff {l : ℕ} (w : Module.Basis (Fin l) F E) (i : Fin l) (f : E[X])
    (k : ℕ) : (coordPoly w i f).coeff k = w.coord i (f.coeff k) := by
  classical
  rw [coordPoly, finsetSum_coeff]
  simp only [coeff_monomial, Finsupp.single_apply]
  rw [Finset.sum_ite_eq']
  split_ifs with hk
  · rfl
  · rw [notMem_support_iff.mp hk, map_zero]

private lemma coordPoly_sub {l : ℕ} (w : Module.Basis (Fin l) F E) (i : Fin l) (f g : E[X]) :
    coordPoly w i (f - g) = coordPoly w i f - coordPoly w i g := by
  ext k; simp only [coordPoly_coeff, coeff_sub, map_sub]

private lemma coordPoly_map_mul {l : ℕ} (w : Module.Basis (Fin l) F E) (i : Fin l) (g : F[X])
    (f : E[X]) : coordPoly w i (g.map (algebraMap F E) * f) = g * coordPoly w i f := by
  ext k
  rw [coordPoly_coeff, coeff_mul, coeff_mul, map_sum]
  refine sum_congr rfl fun ab _ ↦ ?_
  rw [coeff_map, ← Algebra.smul_def, map_smul, smul_eq_mul, coordPoly_coeff]

private lemma sum_C_mul_coordPoly {l : ℕ} (w : Module.Basis (Fin l) F E) (f : E[X]) :
    ∑ i : Fin l, C (w i) * (coordPoly w i f).map (algebraMap F E) = f := by
  ext k
  rw [finsetSum_coeff]
  have hk : ∀ i : Fin l, (C (w i) * (coordPoly w i f).map (algebraMap F E)).coeff k =
      w.repr (f.coeff k) i • w i := fun i ↦ by
    rw [coeff_C_mul, coeff_map, coordPoly_coeff, Basis.coord_apply, mul_comm, ← Algebra.smul_def]
  simp_rw [hk]
  exact w.sum_repr (f.coeff k)

private lemma coordPoly_sum_C_mul_map {l : ℕ} (w : Module.Basis (Fin l) F E)
    (g : Fin l → F[X]) (i : Fin l) :
    coordPoly w i (∑ j : Fin l, C (w j) * (g j).map (algebraMap F E)) = g i := by
  ext k
  rw [coordPoly_coeff, finsetSum_coeff]
  have hk : ∑ j : Fin l, (C (w j) * (g j).map (algebraMap F E)).coeff k =
      ∑ j : Fin l, (g j).coeff k • w j :=
    sum_congr rfl fun j _ ↦ by rw [coeff_C_mul, coeff_map, mul_comm, ← Algebra.smul_def]
  rw [hk, map_sum]
  simp only [map_smul, Basis.coord_apply, Basis.repr_self_apply, smul_eq_mul, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Explicit `F`-linear isomorphism `QTMod F m l lam ≃ₗ[F] ConstacyclicQuot E m (algebraMap F E
lam)` attached to an `F`-basis `w` of `E`. -/
noncomputable def phiBasis {l : ℕ} (w : Module.Basis (Fin l) F E) (m : ℕ) (lam : F) :
    QTMod F m l lam ≃ₗ[F] CQuot E m (algebraMap F E lam) where
  toFun g := ∑ i : Fin l, (w i) • cquotAlgMap F E m lam (g i)
  invFun a := fun i ↦ Quotient.liftOn' a (fun f : E[X] ↦ toCQuot m lam (coordPoly w i f))
    fun f₁ f₂ hfg ↦ by
      rw [Submodule.quotientRel_def, Ideal.mem_span_singleton] at hfg; obtain ⟨q, hq⟩ := hfg
      have hsub : f₂ - f₁ = (X ^ m - C lam).map (algebraMap F E) * (-q) := by
        rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C,
          ← neg_sub f₁ f₂, hq]; ring
      have hc : coordPoly w i f₂ - coordPoly w i f₁ = (X ^ m - C lam) * coordPoly w i (-q) := by
        rw [← coordPoly_sub, hsub, coordPoly_map_mul]
      rw [eq_comm, Ideal.Quotient.mk_eq_mk_iff_sub_mem, Ideal.mem_span_singleton]
      exact ⟨coordPoly w i (-q), hc⟩
  map_add' g₁ g₂ := by simp only [Pi.add_apply, map_add, smul_add, sum_add_distrib]
  map_smul' c g := by
    simp only [Pi.smul_apply, cquotAlgMap_smul, RingHom.id_apply, smul_sum]
    refine sum_congr rfl fun i _ ↦ smul_comm (w i) c _
  left_inv g := by
    ext i
    have hsurj : ∀ j : Fin l, ∃ fj : F[X], g j = toCQuot m lam fj := fun j ↦
      ⟨Quotient.out (g j), Quotient.out_eq (g j) |>.symm⟩
    choose f hf using hsurj
    have hsum : (∑ j : Fin l, (w j) • cquotAlgMap F E m lam (g j)) =
        toCQuot m (algebraMap F E lam)
          (∑ j : Fin l, C (w j) * (f j).map (algebraMap F E)) := by
      rw [map_sum]; refine sum_congr rfl fun j _ ↦ ?_
      rw [hf j, cquotAlgMap_toConstacyclicQuot, ← toConstacyclicQuot_C_mul, map_mul]
    dsimp only; rw [hsum]
    change toCQuot m lam (coordPoly w i (∑ j : Fin l, C (w j) * (f j).map (algebraMap F E))) = g i
    rw [coordPoly_sum_C_mul_map, ← hf i]
  right_inv a := by
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective a
    dsimp only
    calc ∑ i : Fin l, (w i) • cquotAlgMap F E m lam (toCQuot m lam (coordPoly w i f))
        = ∑ i : Fin l, toCQuot m (algebraMap F E lam)
            (C (w i) * (coordPoly w i f).map (algebraMap F E)) :=
          sum_congr rfl fun i _ ↦ by
            rw [cquotAlgMap_toConstacyclicQuot, ← toConstacyclicQuot_C_mul, map_mul]
      _ = toCQuot m (algebraMap F E lam)
            (∑ i : Fin l, C (w i) * (coordPoly w i f).map (algebraMap F E)) := (map_sum _ _ _).symm
      _ = toCQuot m (algebraMap F E lam) f := by rw [sum_C_mul_coordPoly]

/-- Pointwise evaluation of `phiBasis w m lam`. -/
@[simp, grind =]
theorem phiBasis_apply {l : ℕ} (w : Module.Basis (Fin l) F E) (m : ℕ) (lam : F)
    (g : QTMod F m l lam) :
    phiBasis w m lam g = ∑ i : Fin l, (w i) • cquotAlgMap F E m lam (g i) := by
  rfl

/-- `phiBasis` intertwines `CQuot F m lam`-scalar multiplication and `cquotAlgMap`
multiplication. -/
theorem phiBasis_smul {l : ℕ} (w : Module.Basis (Fin l) F E) (m : ℕ) (lam : F)
    (r : CQuot F m lam) (g : QTMod F m l lam) :
    phiBasis w m lam (r • g) = cquotAlgMap F E m lam r * phiBasis w m lam g := by
  simp only [phiBasis_apply, Pi.smul_apply, smul_eq_mul, map_mul, mul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [← mul_smul_comm]

/-- Canonical representative formula for `phiBasis w m lam g` when `m ≠ 0`. -/
theorem reprPoly_phiBasis_coeff {l : ℕ} (w : Module.Basis (Fin l) F E) {m : ℕ} [NeZero m]
    (lam : F) (g : QTMod F m l lam) (k : ℕ) :
    (reprPoly m (algebraMap F E lam) (phiBasis w m lam g)).coeff k =
      ∑ i : Fin l, (reprPoly m lam (g i)).coeff k • w i := by
  let p : E[X] := ∑ i : Fin l, (w i) • (reprPoly m lam (g i)).map (algebraMap F E)
  have hp_deg : p.degree < (m : WithBot ℕ) := by
    refine (degree_sum_le _ _).trans_lt ?_
    refine (Finset.sup_lt_iff (WithBot.bot_lt_coe m)).mpr fun i _ ↦ ?_
    exact (degree_smul_le _ _).trans_lt
      (Polynomial.degree_map_le.trans_lt (degree_reprPoly_lt m lam (g i)))
  have hp_eq : phiBasis w m lam g = toCQuot m (algebraMap F E lam) p := by
    rw [phiBasis_apply, map_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [← toConstacyclicQuot_reprPoly m lam (g i), cquotAlgMap_toConstacyclicQuot,
      toConstacyclicQuot_reprPoly, ← toConstacyclicQuot_C_mul, Polynomial.smul_eq_C_mul, map_mul]
  rw [hp_eq, reprPoly_toConstacyclicQuot_of_degree_lt hp_deg]
  simp only [p, finsetSum_coeff]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [Polynomial.smul_eq_C_mul, coeff_C_mul, coeff_map, mul_comm, ← Algebra.smul_def]

/-- Index-`2` `F`-linear isomorphism `phiBasis2 : CQuot F m lam × CQuot F m lam ≃ₗ[F] CQuot E m
(algebraMap F E lam)`. -/
noncomputable def phiBasis2 (w : Module.Basis (Fin 2) F E) (m : ℕ) (lam : F) :
    (CQuot F m lam × CQuot F m lam) ≃ₗ[F] CQuot E m (algebraMap F E lam) :=
  ((prodEquivFinTwo (CQuot F m lam)).restrictScalars F).trans (phiBasis w m lam)

/-- Pointwise evaluation of `phiBasis2 w m lam`. -/
@[simp, grind =]
theorem phiBasis2_apply (w : Module.Basis (Fin 2) F E) (m : ℕ) (lam : F)
    (x : CQuot F m lam × CQuot F m lam) :
    phiBasis2 w m lam x =
      (w 0) • cquotAlgMap F E m lam x.1 + (w 1) • cquotAlgMap F E m lam x.2 := by
  change phiBasis w m lam (prodEquivFinTwo (CQuot F m lam) x) = _
  rw [phiBasis_apply, Fin.sum_univ_two]; simp

/-- `phiBasis2` intertwines `CQuot F m lam`-scalar multiplication and `cquotAlgMap`
multiplication. -/
theorem phiBasis2_smul (w : Module.Basis (Fin 2) F E) (m : ℕ) (lam : F) (r : CQuot F m lam)
    (x : CQuot F m lam × CQuot F m lam) :
    phiBasis2 w m lam (r • x) = cquotAlgMap F E m lam r * phiBasis2 w m lam x := by
  rw [phiBasis2_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, smul_eq_mul, map_mul, map_mul,
    phiBasis2_apply, mul_add, mul_smul_comm, mul_smul_comm]

/-- Canonical representative formula for `phiBasis2 w m lam x` when `m ≠ 0`. -/
theorem reprPoly_phiBasis2_coeff (w : Module.Basis (Fin 2) F E) {m : ℕ} [NeZero m] (lam : F)
    (x : CQuot F m lam × CQuot F m lam) (k : ℕ) :
    (reprPoly m (algebraMap F E lam) (phiBasis2 w m lam x)).coeff k =
      (reprPoly m lam x.1).coeff k • w 0 + (reprPoly m lam x.2).coeff k • w 1 := by
  change (reprPoly m (algebraMap F E lam)
    (phiBasis w m lam (prodEquivFinTwo (CQuot F m lam) x))).coeff k = _
  rw [reprPoly_phiBasis_coeff, Fin.sum_univ_two]; simp

/-- Image of an index-`l` `lam`-quasi-twisted code `C` in `CQuot E m (algebraMap F E lam)` under
`phiBasis w m lam`. -/
noncomputable def additiveCodeMapPhi {l : ℕ} (w : Module.Basis (Fin l) F E) (m : ℕ) (lam : F)
    (C : QTCode F m l lam) : AddSubgroup (CQuot E m (algebraMap F E lam)) :=
  ((C.restrictScalars F).map (phiBasis w m lam).toLinearMap).toAddSubgroup

/-- Membership in `additiveCodeMapPhi w m lam C`. -/
@[simp, grind =]
theorem mem_additiveCodeMapPhi {l : ℕ} (w : Module.Basis (Fin l) F E) (m : ℕ) (lam : F)
    (C : QTCode F m l lam) (y : CQuot E m (algebraMap F E lam)) :
    y ∈ additiveCodeMapPhi w m lam C ↔ ∃ c ∈ C, phiBasis w m lam c = y := by
  exact Submodule.mem_map

/-- `additiveCodeMapPhi w m lam C` is always an additive `lam`-constacyclic code. -/
theorem isAdditiveConstacyclicCode_additiveCodeMapPhi {l : ℕ} (w : Module.Basis (Fin l) F E)
    (m : ℕ) (lam : F) (C : QTCode F m l lam) :
    IsAdditiveConstacyclicCode m lam (additiveCodeMapPhi w m lam C) := by
  rintro r _ ⟨c, hc, rfl⟩
  change cquotAlgMap F E m lam r * phiBasis w m lam c ∈ additiveCodeMapPhi w m lam C
  rw [← phiBasis_smul]; exact ⟨r • c, C.smul_mem r hc, rfl⟩

/-- Image of an index-`2` `lam`-quasi-twisted code `C` under `phiBasis2 w m lam`. -/
noncomputable def additiveCodeMapPhi2 (w : Module.Basis (Fin 2) F E) (m : ℕ) (lam : F)
    (C : QTCode2 F m lam) : AddSubgroup (CQuot E m (algebraMap F E lam)) :=
  ((C.restrictScalars F).map (phiBasis2 w m lam).toLinearMap).toAddSubgroup

/-- Membership in `additiveCodeMapPhi2 w m lam C`. -/
@[simp, grind =]
theorem mem_additiveCodeMapPhi2 (w : Module.Basis (Fin 2) F E) (m : ℕ) (lam : F)
    (C : QTCode2 F m lam) (y : CQuot E m (algebraMap F E lam)) :
    y ∈ additiveCodeMapPhi2 w m lam C ↔ ∃ c ∈ C, phiBasis2 w m lam c = y := by
  exact Submodule.mem_map

/-- `additiveCodeMapPhi2 w m lam C` is always an additive `lam`-constacyclic code. -/
theorem isAdditiveConstacyclicCode_additiveCodeMapPhi2 (w : Module.Basis (Fin 2) F E) (m : ℕ)
    (lam : F) (C : QTCode2 F m lam) :
    IsAdditiveConstacyclicCode m lam (additiveCodeMapPhi2 w m lam C) := by
  rintro r _ ⟨c, hc, rfl⟩
  change cquotAlgMap F E m lam r * phiBasis2 w m lam c ∈ additiveCodeMapPhi2 w m lam C
  rw [← phiBasis2_smul]; exact ⟨r • c, C.smul_mem r hc, rfl⟩

/-- Pullback `QTCode F m l lam` of an additive `lam`-constacyclic code `C_A` via `phiBasis`. -/
def qtCodeOfAdditive {l : ℕ} (w : Module.Basis (Fin l) F E) (m : ℕ) (lam : F)
    (C_A : AddSubgroup (CQuot E m (algebraMap F E lam)))
    (hCA : IsAdditiveConstacyclicCode m lam C_A) : QTCode F m l lam where
  carrier := {c | phiBasis w m lam c ∈ C_A}
  zero_mem' := by rw [Set.mem_ofPred_eq, map_zero]; exact C_A.zero_mem
  add_mem' {a b} ha hb := by
    rw [Set.mem_ofPred_eq] at ha hb ⊢; rw [map_add]; exact C_A.add_mem ha hb
  smul_mem' r {c} hc := by
    rw [Set.mem_ofPred_eq] at hc ⊢; rw [phiBasis_smul]; exact hCA r _ hc

/-- Evaluating `additiveCodeMapPhi` on `qtCodeOfAdditive` recovers `C_A`. -/
@[simp]
theorem additiveCodeMapPhi_qtCodeOfAdditive {l : ℕ} (w : Module.Basis (Fin l) F E) (m : ℕ)
    (lam : F) (C_A : AddSubgroup (CQuot E m (algebraMap F E lam)))
    (hCA : IsAdditiveConstacyclicCode m lam C_A) :
    additiveCodeMapPhi w m lam (qtCodeOfAdditive w m lam C_A hCA) = C_A := by
  ext y; rw [mem_additiveCodeMapPhi]; constructor
  · rintro ⟨c, hc, rfl⟩; exact hc
  · intro hy
    refine ⟨(phiBasis w m lam).symm y, ?_, (phiBasis w m lam).apply_symm_apply y⟩
    change phiBasis w m lam ((phiBasis w m lam).symm y) ∈ C_A
    rw [(phiBasis w m lam).apply_symm_apply]; exact hy

/-- Pulling back `additiveCodeMapPhi w m lam C` via `qtCodeOfAdditive` recovers `C`. -/
@[simp]
theorem qtCodeOfAdditive_additiveCodeMapPhi {l : ℕ} (w : Module.Basis (Fin l) F E) (m : ℕ)
    (lam : F) (C : QTCode F m l lam) :
    qtCodeOfAdditive w m lam (additiveCodeMapPhi w m lam C)
      (isAdditiveConstacyclicCode_additiveCodeMapPhi w m lam C) = C := by
  ext c
  change phiBasis w m lam c ∈ additiveCodeMapPhi w m lam C ↔ c ∈ C
  rw [mem_additiveCodeMapPhi]
  exact ⟨fun ⟨d, hd, hd_eq⟩ ↦ (phiBasis w m lam).injective hd_eq ▸ hd,
    fun hc ↦ ⟨c, hc, rfl⟩⟩

/-- `additiveCodeMapPhi w m lam` is injective on `QTCode F m l lam`. -/
theorem additiveCodeMapPhi_injective {l : ℕ} (w : Module.Basis (Fin l) F E) (m : ℕ)
    (lam : F) : Function.Injective (additiveCodeMapPhi w m lam) := by
  intro C₁ C₂ h
  rw [← qtCodeOfAdditive_additiveCodeMapPhi w m lam C₁,
    ← qtCodeOfAdditive_additiveCodeMapPhi w m lam C₂]
  simp only [h]

/-- Pullback `QTCode2 F m lam` of an additive `lam`-constacyclic code `C_A` via `phiBasis2`. -/
def qtCode2OfAdditive (w : Module.Basis (Fin 2) F E) (m : ℕ) (lam : F)
    (C_A : AddSubgroup (CQuot E m (algebraMap F E lam)))
    (hCA : IsAdditiveConstacyclicCode m lam C_A) : QTCode2 F m lam where
  carrier := {c | phiBasis2 w m lam c ∈ C_A}
  zero_mem' := by rw [Set.mem_ofPred_eq, map_zero]; exact C_A.zero_mem
  add_mem' {a b} ha hb := by
    rw [Set.mem_ofPred_eq] at ha hb ⊢; rw [map_add]; exact C_A.add_mem ha hb
  smul_mem' r {c} hc := by
    rw [Set.mem_ofPred_eq] at hc ⊢; rw [phiBasis2_smul]; exact hCA r _ hc

/-- Evaluating `additiveCodeMapPhi2` on `qtCode2OfAdditive` recovers `C_A`. -/
@[simp]
theorem additiveCodeMapPhi2_qtCode2OfAdditive (w : Module.Basis (Fin 2) F E) (m : ℕ) (lam : F)
    (C_A : AddSubgroup (CQuot E m (algebraMap F E lam)))
    (hCA : IsAdditiveConstacyclicCode m lam C_A) :
    additiveCodeMapPhi2 w m lam (qtCode2OfAdditive w m lam C_A hCA) = C_A := by
  ext y; rw [mem_additiveCodeMapPhi2]; constructor
  · rintro ⟨c, hc, rfl⟩; exact hc
  · intro hy
    refine ⟨(phiBasis2 w m lam).symm y, ?_, (phiBasis2 w m lam).apply_symm_apply y⟩
    change phiBasis2 w m lam ((phiBasis2 w m lam).symm y) ∈ C_A
    rw [(phiBasis2 w m lam).apply_symm_apply]; exact hy

/-- Pulling back `additiveCodeMapPhi2 w m lam C` via `qtCode2OfAdditive` recovers `C`. -/
@[simp]
theorem qtCode2OfAdditive_additiveCodeMapPhi2 (w : Module.Basis (Fin 2) F E) (m : ℕ) (lam : F)
    (C : QTCode2 F m lam) :
    qtCode2OfAdditive w m lam (additiveCodeMapPhi2 w m lam C)
      (isAdditiveConstacyclicCode_additiveCodeMapPhi2 w m lam C) = C := by
  ext c
  change phiBasis2 w m lam c ∈ additiveCodeMapPhi2 w m lam C ↔ c ∈ C
  rw [mem_additiveCodeMapPhi2]
  exact ⟨fun ⟨d, hd, hd_eq⟩ ↦ (phiBasis2 w m lam).injective hd_eq ▸ hd,
    fun hc ↦ ⟨c, hc, rfl⟩⟩

/-- `finrank` of `additiveCodeSubmodule` equals `finrank F` of its preimage `QTCode2`. -/
theorem finrank_additiveCodeSubmodule_mapPhi2 (w : Module.Basis (Fin 2) F E) (m : ℕ) (lam : F)
    (C : QTCode2 F m lam) :
    Module.finrank F (additiveCodeSubmodule m lam (additiveCodeMapPhi2 w m lam C)
      (isAdditiveConstacyclicCode_additiveCodeMapPhi2 w m lam C)) = Module.finrank F C := by
  have hsub : additiveCodeSubmodule m lam (additiveCodeMapPhi2 w m lam C)
      (isAdditiveConstacyclicCode_additiveCodeMapPhi2 w m lam C) =
      (C.restrictScalars F).map (phiBasis2 w m lam).toLinearMap := by
    ext y; rfl
  let e : (C.restrictScalars F) ≃ₗ[F] C :=
    { toFun := fun x ↦ ⟨x.1, x.2⟩
      invFun := fun x ↦ ⟨x.1, x.2⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [hsub, LinearEquiv.finrank_map_eq, e.finrank_eq]

/-! #### Remark 8.1: Symplectic weight and Hamming weight preservation -/

variable [DecidableEq F] [DecidableEq E]

/-- Symplectic weight `wt_s((c(x), d(x)))` of an index-`2` pair in `CQuot F m lam × CQuot F m
lam`. -/
noncomputable def symplecticWeight2 (m : ℕ) [NeZero m] (lam : F)
    (x : CQuot F m lam × CQuot F m lam) : ℕ :=
  hammingNorm fun k : Fin m ↦ ((reprPoly m lam x.1).coeff k.1, (reprPoly m lam x.2).coeff k.1)

/-- Symplectic minimum distance `d_s(C)` of an index-`2` quasi-twisted code `C`. -/
noncomputable def symplecticMinDist2 (m : ℕ) [NeZero m] (lam : F) (C : QTCode2 F m lam) : ℕ :=
  sInf {d | ∃ x ∈ C, x ≠ 0 ∧ symplecticWeight2 m lam x = d}

/-- `phiBasis2` is an isometry from symplectic weight to Hamming weight. -/
theorem hammingNorm_constacyclicQuotEquivFun_phiBasis2 (w : Module.Basis (Fin 2) F E) (m : ℕ)
    [NeZero m] (lam : F) (x : CQuot F m lam × CQuot F m lam) :
    hammingNorm (constacyclicQuotEquivFun E m (algebraMap F E lam) (phiBasis2 w m lam x)) =
      symplecticWeight2 m lam x := by
  rw [hammingNorm, symplecticWeight2, hammingNorm]; congr 1; ext k
  rw [Finset.mem_filter, Finset.mem_filter]
  refine and_congr_right fun _ ↦ ?_
  rw [ne_eq, ne_eq, not_iff_not, constacyclicQuotEquivFun_apply, polyToCodeword_apply,
    reprPoly_phiBasis2_coeff]
  have hli := Fintype.linearIndependent_iff.mp w.linearIndependent
  constructor
  · intro hk
    have hcoeff := hli ![(reprPoly m lam x.1).coeff k.1, (reprPoly m lam x.2).coeff k.1]
      (by simpa [Fin.sum_univ_two] using hk)
    exact Prod.ext (hcoeff 0) (hcoeff 1)
  · intro hk
    rcases Prod.mk.injEq _ _ _ _ |>.mp hk with ⟨hk1, hk2⟩
    rw [hk1, hk2, zero_smul, zero_smul, add_zero]

/-- `phiBasis2` preserves minimum distance (`d_H(phi(C)) = d_s(C)`). -/
theorem hammingMinDist_phiBasis2_eq_symplecticMinDist2 (w : Module.Basis (Fin 2) F E) (m : ℕ)
    [NeZero m] (lam : F) (C : QTCode2 F m lam) :
    Set.hammingMinDist
        ((constacyclicQuotEquivFun E m (algebraMap F E lam) ''
          (additiveCodeMapPhi2 w m lam C : Set (CQuot E m (algebraMap F E lam))))) =
      symplecticMinDist2 m lam C := by
  let e := constacyclicQuotEquivFun E m (algebraMap F E lam)
  let W : AdditiveCode E (Fin m) := (additiveCodeMapPhi2 w m lam C).map e.toAddMonoidHom
  have himg : e '' (additiveCodeMapPhi2 w m lam C : Set _) = (W : Set (Fin m → E)) := by
    ext v; rfl
  rw [himg, Set.hammingMinDist_eq_sInf_hammingNorm, symplecticMinDist2]
  congr 1; ext d; simp only [Set.mem_ofPred_eq]; constructor
  · rintro ⟨v, hv, hv0, rfl⟩
    obtain ⟨y, hy, rfl⟩ := hv
    obtain ⟨x, hx, rfl⟩ := (mem_additiveCodeMapPhi2 w m lam C y).mp hy
    refine ⟨x, hx, fun hx0 ↦ hv0 (by simp [hx0]), ?_⟩
    exact (hammingNorm_constacyclicQuotEquivFun_phiBasis2 w m lam x).symm
  · rintro ⟨x, hx, hx0, rfl⟩
    refine ⟨e (phiBasis2 w m lam x), ⟨phiBasis2 w m lam x, (mem_additiveCodeMapPhi2 w m lam C _).mpr
      ⟨x, hx, rfl⟩, rfl⟩, fun hv0 ↦ hx0 ((phiBasis2 w m lam).injective (e.injective (by
        simpa using hv0))), ?_⟩
    exact hammingNorm_constacyclicQuotEquivFun_phiBasis2 w m lam x

end BaseMap

section BaseMapCardinality

/-- `symplecticWeight2 m lam x` coincides with `TauCeti.symplecticWeight` on
`qt2PhaseEquiv F m lam x`. -/
theorem symplecticWeight2_eq_symplecticWeight {F : Type*} [Field F] [DecidableEq F] (m : ℕ)
    [NeZero m] (lam : F) (x : CQuot F m lam × CQuot F m lam) :
    symplecticWeight2 m lam x = TauCeti.symplecticWeight (qt2PhaseEquiv F m lam x) := by
  rw [symplecticWeight2, TauCeti.symplecticWeight_def]
  simp only [qt2PhaseEquiv_apply, constacyclicQuotEquivFun_apply, polyToCodeword_apply]

/-- Cardinality of `additiveCodeMapPhi w m lam C` over a finite field `F`: `|phi(C)| = q^k`. -/
theorem natCard_additiveCodeMapPhi {F E : Type*} [Field F] [Finite F] [Field E] [Algebra F E]
    {l : ℕ} (w : Module.Basis (Fin l) F E) (m : ℕ) [NeZero m] (lam : F)
    (C : QTCode F m l lam) :
    Nat.card (additiveCodeMapPhi w m lam C) = Nat.card F ^ Module.finrank F C := by
  let _ : Finite (CQuot F m lam) :=
    Finite.of_equiv (Fin m → F) (constacyclicQuotEquivFun F m lam).symm
  have : Module.Finite F C := Module.Finite.of_finite
  let e : C ≃ additiveCodeMapPhi w m lam C :=
    { toFun := fun x ↦
        ⟨phiBasis w m lam x.1, (mem_additiveCodeMapPhi w m lam C _).mpr ⟨x.1, x.2, rfl⟩⟩
      invFun := fun y ↦ ⟨(phiBasis w m lam).symm y.1, by
        obtain ⟨x, hx, hxy⟩ := (mem_additiveCodeMapPhi w m lam C _).mp y.2
        rw [← hxy, (phiBasis w m lam).symm_apply_apply]
        exact hx⟩
      left_inv := fun x ↦ Subtype.ext ((phiBasis w m lam).symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext ((phiBasis w m lam).apply_symm_apply y.1) }
  have hcard : Nat.card (additiveCodeMapPhi w m lam C) = Nat.card C := Nat.card_congr e.symm
  rw [hcard, Module.natCard_eq_pow_finrank (K := F) (V := C)]

/-- Cardinality of `additiveCodeMapPhi2 w m lam C` over a finite field `F`: `|phi(C)| = q^k`. -/
theorem natCard_additiveCodeMapPhi2 {F E : Type*} [Field F] [Finite F] [Field E] [Algebra F E]
    (w : Module.Basis (Fin 2) F E) (m : ℕ) [NeZero m] (lam : F) (C : QTCode2 F m lam) :
    Nat.card (additiveCodeMapPhi2 w m lam C) = Nat.card F ^ Module.finrank F C := by
  let _ : Finite (CQuot F m lam) :=
    Finite.of_equiv (Fin m → F) (constacyclicQuotEquivFun F m lam).symm
  have : Module.Finite F C := Module.Finite.of_finite
  let e : C ≃ additiveCodeMapPhi2 w m lam C :=
    { toFun := fun x ↦
        ⟨phiBasis2 w m lam x.1, (mem_additiveCodeMapPhi2 w m lam C _).mpr ⟨x.1, x.2, rfl⟩⟩
      invFun := fun y ↦ ⟨(phiBasis2 w m lam).symm y.1, by
        obtain ⟨x, hx, hxy⟩ := (mem_additiveCodeMapPhi2 w m lam C _).mp y.2
        rw [← hxy, (phiBasis2 w m lam).symm_apply_apply]
        exact hx⟩
      left_inv := fun x ↦ Subtype.ext ((phiBasis2 w m lam).symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext ((phiBasis2 w m lam).apply_symm_apply y.1) }
  have hcard : Nat.card (additiveCodeMapPhi2 w m lam C) = Nat.card C := Nat.card_congr e.symm
  rw [hcard, Module.natCard_eq_pow_finrank (K := F) (V := C)]

/-- Remark 8.1 parameter correspondence: over a finite field `F`, `additiveCodeMapPhi2 w m lam C`
has cardinality `Nat.card F ^ Module.finrank F C` and Hamming minimum distance equal to the
symplectic minimum distance of `C`. -/
theorem additiveCodeMapPhi2_params_eq {F E : Type*} [Field F] [Finite F] [DecidableEq F]
    [Field E] [DecidableEq E] [Algebra F E] (w : Module.Basis (Fin 2) F E) (m : ℕ) [NeZero m]
    (lam : F) (C : QTCode2 F m lam) :
    Nat.card (additiveCodeMapPhi2 w m lam C) = Nat.card F ^ Module.finrank F C ∧
      Set.hammingMinDist
          ((constacyclicQuotEquivFun E m (algebraMap F E lam) ''
            (additiveCodeMapPhi2 w m lam C : Set (CQuot E m (algebraMap F E lam))))) =
        symplecticMinDist2 m lam C :=
  ⟨natCard_additiveCodeMapPhi2 w m lam C,
    hammingMinDist_phiBasis2_eq_symplecticMinDist2 w m lam C⟩

end BaseMapCardinality

/-! #### Trace Euclidean and trace Hermitian pairings and duals -/

private lemma polyCirc_map {F E : Type*} [CommRing F] [CommRing E] (f : F →+* E) (m : ℕ) (lam : F)
    (t : F[X]) : polyCirc m (f lam) (t.map f) = (polyCirc m lam t).map f := by
  rw [polyCirc_def, polyCirc_def, Polynomial.map_mul, Polynomial.map_C, reflect_map]

section TracePairings

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

/-- Trace Euclidean inner product `⟨g, f⟩_{te} = Tr_{E/F}(⟨g, f⟩_e)`. -/
noncomputable def traceEuclideanInner (m : ℕ) [NeZero m] (lam : F)
    (g : CQuot E m (algebraMap F E lam)) (f : CQuot E m (algebraMap F E lam⁻¹)) : F :=
  Algebra.trace F E
    (∑ i : Fin m, (reprPoly m (algebraMap F E lam) g).coeff i.1 *
      (reprPoly m (algebraMap F E lam⁻¹) f).coeff i.1)

/-- Pointwise evaluation of `traceEuclideanInner`. -/
@[simp, grind =]
theorem traceEuclideanInner_apply (m : ℕ) [NeZero m] (lam : F)
    (g : CQuot E m (algebraMap F E lam)) (f : CQuot E m (algebraMap F E lam⁻¹)) :
    traceEuclideanInner m lam g f = Algebra.trace F E (∑ i : Fin m,
      (reprPoly m (algebraMap F E lam) g).coeff i.1 *
        (reprPoly m (algebraMap F E lam⁻¹) f).coeff i.1) := by
  rfl

/-- Compatibility of `traceEuclideanInner` with `euclideanInnerQuot` over `E`. -/
theorem traceEuclideanInner_eq_trace_euclideanInnerQuot (m : ℕ) [NeZero m] (lam : F)
    (g : CQuot E m (algebraMap F E lam)) (f : CQuot E m (algebraMap F E lam⁻¹)) :
    traceEuclideanInner m lam g f =
      Algebra.trace F E (euclideanInnerQuot m (algebraMap F E lam) g
        (castCQuot m (map_inv₀ (algebraMap F E) lam) f)) := by
  rw [traceEuclideanInner_apply, euclideanInnerQuot_apply]
  congr 1; refine sum_congr rfl fun i _ ↦ ?_
  rw [reprPoly_castCQuot]

/-- Bilinear expansion of `traceEuclideanInner` in an `F`-basis `w : Module.Basis (Fin l) F E`. -/
theorem traceEuclideanInner_phiBasis {l : ℕ} (w : Module.Basis (Fin l) F E) (m : ℕ) [NeZero m]
    (lam : F) (u : QTMod F m l lam) (v : QTMod F m l lam⁻¹) :
    traceEuclideanInner m lam (phiBasis w m lam u) (phiBasis w m lam⁻¹ v) =
      ∑ i : Fin l, ∑ j : Fin l,
        Algebra.trace F E (w i * w j) * euclideanInnerQuot m lam (u i) (v j) := by
  rw [traceEuclideanInner_apply]
  have hterm : ∀ k : Fin m,
      (reprPoly m (algebraMap F E lam) (phiBasis w m lam u)).coeff k.1 *
        (reprPoly m (algebraMap F E lam⁻¹) (phiBasis w m lam⁻¹ v)).coeff k.1 =
      ∑ i : Fin l, ∑ j : Fin l,
        ((reprPoly m lam (u i)).coeff k.1 * (reprPoly m lam⁻¹ (v j)).coeff k.1) • (w i * w j) := by
    intro k
    rw [reprPoly_phiBasis_coeff, reprPoly_phiBasis_coeff, sum_mul]
    refine sum_congr rfl fun i _ ↦ ?_; rw [mul_sum]
    refine sum_congr rfl fun j _ ↦ ?_; rw [smul_mul_smul_comm]
  simp_rw [hterm]
  rw [Finset.sum_comm, map_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm, map_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  have hsmul : (∑ k : Fin m,
      ((reprPoly m lam (u i)).coeff k.1 * (reprPoly m lam⁻¹ (v j)).coeff k.1) • (w i * w j)) =
      (∑ k : Fin m, (reprPoly m lam (u i)).coeff k.1 * (reprPoly m lam⁻¹ (v j)).coeff k.1) •
        (w i * w j) :=
    Finset.sum_smul.symm
  rw [hsmul, map_smul, smul_eq_mul, mul_comm, euclideanInnerQuot_apply]

/-- Trace Hermitian inner product `⟨g, f⟩_{th} = Tr_{E/F}(∑ i, g_i * σ(f_i))`. -/
noncomputable def traceHermitianInner (σ : E ≃ₐ[F] E) (m : ℕ) [NeZero m] (lam : F)
    (g : CQuot E m (algebraMap F E lam)) (f : CQuot E m (algebraMap F E lam⁻¹)) : F :=
  Algebra.trace F E
    (∑ i : Fin m, (reprPoly m (algebraMap F E lam) g).coeff i.1 *
      σ ((reprPoly m (algebraMap F E lam⁻¹) f).coeff i.1))

/-- Pointwise evaluation of `traceHermitianInner`. -/
@[simp, grind =]
theorem traceHermitianInner_apply (σ : E ≃ₐ[F] E) (m : ℕ) [NeZero m] (lam : F)
    (g : CQuot E m (algebraMap F E lam)) (f : CQuot E m (algebraMap F E lam⁻¹)) :
    traceHermitianInner σ m lam g f = Algebra.trace F E (∑ i : Fin m,
      (reprPoly m (algebraMap F E lam) g).coeff i.1 *
        σ ((reprPoly m (algebraMap F E lam⁻¹) f).coeff i.1)) := by
  rfl

/-- Compatibility of `traceHermitianInner` with `hermitianInnerQuot` over `E`. -/
theorem traceHermitianInner_eq_trace_hermitianInnerQuot (σ : E ≃ₐ[F] E) (m : ℕ) [NeZero m]
    (lam : F) (g : CQuot E m (algebraMap F E lam)) (f : CQuot E m (algebraMap F E lam⁻¹)) :
    traceHermitianInner σ m lam g f =
      Algebra.trace F E (hermitianInnerQuot σ.toRingHom m (algebraMap F E lam) g
        (castCQuot m (show algebraMap F E lam⁻¹ = (σ.toRingHom (algebraMap F E lam))⁻¹ by
          change algebraMap F E lam⁻¹ = (σ (algebraMap F E lam))⁻¹; rw [map_inv₀, σ.commutes])
          f)) := by
  rw [traceHermitianInner_apply, hermitianInnerQuot_apply]
  congr 1; refine sum_congr rfl fun i _ ↦ ?_
  rw [reprPoly_castCQuot]; rfl

/-- Bilinear expansion of `traceHermitianInner` in an `F`-basis `w : Module.Basis (Fin l) F E`. -/
theorem traceHermitianInner_phiBasis {l : ℕ} (w : Module.Basis (Fin l) F E) (σ : E ≃ₐ[F] E)
    (m : ℕ) [NeZero m] (lam : F) (u : QTMod F m l lam) (v : QTMod F m l lam⁻¹) :
    traceHermitianInner σ m lam (phiBasis w m lam u) (phiBasis w m lam⁻¹ v) =
      ∑ i : Fin l, ∑ j : Fin l,
        hermitianTraceForm F E σ (w i) (w j) * euclideanInnerQuot m lam (u i) (v j) := by
  rw [traceHermitianInner_apply]
  have hterm : ∀ k : Fin m,
      (reprPoly m (algebraMap F E lam) (phiBasis w m lam u)).coeff k.1 *
        σ ((reprPoly m (algebraMap F E lam⁻¹) (phiBasis w m lam⁻¹ v)).coeff k.1) =
      ∑ i : Fin l, ∑ j : Fin l,
        ((reprPoly m lam (u i)).coeff k.1 * (reprPoly m lam⁻¹ (v j)).coeff k.1) •
          (w i * σ (w j)) := by
    intro k
    rw [reprPoly_phiBasis_coeff, reprPoly_phiBasis_coeff, map_sum, sum_mul]
    refine sum_congr rfl fun i _ ↦ ?_; rw [mul_sum]
    refine sum_congr rfl fun j _ ↦ ?_; rw [map_smul, smul_mul_smul_comm]
  simp_rw [hterm]
  rw [Finset.sum_comm, map_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm, map_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  have hsmul : (∑ k : Fin m,
      ((reprPoly m lam (u i)).coeff k.1 * (reprPoly m lam⁻¹ (v j)).coeff k.1) •
        (w i * σ (w j))) =
      (∑ k : Fin m, (reprPoly m lam (u i)).coeff k.1 * (reprPoly m lam⁻¹ (v j)).coeff k.1) •
        (w i * σ (w j)) :=
    Finset.sum_smul.symm
  rw [hsmul, map_smul, smul_eq_mul, mul_comm, hermitianTraceForm_apply, euclideanInnerQuot_apply]

/-- Trace Euclidean dual `C_A^{\perp_{te}}` of an additive code `C_A`. -/
noncomputable def traceEuclideanDual (m : ℕ) [NeZero m] (lam : F)
    (C_A : AddSubgroup (CQuot E m (algebraMap F E lam))) :
    AddSubgroup (CQuot E m (algebraMap F E lam⁻¹)) where
  carrier := {f | ∀ c ∈ C_A, ∀ r : CQuot F m lam⁻¹,
    traceEuclideanInner m lam c (cquotAlgMap F E m lam⁻¹ r * f) = 0}
  zero_mem' _ _ _ := by simp [traceEuclideanInner_apply]
  add_mem' {f₁ f₂} hf₁ hf₂ c hc r := by
    rw [← add_zero 0, ← congrArg₂ (· + ·) (hf₁ c hc r) (hf₂ c hc r)]
    simp only [traceEuclideanInner_apply, mul_add, map_add, coeff_add, mul_add, sum_add_distrib]
  neg_mem' {f} hf c hc r := by
    rw [← neg_zero, ← congrArg Neg.neg (hf c hc r)]
    simp only [traceEuclideanInner_apply, mul_neg, map_neg, coeff_neg, mul_neg, sum_neg_distrib]

/-- `traceEuclideanDual m lam C_A` is always an additive `lam⁻¹`-constacyclic code. -/
theorem isAdditiveConstacyclicCode_traceEuclideanDual (m : ℕ) [NeZero m] (lam : F)
    (C_A : AddSubgroup (CQuot E m (algebraMap F E lam))) :
    IsAdditiveConstacyclicCode m lam⁻¹ (traceEuclideanDual m lam C_A) := by
  rintro s f hf c hc r
  rw [← mul_assoc, ← map_mul]
  exact hf c hc (r * s)

/-- Membership in `traceEuclideanDual m lam C_A` when `lam ≠ 0` and `C_A` is additive
`lam`-constacyclic. -/
theorem mem_traceEuclideanDual_iff {m : ℕ} [NeZero m] {lam : F} (hlam : lam ≠ 0)
    {C_A : AddSubgroup (CQuot E m (algebraMap F E lam))}
    (hCA : IsAdditiveConstacyclicCode m lam C_A) {f : CQuot E m (algebraMap F E lam⁻¹)} :
    f ∈ traceEuclideanDual m lam C_A ↔ ∀ c ∈ C_A, traceEuclideanInner m lam c f = 0 := by
  change (∀ c ∈ C_A, ∀ r : CQuot F m lam⁻¹,
    traceEuclideanInner m lam c (cquotAlgMap F E m lam⁻¹ r * f) = 0) ↔ _
  refine ⟨fun hf c hc ↦ by simpa only [map_one, one_mul] using hf c hc 1, fun hf c hc r ↦ ?_⟩
  let t := reprPoly m lam⁻¹ r; have ht : t.natDegree ≤ m := (natDegree_reprPoly_lt m lam⁻¹ r).le
  have hr : r = toCQuot m lam⁻¹ t := (toConstacyclicQuot_reprPoly m lam⁻¹ r).symm
  let tE := t.map (algebraMap F E)
  have htE : tE.natDegree ≤ m := Polynomial.natDegree_map_le.trans ht
  have hlamE : algebraMap F E lam ≠ 0 := (map_ne_zero (algebraMap F E)).mpr hlam
  have hcast_eq : castCQuot m (map_inv₀ (algebraMap F E) lam)
      (cquotAlgMap F E m lam⁻¹ r * f) =
      castCQuot m (map_inv₀ (algebraMap F E) lam) f *
        toCQuot m (algebraMap F E lam)⁻¹ tE := by
    rw [map_mul, hr, cquotAlgMap_toConstacyclicQuot, castCQuot_toConstacyclicQuot, mul_comm]
  have hpoly : polyCirc m (algebraMap F E lam)⁻¹ tE =
      (polyCirc m lam⁻¹ t).map (algebraMap F E) := by
    rw [← map_inv₀ (algebraMap F E) lam, polyCirc_map]
  have heq : traceEuclideanInner m lam c (cquotAlgMap F E m lam⁻¹ r * f) =
      traceEuclideanInner m lam (cquotAlgMap F E m lam (toCQuot m lam (polyCirc m lam⁻¹ t)) * c)
        f := by
    rw [traceEuclideanInner_eq_trace_euclideanInnerQuot,
      traceEuclideanInner_eq_trace_euclideanInnerQuot, hcast_eq,
      euclideanInnerQuot_mul_right hlamE htE, hpoly, cquotAlgMap_toConstacyclicQuot, mul_comm c]
  rw [heq]; exact hf _ (hCA _ c hc)

/-- Trace Hermitian dual `C_A^{\perp_{th}}` of an additive code `C_A`. -/
noncomputable def traceHermitianDual (σ : E ≃ₐ[F] E) (m : ℕ) [NeZero m] (lam : F)
    (C_A : AddSubgroup (CQuot E m (algebraMap F E lam))) :
    AddSubgroup (CQuot E m (algebraMap F E lam⁻¹)) where
  carrier := {f | ∀ c ∈ C_A, ∀ r : CQuot F m lam⁻¹,
    traceHermitianInner σ m lam c (cquotAlgMap F E m lam⁻¹ r * f) = 0}
  zero_mem' _ _ _ := by simp [traceHermitianInner_apply]
  add_mem' {f₁ f₂} hf₁ hf₂ c hc r := by
    rw [← add_zero 0, ← congrArg₂ (· + ·) (hf₁ c hc r) (hf₂ c hc r)]
    simp only [traceHermitianInner_apply, mul_add, map_add, coeff_add, mul_add, sum_add_distrib]
  neg_mem' {f} hf c hc r := by
    rw [← neg_zero, ← congrArg Neg.neg (hf c hc r)]
    simp only [traceHermitianInner_apply, mul_neg, map_neg, coeff_neg, mul_neg, sum_neg_distrib]

/-- `traceHermitianDual σ m lam C_A` is always an additive `lam⁻¹`-constacyclic code. -/
theorem isAdditiveConstacyclicCode_traceHermitianDual (σ : E ≃ₐ[F] E) (m : ℕ) [NeZero m] (lam : F)
    (C_A : AddSubgroup (CQuot E m (algebraMap F E lam))) :
    IsAdditiveConstacyclicCode m lam⁻¹ (traceHermitianDual σ m lam C_A) := by
  rintro s f hf c hc r
  rw [← mul_assoc, ← map_mul]
  exact hf c hc (r * s)

/-- Membership in `traceHermitianDual σ m lam C_A` when `σ` is involutive, `lam ≠ 0`, and `C_A` is
additive `lam`-constacyclic. -/
theorem mem_traceHermitianDual_iff {σ : E ≃ₐ[F] E} (hσ : Function.Involutive σ) {m : ℕ}
    [NeZero m] {lam : F} (hlam : lam ≠ 0) {C_A : AddSubgroup (CQuot E m (algebraMap F E lam))}
    (hCA : IsAdditiveConstacyclicCode m lam C_A) {f : CQuot E m (algebraMap F E lam⁻¹)} :
    f ∈ traceHermitianDual σ m lam C_A ↔ ∀ c ∈ C_A, traceHermitianInner σ m lam c f = 0 := by
  change (∀ c ∈ C_A, ∀ r : CQuot F m lam⁻¹,
    traceHermitianInner σ m lam c (cquotAlgMap F E m lam⁻¹ r * f) = 0) ↔ _
  refine ⟨fun hf c hc ↦ by simpa only [map_one, one_mul] using hf c hc 1, fun hf c hc r ↦ ?_⟩
  let t := reprPoly m lam⁻¹ r; have ht : t.natDegree ≤ m := (natDegree_reprPoly_lt m lam⁻¹ r).le
  have hr : r = toCQuot m lam⁻¹ t := (toConstacyclicQuot_reprPoly m lam⁻¹ r).symm
  let tE := t.map (algebraMap F E)
  have htE : tE.natDegree ≤ m := Polynomial.natDegree_map_le.trans ht
  have hlamE : algebraMap F E lam ≠ 0 := (map_ne_zero (algebraMap F E)).mpr hlam
  let σr : E →+* E := σ.toRingHom
  have hσr : Function.Involutive σr := hσ
  have hcomm_lam : algebraMap F E lam⁻¹ = (σr (algebraMap F E lam))⁻¹ := by
    change algebraMap F E lam⁻¹ = (σ (algebraMap F E lam))⁻¹; rw [map_inv₀, σ.commutes]
  have hmap_tE : tE.map σr = tE := by
    rw [Polynomial.map_map]; congr 1; ext a; exact σ.commutes a
  have hcast_eq : castCQuot m hcomm_lam (cquotAlgMap F E m lam⁻¹ r * f) =
      castCQuot m hcomm_lam f * toCQuot m (σr (algebraMap F E lam))⁻¹ tE := by
    rw [map_mul, hr, cquotAlgMap_toConstacyclicQuot, castCQuot_toConstacyclicQuot, mul_comm]
  have hpoly : polyCirc m (algebraMap F E lam)⁻¹ tE =
      (polyCirc m lam⁻¹ t).map (algebraMap F E) := by
    rw [← map_inv₀ (algebraMap F E) lam, polyCirc_map]
  have heq : traceHermitianInner σ m lam c (cquotAlgMap F E m lam⁻¹ r * f) =
      traceHermitianInner σ m lam (cquotAlgMap F E m lam (toCQuot m lam (polyCirc m lam⁻¹ t)) * c)
        f := by
    rw [traceHermitianInner_eq_trace_hermitianInnerQuot,
      traceHermitianInner_eq_trace_hermitianInnerQuot, hcast_eq]
    change Algebra.trace F E (hermitianInnerQuot σr m (algebraMap F E lam) c _) =
      Algebra.trace F E (hermitianInnerQuot σr m (algebraMap F E lam) _ _)
    rw [hermitianInnerQuot_eq_euclideanInnerQuot_conj σr hσr,
      hermitianInnerQuot_eq_euclideanInnerQuot_conj σr hσr,
      map_mul, conjConstacyclicQuot_toConstacyclicQuot, hmap_tE,
      euclideanInnerQuot_mul_right hlamE htE, hpoly, cquotAlgMap_toConstacyclicQuot, mul_comm c]
  rw [heq]; exact hf _ (hCA _ c hc)

end TracePairings

end Papers.arxiv_2603_06309
