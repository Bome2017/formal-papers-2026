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

public import PaperLib.InformationTheory.Coding.ConstacyclicCode
public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Constacyclic Quotient Rings and Quasi-Twisted Code Correspondence

Formalization of Section 2 of Abdukhalikov and Verma, *Quasi-twisted codes and their connection
with additive constacyclic codes over finite fields* (`arXiv:2603.06309v2`), in Lean under
standard Lean axioms.

## Main declarations

* `ConstacyclicPolyIdeal`, `ConstacyclicQuot`, `toConstacyclicQuot`,
  `toConstacyclicQuot_X_pow_sub_C`, `toConstacyclicQuot_X_pow`, `toConstacyclicQuot_eq_zero_iff`,
  `toConstacyclicQuot_eq_iff`, `mem_span_toConstacyclicQuot_iff_dvd`, `reprPoly`,
  `constacyclicQuotEquivFun`, `finrank_constacyclicQuot`, `constacyclicQuotEquivFun_X_mul`.
* `smul_mem_of_X_smul_mem`, `submoduleOfXSmul`, `QuasiTwistedModule`, `QuasiTwistedCode`,
  `QuasiTwistedCode2`, `prodEquivFinTwo`, `quasiTwistedModuleEquivFun`,
  `exists_quasiTwistedCode_map_eq_iff`.
* `interleavedEquiv`, `quasiTwistedInterleavedEquiv`, `quasiTwistedInterleavedEquiv_X_smul`,
  `exists_quasiTwistedCode_interleaved_eq_iff`: exact interleaved isomorphism identifying
  `R`-submodules of `R^l` with `TauCeti.IsQuasiTwistedCode c l W` on `Fin (m * l) → F`.
* `isConstacyclicCode_map_constacyclicQuotEquivFun`, `exists_ideal_constacyclicQuot_eq_iff`: `l = 1`
  specialization identifying ideals of `R` with `TauCeti.IsConstacyclicCode c W` on `Fin m → F`.
* `castCQuot`, `castQTCode2`: canonical quotient and code transport along `lam₁ = lam₂`.

## Source correspondence

* Section 2: polynomial ring `R = F[x]/⟨x^m - λ⟩`, `λ`-constacyclic codes as ideals of `R`,
  codeword-polynomial identification `(c_{0,0}, ..., c_{m-1,l-1}) ↦ (c_0(x), ..., c_{l-1}(x))`,
  and equivalence between `λ`-quasi-twisted linear codes of length `m * l` and index `l` and
  `R`-submodules of `R^l`.
-/

public section

open Finset Polynomial TauCeti

namespace Papers.arxiv_2603_06309

/-- The principal ideal `⟨X^m - C lam⟩` in `F[X]`. -/
noncomputable abbrev ConstacyclicPolyIdeal (F : Type*) [CommRing F] (m : ℕ) (lam : F) :
    Ideal F[X] :=
  Ideal.span {X ^ m - C lam}

/-- The constacyclic quotient ring `R = F[X] ⧸ ⟨X^m - C lam⟩`. -/
abbrev ConstacyclicQuot (F : Type*) [CommRing F] (m : ℕ) (lam : F) : Type _ :=
  F[X] ⧸ ConstacyclicPolyIdeal F m lam

/-- The canonical quotient ring homomorphism `F[X] →+* ConstacyclicQuot F m lam`. -/
noncomputable abbrev toConstacyclicQuot {F : Type*} [CommRing F] (m : ℕ) (lam : F) :
    F[X] →+* ConstacyclicQuot F m lam :=
  Ideal.Quotient.mk (ConstacyclicPolyIdeal F m lam)

local notation "CQuot" => ConstacyclicQuot
local notation "toCQuot" => toConstacyclicQuot

/-- In `ConstacyclicQuot F m lam`, `X ^ m - C lam` maps to `0`. -/
theorem toConstacyclicQuot_X_pow_sub_C {F : Type*} [CommRing F] (m : ℕ) (lam : F) :
    toCQuot m lam (X ^ m - C lam) = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))

/-- In `ConstacyclicQuot F m lam`, `(toConstacyclicQuot m lam X) ^ m = toCQuot m lam (C lam)`. -/
theorem toConstacyclicQuot_X_pow {F : Type*} [CommRing F] (m : ℕ) (lam : F) :
    (toCQuot m lam X) ^ m = toCQuot m lam (C lam) := by
  rw [← map_pow, ← sub_eq_zero, ← map_sub, toConstacyclicQuot_X_pow_sub_C]

/-- Multiplying by `toConstacyclicQuot m lam (C c)` equals `c • x`. -/
theorem toConstacyclicQuot_C_mul {F : Type*} [CommRing F] (m : ℕ) (lam c : F) (x : CQuot F m lam) :
    toCQuot m lam (C c) * x = c • x := by
  change (algebraMap F (CQuot F m lam) c) * x = c • x; rw [Algebra.smul_def]

/-- A polynomial `f` maps to `0` in `ConstacyclicQuot F m lam` iff `X ^ m - C lam ∣ f`. -/
theorem toConstacyclicQuot_eq_zero_iff {F : Type*} [CommRing F] {m : ℕ} {lam : F} {f : F[X]} :
    toCQuot m lam f = 0 ↔ (X ^ m - C lam) ∣ f := by
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]

/-- Two polynomials have equal images in `ConstacyclicQuot F m lam` iff `X ^ m - C lam ∣ f - g`. -/
theorem toConstacyclicQuot_eq_iff {F : Type*} [CommRing F] {m : ℕ} {lam : F} {f g : F[X]} :
    toCQuot m lam f = toCQuot m lam g ↔ (X ^ m - C lam) ∣ (f - g) := by
  rw [← sub_eq_zero, ← map_sub, toConstacyclicQuot_eq_zero_iff]

/-- Membership in the principal ideal `Ideal.span {toConstacyclicQuot m lam g}` via divisibility. -/
theorem mem_span_toConstacyclicQuot_iff_dvd {F : Type*} [CommRing F] {m : ℕ} {lam : F}
    {g f : F[X]} (hg : g ∣ X ^ m - C lam) :
    toCQuot m lam f ∈ Ideal.span {toCQuot m lam g} ↔ g ∣ f := by
  rw [Ideal.mem_span_singleton]
  refine ⟨fun ⟨q, hq⟩ ↦ ?_, fun ⟨r, hr⟩ ↦ ⟨toCQuot m lam r, by rw [hr, map_mul]⟩⟩
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
  have hq' : toCQuot m lam (g * r) = toCQuot m lam f := by rw [map_mul]; exact hq.symm
  rw [toConstacyclicQuot_eq_iff] at hq'
  exact (dvd_sub_right (dvd_mul_right g r)).mp (dvd_trans hg hq')

private lemma smul_modByMonic {F : Type*} [CommRing F] (c : F) (f : F[X]) {q : F[X]}
    (hq : q.Monic) : (c • f) %ₘ q = c • (f %ₘ q) := by
  rcases subsingleton_or_nontrivial F with _ | _
  · exact Subsingleton.elim _ _
  · refine (div_modByMonic_unique (c • (f /ₘ q)) (c • (f %ₘ q)) hq ⟨?_, ?_⟩).2
    · rw [mul_smul_comm, ← smul_add, modByMonic_add_div]
    · exact (degree_smul_le c (f %ₘ q)).trans_lt (degree_modByMonic_lt f hq)

/-- Canonical degree-`< m` polynomial representative of an element of `ConstacyclicQuot F m lam`. -/
noncomputable def reprPoly {F : Type*} [CommRing F] (m : ℕ) [NeZero m] (lam : F) :
    CQuot F m lam →ₗ[F] F[X] where
  toFun a := Quotient.liftOn' a (fun f : F[X] ↦ f %ₘ (X ^ m - C lam)) fun f g hfg ↦ by
    rw [Submodule.quotientRel_def, Ideal.mem_span_singleton] at hfg
    exact modByMonic_eq_of_dvd_sub (monic_X_pow_sub_C lam (NeZero.ne m)) hfg
  map_add' a b := by
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective b; exact add_modByMonic f g
  map_smul' c a := by
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective a
    exact smul_modByMonic c f (monic_X_pow_sub_C lam (NeZero.ne m))

/-- Evaluating `reprPoly m lam` on `toConstacyclicQuot m lam f` computes `f %ₘ (X ^ m - C lam)`. -/
@[simp, grind =]
theorem reprPoly_toConstacyclicQuot {F : Type*} [CommRing F] (m : ℕ) [NeZero m]
    (lam : F) (f : F[X]) : reprPoly m lam (toCQuot m lam f) = f %ₘ (X ^ m - C lam) := by
  rfl

/-- The canonical representative `reprPoly m lam a` has `degree < m`. -/
theorem degree_reprPoly_lt {F : Type*} [CommRing F] (m : ℕ) [NeZero m] (lam : F)
    (a : CQuot F m lam) : (reprPoly m lam a).degree < (m : WithBot ℕ) := by
  rcases subsingleton_or_nontrivial F with _ | _
  · rw [Subsingleton.elim (reprPoly m lam a) 0, degree_zero]; exact WithBot.bot_lt_coe m
  · obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective a
    rw [reprPoly_toConstacyclicQuot, ← degree_X_pow_sub_C (NeZero.pos m) lam]
    exact degree_modByMonic_lt f (monic_X_pow_sub_C lam (NeZero.ne m))

/-- The canonical representative `reprPoly m lam a` has `natDegree < m`. -/
theorem natDegree_reprPoly_lt {F : Type*} [CommRing F] (m : ℕ) [NeZero m] (lam : F)
    (a : CQuot F m lam) : (reprPoly m lam a).natDegree < m := by
  by_cases ha : reprPoly m lam a = 0
  · rw [ha, natDegree_zero]; exact NeZero.pos m
  · exact (natDegree_lt_iff_degree_lt ha).mpr (degree_reprPoly_lt m lam a)

/-- For `f` of `degree < m`, `reprPoly m lam (toConstacyclicQuot m lam f) = f`. -/
theorem reprPoly_toConstacyclicQuot_of_degree_lt {F : Type*} [CommRing F] {m : ℕ} [NeZero m]
    {lam : F} {f : F[X]} (hf : f.degree < (m : WithBot ℕ)) :
    reprPoly m lam (toCQuot m lam f) = f := by
  rcases subsingleton_or_nontrivial F with _ | _
  · exact Subsingleton.elim _ _
  · rw [reprPoly_toConstacyclicQuot, modByMonic_eq_self_iff (monic_X_pow_sub_C lam (NeZero.ne m)),
      degree_X_pow_sub_C (NeZero.pos m) lam]; exact hf

/-- For `f` of `natDegree < m`, `reprPoly m lam (toConstacyclicQuot m lam f) = f`. -/
theorem reprPoly_toConstacyclicQuot_of_natDegree_lt {F : Type*} [CommRing F] {m : ℕ} [NeZero m]
    {lam : F} {f : F[X]} (hf : f.natDegree < m) : reprPoly m lam (toCQuot m lam f) = f := by
  by_cases hf0 : f = 0
  · simp [hf0]
  · exact reprPoly_toConstacyclicQuot_of_degree_lt ((natDegree_lt_iff_degree_lt hf0).mp hf)

/-- Projecting `reprPoly m lam a` back to `ConstacyclicQuot F m lam` recovers `a`. -/
@[simp, grind =]
theorem toConstacyclicQuot_reprPoly {F : Type*} [CommRing F] (m : ℕ) [NeZero m]
    (lam : F) (a : CQuot F m lam) : toCQuot m lam (reprPoly m lam a) = a := by
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective a
  rw [reprPoly_toConstacyclicQuot, toConstacyclicQuot_eq_iff]
  exact dvd_modByMonic_sub f (X ^ m - C lam)

/-- `reprPoly m lam a = 0` if and only if `a = 0`. -/
@[simp, grind =]
theorem reprPoly_eq_zero_iff {F : Type*} [CommRing F] (m : ℕ) [NeZero m] (lam : F)
    (a : CQuot F m lam) : reprPoly m lam a = 0 ↔ a = 0 :=
  ⟨fun h ↦ by rw [← toConstacyclicQuot_reprPoly m lam a, h, map_zero], fun h ↦ by simp [h]⟩

/-- `F`-linear equivalence between `ConstacyclicQuot F m lam` and `Fin m → F`. -/
noncomputable def constacyclicQuotEquivFun (F : Type*) [CommRing F] (m : ℕ) [NeZero m]
    (lam : F) : CQuot F m lam ≃ₗ[F] (Fin m → F) where
  toFun a := polyToCodeword m (reprPoly m lam a)
  invFun v := toCQuot m lam (codewordToPoly v)
  map_add' _ _ := by simp
  map_smul' _ _ := by simp
  left_inv a := by
    dsimp only
    rw [codewordToPoly_polyToCodeword_of_degree_lt (degree_reprPoly_lt m lam a),
      toConstacyclicQuot_reprPoly]
  right_inv v := by
    dsimp only
    rw [reprPoly_toConstacyclicQuot_of_degree_lt (degree_codewordToPoly_lt v),
      polyToCodeword_codewordToPoly]

/-- Applying `constacyclicQuotEquivFun F m lam` extracts the first `m` coefficients. -/
@[simp, grind =]
theorem constacyclicQuotEquivFun_apply {F : Type*} [CommRing F] (m : ℕ) [NeZero m]
    (lam : F) (a : CQuot F m lam) :
    constacyclicQuotEquivFun F m lam a = polyToCodeword m (reprPoly m lam a) := by
  rfl

/-- Applying `(constacyclicQuotEquivFun F m lam).symm` to `v` projects `codewordToPoly v`. -/
@[simp, grind =]
theorem constacyclicQuotEquivFun_symm_apply {F : Type*} [CommRing F] (m : ℕ) [NeZero m]
    (lam : F) (v : Fin m → F) :
    (constacyclicQuotEquivFun F m lam).symm v = toCQuot m lam (codewordToPoly v) := by
  rfl

/-- `ConstacyclicQuot F m lam` is finite-dimensional over `F`. -/
scoped instance instFiniteDimensionalConstacyclicQuot (F : Type*) [Field F] (m : ℕ) [NeZero m]
    (lam : F) : FiniteDimensional F (CQuot F m lam) :=
  Module.Finite.equiv (constacyclicQuotEquivFun F m lam).symm

/-- Over a field `F`, `Module.finrank F (ConstacyclicQuot F m lam) = m`. -/
theorem finrank_constacyclicQuot (F : Type*) [Field F] (m : ℕ) [NeZero m] (lam : F) :
    Module.finrank F (CQuot F m lam) = m := by
  rw [(constacyclicQuotEquivFun F m lam).finrank_eq, Module.finrank_fin_fun]

/-- Multiplying by `X` in `ConstacyclicQuot` corresponds to `constacyclicShift` on functions. -/
theorem constacyclicQuotEquivFun_X_mul {F : Type*} [CommRing F] (m : ℕ) [NeZero m] (c : Fˣ)
    (a : CQuot F m (c : F)) :
    constacyclicQuotEquivFun F m (c : F) (toCQuot m (c : F) X * a) =
      constacyclicShift F m c (constacyclicQuotEquivFun F m (c : F) a) := by
  apply (constacyclicQuotEquivFun F m (c : F)).symm.injective
  rw [LinearEquiv.symm_apply_apply, constacyclicQuotEquivFun_symm_apply,
    codewordToPoly_constacyclicShift, map_sub, map_mul, map_mul, toConstacyclicQuot_X_pow_sub_C,
    mul_zero, sub_zero, ← constacyclicQuotEquivFun_symm_apply, LinearEquiv.symm_apply_apply]

/-- Closure under `X • ·` implies closure under scalar multiplication by all `ConstacyclicQuot`. -/
theorem smul_mem_of_X_smul_mem {F M : Type*} [CommRing F] [AddCommMonoid M] [Module F M]
    {m : ℕ} {lam : F} [Module (CQuot F m lam) M] [IsScalarTower F (CQuot F m lam) M]
    (W : Submodule F M) (hX : ∀ v ∈ W, toCQuot m lam X • v ∈ W) (r : CQuot F m lam)
    {v : M} (hv : v ∈ W) : r • v ∈ W := by
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective r
  induction f using Polynomial.induction_on generalizing v with
  | C a =>
    change (algebraMap F (CQuot F m lam) a) • v ∈ W; rw [algebraMap_smul]; exact W.smul_mem a hv
  | add p q hp hq =>
    change toCQuot m lam (p + q) • v ∈ W; rw [map_add, add_smul]; exact W.add_mem (hp hv) (hq hv)
  | monomial n a hn =>
    change toCQuot m lam (C a * X ^ (n + 1)) • v ∈ W
    rw [pow_succ, ← mul_assoc, mul_comm _ X, map_mul, mul_smul]; exact hX _ (hn hv)

/-- Promoting an `F`-submodule closed under `X • ·` to a `ConstacyclicQuot F m lam`-submodule. -/
def submoduleOfXSmul {F M : Type*} [CommRing F] [AddCommMonoid M] [Module F M] {m : ℕ} {lam : F}
    [Module (CQuot F m lam) M] [IsScalarTower F (CQuot F m lam) M] (W : Submodule F M)
    (hX : ∀ v ∈ W, toCQuot m lam X • v ∈ W) : Submodule (CQuot F m lam) M where
  carrier := W
  zero_mem' := W.zero_mem
  add_mem' := W.add_mem
  smul_mem' r _ hv := smul_mem_of_X_smul_mem W hX r hv

/-- Membership in `submoduleOfXSmul W hX` coincides with membership in `W`. -/
@[simp, grind =]
theorem mem_submoduleOfXSmul {F M : Type*} [CommRing F] [AddCommMonoid M] [Module F M]
    {m : ℕ} {lam : F} [Module (CQuot F m lam) M] [IsScalarTower F (CQuot F m lam) M]
    (W : Submodule F M) (hX : ∀ v ∈ W, toCQuot m lam X • v ∈ W) {v : M} :
    v ∈ submoduleOfXSmul W hX ↔ v ∈ W := by
  rfl

/-- The ambient index-`l` quasi-twisted module `R^l = Fin l → ConstacyclicQuot F m lam`. -/
abbrev QuasiTwistedModule (F : Type*) [CommRing F] (m l : ℕ) (lam : F) : Type _ :=
  Fin l → CQuot F m lam

/-- An index-`l` `lam`-quasi-twisted code of block length `m` as an `R`-submodule of `R^l`. -/
abbrev QuasiTwistedCode (F : Type*) [CommRing F] (m l : ℕ) (lam : F) : Type _ :=
  Submodule (CQuot F m lam) (QuasiTwistedModule F m l lam)

/-- An index-`2` `lam`-quasi-twisted code of block length `m` as an `R`-submodule of `R × R`. -/
abbrev QuasiTwistedCode2 (F : Type*) [CommRing F] (m : ℕ) (lam : F) : Type _ :=
  Submodule (CQuot F m lam) (CQuot F m lam × CQuot F m lam)

local notation "QTMod" => QuasiTwistedModule
local notation "QTCode" => QuasiTwistedCode
local notation "QTCode2" => QuasiTwistedCode2

/-- Linear equivalence between `R × R` and `Fin 2 → R`. -/
def prodEquivFinTwo (R : Type*) [CommSemiring R] : (R × R) ≃ₗ[R] (Fin 2 → R) where
  toFun x := ![x.1, x.2]
  invFun v := (v 0, v 1)
  map_add' x y := by ext i; fin_cases i <;> rfl
  map_smul' c x := by ext i; fin_cases i <;> rfl
  left_inv _ := rfl
  right_inv v := by ext i; fin_cases i <;> rfl

/-- Applying `prodEquivFinTwo R` to `(a, b)` gives `![a, b]`. -/
@[simp, grind =]
theorem prodEquivFinTwo_apply (R : Type*) [CommSemiring R] (x : R × R) :
    prodEquivFinTwo R x = ![x.1, x.2] := by
  rfl

/-- Applying `(prodEquivFinTwo R).symm` to `v` gives `(v 0, v 1)`. -/
@[simp, grind =]
theorem prodEquivFinTwo_symm_apply (R : Type*) [CommSemiring R] (v : Fin 2 → R) :
    (prodEquivFinTwo R).symm v = (v 0, v 1) := by
  rfl

/-- Componentwise `F`-linear equivalence onto `Fin l → Fin m → F`. -/
noncomputable def quasiTwistedModuleEquivFun (F : Type*) [CommRing F] (m l : ℕ) [NeZero m]
    (lam : F) : QTMod F m l lam ≃ₗ[F] (Fin l → Fin m → F) :=
  LinearEquiv.piCongrRight fun _ ↦ constacyclicQuotEquivFun F m lam

/-- Pointwise evaluation of `quasiTwistedModuleEquivFun`. -/
@[simp, grind =]
theorem quasiTwistedModuleEquivFun_apply {F : Type*} [CommRing F] (m l : ℕ) [NeZero m]
    (lam : F) (v : QTMod F m l lam) (i : Fin l) :
    quasiTwistedModuleEquivFun F m l lam v i = constacyclicQuotEquivFun F m lam (v i) := by
  rfl

/-- Pointwise evaluation of `(quasiTwistedModuleEquivFun F m l lam).symm`. -/
@[simp, grind =]
theorem quasiTwistedModuleEquivFun_symm_apply {F : Type*} [CommRing F] (m l : ℕ) [NeZero m]
    (lam : F) (w : Fin l → Fin m → F) (i : Fin l) :
    (quasiTwistedModuleEquivFun F m l lam).symm w i =
      (constacyclicQuotEquivFun F m lam).symm (w i) := by
  rfl

/-- Under `quasiTwistedModuleEquivFun`, `X • ·` acts by componentwise `constacyclicShift`. -/
theorem quasiTwistedModuleEquivFun_X_smul {F : Type*} [CommRing F] (m l : ℕ) [NeZero m]
    (c : Fˣ) (v : QTMod F m l (c : F)) (i : Fin l) :
    quasiTwistedModuleEquivFun F m l (c : F) (toCQuot m (c : F) X • v) i =
      constacyclicShift F m c (quasiTwistedModuleEquivFun F m l (c : F) v i) :=
  constacyclicQuotEquivFun_X_mul m c (v i)

/-- Characterization of `F`-subspaces of `Fin l → Fin m → F` arising from quasi-twisted codes. -/
theorem exists_quasiTwistedCode_map_eq_iff {F : Type*} [CommRing F] (m l : ℕ) [NeZero m]
    (c : Fˣ) (W : Submodule F (Fin l → Fin m → F)) :
    (∃ C : QTCode F m l (c : F), (C.restrictScalars F).map
      (quasiTwistedModuleEquivFun F m l (c : F)).toLinearMap = W) ↔
      ∀ w ∈ W, (fun i ↦ constacyclicShift F m c (w i)) ∈ W := by
  let e := quasiTwistedModuleEquivFun F m l (c : F); constructor
  · rintro ⟨C, rfl⟩ w ⟨v, hv, rfl⟩; refine ⟨toCQuot m (c : F) X • v, C.smul_mem _ hv, ?_⟩
    ext i j; exact congrFun (quasiTwistedModuleEquivFun_X_smul m l c v i) j
  · intro hshift; let W₀ : Submodule F (QTMod F m l (c : F)) := W.comap e.toLinearMap
    have hX : ∀ v ∈ W₀, toCQuot m (c : F) X • v ∈ W₀ := fun v hv ↦ by
      rw [Submodule.mem_comap] at hv ⊢
      have hfun : e (toCQuot m (c : F) X • v) = fun i ↦ constacyclicShift F m c (e v i) :=
        funext (quasiTwistedModuleEquivFun_X_smul m l c v)
      change e (toCQuot m (c : F) X • v) ∈ W; rw [hfun]; exact hshift _ hv
    refine ⟨submoduleOfXSmul W₀ hX, ?_⟩
    ext w; rw [Submodule.mem_map]
    refine ⟨fun ⟨v, hv, hvw⟩ ↦ hvw ▸ hv, fun hw ↦ ⟨e.symm w, ?_, e.apply_symm_apply w⟩⟩
    change e (e.symm w) ∈ W; rw [e.apply_symm_apply]; exact hw

/-! #### Interleaved codeword identification with `TauCeti.IsQuasiTwistedCode` -/

/-- Interleaved `F`-linear equivalence identifying `(Fin l → Fin m → F)` with `(Fin (m * l) → F)`
via `(c_{0,0}, ..., c_{0,l-1}, c_{1,0}, ..., c_{m-1,l-1})`. -/
def interleavedEquiv (F : Type*) [CommSemiring F] (m l : ℕ) [NeZero l] :
    (Fin l → Fin m → F) ≃ₗ[F] (Fin (m * l) → F) where
  toFun w k :=
    w ⟨k.1 % l, Nat.mod_lt _ (NeZero.pos l)⟩ ⟨k.1 / l, Nat.div_lt_of_lt_mul (by linarith [k.2])⟩
  invFun v i j := v ⟨j.1 * l + i.1, by nlinarith [i.2, j.2]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv w := by
    ext i j
    have hl : 0 < l := NeZero.pos l
    have hmod : (j.1 * l + i.1) % l = i.1 := by
      rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt i.2]
    have hdiv : (j.1 * l + i.1) / l = j.1 := by
      rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hl, Nat.div_eq_of_lt i.2, zero_add]
    simp [hmod, hdiv]
  right_inv v := by
    ext k
    have hdm := Nat.div_add_mod k.1 l
    have heq : k.1 / l * l + k.1 % l = k.1 := by linarith
    exact congrArg v (Fin.ext heq)

/-- Evaluation of `interleavedEquiv`. -/
@[simp, grind =]
theorem interleavedEquiv_apply {F : Type*} [CommSemiring F] (m l : ℕ) [NeZero l]
    (w : Fin l → Fin m → F) (k : Fin (m * l)) :
    interleavedEquiv F m l w k =
      w ⟨k.1 % l, Nat.mod_lt _ (NeZero.pos l)⟩
        ⟨k.1 / l, Nat.div_lt_of_lt_mul (by linarith [k.2])⟩ := by
  rfl

/-- Evaluation of `(interleavedEquiv F m l).symm`. -/
@[simp, grind =]
theorem interleavedEquiv_symm_apply {F : Type*} [CommSemiring F] (m l : ℕ) [NeZero l]
    (v : Fin (m * l) → F) (i : Fin l) (j : Fin m) :
    (interleavedEquiv F m l).symm v i j = v ⟨j.1 * l + i.1, by nlinarith [i.2, j.2]⟩ := by
  rfl

/-- The paper's `F`-linear isomorphism `QTMod F m l lam ≃ₗ[F] (Fin (m * l) → F)`. -/
noncomputable def quasiTwistedInterleavedEquiv (F : Type*) [CommRing F] (m l : ℕ)
    [NeZero m] [NeZero l] (lam : F) : QTMod F m l lam ≃ₗ[F] (Fin (m * l) → F) :=
  (quasiTwistedModuleEquivFun F m l lam).trans (interleavedEquiv F m l)

/-- Evaluation of `quasiTwistedInterleavedEquiv`. -/
@[simp, grind =]
theorem quasiTwistedInterleavedEquiv_apply {F : Type*} [CommRing F] (m l : ℕ)
    [NeZero m] [NeZero l] (lam : F) (v : QTMod F m l lam) :
    quasiTwistedInterleavedEquiv F m l lam v =
      interleavedEquiv F m l (quasiTwistedModuleEquivFun F m l lam v) := by
  rfl

/-- Evaluation of `(quasiTwistedInterleavedEquiv F m l lam).symm`. -/
@[simp, grind =]
theorem quasiTwistedInterleavedEquiv_symm_apply {F : Type*} [CommRing F] (m l : ℕ)
    [NeZero m] [NeZero l] (lam : F) (v : Fin (m * l) → F) :
    (quasiTwistedInterleavedEquiv F m l lam).symm v =
      (quasiTwistedModuleEquivFun F m l lam).symm ((interleavedEquiv F m l).symm v) := by
  rfl

private lemma cyclicShiftPerm_pow_val' {n : ℕ} [NeZero n] (k : ℕ) (j : Fin n) :
    (((cyclicShiftPerm n) ^ k) j : ℕ) = (j.1 + k) % n := by
  induction k with
  | zero => simp [Nat.mod_eq_of_lt j.2]
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, cyclicShiftPerm_apply_val, ih, Nat.mod_add_mod, add_assoc]

private lemma interleavedEquiv_constacyclicShift_pow {F : Type*} [CommRing F] (m l : ℕ)
    [NeZero m] [NeZero l] (c : Fˣ) (w : Fin l → Fin m → F) :
    ((constacyclicShiftEquiv F (m * l) c) ^ l) (interleavedEquiv F m l w) =
      interleavedEquiv F m l (fun i ↦ constacyclicShift F m c (w i)) := by
  have hm : 0 < m := NeZero.pos m; have hl : 0 < l := NeZero.pos l
  have : NeZero (m * l) := ⟨mul_ne_zero (NeZero.ne m) (NeZero.ne l)⟩
  ext k
  rw [constacyclicShiftEquiv_pow_apply, interleavedEquiv_apply, interleavedEquiv_apply,
    constacyclicShift_apply]
  set j : Fin (m * l) := ((cyclicShiftPerm (m * l)) ^ l).symm k
  have hj_mod : (j.1 + l) % (m * l) = k.1 := by
    rw [← cyclicShiftPerm_pow_val' l j, Equiv.apply_symm_apply]
  have hle : l ≤ m * l := Nat.le_mul_of_pos_left l hm
  by_cases hk : k.1 < l
  · have hkdiv : k.1 / l = 0 := Nat.div_eq_of_lt hk
    have hkmod : k.1 % l = k.1 := Nat.mod_eq_of_lt hk
    have hpow : (m * l - 1 - k.1 + l) / (m * l) = 1 := by
      have h1 : m * l - 1 - k.1 + l = (l - 1 - k.1) + 1 * (m * l) := by omega
      rw [h1, Nat.add_mul_div_right _ _ (NeZero.pos (m * l)), Nat.div_eq_of_lt (by omega), zero_add]
    have hj_eq : j.1 = (m - 1) * l + k.1 := by
      have hj_lt : j.1 < m * l := j.2
      have hsub_mul : (m - 1) * l + l = m * l := by
        calc (m - 1) * l + l = (m - 1 + 1) * l := by ring
          _ = m * l := by rw [Nat.sub_add_cancel hm]
      by_cases hjm : j.1 + l < m * l
      · rw [Nat.mod_eq_of_lt hjm] at hj_mod; omega
      · have h2 : j.1 + l = (j.1 + l - m * l) + 1 * (m * l) := by omega
        have hlt2 : j.1 + l - m * l < m * l := by omega
        rw [h2, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt2] at hj_mod; omega
    have hj_modl : j.1 % l = k.1 := by
      rw [hj_eq, Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, hkmod]
    have hj_divl : j.1 / l = m - 1 := by
      rw [hj_eq, add_comm ((m - 1) * l) k.1, Nat.add_mul_div_right k.1 (m - 1) hl,
        Nat.div_eq_of_lt hk, zero_add]
    have hsymm_val : ((cyclicShiftPerm m).symm ⟨0, hm⟩ : ℕ) = m - 1 := by
      rw [cyclicShiftPerm_symm_apply_val]; simp only [zero_add]
      exact Nat.mod_eq_of_lt (Nat.sub_lt hm zero_lt_one)
    simp only [hkdiv, ↓reduceIte, hpow, pow_one]
    have harg1 : (⟨j.1 % l, Nat.mod_lt _ hl⟩ : Fin l) = ⟨k.1 % l, Nat.mod_lt _ hl⟩ :=
      Fin.ext (hj_modl.trans hkmod.symm)
    have harg2 : (⟨j.1 / l, Nat.div_lt_of_lt_mul (by linarith [j.2])⟩ : Fin m) =
        (cyclicShiftPerm m).symm ⟨0, hm⟩ :=
      Fin.ext (hj_divl.trans hsymm_val.symm)
    rw [harg1, harg2]
  · have hkdiv_pos : 0 < k.1 / l := Nat.div_pos (not_lt.mp hk) hl
    have hkdiv_ne : k.1 / l ≠ 0 := Nat.ne_of_gt hkdiv_pos
    have hpow : (m * l - 1 - k.1 + l) / (m * l) = 0 := by apply Nat.div_eq_of_lt; omega
    have hj_eq : j.1 = k.1 - l := by
      have hj_lt : j.1 < m * l := j.2
      by_cases hjm : j.1 + l < m * l
      · rw [Nat.mod_eq_of_lt hjm] at hj_mod; omega
      · have h2 : j.1 + l = (j.1 + l - m * l) + 1 * (m * l) := by omega
        have hlt2 : j.1 + l - m * l < m * l := by omega
        rw [h2, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt2] at hj_mod; omega
    have hj_modl : j.1 % l = k.1 % l := by
      rw [hj_eq, ← Nat.sub_add_cancel (not_lt.mp hk)]
      simp only [add_tsub_cancel_right, Nat.add_mod_right]
    have hj_divl : j.1 / l = k.1 / l - 1 := by
      rw [hj_eq, Nat.div_eq_sub_div hl (not_lt.mp hk), Nat.add_sub_cancel]
    have hsymm_val : ((cyclicShiftPerm m).symm ⟨k.1 / l, Nat.div_lt_of_lt_mul
        (by linarith [k.2])⟩ : ℕ) = k.1 / l - 1 := by
      rw [cyclicShiftPerm_symm_apply_val]
      have hdiv_lt : k.1 / l < m := Nat.div_lt_of_lt_mul (by linarith [k.2])
      have heq : k.1 / l + (m - 1) = (k.1 / l - 1) + 1 * m := by omega
      rw [heq, Nat.add_mul_mod_self_right]
      exact Nat.mod_eq_of_lt (by omega)
    simp only [hkdiv_ne, ↓reduceIte, hpow, pow_zero, Units.val_one, mul_one]
    have harg1 : (⟨j.1 % l, Nat.mod_lt _ hl⟩ : Fin l) = ⟨k.1 % l, Nat.mod_lt _ hl⟩ :=
      Fin.ext hj_modl
    have harg2 : (⟨j.1 / l, Nat.div_lt_of_lt_mul (by linarith [j.2])⟩ : Fin m) =
        (cyclicShiftPerm m).symm ⟨k.1 / l, Nat.div_lt_of_lt_mul (by linarith [k.2])⟩ :=
      Fin.ext (hj_divl.trans hsymm_val.symm)
    rw [harg1, harg2]

/-- Under `quasiTwistedInterleavedEquiv`, multiplication by `X` corresponds to
`(constacyclicShiftEquiv F (m * l) c) ^ l`. -/
theorem quasiTwistedInterleavedEquiv_X_smul {F : Type*} [CommRing F] (m l : ℕ) [NeZero m]
    [NeZero l] (c : Fˣ) (v : QTMod F m l (c : F)) :
    quasiTwistedInterleavedEquiv F m l (c : F) (toCQuot m (c : F) X • v) =
      ((constacyclicShiftEquiv F (m * l) c) ^ l)
        (quasiTwistedInterleavedEquiv F m l (c : F) v) := by
  rw [quasiTwistedInterleavedEquiv_apply, quasiTwistedInterleavedEquiv_apply,
    interleavedEquiv_constacyclicShift_pow]
  congr 1; ext i j
  exact congrFun (quasiTwistedModuleEquivFun_X_smul m l c v i) j

/-- Characterization of `TauCeti.IsQuasiTwistedCode c l W` on `Fin (m * l) → F` as the exact image
of an `R`-submodule `C : QTCode F m l (c : F)` under `quasiTwistedInterleavedEquiv`. -/
theorem exists_quasiTwistedCode_interleaved_eq_iff {F : Type*} [CommRing F] (m l : ℕ)
    [NeZero m] [NeZero l] (c : Fˣ) (W : LinearCode F (Fin (m * l))) :
    (∃ C : QTCode F m l (c : F),
      (C.restrictScalars F).map (quasiTwistedInterleavedEquiv F m l (c : F)).toLinearMap = W) ↔
      IsQuasiTwistedCode c l W := by
  rw [isQuasiTwistedCode_iff]
  let e := quasiTwistedInterleavedEquiv F m l (c : F); constructor
  · rintro ⟨C, rfl⟩ w ⟨v, hv, rfl⟩
    refine ⟨toCQuot m (c : F) X • v, C.smul_mem _ hv, ?_⟩
    exact quasiTwistedInterleavedEquiv_X_smul m l c v
  · intro hqt
    let W₀ : Submodule F (QTMod F m l (c : F)) := W.comap e.toLinearMap
    have hX : ∀ v ∈ W₀, toCQuot m (c : F) X • v ∈ W₀ := fun v hv ↦ by
      rw [Submodule.mem_comap] at hv ⊢
      change e (toCQuot m (c : F) X • v) ∈ W
      rw [quasiTwistedInterleavedEquiv_X_smul m l c v]
      exact hqt _ hv
    refine ⟨submoduleOfXSmul W₀ hX, ?_⟩
    ext w; rw [Submodule.mem_map]
    refine ⟨fun ⟨v, hv, hvw⟩ ↦ hvw ▸ hv, fun hw ↦ ⟨e.symm w, ?_, e.apply_symm_apply w⟩⟩
    change e (e.symm w) ∈ W; rw [e.apply_symm_apply]; exact hw

/-- Under `constacyclicQuotEquivFun F m (c : F)`, the image of every ideal of
`ConstacyclicQuot F m (c : F)` is a `c`-constacyclic linear code on `Fin m`. -/
theorem isConstacyclicCode_map_constacyclicQuotEquivFun {F : Type*} [CommRing F] {m : ℕ}
    [NeZero m] (c : Fˣ) (I : Ideal (CQuot F m (c : F))) :
    IsConstacyclicCode c
      ((I.restrictScalars F).map (constacyclicQuotEquivFun F m (c : F)).toLinearMap) := by
  rintro v ⟨a, ha, rfl⟩
  refine ⟨toCQuot m (c : F) X * a, I.mul_mem_left _ ha, ?_⟩
  exact constacyclicQuotEquivFun_X_mul m c a

/-- Specialization `l = 1` of `exists_quasiTwistedCode_interleaved_eq_iff`: a linear code
`W : LinearCode F (Fin m)` is `c`-constacyclic iff it is the image of an ideal
`I : Ideal (ConstacyclicQuot F m (c : F))` under `constacyclicQuotEquivFun`. -/
theorem exists_ideal_constacyclicQuot_eq_iff {F : Type*} [CommRing F] (m : ℕ) [NeZero m]
    (c : Fˣ) (W : LinearCode F (Fin m)) :
    (∃ I : Ideal (CQuot F m (c : F)),
      (I.restrictScalars F).map (constacyclicQuotEquivFun F m (c : F)).toLinearMap = W) ↔
      IsConstacyclicCode c W := by
  rw [isConstacyclicCode_iff]
  let e := constacyclicQuotEquivFun F m (c : F); constructor
  · rintro ⟨I, rfl⟩
    exact isConstacyclicCode_map_constacyclicQuotEquivFun c I
  · intro hcyc
    let W₀ : Submodule F (CQuot F m (c : F)) := W.comap e.toLinearMap
    have hX : ∀ a ∈ W₀, toCQuot m (c : F) X • a ∈ W₀ := fun a ha ↦ by
      rw [Submodule.mem_comap] at ha ⊢
      change e (toCQuot m (c : F) X * a) ∈ W
      rw [constacyclicQuotEquivFun_X_mul m c a]
      exact hcyc _ ha
    refine ⟨submoduleOfXSmul W₀ hX, ?_⟩
    ext w; rw [Submodule.mem_map]
    refine ⟨fun ⟨a, ha, haw⟩ ↦ haw ▸ ha, fun hw ↦ ⟨e.symm w, ?_, e.apply_symm_apply w⟩⟩
    change e (e.symm w) ∈ W; rw [e.apply_symm_apply]; exact hw

/-- Canonical ring equivalence `ConstacyclicQuot F m lam₁ ≃+* ConstacyclicQuot F m lam₂`
along `lam₁ = lam₂`. -/
noncomputable def castCQuot {F : Type*} [CommRing F] (m : ℕ) {lam₁ lam₂ : F}
    (h : lam₁ = lam₂) : CQuot F m lam₁ ≃+* CQuot F m lam₂ :=
  Ideal.quotEquivOfEq (by rw [h])

/-- Evaluation of `castCQuot m h` on `toConstacyclicQuot m lam₁ f`. -/
@[simp, grind =]
theorem castCQuot_toConstacyclicQuot {F : Type*} [CommRing F] (m : ℕ) {lam₁ lam₂ : F}
    (h : lam₁ = lam₂) (f : F[X]) :
    castCQuot m h (toCQuot m lam₁ f) = toCQuot m lam₂ f := by
  subst h; rfl

/-- Canonical representative compatibility for `castCQuot`. -/
@[simp, grind =]
theorem reprPoly_castCQuot {F : Type*} [CommRing F] (m : ℕ) [NeZero m] {lam₁ lam₂ : F}
    (h : lam₁ = lam₂) (a : CQuot F m lam₁) :
    reprPoly m lam₂ (castCQuot m h a) = reprPoly m lam₁ a := by
  subst h
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective a
  rw [castCQuot_toConstacyclicQuot]

/-- Canonical transport of `QTCode2 F m lam₁` to `QTCode2 F m lam₂` along `lam₁ = lam₂`. -/
noncomputable def castQTCode2 {F : Type*} [CommRing F] (m : ℕ) {lam₁ lam₂ : F}
    (h : lam₁ = lam₂) (C : QTCode2 F m lam₁) : QTCode2 F m lam₂ :=
  Submodule.span (CQuot F m lam₂) ((Prod.map (castCQuot m h) (castCQuot m h)) '' C)

/-- Membership in `castQTCode2 m h C`. -/
@[simp, grind =]
theorem mem_castQTCode2_iff {F : Type*} [CommRing F] (m : ℕ) {lam₁ lam₂ : F} (h : lam₁ = lam₂)
    {C : QTCode2 F m lam₁} {x : CQuot F m lam₂ × CQuot F m lam₂} :
    x ∈ castQTCode2 m h C ↔ (castCQuot m h.symm x.1, castCQuot m h.symm x.2) ∈ C := by
  subst h
  have hid : ∀ z : CQuot F m lam₁, castCQuot m (rfl : lam₁ = lam₁) z = z := fun z ↦ by
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective z
    exact castCQuot_toConstacyclicQuot m rfl f
  have hmap : ∀ y : CQuot F m lam₁ × CQuot F m lam₁,
      Prod.map (castCQuot m (rfl : lam₁ = lam₁)) (castCQuot m (rfl : lam₁ = lam₁)) y = y :=
    fun ⟨a, b⟩ ↦ Prod.ext (hid a) (hid b)
  have himg : Prod.map (castCQuot m (rfl : lam₁ = lam₁)) (castCQuot m (rfl : lam₁ = lam₁)) ''
      (C : Set (CQuot F m lam₁ × CQuot F m lam₁)) = (C : Set _) := by
    ext y; rw [Set.mem_image]
    exact ⟨fun ⟨z, hz, hzy⟩ ↦ (hzy.symm.trans (hmap z)) ▸ hz, fun hy ↦ ⟨y, hy, hmap y⟩⟩
  rw [castQTCode2, himg, Submodule.span_coe_eq_restrictScalars, hid, hid]
  exact Iff.rfl

end Papers.arxiv_2603_06309
