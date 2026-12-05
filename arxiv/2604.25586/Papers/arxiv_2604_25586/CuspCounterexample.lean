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

public import Papers.arxiv_2604_25586.SeriesDefs
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Source Discrepancy Counterexample for Abelian Ideal Complements (`freelem3`)

This module formalizes `Papers.«arxiv-2604.25586».counterexample_freelem3` under standard Lean
axioms: in the infinite-dimensional commutative algebra
`CuspThickening = ℚ[X, Y] / ((Y² - X³)²)` with zero bracket, the principal abelian ideal
`B = (Y² - X³)` satisfies `B ∩ φ(P) = 0` yet admits no subalgebra complement `C`, witnessing the
missing finite-dimensionality hypothesis in Lemma `freelem3` (PDF Lemma 4.23) of
`Jin_Hong_4_27__arxiv.tex` (`arXiv:2604.25586v2`, L1009–1012).

## Source correspondence

From `Jin_Hong_4_27__arxiv.tex` (`arXiv:2604.25586v2`):
- Lemma `\label{freelem3}` (L1009–1012): `counterexample_freelem3`.

## Formalization notes

Documented in `Papers/arxiv-2604.25586/README.md` (`## Formalization Notes`).
-/

@[expose] public section

namespace Papers.arxiv_2604_25586

/-! ### Counterexample to Lemma `freelem3` in Infinite Dimension -/


section FreeLem3Counterexample

/-- The cusp polynomial `Y² - X³ ∈ (ℚ[X])[Y]`. -/
noncomputable def cuspPoly : Polynomial (Polynomial ℚ) :=
  Polynomial.X ^ 2 - Polynomial.C (Polynomial.X ^ 3)

/-- Definitional unfolding of `cuspPoly`. -/
theorem cuspPoly_def :
    cuspPoly = Polynomial.X ^ 2 - Polynomial.C (Polynomial.X ^ 3) := by
  rfl

/-- The ideal `((Y² - X³)²)` in `(ℚ[X])[Y]`. -/
noncomputable def cuspIdeal : Ideal (Polynomial (Polynomial ℚ)) :=
  Ideal.span {cuspPoly ^ 2}

/-- Definitional unfolding of `cuspIdeal`. -/
theorem cuspIdeal_def : cuspIdeal = Ideal.span {cuspPoly ^ 2} := by
  rfl

/-- First-order thickening of the plane cuspidal cubic: `ℚ[X, Y] / ((Y² - X³)²)`. -/
abbrev CuspThickening := Polynomial (Polynomial ℚ) ⧸ cuspIdeal

/-- The principal abelian ideal `(Y² - X³)` inside `CuspThickening`. -/
noncomputable def cuspAbelianIdeal : DialgebraIdeal (LinearMap.mul ℚ CuspThickening) 0 where
  toSubmodule :=
    (Ideal.span {Ideal.Quotient.mk cuspIdeal cuspPoly} : Ideal CuspThickening).restrictScalars ℚ
  mul_mem_left' p {_} hx := Ideal.mul_mem_left _ p hx
  mul_mem_right' {_} p hx := Ideal.mul_mem_right p _ hx
  br_mem_left' _ {_} _ := Submodule.zero_mem _
  br_mem_right' {_} _ _ := Submodule.zero_mem _

/-- Membership in `cuspAbelianIdeal`. -/
theorem mem_cuspAbelianIdeal {x : CuspThickening} :
    x ∈ cuspAbelianIdeal ↔
      ∃ r : Polynomial (Polynomial ℚ), Ideal.Quotient.mk cuspIdeal (r * cuspPoly) = x := by
  change x ∈ (Ideal.span {Ideal.Quotient.mk cuspIdeal cuspPoly} : Ideal CuspThickening) ↔ _
  rw [Ideal.mem_span_singleton, dvd_iff_exists_eq_mul_left]
  constructor
  · rintro ⟨a, rfl⟩
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective a
    exact ⟨r, map_mul (Ideal.Quotient.mk cuspIdeal) r cuspPoly⟩
  · rintro ⟨r, rfl⟩
    exact ⟨Ideal.Quotient.mk cuspIdeal r, (map_mul (Ideal.Quotient.mk cuspIdeal) r cuspPoly).symm⟩

/-- Dual numbers `ℚ[ε]/(ε²)` wrapped in a dedicated structure. -/
@[ext]
structure DualQ where
  /-- Scalar part. -/
  re : ℚ
  /-- Nilpotent `ε`-part. -/
  eps : ℚ

namespace DualQ

/-- `CommRing` structure on `DualQ`. -/
instance instCommRing : CommRing DualQ where
  add a b := ⟨a.re + b.re, a.eps + b.eps⟩
  add_assoc a b c := DualQ.ext (add_assoc a.re b.re c.re) (add_assoc a.eps b.eps c.eps)
  zero := ⟨0, 0⟩
  zero_add a := DualQ.ext (zero_add a.re) (zero_add a.eps)
  add_zero a := DualQ.ext (add_zero a.re) (add_zero a.eps)
  nsmul n a := ⟨n • a.re, n • a.eps⟩
  nsmul_zero a := DualQ.ext (zero_nsmul a.re) (zero_nsmul a.eps)
  nsmul_succ n a := DualQ.ext (succ_nsmul a.re n) (succ_nsmul a.eps n)
  neg a := ⟨-a.re, -a.eps⟩
  zsmul n a := ⟨n • a.re, n • a.eps⟩
  zsmul_zero' a := DualQ.ext (zero_zsmul a.re) (zero_zsmul a.eps)
  zsmul_succ' n a := DualQ.ext (SubNegMonoid.zsmul_succ' n a.re) (SubNegMonoid.zsmul_succ' n a.eps)
  zsmul_neg' n a := DualQ.ext (SubNegMonoid.zsmul_neg' n a.re) (SubNegMonoid.zsmul_neg' n a.eps)
  neg_add_cancel a := DualQ.ext (neg_add_cancel a.re) (neg_add_cancel a.eps)
  add_comm a b := DualQ.ext (add_comm a.re b.re) (add_comm a.eps b.eps)
  mul a b := ⟨a.re * b.re, a.re * b.eps + a.eps * b.re⟩
  left_distrib a b c := by
    apply DualQ.ext
    · exact mul_add a.re b.re c.re
    · change a.re * (b.eps + c.eps) + a.eps * (b.re + c.re) =
        (a.re * b.eps + a.eps * b.re) + (a.re * c.eps + a.eps * c.re)
      ring
  right_distrib a b c := by
    apply DualQ.ext
    · exact add_mul a.re b.re c.re
    · change (a.re + b.re) * c.eps + (a.eps + b.eps) * c.re =
        (a.re * c.eps + a.eps * c.re) + (b.re * c.eps + b.eps * c.re)
      ring
  zero_mul a := by
    apply DualQ.ext
    · exact zero_mul a.re
    · change 0 * a.eps + 0 * a.re = 0
      ring
  mul_zero a := by
    apply DualQ.ext
    · exact mul_zero a.re
    · change a.re * 0 + a.eps * 0 = 0
      ring
  mul_assoc a b c := by
    apply DualQ.ext
    · exact mul_assoc a.re b.re c.re
    · change (a.re * b.re) * c.eps + (a.re * b.eps + a.eps * b.re) * c.re =
        a.re * (b.re * c.eps + b.eps * c.re) + a.eps * (b.re * c.re)
      ring
  one := ⟨1, 0⟩
  one_mul a := by
    apply DualQ.ext
    · exact one_mul a.re
    · change 1 * a.eps + 0 * a.re = a.eps
      ring
  mul_one a := by
    apply DualQ.ext
    · exact mul_one a.re
    · change a.re * 0 + a.eps * 1 = a.eps
      ring
  mul_comm a b := by
    apply DualQ.ext
    · exact mul_comm a.re b.re
    · change a.re * b.eps + a.eps * b.re = b.re * a.eps + b.eps * a.re
      ring

@[simp] theorem zero_re : (0 : DualQ).re = 0 := rfl
@[simp] theorem zero_eps : (0 : DualQ).eps = 0 := rfl
@[simp] theorem one_re : (1 : DualQ).re = 1 := rfl
@[simp] theorem one_eps : (1 : DualQ).eps = 0 := rfl
@[simp] theorem add_re (a b : DualQ) : (a + b).re = a.re + b.re := rfl
@[simp] theorem add_eps (a b : DualQ) : (a + b).eps = a.eps + b.eps := rfl
@[simp] theorem neg_re (a : DualQ) : (-a).re = -a.re := rfl
@[simp] theorem neg_eps (a : DualQ) : (-a).eps = -a.eps := rfl
@[simp] theorem sub_re (a b : DualQ) : (a - b).re = a.re - b.re := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  rfl
@[simp] theorem sub_eps (a b : DualQ) : (a - b).eps = a.eps - b.eps := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  rfl
@[simp] theorem mul_re (a b : DualQ) : (a * b).re = a.re * b.re := rfl
@[simp] theorem mul_eps (a b : DualQ) : (a * b).eps = a.re * b.eps + a.eps * b.re := rfl

/-- `Algebra ℚ` structure on `DualQ`. -/
instance instAlgebra : Algebra ℚ DualQ where
  algebraMap :=
    { toFun := fun q ↦ ⟨q, 0⟩
      map_one' := rfl
      map_mul' := fun _ _ ↦ DualQ.ext rfl (by simp)
      map_zero' := rfl
      map_add' := fun _ _ ↦ DualQ.ext rfl (by simp) }
  smul q a := ⟨q * a.re, q * a.eps⟩
  commutes' q a := DualQ.ext (mul_comm q a.re) (by simp [mul_comm])
  smul_def' q a := by
    apply DualQ.ext
    · rfl
    · change q * a.eps = q * a.eps + 0 * a.re
      ring

@[simp] theorem smul_re (q : ℚ) (a : DualQ) : (q • a).re = q * a.re := rfl
@[simp] theorem smul_eps (q : ℚ) (a : DualQ) : (q • a).eps = q * a.eps := rfl
@[simp] theorem algebraMap_re (q : ℚ) : (algebraMap ℚ DualQ q).re = q := rfl
@[simp] theorem algebraMap_eps (q : ℚ) : (algebraMap ℚ DualQ q).eps = 0 := rfl

end DualQ

private lemma cuspPoly_monic : cuspPoly.Monic := by
  rw [cuspPoly_def]
  exact Polynomial.monic_X_pow_sub_C _ (by norm_num)

private lemma cuspPoly_natDegree : cuspPoly.natDegree = 2 := by
  rw [cuspPoly_def]
  exact Polynomial.natDegree_X_pow_sub_C (R := Polynomial ℚ) _

private lemma cuspPoly_ne_zero : cuspPoly ≠ 0 := cuspPoly_monic.ne_zero

private noncomputable def evalOuter (t : ℚ) : Polynomial ℚ →ₐ[ℚ] DualQ :=
  (Algebra.ofId ℚ DualQ).comp (Polynomial.aeval (t ^ 2))

private lemma evalOuter_apply (t : ℚ) (p : Polynomial ℚ) :
    evalOuter t p = ⟨p.eval (t ^ 2), 0⟩ := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ =>
    rw [map_add, Polynomial.eval_add, ih₁, ih₂]
    apply DualQ.ext
    · simp
    · simp
  | monomial n a =>
    unfold evalOuter
    simp only [AlgHom.comp_apply, Algebra.ofId_apply, Polynomial.aeval_monomial,
      Polynomial.eval_monomial, Algebra.algebraMap_self, RingHom.id_apply]
    rfl

private noncomputable def evalCusp (t : ℚ) : Polynomial (Polynomial ℚ) →ₐ[ℚ] DualQ where
  toRingHom := Polynomial.eval₂RingHom (evalOuter t).toRingHom ⟨t ^ 3, 1⟩
  commutes' q := by
    change Polynomial.eval₂ (evalOuter t).toRingHom ⟨t ^ 3, 1⟩
      (Polynomial.C (Polynomial.C q)) = algebraMap ℚ DualQ q
    rw [Polynomial.eval₂_C]
    exact (evalOuter t).commutes q

private lemma evalCusp_C (t : ℚ) (p : Polynomial ℚ) :
    evalCusp t (Polynomial.C p) = ⟨p.eval (t ^ 2), 0⟩ := by
  unfold evalCusp
  change Polynomial.eval₂ (evalOuter t).toRingHom ⟨t ^ 3, 1⟩ (Polynomial.C p) = _
  rw [Polynomial.eval₂_C]
  exact evalOuter_apply t p

private lemma evalCusp_X (t : ℚ) : evalCusp t Polynomial.X = ⟨t ^ 3, 1⟩ := by
  unfold evalCusp
  change Polynomial.eval₂ (evalOuter t).toRingHom ⟨t ^ 3, 1⟩ Polynomial.X = _
  exact Polynomial.eval₂_X _ _

private lemma evalCusp_cuspPoly (t : ℚ) : evalCusp t cuspPoly = ⟨0, 2 * t ^ 3⟩ := by
  rw [cuspPoly_def, map_sub, map_pow, evalCusp_X, evalCusp_C]
  ext
  · simp [pow_two]
    ring
  · simp [pow_two]
    ring

private noncomputable def cuspPhi (t : ℚ) : CuspThickening →ₐ[ℚ] DualQ :=
  Ideal.Quotient.liftₐ cuspIdeal (evalCusp t) fun a ha ↦ by
    rw [cuspIdeal_def, Ideal.mem_span_singleton] at ha
    rcases ha with ⟨w, rfl⟩
    rw [map_mul, map_pow, evalCusp_cuspPoly]
    have h0 : (⟨0, 2 * t ^ 3⟩ : DualQ) ^ 2 = 0 := DualQ.ext (by simp [pow_two]) (by simp [pow_two])
    rw [h0, zero_mul]

private lemma cuspPhi_mk (t : ℚ) (p : Polynomial (Polynomial ℚ)) :
    cuspPhi t (Ideal.Quotient.mk cuspIdeal p) = evalCusp t p := rfl

private noncomputable def cuspMaxSubalg (t : ℚ) :
    DialgebraSubalgebra (LinearMap.mul ℚ CuspThickening) 0 where
  carrier := {a : CuspThickening | (cuspPhi t a).eps = 0}
  zero_mem' := by simp
  add_mem' ha hb := by
    change (cuspPhi t (_ + _)).eps = 0
    rw [map_add, DualQ.add_eps, ha, hb, add_zero]
  smul_mem' c _ ha := by
    change (cuspPhi t (c • _)).eps = 0
    rw [map_smul, DualQ.smul_eps, ha, mul_zero]
  mul_mem' ha hb := by
    change (cuspPhi t (_ * _)).eps = 0
    rw [map_mul, DualQ.mul_eps, ha, hb]
    ring
  br_mem' _ _ := by simp

private lemma cuspMaxSubalg_isCoatom (t : ℚ) : IsCoatom (cuspMaxSubalg t) := by
  refine ⟨?_, fun T hT ↦ ?_⟩
  · intro htop
    have hmem : Ideal.Quotient.mk cuspIdeal Polynomial.X ∈ cuspMaxSubalg t := by
      rw [htop]
      exact DialgebraSubalgebra.mem_top _
    change (cuspPhi t (Ideal.Quotient.mk cuspIdeal Polynomial.X)).eps = 0 at hmem
    rw [cuspPhi_mk, evalCusp_X] at hmem
    norm_num at hmem
  · have hex : ∃ w ∈ T, w ∉ cuspMaxSubalg t := by
      by_contra hall
      push Not at hall
      exact hT.ne (le_antisymm hT.le hall)
    obtain ⟨w, hwT, hwM⟩ := hex
    have hw_ne : (cuspPhi t w).eps ≠ 0 := hwM
    ext a
    simp only [DialgebraSubalgebra.mem_top, iff_true]
    let c : ℚ := (cuspPhi t a).eps / (cuspPhi t w).eps
    have hsubM : a - c • w ∈ cuspMaxSubalg t := by
      change (cuspPhi t (a - c • w)).eps = 0
      rw [map_sub, map_smul, DualQ.sub_eps, DualQ.smul_eps]
      dsimp [c]
      rw [div_mul_cancel₀ _ hw_ne, sub_self]
    have heq : a = (a - c • w) + c • w := by abel
    rw [heq]
    exact T.add_mem (hT.le hsubM) (T.smul_mem c hwT)

private lemma coeff_comp_X_sq_even (p : Polynomial ℚ) (k : ℕ) :
    (p.comp (Polynomial.X ^ 2)).coeff (2 * k) = p.coeff k := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ =>
    rw [Polynomial.add_comp, Polynomial.coeff_add, Polynomial.coeff_add, ih₁, ih₂]
  | monomial n a =>
    rw [Polynomial.monomial_comp, ← pow_mul, Polynomial.coeff_C_mul_X_pow]
    by_cases h : n = k
    · subst h
      simp
    · have h2 : 2 * k ≠ 2 * n := by omega
      simp [h, h2]

private lemma coeff_comp_X_sq_odd (p : Polynomial ℚ) (k : ℕ) :
    (p.comp (Polynomial.X ^ 2)).coeff (2 * k + 1) = 0 := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ =>
    rw [Polynomial.add_comp, Polynomial.coeff_add, ih₁, ih₂, add_zero]
  | monomial n a =>
    rw [Polynomial.monomial_comp, ← pow_mul, Polynomial.coeff_C_mul_X_pow]
    have h : 2 * k + 1 ≠ 2 * n := by omega
    exact ite_eq_right_iff.mpr fun hc ↦ absurd hc h

private lemma poly_eq_linear_of_natDegree_lt_two (r : Polynomial (Polynomial ℚ))
    (hr : r.natDegree < 2) :
    r = Polynomial.C (r.coeff 0) + Polynomial.C (r.coeff 1) * Polynomial.X := by
  ext n
  match n with
  | 0 => simp
  | 1 => simp
  | n + 2 =>
    have hgt : r.natDegree < n + 2 := by omega
    simp [Polynomial.coeff_eq_zero_of_natDegree_lt hgt]

/-- Counterexample to Lemma `freelem3` (L1009–1012) without finite-dimensionality:
in `CuspThickening` (with zero bracket), the abelian ideal `cuspAbelianIdeal` has trivial
intersection with `φ(P)` yet admits no subalgebra complement. -/
theorem counterexample_freelem3 :
    ∃ B : DialgebraIdeal (LinearMap.mul ℚ CuspThickening) 0,
      IsAbelianSubmodule (LinearMap.mul ℚ CuspThickening) 0 B.toSubmodule ∧
      B ⊓ frattiniIdeal (LinearMap.mul ℚ CuspThickening) 0 = ⊥ ∧
      ¬ ∃ C : DialgebraSubalgebra (LinearMap.mul ℚ CuspThickening) 0,
        IsCompl B.toSubmodule C.toSubmodule := by
  refine ⟨cuspAbelianIdeal, ?_, ?_, ?_⟩
  · rw [isAbelianSubmodule_iff]
    intro x hx y hy
    refine ⟨?_, rfl⟩
    rcases mem_cuspAbelianIdeal.mp hx with ⟨r₁, rfl⟩
    rcases mem_cuspAbelianIdeal.mp hy with ⟨r₂, rfl⟩
    change Ideal.Quotient.mk cuspIdeal (r₁ * cuspPoly) *
      Ideal.Quotient.mk cuspIdeal (r₂ * cuspPoly) = 0
    rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem, cuspIdeal_def, Ideal.mem_span_singleton]
    exact ⟨r₁ * r₂, by ring⟩
  · rw [eq_bot_iff]
    intro x hx
    have hx' := DialgebraIdeal.mem_inf.mp (DialgebraIdeal.mem_toSubmodule.mp hx)
    rcases mem_cuspAbelianIdeal.mp hx'.1 with ⟨p, rfl⟩
    rw [DialgebraIdeal.mem_toSubmodule, DialgebraIdeal.mem_bot, Ideal.Quotient.eq_zero_iff_mem,
      cuspIdeal_def, Ideal.mem_span_singleton]
    have hfrat : Ideal.Quotient.mk cuspIdeal (p * cuspPoly) ∈
        frattiniSubalgebra (LinearMap.mul ℚ CuspThickening) 0 :=
      frattiniIdeal_le_frattiniSubalgebra _ _ (DialgebraIdeal.mem_toSubalgebra.mpr hx'.2)
    have heval_zero : ∀ t : ℚ, t ≠ 0 → (evalCusp t p).re = 0 := by
      intro t ht
      have hmem := (mem_frattiniSubalgebra.mp hfrat) (cuspMaxSubalg t) (cuspMaxSubalg_isCoatom t)
      change (cuspPhi t (Ideal.Quotient.mk cuspIdeal (p * cuspPoly))).eps = 0 at hmem
      rw [cuspPhi_mk, map_mul, evalCusp_cuspPoly, DualQ.mul_eps] at hmem
      simp only [mul_zero, add_zero] at hmem
      have h2t : (2 : ℚ) * t ^ 3 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 3 ht)
      exact (mul_eq_zero.mp hmem).resolve_right h2t
    let q := p /ₘ cuspPoly
    let r := p %ₘ cuspPoly
    have hdiv : r + cuspPoly * q = p := Polynomial.modByMonic_add_div p cuspPoly
    have hcusp_ne_one : cuspPoly ≠ 1 := by
      intro h1
      have := congr_arg Polynomial.natDegree h1
      rw [cuspPoly_natDegree, Polynomial.natDegree_one] at this
      omega
    have hr_deg : r.natDegree < 2 := by
      rw [← cuspPoly_natDegree]
      exact Polynomial.natDegree_modByMonic_lt p cuspPoly_monic hcusp_ne_one
    have hr_lin : r = Polynomial.C (r.coeff 0) + Polynomial.C (r.coeff 1) * Polynomial.X :=
      poly_eq_linear_of_natDegree_lt_two r hr_deg
    let r0 : Polynomial ℚ := r.coeff 0
    let r1 : Polynomial ℚ := r.coeff 1
    let h : Polynomial ℚ :=
      r0.comp (Polynomial.X ^ 2) + r1.comp (Polynomial.X ^ 2) * Polynomial.X ^ 3
    have h_root : ∀ t : ℚ, (Polynomial.X * h).eval t = 0 := by
      intro t
      rw [Polynomial.eval_mul, Polynomial.eval_X]
      by_cases ht : t = 0
      · simp [ht]
      · suffices hh : h.eval t = 0 by simp [hh]
        have hp_re : (evalCusp t p).re = 0 := heval_zero t ht
        rw [← hdiv, map_add, map_mul, evalCusp_cuspPoly, DualQ.add_re, DualQ.mul_re] at hp_re
        simp only [zero_mul, add_zero] at hp_re
        rw [hr_lin, map_add, map_mul, evalCusp_C, evalCusp_C, evalCusp_X, DualQ.add_re,
          DualQ.mul_re] at hp_re
        dsimp [h, r0, r1]
        rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_comp, Polynomial.eval_comp,
          Polynomial.eval_pow, Polynomial.eval_pow, Polynomial.eval_X]
        exact hp_re
    have hXh_zero : Polynomial.X * h = 0 := by
      apply Polynomial.eq_zero_of_infinite_isRoot
      have huniv : ({t : ℚ | (Polynomial.X * h).IsRoot t} : Set ℚ) = Set.univ := by
        ext t
        simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        exact h_root t
      rw [huniv]
      exact Set.infinite_univ
    have hh_zero : h = 0 := (mul_eq_zero.mp hXh_zero).resolve_left Polynomial.X_ne_zero
    have hr0 : r0 = 0 := by
      ext k
      have hk : h.coeff (2 * k) = 0 := by
        rw [hh_zero]
        simp
      dsimp [h] at hk
      rw [coeff_comp_X_sq_even] at hk
      have hodd : (r1.comp (Polynomial.X ^ 2) * Polynomial.X ^ 3).coeff (2 * k) = 0 := by
        rw [Polynomial.coeff_mul_X_pow']
        split_ifs with hge
        · have heq : 2 * k - 3 = 2 * (k - 2) + 1 := by omega
          rw [heq]
          exact coeff_comp_X_sq_odd r1 (k - 2)
        · rfl
      rw [hodd, add_zero] at hk
      simpa using hk
    have hr1 : r1 = 0 := by
      have h1 : r1.comp (Polynomial.X ^ 2) * Polynomial.X ^ 3 = 0 := by
        simpa [h, hr0] using hh_zero
      have h2 : r1.comp (Polynomial.X ^ 2) = 0 :=
        (mul_eq_zero.mp h1).resolve_right (pow_ne_zero 3 Polynomial.X_ne_zero)
      ext k
      have hk := congr_arg (fun f : Polynomial ℚ ↦ f.coeff (2 * k)) h2
      rw [coeff_comp_X_sq_even] at hk
      simpa using hk
    have hr_zero : r = 0 := by
      rw [hr_lin]
      simp [r0, r1, hr0, hr1]
    rw [hr_zero, zero_add] at hdiv
    refine ⟨q, ?_⟩
    rw [← hdiv]
    ring
  · rintro ⟨C, hcompl⟩
    have hsup : cuspAbelianIdeal.toSubmodule ⊔ C.toSubmodule = ⊤ := hcompl.sup_eq_top
    have hinf : cuspAbelianIdeal.toSubmodule ⊓ C.toSubmodule = ⊥ := hcompl.inf_eq_bot
    let xbar : CuspThickening := Ideal.Quotient.mk cuspIdeal (Polynomial.C Polynomial.X)
    let ybar : CuspThickening := Ideal.Quotient.mk cuspIdeal Polynomial.X
    have hxbar : xbar ∈ cuspAbelianIdeal.toSubmodule ⊔ C.toSubmodule := hsup ▸ trivial
    have hybar : ybar ∈ cuspAbelianIdeal.toSubmodule ⊔ C.toSubmodule := hsup ▸ trivial
    rcases Submodule.mem_sup.mp hxbar with ⟨u', hu', c1, hc1, hxc1⟩
    rcases Submodule.mem_sup.mp hybar with ⟨v', hv', c2, hc2, hyc2⟩
    have hu_mem : -u' ∈ cuspAbelianIdeal := cuspAbelianIdeal.neg_mem hu'
    have hv_mem : -v' ∈ cuspAbelianIdeal := cuspAbelianIdeal.neg_mem hv'
    rcases mem_cuspAbelianIdeal.mp hu_mem with ⟨p, hp⟩
    rcases mem_cuspAbelianIdeal.mp hv_mem with ⟨q, hq⟩
    have hc1_eq : c1 = xbar + Ideal.Quotient.mk cuspIdeal (p * cuspPoly) := by
      rw [hp]
      exact eq_add_neg_of_add_eq (add_comm u' c1 ▸ hxc1)
    have hc2_eq : c2 = ybar + Ideal.Quotient.mk cuspIdeal (q * cuspPoly) := by
      rw [hq]
      exact eq_add_neg_of_add_eq (add_comm v' c2 ▸ hyc2)
    have hdiff_C : c2 * c2 - c1 * c1 * c1 ∈ C :=
      C.sub_mem (C.mul_mem hc2 hc2) (C.mul_mem (C.mul_mem hc1 hc1) hc1)
    let w : Polynomial (Polynomial ℚ) :=
      1 + 2 * Polynomial.X * q - 3 * Polynomial.C (Polynomial.X ^ 2) * p
    have hdiff_eq : c2 * c2 - c1 * c1 * c1 = Ideal.Quotient.mk cuspIdeal (w * cuspPoly) := by
      rw [hc1_eq, hc2_eq]
      dsimp [xbar, ybar, w]
      rw [← map_add, ← map_add, ← map_mul, ← map_mul, ← map_mul, ← map_sub,
        Ideal.Quotient.eq]
      rw [cuspIdeal_def, Ideal.mem_span_singleton]
      refine ⟨q ^ 2 - 3 * Polynomial.C Polynomial.X * p ^ 2 - p ^ 3 * cuspPoly, ?_⟩
      rw [cuspPoly_def]
      simp only [map_pow]
      ring
    have hdiff_B : c2 * c2 - c1 * c1 * c1 ∈ cuspAbelianIdeal := by
      rw [hdiff_eq]
      exact mem_cuspAbelianIdeal.mpr ⟨w, rfl⟩
    have hdiff_zero : c2 * c2 - c1 * c1 * c1 = 0 := by
      have hmem : c2 * c2 - c1 * c1 * c1 ∈ cuspAbelianIdeal.toSubmodule ⊓ C.toSubmodule :=
        ⟨hdiff_B, hdiff_C⟩
      rw [hinf] at hmem
      exact (Submodule.mem_bot ℚ).mp hmem
    rw [hdiff_eq, Ideal.Quotient.eq_zero_iff_mem, cuspIdeal_def,
      Ideal.mem_span_singleton] at hdiff_zero
    rcases hdiff_zero with ⟨z, hz⟩
    have hcancel : w = cuspPoly * z := by
      have hz' : w * cuspPoly = (cuspPoly * z) * cuspPoly := by
        calc w * cuspPoly = cuspPoly ^ 2 * z := hz
          _ = (cuspPoly * z) * cuspPoly := by ring
      exact mul_right_cancel₀ cuspPoly_ne_zero hz'
    let ev0 : Polynomial (Polynomial ℚ) →+* ℚ :=
      (Polynomial.evalRingHom 0).comp (Polynomial.evalRingHom 0)
    have hev := congr_arg ev0 hcancel
    have hev_cusp : ev0 cuspPoly = 0 := by
      rw [cuspPoly_def]
      simp [ev0]
    have hev_w : ev0 w = 1 := by
      dsimp [w, ev0]
      simp
    rw [map_mul, hev_cusp, zero_mul, hev_w] at hev
    norm_num at hev

end FreeLem3Counterexample

end Papers.arxiv_2604_25586
