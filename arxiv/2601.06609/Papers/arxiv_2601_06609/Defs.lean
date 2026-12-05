module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anup Kushwaha, Om Prakash, "Symplectic
   Hulls over a Non-Unital Ring", arXiv:2601.06609 (v1), https://arxiv.org/abs/2601.06609.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.Hull
public import PaperLib.InformationTheory.Coding.SymplecticHull
public import Mathlib.Algebra.CharP.Two
public import Mathlib.Data.ZMod.Basic
public import TauCeti.InformationTheory.Coding.Equivalence
public import TauCeti.InformationTheory.Coding.Matrix

/-!
# Foundations for Symplectic Codes over the Non-Unital Ring `E`

This module formalizes the non-unital ring `E` and foundational structures for left `E`-linear
symplectic codes (`Symplectic_Hulls_over_a_Non-Unital_Ring.tex`, Section 2, `arXiv:2601.06609v1`):
`ERing`, coordinate maps (`eSmul`, `piWord`, `torWord`, `f2WordToE`), `ECode` with its
`CompleteLattice`, residue/torsion codes and `ζ`-adic decomposition, generating sets and rank,
symplectic weight and minimum distance, Euclidean/symplectic inner products, left/right/two-sided
symplectic duals and hulls, and niceness / symplectic LCD / parity-check predicates.

## Main declarations

* `ERing`, `ERing.kappa`, `ERing.tau`, `ERing.zeta`, `ERing.pi`, `ERing.idealJ`: the four-element
  non-unital ring `E`, residue map `π : E →ₙ+* ZMod 2`, and maximal ideal `J = {0, ζ}`.
* `ECode`, `ECode.resCode`, `ECode.torCode`, `ECode.resDim`, `ECode.torExcessDim`, `ECode.IsFree`,
  `ECode.resTorEquiv`, `ECode.ofSubmodules`, `ECode.natCard_eCode`: left `E`-linear codes,
  residue/torsion codes, and `ζ`-adic decomposition.
* `eSpan`, `eMulSpan`, `f2Span`, `eGenUnion`, `generatedBy`, `kappaLiftMatrix`,
  `ECode.IsGeneratorMatrix`, `ECode.eRank`, `generatedBy_kappaLiftMatrix`: generating sets,
  generator matrices, and rank.
* `eSympWeight`, `ECode.eSympMinDist`, `eEuclideanInner`, `eSympInner`, `ECode.leftSympDual`,
  `ECode.rightSympDual`, `ECode.sympDual`, `ECode.leftSympHull`, `ECode.rightSympHull`,
  `ECode.sympHull`, `ECode.IsLeftSympNice`, `ECode.IsRightSympNice`, `ECode.IsSympNice`,
  `ECode.IsSympLCD`, `ECode.IsSympParityCheckMatrix`: symplectic metric, duals, hulls, and
  niceness/LCD/parity-check predicates.

## Source correspondence

* `Symplectic_Hulls_over_a_Non-Unital_Ring.tex` (`arXiv:2601.06609v1`, Section 2):
  * Table 1, Section 2 (`ERing`, `ERing.idealJ`, `ERing.pi`,
    `ERing.eq_pi_smul_kappa_add_tor_smul_zeta`).
  * Definition at line 116 (`ECode`), residue/torsion codes (`ECode.resCode`, `ECode.torCode`),
    Remark at line 128 (`ECode.resDim`, `ECode.torExcessDim`), generating sets (`eMulSpan`,
    `f2Span`, `eGenUnion`, `eSpan`), generator and parity-check matrices (`generatedBy`,
    `ECode.IsGeneratorMatrix`, `ECode.IsSympParityCheckMatrix`), freeness and rank
    (`ECode.IsFree`, `ECode.eRank`), symplectic weight and minimum distance (`eSympWeight`,
    `ECode.eSympMinDist`), symplectic inner product (`eSympInner`), duals and hulls
    (`ECode.leftSympDual`, `ECode.rightSympDual`, `ECode.sympDual`, `ECode.leftSympHull`,
    `ECode.rightSympHull`, `ECode.sympHull`), niceness and symplectic LCD (`ECode.IsLeftSympNice`,
    `ECode.IsRightSympNice`, `ECode.IsSympNice`, `ECode.IsSympLCD`).

## Formalization Notes

None for Section 2 definitions (see `README.md#formalization-notes` for Section 3–4 items;
as noted there, `eGenUnion S` equals `eSpan S` on `κ`-lifted and free codes, whereas for mixed
non-free generators `eSpan S` is the generated left `E`-submodule).

All proofs use only standard Lean axioms.
-/

public section

namespace Papers.arxiv_2601_06609

open Matrix

private theorem zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  rcases x with ⟨_ | _ | n, hn⟩
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact False.elim (Nat.not_lt_of_le (Nat.le_add_left 2 n) hn)

/-! ### 1. The non-unital ring `E` -/

/-- The four-element noncommutative non-unital ring `E`, in `ζ`-adic coordinates
`e = res • κ + tor • ζ` over `ZMod 2`. -/
@[ext]
structure ERing where
  /-- The residue coordinate in `ZMod 2`. -/
  res : ZMod 2
  /-- The torsion coordinate in `ZMod 2`. -/
  tor : ZMod 2
  deriving DecidableEq

namespace ERing

private def equivProd : ERing ≃ ZMod 2 × ZMod 2 where
  toFun e := (e.res, e.tor)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instFintype : Fintype ERing :=
  Fintype.ofEquiv (ZMod 2 × ZMod 2)
    { toFun := fun p ↦ ⟨p.1, p.2⟩
      invFun := fun e ↦ (e.res, e.tor)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- `ERing` has cardinality `4`. -/
theorem card_ering : Fintype.card ERing = 4 := by
  rw [Fintype.card_congr equivProd]; decide

instance instZero : Zero ERing := ⟨⟨0, 0⟩⟩
instance instAdd : Add ERing := ⟨fun a b ↦ ⟨a.res + b.res, a.tor + b.tor⟩⟩
instance instNeg : Neg ERing := ⟨fun a ↦ ⟨-a.res, -a.tor⟩⟩
instance instSub : Sub ERing := ⟨fun a b ↦ ⟨a.res - b.res, a.tor - b.tor⟩⟩
instance instSMulNat : SMul ℕ ERing := ⟨fun n a ↦ ⟨n • a.res, n • a.tor⟩⟩
instance instSMulInt : SMul ℤ ERing := ⟨fun z a ↦ ⟨z • a.res, z • a.tor⟩⟩

instance instAddCommGroup : AddCommGroup ERing :=
  Function.Injective.addCommGroup (fun e : ERing ↦ (e.res, e.tor))
    (fun _ _ h ↦ by ext <;> [exact congrArg Prod.fst h; exact congrArg Prod.snd h])
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance instNonUnitalRing : NonUnitalRing ERing where
  mul a b := ⟨a.res * b.res, a.tor * b.res⟩
  left_distrib _ _ _ := by ext <;> exact mul_add _ _ _
  right_distrib _ _ _ := by ext <;> exact add_mul _ _ _
  zero_mul _ := by ext <;> exact zero_mul _
  mul_zero _ := by ext <;> exact mul_zero _
  mul_assoc _ _ _ := by ext <;> exact mul_assoc _ _ _

instance instSMulZMod2 : SMul (ZMod 2) ERing where
  smul c a := ⟨c * a.res, c * a.tor⟩

instance instModuleZMod2 : Module (ZMod 2) ERing where
  one_smul a := by ext <;> exact one_mul _
  mul_smul c d a := by ext <;> exact mul_assoc _ _ _
  smul_zero c := by ext <;> exact mul_zero _
  smul_add c a b := by ext <;> exact mul_add _ _ _
  add_smul c d a := by ext <;> exact add_mul _ _ _
  zero_smul a := by ext <;> exact zero_mul _

@[simp, grind =] theorem zero_res : (0 : ERing).res = 0 := by rfl
@[simp, grind =] theorem zero_tor : (0 : ERing).tor = 0 := by rfl
@[simp, grind =] theorem add_res (a b : ERing) : (a + b).res = a.res + b.res := by rfl
@[simp, grind =] theorem add_tor (a b : ERing) : (a + b).tor = a.tor + b.tor := by rfl
@[grind =] theorem neg_res (a : ERing) : (-a).res = -a.res := by rfl
@[grind =] theorem neg_tor (a : ERing) : (-a).tor = -a.tor := by rfl
@[grind =] theorem sub_res (a b : ERing) : (a - b).res = a.res - b.res := by rfl
@[grind =] theorem sub_tor (a b : ERing) : (a - b).tor = a.tor - b.tor := by rfl
@[simp, grind =] theorem mul_res (a b : ERing) : (a * b).res = a.res * b.res := by rfl
@[simp, grind =] theorem mul_tor (a b : ERing) : (a * b).tor = a.tor * b.res := by rfl
@[simp, grind =] theorem smul_res (c : ZMod 2) (a : ERing) : (c • a).res = c * a.res := by rfl
@[simp, grind =] theorem smul_tor (c : ZMod 2) (a : ERing) : (c • a).tor = c * a.tor := by rfl

/-- The generator `κ` of `ERing`. -/
def kappa : ERing := ⟨1, 0⟩
/-- The nilpotent generator `ζ = κ + τ` of `ERing`. -/
def zeta : ERing := ⟨0, 1⟩
/-- The generator `τ` of `ERing`. -/
def tau : ERing := ⟨1, 1⟩

theorem kappa_def : kappa = ⟨1, 0⟩ := by rfl
theorem zeta_def : zeta = ⟨0, 1⟩ := by rfl
theorem tau_def : tau = ⟨1, 1⟩ := by rfl

@[simp, grind =] theorem kappa_res : kappa.res = 1 := by rfl
@[simp, grind =] theorem kappa_tor : kappa.tor = 0 := by rfl
@[simp, grind =] theorem zeta_res : zeta.res = 0 := by rfl
@[simp, grind =] theorem zeta_tor : zeta.tor = 1 := by rfl
@[simp, grind =] theorem tau_res : tau.res = 1 := by rfl
@[simp, grind =] theorem tau_tor : tau.tor = 1 := by rfl

instance instNontrivial : Nontrivial ERing :=
  ⟨⟨kappa, 0, fun h ↦ by simpa using congrArg res h⟩⟩

@[simp] theorem kappa_ne_zero : kappa ≠ 0 := fun h ↦ by simpa using congrArg res h
@[simp] theorem zeta_ne_zero : zeta ≠ 0 := fun h ↦ by simpa using congrArg tor h
@[simp] theorem tau_ne_zero : tau ≠ 0 := fun h ↦ by simpa using congrArg res h

/-- Every element of `ERing` is one of `0`, `κ`, `τ`, or `ζ`. -/
theorem eq_cases (e : ERing) : e = 0 ∨ e = kappa ∨ e = tau ∨ e = zeta := by
  rcases zmod2_eq_zero_or_one e.res with hr | hr <;>
    rcases zmod2_eq_zero_or_one e.tor with ht | ht
  · exact Or.inl (by ext <;> simp [hr, ht])
  · exact Or.inr (Or.inr (Or.inr (by ext <;> simp [hr, ht])))
  · exact Or.inr (Or.inl (by ext <;> simp [hr, ht]))
  · exact Or.inr (Or.inr (Or.inl (by ext <;> simp [hr, ht])))

@[simp] theorem two_smul_eq_zero (e : ERing) : (2 : ℕ) • e = 0 := by
  rcases eq_cases e with rfl | rfl | rfl | rfl <;> ext <;> decide

@[simp] theorem add_self_eq_zero (e : ERing) : e + e = 0 := by
  rw [← two_nsmul, two_smul_eq_zero]

@[simp] theorem neg_eq_self (e : ERing) : -e = e := by
  rw [neg_eq_iff_add_eq_zero, add_self_eq_zero]

@[simp] theorem sub_eq_add (a b : ERing) : a - b = a + b := by
  rw [sub_eq_add_neg, neg_eq_self]

theorem zeta_eq_kappa_add_tau : zeta = kappa + tau := by ext <;> decide

@[simp] theorem kappa_add_tau : kappa + tau = zeta := zeta_eq_kappa_add_tau.symm
@[simp] theorem tau_add_kappa : tau + kappa = zeta := by rw [add_comm, kappa_add_tau]
@[simp] theorem kappa_add_zeta : kappa + zeta = tau := by ext <;> decide
@[simp] theorem zeta_add_kappa : zeta + kappa = tau := by ext <;> decide
@[simp] theorem tau_add_zeta : tau + zeta = kappa := by ext <;> decide
@[simp] theorem zeta_add_tau : zeta + tau = kappa := by ext <;> decide

@[simp] theorem mul_kappa (e : ERing) : e * kappa = e := by ext <;> simp
@[simp] theorem mul_tau (e : ERing) : e * tau = e := by ext <;> simp
@[simp] theorem mul_zeta (e : ERing) : e * zeta = 0 := by ext <;> simp

theorem kappa_mul_kappa : kappa * kappa = kappa := mul_kappa kappa
theorem kappa_mul_tau : kappa * tau = kappa := mul_tau kappa
theorem kappa_mul_zeta : kappa * zeta = 0 := mul_zeta kappa
theorem tau_mul_kappa : tau * kappa = tau := mul_kappa tau
theorem tau_mul_tau : tau * tau = tau := mul_tau tau
theorem tau_mul_zeta : tau * zeta = 0 := mul_zeta tau
theorem zeta_mul_kappa : zeta * kappa = zeta := mul_kappa zeta
theorem zeta_mul_tau : zeta * tau = zeta := mul_tau zeta
theorem zeta_mul_zeta : zeta * zeta = 0 := mul_zeta zeta

/-- Reduction modulo `J`: the non-unital ring homomorphism `π : E →ₙ+* ZMod 2`. -/
def pi : ERing →ₙ+* ZMod 2 where
  toFun e := e.res
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

/-- Reduction modulo `J` as a `ZMod 2`-linear map. -/
def piLinear : ERing →ₗ[ZMod 2] ZMod 2 where
  toFun e := e.res
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem pi_def : (pi : ERing → ZMod 2) = fun e ↦ e.res := by rfl
theorem piLinear_def : (piLinear : ERing → ZMod 2) = fun e ↦ e.res := by rfl

@[simp, grind =] theorem pi_apply (e : ERing) : e.pi = e.res := by rfl
@[simp, grind =] theorem piLinear_apply (e : ERing) : piLinear e = e.res := by rfl
theorem pi_kappa : kappa.pi = 1 := by rfl
theorem pi_tau : tau.pi = 1 := by rfl
theorem pi_zeta : zeta.pi = 0 := by rfl

@[simp] theorem kappa_mul (e : ERing) : kappa * e = e.pi • kappa := by ext <;> simp
@[simp] theorem tau_mul (e : ERing) : tau * e = e.pi • tau := by ext <;> simp
@[simp] theorem zeta_mul (e : ERing) : zeta * e = e.pi • zeta := by ext <;> simp

theorem mul_eq_pi_smul (a b : ERing) : a * b = b.pi • a := by ext <;> simp [mul_comm]

@[simp]
theorem mul_smul_right (a b : ERing) (c : ZMod 2) : a * (c • b) = c • (a * b) := by
  ext <;> simp [mul_left_comm]

/-- Unique `ζ`-adic decomposition of an element of `ERing`. -/
theorem eq_pi_smul_kappa_add_tor_smul_zeta (e : ERing) :
    e = e.pi • kappa + e.tor • zeta := by
  ext <;> simp

theorem smul_kappa_add_smul_zeta_inj {u₁ v₁ u₂ v₂ : ZMod 2}
    (h : u₁ • kappa + v₁ • zeta = u₂ • kappa + v₂ • zeta) :
    u₁ = u₂ ∧ v₁ = v₂ :=
  ⟨by simpa using congrArg res h, by simpa using congrArg tor h⟩

/-- The unique maximal two-sided ideal `J = {0, ζ}` of `ERing`. -/
def idealJ : Set ERing := {0, zeta}

theorem idealJ_def : idealJ = {0, zeta} := by rfl

@[grind =]
theorem mem_idealJ {e : ERing} : e ∈ idealJ ↔ e = 0 ∨ e = zeta := by rfl

@[simp]
theorem mem_idealJ_iff_pi_eq_zero {e : ERing} : e ∈ idealJ ↔ e.pi = 0 := by
  have hk : kappa ≠ zeta := fun h ↦ by simpa using congrArg res h
  have ht : tau ≠ zeta := fun h ↦ by simpa using congrArg res h
  rcases eq_cases e with rfl | rfl | rfl | rfl <;> simp [mem_idealJ, hk, ht]

theorem idealJ_eq_ker_pi : idealJ = (pi.toAddMonoidHom.ker : Set ERing) := by
  ext e; simp [SetLike.mem_coe, AddMonoidHom.mem_ker]

theorem zero_mem_idealJ : (0 : ERing) ∈ idealJ := Or.inl rfl

theorem add_mem_idealJ {a b : ERing} (ha : a ∈ idealJ) (hb : b ∈ idealJ) : a + b ∈ idealJ := by
  simp only [mem_idealJ_iff_pi_eq_zero, map_add] at ha hb ⊢
  rw [ha, hb, add_zero]

theorem mul_mem_idealJ_left (a : ERing) {e : ERing} (he : e ∈ idealJ) : a * e ∈ idealJ := by
  rw [mem_idealJ_iff_pi_eq_zero, map_mul, mem_idealJ_iff_pi_eq_zero.mp he, mul_zero]

theorem mul_mem_idealJ_right {e : ERing} (he : e ∈ idealJ) (b : ERing) : e * b ∈ idealJ := by
  rw [mem_idealJ_iff_pi_eq_zero, map_mul, mem_idealJ_iff_pi_eq_zero.mp he, zero_mul]

/-- `idealJ` is a maximal proper two-sided ideal of `ERing`. -/
theorem idealJ_maximal {I : Set ERing} (h0 : (0 : ERing) ∈ I)
    (hadd : ∀ a b, a ∈ I → b ∈ I → a + b ∈ I) (hl : ∀ r a, a ∈ I → r * a ∈ I)
    (_ : ∀ a r, a ∈ I → a * r ∈ I) (hsub : idealJ ⊆ I) :
    I = idealJ ∨ I = Set.univ := by
  by_cases h : ∃ e ∈ I, e ∉ idealJ
  · right
    obtain ⟨e, heI, heJ⟩ := h
    have hzetaI : zeta ∈ I := hsub (Or.inr rfl)
    have hepi : e.pi = 1 := by
      rcases zmod2_eq_zero_or_one e.pi with h0' | h1'
      · exact False.elim (heJ (mem_idealJ_iff_pi_eq_zero.mpr h0'))
      · exact h1'
    have hkappaI : kappa ∈ I := by
      have hk := hl kappa e heI
      rwa [kappa_mul, hepi, one_smul] at hk
    have htauI : tau ∈ I := by simpa using hadd kappa zeta hkappaI hzetaI
    ext x
    refine ⟨fun _ ↦ Set.mem_univ x, fun _ ↦ ?_⟩
    rcases eq_cases x with rfl | rfl | rfl | rfl
    · exact h0
    · exact hkappaI
    · exact htauI
    · exact hzetaI
  · left; push Not at h; exact Set.Subset.antisymm h hsub

theorem nonUnitalRingHom_ext {R : Type*} [NonUnitalNonAssocSemiring R]
    {f g : ERing →ₙ+* R} (hk : f kappa = g kappa) (ht : f tau = g tau) : f = g := by
  ext e
  rcases eq_cases e with rfl | rfl | rfl | rfl
  · simp
  · exact hk
  · exact ht
  · rw [zeta_eq_kappa_add_tau, map_add, map_add, hk, ht]

/-- Presentation universal property of `ERing`. -/
theorem exists_nonUnitalRingHom_of_relations {R : Type*} [NonUnitalNonAssocSemiring R]
    {k t : R} (hk2 : k + k = 0) (ht2 : t + t = 0)
    (hkk : k * k = k) (htt : t * t = t) (hkt : k * t = k) (htk : t * k = t) :
    ∃ f : ERing →ₙ+* R, f kappa = k ∧ f tau = t := by
  let z : R := k + t
  have hz2 : z + z = 0 := by
    calc (k + t) + (k + t) = (k + k) + (t + t) := add_add_add_comm k t k t
      _ = 0 := by rw [hk2, ht2, add_zero]
  have hkz : k * z = 0 := by change k * (k + t) = 0; rw [mul_add, hkk, hkt, hk2]
  have htz : t * z = 0 := by change t * (k + t) = 0; rw [mul_add, htk, htt, ht2]
  have hzk : z * k = z := by change (k + t) * k = k + t; rw [add_mul, hkk, htk]
  have hzt : z * t = z := by change (k + t) * t = k + t; rw [add_mul, hkt, htt]
  have hzz : z * z = 0 := by change (k + t) * z = 0; rw [add_mul, hkz, htz, add_zero]
  let val : ERing → R :=
    fun e ↦ if e = 0 then 0 else if e = kappa then k else if e = tau then t else z
  have h0 : val 0 = 0 := by simp [val]
  have hk : val kappa = k := by have h : kappa ≠ 0 := kappa_ne_zero; simp [val, h]
  have ht : val tau = t := by
    have h1 : tau ≠ 0 := tau_ne_zero
    have h2 : tau ≠ kappa := fun h ↦ by simpa using congrArg tor h
    simp [val, h1, h2]
  have hz : val zeta = z := by
    have h1 : zeta ≠ 0 := zeta_ne_zero
    have h2 : zeta ≠ kappa := fun h ↦ by simpa using congrArg res h
    have h3 : zeta ≠ tau := fun h ↦ by simpa using congrArg res h
    simp [val, h1, h2, h3]
  refine ⟨{
    toFun := val
    map_zero' := h0
    map_add' := fun a b ↦ by
      rcases eq_cases a with rfl | rfl | rfl | rfl <;>
        rcases eq_cases b with rfl | rfl | rfl | rfl <;>
        simp only [add_self_eq_zero, kappa_add_tau, tau_add_kappa, kappa_add_zeta,
          zeta_add_kappa, tau_add_zeta, zeta_add_tau, _root_.zero_add, _root_.add_zero,
          h0, hk, ht, hz, hk2, ht2, hz2, z]
      · rw [← add_assoc, hk2, zero_add]
      · rw [add_comm]
      · rw [add_comm k t, ← add_assoc, ht2, zero_add]
      · rw [add_comm (k + t) k, ← add_assoc, hk2, zero_add]
      · rw [add_assoc, ht2, add_zero]
    map_mul' := fun a b ↦ by
      rcases eq_cases a with rfl | rfl | rfl | rfl <;>
        rcases eq_cases b with rfl | rfl | rfl | rfl <;>
        simp [h0, hk, ht, hz, hkk, htt, hkt, htk, hkz, htz, hzk, hzt, hzz]
  }, hk, ht⟩

theorem existsUnique_nonUnitalRingHom_of_relations {R : Type*} [NonUnitalNonAssocSemiring R]
    {k t : R} (hk2 : k + k = 0) (ht2 : t + t = 0)
    (hkk : k * k = k) (htt : t * t = t) (hkt : k * t = k) (htk : t * k = t) :
    ∃! f : ERing →ₙ+* R, f kappa = k ∧ f tau = t := by
  obtain ⟨f, hfk, hft⟩ := exists_nonUnitalRingHom_of_relations hk2 ht2 hkk htt hkt htk
  exact ⟨f, ⟨hfk, hft⟩, fun _ ⟨hgk, hgt⟩ ↦
    nonUnitalRingHom_ext (hgk.trans hfk.symm) (hgt.trans hft.symm)⟩

end ERing

/-! ### 2. Word maps and left `E`-linear codes -/

section WordMaps

variable {ι : Type*}

/-- Left scalar action of `e : ERing` on words in `((ι → ERing) × (ι → ERing))`. -/
def eSmul (e : ERing) (w : (ι → ERing) × (ι → ERing)) : (ι → ERing) × (ι → ERing) :=
  (fun i ↦ e * w.1 i, fun i ↦ e * w.2 i)

theorem eSmul_def (e : ERing) (w : (ι → ERing) × (ι → ERing)) :
    eSmul e w = (fun i ↦ e * w.1 i, fun i ↦ e * w.2 i) := by rfl

@[simp, grind =] theorem eSmul_fst (e : ERing) (w : (ι → ERing) × (ι → ERing)) (i : ι) :
    (eSmul e w).1 i = e * w.1 i := by rfl
@[simp, grind =] theorem eSmul_snd (e : ERing) (w : (ι → ERing) × (ι → ERing)) (i : ι) :
    (eSmul e w).2 i = e * w.2 i := by rfl

@[simp] theorem zero_eSmul (w : (ι → ERing) × (ι → ERing)) : eSmul 0 w = 0 := by ext <;> simp
@[simp] theorem eSmul_zero (e : ERing) : eSmul e (0 : (ι → ERing) × (ι → ERing)) = 0 := by
  ext <;> simp
@[simp] theorem eSmul_add (e : ERing) (w₁ w₂ : (ι → ERing) × (ι → ERing)) :
    eSmul e (w₁ + w₂) = eSmul e w₁ + eSmul e w₂ := by ext <;> simp [mul_add]
@[simp] theorem add_eSmul (e₁ e₂ : ERing) (w : (ι → ERing) × (ι → ERing)) :
    eSmul (e₁ + e₂) w = eSmul e₁ w + eSmul e₂ w := by ext <;> simp [add_mul]
@[simp] theorem eSmul_eSmul (e₁ e₂ : ERing) (w : (ι → ERing) × (ι → ERing)) :
    eSmul e₁ (eSmul e₂ w) = eSmul (e₁ * e₂) w := by ext <;> simp [mul_assoc]
@[simp] theorem eSmul_smul_zmod (e : ERing) (c : ZMod 2) (w : (ι → ERing) × (ι → ERing)) :
    eSmul e (c • w) = c • eSmul e w := by ext <;> simp

/-- Componentwise residue projection `π` on words in `((ι → ERing) × (ι → ERing))`. -/
def piWord (w : (ι → ERing) × (ι → ERing)) : (ι → ZMod 2) × (ι → ZMod 2) :=
  (fun i ↦ (w.1 i).pi, fun i ↦ (w.2 i).pi)

/-- Componentwise torsion coordinate projection on words in `((ι → ERing) × (ι → ERing))`. -/
def torWord (w : (ι → ERing) × (ι → ERing)) : (ι → ZMod 2) × (ι → ZMod 2) :=
  (fun i ↦ (w.1 i).tor, fun i ↦ (w.2 i).tor)

theorem piWord_def (w : (ι → ERing) × (ι → ERing)) :
    piWord w = (fun i ↦ (w.1 i).pi, fun i ↦ (w.2 i).pi) := by rfl
theorem torWord_def (w : (ι → ERing) × (ι → ERing)) :
    torWord w = (fun i ↦ (w.1 i).tor, fun i ↦ (w.2 i).tor) := by rfl

@[simp, grind =] theorem piWord_fst (w : (ι → ERing) × (ι → ERing)) (i : ι) :
    (piWord w).1 i = (w.1 i).pi := by rfl
@[simp, grind =] theorem piWord_snd (w : (ι → ERing) × (ι → ERing)) (i : ι) :
    (piWord w).2 i = (w.2 i).pi := by rfl
@[simp, grind =] theorem torWord_fst (w : (ι → ERing) × (ι → ERing)) (i : ι) :
    (torWord w).1 i = (w.1 i).tor := by rfl
@[simp, grind =] theorem torWord_snd (w : (ι → ERing) × (ι → ERing)) (i : ι) :
    (torWord w).2 i = (w.2 i).tor := by rfl

@[simp] theorem piWord_zero : piWord (0 : (ι → ERing) × (ι → ERing)) = 0 := by rfl
@[simp] theorem torWord_zero : torWord (0 : (ι → ERing) × (ι → ERing)) = 0 := by rfl
@[simp] theorem piWord_add (w₁ w₂ : (ι → ERing) × (ι → ERing)) :
    piWord (w₁ + w₂) = piWord w₁ + piWord w₂ := by rfl
@[simp] theorem torWord_add (w₁ w₂ : (ι → ERing) × (ι → ERing)) :
    torWord (w₁ + w₂) = torWord w₁ + torWord w₂ := by rfl
@[simp] theorem piWord_smul (c : ZMod 2) (w : (ι → ERing) × (ι → ERing)) :
    piWord (c • w) = c • piWord w := by rfl
@[simp] theorem torWord_smul (c : ZMod 2) (w : (ι → ERing) × (ι → ERing)) :
    torWord (c • w) = c • torWord w := by rfl

/-- Embeds a binary word `u : (ι → ZMod 2) × (ι → ZMod 2)` by scaling `k : ERing`. -/
def f2WordToE (k : ERing) (u : (ι → ZMod 2) × (ι → ZMod 2)) : (ι → ERing) × (ι → ERing) :=
  (fun i ↦ u.1 i • k, fun i ↦ u.2 i • k)

theorem f2WordToE_def (k : ERing) (u : (ι → ZMod 2) × (ι → ZMod 2)) :
    f2WordToE k u = (fun i ↦ u.1 i • k, fun i ↦ u.2 i • k) := by rfl

@[simp, grind =] theorem f2WordToE_fst (k : ERing) (u : (ι → ZMod 2) × (ι → ZMod 2)) (i : ι) :
    (f2WordToE k u).1 i = u.1 i • k := by rfl
@[simp, grind =] theorem f2WordToE_snd (k : ERing) (u : (ι → ZMod 2) × (ι → ZMod 2)) (i : ι) :
    (f2WordToE k u).2 i = u.2 i • k := by rfl

@[simp] theorem f2WordToE_zero_left (u : (ι → ZMod 2) × (ι → ZMod 2)) :
    f2WordToE 0 u = 0 := by ext <;> simp
@[simp] theorem f2WordToE_zero_right (k : ERing) :
    f2WordToE k (0 : (ι → ZMod 2) × (ι → ZMod 2)) = 0 := by ext <;> simp
@[simp] theorem f2WordToE_add (k : ERing) (u v : (ι → ZMod 2) × (ι → ZMod 2)) :
    f2WordToE k (u + v) = f2WordToE k u + f2WordToE k v := by ext <;> simp [add_smul]
@[simp] theorem f2WordToE_add_left (k₁ k₂ : ERing) (u : (ι → ZMod 2) × (ι → ZMod 2)) :
    f2WordToE (k₁ + k₂) u = f2WordToE k₁ u + f2WordToE k₂ u := by ext <;> simp [smul_add]
@[simp] theorem f2WordToE_smul (k : ERing) (c : ZMod 2) (u : (ι → ZMod 2) × (ι → ZMod 2)) :
    f2WordToE k (c • u) = c • f2WordToE k u := by ext <;> simp [mul_smul]

@[simp] theorem piWord_f2WordToE (k : ERing) (u : (ι → ZMod 2) × (ι → ZMod 2)) :
    piWord (f2WordToE k u) = k.pi • u := by ext <;> simp [mul_comm]
theorem piWord_f2WordToE_kappa (u : (ι → ZMod 2) × (ι → ZMod 2)) :
    piWord (f2WordToE ERing.kappa u) = u := by simp
theorem piWord_f2WordToE_tau (u : (ι → ZMod 2) × (ι → ZMod 2)) :
    piWord (f2WordToE ERing.tau u) = u := by simp
theorem piWord_f2WordToE_zeta (u : (ι → ZMod 2) × (ι → ZMod 2)) :
    piWord (f2WordToE ERing.zeta u) = 0 := by simp
@[simp] theorem torWord_f2WordToE_kappa (u : (ι → ZMod 2) × (ι → ZMod 2)) :
    torWord (f2WordToE ERing.kappa u) = 0 := by ext <;> simp
@[simp] theorem torWord_f2WordToE_zeta (u : (ι → ZMod 2) × (ι → ZMod 2)) :
    torWord (f2WordToE ERing.zeta u) = u := by ext <;> simp
@[simp] theorem eSmul_f2WordToE (e k : ERing) (u : (ι → ZMod 2) × (ι → ZMod 2)) :
    eSmul e (f2WordToE k u) = f2WordToE (e * k) u := by ext <;> simp
@[simp] theorem kappa_eSmul (w : (ι → ERing) × (ι → ERing)) :
    eSmul ERing.kappa w = f2WordToE ERing.kappa (piWord w) := by ext <;> simp
@[simp] theorem tau_eSmul (w : (ι → ERing) × (ι → ERing)) :
    eSmul ERing.tau w = f2WordToE ERing.tau (piWord w) := by ext <;> simp
@[simp] theorem zeta_eSmul (w : (ι → ERing) × (ι → ERing)) :
    eSmul ERing.zeta w = f2WordToE ERing.zeta (piWord w) := by ext <;> simp

theorem f2WordToE_inj {k : ERing} (hk : k ≠ 0) :
    Function.Injective (f2WordToE (ι := ι) k) := by
  intro u v huv
  have hcoord : ∀ a b : ZMod 2, a • k = b • k → a = b := fun a b hab ↦ by
    rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
      rcases zmod2_eq_zero_or_one b with rfl | rfl
    · rfl
    · exact False.elim (hk (by simpa using hab.symm))
    · exact False.elim (hk (by simpa using hab))
    · rfl
  ext i
  · exact hcoord (u.1 i) (v.1 i) (congrFun (congrArg Prod.fst huv) i)
  · exact hcoord (u.2 i) (v.2 i) (congrFun (congrArg Prod.snd huv) i)

theorem eq_f2WordToE_kappa_add_zeta (w : (ι → ERing) × (ι → ERing)) :
    w = f2WordToE ERing.kappa (piWord w) + f2WordToE ERing.zeta (torWord w) :=
  Prod.ext (funext fun i ↦ ERing.eq_pi_smul_kappa_add_tor_smul_zeta (w.1 i))
    (funext fun i ↦ ERing.eq_pi_smul_kappa_add_tor_smul_zeta (w.2 i))

theorem f2WordToE_kappa_add_zeta_inj {u₁ v₁ u₂ v₂ : (ι → ZMod 2) × (ι → ZMod 2)}
    (h : f2WordToE ERing.kappa u₁ + f2WordToE ERing.zeta v₁ =
      f2WordToE ERing.kappa u₂ + f2WordToE ERing.zeta v₂) :
    u₁ = u₂ ∧ v₁ = v₂ := by
  have hp := congrArg piWord h
  have ht := congrArg torWord h
  simp only [piWord_add, piWord_f2WordToE_kappa, piWord_f2WordToE_zeta, add_zero] at hp
  simp only [torWord_add, torWord_f2WordToE_kappa, torWord_f2WordToE_zeta, zero_add] at ht
  exact ⟨hp, ht⟩

end WordMaps

/-- A left `E`-linear code on index `ι`: a left `ERing`-submodule of
`((ι → ERing) × (ι → ERing))`. -/
@[ext]
structure ECode (ι : Type*) where
  /-- The underlying additive subgroup. -/
  toAddSubgroup : AddSubgroup ((ι → ERing) × (ι → ERing))
  /-- Closure under left `ERing`-scalar multiplication. -/
  smul_mem' : ∀ e : ERing, ∀ ⦃w⦄, w ∈ toAddSubgroup → eSmul e w ∈ toAddSubgroup

namespace ECode

section LatticeAndBasic

variable {ι : Type*}

instance instSetLike : SetLike (ECode ι) ((ι → ERing) × (ι → ERing)) where
  coe C := C.toAddSubgroup
  coe_injective C D h := by cases C; cases D; congr 1; exact SetLike.coe_injective h

instance instPartialOrder : PartialOrder (ECode ι) := .ofSetLike (ECode ι)

instance instAddSubgroupClass : AddSubgroupClass (ECode ι) ((ι → ERing) × (ι → ERing)) where
  zero_mem C := C.toAddSubgroup.zero_mem
  add_mem {C} _ _ ha hb := C.toAddSubgroup.add_mem ha hb
  neg_mem {C} _ ha := C.toAddSubgroup.neg_mem ha

@[simp, grind =] theorem mem_toAddSubgroup {C : ECode ι} {w : (ι → ERing) × (ι → ERing)} :
    w ∈ C.toAddSubgroup ↔ w ∈ C := by exact Iff.rfl

theorem eSmul_mem (C : ECode ι) (e : ERing) {w : (ι → ERing) × (ι → ERing)} (hw : w ∈ C) :
    eSmul e w ∈ C := C.smul_mem' e hw

theorem zmod_smul_mem (C : ECode ι) (c : ZMod 2) {w : (ι → ERing) × (ι → ERing)}
    (hw : w ∈ C) : c • w ∈ C := by
  rcases zmod2_eq_zero_or_one c with rfl | rfl
  · simp [zero_mem C]
  · simpa using hw

theorem sum_mem (C : ECode ι) {α : Type*} (s : Finset α)
    {f : α → (ι → ERing) × (ι → ERing)} (hf : ∀ a ∈ s, f a ∈ C) :
    ∑ a ∈ s, f a ∈ C :=
  Finset.sum_induction f (· ∈ C) (fun _ _ ha hb ↦ add_mem ha hb) (zero_mem C) hf

instance instLattice : Lattice (ECode ι) :=
  { (inferInstance : PartialOrder (ECode ι)) with
    sup := fun C D ↦ ⟨C.toAddSubgroup ⊔ D.toAddSubgroup, fun e w hw ↦ by
      rw [AddSubgroup.mem_sup] at hw ⊢
      obtain ⟨c, hc, d, hd, rfl⟩ := hw
      exact ⟨eSmul e c, C.eSmul_mem e hc, eSmul e d, D.eSmul_mem e hd, (eSmul_add e c d).symm⟩⟩
    le_sup_left := fun _ _ _ hw ↦ AddSubgroup.mem_sup_left hw
    le_sup_right := fun _ _ _ hw ↦ AddSubgroup.mem_sup_right hw
    sup_le := fun _ _ _ hCE hDE _ hw ↦ by
      rw [← mem_toAddSubgroup, AddSubgroup.mem_sup] at hw
      obtain ⟨c, hc, d, hd, rfl⟩ := hw
      exact add_mem (hCE hc) (hDE hd)
    inf := fun C D ↦ ⟨C.toAddSubgroup ⊓ D.toAddSubgroup,
      fun e _ ⟨hc, hd⟩ ↦ ⟨C.eSmul_mem e hc, D.eSmul_mem e hd⟩⟩
    inf_le_left := fun _ _ _ h ↦ h.1
    inf_le_right := fun _ _ _ h ↦ h.2
    le_inf := fun _ _ _ h1 h2 _ hw ↦ ⟨h1 hw, h2 hw⟩ }

instance instCompleteLattice : CompleteLattice (ECode ι) :=
  { (inferInstance : Lattice (ECode ι)) with
    bot := ⟨⊥, fun _ _ h ↦ by simp only [AddSubgroup.mem_bot] at h ⊢; rw [h, eSmul_zero]⟩
    bot_le := fun C _ hw ↦ (AddSubgroup.mem_bot.mp hw).symm ▸ zero_mem C
    top := ⟨⊤, fun _ _ _ ↦ AddSubgroup.mem_top _⟩
    le_top := fun _ _ _ ↦ AddSubgroup.mem_top _
    sInf := fun S ↦ ⟨sInf (toAddSubgroup '' S), fun e w hw ↦ by
      rw [AddSubgroup.mem_sInf] at hw ⊢
      rintro _ ⟨C, hC, rfl⟩
      exact C.eSmul_mem e (hw C.toAddSubgroup ⟨C, hC, rfl⟩)⟩
    isGLB_sInf := fun S ↦
      ⟨fun C hC _ hw ↦ (AddSubgroup.mem_sInf.mp hw) C.toAddSubgroup ⟨C, hC, rfl⟩,
       fun _ hC _ hw ↦ by
        change _ ∈ sInf (toAddSubgroup '' S)
        rw [AddSubgroup.mem_sInf]
        rintro _ ⟨D, hD, rfl⟩
        exact hC hD hw⟩
    sSup := fun S ↦ ⟨sInf (toAddSubgroup '' {D : ECode ι | ∀ C ∈ S, C ≤ D}), fun e w hw ↦ by
      rw [AddSubgroup.mem_sInf] at hw ⊢
      rintro _ ⟨D, hD, rfl⟩
      exact D.eSmul_mem e (hw D.toAddSubgroup ⟨D, hD, rfl⟩)⟩
    isLUB_sSup := fun S ↦
      ⟨fun C hC _ hw ↦ by
        change _ ∈ sInf (toAddSubgroup '' {D : ECode ι | ∀ C ∈ S, C ≤ D})
        rw [AddSubgroup.mem_sInf]
        rintro _ ⟨D, hD, rfl⟩
        exact hD C hC hw,
       fun _ hC _ hw ↦ (AddSubgroup.mem_sInf.mp hw) _ ⟨_, hC, rfl⟩⟩ }

@[simp, grind =] theorem mem_bot {w : (ι → ERing) × (ι → ERing)} :
    w ∈ (⊥ : ECode ι) ↔ w = 0 := by exact AddSubgroup.mem_bot
@[simp] theorem mem_top {w : (ι → ERing) × (ι → ERing)} : w ∈ (⊤ : ECode ι) := by
  change w ∈ (⊤ : AddSubgroup _)
  exact AddSubgroup.mem_top w
@[simp, grind =] theorem mem_inf {C D : ECode ι} {w : (ι → ERing) × (ι → ERing)} :
    w ∈ C ⊓ D ↔ w ∈ C ∧ w ∈ D := by exact Iff.rfl
theorem mem_sup {C D : ECode ι} {w : (ι → ERing) × (ι → ERing)} :
    w ∈ C ⊔ D ↔ ∃ x ∈ C, ∃ y ∈ D, x + y = w := by exact AddSubgroup.mem_sup
@[simp] theorem mem_sInf {S : Set (ECode ι)} {w : (ι → ERing) × (ι → ERing)} :
    w ∈ sInf S ↔ ∀ C ∈ S, w ∈ C := by
  change w ∈ sInf (toAddSubgroup '' S) ↔ _
  rw [AddSubgroup.mem_sInf]
  exact ⟨fun h C hC ↦ h C.toAddSubgroup ⟨C, hC, rfl⟩,
    fun h _ ⟨C, hC, hEq⟩ ↦ hEq ▸ h C hC⟩

/-! ### 3. Residue code, torsion code, freeness, and `ζ`-adic decomposition -/

/-- The residue code `C_Res = {π(w) | w ∈ C}`. -/
def resCode (C : ECode ι) : Submodule (ZMod 2) ((ι → ZMod 2) × (ι → ZMod 2)) where
  carrier := piWord '' (C : Set ((ι → ERing) × (ι → ERing)))
  zero_mem' := ⟨0, zero_mem C, piWord_zero⟩
  add_mem' := by rintro _ _ ⟨w₁, hw₁, rfl⟩ ⟨w₂, hw₂, rfl⟩; exact ⟨_, add_mem hw₁ hw₂, rfl⟩
  smul_mem' := by rintro c _ ⟨w, hw, rfl⟩; exact ⟨c • w, C.zmod_smul_mem c hw, rfl⟩

/-- The torsion code `C_Tor = {v | ζ • v ∈ C}`. -/
def torCode (C : ECode ι) : Submodule (ZMod 2) ((ι → ZMod 2) × (ι → ZMod 2)) where
  carrier := {v | f2WordToE ERing.zeta v ∈ C}
  zero_mem' := by simp [zero_mem C]
  add_mem' := fun hv₁ hv₂ ↦ by simpa [f2WordToE_add] using add_mem hv₁ hv₂
  smul_mem' := fun c _ hv ↦ by simpa [f2WordToE_smul] using C.zmod_smul_mem c hv

theorem resCode_def (C : ECode ι) :
    (C.resCode : Set ((ι → ZMod 2) × (ι → ZMod 2))) =
      piWord '' (C : Set ((ι → ERing) × (ι → ERing))) := by rfl
theorem torCode_def (C : ECode ι) :
    (C.torCode : Set ((ι → ZMod 2) × (ι → ZMod 2))) =
      {v | f2WordToE ERing.zeta v ∈ C} := by rfl

@[simp, grind =] theorem mem_resCode {C : ECode ι} {u : (ι → ZMod 2) × (ι → ZMod 2)} :
    u ∈ C.resCode ↔ ∃ w ∈ C, piWord w = u := by exact Iff.rfl
theorem mem_torCode {C : ECode ι} {v : (ι → ZMod 2) × (ι → ZMod 2)} :
    v ∈ C.torCode ↔ f2WordToE ERing.zeta v ∈ C := by exact Iff.rfl

/-- Dimension `k₁ = dim(C_Res)` of the residue code of `C`. -/
noncomputable def resDim (C : ECode ι) : ℕ :=
  Module.finrank (ZMod 2) C.resCode

/-- Torsion excess dimension `k₂ = dim(C_Tor) - k₁` of `C`. -/
noncomputable def torExcessDim (C : ECode ι) : ℕ :=
  Module.finrank (ZMod 2) C.torCode - C.resDim

/-- An `E`-linear code `C` is *free* when its residue and torsion codes coincide (`k₂ = 0`). -/
def IsFree (C : ECode ι) : Prop := C.resCode = C.torCode

theorem resDim_def (C : ECode ι) :
    C.resDim = Module.finrank (ZMod 2) C.resCode := by rfl
theorem torExcessDim_def (C : ECode ι) :
    C.torExcessDim = Module.finrank (ZMod 2) C.torCode - C.resDim := by rfl
theorem isFree_def (C : ECode ι) : C.IsFree ↔ C.resCode = C.torCode := by exact Iff.rfl

/-- Every codeword in the residue code lies in the torsion code (`C_Res ≤ C_Tor`). -/
theorem resCode_le_torCode (C : ECode ι) : C.resCode ≤ C.torCode := by
  rintro u ⟨w, hw, rfl⟩
  rw [mem_torCode, ← zeta_eSmul]
  exact C.eSmul_mem ERing.zeta hw

/-- `κ`-lifts of residue codewords belong to `C` (`κ C_Res ⊆ C`). -/
theorem f2WordToE_kappa_mem {C : ECode ι} {u : (ι → ZMod 2) × (ι → ZMod 2)}
    (hu : u ∈ C.resCode) : f2WordToE ERing.kappa u ∈ C := by
  obtain ⟨w, hw, rfl⟩ := hu
  rw [← kappa_eSmul]
  exact C.eSmul_mem ERing.kappa hw

@[simp] theorem f2WordToE_kappa_mem_iff {C : ECode ι} {u : (ι → ZMod 2) × (ι → ZMod 2)} :
    f2WordToE ERing.kappa u ∈ C ↔ u ∈ C.resCode :=
  ⟨fun h ↦ ⟨_, h, piWord_f2WordToE_kappa u⟩, f2WordToE_kappa_mem⟩

@[simp, grind =] theorem f2WordToE_zeta_mem_iff {C : ECode ι} {v : (ι → ZMod 2) × (ι → ZMod 2)} :
    f2WordToE ERing.zeta v ∈ C ↔ v ∈ C.torCode := by exact Iff.rfl

/-- A finite-length `ECode` is free if and only if its torsion excess `k₂` vanishes. -/
theorem isFree_iff_torExcessDim_eq_zero [Finite ι] (C : ECode ι) :
    C.IsFree ↔ C.torExcessDim = 0 := by
  rw [isFree_def, torExcessDim_def, resDim_def, Nat.sub_eq_zero_iff_le]
  exact ⟨fun h ↦ by rw [h], fun h ↦ Submodule.eq_of_le_of_finrank_eq C.resCode_le_torCode
    (le_antisymm (Submodule.finrank_mono C.resCode_le_torCode) h)⟩

/-- Decomposition `C = κ C_Res ⊕ ζ C_Tor` at the membership level. -/
theorem mem_iff_exists_res_tor {C : ECode ι} {w : (ι → ERing) × (ι → ERing)} :
    w ∈ C ↔ ∃ u ∈ C.resCode, ∃ v ∈ C.torCode,
      w = f2WordToE ERing.kappa u + f2WordToE ERing.zeta v := by
  constructor
  · intro hw
    have hu : piWord w ∈ C.resCode := ⟨w, hw, rfl⟩
    have hv : torWord w ∈ C.torCode := by
      rw [mem_torCode]
      have hdiff := sub_mem hw (f2WordToE_kappa_mem hu)
      have heq : f2WordToE ERing.zeta (torWord w) = w - f2WordToE ERing.kappa (piWord w) := by
        rw [eq_sub_iff_add_eq', ← eq_f2WordToE_kappa_add_zeta w]
      rwa [heq]
    exact ⟨piWord w, hu, torWord w, hv, eq_f2WordToE_kappa_add_zeta w⟩
  · rintro ⟨u, hu, v, hv, rfl⟩
    exact add_mem (f2WordToE_kappa_mem hu) (mem_torCode.mp hv)

/-- Uniqueness of the `ζ`-adic direct-sum decomposition inside `C`. -/
theorem existsUnique_res_tor_of_mem {C : ECode ι} {w : (ι → ERing) × (ι → ERing)} (hw : w ∈ C) :
    ∃! p : C.resCode × C.torCode,
      w = f2WordToE ERing.kappa p.1 + f2WordToE ERing.zeta p.2 := by
  obtain ⟨u, hu, v, hv, rfl⟩ := mem_iff_exists_res_tor.mp hw
  refine ⟨(⟨u, hu⟩, ⟨v, hv⟩), rfl, fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ heq ↦ ?_⟩
  obtain ⟨hu_eq, hv_eq⟩ := f2WordToE_kappa_add_zeta_inj heq.symm
  exact Prod.ext (Subtype.ext hu_eq) (Subtype.ext hv_eq)

/-- `ZMod 2`-linear equivalence `C ≃ₗ[ZMod 2] C.resCode × C.torCode`. -/
def resTorEquiv (C : ECode ι) : C ≃ₗ[ZMod 2] (C.resCode × C.torCode) where
  toFun w :=
    (⟨piWord w.1, ⟨w.1, w.2, rfl⟩⟩,
     ⟨torWord w.1, by
        rw [mem_torCode]
        have h := sub_mem w.2 (f2WordToE_kappa_mem ⟨w.1, w.2, rfl⟩)
        have heq : w.1 - f2WordToE ERing.kappa (piWord w.1) =
            f2WordToE ERing.zeta (torWord w.1) := by
          symm; rw [eq_sub_iff_add_eq', ← eq_f2WordToE_kappa_add_zeta w.1]
        rwa [heq] at h⟩)
  map_add' _ _ := by ext <;> rfl
  map_smul' _ _ := by ext <;> rfl
  invFun p :=
    ⟨f2WordToE ERing.kappa p.1.1 + f2WordToE ERing.zeta p.2.1,
     add_mem (f2WordToE_kappa_mem p.1.2) (mem_torCode.mp p.2.2)⟩
  left_inv w := Subtype.ext (eq_f2WordToE_kappa_add_zeta w.1).symm
  right_inv p := by
    have h := f2WordToE_kappa_add_zeta_inj
      (eq_f2WordToE_kappa_add_zeta (f2WordToE ERing.kappa p.1.1 + f2WordToE ERing.zeta p.2.1)).symm
    ext
    · exact congrFun (congrArg Prod.fst h.1) _
    · exact congrFun (congrArg Prod.snd h.1) _
    · exact congrFun (congrArg Prod.fst h.2) _
    · exact congrFun (congrArg Prod.snd h.2) _

/-- Constructs a left `E`-linear code from a nested pair `B₁ ≤ B₂` of binary codes. -/
def ofSubmodules (B₁ B₂ : Submodule (ZMod 2) ((ι → ZMod 2) × (ι → ZMod 2)))
    (h : B₁ ≤ B₂) : ECode ι where
  toAddSubgroup :=
    { carrier := {w | piWord w ∈ B₁ ∧ torWord w ∈ B₂}
      zero_mem' := ⟨B₁.zero_mem, B₂.zero_mem⟩
      add_mem' := fun ⟨ha₁, ha₂⟩ ⟨hb₁, hb₂⟩ ↦ ⟨B₁.add_mem ha₁ hb₁, B₂.add_mem ha₂ hb₂⟩
      neg_mem' := fun {a} ha ↦ by
        have hneg : -a = a := by ext <;> simp
        rwa [hneg] }
  smul_mem' := fun e w ⟨hw₁, hw₂⟩ ↦ by
    have hdec : eSmul e w =
        f2WordToE ERing.kappa (e.pi • piWord w) + f2WordToE ERing.zeta (e.tor • piWord w) := by
      calc eSmul e w
          = eSmul e (f2WordToE ERing.kappa (piWord w) + f2WordToE ERing.zeta (torWord w)) := by
              rw [← eq_f2WordToE_kappa_add_zeta w]
        _ = f2WordToE e (piWord w) := by simp [eSmul_add]
        _ = f2WordToE (e.pi • ERing.kappa + e.tor • ERing.zeta) (piWord w) := by
              rw [← e.eq_pi_smul_kappa_add_tor_smul_zeta]
        _ = f2WordToE ERing.kappa (e.pi • piWord w) +
              f2WordToE ERing.zeta (e.tor • piWord w) := by
              rw [f2WordToE_add_left]; ext <;> simp [mul_comm]
    have hp : piWord (eSmul e w) = e.pi • piWord w := by
      rw [hdec, piWord_add, piWord_f2WordToE, piWord_f2WordToE]; simp
    have ht : torWord (eSmul e w) = e.tor • piWord w := by
      rw [hdec, torWord_add, torWord_f2WordToE_kappa, torWord_f2WordToE_zeta, zero_add]
    exact ⟨hp ▸ B₁.smul_mem _ hw₁, ht ▸ B₂.smul_mem _ (h hw₁)⟩

@[simp, grind =] theorem mem_ofSubmodules
    {B₁ B₂ : Submodule (ZMod 2) ((ι → ZMod 2) × (ι → ZMod 2))} {h : B₁ ≤ B₂}
    {w : (ι → ERing) × (ι → ERing)} :
    w ∈ ofSubmodules B₁ B₂ h ↔ piWord w ∈ B₁ ∧ torWord w ∈ B₂ := by exact Iff.rfl

@[simp] theorem resCode_ofSubmodules
    (B₁ B₂ : Submodule (ZMod 2) ((ι → ZMod 2) × (ι → ZMod 2))) (h : B₁ ≤ B₂) :
    (ofSubmodules B₁ B₂ h).resCode = B₁ := by
  ext u
  rw [mem_resCode]
  refine ⟨fun ⟨_, ⟨hw₁, _⟩, heq⟩ ↦ heq ▸ hw₁, fun hu ↦ ⟨f2WordToE ERing.kappa u, ?_, by simp⟩⟩
  rw [mem_ofSubmodules]
  simp [hu, B₂.zero_mem]

@[simp] theorem torCode_ofSubmodules
    (B₁ B₂ : Submodule (ZMod 2) ((ι → ZMod 2) × (ι → ZMod 2))) (h : B₁ ≤ B₂) :
    (ofSubmodules B₁ B₂ h).torCode = B₂ := by
  ext v
  rw [mem_torCode, mem_ofSubmodules]
  simp [B₁.zero_mem]

theorem eq_ofSubmodules (C : ECode ι) :
    C = ofSubmodules C.resCode C.torCode C.resCode_le_torCode := by
  refine SetLike.ext fun w ↦ ?_
  rw [mem_ofSubmodules, mem_iff_exists_res_tor]
  constructor
  · rintro ⟨u, hu, v, hv, rfl⟩
    simp [hu, hv]
  · rintro ⟨hu, hv⟩
    exact ⟨piWord w, hu, torWord w, hv, eq_f2WordToE_kappa_add_zeta w⟩

theorem ext_resCode_torCode {C D : ECode ι} :
    C = D ↔ C.resCode = D.resCode ∧ C.torCode = D.torCode :=
  ⟨fun h ↦ h ▸ ⟨rfl, rfl⟩, fun ⟨h1, h2⟩ ↦ by rw [C.eq_ofSubmodules, D.eq_ofSubmodules]; congr 1⟩

@[simp] theorem resCode_bot : (⊥ : ECode ι).resCode = ⊥ := by
  ext u; simp [mem_resCode, eq_comm]
@[simp] theorem torCode_bot : (⊥ : ECode ι).torCode = ⊥ := by
  ext v
  rw [mem_torCode, mem_bot, ← f2WordToE_zero_right ERing.zeta,
    (f2WordToE_inj ERing.zeta_ne_zero).eq_iff]
  rfl
@[simp] theorem resCode_top : (⊤ : ECode ι).resCode = ⊤ := by
  ext u
  refine ⟨fun _ ↦ trivial, fun _ ↦ ⟨f2WordToE ERing.kappa u, mem_top, piWord_f2WordToE_kappa u⟩⟩
@[simp] theorem torCode_top : (⊤ : ECode ι).torCode = ⊤ := by
  ext v; exact ⟨fun _ ↦ trivial, fun _ ↦ by rw [mem_torCode]; exact mem_top⟩
@[simp] theorem resCode_inf (C D : ECode ι) : (C ⊓ D).resCode = C.resCode ⊓ D.resCode := by
  ext u; simp only [Submodule.mem_inf, ← f2WordToE_kappa_mem_iff, mem_inf]
@[simp] theorem torCode_inf (C D : ECode ι) : (C ⊓ D).torCode = C.torCode ⊓ D.torCode := by
  ext v; simp only [Submodule.mem_inf, mem_torCode, mem_inf]

@[simp] theorem resCode_sup (C D : ECode ι) : (C ⊔ D).resCode = C.resCode ⊔ D.resCode := by
  ext u
  rw [mem_resCode, Submodule.mem_sup]
  constructor
  · rintro ⟨w, hw, rfl⟩
    rw [mem_sup] at hw
    obtain ⟨x, hx, y, hy, rfl⟩ := hw
    exact ⟨piWord x, ⟨x, hx, rfl⟩, piWord y, ⟨y, hy, rfl⟩, (piWord_add x y).symm⟩
  · rintro ⟨u₁, hu₁, u₂, hu₂, rfl⟩
    refine ⟨f2WordToE ERing.kappa u₁ + f2WordToE ERing.kappa u₂, ?_, by simp⟩
    rw [mem_sup]
    exact ⟨_, f2WordToE_kappa_mem hu₁, _, f2WordToE_kappa_mem hu₂, rfl⟩

@[simp] theorem torCode_sup (C D : ECode ι) : (C ⊔ D).torCode = C.torCode ⊔ D.torCode := by
  ext v
  rw [mem_torCode, mem_sup, Submodule.mem_sup]
  constructor
  · rintro ⟨x, hx, y, hy, hxy⟩
    obtain ⟨ux, _, vx, hvx, rfl⟩ := mem_iff_exists_res_tor.mp hx
    obtain ⟨uy, _, vy, hvy, rfl⟩ := mem_iff_exists_res_tor.mp hy
    have hsum : f2WordToE ERing.kappa (ux + uy) + f2WordToE ERing.zeta (vx + vy) =
        f2WordToE ERing.kappa 0 + f2WordToE ERing.zeta v := by
      simp only [f2WordToE_zero_right, zero_add, f2WordToE_add]
      rw [← hxy]; abel
    exact ⟨vx, hvx, vy, hvy, (f2WordToE_kappa_add_zeta_inj hsum).2⟩
  · rintro ⟨v₁, hv₁, v₂, hv₂, rfl⟩
    exact ⟨f2WordToE ERing.zeta v₁, mem_torCode.mp hv₁, f2WordToE ERing.zeta v₂,
      mem_torCode.mp hv₂, (f2WordToE_add ERing.zeta v₁ v₂).symm⟩

/-- Cardinality of an `ECode`: `|C| = 2 ^ (2 * k₁ + k₂)`. -/
theorem natCard_eCode [Finite ι] (C : ECode ι) :
    Nat.card C = 2 ^ (2 * C.resDim + C.torExcessDim) := by
  have h1 : Nat.card C = Nat.card C.resCode * Nat.card C.torCode := by
    rw [Nat.card_congr C.resTorEquiv.toEquiv, Nat.card_prod]
  have hcard2 : Nat.card (ZMod 2) = 2 := by simp
  have hres : Nat.card C.resCode = 2 ^ C.resDim := by
    rw [resDim_def, Module.natCard_eq_pow_finrank (K := ZMod 2), hcard2]
  have htor : Nat.card C.torCode = 2 ^ Module.finrank (ZMod 2) C.torCode := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod 2), hcard2]
  have hle := Submodule.finrank_mono C.resCode_le_torCode
  rw [← resDim_def] at hle
  rw [h1, hres, htor, ← pow_add, torExcessDim_def]
  congr 1; omega

end LatticeAndBasic

end ECode

/-! ### 4. Spans, generator matrices, rank, and `κ`-lift theorem -/

section SpansAndMatrices

variable {ι : Type*}

/-- Smallest left `E`-linear code containing `S`. -/
def eSpan (S : Set ((ι → ERing) × (ι → ERing))) : ECode ι := sInf {C : ECode ι | S ⊆ C}

/-- Left `ERing`-linear span `⟨S⟩_E` of `S`. -/
def eMulSpan (S : Set ((ι → ERing) × (ι → ERing))) : Set ((ι → ERing) × (ι → ERing)) :=
  (AddSubgroup.closure {w | ∃ e : ERing, ∃ s ∈ S, w = eSmul e s} :
    Set ((ι → ERing) × (ι → ERing)))

/-- Additive `ZMod 2`-span `⟨S⟩_{𝔽₂}` of `S`. -/
def f2Span (S : Set ((ι → ERing) × (ι → ERing))) : Set ((ι → ERing) × (ι → ERing)) :=
  (Submodule.span (ZMod 2) S : Set ((ι → ERing) × (ι → ERing)))

/-- Union `⟨S⟩_E ∪ ⟨S⟩_{𝔽₂}` of the `E`-span and `𝔽₂`-span of `S`. -/
def eGenUnion (S : Set ((ι → ERing) × (ι → ERing))) : Set ((ι → ERing) × (ι → ERing)) :=
  eMulSpan S ∪ f2Span S

theorem eSpan_def (S : Set ((ι → ERing) × (ι → ERing))) :
    eSpan S = sInf {C : ECode ι | S ⊆ C} := by rfl
theorem eMulSpan_def (S : Set ((ι → ERing) × (ι → ERing))) :
    eMulSpan S = (AddSubgroup.closure {w | ∃ e : ERing, ∃ s ∈ S, w = eSmul e s} :
      Set ((ι → ERing) × (ι → ERing))) := by rfl
theorem f2Span_def (S : Set ((ι → ERing) × (ι → ERing))) :
    f2Span S = (Submodule.span (ZMod 2) S : Set ((ι → ERing) × (ι → ERing))) := by rfl
theorem eGenUnion_def (S : Set ((ι → ERing) × (ι → ERing))) :
    eGenUnion S = eMulSpan S ∪ f2Span S := by rfl

theorem subset_eSpan (S : Set ((ι → ERing) × (ι → ERing))) :
    S ⊆ (eSpan S : Set ((ι → ERing) × (ι → ERing))) := fun _ hw ↦
  ECode.mem_sInf.mpr fun _ hC ↦ hC hw

theorem eSpan_le {S : Set ((ι → ERing) × (ι → ERing))} {C : ECode ι} :
    eSpan S ≤ C ↔ S ⊆ C := ⟨fun h _ hw ↦ h (subset_eSpan S hw), fun h ↦ sInf_le h⟩

theorem eMulSpan_subset_eSpan (S : Set ((ι → ERing) × (ι → ERing))) :
    eMulSpan S ⊆ (eSpan S : Set ((ι → ERing) × (ι → ERing))) := by
  intro w hw
  rw [eMulSpan_def, SetLike.mem_coe] at hw
  exact AddSubgroup.closure_induction
    (fun _ ⟨e, s, hs, heq⟩ ↦ heq ▸ (eSpan S).eSmul_mem e (subset_eSpan S hs))
    (zero_mem _) (fun _ _ _ _ ha hb ↦ add_mem ha hb)
    (fun _ _ ha ↦ neg_mem ha) hw

theorem f2Span_subset_eSpan (S : Set ((ι → ERing) × (ι → ERing))) :
    f2Span S ⊆ (eSpan S : Set ((ι → ERing) × (ι → ERing))) := by
  intro w hw
  rw [f2Span_def, SetLike.mem_coe] at hw
  exact Submodule.span_induction (p := fun x _ ↦ x ∈ eSpan S)
    (fun _ hx ↦ subset_eSpan S hx) (zero_mem _) (fun _ _ _ _ ha hb ↦ add_mem ha hb)
    (fun c _ _ ha ↦ (eSpan S).zmod_smul_mem c ha) hw

theorem eGenUnion_subset_eSpan (S : Set ((ι → ERing) × (ι → ERing))) :
    eGenUnion S ⊆ (eSpan S : Set ((ι → ERing) × (ι → ERing))) :=
  Set.union_subset (eMulSpan_subset_eSpan S) (f2Span_subset_eSpan S)

private def sumToProdWord {ι : Type*} (v : ι ⊕ ι → ERing) : (ι → ERing) × (ι → ERing) :=
  (fun i ↦ v (.inl i), fun i ↦ v (.inr i))

/-- The left `E`-linear code generated by the rows of `G : Matrix ρ (ι ⊕ ι) ERing`. -/
def generatedBy {ρ : Type*} (G : Matrix ρ (ι ⊕ ι) ERing) : ECode ι :=
  eSpan (Set.range fun r ↦ sumToProdWord (G.row r))

theorem generatedBy_def {ρ : Type*} (G : Matrix ρ (ι ⊕ ι) ERing) :
    generatedBy G = eSpan (Set.range fun r ↦ (fun i ↦ G r (.inl i), fun i ↦ G r (.inr i))) := by
  rfl

/-- Lifts a binary matrix `G₀` over `ZMod 2` to `κ • G₀` over `ERing`. -/
def kappaLiftMatrix {ρ : Type*} (G₀ : Matrix ρ (ι ⊕ ι) (ZMod 2)) :
    Matrix ρ (ι ⊕ ι) ERing :=
  Matrix.of fun r c ↦ G₀ r c • ERing.kappa

theorem kappaLiftMatrix_def {ρ : Type*} (G₀ : Matrix ρ (ι ⊕ ι) (ZMod 2)) :
    kappaLiftMatrix G₀ = Matrix.of fun r c ↦ G₀ r c • ERing.kappa := by rfl
@[simp, grind =] theorem kappaLiftMatrix_apply {ρ : Type*} (G₀ : Matrix ρ (ι ⊕ ι) (ZMod 2))
    (r : ρ) (c : ι ⊕ ι) : kappaLiftMatrix G₀ r c = G₀ r c • ERing.kappa := by rfl

/-- Predicate stating that `G` generates the left `E`-linear code `C`. -/
def ECode.IsGeneratorMatrix (C : ECode ι) {ρ : Type*}
    (G : Matrix ρ (ι ⊕ ι) ERing) : Prop := generatedBy G = C

theorem ECode.isGeneratorMatrix_def (C : ECode ι) {ρ : Type*}
    (G : Matrix ρ (ι ⊕ ι) ERing) : C.IsGeneratorMatrix G ↔ generatedBy G = C := by exact Iff.rfl

/-- Minimum cardinality of a generating set of `C`. -/
noncomputable def ECode.eRank (C : ECode ι) : ℕ :=
  sInf {k : ℕ | ∃ S : Finset ((ι → ERing) × (ι → ERing)), S.card = k ∧ eSpan (S : Set _) = C}

theorem ECode.eRank_def (C : ECode ι) :
    C.eRank =
      sInf {k : ℕ | ∃ S : Finset ((ι → ERing) × (ι → ERing)),
        S.card = k ∧ eSpan (S : Set _) = C} := by rfl

private theorem resDim_le_card_of_eSpan_eq [Finite ι] {C : ECode ι}
    {S : Finset ((ι → ERing) × (ι → ERing))} (hSC : eSpan (S : Set _) = C) :
    C.resDim ≤ S.card := by
  classical
  let B := Submodule.span (ZMod 2) (piWord '' (S : Set ((ι → ERing) × (ι → ERing))))
  have hle : C.resCode ≤ B := by
    rw [← hSC]
    let D : ECode ι := ECode.ofSubmodules B ⊤ le_top
    have hSD : eSpan (S : Set _) ≤ D := eSpan_le.mpr fun w hw ↦ by
      rw [SetLike.mem_coe, ECode.mem_ofSubmodules]
      exact ⟨Submodule.subset_span ⟨w, hw, rfl⟩, Submodule.mem_top⟩
    rintro u ⟨w, hw, rfl⟩
    exact (hSD hw).1
  have hfin : C.resDim ≤ Module.finrank (ZMod 2) B := Submodule.finrank_mono hle
  have hB : B = Submodule.span (ZMod 2) ((S.image piWord : Finset _) : Set _) := by
    dsimp only [B]; congr 1; ext u; simp
  have hspan_le : Module.finrank (ZMod 2) B ≤ (S.image piWord).card := by
    rw [hB]
    exact finrank_span_finset_le_card (S.image piWord)
  exact hfin.trans (hspan_le.trans Finset.card_image_le)

private theorem exists_finset_gen_of_isFree [Finite ι] {C : ECode ι} (hfree : C.IsFree) :
    ∃ S : Finset ((ι → ERing) × (ι → ERing)),
      S.card = C.resDim ∧
      eGenUnion (S : Set ((ι → ERing) × (ι → ERing))) =
        (C : Set ((ι → ERing) × (ι → ERing))) ∧
      eSpan (S : Set ((ι → ERing) × (ι → ERing))) = C := by
  classical
  let d := Module.finrank (ZMod 2) C.resCode
  let b : Module.Basis (Fin d) (ZMod 2) C.resCode := Module.finBasis (ZMod 2) C.resCode
  let f : Fin d → (ι → ERing) × (ι → ERing) :=
    fun j ↦ f2WordToE ERing.kappa (b j : (ι → ZMod 2) × (ι → ZMod 2))
  have hf_inj : Function.Injective f := fun i j hij ↦
    b.injective (Subtype.ext (f2WordToE_inj ERing.kappa_ne_zero hij))
  let S : Finset ((ι → ERing) × (ι → ERing)) := Finset.univ.image f
  have hcard : S.card = C.resDim := by
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_fin, ECode.resDim_def]
  have hsubS : (S : Set ((ι → ERing) × (ι → ERing))) ⊆ C := by
    intro w hw
    rw [Finset.mem_coe, Finset.mem_image] at hw
    obtain ⟨j, _, rfl⟩ := hw
    exact ECode.f2WordToE_kappa_mem (b j).2
  have hgen :
      eGenUnion (S : Set ((ι → ERing) × (ι → ERing))) =
        (C : Set ((ι → ERing) × (ι → ERing))) := by
    refine Set.Subset.antisymm ((eGenUnion_subset_eSpan _).trans (eSpan_le.mpr hsubS)) ?_
    intro w hw
    left
    obtain ⟨u, hu, v, hv, rfl⟩ := ECode.mem_iff_exists_res_tor.mp hw
    rw [← hfree] at hv
    have hcoeff : ∀ x ∈ C.resCode, ∃ c : Fin d → ZMod 2,
        x = ∑ j, c j • (b j : (ι → ZMod 2) × (ι → ZMod 2)) := fun x hx ↦
      ⟨fun j ↦ b.repr ⟨x, hx⟩ j, by
        have hs := (congrArg Subtype.val (b.sum_repr ⟨x, hx⟩)).symm
        simp only [Submodule.coe_sum, SetLike.val_smul] at hs
        exact hs⟩
    obtain ⟨cu, rfl⟩ := hcoeff u hu
    obtain ⟨cv, rfl⟩ := hcoeff v hv
    have hfsum : ∀ (k : ERing) (c : Fin d → ZMod 2) (s : Finset (Fin d)),
        f2WordToE k (∑ j ∈ s, c j • (b j : (ι → ZMod 2) × (ι → ZMod 2))) =
          ∑ j ∈ s, c j • f2WordToE k (b j : (ι → ZMod 2) × (ι → ZMod 2)) := by
      intro k c s
      induction s using Finset.induction with
      | empty => simp
      | @insert j s hj ih =>
        rw [Finset.sum_insert hj, Finset.sum_insert hj, f2WordToE_add, f2WordToE_smul, ih]
    have hsum : f2WordToE ERing.kappa
          (∑ j, cu j • (b j : (ι → ZMod 2) × (ι → ZMod 2))) +
        f2WordToE ERing.zeta
          (∑ j, cv j • (b j : (ι → ZMod 2) × (ι → ZMod 2))) =
        ∑ j : Fin d, eSmul (cu j • ERing.kappa + cv j • ERing.zeta) (f j) := by
      rw [hfsum ERing.kappa cu Finset.univ, hfsum ERing.zeta cv Finset.univ,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [add_eSmul]
      refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
      · ext <;> simp [f, mul_comm]
      · ext <;> simp [f, mul_comm]
    rw [hsum, eMulSpan_def, SetLike.mem_coe]
    refine Finset.sum_induction _ (· ∈ AddSubgroup.closure _)
      (fun _ _ ha hb ↦ AddSubgroup.add_mem _ ha hb) (AddSubgroup.zero_mem _) fun j _ ↦
      AddSubgroup.subset_closure
        ⟨cu j • ERing.kappa + cv j • ERing.zeta, f j,
          Finset.mem_coe.mpr (Finset.mem_image_of_mem f (Finset.mem_univ j)), rfl⟩
  have hespan : eSpan (S : Set ((ι → ERing) × (ι → ERing))) = C :=
    le_antisymm (eSpan_le.mpr hsubS) fun w hw ↦ by
      rw [← SetLike.mem_coe, ← hgen] at hw
      exact eGenUnion_subset_eSpan (S : Set ((ι → ERing) × (ι → ERing))) hw
  exact ⟨S, hcard, hgen, hespan⟩

/-- For a free `E`-linear code `C`, its rank equals `dim(C_Res)`. -/
theorem ECode.IsFree.eRank_eq_resDim [Finite ι] {C : ECode ι} (hfree : C.IsFree) :
    C.eRank = C.resDim := by
  obtain ⟨S, hcard, _, hespan⟩ := exists_finset_gen_of_isFree hfree
  have hmem : C.resDim ∈
      {k : ℕ | ∃ S : Finset ((ι → ERing) × (ι → ERing)),
        S.card = k ∧ eSpan (S : Set ((ι → ERing) × (ι → ERing))) = C} :=
    ⟨S, hcard, hespan⟩
  refine le_antisymm (Nat.sInf_le hmem) (le_csInf ⟨C.resDim, hmem⟩ ?_)
  rintro _ ⟨T, rfl, hTC⟩
  exact resDim_le_card_of_eSpan_eq hTC

/-- For a free `E`-linear code `C`, its minimal generating-union rank equals `dim(C_Res)`. -/
theorem ECode.IsFree.eGenUnion_rank_eq_resDim [Finite ι] {C : ECode ι} (hfree : C.IsFree) :
    sInf {k : ℕ | ∃ S : Finset ((ι → ERing) × (ι → ERing)),
      S.card = k ∧
        eGenUnion (S : Set ((ι → ERing) × (ι → ERing))) =
          (C : Set ((ι → ERing) × (ι → ERing)))} = C.resDim := by
  obtain ⟨S, hcard, hgen, _⟩ := exists_finset_gen_of_isFree hfree
  have hmem : C.resDim ∈
      {k : ℕ | ∃ S : Finset ((ι → ERing) × (ι → ERing)),
        S.card = k ∧
          eGenUnion (S : Set ((ι → ERing) × (ι → ERing))) =
            (C : Set ((ι → ERing) × (ι → ERing)))} := ⟨S, hcard, hgen⟩
  refine le_antisymm (Nat.sInf_le hmem) (le_csInf ⟨C.resDim, hmem⟩ ?_)
  rintro _ ⟨T, rfl, hTC⟩
  have hTsub : (T : Set ((ι → ERing) × (ι → ERing))) ⊆ C := fun x hx ↦ by
    have hx' : x ∈ eGenUnion (T : Set ((ι → ERing) × (ι → ERing))) :=
      Or.inr (Submodule.subset_span hx)
    rw [hTC] at hx'
    exact hx'
  have hespan : eSpan (T : Set ((ι → ERing) × (ι → ERing))) = C := by
    refine le_antisymm (eSpan_le.mpr hTsub) fun w hw ↦ ?_
    have hw' : w ∈ eGenUnion (T : Set ((ι → ERing) × (ι → ERing))) := by
      rw [hTC]
      exact hw
    exact eGenUnion_subset_eSpan (T : Set ((ι → ERing) × (ι → ERing))) hw'
  exact resDim_le_card_of_eSpan_eq hespan

/-- Lifting a binary matrix `G₀` by `κ` generates the free code whose residue and torsion
codes both equal `G₀.generatedBy`. -/
theorem generatedBy_kappaLiftMatrix {ρ : Type*} [Fintype ρ]
    (G₀ : Matrix ρ (ι ⊕ ι) (ZMod 2)) :
    generatedBy (kappaLiftMatrix G₀) =
      ECode.ofSubmodules
        (G₀.generatedBy.comap (CodingTheory.sumProdEquiv (ZMod 2) ι).toLinearMap)
        (G₀.generatedBy.comap (CodingTheory.sumProdEquiv (ZMod 2) ι).toLinearMap) le_rfl := by
  let e := CodingTheory.sumProdEquiv (ZMod 2) ι
  let B := G₀.generatedBy.comap e.toLinearMap
  let row₀ : ρ → (ι → ZMod 2) × (ι → ZMod 2) := fun r ↦ e.symm (G₀.row r)
  have hrow_eq : ∀ r : ρ,
      sumToProdWord ((kappaLiftMatrix G₀).row r) = f2WordToE ERing.kappa (row₀ r) := fun r ↦ by
    refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
    · simp [sumToProdWord, row₀, CodingTheory.sumProdEquiv_symm_apply, e]
    · simp [sumToProdWord, row₀, CodingTheory.sumProdEquiv_symm_apply, e]
  have hrow₀_mem : ∀ r : ρ, row₀ r ∈ B := fun r ↦ by
    change e (e.symm (G₀.row r)) ∈ G₀.generatedBy
    rw [LinearEquiv.apply_symm_apply]
    exact G₀.row_mem_generatedBy r
  refine le_antisymm ?_ fun w hw ↦ ?_
  · rw [generatedBy, eSpan_le]
    rintro _ ⟨r, rfl⟩
    dsimp only
    rw [hrow_eq r, SetLike.mem_coe, ECode.mem_ofSubmodules]
    exact ⟨by rw [piWord_f2WordToE_kappa]; exact hrow₀_mem r,
      by rw [torWord_f2WordToE_kappa]; exact B.zero_mem⟩
  · rw [ECode.mem_ofSubmodules] at hw
    have hmem_gen : ∀ u ∈ B, f2WordToE ERing.kappa u ∈ generatedBy (kappaLiftMatrix G₀) := by
      intro u hu
      change e u ∈ G₀.generatedBy at hu
      obtain ⟨a, ha⟩ := Matrix.mem_generatedBy_iff.mp hu
      have hu_sum : u = ∑ r : ρ, a r • row₀ r := by
        have h1 := congrArg e.symm ha
        rw [LinearEquiv.symm_apply_apply, Matrix.vecMul_eq_sum] at h1
        rw [← h1, map_sum]
        exact Finset.sum_congr rfl fun r _ ↦ by rw [map_smul]; rfl
      have hfsum_aux : ∀ s : Finset ρ,
          f2WordToE ERing.kappa (∑ r ∈ s, a r • row₀ r) =
            ∑ r ∈ s, a r • f2WordToE ERing.kappa (row₀ r) := fun s ↦ by
        classical
        induction s using Finset.induction with
        | empty => simp
        | @insert r s hr ih =>
          rw [Finset.sum_insert hr, Finset.sum_insert hr, f2WordToE_add, f2WordToE_smul, ih]
      rw [hu_sum, hfsum_aux Finset.univ]
      refine ECode.sum_mem _ Finset.univ fun r _ ↦
        (generatedBy (kappaLiftMatrix G₀)).zmod_smul_mem _ ?_
      rw [← hrow_eq r]
      exact subset_eSpan _ ⟨r, rfl⟩
    have hk_mem := hmem_gen (piWord w) hw.1
    have hz_mem : f2WordToE ERing.zeta (torWord w) ∈ generatedBy (kappaLiftMatrix G₀) := by
      have hzeta := (generatedBy (kappaLiftMatrix G₀)).eSmul_mem ERing.zeta (hmem_gen _ hw.2)
      simpa [zeta_eSmul, piWord_f2WordToE_kappa] using hzeta
    rw [eq_f2WordToE_kappa_add_zeta w]
    exact add_mem hk_mem hz_mem

end SpansAndMatrices

/-! ### 5. Symplectic weight, minimum distance, inner products, duals, and hulls -/

section SymplecticMetricAndInner

variable {ι : Type*} [Fintype ι]

/-- Symplectic weight `wt_s(w) = |{i | (w₁(i), w₂(i)) ≠ (0, 0)}|` on
`((ι → ERing) × (ι → ERing))`. -/
def eSympWeight (w : (ι → ERing) × (ι → ERing)) : ℕ :=
  hammingNorm fun i ↦ (w.1 i, w.2 i)

theorem eSympWeight_def (w : (ι → ERing) × (ι → ERing)) :
    eSympWeight w = hammingNorm fun i ↦ (w.1 i, w.2 i) := by rfl

@[simp] theorem eSympWeight_zero : eSympWeight (0 : (ι → ERing) × (ι → ERing)) = 0 :=
  hammingNorm_zero

@[simp] theorem eSympWeight_eq_zero_iff {w : (ι → ERing) × (ι → ERing)} :
    eSympWeight w = 0 ↔ w = 0 := by
  rw [eSympWeight_def, hammingNorm_eq_zero]
  refine ⟨fun h ↦ Prod.ext (funext fun i ↦ congrArg Prod.fst (congrFun h i))
    (funext fun i ↦ congrArg Prod.snd (congrFun h i)), fun h ↦ h ▸ rfl⟩

theorem eSympWeight_le_card (w : (ι → ERing) × (ι → ERing)) :
    eSympWeight w ≤ Fintype.card ι := by
  rw [eSympWeight_def]; exact hammingNorm_le_card_fintype

theorem eSympWeight_f2WordToE {k : ERing} (hk : k ≠ 0) (u : (ι → ZMod 2) × (ι → ZMod 2)) :
    eSympWeight (f2WordToE k u) = TauCeti.symplecticWeight u := by
  rw [eSympWeight_def, TauCeti.symplecticWeight_def, hammingNorm, hammingNorm]
  congr 1; ext i
  have hpair : ∀ a : ZMod 2, a • k = 0 ↔ a = 0 := fun a ↦ by
    rcases zmod2_eq_zero_or_one a with rfl | rfl <;> simp [hk]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq]
  simp [hpair]

/-- Minimum symplectic distance `d_s(C)` of `C` (with `0` when `C = ⊥`). -/
noncomputable def ECode.eSympMinDist (C : ECode ι) : ℕ :=
  sInf {d : ℕ | ∃ w ∈ C, w ≠ 0 ∧ eSympWeight w = d}

theorem ECode.eSympMinDist_def (C : ECode ι) :
    C.eSympMinDist = sInf {d : ℕ | ∃ w ∈ C, w ≠ 0 ∧ eSympWeight w = d} := by rfl

@[simp] theorem ECode.eSympMinDist_bot : (⊥ : ECode ι).eSympMinDist = 0 := by
  rw [eSympMinDist_def]
  have hempty : {d : ℕ | ∃ w ∈ (⊥ : ECode ι), w ≠ 0 ∧ eSympWeight w = d} = ∅ := by
    ext d; simp
  rw [hempty, Nat.sInf_empty]

/-- Every nonzero `E`-linear code attains its minimum symplectic distance. -/
theorem ECode.exists_eSympWeight_eq_eSympMinDist {C : ECode ι} (hC : C ≠ ⊥) :
    ∃ w ∈ C, w ≠ 0 ∧ eSympWeight w = C.eSympMinDist := by
  have hne : {d : ℕ | ∃ w ∈ C, w ≠ 0 ∧ eSympWeight w = d}.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    apply hC
    refine SetLike.ext fun w ↦ ?_
    rw [ECode.mem_bot]
    refine ⟨fun hw ↦ ?_, fun hw ↦ hw ▸ zero_mem C⟩
    by_contra hw0
    have : eSympWeight w ∈ ({d : ℕ | ∃ w ∈ C, w ≠ 0 ∧ eSympWeight w = d} : Set ℕ) :=
      ⟨w, hw, hw0, rfl⟩
    rw [hemp] at this; exact this
  exact Nat.sInf_mem hne

theorem ECode.eSympMinDist_pos_iff {C : ECode ι} : 0 < C.eSympMinDist ↔ C ≠ ⊥ :=
  ⟨fun hpos hbot ↦ by rw [hbot, ECode.eSympMinDist_bot] at hpos; omega,
   fun hC ↦ by
    obtain ⟨_, _, hw0, hwd⟩ := C.exists_eSympWeight_eq_eSympMinDist hC
    rw [← hwd]; exact Nat.pos_of_ne_zero fun h0 ↦ hw0 (eSympWeight_eq_zero_iff.mp h0)⟩

theorem ECode.eSympMinDist_eq_zero_iff {C : ECode ι} : C.eSympMinDist = 0 ↔ C = ⊥ := by
  simpa [Nat.pos_iff_ne_zero] using not_congr (ECode.eSympMinDist_pos_iff (C := C))

theorem ECode.eSympMinDist_le {C : ECode ι} {w : (ι → ERing) × (ι → ERing)}
    (hw : w ∈ C) (hw0 : w ≠ 0) : C.eSympMinDist ≤ eSympWeight w :=
  Nat.sInf_le ⟨w, hw, hw0, rfl⟩

theorem ECode.le_eSympMinDist_iff {C : ECode ι} (hC : C ≠ ⊥) {d : ℕ} :
    d ≤ C.eSympMinDist ↔ ∀ w ∈ C, w ≠ 0 → d ≤ eSympWeight w :=
  ⟨fun h _ hw hw0 ↦ h.trans (C.eSympMinDist_le hw hw0), fun h ↦ by
    obtain ⟨w, hw, hw0, hwd⟩ := C.exists_eSympWeight_eq_eSympMinDist hC
    rw [← hwd]; exact h w hw hw0⟩

theorem ECode.eSympMinDist_le_card (C : ECode ι) : C.eSympMinDist ≤ Fintype.card ι := by
  by_cases hC : C = ⊥
  · subst hC; simp
  · obtain ⟨w, _, _, hwd⟩ := C.exists_eSympWeight_eq_eSympMinDist hC
    rw [← hwd]; exact eSympWeight_le_card w

/-- Euclidean inner product `∑ i, w i * z i` on `ι → ERing`. -/
def eEuclideanInner (w z : ι → ERing) : ERing := ∑ i : ι, w i * z i

theorem eEuclideanInner_def (w z : ι → ERing) :
    eEuclideanInner w z = ∑ i : ι, w i * z i := by rfl

@[simp] theorem eEuclideanInner_zero_left (z : ι → ERing) : eEuclideanInner 0 z = 0 := by
  simp [eEuclideanInner_def]
@[simp] theorem eEuclideanInner_zero_right (w : ι → ERing) : eEuclideanInner w 0 = 0 := by
  simp [eEuclideanInner_def]
@[simp] theorem eEuclideanInner_add_left (w₁ w₂ z : ι → ERing) :
    eEuclideanInner (w₁ + w₂) z = eEuclideanInner w₁ z + eEuclideanInner w₂ z := by
  simp [eEuclideanInner_def, add_mul, Finset.sum_add_distrib]
@[simp] theorem eEuclideanInner_add_right (w z₁ z₂ : ι → ERing) :
    eEuclideanInner w (z₁ + z₂) = eEuclideanInner w z₁ + eEuclideanInner w z₂ := by
  simp [eEuclideanInner_def, mul_add, Finset.sum_add_distrib]
@[simp] theorem eEuclideanInner_zmod_smul_left (c : ZMod 2) (w z : ι → ERing) :
    eEuclideanInner (c • w) z = c • eEuclideanInner w z := by
  rcases zmod2_eq_zero_or_one c with rfl | rfl <;> simp
@[simp] theorem eEuclideanInner_zmod_smul_right (c : ZMod 2) (w z : ι → ERing) :
    eEuclideanInner w (c • z) = c • eEuclideanInner w z := by
  rcases zmod2_eq_zero_or_one c with rfl | rfl <;> simp

@[simp] theorem eEuclideanInner_eSmul_left (e : ERing) (w z : ι → ERing) :
    eEuclideanInner (fun i ↦ e * w i) z = e * eEuclideanInner w z := by
  simp [eEuclideanInner_def, mul_assoc, Finset.mul_sum]

@[simp] theorem eEuclideanInner_eSmul_right (e : ERing) (w z : ι → ERing) :
    eEuclideanInner w (fun i ↦ e * z i) = e.pi • eEuclideanInner w z := by
  have hpi : ∀ i, w i * (e * z i) = e.pi • (w i * z i) := fun i ↦ by
    ext <;> simp [mul_left_comm]
  simp [eEuclideanInner_def, hpi, Finset.smul_sum]

/-- Symplectic inner product `⟨x, y⟩_s = ⟨x₁, y₂⟩ + ⟨x₂, y₁⟩` over `ERing`. -/
def eSympInner (x y : (ι → ERing) × (ι → ERing)) : ERing :=
  eEuclideanInner x.1 y.2 + eEuclideanInner x.2 y.1

theorem eSympInner_def (x y : (ι → ERing) × (ι → ERing)) :
    eSympInner x y = eEuclideanInner x.1 y.2 + eEuclideanInner x.2 y.1 := by rfl

@[simp] theorem eSympInner_zero_left (y : (ι → ERing) × (ι → ERing)) : eSympInner 0 y = 0 := by
  simp [eSympInner_def]
@[simp] theorem eSympInner_zero_right (x : (ι → ERing) × (ι → ERing)) : eSympInner x 0 = 0 := by
  simp [eSympInner_def]
@[simp] theorem eSympInner_add_left (x₁ x₂ y : (ι → ERing) × (ι → ERing)) :
    eSympInner (x₁ + x₂) y = eSympInner x₁ y + eSympInner x₂ y := by
  simp only [eSympInner_def, Prod.fst_add, Prod.snd_add, eEuclideanInner_add_left]; abel
@[simp] theorem eSympInner_add_right (x y₁ y₂ : (ι → ERing) × (ι → ERing)) :
    eSympInner x (y₁ + y₂) = eSympInner x y₁ + eSympInner x y₂ := by
  simp only [eSympInner_def, Prod.fst_add, Prod.snd_add, eEuclideanInner_add_right]; abel
@[simp] theorem eSympInner_zmod_smul_left (c : ZMod 2) (x y : (ι → ERing) × (ι → ERing)) :
    eSympInner (c • x) y = c • eSympInner x y := by simp [eSympInner_def, smul_add]
@[simp] theorem eSympInner_zmod_smul_right (c : ZMod 2) (x y : (ι → ERing) × (ι → ERing)) :
    eSympInner x (c • y) = c • eSympInner x y := by simp [eSympInner_def, smul_add]
@[simp] theorem eSympInner_eSmul_left (e : ERing) (x y : (ι → ERing) × (ι → ERing)) :
    eSympInner (eSmul e x) y = e * eSympInner x y := by
  simp [eSympInner_def, eSmul_def, mul_add]
@[simp] theorem eSympInner_eSmul_right (e : ERing) (x y : (ι → ERing) × (ι → ERing)) :
    eSympInner x (eSmul e y) = e.pi • eSympInner x y := by
  simp [eSympInner_def, eSmul_def, smul_add]

private theorem zmod2_add_eq_sub (a b : ZMod 2) : a + b = a - b := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one b with rfl | rfl <;> decide

@[simp] theorem eSympInner_f2WordToE (k l : ERing) (u v : (ι → ZMod 2) × (ι → ZMod 2)) :
    eSympInner (f2WordToE k u) (f2WordToE l v) = (TauCeti.symplecticForm u v) • (k * l) := by
  have hmul : ∀ a b : ZMod 2, (a • k) * (b • l) = (a * b) • (k * l) := fun a b ↦ by
    ext <;> simp [mul_assoc, mul_left_comm]
  rw [eSympInner_def, eEuclideanInner_def, eEuclideanInner_def]
  simp only [f2WordToE_fst, f2WordToE_snd, hmul, ← Finset.sum_smul, ← add_smul]
  rw [TauCeti.symplecticForm_apply, dotProduct, dotProduct, zmod2_add_eq_sub]

/-- `ζ`-adic formula for the symplectic inner product on `ERing`-words. -/
theorem eSympInner_f2WordToE_kappa_add_zeta (a b c d : (ι → ZMod 2) × (ι → ZMod 2)) :
    eSympInner (f2WordToE ERing.kappa a + f2WordToE ERing.zeta b)
      (f2WordToE ERing.kappa c + f2WordToE ERing.zeta d) =
      (TauCeti.symplecticForm a c) • ERing.kappa +
        (TauCeti.symplecticForm b c) • ERing.zeta := by
  simp [eSympInner_add_left, eSympInner_add_right]

/-- Vanishing of `eSympInner x y` in terms of binary residue and torsion projections. -/
theorem eSympInner_eq_zero_iff (x y : (ι → ERing) × (ι → ERing)) :
    eSympInner x y = 0 ↔
      TauCeti.symplecticForm (piWord x) (piWord y) = 0 ∧
        TauCeti.symplecticForm (torWord x) (piWord y) = 0 := by
  conv_lhs =>
    rw [eq_f2WordToE_kappa_add_zeta x, eq_f2WordToE_kappa_add_zeta y,
      eSympInner_f2WordToE_kappa_add_zeta]
  refine ⟨fun h ↦ ERing.smul_kappa_add_smul_zeta_inj (by simpa using h),
    fun ⟨h1, h2⟩ ↦ by simp [h1, h2]⟩

end SymplecticMetricAndInner

namespace ECode

section DualsHullsAndPredicates

variable {ι : Type*} [Fintype ι]

/-- Left symplectic dual `C^{⊥_{S_L}}` of an `E`-linear code `C`. -/
def leftSympDual (C : ECode ι) : ECode ι where
  toAddSubgroup :=
    { carrier := {z | ∀ w ∈ C, eSympInner z w = 0}
      zero_mem' := fun w _ ↦ eSympInner_zero_left w
      add_mem' := fun ha hb w hw ↦ by rw [eSympInner_add_left, ha w hw, hb w hw, add_zero]
      neg_mem' := fun {z} hz ↦ by
        have hneg : -z = z := by ext <;> simp
        rwa [hneg] }
  smul_mem' := fun e z hz w hw ↦ by rw [eSympInner_eSmul_left, hz w hw, mul_zero]

/-- Right symplectic dual `C^{⊥_{S_R}}` of an `E`-linear code `C`. -/
def rightSympDual (C : ECode ι) : ECode ι where
  toAddSubgroup :=
    { carrier := {z | ∀ w ∈ C, eSympInner w z = 0}
      zero_mem' := fun w _ ↦ eSympInner_zero_right w
      add_mem' := fun ha hb w hw ↦ by rw [eSympInner_add_right, ha w hw, hb w hw, add_zero]
      neg_mem' := fun {z} hz ↦ by
        have hneg : -z = z := by ext <;> simp
        rwa [hneg] }
  smul_mem' := fun e z hz w hw ↦ by rw [eSympInner_eSmul_right, hz w hw, smul_zero]

/-- Two-sided symplectic dual `C^{⊥_S} = C^{⊥_{S_L}} ∩ C^{⊥_{S_R}}`. -/
def sympDual (C : ECode ι) : ECode ι := C.leftSympDual ⊓ C.rightSympDual

/-- Left symplectic hull `LSHull(C) = C ∩ C^{⊥_{S_L}}`. -/
def leftSympHull (C : ECode ι) : ECode ι := C ⊓ C.leftSympDual

/-- Right symplectic hull `RSHull(C) = C ∩ C^{⊥_{S_R}}`. -/
def rightSympHull (C : ECode ι) : ECode ι := C ⊓ C.rightSympDual

/-- Two-sided symplectic hull `SHull(C) = C ∩ C^{⊥_S}`. -/
def sympHull (C : ECode ι) : ECode ι := C ⊓ C.sympDual

theorem leftSympDual_def (C : ECode ι) :
    (C.leftSympDual : Set ((ι → ERing) × (ι → ERing))) =
      {z | ∀ w ∈ C, eSympInner z w = 0} := by rfl
theorem rightSympDual_def (C : ECode ι) :
    (C.rightSympDual : Set ((ι → ERing) × (ι → ERing))) =
      {z | ∀ w ∈ C, eSympInner w z = 0} := by rfl
theorem sympDual_def (C : ECode ι) : C.sympDual = C.leftSympDual ⊓ C.rightSympDual := by rfl
theorem leftSympHull_def (C : ECode ι) : C.leftSympHull = C ⊓ C.leftSympDual := by rfl
theorem rightSympHull_def (C : ECode ι) : C.rightSympHull = C ⊓ C.rightSympDual := by rfl
theorem sympHull_def (C : ECode ι) : C.sympHull = C ⊓ C.sympDual := by rfl

@[simp, grind =] theorem mem_leftSympDual {C : ECode ι} {z : (ι → ERing) × (ι → ERing)} :
    z ∈ C.leftSympDual ↔ ∀ w ∈ C, eSympInner z w = 0 := by exact Iff.rfl
@[simp, grind =] theorem mem_rightSympDual {C : ECode ι} {z : (ι → ERing) × (ι → ERing)} :
    z ∈ C.rightSympDual ↔ ∀ w ∈ C, eSympInner w z = 0 := by exact Iff.rfl
@[simp, grind =] theorem mem_sympDual {C : ECode ι} {z : (ι → ERing) × (ι → ERing)} :
    z ∈ C.sympDual ↔ z ∈ C.leftSympDual ∧ z ∈ C.rightSympDual := by
  rw [sympDual_def, mem_inf]
theorem mem_sympDual_iff_both {C : ECode ι} {z : (ι → ERing) × (ι → ERing)} :
    z ∈ C.sympDual ↔ ∀ w ∈ C, eSympInner z w = 0 ∧ eSympInner w z = 0 := by
  simp only [mem_sympDual, mem_leftSympDual, mem_rightSympDual, forall_and]
@[simp, grind =] theorem mem_leftSympHull {C : ECode ι} {w : (ι → ERing) × (ι → ERing)} :
    w ∈ C.leftSympHull ↔ w ∈ C ∧ w ∈ C.leftSympDual := by rw [leftSympHull_def, mem_inf]
@[simp, grind =] theorem mem_rightSympHull {C : ECode ι} {w : (ι → ERing) × (ι → ERing)} :
    w ∈ C.rightSympHull ↔ w ∈ C ∧ w ∈ C.rightSympDual := by rw [rightSympHull_def, mem_inf]
@[simp, grind =] theorem mem_sympHull {C : ECode ι} {w : (ι → ERing) × (ι → ERing)} :
    w ∈ C.sympHull ↔ w ∈ C ∧ w ∈ C.sympDual := by rw [sympHull_def, mem_inf]

theorem leftSympHull_le_self (C : ECode ι) : C.leftSympHull ≤ C := inf_le_left
theorem rightSympHull_le_self (C : ECode ι) : C.rightSympHull ≤ C := inf_le_left
theorem sympHull_le_self (C : ECode ι) : C.sympHull ≤ C := inf_le_left

/-- `C` is left symplectic nice when `|C| * |C^{⊥_{S_L}}| = 4 ^ (2 |ι|)`. -/
def IsLeftSympNice (C : ECode ι) : Prop :=
  Nat.card C * Nat.card C.leftSympDual = 4 ^ (2 * Fintype.card ι)

/-- `C` is right symplectic nice when `|C| * |C^{⊥_{S_R}}| = 4 ^ (2 |ι|)`. -/
def IsRightSympNice (C : ECode ι) : Prop :=
  Nat.card C * Nat.card C.rightSympDual = 4 ^ (2 * Fintype.card ι)

/-- `C` is two-sided symplectic nice when `|C| * |C^{⊥_S}| = 4 ^ (2 |ι|)`. -/
def IsSympNice (C : ECode ι) : Prop :=
  Nat.card C * Nat.card C.sympDual = 4 ^ (2 * Fintype.card ι)

/-- `C` is symplectic LCD when `C ∩ C^{⊥_S} = {0}`. -/
def IsSympLCD (C : ECode ι) : Prop := C ⊓ C.sympDual = ⊥

/-- `H` is a symplectic parity-check matrix of `C` when `H` generates `C^{⊥_S}`. -/
def IsSympParityCheckMatrix (C : ECode ι) {ρ : Type*}
    (H : Matrix ρ (ι ⊕ ι) ERing) : Prop := C.sympDual.IsGeneratorMatrix H

theorem isLeftSympNice_def (C : ECode ι) :
    C.IsLeftSympNice ↔ Nat.card C * Nat.card C.leftSympDual = 4 ^ (2 * Fintype.card ι) := by
  exact Iff.rfl
theorem isRightSympNice_def (C : ECode ι) :
    C.IsRightSympNice ↔ Nat.card C * Nat.card C.rightSympDual = 4 ^ (2 * Fintype.card ι) := by
  exact Iff.rfl
theorem isSympNice_def (C : ECode ι) :
    C.IsSympNice ↔ Nat.card C * Nat.card C.sympDual = 4 ^ (2 * Fintype.card ι) := by
  exact Iff.rfl
theorem isSympLCD_def (C : ECode ι) : C.IsSympLCD ↔ C ⊓ C.sympDual = ⊥ := by exact Iff.rfl
theorem isSympLCD_iff_sympHull_eq_bot (C : ECode ι) :
    C.IsSympLCD ↔ C.sympHull = ⊥ := by exact Iff.rfl
theorem isSympLCD_iff_disjoint (C : ECode ι) : C.IsSympLCD ↔ Disjoint C C.sympDual := by
  rw [isSympLCD_def, disjoint_iff]
theorem isSympParityCheckMatrix_def (C : ECode ι) {ρ : Type*}
    (H : Matrix ρ (ι ⊕ ι) ERing) :
    C.IsSympParityCheckMatrix H ↔ C.sympDual.IsGeneratorMatrix H := by exact Iff.rfl
theorem isSympParityCheckMatrix_iff (C : ECode ι) {ρ : Type*}
    (H : Matrix ρ (ι ⊕ ι) ERing) :
    C.IsSympParityCheckMatrix H ↔ generatedBy H = C.sympDual := by exact Iff.rfl

end DualsHullsAndPredicates

end ECode

end Papers.arxiv_2601_06609
