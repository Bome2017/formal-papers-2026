module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jay Jorgenson, Anders Karlsson, Lejla
   Smajlović, "Resultants, Recursive Formulas and Binet Formulas for $\textrm{SU}(N)$ Verlinde
   Sums", arXiv:2609.36088, https://arxiv.org/abs/2609.36088. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.LinearRecurrence.Basic
public import Mathlib.Algebra.LinearRecurrence
public import Mathlib.NumberTheory.Cyclotomic.Gal
public import Papers.arxiv_2609_36088.Bracelet
public import Papers.arxiv_2609_36088.RecursionBinet

import Mathlib.FieldTheory.Galois.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.RootsOfUnity.Complex
import TauCeti.FieldTheory.Galois.FixedField

/-!
# Galois and Dihedral Reduction of $\mathrm{SU}(N)$ Verlinde Recursions

This module formalizes Sections 5.1–5.2 and the minimal recursion theorem (Section 5.3) of
Jorgenson, Karlsson, and Smajlović, *Resultants, Recursive Formulas and Binet Formulas for
$\mathrm{SU}(N)$ Verlinde Sums* (`arXiv:2609.36088`, `v1`), verified under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2609.36088».alcoveToZModSet`, `alcoveEquivZModSubsets`, `galoisActAlcove`:
  bijection between $\mathcal{A}(m, N)$ and $N$-element subsets of $\mathbb{Z}/m\mathbb{Z}$
  containing $0$, and the induced $(\mathbb{Z}/m\mathbb{Z})^\times$-action.
* `Papers.«arxiv-2609.36088».cyclotomicSubfield`, `realCyclotomicSubfield`, `alcoveRootCyclo`:
  the cyclotomic field $\mathbb{Q}(\zeta_m) \subset \mathbb{C}$ and its maximal real subfield
  $\mathbb{Q}(\zeta_m)^+ \subset \mathbb{R}$, with Galois equivariance
  $\sigma_t(r_x) = r_{\sigma_t \cdot x}$.
* `Papers.«arxiv-2609.36088».verlindeIntPoly`, `map_verlindeIntPoly`,
  `natDegree_dvd_totient_div_two_of_irreducible_dvd_verlindePoly`: integrality
  $D_N(w) \in \mathbb{Z}[w]$ and the cyclotomic field degree bound $\deg(q) \mid \varphi(m) / 2$
  for irreducible $\mathbb{Q}$-factors $q \mid D_N$ (`lem:galois`).
* `Papers.«arxiv-2609.36088».alcoveRoot_eq_subsetRho`, `subsetRho_affine_invariant`,
  `subsetRho_dihedral_smul`: affine and dihedral $D_m$-invariance of $\rho(T)$ (`lem:dihedral`).
* `Papers.«arxiv-2609.36088».verlindeShiftSeq`, `minimalVerlindePoly`,
  `minimalVerlindeRecurrence`, `kMin_le_order_of_isSolution`,
  `kMin_le_order_of_isSolution_complex`, `isLeast_verlindeShiftSeq_recurrence_order`,
  `isLeast_verlindeShiftSeq_complex_recurrence_order`,
  `exists_rat_minimalVerlindeRecurrence`: exact minimal linear recursion order $K_{\min}(N, m)$
  over $\mathbb{R}$ and $\mathbb{C}$ and rationality of its coefficients (`thm:minrec`).

## Source correspondence

* `JKS_SUN_26Sep_AK.tex`, Sections 5.1–5.3 (`lem:galois`, `lem:dihedral`, `thm:minrec`,
  `arXiv:2609.36088`).
-/

public section

namespace Papers.arxiv_2609_36088

open Complex Polynomial

/-! ### Section 5.1: $(\mathbb{Z}/m\mathbb{Z})^\times$-action on $\mathcal{A}(m, N)$ -/

/-- The underlying subset $\{0, x_1, \dots, x_{N-1}\} \bmod m \subset \mathbb{Z}/m\mathbb{Z}$
associated to an alcove tuple $x$. -/
def alcoveToZModSet (m : ℕ) {N : ℕ} (x : Fin (N - 1) → ℤ) : Finset (ZMod m) :=
  Finset.univ.image fun a : Fin N ↦ ((alcoveExtFin x a : ℤ) : ZMod m)

theorem alcoveToZModSet_def (m : ℕ) {N : ℕ} (x : Fin (N - 1) → ℤ) :
    alcoveToZModSet m x = Finset.univ.image fun a : Fin N ↦ ((alcoveExtFin x a : ℤ) : ZMod m) := by
  rfl

private lemma int_cast_zmod_val {m : ℕ} (hm : 1 ≤ m) {z : ℤ} (h0 : 0 ≤ z) (hlt : z < m) :
    (((z : ZMod m).val : ℤ)) = z := by
  have : NeZero m := ⟨by omega⟩
  have hz : z = (z.toNat : ℤ) := (Int.toNat_of_nonneg h0).symm
  rw [hz, Int.cast_natCast, ZMod.val_natCast_of_lt (by omega)]

/-- For $1 \le N$, the element $0 \in \mathbb{Z}/m\mathbb{Z}$ belongs to `alcoveToZModSet m x`. -/
theorem zero_mem_alcoveToZModSet {m N : ℕ} (hN : 1 ≤ N) (x : Fin (N - 1) → ℤ) :
    (0 : ZMod m) ∈ alcoveToZModSet m x := by
  rw [alcoveToZModSet_def, Finset.mem_image]
  exact ⟨⟨0, hN⟩, Finset.mem_univ _, by simp [alcoveExtFin_zero hN]⟩

/-- For $1 \le N$, $1 \le m$, and $x \in \mathcal{A}(m, N)$, the reduction modulo $m$ of
`alcoveExtFin x` is injective. -/
theorem alcoveExtFin_zmod_injective {m N : ℕ} (hN : 1 ≤ N) (hm : 1 ≤ m) {x : Fin (N - 1) → ℤ}
    (hx : x ∈ alcove m N) :
    Function.Injective (fun a : Fin N ↦ ((alcoveExtFin x a : ℤ) : ZMod m)) := by
  intro a b hab
  dsimp only at hab
  have ha := alcoveExtFin_bounds hN hm hx a
  have hb := alcoveExtFin_bounds hN hm hx b
  have hval : alcoveExtFin x a = alcoveExtFin x b := by
    rw [← int_cast_zmod_val hm ha.1 ha.2, ← int_cast_zmod_val hm hb.1 hb.2, hab]
  exact (strictMono_alcoveExtFin hN hx).injective hval

/-- For $1 \le N$, $1 \le m$, and $x \in \mathcal{A}(m, N)$, `alcoveToZModSet m x` has
cardinality $N$. -/
theorem card_alcoveToZModSet {m N : ℕ} (hN : 1 ≤ N) (hm : 1 ≤ m) {x : Fin (N - 1) → ℤ}
    (hx : x ∈ alcove m N) : (alcoveToZModSet m x).card = N := by
  rw [alcoveToZModSet_def, Finset.card_image_of_injective _ (alcoveExtFin_zmod_injective hN hm hx),
    Finset.card_fin]

private lemma alcoveToZModSet_erase_zero_image {m N : ℕ} (hN : 1 ≤ N) (hm : 1 ≤ m)
    {x : Fin (N - 1) → ℤ} (hx : x ∈ alcove m N) :
    ((alcoveToZModSet m x).erase 0).image (fun y : ZMod m ↦ (y.val : ℤ)) =
      Finset.univ.image x := by
  have : NeZero m := ⟨by omega⟩
  obtain ⟨_, hbds⟩ := mem_alcove_iff.mp hx
  ext z
  simp only [Finset.mem_image, Finset.mem_erase, alcoveToZModSet_def, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨y, ⟨hy0, ⟨a, rfl⟩⟩, rfl⟩
    have ha0 : a.1 ≠ 0 := by
      intro h0
      have ha : a = ⟨0, hN⟩ := Fin.ext h0
      rw [ha, alcoveExtFin_zero hN, Int.cast_zero] at hy0
      exact hy0 rfl
    let i : Fin (N - 1) := ⟨a.1 - 1, by omega⟩
    have ha : a = ⟨i.1 + 1, by omega⟩ := Fin.ext (by simp [i]; omega)
    refine ⟨i, ?_⟩
    rw [ha, alcoveExtFin_succ hN, int_cast_zmod_val hm (le_of_lt (hbds i).1) (hbds i).2]
  · rintro ⟨i, rfl⟩
    refine ⟨((x i : ℤ) : ZMod m), ⟨?_, ⟨⟨i.1 + 1, by omega⟩, by simp [alcoveExtFin_succ hN]⟩⟩,
      int_cast_zmod_val hm (le_of_lt (hbds i).1) (hbds i).2⟩
    intro h0
    have hval := int_cast_zmod_val hm (le_of_lt (hbds i).1) (hbds i).2
    rw [h0, ZMod.val_zero] at hval
    have := (hbds i).1
    omega

/-- Bijection between the alcove $\mathcal{A}(m, N)$ and the set of $N$-element subsets of
$\mathbb{Z}/m\mathbb{Z}$ containing $0$, for $1 \le N$ and $1 \le m$. -/
def alcoveEquivZModSubsets (m N : ℕ) (hN : 1 ≤ N) (hm : 1 ≤ m) :
    alcove m N ≃ {T : Finset (ZMod m) // T.card = N ∧ (0 : ZMod m) ∈ T} where
  toFun x := ⟨alcoveToZModSet m x.1, card_alcoveToZModSet hN hm x.2,
    zero_mem_alcoveToZModSet hN x.1⟩
  invFun T := by
    have : NeZero m := ⟨by omega⟩
    let S : Finset ℤ := (T.1.erase 0).image fun y : ZMod m ↦ (y.val : ℤ)
    have hinj : Function.Injective (fun y : ZMod m ↦ (y.val : ℤ)) := fun y₁ y₂ h ↦
      ZMod.val_injective m (Int.ofNat.inj h)
    have hScard : S.card = N - 1 := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_erase_of_mem T.2.2, T.2.1]
    refine ⟨fun i ↦ S.orderEmbOfFin hScard i,
      mem_alcove_iff.mpr ⟨(S.orderEmbOfFin hScard).strictMono, fun i ↦ ?_⟩⟩
    have hmem := S.orderEmbOfFin_mem hScard i
    simp only [S, Finset.mem_image, Finset.mem_erase] at hmem
    obtain ⟨y, ⟨hy0, _⟩, hyz⟩ := hmem
    rw [← hyz]
    refine ⟨?_, Int.ofNat_lt.mpr (ZMod.val_lt y)⟩
    exact Int.natCast_pos.mpr (Nat.pos_of_ne_zero fun h0 ↦ hy0 ((ZMod.val_eq_zero y).mp h0))
  left_inv x := by
    have : NeZero m := ⟨by omega⟩
    apply Subtype.ext
    dsimp only
    let S : Finset ℤ :=
      ((alcoveToZModSet m x.1).erase 0).image fun y : ZMod m ↦ (y.val : ℤ)
    have hinj : Function.Injective fun y : ZMod m ↦ (y.val : ℤ) := fun y₁ y₂ h ↦
      ZMod.val_injective m (Int.ofNat.inj h)
    have hScard : S.card = N - 1 := by
      dsimp only [S]
      rw [Finset.card_image_of_injective _ hinj,
        Finset.card_erase_of_mem (zero_mem_alcoveToZModSet hN x.1), card_alcoveToZModSet hN hm x.2]
    have himg : S = Finset.univ.image x.1 := alcoveToZModSet_erase_zero_image hN hm x.2
    have hxmono := (mem_alcove_iff.mp x.2).1
    have hrel := StrictMono.range_inj_of_wellFoundedLT
      (S.orderEmbOfFin hScard).strictMono hxmono
    change (fun i ↦ S.orderEmbOfFin hScard i) = x.1
    funext i
    refine congrFun (hrel.mp ?_) i
    rw [Finset.range_orderEmbOfFin, himg]
    ext z
    simp
  right_inv T := by
    have : NeZero m := ⟨by omega⟩
    let S : Finset ℤ := (T.1.erase 0).image fun u : ZMod m ↦ (u.val : ℤ)
    have hinj : Function.Injective (fun u : ZMod m ↦ (u.val : ℤ)) := fun y₁ y₂ h ↦
      ZMod.val_injective m (Int.ofNat.inj h)
    have hScard : S.card = N - 1 := by
      dsimp only [S]
      rw [Finset.card_image_of_injective _ hinj, Finset.card_erase_of_mem T.2.2, T.2.1]
    apply Subtype.ext
    ext y
    simp only [alcoveToZModSet_def, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨a, rfl⟩
      by_cases ha0 : a.1 = 0
      · have ha : a = ⟨0, hN⟩ := Fin.ext ha0
        rw [ha, alcoveExtFin_zero hN]
        simpa using T.2.2
      · let i : Fin (N - 1) := ⟨a.1 - 1, by omega⟩
        have ha : a = ⟨i.1 + 1, by omega⟩ := Fin.ext (by simp [i]; omega)
        rw [ha, alcoveExtFin_succ hN]
        have hmem := S.orderEmbOfFin_mem hScard i
        simp only [S, Finset.mem_image, Finset.mem_erase] at hmem
        obtain ⟨u, ⟨_, huT⟩, hu⟩ := hmem
        change (((S.orderEmbOfFin hScard i : ℤ) : ZMod m) ∈ T.1)
        rw [← hu, Int.cast_natCast, ZMod.natCast_zmod_val]
        exact huT
    · intro hyT
      by_cases hy0 : y = 0
      · subst hy0
        exact ⟨⟨0, hN⟩, by simp [alcoveExtFin_zero hN]⟩
      · have hmem : (y.val : ℤ) ∈ S :=
          Finset.mem_image.mpr ⟨y, Finset.mem_erase.mpr ⟨hy0, hyT⟩, rfl⟩
        have hrange : (y.val : ℤ) ∈ Set.range (S.orderEmbOfFin hScard) := by
          rw [Finset.range_orderEmbOfFin]
          exact hmem
        obtain ⟨i, hi⟩ := hrange
        refine ⟨⟨i.1 + 1, by omega⟩, ?_⟩
        rw [alcoveExtFin_succ hN]
        change (((S.orderEmbOfFin hScard i : ℤ) : ZMod m) = y)
        rw [hi, Int.cast_natCast, ZMod.natCast_zmod_val]

private lemma units_mul_injective {R : Type*} [Monoid R] (u : Rˣ) :
    Function.Injective fun x : R ↦ (u : R) * x :=
  fun x y h ↦ by simpa [← mul_assoc] using congrArg (fun z ↦ (↑u⁻¹ : R) * z) h

private def unitsActZModSubsets (m N : ℕ) (t : (ZMod m)ˣ) :
    Equiv.Perm {T : Finset (ZMod m) // T.card = N ∧ (0 : ZMod m) ∈ T} where
  toFun T :=
    ⟨T.1.image (fun y ↦ (t : ZMod m) * y),
      by rw [Finset.card_image_of_injective _ (units_mul_injective t), T.2.1],
      Finset.mem_image.mpr ⟨0, T.2.2, mul_zero _⟩⟩
  invFun T :=
    ⟨T.1.image (fun y ↦ ((t⁻¹ : (ZMod m)ˣ) : ZMod m) * y),
      by rw [Finset.card_image_of_injective _ (units_mul_injective t⁻¹), T.2.1],
      Finset.mem_image.mpr ⟨0, T.2.2, mul_zero _⟩⟩
  left_inv T := by
    apply Subtype.ext
    ext y
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      simpa [← mul_assoc] using hz
    · intro hy
      exact ⟨(t : ZMod m) * y, ⟨y, hy, rfl⟩, by simp [← mul_assoc]⟩
  right_inv T := by
    apply Subtype.ext
    ext y
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      simpa [← mul_assoc] using hz
    · intro hy
      exact ⟨((t⁻¹ : (ZMod m)ˣ) : ZMod m) * y, ⟨y, hy, rfl⟩, by simp [← mul_assoc]⟩

/-- The permutation of $\mathcal{A}(m, N)$ induced by multiplication by
$t \in (\mathbb{Z}/m\mathbb{Z})^\times$ on underlying $N$-element subsets containing $0$. -/
def galoisActAlcove (m N : ℕ) (t : (ZMod m)ˣ) : Equiv.Perm (alcove m N) :=
  if h : 1 ≤ N ∧ 1 ≤ m then
    (alcoveEquivZModSubsets m N h.1 h.2).trans
      ((unitsActZModSubsets m N t).trans (alcoveEquivZModSubsets m N h.1 h.2).symm)
  else
    Equiv.refl _

/-- Characterization of `galoisActAlcove`: multiplying the underlying subset by
$t \in (\mathbb{Z}/m\mathbb{Z})^\times$. -/
theorem alcoveToZModSet_galoisActAlcove {m N : ℕ} (hN : 1 ≤ N) (hm : 1 ≤ m) (t : (ZMod m)ˣ)
    (x : alcove m N) :
    alcoveToZModSet m (galoisActAlcove m N t x).1 =
      (alcoveToZModSet m x.1).image fun y ↦ (t : ZMod m) * y := by
  have h : 1 ≤ N ∧ 1 ≤ m := ⟨hN, hm⟩
  have h1 : alcoveEquivZModSubsets m N hN hm (galoisActAlcove m N t x) =
      unitsActZModSubsets m N t (alcoveEquivZModSubsets m N hN hm x) := by
    simp [galoisActAlcove, h]
  exact congrArg Subtype.val h1

/-! ### Cyclotomic field $\mathbb{Q}(\zeta_m)$, Galois equivariance, and integrality of $D_N$ -/

/-- The cyclotomic subfield $\mathbb{Q}(\zeta_m) \subset \mathbb{C}$ generated by
$\zeta_m = e^{2\pi i / m}$. -/
noncomputable def cyclotomicSubfield (m : ℕ) : IntermediateField ℚ ℂ :=
  IntermediateField.adjoin ℚ {circleRoot m 1}

theorem cyclotomicSubfield_def (m : ℕ) :
    cyclotomicSubfield m = IntermediateField.adjoin ℚ {circleRoot m 1} := by
  rfl

/-- The maximal real subfield $\mathbb{Q}(\zeta_m)^+ = \mathbb{Q}(\zeta_m) \cap \mathbb{R}$ as
an intermediate field of $\mathbb{R}/\mathbb{Q}$. -/
noncomputable def realCyclotomicSubfield (m : ℕ) : IntermediateField ℚ ℝ where
  carrier := {r : ℝ | (r : ℂ) ∈ cyclotomicSubfield m}
  mul_mem' ha hb := by
    change ((_ : ℝ) : ℂ) ∈ cyclotomicSubfield m
    rw [Complex.ofReal_mul]
    exact (cyclotomicSubfield m).mul_mem ha hb
  one_mem' := by
    change ((1 : ℝ) : ℂ) ∈ cyclotomicSubfield m
    rw [Complex.ofReal_one]
    exact (cyclotomicSubfield m).one_mem
  add_mem' ha hb := by
    change ((_ : ℝ) : ℂ) ∈ cyclotomicSubfield m
    rw [Complex.ofReal_add]
    exact (cyclotomicSubfield m).add_mem ha hb
  zero_mem' := by
    change ((0 : ℝ) : ℂ) ∈ cyclotomicSubfield m
    rw [Complex.ofReal_zero]
    exact (cyclotomicSubfield m).zero_mem
  inv_mem' := by
    intro _ ha
    change ((_ : ℝ) : ℂ) ∈ cyclotomicSubfield m
    rw [Complex.ofReal_inv]
    exact (cyclotomicSubfield m).inv_mem ha
  algebraMap_mem' q := by
    change ((q : ℝ) : ℂ) ∈ cyclotomicSubfield m
    rw [Complex.ofReal_ratCast]
    exact (cyclotomicSubfield m).algebraMap_mem q

@[simp]
theorem mem_realCyclotomicSubfield_iff {m : ℕ} {r : ℝ} :
    r ∈ realCyclotomicSubfield m ↔ (r : ℂ) ∈ cyclotomicSubfield m :=
  Iff.rfl

/-- For $1 \le m$, `circleRoot m 1` is a primitive $m$-th root of unity in $\mathbb{C}$. -/
theorem circleRoot_one_isPrimitiveRoot {m : ℕ} (hm : 1 ≤ m) :
    IsPrimitiveRoot (circleRoot m 1) m := by
  have h : circleRoot m 1 = Complex.exp (2 * Real.pi * Complex.I / (m : ℂ)) := by
    rw [circleRoot_def]
    simp
  rw [h]
  exact Complex.isPrimitiveRoot_exp m (by omega)

/-- For $1 \le m$, `cyclotomicSubfield m` is a cyclotomic extension of $\mathbb{Q}$ of order $m$. -/
theorem isCyclotomicExtension_cyclotomicSubfield {m : ℕ} (hm : 1 ≤ m) :
    IsCyclotomicExtension {m} ℚ (cyclotomicSubfield m) := by
  have : NeZero m := ⟨by omega⟩
  exact (IntermediateField.isCyclotomicExtension_singleton_iff_eq_adjoin
    m ℚ ℂ (cyclotomicSubfield m) (circleRoot_one_isPrimitiveRoot hm)).mpr rfl

/-- Integer powers of `circleRoot m 1` match `circleRoot m z`. -/
theorem circleRoot_eq_zpow (m : ℕ) (z : ℤ) : circleRoot m z = circleRoot m 1 ^ z := by
  rw [circleRoot_def, circleRoot_def, ← Complex.exp_int_mul]
  congr 1
  simp only [Int.cast_one, mul_one]
  ring

/-- `circleRoot m z` depends only on $z \bmod m$ whenever $1 \le m$. -/
theorem circleRoot_eq_of_zmod_eq {m : ℕ} (hm : 1 ≤ m) {z₁ z₂ : ℤ}
    (h : (z₁ : ZMod m) = (z₂ : ZMod m)) : circleRoot m z₁ = circleRoot m z₂ := by
  have hdvd : (m : ℤ) ∣ z₁ - z₂ := (ZMod.intCast_eq_intCast_iff_dvd_sub z₂ z₁ m).mp h.symm
  obtain ⟨k, hk⟩ := hdvd
  have hz : z₁ = z₂ + (m : ℤ) * k := by omega
  rw [hz, circleRoot_add, circleRoot_eq_zpow m ((m : ℤ) * k), zpow_mul, zpow_natCast,
    circleRoot_pow_eq_one (by omega), one_zpow, mul_one]

/-- `zmodCircle m` is the well-defined evaluation of `circleRoot m` on $\mathbb{Z}/m\mathbb{Z}$. -/
theorem zmodCircle_intCast {m : ℕ} (hm : 1 ≤ m) (z : ℤ) :
    zmodCircle m (z : ZMod m) = circleRoot m z := by
  have : NeZero m := ⟨by omega⟩
  rw [zmodCircle_def]
  refine circleRoot_eq_of_zmod_eq hm ?_
  simp

/-- Every `circleRoot m z` belongs to `cyclotomicSubfield m`. -/
theorem circleRoot_mem_cyclotomicSubfield (m : ℕ) (z : ℤ) :
    circleRoot m z ∈ cyclotomicSubfield m := by
  rw [circleRoot_eq_zpow]
  exact zpow_mem (IntermediateField.mem_adjoin_simple_self ℚ (circleRoot m 1)) z

/-- The root of unity `circleRoot m z` viewed as an element of `cyclotomicSubfield m`. -/
noncomputable def circleRootCyclo (m : ℕ) (z : ℤ) : cyclotomicSubfield m :=
  ⟨circleRoot m z, circleRoot_mem_cyclotomicSubfield m z⟩

@[simp]
theorem coe_circleRootCyclo (m : ℕ) (z : ℤ) : (circleRootCyclo m z : ℂ) = circleRoot m z := by
  rfl

/-- Complex formula for `alcoveRoot`:
$r_x = \Delta(u(x)) \Delta(\overline{u(x)})$ in $\mathbb{C}$. -/
theorem alcoveRoot_complex_eq_mul_conj (m : ℕ) {N : ℕ} (x : Fin (N - 1) → ℤ) :
    (alcoveRoot m x : ℂ) =
      vandermondeProd (fun a : Fin N ↦ circleRoot m (alcoveExtFin x a)) *
        vandermondeProd (fun a : Fin N ↦ circleRoot m (-alcoveExtFin x a)) := by
  rw [alcoveRoot_eq_normSq_vandermondeProd, Complex.normSq_eq_conj_mul_self, mul_comm,
    map_vandermondeProd]
  congr 1
  · congr 1
    funext a
    exact alcoveTupleC_apply m x a
  · congr 1
    funext a
    rw [alcoveTupleC_apply, star_circleRoot]

/-- Every alcove root `alcoveRoot m x` lies in $\mathbb{Q}(\zeta_m) \subset \mathbb{C}$. -/
theorem alcoveRoot_mem_cyclotomicSubfield (m : ℕ) {N : ℕ} (x : Fin (N - 1) → ℤ) :
    (alcoveRoot m x : ℂ) ∈ cyclotomicSubfield m := by
  rw [alcoveRoot_complex_eq_mul_conj]
  refine (cyclotomicSubfield m).mul_mem ?_ ?_
  · rw [vandermondeProd_def]
    exact prod_mem fun a _ ↦ prod_mem fun b _ ↦ (cyclotomicSubfield m).sub_mem
      (circleRoot_mem_cyclotomicSubfield m _) (circleRoot_mem_cyclotomicSubfield m _)
  · rw [vandermondeProd_def]
    exact prod_mem fun a _ ↦ prod_mem fun b _ ↦ (cyclotomicSubfield m).sub_mem
      (circleRoot_mem_cyclotomicSubfield m _) (circleRoot_mem_cyclotomicSubfield m _)

/-- Every alcove root `alcoveRoot m x` lies in the maximal real subfield
$\mathbb{Q}(\zeta_m)^+ \subset \mathbb{R}$. -/
theorem alcoveRoot_mem_realCyclotomicSubfield (m : ℕ) {N : ℕ} (x : Fin (N - 1) → ℤ) :
    alcoveRoot m x ∈ realCyclotomicSubfield m :=
  alcoveRoot_mem_cyclotomicSubfield m x

/-- The alcove root $r_x$ viewed as an element of `cyclotomicSubfield m`. -/
noncomputable def alcoveRootCyclo (m : ℕ) {N : ℕ} (x : Fin (N - 1) → ℤ) : cyclotomicSubfield m :=
  ⟨(alcoveRoot m x : ℂ), alcoveRoot_mem_cyclotomicSubfield m x⟩

@[simp]
theorem coe_alcoveRootCyclo (m : ℕ) {N : ℕ} (x : Fin (N - 1) → ℤ) :
    (alcoveRootCyclo m x : ℂ) = (alcoveRoot m x : ℂ) := by
  rfl

private lemma alcoveRootCyclo_eq_mul (m : ℕ) {N : ℕ} (x : Fin (N - 1) → ℤ) :
    alcoveRootCyclo m x =
      vandermondeProd (fun a : Fin N ↦ circleRootCyclo m (alcoveExtFin x a)) *
        vandermondeProd (fun a : Fin N ↦ circleRootCyclo m (-alcoveExtFin x a)) := by
  apply Subtype.ext
  have h1 : ((vandermondeProd (fun a : Fin N ↦ circleRootCyclo m (alcoveExtFin x a)) :
      cyclotomicSubfield m) : ℂ) =
      vandermondeProd (fun a : Fin N ↦ circleRoot m (alcoveExtFin x a)) := by
    simpa [coe_circleRootCyclo] using
      map_vandermondeProd (cyclotomicSubfield m).val.toRingHom
        (fun a : Fin N ↦ circleRootCyclo m (alcoveExtFin x a))
  have h2 : ((vandermondeProd (fun a : Fin N ↦ circleRootCyclo m (-alcoveExtFin x a)) :
      cyclotomicSubfield m) : ℂ) =
      vandermondeProd (fun a : Fin N ↦ circleRoot m (-alcoveExtFin x a)) := by
    simpa [coe_circleRootCyclo] using
      map_vandermondeProd (cyclotomicSubfield m).val.toRingHom
        (fun a : Fin N ↦ circleRootCyclo m (-alcoveExtFin x a))
  simp only [coe_alcoveRootCyclo, IntermediateField.coe_mul, h1, h2]
  exact alcoveRoot_complex_eq_mul_conj m x

/-- Galois equivariance (`lem:galois`, first claim): for any
$\sigma \in \mathrm{Gal}(\mathbb{Q}(\zeta_m)/\mathbb{Q})$ corresponding to
$t \in (\mathbb{Z}/m\mathbb{Z})^\times$, $\sigma(r_x) = r_{\sigma_t \cdot x}$. -/
theorem galois_alcoveRootCyclo {m N : ℕ} (hN : 1 ≤ N) (hm : 1 ≤ m)
    (σ : cyclotomicSubfield m ≃ₐ[ℚ] cyclotomicSubfield m) (x : alcove m N) :
    let _ : NeZero m := ⟨by omega⟩
    let _ : IsCyclotomicExtension {m} ℚ (cyclotomicSubfield m) :=
      isCyclotomicExtension_cyclotomicSubfield hm
    let t : (ZMod m)ˣ :=
      IsCyclotomicExtension.autEquivPow (cyclotomicSubfield m)
        (Polynomial.cyclotomic.irreducible_rat (by omega)) σ
    σ (alcoveRootCyclo m x.1) = alcoveRootCyclo m (galoisActAlcove m N t x).1 := by
  have : NeZero m := ⟨by omega⟩
  have : IsCyclotomicExtension {m} ℚ (cyclotomicSubfield m) :=
    isCyclotomicExtension_cyclotomicSubfield hm
  set hirr := Polynomial.cyclotomic.irreducible_rat (n := m) (by omega)
  set t : (ZMod m)ˣ := IsCyclotomicExtension.autEquivPow (cyclotomicSubfield m) hirr σ
  have hσ_root : ∀ z : ℤ, σ (circleRootCyclo m z) =
      circleRootCyclo m (z * ((t : ZMod m).val : ℤ)) := by
    intro z
    have hpow : circleRootCyclo m z ^ m = 1 := by
      apply Subtype.ext
      simpa using circleRoot_pow_eq_one (by omega) z
    have hact :=
      IsCyclotomicExtension.autEquivPow_apply_of_pow_eq_one (cyclotomicSubfield m) hirr σ hpow
    apply Subtype.ext
    change (σ (circleRootCyclo m z) : ℂ) = circleRoot m (z * ((t : ZMod m).val : ℤ))
    rw [hact]
    push_cast
    rw [coe_circleRootCyclo, circleRoot_eq_zpow m z, circleRoot_eq_zpow m (z * _),
      ← zpow_natCast, ← zpow_mul]
  apply Subtype.ext
  have hmap : (σ (alcoveRootCyclo m x.1) : ℂ) =
      vandermondeProd (fun a : Fin N ↦
        circleRoot m (alcoveExtFin x.1 a * ((t : ZMod m).val : ℤ))) *
      vandermondeProd (fun a : Fin N ↦
        circleRoot m (-(alcoveExtFin x.1 a * ((t : ZMod m).val : ℤ)))) := by
    rw [alcoveRootCyclo_eq_mul, map_mul]
    change ((σ.toRingHom (vandermondeProd fun a ↦ circleRootCyclo m (alcoveExtFin x.1 a)) *
        σ.toRingHom (vandermondeProd fun a ↦ circleRootCyclo m (-alcoveExtFin x.1 a)) :
        cyclotomicSubfield m) : ℂ) = _
    rw [map_vandermondeProd σ.toRingHom, map_vandermondeProd σ.toRingHom]
    have hsub : ∀ f : Fin N → cyclotomicSubfield m,
        ((vandermondeProd f : cyclotomicSubfield m) : ℂ) =
          vandermondeProd (fun a ↦ (f a : ℂ)) := fun f ↦
      map_vandermondeProd (cyclotomicSubfield m).val.toRingHom f
    rw [IntermediateField.coe_mul, hsub, hsub]
    congr 1
    · congr 1; funext a; exact congrArg Subtype.val (hσ_root (alcoveExtFin x.1 a))
    · congr 1; funext a
      simpa [neg_mul] using congrArg Subtype.val (hσ_root (-alcoveExtFin x.1 a))
  rw [hmap, coe_alcoveRootCyclo]
  let y := galoisActAlcove m N t x
  have hset : alcoveToZModSet m y.1 =
      (alcoveToZModSet m x.1).image fun u ↦ (t : ZMod m) * u :=
    alcoveToZModSet_galoisActAlcove hN hm t x
  let f₁ : Fin N → ZMod m := fun a ↦ ((alcoveExtFin y.1 a : ℤ) : ZMod m)
  let f₂ : Fin N → ZMod m := fun a ↦ (t : ZMod m) * ((alcoveExtFin x.1 a : ℤ) : ZMod m)
  have hf₁ : Function.Injective f₁ := alcoveExtFin_zmod_injective hN hm y.2
  have hf₂ : Function.Injective f₂ :=
    (units_mul_injective t).comp (alcoveExtFin_zmod_injective hN hm x.2)
  have hrange : ∀ a : Fin N, ∃ b : Fin N, f₁ b = f₂ a := by
    intro a
    have hmem : f₂ a ∈ alcoveToZModSet m y.1 := by
      rw [hset, Finset.mem_image]
      exact ⟨((alcoveExtFin x.1 a : ℤ) : ZMod m),
        Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩, rfl⟩
    rw [alcoveToZModSet_def, Finset.mem_image] at hmem
    obtain ⟨b, _, hb⟩ := hmem
    exact ⟨b, hb⟩
  choose g hg using hrange
  have hg_inj : Function.Injective g := fun a₁ a₂ h ↦
    hf₂ (by rw [← hg a₁, ← hg a₂, h])
  let π : Equiv.Perm (Fin N) := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg_inj)
  have hπ : ∀ a : Fin N, circleRoot m (alcoveExtFin x.1 a * ((t : ZMod m).val : ℤ)) =
      alcoveTupleC m y.1 (π a) := by
    intro a
    rw [alcoveTupleC_apply]
    refine circleRoot_eq_of_zmod_eq hm ?_
    have hza : ((alcoveExtFin x.1 a * ((t : ZMod m).val : ℤ) : ℤ) : ZMod m) = f₂ a := by
      simp [f₂, mul_comm]
    rw [hza, ← hg a]
    rfl
  have hLHS : vandermondeProd (fun a : Fin N ↦
        circleRoot m (alcoveExtFin x.1 a * ((t : ZMod m).val : ℤ))) *
      vandermondeProd (fun a : Fin N ↦
        circleRoot m (-(alcoveExtFin x.1 a * ((t : ZMod m).val : ℤ)))) =
      (Complex.normSq (vandermondeProd (alcoveTupleC m y.1 ∘ π)) : ℂ) := by
    rw [Complex.normSq_eq_conj_mul_self, map_vandermondeProd, mul_comm]
    congr 1
    · congr 1; funext a; rw [Function.comp_apply, ← hπ a, star_circleRoot]
    · congr 1; funext a; exact hπ a
  rw [hLHS, normSq_vandermondeProd_comp_perm, alcoveRoot_eq_normSq_vandermondeProd]

private lemma isIntegral_coeff_prod_linear {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    {ι : Type*} (s : Finset ι) (f : ι → S) (hf : ∀ i ∈ s, IsIntegral R (f i)) :
    ∀ k : ℕ, IsIntegral R ((∏ i ∈ s, (X - C (f i))).coeff k) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro k
    rw [Finset.prod_empty, coeff_one]
    split_ifs
    · exact isIntegral_one
    · exact isIntegral_zero
  | insert a s ha ih =>
    intro k
    rw [Finset.prod_insert ha, coeff_mul]
    refine IsIntegral.sum _ fun p _ ↦ ?_
    refine IsIntegral.mul ?_ (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)) p.2)
    rw [coeff_sub, coeff_X, coeff_C]
    refine IsIntegral.sub ?_ ?_
    · split_ifs
      · exact isIntegral_one
      · exact isIntegral_zero
    · split_ifs
      · exact hf a (Finset.mem_insert_self a s)
      · exact isIntegral_zero

private lemma exists_rat_coeff_of_galois_invariant {m : ℕ} (hm : 1 ≤ m)
    (P : (cyclotomicSubfield m)[X])
    (hinv : ∀ σ : cyclotomicSubfield m ≃ₐ[ℚ] cyclotomicSubfield m, P.map σ.toRingHom = P)
    (k : ℕ) : ∃ q : ℚ, algebraMap ℚ (cyclotomicSubfield m) q = P.coeff k := by
  have : IsCyclotomicExtension {m} ℚ (cyclotomicSubfield m) :=
    isCyclotomicExtension_cyclotomicSubfield hm
  have : FiniteDimensional ℚ (cyclotomicSubfield m) :=
    IsCyclotomicExtension.finite {m} ℚ (cyclotomicSubfield m)
  have : IsGalois ℚ (cyclotomicSubfield m) :=
    IsCyclotomicExtension.isGalois {m} ℚ (cyclotomicSubfield m)
  have hmem : P.coeff k ∈ IntermediateField.fixedField
      (⊤ : Subgroup (cyclotomicSubfield m ≃ₐ[ℚ] cyclotomicSubfield m)) := by
    intro σ
    have hσ := congrArg (fun Q ↦ Q.coeff k) (hinv σ.1)
    rw [Polynomial.coeff_map] at hσ
    exact hσ
  rw [IsGalois.fixedField_top] at hmem
  exact IntermediateField.mem_bot.mp hmem

/-- Every coefficient of $D_N(w)$ is an integer whenever $1 \le N$ and $1 \le m$
(`lem:galois`, integrality). -/
theorem exists_int_coeff_verlindePoly {m N : ℕ} (hN : 1 ≤ N) (hm : 1 ≤ m) (k : ℕ) :
    ∃ n : ℤ, (n : ℝ) = (verlindePoly m N).coeff k := by
  have : NeZero m := ⟨by omega⟩
  have : IsCyclotomicExtension {m} ℚ (cyclotomicSubfield m) :=
    isCyclotomicExtension_cyclotomicSubfield hm
  set hirr := Polynomial.cyclotomic.irreducible_rat (n := m) (by omega)
  let P : (cyclotomicSubfield m)[X] :=
    ∏ x ∈ (alcove m N).attach, (X - C (alcoveRootCyclo m x.1))
  have hinv : ∀ σ : cyclotomicSubfield m ≃ₐ[ℚ] cyclotomicSubfield m, P.map σ.toRingHom = P := by
    intro σ
    let t : (ZMod m)ˣ := IsCyclotomicExtension.autEquivPow (cyclotomicSubfield m) hirr σ
    simp only [P, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    refine Finset.prod_bij (fun x _ ↦ galoisActAlcove m N t x)
      (fun x _ ↦ Finset.mem_attach _ _)
      (fun x₁ _ x₂ _ h ↦ (galoisActAlcove m N t).injective h)
      (fun y _ ↦ ⟨(galoisActAlcove m N t).symm y, Finset.mem_attach _ _,
        (galoisActAlcove m N t).apply_symm_apply y⟩)
      (fun x _ ↦ ?_)
    congr 1
    exact congrArg C (galois_alcoveRootCyclo hN hm σ x)
  obtain ⟨q, hq⟩ := exists_rat_coeff_of_galois_invariant hm P hinv k
  have hmapP : P.map (cyclotomicSubfield m).val.toRingHom =
      (verlindePoly m N).map Complex.ofRealHom := by
    rw [verlindePoly_def, Polynomial.map_prod, ← Finset.prod_attach (alcove m N)]
    simp only [Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
      Complex.ofRealHom_eq_coe]
    exact Finset.prod_congr rfl fun x _ ↦ rfl
  have hqR : (q : ℝ) = (verlindePoly m N).coeff k := by
    apply Complex.ofReal_injective
    have h1 := congrArg (fun Q ↦ Q.coeff k) hmapP
    simp only [Polynomial.coeff_map, Complex.ofRealHom_eq_coe] at h1
    have hqval : ((cyclotomicSubfield m).val.toRingHom (P.coeff k)) = ((q : ℝ) : ℂ) := by
      rw [← hq]
      simp
    exact hqval.symm.trans h1
  have hintR : IsIntegral ℤ ((verlindePoly m N).coeff k) := by
    rw [verlindePoly_def]
    exact isIntegral_coeff_prod_linear (alcove m N) (alcoveRoot m)
      (fun x hx ↦ isIntegral_alcoveRoot hx) k
  have hintQ : IsIntegral ℤ q := by
    rw [← hqR] at hintR
    exact (isIntegral_algebraMap_iff (R := ℤ) (A := ℚ) (B := ℝ)).mp hintR
  obtain ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff.mp hintQ
  exact ⟨n, by rw [← hqR, ← hn]; norm_cast⟩

/-- The integer polynomial $D_N(w) \in \mathbb{Z}[w]$ whose image in $\mathbb{R}[w]$ is
`verlindePoly m N`. -/
noncomputable def verlindeIntPoly (m N : ℕ) : ℤ[X] :=
  ∑ k ∈ Finset.range ((verlindePoly m N).natDegree + 1),
    Polynomial.monomial k (Int.floor ((verlindePoly m N).coeff k))

theorem verlindeIntPoly_def (m N : ℕ) :
    verlindeIntPoly m N =
      ∑ k ∈ Finset.range ((verlindePoly m N).natDegree + 1),
        Polynomial.monomial k (Int.floor ((verlindePoly m N).coeff k)) := by
  rfl

/-- Mapping `verlindeIntPoly m N` to $\mathbb{R}[w]$ recovers `verlindePoly m N`
(`lem:galois`: $D_N(w) \in \mathbb{Z}[w]$). -/
theorem map_verlindeIntPoly {m N : ℕ} (hN : 1 ≤ N) (hm : 1 ≤ m) :
    (verlindeIntPoly m N).map (Int.castRingHom ℝ) = verlindePoly m N := by
  ext k
  rw [Polynomial.coeff_map, verlindeIntPoly_def, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial, Finsupp.single_apply, Finset.sum_ite_eq', Finset.mem_range]
  split_ifs with hk
  · obtain ⟨n, hn⟩ := exists_int_coeff_verlindePoly hN hm k
    rw [← hn, Int.floor_intCast]
    rfl
  · rw [map_zero, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]

/-- `verlindeIntPoly m N` is monic whenever $1 \le N$ and $1 \le m$. -/
theorem monic_verlindeIntPoly {m N : ℕ} (hN : 1 ≤ N) (hm : 1 ≤ m) :
    (verlindeIntPoly m N).Monic := by
  have hmap := map_verlindeIntPoly hN hm
  have hmonic : ((verlindeIntPoly m N).map (Int.castRingHom ℝ)).Monic := by
    rw [hmap]
    exact monic_verlindePoly m N
  exact Polynomial.monic_of_injective (Int.cast_injective (α := ℝ)) hmonic

/-- Existence form of integrality: $D_N(w) \in \mathbb{Z}[w]$ is a monic integer polynomial. -/
theorem exists_intPoly_verlindePoly {m N : ℕ} (hN : 1 ≤ N) (hm : 1 ≤ m) :
    ∃ P : ℤ[X], P.Monic ∧ P.map (Int.castRingHom ℝ) = verlindePoly m N :=
  ⟨verlindeIntPoly m N, monic_verlindeIntPoly hN hm, map_verlindeIntPoly hN hm⟩

/-- The degree of the maximal real cyclotomic subfield satisfies
$[\mathbb{Q}(\zeta_m)^+ : \mathbb{Q}] = \varphi(m) / 2$ for $3 \le m$. -/
theorem finrank_realCyclotomicSubfield {m : ℕ} (hm : 3 ≤ m) :
    Module.finrank ℚ (realCyclotomicSubfield m) = Nat.totient m / 2 := by
  have hm1 : 1 ≤ m := by omega
  have : NeZero m := ⟨by omega⟩
  have : IsCyclotomicExtension {m} ℚ (cyclotomicSubfield m) :=
    isCyclotomicExtension_cyclotomicSubfield hm1
  have : FiniteDimensional ℚ (cyclotomicSubfield m) :=
    IsCyclotomicExtension.finite {m} ℚ (cyclotomicSubfield m)
  set hirr := Polynomial.cyclotomic.irreducible_rat (n := m) (by omega)
  let e := IsCyclotomicExtension.autEquivPow (cyclotomicSubfield m) hirr
  let τ : cyclotomicSubfield m ≃ₐ[ℚ] cyclotomicSubfield m := e.symm (-1 : (ZMod m)ˣ)
  have hτ_root : (τ (circleRootCyclo m 1) : ℂ) = starRingEnd ℂ (circleRoot m 1) := by
    have hpow : circleRootCyclo m 1 ^ m = 1 := by
      apply Subtype.ext
      simpa using circleRoot_pow_eq_one (by omega) 1
    have hact :=
      IsCyclotomicExtension.autEquivPow_apply_of_pow_eq_one (cyclotomicSubfield m) hirr τ hpow
    have heτ : e τ = (-1 : (ZMod m)ˣ) := e.apply_symm_apply _
    rw [show IsCyclotomicExtension.autEquivPow (cyclotomicSubfield m) hirr τ = (-1 : (ZMod m)ˣ)
      from heτ] at hact
    change (τ (circleRootCyclo m 1) : ℂ) = starRingEnd ℂ (circleRoot m 1)
    rw [hact]
    push_cast
    rw [coe_circleRootCyclo, ← zpow_natCast, ← circleRoot_eq_zpow m _, star_circleRoot]
    refine circleRoot_eq_of_zmod_eq hm1 ?_
    simp
  have hτ_conj : ∀ z : cyclotomicSubfield m, (τ z : ℂ) = starRingEnd ℂ (z : ℂ) := by
    let φ₁ : cyclotomicSubfield m →ₐ[ℚ] ℂ := (cyclotomicSubfield m).val.comp τ.toAlgHom
    let conjAlg : ℂ →ₐ[ℚ] ℂ :=
      { starRingEnd ℂ with
        commutes' := fun q ↦ by simp }
    let φ₂ : cyclotomicSubfield m →ₐ[ℚ] ℂ := conjAlg.comp (cyclotomicSubfield m).val
    have heq : φ₁ = φ₂ := by
      have htop : IntermediateField.adjoin ℚ ({circleRootCyclo m 1} : Set (cyclotomicSubfield m)) =
          ⊤ := by
        rw [eq_top_iff]
        intro z _
        have hmap : IntermediateField.map (cyclotomicSubfield m).val
            (IntermediateField.adjoin ℚ ({circleRootCyclo m 1} : Set (cyclotomicSubfield m))) =
            cyclotomicSubfield m := by
          rw [IntermediateField.adjoin_map, Set.image_singleton]
          rfl
        have hmem : (z : ℂ) ∈ IntermediateField.map (cyclotomicSubfield m).val
            (IntermediateField.adjoin ℚ ({circleRootCyclo m 1} : Set (cyclotomicSubfield m))) := by
          rw [hmap]
          exact z.2
        obtain ⟨w, hw, hwz⟩ := hmem
        have : w = z := Subtype.ext hwz
        rwa [← this]
      have hmem_eq : ∀ z ∈ IntermediateField.adjoin ℚ
          ({circleRootCyclo m 1} : Set (cyclotomicSubfield m)), φ₁ z = φ₂ z := by
        intro z hz
        induction hz using IntermediateField.adjoin_induction with
        | mem u hu =>
          rcases Set.mem_singleton_iff.mp hu with rfl
          exact hτ_root
        | algebraMap q => simp [φ₁, φ₂, conjAlg]
        | add _ _ _ _ ih1 ih2 => rw [map_add, map_add, ih1, ih2]
        | mul _ _ _ _ ih1 ih2 => rw [map_mul, map_mul, ih1, ih2]
        | inv _ _ ih => rw [map_inv₀, map_inv₀, ih]
      ext z
      exact hmem_eq z (by rw [htop]; trivial)
    intro z
    exact AlgHom.congr_fun heq z
  let Kplus := IntermediateField.fixedField (Subgroup.zpowers τ)
  let iso : realCyclotomicSubfield m ≃ₐ[ℚ] Kplus :=
    AlgEquiv.ofBijective
      { toFun := fun r ↦ ⟨⟨(r.1 : ℂ), r.2⟩,
          (IntermediateField.mem_fixedField_zpowers_iff τ _).mpr
            (Subtype.ext (by rw [hτ_conj]; exact Complex.conj_ofReal r.1))⟩
        map_one' := by ext; simp
        map_mul' := fun _ _ ↦ by ext; simp
        map_zero' := by ext; simp
        map_add' := fun _ _ ↦ by ext; simp
        commutes' := fun q ↦ by ext; simp }
      ⟨fun r₁ r₂ h ↦ by
        apply Subtype.ext
        apply Complex.ofReal_injective
        exact congrArg (fun z : Kplus ↦ (z.1 : ℂ)) h,
       fun z ↦ by
        have hfix : (τ z.1 : ℂ) = (z.1 : ℂ) :=
          congrArg Subtype.val ((IntermediateField.mem_fixedField_zpowers_iff τ z.1).mp z.2)
        rw [hτ_conj] at hfix
        have him : (z.1 : ℂ).im = 0 := Complex.conj_eq_iff_im.mp hfix
        have hre : ((z.1 : ℂ).re : ℂ) = (z.1 : ℂ) := Complex.ext rfl (by simp [him])
        refine ⟨⟨(z.1 : ℂ).re, by rw [mem_realCyclotomicSubfield_iff, hre]; exact z.1.2⟩, ?_⟩
        ext
        exact hre⟩
  have hord : orderOf τ = 2 := by
    have h1 : orderOf τ = orderOf (-1 : (ZMod m)ˣ) := e.symm.orderOf_eq (-1 : (ZMod m)ˣ)
    rw [h1]
    refine orderOf_eq_prime (by simp) ?_
    intro hneg
    have h2 : (2 : ZMod m) = 0 := by
      have hc : (-1 : ZMod m) = 1 := congrArg Units.val hneg
      have := add_eq_zero_iff_eq_neg.mpr hc.symm
      ring_nf at this ⊢
      exact this
    have hdvd : m ∣ 2 := (ZMod.natCast_eq_zero_iff 2 m).mp (by simpa using h2)
    have hle := Nat.le_of_dvd (by omega) hdvd
    omega
  have hmul : Module.finrank ℚ Kplus * orderOf τ = Module.finrank ℚ (cyclotomicSubfield m) :=
    IntermediateField.finrank_fixedField_zpowers_mul_orderOf τ
  have htot : Module.finrank ℚ (cyclotomicSubfield m) = Nat.totient m :=
    IsCyclotomicExtension.finrank (cyclotomicSubfield m) hirr
  rw [← iso.toLinearEquiv.finrank_eq, hord, htot] at hmul
  omega

/-- Cyclotomic degree bound (`lem:galois`, final claim): for $1 \le N$ and $3 \le m$, every
irreducible factor $q \in \mathbb{Q}[w]$ of $D_N(w)$ has degree dividing $\varphi(m) / 2$. -/
theorem natDegree_dvd_totient_div_two_of_irreducible_dvd_verlindePoly {m N : ℕ} (hN : 1 ≤ N)
    (hm : 3 ≤ m) {q : ℚ[X]} (hq : Irreducible q)
    (hdvd : q ∣ (verlindeIntPoly m N).map (Int.castRingHom ℚ)) :
    q.natDegree ∣ Nat.totient m / 2 := by
  have hm1 : 1 ≤ m := by omega
  have : IsCyclotomicExtension {m} ℚ (cyclotomicSubfield m) :=
    isCyclotomicExtension_cyclotomicSubfield hm1
  have : FiniteDimensional ℚ (cyclotomicSubfield m) :=
    IsCyclotomicExtension.finite {m} ℚ (cyclotomicSubfield m)
  have hfin : Module.finrank ℚ (realCyclotomicSubfield m) = Nat.totient m / 2 :=
    finrank_realCyclotomicSubfield hm
  have : FiniteDimensional ℚ (realCyclotomicSubfield m) := by
    have hpos : 0 < Nat.totient m / 2 := by
      have ht : 2 ≤ Nat.totient m := by
        have heven := Nat.totient_even (by omega : 2 < m)
        have hpos' := Nat.totient_pos.mpr (by omega : 0 < m)
        obtain ⟨k, hk⟩ := heven
        omega
      omega
    exact Module.finite_of_finrank_pos (by omega)
  let K := realCyclotomicSubfield m
  let ι : ℚ →+* K := algebraMap ℚ K
  let P_K : K[X] :=
    ∏ x ∈ alcove m N, (X - C (⟨alcoveRoot m x, alcoveRoot_mem_realCyclotomicSubfield m x⟩ : K))
  have hPK : ((verlindeIntPoly m N).map (Int.castRingHom ℚ)).map ι = P_K := by
    apply Polynomial.map_injective K.val.toRingHom K.val.injective
    rw [Polynomial.map_map, Polynomial.map_map]
    have hcomp : (K.val.toRingHom.comp ι).comp (Int.castRingHom ℚ) = Int.castRingHom ℝ :=
      RingHom.ext fun n ↦ by simp [ι]
    rw [hcomp, map_verlindeIntPoly hN hm1, verlindePoly_def, Polynomial.map_prod]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp [K]
  have hdvdK : q.map ι ∣ P_K := by
    rw [← hPK]
    exact Polynomial.map_dvd ι hdvd
  have hq_deg : 0 < (q.map ι).natDegree := by
    rw [Polynomial.natDegree_map_eq_of_injective ι.injective]
    exact hq.natDegree_pos
  obtain ⟨p, hp_irr, hp_dvd⟩ := WfDvdMonoid.exists_irreducible_factor
    (mt Polynomial.isUnit_iff_degree_eq_zero.mp (by
      intro h0
      have := Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq h0)
      omega))
    (Polynomial.ne_zero_of_natDegree_gt hq_deg)
  have hp_prod : p ∣ P_K := dvd_trans hp_dvd hdvdK
  have hdvd_mem : ∀ s : Finset (Fin (N - 1) → ℤ),
      p ∣ ∏ x ∈ s, (X - C (⟨alcoveRoot m x, alcoveRoot_mem_realCyclotomicSubfield m x⟩ : K)) →
      ∃ x ∈ s, p ∣ X - C (⟨alcoveRoot m x, alcoveRoot_mem_realCyclotomicSubfield m x⟩ : K) := by
    intro s hs
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.prod_empty] at hs
      exact absurd (isUnit_of_dvd_one hs) hp_irr.not_isUnit
    | insert a s ha ih =>
      rw [Finset.prod_insert ha] at hs
      rcases hp_irr.prime.dvd_or_dvd hs with h1 | h2
      · exact ⟨a, Finset.mem_insert_self a s, h1⟩
      · obtain ⟨x, hx, hxp⟩ := ih h2
        exact ⟨x, Finset.mem_insert_of_mem hx, hxp⟩
  obtain ⟨x, hx, hp_lin⟩ := hdvd_mem (alcove m N) hp_prod
  let r : K := ⟨alcoveRoot m x, alcoveRoot_mem_realCyclotomicSubfield m x⟩
  have hroot_p : p.IsRoot r := by
    have hlin_irr : Irreducible (X - C r) := Polynomial.irreducible_X_sub_C r
    obtain ⟨u, hu⟩ := hp_lin
    have hu_unit : IsUnit u := (hlin_irr.isUnit_or_isUnit hu).resolve_left hp_irr.not_isUnit
    obtain ⟨c, hc0, rfl⟩ := Polynomial.isUnit_iff.mp hu_unit
    have h0 : (X - C r).IsRoot r := by simp
    rw [hu, Polynomial.IsRoot, Polynomial.eval_mul, Polynomial.eval_C, mul_eq_zero] at h0
    exact h0.resolve_right hc0.ne_zero
  have hroot_q : Polynomial.aeval r q = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
    obtain ⟨g, hg⟩ := hp_dvd
    rw [hg, Polynomial.eval_mul, hroot_p, zero_mul]
  have hmin_dvd : minpoly ℚ r ∣ q := minpoly.dvd ℚ r hroot_q
  have hint_r : IsIntegral ℚ r := Algebra.IsIntegral.isIntegral r
  have hmin_irr : Irreducible (minpoly ℚ r) := minpoly.irreducible hint_r
  obtain ⟨g, hg⟩ := hmin_dvd
  have hg_unit : IsUnit g := (hq.isUnit_or_isUnit hg).resolve_left hmin_irr.not_isUnit
  obtain ⟨c, hc0, rfl⟩ := Polynomial.isUnit_iff.mp hg_unit
  have hdeg_eq : q.natDegree = (minpoly ℚ r).natDegree := by
    rw [hg, Polynomial.natDegree_mul_C hc0.ne_zero]
  rw [hdeg_eq, ← IntermediateField.adjoin.finrank hint_r, ← hfin]
  exact ⟨Module.finrank (IntermediateField.adjoin ℚ ({r} : Set K)) K,
    (Module.finrank_mul_finrank ℚ (IntermediateField.adjoin ℚ ({r} : Set K)) K).symm⟩

/-! ### Section 5.2: Dihedral symmetry (`lem:dihedral`) -/

/-- `alcoveRoot m x` equals `subsetRho` applied to its underlying subset in $\mathbb{Z}/m\mathbb{Z}$
(`lem:dihedral`, first identity). -/
theorem alcoveRoot_eq_subsetRho {m N : ℕ} (hN : 1 ≤ N) (hm : 1 ≤ m) {x : Fin (N - 1) → ℤ}
    (hx : x ∈ alcove m N) : alcoveRoot m x = subsetRho (alcoveToZModSet m x) := by
  let f : Fin N → alcoveToZModSet m x := fun a ↦
    ⟨((alcoveExtFin x a : ℤ) : ZMod m),
      by rw [alcoveToZModSet_def]; exact Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩⟩
  have hf_bij : Function.Bijective f := by
    refine ⟨fun a₁ a₂ h ↦ alcoveExtFin_zmod_injective hN hm hx (congrArg Subtype.val h), ?_⟩
    rintro ⟨y, hy⟩
    rw [alcoveToZModSet_def, Finset.mem_image] at hy
    obtain ⟨a, _, rfl⟩ := hy
    exact ⟨a, rfl⟩
  rw [subsetRho_eq_of_equiv (alcoveToZModSet m x) (Equiv.ofBijective f hf_bij),
    alcoveRoot_eq_normSq_vandermondeProd]
  congr 2
  funext a
  rw [alcoveTupleC_apply, Equiv.ofBijective_apply]
  exact (zmodCircle_intCast hm (alcoveExtFin x a)).symm

private lemma zmodCircle_add {m : ℕ} (hm : 1 ≤ m) (a b : ZMod m) :
    zmodCircle m (a + b) = zmodCircle m a * zmodCircle m b := by
  have : NeZero m := ⟨by omega⟩
  rw [zmodCircle_def, zmodCircle_def, zmodCircle_def, ← circleRoot_add]
  refine circleRoot_eq_of_zmod_eq hm ?_
  simp

private lemma zmodCircle_neg {m : ℕ} (hm : 1 ≤ m) (a : ZMod m) :
    zmodCircle m (-a) = starRingEnd ℂ (zmodCircle m a) := by
  have : NeZero m := ⟨by omega⟩
  rw [zmodCircle_def, zmodCircle_def, star_circleRoot]
  refine circleRoot_eq_of_zmod_eq hm ?_
  simp

/-- Affine invariance of $\rho(T)$ (`lem:dihedral`): for $1 \le m$, $c \in \mathbb{Z}/m\mathbb{Z}$,
and $\varepsilon \in \{\pm 1\}$, $\rho(\varepsilon T + c) = \rho(T)$. -/
theorem subsetRho_affine_invariant {m : ℕ} (hm : 1 ≤ m) (T : Finset (ZMod m)) (c : ZMod m)
    {ε : ℤ} (hε : ε = 1 ∨ ε = -1) :
    subsetRho (T.image fun t ↦ (ε : ZMod m) * t + c) = subsetRho T := by
  let g : ZMod m → ZMod m := fun t ↦ (ε : ZMod m) * t + c
  have hg_inj : Function.Injective g := by
    intro t₁ t₂ h
    rcases hε with rfl | rfl
    · simpa [g] using h
    · simpa [g] using h
  let e : Fin T.card ≃ T.image g :=
    Equiv.ofBijective
      (fun i ↦ ⟨g (T.equivFin.symm i).1,
        Finset.mem_image.mpr ⟨(T.equivFin.symm i).1, (T.equivFin.symm i).2, rfl⟩⟩)
      ⟨fun i₁ i₂ h ↦ T.equivFin.symm.injective (Subtype.ext (hg_inj (congrArg Subtype.val h))),
       fun ⟨y, hy⟩ ↦ by
        obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hy
        exact ⟨T.equivFin ⟨t, ht⟩, by simp⟩⟩
  rw [subsetRho_eq_of_equiv (T.image g) e, subsetRho_def, vandermondeProd_def, vandermondeProd_def,
    map_prod, map_prod]
  refine Finset.prod_congr rfl fun a _ ↦ ?_
  rw [map_prod, map_prod]
  refine Finset.prod_congr rfl fun b _ ↦ ?_
  have he : ∀ i : Fin T.card, (e i : ZMod m) = g (T.equivFin.symm i).1 := fun _ ↦ rfl
  rw [he a, he b]
  dsimp only [g]
  rcases hε with rfl | rfl
  · simp only [Int.cast_one, one_mul]
    rw [zmodCircle_add hm, zmodCircle_add hm, ← sub_mul, map_mul]
    simp_rw [zmodCircle_def, normSq_circleRoot, mul_one]
  · simp only [Int.cast_neg, Int.cast_one, neg_mul, one_mul]
    rw [zmodCircle_add hm, zmodCircle_add hm, zmodCircle_neg hm, zmodCircle_neg hm, ← sub_mul,
      map_mul, ← map_sub, Complex.normSq_conj]
    simp_rw [zmodCircle_def, normSq_circleRoot, mul_one]

/-- Dihedral $D_m$-invariance of $\rho(T)$ on $N$-element subsets of $\mathbb{Z}/m\mathbb{Z}$
(`lem:dihedral`). -/
theorem subsetRho_dihedral_smul {m N : ℕ} (hm : 1 ≤ m) (g : DihedralGroup m)
    (T : {T : Finset (ZMod m) // T.card = N}) :
    subsetRho (g • T).1 = subsetRho T.1 := by
  rw [coe_dihedral_smul_subset]
  cases g with
  | r i =>
    have hfun : (fun t : ZMod m ↦ DihedralGroup.r i • t) =
        fun t ↦ ((1 : ℤ) : ZMod m) * t + (-i) := by
      funext t
      rw [dihedral_r_smul_zmod]
      simp [sub_eq_add_neg]
    rw [hfun]
    exact subsetRho_affine_invariant hm T.1 (-i) (Or.inl rfl)
  | sr j =>
    have hfun : (fun t : ZMod m ↦ DihedralGroup.sr j • t) =
        fun t ↦ ((-1 : ℤ) : ZMod m) * t + j := by
      funext t
      rw [dihedral_sr_smul_zmod]
      simp [sub_eq_add_neg, add_comm]
    rw [hfun]
    exact subsetRho_affine_invariant hm T.1 j (Or.inr rfl)

/-! ### Minimal linear recursion order $K_{\min}(N, m)$ (`thm:minrec`) -/

/-- The shifted Verlinde sequence $k \mapsto V_{k + 1}(N, m)$ indexed by $k \in \mathbb{N}$. -/
noncomputable def verlindeShiftSeq (N m : ℕ) : ℕ → ℝ :=
  fun k ↦ verlindeSum (k + 1) N m

theorem verlindeShiftSeq_def (N m : ℕ) :
    verlindeShiftSeq N m = fun k ↦ verlindeSum (k + 1) N m := by
  rfl

/-- The minimal characteristic polynomial $\prod_{a \in \{r_x\}} (X - c_{N,m} / a)$ of order
$K_{\min}(N, m)$. -/
noncomputable def minimalVerlindePoly (N m : ℕ) : ℝ[X] :=
  ∏ a ∈ distinctRoots m N, (X - C (binetBase m N a))

theorem minimalVerlindePoly_def (N m : ℕ) :
    minimalVerlindePoly N m = ∏ a ∈ distinctRoots m N, (X - C (binetBase m N a)) := by
  rfl

/-- `minimalVerlindePoly N m` is monic. -/
theorem monic_minimalVerlindePoly (N m : ℕ) : (minimalVerlindePoly N m).Monic := by
  rw [minimalVerlindePoly_def]
  exact Polynomial.monic_prod_of_monic _ _ fun a _ ↦ Polynomial.monic_X_sub_C _

/-- The degree of `minimalVerlindePoly N m` is `kMin N m`. -/
theorem natDegree_minimalVerlindePoly (N m : ℕ) :
    (minimalVerlindePoly N m).natDegree = kMin N m := by
  rw [minimalVerlindePoly_def, Polynomial.natDegree_prod_of_monic _ _
    (fun a _ ↦ Polynomial.monic_X_sub_C _)]
  simp [kMin_def]

/-- The minimal-order constant-coefficient linear recurrence annihilating
$(V_n(N, m))_{n \ge 1}$. -/
noncomputable def minimalVerlindeRecurrence (N m : ℕ) : LinearRecurrence ℝ :=
  LinearRecurrence.ofMonic (minimalVerlindePoly N m)

theorem minimalVerlindeRecurrence_order (N m : ℕ) :
    (minimalVerlindeRecurrence N m).order = kMin N m := by
  rw [minimalVerlindeRecurrence, LinearRecurrence.ofMonic_order, natDegree_minimalVerlindePoly]

theorem minimalVerlindeRecurrence_charPoly (N m : ℕ) :
    (minimalVerlindeRecurrence N m).charPoly = minimalVerlindePoly N m := by
  rw [minimalVerlindeRecurrence, LinearRecurrence.charPoly_ofMonic (monic_minimalVerlindePoly N m)]

/-- The shifted sequence $(V_{k+1}(N, m))_{k \ge 0}$ satisfies `minimalVerlindeRecurrence N m`
(`thm:minrec`, upper bound). -/
theorem minimalVerlindeRecurrence_isSolution (N m : ℕ) :
    (minimalVerlindeRecurrence N m).IsSolution (verlindeShiftSeq N m) := by
  rw [LinearRecurrence.is_sol_iff_mem_solSpace]
  have heq : verlindeShiftSeq N m =
      ∑ a ∈ distinctRoots m N,
        (2 * (rootMult m N a : ℝ) * binetBase m N a) • (fun k : ℕ ↦ binetBase m N a ^ k) := by
    funext k
    rw [verlindeShiftSeq_def]
    dsimp only
    rw [verlindeSum_eq_binet (Nat.succ_pos k) N m]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [pow_succ']
    ring
  rw [heq]
  refine Submodule.sum_mem _ fun a ha ↦ Submodule.smul_mem _ _ ?_
  rw [← LinearRecurrence.is_sol_iff_mem_solSpace, LinearRecurrence.geom_sol_iff_root_charPoly,
    minimalVerlindeRecurrence_charPoly, minimalVerlindePoly_def, Polynomial.IsRoot,
    Polynomial.eval_prod]
  exact Finset.prod_eq_zero ha (by simp)

/-- Rationality of `minimalVerlindePoly N m`: for $1 \le N$ and $1 \le m$, its coefficients lie
in $\mathbb{Q}$. -/
theorem exists_ratPoly_minimalVerlindePoly {N m : ℕ} (hN : 1 ≤ N) (hm : 1 ≤ m) :
    ∃ Q : ℚ[X], Q.Monic ∧ Q.map (algebraMap ℚ ℝ) = minimalVerlindePoly N m := by
  have : NeZero m := ⟨by omega⟩
  have : IsCyclotomicExtension {m} ℚ (cyclotomicSubfield m) :=
    isCyclotomicExtension_cyclotomicSubfield hm
  set hirr := Polynomial.cyclotomic.irreducible_rat (n := m) (by omega)
  let S : Finset (cyclotomicSubfield m) := (alcove m N).image (alcoveRootCyclo m)
  let c : cyclotomicSubfield m := algebraMap ℚ (cyclotomicSubfield m) (verlindeScale N m : ℚ)
  let P : (cyclotomicSubfield m)[X] := ∏ a ∈ S, (X - C (c / a))
  have hinv : ∀ σ : cyclotomicSubfield m ≃ₐ[ℚ] cyclotomicSubfield m, P.map σ.toRingHom = P := by
    intro σ
    let t : (ZMod m)ˣ := IsCyclotomicExtension.autEquivPow (cyclotomicSubfield m) hirr σ
    have hσ_gal : ∀ x : alcove m N,
        σ (alcoveRootCyclo m x.1) = alcoveRootCyclo m (galoisActAlcove m N t x).1 :=
      fun x ↦ galois_alcoveRootCyclo hN hm σ x
    have hσS : ∀ a ∈ S, σ a ∈ S := by
      intro a ha
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
      rw [hσ_gal ⟨x, hx⟩]
      exact Finset.mem_image.mpr ⟨(galoisActAlcove m N t ⟨x, hx⟩).1,
        (galoisActAlcove m N t ⟨x, hx⟩).2, rfl⟩
    simp only [P, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    refine Finset.prod_bij (fun a _ ↦ σ a) hσS (fun _ _ _ _ h ↦ σ.injective h) (fun b hb ↦ ?_)
      (fun a _ ↦ ?_)
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hb
      let y := (galoisActAlcove m N t).symm ⟨x, hx⟩
      refine ⟨alcoveRootCyclo m y.1, Finset.mem_image.mpr ⟨y.1, y.2, rfl⟩, ?_⟩
      rw [hσ_gal y]
      simp [y]
    · congr 1
      change C (σ (c / a)) = C (c / σ a)
      rw [map_div₀, AlgEquiv.commutes]
  have hmapP : P.map (cyclotomicSubfield m).val.toRingHom =
      (minimalVerlindePoly N m).map Complex.ofRealHom := by
    rw [minimalVerlindePoly_def, Polynomial.map_prod, Polynomial.map_prod]
    refine Finset.prod_bij (fun a _ ↦ (a : ℂ).re)
      (fun a ha ↦ by
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
        simpa [distinctRoots_def] using Finset.mem_image.mpr ⟨x, hx, rfl⟩)
      (fun a₁ ha₁ a₂ ha₂ h ↦ by
        obtain ⟨x₁, _, rfl⟩ := Finset.mem_image.mp ha₁
        obtain ⟨x₂, _, rfl⟩ := Finset.mem_image.mp ha₂
        apply Subtype.ext
        simpa using congrArg Complex.ofReal h)
      (fun b hb ↦ by
        obtain ⟨x, hx, rfl⟩ := mem_distinctRoots_iff.mp hb
        exact ⟨alcoveRootCyclo m x, Finset.mem_image.mpr ⟨x, hx, rfl⟩, by simp⟩)
      (fun a ha ↦ by
        obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp ha
        simp [c, binetBase_def])
  have hq_exists : ∀ k : ℕ, ∃ q : ℚ, (q : ℝ) = (minimalVerlindePoly N m).coeff k := by
    intro k
    obtain ⟨q, hq⟩ := exists_rat_coeff_of_galois_invariant hm P hinv k
    refine ⟨q, Complex.ofReal_injective ?_⟩
    have h1 := congrArg (fun Q ↦ Q.coeff k) hmapP
    simp only [Polynomial.coeff_map, Complex.ofRealHom_eq_coe] at h1
    have hqval : (cyclotomicSubfield m).val.toRingHom (P.coeff k) = ((q : ℝ) : ℂ) := by
      rw [← hq]
      simp
    exact hqval.symm.trans h1
  choose f hf using hq_exists
  let Q : ℚ[X] := ∑ k ∈ Finset.range ((minimalVerlindePoly N m).natDegree + 1),
    Polynomial.monomial k (f k)
  have hmapQ : Q.map (algebraMap ℚ ℝ) = minimalVerlindePoly N m := by
    ext k
    rw [Polynomial.coeff_map, Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_monomial, Finsupp.single_apply, Finset.sum_ite_eq',
      Finset.mem_range]
    split_ifs with hk
    · exact hf k
    · rw [map_zero, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
  exact ⟨Q, Polynomial.monic_of_injective Rat.cast_injective
    (by rw [hmapQ]; exact monic_minimalVerlindePoly N m), hmapQ⟩

/-- The minimal linear recurrence has rational coefficients (`thm:minrec`, rationality). -/
theorem exists_rat_minimalVerlindeRecurrence {N m : ℕ} (hN : 1 ≤ N) (hm : 1 ≤ m) :
    ∃ E : LinearRecurrence ℚ,
      E.order = kMin N m ∧ E.map (algebraMap ℚ ℝ) = minimalVerlindeRecurrence N m := by
  obtain ⟨Q, hQmon, hQmap⟩ := exists_ratPoly_minimalVerlindePoly hN hm
  refine ⟨LinearRecurrence.ofMonic Q, ?_, ?_⟩
  · rw [LinearRecurrence.ofMonic_order,
      ← @Polynomial.natDegree_map_eq_of_injective _ _ _ _ (algebraMap ℚ ℝ) Rat.cast_injective Q,
      hQmap, natDegree_minimalVerlindePoly]
  · rw [← LinearRecurrence.ofMonic_charPoly ((LinearRecurrence.ofMonic Q).map (algebraMap ℚ ℝ)),
      LinearRecurrence.charPoly_map, LinearRecurrence.charPoly_ofMonic hQmon, hQmap]
    rfl

private lemma kMin_le_order_of_isSolution_field {K : Type*} [Field K] [Algebra ℝ K]
    {N m : ℕ} (hN : 1 ≤ N) (hm : 1 ≤ m) {E : LinearRecurrence K}
    (hE : E.IsSolution (fun k ↦ algebraMap ℝ K (verlindeShiftSeq N m k))) :
    kMin N m ≤ E.order := by
  classical
  let ι : ℝ →+* K := algebraMap ℝ K
  have hι_inj : Function.Injective ι := RingHom.injective ι
  have hchar_deg : E.charPoly.natDegree = E.order :=
    Polynomial.natDegree_eq_of_degree_eq_some E.charPoly_degree_eq_order
  have hrec : ∀ n : ℕ,
      ∑ j ∈ Finset.range (E.order + 1),
        E.charPoly.coeff j * ι (verlindeShiftSeq N m (n + j)) = 0 := by
    intro n
    rw [Finset.sum_range_succ, ← hchar_deg, E.charPoly_monic.coeff_natDegree, one_mul, hchar_deg]
    have hlt : ∑ j ∈ Finset.range E.order,
        E.charPoly.coeff j * ι (verlindeShiftSeq N m (n + j)) =
        -(∑ i : Fin E.order, E.coeffs i * ι (verlindeShiftSeq N m (n + i))) := by
      rw [← Fin.sum_univ_eq_sum_range (fun j ↦
          E.charPoly.coeff j * ι (verlindeShiftSeq N m (n + j))) E.order,
        ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [LinearRecurrence.charPoly_coeff_of_lt i.isLt]
      ring
    have hEn : ι (verlindeShiftSeq N m (n + E.order)) =
        ∑ i : Fin E.order, E.coeffs i * ι (verlindeShiftSeq N m (n + i)) := hE n
    rw [hlt, hEn, neg_add_cancel]
  let S := distinctRoots m N
  let k := kMin N m
  have hk : S.card = k := (kMin_def N m).symm
  let e : Fin k ≃ S := (finCongr hk.symm).trans S.equivFin.symm
  let y : Fin k → K := fun i ↦ ι (binetBase m N (e i).1)
  let c : Fin k → K := fun i ↦
    2 * (rootMult m N (e i).1 : K) * y i * E.charPoly.eval (y i)
  have hy_inj : Function.Injective y := by
    intro i j hij
    have hi_pos : 0 < (e i).1 := distinctRoots_pos m N (e i).1 (e i).2
    have hj_pos : 0 < (e j).1 := distinctRoots_pos m N (e j).1 (e j).2
    have hsc_pos : (0 : ℝ) < (verlindeScale N m : ℝ) :=
      Nat.cast_pos.mpr (verlindeScale_pos hN hm)
    have hbase : binetBase m N (e i).1 = binetBase m N (e j).1 := hι_inj hij
    have ha_eq : (e i).1 = (e j).1 := by
      rw [binetBase_def, binetBase_def, div_eq_div_iff (ne_of_gt hi_pos) (ne_of_gt hj_pos)]
        at hbase
      exact (mul_left_cancel₀ (ne_of_gt hsc_pos) hbase).symm
    exact e.injective (Subtype.ext ha_eq)
  have hc_sum_zero : ∀ n : ℕ, ∑ i : Fin k, c i * y i ^ n = 0 := by
    intro n
    have hstep :
        ∑ j ∈ Finset.range (E.order + 1),
            E.charPoly.coeff j * ι (verlindeShiftSeq N m (n + j)) =
          ∑ a ∈ S, (2 * (rootMult m N a : K) * ι (binetBase m N a) *
            E.charPoly.eval (ι (binetBase m N a))) * ι (binetBase m N a) ^ n := by
      have hexp : ∀ j : ℕ, E.charPoly.coeff j * ι (verlindeShiftSeq N m (n + j)) =
          ∑ a ∈ S, ((2 * (rootMult m N a : K) * ι (binetBase m N a)) *
            ι (binetBase m N a) ^ n) * (E.charPoly.coeff j * ι (binetBase m N a) ^ j) := by
        intro j
        rw [verlindeShiftSeq_def]
        dsimp only
        rw [verlindeSum_eq_binet (Nat.succ_pos (n + j)) N m]
        simp only [map_mul, map_ofNat, map_sum, map_natCast, map_pow, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [pow_succ, pow_add]
        ring
      simp_rw [hexp]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [← Finset.mul_sum, ← hchar_deg, ← Polynomial.eval_eq_sum_range]
      ring
    have hS0 : ∑ a ∈ S, (2 * (rootMult m N a : K) * ι (binetBase m N a) *
        E.charPoly.eval (ι (binetBase m N a))) * ι (binetBase m N a) ^ n = 0 := by
      rw [← hstep]
      exact hrec n
    rw [← Fintype.sum_equiv e.symm
      (fun a : S ↦ (2 * (rootMult m N a.1 : K) * ι (binetBase m N a.1) *
        E.charPoly.eval (ι (binetBase m N a.1))) * ι (binetBase m N a.1) ^ n)
      (fun i : Fin k ↦ c i * y i ^ n)
      (fun a ↦ by simp [c, y]),
      Finset.sum_coe_sort S (fun a ↦ (2 * (rootMult m N a : K) * ι (binetBase m N a) *
        E.charPoly.eval (ι (binetBase m N a))) * ι (binetBase m N a) ^ n)]
    exact hS0
  let M : Matrix (Fin k) (Fin k) K := Matrix.transpose (Matrix.vandermonde y)
  have hM_det : M.det ≠ 0 := by
    rw [Matrix.det_transpose]
    exact Matrix.det_vandermonde_ne_zero_iff.mpr hy_inj
  have hMc : Matrix.mulVec M c = 0 := by
    ext n
    simp only [M, Matrix.mulVec, Matrix.transpose_apply, Matrix.vandermonde_apply, dotProduct,
      Pi.zero_apply]
    simpa [mul_comm] using hc_sum_zero n.1
  have hc0 : c = 0 := calc
    c = Matrix.mulVec (1 : Matrix (Fin k) (Fin k) K) c := (Matrix.one_mulVec c).symm
    _ = Matrix.mulVec (M⁻¹ * M) c := by
      rw [Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.mpr hM_det)]
    _ = Matrix.mulVec M⁻¹ (Matrix.mulVec M c) := (Matrix.mulVec_mulVec c M⁻¹ M).symm
    _ = Matrix.mulVec M⁻¹ 0 := by rw [hMc]
    _ = 0 := Matrix.mulVec_zero M⁻¹
  have hroot : ∀ i : Fin k, y i ∈ E.charPoly.roots := by
    intro i
    have hci : c i = 0 := congrFun hc0 i
    have hmul0 : (2 * (rootMult m N (e i).1 : K) * y i) * E.charPoly.eval (y i) = 0 := hci
    have h2_ne : (2 : K) ≠ 0 := fun h ↦
      (by norm_num : (2 : ℝ) ≠ 0) (hι_inj ((map_ofNat ι 2).trans (h.trans (map_zero ι).symm)))
    have hm_ne : (rootMult m N (e i).1 : K) ≠ 0 := fun h ↦ by
      have hm_pos : (0 : ℝ) < (rootMult m N (e i).1 : ℝ) :=
        Nat.cast_pos.mpr (rootMult_pos_iff.mpr (e i).2)
      exact (ne_of_gt hm_pos) (hι_inj ((map_natCast ι _).trans (h.trans (map_zero ι).symm)))
    have hy_ne : y i ≠ 0 := by
      have hy_pos : 0 < binetBase m N (e i).1 := by
        rw [binetBase_def]
        exact div_pos (Nat.cast_pos.mpr (verlindeScale_pos hN hm))
          (distinctRoots_pos m N (e i).1 (e i).2)
      exact fun h ↦ absurd (h.trans (map_zero ι).symm) (hι_inj.ne (ne_of_gt hy_pos))
    have hcoeff_ne : 2 * (rootMult m N (e i).1 : K) * y i ≠ 0 :=
      mul_ne_zero (mul_ne_zero h2_ne hm_ne) hy_ne
    have heval0 : E.charPoly.eval (y i) = 0 := (mul_eq_zero.mp hmul0).resolve_left hcoeff_ne
    exact (Polynomial.mem_roots E.charPoly_monic.ne_zero).mpr heval0
  have hsub : Finset.univ.image y ⊆ E.charPoly.roots.toFinset := by
    intro r hr
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hr
    exact Multiset.mem_toFinset.mpr (hroot i)
  calc
    kMin N m = k := rfl
    _ = (Finset.univ.image y).card := by
      rw [Finset.card_image_of_injective _ hy_inj, Finset.card_fin]
    _ ≤ E.charPoly.roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ E.charPoly.roots.card := Multiset.toFinset_card_le _
    _ ≤ E.charPoly.natDegree := Polynomial.card_roots' _
    _ = E.order := hchar_deg

/-- Lower bound on any real linear recurrence annihilating $(V_n(N, m))_{n \ge 1}$ (`thm:minrec`):
every linear recurrence over $\mathbb{R}$ satisfied by `verlindeShiftSeq N m` has order at least
`kMin N m`. -/
theorem kMin_le_order_of_isSolution {N m : ℕ} (hN : 1 ≤ N) (hm : 1 ≤ m)
    {E : LinearRecurrence ℝ} (hE : E.IsSolution (verlindeShiftSeq N m)) :
    kMin N m ≤ E.order :=
  kMin_le_order_of_isSolution_field hN hm (by simpa using hE)

/-- Lower bound on any complex linear recurrence annihilating $(V_n(N, m))_{n \ge 1}$
(`thm:minrec`): every linear recurrence over $\mathbb{C}$ satisfied by
`fun k ↦ (verlindeShiftSeq N m k : ℂ)` has order at least `kMin N m`. -/
theorem kMin_le_order_of_isSolution_complex {N m : ℕ} (hN : 1 ≤ N) (hm : 1 ≤ m)
    {E : LinearRecurrence ℂ} (hE : E.IsSolution (fun k ↦ (verlindeShiftSeq N m k : ℂ))) :
    kMin N m ≤ E.order :=
  kMin_le_order_of_isSolution_field (K := ℂ) hN hm (by simpa using hE)

/-- Exact minimal recursion order (`thm:minrec`): $K_{\min}(N, m)$ is the least order of a
constant-coefficient linear recurrence over $\mathbb{R}$ satisfied by
`verlindeShiftSeq N m`. -/
theorem isLeast_verlindeShiftSeq_recurrence_order {N m : ℕ} (hN : 1 ≤ N) (hm : 1 ≤ m) :
    IsLeast
      {d : ℕ | ∃ E : LinearRecurrence ℝ, E.order = d ∧ E.IsSolution (verlindeShiftSeq N m)}
      (kMin N m) :=
  ⟨⟨minimalVerlindeRecurrence N m, minimalVerlindeRecurrence_order N m,
    minimalVerlindeRecurrence_isSolution N m⟩,
   fun _ ⟨_, hd, hE⟩ ↦ hd ▸ kMin_le_order_of_isSolution hN hm hE⟩

/-- Exact minimal recursion order over $\mathbb{C}$ (`thm:minrec`): $K_{\min}(N, m)$ is the least
order of a constant-coefficient linear recurrence over $\mathbb{C}$ satisfied by
`fun k ↦ (verlindeShiftSeq N m k : ℂ)`. -/
theorem isLeast_verlindeShiftSeq_complex_recurrence_order {N m : ℕ} (hN : 1 ≤ N) (hm : 1 ≤ m) :
    IsLeast
      {d : ℕ | ∃ E : LinearRecurrence ℂ,
        E.order = d ∧ E.IsSolution (fun k ↦ (verlindeShiftSeq N m k : ℂ))}
      (kMin N m) := by
  let Q : ℂ[X] := (minimalVerlindePoly N m).map Complex.ofRealHom
  have hQmon : Q.Monic := (monic_minimalVerlindePoly N m).map Complex.ofRealHom
  refine ⟨⟨LinearRecurrence.ofMonic Q, ?_, ?_⟩,
    fun _ ⟨_, hd, hE⟩ ↦ hd ▸ kMin_le_order_of_isSolution_complex hN hm hE⟩
  · rw [LinearRecurrence.ofMonic_order,
      Polynomial.natDegree_map_eq_of_injective Complex.ofReal_injective,
      natDegree_minimalVerlindePoly]
  · rw [LinearRecurrence.is_sol_iff_mem_solSpace]
    have heq : (fun k ↦ (verlindeShiftSeq N m k : ℂ)) =
        ∑ a ∈ distinctRoots m N,
          (2 * (rootMult m N a : ℂ) * (binetBase m N a : ℂ)) •
            (fun k : ℕ ↦ (binetBase m N a : ℂ) ^ k) := by
      funext k
      rw [verlindeShiftSeq_def]
      dsimp only
      rw [verlindeSum_eq_binet (Nat.succ_pos k) N m]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul,
        Complex.ofReal_ofNat, Complex.ofReal_sum, Complex.ofReal_natCast, Complex.ofReal_pow,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [pow_succ']
      ring
    rw [heq]
    refine Submodule.sum_mem _ fun a ha ↦ Submodule.smul_mem _ _ ?_
    rw [← LinearRecurrence.is_sol_iff_mem_solSpace, LinearRecurrence.geom_sol_iff_root_charPoly,
      LinearRecurrence.charPoly_ofMonic hQmon, Polynomial.IsRoot]
    simp only [Q, minimalVerlindePoly_def, Polynomial.map_prod, Polynomial.map_sub,
      Polynomial.map_X, Polynomial.map_C, Complex.ofRealHom_eq_coe, Polynomial.eval_prod]
    exact Finset.prod_eq_zero ha (by simp)

end Papers.arxiv_2609_36088
