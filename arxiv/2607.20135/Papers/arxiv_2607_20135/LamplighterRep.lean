module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alon Dogon and Thomas Vidick,
   "Polynomial Hilbert-Schmidt stability of the lamplighter group",
   arXiv:2607.20135 (v1), https://arxiv.org/abs/2607.20135.
   Original paper copyright (c) 2026 Alon Dogon and Thomas Vidick, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in
   Lean 4; no endorsement by the original authors is implied.
   See README.md. -/

public import PaperLib.Combinatorics.CoarseWiring.DiestelLeader
public import PaperLib.GroupTheory.Presentation.FinitelyPresented.Basic
public import Mathlib.GroupTheory.PresentedGroup
public import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.Basic
public import Papers.arxiv_2607_20135.HilbertSchmidt
public import Papers.arxiv_2607_20135.PeriodicTowers

/-!
# Lamplighter Presentation, PVM Trace Measures, and Model Representations

Infinite presentation, universal lifting property, and non-finite-presentability of the
lamplighter group $\Gamma = \mathbb{Z}/2 \wr \mathbb{Z}$ (`SimpleGraph.LamplighterGroup`),
normalized trace probability measures and $(M, \eta)$-equivariance of projection-valued measures
on the Cantor full shift $X = \{0, 1\}^{\mathbb{Z}}$ (`ℤ → Bool`), and the finite-dimensional
unitary model representations $\pi_{y, \lambda} : \Gamma \to U(d)$, following Alon Dogon and
Thomas Vidick, *Polynomial Hilbert-Schmidt stability of the lamplighter group*,
`arXiv:2607.20135v1`, proved under standard Lean axioms.

## Main declarations

- `lampGenA`, `lampGenT`, `lampStdGen`, `closure_lampStdGen`, `lampHom_ext`: standard 2-element
  generating set $\{a, t\}$ of `SimpleGraph.LamplighterGroup`, involution and shifted-commutation
  identities, generation of the full group, and homomorphism extensionality.
- `lampLift`, `lampLiftOfNat`, `lampRelSet`, `lampPresentedMulEquiv`,
  `not_isFinitelyPresented_lamplighterGroup`: universal homomorphism constructor from any
  involution $A$ commuting with its $T$-conjugates, explicit isomorphism with the infinitely
  presented group $\langle a, t \mid a^2, [a, t^n a t^{-n}] \;(n \in \mathbb{N})\rangle$, and
  proof that `SimpleGraph.LamplighterGroup` is not finitely presented.
- `pvmLin`, `pvmTraceMeasure`, `pvmTraceMeasure_real_apply`, `IsApproxEquivariantPVM`,
  `IsApproxEquivariantPVM.isApproxInvariantMeasure`: normalized trace measure
  $\mu(B) = \mathrm{Re}\,\mathrm{tr}(E_B)$ of a finite-dimensional projection-valued measure and
  reduction from $(M, \eta)$-equivariant PVMs to $(M, \eta)$-invariant probability measures.
- `cyclicShiftMatrix`, `cyclicShiftUnitary`, `lampSignDiag`, `lampSignUnitary`, `lampModelRep`:
  twisted cyclic shift matrices $C_{d, \lambda}$, diagonal sign involutions, and the model
  unitary representations $\pi_{y, \lambda} : \Gamma \to U(d)$.

## Source correspondence

- `main_v1.tex` (`arXiv:2607.20135v1`):
  - Section 1 (line 54), Section 2.2 (`\label{sec:rep-theory}`, lines 358–363), and Section 7
    (lines 1682, 1736–1737): `lampGenA`, `lampGenT`, `lampStdGen`, `closure_lampStdGen`,
    `lampLift`, `lampLiftOfNat`, `lampRelSet`, `lampPresentedMulEquiv`,
    `not_isFinitelyPresented_lamplighterGroup`.
  - Section 2.1, Definition 2.2 (`\label{def:approx_equiv_PVM}`, lines 313–318) and Lemma 2.3
    (`\label{lem:PVM-to-meas}`, lines 322–333): `pvmTraceMeasure`, `pvmTraceMeasure_real_apply`,
    `IsApproxEquivariantPVM`, `IsApproxEquivariantPVM.isApproxInvariantMeasure`.
  - Section 2.2, Definition 2.5 (`\label{def:rep-of-lamp}`, lines 364–377): `cyclicShiftMatrix`,
    `cyclicShiftMatrix_mem_unitary`, `cyclicShiftMatrix_pow_self`, `lampSignDiag`, `lampModelRep`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2607_20135

open Function MeasureTheory Set
open scoped ENNReal InnerProductSpace ComplexConjugate

/-! ### 1. Lamplighter generators, universal property, and infinite presentation -/

section LamplighterGroup

/-- The lamp-flip generator $a = (\delta_0, 0)$ of `SimpleGraph.LamplighterGroup`. -/
noncomputable def lampGenA : SimpleGraph.LamplighterGroup := SimpleGraph.lamplighterSwitch
/-- Definitional unfolding of `lampGenA`. -/
lemma lampGenA_def : lampGenA = SimpleGraph.lamplighterSwitch := by rfl

/-- The step generator $t = (0, 1)$ of `SimpleGraph.LamplighterGroup`. -/
def lampGenT : SimpleGraph.LamplighterGroup := SimpleGraph.lamplighterStepPos
/-- Definitional unfolding of `lampGenT`. -/
lemma lampGenT_def : lampGenT = SimpleGraph.lamplighterStepPos := by rfl

/-- The standard 2-element generating finset $S = \{a, t\}$ of `SimpleGraph.LamplighterGroup`. -/
noncomputable def lampStdGen : Finset SimpleGraph.LamplighterGroup := by
  classical exact {lampGenA, lampGenT}

/-- Membership in `lampStdGen` characterizes the two generators `lampGenA` and `lampGenT`. -/
@[simp, grind =] theorem mem_lampStdGen_iff {g : SimpleGraph.LamplighterGroup} :
    g ∈ lampStdGen ↔ g = lampGenA ∨ g = lampGenT := by classical simp [lampStdGen]

/-- Coercion of `lampStdGen` to `Set` is `{lampGenA, lampGenT}`. -/
@[simp] theorem coe_lampStdGen :
    (lampStdGen : Set SimpleGraph.LamplighterGroup) = {lampGenA, lampGenT} := by ext g; simp

/-- `lampGenA` belongs to `lampStdGen`. -/
theorem lampGenA_mem_lampStdGen : lampGenA ∈ lampStdGen := by simp
/-- `lampGenT` belongs to `lampStdGen`. -/
theorem lampGenT_mem_lampStdGen : lampGenT ∈ lampStdGen := by simp

/-- Base component of `lampGenA`. -/
@[simp] theorem lampGenA_left : lampGenA.left =
    RestrictedBase.single (1 : Multiplicative ℤ) (Multiplicative.ofAdd (1 : ZMod 2)) :=
  SimpleGraph.lamplighterSwitch_left

/-- Top-group component of `lampGenA`. -/
@[simp] theorem lampGenA_right : lampGenA.right = 1 := SimpleGraph.lamplighterSwitch_right
/-- Base component of `lampGenT`. -/
@[simp] theorem lampGenT_left : lampGenT.left = 1 := SimpleGraph.lamplighterStepPos_left
/-- Top-group component of `lampGenT`. -/
@[simp] theorem lampGenT_right : lampGenT.right = Multiplicative.ofAdd (1 : ℤ) :=
  SimpleGraph.lamplighterStepPos_right

private lemma lampGenA_eq_single : lampGenA =
    RestrictedWreathProduct.single (1 : Multiplicative ℤ) (Multiplicative.ofAdd (1 : ZMod 2)) :=
  SemidirectProduct.ext (by simp) (by simp)

private lemma lampGenT_eq_inr :
    lampGenT = SemidirectProduct.inr (Multiplicative.ofAdd (1 : ℤ)) :=
  SemidirectProduct.ext (by simp) (by simp)

private lemma lamplighterStepNeg_eq_inr :
    SimpleGraph.lamplighterStepNeg = SemidirectProduct.inr (Multiplicative.ofAdd (-1 : ℤ)) :=
  SemidirectProduct.ext (by simp) (by simp)

/-- `lampGenA` equals its own inverse. -/
@[simp] theorem lampGenA_inv : lampGenA⁻¹ = lampGenA := SimpleGraph.lamplighterSwitch_inv

/-- `lampGenA * lampGenA = 1`. -/
@[simp] theorem lampGenA_mul_self : lampGenA * lampGenA = 1 := by
  nth_rw 1 [← lampGenA_inv]; exact inv_mul_cancel lampGenA

/-- The lamp generator `lampGenA` is an involution ($a^2 = 1$). -/
@[simp] theorem lampGenA_sq : lampGenA ^ 2 = 1 := by rw [sq, lampGenA_mul_self]

/-- The inverse of `lampGenT` is `SimpleGraph.lamplighterStepNeg`. -/
theorem lampGenT_inv : lampGenT⁻¹ = SimpleGraph.lamplighterStepNeg :=
  SimpleGraph.lamplighterStepPos_inv

/-- `lampGenA` is nontrivial. -/
theorem lampGenA_ne_one : lampGenA ≠ 1 := by
  rw [lampGenA_eq_single, ne_eq, RestrictedWreathProduct.single_eq_one_iff]; decide

/-- `lampGenT` is nontrivial. -/
theorem lampGenT_ne_one : lampGenT ≠ 1 := fun h ↦ by
  simpa using congr_arg (Multiplicative.toAdd ∘ SemidirectProduct.right) h

/-- The two generators `lampGenA` and `lampGenT` are distinct. -/
theorem lampGenA_ne_lampGenT : lampGenA ≠ lampGenT := fun h ↦ by
  simpa using congr_arg (Multiplicative.toAdd ∘ SemidirectProduct.right) h

/-- The generating finset `lampStdGen` has cardinality $2$. -/
@[simp] theorem card_lampStdGen : lampStdGen.card = 2 := by
  classical exact Finset.card_pair lampGenA_ne_lampGenT

/-- Integer powers of `lampGenT` embed `Multiplicative.ofAdd n` into the top group. -/
theorem lampGenT_zpow (n : ℤ) :
    lampGenT ^ n = SemidirectProduct.inr (Multiplicative.ofAdd n) := by
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih => rw [zpow_add, zpow_one, ih, lampGenT_eq_inr, ← map_mul, ← ofAdd_add]
  | pred k ih =>
    rw [sub_eq_add_neg, zpow_add, zpow_neg_one, ih, lampGenT_inv, lamplighterStepNeg_eq_inr,
      ← map_mul, ← ofAdd_add]

/-- Conjugating `lampGenA` by `lampGenT ^ n` flips the lamp at coordinate $n \in \mathbb{Z}$. -/
theorem lampGenT_zpow_conj_lampGenA (n : ℤ) :
    lampGenT ^ n * lampGenA * (lampGenT ^ n)⁻¹ =
      RestrictedWreathProduct.single (Multiplicative.ofAdd n)
        (Multiplicative.ofAdd (1 : ZMod 2)) := by
  rw [lampGenT_zpow, lampGenA_eq_single, RestrictedWreathProduct.inr_conj_single, smul_eq_mul,
    mul_one]

/-- `lampGenA` commutes with every conjugate `lampGenT ^ n * lampGenA * lampGenT ^ (-n)`. -/
theorem commute_lampGenA_conj_zpow (n : ℤ) :
    Commute lampGenA (lampGenT ^ n * lampGenA * lampGenT ^ (-n)) := by
  rw [zpow_neg, lampGenT_zpow_conj_lampGenA, lampGenA_eq_single]
  rcases eq_or_ne n 0 with rfl | hn
  · exact Commute.refl _
  · exact RestrictedWreathProduct.commute_single_of_ne
      (fun heq ↦ hn (Multiplicative.ofAdd.injective heq.symm)) _ _

/-- `lampGenA` commutes with `lampGenT ^ (-n) * lampGenA * lampGenT ^ n` for all
$n \in \mathbb{Z}$. -/
theorem commute_lampGenA_inv_conj_zpow (n : ℤ) :
    Commute lampGenA (lampGenT ^ (-n) * lampGenA * lampGenT ^ n) := by
  simpa using commute_lampGenA_conj_zpow (-n)

/-- Any two shifted conjugates of `lampGenA` commute in `SimpleGraph.LamplighterGroup`. -/
theorem commute_conj_zpow_lampGenA (m n : ℤ) :
    Commute (lampGenT ^ m * lampGenA * lampGenT ^ (-m))
      (lampGenT ^ n * lampGenA * lampGenT ^ (-n)) := by
  rw [zpow_neg lampGenT m, zpow_neg lampGenT n, lampGenT_zpow_conj_lampGenA,
    lampGenT_zpow_conj_lampGenA]
  rcases eq_or_ne m n with rfl | hmn
  · exact Commute.refl _
  · exact RestrictedWreathProduct.commute_single_of_ne
      (fun h ↦ hmn (Multiplicative.ofAdd.injective h)) _ _

private lemma mult_zmod2_cases (a : Multiplicative (ZMod 2)) :
    a = 1 ∨ a = Multiplicative.ofAdd (1 : ZMod 2) := by
  have hx : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  rcases hx (Multiplicative.toAdd a) with h0 | h1
  · left; exact Multiplicative.toAdd.injective (by simpa using h0)
  · right; exact Multiplicative.toAdd.injective (by simpa using h1)

/-- The two-element set `lampStdGen` generates `SimpleGraph.LamplighterGroup`. -/
theorem closure_lampStdGen :
    Subgroup.closure (lampStdGen : Set SimpleGraph.LamplighterGroup) = ⊤ := by
  let K := Subgroup.closure (lampStdGen : Set SimpleGraph.LamplighterGroup)
  have hA : lampGenA ∈ K := Subgroup.subset_closure (by simp)
  have hT : lampGenT ∈ K := Subgroup.subset_closure (by simp)
  have hinr : ∀ z : Multiplicative ℤ, SemidirectProduct.inr z ∈ K := fun z ↦ by
    rw [show SemidirectProduct.inr z = lampGenT ^ Multiplicative.toAdd z by
      rw [lampGenT_zpow, ofAdd_toAdd]]
    exact K.zpow_mem hT _
  have hsingle : ∀ (z : Multiplicative ℤ) (a : Multiplicative (ZMod 2)),
      RestrictedWreathProduct.single z a ∈ K := fun z a ↦ by
    rcases mult_zmod2_cases a with rfl | rfl
    · simp [K.one_mem]
    · rw [show RestrictedWreathProduct.single z (Multiplicative.ofAdd (1 : ZMod 2)) =
        lampGenT ^ Multiplicative.toAdd z * lampGenA * (lampGenT ^ Multiplicative.toAdd z)⁻¹ by
        rw [lampGenT_zpow_conj_lampGenA, ofAdd_toAdd]]
      exact K.mul_mem (K.mul_mem (K.zpow_mem hT _) hA) (K.inv_mem (K.zpow_mem hT _))
  rw [Subgroup.eq_top_iff']; intro g
  rw [← SemidirectProduct.inl_left_mul_inr_right g]
  refine K.mul_mem ?_ (hinr g.right)
  have hprod := congr_arg
    (SemidirectProduct.inl :
      RestrictedBase (Multiplicative (ZMod 2)) (Multiplicative ℤ) →*
        SimpleGraph.LamplighterGroup)
    (RestrictedBase.noncommProd_support_single g.left)
  rw [Finset.map_noncommProd] at hprod; rw [← hprod]
  refine K.noncommProd_mem _ fun i _ ↦ ?_
  rw [← MonoidHom.comp_apply, ← RestrictedWreathProduct.single_def]; exact hsingle i _

/-- Two homomorphisms out of `SimpleGraph.LamplighterGroup` are equal as soon as they agree on
`lampGenA` and `lampGenT`. -/
theorem lampHom_ext {G : Type*} [Group G] {φ ψ : SimpleGraph.LamplighterGroup →* G}
    (ha : φ lampGenA = ψ lampGenA) (ht : φ lampGenT = ψ lampGenT) : φ = ψ := by
  have htop : (⊤ : Subgroup SimpleGraph.LamplighterGroup) ≤ φ.eqLocus ψ := by
    rw [← closure_lampStdGen, Subgroup.closure_le]
    intro g hg; rcases mem_lampStdGen_iff.mp hg with rfl | rfl <;> assumption
  ext g; exact htop (Subgroup.mem_top g)

private def zmod2InvolutionHom {G : Type*} [Group G] (X : G) (hX : X ^ 2 = 1) :
    Multiplicative (ZMod 2) →* G where
  toFun a := if Multiplicative.toAdd a = 0 then 1 else X
  map_one' := rfl
  map_mul' a b := by
    have hmul : X * X = 1 := by rwa [← sq]
    rw [toAdd_mul]
    rcases mult_zmod2_cases a with rfl | rfl <;> rcases mult_zmod2_cases b with rfl | rfl <;>
      [simp; simp; simp; skip]
    have h11 : (1 + 1 : ZMod 2) = 0 := by decide
    change (if (1 + 1 : ZMod 2) = 0 then (1 : G) else X) = X * X
    simp [h11, hmul]

@[simp] private lemma zmod2InvolutionHom_apply {G : Type*} [Group G] (X : G) (hX : X ^ 2 = 1)
    (a : Multiplicative (ZMod 2)) :
    zmod2InvolutionHom X hX a = if Multiplicative.toAdd a = 0 then 1 else X := rfl

private def multIntZpowHom {G : Type*} [Group G] (T : G) : Multiplicative ℤ →* G where
  toFun z := T ^ Multiplicative.toAdd z
  map_one' := zpow_zero T
  map_mul' x y := by rw [toAdd_mul, zpow_add]

@[simp] private lemma multIntZpowHom_apply {G : Type*} [Group G] (T : G) (z : Multiplicative ℤ) :
    multIntZpowHom T z = T ^ Multiplicative.toAdd z := rfl

private lemma conj_zpow_sq_eq_one {G : Type*} [Group G] {A : G} (hA : A ^ 2 = 1) (T : G)
    (n : ℤ) : (T ^ n * A * (T ^ n)⁻¹) ^ 2 = 1 := by
  have hAA : A * A = 1 := by rwa [← sq]
  calc (T ^ n * A * (T ^ n)⁻¹) ^ 2 = T ^ n * (A * A) * (T ^ n)⁻¹ := by rw [sq]; group
    _ = 1 := by rw [hAA, mul_one, mul_inv_cancel]

private lemma commute_conj_zpow_of_commute {G : Type*} [Group G] {A T : G}
    (hcomm : ∀ n : ℤ, Commute A (T ^ n * A * T ^ (-n))) (m n : ℤ) :
    Commute (T ^ m * A * (T ^ m)⁻¹) (T ^ n * A * (T ^ n)⁻¹) := by
  have hc := (hcomm (n - m)).map (MulAut.conj (T ^ m)).toMonoidHom
  have h1 : (MulAut.conj (T ^ m)).toMonoidHom A = T ^ m * A * (T ^ m)⁻¹ := rfl
  have h2 : (MulAut.conj (T ^ m)).toMonoidHom (T ^ (n - m) * A * T ^ (-(n - m))) =
      T ^ n * A * (T ^ n)⁻¹ := by
    change T ^ m * (T ^ (n - m) * A * T ^ (-(n - m))) * (T ^ m)⁻¹ = T ^ n * A * (T ^ n)⁻¹
    have hm1 : T ^ m * T ^ (n - m) = T ^ n := by rw [← zpow_add, add_sub_cancel]
    have hm2 : T ^ (-(n - m)) * (T ^ m)⁻¹ = (T ^ n)⁻¹ := by
      rw [← zpow_neg T m, ← zpow_add, ← zpow_neg T n]; congr 1; omega
    calc T ^ m * (T ^ (n - m) * A * T ^ (-(n - m))) * (T ^ m)⁻¹
        = (T ^ m * T ^ (n - m)) * A * (T ^ (-(n - m)) * (T ^ m)⁻¹) := by group
      _ = T ^ n * A * (T ^ n)⁻¹ := by rw [hm1, hm2]
  rwa [h1, h2] at hc

/-- Universal property of `SimpleGraph.LamplighterGroup`: given any group $G$ and elements
$A, T \in G$ such that $A^2 = 1$ and $A$ commutes with $T^n A T^{-n}$ for all $n \in \mathbb{Z}$,
there is a unique homomorphism sending `lampGenA` to $A$ and `lampGenT` to $T$. -/
noncomputable def lampLift {G : Type*} [Group G] (A T : G) (hA : A ^ 2 = 1)
    (hcomm : ∀ n : ℤ, Commute A (T ^ n * A * T ^ (-n))) :
    SimpleGraph.LamplighterGroup →* G :=
  (RestrictedWreathProduct.homEquiv G).symm
    ⟨(fun i ↦ zmod2InvolutionHom
        (T ^ Multiplicative.toAdd i * A * (T ^ Multiplicative.toAdd i)⁻¹)
        (conj_zpow_sq_eq_one hA T (Multiplicative.toAdd i)),
      multIntZpowHom T),
      ⟨fun _ _ _ a b ↦ by
        simp only [zmod2InvolutionHom_apply]; split_ifs
        · exact Commute.one_left _
        · exact Commute.one_left _
        · exact Commute.one_right _
        · exact commute_conj_zpow_of_commute hcomm _ _,
       fun γ i a ↦ by
        simp only [zmod2InvolutionHom_apply, multIntZpowHom_apply]; split_ifs
        · group
        · rw [smul_eq_mul, toAdd_mul, zpow_add, mul_inv_rev]; group⟩⟩

/-- `lampLift` maps each coordinate lamp flip at $n \in \mathbb{Z}$ to $T^n A (T^n)^{-1}$. -/
@[simp] theorem lampLift_single {G : Type*} [Group G] (A T : G) (hA : A ^ 2 = 1)
    (hcomm : ∀ n : ℤ, Commute A (T ^ n * A * T ^ (-n))) (n : ℤ) :
    lampLift A T hA hcomm (RestrictedWreathProduct.single (Multiplicative.ofAdd n)
      (Multiplicative.ofAdd (1 : ZMod 2))) = T ^ n * A * (T ^ n)⁻¹ := by
  rw [lampLift, RestrictedWreathProduct.homEquiv_symm_single]
  have h1 : (1 : ZMod 2) ≠ 0 := by decide
  simp [h1]

/-- `lampLift` maps `SemidirectProduct.inr (Multiplicative.ofAdd n)` to $T^n$. -/
@[simp] theorem lampLift_inr {G : Type*} [Group G] (A T : G) (hA : A ^ 2 = 1)
    (hcomm : ∀ n : ℤ, Commute A (T ^ n * A * T ^ (-n))) (n : ℤ) :
    lampLift A T hA hcomm (SemidirectProduct.inr (Multiplicative.ofAdd n)) = T ^ n := by
  rw [lampLift, RestrictedWreathProduct.homEquiv_symm_inr]; rfl

/-- `lampLift` maps `lampGenA` to $A$. -/
@[simp] theorem lampLift_lampGenA {G : Type*} [Group G] (A T : G) (hA : A ^ 2 = 1)
    (hcomm : ∀ n : ℤ, Commute A (T ^ n * A * T ^ (-n))) :
    lampLift A T hA hcomm lampGenA = A := by
  simpa [lampGenA_eq_single] using lampLift_single A T hA hcomm 0

/-- `lampLift` maps `lampGenT` to $T$. -/
@[simp] theorem lampLift_lampGenT {G : Type*} [Group G] (A T : G) (hA : A ^ 2 = 1)
    (hcomm : ∀ n : ℤ, Commute A (T ^ n * A * T ^ (-n))) :
    lampLift A T hA hcomm lampGenT = T := by
  simp [lampGenT_eq_inr]

/-- Commutation of $A$ with $T^n A (T^n)^{-1}$ for all $n \in \mathbb{N}$ implies commutation
with $T^n A T^{-n}$ for all $n \in \mathbb{Z}$. -/
theorem commute_zpow_of_commute_pow {G : Type*} [Group G] {A T : G}
    (hcomm : ∀ n : ℕ, Commute A (T ^ n * A * (T ^ n)⁻¹)) (n : ℤ) :
    Commute A (T ^ n * A * T ^ (-n)) := by
  rcases Int.eq_nat_or_neg n with ⟨k, rfl | rfl⟩
  · simpa [zpow_natCast, zpow_neg] using hcomm k
  · simp only [neg_neg, zpow_neg, zpow_natCast]; rw [commute_iff_eq]
    have h := (hcomm k).eq
    calc A * ((T ^ k)⁻¹ * A * T ^ k)
        = (T ^ k)⁻¹ * ((T ^ k * A * (T ^ k)⁻¹) * A) * T ^ k := by group
      _ = (T ^ k)⁻¹ * (A * (T ^ k * A * (T ^ k)⁻¹)) * T ^ k := by rw [← h]
      _ = ((T ^ k)⁻¹ * A * T ^ k) * A := by group

/-- Natural-number-indexed universal property of `SimpleGraph.LamplighterGroup` from
$A^2 = 1$ and $\forall n \in \mathbb{N},\; \mathrm{Commute}\; A\; (T^n A (T^n)^{-1})$. -/
noncomputable def lampLiftOfNat {G : Type*} [Group G] (A T : G) (hA : A ^ 2 = 1)
    (hcomm : ∀ n : ℕ, Commute A (T ^ n * A * (T ^ n)⁻¹)) :
    SimpleGraph.LamplighterGroup →* G :=
  lampLift A T hA (commute_zpow_of_commute_pow hcomm)

/-- Definitional unfolding of `lampLiftOfNat` in terms of `lampLift`. -/
lemma lampLiftOfNat_def {G : Type*} [Group G] (A T : G) (hA : A ^ 2 = 1)
    (hcomm : ∀ n : ℕ, Commute A (T ^ n * A * (T ^ n)⁻¹)) :
    lampLiftOfNat A T hA hcomm = lampLift A T hA (commute_zpow_of_commute_pow hcomm) := by rfl

/-- `lampLiftOfNat` maps `lampGenA` to $A$. -/
@[simp] theorem lampLiftOfNat_lampGenA {G : Type*} [Group G] (A T : G) (hA : A ^ 2 = 1)
    (hcomm : ∀ n : ℕ, Commute A (T ^ n * A * (T ^ n)⁻¹)) :
    lampLiftOfNat A T hA hcomm lampGenA = A := lampLift_lampGenA A T hA _

/-- `lampLiftOfNat` maps `lampGenT` to $T$. -/
@[simp] theorem lampLiftOfNat_lampGenT {G : Type*} [Group G] (A T : G) (hA : A ^ 2 = 1)
    (hcomm : ∀ n : ℕ, Commute A (T ^ n * A * (T ^ n)⁻¹)) :
    lampLiftOfNat A T hA hcomm lampGenT = T := lampLift_lampGenT A T hA _

/-- `lampLiftOfNat` maps each coordinate lamp flip at $n \in \mathbb{Z}$ to $T^n A (T^n)^{-1}$. -/
@[simp] theorem lampLiftOfNat_single {G : Type*} [Group G] (A T : G) (hA : A ^ 2 = 1)
    (hcomm : ∀ n : ℕ, Commute A (T ^ n * A * (T ^ n)⁻¹)) (n : ℤ) :
    lampLiftOfNat A T hA hcomm (RestrictedWreathProduct.single (Multiplicative.ofAdd n)
      (Multiplicative.ofAdd (1 : ZMod 2))) = T ^ n * A * (T ^ n)⁻¹ :=
  lampLift_single A T hA _ n

/-- The $n$-th shifted commutator relator $[a, t^n a t^{-n}]$ in `FreeGroup Bool`, with `false`
representing $a$ and `true` representing $t$. -/
def lampRelComm (n : ℕ) : FreeGroup Bool :=
  let a := FreeGroup.of false; let t := FreeGroup.of true
  a * (t ^ n * a * (t ^ n)⁻¹) * a⁻¹ * (t ^ n * a * (t ^ n)⁻¹)⁻¹

/-- Definitional unfolding of `lampRelComm`. -/
lemma lampRelComm_def (n : ℕ) : lampRelComm n =
    FreeGroup.of false * (FreeGroup.of true ^ n * FreeGroup.of false * (FreeGroup.of true ^ n)⁻¹) *
      (FreeGroup.of false)⁻¹ *
      (FreeGroup.of true ^ n * FreeGroup.of false * (FreeGroup.of true ^ n)⁻¹)⁻¹ := by rfl

/-- The infinite relator set $\{a^2\} \cup \{[a, t^n a t^{-n}] \mid n \in \mathbb{N}\}$ defining
the standard presentation of the lamplighter group on `Bool` (`false` $= a$, `true` $= t$). -/
def lampRelSet : Set (FreeGroup Bool) :=
  insert (FreeGroup.of false ^ 2) (Set.range lampRelComm)

/-- Definitional unfolding of `lampRelSet`. -/
lemma lampRelSet_def : lampRelSet = insert (FreeGroup.of false ^ 2) (Set.range lampRelComm) := by
  rfl

/-- Membership characterization for `lampRelSet`. -/
@[simp, grind =] theorem mem_lampRelSet_iff {w : FreeGroup Bool} :
    w ∈ lampRelSet ↔ w = FreeGroup.of false ^ 2 ∨ ∃ n : ℕ, w = lampRelComm n := by
  simp [lampRelSet, eq_comm]

private lemma mul_conj_comm_eq_one_iff {G : Type*} [Group G] (x y : G) :
    x * y * x⁻¹ * y⁻¹ = 1 ↔ Commute x y := by
  rw [commute_iff_eq]
  exact ⟨fun h ↦ by calc x * y = (x * y * x⁻¹ * y⁻¹) * (y * x) := by group
    _ = y * x := by rw [h, one_mul], fun h ↦ by rw [h]; group⟩

private noncomputable def lampPresentedToGroup :
    PresentedGroup lampRelSet →* SimpleGraph.LamplighterGroup :=
  PresentedGroup.toGroup (f := fun b : Bool ↦ cond b lampGenT lampGenA) (by
    intro r hr; rcases mem_lampRelSet_iff.mp hr with rfl | ⟨n, rfl⟩
    · simp
    · simp only [lampRelComm_def, map_mul, map_inv, map_pow, FreeGroup.lift_apply_of,
        Bool.cond_false, Bool.cond_true]
      exact (mul_conj_comm_eq_one_iff _ _).mpr
        (by simpa [zpow_natCast, zpow_neg] using commute_lampGenA_conj_zpow (n : ℤ)))

private noncomputable def lampGroupToPresented :
    SimpleGraph.LamplighterGroup →* PresentedGroup lampRelSet :=
  lampLiftOfNat (PresentedGroup.of false) (PresentedGroup.of true)
    (by
      have hmem : FreeGroup.of false ^ 2 ∈ lampRelSet := by simp
      simpa [PresentedGroup.of] using PresentedGroup.one_of_mem hmem)
    (fun n ↦ by
      have h1 := PresentedGroup.one_of_mem (by simp : lampRelComm n ∈ lampRelSet)
      simp only [lampRelComm_def, map_mul, map_inv, map_pow] at h1
      exact (mul_conj_comm_eq_one_iff _ _).mp h1)

/-- Explicit multiplicative isomorphism identifying the infinitely presented group
$\langle a, t \mid a^2, [a, t^n a t^{-n}] \;(n \in \mathbb{N})\rangle$ with
`SimpleGraph.LamplighterGroup`. -/
noncomputable def lampPresentedMulEquiv :
    PresentedGroup lampRelSet ≃* SimpleGraph.LamplighterGroup :=
  { lampPresentedToGroup with
    invFun := lampGroupToPresented
    left_inv := fun x ↦ by
      have hext : lampGroupToPresented.comp lampPresentedToGroup = MonoidHom.id _ :=
        PresentedGroup.ext fun b ↦ by cases b <;> simp [lampPresentedToGroup, lampGroupToPresented]
      exact DFunLike.congr_fun hext x
    right_inv := fun g ↦ by
      have hext : lampPresentedToGroup.comp lampGroupToPresented = MonoidHom.id _ :=
        lampHom_ext (by simp [lampPresentedToGroup, lampGroupToPresented])
          (by simp [lampPresentedToGroup, lampGroupToPresented])
      exact DFunLike.congr_fun hext g }

/-- `lampPresentedMulEquiv` sends the generator `false` ($a$) to `lampGenA`. -/
@[simp] theorem lampPresentedMulEquiv_of_false :
    lampPresentedMulEquiv (PresentedGroup.of false) = lampGenA := by
  change lampPresentedToGroup (PresentedGroup.of false) = lampGenA; simp [lampPresentedToGroup]

/-- `lampPresentedMulEquiv` sends the generator `true` ($t$) to `lampGenT`. -/
@[simp] theorem lampPresentedMulEquiv_of_true :
    lampPresentedMulEquiv (PresentedGroup.of true) = lampGenT := by
  change lampPresentedToGroup (PresentedGroup.of true) = lampGenT; simp [lampPresentedToGroup]

/-- `lampPresentedMulEquiv.symm` sends `lampGenA` to `PresentedGroup.of false`. -/
@[simp] theorem lampPresentedMulEquiv_symm_lampGenA :
    lampPresentedMulEquiv.symm lampGenA = PresentedGroup.of false := by
  change lampGroupToPresented lampGenA = PresentedGroup.of false; simp [lampGroupToPresented]

/-- `lampPresentedMulEquiv.symm` sends `lampGenT` to `PresentedGroup.of true`. -/
@[simp] theorem lampPresentedMulEquiv_symm_lampGenT :
    lampPresentedMulEquiv.symm lampGenT = PresentedGroup.of true := by
  change lampGroupToPresented lampGenT = PresentedGroup.of true; simp [lampGroupToPresented]

private def permActCol (m : ℕ) (r : ZMod (4 * m)) : Equiv.Perm (Fin 3) :=
  if r.val < m then Equiv.swap 0 1
  else if 2 * m ≤ r.val ∧ r.val < 3 * m then Equiv.swap 0 2 else 1

private lemma permActCol_self_comp (m : ℕ) (r : ZMod (4 * m)) (c : Fin 3) :
    permActCol m r (permActCol m r c) = c := by
  unfold permActCol; split_ifs <;> simp [Equiv.swap_apply_self]

private def lampQuotPermA (m : ℕ) : Equiv.Perm (ZMod (4 * m) × Fin 3) where
  toFun p := (p.1, permActCol m p.1 p.2)
  invFun p := (p.1, permActCol m p.1 p.2)
  left_inv p := Prod.ext rfl (permActCol_self_comp m p.1 p.2)
  right_inv p := Prod.ext rfl (permActCol_self_comp m p.1 p.2)

@[simp] private lemma lampQuotPermA_apply (m : ℕ) (p : ZMod (4 * m) × Fin 3) :
    lampQuotPermA m p = (p.1, permActCol m p.1 p.2) := rfl

private def lampQuotPermT (m : ℕ) : Equiv.Perm (ZMod (4 * m) × Fin 3) where
  toFun p := (p.1 + 1, p.2)
  invFun p := (p.1 - 1, p.2)
  left_inv p := Prod.ext (add_sub_cancel_right p.1 1) rfl
  right_inv p := Prod.ext (sub_add_cancel p.1 1) rfl

@[simp] private lemma lampQuotPermT_apply (m : ℕ) (p : ZMod (4 * m) × Fin 3) :
    lampQuotPermT m p = (p.1 + 1, p.2) := rfl

private lemma lampQuotPermT_pow_apply (m k : ℕ) (p : ZMod (4 * m) × Fin 3) :
    ((lampQuotPermT m ^ k) p) = (p.1 + (k : ZMod (4 * m)), p.2) := by
  induction k generalizing p with
  | zero => simp
  | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, ih]; simp [Nat.cast_add, add_assoc]

private lemma lampQuotPermT_pow_inv_apply (m k : ℕ) (p : ZMod (4 * m) × Fin 3) :
    (((lampQuotPermT m ^ k)⁻¹) p) = (p.1 - (k : ZMod (4 * m)), p.2) := by
  apply (lampQuotPermT m ^ k).injective
  change ((lampQuotPermT m ^ k * (lampQuotPermT m ^ k)⁻¹) p) = _
  rw [mul_inv_cancel, Equiv.Perm.one_apply, lampQuotPermT_pow_apply]
  exact Prod.ext (sub_add_cancel p.1 _).symm rfl

private lemma lampQuotPerm_conj_apply (m k : ℕ) (p : ZMod (4 * m) × Fin 3) :
    ((lampQuotPermT m ^ k * lampQuotPermA m * (lampQuotPermT m ^ k)⁻¹) p) =
      (p.1, permActCol m (p.1 - (k : ZMod (4 * m))) p.2) := by
  simp only [Equiv.Perm.mul_apply, lampQuotPermT_pow_inv_apply, lampQuotPermA_apply,
    lampQuotPermT_pow_apply, sub_add_cancel]

private lemma lampQuotPermA_sq (m : ℕ) : lampQuotPermA m ^ 2 = 1 := by
  rw [sq]; exact Equiv.Perm.ext fun ⟨r, c⟩ ↦ Prod.ext rfl (permActCol_self_comp m r c)

private lemma commute_permActCol_of_le {m k : ℕ} (hm : 2 ≤ m) (hk : k ≤ m) (r : ZMod (4 * m)) :
    Commute (permActCol m r) (permActCol m (r - (k : ZMod (4 * m)))) := by
  have : NeZero (4 * m) := ⟨by omega⟩
  let s : ZMod (4 * m) := r - (k : ZMod (4 * m))
  have hr_lt : r.val < 4 * m := ZMod.val_lt r
  have hs_lt : s.val < 4 * m := ZMod.val_lt s
  have hsum : (s.val + k) % (4 * m) = r.val := by
    have hmod : ((s.val + k : ℕ) : ZMod (4 * m)) = r := by
      rw [Nat.cast_add, ZMod.natCast_zmod_val]; exact sub_add_cancel r _
    have hval := congr_arg ZMod.val hmod
    rwa [ZMod.val_natCast] at hval
  have hmod_cases : r.val = s.val + k ∨ r.val + 4 * m = s.val + k := by
    rcases lt_or_ge (s.val + k) (4 * m) with hlt | hge
    · left; rw [← hsum, Nat.mod_eq_of_lt hlt]
    · right
      have hm' : (s.val + k) % (4 * m) = s.val + k - 4 * m := by
        rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]
      omega
  change Commute (permActCol m r) (permActCol m s); unfold permActCol; split_ifs
  · exact Commute.refl _
  · exfalso; omega
  · exact Commute.one_right _
  · exfalso; omega
  · exact Commute.refl _
  · exact Commute.one_right _
  · exact Commute.one_left _
  · exact Commute.one_left _
  · exact Commute.refl _

/-- The lamplighter group $\mathbb{Z}/2 \wr \mathbb{Z}$ is not finitely presented. -/
theorem not_isFinitelyPresented_lamplighterGroup :
    ¬ Group.IsFinitelyPresented SimpleGraph.LamplighterGroup := by
  classical
  intro hFP
  have hFP_pres : Group.IsFinitelyPresented (PresentedGroup lampRelSet) :=
    @Group.IsFinitelyPresented.of_retract _ _ _ _ hFP
      lampPresentedMulEquiv.toMonoidHom lampPresentedMulEquiv.symm.toMonoidHom (by ext x; simp)
  obtain ⟨R₀, hR₀_sub, hR₀_fin, hnc⟩ :=
    @PresentedGroup.exists_finite_subset_normalClosure_eq _ _ lampRelSet hFP_pres
  let idx : FreeGroup Bool → ℕ := fun w ↦
    if h : ∃ n : ℕ, w = lampRelComm n then h.choose else 0
  let m : ℕ := max 2 (hR₀_fin.toFinset.sup idx)
  have hm : 2 ≤ m := le_max_left _ _
  let ψ : FreeGroup Bool →* Equiv.Perm (ZMod (4 * m) × Fin 3) :=
    FreeGroup.lift fun b : Bool ↦ cond b (lampQuotPermT m) (lampQuotPermA m)
  have hψ_f : ψ (FreeGroup.of false) = lampQuotPermA m := FreeGroup.lift_apply_of
  have hψ_t : ψ (FreeGroup.of true) = lampQuotPermT m := FreeGroup.lift_apply_of
  have hcomm_le : ∀ k ≤ m, ψ (lampRelComm k) = 1 := fun k hk ↦ by
    simp only [lampRelComm_def, map_mul, map_inv, map_pow, hψ_f, hψ_t]
    refine (mul_conj_comm_eq_one_iff _ _).mpr ?_
    rw [commute_iff_eq]
    let C := lampQuotPermT m ^ k * lampQuotPermA m * (lampQuotPermT m ^ k)⁻¹
    refine Equiv.Perm.ext fun ⟨r, c⟩ ↦ ?_
    change lampQuotPermA m (C (r, c)) = C (lampQuotPermA m (r, c))
    rw [lampQuotPerm_conj_apply, lampQuotPermA_apply, lampQuotPermA_apply,
      lampQuotPerm_conj_apply]
    exact Prod.ext rfl (Equiv.Perm.congr_fun (commute_permActCol_of_le hm hk r).eq c)
  have hR₀_ker : R₀ ⊆ (ψ.ker : Set (FreeGroup Bool)) := fun w hw ↦ by
    rcases mem_lampRelSet_iff.mp (hR₀_sub hw) with rfl | hex
    · change ψ (FreeGroup.of false ^ 2) = 1; rw [map_pow, hψ_f, lampQuotPermA_sq]
    · have hw_eq : w = lampRelComm (idx w) := by
        dsimp [idx]; rw [dite_eq_left hex]; exact hex.choose_spec
      rw [SetLike.mem_coe, MonoidHom.mem_ker, hw_eq]
      exact hcomm_le (idx w)
        ((Finset.le_sup (hR₀_fin.mem_toFinset.mpr hw)).trans (le_max_right _ _))
  have h2m_one : ψ (lampRelComm (2 * m)) = 1 := by
    have hnc_ker : Subgroup.normalClosure lampRelSet ≤ ψ.ker := by
      rw [← hnc]; exact Subgroup.normalClosure_le_normal hR₀_ker
    exact hnc_ker (Subgroup.subset_normalClosure (by simp))
  simp only [lampRelComm_def, map_mul, map_inv, map_pow, hψ_f, hψ_t] at h2m_one
  have hcomm_2m := (mul_conj_comm_eq_one_iff _ _).mp h2m_one
  have heval : (lampQuotPermA m ((lampQuotPermT m ^ (2 * m) * lampQuotPermA m *
        (lampQuotPermT m ^ (2 * m))⁻¹) ((0 : ZMod (4 * m)), (0 : Fin 3)))).2 =
      ((lampQuotPermT m ^ (2 * m) * lampQuotPermA m * (lampQuotPermT m ^ (2 * m))⁻¹)
        (lampQuotPermA m ((0 : ZMod (4 * m)), (0 : Fin 3)))).2 :=
    congr_arg Prod.snd (Equiv.Perm.congr_fun hcomm_2m.eq ((0 : ZMod (4 * m)), (0 : Fin 3)))
  rw [lampQuotPerm_conj_apply, lampQuotPermA_apply, lampQuotPermA_apply,
    lampQuotPerm_conj_apply] at heval
  have : NeZero (4 * m) := ⟨by omega⟩
  have hneg2m :
      (0 : ZMod (4 * m)) - ((2 * m : ℕ) : ZMod (4 * m)) = ((2 * m : ℕ) : ZMod (4 * m)) := by
    rw [zero_sub, neg_eq_iff_add_eq_zero, ← Nat.cast_add,
      show 2 * m + 2 * m = 4 * m by omega, ZMod.natCast_self]
  have hact0 : permActCol m 0 = Equiv.swap 0 1 := by
    unfold permActCol; rw [ZMod.val_zero]; split_ifs <;> [rfl; omega; omega]
  have hact2m : permActCol m ((2 * m : ℕ) : ZMod (4 * m)) = Equiv.swap 0 2 := by
    unfold permActCol; rw [ZMod.val_natCast_of_lt (by omega)]; split_ifs <;> [omega; rfl; omega]
  dsimp only at heval; rw [hneg2m, hact0, hact2m] at heval
  exact absurd heval (by decide)

end LamplighterGroup

/-! ### 2. PVM trace probability measures and $(M, \eta)$-equivariance -/

section PVMTraceMeasure

/-- Every finite-dimensional complex inner product space is complete. -/
scoped instance instCompleteSpaceOfFiniteDimensionalComplex (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] : CompleteSpace H :=
  FiniteDimensional.completeSpace ℂ H

section GeneralMeasurableSpace

variable {X H : Type*} [MeasurableSpace X] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [FiniteDimensional ℂ H]

/-- Underlying complex linear operator $(E_B : H \to_\mathbb{C} H)$ assigned by a projection-valued
measure `E` to a measurable set `B`. -/
noncomputable def pvmLin (E : TauCeti.ProjValMeasure X H) (B : Set X) (hB : MeasurableSet B) :
    H →ₗ[ℂ] H := (E.proj B hB).toLinearMap

/-- Definitional unfolding of `pvmLin`. -/
lemma pvmLin_def (E : TauCeti.ProjValMeasure X H) (B : Set X) (hB : MeasurableSet B) :
    pvmLin E B hB = (E.proj B hB).toLinearMap := by rfl

/-- Proof irrelevance / set-equality congruence for `pvmLin`. -/
theorem pvmLin_congr (E : TauCeti.ProjValMeasure X H) {B₁ B₂ : Set X} (h : B₁ = B₂)
    (h₁ : MeasurableSet B₁) (h₂ : MeasurableSet B₂) : pvmLin E B₁ h₁ = pvmLin E B₂ h₂ :=
  congr_arg ContinuousLinearMap.toLinearMap (E.proj_congr h h₁ h₂)

/-- `pvmLin` assigns `0` to the empty set. -/
@[simp] theorem pvmLin_empty (E : TauCeti.ProjValMeasure X H) :
    pvmLin E ∅ MeasurableSet.empty = 0 := by simp [pvmLin_def, E.proj_empty]

/-- `pvmLin` assigns `1` to `Set.univ`. -/
@[simp] theorem pvmLin_univ (E : TauCeti.ProjValMeasure X H) :
    pvmLin E Set.univ MeasurableSet.univ = 1 := by
  have huniv : E.proj Set.univ MeasurableSet.univ = ContinuousLinearMap.id ℂ H :=
    (E.proj_congr compl_empty.symm MeasurableSet.univ MeasurableSet.empty.compl).trans
      (by rw [E.proj_compl ∅ MeasurableSet.empty, E.proj_empty, sub_zero])
  rw [pvmLin_def, huniv]; rfl

/-- Finite additivity of `pvmLin` on disjoint measurable sets. -/
theorem pvmLin_union (E : TauCeti.ProjValMeasure X H) {B₁ B₂ : Set X}
    (hB₁ : MeasurableSet B₁) (hB₂ : MeasurableSet B₂) (hd : Disjoint B₁ B₂) :
    pvmLin E (B₁ ∪ B₂) (hB₁.union hB₂) = pvmLin E B₁ hB₁ + pvmLin E B₂ hB₂ := by
  simp [pvmLin_def, E.proj_union hB₁ hB₂ hd]

/-- Orthogonality of `pvmLin` on disjoint measurable sets. -/
theorem pvmLin_mul_eq_zero_of_disjoint (E : TauCeti.ProjValMeasure X H) {B C : Set X}
    (hB : MeasurableSet B) (hC : MeasurableSet C) (hd : Disjoint B C) :
    pvmLin E B hB * pvmLin E C hC = 0 :=
  congr_arg ContinuousLinearMap.toLinearMap (E.proj_mul_eq_zero_of_disjoint hB hC hd)

/-- Every `pvmLin E B hB` is a self-adjoint projection on $H$. -/
theorem isStarProjection_pvmLin (E : TauCeti.ProjValMeasure X H) {B : Set X}
    (hB : MeasurableSet B) : IsStarProjection (pvmLin E B hB) := by
  rw [isStarProjection_iff, IsIdempotentElem, IsSelfAdjoint, pvmLin_def]
  refine ⟨congr_arg ContinuousLinearMap.toLinearMap (E.proj_idem B hB), ?_⟩
  rw [_root_.LinearMap.star_eq_adjoint, _root_.LinearMap.adjoint_eq_toCLM_adjoint]
  have hsa : ContinuousLinearMap.adjoint (E.proj B hB) = E.proj B hB :=
    (E.isSelfAdjoint_proj B hB).star_eq
  have hcoe : (E.proj B hB).toLinearMap.toContinuousLinearMap = E.proj B hB := by ext; rfl
  rw [hcoe, hsa]

/-- Normalized trace measure $\mu(B) = (\dim H)^{-1} \sum_i \langle E_B e_i, e_i\rangle$ induced
by a projection-valued measure `E` on a finite-dimensional complex Hilbert space $H$. -/
noncomputable def pvmTraceMeasure (E : TauCeti.ProjValMeasure X H) : Measure X :=
  ((Module.finrank ℂ H : ℝ≥0∞)⁻¹) • ∑ i, E.diag (stdOrthonormalBasis ℂ H i)

/-- Definitional unfolding of `pvmTraceMeasure`. -/
lemma pvmTraceMeasure_def (E : TauCeti.ProjValMeasure X H) : pvmTraceMeasure E =
    ((Module.finrank ℂ H : ℝ≥0∞)⁻¹) • ∑ i, E.diag (stdOrthonormalBasis ℂ H i) := by rfl

/-- Set evaluation formula for `pvmTraceMeasure`. -/
theorem pvmTraceMeasure_apply (E : TauCeti.ProjValMeasure X H) (B : Set X) :
    pvmTraceMeasure E B =
      ((Module.finrank ℂ H : ℝ≥0∞)⁻¹) * ∑ i, E.diag (stdOrthonormalBasis ℂ H i) B := by
  simp [pvmTraceMeasure_def]

/-- `pvmTraceMeasure E` is always a finite measure. -/
theorem isFiniteMeasure_pvmTraceMeasure (E : TauCeti.ProjValMeasure X H) :
    IsFiniteMeasure (pvmTraceMeasure E) := by
  constructor; rw [pvmTraceMeasure_apply]
  rcases eq_or_ne (Module.finrank ℂ H) 0 with h0 | hpos
  · have : IsEmpty (Fin (Module.finrank ℂ H)) := by rw [h0]; infer_instance
    simp
  · exact ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hpos)))
      (ENNReal.sum_lt_top.mpr fun _ _ ↦ measure_lt_top _ _)

/-- Scoped `IsFiniteMeasure` instance for `pvmTraceMeasure E`. -/
scoped instance instIsFiniteMeasurePvmTraceMeasure (E : TauCeti.ProjValMeasure X H) :
    IsFiniteMeasure (pvmTraceMeasure E) := isFiniteMeasure_pvmTraceMeasure E

/-- On a nontrivial finite-dimensional Hilbert space $H$, `pvmTraceMeasure E` is a probability
measure. -/
theorem isProbabilityMeasure_pvmTraceMeasure [Nontrivial H] (E : TauCeti.ProjValMeasure X H) :
    IsProbabilityMeasure (pvmTraceMeasure E) := by
  constructor; rw [pvmTraceMeasure_apply]
  have hunit : ∀ i, E.diag (stdOrthonormalBasis ℂ H i) Set.univ = 1 := fun i ↦ by
    rw [E.diag_univ, ← ofReal_norm, (stdOrthonormalBasis ℂ H).orthonormal.1 i]; simp
  simp_rw [hunit, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr Module.finrank_pos.ne')
    (ENNReal.natCast_ne_top _)

/-- Scoped `IsProbabilityMeasure` instance for `pvmTraceMeasure E` on nontrivial $H$. -/
scoped instance instIsProbabilityMeasurePvmTraceMeasure [Nontrivial H]
    (E : TauCeti.ProjValMeasure X H) : IsProbabilityMeasure (pvmTraceMeasure E) :=
  isProbabilityMeasure_pvmTraceMeasure E

/-- On every measurable set `B`, the real-valued measure `(pvmTraceMeasure E).real B` equals the
real part of the normalized trace $\mathrm{tr}(E_B)$. -/
@[simp] theorem pvmTraceMeasure_real_apply (E : TauCeti.ProjValMeasure X H) {B : Set X}
    (hB : MeasurableSet B) :
    (pvmTraceMeasure E).real B = (LinearMap.normTrace (E.proj B hB).toLinearMap).re := by
  let b := stdOrthonormalBasis ℂ H
  rcases eq_or_ne (Module.finrank ℂ H) 0 with h0 | _
  · have : IsEmpty (Fin (Module.finrank ℂ H)) := by rw [h0]; infer_instance
    simp [Measure.real, pvmTraceMeasure_apply, LinearMap.normTrace_def, h0]
  · rw [Measure.real, pvmTraceMeasure_apply, ENNReal.toReal_mul, ENNReal.toReal_inv,
      ENNReal.toReal_natCast, ENNReal.toReal_sum fun i _ ↦ measure_ne_top (E.diag (b i)) B,
      LinearMap.normTrace_def, _root_.LinearMap.trace_eq_sum_inner _ b]
    have hterm : ∀ i, ⟪b i, (E.proj B hB).toLinearMap (b i)⟫_ℂ =
        (((E.diag (b i) B).toReal : ℝ) : ℂ) := fun i ↦ by
      have hsa : ContinuousLinearMap.adjoint (E.proj B hB) = E.proj B hB :=
        (E.isSelfAdjoint_proj B hB).star_eq
      change ⟪b i, E.proj B hB (b i)⟫_ℂ = _
      rw [← ContinuousLinearMap.adjoint_inner_left, hsa, E.inner_proj_apply_left]
    simp_rw [hterm]
    rw [← Complex.ofReal_sum, ← Complex.ofReal_natCast, ← Complex.ofReal_inv,
      ← Complex.ofReal_mul, Complex.ofReal_re]

end GeneralMeasurableSpace

section FullShiftEquivariance

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

/-- The image of any cylinder set `windowCyl x` under a homeomorphism of `ℤ → Bool` is Borel
measurable. -/
theorem measurableSet_homeomorph_image_windowCyl (α : (ℤ → Bool) ≃ₜ (ℤ → Bool)) {M : ℕ}
    (x : symmWindow M → Bool) : MeasurableSet (α '' windowCyl x) := by
  rw [← α.preimage_symm]
  exact ((isClopen_windowCyl x).preimage α.symm.continuous).isOpen.measurableSet

/-- A projection-valued measure `E` on `ℤ → Bool` is *$(M, \eta)$-equivariant with respect to a
unitary operator $T$* under a homeomorphism $\alpha$ if $T \in U(H)$ and
$\sum_{x \in \{0, 1\}^{F_M}} \|E_{\alpha \llbracket x \rrbracket} -
T^* E_{\llbracket x \rrbracket} T\|_{\mathrm{HS}}^2 \le \eta$. -/
def IsApproxEquivariantPVM (α : (ℤ → Bool) ≃ₜ (ℤ → Bool)) (M : ℕ) (η : ℝ)
    (T : H →ₗ[ℂ] H) (E : TauCeti.ProjValMeasure (ℤ → Bool) H) : Prop :=
  T ∈ unitary (H →ₗ[ℂ] H) ∧
    ∑ x : symmWindow M → Bool,
      LinearMap.hsNorm
        (pvmLin E (α '' windowCyl x) (measurableSet_homeomorph_image_windowCyl α x) -
          star T * pvmLin E (windowCyl x) (measurableSet_windowCyl x) * T) ^ 2 ≤ η

/-- Definitional unfolding of `IsApproxEquivariantPVM`. -/
lemma isApproxEquivariantPVM_def (α : (ℤ → Bool) ≃ₜ (ℤ → Bool)) (M : ℕ) (η : ℝ)
    (T : H →ₗ[ℂ] H) (E : TauCeti.ProjValMeasure (ℤ → Bool) H) :
    IsApproxEquivariantPVM α M η T E =
      (T ∈ unitary (H →ₗ[ℂ] H) ∧
        ∑ x : symmWindow M → Bool,
          LinearMap.hsNorm
            (pvmLin E (α '' windowCyl x) (measurableSet_homeomorph_image_windowCyl α x) -
              star T * pvmLin E (windowCyl x) (measurableSet_windowCyl x) * T) ^ 2 ≤ η) := by
  rfl

/-- Characterization of `IsApproxEquivariantPVM`. -/
@[simp, grind =] theorem isApproxEquivariantPVM_iff {α : (ℤ → Bool) ≃ₜ (ℤ → Bool)} {M : ℕ}
    {η : ℝ} {T : H →ₗ[ℂ] H} {E : TauCeti.ProjValMeasure (ℤ → Bool) H} :
    IsApproxEquivariantPVM α M η T E ↔
      T ∈ unitary (H →ₗ[ℂ] H) ∧
        ∑ x : symmWindow M → Bool,
          LinearMap.hsNorm
            (pvmLin E (α '' windowCyl x) (measurableSet_homeomorph_image_windowCyl α x) -
              star T * pvmLin E (windowCyl x) (measurableSet_windowCyl x) * T) ^ 2 ≤ η := by
  exact Iff.rfl

/-- Unitarity component of `IsApproxEquivariantPVM`. -/
theorem IsApproxEquivariantPVM.mem_unitary {α : (ℤ → Bool) ≃ₜ (ℤ → Bool)} {M : ℕ} {η : ℝ}
    {T : H →ₗ[ℂ] H} {E : TauCeti.ProjValMeasure (ℤ → Bool) H}
    (hE : IsApproxEquivariantPVM α M η T E) : T ∈ unitary (H →ₗ[ℂ] H) := hE.1

/-- Cylinder Hilbert–Schmidt defect bound of `IsApproxEquivariantPVM`. -/
theorem IsApproxEquivariantPVM.sum_hsNorm_sq_le {α : (ℤ → Bool) ≃ₜ (ℤ → Bool)} {M : ℕ} {η : ℝ}
    {T : H →ₗ[ℂ] H} {E : TauCeti.ProjValMeasure (ℤ → Bool) H}
    (hE : IsApproxEquivariantPVM α M η T E) :
    ∑ x : symmWindow M → Bool,
      LinearMap.hsNorm
        (pvmLin E (α '' windowCyl x) (measurableSet_homeomorph_image_windowCyl α x) -
          star T * pvmLin E (windowCyl x) (measurableSet_windowCyl x) * T) ^ 2 ≤ η := hE.2

/-- Nonnegativity of the defect parameter $\eta$ in `IsApproxEquivariantPVM`. -/
theorem IsApproxEquivariantPVM.nonneg {α : (ℤ → Bool) ≃ₜ (ℤ → Bool)} {M : ℕ} {η : ℝ}
    {T : H →ₗ[ℂ] H} {E : TauCeti.ProjValMeasure (ℤ → Bool) H}
    (hE : IsApproxEquivariantPVM α M η T E) : 0 ≤ η :=
  (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).trans hE.2

/-- Upward monotonicity in the defect parameter $\eta$ for `IsApproxEquivariantPVM`. -/
theorem IsApproxEquivariantPVM.mono_eta {α : (ℤ → Bool) ≃ₜ (ℤ → Bool)} {M : ℕ} {η₁ η₂ : ℝ}
    {T : H →ₗ[ℂ] H} {E : TauCeti.ProjValMeasure (ℤ → Bool) H}
    (hE : IsApproxEquivariantPVM α M η₁ T E) (hη : η₁ ≤ η₂) :
    IsApproxEquivariantPVM α M η₂ T E := ⟨hE.1, hE.2.trans hη⟩

private lemma isStarProjection_star_mul_mul_of_mem_unitary {T P : H →ₗ[ℂ] H}
    (hT : T ∈ unitary (H →ₗ[ℂ] H)) (hP : IsStarProjection P) :
    IsStarProjection (star T * P * T) := by
  rw [isStarProjection_iff, IsIdempotentElem, IsSelfAdjoint]
  refine ⟨?_, by rw [star_mul, star_mul, star_star, hP.isSelfAdjoint.star_eq, mul_assoc]⟩
  calc (star T * P * T) * (star T * P * T)
      = star T * P * (T * star T) * P * T := by simp only [mul_assoc]
    _ = star T * P * 1 * P * T := by rw [Unitary.mul_star_self_of_mem hT]
    _ = star T * (P * P) * T := by simp only [mul_one, mul_assoc]
    _ = star T * P * T := by rw [hP.isIdempotentElem.eq]

/-- If `E` is an $(M, \eta)$-equivariant projection-valued measure on a nontrivial
finite-dimensional Hilbert space $H$, then the normalized trace probability measure
`pvmTraceMeasure E` is $(M, \eta)$-invariant. -/
theorem IsApproxEquivariantPVM.isApproxInvariantMeasure [Nontrivial H]
    {α : (ℤ → Bool) ≃ₜ (ℤ → Bool)} {M : ℕ} {η : ℝ} {T : H →ₗ[ℂ] H}
    {E : TauCeti.ProjValMeasure (ℤ → Bool) H} (hE : IsApproxEquivariantPVM α M η T E) :
    IsApproxInvariantMeasure α M η (pvmTraceMeasure E) := by
  refine ⟨isProbabilityMeasure_pvmTraceMeasure E, (Finset.sum_le_sum fun x _ ↦ ?_).trans hE.2⟩
  let R := pvmLin E (windowCyl x) (measurableSet_windowCyl x)
  rw [pvmTraceMeasure_real_apply E (measurableSet_homeomorph_image_windowCyl α x),
    pvmTraceMeasure_real_apply E (measurableSet_windowCyl x), ← pvmLin_def, ← pvmLin_def,
    ← LinearMap.normTrace_star_mul_mul_of_mem_unitary hE.1 R]
  exact LinearMap.abs_re_normTrace_sub_le_hsNorm_sq (isStarProjection_pvmLin E _)
    (isStarProjection_star_mul_mul_of_mem_unitary hE.1 (isStarProjection_pvmLin E _))

end FullShiftEquivariance

end PVMTraceMeasure

/-! ### 3. Twisted cyclic shift matrices and model representations $\pi_{y, \lambda}$ -/

section ModelRepresentations

open scoped _root_.Matrix

/-- The $d \times d$ twisted cyclic shift matrix $C_{d, \lambda}$ with $(0, d-1)$ entry
$\lambda \in \mathbb{T}$, subdiagonal entries $1$, and $0$ elsewhere. -/
def cyclicShiftMatrix (d : ℕ) (lam : Circle) : Matrix (Fin d) (Fin d) ℂ :=
  fun i j ↦ if i.1 = 0 ∧ j.1 + 1 = d then (lam : ℂ) else if i.1 ≠ 0 ∧ j.1 + 1 = i.1 then 1 else 0

/-- Definitional unfolding of `cyclicShiftMatrix`. -/
lemma cyclicShiftMatrix_def (d : ℕ) (lam : Circle) : cyclicShiftMatrix d lam =
    fun i j ↦
      if i.1 = 0 ∧ j.1 + 1 = d then (lam : ℂ) else if i.1 ≠ 0 ∧ j.1 + 1 = i.1 then 1 else 0 := by
  rfl

/-- Entrywise evaluation of `cyclicShiftMatrix`. -/
@[simp] theorem cyclicShiftMatrix_apply (d : ℕ) (lam : Circle) (i j : Fin d) :
    cyclicShiftMatrix d lam i j =
      if i.1 = 0 ∧ j.1 + 1 = d then (lam : ℂ) else if i.1 ≠ 0 ∧ j.1 + 1 = i.1 then 1 else 0 := by
  rfl

private def cycPrev {d : ℕ} (hd : 0 < d) (i : Fin d) : Fin d :=
  ⟨(i.1 + d - 1) % d, Nat.mod_lt _ hd⟩

private def cycNext {d : ℕ} (hd : 0 < d) (j : Fin d) : Fin d :=
  ⟨(j.1 + 1) % d, Nat.mod_lt _ hd⟩

private lemma val_cycPrev_zero {d : ℕ} (hd : 0 < d) {i : Fin d} (hi : i.1 = 0) :
    (cycPrev hd i).1 = d - 1 := by
  dsimp [cycPrev]; rw [hi, zero_add]; exact Nat.mod_eq_of_lt (by omega)

private lemma val_cycPrev_ne_zero {d : ℕ} (hd : 0 < d) {i : Fin d} (hi : i.1 ≠ 0) :
    (cycPrev hd i).1 = i.1 - 1 := by
  dsimp [cycPrev]; rw [show i.1 + d - 1 = d + (i.1 - 1) by omega, Nat.add_mod_left,
    Nat.mod_eq_of_lt (by omega)]

private lemma cycPrev_cycNext {d : ℕ} (hd : 0 < d) (j : Fin d) :
    cycPrev hd (cycNext hd j) = j := by
  apply Fin.ext; dsimp [cycPrev, cycNext]
  by_cases hj : j.1 + 1 = d
  · rw [hj, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]; omega
  · rw [Nat.mod_eq_of_lt (show j.1 + 1 < d by omega), show j.1 + 1 + d - 1 = d + j.1 by omega,
      Nat.add_mod_left, Nat.mod_eq_of_lt j.2]

private lemma cycNext_cycPrev {d : ℕ} (hd : 0 < d) (i : Fin d) :
    cycNext hd (cycPrev hd i) = i := by
  apply Fin.ext; dsimp [cycNext]
  by_cases hi : i.1 = 0
  · rw [val_cycPrev_zero hd hi, show d - 1 + 1 = d by omega, Nat.mod_self, hi]
  · rw [val_cycPrev_ne_zero hd hi, show i.1 - 1 + 1 = i.1 by omega, Nat.mod_eq_of_lt i.2]

private lemma cycPrev_eq_iff {d : ℕ} (hd : 0 < d) (i j : Fin d) :
    cycPrev hd i = j ↔ i = cycNext hd j :=
  ⟨fun h ↦ by rw [← h, cycNext_cycPrev], fun h ↦ by rw [h, cycPrev_cycNext]⟩

private def cycWeight {d : ℕ} (lam : Circle) (i : Fin d) : ℂ := if i.1 = 0 then (lam : ℂ) else 1
private lemma cycWeight_apply {d : ℕ} (lam : Circle) (i : Fin d) :
    cycWeight lam i = if i.1 = 0 then (lam : ℂ) else 1 := rfl

private lemma star_cycWeight_mul_self {d : ℕ} (lam : Circle) (i : Fin d) :
    star (cycWeight lam i) * cycWeight lam i = 1 := by
  rw [cycWeight_apply]; split_ifs
  · change (starRingEnd ℂ) (lam : ℂ) * (lam : ℂ) = 1
    rw [← Circle.coe_inv_eq_conj, ← Circle.coe_mul, inv_mul_cancel, Circle.coe_one]
  · simp

private lemma cycWeight_mul_star_self {d : ℕ} (lam : Circle) (i : Fin d) :
    cycWeight lam i * star (cycWeight lam i) = 1 := by rw [mul_comm, star_cycWeight_mul_self]

private lemma cyclicShiftMatrix_eq_cycPrev {d : ℕ} (hd : 0 < d) (lam : Circle) (i j : Fin d) :
    cyclicShiftMatrix d lam i j = if j = cycPrev hd i then cycWeight lam i else 0 := by
  rw [cyclicShiftMatrix_apply, cycWeight_apply]
  by_cases hi : i.1 = 0
  · have hj_iff : (j.1 + 1 = d) ↔ (j = cycPrev hd i) := by
      rw [Fin.ext_iff, val_cycPrev_zero hd hi]; omega
    simp [hi, hj_iff]
  · have hj_iff : (j.1 + 1 = i.1) ↔ (j = cycPrev hd i) := by
      rw [Fin.ext_iff, val_cycPrev_ne_zero hd hi]; omega
    simp [hi, hj_iff]

private lemma cyclicShiftMatrix_mul_apply {d : ℕ} (hd : 0 < d) (lam : Circle)
    (M : Matrix (Fin d) (Fin d) ℂ) (i k : Fin d) :
    (cyclicShiftMatrix d lam * M) i k = cycWeight lam i * M (cycPrev hd i) k := by
  rw [_root_.Matrix.mul_apply, Finset.sum_eq_single (cycPrev hd i)]
  · rw [cyclicShiftMatrix_eq_cycPrev hd lam i (cycPrev hd i), ite_eq_left rfl]
  · intro j _ hj; rw [cyclicShiftMatrix_eq_cycPrev hd lam i j, ite_eq_right hj, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- `star (cyclicShiftMatrix d lam) * cyclicShiftMatrix d lam = 1`. -/
@[simp] theorem star_mul_cyclicShiftMatrix_self (d : ℕ) (lam : Circle) :
    star (cyclicShiftMatrix d lam) * cyclicShiftMatrix d lam = 1 := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact Subsingleton.elim _ _
  · ext i k; rw [_root_.Matrix.mul_apply, Finset.sum_eq_single (cycNext hd i)]
    · rw [_root_.Matrix.star_apply, cyclicShiftMatrix_eq_cycPrev hd lam (cycNext hd i) i,
        cyclicShiftMatrix_eq_cycPrev hd lam (cycNext hd i) k, cycPrev_cycNext, ite_eq_left rfl,
        _root_.Matrix.one_apply]
      by_cases hik : i = k
      · subst hik; rw [ite_eq_left rfl, ite_eq_left rfl, star_cycWeight_mul_self]
      · rw [ite_eq_right (Ne.symm hik), ite_eq_right hik, mul_zero]
    · intro j _ hj
      rw [_root_.Matrix.star_apply, cyclicShiftMatrix_eq_cycPrev hd lam j i,
        ite_eq_right (fun h ↦ hj ((cycPrev_eq_iff hd j i).mp h.symm)), star_zero, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h

/-- `cyclicShiftMatrix d lam * star (cyclicShiftMatrix d lam) = 1`. -/
@[simp] theorem cyclicShiftMatrix_mul_star_self (d : ℕ) (lam : Circle) :
    cyclicShiftMatrix d lam * star (cyclicShiftMatrix d lam) = 1 := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact Subsingleton.elim _ _
  · ext i k; rw [cyclicShiftMatrix_mul_apply hd, _root_.Matrix.star_apply,
      cyclicShiftMatrix_eq_cycPrev hd lam k (cycPrev hd i), _root_.Matrix.one_apply]
    by_cases hik : i = k
    · subst hik; rw [ite_eq_left rfl, ite_eq_left rfl, cycWeight_mul_star_self]
    · have hprev : cycPrev hd i ≠ cycPrev hd k := fun hp ↦
        hik (by rw [← cycNext_cycPrev hd i, hp, cycNext_cycPrev])
      rw [ite_eq_right hprev, ite_eq_right hik, star_zero, mul_zero]

/-- The twisted cyclic shift matrix `cyclicShiftMatrix d lam` is unitary for all $d \in \mathbb{N}$
and $\lambda \in \mathbb{T}$. -/
theorem cyclicShiftMatrix_mem_unitary (d : ℕ) (lam : Circle) :
    cyclicShiftMatrix d lam ∈ unitary (Matrix (Fin d) (Fin d) ℂ) :=
  Unitary.mem_iff.mpr ⟨star_mul_cyclicShiftMatrix_self d lam,
    cyclicShiftMatrix_mul_star_self d lam⟩

private lemma cyclicShiftMatrix_pow_apply_of_le {d k : ℕ} (hd : 0 < d) (hk : k ≤ d)
    (lam : Circle) (i j : Fin d) :
    (cyclicShiftMatrix d lam ^ k) i j =
      if j.1 = (i.1 + d - k) % d then (if i.1 < k then (lam : ℂ) else 1) else 0 := by
  induction k generalizing i with
  | zero =>
    rw [pow_zero, _root_.Matrix.one_apply, Nat.sub_zero, Nat.add_mod_right,
      Nat.mod_eq_of_lt i.2]; simp [Fin.ext_iff, eq_comm]
  | succ k ih =>
    rw [pow_succ', cyclicShiftMatrix_mul_apply hd, ih (by omega) (cycPrev hd i), cycWeight_apply]
    by_cases hi : i.1 = 0
    · rw [ite_eq_left hi, val_cycPrev_zero hd hi, hi, ite_eq_left (Nat.zero_lt_succ k),
        ite_eq_right (show ¬ (d - 1 < k) by omega),
        show (d - 1 + d - k) % d = (0 + d - (k + 1)) % d by
          rw [zero_add, show d - 1 + d - k = d + (d - (k + 1)) by omega, Nat.add_mod_left]]
      split_ifs <;> simp
    · rw [ite_eq_right hi, one_mul, val_cycPrev_ne_zero hd hi,
        show i.1 - 1 + d - k = i.1 + d - (k + 1) by omega]
      have hlt_iff : (i.1 - 1 < k) ↔ (i.1 < k + 1) := by omega
      by_cases hj : j.1 = (i.1 + d - (k + 1)) % d
      · rw [ite_eq_left hj, ite_eq_left hj]
        by_cases hlt : i.1 < k + 1
        · rw [ite_eq_left (hlt_iff.mpr hlt), ite_eq_left hlt]
        · rw [ite_eq_right (mt hlt_iff.mp hlt), ite_eq_right hlt]
      · rw [ite_eq_right hj, ite_eq_right hj]

/-- Raising the twisted cyclic shift matrix $C_{d, \lambda}$ to the $d$-th power yields the scalar
matrix $\lambda \cdot I_d$. -/
theorem cyclicShiftMatrix_pow_self (d : ℕ) (lam : Circle) :
    cyclicShiftMatrix d lam ^ d = (lam : ℂ) • 1 := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact Subsingleton.elim _ _
  · ext i j; rw [cyclicShiftMatrix_pow_apply_of_le hd le_rfl lam i j, Nat.add_sub_cancel,
      Nat.mod_eq_of_lt i.2, ite_eq_left i.2, _root_.Matrix.smul_apply, _root_.Matrix.one_apply,
      smul_eq_mul]
    by_cases hij : i = j
    · subst hij; simp
    · rw [ite_eq_right (fun hv ↦ hij (Fin.ext hv.symm)), ite_eq_right hij, mul_zero]

/-- `cyclicShiftMatrix d lam` packaged as an element of `unitary (Matrix (Fin d) (Fin d) ℂ)`. -/
def cyclicShiftUnitary (d : ℕ) (lam : Circle) : unitary (Matrix (Fin d) (Fin d) ℂ) :=
  ⟨cyclicShiftMatrix d lam, cyclicShiftMatrix_mem_unitary d lam⟩

/-- Definitional unfolding of `cyclicShiftUnitary`. -/
lemma cyclicShiftUnitary_def (d : ℕ) (lam : Circle) :
    cyclicShiftUnitary d lam = ⟨cyclicShiftMatrix d lam, cyclicShiftMatrix_mem_unitary d lam⟩ := by
  rfl

/-- Coercion of `cyclicShiftUnitary d lam` to `Matrix (Fin d) (Fin d) ℂ`. -/
@[simp] theorem coe_cyclicShiftUnitary (d : ℕ) (lam : Circle) :
    (cyclicShiftUnitary d lam : Matrix (Fin d) (Fin d) ℂ) = cyclicShiftMatrix d lam := by rfl

private lemma cyclicShiftMatrix_conj_diagonal_eq {d : ℕ} (hd : 0 < d) (lam : Circle)
    (f : Fin d → ℂ) :
    cyclicShiftMatrix d lam * _root_.Matrix.diagonal f * star (cyclicShiftMatrix d lam) =
      _root_.Matrix.diagonal (fun i ↦ f (cycPrev hd i)) := by
  ext i k
  have hmul : ∀ m, (cyclicShiftMatrix d lam * _root_.Matrix.diagonal f) i m =
      if cycPrev hd i = m then cycWeight lam i * f (cycPrev hd i) else 0 := fun m ↦ by
    rw [cyclicShiftMatrix_mul_apply hd, _root_.Matrix.diagonal_apply]; split_ifs <;> simp
  rw [_root_.Matrix.mul_apply, Finset.sum_eq_single (cycPrev hd i)]
  · rw [hmul (cycPrev hd i), ite_eq_left rfl, _root_.Matrix.star_apply,
      cyclicShiftMatrix_eq_cycPrev hd lam k (cycPrev hd i), _root_.Matrix.diagonal_apply]
    by_cases hik : i = k
    · subst hik; rw [ite_eq_left rfl, ite_eq_left rfl]
      calc cycWeight lam i * f (cycPrev hd i) * star (cycWeight lam i)
          = (cycWeight lam i * star (cycWeight lam i)) * f (cycPrev hd i) := by ring
        _ = f (cycPrev hd i) := by rw [cycWeight_mul_star_self, one_mul]
    · have hprev : cycPrev hd i ≠ cycPrev hd k := fun hp ↦
        hik (by rw [← cycNext_cycPrev hd i, hp, cycNext_cycPrev])
      rw [ite_eq_right hprev, ite_eq_right hik, star_zero, mul_zero]
  · intro m _ hm; rw [hmul m, ite_eq_right hm.symm, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma cyclicShiftMatrix_inv_conj_diagonal (d : ℕ) (lam : Circle) (f : Fin d → ℂ) :
    ∃ g : Fin d → ℂ,
      star (cyclicShiftMatrix d lam) * _root_.Matrix.diagonal f * cyclicShiftMatrix d lam =
        _root_.Matrix.diagonal g := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact ⟨f, Subsingleton.elim _ _⟩
  · refine ⟨fun i ↦ f (cycNext hd i), ?_⟩
    have hstep := cyclicShiftMatrix_conj_diagonal_eq hd lam (fun i ↦ f (cycNext hd i))
    simp only [cycNext_cycPrev] at hstep
    calc star (cyclicShiftMatrix d lam) * _root_.Matrix.diagonal f * cyclicShiftMatrix d lam
        = (star (cyclicShiftMatrix d lam) * cyclicShiftMatrix d lam) *
            _root_.Matrix.diagonal (fun i ↦ f (cycNext hd i)) *
            (star (cyclicShiftMatrix d lam) * cyclicShiftMatrix d lam) := by
            rw [← hstep]; simp only [mul_assoc]
      _ = _root_.Matrix.diagonal (fun i ↦ f (cycNext hd i)) := by
            rw [star_mul_cyclicShiftMatrix_self, one_mul, mul_one]

private lemma cyclicShiftUnitary_zpow_conj_diagonal (d : ℕ) (lam : Circle) (f : Fin d → ℂ)
    (n : ℤ) :
    ∃ g : Fin d → ℂ,
      ((cyclicShiftUnitary d lam ^ n : unitary _) : Matrix (Fin d) (Fin d) ℂ) *
          _root_.Matrix.diagonal f *
          ((cyclicShiftUnitary d lam ^ (-n) : unitary _) : Matrix (Fin d) (Fin d) ℂ) =
        _root_.Matrix.diagonal g := by
  induction n using Int.induction_on with
  | zero => exact ⟨f, by simp⟩
  | succ k ih =>
    obtain ⟨g, hg⟩ := ih
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · exact ⟨f, Subsingleton.elim _ _⟩
    · refine ⟨fun i ↦ g (cycPrev hd i), ?_⟩
      have hp1 : ((cyclicShiftUnitary d lam ^ ((k : ℤ) + 1) : unitary _) :
          Matrix (Fin d) (Fin d) ℂ) =
          cyclicShiftMatrix d lam * ((cyclicShiftUnitary d lam ^ (k : ℤ) : unitary _) : _) := by
        rw [add_comm (k : ℤ) 1, zpow_add, zpow_one]; rfl
      have hp2 : ((cyclicShiftUnitary d lam ^ (-((k : ℤ) + 1)) : unitary _) :
          Matrix (Fin d) (Fin d) ℂ) =
          ((cyclicShiftUnitary d lam ^ (-(k : ℤ)) : unitary _) : _) *
            star (cyclicShiftMatrix d lam) := by
        rw [show -((k : ℤ) + 1) = -(k : ℤ) + (-1) by omega, zpow_add, zpow_neg_one]; rfl
      rw [hp1, hp2]
      calc cyclicShiftMatrix d lam * ((cyclicShiftUnitary d lam ^ (k : ℤ) : unitary _) : _) *
            _root_.Matrix.diagonal f *
            (((cyclicShiftUnitary d lam ^ (-(k : ℤ)) : unitary _) : _) *
              star (cyclicShiftMatrix d lam))
          = cyclicShiftMatrix d lam *
              (((cyclicShiftUnitary d lam ^ (k : ℤ) : unitary _) : _) *
                _root_.Matrix.diagonal f *
                ((cyclicShiftUnitary d lam ^ (-(k : ℤ)) : unitary _) : _)) *
              star (cyclicShiftMatrix d lam) := by simp only [mul_assoc]
        _ = _ := by rw [hg, cyclicShiftMatrix_conj_diagonal_eq hd lam g]
  | pred k ih =>
    obtain ⟨g, hg⟩ := ih
    obtain ⟨g', hg'⟩ := cyclicShiftMatrix_inv_conj_diagonal d lam g
    refine ⟨g', ?_⟩
    have hp1 : ((cyclicShiftUnitary d lam ^ (-(k : ℤ) - 1) : unitary _) :
        Matrix (Fin d) (Fin d) ℂ) =
        star (cyclicShiftMatrix d lam) *
          ((cyclicShiftUnitary d lam ^ (-(k : ℤ)) : unitary _) : _) := by
      rw [show -(k : ℤ) - 1 = -1 + (-(k : ℤ)) by omega, zpow_add, zpow_neg_one]; rfl
    have hp2 : ((cyclicShiftUnitary d lam ^ (-(-(k : ℤ) - 1)) : unitary _) :
        Matrix (Fin d) (Fin d) ℂ) =
        ((cyclicShiftUnitary d lam ^ (-(-(k : ℤ))) : unitary _) : _) *
          cyclicShiftMatrix d lam := by
      rw [show -(-(k : ℤ) - 1) = -(-(k : ℤ)) + 1 by omega, zpow_add, zpow_one]; rfl
    rw [hp1, hp2]
    calc star (cyclicShiftMatrix d lam) *
          ((cyclicShiftUnitary d lam ^ (-(k : ℤ)) : unitary _) : _) * _root_.Matrix.diagonal f *
          (((cyclicShiftUnitary d lam ^ (-(-(k : ℤ))) : unitary _) : _) *
            cyclicShiftMatrix d lam)
        = star (cyclicShiftMatrix d lam) *
            (((cyclicShiftUnitary d lam ^ (-(k : ℤ)) : unitary _) : _) *
              _root_.Matrix.diagonal f *
              ((cyclicShiftUnitary d lam ^ (-(-(k : ℤ))) : unitary _) : _)) *
            cyclicShiftMatrix d lam := by simp only [mul_assoc]
      _ = _root_.Matrix.diagonal g' := by rw [hg, hg']

/-- Diagonal sign involution matrix $\mathrm{diag}((-1)^{y_0}, \dots, (-1)^{y_{d-1}})$ associated
to a finite pattern `y : Fin d → Bool`. -/
def lampSignDiag {d : ℕ} (y : Fin d → Bool) : Matrix (Fin d) (Fin d) ℂ :=
  _root_.Matrix.diagonal fun i ↦ if y i then -1 else 1

/-- Definitional unfolding of `lampSignDiag`. -/
lemma lampSignDiag_def {d : ℕ} (y : Fin d → Bool) :
    lampSignDiag y = _root_.Matrix.diagonal fun i ↦ if y i then -1 else 1 := by rfl

/-- Diagonal entry of `lampSignDiag y`. -/
@[simp] theorem lampSignDiag_apply_self {d : ℕ} (y : Fin d → Bool) (i : Fin d) :
    lampSignDiag y i i = if y i then -1 else 1 := by simp [lampSignDiag_def]

/-- Off-diagonal entry of `lampSignDiag y`. -/
@[simp] theorem lampSignDiag_apply_of_ne {d : ℕ} (y : Fin d → Bool) {i j : Fin d} (hij : i ≠ j) :
    lampSignDiag y i j = 0 := by simp [lampSignDiag_def, hij]

/-- `lampSignDiag y` is self-adjoint ($A^* = A$). -/
theorem isSelfAdjoint_lampSignDiag {d : ℕ} (y : Fin d → Bool) :
    IsSelfAdjoint (lampSignDiag y) := by
  rw [IsSelfAdjoint, _root_.Matrix.star_eq_conjTranspose, lampSignDiag_def,
    _root_.Matrix.diagonal_conjTranspose]
  congr 1; ext i; by_cases hy : y i = true <;> simp [hy]

/-- `star (lampSignDiag y) = lampSignDiag y`. -/
@[simp] theorem star_lampSignDiag {d : ℕ} (y : Fin d → Bool) :
    star (lampSignDiag y) = lampSignDiag y := (isSelfAdjoint_lampSignDiag y).star_eq

/-- `(lampSignDiag y)ᴴ = lampSignDiag y`. -/
@[simp] theorem conjTranspose_lampSignDiag {d : ℕ} (y : Fin d → Bool) :
    (lampSignDiag y)ᴴ = lampSignDiag y := star_lampSignDiag y

/-- `lampSignDiag y * lampSignDiag y = 1`. -/
@[simp] theorem lampSignDiag_mul_self {d : ℕ} (y : Fin d → Bool) :
    lampSignDiag y * lampSignDiag y = 1 := by
  rw [lampSignDiag_def, _root_.Matrix.diagonal_mul_diagonal]
  convert _root_.Matrix.diagonal_one (n := Fin d) (α := ℂ) with i
  by_cases hy : y i = true <;> simp [hy]

/-- `lampSignDiag y` squares to `1`. -/
@[simp] theorem lampSignDiag_sq {d : ℕ} (y : Fin d → Bool) : lampSignDiag y ^ 2 = 1 := by
  rw [sq, lampSignDiag_mul_self]

/-- `lampSignDiag y` is unitary. -/
theorem lampSignDiag_mem_unitary {d : ℕ} (y : Fin d → Bool) :
    lampSignDiag y ∈ unitary (Matrix (Fin d) (Fin d) ℂ) := by
  rw [Unitary.mem_iff, star_lampSignDiag, lampSignDiag_mul_self]; exact ⟨rfl, rfl⟩

/-- `lampSignDiag y` packaged as an element of `unitary (Matrix (Fin d) (Fin d) ℂ)`. -/
def lampSignUnitary {d : ℕ} (y : Fin d → Bool) : unitary (Matrix (Fin d) (Fin d) ℂ) :=
  ⟨lampSignDiag y, lampSignDiag_mem_unitary y⟩

/-- Definitional unfolding of `lampSignUnitary`. -/
lemma lampSignUnitary_def {d : ℕ} (y : Fin d → Bool) :
    lampSignUnitary y = ⟨lampSignDiag y, lampSignDiag_mem_unitary y⟩ := by rfl

/-- Coercion of `lampSignUnitary y` to `Matrix (Fin d) (Fin d) ℂ`. -/
@[simp] theorem coe_lampSignUnitary {d : ℕ} (y : Fin d → Bool) :
    (lampSignUnitary y : Matrix (Fin d) (Fin d) ℂ) = lampSignDiag y := by rfl

/-- `lampSignUnitary y` is an involution in `unitary (Matrix (Fin d) (Fin d) ℂ)`. -/
@[simp] theorem lampSignUnitary_sq {d : ℕ} (y : Fin d → Bool) : lampSignUnitary y ^ 2 = 1 :=
  Subtype.ext (lampSignDiag_sq y)

/-- `lampSignUnitary y` commutes with all integer `cyclicShiftUnitary d lam`-conjugates of itself
in `unitary (Matrix (Fin d) (Fin d) ℂ)`. -/
theorem commute_lampSignUnitary_conj_zpow {d : ℕ} (y : Fin d → Bool) (lam : Circle) (n : ℤ) :
    Commute (lampSignUnitary y)
      (cyclicShiftUnitary d lam ^ n * lampSignUnitary y * cyclicShiftUnitary d lam ^ (-n)) := by
  rw [commute_iff_eq]; apply Subtype.ext
  obtain ⟨g, hg⟩ := cyclicShiftUnitary_zpow_conj_diagonal d lam (fun i ↦ if y i then -1 else 1) n
  change lampSignDiag y *
      (((cyclicShiftUnitary d lam ^ n : unitary _) : Matrix (Fin d) (Fin d) ℂ) * lampSignDiag y *
        ((cyclicShiftUnitary d lam ^ (-n) : unitary _) : Matrix (Fin d) (Fin d) ℂ)) =
    (((cyclicShiftUnitary d lam ^ n : unitary _) : Matrix (Fin d) (Fin d) ℂ) * lampSignDiag y *
      ((cyclicShiftUnitary d lam ^ (-n) : unitary _) : Matrix (Fin d) (Fin d) ℂ)) * lampSignDiag y
  rw [lampSignDiag_def, hg, _root_.Matrix.diagonal_mul_diagonal,
    _root_.Matrix.diagonal_mul_diagonal]
  congr 1; ext i; exact mul_comm _ _

/-- Matrix-level commutation of `lampSignDiag y` with natural-number `cyclicShiftMatrix`
conjugates. -/
theorem commute_lampSignDiag_conj_pow {d : ℕ} (y : Fin d → Bool) (lam : Circle) (n : ℕ) :
    Commute (lampSignDiag y)
      (cyclicShiftMatrix d lam ^ n * lampSignDiag y * star (cyclicShiftMatrix d lam ^ n)) := by
  have hc := congr_arg Subtype.val (commute_lampSignUnitary_conj_zpow y lam (n : ℤ)).eq
  have hpow : ((cyclicShiftUnitary d lam ^ (n : ℤ) : unitary _) : Matrix (Fin d) (Fin d) ℂ) =
      cyclicShiftMatrix d lam ^ n := by
    rw [zpow_natCast, SubmonoidClass.coe_pow, coe_cyclicShiftUnitary]
  have hinv : ((cyclicShiftUnitary d lam ^ (-(n : ℤ)) : unitary _) : Matrix (Fin d) (Fin d) ℂ) =
      star (cyclicShiftMatrix d lam ^ n) := by
    rw [zpow_neg, zpow_natCast]
    change star (((cyclicShiftUnitary d lam ^ n : unitary _) : Matrix (Fin d) (Fin d) ℂ)) = _
    rw [SubmonoidClass.coe_pow, coe_cyclicShiftUnitary]
  simpa [commute_iff_eq, hpow, hinv, mul_assoc] using hc

/-- The finite-dimensional unitary model representation $\pi_{y, \lambda} : \Gamma \to U(d)$
sending $a$ to $\mathrm{diag}((-1)^{y_0}, \dots, (-1)^{y_{d-1}})$ and $t$ to $C_{d, \lambda}$. -/
noncomputable def lampModelRep {d : ℕ} (y : Fin d → Bool) (lam : Circle) :
    SimpleGraph.LamplighterGroup →* unitary (Matrix (Fin d) (Fin d) ℂ) :=
  lampLift (lampSignUnitary y) (cyclicShiftUnitary d lam) (lampSignUnitary_sq y)
    (commute_lampSignUnitary_conj_zpow y lam)

/-- Definitional unfolding of `lampModelRep`. -/
lemma lampModelRep_def {d : ℕ} (y : Fin d → Bool) (lam : Circle) :
    lampModelRep y lam =
      lampLift (lampSignUnitary y) (cyclicShiftUnitary d lam) (lampSignUnitary_sq y)
        (commute_lampSignUnitary_conj_zpow y lam) := by rfl

/-- `lampModelRep y lam` maps `lampGenA` to `lampSignUnitary y`. -/
@[simp] theorem lampModelRep_lampGenA {d : ℕ} (y : Fin d → Bool) (lam : Circle) :
    lampModelRep y lam lampGenA = lampSignUnitary y := lampLift_lampGenA _ _ _ _

/-- `lampModelRep y lam` maps `lampGenT` to `cyclicShiftUnitary d lam`. -/
@[simp] theorem lampModelRep_lampGenT {d : ℕ} (y : Fin d → Bool) (lam : Circle) :
    lampModelRep y lam lampGenT = cyclicShiftUnitary d lam := lampLift_lampGenT _ _ _ _

/-- Matrix evaluation of `lampModelRep y lam` at `lampGenA`. -/
theorem coe_lampModelRep_lampGenA {d : ℕ} (y : Fin d → Bool) (lam : Circle) :
    (lampModelRep y lam lampGenA : Matrix (Fin d) (Fin d) ℂ) = lampSignDiag y := by simp

/-- Matrix evaluation of `lampModelRep y lam` at `lampGenT`. -/
theorem coe_lampModelRep_lampGenT {d : ℕ} (y : Fin d → Bool) (lam : Circle) :
    (lampModelRep y lam lampGenT : Matrix (Fin d) (Fin d) ℂ) = cyclicShiftMatrix d lam := by simp

/-- Matrix evaluation of `lampModelRep y lam` on the $n$-th coordinate lamp flip. -/
theorem coe_lampModelRep_single {d : ℕ} (y : Fin d → Bool) (lam : Circle) (n : ℤ) :
    (lampModelRep y lam
        (RestrictedWreathProduct.single (Multiplicative.ofAdd n)
          (Multiplicative.ofAdd (1 : ZMod 2))) : Matrix (Fin d) (Fin d) ℂ) =
      ((cyclicShiftUnitary d lam ^ n : unitary _) : Matrix (Fin d) (Fin d) ℂ) *
        lampSignDiag y *
        ((cyclicShiftUnitary d lam ^ (-n) : unitary _) : Matrix (Fin d) (Fin d) ℂ) := by
  rw [lampModelRep_def, lampLift_single, ← zpow_neg]; rfl

end ModelRepresentations

end Papers.arxiv_2607_20135
