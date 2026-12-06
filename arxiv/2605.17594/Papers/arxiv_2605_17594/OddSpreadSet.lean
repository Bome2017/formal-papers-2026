module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William M. Kantor, "MUBs from bent
   functions", arXiv:2605.17594, https://arxiv.org/abs/2605.17594. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.RankMetric
public import Mathlib.FieldTheory.Finite.Trace
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Papers.arxiv_2605_17594.OddChar

import PaperLib.LinearAlgebra.Projectivization.PolarSpace
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Odd-Characteristic Trace Mubent Sets and Symmetric Matrix Spread Sets

Formalization of the Section 2 Example and the quadratic spread-set equivalence in Section 2 of
William M. Kantor's preprint *"MUBs from bent functions"* (`arXiv:2605.17594v1`), proved under
standard Lean axioms:

1. **Finite-field trace mubent sets (`traceQuadFun`, `odd_trace_example`,
   `isCompleteMUBSet_traceMUBCollection`)**: for any odd prime $p$ and finite field $F$ over
   $\mathbb{Z}/p\mathbb{Z}$, the family $\{x \mapsto \mathrm{Tr}_{F / \mathbb{Z}_p}(a x^2) \mid
   a \in F\}$ is a mubent set and yields a complete set of MUBs both on
   `EuclideanSpace ℂ (Fin n → ZMod p)` and intrinsically on `EuclideanSpace ℂ F` via
   `Module.Basis.traceDual`.
2. **Symmetric quadratic forms and spread sets (`IsSpreadSet`, `oddQuadFun`,
   `isBentModP_oddQuadFun_iff`, `isMubentSetModP_image_oddQuadFun_iff`)**: for symmetric
   $n \times n$ matrices $M$ over $\mathbb{Z}/p\mathbb{Z}$ ($p$ odd), the quadratic form
   $v \mapsto \frac{1}{2} v M v^{\mathsf{T}}$ is bent if and only if $\det M \ne 0$, and the image
   of a symmetric family $S$ is mubent if and only if $S$ is a spread set, instantiated
   unconditionally via symplectic semifield spread sets.
3. **Separation witnesses**: non-bentness of $0$ and of characteristic-$2$ trace-quadratic maps,
   non-spread matrix pairs, and an explicit $3$-basis partial MUB witness in $\mathbb{C}^4$ from
   $v \mapsto v_0 v_1$ over $\mathbb{Z}/2\mathbb{Z}$.

## Main declarations

* `Papers.arxiv_2605_17594.traceQuadFun`, `Papers.arxiv_2605_17594.isBentModP_traceQuadFun`,
  `Papers.arxiv_2605_17594.isMubentSetModP_range_traceQuadFun`,
  `Papers.arxiv_2605_17594.odd_trace_example`,
  `Papers.arxiv_2605_17594.isCompleteMUBSet_traceMUBCollection`,
  `Papers.arxiv_2605_17594.exists_odd_mubent_and_complete_mub`.
* `Papers.arxiv_2605_17594.IsSpreadSet`, `Papers.arxiv_2605_17594.oddQuadFun`,
  `Papers.arxiv_2605_17594.isBentModP_oddQuadFun_iff`,
  `Papers.arxiv_2605_17594.oddQuadFun_injective_on_isSymm`,
  `Papers.arxiv_2605_17594.isMubentSetModP_image_oddQuadFun_iff`,
  `Papers.arxiv_2605_17594.exists_spreadSet_mubent_and_complete_mub`.
* `Papers.arxiv_2605_17594.not_isBentModP_oddQuadFun_zero`,
  `Papers.arxiv_2605_17594.not_isBentModP_p_two_n_one`,
  `Papers.arxiv_2605_17594.not_isBentModP_traceQuadFun_char_two`,
  `Papers.arxiv_2605_17594.not_isSpreadSet_nonspread_pair_fin_two`,
  `Papers.arxiv_2605_17594.not_isMubentSetModP_image_oddQuadFun_nonspread`,
  `Papers.arxiv_2605_17594.isBentModP_mul_char_two_fin_two`,
  `Papers.arxiv_2605_17594.pairwise_areMutuallyUnbiased_char_two_fin_two`.

## Source correspondence

Corresponds to Section 2 of `arXiv:2605.17594v1`:
* Section 2 Example (lines 551–554): `traceQuadFun`, `isBentModP_traceQuadFun`,
  `isMubentSetModP_range_traceQuadFun`, `odd_trace_example`, `isCompleteMUBSet_traceMUBCollection`.
* Symmetric quadratic forms & spread sets (lines 557–566): `IsSpreadSet`, `oddQuadFun`,
  `isBentModP_oddQuadFun_iff`, `oddQuadFun_injective_on_isSymm`,
  `isMubentSetModP_image_oddQuadFun_iff`, `exists_spreadSet_mubent_and_complete_mub`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_17594

open scoped InnerProductSpace Matrix

section TraceExample

/-! ### 1. Finite-field trace mubent sets and intrinsic trace-duality MUBs -/

private lemma card_fiber_linear_add_const {p n : ℕ} [NeZero p]
    (L : (Fin n → ZMod p) →ₗ[ZMod p] ZMod p) (hL : Function.Surjective L) (c y : ZMod p) :
    (Finset.univ.filter fun v ↦ L v + c = y).card * p = Fintype.card (Fin n → ZMod p) := by
  classical
  let F : ZMod p → Finset (Fin n → ZMod p) := fun z ↦ Finset.univ.filter fun v ↦ L v = z
  have hconst : ∀ z : ZMod p, (F z).card = (F (y - c)).card := fun z ↦ by
    obtain ⟨w₁, hw₁⟩ := hL (y - c)
    obtain ⟨w₂, hw₂⟩ := hL z
    refine Finset.card_bij (fun v _ ↦ v - (w₂ - w₁)) ?_ (fun _ _ _ _ h ↦ sub_left_injective h) ?_
    · intro v hv
      simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      rw [map_sub, map_sub, hv, hw₂, hw₁]
      ring
    · intro v hv
      simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      refine ⟨v + (w₂ - w₁), ?_, add_sub_cancel_right _ _⟩
      rw [map_add, map_sub, hv, hw₂, hw₁]
      ring
  have hsum : Fintype.card (Fin n → ZMod p) = ∑ z : ZMod p, (F z).card := by
    have h1 : (Fintype.card (Fin n → ZMod p) : ℕ) = ∑ _ : Fin n → ZMod p, 1 := by simp
    rw [h1, ← Finset.sum_fiberwise_of_maps_to (g := L) (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    simp [F]
  have hfilt : (Finset.univ.filter fun v ↦ L v + c = y) = F (y - c) := by
    ext v
    simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]
    exact eq_sub_iff_add_eq.symm
  rw [hfilt, hsum]
  simp_rw [hconst]
  rw [Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul, mul_comm]

/-- For a finite field extension $F / \mathbb{Z}/p\mathbb{Z}$ of degree
$n = [F : \mathbb{Z}/p\mathbb{Z}]$ with $\mathbb{Z}/p\mathbb{Z}$-basis
$\alpha : \mathrm{Fin}\,n \to F$, the quadratic trace function associated with $a \in F$ is
$v \mapsto \mathrm{Tr}_{F / \mathbb{Z}/p\mathbb{Z}}(a \cdot (\alpha^{-1}(v))^2)$. -/
@[nolint defsWithUnderscore]
noncomputable def traceQuadFun {p n : ℕ} {F : Type*} [Field F] [Algebra (ZMod p) F]
    (α : Module.Basis (Fin n) (ZMod p) F) (a : F) (v : Fin n → ZMod p) : ZMod p :=
  Algebra.trace (ZMod p) F (a * (α.equivFun.symm v) ^ 2)

/-- Definitional expansion of `traceQuadFun`. -/
lemma traceQuadFun_def {p n : ℕ} {F : Type*} [Field F] [Algebra (ZMod p) F]
    (α : Module.Basis (Fin n) (ZMod p) F) (a : F) :
    traceQuadFun α a = fun v ↦ Algebra.trace (ZMod p) F (a * (α.equivFun.symm v) ^ 2) := by
  rfl

/-- Evaluation of `traceQuadFun` at a coordinate vector $v$. -/
@[simp, grind =]
lemma traceQuadFun_apply {p n : ℕ} {F : Type*} [Field F] [Algebra (ZMod p) F]
    (α : Module.Basis (Fin n) (ZMod p) F) (a : F) (v : Fin n → ZMod p) :
    traceQuadFun α a v = Algebra.trace (ZMod p) F (a * (α.equivFun.symm v) ^ 2) := by
  rfl

/-- `traceQuadFun α 0` is the zero function. -/
@[simp]
lemma traceQuadFun_zero {p n : ℕ} {F : Type*} [Field F] [Algebra (ZMod p) F]
    (α : Module.Basis (Fin n) (ZMod p) F) :
    traceQuadFun α 0 = 0 := by
  ext v
  simp

/-- Difference of two quadratic trace functions is the quadratic trace function of their
difference. -/
lemma traceQuadFun_sub {p n : ℕ} {F : Type*} [Field F] [Algebra (ZMod p) F]
    (α : Module.Basis (Fin n) (ZMod p) F) (a b : F) :
    traceQuadFun α a - traceQuadFun α b = traceQuadFun α (a - b) := by
  ext v
  simp [sub_mul]

/-- Sum of two quadratic trace functions is the quadratic trace function of their sum. -/
lemma traceQuadFun_add {p n : ℕ} {F : Type*} [Field F] [Algebra (ZMod p) F]
    (α : Module.Basis (Fin n) (ZMod p) F) (a b : F) :
    traceQuadFun α a + traceQuadFun α b = traceQuadFun α (a + b) := by
  ext v
  simp [add_mul]

/-- For an odd prime $p$, a finite field $F$ over $\mathbb{Z}/p\mathbb{Z}$, and any $a \ne 0$ in
$F$, the function `traceQuadFun α a` is bent modulo $p$. -/
theorem isBentModP_traceQuadFun {p n : ℕ} [Fact p.Prime] (hp_odd : Odd p)
    {F : Type*} [Field F] [Finite F] [Algebra (ZMod p) F]
    (α : Module.Basis (Fin n) (ZMod p) F) {a : F} (ha : a ≠ 0) :
    IsBentModP p n (traceQuadFun α a) := by
  have : Fintype F := Fintype.ofFinite F
  have h2_unit : IsUnit (2 : ZMod p) := (ZMod.isUnit_iff_coprime 2 p).mpr hp_odd.coprime_two_left
  have h2_ne_zmod : (2 : ZMod p) ≠ 0 := h2_unit.ne_zero
  have h2_ne_F : (2 : F) ≠ 0 := by
    have hinj : Function.Injective (algebraMap (ZMod p) F) := RingHom.injective _
    intro h0
    apply h2_ne_zmod
    apply hinj
    rw [map_ofNat, map_zero, h0]
  rw [isBentModP_iff]
  intro u hu y
  let x : F := α.equivFun.symm u
  have hx : x ≠ 0 := by
    intro hx0
    apply hu
    exact α.equivFun.symm.injective (by simpa [x] using hx0)
  let L : (Fin n → ZMod p) →ₗ[ZMod p] ZMod p :=
    { toFun := fun v ↦ Algebra.trace (ZMod p) F ((2 * a * x) * α.equivFun.symm v)
      map_add' := fun v₁ v₂ ↦ by
        rw [LinearEquiv.map_add, mul_add, map_add]
      map_smul' := fun r v ↦ by
        simp only [RingHom.id_apply, smul_eq_mul, map_smul]
        rw [Algebra.mul_smul_comm, map_smul, smul_eq_mul] }
  have hL_surj : Function.Surjective L := by
    intro r
    obtain ⟨w, hw⟩ := FiniteField.trace_surjective (K := ZMod p) (L := F) r
    have hcoeff : 2 * a * x ≠ 0 := mul_ne_zero (mul_ne_zero h2_ne_F ha) hx
    refine ⟨α.equivFun (w * (2 * a * x)⁻¹), ?_⟩
    dsimp only [L, LinearMap.coe_mk, AddHom.coe_mk]
    rw [LinearEquiv.symm_apply_apply, mul_comm w (2 * a * x)⁻¹, ← mul_assoc,
      mul_inv_cancel₀ hcoeff, one_mul, hw]
  have hdiff : ∀ v : Fin n → ZMod p,
      traceQuadFun α a (v + u) - traceQuadFun α a v =
        L v + Algebra.trace (ZMod p) F (a * x ^ 2) := fun v ↦ by
    simp only [traceQuadFun_apply, L, LinearMap.coe_mk, AddHom.coe_mk]
    rw [← map_sub, ← map_add, LinearEquiv.map_add]
    congr 1
    change a * (α.equivFun.symm v + x) ^ 2 - a * (α.equivFun.symm v) ^ 2 =
      2 * a * x * α.equivFun.symm v + a * x ^ 2
    ring
  simp_rw [hdiff]
  exact card_fiber_linear_add_const L hL_surj _ y

/-- For an odd prime $p$ and finite field $F$ over $\mathbb{Z}/p\mathbb{Z}$, the map
$a \mapsto \mathrm{traceQuadFun}\,\alpha\,a$ is injective. -/
theorem traceQuadFun_injective {p : ℕ} [Fact p.Prime] (hp_odd : Odd p)
    {F : Type*} [Field F] [Finite F] [Algebra (ZMod p) F]
    (α : Module.Basis (Fin (Module.finrank (ZMod p) F)) (ZMod p) F) :
    Function.Injective (traceQuadFun α) := by
  intro a b hab
  by_contra hne
  have hbent := isBentModP_traceQuadFun hp_odd α (sub_ne_zero.mpr hne)
  have hzero : traceQuadFun α (a - b) = 0 := by rw [← traceQuadFun_sub, hab, sub_self]
  exact not_isBentModP_zero (Fact.out : p.Prime).one_lt Module.finrank_pos (hzero ▸ hbent)

/-- **Finite-field trace mubent set**: for any odd prime $p$, finite field $F$ over
$\mathbb{Z}/p\mathbb{Z}$, and basis $\alpha$ of $F$ over $\mathbb{Z}/p\mathbb{Z}$, the family
$\{\mathrm{traceQuadFun}\,\alpha\,a \mid a \in F\}$ is a mubent set modulo $p$. -/
theorem isMubentSetModP_range_traceQuadFun {p : ℕ} [Fact p.Prime] (hp_odd : Odd p)
    {F : Type*} [Field F] [Finite F] [Algebra (ZMod p) F]
    (α : Module.Basis (Fin (Module.finrank (ZMod p) F)) (ZMod p) F) :
    IsMubentSetModP p (Module.finrank (ZMod p) F) (Set.range (traceQuadFun α)) := by
  have : Fintype F := Fintype.ofFinite F
  rw [isMubentSetModP_iff]
  refine ⟨?_, ?_⟩
  · rw [Set.ncard_range_of_injective (traceQuadFun_injective hp_odd α), Nat.card_eq_fintype_card,
      Module.card_eq_pow_finrank (K := ZMod p) (V := F), Fintype.card_fun, Fintype.card_fin]
  · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ hne
    rw [traceQuadFun_sub]
    exact isBentModP_traceQuadFun hp_odd α
      (sub_ne_zero.mpr fun h ↦ hne (congrArg (traceQuadFun α) h))

/-- **Finite-field trace MUB construction**: for any odd prime $p$, finite field $F$ over
$\mathbb{Z}/p\mathbb{Z}$, basis $\alpha$, and primitive $p$-th root of unity $\zeta \in \mathbb{C}$,
the trace mubent set yields a complete set of MUBs in `EuclideanSpace ℂ (Fin n → ZMod p)`. -/
theorem odd_trace_example {p : ℕ} [Fact p.Prime] (hp_odd : Odd p)
    {F : Type*} [Field F] [Finite F] [Algebra (ZMod p) F]
    (α : Module.Basis (Fin (Module.finrank (ZMod p) F)) (ZMod p) F)
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ p) :
    QuantumInformation.IsCompleteMUBSet
      (EuclideanSpace ℂ (Fin (Module.finrank (ZMod p) F) → ZMod p))
      (oddMUBCollection p (Module.finrank (ZMod p) F) ζ (Set.range (traceQuadFun α))) :=
  main_bent Module.finrank_pos hζ (isMubentSetModP_range_traceQuadFun hp_odd α)

/-- Standard computational basis $\{e_x \mid x \in F\}$ of `EuclideanSpace ℂ F`. -/
@[nolint defsWithUnderscore]
noncomputable def fieldStdMUBBasis (F : Type*) [DecidableEq F] :
    Set (EuclideanSpace ℂ F) :=
  Set.range fun x : F ↦ EuclideanSpace.single x (1 : ℂ)

/-- Definitional expansion of `fieldStdMUBBasis`. -/
lemma fieldStdMUBBasis_def (F : Type*) [DecidableEq F] :
    fieldStdMUBBasis F = Set.range fun x : F ↦ EuclideanSpace.single x (1 : ℂ) := by rfl

/-- Intrinsic unnormalized finite-field trace-quadratic vector
$e_{a, c} = \sum_{x \in F} \zeta^{\mathrm{Tr}(a x + c x^2)} e_x$ in `EuclideanSpace ℂ F`. -/
@[nolint defsWithUnderscore]
noncomputable def traceBentVec (p : ℕ) (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    [Algebra (ZMod p) F] (ζ : ℂ) (a c : F) : EuclideanSpace ℂ F :=
  ∑ x : F, (ζ ^ (Algebra.trace (ZMod p) F (a * x + c * x ^ 2)).val) •
    EuclideanSpace.single x (1 : ℂ)

/-- Definitional expansion of `traceBentVec`. -/
lemma traceBentVec_def (p : ℕ) (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    [Algebra (ZMod p) F] (ζ : ℂ) (a c : F) :
    traceBentVec p F ζ a c =
      ∑ x : F, (ζ ^ (Algebra.trace (ZMod p) F (a * x + c * x ^ 2)).val) •
        EuclideanSpace.single x (1 : ℂ) := by rfl

/-- Coordinate evaluation of `traceBentVec`. -/
@[simp, grind =]
lemma traceBentVec_apply (p : ℕ) (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    [Algebra (ZMod p) F] (ζ : ℂ) (a c x : F) :
    (traceBentVec p F ζ a c).ofLp x =
      ζ ^ (Algebra.trace (ZMod p) F (a * x + c * x ^ 2)).val := by
  have h1 : (traceBentVec p F ζ a c).ofLp x =
      ⟪EuclideanSpace.single x (1 : ℂ), traceBentVec p F ζ a c⟫_ℂ := by
    rw [EuclideanSpace.inner_single_left, map_one, one_mul]
  rw [h1, traceBentVec_def, inner_sum, Finset.sum_eq_single x]
  · simp [EuclideanSpace.inner_single_left]
  · intro y _ hy
    rw [inner_smul_right, EuclideanSpace.inner_single_left, map_one, one_mul,
      PiLp.single_apply, ite_eq_right_iff.mpr (fun h ↦ (hy h.symm).elim), mul_zero]
  · exact fun h ↦ (h (Finset.mem_univ x)).elim

/-- Intrinsic finite-field trace-quadratic orthonormal basis indexed by $a \in F$ for $c \in F$. -/
@[nolint defsWithUnderscore]
noncomputable def traceBentBasis (p : ℕ) (F : Type*) [Field F] [Fintype F]
    [DecidableEq F] [Algebra (ZMod p) F] (ζ : ℂ) (c : F) : Set (EuclideanSpace ℂ F) :=
  Set.range fun a : F ↦
    (((Real.sqrt (Fintype.card F) : ℝ)⁻¹ : ℝ) : ℂ) • traceBentVec p F ζ a c

/-- Definitional expansion of `traceBentBasis`. -/
lemma traceBentBasis_def (p : ℕ) (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    [Algebra (ZMod p) F] (ζ : ℂ) (c : F) :
    traceBentBasis p F ζ c =
      Set.range fun a : F ↦
        (((Real.sqrt (Fintype.card F) : ℝ)⁻¹ : ℝ) : ℂ) • traceBentVec p F ζ a c := by rfl

/-- Intrinsic finite-field MUB collection on `EuclideanSpace ℂ F`. -/
@[nolint defsWithUnderscore]
noncomputable def traceMUBCollection (p : ℕ) (F : Type*) [Field F] [Fintype F]
    [DecidableEq F] [Algebra (ZMod p) F] (ζ : ℂ) : Set (Set (EuclideanSpace ℂ F)) :=
  insert (fieldStdMUBBasis F) (Set.range (traceBentBasis p F ζ))

/-- Definitional expansion of `traceMUBCollection`. -/
lemma traceMUBCollection_def (p : ℕ) (F : Type*) [Field F] [Fintype F]
    [DecidableEq F] [Algebra (ZMod p) F] (ζ : ℂ) :
    traceMUBCollection p F ζ =
      insert (fieldStdMUBBasis F) (Set.range (traceBentBasis p F ζ)) := by rfl

/-- Intrinsic trace-pairing MUB completeness on `EuclideanSpace ℂ F`: transferring
`odd_trace_example` along a $\mathbb{Z}/p\mathbb{Z}$-basis $\alpha$ and its trace-dual basis
`α.traceDual` shows that `traceMUBCollection p F ζ` is a complete MUB set. -/
theorem isCompleteMUBSet_traceMUBCollection {p : ℕ} [Fact p.Prime] (hp_odd : Odd p)
    (F : Type*) [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod p) F]
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ p) :
    QuantumInformation.IsCompleteMUBSet (EuclideanSpace ℂ F) (traceMUBCollection p F ζ) := by
  set n := Module.finrank (ZMod p) F
  let α : Module.Basis (Fin n) (ZMod p) F :=
    (Module.finBasis (ZMod p) F).reindex (Fintype.equivFinOfCardEq (by simp [n]))
  let β : Module.Basis (Fin n) (ZMod p) F := α.traceDual
  let σ : (Fin n → ZMod p) ≃ F := α.equivFun.toEquiv.symm
  let e : EuclideanSpace ℂ (Fin n → ZMod p) ≃ₗᵢ[ℂ] EuclideanSpace ℂ F :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ σ
  have he_std : e '' stdMUBBasis p n = fieldStdMUBBasis F := by
    ext z
    simp only [Set.mem_image, stdMUBBasis_def, fieldStdMUBBasis_def, Set.mem_range]
    constructor
    · rintro ⟨_, ⟨v, rfl⟩, rfl⟩
      exact ⟨σ v, (EuclideanSpace.piLpCongrLeft_single σ v (1 : ℂ)).symm⟩
    · rintro ⟨x, rfl⟩
      exact ⟨_, ⟨σ.symm x, rfl⟩, by
        rw [EuclideanSpace.piLpCongrLeft_single, Equiv.apply_symm_apply]⟩
  have he_vec : ∀ a c : F,
      e (oddBentVec p n ζ (β.equivFun a) (traceQuadFun α c)) = traceBentVec p F ζ a c := by
    intro a c
    rw [oddBentVec_def, traceBentVec_def, map_sum]
    refine Fintype.sum_equiv σ
      (fun v ↦ e ((ζ ^ (dotProduct (β.equivFun a) v + traceQuadFun α c v).val) •
        EuclideanSpace.single v (1 : ℂ)))
      (fun x ↦ (ζ ^ (Algebra.trace (ZMod p) F (a * x + c * x ^ 2)).val) •
        EuclideanSpace.single x (1 : ℂ)) fun v ↦ ?_
    rw [map_smul, EuclideanSpace.piLpCongrLeft_single]
    congr 2
    have hdot : dotProduct (β.equivFun a) v = Algebra.trace (ZMod p) F (a * σ v) := by
      have hv : ∀ i : Fin n, v i = α.repr (σ v) i := fun i ↦ by
        rw [← Module.Basis.equivFun_apply]
        exact (congr_fun (α.equivFun.apply_symm_apply v) i).symm
      conv_rhs => rw [← α.sum_repr (σ v)]
      simp only [Finset.mul_sum, Algebra.mul_smul_comm, map_sum, map_smul, smul_eq_mul,
        dotProduct, Module.Basis.equivFun_apply, β, Module.Basis.traceDual_repr_apply,
        Algebra.traceForm_apply, hv]
      exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    rw [hdot, traceQuadFun_apply]
    change (Algebra.trace (ZMod p) F (a * σ v) + Algebra.trace (ZMod p) F (c * σ v ^ 2)).val =
      (Algebra.trace (ZMod p) F (a * σ v + c * σ v ^ 2)).val
    rw [← map_add]
  have he_basis : ∀ c : F,
      e '' oddBentBasis p n ζ (traceQuadFun α c) = traceBentBasis p F ζ c := fun c ↦ by
    have hcardF : Fintype.card F = p ^ n := by
      rw [Module.card_eq_pow_finrank (K := ZMod p) (V := F), ZMod.card]
    ext z
    simp only [Set.mem_image, oddBentBasis_def, traceBentBasis_def, Set.mem_range]
    constructor
    · rintro ⟨_, ⟨u, rfl⟩, rfl⟩
      refine ⟨β.equivFun.symm u, ?_⟩
      have hev := congrArg (fun w ↦ (((Real.sqrt (p ^ n : ℕ))⁻¹ : ℝ) : ℂ) • w)
        (he_vec (β.equivFun.symm u) c)
      rw [β.equivFun.apply_symm_apply u] at hev
      rw [map_smul, hcardF]
      exact hev.symm
    · rintro ⟨a, rfl⟩
      refine ⟨_, ⟨β.equivFun a, rfl⟩, ?_⟩
      rw [map_smul, hcardF, he_vec a c]
  have he_coll : (fun M : Set (EuclideanSpace ℂ (Fin n → ZMod p)) ↦ e '' M) ''
      oddMUBCollection p n ζ (Set.range (traceQuadFun α)) = traceMUBCollection p F ζ := by
    ext M
    simp only [Set.mem_image, oddMUBCollection_def, traceMUBCollection_def, Set.mem_insert_iff,
      Set.mem_range]
    constructor
    · rintro ⟨N, rfl | ⟨_, ⟨c, rfl⟩, rfl⟩, rfl⟩
      · exact Or.inl he_std
      · exact Or.inr ⟨c, (he_basis c).symm⟩
    · rintro (rfl | ⟨c, rfl⟩)
      · exact ⟨_, Or.inl rfl, he_std⟩
      · exact ⟨_, Or.inr ⟨_, ⟨c, rfl⟩, rfl⟩, he_basis c⟩
  rw [← he_coll]
  exact (QuantumInformation.IsCompleteMUBSet.map_linearIsometryEquiv e _).mpr
    (odd_trace_example hp_odd α hζ)

/-- Unconditional non-vacuity witness: for every odd prime $p$ and every $n \ge 1$, there exist a
primitive $p$-th root of unity $\zeta$ and a mubent set $\beth$ modulo $p$ yielding a complete set
of MUBs in `EuclideanSpace ℂ (Fin n → ZMod p)`. -/
theorem exists_odd_mubent_and_complete_mub {p n : ℕ} [Fact p.Prime] (hp_odd : Odd p)
    (hn : 1 ≤ n) :
    ∃ (beth : Set ((Fin n → ZMod p) → ZMod p)) (ζ : ℂ),
      IsPrimitiveRoot ζ p ∧ IsMubentSetModP p n beth ∧
        QuantumInformation.IsCompleteMUBSet (EuclideanSpace ℂ (Fin n → ZMod p))
          (oddMUBCollection p n ζ beth) := by
  classical
  obtain ⟨F, _, _, _, hfin⟩ := Projectivization.exists_finiteField_extension_finrank (ZMod p) hn
  subst hfin
  let α : Module.Basis (Fin (Module.finrank (ZMod p) F)) (ZMod p) F :=
    (Module.finBasis (ZMod p) F).reindex (Fintype.equivFinOfCardEq (by simp))
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / p)
  have hζ : IsPrimitiveRoot ζ p := Complex.isPrimitiveRoot_exp p (NeZero.ne p)
  exact ⟨Set.range (traceQuadFun α), ζ, hζ, isMubentSetModP_range_traceQuadFun hp_odd α,
    odd_trace_example hp_odd α hζ⟩

end TraceExample

section QuadraticSpreadSets

/-! ### 2. Quadratic bent functions and symmetric spread sets -/

/-- A *spread set* of $n \times n$ matrices over a finite field $F$ is a set $S$ of cardinality
$|F|^n$ such that every difference $M_1 - M_2$ of distinct elements $M_1, M_2 \in S$ has full
rank $n$. -/
@[nolint defsWithUnderscore]
def IsSpreadSet (F : Type*) [Field F] [Fintype F] (n : ℕ)
    (S : Set (Matrix (Fin n) (Fin n) F)) : Prop :=
  S.ncard = Fintype.card F ^ n ∧ RankMetric.IsConstantRankDistDiffSet n S

/-- Definitional expansion of `IsSpreadSet`. -/
lemma isSpreadSet_def (F : Type*) [Field F] [Fintype F] (n : ℕ)
    (S : Set (Matrix (Fin n) (Fin n) F)) :
    IsSpreadSet F n S =
      (S.ncard = Fintype.card F ^ n ∧ RankMetric.IsConstantRankDistDiffSet n S) := by
  rfl

/-- Unfolding characterization of `IsSpreadSet`. -/
@[simp, grind =]
lemma isSpreadSet_iff (F : Type*) [Field F] [Fintype F] (n : ℕ)
    (S : Set (Matrix (Fin n) (Fin n) F)) :
    IsSpreadSet F n S ↔
      S.ncard = Fintype.card F ^ n ∧ RankMetric.IsConstantRankDistDiffSet n S := by
  rfl

/-- Determinant characterization of `IsSpreadSet`: $|S| = |F|^n$ and $\det(M_1 - M_2) \ne 0$ for
all distinct $M_1, M_2 \in S$. -/
theorem isSpreadSet_iff_det_ne_zero (F : Type*) [Field F] [Fintype F] (n : ℕ)
    (S : Set (Matrix (Fin n) (Fin n) F)) :
    IsSpreadSet F n S ↔
      S.ncard = Fintype.card F ^ n ∧
        ∀ M₁ ∈ S, ∀ M₂ ∈ S, M₁ ≠ M₂ → (M₁ - M₂).det ≠ 0 := by
  have hrank : ∀ M : Matrix (Fin n) (Fin n) F, M.rank = n ↔ M.det ≠ 0 := fun M ↦ by
    constructor
    · intro hr
      have hsurj : Function.Surjective M.mulVecLin :=
        Matrix.mulVec_surjective_iff_rank_eq_card.mpr (by simpa using hr)
      have hinj : Function.Injective M.mulVec := LinearMap.injective_iff_surjective.mpr hsurj
      exact isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det M).mp
        (Matrix.mulVec_injective_iff_isUnit.mp hinj))
    · intro hdet
      simpa using Matrix.rank_of_det_ne_zero hdet
  simp only [isSpreadSet_iff, RankMetric.isConstantRankDistDiffSet_iff, hrank]

/-- The quadratic function $v \mapsto \frac{1}{2} (v \cdot M v)$ on
$\mathrm{Fin}\,n \to \mathbb{Z}/p\mathbb{Z}$ associated with an $n \times n$ matrix $M$. -/
@[nolint defsWithUnderscore]
def oddQuadFun {p n : ℕ} (M : Matrix (Fin n) (Fin n) (ZMod p))
    (v : Fin n → ZMod p) : ZMod p :=
  (2⁻¹ : ZMod p) * dotProduct v (M.mulVec v)

/-- Definitional expansion of `oddQuadFun`. -/
lemma oddQuadFun_def {p n : ℕ} (M : Matrix (Fin n) (Fin n) (ZMod p)) :
    oddQuadFun M = fun v ↦ (2⁻¹ : ZMod p) * dotProduct v (M.mulVec v) := by
  rfl

/-- Evaluation of `oddQuadFun`. -/
@[simp, grind =]
lemma oddQuadFun_apply {p n : ℕ} (M : Matrix (Fin n) (Fin n) (ZMod p))
    (v : Fin n → ZMod p) :
    oddQuadFun M v = (2⁻¹ : ZMod p) * dotProduct v (M.mulVec v) := by
  rfl

/-- `oddQuadFun 0` is the zero function. -/
@[simp]
lemma oddQuadFun_zero (p n : ℕ) : oddQuadFun (0 : Matrix (Fin n) (Fin n) (ZMod p)) = 0 := by
  ext v
  simp

/-- `oddQuadFun` is additive under matrix subtraction. -/
lemma oddQuadFun_sub {p n : ℕ} (M₁ M₂ : Matrix (Fin n) (Fin n) (ZMod p)) :
    oddQuadFun M₁ - oddQuadFun M₂ = oddQuadFun (M₁ - M₂) := by
  ext v
  simp [Matrix.sub_mulVec, dotProduct_sub, mul_sub]

/-- `oddQuadFun` is additive under matrix addition. -/
lemma oddQuadFun_add {p n : ℕ} (M₁ M₂ : Matrix (Fin n) (Fin n) (ZMod p)) :
    oddQuadFun M₁ + oddQuadFun M₂ = oddQuadFun (M₁ + M₂) := by
  ext v
  simp [Matrix.add_mulVec, dotProduct_add, mul_add]

private lemma dotProduct_mulVec_symm {R n : Type*} [CommSemiring R] [Fintype n]
    {M : Matrix n n R} (hM : M.IsSymm) (u v : n → R) :
    dotProduct v (M.mulVec u) = dotProduct u (M.mulVec v) := by
  rw [Matrix.dotProduct_mulVec]
  conv_lhs => rw [← hM.eq]
  rw [Matrix.vecMul_transpose, dotProduct_comm]

private lemma oddQuadFun_add_sub_self {p n : ℕ} [Fact p.Prime] (hp_odd : Odd p)
    {M : Matrix (Fin n) (Fin n) (ZMod p)} (hM : M.IsSymm) (u v : Fin n → ZMod p) :
    oddQuadFun M (v + u) - oddQuadFun M v = dotProduct (M.mulVec u) v + oddQuadFun M u := by
  have h2_unit : IsUnit (2 : ZMod p) := (ZMod.isUnit_iff_coprime 2 p).mpr hp_odd.coprime_two_left
  have h2_inv : (2⁻¹ : ZMod p) * 2 = 1 := inv_mul_cancel₀ h2_unit.ne_zero
  simp only [oddQuadFun_apply, Matrix.mulVec_add, add_dotProduct, dotProduct_add]
  rw [dotProduct_mulVec_symm hM v u, dotProduct_comm (M.mulVec u) v]
  calc (2⁻¹ : ZMod p) *
        (dotProduct v (M.mulVec v) + dotProduct v (M.mulVec u) +
          (dotProduct v (M.mulVec u) + dotProduct u (M.mulVec u))) -
        (2⁻¹ : ZMod p) * dotProduct v (M.mulVec v)
      = ((2⁻¹ : ZMod p) * 2) * dotProduct v (M.mulVec u) +
          (2⁻¹ : ZMod p) * dotProduct u (M.mulVec u) := by ring
    _ = dotProduct v (M.mulVec u) + (2⁻¹ : ZMod p) * dotProduct u (M.mulVec u) := by
          rw [h2_inv, one_mul]

/-- For an odd prime $p$ and symmetric matrix $M \in M_n(\mathbb{Z}/p\mathbb{Z})$, the quadratic
function `oddQuadFun M` is bent modulo $p$ if and only if $\det M \ne 0$. -/
theorem isBentModP_oddQuadFun_iff {p n : ℕ} [Fact p.Prime] (hp_odd : Odd p)
    {M : Matrix (Fin n) (Fin n) (ZMod p)} (hM : M.IsSymm) :
    IsBentModP p n (oddQuadFun M) ↔ M.det ≠ 0 := by
  rw [isBentModP_iff]
  constructor
  · intro hbent
    have hinj : Function.Injective M.mulVec := by
      change Function.Injective M.mulVecLin
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro u hu
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hu
      by_contra hu0
      have hcard := hbent u hu0 (oddQuadFun M u + 1)
      have hfilt : (Finset.univ.filter fun v ↦
          oddQuadFun M (v + u) - oddQuadFun M v = oddQuadFun M u + 1) = ∅ := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        rw [oddQuadFun_add_sub_self hp_odd hM, hu, zero_dotProduct, zero_add]
        intro h
        have h01 : (0 : ZMod p) = 1 := by linear_combination h
        exact zero_ne_one h01
      rw [hfilt, Finset.card_empty, zero_mul, Fintype.card_fun, ZMod.card, Fintype.card_fin]
        at hcard
      have hpos : 0 < p ^ n := pow_pos (Fact.out : p.Prime).pos n
      omega
    exact isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det M).mp
      (Matrix.mulVec_injective_iff_isUnit.mp hinj))
  · intro hdet u hu y
    have hinj : Function.Injective M.mulVec :=
      Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det M).mpr
        (isUnit_iff_ne_zero.mpr hdet))
    have hMu : M.mulVec u ≠ 0 := fun h ↦ hu (hinj (by simpa using h))
    obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin n, M.mulVec u i₀ ≠ 0 := by
      by_contra h
      push Not at h
      exact hMu (funext h)
    let L : (Fin n → ZMod p) →ₗ[ZMod p] ZMod p :=
      { toFun := fun v ↦ dotProduct (M.mulVec u) v
        map_add' := fun v₁ v₂ ↦ dotProduct_add _ _ _
        map_smul' := fun r v ↦ dotProduct_smul _ _ _ }
    have hL_surj : Function.Surjective L := fun r ↦ by
      refine ⟨Pi.single i₀ (r * (M.mulVec u i₀)⁻¹), ?_⟩
      simp [L, dotProduct_single, mul_left_comm, hi₀]
    simp_rw [oddQuadFun_add_sub_self hp_odd hM]
    exact card_fiber_linear_add_const L hL_surj _ y

/-- For an odd prime $p$, the map $M \mapsto \mathrm{oddQuadFun}\,M$ is injective on symmetric
$n \times n$ matrices over $\mathbb{Z}/p\mathbb{Z}$. -/
theorem oddQuadFun_injective_on_isSymm {p n : ℕ} [Fact p.Prime] (hp_odd : Odd p)
    {M₁ M₂ : Matrix (Fin n) (Fin n) (ZMod p)} (h₁ : M₁.IsSymm) (h₂ : M₂.IsSymm)
    (heq : oddQuadFun M₁ = oddQuadFun M₂) : M₁ = M₂ := by
  classical
  have hsub_symm : (M₁ - M₂).IsSymm := h₁.sub h₂
  have hsub_zero : oddQuadFun (M₁ - M₂) = 0 := by
    rw [← oddQuadFun_sub, heq, sub_self]
  suffices hzero : M₁ - M₂ = 0 from sub_eq_zero.mp hzero
  ext i j
  have hpol := oddQuadFun_add_sub_self hp_odd hsub_symm
    (Pi.single j (1 : ZMod p)) (Pi.single i (1 : ZMod p))
  rw [hsub_zero, Pi.zero_apply, Pi.zero_apply, Pi.zero_apply, sub_zero, add_zero,
    dotProduct_single, mul_one, Matrix.mulVec_single_one, Matrix.col_apply] at hpol
  simpa using hpol.symm

/-- For an odd prime $p$ and a set $S$ of symmetric $n \times n$ matrices over
$\mathbb{Z}/p\mathbb{Z}$, the quadratic family `oddQuadFun '' S` is a mubent set if and only if
$S$ is a spread set. -/
theorem isMubentSetModP_image_oddQuadFun_iff {p n : ℕ} [Fact p.Prime] (hp_odd : Odd p)
    {S : Set (Matrix (Fin n) (Fin n) (ZMod p))} (hS : ∀ M ∈ S, M.IsSymm) :
    IsMubentSetModP p n (oddQuadFun '' S) ↔ IsSpreadSet (ZMod p) n S := by
  have hinj : S.InjOn oddQuadFun := fun M₁ hM₁ M₂ hM₂ heq ↦
    oddQuadFun_injective_on_isSymm hp_odd (hS M₁ hM₁) (hS M₂ hM₂) heq
  rw [isMubentSetModP_iff, isSpreadSet_iff_det_ne_zero,
    hinj.ncard_image, Fintype.card_fun, Fintype.card_fin]
  refine and_congr Iff.rfl ?_
  constructor
  · intro hpair M₁ hM₁ M₂ hM₂ hne
    have hBne : oddQuadFun M₁ ≠ oddQuadFun M₂ := fun h ↦ hne (hinj hM₁ hM₂ h)
    have hbent := hpair (Set.mem_image_of_mem _ hM₁) (Set.mem_image_of_mem _ hM₂) hBne
    dsimp only at hbent
    rw [oddQuadFun_sub] at hbent
    exact (isBentModP_oddQuadFun_iff hp_odd ((hS M₁ hM₁).sub (hS M₂ hM₂))).mp hbent
  · rintro hdet _ ⟨M₁, hM₁, rfl⟩ _ ⟨M₂, hM₂, rfl⟩ hne
    have hMne : M₁ ≠ M₂ := fun h ↦ hne (congrArg oddQuadFun h)
    rw [oddQuadFun_sub]
    exact (isBentModP_oddQuadFun_iff hp_odd ((hS M₁ hM₁).sub (hS M₂ hM₂))).mpr
      (hdet M₁ hM₁ M₂ hM₂ hMne)

/-- Unconditional spread-set construction of a mubent set and complete MUB set for every odd
prime $p$ and $n \ge 1$, instantiating `Projectivization.exists_symplectic_semifield_spreadSet`. -/
theorem exists_spreadSet_mubent_and_complete_mub {p n : ℕ} [Fact p.Prime] (hp_odd : Odd p)
    (hn : 1 ≤ n) :
    ∃ (S : Set (Matrix (Fin n) (Fin n) (ZMod p))) (ζ : ℂ),
      (∀ M ∈ S, M.IsSymm) ∧ IsSpreadSet (ZMod p) n S ∧
        IsPrimitiveRoot ζ p ∧ IsMubentSetModP p n (oddQuadFun '' S) ∧
        QuantumInformation.IsCompleteMUBSet (EuclideanSpace ℂ (Fin n → ZMod p))
          (oddMUBCollection p n ζ (oddQuadFun '' S)) := by
  obtain ⟨U, hUsymm, hUps, hUcard⟩ := Projectivization.exists_symplectic_semifield_spreadSet
    (ZMod p) hn
  have hS : IsSpreadSet (ZMod p) n (U : Set (Matrix (Fin n) (Fin n) (ZMod p))) := by
    rw [isSpreadSet_iff]
    refine ⟨hUcard, ?_⟩
    simpa only [RankMetric.isConstantRankDistDiffSet_iff, Fintype.card_fin] using hUps.1
  have hmubent : IsMubentSetModP p n (oddQuadFun '' (U : Set _)) :=
    (isMubentSetModP_image_oddQuadFun_iff hp_odd hUsymm).mpr hS
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / p)
  have hζ : IsPrimitiveRoot ζ p := Complex.isPrimitiveRoot_exp p (NeZero.ne p)
  exact ⟨(U : Set _), ζ, hUsymm, hS, hζ, hmubent, main_bent hn hζ hmubent⟩

end QuadraticSpreadSets

section Witnesses

/-! ### 3. Positive and negative separation witnesses -/

/-- Negative witness: for an odd prime $p$, the zero quadratic form `oddQuadFun 0` is not bent
modulo $p$ when $n \ge 1$. -/
theorem not_isBentModP_oddQuadFun_zero {p n : ℕ} [Fact p.Prime] (hn : 1 ≤ n) :
    ¬ IsBentModP p n (oddQuadFun (0 : Matrix (Fin n) (Fin n) (ZMod p))) := by
  rw [oddQuadFun_zero]
  exact not_isBentModP_zero (Fact.out : p.Prime).one_lt hn

/-- Negative witness in characteristic $2$: no function
$(\mathrm{Fin}\,1 \to \mathbb{Z}/2\mathbb{Z}) \to \mathbb{Z}/2\mathbb{Z}$ is bent modulo $2$. -/
theorem not_isBentModP_p_two_n_one (B : (Fin 1 → ZMod 2) → ZMod 2) :
    ¬ IsBentModP 2 1 B := by
  rw [isBentModP_iff]
  intro h
  let u : Fin 1 → ZMod 2 := fun _ ↦ 1
  have hu : u ≠ 0 := by
    intro h0
    have := congr_fun h0 0
    simp [u] at this
  have hval0 : ∀ v : Fin 1 → ZMod 2, B (v + u) - B v = B u - B 0 := fun v ↦ by
    have hv : v = 0 ∨ v = u := by
      rcases eq_or_ne (v 0) 0 with hv0 | hv1
      · left; ext i; fin_cases i; exact hv0
      · right; ext i; fin_cases i
        have h2 : ∀ z : ZMod 2, z ≠ 0 → z = 1 := by decide
        exact h2 (v 0) hv1
    rcases hv with rfl | rfl
    · simp
    · have huu : u + u = 0 := by
        ext i
        change (1 : ZMod 2) + 1 = 0
        decide
      rw [huu]
      have hchar : (B u - B 0) + (B u - B 0) = 0 := by
        rw [← two_mul, show (2 : ZMod 2) = 0 from rfl, zero_mul]
      linear_combination -hchar
  let y : ZMod 2 := B u - B 0 + 1
  have hcard := h u hu y
  have hfilt : (Finset.univ.filter fun v ↦ B (v + u) - B v = y) = ∅ := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
      hval0 v, y]
    intro h1
    have : (0 : ZMod 2) = 1 := by linear_combination h1
    revert this
    decide
  rw [hfilt, Finset.card_empty, zero_mul] at hcard
  revert hcard
  decide

/-- Negative witness in characteristic $2$: `traceQuadFun α a` fails to be bent modulo $2$ when
$\dim_{\mathbb{Z}/2\mathbb{Z}} F \ge 1$. -/
theorem not_isBentModP_traceQuadFun_char_two
    {F : Type*} [Field F] [Finite F] [Algebra (ZMod 2) F]
    (α : Module.Basis (Fin (Module.finrank (ZMod 2) F)) (ZMod 2) F) (a : F) :
    ¬ IsBentModP 2 (Module.finrank (ZMod 2) F) (traceQuadFun α a) := by
  have : Fintype F := Fintype.ofFinite F
  rw [isBentModP_iff]
  intro h
  have hn : 1 ≤ Module.finrank (ZMod 2) F := Module.finrank_pos
  let i₀ : Fin (Module.finrank (ZMod 2) F) := ⟨0, hn⟩
  let u : Fin (Module.finrank (ZMod 2) F) → ZMod 2 := Pi.single i₀ 1
  have hu : u ≠ 0 := by
    intro h0
    have hi := congr_fun h0 i₀
    simp [u] at hi
  let x : F := α.equivFun.symm u
  have h2F : (2 : F) = 0 := by
    have h2 : (2 : ZMod 2) = 0 := rfl
    simpa only [map_ofNat, map_zero] using congrArg (algebraMap (ZMod 2) F) h2
  have hconst : ∀ v : Fin (Module.finrank (ZMod 2) F) → ZMod 2,
      traceQuadFun α a (v + u) - traceQuadFun α a v =
        Algebra.trace (ZMod 2) F (a * x ^ 2) := fun v ↦ by
    simp only [traceQuadFun_apply, map_add, ← map_sub]
    congr 1
    have hid : a * (α.equivFun.symm v + x) ^ 2 - a * (α.equivFun.symm v) ^ 2 =
        2 * a * x * α.equivFun.symm v + a * x ^ 2 := by ring
    change a * (α.equivFun.symm v + x) ^ 2 - a * (α.equivFun.symm v) ^ 2 = a * x ^ 2
    rw [hid, h2F, zero_mul, zero_mul, zero_mul, zero_add]
  have hcard := h u hu (Algebra.trace (ZMod 2) F (a * x ^ 2) + 1)
  have hfilt : (Finset.univ.filter fun v ↦
      traceQuadFun α a (v + u) - traceQuadFun α a v =
        Algebra.trace (ZMod 2) F (a * x ^ 2) + 1) = ∅ := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
      hconst v]
    intro h01
    have : (0 : ZMod 2) = 1 := by linear_combination h01
    revert this
    decide
  rw [hfilt, Finset.card_empty, zero_mul, Fintype.card_fun, ZMod.card, Fintype.card_fin] at hcard
  have hpos : 0 < 2 ^ Module.finrank (ZMod 2) F := pow_pos (by omega) _
  omega

/-- Negative witness: `{0, Matrix.single 0 0 1}` is a pair of symmetric $2 \times 2$ matrices
over $\mathbb{Z}/p\mathbb{Z}$ that is not a spread set (for any prime $p$). -/
theorem not_isSpreadSet_nonspread_pair_fin_two (p : ℕ) [Fact p.Prime] :
    ¬ IsSpreadSet (ZMod p) 2
      ({0, Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ZMod p)} :
        Set (Matrix (Fin 2) (Fin 2) (ZMod p))) := by
  rw [isSpreadSet_iff_det_ne_zero]
  rintro ⟨_, hdet⟩
  have hne : (0 : Matrix (Fin 2) (Fin 2) (ZMod p)) ≠
      Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ZMod p) := fun h ↦ by
    simpa using congr_fun (congr_fun h 0) 0
  apply hdet 0 (by simp) _ (by simp) hne
  simp [Matrix.det_fin_two]

/-- Negative witness: for an odd prime $p$, the quadratic image of `{0, Matrix.single 0 0 1}` is
not a mubent set modulo $p$. -/
theorem not_isMubentSetModP_image_oddQuadFun_nonspread (p : ℕ) [Fact p.Prime] (hp_odd : Odd p) :
    ¬ IsMubentSetModP p 2
      (oddQuadFun '' ({0, Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ZMod p)} :
        Set (Matrix (Fin 2) (Fin 2) (ZMod p)))) := by
  have hsymm : ∀ M ∈ ({0, Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ZMod p)} :
      Set (Matrix (Fin 2) (Fin 2) (ZMod p))), M.IsSymm := by
    rintro M (rfl | rfl)
    · exact Matrix.isSymm_zero
    · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.single]
  rw [isMubentSetModP_image_oddQuadFun_iff hp_odd hsymm]
  exact not_isSpreadSet_nonspread_pair_fin_two p

/-- Positive characteristic-2 witness (partial MUB family): on `Fin 2 → ZMod 2`, the function
$B(v) = v_0 v_1$ is bent modulo $2$, and the pair $S = \{0, B\}$ yields $2 + 1 = 3$ pairwise
mutually unbiased orthonormal bases in `EuclideanSpace ℂ (Fin 2 → ZMod 2)` via $\zeta = -1$. -/
theorem isBentModP_mul_char_two_fin_two :
    IsBentModP 2 2 (fun v : Fin 2 → ZMod 2 ↦ v 0 * v 1) := by
  rw [isBentModP_iff]; decide

/-- Explicit $3$-element pairwise mutually unbiased basis family in $\mathbb{C}^4$ obtained from
the bent function $v \mapsto v_0 v_1$ on $(\mathbb{Z}/2\mathbb{Z})^2$ with $\zeta = -1$. -/
theorem pairwise_areMutuallyUnbiased_char_two_fin_two :
    let B : (Fin 2 → ZMod 2) → ZMod 2 := fun v ↦ v 0 * v 1
    let S : Set ((Fin 2 → ZMod 2) → ZMod 2) := {0, B}
    (∀ M ∈ oddMUBCollection 2 2 (-1) S,
      QuantumInformation.IsOrthonormalBasisSet (EuclideanSpace ℂ (Fin 2 → ZMod 2)) M) ∧
      (oddMUBCollection 2 2 (-1) S).Pairwise
        (QuantumInformation.AreMutuallyUnbiased (EuclideanSpace ℂ (Fin 2 → ZMod 2))) ∧
      (oddMUBCollection 2 2 (-1) S).ncard = 3 := by
  intro B S
  have hζ : IsPrimitiveRoot (-1 : ℂ) 2 := by
    rw [IsPrimitiveRoot.iff_def]
    refine ⟨by norm_num, fun l hl ↦ ?_⟩
    rcases Nat.even_or_odd l with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨k, by ring⟩
    · rw [pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one] at hl; norm_num at hl
  have h0B : (0 : (Fin 2 → ZMod 2) → ZMod 2) ≠ B := fun h ↦ by
    simpa [B] using congr_fun h (fun _ ↦ 1)
  have hS : S.Pairwise (fun B₁ B₂ ↦ IsBentModP 2 2 (B₁ - B₂)) := by
    rintro B₁ (rfl | rfl) B₂ (rfl | rfl) hne
    · exact (hne rfl).elim
    · rw [zero_sub]; exact isBentModP_mul_char_two_fin_two.neg
    · rw [sub_zero]; exact isBentModP_mul_char_two_fin_two
    · exact (hne rfl).elim
  obtain ⟨hb, hp, hcard⟩ :=
    pairwise_areMutuallyUnbiased_oddMUBCollection (p := 2) (n := 2) (by decide) (by decide) hζ hS
  rw [Set.ncard_pair h0B] at hcard
  exact ⟨hb, hp, hcard⟩

end Witnesses

end Papers.arxiv_2605_17594
