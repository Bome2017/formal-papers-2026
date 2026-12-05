module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Kalmanovich, Gabriel Nivasch,
   "All-even sets in $\mathbb{R}^2$ and $\mathbb{R}^3$", arXiv:2610.38864 (v1),
   https://arxiv.org/abs/2610.38864. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Euclidean.AllEven.Defs
public import Papers.arxiv_2610_38864.Constructions.Cyclotomic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.MonoidAlgebra.Defs
public import Mathlib.Algebra.MonoidAlgebra.MapDomain
public import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
public import Mathlib.Data.ZMod.Basic

import PaperLib.Geometry.Euclidean.AllEven.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Nat.Prime.Basic

/-!
# Six-Line Exclusion for the Regular Hexagon via Real-Exponent Polynomials

Formalization of Section 8.2 of Kalmanovich and Nivasch,
*"All-even sets in $\mathbb{R}^2$ and $\mathbb{R}^3$"* (`arXiv:2610.38864v1`,
`AE_paper_v4.tex`, lines 958–997), verified under standard Lean
axioms on canonical `EuclideanGeometry` and `AddMonoidAlgebra` carriers:

* **Real-exponent polynomials $\mathbb{F}_2[\mathbb{R}]$** (`L969–977`): `RealExpPolyF2`,
  integral domain structure `isDomain_realExpPolyF2`, characteristic-two identities
  `add_self_eq_zero_realExpPolyF2` and `add_eq_zero_iff_eq_realExpPolyF2`, the finite-support
  encoding `polyOfFinset`, the exponent-negation involution `starPoly`, and the exponent-scaling
  endomorphisms `scalePoly` with injectivity `scalePoly_injective`.
* **Sub-direction pair-count polynomial identity** (`L978–984`): `subdirectionPairs` and
  `subdirection_poly_sum_eq_zero` for line-all-even spatial configurations supported on vertical
  lines above planar point sets with no three points collinear.
* **Regular hexagon exclusion** (`L986–997`): specialization to `regGonPt 6` along three planar
  sub-directions yielding equations (4)–(6), domain cancellation, and the exclusion theorems
  `not_isLineAllEven_regGonSix_fibers` and `not_isLineAllEven_biUnion_liftPoint_regGon_six`.
-/

public section

open scoped LinearAlgebra.Projectivization

namespace Papers.arxiv_2610_38864

open EuclideanGeometry

/-! ### Real-Exponent Polynomials over $\mathbb{F}_2$ -/

section RealExpPolyF2

/-- The ring $\mathbb{F}_2[\mathbb{R}]$ of real-exponent polynomials with coefficients in
$\mathbb{Z}/2\mathbb{Z}$. -/
abbrev RealExpPolyF2 : Type := AddMonoidAlgebra (ZMod 2) ℝ

/-- The ring $\mathbb{F}_2[\mathbb{R}]$ of real-exponent polynomials over $\mathbb{F}_2$ is an
integral domain. -/
theorem isDomain_realExpPolyF2 : IsDomain RealExpPolyF2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  infer_instance

/-- Left multiplicative cancellation of nonzero elements in $\mathbb{F}_2[\mathbb{R}]$. -/
theorem mul_left_cancel_realExpPolyF2 {F G H : RealExpPolyF2} (hF : F ≠ 0)
    (h : F * G = F * H) : G = H := by
  have : IsDomain RealExpPolyF2 := isDomain_realExpPolyF2
  exact mul_left_cancel₀ hF h

/-- Every real-exponent polynomial over $\mathbb{F}_2$ satisfies $F + F = 0$. -/
@[simp]
theorem add_self_eq_zero_realExpPolyF2 (F : RealExpPolyF2) : F + F = 0 := by
  ext s
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply,
    AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply]
  exact (by decide : ∀ x : ZMod 2, x + x = 0) (F.coeff s)

/-- In $\mathbb{F}_2[\mathbb{R}]$, the sum of two polynomials vanishes if and only if they are
equal. -/
theorem add_eq_zero_iff_eq_realExpPolyF2 {F G : RealExpPolyF2} : F + G = 0 ↔ F = G := by
  constructor
  · intro h
    calc F = F + (G + G) := by rw [add_self_eq_zero_realExpPolyF2, add_zero]
      _ = (F + G) + G := (add_assoc F G G).symm
      _ = G := by rw [h, zero_add]
  · rintro rfl
    exact add_self_eq_zero_realExpPolyF2 F

private theorem realExpPolyF2_coeff_sum {α : Type*} (S : Finset α)
    (f : α → RealExpPolyF2) (s : ℝ) :
    (∑ x ∈ S, f x).coeff s = ∑ x ∈ S, (f x).coeff s := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, AddMonoidAlgebra.coeff_add,
      Finsupp.coe_add, Pi.add_apply, ih]

/-- The real-exponent polynomial $F_T(X) = \sum_{z \in T} X^z \in \mathbb{F}_2[\mathbb{R}]$
encoding a finite set $T \subset \mathbb{R}$ of vertical coordinates. -/
noncomputable def polyOfFinset (T : Finset ℝ) : RealExpPolyF2 :=
  ∑ z ∈ T, AddMonoidAlgebra.single z 1

/-- Definitional unfolding of `polyOfFinset`. -/
theorem polyOfFinset_def (T : Finset ℝ) :
    polyOfFinset T = ∑ z ∈ T, AddMonoidAlgebra.single z 1 := by
  rfl

/-- The coefficient of $X^x$ in `polyOfFinset T` is $1$ if $x \in T$ and $0$ otherwise. -/
@[simp]
theorem polyOfFinset_apply (T : Finset ℝ) (x : ℝ) :
    (polyOfFinset T).coeff x = by classical exact if x ∈ T then 1 else 0 := by
  classical
  rw [polyOfFinset_def, realExpPolyF2_coeff_sum]
  simp [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]

/-- A nonempty finite set of real exponents encodes a nonzero polynomial in
$\mathbb{F}_2[\mathbb{R}]$. -/
theorem polyOfFinset_ne_zero {T : Finset ℝ} (hT : T.Nonempty) : polyOfFinset T ≠ 0 := by
  classical
  rcases hT with ⟨z, hz⟩
  intro h0
  have hc : (polyOfFinset T).coeff z = (0 : RealExpPolyF2).coeff z := congrArg (·.coeff z) h0
  simp [hz] at hc

/-- The involution $F \mapsto F^*$ on $\mathbb{F}_2[\mathbb{R}]$ sending $X^z \mapsto X^{-z}$. -/
noncomputable def starPoly : RealExpPolyF2 →+* RealExpPolyF2 :=
  AddMonoidAlgebra.mapDomainRingHom (ZMod 2) (AddMonoidHom.mk' Neg.neg neg_add)

/-- Definitional unfolding of `starPoly`. -/
theorem starPoly_def :
    starPoly = AddMonoidAlgebra.mapDomainRingHom (ZMod 2) (AddMonoidHom.mk' Neg.neg neg_add) := by
  rfl

@[simp]
theorem starPoly_single (z : ℝ) (a : ZMod 2) :
    starPoly (AddMonoidAlgebra.single z a) = AddMonoidAlgebra.single (-z) a := by
  simp [starPoly_def]

/-- The map `starPoly` is an involution on $\mathbb{F}_2[\mathbb{R}]$. -/
theorem starPoly_involutive : Function.Involutive starPoly := by
  have hcomp : starPoly.comp starPoly = RingHom.id RealExpPolyF2 := by
    ext a
    · simp
    · simp
  intro F
  exact congrArg (fun φ : RealExpPolyF2 →+* RealExpPolyF2 ↦ φ F) hcomp

@[simp]
theorem starPoly_starPoly (F : RealExpPolyF2) : starPoly (starPoly F) = F :=
  starPoly_involutive F

/-- The involution `starPoly` preserves nonzeroness. -/
theorem starPoly_ne_zero {F : RealExpPolyF2} (hF : F ≠ 0) : starPoly F ≠ 0 := by
  intro h0
  apply hF
  calc F = starPoly (starPoly F) := (starPoly_involutive F).symm
    _ = starPoly 0 := by rw [h0]
    _ = 0 := map_zero starPoly

/-- The exponent-scaling ring endomorphism $D_c : \mathbb{F}_2[\mathbb{R}] \to
\mathbb{F}_2[\mathbb{R}]$ sending $X^z \mapsto X^{c z}$. -/
noncomputable def scalePoly (c : ℝ) : RealExpPolyF2 →+* RealExpPolyF2 :=
  AddMonoidAlgebra.mapDomainRingHom (ZMod 2) (AddMonoidHom.mk' (fun z : ℝ ↦ c * z) (mul_add c))

/-- Definitional unfolding of `scalePoly`. -/
theorem scalePoly_def (c : ℝ) :
    scalePoly c =
      AddMonoidAlgebra.mapDomainRingHom (ZMod 2)
        (AddMonoidHom.mk' (fun z : ℝ ↦ c * z) (mul_add c)) := by
  rfl

@[simp]
theorem scalePoly_single (c z : ℝ) (a : ZMod 2) :
    scalePoly c (AddMonoidAlgebra.single z a) = AddMonoidAlgebra.single (c * z) a := by
  simp [scalePoly_def]

/-- Scaling exponents by $1$ is the identity ring homomorphism on $\mathbb{F}_2[\mathbb{R}]$. -/
@[simp]
theorem scalePoly_one : scalePoly 1 = RingHom.id RealExpPolyF2 := by
  ext a
  · simp
  · simp

/-- Composition of exponent-scaling ring endomorphisms multiplies the scaling factors. -/
theorem scalePoly_comp (c₁ c₂ : ℝ) :
    (scalePoly c₁).comp (scalePoly c₂) = scalePoly (c₁ * c₂) := by
  ext a
  · simp
  · simp [mul_assoc]

@[simp]
theorem scalePoly_scalePoly (c₁ c₂ : ℝ) (F : RealExpPolyF2) :
    scalePoly c₁ (scalePoly c₂ F) = scalePoly (c₁ * c₂) F :=
  congrArg (fun φ : RealExpPolyF2 →+* RealExpPolyF2 ↦ φ F) (scalePoly_comp c₁ c₂)

/-- For every nonzero real scalar $c \ne 0$, the exponent-scaling map `scalePoly c` is
injective. -/
theorem scalePoly_injective {c : ℝ} (hc : c ≠ 0) : Function.Injective (scalePoly c) := by
  intro F G h
  have h' : scalePoly c⁻¹ (scalePoly c F) = scalePoly c⁻¹ (scalePoly c G) :=
    congrArg (scalePoly c⁻¹) h
  simpa [inv_mul_cancel₀ hc] using h'

end RealExpPolyF2

/-! ### Sub-Direction Pair-Count Polynomial Identity -/

section SubdirectionIdentity

/-- The set $J_u$ of ordered pairs of distinct indices $(p, q)$ whose planar displacement
$\mathrm{pts}\,q - \mathrm{pts}\,p$ is a positive scalar multiple of $u$. -/
noncomputable def subdirectionPairs {ι : Type*} [Fintype ι]
    (pts : ι → EuclideanSpace ℝ (Fin 2)) (u : EuclideanSpace ℝ (Fin 2)) : Finset (ι × ι) := by
  classical
  exact (Finset.univ : Finset (ι × ι)).filter fun pq ↦
    pq.1 ≠ pq.2 ∧ ∃ t : ℝ, 0 < t ∧ pts pq.2 - pts pq.1 = t • u

/-- Definitional unfolding of `subdirectionPairs`. -/
theorem subdirectionPairs_def {ι : Type*} [Fintype ι]
    (pts : ι → EuclideanSpace ℝ (Fin 2)) (u : EuclideanSpace ℝ (Fin 2)) :
    subdirectionPairs pts u = by
      classical
      exact (Finset.univ : Finset (ι × ι)).filter fun pq ↦
        pq.1 ≠ pq.2 ∧ ∃ t : ℝ, 0 < t ∧ pts pq.2 - pts pq.1 = t • u := by
  rfl

@[simp]
theorem mem_subdirectionPairs_iff {ι : Type*} [Fintype ι]
    {pts : ι → EuclideanSpace ℝ (Fin 2)} {u : EuclideanSpace ℝ (Fin 2)} {pq : ι × ι} :
    pq ∈ subdirectionPairs pts u ↔
      pq.1 ≠ pq.2 ∧ ∃ t : ℝ, 0 < t ∧ pts pq.2 - pts pq.1 = t • u := by
  classical
  simp [subdirectionPairs_def]

private theorem liftPoint_sub (a₁ a₂ : EuclideanSpace ℝ (Fin 2)) (z₁ z₂ : ℝ) :
    liftPoint a₂ z₂ - liftPoint a₁ z₁ = liftPoint (a₂ - a₁) (z₂ - z₁) := by
  ext idx
  fin_cases idx <;> simp [liftPoint_def]

private theorem liftPoint_smul (c : ℝ) (a : EuclideanSpace ℝ (Fin 2)) (z : ℝ) :
    c • liftPoint a z = liftPoint (c • a) (c * z) := by
  ext idx
  fin_cases idx <;> simp [liftPoint_def]

private theorem liftPoint_ne_zero_of_planar {u₀ : EuclideanSpace ℝ (Fin 2)} (hu₀ : u₀ ≠ 0)
    (s : ℝ) : liftPoint u₀ s ≠ 0 := by
  intro h0
  apply hu₀
  ext idx
  fin_cases idx
  · simpa [liftPoint_apply_zero] using congrArg (· 0) h0
  · simpa [liftPoint_apply_one] using congrArg (· 1) h0

private theorem mkQ_liftPoint_eq_iff (u₀ : EuclideanSpace ℝ (Fin 2)) (hu₀ : u₀ ≠ 0) (s : ℝ)
    (a₁ a₂ : EuclideanSpace ℝ (Fin 2)) (z₁ z₂ : ℝ) :
    (Projectivization.mk ℝ (liftPoint u₀ s) (liftPoint_ne_zero_of_planar hu₀ s)).submodule.mkQ
        (liftPoint a₁ z₁) =
      (Projectivization.mk ℝ (liftPoint u₀ s) (liftPoint_ne_zero_of_planar hu₀ s)).submodule.mkQ
        (liftPoint a₂ z₂) ↔
      ∃ c : ℝ, a₂ - a₁ = c • u₀ ∧ z₂ - z₁ = c * s := by
  set v := liftPoint u₀ s
  rw [eq_comm, ← sub_eq_zero, ← map_sub, ← LinearMap.mem_ker, Submodule.ker_mkQ,
    Projectivization.submodule_mk, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c, ?_⟩
    have hsub : liftPoint a₂ z₂ - liftPoint a₁ z₁ = c • v := hc.symm
    rw [liftPoint_sub, liftPoint_smul] at hsub
    exact ⟨(liftPoint_injective hsub).1, (liftPoint_injective hsub).2⟩
  · rintro ⟨c, ha, hz⟩
    refine ⟨c, ?_⟩
    rw [liftPoint_sub, liftPoint_smul, ha, hz]

private theorem scale_star_mul_polyOfFinset (c : ℝ) (T₁ T₂ : Finset ℝ) :
    scalePoly c (starPoly (polyOfFinset T₁) * polyOfFinset T₂) =
      ∑ p ∈ T₁ ×ˢ T₂, AddMonoidAlgebra.single (c * (p.2 - p.1)) 1 := by
  rw [polyOfFinset_def, polyOfFinset_def, map_sum, Finset.sum_mul_sum, map_sum]
  simp_rw [map_sum, starPoly_single, AddMonoidAlgebra.single_mul_single, one_mul,
    scalePoly_single, neg_add_eq_sub]
  rw [Finset.sum_product]

private theorem coeff_sum_single_one_eq_card_filter {α : Type*} (S : Finset α) (f : α → ℝ)
    (s : ℝ) [DecidablePred fun x ↦ f x = s] :
    (∑ x ∈ S, (AddMonoidAlgebra.single (f x) 1 : RealExpPolyF2)).coeff s =
      ((S.filter fun x ↦ f x = s).card : ZMod 2) := by
  rw [realExpPolyF2_coeff_sum, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  split_ifs <;> simp

private theorem even_card_two_fibers {α β : Type*} [DecidableEq β] (S : Finset α) (q : α → β)
    (hle : ∀ y ∈ S.image q, (S.filter fun x ↦ q x = y).card ≤ 2)
    (hEvenS : Even S.card) (hEvenImg : Even (S.image q).card) :
    Even ((S.image q).filter fun y ↦ (S.filter fun x ↦ q x = y).card = 2).card := by
  set Q := S.image q
  set f : β → ℕ := fun y ↦ (S.filter fun x ↦ q x = y).card
  set Q₁ := Q.filter fun y ↦ f y = 1
  set Q₂ := Q.filter fun y ↦ f y = 2
  have hdichotomy : ∀ y ∈ Q, f y = 1 ∨ f y = 2 := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    have hpos : 1 ≤ f (q x) :=
      Finset.one_le_card.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, rfl⟩⟩
    have h2 : f (q x) ≤ 2 := hle (q x) hy
    omega
  have hQ_union : Q = Q₁ ∪ Q₂ := by
    ext y
    simp only [Q₁, Q₂, Finset.mem_union, Finset.mem_filter]
    exact ⟨fun hy ↦ (hdichotomy y hy).imp (fun h1 ↦ ⟨hy, h1⟩) (fun h2 ↦ ⟨hy, h2⟩),
      fun h ↦ h.elim And.left And.left⟩
  have hQ_disj : Disjoint Q₁ Q₂ := by
    rw [Finset.disjoint_filter]
    intro y _ h1 h2
    omega
  have hcardQ : Q.card = Q₁.card + Q₂.card := by
    rw [hQ_union, Finset.card_union_of_disjoint hQ_disj]
  have hcardS : S.card = Q₁.card + 2 * Q₂.card := by
    calc S.card = ∑ y ∈ Q, f y := Finset.card_eq_sum_card_image q S
      _ = ∑ y ∈ Q₁ ∪ Q₂, f y := by rw [← hQ_union]
      _ = (∑ y ∈ Q₁, f y) + ∑ y ∈ Q₂, f y := Finset.sum_union hQ_disj
      _ = (∑ _y ∈ Q₁, 1) + ∑ _y ∈ Q₂, 2 := by
        congr 1
        · exact Finset.sum_congr rfl fun y hy ↦ (Finset.mem_filter.mp hy).2
        · exact Finset.sum_congr rfl fun y hy ↦ (Finset.mem_filter.mp hy).2
      _ = Q₁.card + 2 * Q₂.card := by simp [mul_comm]
  rcases hEvenS with ⟨a, ha⟩
  rcases hEvenImg with ⟨b, hb⟩
  refine ⟨a - b, ?_⟩
  omega

/-- **Sub-direction pair-count polynomial identity**: if $\hat A \subset \mathbb{R}^3$ is a
line-all-even point set supported on vertical lines above an injective planar configuration
$\mathrm{pts}$ with no three distinct points collinear, then for every nonzero planar vector $u$,
the real-exponent polynomials $F_i = \mathrm{polyOfFinset}(T_i)$ satisfy
$\sum_{(p, q) \in J_u} D_{1 / \|\mathrm{pts}\,q - \mathrm{pts}\,p\|}(F_p^* F_q) = 0$ in
$\mathbb{F}_2[\mathbb{R}]$. -/
theorem subdirection_poly_sum_eq_zero {ι : Type*} [Fintype ι]
    {pts : ι → EuclideanSpace ℝ (Fin 2)} (hpts_inj : Function.Injective pts)
    (hpts_noncol : ∀ i j k : ι, i ≠ j → i ≠ k → j ≠ k →
      ¬ Collinear ℝ ({pts i, pts j, pts k} : Set (EuclideanSpace ℝ (Fin 2))))
    (T : ι → Finset ℝ)
    (hEven : IsLineAllEven (d := 3)
      (by
        classical
        exact Finset.univ.biUnion fun i ↦ (T i).image (liftPoint (pts i))))
    {u : EuclideanSpace ℝ (Fin 2)} (hu : u ≠ 0) :
    ∑ pq ∈ subdirectionPairs pts u,
      scalePoly (1 / ‖pts pq.2 - pts pq.1‖)
        (starPoly (polyOfFinset (T pq.1)) * polyOfFinset (T pq.2)) = 0 := by
  classical
  set hatA : Finset (EuclideanSpace ℝ (Fin 3)) :=
    Finset.univ.biUnion fun i ↦ (T i).image (liftPoint (pts i))
  set J_u := subdirectionPairs pts u
  ext s
  simp only [AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply]
  have hsum_eq :
      (∑ pq ∈ J_u,
        scalePoly (1 / ‖pts pq.2 - pts pq.1‖)
          (starPoly (polyOfFinset (T pq.1)) * polyOfFinset (T pq.2))) =
      ∑ w ∈ J_u.sigma (fun pq ↦ T pq.1 ×ˢ T pq.2),
        AddMonoidAlgebra.single ((w.2.2 - w.2.1) / ‖pts w.1.2 - pts w.1.1‖) 1 := by
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun pq _ ↦ ?_
    rw [scale_star_mul_polyOfFinset]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [one_div_mul_eq_div]
  rw [hsum_eq, coeff_sum_single_one_eq_card_filter]
  set K_s := (J_u.sigma fun pq ↦ T pq.1 ×ˢ T pq.2).filter fun w ↦
    (w.2.2 - w.2.1) / ‖pts w.1.2 - pts w.1.1‖ = s
  rw [ZMod.natCast_eq_zero_iff_even]
  have hu_norm_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hu_norm_ne : ‖u‖ ≠ 0 := hu_norm_pos.ne'
  set u₀ : EuclideanSpace ℝ (Fin 2) := (1 / ‖u‖) • u
  have hu₀_norm : ‖u₀‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hu_norm_pos),
      one_div_mul_cancel hu_norm_ne]
  have hu₀_ne : u₀ ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hu₀_norm
    norm_num at hu₀_norm
  set ℓ : ℙ ℝ (EuclideanSpace ℝ (Fin 3)) :=
    Projectivization.mk ℝ (liftPoint u₀ s) (liftPoint_ne_zero_of_planar hu₀_ne s)
  set qMap := ℓ.submodule.mkQ
  have hmem_hatA : ∀ {x : EuclideanSpace ℝ (Fin 3)},
      x ∈ hatA ↔ ∃ i : ι, ∃ z ∈ T i, liftPoint (pts i) z = x := by
    intro x
    simp [hatA]
  have hfiber_distinct_idx : ∀ {i₁ i₂ : ι} {z₁ z₂ : ℝ},
      liftPoint (pts i₁) z₁ ≠ liftPoint (pts i₂) z₂ →
      qMap (liftPoint (pts i₁) z₁) = qMap (liftPoint (pts i₂) z₂) →
      i₁ ≠ i₂ ∧ ∃ c : ℝ, c ≠ 0 ∧ pts i₂ - pts i₁ = c • u₀ ∧ z₂ - z₁ = c * s := by
    intro i₁ i₂ z₁ z₂ hne hq
    obtain ⟨c, hpts_c, hz_c⟩ := (mkQ_liftPoint_eq_iff u₀ hu₀_ne s _ _ _ _).mp hq
    have hc_ne : c ≠ 0 := by
      rintro rfl
      simp only [zero_smul, sub_eq_zero, zero_mul] at hpts_c hz_c
      exact hne (by rw [hpts_c, hz_c])
    have hi_ne : i₁ ≠ i₂ := by
      rintro rfl
      rw [sub_self] at hpts_c
      exact hc_ne ((smul_eq_zero.mp hpts_c.symm).resolve_right hu₀_ne)
    exact ⟨hi_ne, c, hc_ne, hpts_c, hz_c⟩
  have hfiber_le_two : ∀ y ∈ hatA.image qMap, (hatA.filter fun x ↦ qMap x = y).card ≤ 2 := by
    intro y _
    by_contra! hgt
    rw [Finset.two_lt_card] at hgt
    rcases hgt with ⟨x₁, hx₁, x₂, hx₂, x₃, hx₃, hx₁₂, hx₁₃, hx₂₃⟩
    obtain ⟨hx₁A, hq₁⟩ := Finset.mem_filter.mp hx₁
    obtain ⟨hx₂A, hq₂⟩ := Finset.mem_filter.mp hx₂
    obtain ⟨hx₃A, hq₃⟩ := Finset.mem_filter.mp hx₃
    obtain ⟨i₁, z₁, _, rfl⟩ := hmem_hatA.mp hx₁A
    obtain ⟨i₂, z₂, _, rfl⟩ := hmem_hatA.mp hx₂A
    obtain ⟨i₃, z₃, _, rfl⟩ := hmem_hatA.mp hx₃A
    obtain ⟨hi₁₂, c₂, _, hc₂, _⟩ := hfiber_distinct_idx hx₁₂ (hq₁.trans hq₂.symm)
    obtain ⟨hi₁₃, c₃, _, hc₃, _⟩ := hfiber_distinct_idx hx₁₃ (hq₁.trans hq₃.symm)
    obtain ⟨hi₂₃, _, _, _, _⟩ := hfiber_distinct_idx hx₂₃ (hq₂.trans hq₃.symm)
    apply hpts_noncol i₁ i₂ i₃ hi₁₂ hi₁₃ hi₂₃
    rw [collinear_iff_of_mem
      (by simp : pts i₁ ∈ ({pts i₁, pts i₂, pts i₃} : Set (EuclideanSpace ℝ (Fin 2))))]
    refine ⟨u₀, fun p hp ↦ ?_⟩
    rcases hp with rfl | rfl | rfl
    · exact ⟨0, by simp⟩
    · exact ⟨c₂, by simp [← hc₂]⟩
    · exact ⟨c₃, by simp [← hc₃]⟩
  have hEvenImg : Even (hatA.image qMap).card := by
    have hproj : lineProjectionCount hatA ℓ = (hatA.image qMap).card := by
      rw [lineProjectionCount_def, ← Finset.coe_image, Set.ncard_coe_finset]
    rw [← hproj]
    exact (isLineAllEven_iff.mp hEven).2 ℓ
  have hEvenS : Even hatA.card := hEven.even_card (by omega)
  have hEvenQ2 := even_card_two_fibers hatA qMap hfiber_le_two hEvenS hEvenImg
  set Q₂ := (hatA.image qMap).filter fun y ↦ (hatA.filter fun x ↦ qMap x = y).card = 2
  suffices hbij : K_s.card = Q₂.card by rwa [hbij]
  refine Finset.card_bij (fun w _ ↦ qMap (liftPoint (pts w.1.1) w.2.1)) ?_ ?_ ?_
  · intro w hw
    rcases w with ⟨⟨p, q⟩, ⟨z₁, z₂⟩⟩
    obtain ⟨hw_sig, hw_eq⟩ := Finset.mem_filter.mp hw
    obtain ⟨hpq_J, hz₁₂⟩ := Finset.mem_sigma.mp hw_sig
    obtain ⟨hz₁, hz₂⟩ := Finset.mem_product.mp hz₁₂
    obtain ⟨hpq_ne, t, ht_pos, hpts_pq⟩ := mem_subdirectionPairs_iff.mp hpq_J
    dsimp only at hpq_ne hpts_pq hz₁ hz₂ hw_eq ⊢
    set x₁ := liftPoint (pts p) z₁
    set x₂ := liftPoint (pts q) z₂
    have hx₁A : x₁ ∈ hatA := hmem_hatA.mpr ⟨p, z₁, hz₁, rfl⟩
    have hx₂A : x₂ ∈ hatA := hmem_hatA.mpr ⟨q, z₂, hz₂, rfl⟩
    have hx₁₂ : x₁ ≠ x₂ := fun h ↦ hpq_ne (hpts_inj (liftPoint_injective h).1)
    have hnorm_pq : ‖pts q - pts p‖ = t * ‖u‖ := by
      rw [hpts_pq, norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos]
    have hnorm_pos : 0 < ‖pts q - pts p‖ := by
      rw [hnorm_pq]
      exact mul_pos ht_pos hu_norm_pos
    have hpts_u0 : pts q - pts p = ‖pts q - pts p‖ • u₀ := by
      rw [hnorm_pq, hpts_pq]
      simp only [u₀, smul_smul]
      congr 1
      field_simp
    have hz_diff : z₂ - z₁ = ‖pts q - pts p‖ * s := by
      have := (div_eq_iff hnorm_pos.ne').mp hw_eq
      linarith
    have hq_eq : qMap x₁ = qMap x₂ :=
      (mkQ_liftPoint_eq_iff u₀ hu₀_ne s _ _ _ _).mpr ⟨‖pts q - pts p‖, hpts_u0, hz_diff⟩
    have hy_img : qMap x₁ ∈ hatA.image qMap := Finset.mem_image_of_mem qMap hx₁A
    refine Finset.mem_filter.mpr ⟨hy_img, ?_⟩
    have hle : (hatA.filter fun x ↦ qMap x = qMap x₁).card ≤ 2 := hfiber_le_two _ hy_img
    have hge : 2 ≤ (hatA.filter fun x ↦ qMap x = qMap x₁).card :=
      Finset.one_lt_card.mpr ⟨x₁, Finset.mem_filter.mpr ⟨hx₁A, rfl⟩,
        x₂, Finset.mem_filter.mpr ⟨hx₂A, hq_eq.symm⟩, hx₁₂⟩
    omega
  · intro w₁ hw₁ w₂ hw₂ hφ
    rcases w₁ with ⟨⟨p₁, q₁⟩, ⟨z₁, z₁'⟩⟩
    rcases w₂ with ⟨⟨p₂, q₂⟩, ⟨z₂, z₂'⟩⟩
    obtain ⟨hw₁_sig, hw₁_eq⟩ := Finset.mem_filter.mp hw₁
    obtain ⟨hpq₁_J, hz₁_prod⟩ := Finset.mem_sigma.mp hw₁_sig
    obtain ⟨hz₁_mem, hz₁'_mem⟩ := Finset.mem_product.mp hz₁_prod
    obtain ⟨hpq₁_ne, t₁, ht₁_pos, hpts_pq₁⟩ := mem_subdirectionPairs_iff.mp hpq₁_J
    obtain ⟨hw₂_sig, hw₂_eq⟩ := Finset.mem_filter.mp hw₂
    obtain ⟨hpq₂_J, hz₂_prod⟩ := Finset.mem_sigma.mp hw₂_sig
    obtain ⟨hz₂_mem, hz₂'_mem⟩ := Finset.mem_product.mp hz₂_prod
    obtain ⟨hpq₂_ne, t₂, ht₂_pos, hpts_pq₂⟩ := mem_subdirectionPairs_iff.mp hpq₂_J
    dsimp only at hpq₁_ne hpts_pq₁ hz₁_mem hz₁'_mem hw₁_eq
    dsimp only at hpq₂_ne hpts_pq₂ hz₂_mem hz₂'_mem hw₂_eq hφ
    set x₁ := liftPoint (pts p₁) z₁
    set x₁' := liftPoint (pts q₁) z₁'
    set x₂ := liftPoint (pts p₂) z₂
    set x₂' := liftPoint (pts q₂) z₂'
    have hq₁ : qMap x₁ = qMap x₁' := by
      have hnorm : ‖pts q₁ - pts p₁‖ = t₁ * ‖u‖ := by
        rw [hpts_pq₁, norm_smul, Real.norm_eq_abs, abs_of_pos ht₁_pos]
      have hpos : 0 < ‖pts q₁ - pts p₁‖ := hnorm.symm ▸ mul_pos ht₁_pos hu_norm_pos
      refine (mkQ_liftPoint_eq_iff u₀ hu₀_ne s _ _ _ _).mpr ⟨‖pts q₁ - pts p₁‖, ?_, ?_⟩
      · rw [hnorm, hpts_pq₁]; simp only [u₀, smul_smul]; congr 1; field_simp
      · linarith [(div_eq_iff hpos.ne').mp hw₁_eq]
    have hq₂ : qMap x₂ = qMap x₂' := by
      have hnorm : ‖pts q₂ - pts p₂‖ = t₂ * ‖u‖ := by
        rw [hpts_pq₂, norm_smul, Real.norm_eq_abs, abs_of_pos ht₂_pos]
      have hpos : 0 < ‖pts q₂ - pts p₂‖ := hnorm.symm ▸ mul_pos ht₂_pos hu_norm_pos
      refine (mkQ_liftPoint_eq_iff u₀ hu₀_ne s _ _ _ _).mpr ⟨‖pts q₂ - pts p₂‖, ?_, ?_⟩
      · rw [hnorm, hpts_pq₂]; simp only [u₀, smul_smul]; congr 1; field_simp
      · linarith [(div_eq_iff hpos.ne').mp hw₂_eq]
    set F := hatA.filter fun x ↦ qMap x = qMap x₁
    have hx₁F : x₁ ∈ F := Finset.mem_filter.mpr ⟨hmem_hatA.mpr ⟨p₁, z₁, hz₁_mem, rfl⟩, rfl⟩
    have hx₁'F : x₁' ∈ F :=
      Finset.mem_filter.mpr ⟨hmem_hatA.mpr ⟨q₁, z₁', hz₁'_mem, rfl⟩, hq₁.symm⟩
    have hx₂F : x₂ ∈ F :=
      Finset.mem_filter.mpr ⟨hmem_hatA.mpr ⟨p₂, z₂, hz₂_mem, rfl⟩, hφ.symm⟩
    have hx₂'F : x₂' ∈ F :=
      Finset.mem_filter.mpr ⟨hmem_hatA.mpr ⟨q₂, z₂', hz₂'_mem, rfl⟩, hq₂.symm.trans hφ.symm⟩
    have hx₁_ne : x₁ ≠ x₁' := fun h ↦ hpq₁_ne (hpts_inj (liftPoint_injective h).1)
    have hx₂_ne : x₂ ≠ x₂' := fun h ↦ hpq₂_ne (hpts_inj (liftPoint_injective h).1)
    have hF_eq : ({x₁, x₁'} : Finset (EuclideanSpace ℝ (Fin 3))) = F := by
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact hx₁F
        · rw [Finset.mem_singleton.mp hx']
          exact hx₁'F
      · rw [Finset.card_pair hx₁_ne]
        exact hfiber_le_two (qMap x₁)
          (Finset.mem_image_of_mem qMap (hmem_hatA.mpr ⟨p₁, z₁, hz₁_mem, rfl⟩))
    rw [← hF_eq] at hx₂F hx₂'F
    have hx₂_cases : x₂ = x₁ ∨ x₂ = x₁' := by simpa using hx₂F
    have hx₂'_cases : x₂' = x₁ ∨ x₂' = x₁' := by simpa using hx₂'F
    rcases hx₂_cases with hx₂_eq | hx₂_eq
    · rcases hx₂'_cases with hx₂'_eq | hx₂'_eq
      · exact absurd (hx₂_eq.trans hx₂'_eq.symm) hx₂_ne
      · have hp : p₂ = p₁ := hpts_inj (liftPoint_injective hx₂_eq).1
        have hz : z₂ = z₁ := (liftPoint_injective hx₂_eq).2
        have hq : q₂ = q₁ := hpts_inj (liftPoint_injective hx₂'_eq).1
        have hz' : z₂' = z₁' := (liftPoint_injective hx₂'_eq).2
        subst hp hz hq hz'
        rfl
    · rcases hx₂'_cases with hx₂'_eq | hx₂'_eq
      · have hp : p₂ = q₁ := hpts_inj (liftPoint_injective hx₂_eq).1
        have hq : q₂ = p₁ := hpts_inj (liftPoint_injective hx₂'_eq).1
        subst hp hq
        have hsum0 : (t₁ + t₂) • u = 0 := by
          rw [add_smul, ← hpts_pq₁, ← hpts_pq₂]
          abel
        have ht_sum : t₁ + t₂ = 0 := (smul_eq_zero.mp hsum0).resolve_right hu
        linarith
      · exact absurd (hx₂_eq.trans hx₂'_eq.symm) hx₂_ne
  · intro y hy
    obtain ⟨_, hy_card⟩ := Finset.mem_filter.mp hy
    obtain ⟨a, b, hab_ne, hF_ab⟩ := Finset.card_eq_two.mp hy_card
    have haF : a ∈ hatA.filter fun x ↦ qMap x = y := by rw [hF_ab]; simp
    have hbF : b ∈ hatA.filter fun x ↦ qMap x = y := by rw [hF_ab]; simp
    obtain ⟨haA, hqa⟩ := Finset.mem_filter.mp haF
    obtain ⟨hbA, hqb⟩ := Finset.mem_filter.mp hbF
    obtain ⟨i, za, hza, rfl⟩ := hmem_hatA.mp haA
    obtain ⟨j, zb, hzb, rfl⟩ := hmem_hatA.mp hbA
    obtain ⟨hij, c, hc_ne, hpts_c, hz_c⟩ := hfiber_distinct_idx hab_ne (hqa.trans hqb.symm)
    rcases lt_or_gt_of_ne hc_ne with hc_neg | hc_pos
    · set c' := -c
      have hc'_pos : 0 < c' := neg_pos.mpr hc_neg
      have hpts_ji : pts i - pts j = (c' / ‖u‖) • u := by
        have h1 : pts i - pts j = c' • u₀ := by
          rw [← neg_sub, hpts_c, ← neg_smul]
        rw [h1]
        dsimp only [u₀]
        rw [smul_smul, mul_one_div]
      have hnorm_ji : ‖pts i - pts j‖ = c' := by
        have : pts i - pts j = c' • u₀ := by
          rw [← neg_sub, hpts_c, ← neg_smul]
        rw [this, norm_smul, Real.norm_eq_abs, abs_of_pos hc'_pos, hu₀_norm, mul_one]
      have hz_ji : (za - zb) / ‖pts i - pts j‖ = s := by
        rw [hnorm_ji, div_eq_iff hc'_pos.ne']
        dsimp only [c']
        linarith
      refine ⟨⟨(j, i), (zb, za)⟩, ?_, hqb⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_sigma.mpr ⟨?_, Finset.mem_product.mpr ⟨hzb, hza⟩⟩,
        hz_ji⟩
      exact mem_subdirectionPairs_iff.mpr ⟨hij.symm, c' / ‖u‖, div_pos hc'_pos hu_norm_pos, hpts_ji⟩
    · have hpts_ij : pts j - pts i = (c / ‖u‖) • u := by
        calc pts j - pts i = c • ((1 / ‖u‖) • u) := hpts_c
          _ = (c / ‖u‖) • u := by rw [smul_smul, mul_one_div]
      have hnorm_ij : ‖pts j - pts i‖ = c := by
        rw [hpts_c, norm_smul, Real.norm_eq_abs, abs_of_pos hc_pos, hu₀_norm, mul_one]
      have hz_ij : (zb - za) / ‖pts j - pts i‖ = s := by
        rw [hnorm_ij, div_eq_iff hc_pos.ne']
        linarith
      refine ⟨⟨(i, j), (za, zb)⟩, ?_, hqa⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_sigma.mpr ⟨?_, Finset.mem_product.mpr ⟨hza, hzb⟩⟩,
        hz_ij⟩
      exact mem_subdirectionPairs_iff.mpr ⟨hij, c / ‖u‖, div_pos hc_pos hu_norm_pos, hpts_ij⟩

end SubdirectionIdentity

/-! ### Regular Hexagon Exclusion -/

section RegularHexagon

private theorem regGonSix_coords_zero :
    regGonPt 6 0 0 = 1 ∧ regGonPt 6 0 1 = 0 := by
  simp

private theorem regGonSix_coords_one :
    regGonPt 6 1 0 = 1 / 2 ∧ regGonPt 6 1 1 = Real.sqrt 3 / 2 := by
  have hval : (1 : ZMod 6).val = 1 := rfl
  rw [regGonPt_apply_zero, regGonPt_apply_one, hval]
  push_cast
  rw [show 2 * Real.pi * 1 / 6 = Real.pi / 3 by ring, Real.cos_pi_div_three,
    Real.sin_pi_div_three]
  exact ⟨rfl, rfl⟩

private theorem regGonSix_coords_two :
    regGonPt 6 2 0 = -(1 / 2) ∧ regGonPt 6 2 1 = Real.sqrt 3 / 2 := by
  have hval : (2 : ZMod 6).val = 2 := rfl
  rw [regGonPt_apply_zero, regGonPt_apply_one, hval]
  push_cast
  rw [show 2 * Real.pi * 2 / 6 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.sin_pi_sub,
    Real.cos_pi_div_three, Real.sin_pi_div_three]
  exact ⟨rfl, rfl⟩

private theorem regGonSix_coords_three :
    regGonPt 6 3 0 = -1 ∧ regGonPt 6 3 1 = 0 := by
  have hval : (3 : ZMod 6).val = 3 := rfl
  rw [regGonPt_apply_zero, regGonPt_apply_one, hval]
  push_cast
  rw [show 2 * Real.pi * 3 / 6 = Real.pi by ring, Real.cos_pi, Real.sin_pi]
  exact ⟨rfl, rfl⟩

private theorem regGonSix_coords_four :
    regGonPt 6 4 0 = -(1 / 2) ∧ regGonPt 6 4 1 = -(Real.sqrt 3 / 2) := by
  have hval : (4 : ZMod 6).val = 4 := rfl
  rw [regGonPt_apply_zero, regGonPt_apply_one, hval]
  push_cast
  rw [show 2 * Real.pi * 4 / 6 = Real.pi / 3 + Real.pi by ring, Real.cos_add_pi, Real.sin_add_pi,
    Real.cos_pi_div_three, Real.sin_pi_div_three]
  exact ⟨rfl, rfl⟩

private theorem regGonSix_coords_five :
    regGonPt 6 5 0 = 1 / 2 ∧ regGonPt 6 5 1 = -(Real.sqrt 3 / 2) := by
  have hval : (5 : ZMod 6).val = 5 := rfl
  rw [regGonPt_apply_zero, regGonPt_apply_one, hval]
  push_cast
  rw [show 2 * Real.pi * 5 / 6 = -(Real.pi / 3) + 2 * Real.pi by ring, Real.cos_add_two_pi,
    Real.sin_add_two_pi, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_three,
    Real.sin_pi_div_three]
  exact ⟨rfl, rfl⟩

private theorem not_exists_pos_smul_of_nonpos {u v : EuclideanSpace ℝ (Fin 2)} (hu : u ≠ 0)
    {c : ℝ} (hc : c ≤ 0) (hv : v = c • u) : ¬ ∃ t : ℝ, 0 < t ∧ v = t • u := by
  rintro ⟨t, ht, hvt⟩
  have h0 : (c - t) • u = 0 := by rw [sub_smul, ← hv, hvt, sub_self]
  have hct : c = t := sub_eq_zero.mp ((smul_eq_zero.mp h0).resolve_right hu)
  linarith

private theorem ext_finTwo {x y : EuclideanSpace ℝ (Fin 2)} (h0 : x 0 = y 0) (h1 : x 1 = y 1) :
    x = y := by
  ext idx
  fin_cases idx
  · exact h0
  · exact h1

private theorem norm_sq_finTwo (x : EuclideanSpace ℝ (Fin 2)) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

private theorem regGonSix_sub_three_one :
    regGonPt 6 3 - regGonPt 6 1 = regGonPt 6 4 - regGonPt 6 0 := by
  refine ext_finTwo ?_ ?_
  · simp only [PiLp.sub_apply, regGonSix_coords_three.1, regGonSix_coords_one.1,
      regGonSix_coords_four.1, regGonSix_coords_zero.1]; ring
  · simp only [PiLp.sub_apply, regGonSix_coords_three.2, regGonSix_coords_one.2,
      regGonSix_coords_four.2, regGonSix_coords_zero.2]; ring

private theorem regGonSix_sub_five_one :
    regGonPt 6 5 - regGonPt 6 1 = regGonPt 6 4 - regGonPt 6 2 := by
  refine ext_finTwo ?_ ?_
  · simp only [PiLp.sub_apply, regGonSix_coords_five.1, regGonSix_coords_one.1,
      regGonSix_coords_four.1, regGonSix_coords_two.1]; ring
  · simp only [PiLp.sub_apply, regGonSix_coords_five.2, regGonSix_coords_one.2,
      regGonSix_coords_four.2, regGonSix_coords_two.2]

private theorem regGonSix_sub_five_zero :
    regGonPt 6 5 - regGonPt 6 0 = regGonPt 6 3 - regGonPt 6 2 := by
  refine ext_finTwo ?_ ?_
  · simp only [PiLp.sub_apply, regGonSix_coords_five.1, regGonSix_coords_zero.1,
      regGonSix_coords_three.1, regGonSix_coords_two.1]; ring
  · simp only [PiLp.sub_apply, regGonSix_coords_five.2, regGonSix_coords_zero.2,
      regGonSix_coords_three.2, regGonSix_coords_two.2]; ring

private theorem regGonSix_sub_four_one :
    regGonPt 6 4 - regGonPt 6 1 = (2 : ℝ) • (regGonPt 6 3 - regGonPt 6 2) := by
  refine ext_finTwo ?_ ?_
  · simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, regGonSix_coords_four.1,
      regGonSix_coords_one.1, regGonSix_coords_three.1, regGonSix_coords_two.1]; ring
  · simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, regGonSix_coords_four.2,
      regGonSix_coords_one.2, regGonSix_coords_three.2, regGonSix_coords_two.2]; ring

private theorem norm_regGonSix_four_sub_zero :
    ‖regGonPt 6 4 - regGonPt 6 0‖ = Real.sqrt 3 := by
  have hsq : ‖regGonPt 6 4 - regGonPt 6 0‖ ^ 2 = 3 := by
    rw [norm_sq_finTwo]
    simp only [PiLp.sub_apply, regGonSix_coords_four.1, regGonSix_coords_zero.1,
      regGonSix_coords_four.2, regGonSix_coords_zero.2]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  nlinarith [norm_nonneg (regGonPt 6 4 - regGonPt 6 0), Real.sqrt_nonneg 3,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]

private theorem norm_regGonSix_four_sub_two :
    ‖regGonPt 6 4 - regGonPt 6 2‖ = Real.sqrt 3 := by
  have hsq : ‖regGonPt 6 4 - regGonPt 6 2‖ ^ 2 = 3 := by
    rw [norm_sq_finTwo]
    simp only [PiLp.sub_apply, regGonSix_coords_four.1, regGonSix_coords_two.1,
      regGonSix_coords_four.2, regGonSix_coords_two.2]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  nlinarith [norm_nonneg (regGonPt 6 4 - regGonPt 6 2), Real.sqrt_nonneg 3,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]

private theorem norm_regGonSix_three_sub_two :
    ‖regGonPt 6 3 - regGonPt 6 2‖ = 1 := by
  have hsq : ‖regGonPt 6 3 - regGonPt 6 2‖ ^ 2 = 1 := by
    rw [norm_sq_finTwo]
    simp only [PiLp.sub_apply, regGonSix_coords_three.1, regGonSix_coords_two.1,
      regGonSix_coords_three.2, regGonSix_coords_two.2]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  nlinarith [norm_nonneg (regGonPt 6 3 - regGonPt 6 2)]

private theorem subdirectionPairs_regGonSix_u1 :
    subdirectionPairs (regGonPt 6) (regGonPt 6 4 - regGonPt 6 0) = {(1, 3), (0, 4)} := by
  let u₁ := regGonPt 6 4 - regGonPt 6 0
  have hu₁ : u₁ ≠ 0 :=
    sub_ne_zero.mpr (fun h ↦ (by decide : (4 : ZMod 6) ≠ 0) (regGonPt_injective h))
  ext ⟨i, j⟩
  rw [mem_subdirectionPairs_iff]
  dsimp only
  constructor
  · rintro ⟨hij, t, ht_pos, hsub⟩
    have hsum : i + j = (0 : ZMod 6) + 4 :=
      (areParallelVec_regGonPt_sub_iff hij (by decide)).mp ⟨t, ht_pos.ne', hsub⟩
    have hcases : (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1) ∨ (i = 0 ∧ j = 4) ∨ (i = 4 ∧ j = 0) :=
      (by decide : ∀ a b : ZMod 6, a ≠ b → a + b = (0 : ZMod 6) + 4 →
        (a = 1 ∧ b = 3) ∨ (a = 3 ∧ b = 1) ∨ (a = 0 ∧ b = 4) ∨ (a = 4 ∧ b = 0))
        i j hij hsum
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp
    · exact False.elim (not_exists_pos_smul_of_nonpos hu₁ (c := -1) (by norm_num)
        (by dsimp only [u₁]; rw [← regGonSix_sub_three_one, neg_one_smul, neg_sub])
        ⟨t, ht_pos, hsub⟩)
    · simp
    · exact False.elim (not_exists_pos_smul_of_nonpos hu₁ (c := -1) (by norm_num)
        (by dsimp only [u₁]; rw [neg_one_smul, neg_sub]) ⟨t, ht_pos, hsub⟩)
  · intro hmem
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨by decide, 1, zero_lt_one, by rw [one_smul]; exact regGonSix_sub_three_one⟩
    · exact ⟨by decide, 1, zero_lt_one, by rw [one_smul]⟩

private theorem subdirectionPairs_regGonSix_u2 :
    subdirectionPairs (regGonPt 6) (regGonPt 6 4 - regGonPt 6 2) = {(2, 4), (1, 5)} := by
  let u₂ := regGonPt 6 4 - regGonPt 6 2
  have hu₂ : u₂ ≠ 0 :=
    sub_ne_zero.mpr (fun h ↦ (by decide : (4 : ZMod 6) ≠ 2) (regGonPt_injective h))
  ext ⟨i, j⟩
  rw [mem_subdirectionPairs_iff]
  dsimp only
  constructor
  · rintro ⟨hij, t, ht_pos, hsub⟩
    have hsum : i + j = (2 : ZMod 6) + 4 :=
      (areParallelVec_regGonPt_sub_iff hij (by decide)).mp ⟨t, ht_pos.ne', hsub⟩
    have hcases : (i = 2 ∧ j = 4) ∨ (i = 4 ∧ j = 2) ∨ (i = 1 ∧ j = 5) ∨ (i = 5 ∧ j = 1) :=
      (by decide : ∀ a b : ZMod 6, a ≠ b → a + b = (2 : ZMod 6) + 4 →
        (a = 2 ∧ b = 4) ∨ (a = 4 ∧ b = 2) ∨ (a = 1 ∧ b = 5) ∨ (a = 5 ∧ b = 1))
        i j hij hsum
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp
    · exact False.elim (not_exists_pos_smul_of_nonpos hu₂ (c := -1) (by norm_num)
        (by dsimp only [u₂]; rw [neg_one_smul, neg_sub]) ⟨t, ht_pos, hsub⟩)
    · simp
    · exact False.elim (not_exists_pos_smul_of_nonpos hu₂ (c := -1) (by norm_num)
        (by dsimp only [u₂]; rw [← regGonSix_sub_five_one, neg_one_smul, neg_sub])
        ⟨t, ht_pos, hsub⟩)
  · intro hmem
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨by decide, 1, zero_lt_one, by rw [one_smul]⟩
    · exact ⟨by decide, 1, zero_lt_one, by rw [one_smul]; exact regGonSix_sub_five_one⟩

private theorem subdirectionPairs_regGonSix_u3 :
    subdirectionPairs (regGonPt 6) (regGonPt 6 3 - regGonPt 6 2) = {(2, 3), (1, 4), (0, 5)} := by
  let u₃ := regGonPt 6 3 - regGonPt 6 2
  have hu₃ : u₃ ≠ 0 :=
    sub_ne_zero.mpr (fun h ↦ (by decide : (3 : ZMod 6) ≠ 2) (regGonPt_injective h))
  ext ⟨i, j⟩
  rw [mem_subdirectionPairs_iff]
  dsimp only
  constructor
  · rintro ⟨hij, t, ht_pos, hsub⟩
    have hsum : i + j = (2 : ZMod 6) + 3 :=
      (areParallelVec_regGonPt_sub_iff hij (by decide)).mp ⟨t, ht_pos.ne', hsub⟩
    have hmem : (i, j) ∈ ([(2, 3), (3, 2), (1, 4), (4, 1), (0, 5), (5, 0)] :
        List (ZMod 6 × ZMod 6)) :=
      (by decide : ∀ a b : ZMod 6, a ≠ b → a + b = (2 : ZMod 6) + 3 →
        (a, b) ∈ ([(2, 3), (3, 2), (1, 4), (4, 1), (0, 5), (5, 0)] :
          List (ZMod 6 × ZMod 6))) i j hij hsum
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp
    · exact False.elim (not_exists_pos_smul_of_nonpos hu₃ (c := -1) (by norm_num)
        (by dsimp only [u₃]; rw [neg_one_smul, neg_sub]) ⟨t, ht_pos, hsub⟩)
    · simp
    · exact False.elim (not_exists_pos_smul_of_nonpos hu₃ (c := -2) (by norm_num)
        (calc regGonPt 6 1 - regGonPt 6 4 = -(regGonPt 6 4 - regGonPt 6 1) := (neg_sub _ _).symm
          _ = -((2 : ℝ) • u₃) := by rw [regGonSix_sub_four_one]
          _ = (-2 : ℝ) • u₃ := (neg_smul (2 : ℝ) u₃).symm)
        ⟨t, ht_pos, hsub⟩)
    · simp
    · exact False.elim (not_exists_pos_smul_of_nonpos hu₃ (c := -1) (by norm_num)
        (by dsimp only [u₃]; rw [← regGonSix_sub_five_zero, neg_one_smul, neg_sub])
        ⟨t, ht_pos, hsub⟩)
  · intro hmem
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨by decide, 1, zero_lt_one, by rw [one_smul]⟩
    · exact ⟨by decide, 2, two_pos, regGonSix_sub_four_one⟩
    · exact ⟨by decide, 1, zero_lt_one, by rw [one_smul]; exact regGonSix_sub_five_zero⟩

/-- First chord-pair polynomial equation over the regular hexagon: if the vertical fibers $T_i$
above `regGonPt 6` form a line-all-even spatial set, then $F_1^* F_3 = F_0^* F_4$ in
$\mathbb{F}_2[\mathbb{R}]$. -/
theorem regGonSix_poly_eq_one_three {T : ZMod 6 → Finset ℝ}
    (hEven : IsLineAllEven (d := 3)
      (by
        classical
        exact Finset.univ.biUnion fun i : ZMod 6 ↦ (T i).image (liftPoint (regGonPt 6 i)))) :
    starPoly (polyOfFinset (T 1)) * polyOfFinset (T 3) =
      starPoly (polyOfFinset (T 0)) * polyOfFinset (T 4) := by
  have hu₁ : regGonPt 6 4 - regGonPt 6 0 ≠ 0 :=
    sub_ne_zero.mpr (fun h ↦ (by decide : (4 : ZMod 6) ≠ 0) (regGonPt_injective h))
  have hsum := subdirection_poly_sum_eq_zero regGonPt_injective
    (fun _ _ _ ↦ regGonPt_noncollinear_three) T hEven hu₁
  rw [subdirectionPairs_regGonSix_u1, Finset.sum_pair (by decide)] at hsum
  rw [regGonSix_sub_three_one, norm_regGonSix_four_sub_zero] at hsum
  have hscale := add_eq_zero_iff_eq_realExpPolyF2.mp hsum
  have hne : (1 / Real.sqrt 3 : ℝ) ≠ 0 :=
    one_div_ne_zero (Real.sqrt_ne_zero'.mpr (by norm_num))
  exact scalePoly_injective hne hscale

/-- Second chord-pair polynomial equation over the regular hexagon: if the vertical fibers $T_i$
above `regGonPt 6` form a line-all-even spatial set, then $F_2^* F_4 = F_1^* F_5$ in
$\mathbb{F}_2[\mathbb{R}]$. -/
theorem regGonSix_poly_eq_two_four {T : ZMod 6 → Finset ℝ}
    (hEven : IsLineAllEven (d := 3)
      (by
        classical
        exact Finset.univ.biUnion fun i : ZMod 6 ↦ (T i).image (liftPoint (regGonPt 6 i)))) :
    starPoly (polyOfFinset (T 2)) * polyOfFinset (T 4) =
      starPoly (polyOfFinset (T 1)) * polyOfFinset (T 5) := by
  have hu₂ : regGonPt 6 4 - regGonPt 6 2 ≠ 0 :=
    sub_ne_zero.mpr (fun h ↦ (by decide : (4 : ZMod 6) ≠ 2) (regGonPt_injective h))
  have hsum := subdirection_poly_sum_eq_zero regGonPt_injective
    (fun _ _ _ ↦ regGonPt_noncollinear_three) T hEven hu₂
  rw [subdirectionPairs_regGonSix_u2, Finset.sum_pair (by decide)] at hsum
  rw [regGonSix_sub_five_one, norm_regGonSix_four_sub_two] at hsum
  have hscale := add_eq_zero_iff_eq_realExpPolyF2.mp hsum
  have hne : (1 / Real.sqrt 3 : ℝ) ≠ 0 :=
    one_div_ne_zero (Real.sqrt_ne_zero'.mpr (by norm_num))
  exact scalePoly_injective hne hscale

/-- Side-and-diagonal polynomial equation over the regular hexagon: if the vertical fibers $T_i$
above `regGonPt 6` form a line-all-even spatial set, then
$F_2^* F_3 + D_{1/2}(F_1^* F_4) + F_0^* F_5 = 0$ in $\mathbb{F}_2[\mathbb{R}]$. -/
theorem regGonSix_poly_eq_side_diag {T : ZMod 6 → Finset ℝ}
    (hEven : IsLineAllEven (d := 3)
      (by
        classical
        exact Finset.univ.biUnion fun i : ZMod 6 ↦ (T i).image (liftPoint (regGonPt 6 i)))) :
    starPoly (polyOfFinset (T 2)) * polyOfFinset (T 3) +
      scalePoly (1 / 2) (starPoly (polyOfFinset (T 1)) * polyOfFinset (T 4)) +
      starPoly (polyOfFinset (T 0)) * polyOfFinset (T 5) = 0 := by
  have hu₃ : regGonPt 6 3 - regGonPt 6 2 ≠ 0 :=
    sub_ne_zero.mpr (fun h ↦ (by decide : (3 : ZMod 6) ≠ 2) (regGonPt_injective h))
  have hsum := subdirection_poly_sum_eq_zero regGonPt_injective
    (fun _ _ _ ↦ regGonPt_noncollinear_three) T hEven hu₃
  rw [subdirectionPairs_regGonSix_u3] at hsum
  rw [Finset.sum_insert (by decide), Finset.sum_pair (by decide)] at hsum
  have hnorm14 : ‖regGonPt 6 4 - regGonPt 6 1‖ = 2 := by
    rw [regGonSix_sub_four_one, norm_smul, Real.norm_eq_abs, abs_of_pos two_pos,
      norm_regGonSix_three_sub_two, mul_one]
  have hnorm05 : ‖regGonPt 6 5 - regGonPt 6 0‖ = 1 := by
    rw [regGonSix_sub_five_zero, norm_regGonSix_three_sub_two]
  rw [norm_regGonSix_three_sub_two, hnorm14, hnorm05, div_one] at hsum
  simpa [add_assoc] using hsum

/-- **Regular hexagon exclusion (indexed fibers)**: no spatial point set in $\mathbb{R}^3$
consisting of nonempty vertical fibers above the six vertices `regGonPt 6 i` of the regular
hexagon is line-all-even. -/
theorem not_isLineAllEven_regGonSix_fibers (T : ZMod 6 → Finset ℝ)
    (hT : ∀ i : ZMod 6, (T i).Nonempty) :
    ¬ IsLineAllEven (d := 3)
      (by
        classical
        exact Finset.univ.biUnion fun i : ZMod 6 ↦ (T i).image (liftPoint (regGonPt 6 i))) := by
  intro hEven
  set F : ZMod 6 → RealExpPolyF2 := fun i ↦ polyOfFinset (T i)
  have eq4 : starPoly (F 1) * F 3 = starPoly (F 0) * F 4 := regGonSix_poly_eq_one_three hEven
  have eq5 : starPoly (F 2) * F 4 = starPoly (F 1) * F 5 := regGonSix_poly_eq_two_four hEven
  have eq6 :
      starPoly (F 2) * F 3 + scalePoly (1 / 2) (starPoly (F 1) * F 4) +
        starPoly (F 0) * F 5 = 0 :=
    regGonSix_poly_eq_side_diag hEven
  have hF1_star_ne : starPoly (F 1) ≠ 0 := starPoly_ne_zero (polyOfFinset_ne_zero (hT 1))
  have hF4_ne : F 4 ≠ 0 := polyOfFinset_ne_zero (hT 4)
  have hmul : starPoly (F 1) * (starPoly (F 2) * F 3) =
      starPoly (F 1) * (starPoly (F 0) * F 5) := by
    calc starPoly (F 1) * (starPoly (F 2) * F 3)
        = starPoly (F 2) * (starPoly (F 1) * F 3) := by ring
      _ = starPoly (F 2) * (starPoly (F 0) * F 4) := by rw [eq4]
      _ = starPoly (F 0) * (starPoly (F 2) * F 4) := by ring
      _ = starPoly (F 0) * (starPoly (F 1) * F 5) := by rw [eq5]
      _ = starPoly (F 1) * (starPoly (F 0) * F 5) := by ring
  have eq23_05 : starPoly (F 2) * F 3 = starPoly (F 0) * F 5 :=
    mul_left_cancel_realExpPolyF2 hF1_star_ne hmul
  rw [eq23_05] at eq6
  have hscale_zero : scalePoly (1 / 2) (starPoly (F 1) * F 4) = 0 := by
    calc scalePoly (1 / 2) (starPoly (F 1) * F 4)
        = (starPoly (F 0) * F 5 + starPoly (F 0) * F 5) +
            scalePoly (1 / 2) (starPoly (F 1) * F 4) := by
          rw [add_self_eq_zero_realExpPolyF2, zero_add]
      _ = starPoly (F 0) * F 5 + scalePoly (1 / 2) (starPoly (F 1) * F 4) +
            starPoly (F 0) * F 5 := by abel
      _ = 0 := eq6
  have hprod_zero : starPoly (F 1) * F 4 = 0 :=
    scalePoly_injective (by norm_num : (1 / 2 : ℝ) ≠ 0)
      (hscale_zero.trans (map_zero (scalePoly (1 / 2))).symm)
  exact hF4_ne (mul_left_cancel_realExpPolyF2 hF1_star_ne
    (hprod_zero.trans (mul_zero (starPoly (F 1))).symm))

/-- **Regular hexagon exclusion (`regGon 6` fibers)**: no spatial point set in $\mathbb{R}^3$
consisting of nonempty vertical fibers above the regular hexagon `regGon 6` is line-all-even. -/
theorem not_isLineAllEven_biUnion_liftPoint_regGon_six
    (T : EuclideanSpace ℝ (Fin 2) → Finset ℝ) (hT : ∀ p ∈ regGon 6, (T p).Nonempty) :
    ¬ IsLineAllEven (d := 3)
      (by classical exact (regGon 6).biUnion fun p ↦ (T p).image (liftPoint p)) := by
  classical
  have heq :
      (by classical exact (regGon 6).biUnion fun p ↦ (T p).image (liftPoint p)) =
        (by classical exact Finset.univ.biUnion fun i : ZMod 6 ↦
          (T (regGonPt 6 i)).image (liftPoint (regGonPt 6 i))) := by
    ext x
    simp [cycSet_def]
  rw [heq]
  exact not_isLineAllEven_regGonSix_fibers (fun i ↦ T (regGonPt 6 i)) fun i ↦
    hT (regGonPt 6 i) (by rw [regGon_def]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i))

end RegularHexagon

end Papers.arxiv_2610_38864
