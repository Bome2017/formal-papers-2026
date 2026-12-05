module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Duong Thi Thuy Van, Kieu Phuong Chi,
   "Oka-Weil approximation theorem for polynomials with exponents in compact convex sets in
   $\mathbb R^n$", arXiv:2610.21181, https://arxiv.org/abs/2610.21181. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Geometry.Convex.Cone.Basic
public import Papers.arxiv_2610_21181.Defs
public import Papers.arxiv_2610_21181.GoodLocus
public import Papers.arxiv_2610_21181.MonomialCharts

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Liouville

/-!
# Examples for Monomial Charts and Rational Polyhedral Cones

Formalization of Examples 3.5 and 3.6 from Section 3 of
Duong Thi Thuy Van and Kieu Phuong Chi, *Oka-Weil approximation theorem for polynomials with
exponents in compact convex sets in $\mathbb{R}^n$* (`arXiv:2610.21181`):

* Example 3.5: the cuspidal algebra $\mathcal{B} = \mathbb{C}[z^2, z^3]$
  and the closed unit disc $K$, where $\widehat{K}^{\mathcal{B}} = K$,
  $U_{\mathcal{B}} = \mathbb{C}^*$, $f(z) = z$ cannot be uniformly approximated on $K$, and
  $\{0, 2, 3, \dots\}$ is not of the form $\Gamma \cap \mathbb{N}$ for any exponent cone
  $\Gamma \subset \mathbb{R}_+^1$;
* Example 3.6: the rational polyhedral cone
  $\Gamma = \{x \in \mathbb{R}_+^3 : x_3 \le x_1 + x_2\}$, its algebra
  $\mathcal{P}^\Gamma = \mathbb{C}[z_1, z_2, z_1 z_3, z_2 z_3]$, dense monomial image in the
  quadric cone $Y = \{w_1 w_4 = w_2 w_3\}$, characters at $(0, 0, w_3, w_4) \in Y \setminus \{0\}$
  annihilating all good monomials, good locus $U_\Gamma = \{(z_1, z_2) \ne (0, 0)\}$, and
  Oka--Weil approximation on $\Gamma$-convex sets meeting coordinate hyperplanes while avoiding
  $\{z_1 = z_2 = 0\}$.

## Main declarations

* `Papers.arxiv_2610_21181.cuspAlgebra`, `Papers.arxiv_2610_21181.cuspDisc`,
  `Papers.arxiv_2610_21181.not_approx_coord_on_cuspDisc`,
  `Papers.arxiv_2610_21181.cusp_monoid_ne_coneMonoid`: cuspidal algebra, non-approximability of
  $z_1$, and proof that $\{0, 2, 3, \dots\}$ is not a cone monoid.
* `Papers.arxiv_2610_21181.threeFacesCone`,
  `Papers.arxiv_2610_21181.threeFacesGenerators`,
  `Papers.arxiv_2610_21181.threeFacesQuadric`,
  `Papers.arxiv_2610_21181.closure_range_monomialMap_threeFacesGenerators`,
  `Papers.arxiv_2610_21181.notMem_range_monomialMap_threeFacesGenerators_and_exists_algHom`,
  `Papers.arxiv_2610_21181.threeFacesBidiscSet`,
  `Papers.arxiv_2610_21181.image_threeFacesBidiscSet_eq`,
  `Papers.arxiv_2610_21181.hasOkaWeilProperty_threeFacesBidiscSet`,
  `Papers.arxiv_2610_21181.threeFacesTwoPointSet`,
  `Papers.arxiv_2610_21181.hasOkaWeilProperty_threeFacesTwoPointSet`,
  `Papers.arxiv_2610_21181.not_meets_axis_of_isAlgConvex_threeFacesCone`: quadric three-faces
  cone, characters off the image, and Oka--Weil examples.

## Source correspondence

* Section 3: `cuspAlgebra`, `cuspDisc`, `isFGMonomialAlgebra_cuspAlgebra`,
  `isMonomialAlgebra_cuspAlgebra`, `isCompact_cuspDisc`, `isAlgConvex_cuspDisc`,
  `monomial_mem_cuspAlgebra_iff`, `mem_goodExponents_cuspAlgebra_iff`, `goodLocus_cuspAlgebra_eq`,
  `not_cuspDisc_subset_goodLocus`, `not_approx_coord_on_cuspDisc`, `cusp_monoid_ne_coneMonoid`.
* Section 3: `threeFacesCone`, `threeFacesGenerators`,
  `threeFacesQuadric`, `isExponentCone_threeFacesCone`, `isRationalPolyhedralCone_threeFacesCone`,
  `polyCone_threeFacesCone_eq`, `polyCone_threeFacesCone_eq_adjoin_generators`,
  `closure_range_monomialMap_threeFacesGenerators`,
  `notMem_range_monomialMap_threeFacesGenerators_and_exists_algHom`,
  `mem_goodExponentsCone_threeFacesCone_iff`, `goodLocusCone_threeFacesCone_eq`,
  `threeFacesBidiscSet`, `image_threeFacesBidiscSet_eq`, `hasOkaWeilProperty_threeFacesBidiscSet`,
  `threeFacesTwoPointSet`, `hasOkaWeilProperty_threeFacesTwoPointSet`,
  `not_meets_axis_of_isAlgConvex_threeFacesCone`.

## Formalization Notes

None.
-/

@[expose] public section

open Complex Filter Finset Metric MvPolynomial Set Topology

namespace Papers.arxiv_2610_21181

/-! ### Example 3.5: The Cuspidal Algebra `\mathbb{C}[z^2, z^3]` -/

section CuspExample

/-- The cuspidal monomial algebra `ℬ_cusp = ℂ[z², z³] ⊂ ℂ[z]`. -/
noncomputable def cuspAlgebra : Subalgebra ℂ (MvPolynomial (Fin 1) ℂ) :=
  Algebra.adjoin ℂ {monomial (Finsupp.single 0 2) (1 : ℂ), monomial (Finsupp.single 0 3) (1 : ℂ)}

/-- The closed unit disc `K = {z ∈ ℂ : |z| ≤ 1}` in `ℂ¹`. -/
def cuspDisc : Set (Fin 1 → ℂ) := {z | ‖z 0‖ ≤ 1}

/-- The cuspidal algebra `ℂ[z², z³]` is finitely generated as a monomial algebra. -/
theorem isFGMonomialAlgebra_cuspAlgebra : IsFGMonomialAlgebra cuspAlgebra := by
  refine ⟨2, ![Finsupp.single (0 : Fin 1) 2, Finsupp.single (0 : Fin 1) 3],
    congr_arg (Algebra.adjoin ℂ) ?_⟩
  ext p
  simp only [Set.mem_range, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro (rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
  · rintro ⟨i, hp⟩
    fin_cases i
    · exact Or.inl hp.symm
    · exact Or.inr hp.symm

/-- `cuspAlgebra` is a monomial subalgebra. -/
theorem isMonomialAlgebra_cuspAlgebra : IsMonomialAlgebra cuspAlgebra :=
  isMonomialAlgebra_of_isFGMonomialAlgebra isFGMonomialAlgebra_cuspAlgebra

/-- The closed unit disc `cuspDisc ⊂ ℂ¹` is compact. -/
theorem isCompact_cuspDisc : IsCompact cuspDisc := by
  rw [show cuspDisc = closedBall (0 : Fin 1 → ℂ) 1 by
    ext z; simp only [cuspDisc, Set.mem_ofPred_eq, mem_closedBall, dist_zero_right,
      pi_norm_le_iff_of_nonneg zero_le_one]
    exact ⟨fun h i ↦ by fin_cases i; exact h, fun h ↦ h 0⟩]
  exact isCompact_closedBall 0 1

/-- The closed unit disc `cuspDisc` is `ℬ_cusp`-convex (`\widehat{K}^{ℬ_cusp} = K`). -/
theorem isAlgConvex_cuspDisc : IsAlgConvex cuspAlgebra cuspDisc := by
  refine (subset_algHull cuspAlgebra cuspDisc).antisymm' fun z hz ↦ ?_
  by_contra hz_not; have hgt : 1 < ‖z 0‖ := lt_of_not_ge hz_not
  have heval (w : Fin 1 → ℂ) :
      ‖eval w (monomial (Finsupp.single (0 : Fin 1) 2) (1 : ℂ))‖ = ‖w 0‖ ^ 2 := by
    rw [eval_monomial, one_mul, Finsupp.prod_single_index (by simp), norm_pow]
  have hle := hz (monomial (Finsupp.single 0 2) (1 : ℂ)) (Algebra.subset_adjoin (by simp)) 1
    fun w hw ↦ by rw [heval]; exact pow_le_one₀ (norm_nonneg _) hw
  rw [heval] at hle; have h1lt : 1 < ‖z 0‖ ^ 2 := one_lt_pow₀ hgt (by decide); linarith

private lemma no_deg_one_of_mem_cuspAlgebra {p : MvPolynomial (Fin 1) ℂ} (hp : p ∈ cuspAlgebra) :
    ∀ α ∈ p.support, α 0 ≠ 1 := by
  change p ∈ Algebra.adjoin ℂ
    {monomial (Finsupp.single 0 2) (1 : ℂ), monomial (Finsupp.single 0 3) (1 : ℂ)} at hp
  induction hp using Algebra.adjoin_induction with
  | mem x hx => rcases hx with rfl | rfl <;>
      (intro α hα; rw [support_monomial] at hα; split_ifs at hα <;> simp_all)
  | algebraMap c => intro α hα; rw [algebraMap_eq, support_C] at hα; split_ifs at hα <;> simp_all
  | add x y _ _ ihx ihy =>
    intro α hα; rcases Finset.mem_union.mp (support_add hα) with h | h; exacts [ihx α h, ihy α h]
  | mul x y _ _ ihx ihy =>
    intro γ hγ; obtain ⟨α, hα, β, hβ, rfl⟩ := Finset.mem_add.mp (support_mul x y hγ)
    have := ihx α hα; have := ihy β hβ; simp only [Finsupp.add_apply]; omega

/-- A monomial `z^α` lies in `ℂ[z², z³]` iff `α₀ = 0` or `α₀ ≥ 2`. -/
theorem monomial_mem_cuspAlgebra_iff {α : Fin 1 →₀ ℕ} :
    monomial α (1 : ℂ) ∈ cuspAlgebra ↔ 2 ≤ α 0 ∨ α 0 = 0 := by
  refine ⟨fun hmem ↦ by have := no_deg_one_of_mem_cuspAlgebra hmem α (by simp); omega, ?_⟩
  rintro (hge | h0)
  · have hdecomp : α = (α 0 / 2 - α 0 % 2) • Finsupp.single 0 2 +
        (α 0 % 2) • Finsupp.single 0 3 := Finsupp.ext fun i ↦ by
      fin_cases i; simp [Finsupp.add_apply, smul_eq_mul]; omega
    rw [show monomial α (1 : ℂ) = (monomial (Finsupp.single 0 2) (1 : ℂ)) ^ (α 0 / 2 - α 0 % 2) *
        (monomial (Finsupp.single 0 3) (1 : ℂ)) ^ (α 0 % 2) by
      rw [monomial_pow, monomial_pow, one_pow, one_pow, monomial_mul_monomial, mul_one,
        ← hdecomp]]
    exact Subalgebra.mul_mem _ (Subalgebra.pow_mem _ (Algebra.subset_adjoin (by simp)) _)
      (Subalgebra.pow_mem _ (Algebra.subset_adjoin (by simp)) _)
  · have hα0 : α = 0 := Finsupp.ext fun i ↦ by fin_cases i; exact h0
    rw [hα0, monomial_zero']
    exact Subalgebra.algebraMap_mem _ 1

/-- The good exponent set of `ℂ[z², z³]` is `{β : 2 ≤ β₀}`. -/
theorem mem_goodExponents_cuspAlgebra_iff {β : Fin 1 →₀ ℕ} :
    β ∈ goodExponents cuspAlgebra ↔ 2 ≤ β 0 := by
  simp [mem_goodExponents_iff, monomial_mem_cuspAlgebra_iff]; omega

/-- The good coordinate locus of `ℂ[z², z³]` is `ℂ*`. -/
theorem goodLocus_cuspAlgebra_eq : goodLocus cuspAlgebra = {z : Fin 1 → ℂ | z 0 ≠ 0} := by
  ext z; simp only [mem_goodLocus_iff, mem_goodExponents_cuspAlgebra_iff, eval_monomial, one_mul,
    Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Finset.univ_unique, Fin.default_eq_zero,
    Fin.isValue, Finset.prod_singleton, Set.mem_ofPred_eq]
  exact ⟨fun ⟨β, hβ, hne⟩ hz0 ↦ hne (by rw [hz0, zero_pow (by omega)]),
    fun hz0 ↦ ⟨Finsupp.single 0 2, by simp, by simp [hz0]⟩⟩

/-- The closed unit disc is not contained in `U_{ℬ_cusp} = ℂ*`. -/
theorem not_cuspDisc_subset_goodLocus : ¬ cuspDisc ⊆ goodLocus cuspAlgebra := by
  intro hsub; have h0 : (0 : Fin 1 → ℂ) ∈ goodLocus cuspAlgebra := hsub (by simp [cuspDisc])
  rw [goodLocus_cuspAlgebra_eq] at h0; simp at h0

private lemma eval_single_eq_sum (b : MvPolynomial (Fin 1) ℂ) :
    (fun t : ℂ ↦ eval ![t] b) = fun t : ℂ ↦ ∑ α ∈ b.support, b.coeff α * t ^ (α 0) := by
  ext t; rw [MvPolynomial.eval_eq']
  exact Finset.sum_congr rfl fun α _ ↦ by simp [Finset.univ_unique]

private lemma deriv_eval_cuspAlgebra_eq_zero {b : MvPolynomial (Fin 1) ℂ} (hb : b ∈ cuspAlgebra) :
    deriv (fun t : ℂ ↦ eval ![t] b) 0 = 0 := by
  rw [eval_single_eq_sum]
  refine (HasDerivAt.fun_sum (u := b.support)
    (A := fun α (t : ℂ) ↦ b.coeff α * t ^ (α 0)) (A' := fun _ ↦ 0)
    fun α hα ↦ ?_).deriv.trans (by simp)
  have hne1 : α 0 ≠ 1 := no_deg_one_of_mem_cuspAlgebra hb α hα
  have hd := (hasDerivAt_pow (α 0) (0 : ℂ)).const_mul (b.coeff α)
  rcases Nat.eq_zero_or_pos (α 0) with h0 | hpos
  · simpa [h0] using hd
  · simpa [zero_pow (by omega : α 0 - 1 ≠ 0)] using hd

/-- **Example 3.5**: On the closed unit disc `K`, the coordinate function
`f(z) = z₀` cannot be approximated uniformly by elements of `ℬ_cusp = ℂ[z², z³]`. -/
theorem not_approx_coord_on_cuspDisc :
    ¬ ∀ ε : ℝ, 0 < ε → ∃ b ∈ cuspAlgebra, ∀ z ∈ cuspDisc, ‖eval z b - z 0‖ < ε := by
  intro happ; obtain ⟨b, hb, hb_app⟩ := happ (1 / 2) (by norm_num)
  let g : ℂ → ℂ := fun t ↦ eval ![t] b - t
  have heval_diff : Differentiable ℂ (fun t : ℂ ↦ eval ![t] b) := by
    rw [eval_single_eq_sum]
    exact Differentiable.fun_sum fun α _ ↦ (differentiable_id.pow _).const_mul _
  have hbound : ‖deriv g 0‖ ≤ (1 / 2) / 1 := by
    refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (F := ℂ) zero_lt_one
      (heval_diff.sub differentiable_id).differentiableOn.diffContOnCl fun t ht ↦ ?_
    rw [Metric.mem_sphere, dist_zero_right] at ht
    simpa [g] using (hb_app ![t] (by simp [cuspDisc, ht])).le
  have hderiv_g : deriv g 0 = -1 := by
    have hd := ((heval_diff 0).hasDerivAt.sub (hasDerivAt_id (0 : ℂ))).deriv
    change deriv g 0 = deriv (fun t : ℂ ↦ eval ![t] b) 0 - 1 at hd
    rw [hd, deriv_eval_cuspAlgebra_eq_zero hb, zero_sub]
  rw [hderiv_g, norm_neg, norm_one] at hbound; linarith

/-- **Example 3.5**: The cuspidal semigroup `{0, 2, 3, …}` is not of the
form `M_Γ = Γ ∩ ℕ` for any exponent cone `Γ ⊆ ℝ₊¹`. -/
theorem cusp_monoid_ne_coneMonoid (Γ : ConvexCone ℝ (Fin 1 → ℝ)) (hΓ : IsExponentCone Γ) :
    {α : Fin 1 →₀ ℕ | 2 ≤ α 0 ∨ α 0 = 0} ≠
      (coneMonoid Γ hΓ.zero_mem : Set (Fin 1 →₀ ℕ)) := by
  intro heq
  have h2 : Finsupp.single (0 : Fin 1) 2 ∈ coneMonoid Γ hΓ.zero_mem := by
    rw [← SetLike.mem_coe, ← heq]; exact Or.inl (by simp)
  have h1Γ : toRealVec (Finsupp.single (0 : Fin 1) 1) ∈ Γ := by
    rw [show toRealVec (Finsupp.single (0 : Fin 1) 1) =
        (1 / 2 : ℝ) • toRealVec (Finsupp.single (0 : Fin 1) 2) by
      ext i; fin_cases i; simp]
    exact Γ.smul_mem (by norm_num) h2
  have h1 : Finsupp.single (0 : Fin 1) 1 ∈ (coneMonoid Γ hΓ.zero_mem : Set (Fin 1 →₀ ℕ)) := h1Γ
  rw [← heq] at h1
  simp at h1

end CuspExample

/-! ### Example 3.6: The Quadric-Cone Three-Faces Example -/

section ThreeFacesExample

/-- The three-dimensional rational polyhedral cone `Γ = {x ∈ ℝ₊³ : x₂ ≤ x₀ + x₁}`. -/
def threeFacesCone : ConvexCone ℝ (Fin 3 → ℝ) where
  carrier := {x | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ 0 ≤ x 2 ∧ x 2 ≤ x 0 + x 1}
  smul_mem' c hc _ hx := ⟨mul_nonneg hc.le hx.1, mul_nonneg hc.le hx.2.1,
    mul_nonneg hc.le hx.2.2.1, by simp only [Pi.smul_apply, smul_eq_mul, ← mul_add]
                                  exact mul_le_mul_of_nonneg_left hx.2.2.2 hc.le⟩
  add_mem' _ hx _ hy := ⟨add_nonneg hx.1 hy.1, add_nonneg hx.2.1 hy.2.1,
    add_nonneg hx.2.2.1 hy.2.2.1, by simp only [Pi.add_apply]; linarith [hx.2.2.2, hy.2.2.2]⟩

/-- `threeFacesCone` is an exponent cone in `ℝ₊³`. -/
theorem isExponentCone_threeFacesCone : IsExponentCone threeFacesCone where
  zero_mem := by simp [threeFacesCone]
  subset_positiveOrthant x hx i := by fin_cases i; exacts [hx.1, hx.2.1, hx.2.2.1]

/-- The four monomial exponents `(1,0,0)`, `(0,1,0)`, `(1,0,1)`, `(0,1,1)` generating
`𝒫^{threeFacesCone}`. -/
noncomputable def threeFacesGenerators : Fin 4 → (Fin 3 →₀ ℕ) :=
  ![Finsupp.single 0 1, Finsupp.single 1 1,
    Finsupp.single 0 1 + Finsupp.single 2 1, Finsupp.single 1 1 + Finsupp.single 2 1]

/-- The affine quadric cone `Y = {w ∈ ℂ⁴ : w₀ w₃ = w₁ w₂}`. -/
def threeFacesQuadric : Set (Fin 4 → ℂ) := {w | w 0 * w 3 = w 1 * w 2}

private lemma mem_hull_insert_zero_range_iff {m n : ℕ} (w : Fin m → (Fin n → ℝ))
    {x : Fin n → ℝ} :
    x ∈ ConvexCone.hull ℝ (insert (0 : Fin n → ℝ) (Set.range w)) ↔
      ∃ t : Fin m → ℝ, (∀ l, 0 ≤ t l) ∧ x = ∑ l : Fin m, t l • w l := by
  refine ⟨fun hx ↦ ?_, ?_⟩
  · let C : ConvexCone ℝ (Fin n → ℝ) :=
      { carrier := {y | ∃ t : Fin m → ℝ, (∀ l, 0 ≤ t l) ∧ y = ∑ l : Fin m, t l • w l}
        smul_mem' := by
          rintro c hc _ ⟨t, ht, rfl⟩
          refine ⟨fun l ↦ c * t l, fun l ↦ mul_nonneg hc.le (ht l), ?_⟩
          rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun l _ ↦ smul_smul c (t l) (w l)
        add_mem' := by
          rintro _ ⟨t₁, ht₁, rfl⟩ _ ⟨t₂, ht₂, rfl⟩
          refine ⟨fun l ↦ t₁ l + t₂ l, fun l ↦ add_nonneg (ht₁ l) (ht₂ l), ?_⟩
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun l _ ↦ (add_smul (t₁ l) (t₂ l) (w l)).symm }
    refine ConvexCone.hull_min (C := C) ?_ hx; rintro y (rfl | ⟨l, rfl⟩)
    · exact ⟨0, fun _ ↦ le_rfl, by simp⟩
    · refine ⟨Pi.single l 1, fun j ↦ by by_cases hjl : j = l <;> simp [hjl], ?_⟩
      simp [Pi.single_apply]
  · rintro ⟨t, ht, rfl⟩
    let H := ConvexCone.hull ℝ (insert (0 : Fin n → ℝ) (Set.range w))
    have h0H : (0 : Fin n → ℝ) ∈ H := ConvexCone.subset_hull (Or.inl rfl)
    induction (Finset.univ : Finset (Fin m)) using Finset.induction_on with
    | empty => simpa using h0H
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]; refine H.add_mem ?_ ih
      rcases (ht a).eq_or_lt with hta0 | htapos
      · rw [← hta0, zero_smul]; exact h0H
      · exact H.smul_mem htapos (ConvexCone.subset_hull (Or.inr ⟨a, rfl⟩))

/-- `threeFacesCone` is a rational polyhedral cone in `ℝ₊³`. -/
theorem isRationalPolyhedralCone_threeFacesCone : IsRationalPolyhedralCone threeFacesCone := by
  let v : Fin 4 → (Fin 3 → ℚ) := ![![1, 0, 0], ![0, 1, 0], ![1, 0, 1], ![0, 1, 1]]
  refine ⟨4, v, ?_⟩; ext x; simp only [SetLike.mem_coe, mem_hull_insert_zero_range_iff]
  change (0 ≤ x 0 ∧ 0 ≤ x 1 ∧ 0 ≤ x 2 ∧ x 2 ≤ x 0 + x 1) ↔
    ∃ t : Fin 4 → ℝ, (∀ l, 0 ≤ t l) ∧ x = ∑ l : Fin 4, t l • fun i ↦ (v l i : ℝ)
  refine ⟨fun ⟨hx0, hx1, hx2, hx_sum⟩ ↦ ?_, fun ⟨t, ht, hx_eq⟩ ↦ ?_⟩
  · let c0 : ℝ := min (x 0) (x 2); let c1 : ℝ := x 2 - c0
    refine ⟨![x 0 - c0, x 1 - c1, c0, c1], fun l ↦ ?_, funext fun i ↦ ?_⟩
    · fin_cases l <;> dsimp [c0, c1]
      · exact sub_nonneg.mpr (min_le_left _ _)
      · rcases le_total (x 0) (x 2) with h | h
        · simp [min_eq_left h]; linarith
        · simp [min_eq_right h]; linarith
      · exact le_min hx0 hx2
      · exact sub_nonneg.mpr (min_le_right _ _)
    · fin_cases i <;> simp [Fin.sum_univ_four, v, c0, c1]
  · rw [hx_eq]
    have := ht 0; have := ht 1; have := ht 2; have := ht 3
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [Fin.sum_univ_four, v] <;> linarith

/-- `𝒫^Γ = ℂ[z₀, z₁, z₀ z₂, z₁ z₂]` for `Γ = {x ∈ ℝ₊³ : x₂ ≤ x₀ + x₁}`. -/
theorem polyCone_threeFacesCone_eq :
    polyCone threeFacesCone isExponentCone_threeFacesCone.zero_mem =
      Algebra.adjoin ℂ
        {X (0 : Fin 3), X (1 : Fin 3), X (0 : Fin 3) * X (2 : Fin 3),
          X (1 : Fin 3) * X (2 : Fin 3)} := by
  let Sgen : Set (MvPolynomial (Fin 3) ℂ) :=
    {X (0 : Fin 3), X (1 : Fin 3), X (0 : Fin 3) * X (2 : Fin 3),
      X (1 : Fin 3) * X (2 : Fin 3)}
  change _ = Algebra.adjoin ℂ Sgen
  refine le_antisymm (fun p hp ↦ ?_) (Algebra.adjoin_le_iff.mpr ?_)
  · rw [mem_polyCone_iff] at hp; rw [p.as_sum]; refine Subalgebra.sum_mem _ fun α hα ↦ ?_
    have hle : α 2 ≤ α 0 + α 1 := by
      have hreal : (α 2 : ℝ) ≤ (α 0 : ℝ) + (α 1 : ℝ) := by
        simpa [toRealVec_apply] using (hp α hα).2.2.2
      exact_mod_cast hreal
    let c0 : ℕ := min (α 0) (α 2); let c1 : ℕ := α 2 - c0
    have hα_decomp : α = (α 0 - c0) • Finsupp.single 0 1 + (α 1 - c1) • Finsupp.single 1 1 +
        c0 • (Finsupp.single 0 1 + Finsupp.single 2 1) +
        c1 • (Finsupp.single 1 1 + Finsupp.single 2 1) := by
      ext i
      fin_cases i
      · simp [c0, c1, Finsupp.add_apply]
      · simp [c0, c1, Finsupp.add_apply]; omega
      · simp [c0, c1, Finsupp.add_apply]
    rw [show monomial α (p.coeff α) = C (p.coeff α) *
        (X (0 : Fin 3) ^ (α 0 - c0) * X (1 : Fin 3) ^ (α 1 - c1) *
          (X (0 : Fin 3) * X (2 : Fin 3)) ^ c0 * (X (1 : Fin 3) * X (2 : Fin 3)) ^ c1) by
      rw [X, X, X, monomial_mul_monomial, monomial_mul_monomial, monomial_pow, monomial_pow,
        monomial_pow, monomial_pow, monomial_mul_monomial, monomial_mul_monomial,
        monomial_mul_monomial, ← hα_decomp]; simp [C_mul_monomial]]
    have hpow {q : MvPolynomial (Fin 3) ℂ} (hq : q ∈ Sgen) (k : ℕ) :
        q ^ k ∈ Algebra.adjoin ℂ Sgen :=
      Subalgebra.pow_mem _ (Algebra.subset_adjoin hq) k
    exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) (Subalgebra.mul_mem _
      (Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (hpow (by simp [Sgen]) _)
        (hpow (by simp [Sgen]) _)) (hpow (by simp [Sgen]) _)) (hpow (by simp [Sgen]) _))
  · rintro p (rfl | rfl | rfl | rfl) <;> rw [SetLike.mem_coe, mem_polyCone_iff] <;>
      intro α hα <;> simp only [X, monomial_mul_monomial, mul_one, support_monomial, one_ne_zero,
        ↓reduceIte, Finset.mem_singleton] at hα <;> subst hα <;>
      refine ⟨Nat.cast_nonneg _, Nat.cast_nonneg _, Nat.cast_nonneg _, by simp⟩

/-- Generator form `𝒫^Γ = ℂ[z^{threeFacesGenerators i}]`. -/
theorem polyCone_threeFacesCone_eq_adjoin_generators :
    polyCone threeFacesCone isExponentCone_threeFacesCone.zero_mem =
      Algebra.adjoin ℂ (Set.range fun i : Fin 4 ↦ monomial (threeFacesGenerators i) (1 : ℂ)) := by
  rw [polyCone_threeFacesCone_eq]
  congr 1
  ext p
  simp only [Set.mem_range, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨0, by simp [threeFacesGenerators, X]⟩
    · exact ⟨1, by simp [threeFacesGenerators, X]⟩
    · exact ⟨2, by simp [threeFacesGenerators, X, monomial_mul_monomial]⟩
    · exact ⟨3, by simp [threeFacesGenerators, X, monomial_mul_monomial]⟩
  · rintro ⟨i, rfl⟩
    fin_cases i
    · exact Or.inl (by simp [threeFacesGenerators, X])
    · exact Or.inr (Or.inl (by simp [threeFacesGenerators, X]))
    · exact Or.inr (Or.inr (Or.inl (by simp [threeFacesGenerators, X, monomial_mul_monomial])))
    · exact Or.inr (Or.inr (Or.inr (by simp [threeFacesGenerators, X, monomial_mul_monomial])))

private lemma monomialMap_threeFacesGenerators_apply (z : Fin 3 → ℂ) :
    monomialMap threeFacesGenerators z = ![z 0, z 1, z 0 * z 2, z 1 * z 2] := by
  ext i
  fin_cases i <;>
    simp [monomialMap_apply, threeFacesGenerators, eval_monomial,
      Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_three]

/-- **Example 3.6**: The image `π(ℂ³)` under
`π(z) = (z₀, z₁, z₀ z₂, z₁ z₂)` is dense in the quadric cone `Y = {w₀ w₃ = w₁ w₂}`. -/
theorem closure_range_monomialMap_threeFacesGenerators :
    closure (Set.range (monomialMap threeFacesGenerators)) = threeFacesQuadric := by
  have hclosed : IsClosed threeFacesQuadric :=
    isClosed_eq ((continuous_apply 0).mul (continuous_apply 3))
      ((continuous_apply 1).mul (continuous_apply 2))
  refine subset_antisymm (hclosed.closure_subset_iff.mpr ?_) fun w (hw : w 0 * w 3 = w 1 * w 2) ↦ ?_
  · rintro _ ⟨z, rfl⟩
    rw [monomialMap_threeFacesGenerators_apply]
    change z 0 * (z 1 * z 2) = z 1 * (z 0 * z 2)
    ring
  · by_cases hw0 : w 0 ≠ 0
    · refine subset_closure ⟨![w 0, w 1, w 2 / w 0], ?_⟩
      rw [monomialMap_threeFacesGenerators_apply]
      ext i
      fin_cases i
      · rfl
      · rfl
      · change w 0 * (w 2 / w 0) = w 2; exact mul_div_cancel₀ _ hw0
      · change w 1 * (w 2 / w 0) = w 3
        calc w 1 * (w 2 / w 0) = (w 1 * w 2) / w 0 := by ring
          _ = (w 0 * w 3) / w 0 := by rw [hw]
          _ = w 3 := mul_div_cancel_left₀ _ hw0
    · rw [not_not] at hw0
      by_cases hw1 : w 1 ≠ 0
      · have hw2 : w 2 = 0 := by
          rw [hw0, zero_mul] at hw
          exact (mul_eq_zero.mp hw.symm).resolve_left hw1
        refine subset_closure ⟨![0, w 1, w 3 / w 1], ?_⟩
        rw [monomialMap_threeFacesGenerators_apply]
        ext i
        fin_cases i
        · exact hw0.symm
        · rfl
        · simp [hw2]
        · change w 1 * (w 3 / w 1) = w 3; exact mul_div_cancel₀ _ hw1
      · rw [not_not] at hw1
        rw [Metric.mem_closure_iff]
        intro ε hε
        let R : ℝ := max ‖w 2‖ ‖w 3‖ + 1
        have hR : 0 < R := by positivity
        let t : ℝ := (2 * R) / ε
        have ht : 0 < t := div_pos (by linarith) hε
        have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
        let z : Fin 3 → ℂ := ![w 2 / (t : ℂ), w 3 / (t : ℂ), (t : ℂ)]
        refine ⟨monomialMap threeFacesGenerators z, ⟨z, rfl⟩, ?_⟩
        rw [monomialMap_threeFacesGenerators_apply, dist_pi_lt_iff hε]
        intro i
        fin_cases i
        · change dist (w 0) (w 2 / (t : ℂ)) < ε
          rw [hw0, dist_zero_left, norm_div, Complex.norm_real, Real.norm_of_nonneg ht.le]
          calc ‖w 2‖ / t ≤ R / t :=
                div_le_div_of_nonneg_right (by linarith [le_max_left ‖w 2‖ ‖w 3‖]) ht.le
            _ = ε / 2 := by dsimp [t]; field_simp [hR.ne', hε.ne']
            _ < ε := half_lt_self hε
        · change dist (w 1) (w 3 / (t : ℂ)) < ε
          rw [hw1, dist_zero_left, norm_div, Complex.norm_real, Real.norm_of_nonneg ht.le]
          calc ‖w 3‖ / t ≤ R / t :=
                div_le_div_of_nonneg_right (by linarith [le_max_right ‖w 2‖ ‖w 3‖]) ht.le
            _ = ε / 2 := by dsimp [t]; field_simp [hR.ne', hε.ne']
            _ < ε := half_lt_self hε
        · change dist (w 2) (w 2 / (t : ℂ) * (t : ℂ)) < ε
          rw [div_mul_cancel₀ _ htC, dist_self]
          exact hε
        · change dist (w 3) (w 3 / (t : ℂ) * (t : ℂ)) < ε
          rw [div_mul_cancel₀ _ htC, dist_self]
          exact hε

private noncomputable def threeFacesTopEval (w : Fin 4 → ℂ) (p : MvPolynomial (Fin 3) ℂ) : ℂ :=
  ∑ α ∈ p.support, if α 2 = α 0 + α 1 then p.coeff α * w 2 ^ α 0 * w 3 ^ α 1 else 0

private lemma threeFacesTopEval_monomial (w : Fin 4 → ℂ) (α : Fin 3 →₀ ℕ) (c : ℂ) :
    threeFacesTopEval w (monomial α c) =
      if α 2 = α 0 + α 1 then c * w 2 ^ α 0 * w 3 ^ α 1 else 0 := by
  classical
  by_cases hc : c = 0
  · simp [threeFacesTopEval, hc]
  · simp [threeFacesTopEval, support_monomial, hc]

private lemma threeFacesTopEval_add (w : Fin 4 → ℂ) (p q : MvPolynomial (Fin 3) ℂ) :
    threeFacesTopEval w (p + q) = threeFacesTopEval w p + threeFacesTopEval w q := by
  classical
  let s := p.support ∪ q.support
  have hsum (r : MvPolynomial (Fin 3) ℂ) (hr : r.support ⊆ s) :
      threeFacesTopEval w r =
        ∑ α ∈ s, if α 2 = α 0 + α 1 then r.coeff α * w 2 ^ α 0 * w 3 ^ α 1 else 0 := by
    refine Finset.sum_subset hr fun α _ hα ↦ ?_
    simp [Finsupp.notMem_support_iff.mp hα]
  rw [hsum (p + q) support_add, hsum p Finset.subset_union_left,
    hsum q Finset.subset_union_right, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  split_ifs <;> simp [add_mul]

private lemma threeFacesTopEval_sum {ι : Type*} (w : Fin 4 → ℂ) (s : Finset ι)
    (f : ι → MvPolynomial (Fin 3) ℂ) :
    threeFacesTopEval w (∑ i ∈ s, f i) = ∑ i ∈ s, threeFacesTopEval w (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [threeFacesTopEval]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, threeFacesTopEval_add, ih]

private lemma threeFacesTopEval_mul (w : Fin 4 → ℂ) {p q : MvPolynomial (Fin 3) ℂ}
    (hp : p ∈ polyCone threeFacesCone isExponentCone_threeFacesCone.zero_mem)
    (hq : q ∈ polyCone threeFacesCone isExponentCone_threeFacesCone.zero_mem) :
    threeFacesTopEval w (p * q) = threeFacesTopEval w p * threeFacesTopEval w q := by
  have hpq : p * q = ∑ α ∈ p.support, ∑ β ∈ q.support,
      monomial (α + β) (p.coeff α * q.coeff β) := by
    conv_lhs => rw [p.as_sum, q.as_sum, Finset.sum_mul]
    simp only [Finset.mul_sum, monomial_mul_monomial]
  rw [hpq, threeFacesTopEval_sum]
  simp_rw [threeFacesTopEval_sum, threeFacesTopEval_monomial]
  rw [threeFacesTopEval, threeFacesTopEval, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun α hα ↦ Finset.sum_congr rfl fun β hβ ↦ ?_
  have hα_le : α 2 ≤ α 0 + α 1 := by
    exact_mod_cast (by simpa [toRealVec_apply] using ((mem_polyCone_iff.1 hp) α hα).2.2.2 :
      (α 2 : ℝ) ≤ (α 0 : ℝ) + (α 1 : ℝ))
  have hβ_le : β 2 ≤ β 0 + β 1 := by
    exact_mod_cast (by simpa [toRealVec_apply] using ((mem_polyCone_iff.1 hq) β hβ).2.2.2 :
      (β 2 : ℝ) ≤ (β 0 : ℝ) + (β 1 : ℝ))
  have hiff : (α + β) 2 = (α + β) 0 + (α + β) 1 ↔ α 2 = α 0 + α 1 ∧ β 2 = β 0 + β 1 := by
    simp only [Finsupp.add_apply]; omega
  by_cases ha : α 2 = α 0 + α 1 <;> by_cases hb : β 2 = β 0 + β 1
  · have hab : (α + β) 2 = (α + β) 0 + (α + β) 1 := hiff.2 ⟨ha, hb⟩
    simp only [hab, ha, hb, ↓reduceIte, Finsupp.add_apply, pow_add]; ring
  · have hab : (α + β) 2 ≠ (α + β) 0 + (α + β) 1 := fun h ↦ hb (hiff.1 h).2
    simp only [hab, hb, ↓reduceIte, mul_zero]
  · have hab : (α + β) 2 ≠ (α + β) 0 + (α + β) 1 := fun h ↦ ha (hiff.1 h).1
    simp only [hab, ha, ↓reduceIte, zero_mul]
  · have hab : (α + β) 2 ≠ (α + β) 0 + (α + β) 1 := fun h ↦ ha (hiff.1 h).1
    simp only [hab, ha, ↓reduceIte, zero_mul]

/-- **Example 3.6**: The good exponent set of `threeFacesCone` is
`{β : β₂ < β₀ + β₁}`. -/
theorem mem_goodExponentsCone_threeFacesCone_iff {β : Fin 3 →₀ ℕ} :
    β ∈ goodExponentsCone threeFacesCone isExponentCone_threeFacesCone.zero_mem ↔
      β 2 < β 0 + β 1 := by
  rw [mem_goodExponentsCone_iff]
  refine ⟨fun ⟨_, h⟩ ↦ Nat.lt_of_add_one_le (by exact_mod_cast (by
      simpa [toRealVec_apply] using (h 2).2.2.2 : (β 2 : ℝ) + 1 ≤ (β 0 : ℝ) + (β 1 : ℝ))),
    fun hlt ↦ ⟨⟨Nat.cast_nonneg _, Nat.cast_nonneg _, Nat.cast_nonneg _,
      by simp only [toRealVec_apply]; exact_mod_cast hlt.le⟩, fun j ↦ ?_⟩⟩
  fin_cases j <;> refine ⟨Nat.cast_nonneg _, Nat.cast_nonneg _, Nat.cast_nonneg _, ?_⟩ <;>
      simp only [toRealVec_apply, Finsupp.add_apply, Finsupp.single_apply] <;> norm_num
  · exact_mod_cast (by omega : β 2 ≤ (β 0 + 1) + β 1)
  · exact_mod_cast (by omega : β 2 ≤ β 0 + (β 1 + 1))
  · exact_mod_cast (by omega : β 2 + 1 ≤ β 0 + β 1)

/-- **Example 3.6**: Any point `w = (0, 0, w₂, w₃) ∈ Y` with
`(w₂, w₃) ≠ (0, 0)` has no preimage in `ℂ³`, and defines a character of `𝒫^Γ` annihilating all
good monomials `z^β` (`β ∈ G_Γ`). -/
theorem notMem_range_monomialMap_threeFacesGenerators_and_exists_algHom
    {w : Fin 4 → ℂ} (hw0 : w 0 = 0) (hw1 : w 1 = 0) (hne : w 2 ≠ 0 ∨ w 3 ≠ 0) :
    w ∈ threeFacesQuadric ∧
    w ∉ Set.range (monomialMap threeFacesGenerators) ∧
    ∃ φ : polyCone threeFacesCone isExponentCone_threeFacesCone.zero_mem →ₐ[ℂ] ℂ,
      (∀ i : Fin 4,
        φ ⟨monomial (threeFacesGenerators i) (1 : ℂ),
          polyCone_threeFacesCone_eq_adjoin_generators ▸
            Algebra.subset_adjoin ⟨i, rfl⟩⟩ = w i) ∧
      ∀ β : Fin 3 →₀ ℕ,
        (hβ : β ∈ goodExponentsCone threeFacesCone isExponentCone_threeFacesCone.zero_mem) →
        φ ⟨monomial β (1 : ℂ),
          monomial_mem_polyCone (mem_goodExponentsCone_iff.1 hβ).1 1⟩ = 0 := by
  refine ⟨by change w 0 * w 3 = w 1 * w 2; simp [hw0, hw1], ?_, ?_⟩
  · rintro ⟨z, hz⟩
    rw [monomialMap_threeFacesGenerators_apply] at hz
    have hz0 : z 0 = 0 := by simpa [hw0] using congr_fun hz 0
    have hz1 : z 1 = 0 := by simpa [hw1] using congr_fun hz 1
    rcases hne with h2 | h3
    · exact h2 (by simpa [hz0] using (congr_fun hz 2).symm)
    · exact h3 (by simpa [hz1] using (congr_fun hz 3).symm)
  · let φ : polyCone threeFacesCone isExponentCone_threeFacesCone.zero_mem →ₐ[ℂ] ℂ :=
      { toFun := fun p ↦ threeFacesTopEval w p.1
        map_one' := by
          change threeFacesTopEval w (1 : MvPolynomial (Fin 3) ℂ) = 1
          rw [← MvPolynomial.C_1, C_apply, threeFacesTopEval_monomial]
          simp
        map_mul' := fun p q ↦ threeFacesTopEval_mul w p.2 q.2
        map_zero' := by simp [threeFacesTopEval]
        map_add' := fun p q ↦ threeFacesTopEval_add w p.1 q.1
        commutes' := fun c ↦ by
          change threeFacesTopEval w (C c) = c
          rw [C_apply, threeFacesTopEval_monomial]
          simp }
    refine ⟨φ, fun i ↦ ?_, fun β hβ ↦ ?_⟩
    · change threeFacesTopEval w (monomial (threeFacesGenerators i) (1 : ℂ)) = w i
      rw [threeFacesTopEval_monomial]
      fin_cases i
      · simp [threeFacesGenerators, hw0]
      · simp [threeFacesGenerators, hw1]
      · simp [threeFacesGenerators]
      · simp [threeFacesGenerators]
    · change threeFacesTopEval w (monomial β (1 : ℂ)) = 0
      rw [threeFacesTopEval_monomial]
      have hlt : β 2 < β 0 + β 1 := mem_goodExponentsCone_threeFacesCone_iff.1 hβ
      simp [hlt.ne]

/-- **Example 3.6**: The good coordinate locus of `threeFacesCone` is
`U_Γ = {z ∈ ℂ³ : z₀ ≠ 0 ∨ z₁ ≠ 0}`. -/
theorem goodLocusCone_threeFacesCone_eq :
    goodLocusCone threeFacesCone isExponentCone_threeFacesCone.zero_mem =
      {z : Fin 3 → ℂ | z 0 ≠ 0 ∨ z 1 ≠ 0} := by
  ext z; simp only [mem_goodLocusCone_iff, mem_goodExponentsCone_threeFacesCone_iff, eval_monomial,
    one_mul, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_three, Set.mem_ofPred_eq]
  refine ⟨fun ⟨β, hβ, hne⟩ ↦ ?_, ?_⟩
  · by_contra hboth; push Not at hboth; rcases hboth with ⟨hz0, hz1⟩
    by_cases hβ0 : β 0 = 0
    · apply hne; simp [hz1, zero_pow (by omega : β 1 ≠ 0)]
    · apply hne; simp [hz0, zero_pow hβ0]
  · rintro (hz0 | hz1)
    · refine ⟨Finsupp.single 0 1, ?_, ?_⟩
      · simp
      · simpa using hz0
    · refine ⟨Finsupp.single 1 1, ?_, ?_⟩
      · simp
      · simpa using hz1

/-- The compact `Γ`-convex set `K_{r,s} = {z ∈ ℂ³ : z₀ = 0, |z₁ - 2| ≤ r, |z₁ z₂| ≤ s}`. -/
def threeFacesBidiscSet (r s : ℝ) : Set (Fin 3 → ℂ) :=
  {z | z 0 = 0 ∧ ‖z 1 - 2‖ ≤ r ∧ ‖z 1 * z 2‖ ≤ s}

/-- For `0 < r < 2` and `0 < s`, `threeFacesBidiscSet r s` is compact. -/
theorem isCompact_threeFacesBidiscSet {r s : ℝ} (hr0 : 0 < r) (hr2 : r < 2) (hs : 0 < s) :
    IsCompact (threeFacesBidiscSet r s) := by
  have hcl : IsClosed (threeFacesBidiscSet r s) :=
    (isClosed_eq (continuous_apply 0) continuous_const).inter
      ((isClosed_le ((continuous_apply 1).sub continuous_const).norm continuous_const).inter
        (isClosed_le ((continuous_apply 1).mul (continuous_apply 2)).norm continuous_const))
  let R : ℝ := max (r + 2) (s / (2 - r))
  have hR : 0 ≤ R := le_trans (by linarith) (le_max_left _ _)
  refine (isCompact_closedBall (0 : Fin 3 → ℂ) R).of_isClosed_subset hcl ?_
  rintro z ⟨hz0, hz1, hz12⟩
  have htri : ‖(2 : ℂ)‖ ≤ ‖z 1‖ + ‖z 1 - 2‖ := by simpa using norm_sub_le (z 1) (z 1 - 2)
  norm_num at htri
  have h2r : 2 - r ≤ ‖z 1‖ := by linarith
  have hpos : 0 < 2 - r := by linarith
  rw [norm_mul] at hz12
  have hz0_n : ‖z 0‖ ≤ R := by simp [hz0, hR]
  have hz1_n : ‖z 1‖ ≤ R := by
    have := norm_add_le (z 1 - 2) 2
    simp only [sub_add_cancel, Complex.norm_ofNat] at this
    exact (show ‖z 1‖ ≤ r + 2 by linarith).trans (le_max_left _ _)
  have hz2_n : ‖z 2‖ ≤ R :=
    (((le_div_iff₀' (hpos.trans_le h2r)).mpr hz12).trans
      (div_le_div_of_nonneg_left hs.le hpos h2r)).trans (le_max_right _ _)
  rw [mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hR]
  intro i
  fin_cases i
  · exact hz0_n
  · exact hz1_n
  · exact hz2_n

/-- `threeFacesBidiscSet r s` is `threeFacesCone`-convex. -/
theorem isAlgConvex_threeFacesBidiscSet (r s : ℝ) :
    IsAlgConvex (polyCone threeFacesCone isExponentCone_threeFacesCone.zero_mem)
      (threeFacesBidiscSet r s) := by
  refine (subset_algHull _ _).antisymm' fun z hz ↦ ⟨?_, ?_, ?_⟩
  · have h0 := hz (X 0) (polyCone_threeFacesCone_eq ▸ Algebra.subset_adjoin (by simp)) 0
      fun w hw ↦ by simp [hw.1]
    simpa only [eval_X, norm_zero, norm_le_zero_iff] using h0
  · have h1 := hz (X 1 - C 2) (polyCone_threeFacesCone_eq ▸ Subalgebra.sub_mem _
      (Algebra.subset_adjoin (by simp)) (Subalgebra.algebraMap_mem _ _)) r
      fun w hw ↦ by simpa only [map_sub, eval_X, eval_C] using hw.2.1
    simpa only [map_sub, eval_X, eval_C] using h1
  · have h12 := hz (X 1 * X 2) (polyCone_threeFacesCone_eq ▸ Algebra.subset_adjoin (by simp)) s
      fun w hw ↦ by simpa only [map_mul, eval_X] using hw.2.2
    simpa only [map_mul, eval_X] using h12

/-- **Example 3.6**: For `r < 2`, the image of `threeFacesBidiscSet r s`
under `π` is the closed bidisc `{w ∈ ℂ⁴ : w₀ = 0, w₂ = 0, |w₁ - 2| ≤ r, |w₃| ≤ s}` in the
plane `{w₀ = w₂ = 0}`. -/
theorem image_threeFacesBidiscSet_eq {r s : ℝ} (hr2 : r < 2) :
    monomialMap threeFacesGenerators '' threeFacesBidiscSet r s =
      {w : Fin 4 → ℂ | w 0 = 0 ∧ w 2 = 0 ∧ ‖w 1 - 2‖ ≤ r ∧ ‖w 3‖ ≤ s} := by
  ext w
  rw [mem_image, mem_ofPred_eq]
  constructor
  · rintro ⟨z, ⟨hz0, hz1, hz12⟩, rfl⟩
    rw [monomialMap_threeFacesGenerators_apply]
    refine ⟨hz0, ?_, hz1, hz12⟩
    simp [hz0]
  · rintro ⟨hw0, hw2, hw1, hw3⟩
    have htri : ‖(2 : ℂ)‖ ≤ ‖w 1‖ + ‖w 1 - 2‖ := by simpa using norm_sub_le (w 1) (w 1 - 2)
    norm_num at htri
    have hw1_ne : w 1 ≠ 0 := norm_pos_iff.mp (by linarith)
    refine ⟨![0, w 1, w 3 / w 1], ⟨rfl, hw1, ?_⟩, ?_⟩
    · change ‖w 1 * (w 3 / w 1)‖ ≤ s
      rwa [mul_div_cancel₀ _ hw1_ne]
    · rw [monomialMap_threeFacesGenerators_apply]
      ext i
      fin_cases i
      · exact hw0.symm
      · rfl
      · simp [hw2]
      · change w 1 * (w 3 / w 1) = w 3; exact mul_div_cancel₀ _ hw1_ne

/-- `threeFacesBidiscSet r s` meets both coordinate hyperplanes `{z₀ = 0}` and `{z₂ = 0}`. -/
theorem threeFacesBidiscSet_meets_hyperplanes {r s : ℝ} (hr0 : 0 < r) (hs : 0 < s) :
    ∃ z ∈ threeFacesBidiscSet r s, z 0 = 0 ∧ z 2 = 0 :=
  ⟨![0, 2, 0], ⟨by simp, by simp [hr0.le], by simp [hs.le]⟩, by simp, by simp⟩

/-- **Example 3.6**: For `0 < r < 2` and `0 < s`, the Oka--Weil
property for `𝒫^{threeFacesCone}` holds on `threeFacesBidiscSet r s` by Theorem 3.4. -/
theorem hasOkaWeilProperty_threeFacesBidiscSet {r s : ℝ} (hr0 : 0 < r) (hr2 : r < 2)
    (hs : 0 < s) :
    HasOkaWeilProperty threeFacesCone isExponentCone_threeFacesCone.zero_mem
      (threeFacesBidiscSet r s) :=
  (rational_polyhedral_oka_weil_poly isExponentCone_threeFacesCone
    isRationalPolyhedralCone_threeFacesCone (isCompact_threeFacesBidiscSet hr0 hr2 hs)).2
    (isAlgConvex_threeFacesBidiscSet r s)

/-- The two-point set `{(1, 0, 0), (0, 1, 0)} ⊂ ℂ³`. -/
def threeFacesTwoPointSet : Set (Fin 3 → ℂ) := {![1, 0, 0], ![0, 1, 0]}

/-- `threeFacesTwoPointSet` is compact. -/
theorem isCompact_threeFacesTwoPointSet : IsCompact threeFacesTwoPointSet :=
  isCompact_singleton.insert _

/-- `threeFacesTwoPointSet` is `threeFacesCone`-convex. -/
theorem isAlgConvex_threeFacesTwoPointSet :
    IsAlgConvex (polyCone threeFacesCone isExponentCone_threeFacesCone.zero_mem)
      threeFacesTwoPointSet := by
  refine (subset_algHull _ _).antisymm' fun z hz ↦ ?_
  have hmem {p : MvPolynomial (Fin 3) ℂ}
      (hp : p ∈ ({X (0 : Fin 3), X (1 : Fin 3), X (0 : Fin 3) * X (2 : Fin 3),
        X (1 : Fin 3) * X (2 : Fin 3)} : Set _)) :
      p ∈ polyCone threeFacesCone isExponentCone_threeFacesCone.zero_mem :=
    polyCone_threeFacesCone_eq ▸ Algebra.subset_adjoin hp
  have hm0 := hmem (by simp : X (0 : Fin 3) ∈ _)
  have hm1 := hmem (by simp : X (1 : Fin 3) ∈ _)
  have hzero (p : MvPolynomial (Fin 3) ℂ)
      (hp : p ∈ polyCone threeFacesCone isExponentCone_threeFacesCone.zero_mem)
      (hp0 : ∀ w ∈ threeFacesTwoPointSet, eval w p = 0) : eval z p = 0 := by
    simpa only [norm_zero, norm_le_zero_iff] using hz p hp 0 fun w hw ↦ by simp [hp0 w hw]
  have hz02 : z 0 * z 2 = 0 := by
    have h := hzero (X 0 * X 2) (hmem (by simp)) (by rintro w (rfl | rfl) <;> simp)
    rwa [map_mul, eval_X, eval_X] at h
  have hz12 : z 1 * z 2 = 0 := by
    have h := hzero (X 1 * X 2) (hmem (by simp)) (by rintro w (rfl | rfl) <;> simp)
    rwa [map_mul, eval_X, eval_X] at h
  have hz01 : z 0 * z 1 = 0 := by
    have h := hzero (X 0 * X 1) (Subalgebra.mul_mem _ hm0 hm1)
      (by rintro w (rfl | rfl) <;> simp)
    rwa [map_mul, eval_X, eval_X] at h
  have hz_sum : z 0 + z 1 = 1 := by
    have h := hzero (X 0 + X 1 - 1)
      (Subalgebra.sub_mem _ (Subalgebra.add_mem _ hm0 hm1) (Subalgebra.one_mem _))
      (by rintro w (rfl | rfl) <;> simp)
    rwa [map_sub, map_add, map_one, eval_X, eval_X, sub_eq_zero] at h
  rcases mul_eq_zero.mp hz01 with hz0 | hz1
  · have hz1_eq : z 1 = 1 := by linear_combination hz_sum - hz0
    have hz2_eq : z 2 = 0 := by rw [hz1_eq, one_mul] at hz12; exact hz12
    right; ext i; fin_cases i <;> simp [hz0, hz1_eq, hz2_eq]
  · have hz0_eq : z 0 = 1 := by linear_combination hz_sum - hz1
    have hz2_eq : z 2 = 0 := by rw [hz0_eq, one_mul] at hz02; exact hz02
    left; ext i; fin_cases i <;> simp [hz0_eq, hz1, hz2_eq]

/-- `threeFacesTwoPointSet` meets all three coordinate hyperplanes in `ℂ³`. -/
theorem threeFacesTwoPointSet_meets_all_hyperplanes :
    (∃ z ∈ threeFacesTwoPointSet, z 0 = 0) ∧
    (∃ z ∈ threeFacesTwoPointSet, z 1 = 0) ∧
    (∃ z ∈ threeFacesTwoPointSet, z 2 = 0) :=
  ⟨⟨![0, 1, 0], Or.inr rfl, by simp⟩, ⟨![1, 0, 0], Or.inl rfl, by simp⟩,
   ⟨![1, 0, 0], Or.inl rfl, by simp⟩⟩

/-- **Example 3.6**: The Oka--Weil property for `𝒫^{threeFacesCone}`
holds on `threeFacesTwoPointSet` by Theorem 3.4. -/
theorem hasOkaWeilProperty_threeFacesTwoPointSet :
    HasOkaWeilProperty threeFacesCone isExponentCone_threeFacesCone.zero_mem
      threeFacesTwoPointSet :=
  (rational_polyhedral_oka_weil_poly isExponentCone_threeFacesCone
    isRationalPolyhedralCone_threeFacesCone isCompact_threeFacesTwoPointSet).2
    isAlgConvex_threeFacesTwoPointSet

/-- No compact `threeFacesCone`-convex set meets the axis `{z₀ = z₁ = 0}`. -/
theorem not_meets_axis_of_isAlgConvex_threeFacesCone {K : Set (Fin 3 → ℂ)}
    (hK : IsCompact K)
    (hconv : IsAlgConvex (polyCone threeFacesCone isExponentCone_threeFacesCone.zero_mem) K)
    {z : Fin 3 → ℂ} (hz : z ∈ K) : ¬ (z 0 = 0 ∧ z 1 = 0) := by
  have hzU := subset_goodLocus_of_isAlgConvex isExponentCone_threeFacesCone hK hconv hz
  rw [goodLocusCone_threeFacesCone_eq] at hzU
  rintro ⟨h0, h1⟩; rcases hzU with h | h <;> exact h ‹_›

end ThreeFacesExample

end Papers.arxiv_2610_21181
