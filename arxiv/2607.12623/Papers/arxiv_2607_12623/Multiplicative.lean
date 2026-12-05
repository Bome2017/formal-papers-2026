module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yongqi Fan, Xiaofei Qi, Jinchuan Hou,
   "Algebraic Maximal Numerical Range and its preservers of Triple Products on $C^*$-Algebras",
   arXiv:2607.12623, https://arxiv.org/abs/2607.12623. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.CStarAlgebra.ProjectionSpan
public import Papers.arxiv_2607_12623.Properties

/-!
# Multiplicativity of Product $V_0$-Preservers and $*$-Isomorphism Rigidity

This module establishes Section 3, Theorems 3.1 and 3.2 of Fan, Qi, and Hou, together with the
shared $C^*$-algebraic linearity, continuity, projection-preservation, and $*$-isomorphism rigidity
lemmas used to classify triple-product $V_0$-preservers:

1. **Triple-product $V_0$-preservers (Theorem 3.1)**: every surjective map $\Phi : A \to B$
   between unital complex $C^*$-algebras satisfying $V_0(\Phi(a)\Phi(b)\Phi(c)) = V_0(abc)$ for
   all $a, b, c \in A$ is injective, has central invertible image $u = \Phi(1_A) \in Z(B)$, and
   induces a unital multiplicative bijection $\Psi(a) = u^{-1}\Phi(a)$.
2. **General $n$-tuple $V_0$-preservers (Theorem 3.2)**: for every integer $n \ge 3$, every
   surjective map $\Phi : A \to B$ satisfying $V_0(\Phi(a_1)\cdots \Phi(a_n)) = V_0(a_1\cdots a_n)$
   is injective, has central invertible $u = \Phi(1_A) \in Z(B)$, satisfies the $m$-product power
   formula $\Phi(a_1)\cdots \Phi(a_m) = \Phi(a_1\cdots a_m) u^{m-1} = u^{m-1} \Phi(a_1\cdots a_m)$
   for all $m \ge 1$, and makes $\Psi = u^{-1}\Phi$ a unital multiplicative bijection.
3. **Shared $*$-isomorphism bridge**: central idempotents in $C^*$-algebras are projections,
   multiplicative bijections preserve the center, $V_0$-preserving multiplicative surjections are
   $\mathbb{C}$-homogeneous, $V_0$-preserving unital algebra isomorphisms preserve projections and
   have sequentially closed graph (hence are continuous), and under real rank zero an additive
   multiplicative $V_0$-preserving bijection promotes to a unital $*$-isomorphism.

## Main declarations

* `CStarAlgebra.prod_preserver_bijective_mul`: general $n \ge 3$-tuple product $V_0$-preserver
  theorem.
* `CStarAlgebra.triple_preserver_bijective_mul`: triple-product $V_0$-preserver theorem.
* `CStarAlgebra.center_mem_iff_of_bijective_mul`,
  `CStarAlgebra.isStarProjection_of_isIdempotentElem_mem_center`,
  `CStarAlgebra.map_smul_of_bijective_mul_algMaxNumericalRange`,
  `CStarAlgebra.isStarProjection_map_of_algEquiv_algMaxNumericalRange`,
  `CStarAlgebra.continuous_of_algHom_algMaxNumericalRange`,
  `CStarAlgebra.starAlgEquivOfAlgEquivMaxRange`,
  `CStarAlgebra.starAlgEquivOfBijectiveMulAddMaxRange`: shared $C^*$-algebraic
  rigidity infrastructure for $V_0$-preserving maps.

## Source correspondence

Formalization of Section 3 (Theorems 3.1–3.2 and shared Claims 1–2 and 4–7) of Yongqi Fan,
Xiaofei Qi, and Jinchuan Hou, *Algebraic Maximal Numerical Range and its preservers of Triple
Products on $C^*$-Algebras* (`arXiv:2607.12623`
`Algebraic_Maximal_Numerical_Range__and_preservers_on_Triple_Products_on_C_-Algebras.tex`,
arXiv:2607.12623):

* Theorem 3.1 (`\label{thm3.1}`, lines 792–945): `CStarAlgebra.triple_preserver_bijective_mul`.
* Theorem 3.2 (`\label{thm3.2}`, lines 949–1093): `CStarAlgebra.prod_preserver_bijective_mul`.
* Shared Claims 1, 2, 4 (homogeneity), 5, 6, 7 (lines 1156–1208, 1301–1325, 1327–1434, 1480):
  `CStarAlgebra.center_mem_iff_of_bijective_mul`,
  `CStarAlgebra.isStarProjection_of_isIdempotentElem_mem_center`,
  `CStarAlgebra.map_smul_of_bijective_mul_algMaxNumericalRange`,
  `CStarAlgebra.isStarProjection_map_of_algEquiv_algMaxNumericalRange`,
  `CStarAlgebra.continuous_of_algHom_algMaxNumericalRange`,
  `CStarAlgebra.starAlgEquivOfAlgEquivMaxRange`,
  `CStarAlgebra.starAlgEquivOfBijectiveMulAddMaxRange`.
-/

@[expose] public section

open Filter Topology
open scoped CStarAlgebra ComplexStarModule Pointwise

namespace Papers.arxiv_2607_12623

namespace CStarAlgebra

open _root_.CStarAlgebra

/-! ### Theorems 3.1 and 3.2: Multiplicativity of Product $V_0$-Preservers -/

section ProductPreservers

/-- Let `A` and `B` be unital complex $C^*$-algebras and `n ≥ 3`. If a surjective map `Φ : A → B`
satisfies $V_0(\Phi(a_1)\cdots \Phi(a_n)) = V_0(a_1\cdots a_n)$ for all `n`-tuples
$(a_1, \dots, a_n)$, then `Φ` is injective, $u = \Phi(1_A) \in Z(B)$ is invertible,
$\Phi(a_1)\cdots \Phi(a_m) = \Phi(a_1\cdots a_m) u^{m-1} = u^{m-1} \Phi(a_1\cdots a_m)$ for all
$m \ge 1$, and $\Psi(a) = u^{-1}\Phi(a)$ is a unital multiplicative bijection. -/
theorem prod_preserver_bijective_mul {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]
    {n : ℕ} (hn : 3 ≤ n) {Φ : A → B} (hsurj : Function.Surjective Φ)
    (hV0 : ∀ l : List A, l.length = n →
      algMaxNumericalRange (l.map Φ).prod = algMaxNumericalRange l.prod) :
    Function.Injective Φ ∧ Φ 1 ∈ Subalgebra.center ℂ B ∧ IsUnit (Φ 1) ∧
      (∀ l : List A, 1 ≤ l.length →
        (l.map Φ).prod = Φ l.prod * Φ 1 ^ (l.length - 1) ∧
          (l.map Φ).prod = Φ 1 ^ (l.length - 1) * Φ l.prod) ∧
      let Ψ : A → B := fun a ↦ Ring.inverse (Φ 1) * Φ a
      Function.Bijective Ψ ∧ Ψ 1 = 1 ∧ ∀ a b : A, Ψ (a * b) = Ψ a * Ψ b := by
  let u : B := Φ 1
  have hΦ_inj : Function.Injective Φ := by
    intro a b hab
    refine eq_of_algMaxNumericalRange_mul_eq fun x ↦ ?_
    let l₁ : List A := [a, x] ++ List.replicate (n - 2) 1
    let l₂ : List A := [b, x] ++ List.replicate (n - 2) 1
    have hl₁_len : l₁.length = n := by simp [l₁]; omega
    have hl₂_len : l₂.length = n := by simp [l₂]; omega
    have hl₁_prod : l₁.prod = a * x := by simp [l₁]
    have hl₂_prod : l₂.prod = b * x := by simp [l₂]
    have hmap_eq : (l₁.map Φ).prod = (l₂.map Φ).prod := by simp [l₁, l₂, hab]
    calc algMaxNumericalRange (a * x)
        = algMaxNumericalRange l₁.prod := by rw [hl₁_prod]
      _ = algMaxNumericalRange (l₁.map Φ).prod := (hV0 l₁ hl₁_len).symm
      _ = algMaxNumericalRange (l₂.map Φ).prod := by rw [hmap_eq]
      _ = algMaxNumericalRange l₂.prod := hV0 l₂ hl₂_len
      _ = algMaxNumericalRange (b * x) := by rw [hl₂_prod]
  obtain ⟨e, he⟩ := hsurj 1
  have hu_center : u ∈ Subalgebra.center ℂ B := by
    have hcomm_Φ : ∀ a : A, u * Φ a = Φ a * u := fun a ↦ by
      refine eq_of_algMaxNumericalRange_mul_eq fun y ↦ ?_
      obtain ⟨c, rfl⟩ := hsurj y
      let l₁ : List A := [1, a, c] ++ List.replicate (n - 3) e
      let l₂ : List A := [a, 1, c] ++ List.replicate (n - 3) e
      have hl₁_len : l₁.length = n := by simp [l₁]; omega
      have hl₂_len : l₂.length = n := by simp [l₂]; omega
      have hl_prod : l₁.prod = l₂.prod := by simp [l₁, l₂]
      have hm₁ : (l₁.map Φ).prod = (u * Φ a) * Φ c := by simp [l₁, u, he, mul_assoc]
      have hm₂ : (l₂.map Φ).prod = (Φ a * u) * Φ c := by simp [l₂, u, he, mul_assoc]
      calc algMaxNumericalRange (u * Φ a * Φ c)
          = algMaxNumericalRange (l₁.map Φ).prod := by rw [hm₁]
        _ = algMaxNumericalRange l₁.prod := hV0 l₁ hl₁_len
        _ = algMaxNumericalRange l₂.prod := by rw [hl_prod]
        _ = algMaxNumericalRange (l₂.map Φ).prod := (hV0 l₂ hl₂_len).symm
        _ = algMaxNumericalRange (Φ a * u * Φ c) := by rw [hm₂]
    refine Subalgebra.mem_center_iff.mpr fun y ↦ ?_
    obtain ⟨a, rfl⟩ := hsurj y
    exact (hcomm_Φ a).symm
  have hΦ_mul : ∀ a b : A, Φ a * Φ b = Φ (a * b) * u := fun a b ↦ by
    refine eq_of_algMaxNumericalRange_mul_eq fun y ↦ ?_
    obtain ⟨c, rfl⟩ := hsurj y
    let l₁ : List A := [a, b, c] ++ List.replicate (n - 3) e
    let l₂ : List A := [a * b, 1, c] ++ List.replicate (n - 3) e
    have hl₁_len : l₁.length = n := by simp [l₁]; omega
    have hl₂_len : l₂.length = n := by simp [l₂]; omega
    have hl_prod : l₁.prod = l₂.prod := by simp [l₁, l₂, mul_assoc]
    have hm₁ : (l₁.map Φ).prod = (Φ a * Φ b) * Φ c := by simp [l₁, he, mul_assoc]
    have hm₂ : (l₂.map Φ).prod = (Φ (a * b) * u) * Φ c := by simp [l₂, u, he, mul_assoc]
    calc algMaxNumericalRange (Φ a * Φ b * Φ c)
        = algMaxNumericalRange (l₁.map Φ).prod := by rw [hm₁]
      _ = algMaxNumericalRange l₁.prod := hV0 l₁ hl₁_len
      _ = algMaxNumericalRange l₂.prod := by rw [hl_prod]
      _ = algMaxNumericalRange (l₂.map Φ).prod := (hV0 l₂ hl₂_len).symm
      _ = algMaxNumericalRange (Φ (a * b) * u * Φ c) := by rw [hm₂]
  have hu_unit : IsUnit u := by
    obtain ⟨a₁, ha₁⟩ := hsurj 1
    have h1 : Φ a₁ = Φ (a₁ * e) * u := by
      calc Φ a₁ = Φ a₁ * Φ e := by rw [he, mul_one]
        _ = Φ (a₁ * e) * u := hΦ_mul a₁ e
    have hvu : Φ (a₁ * e) * u = 1 := h1.symm.trans ha₁
    have huv : u * Φ (a₁ * e) = 1 :=
      (Subalgebra.mem_center_iff.mp hu_center (Φ (a₁ * e))).symm.trans hvu
    exact ⟨⟨u, Φ (a₁ * e), huv, hvu⟩, rfl⟩
  have hpow : ∀ l : List A, 1 ≤ l.length →
      (l.map Φ).prod = Φ l.prod * u ^ (l.length - 1) ∧
        (l.map Φ).prod = u ^ (l.length - 1) * Φ l.prod := by
    intro l hl
    rcases l with _ | ⟨a, r⟩
    · simp at hl
    · have hrec : ∀ (r : List A) (a : A),
          ((a :: r).map Φ).prod = Φ (a :: r).prod * u ^ r.length := by
        intro r
        induction r with
        | nil => intro a; simp
        | cons b s ih =>
          intro a
          have ihb := ih b
          calc ((a :: b :: s).map Φ).prod
              = Φ a * ((b :: s).map Φ).prod := by simp
            _ = Φ a * (Φ (b :: s).prod * u ^ s.length) := by rw [ihb]
            _ = (Φ a * Φ (b :: s).prod) * u ^ s.length := by rw [mul_assoc]
            _ = (Φ (a * (b :: s).prod) * u) * u ^ s.length := by rw [hΦ_mul]
            _ = Φ (a :: b :: s).prod * u ^ (b :: s).length := by
                simp [pow_succ', mul_assoc]
      have hleft := hrec r a
      simp only [List.length_cons, Nat.add_sub_cancel] at hleft ⊢
      refine ⟨hleft, hleft.trans ?_⟩
      exact Subalgebra.mem_center_iff.mp
        (Subalgebra.pow_mem (Subalgebra.center ℂ B) hu_center r.length) _
  have hinv_left : Ring.inverse u * u = 1 := Ring.inverse_mul_cancel u hu_unit
  have hinv_right : u * Ring.inverse u = 1 := Ring.mul_inverse_cancel u hu_unit
  have hinv_center : Ring.inverse u ∈ Subalgebra.center ℂ B := by
    refine Subalgebra.mem_center_iff.mpr fun y ↦ ?_
    calc y * Ring.inverse u
        = (Ring.inverse u * u) * (y * Ring.inverse u) := by rw [hinv_left, one_mul]
      _ = Ring.inverse u * ((u * y) * Ring.inverse u) := by simp only [mul_assoc]
      _ = Ring.inverse u * ((y * u) * Ring.inverse u) := by
          rw [Subalgebra.mem_center_iff.mp hu_center y]
      _ = Ring.inverse u * (y * (u * Ring.inverse u)) := by simp only [mul_assoc]
      _ = Ring.inverse u * y := by rw [hinv_right, mul_one]
  refine ⟨hΦ_inj, hu_center, hu_unit, hpow, ?_, ?_, ?_⟩
  · refine ⟨fun a b hab ↦ hΦ_inj ?_, fun y ↦ ?_⟩
    · have hhab : Ring.inverse u * Φ a = Ring.inverse u * Φ b := hab
      calc Φ a = 1 * Φ a := (one_mul _).symm
        _ = u * (Ring.inverse u * Φ a) := by rw [← mul_assoc, hinv_right]
        _ = u * (Ring.inverse u * Φ b) := by rw [hhab]
        _ = Φ b := by rw [← mul_assoc, hinv_right, one_mul]
    · obtain ⟨a, ha⟩ := hsurj (u * y)
      refine ⟨a, ?_⟩
      dsimp only
      rw [ha, ← mul_assoc, hinv_left, one_mul]
  · simp [u, hinv_left]
  · intro a b
    dsimp only
    calc Ring.inverse u * Φ (a * b)
        = Ring.inverse u * ((Ring.inverse u * u) * Φ (a * b)) := by rw [hinv_left, one_mul]
      _ = Ring.inverse u * (Ring.inverse u * (u * Φ (a * b))) := by simp only [mul_assoc]
      _ = Ring.inverse u * (Ring.inverse u * (Φ (a * b) * u)) := by
          rw [(Subalgebra.mem_center_iff.mp hu_center (Φ (a * b))).symm]
      _ = Ring.inverse u * (Ring.inverse u * (Φ a * Φ b)) := by rw [← hΦ_mul a b]
      _ = (Ring.inverse u * Φ a) * (Ring.inverse u * Φ b) := by
          have hcomm : Φ a * Ring.inverse u = Ring.inverse u * Φ a :=
            Subalgebra.mem_center_iff.mp hinv_center (Φ a)
          calc Ring.inverse u * (Ring.inverse u * (Φ a * Φ b))
              = Ring.inverse u * ((Ring.inverse u * Φ a) * Φ b) := by simp only [mul_assoc]
            _ = Ring.inverse u * ((Φ a * Ring.inverse u) * Φ b) := by rw [hcomm]
            _ = (Ring.inverse u * Φ a) * (Ring.inverse u * Φ b) := by simp only [mul_assoc]

/-- Let `A` and `B` be unital complex $C^*$-algebras. If a surjective map `Φ : A → B` satisfies
$V_0(\Phi(a)\Phi(b)\Phi(c)) = V_0(abc)$ for all $a, b, c \in A$, then `Φ` is injective,
$\Phi(1_A) \in Z(B)$ is invertible, and $\Psi(a) = \Phi(1_A)^{-1}\Phi(a)$ is a unital
multiplicative bijection. -/
theorem triple_preserver_bijective_mul {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]
    {Φ : A → B} (hsurj : Function.Surjective Φ)
    (hV0 : ∀ a b c : A,
      algMaxNumericalRange (Φ a * Φ b * Φ c) = algMaxNumericalRange (a * b * c)) :
    Function.Injective Φ ∧ Φ 1 ∈ Subalgebra.center ℂ B ∧ IsUnit (Φ 1) ∧
      let Ψ : A → B := fun a ↦ Ring.inverse (Φ 1) * Φ a
      Function.Bijective Ψ ∧ Ψ 1 = 1 ∧ ∀ a b : A, Ψ (a * b) = Ψ a * Ψ b := by
  have hprod : ∀ l : List A, l.length = 3 →
      algMaxNumericalRange (l.map Φ).prod = algMaxNumericalRange l.prod := by
    intro l hl
    rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | _⟩⟩⟩
    · simp at hl
    · simp at hl
    · simp at hl
    · simpa [mul_assoc] using hV0 a b c
    · simp at hl
  obtain ⟨hinj, hcent, hunit, _, hbij, h1, hmul⟩ :=
    prod_preserver_bijective_mul (le_refl 3) hsurj hprod
  exact ⟨hinj, hcent, hunit, hbij, h1, hmul⟩

end ProductPreservers

/-! ### Shared $C^*$-Algebraic Bridge for $V_0$-Preserving Multiplicative Bijections -/

section SharedBridge

/-- A multiplicative bijection between unital complex algebras preserves and reflects membership in
the center. -/
theorem center_mem_iff_of_bijective_mul {A B : Type*} [Ring A] [Algebra ℂ A] [Ring B] [Algebra ℂ B]
    {Ψ : A → B} (hΨ_bij : Function.Bijective Ψ) (hΨ_mul : ∀ a b : A, Ψ (a * b) = Ψ a * Ψ b)
    (z : A) :
    Ψ z ∈ Subalgebra.center ℂ B ↔ z ∈ Subalgebra.center ℂ A := by
  refine ⟨fun hz ↦ Subalgebra.mem_center_iff.mpr fun x ↦ hΨ_bij.1 ?_, fun hz ↦
      Subalgebra.mem_center_iff.mpr fun y ↦ ?_⟩
  · rw [hΨ_mul, hΨ_mul]
    exact Subalgebra.mem_center_iff.mp hz (Ψ x)
  · obtain ⟨x, rfl⟩ := hΨ_bij.2 y
    rw [← hΨ_mul, ← hΨ_mul, Subalgebra.mem_center_iff.mp hz x]

private def centerStarSubalgebraLocal (B : Type*) [CStarAlgebra B] : StarSubalgebra ℂ B where
  toSubalgebra := Subalgebra.center ℂ B
  star_mem' := Set.star_mem_center

private instance isClosed_centerStarSubalgebraLocal (B : Type*) [CStarAlgebra B] :
    IsClosed (centerStarSubalgebraLocal B : Set B) := by
  change IsClosed (Subalgebra.center ℂ B : Set B)
  rw [← Subalgebra.centralizer_univ, Subalgebra.coe_centralizer]
  exact Set.isClosed_centralizer Set.univ

private instance isMulCommutative_centerStarSubalgebraLocal (B : Type*) [CStarAlgebra B] :
    IsMulCommutative (centerStarSubalgebraLocal B) :=
  ⟨⟨fun x y ↦ Subtype.ext (Subalgebra.mem_center_iff.mp y.2 x.1)⟩⟩

section CenterIdempotentGelfand

open scoped IsMulCommutative

/-- Every idempotent belonging to the center of a unital complex $C^*$-algebra `B` is self-adjoint,
hence is a $*$-projection. -/
theorem isStarProjection_of_isIdempotentElem_mem_center {B : Type*} [CStarAlgebra B]
    {p : B} (hp_center : p ∈ Subalgebra.center ℂ B) (hp_idem : IsIdempotentElem p) :
    IsStarProjection p := by
  refine ⟨hp_idem, ?_⟩
  rcases subsingleton_or_nontrivial B with hsub | hnt
  · rw [Subsingleton.elim p 0]
    exact IsSelfAdjoint.zero B
  · let Z := centerStarSubalgebraLocal B
    have _ : Nontrivial Z := ⟨⟨1, 0, fun h ↦ one_ne_zero (congrArg Subtype.val h)⟩⟩
    let pZ : Z := ⟨p, hp_center⟩
    have hpZ_sq : pZ * pZ = pZ := Subtype.ext hp_idem.eq
    have hgt : gelfandStarTransform Z (star pZ) = gelfandStarTransform Z pZ := by
      ext χ
      rw [map_star]
      have hsq : χ pZ * χ pZ = χ pZ := by rw [← map_mul, hpZ_sq]
      have h01 : χ pZ = 0 ∨ χ pZ = 1 := by
        by_cases hc : χ pZ = 0
        · exact Or.inl hc
        · exact Or.inr (mul_left_cancel₀ hc (by simpa using hsq))
      rcases h01 with h0 | h1
      · simp [h0]
      · simp [h1]
    exact congrArg Subtype.val ((gelfandStarTransform Z).injective hgt)

end CenterIdempotentGelfand

/-- Every surjective multiplicative map between unital complex $C^*$-algebras preserving
$V_0$ is $\mathbb{C}$-homogeneous. -/
theorem map_smul_of_bijective_mul_algMaxNumericalRange {A B : Type*} [CStarAlgebra A]
    [CStarAlgebra B] {Ψ : A → B} (hΨ_surj : Function.Surjective Ψ)
    (hΨ_mul : ∀ a b : A, Ψ (a * b) = Ψ a * Ψ b)
    (hΨ_V0 : ∀ a : A, algMaxNumericalRange (Ψ a) = algMaxNumericalRange a)
    (c : ℂ) (a : A) :
    Ψ (c • a) = c • Ψ a := by
  refine eq_of_algMaxNumericalRange_mul_eq fun x ↦ ?_
  obtain ⟨y, rfl⟩ := hΨ_surj x
  calc algMaxNumericalRange (Ψ (c • a) * Ψ y)
      = algMaxNumericalRange (Ψ (c • a * y)) := by rw [hΨ_mul]
    _ = algMaxNumericalRange (c • a * y) := hΨ_V0 _
    _ = c • algMaxNumericalRange (a * y) := by rw [smul_mul_assoc, algMaxNumericalRange_smul]
    _ = c • algMaxNumericalRange (Ψ (a * y)) := by rw [hΨ_V0]
    _ = c • algMaxNumericalRange (Ψ a * Ψ y) := by rw [hΨ_mul]
    _ = algMaxNumericalRange ((c • Ψ a) * Ψ y) := by
        rw [← algMaxNumericalRange_smul, smul_mul_assoc]

/-- A $V_0$-preserving unital algebra isomorphism between unital complex $C^*$-algebras maps
$*$-projections to $*$-projections. -/
theorem isStarProjection_map_of_algEquiv_algMaxNumericalRange {A B : Type*} [CStarAlgebra A]
    [CStarAlgebra B] (Ψ : A ≃ₐ[ℂ] B)
    (hΨ_V0 : ∀ a : A, algMaxNumericalRange (Ψ a) = algMaxNumericalRange a)
    {p : A} (hp : IsStarProjection p) :
    IsStarProjection (Ψ p) := by
  by_cases hp0 : p = 0
  · subst hp0; rw [map_zero]; exact .zero _
  · by_cases hp1 : p = 1
    · subst hp1; rw [map_one]; exact .one _
    · have _ : Nontrivial A := ⟨⟨p, 0, hp0⟩⟩
      let s : A := 1 - (2 : ℂ) • p
      have hs_sq : s ^ 2 = 1 := by
        dsimp only [s]
        rw [sq]
        simp only [sub_mul, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, smul_sub,
          hp.isIdempotentElem.eq]
        module
      have hs_sa : IsSelfAdjoint s := by
        dsimp only [s]
        rw [IsSelfAdjoint, star_sub, star_one, star_smul, hp.isSelfAdjoint.star_eq]
        simp
      have hs_norm : ‖s‖ = 1 := by
        have hsq : ‖s‖ ^ 2 = 1 := by
          calc ‖s‖ ^ 2 = ‖s‖ * ‖s‖ := sq ‖s‖
            _ = ‖star s * s‖ := CStarRing.norm_star_mul_self.symm
            _ = ‖s ^ 2‖ := by rw [hs_sa.star_eq, sq]
            _ = 1 := by rw [hs_sq, norm_one]
        nlinarith [norm_nonneg s]
      have hs_spec : (1 : ℂ) ∈ spectrum ℂ s := by
        rw [spectrum.mem_iff]
        rintro ⟨w, hw⟩
        have hprod : (algebraMap ℂ A 1 - s) * (1 - p) = 0 := by
          have h1s : algebraMap ℂ A 1 - s = (2 : ℂ) • p := by
            simp [s, Algebra.algebraMap_eq_smul_one]
          rw [h1s, smul_mul_assoc, mul_sub, mul_one, hp.isIdempotentElem.eq, sub_self, smul_zero]
        have hinv : (↑(w⁻¹) : A) * (algebraMap ℂ A 1 - s) = 1 := by
          rw [← hw, Units.inv_mul]
        have h1p0 : 1 - p = 0 := by
          calc 1 - p = (↑(w⁻¹) : A) * ((algebraMap ℂ A 1 - s) * (1 - p)) := by
                rw [← mul_assoc, hinv, one_mul]
            _ = 0 := by rw [hprod, mul_zero]
        exact hp1 (sub_eq_zero.mp h1p0).symm
      have h1_mem_s : (1 : ℂ) ∈ algMaxNumericalRange s :=
        spectralNormSet_subset_algMaxNumericalRange s ⟨hs_spec, by rw [norm_one, hs_norm]⟩
      have h1_mem_Ψs : (1 : ℂ) ∈ algMaxNumericalRange (Ψ s) := by
        rwa [hΨ_V0 s]
      have hV0_ne : algMaxNumericalRange (Ψ s) ≠ {0} := fun h0 ↦ by
        rw [h0, Set.mem_singleton_iff] at h1_mem_Ψs
        exact one_ne_zero h1_mem_Ψs
      have hΨs_sq : (Ψ s) ^ 2 = 1 := by rw [← map_pow, hs_sq, map_one]
      have hΨs_sa : IsSelfAdjoint (Ψ s) :=
        isSelfAdjoint_of_sq_eq_one_of_algMaxNumericalRange_ne_singleton_zero hΨs_sq hV0_ne
      have hp_eq : p = (2⁻¹ : ℂ) • (1 - s) := by
        have h1s : 1 - s = (2 : ℂ) • p := by simp [s]
        rw [h1s, smul_smul]
        norm_num
      have hΨp_eq : Ψ p = (2⁻¹ : ℂ) • (1 - Ψ s) := by
        conv_lhs => rw [hp_eq]
        rw [map_smul, map_sub, map_one]
      have hΨp_sa : IsSelfAdjoint (Ψ p) := by
        rw [hΨp_eq, IsSelfAdjoint, star_smul, star_sub, star_one, hΨs_sa.star_eq]
        simp
      have hΨp_idem : IsIdempotentElem (Ψ p) := by
        rw [IsIdempotentElem, ← map_mul, hp.isIdempotentElem.eq]
      exact ⟨hΨp_idem, hΨp_sa⟩

/-- Any surjective $V_0$-preserving unital algebra homomorphism between unital complex
$C^*$-algebras is continuous (by the closed graph theorem, sequential upper semicontinuity of
$V_0$, and the $V_0$ formula for positive elements). -/
theorem continuous_of_algHom_algMaxNumericalRange {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]
    (Ψ : A →ₐ[ℂ] B) (hΨ_surj : Function.Surjective Ψ)
    (hΨ_V0 : ∀ a : A, algMaxNumericalRange (Ψ a) = algMaxNumericalRange a) :
    Continuous Ψ := by
  refine Ψ.toLinearMap.continuous_of_seq_closed_graph fun a x b ha hb ↦ ?_
  have hd_lim : Tendsto (fun n ↦ a n - x) atTop (𝓝 0) := by
    simpa only [sub_self] using ha.sub (tendsto_const_nhds (x := x))
  have hΨd_lim : Tendsto (fun n ↦ Ψ (a n - x)) atTop (𝓝 (b - Ψ x)) := by
    have heq : (fun n ↦ Ψ (a n - x)) = (fun n ↦ (Ψ ∘ a) n - Ψ x) := funext fun n ↦ map_sub Ψ (a n) x
    rw [heq]
    exact hb.sub tendsto_const_nhds
  suffices h0 : b - Ψ x = 0 from sub_eq_zero.mp h0
  rcases subsingleton_or_nontrivial B with hsub | hntB
  · exact Subsingleton.elim _ _
  · have hntA : Nontrivial A := by
      by_contra hsubA
      rw [not_nontrivial_iff_subsingleton] at hsubA
      have h10 : (1 : B) = 0 := by
        rw [← map_one Ψ, Subsingleton.elim (1 : A) 0, map_zero]
      exact one_ne_zero h10
    set d : ℕ → A := fun n ↦ a n - x
    set y : B := b - Ψ x
    obtain ⟨c, hc⟩ := hΨ_surj (star y)
    have hlam_ex : ∀ n : ℕ, ∃ lam : ℂ, lam ∈ algMaxNumericalRange (d n * c) := fun n ↦
      algMaxNumericalRange_nonempty (d n * c)
    choose lam hlam_mem using hlam_ex
    have hlam_mem' : ∀ n : ℕ, lam n ∈ algMaxNumericalRange (Ψ (d n) * star y) := fun n ↦ by
      rw [← hc, ← map_mul, hΨ_V0]
      exact hlam_mem n
    have hlam_lim : Tendsto lam atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hbound : ∀ n : ℕ, ‖lam n‖ ≤ ‖d n‖ * ‖c‖ := fun n ↦
        (norm_le_norm_of_mem_algMaxNumericalRange (hlam_mem n)).trans (norm_mul_le (d n) c)
      have hlim_rhs : Tendsto (fun n ↦ ‖d n‖ * ‖c‖) atTop (𝓝 0) := by
        have hdn : Tendsto (fun n ↦ ‖d n‖) atTop (𝓝 0) :=
          tendsto_zero_iff_norm_tendsto_zero.mp hd_lim
        simpa using hdn.mul tendsto_const_nhds
      exact squeeze_zero (fun n ↦ norm_nonneg _) hbound hlim_rhs
    have hprod_lim : Tendsto (fun n ↦ Ψ (d n) * star y) atTop (𝓝 (y * star y)) :=
      hΨd_lim.mul tendsto_const_nhds
    have h0_mem : (0 : ℂ) ∈ algMaxNumericalRange (y * star y) :=
      mem_algMaxNumericalRange_of_tendsto hprod_lim hlam_mem' hlam_lim
    let _ : PartialOrder B := CStarAlgebra.spectralOrder B
    have _ : StarOrderedRing B := CStarAlgebra.spectralOrderedRing B
    have hV0_pos : algMaxNumericalRange (y * star y) = {(‖y * star y‖ : ℂ)} :=
      algMaxNumericalRange_of_nonneg (mul_star_self_nonneg y)
    rw [hV0_pos, Set.mem_singleton_iff] at h0_mem
    have hnorm_mul : ‖y * star y‖ = 0 := Complex.ofReal_eq_zero.mp h0_mem.symm
    have hy_sq : ‖y‖ ^ 2 = 0 := by
      have hstar : ‖star (star y) * star y‖ = 0 := by simpa only [star_star] using hnorm_mul
      rw [CStarRing.norm_star_mul_self, norm_star, ← sq] at hstar
      exact hstar
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hy_sq)

/-- Under Brown–Pedersen real rank zero on `A`, any $V_0$-preserving unital algebra isomorphism
`Ψ : A ≃ₐ[ℂ] B` preserves adjoints and therefore upgrades to a unital $*$-isomorphism
`A ≃⋆ₐ[ℂ] B`. -/
noncomputable def starAlgEquivOfAlgEquivMaxRange {A B : Type*}
    [CStarAlgebra A] [CStarAlgebra B] (hA : HasRealRankZero A) (Ψ : A ≃ₐ[ℂ] B)
    (hΨ_V0 : ∀ a : A, algMaxNumericalRange (Ψ a) = algMaxNumericalRange a) : A ≃⋆ₐ[ℂ] B where
  toFun := Ψ
  invFun := Ψ.symm
  left_inv := Ψ.left_inv
  right_inv := Ψ.right_inv
  map_mul' := map_mul Ψ
  map_add' := map_add Ψ
  map_smul' := map_smul Ψ
  map_star' := by
    have hcont : Continuous Ψ :=
      continuous_of_algHom_algMaxNumericalRange Ψ.toAlgHom Ψ.surjective hΨ_V0
    have hsa : ∀ h : A, IsSelfAdjoint h → IsSelfAdjoint (Ψ h) := by
      intro h hh
      let T : Submodule ℝ A :=
        { carrier := {x : A | IsSelfAdjoint (Ψ x)}
          add_mem' := fun {u v} hu hv ↦ by
            change IsSelfAdjoint (Ψ (u + v))
            rw [map_add]
            exact IsSelfAdjoint.add hu hv
          zero_mem' := by
            change IsSelfAdjoint (Ψ 0)
            rw [map_zero]
            exact IsSelfAdjoint.zero B
          smul_mem' := fun r {u} hu ↦ by
            change IsSelfAdjoint (Ψ (r • u))
            rw [← Complex.coe_smul, map_smul, IsSelfAdjoint, star_smul, hu.star_eq]
            simp }
      have hT_closed : IsClosed (T : Set A) :=
        (isClosed_eq continuous_star continuous_id).preimage hcont
      have hspan_le :
          ((Submodule.span ℝ {p : A | IsStarProjection p} : Submodule ℝ A) : Set A) ⊆ T := by
        intro w hw
        exact (Submodule.span_le.mpr fun p hp ↦
          (isStarProjection_map_of_algEquiv_algMaxNumericalRange Ψ hΨ_V0 hp).isSelfAdjoint) hw
      have hh_mem : h ∈ T :=
        (closure_minimal hspan_le hT_closed) (hA.mem_closure_realSpan_isStarProjection hh)
      exact hh_mem
    intro x
    let u : A := (ℜ x : A)
    let v : A := (ℑ x : A)
    have hxu : x = u + Complex.I • v := (realPart_add_I_smul_imaginaryPart x).symm
    have hx_star : star x = u - Complex.I • v := by
      conv_lhs => rw [hxu]
      rw [star_add, star_smul, (ℜ x).2.star_eq, (ℑ x).2.star_eq, Complex.star_def, Complex.conj_I,
        neg_smul, sub_eq_add_neg]
    have hΨu : star (Ψ u) = Ψ u := (hsa u (ℜ x).2).star_eq
    have hΨv : star (Ψ v) = Ψ v := (hsa v (ℑ x).2).star_eq
    calc Ψ (star x) = Ψ u - Complex.I • Ψ v := by rw [hx_star, map_sub, map_smul]
      _ = star (Ψ (u + Complex.I • v)) := by
          rw [map_add, map_smul, star_add, star_smul, hΨu, hΨv, Complex.star_def,
            Complex.conj_I, neg_smul, sub_eq_add_neg]
      _ = star (Ψ x) := by rw [← hxu]

/-- Definitional underlying evaluation of `starAlgEquivOfAlgEquivMaxRange`. -/
@[simp, grind =]
theorem starAlgEquivOfAlgEquivMaxRange_apply {A B : Type*}
    [CStarAlgebra A] [CStarAlgebra B] (hA : HasRealRankZero A) (Ψ : A ≃ₐ[ℂ] B)
    (hΨ_V0 : ∀ a : A, algMaxNumericalRange (Ψ a) = algMaxNumericalRange a) (a : A) :
    starAlgEquivOfAlgEquivMaxRange hA Ψ hΨ_V0 a = Ψ a := rfl

/-- Under Brown–Pedersen real rank zero on `A`, any unital additive multiplicative bijection
`Ψ : A → B` satisfying $V_0(\Psi(a)) = V_0(a)$ for all `a : A` upgrades to a unital
$*$-isomorphism `A ≃⋆ₐ[ℂ] B`. -/
noncomputable def starAlgEquivOfBijectiveMulAddMaxRange {A B : Type*}
    [CStarAlgebra A] [CStarAlgebra B] (hA : HasRealRankZero A) {Ψ : A → B}
    (hΨ_bij : Function.Bijective Ψ) (hΨ1 : Ψ 1 = 1)
    (hΨ_add : ∀ a b : A, Ψ (a + b) = Ψ a + Ψ b)
    (hΨ_mul : ∀ a b : A, Ψ (a * b) = Ψ a * Ψ b)
    (hΨ_V0 : ∀ a : A, algMaxNumericalRange (Ψ a) = algMaxNumericalRange a) : A ≃⋆ₐ[ℂ] B :=
  let Ψ_alg : A ≃ₐ[ℂ] B :=
    { Equiv.ofBijective Ψ hΨ_bij with
      map_mul' := hΨ_mul
      map_add' := hΨ_add
      commutes' := fun c ↦ by
        rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
        change Ψ (c • 1) = c • 1
        rw [map_smul_of_bijective_mul_algMaxNumericalRange hΨ_bij.2 hΨ_mul hΨ_V0, hΨ1] }
  starAlgEquivOfAlgEquivMaxRange hA Ψ_alg hΨ_V0

/-- Evaluating `starAlgEquivOfBijectiveMulAddMaxRange` at `a` yields `Ψ a`. -/
@[simp, grind =]
theorem starAlgEquivOfBijectiveMulAddMaxRange_apply {A B : Type*}
    [CStarAlgebra A] [CStarAlgebra B] (hA : HasRealRankZero A) {Ψ : A → B}
    (hΨ_bij : Function.Bijective Ψ) (hΨ1 : Ψ 1 = 1)
    (hΨ_add : ∀ a b : A, Ψ (a + b) = Ψ a + Ψ b)
    (hΨ_mul : ∀ a b : A, Ψ (a * b) = Ψ a * Ψ b)
    (hΨ_V0 : ∀ a : A, algMaxNumericalRange (Ψ a) = algMaxNumericalRange a) (a : A) :
    starAlgEquivOfBijectiveMulAddMaxRange hA hΨ_bij hΨ1 hΨ_add hΨ_mul hΨ_V0 a =
      Ψ a := rfl

end SharedBridge

end CStarAlgebra

end Papers.arxiv_2607_12623
