module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Said Benayadi, Sofiane Bouarroudj, Hamza El
   Ouali, "Pseudo-Euclidean Novikov Superalgebras: Structure and Properties", arXiv:2605.20775,
   https://arxiv.org/abs/2605.20775, DOI: https://doi.org/10.1016/j.bulsci.2026.103971. Original
   paper copyright (c) 2027 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_20775.Background
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.Data.List.TFAE
import Mathlib.LinearAlgebra.TensorProduct.Map
import Mathlib.LinearAlgebra.Dimension.Free

/-!
# Section 3.1 (Part 1): Tensor Products and Fundamental Identities of Novikov Superalgebras

Formalization of the first half of Section 3.1 of Saïd Benayadi, Sofiane Bouarroudj, and Hamza El
Ouali, *Pseudo-Euclidean Novikov Superalgebras: Structure and Properties* (`arXiv:2605.20775`):

- Tensor product construction (`Eq. \eqref{Om-g}`, Proposition L841): tensoring a
  pseudo-Euclidean Novikov superalgebra with an associative supercommutative superalgebra carrying
  an even non-degenerate invariant supersymmetric bilinear form.
- Lemma `\ref{Lemma11}`: `(u • v) • w = 0`, `L_{u • v} = 0`, `R_u ∘ R_v = 0`, and `R_u ∘ L_v = 0`.
- Proposition `\ref{Pr1}`: 4-way equivalence of Novikov, `LR`, left-Leibniz `L`, and
  `Eq. \eqref{kly0}` for pseudo-Euclidean superalgebras with skew left multiplications.
- Corollary L932: a pseudo-Euclidean Novikov superalgebra is right-symmetric iff `A⁻` is `2`-step
  nilpotent.

## Source correspondence

- `Main-New.tex` (`arXiv:2605.20775`), Section 3.1 (lines 826–965).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_20775

open Superalgebra
open scoped TensorProduct

/-! ### Private algebraic and grading helpers -/

private lemma map_units_smul'' {R M N : Type*} [Semiring R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (f : M →ₗ[R] N) (u : ℤˣ) (x : M) : f (u • x) = u • f x := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

private lemma units_smul_linearMap_apply'' {R M N : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] [AddCommGroup N] [Module R N] (u : ℤˣ) (f : M →ₗ[R] N) (x : M) :
    (u • f) x = u • f x := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

private lemma units_smul_eq_zero_iff'' {M : Type*} [AddCommGroup M] (u : ℤˣ) {x : M} :
    u • x = 0 ↔ x = 0 := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

private lemma zunits_smul_mul {K : Type*} [Ring K] (u : ℤˣ) (a b : K) :
    (u • a) * b = u • (a * b) := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

private lemma mul_zunits_smul {K : Type*} [Ring K] (u : ℤˣ) (a b : K) :
    a * (u • b) = u • (a * b) := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

private lemma zunits_smul_tmul {K B H : Type*} [CommSemiring K] [AddCommGroup B] [Module K B]
    [AddCommGroup H] [Module K H] (u : ℤˣ) (x : B) (y : H) :
    (u • x) ⊗ₜ[K] y = u • (x ⊗ₜ[K] y) := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp [TensorProduct.neg_tmul]

private lemma tmul_zunits_smul {K B H : Type*} [CommSemiring K] [AddCommGroup B] [Module K B]
    [AddCommGroup H] [Module K H] (u : ℤˣ) (x : B) (y : H) :
    x ⊗ₜ[K] (u • y) = u • (x ⊗ₜ[K] y) := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp [TensorProduct.tmul_neg]

private lemma eq_zero_of_eq_neg' {K : Type*} [Field K] [CharZero K] {a : K} (h : a = -a) :
    a = 0 := by
  have h2 : (2 : K) * a = 0 := by rw [two_mul]; nth_rw 2 [h]; exact add_neg_cancel a
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

private lemma sum_zmod2 {M : Type*} [AddCommMonoid M] (f : ZMod 2 → M) :
    ∑ i : ZMod 2, f i = f 0 + f 1 := by
  rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide, Finset.sum_pair (by decide)]

private lemma biadd_eq_zero_of_hom {K A M : Type*} [Field K] [AddCommGroup A] [Module K A]
    [AddCommGroup M] (𝒜 : ZMod 2 → Submodule K A) [DirectSum.Decomposition 𝒜] (f : A → A → M)
    (hl : ∀ x₁ x₂ y, f (x₁ + x₂) y = f x₁ y + f x₂ y)
    (hr : ∀ x y₁ y₂, f x (y₁ + y₂) = f x y₁ + f x y₂)
    (h : ∀ (i j : ZMod 2) (u v : A), u ∈ 𝒜 i → v ∈ 𝒜 j → f u v = 0) (u v : A) : f u v = 0 := by
  rw [← proj_zero_add_proj_one 𝒜 u, ← proj_zero_add_proj_one 𝒜 v, hl, hr, hr,
    h 0 0 _ _ (proj_mem 𝒜 0 u) (proj_mem 𝒜 0 v), h 0 1 _ _ (proj_mem 𝒜 0 u) (proj_mem 𝒜 1 v),
    h 1 0 _ _ (proj_mem 𝒜 1 u) (proj_mem 𝒜 0 v), h 1 1 _ _ (proj_mem 𝒜 1 u) (proj_mem 𝒜 1 v),
    add_zero, add_zero]

private noncomputable def gradedBasis {K A : Type*} [Field K] [AddCommGroup A] [Module K A]
    [FiniteDimensional K A] (𝒜 : ZMod 2 → Submodule K A) [DirectSum.Decomposition 𝒜] :
    Module.Basis (Fin (Module.finrank K ↥(𝒜 0)) ⊕ Fin (Module.finrank K ↥(𝒜 1))) K A :=
  ((Module.finBasis K ↥(𝒜 0)).prod (Module.finBasis K ↥(𝒜 1))).map
    (Submodule.prodEquivOfIsCompl (𝒜 0) (𝒜 1) (Superalgebra.isCompl 𝒜))

private lemma gradedBasis_mem {K A : Type*} [Field K] [AddCommGroup A] [Module K A]
    [FiniteDimensional K A] (𝒜 : ZMod 2 → Submodule K A) [DirectSum.Decomposition 𝒜]
    (α : Fin (Module.finrank K ↥(𝒜 0)) ⊕ Fin (Module.finrank K ↥(𝒜 1))) :
    gradedBasis 𝒜 α ∈ 𝒜 (Sum.elim (fun _ ↦ 0) (fun _ ↦ 1) α) := by
  cases α with
  | inl i =>
    simp only [gradedBasis, Module.Basis.map_apply, Module.Basis.prod_apply, Sum.elim_inl,
      Function.comp_apply, LinearMap.inl_apply, Submodule.coe_prodEquivOfIsCompl',
      Submodule.coe_zero, add_zero]
    exact (Module.finBasis K ↥(𝒜 0) i).2
  | inr j =>
    simp only [gradedBasis, Module.Basis.map_apply, Module.Basis.prod_apply, Sum.elim_inr,
      Function.comp_apply, LinearMap.inr_apply, Submodule.coe_prodEquivOfIsCompl',
      Submodule.coe_zero, zero_add]
    exact (Module.finBasis K ↥(𝒜 1) j).2

/-! ### Tensor product construction (`Eq. \eqref{Om-g}`, Proposition L841) -/

section TensorProductConstruction

variable {K B H : Type*} [Field K] [AddCommGroup B] [Module K B] [AddCommGroup H] [Module K H]

/-- An associative bilinear form `Ω` on `(H, mulH)` is invariant if
`Ω(a · b, c) = Ω(a, b · c)` for all `a, b, c ∈ H`. -/
def IsInvariantForm (mulH : H →ₗ[K] H →ₗ[K] H) (Ω : LinearMap.BilinForm K H) : Prop :=
  ∀ a b c : H, Ω (mulH a b) c = Ω a (mulH b c)

theorem isInvariantForm_def (mulH : H →ₗ[K] H →ₗ[K] H) (Ω : LinearMap.BilinForm K H) :
    IsInvariantForm mulH Ω = (∀ a b c : H, Ω (mulH a b) c = Ω a (mulH b c)) := by rfl

@[simp] theorem isInvariantForm_iff {mulH : H →ₗ[K] H →ₗ[K] H} {Ω : LinearMap.BilinForm K H} :
    IsInvariantForm mulH Ω ↔ ∀ a b c : H, Ω (mulH a b) c = Ω a (mulH b c) := Iff.rfl

variable (ℬ : ZMod 2 → Submodule K B) [DirectSum.Decomposition ℬ]
variable (ℋ : ZMod 2 → Submodule K H) [DirectSum.Decomposition ℋ]

/-- Homogeneous projection `P_k` onto degree `k` on the tensor product superspace `B ⊗[K] H`. -/
def superTensorProj (k : ZMod 2) : (B ⊗[K] H) →ₗ[K] (B ⊗[K] H) :=
  ∑ i : ZMod 2, TensorProduct.map (proj ℬ i) (proj ℋ (i + k))

/-- Evaluation of `superTensorProj` on a pure tensor of homogeneous elements. -/
theorem superTensorProj_tmul_of_mem (k : ZMod 2) {i j : ZMod 2} {u : B} {a : H}
    (hu : u ∈ ℬ i) (ha : a ∈ ℋ j) :
    superTensorProj ℬ ℋ k (u ⊗ₜ[K] a) = if i + j = k then u ⊗ₜ[K] a else 0 := by
  simp only [superTensorProj, LinearMap.sum_apply, TensorProduct.map_tmul]
  rw [Finset.sum_eq_single i (fun r _ hr ↦ by
    rw [proj_of_mem_ne ℬ hu hr.symm, TensorProduct.zero_tmul]) (by simp), proj_of_mem_same ℬ hu]
  split_ifs with h
  · have hj : i + k = j := by
      rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl <;>
        rcases eq_zero_or_eq_one k with rfl | rfl <;> first | rfl | exact absurd h (by decide)
    rw [hj, proj_of_mem_same ℋ ha]
  · have hne : j ≠ i + k := fun hj ↦ h (by
      rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl <;>
        rcases eq_zero_or_eq_one k with rfl | rfl <;> first | rfl | exact absurd hj (by decide))
    rw [proj_of_mem_ne ℋ ha hne, TensorProduct.tmul_zero]

private lemma superTensorProj_comp_eq (k₁ k₂ : ZMod 2) :
    (superTensorProj ℬ ℋ k₁).comp (superTensorProj ℬ ℋ k₂) =
      if k₁ = k₂ then superTensorProj ℬ ℋ k₁ else 0 := by
  refine TensorProduct.ext' fun u a ↦ ?_
  rw [← proj_zero_add_proj_one ℬ u, ← proj_zero_add_proj_one ℋ a]
  simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, map_add, LinearMap.comp_apply]
  have hc : ∀ i j : ZMod 2,
      superTensorProj ℬ ℋ k₁ (superTensorProj ℬ ℋ k₂ (proj ℬ i u ⊗ₜ[K] proj ℋ j a)) =
        (if k₁ = k₂ then superTensorProj ℬ ℋ k₁ else 0) (proj ℬ i u ⊗ₜ[K] proj ℋ j a) := by
    intro i j
    rw [superTensorProj_tmul_of_mem ℬ ℋ k₂ (proj_mem ℬ i u) (proj_mem ℋ j a)]
    split_ifs with h1 h2 h3
    · subst h2
      rw [superTensorProj_tmul_of_mem ℬ ℋ _ (proj_mem ℬ i u) (proj_mem ℋ j a),
        ite_eq_left_iff.mpr (fun h ↦ (h h1).elim)]
    · rw [superTensorProj_tmul_of_mem ℬ ℋ _ (proj_mem ℬ i u) (proj_mem ℋ j a),
        ite_eq_right_iff.mpr (fun h' ↦ (h2 (h'.symm.trans h1)).elim)]; rfl
    · subst h3
      rw [map_zero, superTensorProj_tmul_of_mem ℬ ℋ _ (proj_mem ℬ i u) (proj_mem ℋ j a),
        ite_eq_right_iff.mpr (fun h ↦ (h1 h).elim)]
    · rw [map_zero]; rfl
  simp only [hc, ← map_add]

private lemma superTensorProj_zero_add_one :
    superTensorProj ℬ ℋ 0 + superTensorProj ℬ ℋ 1 = LinearMap.id := by
  refine TensorProduct.ext' fun u a ↦ ?_
  rw [← proj_zero_add_proj_one ℬ u, ← proj_zero_add_proj_one ℋ a]
  simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, LinearMap.add_apply, map_add,
    LinearMap.id_apply]
  have hc : ∀ i j : ZMod 2,
      superTensorProj ℬ ℋ 0 (proj ℬ i u ⊗ₜ[K] proj ℋ j a) +
        superTensorProj ℬ ℋ 1 (proj ℬ i u ⊗ₜ[K] proj ℋ j a) =
        proj ℬ i u ⊗ₜ[K] proj ℋ j a := fun i j ↦ by
    rw [superTensorProj_tmul_of_mem ℬ ℋ 0 (proj_mem ℬ i u) (proj_mem ℋ j a),
      superTensorProj_tmul_of_mem ℬ ℋ 1 (proj_mem ℬ i u) (proj_mem ℋ j a)]
    rcases eq_zero_or_eq_one (i + j) with hij | hij <;> simp [hij]
  rw [add_add_add_comm, add_add_add_comm, add_add_add_comm, hc 0 0, hc 1 0, hc 0 1, hc 1 1]
  abel

/-- Canonical `ZMod 2`-grading on `B ⊗[K] H`: `(B ⊗ H)_k = ⊕_{i + j = k} B_i ⊗ H_j`. -/
def superTensorGrading (k : ZMod 2) : Submodule K (B ⊗[K] H) :=
  LinearMap.range (superTensorProj ℬ ℋ k)

/-- Internal `ZMod 2`-decomposition on `B ⊗[K] H` along `superTensorGrading ℬ ℋ`. -/
@[instance_reducible]
def decompositionSuperTensor : DirectSum.Decomposition (superTensorGrading ℬ ℋ) :=
  let p (k : ZMod 2) : (B ⊗[K] H) →ₗ[K] ↥(superTensorGrading ℬ ℋ k) :=
    (superTensorProj ℬ ℋ k).rangeRestrict
  DirectSum.Decomposition.ofLinearMap (superTensorGrading ℬ ℋ)
    ((DirectSum.lof K (ZMod 2) (fun k ↦ ↥(superTensorGrading ℬ ℋ k)) 0).comp (p 0) +
      (DirectSum.lof K (ZMod 2) (fun k ↦ ↥(superTensorGrading ℬ ℋ k)) 1).comp (p 1))
    (LinearMap.ext fun x ↦ by
      simp only [LinearMap.comp_apply, LinearMap.add_apply, map_add, LinearMap.id_apply,
        DirectSum.coeLinearMap_lof]
      change (superTensorProj ℬ ℋ 0 + superTensorProj ℬ ℋ 1) x = x
      rw [superTensorProj_zero_add_one, LinearMap.id_apply])
    (DirectSum.linearMap_ext K fun k ↦ LinearMap.ext fun y ↦ by
      rcases y.2 with ⟨z, hz⟩
      simp only [LinearMap.comp_apply, DirectSum.coeLinearMap_lof, LinearMap.add_apply,
        LinearMap.id_apply]
      have hself : p k y.1 = y := Subtype.ext <| by
        change superTensorProj ℬ ℋ k y.1 = y.1
        rw [← hz, ← LinearMap.comp_apply, superTensorProj_comp_eq]; simp
      have hne : ∀ k' : ZMod 2, k' ≠ k → p k' y.1 = 0 := fun k' hk' ↦ Subtype.ext <| by
        change superTensorProj ℬ ℋ k' y.1 = 0
        rw [← hz, ← LinearMap.comp_apply, superTensorProj_comp_eq,
          ite_eq_right_iff.mpr (fun h ↦ (hk' h).elim)]; rfl
      rcases eq_zero_or_eq_one k with rfl | rfl
      · rw [hself, hne 1 (by decide), map_zero, add_zero]
      · rw [hne 0 (by decide), hself, map_zero, zero_add])

/-- Pure tensor of homogeneous elements `u ∈ ℬ i` and `a ∈ ℋ j` has degree `i + j`. -/
theorem tmul_mem_superTensorGrading {i j : ZMod 2} {u : B} {a : H} (hu : u ∈ ℬ i) (ha : a ∈ ℋ j) :
    u ⊗ₜ[K] a ∈ superTensorGrading ℬ ℋ (i + j) :=
  ⟨u ⊗ₜ[K] a, by rw [superTensorProj_tmul_of_mem ℬ ℋ (i + j) hu ha]; simp⟩

private lemma superTensor_hom_induction {k : ZMod 2} {P : (B ⊗[K] H) → Prop}
    (hadd : ∀ x y, P x → P y → P (x + y))
    (ht : ∀ (i j : ZMod 2) (u : B) (a : H), u ∈ ℬ i → a ∈ ℋ j → i + j = k → P (u ⊗ₜ[K] a))
    {x : B ⊗[K] H} (hx : x ∈ superTensorGrading ℬ ℋ k) : P x := by
  rcases hx with ⟨y, rfl⟩
  induction y using TensorProduct.inductionOn with
  | tmul u a =>
    simp only [superTensorProj, LinearMap.sum_apply, TensorProduct.map_tmul]
    rw [sum_zmod2]
    exact hadd _ _ (ht 0 (0 + k) _ _ (proj_mem ℬ 0 u) (proj_mem ℋ _ a) (by simp))
      (ht 1 (1 + k) _ _ (proj_mem ℬ 1 u) (proj_mem ℋ _ a)
        (by rcases eq_zero_or_eq_one k with rfl | rfl <;> decide))
  | add y₁ y₂ hy₁ hy₂ => rw [map_add]; exact hadd _ _ hy₁ hy₂

private lemma superTensor_induction {P : (B ⊗[K] H) → Prop}
    (hadd : ∀ x y, P x → P y → P (x + y))
    (ht : ∀ (i j : ZMod 2) (u : B) (a : H), u ∈ ℬ i → a ∈ ℋ j → P (u ⊗ₜ[K] a))
    (x : B ⊗[K] H) : P x := by
  induction x using TensorProduct.inductionOn with
  | tmul u a =>
    rw [← proj_zero_add_proj_one ℬ u, ← proj_zero_add_proj_one ℋ a,
      TensorProduct.add_tmul, TensorProduct.tmul_add, TensorProduct.tmul_add]
    exact hadd _ _ (hadd _ _ (ht 0 0 _ _ (proj_mem ℬ 0 u) (proj_mem ℋ 0 a))
      (ht 0 1 _ _ (proj_mem ℬ 0 u) (proj_mem ℋ 1 a)))
      (hadd _ _ (ht 1 0 _ _ (proj_mem ℬ 1 u) (proj_mem ℋ 0 a))
        (ht 1 1 _ _ (proj_mem ℬ 1 u) (proj_mem ℋ 1 a)))
  | add x₁ x₂ hx₁ hx₂ => exact hadd _ _ hx₁ hx₂

private lemma superTensor_hom_induction₂ {k₁ k₂ : ZMod 2} {P : (B ⊗[K] H) → (B ⊗[K] H) → Prop}
    (hadd_l : ∀ x₁ x₂ y, P x₁ y → P x₂ y → P (x₁ + x₂) y)
    (hadd_r : ∀ x y₁ y₂, P x y₁ → P x y₂ → P x (y₁ + y₂))
    (ht : ∀ (i₁ j₁ i₂ j₂ : ZMod 2) (u v : B) (a b : H),
      u ∈ ℬ i₁ → a ∈ ℋ j₁ → i₁ + j₁ = k₁ → v ∈ ℬ i₂ → b ∈ ℋ j₂ → i₂ + j₂ = k₂ →
        P (u ⊗ₜ[K] a) (v ⊗ₜ[K] b))
    {x y : B ⊗[K] H} (hx : x ∈ superTensorGrading ℬ ℋ k₁)
    (hy : y ∈ superTensorGrading ℬ ℋ k₂) : P x y :=
  superTensor_hom_induction ℬ ℋ (P := fun x ↦ P x y)
    (fun x₁ x₂ h1 h2 ↦ hadd_l x₁ x₂ y h1 h2)
    (fun i₁ j₁ u a hu ha hk₁ ↦
      superTensor_hom_induction ℬ ℋ (P := fun y ↦ P (u ⊗ₜ[K] a) y)
        (fun y₁ y₂ h1 h2 ↦ hadd_r (u ⊗ₜ[K] a) y₁ y₂ h1 h2)
        (fun i₂ j₂ v b hv hb hk₂ ↦ ht i₁ j₁ i₂ j₂ u v a b hu ha hk₁ hv hb hk₂) hy) hx

private lemma superTensor_hom_induction₃ {k₁ k₂ : ZMod 2}
    {P : (B ⊗[K] H) → (B ⊗[K] H) → (B ⊗[K] H) → Prop}
    (hadd₁ : ∀ x₁ x₂ y z, P x₁ y z → P x₂ y z → P (x₁ + x₂) y z)
    (hadd₂ : ∀ x y₁ y₂ z, P x y₁ z → P x y₂ z → P x (y₁ + y₂) z)
    (hadd₃ : ∀ x y z₁ z₂, P x y z₁ → P x y z₂ → P x y (z₁ + z₂))
    (ht : ∀ (i₁ j₁ i₂ j₂ i₃ j₃ : ZMod 2) (u v w : B) (a b c : H),
      u ∈ ℬ i₁ → a ∈ ℋ j₁ → i₁ + j₁ = k₁ → v ∈ ℬ i₂ → b ∈ ℋ j₂ → i₂ + j₂ = k₂ →
        w ∈ ℬ i₃ → c ∈ ℋ j₃ → P (u ⊗ₜ[K] a) (v ⊗ₜ[K] b) (w ⊗ₜ[K] c))
    {x y : B ⊗[K] H} (hx : x ∈ superTensorGrading ℬ ℋ k₁)
    (hy : y ∈ superTensorGrading ℬ ℋ k₂) (z : B ⊗[K] H) : P x y z :=
  superTensor_hom_induction₂ ℬ ℋ (P := fun x y ↦ P x y z)
    (fun x₁ x₂ y h1 h2 ↦ hadd₁ x₁ x₂ y z h1 h2)
    (fun x y₁ y₂ h1 h2 ↦ hadd₂ x y₁ y₂ z h1 h2)
    (fun i₁ j₁ i₂ j₂ u v a b hu ha hk₁ hv hb hk₂ ↦
      superTensor_induction ℬ ℋ (P := fun z ↦ P (u ⊗ₜ[K] a) (v ⊗ₜ[K] b) z)
        (fun z₁ z₂ h1 h2 ↦ hadd₃ (u ⊗ₜ[K] a) (v ⊗ₜ[K] b) z₁ z₂ h1 h2)
        (fun i₃ j₃ w c hw hc ↦ ht i₁ j₁ i₂ j₂ i₃ j₃ u v w a b c hu ha hk₁ hv hb hk₂ hw hc) z)
    hx hy

private def parityEnd : H →ₗ[K] H := proj ℋ 0 - proj ℋ 1

/-- Tensor product superalgebra multiplication (`Eq. \eqref{Om-g}`):
`(u ⊗ a) • (v ⊗ b) = (-1)^(|a||v|) (u •_B v) ⊗ (a · b)`. -/
def superTensorMul (mulB : B →ₗ[K] B →ₗ[K] B) (mulH : H →ₗ[K] H →ₗ[K] H) :
    (B ⊗[K] H) →ₗ[K] (B ⊗[K] H) →ₗ[K] (B ⊗[K] H) :=
  TensorProduct.lift <| LinearMap.mk₂ K
    (fun u a ↦ TensorProduct.lift <| LinearMap.mk₂ K
      (fun v b ↦ mulB u (proj ℬ 0 v) ⊗ₜ[K] mulH a b +
        mulB u (proj ℬ 1 v) ⊗ₜ[K] mulH (parityEnd ℋ a) b)
      (fun _ _ _ ↦ by simp only [map_add, TensorProduct.add_tmul]; abel)
      (fun _ _ _ ↦ by simp only [map_smul, TensorProduct.smul_tmul', smul_add])
      (fun _ _ _ ↦ by simp only [map_add, TensorProduct.tmul_add]; abel)
      (fun _ _ _ ↦ by simp only [map_smul, TensorProduct.tmul_smul, smul_add]))
    (fun _ _ _ ↦ TensorProduct.ext' fun _ _ ↦ by
      simp only [LinearMap.add_apply, TensorProduct.lift.tmul, LinearMap.mk₂_apply,
        map_add, TensorProduct.add_tmul]; abel)
    (fun _ _ _ ↦ TensorProduct.ext' fun _ _ ↦ by
      simp only [LinearMap.smul_apply, TensorProduct.lift.tmul, LinearMap.mk₂_apply,
        map_smul, TensorProduct.smul_tmul', smul_add])
    (fun _ _ _ ↦ TensorProduct.ext' fun _ _ ↦ by
      simp only [LinearMap.add_apply, TensorProduct.lift.tmul, LinearMap.mk₂_apply,
        map_add, TensorProduct.tmul_add]; abel)
    (fun _ _ _ ↦ TensorProduct.ext' fun _ _ ↦ by
      simp only [LinearMap.smul_apply, TensorProduct.lift.tmul, LinearMap.mk₂_apply,
        map_smul, TensorProduct.tmul_smul, smul_add])

/-- Evaluation of `superTensorMul` on pure tensors with homogeneous `a ∈ ℋ j`, `v ∈ ℬ k`. -/
theorem superTensorMul_tmul_of_mem (mulB : B →ₗ[K] B →ₗ[K] B) (mulH : H →ₗ[K] H →ₗ[K] H)
    {j k : ZMod 2} (u : B) {a : H} {v : B} (b : H) (ha : a ∈ ℋ j) (hv : v ∈ ℬ k) :
    superTensorMul ℬ ℋ mulB mulH (u ⊗ₜ[K] a) (v ⊗ₜ[K] b) =
      koszulSign j k • (mulB u v ⊗ₜ[K] mulH a b) := by
  simp only [superTensorMul, parityEnd, TensorProduct.lift.tmul, LinearMap.mk₂_apply,
    LinearMap.sub_apply]
  rcases eq_zero_or_eq_one j with rfl | rfl <;> rcases eq_zero_or_eq_one k with rfl | rfl
  · rw [proj_of_mem_same ℬ hv, proj_of_mem_ne (j := 1) ℬ hv (by decide)]; simp
  · rw [proj_of_mem_ne (j := 0) ℬ hv (by decide), proj_of_mem_same ℬ hv,
      proj_of_mem_same ℋ ha, proj_of_mem_ne (j := 1) ℋ ha (by decide)]; simp
  · rw [proj_of_mem_same ℬ hv, proj_of_mem_ne (j := 1) ℬ hv (by decide)]; simp
  · rw [proj_of_mem_ne (j := 0) ℬ hv (by decide), proj_of_mem_same ℬ hv,
      proj_of_mem_ne (j := 0) ℋ ha (by decide), proj_of_mem_same ℋ ha]
    simp [TensorProduct.tmul_neg]

/-- Tensor product bilinear form (`Eq. \eqref{Om-g}`):
`⟨u ⊗ a, v ⊗ b⟩ = (-1)^(|a||v|) ⟨u, v⟩_B Ω(a, b)`. -/
def superTensorForm (formB : LinearMap.BilinForm K B) (Ω : LinearMap.BilinForm K H) :
    LinearMap.BilinForm K (B ⊗[K] H) :=
  TensorProduct.lift <| LinearMap.mk₂ K
    (fun u a ↦ TensorProduct.lift <| LinearMap.mk₂ K
      (fun v b ↦ formB u (proj ℬ 0 v) * Ω a b + formB u (proj ℬ 1 v) * Ω (parityEnd ℋ a) b)
      (fun _ _ _ ↦ by simp only [map_add]; ring)
      (fun _ _ _ ↦ by simp only [map_smul, smul_eq_mul]; ring)
      (fun _ _ _ ↦ by simp only [map_add]; ring)
      (fun _ _ _ ↦ by simp only [map_smul, smul_eq_mul]; ring))
    (fun _ _ _ ↦ TensorProduct.ext' fun _ _ ↦ by
      simp only [LinearMap.add_apply, TensorProduct.lift.tmul, LinearMap.mk₂_apply, map_add]; ring)
    (fun _ _ _ ↦ TensorProduct.ext' fun _ _ ↦ by
      simp only [LinearMap.smul_apply, TensorProduct.lift.tmul, LinearMap.mk₂_apply,
        map_smul, smul_eq_mul]; ring)
    (fun _ _ _ ↦ TensorProduct.ext' fun _ _ ↦ by
      simp only [LinearMap.add_apply, TensorProduct.lift.tmul, LinearMap.mk₂_apply, map_add]; ring)
    (fun _ _ _ ↦ TensorProduct.ext' fun _ _ ↦ by
      simp only [LinearMap.smul_apply, TensorProduct.lift.tmul, LinearMap.mk₂_apply,
        map_smul, smul_eq_mul]; ring)

/-- Evaluation of `superTensorForm` on pure tensors with homogeneous `a ∈ ℋ j`, `v ∈ ℬ k`. -/
theorem superTensorForm_tmul_of_mem (formB : LinearMap.BilinForm K B) (Ω : LinearMap.BilinForm K H)
    {j k : ZMod 2} (u : B) {a : H} {v : B} (b : H) (ha : a ∈ ℋ j) (hv : v ∈ ℬ k) :
    superTensorForm ℬ ℋ formB Ω (u ⊗ₜ[K] a) (v ⊗ₜ[K] b) =
      koszulSign j k • (formB u v * Ω a b) := by
  simp only [superTensorForm, parityEnd, TensorProduct.lift.tmul, LinearMap.mk₂_apply,
    LinearMap.sub_apply]
  rcases eq_zero_or_eq_one j with rfl | rfl <;> rcases eq_zero_or_eq_one k with rfl | rfl
  · rw [proj_of_mem_same ℬ hv, proj_of_mem_ne (j := 1) ℬ hv (by decide)]; simp
  · rw [proj_of_mem_ne (j := 0) ℬ hv (by decide), proj_of_mem_same ℬ hv,
      proj_of_mem_same ℋ ha, proj_of_mem_ne (j := 1) ℋ ha (by decide)]; simp
  · rw [proj_of_mem_same ℬ hv, proj_of_mem_ne (j := 1) ℬ hv (by decide)]; simp
  · rw [proj_of_mem_ne (j := 0) ℬ hv (by decide), proj_of_mem_same ℬ hv,
      proj_of_mem_ne (j := 0) ℋ ha (by decide), proj_of_mem_same ℋ ha]; simp

private lemma isHomogeneousForm_superTensorForm {p : ZMod 2}
    {formB : LinearMap.BilinForm K B} {Ω : LinearMap.BilinForm K H}
    (hB_hom : IsHomogeneousForm ℬ p formB) (hΩ_hom : IsHomogeneousForm ℋ 0 Ω) :
    IsHomogeneousForm (superTensorGrading ℬ ℋ) p (superTensorForm ℬ ℋ formB Ω) := by
  have hB_hom' := isHomogeneousForm_iff.mp hB_hom
  have hΩ_hom' := isHomogeneousForm_iff.mp hΩ_hom
  refine isHomogeneousForm_iff.mpr fun k₁ k₂ x y hx hy hne ↦ ?_
  refine superTensor_hom_induction₂ ℬ ℋ (P := fun x y ↦ superTensorForm ℬ ℋ formB Ω x y = 0)
    (fun _ _ _ h1 h2 ↦ by simp [h1, h2]) (fun _ _ _ h1 h2 ↦ by simp [h1, h2])
    (fun i₁ j₁ i₂ j₂ u v a b hu ha hk₁ hv hb hk₂ ↦ ?_) hx hy
  rw [superTensorForm_tmul_of_mem ℬ ℋ formB Ω u b ha hv]
  by_cases hj : j₁ + j₂ = 0
  · have hi : i₁ + i₂ ≠ p := fun hi ↦ hne (by
      rw [← hk₁, ← hk₂, show i₁ + j₁ + (i₂ + j₂) = (i₁ + i₂) + (j₁ + j₂) by abel, hi, hj,
        add_zero])
    rw [hB_hom' i₁ i₂ u v hu hv hi, zero_mul, smul_zero]
  · rw [hΩ_hom' j₁ j₂ a b ha hb hj, mul_zero, smul_zero]

private lemma isSuperSymmForm_superTensorForm
    {formB : LinearMap.BilinForm K B} {Ω : LinearMap.BilinForm K H}
    (hB_symm : IsSuperSymmForm ℬ formB) (hΩ_symm : IsSuperSymmForm ℋ Ω) :
    IsSuperSymmForm (superTensorGrading ℬ ℋ) (superTensorForm ℬ ℋ formB Ω) := by
  have hB_symm' := isSuperSymmForm_iff.mp hB_symm
  have hΩ_symm' := isSuperSymmForm_iff.mp hΩ_symm
  refine isSuperSymmForm_iff.mpr fun k₁ k₂ x y hx hy ↦ ?_
  refine superTensor_hom_induction₂ ℬ ℋ
    (P := fun x y ↦
      superTensorForm ℬ ℋ formB Ω y x = koszulSign k₁ k₂ • superTensorForm ℬ ℋ formB Ω x y)
    (fun _ _ _ h1 h2 ↦ by simp [h1, h2]) (fun _ _ _ h1 h2 ↦ by simp [h1, h2])
    (fun i₁ j₁ i₂ j₂ u v a b hu ha hk₁ hv hb hk₂ ↦ ?_) hx hy
  rw [superTensorForm_tmul_of_mem ℬ ℋ formB Ω v a hb hu,
    superTensorForm_tmul_of_mem ℬ ℋ formB Ω u b ha hv, hB_symm' i₁ i₂ u v hu hv,
    hΩ_symm' j₁ j₂ a b ha hb, zunits_smul_mul, mul_zunits_smul, smul_smul, smul_smul, smul_smul,
    ← hk₁, ← hk₂]
  congr 1; fin_cases i₁ <;> fin_cases j₁ <;> fin_cases i₂ <;> fin_cases j₂ <;> decide

private lemma nondegenerate_superTensorForm_of_basis {ι : Type*} [Finite ι]
    [FiniteDimensional K H] {p : ZMod 2} {formB : LinearMap.BilinForm K B}
    {Ω : LinearMap.BilinForm K H} (e : Module.Basis ι K H) (par : ι → ZMod 2)
    (he : ∀ α, e α ∈ ℋ (par α)) (hB_nd : formB.Nondegenerate)
    (hH_PE : IsPseudoEuclideanSuperspace ℋ 0 Ω)
    (hF_hom : IsHomogeneousForm (superTensorGrading ℬ ℋ) p (superTensorForm ℬ ℋ formB Ω))
    (hF_symm : IsSuperSymmForm (superTensorGrading ℬ ℋ) (superTensorForm ℬ ℋ formB Ω)) :
    let _ := decompositionSuperTensor ℬ ℋ
    (superTensorForm ℬ ℋ formB Ω).Nondegenerate := by
  intro _
  classical
  have : Fintype ι := Fintype.ofFinite ι
  obtain ⟨hΩ_hom, hΩ_symm, _⟩ := isPseudoEuclideanSuperspace_iff.mp hH_PE
  have hΩ_hom' := isHomogeneousForm_iff.mp hΩ_hom
  have hΩ_symm' := isSuperSymmForm_iff.mp hΩ_symm
  rw [nondegenerate_iff_separatingLeft hF_hom hF_symm]
  intro x hx
  let coeff (α : ι) : (B ⊗[K] H) →ₗ[K] B := TensorProduct.lift <| LinearMap.mk₂ K
    (fun u a ↦ e.repr a α • u)
    (fun _ _ _ ↦ smul_add _ _ _) (fun _ _ _ ↦ smul_comm _ _ _)
    (fun _ _ _ ↦ by simp [add_smul]) (fun _ _ _ ↦ by simp [mul_smul])
  have hdecomp : ∀ z : B ⊗[K] H, ∑ α, coeff α z ⊗ₜ[K] e α = z := fun z ↦ by
    induction z using TensorProduct.inductionOn with
    | tmul u a =>
      simp only [coeff, TensorProduct.lift.tmul, LinearMap.mk₂_apply, TensorProduct.smul_tmul,
        ← TensorProduct.tmul_sum, e.sum_repr]
    | add z₁ z₂ hz₁ hz₂ =>
      simp only [map_add, TensorProduct.add_tmul, Finset.sum_add_distrib, hz₁, hz₂]
  rw [← hdecomp x]
  refine Finset.sum_eq_zero fun α _ ↦ ?_
  have hcoeff0 : coeff α x = 0 := hB_nd.1 (coeff α x) fun v ↦ by
    rw [← proj_zero_add_proj_one ℬ v, map_add]
    have hc_exists : ∃ c : H, ∀ β : ι,
        Ω (e β) c = koszulSign (par α) (par α) • (if β = α then (1 : K) else 0) := by
      refine ⟨proj ℋ (par α) (hH_PE.toDualEquiv.symm (e.dualBasis α)), fun β ↦ ?_⟩
      by_cases hpar : par β = par α
      · have hproj : proj ℋ (par α) (hH_PE.toDualEquiv.symm (e.dualBasis α)) =
            proj ℋ (par β + 0) (hH_PE.toDualEquiv.symm (e.dualBasis α)) := by rw [add_zero, hpar]
        rw [hΩ_symm' (par α) (par β) _ (e β) (proj_mem ℋ _ _) (he β), hproj,
          ← hΩ_hom.apply_left_eq_proj _ (he β), hH_PE.apply_toDualEquiv_symm, hpar,
          e.dualBasis_apply_self]
      · have hβα : β ≠ α := fun h ↦ hpar (congrArg par h)
        simp only [hβα, ↓reduceIte, smul_zero]
        refine hΩ_hom' (par β) (par α) _ _ (he β) (proj_mem ℋ _ _) fun hs ↦ hpar ?_
        have hs' : par β + par α = 0 := hs
        rcases eq_zero_or_eq_one (par β) with h1 | h1 <;>
          rcases eq_zero_or_eq_one (par α) with h2 | h2 <;>
          rw [h1, h2] at hs' ⊢
        · exact absurd hs' (by decide)
        · exact absurd hs' (by decide)
    obtain ⟨c, hc_eq⟩ := hc_exists
    have hcell : ∀ k : ZMod 2, formB (coeff α x) (proj ℬ k v) = 0 := fun k ↦ by
      have h0 := hx (proj ℬ k v ⊗ₜ[K] c)
      rw [← hdecomp x, map_sum, LinearMap.sum_apply, Finset.sum_eq_single α
        (fun β _ hβα ↦ by
          rw [superTensorForm_tmul_of_mem ℬ ℋ formB Ω _ c (he β) (proj_mem ℬ k v), hc_eq β]
          simp [hβα]) (by simp),
        superTensorForm_tmul_of_mem ℬ ℋ formB Ω _ c (he α) (proj_mem ℬ k v), hc_eq α,
        ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim), mul_zunits_smul, mul_one, smul_smul] at h0
      exact (units_smul_eq_zero_iff'' _).mp h0
    rw [hcell 0, hcell 1, add_zero]
  rw [hcoeff0, TensorProduct.zero_tmul]

private lemma isHomogeneousBilinearMap_superTensorMul
    {mulB : B →ₗ[K] B →ₗ[K] B} {mulH : H →ₗ[K] H →ₗ[K] H}
    (hB_even : IsHomogeneousBilinearMap ℬ 0 mulB)
    (hH_even : IsHomogeneousBilinearMap ℋ 0 mulH) :
    IsHomogeneousBilinearMap (superTensorGrading ℬ ℋ) 0 (superTensorMul ℬ ℋ mulB mulH) := by
  intro k₁ k₂ x y hx hy
  rw [add_zero]
  refine superTensor_hom_induction₂ ℬ ℋ
    (P := fun x y ↦ superTensorMul ℬ ℋ mulB mulH x y ∈ superTensorGrading ℬ ℋ (k₁ + k₂))
    (fun _ _ _ h1 h2 ↦ by simpa only [map_add, LinearMap.add_apply] using add_mem h1 h2)
    (fun _ _ _ h1 h2 ↦ by simpa only [map_add] using add_mem h1 h2)
    (fun i₁ j₁ i₂ j₂ u v a b hu ha hk₁ hv hb hk₂ ↦ ?_) hx hy
  rw [superTensorMul_tmul_of_mem ℬ ℋ mulB mulH u b ha hv]
  have hm : mulB u v ⊗ₜ[K] mulH a b ∈ superTensorGrading ℬ ℋ (k₁ + k₂) := by
    rw [show k₁ + k₂ = (i₁ + i₂) + (j₁ + j₂) by rw [← hk₁, ← hk₂]; abel]
    exact tmul_mem_superTensorGrading ℬ ℋ (by simpa using hB_even hu hv)
      (by simpa using hH_even ha hb)
  rcases Int.units_eq_one_or (koszulSign j₁ i₂) with h | h <;> simp [h, hm]

private lemma mulAssociator_superTensorMul_tmul
    {mulB : B →ₗ[K] B →ₗ[K] B} {mulH : H →ₗ[K] H →ₗ[K] H}
    (hB_even : IsHomogeneousBilinearMap ℬ 0 mulB)
    (hH_even : IsHomogeneousBilinearMap ℋ 0 mulH)
    (hH_assoc' : ∀ x y z : H, mulH (mulH x y) z = mulH x (mulH y z))
    {j₁ i₂ j₂ i₃ : ZMod 2} {u v w : B} {a b c : H}
    (ha : a ∈ ℋ j₁) (hv : v ∈ ℬ i₂) (hb : b ∈ ℋ j₂) (hw : w ∈ ℬ i₃) :
    LinearMap.mulAssociator (superTensorMul ℬ ℋ mulB mulH)
      (u ⊗ₜ[K] a) (v ⊗ₜ[K] b) (w ⊗ₜ[K] c) =
    (koszulSign j₁ i₂ * koszulSign (j₁ + j₂) i₃) •
      (LinearMap.mulAssociator mulB u v w ⊗ₜ[K] mulH (mulH a b) c) := by
  have hab : mulH a b ∈ ℋ (j₁ + j₂) := by simpa using hH_even ha hb
  have hvw : mulB v w ∈ ℬ (i₂ + i₃) := by simpa using hB_even hv hw
  rw [LinearMap.mulAssociator_apply, superTensorMul_tmul_of_mem ℬ ℋ mulB mulH u b ha hv,
    map_units_smul'', units_smul_linearMap_apply'',
    superTensorMul_tmul_of_mem ℬ ℋ mulB mulH (mulB u v) c hab hw,
    superTensorMul_tmul_of_mem ℬ ℋ mulB mulH v c hb hw, map_units_smul'',
    superTensorMul_tmul_of_mem ℬ ℋ mulB mulH u (mulH b c) ha hvw,
    smul_smul, smul_smul, hH_assoc' a b c,
    show koszulSign j₂ i₃ * koszulSign j₁ (i₂ + i₃) =
      koszulSign j₁ i₂ * koszulSign (j₁ + j₂) i₃ by
      fin_cases j₁ <;> fin_cases j₂ <;> fin_cases i₂ <;> fin_cases i₃ <;> decide,
    ← smul_sub, ← TensorProduct.sub_tmul, LinearMap.mulAssociator_apply]

private lemma isLeftSymmSuper_superTensorMul
    {mulB : B →ₗ[K] B →ₗ[K] B} {mulH : H →ₗ[K] H →ₗ[K] H}
    (hB_LS : IsLeftSymmSuper ℬ mulB) (hH_assoc : IsAssociativeSuper ℋ mulH)
    (hH_comm : IsSuperCommutativeMul ℋ mulH) :
    IsLeftSymmSuper (superTensorGrading ℬ ℋ) (superTensorMul ℬ ℋ mulB mulH) := by
  obtain ⟨hB_even, hB_LS'⟩ := (isLeftSymmSuper_iff ℬ).mp hB_LS
  obtain ⟨hH_even, hH_assoc'⟩ := (isAssociativeSuper_iff ℋ).mp hH_assoc
  obtain ⟨_, hH_comm'⟩ := (isSuperCommutativeMul_iff ℋ).mp hH_comm
  refine (isLeftSymmSuper_iff _).mpr ⟨isHomogeneousBilinearMap_superTensorMul ℬ ℋ hB_even hH_even,
    fun k₁ k₂ x y hx hy z ↦ ?_⟩
  refine superTensor_hom_induction₃ ℬ ℋ
    (P := fun x y z ↦ LinearMap.mulAssociator (superTensorMul ℬ ℋ mulB mulH) x y z =
      koszulSign k₁ k₂ • LinearMap.mulAssociator (superTensorMul ℬ ℋ mulB mulH) y x z)
    (fun _ _ _ _ h1 h2 ↦ by
      simp only [LinearMap.mulAssociator_apply, map_add, LinearMap.add_apply] at h1 h2 ⊢
      rw [← sub_add_sub_comm, h1, h2, ← smul_add, sub_add_sub_comm])
    (fun _ _ _ _ h1 h2 ↦ by
      simp only [LinearMap.mulAssociator_apply, map_add, LinearMap.add_apply] at h1 h2 ⊢
      rw [← sub_add_sub_comm, h1, h2, ← smul_add, sub_add_sub_comm])
    (fun _ _ _ _ h1 h2 ↦ by
      simp only [LinearMap.mulAssociator_apply, map_add] at h1 h2 ⊢
      rw [← sub_add_sub_comm, h1, h2, ← smul_add, sub_add_sub_comm])
    (fun i₁ j₁ i₂ j₂ i₃ _ u v w a b c hu ha hk₁ hv hb hk₂ hw _ ↦ ?_) hx hy z
  rw [mulAssociator_superTensorMul_tmul ℬ ℋ hB_even hH_even hH_assoc' ha hv hb hw,
    mulAssociator_superTensorMul_tmul ℬ ℋ hB_even hH_even hH_assoc' hb hu ha hw,
    hB_LS' i₁ i₂ u v hu hv w, hH_comm' j₂ j₁ b a hb ha, map_units_smul'',
    units_smul_linearMap_apply'', zunits_smul_tmul, tmul_zunits_smul, smul_smul, smul_smul,
    smul_smul, ← hk₁, ← hk₂]
  congr 1; fin_cases i₁ <;> fin_cases j₁ <;> fin_cases i₂ <;> fin_cases j₂ <;> fin_cases i₃ <;>
    decide

private lemma isRSuper_superTensorMul
    {mulB : B →ₗ[K] B →ₗ[K] B} {mulH : H →ₗ[K] H →ₗ[K] H}
    (hB_R : IsRSuper ℬ mulB) (hH_assoc : IsAssociativeSuper ℋ mulH)
    (hH_comm : IsSuperCommutativeMul ℋ mulH) :
    IsRSuper (superTensorGrading ℬ ℋ) (superTensorMul ℬ ℋ mulB mulH) := by
  obtain ⟨hB_even, hB_R'⟩ := (isRSuper_iff ℬ).mp hB_R
  obtain ⟨hH_even, hH_assoc'⟩ := (isAssociativeSuper_iff ℋ).mp hH_assoc
  obtain ⟨_, hH_comm'⟩ := (isSuperCommutativeMul_iff ℋ).mp hH_comm
  refine (isRSuper_iff _).mpr ⟨isHomogeneousBilinearMap_superTensorMul ℬ ℋ hB_even hH_even,
    fun k₁ k₂ x y hx hy z ↦ ?_⟩
  refine superTensor_hom_induction₃ ℬ ℋ
    (P := fun x y z ↦ superTensorMul ℬ ℋ mulB mulH (superTensorMul ℬ ℋ mulB mulH z x) y =
      koszulSign k₁ k₂ • superTensorMul ℬ ℋ mulB mulH (superTensorMul ℬ ℋ mulB mulH z y) x)
    (fun _ _ _ _ h1 h2 ↦ by simp [h1, h2])
    (fun _ _ _ _ h1 h2 ↦ by simp [h1, h2])
    (fun _ _ _ _ h1 h2 ↦ by simp [h1, h2])
    (fun i₁ j₁ i₂ j₂ _ j₃ u v w a b c hu ha hk₁ hv hb hk₂ _ hc ↦ ?_) hx hy z
  have hca : mulH c a ∈ ℋ (j₃ + j₁) := by simpa using hH_even hc ha
  have hcb : mulH c b ∈ ℋ (j₃ + j₂) := by simpa using hH_even hc hb
  rw [superTensorMul_tmul_of_mem ℬ ℋ mulB mulH w a hc hu, map_units_smul'',
    units_smul_linearMap_apply'', superTensorMul_tmul_of_mem ℬ ℋ mulB mulH (mulB w u) b hca hv,
    superTensorMul_tmul_of_mem ℬ ℋ mulB mulH w b hc hv, map_units_smul'',
    units_smul_linearMap_apply'', superTensorMul_tmul_of_mem ℬ ℋ mulB mulH (mulB w v) a hcb hu,
    hB_R' i₁ i₂ u v hu hv w, hH_assoc' c a b, hH_comm' j₁ j₂ a b ha hb, map_units_smul'',
    ← hH_assoc' c b a, zunits_smul_tmul, tmul_zunits_smul, smul_smul, smul_smul, smul_smul,
    smul_smul, smul_smul, ← hk₁, ← hk₂]
  congr 1; fin_cases i₁ <;> fin_cases j₁ <;> fin_cases i₂ <;> fin_cases j₂ <;> fin_cases j₃ <;>
    decide

private lemma isLeftMulSkew_superTensor
    {formB : LinearMap.BilinForm K B} {mulB : B →ₗ[K] B →ₗ[K] B}
    {Ω : LinearMap.BilinForm K H} {mulH : H →ₗ[K] H →ₗ[K] H}
    (hB_even : IsHomogeneousBilinearMap ℬ 0 mulB) (hB_Skew : IsLeftMulSkew ℬ formB mulB)
    (hH_comm : IsSuperCommutativeMul ℋ mulH) (hH_inv : IsInvariantForm mulH Ω) :
    IsLeftMulSkew (superTensorGrading ℬ ℋ)
      (superTensorForm ℬ ℋ formB Ω) (superTensorMul ℬ ℋ mulB mulH) := by
  obtain ⟨hH_even, hH_comm'⟩ := (isSuperCommutativeMul_iff ℋ).mp hH_comm
  have hB_Skew' := (isLeftMulSkew_iff ℬ).mp hB_Skew
  refine (isLeftMulSkew_iff _).mpr fun k₁ k₂ x y hx hy z ↦ ?_
  refine superTensor_hom_induction₃ ℬ ℋ
    (P := fun x y z ↦
      superTensorForm ℬ ℋ formB Ω (superTensorMul ℬ ℋ mulB mulH x y) z =
        -(koszulSign k₁ k₂ •
          superTensorForm ℬ ℋ formB Ω y (superTensorMul ℬ ℋ mulB mulH x z)))
    (fun _ _ _ _ h1 h2 ↦ by simp [h1, h2]; abel)
    (fun _ _ _ _ h1 h2 ↦ by simp [h1, h2]; abel)
    (fun _ _ _ _ h1 h2 ↦ by simp [h1, h2]; abel)
    (fun i₁ j₁ i₂ j₂ i₃ _ u v w a b c hu ha hk₁ hv hb hk₂ hw _ ↦ ?_) hx hy z
  have hab : mulH a b ∈ ℋ (j₁ + j₂) := by simpa using hH_even ha hb
  have huw : mulB u w ∈ ℬ (i₁ + i₃) := by simpa using hB_even hu hw
  rw [superTensorMul_tmul_of_mem ℬ ℋ mulB mulH u b ha hv, map_units_smul'',
    units_smul_linearMap_apply'', superTensorForm_tmul_of_mem ℬ ℋ formB Ω (mulB u v) c hab hw,
    superTensorMul_tmul_of_mem ℬ ℋ mulB mulH u c ha hw, map_units_smul'',
    superTensorForm_tmul_of_mem ℬ ℋ formB Ω v (mulH a c) hb huw, hB_Skew' i₁ i₂ u v hu hv w,
    hH_comm' j₁ j₂ a b ha hb, map_units_smul'', units_smul_linearMap_apply'', hH_inv b a c,
    neg_mul, zunits_smul_mul, mul_zunits_smul, smul_neg, smul_neg, smul_smul, smul_smul,
    smul_smul, smul_smul, smul_smul, ← hk₁, ← hk₂]
  congr 2; fin_cases i₁ <;> fin_cases j₁ <;> fin_cases i₂ <;> fin_cases j₂ <;> fin_cases i₃ <;>
    decide

/-- Proposition (Section 3.1): the tensor product (`Eq. \eqref{Om-g}`) of a pseudo-Euclidean
Novikov superalgebra `(B, •_B, ⟨·,·⟩_B)` of parity `p` with a finite-dimensional associative
supercommutative superalgebra `(H, ·, Ω)` carrying an even non-degenerate invariant supersymmetric
bilinear form `Ω` is a pseudo-Euclidean Novikov superalgebra of parity `p`. -/
theorem isPseudoEuclideanNovikovSuper_superTensor [FiniteDimensional K H] {p : ZMod 2}
    {formB : LinearMap.BilinForm K B} {mulB : B →ₗ[K] B →ₗ[K] B}
    {Ω : LinearMap.BilinForm K H} {mulH : H →ₗ[K] H →ₗ[K] H}
    (hB : IsPseudoEuclideanNovikovSuper ℬ p formB mulB)
    (hH_assoc : IsAssociativeSuper ℋ mulH) (hH_comm : IsSuperCommutativeMul ℋ mulH)
    (hH_PE : IsPseudoEuclideanSuperspace ℋ 0 Ω) (hH_inv : IsInvariantForm mulH Ω) :
    let _ := decompositionSuperTensor ℬ ℋ
    IsPseudoEuclideanNovikovSuper (superTensorGrading ℬ ℋ) p
      (superTensorForm ℬ ℋ formB Ω) (superTensorMul ℬ ℋ mulB mulH) := by
  intro _
  obtain ⟨hB_PE, hB_Nov, hB_Skew⟩ := (isPseudoEuclideanNovikovSuper_iff ℬ).mp hB
  obtain ⟨hB_hom, hB_symm, hB_nd⟩ := isPseudoEuclideanSuperspace_iff.mp hB_PE
  obtain ⟨hB_LS, hB_R⟩ := (isNovikovSuper_iff ℬ).mp hB_Nov
  obtain ⟨hΩ_hom, hΩ_symm, _⟩ := isPseudoEuclideanSuperspace_iff.mp hH_PE
  have hF_hom := isHomogeneousForm_superTensorForm ℬ ℋ hB_hom hΩ_hom
  have hF_symm := isSuperSymmForm_superTensorForm ℬ ℋ hB_symm hΩ_symm
  have hF_nd := nondegenerate_superTensorForm_of_basis ℬ ℋ (gradedBasis ℋ)
    (Sum.elim (fun _ ↦ 0) (fun _ ↦ 1)) (gradedBasis_mem ℋ) hB_nd hH_PE hF_hom hF_symm
  exact (isPseudoEuclideanNovikovSuper_iff _).mpr
    ⟨isPseudoEuclideanSuperspace_iff.mpr ⟨hF_hom, hF_symm, hF_nd⟩,
     (isNovikovSuper_iff _).mpr
       ⟨isLeftSymmSuper_superTensorMul ℬ ℋ hB_LS hH_assoc hH_comm,
        isRSuper_superTensorMul ℬ ℋ hB_R hH_assoc hH_comm⟩,
     isLeftMulSkew_superTensor ℬ ℋ ((isLeftSymmSuper_iff ℬ).mp hB_LS).1 hB_Skew hH_comm hH_inv⟩

end TensorProductConstruction

/-! ### Lemma `\ref{Lemma11}`, Proposition `\ref{Pr1}`, and Corollary L932 -/

section KeyLemmaAndPr1

variable {K A : Type*} [Field K] [AddCommGroup A] [Module K A]
variable {𝒜 : ZMod 2 → Submodule K A} [DirectSum.Decomposition 𝒜]

/-- Lemma `\ref{Lemma11}`: if `(A, •, B)` is a pseudo-Euclidean superalgebra with
`B`-antisymmetric left multiplications and `[R_u^•, R_v^•] = 0` (`IsRSuper`), then
`(u • v) • w = 0` for all `u, v, w ∈ A`. -/
theorem mul_mul_eq_zero_of_isRSuper_of_isLeftMulSkew [CharZero K] {p : ZMod 2}
    {B : LinearMap.BilinForm K A} {mul : A →ₗ[K] A →ₗ[K] A}
    (hPE : IsPseudoEuclideanSuperspace 𝒜 p B) (hR : IsRSuper 𝒜 mul)
    (hSkew : IsLeftMulSkew 𝒜 B mul) (u v w : A) : mul (mul u v) w = 0 := by
  obtain ⟨_, hS, hnd⟩ := isPseudoEuclideanSuperspace_iff.mp hPE
  obtain ⟨he, hR'⟩ := (isRSuper_iff 𝒜).mp hR
  have hS' := isSuperSymmForm_iff.mp hS
  have hSk := (isLeftMulSkew_iff 𝒜).mp hSkew
  have hhom : ∀ {i j k l : ZMod 2} {a b c d : A}, a ∈ 𝒜 i → b ∈ 𝒜 j → c ∈ 𝒜 k → d ∈ 𝒜 l →
      B (mul (mul a b) c) d = 0 := fun {i j k l a b c d} ha hb hc hd ↦ by
    have hab : mul a b ∈ 𝒜 (i + j) := by simpa only [add_zero] using he ha hb
    have had : mul a d ∈ 𝒜 (i + l) := by simpa only [add_zero] using he ha hd
    have hac : mul a c ∈ 𝒜 (i + k) := by simpa only [add_zero] using he ha hc
    have hadb : mul (mul a d) b ∈ 𝒜 (i + l + j) := by simpa only [add_zero] using he had hb
    have e6 : B b (mul (mul a c) d) = -(koszulSign (i + k) j • B (mul (mul a c) b) d) := by
      have h := congrArg (koszulSign (i + k) j • ·) (hSk (i + k) j (mul a c) b hac hb d)
      rw [smul_neg, smul_smul, koszulSign_mul_self, one_smul] at h
      exact neg_eq_iff_eq_neg.mp h.symm
    refine eq_zero_of_eq_neg' ?_
    conv_lhs =>
      rw [hSk (i + j) k (mul a b) c hab hc d, hR' j l b d hb hd a, map_units_smul'',
        hS' (i + l + j) k (mul (mul a d) b) c hadb hc, hSk (i + l) j (mul a d) b had hb c,
        hR' l k d c hd hc a, map_units_smul'', e6, hR' k j c b hc hb a, map_units_smul'',
        units_smul_linearMap_apply'']
      simp only [smul_neg, neg_neg, smul_smul]
      rw [show koszulSign (i + j) k * (koszulSign j l * (koszulSign (i + l + j) k *
          (koszulSign (i + l) j * (koszulSign l k * (koszulSign (i + k) j * koszulSign k j))))) =
          1 by fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> decide, one_smul]
  refine hnd.1 _ fun z ↦ ?_
  rw [← proj_zero_add_proj_one 𝒜 u, ← proj_zero_add_proj_one 𝒜 v,
    ← proj_zero_add_proj_one 𝒜 w, ← proj_zero_add_proj_one 𝒜 z]
  simp only [map_add, LinearMap.add_apply,
    hhom (proj_mem 𝒜 _ _) (proj_mem 𝒜 _ _) (proj_mem 𝒜 _ _) (proj_mem 𝒜 _ _), add_zero]

/-- Equivalent forms of Lemma `\ref{Lemma11}`: `L_{u • v} = 0`, `R_u ∘ R_v = 0`, and
`R_u ∘ L_v = 0`. -/
theorem mul_ops_eq_zero_of_isRSuper_of_isLeftMulSkew [CharZero K] {p : ZMod 2}
    {B : LinearMap.BilinForm K A} {mul : A →ₗ[K] A →ₗ[K] A}
    (hPE : IsPseudoEuclideanSuperspace 𝒜 p B) (hR : IsRSuper 𝒜 mul)
    (hSkew : IsLeftMulSkew 𝒜 B mul) :
    (∀ u v : A, leftMul mul (mul u v) = 0) ∧
      (∀ u v : A, (rightMul 𝒜 mul u).comp (rightMul 𝒜 mul v) = 0) ∧
      (∀ u v : A, (rightMul 𝒜 mul u).comp (leftMul mul v) = 0) := by
  have hz := mul_mul_eq_zero_of_isRSuper_of_isLeftMulSkew hPE hR hSkew
  have he := ((isRSuper_iff 𝒜).mp hR).1
  refine ⟨fun u v ↦ LinearMap.ext fun w ↦ by
      rw [leftMul_apply, LinearMap.zero_apply]; exact hz u v w,
    fun u v ↦ ?_, fun u v ↦ ?_⟩
  · refine linearMap_ext_of_mem 𝒜 fun k w hw ↦ ?_
    rw [LinearMap.comp_apply, LinearMap.zero_apply]
    refine biadd_eq_zero_of_hom 𝒜 (fun a b ↦ rightMul 𝒜 mul a (rightMul 𝒜 mul b w))
      (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun i j a b ha hb ↦ ?_) u v
    have hwb : mul w b ∈ 𝒜 (k + j) := by simpa using he hw hb
    rw [rightMul_apply_of_mem 𝒜 mul hb hw, map_units_smul'',
      rightMul_apply_of_mem 𝒜 mul ha hwb, hz, smul_zero, smul_zero]
  · refine linearMap_ext_of_mem 𝒜 fun k w hw ↦ ?_
    rw [LinearMap.comp_apply, LinearMap.zero_apply, leftMul_apply]
    refine biadd_eq_zero_of_hom 𝒜 (fun a b ↦ rightMul 𝒜 mul a (mul b w))
      (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun i j a b ha hb ↦ ?_) u v
    have hbw : mul b w ∈ 𝒜 (j + k) := by simpa using he hb hw
    rw [rightMul_apply_of_mem 𝒜 mul ha hbw, hz, smul_zero]

/-- Proposition `\ref{Pr1}`: for a pseudo-Euclidean superalgebra with `B`-antisymmetric left
multiplications, the four assertions are equivalent:
(i) Novikov, (ii) `LR`-superalgebra, (iii) left-Leibniz `L`-superalgebra,
(iv) `L_{u • v} = 0` and `[L_u, L_v] = 0` (`Eq. \eqref{kly0}`). -/
theorem tfae_isNovikovSuper_of_isLeftMulSkew [CharZero K] {p : ZMod 2}
    {B : LinearMap.BilinForm K A} {mul : A →ₗ[K] A →ₗ[K] A}
    (hPE : IsPseudoEuclideanSuperspace 𝒜 p B) (hmul : IsHomogeneousBilinearMap 𝒜 0 mul)
    (hSkew : IsLeftMulSkew 𝒜 B mul) :
    List.TFAE
      [ IsNovikovSuper 𝒜 mul,
        IsLRSuper 𝒜 mul,
        IsLeftLeibnizSuper 𝒜 mul ∧ IsLSuper 𝒜 mul,
        (∀ u v : A, leftMul mul (mul u v) = 0) ∧
          ∀ (i j : ZMod 2) (u v : A), u ∈ 𝒜 i → v ∈ 𝒜 j →
            supercommutator i j (leftMul mul u) (leftMul mul v) = 0 ] := by
  tfae_have 1 → 4 := fun hNov ↦ by
    obtain ⟨hLS, hR⟩ := (isNovikovSuper_iff 𝒜).mp hNov
    have hL0 := (mul_ops_eq_zero_of_isRSuper_of_isLeftMulSkew hPE hR hSkew).1
    refine ⟨hL0, fun i j u v hu hv ↦ ?_⟩
    rw [← ((isLeftSymmSuper_iff_leftMul_superComm mul).mp hLS).2 i j u v hu hv,
      unnormSuperComm_apply_of_mem 𝒜 mul hu hv, leftMul_def, map_sub, map_units_smul'',
      ← leftMul_def mul (mul u v), ← leftMul_def mul (mul v u), hL0, hL0, smul_zero, sub_self]
  tfae_have 4 → 3 := fun ⟨hL0, hcomm⟩ ↦
    ⟨(isLeftLeibnizSuper_iff_leftMul_mul mul).mpr ⟨hmul, fun i j u v hu hv ↦ by
        rw [hL0, hcomm i j u v hu hv]⟩,
     (isLSuper_iff_leftMul_supercommutator_eq_zero mul).mpr ⟨hmul, hcomm⟩⟩
  tfae_have 3 → 4 := fun ⟨hLeib, hL⟩ ↦ by
    have hcomm := ((isLSuper_iff_leftMul_supercommutator_eq_zero mul).mp hL).2
    have hLeib' := ((isLeftLeibnizSuper_iff_leftMul_mul mul).mp hLeib).2
    refine ⟨fun u v ↦ biadd_eq_zero_of_hom 𝒜 (fun a b ↦ leftMul mul (mul a b))
      (fun _ _ _ ↦ by simp [leftMul_def]) (fun _ _ _ ↦ by simp [leftMul_def])
      (fun i j a b ha hb ↦ by rw [hLeib' i j a b ha hb, hcomm i j a b ha hb]) u v, hcomm⟩
  tfae_have 4 → 2 := fun ⟨hL0, hcomm⟩ ↦ by
    have hz : ∀ a b c : A, mul (mul a b) c = 0 := fun a b c ↦ by
      simpa only [leftMul_apply, LinearMap.zero_apply] using LinearMap.congr_fun (hL0 a b) c
    exact (isLRSuper_iff 𝒜).mpr
      ⟨(isLSuper_iff_leftMul_supercommutator_eq_zero mul).mpr ⟨hmul, hcomm⟩,
       (isRSuper_iff 𝒜).mpr ⟨hmul, fun _ _ u v _ _ w ↦ by rw [hz, hz, smul_zero]⟩⟩
  tfae_have 2 → 1 := fun hLR ↦ by
    obtain ⟨hL, hR⟩ := (isLRSuper_iff 𝒜).mp hLR
    have hz := mul_mul_eq_zero_of_isRSuper_of_isLeftMulSkew hPE hR hSkew
    refine (isNovikovSuper_iff 𝒜).mpr ⟨(isLeftSymmSuper_iff 𝒜).mpr ⟨hmul, fun i j u v hu hv w ↦ ?_⟩,
      hR⟩
    simp only [LinearMap.mulAssociator_apply, hz, zero_sub, smul_neg, neg_inj]
    exact ((isLSuper_iff 𝒜).mp hL).2 i j u v hu hv w
  tfae_finish

/-- Direct consequences of Lemma `\ref{Lemma11}` and Proposition `\ref{Pr1}` for a
pseudo-Euclidean Novikov superalgebra (`Eq. \eqref{kly0}`). -/
theorem IsPseudoEuclideanNovikovSuper.eq_kly0 [CharZero K] {p : ZMod 2}
    {B : LinearMap.BilinForm K A} {mul : A →ₗ[K] A →ₗ[K] A}
    (hPEN : IsPseudoEuclideanNovikovSuper 𝒜 p B mul) :
    (∀ u v w : A, mul (mul u v) w = 0) ∧
      (∀ u v : A, leftMul mul (mul u v) = 0) ∧
      (∀ (i j : ZMod 2) (u v : A), u ∈ 𝒜 i → v ∈ 𝒜 j →
        supercommutator i j (leftMul mul u) (leftMul mul v) = 0) ∧
      (∀ u v : A, (rightMul 𝒜 mul u).comp (rightMul 𝒜 mul v) = 0) ∧
      (∀ u v : A, (rightMul 𝒜 mul u).comp (leftMul mul v) = 0) := by
  obtain ⟨hPE, hNov, hSkew⟩ := (isPseudoEuclideanNovikovSuper_iff 𝒜).mp hPEN
  obtain ⟨hLS, hR⟩ := (isNovikovSuper_iff 𝒜).mp hNov
  have he := ((isLeftSymmSuper_iff 𝒜).mp hLS).1
  have h4 := ((tfae_isNovikovSuper_of_isLeftMulSkew hPE he hSkew).out 1 4).mp hNov
  have hops := mul_ops_eq_zero_of_isRSuper_of_isLeftMulSkew hPE hR hSkew
  exact ⟨mul_mul_eq_zero_of_isRSuper_of_isLeftMulSkew hPE hR hSkew, h4.1, h4.2, hops.2.1, hops.2.2⟩

/-- Corollary (Section 3.1): a pseudo-Euclidean Novikov superalgebra `(A, •, B)` is
right-symmetric iff its sub-adjacent Lie superalgebra `A⁻` is `2`-step nilpotent. -/
theorem isRightSymmSuper_iff_isTwoStepNilpotentLieSuper [CharZero K] {p : ZMod 2}
    {B : LinearMap.BilinForm K A} {mul : A →ₗ[K] A →ₗ[K] A}
    (hPEN : IsPseudoEuclideanNovikovSuper 𝒜 p B mul) :
    let _ :=
      ((isPseudoEuclideanNovikovSuper_iff 𝒜).mp hPEN).2.1.isLieAdmissibleSuper.toLieSuperalgebra
    IsRightSymmSuper 𝒜 mul ↔ IsTwoStepNilpotentLieSuper 𝒜 := by
  intro _
  obtain ⟨_, hNov, _⟩ := (isPseudoEuclideanNovikovSuper_iff 𝒜).mp hPEN
  have he := ((isLeftSymmSuper_iff 𝒜).mp ((isNovikovSuper_iff 𝒜).mp hNov).1).1
  have ⟨_, hL0, _, hRR, _⟩ := hPEN.eq_kly0
  have had : ∀ u v : A, LieSuperalgebra.bracket 𝒜 (LieSuperalgebra.bracket 𝒜 u v) =
      -rightMul 𝒜 mul (unnormSuperComm 𝒜 mul u v) := fun u v ↦ LinearMap.ext fun w ↦ by
    change unnormSuperComm 𝒜 mul (unnormSuperComm 𝒜 mul u v) w = _
    rw [unnormSuperComm_eq_leftMul_sub_rightMul 𝒜 mul, LinearMap.neg_apply]
    have hLu : leftMul mul (unnormSuperComm 𝒜 mul u v) = 0 :=
      biadd_eq_zero_of_hom 𝒜 (fun a b ↦ leftMul mul (unnormSuperComm 𝒜 mul a b))
        (fun _ _ _ ↦ by simp only [leftMul_def, map_add, LinearMap.add_apply])
        (fun _ _ _ ↦ by simp only [leftMul_def, map_add])
        (fun i j a b ha hb ↦ by
          rw [unnormSuperComm_apply_of_mem 𝒜 mul ha hb, leftMul_def, map_sub, map_units_smul'',
            ← leftMul_def mul (mul a b), ← leftMul_def mul (mul b a), hL0, hL0, smul_zero,
            sub_self]) u v
    rw [hLu, LinearMap.zero_apply, zero_sub]
  rw [isRightSymmSuper_iff_rightMul_superComm, isTwoStepNilpotentLieSuper_iff]
  constructor
  · rintro ⟨_, hRcomm⟩ u v w
    have hcomm0 : ∀ x y : A, rightMul 𝒜 mul (unnormSuperComm 𝒜 mul x y) = 0 :=
      biadd_eq_zero_of_hom 𝒜 (fun a b ↦ rightMul 𝒜 mul (unnormSuperComm 𝒜 mul a b))
        (fun _ _ _ ↦ by simp only [map_add, LinearMap.add_apply])
        (fun _ _ _ ↦ by simp only [map_add]) (fun i j a b ha hb ↦ by
          rw [hRcomm i j a b ha hb, supercommutator_def]
          change -((rightMul 𝒜 mul a).comp (rightMul 𝒜 mul b) -
            koszulSign i j • (rightMul 𝒜 mul b).comp (rightMul 𝒜 mul a)) = 0
          rw [hRR, hRR, smul_zero, sub_self, neg_zero])
    have hhom : ∀ {i j k : ZMod 2} {a b c : A}, a ∈ 𝒜 i → b ∈ 𝒜 j → c ∈ 𝒜 k →
        LieSuperalgebra.bracket 𝒜 a (LieSuperalgebra.bracket 𝒜 b c) = 0 := fun ha hb hc ↦
      (LieSuperalgebra.bracket_eq_zero_comm_of_mem 𝒜 ha
        (LieSuperalgebra.bracket_mem_grading hb hc)).mpr (by rw [had, hcomm0, neg_zero]; rfl)
    rw [← proj_zero_add_proj_one 𝒜 u, ← proj_zero_add_proj_one 𝒜 v, ← proj_zero_add_proj_one 𝒜 w]
    simp only [map_add, LinearMap.add_apply,
      hhom (proj_mem 𝒜 _ _) (proj_mem 𝒜 _ _) (proj_mem 𝒜 _ _), add_zero]
  · intro hnil
    refine ⟨he, fun i j u v hu hv ↦ ?_⟩
    have hsc0 : supercommutator i j (rightMul 𝒜 mul u) (rightMul 𝒜 mul v) = 0 := by
      rw [supercommutator_def]
      change (rightMul 𝒜 mul u).comp (rightMul 𝒜 mul v) -
        koszulSign i j • (rightMul 𝒜 mul v).comp (rightMul 𝒜 mul u) = 0
      rw [hRR, hRR, smul_zero, sub_self]
    rw [hsc0, neg_zero]
    refine linearMap_ext_of_mem 𝒜 fun _ w hw ↦ ?_
    have h0 := (LieSuperalgebra.bracket_eq_zero_comm_of_mem 𝒜
      (LieSuperalgebra.bracket_mem_grading hu hv) hw).mpr (hnil w u v)
    rw [had u v, LinearMap.neg_apply, neg_eq_zero] at h0
    exact h0

end KeyLemmaAndPr1

end Papers.arxiv_2605_20775
