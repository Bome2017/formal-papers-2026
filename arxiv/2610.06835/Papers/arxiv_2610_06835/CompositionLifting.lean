module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shalev Ben-David, M. H. Ebtehaj,
   "Distributional Quantum Query Complexity", arXiv:2610.06835,
   https://arxiv.org/abs/2610.06835. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_06835.ShaltielFree

/-!
# Composition Lifting Map, Adjoint Channel, and Filtered Norms (Section 7.1)

This file formalizes the lifting construction for composed problems `f ∘ g^{⊗ n}` from Section 7.1
of *Distributional Quantum Query Complexity* (Ben-David & Ebtehaj, arXiv:2610.06835):

- `CompDom`, `compInp`, `compProj`, `compDist`: domain, oracle, projection, and composed
  distribution `η = μ ∘ (ν₀, ν₁)`.
- `compG` (`def:composition-G`) and `G_properties` (`lem:G-properties` i–iii).
- `compLift` (`E^↑_Γ`) and `compAdj` (`E^↓_Γ`) (`def:composition-lifting-map`), with an explicit
  Kraus TP realization `compAdj_kraus` yielding complete positivity, trace preservation, trace-norm
  contraction, and fidelity data processing.
- `composition_channel_properties` (`lem:composition-channel-properties` i–iv).
- `comp_adjoint_applications` (`lem:comp-adjoint-applications` i–iii): preservation of initial
  state, valid Gram matrices `G_ε^η(f ∘ g) → G_ε^μ(f)`, and relaxed targets `R_δ^η → R_δ^μ`.
- `composition_filtered_norms` (`lem:composition-filtered-norms`):
  `‖E^↑_Γ(X) ⊙ Δ_{ij}‖ ≤ ‖X ⊙ Δ_i‖ · ‖Γ ⊙ Δ_j‖`.
-/

open scoped Matrix MatrixOrder ComplexOrder BigOperators
open Matrix Cslib.Quantum

namespace Papers.arxiv_2610_06835

public section

/-! ### Composed domain, oracle, distribution, and `G` (`def:composition-G`) -/

section ComposedSetup

variable {Dom_f Dom_g ι_g Ω : Type*} {n : ℕ}

/-- Domain `ḡ⁻¹(Σ) ⊆ Dom_g^n` of the composed problem `f ∘ g^{⊗ n}`. -/
abbrev CompDom (inp_f : Dom_f → Fin n → Bool) (g : Dom_g → Bool) : Type _ :=
  {x : Fin n → Dom_g // ∃ z : Dom_f, ∀ i : Fin n, g (x i) = inp_f z i}

/-- Oracle for the composed problem on coordinate `(i, j) : Fin n × ι_g`. -/
@[expose] def compInp (inp_f : Dom_f → Fin n → Bool) (inp_g : Dom_g → ι_g → Bool)
    (g : Dom_g → Bool) (x : CompDom inp_f g) (p : Fin n × ι_g) : Bool :=
  inp_g (x.1 p.1) p.2

lemma compInp_apply (inp_f : Dom_f → Fin n → Bool) (inp_g : Dom_g → ι_g → Bool)
    (g : Dom_g → Bool) (x : CompDom inp_f g) (p : Fin n × ι_g) :
    compInp inp_f inp_g g x p = inp_g (x.1 p.1) p.2 := rfl

lemma compInp_injective {inp_f : Dom_f → Fin n → Bool} {inp_g : Dom_g → ι_g → Bool}
    (hinj_g : Function.Injective inp_g) (g : Dom_g → Bool) :
    Function.Injective (compInp inp_f inp_g g) := by
  intro x y hxy
  apply Subtype.ext
  funext i
  apply hinj_g
  funext j
  exact congr_fun hxy (i, j)

/-- Unique outer input `z = ḡ(x) ∈ Dom_f` corresponding to `x ∈ CompDom inp_f g`. -/
@[expose] noncomputable def compProj {inp_f : Dom_f → Fin n → Bool} {g : Dom_g → Bool}
    (_hinj_f : Function.Injective inp_f) (x : CompDom inp_f g) : Dom_f :=
  Classical.choose x.2

lemma compProj_spec {inp_f : Dom_f → Fin n → Bool} {g : Dom_g → Bool}
    (hinj_f : Function.Injective inp_f) (x : CompDom inp_f g) (i : Fin n) :
    g (x.1 i) = inp_f (compProj hinj_f x) i :=
  Classical.choose_spec x.2 i

lemma compProj_eq_iff {inp_f : Dom_f → Fin n → Bool} {g : Dom_g → Bool}
    (hinj_f : Function.Injective inp_f) (x : CompDom inp_f g) (z : Dom_f) :
    compProj hinj_f x = z ↔ ∀ i : Fin n, g (x.1 i) = inp_f z i := by
  constructor
  · rintro rfl i; exact compProj_spec hinj_f x i
  · intro h
    apply hinj_f
    funext i
    rw [← compProj_spec hinj_f x i, h i]

/-- Composed distribution `η = μ ∘ (ν₀, ν₁)` on `CompDom inp_f g`. -/
@[expose] noncomputable def compDist {inp_f : Dom_f → Fin n → Bool} {g : Dom_g → Bool}
    (hinj_f : Function.Injective inp_f) (μ : Dom_f → ℝ) (ν₀ ν₁ : Dom_g → ℝ)
    (x : CompDom inp_f g) : ℝ :=
  μ (compProj hinj_f x) * ∏ i : Fin n, if g (x.1 i) then ν₁ (x.1 i) else ν₀ (x.1 i)

lemma compDist_apply {inp_f : Dom_f → Fin n → Bool} {g : Dom_g → Bool}
    (hinj_f : Function.Injective inp_f) (μ : Dom_f → ℝ) (ν₀ ν₁ : Dom_g → ℝ)
    (x : CompDom inp_f g) :
    compDist hinj_f μ ν₀ ν₁ x =
      μ (compProj hinj_f x) * ∏ i : Fin n, if g (x.1 i) then ν₁ (x.1 i) else ν₀ (x.1 i) := rfl

/-- Helper: sum over `x ∈ CompDom` with `compProj x = z` of a product `∏ i, h i (x i)`. -/
lemma sum_compDom_fiber_prod [Fintype Dom_f] [DecidableEq Dom_f] [Fintype Dom_g]
    {inp_f : Dom_f → Fin n → Bool} {g : Dom_g → Bool}
    (hinj_f : Function.Injective inp_f) (z : Dom_f) {R : Type*} [CommSemiring R]
    (h : Fin n → Dom_g → R) :
    (∑ x : CompDom inp_f g, if compProj hinj_f x = z then ∏ i : Fin n, h i (x.1 i) else 0) =
      ∏ i : Fin n, ∑ a : Dom_g, if g a = inp_f z i then h i a else 0 := by
  classical
  have h1 : (∑ x : CompDom inp_f g,
        if compProj hinj_f x = z then ∏ i : Fin n, h i (x.1 i) else 0) =
      ∑ x : Fin n → Dom_g,
        if ∀ i : Fin n, g (x i) = inp_f z i then ∏ i : Fin n, h i (x i) else 0 := by
    rw [← Finset.sum_filter (p := fun x : CompDom inp_f g => compProj hinj_f x = z)]
    rw [← Finset.sum_filter (p := fun x : Fin n → Dom_g => ∀ i : Fin n, g (x i) = inp_f z i)]
    refine Finset.sum_bij (fun x _ => x.1) ?_ ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact (compProj_eq_iff hinj_f x z).mp hx
    · intro x₁ _ x₂ _ hEq; exact Subtype.ext hEq
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      refine ⟨⟨x, z, hx⟩, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact (compProj_eq_iff hinj_f ⟨x, z, hx⟩ z).mpr hx
    · intro _ _; rfl
  rw [h1, Fintype.prod_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  split_ifs with hall
  · refine Finset.prod_congr rfl fun i _ => by simp [hall i]
  · push Not at hall
    obtain ⟨i₀, hi₀⟩ := hall
    symm
    exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])

lemma compDist_isProbDist [Fintype Dom_f] [Fintype Dom_g]
    {inp_f : Dom_f → Fin n → Bool} {g : Dom_g → Bool}
    (hinj_f : Function.Injective inp_f)
    {μ : Dom_f → ℝ} (hμ : IsProbDist μ)
    {ν₀ ν₁ : Dom_g → ℝ} (hν₀ : IsProbDist ν₀) (hν₁ : IsProbDist ν₁)
    (hsupp₀ : ∀ a, g a ≠ false → ν₀ a = 0) (hsupp₁ : ∀ a, g a ≠ true → ν₁ a = 0) :
    IsProbDist (compDist (g := g) hinj_f μ ν₀ ν₁) := by
  classical
  refine ⟨fun x => mul_nonneg (hμ.1 _) (Finset.prod_nonneg fun i _ => by
    split_ifs <;> [exact hν₁.1 _; exact hν₀.1 _]), ?_⟩
  have hpart : ∑ x : CompDom inp_f g, compDist hinj_f μ ν₀ ν₁ x =
      ∑ z : Dom_f, ∑ x : CompDom inp_f g,
        if compProj hinj_f x = z then compDist hinj_f μ ν₀ ν₁ x else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => by simp
  rw [hpart]
  have hfiber : ∀ z : Dom_f,
      (∑ x : CompDom inp_f g, if compProj hinj_f x = z then compDist hinj_f μ ν₀ ν₁ x else 0) =
        μ z := fun z => by
    have hpull : (∑ x : CompDom inp_f g,
          if compProj hinj_f x = z then compDist hinj_f μ ν₀ ν₁ x else 0) =
        μ z * ∑ x : CompDom inp_f g,
          if compProj hinj_f x = z then
            ∏ i : Fin n, (if g (x.1 i) then ν₁ (x.1 i) else ν₀ (x.1 i))
          else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases h : compProj hinj_f x = z
      · simp [h, compDist]
      · simp [h]
    rw [hpull, sum_compDom_fiber_prod hinj_f z
      (fun _ a => if g a then ν₁ a else ν₀ a)]
    have hprod1 : (∏ i : Fin n, ∑ a : Dom_g,
        if g a = inp_f z i then (if g a then ν₁ a else ν₀ a) else 0) = 1 := by
      refine Finset.prod_eq_one fun i _ => ?_
      cases hb : inp_f z i
      · rw [← hν₀.2]
        refine Finset.sum_congr rfl fun a _ => ?_
        cases ha : g a
        · simp
        · simp [hsupp₀ a (by simp [ha])]
      · rw [← hν₁.2]
        refine Finset.sum_congr rfl fun a _ => ?_
        cases ha : g a
        · simp [hsupp₁ a (by simp [ha])]
        · simp
    rw [hprod1, mul_one]
  simp_rw [hfiber]
  exact hμ.2

/-- Definition 7.2 (`def:composition-G`): encoding `x ↦ ḡ(x)` as a matrix
`G ∈ ℂ^{Dom_f × CompDom}`. -/
@[expose] noncomputable def compG [DecidableEq Dom_f]
    {inp_f : Dom_f → Fin n → Bool} {g : Dom_g → Bool}
    (hinj_f : Function.Injective inp_f) :
    Matrix Dom_f (CompDom inp_f g) ℂ :=
  Matrix.of fun z x => if compProj hinj_f x = z then 1 else 0

/-- Lemma 7.3 (`lem:G-properties` i–iii): algebraic identities for `G`. -/
lemma compG_conjTranspose_mul_mul [Fintype Dom_f] [DecidableEq Dom_f]
    {inp_f : Dom_f → Fin n → Bool} {g : Dom_g → Bool}
    (hinj_f : Function.Injective inp_f)
    (X : Matrix Dom_f Dom_f ℂ) (x y : CompDom inp_f g) :
    ((compG hinj_f)ᴴ * X * compG hinj_f) x y = X (compProj hinj_f x) (compProj hinj_f y) := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, compG, Matrix.of_apply]
  rw [Finset.sum_eq_single (compProj hinj_f y)]
  · simp only [↓reduceIte, mul_one]
    rw [Finset.sum_eq_single (compProj hinj_f x)]
    · simp
    · intro z _ hz; simp [hz.symm]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · intro w _ hw; simp [hw.symm]
  · intro h; exact (h (Finset.mem_univ _)).elim

lemma compG_hadamard_lift [Fintype Dom_f] [DecidableEq Dom_f]
    {inp_f : Dom_f → Fin n → Bool} {g : Dom_g → Bool}
    (hinj_f : Function.Injective inp_f)
    (X₁ X₂ : Matrix Dom_f Dom_f ℂ) :
    (compG (g := g) hinj_f)ᴴ * (X₁ ⊙ X₂) * compG (g := g) hinj_f =
      ((compG (g := g) hinj_f)ᴴ * X₁ * compG (g := g) hinj_f) ⊙
        ((compG (g := g) hinj_f)ᴴ * X₂ * compG (g := g) hinj_f) := by
  ext x y
  simp only [Matrix.hadamard_apply, compG_conjTranspose_mul_mul]

lemma compG_hadamard_pull_through [Fintype Dom_f] [DecidableEq Dom_f] [Fintype Dom_g]
    {inp_f : Dom_f → Fin n → Bool} {g : Dom_g → Bool}
    (hinj_f : Function.Injective inp_f)
    (X : Matrix Dom_f Dom_f ℂ) (Y : Matrix (CompDom inp_f g) (CompDom inp_f g) ℂ) :
    compG hinj_f * (Y ⊙ ((compG hinj_f)ᴴ * X * compG hinj_f)) * (compG hinj_f)ᴴ =
      X ⊙ (compG hinj_f * Y * (compG hinj_f)ᴴ) := by
  ext z w
  simp only [Matrix.hadamard_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, compG,
    Matrix.of_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : compProj hinj_f x = z <;> by_cases hy : compProj hinj_f y = w <;>
    simp [hx, hy]
  ring

end ComposedSetup

/-! ### Lifting map `E^↑_Γ` and Kraus TP adjoint channel `E^↓_Γ` (`def:composition-lifting-map`) -/

section LiftingChannel

variable {Dom_f Dom_g ι_g Ω : Type*} {n : ℕ}
variable [Fintype Dom_f] [DecidableEq Dom_f] [Fintype Dom_g] [DecidableEq Dom_g]

/-- Restricted tensor power `(I + Γ)^{⊗ n}` on `CompDom inp_f g`. -/
@[expose] def compTensorGamma (inp_f : Dom_f → Fin n → Bool) (g : Dom_g → Bool)
    (Γ : Matrix Dom_g Dom_g ℂ) :
    Matrix (CompDom inp_f g) (CompDom inp_f g) ℂ :=
  (matTensorPow n ((1 : Matrix Dom_g Dom_g ℂ) + Γ)).submatrix Subtype.val Subtype.val

/-- Definition 7.4 (`def:composition-lifting-map`): the lifting map
`E^↑_Γ(X) := Gᴴ X G ⊙ (I + Γ)^{⊗ n}`. -/
@[expose] noncomputable def compLift {inp_f : Dom_f → Fin n → Bool} {g : Dom_g → Bool}
    (hinj_f : Function.Injective inp_f) (Γ : Matrix Dom_g Dom_g ℂ)
    (X : Matrix Dom_f Dom_f ℂ) :
    Matrix (CompDom inp_f g) (CompDom inp_f g) ℂ :=
  ((compG hinj_f)ᴴ * X * compG hinj_f) ⊙ compTensorGamma inp_f g Γ

omit [Fintype Dom_g] in
lemma compLift_def {inp_f : Dom_f → Fin n → Bool} {g : Dom_g → Bool}
    (hinj_f : Function.Injective inp_f) (Γ : Matrix Dom_g Dom_g ℂ)
    (X : Matrix Dom_f Dom_f ℂ) :
    compLift hinj_f Γ X =
      ((compG hinj_f)ᴴ * X * compG hinj_f) ⊙ compTensorGamma inp_f g Γ := rfl

/-- Lemma 7.5 (`lem:composition-channel-properties` ii): the adjoint channel
`E^↓_Γ(Y) := G (Y ⊙ (I + Γ)^{⊗ n}) Gᴴ`. -/
@[expose] noncomputable def compAdj {inp_f : Dom_f → Fin n → Bool} {g : Dom_g → Bool}
    (hinj_f : Function.Injective inp_f) (Γ : Matrix Dom_g Dom_g ℂ)
    (Y : Matrix (CompDom inp_f g) (CompDom inp_f g) ℂ) :
    Matrix Dom_f Dom_f ℂ :=
  compG hinj_f * (Y ⊙ compTensorGamma inp_f g Γ) * (compG hinj_f)ᴴ

lemma compAdj_def {inp_f : Dom_f → Fin n → Bool} {g : Dom_g → Bool}
    (hinj_f : Function.Injective inp_f) (Γ : Matrix Dom_g Dom_g ℂ)
    (Y : Matrix (CompDom inp_f g) (CompDom inp_f g) ℂ) :
    compAdj hinj_f Γ Y =
      compG hinj_f * (Y ⊙ compTensorGamma inp_f g Γ) * (compG hinj_f)ᴴ := rfl

omit [Fintype Dom_f] [DecidableEq Dom_f] in
lemma one_add_posSemidef_of_opNorm_le_one {Γ : Matrix Dom_g Dom_g ℂ}
    (hΓ_herm : Γ.IsHermitian) (hΓ_op : opNorm Γ ≤ 1) :
    ((1 : Matrix Dom_g Dom_g ℂ) + Γ).PosSemidef := by
  have hloew := (opNorm_le_iff_loewner hΓ_herm zero_le_one).mp hΓ_op
  simpa [sub_neg_eq_add, add_comm] using Matrix.le_iff.mp hloew.1

omit [Fintype Dom_f] [DecidableEq Dom_f] in
lemma compTensorGamma_posSemidef (inp_f : Dom_f → Fin n → Bool) (g : Dom_g → Bool)
    {Γ : Matrix Dom_g Dom_g ℂ} (hΓ_herm : Γ.IsHermitian) (hΓ_op : opNorm Γ ≤ 1) :
    (compTensorGamma inp_f g Γ).PosSemidef := by
  have h1 : (matTensorPow n ((1 : Matrix Dom_g Dom_g ℂ) + Γ)).PosSemidef :=
    matTensor_posSemidef (fun _ => one_add_posSemidef_of_opNorm_le_one hΓ_herm hΓ_op)
  exact h1.submatrix Subtype.val

omit [Fintype Dom_g] in
lemma compG_conjTranspose_mul_self_hadamard_compTensorGamma
    {inp_f : Dom_f → Fin n → Bool} {g : Dom_g → Bool}
    (hinj_f : Function.Injective inp_f)
    {Γ : Matrix Dom_g Dom_g ℂ} (hΓ_dis : Γ ⊙ funcDisagreeMat g = Γ) :
    ((compG hinj_f)ᴴ * compG hinj_f) ⊙ compTensorGamma inp_f g Γ = 1 := by
  have hΓ_eq0 : ∀ a b : Dom_g, g a = g b → Γ a b = 0 := fun a b hab => by
    have h0 := congr_fun (congr_fun hΓ_dis a) b
    simp only [Matrix.hadamard_apply, funcDisagreeMat_apply] at h0
    rw [hab] at h0; simp at h0; exact h0.symm
  ext x y
  have hGG : ((compG hinj_f)ᴴ * compG hinj_f) x y =
      if compProj hinj_f x = compProj hinj_f y then 1 else 0 := by
    have := compG_conjTranspose_mul_mul hinj_f (1 : Matrix Dom_f Dom_f ℂ) x y
    simpa [Matrix.mul_one, Matrix.one_apply] using this
  simp only [Matrix.hadamard_apply, hGG, compTensorGamma, Matrix.submatrix_apply,
    matTensorPow_apply,
    Matrix.one_apply]
  by_cases hxy : x = y
  · subst hxy
    simp only [↓reduceIte, one_mul]
    refine Finset.prod_eq_one fun i _ => ?_
    simp [Matrix.add_apply, hΓ_eq0 (x.1 i) (x.1 i) rfl]
  · simp only [hxy, ↓reduceIte]
    by_cases hp : compProj hinj_f x = compProj hinj_f y
    · simp only [hp, ↓reduceIte, one_mul]
      have hne_coord : ∃ i : Fin n, x.1 i ≠ y.1 i := by
        by_contra hall; push Not at hall
        exact hxy (Subtype.ext (funext hall))
      obtain ⟨i, hi⟩ := hne_coord
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      have hgeq : g (x.1 i) = g (y.1 i) := by
        rw [compProj_spec hinj_f x i, compProj_spec hinj_f y i, hp]
      simp [Matrix.add_apply, hi, hΓ_eq0 (x.1 i) (y.1 i) hgeq]
    · simp [hp]

omit [Fintype Dom_g] in
/-- Lemma 7.5(i) (`lem:composition-channel-properties` i): `E^↑_Γ(X ⊙ I) = E^↑_Γ(X) ⊙ I`,
`E^↑_Γ(|z⟩⟨z|) = I_{ḡ⁻¹(z)}`, and `E^↑_Γ(I) = I`. -/
lemma compLift_hadamard_one {inp_f : Dom_f → Fin n → Bool} {g : Dom_g → Bool}
    (hinj_f : Function.Injective inp_f)
    {Γ : Matrix Dom_g Dom_g ℂ} (hΓ_dis : Γ ⊙ funcDisagreeMat g = Γ)
    (X : Matrix Dom_f Dom_f ℂ) :
    compLift hinj_f Γ (X ⊙ (1 : Matrix Dom_f Dom_f ℂ)) =
      compLift hinj_f Γ X ⊙ (1 : Matrix (CompDom inp_f g) (CompDom inp_f g) ℂ) := by
  have h1 : compLift hinj_f Γ (X ⊙ (1 : Matrix Dom_f Dom_f ℂ)) =
      ((compG hinj_f)ᴴ * X * compG hinj_f) ⊙
        (((compG hinj_f)ᴴ * compG hinj_f) ⊙ compTensorGamma inp_f g Γ) := by
    unfold compLift
    rw [compG_hadamard_lift hinj_f X 1, Matrix.mul_one]
    ext x y; simp only [Matrix.hadamard_apply]; ring
  rw [h1, compG_conjTranspose_mul_self_hadamard_compTensorGamma hinj_f hΓ_dis]
  ext x y
  simp only [compLift, Matrix.hadamard_apply, compTensorGamma, Matrix.submatrix_apply,
    matTensorPow_apply, Matrix.one_apply]
  by_cases hxy : x = y
  · subst hxy
    simp only [↓reduceIte, mul_one]
    have hprod1 : (∏ i : Fin n, ((1 : Matrix Dom_g Dom_g ℂ) + Γ) (x.1 i) (x.1 i)) = 1 := by
      refine Finset.prod_eq_one fun i _ => ?_
      have h0 := congr_fun (congr_fun hΓ_dis (x.1 i)) (x.1 i)
      simp only [Matrix.hadamard_apply, funcDisagreeMat_apply] at h0
      simp at h0
      simp [Matrix.add_apply, h0.symm]
    rw [hprod1, mul_one]
  · simp [hxy]

omit [Fintype Dom_g] in
lemma compLift_one {inp_f : Dom_f → Fin n → Bool} {g : Dom_g → Bool}
    (hinj_f : Function.Injective inp_f)
    {Γ : Matrix Dom_g Dom_g ℂ} (hΓ_dis : Γ ⊙ funcDisagreeMat g = Γ) :
    compLift (g := g) hinj_f Γ (1 : Matrix Dom_f Dom_f ℂ) = 1 := by
  unfold compLift
  rw [Matrix.mul_one]
  exact compG_conjTranspose_mul_self_hadamard_compTensorGamma hinj_f hΓ_dis

omit [Fintype Dom_g] in
lemma compLift_diagSingle {inp_f : Dom_f → Fin n → Bool} {g : Dom_g → Bool}
    (hinj_f : Function.Injective inp_f)
    {Γ : Matrix Dom_g Dom_g ℂ} (hΓ_dis : Γ ⊙ funcDisagreeMat g = Γ)
    (z : Dom_f) :
    compLift (g := g) hinj_f Γ (Matrix.of fun a b => if a = z ∧ b = z then 1 else 0) =
      Matrix.of fun x y => if x = y ∧ compProj hinj_f x = z then 1 else 0 := by
  let Pz : Matrix Dom_f Dom_f ℂ := Matrix.of fun a b => if a = z ∧ b = z then 1 else 0
  have hPz_diag : Pz ⊙ (1 : Matrix Dom_f Dom_f ℂ) = Pz := by
    ext a b; simp only [Matrix.hadamard_apply, Pz, Matrix.of_apply, Matrix.one_apply]
    by_cases h : a = z ∧ b = z
    · simp [h.1, h.2]
    · simp [h]
  have h1 := compLift_hadamard_one hinj_f hΓ_dis Pz
  rw [hPz_diag] at h1
  rw [h1]
  ext x y
  simp only [compLift, Matrix.hadamard_apply, compG_conjTranspose_mul_mul, Pz, Matrix.of_apply,
    compTensorGamma, Matrix.submatrix_apply, matTensorPow_apply, Matrix.one_apply]
  by_cases hxy : x = y
  · subst hxy
    have hprod1 : (∏ i : Fin n, ((1 : Matrix Dom_g Dom_g ℂ) + Γ) (x.1 i) (x.1 i)) = 1 := by
      refine Finset.prod_eq_one fun i _ => ?_
      have h0 := congr_fun (congr_fun hΓ_dis (x.1 i)) (x.1 i)
      simp only [Matrix.hadamard_apply, funcDisagreeMat_apply] at h0
      simp at h0
      simp [Matrix.add_apply, h0.symm]
    rw [hprod1]
    by_cases hz : compProj hinj_f x = z <;> simp [hz]
  · simp [hxy]

/-- Explicit Kraus TP realization of `E^↓_Γ` (and its adjoint `E^↑_Γ`), giving complete positivity,
trace preservation, trace-norm contraction, and fidelity data processing in one stroke. -/
lemma compAdj_kraus {inp_f : Dom_f → Fin n → Bool} {g : Dom_g → Bool}
    (hinj_f : Function.Injective inp_f)
    {Γ : Matrix Dom_g Dom_g ℂ} (hΓ_herm : Γ.IsHermitian)
    (hΓ_real : ∀ a b : Dom_g, (Γ a b).im = 0)
    (hΓ_op : opNorm Γ ≤ 1) (hΓ_dis : Γ ⊙ funcDisagreeMat g = Γ) :
    ∃ K : CompDom inp_f g → Matrix Dom_f (CompDom inp_f g) ℂ,
      IsKrausTP K ∧
      (∀ Y, krausMap K Y = compAdj hinj_f Γ Y) ∧
      (∀ X, krausAdjoint K X = compLift hinj_f Γ X) := by
  let M := compTensorGamma inp_f g Γ
  have hM_psd : M.PosSemidef := compTensorGamma_posSemidef inp_f g hΓ_herm hΓ_op
  let S := CFC.sqrt M
  have hS_herm : S.IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg M)).isHermitian
  have hS_sq : S * Sᴴ = M := by rw [hS_herm.eq]; exact CFC.sqrt_mul_sqrt_self M hM_psd.nonneg
  have hM_real : ∀ x y, star (M x y) = M x y := fun x y => by
    simp only [M, compTensorGamma, Matrix.submatrix_apply, matTensorPow_apply,
      star_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [Matrix.add_apply, Matrix.one_apply, star_add]
    have hst : star (Γ (x.1 i) (y.1 i)) = Γ (x.1 i) (y.1 i) :=
      Complex.ext rfl (by simp [hΓ_real (x.1 i) (y.1 i)])
    rw [hst]
    by_cases h : x.1 i = y.1 i <;> simp [h]
  let K : CompDom inp_f g → Matrix Dom_f (CompDom inp_f g) ℂ := fun w =>
    compG hinj_f * Matrix.diagonal (fun x => S x w)
  have hmap : ∀ Y, krausMap K Y = compAdj hinj_f Γ Y := fun Y => by
    rw [krausMap_def]; unfold compAdj
    have hinner : ∑ w : CompDom inp_f g,
        Matrix.diagonal (fun x => S x w) * Y * (Matrix.diagonal (fun x => S x w))ᴴ = Y ⊙ M := by
      ext x y
      simp only [Matrix.sum_apply, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul,
        Matrix.mul_diagonal, Pi.star_apply, Matrix.hadamard_apply]
      have hfactor : (∑ w : CompDom inp_f g, S x w * Y x y * star (S y w)) =
          Y x y * (S * Sᴴ) x y := by
        rw [Matrix.mul_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun w _ => ?_
        simp only [Matrix.conjTranspose_apply]; ring
      rw [hfactor, hS_sq]
    have hpull : ∑ w : CompDom inp_f g, K w * Y * (K w)ᴴ =
        compG hinj_f * (∑ w : CompDom inp_f g,
          Matrix.diagonal (fun x => S x w) * Y * (Matrix.diagonal (fun x => S x w))ᴴ) *
          (compG hinj_f)ᴴ := by
      rw [Matrix.mul_sum, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun w _ => ?_
      simp only [K, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [hpull, hinner]
  have hadj : ∀ X, krausAdjoint K X = compLift hinj_f Γ X := fun X => by
    rw [krausAdjoint_def]; unfold compLift
    ext x y
    have hterm : ∀ w : CompDom inp_f g,
        ((K w)ᴴ * X * K w) x y =
          ((compG hinj_f)ᴴ * X * compG hinj_f) x y * (star (S x w) * S y w) := fun w => by
      have hassoc : (K w)ᴴ * X * K w =
          (Matrix.diagonal (fun a => S a w))ᴴ * ((compG hinj_f)ᴴ * X * compG hinj_f) *
            Matrix.diagonal (fun a => S a w) := by
        simp only [K, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      rw [hassoc]
      simp only [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul, Matrix.mul_diagonal,
        Pi.star_apply]
      ring
    simp only [Matrix.sum_apply, Matrix.hadamard_apply, hterm, ← Finset.mul_sum]
    have hsum : (∑ w : CompDom inp_f g, star (S x w) * S y w) = star ((S * Sᴴ) x y) := by
      rw [Matrix.mul_apply, star_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      simp only [Matrix.conjTranspose_apply, star_mul', star_star]
    rw [hsum, hS_sq, hM_real x y]
  have htp : IsKrausTP K := by
    rw [IsKrausTP_def]
    have h1 := hadj 1
    simpa [krausAdjoint_def, Matrix.mul_one, compLift_one (g := g) hinj_f hΓ_dis] using h1
  exact ⟨K, htp, hmap, hadj⟩

/-- Lemma 7.5(ii): adjointness `⟨E^↑_Γ(X), Y⟩ = ⟨X, E^↓_Γ(Y)⟩`, trace preservation,
trace-norm contraction, and fidelity data processing. -/
lemma hsInner_compLift_eq_compAdj {inp_f : Dom_f → Fin n → Bool} {g : Dom_g → Bool}
    (hinj_f : Function.Injective inp_f)
    {Γ : Matrix Dom_g Dom_g ℂ} (hΓ_herm : Γ.IsHermitian)
    (hΓ_real : ∀ a b : Dom_g, (Γ a b).im = 0)
    (hΓ_op : opNorm Γ ≤ 1) (hΓ_dis : Γ ⊙ funcDisagreeMat g = Γ)
    (X : Matrix Dom_f Dom_f ℂ) (Y : Matrix (CompDom inp_f g) (CompDom inp_f g) ℂ) :
    hsInner (compLift hinj_f Γ X) Y = hsInner X (compAdj hinj_f Γ Y) := by
  obtain ⟨K, _, hmap, hadj⟩ := compAdj_kraus hinj_f hΓ_herm hΓ_real hΓ_op hΓ_dis
  rw [← hadj X, ← hmap Y]
  exact (hsInner_krausMap K X Y).symm

lemma compAdj_traceNorm_le {inp_f : Dom_f → Fin n → Bool} {g : Dom_g → Bool}
    (hinj_f : Function.Injective inp_f)
    {Γ : Matrix Dom_g Dom_g ℂ} (hΓ_herm : Γ.IsHermitian)
    (hΓ_real : ∀ a b : Dom_g, (Γ a b).im = 0)
    (hΓ_op : opNorm Γ ≤ 1) (hΓ_dis : Γ ⊙ funcDisagreeMat g = Γ)
    (Y : Matrix (CompDom inp_f g) (CompDom inp_f g) ℂ) :
    (compAdj hinj_f Γ Y).traceNorm ≤ Y.traceNorm := by
  obtain ⟨K, htp, hmap, _⟩ := compAdj_kraus hinj_f hΓ_herm hΓ_real hΓ_op hΓ_dis
  rw [← hmap Y]
  exact krausMap_traceNorm_le htp Y

lemma rootFidelity_compAdj_ge {inp_f : Dom_f → Fin n → Bool} {g : Dom_g → Bool}
    (hinj_f : Function.Injective inp_f)
    {Γ : Matrix Dom_g Dom_g ℂ} (hΓ_herm : Γ.IsHermitian)
    (hΓ_real : ∀ a b : Dom_g, (Γ a b).im = 0)
    (hΓ_op : opNorm Γ ≤ 1) (hΓ_dis : Γ ⊙ funcDisagreeMat g = Γ)
    {Y₁ Y₂ : Matrix (CompDom inp_f g) (CompDom inp_f g) ℂ}
    (hY₁ : Y₁.PosSemidef) (hY₂ : Y₂.PosSemidef) :
    rootFidelity Y₁ Y₂ ≤ rootFidelity (compAdj hinj_f Γ Y₁) (compAdj hinj_f Γ Y₂) := by
  obtain ⟨K, htp, hmap, _⟩ := compAdj_kraus hinj_f hΓ_herm hΓ_real hΓ_op hΓ_dis
  rw [← hmap Y₁, ← hmap Y₂]
  exact rootFidelity_krausMap_ge htp hY₁ hY₂

/-- Lemma 7.5(iii) (`lem:composition-channel-properties` iii):
`E^↓_Γ(Y ⊙ (Gᴴ X G)) = E^↓_Γ(Y) ⊙ X`. -/
lemma compAdj_hadamard_pull {inp_f : Dom_f → Fin n → Bool} {g : Dom_g → Bool}
    (hinj_f : Function.Injective inp_f) (Γ : Matrix Dom_g Dom_g ℂ)
    (X : Matrix Dom_f Dom_f ℂ) (Y : Matrix (CompDom inp_f g) (CompDom inp_f g) ℂ) :
    compAdj hinj_f Γ (Y ⊙ ((compG hinj_f)ᴴ * X * compG hinj_f)) =
      compAdj hinj_f Γ Y ⊙ X := by
  unfold compAdj
  have hassoc : Y ⊙ ((compG hinj_f)ᴴ * X * compG hinj_f) ⊙ compTensorGamma inp_f g Γ =
      (Y ⊙ compTensorGamma inp_f g Γ) ⊙ ((compG hinj_f)ᴴ * X * compG hinj_f) := by
    ext x y; simp only [Matrix.hadamard_apply]; ring
  rw [hassoc, compG_hadamard_pull_through hinj_f X (Y ⊙ compTensorGamma inp_f g Γ)]
  ext z w; simp only [Matrix.hadamard_apply]; ring

/-- Lemma 7.5(iv) (`lem:composition-channel-properties` iv):
`E^↓_Γ(Y ⊙ |η⟩⟨η|) = 2^n E^↓_Γ(Y ⊙ |ν⟩⟨ν|^{⊗ n}) ⊙ |μ⟩⟨μ|`. -/
lemma compAdj_weighted_input {inp_f : Dom_f → Fin n → Bool} {g : Dom_g → Bool}
    (hinj_f : Function.Injective inp_f) (Γ : Matrix Dom_g Dom_g ℂ)
    {μ : Dom_f → ℝ} (hμ : IsProbDist μ)
    {ν₀ ν₁ : Dom_g → ℝ} (hν₀ : IsProbDist ν₀) (hν₁ : IsProbDist ν₁)
    (hsupp₀ : ∀ a, g a ≠ false → ν₀ a = 0) (hsupp₁ : ∀ a, g a ≠ true → ν₁ a = 0)
    (Y : Matrix (CompDom inp_f g) (CompDom inp_f g) ℂ) :
    let ν := balancedDist ν₀ ν₁
    let η := compDist hinj_f μ ν₀ ν₁
    let distνPow : Matrix (CompDom inp_f g) (CompDom inp_f g) ℂ :=
      (matTensorPow n (distProj ν)).submatrix Subtype.val Subtype.val
    compAdj hinj_f Γ (Y ⊙ distProj η) =
      (((2 : ℝ) ^ n : ℝ) : ℂ) • (compAdj hinj_f Γ (Y ⊙ distνPow) ⊙ distProj μ) := by
  intro ν η distνPow
  have hν_eq : ∀ a : Dom_g, (if g a then ν₁ a else ν₀ a) = 2 * ν a := fun a => by
    cases ha : g a
    · simp [ν, balancedDist_apply, hsupp₁ a (by simp [ha])]; ring
    · simp [ν, balancedDist_apply, hsupp₀ a (by simp [ha])]; ring
  have hη_fac : distProj η =
      (((2 : ℝ) ^ n : ℝ) : ℂ) •
        (((compG hinj_f)ᴴ * distProj μ * compG hinj_f) ⊙ distνPow) := by
    ext x y
    simp only [distProj_apply, Matrix.smul_apply, Matrix.hadamard_apply,
      compG_conjTranspose_mul_mul, distνPow, Matrix.submatrix_apply, matTensorPow_apply,
      smul_eq_mul]
    have hsqrt_x : Real.sqrt (η x) =
        Real.sqrt (μ (compProj hinj_f x)) *
          ∏ i : Fin n, Real.sqrt (2 * ν (x.1 i)) := by
      simp only [η, compDist, hν_eq]
      rw [Real.sqrt_mul (hμ.1 _),
        Real.sqrt_prod _ fun i _ => mul_nonneg (by norm_num)
          ((balancedDist_isProbDist hν₀ hν₁).1 _)]
    have hsqrt_y : Real.sqrt (η y) =
        Real.sqrt (μ (compProj hinj_f y)) *
          ∏ i : Fin n, Real.sqrt (2 * ν (y.1 i)) := by
      simp only [η, compDist, hν_eq]
      rw [Real.sqrt_mul (hμ.1 _),
        Real.sqrt_prod _ fun i _ => mul_nonneg (by norm_num)
          ((balancedDist_isProbDist hν₀ hν₁).1 _)]
    rw [hsqrt_x, hsqrt_y]
    have hprod_mul : (∏ i : Fin n, (Real.sqrt (2 * ν (x.1 i)) : ℂ)) *
        (∏ i : Fin n, (Real.sqrt (2 * ν (y.1 i)) : ℂ)) =
        (((2 : ℝ) ^ n : ℝ) : ℂ) *
          ∏ i : Fin n, ((Real.sqrt (ν (x.1 i)) : ℂ) * (Real.sqrt (ν (y.1 i)) : ℂ)) := by
      rw [← Finset.prod_mul_distrib]
      have hterm : ∀ i : Fin n,
          (Real.sqrt (2 * ν (x.1 i)) : ℂ) * (Real.sqrt (2 * ν (y.1 i)) : ℂ) =
            (2 : ℂ) * ((Real.sqrt (ν (x.1 i)) : ℂ) * (Real.sqrt (ν (y.1 i)) : ℂ)) := fun i => by
        rw [Real.sqrt_mul (by norm_num), Real.sqrt_mul (by norm_num)]
        push_cast
        have h2 : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
          rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
        calc (Real.sqrt 2 : ℂ) * (Real.sqrt (ν (x.1 i)) : ℂ) *
              ((Real.sqrt 2 : ℂ) * (Real.sqrt (ν (y.1 i)) : ℂ))
            = ((Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ)) *
                ((Real.sqrt (ν (x.1 i)) : ℂ) * (Real.sqrt (ν (y.1 i)) : ℂ)) := by ring
          _ = 2 * ((Real.sqrt (ν (x.1 i)) : ℂ) * (Real.sqrt (ν (y.1 i)) : ℂ)) := by rw [h2]
      simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]
      push_cast; rfl
    push_cast
    calc ((Real.sqrt (μ (compProj hinj_f x)) : ℂ) * ∏ i : Fin n, (Real.sqrt (2 * ν (x.1 i)) : ℂ)) *
          ((Real.sqrt (μ (compProj hinj_f y)) : ℂ) * ∏ i : Fin n, (Real.sqrt (2 * ν (y.1 i)) : ℂ))
        = (Real.sqrt (μ (compProj hinj_f x)) : ℂ) * (Real.sqrt (μ (compProj hinj_f y)) : ℂ) *
            ((∏ i : Fin n, (Real.sqrt (2 * ν (x.1 i)) : ℂ)) *
             (∏ i : Fin n, (Real.sqrt (2 * ν (y.1 i)) : ℂ))) := by ring
      _ = (Real.sqrt (μ (compProj hinj_f x)) : ℂ) * (Real.sqrt (μ (compProj hinj_f y)) : ℂ) *
            ((((2 : ℝ) ^ n : ℝ) : ℂ) *
              ∏ i : Fin n, ((Real.sqrt (ν (x.1 i)) : ℂ) * (Real.sqrt (ν (y.1 i)) : ℂ))) := by
          rw [hprod_mul]
      _ = (2 : ℂ) ^ n *
            ((Real.sqrt (μ (compProj hinj_f x)) : ℂ) * (Real.sqrt (μ (compProj hinj_f y)) : ℂ) *
              ∏ i : Fin n, ((Real.sqrt (ν (x.1 i)) : ℂ) * (Real.sqrt (ν (y.1 i)) : ℂ))) := by
          push_cast; ring
  have hY_fac : Y ⊙ distProj η =
      (((2 : ℝ) ^ n : ℝ) : ℂ) •
        ((Y ⊙ distνPow) ⊙ ((compG hinj_f)ᴴ * distProj μ * compG hinj_f)) := by
    rw [hη_fac]
    ext x y; simp only [Matrix.hadamard_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hlin : ∀ (c : ℂ) (Z : Matrix (CompDom inp_f g) (CompDom inp_f g) ℂ),
      compAdj hinj_f Γ (c • Z) = c • compAdj hinj_f Γ Z := fun c Z => by
    unfold compAdj
    have hsm : (c • Z) ⊙ compTensorGamma inp_f g Γ = c • (Z ⊙ compTensorGamma inp_f g Γ) := by
      ext x y; simp only [Matrix.hadamard_apply, Matrix.smul_apply, smul_eq_mul]; ring
    rw [hsm, Matrix.mul_smul, Matrix.smul_mul]
  rw [hY_fac, hlin, compAdj_hadamard_pull]

end LiftingChannel

/-! ### Preservation of initial state, valid Gram matrices,
  and relaxed targets (`lem:comp-adjoint-applications`) -/

section Preservation

variable {Dom_f Dom_g ι_g Ω : Type*} {n : ℕ}
variable [Fintype Dom_f] [DecidableEq Dom_f] [Fintype Dom_g] [DecidableEq Dom_g]

/-- Key identity (Eq. `eq:composition-balanced-input`):
`2^n E^↓_Γ(|ν⟩⟨ν|^{⊗ n}) = J_{Dom_f}`. -/
lemma compAdj_balanced_eq_allOnes {inp_f : Dom_f → Fin n → Bool} {g : Dom_g → Bool}
    (hinj_f : Function.Injective inp_f)
    {ν₀ ν₁ : Dom_g → ℝ} (hν₀ : IsProbDist ν₀) (hν₁ : IsProbDist ν₁)
    (hsupp₀ : ∀ a, g a ≠ false → ν₀ a = 0) (hsupp₁ : ∀ a, g a ≠ true → ν₁ a = 0)
    {Γ : Matrix Dom_g Dom_g ℂ} (hΓ_herm : Γ.IsHermitian)
    (hΓ_dis : Γ ⊙ funcDisagreeMat g = Γ) (hΓ_bilin : bilinNu Γ ν₀ ν₁ = 1) :
    let ν := balancedDist ν₀ ν₁
    let distνPow : Matrix (CompDom inp_f g) (CompDom inp_f g) ℂ :=
      (matTensorPow n (distProj ν)).submatrix Subtype.val Subtype.val
    (((2 : ℝ) ^ n : ℝ) : ℂ) • compAdj hinj_f Γ distνPow = allOnes Dom_f := by
  classical
  intro ν distνPow
  have hΓ_eq0 : ∀ a b : Dom_g, g a = g b → Γ a b = 0 := fun a b hab => by
    have h0 := congr_fun (congr_fun hΓ_dis a) b
    simp only [Matrix.hadamard_apply, funcDisagreeMat_apply] at h0
    rw [hab] at h0; simp at h0; exact h0.symm
  have hbilin_rev : bilinNu Γ ν₁ ν₀ = 1 := by
    have h : bilinNu Γ ν₁ ν₀ = star (bilinNu Γ ν₀ ν₁) := by
      rw [bilinNu_def, bilinNu_def, star_sum, Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [star_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      have hΓh : Γ y x = star (Γ x y) := by
        have := congr_fun (congr_fun hΓ_herm.eq y) x
        simpa [Matrix.conjTranspose_apply] using this.symm
      simp only [star_mul', Complex.star_def, Complex.conj_ofReal]
      rw [← Complex.star_def, hΓh]; ring
    rw [h, hΓ_bilin, star_one]
  -- Single-coordinate block sum equals 1 for all pairs of bits (b₁, b₂)
  have hblock : ∀ b₁ b₂ : Bool,
      2 * (∑ a : Dom_g, ∑ b : Dom_g,
        if g a = b₁ ∧ g b = b₂ then
          distProj ν a b * ((1 : Matrix Dom_g Dom_g ℂ) + Γ) a b
        else 0) = 1 := fun b₁ b₂ => by
    cases b₁ <;> cases b₂
    · have h1 : (∑ a : Dom_g, ∑ b : Dom_g,
            if g a = false ∧ g b = false then
              distProj ν a b * ((1 : Matrix Dom_g Dom_g ℂ) + Γ) a b
            else 0) = ((∑ a : Dom_g, ν₀ a / 2 : ℝ) : ℂ) := by
        rw [Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        by_cases ha : g a = false
        · rw [Finset.sum_eq_single a]
          · simp only [ha, and_self, ↓reduceIte, Matrix.add_apply, Matrix.one_apply_eq,
              hΓ_eq0 a a rfl, add_zero, mul_one, distProj_apply]
            have hνa : balancedDist ν₀ ν₁ a = ν₀ a / 2 := by
              simp [balancedDist_apply, hsupp₁ a (by simp [ha])]
            rw [← Complex.ofReal_mul, Real.mul_self_sqrt ((balancedDist_isProbDist hν₀ hν₁).1 a),
              hνa]
          · intro b _ hba
            by_cases hb : g b = false
            · simp [ha, hb, Matrix.add_apply, Ne.symm hba,
                hΓ_eq0 a b (ha.trans hb.symm)]
            · simp [ha, hb]
          · intro h; exact (h (Finset.mem_univ _)).elim
        · have h0 : ν₀ a = 0 := hsupp₀ a ha
          simp [ha, h0]
      rw [h1, ← Finset.sum_div, hν₀.2]; push_cast; norm_num
    · have h1 : (∑ a : Dom_g, ∑ b : Dom_g,
            if g a = false ∧ g b = true then
              distProj ν a b * ((1 : Matrix Dom_g Dom_g ℂ) + Γ) a b
            else 0) = bilinNu Γ ν₀ ν₁ / 2 := by
        simp only [bilinNu_def, Finset.sum_div]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        by_cases h : g a = false ∧ g b = true
        · have hab : a ≠ b := fun heq => by rw [heq, h.2] at h; exact Bool.noConfusion h.1
          have hνa : ν a = ν₀ a / 2 := by simp [ν, balancedDist_apply, hsupp₁ a (by simp [h.1])]
          have hνb : ν b = ν₁ b / 2 := by simp [ν, balancedDist_apply, hsupp₀ b (by simp [h.2])]
          simp only [h, and_self, ↓reduceIte, Matrix.add_apply, Matrix.one_apply, hab, zero_add,
            distProj_apply, hνa, hνb, Real.sqrt_div (hν₀.1 a), Real.sqrt_div (hν₁.1 b)]
          have h2 : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
            rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
          push_cast
          have hsq2 : (Real.sqrt 2 : ℂ) ≠ 0 :=
            Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr (by norm_num)))
          field_simp
          calc (Real.sqrt (ν₀ a) : ℂ) * (Real.sqrt (ν₁ b) : ℂ) * Γ a b * 2
              = (Real.sqrt (ν₀ a) : ℂ) * Γ a b * (Real.sqrt (ν₁ b) : ℂ) *
                  ((Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ)) := by rw [h2]; ring
            _ = (Real.sqrt (ν₀ a) : ℂ) * (Real.sqrt 2 : ℂ) ^ 2 *
                  (Real.sqrt (ν₁ b) : ℂ) * Γ a b := by ring
        · simp only [h, ↓reduceIte]
          by_cases ha : g a = false
          · have hb : g b ≠ true := fun hb => h ⟨ha, hb⟩
            simp [hsupp₁ b hb]
          · simp [hsupp₀ a ha]
      rw [h1, hΓ_bilin]; norm_num
    · have h1 : (∑ a : Dom_g, ∑ b : Dom_g,
            if g a = true ∧ g b = false then
              distProj ν a b * ((1 : Matrix Dom_g Dom_g ℂ) + Γ) a b
            else 0) = bilinNu Γ ν₁ ν₀ / 2 := by
        simp only [bilinNu_def, Finset.sum_div]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        by_cases h : g a = true ∧ g b = false
        · have hab : a ≠ b := fun heq => by rw [heq, h.2] at h; exact Bool.noConfusion h.1
          have hνa : ν a = ν₁ a / 2 := by simp [ν, balancedDist_apply, hsupp₀ a (by simp [h.1])]
          have hνb : ν b = ν₀ b / 2 := by simp [ν, balancedDist_apply, hsupp₁ b (by simp [h.2])]
          simp only [h, and_self, ↓reduceIte, Matrix.add_apply, Matrix.one_apply, hab, zero_add,
            distProj_apply, hνa, hνb, Real.sqrt_div (hν₁.1 a), Real.sqrt_div (hν₀.1 b)]
          have h2 : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
            rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
          push_cast
          have hsq2 : (Real.sqrt 2 : ℂ) ≠ 0 :=
            Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr (by norm_num)))
          field_simp
          calc (Real.sqrt (ν₁ a) : ℂ) * (Real.sqrt (ν₀ b) : ℂ) * Γ a b * 2
              = (Real.sqrt (ν₁ a) : ℂ) * Γ a b * (Real.sqrt (ν₀ b) : ℂ) *
                  ((Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ)) := by rw [h2]; ring
            _ = (Real.sqrt (ν₁ a) : ℂ) * (Real.sqrt 2 : ℂ) ^ 2 *
                  (Real.sqrt (ν₀ b) : ℂ) * Γ a b := by ring
        · simp only [h, ↓reduceIte]
          by_cases ha : g a = true
          · have hb : g b ≠ false := fun hb => h ⟨ha, hb⟩
            simp [hsupp₀ b hb]
          · simp [hsupp₁ a ha]
      rw [h1, hbilin_rev]; norm_num
    · have h1 : (∑ a : Dom_g, ∑ b : Dom_g,
            if g a = true ∧ g b = true then
              distProj ν a b * ((1 : Matrix Dom_g Dom_g ℂ) + Γ) a b
            else 0) = ((∑ a : Dom_g, ν₁ a / 2 : ℝ) : ℂ) := by
        rw [Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        by_cases ha : g a = true
        · rw [Finset.sum_eq_single a]
          · simp only [ha, and_self, ↓reduceIte, Matrix.add_apply, Matrix.one_apply_eq,
              hΓ_eq0 a a rfl, add_zero, mul_one, distProj_apply]
            have hνa : balancedDist ν₀ ν₁ a = ν₁ a / 2 := by
              simp [balancedDist_apply, hsupp₀ a (by simp [ha])]
            rw [← Complex.ofReal_mul, Real.mul_self_sqrt ((balancedDist_isProbDist hν₀ hν₁).1 a),
              hνa]
          · intro b _ hba
            by_cases hb : g b = true
            · simp [ha, hb, Matrix.add_apply, Ne.symm hba,
                hΓ_eq0 a b (ha.trans hb.symm)]
            · simp [ha, hb]
          · intro h; exact (h (Finset.mem_univ _)).elim
        · have h0 : ν₁ a = 0 := hsupp₁ a ha
          simp [ha, h0]
      rw [h1, ← Finset.sum_div, hν₁.2]; push_cast; norm_num
  -- Now evaluate entry (z, w) by factoring the double sum over Fin n
  ext z w
  simp only [Matrix.smul_apply, smul_eq_mul, compAdj, Matrix.mul_apply, Matrix.conjTranspose_apply,
    compG, Matrix.of_apply, Matrix.hadamard_apply, distνPow, compTensorGamma,
    Matrix.submatrix_apply, matTensorPow_apply, allOnes_apply]
  have hsum_eq : (∑ y : CompDom inp_f g,
        (∑ x : CompDom inp_f g,
          (if compProj hinj_f x = z then (1 : ℂ) else 0) *
            ((∏ i : Fin n, distProj ν (x.1 i) (y.1 i)) *
             (∏ i : Fin n, ((1 : Matrix Dom_g Dom_g ℂ) + Γ) (x.1 i) (y.1 i)))) *
          star (if compProj hinj_f y = w then (1 : ℂ) else 0)) =
      ∑ y : CompDom inp_f g,
        if compProj hinj_f y = w then
          ∏ i : Fin n, ∑ a : Dom_g,
            if g a = inp_f z i then
              distProj ν a (y.1 i) * ((1 : Matrix Dom_g Dom_g ℂ) + Γ) a (y.1 i)
            else 0
        else 0 := by
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hy : compProj hinj_f y = w
    · simp only [hy, ↓reduceIte, star_one, mul_one]
      have hinner : (∑ x : CompDom inp_f g,
            (if compProj hinj_f x = z then (1 : ℂ) else 0) *
              ((∏ i : Fin n, distProj ν (x.1 i) (y.1 i)) *
               (∏ i : Fin n, ((1 : Matrix Dom_g Dom_g ℂ) + Γ) (x.1 i) (y.1 i)))) =
          ∑ x : CompDom inp_f g,
            if compProj hinj_f x = z then
              ∏ i : Fin n,
                (distProj ν (x.1 i) (y.1 i) * ((1 : Matrix Dom_g Dom_g ℂ) + Γ) (x.1 i) (y.1 i))
            else 0 := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← Finset.prod_mul_distrib]
        by_cases hx : compProj hinj_f x = z <;> simp [hx]
      rw [hinner]
      exact sum_compDom_fiber_prod hinj_f z
        (fun i a => distProj ν a (y.1 i) * ((1 : Matrix Dom_g Dom_g ℂ) + Γ) a (y.1 i))
    · simp [hy]
  rw [hsum_eq, sum_compDom_fiber_prod hinj_f w (fun i b =>
    ∑ a : Dom_g, if g a = inp_f z i then distProj ν a b * ((1 : Matrix Dom_g Dom_g ℂ) + Γ) a b
    else 0)]
  have h2n : (((2 : ℝ) ^ n : ℝ) : ℂ) = ∏ _i : Fin n, (2 : ℂ) := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]; push_cast; rfl
  rw [h2n, ← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun i _ => ?_
  have hswap : (∑ b : Dom_g,
        if g b = inp_f w i then
          ∑ a : Dom_g,
            if g a = inp_f z i then
              distProj ν a b * ((1 : Matrix Dom_g Dom_g ℂ) + Γ) a b
            else 0
        else 0) =
      ∑ a : Dom_g, ∑ b : Dom_g,
        if g a = inp_f z i ∧ g b = inp_f w i then
          distProj ν a b * ((1 : Matrix Dom_g Dom_g ℂ) + Γ) a b
        else 0 := by
    symm
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases hb : g b = inp_f w i <;> simp [hb]
  rw [hswap]
  exact hblock (inp_f z i) (inp_f w i)

/-- Lemma 7.6 (`lem:comp-adjoint-applications` i): `E^↓_Γ(|η⟩⟨η|) = |μ⟩⟨μ|`. -/
lemma compAdj_preserves_initial {inp_f : Dom_f → Fin n → Bool} {g : Dom_g → Bool}
    (hinj_f : Function.Injective inp_f)
    {μ : Dom_f → ℝ} (hμ : IsProbDist μ)
    {ν₀ ν₁ : Dom_g → ℝ} (hν₀ : IsProbDist ν₀) (hν₁ : IsProbDist ν₁)
    (hsupp₀ : ∀ a, g a ≠ false → ν₀ a = 0) (hsupp₁ : ∀ a, g a ≠ true → ν₁ a = 0)
    {Γ : Matrix Dom_g Dom_g ℂ} (hΓ_herm : Γ.IsHermitian)
    (hΓ_dis : Γ ⊙ funcDisagreeMat g = Γ) (hΓ_bilin : bilinNu Γ ν₀ ν₁ = 1) :
    compAdj (g := g) hinj_f Γ (distProj (compDist (g := g) hinj_f μ ν₀ ν₁)) = distProj μ := by
  have h1 := compAdj_weighted_input (g := g) hinj_f Γ hμ hν₀ hν₁ hsupp₀ hsupp₁
    (allOnes (CompDom inp_f g))
  have hall : allOnes (CompDom inp_f g) ⊙ distProj (compDist (g := g) hinj_f μ ν₀ ν₁) =
      distProj (compDist (g := g) hinj_f μ ν₀ ν₁) := by
    ext x y; simp [Matrix.hadamard_apply, allOnes_apply]
  have hall2 : allOnes (CompDom inp_f g) ⊙
      ((matTensorPow n (distProj (balancedDist ν₀ ν₁))).submatrix Subtype.val Subtype.val) =
      (matTensorPow n (distProj (balancedDist ν₀ ν₁))).submatrix Subtype.val Subtype.val := by
    ext x y; simp [Matrix.hadamard_apply, allOnes_apply]
  dsimp only at h1
  rw [hall, hall2] at h1
  rw [h1]
  have hsm : (((2 : ℝ) ^ n : ℝ) : ℂ) •
      (compAdj (g := g) hinj_f Γ ((matTensorPow n (distProj (balancedDist ν₀ ν₁))).submatrix
        Subtype.val Subtype.val) ⊙ distProj μ) =
      ((((2 : ℝ) ^ n : ℝ) : ℂ) •
        compAdj (g := g) hinj_f Γ ((matTensorPow n (distProj (balancedDist ν₀ ν₁))).submatrix
          Subtype.val Subtype.val)) ⊙ distProj μ := by
    ext z w; simp only [Matrix.smul_apply, Matrix.hadamard_apply, smul_eq_mul]; ring
  rw [hsm, compAdj_balanced_eq_allOnes hinj_f hν₀ hν₁ hsupp₀ hsupp₁ hΓ_herm hΓ_dis hΓ_bilin]
  ext z w; simp [Matrix.hadamard_apply, allOnes_apply]

/-- Lemma 7.6 (`lem:comp-adjoint-applications` ii): `E^↓_Γ` maps valid Gram matrices for
`f ∘ g^{⊗ n}` to valid Gram matrices for `f`. -/
lemma compAdj_preserves_validGram [Fintype Ω]
    {inp_f : Dom_f → Fin n → Bool} {g : Dom_g → Bool}
    (hinj_f : Function.Injective inp_f)
    (f : Dom_f → Set Ω)
    {μ : Dom_f → ℝ} (hμ : IsProbDist μ)
    {ν₀ ν₁ : Dom_g → ℝ} (hν₀ : IsProbDist ν₀) (hν₁ : IsProbDist ν₁)
    (hsupp₀ : ∀ a, g a ≠ false → ν₀ a = 0) (hsupp₁ : ∀ a, g a ≠ true → ν₁ a = 0)
    {Γ : Matrix Dom_g Dom_g ℂ} (hΓ_herm : Γ.IsHermitian)
    (hΓ_real : ∀ a b : Dom_g, (Γ a b).im = 0)
    (hΓ_op : opNorm Γ ≤ 1) (hΓ_dis : Γ ⊙ funcDisagreeMat g = Γ)
    (hΓ_bilin : bilinNu Γ ν₀ ν₁ = 1)
    {ε : ℝ} {Ψ : Matrix (CompDom inp_f g) (CompDom inp_f g) ℂ}
    (hΨ : Ψ ∈ validGramSet (fun x : CompDom inp_f g => f (compProj hinj_f x))
      (compDist hinj_f μ ν₀ ν₁) ε) :
    ∃ Ψdown ∈ validGramSet f μ ε,
      compAdj hinj_f Γ (Ψ ⊙ distProj (compDist hinj_f μ ν₀ ν₁)) = Ψdown ⊙ distProj μ := by
  let ν := balancedDist ν₀ ν₁
  let η := compDist (g := g) hinj_f μ ν₀ ν₁
  let distνPow : Matrix (CompDom inp_f g) (CompDom inp_f g) ℂ :=
    (matTensorPow n (distProj ν)).submatrix Subtype.val Subtype.val
  have hdistν_psd : distνPow.PosSemidef :=
    (matTensor_posSemidef fun _ => distProj_posSemidef ν).submatrix Subtype.val
  obtain ⟨K, htp, hmap, hadj⟩ := compAdj_kraus hinj_f hΓ_herm hΓ_real hΓ_op hΓ_dis
  let Ψdown : Matrix Dom_f Dom_f ℂ :=
    (((2 : ℝ) ^ n : ℝ) : ℂ) • compAdj hinj_f Γ (Ψ ⊙ distνPow)
  have hΨdown_eq : compAdj hinj_f Γ (Ψ ⊙ distProj η) = Ψdown ⊙ distProj μ := by
    have h1 := compAdj_weighted_input hinj_f Γ hμ hν₀ hν₁ hsupp₀ hsupp₁ Ψ
    dsimp only at h1
    rw [h1]
    ext z w; simp only [Ψdown, Matrix.smul_apply, Matrix.hadamard_apply, smul_eq_mul]; ring
  rcases hΨ with ⟨hΨ_gram, W, hW_wit, hF_ge⟩
  let Wdown : Matrix Dom_f Dom_f ℂ :=
    (((2 : ℝ) ^ n : ℝ) : ℂ) • compAdj hinj_f Γ (W ⊙ distνPow)
  have hWdown_eq : compAdj hinj_f Γ (W ⊙ distProj η) = Wdown ⊙ distProj μ := by
    have h1 := compAdj_weighted_input hinj_f Γ hμ hν₀ hν₁ hsupp₀ hsupp₁ W
    dsimp only at h1
    rw [h1]
    ext z w; simp only [Wdown, Matrix.smul_apply, Matrix.hadamard_apply, smul_eq_mul]; ring
  have h2n_nn : (0 : ℝ) ≤ (2 : ℝ) ^ n := by positivity
  -- Helper: PosSemidef preserved by 2^n • compAdj (X ⊙ distνPow)
  have hpsd_down : ∀ X : Matrix (CompDom inp_f g) (CompDom inp_f g) ℂ,
      X.PosSemidef → ((((2 : ℝ) ^ n : ℝ) : ℂ) • compAdj hinj_f Γ (X ⊙ distνPow)).PosSemidef := by
    intro X hX
    have h1 : (compAdj hinj_f Γ (X ⊙ distνPow)).PosSemidef := by
      rw [← hmap]
      exact krausMap_posSemidef K (hX.hadamard hdistν_psd)
    have hsm : ((((2 : ℝ) ^ n : ℝ) : ℂ) • compAdj hinj_f Γ (X ⊙ distνPow)) =
        ((2 : ℝ) ^ n) • compAdj hinj_f Γ (X ⊙ distνPow) := by
      ext z w; simp [Complex.real_smul]
    rw [hsm]
    exact h1.smul h2n_nn
  -- Gram matrixness of Ψdown
  have hΨdown_gram : IsGramMatrix Ψdown := by
    refine ⟨hpsd_down Ψ hΨ_gram.1, fun z => ?_⟩
    let Pz : Matrix Dom_f Dom_f ℂ := Matrix.of fun a b => if a = z ∧ b = z then 1 else 0
    have hent : ∀ M : Matrix Dom_f Dom_f ℂ, hsInner Pz M = M z z := fun M => by
      rw [hsInner_eq_sum, Finset.sum_eq_single z]
      · rw [Finset.sum_eq_single z]
        · simp [Pz]
        · intro b _ hb; simp [Pz, hb]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro a _ ha; exact Finset.sum_eq_zero fun b _ => by simp [Pz, ha]
      · intro h; exact (h (Finset.mem_univ _)).elim
    have hdiag_in : hsInner (compLift hinj_f Γ Pz) (Ψ ⊙ distνPow) =
        hsInner (compLift hinj_f Γ Pz) distνPow := by
      rw [compLift_diagSingle hinj_f hΓ_dis z]
      simp only [hsInner_eq_sum]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      by_cases h : x = y ∧ compProj hinj_f x = z
      · rcases h with ⟨rfl, hz⟩
        simp [Matrix.hadamard_apply, hz, hΨ_gram.2 x]
      · simp [h]
    calc Ψdown z z
        = hsInner Pz Ψdown := (hent Ψdown).symm
      _ = (((2 : ℝ) ^ n : ℝ) : ℂ) * hsInner Pz (compAdj hinj_f Γ (Ψ ⊙ distνPow)) := by
          simp only [Ψdown, hsInner_smul_right]
      _ = (((2 : ℝ) ^ n : ℝ) : ℂ) * hsInner (compLift hinj_f Γ Pz) (Ψ ⊙ distνPow) := by
          rw [hsInner_compLift_eq_compAdj hinj_f hΓ_herm hΓ_real hΓ_op hΓ_dis]
      _ = (((2 : ℝ) ^ n : ℝ) : ℂ) * hsInner (compLift hinj_f Γ Pz) distνPow := by rw [hdiag_in]
      _ = (((2 : ℝ) ^ n : ℝ) : ℂ) * hsInner Pz (compAdj hinj_f Γ distνPow) := by
          rw [hsInner_compLift_eq_compAdj hinj_f hΓ_herm hΓ_real hΓ_op hΓ_dis]
      _ = hsInner Pz ((((2 : ℝ) ^ n : ℝ) : ℂ) • compAdj hinj_f Γ distνPow) := by
          rw [hsInner_smul_right]
      _ = (allOnes Dom_f) z z := by
          rw [compAdj_balanced_eq_allOnes hinj_f hν₀ hν₁ hsupp₀ hsupp₁ hΓ_herm hΓ_dis hΓ_bilin,
            hent]
      _ = 1 := rfl
  -- Witness properties of Wdown
  have hWdown_wit : Wdown ∈ witnessSet f μ := by
    rcases hW_wit with ⟨Ws, hWs_psd, hWs_zero, hWs_sum, hW_tr⟩
    refine ⟨fun s => (((2 : ℝ) ^ n : ℝ) : ℂ) • compAdj hinj_f Γ (Ws s ⊙ distνPow),
      fun s => hpsd_down (Ws s) (hWs_psd s), ?_, ?_, ?_⟩
    · intro z s hsz
      let Pz : Matrix Dom_f Dom_f ℂ := Matrix.of fun a b => if a = z ∧ b = z then 1 else 0
      have hent : ∀ M : Matrix Dom_f Dom_f ℂ, hsInner Pz M = M z z := fun M => by
        rw [hsInner_eq_sum, Finset.sum_eq_single z]
        · rw [Finset.sum_eq_single z]
          · simp [Pz]
          · intro b _ hb; simp [Pz, hb]
          · intro h; exact (h (Finset.mem_univ _)).elim
        · intro a _ ha; exact Finset.sum_eq_zero fun b _ => by simp [Pz, ha]
        · intro h; exact (h (Finset.mem_univ _)).elim
      dsimp only
      rw [← hent ((((2 : ℝ) ^ n : ℝ) : ℂ) • compAdj hinj_f Γ (Ws s ⊙ distνPow)),
        hsInner_smul_right,
        ← hsInner_compLift_eq_compAdj hinj_f hΓ_herm hΓ_real hΓ_op hΓ_dis,
        compLift_diagSingle hinj_f hΓ_dis z]
      have h0 : hsInner (Matrix.of fun x y => if x = y ∧ compProj hinj_f x = z then (1 : ℂ) else 0)
          (Ws s ⊙ distνPow) = 0 := by
        rw [hsInner_eq_sum]
        refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
        by_cases h : x = y ∧ compProj hinj_f x = z
        · rcases h with ⟨rfl, hz⟩
          have hsx : s ∉ f (compProj hinj_f x) := by rw [hz]; exact hsz
          simp [Matrix.hadamard_apply, hWs_zero x s hsx]
        · simp [h]
      rw [h0, mul_zero]
    · have hlin : ∀ (F : Ω → Matrix (CompDom inp_f g) (CompDom inp_f g) ℂ),
          compAdj hinj_f Γ ((∑ s : Ω, F s) ⊙ distνPow) =
            ∑ s : Ω, compAdj hinj_f Γ (F s ⊙ distνPow) := fun F => by
        have h1 : (∑ s : Ω, F s) ⊙ distνPow = ∑ s : Ω, (F s ⊙ distνPow) := by
          ext x y; simp [Matrix.hadamard_apply, Matrix.sum_apply, Finset.sum_mul]
        rw [h1]
        have h2 : (∑ s : Ω, F s ⊙ distνPow) ⊙ compTensorGamma inp_f g Γ =
            ∑ s : Ω, (F s ⊙ distνPow) ⊙ compTensorGamma inp_f g Γ := by
          ext x y; simp [Matrix.hadamard_apply, Matrix.sum_apply, Finset.sum_mul]
        unfold compAdj
        rw [h2, Matrix.mul_sum, Matrix.sum_mul]
      simp only [Wdown, ← hWs_sum, hlin, Finset.smul_sum]
    · rw [← hWdown_eq, ← hmap, krausMap_trace htp]
      exact hW_tr
  -- Fidelity data processing
  have hW_psd : W.PosSemidef := by
    rcases hW_wit with ⟨Ws, hWs_psd, _, hWs_sum, _⟩
    rw [← hWs_sum]
    exact Finset.sum_induction _ Matrix.PosSemidef (fun _ _ ha hb => ha.add hb)
      Matrix.PosSemidef.zero fun s _ => hWs_psd s
  have hF_down : Real.sqrt (1 - ε) ≤ rootFidelity (Wdown ⊙ distProj μ) (Ψdown ⊙ distProj μ) := by
    rw [← hWdown_eq, ← hΨdown_eq]
    exact hF_ge.trans (rootFidelity_compAdj_ge hinj_f hΓ_herm hΓ_real hΓ_op hΓ_dis
      (hW_psd.hadamard (distProj_posSemidef η))
      (hΨ_gram.1.hadamard (distProj_posSemidef η)))
  exact ⟨Ψdown, ⟨hΨdown_gram, Wdown, hWdown_wit, hF_down⟩, hΨdown_eq⟩

/-- Lemma 7.6 (`lem:comp-adjoint-applications` iii): `E^↓_Γ` maps relaxed targets for
`f ∘ g^{⊗ n}` to relaxed targets for `f`. -/
lemma compAdj_preserves_relaxed [DecidableEq Ω]
    {inp_f : Dom_f → Fin n → Bool} {g : Dom_g → Bool}
    (hinj_f : Function.Injective inp_f)
    (f : Dom_f → Ω)
    {μ : Dom_f → ℝ} (hμ : IsProbDist μ)
    {ν₀ ν₁ : Dom_g → ℝ} (hν₀ : IsProbDist ν₀) (hν₁ : IsProbDist ν₁)
    (hsupp₀ : ∀ a, g a ≠ false → ν₀ a = 0) (hsupp₁ : ∀ a, g a ≠ true → ν₁ a = 0)
    {Γ : Matrix Dom_g Dom_g ℂ} (hΓ_herm : Γ.IsHermitian)
    (hΓ_real : ∀ a b : Dom_g, (Γ a b).im = 0)
    (hΓ_op : opNorm Γ ≤ 1) (hΓ_dis : Γ ⊙ funcDisagreeMat g = Γ)
    (hΓ_bilin : bilinNu Γ ν₀ ν₁ = 1)
    {δ : ℝ} {Ψ : Matrix (CompDom inp_f g) (CompDom inp_f g) ℂ}
    (hΨ : Ψ ∈ relaxedTargetSet (fun x : CompDom inp_f g => f (compProj hinj_f x))
      (compDist hinj_f μ ν₀ ν₁) δ) :
    ∃ Ψdown ∈ relaxedTargetSet f μ δ,
      compAdj hinj_f Γ (Ψ ⊙ distProj (compDist hinj_f μ ν₀ ν₁)) = Ψdown ⊙ distProj μ := by
  let ν := balancedDist ν₀ ν₁
  let η := compDist (g := g) hinj_f μ ν₀ ν₁
  let distνPow : Matrix (CompDom inp_f g) (CompDom inp_f g) ℂ :=
    (matTensorPow n (distProj ν)).submatrix Subtype.val Subtype.val
  let Ψdown : Matrix Dom_f Dom_f ℂ :=
    (((2 : ℝ) ^ n : ℝ) : ℂ) • compAdj hinj_f Γ (Ψ ⊙ distνPow)
  have hΨdown_eq : compAdj hinj_f Γ (Ψ ⊙ distProj η) = Ψdown ⊙ distProj μ := by
    have h1 := compAdj_weighted_input hinj_f Γ hμ hν₀ hν₁ hsupp₀ hsupp₁ Ψ
    dsimp only at h1
    rw [h1]
    ext z w; simp only [Ψdown, Matrix.smul_apply, Matrix.hadamard_apply, smul_eq_mul]; ring
  have hAf_lift : (compG hinj_f)ᴴ * funcAgreeMat f * compG hinj_f =
      funcAgreeMat (fun x : CompDom inp_f g => f (compProj hinj_f x)) := by
    ext x y; simp [compG_conjTranspose_mul_mul, funcAgreeMat_apply]
  have hΔf_lift : (compG hinj_f)ᴴ * funcDisagreeMat f * compG hinj_f =
      funcDisagreeMat (fun x : CompDom inp_f g => f (compProj hinj_f x)) := by
    ext x y; simp [compG_conjTranspose_mul_mul, funcDisagreeMat_apply]
  have hΨdown_herm : Ψdown.IsHermitian := by
    obtain ⟨K, _, hmap, _⟩ := compAdj_kraus hinj_f hΓ_herm hΓ_real hΓ_op hΓ_dis
    have hdistν_psd : distνPow.PosSemidef :=
      (matTensor_posSemidef fun _ => distProj_posSemidef ν).submatrix Subtype.val
    have hM_herm : (Ψ ⊙ distνPow).IsHermitian := by
      ext x y
      have h1 := congr_fun (congr_fun hΨ.1.eq x) y
      have h2 := congr_fun (congr_fun hdistν_psd.isHermitian.eq x) y
      simp only [Matrix.conjTranspose_apply, Matrix.hadamard_apply, star_mul'] at h1 h2 ⊢
      rw [h1, h2]
    have hK_herm : (krausMap K (Ψ ⊙ distνPow)).IsHermitian := by
      rw [Matrix.IsHermitian, krausMap_def, Matrix.conjTranspose_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        hM_herm.eq, Matrix.mul_assoc]
    rw [hmap] at hK_herm
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
      hK_herm.eq]
  have hΨdown_ag : Ψdown ⊙ funcAgreeMat f = funcAgreeMat f := by
    have hsm : ((((2 : ℝ) ^ n : ℝ) : ℂ) • compAdj hinj_f Γ (Ψ ⊙ distνPow)) ⊙ funcAgreeMat f =
        (((2 : ℝ) ^ n : ℝ) : ℂ) • (compAdj hinj_f Γ (Ψ ⊙ distνPow) ⊙ funcAgreeMat f) := by
      ext z w; simp only [Matrix.hadamard_apply, Matrix.smul_apply, smul_eq_mul]; ring
    have hprod : (Ψ ⊙ distνPow) ⊙ funcAgreeMat (fun x : CompDom inp_f g => f (compProj hinj_f x)) =
        distνPow ⊙ funcAgreeMat (fun x : CompDom inp_f g => f (compProj hinj_f x)) := by
      ext x y
      have h1 := congr_fun (congr_fun hΨ.2.1 x) y
      simp only [Matrix.hadamard_apply] at h1 ⊢
      calc Ψ x y * distνPow x y * funcAgreeMat (fun x => f (compProj hinj_f x)) x y
          = distνPow x y * (Ψ x y * funcAgreeMat (fun x => f (compProj hinj_f x)) x y) := by ring
        _ = distνPow x y * funcAgreeMat (fun x => f (compProj hinj_f x)) x y := by rw [h1]
    calc Ψdown ⊙ funcAgreeMat f
        = (((2 : ℝ) ^ n : ℝ) : ℂ) • (compAdj hinj_f Γ (Ψ ⊙ distνPow) ⊙ funcAgreeMat f) := hsm
      _ = (((2 : ℝ) ^ n : ℝ) : ℂ) •
            compAdj hinj_f Γ ((Ψ ⊙ distνPow) ⊙ ((compG hinj_f)ᴴ * funcAgreeMat f * compG hinj_f))
              := by
          rw [compAdj_hadamard_pull]
      _ = (((2 : ℝ) ^ n : ℝ) : ℂ) •
            compAdj hinj_f Γ (distνPow ⊙ ((compG hinj_f)ᴴ * funcAgreeMat f * compG hinj_f)) := by
          rw [hAf_lift, hprod]
      _ = ((((2 : ℝ) ^ n : ℝ) : ℂ) • compAdj hinj_f Γ distνPow) ⊙ funcAgreeMat f := by
          rw [compAdj_hadamard_pull]
          ext z w; simp only [Matrix.hadamard_apply, Matrix.smul_apply, smul_eq_mul]; ring
      _ = allOnes Dom_f ⊙ funcAgreeMat f := by
          rw [compAdj_balanced_eq_allOnes hinj_f hν₀ hν₁ hsupp₀ hsupp₁ hΓ_herm hΓ_dis hΓ_bilin]
      _ = funcAgreeMat f := by ext z w; simp [Matrix.hadamard_apply, allOnes_apply]
  have hΨdown_tn : (Ψdown ⊙ funcDisagreeMat f ⊙ distProj μ).traceNorm ≤ δ := by
    have hreord : Ψdown ⊙ funcDisagreeMat f ⊙ distProj μ =
        compAdj hinj_f Γ (Ψ ⊙ distProj η) ⊙ funcDisagreeMat f := by
      rw [hΨdown_eq]; ext z w; simp only [Matrix.hadamard_apply]; ring
    have hreord2 : (Ψ ⊙ distProj η) ⊙ ((compG hinj_f)ᴴ * funcDisagreeMat f * compG hinj_f) =
        Ψ ⊙ funcDisagreeMat (fun x : CompDom inp_f g => f (compProj hinj_f x)) ⊙ distProj η := by
      rw [hΔf_lift]; ext x y; simp only [Matrix.hadamard_apply]; ring
    calc (Ψdown ⊙ funcDisagreeMat f ⊙ distProj μ).traceNorm
        = (compAdj hinj_f Γ (Ψ ⊙ distProj η) ⊙ funcDisagreeMat f).traceNorm := by rw [hreord]
      _ = (compAdj hinj_f Γ ((Ψ ⊙ distProj η) ⊙
            ((compG hinj_f)ᴴ * funcDisagreeMat f * compG hinj_f))).traceNorm := by
          rw [compAdj_hadamard_pull]
      _ = (compAdj hinj_f Γ (Ψ ⊙
            funcDisagreeMat (fun x : CompDom inp_f g => f (compProj hinj_f x)) ⊙
              distProj η)).traceNorm := by
          rw [hreord2]
      _ ≤ (Ψ ⊙ funcDisagreeMat (fun x : CompDom inp_f g => f (compProj hinj_f x)) ⊙
            distProj η).traceNorm :=
          compAdj_traceNorm_le hinj_f hΓ_herm hΓ_real hΓ_op hΓ_dis _
      _ ≤ δ := hΨ.2.2
  exact ⟨Ψdown, ⟨hΨdown_herm, hΨdown_ag, hΨdown_tn⟩, hΨdown_eq⟩

end Preservation

/-! ### Filtered norm bound (`lem:composition-filtered-norms`) -/

section FilteredNorms

variable {Dom_f Dom_g ι_g : Type*} {n : ℕ}
variable [Fintype Dom_f] [DecidableEq Dom_f] [Fintype Dom_g] [DecidableEq Dom_g]

/-- Lemma 7.7 (`lem:composition-filtered-norms`): for Hermitian `X` on `Dom_f`,
`‖E^↑_Γ(X) ⊙ Δ_{ij}‖ ≤ ‖X ⊙ Δ_i‖ · ‖Γ ⊙ Δ_j‖`. -/
theorem composition_filtered_norms
    {inp_f : Dom_f → Fin n → Bool} (hinj_f : Function.Injective inp_f)
    {inp_g : Dom_g → ι_g → Bool} {g : Dom_g → Bool}
    {Γ : Matrix Dom_g Dom_g ℂ} (hΓ_herm : Γ.IsHermitian)
    (hΓ_op : opNorm Γ ≤ 1) (hΓ_dis : Γ ⊙ funcDisagreeMat g = Γ)
    {X : Matrix Dom_f Dom_f ℂ} (hX_herm : X.IsHermitian)
    (i : Fin n) (j : ι_g) :
    opNorm (compLift hinj_f Γ X ⊙ disagreeMat (compInp inp_f inp_g g) (i, j)) ≤
      opNorm (X ⊙ disagreeMat inp_f i) * opNorm (Γ ⊙ disagreeMat inp_g j) := by
  let lam : ℝ := opNorm (Γ ⊙ disagreeMat inp_g j)
  let cX : ℝ := opNorm (X ⊙ disagreeMat inp_f i)
  have hlam_nn : 0 ≤ lam := opNorm_nonneg _
  have hcX_nn : 0 ≤ cX := opNorm_nonneg _
  have hΓΔj_herm : (Γ ⊙ disagreeMat inp_g j).IsHermitian := by
    ext a b
    have h0 := congr_fun (congr_fun hΓ_herm.eq a) b
    simp only [Matrix.conjTranspose_apply, Matrix.hadamard_apply, disagreeMat_apply,
      star_mul'] at h0 ⊢
    by_cases h : inp_g a j = inp_g b j
    · rw [h]; simp
    · have h' : inp_g b j ≠ inp_g a j := Ne.symm h
      simp [h, h', h0]
  have hXΔi_herm : (X ⊙ disagreeMat inp_f i).IsHermitian := by
    ext z w
    have h0 := congr_fun (congr_fun hX_herm.eq z) w
    simp only [Matrix.conjTranspose_apply, Matrix.hadamard_apply, disagreeMat_apply,
      star_mul'] at h0 ⊢
    by_cases h : inp_f z i = inp_f w i
    · rw [h]; simp
    · have h' : inp_f w i ≠ inp_f z i := Ne.symm h
      simp [h, h', h0]
  -- Define PSD tensor T = (I + Γ)^{⊗ (n-1)} ⊗_i (lam • I + Γ ⊙ Δ_j), restricted to CompDom
  let Tf : Fin n → Matrix Dom_g Dom_g ℂ := fun k =>
    if k = i then (lam : ℂ) • (1 : Matrix Dom_g Dom_g ℂ) + Γ ⊙ disagreeMat inp_g j
    else (1 : Matrix Dom_g Dom_g ℂ) + Γ
  have hTf_psd : ∀ k : Fin n, (Tf k).PosSemidef := fun k => by
    dsimp only [Tf]
    split_ifs
    · have hloew := (opNorm_le_iff_loewner hΓΔj_herm hlam_nn).mp (le_rfl : opNorm _ ≤ lam)
      simpa [sub_neg_eq_add, add_comm] using Matrix.le_iff.mp hloew.1
    · exact one_add_posSemidef_of_opNorm_le_one hΓ_herm hΓ_op
  let T : Matrix (CompDom inp_f g) (CompDom inp_f g) ℂ :=
    (matTensor Tf).submatrix Subtype.val Subtype.val
  have hT_psd : T.PosSemidef := (matTensor_posSemidef hTf_psd).submatrix Subtype.val
  -- Key algebraic identity: E^↑_Γ(X) ⊙ Δ_{ij} = (Gᴴ (X ⊙ Δ_i) G) ⊙ T
  have hΓ_eq0 : ∀ a b : Dom_g, g a = g b → Γ a b = 0 := fun a b hab => by
    have h0 := congr_fun (congr_fun hΓ_dis a) b
    simp only [Matrix.hadamard_apply, funcDisagreeMat_apply] at h0
    rw [hab] at h0; simp at h0; exact h0.symm
  have hident : compLift hinj_f Γ X ⊙ disagreeMat (compInp inp_f inp_g g) (i, j) =
      ((compG hinj_f)ᴴ * (X ⊙ disagreeMat inp_f i) * compG hinj_f) ⊙ T := by
    ext x y
    simp only [compLift, Matrix.hadamard_apply, compG_conjTranspose_mul_mul, compTensorGamma,
      T, Matrix.submatrix_apply, matTensorPow_apply, matTensor_apply, disagreeMat_apply, compInp,
      ]
    have hprod_split : ∀ (F : Fin n → ℂ),
        ∏ k : Fin n, F k = F i * ∏ k ∈ Finset.univ.erase i, F k := fun F =>
      (Finset.mul_prod_erase Finset.univ F (Finset.mem_univ i)).symm
    rw [hprod_split (fun k => ((1 : Matrix Dom_g Dom_g ℂ) + Γ) (x.1 k) (y.1 k)),
      hprod_split (fun k => Tf k (x.1 k) (y.1 k))]
    have hrest : ∏ k ∈ Finset.univ.erase i, Tf k (x.1 k) (y.1 k) =
        ∏ k ∈ Finset.univ.erase i, ((1 : Matrix Dom_g Dom_g ℂ) + Γ) (x.1 k) (y.1 k) := by
      refine Finset.prod_congr rfl fun k hk => ?_
      have hne : k ≠ i := (Finset.mem_erase.mp hk).1
      simp [Tf, hne]
    rw [hrest]
    have hi_eq : (if inp_f (compProj hinj_f x) i ≠
      inp_f (compProj hinj_f y) i then (1 : ℂ) else 0) *
        Tf i (x.1 i) (y.1 i) =
        ((1 : Matrix Dom_g Dom_g ℂ) + Γ) (x.1 i) (y.1 i) *
          (if inp_g (x.1 i) j ≠ inp_g (y.1 i) j then 1 else 0) := by
      rw [← compProj_spec hinj_f x i, ← compProj_spec hinj_f y i]
      simp only [Tf, ↓reduceIte, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
        Matrix.hadamard_apply, disagreeMat_apply, smul_eq_mul]
      by_cases hgf : g (x.1 i) = g (y.1 i)
      · have hΓ0 := hΓ_eq0 (x.1 i) (y.1 i) hgf
        by_cases hxyi : x.1 i = y.1 i
        · simp [hxyi]
        · simp [hgf, hxyi, hΓ0]
      · have hxyi : x.1 i ≠ y.1 i := fun heq => hgf (by rw [heq])
        simp only [ne_eq, hgf, not_false_eq_true, ↓reduceIte, one_mul, hxyi, mul_zero, zero_add]
    calc X (compProj hinj_f x) (compProj hinj_f y) *
          (((1 : Matrix Dom_g Dom_g ℂ) + Γ) (x.1 i) (y.1 i) *
            ∏ k ∈ Finset.univ.erase i, ((1 : Matrix Dom_g Dom_g ℂ) + Γ) (x.1 k) (y.1 k)) *
          (if inp_g (x.1 i) j ≠ inp_g (y.1 i) j then 1 else 0)
        = X (compProj hinj_f x) (compProj hinj_f y) *
          (((1 : Matrix Dom_g Dom_g ℂ) + Γ) (x.1 i) (y.1 i) *
            (if inp_g (x.1 i) j ≠ inp_g (y.1 i) j then 1 else 0)) *
          ∏ k ∈ Finset.univ.erase i, ((1 : Matrix Dom_g Dom_g ℂ) + Γ) (x.1 k) (y.1 k) := by ring
      _ = X (compProj hinj_f x) (compProj hinj_f y) *
          ((if inp_f (compProj hinj_f x) i ≠ inp_f (compProj hinj_f y) i then 1 else 0) *
            Tf i (x.1 i) (y.1 i)) *
          ∏ k ∈ Finset.univ.erase i, ((1 : Matrix Dom_g Dom_g ℂ) + Γ) (x.1 k) (y.1 k) := by
          rw [← hi_eq]
      _ = X (compProj hinj_f x) (compProj hinj_f y) *
          (if inp_f (compProj hinj_f x) i ≠ inp_f (compProj hinj_f y) i then 1 else 0) *
          (Tf i (x.1 i) (y.1 i) *
            ∏ k ∈ Finset.univ.erase i, ((1 : Matrix Dom_g Dom_g ℂ) + Γ) (x.1 k) (y.1 k)) := by
          ring
  -- Also (Gᴴ * G) ⊙ T = lam • I
  have hGGT : ((compG hinj_f)ᴴ * compG hinj_f) ⊙ T = (lam : ℂ) • 1 := by
    ext x y
    have hGG : ((compG hinj_f)ᴴ * compG hinj_f) x y =
        if compProj hinj_f x = compProj hinj_f y then 1 else 0 := by
      have := compG_conjTranspose_mul_mul hinj_f (1 : Matrix Dom_f Dom_f ℂ) x y
      simpa [Matrix.mul_one, Matrix.one_apply] using this
    simp only [Matrix.hadamard_apply, hGG, T, Matrix.submatrix_apply, matTensor_apply,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    by_cases hxy : x = y
    · subst hxy
      simp only [↓reduceIte, one_mul, mul_one]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      have hi_val : Tf i (x.1 i) (x.1 i) = (lam : ℂ) := by
        simp [Tf, Matrix.add_apply, Matrix.smul_apply, Matrix.hadamard_apply, disagreeMat_apply]
      have hrest_val : ∏ k ∈ Finset.univ.erase i, Tf k (x.1 k) (x.1 k) = 1 := by
        refine Finset.prod_eq_one fun k hk => ?_
        have hne : k ≠ i := (Finset.mem_erase.mp hk).1
        simp [Tf, hne, Matrix.add_apply, hΓ_eq0 (x.1 k) (x.1 k) rfl]
      rw [hi_val, hrest_val, mul_one]
    · simp only [hxy, ↓reduceIte, mul_zero]
      by_cases hp : compProj hinj_f x = compProj hinj_f y
      · simp only [hp, ↓reduceIte, one_mul]
        have hne_coord : ∃ k : Fin n, x.1 k ≠ y.1 k := by
          by_contra hall; push Not at hall
          exact hxy (Subtype.ext (funext hall))
        obtain ⟨k, hk⟩ := hne_coord
        refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
        have hgeq : g (x.1 k) = g (y.1 k) := by
          rw [compProj_spec hinj_f x k, compProj_spec hinj_f y k, hp]
        dsimp only [Tf]
        split_ifs
        · simp [Matrix.add_apply, Matrix.smul_apply, hk, Matrix.hadamard_apply,
            hΓ_eq0 (x.1 k) (y.1 k) hgeq]
        · simp [Matrix.add_apply, hk, hΓ_eq0 (x.1 k) (y.1 k) hgeq]
      · simp [hp]
  -- Apply Loewner bounds ± cX • (Gᴴ G) on Gᴴ (X ⊙ Δ_i) G and Hadamard with T ⪰ 0
  have hloewX := (opNorm_le_iff_loewner hXΔi_herm hcX_nn).mp (le_rfl : opNorm _ ≤ cX)
  have hM_herm : (compLift hinj_f Γ X ⊙ disagreeMat (compInp inp_f inp_g g) (i,
    j)).IsHermitian := by
    rw [hident]
    ext x y
    have h1 := congr_fun (congr_fun (Matrix.isHermitian_conjTranspose_mul_mul (compG hinj_f)
      hXΔi_herm).eq x) y
    have h2 := congr_fun (congr_fun hT_psd.isHermitian.eq x) y
    simp only [Matrix.conjTranspose_apply, Matrix.hadamard_apply, star_mul'] at h1 h2 ⊢
    rw [h1, h2]
  rw [opNorm_le_iff_loewner hM_herm (mul_nonneg hcX_nn hlam_nn)]
  have hconj_psd : ∀ M : Matrix Dom_f Dom_f ℂ, M.PosSemidef →
      ((compG (g := g) hinj_f)ᴴ * M * compG (g := g) hinj_f).PosSemidef := fun M hM => by
    have h := hM.conjTranspose_mul_mul_same (compG (g := g) hinj_f)
    simpa [Matrix.mul_assoc] using h
  have hplus : (((cX * lam : ℝ) : ℂ) • 1 +
      compLift hinj_f Γ X ⊙ disagreeMat (compInp inp_f inp_g g) (i, j)).PosSemidef := by
    have heq : (((cX * lam : ℝ) : ℂ) • 1 +
          compLift hinj_f Γ X ⊙ disagreeMat (compInp inp_f inp_g g) (i, j)) =
        ((compG hinj_f)ᴴ * ((cX : ℂ) • 1 + X ⊙ disagreeMat inp_f i) * compG hinj_f) ⊙ T := by
      rw [hident, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
      have hdist : ((cX : ℂ) • ((compG hinj_f)ᴴ * compG hinj_f) +
            (compG hinj_f)ᴴ * (X ⊙ disagreeMat inp_f i) * compG hinj_f) ⊙ T =
          (cX : ℂ) • (((compG hinj_f)ᴴ * compG hinj_f) ⊙ T) +
            ((compG hinj_f)ᴴ * (X ⊙ disagreeMat inp_f i) * compG hinj_f) ⊙ T := by
        ext x y; simp only [Matrix.hadamard_apply, Matrix.add_apply, Matrix.smul_apply,
          smul_eq_mul]; ring
      rw [hdist, hGGT, smul_smul, Complex.ofReal_mul]
    rw [heq]
    have hloew1 : ((cX : ℂ) • 1 + X ⊙ disagreeMat inp_f i).PosSemidef := by
      simpa [sub_neg_eq_add, add_comm] using Matrix.le_iff.mp hloewX.1
    exact (hconj_psd _ hloew1).hadamard hT_psd
  have hminus : (((cX * lam : ℝ) : ℂ) • 1 -
      compLift hinj_f Γ X ⊙ disagreeMat (compInp inp_f inp_g g) (i, j)).PosSemidef := by
    have heq : (((cX * lam : ℝ) : ℂ) • 1 -
          compLift hinj_f Γ X ⊙ disagreeMat (compInp inp_f inp_g g) (i, j)) =
        ((compG hinj_f)ᴴ * ((cX : ℂ) • 1 - X ⊙ disagreeMat inp_f i) * compG hinj_f) ⊙ T := by
      rw [hident, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
      have hdist : ((cX : ℂ) • ((compG hinj_f)ᴴ * compG hinj_f) -
            (compG hinj_f)ᴴ * (X ⊙ disagreeMat inp_f i) * compG hinj_f) ⊙ T =
          (cX : ℂ) • (((compG hinj_f)ᴴ * compG hinj_f) ⊙ T) -
            ((compG hinj_f)ᴴ * (X ⊙ disagreeMat inp_f i) * compG hinj_f) ⊙ T := by
        ext x y; simp only [Matrix.hadamard_apply, Matrix.sub_apply, Matrix.smul_apply,
          smul_eq_mul]; ring
      rw [hdist, hGGT, smul_smul, Complex.ofReal_mul]
    rw [heq]
    exact (hconj_psd _ (Matrix.le_iff.mp hloewX.2)).hadamard hT_psd
  exact ⟨Matrix.le_iff.mpr (by simpa [sub_neg_eq_add, add_comm] using hplus),
    Matrix.le_iff.mpr hminus⟩

end FilteredNorms

end

end Papers.arxiv_2610_06835
