module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oksana Bezushchak, "Lie and Jordan
   Isomorphisms of Algebras of Triangular Matrices over Associative Rings", arXiv:2607.06418,
   https://arxiv.org/abs/2607.06418v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Algebra.Equiv
public import Mathlib.Algebra.Algebra.Hom
public import Papers.arxiv_2607_06418.StandardMaps
public import TauCeti.Algebra.Lie.Quotient

/-!
# Corner Transport, Anti-Transpose Commutation, and Multiplicative Triples
(`arXiv:2607.06418`, §§2–4)

Formalizes the multiplicative-triple unit lemma used in the diagonal-unit normalization of
superdiagonal entries, diagonal unit normalization for corner units, the canonical algebra
isomorphism $h(S^{\mathrm{op}}) \simeqₐ[\Phi] (hS)^{\mathrm{op}}$, commutation of the
opposite-transpose anti-isomorphism $\tau_S$ with unitriangular conjugations, diagonal
conjugations, and corner lifts, and the restriction of Lie quotient and Jordan equivalences to
Peirce corner subalgebras $T(hR) \hookrightarrow T(R)$.

## Main declarations

- `Papers.arxiv_2607_06418.bijective_mul_triple_isUnit`: if $f, g, k : A \to+ B$ are bijective
  additive maps satisfying $f(a) g(b) = k(ab)$, then $f(1), g(1) \in B^\times$.
- `Papers.arxiv_2607_06418.exists_diag_normalize_superdiag`: diagonal unit conjugation
  normalizing superdiagonal corner units $e_{i,i+1}(u_i)$ to $e_{i,i+1}(h)$.
- `Papers.arxiv_2607_06418.oppositeCornerEquiv`: canonical $\Phi$-algebra isomorphism
  $h(S^{\mathrm{op}}) \simeqₐ[\Phi] (hS)^{\mathrm{op}}$.
- `Papers.arxiv_2607_06418.antiTranspose_conjUnitriangular`,
  `Papers.arxiv_2607_06418.antiTranspose_conjDiagUnits`,
  `Papers.arxiv_2607_06418.antiTranspose_liftCornerAlgHom`: commutation of $\tau_S^{-1}$ with
  unitriangular conjugations, diagonal conjugations, and corner homomorphisms.
- `Papers.arxiv_2607_06418.cornerEmbed`, `Papers.arxiv_2607_06418.cornerProject`,
  `Papers.arxiv_2607_06418.cornerLieQuotientEquiv`,
  `Papers.arxiv_2607_06418.cornerJordanEquiv`: Peirce corner embedding/projection on $T(R)$ and
  induced equivalences on $T(hR)^{(-)} / (\Phi \cdot I_{hR})$ and $T(hR)$.

## Source correspondence

Corresponds to `Lie_and_Jordan_triang_matrices.tex`
(`arXiv:2607.06418`), Section 2 (Examples 1–4) and Sections 3–4 (corner reduction steps in
Lemmas 2–3, 5–6 and Theorems 1–2).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_06418

open Matrix TauCeti

attribute [local instance 100] LieRing.ofAssociativeRing

section CornerTransport

/-! ### Multiplicative Triples of Bijective Additive Maps -/

/-- If `f g k : A →+ B` are bijective additive maps between unital rings satisfying
`f a * g b = k (a * b)` for all `a, b : A`, then `f 1` and `g 1` are units in `B`. -/
theorem bijective_mul_triple_isUnit {A B : Type*} [Ring A] [Ring B] {f g k : A →+ B}
    (hf : Function.Bijective f) (hg : Function.Bijective g) (hk : Function.Bijective k)
    (hmul : ∀ a b : A, f a * g b = k (a * b)) :
    IsUnit (f 1) ∧ IsUnit (g 1) := by
  obtain ⟨u, hu⟩ := hk.2 1
  have h1 : f 1 * g u = 1 := by
    rw [hmul, one_mul, hu]
  have h2 : f u * g 1 = 1 := by
    rw [hmul, mul_one, hu]
  obtain ⟨y, hy⟩ := hg.2 (1 - g u * f 1)
  have hfy : f 1 * g y = 0 := by
    rw [hy, mul_sub, mul_one, ← mul_assoc, h1, one_mul, sub_self]
  have hky : k y = 0 := by
    rw [← one_mul y, ← hmul, hfy]
  have hy0 : y = 0 := hk.1 (hky.trans (map_zero k).symm)
  have h1' : g u * f 1 = 1 := by
    have hsub : 1 - g u * f 1 = 0 := by
      rw [← hy, hy0, map_zero]
    exact (sub_eq_zero.mp hsub).symm
  obtain ⟨z, hz⟩ := hf.2 (1 - g 1 * f u)
  have hzg : f z * g 1 = 0 := by
    rw [hz, sub_mul, one_mul, mul_assoc, h2, mul_one, sub_self]
  have hkz : k z = 0 := by
    rw [← mul_one z, ← hmul, hzg]
  have hz0 : z = 0 := hk.1 (hkz.trans (map_zero k).symm)
  have h2' : g 1 * f u = 1 := by
    have hsub : 1 - g 1 * f u = 0 := by
      rw [← hz, hz0, map_zero]
    exact (sub_eq_zero.mp hsub).symm
  exact ⟨⟨⟨f 1, g u, h1, h1'⟩, rfl⟩, ⟨⟨g 1, f u, h2', h2⟩, rfl⟩⟩

/-! ### Opposite Corner Equivalence -/

/-- Canonical $\Phi$-algebra isomorphism $h(S^{\mathrm{op}}) \simeqₐ[\Phi] (hS)^{\mathrm{op}}$
sending $x \mapsto (x^{\mathrm{unop}})^{\mathrm{op}}$. -/
def oppositeCornerEquiv (Φ : Type*) [CommRing Φ] (S : Type*) [Ring S] [Algebra Φ S]
    (h : Φ) (hh : IsIdempotentElem h) :
    IdempotentCorner Φ Sᵐᵒᵖ h hh ≃ₐ[Φ] (IdempotentCorner Φ S h hh)ᵐᵒᵖ where
  toFun x :=
    MulOpposite.op
      (IdempotentCorner.mk (MulOpposite.unop x.val) (by
        have hx : MulOpposite.unop (algebraMap Φ Sᵐᵒᵖ h * x.val) = MulOpposite.unop x.val :=
          congrArg MulOpposite.unop x.mul_val
        rwa [MulOpposite.algebraMap_apply, MulOpposite.unop_mul, MulOpposite.unop_op,
          ← Algebra.commutes] at hx))
  invFun y :=
    IdempotentCorner.mk (MulOpposite.op (MulOpposite.unop y).val) (by
      rw [MulOpposite.algebraMap_apply, ← MulOpposite.op_mul, ← Algebra.commutes,
        (MulOpposite.unop y).mul_val])
  left_inv x := by
    ext
    simp
  right_inv y := by
    apply MulOpposite.unop_injective
    ext
    simp
  map_mul' x y := by
    apply MulOpposite.unop_injective
    ext
    simp
  map_add' x y := by
    apply MulOpposite.unop_injective
    ext
    simp
  commutes' c := by
    apply MulOpposite.unop_injective
    ext
    simp [Algebra.algebraMap_eq_smul_one]

variable {Φ : Type*} [CommRing Φ] {n : ℕ} {R : Type*} [Ring R] [Algebra Φ R]
  {S : Type*} [Ring S] [Algebra Φ S]

@[simp]
theorem oppositeCornerEquiv_apply (h : Φ) (hh : IsIdempotentElem h)
    (x : IdempotentCorner Φ Sᵐᵒᵖ h hh) :
    (MulOpposite.unop (oppositeCornerEquiv Φ S h hh x)).val = MulOpposite.unop x.val :=
  rfl

@[simp]
theorem oppositeCornerEquiv_symm_apply (h : Φ) (hh : IsIdempotentElem h)
    (y : (IdempotentCorner Φ S h hh)ᵐᵒᵖ) :
    ((oppositeCornerEquiv Φ S h hh).symm y).val = MulOpposite.op (MulOpposite.unop y).val :=
  rfl

/-! ### Diagonal Unit Normalization of Superdiagonal Corner Units -/

private def partialCornerProd {h : Φ} {hh : IsIdempotentElem h}
    (u : (i : Fin n) → (hi : i.1 + 1 < n) → (IdempotentCorner Φ S h hh)ˣ) :
    ℕ → (IdempotentCorner Φ S h hh)ˣ
  | 0 => 1
  | k + 1 =>
    if hk : k + 1 < n then
      partialCornerProd u k * u ⟨k, Nat.lt_of_succ_lt hk⟩ hk
    else
      partialCornerProd u k

/-- Given corner units `u i hi : (hS)ˣ` along the first superdiagonal, there exists an
invertible diagonal matrix `d : Fin n → Sˣ` whose conjugation normalizes every
`strictUnit i ⟨i + 1, hi⟩ (u i hi).1.val` to `strictUnit i ⟨i + 1, hi⟩ (algebraMap Φ S h)`. -/
theorem exists_diag_normalize_superdiag {h : Φ} (hh : IsIdempotentElem h)
    (u : (i : Fin n) → (hi : i.1 + 1 < n) → (IdempotentCorner Φ S h hh)ˣ) :
    ∃ d : Fin n → Sˣ, ∀ (i : Fin n) (hi : i.1 + 1 < n),
      conjDiagUnits (Φ := Φ) d
        (strictUnit i ⟨i.1 + 1, hi⟩ (Nat.lt_succ_self i.1) (u i hi).1.val) =
      strictUnit i ⟨i.1 + 1, hi⟩ (Nat.lt_succ_self i.1) (algebraMap Φ S h) := by
  let d : Fin n → Sˣ := fun i ↦ IdempotentCorner.toRingUnit (partialCornerProd u i.1)
  refine ⟨d, fun i hi ↦ ?_⟩
  ext r s
  simp only [conjDiagUnits_apply, coe_strictUnit, Matrix.single_apply]
  split_ifs with hrs
  · rcases hrs with ⟨rfl, rfl⟩
    let p : (IdempotentCorner Φ S h hh)ˣ := partialCornerProd u i.1
    have hstep : partialCornerProd u (i.1 + 1) = p * u i hi := by
      simp [partialCornerProd, hi, p]
    have hdi : (d i : S) = p.1.val + algebraMap Φ S (1 - h) := rfl
    have hdj_inv : (((d ⟨i.1 + 1, hi⟩)⁻¹ : Sˣ) : S) =
        ((p * u i hi)⁻¹).1.val + algebraMap Φ S (1 - h) := by
      have hd_eq : d ⟨i.1 + 1, hi⟩ = IdempotentCorner.toRingUnit (p * u i hi) := by
        simp only [d, hstep]
      rw [hd_eq]
      rfl
    have horth₁ : algebraMap Φ S (1 - h) * (u i hi).1.val = 0 := by
      rw [map_sub, map_one, sub_mul, one_mul, (u i hi).1.mul_val, sub_self]
    have horth₂ : (p.1 * (u i hi).1).val * algebraMap Φ S (1 - h) = 0 := by
      rw [map_sub, map_one, mul_sub, mul_one, (p.1 * (u i hi).1).val_mul_one, sub_self]
    rw [hdi, hdj_inv, add_mul, horth₁, add_zero, ← IdempotentCorner.val_mul, mul_add, horth₂,
      add_zero, ← Units.val_mul, ← IdempotentCorner.val_mul, Units.mul_inv,
      IdempotentCorner.val_one]
  · simp

/-! ### Anti-Transpose Commutation -/

private def unantiMat (B : Matrix (Fin n) (Fin n) Sᵐᵒᵖ) : Matrix (Fin n) (Fin n) S :=
  Matrix.of fun i j ↦ MulOpposite.unop (B j.rev i.rev)

private theorem unantiMat_one : unantiMat (1 : Matrix (Fin n) (Fin n) Sᵐᵒᵖ) = 1 := by
  ext i j
  by_cases hij : i = j
  · subst hij
    simp [unantiMat]
  · simp [unantiMat, hij, Fin.rev_eq_iff, Ne.symm hij]

private theorem unantiMat_mul (B₁ B₂ : Matrix (Fin n) (Fin n) Sᵐᵒᵖ) :
    unantiMat (B₁ * B₂) = unantiMat B₂ * unantiMat B₁ := by
  ext i j
  simp only [unantiMat, Matrix.of_apply, Matrix.mul_apply]
  have hunop_sum (f : Fin n → Sᵐᵒᵖ) :
      MulOpposite.unop (∑ k : Fin n, f k) = ∑ k : Fin n, MulOpposite.unop (f k) := by
    classical
    induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
    | empty => simp
    | insert a F ha ih => simp [Finset.sum_insert ha, ih]
  rw [hunop_sum]
  refine Fintype.sum_equiv Fin.revPerm _ _ fun k ↦ ?_
  simp

/-- Conjugation by an upper-unitriangular matrix `g₁' ∈ UT(n, Sᵒᵖ)` transports across
`antiTranspose` to conjugation by an upper-unitriangular matrix `g₁ ∈ UT(n, S)`. -/
theorem antiTranspose_conjUnitriangular (g₁' : TauCeti.upperUnitriangularGroup (Fin n) Sᵐᵒᵖ) :
    ∃ g₁ : TauCeti.upperUnitriangularGroup (Fin n) S, ∀ M : upperTriangularAlg Φ n S,
      (antiTranspose Φ n S).symm
        (MulOpposite.op (conjUnitriangular g₁' (MulOpposite.unop (antiTranspose Φ n S M)))) =
      conjUnitriangular g₁ M := by
  let G' : Matrix (Fin n) (Fin n) Sᵐᵒᵖ := (g₁'.1 : Matrix (Fin n) (Fin n) Sᵐᵒᵖ)
  let G'inv : Matrix (Fin n) (Fin n) Sᵐᵒᵖ := ((g₁'⁻¹).1 : Matrix (Fin n) (Fin n) Sᵐᵒᵖ)
  have hG'inv_unit : Matrix.IsUpperUnitriangular G'inv :=
    UpperUnitriangularGroup.isUpperUnitriangular g₁'⁻¹
  have hG_unit : Matrix.IsUpperUnitriangular (unantiMat G'inv) :=
    (Matrix.isUpperUnitriangular_def _).mpr
      ⟨fun i j hij ↦ by
        simp only [unantiMat, Matrix.of_apply, MulOpposite.unop_eq_zero_iff]
        exact ((Matrix.isUpperUnitriangular_def _).mp hG'inv_unit).1
          (Fin.rev_lt_rev.mpr (show (j : Fin n) < i from hij)),
       fun i ↦ by
        simp [unantiMat, Matrix.of_apply, hG'inv_unit.apply_diag i.rev]⟩
  let g₁ : TauCeti.upperUnitriangularGroup (Fin n) S :=
    ⟨hG_unit.toGL, UpperUnitriangularGroup.toGL_mem_upperUnitriangularGroup hG_unit⟩
  have hg₁_val : ((g₁ : GL (Fin n) S) : Matrix (Fin n) (Fin n) S) = unantiMat G'inv :=
    Matrix.IsUpperUnitriangular.coe_toGL hG_unit
  have hmul₁ : unantiMat G'inv * unantiMat G' = 1 := by
    rw [← unantiMat_mul, ← Units.val_mul]
    have hprod : g₁'.1 * (g₁'⁻¹).1 = 1 := by
      rw [Subgroup.coe_inv, mul_inv_cancel]
    rw [hprod, Units.val_one, unantiMat_one]
  have hmul₂ : unantiMat G' * unantiMat G'inv = 1 := by
    rw [← unantiMat_mul, ← Units.val_mul]
    have hprod : (g₁'⁻¹).1 * g₁'.1 = 1 := by
      rw [Subgroup.coe_inv, inv_mul_cancel]
    rw [hprod, Units.val_one, unantiMat_one]
  have hg₁_inv_val :
      (((g₁⁻¹ : TauCeti.upperUnitriangularGroup (Fin n) S) : GL (Fin n) S) :
        Matrix (Fin n) (Fin n) S) = unantiMat G' := by
    have hinv_eq : (g₁ : GL (Fin n) S)⁻¹ = ⟨unantiMat G'inv, unantiMat G', hmul₁, hmul₂⟩⁻¹ := by
      congr 1
      exact Units.ext hg₁_val
    rw [Subgroup.coe_inv, hinv_eq]
    rfl
  refine ⟨g₁, fun M ↦ ?_⟩
  ext i j
  have hM : unantiMat ((MulOpposite.unop (antiTranspose Φ n S M) : upperTriangularAlg Φ n Sᵐᵒᵖ) :
      Matrix (Fin n) (Fin n) Sᵐᵒᵖ) = (M : Matrix (Fin n) (Fin n) S) := by
    ext r s
    simp [unantiMat]
  have hLHS :
      (((antiTranspose Φ n S).symm
        (MulOpposite.op (conjUnitriangular g₁' (MulOpposite.unop (antiTranspose Φ n S M)))) :
        upperTriangularAlg Φ n S) : Matrix (Fin n) (Fin n) S) =
        unantiMat (G' * ((MulOpposite.unop (antiTranspose Φ n S M) : upperTriangularAlg Φ n Sᵐᵒᵖ) :
          Matrix (Fin n) (Fin n) Sᵐᵒᵖ) * G'inv) :=
    rfl
  rw [hLHS, unantiMat_mul, unantiMat_mul, hM, conjUnitriangular_apply, hg₁_val, hg₁_inv_val,
    mul_assoc]

/-- Conjugation by an invertible diagonal matrix `u' : Fin n → (Sᵒᵖ)ˣ` transports across
`antiTranspose` to conjugation by an invertible diagonal matrix `u : Fin n → Sˣ`. -/
theorem antiTranspose_conjDiagUnits (u' : Fin n → (Sᵐᵒᵖ)ˣ) :
    ∃ u : Fin n → Sˣ, ∀ M : upperTriangularAlg Φ n S,
      (antiTranspose Φ n S).symm
        (MulOpposite.op (conjDiagUnits u' (MulOpposite.unop (antiTranspose Φ n S M)))) =
      conjDiagUnits u M := by
  let u : Fin n → Sˣ := fun i ↦
    { val := MulOpposite.unop (((u' i.rev)⁻¹ : (Sᵐᵒᵖ)ˣ) : Sᵐᵒᵖ)
      inv := MulOpposite.unop (u' i.rev : Sᵐᵒᵖ)
      val_inv := by rw [← MulOpposite.unop_mul, Units.mul_inv, MulOpposite.unop_one]
      inv_val := by rw [← MulOpposite.unop_mul, Units.inv_mul, MulOpposite.unop_one] }
  refine ⟨u, fun M ↦ ?_⟩
  ext i j
  simp [u, mul_assoc]

/-- Applying `liftCornerAlgHom χ` followed by `(antiTranspose Φ n S).symm ∘ MulOpposite.op`
coincides with `liftAntiCornerAlgHom ψ` for `ψ = oppositeCornerEquiv.toAlgHom.comp χ`. -/
theorem antiTranspose_liftCornerAlgHom {h : Φ} {hh : IsIdempotentElem h}
    (χ : IdempotentCorner Φ R h hh →ₐ[Φ] IdempotentCorner Φ Sᵐᵒᵖ h hh)
    (M : upperTriangularAlg Φ n R) :
    (antiTranspose Φ n S).symm (MulOpposite.op (liftCornerAlgHom χ M)) =
      liftAntiCornerAlgHom ((oppositeCornerEquiv Φ S h hh).toAlgHom.comp χ) M := by
  ext i j
  rfl

/-! ### Corner Subalgebra Embedding, Projection, and Induced Equivalences -/

/-- Canonical non-unital $\Phi$-algebra embedding $T(hR) \hookrightarrow T(R)$ given entrywise by
`IdempotentCorner.val`. -/
def cornerEmbed {h : Φ} {hh : IsIdempotentElem h} :
    upperTriangularAlg Φ n (IdempotentCorner Φ R h hh) →ₙₐ[Φ] upperTriangularAlg Φ n R where
  toFun X :=
    ⟨(X : Matrix (Fin n) (Fin n) (IdempotentCorner Φ R h hh)).map IdempotentCorner.val, by
      refine ⟨fun i j hij ↦ by simp [isUpperTriangular_of_mem X hij], fun i ↦ ?_⟩
      rcases diag_mem_range X i with ⟨c, hc⟩
      refine ⟨c * h, ?_⟩
      simp only [Matrix.map_apply, ← hc, IdempotentCorner.val_algebraMap, Algebra.smul_def,
        map_mul]⟩
  map_zero' := by ext i j; simp
  map_add' X Y := by ext i j; simp
  map_smul' c X := by ext i j; simp
  map_mul' X Y := by
    ext i j
    simp [Matrix.mul_apply, IdempotentCorner.val_sum]

@[simp]
theorem cornerEmbed_apply {h : Φ} {hh : IsIdempotentElem h}
    (X : upperTriangularAlg Φ n (IdempotentCorner Φ R h hh)) (i j : Fin n) :
    ((cornerEmbed (hh := hh) X : upperTriangularAlg Φ n R) : Matrix (Fin n) (Fin n) R) i j =
      ((X : Matrix (Fin n) (Fin n) (IdempotentCorner Φ R h hh)) i j).val :=
  rfl

theorem cornerEmbed_injective {h : Φ} {hh : IsIdempotentElem h} :
    Function.Injective (cornerEmbed (Φ := Φ) (n := n) (R := R) (hh := hh)) := by
  intro X Y hXY
  ext i j
  exact congrFun (congrFun (congrArg Subtype.val hXY) i) j

/-- Canonical non-unital $\Phi$-algebra projection $T(R) \to T(hR)$ given entrywise by
`IdempotentCorner.proj`. -/
def cornerProject {h : Φ} {hh : IsIdempotentElem h} :
    upperTriangularAlg Φ n R →ₙₐ[Φ] upperTriangularAlg Φ n (IdempotentCorner Φ R h hh) where
  toFun M :=
    ⟨(M : Matrix (Fin n) (Fin n) R).map (IdempotentCorner.proj (hh := hh)), by
      have h0 : IdempotentCorner.proj (hh := hh) (0 : R) = 0 := by ext; simp
      refine ⟨fun i j hij ↦ by simp [isUpperTriangular_of_mem M hij, h0], fun i ↦ ?_⟩
      rcases diag_mem_range M i with ⟨c, hc⟩
      refine ⟨c, ?_⟩
      simp only [Matrix.map_apply, ← hc]
      ext
      simp [IdempotentCorner.val_proj, Algebra.algebraMap_eq_smul_one]⟩
  map_zero' := by
    ext i j
    simp
  map_add' A B := by
    ext i j
    simp [mul_add]
  map_smul' c M := by
    ext i j
    simp
  map_mul' A B := by
    ext i j
    simp only [Subalgebra.coe_mul, Matrix.map_apply, Matrix.mul_apply, IdempotentCorner.val_proj,
      IdempotentCorner.val_sum, IdempotentCorner.val_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    calc
      algebraMap Φ R h * ((A : Matrix (Fin n) (Fin n) R) i k * (B : Matrix (Fin n) (Fin n) R) k j)
          = (algebraMap Φ R h * algebraMap Φ R h) *
              ((A : Matrix (Fin n) (Fin n) R) i k * (B : Matrix (Fin n) (Fin n) R) k j) := by
            rw [← map_mul, hh.eq]
      _ = (algebraMap Φ R h * (A : Matrix (Fin n) (Fin n) R) i k) *
            (algebraMap Φ R h * (B : Matrix (Fin n) (Fin n) R) k j) := by
            simp only [mul_assoc, Algebra.commutes]

@[simp]
theorem cornerProject_apply {h : Φ} {hh : IsIdempotentElem h}
    (M : upperTriangularAlg Φ n R) (i j : Fin n) :
    ((cornerProject (hh := hh) M : upperTriangularAlg Φ n (IdempotentCorner Φ R h hh)) :
      Matrix (Fin n) (Fin n) (IdempotentCorner Φ R h hh)) i j =
      IdempotentCorner.proj (hh := hh) ((M : Matrix (Fin n) (Fin n) R) i j) :=
  rfl

theorem cornerEmbed_cornerProject_eq_smul {h : Φ} {hh : IsIdempotentElem h}
    (M : upperTriangularAlg Φ n R) :
    cornerEmbed (hh := hh) (cornerProject (hh := hh) M) = h • M := by
  ext i j
  rw [cornerEmbed_apply, cornerProject_apply, IdempotentCorner.val_proj,
    Subalgebra.coe_smul, Matrix.smul_apply, Algebra.smul_def]

theorem cornerEmbed_cornerProject_add {h : Φ} {hh : IsIdempotentElem h}
    (M : upperTriangularAlg Φ n R) :
    cornerEmbed (cornerProject (hh := hh) M) +
      cornerEmbed (cornerProject (hh := hh.one_sub) M) = M := by
  ext i j
  exact IdempotentCorner.peirce_decomp (hh := hh) ((M : Matrix (Fin n) (Fin n) R) i j)

@[simp]
theorem cornerProject_cornerEmbed {h : Φ} {hh : IsIdempotentElem h}
    (X : upperTriangularAlg Φ n (IdempotentCorner Φ R h hh)) :
    cornerProject (hh := hh) (cornerEmbed (hh := hh) X) = X := by
  ext i j
  exact congrArg IdempotentCorner.val
    (IdempotentCorner.proj_val (hh := hh)
      ((X : Matrix (Fin n) (Fin n) (IdempotentCorner Φ R h hh)) i j))

@[simp]
theorem cornerProject_one_sub_cornerEmbed {h : Φ} {hh : IsIdempotentElem h}
    (X : upperTriangularAlg Φ n (IdempotentCorner Φ R h hh)) :
    cornerProject (hh := hh.one_sub) (cornerEmbed (hh := hh) X) = 0 := by
  ext i j
  simp [map_sub, sub_mul, ((X : Matrix (Fin n) (Fin n) (IdempotentCorner Φ R h hh)) i j).mul_val]

@[simp]
theorem cornerEmbed_diagUnit {h : Φ} {hh : IsIdempotentElem h} (i : Fin n) (c : Φ) :
    cornerEmbed (hh := hh)
        (diagUnit (Φ := Φ) (R := IdempotentCorner Φ R h hh) i c) =
      diagUnit i (c * h) := by
  ext r s
  simp only [cornerEmbed_apply, coe_diagUnit, Matrix.single_apply]
  split_ifs with hrs
  · simp [Algebra.smul_def]
  · rfl

@[simp]
theorem cornerEmbed_strictUnit {h : Φ} {hh : IsIdempotentElem h}
    (i j : Fin n) (hij : i < j) (x : IdempotentCorner Φ R h hh) :
    cornerEmbed (hh := hh) (strictUnit i j hij x) = strictUnit i j hij x.val := by
  ext r s
  simp only [cornerEmbed_apply, coe_strictUnit, Matrix.single_apply]
  split_ifs <;> rfl

private theorem smul_cornerEmbed {h : Φ} (hh : IsIdempotentElem h)
    (X : upperTriangularAlg Φ n (IdempotentCorner Φ R h hh)) :
    h • cornerEmbed (hh := hh) X = cornerEmbed (hh := hh) X := by
  ext i j
  rw [Subalgebra.coe_smul, Matrix.smul_apply, Algebra.smul_def, cornerEmbed_apply,
    ((X : Matrix (Fin n) (Fin n) (IdempotentCorner Φ R h hh)) i j).mul_val]

/-- Lie algebra homomorphism induced by `cornerEmbed`. -/
def cornerEmbedLieHom {h : Φ} (hh : IsIdempotentElem h) :
    upperTriangularAlg Φ n (IdempotentCorner Φ R h hh) →ₗ⁅Φ⁆
      upperTriangularAlg Φ n R where
  toLinearMap :=
    { toFun := cornerEmbed (hh := hh)
      map_add' := fun X Y ↦ map_add (cornerEmbed (hh := hh)) X Y
      map_smul' := fun c X ↦ map_smul (cornerEmbed (hh := hh)) c X }
  map_lie' {X Y} := by
    change cornerEmbed (hh := hh) (X * Y - Y * X) =
      cornerEmbed (hh := hh) X * cornerEmbed (hh := hh) Y -
        cornerEmbed (hh := hh) Y * cornerEmbed (hh := hh) X
    rw [map_sub, map_mul, map_mul]

/-- Lie algebra homomorphism induced by `cornerProject`. -/
def cornerProjectLieHom {h : Φ} (hh : IsIdempotentElem h) :
    upperTriangularAlg Φ n S →ₗ⁅Φ⁆
      upperTriangularAlg Φ n (IdempotentCorner Φ S h hh) where
  toLinearMap :=
    { toFun := cornerProject (hh := hh)
      map_add' := fun A B ↦ map_add (cornerProject (hh := hh)) A B
      map_smul' := fun c A ↦ map_smul (cornerProject (hh := hh)) c A }
  map_lie' {A B} := by
    change cornerProject (hh := hh) (A * B - B * A) =
      cornerProject (hh := hh) A * cornerProject (hh := hh) B -
        cornerProject (hh := hh) B * cornerProject (hh := hh) A
    rw [map_sub, map_mul, map_mul]

/-- Descent of `mkLie ∘ cornerProject` to `LieQuotient Φ n S`. -/
def projLieQuotient {h : Φ} (hh : IsIdempotentElem h) :
    LieQuotient Φ n S →ₗ⁅Φ⁆ LieQuotient Φ n (IdempotentCorner Φ S h hh) :=
  LieIdeal.liftQ (scalarCenterIdeal Φ n S)
    ((mkLie (Φ := Φ) (n := n) (R := IdempotentCorner Φ S h hh)).comp
      (cornerProjectLieHom hh))
    (by
      intro M hM
      rcases hM with ⟨c, rfl⟩
      change mkLie (cornerProject (hh := hh)
        (algebraMap Φ (upperTriangularAlg Φ n S) c)) = 0
      rw [mkLie_eq_zero_iff]
      refine ⟨c, ?_⟩
      ext i j
      by_cases hij : i = j
      · subst hij
        simp [Algebra.algebraMap_eq_smul_one]
      · simp [Algebra.algebraMap_eq_smul_one, hij])

private theorem projLieQuotient_mkLie {h : Φ} (hh : IsIdempotentElem h)
    (M : upperTriangularAlg Φ n S) :
    projLieQuotient hh (mkLie M) = mkLie (cornerProject (hh := hh) M) :=
  LieIdeal.liftQ_apply _ _ _ M

/-- Transport of a Lie quotient equivalence `φ` to the `h`-corner quotient. -/
def transportLieQuotientHom (φ : LieQuotient Φ n R ≃ₗ⁅Φ⁆ LieQuotient Φ n S)
    {h : Φ} (hh : IsIdempotentElem h) :
    LieQuotient Φ n (IdempotentCorner Φ R h hh) →ₗ⁅Φ⁆
      LieQuotient Φ n (IdempotentCorner Φ S h hh) :=
  LieIdeal.liftQ (scalarCenterIdeal Φ n (IdempotentCorner Φ R h hh))
    ((projLieQuotient hh).comp
      (φ.toLieHom.comp
        ((mkLie (Φ := Φ) (n := n) (R := R)).comp (cornerEmbedLieHom hh))))
    (by
      intro X hX
      rcases hX with ⟨c, rfl⟩
      change projLieQuotient hh (φ (mkLie (cornerEmbed (hh := hh)
        (algebraMap Φ (upperTriangularAlg Φ n (IdempotentCorner Φ R h hh)) c)))) = 0
      have hcenter :
          cornerEmbed (hh := hh)
            (algebraMap Φ (upperTriangularAlg Φ n (IdempotentCorner Φ R h hh)) c) ∈
            scalarCenterIdeal Φ n R := by
        refine ⟨c * h, ?_⟩
        ext i j
        rw [cornerEmbed_apply, Subalgebra.coe_algebraMap, Subalgebra.coe_algebraMap,
          Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
          Matrix.smul_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.one_apply]
        by_cases hij : i = j <;> simp [hij, Algebra.smul_def]
      rw [mkLie_eq_zero_iff.mpr hcenter, map_zero, map_zero])

private theorem transportLieQuotientHom_mkLie
    (φ : LieQuotient Φ n R ≃ₗ⁅Φ⁆ LieQuotient Φ n S)
    {h : Φ} (hh : IsIdempotentElem h)
    (X : upperTriangularAlg Φ n (IdempotentCorner Φ R h hh)) :
    transportLieQuotientHom φ hh (mkLie X) =
      projLieQuotient hh (φ (mkLie (cornerEmbed (hh := hh) X))) :=
  LieIdeal.liftQ_apply _ _ _ X

/-- A $\Phi$-Lie algebra isomorphism $\varphi : T(R)^{(-)}/(\Phi I_R) \simeqₗ[\Phi]
T(S)^{(-)}/(\Phi I_S)$ restricts via $\Phi$-linearity to a $\Phi$-Lie algebra isomorphism on
each idempotent Peirce corner $T(hR)^{(-)}/(\Phi I_{hR}) \simeqₗ[\Phi]
T(hS)^{(-)}/(\Phi I_{hS})$. -/
def cornerLieQuotientEquiv (φ : LieQuotient Φ n R ≃ₗ⁅Φ⁆ LieQuotient Φ n S)
    {h : Φ} (hh : IsIdempotentElem h) :
    LieQuotient Φ n (IdempotentCorner Φ R h hh) ≃ₗ⁅Φ⁆
      LieQuotient Φ n (IdempotentCorner Φ S h hh) where
  toLieHom := transportLieQuotientHom φ hh
  invFun := transportLieQuotientHom φ.symm hh
  left_inv q := by
    induction q using Submodule.Quotient.induction_on with
    | H X =>
      change transportLieQuotientHom φ.symm hh (transportLieQuotientHom φ hh (mkLie X)) = mkLie X
      rw [transportLieQuotientHom_mkLie]
      obtain ⟨M', hM'⟩ : ∃ M' : upperTriangularAlg Φ n S,
          mkLie M' = φ (mkLie (cornerEmbed (hh := hh) X)) := by
        induction φ (mkLie (cornerEmbed (hh := hh) X)) using Submodule.Quotient.induction_on with
        | H M' => exact ⟨M', rfl⟩
      rw [← hM', projLieQuotient_mkLie, transportLieQuotientHom_mkLie]
      have heqM' :
          mkLie (cornerEmbed (hh := hh) (cornerProject (hh := hh) M')) =
            φ (mkLie (cornerEmbed (hh := hh) X)) := by
        rw [cornerEmbed_cornerProject_eq_smul, map_smul, hM', ← map_smul, ← map_smul,
          smul_cornerEmbed hh X]
      rw [heqM', LieEquiv.symm_apply_apply, projLieQuotient_mkLie]
      exact congrArg mkLie (cornerProject_cornerEmbed X)
  right_inv q := by
    induction q using Submodule.Quotient.induction_on with
    | H Y =>
      change transportLieQuotientHom φ hh (transportLieQuotientHom φ.symm hh (mkLie Y)) = mkLie Y
      rw [transportLieQuotientHom_mkLie]
      obtain ⟨M', hM'⟩ : ∃ M' : upperTriangularAlg Φ n R,
          mkLie M' = φ.symm (mkLie (cornerEmbed (hh := hh) Y)) := by
        induction φ.symm (mkLie (cornerEmbed (hh := hh) Y))
          using Submodule.Quotient.induction_on with
        | H M' => exact ⟨M', rfl⟩
      rw [← hM', projLieQuotient_mkLie, transportLieQuotientHom_mkLie]
      have heqM' :
          mkLie (cornerEmbed (hh := hh) (cornerProject (hh := hh) M')) =
            φ.symm (mkLie (cornerEmbed (hh := hh) Y)) := by
        rw [cornerEmbed_cornerProject_eq_smul, map_smul, hM', ← map_smul, ← map_smul,
          smul_cornerEmbed hh Y]
      rw [heqM', LieEquiv.apply_symm_apply, projLieQuotient_mkLie]
      exact congrArg mkLie (cornerProject_cornerEmbed Y)

/-- If `φ (mkLie (cornerEmbed X)) = mkLie (cornerEmbed Y)`, then
`cornerLieQuotientEquiv φ hh (mkLie X) = mkLie Y`. -/
theorem cornerLieQuotientEquiv_mkLie_of_eq (φ : LieQuotient Φ n R ≃ₗ⁅Φ⁆ LieQuotient Φ n S)
    {h : Φ} (hh : IsIdempotentElem h)
    {X : upperTriangularAlg Φ n (IdempotentCorner Φ R h hh)}
    {Y : upperTriangularAlg Φ n (IdempotentCorner Φ S h hh)}
    (hXY : φ (mkLie (cornerEmbed (hh := hh) X)) = mkLie (cornerEmbed (hh := hh) Y)) :
    cornerLieQuotientEquiv φ hh (mkLie X) = mkLie Y := by
  change transportLieQuotientHom φ hh (mkLie X) = mkLie Y
  rw [transportLieQuotientHom_mkLie, hXY, projLieQuotient_mkLie]
  exact congrArg mkLie (cornerProject_cornerEmbed Y)

/-- A $\Phi$-linear Jordan equivalence $\varphi : T(R) \simeq T(S)$ restricts to a $\Phi$-linear
Jordan equivalence on each idempotent Peirce corner $T(hR) \simeq T(hS)$ compatible with
`cornerEmbed`. -/
def cornerJordanEquiv (φ : upperTriangularAlg Φ n R ≃ upperTriangularAlg Φ n S)
    (hφ : IsJordanHom Φ φ) (hφ_symm : IsJordanHom Φ φ.symm)
    {h : Φ} (hh : IsIdempotentElem h) :
    upperTriangularAlg Φ n (IdempotentCorner Φ R h hh) ≃
      upperTriangularAlg Φ n (IdempotentCorner Φ S h hh) where
  toFun X := cornerProject (hh := hh) (φ (cornerEmbed (hh := hh) X))
  invFun Y := cornerProject (hh := hh) (φ.symm (cornerEmbed (hh := hh) Y))
  left_inv X := by
    dsimp only
    rw [cornerEmbed_cornerProject_eq_smul, ← hφ.map_smul, smul_cornerEmbed hh X,
      Equiv.symm_apply_apply, cornerProject_cornerEmbed]
  right_inv Y := by
    dsimp only
    rw [cornerEmbed_cornerProject_eq_smul, ← hφ_symm.map_smul, smul_cornerEmbed hh Y,
      Equiv.apply_symm_apply, cornerProject_cornerEmbed]

@[simp]
theorem cornerEmbed_cornerJordanEquiv
    (φ : upperTriangularAlg Φ n R ≃ upperTriangularAlg Φ n S)
    (hφ : IsJordanHom Φ φ) (hφ_symm : IsJordanHom Φ φ.symm)
    {h : Φ} (hh : IsIdempotentElem h)
    (X : upperTriangularAlg Φ n (IdempotentCorner Φ R h hh)) :
    cornerEmbed (hh := hh) (cornerJordanEquiv φ hφ hφ_symm hh X) =
      φ (cornerEmbed (hh := hh) X) := by
  change cornerEmbed (hh := hh) (cornerProject (hh := hh) (φ (cornerEmbed (hh := hh) X))) =
    φ (cornerEmbed (hh := hh) X)
  rw [cornerEmbed_cornerProject_eq_smul, ← hφ.map_smul, smul_cornerEmbed hh X]

theorem cornerJordanEquiv_isJordanHom
    (φ : upperTriangularAlg Φ n R ≃ upperTriangularAlg Φ n S)
    (hφ : IsJordanHom Φ φ) (hφ_symm : IsJordanHom Φ φ.symm)
    {h : Φ} (hh : IsIdempotentElem h) :
    IsJordanHom Φ (cornerJordanEquiv φ hφ hφ_symm hh) where
  linear :=
    { map_add := fun X Y ↦ cornerEmbed_injective (by
        rw [cornerEmbed_cornerJordanEquiv, map_add, hφ.map_add,
          ← cornerEmbed_cornerJordanEquiv, ← cornerEmbed_cornerJordanEquiv, map_add])
      map_smul := fun c X ↦ cornerEmbed_injective (by
        rw [cornerEmbed_cornerJordanEquiv, map_smul, hφ.map_smul,
          ← cornerEmbed_cornerJordanEquiv, map_smul]) }
  map_sq X := cornerEmbed_injective (by
    rw [cornerEmbed_cornerJordanEquiv, map_mul, hφ.map_sq,
      ← cornerEmbed_cornerJordanEquiv, map_mul])
  map_triple X Y := cornerEmbed_injective (by
    rw [cornerEmbed_cornerJordanEquiv, map_mul (cornerEmbed (hh := hh)) (X * Y) X,
      map_mul (cornerEmbed (hh := hh)) X Y, hφ.map_triple,
      ← cornerEmbed_cornerJordanEquiv, ← cornerEmbed_cornerJordanEquiv,
      map_mul (cornerEmbed (hh := hh)), map_mul (cornerEmbed (hh := hh))])

end CornerTransport

end Papers.arxiv_2607_06418
