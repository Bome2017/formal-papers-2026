module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tung T. Nguyen, Nguyen Duy Tân, Enrique
   Treviño, "Supercharacter theory and applications to Ramanujan sums over a finite Frobenius
   ring", arXiv:2609.30407, https://arxiv.org/abs/2609.30407. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_30407.RamanujanOrthogonality
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# The Ramanujan Matrix, Its Determinant, and a Frobenius Ring Criterion

This module formalizes Section 3 (, lines 589–654) of `arXiv:2609.30407v1`:
1. The Ramanujan matrix $C_R = [c(x_j, R / \mathrm{Ann}_R(x_i))]_{1 \le i,j \le \tau(R)}$,
   defined for any finite commutative ring $R$ independently of the choice of orbit
   representatives $\{x_1, \dots, x_{\tau(R)}\}$ of $R^\times \backslash R$.
2. Theorem `thm:table-ramanujan`: for a finite commutative Frobenius ring $R$, the supercharacter
   table $S$ associated to $R^\times$ coincides with $C_R$.
3. Theorem `thm:determinant`: $|\det(C_R)| = |R|^{\tau(R)/2}$ for every finite commutative
   Frobenius ring $R$.
4. Kronecker product factorization $C_{R_1 \times R_2} \sim C_{R_1} \otimes C_{R_2}$ and
   $\det(C_{R_1 \times R_2}) = \det(C_{R_1})^{\tau(R_2)}\det(C_{R_2})^{\tau(R_1)}$
   (`\eqref{eq:product}`).
5. Section 3 Criterion Theorem: for any finite commutative ring $R$,
   $\det(C_R) \neq 0 \iff R \text{ is Frobenius}$.

## Main declarations

* `Papers.arxiv_2609_30407.ramanujanMatrixEntry`,
  `Papers.arxiv_2609_30407.ramanujanMatrix`,
  `Papers.arxiv_2609_30407.canonicalRamanujanMatrix`: the Ramanujan matrix $C_R$ and its
  independence of orbit representatives.
* `Papers.arxiv_2609_30407.ramanujanMatrixEntry_eq_ringRamanujanSum_quotient`:
  equation `\eqref{eq:ramanujan_def}`,
  $C_{R, i, j} = c(x_j, R / \mathrm{Ann}_R(x_i))$.
* `Papers.arxiv_2609_30407.supercharacterTable_eq_ramanujanMatrix`: Theorem `thm:table-ramanujan`,
  $S = C_R$.
* `Papers.arxiv_2609_30407.norm_det_ramanujanMatrix_of_isFrobeniusRing`:
  Theorem `thm:determinant`, $|\det(C_R)| = |R|^{\tau(R)/2}$.
* `Papers.arxiv_2609_30407.det_ramanujanMatrix_prod`: Kronecker product determinant formula
  `\eqref{eq:product}`.
* `Papers.arxiv_2609_30407.det_ramanujanMatrix_ne_zero_iff_isFrobeniusRing`: Section 3
  Frobenius criterion $\det(C_R) \neq 0 \iff \mathrm{IsFrobeniusRing}(R)$.

## Source correspondence

`arXiv:2609.30407v1`, Section 3 (lines 589–654 of `main_arxiv.tex`):
*  (line 593) & `\eqref{eq:ramanujan_def}` (line 597):
  `ramanujanMatrixEntry`, `ramanujanMatrixEntry_eq_ringRamanujanSum_quotient`, `ramanujanMatrix`,
  `ramanujanMatrix_independent_of_reps`, `supercharacterTable_eq_ramanujanMatrix`.
*  (line 615): `norm_det_ramanujanMatrix_of_isFrobeniusRing`.
* `\eqref{eq:product}` (line 645): `unitSuperclassesProdEquiv`, `numUnitOrbits_prod`,
  `det_ramanujanMatrix_prod`.
* Section 3 Criterion Theorem (line 634): `det_ramanujanMatrix_ne_zero_iff_isFrobeniusRing`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_30407

open scoped Kronecker

/-! ### The Ramanujan Matrix `C_R` and Quotient Identity (`\eqref{eq:ramanujan_def}`) -/

section RamanujanMatrixDef

/-- The `(x, y)` entry formula
`(φ(R ⧸ Ann_R(x)) / φ(R ⧸ Ann_R(x * y))) * μ(R ⧸ Ann_R(x * y))`
for any two elements `x, y` of a finite commutative ring `R`. -/
noncomputable def ramanujanMatrixEntry (R : Type*) [CommRing R] [Finite R] (x y : R) : ℤ :=
  let I : Ideal R := (Ideal.span ({x} : Set R)).annihilator
  let J : Ideal R := (Ideal.span ({x * y} : Set R)).annihilator
  have : Finite (R ⧸ I) := Finite.of_surjective _ Ideal.Quotient.mk_surjective
  have : Finite (R ⧸ J) := Finite.of_surjective _ Ideal.Quotient.mk_surjective
  ((ringTotient (R ⧸ I) / ringTotient (R ⧸ J) : ℕ) : ℤ) * ringMobius (R ⧸ J)

/-- Definitional formula for `ramanujanMatrixEntry`. -/
theorem ramanujanMatrixEntry_def (R : Type*) [CommRing R] [Finite R] (x y : R) :
    ramanujanMatrixEntry R x y =
      let I : Ideal R := (Ideal.span ({x} : Set R)).annihilator
      let J : Ideal R := (Ideal.span ({x * y} : Set R)).annihilator
      have : Finite (R ⧸ I) := Finite.of_surjective _ Ideal.Quotient.mk_surjective
      have : Finite (R ⧸ J) := Finite.of_surjective _ Ideal.Quotient.mk_surjective
      ((ringTotient (R ⧸ I) / ringTotient (R ⧸ J) : ℕ) : ℤ) * ringMobius (R ⧸ J) :=
  (rfl)

/-- **Equation `\eqref{eq:ramanujan_def}`**: for any finite commutative ring `R` and `x, y : R`,
`ramanujanMatrixEntry R x y = c(y, R ⧸ Ann_R(x))`. -/
theorem ramanujanMatrixEntry_eq_ringRamanujanSum_quotient (R : Type*) [CommRing R] [Finite R]
    (x y : R) :
    let I : Ideal R := (Ideal.span ({x} : Set R)).annihilator
    have : Finite (R ⧸ I) := Finite.of_surjective _ Ideal.Quotient.mk_surjective
    ramanujanMatrixEntry R x y = ringRamanujanSum (R ⧸ I) (Ideal.Quotient.mk I y) := by
  dsimp only
  let I : Ideal R := (Ideal.span ({x} : Set R)).annihilator
  let J : Ideal R := (Ideal.span ({x * y} : Set R)).annihilator
  have : Finite (R ⧸ I) := Finite.of_surjective _ Ideal.Quotient.mk_surjective
  have : Finite (R ⧸ J) := Finite.of_surjective _ Ideal.Quotient.mk_surjective
  let K : Ideal (R ⧸ I) := (Ideal.span ({Ideal.Quotient.mk I y} : Set (R ⧸ I))).annihilator
  have : Finite ((R ⧸ I) ⧸ K) := Finite.of_surjective _ Ideal.Quotient.mk_surjective
  let π : R →+* (R ⧸ I) ⧸ K := (Ideal.Quotient.mk K).comp (Ideal.Quotient.mk I)
  have hker : RingHom.ker π = J := by
    ext r
    simp only [π, RingHom.mem_ker, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem, K, J, I,
      Submodule.mem_annihilator_span_singleton, smul_eq_mul]
    change Ideal.Quotient.mk I r * Ideal.Quotient.mk I y = 0 ↔ r * (x * y) = 0
    rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem, Submodule.mem_annihilator_span_singleton,
      smul_eq_mul]
    exact ⟨fun h ↦ by linear_combination h, fun h ↦ by linear_combination h⟩
  have hsurj : Function.Surjective π :=
    Ideal.Quotient.mk_surjective.comp Ideal.Quotient.mk_surjective
  let e : R ⧸ J ≃+* (R ⧸ I) ⧸ K :=
    (Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hsurj)
  rw [ramanujanMatrixEntry_def, ringRamanujanSum_def]
  dsimp only
  rw [ringEquiv_ringTotient e, ringEquiv_ringMobius e]

/-- `ramanujanMatrixEntry R x y` depends only on the associate classes of `x` and `y`. -/
theorem ramanujanMatrixEntry_congr_associated {R : Type*} [CommRing R] [Finite R]
    {x x' y y' : R} (hx : Associated x x') (hy : Associated y y') :
    ramanujanMatrixEntry R x y = ramanujanMatrixEntry R x' y' := by
  have hxy : Associated (x * y) (x' * y') := Associated.mul_mul hx hy
  rw [ramanujanMatrixEntry_def, ramanujanMatrixEntry_def]
  dsimp only
  have hI : (Ideal.span ({x} : Set R)).annihilator = (Ideal.span ({x'} : Set R)).annihilator := by
    rw [associated_iff_span_singleton_eq.mp hx]
  have hJ : (Ideal.span ({x * y} : Set R)).annihilator =
      (Ideal.span ({x' * y'} : Set R)).annihilator := by
    rw [associated_iff_span_singleton_eq.mp hxy]
  let eI : (R ⧸ (Ideal.span ({x} : Set R)).annihilator) ≃+*
      (R ⧸ (Ideal.span ({x'} : Set R)).annihilator) := Ideal.quotEquivOfEq hI
  let eJ : (R ⧸ (Ideal.span ({x * y} : Set R)).annihilator) ≃+*
      (R ⧸ (Ideal.span ({x' * y'} : Set R)).annihilator) := Ideal.quotEquivOfEq hJ
  have : Finite (R ⧸ (Ideal.span ({x} : Set R)).annihilator) :=
    Finite.of_surjective _ Ideal.Quotient.mk_surjective
  have : Finite (R ⧸ (Ideal.span ({x'} : Set R)).annihilator) :=
    Finite.of_surjective _ Ideal.Quotient.mk_surjective
  have : Finite (R ⧸ (Ideal.span ({x * y} : Set R)).annihilator) :=
    Finite.of_surjective _ Ideal.Quotient.mk_surjective
  have : Finite (R ⧸ (Ideal.span ({x' * y'} : Set R)).annihilator) :=
    Finite.of_surjective _ Ideal.Quotient.mk_surjective
  rw [ringEquiv_ringTotient eI, ringEquiv_ringTotient eJ, ringEquiv_ringMobius eJ]

/-- Ring equivalences preserve `ramanujanMatrixEntry`. -/
theorem ringEquiv_ramanujanMatrixEntry {R S : Type*} [CommRing R] [Finite R]
    [CommRing S] [Finite S] (e : R ≃+* S) (x y : R) :
    ramanujanMatrixEntry R x y = ramanujanMatrixEntry S (e x) (e y) := by
  rw [ramanujanMatrixEntry_def, ramanujanMatrixEntry_def]
  dsimp only
  let I : Ideal R := (Ideal.span ({x} : Set R)).annihilator
  let I' : Ideal S := (Ideal.span ({e x} : Set S)).annihilator
  let J : Ideal R := (Ideal.span ({x * y} : Set R)).annihilator
  let J' : Ideal S := (Ideal.span ({e x * e y} : Set S)).annihilator
  have hII' : Ideal.map e.toRingHom I = I' := by
    ext z
    rw [Ideal.mem_map_iff_of_surjective e.toRingHom e.surjective]
    simp only [I, I', Submodule.mem_annihilator_span_singleton, smul_eq_mul,
      RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]
    refine ⟨?_, fun hz ↦ ⟨e.symm z, ?_, e.apply_symm_apply z⟩⟩
    · rintro ⟨w, hw, rfl⟩
      rw [← map_mul, hw, map_zero]
    · apply e.injective
      rw [map_mul, e.apply_symm_apply, hz, map_zero]
  have hJJ' : Ideal.map e.toRingHom J = J' := by
    ext z
    rw [Ideal.mem_map_iff_of_surjective e.toRingHom e.surjective]
    simp only [J, J', Submodule.mem_annihilator_span_singleton, smul_eq_mul,
      RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]
    refine ⟨?_, fun hz ↦ ⟨e.symm z, ?_, e.apply_symm_apply z⟩⟩
    · rintro ⟨w, hw, rfl⟩
      rw [← map_mul, ← map_mul, hw, map_zero]
    · apply e.injective
      rw [map_mul, map_mul, e.apply_symm_apply, hz, map_zero]
  let eI : R ⧸ I ≃+* S ⧸ I' := Ideal.quotientEquiv I I' e hII'.symm
  let eJ : R ⧸ J ≃+* S ⧸ J' := Ideal.quotientEquiv J J' e hJJ'.symm
  have : Finite (R ⧸ I) := Finite.of_surjective _ Ideal.Quotient.mk_surjective
  have : Finite (S ⧸ I') := Finite.of_surjective _ Ideal.Quotient.mk_surjective
  have : Finite (R ⧸ J) := Finite.of_surjective _ Ideal.Quotient.mk_surjective
  have : Finite (S ⧸ J') := Finite.of_surjective _ Ideal.Quotient.mk_surjective
  rw [ringEquiv_ringTotient eI, ringEquiv_ringTotient eJ, ringEquiv_ringMobius eJ]

/-- Multiplicativity of `ramanujanMatrixEntry` over binary products:
`ramanujanMatrixEntry (R₁ × R₂) (x₁, x₂) (y₁, y₂) =
  ramanujanMatrixEntry R₁ x₁ y₁ * ramanujanMatrixEntry R₂ x₂ y₂`. -/
theorem ramanujanMatrixEntry_prod (R₁ R₂ : Type*) [CommRing R₁] [Finite R₁]
    [CommRing R₂] [Finite R₂] (x₁ y₁ : R₁) (x₂ y₂ : R₂) :
    ramanujanMatrixEntry (R₁ × R₂) (x₁, x₂) (y₁, y₂) =
      ramanujanMatrixEntry R₁ x₁ y₁ * ramanujanMatrixEntry R₂ x₂ y₂ := by
  let I₁ : Ideal R₁ := (Ideal.span ({x₁} : Set R₁)).annihilator
  let I₂ : Ideal R₂ := (Ideal.span ({x₂} : Set R₂)).annihilator
  let I : Ideal (R₁ × R₂) := (Ideal.span ({(x₁, x₂)} : Set (R₁ × R₂))).annihilator
  have : Finite (R₁ ⧸ I₁) := Finite.of_surjective _ Ideal.Quotient.mk_surjective
  have : Finite (R₂ ⧸ I₂) := Finite.of_surjective _ Ideal.Quotient.mk_surjective
  have : Finite ((R₁ × R₂) ⧸ I) := Finite.of_surjective _ Ideal.Quotient.mk_surjective
  have hI : I = I₁.prod I₂ := by
    ext ⟨a, b⟩
    simp only [I, I₁, I₂, Submodule.mem_annihilator_span_singleton, Ideal.mem_prod, smul_eq_mul,
      Prod.mk_mul_mk, Prod.mk_eq_zero]
  let φ : R₁ × R₂ →+* (R₁ ⧸ I₁) × (R₂ ⧸ I₂) :=
    RingHom.prodMap (Ideal.Quotient.mk I₁) (Ideal.Quotient.mk I₂)
  have hker : RingHom.ker φ = I := by
    ext ⟨a, b⟩
    simp [φ, hI, Ideal.mem_prod]
  have hsurj : Function.Surjective φ :=
    Prod.map_surjective.mpr ⟨Ideal.Quotient.mk_surjective, Ideal.Quotient.mk_surjective⟩
  let e : (R₁ × R₂) ⧸ I ≃+* (R₁ ⧸ I₁) × (R₂ ⧸ I₂) :=
    (Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hsurj)
  have h1 := ramanujanMatrixEntry_eq_ringRamanujanSum_quotient (R₁ × R₂) (x₁, x₂) (y₁, y₂)
  have h2 := ramanujanMatrixEntry_eq_ringRamanujanSum_quotient R₁ x₁ y₁
  have h3 := ramanujanMatrixEntry_eq_ringRamanujanSum_quotient R₂ x₂ y₂
  dsimp only at h1 h2 h3
  rw [h1, h2, h3]
  have heq : ringRamanujanSum ((R₁ × R₂) ⧸ I) (Ideal.Quotient.mk I (y₁, y₂)) =
      ringRamanujanSum ((R₁ ⧸ I₁) × (R₂ ⧸ I₂)) (e (Ideal.Quotient.mk I (y₁, y₂))) := by
    rw [ringRamanujanSum_def, ringRamanujanSum_def]
    dsimp only
    let A : Ideal ((R₁ × R₂) ⧸ I) :=
      (Ideal.span ({Ideal.Quotient.mk I (y₁, y₂)} : Set ((R₁ × R₂) ⧸ I))).annihilator
    let B : Ideal ((R₁ ⧸ I₁) × (R₂ ⧸ I₂)) :=
      (Ideal.span ({e (Ideal.Quotient.mk I (y₁, y₂))} :
        Set ((R₁ ⧸ I₁) × (R₂ ⧸ I₂)))).annihilator
    have hAB : Ideal.map e.toRingHom A = B := by
      ext z
      rw [Ideal.mem_map_iff_of_surjective e.toRingHom e.surjective]
      simp only [A, B, Submodule.mem_annihilator_span_singleton, smul_eq_mul,
        RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]
      refine ⟨?_, fun hz ↦ ⟨e.symm z, ?_, e.apply_symm_apply z⟩⟩
      · rintro ⟨w, hw, rfl⟩
        rw [← map_mul, hw, map_zero]
      · apply e.injective
        rw [map_mul, e.apply_symm_apply, hz, map_zero]
    let e' : ((R₁ × R₂) ⧸ I) ⧸ A ≃+* ((R₁ ⧸ I₁) × (R₂ ⧸ I₂)) ⧸ B :=
      Ideal.quotientEquiv A B e hAB.symm
    have : Finite (((R₁ × R₂) ⧸ I) ⧸ A) := Finite.of_surjective _ Ideal.Quotient.mk_surjective
    have : Finite (((R₁ ⧸ I₁) × (R₂ ⧸ I₂)) ⧸ B) :=
      Finite.of_surjective _ Ideal.Quotient.mk_surjective
    rw [ringEquiv_ringTotient e, ringEquiv_ringTotient e', ringEquiv_ringMobius e']
  have hey : e (Ideal.Quotient.mk I (y₁, y₂)) =
      (Ideal.Quotient.mk I₁ y₁, Ideal.Quotient.mk I₂ y₂) := by
    simp [e, φ]
  rw [heq, hey, ringRamanujanSum_prod]

/-- The **Ramanujan matrix** `C_R` of a finite commutative ring `R` with respect to a choice of
orbit representatives `x : unitSuperclasses R → R`:
`C_R (K, L) = ramanujanMatrixEntry R (x K) (x L)`. -/
@[expose] noncomputable def ramanujanMatrix (R : Type*) [CommRing R] [Finite R]
    (x : unitSuperclasses R → R) :
    Matrix (unitSuperclasses R) (unitSuperclasses R) ℤ :=
  Matrix.of fun K L ↦ ramanujanMatrixEntry R (x K) (x L)

/-- Entry evaluation for `ramanujanMatrix`. -/
@[simp]
theorem ramanujanMatrix_apply (R : Type*) [CommRing R] [Finite R]
    (x : unitSuperclasses R → R) (K L : unitSuperclasses R) :
    ramanujanMatrix R x K L = ramanujanMatrixEntry R (x K) (x L) :=
  rfl

/-- `ramanujanMatrix R x` is independent of the choice of representatives `x K ∈ K`. -/
theorem ramanujanMatrix_independent_of_reps {R : Type*} [CommRing R] [Finite R]
    {x y : unitSuperclasses R → R}
    (hx : ∀ K : unitSuperclasses R, x K ∈ K.1)
    (hy : ∀ K : unitSuperclasses R, y K ∈ K.1) :
    ramanujanMatrix R x = ramanujanMatrix R y := by
  have hassoc : ∀ K : unitSuperclasses R, Associated (x K) (y K) := by
    intro K
    obtain ⟨_, _, huniq⟩ := (isPartition_unitSuperclasses R).2 (x K)
    have hKx : MulAction.orbit Rˣ (x K) = K.1 :=
      (huniq (MulAction.orbit Rˣ (x K))
        ⟨orbit_mem_unitSuperclasses R (x K), MulAction.mem_orbit_self (x K)⟩).trans
        (huniq K.1 ⟨K.2, hx K⟩).symm
    have hy_orb : y K ∈ MulAction.orbit Rˣ (x K) := hKx.symm ▸ hy K
    obtain ⟨u, hu⟩ := MulAction.mem_orbit_iff.mp hy_orb
    rw [Units.smul_def, smul_eq_mul] at hu
    exact ⟨u, by rw [mul_comm, hu]⟩
  ext K L
  exact ramanujanMatrixEntry_congr_associated (hassoc K) (hassoc L)

/-- Canonical representative section `K ↦ K.choose` for `unitSuperclasses R`. -/
noncomputable def canonicalUnitOrbitRep (R : Type*) [CommRing R] (K : unitSuperclasses R) : R :=
  (Setoid.nonempty_of_mem_partition (isPartition_unitSuperclasses R) K.2).choose

/-- `canonicalUnitOrbitRep R K ∈ K.1`. -/
theorem canonicalUnitOrbitRep_mem (R : Type*) [CommRing R] (K : unitSuperclasses R) :
    canonicalUnitOrbitRep R K ∈ K.1 :=
  (Setoid.nonempty_of_mem_partition (isPartition_unitSuperclasses R) K.2).choose_spec

/-- Canonical representative-free Ramanujan matrix `C_R`. -/
@[expose] noncomputable def canonicalRamanujanMatrix (R : Type*) [CommRing R] [Finite R] :
    Matrix (unitSuperclasses R) (unitSuperclasses R) ℤ :=
  ramanujanMatrix R (canonicalUnitOrbitRep R)

/-- Every valid representative section `x` (`∀ K, x K ∈ K.1`) produces
`canonicalRamanujanMatrix R`. -/
theorem ramanujanMatrix_eq_canonical {R : Type*} [CommRing R] [Finite R]
    {x : unitSuperclasses R → R} (hx : ∀ K : unitSuperclasses R, x K ∈ K.1) :
    ramanujanMatrix R x = canonicalRamanujanMatrix R :=
  ramanujanMatrix_independent_of_reps hx (canonicalUnitOrbitRep_mem R)

end RamanujanMatrixDef

/-! ### Supercharacter Table Identity (`thm:table-ramanujan`) and Determinant (`thm:determinant`) -/

section TableAndDeterminant

/-- **Theorem `thm:table-ramanujan`**: for a finite commutative Frobenius ring `R` with
non-degenerate linear functional `ψ : R →ₗ[ZMod n] ZMod n`, the supercharacter table `S`
associated with `(𝒦, 𝒳)` equals `C_R`:
`S (X_K, L) = C_R (K, L)` for every choice of representatives `x : unitSuperclasses R → R`. -/
theorem supercharacterTable_eq_ramanujanMatrix {n : ℕ} [NeZero n] {R : Type*} [CommRing R]
    [Finite R] [Algebra (ZMod n) R] {ψ : R →ₗ[ZMod n] ZMod n} (hψ : IsNondegFunctional ψ)
    {x : unitSuperclasses R → R} (hx : ∀ C : unitSuperclasses R, x C ∈ C.1)
    (K L : (unitSupercharacterTheory hψ).superclasses) :
    let T := unitSupercharacterTheory hψ
    let X_K : T.supercharBlocks :=
      ⟨(frobTwistChar ψ) '' K.1,
        by
          have hK : K.1 ∈ unitSuperclasses R :=
            Eq.mp (congrArg (K.1 ∈ ·) (unitSupercharacterTheory_superclasses hψ)) K.2
          have horb : MulAction.orbit Rˣ (x ⟨K.1, hK⟩) = K.1 := by
            obtain ⟨_, _, huniq⟩ := T.isPartition_superclasses.2 (x ⟨K.1, hK⟩)
            have horb_mem : MulAction.orbit Rˣ (x ⟨K.1, hK⟩) ∈ T.superclasses :=
              Eq.mpr (congrArg (MulAction.orbit Rˣ (x ⟨K.1, hK⟩) ∈ ·)
                (unitSupercharacterTheory_superclasses hψ)) (orbit_mem_unitSuperclasses R _)
            exact (huniq (MulAction.orbit Rˣ _) ⟨horb_mem, MulAction.mem_orbit_self _⟩).trans
              (huniq K.1 ⟨K.2, hx ⟨K.1, hK⟩⟩).symm
          rw [← horb]
          exact Eq.mpr
            (congrArg ((frobTwistChar ψ) '' MulAction.orbit Rˣ (x ⟨K.1, hK⟩) ∈ ·)
              (unitSupercharacterTheory_supercharBlocks hψ))
            (image_orbit_mem_unitSupercharBlocks ψ _)⟩
    T.table X_K L =
      (ramanujanMatrix R x
        ⟨K.1, Eq.mp (congrArg (K.1 ∈ ·) (unitSupercharacterTheory_superclasses hψ)) K.2⟩
        ⟨L.1, Eq.mp (congrArg (L.1 ∈ ·) (unitSupercharacterTheory_superclasses hψ)) L.2⟩ : ℂ) := by
  classical
  dsimp only
  let T := unitSupercharacterTheory hψ
  let K' : unitSuperclasses R :=
    ⟨K.1, Eq.mp (congrArg (K.1 ∈ ·) (unitSupercharacterTheory_superclasses hψ)) K.2⟩
  let L' : unitSuperclasses R :=
    ⟨L.1, Eq.mp (congrArg (L.1 ∈ ·) (unitSupercharacterTheory_superclasses hψ)) L.2⟩
  have horbK : MulAction.orbit Rˣ (x K') = K.1 := by
    obtain ⟨_, _, huniq⟩ := T.isPartition_superclasses.2 (x K')
    have horb_mem : MulAction.orbit Rˣ (x K') ∈ T.superclasses :=
      Eq.mpr (congrArg (MulAction.orbit Rˣ (x K') ∈ ·)
        (unitSupercharacterTheory_superclasses hψ)) (orbit_mem_unitSuperclasses R _)
    exact (huniq (MulAction.orbit Rˣ _) ⟨horb_mem, MulAction.mem_orbit_self _⟩).trans
      (huniq K.1 ⟨K.2, hx K'⟩).symm
  let X_K : T.supercharBlocks :=
    ⟨(frobTwistChar ψ) '' K.1, by
      rw [← horbK]
      exact Eq.mpr (congrArg ((frobTwistChar ψ) '' MulAction.orbit Rˣ (x K') ∈ ·)
        (unitSupercharacterTheory_supercharBlocks hψ)) (image_orbit_mem_unitSupercharBlocks ψ _)⟩
  have htable : T.table X_K L =
      ∑ g ∈ (Set.toFinite K.1).toFinset, frobTwistChar ψ (x L') g := by
    rw [T.table_apply,
      T.evalSupercharacter_eq_of_mem X_K L (hx L'),
      addSupercharacter_eq_sum]
    symm
    refine Finset.sum_bij (fun (g : R) (_ : g ∈ (Set.toFinite K.1).toFinset) ↦
        frobTwistChar ψ g) ?_ ?_ ?_ ?_
    · intro g hg
      exact (Set.Finite.mem_toFinset _).mpr ⟨g, (Set.Finite.mem_toFinset _).mp hg, rfl⟩
    · intro g₁ _ g₂ _ h
      exact frobTwistChar_injective hψ h
    · intro χ hχ
      rcases (Set.Finite.mem_toFinset _).mp hχ with ⟨g, hgK, hχg⟩
      exact ⟨g, (Set.Finite.mem_toFinset _).mpr hgK, hχg⟩
    · intro g _
      exact (frobTwistChar_apply_comm ψ g (x L')).1.symm
  let _ : Fintype Rˣ := Fintype.ofFinite Rˣ
  have hstab_mul : Nat.card (MulAction.stabilizer Rˣ (x K')) *
      ∑ g ∈ (Set.toFinite K.1).toFinset, frobTwistChar ψ (x L') g =
      ∑ u : Rˣ, frobTwistChar ψ (x L') ((u : R) * x K') := by
    have hfib : ∀ g ∈ (Set.toFinite K.1).toFinset,
        (Finset.univ.filter fun u : Rˣ ↦ (u : R) * x K' = g).card =
          Nat.card (MulAction.stabilizer Rˣ (x K')) := by
      intro g hg
      have hg_orb : g ∈ MulAction.orbit Rˣ (x K') :=
        horbK.symm ▸ (Set.Finite.mem_toFinset _).mp hg
      obtain ⟨u₀, hu₀⟩ := MulAction.mem_orbit_iff.mp hg_orb
      rw [Nat.card_eq_fintype_card]
      refine Finset.card_bij (fun (u : Rˣ) (hu : u ∈ Finset.univ.filter
          fun u : Rˣ ↦ (u : R) * x K' = g) ↦
          (⟨u₀⁻¹ * u, MulAction.mem_stabilizer_iff.mpr (by
            have hu' : u • x K' = g := by
              rw [Units.smul_def]
              exact (Finset.mem_filter.mp hu).2
            rw [mul_smul, hu', ← hu₀, inv_smul_smul])⟩ :
              MulAction.stabilizer Rˣ (x K'))) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro u₁ _ u₂ _ h; exact mul_left_cancel (congrArg Subtype.val h)
      · intro s _
        refine ⟨u₀ * s.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · have hs : s.1 • x K' = x K' := MulAction.mem_stabilizer_iff.mp s.2
          have hact : (u₀ * s.1) • x K' = g := by rw [mul_smul, hs, hu₀]
          simpa [Units.smul_def] using hact
        · ext; simp [← mul_assoc]
    have hmap : ∀ u ∈ (Finset.univ : Finset Rˣ),
        (u : R) * x K' ∈ (Set.toFinite K.1).toFinset := by
      intro u _
      rw [Set.Finite.mem_toFinset, ← horbK]
      exact MulAction.mem_orbit_iff.mpr ⟨u, rfl⟩
    rw [← Finset.sum_fiberwise_of_maps_to (t := (Set.toFinite K.1).toFinset)
      (g := fun u : Rˣ ↦ (u : R) * x K') hmap]
    have hterm : ∀ g ∈ (Set.toFinite K.1).toFinset,
        ∑ u ∈ Finset.univ.filter (fun u : Rˣ ↦ (u : R) * x K' = g),
          frobTwistChar ψ (x L') ((u : R) * x K') =
        (Nat.card (MulAction.stabilizer Rˣ (x K')) : ℂ) * frobTwistChar ψ (x L') g := by
      intro g hg
      have hconst : ∀ u ∈ Finset.univ.filter (fun u : Rˣ ↦ (u : R) * x K' = g),
          frobTwistChar ψ (x L') ((u : R) * x K') = frobTwistChar ψ (x L') g := by
        intro u hu
        rw [(Finset.mem_filter.mp hu).2]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, hfib g hg, nsmul_eq_mul]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have horb_stab : Nat.card K.1 * Nat.card (MulAction.stabilizer Rˣ (x K')) = ringTotient R := by
    rw [← horbK, ringTotient_def,
      Nat.card_congr (MulAction.orbitEquivQuotientStabilizer Rˣ (x K'))]
    exact Subgroup.index_mul_card (MulAction.stabilizer Rˣ (x K'))
  have hsum_u : ∑ u : Rˣ, frobTwistChar ψ (x L') ((u : R) * x K') =
      ramanujanSum ψ (x K' * x L') := by
    rw [ramanujanSum_def]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    simp only [frobTwistChar_apply, frobAddChar_apply]
    congr 1
    exact congrArg ψ (by ring)
  let I : Ideal R := (Ideal.span ({x K'} : Set R)).annihilator
  let J : Ideal R := (Ideal.span ({x K' * x L'} : Set R)).annihilator
  have : Finite (R ⧸ I) := Finite.of_surjective _ Ideal.Quotient.mk_surjective
  have : Finite (R ⧸ J) := Finite.of_surjective _ Ideal.Quotient.mk_surjective
  have hK_card : Nat.card K.1 = ringTotient (R ⧸ I) := by
    rw [← horbK]
    exact card_unitOrbit_eq (x K')
  have hdvd1 : ringTotient (R ⧸ I) ∣ ringTotient R := ringTotient_quotient_dvd I
  have hdvd2 : ringTotient (R ⧸ J) ∣ ringTotient (R ⧸ I) := by
    have hIJ : I ≤ J := by
      intro r hr
      simp only [I, J, Submodule.mem_annihilator_span_singleton, smul_eq_mul] at hr ⊢
      calc
        r * (x K' * x L') = (r * x K') * x L' := by ring
        _ = 0 := by rw [hr, zero_mul]
    let π : R ⧸ I →+* R ⧸ J := Ideal.Quotient.factor hIJ
    have hsurj : Function.Surjective π := Ideal.Quotient.factor_surjective hIJ
    let eQ : ((R ⧸ I) ⧸ RingHom.ker π) ≃+* R ⧸ J :=
      RingHom.quotientKerEquivOfSurjective hsurj
    have : Finite ((R ⧸ I) ⧸ RingHom.ker π) :=
      Finite.of_surjective _ Ideal.Quotient.mk_surjective
    rw [← ringEquiv_ringTotient eQ]
    exact ringTotient_quotient_dvd (RingHom.ker π)
  have htotR_ne : (ringTotient R : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (ringTotient_pos R).ne'
  have htotI_ne : (ringTotient (R ⧸ I) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (ringTotient_pos (R ⧸ I)).ne'
  have htotJ_ne : (ringTotient (R ⧸ J) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (ringTotient_pos (R ⧸ J)).ne'
  have hstab_ℂ : (Nat.card (MulAction.stabilizer Rˣ (x K')) : ℂ) =
      (ringTotient R : ℂ) / (ringTotient (R ⧸ I) : ℂ) := by
    have h1 := congrArg (Nat.cast (R := ℂ)) horb_stab
    push_cast at h1
    rw [hK_card] at h1
    field_simp [htotI_ne]
    linear_combination h1
  have hram_ℂ : ramanujanSum ψ (x K' * x L') =
      ((ringTotient R : ℂ) / (ringTotient (R ⧸ J) : ℂ)) * (ringMobius (R ⧸ J) : ℂ) := by
    rw [ramanujanSum_eq_ringRamanujanSum hψ (x K' * x L'), ringRamanujanSum_def]
    dsimp only
    rw [Int.cast_mul, Int.cast_natCast, Nat.cast_div (dvd_trans hdvd2 hdvd1) htotJ_ne]
  have hmat_ℂ : (ramanujanMatrix R x K' L' : ℂ) =
      ((ringTotient (R ⧸ I) : ℂ) / (ringTotient (R ⧸ J) : ℂ)) * (ringMobius (R ⧸ J) : ℂ) := by
    rw [ramanujanMatrix_apply, ramanujanMatrixEntry_def]
    dsimp only
    rw [Int.cast_mul, Int.cast_natCast, Nat.cast_div hdvd2 htotJ_ne]
  rw [htable, hmat_ℂ]
  have hmul_ℂ : (Nat.card (MulAction.stabilizer Rˣ (x K')) : ℂ) *
      ∑ g ∈ (Set.toFinite K.1).toFinset, frobTwistChar ψ (x L') g =
      (Nat.card (MulAction.stabilizer Rˣ (x K')) : ℂ) *
        (((ringTotient (R ⧸ I) : ℂ) / (ringTotient (R ⧸ J) : ℂ)) *
          (ringMobius (R ⧸ J) : ℂ)) := by
    rw [hstab_mul, hsum_u, hram_ℂ, hstab_ℂ]
    field_simp [htotI_ne, htotJ_ne]
  have hstab_ne : (Nat.card (MulAction.stabilizer Rˣ (x K')) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  exact mul_left_cancel₀ hstab_ne hmul_ℂ

/-- **Theorem `thm:determinant`**: for any finite commutative Frobenius ring `R` and any
choice of orbit representatives `x : unitSuperclasses R → R` (`∀ K, x K ∈ K.1`),
`|\det(C_R)| = |R|^{\tau(R)/2}`. -/
theorem norm_det_ramanujanMatrix_of_isFrobeniusRing (R : Type*) [CommRing R] [Finite R]
    [Fintype (unitSuperclasses R)]
    (hFrob : IsFrobeniusRing R) {x : unitSuperclasses R → R}
    (hx : ∀ K : unitSuperclasses R, x K ∈ K.1) :
    ‖((ramanujanMatrix R x).det : ℂ)‖ =
      (Nat.card R : ℝ) ^ ((numUnitOrbits R : ℝ) / 2) := by
  classical
  obtain ⟨n, hn, hAlg, ψ, hψ⟩ := (isFrobeniusRing_iff R).mp hFrob
  let _ : NeZero n := hn
  let _ : Algebra (ZMod n) R := hAlg
  let T := unitSupercharacterTheory hψ
  let _ : Fintype T.superclasses := Fintype.ofFinite T.superclasses
  let _ : Fintype T.supercharBlocks := Fintype.ofFinite T.supercharBlocks
  let eCls : T.superclasses ≃ unitSuperclasses R :=
    { toFun := fun K ↦
        ⟨K.1, Eq.mp (congrArg (K.1 ∈ ·) (unitSupercharacterTheory_superclasses hψ)) K.2⟩
      invFun := fun K ↦
        ⟨K.1, Eq.mpr (congrArg (K.1 ∈ ·) (unitSupercharacterTheory_superclasses hψ)) K.2⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ Subtype.ext rfl }
  have himg_mem : ∀ K : T.superclasses, (frobTwistChar ψ) '' K.1 ∈ T.supercharBlocks := by
    intro K
    have horb : MulAction.orbit Rˣ (x (eCls K)) = K.1 := by
      obtain ⟨_, _, huniq⟩ := T.isPartition_superclasses.2 (x (eCls K))
      have horb_mem : MulAction.orbit Rˣ (x (eCls K)) ∈ T.superclasses :=
        Eq.mpr (congrArg (MulAction.orbit Rˣ (x (eCls K)) ∈ ·)
          (unitSupercharacterTheory_superclasses hψ)) (orbit_mem_unitSuperclasses R _)
      exact (huniq (MulAction.orbit Rˣ _) ⟨horb_mem, MulAction.mem_orbit_self _⟩).trans
        (huniq K.1 ⟨K.2, hx (eCls K)⟩).symm
    rw [← horb]
    exact Eq.mpr (congrArg ((frobTwistChar ψ) '' MulAction.orbit Rˣ (x (eCls K)) ∈ ·)
      (unitSupercharacterTheory_supercharBlocks hψ)) (image_orbit_mem_unitSupercharBlocks ψ _)
  have hX_eq : ∀ X : T.supercharBlocks,
      let χ₀ := (Setoid.nonempty_of_mem_partition T.isPartition_supercharBlocks X.2).choose
      let g₀ := (frobTwistAddEquiv hψ).symm χ₀
      (frobTwistChar ψ) '' MulAction.orbit Rˣ g₀ = X.1 := by
    intro X
    dsimp only
    set χ₀ := (Setoid.nonempty_of_mem_partition T.isPartition_supercharBlocks X.2).choose
    have hχ₀ : χ₀ ∈ X.1 :=
      (Setoid.nonempty_of_mem_partition T.isPartition_supercharBlocks X.2).choose_spec
    set g₀ := (frobTwistAddEquiv hψ).symm χ₀
    have hg₀_mem : χ₀ ∈ (frobTwistChar ψ) '' MulAction.orbit Rˣ g₀ := by
      refine ⟨g₀, MulAction.mem_orbit_self g₀, ?_⟩
      rw [← frobTwistAddEquiv_apply hψ]
      exact (frobTwistAddEquiv hψ).apply_symm_apply χ₀
    obtain ⟨_, _, huniq⟩ := T.isPartition_supercharBlocks.2 χ₀
    have himg_blk : (frobTwistChar ψ) '' MulAction.orbit Rˣ g₀ ∈ T.supercharBlocks :=
      Eq.mpr (congrArg ((frobTwistChar ψ) '' MulAction.orbit Rˣ g₀ ∈ ·)
        (unitSupercharacterTheory_supercharBlocks hψ)) (image_orbit_mem_unitSupercharBlocks ψ g₀)
    exact (huniq _ ⟨himg_blk, hg₀_mem⟩).trans (huniq X.1 ⟨X.2, hχ₀⟩).symm
  let eBlk : T.superclasses ≃ T.supercharBlocks :=
    { toFun := fun K ↦ ⟨(frobTwistChar ψ) '' K.1, himg_mem K⟩
      invFun := fun X ↦
        ⟨MulAction.orbit Rˣ ((frobTwistAddEquiv hψ).symm
            (Setoid.nonempty_of_mem_partition T.isPartition_supercharBlocks X.2).choose),
          Eq.mpr (congrArg (MulAction.orbit Rˣ _ ∈ ·)
            (unitSupercharacterTheory_superclasses hψ)) (orbit_mem_unitSuperclasses R _)⟩
      left_inv := fun K ↦ Subtype.ext (Set.image_injective.mpr (frobTwistChar_injective hψ)
        (hX_eq ⟨(frobTwistChar ψ) '' K.1, himg_mem K⟩))
      right_inv := fun X ↦ Subtype.ext (hX_eq X) }
  have hmat : ((ramanujanMatrix R x).map (Int.cast (R := ℂ))).submatrix eCls eCls =
      T.table.submatrix eBlk (Equiv.refl T.superclasses) := by
    ext K L
    simp only [Matrix.submatrix_apply, Matrix.map_apply, Equiv.refl_apply]
    exact (supercharacterTable_eq_ramanujanMatrix hψ hx K L).symm
  have hdet_eq : ‖((ramanujanMatrix R x).det : ℂ)‖ =
      ‖(T.table.submatrix eBlk (Equiv.refl T.superclasses)).det‖ := by
    have h1 : ((ramanujanMatrix R x).det : ℂ) = ((ramanujanMatrix R x).map Int.cast).det := by
      simpa using (Int.castRingHom ℂ).map_det (ramanujanMatrix R x)
    have h2 : (((ramanujanMatrix R x).map (Int.cast (R := ℂ))).submatrix eCls eCls).det =
        ((ramanujanMatrix R x).map Int.cast).det :=
      Matrix.det_submatrix_equiv_self eCls _
    rw [h1, ← h2, hmat]
  have hcard_eq : ∀ K : T.superclasses, Nat.card (eBlk K).1 = Nat.card K.1 := fun K ↦
    Nat.card_congr (Equiv.Set.image (frobTwistChar ψ) K.1 (frobTwistChar_injective hψ)).symm
  have hnum : numUnitOrbits R = Fintype.card T.superclasses := by
    rw [numUnitOrbits_def, ← Nat.card_eq_fintype_card]
    exact (Nat.card_congr eCls).symm
  rw [hdet_eq, hnum,
    T.norm_det_table_of_card_eq eBlk (Equiv.refl T.superclasses) fun K ↦ (hcard_eq K).symm]

end TableAndDeterminant

/-! ### Kronecker Product Factorization (`\eqref{eq:product}`) and Frobenius Criterion -/

section ProductAndCriterion

/-- Canonical bijection `unitSuperclasses (R₁ × R₂) ≃ unitSuperclasses R₁ × unitSuperclasses R₂`
induced by `(R₁ × R₂)ˣ ≃* R₁ˣ × R₂ˣ`. -/
noncomputable def unitSuperclassesProdEquiv (R₁ R₂ : Type*) [CommRing R₁] [CommRing R₂] :
    unitSuperclasses (R₁ × R₂) ≃ unitSuperclasses R₁ × unitSuperclasses R₂ where
  toFun K :=
    ⟨⟨Prod.fst '' K.1, by
      obtain ⟨⟨a, b⟩, hab⟩ :=
        Setoid.nonempty_of_mem_partition (isPartition_unitSuperclasses (R₁ × R₂)) K.2
      obtain ⟨_, _, huniq⟩ := (isPartition_unitSuperclasses (R₁ × R₂)).2 (a, b)
      have hK : MulAction.orbit (R₁ × R₂)ˣ (a, b) = K.1 :=
        (huniq _ ⟨orbit_mem_unitSuperclasses _ _, MulAction.mem_orbit_self _⟩).trans
          (huniq K.1 ⟨K.2, hab⟩).symm
      have himg : Prod.fst '' K.1 = MulAction.orbit R₁ˣ a := by
        rw [← hK]
        ext x
        simp only [Set.mem_image, MulAction.mem_orbit_iff, Prod.exists]
        refine ⟨?_, fun ⟨u, hu⟩ ↦ ⟨(u • a, (1 : R₂) • b).1, (u • a, (1 : R₂) • b).2,
          ⟨MulEquiv.prodUnits.symm (u, 1), by ext <;> rfl⟩, hu⟩⟩
        rintro ⟨_, _, ⟨u, hu⟩, rfl⟩
        exact ⟨(MulEquiv.prodUnits u).1, congrArg Prod.fst hu⟩
      rw [himg]
      exact orbit_mem_unitSuperclasses R₁ a⟩,
     ⟨Prod.snd '' K.1, by
      obtain ⟨⟨a, b⟩, hab⟩ :=
        Setoid.nonempty_of_mem_partition (isPartition_unitSuperclasses (R₁ × R₂)) K.2
      obtain ⟨_, _, huniq⟩ := (isPartition_unitSuperclasses (R₁ × R₂)).2 (a, b)
      have hK : MulAction.orbit (R₁ × R₂)ˣ (a, b) = K.1 :=
        (huniq _ ⟨orbit_mem_unitSuperclasses _ _, MulAction.mem_orbit_self _⟩).trans
          (huniq K.1 ⟨K.2, hab⟩).symm
      have himg : Prod.snd '' K.1 = MulAction.orbit R₂ˣ b := by
        rw [← hK]
        ext y
        simp only [Set.mem_image, MulAction.mem_orbit_iff, Prod.exists]
        refine ⟨?_, fun ⟨v, hv⟩ ↦ ⟨((1 : R₁) • a, v • b).1, ((1 : R₁) • a, v • b).2,
          ⟨MulEquiv.prodUnits.symm (1, v), by ext <;> rfl⟩, hv⟩⟩
        rintro ⟨_, _, ⟨u, hu⟩, rfl⟩
        exact ⟨(MulEquiv.prodUnits u).2, congrArg Prod.snd hu⟩
      rw [himg]
      exact orbit_mem_unitSuperclasses R₂ b⟩⟩
  invFun p :=
    ⟨p.1.1 ×ˢ p.2.1, by
      obtain ⟨a, ha⟩ :=
        Setoid.nonempty_of_mem_partition (isPartition_unitSuperclasses R₁) p.1.2
      obtain ⟨b, hb⟩ :=
        Setoid.nonempty_of_mem_partition (isPartition_unitSuperclasses R₂) p.2.2
      obtain ⟨_, _, huniq₁⟩ := (isPartition_unitSuperclasses R₁).2 a
      obtain ⟨_, _, huniq₂⟩ := (isPartition_unitSuperclasses R₂).2 b
      have hK₁ : MulAction.orbit R₁ˣ a = p.1.1 :=
        (huniq₁ _ ⟨orbit_mem_unitSuperclasses _ _, MulAction.mem_orbit_self _⟩).trans
          (huniq₁ p.1.1 ⟨p.1.2, ha⟩).symm
      have hK₂ : MulAction.orbit R₂ˣ b = p.2.1 :=
        (huniq₂ _ ⟨orbit_mem_unitSuperclasses _ _, MulAction.mem_orbit_self _⟩).trans
          (huniq₂ p.2.1 ⟨p.2.2, hb⟩).symm
      have hprod : p.1.1 ×ˢ p.2.1 = MulAction.orbit (R₁ × R₂)ˣ (a, b) := by
        rw [← hK₁, ← hK₂]
        ext ⟨x, y⟩
        simp only [Set.mem_prod, MulAction.mem_orbit_iff, Units.smul_def]
        refine ⟨fun ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ ↦ ⟨MulEquiv.prodUnits.symm (u, v),
          Prod.ext hu hv⟩, fun ⟨w, hw⟩ ↦ ⟨⟨(MulEquiv.prodUnits w).1, congrArg Prod.fst hw⟩,
          ⟨(MulEquiv.prodUnits w).2, congrArg Prod.snd hw⟩⟩⟩
      rw [hprod]
      exact orbit_mem_unitSuperclasses (R₁ × R₂) (a, b)⟩
  left_inv K := Subtype.ext (by
    obtain ⟨⟨a, b⟩, hab⟩ :=
      Setoid.nonempty_of_mem_partition (isPartition_unitSuperclasses (R₁ × R₂)) K.2
    obtain ⟨_, _, huniq⟩ := (isPartition_unitSuperclasses (R₁ × R₂)).2 (a, b)
    have hK : MulAction.orbit (R₁ × R₂)ˣ (a, b) = K.1 :=
      (huniq _ ⟨orbit_mem_unitSuperclasses _ _, MulAction.mem_orbit_self _⟩).trans
        (huniq K.1 ⟨K.2, hab⟩).symm
    ext ⟨x, y⟩
    simp only [Set.mem_prod, Set.mem_image]
    refine ⟨?_, fun hxy ↦ ⟨⟨(x, y), hxy, rfl⟩, ⟨(x, y), hxy, rfl⟩⟩⟩
    rintro ⟨⟨p, hpK, rfl⟩, ⟨q, hqK, hq⟩⟩
    rw [← hK, MulAction.mem_orbit_iff] at hpK hqK ⊢
    obtain ⟨u, hu⟩ := hpK
    obtain ⟨v, hv⟩ := hqK
    refine ⟨MulEquiv.prodUnits.symm ((MulEquiv.prodUnits u).1, (MulEquiv.prodUnits v).2),
      Prod.ext ?_ ?_⟩
    · change (MulEquiv.prodUnits u).1 • a = p.1
      exact congrArg Prod.fst hu
    · change (MulEquiv.prodUnits v).2 • b = y
      exact (congrArg Prod.snd hv).trans hq)
  right_inv p := by
    rcases p with ⟨K₁, K₂⟩
    obtain ⟨b, hb⟩ := Setoid.nonempty_of_mem_partition (isPartition_unitSuperclasses R₂) K₂.2
    obtain ⟨a, ha⟩ := Setoid.nonempty_of_mem_partition (isPartition_unitSuperclasses R₁) K₁.2
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · ext x
      simp only [Set.mem_image, Set.mem_prod]
      exact ⟨by rintro ⟨⟨_, _⟩, ⟨hx, _⟩, rfl⟩; exact hx, fun hx ↦ ⟨(x, b), ⟨hx, hb⟩, rfl⟩⟩
    · ext y
      simp only [Set.mem_image, Set.mem_prod]
      exact ⟨by rintro ⟨⟨_, _⟩, ⟨_, hy⟩, rfl⟩; exact hy, fun hy ↦ ⟨(a, y), ⟨ha, hy⟩, rfl⟩⟩

/-- Multiplicativity of `numUnitOrbits`: `τ(R₁ × R₂) = τ(R₁) * τ(R₂)`. -/
theorem numUnitOrbits_prod (R₁ R₂ : Type*) [CommRing R₁]
    [CommRing R₂] :
    numUnitOrbits (R₁ × R₂) = numUnitOrbits R₁ * numUnitOrbits R₂ := by
  rw [numUnitOrbits_def, numUnitOrbits_def, numUnitOrbits_def,
    Nat.card_congr (unitSuperclassesProdEquiv R₁ R₂), Nat.card_prod]

/-- **Kronecker product determinant formula (`\eqref{eq:product}`)**:
`\det(C_{R₁ × R₂}) = \det(C_{R₁})^{\tau(R₂)} * \det(C_{R₂})^{\tau(R₁)}`. -/
theorem det_ramanujanMatrix_prod (R₁ R₂ : Type*) [CommRing R₁] [Finite R₁]
    [Fintype (unitSuperclasses R₁)]
    [CommRing R₂] [Finite R₂] [Fintype (unitSuperclasses R₂)]
    [Fintype (unitSuperclasses (R₁ × R₂))]
    {x₁ : unitSuperclasses R₁ → R₁} (hx₁ : ∀ K, x₁ K ∈ K.1)
    {x₂ : unitSuperclasses R₂ → R₂} (hx₂ : ∀ K, x₂ K ∈ K.1)
    {x₁₂ : unitSuperclasses (R₁ × R₂) → R₁ × R₂} (hx₁₂ : ∀ K, x₁₂ K ∈ K.1) :
    (ramanujanMatrix (R₁ × R₂) x₁₂).det =
      (ramanujanMatrix R₁ x₁).det ^ numUnitOrbits R₂ *
        (ramanujanMatrix R₂ x₂).det ^ numUnitOrbits R₁ := by
  let e := unitSuperclassesProdEquiv R₁ R₂
  have hmat : (ramanujanMatrix (R₁ × R₂) x₁₂).submatrix e.symm e.symm =
      (ramanujanMatrix R₁ x₁) ⊗ₖ (ramanujanMatrix R₂ x₂) := by
    ext ⟨K₁, K₂⟩ ⟨L₁, L₂⟩
    simp only [Matrix.submatrix_apply, Matrix.kroneckerMap_apply, ramanujanMatrix_apply]
    have hK : (x₁₂ (e.symm (K₁, K₂))).1 ∈ K₁.1 ∧ (x₁₂ (e.symm (K₁, K₂))).2 ∈ K₂.1 :=
      hx₁₂ (e.symm (K₁, K₂))
    have hL : (x₁₂ (e.symm (L₁, L₂))).1 ∈ L₁.1 ∧ (x₁₂ (e.symm (L₁, L₂))).2 ∈ L₂.1 :=
      hx₁₂ (e.symm (L₁, L₂))
    have hassoc₁ : ∀ (C : unitSuperclasses R₁) {u v : R₁},
        u ∈ C.1 → v ∈ C.1 → Associated u v := by
      intro C u v hu hv
      obtain ⟨_, _, huniq⟩ := (isPartition_unitSuperclasses R₁).2 u
      have hCu : MulAction.orbit R₁ˣ u = C.1 :=
        (huniq _ ⟨orbit_mem_unitSuperclasses R₁ u, MulAction.mem_orbit_self u⟩).trans
          (huniq C.1 ⟨C.2, hu⟩).symm
      obtain ⟨w, hw⟩ := MulAction.mem_orbit_iff.mp (hCu.symm ▸ hv)
      rw [Units.smul_def, smul_eq_mul] at hw
      exact ⟨w, by rw [mul_comm, hw]⟩
    have hassoc₂ : ∀ (C : unitSuperclasses R₂) {u v : R₂},
        u ∈ C.1 → v ∈ C.1 → Associated u v := by
      intro C u v hu hv
      obtain ⟨_, _, huniq⟩ := (isPartition_unitSuperclasses R₂).2 u
      have hCu : MulAction.orbit R₂ˣ u = C.1 :=
        (huniq _ ⟨orbit_mem_unitSuperclasses R₂ u, MulAction.mem_orbit_self u⟩).trans
          (huniq C.1 ⟨C.2, hu⟩).symm
      obtain ⟨w, hw⟩ := MulAction.mem_orbit_iff.mp (hCu.symm ▸ hv)
      rw [Units.smul_def, smul_eq_mul] at hw
      exact ⟨w, by rw [mul_comm, hw]⟩
    rw [ramanujanMatrixEntry_prod,
      ramanujanMatrixEntry_congr_associated
        (hassoc₁ K₁ hK.1 (hx₁ K₁)) (hassoc₁ L₁ hL.1 (hx₁ L₁)),
      ramanujanMatrixEntry_congr_associated
        (hassoc₂ K₂ hK.2 (hx₂ K₂)) (hassoc₂ L₂ hL.2 (hx₂ L₂))]
  have hdet_sub : ((ramanujanMatrix (R₁ × R₂) x₁₂).submatrix e.symm e.symm).det =
      (ramanujanMatrix (R₁ × R₂) x₁₂).det :=
    Matrix.det_submatrix_equiv_self e.symm _
  rw [← hdet_sub, hmat, Matrix.det_kronecker, ← Nat.card_eq_fintype_card,
    ← Nat.card_eq_fintype_card, ← numUnitOrbits_def, ← numUnitOrbits_def]

private theorem ringEquiv_det_canonicalRamanujanMatrix {R S : Type*} [CommRing R] [Finite R]
    [Fintype (unitSuperclasses R)]
    [CommRing S] [Finite S] [Fintype (unitSuperclasses S)] (e : R ≃+* S) :
    (canonicalRamanujanMatrix R).det = (canonicalRamanujanMatrix S).det := by
  let eCls : unitSuperclasses R ≃ unitSuperclasses S :=
    { toFun := fun K ↦ ⟨e '' K.1, by
        obtain ⟨a, ha⟩ :=
          Setoid.nonempty_of_mem_partition (isPartition_unitSuperclasses R) K.2
        obtain ⟨_, _, huniq⟩ := (isPartition_unitSuperclasses R).2 a
        have hK : MulAction.orbit Rˣ a = K.1 :=
          (huniq _ ⟨orbit_mem_unitSuperclasses R a, MulAction.mem_orbit_self a⟩).trans
            (huniq K.1 ⟨K.2, ha⟩).symm
        have himg : e '' K.1 = MulAction.orbit Sˣ (e a) := by
          rw [← hK]
          ext y
          simp only [Set.mem_image, MulAction.mem_orbit_iff, Units.smul_def, smul_eq_mul]
          refine ⟨?_, fun ⟨v, hv⟩ ↦ ⟨((Units.mapEquiv e.toMulEquiv).symm v : R) * a,
            ⟨(Units.mapEquiv e.toMulEquiv).symm v, rfl⟩, ?_⟩⟩
          · rintro ⟨x, ⟨u, rfl⟩, rfl⟩
            exact ⟨Units.mapEquiv e.toMulEquiv u, by simp [Units.coe_mapEquiv, map_mul]⟩
          · simp [Units.coe_mapEquiv, map_mul, hv]
        rw [himg]
        exact orbit_mem_unitSuperclasses S (e a)⟩
      invFun := fun L ↦ ⟨e.symm '' L.1, by
        obtain ⟨b, hb⟩ :=
          Setoid.nonempty_of_mem_partition (isPartition_unitSuperclasses S) L.2
        obtain ⟨_, _, huniq⟩ := (isPartition_unitSuperclasses S).2 b
        have hL : MulAction.orbit Sˣ b = L.1 :=
          (huniq _ ⟨orbit_mem_unitSuperclasses S b, MulAction.mem_orbit_self b⟩).trans
            (huniq L.1 ⟨L.2, hb⟩).symm
        have himg : e.symm '' L.1 = MulAction.orbit Rˣ (e.symm b) := by
          rw [← hL]
          ext x
          simp only [Set.mem_image, MulAction.mem_orbit_iff, Units.smul_def, smul_eq_mul]
          refine ⟨?_, fun ⟨u, hu⟩ ↦ ⟨(Units.mapEquiv e.toMulEquiv u : S) * b,
            ⟨Units.mapEquiv e.toMulEquiv u, rfl⟩, ?_⟩⟩
          · rintro ⟨y, ⟨v, rfl⟩, rfl⟩
            exact ⟨(Units.mapEquiv e.toMulEquiv).symm v, by simp [Units.coe_mapEquiv, map_mul]⟩
          · simp [Units.coe_mapEquiv, map_mul, hu]
        rw [himg]
        exact orbit_mem_unitSuperclasses R (e.symm b)⟩
      left_inv := fun K ↦ Subtype.ext (by ext x; simp)
      right_inv := fun L ↦ Subtype.ext (by ext y; simp) }
  let x' : unitSuperclasses R → R := fun K ↦ e.symm (canonicalUnitOrbitRep S (eCls K))
  have hx' : ∀ K : unitSuperclasses R, x' K ∈ K.1 := by
    intro K
    have hmem := canonicalUnitOrbitRep_mem S (eCls K)
    rcases hmem with ⟨z, hzK, hze⟩
    change e.symm (canonicalUnitOrbitRep S (eCls K)) ∈ K.1
    rw [← hze, e.symm_apply_apply]
    exact hzK
  rw [← ramanujanMatrix_eq_canonical hx']
  have hsub : (canonicalRamanujanMatrix S).submatrix eCls eCls = ramanujanMatrix R x' := by
    ext K L
    simp only [Matrix.submatrix_apply, canonicalRamanujanMatrix, ramanujanMatrix_apply, x']
    rw [ringEquiv_ramanujanMatrixEntry e.symm]
  rw [← hsub, Matrix.det_submatrix_equiv_self]

/-- **Section 3 Criterion Theorem**: for any finite commutative ring `R` and any choice of
orbit representatives `x : unitSuperclasses R → R` (`∀ K, x K ∈ K.1`),
`\det(C_R) ≠ 0` if and only if `R` is a Frobenius ring. -/
theorem det_ramanujanMatrix_ne_zero_iff_isFrobeniusRing (R : Type*) [CommRing R] [Finite R]
    [Fintype (unitSuperclasses R)]
    {x : unitSuperclasses R → R} (hx : ∀ K : unitSuperclasses R, x K ∈ K.1) :
    (ramanujanMatrix R x).det ≠ 0 ↔ IsFrobeniusRing R := by
  rw [ramanujanMatrix_eq_canonical hx]
  refine ⟨fun hdet ↦ ?_, fun hFrob ↦ ?_⟩
  · -- Local case helper: a finite local ring with nonzero `det(C_S)` must be Frobenius.
    have hlocal_crit : ∀ (S : Type _) [CommRing S] [Finite S] [IsLocalRing S]
        [Fintype (unitSuperclasses S)],
        (canonicalRamanujanMatrix S).det ≠ 0 → IsFrobeniusRing S := by
      intro S _ _ _ _ hdetS
      by_contra hnotFrob
      rw [isLocalRing_isFrobeniusRing_iff_isSimpleModule_socle] at hnotFrob
      let 𝔪 := IsLocalRing.maximalIdeal S
      have hsoc_ne : 𝔪.socle S ≠ ⊥ := by
        rw [ne_eq, Ideal.socle_maximalIdeal_eq_bot_iff_of_isArtinianRing]
        exact not_subsingleton S
      obtain ⟨e₁, he₁_soc, he₁0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hsoc_ne
      have hspan_ne_top :
          Submodule.span S ({(⟨e₁, he₁_soc⟩ : 𝔪.socle S)} : Set (𝔪.socle S)) ≠ ⊤ := by
        intro htop
        apply hnotFrob
        have : Nontrivial (𝔪.socle S) :=
          ⟨⟨⟨e₁, he₁_soc⟩, 0, fun h ↦ he₁0 (congrArg Subtype.val h)⟩⟩
        rw [isSimpleModule_iff]
        refine ⟨fun N ↦ or_iff_not_imp_left.mpr fun hNbot ↦ ?_⟩
        rcases Submodule.exists_mem_ne_zero_of_ne_bot hNbot with ⟨⟨y, hy_soc⟩, hyN, hy_ne⟩
        have hy0 : y ≠ 0 := fun h ↦ hy_ne (Subtype.ext h)
        have hy_mem : (⟨y, hy_soc⟩ : 𝔪.socle S) ∈
            Submodule.span S ({(⟨e₁, he₁_soc⟩ : 𝔪.socle S)} : Set (𝔪.socle S)) := by
          rw [htop]; exact Submodule.mem_top
        obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hy_mem
        have hry : r * e₁ = y := congrArg Subtype.val hr
        have hru : IsUnit r := by
          rw [← IsLocalRing.notMem_maximalIdeal]
          intro hrm
          have h0 : r * e₁ = 0 := by simpa [smul_eq_mul] using he₁_soc r hrm
          exact hy0 (hry.symm.trans h0)
        have he₁_in_N : (⟨e₁, he₁_soc⟩ : 𝔪.socle S) ∈ N := by
          have heq : (hru.unit⁻¹ : Sˣ).1 • (⟨y, hy_soc⟩ : 𝔪.socle S) = ⟨e₁, he₁_soc⟩ := by
            ext
            simp [← hry, ← mul_assoc]
          exact heq ▸ N.smul_mem _ hyN
        rw [eq_top_iff]
        rintro ⟨z, hz_soc⟩ _
        have hz_mem : (⟨z, hz_soc⟩ : 𝔪.socle S) ∈
            Submodule.span S ({(⟨e₁, he₁_soc⟩ : 𝔪.socle S)} : Set (𝔪.socle S)) := by
          rw [htop]; exact Submodule.mem_top
        obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.mp hz_mem
        exact hs ▸ N.smul_mem s he₁_in_N
      have hex_e₂ : ∃ e₂ : S, e₂ ∈ 𝔪.socle S ∧ e₂ ∉ Submodule.span S ({e₁} : Set S) := by
        by_contra hall
        push Not at hall
        apply hspan_ne_top
        rw [eq_top_iff]
        rintro ⟨z, hz_soc⟩ _
        obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.mp (hall z hz_soc)
        rw [Submodule.mem_span_singleton]
        exact ⟨s, Subtype.ext hs⟩
      obtain ⟨e₂, he₂_soc, he₂_not_span⟩ := hex_e₂
      have he₂0 : e₂ ≠ 0 := fun h ↦ he₂_not_span (h ▸ Submodule.zero_mem _)
      have hnot_assoc : ¬ Associated e₁ e₂ := by
        intro hassoc
        rw [associated_iff_span_singleton_eq] at hassoc
        apply he₂_not_span
        change e₂ ∈ Ideal.span ({e₁} : Set S)
        rw [hassoc]
        exact Ideal.mem_span_singleton_self e₂
      have hann_e : ∀ e : S, e ≠ 0 → e ∈ 𝔪.socle S →
          (Ideal.span ({e} : Set S)).annihilator = 𝔪 := by
        intro e he0 he_soc
        apply le_antisymm
        · intro r hr
          rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
          intro hru
          have hre : r * e = 0 := by
            simpa [smul_eq_mul] using (Submodule.mem_annihilator_span_singleton e r).mp hr
          exact he0 ((hru.mul_right_eq_zero).mp hre)
        · intro m hm
          rw [Submodule.mem_annihilator_span_singleton, smul_eq_mul]
          simpa [smul_eq_mul] using he_soc m hm
      have hcol_eq : ∀ r : S,
          ramanujanMatrixEntry S r e₁ = ramanujanMatrixEntry S r e₂ := by
        intro r
        by_cases hrm : r ∈ 𝔪
        · have hre₁ : r * e₁ = 0 := by simpa [smul_eq_mul] using he₁_soc r hrm
          have hre₂ : r * e₂ = 0 := by simpa [smul_eq_mul] using he₂_soc r hrm
          rw [ramanujanMatrixEntry_def, ramanujanMatrixEntry_def, hre₁, hre₂]
        · have hru : IsUnit r := by
            rwa [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not] at hrm
          have hassoc1 : Associated (r * e₁) e₁ := ⟨hru.unit⁻¹, by
            calc (r * e₁) * (hru.unit⁻¹ : Sˣ)
                = ((hru.unit : S) * (hru.unit⁻¹ : Sˣ)) * e₁ := by
                  rw [IsUnit.unit_spec]; ring
              _ = e₁ := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]⟩
          have hassoc2 : Associated (r * e₂) e₂ := ⟨hru.unit⁻¹, by
            calc (r * e₂) * (hru.unit⁻¹ : Sˣ)
                = ((hru.unit : S) * (hru.unit⁻¹ : Sˣ)) * e₂ := by
                  rw [IsUnit.unit_spec]; ring
              _ = e₂ := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]⟩
          rw [ramanujanMatrixEntry_def, ramanujanMatrixEntry_def]
          dsimp only
          have hJ1 : (Ideal.span ({r * e₁} : Set S)).annihilator = 𝔪 := by
            rw [associated_iff_span_singleton_eq.mp hassoc1]
            exact hann_e e₁ he₁0 he₁_soc
          have hJ2 : (Ideal.span ({r * e₂} : Set S)).annihilator = 𝔪 := by
            rw [associated_iff_span_singleton_eq.mp hassoc2]
            exact hann_e e₂ he₂0 he₂_soc
          let e12 : (S ⧸ (Ideal.span ({r * e₁} : Set S)).annihilator) ≃+*
              (S ⧸ (Ideal.span ({r * e₂} : Set S)).annihilator) :=
            Ideal.quotEquivOfEq (hJ1.trans hJ2.symm)
          have : Finite (S ⧸ (Ideal.span ({r * e₁} : Set S)).annihilator) :=
            Finite.of_surjective _ Ideal.Quotient.mk_surjective
          have : Finite (S ⧸ (Ideal.span ({r * e₂} : Set S)).annihilator) :=
            Finite.of_surjective _ Ideal.Quotient.mk_surjective
          rw [ringEquiv_ringTotient e12, ringEquiv_ringMobius e12]
      let K₁ : unitSuperclasses S := ⟨MulAction.orbit Sˣ e₁, orbit_mem_unitSuperclasses S e₁⟩
      let K₂ : unitSuperclasses S := ⟨MulAction.orbit Sˣ e₂, orbit_mem_unitSuperclasses S e₂⟩
      have hK_ne : K₁ ≠ K₂ := by
        intro heq
        have horb_eq : MulAction.orbit Sˣ e₁ = MulAction.orbit Sˣ e₂ := congrArg Subtype.val heq
        have he₂_in : e₂ ∈ MulAction.orbit Sˣ e₁ := by
          rw [horb_eq]
          exact MulAction.mem_orbit_self e₂
        obtain ⟨u, hu⟩ := MulAction.mem_orbit_iff.mp he₂_in
        rw [Units.smul_def, smul_eq_mul] at hu
        exact hnot_assoc ⟨u, by rw [mul_comm, hu]⟩
      let yRep : unitSuperclasses S → S := fun K ↦
        let _ := Classical.propDecidable
        if K = K₁ then e₁ else if K = K₂ then e₂ else canonicalUnitOrbitRep S K
      have hyRep : ∀ K : unitSuperclasses S, yRep K ∈ K.1 := by
        intro K
        dsimp only [yRep]
        split_ifs with h1 h2
        · rw [h1]; exact MulAction.mem_orbit_self e₁
        · rw [h2]; exact MulAction.mem_orbit_self e₂
        · exact canonicalUnitOrbitRep_mem S K
      have hsame_col : ∀ K : unitSuperclasses S,
          ramanujanMatrix S yRep K K₁ = ramanujanMatrix S yRep K K₂ := by
        intro K
        simp only [ramanujanMatrix_apply, yRep, ite_eq_right hK_ne.symm]
        exact hcol_eq _
      apply hdetS
      rw [← ramanujanMatrix_eq_canonical hyRep]
      exact Matrix.det_zero_of_column_eq hK_ne hsame_col
    -- Decompose `R` into local factors via `IsArtinianRing.quotNilradicalPowEquivPi`.
    obtain ⟨m, hm⟩ := IsArtinianRing.isNilpotent_nilradical (R := R)
    have hm_succ : nilradical R ^ (m + 1) = ⊥ := by
      rw [pow_succ, hm, zero_mul, Ideal.zero_eq_bot]
    let S : MaximalSpectrum R → Type _ := fun I ↦ R ⧸ I.asIdeal ^ (m + 1)
    have : ∀ I : MaximalSpectrum R, Finite (S I) := fun _ ↦
      Finite.of_surjective _ Ideal.Quotient.mk_surjective
    have hloc : ∀ I : MaximalSpectrum R, IsLocalRing (S I) := fun I ↦ by
      let _ : I.asIdeal.IsMaximal := I.isMaximal
      exact Ideal.isLocalRing_quotient_pow_of_isMaximal I.asIdeal (m + 1) (Nat.succ_ne_zero m)
    let e : R ≃+* ∀ I : MaximalSpectrum R, S I :=
      ((RingEquiv.quotientBot R).symm.trans (Ideal.quotEquivOfEq hm_succ.symm)).trans
        (IsArtinianRing.quotNilradicalPowEquivPi R (m + 1)).toRingEquiv
    let _ : Fintype (unitSuperclasses (∀ I : MaximalSpectrum R, S I)) := Fintype.ofFinite _
    rw [ringEquiv_det_canonicalRamanujanMatrix e] at hdet
    apply ringEquiv_isFrobeniusRing e.symm
    rw [isFrobeniusRing_pi_iff]
    intro I
    let _ : Fintype (unitSuperclasses (S I)) := Fintype.ofFinite _
    apply hlocal_crit (S I)
    -- Isolate factor `I` using `Equiv.piSplitAt I`.
    let _ := Classical.decEq (MaximalSpectrum R)
    let eSplit : (∀ J : MaximalSpectrum R, S J) ≃+*
        S I × ∀ J : {J : MaximalSpectrum R // J ≠ I}, S J.1 :=
      { toFun := Equiv.piSplitAt I S
        invFun := (Equiv.piSplitAt I S).symm
        left_inv := (Equiv.piSplitAt I S).symm_apply_apply
        right_inv := (Equiv.piSplitAt I S).apply_symm_apply
        map_mul' := fun _ _ ↦ rfl
        map_add' := fun _ _ ↦ rfl }
    let _ : Fintype (unitSuperclasses (∀ J : {J : MaximalSpectrum R // J ≠ I}, S J.1)) :=
      Fintype.ofFinite _
    let _ : Fintype (unitSuperclasses (S I × ∀ J : {J : MaximalSpectrum R // J ≠ I}, S J.1)) :=
      Fintype.ofFinite _
    rw [ringEquiv_det_canonicalRamanujanMatrix eSplit] at hdet
    dsimp only [canonicalRamanujanMatrix] at hdet ⊢
    rw [det_ramanujanMatrix_prod (S I) (∀ J : {J : MaximalSpectrum R // J ≠ I}, S J.1)
        (canonicalUnitOrbitRep_mem (S I))
        (canonicalUnitOrbitRep_mem (∀ J : {J : MaximalSpectrum R // J ≠ I}, S J.1))
        (canonicalUnitOrbitRep_mem (S I × ∀ J : {J : MaximalSpectrum R // J ≠ I}, S J.1))] at hdet
    have hpos_orb : 0 < numUnitOrbits (∀ J : {J : MaximalSpectrum R // J ≠ I}, S J.1) := by
      rw [numUnitOrbits_def, Nat.card_pos_iff]
      exact ⟨⟨⟨MulAction.orbit _ 0, orbit_mem_unitSuperclasses _ 0⟩⟩, inferInstance⟩
    intro h0
    apply left_ne_zero_of_mul hdet
    rw [h0, zero_pow (Nat.ne_of_gt hpos_orb)]
  · intro hdet0
    have hnorm := norm_det_ramanujanMatrix_of_isFrobeniusRing R hFrob (canonicalUnitOrbitRep_mem R)
    change ‖((canonicalRamanujanMatrix R).det : ℂ)‖ = _ at hnorm
    rw [hdet0, Int.cast_zero, norm_zero] at hnorm
    have hpos : (0 : ℝ) < (Nat.card R : ℝ) ^ ((numUnitOrbits R : ℝ) / 2) :=
      Real.rpow_pos_of_pos (Nat.cast_pos.mpr Nat.card_pos) _
    linarith

end ProductAndCriterion

end Papers.arxiv_2609_30407
