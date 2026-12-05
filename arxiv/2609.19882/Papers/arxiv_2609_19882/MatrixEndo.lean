module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mai Hoang Bien, Peter Vassilev Danchev,
   Mojtaba Ramezan-Nassab, "Generalized $t$-Fine and Quasi $t$-Fine Rings", arXiv:2609.19882,
   https://arxiv.org/abs/2609.19882. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.PolynomialIdentity.Defs.Variety
public import Mathlib.Data.List.TFAE
public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2609_19882.Defs

import PaperLib.Algebra.DivisionRing.PowerAdditivity
import PaperLib.Algebra.PolynomialIdentity.Kaplansky
import PaperLib.GroupTheory.FiniteAbelian.PrimaryUlm
import Mathlib.Algebra.Polynomial.Div
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.SimpleRing.Congr
import Mathlib.RingTheory.ZMod.LocalRing
import Papers.arxiv_2609_19882.FactorExtensions
import Papers.arxiv_2609_19882.FineMatrix

/-!
# Matrix Rings, Polynomial Identity Quotients, and Abelian Group Endomorphism Rings

Generalized $t$-fine polynomial-identity rings modulo their Jacobson radical, matrix rings over
weakly $2$-primal and commutative rings, separating matrix examples over $\mathbb{Q}$ and
$\mathbb{Z}/4\mathbb{Z}$, and characterizations of $t$-fine and generalized $t$-fine endomorphism
rings of abelian groups from Mai Hoang Bien, Peter Vassilev Danchev, and Mojtaba Ramezan-Nassab,
*Generalized $t$-Fine and Quasi $t$-Fine Rings* (`arXiv:2609.19882`), proved in Lean with standard
axioms.

## Main declarations

* PI rings: `exists_quotient_jacobson_ringEquiv_matrix_of_isPI_of_isGeneralizedTFineRing` and
  `isGeneralizedTFineRing_of_quotient_jacobson_ringEquiv_matrix`.
* Matrix rings: `IsWeaklyTwoPrimalRing`, `isWeaklyTwoPrimalRing_iff`,
  `IsWeaklyTwoPrimalRing.toIsNRRing`, `IsWeaklyTwoPrimalRing.of_commRing`,
  `IsWeaklyTwoPrimalRing.of_isReduced`, `isGeneralizedTFineRing_matrix_of_isWeaklyTwoPrimalRing`,
  `scalarCenterRingEquiv`, `isGeneralizedTFineRing_matrix_commRing_tfae`, and
  `isFineRing_matrix_rat_and_isGeneralizedTFineRing_matrix_zmod_four`.
* Abelian group endomorphism rings: `isTFineRing_addMonoidEnd_iff`,
  `card_filter_gt_sub_succ_eq_card_filter_eq`, `endPiZModPrimePowQuotientJacobsonRingEquiv`, and
  `isGeneralizedTFineRing_addMonoidEnd_iff`.

## Source correspondence

In `Generalized_t-Fine_Rings__final.tex`:
* Subsection 2.1, Corollary 2.12 (lines 433–438); Subsection 2.2, Theorem 2.15,
  Corollary 2.16, and Example 2.17 (lines 465–502); Subsection 2.3, `[1, Corollary 12]`, Remark
  2.20, and Theorem 2.21 (`\label{endo}`, lines 698–776).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_19882

universe u

section PolynomialIdentityRings

private lemma wordCoeff_finsupp_sum {R X : Type*} [CommRing R] (M : FreeMonoid X →₀ R)
    (w : FreeMonoid X) :
    FreeAlgebra.wordCoeff (M.sum fun u c ↦ c • (u.toList.map (FreeAlgebra.ι R)).prod) w = M w := by
  classical
  rw [Finsupp.sum, FreeAlgebra.wordCoeff_sum]; by_cases hw : w ∈ M.support
  · rw [Finset.sum_eq_single w]
    · simp
    · intro u _ huw; simp [show w.toList ≠ u.toList from fun h ↦ huw (FreeMonoid.ext h).symm]
    · exact fun h ↦ False.elim (h hw)
  · rw [Finsupp.notMem_support_iff.mp hw, Finset.sum_eq_zero]
    intro u hu; simp [show w.toList ≠ u.toList from fun h ↦ hw (FreeMonoid.ext h ▸ hu)]

private lemma wordCoeff_lift_int_ι {K X : Type*} [CommRing K] (f : FreeAlgebra ℤ X)
    (w : FreeMonoid X) :
    FreeAlgebra.wordCoeff (FreeAlgebra.lift ℤ (FreeAlgebra.ι K) f) w =
      algebraMap ℤ K (FreeAlgebra.wordCoeff f w) := by
  classical
  let M : FreeMonoid X →₀ ℤ := (FreeAlgebra.equivMonoidAlgebraFreeMonoid f).coeff
  have hf_eq : f = M.sum fun u c ↦ c • (u.toList.map (FreeAlgebra.ι ℤ)).prod :=
    FreeAlgebra.ext fun v ↦ (wordCoeff_finsupp_sum M v).symm
  have hlift : FreeAlgebra.lift ℤ (FreeAlgebra.ι K) f =
      M.sum fun u c ↦ (algebraMap ℤ K c) • (u.toList.map (FreeAlgebra.ι K)).prod := by
    conv_lhs => rw [hf_eq]
    rw [map_finsuppSum]; refine Finsupp.sum_congr fun u _ ↦ ?_
    rw [map_zsmul, ← Int.cast_smul_eq_zsmul K (M u), map_list_prod, List.map_map]; simp
  rw [hlift, Finsupp.sum, FreeAlgebra.wordCoeff_sum]; by_cases hw : w ∈ M.support
  · rw [Finset.sum_eq_single w]
    · simp [FreeAlgebra.wordCoeff_def, M]
    · intro u _ huw; simp [show w.toList ≠ u.toList from fun h ↦ huw (FreeMonoid.ext h).symm]
    · exact fun h ↦ False.elim (h hw)
  · have hw0 : FreeAlgebra.wordCoeff f w = 0 := Finsupp.notMem_support_iff.mp hw
    rw [hw0, map_zero, Finset.sum_eq_zero]
    intro u hu; simp [show w.toList ≠ u.toList from fun h ↦ hw (FreeMonoid.ext h ▸ hu)]

private lemma finite_range_eval₂RingHom_monic {A R : Type*} [CommRing A] [Finite A] [Ring R]
    (g : A →+* R) (x : R) (hcomm : ∀ a : A, Commute (g a) x) {P : Polynomial A} (hP : P.Monic)
    (hPx : Polynomial.eval₂ g x P = 0) : Finite (Polynomial.eval₂RingHom' g x hcomm).range := by
  let φ : Polynomial A →+* R := Polynomial.eval₂RingHom' g x hcomm
  rcases subsingleton_or_nontrivial A with _ | _
  · have : Subsingleton R :=
      subsingleton_of_zero_eq_one (by simpa using congrArg g (Subsingleton.elim (0 : A) 1))
    exact Finite.of_subsingleton
  · let m : ℕ := P.natDegree
    let liftVec : (Fin m → A) → φ.range := fun v ↦
      ⟨φ (∑ i : Fin m, Polynomial.monomial (i : ℕ) (v i)), ⟨_, rfl⟩⟩
    refine Finite.of_surjective liftVec fun ⟨_, Q, rfl⟩ ↦ ?_; let rem : Polynomial A := Q %ₘ P
    refine ⟨fun i ↦ rem.coeff (i : ℕ), Subtype.ext ?_⟩
    change φ (∑ i : Fin m, Polynomial.monomial (i : ℕ) (rem.coeff (i : ℕ))) = φ Q
    have hrem : ∑ i : Fin m, Polynomial.monomial (i : ℕ) (rem.coeff (i : ℕ)) = rem := by
      ext k; rw [← Polynomial.lcoeff_apply, map_sum]
      simp only [Polynomial.lcoeff_apply, Polynomial.coeff_monomial]; by_cases hk : k < m
      · rw [Finset.sum_eq_single ⟨k, hk⟩]
        · simp
        · rintro ⟨j, _⟩ _ hne; simp [show j ≠ k from fun h ↦ hne (Fin.ext h)]
        · exact fun hmem ↦ False.elim (hmem (Finset.mem_univ _))
      · rw [Finset.sum_eq_zero]
        · symm; by_contra hcoeff
          have hlt :=
            Polynomial.degree_eq_natDegree hP.ne_zero ▸ Polynomial.degree_modByMonic_lt Q hP
          exact hk (WithBot.coe_lt_coe.mp
            (lt_of_le_of_lt (Polynomial.le_degree_of_ne_zero hcoeff) hlt))
        · rintro ⟨j, _⟩ _; simp [show (j : ℕ) ≠ k by omega]
    have hφP : φ P = 0 := hPx
    rw [hrem, ← Polynomial.modByMonic_add_div Q P, map_add, map_mul, hφP, zero_mul, add_zero]

private lemma exists_pow_eq_one_of_isIntegral_of_locallyFinite {Z D : Type*} [Field Z]
    [IsLocallyFiniteField Z] [DivisionRing D] [Algebra Z D] {x : D} (hx_ne : x ≠ 0)
    (hx_int : IsIntegral Z x) : ∃ k : ℕ, 1 ≤ k ∧ x ^ k = 1 := by
  classical
  obtain ⟨P, hP_monic, hPx⟩ := hx_int
  let S₀ : Finset Z := (Finset.range (P.natDegree + 1)).image P.coeff
  let A₀ : Subring Z := Subring.closure (S₀ : Set Z)
  have : Finite A₀ := IsLocallyFiniteField.finite_subringClosure S₀
  have hmem : ∀ k : ℕ, P.coeff k ∈ A₀ := fun k ↦ by
    by_cases hk : k < P.natDegree + 1
    · exact Subring.subset_closure (Finset.mem_image_of_mem P.coeff (Finset.mem_range.mpr hk))
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]; exact A₀.zero_mem
  let P₀ : Polynomial A₀ :=
    ∑ i ∈ Finset.range (P.natDegree + 1), Polynomial.monomial i ⟨P.coeff i, hmem i⟩
  have hP₀_c : ∀ k : ℕ, (P₀.coeff k : Z) = P.coeff k := fun k ↦ by
    rw [← Polynomial.lcoeff_apply, map_sum]; simp only [Polynomial.lcoeff_apply,
      Polynomial.coeff_monomial]; by_cases hk : k < P.natDegree + 1
    · rw [Finset.sum_eq_single k]
      · simp
      · intro j _ hjk; simp [hjk]
      · exact fun h ↦ False.elim (h (Finset.mem_range.mpr hk))
    · rw [Finset.sum_eq_zero, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
      · rfl
      · intro j hj; rw [Finset.mem_range] at hj; simp [show j ≠ k by omega]
  have hP₀_map : P₀.map A₀.subtype = P := by ext k; rw [Polynomial.coeff_map]; exact hP₀_c k
  have : Nontrivial A₀ := ⟨⟨1, 0, Subtype.coe_ne_coe.mp one_ne_zero⟩⟩
  have hdeg_le : P₀.natDegree ≤ P.natDegree := Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
    fun k hk ↦ Subtype.ext ((hP₀_c k).trans (Polynomial.coeff_eq_zero_of_natDegree_lt hk))
  have htop : P₀.coeff P.natDegree = 1 := Subtype.ext ((hP₀_c _).trans hP_monic.leadingCoeff)
  have hdeg_eq : P₀.natDegree = P.natDegree :=
    le_antisymm hdeg_le (Polynomial.le_natDegree_of_ne_zero (htop ▸ one_ne_zero))
  have hP₀_monic : P₀.Monic := by rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg_eq, htop]
  let g : A₀ →+* D := (algebraMap Z D).comp A₀.subtype
  have hcomm : ∀ a : A₀, Commute (g a) x := fun a ↦ Algebra.commutes (A₀.subtype a) x
  have hP₀x : Polynomial.eval₂ g x P₀ = 0 := by
    rw [← Polynomial.eval₂_map A₀.subtype (algebraMap Z D) x, hP₀_map]; exact hPx
  let φ : Polynomial A₀ →+* D := Polynomial.eval₂RingHom' g x hcomm
  have : Finite φ.range := finite_range_eval₂RingHom_monic g x hcomm hP₀_monic hP₀x
  have hx_mem : x ∈ φ.range := ⟨Polynomial.X, by simp [φ]⟩
  obtain ⟨i, j, hij_ne, hij_eq⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun n : ℕ ↦ (⟨x ^ n, φ.range.pow_mem hx_mem n⟩ : φ.range))
  obtain ⟨a, b, hab, hab_eq⟩ : ∃ a b : ℕ, a < b ∧ x ^ a = x ^ b :=
    (lt_or_gt_of_ne hij_ne).elim (fun h ↦ ⟨i, j, h, congrArg Subtype.val hij_eq⟩)
      fun h ↦ ⟨j, i, h, (congrArg Subtype.val hij_eq).symm⟩
  refine ⟨b - a, by omega, mul_left_cancel₀ (pow_ne_zero a hx_ne) ?_⟩
  rw [← pow_add, Nat.add_sub_of_le hab.le, ← hab_eq, mul_one]

/-- If $R$ is a generalized $t$-fine polynomial-identity ring, then $R / \mathrm{J}(R) \simeq
\mathbb{M}_n(F)$ for some positive integer $n$ and locally finite field $F$. -/
theorem exists_quotient_jacobson_ringEquiv_matrix_of_isPI_of_isGeneralizedTFineRing
    {R : Type u} [Ring R] [Algebra.IsPI ℤ R] [IsGeneralizedTFineRing R] :
    ∃ (F : Type u) (_ : Field F) (_ : IsLocallyFiniteField F) (n : ℕ),
      0 < n ∧ Nonempty ((R ⧸ Ring.jacobson R) ≃+* Matrix (Fin n) (Fin n) F) := by
  let S := R ⧸ Ring.jacobson R
  have : IsTFineRing S := isTFineRing_quotient_jacobson_of_isGeneralizedTFineRing
  have : Algebra.IsPI ℤ S := Algebra.IsPI.of_surjective
    (Ideal.Quotient.mk (Ring.jacobson R)).toIntAlgHom Ideal.Quotient.mk_surjective
  let Z := Subring.center S; let _ : Field Z := (IsSimpleRing.isField_center S).toField
  have : IsLocallyFiniteField Z := isLocallyFiniteField_iff_isMulTorsion_units.mpr
    (isLocalRing_center_and_isMulTorsion_units_of_isGeneralizedTFineRing (R := S)).2
  obtain ⟨f, ⟨w, hw⟩, hsat_f⟩ := Algebra.isPI_iff.mp (inferInstance : Algebra.IsPI ℤ S)
  let fZ : FreeAlgebra Z ℕ := FreeAlgebra.lift ℤ (FreeAlgebra.ι Z) f
  have hfZ_ne : fZ ≠ 0 := fun h0 ↦ (hw.map (algebraMap ℤ Z)).ne_zero <| by
    rw [← wordCoeff_lift_int_ι f w]; change fZ.wordCoeff w = 0; rw [h0, FreeAlgebra.wordCoeff_zero]
  have hsat_fZ : Algebra.SatisfiesPoly Z S fZ := fun v ↦ by
    have hcomp : ((FreeAlgebra.lift Z v).restrictScalars ℤ).comp
        (FreeAlgebra.lift ℤ (FreeAlgebra.ι Z)) = FreeAlgebra.lift ℤ v := by ext x; simp
    exact (DFunLike.congr_fun hcomp f).trans (hsat_f v)
  have : Algebra.IsCentral Z S := ⟨fun x hx ↦
    ⟨⟨x, Subring.mem_center_iff.mpr fun g ↦ Subalgebra.mem_center_iff.mp hx g⟩, rfl⟩⟩
  obtain ⟨_, _, n, D, hD_div, hD_alg, hn_pos, _, ⟨eSD⟩⟩ :=
    IsLeftPrimitiveRing.exists_algEquiv_matrix_divisionRing_of_satisfiesPoly (K := Z)
      hfZ_ne le_rfl hsat_fZ
  let _ : DivisionRing D := hD_div; let _ : Algebra Z D := hD_alg
  have : Nonempty (Fin n) := ⟨⟨0, hn_pos⟩⟩
  have : Algebra.IsCentral Z (Matrix (Fin n) (Fin n) D) := Algebra.IsCentral.of_algEquiv Z S _ eSD
  have : Algebra.IsCentral Z D := Algebra.IsCentral.of_matrix Z D (Fin n)
  have hscal_inj : Function.Injective
      (Matrix.scalarAlgHom (Fin n) Z : D →ₐ[Z] Matrix (Fin n) (Fin n) D) :=
    fun _ _ h ↦ Matrix.scalar_inj.mp (by simpa only [Matrix.scalarAlgHom_apply] using h)
  have hsat_D : Algebra.SatisfiesPoly Z D fZ :=
    (eSD.satisfiesPoly_iff.mp hsat_fZ).of_injective _ hscal_inj
  obtain ⟨_, _, _, _, _⟩ :=
    DivisionRing.finiteDimensional_center_of_satisfiesPoly (K := Z) (D := D) hfZ_ne le_rfl hsat_D
  have hpow_one : ∀ x : D, x ≠ 0 → ∃ k : ℕ, 1 ≤ k ∧ x ^ k = 1 := fun x hx ↦
    exists_pow_eq_one_of_isIntegral_of_locallyFinite hx (Algebra.IsIntegral.isIntegral (R := Z) x)
  have hZtop : Subring.center D = ⊤ := DivisionRing.center_eq_top_of_exists_pow_eq_one hpow_one
  let instFieldD : Field D := { (inferInstance : DivisionRing D) with
    mul_comm := fun a b ↦ (Subring.mem_center_iff.mp (hZtop ▸ Subring.mem_top a) b).symm }
  have instLFFD : @IsLocallyFiniteField D instFieldD := by
    let _ : Field D := instFieldD; refine isLocallyFiniteField_iff_isMulTorsion_units.mpr fun u ↦ ?_
    obtain ⟨k, hk, huk⟩ := hpow_one (u : D) u.ne_zero
    exact isOfFinOrder_iff_pow_eq_one.mpr ⟨k, hk, Units.ext (by simpa using huk)⟩
  exact ⟨D, instFieldD, instLFFD, n, hn_pos, ⟨eSD.toRingEquiv⟩⟩

/-- If $\mathrm{J}(R)$ is nil and $R / \mathrm{J}(R) \simeq \mathbb{M}_n(F)$ for some positive
integer $n$ and locally finite field $F$, then $R$ is a generalized $t$-fine ring. -/
theorem isGeneralizedTFineRing_of_quotient_jacobson_ringEquiv_matrix {R : Type*} [Ring R]
    {F : Type*} [Field F] [IsLocallyFiniteField F] {n : ℕ} (hn : 0 < n)
    (hJ : ∀ x ∈ Ring.jacobson R, IsNilpotent x)
    (he : Nonempty ((R ⧸ Ring.jacobson R) ≃+* Matrix (Fin n) (Fin n) F)) :
    IsGeneralizedTFineRing R := by
  obtain ⟨e⟩ := he; have : IsTFineRing (R ⧸ Ring.jacobson R) :=
    (RingEquiv.isTFineRing_iff e).mpr (IsLocallyFiniteField.isTFineRing_matrix F hn)
  exact isGeneralizedTFineRing_of_isTFineRing_quotient_jacobson hJ

end PolynomialIdentityRings

/-! ### 2. Weakly $2$-primal matrix rings, commutative equivalences, and separating examples -/

/-- A ring $R$ is *weakly $2$-primal* if its Levitzki radical equals $\mathrm{Nil}(R)$. -/
class IsWeaklyTwoPrimalRing (R : Type*) [Ring R] : Prop where
  /-- Exact set equality between the Levitzki radical and `nilpotentSet R`. -/
  levitzkiRadical_eq : (Ring.levitzkiRadical R : Set R) = nilpotentSet R

section WeaklyTwoPrimalAndMatrices

/-- `IsWeaklyTwoPrimalRing R` holds iff every nilpotent element lies in `Ring.levitzkiRadical R`. -/
theorem isWeaklyTwoPrimalRing_iff {R : Type*} [Ring R] :
    IsWeaklyTwoPrimalRing R ↔ ∀ x : R, IsNilpotent x → x ∈ Ring.levitzkiRadical R := by
  refine ⟨fun ⟨h⟩ x hx ↦ ?_, fun h ↦ ⟨Set.ext fun x ↦ ⟨fun hx ↦ ?_, fun hx ↦ h x ?_⟩⟩⟩
  · have hx' : x ∈ nilpotentSet R := mem_nilpotentSet_iff.mpr hx; rwa [← h] at hx'
  · exact mem_nilpotentSet_iff.mpr
      ((Ring.isLocallyNilpotent_levitzkiRadical (R := R)).isNilpotent_of_mem hx)
  · exact mem_nilpotentSet_iff.mp hx

/-- Every weakly $2$-primal ring is an NR ring. -/
instance IsWeaklyTwoPrimalRing.toIsNRRing {R : Type*} [Ring R] [IsWeaklyTwoPrimalRing R] :
    IsNRRing R := isNRRing_iff.mpr fun _ _ ha hb ↦
  (Ring.isLocallyNilpotent_levitzkiRadical (R := R)).isNilpotent_of_mem <|
    (Ring.levitzkiRadical R).add_mem (isWeaklyTwoPrimalRing_iff.mp inferInstance _ ha)
      (isWeaklyTwoPrimalRing_iff.mp inferInstance _ hb)

/-- Every $2$-primal ring (`Ring.IsTwoPrimal`) is weakly $2$-primal. -/
instance IsWeaklyTwoPrimalRing.of_isTwoPrimal {R : Type*} [Ring R] [Ring.IsTwoPrimal R] :
    IsWeaklyTwoPrimalRing R := isWeaklyTwoPrimalRing_iff.mpr fun _ hx ↦
  Ring.primeRadical_le_levitzkiRadical R (Ring.IsTwoPrimal.mem_primeRadical_of_isNilpotent hx)

/-- Every commutative ring is weakly $2$-primal. -/
theorem IsWeaklyTwoPrimalRing.of_commRing (C : Type*) [CommRing C] : IsWeaklyTwoPrimalRing C :=
  inferInstance

/-- Every reduced ring is weakly $2$-primal. -/
theorem IsWeaklyTwoPrimalRing.of_isReduced (A : Type*) [Ring A] [IsReduced A] :
    IsWeaklyTwoPrimalRing A := inferInstance

private lemma isNilpotent_matrix_of_isLocallyNilpotent {R : Type*} [Ring R] {I : Ideal R}
    (hI : I.IsLocallyNilpotent) {n : ℕ} {A : Matrix (Fin n) (Fin n) R}
    (hA : ∀ i j : Fin n, A i j ∈ I) : IsNilpotent A := by
  classical
  let S : Finset R := Finset.univ.biUnion fun i : Fin n ↦ Finset.univ.image fun j : Fin n ↦ A i j
  have hS_sub : (S : Set R) ⊆ I := fun x hx ↦ by
    simp only [S, Finset.mem_coe, Finset.mem_biUnion, Finset.mem_univ, Finset.mem_image,
      true_and] at hx; obtain ⟨i, j, rfl⟩ := hx; exact hA i j
  obtain ⟨m, hm⟩ := Ideal.isLocallyNilpotent_iff.mp hI S hS_sub
  let P : ℕ → AddSubgroup R := fun r ↦
    AddSubgroup.closure {x : R | ∃ l : List R, l.length = r ∧ (∀ y ∈ l, y ∈ S) ∧ l.prod = x}
  have hpow_mem : ∀ (r : ℕ) (i j : Fin n), (A ^ r) i j ∈ P r := by
    intro r; induction r with
    | zero =>
      intro i j; rw [pow_zero, Matrix.one_apply]; split_ifs
      · exact AddSubgroup.subset_closure ⟨[], rfl, by simp, rfl⟩
      · exact (P 0).zero_mem
    | succ r ih =>
      intro i j; rw [pow_succ', Matrix.mul_apply]; refine (P (r + 1)).sum_mem fun k _ ↦ ?_
      have hAiS : A i k ∈ S := Finset.mem_biUnion.mpr
        ⟨i, Finset.mem_univ i, Finset.mem_image_of_mem _ (Finset.mem_univ k)⟩
      exact AddSubgroup.closure_induction
        (fun x ⟨l, hlen, hlS, hprod⟩ ↦ AddSubgroup.subset_closure
          ⟨A i k :: l, by simp [hlen],
            fun y hy ↦ (List.mem_cons.mp hy).elim (fun h ↦ h ▸ hAiS) (hlS y), by simp [hprod]⟩)
        (by rw [mul_zero]; exact (P (r + 1)).zero_mem)
        (fun _ _ _ _ hx hy ↦ by rw [mul_add]; exact (P (r + 1)).add_mem hx hy)
        (fun _ _ hx ↦ by rw [mul_neg]; exact (P (r + 1)).neg_mem hx) (ih k j)
  refine ⟨m, Matrix.ext fun i j ↦ ?_⟩; rw [Matrix.zero_apply]
  exact AddSubgroup.closure_induction
    (fun _ ⟨l, hlen, hlS, hprod⟩ ↦ hprod.symm.trans (hm l hlen hlS))
    rfl (fun _ _ _ _ hx hy ↦ by rw [hx, hy, add_zero]) (fun _ _ hx ↦ by rw [hx, neg_zero])
    (hpow_mem m i j)

/-- If $R$ is a weakly $2$-primal generalized $t$-fine ring and $n > 0$, then $\mathbb{M}_n(R)$ is
also generalized $t$-fine. -/
theorem isGeneralizedTFineRing_matrix_of_isWeaklyTwoPrimalRing {R : Type*} [Ring R]
    [IsWeaklyTwoPrimalRing R] [IsGeneralizedTFineRing R] {n : ℕ} (hn : 0 < n) :
    IsGeneralizedTFineRing (Matrix (Fin n) (Fin n) R) := by
  have : IsTFineRing (R ⧸ Ring.jacobson R) :=
    isTFineRing_quotient_jacobson_of_isGeneralizedTFineRing
  have : IsTFineRing (Matrix (Fin n) (Fin n) (R ⧸ Ring.jacobson R)) := IsTFineRing.matrix hn
  have : IsTFineRing (Matrix (Fin n) (Fin n) R ⧸ Ring.jacobson (Matrix (Fin n) (Fin n) R)) :=
    (RingEquiv.isTFineRing_iff (matrixQuotientJacobsonRingEquiv R n)).mpr inferInstance
  have hJR_loc : (Ring.jacobson R).IsLocallyNilpotent :=
    (Ring.isLocallyNilpotent_levitzkiRadical (R := R)).mono fun x hx ↦
      isWeaklyTwoPrimalRing_iff.mp inferInstance x
        (isNilpotent_mem_jacobson_of_isNRRing_of_isGeneralizedTFineRing hx)
  exact isGeneralizedTFineRing_of_isTFineRing_quotient_jacobson fun _ hA ↦
    isNilpotent_matrix_of_isLocallyNilpotent hJR_loc (mem_jacobson_matrix_iff.mp hA)

/-- Canonical ring isomorphism $R \simeq C(\mathbb{M}_n(R))$ for commutative $R$ and $n \ge 1$. -/
@[expose] def scalarCenterRingEquiv (R : Type*) [CommRing R] {n : ℕ} (hn : 1 ≤ n) :
    R ≃+* Subring.center (Matrix (Fin n) (Fin n) R) where
  toFun r := ⟨Matrix.scalar (Fin n) r, Subring.mem_center_iff.mpr fun _ ↦ by ext; simp [mul_comm]⟩
  invFun M := M.1 ⟨0, hn⟩ ⟨0, hn⟩; left_inv _ := by simp
  right_inv M := Subtype.ext <| Matrix.ext fun i j ↦ by
    by_cases hij : i = j
    · subst hij; simpa using (congrFun (congrFun
        (Subring.mem_center_iff.mp M.2 (Matrix.single ⟨0, hn⟩ i (1 : R))) ⟨0, hn⟩) i).symm
    · simpa [hij, Ne.symm hij] using (congrFun (congrFun
        (Subring.mem_center_iff.mp M.2 (Matrix.single i i (1 : R))) i) j).symm
  map_mul' r s := Subtype.ext (map_mul (Matrix.scalar (Fin n)) r s)
  map_add' r s := Subtype.ext (map_add (Matrix.scalar (Fin n)) r s)

/-- Underlying matrix of `scalarCenterRingEquiv R hn r`. -/
@[simp, grind =] theorem scalarCenterRingEquiv_apply_coe (R : Type*) [CommRing R] {n : ℕ}
    (hn : 1 ≤ n) (r : R) :
    (scalarCenterRingEquiv R hn r : Matrix (Fin n) (Fin n) R) = Matrix.scalar (Fin n) r := rfl

/-- Evaluation of `(scalarCenterRingEquiv R hn).symm` at `(0, 0)`. -/
@[simp, grind =] theorem scalarCenterRingEquiv_symm_apply (R : Type*) [CommRing R] {n : ℕ}
    (hn : 1 ≤ n) (M : Subring.center (Matrix (Fin n) (Fin n) R)) :
    (scalarCenterRingEquiv R hn).symm M = M.1 ⟨0, hn⟩ ⟨0, hn⟩ := rfl

/-- Over a commutative ring $R$ and $n \ge 1$, $\mathbb{M}_n(R)$ is generalized $t$-fine iff $R$ is
generalized $t$-fine iff $R$ is local with torsion unit group. -/
theorem isGeneralizedTFineRing_matrix_commRing_tfae (R : Type*) [CommRing R] {n : ℕ} (hn : 1 ≤ n) :
    [IsGeneralizedTFineRing (Matrix (Fin n) (Fin n) R), IsGeneralizedTFineRing R,
     IsLocalRing R ∧ IsMulTorsion Rˣ].TFAE := by
  tfae_have 1 → 3 := fun h1 ↦ by
    have : IsGeneralizedTFineRing (Matrix (Fin n) (Fin n) R) := h1
    obtain ⟨hlocZ, htorZ⟩ := isLocalRing_center_and_isMulTorsion_units_of_isGeneralizedTFineRing
      (R := Matrix (Fin n) (Fin n) R)
    let e := scalarCenterRingEquiv R hn
    have hlocR : IsLocalRing R := @IsLocalRing.of_nonunits_add R _ e.toRingHom.domain_nontrivial
      fun a b ha hb hab ↦ by
        have haJ : e a ∈ Ring.jacobson _ := TauCeti.IsLocalRing.mem_jacobson_iff_not_isUnit.mpr
          fun hu ↦ ha (by simpa using hu.map e.symm.toRingHom)
        have hbJ : e b ∈ Ring.jacobson _ := TauCeti.IsLocalRing.mem_jacobson_iff_not_isUnit.mpr
          fun hu ↦ hb (by simpa using hu.map e.symm.toRingHom)
        exact TauCeti.IsLocalRing.mem_jacobson_iff_not_isUnit.mp
          ((Ring.jacobson _).add_mem haJ hbJ) (by simpa [map_add] using hab.map e.toRingHom)
    refine ⟨hlocR, fun u ↦ ?_⟩
    have hu_eq : Units.map e.symm.toMonoidHom (Units.map e.toMonoidHom u) = u :=
      Units.ext (e.symm_apply_apply (u : R))
    exact hu_eq ▸ (Units.map e.symm.toMonoidHom).isOfFinOrder (htorZ (Units.map e.toMonoidHom u))
  tfae_have 3 → 2 := fun h3 ↦
    (isGeneralizedTFineRing_iff_isLocalRing_and_isMulTorsion_units_of_isNRRing (R := R)).mpr h3
  tfae_have 2 → 1 := fun h2 ↦ by
    have : IsGeneralizedTFineRing R := h2
    exact isGeneralizedTFineRing_matrix_of_isWeaklyTwoPrimalRing hn
  tfae_finish

/-- For $n > 0$, $\mathbb{M}_n(\mathbb{Q})$ is fine but not generalized $t$-fine, while
$\mathbb{M}_n(\mathbb{Z}/4\mathbb{Z})$ is generalized $t$-fine but not fine. -/
theorem isFineRing_matrix_rat_and_isGeneralizedTFineRing_matrix_zmod_four {n : ℕ} (hn : 0 < n) :
    (IsFineRing (Matrix (Fin n) (Fin n) ℚ) ∧ ¬ IsGeneralizedTFineRing (Matrix (Fin n) (Fin n) ℚ)) ∧
      (IsGeneralizedTFineRing (Matrix (Fin n) (Fin n) (ZMod 4)) ∧
        ¬ IsFineRing (Matrix (Fin n) (Fin n) (ZMod 4))) := by
  refine ⟨⟨Field.isFineRing_matrix ℚ hn, fun hGTF ↦ ?_⟩, ⟨by
    have : IsGeneralizedTFineRing (ZMod 4) := isGeneralizedTFineRing_zmod_four_and_not_isFineRing.1
    exact isGeneralizedTFineRing_matrix_of_isWeaklyTwoPrimalRing hn, fun hFine ↦ ?_⟩⟩
  · have : IsGeneralizedTFineRing (Matrix (Fin n) (Fin n) ℚ) := hGTF
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    have hpos : 0 < ringChar (Matrix (Fin n) (Fin n) ℚ) := ringChar_pos_of_isGeneralizedTFineRing
    have hcast : ((ringChar (Matrix (Fin n) (Fin n) ℚ) : ℕ) : ℚ) = 0 :=
      (Matrix.scalar_inj (n := Fin n)).mp
        (by rw [map_natCast, ringChar.Nat.cast_ringChar, map_zero])
    exact hpos.ne' (Nat.cast_eq_zero.mp hcast)
  · have : IsFineRing (Matrix (Fin n) (Fin n) (ZMod 4)) := hFine
    have hJ0 : Ring.jacobson (Matrix (Fin n) (Fin n) (ZMod 4)) = ⊥ :=
      jacobson_eq_bot_of_isSimpleRing
    let A : Matrix (Fin n) (Fin n) (ZMod 4) := Matrix.scalar (Fin n) (2 : ZMod 4)
    have hAJ : A ∈ Ring.jacobson (Matrix (Fin n) (Fin n) (ZMod 4)) :=
      mem_jacobson_matrix_iff.mpr fun i j ↦ by
        by_cases hij : i = j
        · subst hij; simpa [A] using Ring.two_mem_jacobson_zmod_four
        · simp [A, hij]
    have hA0 : A = 0 := Ideal.mem_bot.mp (hJ0 ▸ hAJ)
    have h20 : (2 : ZMod 4) = 0 := by simpa [A] using congrFun (congrFun hA0 ⟨0, hn⟩) ⟨0, hn⟩
    exact (by decide : (2 : ZMod 4) ≠ 0) h20

end WeaklyTwoPrimalAndMatrices

section AbelianGroupEndomorphisms

private def addEquivEndRingEquiv {G H : Type*} [AddCommGroup G] [AddCommGroup H] (e : G ≃+ H) :
    AddMonoid.End G ≃+* AddMonoid.End H where
  toFun f := e.toAddMonoidHom.comp (f.comp e.symm.toAddMonoidHom)
  invFun g := e.symm.toAddMonoidHom.comp (g.comp e.toAddMonoidHom)
  left_inv f := AddMonoidHom.ext fun x ↦ by
    change e.symm (e (f (e.symm (e x)))) = f x; rw [e.symm_apply_apply, e.symm_apply_apply]
  right_inv g := AddMonoidHom.ext fun y ↦ by
    change e (e.symm (g (e (e.symm y)))) = g y; rw [e.apply_symm_apply, e.apply_symm_apply]
  map_mul' f₁ f₂ := AddMonoidHom.ext fun y ↦ by
    change e ((f₁ * f₂) (e.symm y)) = e (f₁ (e.symm (e (f₂ (e.symm y))))); rw [e.symm_apply_apply]
    rfl
  map_add' f₁ f₂ := AddMonoidHom.ext fun y ↦ map_add e (f₁ (e.symm y)) (f₂ (e.symm y))

@[instance_reducible] private def zmodModuleOfNsmulEqZero {N : ℕ} [NeZero N] {M : Type*}
    [AddCommGroup M] (hkill : ∀ x : M, N • x = 0) : Module (ZMod N) M :=
  have hmod : ∀ (n : ℕ) (x : M), (n % N) • x = n • x := fun n x ↦ by
    conv_rhs => rw [← Nat.div_add_mod n N]
    rw [add_nsmul, mul_comm, mul_nsmul', hkill x, nsmul_zero, zero_add]
  { smul := fun c x ↦ c.val • x
    one_smul := fun x ↦ (by
      change (1 : ZMod N).val • x = x; rw [← Nat.cast_one, ZMod.val_natCast, hmod 1 x, one_nsmul])
    mul_smul := fun a b x ↦ (by
      change (a * b).val • x = a.val • (b.val • x); rw [ZMod.val_mul, hmod, mul_nsmul'])
    smul_zero := fun a ↦ nsmul_zero a.val, smul_add := fun a x y ↦ nsmul_add x y a.val,
    add_smul := fun a b x ↦ (by
      change (a + b).val • x = a.val • x + b.val • x; rw [ZMod.val_add, hmod, add_nsmul])
    zero_smul := fun x ↦ (by change (0 : ZMod N).val • x = 0; rw [ZMod.val_zero, zero_nsmul]) }

private def addMonoidEndEquivModuleEndZMod (N : ℕ) [NeZero N] (M : Type*) [AddCommGroup M]
    [Module (ZMod N) M] : AddMonoid.End M ≃+* Module.End (ZMod N) M where
  toFun f := { toAddHom := f.toAddHom, map_smul' := fun c x ↦ (by
    let g : M →+ M := f; change g (c • x) = c • g x
    rw [← ZMod.natCast_zmod_val c, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul, ← map_nsmul]) }
  invFun g := g.toAddMonoidHom
  left_inv _ := rfl; right_inv _ := rfl; map_mul' _ _ := rfl; map_add' _ _ := rfl

private noncomputable def endVecZModRingEquivMatrix (N : ℕ) [NeZero N] (n : ℕ) :
    AddMonoid.End (Fin n → ZMod N) ≃+* Matrix (Fin n) (Fin n) (ZMod N) :=
  (addMonoidEndEquivModuleEndZMod N (Fin n → ZMod N)).trans
    (LinearMap.toMatrixAlgEquiv' (R := ZMod N) (n := Fin n)).toRingEquiv

private lemma natCast_end_apply {G : Type*} [AddCommGroup G] (k : ℕ) (x : G) :
    ((k : AddMonoid.End G)) x = k • x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.cast_add, Nat.cast_one]; change (k : AddMonoid.End G) x + x = (k + 1) • x
    rw [ih, add_nsmul, one_nsmul]

private lemma nontrivial_of_nontrivial_end {G : Type*} [AddCommGroup G]
    [Nontrivial (AddMonoid.End G)] : Nontrivial G :=
  by_contra fun hsub ↦ (one_ne_zero : (1 : AddMonoid.End G) ≠ 0) <| by
    have := not_nontrivial_iff_subsingleton.mp hsub
    exact AddMonoidHom.ext fun _ ↦ Subsingleton.elim _ _

/-- For an additive abelian group $G$, $\mathrm{End}(G)$ (`AddMonoid.End G`) is $t$-fine iff
$G \simeq (\mathbb{Z}/p\mathbb{Z})^n$ for some prime $p$ and $n > 0$. -/
theorem isTFineRing_addMonoidEnd_iff (G : Type u) [AddCommGroup G] :
    IsTFineRing (AddMonoid.End G) ↔
      ∃ (p n : ℕ), p.Prime ∧ 0 < n ∧ Nonempty (G ≃+ (Fin n → ZMod p)) := by
  refine ⟨fun hTF ↦ ?_, fun ⟨p, n, hp, hn, ⟨e⟩⟩ ↦ ?_⟩
  · have : IsTFineRing (AddMonoid.End G) := hTF
    have : Nontrivial (AddMonoid.End G) := IsTFineRing.nontrivial (AddMonoid.End G)
    have : Nontrivial G := nontrivial_of_nontrivial_end; let p : ℕ := ringChar (AddMonoid.End G)
    have hp_pos : 0 < p := ringChar_pos_of_isGeneralizedTFineRing
    let Z := Subring.center (AddMonoid.End G)
    let _ : Field Z := (IsSimpleRing.isField_center (AddMonoid.End G)).toField
    have : CharP Z p := Z.subtype.charP Subtype.val_injective p
    have hp : p.Prime := (CharP.char_is_prime_or_zero Z p).resolve_right hp_pos.ne'
    let _ : Fact p.Prime := ⟨hp⟩; have hkill : ∀ x : G, p • x = 0 := fun x ↦ by
      rw [← natCast_end_apply p x, ringChar.Nat.cast_ringChar]; rfl
    let _ : Module (ZMod p) G := zmodModuleOfNsmulEqZero hkill
    have hSimple : IsSimpleRing (Module.End (ZMod p) G) :=
      IsSimpleRing.of_ringEquiv (addMonoidEndEquivModuleEndZMod p G) inferInstance
    have : Module.Finite (ZMod p) G := by_contra fun hinf ↦
      (Module.End.not_isSimpleRing_of_not_finite (ZMod p) G hinf).2 hSimple
    have : Module.Free (ZMod p) G := Module.Free.of_divisionRing (ZMod p) G
    exact ⟨p, Module.finrank (ZMod p) G, hp, Module.finrank_pos,
      ⟨(Module.finBasis (ZMod p) G).equivFun.toAddEquiv⟩⟩
  · let _ : Fact p.Prime := ⟨hp⟩
    exact (RingEquiv.isTFineRing_iff ((addEquivEndRingEquiv e).trans
      (endVecZModRingEquivMatrix p n))).mpr (IsLocallyFiniteField.isTFineRing_matrix (ZMod p) hn)

section EndPiZModPrimePow

/-- For $r : \iota \to \mathbb{N}$ and $s \in \mathbb{N}$, $|\{j \mid r_j > s\}| -
|\{j \mid r_j > s + 1\}| = |\{j \mid r_j = s + 1\}|$. -/
theorem card_filter_gt_sub_succ_eq_card_filter_eq {ι : Type*} [Fintype ι] (r : ι → ℕ) (s : ℕ) :
    (Finset.univ.filter (fun j : ι ↦ s < r j)).card -
        (Finset.univ.filter (fun j : ι ↦ s + 1 < r j)).card =
      (Finset.univ.filter (fun j : ι ↦ r j = s + 1)).card := by
  classical
  have hunion : Finset.univ.filter (fun j : ι ↦ s < r j) =
      Finset.univ.filter (fun j : ι ↦ r j = s + 1) ∪
        Finset.univ.filter (fun j : ι ↦ s + 1 < r j) := by
    ext j; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; omega
  rw [hunion, Finset.card_union_of_disjoint
    (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega)]; omega

private def zmodVecModPrimeHom (p r m : ℕ) (hr : 0 < r) :
    (Fin m → ZMod (p ^ r)) →+ (Fin m → ZMod p) where
  toFun v a := ZMod.castHom (dvd_pow_self p hr.ne') (ZMod p) (v a)
  map_zero' := funext fun _ ↦ map_zero _; map_add' v₁ v₂ := funext fun a ↦ map_add _ (v₁ a) (v₂ a)

private lemma zmodVecModPrimeHom_eq_zero_iff {p r m : ℕ} (hp : p.Prime) (hr : 0 < r)
    {v : Fin m → ZMod (p ^ r)} :
    zmodVecModPrimeHom p r m hr v = 0 ↔ ∃ u : Fin m → ZMod (p ^ r), v = p • u := by
  have : NeZero (p ^ r) := ⟨pow_ne_zero r hp.ne_zero⟩; have : NeZero p := ⟨hp.ne_zero⟩
  refine ⟨fun h0 ↦ ?_, fun ⟨u, hu⟩ ↦ ?_⟩
  · have hdvd : ∀ a : Fin m, ∃ u_a : ZMod (p ^ r), v a = p • u_a := fun a ↦ by
      have hv_cast : ((v a).val : ZMod p) = 0 := by
        rw [← map_natCast (ZMod.castHom (dvd_pow_self p hr.ne') (ZMod p)), ZMod.natCast_zmod_val]
        exact congrFun h0 a
      obtain ⟨q, hq⟩ := (ZMod.natCast_eq_zero_iff (v a).val p).mp hv_cast
      exact ⟨(q : ZMod (p ^ r)), by
        rw [← ZMod.natCast_zmod_val (v a), hq, Nat.cast_mul, nsmul_eq_mul]⟩
    choose u hu using hdvd; exact ⟨u, funext hu⟩
  · subst hu; rw [map_nsmul]; ext a; change p • zmodVecModPrimeHom p r m hr u a = 0
    rw [nsmul_eq_mul, CharP.cast_eq_zero (ZMod p) p, zero_mul]

private lemma zmodVecModPrimeHom_comp_eq_zero_of_lt {p r₁ r₂ m₁ m₂ : ℕ} (hp : p.Prime)
    (hr₁ : 0 < r₁) (hlt : r₁ < r₂)
    (f : (Fin m₁ → ZMod (p ^ r₁)) →+ (Fin m₂ → ZMod (p ^ r₂))) (x : Fin m₁ → ZMod (p ^ r₁)) :
    zmodVecModPrimeHom p r₂ m₂ (hr₁.trans hlt) (f x) = 0 := by
  have : NeZero (p ^ r₁) := ⟨pow_ne_zero r₁ hp.ne_zero⟩
  have : NeZero (p ^ r₂) := ⟨pow_ne_zero r₂ hp.ne_zero⟩
  have hx0 : (p ^ r₁) • x = 0 := funext fun a ↦ by
    change (p ^ r₁) • (x a) = 0; rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  have hfx0 : (p ^ r₁) • f x = 0 := by rw [← map_nsmul, hx0, map_zero]
  ext b; simp only [Pi.zero_apply]; let z : ZMod (p ^ r₂) := f x b
  have hz0 : (((p ^ r₁ * z.val : ℕ)) : ZMod (p ^ r₂)) = 0 := by
    have hb : (p ^ r₁) • z = 0 := congrFun hfx0 b
    rwa [nsmul_eq_mul, ← ZMod.natCast_zmod_val z, ← Nat.cast_mul] at hb
  have hdvd_pow : p ^ r₂ ∣ p ^ r₁ * z.val := (ZMod.natCast_eq_zero_iff _ _).mp hz0
  have hdvd_step : p ^ r₁ * p ∣ p ^ r₂ := by
    obtain ⟨d, hd_pos, rfl⟩ : ∃ d, 0 < d ∧ r₂ = r₁ + d := ⟨r₂ - r₁, by omega, by omega⟩
    rw [pow_add]; exact mul_dvd_mul_left (p ^ r₁) (dvd_pow_self p hd_pos.ne')
  have hp_dvd := Nat.dvd_of_mul_dvd_mul_left (pow_pos hp.pos r₁) (dvd_trans hdvd_step hdvd_pow)
  change ZMod.castHom (dvd_pow_self p (hr₁.trans hlt).ne') (ZMod p) z = 0
  rw [← ZMod.natCast_zmod_val z, map_natCast]; exact (ZMod.natCast_eq_zero_iff z.val p).mpr hp_dvd

private def piSingleAddHom {ι : Type*} [DecidableEq ι] (B : ι → Type*) [∀ i, AddCommGroup (B i)]
    (i : ι) : B i →+ ∀ j, B j where
  toFun := Pi.single i; map_zero' := Pi.single_zero i; map_add' x y := Pi.single_add i x y

private lemma sum_piSingle_eval {t : ℕ} {B : Fin t → Type*} [∀ i, AddCommGroup (B i)]
    (x : ∀ i, B i) : (∑ i : Fin t, piSingleAddHom B i (x i)) = x := by
  ext j; rw [Finset.sum_apply, Finset.sum_eq_single j]
  · simp [piSingleAddHom]
  · intro i _ hij; simp [piSingleAddHom, Pi.single_eq_of_ne hij.symm]
  · exact fun h ↦ False.elim (h (Finset.mem_univ j))

private lemma modPrimeHom_congr_of_eq {p r₁ r₂ m₁ m₂ : ℕ} (hp : p.Prime) (hr₁ : 0 < r₁)
    (hr₂ : 0 < r₂) (g : (Fin m₁ → ZMod (p ^ r₁)) →+ (Fin m₂ → ZMod (p ^ r₂)))
    {v₁ v₂ : Fin m₁ → ZMod (p ^ r₁)}
    (hv : zmodVecModPrimeHom p r₁ m₁ hr₁ v₁ = zmodVecModPrimeHom p r₁ m₁ hr₁ v₂) :
    zmodVecModPrimeHom p r₂ m₂ hr₂ (g v₁) = zmodVecModPrimeHom p r₂ m₂ hr₂ (g v₂) := by
  have hsub : zmodVecModPrimeHom p r₁ m₁ hr₁ (v₁ - v₂) = 0 := by rw [map_sub, hv, sub_self]
  obtain ⟨u, hu⟩ := (zmodVecModPrimeHom_eq_zero_iff hp hr₁).mp hsub
  refine sub_eq_zero.mp ?_; rw [← map_sub, ← map_sub g, hu, map_nsmul]
  exact (zmodVecModPrimeHom_eq_zero_iff hp hr₂).mpr ⟨g u, rfl⟩

private def diagBlockModPrimeRingHom {p t : ℕ} (hp : p.Prime) {r m : Fin t → ℕ}
    (hr_pos : ∀ i, 0 < r i) (hr_mono : StrictMono r) (i : Fin t) :
    AddMonoid.End (∀ j : Fin t, Fin (m j) → ZMod (p ^ r j)) →+*
      AddMonoid.End (Fin (m i) → ZMod p) :=
  let B := fun j : Fin t ↦ Fin (m j) → ZMod (p ^ r j)
  let ρ := fun j : Fin t ↦ zmodVecModPrimeHom p (r j) (m j) (hr_pos j)
  let sec : (Fin (m i) → ZMod p) → B i := fun w a ↦ ((w a).val : ZMod (p ^ r i))
  have hρ_sec : ∀ w : Fin (m i) → ZMod p, ρ i (sec w) = w := fun w ↦ funext fun a ↦ by
    let _ : Fact p.Prime := ⟨hp⟩
    change ZMod.castHom (dvd_pow_self p (hr_pos i).ne') (ZMod p) ((w a).val : ZMod (p ^ r i)) = w a
    rw [map_natCast, ZMod.natCast_zmod_val]
  have happly_ρ : ∀ (φ : AddMonoid.End (∀ j, B j)) (v : B i),
      ρ i (φ (piSingleAddHom B i (sec (ρ i v))) i) = ρ i (φ (piSingleAddHom B i v) i) :=
    fun φ v ↦ modPrimeHom_congr_of_eq hp (hr_pos i) (hr_pos i)
      ((Pi.evalAddMonoidHom B i).comp (φ.comp (piSingleAddHom B i))) (hρ_sec (ρ i v))
  let toEnd : AddMonoid.End (∀ j, B j) → AddMonoid.End (Fin (m i) → ZMod p) := fun φ ↦
    { toFun := fun w ↦ ρ i (φ (piSingleAddHom B i (sec w)) i)
      map_zero' := (by
        have hsec0 : sec 0 = 0 := funext fun _ ↦ by
          change ((0 : ZMod p).val : ZMod (p ^ r i)) = 0; simp
        rw [hsec0, map_zero, map_zero, Pi.zero_apply, map_zero])
      map_add' := fun w₁ w₂ ↦ (by
        rw [← hρ_sec w₁, ← hρ_sec w₂, ← map_add (ρ i), happly_ρ φ, map_add, map_add,
          Pi.add_apply, map_add, happly_ρ φ, happly_ρ φ]) }
  { toFun := toEnd
    map_one' := AddMonoidHom.ext fun w ↦ (by
      change ρ i (piSingleAddHom B i (sec w) i) = w; simpa [piSingleAddHom] using hρ_sec w)
    map_mul' := fun φ ψ ↦ AddMonoidHom.ext fun w ↦ (by
      let v : B i := sec w; rw [(hρ_sec w).symm]
      change ρ i ((φ * ψ) (piSingleAddHom B i (sec (ρ i v))) i) =
        toEnd φ (ρ i (ψ (piSingleAddHom B i (sec (ρ i v))) i))
      rw [happly_ρ (φ * ψ) v, happly_ρ ψ v]
      change ρ i (φ (ψ (piSingleAddHom B i v)) i) =
        ρ i (φ (piSingleAddHom B i (sec (ρ i (ψ (piSingleAddHom B i v) i)))) i)
      rw [happly_ρ φ (ψ (piSingleAddHom B i v) i)]
      conv_lhs => rw [← sum_piSingle_eval (ψ (piSingleAddHom B i v))]
      rw [map_sum φ, Finset.sum_apply, map_sum (ρ i), Finset.sum_eq_single i]
      · intro k _ hki; rcases lt_or_gt_of_ne hki with hlt | hgt
        · exact zmodVecModPrimeHom_comp_eq_zero_of_lt hp (hr_pos k) (hr_mono hlt)
            ((Pi.evalAddMonoidHom B i).comp (φ.comp (piSingleAddHom B k))) _
        · have hg0 := zmodVecModPrimeHom_comp_eq_zero_of_lt hp (hr_pos i) (hr_mono hgt)
            ((Pi.evalAddMonoidHom B k).comp (ψ.comp (piSingleAddHom B i))) v
          let f : B k →+ B i := (Pi.evalAddMonoidHom B i).comp (φ.comp (piSingleAddHom B k))
          exact (modPrimeHom_congr_of_eq hp (hr_pos k) (hr_pos i) f
            (hg0.trans (map_zero (ρ k)).symm)).trans (by rw [map_zero, map_zero])
      · exact fun hmem ↦ False.elim (hmem (Finset.mem_univ i)))
    map_zero' := AddMonoidHom.ext fun _ ↦ map_zero (ρ i)
    map_add' := fun _ _ ↦ AddMonoidHom.ext fun _ ↦ map_add (ρ i) _ _ }

private lemma diagBlockModPrimeRingHom_apply_mod {p t : ℕ} (hp : p.Prime) {r m : Fin t → ℕ}
    (hr_pos : ∀ i, 0 < r i) (hr_mono : StrictMono r) (i : Fin t)
    (φ : AddMonoid.End (∀ j : Fin t, Fin (m j) → ZMod (p ^ r j)))
    (v : Fin (m i) → ZMod (p ^ r i)) :
    diagBlockModPrimeRingHom hp hr_pos hr_mono i φ (zmodVecModPrimeHom p (r i) (m i) (hr_pos i) v) =
      zmodVecModPrimeHom p (r i) (m i) (hr_pos i)
        (φ (piSingleAddHom (fun j : Fin t ↦ Fin (m j) → ZMod (p ^ r j)) i v) i) := by
  let _ : Fact p.Prime := ⟨hp⟩; let B := fun j : Fin t ↦ Fin (m j) → ZMod (p ^ r j)
  let ρ := zmodVecModPrimeHom p (r i) (m i) (hr_pos i)
  exact modPrimeHom_congr_of_eq hp (hr_pos i) (hr_pos i)
    ((Pi.evalAddMonoidHom B i).comp (φ.comp (piSingleAddHom B i))) <| funext fun a ↦ by
      change ZMod.castHom (dvd_pow_self p (hr_pos i).ne') (ZMod p)
        ((ρ v a).val : ZMod (p ^ r i)) = ρ v a
      rw [map_natCast, ZMod.natCast_zmod_val]

private lemma jacobson_pi_eq_bot {ι : Type*} {S : ι → Type*} [∀ i, Ring (S i)]
    (hbot : ∀ i, Ring.jacobson (S i) = ⊥) : Ring.jacobson (∀ i, S i) = ⊥ := by
  classical
  refine eq_bot_iff.mpr fun x hx ↦ Ideal.mem_bot.mpr (funext fun i ↦ ?_)
  suffices hxi : x i ∈ Ring.jacobson (S i) from Ideal.mem_bot.mp (hbot i ▸ hxi)
  refine TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mpr fun b ↦ ?_
  let y : ∀ j, S j := fun j ↦ if hij : j = i then hij ▸ b else 0
  simpa [y] using
    (TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp hx y).map (Pi.evalRingHom S i)

/-- **Block-diagonal Jacobson quotient for endomorphism rings of finite abelian $p$-groups**: for a
prime $p$, strictly increasing positive exponents $r_1 < \dots < r_t$, and positive multiplicities
$m_1, \dots, m_t$, the endomorphism ring of $H = \prod_{i=1}^t (\mathbb{Z}/p^{r_i}\mathbb{Z})^{m_i}$
modulo its Jacobson radical is canonically isomorphic to
$\prod_{i=1}^t \mathbb{M}_{m_i}(\mathbb{F}_p)$. -/
noncomputable def endPiZModPrimePowQuotientJacobsonRingEquiv {p t : ℕ} (hp : p.Prime)
    {r m : Fin t → ℕ} (hr_pos : ∀ i, 0 < r i) (hr_mono : StrictMono r) (hm : ∀ i, 0 < m i) :
    AddMonoid.End (∀ i : Fin t, Fin (m i) → ZMod (p ^ r i)) ⧸
        Ring.jacobson (AddMonoid.End (∀ i : Fin t, Fin (m i) → ZMod (p ^ r i))) ≃+*
      ∀ i : Fin t, Matrix (Fin (m i)) (Fin (m i)) (ZMod p) := by
  let _ : Fact p.Prime := ⟨hp⟩
  let B := fun i : Fin t ↦ Fin (m i) → ZMod (p ^ r i); let H := ∀ i : Fin t, B i
  let Ψ : AddMonoid.End H →+* ∀ i : Fin t, Matrix (Fin (m i)) (Fin (m i)) (ZMod p) :=
    RingHom.pi fun i ↦ (endVecZModRingEquivMatrix p (m i)).toRingHom.comp
      (diagBlockModPrimeRingHom hp hr_pos hr_mono i)
  have hΨ_surj : Function.Surjective Ψ := fun M ↦ by
    let φ_block : ∀ i : Fin t, B i →+ B i := fun i ↦
      { toFun := fun v a ↦ ∑ b : Fin (m i), ((M i a b).val : ZMod (p ^ r i)) * v b
        map_zero' := funext fun _ ↦ Finset.sum_eq_zero fun _ _ ↦ mul_zero _
        map_add' := fun v₁ v₂ ↦ funext fun a ↦ (by
          change ∑ b : Fin (m i), ((M i a b).val : ZMod (p ^ r i)) * (v₁ b + v₂ b) =
            (∑ b : Fin (m i), ((M i a b).val : ZMod (p ^ r i)) * v₁ b) +
              ∑ b : Fin (m i), ((M i a b).val : ZMod (p ^ r i)) * v₂ b
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun b _ ↦ mul_add _ (v₁ b) (v₂ b)) }
    let φ : AddMonoid.End H :=
      { toFun := fun x i ↦ φ_block i (x i), map_zero' := funext fun i ↦ map_zero (φ_block i),
        map_add' := fun x y ↦ funext fun i ↦ map_add (φ_block i) (x i) (y i) }
    refine ⟨φ, funext fun i ↦ Matrix.ext fun a b ↦ ?_⟩; let e_b : B i := Pi.single b 1
    have he_mod : zmodVecModPrimeHom p (r i) (m i) (hr_pos i) e_b = Pi.single b 1 := by
      ext c; change ZMod.castHom (dvd_pow_self p (hr_pos i).ne') (ZMod p)
        (Pi.single (M := fun _ ↦ ZMod (p ^ r i)) b 1 c) =
        Pi.single (M := fun _ ↦ ZMod p) b (1 : ZMod p) c
      by_cases hcb : c = b
      · subst hcb; rw [Pi.single_eq_same, Pi.single_eq_same, map_one]
      · rw [Pi.single_eq_of_ne hcb, Pi.single_eq_of_ne hcb, map_zero]
    change diagBlockModPrimeRingHom hp hr_pos hr_mono i φ (Pi.single b 1) a = M i a b
    rw [← he_mod, diagBlockModPrimeRingHom_apply_mod hp hr_pos hr_mono i φ e_b]
    have hsingle : φ (piSingleAddHom B i e_b) i = φ_block i e_b := by
      change φ_block i (Pi.single i e_b i) = φ_block i e_b; rw [Pi.single_eq_same]
    rw [hsingle]; change ZMod.castHom (dvd_pow_self p (hr_pos i).ne') (ZMod p)
      (∑ c : Fin (m i), ((M i a c).val : ZMod (p ^ r i)) * e_b c) = M i a b
    rw [Finset.sum_eq_single b]
    · simp [e_b]
    · intro c _ hcb; simp [e_b, Pi.single_eq_of_ne hcb]
    · exact fun h ↦ False.elim (h (Finset.mem_univ b))
  have hker_nil : ∀ φ ∈ RingHom.ker Ψ, IsNilpotent φ := fun φ hφ ↦ by
    let ρ := fun i : Fin t ↦ zmodVecModPrimeHom p (r i) (m i) (hr_pos i)
    have hdiag0 : ∀ (i : Fin t) (v : B i), ρ i (φ (piSingleAddHom B i v) i) = 0 := fun i v ↦ by
      rw [← diagBlockModPrimeRingHom_apply_mod hp hr_pos hr_mono i φ v]
      have h0 : diagBlockModPrimeRingHom hp hr_pos hr_mono i φ = 0 :=
        (endVecZModRingEquivMatrix p (m i)).injective ((congrFun hφ i).trans (map_zero _).symm)
      rw [h0]; rfl
    have hstep : ∀ (x : H) (k : Fin t),
        (∀ j : Fin t, k < j → ρ j (x j) = 0) → ρ k ((φ x) k) = 0 := fun x k hhigh ↦ by
      conv_lhs => rw [← sum_piSingle_eval x]
      rw [map_sum φ, Finset.sum_apply, map_sum (ρ k)]; refine Finset.sum_eq_zero fun j _ ↦ ?_
      rcases lt_trichotomy j k with hlt | rfl | hgt
      · exact zmodVecModPrimeHom_comp_eq_zero_of_lt hp (hr_pos j) (hr_mono hlt)
          ((Pi.evalAddMonoidHom B k).comp (φ.comp (piSingleAddHom B j))) (x j)
      · exact hdiag0 j (x j)
      · let f : B j →+ B k := (Pi.evalAddMonoidHom B k).comp (φ.comp (piSingleAddHom B j))
        exact (modPrimeHom_congr_of_eq hp (hr_pos j) (hr_pos k) f
          ((hhigh j hgt).trans (map_zero (ρ j)).symm)).trans (by rw [map_zero, map_zero])
    have hpow_t : ∀ (s : ℕ) (x : H) (k : Fin t), t ≤ k.1 + s → ρ k (((φ ^ s) x) k) = 0 := by
      intro s; induction s with
      | zero => intro _ k hk; exact False.elim (by have := k.2; omega)
      | succ s ih =>
        intro x k hk; rw [pow_succ']; change ρ k ((φ ((φ ^ s) x)) k) = 0
        exact hstep ((φ ^ s) x) k fun j hkj ↦ ih x j (by have : k.1 < j.1 := hkj; omega)
    have hall_mod : ∀ x : H, ∃ u : H, (φ ^ t) x = p • u := fun x ↦ by
      choose u hu using fun k : Fin t ↦
        (zmodVecModPrimeHom_eq_zero_iff hp (hr_pos k)).mp (hpow_t t x k (by omega))
      exact ⟨u, funext hu⟩
    have hpow_mul : ∀ (e : ℕ) (x : H), ∃ u : H, (φ ^ (t * e)) x = (p ^ e) • u := by
      intro e; induction e with
      | zero => intro x; exact ⟨x, by simp⟩
      | succ e ih =>
        intro x; obtain ⟨u, hu⟩ := ih x; obtain ⟨u', hu'⟩ := hall_mod u; refine ⟨u', ?_⟩
        rw [Nat.mul_succ, add_comm, pow_add]; change (φ ^ t) ((φ ^ (t * e)) x) = (p ^ (e + 1)) • u'
        rw [hu, map_nsmul, hu', ← mul_nsmul', pow_succ]
    have hx0 : ∀ x : H, (φ ^ (t * Finset.univ.sup r)) x = 0 := fun x ↦ by
      obtain ⟨u, hu⟩ := hpow_mul (Finset.univ.sup r) x
      rw [hu]; ext k a; change (p ^ Finset.univ.sup r) • (u k a) = 0
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Finset.le_sup (f := r) (Finset.mem_univ k))
      have : NeZero (p ^ r k) := ⟨pow_ne_zero (r k) hp.ne_zero⟩
      rw [hd, pow_add, mul_comm, mul_nsmul', nsmul_eq_mul (p ^ r k), ZMod.natCast_self,
        zero_mul, nsmul_zero]
    exact ⟨t * Finset.univ.sup r, AddMonoidHom.ext hx0⟩
  have hker_le_J : RingHom.ker Ψ ≤ Ring.jacobson (AddMonoid.End H) :=
    le_jacobson_of_forall_isNilpotent hker_nil
  have hJ_cod_bot : Ring.jacobson (∀ i : Fin t, Matrix (Fin (m i)) (Fin (m i)) (ZMod p)) = ⊥ :=
    jacobson_pi_eq_bot fun i ↦ by
      have := Field.isFineRing_matrix (ZMod p) (hm i); exact jacobson_eq_bot_of_isSimpleRing
  have hJ_le_ker : Ring.jacobson (AddMonoid.End H) ≤ RingHom.ker Ψ := fun φ hφ ↦ by
    have hΨJ : Ψ φ ∈ Ring.jacobson (∀ i : Fin t, Matrix (Fin (m i)) (Fin (m i)) (ZMod p)) :=
      TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mpr fun M ↦ by
        obtain ⟨ψ, rfl⟩ := hΨ_surj M; simpa [map_add, map_mul] using
          (TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp hφ ψ).map Ψ
    exact Ideal.mem_bot.mp (hJ_cod_bot ▸ hΨJ)
  exact (Ideal.quotEquivOfEq (le_antisymm hJ_le_ker hker_le_J)).trans
    (RingHom.quotientKerEquivOfSurjective hΨ_surj)

private noncomputable def groupPrimePowByExponents {ι : Type*} [Fintype ι] (p : ℕ)
    {q e : ι → ℕ} (hq : ∀ j, q j = p) :
    let S : Finset ℕ := Finset.univ.image e; let isoS : Fin S.card ≃o S := S.orderIsoOfFin rfl
    let F : Fin S.card → Finset ι := fun i ↦ Finset.univ.filter (fun j ↦ e j = (isoS i).1)
    (∀ j : ι, ZMod (q j ^ e j)) ≃+ ∀ i : Fin S.card, Fin (F i).card → ZMod (p ^ (isoS i).1) := by
  intro S isoS F
  let e1 : (∀ j : ι, ZMod (q j ^ e j)) ≃+ ∀ j : ι, ZMod (p ^ e j) :=
    AddEquiv.piCongrRight fun j ↦ (ZMod.ringEquivCongr (by rw [hq j])).toAddEquiv
  let idx : ι → Fin S.card := fun j ↦ isoS.symm ⟨e j, Finset.mem_image_of_mem e (Finset.mem_univ j)⟩
  have hidx : ∀ j : ι, e j = (isoS (idx j)).1 := fun j ↦ (congrArg Subtype.val
    (isoS.apply_symm_apply ⟨e j, Finset.mem_image_of_mem e (Finset.mem_univ j)⟩)).symm
  let σ : (Σ i : Fin S.card, ↥(F i)) ≃ ι :=
    { toFun := fun s ↦ s.2.1
      invFun := fun j ↦ ⟨idx j, ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hidx j⟩⟩⟩
      left_inv := fun ⟨i, j, hj⟩ ↦ (by
        have hi := isoS.injective (Subtype.ext ((hidx j).symm.trans (Finset.mem_filter.mp hj).2))
        exact Sigma.ext hi (by subst hi; rfl))
      right_inv := fun _ ↦ rfl }
  let e2 : (∀ j : ι, ZMod (p ^ e j)) ≃+ ∀ s : (Σ i : Fin S.card, ↥(F i)), ZMod (p ^ e s.2.1) :=
    { Equiv.piCongrLeft' (fun j ↦ ZMod (p ^ e j)) σ.symm with map_add' := fun _ _ ↦ rfl }
  let e3 : (∀ s : (Σ i : Fin S.card, ↥(F i)), ZMod (p ^ e s.2.1)) ≃+
      ∀ (i : Fin S.card) (a : ↥(F i)), ZMod (p ^ e a.1) :=
    { toFun := fun f i a ↦ f ⟨i, a⟩, invFun := fun g s ↦ g s.1 s.2,
      left_inv := fun _ ↦ funext fun ⟨_, _⟩ ↦ rfl, right_inv := fun _ ↦ rfl,
      map_add' := fun _ _ ↦ rfl }
  let e4 : (∀ (i : Fin S.card) (a : ↥(F i)), ZMod (p ^ e a.1)) ≃+
      ∀ i : Fin S.card, Fin (F i).card → ZMod (p ^ (isoS i).1) :=
    AddEquiv.piCongrRight fun i ↦
      (AddEquiv.piCongrRight fun a : ↥(F i) ↦
        (ZMod.ringEquivCongr (by rw [(Finset.mem_filter.mp a.2).2])).toAddEquiv).trans
        { Equiv.piCongrLeft' (fun _ ↦ ZMod (p ^ (isoS i).1)) (F i).equivFin with
          map_add' := fun _ _ ↦ rfl }
  exact e1.trans (e2.trans (e3.trans e4))

end EndPiZModPrimePow

private lemma eq_zero_of_coprime_nsmul {M : Type*} [AddCommGroup M] {m₁ m₂ : ℕ}
    (hcop : m₁.Coprime m₂) {x : M} (h₁ : m₁ • x = 0) (h₂ : m₂ • x = 0) : x = 0 := by
  have hm₁ : (m₁ : ℤ) • x = 0 := (natCast_zsmul x m₁).trans h₁
  have hm₂ : (m₂ : ℤ) • x = 0 := (natCast_zsmul x m₂).trans h₂
  have hbez : (m₁ : ℤ) * Nat.gcdA m₁ m₂ + (m₂ : ℤ) * Nat.gcdB m₁ m₂ = 1 := by
    simpa [hcop.gcd_eq_one] using (Nat.gcd_eq_gcd_ab m₁ m₂).symm
  calc x = (1 : ℤ) • x := (one_zsmul x).symm
    _ = ((m₁ : ℤ) * Nat.gcdA m₁ m₂ + (m₂ : ℤ) * Nat.gcdB m₁ m₂) • x := by rw [← hbez]
    _ = Nat.gcdA m₁ m₂ • ((m₁ : ℤ) • x) + Nat.gcdB m₁ m₂ • ((m₂ : ℤ) • x) := by
        rw [add_zsmul, mul_comm (m₁ : ℤ), mul_zsmul, mul_comm (m₂ : ℤ), mul_zsmul]
    _ = 0 := by rw [hm₁, hm₂, zsmul_zero, zsmul_zero, add_zero]

private lemma not_isUnit_end_of_apply_eq_zero {A : Type*} [AddCommGroup A]
    {f : AddMonoid.End A} {v : A} (hv : v ≠ 0) (hfv : f v = 0) : ¬ IsUnit f := by
  rintro ⟨u, rfl⟩
  have h1 : ((u⁻¹ * u : (AddMonoid.End A)ˣ) : AddMonoid.End A) v = v := by rw [inv_mul_cancel]; rfl
  have h2 : ((u⁻¹ * u : (AddMonoid.End A)ˣ) : AddMonoid.End A) v = 0 := by
    change (u⁻¹ : (AddMonoid.End A)ˣ).1 ((u : AddMonoid.End A) v) = 0; rw [hfv, map_zero]
  exact hv (h1.symm.trans h2)

private lemma not_isSimpleRing_pi_of_two_le {t : ℕ} (ht : 2 ≤ t) {S : Fin t → Type*}
    [∀ i, Ring (S i)] [∀ i, Nontrivial (S i)] : ¬ IsSimpleRing (∀ i : Fin t, S i) := fun hS ↦ by
  let i0 : Fin t := ⟨0, by omega⟩; let i1 : Fin t := ⟨1, by omega⟩
  have hi01 : i0 ≠ i1 := Fin.ne_of_lt (Fin.mk_lt_mk.mpr (by decide))
  let e0 : ∀ i : Fin t, S i := fun i ↦ if i = i0 then 1 else 0
  let e1 : ∀ i : Fin t, S i := fun i ↦ if i = i1 then 1 else 0
  have he0_cent : e0 ∈ Subring.center (∀ i : Fin t, S i) :=
    Subring.mem_center_iff.mpr fun _ ↦ funext fun i ↦ by dsimp [e0]; split_ifs <;> simp
  have he0_ne : (⟨e0, he0_cent⟩ : Subring.center (∀ i : Fin t, S i)) ≠ 0 := fun h0 ↦
    one_ne_zero (α := S i0) (by simpa [e0] using congrFun (congrArg Subtype.val h0) i0)
  let _ : Field (Subring.center (∀ i : Fin t, S i)) :=
    (IsSimpleRing.isField_center (∀ i : Fin t, S i)).toField
  obtain ⟨u, hu⟩ := (IsUnit.mk0 ⟨e0, he0_cent⟩ he0_ne).map
    (Subring.center (∀ i : Fin t, S i)).subtype
  have hmul0 : e0 * e1 = 0 := funext fun i ↦ by
    change e0 i * e1 i = 0; dsimp [e0, e1]; split_ifs with h0 h1
    · exact False.elim (hi01 (h0.symm.trans h1))
    all_goals simp
  have he1_zero : e1 = 0 := by
    calc e1 = (((u⁻¹ : (∀ i, S i)ˣ) : _) * (u : ∀ i, S i)) * e1 := by rw [Units.inv_mul, one_mul]
      _ = ((u⁻¹ : (∀ i, S i)ˣ) : _) * (e0 * e1) := by rw [mul_assoc, hu]; rfl
      _ = 0 := by rw [hmul0, mul_zero]
  exact one_ne_zero (α := S i1) (by simpa [e1] using congrFun he1_zero i1)

/-- For a finite additive abelian group $G$, $\mathrm{End}(G)$ (`AddMonoid.End G`) is a generalized
$t$-fine ring iff $G \simeq (\mathbb{Z}/p^k\mathbb{Z})^n$ for some prime $p$ and $k, n > 0$. -/
theorem isGeneralizedTFineRing_addMonoidEnd_iff (G : Type u) [AddCommGroup G] [Finite G] :
    IsGeneralizedTFineRing (AddMonoid.End G) ↔
      ∃ (p k n : ℕ), p.Prime ∧ 0 < k ∧ 0 < n ∧ Nonempty (G ≃+ (Fin n → ZMod (p ^ k))) := by
  classical
  refine ⟨fun hGTF ↦ ?_, fun ⟨p, k, n, hp, hk, hn, ⟨e⟩⟩ ↦ ?_⟩
  · have : IsGeneralizedTFineRing (AddMonoid.End G) := hGTF
    have : Nontrivial (AddMonoid.End G) := IsGeneralizedTFineRing.nontrivial (AddMonoid.End G)
    have : Nontrivial G := nontrivial_of_nontrivial_end
    obtain ⟨ι, q, e, _, hq, he, ⟨isoG⟩⟩ := AddCommGroup.exists_pi_zmod_prime_pow_pos_addEquiv G
    cases nonempty_fintype ι
    have hne_ι : Nonempty ι := by_contra fun hempty ↦ by
      rw [not_nonempty_iff] at hempty; obtain ⟨x, y, hxy⟩ := isoG.symm.surjective.nontrivial
      exact hxy (funext fun j ↦ hempty.elim j)
    obtain ⟨j₀⟩ := hne_ι; let p : ℕ := q j₀; have hp : p.Prime := hq j₀
    let H₀ := ∀ i : ι, ZMod (q i ^ e i)
    have hH₀_GTF : IsGeneralizedTFineRing (AddMonoid.End H₀) :=
      (RingEquiv.isGeneralizedTFineRing_iff (addEquivEndRingEquiv isoG)).mp hGTF
    have hq_eq : ∀ j : ι, q j = p := fun j ↦ by_contra fun hne ↦ by
      have : IsLocalRing (Subring.center (AddMonoid.End H₀)) :=
        (isLocalRing_center_and_isMulTorsion_units_of_isGeneralizedTFineRing
          (R := AddMonoid.End H₀)).1
      let P₁ : AddMonoid.End H₀ :=
        { toFun := fun x i ↦ if q i = p then x i else 0
          map_zero' := funext fun _ ↦ (by split_ifs <;> rfl)
          map_add' := fun x y ↦ funext fun i ↦ (by
            change (if q i = p then x i + y i else 0) =
              (if q i = p then x i else 0) + (if q i = p then y i else 0); split_ifs <;> simp) }
      let P₂ : AddMonoid.End H₀ := 1 - P₁
      have hself : ∀ (i : ι) (z : ZMod (q i ^ e i)), (q i ^ e i) • z = 0 := fun i z ↦ by
        have : NeZero (q i ^ e i) := ⟨pow_ne_zero (e i) (hq i).ne_zero⟩
        rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
      have hkill_pred : ∀ (pred : ι → Prop) [DecidablePred pred] (i : ι)
          (z : ZMod (q i ^ e i)), pred i → (∏ k ∈ Finset.univ.filter pred, q k ^ e k) • z = 0 :=
        fun pred _ i z hi ↦ by
          obtain ⟨d, hd⟩ := Finset.dvd_prod_of_mem (fun k : ι ↦ q k ^ e k)
            (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)
          rw [hd, mul_comm, mul_nsmul', hself i z, nsmul_zero]
      set M₁ : ℕ := ∏ k ∈ Finset.univ.filter (fun k : ι ↦ q k = p), q k ^ e k
      set M₂ : ℕ := ∏ k ∈ Finset.univ.filter (fun k : ι ↦ q k ≠ p), q k ^ e k
      have hM₁_kill : ∀ x : H₀, M₁ • P₁ x = 0 := fun x ↦ funext fun i ↦ by
        change M₁ • (if q i = p then x i else 0) = 0; split_ifs with hi
        · exact hkill_pred (fun k ↦ q k = p) i (x i) hi
        · exact nsmul_zero M₁
      have hM₂_kill : ∀ x : H₀, M₂ • P₂ x = 0 := fun x ↦ funext fun i ↦ by
        change M₂ • (x i - if q i = p then x i else 0) = 0; split_ifs with hi
        · rw [sub_self, nsmul_zero]
        · rw [sub_zero]; exact hkill_pred (fun k ↦ q k ≠ p) i (x i) hi
      have hP₁_cent : P₁ ∈ Subring.center (AddMonoid.End H₀) :=
        Subring.mem_center_iff.mpr fun φ ↦ AddMonoidHom.ext fun x ↦ funext fun i ↦ by
          have hdecomp : x = P₁ x + P₂ x := by
            change x = (P₁ + (1 - P₁)) x; rw [add_sub_cancel]; rfl
          have hφ₁ : M₁ • (φ (P₁ x) i) = 0 := by
            change (M₁ • φ (P₁ x)) i = 0; rw [← map_nsmul, hM₁_kill x, map_zero]; rfl
          have hφ₂ : M₂ • (φ (P₂ x) i) = 0 := by
            change (M₂ • φ (P₂ x)) i = 0; rw [← map_nsmul, hM₂_kill x, map_zero]; rfl
          change φ (P₁ x) i = if q i = p then φ x i else 0; split_ifs with hi
          · have hcop₂ : M₂.Coprime (q i ^ e i) := Nat.Coprime.prod_left fun k hk ↦
              (((Nat.coprime_primes (hq k) (hq i)).mpr
                (by rw [hi]; exact (Finset.mem_filter.mp hk).2)).pow_left (e k)).pow_right (e i)
            have h0 : φ (P₂ x) i = 0 := eq_zero_of_coprime_nsmul hcop₂ hφ₂ (hself i _)
            conv_rhs => rw [hdecomp, map_add]
            exact (add_zero _).symm.trans (congrArg _ h0.symm)
          · have hcop₁ : M₁.Coprime (q i ^ e i) := Nat.Coprime.prod_left fun k hk ↦
              (((Nat.coprime_primes (hq k) (hq i)).mpr
                (by rw [(Finset.mem_filter.mp hk).2]; exact Ne.symm hi)).pow_left
                  (e k)).pow_right (e i)
            exact eq_zero_of_coprime_nsmul hcop₁ hφ₁ (hself i _)
      let c₁ : Subring.center (AddMonoid.End H₀) := ⟨P₁, hP₁_cent⟩
      let c₂ : Subring.center (AddMonoid.End H₀) :=
        ⟨P₂, (Subring.center _).sub_mem (Subring.center _).one_mem hP₁_cent⟩
      let v_at : ι → H₀ := fun k ↦ Pi.single (M := fun i : ι ↦ ZMod (q i ^ e i)) k 1
      have hv_ne : ∀ k : ι, v_at k ≠ 0 := fun k hk0 ↦ by
        have : Nontrivial (ZMod (q k ^ e k)) :=
          ZMod.nontrivial_iff.mpr (one_lt_pow₀ (hq k).one_lt (he k).ne').ne'
        have hk0' : v_at k k = 0 := congrFun hk0 k
        dsimp [v_at] at hk0'; rw [Pi.single_eq_same] at hk0'; exact one_ne_zero hk0'
      have hP₁_vj : P₁ (v_at j) = 0 := funext fun i ↦ by
        change (if q i = p then v_at j i else 0) = (0 : ZMod (q i ^ e i)); split_ifs with hi
        · exact Pi.single_eq_of_ne (fun hij : i = j ↦ hne (hij ▸ hi)) 1
        · rfl
      have hP₂_vj₀ : P₂ (v_at j₀) = 0 := funext fun i ↦ by
        change v_at j₀ i - (if q i = p then v_at j₀ i else 0) = (0 : ZMod (q i ^ e i))
        split_ifs with hi
        · exact sub_self _
        · rw [sub_zero]; exact Pi.single_eq_of_ne (fun hij : i = j₀ ↦ hi (hij ▸ rfl)) 1
      have hc₁J : c₁ ∈ Ring.jacobson _ := TauCeti.IsLocalRing.mem_jacobson_iff_not_isUnit.mpr
        fun hu ↦ not_isUnit_end_of_apply_eq_zero (hv_ne j) hP₁_vj
          (hu.map (Subring.center (AddMonoid.End H₀)).subtype)
      have hc₂J : c₂ ∈ Ring.jacobson _ := TauCeti.IsLocalRing.mem_jacobson_iff_not_isUnit.mpr
        fun hu ↦ not_isUnit_end_of_apply_eq_zero (hv_ne j₀) hP₂_vj₀
          (hu.map (Subring.center (AddMonoid.End H₀)).subtype)
      have hsum : c₁ + c₂ = 1 := Subtype.ext (add_sub_cancel P₁ 1)
      exact TauCeti.IsLocalRing.mem_jacobson_iff_not_isUnit.mp
        ((Ring.jacobson _).add_mem hc₁J hc₂J) (hsum ▸ isUnit_one)
    let S : Finset ℕ := Finset.univ.image e; let t : ℕ := S.card
    let isoS : Fin t ≃o S := S.orderIsoOfFin rfl; let r : Fin t → ℕ := fun i ↦ (isoS i).1
    let F : Fin t → Finset ι := fun i ↦ Finset.univ.filter (fun j ↦ e j = r i)
    let m : Fin t → ℕ := fun i ↦ (F i).card
    have ht_pos : 0 < t := Finset.card_pos.mpr ⟨e j₀, Finset.mem_image_of_mem e (Finset.mem_univ _)⟩
    have hr_pos : ∀ i, 0 < r i := fun i ↦ by
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (isoS i).2; change 0 < (isoS i).1; rw [← hj]
      exact he j
    have hr_mono : StrictMono r := fun _ _ hij ↦ isoS.strictMono hij
    have hm_pos : ∀ i, 0 < m i := fun i ↦ by
      obtain ⟨j, hj_mem, hj⟩ := Finset.mem_image.mp (isoS i).2
      exact Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨hj_mem, hj⟩⟩
    let H := ∀ i : Fin t, Fin (m i) → ZMod (p ^ r i)
    let isoGH : G ≃+ H := isoG.trans (groupPrimePowByExponents p hq_eq)
    have : IsGeneralizedTFineRing (AddMonoid.End H) :=
      (RingEquiv.isGeneralizedTFineRing_iff (addEquivEndRingEquiv isoGH)).mp hGTF
    have : IsTFineRing (AddMonoid.End H ⧸ Ring.jacobson (AddMonoid.End H)) :=
      isTFineRing_quotient_jacobson_of_isGeneralizedTFineRing
    have hSimpleProd : IsSimpleRing (∀ i : Fin t, Matrix (Fin (m i)) (Fin (m i)) (ZMod p)) :=
      IsSimpleRing.of_ringEquiv
        (endPiZModPrimePowQuotientJacobsonRingEquiv hp hr_pos hr_mono hm_pos) inferInstance
    let _ : Fact p.Prime := ⟨hp⟩
    have : ∀ i : Fin t, Nontrivial (Matrix (Fin (m i)) (Fin (m i)) (ZMod p)) := fun i ↦
      ⟨⟨1, 0, fun h ↦ one_ne_zero (α := ZMod p)
        (by simpa using congrFun (congrFun h ⟨0, hm_pos i⟩) ⟨0, hm_pos i⟩)⟩⟩
    have ht1 : t = 1 := by_contra fun hne1 ↦ not_isSimpleRing_pi_of_two_le (by omega) hSimpleProd
    let i0 : Fin t := ⟨0, ht_pos⟩
    let collapse : H ≃+ (Fin (m i0) → ZMod (p ^ r i0)) :=
      { toFun := fun x ↦ x i0, invFun := fun v i ↦ (Fin.ext (by omega) : i = i0) ▸ v,
        left_inv := fun x ↦ funext fun i ↦ (by
          have hi : i = i0 := Fin.ext (by omega); subst hi; rfl),
        right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl }
    exact ⟨p, r i0, m i0, hp, hr_pos i0, hm_pos i0, ⟨isoGH.trans collapse⟩⟩
  · let _ : Fact p.Prime := ⟨hp⟩
    have : NeZero k := ⟨hk.ne'⟩; have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
    have : IsGeneralizedTFineRing (ZMod (p ^ k)) :=
      (isGeneralizedTFineRing_iff_isLocalRing_and_isMulTorsion_units_of_isNRRing
        (R := ZMod (p ^ k))).mpr ⟨inferInstance, fun u ↦ isOfFinOrder_of_finite u⟩
    have hMat_GTF : IsGeneralizedTFineRing (Matrix (Fin n) (Fin n) (ZMod (p ^ k))) :=
      isGeneralizedTFineRing_matrix_of_isWeaklyTwoPrimalRing hn
    exact (RingEquiv.isGeneralizedTFineRing_iff
      ((addEquivEndRingEquiv e).trans (endVecZModRingEquivMatrix (p ^ k) n))).mpr hMat_GTF

end AbelianGroupEndomorphisms

end Papers.arxiv_2609_19882
