module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georgi Ivanov, Narmeen Oozeer, Shivam
   Raval, Tasana Pejovic, Shriyash Upadhyay, Amir Abdullah, "Spectral Superposition: A Theory of
   Feature Geometry", arXiv:2602.02224 (v1), https://arxiv.org/abs/2602.02224. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.AssociationScheme.CoherentAlgebra
public import PaperLib.Combinatorics.AssociationScheme.Eigenmatrix
public import Papers.arxiv_2602_02224.SpectralBridge
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.Perm.Basic

/-!
# Orbit Centralizer Algebras, Association Schemes, Simplex Strata, and Warm-Up Geometry

Orbit centralizer algebra $\mathcal{A}_\Gamma$, orbital basis $\{A_r\}$ and structure constants
$c_{rs}^u$, real symmetric association schemes $(S_e, C, D)$, the regular simplex scheme, the
Section 2 triangle--digon warm-up, and tight-frame dimensionality (`arXiv:2602.02224v1`).

## Main declarations

* `orbitCentralizer`, `Orbital`, `orbitalMatrix`, `orbitalBasis`, `IsRealSymmAssociationScheme`.
* `realStratumProj`, `schemeCharMatrix`, `schemeDualMatrix`, `simplexAdj`, `warmupWeightMatrix`.

## Source correspondence

* Appendix A.1:
  `mem_orbitCentralizer_iff_const_on_orbits`, `orbitalBasis`, `symmPart_mem_orbitCentralizer`.
* Appendix A.2: `orthogonal_stratumSubspace`,
  `iSup_stratumSubspace_eq_top`, `adj_eq_sum_schemeCharMatrix`, `scheme_reciprocity`,
  `schemeCharMatrix_orthogonality_row`, `schemeCharMatrix_orthogonality_col`,
  `schemeDualMatrix_orthogonality_row`, `schemeDualMatrix_orthogonality_col`.
* Section 2 & Appendix A.3–A.4: `orbitCentralizer_top_eq_span`, `digon_scheme_and_gram`,
  `frameMatrix_warmupWeightMatrix`, `featureDim_warmupWeightMatrix`, `featureDim_of_isTightFrame`.

## Formalization Notes

* `7_appendix.tex:100,103` (`arXiv:2602.02224v1`): (i) $D_{(0,i)}=a_i$
  repaired to $|\Omega|^{-1}$ (`schemeDualMatrix_e₀`, `lemma_characters_D0_counterexample`);
  (iii) $\delta_{ij}$ repaired to $\delta_{ef}$ (`schemeCharMatrix_orthogonality_col`).
-/

@[expose] public noncomputable section
namespace Papers.arxiv_2602_02224
open scoped InnerProductSpace Matrix MatrixOrder
private lemma toEuclideanLin_mul_apply {a b c : Type*} [Fintype b] [DecidableEq b] [Fintype c]
    [DecidableEq c] (A : Matrix a b ℝ) (B : Matrix b c ℝ) (x : EuclideanSpace ℝ c) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by simp
private lemma rank_smul_of_mul_self {n : Type*} [Fintype n] {P : Matrix n n ℝ} {c : ℝ}
    (hc : c ≠ 0) (hP : P * P = P) {r : ℕ} (htr : P.trace = r) : (c • P).rank = r := by
  classical
  have hr : LinearMap.range (c • P).mulVecLin = LinearMap.range P.mulVecLin := by
    ext y; simp only [LinearMap.mem_range, Matrix.mulVecLin_apply, Matrix.smul_mulVec]
    exact ⟨fun ⟨x, hx⟩ ↦ ⟨c • x, by rw [Matrix.mulVec_smul, hx]⟩, fun ⟨x, hx⟩ ↦
      ⟨c⁻¹ • x, by rw [Matrix.mulVec_smul, smul_smul, mul_inv_cancel₀ hc, one_smul, hx]⟩⟩
  have hproj : LinearMap.IsProj (LinearMap.range P.mulVecLin) P.mulVecLin :=
    ⟨LinearMap.mem_range_self _, fun _ ⟨w, hw⟩ ↦ by
      rw [← hw, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hP]⟩
  have h : ((c • P).rank : ℝ) = P.trace := by
    rw [Matrix.rank, hr, ← hproj.trace, ← Matrix.trace_toLin'_eq]; rfl
  exact Nat.cast_injective (h.trans htr)
private lemma ofReal_eq_of_im_eq_zero {z : ℂ} (hz : z.im = 0) : (z.re : ℂ) = z := by
  have h := Complex.re_add_im z; rw [hz] at h; simpa using h
private lemma map_ofReal_inj {R C : Type*} {M N : Matrix R C ℝ}
    (h : M.map Complex.ofRealHom = N.map Complex.ofRealHom) : M = N :=
  Matrix.ext fun x y ↦ Complex.ofReal_injective (congrFun (congrFun h x) y)
/-! ### Orbit Centralizer Algebra, Orbitals, and Structure Constants -/
/-- Symmetric part $\mathrm{Sym}(A) = \frac{1}{2}(A + A^\top)$ of a square real matrix. -/
def symmPart {V : Type*} (A : Matrix V V ℝ) : Matrix V V ℝ := (2 : ℝ)⁻¹ • (A + Aᵀ)
@[simp, grind =] lemma symmPart_apply {V : Type*} (A : Matrix V V ℝ) (i j : V) :
    symmPart A i j = (2 : ℝ)⁻¹ * (A i j + A j i) := rfl
lemma isSymm_symmPart {V : Type*} (A : Matrix V V ℝ) : (symmPart A).IsSymm :=
  Matrix.ext fun _ _ ↦ by simp [symmPart_apply, add_comm]
@[simp] lemma transpose_symmPart {V : Type*} (A : Matrix V V ℝ) : (symmPart A)ᵀ = symmPart A :=
  isSymm_symmPart A
section OrbitCentralizer
variable {V : Type*} [Fintype V] [DecidableEq V] {Γ : Subgroup (Equiv.Perm V)}
  {A X Y : Matrix V V ℝ}
lemma permMat_mul_mul_transpose_apply (γ : Equiv.Perm V) (A : Matrix V V ℝ) (i j : V) :
    (permMat γ * A * (permMat γ)ᵀ) i j = A (γ⁻¹ i) (γ⁻¹ j) := by
  rw [Matrix.mul_assoc, show (permMat γ * (A * (permMat γ)ᵀ)) i j =
      (permMat γ *ᵥ fun k ↦ (permMat γ *ᵥ fun l ↦ A k l) j) i by
        simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm],
    permMat_mulVec, permMat_mulVec]
lemma conj_permMat_eq_iff_comm (γ : Equiv.Perm V) (A : Matrix V V ℝ) :
    permMat γ * A * (permMat γ)ᵀ = A ↔ permMat γ * A = A * permMat γ :=
  ⟨fun h ↦ by nth_rw 2 [← h]; rw [Matrix.mul_assoc, Matrix.mul_assoc, transpose_mul_permMat,
      Matrix.mul_one], fun h ↦ by rw [h, Matrix.mul_assoc, permMat_mul_transpose, Matrix.mul_one]⟩
/-- Permutation orbit centralizer $\mathbb{R}$-subalgebra $\mathcal{A}_\Gamma$. -/
def orbitCentralizer (Γ : Subgroup (Equiv.Perm V)) : Subalgebra ℝ (Matrix V V ℝ) where
  carrier := {A | ∀ γ ∈ Γ, permMat γ * A * (permMat γ)ᵀ = A}
  mul_mem' {X Y} hX hY γ hγ := by
    rw [conj_permMat_eq_iff_comm, ← Matrix.mul_assoc, (conj_permMat_eq_iff_comm γ X).mp (hX γ hγ),
      Matrix.mul_assoc, (conj_permMat_eq_iff_comm γ Y).mp (hY γ hγ), Matrix.mul_assoc]
  one_mem' _ _ := by rw [Matrix.mul_one, permMat_mul_transpose]
  add_mem' {X Y} hX hY γ hγ := by rw [Matrix.mul_add, Matrix.add_mul, hX γ hγ, hY γ hγ]
  zero_mem' _ _ := by simp
  algebraMap_mem' _ _ _ := by rw [Algebra.algebraMap_eq_smul_one, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_one, permMat_mul_transpose]
@[simp, grind =] lemma mem_orbitCentralizer_iff :
    A ∈ orbitCentralizer Γ ↔ ∀ γ ∈ Γ, permMat γ * A * (permMat γ)ᵀ = A := Iff.rfl
lemma mem_orbitCentralizer_iff_comm :
    A ∈ orbitCentralizer Γ ↔ ∀ γ ∈ Γ, permMat γ * A = A * permMat γ :=
  forall₂_congr fun γ _ ↦ conj_permMat_eq_iff_comm γ A
/-- Lemma A.4: multiplicative closure of $\mathcal{A}_\Gamma$. -/
theorem mul_mem_orbitCentralizer (hX : X ∈ orbitCentralizer Γ) (hY : Y ∈ orbitCentralizer Γ) :
    X * Y ∈ orbitCentralizer Γ := (orbitCentralizer Γ).mul_mem hX hY
lemma transpose_mem_orbitCentralizer (hX : X ∈ orbitCentralizer Γ) : Xᵀ ∈ orbitCentralizer Γ :=
  fun γ hγ ↦ by
    simpa [Matrix.transpose_mul, Matrix.mul_assoc] using congrArg Matrix.transpose (hX γ hγ)
/-- Lemma `\label{lem:commutant-algebra}`: $\mathrm{Sym}(X) \in \mathcal{A}_\Gamma$. -/
theorem symmPart_mem_orbitCentralizer (hX : X ∈ orbitCentralizer Γ) :
    symmPart X ∈ orbitCentralizer Γ :=
  Subalgebra.smul_mem _ ((orbitCentralizer Γ).add_mem hX (transpose_mem_orbitCentralizer hX)) _
/-- Lemma A.2: $A \in \mathcal{A}_\Gamma$ iff $A$ is orbit-constant. -/
theorem mem_orbitCentralizer_iff_const_on_orbits :
    A ∈ orbitCentralizer Γ ↔ ∀ γ ∈ Γ, ∀ i j : V, A (γ i) (γ j) = A i j :=
  ⟨fun hA γ hγ i j ↦ by
    simpa [permMat_mul_mul_transpose_apply] using (congrFun (congrFun (hA γ hγ) (γ i)) (γ j)).symm,
   fun hA γ hγ ↦ Matrix.ext fun i j ↦ by
    rw [permMat_mul_mul_transpose_apply]; exact hA γ⁻¹ (Γ.inv_mem hγ) i j⟩
lemma allOnes_mem_orbitCentralizer (Γ : Subgroup (Equiv.Perm V)) :
    AssociationScheme.allOnes V ℝ ∈ orbitCentralizer Γ :=
  mem_orbitCentralizer_iff_const_on_orbits.mpr fun _ _ _ _ ↦ by simp
lemma mem_orbitCentralizer_iff_eq_on_orbit :
    A ∈ orbitCentralizer Γ ↔ ∀ p q : V × V, p ∈ MulAction.orbit Γ q → A p.1 p.2 = A q.1 q.2 := by
  rw [mem_orbitCentralizer_iff_const_on_orbits]
  exact ⟨fun hA ⟨_, _⟩ ⟨i₂, j₂⟩ ⟨⟨γ, hγ⟩, hEq⟩ ↦ by cases hEq; exact hA γ hγ i₂ j₂,
    fun hA γ hγ i j ↦ hA (γ i, γ j) (i, j) ⟨⟨γ, hγ⟩, rfl⟩⟩
end OrbitCentralizer
section Orbitals
variable {V : Type*}
/-- Quotient of $V \times V$ by the diagonal $\Gamma$-action, indexing the orbitals of $\Gamma$. -/
def Orbital (Γ : Subgroup (Equiv.Perm V)) : Type _ := MulAction.orbitRel.Quotient Γ (V × V)
/-- Classical decidable equality on `Orbital Γ`. -/
instance instDecidableEqOrbital (Γ : Subgroup (Equiv.Perm V)) : DecidableEq (Orbital Γ) :=
  Classical.decEq _
/-- Finite-type instance on `Orbital Γ` for finite $V$. -/
instance instFintypeOrbital [Fintype V] (Γ : Subgroup (Equiv.Perm V)) : Fintype (Orbital Γ) :=
  @Quotient.fintype _ _ (MulAction.orbitRel Γ (V × V)) (Classical.decRel _)
/-- The orbital class of an ordered pair $p = (i, j) \in V \times V$. -/
def orbitalMk (Γ : Subgroup (Equiv.Perm V)) (p : V × V) : Orbital Γ := Quotient.mk'' p
private lemma orbitalMk_surjective (Γ : Subgroup (Equiv.Perm V)) :
    Function.Surjective (orbitalMk Γ) := Quotient.exists_rep
private lemma orbitalMk_eq_iff {Γ : Subgroup (Equiv.Perm V)} {p q : V × V} :
    orbitalMk Γ p = orbitalMk Γ q ↔ p ∈ MulAction.orbit Γ q := by
  change Quotient.mk'' p = Quotient.mk'' q ↔ _; rw [Quotient.eq'']; rfl
@[simp] private lemma orbitalMk_apply_perm {Γ : Subgroup (Equiv.Perm V)} {γ : Equiv.Perm V}
    (hγ : γ ∈ Γ) (i j : V) : orbitalMk Γ (γ i, γ j) = orbitalMk Γ (i, j) :=
  orbitalMk_eq_iff.mpr ⟨⟨γ, hγ⟩, rfl⟩
/-- The $\{0, 1\}$-valued orbital matrix $A_r \in \mathbb{R}^{V \times V}$ of $\mathcal{O}_r$. -/
def orbitalMatrix (Γ : Subgroup (Equiv.Perm V)) (r : Orbital Γ) : Matrix V V ℝ :=
  Matrix.of fun i j ↦ if orbitalMk Γ (i, j) = r then 1 else 0
@[simp, grind =] lemma orbitalMatrix_apply (Γ : Subgroup (Equiv.Perm V)) (r : Orbital Γ)
    (i j : V) : orbitalMatrix Γ r i j = if orbitalMk Γ (i, j) = r then 1 else 0 := rfl
lemma isZeroOneMatrix_orbitalMatrix (Γ : Subgroup (Equiv.Perm V)) (r : Orbital Γ) :
    AssociationScheme.IsZeroOneMatrix (orbitalMatrix Γ r) :=
  fun i j ↦ by by_cases h : orbitalMk Γ (i, j) = r <;> simp [h]
lemma orbitalMatrix_ne_zero (Γ : Subgroup (Equiv.Perm V)) (r : Orbital Γ) :
    orbitalMatrix Γ r ≠ 0 := fun h0 ↦ by
  obtain ⟨⟨i, j⟩, hr⟩ := orbitalMk_surjective Γ r; simpa [hr] using congrFun (congrFun h0 i) j
lemma sum_orbitalMatrix [Fintype V] (Γ : Subgroup (Equiv.Perm V)) :
    ∑ r : Orbital Γ, orbitalMatrix Γ r = AssociationScheme.allOnes V ℝ := Matrix.ext fun i j ↦ by
  rw [Matrix.sum_apply, AssociationScheme.allOnes_apply, Finset.sum_eq_single (orbitalMk Γ (i, j))]
    <;> simp +contextual [orbitalMatrix_apply, eq_comm]
lemma linearIndependent_orbitalMatrix [Finite V] (Γ : Subgroup (Equiv.Perm V)) :
    LinearIndependent ℝ (orbitalMatrix Γ) := by
  cases nonempty_fintype V; exact AssociationScheme.linearIndependent_of_sum_allOnes_real
    (isZeroOneMatrix_orbitalMatrix Γ) (orbitalMatrix_ne_zero Γ) (sum_orbitalMatrix Γ)
/-- Canonical diagonal orbital $\mathcal{O}_0 = \{(i, i) \mid i \in V\}$ on a nonempty set $V$. -/
def diagOrbital [Nonempty V] (Γ : Subgroup (Equiv.Perm V)) : Orbital Γ :=
  orbitalMk Γ (Classical.arbitrary V, Classical.arbitrary V)
lemma orbitalMk_eq_diagOrbital_iff [Nonempty V] (Γ : Subgroup (Equiv.Perm V))
    [MulAction.IsPretransitive Γ V] (i j : V) : orbitalMk Γ (i, j) = diagOrbital Γ ↔ i = j := by
  rw [diagOrbital, orbitalMk_eq_iff]
  exact ⟨fun ⟨⟨_, _⟩, hEq⟩ ↦ (congrArg Prod.fst hEq).symm.trans (congrArg Prod.snd hEq),
    by rintro rfl; obtain ⟨γ, hγ⟩ := MulAction.exists_smul_eq Γ (Classical.arbitrary V) i
       exact ⟨γ, Prod.ext hγ hγ⟩⟩
/-- For transitive $\Gamma$, the diagonal orbital matrix is $I_V$. -/
theorem orbitalMatrix_diagOrbital [Nonempty V] [DecidableEq V] (Γ : Subgroup (Equiv.Perm V))
    [MulAction.IsPretransitive Γ V] : orbitalMatrix Γ (diagOrbital Γ) = 1 :=
  Matrix.ext fun i j ↦ by simp [orbitalMatrix_apply, orbitalMk_eq_diagOrbital_iff, Matrix.one_apply]
/-- Path-count intersection number $c_{rs}^u$ on orbitals of $\Gamma$. -/
def orbitalIntersectionNumber [Fintype V] (Γ : Subgroup (Equiv.Perm V)) (r s u : Orbital Γ) : ℕ :=
  Quotient.liftOn' u (fun p : V × V ↦ (Finset.univ.filter fun k : V ↦
      orbitalMk Γ (p.1, k) = r ∧ orbitalMk Γ (k, p.2) = s).card)
    (fun ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ ⟨⟨γ, hγ⟩, hEq⟩ ↦ by
      have hi : γ i₂ = i₁ := congrArg Prod.fst hEq; have hj : γ j₂ = j₁ := congrArg Prod.snd hEq
      symm; refine Finset.card_bij (fun k _ ↦ γ k) (fun k hk ↦ ?_) (fun _ _ _ _ h ↦ γ.injective h)
        (fun k hk ↦ ⟨γ⁻¹ k, ?_, γ.apply_symm_apply k⟩) <;>
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      · rwa [← hi, ← hj, orbitalMk_apply_perm hγ, orbitalMk_apply_perm hγ]
      · rwa [show i₂ = γ⁻¹ i₁ by simp [← hi], show j₂ = γ⁻¹ j₁ by simp [← hj],
          orbitalMk_apply_perm (Γ.inv_mem hγ), orbitalMk_apply_perm (Γ.inv_mem hγ)])
lemma orbitalIntersectionNumber_eq_card_filter [Fintype V] (Γ : Subgroup (Equiv.Perm V))
    (r s : Orbital Γ) {u : Orbital Γ} {i j : V} (hu : orbitalMk Γ (i, j) = u) :
    orbitalIntersectionNumber Γ r s u = (Finset.univ.filter fun k : V ↦
      orbitalMk Γ (i, k) = r ∧ orbitalMk Γ (k, j) = s).card := by subst hu; rfl
/-- Orbital product expansion $A_r A_s = \sum_u c_{rs}^u A_u$. -/
theorem orbitalMatrix_mul_eq_sum [Fintype V] (Γ : Subgroup (Equiv.Perm V)) (r s : Orbital Γ) :
    orbitalMatrix Γ r * orbitalMatrix Γ s =
      ∑ u : Orbital Γ, (orbitalIntersectionNumber Γ r s u : ℝ) • orbitalMatrix Γ u :=
  Matrix.ext fun i j ↦ by
    rw [Matrix.mul_apply, Matrix.sum_apply, Finset.sum_eq_single (orbitalMk Γ (i, j))]
    · simp [orbitalMatrix_apply, orbitalIntersectionNumber_eq_card_filter Γ r s rfl, ← ite_and,
        and_comm]
    · exact fun _ _ hne ↦ by simp [orbitalMatrix_apply, Ne.symm hne]
    · exact fun h ↦ (h (Finset.mem_univ _)).elim
end Orbitals
section OrbitalBasis
variable {V : Type*} [Fintype V] [DecidableEq V]
lemma orbitalMatrix_mem_orbitCentralizer (Γ : Subgroup (Equiv.Perm V)) (r : Orbital Γ) :
    orbitalMatrix Γ r ∈ orbitCentralizer Γ := mem_orbitCentralizer_iff_const_on_orbits.mpr
  fun _ hγ i j ↦ by simp [orbitalMatrix_apply, orbitalMk_apply_perm hγ]
private def orbitalCoeff {Γ : Subgroup (Equiv.Perm V)} (X : orbitCentralizer Γ) (r : Orbital Γ) :
    ℝ := Quotient.liftOn' r (fun p : V × V ↦ X.1 p.1 p.2)
  (fun p q hpq ↦ (mem_orbitCentralizer_iff_eq_on_orbit.mp X.2) p q hpq)
private lemma eq_sum_orbitalCoeff {Γ : Subgroup (Equiv.Perm V)} (X : orbitCentralizer Γ) :
    X.1 = ∑ r : Orbital Γ, orbitalCoeff X r • orbitalMatrix Γ r := Matrix.ext fun i j ↦ by
  rw [Matrix.sum_apply, Finset.sum_eq_single (orbitalMk Γ (i, j))]
  · simp only [Matrix.smul_apply, orbitalMatrix_apply, ↓reduceIte, smul_eq_mul, mul_one]; rfl
  · exact fun _ _ hne ↦ by simp [orbitalMatrix_apply, Ne.symm hne]
  · exact fun h ↦ (h (Finset.mem_univ _)).elim
/-- Lemma A.3: $\mathbb{R}$-basis $\{A_r\}$ of $\mathcal{A}_\Gamma$. -/
def orbitalBasis (Γ : Subgroup (Equiv.Perm V)) : Module.Basis (Orbital Γ) ℝ (orbitCentralizer Γ) :=
  Module.Basis.mk (v := fun r ↦ ⟨orbitalMatrix Γ r, orbitalMatrix_mem_orbitCentralizer Γ r⟩)
    (Fintype.linearIndependent_iff.mpr fun c hc ↦ Fintype.linearIndependent_iff.mp
      (linearIndependent_orbitalMatrix Γ) c (by simpa using congrArg Subtype.val hc))
    (fun X _ ↦ by rw [Submodule.mem_span_range_iff_exists_fun]
                  exact ⟨orbitalCoeff X, Subtype.ext (by simpa using (eq_sum_orbitalCoeff X).symm)⟩)
@[simp, grind =] lemma coe_orbitalBasis (Γ : Subgroup (Equiv.Perm V)) (r : Orbital Γ) :
    ((orbitalBasis Γ r : orbitCentralizer Γ) : Matrix V V ℝ) = orbitalMatrix Γ r := by
  simp [orbitalBasis]
/-- Lemma A.3: unique orbital expansion $X = \sum_r c_r A_r$. -/
theorem existsUnique_eq_sum_orbitalMatrix (Γ : Subgroup (Equiv.Perm V)) {X : Matrix V V ℝ}
    (hX : X ∈ orbitCentralizer Γ) : ∃! c : Orbital Γ → ℝ, X = ∑ r, c r • orbitalMatrix Γ r := by
  refine ⟨orbitalCoeff ⟨X, hX⟩, eq_sum_orbitalCoeff ⟨X, hX⟩, fun c hc ↦ funext fun r ↦ ?_⟩
  have hd : ∑ u : Orbital Γ, (c u - orbitalCoeff ⟨X, hX⟩ u) • orbitalMatrix Γ u = 0 := by
    simp_rw [sub_smul, Finset.sum_sub_distrib, ← hc, ← eq_sum_orbitalCoeff ⟨X, hX⟩, sub_self]
  exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp (linearIndependent_orbitalMatrix Γ) _ hd r)
end OrbitalBasis
/-! ### Real Symmetric Association Schemes, Strata, and Character Orthogonality -/
/-- Real stratum projector $S_e = \mathrm{Re}(E_e) \in \mathbb{R}^{\Omega \times \Omega}$. -/
def realStratumProj {Ω J : Type*} (E : J → Matrix Ω Ω ℂ) (e : J) : Matrix Ω Ω ℝ :=
  (E e).map Complex.re
@[simp, grind =] lemma realStratumProj_apply {Ω J : Type*} (E : J → Matrix Ω Ω ℂ) (e : J)
    (x y : Ω) : realStratumProj E e x y = (E e x y).re := rfl
/-- Euclidean stratum subspace $W_e = \mathrm{Im}(S_e) \le \mathbb{R}^\Omega$. -/
def stratumSubspace {Ω J : Type*} [Fintype Ω] [DecidableEq Ω] (S : J → Matrix Ω Ω ℝ) (e : J) :
    Submodule ℝ (EuclideanSpace ℝ Ω) := LinearMap.range (S e).toEuclideanLin
section RealSchemeMatrices
variable {Ω I J : Type*} [Fintype Ω]
/-- Valency $a_i = p_{ii}^{i_0} \in \mathbb{N}$ of the $i$-th associate class. -/
def schemeValency (A : I → Matrix Ω Ω ℝ) (i : I) : ℕ :=
  AssociationScheme.valency (fun k ↦ (A k).map Complex.ofRealHom) i
lemma schemeValency_def (A : I → Matrix Ω Ω ℝ) (i : I) :
    schemeValency A i = AssociationScheme.valency (fun k ↦ (A k).map Complex.ofRealHom) i := rfl
/-- Real character table $C \in \mathbb{R}^{I \times J}$, $C_{(i,e)} = \mathrm{Re}(P_{e,i})$. -/
def schemeCharMatrix (A : I → Matrix Ω Ω ℝ) (E : J → Matrix Ω Ω ℂ) : Matrix I J ℝ := Matrix.of
  fun i e ↦ (AssociationScheme.firstEigenmatrix (fun k ↦ (A k).map Complex.ofRealHom) E e i).re
@[simp, grind =] lemma schemeCharMatrix_apply (A : I → Matrix Ω Ω ℝ) (E : J → Matrix Ω Ω ℂ)
    (i : I) (e : J) : schemeCharMatrix A E i e =
      (AssociationScheme.firstEigenmatrix (fun k ↦ (A k).map Complex.ofRealHom) E e i).re := rfl
/-- Dual matrix $D \in \mathbb{R}^{J \times I}$, $D_{(e,i)} = |\Omega|^{-1}\mathrm{Re}(Q_{i,e})$. -/
def schemeDualMatrix (A : I → Matrix Ω Ω ℝ) (E : J → Matrix Ω Ω ℂ) : Matrix J I ℝ :=
  Matrix.of fun e i ↦ (Fintype.card Ω : ℝ)⁻¹ *
    (AssociationScheme.secondEigenmatrix (fun k ↦ (A k).map Complex.ofRealHom) E i e).re
@[simp, grind =] lemma schemeDualMatrix_apply (A : I → Matrix Ω Ω ℝ) (E : J → Matrix Ω Ω ℂ)
    (e : J) (i : I) : schemeDualMatrix A E e i = (Fintype.card Ω : ℝ)⁻¹ *
      (AssociationScheme.secondEigenmatrix (fun k ↦ (A k).map Complex.ofRealHom) E i e).re := rfl
end RealSchemeMatrices
section RealSchemeBridge
variable {Ω I : Type*} [Fintype Ω] [DecidableEq Ω] [Fintype I]
/-- A real symmetric association scheme on $\Omega$ with diagonal index $i_0 \in I$. -/
def IsRealSymmAssociationScheme (i₀ : I) (A : I → Matrix Ω Ω ℝ) : Prop :=
  A i₀ = 1 ∧ (∀ i, AssociationScheme.IsZeroOneMatrix (A i)) ∧ (∀ i, A i ≠ 0) ∧
    ∑ i, A i = AssociationScheme.allOnes Ω ℝ ∧ (∀ i, (A i)ᵀ = A i) ∧
    (∀ i j, A i * A j ∈ Submodule.span ℝ (Set.range A))
lemma IsRealSymmAssociationScheme.toComplex {i₀ : I} {A : I → Matrix Ω Ω ℝ}
    (hA : IsRealSymmAssociationScheme i₀ A) :
    IsSymmAssociationScheme i₀ (fun i ↦ (A i).map Complex.ofRealHom) :=
  AssociationScheme.isSymmAssociationScheme_of_real hA.1 hA.2.1 hA.2.2.1 hA.2.2.2.1 hA.2.2.2.2.1
    hA.2.2.2.2.2
lemma exists_primitiveIdempotentBasis_of_real [DecidableEq I] {i₀ : I} {A : I → Matrix Ω Ω ℝ}
    (hA : IsRealSymmAssociationScheme i₀ A) :
    ∃ E : I → Matrix Ω Ω ℂ, hA.toComplex.1.IsPrimitiveIdempotentBasis i₀ E :=
  hA.toComplex.isCommAssociationScheme.exists_primitiveIdempotentBasis
lemma schemeValency_eq_intersectionNumber {i₀ : I} {A : I → Matrix Ω Ω ℝ}
    (hA : IsRealSymmAssociationScheme i₀ A) (i : I) :
    schemeValency A i =
      AssociationScheme.intersectionNumber (fun k ↦ (A k).map Complex.ofRealHom) i i i₀ ∧
    0 < schemeValency A i :=
  ⟨by rw [schemeValency_def, hA.toComplex.1.valency_eq_intersectionNumber,
      hA.toComplex.1.transposeIndex_eq_self_of_isSymm (hA.toComplex.isSymm i)],
   hA.toComplex.1.valency_pos i⟩
end RealSchemeBridge
section RealAssociationSchemeProps
variable {Ω I J : Type*} [Fintype Ω] [DecidableEq Ω] [Fintype I] [Fintype J] [DecidableEq J]
  {i₀ : I} {A : I → Matrix Ω Ω ℝ} {e₀ : J} {E : J → Matrix Ω Ω ℂ}
  (hA : IsRealSymmAssociationScheme i₀ A) (hE : hA.toComplex.1.IsPrimitiveIdempotentBasis e₀ E)
private lemma card_vertex_ne_zero (hA : IsRealSymmAssociationScheme i₀ A) {R : Type*}
    [AddGroupWithOne R] [CharZero R] : (Fintype.card Ω : R) ≠ 0 :=
  Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr hA.toComplex.1.nonempty_vertex).ne'
private lemma schemeValency_ne_zero (hA : IsRealSymmAssociationScheme i₀ A) (i : I) :
    (schemeValency A i : ℝ) ≠ 0 :=
  Nat.cast_ne_zero.mpr (schemeValency_eq_intersectionNumber hA i).2.ne'
include hA hE
private lemma map_ofReal_realStratumProj (e : J) :
    (realStratumProj E e).map Complex.ofRealHom = E e :=
  Matrix.ext fun x y ↦ ofReal_eq_of_im_eq_zero
    (hA.toComplex.im_apply_eq_zero_of_isIdempotentElem (hE.mem_boseMesner e) (hE.mul_self e) x y)
private lemma map_ofReal_schemeCharMatrix : (schemeCharMatrix A E).map Complex.ofRealHom =
    (AssociationScheme.firstEigenmatrix (fun k ↦ (A k).map Complex.ofRealHom) E)ᵀ :=
  Matrix.ext fun i e ↦ ofReal_eq_of_im_eq_zero
    (hE.im_firstEigenmatrix_eq_zero_of_isSymm hA.toComplex e i)
private lemma ofReal_schemeDualMatrix_apply (e : J) (i : I) :
    (schemeDualMatrix A E e i : ℂ) = (Fintype.card Ω : ℂ)⁻¹ *
      AssociationScheme.secondEigenmatrix (fun k ↦ (A k).map Complex.ofRealHom) E i e := by
  rw [schemeDualMatrix_apply, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast,
    ofReal_eq_of_im_eq_zero (hE.im_secondEigenmatrix_eq_zero_of_isSymm hA.toComplex i e)]
private lemma map_ofReal_schemeDualMatrix : (schemeDualMatrix A E).map Complex.ofRealHom =
    (Fintype.card Ω : ℂ)⁻¹ •
      (AssociationScheme.secondEigenmatrix (fun k ↦ (A k).map Complex.ofRealHom) E)ᵀ :=
  Matrix.ext fun e i ↦ by simp only [Matrix.map_apply, Complex.ofRealHom_eq_coe, Matrix.smul_apply,
    Matrix.transpose_apply, smul_eq_mul, ofReal_schemeDualMatrix_apply hA hE]
lemma isSymm_realStratumProj (e : J) : (realStratumProj E e).IsSymm := Matrix.ext fun x y ↦ by
  simpa [realStratumProj_apply] using congrArg Complex.re (congrFun (congrFun
    (hA.toComplex.isSymm_of_mem_boseMesnerSubmodule (hE.mem_boseMesner e)) x) y)
lemma realStratumProj_mul (e f : J) :
    realStratumProj E e * realStratumProj E f = if e = f then realStratumProj E e else 0 := by
  apply map_ofReal_inj; rw [Matrix.map_mul, map_ofReal_realStratumProj hA hE e,
    map_ofReal_realStratumProj hA hE f, hE.mul_eq e f]
  by_cases hef : e = f <;> simp [hef, map_ofReal_realStratumProj hA hE]
lemma sum_realStratumProj : ∑ e : J, realStratumProj E e = 1 := by
  ext x y; have h := congrArg Complex.re (congrFun (congrFun hE.sum_eq_one x) y)
  rw [Matrix.sum_apply, Complex.re_sum] at h; rw [Matrix.sum_apply]
  by_cases hxy : x = y <;> simpa [Matrix.one_apply, hxy] using h
/-- Lemma A.5(i): pairwise orthogonality $W_e \perp W_f$ for $e \neq f$. -/
theorem orthogonal_stratumSubspace {e f : J} (hef : e ≠ f) :
    Submodule.IsOrtho (stratumSubspace (realStratumProj E) e)
      (stratumSubspace (realStratumProj E) f) := by
  rw [Submodule.isOrtho_iff_inner_eq]; rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
  have hsym : (realStratumProj E f).toEuclideanLin.IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr (isSymm_realStratumProj hA hE f)
  rw [← hsym, ← toEuclideanLin_mul_apply, realStratumProj_mul hA hE f e]; simp [hef.symm]
/-- Lemma A.5(i): stratum direct-sum completeness $\bigsqcup_e W_e = \top$. -/
theorem iSup_stratumSubspace_eq_top : (⨆ e : J, stratumSubspace (realStratumProj E) e) = ⊤ :=
  eq_top_iff.mpr fun v _ ↦ by
    have hv := congrArg (fun M ↦ M.toEuclideanLin v) (sum_realStratumProj hA hE).symm
    rw [show v = ∑ e : J, (realStratumProj E e).toEuclideanLin v by simpa [map_sum] using hv]
    exact Submodule.sum_mem _ fun e _ ↦ le_iSup (stratumSubspace (realStratumProj E)) e ⟨v, rfl⟩
lemma adj_mul_realStratumProj (i : I) (e : J) :
    A i * realStratumProj E e = schemeCharMatrix A E i e • realStratumProj E e := by
  apply map_ofReal_inj; rw [Matrix.map_mul, map_ofReal_realStratumProj hA hE e,
    show (schemeCharMatrix A E i e • realStratumProj E e).map Complex.ofRealHom =
      (schemeCharMatrix A E i e : ℂ) • E e by rw [← map_ofReal_realStratumProj hA hE e]; ext; simp]
  exact (hE.adj_mul_idempotent i e).trans
    (congrArg (· • E e) (congrFun (congrFun (map_ofReal_schemeCharMatrix hA hE) i) e).symm)
/-- Lemma A.5(ii): each $W_e$ is a sub-eigenspace of the Bose--Mesner span. -/
theorem stratumSubspace_le_eigenspace {M : Matrix Ω Ω ℝ}
    (hM : M ∈ Submodule.span ℝ (Set.range A)) (e : J) :
    ∃ μ : ℝ, M * realStratumProj E e = μ • realStratumProj E e ∧
      ∀ v ∈ stratumSubspace (realStratumProj E) e, M.toEuclideanLin v = μ • v := by
  rw [Submodule.mem_span_range_iff_exists_fun] at hM; obtain ⟨c, rfl⟩ := hM
  have hmul : (∑ i : I, c i • A i) * realStratumProj E e =
      (∑ i : I, c i * schemeCharMatrix A E i e) • realStratumProj E e := by
    rw [Finset.sum_mul, Finset.sum_smul]; exact Finset.sum_congr rfl fun i _ ↦ by
      rw [Matrix.smul_mul, adj_mul_realStratumProj hA hE i e, smul_smul]
  exact ⟨_, hmul, fun _ ⟨u, hu⟩ ↦ by
    rw [← hu, ← toEuclideanLin_mul_apply, hmul, map_smul, LinearMap.smul_apply]⟩
/-- Lemma A.5(iii): spectral expansion $A_i = \sum_e C_{(i, e)} S_e$. -/
theorem adj_eq_sum_schemeCharMatrix (i : I) :
    A i = ∑ e : J, schemeCharMatrix A E i e • realStratumProj E e := by
  rw [← Matrix.mul_one (A i), ← sum_realStratumProj hA hE, Matrix.mul_sum]
  exact Finset.sum_congr rfl fun e _ ↦ adj_mul_realStratumProj hA hE i e
/-- Lemma A.5(iii): trivial projector $S_{e_0} = |\Omega|^{-1} J$. -/
theorem realStratumProj_e₀ :
    realStratumProj E e₀ = (Fintype.card Ω : ℝ)⁻¹ • AssociationScheme.allOnes Ω ℝ := by
  ext x y; rw [realStratumProj_apply, hE.apply_j₀]; simp [AssociationScheme.allOnes_apply]
/-- Lemma A.5(iv): dual expansion $S_e = \sum_i D_{(e, i)} A_i$. -/
theorem realStratumProj_eq_sum_schemeDualMatrix (e : J) :
    realStratumProj E e = ∑ i : I, schemeDualMatrix A E e i • A i := map_ofReal_inj <| by
  rw [map_ofReal_realStratumProj hA hE e, hE.idempotent_eq_sum_secondEigenmatrix e, Finset.smul_sum]
  ext x y; simp only [Matrix.sum_apply, Matrix.map_apply, Matrix.smul_apply, map_sum, smul_eq_mul,
    Complex.ofRealHom_eq_coe, Complex.ofReal_mul]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [ofReal_schemeDualMatrix_apply hA hE e i, mul_assoc]
lemma trace_realStratumProj_eq_multiplicity (e : J) :
    (realStratumProj E e).trace = (AssociationScheme.multiplicity (E e) : ℝ) := by
  simpa [Matrix.trace] using congrArg Complex.re (hE.trace_eq_multiplicity e)
lemma trace_realStratumProj_pos (e : J) : 0 < (realStratumProj E e).trace := by
  rw [trace_realStratumProj_eq_multiplicity hA hE e]; exact Nat.cast_pos.mpr (hE.multiplicity_pos e)
/-- Lemma A.6(i): right-inverse identity $C D = I$. -/
theorem schemeCharMatrix_mul_schemeDualMatrix [DecidableEq I] :
    schemeCharMatrix A E * schemeDualMatrix A E = 1 := map_ofReal_inj <| by
  rw [Matrix.map_mul, map_ofReal_schemeCharMatrix hA hE, map_ofReal_schemeDualMatrix hA hE,
    Matrix.mul_smul, ← Matrix.transpose_mul, hE.secondEigenmatrix_mul_firstEigenmatrix,
    Matrix.transpose_smul, Matrix.transpose_one, smul_smul,
    inv_mul_cancel₀ (card_vertex_ne_zero hA), one_smul]
  exact (Matrix.map_one Complex.ofRealHom (map_zero _) (map_one _)).symm
/-- Lemma A.6(i): left-inverse identity $D C = I$. -/
theorem schemeDualMatrix_mul_schemeCharMatrix :
    schemeDualMatrix A E * schemeCharMatrix A E = 1 := map_ofReal_inj <| by
  rw [Matrix.map_mul, map_ofReal_schemeDualMatrix hA hE, map_ofReal_schemeCharMatrix hA hE,
    Matrix.smul_mul, ← Matrix.transpose_mul, hE.firstEigenmatrix_mul_secondEigenmatrix,
    Matrix.transpose_smul, Matrix.transpose_one, smul_smul,
    inv_mul_cancel₀ (card_vertex_ne_zero hA), one_smul]
  exact (Matrix.map_one Complex.ofRealHom (map_zero _) (map_one _)).symm
lemma schemeCharMatrix_i₀ (e : J) : schemeCharMatrix A E i₀ e = 1 := by
  rw [schemeCharMatrix_apply, hE.firstEigenmatrix_i₀ e, Complex.one_re]
lemma schemeCharMatrix_e₀ (i : I) : schemeCharMatrix A E i e₀ = (schemeValency A i : ℝ) := by
  rw [schemeCharMatrix_apply, hE.firstEigenmatrix_j₀ i, schemeValency_def, Complex.natCast_re]
/-- Lemma A.6(i) (`\label{lemma:characters}`, repaired): $D_{(e_0, i)} = |\Omega|^{-1}$. -/
theorem schemeDualMatrix_e₀ (i : I) : schemeDualMatrix A E e₀ i = (Fintype.card Ω : ℝ)⁻¹ := by
  rw [schemeDualMatrix_apply, hE.secondEigenmatrix_j₀ i, Complex.one_re, mul_one]
lemma schemeDualMatrix_i₀ (e : J) :
    schemeDualMatrix A E e i₀ = (realStratumProj E e).trace / (Fintype.card Ω : ℝ) := by
  rw [schemeDualMatrix_apply, hE.secondEigenmatrix_i₀ e, Complex.natCast_re,
    ← trace_realStratumProj_eq_multiplicity hA hE e, div_eq_inv_mul]
/-- Lemma A.6(i): $d_e C_{(i, e)} = |\Omega| a_i D_{(e, i)}$. -/
theorem scheme_reciprocity (i : I) (e : J) :
    (realStratumProj E e).trace * schemeCharMatrix A E i e =
      (Fintype.card Ω : ℝ) * (schemeValency A i : ℝ) * schemeDualMatrix A E e i := by
  have hrec := congrArg Complex.re (hE.reciprocity i e)
  simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.natCast_re,
    Complex.natCast_im, mul_zero, sub_zero] at hrec
  rw [trace_realStratumProj_eq_multiplicity hA hE e, schemeCharMatrix_apply, schemeDualMatrix_apply,
    schemeValency_def]; field_simp [card_vertex_ne_zero (R := ℝ) hA]; linarith
/-- Lemma A.6(ii): row orthogonality of $C$. -/
theorem schemeCharMatrix_orthogonality_row [DecidableEq I] (i j : I) :
    ∑ e : J, schemeCharMatrix A E i e * schemeCharMatrix A E j e * (realStratumProj E e).trace =
      if i = j then (schemeValency A i : ℝ) * (Fintype.card Ω : ℝ) else 0 := by
  trans (Fintype.card Ω : ℝ) * (schemeValency A j : ℝ) *
    (schemeCharMatrix A E * schemeDualMatrix A E) i j
  · rw [Matrix.mul_apply, Finset.mul_sum]; exact Finset.sum_congr rfl fun e _ ↦ by
      linear_combination schemeCharMatrix A E i e * scheme_reciprocity hA hE j e
  · by_cases h : i = j <;> simp [schemeCharMatrix_mul_schemeDualMatrix hA hE, h, mul_comm]
/-- Lemma A.6(iii) (`\label{lemma:characters}`, repaired): column orthogonality of $C$. -/
theorem schemeCharMatrix_orthogonality_col (e f : J) :
    ∑ i : I, (schemeValency A i : ℝ)⁻¹ * schemeCharMatrix A E i e * schemeCharMatrix A E i f =
      if e = f then (Fintype.card Ω : ℝ) / (realStratumProj E e).trace else 0 := by
  trans ((Fintype.card Ω : ℝ) / (realStratumProj E e).trace) *
    (schemeDualMatrix A E * schemeCharMatrix A E) e f
  · rw [Matrix.mul_apply, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    field_simp [(trace_realStratumProj_pos hA hE e).ne', schemeValency_ne_zero hA i]
    linear_combination schemeCharMatrix A E i f * scheme_reciprocity hA hE i e
  · simp [schemeDualMatrix_mul_schemeCharMatrix hA hE, Matrix.one_apply]
/-- Lemma A.6(iv): row orthogonality of $D$. -/
theorem schemeDualMatrix_orthogonality_row (e f : J) :
    ∑ i : I, schemeDualMatrix A E e i * schemeDualMatrix A E f i * (schemeValency A i : ℝ) =
      if e = f then (realStratumProj E e).trace / (Fintype.card Ω : ℝ) else 0 := by
  trans ((realStratumProj E e).trace / (Fintype.card Ω : ℝ)) *
    (schemeDualMatrix A E * schemeCharMatrix A E) f e
  · rw [Matrix.mul_apply, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    field_simp [card_vertex_ne_zero (R := ℝ) hA]
    linear_combination -schemeDualMatrix A E f i * scheme_reciprocity hA hE i e
  · simp [schemeDualMatrix_mul_schemeCharMatrix hA hE, Matrix.one_apply, eq_comm]
/-- Lemma A.6(v): column orthogonality of $D$. -/
theorem schemeDualMatrix_orthogonality_col [DecidableEq I] (i j : I) :
    ∑ e : J, ((realStratumProj E e).trace)⁻¹ * schemeDualMatrix A E e i *
        schemeDualMatrix A E e j =
      (if i = j then (1 : ℝ) else 0) / ((Fintype.card Ω : ℝ) * (schemeValency A i : ℝ)) := by
  trans (((Fintype.card Ω : ℝ) * (schemeValency A i : ℝ))⁻¹) *
    (schemeCharMatrix A E * schemeDualMatrix A E) i j
  · rw [Matrix.mul_apply, Finset.mul_sum]; refine Finset.sum_congr rfl fun e _ ↦ ?_
    field_simp [card_vertex_ne_zero (R := ℝ) hA, schemeValency_ne_zero hA i,
      (trace_realStratumProj_pos hA hE e).ne']
    linear_combination -schemeDualMatrix A E e j * scheme_reciprocity hA hE i e
  · simp [schemeCharMatrix_mul_schemeDualMatrix hA hE, Matrix.one_apply, div_eq_inv_mul]
end RealAssociationSchemeProps
/-! ### Simplex Association Scheme, Regular Simplex Gram Matrix, and Erratum 1 -/
section SimplexAdj
variable (V : Type*) [DecidableEq V]
/-- Real adjacency family of the $1$-class simplex scheme on $V$: $A_0 = I_V$, $A_1 = J_V - I_V$. -/
def simplexAdj (i : Fin 2) : Matrix V V ℝ := if i = 0 then 1 else AssociationScheme.allOnes V ℝ - 1
@[simp, grind =] lemma simplexAdj_zero : simplexAdj V 0 = 1 := rfl
@[simp, grind =] lemma simplexAdj_one : simplexAdj V 1 = AssociationScheme.allOnes V ℝ - 1 := rfl
private lemma map_ofReal_simplexAdj :
    (fun i ↦ (simplexAdj V i).map Complex.ofRealHom) = AssociationScheme.completeSchemeAdj V := by
  ext i x y; fin_cases i <;> dsimp <;> by_cases hxy : x = y <;> simp [hxy, Matrix.one_apply]
end SimplexAdj
section SimplexProj
variable (V : Type*) [Fintype V] [DecidableEq V]
/-- Real stratum projectors of the simplex scheme: $S_0 = |V|^{-1} J_V$, $S_1 = I_V - S_0$. -/
def simplexStratumProj (e : Fin 2) : Matrix V V ℝ :=
  if e = 0 then (Fintype.card V : ℝ)⁻¹ • AssociationScheme.allOnes V ℝ
  else 1 - (Fintype.card V : ℝ)⁻¹ • AssociationScheme.allOnes V ℝ
@[simp, grind =] lemma simplexStratumProj_zero :
    simplexStratumProj V 0 = (Fintype.card V : ℝ)⁻¹ • AssociationScheme.allOnes V ℝ := rfl
@[simp, grind =] lemma simplexStratumProj_one :
    simplexStratumProj V 1 = 1 - (Fintype.card V : ℝ)⁻¹ • AssociationScheme.allOnes V ℝ := rfl
/-- Regular simplex Gram matrix $M = I_V - (|V| - 1)^{-1}(J_V - I_V)$. -/
def simplexGramMatrix : Matrix V V ℝ :=
  1 - ((Fintype.card V : ℝ) - 1)⁻¹ • (AssociationScheme.allOnes V ℝ - 1)
lemma simplexGramMatrix_def : simplexGramMatrix V =
    1 - ((Fintype.card V : ℝ) - 1)⁻¹ • (AssociationScheme.allOnes V ℝ - 1) := rfl
end SimplexProj
section SimplexOrbitals
private lemma exists_perm_apply_eq_of_ne {V : Type*} {i j k l : V} (hij : i ≠ j) (hkl : k ≠ l) :
    ∃ γ : Equiv.Perm V, γ i = k ∧ γ j = l := by
  classical
  have hne : k ≠ Equiv.swap i k j := fun h ↦
    hij ((Equiv.swap i k).injective ((Equiv.swap_apply_left i k).trans h))
  exact ⟨Equiv.swap (Equiv.swap i k j) l * Equiv.swap i k,
    by change Equiv.swap _ l (Equiv.swap i k i) = k; rw [Equiv.swap_apply_left]
       exact Equiv.swap_apply_of_ne_of_ne hne hkl, Equiv.swap_apply_left _ l⟩
lemma orbitalMk_top_eq_iff {V : Type*} (i j k l : V) :
    orbitalMk (⊤ : Subgroup (Equiv.Perm V)) (i, j) = orbitalMk ⊤ (k, l) ↔ (i = j ↔ k = l) := by
  classical
  rw [orbitalMk_eq_iff]; refine ⟨fun ⟨⟨γ, _⟩, hEq⟩ ↦ by cases hEq; exact γ.injective.eq_iff, ?_⟩
  intro hiff; by_cases hkl : k = l
  · have hij := hiff.mpr hkl; subst hkl hij; exact ⟨⟨Equiv.swap k i, Subgroup.mem_top _⟩,
      Prod.ext (Equiv.swap_apply_left k i) (Equiv.swap_apply_left k i)⟩
  · obtain ⟨γ, hγk, hγl⟩ := exists_perm_apply_eq_of_ne hkl (mt hiff.mp hkl)
    exact ⟨⟨γ, Subgroup.mem_top _⟩, Prod.ext hγk hγl⟩
/-- Appendix A.3.1: the full symmetric group on $|V| \ge 2$ has exactly $2$ orbitals. -/
theorem card_orbital_top_eq_two {V : Type*} [Fintype V] (hp : 2 ≤ Fintype.card V) :
    Fintype.card (Orbital (⊤ : Subgroup (Equiv.Perm V))) = 2 := by
  classical
  have ⟨x₀, y₀, hxy₀⟩ := @exists_pair_ne V (Fintype.one_lt_card_iff_nontrivial.mp (by omega))
  let f : Orbital (⊤ : Subgroup (Equiv.Perm V)) → Fin 2 := fun r ↦
    Quotient.liftOn' r (fun p : V × V ↦ if p.1 = p.2 then 0 else 1) fun ⟨i, j⟩ ⟨k, l⟩ h ↦ by
      have hiff := (orbitalMk_top_eq_iff i j k l).mp (orbitalMk_eq_iff.mpr h)
      by_cases hij : i = j <;> simp [hij, hiff.mp, mt hiff.mpr]
  refine (Fintype.card_of_bijective (f := f) ⟨fun r₁ r₂ hr ↦ ?_, fun b ↦ ?_⟩).trans (by simp)
  · rcases orbitalMk_surjective _ r₁, orbitalMk_surjective _ r₂ with ⟨⟨⟨i, j⟩, rfl⟩, ⟨⟨k, l⟩, rfl⟩⟩
    change (if i = j then (0 : Fin 2) else 1) = (if k = l then 0 else 1) at hr
    rw [orbitalMk_top_eq_iff]; by_cases hij : i = j <;> by_cases hkl : k = l <;> simp_all
  · fin_cases b; exacts [⟨orbitalMk ⊤ (x₀, x₀), by simp [f, orbitalMk]⟩,
      ⟨orbitalMk ⊤ (x₀, y₀), by simp [f, orbitalMk, hxy₀]⟩]
end SimplexOrbitals
section SimplexScheme
variable {V : Type*} [Fintype V] [DecidableEq V]
/-- Appendix A.3.1: $\mathcal{A}_{S_V} = \mathrm{span}_{\mathbb{R}}\{I_V, J_V - I_V\}$. -/
theorem orbitCentralizer_top_eq_span :
    (orbitCentralizer (⊤ : Subgroup (Equiv.Perm V))).toSubmodule =
      Submodule.span ℝ {1, AssociationScheme.allOnes V ℝ - 1} := by
  refine le_antisymm (fun A hA ↦ ?_) (Submodule.span_le.mpr ?_)
  · obtain ⟨c, rfl⟩ := (existsUnique_eq_sum_orbitalMatrix ⊤ hA).exists
    refine Submodule.sum_mem _ fun r _ ↦ Submodule.smul_mem _ _ ?_
    obtain ⟨⟨i₀, j₀⟩, rfl⟩ := orbitalMk_surjective _ r; by_cases h0 : i₀ = j₀
    · rw [show orbitalMatrix ⊤ (orbitalMk ⊤ (i₀, j₀)) = 1 from Matrix.ext fun i j ↦ by
        simp [orbitalMatrix_apply, orbitalMk_top_eq_iff, h0, Matrix.one_apply]]
      exact Submodule.subset_span (Set.mem_insert _ _)
    · suffices orbitalMatrix ⊤ (orbitalMk ⊤ (i₀, j₀)) = AssociationScheme.allOnes V ℝ - 1 by
        rw [this]; exact Submodule.subset_span (Set.mem_insert_of_mem _ rfl)
      ext i j; by_cases hij : i = j <;>
        simp [orbitalMatrix_apply, orbitalMk_top_eq_iff, h0, hij, AssociationScheme.allOnes_apply]
  · rintro M (rfl | rfl); exacts [(orbitCentralizer ⊤).one_mem,
      sub_mem (allOnes_mem_orbitCentralizer ⊤) (orbitCentralizer ⊤).one_mem]
private lemma simplexAdj_one_mul_one : simplexAdj V 1 * simplexAdj V 1 =
    ((Fintype.card V : ℝ) - 1) • simplexAdj V 0 + ((Fintype.card V : ℝ) - 2) • simplexAdj V 1 := by
  have hJJ : AssociationScheme.allOnes V ℝ * AssociationScheme.allOnes V ℝ =
      (Fintype.card V : ℝ) • AssociationScheme.allOnes V ℝ :=
    Matrix.ext fun _ _ ↦ by simp [Matrix.mul_apply, AssociationScheme.allOnes_apply]
  simp only [simplexAdj_zero, simplexAdj_one, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_one,
    Matrix.one_mul, hJJ]; ext x y; by_cases h : x = y <;> simp [h, AssociationScheme.allOnes_apply]
  ring
/-- Appendix A.3.1: `simplexAdj V` forms a real symmetric association scheme for $|V| \ge 2$. -/
theorem isRealSymmAssociationScheme_simplexAdj (hp : 2 ≤ Fintype.card V) :
    IsRealSymmAssociationScheme (0 : Fin 2) (simplexAdj V) := by
  have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  refine ⟨rfl, fun i x y ↦ by fin_cases i <;> by_cases h : x = y <;>
      simp [h, AssociationScheme.allOnes_apply],
    fun i h0 ↦ (AssociationScheme.isSymmAssociationScheme_completeSchemeAdj V).1.ne_zero i
      (by rw [← map_ofReal_simplexAdj]; simp [h0]),
    by ext; simp [Fin.sum_univ_two], fun i ↦ by fin_cases i <;> simp [Matrix.transpose_sub],
    fun i j ↦ ?_⟩
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, simplexAdj_zero,
    Matrix.one_mul, Matrix.mul_one, simplexAdj_one_mul_one]
  exacts [Submodule.subset_span ⟨0, rfl⟩, Submodule.subset_span ⟨1, rfl⟩,
    Submodule.subset_span ⟨1, rfl⟩,
    add_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))]
/-- Projectors, character table $C$, and dual matrix $D = p^{-1} C$ of the simplex scheme. -/
theorem schemeCharMatrix_simplexAdj (hp : 2 ≤ Fintype.card V) :
    realStratumProj (AssociationScheme.completeSchemeIdempotent V) = simplexStratumProj V ∧
    schemeCharMatrix (simplexAdj V) (AssociationScheme.completeSchemeIdempotent V) =
      Matrix.of ![![1, 1], ![(Fintype.card V : ℝ) - 1, -1]] ∧
    schemeDualMatrix (simplexAdj V) (AssociationScheme.completeSchemeIdempotent V) =
      (Fintype.card V : ℝ)⁻¹ • Matrix.of ![![1, 1], ![(Fintype.card V : ℝ) - 1, -1]] := by
  have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨h00, h01, h10, h11⟩ := AssociationScheme.firstEigenmatrix_completeScheme V
  have hC : schemeCharMatrix (simplexAdj V) (AssociationScheme.completeSchemeIdempotent V) =
      Matrix.of ![![1, 1], ![(Fintype.card V : ℝ) - 1, -1]] := by
    ext i e; rw [schemeCharMatrix_apply, map_ofReal_simplexAdj]; fin_cases i <;> fin_cases e <;>
      (simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, h00, h01, h10, h11]; simp)
  refine ⟨by ext e x y; fin_cases e <;> by_cases hxy : x = y <;> simp [hxy], hC, ?_⟩
  ext e i; rw [schemeDualMatrix_apply, map_ofReal_simplexAdj,
    AssociationScheme.secondEigenmatrix_completeScheme, ← map_ofReal_simplexAdj,
    ← schemeCharMatrix_apply, hC]; fin_cases e <;> fin_cases i <;> simp
/-- Intersection numbers and valencies of the simplex scheme ($p = |V| \ge 2$). -/
theorem simplex_intersectionNumbers (hp : 2 ≤ Fintype.card V) :
    let Aℂ := fun k ↦ (simplexAdj V k).map Complex.ofRealHom
    schemeValency (simplexAdj V) 0 = 1 ∧ schemeValency (simplexAdj V) 1 = Fintype.card V - 1 ∧
    AssociationScheme.intersectionNumber Aℂ 0 0 0 = 1 ∧
    AssociationScheme.intersectionNumber Aℂ 0 1 1 = 1 ∧
    AssociationScheme.intersectionNumber Aℂ 1 0 1 = 1 ∧
    AssociationScheme.intersectionNumber Aℂ 1 1 0 = Fintype.card V - 1 ∧
    AssociationScheme.intersectionNumber Aℂ 1 1 1 = Fintype.card V - 2 := by
  have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  dsimp only; rw [schemeValency_def, schemeValency_def, map_ofReal_simplexAdj]
  have hA := (AssociationScheme.isSymmAssociationScheme_completeSchemeAdj V).1
  have hE := AssociationScheme.isPrimitiveIdempotentBasis_completeSchemeIdempotent V
  have hk1 : AssociationScheme.valency (AssociationScheme.completeSchemeAdj V) 1 =
      Fintype.card V - 1 := Nat.cast_injective (R := ℂ) <| by
    rw [← hE.firstEigenmatrix_j₀ 1, (AssociationScheme.firstEigenmatrix_completeScheme V).2.1,
      Nat.cast_sub (by omega), Nat.cast_one]
  have h11 : AssociationScheme.completeSchemeAdj V 1 * AssociationScheme.completeSchemeAdj V 1 =
      ∑ k : Fin 2, (![((Fintype.card V - 1 : ℕ) : ℂ), ((Fintype.card V - 2 : ℕ) : ℂ)] k) •
        AssociationScheme.completeSchemeAdj V k := by
    rw [← map_ofReal_simplexAdj, ← Matrix.map_mul, simplexAdj_one_mul_one, Fin.sum_univ_two]
    ext x y; by_cases hxy : x = y <;>
      simp [hxy, Nat.cast_sub (by omega : 1 ≤ Fintype.card V), Nat.cast_sub hp]
  exact ⟨hA.valency_i₀, hk1, by simpa using hA.intersectionNumber_i₀_left 0 0,
    by simpa using hA.intersectionNumber_i₀_left 1 1,
    by simpa using hA.intersectionNumber_i₀_right 1 1,
    Nat.cast_injective (hA.eq_intersectionNumber_of_mul_eq_sum h11 0).symm,
    Nat.cast_injective (hA.eq_intersectionNumber_of_mul_eq_sum h11 1).symm⟩
/-- Appendix A.3.1: regular simplex Gram decomposition $M = \frac{p}{p - 1} S_1$. -/
theorem simplexGramMatrix_eq_smul_simplexStratumProj (hp : 2 ≤ Fintype.card V) :
    simplexGramMatrix V ∈ orbitCentralizer (⊤ : Subgroup (Equiv.Perm V)) ∧ simplexGramMatrix V =
      ((Fintype.card V : ℝ) / ((Fintype.card V : ℝ) - 1)) • simplexStratumProj V 1 := by
  have hp0 : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hp1 : (Fintype.card V : ℝ) - 1 ≠ 0 :=
    sub_ne_zero.mpr (by exact_mod_cast (by omega : Fintype.card V ≠ 1))
  refine ⟨sub_mem (orbitCentralizer ⊤).one_mem (Subalgebra.smul_mem _
      (sub_mem (allOnes_mem_orbitCentralizer ⊤) (orbitCentralizer ⊤).one_mem) _),
    Matrix.ext fun i j ↦ ?_⟩
  simp only [simplexGramMatrix_def, simplexStratumProj_one, Matrix.sub_apply, Matrix.smul_apply,
    AssociationScheme.allOnes_apply, smul_eq_mul]
  by_cases hij : i = j <;> simp [Matrix.one_apply, hij] <;> field_simp [hp0, hp1]
/-- Appendix A.3.1: centroid cancellation $\sum_i W_i = 0 \iff W S_0 W^\top = 0$. -/
theorem sum_frameCol_eq_zero_iff_mul_simplexStratumProj_zero {m : Type*} [Nonempty V]
    (W : Matrix m V ℝ) :
    (∑ i : V, Matrix.frameCol W i = 0) ↔ W * simplexStratumProj V 0 * Wᵀ = 0 := by
  have hp0 : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hentry : ∀ a b : m, (W * simplexStratumProj V 0 * Wᵀ) a b =
      (Fintype.card V : ℝ)⁻¹ * ((∑ i : V, W a i) * (∑ j : V, W b j)) := fun a b ↦ by
    simp only [simplexStratumProj_zero, Matrix.mul_apply, Matrix.smul_apply, Matrix.transpose_apply,
      AssociationScheme.allOnes_apply, smul_eq_mul, mul_one, ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  refine ⟨fun hsum ↦ Matrix.ext fun a b ↦ ?_, fun h0 ↦ ?_⟩
  · rw [hentry, show ∑ i : V, W a i = 0 by
      simpa [WithLp.ofLp_sum] using congrFun (congrArg WithLp.ofLp hsum) a, zero_mul, mul_zero]; rfl
  · ext a; simp only [WithLp.ofLp_sum, Finset.sum_apply, Matrix.frameCol_apply, WithLp.ofLp_zero,
      Pi.zero_apply]; have ha := congrFun (congrFun h0 a) a
    rw [hentry, Matrix.zero_apply, ← sq] at ha
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp ha).resolve_left (inv_ne_zero hp0))
end SimplexScheme
/-- Counterexample for $D_{(0, i)} = a_i$ in `\label{lemma:characters}`(i) on `Fin 3`. -/
theorem lemma_characters_D0_counterexample :
    let C := schemeCharMatrix (simplexAdj (Fin 3))
      (AssociationScheme.completeSchemeIdempotent (Fin 3))
    IsRealSymmAssociationScheme (0 : Fin 2) (simplexAdj (Fin 3)) ∧
    schemeValency (simplexAdj (Fin 3)) 0 = 1 ∧ schemeValency (simplexAdj (Fin 3)) 1 = 2 ∧
    C = Matrix.of ![![1, 1], ![2, -1]] ∧ (∀ D : Matrix (Fin 2) (Fin 2) ℝ, C * D = 1 →
      D 0 0 = 1 / 3 ∧ D 0 1 = 1 / 3 ∧ D 0 0 ≠ (schemeValency (simplexAdj (Fin 3)) 0 : ℝ) ∧
      D 0 1 ≠ (schemeValency (simplexAdj (Fin 3)) 1 : ℝ)) := by
  have hp : 2 ≤ Fintype.card (Fin 3) := by decide
  have hA := isRealSymmAssociationScheme_simplexAdj hp
  have hE : hA.toComplex.1.IsPrimitiveIdempotentBasis 0
      (AssociationScheme.completeSchemeIdempotent (Fin 3)) := by
    simpa [map_ofReal_simplexAdj] using
      AssociationScheme.isPrimitiveIdempotentBasis_completeSchemeIdempotent (Fin 3)
  obtain ⟨hv0, hv1, _⟩ := simplex_intersectionNumbers hp
  have hv1' : schemeValency (simplexAdj (Fin 3)) 1 = 2 := by simpa using hv1
  refine ⟨hA, hv0, hv1', by rw [(schemeCharMatrix_simplexAdj hp).2.1]; ext i e
                            fin_cases i <;> fin_cases e <;> norm_num [Fintype.card_fin],
    fun D hCD ↦ ?_⟩
  have hD : D = schemeDualMatrix (simplexAdj (Fin 3))
      (AssociationScheme.completeSchemeIdempotent (Fin 3)) := by
    rw [← Matrix.one_mul D, ← schemeDualMatrix_mul_schemeCharMatrix hA hE, Matrix.mul_assoc, hCD,
      Matrix.mul_one]
  rw [hD, schemeDualMatrix_e₀ hA hE 0, schemeDualMatrix_e₀ hA hE 1, hv0, hv1']
  norm_num [Fintype.card_fin]

/-! ### Section 2 Warm-Up (Triangle--Digon) and Tight-Frame Dimensionality -/
section Warmup
private lemma sq_sqrt_three : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
/-- The $3 \times 5$ warm-up weight matrix $W = [W_\triangle \mid W_D]$. -/
def warmupWeightMatrix : Matrix (Fin 3) (Fin 5) ℝ := Matrix.of
  ![![1 / 2, 1 / 2, -1, 0, 0], ![Real.sqrt 3 / 2, -(Real.sqrt 3 / 2), 0, 0, 0], ![0, 0, 0, 1, -1]]
/-- Equilateral-triangle submatrix $W_\triangle \in \mathbb{R}^{3 \times 3}$. -/
def warmupTriangleMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![1 / 2, 1 / 2, -1], ![Real.sqrt 3 / 2, -(Real.sqrt 3 / 2), 0], ![0, 0, 0]]
/-- Antipodal-digon submatrix $W_D \in \mathbb{R}^{3 \times 2}$. -/
def warmupDigonMatrix : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![0, 0], ![0, 0], ![1, -1]]
/-- Cluster injection matrix $E_\triangle \in \mathbb{R}^{5 \times 3}$ for $\Omega_\triangle$. -/
def warmupTriangleInj : Matrix (Fin 5) (Fin 3) ℝ := Matrix.of fun i j ↦ if i.1 = j.1 then 1 else 0
/-- Cluster injection matrix $E_D \in \mathbb{R}^{5 \times 2}$ for $\Omega_D$. -/
def warmupDigonInj : Matrix (Fin 5) (Fin 2) ℝ := Matrix.of fun i j ↦ if i.1 = j.1 + 3 then 1 else 0
/-- Orthogonal projector $P_\triangle = \mathrm{diag}(1, 1, 0)$ onto the triangle $xy$-plane. -/
def warmupTriangleProj : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1, 1, 0]
/-- Orthogonal projector $P_D = \mathrm{diag}(0, 0, 1)$ onto the digon $z$-axis. -/
def warmupDigonProj : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![0, 0, 1]
private lemma frameMatrix_warmup_clusters :
    frameMatrix warmupTriangleMatrix = (3 / 2 : ℝ) • warmupTriangleProj ∧
    frameMatrix warmupDigonMatrix = (2 : ℝ) • warmupDigonProj := by
  rw [frameMatrix_def, frameMatrix_def]
  exact ⟨Matrix.ext fun a b ↦ by rw [Matrix.mul_apply]; fin_cases a <;> fin_cases b <;>
      simp [warmupTriangleMatrix, warmupTriangleProj, Fin.sum_univ_three] <;>
      nlinarith [sq_sqrt_three], Matrix.ext fun a b ↦ by
    rw [Matrix.mul_apply]; fin_cases a <;> fin_cases b <;>
      simp [warmupDigonMatrix, warmupDigonProj, Fin.sum_univ_two]; norm_num⟩
/-- Section 2.1: $W E_\triangle = W_\triangle$, $W E_D = W_D$, and $F = F_\triangle + F_D$. -/
theorem warmup_cluster_injections :
    warmupWeightMatrix * warmupTriangleInj = warmupTriangleMatrix ∧
    warmupWeightMatrix * warmupDigonInj = warmupDigonMatrix ∧ frameMatrix warmupWeightMatrix =
      frameMatrix warmupTriangleMatrix + frameMatrix warmupDigonMatrix := by
  refine ⟨by ext a j; fin_cases a <;> fin_cases j <;> simp [Matrix.mul_apply, warmupWeightMatrix,
      warmupTriangleInj, warmupTriangleMatrix, Fin.sum_univ_five],
    by ext a j; fin_cases a <;> fin_cases j <;> simp [Matrix.mul_apply, warmupWeightMatrix,
      warmupDigonInj, warmupDigonMatrix, Fin.sum_univ_five], Matrix.ext fun a b ↦ ?_⟩
  rw [frameMatrix_warmup_clusters.1, frameMatrix_warmup_clusters.2, frameMatrix_def,
    Matrix.mul_apply]; fin_cases a <;> fin_cases b <;>
    simp [warmupWeightMatrix, warmupTriangleProj, warmupDigonProj, Fin.sum_univ_five] <;>
    nlinarith [sq_sqrt_three]
private lemma rank_smul_warmupProj {c : ℝ} (hc : c ≠ 0) :
    (c • warmupTriangleProj).rank = 2 ∧ (c • warmupDigonProj).rank = 1 :=
  ⟨rank_smul_of_mul_self hc (by ext a b; fin_cases a <;> fin_cases b <;> simp [warmupTriangleProj])
      (by simp [warmupTriangleProj, Matrix.trace, Fin.sum_univ_three]; norm_num),
   rank_smul_of_mul_self hc (by ext a b; fin_cases a <;> fin_cases b <;> simp [warmupDigonProj])
      (by simp [warmupDigonProj, Matrix.trace, Fin.sum_univ_three])⟩
/-- Lemma A.7: digon tables $(C', D')$, $M_D = 2 S_1'$, and rank $1$. -/
theorem digon_scheme_and_gram :
    schemeCharMatrix (simplexAdj (Fin 2)) (AssociationScheme.completeSchemeIdempotent (Fin 2)) =
      Matrix.of ![![1, 1], ![1, -1]] ∧
    schemeDualMatrix (simplexAdj (Fin 2)) (AssociationScheme.completeSchemeIdempotent (Fin 2)) =
      (1 / 2 : ℝ) • Matrix.of ![![1, 1], ![1, -1]] ∧
    gramMatrix warmupDigonMatrix = (2 : ℝ) • simplexStratumProj (Fin 2) 1 ∧
    (gramMatrix warmupDigonMatrix).rank = 1 := by
  obtain ⟨_, hC, hD⟩ := schemeCharMatrix_simplexAdj (by decide : 2 ≤ Fintype.card (Fin 2))
  refine ⟨by rw [hC]; ext i e; fin_cases i <;> fin_cases e <;> norm_num [Fintype.card_fin],
    by rw [hD]; ext e i; fin_cases e <;> fin_cases i <;>
        norm_num [Matrix.smul_apply, Fintype.card_fin],
    by rw [gramMatrix_def]; ext i j; rw [Matrix.mul_apply]; fin_cases i <;> fin_cases j <;>
        simp [warmupDigonMatrix, simplexStratumProj_one, Fin.sum_univ_three,
          AssociationScheme.allOnes_apply] <;> norm_num,
    by rw [rank_gramMatrix_eq_rank, ← rank_frameMatrix_eq_rank, frameMatrix_warmup_clusters.2,
        (rank_smul_warmupProj (by norm_num)).2]⟩
/-- Section 2.1: $M_\triangle = \frac{3}{2} S_1$ and $\mathrm{rank}(M_\triangle) = 2$. -/
theorem triangle_gram_and_rank :
    gramMatrix warmupTriangleMatrix = (3 / 2 : ℝ) • simplexStratumProj (Fin 3) 1 ∧
    (gramMatrix warmupTriangleMatrix).rank = 2 :=
  ⟨by rw [gramMatrix_def]; ext i j; rw [Matrix.mul_apply]; fin_cases i <;> fin_cases j <;>
        simp [warmupTriangleMatrix, simplexStratumProj_one, Fin.sum_univ_three,
          AssociationScheme.allOnes_apply] <;> nlinarith [sq_sqrt_three],
   by rw [rank_gramMatrix_eq_rank, ← rank_frameMatrix_eq_rank, frameMatrix_warmup_clusters.1,
        (rank_smul_warmupProj (by norm_num)).1]⟩
private lemma mul_simplexStratumProj_one_mul_transpose {m V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {W : Matrix m V ℝ} (h : ∑ i : V, Matrix.frameCol W i = 0) :
    W * simplexStratumProj V 1 * Wᵀ = frameMatrix W := by
  rw [simplexStratumProj_one, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, ← frameMatrix_def,
    ← simplexStratumProj_zero, (sum_frameCol_eq_zero_iff_mul_simplexStratumProj_zero W).mp h,
    sub_zero]
/-- Corollary B.5: $F = 2 P_D + \frac{3}{2} P_\triangle$. -/
theorem frameMatrix_warmupWeightMatrix :
    frameMatrix warmupWeightMatrix =
      (2 : ℝ) • warmupDigonProj + (3 / 2 : ℝ) • warmupTriangleProj ∧
    warmupTriangleProj = (3 / 2 : ℝ)⁻¹ •
      (warmupTriangleMatrix * simplexStratumProj (Fin 3) 1 * warmupTriangleMatrixᵀ) ∧
    warmupDigonProj =
      (2 : ℝ)⁻¹ • (warmupDigonMatrix * simplexStratumProj (Fin 2) 1 * warmupDigonMatrixᵀ) := by
  have h1Δ := mul_simplexStratumProj_one_mul_transpose (W := warmupTriangleMatrix)
    (by ext a; fin_cases a <;> simp [Fin.sum_univ_three, warmupTriangleMatrix]; ring)
  have h1D := mul_simplexStratumProj_one_mul_transpose (W := warmupDigonMatrix)
    (by ext a; fin_cases a <;> simp [Fin.sum_univ_two, warmupDigonMatrix])
  exact ⟨by rw [warmup_cluster_injections.2.2, frameMatrix_warmup_clusters.1,
      frameMatrix_warmup_clusters.2, add_comm],
    by rw [h1Δ, frameMatrix_warmup_clusters.1, smul_smul]; norm_num,
    by rw [h1D, frameMatrix_warmup_clusters.2, smul_smul]; norm_num⟩
/-- Section 2.1: unit-norm columns and $\lambda_\triangle^{-1} = 2/3$, $\lambda_D^{-1} = 1/2$. -/
theorem warmup_spectral_recovery :
    (∀ i : Fin 5, ‖Matrix.frameCol warmupWeightMatrix i‖ = 1) ∧
    (3 / 2 : ℝ)⁻¹ = (warmupTriangleProj.rank : ℝ) / 3 ∧
    (warmupTriangleProj.rank : ℝ) / 3 = 2 / 3 ∧
    (2 : ℝ)⁻¹ = (warmupDigonProj.rank : ℝ) / 2 ∧ (warmupDigonProj.rank : ℝ) / 2 = 1 / 2 := by
  obtain ⟨hrΔ, hrD⟩ := rank_smul_warmupProj one_ne_zero; rw [one_smul] at hrΔ hrD
  refine ⟨fun i ↦ ?_, by norm_num [hrΔ], by norm_num [hrΔ], by norm_num [hrD], by norm_num [hrD]⟩
  have hsq : ‖Matrix.frameCol warmupWeightMatrix i‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]; fin_cases i <;>
      simp [Fin.sum_univ_three, warmupWeightMatrix] <;> nlinarith [sq_sqrt_three]
  nlinarith [norm_nonneg (Matrix.frameCol warmupWeightMatrix i)]
/-- Section 2.1: $D_i = 2/3$ on $\Omega_\triangle$ and $D_i = 1/2$ on $\Omega_D$. -/
theorem featureDim_warmupWeightMatrix :
    (∀ i ∈ ({0, 1, 2} : Finset (Fin 5)), featureDim warmupWeightMatrix i = 2 / 3) ∧
    (∀ i ∈ ({3, 4} : Finset (Fin 5)), featureDim warmupWeightMatrix i = 1 / 2) := by
  let w := Matrix.frameCol warmupWeightMatrix
  have h (i : Fin 5) : featureDim warmupWeightMatrix i = if i.val < 3 then 2 / 3 else 1 / 2 := by
    rw [featureDim_eq_gram_sq_div, gramMatrix_diag_eq_norm_sq,
      gramMatrix_sq_diag_eq_inner_frameMatrix, warmup_spectral_recovery.1 i]
    suffices ⟪w i, (frameMatrix warmupWeightMatrix).toEuclideanLin (w i)⟫_ℝ =
        if i.val < 3 then 3 / 2 else 2 by rw [this]; fin_cases i <;> simp
    rw [frameMatrix_warmupWeightMatrix.1]; fin_cases i <;>
      simp [w, PiLp.inner_apply, Fin.sum_univ_three, Matrix.toLpLin_apply, Matrix.mulVec,
        dotProduct, warmupWeightMatrix, warmupTriangleProj, warmupDigonProj] <;>
      nlinarith [sq_sqrt_three]
  exact ⟨fun i hi ↦ by rw [h i]; fin_cases i <;> simp at hi ⊢,
    fun i hi ↦ by rw [h i]; fin_cases i <;> simp at hi ⊢⟩
end Warmup
section TightFrame
variable {m n : Type*} [Fintype m] [Fintype n] {W : Matrix m n ℝ}
/-- Appendix A.4: $(M^2)_{ii} = p / d$ for unit tight frames. -/
theorem gramMatrix_sq_diag_of_tightFrame [DecidableEq m] [DecidableEq n]
    (hunit : ∀ j : n, ‖Matrix.frameCol W j‖ = 1)
    (htight : frameMatrix W = ((Fintype.card n : ℝ) / (Fintype.card m : ℝ)) • 1) (i : n) :
    (gramMatrix W ^ 2) i i = (Fintype.card n : ℝ) / (Fintype.card m : ℝ) := by
  rw [gramMatrix_sq_diag_eq_inner_frameMatrix, htight, map_smul, LinearMap.smul_apply,
    show (1 : Matrix m m ℝ).toEuclideanLin (Matrix.frameCol W i) = Matrix.frameCol W i by
      simp [Matrix.toEuclideanLin], inner_smul_right, real_inner_self_eq_norm_sq, hunit i]
  ring
/-- Appendix A.4: $D_i = d / p$ for unit-norm tight frames. -/
theorem featureDim_of_tightFrame [DecidableEq m] [Nonempty m]
    (hunit : ∀ j : n, ‖Matrix.frameCol W j‖ = 1)
    (htight : frameMatrix W = ((Fintype.card n : ℝ) / (Fintype.card m : ℝ)) • 1) (i : n) :
    featureDim W i = (Fintype.card m : ℝ) / (Fintype.card n : ℝ) := by
  classical
  have hm : (Fintype.card m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hn : (Fintype.card n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (@Fintype.card_ne_zero n _ ⟨i⟩)
  rw [featureDim_eq_gram_sq_div, gramMatrix_diag_eq_norm_sq, hunit i,
    gramMatrix_sq_diag_of_tightFrame hunit htight i]; field_simp [hm, hn]
/-- Appendix A.4: `IsTightFrame` bridge for $D_i = d / p$. -/
theorem featureDim_of_isTightFrame [Nonempty m] {A : ℝ}
    (hunit : ∀ j : n, ‖Matrix.frameCol W j‖ = 1)
    (htf : InnerProductSpace.IsTightFrame ℝ (Matrix.frameCol W) A) (i : n) :
    A = (Fintype.card n : ℝ) / (Fintype.card m : ℝ) ∧
    featureDim W i = (Fintype.card m : ℝ) / (Fintype.card n : ℝ) := by
  classical
  have hm : (Fintype.card m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hmat := (Matrix.isTightFrame_frameCol_iff_isTightFrameMatrix.mp htf).2
  rw [Matrix.conjTranspose_eq_transpose_of_trivial, ← frameMatrix_def] at hmat
  have htr := congrArg Matrix.trace hmat
  rw [trace_frameMatrix, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul,
    show (∑ j : n, ‖Matrix.frameCol W j‖ ^ 2) = Fintype.card n by simp [hunit]] at htr
  have hA : A = (Fintype.card n : ℝ) / (Fintype.card m : ℝ) := eq_div_of_mul_eq hm
    (by change (Fintype.card n : ℝ) = A * (Fintype.card m : ℝ) at htr; linarith)
  subst hA; exact ⟨rfl, featureDim_of_tightFrame hunit hmat i⟩
end TightFrame
end Papers.arxiv_2602_02224
