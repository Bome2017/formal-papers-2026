module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marwa Ennaceur, "Study of Rota-Baxter
   Operators in Matrix $C^*$-Algebras Motivated by Toeplitz Structures, and Applications to
   Sliding Mode Control", arXiv:2605.08126, https://arxiv.org/abs/2605.08126. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.KasparovAssembly.IndexPairing.ShiftWitness
public import PaperLib.Analysis.Matrix.OperatorNormFrobenius
public import Mathlib.Analysis.CStarAlgebra.ContinuousMap
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Papers.arxiv_2605_08126.Defs
public import TauCeti.Algebra.Lie.GeneralLinear.Borel
public import TauCeti.Analysis.Matrix.Frobenius

import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic.NoncommRing
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.LinearAlgebra.Matrix.Triangular

/-!
# Classification and Structural Properties of Rota–Baxter Operators on Matrix $C^*$-Algebras

Formalizes Sections 1–3 of Marwa Ennaceur, *"Study of Rota-Baxter Operators in Matrix
$C^*$-Algebras Motivated by Toeplitz Structures, and Applications to Sliding Mode Control"*
(`arXiv:2605.08126`), under standard Lean axioms:
- Toeplitz truncation non-invariance (`lp.unilateralShift`, `toeplitzTruncSubspace`,
  `not_mapsTo_unilateralShift_toeplitzTruncSubspace`);
- Preliminaries & compatible derivations (`commutator_lie_eq_sub`,
  `matrix_cstar_norm_conjTranspose_mul_self`, `isRotaBaxterOperator_zero_peirceCornerMap_iff`,
  `not_isRotaBaxterOperator_zero_id_matrix`, `isRotaBaxterOperator_zero_of_idempotent_mul_ker_iff`,
  `isRotaBaxterOperator_zero_of_idempotent_leftIdeal_unital_iff`,
  `AreCompatibleDerivationRB.preserves_rb_identity`,
  `AreCompatibleDerivationRB.derivation_rbBracket`);
- Boundedness dichotomy (`exists_bound_iff_continuous_cstar`,
  `exists_unbounded_zero_rotaBaxter_cstar`, `bounded_and_continuous_matrix_linearMap`);
- Induced Lie algebra & cyclic Jacobi groups (`rbBracket_jacobi`, `RotaBaxterLie.instLieRing`,
  `RotaBaxterLie.instLieAlgebra`, `rbToAssocLieHom`, `jacobi_groups_upperTri_fin_two_witness`);
- Scalar scaling, square degeneracy, and triangular projections
  (`isRotaBaxterOperator_scalarRBOp`, `slidingProj_eq_zero_of_isAdmissibleDeformation_square`,
  `isRotaBaxterOperator_upperTriMatrixProj`, `frobenius_inner_upperTri_strictLower_eq_zero`,
  `one_lt_l2_opNorm_upperTriMatrixProj_fin_two`, `l2_opNorm_upperTriMatrixProj_bounds`).
See `README.md#formalization-notes`.
-/

public section
noncomputable section
namespace Papers.arxiv_2605_08126
open scoped InnerProductSpace Matrix

/-! ### 1. Unilateral Shift on $\ell^2(\mathbb{N})$ and Non-Invariance of Finite Truncations -/

/-- Action of `lp.unilateralShift` on standard basis vectors: $U(c e_k) = c e_{k+1}$. -/
theorem unilateralShift_single (k : ℕ) (c : ℂ) :
    lp.unilateralShift (lp.single (E := fun _ : ℕ ↦ ℂ) 2 k c) =
      lp.single (E := fun _ : ℕ ↦ ℂ) 2 (k + 1) c := by
  ext m; rcases m with _ | m
  · simp [lp.single_apply]
  · by_cases hm : m = k <;> simp [lp.single_apply, hm]

/-- Finite-dimensional coordinate truncation subspace $\mathrm{span}\{e_0, \ldots, e_{n-1}\}$. -/
def toeplitzTruncSubspace (n : ℕ) : Submodule ℂ (lp (fun _ : ℕ ↦ ℂ) 2) :=
  Submodule.span ℂ (Set.range fun i : Fin n ↦ lp.single (E := fun _ : ℕ ↦ ℂ) 2 i.1 (1 : ℂ))
/-- Unfolding identity for `toeplitzTruncSubspace`. -/
theorem toeplitzTruncSubspace_def (n : ℕ) : toeplitzTruncSubspace n =
    Submodule.span ℂ (Set.range fun i : Fin n ↦ lp.single (E := fun _ : ℕ ↦ ℂ) 2 i.1 (1 : ℂ)) := by
  rfl
/-- Every vector in $\mathrm{span}\{e_0, \ldots, e_{n-1}\}$ vanishes at all indices $k \ge n$. -/
theorem apply_eq_zero_of_mem_toeplitzTruncSubspace {n k : ℕ} {x : lp (fun _ : ℕ ↦ ℂ) 2}
    (hx : x ∈ toeplitzTruncSubspace n) (hk : n ≤ k) : x k = 0 := by
  rw [toeplitzTruncSubspace_def] at hx
  refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ hu hv ↦ by simp [hu, hv])
    (fun _ _ _ hu ↦ by simp [hu]) hx
  rintro _ ⟨i, rfl⟩; exact lp.single_apply_ne (E := fun _ : ℕ ↦ ℂ) 2 i.1 (1 : ℂ) (by omega)
/-- For $n \ge 1$, $e_{n-1}$ lies in `toeplitzTruncSubspace n` while $U(e_{n-1}) = e_n$ does not. -/
theorem single_pred_mem_and_shift_notMem_toeplitzTruncSubspace {n : ℕ} (hn : 1 ≤ n) :
    lp.single (E := fun _ : ℕ ↦ ℂ) 2 (n - 1) (1 : ℂ) ∈ toeplitzTruncSubspace n ∧
      lp.unilateralShift (lp.single (E := fun _ : ℕ ↦ ℂ) 2 (n - 1) (1 : ℂ)) ∉
        toeplitzTruncSubspace n := by
  refine ⟨by rw [toeplitzTruncSubspace_def]; exact Submodule.subset_span ⟨⟨n - 1, by omega⟩, rfl⟩,
    fun hmem ↦ ?_⟩
  have h1 := apply_eq_zero_of_mem_toeplitzTruncSubspace hmem le_rfl
  rw [unilateralShift_single, show n - 1 + 1 = n by omega, lp.single_apply_self] at h1
  exact one_ne_zero h1
/-- For every $n \ge 1$, $\mathrm{span}\{e_0, \ldots, e_{n-1}\}$ is not invariant under $U$. -/
theorem not_mapsTo_unilateralShift_toeplitzTruncSubspace {n : ℕ} (hn : 1 ≤ n) :
    ¬ ∀ x ∈ toeplitzTruncSubspace n, lp.unilateralShift x ∈ toeplitzTruncSubspace n := fun hinv ↦
  let ⟨hmem, hnotMem⟩ := single_pred_mem_and_shift_notMem_toeplitzTruncSubspace hn
  hnotMem (hinv _ hmem)

/-! ### 2. Associative Commutator, Matrix $C^*$-Identity, Peirce Corners, and Compatibility -/

private lemma eq_zero_of_eq_add_self {G : Type*} [AddCommGroup G] {a : G} (h : a = a + a) :
    a = 0 := by simpa [add_sub_cancel_right] using (congr_arg (· - a) h).symm
/-- Canonical commutator Lie bracket $[x, y] = x y - y x$ on any associative ring. -/
theorem commutator_lie_eq_sub {A : Type*} [Ring A] (x y : A) : ⁅x, y⁆ = x * y - y * x :=
  Ring.lie_def x y

section MatrixCStarIdentity
open scoped Matrix.Norms.L2Operator
/-- Spectral $C^*$-identity $\|X^{\mathsf{H}} X\| = \|X\|^2$ on $M_n(\mathbb{C})$. -/
theorem matrix_cstar_norm_conjTranspose_mul_self {n : Type*} [Fintype n] [DecidableEq n]
    (X : Matrix n n ℂ) : ‖Xᴴ * X‖ = ‖X‖ ^ 2 := by
  rw [Matrix.l2_opNorm_conjTranspose_mul_self, sq]
end MatrixCStarIdentity

/-- Weight-zero Rota–Baxter identity $P(x) P(y) = P(x P(y)) + P(P(x) y)$. -/
theorem isRotaBaxterOperator_zero_expanded_iff {R A : Type*} [CommSemiring R]
    [NonUnitalSemiring A] [Module R A] (P : A →ₗ[R] A) :
    IsRotaBaxterOperator (0 : R) P ↔ ∀ x y : A, P x * P y = P (x * P y) + P (P x * y) := by
  rw [isRotaBaxterOperator_expanded_iff]; simp
/-- Over a domain $R$ and nontrivial torsion-free unital $R$-algebra $A$, $c \cdot \mathrm{id}_A$
is weight-$0$ Rota–Baxter only when $c = 0$. -/
theorem eq_zero_of_isRotaBaxterOperator_zero_smul_id {R A : Type*} [CommRing R] [IsDomain R]
    [Ring A] [Nontrivial A] [Algebra R A] [NoZeroSMulDivisors R A] {c : R}
    (hP : IsRotaBaxterOperator (0 : R) (c • LinearMap.id : A →ₗ[R] A)) : c = 0 := by
  have h11 := (isRotaBaxterOperator_zero_expanded_iff _).mp hP 1 1
  simp only [LinearMap.smul_apply, LinearMap.id_apply, mul_one, Algebra.mul_smul_comm,
    smul_smul] at h11
  exact mul_self_eq_zero.mp ((smul_eq_zero.mp (eq_zero_of_eq_add_self h11)).resolve_right
    one_ne_zero)
/-- Idempotence of `peirceCornerMap e` for any idempotent $e \in M_n(R)$ ($e^2 = e$). -/
theorem peirceCornerMap_idem {n R : Type*} [Fintype n] [CommSemiring R] {e : Matrix n n R}
    (he : e * e = e) (X : Matrix n n R) :
    peirceCornerMap e (peirceCornerMap e X) = peirceCornerMap e X := by
  simp only [peirceCornerMap_apply, ← Matrix.mul_assoc]; rw [Matrix.mul_assoc (e * e * X) e e, he]
/-- For $e^2 = e$ in $M_n(R)$, `peirceCornerMap e` is weight-$0$ Rota–Baxter iff
$e X e Y e = 0$ for all $X, Y$. -/
theorem isRotaBaxterOperator_zero_peirceCornerMap_iff {n R : Type*} [Fintype n] [CommRing R]
    {e : Matrix n n R} (he : e * e = e) :
    IsRotaBaxterOperator (0 : R) (peirceCornerMap e) ↔
      ∀ X Y : Matrix n n R, e * X * e * Y * e = 0 := by
  rw [isRotaBaxterOperator_zero_expanded_iff]
  refine forall_congr' fun X ↦ forall_congr' fun Y ↦ ?_
  have hl : peirceCornerMap e X * peirceCornerMap e Y = e * X * e * Y * e := by
    simp only [peirceCornerMap_apply, ← Matrix.mul_assoc]; rw [Matrix.mul_assoc (e * X) e e, he]
  have hr1 : peirceCornerMap e (X * peirceCornerMap e Y) = e * X * e * Y * e := by
    simp only [peirceCornerMap_apply, ← Matrix.mul_assoc]
    rw [Matrix.mul_assoc (e * X * e * Y) e e, he]
  have hr2 : peirceCornerMap e (peirceCornerMap e X * Y) = e * X * e * Y * e := by
    simp only [peirceCornerMap_apply, ← Matrix.mul_assoc, he]
  rw [hl, hr1, hr2]; exact ⟨eq_zero_of_eq_add_self, fun h ↦ by rw [h, add_zero]⟩
/-- Matrix units $e_{ii} \in M_n(\mathbb{C})$ satisfy $e_{ii}^2 = e_{ii}$, yet $X \mapsto
e_{ii} X e_{ii}$ is not weight-$0$ Rota–Baxter. -/
theorem not_isRotaBaxterOperator_zero_peirceCornerMap_single {n : Type*} [Fintype n]
    [DecidableEq n] (i : n) :
    Matrix.single i i (1 : ℂ) * Matrix.single i i (1 : ℂ) = Matrix.single i i (1 : ℂ) ∧
      ¬ IsRotaBaxterOperator (0 : ℂ) (peirceCornerMap (Matrix.single i i (1 : ℂ))) := by
  have he : Matrix.single i i (1 : ℂ) * Matrix.single i i (1 : ℂ) = Matrix.single i i (1 : ℂ) := by
    simp
  refine ⟨he, fun hRB ↦ ?_⟩
  have hzero := (isRotaBaxterOperator_zero_peirceCornerMap_iff he).mp hRB 1 1
  simp only [Matrix.mul_one, he] at hzero; simpa using congr_fun (congr_fun hzero i) i
/-- Counterexample on $M_n(\mathbb{C})$ ($n$ nonempty): $P = \mathrm{id}$ is idempotent with ideal
range $\top$ and $\mathrm{im}(P) \cdot \mathrm{im}(\mathrm{id} - P) \subseteq \ker(P)$, yet not
weight-$0$ Rota–Baxter. -/
theorem not_isRotaBaxterOperator_zero_id_matrix {n : Type*} [Fintype n] [Nonempty n] :
    let P : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ := LinearMap.id
    P.comp P = P ∧ LinearMap.range P = ⊤ ∧
      (∀ A B : Matrix n n ℂ, ∀ u ∈ LinearMap.range P,
        A * u ∈ LinearMap.range P ∧ u * B ∈ LinearMap.range P) ∧
      (∀ u ∈ LinearMap.range P, ∀ v ∈ LinearMap.range (LinearMap.id - P),
        u * v ∈ LinearMap.ker P) ∧ ¬ IsRotaBaxterOperator (0 : ℂ) P := by
  classical
  refine ⟨LinearMap.id_comp _, LinearMap.range_id,
    fun _ _ _ _ ↦ by rw [LinearMap.range_id]; exact ⟨Submodule.mem_top, Submodule.mem_top⟩,
    fun u _ v hv ↦ ?_, fun hRB ↦ ?_⟩
  · rw [sub_self, LinearMap.range_zero, Submodule.mem_bot] at hv
    rw [hv, mul_zero]; exact Submodule.zero_mem _
  · obtain ⟨i₀⟩ := ‹Nonempty n›
    have h11 := (isRotaBaxterOperator_zero_expanded_iff _).mp hRB 1 1
    simp only [LinearMap.id_apply, mul_one] at h11
    simpa using congr_fun (congr_fun (eq_zero_of_eq_add_self h11) i₀) i₀
/-- Sharp weight-zero criterion for an idempotent $P$ with subalgebra range and mixed products in
$\ker(P)$: $P$ is weight-$0$ Rota–Baxter iff $\mathrm{im}(P)$ has zero multiplication. -/
theorem isRotaBaxterOperator_zero_of_idempotent_mul_ker_iff {R A : Type*} [CommRing R]
    [NonUnitalRing A] [Module R A] {P : A →ₗ[R] A} (hP : ∀ x : A, P (P x) = P x)
    (hrange : ∀ u ∈ LinearMap.range P, ∀ v ∈ LinearMap.range P, u * v ∈ LinearMap.range P)
    (hlr : ∀ u ∈ LinearMap.range P, ∀ v ∈ LinearMap.range (LinearMap.id - P),
      u * v ∈ LinearMap.ker P)
    (hrl : ∀ v ∈ LinearMap.range (LinearMap.id - P), ∀ u ∈ LinearMap.range P,
      v * u ∈ LinearMap.ker P) :
    IsRotaBaxterOperator (0 : R) P ↔
      ∀ u ∈ LinearMap.range P, ∀ v ∈ LinearMap.range P, u * v = 0 := by
  rw [isRotaBaxterOperator_zero_expanded_iff]; constructor
  · rintro hRB u ⟨x, rfl⟩ v ⟨y, rfl⟩
    obtain ⟨z, hz⟩ := hrange (P x) ⟨x, rfl⟩ (P y) ⟨y, rfl⟩
    have h := hRB (P x) (P y); rw [hP x, hP y, ← hz, hP z, hz] at h; exact eq_zero_of_eq_add_self h
  · intro hnull x y
    have hPxPy : P x * P y = 0 := hnull (P x) ⟨x, rfl⟩ (P y) ⟨y, rfl⟩
    have hker1 : P (x * P y) = 0 := by
      rw [show x * P y = (x - P x) * P y by rw [sub_mul, hPxPy, sub_zero]]
      exact hrl (x - P x) ⟨x, by simp⟩ (P y) ⟨y, rfl⟩
    have hker2 : P (P x * y) = 0 := by
      rw [show P x * y = P x * (y - P y) by rw [mul_sub, hPxPy, sub_zero]]
      exact hlr (P x) ⟨x, rfl⟩ (y - P y) ⟨y, by simp⟩
    rw [hPxPy, hker1, hker2, add_zero]
/-- On any unital $\mathbb{C}$-algebra $A$, an idempotent $P$ whose range is closed under left
multiplication is weight-$0$ Rota–Baxter iff $P = 0$. -/
theorem isRotaBaxterOperator_zero_of_idempotent_leftIdeal_unital_iff {A : Type*} [Ring A]
    [Algebra ℂ A] {P : A →ₗ[ℂ] A} (hP : ∀ x : A, P (P x) = P x)
    (hleft : ∀ a : A, ∀ u ∈ LinearMap.range P, a * u ∈ LinearMap.range P) :
    IsRotaBaxterOperator (0 : ℂ) P ↔ P = 0 := by
  refine ⟨fun hRB ↦ ?_, fun h ↦ h ▸ isRotaBaxterOperator_zero (0 : ℂ)⟩
  obtain ⟨w, hw⟩ := hleft (P 1) (P 1) ⟨1, rfl⟩
  have hP1_sq : P 1 * P 1 = 0 := by
    have h := (isRotaBaxterOperator_zero_expanded_iff _).mp hRB (P 1) (P 1)
    rw [hP 1, ← hw, hP w, hw] at h; exact eq_zero_of_eq_add_self h
  have h2P1 : (2 : ℂ) • P 1 = 0 := by
    have h := (isRotaBaxterOperator_zero_expanded_iff _).mp hRB 1 1
    rw [hP1_sq, one_mul, mul_one, hP 1, ← two_smul ℂ (P 1)] at h; exact h.symm
  have hP1 : P 1 = 0 := (smul_eq_zero.mp h2P1).resolve_left two_ne_zero
  ext y; have hy := (isRotaBaxterOperator_zero_expanded_iff _).mp hRB 1 y
  simp only [hP1, zero_mul, one_mul, hP y, map_zero, add_zero] at hy; exact hy.symm

/-- Associative Rota–Baxter double product $x *_P y := x P(y) + P(x) y + \lambda x y$. -/
def rbDoubleMul {R A : Type*} [CommSemiring R] [NonUnitalSemiring A] [Module R A]
    (lam : R) (P : A →ₗ[R] A) (x y : A) : A := x * P y + P x * y + lam • (x * y)
/-- Unfolding identity for `rbDoubleMul`. -/
theorem rbDoubleMul_def {R A : Type*} [CommSemiring R] [NonUnitalSemiring A] [Module R A]
    (lam : R) (P : A →ₗ[R] A) (x y : A) :
    rbDoubleMul lam P x y = x * P y + P x * y + lam • (x * y) := by rfl
/-- The deformed bracket $[x, y]_P$ equals $x *_P y - y *_P x$. -/
theorem rbBracket_eq_rbDoubleMul_sub {R A : Type*} [CommRing R] [Ring A] [Module R A]
    (lam : R) (P : A →ₗ[R] A) (x y : A) :
    rbBracket lam P x y = rbDoubleMul lam P x y - rbDoubleMul lam P y x := by
  simp only [rbBracket_def, rbDoubleMul_def, Ring.lie_def, smul_sub]; abel

namespace AreCompatibleDerivationRB
section Semiring
variable {R A : Type*} [CommSemiring R] [NonUnitalSemiring A] [Module R A] {D P : A →ₗ[R] A}
/-- Pointwise commutation $D(P(x)) = P(D(x))$ for a compatible derivation–Rota–Baxter pair. -/
theorem apply_op (hDP : AreCompatibleDerivationRB D P) (x : A) : D (P x) = P (D x) :=
  LinearMap.congr_fun (areCompatibleDerivationRB_iff.mp hDP).2 x
/-- Pointwise Leibniz rule $D(x y) = D(x) y + x D(y)$ for a compatible derivation. -/
theorem map_mul_eq (hDP : AreCompatibleDerivationRB D P) (x y : A) :
    D (x * y) = D x * y + x * D y :=
  (isWeightedDerivation_zero_iff D).mp (areCompatibleDerivationRB_iff.mp hDP).1 x y
/-- A derivation compatible with $P$ maps $\mathrm{im}(P)$ into itself. -/
theorem mapsTo_range (hDP : AreCompatibleDerivationRB D P) {y : A} (hy : y ∈ LinearMap.range P) :
    D y ∈ LinearMap.range P := by rcases hy with ⟨x, rfl⟩; exact ⟨D x, (hDP.apply_op x).symm⟩
/-- A derivation compatible with $P$ maps $\ker(P)$ into itself. -/
theorem mapsTo_ker (hDP : AreCompatibleDerivationRB D P) {x : A} (hx : x ∈ LinearMap.ker P) :
    D x ∈ LinearMap.ker P := by
  change P (D x) = 0; rw [← hDP.apply_op x, LinearMap.mem_ker.mp hx, map_zero]
/-- Action of a compatible derivation $D$ on $P(x) P(y)$. -/
theorem map_lhs_rb (hDP : AreCompatibleDerivationRB D P) (x y : A) :
    D (P x * P y) = P (D x) * P y + P x * P (D y) := by
  rw [hDP.map_mul_eq, hDP.apply_op x, hDP.apply_op y]
/-- Action of a compatible derivation $D$ on $P(x P(y)) + P(P(x) y) + \lambda P(x y)$. -/
theorem map_rhs_rb (hDP : AreCompatibleDerivationRB D P) (lam : R) (x y : A) :
    D (P (x * P y) + P (P x * y) + lam • P (x * y)) =
      (P (D x * P y) + P (P (D x) * y) + lam • P (D x * y)) +
        (P (x * P (D y)) + P (P x * D y) + lam • P (x * D y)) := by
  simp only [map_add, map_smul, hDP.apply_op, hDP.map_mul_eq, smul_add]; ac_rfl
/-- Preservation of the differentiated Rota–Baxter identity by a compatible derivation. -/
theorem preserves_rb_identity {lam : R} (hP : IsRotaBaxterOperator lam P)
    (hDP : AreCompatibleDerivationRB D P) (x y : A) :
    P (D x) * P y + P x * P (D y) =
      (P (D x * P y) + P (P (D x) * y) + lam • P (D x * y)) +
        (P (x * P (D y)) + P (P x * D y) + lam • P (x * D y)) := by
  rw [← hDP.map_lhs_rb, (isRotaBaxterOperator_expanded_iff lam P).mp hP x y, hDP.map_rhs_rb]
/-- A compatible derivation is a derivation of the Rota–Baxter double product $x *_P y$. -/
theorem derivation_rbDoubleMul (hDP : AreCompatibleDerivationRB D P) (lam : R) (x y : A) :
    D (rbDoubleMul lam P x y) = rbDoubleMul lam P (D x) y + rbDoubleMul lam P x (D y) := by
  simp only [rbDoubleMul_def, map_add, map_smul, hDP.map_mul_eq, hDP.apply_op, smul_add]; ac_rfl
end Semiring
/-- A compatible derivation is a Lie derivation of the induced bracket $[x, y]_P$. -/
theorem derivation_rbBracket {R A : Type*} [CommRing R] [Ring A] [Module R A]
    {D P : A →ₗ[R] A} (hDP : AreCompatibleDerivationRB D P) (lam : R) (x y : A) :
    D (rbBracket lam P x y) = rbBracket lam P (D x) y + rbBracket lam P x (D y) := by
  simp only [rbBracket_eq_rbDoubleMul_sub, map_sub, hDP.derivation_rbDoubleMul]; abel
end AreCompatibleDerivationRB

/-! ### 3. Boundedness and Continuity in Infinite-Dimensional vs. Matrix $C^*$-Algebras -/

/-- Equivalence of norm boundedness and continuity for $\mathbb{C}$-linear maps on a
$C^*$-algebra. -/
theorem exists_bound_iff_continuous_cstar {A : Type*} [CStarAlgebra A] (P : A →ₗ[ℂ] A) :
    (∃ C : ℝ, ∀ x : A, ‖P x‖ ≤ C * ‖x‖) ↔ Continuous P :=
  ⟨fun ⟨C, hC⟩ ↦ (P.mkContinuous C hC).continuous,
    fun hcont ↦ let L : A →L[ℂ] A := { toLinearMap := P, cont := hcont }; ⟨‖L‖, L.le_opNorm⟩⟩

section InfiniteDimCounterexample
open scoped Matrix.Norms.L2Operator
private def mkDiscreteBCF {E : Type*} [SeminormedAddCommGroup E] (f : ℕ → E) (C : ℝ)
    (hC : ∀ n, ‖f n‖ ≤ C) : BoundedContinuousFunction ℕ E :=
  BoundedContinuousFunction.mkOfBound ⟨f, continuous_of_discreteTopology⟩ (2 * C) fun n m ↦ by
    dsimp only [ContinuousMap.coe_mk]; linarith [dist_le_norm_add_norm (f n) (f m), hC n, hC m]
private def deltaBCF (k : ℕ) : BoundedContinuousFunction ℕ ℂ :=
  mkDiscreteBCF (fun n ↦ if n = k then 1 else 0) 1 fun _ ↦ by split_ifs <;> norm_num
private lemma linearIndependent_deltaBCF : LinearIndependent ℂ deltaBCF := by
  rw [linearIndependent_iff']; intro s c hc k hk
  simpa [deltaBCF, mkDiscreteBCF, hk] using congr_arg (fun f ↦ f k) hc
private def entry21BCF :
    BoundedContinuousFunction ℕ (Matrix (Fin 2) (Fin 2) ℂ) →ₗ[ℂ] BoundedContinuousFunction ℕ ℂ :=
  { toFun := fun X ↦ mkDiscreteBCF (fun n ↦ X n 1 0) ‖X‖ fun n ↦
      (Matrix.norm_apply_le_l2_opNorm (X n) 1 0).trans (X.norm_coe_le_norm n)
    map_add' := fun _ _ ↦ by ext; rfl
    map_smul' := fun _ _ ↦ by ext; rfl }
private lemma l2_opNorm_single_10_le_one :
    ‖Matrix.single (1 : Fin 2) (0 : Fin 2) (1 : ℂ)‖ ≤ 1 := by
  rw [Matrix.l2_opNorm_def]; refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
  rw [one_mul, LinearEquiv.trans_apply, LinearMap.coe_toContinuousLinearMap']
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp [Matrix.toEuclideanLin, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
/-- The infinite-dimensional unital $C^*$-algebra $\ell^\infty(\mathbb{N}, M_2(\mathbb{C}))$
admits a weight-$0$ Rota–Baxter operator that is neither bounded nor continuous. -/
theorem exists_unbounded_zero_rotaBaxter_cstar :
    ¬ FiniteDimensional ℂ (BoundedContinuousFunction ℕ (Matrix (Fin 2) (Fin 2) ℂ)) ∧
      ∃ P : BoundedContinuousFunction ℕ (Matrix (Fin 2) (Fin 2) ℂ) →ₗ[ℂ]
          BoundedContinuousFunction ℕ (Matrix (Fin 2) (Fin 2) ℂ),
        IsRotaBaxterOperator (0 : ℂ) P ∧
          (¬ ∃ C : ℝ, ∀ X, ‖P X‖ ≤ C * ‖X‖) ∧ ¬ Continuous P := by
  let S := Submodule.span ℂ (Set.range deltaBCF)
  let φ₀ : S →ₗ[ℂ] ℂ :=
    (Finsupp.linearCombination ℂ fun k : ℕ ↦ (k : ℂ)).comp linearIndependent_deltaBCF.repr
  obtain ⟨φ, hφ⟩ := φ₀.exists_extend
  have hφ_delta (k : ℕ) : φ (deltaBCF k) = (k : ℂ) := by
    have hmem : deltaBCF k ∈ S := Submodule.subset_span ⟨k, rfl⟩
    rw [show φ (deltaBCF k) = φ₀ ⟨deltaBCF k, hmem⟩ from LinearMap.congr_fun hφ ⟨deltaBCF k, hmem⟩]
    simp [φ₀, LinearIndependent.repr_eq_single linearIndependent_deltaBCF k ⟨deltaBCF k, hmem⟩ rfl]
  let e12 := BoundedContinuousFunction.const ℕ (Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℂ))
  let P := LinearMap.smulRight (φ.comp entry21BCF) e12
  have he12_sq : e12 * e12 = 0 := by
    ext n i j
    change (Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℂ) *
      Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℂ)) i j = 0
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hentry_mul (X) : entry21BCF (X * e12) = 0 := by
    ext n; change ((X n) * Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℂ)) 1 0 = 0
    simp [Matrix.mul_apply]
  have hentry_lmul (Y) : entry21BCF (e12 * Y) = 0 := by
    ext n; change (Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℂ) * (Y n)) 1 0 = 0
    simp [Matrix.mul_apply]
  have hRB : IsRotaBaxterOperator (0 : ℂ) P := by
    rw [isRotaBaxterOperator_zero_expanded_iff]; intro X Y
    simp only [P, LinearMap.smulRight_apply, LinearMap.comp_apply, Algebra.smul_mul_assoc,
      Algebra.mul_smul_comm, he12_sq, smul_zero, map_smul, hentry_mul, hentry_lmul, map_zero,
      zero_smul, add_zero]
  have hnot_bdd : ¬ ∃ C : ℝ, ∀ X, ‖P X‖ ≤ C * ‖X‖ := by
    rintro ⟨C, hC⟩; obtain ⟨k, hk⟩ := exists_nat_gt (max C 0)
    let Bk : BoundedContinuousFunction ℕ (Matrix (Fin 2) (Fin 2) ℂ) :=
      mkDiscreteBCF (fun n ↦ if n = k then Matrix.single 1 0 1 else 0) 1 fun _ ↦ by
        split_ifs; · exact l2_opNorm_single_10_le_one
        · simp
    have hentry_k : entry21BCF Bk = deltaBCF k := by
      ext n; change (if n = k then Matrix.single (1 : Fin 2) 0 (1 : ℂ) else 0) 1 0 =
        if n = k then 1 else 0
      split_ifs <;> simp
    have hPk : P Bk = (k : ℂ) • e12 := by simp [P, hentry_k, hφ_delta k]
    have hk_le : (k : ℝ) ≤ ‖P Bk‖ := by
      have h1 : ‖(((k : ℂ) • e12) 0) 0 1‖ ≤ ‖P Bk‖ := by
        rw [← hPk]; exact (Matrix.norm_apply_le_l2_opNorm _ 0 1).trans
          (BoundedContinuousFunction.norm_coe_le_norm _ 0)
      simpa [e12] using h1
    have hnorm_k : ‖Bk‖ ≤ 1 := (BoundedContinuousFunction.norm_le zero_le_one).mpr fun n ↦ by
      change ‖if n = k then Matrix.single (1 : Fin 2) 0 (1 : ℂ) else 0‖ ≤ 1
      split_ifs; · exact l2_opNorm_single_10_le_one
      · simp
    linarith [hC Bk, mul_le_mul (le_max_left C 0) hnorm_k (norm_nonneg _) (le_max_right C 0)]
  have hnot_cont : ¬ Continuous P :=
    fun hc ↦ hnot_bdd ((exists_bound_iff_continuous_cstar P).mpr hc)
  exact ⟨fun _ ↦ hnot_cont P.continuous_of_finiteDimensional, P, hRB, hnot_bdd, hnot_cont⟩
/-- Every $\mathbb{C}$-linear map on $M_n(\mathbb{C})$ is automatically bounded and continuous. -/
theorem bounded_and_continuous_matrix_linearMap {n : Type*} [Fintype n] [DecidableEq n]
    (P : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) :
    (∃ C : ℝ, 0 ≤ C ∧ ∀ X : Matrix n n ℂ, ‖P X‖ ≤ C * ‖X‖) ∧ Continuous P :=
  ⟨⟨‖P.toContinuousLinearMap‖, norm_nonneg _, P.toContinuousLinearMap.le_opNorm⟩,
    P.continuous_of_finiteDimensional⟩
end InfiniteDimCounterexample

/-! ### 4. Induced Rota–Baxter Lie Algebra Structure and Cyclic Jacobi Decomposition -/

private lemma ring_lie_self {A : Type*} [Ring A] (x : A) : ⁅x, x⁆ = 0 := by
  rw [Ring.lie_def, sub_self]
private lemma ring_add_lie {A : Type*} [Ring A] (x y z : A) : ⁅x + y, z⁆ = ⁅x, z⁆ + ⁅y, z⁆ := by
  simp only [Ring.lie_def, add_mul, mul_add]; abel
private lemma ring_lie_add {A : Type*} [Ring A] (x y z : A) : ⁅x, y + z⁆ = ⁅x, y⁆ + ⁅x, z⁆ := by
  simp only [Ring.lie_def, mul_add, add_mul]; abel
private lemma ring_neg_lie {A : Type*} [Ring A] (x y : A) : ⁅-x, y⁆ = -⁅x, y⁆ := by
  simp only [Ring.lie_def, neg_mul, mul_neg]; abel
private lemma ring_assoc_jacobi {A : Type*} [Ring A] (x y z : A) :
    ⁅⁅x, y⁆, z⁆ + ⁅⁅y, z⁆, x⁆ + ⁅⁅z, x⁆, y⁆ = 0 := by simp only [Ring.lie_def]; noncomm_ring

section GeneralRing
variable {R A : Type*} [CommRing R] [Ring A] [Module R A]
/-- Skew-symmetry $[y, x]_P = -[x, y]_P$ of `rbBracket`. -/
theorem rbBracket_antisymm (lam : R) (P : A →ₗ[R] A) (x y : A) :
    rbBracket lam P y x = -rbBracket lam P x y := by
  simp only [rbBracket_def, Ring.lie_def, smul_sub]; abel
/-- Alternating property $[x, x]_P = 0$ of `rbBracket`. -/
@[simp] theorem rbBracket_self (lam : R) (P : A →ₗ[R] A) (x : A) : rbBracket lam P x x = 0 := by
  rw [rbBracket_def, ring_lie_self, smul_zero, add_zero]; simp only [Ring.lie_def]; abel
/-- Commutator Rota–Baxter identity $P([P(x),y]) + P([x,P(y)]) = [P(x),P(y)] - \lambda P([x,y])$. -/
theorem rb_commutator_identity {lam : R} {P : A →ₗ[R] A} (hP : IsRotaBaxterOperator lam P)
    (x y : A) : P ⁅P x, y⁆ + P ⁅x, P y⁆ = ⁅P x, P y⁆ - lam • P ⁅x, y⁆ := by
  have hxy := (isRotaBaxterOperator_expanded_iff lam P).mp hP x y
  have hyx := (isRotaBaxterOperator_expanded_iff lam P).mp hP y x
  simp only [Ring.lie_def, map_sub]
  calc P (P x * y) - P (y * P x) + (P (x * P y) - P (P y * x))
      = (P (x * P y) + P (P x * y) + lam • P (x * y)) -
          (P (y * P x) + P (P y * x) + lam • P (y * x)) - lam • (P (x * y) - P (y * x)) := by
          rw [smul_sub]; abel
    _ = P x * P y - P y * P x - lam • (P (x * y) - P (y * x)) := by rw [← hxy, ← hyx]
/-- Intertwining identity $P([x, y]_P) = [P(x), P(y)]$ for a Rota–Baxter operator $P$. -/
theorem map_rbBracket {lam : R} {P : A →ₗ[R] A} (hP : IsRotaBaxterOperator lam P) (x y : A) :
    P (rbBracket lam P x y) = ⁅P x, P y⁆ := by
  rw [rbBracket_def, map_add, map_add, map_smul, rb_commutator_identity hP, sub_add_cancel]

/-- First cyclic Jacobi group $S_1(x, y, z) := \sum_{\mathrm{cyc}} [[P(x), P(y)], z]$. -/
def jacobiS1 (P : A →ₗ[R] A) (x y z : A) : A := ⁅⁅P x, P y⁆, z⁆ + ⁅⁅P y, P z⁆, x⁆ + ⁅⁅P z, P x⁆, y⁆
/-- Unfolding identity for `jacobiS1`. -/
theorem jacobiS1_def (P : A →ₗ[R] A) (x y z : A) :
    jacobiS1 P x y z = ⁅⁅P x, P y⁆, z⁆ + ⁅⁅P y, P z⁆, x⁆ + ⁅⁅P z, P x⁆, y⁆ := by rfl
/-- Second cyclic Jacobi group $S_2(x, y, z)$. -/
def jacobiS2 (P : A →ₗ[R] A) (x y z : A) : A :=
  (⁅⁅P x, y⁆, P z⁆ + ⁅⁅P y, z⁆, P x⁆ + ⁅⁅P z, x⁆, P y⁆) +
    (⁅⁅x, P y⁆, P z⁆ + ⁅⁅y, P z⁆, P x⁆ + ⁅⁅z, P x⁆, P y⁆)
/-- Unfolding identity for `jacobiS2`. -/
theorem jacobiS2_def (P : A →ₗ[R] A) (x y z : A) :
    jacobiS2 P x y z = (⁅⁅P x, y⁆, P z⁆ + ⁅⁅P y, z⁆, P x⁆ + ⁅⁅P z, x⁆, P y⁆) +
      (⁅⁅x, P y⁆, P z⁆ + ⁅⁅y, P z⁆, P x⁆ + ⁅⁅z, P x⁆, P y⁆) := by rfl
/-- Linear-in-$\lambda$ cyclic Jacobi group $G^{(1)}$. -/
def jacobiG1 (lam : R) (P : A →ₗ[R] A) (x y z : A) : A :=
  lam • (⁅⁅P x, y⁆, z⁆ + ⁅⁅P y, z⁆, x⁆ + ⁅⁅P z, x⁆, y⁆)
/-- Unfolding identity for `jacobiG1`. -/
theorem jacobiG1_def (lam : R) (P : A →ₗ[R] A) (x y z : A) :
    jacobiG1 lam P x y z = lam • (⁅⁅P x, y⁆, z⁆ + ⁅⁅P y, z⁆, x⁆ + ⁅⁅P z, x⁆, y⁆) := by rfl
/-- Linear-in-$\lambda$ cyclic Jacobi group $G^{(2)}$. -/
def jacobiG2 (lam : R) (P : A →ₗ[R] A) (x y z : A) : A :=
  lam • (⁅⁅x, y⁆, P z⁆ + ⁅⁅y, z⁆, P x⁆ + ⁅⁅z, x⁆, P y⁆)
/-- Unfolding identity for `jacobiG2`. -/
theorem jacobiG2_def (lam : R) (P : A →ₗ[R] A) (x y z : A) :
    jacobiG2 lam P x y z = lam • (⁅⁅x, y⁆, P z⁆ + ⁅⁅y, z⁆, P x⁆ + ⁅⁅z, x⁆, P y⁆) := by rfl
/-- Linear-in-$\lambda$ cyclic Jacobi group $H := \lambda \sum_{\mathrm{cyc}} [[x, P(y)], z]$. -/
def jacobiH (lam : R) (P : A →ₗ[R] A) (x y z : A) : A :=
  lam • (⁅⁅x, P y⁆, z⁆ + ⁅⁅y, P z⁆, x⁆ + ⁅⁅z, P x⁆, y⁆)
/-- Unfolding identity for `jacobiH`. -/
theorem jacobiH_def (lam : R) (P : A →ₗ[R] A) (x y z : A) :
    jacobiH lam P x y z = lam • (⁅⁅x, P y⁆, z⁆ + ⁅⁅y, P z⁆, x⁆ + ⁅⁅z, P x⁆, y⁆) := by rfl
/-- Quadratic-in-$\lambda$ cyclic Jacobi group $G^{(3)}$. -/
def jacobiG3 (lam : R) (x y z : A) : A := (lam ^ 2) • (⁅⁅x, y⁆, z⁆ + ⁅⁅y, z⁆, x⁆ + ⁅⁅z, x⁆, y⁆)
/-- Unfolding identity for `jacobiG3`. -/
theorem jacobiG3_def (lam : R) (x y z : A) :
    jacobiG3 lam x y z = (lam ^ 2) • (⁅⁅x, y⁆, z⁆ + ⁅⁅y, z⁆, x⁆ + ⁅⁅z, x⁆, y⁆) := by rfl

/-- Joint cancellation $S_1 + S_2 = 0$ of the weight-independent cyclic Jacobi groups. -/
theorem jacobiS1_add_jacobiS2 (P : A →ₗ[R] A) (x y z : A) :
    jacobiS1 P x y z + jacobiS2 P x y z = 0 := by
  have h0 := congr_arg₂ (· + ·)
    (congr_arg₂ (· + ·) (ring_assoc_jacobi (P x) (P y) z) (ring_assoc_jacobi (P y) (P z) x))
    (ring_assoc_jacobi (P z) (P x) y)
  rw [add_zero, add_zero] at h0; rw [jacobiS1_def, jacobiS2_def]; convert h0 using 1; abel
/-- Joint cancellation $G^{(1)} + H + G^{(2)} = 0$ of the $\lambda$-linear cyclic Jacobi groups. -/
theorem jacobiG1_add_jacobiH_add_jacobiG2 (lam : R) (P : A →ₗ[R] A) (x y z : A) :
    jacobiG1 lam P x y z + jacobiH lam P x y z + jacobiG2 lam P x y z = 0 := by
  have h0 := congr_arg₂ (· + ·)
    (congr_arg₂ (· + ·) (ring_assoc_jacobi (P x) y z) (ring_assoc_jacobi (P y) z x))
    (ring_assoc_jacobi (P z) x y)
  rw [add_zero, add_zero] at h0
  rw [jacobiG1_def, jacobiH_def, jacobiG2_def, ← smul_add, ← smul_add]
  have hsum : (⁅⁅P x, y⁆, z⁆ + ⁅⁅P y, z⁆, x⁆ + ⁅⁅P z, x⁆, y⁆) +
      (⁅⁅x, P y⁆, z⁆ + ⁅⁅y, P z⁆, x⁆ + ⁅⁅z, P x⁆, y⁆) +
      (⁅⁅x, y⁆, P z⁆ + ⁅⁅y, z⁆, P x⁆ + ⁅⁅z, x⁆, P y⁆) = 0 := by convert h0 using 1; abel
  rw [hsum, smul_zero]
/-- Vanishing $G^{(3)} = 0$ of the $\lambda^2$-weighted associative Jacobi sum. -/
theorem jacobiG3_eq_zero (lam : R) (x y z : A) : jacobiG3 lam x y z = 0 := by
  rw [jacobiG3_def, ring_assoc_jacobi, smul_zero]

section BilinearAlgebra
variable [IsScalarTower R A A] [SMulCommClass R A A]
/-- Decomposition of the cyclic Jacobi sum of $[\cdot, \cdot]_P$ into the six cyclic groups. -/
theorem rbBracket_cyclic_sum_eq_groups {lam : R} {P : A →ₗ[R] A}
    (hP : IsRotaBaxterOperator lam P) (x y z : A) :
    rbBracket lam P (rbBracket lam P x y) z + rbBracket lam P (rbBracket lam P y z) x +
        rbBracket lam P (rbBracket lam P z x) y =
      (jacobiS1 P x y z + jacobiS2 P x y z) +
        (jacobiG1 lam P x y z + jacobiH lam P x y z + jacobiG2 lam P x y z) +
        jacobiG3 lam x y z := by
  have hsmul_lie (c : R) (u v : A) : ⁅c • u, v⁆ = c • ⁅u, v⁆ := by
    rw [Ring.lie_def, Ring.lie_def, smul_mul_assoc, mul_smul_comm, smul_sub]
  rw [rbBracket_def lam P (rbBracket lam P x y) z, rbBracket_def lam P (rbBracket lam P y z) x,
    rbBracket_def lam P (rbBracket lam P z x) y, map_rbBracket hP, map_rbBracket hP,
    map_rbBracket hP]
  simp only [rbBracket_def, jacobiS1_def, jacobiS2_def, jacobiG1_def, jacobiG2_def,
    jacobiH_def, jacobiG3_def, ring_add_lie, hsmul_lie, smul_add, smul_smul, sq]; abel
/-- Full Jacobi identity for the Rota–Baxter deformed bracket $[\cdot, \cdot]_P$. -/
theorem rbBracket_jacobi {lam : R} {P : A →ₗ[R] A} (hP : IsRotaBaxterOperator lam P)
    (x y z : A) :
    rbBracket lam P (rbBracket lam P x y) z + rbBracket lam P (rbBracket lam P y z) x +
      rbBracket lam P (rbBracket lam P z x) y = 0 := by
  rw [rbBracket_cyclic_sum_eq_groups hP, jacobiS1_add_jacobiS2,
    jacobiG1_add_jacobiH_add_jacobiG2, jacobiG3_eq_zero, add_zero, add_zero]
end BilinearAlgebra
end GeneralRing

namespace RotaBaxterLie
variable {R A : Type*} [CommRing R] [Ring A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A] {lam : R} {P : RotaBaxterOperator lam A}
/-- `LieRing` structure on `RotaBaxterLie lam P` for any `RotaBaxterOperator`. -/
instance instLieRing : LieRing (RotaBaxterLie lam P) where
  add_lie x y z := ext <| by
    simp only [val_bracket, val_add, rbBracket_def, map_add, ring_add_lie, smul_add]; abel
  lie_add x y z := ext <| by
    simp only [val_bracket, val_add, rbBracket_def, map_add, ring_lie_add, smul_add]; abel
  lie_self x := ext (rbBracket_self lam P.toLinearMap x.val)
  leibniz_lie x y z := ext <| by
    have hjac := rbBracket_jacobi P.isRotaBaxterOperator x.val y.val z.val
    have hneg (u v : A) : rbBracket lam P.toLinearMap (-u) v =
        -rbBracket lam P.toLinearMap u v := by
      simp only [rbBracket_def, map_neg, ring_neg_lie, smul_neg]; abel
    rw [rbBracket_antisymm lam P.toLinearMap x.val z.val,
      rbBracket_antisymm lam P.toLinearMap x.val (rbBracket lam P.toLinearMap y.val z.val), hneg]
      at hjac
    simp only [val_bracket, val_add]
    rw [rbBracket_antisymm lam P.toLinearMap (rbBracket lam P.toLinearMap x.val z.val) _]
    have hsub := congr_arg (fun w ↦
      rbBracket lam P.toLinearMap (rbBracket lam P.toLinearMap x.val y.val) z.val -
        rbBracket lam P.toLinearMap (rbBracket lam P.toLinearMap x.val z.val) y.val - w) hjac
    simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using hsub
/-- `LieAlgebra R` structure on `RotaBaxterLie lam P` for any `RotaBaxterOperator`. -/
instance instLieAlgebra : LieAlgebra R (RotaBaxterLie lam P) where
  lie_smul c x y := ext <| by
    have hr (r : R) (u v : A) : ⁅u, r • v⁆ = r • ⁅u, v⁆ := by
      rw [Ring.lie_def, Ring.lie_def, mul_smul_comm, smul_mul_assoc, smul_sub]
    simp only [val_bracket, val_smul, rbBracket_def, map_smul, hr, smul_add, smul_comm lam c]
end RotaBaxterLie

/-- Bundled Lie algebra homomorphism $(A, [\cdot, \cdot]_P) \to (A, [\cdot, \cdot])$ sending
$x \mapsto P(x)$ for any bundled Rota–Baxter operator $P : A \to_R A$. -/
def rbToAssocLieHom {R A : Type*} [CommRing R] [Ring A] [Algebra R A] {lam : R}
    (P : RotaBaxterOperator lam A) :
    @LieHom R (RotaBaxterLie lam P) A _ _ _ LieRing.ofAssociativeRing
      (@LieAlgebra.ofAssociativeAlgebra A _ R _ _) :=
  let _ : LieRing A := LieRing.ofAssociativeRing
  let _ : LieAlgebra R A := LieAlgebra.ofAssociativeAlgebra
  { toFun := fun x ↦ P x.val, map_add' := fun x y ↦ by simp, map_smul' := fun c x ↦ by simp,
    map_lie' := fun {x y} ↦ by
      simpa only [RotaBaxterLie.val_bracket, RotaBaxterOperator.toLinearMap_apply] using
        map_rbBracket P.isRotaBaxterOperator x.val y.val }
/-- Underlying function evaluation of `rbToAssocLieHom`. -/
@[simp] theorem rbToAssocLieHom_toFun {R A : Type*} [CommRing R] [Ring A] [Algebra R A] {lam : R}
    (P : RotaBaxterOperator lam A) (x : RotaBaxterLie lam P) :
    (rbToAssocLieHom P).toFun x = P x.val := by rfl
/-- Explicit $2 \times 2$ verification of non-trivial joint Jacobi group cancellations for $P_+$
($\lambda = -1$) on $M_2(\mathbb{C})$ at $(e_{12}, e_{21}, e_{11})$. -/
theorem jacobi_groups_upperTri_fin_two_witness :
    let P := upperTriMatrixProj (Fin 2) ℂ
    let e12 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single 0 1 1
    let e21 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single 1 0 1
    let e11 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single 0 0 1
    let e22 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single 1 1 1
    jacobiS1 P e12 e21 e11 = e11 - e22 ∧ jacobiS1 P e12 e21 e11 ≠ 0 ∧
      jacobiS2 P e12 e21 e11 = e22 - e11 ∧ jacobiS2 P e12 e21 e11 ≠ 0 ∧
      jacobiS1 P e12 e21 e11 + jacobiS2 P e12 e21 e11 = 0 ∧
      jacobiG1 (-1 : ℂ) P e12 e21 e11 = e22 - e11 ∧ jacobiG1 (-1 : ℂ) P e12 e21 e11 ≠ 0 ∧
      jacobiG2 (-1 : ℂ) P e12 e21 e11 = e11 - e22 ∧ jacobiG2 (-1 : ℂ) P e12 e21 e11 ≠ 0 ∧
      jacobiH (-1 : ℂ) P e12 e21 e11 = 0 ∧
      jacobiG1 (-1 : ℂ) P e12 e21 e11 + jacobiH (-1 : ℂ) P e12 e21 e11 +
        jacobiG2 (-1 : ℂ) P e12 e21 e11 = 0 := by
  let P := upperTriMatrixProj (Fin 2) ℂ
  let e12 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single 0 1 1
  let e21 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single 1 0 1
  let e11 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single 0 0 1
  let e22 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single 1 1 1
  have he11_ne : e11 - e22 ≠ 0 := fun h ↦ by simpa [e11, e22] using congr_fun (congr_fun h 0) 0
  have he22_ne : e22 - e11 ≠ 0 := fun h ↦ by simpa [e11, e22] using congr_fun (congr_fun h 1) 1
  have h : jacobiS1 P e12 e21 e11 = e11 - e22 ∧ jacobiS2 P e12 e21 e11 = e22 - e11 ∧
      jacobiG1 (-1 : ℂ) P e12 e21 e11 = e22 - e11 ∧ jacobiG2 (-1 : ℂ) P e12 e21 e11 = e11 - e22 ∧
      jacobiH (-1 : ℂ) P e12 e21 e11 = 0 := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (ext i j; fin_cases i <;> fin_cases j <;>
      simp [P, e12, e21, e11, e22, jacobiS1_def, jacobiS2_def, jacobiG1_def, jacobiG2_def,
        jacobiH_def, Ring.lie_def, Matrix.mul_apply, Fin.sum_univ_two])
  rcases h with ⟨hS1, hS2, hG1, hG2, hH⟩
  exact ⟨hS1, hS1 ▸ he11_ne, hS2, hS2 ▸ he22_ne, jacobiS1_add_jacobiS2 _ _ _ _,
    hG1, hG1 ▸ he22_ne, hG2, hG2 ▸ he11_ne, hH, jacobiG1_add_jacobiH_add_jacobiG2 _ _ _ _ _⟩

/-! ### 5. Scalar Scaling, Full-Actuation Degeneracy, and Triangular Projections on $M_n$ -/

/-- Scalar scaling $P(X) = -\lambda X$ is a Rota–Baxter operator of weight $\lambda$. -/
theorem isRotaBaxterOperator_scalarRBOp {R A : Type*} [CommRing R] [NonUnitalRing A]
    [Module R A] [IsScalarTower R A A] [SMulCommClass R A A] (lam : R) :
    IsRotaBaxterOperator lam (scalarRBOp R A lam) := by
  rw [scalarRBOp_def]; exact isRotaBaxterOperator_neg_smul_id (R := R) (A := A) lam

section ScalarNorms
open scoped Matrix.Norms.L2Operator
/-- Spectral operator norm $\|P\|_{\mathrm{op}} = |\lambda|$ for $P(X) = -\lambda X$ on
$M_n(\mathbb{C})$ ($n$ nonempty). -/
theorem l2_opNorm_scalarRBOp {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n] (lam : ℂ) :
    ‖(scalarRBOp ℂ (Matrix n n ℂ) lam).toContinuousLinearMap‖ = ‖lam‖ := by
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg lam) fun X ↦ ?_) ?_
  · change ‖scalarRBOp ℂ (Matrix n n ℂ) lam X‖ ≤ ‖lam‖ * ‖X‖
    rw [scalarRBOp_apply, norm_neg, norm_smul]
  · have h1 := (scalarRBOp ℂ (Matrix n n ℂ) lam).toContinuousLinearMap.le_opNorm 1
    change ‖scalarRBOp ℂ (Matrix n n ℂ) lam 1‖ ≤ _ * ‖(1 : Matrix n n ℂ)‖ at h1
    simpa [Matrix.l2_opNorm_one] using h1
/-- Under scalar scaling $P(X) = -\lambda X$, $\|P(A) - P(B) K\|_{\mathrm{op}} = |\lambda| \cdot
\|A - B K\|_{\mathrm{op}}$. -/
theorem l2_opNorm_scalarRBOp_closedLoop {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    (lam : 𝕜) (A B K : Matrix n n 𝕜) :
    ‖scalarRBOp 𝕜 (Matrix n n 𝕜) lam A - scalarRBOp 𝕜 (Matrix n n 𝕜) lam B * K‖ =
      ‖lam‖ * ‖A - B * K‖ := by
  have halg : scalarRBOp 𝕜 (Matrix n n 𝕜) lam A - scalarRBOp 𝕜 (Matrix n n 𝕜) lam B * K =
      -(lam • (A - B * K)) := by
    simp only [scalarRBOp_apply, Matrix.neg_mul, Matrix.smul_mul, smul_sub]; abel
  rw [halg, norm_neg, norm_smul]
end ScalarNorms

/-- Over a field $K$, nonzero scalar scaling $B \mapsto -\lambda B$ preserves admissibility. -/
theorem isAdmissibleDeformation_neg_smul_iff {m n K : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [Field K] {lam : K} (hlam : lam ≠ 0) (B : Matrix n m K) (C : Matrix m n K) :
    IsAdmissibleDeformation (-(lam • B)) C ↔ IsAdmissibleDeformation B C := by
  have hc : -lam ≠ 0 := neg_ne_zero.mpr hlam
  rw [isAdmissibleDeformation_iff, isAdmissibleDeformation_iff,
    show C * -(lam • B) = (-lam) • (C * B) by rw [Matrix.mul_neg, Matrix.mul_smul, neg_smul],
    Matrix.isUnit_iff_isUnit_det, Matrix.isUnit_iff_isUnit_det, Matrix.det_smul,
    isUnit_iff_ne_zero, isUnit_iff_ne_zero, mul_ne_zero_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨pow_ne_zero _ hc, h⟩⟩
/-- Admissibility equivalence for `scalarRBOp K (Matrix n n K) lam` when $\lambda \ne 0$. -/
theorem isAdmissibleDeformation_scalarRBOp_iff {n K : Type*} [Fintype n] [DecidableEq n] [Field K]
    {lam : K} (hlam : lam ≠ 0) (B C : Matrix n n K) :
    IsAdmissibleDeformation (scalarRBOp K (Matrix n n K) lam B) C ↔
      IsAdmissibleDeformation B C := by
  rw [scalarRBOp_apply]; exact isAdmissibleDeformation_neg_smul_iff hlam B C
/-- Over a field $K$, nonzero scalar scaling $B \mapsto -\lambda B$ leaves $\Pi$ unchanged. -/
theorem slidingProj_neg_smul {m n K : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n] [Field K] {lam : K} (hlam : lam ≠ 0) (B : Matrix n m K) (C : Matrix m n K) :
    slidingProj (-(lam • B)) C = slidingProj B C := by
  have hc : -lam ≠ 0 := neg_ne_zero.mpr hlam
  rw [slidingProj_def, slidingProj_def,
    show C * -(lam • B) = (-lam) • (C * B) by rw [Matrix.mul_neg, Matrix.mul_smul, neg_smul]]
  congr 1; by_cases hdet : IsUnit (C * B).det
  · have hinv : ((-lam) • (C * B))⁻¹ = (-lam)⁻¹ • (C * B)⁻¹ :=
      Matrix.inv_eq_right_inv (by rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        mul_inv_cancel₀ hc, one_smul, Matrix.mul_nonsing_inv _ hdet])
    rw [hinv, ← neg_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc, one_smul]
  · have hdet' : ¬ IsUnit ((-lam) • (C * B)).det := by
      rw [Matrix.det_smul, IsUnit.mul_iff]; rintro ⟨_, h2⟩; exact hdet h2
    rw [Matrix.nonsing_inv_apply_not_isUnit _ hdet, Matrix.nonsing_inv_apply_not_isUnit _ hdet',
      Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_zero, Matrix.zero_mul]
/-- Square full-actuation degeneracy: for **any** square matrices $B_P, C \in M_n(R)$ over a
commutative ring $R$, `IsAdmissibleDeformation BP C` forces $\Pi = 0$. -/
theorem slidingProj_eq_zero_of_isAdmissibleDeformation_square {n R : Type*} [Fintype n]
    [DecidableEq n] [CommRing R] {BP C : Matrix n n R} (hadm : IsAdmissibleDeformation BP C) :
    slidingProj BP C = 0 := by
  have hdet : IsUnit (C * BP).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isAdmissibleDeformation_iff.mp hadm)
  have hCdet : IsUnit C.det := (IsUnit.mul_iff.mp (by rwa [Matrix.det_mul] at hdet)).1
  have hCM : C * slidingProj BP C = 0 := by
    rw [slidingProj_def, mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul, sub_self]
  calc slidingProj BP C = (C⁻¹ * C) * slidingProj BP C := by
        rw [Matrix.nonsing_inv_mul _ hCdet, Matrix.one_mul]
    _ = C⁻¹ * (C * slidingProj BP C) := Matrix.mul_assoc _ _ _
    _ = 0 := by rw [hCM, Matrix.mul_zero]
/-- Whenever square matrices $B, C \in M_n(R)$ are units, $\Pi = 0$. -/
theorem slidingProj_eq_zero_of_isUnit_square {n R : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] {B C : Matrix n n R} (hB : IsUnit B) (hC : IsUnit C) : slidingProj B C = 0 :=
  slidingProj_eq_zero_of_isAdmissibleDeformation_square
    (isAdmissibleDeformation_iff.mpr (hC.mul hB))

section TriangularProjection
variable {n R : Type*} [LinearOrder n]
/-- Idempotence $P_+(P_+(X)) = P_+(X)$ of `upperTriMatrixProj`. -/
@[simp] theorem upperTriMatrixProj_idem [Semiring R] (X : Matrix n n R) :
    upperTriMatrixProj n R (upperTriMatrixProj n R X) = upperTriMatrixProj n R X := by
  ext i j; simp only [upperTriMatrixProj_apply]; split_ifs <;> rfl
/-- `IsIdempotentElem` form of `upperTriMatrixProj_idem`. -/
theorem isIdempotentElem_upperTriMatrixProj [Semiring R] :
    IsIdempotentElem (upperTriMatrixProj n R) := LinearMap.ext upperTriMatrixProj_idem
/-- Pointwise additive splitting $X = P_+(X) + P_-(X)$. -/
theorem eq_upperTriMatrixProj_add_strictLowerMatrixProj [Ring R] (X : Matrix n n R) :
    X = upperTriMatrixProj n R X + strictLowerMatrixProj n R X := by
  rw [strictLowerMatrixProj_def, LinearMap.sub_apply, LinearMap.id_apply, add_sub_cancel]
/-- A matrix $X \in M_n(R)$ satisfies $P_+(X) = X$ if and only if $X$ is upper triangular. -/
theorem upperTriMatrixProj_eq_self_iff_isUpperTriangular [Semiring R] (X : Matrix n n R) :
    upperTriMatrixProj n R X = X ↔ X.IsUpperTriangular := by
  refine ⟨fun h i j hij ↦ ?_, fun hX ↦ ?_⟩
  · have hij' : ¬ i ≤ j := not_le.mpr hij
    simpa [upperTriMatrixProj_apply, hij'] using (congr_fun (congr_fun h i) j).symm
  · ext i j; simp only [upperTriMatrixProj_apply]; split_ifs with hij; · rfl
    · exact (hX (not_le.mp hij)).symm
/-- `LinearMap.range (upperTriMatrixProj n R)` consists of all upper-triangular matrices. -/
theorem mem_range_upperTriMatrixProj_iff [Semiring R] (X : Matrix n n R) :
    X ∈ LinearMap.range (upperTriMatrixProj n R) ↔ X.IsUpperTriangular := by
  rw [LinearMap.mem_range]
  exact ⟨fun ⟨Y, hY⟩ ↦ hY ▸ (upperTriMatrixProj_eq_self_iff_isUpperTriangular _).mp
    (upperTriMatrixProj_idem Y),
    fun hX ↦ ⟨X, (upperTriMatrixProj_eq_self_iff_isUpperTriangular X).mpr hX⟩⟩
/-- Bridge identifying `LinearMap.range (upperTriMatrixProj n R)` with `TauCeti.upperTriangular`. -/
theorem mem_range_upperTriMatrixProj_iff_mem_tauCeti [Fintype n] [CommRing R] (X : Matrix n n R) :
    X ∈ LinearMap.range (upperTriMatrixProj n R) ↔ X ∈ TauCeti.upperTriangular R n := by
  rw [mem_range_upperTriMatrixProj_iff, TauCeti.mem_upperTriangular_iff_blockTriangular]
/-- `LinearMap.ker (upperTriMatrixProj n R)` characterizes strictly lower-triangular matrices,
coinciding with `range (strictLowerMatrixProj n R)` and `TauCeti.strictLowerTriangular R n`. -/
theorem mem_ker_upperTriMatrixProj_iff [Fintype n] [CommRing R] (X : Matrix n n R) :
    X ∈ LinearMap.ker (upperTriMatrixProj n R) ↔
      (∀ i j : n, i ≤ j → X i j = 0) ∧ X ∈ LinearMap.range (strictLowerMatrixProj n R) ∧
        X ∈ TauCeti.strictLowerTriangular R n := by
  have hker : X ∈ LinearMap.ker (upperTriMatrixProj n R) ↔ ∀ i j : n, i ≤ j → X i j = 0 := by
    rw [LinearMap.mem_ker, ← Matrix.ext_iff]
    exact forall_congr' fun i ↦ forall_congr' fun j ↦ by
      simp only [upperTriMatrixProj_apply, Matrix.zero_apply, ite_eq_right_iff]
  have hrange : LinearMap.range (strictLowerMatrixProj n R) =
      LinearMap.ker (upperTriMatrixProj n R) := by
    rw [strictLowerMatrixProj_def, ← RotaBaxter.conj_neg_one]
    exact RotaBaxter.range_conj_neg_one_eq_ker (upperTriMatrixProj_idem (n := n) (R := R))
  rw [hker, hrange, hker, TauCeti.mem_strictLowerTriangular_iff]; tauto
/-- Both $\mathcal{A}_+ = \mathrm{im}(P_+)$ and $\mathcal{A}_- = \ker(P_+)$ are closed under $*$. -/
theorem mul_mem_range_and_ker_upperTriMatrixProj [Fintype n] [CommRing R] :
    (∀ X Y : Matrix n n R, X ∈ LinearMap.range (upperTriMatrixProj n R) →
      Y ∈ LinearMap.range (upperTriMatrixProj n R) →
      X * Y ∈ LinearMap.range (upperTriMatrixProj n R)) ∧
    (∀ X Y : Matrix n n R, X ∈ LinearMap.ker (upperTriMatrixProj n R) →
      Y ∈ LinearMap.ker (upperTriMatrixProj n R) →
      X * Y ∈ LinearMap.ker (upperTriMatrixProj n R)) := by
  refine ⟨fun X Y hX hY ↦ ?_, fun X Y hX hY ↦ ?_⟩
  · rw [mem_range_upperTriMatrixProj_iff] at hX hY ⊢; exact hX.mul hY
  · have hX' := ((mem_ker_upperTriMatrixProj_iff X).mp hX).1
    have hY' := ((mem_ker_upperTriMatrixProj_iff Y).mp hY).1
    rw [LinearMap.mem_ker]; ext i j; simp only [upperTriMatrixProj_apply, Matrix.zero_apply]
    split_ifs with hij
    · rw [Matrix.mul_apply]; refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hik : i ≤ k
      · rw [hX' i k hik, zero_mul]
      · rw [hY' k j ((lt_of_not_ge hik).le.trans hij), mul_zero]
    · rfl
/-- Every $X \in \ker(P_+)$ satisfies $X^{|n|} = 0$ and is therefore nilpotent. -/
theorem pow_card_eq_zero_and_isNilpotent_of_mem_ker_upperTriMatrixProj [Fintype n] [CommRing R]
    {X : Matrix n n R} (hX : X ∈ LinearMap.ker (upperTriMatrixProj n R)) :
    X ^ Fintype.card n = 0 ∧ IsNilpotent X := by
  have hX' := ((mem_ker_upperTriMatrixProj_iff X).mp hX).1
  have hpowT : Xᵀ ^ Fintype.card n = 0 :=
    Matrix.pow_card_eq_zero_of_isUpperTriangular_of_diag_eq_zero
      (fun i j hij ↦ hX' j i hij.le) (fun i ↦ hX' i i le_rfl)
  have hpow : X ^ Fintype.card n = 0 := by
    rw [← Matrix.transpose_transpose (X ^ Fintype.card n), Matrix.transpose_pow, hpowT,
      Matrix.transpose_zero]
  exact ⟨hpow, ⟨Fintype.card n, hpow⟩⟩
/-- `upperTriMatrixProj n R` is a weight-$-1$ Rota–Baxter operator on $M_n(R)$. -/
theorem isRotaBaxterOperator_upperTriMatrixProj [Fintype n] [CommRing R] :
    IsRotaBaxterOperator (-1 : R) (upperTriMatrixProj n R) :=
  (isRotaBaxterOperator_neg_one_iff_mulClosed_range_ker upperTriMatrixProj_idem).mpr
    mul_mem_range_and_ker_upperTriMatrixProj
/-- If $B \in M_n(R)$ is upper triangular, then $P_+(B) = B$ and $(P_+(B), C)$ is admissible iff
$(B, C)$ is admissible. -/
theorem isAdmissibleDeformation_upperTriMatrixProj_of_isUpperTriangular [Fintype n] [CommRing R]
    {B : Matrix n n R} (hB : B.IsUpperTriangular) (C : Matrix n n R) :
    upperTriMatrixProj n R B = B ∧
      (IsAdmissibleDeformation (upperTriMatrixProj n R B) C ↔ IsAdmissibleDeformation B C) :=
  let hPB := (upperTriMatrixProj_eq_self_iff_isUpperTriangular B).mpr hB; ⟨hPB, by rw [hPB]⟩
end TriangularProjection

section FrobeniusOrthogonalityAndNorms
open scoped Matrix.Norms.Frobenius
private lemma upperTriMatrixProj_single_diag {n : Type*} [LinearOrder n] (i₀ : n) :
    upperTriMatrixProj n ℂ (Matrix.single i₀ i₀ 1) = Matrix.single i₀ i₀ 1 :=
  (upperTriMatrixProj_eq_self_iff_isUpperTriangular _).mpr fun i j hij ↦ by
    simp only [Matrix.single_apply, ite_eq_right_iff]; rintro ⟨rfl, rfl⟩
    exact absurd hij (lt_irrefl i₀)
/-- For **every** finite linearly ordered $n$, $P_+(X)$ and $P_-(Y)$ are Frobenius-orthogonal. -/
theorem frobenius_inner_upperTri_strictLower_eq_zero {n : Type*} [Fintype n] [LinearOrder n]
    (X Y : Matrix n n ℂ) : ⟪upperTriMatrixProj n ℂ X, strictLowerMatrixProj n ℂ Y⟫_ℂ = 0 := by
  rw [Matrix.frobenius_inner_eq_sum_conj_mul]
  refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
  simp only [upperTriMatrixProj_apply, strictLowerMatrixProj_apply]; split_ifs <;> simp
/-- Explicit $n = \mathrm{Fin}\ 3$ specialization confirming Frobenius orthogonality on
$M_3(\mathbb{C})$. -/
theorem frobenius_inner_upperTri_strictLower_fin_three (X Y : Matrix (Fin 3) (Fin 3) ℂ) :
    ⟪upperTriMatrixProj (Fin 3) ℂ X, strictLowerMatrixProj (Fin 3) ℂ Y⟫_ℂ = 0 :=
  frobenius_inner_upperTri_strictLower_eq_zero X Y
/-- Pythagorean Frobenius norm identity $\|X\|_F^2 = \|P_+(X)\|_F^2 + \|P_-(X)\|_F^2$. -/
theorem frobenius_norm_sq_eq_upperTri_add_strictLower {n : Type*} [Fintype n] [LinearOrder n]
    (X : Matrix n n ℂ) :
    ‖X‖ ^ 2 = ‖upperTriMatrixProj n ℂ X‖ ^ 2 + ‖strictLowerMatrixProj n ℂ X‖ ^ 2 := by
  conv_lhs => rw [eq_upperTriMatrixProj_add_strictLowerMatrixProj X]
  simpa [sq] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
    (upperTriMatrixProj n ℂ X) (strictLowerMatrixProj n ℂ X)
    (frobenius_inner_upperTri_strictLower_eq_zero X X)
/-- Under `Matrix.Norms.Frobenius`, $\|P_+(X)\|_F \le \|X\|_F$ for all $X \in M_n(\mathbb{C})$. -/
theorem frobenius_norm_upperTriMatrixProj_le {n : Type*} [Fintype n] [LinearOrder n]
    (X : Matrix n n ℂ) : ‖upperTriMatrixProj n ℂ X‖ ≤ ‖X‖ := by
  nlinarith [frobenius_norm_sq_eq_upperTri_add_strictLower X,
    sq_nonneg ‖strictLowerMatrixProj n ℂ X‖, norm_nonneg (upperTriMatrixProj n ℂ X), norm_nonneg X]
/-- For every nonempty finite linearly ordered $n$, the Frobenius-to-Frobenius operator norm of
`upperTriMatrixProj n ℂ` equals $1$. -/
theorem frobenius_opNorm_upperTriMatrixProj {n : Type*} [Fintype n] [LinearOrder n] [Nonempty n] :
    IsLeast {C : ℝ | 0 ≤ C ∧ ∀ X : Matrix n n ℂ, ‖upperTriMatrixProj n ℂ X‖ ≤ C * ‖X‖} 1 ∧
      sSup {r : ℝ | ∃ X : Matrix n n ℂ, ‖X‖ ≤ 1 ∧ r = ‖upperTriMatrixProj n ℂ X‖} = 1 := by
  obtain ⟨i₀⟩ := ‹Nonempty n›; let E : Matrix n n ℂ := Matrix.single i₀ i₀ 1
  have hPE : upperTriMatrixProj n ℂ E = E := upperTriMatrixProj_single_diag i₀
  have hEnorm : ‖E‖ = 1 := by
    have hsq : ‖E‖ ^ 2 = 1 := by
      rw [Matrix.frobenius_norm_sq_eq_sum_normSq, Finset.sum_eq_single i₀, Finset.sum_eq_single i₀]
      · simp [E]
      · intro j _ hj; simp [E, hj.symm]
      · intro hi; exact absurd (Finset.mem_univ i₀) hi
      · intro i _ hi; exact Finset.sum_eq_zero fun j _ ↦ by simp [E, hi.symm]
      · intro hi; exact absurd (Finset.mem_univ i₀) hi
    nlinarith [norm_nonneg E]
  refine ⟨⟨⟨zero_le_one, fun X ↦ by rw [one_mul]; exact frobenius_norm_upperTriMatrixProj_le X⟩,
    fun C ⟨_, hC⟩ ↦ ?_⟩,
    csSup_eq_of_forall_le_of_forall_lt_exists_gt ⟨‖upperTriMatrixProj n ℂ 0‖, 0, by simp⟩
      (fun _ ⟨X, hX, h⟩ ↦ h ▸ (frobenius_norm_upperTriMatrixProj_le X).trans hX)
      fun _ hw ↦ ⟨1, ⟨E, hEnorm.le, by rw [hPE, hEnorm]⟩, hw⟩⟩
  have hCE := hC E; rw [hPE] at hCE
  exact (le_mul_iff_one_le_left (by linarith : 0 < ‖E‖)).mp hCE
end FrobeniusOrthogonalityAndNorms

section SpectralNormCounterexampleAndSharpBound
open scoped Matrix.Norms.L2Operator
/-- Unitary $2 \times 2$ matrix $U = \frac{1}{5}\begin{pmatrix} 3 & 4 \\ 4 & -3 \end{pmatrix}$
witnessing $\|P_+(U)\|_{\mathrm{op}} > 1$. -/
def erratum2UnitaryWitness : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![(3 / 5 : ℂ), 4 / 5], ![4 / 5, -3 / 5]]
/-- Unfolding identity for `erratum2UnitaryWitness`. -/
theorem erratum2UnitaryWitness_def :
    erratum2UnitaryWitness = Matrix.of ![![(3 / 5 : ℂ), 4 / 5], ![4 / 5, -3 / 5]] := by rfl
/-- `erratum2UnitaryWitness` is unitary and has spectral operator norm $1$. -/
theorem erratum2UnitaryWitness_unitary_and_norm :
    erratum2UnitaryWitness ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧ ‖erratum2UnitaryWitness‖ = 1 := by
  have hU : erratum2UnitaryWitness ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [erratum2UnitaryWitness_def, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply,
        map_ofNat] <;> norm_num
  exact ⟨hU, Matrix.l2_opNorm_unitary_eq_one ⟨erratum2UnitaryWitness, hU⟩⟩
/-- On $M_2(\mathbb{C})$ under the spectral operator norm, $\|P_+(U)\|_{\mathrm{op}} > 27/25 > 1$
and $\|P_+\|_{\mathrm{op}} > 1$. -/
theorem one_lt_l2_opNorm_upperTriMatrixProj_fin_two :
    (27 / 25 : ℝ) < ‖upperTriMatrixProj (Fin 2) ℂ erratum2UnitaryWitness‖ ∧
      1 < ‖(upperTriMatrixProj (Fin 2) ℂ).toContinuousLinearMap‖ := by
  let M := upperTriMatrixProj (Fin 2) ℂ erratum2UnitaryWitness
  let v : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![(1 : ℂ), 2]
  have hv_sq : ‖v‖ ^ 2 = 5 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [v, Fin.sum_univ_two]; norm_num
  have hMv_sq : ‖(EuclideanSpace.equiv (Fin 2) ℂ).symm (M *ᵥ v)‖ ^ 2 = 157 / 25 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [M, v, erratum2UnitaryWitness_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; norm_num
  have hmul := M.l2_opNorm_mulVec v
  have hmul_sq : ‖(EuclideanSpace.equiv (Fin 2) ℂ).symm (M *ᵥ v)‖ ^ 2 ≤ ‖M‖ ^ 2 * ‖v‖ ^ 2 := by
    nlinarith [norm_nonneg ((EuclideanSpace.equiv (Fin 2) ℂ).symm (M *ᵥ v)),
      mul_nonneg (norm_nonneg M) (norm_nonneg v)]
  rw [hMv_sq, hv_sq] at hmul_sq
  have hM_gt : (27 / 25 : ℝ) < ‖M‖ := by nlinarith [norm_nonneg M]
  have hop_le : ‖M‖ ≤ ‖(upperTriMatrixProj (Fin 2) ℂ).toContinuousLinearMap‖ := by
    simpa [M, erratum2UnitaryWitness_unitary_and_norm.2] using
      (upperTriMatrixProj (Fin 2) ℂ).toContinuousLinearMap.le_opNorm erratum2UnitaryWitness
  exact ⟨hM_gt, by linarith⟩
private lemma l2_opNorm_le_frobenius_local {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) :
    ‖A‖ ≤ @Norm.norm (Matrix n n ℂ)
      (Matrix.frobeniusNormedAddCommGroup (m := n) (n := n) (α := ℂ)).toNorm A := by
  let frobN : ℝ := @Norm.norm (Matrix n n ℂ)
    (Matrix.frobeniusNormedAddCommGroup (m := n) (n := n) (α := ℂ)).toNorm A
  have hfrob_nonneg : 0 ≤ frobN := @norm_nonneg (Matrix n n ℂ)
    (Matrix.frobeniusSeminormedAddCommGroup (m := n) (n := n) (α := ℂ)).toSeminormedAddGroup A
  have hfrob_sq : frobN ^ 2 = ∑ i : n, ∑ j : n, ‖A i j‖ ^ 2 := by
    open scoped Matrix.Norms.Frobenius in
    simpa only [Complex.normSq_eq_norm_sq] using Matrix.frobenius_norm_sq_eq_sum_normSq A
  rw [Matrix.l2_opNorm_def]; refine ContinuousLinearMap.opNorm_le_bound _ hfrob_nonneg fun v ↦ ?_
  rw [LinearEquiv.trans_apply, LinearMap.coe_toContinuousLinearMap']
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hfrob_nonneg (norm_nonneg v))).mp ?_
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, hfrob_sq, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have h1 : ‖(A.toEuclideanLin v) i‖ ≤ ∑ j : n, ‖A i j‖ * ‖v j‖ := by
    simpa [Matrix.toEuclideanLin, Matrix.mulVec, dotProduct] using
      (norm_sum_le Finset.univ fun j : n ↦ A i j * v j).trans_eq
        (Finset.sum_congr rfl fun j _ ↦ norm_mul (A i j) (v j))
  exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans
    (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ ‖A i j‖) (fun j ↦ ‖v j‖))
/-- Sharp general spectral operator norm bounds for $P_+$ on $M_n(\mathbb{C})$ ($n$ nonempty):
$1 \le \|P_+\|_{\mathrm{op}} \le \sqrt{|n|}$. -/
theorem l2_opNorm_upperTriMatrixProj_bounds {n : Type*} [Fintype n] [LinearOrder n] [Nonempty n] :
    1 ≤ ‖(upperTriMatrixProj n ℂ).toContinuousLinearMap‖ ∧
      ‖(upperTriMatrixProj n ℂ).toContinuousLinearMap‖ ≤ Real.sqrt (Fintype.card n) := by
  refine ⟨?_, ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun X ↦ ?_⟩
  · obtain ⟨i₀⟩ := ‹Nonempty n›; let E : Matrix n n ℂ := Matrix.single i₀ i₀ 1
    have hEpos : 0 < ‖E‖ :=
      lt_of_lt_of_le zero_lt_one (by simpa [E] using Matrix.norm_apply_le_l2_opNorm E i₀ i₀)
    have hle := (upperTriMatrixProj n ℂ).toContinuousLinearMap.le_opNorm E
    change ‖upperTriMatrixProj n ℂ E‖ ≤ _ * ‖E‖ at hle
    rw [upperTriMatrixProj_single_diag i₀] at hle; exact (le_mul_iff_one_le_left hEpos).mp hle
  · exact (l2_opNorm_le_frobenius_local (upperTriMatrixProj n ℂ X)).trans
      ((frobenius_norm_upperTriMatrixProj_le X).trans
        (Matrix.frobenius_norm_le_sqrt_card_mul_l2_opNorm X))
end SpectralNormCounterexampleAndSharpBound

end Papers.arxiv_2605_08126
