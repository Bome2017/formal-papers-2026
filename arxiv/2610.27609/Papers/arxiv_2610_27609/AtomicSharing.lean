module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Wilton Kim, Van Long Phuoc Pham, Stanislav Kruglik, Han Mao Kiah,
"Big Secrets Small Shares: Revisiting Secure Multi-Party Computation",
arXiv:2610.27609 (v1), https://arxiv.org/abs/2610.27609.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Vandermonde
public import Papers.arxiv_2610_27609.Defs

/-!
# Atomic Sharing and Atomic Mask Insufficiency (`arXiv:2610.27609`)

Formalization of Sections II.B and III.A of Wilton Kim, Van Long Phuoc Pham, Stanislav Kruglik,
and Han Mao Kiah, *Big Secrets Small Shares: Revisiting Secure Multi-Party Computation*
(`arXiv:2610.27609v1`, `itw_bsss.tex`, lines 95–113 and 162–168):

1. **Section II.B — Definition 1 ($d$-atomic sharing, Eq. 3), correctness, privacy & product
   (Eq. 4)**: $d$-atomic polynomial $f_a(X) = \tilde{a}(X) + X^{2e-1} z_a(X)$, vanishing gap
   coefficients in degrees $e, \dots, 2e - 2$, $(d + 1)$-correctness via Lagrange interpolation,
   $(d - 2e + 2)$-privacy via invertibility of the diagonal-Vandermonde noise evaluation matrix
   (both exact fibre cardinalities and `PMF` uniformity), $\mathbb{B}$-linearity, and the product
   expansion identity (Eq. 4).
2. **Section III.A — Why an atomic mask is insufficient (Eq. 5)**: unmasked gap coefficients and
   explicit $e = 2$ low-degree expansion exposing $a_1 b_1 X^2$.
-/

public section

namespace Papers.arxiv_2610_27609

open Polynomial Finset
open scoped Matrix Papers.arxiv_2610_27609

/-! ### 1. Section II.B — Definition 1 ($d$-Atomic Sharing), Decoding & Product (Eqs. 3–4) -/

section AtomicSharingCommRing
variable {B : Type*} [CommRing B]

/-- The $d$-atomic sharing polynomial $f_a(X) = \tilde{a}(X) + X^{2e-1} z(X)$ (Definition 1,
Eq. 3). -/
noncomputable def atomicPoly (F : Polynomial B) (e : ℕ) (a : AdjoinRoot F) (z : Polynomial B) :
    Polynomial B :=
  polyRep F a + Polynomial.X ^ (2 * e - 1) * z

lemma atomicPoly_def (F : Polynomial B) (e : ℕ) (a : AdjoinRoot F) (z : Polynomial B) :
    atomicPoly F e a z = polyRep F a + Polynomial.X ^ (2 * e - 1) * z := by rfl

/-- The $d$-atomic share vector $[a; d] = (f_a(\alpha_i))_{i=1}^n \in B^n$ (Definition 1). -/
noncomputable def atomicShare {n : ℕ} (F : Polynomial B) (e : ℕ) (α : Fin n → B)
    (a : AdjoinRoot F) (z : Polynomial B) (i : Fin n) : B :=
  (atomicPoly F e a z).eval (α i)

lemma atomicShare_def {n : ℕ} (F : Polynomial B) (e : ℕ) (α : Fin n → B)
    (a : AdjoinRoot F) (z : Polynomial B) :
    atomicShare F e α a z = fun i ↦ (atomicPoly F e a z).eval (α i) := by rfl

@[simp, grind =] lemma atomicShare_apply {n : ℕ} (F : Polynomial B) (e : ℕ) (α : Fin n → B)
    (a : AdjoinRoot F) (z : Polynomial B) (i : Fin n) :
    atomicShare F e α a z i = (atomicPoly F e a z).eval (α i) := by rfl

@[simp, grind =] lemma atomicPoly_zero (F : Polynomial B) (e : ℕ) : atomicPoly F e 0 0 = 0 := by
  simp [atomicPoly]

@[simp, grind =] lemma atomicPoly_add (F : Polynomial B) (e : ℕ) (a b : AdjoinRoot F)
    (z_a z_b : Polynomial B) :
    atomicPoly F e (a + b) (z_a + z_b) = atomicPoly F e a z_a + atomicPoly F e b z_b := by
  simp only [atomicPoly, polyRep_add]; ring

@[simp, grind =] lemma atomicPoly_neg (F : Polynomial B) (e : ℕ) (a : AdjoinRoot F)
    (z : Polynomial B) : atomicPoly F e (-a) (-z) = -atomicPoly F e a z := by
  simp only [atomicPoly, polyRep_neg]; ring

@[simp, grind =] lemma atomicPoly_sub (F : Polynomial B) (e : ℕ) (a b : AdjoinRoot F)
    (z_a z_b : Polynomial B) :
    atomicPoly F e (a - b) (z_a - z_b) = atomicPoly F e a z_a - atomicPoly F e b z_b := by
  simp only [atomicPoly, polyRep_sub]; ring

@[simp, grind =] lemma atomicPoly_smul (F : Polynomial B) (e : ℕ) (c : B) (a : AdjoinRoot F)
    (z : Polynomial B) : atomicPoly F e (c • a) (c • z) = c • atomicPoly F e a z := by
  simp only [atomicPoly, polyRep_smul, smul_add, mul_smul_comm]

@[grind =] lemma atomicShare_zero {n : ℕ} (F : Polynomial B) (e : ℕ) (α : Fin n → B)
    (i : Fin n) : atomicShare F e α 0 0 i = 0 := by simp [atomicShare]

@[grind =] lemma atomicShare_add {n : ℕ} (F : Polynomial B) (e : ℕ) (α : Fin n → B)
    (a b : AdjoinRoot F) (z_a z_b : Polynomial B) (i : Fin n) :
    atomicShare F e α (a + b) (z_a + z_b) i =
      atomicShare F e α a z_a i + atomicShare F e α b z_b i := by
  simp [atomicShare, atomicPoly_add]

@[grind =] lemma atomicShare_sub {n : ℕ} (F : Polynomial B) (e : ℕ) (α : Fin n → B)
    (a b : AdjoinRoot F) (z_a z_b : Polynomial B) (i : Fin n) :
    atomicShare F e α (a - b) (z_a - z_b) i =
      atomicShare F e α a z_a i - atomicShare F e α b z_b i := by
  simp [atomicShare, atomicPoly_sub]

@[grind =] lemma atomicShare_smul {n : ℕ} (F : Polynomial B) (e : ℕ) (α : Fin n → B)
    (c : B) (a : AdjoinRoot F) (z : Polynomial B) (i : Fin n) :
    atomicShare F e α (c • a) (c • z) i = c * atomicShare F e α a z i := by
  simp [atomicShare, atomicPoly_smul]

/-- For $k < 2e - 1$, the $k$-th coefficient of $f_a(X)$ equals that of $\tilde{a}(X)$. -/
lemma atomicPoly_coeff_of_lt (F : Polynomial B) (e : ℕ) (a : AdjoinRoot F) (z : Polynomial B)
    {k : ℕ} (hk : k < 2 * e - 1) :
    (atomicPoly F e a z).coeff k = (polyRep F a).coeff k := by
  rw [atomicPoly, Polynomial.coeff_add, Polynomial.coeff_X_pow_mul',
    ite_eq_right_iff.mpr fun h ↦ (not_le_of_gt hk h).elim, add_zero]

/-- Low-degree coefficients of $f_a(X)$ ($k < e$, $e \ge 1$) coincide with $\tilde{a}(X)$. -/
lemma atomicPoly_coeff_low (F : Polynomial B) {e : ℕ} (he : 1 ≤ e) (a : AdjoinRoot F)
    (z : Polynomial B) {k : ℕ} (hk : k < e) :
    (atomicPoly F e a z).coeff k = (polyRep F a).coeff k :=
  atomicPoly_coeff_of_lt F e a z (by omega)

/-- Extracts the polynomial formed by the first $m$ coefficients of $p \in B[X]$ ($p \bmod X^m$). -/
noncomputable def extractLowCoeffs (m : ℕ) (p : Polynomial B) : Polynomial B :=
  p %ₘ Polynomial.X ^ m

lemma extractLowCoeffs_def (m : ℕ) (p : Polynomial B) :
    extractLowCoeffs m p = p %ₘ Polynomial.X ^ m := by rfl

@[simp, grind =] lemma extractLowCoeffs_zero (m : ℕ) :
    extractLowCoeffs m (0 : Polynomial B) = 0 := by simp [extractLowCoeffs]

@[simp, grind =] lemma extractLowCoeffs_add (m : ℕ) (p q : Polynomial B) :
    extractLowCoeffs m (p + q) = extractLowCoeffs m p + extractLowCoeffs m q :=
  Polynomial.add_modByMonic p q

@[simp, grind =] lemma extractLowCoeffs_sub (m : ℕ) (p q : Polynomial B) :
    extractLowCoeffs m (p - q) = extractLowCoeffs m p - extractLowCoeffs m q :=
  Polynomial.sub_modByMonic p q _

@[simp, grind =] lemma extractLowCoeffs_smul (m : ℕ) (c : B) (p : Polynomial B) :
    extractLowCoeffs m (c • p) = c • extractLowCoeffs m p :=
  Polynomial.smul_modByMonic c p

@[simp, grind =] lemma extractLowCoeffs_X_pow_mul (m : ℕ) (z : Polynomial B) :
    extractLowCoeffs m (Polynomial.X ^ m * z) = 0 :=
  Polynomial.self_mul_modByMonic (Polynomial.monic_X_pow m)

/-- The polynomial decoding map $\mathrm{Dec}(p) = (p \bmod X^{2e-1}) \bmod F(X)$. -/
noncomputable def decodePoly (F : Polynomial B) (e : ℕ) (p : Polynomial B) : AdjoinRoot F :=
  AdjoinRoot.mk F (p %ₘ Polynomial.X ^ (2 * e - 1))

lemma decodePoly_def (F : Polynomial B) (e : ℕ) (p : Polynomial B) :
    decodePoly F e p = AdjoinRoot.mk F (p %ₘ Polynomial.X ^ (2 * e - 1)) := by rfl

lemma decodePoly_eq_mk_extractLowCoeffs (F : Polynomial B) (e : ℕ) (p : Polynomial B) :
    decodePoly F e p = AdjoinRoot.mk F (extractLowCoeffs (2 * e - 1) p) := by rfl

@[simp, grind =] lemma decodePoly_zero (F : Polynomial B) (e : ℕ) : decodePoly F e 0 = 0 := by
  simp [decodePoly]

@[simp, grind =] lemma decodePoly_add (F : Polynomial B) (e : ℕ) (p q : Polynomial B) :
    decodePoly F e (p + q) = decodePoly F e p + decodePoly F e q := by
  simp [decodePoly, Polynomial.add_modByMonic]

@[simp, grind =] lemma decodePoly_neg (F : Polynomial B) (e : ℕ) (p : Polynomial B) :
    decodePoly F e (-p) = -decodePoly F e p := by
  simp [decodePoly, Polynomial.neg_modByMonic]

@[simp, grind =] lemma decodePoly_sub (F : Polynomial B) (e : ℕ) (p q : Polynomial B) :
    decodePoly F e (p - q) = decodePoly F e p - decodePoly F e q := by
  simp [decodePoly, Polynomial.sub_modByMonic]

@[simp, grind =] lemma decodePoly_smul (F : Polynomial B) (e : ℕ) (c : B) (p : Polynomial B) :
    decodePoly F e (c • p) = c • decodePoly F e p := by
  rw [decodePoly, Polynomial.smul_modByMonic, ← AdjoinRoot.smul_mk]; rfl

/-- The $B$-linear decoding map $\mathrm{Dec} : B[X] \toₗ[B] \mathrm{AdjoinRoot}\; F$. -/
noncomputable def decodePolyLinearMap (F : Polynomial B) (e : ℕ) :
    Polynomial B →ₗ[B] AdjoinRoot F where
  toFun := decodePoly F e
  map_add' := decodePoly_add F e
  map_smul' := decodePoly_smul F e

@[simp, grind =] lemma decodePolyLinearMap_apply (F : Polynomial B) (e : ℕ) (p : Polynomial B) :
    decodePolyLinearMap F e p = decodePoly F e p := by rfl

@[simp, grind =] lemma decodePoly_X_pow_mul (F : Polynomial B) (e : ℕ) (z : Polynomial B) :
    decodePoly F e (Polynomial.X ^ (2 * e - 1) * z) = 0 := by
  simp [decodePoly, Polynomial.self_mul_modByMonic (Polynomial.monic_X_pow (2 * e - 1))]

/-- High-degree polynomial $h(X)$ in $f_a(X) f_b(X) = \tilde{a}(X)\tilde{b}(X) + X^{2e-1} h(X)$
(Eq. 4). -/
noncomputable def atomicProductNoise (F : Polynomial B) (e : ℕ) (a b : AdjoinRoot F)
    (z_a z_b : Polynomial B) : Polynomial B :=
  polyRep F a * z_b + polyRep F b * z_a + Polynomial.X ^ (2 * e - 1) * (z_a * z_b)

lemma atomicProductNoise_def (F : Polynomial B) (e : ℕ) (a b : AdjoinRoot F)
    (z_a z_b : Polynomial B) :
    atomicProductNoise F e a b z_a z_b =
      polyRep F a * z_b + polyRep F b * z_a + Polynomial.X ^ (2 * e - 1) * (z_a * z_b) := by rfl

/-- Product identity for atomic sharing polynomials (Eq. 4). -/
theorem atomicPoly_mul (F : Polynomial B) (e : ℕ) (a b : AdjoinRoot F)
    (z_a z_b : Polynomial B) :
    atomicPoly F e a z_a * atomicPoly F e b z_b =
      polyRep F a * polyRep F b +
        Polynomial.X ^ (2 * e - 1) * atomicProductNoise F e a b z_a z_b := by
  simp only [atomicPoly, atomicProductNoise]; ring

end AtomicSharingCommRing

section AtomicSharingNontrivial
variable {B : Type*} [CommRing B] [Nontrivial B]

/-- Bounding the degree of a monic quotient `p /ₘ q`. -/
lemma divByMonic_mem_degreeLT {p q : Polynomial B} {k m : ℕ} (hq : q.Monic)
    (hq_deg : q.natDegree = k) (hp : p.degree < (k + m : ℕ)) :
    p /ₘ q ∈ Polynomial.degreeLT B m := by
  rw [Polynomial.mem_degreeLT]
  by_cases hdiv : p /ₘ q = 0
  · simp [hdiv]
  · have hp0 : p ≠ 0 := by rintro rfl; exact hdiv (by simp)
    have hge : ¬ p.degree < q.degree := mt (Polynomial.divByMonic_eq_zero_iff hq).mpr hdiv
    rw [Polynomial.degree_eq_natDegree hp0] at hge hp
    rw [Polynomial.degree_eq_natDegree hq.ne_zero, hq_deg] at hge
    have hge' : k ≤ p.natDegree := by exact_mod_cast not_lt.mp hge
    have hp' : p.natDegree < k + m := by exact_mod_cast hp
    rw [Polynomial.degree_eq_natDegree hdiv, Polynomial.natDegree_divByMonic p hq, hq_deg]
    exact_mod_cast (by omega : p.natDegree - k < m)

/-- All gap coefficients of $f_a(X)$ in degrees $e, \dots, 2e - 2$ (for $e \ge 1$) vanish. -/
theorem atomicPoly_coeff_gap_zero {F : Polynomial B} {e : ℕ} (hF : F.Monic)
    (hF_deg : F.natDegree = e) (he : 1 ≤ e) (a : AdjoinRoot F) (z : Polynomial B) {k : ℕ}
    (hk_ge : e ≤ k) (hk_le : k ≤ 2 * e - 2) :
    (atomicPoly F e a z).coeff k = 0 := by
  rw [atomicPoly_coeff_of_lt F e a z (by omega)]
  exact polyRep_coeff_eq_zero hF hF_deg a hk_ge

/-- Degree bound for $d$-atomic sharing (Eq. 3): $f_a(X) \in B[X]_{< d + 1}$. -/
theorem atomicPoly_mem_degreeLT {F : Polynomial B} {e d : ℕ} (hF : F.Monic)
    (hF_deg : F.natDegree = e) (hd : 2 * e - 1 ≤ d) (a : AdjoinRoot F) {z : Polynomial B}
    (hz : z ∈ Polynomial.degreeLT B (d - (2 * e - 1) + 1)) :
    atomicPoly F e a z ∈ Polynomial.degreeLT B (d + 1) := by
  refine Submodule.add_mem _
    (Polynomial.degreeLT_mono (by omega) (polyRep_mem_degreeLT hF hF_deg a)) ?_
  rw [Polynomial.mem_degreeLT] at hz ⊢
  refine (Polynomial.degree_mul_le _ _).trans_lt ?_
  rw [Polynomial.degree_X_pow]
  have hcast : ((2 * e - 1 : ℕ) : WithBot ℕ) + ((d - (2 * e - 1) + 1 : ℕ) : WithBot ℕ) =
      ((d + 1 : ℕ) : WithBot ℕ) := by
    exact_mod_cast (by omega : (2 * e - 1) + (d - (2 * e - 1) + 1) = d + 1)
  rw [← hcast]; exact WithBot.add_lt_add_left WithBot.coe_ne_bot hz

theorem atomicPoly_mem_degreeLE {F : Polynomial B} {e d : ℕ} (hF : F.Monic)
    (hF_deg : F.natDegree = e) (hd : 2 * e - 1 ≤ d) (a : AdjoinRoot F) {z : Polynomial B}
    (hz : z ∈ Polynomial.degreeLE B (d - (2 * e - 1))) :
    atomicPoly F e a z ∈ Polynomial.degreeLE B d := by
  rw [← Polynomial.degreeLT_succ_eq_degreeLE] at hz ⊢
  exact atomicPoly_mem_degreeLT hF hF_deg hd a hz

theorem atomicPoly_degree_lt {F : Polynomial B} {e d : ℕ} (hF : F.Monic)
    (hF_deg : F.natDegree = e) (hd : 2 * e - 1 ≤ d) (a : AdjoinRoot F) {z : Polynomial B}
    (hz : z ∈ Polynomial.degreeLT B (d - (2 * e - 1) + 1)) :
    (atomicPoly F e a z).degree < (d + 1 : ℕ) :=
  Polynomial.mem_degreeLT.mp (atomicPoly_mem_degreeLT hF hF_deg hd a hz)

theorem atomicPoly_natDegree_le {F : Polynomial B} {e d : ℕ} (hF : F.Monic)
    (hF_deg : F.natDegree = e) (hd : 2 * e - 1 ≤ d) (a : AdjoinRoot F) {z : Polynomial B}
    (hz : z.natDegree ≤ d - (2 * e - 1)) :
    (atomicPoly F e a z).natDegree ≤ d := by
  rw [atomicPoly]
  refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
  · have hrep := natDegree_polyRep_le hF hF_deg a; omega
  · refine Polynomial.natDegree_mul_le.trans ?_
    rw [Polynomial.natDegree_X_pow]; omega

lemma extractLowCoeffs_of_degree_lt {m : ℕ} {p : Polynomial B} (hp : p.degree < m) :
    extractLowCoeffs m p = p := by
  rw [extractLowCoeffs, Polynomial.modByMonic_eq_self_iff (Polynomial.monic_X_pow m),
    Polynomial.degree_X_pow]
  exact hp

@[simp, grind =] lemma coeff_extractLowCoeffs (m : ℕ) (p : Polynomial B) (k : ℕ) :
    (extractLowCoeffs m p).coeff k = if k < m then p.coeff k else 0 := by
  have hdiv := Polynomial.modByMonic_add_div p (Polynomial.X ^ m)
  have hdeg : (p %ₘ Polynomial.X ^ m).degree < (m : ℕ) := by
    simpa [Polynomial.degree_X_pow] using
      Polynomial.degree_modByMonic_lt p (Polynomial.monic_X_pow m)
  split_ifs with hk
  · have hcoeff := congr_arg (fun q : Polynomial B ↦ q.coeff k) hdiv
    rw [Polynomial.coeff_add, Polynomial.coeff_X_pow_mul',
      ite_eq_right_iff.mpr fun h ↦ (not_le_of_gt hk h).elim, add_zero] at hcoeff
    exact hcoeff
  · exact Polynomial.coeff_eq_zero_of_degree_lt
      (hdeg.trans_le (by exact_mod_cast not_lt.mp hk))

/-- Explicit sum formula $\sum_{j=0}^{m-1} p_j X^j$ for `extractLowCoeffs m p`. -/
theorem extractLowCoeffs_eq_sum (m : ℕ) (p : Polynomial B) :
    extractLowCoeffs m p =
      ∑ j ∈ Finset.range m, Polynomial.C (p.coeff j) * Polynomial.X ^ j := by
  ext k; rw [coeff_extractLowCoeffs, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_range]

/-- Extracting the first $e$ coefficients of `atomicPoly F e a z` recovers `polyRep F a`. -/
@[simp, grind =] theorem extractLowCoeffs_atomicPoly {F : Polynomial B} {e : ℕ} (hF : F.Monic)
    (hF_deg : F.natDegree = e) (he : 1 ≤ e) (a : AdjoinRoot F) (z : Polynomial B) :
    extractLowCoeffs e (atomicPoly F e a z) = polyRep F a := by
  ext k; rw [coeff_extractLowCoeffs]
  split_ifs with hk
  · exact atomicPoly_coeff_low F he a z hk
  · exact (polyRep_coeff_eq_zero hF hF_deg a (not_lt.mp hk)).symm

@[simp, grind =] theorem extractLowCoeffs_two_mul_sub_one_atomicPoly {F : Polynomial B} {e : ℕ}
    (hF : F.Monic) (hF_deg : F.natDegree = e) (he : 1 ≤ e) (a : AdjoinRoot F) (z : Polynomial B) :
    extractLowCoeffs (2 * e - 1) (atomicPoly F e a z) = polyRep F a := by
  rw [atomicPoly, extractLowCoeffs_add, extractLowCoeffs_X_pow_mul, add_zero]
  refine extractLowCoeffs_of_degree_lt ((degree_polyRep_lt hF hF_deg a).trans_le ?_)
  exact_mod_cast (by omega : e ≤ 2 * e - 1)

lemma decodePoly_of_degree_lt (F : Polynomial B) (e : ℕ) {p : Polynomial B}
    (hp : p.degree < (2 * e - 1 : ℕ)) : decodePoly F e p = AdjoinRoot.mk F p := by
  rw [decodePoly_eq_mk_extractLowCoeffs, extractLowCoeffs_of_degree_lt hp]

/-- Decoding `atomicPoly F e a z` recovers the secret $a \in \mathrm{AdjoinRoot}\; F$. -/
@[simp, grind =] theorem decodePoly_atomicPoly {F : Polynomial B} {e : ℕ} (hF : F.Monic)
    (hF_deg : F.natDegree = e) (he : 1 ≤ e) (a : AdjoinRoot F) (z : Polynomial B) :
    decodePoly F e (atomicPoly F e a z) = a := by
  rw [decodePoly_eq_mk_extractLowCoeffs,
    extractLowCoeffs_two_mul_sub_one_atomicPoly hF hF_deg he a z, mk_polyRep hF]

/-- The unreduced product $\tilde{a}(X)\tilde{b}(X)$ has `natDegree` at most $2e - 2$ (Eq. 4). -/
lemma natDegree_polyRep_mul_le {F : Polynomial B} {e : ℕ} (hF : F.Monic)
    (hF_deg : F.natDegree = e) (a b : AdjoinRoot F) :
    (polyRep F a * polyRep F b).natDegree ≤ 2 * e - 2 := by
  refine Polynomial.natDegree_mul_le.trans ?_
  have ha := natDegree_polyRep_le hF hF_deg a
  have hb := natDegree_polyRep_le hF hF_deg b
  omega

lemma degree_polyRep_mul_lt {F : Polynomial B} {e : ℕ} (hF : F.Monic)
    (hF_deg : F.natDegree = e) (he : 1 ≤ e) (a b : AdjoinRoot F) :
    (polyRep F a * polyRep F b).degree < (2 * e - 1 : ℕ) := by
  refine Polynomial.degree_le_natDegree.trans_lt ?_
  have hle := natDegree_polyRep_mul_le hF hF_deg a b
  exact_mod_cast (by omega : (polyRep F a * polyRep F b).natDegree < 2 * e - 1)

lemma polyRep_mul_mem_degreeLT {F : Polynomial B} {e : ℕ} (hF : F.Monic)
    (hF_deg : F.natDegree = e) (he : 1 ≤ e) (a b : AdjoinRoot F) :
    polyRep F a * polyRep F b ∈ Polynomial.degreeLT B (2 * e - 1) :=
  Polynomial.mem_degreeLT.mpr (degree_polyRep_mul_lt hF hF_deg he a b)

/-- The product of two $d$-atomic polynomials has `natDegree` at most $2d$ (Eq. 4). -/
lemma natDegree_atomicPoly_mul_le {F : Polynomial B} {e d : ℕ} (hF : F.Monic)
    (hF_deg : F.natDegree = e) (hd : 2 * e - 1 ≤ d) (a b : AdjoinRoot F)
    {z_a z_b : Polynomial B} (hza : z_a.natDegree ≤ d - (2 * e - 1))
    (hzb : z_b.natDegree ≤ d - (2 * e - 1)) :
    (atomicPoly F e a z_a * atomicPoly F e b z_b).natDegree ≤ 2 * d := by
  refine Polynomial.natDegree_mul_le.trans ?_
  have ha := atomicPoly_natDegree_le hF hF_deg hd a hza
  have hb := atomicPoly_natDegree_le hF hF_deg hd b hzb
  omega

lemma atomicPoly_mul_mem_degreeLT {F : Polynomial B} {e d : ℕ} (hF : F.Monic)
    (hF_deg : F.natDegree = e) (hd : 2 * e - 1 ≤ d) (a b : AdjoinRoot F) {z_a z_b : Polynomial B}
    (hza : z_a ∈ Polynomial.degreeLT B (d - (2 * e - 1) + 1))
    (hzb : z_b ∈ Polynomial.degreeLT B (d - (2 * e - 1) + 1)) :
    atomicPoly F e a z_a * atomicPoly F e b z_b ∈ Polynomial.degreeLT B (2 * d + 1) := by
  rw [Polynomial.degreeLT_succ_eq_degreeLE] at hza hzb ⊢
  rw [Polynomial.mem_degreeLE]
  have ha := Polynomial.mem_degreeLE.mp (atomicPoly_mem_degreeLE hF hF_deg hd a hza)
  have hb := Polynomial.mem_degreeLE.mp (atomicPoly_mem_degreeLE hF hF_deg hd b hzb)
  refine (Polynomial.degree_mul_le _ _).trans ?_
  have hcast : ((d : ℕ) : WithBot ℕ) + ((d : ℕ) : WithBot ℕ) = ((2 * d : ℕ) : WithBot ℕ) := by
    exact_mod_cast (by omega : d + d = 2 * d)
  rw [← hcast]; exact add_le_add ha hb

/-- Decoding the unreduced product $f_a(X) f_b(X)$ recovers $a \cdot b$. -/
@[simp, grind =] theorem decodePoly_atomicPoly_mul {F : Polynomial B} {e : ℕ} (hF : F.Monic)
    (hF_deg : F.natDegree = e) (he : 1 ≤ e) (a b : AdjoinRoot F) (z_a z_b : Polynomial B) :
    decodePoly F e (atomicPoly F e a z_a * atomicPoly F e b z_b) = a * b := by
  rw [atomicPoly_mul, decodePoly_add, decodePoly_X_pow_mul, add_zero,
    decodePoly_of_degree_lt F e (degree_polyRep_mul_lt hF hF_deg he a b), map_mul,
    mk_polyRep hF, mk_polyRep hF]

end AtomicSharingNontrivial

/-! ### 2. $(d + 1)$-Correctness and $(d - 2e + 2)$-Privacy of $d$-Atomic Sharing -/

section AtomicSharingField
variable {B : Type*} [Field B]

/-- Lagrange interpolation of a $d$-atomic share vector over $|S| \ge d + 1$ shares recovers
$f_a(X)$. -/
theorem interpolate_atomicShare_eq_atomicPoly {n : ℕ} {F : Polynomial B} {e d : ℕ}
    (hF : F.Monic) (hF_deg : F.natDegree = e) (hd : 2 * e - 1 ≤ d)
    {S : Finset (Fin n)} (hS : d + 1 ≤ S.card) {α : Fin n → B} (hα : Set.InjOn α S)
    (a : AdjoinRoot F) {z : Polynomial B}
    (hz : z ∈ Polynomial.degreeLT B (d - (2 * e - 1) + 1)) :
    Lagrange.interpolate S α (atomicShare F e α a z) = atomicPoly F e a z := by
  symm
  refine Lagrange.eq_interpolate hα ((atomicPoly_degree_lt hF hF_deg hd a hz).trans_le ?_)
  exact_mod_cast hS

/-- Atomic secret reconstruction from a subset $S \subseteq \mathrm{Fin}\; n$ of shares
(Definition 1). -/
noncomputable def reconstructAtomic {n : ℕ} (F : Polynomial B) (e : ℕ) (S : Finset (Fin n))
    (α : Fin n → B) (y : Fin n → B) : AdjoinRoot F :=
  AdjoinRoot.mk F (extractLowCoeffs e (Lagrange.interpolate S α y))

lemma reconstructAtomic_def {n : ℕ} (F : Polynomial B) (e : ℕ) (S : Finset (Fin n))
    (α : Fin n → B) (y : Fin n → B) :
    reconstructAtomic F e S α y =
      AdjoinRoot.mk F (extractLowCoeffs e (Lagrange.interpolate S α y)) := by rfl

/-- $(d + 1)$-correctness of $d$-atomic sharing (Definition 1). -/
theorem reconstructAtomic_eq {n : ℕ} {F : Polynomial B} {e d : ℕ}
    (hF : F.Monic) (hF_deg : F.natDegree = e) (he : 1 ≤ e) (hd : 2 * e - 1 ≤ d)
    {S : Finset (Fin n)} (hS : d + 1 ≤ S.card) {α : Fin n → B} (hα : Set.InjOn α S)
    (a : AdjoinRoot F) {z : Polynomial B}
    (hz : z ∈ Polynomial.degreeLT B (d - (2 * e - 1) + 1)) :
    reconstructAtomic F e S α (atomicShare F e α a z) = a := by
  rw [reconstructAtomic, interpolate_atomicShare_eq_atomicPoly hF hF_deg hd hS hα a hz,
    extractLowCoeffs_atomicPoly hF hF_deg he a z, mk_polyRep hF]

/-- The $t \times t$ noise evaluation matrix
$\mathrm{diag}(\beta_0^{2e-1}, \dots, \beta_{t-1}^{2e-1}) \cdot (\beta_i^j)_{i,j}$. -/
def noiseEvalMatrix {t : ℕ} (e : ℕ) (β : Fin t → B) : Matrix (Fin t) (Fin t) B :=
  Matrix.diagonal (fun i ↦ β i ^ (2 * e - 1)) * Matrix.vandermonde β

lemma noiseEvalMatrix_def {t : ℕ} (e : ℕ) (β : Fin t → B) :
    noiseEvalMatrix e β =
      Matrix.diagonal (fun i ↦ β i ^ (2 * e - 1)) * Matrix.vandermonde β := by rfl

@[simp, grind =] lemma noiseEvalMatrix_apply {t : ℕ} (e : ℕ) (β : Fin t → B) (i j : Fin t) :
    noiseEvalMatrix e β i j = β i ^ (2 * e - 1) * β i ^ (j : ℕ) := by
  rw [noiseEvalMatrix, Matrix.mul_apply, Fintype.sum_eq_single i]
  · simp [Matrix.diagonal_apply_eq]
  · intro k hki; simp [Matrix.diagonal_apply_ne _ hki.symm]

/-- Evaluating $X^{2e-1} z(X)$ at $\beta$ equals multiplying the coefficients of $z$ by
`noiseEvalMatrix e β`. -/
theorem eval_X_pow_mul_eq_noiseEvalMatrix_mulVec {t : ℕ} (e : ℕ) (β : Fin t → B)
    (z : Polynomial.degreeLT B t) (i : Fin t) :
    (Polynomial.X ^ (2 * e - 1) * z.1).eval (β i) =
      (noiseEvalMatrix e β *ᵥ Polynomial.degreeLTEquiv B t z) i := by
  rw [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_eq_sum_degreeLTEquiv z.2 (β i), Matrix.mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [noiseEvalMatrix_apply]; ring

/-- Determinant factorization of `noiseEvalMatrix e β`. -/
theorem det_noiseEvalMatrix {t : ℕ} (e : ℕ) (β : Fin t → B) :
    (noiseEvalMatrix e β).det =
      (∏ i : Fin t, β i ^ (2 * e - 1)) * (Matrix.vandermonde β).det := by
  rw [noiseEvalMatrix, Matrix.det_mul, Matrix.det_diagonal]

/-- When $\beta_0, \dots, \beta_{t-1}$ are distinct and nonzero,
$\det(\mathrm{noiseEvalMatrix}\; e\; \beta) \ne 0$. -/
theorem det_noiseEvalMatrix_ne_zero {t : ℕ} (e : ℕ) {β : Fin t → B}
    (hβ_inj : Function.Injective β) (hβ_ne : ∀ i, β i ≠ 0) :
    (noiseEvalMatrix e β).det ≠ 0 := by
  rw [det_noiseEvalMatrix]
  refine mul_ne_zero ?_ (Matrix.det_vandermonde_ne_zero_iff.mpr hβ_inj)
  rw [Finset.prod_ne_zero_iff]; exact fun i _ ↦ pow_ne_zero _ (hβ_ne i)

/-- The Vandermonde evaluation equivalence $B[X]_{< t} \simeq_B B^t$ at $t$ distinct points. -/
noncomputable def vandermondeEvalEquiv {t : ℕ} {β : Fin t → B} (hβ_inj : Function.Injective β) :
    Polynomial.degreeLT B t ≃ₗ[B] (Fin t → B) where
  toFun z i := z.1.eval (β i)
  map_add' _ _ := funext fun _ ↦ Polynomial.eval_add
  map_smul' _ _ := funext fun _ ↦ by simp
  invFun y :=
    ⟨Lagrange.interpolate Finset.univ β y, by
      have hinj : Set.InjOn β (Finset.univ : Finset (Fin t)) := hβ_inj.injOn
      have hdeg := Lagrange.degree_interpolate_lt y hinj
      rw [Finset.card_univ, Fintype.card_fin] at hdeg
      exact Polynomial.mem_degreeLT.mpr hdeg⟩
  left_inv z := by
    apply Subtype.ext
    have hinj : Set.InjOn β (Finset.univ : Finset (Fin t)) := hβ_inj.injOn
    have hdeg : z.1.degree < #(Finset.univ : Finset (Fin t)) := by
      simpa using Polynomial.mem_degreeLT.mp z.2
    exact (Lagrange.eq_interpolate hinj hdeg).symm
  right_inv y := funext fun i ↦ by
    have hinj : Set.InjOn β (Finset.univ : Finset (Fin t)) := hβ_inj.injOn
    exact Lagrange.eval_interpolate_at_node y hinj (Finset.mem_univ i)

@[simp, grind =] lemma vandermondeEvalEquiv_apply {t : ℕ} {β : Fin t → B}
    (hβ_inj : Function.Injective β) (z : Polynomial.degreeLT B t) (i : Fin t) :
    vandermondeEvalEquiv hβ_inj z i = z.1.eval (β i) := by rfl

/-- Diagonal scaling linear equivalence multiplying coordinate $i$ by $\beta_i^{2e-1}$. -/
noncomputable def diagPowEquiv {I : Type*} (e : ℕ) {β : I → B} (hβ_ne : ∀ i, β i ≠ 0) :
    (I → B) ≃ₗ[B] (I → B) where
  toFun v i := β i ^ (2 * e - 1) * v i
  map_add' _ _ := funext fun _ ↦ mul_add _ _ _
  map_smul' _ _ := funext fun _ ↦ by dsimp; ring
  invFun w i := (β i ^ (2 * e - 1))⁻¹ * w i
  left_inv v := funext fun i ↦ by
    dsimp; rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ (hβ_ne i)), one_mul]
  right_inv w := funext fun i ↦ by
    dsimp; rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ (hβ_ne i)), one_mul]

@[simp, grind =] lemma diagPowEquiv_apply {I : Type*} (e : ℕ) {β : I → B} (hβ_ne : ∀ i, β i ≠ 0)
    (v : I → B) (i : I) : diagPowEquiv e hβ_ne v i = β i ^ (2 * e - 1) * v i := by rfl

@[simp, grind =] lemma diagPowEquiv_symm_apply {I : Type*} (e : ℕ) {β : I → B}
    (hβ_ne : ∀ i, β i ≠ 0) (w : I → B) (i : I) :
    (diagPowEquiv e hβ_ne).symm w i = (β i ^ (2 * e - 1))⁻¹ * w i := by rfl

/-- The $B$-linear equivalence sending $z \in B[X]_{< t}$ to $((X^{2e-1} z)(\beta_i))_{i=1}^t$. -/
noncomputable def atomicNoiseEvalEquiv {t : ℕ} (e : ℕ) {β : Fin t → B}
    (hβ_inj : Function.Injective β) (hβ_ne : ∀ i, β i ≠ 0) :
    Polynomial.degreeLT B t ≃ₗ[B] (Fin t → B) :=
  (vandermondeEvalEquiv hβ_inj).trans (diagPowEquiv e hβ_ne)

@[simp, grind =] lemma atomicNoiseEvalEquiv_apply {t : ℕ} (e : ℕ) {β : Fin t → B}
    (hβ_inj : Function.Injective β) (hβ_ne : ∀ i, β i ≠ 0)
    (z : Polynomial.degreeLT B t) (i : Fin t) :
    atomicNoiseEvalEquiv e hβ_inj hβ_ne z i =
      (Polynomial.X ^ (2 * e - 1) * z.1).eval (β i) := by
  simp [atomicNoiseEvalEquiv]

/-- The $B$-linear equivalence on coordinate vectors induced by `noiseEvalMatrix e β`. -/
noncomputable def atomicNoiseCoeffEvalEquiv {t : ℕ} (e : ℕ) {β : Fin t → B}
    (hβ_inj : Function.Injective β) (hβ_ne : ∀ i, β i ≠ 0) :
    (Fin t → B) ≃ₗ[B] (Fin t → B) :=
  (Polynomial.degreeLTEquiv B t).symm.trans (atomicNoiseEvalEquiv e hβ_inj hβ_ne)

@[simp, grind =] lemma atomicNoiseCoeffEvalEquiv_apply {t : ℕ} (e : ℕ) {β : Fin t → B}
    (hβ_inj : Function.Injective β) (hβ_ne : ∀ i, β i ≠ 0) (c : Fin t → B) :
    atomicNoiseCoeffEvalEquiv e hβ_inj hβ_ne c = noiseEvalMatrix e β *ᵥ c := by
  ext i
  simp only [atomicNoiseCoeffEvalEquiv, LinearEquiv.trans_apply, atomicNoiseEvalEquiv_apply]
  rw [eval_X_pow_mul_eq_noiseEvalMatrix_mulVec, LinearEquiv.apply_symm_apply]

/-- Coalition noise evaluation equivalence `Polynomial.degreeLT B T.card ≃ₗ[B] (T → B)`. -/
noncomputable def coalitionNoiseEvalEquiv {n : ℕ} (e : ℕ) (T : Finset (Fin n))
    {α : Fin n → B} (hα_inj : Function.Injective α) (hα_ne : ∀ i, α i ≠ 0) :
    Polynomial.degreeLT B T.card ≃ₗ[B] (T → B) :=
  (Lagrange.funEquivDegreeLT (s := T) hα_inj.injOn).trans
    (diagPowEquiv e (β := fun i : T ↦ α i.1) (fun i ↦ hα_ne i.1))

@[simp, grind =] lemma coalitionNoiseEvalEquiv_apply {n : ℕ} (e : ℕ) (T : Finset (Fin n))
    {α : Fin n → B} (hα_inj : Function.Injective α) (hα_ne : ∀ i, α i ≠ 0)
    (z : Polynomial.degreeLT B T.card) (i : T) :
    coalitionNoiseEvalEquiv e T hα_inj hα_ne z i =
      (Polynomial.X ^ (2 * e - 1) * z.1).eval (α i.1) := by
  simp [coalitionNoiseEvalEquiv, Lagrange.funEquivDegreeLT]

/-- Euclidean division by $X^u$ decomposes `Polynomial.degreeLT B t` ($u \le t$) into
`Polynomial.degreeLT B u × Polynomial.degreeLT B (t - u)`. -/
noncomputable def degreeLTSplitEquiv {u t : ℕ} (hut : u ≤ t) :
    Polynomial.degreeLT B t ≃ₗ[B]
      Polynomial.degreeLT B u × Polynomial.degreeLT B (t - u) where
  toFun z :=
    ⟨⟨z.1 %ₘ Polynomial.X ^ u, by
        rw [Polynomial.mem_degreeLT]
        simpa [Polynomial.degree_X_pow] using
          Polynomial.degree_modByMonic_lt z.1 (Polynomial.monic_X_pow u)⟩,
     ⟨z.1 /ₘ Polynomial.X ^ u,
      divByMonic_mem_degreeLT (Polynomial.monic_X_pow u) (Polynomial.natDegree_X_pow u)
        (by
          have hcast : ((u + (t - u) : ℕ) : WithBot ℕ) = (t : ℕ) := by
            exact_mod_cast Nat.add_sub_of_le hut
          rw [hcast]; exact Polynomial.mem_degreeLT.mp z.2)⟩⟩
  map_add' _ _ := by ext <;> simp [Polynomial.add_modByMonic, Polynomial.add_divByMonic]
  map_smul' _ _ := by ext <;> simp [Polynomial.smul_modByMonic, Polynomial.smul_divByMonic]
  invFun p :=
    ⟨p.1.1 + Polynomial.X ^ u * p.2.1, by
      refine Submodule.add_mem _ (Polynomial.degreeLT_mono hut p.1.2) ?_
      rw [Polynomial.mem_degreeLT]
      refine (Polynomial.degree_mul_le _ _).trans_lt ?_
      rw [Polynomial.degree_X_pow]
      have hcast : ((u : ℕ) : WithBot ℕ) + ((t - u : ℕ) : WithBot ℕ) = ((t : ℕ) : WithBot ℕ) := by
        exact_mod_cast Nat.add_sub_of_le hut
      rw [← hcast]
      exact WithBot.add_lt_add_left WithBot.coe_ne_bot (Polynomial.mem_degreeLT.mp p.2.2)⟩
  left_inv z := Subtype.ext (Polynomial.modByMonic_add_div z.1 (Polynomial.X ^ u))
  right_inv p := by
    have huniq := Polynomial.div_modByMonic_unique p.2.1 p.1.1 (Polynomial.monic_X_pow u)
      ⟨rfl, by rw [Polynomial.degree_X_pow]; exact Polynomial.mem_degreeLT.mp p.1.2⟩
    exact Prod.ext (Subtype.ext huniq.2) (Subtype.ext huniq.1)

@[simp, grind =] lemma degreeLTSplitEquiv_fst_val {u t : ℕ} (hut : u ≤ t)
    (z : Polynomial.degreeLT B t) :
    ((degreeLTSplitEquiv (B := B) hut z).1 : Polynomial B) = z.1 %ₘ Polynomial.X ^ u := by rfl

@[simp, grind =] lemma degreeLTSplitEquiv_snd_val {u t : ℕ} (hut : u ≤ t)
    (z : Polynomial.degreeLT B t) :
    ((degreeLTSplitEquiv (B := B) hut z).2 : Polynomial B) = z.1 /ₘ Polynomial.X ^ u := by rfl

@[simp, grind =] lemma degreeLTSplitEquiv_symm_apply {u t : ℕ} (hut : u ≤ t)
    (p : Polynomial.degreeLT B u × Polynomial.degreeLT B (t - u)) :
    ((degreeLTSplitEquiv (B := B) hut).symm p : Polynomial B) =
      p.1.1 + Polynomial.X ^ u * p.2.1 := by rfl

/-- Bijection between `Polynomial.degreeLT B t` ($t = d - 2e + 2$) and $t$-party share vectors
`Fin t → B` for fixed secret $a$. -/
noncomputable def atomicNoiseShareEquiv {t : ℕ} (F : Polynomial B) (e : ℕ)
    {β : Fin t → B} (hβ_inj : Function.Injective β) (hβ_ne : ∀ i, β i ≠ 0)
    (a : AdjoinRoot F) : Polynomial.degreeLT B t ≃ (Fin t → B) :=
  (atomicNoiseEvalEquiv e hβ_inj hβ_ne).toEquiv.trans
    (Equiv.addLeft (fun i ↦ (polyRep F a).eval (β i)))

@[simp, grind =] lemma atomicNoiseShareEquiv_apply {t : ℕ} (F : Polynomial B) (e : ℕ)
    {β : Fin t → B} (hβ_inj : Function.Injective β) (hβ_ne : ∀ i, β i ≠ 0)
    (a : AdjoinRoot F) (z : Polynomial.degreeLT B t) (i : Fin t) :
    atomicNoiseShareEquiv F e hβ_inj hβ_ne a z i =
      (atomicPoly F e a z.1).eval (β i) := by
  simp [atomicNoiseShareEquiv, atomicPoly]

/-- $(d - 2e + 2)$-privacy uniqueness at the privacy threshold $t = d - 2e + 2$. -/
theorem atomicSharing_private_unique {t : ℕ} (F : Polynomial B) (e : ℕ)
    {β : Fin t → B} (hβ_inj : Function.Injective β) (hβ_ne : ∀ i, β i ≠ 0)
    (a : AdjoinRoot F) (y : Fin t → B) :
    ∃! z : Polynomial.degreeLT B t, ∀ i : Fin t, (atomicPoly F e a z.1).eval (β i) = y i := by
  simp_rw [← atomicNoiseShareEquiv_apply F e hβ_inj hβ_ne a, ← funext_iff]
  exact (atomicNoiseShareEquiv F e hβ_inj hβ_ne a).bijective.existsUnique y

/-- Fibrewise affine equivalence on `X × Z ≃ Y × Z` applying `e : X ≃ Y` and shifting by `s`. -/
def prodFstAddEquiv {X Y Z : Type*} [AddGroup Y] (e : X ≃ Y) (s : Z → Y) : X × Z ≃ Y × Z where
  toFun p := (e p.1 + s p.2, p.2)
  invFun q := (e.symm (q.1 - s q.2), q.2)
  left_inv p := by simp
  right_inv q := by simp

@[simp, grind =] lemma prodFstAddEquiv_fst {X Y Z : Type*} [AddGroup Y] (e : X ≃ Y) (s : Z → Y)
    (p : X × Z) : (prodFstAddEquiv e s p).1 = e p.1 + s p.2 := by rfl

/-- Decomposition of the noise space `Polynomial.degreeLT B t` ($|T| \le t$) into the coalition
atomic share vector on $T$ and the remaining $t - |T|$ high-degree noise coefficients. -/
noncomputable def atomicCoalitionShareSplitEquiv {n t : ℕ} (F : Polynomial B) (e : ℕ)
    {α : Fin n → B} (hα_inj : Function.Injective α) (hα_ne : ∀ i, α i ≠ 0)
    (a : AdjoinRoot F) {T : Finset (Fin n)} (hT : T.card ≤ t) :
    Polynomial.degreeLT B t ≃ (T → B) × Polynomial.degreeLT B (t - T.card) :=
  (degreeLTSplitEquiv (B := B) hT).toEquiv.trans
    (prodFstAddEquiv (coalitionNoiseEvalEquiv e T hα_inj hα_ne).toEquiv
      (fun z_high i ↦
        (polyRep F a + Polynomial.X ^ (2 * e - 1) * (Polynomial.X ^ T.card * z_high.1)).eval
          (α i.1)))

@[simp, grind =] lemma atomicCoalitionShareSplitEquiv_fst {n t : ℕ} (F : Polynomial B) (e : ℕ)
    {α : Fin n → B} (hα_inj : Function.Injective α) (hα_ne : ∀ i, α i ≠ 0)
    (a : AdjoinRoot F) {T : Finset (Fin n)} (hT : T.card ≤ t)
    (z : Polynomial.degreeLT B t) (i : T) :
    (atomicCoalitionShareSplitEquiv F e hα_inj hα_ne a hT z).1 i =
      atomicShare F e α a z.1 i.1 := by
  simp only [atomicCoalitionShareSplitEquiv, Equiv.trans_apply, prodFstAddEquiv_fst,
    LinearEquiv.coe_toEquiv, Pi.add_apply, coalitionNoiseEvalEquiv_apply,
    degreeLTSplitEquiv_fst_val, degreeLTSplitEquiv_snd_val, atomicShare_apply, atomicPoly]
  have hdiv := Polynomial.modByMonic_add_div z.1 (Polynomial.X ^ T.card)
  conv_rhs => rw [← hdiv]
  simp only [mul_add, Polynomial.eval_add]; ring

lemma uniformFibreCard_prod_fst_degreeLT [Fintype B] {I : Type*} [Fintype I]
    [DecidableEq I] (m : ℕ) (y : I → B) :
    uniformFibreCard (Prod.fst : (I → B) × Polynomial.degreeLT B m → (I → B)) y =
      Fintype.card B ^ m := by
  classical
  rw [uniformFibreCard_def]
  have hbij :
      (Finset.univ.filter (fun p : (I → B) × Polynomial.degreeLT B m ↦ p.1 = y)).card =
      Fintype.card (Polynomial.degreeLT B m) := by
    rw [← Finset.card_univ]
    refine Finset.card_bij (fun p _ ↦ p.2) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
    · intro p₁ hp₁ p₂ hp₂ h2
      rw [Finset.mem_filter] at hp₁ hp₂
      exact Prod.ext (hp₁.2.trans hp₂.2.symm) h2
    · intro q _
      exact ⟨(y, q), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
  convert hbij.trans (by
    rw [Fintype.card_congr (Polynomial.degreeLTEquiv B m).toEquiv, Fintype.card_fun,
      Fintype.card_fin])

/-- $(d - 2e + 2)$-privacy of $d$-atomic sharing over a finite base field $B$: for any coalition
$T \subseteq \mathrm{Fin}\; n$ of size $|T| \le t = d - 2e + 2$, any secret $a$, and any target
share vector $y : T \to B$, the fibre cardinality is $|B|^{t - |T|}$, independent of $a$ and $y$. -/
theorem atomicSharing_private [Fintype B] {n t : ℕ} (F : Polynomial B) (e : ℕ)
    {α : Fin n → B} (hα_inj : Function.Injective α) (hα_ne : ∀ i, α i ≠ 0)
    (a : AdjoinRoot F) {T : Finset (Fin n)} (hT : T.card ≤ t) (y : T → B) :
    uniformFibreCard
      (fun z : Polynomial.degreeLT B t ↦ fun i : T ↦ atomicShare F e α a z.1 i.1) y =
      Fintype.card B ^ (t - T.card) := by
  refine (uniformFibreCard_eq_of_equiv _ Prod.fst
    (atomicCoalitionShareSplitEquiv F e hα_inj hα_ne a hT) (fun z ↦ ?_) y).trans
    (uniformFibreCard_prod_fst_degreeLT (t - T.card) y)
  ext i; exact atomicCoalitionShareSplitEquiv_fst F e hα_inj hα_ne a hT z i

/-- `PMF` uniformity form of $(d - 2e + 2)$-privacy: for any coalition $T$ with $|T| \le t$,
uniform noise $z \in B[X]_{< t}$ induces the uniform distribution `uniformPMF (T → B)` on $T$'s
atomic shares, independently of the secret $a$. -/
theorem atomicSharing_private_pmf [Fintype B] {n t : ℕ} (F : Polynomial B) (e : ℕ)
    {α : Fin n → B} (hα_inj : Function.Injective α) (hα_ne : ∀ i, α i ≠ 0)
    (a : AdjoinRoot F) {T : Finset (Fin n)} (hT : T.card ≤ t) :
    (uniformPMF (Polynomial.degreeLT B t)).map
        (fun z : Polynomial.degreeLT B t ↦ fun i : T ↦ atomicShare F e α a z.1 i.1) =
      uniformPMF (T → B) := by
  ext y
  rw [uniformPMF_map_apply, atomicSharing_private F e hα_inj hα_ne a hT y, uniformPMF_apply]
  have hcard : Fintype.card (Polynomial.degreeLT B t) = Fintype.card B ^ t := by
    rw [Fintype.card_congr (Polynomial.degreeLTEquiv B t).toEquiv, Fintype.card_fun,
      Fintype.card_fin]
  have hcardT : Fintype.card (T → B) = Fintype.card B ^ T.card := by
    rw [Fintype.card_fun, Fintype.card_coe]
  rw [hcard, hcardT]
  have hpow : Fintype.card B ^ t = Fintype.card B ^ (t - T.card) * Fintype.card B ^ T.card := by
    rw [← pow_add, Nat.sub_add_cancel hT]
  have hpos : ((Fintype.card B ^ (t - T.card) : ℕ) : ENNReal) ≠ 0 :=
    Nat.cast_ne_zero.mpr (pow_ne_zero _ Fintype.card_ne_zero)
  have htop : ((Fintype.card B ^ (t - T.card) : ℕ) : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top _
  rw [hpow, Nat.cast_mul, div_eq_mul_inv, ENNReal.mul_inv (Or.inl hpos) (Or.inl htop),
    ← mul_assoc, ENNReal.mul_inv_cancel hpos htop, one_mul]

end AtomicSharingField

/-! ### 3. Section III.A — Why an Atomic Mask Is Insufficient (Eq. 5) -/

section AtomicMaskInsufficient
variable {B : Type*} [CommRing B] [Nontrivial B]

/-- For any $e \ge 1$ and any gap degree $k \in \{e, \dots, 2e - 2\}$, masking $f_a(X) f_b(X)$ with
an atomic polynomial $f_r(X)$ leaves the $k$-th coefficient equal to $(\tilde{a}\tilde{b})_k$. -/
theorem atomic_mask_gap_coeff_unmasked {F : Polynomial B} {e : ℕ}
    (hF : F.Monic) (hF_deg : F.natDegree = e) (he : 1 ≤ e) (a b r : AdjoinRoot F)
    (z_a z_b z_r : Polynomial B) {k : ℕ} (hk_ge : e ≤ k) (hk_le : k ≤ 2 * e - 2) :
    (atomicPoly F e a z_a * atomicPoly F e b z_b + atomicPoly F e r z_r).coeff k =
      (polyRep F a * polyRep F b).coeff k := by
  have hk_lt : k < 2 * e - 1 := by omega
  rw [Polynomial.coeff_add, atomicPoly_coeff_gap_zero hF hF_deg he r z_r hk_ge hk_le, add_zero,
    atomicPoly_mul, Polynomial.coeff_add, Polynomial.coeff_X_pow_mul',
    ite_eq_right_iff.mpr fun h ↦ (not_le_of_gt hk_lt h).elim, add_zero]

/-- Explicit low-degree expansion modulo $X^3$ when $e = 2$ with $\tilde{a}(X) = a_0 + a_1 X$,
$\tilde{b}(X) = b_0 + b_1 X$, and $\tilde{r}(X) = r_0 + r_1 X$ (Eq. 5). -/
theorem atomic_mask_low_part_eq_5 (a₀ a₁ b₀ b₁ r₀ r₁ : B) (z_a z_b z_r : Polynomial B) :
    (((Polynomial.C a₀ + Polynomial.C a₁ * Polynomial.X + Polynomial.X ^ 3 * z_a) *
      (Polynomial.C b₀ + Polynomial.C b₁ * Polynomial.X + Polynomial.X ^ 3 * z_b) +
      (Polynomial.C r₀ + Polynomial.C r₁ * Polynomial.X + Polynomial.X ^ 3 * z_r)) %ₘ
        Polynomial.X ^ 3) =
      Polynomial.C (a₀ * b₀ + r₀) +
        Polynomial.C (a₀ * b₁ + a₁ * b₀ + r₁) * Polynomial.X +
        Polynomial.C (a₁ * b₁) * Polynomial.X ^ 2 := by
  have hpoly :
      (Polynomial.C a₀ + Polynomial.C a₁ * Polynomial.X + Polynomial.X ^ 3 * z_a) *
        (Polynomial.C b₀ + Polynomial.C b₁ * Polynomial.X + Polynomial.X ^ 3 * z_b) +
        (Polynomial.C r₀ + Polynomial.C r₁ * Polynomial.X + Polynomial.X ^ 3 * z_r) =
      (Polynomial.C (a₀ * b₀ + r₀) +
        Polynomial.C (a₀ * b₁ + a₁ * b₀ + r₁) * Polynomial.X +
        Polynomial.C (a₁ * b₁) * Polynomial.X ^ 2) +
      Polynomial.X ^ 3 * ((Polynomial.C a₀ + Polynomial.C a₁ * Polynomial.X) * z_b +
        (Polynomial.C b₀ + Polynomial.C b₁ * Polynomial.X) * z_a +
        Polynomial.X ^ 3 * (z_a * z_b) + z_r) := by
    simp only [Polynomial.C_add, Polynomial.C_mul]; ring
  rw [hpoly, Polynomial.add_modByMonic,
    Polynomial.self_mul_modByMonic (Polynomial.monic_X_pow 3), add_zero,
    Polynomial.modByMonic_eq_self_iff (Polynomial.monic_X_pow 3), Polynomial.degree_X_pow]
  refine (Polynomial.degree_add_le _ _).trans_lt (max_lt ?_ ?_)
  · refine (Polynomial.degree_add_le _ _).trans_lt (max_lt ?_ ?_)
    · exact Polynomial.degree_C_le.trans_lt (by decide)
    · have h1 : (Polynomial.C (a₀ * b₁ + a₁ * b₀ + r₁) * Polynomial.X ^ 1).degree < 3 :=
        (Polynomial.degree_C_mul_X_pow_le 1 (a₀ * b₁ + a₁ * b₀ + r₁)).trans_lt (by decide)
      rwa [pow_one] at h1
  · exact (Polynomial.degree_C_mul_X_pow_le 2 (a₁ * b₁)).trans_lt (by decide)

/-- Section III.A, Eq. (5) on `atomicPoly F 2`: for $e = 2$, the low-degree part modulo $X^3$ of
$f_a(X) f_b(X) + f_r(X)$ is $(a_0 b_0 + r_0) + (a_0 b_1 + a_1 b_0 + r_1) X + a_1 b_1 X^2$. -/
theorem atomic_mask_insufficient_eq_5 {F : Polynomial B}
    (hF : F.Monic) (hF_deg : F.natDegree = 2) (a b r : AdjoinRoot F)
    (z_a z_b z_r : Polynomial B) :
    extractLowCoeffs 3
      (atomicPoly F 2 a z_a * atomicPoly F 2 b z_b + atomicPoly F 2 r z_r) =
      Polynomial.C ((polyRep F a).coeff 0 * (polyRep F b).coeff 0 + (polyRep F r).coeff 0) +
        Polynomial.C ((polyRep F a).coeff 0 * (polyRep F b).coeff 1 +
          (polyRep F a).coeff 1 * (polyRep F b).coeff 0 + (polyRep F r).coeff 1) * Polynomial.X +
        Polynomial.C ((polyRep F a).coeff 1 * (polyRep F b).coeff 1) * Polynomial.X ^ 2 := by
  have hrep : ∀ x : AdjoinRoot F,
      polyRep F x =
        Polynomial.C ((polyRep F x).coeff 0) +
          Polynomial.C ((polyRep F x).coeff 1) * Polynomial.X := by
    intro x; conv_lhs => rw [polyRep_eq_sum_monomial hF hF_deg x]
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero,
      mul_one, pow_one]
  rw [extractLowCoeffs_def, atomicPoly, atomicPoly, atomicPoly]
  change ((polyRep F a + Polynomial.X ^ 3 * z_a) * (polyRep F b + Polynomial.X ^ 3 * z_b) +
      (polyRep F r + Polynomial.X ^ 3 * z_r)) %ₘ Polynomial.X ^ 3 = _
  conv_lhs => rw [hrep a, hrep b, hrep r]
  exact atomic_mask_low_part_eq_5 ((polyRep F a).coeff 0) ((polyRep F a).coeff 1)
    ((polyRep F b).coeff 0) ((polyRep F b).coeff 1)
    ((polyRep F r).coeff 0) ((polyRep F r).coeff 1) z_a z_b z_r

/-- For $e = 2$, the degree-$2$ coefficient of $f_a(X) f_b(X) + f_r(X)$ equals $a_1 b_1$, exposing
the quadratic product coefficient independently of the atomic mask $r$ (Eq. 5). -/
theorem atomic_mask_exposes_quad_coeff {F : Polynomial B}
    (hF : F.Monic) (hF_deg : F.natDegree = 2) (a b r : AdjoinRoot F)
    (z_a z_b z_r : Polynomial B) :
    (atomicPoly F 2 a z_a * atomicPoly F 2 b z_b + atomicPoly F 2 r z_r).coeff 2 =
      (polyRep F a).coeff 1 * (polyRep F b).coeff 1 := by
  have hcoeff := congr_arg (fun p : Polynomial B ↦ p.coeff 2)
    (atomic_mask_insufficient_eq_5 hF hF_deg a b r z_a z_b z_r)
  rw [coeff_extractLowCoeffs] at hcoeff
  have h23 : (if 2 < 3 then (atomicPoly F 2 a z_a * atomicPoly F 2 b z_b +
      atomicPoly F 2 r z_r).coeff 2 else 0) =
      (atomicPoly F 2 a z_a * atomicPoly F 2 b z_b + atomicPoly F 2 r z_r).coeff 2 := rfl
  rw [h23] at hcoeff; rw [hcoeff]
  simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    Polynomial.coeff_X, Polynomial.coeff_C]
  simp

end AtomicMaskInsufficient

end Papers.arxiv_2610_27609
