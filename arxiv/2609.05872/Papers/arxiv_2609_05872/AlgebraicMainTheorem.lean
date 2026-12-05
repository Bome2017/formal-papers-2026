module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiuhe Liu, "An Algebraic Proof of
   Gauge-Fixing Independence", arXiv:2609.05872 (v1), https://arxiv.org/abs/2609.05872. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_05872.ActionBRSTLemmas
public import Papers.arxiv_2609_05872.VariationalWick

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Section 5.1 Algebraic Gauge-Fixing Independence & Section 7 Coordinate Choice Independence

Formalizes Jacobi's determinant derivative formula, Theorem 5.1 (`algebraicindependence`, both the
covariance trace form and the normalized $\frac{\det P}{\sqrt{\det B}}$ form, over an arbitrary
$\mathbb{C}$-algebra with derivation as well as $C^\infty(I, \mathbb{C})$), and the Section 7
Appendix on independence of the choice of coordinates from Jiuhe Liu,
"An Algebraic Proof of Gauge-Fixing Independence" (`arXiv:2609.05872v1`).

## Main declarations

* `deriv_det_eq_sum_adjugate`, `deriv_det_eq_mul_trace_nonsing_inv`: Jacobi's determinant formula
  for a derivation `dt : Derivation R A A`.
* `isUnit_of_sq_eq_det`, `deriv_det_mul_inv_sqrt_det`: invertibility and logarithmic derivative of
  the normalization factor $\frac{\det P}{\sqrt{\det B}}$.
* `deriv_A0_eq_zero_of_quadratic_expansion`: automatic vanishing $\partial_t A_0 = 0$ deduced from
  the critical-point quadratic expansion in $F_3$ and $\partial_t f = W^k \partial_k f$.
* `algebraic_gauge_fixing_independence`, `smooth_algebraic_gauge_fixing_independence`:
  Theorem 5.1 (`algebraicindependence`), trace-covariance form.
* `algebraic_gauge_fixing_independence_normalized`,
  `smooth_algebraic_gauge_fixing_independence_normalized`: Theorem 5.1 (`algebraicindependence`),
  normalized $\frac{\det P}{\sqrt{\det B}}$ form.
* `coordinate_choice_independence`, `coordinate_choice_independence_normalized`: Section 7 Appendix
  (invariance under smooth coordinate deformations $\partial_t \phi^a = W^k \partial_k \phi^a$).

## Source correspondence

* `Algebraic_Proof_of_Gauge_Fixing_Independence.tex`:
  Theorem 5.1 and proof (lines 835--869, 1019--1040) and Section 7 Appendix (lines 1772--1792) of
  `arXiv:2609.05872v1`.

## Formalization Notes

See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2609_05872

open scoped BigOperators Matrix
open FormalBRSTSeries

section JacobiDeterminantFormula

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]

/-- General Jacobi determinant formula over an arbitrary commutative ring: for any derivation
`dt : Derivation R A A` and square matrix `M`,
$\partial_t (\det M) = \sum_{i, j} (\mathrm{adj}\, M)_{ji} \, \partial_t M_{ij}$. -/
theorem deriv_det_eq_sum_adjugate {d : ℕ} (dt : Derivation R A A)
    (M : Matrix (Fin d) (Fin d) A) :
    dt M.det = ∑ i : Fin d, ∑ j : Fin d, M.adjugate j i * dt (M i j) := by
  have htr : M.det = Mᵀ.det := (Matrix.det_transpose M).symm
  rw [htr, Matrix.det_apply, map_sum]
  have hσ_step : ∀ σ : Equiv.Perm (Fin d),
      dt (Equiv.Perm.sign σ • ∏ k : Fin d, Mᵀ (σ k) k) =
        ∑ i : Fin d, Equiv.Perm.sign σ •
          (dt (M i (σ i)) * ∏ k ∈ Finset.univ.erase i, M k (σ k)) := by
    intro σ
    have hprod_tr : (∏ k : Fin d, Mᵀ (σ k) k) = ∏ k : Fin d, M k (σ k) := rfl
    rw [Units.smul_def, map_zsmul, hprod_tr,
      derivation_finset_prod dt Finset.univ (fun k ↦ M k (σ k)), Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Units.smul_def]
  rw [Finset.sum_congr rfl fun σ _ ↦ hσ_step σ, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hupd_det :
      (∑ σ : Equiv.Perm (Fin d),
        Equiv.Perm.sign σ • (dt (M i (σ i)) * ∏ k ∈ Finset.univ.erase i, M k (σ k))) =
      (M.updateRow i (fun j ↦ dt (M i j))).det := by
    rw [← Matrix.det_transpose (M.updateRow i (fun j ↦ dt (M i j))), Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    congr 1
    have htr_u : (∏ k : Fin d, (M.updateRow i (fun j ↦ dt (M i j)))ᵀ (σ k) k) =
        ∏ k : Fin d, (M.updateRow i (fun j ↦ dt (M i j))) k (σ k) := rfl
    rw [htr_u, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), Matrix.updateRow_self]
    congr 1
    refine Finset.prod_congr rfl fun k hk ↦ ?_
    rw [Matrix.updateRow_ne (Finset.mem_erase.mp hk).1]
  rw [hupd_det, ← Matrix.cramer_transpose_apply, Matrix.cramer_eq_adjugate_mulVec,
    ← Matrix.adjugate_transpose]
  rfl

/-- Jacobi's determinant formula for an invertible square matrix `M` (`IsUnit M.det`):
$\partial_t (\det M) = (\det M) \sum_{i, j} (M^{-1})_{ji} \, \partial_t M_{ij}$. -/
theorem deriv_det_eq_mul_trace_nonsing_inv {d : ℕ} (dt : Derivation R A A)
    {M : Matrix (Fin d) (Fin d) A} (hM : IsUnit M.det) :
    dt M.det = M.det * ∑ i : Fin d, ∑ j : Fin d, (M⁻¹) j i * dt (M i j) := by
  rw [deriv_det_eq_sum_adjugate dt M, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hadj : M.det * (M⁻¹) j i = M.adjugate j i := by
    rw [Matrix.nonsing_inv_apply M hM, Matrix.smul_apply, smul_eq_mul, ← mul_assoc,
      IsUnit.mul_val_inv, one_mul]
  rw [← mul_assoc, hadj]

/-- Any chosen square root $s \in A$ of an invertible determinant $\det B$ (`s ^ 2 = B.det`) is
automatically a unit in $A$. -/
theorem isUnit_of_sq_eq_det {d : ℕ} {B : Matrix (Fin d) (Fin d) A} (hBdet : IsUnit B.det)
    {s : A} (hs : s ^ 2 = B.det) : IsUnit s :=
  isUnit_iff_exists_inv.mpr ⟨s * ↑hBdet.unit⁻¹, by rw [← mul_assoc, ← sq, hs, IsUnit.mul_val_inv]⟩

end JacobiDeterminantFormula

section MainAlgebraicTheorem

variable {A : Type*} [CommRing A] [Algebra ℚ A] [Algebra ℂ A] {n m : ℕ}

omit [Algebra ℚ A] in
/-- Logarithmic derivative of the normalization factor $\frac{\det P}{\sqrt{\det B}}$ for a unit
square root $s \in A^\times$ satisfying $s^2 = \det B$:
$$\partial_t\left((\det P) s^{-1}\right) =
  -\left((\det P) s^{-1}\right)
    \left(\frac{1}{2} \sum_{i, j} (\partial_t B_{ij})(B^{-1})^{ij}
      - \sum_{a, b} (P^{-1})_b^a \partial_t P_a^b\right).$$ -/
theorem deriv_det_mul_inv_sqrt_det (dt : Derivation ℂ A A)
    {B : Matrix (Fin (n + m)) (Fin (n + m)) A} (hB : B.IsSymm) (hBdet : IsUnit B.det)
    {P : Matrix (Fin m) (Fin m) A} (hPdet : IsUnit P.det)
    {s : Aˣ} (hs : (s : A) ^ 2 = B.det) :
    dt (P.det * ↑s⁻¹) =
      -(P.det * ↑s⁻¹) *
        (halfCoeff A * (∑ i : Fin (n + m), ∑ j : Fin (n + m), dt (B i j) * (B⁻¹) i j) -
          ∑ a : Fin m, ∑ b : Fin m, (P⁻¹) b a * dt (P a b)) := by
  let trB : A := ∑ i : Fin (n + m), ∑ j : Fin (n + m), dt (B i j) * (B⁻¹) i j
  let trP : A := ∑ a : Fin m, ∑ b : Fin m, (P⁻¹) b a * dt (P a b)
  change dt (P.det * ↑s⁻¹) = -(P.det * ↑s⁻¹) * (halfCoeff A * trB - trP)
  have hdP : dt P.det = P.det * trP := deriv_det_eq_mul_trace_nonsing_inv dt hPdet
  have hBinv_symm : (B⁻¹).IsSymm := isSymm_nonsing_inv hB
  have hdB : dt B.det = B.det * trB := by
    rw [deriv_det_eq_mul_trace_nonsing_inv dt hBdet]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hBinv_symm.apply i j, mul_comm]
  have hds_sq : 2 * (s : A) * dt (s : A) = (s : A) * (s : A) * trB := by
    have h1 := congrArg dt hs
    simp only [sq, Derivation.leibniz, smul_eq_mul] at h1
    rw [hdB, ← hs, sq] at h1
    rw [← h1]
    ring
  have h2_half : halfCoeff A * 2 = 1 := halfCoeff_mul_two
  have hds : dt (s : A) = (s : A) * (halfCoeff A * trB) := by
    calc dt (s : A)
        = (halfCoeff A * 2) * (↑s⁻¹ * (s : A)) * dt (s : A) := by
            rw [h2_half, s.inv_mul, one_mul, one_mul]
      _ = (halfCoeff A * ↑s⁻¹) * (2 * (s : A) * dt (s : A)) := by ring
      _ = (halfCoeff A * ↑s⁻¹) * ((s : A) * (s : A) * trB) := by rw [hds_sq]
      _ = (↑s⁻¹ * (s : A)) * ((s : A) * (halfCoeff A * trB)) := by ring
      _ = (s : A) * (halfCoeff A * trB) := by rw [s.inv_mul, one_mul]
  have hds_inv : dt (↑s⁻¹ : A) = -(↑s⁻¹ * (halfCoeff A * trB)) := by
    have hmul1 : dt ((s : A) * ↑s⁻¹) = 0 := by rw [s.mul_inv, Derivation.map_one_eq_zero]
    simp only [Derivation.leibniz, smul_eq_mul, hds] at hmul1
    calc dt (↑s⁻¹ : A)
        = (↑s⁻¹ * (s : A)) * dt (↑s⁻¹ : A) := by rw [s.inv_mul, one_mul]
      _ = ↑s⁻¹ * ((s : A) * dt (↑s⁻¹ : A) + ↑s⁻¹ * ((s : A) * (halfCoeff A * trB))) -
            ↑s⁻¹ * (↑s⁻¹ * (s : A)) * (halfCoeff A * trB) := by ring
      _ = ↑s⁻¹ * 0 - ↑s⁻¹ * 1 * (halfCoeff A * trB) := by rw [hmul1, s.inv_mul]
      _ = -(↑s⁻¹ * (halfCoeff A * trB)) := by ring
  simp only [Derivation.leibniz, smul_eq_mul, hdP, hds_inv]
  ring

omit [Algebra ℚ A] [Algebra ℂ A] in
private theorem isPureBosonic_seriesDeriv {R : Type*} [CommRing R] [Algebra R A]
    (dt : Derivation R A A) {g : FormalBRSTSeries A n m} (hg : IsPureBosonic g) :
    IsPureBosonic (seriesDeriv dt g) := by
  rw [isPureBosonic_iff]
  intro idx
  obtain ⟨c, hc⟩ := isPureBosonic_iff.mp hg idx
  exact ⟨dt c, by rw [seriesDeriv_coeff, ← hc, ghostDeriv_algebraMap]⟩

omit [Algebra ℚ A] [Algebra ℂ A] in
private theorem isPureBosonic_partialX (k : Fin (n + m)) {g : FormalBRSTSeries A n m}
    (hg : IsPureBosonic g) :
    IsPureBosonic (partialX k g) := by
  rw [isPureBosonic_iff]
  intro idx
  rw [partialX_coeff]
  obtain ⟨c, hc⟩ := isPureBosonic_iff.mp hg (idx.1, idx.2 + Finsupp.single k 1)
  exact ⟨((idx.2 k + 1 : ℕ) : A) * c, by rw [← hc, map_mul, Algebra.smul_def]⟩

omit [Algebra ℚ A] [Algebra ℂ A] in
private theorem isPureBosonic_sum {ι : Type*} (S : Finset ι) (F : ι → FormalBRSTSeries A n m)
    (hF : ∀ i ∈ S, IsPureBosonic (F i)) :
    IsPureBosonic (∑ i ∈ S, F i) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    have hz : (0 : FormalBRSTSeries A n m) = ofCoeff (0 : A) := by
      rw [← algebraMap_eq_ofCoeff, map_zero]
    rw [Finset.sum_empty, hz]
    exact isPureBosonic_ofCoeff 0
  | insert a S ha ih =>
    rw [Finset.sum_insert ha]
    exact isPureBosonic_add (hF a (Finset.mem_insert_self a S))
      (ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))

omit [Algebra ℚ A] [Algebra ℂ A] in
private theorem isPureBosonic_sub {f g : FormalBRSTSeries A n m}
    (hf : IsPureBosonic f) (hg : IsPureBosonic g) :
    IsPureBosonic (f - g) := by
  rw [isPureBosonic_iff]
  intro idx
  obtain ⟨cf, hcf⟩ := isPureBosonic_iff.mp hf idx
  obtain ⟨cg, hcg⟩ := isPureBosonic_iff.mp hg idx
  exact ⟨cf - cg, by rw [sub_coeff, ← hcf, ← hcg, map_sub]⟩

omit [Algebra ℚ A] in
/-- Automatic critical-value constancy $\partial_t A_0 = 0$: when $f \in A[[x^1, \dots, x^n]]$,
$\phi^a \in A[[X^1, \dots, X^{n+m}]]$, the quadratic expansion
$f + \sum_a \lambda_a \phi^a - A_0 - \frac{1}{2} B_{ij} X^i X^j \in F_3$ holds, and
$\partial_t f = \sum_{k=1}^n W^k \partial_k f$ for $W^k \in F_0$, the scalar critical value $A_0$
satisfies $\partial_t A_0 = 0$. -/
theorem deriv_A0_eq_zero_of_quadratic_expansion {R : Type*} [CommRing R] [Algebra R A]
    (dt : Derivation R A A)
    {f : FormalBRSTSeries A n m} (hf : IsFormalPowerSeriesInX f)
    {φ : Fin m → FormalBRSTSeries A n m} (hφ : ∀ a, IsFormalPowerSeriesInX (φ a))
    {A₀ : A} {B : Matrix (Fin (n + m)) (Fin (n + m)) A}
    (hBoson : f + (∑ a : Fin m, varLambda a * φ a) - ofCoeff A₀ -
        halfSeries * (∑ i : Fin (n + m), ∑ j : Fin (n + m), ofCoeff (B i j) * varX i * varX j) ∈
      filtrationSubmodule 3)
    {W : Fin n → FormalBRSTSeries A n m} (hW : ∀ k, W k ∈ filtrationSubmodule 0)
    (hdf : seriesDeriv dt f = ∑ k : Fin n, W k * partialX (Fin.castAdd m k) f) :
    dt A₀ = 0 := by
  have hquad_mem2 :
      halfSeries * (∑ i : Fin (n + m), ∑ j : Fin (n + m),
        (ofCoeff (B i j) : FormalBRSTSeries A n m) * varX i * varX j) ∈
      filtrationSubmodule 2 := by
    have hh0 : (halfSeries : FormalBRSTSeries A n m) ∈ filtrationSubmodule 0 := by
      rw [halfSeries_def, mem_filtrationSubmodule_iff]
      intro idx hne
      have h0 : idx = (0, 0) := by
        by_contra hne0; exact hne (ofCoeff_coeff_of_ne hne0 _)
      subst h0; simp [bosonDeg_eq_two_mul_add_length]
    have hsum2 : (∑ i : Fin (n + m), ∑ j : Fin (n + m),
        (ofCoeff (B i j) : FormalBRSTSeries A n m) * varX i * varX j) ∈
        filtrationSubmodule 2 := by
      refine Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun j _ ↦ ?_
      have hc0 : (ofCoeff (B i j) : FormalBRSTSeries A n m) ∈ filtrationSubmodule 0 := by
        rw [mem_filtrationSubmodule_iff]
        intro idx hne
        have h0 : idx = (0, 0) := by
          by_contra hne0; exact hne (ofCoeff_coeff_of_ne hne0 _)
        subst h0; simp [bosonDeg_eq_two_mul_add_length]
      have hx1 : ∀ l : Fin (n + m),
          (varX l : FormalBRSTSeries A n m) ∈ filtrationSubmodule 1 := fun l ↦ by
        rw [varX_def, mem_filtrationSubmodule_iff]
        intro idx hne
        have h0 : idx = (0, Finsupp.single l 1) := by
          by_contra hne0; exact hne (monomial_coeff_of_ne hne0 _)
        subst h0; simp [bosonDeg_single_X]
      have h1 := mul_mem_filtrationSubmodule hc0 (hx1 i)
      have h2 := mul_mem_filtrationSubmodule h1 (hx1 j)
      simpa using h2
    simpa using mul_mem_filtrationSubmodule hh0 hsum2
  have hlam_mem1 : (∑ a : Fin m, varLambda a * φ a) ∈ filtrationSubmodule 1 := by
    refine Submodule.sum_mem _ fun a _ ↦ ?_
    have hl1 : (varLambda a : FormalBRSTSeries A n m) ∈ filtrationSubmodule 1 := by
      rw [varLambda_def, varX_def, mem_filtrationSubmodule_iff]
      intro idx hne
      have h0 : idx = (0, Finsupp.single (Fin.natAdd n a) 1) := by
        by_contra hne0; exact hne (monomial_coeff_of_ne hne0 _)
      subst h0; simp [bosonDeg_single_X]
    simpa using mul_mem_filtrationSubmodule hl1
      (isFormalPowerSeriesInX_mem_filtrationSubmodule_zero (hφ a))
  have hf00 : f.coeff (0, 0) = algebraMap A (GhostAlgebra A m) A₀ := by
    have hQ0 : (f + (∑ a : Fin m, varLambda a * φ a) - ofCoeff A₀ -
        halfSeries * (∑ i : Fin (n + m), ∑ j : Fin (n + m),
          ofCoeff (B i j) * varX i * varX j)).coeff (0, 0) = 0 := by
      by_contra hne
      have hd := mem_filtrationSubmodule_iff.mp hBoson (0, 0) hne
      simp [bosonDeg_eq_two_mul_add_length] at hd
    have hl0 : (∑ a : Fin m, varLambda a * φ a).coeff (0, 0) = 0 := by
      by_contra hne
      have hd := mem_filtrationSubmodule_iff.mp hlam_mem1 (0, 0) hne
      simp [bosonDeg_eq_two_mul_add_length] at hd
    have hq0 : (halfSeries * (∑ i : Fin (n + m), ∑ j : Fin (n + m),
        (ofCoeff (B i j) : FormalBRSTSeries A n m) * varX i * varX j)).coeff (0, 0) = 0 := by
      by_contra hne
      have hd := mem_filtrationSubmodule_iff.mp hquad_mem2 (0, 0) hne
      simp [bosonDeg_eq_two_mul_add_length] at hd
    rw [sub_coeff, sub_coeff, add_coeff, hl0, hq0, add_zero, sub_zero,
      ofCoeff_def, monomial_coeff_self, sub_eq_zero] at hQ0
    exact hQ0
  have hf_lin0 : ∀ k : Fin n,
      f.coeff (0, Finsupp.single (Fin.castAdd m k) 1) = 0 := by
    intro k
    let idxk : BosonIndex n m := (0, Finsupp.single (Fin.castAdd m k) 1)
    have hdegk : bosonDeg idxk = 1 := by simp [idxk, bosonDeg_single_X]
    have hQk : (f + (∑ a : Fin m, varLambda a * φ a) - ofCoeff A₀ -
        halfSeries * (∑ i : Fin (n + m), ∑ j : Fin (n + m),
          ofCoeff (B i j) * varX i * varX j)).coeff idxk = 0 := by
      by_contra hne
      have hd := mem_filtrationSubmodule_iff.mp hBoson idxk hne
      omega
    have hqk : (halfSeries * (∑ i : Fin (n + m), ∑ j : Fin (n + m),
        (ofCoeff (B i j) : FormalBRSTSeries A n m) * varX i * varX j)).coeff idxk = 0 := by
      by_contra hne
      have hd := mem_filtrationSubmodule_iff.mp hquad_mem2 idxk hne
      omega
    have hofk : (ofCoeff A₀ : FormalBRSTSeries A n m).coeff idxk = 0 := by
      refine ofCoeff_coeff_of_ne ?_ A₀
      intro heq
      have h1 := congrArg (fun p : BosonIndex n m ↦ p.2 (Fin.castAdd m k)) heq
      simp [idxk] at h1
    have hlamk : (∑ a : Fin m, varLambda a * φ a).coeff idxk = 0 := by
      rw [sum_coeff]
      refine Finset.sum_eq_zero fun a _ ↦ ?_
      rw [mul_coeff (varLambda a) (φ a) idxk]
      refine Finset.sum_eq_zero fun p hp ↦ ?_
      simp only [Finset.mem_filter] at hp
      by_cases hp1 : (varLambda a : FormalBRSTSeries A n m).coeff p.1 = 0
      · rw [hp1, zero_mul]
      · exfalso
        have hp1_eq : p.1 = (0, Finsupp.single (Fin.natAdd n a) 1) := by
          rw [varLambda_def, varX_def] at hp1
          by_contra hne0; exact hp1 (monomial_coeff_of_ne hne0 _)
        have heval := congrArg (fun q : BosonIndex n m ↦ q.2 (Fin.natAdd n a)) hp.2
        rw [Prod.snd_add, hp1_eq] at heval
        have hsum_eval : ((0 : ℤ), Finsupp.single (Fin.natAdd n a) 1).2 (Fin.natAdd n a) +
            p.2.2 (Fin.natAdd n a) = 1 + p.2.2 (Fin.natAdd n a) := by simp
        have hne_fin : Fin.castAdd m k ≠ Fin.natAdd n a := by
          intro h; have hv := congrArg Fin.val h; simp at hv; omega
        have hidx_eval : idxk.2 (Fin.natAdd n a) = 0 :=
          Finsupp.single_eq_of_ne hne_fin.symm
        change ((0 : ℤ), Finsupp.single (Fin.natAdd n a) 1).2 (Fin.natAdd n a) +
          p.2.2 (Fin.natAdd n a) = idxk.2 (Fin.natAdd n a) at heval
        rw [hsum_eval, hidx_eval] at heval
        omega
    rw [sub_coeff, sub_coeff, add_coeff, hlamk, hofk, hqk, add_zero, sub_zero, sub_zero] at hQk
    exact hQk
  have hp_mem1 : ∀ k : Fin n, partialX (Fin.castAdd m k) f ∈ filtrationSubmodule 1 := by
    intro k
    rw [mem_filtrationSubmodule_iff]
    intro idx hne
    rw [partialX_coeff] at hne
    have hf_ne : f.coeff (idx.1, idx.2 + Finsupp.single (Fin.castAdd m k) 1) ≠ 0 :=
      fun h0 ↦ hne (by rw [h0, smul_zero])
    have h1 : idx.1 = 0 := by
      by_contra h10
      exact hf_ne ((isFormalPowerSeriesInX_iff.mp hf).2
        (idx.1, idx.2 + Finsupp.single (Fin.castAdd m k) 1) h10)
    by_cases h2 : idx.2 = 0
    · exfalso
      have hidx0 : (idx.1, idx.2 + Finsupp.single (Fin.castAdd m k) 1) =
          (0, Finsupp.single (Fin.castAdd m k) 1) := by rw [h1, h2, zero_add]
      rw [hidx0] at hf_ne
      exact hf_ne (hf_lin0 k)
    · obtain ⟨j, hj⟩ : ∃ j, idx.2 j ≠ 0 := by
        by_contra hall; push Not at hall; exact h2 (Finsupp.ext hall)
      have hlen : 0 < (finsuppList idx.2).length := by
        rw [finsuppList_length]
        exact Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _)
          ⟨j, Finset.mem_univ j, Nat.pos_of_ne_zero hj⟩
      rw [bosonDeg_eq_two_mul_add_length, h1]
      omega
  have hrhs_mem1 : (∑ k : Fin n, W k * partialX (Fin.castAdd m k) f) ∈ filtrationSubmodule 1 :=
    Submodule.sum_mem _ fun k _ ↦ by
      simpa using mul_mem_filtrationSubmodule (hW k) (hp_mem1 k)
  have hrhs_00 : (seriesDeriv dt f).coeff (0, 0) = 0 := by
    rw [hdf]
    by_contra hne
    have hd := mem_filtrationSubmodule_iff.mp hrhs_mem1 (0, 0) hne
    simp [bosonDeg_eq_two_mul_add_length] at hd
  rw [seriesDeriv_coeff, hf00, ghostDeriv_algebraMap] at hrhs_00
  have hrepr := congrArg (fun u ↦ ((ghostGenBasis A m).ExteriorAlgebra.repr u) ∅) hrhs_00
  have hempty : (ghostGenBasis A m).ExteriorAlgebra ∅ = 1 := by
    rw [(ghostGenBasis A m).exteriorAlgebra_eq_prod_map_sort]; simp
  simpa [Algebra.algebraMap_eq_smul_one, ← hempty, LinearEquiv.map_smul,
    Module.Basis.repr_self] using hrepr

omit [Algebra ℚ A] in
private theorem seriesDeriv_freeActionPart (dt : Derivation ℂ A A)
    (B : Matrix (Fin (n + m)) (Fin (n + m)) A) (P : Matrix (Fin m) (Fin m) A)
    {A₀ : A} (hdA₀ : dt A₀ = 0) :
    seriesDeriv dt
      (iOverH * ofCoeff A₀ +
        iOverH * (halfSeries *
          ∑ i : Fin (n + m), ∑ j : Fin (n + m), ofCoeff (B i j) * varX i * varX j) +
        ∑ a : Fin m, ∑ b : Fin m, varC a * varCBar b * ofCoeff (P a b)) =
    -halfSeries * invIH *
      (∑ i : Fin (n + m), ∑ j : Fin (n + m), ofCoeff (dt (B i j)) * varX i * varX j) +
    ∑ a : Fin m, ∑ b : Fin m, varC a * varCBar b * ofCoeff (dt (P a b)) := by
  rw [map_add, map_add]
  have hi0 : seriesDeriv dt (iOverH : FormalBRSTSeries A n m) = 0 := by
    rw [iOverH_def, iSeries_def, seriesDeriv_mul, seriesDeriv_ofCoeff, deriv_iCoeff_eq_zero,
      seriesDeriv_varHInv, mul_zero, add_zero, ← algebraMap_eq_ofCoeff, map_zero, zero_mul]
  have hh0 : seriesDeriv dt (halfSeries : FormalBRSTSeries A n m) = 0 := by
    rw [halfSeries_def, seriesDeriv_ofCoeff, halfCoeff_def, Derivation.map_algebraMap,
      ← algebraMap_eq_ofCoeff, map_zero]
  have h1 : seriesDeriv dt (iOverH * ofCoeff A₀ : FormalBRSTSeries A n m) = 0 := by
    rw [seriesDeriv_mul, hi0, seriesDeriv_ofCoeff, hdA₀, zero_mul, zero_add,
      ← algebraMap_eq_ofCoeff, map_zero, mul_zero]
  have h2 : seriesDeriv dt
      (iOverH * (halfSeries *
        ∑ i : Fin (n + m), ∑ j : Fin (n + m),
          (ofCoeff (B i j) : FormalBRSTSeries A n m) * varX i * varX j)) =
      -halfSeries * invIH *
        ∑ i : Fin (n + m), ∑ j : Fin (n + m), ofCoeff (dt (B i j)) * varX i * varX j := by
    rw [seriesDeriv_mul, hi0, zero_mul, zero_add, seriesDeriv_mul, hh0, zero_mul, zero_add,
      ← mul_assoc]
    have hcoeff_eq : (iOverH * halfSeries : FormalBRSTSeries A n m) = -halfSeries * invIH := by
      rw [invIH_def, mul_neg, neg_mul, neg_neg]
      exact (commute_of_mem_paritySubmodule_zero iOverH_mem_paritySubmodule_zero _).eq
    rw [hcoeff_eq, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [seriesDeriv_mul, seriesDeriv_mul, seriesDeriv_ofCoeff, seriesDeriv_varX, seriesDeriv_varX,
      mul_zero, add_zero, mul_zero, add_zero]
  have h3 : seriesDeriv dt
      (∑ a : Fin m, ∑ b : Fin m,
        (varC a : FormalBRSTSeries A n m) * varCBar b * ofCoeff (P a b)) =
      ∑ a : Fin m, ∑ b : Fin m, varC a * varCBar b * ofCoeff (dt (P a b)) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [seriesDeriv_mul, seriesDeriv_mul, seriesDeriv_varC, seriesDeriv_varCBar,
      seriesDeriv_ofCoeff, zero_mul, mul_zero, add_zero, zero_mul, zero_add]
  rw [h1, h2, h3, zero_add]

omit [Algebra ℚ A] [Algebra ℂ A] in
private theorem exp_variational_cancel_ident
    {E dS G dG qB qF : FormalBRSTSeries A n m} (hE : E ∈ paritySubmodule 0) :
    (E * (dS - (qB + qF)) * G + E * dG) + qB * (E * G) + qF * (E * G) =
      E * (dS * G + dG) := by
  have hcB : qB * (E * G) = E * qB * G := by
    rw [← mul_assoc qB E G, (commute_of_mem_paritySubmodule_zero hE qB).symm.eq]
  have hcF : qF * (E * G) = E * qF * G := by
    rw [← mul_assoc qF E G, (commute_of_mem_paritySubmodule_zero hE qF).symm.eq]
  rw [hcB, hcF]
  simp only [mul_sub, mul_add, sub_mul, add_mul, mul_assoc]
  abel

omit [Algebra ℚ A] in
private theorem seriesDeriv_faddeevPopovAction_decomp (dt : Derivation ℂ A A)
    {fStruct : Fin m → Fin m → Fin m → A}
    {D : Fin m → Fin (n + m) → FormalBRSTSeries A n m}
    (hD : ∀ a j, IsPureBosonic (D a j))
    (hD_lam : ∀ a b : Fin m, D a (Fin.natAdd n b) = 0)
    {f : FormalBRSTSeries A n m}
    {φ : Fin m → FormalBRSTSeries A n m} (hφ : ∀ a, IsPureBosonic (φ a))
    {g : FormalBRSTSeries A n m}
    {W : Fin n → FormalBRSTSeries A n m} (hW_bos : ∀ k, IsPureBosonic (W k))
    (hdf : seriesDeriv dt f = ∑ k : Fin n, W k * partialX (Fin.castAdd m k) f)
    (hdg : seriesDeriv dt g = ∑ k : Fin n, partialX (Fin.castAdd m k) (W k * g))
    (hdD : ∀ (a : Fin m) (j : Fin n),
      seriesDeriv dt (D a (Fin.castAdd m j)) =
        ∑ k : Fin n,
          (W k * partialX (Fin.castAdd m k) (D a (Fin.castAdd m j)) -
            D a (Fin.castAdd m k) * partialX (Fin.castAdd m k) (W j))) :
    let u : Fin m → FormalBRSTSeries A n m := fun a ↦
      seriesDeriv dt (φ a) - ∑ k : Fin n, W k * partialX (Fin.castAdd m k) (φ a)
    let θ_u : FormalBRSTSeries A n m := ∑ b : Fin m, varCBar b * u b
    seriesDeriv dt (iOverHFaddeevPopovAction f φ (faddeevPopovOp D φ)) * g +
        seriesDeriv dt g =
      (∑ k : Fin n,
        (partialX (Fin.castAdd m k) (iOverHFaddeevPopovAction f φ (faddeevPopovOp D φ)) *
            (W k * g) +
          partialX (Fin.castAdd m k) (W k * g))) +
      (brstQC fStruct D θ_u + brstQD brstQDMultiplier θ_u) * g := by
  intro u θ_u
  have hD_even : ∀ a j, D a j ∈ paritySubmodule 0 := fun a j ↦
    isPureBosonic_mem_paritySubmodule_zero (hD a j)
  have hW_even : ∀ k, W k ∈ paritySubmodule 0 := fun k ↦
    isPureBosonic_mem_paritySubmodule_zero (hW_bos k)
  have hu_bos : ∀ b, IsPureBosonic (u b) := fun b ↦
    isPureBosonic_sub (isPureBosonic_seriesDeriv dt (hφ b))
      (isPureBosonic_sum Finset.univ _ fun k _ ↦
        isPureBosonic_mul (hW_bos k) (isPureBosonic_partialX _ (hφ b)))
  have hφ_decomp : ∀ b : Fin m,
      seriesDeriv dt (φ b) = (∑ k : Fin n, W k * partialX (Fin.castAdd m k) (φ b)) + u b :=
    fun b ↦ by dsimp only [u]; abel
  have hi0 : seriesDeriv dt (iOverH : FormalBRSTSeries A n m) = 0 := by
    rw [iOverH_def, iSeries_def, seriesDeriv_mul, seriesDeriv_ofCoeff, deriv_iCoeff_eq_zero,
      seriesDeriv_varHInv, mul_zero, add_zero, ← algebraMap_eq_ofCoeff, map_zero, zero_mul]
  have hpi0 : ∀ k : Fin n, partialX (Fin.castAdd m k) (iOverH : FormalBRSTSeries A n m) = 0 := by
    intro k
    rw [iOverH_def, partialX_mul, iSeries_def, partialX_ofCoeff, partialX_varHInv,
      zero_mul, mul_zero, add_zero]
  have hplam0 : ∀ (k : Fin n) (a : Fin m),
      partialX (Fin.castAdd m k) (varLambda a : FormalBRSTSeries A n m) = 0 := by
    intro k a
    have hne : Fin.natAdd n a ≠ Fin.castAdd m k := by
      intro h; have hv := congrArg Fin.val h; simp at hv; omega
    rw [varLambda_def, partialX_varX, ite_eq_right_iff.mpr fun h ↦ False.elim (hne h)]
  have hbos_part :
      seriesDeriv dt (iOverH * (f + ∑ a : Fin m, varLambda a * φ a)) =
        (∑ k : Fin n,
          partialX (Fin.castAdd m k) (iOverH * (f + ∑ a : Fin m, varLambda a * φ a)) * W k) +
        ∑ a : Fin m, iOverH * varLambda a * u a := by
    rw [seriesDeriv_mul, hi0, zero_mul, zero_add, map_add, hdf, map_sum]
    have hlam_d : (∑ a : Fin m, seriesDeriv dt (varLambda a * φ a)) =
        (∑ k : Fin n, W k * ∑ a : Fin m, varLambda a * partialX (Fin.castAdd m k) (φ a)) +
        ∑ a : Fin m, varLambda a * u a := by
      trans ∑ a : Fin m,
          ((∑ k : Fin n, W k * (varLambda a * partialX (Fin.castAdd m k) (φ a))) +
            varLambda a * u a)
      · refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [varLambda_def, seriesDeriv_mul, seriesDeriv_varX, zero_mul, zero_add, ← varLambda_def,
          hφ_decomp a, mul_add, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hc : Commute (varLambda a : FormalBRSTSeries A n m) (W k) := by
          rw [varLambda_def]
          exact commute_of_mem_paritySubmodule_zero (varX_mem_paritySubmodule_zero _) (W k)
        rw [← mul_assoc (varLambda a), hc.eq, mul_assoc]
      · rw [Finset.sum_add_distrib, Finset.sum_comm]
        congr 1
        exact Finset.sum_congr rfl fun k _ ↦ (Finset.mul_sum _ _ (W k)).symm
    rw [hlam_d, ← add_assoc, mul_add (iOverH : FormalBRSTSeries A n m) _
      (∑ a : Fin m, varLambda a * u a)]
    congr 1
    · rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← mul_add (W k), partialX_mul, hpi0 k, zero_mul, zero_add, map_add, map_sum]
      have hlam_p : (∑ a : Fin m, partialX (Fin.castAdd m k) (varLambda a * φ a)) =
          ∑ a : Fin m, varLambda a * partialX (Fin.castAdd m k) (φ a) := by
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [partialX_mul, hplam0 k a, zero_mul, zero_add]
      rw [hlam_p]
      have hcW : Commute (W k)
          (partialX (Fin.castAdd m k) f +
            ∑ a : Fin m, varLambda a * partialX (Fin.castAdd m k) (φ a)) :=
        commute_of_mem_paritySubmodule_zero (hW_even k) _
      rw [hcW.eq, ← mul_assoc]
    · rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ ↦ (mul_assoc _ _ _).symm
  have hL_entry : ∀ a b : Fin m,
      seriesDeriv dt (faddeevPopovOp D φ a b) =
        (∑ k : Fin n, partialX (Fin.castAdd m k) (faddeevPopovOp D φ a b) * W k) +
        faddeevPopovOp D u a b := by
    intro a b
    have hsplit_op : ∀ ψ : Fin m → FormalBRSTSeries A n m,
        faddeevPopovOp D ψ a b =
          ∑ j : Fin n, D a (Fin.castAdd m j) * partialX (Fin.castAdd m j) (ψ b) := by
      intro ψ
      rw [faddeevPopovOp_def, Fin.sum_univ_add]
      have htail0 : (∑ c : Fin m, D a (Fin.natAdd n c) * partialX (Fin.natAdd n c) (ψ b)) = 0 :=
        Finset.sum_eq_zero fun c _ ↦ by rw [hD_lam a c, zero_mul]
      rw [htail0, add_zero]
    rw [hsplit_op φ, hsplit_op u, map_sum]
    have hj_term : ∀ j : Fin n,
        seriesDeriv dt (D a (Fin.castAdd m j) * partialX (Fin.castAdd m j) (φ b)) =
          (∑ k : Fin n,
            W k * (partialX (Fin.castAdd m k) (D a (Fin.castAdd m j)) *
                partialX (Fin.castAdd m j) (φ b) +
              D a (Fin.castAdd m j) *
                partialX (Fin.castAdd m k) (partialX (Fin.castAdd m j) (φ b)))) +
          ((∑ k : Fin n,
              D a (Fin.castAdd m j) * partialX (Fin.castAdd m j) (W k) *
                partialX (Fin.castAdd m k) (φ b)) -
            (∑ k : Fin n,
              D a (Fin.castAdd m k) * partialX (Fin.castAdd m k) (W j) *
                partialX (Fin.castAdd m j) (φ b))) +
          D a (Fin.castAdd m j) * partialX (Fin.castAdd m j) (u b) := by
      intro j
      rw [seriesDeriv_mul, seriesDeriv_partialX_comm, hdD a j, hφ_decomp b, map_add, map_sum,
        mul_add (D a (Fin.castAdd m j)), Finset.sum_mul, Finset.mul_sum]
      have hsub_dist :
          (∑ k : Fin n,
            (W k * partialX (Fin.castAdd m k) (D a (Fin.castAdd m j)) -
              D a (Fin.castAdd m k) * partialX (Fin.castAdd m k) (W j)) *
              partialX (Fin.castAdd m j) (φ b)) =
          (∑ k : Fin n,
            W k * partialX (Fin.castAdd m k) (D a (Fin.castAdd m j)) *
              partialX (Fin.castAdd m j) (φ b)) -
          (∑ k : Fin n,
            D a (Fin.castAdd m k) * partialX (Fin.castAdd m k) (W j) *
              partialX (Fin.castAdd m j) (φ b)) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun k _ ↦ sub_mul _ _ _
      have hp_dist :
          (∑ k : Fin n,
            D a (Fin.castAdd m j) *
              partialX (Fin.castAdd m j) (W k * partialX (Fin.castAdd m k) (φ b))) =
          (∑ k : Fin n,
            D a (Fin.castAdd m j) * partialX (Fin.castAdd m j) (W k) *
              partialX (Fin.castAdd m k) (φ b)) +
          (∑ k : Fin n,
            W k * (D a (Fin.castAdd m j) *
              partialX (Fin.castAdd m k) (partialX (Fin.castAdd m j) (φ b)))) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [partialX_mul, partialX_comm (Fin.castAdd m j) (Fin.castAdd m k) (φ b), mul_add,
          ← mul_assoc (D a (Fin.castAdd m j)) (partialX (Fin.castAdd m j) (W k))]
        congr 1
        have hcW : Commute (D a (Fin.castAdd m j)) (W k) :=
          commute_of_mem_paritySubmodule_zero (hD_even a _) (W k)
        rw [← mul_assoc (D a (Fin.castAdd m j)) (W k), hcW.eq, mul_assoc]
      have hcomb_W :
          (∑ k : Fin n,
            W k * partialX (Fin.castAdd m k) (D a (Fin.castAdd m j)) *
              partialX (Fin.castAdd m j) (φ b)) +
          (∑ k : Fin n,
            W k * (D a (Fin.castAdd m j) *
              partialX (Fin.castAdd m k) (partialX (Fin.castAdd m j) (φ b)))) =
          ∑ k : Fin n,
            W k * (partialX (Fin.castAdd m k) (D a (Fin.castAdd m j)) *
                partialX (Fin.castAdd m j) (φ b) +
              D a (Fin.castAdd m j) *
                partialX (Fin.castAdd m k) (partialX (Fin.castAdd m j) (φ b))) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp only [mul_add, mul_assoc]
      rw [hsub_dist, hp_dist, ← hcomb_W]
      abel
    rw [Finset.sum_congr rfl fun j _ ↦ hj_term j, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_sub_distrib]
    have hcancel_DW :
        (∑ j : Fin n, ∑ k : Fin n,
          D a (Fin.castAdd m j) * partialX (Fin.castAdd m j) (W k) *
            partialX (Fin.castAdd m k) (φ b)) -
        (∑ j : Fin n, ∑ k : Fin n,
          D a (Fin.castAdd m k) * partialX (Fin.castAdd m k) (W j) *
            partialX (Fin.castAdd m j) (φ b)) = 0 := by
      rw [sub_eq_zero]
      exact Finset.sum_comm
    rw [hcancel_DW, add_zero]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.mul_sum, map_sum]
    have hp_op :
        (∑ j : Fin n,
          (partialX (Fin.castAdd m k) (D a (Fin.castAdd m j)) *
              partialX (Fin.castAdd m j) (φ b) +
            D a (Fin.castAdd m j) *
              partialX (Fin.castAdd m k) (partialX (Fin.castAdd m j) (φ b)))) =
        ∑ j : Fin n,
          partialX (Fin.castAdd m k)
            (D a (Fin.castAdd m j) * partialX (Fin.castAdd m j) (φ b)) :=
      Finset.sum_congr rfl fun j _ ↦ (partialX_mul _ _ _).symm
    rw [hp_op, (commute_of_mem_paritySubmodule_zero (hW_even k) _).eq]
  have hghost_part :
      seriesDeriv dt (∑ a : Fin m, ∑ b : Fin m, varC a * varCBar b * faddeevPopovOp D φ a b) =
        (∑ k : Fin n,
          partialX (Fin.castAdd m k)
            (∑ a : Fin m, ∑ b : Fin m, varC a * varCBar b * faddeevPopovOp D φ a b) * W k) +
        ∑ a : Fin m, ∑ b : Fin m, varC a * varCBar b * faddeevPopovOp D u a b := by
    have hd_lhs :
        seriesDeriv dt (∑ a : Fin m, ∑ b : Fin m, varC a * varCBar b * faddeevPopovOp D φ a b) =
        ∑ a : Fin m, ∑ b : Fin m,
          varC a * varCBar b *
            ((∑ k : Fin n, partialX (Fin.castAdd m k) (faddeevPopovOp D φ a b) * W k) +
              faddeevPopovOp D u a b) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [map_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [seriesDeriv_mul, seriesDeriv_mul, seriesDeriv_varC, seriesDeriv_varCBar, zero_mul,
        mul_zero, add_zero, zero_mul, zero_add, hL_entry a b]
    rw [hd_lhs]
    trans (∑ a : Fin m, ∑ b : Fin m, ∑ k : Fin n,
          varC a * varCBar b * partialX (Fin.castAdd m k) (faddeevPopovOp D φ a b) * W k) +
        ∑ a : Fin m, ∑ b : Fin m, varC a * varCBar b * faddeevPopovOp D u a b
    · simp_rw [mul_add, Finset.mul_sum, Finset.sum_add_distrib, ← mul_assoc]
    · congr 1
      trans ∑ k : Fin n, ∑ a : Fin m, ∑ b : Fin m,
          varC a * varCBar b * partialX (Fin.castAdd m k) (faddeevPopovOp D φ a b) * W k
      · rw [Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm]
        exact Finset.sum_comm
      · refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [partialX_mul, partialX_mul, partialX_varC, partialX_varCBar, zero_mul, mul_zero,
          add_zero, zero_mul, zero_add]
  have hbrst_theta :
      brstQC fStruct D θ_u + brstQD brstQDMultiplier θ_u =
        (∑ a : Fin m, iOverH * varLambda a * u a) +
          ∑ a : Fin m, ∑ b : Fin m, varC a * varCBar b * faddeevPopovOp D u a b := by
    have hQD_u :
        brstQD brstQDMultiplier θ_u = ∑ a : Fin m, iOverH * varLambda a * u a := by
      dsimp only [θ_u]
      rw [map_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      have hu_even : ∀ c, (brstQDMultiplier c : FormalBRSTSeries A n m) ∈ paritySubmodule 0 :=
        fun c ↦ isPureBosonic_mem_paritySubmodule_zero (isPureBosonic_brstQDMultiplier c)
      rw [brstQD_mul hu_even, brstQD_varCBar, brstQD_of_isPureBosonic _ (hu_bos b),
        mul_zero, add_zero, brstQDMultiplier_def]
    have hQC_u :
        brstQC fStruct D θ_u =
          ∑ a : Fin m, ∑ b : Fin m, varC a * varCBar b * faddeevPopovOp D u a b := by
      dsimp only [θ_u]
      rw [map_sum, Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [brstQC_mul fStruct hD_even, brstQC_varCBar, zero_mul, zero_add,
        seriesInvolute_eq_neg_of_mem_paritySubmodule_one (varCBar_mem_paritySubmodule_one b),
        brstQC_of_isPureBosonic fStruct D (hu_bos b)]
      have hop_sum :
          (∑ a : Fin m, ∑ l : Fin (n + m), varC a * D a l * partialX l (u b)) =
          ∑ a : Fin m, varC a * faddeevPopovOp D u a b := by
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [faddeevPopovOp_def, Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ ↦ mul_assoc _ _ _
      rw [hop_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      have hanti : (varCBar b : FormalBRSTSeries A n m) * varC a = -(varC a * varCBar b) :=
        anticommute_of_mem_paritySubmodule_one
          (varCBar_mem_paritySubmodule_one b) (varC_mem_paritySubmodule_one a)
      rw [neg_mul, ← mul_assoc, hanti, neg_mul, neg_neg]
    rw [hQC_u, hQD_u, add_comm]
  rw [iOverHFaddeevPopovAction_def, map_add, hbos_part, hghost_part, hdg, hbrst_theta]
  have hp_sum :
      ((∑ k : Fin n,
          partialX (Fin.castAdd m k) (iOverH * (f + ∑ a : Fin m, varLambda a * φ a)) * W k) +
        (∑ k : Fin n,
          partialX (Fin.castAdd m k)
            (∑ a : Fin m, ∑ b : Fin m, varC a * varCBar b * faddeevPopovOp D φ a b) * W k)) * g +
        (∑ k : Fin n, partialX (Fin.castAdd m k) (W k * g)) =
      ∑ k : Fin n,
        (partialX (Fin.castAdd m k)
            (iOverH * (f + ∑ a : Fin m, varLambda a * φ a) +
              ∑ a : Fin m, ∑ b : Fin m, varC a * varCBar b * faddeevPopovOp D φ a b) *
            (W k * g) +
          partialX (Fin.castAdd m k) (W k * g)) := by
    rw [← Finset.sum_add_distrib, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [map_add, add_mul, mul_assoc]
  rw [← hp_sum]
  simp only [add_mul]
  abel

/-- **Theorem 5.1 (`algebraicindependence`, general derivation form)**:
Under the Faddeev--Popov assumptions of Example 3.9, for any $\mathbb{C}$-linear derivation
`dt : Derivation ℂ A A` and coordinate-deformation generator $W^k \in A[[x^1, \dots, x^n]]$
($k = 1, \dots, n$) satisfying
$$\partial_t f = W^k \partial_k f, \qquad \partial_t g = \partial_k(W^k g), \qquad
  \partial_t D_a^l = W^k \partial_k D_a^l - D_a^k \partial_k W^l,$$
with no restriction on the variation $\partial_t \phi^a$ of the gauge-fixing functions, the formal
asymptotic expectation satisfies
$$\partial_t \left\langle \exp\left(\frac{i}{h} S_{\mathrm{int}}\right) g \right\rangle_{B, P} =
  \left(\frac{1}{2} (\partial_t B_{ij})(B^{-1})^{ij}
    - (P^{-1})_b^a \partial_t P_a^b\right)
  \left\langle \exp\left(\frac{i}{h} S_{\mathrm{int}}\right) g \right\rangle_{B, P}.$$ -/
theorem algebraic_gauge_fixing_independence (dt : Derivation ℂ A A)
    {B : Matrix (Fin (n + m)) (Fin (n + m)) A} (hB : B.IsSymm) (hBdet : IsUnit B.det)
    {P : Matrix (Fin m) (Fin m) A} (hPdet : IsUnit P.det)
    {fStruct : Fin m → Fin m → Fin m → A} (hLie : IsUnimodularLieStructure fStruct)
    {D : Fin m → Fin (n + m) → FormalBRSTSeries A n m}
    (hD : ∀ a j, IsPureBosonic (D a j))
    (hD_lam : ∀ a b : Fin m, D a (Fin.natAdd n b) = 0)
    (hAct : IsFormalLieAction fStruct D)
    {f : FormalBRSTSeries A n m} (hf : IsInvariantSeries D f)
    {φ : Fin m → FormalBRSTSeries A n m} (hφ : ∀ a, IsFormalPowerSeriesInX (φ a))
    {A₀ : A}
    (hBoson : f + (∑ a : Fin m, varLambda a * φ a) - ofCoeff A₀ -
        halfSeries * (∑ i : Fin (n + m), ∑ j : Fin (n + m), ofCoeff (B i j) * varX i * varX j) ∈
      filtrationSubmodule 3)
    (hGhost : ∀ a b : Fin m, faddeevPopovOp D φ a b - ofCoeff (P a b) ∈ filtrationSubmodule 1)
    {g : FormalBRSTSeries A n m} (hg : IsInvariantDensity D g)
    {W : Fin n → FormalBRSTSeries A n m} (hW : ∀ k, IsFormalPowerSeriesInBaseX (W k))
    (hdf : seriesDeriv dt f = ∑ k : Fin n, W k * partialX (Fin.castAdd m k) f)
    (hdg : seriesDeriv dt g = ∑ k : Fin n, partialX (Fin.castAdd m k) (W k * g))
    (hdD : ∀ (a : Fin m) (j : Fin n),
      seriesDeriv dt (D a (Fin.castAdd m j)) =
        ∑ k : Fin n,
          (W k * partialX (Fin.castAdd m k) (D a (Fin.castAdd m j)) -
            D a (Fin.castAdd m k) * partialX (Fin.castAdd m k) (W j))) :
    seriesDeriv dt
      (wickExpectation B P
        (expSeries (iOverHFaddeevPopovIntAction f φ (faddeevPopovOp D φ) A₀ B P) * g)) =
    ofCoeff
      (halfCoeff A *
        (∑ i : Fin (n + m), ∑ j : Fin (n + m), dt (B i j) * (B⁻¹) i j) -
        ∑ a : Fin m, ∑ b : Fin m, (P⁻¹) b a * dt (P a b)) *
      wickExpectation B P
        (expSeries (iOverHFaddeevPopovIntAction f φ (faddeevPopovOp D φ) A₀ B P) * g) := by
  let L := faddeevPopovOp D φ
  let Sint := iOverHFaddeevPopovIntAction f φ L A₀ B P
  have hSint : Sint ∈ filtrationSubmodule 1 :=
    iOverHFaddeevPopovIntAction_mem_filtrationSubmodule_one hBoson hGhost
  have hf_x : IsFormalPowerSeriesInX f := (isInvariantSeries_iff.mp hf).1
  have hφ_bos : ∀ a, IsPureBosonic (φ a) := fun a ↦ (isFormalPowerSeriesInX_iff.mp (hφ a)).1
  have hW_x : ∀ k, IsFormalPowerSeriesInX (W k) := fun k ↦ (isFormalPowerSeriesInBaseX_iff.mp
    (hW k)).1
  have hW_bos : ∀ k, IsPureBosonic (W k) := fun k ↦ (isFormalPowerSeriesInX_iff.mp (hW_x k)).1
  have hW_mem0 : ∀ k, W k ∈ filtrationSubmodule 0 := fun k ↦
    isFormalPowerSeriesInX_mem_filtrationSubmodule_zero (hW_x k)
  have hf_even : f ∈ paritySubmodule 0 :=
    isPureBosonic_mem_paritySubmodule_zero (isFormalPowerSeriesInX_iff.mp hf_x).1
  have hφ_even : ∀ a, φ a ∈ paritySubmodule 0 := fun a ↦
    isPureBosonic_mem_paritySubmodule_zero (hφ_bos a)
  have hL_even : ∀ a b, L a b ∈ paritySubmodule 0 := fun a b ↦ by
    dsimp only [L]
    rw [faddeevPopovOp_def]
    refine Submodule.sum_mem _ fun k _ ↦ ?_
    simpa using mul_mem_paritySubmodule (isPureBosonic_mem_paritySubmodule_zero (hD a k))
      (partialX_mem_paritySubmodule k (hφ_even b))
  have hSint_even : Sint ∈ paritySubmodule 0 :=
    iOverHFaddeevPopovIntAction_mem_paritySubmodule_zero A₀ B P hf_even hφ_even hL_even
  have hexp_even : expSeries Sint ∈ paritySubmodule 0 :=
    expSeries_mem_paritySubmodule_zero hSint_even
  have hdA₀ : dt A₀ = 0 :=
    deriv_A0_eq_zero_of_quadratic_expansion dt hf_x hφ hBoson hW_mem0 hdf
  rw [seriesDeriv_wickExpectation dt hB hBdet hPdet (expSeries Sint * g)]
  suffices hzero :
      wickExpectation B P
        (seriesDeriv dt (expSeries Sint * g) -
          halfSeries * invIH *
            (∑ i : Fin (n + m), ∑ j : Fin (n + m),
              ofCoeff (dt (B i j)) * varX i * varX j) * (expSeries Sint * g) +
          (∑ a : Fin m, ∑ b : Fin m,
              varC a * varCBar b * ofCoeff (dt (P a b))) * (expSeries Sint * g)) = 0 by
    rw [hzero, zero_add]
  have hd_prod :
      seriesDeriv dt (expSeries Sint * g) =
        expSeries Sint * seriesDeriv dt Sint * g + expSeries Sint * seriesDeriv dt g := by
    rw [seriesDeriv_mul,
      seriesDeriv_expSeries dt hSint (commute_of_mem_paritySubmodule_zero hSint_even _)]
  have hd_Sint :
      seriesDeriv dt Sint =
        seriesDeriv dt (iOverHFaddeevPopovAction f φ L) -
          (-halfSeries * invIH *
              (∑ i : Fin (n + m), ∑ j : Fin (n + m), ofCoeff (dt (B i j)) * varX i * varX j) +
            ∑ a : Fin m, ∑ b : Fin m, varC a * varCBar b * ofCoeff (dt (P a b))) := by
    dsimp only [Sint]
    rw [iOverHFaddeevPopovIntAction_eq_sub, map_sub, seriesDeriv_freeActionPart dt B P hdA₀]
  have hsub_eq :
      seriesDeriv dt (expSeries Sint * g) -
        halfSeries * invIH *
          (∑ i : Fin (n + m), ∑ j : Fin (n + m),
            ofCoeff (dt (B i j)) * varX i * varX j) * (expSeries Sint * g) +
        (∑ a : Fin m, ∑ b : Fin m,
            varC a * varCBar b * ofCoeff (dt (P a b))) * (expSeries Sint * g) =
      (seriesDeriv dt (expSeries Sint * g) +
        (-halfSeries * invIH *
          ∑ i : Fin (n + m), ∑ j : Fin (n + m),
            ofCoeff (dt (B i j)) * varX i * varX j) * (expSeries Sint * g)) +
        (∑ a : Fin m, ∑ b : Fin m,
            varC a * varCBar b * ofCoeff (dt (P a b))) * (expSeries Sint * g) := by
    rw [neg_mul, neg_mul, neg_mul, sub_eq_add_neg]
  rw [hsub_eq, hd_prod, hd_Sint, exp_variational_cancel_ident hexp_even]
  dsimp only [L]
  let θ_u : FormalBRSTSeries A n m :=
    ∑ b : Fin m, varCBar b * (seriesDeriv dt (φ b) -
      ∑ k : Fin n, W k * partialX (Fin.castAdd m k) (φ b))
  have hdecomp :
      seriesDeriv dt (iOverHFaddeevPopovAction f φ (faddeevPopovOp D φ)) * g +
        seriesDeriv dt g =
      (∑ k : Fin n,
        (partialX (Fin.castAdd m k) (iOverHFaddeevPopovAction f φ (faddeevPopovOp D φ)) *
            (W k * g) +
          partialX (Fin.castAdd m k) (W k * g))) +
      (brstQC fStruct D θ_u + brstQD brstQDMultiplier θ_u) * g :=
    seriesDeriv_faddeevPopovAction_decomp (fStruct := fStruct) dt hD hD_lam hφ_bos hW_bos
      hdf hdg hdD
  rw [hdecomp, mul_add, map_add]
  have hpart_zero :
      wickExpectation B P
        (expSeries Sint * ∑ k : Fin n,
          (partialX (Fin.castAdd m k) (iOverHFaddeevPopovAction f φ (faddeevPopovOp D φ)) *
              (W k * g) +
            partialX (Fin.castAdd m k) (W k * g))) = 0 := by
    rw [Finset.mul_sum, map_sum]
    exact Finset.sum_eq_zero fun k _ ↦
      wickExpectation_exp_partialX_lemma hB hBdet P hf_even hφ_even hL_even hSint
        (Fin.castAdd m k) (W k * g)
  have hbrst_zero :
      wickExpectation B P
        (expSeries Sint * ((brstQC fStruct D θ_u + brstQD brstQDMultiplier θ_u) * g)) = 0 := by
    rw [← mul_assoc]
    exact wickExpectation_exp_brst_sum_lemma hB hBdet hPdet hLie hD hD_lam hAct hf hφ_bos hSint
      hg θ_u
  rw [hpart_zero, zero_add]
  exact hbrst_zero

/-- **Theorem 5.1 (`algebraicindependence`, normalized square-root form)**:
Choosing a unit square root $s \in A^\times$ with $s^2 = \det B$, the normalized formal asymptotic
series satisfies
$$\partial_t \left(\frac{\det P}{\sqrt{\det B}}
  \left\langle \exp\left(\frac{i}{h} S_{\mathrm{int}}\right) g \right\rangle_{B, P}\right) = 0.$$
-/
theorem algebraic_gauge_fixing_independence_normalized (dt : Derivation ℂ A A)
    {B : Matrix (Fin (n + m)) (Fin (n + m)) A} (hB : B.IsSymm) (hBdet : IsUnit B.det)
    {P : Matrix (Fin m) (Fin m) A} (hPdet : IsUnit P.det)
    {s : Aˣ} (hs : (s : A) ^ 2 = B.det)
    {fStruct : Fin m → Fin m → Fin m → A} (hLie : IsUnimodularLieStructure fStruct)
    {D : Fin m → Fin (n + m) → FormalBRSTSeries A n m}
    (hD : ∀ a j, IsPureBosonic (D a j))
    (hD_lam : ∀ a b : Fin m, D a (Fin.natAdd n b) = 0)
    (hAct : IsFormalLieAction fStruct D)
    {f : FormalBRSTSeries A n m} (hf : IsInvariantSeries D f)
    {φ : Fin m → FormalBRSTSeries A n m} (hφ : ∀ a, IsFormalPowerSeriesInX (φ a))
    {A₀ : A}
    (hBoson : f + (∑ a : Fin m, varLambda a * φ a) - ofCoeff A₀ -
        halfSeries * (∑ i : Fin (n + m), ∑ j : Fin (n + m), ofCoeff (B i j) * varX i * varX j) ∈
      filtrationSubmodule 3)
    (hGhost : ∀ a b : Fin m, faddeevPopovOp D φ a b - ofCoeff (P a b) ∈ filtrationSubmodule 1)
    {g : FormalBRSTSeries A n m} (hg : IsInvariantDensity D g)
    {W : Fin n → FormalBRSTSeries A n m} (hW : ∀ k, IsFormalPowerSeriesInBaseX (W k))
    (hdf : seriesDeriv dt f = ∑ k : Fin n, W k * partialX (Fin.castAdd m k) f)
    (hdg : seriesDeriv dt g = ∑ k : Fin n, partialX (Fin.castAdd m k) (W k * g))
    (hdD : ∀ (a : Fin m) (j : Fin n),
      seriesDeriv dt (D a (Fin.castAdd m j)) =
        ∑ k : Fin n,
          (W k * partialX (Fin.castAdd m k) (D a (Fin.castAdd m j)) -
            D a (Fin.castAdd m k) * partialX (Fin.castAdd m k) (W j))) :
    seriesDeriv dt
      (ofCoeff (P.det * ↑s⁻¹) *
        wickExpectation B P
          (expSeries (iOverHFaddeevPopovIntAction f φ (faddeevPopovOp D φ) A₀ B P) * g)) = 0 := by
  have hmain := algebraic_gauge_fixing_independence dt hB hBdet hPdet hLie hD hD_lam hAct hf hφ
    hBoson hGhost hg hW hdf hdg hdD
  have hnorm := deriv_det_mul_inv_sqrt_det dt hB hBdet hPdet hs
  let Z := wickExpectation B P
    (expSeries (iOverHFaddeevPopovIntAction f φ (faddeevPopovOp D φ) A₀ B P) * g)
  let trDiff : A :=
    halfCoeff A * (∑ i : Fin (n + m), ∑ j : Fin (n + m), dt (B i j) * (B⁻¹) i j) -
      ∑ a : Fin m, ∑ b : Fin m, (P⁻¹) b a * dt (P a b)
  change seriesDeriv dt (ofCoeff (P.det * ↑s⁻¹) * Z) = 0
  change seriesDeriv dt Z = ofCoeff trDiff * Z at hmain
  change dt (P.det * ↑s⁻¹) = -(P.det * ↑s⁻¹) * trDiff at hnorm
  rw [seriesDeriv_mul, seriesDeriv_ofCoeff, hnorm, hmain, ← mul_assoc, ← algebraMap_eq_ofCoeff,
    ← algebraMap_eq_ofCoeff, ← algebraMap_eq_ofCoeff, ← map_mul, ← add_mul, ← map_add]
  have hzero : -(P.det * ↑s⁻¹) * trDiff + P.det * ↑s⁻¹ * trDiff = 0 := by ring
  rw [hzero, map_zero, zero_mul]

/-- **Theorem 5.1 (`algebraicindependence`, specialized to $A = C^\infty(I, \mathbb{C})$)**:
Smooth 1-parameter family form on an open set $I \subseteq \mathbb{R}$. -/
theorem smooth_algebraic_gauge_fixing_independence {I : Set ℝ} (hI : IsOpen I)
    {B : Matrix (Fin (n + m)) (Fin (n + m)) (SmoothComplexOn I)}
    (hB : B.IsSymm) (hBdet : IsUnit B.det)
    {P : Matrix (Fin m) (Fin m) (SmoothComplexOn I)} (hPdet : IsUnit P.det)
    {fStruct : Fin m → Fin m → Fin m → SmoothComplexOn I}
    (hLie : IsUnimodularLieStructure fStruct)
    {D : Fin m → Fin (n + m) → FormalBRSTSeries (SmoothComplexOn I) n m}
    (hD : ∀ a j, IsPureBosonic (D a j))
    (hD_lam : ∀ a b : Fin m, D a (Fin.natAdd n b) = 0)
    (hAct : IsFormalLieAction fStruct D)
    {f : FormalBRSTSeries (SmoothComplexOn I) n m} (hf : IsInvariantSeries D f)
    {φ : Fin m → FormalBRSTSeries (SmoothComplexOn I) n m}
    (hφ : ∀ a, IsFormalPowerSeriesInX (φ a))
    {A₀ : SmoothComplexOn I}
    (hBoson : f + (∑ a : Fin m, varLambda a * φ a) - ofCoeff A₀ -
        halfSeries * (∑ i : Fin (n + m), ∑ j : Fin (n + m), ofCoeff (B i j) * varX i * varX j) ∈
      filtrationSubmodule 3)
    (hGhost : ∀ a b : Fin m, faddeevPopovOp D φ a b - ofCoeff (P a b) ∈ filtrationSubmodule 1)
    {g : FormalBRSTSeries (SmoothComplexOn I) n m} (hg : IsInvariantDensity D g)
    {W : Fin n → FormalBRSTSeries (SmoothComplexOn I) n m}
    (hW : ∀ k, IsFormalPowerSeriesInBaseX (W k))
    (hdf : seriesDeriv (smoothDeriv hI) f = ∑ k : Fin n, W k * partialX (Fin.castAdd m k) f)
    (hdg : seriesDeriv (smoothDeriv hI) g = ∑ k : Fin n, partialX (Fin.castAdd m k) (W k * g))
    (hdD : ∀ (a : Fin m) (j : Fin n),
      seriesDeriv (smoothDeriv hI) (D a (Fin.castAdd m j)) =
        ∑ k : Fin n,
          (W k * partialX (Fin.castAdd m k) (D a (Fin.castAdd m j)) -
            D a (Fin.castAdd m k) * partialX (Fin.castAdd m k) (W j))) :
    seriesDeriv (smoothDeriv hI)
      (wickExpectation B P
        (expSeries (iOverHFaddeevPopovIntAction f φ (faddeevPopovOp D φ) A₀ B P) * g)) =
    ofCoeff
      (halfCoeff (SmoothComplexOn I) *
        (∑ i : Fin (n + m), ∑ j : Fin (n + m), smoothDeriv hI (B i j) * (B⁻¹) i j) -
        ∑ a : Fin m, ∑ b : Fin m, (P⁻¹) b a * smoothDeriv hI (P a b)) *
      wickExpectation B P
        (expSeries (iOverHFaddeevPopovIntAction f φ (faddeevPopovOp D φ) A₀ B P) * g) :=
  algebraic_gauge_fixing_independence (smoothDeriv hI) hB hBdet hPdet hLie hD hD_lam hAct hf hφ
    hBoson hGhost hg hW hdf hdg hdD

/-- **Theorem 5.1 (`algebraicindependence`, normalized smooth square-root form on
$A = C^\infty(I, \mathbb{C})$)**: After choosing a smooth square root
$s \in C^\infty(I, \mathbb{C})$ with $s^2 = \det B$ (`IsUnit s` holds automatically from `hBdet`),
$$\frac{\partial}{\partial t}\left(\frac{\det P}{s}
  \left\langle \exp\left(\frac{i}{h} S_{\mathrm{int}}\right) g \right\rangle_{B, P}\right) = 0.$$ -/
theorem smooth_algebraic_gauge_fixing_independence_normalized {I : Set ℝ} (hI : IsOpen I)
    {B : Matrix (Fin (n + m)) (Fin (n + m)) (SmoothComplexOn I)}
    (hB : B.IsSymm) (hBdet : IsUnit B.det)
    {P : Matrix (Fin m) (Fin m) (SmoothComplexOn I)} (hPdet : IsUnit P.det)
    {s : SmoothComplexOn I} (hs : s ^ 2 = B.det)
    {fStruct : Fin m → Fin m → Fin m → SmoothComplexOn I}
    (hLie : IsUnimodularLieStructure fStruct)
    {D : Fin m → Fin (n + m) → FormalBRSTSeries (SmoothComplexOn I) n m}
    (hD : ∀ a j, IsPureBosonic (D a j))
    (hD_lam : ∀ a b : Fin m, D a (Fin.natAdd n b) = 0)
    (hAct : IsFormalLieAction fStruct D)
    {f : FormalBRSTSeries (SmoothComplexOn I) n m} (hf : IsInvariantSeries D f)
    {φ : Fin m → FormalBRSTSeries (SmoothComplexOn I) n m}
    (hφ : ∀ a, IsFormalPowerSeriesInX (φ a))
    {A₀ : SmoothComplexOn I}
    (hBoson : f + (∑ a : Fin m, varLambda a * φ a) - ofCoeff A₀ -
        halfSeries * (∑ i : Fin (n + m), ∑ j : Fin (n + m), ofCoeff (B i j) * varX i * varX j) ∈
      filtrationSubmodule 3)
    (hGhost : ∀ a b : Fin m, faddeevPopovOp D φ a b - ofCoeff (P a b) ∈ filtrationSubmodule 1)
    {g : FormalBRSTSeries (SmoothComplexOn I) n m} (hg : IsInvariantDensity D g)
    {W : Fin n → FormalBRSTSeries (SmoothComplexOn I) n m}
    (hW : ∀ k, IsFormalPowerSeriesInBaseX (W k))
    (hdf : seriesDeriv (smoothDeriv hI) f = ∑ k : Fin n, W k * partialX (Fin.castAdd m k) f)
    (hdg : seriesDeriv (smoothDeriv hI) g = ∑ k : Fin n, partialX (Fin.castAdd m k) (W k * g))
    (hdD : ∀ (a : Fin m) (j : Fin n),
      seriesDeriv (smoothDeriv hI) (D a (Fin.castAdd m j)) =
        ∑ k : Fin n,
          (W k * partialX (Fin.castAdd m k) (D a (Fin.castAdd m j)) -
            D a (Fin.castAdd m k) * partialX (Fin.castAdd m k) (W j))) :
    seriesDeriv (smoothDeriv hI)
      (ofCoeff (P.det * ↑(isUnit_of_sq_eq_det hBdet hs).unit⁻¹) *
        wickExpectation B P
          (expSeries (iOverHFaddeevPopovIntAction f φ (faddeevPopovOp D φ) A₀ B P) * g)) = 0 :=
  algebraic_gauge_fixing_independence_normalized (smoothDeriv hI) hB hBdet hPdet
    (s := (isUnit_of_sq_eq_det hBdet hs).unit) (by simpa using hs) hLie hD hD_lam hAct hf hφ
    hBoson hGhost hg hW hdf hdg hdD

/-- **Section 7 Appendix (`Appendix : Independence of the Choice of Coordinates`, trace form)**:
Under a smooth deformation of coordinates generated by $W^k \partial_k$ in which $f, g, D_a^l$ AND
the gauge-fixing functions $\phi^a$ vary by pullback ($\partial_t \phi^a = W^k \partial_k \phi^a$,
so $u^a = 0$), the hypothesis is strictly stronger than Theorem 5.1, so the asymptotic series
transforms by the determinant factor. -/
theorem coordinate_choice_independence (dt : Derivation ℂ A A)
    {B : Matrix (Fin (n + m)) (Fin (n + m)) A} (hB : B.IsSymm) (hBdet : IsUnit B.det)
    {P : Matrix (Fin m) (Fin m) A} (hPdet : IsUnit P.det)
    {fStruct : Fin m → Fin m → Fin m → A} (hLie : IsUnimodularLieStructure fStruct)
    {D : Fin m → Fin (n + m) → FormalBRSTSeries A n m}
    (hD : ∀ a j, IsPureBosonic (D a j))
    (hD_lam : ∀ a b : Fin m, D a (Fin.natAdd n b) = 0)
    (hAct : IsFormalLieAction fStruct D)
    {f : FormalBRSTSeries A n m} (hf : IsInvariantSeries D f)
    {φ : Fin m → FormalBRSTSeries A n m} (hφ : ∀ a, IsFormalPowerSeriesInX (φ a))
    {A₀ : A}
    (hBoson : f + (∑ a : Fin m, varLambda a * φ a) - ofCoeff A₀ -
        halfSeries * (∑ i : Fin (n + m), ∑ j : Fin (n + m), ofCoeff (B i j) * varX i * varX j) ∈
      filtrationSubmodule 3)
    (hGhost : ∀ a b : Fin m, faddeevPopovOp D φ a b - ofCoeff (P a b) ∈ filtrationSubmodule 1)
    {g : FormalBRSTSeries A n m} (hg : IsInvariantDensity D g)
    {W : Fin n → FormalBRSTSeries A n m} (hW : ∀ k, IsFormalPowerSeriesInBaseX (W k))
    (hdf : seriesDeriv dt f = ∑ k : Fin n, W k * partialX (Fin.castAdd m k) f)
    (hdg : seriesDeriv dt g = ∑ k : Fin n, partialX (Fin.castAdd m k) (W k * g))
    (hdD : ∀ (a : Fin m) (j : Fin n),
      seriesDeriv dt (D a (Fin.castAdd m j)) =
        ∑ k : Fin n,
          (W k * partialX (Fin.castAdd m k) (D a (Fin.castAdd m j)) -
            D a (Fin.castAdd m k) * partialX (Fin.castAdd m k) (W j)))
    (_hdφ : ∀ a : Fin m,
      seriesDeriv dt (φ a) = ∑ k : Fin n, W k * partialX (Fin.castAdd m k) (φ a)) :
    seriesDeriv dt
      (wickExpectation B P
        (expSeries (iOverHFaddeevPopovIntAction f φ (faddeevPopovOp D φ) A₀ B P) * g)) =
    ofCoeff
      (halfCoeff A *
        (∑ i : Fin (n + m), ∑ j : Fin (n + m), dt (B i j) * (B⁻¹) i j) -
        ∑ a : Fin m, ∑ b : Fin m, (P⁻¹) b a * dt (P a b)) *
      wickExpectation B P
        (expSeries (iOverHFaddeevPopovIntAction f φ (faddeevPopovOp D φ) A₀ B P) * g) :=
  algebraic_gauge_fixing_independence dt hB hBdet hPdet hLie hD hD_lam hAct hf hφ hBoson hGhost hg
    hW hdf hdg hdD

/-- **Section 7 Appendix (`Appendix : Independence of the Choice of Coordinates`,
normalized form)**: Under a smooth deformation of coordinates generated by $W^k \partial_k$
($\partial_t f = W^k \partial_k f$, $\partial_t g = \partial_k(W^k g)$,
$\partial_t D_a^l = W^k \partial_k D_a^l - D_a^k \partial_k W^l$,
$\partial_t \phi^a = W^k \partial_k \phi^a$), the normalized expansion is coordinate-independent:
$$\frac{\partial}{\partial t}\left(\frac{\det P}{\sqrt{\det B}}
  \left\langle \exp\left(\frac{i}{h} S_{\mathrm{int}}\right) g \right\rangle_{B, P}\right) = 0.$$
-/
theorem coordinate_choice_independence_normalized (dt : Derivation ℂ A A)
    {B : Matrix (Fin (n + m)) (Fin (n + m)) A} (hB : B.IsSymm) (hBdet : IsUnit B.det)
    {P : Matrix (Fin m) (Fin m) A} (hPdet : IsUnit P.det)
    {s : Aˣ} (hs : (s : A) ^ 2 = B.det)
    {fStruct : Fin m → Fin m → Fin m → A} (hLie : IsUnimodularLieStructure fStruct)
    {D : Fin m → Fin (n + m) → FormalBRSTSeries A n m}
    (hD : ∀ a j, IsPureBosonic (D a j))
    (hD_lam : ∀ a b : Fin m, D a (Fin.natAdd n b) = 0)
    (hAct : IsFormalLieAction fStruct D)
    {f : FormalBRSTSeries A n m} (hf : IsInvariantSeries D f)
    {φ : Fin m → FormalBRSTSeries A n m} (hφ : ∀ a, IsFormalPowerSeriesInX (φ a))
    {A₀ : A}
    (hBoson : f + (∑ a : Fin m, varLambda a * φ a) - ofCoeff A₀ -
        halfSeries * (∑ i : Fin (n + m), ∑ j : Fin (n + m), ofCoeff (B i j) * varX i * varX j) ∈
      filtrationSubmodule 3)
    (hGhost : ∀ a b : Fin m, faddeevPopovOp D φ a b - ofCoeff (P a b) ∈ filtrationSubmodule 1)
    {g : FormalBRSTSeries A n m} (hg : IsInvariantDensity D g)
    {W : Fin n → FormalBRSTSeries A n m} (hW : ∀ k, IsFormalPowerSeriesInBaseX (W k))
    (hdf : seriesDeriv dt f = ∑ k : Fin n, W k * partialX (Fin.castAdd m k) f)
    (hdg : seriesDeriv dt g = ∑ k : Fin n, partialX (Fin.castAdd m k) (W k * g))
    (hdD : ∀ (a : Fin m) (j : Fin n),
      seriesDeriv dt (D a (Fin.castAdd m j)) =
        ∑ k : Fin n,
          (W k * partialX (Fin.castAdd m k) (D a (Fin.castAdd m j)) -
            D a (Fin.castAdd m k) * partialX (Fin.castAdd m k) (W j)))
    (_hdφ : ∀ a : Fin m,
      seriesDeriv dt (φ a) = ∑ k : Fin n, W k * partialX (Fin.castAdd m k) (φ a)) :
    seriesDeriv dt
      (ofCoeff (P.det * ↑s⁻¹) *
        wickExpectation B P
          (expSeries (iOverHFaddeevPopovIntAction f φ (faddeevPopovOp D φ) A₀ B P) * g)) = 0 :=
  algebraic_gauge_fixing_independence_normalized dt hB hBdet hPdet hs hLie hD hD_lam hAct hf hφ
    hBoson hGhost hg hW hdf hdg hdD

end MainAlgebraicTheorem

end Papers.arxiv_2609_05872
