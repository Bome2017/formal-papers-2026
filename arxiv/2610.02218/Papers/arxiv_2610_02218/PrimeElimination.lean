module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hu Tan, Ying Zhang, "Fuglede's Conjecture
   for Cyclic Groups of Square-free Order", arXiv:2610.02218, https://arxiv.org/abs/2610.02218.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_02218.Defs

import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.NumberTheory.Cyclotomic.Basic
import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

/-!
# Cyclotomic Coefficient Comparison, Block-Matrix Rigidity, and Prime-Coordinate Elimination

This module develops the algebraic and matrix-theoretic core of prime-coordinate elimination in
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2610_02218.cyclotomic_coeff_comparison`: if a prime $P$ does not divide $n$
  and $b_0, \dots, b_{P-1} \in \mathbb{Q}(\zeta_n)$ satisfy $\sum_{j=0}^{P-1} b_j \zeta_P^{c j} = 0$
  for some $c \in (\mathbb{Z}/P\mathbb{Z}) \setminus \{0\}$, then $b_0 = \dots = b_{P-1}$.
* `Papers.arxiv_2610_02218.cyclotomicIntRing_isFree`,
  `Papers.arxiv_2610_02218.block_matrix_rigidity`: freeness of $\mathbb{Z}[\zeta_n]$ over
  $\mathbb{Z}$ and the noncommutative block-matrix rigidity theorem forcing the common
  off-diagonal block matrix $B$ over $\mathbb{Z}[\zeta_n]$ to vanish when $P$ is an odd prime not
  dividing $m$.
* `Papers.arxiv_2610_02218.prime_coordinate_elimination`: if $n \ge 1$, $P$ is an odd prime
  with $P \nmid n$, $P \nmid m$, and $(A, \Lambda)$ is an $m$-point product spectral pair in
  $\mathbb{Z}/n\mathbb{Z} \times \mathbb{Z}/P\mathbb{Z}$, then the projections onto
  $\mathbb{Z}/n\mathbb{Z}$ are injective and form an $m$-point cyclic spectral pair.
* `Papers.arxiv_2610_02218.abelian_prime_coordinate_elimination`: the analogous elimination
  theorem for $H \times \mathbb{Z}/P\mathbb{Z}$, where $H$ is a finite abelian group of
  exponent $e$ with $P \nmid e$ and $P \nmid m$.

## Source correspondence

* `Squarefree_Cyclic_Fuglede_for_Advances_2026-09-10.tex`,
  Section 2:
  * `\label{lem:coefficients}` -> `Papers.arxiv_2610_02218.cyclotomic_coeff_comparison`
  * `\label{lem:block-rigidity}` -> `Papers.arxiv_2610_02218.block_matrix_rigidity`
  * `\label{thm:eliminate}` -> `Papers.arxiv_2610_02218.prime_coordinate_elimination`
  * `\label{cor:abelian-elimination}` ->
    `Papers.arxiv_2610_02218.abelian_prime_coordinate_elimination`
  * `\label{rem:two}`: documented in module notes (the parity obstruction $m(P - 2) = 0$ when
    $P = 2$).

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix ComplexConjugate

namespace Papers.arxiv_2610_02218

/-! ### 1. Cyclotomic field degree and coefficient comparison -/

section CyclotomicCoefficients

open scoped Polynomial

private lemma isIntegral_zeta_rat {n : ℕ} [NeZero n] : IsIntegral ℚ (zeta n) :=
  ((isPrimitiveRoot_zeta (d := n)).isIntegral (NeZero.pos n)).tower_top

private lemma adjoin_zeta_toSubalgebra (n : ℕ) [NeZero n] :
    (cyclotomicRatField n).toSubalgebra = Algebra.adjoin ℚ ({zeta n} : Set ℂ) := by
  rw [cyclotomicRatField_def]
  exact IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic isIntegral_zeta_rat.isAlgebraic

private lemma isCyclotomicExtension_cyclotomicRatField (n : ℕ) [NeZero n] :
    IsCyclotomicExtension {n} ℚ (cyclotomicRatField n) := by
  have hcyc : IsCyclotomicExtension {n} ℚ (Algebra.adjoin ℚ ({zeta n} : Set ℂ)) :=
    (isPrimitiveRoot_zeta (d := n)).adjoin_isCyclotomicExtension ℚ
  have heq : (cyclotomicRatField n).toSubalgebra = Algebra.adjoin ℚ ({zeta n} : Set ℂ) :=
    adjoin_zeta_toSubalgebra n
  exact IsCyclotomicExtension.equiv {n} ℚ (Algebra.adjoin ℚ ({zeta n} : Set ℂ))
    (Subalgebra.equivOfEq _ _ heq).symm

/-- When $n \ge 1$, the cyclotomic field $\mathbb{Q}(\zeta_n) \subseteq \mathbb{C}$ has degree
$\varphi(n)$ over $\mathbb{Q}$. -/
theorem finrank_cyclotomicRatField (n : ℕ) [NeZero n] :
    Module.finrank ℚ (cyclotomicRatField n) = Nat.totient n := by
  have := isCyclotomicExtension_cyclotomicRatField n
  exact IsCyclotomicExtension.finrank (cyclotomicRatField n)
    (Polynomial.cyclotomic.irreducible_rat (NeZero.pos n))

/-- When $n \ge 1$ and $P$ is a prime not dividing $n$, the compositum
$\mathbb{Q}(\zeta_n, \zeta_P) = \mathbb{Q}(\zeta_{nP})$ has degree $\varphi(n P) = \varphi(n)(P-1)$
over $\mathbb{Q}$, hence degree $P - 1$ over $\mathbb{Q}(\zeta_n)$. -/
theorem finrank_cyclotomicRatField_sup_prime {n P : ℕ} [NeZero n] (hP : Nat.Prime P)
    (hndvd : ¬ P ∣ n) :
    Module.finrank (cyclotomicRatField n)
      (IntermediateField.extendScalars
        (le_sup_left : cyclotomicRatField n ≤ cyclotomicRatField n ⊔ cyclotomicRatField P)) =
      P - 1 := by
  have : NeZero P := ⟨hP.ne_zero⟩
  have : NeZero (n * P) := ⟨mul_ne_zero (NeZero.ne n) hP.ne_zero⟩
  have hcop : Nat.Coprime n P := (hP.coprime_iff_not_dvd.mpr hndvd).symm
  have := isCyclotomicExtension_cyclotomicRatField n
  have := isCyclotomicExtension_cyclotomicRatField P
  let F := (cyclotomicRatField n ⊔ cyclotomicRatField P : IntermediateField ℚ ℂ)
  have hcyc_lcm : IsCyclotomicExtension {n.lcm P} ℚ F :=
    IntermediateField.isCyclotomicExtension_lcm_sup ℚ ℂ n P (cyclotomicRatField n)
      (cyclotomicRatField P)
  have hcyc_prod : IsCyclotomicExtension {n * P} ℚ F := hcop.lcm_eq_mul ▸ hcyc_lcm
  have hfinF : Module.finrank ℚ F = Nat.totient (n * P) :=
    IsCyclotomicExtension.finrank F (Polynomial.cyclotomic.irreducible_rat (NeZero.pos (n * P)))
  have hfin_n : Module.finrank ℚ (cyclotomicRatField n) = Nat.totient n :=
    finrank_cyclotomicRatField n
  let Fext := IntermediateField.extendScalars
    (le_sup_left : cyclotomicRatField n ≤ F)
  have hmul : Module.finrank ℚ (cyclotomicRatField n) * Module.finrank (cyclotomicRatField n) Fext =
      Module.finrank ℚ Fext :=
    Module.finrank_mul_finrank ℚ (cyclotomicRatField n) Fext
  have hfinF' : Module.finrank ℚ Fext = Module.finrank ℚ F := rfl
  rw [hfinF', hfin_n, hfinF, Nat.totient_mul hcop, Nat.totient_prime hP] at hmul
  have hpos : 0 < Nat.totient n := Nat.totient_pos.mpr (NeZero.pos n)
  exact Nat.eq_of_mul_eq_mul_left hpos hmul

/-- Cyclotomic coefficient comparison: let $n \ge 1$, let $P$ be a prime not dividing $n$, and let
$c \in (\mathbb{Z}/P\mathbb{Z}) \setminus \{0\}$. If $b_0, \dots, b_{P-1} \in \mathbb{Q}(\zeta_n)$
satisfy $\sum_{j=0}^{P-1} b_j \zeta_P^{c j} = 0$, then $b_0 = \dots = b_{P-1}$. -/
theorem cyclotomic_coeff_comparison {n P : ℕ} [NeZero n] (hP : Nat.Prime P) (hndvd : ¬ P ∣ n)
    {c : ZMod P} (hc : c ≠ 0) {b : Fin P → ℂ} (hb : ∀ j, b j ∈ cyclotomicRatField n)
    (hsum : ∑ j : Fin P, b j * zeta P ^ (c.val * j.val) = 0) :
    ∀ j₁ j₂ : Fin P, b j₁ = b j₂ := by
  have : NeZero P := ⟨hP.ne_zero⟩
  have hc_lt : c.val < P := ZMod.val_lt c
  have hc_pos : 0 < c.val := by
    by_contra h0
    have hval0 : c.val = 0 := Nat.eq_zero_of_not_pos h0
    exact hc ((ZMod.val_eq_zero c).mp hval0)
  have hc_cop : Nat.Coprime c.val P :=
    (hP.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hc_pos hc_lt)).symm
  let η : ℂ := zeta P ^ c.val
  have hη : IsPrimitiveRoot η P := (isPrimitiveRoot_zeta (d := P)).pow_of_coprime c.val hc_cop
  let K := cyclotomicRatField n
  let F : IntermediateField ℚ ℂ := cyclotomicRatField n ⊔ cyclotomicRatField P
  let Fext := IntermediateField.extendScalars (le_sup_left : K ≤ F)
  have hζP_mem : zeta P ∈ Fext :=
    (le_sup_right : cyclotomicRatField P ≤ F) (zeta_mem_cyclotomicRatField P)
  have hη_mem : η ∈ Fext := pow_mem hζP_mem c.val
  let ηF : Fext := ⟨η, hη_mem⟩
  have hηF_prim : IsPrimitiveRoot ηF P := by
    change IsPrimitiveRoot (⟨η, hη_mem⟩ : F) P
    rw [← IsPrimitiveRoot.coe_submonoidClass_iff]
    exact hη
  have hfin_KF : Module.finrank K Fext = P - 1 := finrank_cyclotomicRatField_sup_prime hP hndvd
  have hηF_int : IsIntegral K ηF := (hηF_prim.isIntegral hP.pos).tower_top
  have hζP_F_mem : (⟨zeta P, hζP_mem⟩ : Fext) ∈ IntermediateField.adjoin K ({ηF} : Set Fext) := by
    obtain ⟨d, _, hd⟩ := hηF_prim.eq_pow_of_pow_eq_one
      (show (⟨zeta P, hζP_mem⟩ : Fext) ^ P = 1 from Subtype.ext zeta_pow_self)
    rw [← hd]
    exact pow_mem (IntermediateField.mem_adjoin_simple_self K ηF) d
  have hadj_top : IntermediateField.adjoin K ({ηF} : Set Fext) = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨x, hx⟩ _
    have hx_adjoin : x ∈ IntermediateField.adjoin K ({zeta P} : Set ℂ) := by
      have hsup : F = (IntermediateField.adjoin K ({zeta P} : Set ℂ)).restrictScalars ℚ := by
        rw [IntermediateField.restrictScalars_adjoin_eq_sup]
        change cyclotomicRatField n ⊔ cyclotomicRatField P = K ⊔ _
        rw [cyclotomicRatField_def]
        rfl
      change x ∈ F at hx
      rw [hsup] at hx
      exact hx
    let S := (IntermediateField.adjoin K ({ηF} : Set Fext)).map (IntermediateField.val Fext)
    suffices hmemS : x ∈ S by
      rcases (IntermediateField.mem_map _).mp hmemS with ⟨y, hy, hyx⟩
      have hy_eq : y = ⟨x, hx⟩ := Subtype.ext hyx
      exact hy_eq ▸ hy
    have hK_le : K ≤ S.restrictScalars ℚ := by
      intro k hk
      refine (IntermediateField.mem_map _).mpr ⟨algebraMap K Fext ⟨k, hk⟩,
        IntermediateField.algebraMap_mem _ _, rfl⟩
    have hζP_in : zeta P ∈ S :=
      (IntermediateField.mem_map _).mpr ⟨⟨zeta P, hζP_mem⟩, hζP_F_mem, rfl⟩
    have hsub : IntermediateField.adjoin K ({zeta P} : Set ℂ) ≤
        IntermediateField.extendScalars hK_le :=
      IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr hζP_in)
    exact hsub hx_adjoin
  have hmin_deg : (minpoly K ηF).natDegree = P - 1 := by
    rw [← IntermediateField.adjoin.finrank hηF_int, hadj_top, IntermediateField.finrank_top',
      hfin_KF]
  have hηF_cycl : Polynomial.aeval ηF (Polynomial.cyclotomic P K) = 0 := by
    rw [← Polynomial.map_cyclotomic_int P K, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map,
      Polynomial.map_map]
    change Polynomial.eval ηF ((Polynomial.cyclotomic P ℤ).map
      ((algebraMap K Fext).comp (algebraMap ℤ K))) = 0
    rw [← IsScalarTower.algebraMap_eq ℤ K Fext, algebraMap_int_eq,
      Polynomial.map_cyclotomic_int]
    exact hηF_prim.isRoot_cyclotomic hP.pos
  have hmin_eq : Polynomial.cyclotomic P K = minpoly K ηF := by
    refine Polynomial.eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hηF_int)
      (Polynomial.cyclotomic.monic P K) (minpoly.dvd K ηF hηF_cycl) ?_
    rw [hmin_deg, Polynomial.natDegree_cyclotomic, Nat.totient_prime hP]
  let Ppoly : K[X] := ∑ j : Fin P, Polynomial.C (⟨b j, hb j⟩ : K) * Polynomial.X ^ (j : ℕ)
  have hPpoly_eval : Polynomial.aeval ηF Ppoly = 0 := by
    apply Subtype.ext
    change (Fext.val.comp (Polynomial.aeval ηF)) Ppoly = 0
    simp only [Ppoly, map_sum, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
      AlgHom.comp_apply, IntermediateField.coe_val]
    convert hsum using 2 with j _
    change (algebraMap K Fext ⟨b j, hb j⟩ : ℂ) * η ^ (j : ℕ) =
      b j * zeta P ^ (c.val * j.val)
    rw [show (algebraMap K Fext ⟨b j, hb j⟩ : ℂ) = b j from rfl, ← pow_mul]
  have hcycl_dvd : Polynomial.cyclotomic P K ∣ Ppoly := by
    rw [hmin_eq]
    exact minpoly.dvd K ηF hPpoly_eval
  rcases hcycl_dvd with ⟨Q, hQ⟩
  have hdegP : Ppoly.degree ≤ ↑(P - 1) := by
    refine (Polynomial.degree_sum_le _ _).trans (Finset.sup_le fun j _ ↦ ?_)
    refine (Polynomial.degree_C_mul_X_pow_le _ _).trans (WithBot.coe_le_coe.mpr ?_)
    exact Nat.le_sub_one_of_lt j.2
  have hdegQ : Q.degree ≤ 0 := by
    by_cases hQ0 : Q = 0
    · simp [hQ0]
    have hdeg_sum : (Polynomial.cyclotomic P K).degree + Q.degree ≤ ↑(P - 1) := by
      rw [← Polynomial.degree_mul' (by
        rw [(Polynomial.cyclotomic.monic P K).leadingCoeff, one_mul]
        exact Polynomial.leadingCoeff_ne_zero.mpr hQ0), ← hQ]
      exact hdegP
    rw [Polynomial.degree_cyclotomic, Nat.totient_prime hP] at hdeg_sum
    exact (WithBot.add_le_add_iff_left (x := (↑(P - 1) : WithBot ℕ)) (by simp)).mp
      (by simpa using hdeg_sum)
  obtain ⟨q, hq⟩ := Polynomial.natDegree_eq_zero.mp
    (Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr hdegQ)
  have hPpoly_eq : Ppoly = Polynomial.C q * Polynomial.cyclotomic P K := by
    rw [hQ, ← hq, mul_comm]
  have : Fact P.Prime := ⟨hP⟩
  have hcoeff : ∀ j : Fin P, (⟨b j, hb j⟩ : K) = q := fun j ↦ by
    have h1 : Ppoly.coeff j.1 = (⟨b j, hb j⟩ : K) := by
      simp [Ppoly, Polynomial.coeff_X_pow, Fin.val_inj]
    have h2 : (Polynomial.C q * Polynomial.cyclotomic P K).coeff j.1 = q := by
      rw [Polynomial.coeff_C_mul, Polynomial.cyclotomic_prime K P]
      simp [Polynomial.coeff_X_pow, Finset.mem_range.mpr j.2]
    rw [← h1, hPpoly_eq, h2]
  intro j₁ j₂
  have hEq : (⟨b j₁, hb j₁⟩ : K) = (⟨b j₂, hb j₂⟩ : K) := (hcoeff j₁).trans (hcoeff j₂).symm
  exact congrArg Subtype.val hEq

end CyclotomicCoefficients

/-! ### 2. Freeness of $\mathbb{Z}[\zeta_n]$ and noncommutative block-matrix rigidity -/

section BlockRigidity

/-- When $n \ge 1$, the minimal polynomial of $\zeta_n$ over $\mathbb{Z}$ is the $n$-th
cyclotomic polynomial $\Phi_n$, so `cyclotomicIntRing n` has the $\mathbb{Z}$-power basis
$1, \zeta_n, \dots, \zeta_n^{\varphi(n) - 1}$ and is free over $\mathbb{Z}$. -/
noncomputable def cyclotomicIntRingPowerBasis (n : ℕ) [NeZero n] :
    PowerBasis ℤ (cyclotomicIntRing n) :=
  Algebra.adjoin.powerBasis' ((isPrimitiveRoot_zeta (d := n)).isIntegral (NeZero.pos n))

theorem cyclotomicIntRingPowerBasis_dim (n : ℕ) [NeZero n] :
    (cyclotomicIntRingPowerBasis n).dim = Nat.totient n := by
  rw [cyclotomicIntRingPowerBasis, Algebra.adjoin.powerBasis'_dim,
    ← Polynomial.cyclotomic_eq_minpoly (isPrimitiveRoot_zeta (d := n)) (NeZero.pos n),
    Polynomial.natDegree_cyclotomic]

theorem cyclotomicIntRing_isFree (n : ℕ) [NeZero n] : Module.Free ℤ (cyclotomicIntRing n) :=
  Module.Free.of_basis (cyclotomicIntRingPowerBasis n).basis

/-- In any free $\mathbb{Z}$-module $M$, if $P \ge 2$ and $P^r \mid x$ in $M$ for every $r \ge 0$,
then $x = 0$. -/
private lemma eq_zero_of_forall_prime_pow_dvd {M : Type*} [AddCommGroup M] [Module ℤ M]
    [Module.Free ℤ M] {P : ℕ} (hP : Nat.Prime P) {x : M}
    (hdvd : ∀ r : ℕ, ∃ y : M, x = (P ^ r : ℤ) • y) : x = 0 := by
  let b := Module.Free.chooseBasis ℤ M
  suffices hcoord : ∀ i, b.repr x i = 0 by
    apply b.repr.injective
    ext i
    simp [hcoord i]
  intro i
  by_contra hne
  have hdiv : ∀ r : ℕ, (P : ℤ) ^ r ∣ b.repr x i := fun r ↦ by
    rcases hdvd r with ⟨y, hy⟩
    refine ⟨b.repr y i, ?_⟩
    have hmap := congrArg (fun m ↦ b.repr m i) hy
    simpa [LinearEquiv.map_smul, smul_eq_mul] using hmap
  have hnat : ∀ r : ℕ, P ^ r ∣ (b.repr x i).natAbs := fun r ↦ by
    have h1 := Int.natAbs_dvd_natAbs.mpr (hdiv r)
    simpa [Int.natAbs_pow] using h1
  have hpos : 0 < (b.repr x i).natAbs := Int.natAbs_pos.mpr hne
  have hle : P ^ (b.repr x i).natAbs ≤ (b.repr x i).natAbs :=
    Nat.le_of_dvd hpos (hnat (b.repr x i).natAbs)
  have hgt : (b.repr x i).natAbs < P ^ (b.repr x i).natAbs := by
    have : (b.repr x i).natAbs < 2 ^ (b.repr x i).natAbs := Nat.lt_two_pow_self
    exact lt_of_lt_of_le this (Nat.pow_le_pow_left hP.two_le _)
  exact absurd hle (not_le_of_gt hgt)

/-- Noncommutative block-matrix rigidity: let $n \ge 1$, $m \ge 1$, and let $P$ be an odd prime
not dividing $m$. Suppose row/column indices $\iota$ of cardinality $m$ are partitioned by a
block-index map $\mathrm{blk} : \iota \to \kappa$, and matrices
$D_0, \dots, D_{P-1}, B \in M_{\iota}(\mathbb{Z}[\zeta_n])$ satisfy:
- each $D_j$ is block diagonal (`blk a₁ ≠ blk a₂ → D j a₁ a₂ = 0`);
- $B$ has zero diagonal blocks (`blk a₁ = blk a₂ → B a₁ a₂ = 0`);
- $\sum_{j=0}^{P-1} D_j = m I$ and $(D_j + B)^2 = m (D_j + B)$ for all $j \in \mathrm{Fin}\ P$.
Then $B = 0$. -/
theorem block_matrix_rigidity {n P : ℕ} [NeZero n] (hP : Nat.Prime P) (hPodd : P ≠ 2)
    {m : ℕ} (hm : ¬ P ∣ m) {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (blk : ι → κ) {D : Fin P → Matrix ι ι (cyclotomicIntRing n)}
    {B : Matrix ι ι (cyclotomicIntRing n)}
    (hD_diag : ∀ j a₁ a₂, blk a₁ ≠ blk a₂ → D j a₁ a₂ = 0)
    (hB_off : ∀ a₁ a₂, blk a₁ = blk a₂ → B a₁ a₂ = 0)
    (hsumD : ∑ j : Fin P, D j = (m : cyclotomicIntRing n) • (1 : Matrix ι ι (cyclotomicIntRing n)))
    (hquad : ∀ j : Fin P, (D j + B) * (D j + B) = (m : cyclotomicIntRing n) • (D j + B)) :
    B = 0 := by
  have hsum_comm : ∑ j : Fin P, (D j * B + B * D j) = (2 * (m : cyclotomicIntRing n)) • B := by
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hsumD, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, ← add_smul, two_mul]
  have hsum_BB : ∑ _j : Fin P, (B * B) = (P : cyclotomicIntRing n) • (B * B) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul (cyclotomicIntRing n)]
  have hsum_B : ∑ _j : Fin P, B = (P : cyclotomicIntRing n) • B := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul (cyclotomicIntRing n)]
  have hmaster :
      (∑ j : Fin P, D j * D j) + (2 * (m : cyclotomicIntRing n)) • B +
          (P : cyclotomicIntRing n) • (B * B) =
        ((m : cyclotomicIntRing n) * (m : cyclotomicIntRing n)) •
            (1 : Matrix ι ι (cyclotomicIntRing n)) +
          ((m : cyclotomicIntRing n) * (P : cyclotomicIntRing n)) • B := by
    have hL : ∑ j : Fin P, (D j + B) * (D j + B) =
        (∑ j : Fin P, D j * D j) + (2 * (m : cyclotomicIntRing n)) • B +
          (P : cyclotomicIntRing n) • (B * B) := by
      calc
        ∑ j : Fin P, (D j + B) * (D j + B) =
            ∑ j : Fin P, (D j * D j + (D j * B + B * D j) + B * B) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
          abel
        _ = (∑ j : Fin P, D j * D j) + (∑ j : Fin P, (D j * B + B * D j)) +
              (∑ _j : Fin P, B * B) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
        _ = (∑ j : Fin P, D j * D j) + (2 * (m : cyclotomicIntRing n)) • B +
              (P : cyclotomicIntRing n) • (B * B) := by
          rw [hsum_comm, hsum_BB]
    have hR : ∑ j : Fin P, (m : cyclotomicIntRing n) • (D j + B) =
        ((m : cyclotomicIntRing n) * (m : cyclotomicIntRing n)) •
            (1 : Matrix ι ι (cyclotomicIntRing n)) +
          ((m : cyclotomicIntRing n) * (P : cyclotomicIntRing n)) • B := by
      rw [← Finset.smul_sum, Finset.sum_add_distrib, hsumD, hsum_B, smul_add, smul_smul,
        smul_smul]
    rw [← hL, ← hR]
    exact Finset.sum_congr rfl fun j _ ↦ hquad j
  have hDD_diag : ∀ j a₁ a₂, blk a₁ ≠ blk a₂ → (D j * D j) a₁ a₂ = 0 := by
    intro j a₁ a₂ hne
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hk : blk a₁ = blk k
    · have hne2 : blk k ≠ blk a₂ := fun h2 ↦ hne (hk.trans h2)
      rw [hD_diag j k a₂ hne2, mul_zero]
    · rw [hD_diag j a₁ k hk, zero_mul]
  have hoff_diag : ∀ a₁ a₂, blk a₁ ≠ blk a₂ →
      (P : cyclotomicIntRing n) * (B * B) a₁ a₂ =
        (m : cyclotomicIntRing n) * ((P : cyclotomicIntRing n) - 2) * B a₁ a₂ := by
    intro a₁ a₂ hne
    have hentry := congrFun (congrFun hmaster a₁) a₂
    have h1 : (1 : Matrix ι ι (cyclotomicIntRing n)) a₁ a₂ = 0 :=
      Matrix.one_apply_ne (fun heq ↦ hne (congrArg blk heq))
    have hsumDD : (∑ j : Fin P, D j * D j) a₁ a₂ = 0 := by
      rw [Matrix.sum_apply]
      exact Finset.sum_eq_zero fun j _ ↦ hDD_diag j a₁ a₂ hne
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hsumDD, zero_add, h1, mul_zero]
      at hentry
    linear_combination hentry
  have hpadic : ∀ r : ℕ, ∀ a₁ a₂ : ι, ∃ z : cyclotomicIntRing n,
      B a₁ a₂ = (P ^ r : cyclotomicIntRing n) * z := by
    intro r
    induction r with
    | zero =>
      intro a₁ a₂
      exact ⟨B a₁ a₂, by simp⟩
    | succ r ih =>
      intro a₁ a₂
      by_cases hblk : blk a₁ = blk a₂
      · refine ⟨0, ?_⟩
        rw [hB_off a₁ a₂ hblk, mul_zero]
      · have hBB_div : ∃ z : cyclotomicIntRing n,
            (B * B) a₁ a₂ = ((P : cyclotomicIntRing n) ^ (2 * r)) * z := by
          choose z hz_eq using ih
          refine ⟨∑ k : ι, z a₁ k * z k a₂, ?_⟩
          rw [Matrix.mul_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [hz_eq a₁ k, hz_eq k a₂]
          have hpow : ((P : cyclotomicIntRing n) ^ r) * ((P : cyclotomicIntRing n) ^ r) =
              (P : cyclotomicIntRing n) ^ (2 * r) := by
            rw [two_mul, pow_add]
          calc
            ((P : cyclotomicIntRing n) ^ r * z a₁ k) *
                ((P : cyclotomicIntRing n) ^ r * z k a₂) =
                (((P : cyclotomicIntRing n) ^ r) * ((P : cyclotomicIntRing n) ^ r)) *
                  (z a₁ k * z k a₂) := by ring
            _ = (P : cyclotomicIntRing n) ^ (2 * r) * (z a₁ k * z k a₂) := by rw [hpow]
        rcases hBB_div with ⟨zBB, hBB_eq⟩
        have hP_cop_coeff : IsCoprime ((m : ℤ) * ((P : ℤ) - 2)) ((P : ℤ) ^ (r + 1)) := by
          refine IsCoprime.pow_right ?_
          refine IsCoprime.mul_left ?_ ?_
          · exact (Nat.prime_iff_prime_int.mp hP).coprime_iff_not_dvd.mpr
              (fun hdvd ↦ hm (Int.natCast_dvd_natCast.mp hdvd)) |>.symm
          · have hP2_lt : 2 < P := lt_of_le_of_ne hP.two_le hPodd.symm
            have hnot : ¬ (P : ℤ) ∣ ((P : ℤ) - 2) := by
              intro hdvd
              have hdvd2 : (P : ℤ) ∣ 2 := by
                have := dvd_sub (dvd_refl (P : ℤ)) hdvd
                simpa using this
              have hle : (P : ℤ) ≤ 2 := Int.le_of_dvd (by norm_num) hdvd2
              omega
            exact ((Nat.prime_iff_prime_int.mp hP).coprime_iff_not_dvd.mpr hnot).symm
        rcases hP_cop_coeff with ⟨u, v, huv⟩
        have hr_le : r + 1 ≤ 2 * r + 1 := by omega
        let t : cyclotomicIntRing n :=
          ((P : cyclotomicIntRing n) ^ (2 * r + 1 - (r + 1))) * zBB
        have hPBB_eq : (P : cyclotomicIntRing n) * (B * B) a₁ a₂ =
            (P : cyclotomicIntRing n) ^ (r + 1) * t := by
          rw [hBB_eq]
          calc
            (P : cyclotomicIntRing n) * ((P : cyclotomicIntRing n) ^ (2 * r) * zBB) =
                (P : cyclotomicIntRing n) ^ (2 * r + 1) * zBB := by
              rw [pow_succ']; ring
            _ = ((P : cyclotomicIntRing n) ^ (r + 1) *
                  (P : cyclotomicIntRing n) ^ (2 * r + 1 - (r + 1))) * zBB := by
              rw [← pow_add, Nat.add_sub_cancel' hr_le]
            _ = (P : cyclotomicIntRing n) ^ (r + 1) * t := by simp only [t]; ring
        have hoff_eq :
            (m : cyclotomicIntRing n) * ((P : cyclotomicIntRing n) - 2) * B a₁ a₂ =
              (P : cyclotomicIntRing n) ^ (r + 1) * t := by
          rw [← hoff_diag a₁ a₂ hblk, hPBB_eq]
        let w : cyclotomicIntRing n := (u : cyclotomicIntRing n) * t +
          (v : cyclotomicIntRing n) * B a₁ a₂
        refine ⟨w, ?_⟩
        have huvR : (u : cyclotomicIntRing n) *
              ((m : cyclotomicIntRing n) * ((P : cyclotomicIntRing n) - 2)) +
            (v : cyclotomicIntRing n) * (P : cyclotomicIntRing n) ^ (r + 1) = 1 := by
          exact_mod_cast huv
        calc
          B a₁ a₂ = 1 * B a₁ a₂ := (one_mul _).symm
          _ = ((u : cyclotomicIntRing n) *
                ((m : cyclotomicIntRing n) * ((P : cyclotomicIntRing n) - 2)) +
                (v : cyclotomicIntRing n) * (P : cyclotomicIntRing n) ^ (r + 1)) * B a₁ a₂ := by
            rw [huvR]
          _ = (u : cyclotomicIntRing n) *
                ((m : cyclotomicIntRing n) * ((P : cyclotomicIntRing n) - 2) * B a₁ a₂) +
              (P : cyclotomicIntRing n) ^ (r + 1) * ((v : cyclotomicIntRing n) * B a₁ a₂) := by
            ring
          _ = (u : cyclotomicIntRing n) * ((P : cyclotomicIntRing n) ^ (r + 1) * t) +
              (P : cyclotomicIntRing n) ^ (r + 1) * ((v : cyclotomicIntRing n) * B a₁ a₂) := by
            rw [hoff_eq]
          _ = (P : cyclotomicIntRing n) ^ (r + 1) * w := by simp only [w]; ring
  have : Module.Free ℤ (cyclotomicIntRing n) := cyclotomicIntRing_isFree n
  ext a₁ a₂
  exact congrArg Subtype.val <| eq_zero_of_forall_prime_pow_dvd (M := cyclotomicIntRing n) hP
    fun r ↦ by
      rcases hpadic r a₁ a₂ with ⟨z, hz_eq⟩
      refine ⟨z, ?_⟩
      simpa [zsmul_eq_mul] using hz_eq

end BlockRigidity

/-! ### 3. Prime-coordinate elimination in $\mathbb{Z}_n \times \mathbb{Z}_P$ and
$H \times \mathbb{Z}_P$ -/

section Elimination

private lemma abelianProd_deleted_factor_orthogonality {H : Type*} [AddCommGroup H] [Finite H]
    [DecidableEq H] {P : ℕ} [NeZero P] (hP : Nat.Prime P) (hPodd : P ≠ 2)
    (hndvd_exp : ¬ P ∣ AddMonoid.exponent H) {A : Finset (H × ZMod P)}
    {Λ : Finset (AddChar H ℂ × ZMod P)} (hm : ¬ P ∣ A.card)
    (hpair : IsAbelianProdSpectralPair A Λ) :
    (Matrix.of fun (a : A) (l : Λ) ↦ l.1.1 a.1.1) *
        (Matrix.of fun (a : A) (l : Λ) ↦ l.1.1 a.1.1)ᴴ =
      (A.card : ℂ) • (1 : Matrix A A ℂ) := by
  let e := AddMonoid.exponent H
  have he_pos : 0 < e := by
    classical
    let := Fintype.ofFinite H
    exact AddMonoid.exponent_pos_of_exists (Fintype.card H) Fintype.card_pos
      fun g ↦ card_nsmul_eq_zero
  have : NeZero e := ⟨he_pos.ne'⟩
  let m := A.card
  let W : Matrix A Λ ℂ := Matrix.of fun a l ↦ l.1.1 a.1.1
  let Wj : ZMod P → Matrix A Λ ℂ :=
    fun j ↦ Matrix.of fun a l ↦ if l.1.2 = j then l.1.1 a.1.1 else 0
  let Q : ZMod P → Matrix A A ℂ := fun j ↦ Wj j * (Wj j)ᴴ
  have hQ_int : ∀ j a₁ a₂, Q j a₁ a₂ ∈ cyclotomicIntRing e := by
    intro j a₁ a₂
    simp only [Q, Matrix.mul_apply, Matrix.conjTranspose_apply, Wj, Matrix.of_apply]
    refine sum_mem fun l _ ↦ ?_
    split_ifs with hl
    · rw [star_addChar_apply, ← AddChar.map_add_eq_mul, ← sub_eq_add_neg]
      exact addChar_apply_mem_cyclotomicIntRing l.1.1 (a₁.1.1 - a₂.1.1)
    · simp [zero_mem]
  have hW_mul_W : W * Wᴴ = ∑ j : ZMod P, Q j := by
    ext a₁ a₂
    simp only [Matrix.sum_apply, Q, Matrix.mul_apply, Matrix.conjTranspose_apply, W, Wj,
      Matrix.of_apply]
    calc
      ∑ l : Λ, l.1.1 a₁.1.1 * star (l.1.1 a₂.1.1) =
          ∑ l : Λ, ∑ j : ZMod P,
            (if l.1.2 = j then l.1.1 a₁.1.1 else 0) *
              star (if l.1.2 = j then l.1.1 a₂.1.1 else 0) := by
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [Finset.sum_eq_single l.1.2]
        · simp
        · intro j _ hj; simp [hj.symm]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      _ = ∑ j : ZMod P, ∑ l : Λ,
            (if l.1.2 = j then l.1.1 a₁.1.1 else 0) *
              star (if l.1.2 = j then l.1.1 a₂.1.1 else 0) :=
        Finset.sum_comm
  have hquad_Q : ∀ j : ZMod P, Q j * Q j = (m : ℂ) • Q j := by
    intro j
    let Fj : Matrix A Λ ℂ :=
      Matrix.of fun a l ↦ if l.1.2 = j then abelianProdCharMatrix A Λ a l else 0
    have hFj_mul_Fj : (Fj)ᴴ * Fj =
        Matrix.of fun l₁ l₂ : Λ ↦
          if l₁.1.2 = j ∧ l₂.1.2 = j then
            ((abelianProdCharMatrix A Λ)ᴴ * abelianProdCharMatrix A Λ) l₁ l₂
          else 0 := by
      ext l₁ l₂
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fj, Matrix.of_apply]
      by_cases h1 : l₁.1.2 = j <;> by_cases h2 : l₂.1.2 = j
      · simp [h1, h2]
      · simp [h2]
      · simp [h1]
      · simp [h1]
    have hWj_mul_Wj : (Wj j)ᴴ * Wj j = (Fj)ᴴ * Fj := by
      ext l₁ l₂
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Wj, Fj, Matrix.of_apply,
        abelianProdCharMatrix_apply]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      by_cases h1 : l₁.1.2 = j <;> by_cases h2 : l₂.1.2 = j
      · simp only [h1, h2, ↓reduceIte]
        have hphase : star (ZMod.stdAddChar (a.1.2 * j)) * ZMod.stdAddChar (a.1.2 * j) = 1 := by
          rw [star_stdAddChar_mul_stdAddChar, sub_self, mul_zero, AddChar.map_zero_eq_one]
        symm
        calc
          star (l₁.1.1 a.1.1 * ZMod.stdAddChar (a.1.2 * j)) *
              (l₂.1.1 a.1.1 * ZMod.stdAddChar (a.1.2 * j)) =
              (star (l₁.1.1 a.1.1) * l₂.1.1 a.1.1) *
                (star (ZMod.stdAddChar (a.1.2 * j)) * ZMod.stdAddChar (a.1.2 * j)) := by
            rw [star_mul']; ring
          _ = star (l₁.1.1 a.1.1) * l₂.1.1 a.1.1 := by rw [hphase, mul_one]
      · simp [h1, h2]
      · simp [h1, h2]
      · simp [h1, h2]
    have hcol : (abelianProdCharMatrix A Λ)ᴴ * abelianProdCharMatrix A Λ = (m : ℂ) • 1 := by
      simpa [m, hpair.2.1] using hpair.2.2.2
    have hWj_gram : (Wj j)ᴴ * Wj j * (Wj j)ᴴ = (m : ℂ) • (Wj j)ᴴ := by
      rw [hWj_mul_Wj, hFj_mul_Fj, hcol]
      ext l a
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul, mul_ite, mul_one, mul_zero, Wj, Matrix.of_apply]
      by_cases hl : l.1.2 = j
      · rw [Finset.sum_eq_single l]
        · simp [hl]
        · intro k _ hk; simp [hk.symm]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      · simp [hl]
    calc
      Q j * Q j = Wj j * ((Wj j)ᴴ * Wj j * (Wj j)ᴴ) := by
        simp only [Q, Matrix.mul_assoc]
      _ = Wj j * ((m : ℂ) • (Wj j)ᴴ) := by rw [hWj_gram]
      _ = (m : ℂ) • Q j := by rw [Matrix.mul_smul]
  have hQ_off_eq : ∀ a₁ a₂ : A, a₁.1.2 ≠ a₂.1.2 →
      ∀ j₁ j₂ : ZMod P, Q j₁ a₁ a₂ = Q j₂ a₁ a₂ := by
    intro a₁ a₂ hne
    have hrow : (abelianProdCharMatrix A Λ * (abelianProdCharMatrix A Λ)ᴴ) a₁ a₂ = 0 := by
      have hneA : a₁ ≠ a₂ := fun heq ↦ hne (congrArg (fun x : A ↦ x.1.2) heq)
      rw [hpair.2.2.1, Matrix.smul_apply, Matrix.one_apply_ne hneA, smul_zero]
    rw [abelianProdCharMatrix_mul_conjTranspose_apply] at hrow
    let b : Fin P → ℂ := fun k ↦ Q (k : ZMod P) a₁ a₂
    have hb_rat : ∀ k : Fin P, b k ∈ cyclotomicRatField e := fun k ↦
      cyclotomicIntRing_subset_cyclotomicRatField (hQ_int (k : ZMod P) a₁ a₂)
    let c : ZMod P := a₁.1.2 - a₂.1.2
    have hc : c ≠ 0 := sub_ne_zero.mpr hne
    have hsum_P : ∑ k : Fin P, b k * zeta P ^ (c.val * k.val) = 0 := by
      have hfactor : ∀ k : Fin P,
          b k * zeta P ^ (c.val * k.val) =
            ∑ l : Λ with l.1.2 = (k : ZMod P),
              l.1.1 (a₁.1.1 - a₂.1.1) * ZMod.stdAddChar (c * l.1.2) := by
        intro k
        have hQ_eq : b k = ∑ l : Λ with l.1.2 = (k : ZMod P), l.1.1 (a₁.1.1 - a₂.1.1) := by
          simp only [b, Q, Matrix.mul_apply, Matrix.conjTranspose_apply, Wj, Matrix.of_apply]
          rw [← Finset.sum_filter_of_ne (p := fun l : Λ ↦ l.1.2 = (k : ZMod P))]
          · refine Finset.sum_congr rfl fun l hl ↦ ?_
            have hlk : l.1.2 = (k : ZMod P) := (Finset.mem_filter.mp hl).2
            simp [hlk, star_addChar_apply, ← AddChar.map_add_eq_mul, ← sub_eq_add_neg]
          · intro l _ hne0
            by_contra hnot
            simp [hnot] at hne0
        rw [hQ_eq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun l hl ↦ ?_
        have hlk : l.1.2 = (k : ZMod P) := (Finset.mem_filter.mp hl).2
        rw [hlk]
        have hcast : c * (k : ZMod P) = (((c.val * k.val : ℕ) : ZMod P)) := by simp
        rw [hcast, stdAddChar_natCast_eq_zeta_pow]
      have hsum_eq : ∑ k : Fin P, b k * zeta P ^ (c.val * k.val) =
          ∑ k : Fin P, ∑ l : Λ with l.1.2 = (k : ZMod P),
            l.1.1 (a₁.1.1 - a₂.1.1) * ZMod.stdAddChar (c * l.1.2) :=
        Finset.sum_congr rfl fun k _ ↦ hfactor k
      rw [hsum_eq]
      have hfiber : (∑ l : Λ, l.1.1 (a₁.1.1 - a₂.1.1) * ZMod.stdAddChar (c * l.1.2)) =
          ∑ k : Fin P, ∑ l : Λ with l.1.2 = (k : ZMod P),
            l.1.1 (a₁.1.1 - a₂.1.1) * ZMod.stdAddChar (c * l.1.2) := by
        symm
        calc
          (∑ k : Fin P, ∑ l : Λ with l.1.2 = (k : ZMod P),
              l.1.1 (a₁.1.1 - a₂.1.1) * ZMod.stdAddChar (c * l.1.2)) =
            ∑ k : Fin P, ∑ l : Λ with (⟨l.1.2.val, ZMod.val_lt l.1.2⟩ : Fin P) = k,
              l.1.1 (a₁.1.1 - a₂.1.1) * ZMod.stdAddChar (c * l.1.2) := by
            refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl
            ext l
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff]
            constructor
            · intro h
              rw [h, ZMod.val_natCast, Nat.mod_eq_of_lt k.2]
            · intro h
              rw [← ZMod.natCast_zmod_val l.1.2, h]
          _ = ∑ l : Λ, l.1.1 (a₁.1.1 - a₂.1.1) * ZMod.stdAddChar (c * l.1.2) := by
            exact Finset.sum_fiberwise_of_maps_to
              (g := fun l : Λ ↦ (⟨l.1.2.val, ZMod.val_lt l.1.2⟩ : Fin P))
              (fun _ _ ↦ Finset.mem_univ _)
              (f := fun l : Λ ↦ l.1.1 (a₁.1.1 - a₂.1.1) * ZMod.stdAddChar (c * l.1.2))
      rw [← hfiber]
      exact hrow
    have hconst := cyclotomic_coeff_comparison hP hndvd_exp hc hb_rat hsum_P
    intro j₁ j₂
    have h1 : j₁ = (⟨j₁.val, ZMod.val_lt j₁⟩ : Fin P).1 := by simp
    have h2 : j₂ = (⟨j₂.val, ZMod.val_lt j₂⟩ : Fin P).1 := by simp
    rw [h1, h2]
    exact hconst ⟨j₁.val, ZMod.val_lt j₁⟩ ⟨j₂.val, ZMod.val_lt j₂⟩
  let B : Matrix A A (cyclotomicIntRing e) :=
    Matrix.of fun a₁ a₂ ↦ if a₁.1.2 = a₂.1.2 then 0 else ⟨Q 0 a₁ a₂, hQ_int 0 a₁ a₂⟩
  let D : Fin P → Matrix A A (cyclotomicIntRing e) :=
    fun k ↦ Matrix.of fun a₁ a₂ ↦
      if a₁.1.2 = a₂.1.2 then ⟨Q (k : ZMod P) a₁ a₂, hQ_int (k : ZMod P) a₁ a₂⟩ else 0
  have hcast_Q : ∀ k : Fin P,
      Q (k : ZMod P) = (D k + B).map (algebraMap (cyclotomicIntRing e) ℂ) := by
    intro k
    ext a₁ a₂
    simp only [Matrix.map_apply, Matrix.add_apply, D, B, Matrix.of_apply]
    by_cases hblk : a₁.1.2 = a₂.1.2
    · simp [hblk]
    · simp [hblk, hQ_off_eq a₁ a₂ hblk (k : ZMod P) 0]
  have hsum_ZMod_Fin : ∀ f : ZMod P → Matrix A A ℂ,
      ∑ k : Fin P, f (k : ZMod P) = ∑ j : ZMod P, f j := fun f ↦ by
    let g : Fin P → ZMod P := fun k ↦ (k.1 : ZMod P)
    have hg : Function.Bijective g := by
      refine (Fintype.bijective_iff_injective_and_card g).mpr ⟨fun k₁ k₂ hk ↦ Fin.ext ?_, by simp⟩
      have hk' := congrArg ZMod.val hk
      simpa [g, ZMod.val_natCast, Nat.mod_eq_of_lt k₁.2, Nat.mod_eq_of_lt k₂.2] using hk'
    exact Fintype.sum_equiv (Equiv.ofBijective g hg) _ _ fun k ↦ rfl
  have hsum_same : ∀ a₁ a₂ : A, a₁.1.2 = a₂.1.2 →
      ∑ k : Fin P, Q (k : ZMod P) a₁ a₂ = (if a₁ = a₂ then (m : ℂ) else 0) := by
    intro a₁ a₂ hblk
    have hsum_Q : ∑ k : Fin P, Q (k : ZMod P) a₁ a₂ = ∑ j : ZMod P, Q j a₁ a₂ := by
      rw [← Matrix.sum_apply, hsum_ZMod_Fin Q, Matrix.sum_apply]
    have hrow : (abelianProdCharMatrix A Λ * (abelianProdCharMatrix A Λ)ᴴ) a₁ a₂ =
        if a₁ = a₂ then (m : ℂ) else 0 := by
      rw [hpair.2.2.1, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    rw [abelianProdCharMatrix_mul_conjTranspose_apply, hblk, sub_self] at hrow
    simp only [zero_mul, AddChar.map_zero_eq_one, mul_one] at hrow
    have hsum_W : (W * Wᴴ) a₁ a₂ = ∑ l : Λ, l.1.1 (a₁.1.1 - a₂.1.1) := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, W, Matrix.of_apply]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [star_addChar_apply, ← AddChar.map_add_eq_mul, ← sub_eq_add_neg]
    rw [← hrow, ← hsum_W, hW_mul_W, Matrix.sum_apply, ← hsum_Q]
  have hD_diag : ∀ k a₁ a₂, a₁.1.2 ≠ a₂.1.2 → D k a₁ a₂ = 0 := fun k a₁ a₂ hne ↦ by
    simp [D, hne]
  have hB_off : ∀ a₁ a₂, a₁.1.2 = a₂.1.2 → B a₁ a₂ = 0 := fun a₁ a₂ heq ↦ by
    simp [B, heq]
  have hsumD : ∑ k : Fin P, D k =
      (m : cyclotomicIntRing e) • (1 : Matrix A A (cyclotomicIntRing e)) := by
    ext a₁ a₂
    have hcast_sum : (↑((∑ k : Fin P, D k) a₁ a₂) : ℂ) =
        ∑ k : Fin P, (↑(D k a₁ a₂) : ℂ) := by
      rw [Matrix.sum_apply]
      change ((cyclotomicIntRing e).val) (∑ k : Fin P, D k a₁ a₂) = _
      rw [map_sum]
      rfl
    have hcast_rhs : (↑(((m : cyclotomicIntRing e) •
        (1 : Matrix A A (cyclotomicIntRing e))) a₁ a₂) : ℂ) =
        if a₁ = a₂ then (m : ℂ) else 0 := by
      rw [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
      split_ifs <;> simp
    rw [hcast_sum, hcast_rhs]
    by_cases hblk : a₁.1.2 = a₂.1.2
    · have h1 : ∑ k : Fin P, (↑(D k a₁ a₂) : ℂ) = ∑ k : Fin P, Q (k : ZMod P) a₁ a₂ := by
        refine Finset.sum_congr rfl fun k _ ↦ by simp [D, hblk]
      rw [h1, hsum_same a₁ a₂ hblk]
    · have hne : a₁ ≠ a₂ := fun heq ↦ hblk (congrArg (fun x : A ↦ x.1.2) heq)
      simp [D, hblk, hne]
  have hquad : ∀ k : Fin P,
      (D k + B) * (D k + B) = (m : cyclotomicIntRing e) • (D k + B) := fun k ↦ by
    ext a₁ a₂
    have hL : (↑(((D k + B) * (D k + B)) a₁ a₂) : ℂ) = (Q (k : ZMod P) * Q (k : ZMod P)) a₁ a₂ := by
      rw [hcast_Q k, Matrix.mul_apply, Matrix.mul_apply]
      change ((cyclotomicIntRing e).val) (∑ t : A, (D k + B) a₁ t * (D k + B) t a₂) = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      simp [Matrix.map_apply]
    have hR : (↑(((m : cyclotomicIntRing e) • (D k + B)) a₁ a₂) : ℂ) =
        ((m : ℂ) • Q (k : ZMod P)) a₁ a₂ := by
      rw [hcast_Q k, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul,
        Matrix.map_apply]
      change ((cyclotomicIntRing e).val) ((m : cyclotomicIntRing e) * (D k + B) a₁ a₂) = _
      rw [map_mul]
      simp
    rw [hL, hR, hquad_Q (k : ZMod P)]
  have hB0 : B = 0 := block_matrix_rigidity hP hPodd hm (fun a : A ↦ a.1.2)
    hD_diag hB_off hsumD hquad
  have hW_eq : W * Wᴴ = (∑ k : Fin P, D k).map (algebraMap (cyclotomicIntRing e) ℂ) := by
    rw [hW_mul_W, ← hsum_ZMod_Fin Q]
    ext a₁ a₂
    simp only [Matrix.sum_apply, Matrix.map_apply]
    change ∑ k : Fin P, Q (k : ZMod P) a₁ a₂ =
      ((cyclotomicIntRing e).val) (∑ k : Fin P, D k a₁ a₂)
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hqk := congrFun (congrFun (hcast_Q k) a₁) a₂
    rw [hB0, add_zero, Matrix.map_apply] at hqk
    exact hqk
  rw [hW_eq, hsumD]
  ext a₁ a₂
  simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one,
    mul_zero]
  split_ifs <;> simp [m]

/-- Prime-coordinate elimination in finite abelian products: let $H$ be a finite abelian group of
exponent $e$, let $P$ be an odd prime with $P \nmid e$, and suppose $P \nmid |A|$. If $(A, \Lambda)$
is a spectral pair in $H \times \mathbb{Z}/P\mathbb{Z}$ under the product pairing
`IsAbelianProdSpectralPair`, then the projections of $A$ onto $H$ and of $\Lambda$ onto
$\widehat{H}$ are injective and form an abelian spectral pair in $H$. -/
theorem abelian_prime_coordinate_elimination {H : Type*} [AddCommGroup H] [Finite H]
    [DecidableEq H] {P : ℕ} [NeZero P] (hP : Nat.Prime P) (hPodd : P ≠ 2)
    (hndvd_exp : ¬ P ∣ AddMonoid.exponent H) {A : Finset (H × ZMod P)}
    {Λ : Finset (AddChar H ℂ × ZMod P)} (hm : ¬ P ∣ A.card)
    (hpair : IsAbelianProdSpectralPair A Λ) :
    Set.InjOn Prod.fst (A : Set (H × ZMod P)) ∧
      Set.InjOn Prod.fst (Λ : Set (AddChar H ℂ × ZMod P)) ∧
      IsAbelianSpectralPair (A.image Prod.fst) (Λ.image Prod.fst) := by
  let W : Matrix A Λ ℂ := Matrix.of fun a l ↦ l.1.1 a.1.1
  have hWW : W * Wᴴ = (A.card : ℂ) • (1 : Matrix A A ℂ) :=
    abelianProd_deleted_factor_orthogonality hP hPodd hndvd_exp hm hpair
  have hc : (A.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hpair.1.card_pos.ne'
  have hcard' : Fintype.card A = Fintype.card Λ := by simpa using hpair.2.1
  have hW_col : Wᴴ * W = (A.card : ℂ) • (1 : Matrix Λ Λ ℂ) :=
    (mul_conjTranspose_eq_smul_one_iff hcard' hc).mp hWW
  have hinjA : Set.InjOn Prod.fst (A : Set (H × ZMod P)) := by
    intro a₁ ha₁ a₂ ha₂ hfst
    have heq := eq_of_row_eq_of_mul_conjTranspose_eq_smul_one hc hWW
      (i₁ := ⟨a₁, ha₁⟩) (i₂ := ⟨a₂, ha₂⟩) fun l ↦ by
        simp [W, hfst]
    exact Subtype.ext_iff.mp heq
  have hinjΛ : Set.InjOn Prod.fst (Λ : Set (AddChar H ℂ × ZMod P)) := by
    intro l₁ hl₁ l₂ hl₂ hfst
    have heq := eq_of_col_eq_of_conjTranspose_mul_eq_smul_one hc hW_col
      (j₁ := ⟨l₁, hl₁⟩) (j₂ := ⟨l₂, hl₂⟩) fun a ↦ by
        simp [W, hfst]
    exact Subtype.ext_iff.mp heq
  exact ⟨hinjA, hinjΛ,
    isAbelianSpectralPair_image_fst_of_injOn hpair.1 hpair.2.1 hinjA hinjΛ hWW⟩

/-- Prime-coordinate elimination: let $n \ge 1$ and let $P$ be an odd prime with $P \nmid n$.
Suppose $(A, \Lambda)$ is an $m$-point product spectral pair in
$\mathbb{Z}/n\mathbb{Z} \times \mathbb{Z}/P\mathbb{Z}$ with $P \nmid m$. Then the projections
of $A$ and $\Lambda$ onto $\mathbb{Z}/n\mathbb{Z}$ are injective, and their images form an
$m$-point cyclic spectral pair in $\mathbb{Z}/n\mathbb{Z}$. -/
theorem prime_coordinate_elimination {n P : ℕ} [NeZero n] [NeZero P] (hP : Nat.Prime P)
    (hPodd : P ≠ 2) (hndvd_n : ¬ P ∣ n) {A Λ : Finset (ZMod n × ZMod P)}
    (hm : ¬ P ∣ A.card) (hpair : IsProdSpectralPair A Λ) :
    Set.InjOn Prod.fst (A : Set (ZMod n × ZMod P)) ∧
      Set.InjOn Prod.fst (Λ : Set (ZMod n × ZMod P)) ∧
      IsCyclicSpectralPair (A.image Prod.fst) (Λ.image Prod.fst) := by
  have hexp : AddMonoid.exponent (ZMod n) = n := ZMod.exponent n
  have hndvd_exp : ¬ P ∣ AddMonoid.exponent (ZMod n) := by rwa [hexp]
  have hpair_ab :
      IsAbelianProdSpectralPair A (Λ.image (Prod.map (ZMod.stdAddChar (N := n)).mulShift id)) :=
    (isProdSpectralPair_iff_isAbelianProdSpectralPair A Λ).mp hpair
  obtain ⟨hinjA, hinjΛ_ab, hspec_ab⟩ :=
    abelian_prime_coordinate_elimination hP hPodd hndvd_exp hm hpair_ab
  let e := (ZMod.stdAddChar (N := n)).mulShift
  have he_inj : Function.Injective e := bijective_stdAddChar_mulShift.injective
  have hinjΛ : Set.InjOn Prod.fst (Λ : Set (ZMod n × ZMod P)) := by
    intro l₁ hl₁ l₂ hl₂ hfst
    have hmem₁ : (e l₁.1, l₁.2) ∈ Λ.image (Prod.map e id) :=
      Finset.mem_image.mpr ⟨l₁, hl₁, rfl⟩
    have hmem₂ : (e l₂.1, l₂.2) ∈ Λ.image (Prod.map e id) :=
      Finset.mem_image.mpr ⟨l₂, hl₂, rfl⟩
    have hfst' : (e l₁.1, l₁.2).1 = (e l₂.1, l₂.2).1 := congrArg e hfst
    have heq := hinjΛ_ab hmem₁ hmem₂ hfst'
    rcases Prod.mk.inj heq with ⟨hfst_eq, hsnd_eq⟩
    exact Prod.ext (he_inj hfst_eq) hsnd_eq
  have himg_Λ :
      (Λ.image (Prod.map e id)).image Prod.fst = (Λ.image Prod.fst).image e := by
    ext χ
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨⟨a, b⟩, ⟨⟨u, v⟩, huv, hab⟩, rfl⟩
      have ha : e u = a := congrArg Prod.fst hab
      exact ⟨u, ⟨(u, v), huv, rfl⟩, ha⟩
    · rintro ⟨u, ⟨⟨a, b⟩, hab, hua⟩, rfl⟩
      refine ⟨(e a, b), ⟨(a, b), hab, rfl⟩, congrArg e hua⟩
  have hspec_cyc : IsCyclicSpectralPair (A.image Prod.fst) (Λ.image Prod.fst) := by
    rw [isCyclicSpectralPair_iff_isAbelianSpectralPair_image]
    rwa [← himg_Λ]
  exact ⟨hinjA, hinjΛ, hspec_cyc⟩

end Elimination

end Papers.arxiv_2610_02218
