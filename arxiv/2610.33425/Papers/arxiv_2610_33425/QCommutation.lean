module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jiachen Lu, "Noncommutative algebraic sets are not generically nc manifolds", arXiv:2610.33425
(arXiv:2610.33425v1), https://arxiv.org/abs/2610.33425. Original paper copyright (c) 2026
Jiachen Lu, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Papers.arxiv_2610_33425.CommutativeLocus
public import Papers.arxiv_2610_33425.QCommutationUpper

import PaperLib.AlgebraicGeometry.Variety.ModuleZariski
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Exact Dimensions of `q`-Commuting Matrix Varieties and Non-Manifold Obstructions

This module combines the orbit-stratum upper bounds from `QCommutationUpper` and the commutative
dimension formula from `CommutativeLocus` with explicit lower-bound witnesses to prove the exact
Zariski Krull dimension formulas for $q$-commuting matrix pairs in $M_d(\mathbb{C})^2$ and the
general-$d$ polynomial-image obstructions of Jiachen Lu, *Noncommutative algebraic sets are not
generically nc manifolds* (`arXiv:2610.33425v1`) under standard Lean axioms:

1. **Primitive root of unity (`\label{q ru}`, Section 1 lines 103–105 &
   Section 4 lines 281–421)**:
   For a primitive $n$-th root of unity $q \ne 1$ ($n > 0$) and $d \ge 1$,
   `ncZeroCoordsAt_qCommutatorPoly_dim_eq_of_isPrimitiveRoot` and
   `qCommutatorPoly_dim_eq_of_isPrimitiveRoot` prove that the Zariski Krull dimension of
   `ncZeroCoordsAt d {qCommutatorPoly q}` equals $d^2 + \lfloor d / n \rfloor$ while the
   commutative locus `commZeroCoordsAt d {qCommutatorPoly q}` has dimension $d^2$,
   specializing at $q = -1$ ($n = 2$) to `ncZeroCoordsAt_qCommutatorPoly_neg_one_dim_eq`
   ($d^2 + \lfloor d / 2 \rfloor$).
2. **Non-root of unity (`\label{q nru}`, Section 1 lines 107–109 & Section 4 lines 422–425)**:
   For $q \ne 0$ not a root of unity ($\forall k > 0,\; q^k \ne 1$) and $d \ge 1$,
   `ncZeroCoordsAt_qCommutatorPoly_dim_eq_of_not_isRootOfUnity` and
   `qCommutatorPoly_dim_eq_of_not_isRootOfUnity` prove that both
   `ncZeroCoordsAt d {qCommutatorPoly q}` and `commZeroCoordsAt d {qCommutatorPoly q}` have
   Zariski Krull dimension $d^2$.
3. **General-$d$ polynomial-image obstructions ($d \ge 2$, $q = -1$, Section 1 lines 101–105)**:
   `anticomm_ncZeroCoordsAt_not_subset_image_poly` and
   `anticomm_ncZeroCoordsAt_not_subset_iUnion_image_poly` show that for every $d \ge 2$, the
   anticommuting locus $\{(X, Y) \in M_d(\mathbb{C})^2 \mid X Y + Y X = 0\}$ is not contained in
   the image (or any finite union of images) of polynomial maps
   $M_d(\mathbb{C}) \to M_d(\mathbb{C})^2$.
4. **Concrete non-vacuity checks**:
   `qCommutatorPoly_dim_eq_fin_three_neg_one` ($d = 3, q = -1, n = 2$, dimensions $10$ and $9$)
   and `qCommutatorPoly_dim_eq_fin_two_two` ($d = 2, q = 2$, dimensions $4$ and $4$).
-/

public section

open AlgebraicGeometry Finset Matrix MvPolynomial Order Set TopologicalSpace Topology

namespace Papers.arxiv_2610_33425

/-! ### 1. Exact Zariski Krull Dimensions for Noncommutative `q`-Commutator Loci -/

section LowerBounds

/-- **Non-root of unity noncommutative dimension (`\label{q nru}`, Section 1 lines 107–109)**:
for any $d \ge 1$ and any $q \in \mathbb{C} \setminus \{0\}$ that is not a root of unity, the
Zariski Krull dimension of `ncZeroCoordsAt d {qCommutatorPoly q}` equals $d^2$. -/
theorem ncZeroCoordsAt_qCommutatorPoly_dim_eq_of_not_isRootOfUnity {d : ℕ} [NeZero d]
    {q : ℂ} (hq : q ≠ 0) (hnru : ∀ k : ℕ, 0 < k → q ^ k ≠ 1) :
    @topologicalKrullDim {z // z ∈ ncZeroCoordsAt d {qCommutatorPoly q}}
        (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology ℂ (Fin 2 × Fin d × Fin d))) =
      ((d ^ 2 : ℕ) : WithBot ℕ∞) := by
  let _ : TopologicalSpace (Fin 2 × Fin d × Fin d → ℂ) :=
    affineZariskiTopology ℂ (Fin 2 × Fin d × Fin d)
  refine le_antisymm (ncZeroCoordsAt_qCommutatorPoly_dim_le_of_not_isRootOfUnity hq hnru) ?_
  have hsub :=
    topologicalKrullDim_subspace_mono (zeroFirstSubmodule_subset_ncZeroCoordsAt (d := d) q)
  rwa [topologicalKrullDim_affineZariski_submodule, zeroFirstSubmodule_finrank] at hsub

private lemma strictLower_pow_eq_zero {R : Type*} [Ring R] {d : ℕ}
    (N : Matrix (Fin d) (Fin d) R) (hN : ∀ i j : Fin d, ¬ j < i → N i j = 0) :
    N ^ d = 0 := by
  suffices h : ∀ (m : ℕ) (i j : Fin d), (i : ℕ) < (j : ℕ) + m → (N ^ m) i j = 0 by
    ext i j; exact h d i j (by omega)
  intro m; induction m with
  | zero => intro i j hij; simp [Fin.ne_of_lt hij]
  | succ m ih =>
    intro i j hij; rw [pow_succ, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    by_cases hlj : j < l
    · rw [ih i l (by omega), zero_mul]
    · rw [hN l j hlj, mul_zero]

private lemma strictUpper_pow_eq_zero {R : Type*} [CommRing R] {d : ℕ}
    (N : Matrix (Fin d) (Fin d) R) (hN : ∀ i j : Fin d, ¬ i < j → N i j = 0) :
    N ^ d = 0 := by
  have hT : Nᵀ ^ d = 0 :=
    strictLower_pow_eq_zero Nᵀ fun i j hij ↦ by simpa [Matrix.transpose_apply] using hN j i hij
  rw [← Matrix.transpose_pow N d] at hT
  ext i j; simpa [Matrix.transpose_apply] using congr_fun (congr_fun hT j) i

private lemma one_add_mul_geom_neg_eq_one {R : Type*} [Ring R] {d : ℕ}
    (N : Matrix (Fin d) (Fin d) R) (hd : N ^ d = 0) :
    (1 + N) * (∑ m ∈ Finset.range d, (-N) ^ m) = 1 ∧
      (∑ m ∈ Finset.range d, (-N) ^ m) * (1 + N) = 1 := by
  have hsum : ∑ m ∈ Finset.range d, ((-N) ^ m - (-N) ^ (m + 1)) = 1 - (-N) ^ d := by
    simpa using Finset.sum_range_sub' (fun m ↦ (-N) ^ m) d
  have h1 : (1 - (-N)) * (∑ m ∈ Finset.range d, (-N) ^ m) = 1 - (-N) ^ d := by
    rw [Finset.mul_sum]
    exact (Finset.sum_congr rfl fun m _ ↦ by rw [sub_mul, one_mul, pow_succ']).trans hsum
  have h2 : (∑ m ∈ Finset.range d, (-N) ^ m) * (1 - (-N)) = 1 - (-N) ^ d := by
    rw [Finset.sum_mul]
    exact (Finset.sum_congr rfl fun m _ ↦ by rw [mul_sub, mul_one, pow_succ]).trans hsum
  have hpow : (-N) ^ d = 0 := by rw [neg_pow, hd, mul_zero]
  rw [sub_neg_eq_add, hpow, sub_zero] at h1 h2; exact ⟨h1, h2⟩

private noncomputable def linCoeff {σ : Type*} (c : σ) (f : MvPolynomial σ ℂ) : ℂ :=
  MvPolynomial.aeval (0 : σ → ℂ) (MvPolynomial.pderiv c f)

private lemma linCoeff_zero {σ : Type*} (c : σ) :
    linCoeff c 0 = 0 := by simp [linCoeff]

private lemma linCoeff_C {σ : Type*} (c : σ) (a : ℂ) :
    linCoeff c (MvPolynomial.C a) = 0 := by simp [linCoeff]

private lemma linCoeff_X {σ : Type*} [DecidableEq σ] (c x : σ) :
    linCoeff c (MvPolynomial.X x) = if x = c then 1 else 0 := by
  simp only [linCoeff, MvPolynomial.pderiv_X]; split_ifs with h <;> simp [h]

private lemma linCoeff_neg {σ : Type*} (c : σ) (f : MvPolynomial σ ℂ) :
    linCoeff c (-f) = -linCoeff c f := by simp [linCoeff]

private lemma linCoeff_add {σ : Type*} (c : σ) (f g : MvPolynomial σ ℂ) :
    linCoeff c (f + g) = linCoeff c f + linCoeff c g := by simp [linCoeff]

private lemma linCoeff_smul {σ : Type*} (c : σ) (a : ℂ) (f : MvPolynomial σ ℂ) :
    linCoeff c (a • f) = a * linCoeff c f := by simp [linCoeff]

private lemma linCoeff_sum {ι σ : Type*} (s : Finset ι) (c : σ) (f : ι → MvPolynomial σ ℂ) :
    linCoeff c (∑ i ∈ s, f i) = ∑ i ∈ s, linCoeff c (f i) := by simp [linCoeff]

private lemma linCoeff_matMul {d : ℕ} {σ : Type*} (c : σ)
    (A B : Matrix (Fin d) (Fin d) (MvPolynomial σ ℂ)) (i j : Fin d) :
    linCoeff c ((A * B) i j) =
      ∑ l : Fin d, (linCoeff c (A i l) * MvPolynomial.aeval 0 (B l j) +
        MvPolynomial.aeval 0 (A i l) * linCoeff c (B l j)) := by
  rw [Matrix.mul_apply, linCoeff_sum]
  exact Finset.sum_congr rfl fun l _ ↦ by simp [linCoeff]; ring

private lemma unitMat_eval_and_linCoeff {d : ℕ} [NeZero d] {σ : Type*}
    (N : Matrix (Fin d) (Fin d) (MvPolynomial σ ℂ)) (hdN : N ^ d = 0)
    (hN0 : ∀ i j, MvPolynomial.aeval (0 : σ → ℂ) (N i j) = 0) :
    (∀ i j, MvPolynomial.aeval (0 : σ → ℂ)
      (((1 : Matrix (Fin d) (Fin d) (MvPolynomial σ ℂ)) + N) i j) =
      (1 : Matrix (Fin d) (Fin d) ℂ) i j) ∧
    (∀ i j, MvPolynomial.aeval (0 : σ → ℂ) ((∑ k ∈ Finset.range d, (-N) ^ k) i j) =
      (1 : Matrix (Fin d) (Fin d) ℂ) i j) ∧
    (∀ c i j, linCoeff c (((1 : Matrix (Fin d) (Fin d) (MvPolynomial σ ℂ)) + N) i j) =
      linCoeff c (N i j)) ∧
    (∀ c i j, linCoeff c ((∑ k ∈ Finset.range d, (-N) ^ k) i j) = -linCoeff c (N i j)) := by
  have hd_pos : 0 < d := NeZero.pos d
  have h1_lin : ∀ c i j,
      linCoeff c ((1 : Matrix (Fin d) (Fin d) (MvPolynomial σ ℂ)) i j) = 0 := fun c i j ↦ by
    by_cases hij : i = j <;> simp [linCoeff, Matrix.one_apply, hij]
  have hpow0 : ∀ (k : ℕ) (hk : 1 ≤ k) (i j : Fin d),
      MvPolynomial.aeval (0 : σ → ℂ) (((-N) ^ k) i j) = 0 := by
    intro k hk; induction k with
    | zero => omega
    | succ k ih =>
      intro i j; rcases Nat.eq_zero_or_pos k with rfl | hk_pos
      · rw [pow_one, Matrix.neg_apply, map_neg, hN0, neg_zero]
      · rw [pow_succ, Matrix.mul_apply, map_sum]
        exact Finset.sum_eq_zero fun l _ ↦ by rw [map_mul, ih hk_pos i l, zero_mul]
  refine ⟨fun i j ↦ by rw [Matrix.add_apply, map_add, hN0, add_zero]; simp [Matrix.one_apply], ?_,
    fun c i j ↦ by rw [Matrix.add_apply, linCoeff_add, h1_lin, zero_add], ?_⟩
  · intro i j; rw [Matrix.sum_apply, map_sum, Finset.sum_eq_single 0]
    · simp [Matrix.one_apply]
    · intro k _ hk0; exact hpow0 k (Nat.pos_of_ne_zero hk0) i j
    · intro hm; exact False.elim (hm (Finset.mem_range.mpr hd_pos))
  · intro c i j; rw [Matrix.sum_apply, linCoeff_sum]
    by_cases hd1 : d = 1
    · have hN_eq : N = 0 := by rw [← pow_one N, ← hd1, hdN]
      subst hd1
      rw [Finset.sum_range_one, pow_zero, h1_lin, hN_eq, Matrix.zero_apply, linCoeff_zero,
        neg_zero]
    · rw [Finset.sum_eq_single 1]
      · simp [linCoeff]
      · intro k _ hk1; rcases Nat.eq_zero_or_pos k with rfl | hk_pos
        · exact h1_lin c i j
        · obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le (by omega : 2 ≤ k)
          have hpow : (-N) ^ (2 + k') = (-N) * ((-N) ^ (1 + k')) := by
            rw [← pow_succ']; congr 1; omega
          rw [hpow, linCoeff_matMul]; refine Finset.sum_eq_zero fun l _ ↦ ?_
          rw [Matrix.neg_apply, map_neg, hN0, neg_zero, hpow0 (1 + k') (by omega) l j]
          simp
      · intro hm; exact False.elim (hm (Finset.mem_range.mpr (by omega)))

private lemma prodUnitMat_eval_and_linCoeff {d : ℕ} {σ : Type*}
    (U V N₁ N₂ : Matrix (Fin d) (Fin d) (MvPolynomial σ ℂ))
    (hU0 : ∀ i j, MvPolynomial.aeval (0 : σ → ℂ) (U i j) = (1 : Matrix (Fin d) (Fin d) ℂ) i j)
    (hV0 : ∀ i j, MvPolynomial.aeval (0 : σ → ℂ) (V i j) = (1 : Matrix (Fin d) (Fin d) ℂ) i j)
    (hU_lin : ∀ c i j, linCoeff c (U i j) = linCoeff c (N₁ i j))
    (hV_lin : ∀ c i j, linCoeff c (V i j) = linCoeff c (N₂ i j)) :
    (∀ i j, MvPolynomial.aeval (0 : σ → ℂ) ((U * V) i j) = (1 : Matrix (Fin d) (Fin d) ℂ) i j) ∧
    (∀ c i j, linCoeff c ((U * V) i j) = linCoeff c (N₁ i j) + linCoeff c (N₂ i j)) := by
  refine ⟨fun i j ↦ ?_, fun c i j ↦ ?_⟩
  · rw [Matrix.mul_apply, map_sum]
    calc ∑ l : Fin d, MvPolynomial.aeval 0 (U i l * V l j)
        = ∑ l : Fin d, (1 : Matrix (Fin d) (Fin d) ℂ) i l * (1 : Matrix (Fin d) (Fin d) ℂ) l j :=
          Finset.sum_congr rfl fun l _ ↦ by rw [map_mul, hU0, hV0]
      _ = ((1 : Matrix (Fin d) (Fin d) ℂ) * (1 : Matrix (Fin d) (Fin d) ℂ)) i j := by
          symm; exact Matrix.mul_apply
      _ = (1 : Matrix (Fin d) (Fin d) ℂ) i j := by rw [Matrix.one_mul]
  · rw [linCoeff_matMul]
    simp only [hV0, hU0, Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul,
      Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      hU_lin, hV_lin]

private lemma pow_eq_pow_iff_modEq_of_isPrimitiveRoot {q : ℂ} {n : ℕ}
    (hq : IsPrimitiveRoot q n) (hn : 0 < n) (a b : ℕ) :
    q ^ a = q ^ b ↔ a % n = b % n := by
  have hq0 : q ≠ 0 := hq.ne_zero hn.ne'
  suffices h : ∀ u v : ℕ, u ≤ v → (q ^ u = q ^ v ↔ u % n = v % n) by
    rcases le_total a b with hab | hba
    · exact h a b hab
    · exact (eq_comm.trans (h b a hba)).trans eq_comm
  intro u v huv
  have hsub : q ^ v = q ^ u * q ^ (v - u) := by rw [← pow_add]; congr 1; omega
  rw [hsub]; constructor
  · intro heq
    obtain ⟨k, hk⟩ := (hq.pow_eq_one_iff_dvd (v - u)).mp
      (mul_left_cancel₀ (pow_ne_zero u hq0) (by rw [mul_one]; exact heq.symm))
    have hv : v = u + n * k := by omega
    rw [hv, Nat.add_mul_mod_self_left]
  · intro hmod
    have hu_div := Nat.div_add_mod u n; have hv_div := Nat.div_add_mod v n
    obtain ⟨k, hk⟩ : n ∣ v - u := ⟨v / n - u / n, by rw [Nat.mul_sub]; omega⟩
    rw [hk, pow_mul, hq.pow_eq_one, one_pow, mul_one]

private def isPrimCorePair (d n : ℕ) (p : Fin d × Fin d) : Prop :=
  ((d / n) * n ≤ (p.1 : ℕ) ∧ (d / n) * n ≤ (p.2 : ℕ)) ∨
    ((p.1 : ℕ) < (d / n) * n ∧ p.1 = p.2)

private instance instDecidableIsPrimCorePair (d n : ℕ) (p : Fin d × Fin d) :
    Decidable (isPrimCorePair d n p) :=
  inferInstanceAs (Decidable (((d / n) * n ≤ (p.1 : ℕ) ∧ (d / n) * n ≤ (p.2 : ℕ)) ∨
    ((p.1 : ℕ) < (d / n) * n ∧ p.1 = p.2)))

private abbrev PrimConjIdx (d n : ℕ) : Type := {p : Fin d × Fin d // ¬ isPrimCorePair d n p}
private abbrev PrimCoreIdx (d n : ℕ) : Type := {p : Fin d × Fin d // isPrimCorePair d n p}
private abbrev PrimWitnessVar (d n : ℕ) : Type :=
  (PrimConjIdx d n ⊕ PrimCoreIdx d n) ⊕ Fin (d / n)

private lemma card_primWitnessVar (d n : ℕ) :
    Fintype.card (PrimWitnessVar d n) = d ^ 2 + d / n := by
  rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_fin]
  dsimp only [PrimConjIdx, PrimCoreIdx]
  have hcompl := Fintype.card_subtype_compl (α := Fin d × Fin d) (isPrimCorePair d n)
  have hle := Fintype.card_subtype_le (α := Fin d × Fin d) (isPrimCorePair d n)
  rw [Fintype.card_prod, Fintype.card_fin, ← sq] at hcompl hle
  omega

private def primBlockShift (d n : ℕ) (hn : 0 < n) (i : Fin d) : Fin d :=
  if hi : (i : ℕ) < (d / n) * n then
    ⟨((i : ℕ) / n) * n + ((i : ℕ) + 1) % n, by
      have hdiv_lt : (i : ℕ) / n < d / n := (Nat.div_lt_iff_lt_mul hn).mpr hi
      have hmod_lt : ((i : ℕ) + 1) % n < n := Nat.mod_lt _ hn
      have hle : ((i : ℕ) / n + 1) * n ≤ (d / n) * n := Nat.mul_le_mul_right n hdiv_lt
      have hkn : (d / n) * n ≤ d := Nat.div_mul_le_self d n
      rw [Nat.add_mul, one_mul] at hle; omega⟩
  else i

private lemma primBlockShift_lt {d n : ℕ} (hn : 0 < n) {i : Fin d}
    (hi : (i : ℕ) < (d / n) * n) : (primBlockShift d n hn i : ℕ) < (d / n) * n := by
  simp only [primBlockShift, hi, ↓reduceDIte]
  have hdiv_lt : (i : ℕ) / n < d / n := (Nat.div_lt_iff_lt_mul hn).mpr hi
  have hmod_lt : ((i : ℕ) + 1) % n < n := Nat.mod_lt _ hn
  have hle : ((i : ℕ) / n + 1) * n ≤ (d / n) * n := Nat.mul_le_mul_right n hdiv_lt
  rw [Nat.add_mul, one_mul] at hle; omega

private lemma primBlockShift_ne_self {d n : ℕ} (hn2 : 2 ≤ n) {i : Fin d}
    (hi : (i : ℕ) < (d / n) * n) : primBlockShift d n (by omega) i ≠ i := by
  intro heq; have hval := congrArg Fin.val heq
  simp only [primBlockShift, hi, ↓reduceDIte] at hval
  rw [Nat.mul_comm ((i : ℕ) / n) n] at hval
  have hd1 := Nat.div_add_mod ((i : ℕ) + 1) n
  have hmul : n * (((i : ℕ) + 1) / n - (i : ℕ) / n) = 1 := by
    rw [Nat.mul_sub]; omega
  rcases Nat.eq_zero_or_pos (((i : ℕ) + 1) / n - (i : ℕ) / n) with h0 | hpos
  · rw [h0, mul_zero] at hmul; omega
  · have hge : 2 * 1 ≤ n * (((i : ℕ) + 1) / n - (i : ℕ) / n) := Nat.mul_le_mul hn2 hpos
    omega

private noncomputable def primWitnessLowMat (d n : ℕ) :
    Matrix (Fin d) (Fin d) (MvPolynomial (PrimWitnessVar d n) ℂ) :=
  Matrix.of fun i j ↦
    if h : j < i ∧ ¬ isPrimCorePair d n (i, j) then
      MvPolynomial.X (Sum.inl (Sum.inl ⟨(i, j), h.2⟩))
    else 0

private noncomputable def primWitnessUpMat (d n : ℕ) :
    Matrix (Fin d) (Fin d) (MvPolynomial (PrimWitnessVar d n) ℂ) :=
  Matrix.of fun i j ↦
    if h : i < j ∧ ¬ isPrimCorePair d n (i, j) then
      MvPolynomial.X (Sum.inl (Sum.inl ⟨(i, j), h.2⟩))
    else 0

private noncomputable def primWitnessJCore (q : ℂ) (d n : ℕ) (hn : 0 < n) :
    Matrix (Fin d) (Fin d) (MvPolynomial (PrimWitnessVar d n) ℂ) :=
  Matrix.diagonal fun i : Fin d ↦
    if hi : (i : ℕ) < (d / n) * n then
      ((q ^ (n - 1)) ^ ((i : ℕ) % n)) •
        (MvPolynomial.X (Sum.inr ⟨(i : ℕ) / n, (Nat.div_lt_iff_lt_mul hn).mpr hi⟩) +
          MvPolynomial.C (((i : ℕ) / n + 1 : ℕ) : ℂ))
    else 0

private noncomputable def primWitnessQCore (d n : ℕ) (hn : 0 < n) :
    Matrix (Fin d) (Fin d) (MvPolynomial (PrimWitnessVar d n) ℂ) :=
  Matrix.of fun i j ↦
    if h : isPrimCorePair d n (i, j) then
      if (d / n) * n ≤ (i : ℕ) then MvPolynomial.X (Sum.inl (Sum.inr ⟨(i, j), h⟩)) else 0
    else if h2 : isPrimCorePair d n (j, j) ∧ primBlockShift d n hn j = i then
      MvPolynomial.X (Sum.inl (Sum.inr ⟨(j, j), h2.1⟩))
    else 0

private noncomputable def primWitnessPolyMap (q : ℂ) (d n : ℕ) (hn : 0 < n) :
    (Fin 2 × Fin d × Fin d) → MvPolynomial (PrimWitnessVar d n) ℂ :=
  let Nlow := primWitnessLowMat d n
  let Nup := primWitnessUpMat d n
  let P := ((1 : Matrix (Fin d) (Fin d) _) + Nlow) * ((1 : Matrix (Fin d) (Fin d) _) + Nup)
  let Pinv := (∑ m ∈ Finset.range d, (-Nup) ^ m) * (∑ m ∈ Finset.range d, (-Nlow) ^ m)
  let Xmat := P * primWitnessQCore d n hn * Pinv
  let Ymat := P * primWitnessJCore q d n hn * Pinv
  fun idx ↦ Fin.cases (Xmat idx.2.1 idx.2.2) (fun _ ↦ Ymat idx.2.1 idx.2.2) idx.1

private lemma mat_map_pow {d : ℕ} {R S : Type*} [Ring R] [Ring S] (f : R →+* S)
    (M : Matrix (Fin d) (Fin d) R) (k : ℕ) : (M ^ k).map f = (M.map f) ^ k := by
  induction k with
  | zero => ext i j; simp [Matrix.one_apply, apply_ite f]
  | succ k ih => rw [pow_succ, pow_succ, ← ih]; ext i j; simp [Matrix.mul_apply, map_sum, map_mul]

private lemma mat_map_mul {d : ℕ} {R S : Type*} [NonAssocSemiring R]
    [NonAssocSemiring S] (f : R →+* S)
    (A B : Matrix (Fin d) (Fin d) R) : (A * B).map f = A.map f * B.map f := by
  ext i j; simp [Matrix.mul_apply, map_sum, map_mul]

private lemma mat_map_sum {ι : Type*} {d : ℕ} {R S : Type*} [NonAssocSemiring R]
    [NonAssocSemiring S] (f : R →+* S) (s : Finset ι) (M : ι → Matrix (Fin d) (Fin d) R) :
    (∑ m ∈ s, M m).map f = ∑ m ∈ s, (M m).map f := by
  ext i j; simp [Matrix.sum_apply, map_sum]

private lemma mat_map_neg {d : ℕ} {R S : Type*} [Ring R] [Ring S] (f : R →+* S)
    (M : Matrix (Fin d) (Fin d) R) : (-M).map f = -(M.map f) := by
  ext i j; simp

private lemma range_primWitnessPolyMap_subset {q : ℂ} {d n : ℕ} [NeZero d]
    (hq : IsPrimitiveRoot q n) (hn : 0 < n) (hq1 : q ≠ 1) :
    Set.range (fun (v : PrimWitnessVar d n → ℂ) idx ↦
        MvPolynomial.aeval v (primWitnessPolyMap q d n hn idx)) ⊆
      ncZeroCoordsAt d {qCommutatorPoly q} := by
  have hn2 : 2 ≤ n := by
    rcases eq_or_ne n 1 with rfl | hn1
    · exact False.elim (hq1 (by simpa using hq.pow_eq_one))
    · omega
  rintro _ ⟨v, rfl⟩
  rw [mem_ncZeroCoordsAt_iff]; intro p hp
  rw [Set.mem_singleton_iff.mp hp, lift_qCommutatorPoly]
  let ev : MvPolynomial (PrimWitnessVar d n) ℂ →ₐ[ℂ] ℂ := MvPolynomial.aeval v
  let evRing : MvPolynomial (PrimWitnessVar d n) ℂ →+* ℂ := ev.toRingHom
  let Nlow : Matrix (Fin d) (Fin d) ℂ := (primWitnessLowMat d n).map ev
  let Nup : Matrix (Fin d) (Fin d) ℂ := (primWitnessUpMat d n).map ev
  let P : Matrix (Fin d) (Fin d) ℂ := (1 + Nlow) * (1 + Nup)
  let Pinv : Matrix (Fin d) (Fin d) ℂ :=
    (∑ m ∈ Finset.range d, (-Nup) ^ m) * (∑ m ∈ Finset.range d, (-Nlow) ^ m)
  let Qc : Matrix (Fin d) (Fin d) ℂ := (primWitnessQCore d n hn).map ev
  let Jc : Matrix (Fin d) (Fin d) ℂ := (primWitnessJCore q d n hn).map ev
  have hU := one_add_mul_geom_neg_eq_one Nlow (strictLower_pow_eq_zero Nlow fun i j hij ↦ by
    simp [Nlow, primWitnessLowMat, hij])
  have hV := one_add_mul_geom_neg_eq_one Nup (strictUpper_pow_eq_zero Nup fun i j hij ↦ by
    simp [Nup, primWitnessUpMat, hij])
  have hinv_P : Pinv * P = 1 := by
    calc Pinv * P = (∑ m ∈ Finset.range d, (-Nup) ^ m) *
          ((∑ m ∈ Finset.range d, (-Nlow) ^ m) * (1 + Nlow)) * (1 + Nup) := by
          simp [P, Pinv, Matrix.mul_assoc]
      _ = 1 := by rw [hU.2, Matrix.mul_one, hV.2]
  have hcore : Qc * Jc = q • (Jc * Qc) := by
    ext i j
    simp only [Qc, Jc, primWitnessJCore, Matrix.mul_apply, Matrix.map_apply,
      Matrix.diagonal_apply, Matrix.smul_apply, smul_eq_mul]
    by_cases htrail : (d / n) * n ≤ (j : ℕ)
    · have hj_not : ¬ (j : ℕ) < (d / n) * n := by omega
      have hQ_zero : ∀ l : Fin d, ev ((primWitnessQCore d n hn) l j) = 0 ∨
          (d / n) * n ≤ (l : ℕ) := by
        intro l; dsimp only [primWitnessQCore, Matrix.of_apply]; split_ifs with h1 h2 h3
        · exact Or.inr h2
        · exact Or.inl (map_zero ev)
        · simp only [primBlockShift, hj_not, ↓reduceDIte] at h3
          obtain ⟨hjj, rfl⟩ := h3
          exact False.elim (h1 hjj)
        · exact Or.inl (map_zero ev)
      rw [Finset.sum_eq_zero fun l _ ↦ by
            by_cases hlj : l = j
            · subst hlj; simp only [↓reduceIte, hj_not, ↓reduceDIte, map_zero, mul_zero]
            · simp only [hlj, ↓reduceIte, map_zero, mul_zero],
          Finset.sum_eq_zero fun l _ ↦ by
            by_cases hil : i = l
            · subst hil; rcases hQ_zero i with h0 | hi_ge
              · simp only [↓reduceIte, h0, mul_zero]
              · have hi_not : ¬ (i : ℕ) < (d / n) * n := by omega
                simp only [↓reduceIte, hi_not, ↓reduceDIte, map_zero, zero_mul]
            · simp only [hil, ↓reduceIte, map_zero, zero_mul], mul_zero]
    · have hj_lt : (j : ℕ) < (d / n) * n := by omega
      have hj_core : isPrimCorePair d n (j, j) := Or.inr ⟨hj_lt, rfl⟩
      let i₀ : Fin d := primBlockShift d n hn j
      have hi₀_lt : (i₀ : ℕ) < (d / n) * n := primBlockShift_lt hn hj_lt
      have hQj_col : ∀ l : Fin d, ev ((primWitnessQCore d n hn) l j) =
          if l = i₀ then v (Sum.inl (Sum.inr ⟨(j, j), hj_core⟩)) else 0 := by
        intro l; dsimp only [primWitnessQCore, Matrix.of_apply]
        by_cases h1 : isPrimCorePair d n (l, j)
        · simp only [h1, ↓reduceDIte]; dsimp only [isPrimCorePair] at h1
          rcases h1 with ⟨_, _⟩ | ⟨_, hlj⟩
          · omega
          · have hnot_ge : ¬ (d / n) * n ≤ (l : ℕ) := by omega
            have hne_i₀ : l ≠ i₀ := by
              rw [hlj]; exact (primBlockShift_ne_self hn2 hj_lt).symm
            simp only [hnot_ge, ↓reduceIte, hne_i₀]; exact map_zero ev
        · simp only [h1, ↓reduceDIte]; by_cases hli₀ : l = i₀
          · subst hli₀
            have h2 : isPrimCorePair d n (j, j) ∧ primBlockShift d n hn j = i₀ := ⟨hj_core, rfl⟩
            simp only [h2, and_self, ↓reduceDIte, ↓reduceIte, ev, MvPolynomial.aeval_X]
          · have hnot2 : ¬ (isPrimCorePair d n (j, j) ∧ primBlockShift d n hn j = l) :=
              fun h2 ↦ hli₀ h2.2.symm
            simp only [hnot2, ↓reduceDIte, hli₀, ↓reduceIte]; exact map_zero ev
      have hval_i₀ : (i₀ : ℕ) = n * ((j : ℕ) / n) + ((j : ℕ) + 1) % n := by
        simp only [i₀, primBlockShift, hj_lt, ↓reduceDIte]; ring
      have hdiv_i₀ : (i₀ : ℕ) / n = (j : ℕ) / n := by
        rw [hval_i₀, Nat.mul_add_div hn, Nat.div_eq_of_lt (Nat.mod_lt _ hn), add_zero]
      have hmod_i₀ : (i₀ : ℕ) % n = ((j : ℕ) + 1) % n := by
        rw [hval_i₀, Nat.mul_add_mod, Nat.mod_mod]
      rw [Finset.sum_eq_single j (fun l _ hlj ↦ by simp [hlj])
            (fun hm ↦ False.elim (hm (mem_univ j))),
          Finset.sum_eq_single i (fun l _ hli ↦ by simp [hli.symm])
            (fun hm ↦ False.elim (hm (mem_univ i)))]
      simp only [↓reduceIte, hj_lt, ↓reduceDIte]; rw [hQj_col i]
      by_cases hii₀ : i = i₀
      · subst hii₀
        simp only [↓reduceIte, hi₀_lt, ↓reduceDIte, hdiv_i₀, hmod_i₀, map_smul, map_add,
          ev, MvPolynomial.aeval_X, MvPolynomial.aeval_C, smul_eq_mul]
        let qInv : ℂ := q ^ (n - 1)
        have hqqInv : q * qInv = 1 := by
          dsimp only [qInv]; rw [← pow_succ', Nat.sub_add_cancel hn, hq.pow_eq_one]
        have hqInv_n : qInv ^ n = 1 := by
          dsimp only [qInv]; rw [← pow_mul, Nat.mul_comm, pow_mul, hq.pow_eq_one, one_pow]
        have hqInv_mod : ∀ k : ℕ, qInv ^ (k % n) = qInv ^ k := fun k ↦ by
          calc qInv ^ (k % n) = (qInv ^ n) ^ (k / n) * qInv ^ (k % n) := by
                rw [hqInv_n, one_pow, one_mul]
            _ = qInv ^ (n * (k / n) + k % n) := by rw [← pow_mul, ← pow_add]
            _ = qInv ^ k := by rw [Nat.div_add_mod]
        have hq_step : q * qInv ^ (((j : ℕ) + 1) % n) = qInv ^ ((j : ℕ) % n) := by
          rw [hqInv_mod ((j : ℕ) + 1), hqInv_mod (j : ℕ), pow_succ', ← mul_assoc, hqqInv, one_mul]
        calc v (Sum.inl (Sum.inr ⟨(j, j), hj_core⟩)) *
              (qInv ^ ((j : ℕ) % n) * (v (Sum.inr ⟨(j : ℕ) / n, _⟩) + ↑((j : ℕ) / n + 1)))
            = v (Sum.inl (Sum.inr ⟨(j, j), hj_core⟩)) *
              ((q * qInv ^ (((j : ℕ) + 1) % n)) *
                (v (Sum.inr ⟨(j : ℕ) / n, _⟩) + ↑((j : ℕ) / n + 1))) := by rw [hq_step]
          _ = q * (qInv ^ (((j : ℕ) + 1) % n) *
              (v (Sum.inr ⟨(j : ℕ) / n, _⟩) + ↑((j : ℕ) / n + 1)) *
              v (Sum.inl (Sum.inr ⟨(j, j), hj_core⟩))) := by ring
      · simp [hii₀]
  have hP_ev : P = (((1 : Matrix (Fin d) (Fin d) _) + primWitnessLowMat d n) *
      ((1 : Matrix (Fin d) (Fin d) _) + primWitnessUpMat d n)).map evRing := by
    ext i j
    simp only [P, Nlow, Nup, evRing, Matrix.mul_apply, Matrix.add_apply,
      Matrix.one_apply, Matrix.map_apply, map_sum, map_mul, map_add, apply_ite evRing, map_one,
      map_zero]
    rfl
  have hPinv_ev : Pinv = ((∑ m ∈ Finset.range d, (-primWitnessUpMat d n) ^ m) *
      (∑ m ∈ Finset.range d, (-primWitnessLowMat d n) ^ m)).map evRing := by
    rw [mat_map_mul evRing, mat_map_sum evRing, mat_map_sum evRing]
    simp only [mat_map_pow evRing, mat_map_neg evRing]; rfl
  have hX_eq : (Matrix.of fun i j : Fin d ↦ ev (primWitnessPolyMap q d n hn (0, i, j))) =
      P * Qc * Pinv := by
    rw [hP_ev, hPinv_ev]; change _ = _ * (primWitnessQCore d n hn).map evRing * _
    rw [← mat_map_mul evRing, ← mat_map_mul evRing]; ext i j; rfl
  have hY_eq : (Matrix.of fun i j : Fin d ↦ ev (primWitnessPolyMap q d n hn (1, i, j))) =
      P * Jc * Pinv := by
    rw [hP_ev, hPinv_ev]; change _ = _ * (primWitnessJCore q d n hn).map evRing * _
    rw [← mat_map_mul evRing, ← mat_map_mul evRing]; ext i j; rfl
  rw [hX_eq, hY_eq]
  have hconj : (P * Qc * Pinv) * (P * Jc * Pinv) = q • ((P * Jc * Pinv) * (P * Qc * Pinv)) := by
    calc (P * Qc * Pinv) * (P * Jc * Pinv)
        = P * Qc * (Pinv * P) * Jc * Pinv := by simp [Matrix.mul_assoc]
      _ = P * (Qc * Jc) * Pinv := by rw [hinv_P, Matrix.mul_one]; simp [Matrix.mul_assoc]
      _ = P * (q • (Jc * Qc)) * Pinv := by rw [hcore]
      _ = q • (P * Jc * (Pinv * P) * Qc * Pinv) := by rw [hinv_P]; simp [Matrix.mul_assoc]
      _ = q • ((P * Jc * Pinv) * (P * Qc * Pinv)) := by simp [Matrix.mul_assoc]
  exact sub_eq_zero.mpr hconj

/-- **Primitive root of unity noncommutative dimension (`\label{q ru}`, Section 1 lines 103–105
& Section 4 lines 281–421)**: for any $d \ge 1$ and any primitive $n$-th root of unity
$q \ne 1$ ($n > 0$), the Zariski Krull dimension of `ncZeroCoordsAt d {qCommutatorPoly q}`
equals $d^2 + \lfloor d / n \rfloor$. -/
theorem ncZeroCoordsAt_qCommutatorPoly_dim_eq_of_isPrimitiveRoot {d n : ℕ} [NeZero d]
    {q : ℂ} (hq : IsPrimitiveRoot q n) (hn : 0 < n) (hq1 : q ≠ 1) :
    @topologicalKrullDim {z // z ∈ ncZeroCoordsAt d {qCommutatorPoly q}}
        (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology ℂ (Fin 2 × Fin d × Fin d))) =
      ((d ^ 2 + d / n : ℕ) : WithBot ℕ∞) := by
  let _ : TopologicalSpace (Fin 2 × Fin d × Fin d → ℂ) :=
    affineZariskiTopology ℂ (Fin 2 × Fin d × Fin d)
  refine le_antisymm (ncZeroCoordsAt_qCommutatorPoly_dim_le_of_isPrimitiveRoot hq hn hq1) ?_
  have hmono :=
    topologicalKrullDim_subspace_mono (range_primWitnessPolyMap_subset (d := d) hq hn hq1)
  rw [← Set.image_univ] at hmono
  refine le_trans ?_ hmono
  let m : ℕ := Fintype.card (PrimWitnessVar d n)
  rw [← card_primWitnessVar d n]
  let eVar : Fin m ≃ PrimWitnessVar d n := (Fintype.equivFin (PrimWitnessVar d n)).symm
  let rIdxFun : PrimWitnessVar d n → Fin 2 × Fin d × Fin d := fun u ↦
    match u with
    | Sum.inl (Sum.inl p) => (1, p.1.1, p.1.2)
    | Sum.inl (Sum.inr p) =>
      if (d / n) * n ≤ (p.1.1 : ℕ) then (0, p.1.1, p.1.2)
      else (0, primBlockShift d n hn p.1.1, p.1.1)
    | Sum.inr t =>
      (1, ⟨t.1 * n, lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right t.2 hn) (Nat.div_mul_le_self d n)⟩,
       ⟨t.1 * n, lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right t.2 hn) (Nat.div_mul_le_self d n)⟩)
  have hdiag_core : ∀ i : Fin d, isPrimCorePair d n (i, i) := fun i ↦ by
    dsimp only [isPrimCorePair]
    by_cases hi : (i : ℕ) < (d / n) * n
    · exact Or.inr ⟨hi, rfl⟩
    · exact Or.inl ⟨by omega, by omega⟩
  have hrIdx_inj : Function.Injective rIdxFun := by
    intro u₁ u₂ heq
    rcases u₁ with (⟨⟨i₁, j₁⟩, hc₁⟩ | ⟨⟨i₁, j₁⟩, hc₁⟩) | t₁ <;>
      rcases u₂ with (⟨⟨i₂, j₂⟩, hc₂⟩ | ⟨⟨i₂, j₂⟩, hc₂⟩) | t₂ <;>
      dsimp only [rIdxFun] at heq
    · injection heq with _ hp; injection hp with hi hj; subst hi; subst hj; rfl
    · split_ifs at heq <;> cases heq
    · injection heq with _ hp; injection hp with hi hj; subst hi; subst hj
      exact False.elim (hc₁ (hdiag_core _))
    · split_ifs at heq <;> cases heq
    · split_ifs at heq with h1 h2 h3
      · injection heq with _ hp; injection hp with hi hj; subst hi; subst hj; rfl
      · injection heq with _ hp; injection hp with hi _
        have hlt := primBlockShift_lt hn (by omega : (i₂ : ℕ) < (d / n) * n)
        have hv := congrArg Fin.val hi; omega
      · injection heq with _ hp; injection hp with hi _
        have hlt := primBlockShift_lt hn (by omega : (i₁ : ℕ) < (d / n) * n)
        have hv := congrArg Fin.val hi; omega
      · injection heq with _ hp; injection hp with _ hi
        have hi_eq : i₁ = i₂ := hi; subst hi_eq
        dsimp only [isPrimCorePair, Prod.fst, Prod.snd] at hc₁ hc₂
        rcases hc₁ with ⟨_, _⟩ | ⟨_, heq₁⟩ <;> rcases hc₂ with ⟨_, _⟩ | ⟨_, heq₂⟩ <;> try omega
        subst j₁; subst j₂; rfl
    · split_ifs at heq <;> cases heq
    · injection heq with _ hp; injection hp with hi hj; subst hi; subst hj
      exact False.elim (hc₂ (hdiag_core _))
    · split_ifs at heq <;> cases heq
    · injection heq with _ hp; injection hp with hi _
      exact congrArg Sum.inr (Fin.ext (Nat.eq_of_mul_eq_mul_right hn (congrArg Fin.val hi)))
  let rIdx : Fin m ↪ Fin 2 × Fin d × Fin d :=
    ⟨rIdxFun ∘ eVar, hrIdx_inj.comp eVar.injective⟩
  let cIdx : Fin m ↪ PrimWitnessVar d n := eVar.toEmbedding
  let qInv : ℂ := q ^ (n - 1)
  let μ₀ : Fin d → ℂ := fun i ↦
    if (i : ℕ) < (d / n) * n then
      qInv ^ ((i : ℕ) % n) * (((i : ℕ) / n + 1 : ℕ) : ℂ)
    else 0
  have hqInv0 : qInv ≠ 0 := pow_ne_zero _ (hq.ne_zero hn.ne')
  have hμ_ne : ∀ i j : Fin d, ¬ isPrimCorePair d n (i, j) → μ₀ j - μ₀ i ≠ 0 := by
    intro i j hnot heq; dsimp only [isPrimCorePair] at hnot
    have hμeq : μ₀ i = μ₀ j := (sub_eq_zero.mp heq).symm
    have hne_ij : i ≠ j := by rintro rfl; exact hnot (hdiag_core i)
    by_cases hi : (i : ℕ) < (d / n) * n <;> by_cases hj : (j : ℕ) < (d / n) * n
    · simp only [μ₀, hi, hj, ↓reduceIte] at hμeq
      have hnorm := congrArg (fun z : ℂ ↦ ‖z‖) hμeq
      have hqn : ‖q‖ = 1 :=
        (pow_eq_one_iff_of_nonneg (norm_nonneg q) hn.ne').mp
          (by rw [← norm_pow, hq.pow_eq_one, norm_one])
      have hqInvn : ‖qInv‖ = 1 := by dsimp only [qInv]; rw [norm_pow, hqn, one_pow]
      simp only [norm_mul, norm_pow, hqInvn, one_pow, one_mul, Complex.norm_natCast] at hnorm
      have hdiv1 : (i : ℕ) / n + 1 = (j : ℕ) / n + 1 := by exact_mod_cast hnorm
      have hdiv_eq : (i : ℕ) / n = (j : ℕ) / n := by omega
      have hcast_ne : (((i : ℕ) / n + 1 : ℕ) : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
      have hqInv_pow : q ^ ((n - 1) * ((i : ℕ) % n)) = q ^ ((n - 1) * ((j : ℕ) % n)) := by
        rw [hdiv_eq] at hμeq
        simpa [qInv, pow_mul] using mul_right_cancel₀ (by rw [← hdiv_eq]; exact hcast_ne) hμeq
      rw [pow_eq_pow_iff_modEq_of_isPrimitiveRoot hq hn] at hqInv_pow
      have hsub : ∀ x : ℕ, (n - 1) * x + x = n * x := fun x ↦ by
        calc (n - 1) * x + x = (n - 1 + 1) * x := by ring
          _ = n * x := by rw [Nat.sub_add_cancel hn]
      have hstep : ∀ x : ℕ, (((n - 1) * (x % n)) % n + x % n) % n = 0 := fun x ↦ by
        conv_lhs => arg 1; arg 2; rw [← Nat.mod_mod x n]
        rw [← Nat.add_mod, hsub, Nat.mul_mod_right]
      have hi0 := hstep (i : ℕ)
      have hj0 := hstep (j : ℕ)
      rw [hqInv_pow] at hi0
      set r := ((n - 1) * ((j : ℕ) % n)) % n
      have hsum_cases : ∀ a : ℕ, a < n → (r + a) % n = 0 → r + a = 0 ∨ r + a = n := by
        intro a ha hmod0
        have hr_lt : r < n := Nat.mod_lt _ hn
        have hd := Nat.div_add_mod (r + a) n
        rw [hmod0, add_zero] at hd
        have hq_lt : (r + a) / n < 2 :=
          (Nat.div_lt_iff_lt_mul hn).mpr (by omega : r + a < 2 * n)
        interval_cases (r + a) / n
        · rw [mul_zero] at hd; exact Or.inl hd.symm
        · rw [mul_one] at hd; exact Or.inr hd.symm
      have hi_lt_n : (i : ℕ) % n < n := Nat.mod_lt _ hn
      have hj_lt_n : (j : ℕ) % n < n := Nat.mod_lt _ hn
      have hi_cases := hsum_cases ((i : ℕ) % n) hi_lt_n hi0
      have hj_cases := hsum_cases ((j : ℕ) % n) hj_lt_n hj0
      have hmod_eq : (i : ℕ) % n = (j : ℕ) % n := by
        rcases hi_cases with hia | hib <;> rcases hj_cases with hja | hjb <;> omega
      have hmul_q : n * ((i : ℕ) / n) = n * ((j : ℕ) / n) := congrArg (n * ·) hdiv_eq
      have hdi := Nat.div_add_mod (i : ℕ) n; have hdj := Nat.div_add_mod (j : ℕ) n
      exact hne_ij (Fin.ext (by omega))
    · simp only [μ₀, hi, hj, ↓reduceIte] at hμeq
      exact mul_ne_zero (pow_ne_zero _ hqInv0)
        (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)) hμeq
    · simp only [μ₀, hi, hj, ↓reduceIte] at hμeq
      exact mul_ne_zero (pow_ne_zero _ hqInv0)
        (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)) hμeq.symm
    · exact hnot (Or.inl ⟨by omega, by omega⟩)
  let Nlow := primWitnessLowMat d n
  let Nup := primWitnessUpMat d n
  let U := (1 : Matrix (Fin d) (Fin d) _) + Nlow
  let Uinv := ∑ k ∈ Finset.range d, (-Nlow) ^ k
  let V := (1 : Matrix (Fin d) (Fin d) _) + Nup
  let Vinv := ∑ k ∈ Finset.range d, (-Nup) ^ k
  let P := U * V
  let Pinv := Vinv * Uinv
  obtain ⟨hU0, hUinv0, hU_lin, hUinv_lin⟩ := unitMat_eval_and_linCoeff Nlow
    (strictLower_pow_eq_zero Nlow fun i j hij ↦ by simp [Nlow, primWitnessLowMat, hij])
    fun i j ↦ by dsimp only [Nlow, primWitnessLowMat, Matrix.of_apply]; split_ifs <;> simp
  obtain ⟨hV0, hVinv0, hV_lin, hVinv_lin⟩ := unitMat_eval_and_linCoeff Nup
    (strictUpper_pow_eq_zero Nup fun i j hij ↦ by simp [Nup, primWitnessUpMat, hij])
    fun i j ↦ by dsimp only [Nup, primWitnessUpMat, Matrix.of_apply]; split_ifs <;> simp
  obtain ⟨hP0, hP_lin⟩ := prodUnitMat_eval_and_linCoeff U V Nlow Nup hU0 hV0 hU_lin hV_lin
  obtain ⟨hPinv0, hPinv_lin⟩ :=
    prodUnitMat_eval_and_linCoeff Vinv Uinv (-Nup) (-Nlow) hVinv0 hUinv0
      (fun c i j ↦ by dsimp only [Vinv]; rw [hVinv_lin, Matrix.neg_apply, linCoeff_neg])
      (fun c i j ↦ by dsimp only [Uinv]; rw [hUinv_lin, Matrix.neg_apply, linCoeff_neg])
  have hQ0 : ∀ i j, MvPolynomial.aeval (0 : PrimWitnessVar d n → ℂ)
      ((primWitnessQCore d n hn) i j) = 0 := fun i j ↦ by
    dsimp only [primWitnessQCore, Matrix.of_apply]; split_ifs <;> simp
  have hJ0 : ∀ i j, MvPolynomial.aeval (0 : PrimWitnessVar d n → ℂ)
      ((primWitnessJCore q d n hn) i j) = (Matrix.diagonal μ₀) i j := fun i j ↦ by
    dsimp only [primWitnessJCore, Matrix.diagonal_apply, μ₀, qInv]
    split_ifs <;> simp only [map_zero, map_smul, map_add, MvPolynomial.aeval_X,
      MvPolynomial.aeval_C, Pi.zero_apply, zero_add, smul_eq_mul, Algebra.algebraMap_self,
      RingHom.id_apply, Nat.cast_add, Nat.cast_one]
  have hX_lin : ∀ c i j,
      linCoeff c ((P * primWitnessQCore d n hn * Pinv) i j) =
        linCoeff c ((primWitnessQCore d n hn) i j) := by
    intro c i j; dsimp only [P, Pinv]; rw [linCoeff_matMul]
    have hPQ0 : ∀ l, MvPolynomial.aeval (0 : PrimWitnessVar d n → ℂ)
        ((U * V * primWitnessQCore d n hn) i l) = 0 := fun l ↦ by
      rw [Matrix.mul_apply, map_sum]
      exact Finset.sum_eq_zero fun k _ ↦ by rw [map_mul, hQ0, mul_zero]
    simp only [hPinv0, hPQ0, Matrix.one_apply, mul_ite, mul_one, mul_zero, zero_mul, add_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, linCoeff_matMul, hQ0, hP0, zero_add,
      ite_mul, one_mul, Finset.sum_ite_eq']
  have hY_lin : ∀ c i j,
      linCoeff c ((P * primWitnessJCore q d n hn * Pinv) i j) =
        linCoeff c ((primWitnessJCore q d n hn) i j) +
          (linCoeff c (Nlow i j) + linCoeff c (Nup i j)) * (μ₀ j - μ₀ i) := by
    intro c i j; dsimp only [P, Pinv]; rw [linCoeff_matMul]
    have hPJ0 : ∀ a b, MvPolynomial.aeval (0 : PrimWitnessVar d n → ℂ)
        ((U * V * primWitnessJCore q d n hn) a b) = (Matrix.diagonal μ₀) a b := fun a b ↦ by
      rw [Matrix.mul_apply, map_sum]
      simp only [map_mul, hP0, hJ0, Matrix.one_apply, Matrix.diagonal_apply, ite_mul,
        one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    simp only [hPinv0, hPJ0, Matrix.one_apply, Matrix.diagonal_apply, mul_ite, mul_one, mul_zero,
      ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, linCoeff_matMul, hJ0, hP0, one_mul, hP_lin, hPinv_lin,
      Matrix.neg_apply, linCoeff_neg]
    ring
  have hmap0 : ∀ i j : Fin d,
      primWitnessPolyMap q d n hn (0, i, j) = (P * primWitnessQCore d n hn * Pinv) i j :=
    fun _ _ ↦ rfl
  have hmap1 : ∀ i j : Fin d,
      primWitnessPolyMap q d n hn (1, i, j) = (P * primWitnessJCore q d n hn * Pinv) i j :=
    fun _ _ ↦ rfl
  let diagVal : PrimWitnessVar d n → ℂ := fun u ↦
    match u with
    | Sum.inl (Sum.inl p) => μ₀ p.1.2 - μ₀ p.1.1
    | Sum.inl (Sum.inr _) => 1
    | Sum.inr _ => 1
  have hmat :
      (TauCeti.jacobiMatrixAt (primWitnessPolyMap q d n hn)
        (0 : PrimWitnessVar d n → ℂ)).submatrix rIdx cIdx =
        Matrix.diagonal (diagVal ∘ eVar) := by
    ext a b
    have hev_eq : (a = b) ↔ (eVar a = eVar b) := eVar.injective.eq_iff.symm
    simp only [Matrix.submatrix_apply, rIdx, cIdx, Function.Embedding.coeFn_mk,
      Function.comp_apply, Matrix.diagonal_apply, hev_eq, TauCeti.jacobiMatrixAt_apply]
    change linCoeff (eVar b) (primWitnessPolyMap q d n hn (rIdxFun (eVar a))) =
      if eVar a = eVar b then diagVal (eVar a) else 0
    generalize eVar a = u; generalize eVar b = w
    rcases u with (⟨⟨i, j⟩, hc⟩ | ⟨⟨i, j⟩, hc⟩) | t
    · dsimp only [rIdxFun, diagVal]; rw [hmap1, hY_lin]
      have hJ_diag : linCoeff w ((primWitnessJCore q d n hn) i j) = 0 := by
        dsimp only [primWitnessJCore, Matrix.diagonal_apply]; by_cases hij : i = j
        · subst hij; exact False.elim (hc (hdiag_core i))
        · simp [hij, linCoeff]
      rw [hJ_diag, zero_add]
      have hLU : linCoeff w (Nlow i j) + linCoeff w (Nup i j) =
          if (Sum.inl (Sum.inl ⟨(i, j), hc⟩) : PrimWitnessVar d n) = w then 1 else 0 := by
        dsimp only [Nlow, Nup, primWitnessLowMat, primWitnessUpMat, Matrix.of_apply]
        rcases lt_trichotomy i j with hij | rfl | hji
        · simp [not_lt_of_gt hij, hij, hc, linCoeff_zero, linCoeff_X]
        · exact False.elim (hc (hdiag_core i))
        · simp [not_lt_of_gt hji, hji, hc, linCoeff_zero, linCoeff_X]
      rw [hLU]; split_ifs <;> ring
    · dsimp only [rIdxFun, diagVal]
      by_cases hi : (d / n) * n ≤ (i : ℕ)
      · simp only [hi, ↓reduceIte]; rw [hmap0, hX_lin]
        dsimp only [primWitnessQCore, Matrix.of_apply]; simp [hc, hi, linCoeff_X]
      · simp only [hi, ↓reduceIte]; rw [hmap0, hX_lin]
        have hi_lt : (i : ℕ) < (d / n) * n := by omega
        have hij : i = j := by
          dsimp only [isPrimCorePair] at hc; rcases hc with ⟨_, _⟩ | ⟨_, h⟩ <;> omega
        subst hij
        have hn2 : 2 ≤ n := by
          rcases eq_or_ne n 1 with rfl | hn1
          · exact False.elim (hq1 (by simpa using hq.pow_eq_one))
          · omega
        have hnot_core : ¬ isPrimCorePair d n (primBlockShift d n hn i, i) := by
          dsimp only [isPrimCorePair]; rintro (⟨_, _⟩ | ⟨_, heq⟩)
          · omega
          · exact primBlockShift_ne_self hn2 hi_lt heq
        dsimp only [primWitnessQCore, Matrix.of_apply]; simp [hnot_core, hc, linCoeff_X]
    · dsimp only [rIdxFun, diagVal]; rw [hmap1, hY_lin]
      have ht_lt : t.1 * n < (d / n) * n := Nat.mul_lt_mul_of_pos_right t.2 hn
      let idxT : Fin d :=
        ⟨t.1 * n, lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right t.2 hn) (Nat.div_mul_le_self d n)⟩
      have hLU : linCoeff w (Nlow idxT idxT) + linCoeff w (Nup idxT idxT) = 0 := by
        dsimp only [Nlow, Nup, primWitnessLowMat, primWitnessUpMat, Matrix.of_apply]
        simp [linCoeff_zero]
      rw [hLU, zero_mul, add_zero]; dsimp only [primWitnessJCore, Matrix.diagonal_apply]
      simp only [↓reduceIte, ht_lt, ↓reduceDIte, linCoeff_smul, linCoeff_add, linCoeff_C,
        add_zero, linCoeff_X]
      have hfin_t : (⟨(t.1 * n) / n, (Nat.div_lt_iff_lt_mul hn).mpr ht_lt⟩ : Fin (d / n)) = t :=
        Fin.ext (Nat.mul_div_cancel t.1 hn)
      rw [Nat.mul_mod_left, pow_zero, one_mul, hfin_t]
  have hdet :
      ((TauCeti.jacobiMatrixAt (primWitnessPolyMap q d n hn)
        (0 : PrimWitnessVar d n → ℂ)).submatrix rIdx cIdx).det ≠ 0 := by
    rw [hmat, Matrix.det_diagonal, Finset.prod_ne_zero_iff]
    intro a _; dsimp only [Function.comp_apply, diagVal]
    rcases eVar a with (⟨⟨i, j⟩, hc⟩ | _) | _
    · exact hμ_ne i j hc
    · exact one_ne_zero
    · exact one_ne_zero
  exact le_topologicalKrullDim_image_poly_of_det_submatrix_ne_zero
    (primWitnessPolyMap q d n hn)
    (@isOpen_univ _ (affineZariskiTopology ℂ (PrimWitnessVar d n)))
    (Set.mem_univ (0 : PrimWitnessVar d n → ℂ)) rIdx cIdx hdet

/-- **Anticommuting zero-locus dimension (`q = -1`, $n = 2$)**:
for every $d \ge 1$, the Zariski Krull dimension of
`ncZeroCoordsAt d {qCommutatorPoly (-1)}` equals $d^2 + \lfloor d / 2 \rfloor$. -/
theorem ncZeroCoordsAt_qCommutatorPoly_neg_one_dim_eq (d : ℕ) [NeZero d] :
    @topologicalKrullDim {z // z ∈ ncZeroCoordsAt d {qCommutatorPoly (-1)}}
        (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology ℂ (Fin 2 × Fin d × Fin d))) =
      ((d ^ 2 + d / 2 : ℕ) : WithBot ℕ∞) :=
  ncZeroCoordsAt_qCommutatorPoly_dim_eq_of_isPrimitiveRoot
    (IsPrimitiveRoot.neg_one 0 (by decide)) (by decide) (by norm_num)

/-- **Full primitive root of unity dimension lemma (`\label{q ru}`, Section 1 lines 103–105)**:
for any $d \ge 1$ and any primitive $n$-th root of unity $q \ne 1$ ($n > 0$), the noncommutative
zero locus `ncZeroCoordsAt d {qCommutatorPoly q}` has Zariski Krull dimension
$d^2 + \lfloor d / n \rfloor$, whereas the commutative zero locus
`commZeroCoordsAt d {qCommutatorPoly q}` has Zariski Krull dimension $d^2$. -/
theorem qCommutatorPoly_dim_eq_of_isPrimitiveRoot {d n : ℕ} [NeZero d]
    {q : ℂ} (hq : IsPrimitiveRoot q n) (hn : 0 < n) (hq1 : q ≠ 1) :
    @topologicalKrullDim {z // z ∈ ncZeroCoordsAt d {qCommutatorPoly q}}
        (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology ℂ (Fin 2 × Fin d × Fin d))) =
      ((d ^ 2 + d / n : ℕ) : WithBot ℕ∞) ∧
    @topologicalKrullDim {z // z ∈ commZeroCoordsAt d {qCommutatorPoly q}}
        (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology ℂ (Fin 2 × Fin d × Fin d))) =
      ((d ^ 2 : ℕ) : WithBot ℕ∞) :=
  ⟨ncZeroCoordsAt_qCommutatorPoly_dim_eq_of_isPrimitiveRoot hq hn hq1,
    commZeroCoordsAt_qCommutatorPoly_dim_eq hq1⟩

/-- **Full non-root of unity dimension lemma (`\label{q nru}`, Section 1 lines 107–109)**:
for any $d \ge 1$ and any $q \in \mathbb{C} \setminus \{0\}$ that is not a root of unity, both
`ncZeroCoordsAt d {qCommutatorPoly q}` and `commZeroCoordsAt d {qCommutatorPoly q}` have Zariski
Krull dimension $d^2$. -/
theorem qCommutatorPoly_dim_eq_of_not_isRootOfUnity {d : ℕ} [NeZero d]
    {q : ℂ} (hq : q ≠ 0) (hnru : ∀ k : ℕ, 0 < k → q ^ k ≠ 1) :
    @topologicalKrullDim {z // z ∈ ncZeroCoordsAt d {qCommutatorPoly q}}
        (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology ℂ (Fin 2 × Fin d × Fin d))) =
      ((d ^ 2 : ℕ) : WithBot ℕ∞) ∧
    @topologicalKrullDim {z // z ∈ commZeroCoordsAt d {qCommutatorPoly q}}
        (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology ℂ (Fin 2 × Fin d × Fin d))) =
      ((d ^ 2 : ℕ) : WithBot ℕ∞) :=
  ⟨ncZeroCoordsAt_qCommutatorPoly_dim_eq_of_not_isRootOfUnity hq hnru,
    commZeroCoordsAt_qCommutatorPoly_dim_eq (fun h1 ↦ hnru 1 zero_lt_one (by rw [pow_one, h1]))⟩

end LowerBounds

/-! ### 2. General-`d` Non-Manifold Obstructions ($d \ge 2$, $q = -1$) and Non-Vacuity Checks -/

section GeneralObstruction

/-- **General-$d$ single-polynomial-map obstruction (Section 1, lines 101–105)**:
for every $d \ge 2$, the anticommuting coordinate locus `ncZeroCoordsAt d {qCommutatorPoly (-1)}`
has Zariski Krull dimension $d^2 + \lfloor d / 2 \rfloor > d^2$, and is therefore not contained
in the image of any polynomial map $M_d(\mathbb{C}) \to M_d(\mathbb{C})^2$. -/
theorem anticomm_ncZeroCoordsAt_not_subset_image_poly {d : ℕ} (hd : 2 ≤ d)
    (P : (Fin 2 × Fin d × Fin d) → MvPolynomial (Fin d × Fin d) ℂ) :
    ¬ @ncZeroCoordsAt d ⟨by omega⟩ {qCommutatorPoly (-1)} ⊆
      Set.range (fun z j ↦ MvPolynomial.aeval z (P j)) := by
  let _ : NeZero d := ⟨by omega⟩
  have hdim : ((d ^ 2 : ℕ) : WithBot ℕ∞) <
      @topologicalKrullDim {z // z ∈ ncZeroCoordsAt d {qCommutatorPoly (-1)}}
        (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology ℂ (Fin 2 × Fin d × Fin d))) := by
    rw [ncZeroCoordsAt_qCommutatorPoly_neg_one_dim_eq d]
    exact_mod_cast (by omega : d ^ 2 < d ^ 2 + d / 2)
  exact not_subset_image_poly_of_dim_gt hdim P

/-- **General-$d$ finite-union polynomial-image obstruction (Section 1, lines 101–105)**:
for every $d \ge 2$, the anticommuting coordinate locus
`ncZeroCoordsAt d {qCommutatorPoly (-1)}` is not contained in any finite union of images of
polynomial maps $M_d(\mathbb{C}) \to M_d(\mathbb{C})^2$. -/
theorem anticomm_ncZeroCoordsAt_not_subset_iUnion_image_poly {d : ℕ} (hd : 2 ≤ d)
    {α : Type*} [Finite α]
    (P : α → (Fin 2 × Fin d × Fin d) → MvPolynomial (Fin d × Fin d) ℂ) :
    ¬ @ncZeroCoordsAt d ⟨by omega⟩ {qCommutatorPoly (-1)} ⊆
      ⋃ a : α, Set.range (fun z j ↦ MvPolynomial.aeval z (P a j)) := by
  let _ : NeZero d := ⟨by omega⟩
  have hdim : ((d ^ 2 : ℕ) : WithBot ℕ∞) <
      @topologicalKrullDim {z // z ∈ ncZeroCoordsAt d {qCommutatorPoly (-1)}}
        (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology ℂ (Fin 2 × Fin d × Fin d))) := by
    rw [ncZeroCoordsAt_qCommutatorPoly_neg_one_dim_eq d]
    exact_mod_cast (by omega : d ^ 2 < d ^ 2 + d / 2)
  exact not_subset_iUnion_image_poly_of_dim_gt hdim P

/-- Concrete non-vacuity check for `qCommutatorPoly_dim_eq_of_isPrimitiveRoot` at `d = 3`,
`q = -1`, `n = 2`, showing the noncommutative anticommuting locus in `M_3(ℂ)²` has dimension `10`
while the commutative locus has dimension `9`. -/
theorem qCommutatorPoly_dim_eq_fin_three_neg_one :
    @topologicalKrullDim {z // z ∈ ncZeroCoordsAt 3 {qCommutatorPoly (-1 : ℂ)}}
        (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology ℂ (Fin 2 × Fin 3 × Fin 3))) =
      (10 : WithBot ℕ∞) ∧
    @topologicalKrullDim {z // z ∈ commZeroCoordsAt 3 {qCommutatorPoly (-1 : ℂ)}}
        (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology ℂ (Fin 2 × Fin 3 × Fin 3))) =
      (9 : WithBot ℕ∞) := by
  simpa using qCommutatorPoly_dim_eq_of_isPrimitiveRoot (d := 3) (n := 2)
    (IsPrimitiveRoot.neg_one 0 (by decide)) (by decide) (by norm_num)

/-- Concrete non-vacuity check for `qCommutatorPoly_dim_eq_of_not_isRootOfUnity` at `d = 2`,
`q = 2`, showing both the noncommutative and commutative `2`-commutator zero loci in `M_2(ℂ)²`
have Zariski Krull dimension `4`. -/
theorem qCommutatorPoly_dim_eq_fin_two_two :
    @topologicalKrullDim {z // z ∈ ncZeroCoordsAt 2 {qCommutatorPoly (2 : ℂ)}}
        (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology ℂ (Fin 2 × Fin 2 × Fin 2))) =
      (4 : WithBot ℕ∞) ∧
    @topologicalKrullDim {z // z ∈ commZeroCoordsAt 2 {qCommutatorPoly (2 : ℂ)}}
        (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology ℂ (Fin 2 × Fin 2 × Fin 2))) =
      (4 : WithBot ℕ∞) := by
  have hnru : ∀ k : ℕ, 0 < k → (2 : ℂ) ^ k ≠ 1 := by
    intro k hk heq
    have hnorm := congrArg (fun z : ℂ ↦ ‖z‖) heq
    rw [norm_pow, norm_one] at hnorm
    have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
    rw [h2] at hnorm
    have h2eq := (pow_eq_one_iff_of_nonneg (by norm_num) hk.ne').mp hnorm
    norm_num at h2eq
  simpa using qCommutatorPoly_dim_eq_of_not_isRootOfUnity (d := 2) (q := (2 : ℂ))
    (by norm_num) hnru

end GeneralObstruction

end Papers.arxiv_2610_33425
