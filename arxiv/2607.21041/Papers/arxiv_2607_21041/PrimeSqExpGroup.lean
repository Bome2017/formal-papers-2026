module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Vaughan-Lee, "The exponents of
   $p$-groups of maximal class and their Schur multipliers", arXiv:2607.21041,
   https://arxiv.org/abs/2607.21041. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_21041.Prelims
public import Papers.arxiv_2607_21041.PrimeExpGroup

/-!
# Maximal-Class Exponent-$p^2$ Witness Groups (`arXiv:2607.21041`, Section 3)

This module constructs the concrete maximal-class $p$-group `MaximalClassExpPrimeSq p n` of order
$p^n$ and exponent $p^2$ for $p > 2$ prime and $3 \le n \le p$ from Section 3 of Michael
Vaughan-Lee, *"The exponents of $p$-groups of maximal class and their Schur multipliers"*
(`arXiv:2607.21041`, `maxclassexp.tex`, lines 158–162), realizing the presentation
$\langle a, b \mid a^p = [b,_{n-2} a],\, (ab)^p = 1,\, [b^{a^i}, b] = 1,\,[b,_{n-1} a] = 1
\rangle$.

## Main declarations

* `Papers.arxiv_2607_21041.MaximalClassExpPrimeSq`,
  `Papers.arxiv_2607_21041.instGroupMaximalClassExpPrimeSq`: maximal-class $p$-group
  $(\mathbb{Z}/p^2\mathbb{Z} \times (\mathbb{Z}/p\mathbb{Z})^{n-3}) \rtimes
  (\mathbb{Z}/p\mathbb{Z})$ of order $p^n$.
* `Papers.arxiv_2607_21041.natCard_maximalClassExpPrimeSq`,
  `Papers.arxiv_2607_21041.isMaximalClassPGroup_maximalClassExpPrimeSq`,
  `Papers.arxiv_2607_21041.exponent_maximalClassExpPrimeSq`: exact cardinality $p^n$,
  maximal-class property, and exact exponent $p^2$ for $3 \le n \le p$.
* `Papers.arxiv_2607_21041.maximalClassExpPrimeSq_generators_relations`: verification of the
  generating set `{a, b}` and all defining relations from `maxclassexp.tex:160`.

## Source correspondence

* `maxclassexp.tex`, Section 3 (lines 158–162).

## Formalization Notes

* None in this module.
-/

public section

namespace Papers.arxiv_2607_21041

open Subgroup
open scoped commutatorElement

private abbrev ExpPrimeSqBase (p n : ℕ) : Type := ZMod (p ^ 2) × (Fin (n - 3) → ZMod p)

private def iotaNegPrime (p : ℕ) : ZMod p →+ ZMod (p ^ 2) :=
  let fℤ : ℤ →+ ZMod (p ^ 2) :=
    { toFun := fun k ↦ k • (-(p : ZMod (p ^ 2))), map_zero' := zero_zsmul _,
      map_add' := fun a b ↦ add_zsmul _ a b }
  have hker : fℤ (p : ℤ) = 0 := by
    change (p : ℤ) • (-(p : ZMod (p ^ 2))) = 0
    rw [zsmul_neg, natCast_zsmul, nsmul_eq_mul, ← sq, ← Nat.cast_pow, CharP.cast_eq_zero, neg_zero]
  ZMod.lift p ⟨fℤ, hker⟩

private lemma iotaNegPrime_one (p : ℕ) : iotaNegPrime p 1 = -(p : ZMod (p ^ 2)) := by
  dsimp only [iotaNegPrime]; rw [← Int.cast_one, ZMod.lift_coe]; exact one_zsmul _

private def projPrime (p : ℕ) : ZMod (p ^ 2) →+ ZMod p :=
  (ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p)).toAddMonoidHom

private lemma projPrime_natCast (p k : ℕ) : projPrime p (k : ZMod (p ^ 2)) = (k : ZMod p) := by
  simp [projPrime]

private def expSqDeltaFun (p n : ℕ) (x : ExpPrimeSqBase p n) : ExpPrimeSqBase p n :=
  if _ : p = 0 ∨ n < 3 then 0
  else if _ : n = 3 then (iotaNegPrime p (projPrime p x.1), 0)
  else (iotaNegPrime p (x.2 ⟨n - 4, by omega⟩),
    fun i ↦ if (i : ℕ) = 0 then projPrime p x.1 else x.2 ⟨(i : ℕ) - 1, by omega⟩)

private def expSqDelta (p n : ℕ) : Module.End ℤ (ExpPrimeSqBase p n) where
  toFun := expSqDeltaFun p n
  map_add' x y := by
    dsimp only [expSqDeltaFun]; split_ifs with h h3
    · exact (add_zero 0).symm
    · exact Prod.ext (by simp [map_add]) (add_zero 0).symm
    · refine Prod.ext (by simp [map_add]) (funext fun i ↦ ?_)
      dsimp only [Prod.snd_add, Pi.add_apply]; split_ifs <;> simp [map_add]
  map_smul' c x := by
    dsimp only [expSqDeltaFun, RingHom.id_apply]; split_ifs with h h3
    · exact (smul_zero c).symm
    · exact Prod.ext (by dsimp only [Prod.smul_fst]; rw [map_zsmul, map_zsmul])
        (by dsimp only [Prod.smul_snd]; exact (smul_zero c).symm)
    · refine Prod.ext (by dsimp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply]; rw [map_zsmul])
        (funext fun i ↦ ?_)
      dsimp only [Prod.smul_snd, Pi.smul_apply]; split_ifs
      · dsimp only [Prod.smul_fst]; rw [map_zsmul]
      · rfl

private def expSqCenterVec (p n : ℕ) : ExpPrimeSqBase p n := (-(p : ZMod (p ^ 2)), 0)

private def expSqGenBVec (p n : ℕ) : ExpPrimeSqBase p n := (1, 0)

private lemma nsmul_prime_expSqDelta (p n : ℕ) (x : ExpPrimeSqBase p n) :
    p • expSqDelta p n x = 0 := by
  have hiota : ∀ v : ZMod p, p • iotaNegPrime p v = 0 := fun v ↦ by
    rw [← map_nsmul, show p • v = 0 by simp, map_zero]
  change p • expSqDeltaFun p n x = 0; rw [expSqDeltaFun]; split_ifs with h h3
  · simp
  · exact Prod.ext (hiota _) (funext fun _ ↦ by simp)
  · exact Prod.ext (hiota _) (funext fun _ ↦ by simp)

private lemma expSq_pow_succ_apply {M : Type*} [AddCommGroup M] (δ : Module.End ℤ M) (d : ℕ)
    (x : M) : (δ ^ (d + 1)) x = δ ((δ ^ d) x) := by
  rw [pow_succ' δ, mul_apply_eq_comp]

private lemma expSq_pow_succ'_apply {M : Type*} [AddCommGroup M] (δ : Module.End ℤ M) (d : ℕ)
    (x : M) : (δ ^ (d + 1)) x = (δ ^ d) (δ x) := by
  rw [pow_succ δ, mul_apply_eq_comp]

private lemma expSqDelta_centerVec (p n : ℕ) : expSqDelta p n (expSqCenterVec p n) = 0 := by
  have hproj : projPrime p (-(p : ZMod (p ^ 2))) = 0 := by
    rw [map_neg, projPrime_natCast, CharP.cast_eq_zero, neg_zero]
  change expSqDeltaFun p n (expSqCenterVec p n) = 0; rw [expSqDeltaFun]; split_ifs with h h3
  · rfl
  · exact Prod.ext (by simp [expSqCenterVec, hproj]) (funext fun _ ↦ rfl)
  · refine Prod.ext (by simp [expSqCenterVec]) (funext fun i ↦ ?_)
    simp only [expSqCenterVec, Prod.snd_zero, Pi.zero_apply]; split_ifs <;> simp [hproj]

private lemma expSqDelta_zero_stdVec {p n k : ℕ} (hp0 : p ≠ 0) (hn4 : 4 ≤ n) (hk : k < n - 4) :
    expSqDelta p n (0, stdVec p (n - 3) k) = (0, stdVec p (n - 3) (k + 1)) := by
  have hnot : ¬ (p = 0 ∨ n < 3) := by omega
  have hne3 : n ≠ 3 := by omega
  change expSqDeltaFun p n (0, stdVec p (n - 3) k) = _; rw [expSqDeltaFun]
  simp only [hnot, hne3, ↓reduceDIte]; refine Prod.ext ?_ (funext fun i ↦ ?_)
  · rw [stdVec_apply]; simp [show n - 4 ≠ k by omega]
  · simp only [stdVec_apply]; by_cases hi0 : (i : ℕ) = 0
    · simp [hi0]
    · simp only [hi0, ↓reduceIte]; by_cases hik : (i : ℕ) - 1 = k
      · simp only [hik, ↓reduceIte]; simp [show (i : ℕ) = k + 1 by omega]
      · simp [hik, show (i : ℕ) ≠ k + 1 by omega]

private lemma expSqDelta_zero_stdVec_last {p n : ℕ} (hp0 : p ≠ 0) (hn4 : 4 ≤ n) :
    expSqDelta p n (0, stdVec p (n - 3) (n - 4)) = expSqCenterVec p n := by
  have hnot : ¬ (p = 0 ∨ n < 3) := by omega
  have hne3 : n ≠ 3 := by omega
  change expSqDeltaFun p n (0, stdVec p (n - 3) (n - 4)) = _; rw [expSqDeltaFun]
  simp only [hnot, hne3, ↓reduceDIte]; refine Prod.ext ?_ (funext fun i ↦ ?_)
  · rw [stdVec_apply]; simp [iotaNegPrime_one]; rfl
  · dsimp only [expSqCenterVec, Pi.zero_apply]; simp only [stdVec_apply]
    split_ifs with hi0 hik
    · exact map_zero _
    · exfalso; have := i.2; omega
    · rfl

private lemma expSqDelta_pow_zero_stdVec {p n : ℕ} (hp0 : p ≠ 0) (hn4 : 4 ≤ n) :
    ∀ {d k : ℕ}, k < n - 3 → k + d < n - 3 →
      (expSqDelta p n ^ d) (0, stdVec p (n - 3) k) = (0, stdVec p (n - 3) (k + d))
  | 0, k, _, _ => by simp
  | d + 1, k, hk, hkd => by
    rw [expSq_pow_succ_apply (expSqDelta p n), expSqDelta_pow_zero_stdVec hp0 hn4 hk (by omega),
      expSqDelta_zero_stdVec hp0 hn4 (by omega), Nat.add_assoc]

private lemma expSqDelta_genBVec_of_four_le {p n : ℕ} (hp0 : p ≠ 0) (hn4 : 4 ≤ n) :
    expSqDelta p n (expSqGenBVec p n) = (0, stdVec p (n - 3) 0) := by
  have hnot : ¬ (p = 0 ∨ n < 3) := by omega
  have hne3 : n ≠ 3 := by omega
  change expSqDeltaFun p n (expSqGenBVec p n) = _; rw [expSqDeltaFun]
  simp only [hnot, hne3, ↓reduceDIte]; refine Prod.ext (by simp [expSqGenBVec]) (funext fun i ↦ ?_)
  dsimp only [expSqGenBVec]; rw [stdVec_apply]; split_ifs with hi0
  · rw [show (1 : ZMod (p ^ 2)) = ((1 : ℕ) : ZMod (p ^ 2)) by simp, projPrime_natCast, Nat.cast_one]
  · rfl

private lemma expSqDelta_pow_genBVec_sub_two {p n : ℕ} (hp0 : p ≠ 0) (hn3 : 3 ≤ n) :
    (expSqDelta p n ^ (n - 2)) (expSqGenBVec p n) = expSqCenterVec p n := by
  rcases eq_or_lt_of_le hn3 with rfl | hn4
  · rw [show 3 - 2 = 1 from rfl, pow_one (expSqDelta p 3)]
    have hnot : ¬ (p = 0 ∨ 3 < 3) := by omega
    change expSqDeltaFun p 3 (expSqGenBVec p 3) = _; rw [expSqDeltaFun]
    simp only [hnot, ↓reduceDIte]; refine Prod.ext ?_ rfl
    rw [expSqGenBVec, show (1 : ZMod (p ^ 2)) = ((1 : ℕ) : ZMod (p ^ 2)) by simp,
      projPrime_natCast, Nat.cast_one, iotaNegPrime_one]; rfl
  · rw [show n - 2 = (n - 4) + 1 + 1 by omega, expSq_pow_succ_apply (expSqDelta p n),
      expSq_pow_succ'_apply (expSqDelta p n), expSqDelta_genBVec_of_four_le hp0 hn4,
      expSqDelta_pow_zero_stdVec hp0 hn4 (by omega) (by omega), zero_add,
      expSqDelta_zero_stdVec_last hp0 hn4]

private lemma expSqBase_decompose {p n : ℕ} [NeZero p] (x : ExpPrimeSqBase p n) :
    x = x.1.val • expSqGenBVec p n +
      ∑ j : Fin (n - 3), (x.2 j).val • ((0 : ZMod (p ^ 2)), stdVec p (n - 3) j.1) := by
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 NeZero.out⟩
  refine Prod.ext ?_ (funext fun i ↦ ?_)
  · have hsum0 : (∑ j : Fin (n - 3),
        (x.2 j).val • ((0 : ZMod (p ^ 2)), stdVec p (n - 3) j.1)).1 = 0 := by
      rw [Prod.fst_sum]; simp
    rw [Prod.fst_add, hsum0, add_zero, Prod.smul_fst, expSqGenBVec, nsmul_eq_mul, mul_one,
      ZMod.natCast_zmod_val]
  · rw [Prod.snd_add, Prod.smul_snd, expSqGenBVec, smul_zero, zero_add, Prod.snd_sum,
      Finset.sum_apply, Finset.sum_eq_single i]
    · rw [Prod.smul_snd, Pi.smul_apply]; dsimp only
      rw [stdVec_apply]; simp
    · intro j _ hji; simp [Fin.val_ne_of_ne hji.symm]
    · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma expSqDelta_pow_eq_zero (p n : ℕ) : expSqDelta p n ^ max (n - 1) 1 = 0 := by
  by_cases hcond : p = 0 ∨ n < 3
  · have h0 : expSqDelta p n = 0 := LinearMap.ext fun x ↦ by
      change expSqDeltaFun p n x = 0; rw [expSqDeltaFun]; simp [hcond]
    rw [h0, zero_pow (by positivity)]
  · push Not at hcond; obtain ⟨hp0, hn3⟩ := hcond; have : NeZero p := ⟨hp0⟩
    rw [show max (n - 1) 1 = n - 1 by omega]; refine LinearMap.ext fun x ↦ ?_
    rw [expSqBase_decompose x, map_add, map_nsmul, map_sum, LinearMap.zero_apply]
    have hfirst : (expSqDelta p n ^ (n - 1)) (expSqGenBVec p n) = 0 := by
      rw [show n - 1 = (n - 2) + 1 by omega, expSq_pow_succ_apply (expSqDelta p n),
        expSqDelta_pow_genBVec_sub_two hp0 hn3, expSqDelta_centerVec]
    have hsum : (∑ j : Fin (n - 3),
        (expSqDelta p n ^ (n - 1)) ((x.2 j).val • ((0 : ZMod (p ^ 2)), stdVec p (n - 3) j.1))) =
          0 := Finset.sum_eq_zero fun j _ ↦ by
      have hj_lt : j.1 < n - 3 := j.2; have hn4 : 4 ≤ n := by omega
      have hstep : (expSqDelta p n ^ (n - 1)) (0, stdVec p (n - 3) j.1) = 0 := by
        calc (expSqDelta p n ^ (n - 1)) (0, stdVec p (n - 3) j.1)
            = (expSqDelta p n ^ (j.1 + 1)) (expSqDelta p n (expSqDelta p n
                ((expSqDelta p n ^ (n - 4 - j.1)) (0, stdVec p (n - 3) j.1)))) := by
              rw [← expSq_pow_succ_apply (expSqDelta p n), ← expSq_pow_succ_apply (expSqDelta p n),
                ← mul_apply_eq_comp, ← pow_add (expSqDelta p n),
                show j.1 + 1 + (n - 4 - j.1 + 1 + 1) = n - 1 by omega]
          _ = 0 := by
              rw [expSqDelta_pow_zero_stdVec hp0 hn4 hj_lt (by omega),
                show j.1 + (n - 4 - j.1) = n - 4 by omega, expSqDelta_zero_stdVec_last hp0 hn4,
                expSqDelta_centerVec, map_zero]
      rw [map_nsmul, hstep, smul_zero]
    rw [hfirst, smul_zero, hsum, add_zero]

private def expSqHom (p n : ℕ) :
    Multiplicative (ZMod p) →* MulAut (Multiplicative (ExpPrimeSqBase p n)) :=
  unipotentHom p (max (n - 1) 1) (expSqDelta p n) (expSqDelta_pow_eq_zero p n)
    (nsmul_prime_expSqDelta p n)

private abbrev ExpSqSDP (p n : ℕ) : Type :=
  Multiplicative (ExpPrimeSqBase p n) ⋊[expSqHom p n] Multiplicative (ZMod p)

/-- Concrete maximal-class $p$-group of order $p^n$ and (for $3 \le n \le p$) exponent $p^2$
realizing the presentation of `maxclassexp.tex:160`. -/
@[ext] structure MaximalClassExpPrimeSq (p n : ℕ) : Type where
  /-- Normal abelian subgroup coordinate in
  $\mathbb{Z}/p^2\mathbb{Z} \times (\mathbb{Z}/p\mathbb{Z})^{n-3}$. -/
  base : ZMod (p ^ 2) × (Fin (n - 3) → ZMod p)
  /-- Cyclic complement coordinate in $\mathbb{Z}/p\mathbb{Z}$. -/
  top : ZMod p

private def toExpSqSDP (p n : ℕ) (x : MaximalClassExpPrimeSq p n) : ExpSqSDP p n :=
  ⟨Multiplicative.ofAdd x.base, Multiplicative.ofAdd x.top⟩

private def ofExpSqSDP (p n : ℕ) (q : ExpSqSDP p n) : MaximalClassExpPrimeSq p n :=
  ⟨Multiplicative.toAdd q.left, Multiplicative.toAdd q.right⟩

private lemma ofExpSqSDP_toExpSqSDP (p n : ℕ) (x : MaximalClassExpPrimeSq p n) :
    ofExpSqSDP p n (toExpSqSDP p n x) = x := by cases x; rfl

private lemma toExpSqSDP_ofExpSqSDP (p n : ℕ) (q : ExpSqSDP p n) :
    toExpSqSDP p n (ofExpSqSDP p n q) = q := by cases q; rfl

/-- Group multiplication on `MaximalClassExpPrimeSq p n`. -/
def maximalClassExpPrimeSqMul (p n : ℕ) (x y : MaximalClassExpPrimeSq p n) :
    MaximalClassExpPrimeSq p n :=
  ⟨x.base + Multiplicative.toAdd
      (expSqHom p n (Multiplicative.ofAdd x.top) (Multiplicative.ofAdd y.base)), x.top + y.top⟩

/-- Group inversion on `MaximalClassExpPrimeSq p n`. -/
def maximalClassExpPrimeSqInv (p n : ℕ) (x : MaximalClassExpPrimeSq p n) :
    MaximalClassExpPrimeSq p n :=
  ⟨-Multiplicative.toAdd
      (expSqHom p n (Multiplicative.ofAdd (-x.top)) (Multiplicative.ofAdd x.base)), -x.top⟩

private lemma maximalClassExpPrimeSqMul_eq (p n : ℕ) (x y : MaximalClassExpPrimeSq p n) :
    maximalClassExpPrimeSqMul p n x y = ofExpSqSDP p n (toExpSqSDP p n x * toExpSqSDP p n y) := by
  rw [maximalClassExpPrimeSqMul]; rfl

private lemma maximalClassExpPrimeSqInv_eq (p n : ℕ) (x : MaximalClassExpPrimeSq p n) :
    maximalClassExpPrimeSqInv p n x = ofExpSqSDP p n (toExpSqSDP p n x)⁻¹ := by
  rw [maximalClassExpPrimeSqInv]; refine MaximalClassExpPrimeSq.ext ?_ rfl
  change -Multiplicative.toAdd (expSqHom p n (Multiplicative.ofAdd x.top)⁻¹
      (Multiplicative.ofAdd x.base)) = Multiplicative.toAdd (expSqHom p n
        (Multiplicative.ofAdd x.top)⁻¹ (Multiplicative.ofAdd x.base)⁻¹)
  rw [MulEquiv.map_inv, toAdd_inv]

/-- Group structure on `MaximalClassExpPrimeSq p n`. -/
instance instGroupMaximalClassExpPrimeSq (p n : ℕ) : Group (MaximalClassExpPrimeSq p n) where
  mul := maximalClassExpPrimeSqMul p n
  one := ⟨0, 0⟩
  inv := maximalClassExpPrimeSqInv p n
  mul_assoc x y z := by
    change maximalClassExpPrimeSqMul p n (maximalClassExpPrimeSqMul p n x y) z =
      maximalClassExpPrimeSqMul p n x (maximalClassExpPrimeSqMul p n y z)
    rw [maximalClassExpPrimeSqMul_eq, maximalClassExpPrimeSqMul_eq, maximalClassExpPrimeSqMul_eq,
      maximalClassExpPrimeSqMul_eq, toExpSqSDP_ofExpSqSDP, toExpSqSDP_ofExpSqSDP, mul_assoc]
  one_mul x := by
    change maximalClassExpPrimeSqMul p n ⟨0, 0⟩ x = x; rw [maximalClassExpPrimeSqMul_eq]
    change ofExpSqSDP p n (1 * toExpSqSDP p n x) = x; rw [one_mul, ofExpSqSDP_toExpSqSDP]
  mul_one x := by
    change maximalClassExpPrimeSqMul p n x ⟨0, 0⟩ = x; rw [maximalClassExpPrimeSqMul_eq]
    change ofExpSqSDP p n (toExpSqSDP p n x * 1) = x; rw [mul_one, ofExpSqSDP_toExpSqSDP]
  inv_mul_cancel x := by
    change maximalClassExpPrimeSqMul p n (maximalClassExpPrimeSqInv p n x) x = ⟨0, 0⟩
    rw [maximalClassExpPrimeSqMul_eq, maximalClassExpPrimeSqInv_eq, toExpSqSDP_ofExpSqSDP,
      inv_mul_cancel]; rfl

private lemma toExpSqSDP_mul (p n : ℕ) (x y : MaximalClassExpPrimeSq p n) :
    toExpSqSDP p n (x * y) = toExpSqSDP p n x * toExpSqSDP p n y := by
  change toExpSqSDP p n (maximalClassExpPrimeSqMul p n x y) = _
  rw [maximalClassExpPrimeSqMul_eq, toExpSqSDP_ofExpSqSDP]

private def expSqMulEquiv (p n : ℕ) : MaximalClassExpPrimeSq p n ≃* ExpSqSDP p n :=
  { toFun := toExpSqSDP p n, invFun := ofExpSqSDP p n, left_inv := ofExpSqSDP_toExpSqSDP p n,
    right_inv := toExpSqSDP_ofExpSqSDP p n, map_mul' := toExpSqSDP_mul p n }

/-- Second generator $b$ of `MaximalClassExpPrimeSq p n` (`maxclassexp.tex:160`). -/
def maximalClassExpPrimeSqGenB (p n : ℕ) : MaximalClassExpPrimeSq p n :=
  ofExpSqSDP p n (SemidirectProduct.inl (Multiplicative.ofAdd (expSqGenBVec p n)))

/-- First generator $a$ of `MaximalClassExpPrimeSq p n` (`maxclassexp.tex:160`). -/
def maximalClassExpPrimeSqGenA (p n : ℕ) : MaximalClassExpPrimeSq p n :=
  ofExpSqSDP p n (SemidirectProduct.inr (Multiplicative.ofAdd (1 : ZMod p)) *
    (SemidirectProduct.inl (Multiplicative.ofAdd (expSqGenBVec p n)))⁻¹)

/-- `MaximalClassExpPrimeSq p n` has cardinality $p^n$ whenever $p \ne 0$ and $3 \le n$. -/
theorem natCard_maximalClassExpPrimeSq (p n : ℕ) [NeZero p] (hn : 3 ≤ n) :
    Nat.card (MaximalClassExpPrimeSq p n) = p ^ n := by
  have hz : Nat.card (ZMod p) = p := (Nat.card_eq_fintype_card).trans (ZMod.card p)
  rw [Nat.card_congr ⟨fun x : MaximalClassExpPrimeSq p n ↦ (x.base, x.top), fun q ↦ ⟨q.1, q.2⟩,
      fun ⟨_, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩, Nat.card_prod, Nat.card_prod, Nat.card_zmod,
    Nat.card_fun, hz, Nat.card_fin, ← pow_add, ← pow_succ,
    show 2 + (n - 3) + 1 = n by omega]

private lemma expSq_genA_sdp {p n : ℕ} (hp : p.Prime) (hp2 : 2 < p) (hn3 : 3 ≤ n) (hnp : n ≤ p) :
    expSqMulEquiv p n (maximalClassExpPrimeSqGenA p n) =
      SemidirectProduct.inl (Multiplicative.ofAdd (-(1 - expSqDelta p n) (expSqGenBVec p n))) *
        SemidirectProduct.inr (Multiplicative.ofAdd (1 : ZMod p)) := by
  change toExpSqSDP p n (maximalClassExpPrimeSqGenA p n) = _
  rw [maximalClassExpPrimeSqGenA, toExpSqSDP_ofExpSqSDP, show (SemidirectProduct.inl
      (φ := expSqHom p n) (Multiplicative.ofAdd (expSqGenBVec p n)))⁻¹ =
      SemidirectProduct.inl (Multiplicative.ofAdd (-expSqGenBVec p n)) by
    rw [← SemidirectProduct.inl.map_inv]; rfl, sdp_inr_mul_inl]
  have h1 := unipotentHom_apply (expSqDelta p n) (expSqDelta_pow_eq_zero p n)
    (nsmul_prime_expSqDelta p n) hp hp2 (by omega : max (n - 1) 1 ≤ p) 1 (-expSqGenBVec p n)
  rw [Nat.cast_one, pow_one, LinearMap.map_neg] at h1
  exact congrArg (· * _) (congrArg SemidirectProduct.inl h1)

private lemma expSq_genB_sdp (p n : ℕ) : expSqMulEquiv p n (maximalClassExpPrimeSqGenB p n) =
    SemidirectProduct.inl (Multiplicative.ofAdd (expSqGenBVec p n)) := by
  change toExpSqSDP p n (maximalClassExpPrimeSqGenB p n) = _
  rw [maximalClassExpPrimeSqGenB, toExpSqSDP_ofExpSqSDP]

private lemma blackburnSeq_maximalClassExpPrimeSq {p n : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (hn3 : 3 ≤ n) (hnp : n ≤ p) (d : ℕ) : expSqMulEquiv p n
      (Group.blackburnSeq (maximalClassExpPrimeSqGenA p n) (maximalClassExpPrimeSqGenB p n) d) =
    SemidirectProduct.inl (Multiplicative.ofAdd ((expSqDelta p n ^ d) (expSqGenBVec p n))) := by
  rw [MonoidHom.map_blackburnSeq, expSq_genA_sdp hp hp2 hn3 hnp, expSq_genB_sdp]
  exact sdp_blackburnSeq (expSqDelta p n) (expSqDelta_pow_eq_zero p n)
    (nsmul_prime_expSqDelta p n) hp hp2 (by omega) _ _ d

private lemma genA_pow_prime_sdp {p n : ℕ} (hp : p.Prime) (hp2 : 2 < p) (hn3 : 3 ≤ n)
    (hnp : n ≤ p) : expSqMulEquiv p n (maximalClassExpPrimeSqGenA p n ^ p) =
      SemidirectProduct.inl (Multiplicative.ofAdd (expSqCenterVec p n)) := by
  rw [map_pow, expSq_genA_sdp hp hp2 hn3 hnp]
  refine (sdp_inl_mul_inr_pow_prime (expSqDelta p n) (expSqDelta_pow_eq_zero p n)
    (nsmul_prime_expSqDelta p n) hp hp2 (by omega : max (n - 1) 1 ≤ p)
    (-(1 - expSqDelta p n) (expSqGenBVec p n))).trans ?_
  congr 2; rw [show expSqDelta p n ^ (p - 1) = 0 by
      rw [show p - 1 = (p - 1 - max (n - 1) 1) + max (n - 1) 1 by omega,
        pow_add (expSqDelta p n), expSqDelta_pow_eq_zero, mul_zero],
    LinearMap.zero_apply, add_zero, smul_neg, LinearMap.sub_apply, one_apply_eq_self, smul_sub,
    nsmul_prime_expSqDelta, sub_zero]
  exact Prod.ext (by simp [expSqGenBVec, expSqCenterVec])
    (funext fun _ ↦ by simp [expSqGenBVec, expSqCenterVec])

private lemma centerVec_ne_zero {p n : ℕ} (hp2 : 2 < p) : expSqCenterVec p n ≠ 0 := fun h0 ↦ by
  have hp_zero : ((p : ℕ) : ZMod (p ^ 2)) = 0 := neg_eq_zero.mp (congrArg Prod.fst h0)
  have := Nat.le_of_dvd (by positivity) ((ZMod.natCast_eq_zero_iff p (p ^ 2)).mp hp_zero)
  nlinarith

private lemma closure_gens_maximalClassExpPrimeSq {p n : ℕ} [Fact p.Prime] (hp2 : 2 < p)
    (hn3 : 3 ≤ n) (hnp : n ≤ p) :
    Subgroup.closure ({maximalClassExpPrimeSqGenA p n, maximalClassExpPrimeSqGenB p n} :
      Set (MaximalClassExpPrimeSq p n)) = ⊤ := by
  have hp : p.Prime := Fact.out; have : NeZero p := ⟨hp.ne_zero⟩; let e := expSqMulEquiv p n
  let a := maximalClassExpPrimeSqGenA p n; let b := maximalClassExpPrimeSqGenB p n
  let H := Subgroup.closure ({a, b} : Set (MaximalClassExpPrimeSq p n))
  have ha : a ∈ H := Subgroup.subset_closure (by simp)
  have hb : b ∈ H := Subgroup.subset_closure (by simp)
  let inlG : Multiplicative (ExpPrimeSqBase p n) →* MaximalClassExpPrimeSq p n :=
    e.symm.toMonoidHom.comp SemidirectProduct.inl
  have hinl_b : inlG (Multiplicative.ofAdd (expSqGenBVec p n)) = b := e.injective <| by
    change e (e.symm _) = e (maximalClassExpPrimeSqGenB p n)
    rw [MulEquiv.apply_symm_apply, expSq_genB_sdp]
  have hinl_std : ∀ j : Fin (n - 3),
      inlG (Multiplicative.ofAdd ((0 : ZMod (p ^ 2)), stdVec p (n - 3) j.1)) ∈ H := fun j ↦ by
    have hj_lt : j.1 < n - 3 := j.2; have hn4 : 4 ≤ n := by omega
    have hstep : (expSqDelta p n ^ (j.1 + 1)) (expSqGenBVec p n) = (0, stdVec p (n - 3) j.1) := by
      rw [expSq_pow_succ'_apply (expSqDelta p n), expSqDelta_genBVec_of_four_le hp.ne_zero hn4,
        expSqDelta_pow_zero_stdVec hp.ne_zero hn4 (by omega) (by omega), zero_add]
    have heq : inlG (Multiplicative.ofAdd ((0 : ZMod (p ^ 2)), stdVec p (n - 3) j.1)) =
        Group.blackburnSeq a b (j.1 + 1) := e.injective <| by
      change e (e.symm _) = e (Group.blackburnSeq (maximalClassExpPrimeSqGenA p n)
        (maximalClassExpPrimeSqGenB p n) (j.1 + 1))
      rw [MulEquiv.apply_symm_apply, blackburnSeq_maximalClassExpPrimeSq hp hp2 hn3 hnp, hstep]
    rw [heq]; exact blackburnSeq_mem_closure_pair a b (j.1 + 1)
  have hinl_all : ∀ v : ExpPrimeSqBase p n, inlG (Multiplicative.ofAdd v) ∈ H := fun v ↦ by
    rw [expSqBase_decompose v, ofAdd_add, inlG.map_mul, ofAdd_nsmul, inlG.map_pow, hinl_b]
    refine mul_mem (pow_mem hb v.1.val) (Finset.sum_induction _
      (fun w ↦ inlG (Multiplicative.ofAdd w) ∈ H)
      (fun x y hx hy ↦ by rw [ofAdd_add, inlG.map_mul]; exact mul_mem hx hy)
      (by rw [ofAdd_zero, inlG.map_one]; exact one_mem H) fun j _ ↦ ?_)
    rw [ofAdd_nsmul, inlG.map_pow]; exact pow_mem (hinl_std j) (v.2 j).val
  have hab_inr : e (a * b) = SemidirectProduct.inr (Multiplicative.ofAdd (1 : ZMod p)) := by
    rw [map_mul, show e a = SemidirectProduct.inr (Multiplicative.ofAdd (1 : ZMod p)) *
        (SemidirectProduct.inl (Multiplicative.ofAdd (expSqGenBVec p n)))⁻¹ by
      change toExpSqSDP p n (maximalClassExpPrimeSqGenA p n) = _
      rw [maximalClassExpPrimeSqGenA, toExpSqSDP_ofExpSqSDP],
      show e b = SemidirectProduct.inl (Multiplicative.ofAdd (expSqGenBVec p n)) from
        expSq_genB_sdp p n, inv_mul_cancel_right]
  refine eq_top_iff.mpr fun g _ ↦ ?_
  have hg_eq : g = inlG (e g).left * (a * b) ^ (Multiplicative.toAdd (e g).right).val :=
    e.injective <| by
      rw [map_mul, map_pow, hab_inr, ← SemidirectProduct.inr.map_pow, ← ofAdd_nsmul, nsmul_eq_mul,
        mul_one, ZMod.natCast_zmod_val, ofAdd_toAdd]
      change e g = e (e.symm (SemidirectProduct.inl (e g).left)) * SemidirectProduct.inr (e g).right
      rw [MulEquiv.apply_symm_apply, SemidirectProduct.inl_left_mul_inr_right]
  rw [hg_eq]; have hl : inlG (e g).left ∈ H := by rw [← ofAdd_toAdd (e g).left]; exact hinl_all _
  exact mul_mem hl (pow_mem (mul_mem ha hb) _)

/-- For any odd prime $p > 2$ and $3 \le n \le p$, `MaximalClassExpPrimeSq p n` is a maximal-class
$p$-group (`maxclassexp.tex:160-162`). -/
theorem isMaximalClassPGroup_maximalClassExpPrimeSq {p n : ℕ} [Fact p.Prime] (hp2 : 2 < p)
    (hn3 : 3 ≤ n) (hnp : n ≤ p) : IsMaximalClassPGroup p (MaximalClassExpPrimeSq p n) := by
  have hp : p.Prime := Fact.out; have : NeZero p := ⟨hp.ne_zero⟩; let e := expSqMulEquiv p n
  let inlG : Multiplicative (ExpPrimeSqBase p n) →* MaximalClassExpPrimeSq p n :=
    e.symm.toMonoidHom.comp SemidirectProduct.inl
  have hcard := natCard_maximalClassExpPrimeSq p n hn3
  have hnilp : expSqDelta p n ^ (n - 1) = 0 := by
    simpa [show max (n - 1) 1 = n - 1 by omega] using expSqDelta_pow_eq_zero p n
  have hcomm : ∀ v : ExpPrimeSqBase p n,
      ⁅inlG (Multiplicative.ofAdd v), maximalClassExpPrimeSqGenA p n⁆ =
        inlG (Multiplicative.ofAdd (expSqDelta p n v)) := fun v ↦ e.injective <| by
    rw [map_commutatorElement, expSq_genA_sdp hp hp2 hn3 hnp]
    change ⁅e (e.symm _), _⁆ = e (e.symm _)
    rw [MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]
    exact sdp_commutator_inl_mul_inr (expSqDelta p n) (expSqDelta_pow_eq_zero p n)
      (nsmul_prime_expSqDelta p n) hp hp2 (by omega) _ v
  have hb_eq : maximalClassExpPrimeSqGenB p n = inlG (Multiplicative.ofAdd (expSqGenBVec p n)) := by
    apply e.injective; rw [expSq_genB_sdp]; exact (MulEquiv.apply_symm_apply e _).symm
  have hbot : (⊤ : Subgroup (MaximalClassExpPrimeSq p n)).lowerCentralSeries (n - 1) = ⊥ :=
    lowerCentralSeries_eq_bot_of_abelian_by_cyclic inlG (expSqDelta p n) hb_eq
      (closure_gens_maximalClassExpPrimeSq hp2 hn3 hnp) hcomm (by omega) hnilp
  have : Group.IsNilpotent (MaximalClassExpPrimeSq p n) :=
    Subgroup.nilpotent_iff_lowerCentralSeries.mpr ⟨n - 1, hbot⟩
  have hle := Subgroup.lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.mp hbot
  have hnle : ¬ Group.nilpotencyClass (MaximalClassExpPrimeSq p n) ≤ n - 2 := by
    rw [← Subgroup.lowerCentralSeries_eq_bot_iff_nilpotencyClass_le]; intro hbot2
    have hmem := Group.blackburnSeq_mem_lowerCentralSeries (maximalClassExpPrimeSqGenA p n)
      (maximalClassExpPrimeSqGenB p n) (n - 2)
    rw [hbot2, Subgroup.mem_bot] at hmem; have heq := congrArg e hmem
    rw [map_one, blackburnSeq_maximalClassExpPrimeSq hp hp2 hn3 hnp,
      expSqDelta_pow_genBVec_sub_two hp.ne_zero hn3] at heq
    exact centerVec_ne_zero hp2 (congrArg (fun q : ExpSqSDP p n ↦ Multiplicative.toAdd q.left) heq)
  exact isMaximalClassPGroup_iff.mpr ⟨n, hn3, hcard, by omega⟩

/-- For any odd prime $p > 2$ and $3 \le n \le p$, `MaximalClassExpPrimeSq p n` has exponent $p^2$
(`maxclassexp.tex:160-162`). -/
theorem exponent_maximalClassExpPrimeSq {p n : ℕ} [Fact p.Prime] (hp2 : 2 < p)
    (hn3 : 3 ≤ n) (hnp : n ≤ p) : Monoid.exponent (MaximalClassExpPrimeSq p n) = p ^ 2 := by
  have hp : p.Prime := Fact.out; have : NeZero p := ⟨hp.ne_zero⟩
  have hMax := isMaximalClassPGroup_maximalClassExpPrimeSq hp2 hn3 hnp
  have hcard := natCard_maximalClassExpPrimeSq p n hn3
  rcases (exponent_dvd_prime_sq_of_le_prime_add_one hp2 hMax hcard (by omega)).2 with hexp | hexp
  · exfalso; have hap : maximalClassExpPrimeSqGenA p n ^ p = 1 := by
      have h := Monoid.pow_exponent_eq_one (maximalClassExpPrimeSqGenA p n); rwa [hexp] at h
    have heq := congrArg (expSqMulEquiv p n) hap
    rw [map_one, genA_pow_prime_sdp hp hp2 hn3 hnp] at heq
    exact centerVec_ne_zero hp2 (congrArg (fun q : ExpSqSDP p n ↦ Multiplicative.toAdd q.left) heq)
  · exact hexp

/-- Verification of the generating set and presentation relations of `maxclassexp.tex:160` on
`MaximalClassExpPrimeSq p n` for $p > 2$ prime and $3 \le n \le p$. -/
theorem maximalClassExpPrimeSq_generators_relations {p n : ℕ} [Fact p.Prime] (hp2 : 2 < p)
    (hn3 : 3 ≤ n) (hnp : n ≤ p) :
    Subgroup.closure ({maximalClassExpPrimeSqGenA p n, maximalClassExpPrimeSqGenB p n} :
        Set (MaximalClassExpPrimeSq p n)) = ⊤ ∧
      maximalClassExpPrimeSqGenA p n ^ p =
        Group.blackburnSeq (maximalClassExpPrimeSqGenA p n) (maximalClassExpPrimeSqGenB p n)
          (n - 2) ∧
      (maximalClassExpPrimeSqGenA p n * maximalClassExpPrimeSqGenB p n) ^ p = 1 ∧
      (∀ i : ℕ, ⁅(maximalClassExpPrimeSqGenA p n)⁻¹ ^ i * maximalClassExpPrimeSqGenB p n *
        maximalClassExpPrimeSqGenA p n ^ i, maximalClassExpPrimeSqGenB p n⁆ = 1) ∧
      Group.blackburnSeq (maximalClassExpPrimeSqGenA p n) (maximalClassExpPrimeSqGenB p n)
        (n - 1) = 1 := by
  have hp : p.Prime := Fact.out; let e := expSqMulEquiv p n
  refine ⟨closure_gens_maximalClassExpPrimeSq hp2 hn3 hnp, e.injective ?_, e.injective ?_,
    fun i ↦ e.injective ?_, e.injective ?_⟩
  · rw [genA_pow_prime_sdp hp hp2 hn3 hnp, blackburnSeq_maximalClassExpPrimeSq hp hp2 hn3 hnp,
      expSqDelta_pow_genBVec_sub_two hp.ne_zero hn3]
  · have hab : e (maximalClassExpPrimeSqGenA p n * maximalClassExpPrimeSqGenB p n) =
        SemidirectProduct.inr (Multiplicative.ofAdd (1 : ZMod p)) := by
      rw [map_mul, show e (maximalClassExpPrimeSqGenA p n) =
          SemidirectProduct.inr (Multiplicative.ofAdd (1 : ZMod p)) *
            (SemidirectProduct.inl (Multiplicative.ofAdd (expSqGenBVec p n)))⁻¹ by
        change toExpSqSDP p n (maximalClassExpPrimeSqGenA p n) = _
        rw [maximalClassExpPrimeSqGenA, toExpSqSDP_ofExpSqSDP],
        expSq_genB_sdp, inv_mul_cancel_right]
    rw [map_pow, hab, e.map_one, ← SemidirectProduct.inr.map_pow, ← ofAdd_nsmul,
      show p • (1 : ZMod p) = 0 by simp, ofAdd_zero, SemidirectProduct.inr.map_one]
  · rw [e.map_one, map_commutatorElement, map_mul, map_mul, map_pow, map_inv, map_pow, inv_pow,
      expSq_genB_sdp]
    exact sdp_conj_inl_comm_inl (e (maximalClassExpPrimeSqGenA p n) ^ i) _ _
  · rw [e.map_one, blackburnSeq_maximalClassExpPrimeSq hp hp2 hn3 hnp,
      (by simpa [show max (n - 1) 1 = n - 1 by omega] using expSqDelta_pow_eq_zero p n :
        expSqDelta p n ^ (n - 1) = 0),
      LinearMap.zero_apply, ofAdd_zero, SemidirectProduct.inl.map_one]

end Papers.arxiv_2607_21041

end
