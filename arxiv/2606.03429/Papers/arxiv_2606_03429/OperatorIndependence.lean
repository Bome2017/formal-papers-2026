module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aaron De Clercq, Merijn Moody, Clélia de
   Mulatier, "Modeling Discrete Data with High-Order Vector Potts Models", arXiv:2606.03429
   (v1), https://arxiv.org/abs/2606.03429. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Factorization.Induction
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
public import Papers.arxiv_2606_03429.GaugeTransformations
public import Papers.arxiv_2606_03429.ModelRankDim
import Mathlib.FieldTheory.Finiteness

/-!
# Operator Independence, Basis Extension, and Counting over $\mathbb{Z}/q\mathbb{Z}$

This module develops the Chinese Remainder Theorem (CRT) and prime-power modular reduction
theory for linear independence of spin interaction vectors over $\mathbb{Z}/q\mathbb{Z}$
($q \ge 2$), supporting Section 5 (`def:CC`, `ppty:CC:dim-rank`, `ppty:MCM:preferred-basis`,
`ppty:NbMCM:inClass`) and Appendix D.3 of Aaron De Clercq, Merijn Moody, and Clélia de Mulatier,
*"Modeling Discrete Data with High-Order Vector Potts Models"* (`arXiv:2606.03429v1`).

## Main declarations

* `linearIndependent_zmod_mul_iff`: CRT equivalence for linear independence over
  $\mathbb{Z}/(ab)\mathbb{Z}$ when $\gcd(a, b) = 1$.
* `linearIndependent_zmod_pow_iff`: Hensel-type reduction equivalence for linear independence
  over $\mathbb{Z}/p^m\mathbb{Z}$ ($p$ prime, $m \ge 1$) to linear independence modulo $p$.
* `exists_extend_linearIndependent_top`, `exists_gaugeTransform_map_to_coords`,
  `span_eq_top_of_linearIndependent_fin`, `maximal_isIndependentOpSet_of_span`: arbitrary-modulus
  basis extension to $(\mathbb{Z}/q\mathbb{Z})^n$ and rank-dimension equality for maximal
  independent subsets of a generated submodule.
* `numIndepOpTuples`, `card_linearIndependent_eq_numIndepOpTuples`,
  `numIndepOpTuples_paper_counterexample`: exact cardinality
  $\mathcal{N}_q(n, r) = \prod_k p_k^{(m_k - 1)nr} \prod_{i=0}^{r-1} (p_k^n - p_k^i)$ of ordered
  $r$-tuples of linearly independent operators and counterexample showing why the paper's exponent
  $(m_k - 1)n^2$ in Eq. (`eq:Nb_MCM:inClass`) and Appendix D.3 fails for $q = 4, n = 2, r = 1$.

## Source correspondence

* Section 5.1 (`def:CC`, `ppty:CC:dim-rank`): `maximal_isIndependentOpSet_of_span`.
* Section 5.2 (`ppty:MCM:preferred-basis`, `Th:GT:MCM:inverse`):
  `exists_extend_linearIndependent_top`, `exists_gaugeTransform_map_to_coords`.
* Section 5.2 & Appendix D.3 (`ppty:NbMCM:inClass`, `eq:Nb_MCM:inClass`): `numIndepOpTuples`,
  `card_linearIndependent_eq_numIndepOpTuples`, `numIndepOpTuples_paper_counterexample`.

## Formalization Notes

* In Section 5.2 (`eq:Nb_MCM:inClass`) and Appendix D.3, the formula for the number
  $\mathcal{N}_q(n, r)$ of ordered $r$-tuples of independent operators for composite $q$ prints
  the prime-power lift exponent as $(m_k - 1)n^2$ instead of $(m_k - 1)nr$. For $q = 4, n = 2,
  r = 1$, the true count is $12$ (`card_linearIndependent_eq_numIndepOpTuples`,
  `numIndepOpTuples_paper_counterexample`), whereas the printed formula evaluates to $48 > 16$.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2606_03429

/-! ### CRT and prime-power reduction for linear independence over `ZMod q` -/

/-- Chinese Remainder Theorem decomposition for linear independence over
$\mathbb{Z}/(ab)\mathbb{Z}$ when $\gcd(a, b) = 1$. -/
theorem linearIndependent_zmod_mul_iff {a b n r : ℕ} (hab : a.Coprime b)
    (v : Fin r → InteractionVec (a * b) n) :
    LinearIndependent (ZMod (a * b)) v ↔
      LinearIndependent (ZMod a) (fun j i ↦ (ZMod.chineseRemainder hab (v j i)).1) ∧
        LinearIndependent (ZMod b) (fun j i ↦ (ZMod.chineseRemainder hab (v j i)).2) := by
  let e := ZMod.chineseRemainder hab
  let π₁ : ZMod (a * b) →+* ZMod a := (RingHom.fst (ZMod a) (ZMod b)).comp e.toRingHom
  let π₂ : ZMod (a * b) →+* ZMod b := (RingHom.snd (ZMod a) (ZMod b)).comp e.toRingHom
  let vA : Fin r → InteractionVec a n := fun j i ↦ (e (v j i)).1
  let vB : Fin r → InteractionVec b n := fun j i ↦ (e (v j i)).2
  have hsum_proj : ∀ (c : Fin r → ZMod (a * b)),
      (∑ j : Fin r, c j • v j = 0) ↔
        (∑ j : Fin r, (e (c j)).1 • vA j = 0) ∧
          (∑ j : Fin r, (e (c j)).2 • vB j = 0) := by
    intro c
    constructor
    · intro hc
      constructor <;> ext i
      · have hi := congrArg π₁ (congrFun hc i)
        simpa [π₁, e, vA, Finset.sum_apply, map_sum, map_mul] using hi
      · have hi := congrArg π₂ (congrFun hc i)
        simpa [π₂, e, vB, Finset.sum_apply, map_sum, map_mul] using hi
    · rintro ⟨hA, hB⟩; ext i
      apply e.injective
      apply Prod.ext
      · change (e ((∑ j : Fin r, c j • v j) i)).1 = (e (0 : ZMod (a * b))).1
        rw [map_zero]
        simpa [e, vA, Finset.sum_apply, map_sum, map_mul, Prod.fst_sum] using congrFun hA i
      · change (e ((∑ j : Fin r, c j • v j) i)).2 = (e (0 : ZMod (a * b))).2
        rw [map_zero]
        simpa [e, vB, Finset.sum_apply, map_sum, map_mul, Prod.snd_sum] using congrFun hB i
  rw [Fintype.linearIndependent_iff, Fintype.linearIndependent_iff,
    Fintype.linearIndependent_iff]
  constructor
  · intro hv
    refine ⟨fun cA hcA j ↦ ?_, fun cB hcB j ↦ ?_⟩
    · let c : Fin r → ZMod (a * b) := fun k ↦ e.symm (cA k, 0)
      have hc : ∑ k : Fin r, c k • v k = 0 := (hsum_proj c).2
        ⟨by simpa [c, e] using hcA, by simp [c, e]⟩
      have hcj := congrArg (fun x ↦ (e x).1) (hv c hc j)
      simpa [c, e] using hcj
    · let c : Fin r → ZMod (a * b) := fun k ↦ e.symm (0, cB k)
      have hc : ∑ k : Fin r, c k • v k = 0 := (hsum_proj c).2
        ⟨by simp [c, e], by simpa [c, e] using hcB⟩
      have hcj := congrArg (fun x ↦ (e x).2) (hv c hc j)
      simpa [c, e] using hcj
  · rintro ⟨hA, hB⟩ c hc j
    rcases (hsum_proj c).1 hc with ⟨hcA, hcB⟩
    have hjA := hA _ hcA j
    have hjB := hB _ hcB j
    apply e.injective
    exact Prod.ext (by simpa using hjA) (by simpa using hjB)

private theorem zmod_castHom_natCast {p m : ℕ} (hm : 0 < m) (k : ℕ) :
    ZMod.castHom (dvd_pow_self p hm.ne') (ZMod p) (k : ZMod (p ^ m)) = (k : ZMod p) := by
  exact map_natCast _ k

private theorem zmod_castHom_eq_zero_iff {p m : ℕ} [NeZero p] (hm : 0 < m) (x : ZMod (p ^ m)) :
    ZMod.castHom (dvd_pow_self p hm.ne') (ZMod p) x = 0 ↔ p ∣ x.val := by
  conv_lhs => rw [← ZMod.natCast_zmod_val x, zmod_castHom_natCast hm]
  exact ZMod.natCast_eq_zero_iff x.val p

private theorem pow_mul_eq_zero_of_castHom_eq_zero {p m : ℕ} [NeZero p] (hm : 0 < m)
    {x : ZMod (p ^ m)} (hx : ZMod.castHom (dvd_pow_self p hm.ne') (ZMod p) x = 0) :
    ((p ^ (m - 1) : ℕ) : ZMod (p ^ m)) * x = 0 := by
  rw [zmod_castHom_eq_zero_iff hm] at hx
  rcases hx with ⟨t, ht⟩
  conv_lhs => rw [← ZMod.natCast_zmod_val x, ht]
  rw [← Nat.cast_mul, ← mul_assoc, ← pow_succ, Nat.sub_add_cancel hm]
  simp

private theorem castHom_eq_zero_of_pow_mul_eq_zero {p m k : ℕ} [NeZero p] (hk : k < m)
    {y : ZMod (p ^ m)} (hy : ((p ^ k : ℕ) : ZMod (p ^ m)) * y = 0) :
    ZMod.castHom (dvd_pow_self p (by omega : m ≠ 0)) (ZMod p) y = 0 := by
  rw [zmod_castHom_eq_zero_iff (by omega : 0 < m)]
  conv_lhs at hy => rw [← ZMod.natCast_zmod_val y]
  rw [← Nat.cast_mul, ZMod.natCast_eq_zero_iff] at hy
  have hpow : p ^ m = p ^ k * p ^ (m - k) := by
    rw [← pow_add, Nat.add_sub_cancel' hk.le]
  have hy' : p ^ k * p ^ (m - k) ∣ p ^ k * y.val := (dvd_of_eq hpow.symm).trans hy
  have hpos : 0 < p ^ k := pow_pos (Nat.pos_of_ne_zero (NeZero.ne p)) k
  have hdvd1 : p ^ (m - k) ∣ y.val := Nat.dvd_of_mul_dvd_mul_left hpos hy'
  have hdvd2 : p ∣ p ^ (m - k) := dvd_pow_self p (by omega)
  exact hdvd2.trans hdvd1

/-- Linear independence of vectors over $\mathbb{Z}/p^m\mathbb{Z}$ ($p$ prime, $m \ge 1$) is
equivalent to linear independence of their mod-$p$ reductions over the field
$\mathbb{Z}/p\mathbb{Z}$. -/
theorem linearIndependent_zmod_pow_iff {p m n r : ℕ} (hp : Nat.Prime p) (hm : 0 < m)
    (v : Fin r → InteractionVec (p ^ m) n) :
    LinearIndependent (ZMod (p ^ m)) v ↔
      LinearIndependent (ZMod p)
        (fun j i ↦ ZMod.castHom (dvd_pow_self p hm.ne') (ZMod p) (v j i)) := by
  let _ : NeZero p := ⟨hp.ne_zero⟩
  let _ : NeZero (p ^ m) := ⟨pow_ne_zero m hp.ne_zero⟩
  let π : ZMod (p ^ m) →+* ZMod p := ZMod.castHom (dvd_pow_self p hm.ne') (ZMod p)
  let v₀ : Fin r → InteractionVec p n := fun j i ↦ π (v j i)
  rw [Fintype.linearIndependent_iff, Fintype.linearIndependent_iff]
  constructor
  · intro hv c hc j
    let c' : Fin r → ZMod (p ^ m) := fun k ↦ ((c k).val : ZMod (p ^ m))
    let s : Fin r → ZMod (p ^ m) := fun k ↦ ((p ^ (m - 1) : ℕ) : ZMod (p ^ m)) * c' k
    have hs : ∑ k : Fin r, s k • v k = 0 := by
      ext i
      have hi : π ((∑ k : Fin r, c' k • v k) i) = 0 := by
        have hci := congrFun hc i
        simpa [v₀, c', π, Finset.sum_apply, map_sum, map_mul, zmod_castHom_natCast hm] using hci
      have hmul := pow_mul_eq_zero_of_castHom_eq_zero hm hi
      simpa [s, Finset.sum_apply, Finset.mul_sum, mul_assoc] using hmul
    have hsj : ((p ^ (m - 1) : ℕ) : ZMod (p ^ m)) * ((c j).val : ZMod (p ^ m)) = 0 := hv s hs j
    rw [← Nat.cast_mul, ZMod.natCast_eq_zero_iff] at hsj
    have hpow : p ^ m = p ^ (m - 1) * p := by
      conv_lhs => rw [← Nat.sub_add_cancel hm, pow_succ]
    rw [hpow] at hsj
    have hdvd : p ∣ (c j).val :=
      Nat.dvd_of_mul_dvd_mul_left (pow_pos hp.pos (m - 1)) hsj
    have hval0 : (c j).val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (ZMod.val_lt (c j))
    exact (ZMod.val_eq_zero (c j)).mp hval0
  · intro hv₀ c hc
    have hdiv : ∀ k : ℕ, k ≤ m →
        ∃ d : Fin r → ZMod (p ^ m), ∀ j : Fin r, c j = ((p ^ k : ℕ) : ZMod (p ^ m)) * d j := by
      intro k
      induction k with
      | zero => intro _; exact ⟨c, fun j ↦ by simp⟩
      | succ k ih =>
        intro hkm
        rcases ih (Nat.le_of_succ_le hkm) with ⟨d, hd⟩
        have hy : ((p ^ k : ℕ) : ZMod (p ^ m)) • (∑ j : Fin r, d j • v j) = 0 := by
          ext i
          have hci := congrFun hc i
          simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply, Pi.zero_apply,
            Finset.mul_sum] at hci ⊢
          rw [← hci]
          exact Finset.sum_congr rfl fun j _ ↦ by rw [hd j, mul_assoc]
        have hpi : ∀ i : Fin n, π ((∑ j : Fin r, d j • v j) i) = 0 := fun i ↦
          castHom_eq_zero_of_pow_mul_eq_zero hkm (congrFun hy i)
        have hd0 : ∀ j : Fin r, π (d j) = 0 := by
          refine hv₀ (fun j ↦ π (d j)) ?_
          ext i; have := hpi i
          simpa [v₀, π, Finset.sum_apply, map_sum, map_mul] using this
        refine ⟨fun j ↦ (((d j).val / p : ℕ) : ZMod (p ^ m)), fun j ↦ ?_⟩
        have hpd : p ∣ (d j).val := (zmod_castHom_eq_zero_iff hm (d j)).mp (hd0 j)
        have hdj : d j = (p : ZMod (p ^ m)) * (((d j).val / p : ℕ) : ZMod (p ^ m)) := by
          conv_lhs => rw [← ZMod.natCast_zmod_val (d j), ← Nat.mul_div_cancel' hpd]
          push_cast; rfl
        rw [hd j, hdj, ← mul_assoc, ← Nat.cast_mul, ← pow_succ]
    rcases hdiv m le_rfl with ⟨d, hd⟩
    intro j
    rw [hd j, ZMod.natCast_self, zero_mul]

/-! ### Basis extension and maximal independent sets over arbitrary `ZMod q` -/

/-- Over a finite field `ZMod p` ($p$ prime), any linearly independent $k$-tuple of vectors in
$(\mathbb{Z}/p\mathbb{Z})^n$ satisfies $k \le n$ and extends to a linearly independent $n$-tuple. -/
private theorem exists_extend_linearIndependent_prime {p n k : ℕ} (hp : Nat.Prime p)
    (I : Fin k → InteractionVec p n) (hI : LinearIndependent (ZMod p) I) :
    ∃ hk : k ≤ n, ∃ B : Fin n → InteractionVec p n,
      LinearIndependent (ZMod p) B ∧ ∀ j : Fin k, B (Fin.castLE hk j) = I j := by
  classical
  let _ : Fact (Nat.Prime p) := ⟨hp⟩
  have hk : k ≤ n := by
    have := hI.fintype_card_le_finrank
    simpa [Module.finrank_fin_fun] using this
  let b := Module.Basis.sumExtend hI
  have hcard : Fintype.card (Fin k ⊕ Module.Basis.sumExtendIndex hI) = n := by
    have := Module.finrank_eq_card_basis b
    simpa [Module.finrank_fin_fun] using this.symm
  have hcard_idx : Fintype.card (Module.Basis.sumExtendIndex hI) = n - k := by
    rw [Fintype.card_sum, Fintype.card_fin] at hcard; omega
  let eIdx : Fin (n - k) ≃ Module.Basis.sumExtendIndex hI :=
    (Fintype.equivFinOfCardEq hcard_idx).symm
  let e : Fin n ≃ Fin k ⊕ Module.Basis.sumExtendIndex hI :=
    Equiv.ofBijective (fun t : Fin n ↦ if h : t.val < k then Sum.inl ⟨t.val, h⟩
      else Sum.inr (eIdx ⟨t.val - k, by omega⟩))
      ⟨by
        intro a b hab
        by_cases ha : a.val < k <;> by_cases hb : b.val < k <;>
          simp only [ha, hb, ↓reduceDIte] at hab
        · exact Fin.ext (congrArg (Fin.val : Fin k → ℕ) (Sum.inl.inj hab))
        · exact absurd hab Sum.inl_ne_inr
        · exact absurd hab Sum.inr_ne_inl
        · have hinj := eIdx.injective (Sum.inr.inj hab)
          have hval : a.val - k = b.val - k := congrArg Fin.val hinj
          exact Fin.ext (by omega),
       by
        rintro (j | s)
        · refine ⟨Fin.castLE hk j, ?_⟩
          simp [j.isLt]
        · let t : Fin (n - k) := eIdx.symm s
          refine ⟨⟨k + t.val, by omega⟩, ?_⟩
          have hnot : ¬ (k + t.val < k) := by omega
          simp [hnot, t]⟩
  let B : Fin n → InteractionVec p n := fun t ↦ b (e t)
  refine ⟨hk, B, b.linearIndependent.comp e e.injective, fun j ↦ ?_⟩
  change b (e (Fin.castLE hk j)) = I j
  have hval : e (Fin.castLE hk j) = Sum.inl j := by
    change (if h : (Fin.castLE hk j).val < k then Sum.inl ⟨(Fin.castLE hk j).val, h⟩
      else Sum.inr (eIdx ⟨(Fin.castLE hk j).val - k, _⟩)) = Sum.inl j
    simp [j.isLt]
  rw [hval]
  simp only [b, Module.Basis.sumExtend, Module.Basis.reindex_apply, Module.Basis.coe_extend]
  rfl

/-- Over a prime power $\mathbb{Z}/p^m\mathbb{Z}$ ($p$ prime, $m \ge 1$), any linearly independent
$k$-tuple in $(\mathbb{Z}/p^m\mathbb{Z})^n$ extends to a linearly independent $n$-tuple. -/
private theorem exists_extend_linearIndependent_prime_pow {p m n k : ℕ} (hp : Nat.Prime p)
    (hm : 0 < m) (I : Fin k → InteractionVec (p ^ m) n)
    (hI : LinearIndependent (ZMod (p ^ m)) I) :
    ∃ hk : k ≤ n, ∃ B : Fin n → InteractionVec (p ^ m) n,
      LinearIndependent (ZMod (p ^ m)) B ∧ ∀ j : Fin k, B (Fin.castLE hk j) = I j := by
  let _ : NeZero p := ⟨hp.ne_zero⟩
  let π : ZMod (p ^ m) →+* ZMod p := ZMod.castHom (dvd_pow_self p hm.ne') (ZMod p)
  let I₀ : Fin k → InteractionVec p n := fun j i ↦ π (I j i)
  have hI₀ : LinearIndependent (ZMod p) I₀ := (linearIndependent_zmod_pow_iff hp hm I).mp hI
  rcases exists_extend_linearIndependent_prime hp I₀ hI₀ with ⟨hk, B₀, hB₀, hExt₀⟩
  let B : Fin n → InteractionVec (p ^ m) n := fun t i ↦
    if h : t.val < k then I ⟨t.val, h⟩ i else ((B₀ t i).val : ZMod (p ^ m))
  refine ⟨hk, B, ?_, fun j ↦ ?_⟩
  · rw [linearIndependent_zmod_pow_iff hp hm B]
    have hproj : (fun t i ↦ π (B t i)) = B₀ := by
      ext t i
      dsimp only [B]
      split_ifs with h
      · have hcast : (⟨t.val, h⟩ : Fin k) = ⟨t.val, h⟩ := rfl
        have hEq := congrFun (hExt₀ ⟨t.val, h⟩) i
        have hcastIdx : Fin.castLE hk ⟨t.val, h⟩ = t := Fin.ext rfl
        rw [hcastIdx] at hEq
        exact hEq.symm
      · rw [zmod_castHom_natCast hm, ZMod.natCast_zmod_val]
    rw [hproj]; exact hB₀
  · ext i; dsimp only [B]; simp [j.isLt]

private theorem linearIndependent_cast_mod {q q' n k : ℕ} (hq : q = q')
    {I : Fin k → InteractionVec q n} (hI : LinearIndependent (ZMod q) I) :
    LinearIndependent (ZMod q') (fun j i ↦ cast (congrArg ZMod hq) (I j i)) := by
  subst hq; exact hI

private theorem exists_extend_linearIndependent_cast {q q' n k : ℕ} (hq : q = q')
    (I : Fin k → InteractionVec q n)
    (h : ∃ hk : k ≤ n, ∃ B : Fin n → InteractionVec q' n,
      LinearIndependent (ZMod q') B ∧
        ∀ j : Fin k, B (Fin.castLE hk j) = fun i ↦ cast (congrArg ZMod hq) (I j i)) :
    ∃ hk : k ≤ n, ∃ B : Fin n → InteractionVec q n,
      LinearIndependent (ZMod q) B ∧ ∀ j : Fin k, B (Fin.castLE hk j) = I j := by
  subst hq; exact h

/-- For every modulus $q \ge 2$, any linearly independent $k$-tuple of interaction vectors in
$(\mathbb{Z}/q\mathbb{Z})^n$ has $k \le n$ and extends to a linearly independent $n$-tuple of
interaction vectors in $(\mathbb{Z}/q\mathbb{Z})^n$. -/
theorem exists_extend_linearIndependent_top {q n k : ℕ} (hq : 2 ≤ q)
    (I : Fin k → InteractionVec q n) (hI : LinearIndependent (ZMod q) I) :
    ∃ hk : k ≤ n, ∃ B : Fin n → InteractionVec q n,
      LinearIndependent (ZMod q) B ∧ ∀ j : Fin k, B (Fin.castLE hk j) = I j := by
  revert hI I hq
  refine Nat.strong_induction_on q ?_
  intro q ih hq I hI
  let p := q.minFac
  have hp : Nat.Prime p := Nat.minFac_prime (by omega)
  let a := ordProj[p] q
  let b := ordCompl[p] q
  have hab_mul : a * b = q := Nat.ordProj_mul_ordCompl_eq_self q p
  have hab_cop : a.Coprime b := by
    have hcop := Nat.coprime_ordCompl hp (by omega : q ≠ 0)
    exact hcop.pow_left _
  have ha_pos : 0 < q.factorization p :=
    hp.factorization_pos_of_dvd (by omega) (Nat.minFac_dvd q)
  have ha_ge2 : 2 ≤ a := by
    have hdvd : p ∣ a := dvd_pow_self p ha_pos.ne'
    exact le_trans hp.two_le (Nat.le_of_dvd (pow_pos hp.pos _) hdvd)
  by_cases hb1 : b = 1
  · have hqa : q = p ^ (q.factorization p) := by
      calc q = a * b := hab_mul.symm
        _ = a * 1 := by rw [hb1]
        _ = p ^ (q.factorization p) := mul_one a
    exact exists_extend_linearIndependent_cast hqa I
      (exists_extend_linearIndependent_prime_pow hp ha_pos _ (linearIndependent_cast_mod hqa hI))
  · have hb_pos : 0 < b := Nat.ordCompl_pos p (by omega)
    have hb_ge2 : 2 ≤ b := by omega
    have ha_lt : a < q := by
      calc a < a * 2 := by omega
        _ ≤ a * b := Nat.mul_le_mul_left a hb_ge2
        _ = q := hab_mul
    have hb_lt : b < q := by
      calc b < 2 * b := by omega
        _ ≤ a * b := Nat.mul_le_mul_right b ha_ge2
        _ = q := hab_mul
    have hqab : q = a * b := hab_mul.symm
    let I' : Fin k → InteractionVec (a * b) n := fun j i ↦
      cast (congrArg ZMod hqab) (I j i)
    have hI' : LinearIndependent (ZMod (a * b)) I' := linearIndependent_cast_mod hqab hI
    let e := ZMod.chineseRemainder hab_cop
    let Ia : Fin k → InteractionVec a n := fun j i ↦ (e (I' j i)).1
    let Ib : Fin k → InteractionVec b n := fun j i ↦ (e (I' j i)).2
    have hIab := (linearIndependent_zmod_mul_iff hab_cop I').mp hI'
    rcases ih a ha_lt ha_ge2 Ia hIab.1 with ⟨hk, Ba, hBa, hExta⟩
    rcases ih b hb_lt hb_ge2 Ib hIab.2 with ⟨_, Bb, hBb, hExtb⟩
    let B' : Fin n → InteractionVec (a * b) n := fun t i ↦ e.symm (Ba t i, Bb t i)
    have hB' : LinearIndependent (ZMod (a * b)) B' := by
      rw [linearIndependent_zmod_mul_iff hab_cop B']
      exact ⟨by simpa [B', e] using hBa, by simpa [B', e] using hBb⟩
    have hExt' : ∀ j : Fin k, B' (Fin.castLE hk j) = I' j := fun j ↦ by
      ext i
      dsimp only [B']
      rw [hExta j, hExtb j]
      exact e.left_inv (I' j i)
    exact exists_extend_linearIndependent_cast hqab I ⟨hk, B', hB', hExt'⟩

/-- For $q \ge 2$, any linearly independent $r$-tuple of interaction vectors $\boldsymbol{B}_0$
and any injective assignment $f : \mathrm{Fin}\,r \to \mathrm{Fin}\,n$ admit a gauge transformation
$\boldsymbol{T} \in \mathcal{G}_q(n)$ mapping $\boldsymbol{B}_0(j)$ to the $f(j)$-th standard
basis vector $\boldsymbol{e}_{f(j)}$. -/
theorem exists_gaugeTransform_map_to_coords {q n r : ℕ} (hq : 2 ≤ q)
    {B₀ : Fin r → InteractionVec q n} (hB₀ : LinearIndependent (ZMod q) B₀)
    {f : Fin r → Fin n} (hf : Function.Injective f) :
    ∃ T : GaugeTransform q n, ∀ j : Fin r, gtOpVec T (B₀ j) = Pi.single (f j) 1 := by
  classical
  have _ : NeZero q := ⟨by omega⟩
  rcases exists_extend_linearIndependent_top hq B₀ hB₀ with ⟨hr, B, hB, hExt⟩
  let g : Fin r ↪ Fin n := ⟨Fin.castLE hr, Fin.castLE_injective hr⟩
  let fEmb : Fin r ↪ Fin n := ⟨f, hf⟩
  have hcomp_card : (Finset.univ \ Finset.univ.image g).card =
      (Finset.univ \ Finset.univ.image fEmb).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_image_of_injective _ g.injective,
      Finset.card_image_of_injective _ fEmb.injective]
  let eCompl : (Finset.univ \ Finset.univ.image g : Finset (Fin n)) ≃
      (Finset.univ \ Finset.univ.image fEmb : Finset (Fin n)) :=
    Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, hcomp_card])
  have hg_not : ∀ {i : Fin n}, (¬ ∃ j : Fin r, g j = i) →
      i ∈ Finset.univ \ Finset.univ.image g := fun {i} h ↦ by
    rw [Finset.mem_sdiff, Finset.mem_image]
    exact ⟨Finset.mem_univ i, fun ⟨j, _, hj⟩ ↦ h ⟨j, hj⟩⟩
  have hf_not : ∀ {i : Fin n}, (¬ ∃ j : Fin r, f j = i) →
      i ∈ Finset.univ \ Finset.univ.image fEmb := fun {i} h ↦ by
    rw [Finset.mem_sdiff, Finset.mem_image]
    exact ⟨Finset.mem_univ i, fun ⟨j, _, hj⟩ ↦ h ⟨j, hj⟩⟩
  let σ : Equiv.Perm (Fin n) :=
    { toFun := fun i ↦ if h : ∃ j : Fin r, g j = i then f (Classical.choose h)
        else (eCompl ⟨i, hg_not h⟩).1
      invFun := fun i ↦ if h : ∃ j : Fin r, f j = i then g (Classical.choose h)
        else (eCompl.symm ⟨i, hf_not h⟩).1
      left_inv := fun i ↦ by
        by_cases h : ∃ j : Fin r, g j = i
        · simp only [h, ↓reduceDIte]
          have h2 : ∃ k : Fin r, f k = f (Classical.choose h) := ⟨Classical.choose h, rfl⟩
          simp only [h2, ↓reduceDIte]
          rw [hf (Classical.choose_spec h2)]
          exact Classical.choose_spec h
        · simp only [h, ↓reduceDIte]
          set y := eCompl ⟨i, hg_not h⟩
          have hy_mem : y.1 ∈ Finset.univ \ Finset.univ.image fEmb := y.2
          have hy_not : ¬ ∃ k : Fin r, f k = y.1 := fun ⟨k, hk⟩ ↦ by
            rw [Finset.mem_sdiff, Finset.mem_image] at hy_mem
            exact hy_mem.2 ⟨k, Finset.mem_univ k, hk⟩
          split_ifs with h2
          · exact absurd h2 hy_not
          · exact congrArg Subtype.val (eCompl.symm_apply_apply _)
      right_inv := fun i ↦ by
        by_cases h : ∃ j : Fin r, f j = i
        · simp only [h, ↓reduceDIte]
          have h2 : ∃ k : Fin r, g k = g (Classical.choose h) := ⟨Classical.choose h, rfl⟩
          simp only [h2, ↓reduceDIte]
          rw [g.injective (Classical.choose_spec h2)]
          exact Classical.choose_spec h
        · simp only [h, ↓reduceDIte]
          set y := eCompl.symm ⟨i, hf_not h⟩
          have hy_mem : y.1 ∈ Finset.univ \ Finset.univ.image g := y.2
          have hy_not : ¬ ∃ k : Fin r, g k = y.1 := fun ⟨k, hk⟩ ↦ by
            rw [Finset.mem_sdiff, Finset.mem_image] at hy_mem
            exact hy_mem.2 ⟨k, Finset.mem_univ k, hk⟩
          split_ifs with h2
          · exact absurd h2 hy_not
          · exact congrArg Subtype.val (eCompl.apply_symm_apply _) }
  have hσ : ∀ j : Fin r, σ (g j) = f j := fun j ↦ by
    have h : ∃ k : Fin r, g k = g j := ⟨j, rfl⟩
    change (if h : ∃ k : Fin r, g k = g j then f (Classical.choose h) else _) = f j
    simp only [h, ↓reduceDIte]
    exact congrArg f (g.injective (Classical.choose_spec h))
  let B' : Fin n → InteractionVec q n := fun i ↦ B (σ.symm i)
  have hB' : LinearIndependent (ZMod q) B' := hB.comp σ.symm σ.symm.injective
  have hunit : IsUnit (basisMatrix B') := (linearIndependent_iff_isUnit_basisMatrix B').mp hB'
  let T : GaugeTransform q n := hunit.unit
  refine ⟨T, fun j ↦ ?_⟩
  have hT_col : (T : Matrix (Fin n) (Fin n) (ZMod q)) *ᵥ (Pi.single (f j) 1) = B₀ j := by
    ext i
    have hTval : (T : Matrix (Fin n) (Fin n) (ZMod q)) = basisMatrix B' := rfl
    rw [hTval]
    change ∑ k : Fin n, basisMatrix B' i k * (Pi.single (f j) (1 : ZMod q) : Fin n → ZMod q) k =
      B₀ j i
    rw [Finset.sum_eq_single (f j) (fun k _ hk ↦ by simp [Pi.single_eq_of_ne hk])
      (fun hf ↦ absurd (Finset.mem_univ _) hf)]
    simp only [Pi.single_eq_same, mul_one, basisMatrix_apply, B']
    rw [← hσ j, σ.symm_apply_apply]
    exact congrFun (hExt j) i
  rw [gtOpVec_def, ← hT_col, Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]

/-- Any linearly independent $n$-tuple of vectors in $(\mathbb{Z}/q\mathbb{Z})^n$ ($q \ge 1$)
spans all of $(\mathbb{Z}/q\mathbb{Z})^n$. -/
theorem span_eq_top_of_linearIndependent_fin {q n : ℕ} [NeZero q]
    {B : Fin n → InteractionVec q n} (hB : LinearIndependent (ZMod q) B) :
    Submodule.span (ZMod q) (Set.range B) = ⊤ := by
  rw [eq_top_iff]; intro v _
  obtain ⟨u, hu⟩ := (linearIndependent_iff_isUnit_basisMatrix B).mp hB
  let c : Fin n → ZMod q := Matrix.mulVec (↑u⁻¹ : Matrix (Fin n) (Fin n) (ZMod q)) v
  have hmul : Matrix.mulVec (basisMatrix B) c = v := by
    dsimp only [c]
    rw [← hu, Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec]
  rw [mulVec_basisMatrix] at hmul
  rw [← hmul]
  exact Submodule.sum_mem _ fun j _ ↦
    Submodule.smul_mem _ (c j) (Submodule.subset_span (Set.mem_range_self j))

/-- For any $q \ge 2$ and any linearly independent $r$-tuple $\boldsymbol{I} : \mathrm{Fin}\,r \to
(\mathbb{Z}/q\mathbb{Z})^n$, every subset $J \subseteq \mathrm{span}(\boldsymbol{I}) \setminus
\{\boldsymbol{0}\}$ that is maximal linearly independent inside
$\mathrm{span}(\boldsymbol{I}) \setminus \{\boldsymbol{0}\}$ has cardinality $|J| = r$ and
spans $\mathrm{span}(\boldsymbol{I})$. -/
theorem maximal_isIndependentOpSet_of_span {q n r : ℕ} (hq : 2 ≤ q)
    {I : Fin r → InteractionVec q n} (hI : LinearIndependent (ZMod q) I)
    {J : Finset (InteractionVec q n)} (hJind : IsIndependentOpSet J)
    (hJsub : (J : Set (InteractionVec q n)) ⊆
      Submodule.span (ZMod q) (Set.range I))
    (hJmax : ∀ μ ∈ Submodule.span (ZMod q) (Set.range I), μ ≠ 0 → μ ∉ J →
      ¬IsIndependentOpSet (insert μ J)) :
    J.card = r ∧ Submodule.span (ZMod q) (J : Set (InteractionVec q n)) =
      Submodule.span (ZMod q) (Set.range I) := by
  classical
  have _ : NeZero q := ⟨by omega⟩
  have _ : Nontrivial (ZMod q) := ZMod.nontrivial_iff.mpr (by omega)
  let φ : InteractionVec q r →ₗ[ZMod q] InteractionVec q n :=
    { toFun := fun c ↦ ∑ j : Fin r, c j • I j
      map_add' := fun c₁ c₂ ↦ by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun a c ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, smul_smul] }
  have hφ_inj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro c hc; ext j
    exact (Fintype.linearIndependent_iff.mp hI) c hc j
  have hφ_range : ∀ μ ∈ Submodule.span (ZMod q) (Set.range I), ∃ c : InteractionVec q r, φ c = μ :=
    fun μ hμ ↦ by
      rw [Finsupp.mem_span_range_iff_exists_finsupp] at hμ
      rcases hμ with ⟨c, rfl⟩
      exact ⟨fun j ↦ c j, by simp [φ, Finsupp.sum_fintype]⟩
  choose pre hpre using fun x : J ↦ hφ_range x.1 (hJsub x.2)
  let eJ : Fin J.card ≃ J := (Finset.equivFin J).symm
  let v : Fin J.card → InteractionVec q r := fun i ↦ pre (eJ i)
  have hv_li : LinearIndependent (ZMod q) v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hsum_zero : ∑ k : Fin J.card, c k • (eJ k : InteractionVec q n) = 0 := by
      have := congrArg φ hc
      rw [map_sum, map_zero] at this
      have hcongr : (∑ k : Fin J.card, φ (c k • v k)) =
          ∑ k : Fin J.card, c k • (eJ k : InteractionVec q n) :=
        Finset.sum_congr rfl fun k _ ↦ by rw [map_smul, hpre (eJ k)]
      rw [hcongr] at this; exact this
    rw [IsIndependentOpSet_def, Fintype.linearIndependent_iff] at hJind
    have hJsum : (∑ x : J, c (eJ.symm x) • (x : InteractionVec q n)) = 0 := by
      rw [← Equiv.sum_comp eJ (fun x : J ↦ c (eJ.symm x) • (x : InteractionVec q n))]
      simpa using hsum_zero
    simpa using hJind (fun x : J ↦ c (eJ.symm x)) hJsum (eJ i)
  rcases exists_extend_linearIndependent_top hq v hv_li with ⟨hk, B, hB, hExt⟩
  have hcard : J.card = r := by
    by_contra hne
    have hlt : J.card < r := Nat.lt_of_le_of_ne hk hne
    let w : InteractionVec q r := B ⟨J.card, hlt⟩
    have hw0 : w ≠ 0 := hB.ne_zero ⟨J.card, hlt⟩
    have hφw_mem : φ w ∈ Submodule.span (ZMod q) (Set.range I) := by
      change (∑ j : Fin r, w j • I j) ∈ _
      exact Submodule.sum_mem _ fun j _ ↦
        Submodule.smul_mem _ (w j) (Submodule.subset_span (Set.mem_range_self j))
    have hφw0 : φ w ≠ 0 := fun h0 ↦ hw0 (hφ_inj (h0.trans (map_zero φ).symm))
    have hφw_not : φ w ∉ J := by
      intro hmem
      let x : J := ⟨φ w, hmem⟩
      let i0 : Fin J.card := eJ.symm x
      have hvi : v i0 = w := hφ_inj (by dsimp [v, i0, x]; rw [hpre, eJ.apply_symm_apply])
      have hBi : B (Fin.castLE hk i0) = B ⟨J.card, hlt⟩ := (hExt i0).trans hvi
      have hidx := hB.injective hBi
      have hlt_val := congrArg Fin.val hidx
      exact (Nat.ne_of_lt i0.isLt) hlt_val
    refine hJmax (φ w) hφw_mem hφw0 hφw_not ?_
    rw [IsIndependentOpSet_def, Fintype.linearIndependent_iff]
    intro c hc x
    let g : Fin (J.card + 1) → InteractionVec q r := Fin.cases w v
    have hg_li : LinearIndependent (ZMod q) g := by
      let f : Fin (J.card + 1) → Fin r := Fin.cases ⟨J.card, hlt⟩ (Fin.castLE hk)
      have hf_inj : Function.Injective f := by
        intro a b hab
        rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨k₁, rfl⟩ <;>
          rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨k₂, rfl⟩
        · rfl
        · simp only [f, Fin.cases_zero, Fin.cases_succ] at hab
          have := congrArg Fin.val hab
          exact absurd this (Nat.ne_of_gt k₂.isLt)
        · simp only [f, Fin.cases_zero, Fin.cases_succ] at hab
          have := congrArg Fin.val hab
          exact absurd this (Nat.ne_of_lt k₁.isLt)
        · simp only [f, Fin.cases_succ] at hab
          exact congrArg Fin.succ (Fin.castLE_injective hk hab)
      have hg_eq : g = fun m ↦ B (f m) := by
        ext m i; refine Fin.cases ?_ (fun k ↦ ?_) m
        · simp [g, f, w]
        · simp only [g, f, Fin.cases_succ]; rw [hExt k]
      rw [hg_eq]; exact hB.comp f hf_inj
    let eIns : Fin (J.card + 1) ≃ (insert (φ w) J : Finset (InteractionVec q n)) :=
      { toFun := fun m ↦ Fin.cases ⟨φ w, Finset.mem_insert_self _ _⟩
          (fun k ↦ ⟨(eJ k : InteractionVec q n), Finset.mem_insert_of_mem (eJ k).2⟩) m
        invFun := fun y ↦ if h : y.1 = φ w then 0
          else (eJ.symm ⟨y.1, (Finset.mem_insert.mp y.2).resolve_left h⟩).succ
        left_inv := fun m ↦ by
          refine Fin.cases ?_ (fun k ↦ ?_) m
          · simp
          · have hne : (eJ k : InteractionVec q n) ≠ φ w := fun heq ↦ hφw_not (heq ▸ (eJ k).2)
            simp [hne]
        right_inv := fun y ↦ by
          by_cases h : y.1 = φ w
          · simp only [h, ↓reduceDIte]; exact Subtype.ext h.symm
          · simp only [h, ↓reduceDIte]; exact Subtype.ext (by simp) }
    have hsum_pre : ∑ m : Fin (J.card + 1), c (eIns m) • g m = 0 := by
      apply hφ_inj
      rw [map_sum, map_zero]
      have hcongr : (∑ m : Fin (J.card + 1), φ (c (eIns m) • g m)) =
          ∑ m : Fin (J.card + 1), c (eIns m) • (eIns m : InteractionVec q n) := by
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [map_smul]
        refine Fin.cases (by rfl) (fun k ↦ by dsimp [g, eIns, v]; rw [hpre (eJ k)]) m
      rw [hcongr, Equiv.sum_comp eIns (fun y ↦ c y • (y : InteractionVec q n)), hc]
    have hc0 := Fintype.linearIndependent_iff.mp hg_li (fun m ↦ c (eIns m)) hsum_pre (eIns.symm x)
    simpa using hc0
  refine ⟨hcard, ?_⟩
  have hB' : LinearIndependent (ZMod q) (fun j : Fin r ↦ v (Fin.cast hcard.symm j)) :=
    hv_li.comp (Fin.cast hcard.symm) (Fin.cast_injective _)
  have htop := span_eq_top_of_linearIndependent_fin hB'
  apply le_antisymm
  · rw [Submodule.span_le]; exact hJsub
  · rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    have hmemTop : Pi.single j (1 : ZMod q) ∈
        Submodule.span (ZMod q) (Set.range (fun i : Fin r ↦ v (Fin.cast hcard.symm i))) := by
      rw [htop]; exact Submodule.mem_top
    rw [Finsupp.mem_span_range_iff_exists_finsupp] at hmemTop
    rcases hmemTop with ⟨d, hd⟩
    rw [Finsupp.sum_fintype d (fun i a ↦ a • v (Fin.cast hcard.symm i))
      (fun _ ↦ zero_smul _ _)] at hd
    have hsum : (∑ i : Fin r, d i • (eJ (Fin.cast hcard.symm i) : InteractionVec q n)) = I j := by
      have hφ := congrArg φ hd
      rw [map_sum] at hφ
      have hcongr :
          (∑ i : Fin r, φ (d i • v (Fin.cast hcard.symm i))) =
            ∑ i : Fin r, d i • (eJ (Fin.cast hcard.symm i) : InteractionVec q n) :=
        Finset.sum_congr rfl fun i _ ↦ by
          rw [map_smul]; dsimp [v]; rw [hpre (eJ (Fin.cast hcard.symm i))]
      rw [← hcongr, hφ]
      change (∑ k : Fin r, (Pi.single j (1 : ZMod q) : Fin r → ZMod q) k • I k) = I j
      rw [Finset.sum_eq_single j (fun k _ hk ↦ by simp [Pi.single_eq_of_ne hk])
        (fun hj ↦ absurd (Finset.mem_univ j) hj)]
      simp
    rw [← hsum]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ (d i)
      (Submodule.subset_span (eJ (Fin.cast hcard.symm i)).2)

/-!
### Counting independent $r$-tuples $\mathcal{N}_q(n, r)$
(Appendix D.3 / Eq. `eq:Nb_MCM:inClass`)
-/

/-- Exact number $\mathcal{N}_q(n, r)$ of ordered $r$-tuples of linearly independent operators in
$(\mathbb{Z}/q\mathbb{Z})^n$ for $q = \prod_k p_k^{m_k}$:
$\mathcal{N}_q(n, r) = \prod_k p_k^{(m_k - 1)nr} \prod_{i=0}^{r-1} (p_k^n - p_k^i)$.
When $r = n$, this specializes to `numGaugeTransformsFormula q n`. -/
def numIndepOpTuples (q n r : ℕ) : ℕ :=
  ∏ p ∈ q.primeFactors,
    p ^ ((q.factorization p - 1) * n * r) * ∏ i ∈ Finset.range r, (p ^ n - p ^ i)

theorem numIndepOpTuples_def (q n r : ℕ) :
    numIndepOpTuples q n r =
      ∏ p ∈ q.primeFactors,
        p ^ ((q.factorization p - 1) * n * r) * ∏ i ∈ Finset.range r, (p ^ n - p ^ i) := by rfl

/-- When $r = n$, `numIndepOpTuples q n n` recovers `numGaugeTransformsFormula q n`. -/
theorem numIndepOpTuples_self (q n : ℕ) :
    numIndepOpTuples q n n = numGaugeTransformsFormula q n := by
  rw [numIndepOpTuples_def, numGaugeTransformsFormula_def]
  refine Finset.prod_congr rfl fun p _ ↦ ?_
  rw [mul_assoc, sq]

/-- For prime $q$, $\mathcal{N}_q(n, r) = \prod_{i=0}^{r-1} (q^n - q^i)$. -/
theorem numIndepOpTuples_prime {q : ℕ} (hq : Nat.Prime q) (n r : ℕ) :
    numIndepOpTuples q n r = ∏ i ∈ Finset.range r, (q ^ n - q ^ i) := by
  unfold numIndepOpTuples
  rw [hq.primeFactors, Finset.prod_singleton, hq.factorization_self]; simp

private theorem zmod_pow_split_equiv_val {p m : ℕ} [NeZero p] (hm : 0 < m) :
    ∃ e : ZMod (p ^ m) ≃ ZMod p × ZMod (p ^ (m - 1)),
      ∀ x : ZMod (p ^ m), (e x).1 = ZMod.castHom (dvd_pow_self p hm.ne') (ZMod p) x := by
  let _ : NeZero (p ^ m) := ⟨pow_ne_zero m (NeZero.ne p)⟩
  let _ : NeZero (p ^ (m - 1)) := ⟨pow_ne_zero (m - 1) (NeZero.ne p)⟩
  let e : ZMod (p ^ m) ≃ ZMod p × ZMod (p ^ (m - 1)) :=
    { toFun := fun x ↦
        (ZMod.castHom (dvd_pow_self p hm.ne') (ZMod p) x, ((x.val / p : ℕ) : ZMod (p ^ (m - 1))))
      invFun := fun y ↦ ((y.1.val + p * y.2.val : ℕ) : ZMod (p ^ m))
      left_inv := fun x ↦ by
        have hpow : p ^ m = p * p ^ (m - 1) := by
          conv_lhs => rw [← Nat.sub_add_cancel hm, pow_succ']
        have hval1 : (ZMod.castHom (dvd_pow_self p hm.ne') (ZMod p) x).val = x.val % p := by
          rw [← ZMod.natCast_zmod_val x, zmod_castHom_natCast hm, ZMod.val_natCast,
            ZMod.natCast_zmod_val]
        have hdiv_lt : x.val / p < p ^ (m - 1) :=
          Nat.div_lt_of_lt_mul (by rw [← hpow]; exact ZMod.val_lt x)
        have hval2 : (((x.val / p : ℕ) : ZMod (p ^ (m - 1)))).val = x.val / p :=
          ZMod.val_natCast_of_lt hdiv_lt
        change (((ZMod.castHom (dvd_pow_self p hm.ne') (ZMod p) x).val +
          p * (((x.val / p : ℕ) : ZMod (p ^ (m - 1)))).val : ℕ) : ZMod (p ^ m)) = x
        rw [hval1, hval2, Nat.mod_add_div, ZMod.natCast_zmod_val]
      right_inv := fun y ↦ by
        have hp_pos : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
        have hpow : p ^ m = p * p ^ (m - 1) := by
          conv_lhs => rw [← Nat.sub_add_cancel hm, pow_succ']
        have hy1 : y.1.val < p := ZMod.val_lt y.1
        have hy2 : y.2.val + 1 ≤ p ^ (m - 1) := ZMod.val_lt y.2
        have hlt : y.1.val + p * y.2.val < p ^ m := by
          calc y.1.val + p * y.2.val < p + p * y.2.val := Nat.add_lt_add_right hy1 _
            _ = p * (y.2.val + 1) := by ring
            _ ≤ p * p ^ (m - 1) := Nat.mul_le_mul_left p hy2
            _ = p ^ m := hpow.symm
        have hval : (((y.1.val + p * y.2.val : ℕ) : ZMod (p ^ m))).val = y.1.val + p * y.2.val :=
          ZMod.val_natCast_of_lt hlt
        ext
        · change ZMod.castHom (dvd_pow_self p hm.ne') (ZMod p)
            ((y.1.val + p * y.2.val : ℕ) : ZMod (p ^ m)) = y.1
          rw [zmod_castHom_natCast hm]; push_cast
          rw [ZMod.natCast_self, zero_mul, add_zero, ZMod.natCast_zmod_val]
        · change (((((y.1.val + p * y.2.val : ℕ) : ZMod (p ^ m))).val / p : ℕ) :
            ZMod (p ^ (m - 1))) = y.2
          rw [hval, Nat.add_mul_div_left _ _ hp_pos, Nat.div_eq_zero_iff.mpr (Or.inr hy1),
            zero_add, ZMod.natCast_zmod_val] }
  exact ⟨e, fun _ ↦ rfl⟩

/-- Exact count of ordered $r$-tuples of linearly independent vectors in
$(\mathbb{Z}/p^m\mathbb{Z})^n$ for $p$ prime and $m \ge 1$. -/
theorem card_linearIndependent_prime_pow {p m : ℕ} (hp : Nat.Prime p) (hm : 0 < m) (n r : ℕ) :
    Nat.card {s : Fin r → InteractionVec (p ^ m) n // LinearIndependent (ZMod (p ^ m)) s} =
      p ^ ((m - 1) * n * r) * ∏ i ∈ Finset.range r, (p ^ n - p ^ i) := by
  classical
  let _ : Fact (Nat.Prime p) := ⟨hp⟩
  let _ : NeZero p := ⟨hp.ne_zero⟩
  let _ : NeZero (p ^ (m - 1)) := ⟨pow_ne_zero (m - 1) hp.ne_zero⟩
  rcases zmod_pow_split_equiv_val (p := p) hm with ⟨eZ, heZ⟩
  let equivTuple :
      {s : Fin r → InteractionVec (p ^ m) n // LinearIndependent (ZMod (p ^ m)) s} ≃
        {s₀ : Fin r → InteractionVec p n // LinearIndependent (ZMod p) s₀} ×
          (Fin r → InteractionVec (p ^ (m - 1)) n) :=
    { toFun := fun s ↦
        (⟨fun j i ↦ ZMod.castHom (dvd_pow_self p hm.ne') (ZMod p) (s.1 j i),
          (linearIndependent_zmod_pow_iff hp hm s.1).mp s.2⟩,
         fun j i ↦ (eZ (s.1 j i)).2)
      invFun := fun P ↦
        ⟨fun j i ↦ eZ.symm (P.1.1 j i, P.2 j i), by
          rw [linearIndependent_zmod_pow_iff hp hm]
          have hEq : (fun j i ↦ ZMod.castHom (dvd_pow_self p hm.ne') (ZMod p)
              (eZ.symm (P.1.1 j i, P.2 j i))) = P.1.1 := by
            ext j i; rw [← heZ]; exact congrArg Prod.fst (eZ.apply_symm_apply (P.1.1 j i, P.2 j i))
          rw [hEq]; exact P.1.2⟩
      left_inv := fun s ↦ Subtype.ext <| funext fun j ↦ funext fun i ↦ by
        change eZ.symm (ZMod.castHom (dvd_pow_self p hm.ne') (ZMod p) (s.1 j i),
          (eZ (s.1 j i)).2) = s.1 j i
        rw [← heZ (s.1 j i)]
        exact eZ.symm_apply_apply (s.1 j i)
      right_inv := fun P ↦ Prod.ext
        (Subtype.ext <| funext fun j ↦ funext fun i ↦ by
          change ZMod.castHom (dvd_pow_self p hm.ne') (ZMod p)
            (eZ.symm (P.1.1 j i, P.2 j i)) = P.1.1 j i
          rw [← heZ]; exact congrArg Prod.fst (eZ.apply_symm_apply (P.1.1 j i, P.2 j i)))
        (funext fun j ↦ funext fun i ↦
          congrArg Prod.snd (eZ.apply_symm_apply (P.1.1 j i, P.2 j i))) }
  rw [Nat.card_congr equivTuple, Nat.card_prod, mul_comm]
  congr 1
  · simp [ZMod.card, ← pow_mul, mul_comm, mul_left_comm]
  · by_cases hr : r ≤ n
    · have hfin : r ≤ Module.finrank (ZMod p) (InteractionVec p n) := by
        simpa [Module.finrank_fin_fun] using hr
      rw [card_linearIndependent hfin, ZMod.card, Module.finrank_fin_fun]
      exact Fin.prod_univ_eq_prod_range (fun i ↦ p ^ n - p ^ i) r
    · have hgt : n < r := Nat.lt_of_not_le hr
      have : IsEmpty {s₀ : Fin r → InteractionVec p n // LinearIndependent (ZMod p) s₀} :=
        ⟨fun s₀ ↦ by
          have hle := s₀.2.fintype_card_le_finrank
          simp only [Fintype.card_fin, Module.finrank_fin_fun] at hle
          omega⟩
      rw [Nat.card_eq_fintype_card, Fintype.card_eq_zero, Eq.comm]
      exact Finset.prod_eq_zero (Finset.mem_range.mpr hgt) (by simp)

/-- Exact counting formula for the number of ordered $r$-tuples of linearly independent spin
operators in $(\mathbb{Z}/q\mathbb{Z})^n$ for every $q \ge 1$ and $n, r \ge 0$ (corrected
exponent $(m_k - 1)nr$ in Appendix D.3 / Eq. `eq:Nb_MCM:inClass`). -/
theorem card_linearIndependent_eq_numIndepOpTuples (q n r : ℕ) [NeZero q] :
    Nat.card {s : Fin r → InteractionVec q n // LinearIndependent (ZMod q) s} =
      numIndepOpTuples q n r := by
  classical
  have hmult : ∀ a b : ℕ, a.Coprime b →
      Nat.card {s : Fin r → InteractionVec (a * b) n // LinearIndependent (ZMod (a * b)) s} =
        Nat.card {s : Fin r → InteractionVec a n // LinearIndependent (ZMod a) s} *
          Nat.card {s : Fin r → InteractionVec b n // LinearIndependent (ZMod b) s} := by
    intro a b hab
    let eZ := ZMod.chineseRemainder hab
    let eqv :
        {s : Fin r → InteractionVec (a * b) n // LinearIndependent (ZMod (a * b)) s} ≃
          {s : Fin r → InteractionVec a n // LinearIndependent (ZMod a) s} ×
            {s : Fin r → InteractionVec b n // LinearIndependent (ZMod b) s} :=
      { toFun := fun s ↦
          (⟨fun j i ↦ (eZ (s.1 j i)).1, ((linearIndependent_zmod_mul_iff hab s.1).mp s.2).1⟩,
           ⟨fun j i ↦ (eZ (s.1 j i)).2, ((linearIndependent_zmod_mul_iff hab s.1).mp s.2).2⟩)
        invFun := fun P ↦
          ⟨fun j i ↦ eZ.symm (P.1.1 j i, P.2.1 j i), by
            rw [linearIndependent_zmod_mul_iff hab]
            exact ⟨by simpa [eZ] using P.1.2, by simpa [eZ] using P.2.2⟩⟩
        left_inv := fun s ↦ Subtype.ext <| funext fun j ↦ funext fun i ↦ eZ.symm_apply_apply _
        right_inv := fun P ↦ Prod.ext
          (Subtype.ext <| funext fun j ↦ funext fun i ↦ congrArg Prod.fst (eZ.apply_symm_apply _))
          (Subtype.ext <| funext fun j ↦ funext fun i ↦ congrArg Prod.snd (eZ.apply_symm_apply _)) }
    rw [Nat.card_congr eqv, Nat.card_prod]
  have hone :
      Nat.card {s : Fin r → InteractionVec 1 n // LinearIndependent (ZMod 1) s} = 1 := by
    have _ : Subsingleton {s : Fin r → InteractionVec 1 n // LinearIndependent (ZMod 1) s} :=
      ⟨fun x y ↦ Subtype.ext <| funext fun j ↦ funext fun i ↦ Subsingleton.elim _ _⟩
    have _ : Unique {s : Fin r → InteractionVec 1 n // LinearIndependent (ZMod 1) s} :=
      uniqueOfSubsingleton ⟨fun _ _ ↦ 0, Fintype.linearIndependent_iff.mpr
        fun c _ j ↦ Subsingleton.elim (c j) 0⟩
    exact Nat.card_unique
  rw [Nat.multiplicative_factorization
    (fun m ↦ Nat.card {s : Fin r → InteractionVec m n // LinearIndependent (ZMod m) s})
    hmult hone (NeZero.ne q)]
  unfold numIndepOpTuples
  rw [Finsupp.prod, Nat.support_factorization]
  refine Finset.prod_congr rfl fun p hp ↦ ?_
  have hprime : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
  have hpos : 0 < q.factorization p :=
    hprime.factorization_pos_of_dvd (NeZero.ne q) (Nat.dvd_of_mem_primeFactors hp)
  exact card_linearIndependent_prime_pow hprime hpos n r

/-- Counterexample witnessing Erratum #4 in Section 5.2 (`eq:Nb_MCM:inClass`) and Appendix D.3:
for $q = 4, n = 2, r = 1$, the paper's printed formula with exponent $(m_k - 1)n^2$ evaluates to
$48 > 16 = |(\mathbb{Z}/4\mathbb{Z})^2|$, whereas the exact number of linearly independent vectors
is $\mathcal{N}_4(2, 1) = 12$. -/
theorem numIndepOpTuples_paper_counterexample :
    Nat.card {s : Fin 1 → InteractionVec 4 2 // LinearIndependent (ZMod 4) s} = 12 ∧
      numIndepOpTuples 4 2 1 = 12 ∧
      (∏ p ∈ (4 : ℕ).primeFactors,
        p ^ (((4 : ℕ).factorization p - 1) * 2 ^ 2) *
          ∏ i ∈ Finset.range 1, (p ^ 2 - p ^ i)) = 48 ∧
      (16 : ℕ) < 48 := by
  have hcard : Nat.card {s : Fin 1 → InteractionVec 4 2 // LinearIndependent (ZMod 4) s} = 12 := by
    have h4 := card_linearIndependent_prime_pow Nat.prime_two (by decide : 0 < 2) 2 1
    simpa using h4
  have hnum : numIndepOpTuples 4 2 1 = 12 := by
    rw [← card_linearIndependent_eq_numIndepOpTuples 4 2 1, hcard]
  have hpaper : (∏ p ∈ (4 : ℕ).primeFactors,
      p ^ (((4 : ℕ).factorization p - 1) * 2 ^ 2) *
        ∏ i ∈ Finset.range 1, (p ^ 2 - p ^ i)) = 48 := by
    have hpf : (4 : ℕ).primeFactors = {2} := by
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num, Nat.primeFactors_pow _ (by decide),
        Nat.prime_two.primeFactors]
    have hfac : (4 : ℕ).factorization 2 = 2 := by
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num, Nat.Prime.factorization_pow Nat.prime_two,
        Finsupp.single_eq_same]
    rw [hpf, Finset.prod_singleton, hfac]
    norm_num
  exact ⟨hcard, hnum, hpaper, by decide⟩

end Papers.arxiv_2606_03429
