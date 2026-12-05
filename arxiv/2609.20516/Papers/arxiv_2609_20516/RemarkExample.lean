module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arthur Fernandes, Claudio Qureshi, Lucas
   Reis, Sávio Ribas, "On a class of combinatorial group invariants", arXiv:2609.20516,
   https://arxiv.org/abs/2609.20516v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_20516.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Group.Hom.End
import Mathlib.Algebra.Group.Hom.Instances
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.PGroup
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Infinite Family for `P₅ < P₆` (Remark `rem:example`)

Formalizes Remark `rem:example` (`paper-FQRR-final.tex:476-478`): for every odd prime $p$, the
finite $p$-groups of order $p^{p+1}$ and exponent $p^2$,
* $\mathbb{A}_p = \mathbb{Z}_{p^2}^2 \times \mathbb{Z}_p^{p-3}$, and
* $\mathbb{B}_p = \langle a_1, \dots, a_{p-1}, b \mid a_1^{p^2} = 1,\, a_i^p = 1\ (2 \le i < p),\,
  b^p = a_1^p,\, [a_i, a_j] = 1,\, b^{-1} a_i b = a_i a_{i+1}\ (1 \le i < p-1),\,
  b^{-1} a_{p-1} b = a_{p-1} a_1^{-p} \rangle$,

satisfy $\mathcal{O}(\mathbb{A}_p) = \mathcal{O}(\mathbb{B}_p)$ (`Rel₆`), yet $\mathbb{A}_p$ has
$p^2$ $p$-th powers while $\mathbb{B}_p$ has only $p$ $p$-th powers, whence
$\Gamma_p(\mathbb{A}_p) \not\cong \Gamma_p(\mathbb{B}_p)$ and
$\mathbb{A}_p \not\sim_5 \mathbb{B}_p$.
-/

public section

namespace Papers.arxiv_2609_20516

/-! ### 1. The Abelian Family $\mathbb{A}_p$ -/

/-- The abelian group $\mathbb{A}_p = \mathbb{Z}_{p^2}^2 \times \mathbb{Z}_p^{p-3}$ of Remark
`rem:example` (`paper-FQRR-final.tex:477`). -/
abbrev FamilyA (p : ℕ) :=
  Multiplicative (ZMod (p ^ 2) × ZMod (p ^ 2) × (Fin (p - 3) → ZMod p))

/-! ### 2. The Non-Abelian Cyclic-Extension Family $\mathbb{B}_p$ -/

/-- The abelian normal subgroup $N_p = \mathbb{Z}_{p^2} \times \mathbb{Z}_p^{p-2}$ of
$\mathbb{B}_p$, written additively. -/
abbrev FamilyBN (p : ℕ) := ZMod (p ^ 2) × (Fin (p - 2) → ZMod p)

private lemma zmod_sq_p_sq_eq_zero (p : ℕ) : ((p : ZMod (p ^ 2)) ^ 2) = 0 := by
  rw [← Nat.cast_pow, ZMod.natCast_self]

/-- The additive homomorphism `z ↦ p · z.val` from `ZMod p` into `ZMod (p ^ 2)`. -/
def mulPToZModSq (p : ℕ) : ZMod p →+ ZMod (p ^ 2) where
  toFun z := (p : ZMod (p ^ 2)) * (z.val : ZMod (p ^ 2))
  map_zero' := by simp
  map_add' x y := by
    rcases eq_or_ne p 0 with rfl | hp0
    · simp
    · have : NeZero p := ⟨hp0⟩
      rw [ZMod.val_add]
      have hdiv : (x.val + y.val) % p + p * ((x.val + y.val) / p) = x.val + y.val :=
        Nat.mod_add_div (x.val + y.val) p
      have h1 : p * ((x.val + y.val) % p) + p ^ 2 * ((x.val + y.val) / p) =
          p * (x.val + y.val) := by
        calc
          p * ((x.val + y.val) % p) + p ^ 2 * ((x.val + y.val) / p)
              = p * ((x.val + y.val) % p + p * ((x.val + y.val) / p)) := by ring
          _ = p * (x.val + y.val) := by rw [hdiv]
      have h2 := congrArg (fun n : ℕ ↦ (n : ZMod (p ^ 2))) h1
      push_cast at h2
      rw [zmod_sq_p_sq_eq_zero p, zero_mul, add_zero] at h2
      simpa [mul_add] using h2

private lemma mulPToZModSq_cast (p : ℕ) (x : ZMod (p ^ 2)) :
    mulPToZModSq p (ZMod.castHom (dvd_pow_self p (by norm_num : 2 ≠ 0)) (ZMod p) x) =
      (p : ZMod (p ^ 2)) * x := by
  rcases eq_or_ne p 0 with rfl | hp0
  · simp [mulPToZModSq]
  · have : NeZero p := ⟨hp0⟩
    have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp0⟩
    simp only [mulPToZModSq, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    have hval : (ZMod.castHom (dvd_pow_self p (by norm_num : 2 ≠ 0)) (ZMod p) x).val =
        x.val % p := by
      have hcast : ZMod.castHom (dvd_pow_self p (by norm_num : 2 ≠ 0)) (ZMod p) x =
          (x.val : ZMod p) := by
        conv_lhs => rw [← ZMod.natCast_zmod_val x]
        simp
      rw [hcast, ZMod.val_natCast]
    rw [hval]
    have h1 : p * (x.val % p) + p ^ 2 * (x.val / p) = p * x.val := by
      calc
        p * (x.val % p) + p ^ 2 * (x.val / p) = p * (x.val % p + p * (x.val / p)) := by ring
        _ = p * x.val := by rw [Nat.mod_add_div]
    have h2 := congrArg (fun n : ℕ ↦ (n : ZMod (p ^ 2))) h1
    push_cast at h2
    rw [zmod_sq_p_sq_eq_zero p, zero_mul, add_zero, ZMod.natCast_zmod_val] at h2
    exact h2

private lemma mulPToZModSq_nsmul (p : ℕ) (m : ℕ) (z : ZMod p) :
    m • mulPToZModSq p z = mulPToZModSq p (m • z) :=
  (map_nsmul (mulPToZModSq p) m z).symm

/-- The nilpotent shift endomorphism `T = φ - id` on $N_p = \mathbb{Z}_{p^2} \times
\mathbb{Z}_p^{p-2}$ for $p \ge 3$. -/
def shiftEnd (p : ℕ) (hp : 3 ≤ p) : AddMonoid.End (FamilyBN p) where
  toFun v :=
    ( - mulPToZModSq p (v.2 ⟨p - 3, by omega⟩),
      fun i ↦ if h : i.1 = 0 then
        ZMod.castHom (dvd_pow_self p (by norm_num : 2 ≠ 0)) (ZMod p) v.1
      else
        v.2 ⟨i.1 - 1, by omega⟩ )
  map_zero' := by
    ext
    · simp
    · simp
  map_add' u v := by
    ext
    · simp [add_comm]
    · rename_i i
      by_cases h : i.1 = 0
      · simp [h]
      · simp [h]

private lemma end_pow_succ_apply {M : Type*} [AddCommMonoid M] (f : AddMonoid.End M) (k : ℕ)
    (v : M) : (f ^ (k + 1)) v = f ((f ^ k) v) := by
  rw [pow_succ']
  rfl

private lemma end_sum_apply {M : Type*} [AddCommMonoid M] {ι : Type*} (s : Finset ι)
    (f : ι → AddMonoid.End M) (v : M) : (∑ i ∈ s, f i) v = ∑ i ∈ s, f i v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    change (f a) v + (∑ x ∈ s, f x) v = _
    rw [ih]

private lemma shiftEnd_iter_snd {p : ℕ} (hp : 3 ≤ p) (k : ℕ) (v : FamilyBN p)
    (i : Fin (p - 2)) :
    ((shiftEnd p hp ^ k) v).2 i =
      if h1 : k ≤ i.1 then v.2 ⟨i.1 - k, by omega⟩
      else if k = i.1 + 1 then
        ZMod.castHom (dvd_pow_self p (by norm_num : 2 ≠ 0)) (ZMod p) v.1
      else 0 := by
  induction k generalizing v i with
  | zero =>
    simp
  | succ k ih =>
    rw [end_pow_succ_apply]
    change (if h : i.1 = 0 then
      ZMod.castHom (dvd_pow_self p (by norm_num : 2 ≠ 0)) (ZMod p) (((shiftEnd p hp ^ k) v).1)
    else
      (((shiftEnd p hp ^ k) v).2 ⟨i.1 - 1, by omega⟩)) = _
    by_cases hi0 : i.1 = 0
    · simp only [hi0, ↓reduceDIte]
      cases k with
      | zero =>
        simp
      | succ m =>
        rw [end_pow_succ_apply]
        change ZMod.castHom _ (ZMod p) (- mulPToZModSq p (((shiftEnd p hp ^ m) v).2 _)) = _
        have hzero : ZMod.castHom (dvd_pow_self p (by norm_num : 2 ≠ 0)) (ZMod p)
            (- mulPToZModSq p (((shiftEnd p hp ^ m) v).2 ⟨p - 3, by omega⟩)) = 0 := by
          rw [map_neg]
          simp only [mulPToZModSq, AddMonoidHom.coe_mk, ZeroHom.coe_mk, map_mul, map_natCast,
            ZMod.natCast_self, zero_mul, neg_zero]
        rw [hzero]
        split_ifs <;> [omega; omega; rfl]
    · simp only [hi0, ↓reduceDIte]
      rw [ih v ⟨i.1 - 1, by omega⟩]
      by_cases h1 : k + 1 ≤ i.1
      · have h1' : k ≤ i.1 - 1 := by omega
        simp only [h1, h1', ↓reduceDIte]
        apply congrArg v.2
        apply Fin.ext; dsimp only; omega
      · have h1' : ¬ (k ≤ i.1 - 1) := by omega
        simp only [h1, h1', ↓reduceDIte]
        by_cases h2 : k + 1 = i.1 + 1
        · have h2' : k = i.1 - 1 + 1 := by omega
          simp only [h2, ↓reduceIte]
          simp only [h2', ↓reduceIte]
        · have h2' : ¬ (k = i.1 - 1 + 1) := by omega
          simp only [h2, ↓reduceIte]
          simp only [h2', ↓reduceIte]

private lemma shiftEnd_iter_fst {p : ℕ} (hp : 3 ≤ p) (k : ℕ) (hk : 1 ≤ k) (v : FamilyBN p) :
    ((shiftEnd p hp ^ k) v).1 =
      if h1 : k ≤ p - 2 then - mulPToZModSq p (v.2 ⟨p - 2 - k, by omega⟩)
      else if k = p - 1 then - ((p : ZMod (p ^ 2)) * v.1)
      else 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rw [end_pow_succ_apply]
  change - mulPToZModSq p (((shiftEnd p hp ^ m) v).2 ⟨p - 3, by omega⟩) = _
  rw [shiftEnd_iter_snd hp m v ⟨p - 3, by omega⟩]
  by_cases h1 : m + 1 ≤ p - 2
  · have h1' : m ≤ p - 3 := by omega
    simp only [Nat.succ_eq_add_one, h1, h1', ↓reduceDIte]
    congr 2; apply congrArg v.2; apply Fin.ext; dsimp only; omega
  · have h1' : ¬ (m ≤ p - 3) := by omega
    simp only [Nat.succ_eq_add_one, h1, h1', ↓reduceDIte]
    by_cases h2 : m + 1 = p - 1
    · have h2' : m = p - 3 + 1 := by omega
      simp only [h2, ↓reduceIte]
      simp only [h2', ↓reduceIte, mulPToZModSq_cast]
    · have h2' : ¬ (m = p - 3 + 1) := by omega
      simp only [h2, ↓reduceIte]
      simp only [h2', ↓reduceIte, map_zero, neg_zero]

private lemma shiftEnd_pow_p_eq_zero {p : ℕ} (hp : 3 ≤ p) (v : FamilyBN p) :
    (shiftEnd p hp ^ p) v = 0 := by
  ext
  · rw [shiftEnd_iter_fst hp p (by omega)]
    have h1 : ¬ (p ≤ p - 2) := by omega
    have h2 : ¬ (p = p - 1) := by omega
    simp [h1, h2]
  · rename_i i
    rw [shiftEnd_iter_snd hp p v i]
    have h1 : ¬ (p ≤ i.1) := by omega
    have h2 : ¬ (p = i.1 + 1) := by omega
    simp [h1, h2]

private lemma p_nsmul_shiftEnd_iter {p : ℕ} (hp : 3 ≤ p) (k : ℕ) (hk : 1 ≤ k) (v : FamilyBN p) :
    p • ((shiftEnd p hp ^ k) v) = 0 := by
  ext
  · change p • ((shiftEnd p hp ^ k) v).1 = 0
    rw [shiftEnd_iter_fst hp k hk v]
    split_ifs
    · rw [smul_neg, mulPToZModSq_nsmul]
      have hz : p • v.2 ⟨p - 2 - k, by omega⟩ = 0 := by
        simp [nsmul_eq_mul]
      rw [hz, map_zero, neg_zero]
    · rw [smul_neg, nsmul_eq_mul, ← mul_assoc]
      have hp2 : (p : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) = 0 := by
        rw [← sq, zmod_sq_p_sq_eq_zero]
      rw [hp2, zero_mul, neg_zero]
    · simp
  · rename_i i
    change p • ((shiftEnd p hp ^ k) v).2 i = 0
    simp [nsmul_eq_mul]

/-- The automorphism $\varphi = \mathrm{id} + T$ of $N_p$ describing conjugation by $b$ in
$\mathbb{B}_p$. -/
def phiEnd (p : ℕ) (hp : 3 ≤ p) : AddMonoid.End (FamilyBN p) :=
  1 + shiftEnd p hp

private lemma phiEnd_pow_apply {p : ℕ} (hp : 3 ≤ p) (n : ℕ) (v : FamilyBN p) :
    (phiEnd p hp ^ n) v = ∑ k ∈ Finset.range (n + 1), (n.choose k) • ((shiftEnd p hp ^ k) v) := by
  have hcomm : Commute (1 : AddMonoid.End (FamilyBN p)) (shiftEnd p hp) := Commute.one_left _
  change ((1 + shiftEnd p hp) ^ n) v = _
  rw [add_comm, hcomm.symm.add_pow, end_sum_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [one_pow, mul_one]
  change (shiftEnd p hp ^ k) ((n.choose k : AddMonoid.End (FamilyBN p)) v) = _
  rw [AddMonoid.End.natCast_apply, map_nsmul]

private lemma sum_range_split_zero {M : Type*} [AddCommMonoid M] (n : ℕ) (hn : 1 ≤ n)
    (f : ℕ → M) :
    ∑ k ∈ Finset.range n, f k = (∑ k ∈ Finset.range (n - 1), f (k + 1)) + f 0 := by
  have hn' : n = (n - 1) + 1 := by omega
  conv_lhs => rw [hn', Finset.sum_range_succ']

private lemma phiEnd_pow_p {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (v : FamilyBN p) :
    (phiEnd p hp3 ^ p) v = v := by
  rw [phiEnd_pow_apply hp3 p v, Finset.sum_range_succ, Nat.choose_self, one_nsmul,
    shiftEnd_pow_p_eq_zero hp3 v, add_zero, sum_range_split_zero p hp.pos]
  simp only [Nat.choose_zero_right, one_nsmul, pow_zero, AddMonoid.End.one_apply]
  have hzero : ∑ k ∈ Finset.range (p - 1),
      (p.choose (k + 1)) • ((shiftEnd p hp3 ^ (k + 1)) v) = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hklt : k + 1 < p := by
      have := Finset.mem_range.mp hk
      omega
    rcases hp.dvd_choose_self (Nat.succ_ne_zero k) hklt with ⟨q, hq⟩
    rw [hq, mul_nsmul, p_nsmul_shiftEnd_iter hp3 (k + 1) (by omega) v, smul_zero]
  rw [hzero, zero_add]

/-- The central element $p a_1 \in N_p$, which equals $b^p$ in $\mathbb{B}_p$. -/
def pa1 (p : ℕ) : FamilyBN p := ((p : ZMod (p ^ 2)), 0)

private lemma phiEnd_pa1 {p : ℕ} (hp3 : 3 ≤ p) : phiEnd p hp3 (pa1 p) = pa1 p := by
  ext
  · change (p : ZMod (p ^ 2)) + (- mulPToZModSq p 0) = (p : ZMod (p ^ 2))
    simp
  · rename_i i
    change (0 : ZMod p) + (if h : i.1 = 0 then
      ZMod.castHom (dvd_pow_self p (by norm_num : 2 ≠ 0)) (ZMod p) (p : ZMod (p ^ 2))
    else 0) = 0
    split_ifs
    · simp
    · simp

private lemma phiEnd_pow_pa1 {p : ℕ} (hp3 : 3 ≤ p) (k : ℕ) :
    (phiEnd p hp3 ^ k) (pa1 p) = pa1 p := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [end_pow_succ_apply, ih, phiEnd_pa1 hp3]

private lemma phiEnd_pow_mod {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (n : ℕ) (v : FamilyBN p) :
    (phiEnd p hp3 ^ (n % p)) v = (phiEnd p hp3 ^ n) v := by
  conv_rhs => rw [← Nat.mod_add_div n p, pow_add, pow_mul]
  change (phiEnd p hp3 ^ (n % p)) v =
    (phiEnd p hp3 ^ (n % p)) (((phiEnd p hp3 ^ p) ^ (n / p)) v)
  congr 1
  symm
  generalize n / p = q
  induction q with
  | zero => rfl
  | succ q ih =>
    rw [end_pow_succ_apply, ih, phiEnd_pow_p hp hp3 v]

/-- The non-abelian $p$-group $\mathbb{B}_p$ of order $p^{p+1}$ from Remark `rem:example`
(`paper-FQRR-final.tex:477`), realized as the cyclic extension of $N_p = \mathbb{Z}_{p^2} \times
\mathbb{Z}_p^{p-2}$ by $\mathbb{Z}/p\mathbb{Z}$ with conjugation $\varphi$ and $b^p = p a_1$. -/
@[ext]
structure FamilyB (p : ℕ) (hp : p.Prime) (hp3 : 3 ≤ p) where
  /-- The normal-subgroup coordinate in $N_p = \mathbb{Z}_{p^2} \times \mathbb{Z}_p^{p-2}$. -/
  n : FamilyBN p
  /-- The cyclic-extension coordinate in $\mathrm{Fin}\, p$. -/
  k : Fin p

namespace FamilyB

variable {p : ℕ} {hp : p.Prime} {hp3 : 3 ≤ p}

/-- The 2-cocycle value `⌊(a + b) / p⌋ • pa1 p` for the cyclic extension $\mathbb{B}_p$. -/
def cocycle (a b : Fin p) : FamilyBN p :=
  ((a.1 + b.1) / p) • pa1 p

private lemma cocycle_zero_left (b : Fin p) : cocycle ⟨0, hp.pos⟩ b = 0 := by
  simp [cocycle, Nat.div_eq_of_lt b.2]

private lemma cocycle_zero_right (a : Fin p) : cocycle a ⟨0, hp.pos⟩ = 0 := by
  simp [cocycle, Nat.div_eq_of_lt a.2]

private lemma phiEnd_pow_cocycle (m : ℕ) (a b : Fin p) :
    (phiEnd p hp3 ^ m) (cocycle a b) = cocycle a b := by
  simp only [cocycle, map_nsmul, phiEnd_pow_pa1 hp3 m]

private lemma cocycle_assoc (a b c : Fin p) :
    cocycle a b + cocycle ⟨(a.1 + b.1) % p, Nat.mod_lt _ hp.pos⟩ c =
      cocycle b c + cocycle a ⟨(b.1 + c.1) % p, Nat.mod_lt _ hp.pos⟩ := by
  simp only [cocycle, ← add_nsmul]
  congr 1
  have h1 : (a.1 + b.1) / p + ((a.1 + b.1) % p + c.1) / p = (a.1 + b.1 + c.1) / p := by
    have hdiv := Nat.div_add_mod (a.1 + b.1) p
    have hpos : 0 < p := hp.pos
    have hmod : (a.1 + b.1) % p + c.1 + p * ((a.1 + b.1) / p) = a.1 + b.1 + c.1 := by omega
    rw [← hmod, Nat.add_mul_div_left _ _ hpos, add_comm]
  have h2 : (b.1 + c.1) / p + (a.1 + (b.1 + c.1) % p) / p = (a.1 + b.1 + c.1) / p := by
    have hdiv := Nat.div_add_mod (b.1 + c.1) p
    have hpos : 0 < p := hp.pos
    have hmod : a.1 + (b.1 + c.1) % p + p * ((b.1 + c.1) / p) = a.1 + b.1 + c.1 := by omega
    rw [← hmod, Nat.add_mul_div_left _ _ hpos, add_comm]
  rw [h1, h2]

/-- Multiplication in the cyclic extension $\mathbb{B}_p$. -/
def mulB (x y : FamilyB p hp hp3) : FamilyB p hp hp3 :=
  ⟨(phiEnd p hp3 ^ y.k.1) x.n + y.n + cocycle x.k y.k,
    ⟨(x.k.1 + y.k.1) % p, Nat.mod_lt _ hp.pos⟩⟩

/-- Identity element of $\mathbb{B}_p$. -/
def oneB : FamilyB p hp hp3 := ⟨0, ⟨0, hp.pos⟩⟩

/-- Inverse operation in $\mathbb{B}_p$. -/
def invB (x : FamilyB p hp hp3) : FamilyB p hp hp3 :=
  if hx : x.k.1 = 0 then
    ⟨- x.n, ⟨0, hp.pos⟩⟩
  else
    let k' : Fin p := ⟨p - x.k.1, by omega⟩
    ⟨- (phiEnd p hp3 ^ k'.1) x.n - pa1 p, k'⟩

instance : Group (FamilyB p hp hp3) where
  mul := mulB
  one := oneB
  inv := invB
  mul_assoc x y z := by
    ext1
    · change (phiEnd p hp3 ^ z.k.1) ((phiEnd p hp3 ^ y.k.1) x.n + y.n + cocycle x.k y.k) +
          z.n + cocycle ⟨(x.k.1 + y.k.1) % p, _⟩ z.k =
        (phiEnd p hp3 ^ ((y.k.1 + z.k.1) % p)) x.n +
          ((phiEnd p hp3 ^ z.k.1) y.n + z.n + cocycle y.k z.k) +
          cocycle x.k ⟨(y.k.1 + z.k.1) % p, _⟩
      rw [map_add, map_add, phiEnd_pow_cocycle, phiEnd_pow_mod hp hp3]
      have hpow : (phiEnd p hp3 ^ z.k.1) ((phiEnd p hp3 ^ y.k.1) x.n) =
          (phiEnd p hp3 ^ (y.k.1 + z.k.1)) x.n := by
        rw [add_comm, pow_add]; rfl
      rw [hpow]
      have hcoc := cocycle_assoc (hp := hp) x.k y.k z.k
      calc
        (phiEnd p hp3 ^ (y.k.1 + z.k.1)) x.n + (phiEnd p hp3 ^ z.k.1) y.n + cocycle x.k y.k +
            z.n + cocycle ⟨(x.k.1 + y.k.1) % p, Nat.mod_lt _ hp.pos⟩ z.k
            = (phiEnd p hp3 ^ (y.k.1 + z.k.1)) x.n + (phiEnd p hp3 ^ z.k.1) y.n + z.n +
              (cocycle x.k y.k + cocycle ⟨(x.k.1 + y.k.1) % p, Nat.mod_lt _ hp.pos⟩ z.k) := by abel
        _ = (phiEnd p hp3 ^ (y.k.1 + z.k.1)) x.n + (phiEnd p hp3 ^ z.k.1) y.n + z.n +
              (cocycle y.k z.k + cocycle x.k ⟨(y.k.1 + z.k.1) % p, Nat.mod_lt _ hp.pos⟩) := by
          rw [hcoc]
        _ = (phiEnd p hp3 ^ (y.k.1 + z.k.1)) x.n +
              ((phiEnd p hp3 ^ z.k.1) y.n + z.n + cocycle y.k z.k) +
              cocycle x.k ⟨(y.k.1 + z.k.1) % p, Nat.mod_lt _ hp.pos⟩ := by abel
    · apply Fin.ext
      change ((x.k.1 + y.k.1) % p + z.k.1) % p = (x.k.1 + (y.k.1 + z.k.1) % p) % p
      simp [Nat.add_assoc]
  one_mul x := by
    ext1
    · change (phiEnd p hp3 ^ x.k.1) 0 + x.n + cocycle ⟨0, hp.pos⟩ x.k = x.n
      rw [map_zero, zero_add, cocycle_zero_left (hp := hp), add_zero]
    · apply Fin.ext
      change (0 + x.k.1) % p = x.k.1
      simp [Nat.mod_eq_of_lt x.k.2]
  mul_one x := by
    ext1
    · change (phiEnd p hp3 ^ 0) x.n + 0 + cocycle x.k ⟨0, hp.pos⟩ = x.n
      rw [pow_zero, AddMonoid.End.one_apply, add_zero, cocycle_zero_right (hp := hp), add_zero]
    · apply Fin.ext
      change (x.k.1 + 0) % p = x.k.1
      simp [Nat.mod_eq_of_lt x.k.2]
  inv_mul_cancel x := by
    by_cases hx : x.k.1 = 0
    · ext1
      · change (phiEnd p hp3 ^ x.k.1) (invB x).n + x.n + cocycle (invB x).k x.k = 0
        have hn : (invB x).n = -x.n := by simp [invB, hx]
        have hk : (invB x).k = ⟨0, hp.pos⟩ := by simp [invB, hx]
        rw [hn, hx, hk, pow_zero, AddMonoid.End.one_apply, cocycle_zero_left (hp := hp), add_zero,
          neg_add_cancel]
      · apply Fin.ext
        have hk : (invB x).k = ⟨0, hp.pos⟩ := by simp [invB, hx]
        change ((invB x).k.1 + x.k.1) % p = 0
        rw [hk, hx]; simp
    · ext1
      · change (phiEnd p hp3 ^ x.k.1) (invB x).n + x.n + cocycle (invB x).k x.k = 0
        have hn : (invB x).n = - (phiEnd p hp3 ^ (p - x.k.1)) x.n - pa1 p := by
          simp [invB, hx]
        have hk : (invB x).k = ⟨p - x.k.1, by omega⟩ := by simp [invB, hx]
        rw [hn, hk, map_sub, map_neg, phiEnd_pow_pa1 hp3]
        have hsum : x.k.1 + (p - x.k.1) = p := Nat.add_sub_of_le (le_of_lt x.k.2)
        have hpow : (phiEnd p hp3 ^ x.k.1) ((phiEnd p hp3 ^ (p - x.k.1)) x.n) = x.n := by
          have : (phiEnd p hp3 ^ x.k.1) ((phiEnd p hp3 ^ (p - x.k.1)) x.n) =
              (phiEnd p hp3 ^ (x.k.1 + (p - x.k.1))) x.n := by rw [pow_add]; rfl
          rw [this, hsum, phiEnd_pow_p hp hp3]
        have hcoc : cocycle ⟨p - x.k.1, by omega⟩ x.k = pa1 p := by
          simp only [cocycle]
          have : p - x.k.1 + x.k.1 = p := Nat.sub_add_cancel (le_of_lt x.k.2)
          rw [this, Nat.div_self hp.pos, one_nsmul]
        rw [hpow, hcoc]
        abel
      · apply Fin.ext
        have hk : (invB x).k = ⟨p - x.k.1, by omega⟩ := by simp [invB, hx]
        change ((invB x).k.1 + x.k.1) % p = 0
        rw [hk]
        have : p - x.k.1 + x.k.1 = p := Nat.sub_add_cancel (le_of_lt x.k.2)
        simp [this]

private lemma one_n : (1 : FamilyB p hp hp3).n = 0 := by rfl
private lemma one_k : (1 : FamilyB p hp hp3).k = ⟨0, hp.pos⟩ := by rfl
private lemma mul_n (x y : FamilyB p hp hp3) :
    (x * y).n = (phiEnd p hp3 ^ y.k.1) x.n + y.n + cocycle x.k y.k := by rfl
private lemma mul_k (x y : FamilyB p hp hp3) :
    (x * y).k = ⟨(x.k.1 + y.k.1) % p, Nat.mod_lt _ hp.pos⟩ := by rfl

instance : Fintype (FamilyB p hp hp3) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  exact Fintype.ofEquiv (FamilyBN p × Fin p)
    { toFun := fun t ↦ ⟨t.1, t.2⟩
      invFun := fun g ↦ (g.n, g.k)
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }

/-- Exact cardinality `#(FamilyB p) = p^(p+1)`. -/
theorem card_familyB : Fintype.card (FamilyB p hp hp3) = p ^ (p + 1) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  have e : FamilyB p hp hp3 ≃ FamilyBN p × Fin p :=
    { toFun := fun g ↦ (g.n, g.k)
      invFun := fun t ↦ ⟨t.1, t.2⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_prod, Fintype.card_pi,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, Fintype.card_fin, ZMod.card, ZMod.card]
  have h1 : 2 + (p - 2) = p := by omega
  rw [← pow_add, h1, pow_succ]

/-- Explicit formula for `g ^ m` in `FamilyB p`. -/
private lemma pow_familyB (g : FamilyB p hp hp3) (m : ℕ) :
    g ^ m = ⟨(∑ j ∈ Finset.range m, (phiEnd p hp3 ^ (j * g.k.1)) g.n) +
      ((m * g.k.1) / p) • pa1 p,
      ⟨(m * g.k.1) % p, Nat.mod_lt _ hp.pos⟩⟩ := by
  induction m with
  | zero =>
    ext1
    · simp [one_n]
    · apply Fin.ext; simp [one_k]
  | succ m ih =>
    rw [pow_succ, ih]
    ext1
    · rw [mul_n]
      dsimp only
      rw [map_add, map_sum, map_nsmul, phiEnd_pow_pa1 hp3]
      have hsum : (∑ j ∈ Finset.range m,
            (phiEnd p hp3 ^ g.k.1) ((phiEnd p hp3 ^ (j * g.k.1)) g.n)) + g.n =
          ∑ j ∈ Finset.range (m + 1), (phiEnd p hp3 ^ (j * g.k.1)) g.n := by
        rw [Finset.sum_range_succ', zero_mul, pow_zero, AddMonoid.End.one_apply]
        congr 1
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have : (j + 1) * g.k.1 = g.k.1 + j * g.k.1 := by ring
        rw [this, pow_add]; rfl
      have hdiv : (m * g.k.1) / p + ((m * g.k.1) % p + g.k.1) / p = ((m + 1) * g.k.1) / p := by
        have hpos : 0 < p := hp.pos
        have h1 : (m * g.k.1) % p + g.k.1 + p * ((m * g.k.1) / p) = (m + 1) * g.k.1 := by
          have := Nat.div_add_mod (m * g.k.1) p
          linarith
        rw [← h1, Nat.add_mul_div_left _ _ hpos, add_comm]
      calc
        (∑ j ∈ Finset.range m, (phiEnd p hp3 ^ g.k.1) ((phiEnd p hp3 ^ (j * g.k.1)) g.n)) +
            ((m * g.k.1) / p) • pa1 p + g.n + cocycle ⟨(m * g.k.1) % p, _⟩ g.k
            = ((∑ j ∈ Finset.range m,
                (phiEnd p hp3 ^ g.k.1) ((phiEnd p hp3 ^ (j * g.k.1)) g.n)) + g.n) +
              (((m * g.k.1) / p) • pa1 p + cocycle ⟨(m * g.k.1) % p, _⟩ g.k) := by abel
        _ = (∑ j ∈ Finset.range (m + 1), (phiEnd p hp3 ^ (j * g.k.1)) g.n) +
              (((m + 1) * g.k.1) / p) • pa1 p := by
          rw [hsum, cocycle, ← add_nsmul, hdiv]
    · apply Fin.ext
      rw [mul_k]
      dsimp only
      rw [Nat.add_mul, one_mul, Nat.mod_add_mod]

private lemma hockey_stick (n r : ℕ) :
    ∑ j ∈ Finset.range n, j.choose r = n.choose (r + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ, add_comm]

private lemma sum_range_split_last {M : Type*} [AddCommMonoid M] (n : ℕ) (hn : 2 ≤ n)
    (f : ℕ → M) :
    ∑ r ∈ Finset.range n, f r =
      f 0 + (∑ r ∈ Finset.Ico 1 (n - 1), f r) + f (n - 1) := by
  have hn1 : n = (n - 1) + 1 := by omega
  conv_lhs => rw [hn1, Finset.sum_range_succ]
  have hge1 : 1 ≤ n - 1 := by omega
  rw [← Finset.sum_range_add_sum_Ico _ hge1, Finset.sum_range_one]

/-- The sum `∑_{j < p} φ^j(v)` vanishes on $N_p$ for every odd prime $p$. -/
private lemma sum_phiEnd_eq_zero (hp : p.Prime) (hp3 : 3 ≤ p) (v : FamilyBN p) :
    ∑ j ∈ Finset.range p, (phiEnd p hp3 ^ j) v = 0 := by
  have hexpand : ∑ j ∈ Finset.range p, (phiEnd p hp3 ^ j) v =
      ∑ r ∈ Finset.range p, (p.choose (r + 1)) • ((shiftEnd p hp3 ^ r) v) := by
    have h1 : ∀ j ∈ Finset.range p, (phiEnd p hp3 ^ j) v =
        ∑ r ∈ Finset.range p, (j.choose r) • ((shiftEnd p hp3 ^ r) v) := by
      intro j hj
      rw [phiEnd_pow_apply hp3 j v]
      have hjlt : j + 1 ≤ p := by have := Finset.mem_range.mp hj; omega
      rw [← Finset.sum_subset (Finset.range_mono hjlt)]
      intro r hr hnot
      have hgt : j < r := by
        simp only [Finset.mem_range] at hr hnot; omega
      rw [Nat.choose_eq_zero_of_lt hgt, zero_smul]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [← Finset.sum_smul, hockey_stick]
  rw [hexpand, sum_range_split_last p (by omega)]
  have hmid : ∑ r ∈ Finset.Ico 1 (p - 1), (p.choose (r + 1)) • ((shiftEnd p hp3 ^ r) v) = 0 := by
    refine Finset.sum_eq_zero fun r hr ↦ ?_
    have hr1 : 1 ≤ r := (Finset.mem_Ico.mp hr).1
    have hrlt : r + 1 < p := by have := (Finset.mem_Ico.mp hr).2; omega
    rcases hp.dvd_choose_self (Nat.succ_ne_zero r) hrlt with ⟨q, hq⟩
    rw [hq, mul_nsmul, p_nsmul_shiftEnd_iter hp3 r hr1 v, smul_zero]
  have hp1 : p - 1 + 1 = p := by omega
  rw [hmid, add_zero, hp1, Nat.choose_one_right, Nat.choose_self, pow_zero, AddMonoid.End.one_apply,
    one_nsmul]
  ext
  · change p • v.1 + ((shiftEnd p hp3 ^ (p - 1)) v).1 = 0
    rw [shiftEnd_iter_fst hp3 (p - 1) (by omega) v]
    have hnot : ¬ (p - 1 ≤ p - 2) := by omega
    simp [hnot, nsmul_eq_mul]
  · rename_i i
    change p • v.2 i + ((shiftEnd p hp3 ^ (p - 1)) v).2 i = 0
    rw [shiftEnd_iter_snd hp3 (p - 1) v i]
    have h1 : ¬ (p - 1 ≤ i.1) := by omega
    have h2 : ¬ (p - 1 = i.1 + 1) := by omega
    simp [h1, h2, nsmul_eq_mul]

/-- Exact formula for $g^p$ in $\mathbb{B}_p$:
* if $g.k = 0$, $g^p = (p \cdot g.n, 0)$;
* if $g.k \neq 0$, $g^p = (g.k \cdot p a_1, 0)$. -/
private lemma pow_p_familyB (g : FamilyB p hp hp3) :
    g ^ p = if g.k.1 = 0 then ⟨p • g.n, ⟨0, hp.pos⟩⟩
      else ⟨g.k.1 • pa1 p, ⟨0, hp.pos⟩⟩ := by
  rw [pow_familyB g p]
  have hdiv : (p * g.k.1) / p = g.k.1 := Nat.mul_div_right g.k.1 hp.pos
  have hmod : (p * g.k.1) % p = 0 := Nat.mul_mod_right p g.k.1
  by_cases hk : g.k.1 = 0
  · simp only [hk, ↓reduceIte]
    ext1
    · simp only [mul_zero, pow_zero, AddMonoid.End.one_apply, Finset.sum_const,
        Finset.card_range, Nat.zero_div, zero_smul, add_zero]
    · apply Fin.ext; simp
  · simp only [hk, ↓reduceIte]
    ext1
    · have hbij : ∑ j ∈ Finset.range p, (phiEnd p hp3 ^ (j * g.k.1)) g.n =
          ∑ r ∈ Finset.range p, (phiEnd p hp3 ^ r) g.n := by
        have hcop : Nat.Coprime g.k.1 p :=
          ((hp.coprime_iff_not_dvd).mpr (Nat.not_dvd_of_pos_of_lt (by omega) g.k.2)).symm
        refine Finset.sum_bij (fun j _ ↦ (j * g.k.1) % p) ?_ ?_ ?_ ?_
        · intro j _; exact Finset.mem_range.mpr (Nat.mod_lt _ hp.pos)
        · intro j₁ hj₁ j₂ hj₂ heq
          have hj₁' := Finset.mem_range.mp hj₁
          have hj₂' := Finset.mem_range.mp hj₂
          have hmod_eq : j₁ * g.k.1 ≡ j₂ * g.k.1 [MOD p] := heq
          have hcancel : j₁ % p = j₂ % p := hmod_eq.cancel_right_of_coprime hcop.symm
          exact (Nat.mod_eq_of_lt hj₁').symm.trans (hcancel.trans (Nat.mod_eq_of_lt hj₂'))
        · intro r hr
          have hr' := Finset.mem_range.mp hr
          have : NeZero p := ⟨hp.ne_zero⟩
          have hu : IsUnit (g.k.1 : ZMod p) :=
            (ZMod.isUnit_iff_coprime g.k.1 p).mpr hcop
          let uinv : ZMod p := ((hu.unit⁻¹ : (ZMod p)ˣ) : ZMod p)
          let jz : ZMod p := (r : ZMod p) * uinv
          refine ⟨jz.val, Finset.mem_range.mpr jz.val_lt, ?_⟩
          have hcast : ((jz.val * g.k.1 % p : ℕ) : ZMod p) = (r : ZMod p) := by
            rw [ZMod.natCast_mod]
            push_cast
            rw [ZMod.natCast_zmod_val]
            have hinv : uinv * (g.k.1 : ZMod p) = 1 :=
              calc
                uinv * (g.k.1 : ZMod p)
                    = ((hu.unit⁻¹ : (ZMod p)ˣ) : ZMod p) * (hu.unit : ZMod p) := by
                      rw [hu.unit_spec]
                _ = 1 := Units.inv_mul hu.unit
            calc
              ((r : ZMod p) * uinv) * (g.k.1 : ZMod p)
                  = (r : ZMod p) * (uinv * (g.k.1 : ZMod p)) := mul_assoc _ _ _
              _ = (r : ZMod p) := by rw [hinv, mul_one]
          have hlt1 : jz.val * g.k.1 % p < p := Nat.mod_lt _ hp.pos
          have := congrArg ZMod.val hcast
          rwa [ZMod.val_natCast_of_lt hlt1, ZMod.val_natCast_of_lt hr'] at this
        · intro j _
          exact (phiEnd_pow_mod hp hp3 (j * g.k.1) g.n).symm
      rw [hbij, sum_phiEnd_eq_zero hp hp3 g.n, zero_add, hdiv]
    · apply Fin.ext; simp [hmod]

/-- Every element of $\mathbb{B}_p$ satisfies $g^{p^2} = 1$. -/
theorem pow_p_sq_familyB (g : FamilyB p hp hp3) : g ^ (p ^ 2) = 1 := by
  rw [sq, pow_mul, pow_p_familyB g]
  split_ifs
  · rw [pow_p_familyB]
    simp only [↓reduceIte]
    ext1
    · rw [one_n]
      change p • (p • g.n) = 0
      rw [← mul_nsmul]
      ext
      · change (p * p) • g.n.1 = 0
        rw [nsmul_eq_mul]
        have : ((p * p : ℕ) : ZMod (p ^ 2)) = 0 := by
          rw [← sq, ZMod.natCast_self]
        rw [this, zero_mul]
      · rename_i i
        change (p * p) • g.n.2 i = 0
        simp [nsmul_eq_mul]
    · apply Fin.ext; rw [one_k]
  · rw [pow_p_familyB]
    simp only [↓reduceIte]
    ext1
    · rw [one_n]
      change p • (g.k.1 • pa1 p) = 0
      ext
      · change p • (g.k.1 • (p : ZMod (p ^ 2))) = 0
        rw [nsmul_eq_mul, nsmul_eq_mul]
        calc
          (p : ZMod (p ^ 2)) * ((g.k.1 : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)))
              = (g.k.1 : ZMod (p ^ 2)) * ((p : ZMod (p ^ 2)) ^ 2) := by ring
          _ = 0 := by rw [zmod_sq_p_sq_eq_zero, mul_zero]
      · simp [pa1]
    · apply Fin.ext; rw [one_k]

/-- Characterization of $g^p = 1$ in $\mathbb{B}_p$: $g.k = 0$ and $p \mid g.n_1.\mathrm{val}$. -/
theorem pow_p_eq_one_iff_familyB (g : FamilyB p hp hp3) :
    g ^ p = 1 ↔ g.k.1 = 0 ∧ p ∣ g.n.1.val := by
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  rw [pow_p_familyB g]
  by_cases hk : g.k.1 = 0
  · simp only [hk, ↓reduceIte, true_and]
    constructor
    · intro h
      have h1 : (p • g.n).1 = 0 := by
        simpa [one_n] using congrArg (fun x : FamilyB p hp hp3 ↦ x.n.1) h
      have hmul : (p : ZMod (p ^ 2)) * g.n.1 = 0 := by simpa [nsmul_eq_mul] using h1
      have h2 : ((p * g.n.1.val : ℕ) : ZMod (p ^ 2)) = 0 := by
        push_cast; rwa [ZMod.natCast_zmod_val]
      have hdvd : p ^ 2 ∣ p * g.n.1.val := (ZMod.natCast_eq_zero_iff _ _).mp h2
      have hdvd' : p * p ∣ p * g.n.1.val := by simpa only [sq] using hdvd
      exact (Nat.mul_dvd_mul_iff_left hp.pos).mp hdvd'
    · intro hdvd
      ext1
      · rw [one_n]
        ext
        · change p • g.n.1 = 0
          rw [nsmul_eq_mul]
          rcases hdvd with ⟨q, hq⟩
          have h1 : ((p * g.n.1.val : ℕ) : ZMod (p ^ 2)) = 0 := by
            rw [hq, (by ring : p * (p * q) = p ^ 2 * q)]
            exact (ZMod.natCast_eq_zero_iff _ _).mpr (dvd_mul_right _ _)
          push_cast at h1
          rwa [ZMod.natCast_zmod_val] at h1
        · rename_i i
          change p • g.n.2 i = 0
          simp [nsmul_eq_mul]
      · apply Fin.ext; rw [one_k]
  · simp only [hk, ↓reduceIte, false_and, iff_false]
    intro h
    have h1 : (g.k.1 • pa1 p).1 = 0 := by
      simpa [one_n] using congrArg (fun x : FamilyB p hp hp3 ↦ x.n.1) h
    have hmul : (g.k.1 : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) = 0 := by
      simpa [pa1, nsmul_eq_mul] using h1
    have h2 : ((g.k.1 * p : ℕ) : ZMod (p ^ 2)) = 0 := by push_cast; exact hmul
    have hdvd : p ^ 2 ∣ g.k.1 * p := (ZMod.natCast_eq_zero_iff _ _).mp h2
    have hdvd' : p * p ∣ g.k.1 * p := by simpa only [sq] using hdvd
    have hpk : p ∣ g.k.1 := (Nat.mul_dvd_mul_iff_right hp.pos).mp hdvd'
    exact Nat.not_dvd_of_pos_of_lt (by omega) g.k.2 hpk

end FamilyB

/-! ### 3. Order Counts and $p$-th Power Counts for $\mathbb{A}_p$ and $\mathbb{B}_p$ -/

private lemma card_zmod_sq_p_dvd {p : ℕ} [NeZero (p ^ 2)] (hp : p.Prime) :
    (Finset.univ.filter (fun x : ZMod (p ^ 2) ↦ p ∣ x.val)).card = p := by
  have hcard : (Finset.univ.filter (fun x : ZMod (p ^ 2) ↦ p ∣ x.val)).card =
      (Finset.range p).card := by
    refine Finset.card_bij (fun (x : ZMod (p ^ 2)) _ ↦ x.val / p) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      have hlt : x.val < p * p := by simpa [sq] using x.val_lt
      exact Finset.mem_range.mpr (Nat.div_lt_of_lt_mul hlt)
    · intro x₁ hx₁ x₂ hx₂ heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₂
      have hv : x₁.val = x₂.val := by
        rw [← Nat.mul_div_cancel' hx₁, ← Nat.mul_div_cancel' hx₂, heq]
      exact ZMod.val_injective (p ^ 2) hv
    · intro q hq
      have hqlt : q < p := Finset.mem_range.mp hq
      have hmul_lt : p * q < p ^ 2 := by
        rw [sq]; exact Nat.mul_lt_mul_of_pos_left hqlt hp.pos
      refine ⟨(p * q : ℕ), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [ZMod.val_natCast_of_lt hmul_lt]
        exact dvd_mul_right p q
      · rw [ZMod.val_natCast_of_lt hmul_lt, Nat.mul_div_right q hp.pos]
  rw [hcard, Finset.card_range]

private lemma zmod_sq_p_mul_eq_zero_iff {p : ℕ} [NeZero (p ^ 2)] (hp : p.Prime)
    (x : ZMod (p ^ 2)) :
    (p : ZMod (p ^ 2)) * x = 0 ↔ p ∣ x.val := by
  constructor
  · intro h
    have h1 : ((p * x.val : ℕ) : ZMod (p ^ 2)) = 0 := by
      push_cast; rwa [ZMod.natCast_zmod_val]
    have hdvd : p ^ 2 ∣ p * x.val := (ZMod.natCast_eq_zero_iff _ _).mp h1
    have hdvd' : p * p ∣ p * x.val := by simpa only [sq] using hdvd
    exact (Nat.mul_dvd_mul_iff_left hp.pos).mp hdvd'
  · rintro ⟨q, hq⟩
    have h1 : ((p * x.val : ℕ) : ZMod (p ^ 2)) = 0 := by
      rw [hq, (by ring : p * (p * q) = p ^ 2 * q)]
      exact (ZMod.natCast_eq_zero_iff _ _).mpr (dvd_mul_right _ _)
    push_cast at h1
    rwa [ZMod.natCast_zmod_val] at h1

private lemma card_pow_p_eq_one_familyA {p : ℕ} [NeZero p] (hp : p.Prime) (hp3 : 3 ≤ p) :
    (Finset.univ.filter (fun g : FamilyA p ↦ g ^ p = 1)).card = p ^ (p - 1) := by
  have h1 : (Finset.univ.filter (fun g : FamilyA p ↦ g ^ p = 1)).card =
      (Finset.univ.filter (fun t : ZMod (p ^ 2) × ZMod (p ^ 2) × (Fin (p - 3) → ZMod p) ↦
        p ∣ t.1.val ∧ p ∣ t.2.1.val)).card := by
    refine Finset.card_bij (fun g _ ↦ Multiplicative.toAdd g) ?_ ?_ ?_
    · intro g hg
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
      have hadd : p • Multiplicative.toAdd g = 0 := hg
      have hfst : p • (Multiplicative.toAdd g).1 = 0 := congrArg Prod.fst hadd
      have hsnd : p • (Multiplicative.toAdd g).2.1 = 0 := congrArg (fun x ↦ x.2.1) hadd
      rw [nsmul_eq_mul, zmod_sq_p_mul_eq_zero_iff hp] at hfst hsnd
      exact ⟨hfst, hsnd⟩
    · intro g₁ _ g₂ _ h; exact Multiplicative.toAdd.injective h
    · intro t ht
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
      refine ⟨Multiplicative.ofAdd t, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      change Multiplicative.ofAdd (p • t) = 1
      apply Multiplicative.toAdd.injective
      change p • t = 0
      ext
      · change p • t.1 = 0; rw [nsmul_eq_mul, zmod_sq_p_mul_eq_zero_iff hp]; exact ht.1
      · change p • t.2.1 = 0; rw [nsmul_eq_mul, zmod_sq_p_mul_eq_zero_iff hp]; exact ht.2
      · rename_i i; change p • t.2.2 i = 0; simp [nsmul_eq_mul]
  rw [h1]
  have hprod : Finset.univ.filter
        (fun t : ZMod (p ^ 2) × ZMod (p ^ 2) × (Fin (p - 3) → ZMod p) ↦
          p ∣ t.1.val ∧ p ∣ t.2.1.val) =
      (Finset.univ.filter (fun x : ZMod (p ^ 2) ↦ p ∣ x.val)) ×ˢ
      ((Finset.univ.filter (fun x : ZMod (p ^ 2) ↦ p ∣ x.val)) ×ˢ Finset.univ) := by
    ext ⟨x, y, f⟩; simp
  rw [hprod, Finset.card_product, Finset.card_product, card_zmod_sq_p_dvd hp, Finset.card_univ,
    Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ZMod.card]
  have : 1 + (1 + (p - 3)) = p - 1 := by omega
  calc
    p * (p * p ^ (p - 3)) = p ^ 1 * (p ^ 1 * p ^ (p - 3)) := by simp
    _ = p ^ (1 + (1 + (p - 3))) := by rw [← pow_add, ← pow_add]
    _ = p ^ (p - 1) := by rw [this]

private lemma card_pow_p_eq_one_familyB {p : ℕ} [NeZero p] (hp : p.Prime) (hp3 : 3 ≤ p)
    [DecidableEq (FamilyB p hp hp3)] :
    (Finset.univ.filter (fun g : FamilyB p hp hp3 ↦ g ^ p = 1)).card = p ^ (p - 1) := by
  have h1 : (Finset.univ.filter (fun g : FamilyB p hp hp3 ↦ g ^ p = 1)).card =
      ((Finset.univ.filter (fun x : ZMod (p ^ 2) ↦ p ∣ x.val)) ×ˢ
        (Finset.univ : Finset (Fin (p - 2) → ZMod p))).card := by
    refine Finset.card_bij (fun g _ ↦ g.n) ?_ ?_ ?_
    · intro g hg
      simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        FamilyB.pow_p_eq_one_iff_familyB] at hg
      simp [hg.2]
    · intro g₁ hg₁ g₂ hg₂ heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        FamilyB.pow_p_eq_one_iff_familyB] at hg₁ hg₂
      exact FamilyB.ext heq (Fin.ext (hg₁.1.trans hg₂.1.symm))
    · intro t ht
      simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, and_true] at ht
      refine ⟨⟨t, ⟨0, hp.pos⟩⟩, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, FamilyB.pow_p_eq_one_iff_familyB]
      exact ht
  rw [h1, Finset.card_product, card_zmod_sq_p_dvd hp, Finset.card_univ, Fintype.card_pi,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, ZMod.card]
  have : 1 + (p - 2) = p - 1 := by omega
  calc
    p * p ^ (p - 2) = p ^ 1 * p ^ (p - 2) := by simp
    _ = p ^ (1 + (p - 2)) := by rw [← pow_add]
    _ = p ^ (p - 1) := by rw [this]

private lemma pow_p_sq_familyA {p : ℕ} (g : FamilyA p) : g ^ (p ^ 2) = 1 := by
  change Multiplicative.ofAdd ((p ^ 2) • Multiplicative.toAdd g) = 1
  apply Multiplicative.toAdd.injective
  change (p ^ 2) • Multiplicative.toAdd g = 0
  ext
  · change (p ^ 2) • (Multiplicative.toAdd g).1 = 0
    simp [nsmul_eq_mul]
  · change (p ^ 2) • (Multiplicative.toAdd g).2.1 = 0
    simp [nsmul_eq_mul]
  · rename_i i
    change (p ^ 2) • (Multiplicative.toAdd g).2.2 i = 0
    simp [nsmul_eq_mul, sq]

private lemma card_familyA {p : ℕ} [NeZero p] (hp3 : 3 ≤ p) :
    Fintype.card (FamilyA p) = p ^ (p + 1) := by
  rw [Fintype.card_congr (Multiplicative.toAdd : FamilyA p ≃ _), Fintype.card_prod,
    Fintype.card_prod, Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ZMod.card, ZMod.card]
  have : 2 + (2 + (p - 3)) = p + 1 := by omega
  rw [← pow_add, ← pow_add, this]

private lemma orderCount_of_exp_p_sq {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {p : ℕ} (hp : p.Prime) (hexp : ∀ g : G, g ^ (p ^ 2) = 1) (a : ℕ) :
    orderCount G a =
      if a = 1 then 1
      else if a = p then (Finset.univ.filter (fun g : G ↦ g ^ p = 1)).card - 1
      else if a = p ^ 2 then Fintype.card G - (Finset.univ.filter (fun g : G ↦ g ^ p = 1)).card
      else 0 := by
  rw [orderCount_eq_card_filter]
  have hord_cases : ∀ g : G, orderOf g = 1 ∨ orderOf g = p ∨ orderOf g = p ^ 2 := by
    intro g
    have hdvd : orderOf g ∣ p ^ 2 := orderOf_dvd_iff_pow_eq_one.mpr (hexp g)
    rcases (Nat.dvd_prime_pow hp).mp hdvd with ⟨k, hk2, hk⟩
    interval_cases k
    · exact Or.inl (by simpa using hk)
    · exact Or.inr (Or.inl (by simpa using hk))
    · exact Or.inr (Or.inr hk)
  split_ifs with h1 h2 h3
  · rw [h1]
    have : Finset.univ.filter (fun g : G ↦ orderOf g = 1) = {1} := by
      ext g; simp
    rw [this, Finset.card_singleton]
  · rw [h2]
    have hsub : Finset.univ.filter (fun g : G ↦ orderOf g = p) =
        (Finset.univ.filter (fun g : G ↦ g ^ p = 1)).erase 1 := by
      ext g
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
      constructor
      · intro ho
        exact ⟨fun hg1 ↦ hp.ne_one (by rw [← ho, hg1, orderOf_one]),
          by rw [← ho, pow_orderOf_eq_one]⟩
      · rintro ⟨hne, hgp⟩
        have hdvd := orderOf_dvd_iff_pow_eq_one.mpr hgp
        exact (hp.eq_one_or_self_of_dvd _ hdvd).resolve_left
          (fun h ↦ hne (orderOf_eq_one_iff.mp h))
    have h1mem : (1 : G) ∈ Finset.univ.filter (fun g : G ↦ g ^ p = 1) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, one_pow p⟩
    rw [hsub, Finset.card_erase_of_mem h1mem]
  · rw [h3]
    have hcompl : Finset.univ.filter (fun g : G ↦ orderOf g = p ^ 2) =
        (Finset.univ.filter (fun g : G ↦ g ^ p = 1))ᶜ := by
      ext g
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl]
      constructor
      · intro ho hgp
        have hdvd : p ^ 2 ∣ p := ho ▸ orderOf_dvd_iff_pow_eq_one.mpr hgp
        have hle : p ^ 2 ≤ p := Nat.le_of_dvd hp.pos hdvd
        have hgt : p < p ^ 2 := by rw [sq]; exact lt_mul_of_one_lt_right hp.pos hp.one_lt
        omega
      · intro hgp
        rcases hord_cases g with h | h | h
        · exact (hgp (by rw [orderOf_eq_one_iff.mp h, one_pow])).elim
        · exact (hgp (by rw [← h, pow_orderOf_eq_one])).elim
        · exact h
    rw [hcompl, Finset.card_compl]
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro g _
    rcases hord_cases g with h | h | h
    · rw [h]; exact Ne.symm h1
    · rw [h]; exact Ne.symm h2
    · rw [h]; exact Ne.symm h3

/-- Remark `rem:example` (`paper-FQRR-final.tex:476-478`): for every odd prime `p`,
$\mathcal{O}(\mathbb{A}_p) = \mathcal{O}(\mathbb{B}_p)$, i.e.,
`Rel₆ (FamilyA p) (FamilyB p hp hp3)`. -/
theorem rel₆_familyA_familyB {p : ℕ} [NeZero p] (hp : p.Prime) (hp3 : 3 ≤ p) :
    Rel₆ (FamilyA p) (FamilyB p hp hp3) := by
  classical
  rw [rel₆_iff, orderMultiset_eq_iff_orderCount_eq]
  intro a
  rw [orderCount_of_exp_p_sq hp pow_p_sq_familyA,
    orderCount_of_exp_p_sq hp FamilyB.pow_p_sq_familyB,
    card_familyA hp3, FamilyB.card_familyB,
    card_pow_p_eq_one_familyA hp hp3, card_pow_p_eq_one_familyB hp hp3]

/-- Remark `rem:example` (`paper-FQRR-final.tex:476-478`): for every odd prime `p`,
$\mathbb{A}_p$ has $p^2$ $p$-th powers while $\mathbb{B}_p$ has only $p$, so
$\Gamma_p(\mathbb{A}_p) \not\cong \Gamma_p(\mathbb{B}_p)$ and `¬ Rel₅ (FamilyA p) (FamilyB p)`. -/
theorem not_rel₅_familyA_familyB {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) :
    ¬ Rel₅ (FamilyA p) (FamilyB p hp hp3) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  rw [rel₅_iff_forall_equiv_zpow]
  intro h
  obtain ⟨f, hf⟩ := h (p : ℤ)
  have hfp : ∀ g : FamilyA p, f (g ^ p) = (f g) ^ p := fun g ↦ by
    simpa [zpow_natCast] using hf g
  classical
  have himg : (Finset.univ.image (fun g : FamilyA p ↦ g ^ p)).card =
      (Finset.univ.image (fun x : FamilyB p hp hp3 ↦ x ^ p)).card := by
    refine Finset.card_bij (fun y _ ↦ f y) ?_ ?_ ?_
    · intro y hy
      simp only [Finset.mem_image, Finset.mem_univ, true_and] at hy ⊢
      rcases hy with ⟨g, rfl⟩
      exact ⟨f g, (hfp g).symm⟩
    · intro y₁ _ y₂ _ heq; exact f.injective heq
    · intro z hz
      simp only [Finset.mem_image, Finset.mem_univ, true_and] at hz
      rcases hz with ⟨x, rfl⟩
      refine ⟨(f.symm x) ^ p, Finset.mem_image.mpr ⟨f.symm x, Finset.mem_univ _, rfl⟩, ?_⟩
      rw [hfp, f.apply_symm_apply]
  have hA_ge : p ^ 2 ≤ (Finset.univ.image (fun g : FamilyA p ↦ g ^ p)).card := by
    let emb : Fin p × Fin p → FamilyA p := fun ab ↦
      (Multiplicative.ofAdd ((ab.1.1 : ZMod (p ^ 2)), (ab.2.1 : ZMod (p ^ 2)), 0)) ^ p
    have hinj : Function.Injective emb := by
      intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ heq
      have h1 : (p : ZMod (p ^ 2)) * (a₁.1 : ZMod (p ^ 2)) =
          (p : ZMod (p ^ 2)) * (a₂.1 : ZMod (p ^ 2)) := by
        have := congrArg (fun g : FamilyA p ↦ (Multiplicative.toAdd g).1) heq
        simpa [emb, nsmul_eq_mul] using this
      have h2 : (p : ZMod (p ^ 2)) * (b₁.1 : ZMod (p ^ 2)) =
          (p : ZMod (p ^ 2)) * (b₂.1 : ZMod (p ^ 2)) := by
        have := congrArg (fun g : FamilyA p ↦ (Multiplicative.toAdd g).2.1) heq
        simpa [emb, nsmul_eq_mul] using this
      have hcancel : ∀ x y : Fin p,
          (p : ZMod (p ^ 2)) * (x.1 : ZMod (p ^ 2)) =
            (p : ZMod (p ^ 2)) * (y.1 : ZMod (p ^ 2)) → x = y := by
        intro x y hxy
        have hcast : ((p * x.1 : ℕ) : ZMod (p ^ 2)) = ((p * y.1 : ℕ) : ZMod (p ^ 2)) := by
          push_cast; exact hxy
        have hlt1 : p * x.1 < p ^ 2 := by rw [sq]; exact Nat.mul_lt_mul_of_pos_left x.2 hp.pos
        have hlt2 : p * y.1 < p ^ 2 := by rw [sq]; exact Nat.mul_lt_mul_of_pos_left y.2 hp.pos
        have hv := congrArg ZMod.val hcast
        rw [ZMod.val_natCast_of_lt hlt1, ZMod.val_natCast_of_lt hlt2] at hv
        exact Fin.ext (Nat.eq_of_mul_eq_mul_left hp.pos hv)
      exact Prod.ext (hcancel a₁ a₂ h1) (hcancel b₁ b₂ h2)
    have hsub : Finset.univ.image emb ⊆ Finset.univ.image (fun g : FamilyA p ↦ g ^ p) := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨ab, _, rfl⟩
      exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩
    calc
      p ^ 2 = (Finset.univ : Finset (Fin p × Fin p)).card := by
        rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, sq]
      _ = (Finset.univ.image emb).card := (Finset.card_image_of_injective _ hinj).symm
      _ ≤ (Finset.univ.image (fun g : FamilyA p ↦ g ^ p)).card := Finset.card_le_card hsub
  have hB_le : (Finset.univ.image (fun x : FamilyB p hp hp3 ↦ x ^ p)).card ≤ p := by
    let target : Finset (FamilyB p hp hp3) :=
      Finset.univ.image (fun r : Fin p ↦ (⟨r.1 • pa1 p, ⟨0, hp.pos⟩⟩ : FamilyB p hp hp3))
    have hsub : Finset.univ.image (fun x : FamilyB p hp hp3 ↦ x ^ p) ⊆ target := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨x, _, rfl⟩
      rw [FamilyB.pow_p_familyB x]
      split_ifs with hk
      · refine Finset.mem_image.mpr ⟨⟨x.n.1.val % p, Nat.mod_lt _ hp.pos⟩, Finset.mem_univ _, ?_⟩
        ext1
        · ext
          · change (x.n.1.val % p) • (p : ZMod (p ^ 2)) = p • x.n.1
            rw [nsmul_eq_mul, nsmul_eq_mul, mul_comm]
            have h1 : p * (x.n.1.val % p) + p ^ 2 * (x.n.1.val / p) = p * x.n.1.val := by
              calc
                p * (x.n.1.val % p) + p ^ 2 * (x.n.1.val / p)
                    = p * (x.n.1.val % p + p * (x.n.1.val / p)) := by ring
                _ = p * x.n.1.val := by rw [Nat.mod_add_div]
            have h2 := congrArg (fun n : ℕ ↦ (n : ZMod (p ^ 2))) h1
            push_cast at h2
            rw [zmod_sq_p_sq_eq_zero p, zero_mul, add_zero, ZMod.natCast_zmod_val] at h2
            exact h2
          · rename_i i
            change (x.n.1.val % p) • (0 : ZMod p) = p • x.n.2 i
            simp [nsmul_eq_mul]
        · apply Fin.ext; rfl
      · exact Finset.mem_image.mpr ⟨x.k, Finset.mem_univ _, rfl⟩
    calc
      (Finset.univ.image (fun x : FamilyB p hp hp3 ↦ x ^ p)).card ≤ target.card :=
        Finset.card_le_card hsub
      _ ≤ (Finset.univ : Finset (Fin p)).card := Finset.card_image_le
      _ = p := by simp
  have hgt : p < p ^ 2 := by rw [sq]; exact lt_mul_of_one_lt_right hp.pos hp.one_lt
  omega

end Papers.arxiv_2609_20516
