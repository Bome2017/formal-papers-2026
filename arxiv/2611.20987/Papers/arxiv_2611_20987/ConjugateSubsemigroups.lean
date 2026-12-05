module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
P. M. Catarino and P. M. Higgins, "The Monoid of Orientation-preserving Mappings on a Chain",
arXiv:2611.20987 (v1), https://arxiv.org/abs/2611.20987. Original paper copyright (c) 1999, 2026
the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2611_20987.GreenOP

/-!
# Conjugate Subsemigroups of $O_n$ and Semigroup Inverses in $\mathrm{OP}_n$

Formalization of the first half of Section 4 (`lines 693–833`) of P. M. Catarino and
P. M. Higgins, *The Monoid of Orientation-preserving Mappings on a Chain*
(`main.tex`, `arXiv:2611.20987v1`).

## Main declarations

- `Papers.arxiv_2611_20987.cyclicShiftUnit`, `Papers.arxiv_2611_20987.cyclicShiftConjAut`,
  `Papers.arxiv_2611_20987.conjugateOrderPreservingMonoid`,
  `Papers.arxiv_2611_20987.conjugateOrderPreservingEquiv`,
  `Papers.arxiv_2611_20987.mem_conjugateOrderPreservingMonoid_iff_monotone_shifted`: the conjugate
  submonoids $O_n^k = a^{-k} O_n a^k \le \mathrm{OP}_n$, their isomorphism
  $\varphi_k : O_n \simeq^* O_n^k$, and their characterization as monotone mappings under the
  shifted order $\le_k$.
- `Papers.arxiv_2611_20987.semigroupInverseSet`,
  `Papers.arxiv_2611_20987.mem_orderPreservingMonoid_of_greenR_of_idem`,
  `Papers.arxiv_2611_20987.orderPreservingMonoid_greenR_of_greenR`,
  `Papers.arxiv_2611_20987.conjugateOrderPreservingEquivGreenRIdem`,
  `Papers.arxiv_2611_20987.natCard_idempotents_greenR_cyclicShift_pow_mul`: invariance of
  $\mathcal{R}$-class idempotent counts between $O_n$ and $\mathrm{OP}_n$.
- `Papers.arxiv_2611_20987.semigroupInverseEquivProd`,
  `Papers.arxiv_2611_20987.nonempty_semigroupInverse_equiv_prod`,
  `Papers.arxiv_2611_20987.natCard_semigroupInverse`,
  `Papers.arxiv_2611_20987.exists_natCard_semigroupInverse_lt`,
  `Papers.arxiv_2611_20987.exists_semigroupInverse_ne_mul_cyclicShift_inv`,
  `Papers.arxiv_2611_20987.fin3InverseExample_spec`: general semigroup identity
  $|V^S(a)| = |E(L_a^S)| \cdot |E(R_a^S)|$, strictness $|V^{O_n}(f)| < |V^{\mathrm{OP}_n}(a^m f)|$
  for $n \ge 3$, and the $n = 3$ witness.
- `Papers.arxiv_2611_20987.conjugateOrderPreservingUnion`,
  `Papers.arxiv_2611_20987.fixedPoint_cyclicShiftConjAut_iff`,
  `Papers.arxiv_2611_20987.exists_fixedPoint_of_mem_conjugateOrderPreservingUnion`: the union
  $U = \bigcup_{k=0}^{n-1} O_n^k$ and fixed-point transfer for $O_n^k$.

## Source correspondence

- `main.tex` (`arXiv:2611.20987v1`):
  - Section 4 (`lines 696–720`, `\label{lem:4.1}`): `Papers.arxiv_2611_20987.cyclicShiftUnit`,
    `Papers.arxiv_2611_20987.conjugateOrderPreservingMonoid`,
    `Papers.arxiv_2611_20987.conjugateOrderPreservingEquiv`.
  - Section 4 (`lines 721–735`, Proposition 4.2):
    `Papers.arxiv_2611_20987.mem_conjugateOrderPreservingMonoid_iff_monotone_shifted`.
  - Section 4 (`lines 748–761`, `\label{lem:4.3}`):
    `Papers.arxiv_2611_20987.mem_orderPreservingMonoid_of_greenR_of_idem`,
    `Papers.arxiv_2611_20987.orderPreservingMonoid_greenR_of_greenR`.
  - Section 4 (`lines 763–775`, `\label{lem:4.4}`):
    `Papers.arxiv_2611_20987.conjugateOrderPreservingEquivGreenRIdem`.
  - Section 4 (`lines 779–787`, Theorem 4.5):
    `Papers.arxiv_2611_20987.natCard_idempotents_greenR_cyclicShift_pow_mul`.
  - Section 4 (`lines 789–806`, strictness and $n = 3$ example):
    `Papers.arxiv_2611_20987.natCard_idempotents_greenL_le`,
    `Papers.arxiv_2611_20987.exists_natCard_idempotents_greenL_lt`,
    `Papers.arxiv_2611_20987.semigroupInverseEquivProd`,
    `Papers.arxiv_2611_20987.nonempty_semigroupInverse_equiv_prod`,
    `Papers.arxiv_2611_20987.natCard_semigroupInverse`,
    `Papers.arxiv_2611_20987.exists_natCard_semigroupInverse_lt`,
    `Papers.arxiv_2611_20987.exists_semigroupInverse_ne_mul_cyclicShift_inv`,
    `Papers.arxiv_2611_20987.fin3InverseExample_spec`.
  - Section 4 (`lines 812–822`, Lemma 4.6):
    `Papers.arxiv_2611_20987.exists_fixedPoint_of_mem_orderPreservingMonoid` (in
    `OrderPreserving.lean`).
  - Section 4 (`lines 824–833`, `\label{lem:4.7}`):
    `Papers.arxiv_2611_20987.conjugateOrderPreservingUnion`,
    `Papers.arxiv_2611_20987.fixedPoint_cyclicShiftConjAut_iff`,
    `Papers.arxiv_2611_20987.exists_fixedPoint_of_mem_conjugateOrderPreservingUnion`.
-/

@[expose] public section

namespace Papers.arxiv_2611_20987

open Semigroup hiding IsRegular

section ConjugateOrderPreserving

/-- The cyclic shift $a = (1\,2\,\cdots\,n)$ as a unit in `(Function.End (Fin n))ᵐᵒᵖ`. -/
def cyclicShiftUnit (n : ℕ) : ((Function.End (Fin n))ᵐᵒᵖ)ˣ where
  val := cyclicShift n
  inv := MulOpposite.op fun x : Fin n ↦ have : NeZero n := ⟨x.pos.ne'⟩; x - 1
  val_inv := MulOpposite.unop_injective (funext fun x ↦ by
    have : NeZero n := ⟨x.pos.ne'⟩
    change (x + 1) - 1 = x
    simp)
  inv_val := MulOpposite.unop_injective (funext fun x ↦ by
    have : NeZero n := ⟨x.pos.ne'⟩
    change (x - 1) + 1 = x
    simp)

@[simp]
theorem cyclicShiftUnit_val (n : ℕ) :
    (cyclicShiftUnit n).val = cyclicShift n :=
  rfl

@[simp]
theorem cyclicShiftUnit_inv_apply {n : ℕ} [NeZero n] (x : Fin n) :
    (cyclicShiftUnit n)⁻¹.val.unop x = x - 1 :=
  rfl

/-- For `n ≥ 1`, `(cyclicShiftUnit n)⁻¹.val` equals `cyclicShift n ^ (n - 1)`. -/
theorem cyclicShiftUnit_inv_eq_pow {n : ℕ} [NeZero n] :
    (cyclicShiftUnit n)⁻¹.val = cyclicShift n ^ (n - 1) := by
  have hn : 1 ≤ n := NeZero.pos n
  calc (cyclicShiftUnit n)⁻¹.val
      = (cyclicShiftUnit n)⁻¹.val * cyclicShift n ^ n := by
        rw [cyclicShift_pow_n, mul_one]
    _ = (cyclicShiftUnit n)⁻¹.val * (cyclicShift n * cyclicShift n ^ (n - 1)) := by
        rw [← pow_succ', Nat.sub_add_cancel hn]
    _ = ((cyclicShiftUnit n)⁻¹.val * (cyclicShiftUnit n).val) * cyclicShift n ^ (n - 1) := by
        simp [mul_assoc]
    _ = cyclicShift n ^ (n - 1) := by
        rw [← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]

/-- Powers of `(cyclicShiftUnit n)⁻¹.val` belong to `cyclicShiftSubmonoid n` for `n ≥ 1`. -/
theorem cyclicShiftUnit_inv_pow_mem_cyclicShiftSubmonoid {n : ℕ} [NeZero n] (k : ℕ) :
    (cyclicShiftUnit n)⁻¹.val ^ k ∈ cyclicShiftSubmonoid n := by
  rw [cyclicShiftUnit_inv_eq_pow, ← pow_mul]
  exact (cyclicShiftSubmonoid n).pow_mem (Submonoid.mem_powers _) _

/-- Evaluation of `((cyclicShiftUnit n)⁻¹.val ^ k).unop` on `Fin n` for `n ≥ 1`. -/
@[simp]
theorem cyclicShiftUnit_inv_pow_unop {n : ℕ} [NeZero n] (k : ℕ) (x : Fin n) :
    ((cyclicShiftUnit n)⁻¹.val ^ k).unop x = x - Fin.ofNat n k := by
  induction k generalizing x with
  | zero =>
    change x = x - Fin.ofNat n 0
    have h0 : Fin.ofNat n 0 = 0 := by ext; simp
    rw [h0, sub_zero]
  | succ k ih =>
    rw [pow_succ, MulOpposite.unop_mul]
    change (cyclicShiftUnit n)⁻¹.val.unop (((cyclicShiftUnit n)⁻¹.val ^ k).unop x) =
      x - Fin.ofNat n (k + 1)
    rw [cyclicShiftUnit_inv_apply, ih]
    have hsucc : Fin.ofNat n (k + 1) = Fin.ofNat n k + 1 := by
      ext
      simp [Fin.val_add, Nat.add_mod]
    rw [hsucc, sub_add_eq_sub_sub]

/-- `(cyclicShiftUnit n)⁻¹.val` belongs to `orientationPreservingMonoid n`. -/
theorem cyclicShiftUnit_inv_mem_orientationPreservingMonoid (n : ℕ) :
    (cyclicShiftUnit n)⁻¹.val ∈ orientationPreservingMonoid n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact isCyclicSeq_zero _
  · have : NeZero n := ⟨hn.ne'⟩
    rw [cyclicShiftUnit_inv_eq_pow]
    exact (orientationPreservingMonoid n).pow_mem (cyclicShift_mem_orientationPreservingMonoid n) _

/-- Conjugation automorphism $f \mapsto a^{-k} f a^k$ on `(Function.End (Fin n))ᵐᵒᵖ`. -/
def cyclicShiftConjAut (n k : ℕ) : MulAut (Function.End (Fin n))ᵐᵒᵖ where
  toFun f := (cyclicShiftUnit n)⁻¹.val ^ k * f * cyclicShift n ^ k
  invFun f := cyclicShift n ^ k * f * (cyclicShiftUnit n)⁻¹.val ^ k
  left_inv f := by
    have h2 : cyclicShift n ^ k * (cyclicShiftUnit n)⁻¹.val ^ k = 1 := by
      simpa only [Units.val_mul, Units.val_pow_eq_pow_val, cyclicShiftUnit_val, Units.val_one]
        using congrArg Units.val (by rw [inv_pow, mul_inv_cancel] :
          (cyclicShiftUnit n) ^ k * (cyclicShiftUnit n)⁻¹ ^ k = 1)
    calc cyclicShift n ^ k * ((cyclicShiftUnit n)⁻¹.val ^ k * f * cyclicShift n ^ k) *
          (cyclicShiftUnit n)⁻¹.val ^ k
        = (cyclicShift n ^ k * (cyclicShiftUnit n)⁻¹.val ^ k) * f *
            (cyclicShift n ^ k * (cyclicShiftUnit n)⁻¹.val ^ k) := by simp only [mul_assoc]
      _ = f := by rw [h2, one_mul, mul_one]
  right_inv f := by
    have h1 : (cyclicShiftUnit n)⁻¹.val ^ k * cyclicShift n ^ k = 1 := by
      simpa only [Units.val_mul, Units.val_pow_eq_pow_val, cyclicShiftUnit_val, Units.val_one]
        using congrArg Units.val (by rw [inv_pow, inv_mul_cancel] :
          (cyclicShiftUnit n)⁻¹ ^ k * (cyclicShiftUnit n) ^ k = 1)
    calc (cyclicShiftUnit n)⁻¹.val ^ k *
            (cyclicShift n ^ k * f * (cyclicShiftUnit n)⁻¹.val ^ k) *
          cyclicShift n ^ k
        = ((cyclicShiftUnit n)⁻¹.val ^ k * cyclicShift n ^ k) * f *
            ((cyclicShiftUnit n)⁻¹.val ^ k * cyclicShift n ^ k) := by simp only [mul_assoc]
      _ = f := by rw [h1, one_mul, mul_one]
  map_mul' f g := by
    have h2 : cyclicShift n ^ k * (cyclicShiftUnit n)⁻¹.val ^ k = 1 := by
      simpa only [Units.val_mul, Units.val_pow_eq_pow_val, cyclicShiftUnit_val, Units.val_one]
        using congrArg Units.val (by rw [inv_pow, mul_inv_cancel] :
          (cyclicShiftUnit n) ^ k * (cyclicShiftUnit n)⁻¹ ^ k = 1)
    calc (cyclicShiftUnit n)⁻¹.val ^ k * (f * g) * cyclicShift n ^ k
        = (cyclicShiftUnit n)⁻¹.val ^ k * f *
            ((cyclicShift n ^ k * (cyclicShiftUnit n)⁻¹.val ^ k) * g) * cyclicShift n ^ k := by
          rw [h2, one_mul]; simp only [mul_assoc]
      _ = ((cyclicShiftUnit n)⁻¹.val ^ k * f * cyclicShift n ^ k) *
            ((cyclicShiftUnit n)⁻¹.val ^ k * g * cyclicShift n ^ k) := by
          simp only [mul_assoc]

/-- Definitional unfolding of `Papers.arxiv_2611_20987.cyclicShiftConjAut`. -/
@[simp, grind =]
theorem cyclicShiftConjAut_apply (n k : ℕ) (f : (Function.End (Fin n))ᵐᵒᵖ) :
    cyclicShiftConjAut n k f =
      (cyclicShiftUnit n)⁻¹.val ^ k * f * cyclicShift n ^ k :=
  rfl

@[simp, grind =]
theorem cyclicShiftConjAut_symm_apply (n k : ℕ) (f : (Function.End (Fin n))ᵐᵒᵖ) :
    (cyclicShiftConjAut n k).symm f =
      cyclicShift n ^ k * f * (cyclicShiftUnit n)⁻¹.val ^ k :=
  rfl

/-- Evaluation of `(cyclicShiftConjAut n k f).unop x` when `NeZero n`. -/
theorem cyclicShiftConjAut_unop_apply {n : ℕ} [NeZero n] (k : ℕ)
    (f : (Function.End (Fin n))ᵐᵒᵖ) (x : Fin n) :
    (cyclicShiftConjAut n k f).unop x = f.unop (x - Fin.ofNat n k) + Fin.ofNat n k := by
  rw [cyclicShiftConjAut_apply, MulOpposite.unop_mul, MulOpposite.unop_mul]
  change (cyclicShift n ^ k).unop (f.unop (((cyclicShiftUnit n)⁻¹.val ^ k).unop x)) = _
  rw [cyclicShift_pow_unop, cyclicShiftUnit_inv_pow_unop]

/-- `cyclicShiftConjAut n k` preserves `orientationPreservingMonoid n`. -/
theorem cyclicShiftConjAut_mem_op {n : ℕ} (k : ℕ) {α : (Function.End (Fin n))ᵐᵒᵖ}
    (hα : α ∈ orientationPreservingMonoid n) :
    cyclicShiftConjAut n k α ∈ orientationPreservingMonoid n := by
  rw [cyclicShiftConjAut_apply]
  exact (orientationPreservingMonoid n).mul_mem
    ((orientationPreservingMonoid n).mul_mem
      ((orientationPreservingMonoid n).pow_mem
        (cyclicShiftUnit_inv_mem_orientationPreservingMonoid n) k) hα)
    ((orientationPreservingMonoid n).pow_mem (cyclicShift_mem_orientationPreservingMonoid n) k)

/-- `(cyclicShiftConjAut n k).symm` preserves `orientationPreservingMonoid n`. -/
theorem cyclicShiftConjAut_symm_mem_op {n : ℕ} (k : ℕ) {α : (Function.End (Fin n))ᵐᵒᵖ}
    (hα : α ∈ orientationPreservingMonoid n) :
    (cyclicShiftConjAut n k).symm α ∈ orientationPreservingMonoid n := by
  rw [cyclicShiftConjAut_symm_apply]
  exact (orientationPreservingMonoid n).mul_mem
    ((orientationPreservingMonoid n).mul_mem
      ((orientationPreservingMonoid n).pow_mem (cyclicShift_mem_orientationPreservingMonoid n) k)
      hα)
    ((orientationPreservingMonoid n).pow_mem
      (cyclicShiftUnit_inv_mem_orientationPreservingMonoid n) k)

/-- The conjugate submonoid $O_n^k = \{a^{-k} f a^k : f \in O_n\}$ of
`(Function.End (Fin n))ᵐᵒᵖ`. -/
def conjugateOrderPreservingMonoid (n k : ℕ) : Submonoid (Function.End (Fin n))ᵐᵒᵖ :=
  (orderPreservingMonoid n).map (cyclicShiftConjAut n k).toMonoidHom

/-- Definitional unfolding of `Papers.arxiv_2611_20987.conjugateOrderPreservingMonoid`. -/
lemma conjugateOrderPreservingMonoid_def (n k : ℕ) :
    conjugateOrderPreservingMonoid n k =
      (orderPreservingMonoid n).map (cyclicShiftConjAut n k).toMonoidHom :=
  rfl

/-- Membership characterization for `Papers.arxiv_2611_20987.conjugateOrderPreservingMonoid`. -/
@[simp, grind =]
theorem mem_conjugateOrderPreservingMonoid_iff {n k : ℕ}
    {α : (Function.End (Fin n))ᵐᵒᵖ} :
    α ∈ conjugateOrderPreservingMonoid n k ↔
      ∃ f ∈ orderPreservingMonoid n, cyclicShiftConjAut n k f = α :=
  Submonoid.mem_map

/-- At `k = 0`, $O_n^0 = O_n$. -/
@[simp]
theorem conjugateOrderPreservingMonoid_zero (n : ℕ) :
    conjugateOrderPreservingMonoid n 0 = orderPreservingMonoid n := by
  ext α
  simp

/-- Periodicity of $O_n^k$ modulo `n` when `n ≥ 1`. -/
theorem conjugateOrderPreservingMonoid_mod {n : ℕ} [NeZero n] (k : ℕ) :
    conjugateOrderPreservingMonoid n (k % n) = conjugateOrderPreservingMonoid n k := by
  have hpow : cyclicShift n ^ (k % n) = cyclicShift n ^ k := by
    calc cyclicShift n ^ (k % n)
        = (1 : (Function.End (Fin n))ᵐᵒᵖ) ^ (k / n) * cyclicShift n ^ (k % n) := by simp
      _ = (cyclicShift n ^ n) ^ (k / n) * cyclicShift n ^ (k % n) := by rw [cyclicShift_pow_n]
      _ = cyclicShift n ^ (n * (k / n) + k % n) := by rw [pow_add, pow_mul]
      _ = cyclicShift n ^ k := by rw [Nat.div_add_mod]
  have hunit : (cyclicShiftUnit n) ^ (k % n) = (cyclicShiftUnit n) ^ k :=
    Units.ext (by simpa only [Units.val_pow_eq_pow_val, cyclicShiftUnit_val] using hpow)
  have hinv : (cyclicShiftUnit n)⁻¹.val ^ (k % n) = (cyclicShiftUnit n)⁻¹.val ^ k := by
    have hu := congrArg (fun u : ((Function.End (Fin n))ᵐᵒᵖ)ˣ ↦ (u⁻¹).val) hunit
    simpa only [← inv_pow, Units.val_pow_eq_pow_val] using hu
  have haut : cyclicShiftConjAut n (k % n) = cyclicShiftConjAut n k := by
    ext α
    simp only [cyclicShiftConjAut_apply, hpow, hinv]
  rw [conjugateOrderPreservingMonoid_def, haut, ← conjugateOrderPreservingMonoid_def]

/-- Every conjugate submonoid $O_n^k$ is contained in $\mathrm{OP}_n$. -/
theorem conjugateOrderPreservingMonoid_le_orientationPreservingMonoid (n k : ℕ) :
    conjugateOrderPreservingMonoid n k ≤ orientationPreservingMonoid n := by
  rintro α ⟨f, hf, rfl⟩
  exact cyclicShiftConjAut_mem_op k (orderPreservingMonoid_le_orientationPreservingMonoid n hf)

/-- The canonical isomorphism $\varphi_k : O_n \simeq^* O_n^k$ given by conjugation
$f \mapsto a^{-k} f a^k$. -/
def conjugateOrderPreservingEquiv (n k : ℕ) :
    orderPreservingMonoid n ≃* conjugateOrderPreservingMonoid n k where
  toFun f := ⟨cyclicShiftConjAut n k f.1, f.1, f.2, rfl⟩
  invFun g := ⟨(cyclicShiftConjAut n k).symm g.1, by
    obtain ⟨f, hf, hfg⟩ := mem_conjugateOrderPreservingMonoid_iff.mp g.2
    rw [← hfg, MulEquiv.symm_apply_apply]
    exact hf⟩
  left_inv f := Subtype.ext ((cyclicShiftConjAut n k).symm_apply_apply f.1)
  right_inv g := Subtype.ext ((cyclicShiftConjAut n k).apply_symm_apply g.1)
  map_mul' f₁ f₂ := Subtype.ext (map_mul (cyclicShiftConjAut n k) f₁.1 f₂.1)

@[simp]
theorem conjugateOrderPreservingEquiv_apply (n k : ℕ) (f : orderPreservingMonoid n) :
    (conjugateOrderPreservingEquiv n k f : (Function.End (Fin n))ᵐᵒᵖ) =
      cyclicShiftConjAut n k f.1 :=
  rfl

/-- $O_n^k$ consists precisely of the self-maps of `Fin n` that are monotone with respect
to `shiftedLinearOrder (Fin.ofNat n k)`. -/
theorem mem_conjugateOrderPreservingMonoid_iff_monotone_shifted {n : ℕ} [NeZero n] (k : ℕ)
    {α : (Function.End (Fin n))ᵐᵒᵖ} :
    α ∈ conjugateOrderPreservingMonoid n k ↔
      @Monotone (Fin n) (Fin n)
        (shiftedLinearOrder (Fin.ofNat n k)).toPreorder
        (shiftedLinearOrder (Fin.ofNat n k)).toPreorder α.unop := by
  let r : Fin n := Fin.ofNat n k
  constructor
  · rintro ⟨f, hf, rfl⟩ i j hij
    change (cyclicShiftConjAut n k f).unop i - r ≤ (cyclicShiftConjAut n k f).unop j - r
    rw [cyclicShiftConjAut_unop_apply, cyclicShiftConjAut_unop_apply,
      add_sub_cancel_right, add_sub_cancel_right]
    exact hf hij
  · intro hmono
    refine ⟨(cyclicShiftConjAut n k).symm α, ?_, (cyclicShiftConjAut n k).apply_symm_apply α⟩
    intro u v huv
    change ((cyclicShiftConjAut n k).symm α).unop u ≤
      ((cyclicShiftConjAut n k).symm α).unop v
    rw [cyclicShiftConjAut_symm_apply, MulOpposite.unop_mul, MulOpposite.unop_mul]
    change ((cyclicShiftUnit n)⁻¹.val ^ k).unop (α.unop ((cyclicShift n ^ k).unop u)) ≤
      ((cyclicShiftUnit n)⁻¹.val ^ k).unop (α.unop ((cyclicShift n ^ k).unop v))
    rw [cyclicShiftUnit_inv_pow_unop, cyclicShiftUnit_inv_pow_unop,
      cyclicShift_pow_unop, cyclicShift_pow_unop]
    refine hmono ?_
    change (u + r) - r ≤ (v + r) - r
    simpa only [add_sub_cancel_right] using huv

/-- Shifted-order characterization of $O_n^{k.\mathrm{val}}$ for `k : Fin n`. -/
theorem mem_conjugateOrderPreservingMonoid_iff_monotone_shifted_fin {n : ℕ} [NeZero n]
    (k : Fin n) {α : (Function.End (Fin n))ᵐᵒᵖ} :
    α ∈ conjugateOrderPreservingMonoid n k.val ↔
      @Monotone (Fin n) (Fin n)
        (shiftedLinearOrder k).toPreorder
        (shiftedLinearOrder k).toPreorder α.unop := by
  have hk : Fin.ofNat n k.val = k := Fin.ext (Nat.mod_eq_of_lt k.isLt)
  have h := mem_conjugateOrderPreservingMonoid_iff_monotone_shifted (n := n) k.val (α := α)
  rw [hk] at h
  exact h

end ConjugateOrderPreserving

section SemigroupInversesAndGreenR

/-- The set $V^S(a)$ of semigroup inverses of `a` in `S`. -/
def semigroupInverseSet {S : Type*} [Semigroup S] (a : S) : Set S :=
  {x | IsSemigroupInverse a x}

/-- Definitional unfolding of `Papers.arxiv_2611_20987.semigroupInverseSet`. -/
lemma semigroupInverseSet_def {S : Type*} [Semigroup S] (a : S) :
    semigroupInverseSet a = {x | IsSemigroupInverse a x} :=
  rfl

/-- Membership characterization for `Papers.arxiv_2611_20987.semigroupInverseSet`. -/
@[simp, grind =]
theorem mem_semigroupInverseSet_iff {S : Type*} [Semigroup S] {a x : S} :
    x ∈ semigroupInverseSet a ↔ IsSemigroupInverse a x :=
  Iff.rfl

/-- Any idempotent $e \in E(\mathrm{OP}_n)$ that is $\mathcal{R}$-related in $\mathrm{OP}_n$
to some $g \in O_n$ actually belongs to $O_n$. -/
theorem mem_orderPreservingMonoid_of_greenR_of_idem {n : ℕ}
    {g : orderPreservingMonoid n} {e : orientationPreservingMonoid n}
    (he : IsIdempotentElem e)
    (hRe : GreenR e ⟨g.1, orderPreservingMonoid_le_orientationPreservingMonoid n g.2⟩) :
    e.1 ∈ orderPreservingMonoid n := by
  rw [orientationPreservingMonoid_greenR_iff_ker_eq] at hRe
  have hker : ∀ u v : Fin n, e.1.unop u = e.1.unop v ↔ g.1.unop u = g.1.unop v :=
    Setoid.ext_iff.mp hRe
  have he_idem : ∀ x : Fin n, e.1.unop (e.1.unop x) = e.1.unop x :=
    congrFun (congrArg (fun γ : orientationPreservingMonoid n ↦ γ.1.unop) he.eq)
  intro i j hij
  change e.1.unop i ≤ e.1.unop j
  by_cases heq : e.1.unop i = e.1.unop j
  · exact heq.le
  · have hg_lt : g.1.unop i < g.1.unop j :=
      lt_of_le_of_ne (g.2 hij) fun hg ↦ heq ((hker i j).mpr hg)
    by_contra hnot
    rw [not_le] at hnot
    have hgi : g.1.unop (e.1.unop i) = g.1.unop i := (hker (e.1.unop i) i).mp (he_idem i)
    have hgj : g.1.unop (e.1.unop j) = g.1.unop j := (hker (e.1.unop j) j).mp (he_idem j)
    have hgle : g.1.unop (e.1.unop j) ≤ g.1.unop (e.1.unop i) := g.2 hnot.le
    rw [hgi, hgj] at hgle
    exact (not_le_of_gt hg_lt) hgle

/-- If $e \in E(\mathrm{OP}_n)$ satisfies $e \mathrel{\mathcal{R}}^{\mathrm{OP}_n} g$ for
$g \in O_n$, then $e \in O_n$ and $e \mathrel{\mathcal{R}}^{O_n} g$. -/
theorem orderPreservingMonoid_greenR_of_greenR {n : ℕ}
    {g : orderPreservingMonoid n} {e : orientationPreservingMonoid n}
    (he : IsIdempotentElem e)
    (hRe : GreenR e ⟨g.1, orderPreservingMonoid_le_orientationPreservingMonoid n g.2⟩) :
    ∃ heO : e.1 ∈ orderPreservingMonoid n, GreenR ⟨e.1, heO⟩ g := by
  have heO : e.1 ∈ orderPreservingMonoid n := mem_orderPreservingMonoid_of_greenR_of_idem he hRe
  refine ⟨heO, ?_⟩
  rw [(isRegularSubsemigroup_orderPreservingMonoid n).greenR_iff]
  exact (isRegularSubsemigroup_orientationPreservingMonoid n).greenR_iff.mp hRe

/-- Conjugation $\varphi_k$ restricts to a bijection between $E(R_f^{O_n})$ and
$E(R_{a^{-k} f a^k}^{\mathrm{OP}_n})$. -/
def conjugateOrderPreservingEquivGreenRIdem (n k : ℕ) (f : orderPreservingMonoid n) :
    {e : orderPreservingMonoid n // IsIdempotentElem e ∧ GreenR e f} ≃
      {e : orientationPreservingMonoid n //
        IsIdempotentElem e ∧
          GreenR e ⟨cyclicShiftConjAut n k f.1,
            cyclicShiftConjAut_mem_op k
              (orderPreservingMonoid_le_orientationPreservingMonoid n f.2)⟩} where
  toFun e :=
    ⟨⟨cyclicShiftConjAut n k e.1.1,
      cyclicShiftConjAut_mem_op k (orderPreservingMonoid_le_orientationPreservingMonoid n e.1.2)⟩,
      Subtype.ext (by
        change cyclicShiftConjAut n k e.1.1 * cyclicShiftConjAut n k e.1.1 =
          cyclicShiftConjAut n k e.1.1
        rw [← map_mul, show e.1.1 * e.1.1 = e.1.1 from
          congrArg (fun x : orderPreservingMonoid n ↦ x.1) e.2.1.eq]),
      by
        rw [(isRegularSubsemigroup_orientationPreservingMonoid n).greenR_iff]
        rw [(cyclicShiftConjAut n k).greenR_iff]
        exact (isRegularSubsemigroup_orderPreservingMonoid n).greenR_iff.mp e.2.2⟩
  invFun e :=
    let e' : orientationPreservingMonoid n :=
      ⟨(cyclicShiftConjAut n k).symm e.1.1, cyclicShiftConjAut_symm_mem_op k e.1.2⟩
    have he'_idem : IsIdempotentElem e' := Subtype.ext (by
      change (cyclicShiftConjAut n k).symm e.1.1 * (cyclicShiftConjAut n k).symm e.1.1 =
        (cyclicShiftConjAut n k).symm e.1.1
      rw [← map_mul, show e.1.1 * e.1.1 = e.1.1 from
        congrArg (fun x : orientationPreservingMonoid n ↦ x.1) e.2.1.eq])
    have he'_R : GreenR e'
        ⟨f.1, orderPreservingMonoid_le_orientationPreservingMonoid n f.2⟩ := by
      rw [(isRegularSubsemigroup_orientationPreservingMonoid n).greenR_iff]
      have hR1 := (isRegularSubsemigroup_orientationPreservingMonoid n).greenR_iff.mp e.2.2
      have hR2 := (cyclicShiftConjAut n k).symm.greenR_iff.mpr hR1
      simpa only [MulEquiv.symm_apply_apply] using hR2
    have he'O : e'.1 ∈ orderPreservingMonoid n :=
      mem_orderPreservingMonoid_of_greenR_of_idem he'_idem he'_R
    have he'RO : GreenR ⟨e'.1, he'O⟩ f :=
      (orderPreservingMonoid_greenR_of_greenR he'_idem he'_R).2
    ⟨⟨e'.1, he'O⟩, Subtype.ext (congrArg (fun x : orientationPreservingMonoid n ↦ x.1)
      he'_idem.eq), he'RO⟩
  left_inv e := Subtype.ext (Subtype.ext ((cyclicShiftConjAut n k).symm_apply_apply e.1.1))
  right_inv e := Subtype.ext (Subtype.ext ((cyclicShiftConjAut n k).apply_symm_apply e.1.1))

private lemma greenR_mul_unit_of_mem {n : ℕ} (α : orientationPreservingMonoid n)
    {u : ((Function.End (Fin n))ᵐᵒᵖ)ˣ} (hu : u.val ∈ orientationPreservingMonoid n)
    (hu_inv : u⁻¹.val ∈ orientationPreservingMonoid n) :
    GreenR α ⟨α.1 * u.val, (orientationPreservingMonoid n).mul_mem α.2 hu⟩ := by
  rw [(isRegularSubsemigroup_orientationPreservingMonoid n).greenR_iff]
  refine ⟨⟨(⟨u⁻¹.val, hu_inv⟩ : orientationPreservingMonoid n), ?_⟩,
    ⟨(⟨u.val, hu⟩ : orientationPreservingMonoid n), ?_⟩⟩
  · change (↑(α.1 * u.val) : WithOne (Function.End (Fin n))ᵐᵒᵖ) *
      (↑u⁻¹.val : WithOne (Function.End (Fin n))ᵐᵒᵖ) = ↑α.1
    rw [← WithOne.coe_mul, mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
  · change (↑α.1 : WithOne (Function.End (Fin n))ᵐᵒᵖ) *
      (↑u.val : WithOne (Function.End (Fin n))ᵐᵒᵖ) = ↑(α.1 * u.val)
    rw [← WithOne.coe_mul]

/-- For $n \ge 1$ and $\alpha = a^k f \in \mathrm{OP}_n$ ($f \in O_n$),
$|E(R_f^{O_n})| = |E(R_\alpha^{\mathrm{OP}_n})|$. -/
theorem natCard_idempotents_greenR_cyclicShift_pow_mul {n : ℕ} [NeZero n] (k : ℕ)
    (f : orderPreservingMonoid n) :
    Nat.card {e : orderPreservingMonoid n // IsIdempotentElem e ∧ GreenR e f} =
      Nat.card {e : orientationPreservingMonoid n // IsIdempotentElem e ∧
        GreenR e ⟨cyclicShift n ^ k * f.1, cyclicShift_pow_mul_mem_op k f⟩} := by
  let α : orientationPreservingMonoid n :=
    ⟨cyclicShift n ^ k * f.1, cyclicShift_pow_mul_mem_op k f⟩
  let u : ((Function.End (Fin n))ᵐᵒᵖ)ˣ := (cyclicShiftUnit n)⁻¹ ^ k
  have hu_mem : u.val ∈ orientationPreservingMonoid n := by
    change ((cyclicShiftUnit n)⁻¹ ^ k).val ∈ orientationPreservingMonoid n
    rw [Units.val_pow_eq_pow_val]
    exact (orientationPreservingMonoid n).pow_mem
      (cyclicShiftUnit_inv_mem_orientationPreservingMonoid n) k
  have hu_inv_mem : u⁻¹.val ∈ orientationPreservingMonoid n := by
    change ((cyclicShiftUnit n ^ k : ((Function.End (Fin n))ᵐᵒᵖ)ˣ).val) ∈
      orientationPreservingMonoid n
    rw [Units.val_pow_eq_pow_val, cyclicShiftUnit_val]
    exact (orientationPreservingMonoid n).pow_mem (cyclicShift_mem_orientationPreservingMonoid n) k
  have hR : GreenR α ⟨α.1 * u.val, (orientationPreservingMonoid n).mul_mem α.2 hu_mem⟩ :=
    greenR_mul_unit_of_mem α hu_mem hu_inv_mem
  let p : ℕ := (n - k % n) % n
  have hconj : α.1 * u.val = cyclicShiftConjAut n p f.1 := by
    have hpow_unit : cyclicShiftUnit n ^ k = (cyclicShiftUnit n)⁻¹ ^ p := by
      have hmod_add : k % n + p = if k % n = 0 then 0 else n := by
        dsimp only [p]
        have hklt : k % n < n := Nat.mod_lt k (NeZero.pos n)
        split_ifs with hk0
        · simp [hk0]
        · have hsub_lt : n - k % n < n := Nat.sub_lt (NeZero.pos n) (Nat.pos_of_ne_zero hk0)
          rw [Nat.mod_eq_of_lt hsub_lt]
          omega
      have h1 : cyclicShift n ^ (k % n) = cyclicShift n ^ k := by
        calc cyclicShift n ^ (k % n)
            = (1 : (Function.End (Fin n))ᵐᵒᵖ) ^ (k / n) * cyclicShift n ^ (k % n) := by simp
          _ = (cyclicShift n ^ n) ^ (k / n) * cyclicShift n ^ (k % n) := by rw [cyclicShift_pow_n]
          _ = cyclicShift n ^ (n * (k / n) + k % n) := by rw [pow_add, pow_mul]
          _ = cyclicShift n ^ k := by rw [Nat.div_add_mod]
      have hsum : cyclicShift n ^ (k % n + p) = 1 := by
        rw [hmod_add]
        split_ifs
        · simp
        · exact cyclicShift_pow_n n
      have heq : (cyclicShiftUnit n ^ (k % n)) * (cyclicShiftUnit n ^ p) = 1 := by
        apply Units.ext
        simpa only [Units.val_mul, Units.val_pow_eq_pow_val, cyclicShiftUnit_val, ← pow_add,
          Units.val_one] using hsum
      have hunit_mod : cyclicShiftUnit n ^ (k % n) = cyclicShiftUnit n ^ k :=
        Units.ext (by simpa only [Units.val_pow_eq_pow_val, cyclicShiftUnit_val] using h1)
      rw [← hunit_mod, eq_inv_iff_mul_eq_one.mpr heq, inv_pow]
    have hpow : cyclicShift n ^ k = (cyclicShiftUnit n)⁻¹.val ^ p := by
      have hval := congrArg Units.val hpow_unit
      simpa only [Units.val_pow_eq_pow_val, cyclicShiftUnit_val, ← inv_pow] using hval
    have hpow_inv : u.val = cyclicShift n ^ p := by
      have hu_eq : u = cyclicShiftUnit n ^ p := by
        dsimp only [u]
        rw [inv_pow, hpow_unit, ← inv_pow, inv_inv]
      rw [hu_eq, Units.val_pow_eq_pow_val, cyclicShiftUnit_val]
    rw [cyclicShiftConjAut_apply, ← hpow, hpow_inv]
  have e_trans :
      {e : orientationPreservingMonoid n // IsIdempotentElem e ∧
        GreenR e ⟨cyclicShiftConjAut n p f.1,
          cyclicShiftConjAut_mem_op p
            (orderPreservingMonoid_le_orientationPreservingMonoid n f.2)⟩} ≃
      {e : orientationPreservingMonoid n // IsIdempotentElem e ∧ GreenR e α} :=
    { toFun := fun e ↦ ⟨e.1, e.2.1, e.2.2.trans (by
        have h' : (⟨cyclicShiftConjAut n p f.1,
            cyclicShiftConjAut_mem_op p
              (orderPreservingMonoid_le_orientationPreservingMonoid n f.2)⟩ :
            orientationPreservingMonoid n) =
            ⟨α.1 * u.val, (orientationPreservingMonoid n).mul_mem α.2 hu_mem⟩ :=
          Subtype.ext hconj.symm
        exact (h' ▸ hR).symm)⟩
      invFun := fun e ↦ ⟨e.1, e.2.1, e.2.2.trans (by
        have h' : (⟨cyclicShiftConjAut n p f.1,
            cyclicShiftConjAut_mem_op p
              (orderPreservingMonoid_le_orientationPreservingMonoid n f.2)⟩ :
            orientationPreservingMonoid n) =
            ⟨α.1 * u.val, (orientationPreservingMonoid n).mul_mem α.2 hu_mem⟩ :=
          Subtype.ext hconj.symm
        exact h' ▸ hR)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  exact Nat.card_congr ((conjugateOrderPreservingEquivGreenRIdem n p f).trans e_trans)

/-- Given idempotents $e \in E(L_a^S)$ and $f \in E(R_a^S)$, there is a unique semigroup
inverse $x$ of $a$ with $xa = e$ and $ax = f$. -/
theorem exists_unique_semigroupInverse_of_greenL_greenR {S : Type*} [Semigroup S] {a e f : S}
    (he : IsIdempotentElem e) (hLe : GreenL e a) (hf : IsIdempotentElem f) (hRf : GreenR f a) :
    ∃! x : S, IsSemigroupInverse a x ∧ x * a = e ∧ a * x = f := by
  obtain ⟨u, hu⟩ := hLe.1
  obtain ⟨p, hp⟩ := hRf.1
  have hae : a * e = a := he.mul_eq_left_of_greenLLE hLe.2
  have hfa : f * a = a := hf.mul_eq_right_of_greenRLE hRf.2
  let x : S := mulWithOneRight e p
  have hx_coe : (x : WithOne S) = (e : WithOne S) * p := coe_mulWithOneRight e p
  have hax : a * x = f := WithOne.coe_inj.mp <| by
    calc ((a * x : S) : WithOne S) = (a : WithOne S) * ((e : WithOne S) * p) := by
          rw [WithOne.coe_mul, hx_coe]
      _ = ((a * e : S) : WithOne S) * p := by rw [← mul_assoc, WithOne.coe_mul]
      _ = (a : WithOne S) * p := by rw [hae]
      _ = (f : WithOne S) := hp
  have hxa : x * a = e := WithOne.coe_inj.mp <| by
    calc ((x * a : S) : WithOne S) = ((e : WithOne S) * p) * (a : WithOne S) := by
          rw [WithOne.coe_mul, hx_coe]
      _ = (u * (a : WithOne S)) * p * (a : WithOne S) := by rw [hu]
      _ = u * ((a : WithOne S) * p) * (a : WithOne S) := by simp only [mul_assoc]
      _ = u * ((f * a : S) : WithOne S) := by rw [mul_assoc u, hp, WithOne.coe_mul]
      _ = u * (a : WithOne S) := by rw [hfa]
      _ = (e : WithOne S) := hu
  have hex : e * x = x := WithOne.coe_inj.mp <| by
    calc ((e * x : S) : WithOne S) = (e : WithOne S) * ((e : WithOne S) * p) := by
          rw [WithOne.coe_mul, hx_coe]
      _ = ((e * e : S) : WithOne S) * p := by rw [← mul_assoc, WithOne.coe_mul]
      _ = (x : WithOne S) := by rw [he.eq, ← hx_coe]
  have hx_inv : IsSemigroupInverse a x := isSemigroupInverse_iff.mpr ⟨
    by rw [hax, hfa],
    by rw [hxa, hex]⟩
  refine ⟨x, ⟨hx_inv, hxa, hax⟩, fun y ⟨hy_inv, hya, hay⟩ ↦ ?_⟩
  calc y = y * a * y := (isSemigroupInverse_iff.mp hy_inv).2.symm
    _ = (x * a) * y := by rw [hya, hxa]
    _ = x * (a * y) := mul_assoc x a y
    _ = x * (a * x) := by rw [hay, hax]
    _ = x * a * x := (mul_assoc x a x).symm
    _ = x := (isSemigroupInverse_iff.mp hx_inv).2

/-- In any semigroup $S$ and for any $a \in S$, $x \mapsto (xa, ax)$ is a bijection
$V^S(a) \simeq E(L_a^S) \times E(R_a^S)$. -/
noncomputable def semigroupInverseEquivProd {S : Type*} [Semigroup S] (a : S) :
    {x : S // IsSemigroupInverse a x} ≃
      {e : S // IsIdempotentElem e ∧ GreenL e a} ×
        {f : S // IsIdempotentElem f ∧ GreenR f a} where
  toFun x :=
    let hx := isSemigroupInverse_iff.mp x.2
    ⟨⟨x.1 * a, x.2.mul_left_idempotent, ⟨⟨x.1, (WithOne.coe_mul x.1 a).symm⟩,
        ⟨a, by rw [← WithOne.coe_mul, ← mul_assoc, hx.1]⟩⟩⟩,
      ⟨a * x.1, x.2.mul_right_idempotent, ⟨⟨x.1, (WithOne.coe_mul a x.1).symm⟩,
        ⟨a, by rw [← WithOne.coe_mul, hx.1]⟩⟩⟩⟩
  invFun p :=
    ⟨Classical.choose (exists_unique_semigroupInverse_of_greenL_greenR
        p.1.2.1 p.1.2.2 p.2.2.1 p.2.2.2).exists,
      (Classical.choose_spec (exists_unique_semigroupInverse_of_greenL_greenR
        p.1.2.1 p.1.2.2 p.2.2.1 p.2.2.2).exists).1⟩
  left_inv x := Subtype.ext <| by
    let hx := isSemigroupInverse_iff.mp x.2
    have hL : GreenL (x.1 * a) a := ⟨⟨x.1, (WithOne.coe_mul x.1 a).symm⟩,
      ⟨a, by rw [← WithOne.coe_mul, ← mul_assoc, hx.1]⟩⟩
    have hR : GreenR (a * x.1) a := ⟨⟨x.1, (WithOne.coe_mul a x.1).symm⟩,
      ⟨a, by rw [← WithOne.coe_mul, hx.1]⟩⟩
    have huniq := exists_unique_semigroupInverse_of_greenL_greenR
      x.2.mul_left_idempotent hL x.2.mul_right_idempotent hR
    exact huniq.unique (Classical.choose_spec huniq.exists) ⟨x.2, rfl, rfl⟩
  right_inv p := by
    have hspec := Classical.choose_spec (exists_unique_semigroupInverse_of_greenL_greenR
      p.1.2.1 p.1.2.2 p.2.2.1 p.2.2.2).exists
    exact Prod.ext (Subtype.ext hspec.2.1) (Subtype.ext hspec.2.2)

/-- Existence of a bijection $V^S(a) \simeq E(L_a^S) \times E(R_a^S)$ in any semigroup $S$. -/
theorem nonempty_semigroupInverse_equiv_prod {S : Type*} [Semigroup S] (a : S) :
    Nonempty ({x : S // IsSemigroupInverse a x} ≃
      {e : S // IsIdempotentElem e ∧ GreenL e a} ×
        {f : S // IsIdempotentElem f ∧ GreenR f a}) :=
  ⟨semigroupInverseEquivProd a⟩

/-- In any semigroup $S$ and for any $a \in S$, $|V^S(a)| = |E(L_a^S)| \cdot |E(R_a^S)|$. -/
theorem natCard_semigroupInverse {S : Type*} [Semigroup S] (a : S) :
    Nat.card {x : S // IsSemigroupInverse a x} =
      Nat.card {e : S // IsIdempotentElem e ∧ GreenL e a} *
        Nat.card {f : S // IsIdempotentElem f ∧ GreenR f a} := by
  rw [Nat.card_congr (semigroupInverseEquivProd a), Nat.card_prod]

private lemma finite_opMonoid (n : ℕ) : Finite (orientationPreservingMonoid n) :=
  Finite.of_injective (fun α (x : Fin n) ↦ α.1.unop x) fun _ _ h ↦
    Subtype.ext (MulOpposite.unop_injective (funext (congrFun h)))

private lemma finite_oMonoid (n : ℕ) : Finite (orderPreservingMonoid n) :=
  Finite.of_injective (fun f (x : Fin n) ↦ f.1.unop x) fun _ _ h ↦
    Subtype.ext (MulOpposite.unop_injective (funext (congrFun h)))

private def inclGreenLIdem {n : ℕ} (m : ℕ) (f : orderPreservingMonoid n) :
    {e : orderPreservingMonoid n // IsIdempotentElem e ∧ GreenL e f} →
      {e : orientationPreservingMonoid n // IsIdempotentElem e ∧
        GreenL e ⟨cyclicShift n ^ m * f.1, cyclicShift_pow_mul_mem_op m f⟩} :=
  fun e ↦ ⟨⟨e.1.1, orderPreservingMonoid_le_orientationPreservingMonoid n e.1.2⟩,
    Subtype.ext (congrArg (fun x : orderPreservingMonoid n ↦ x.1) e.2.1.eq),
    by
      have h1 : GreenL
          (⟨e.1.1, orderPreservingMonoid_le_orientationPreservingMonoid n e.1.2⟩ :
            orientationPreservingMonoid n)
          ⟨f.1, orderPreservingMonoid_le_orientationPreservingMonoid n f.2⟩ :=
        (isRegularSubsemigroup_orientationPreservingMonoid n).greenL_iff.mpr
          ((isRegularSubsemigroup_orderPreservingMonoid n).greenL_iff.mp e.2.2)
      have h2 := (orientationPreservingMonoid_greenL_iff_orderPreservingMonoid 0 m f f).mpr
        (GreenL.refl f)
      have hf0 : (⟨cyclicShift n ^ 0 * f.1, cyclicShift_pow_mul_mem_op 0 f⟩ :
          orientationPreservingMonoid n) =
          ⟨f.1, orderPreservingMonoid_le_orientationPreservingMonoid n f.2⟩ := by
        ext1; simp
      rw [hf0] at h2
      exact h1.trans h2⟩

private lemma inclGreenLIdem_injective {n : ℕ} (m : ℕ) (f : orderPreservingMonoid n) :
    Function.Injective (inclGreenLIdem m f) := fun _ _ h ↦
  Subtype.ext (Subtype.ext (congrArg (fun x ↦ x.1.1) h))

/-- Inclusion of $E(L_f^{O_n})$ into $E(L_{a^m f}^{\mathrm{OP}_n})$ yields
$|E(L_f^{O_n})| \le |E(L_{a^m f}^{\mathrm{OP}_n})|$. -/
theorem natCard_idempotents_greenL_le {n : ℕ} (m : ℕ) (f : orderPreservingMonoid n) :
    Nat.card {e : orderPreservingMonoid n // IsIdempotentElem e ∧ GreenL e f} ≤
      Nat.card {e : orientationPreservingMonoid n // IsIdempotentElem e ∧
        GreenL e ⟨cyclicShift n ^ m * f.1, cyclicShift_pow_mul_mem_op m f⟩} := by
  have : Finite (orientationPreservingMonoid n) := finite_opMonoid n
  exact Nat.card_le_card_of_injective (inclGreenLIdem m f) (inclGreenLIdem_injective m f)

private def strictWitnessF (n : ℕ) (hn : 3 ≤ n) : orderPreservingMonoid n where
  val := MulOpposite.op (α := Function.End (Fin n)) fun x : Fin n ↦
    if x.1 = 0 then (⟨0, by omega⟩ : Fin n) else ⟨1, by omega⟩
  property := fun x y hxy ↦ by
    change (if x.1 = 0 then (⟨0, by omega⟩ : Fin n) else ⟨1, by omega⟩) ≤
      (if y.1 = 0 then (⟨0, by omega⟩ : Fin n) else ⟨1, by omega⟩)
    by_cases hx : x.1 = 0 <;> by_cases hy : y.1 = 0
    · simp [hx, hy]
    · simp [hx, hy]
    · have : x.1 ≤ y.1 := hxy; omega
    · simp [hx, hy]

private def strictWitnessBeta (n : ℕ) (hn : 3 ≤ n) : orientationPreservingMonoid n where
  val := MulOpposite.op (α := Function.End (Fin n)) fun x : Fin n ↦
    if x.1 = 1 then ⟨1, by omega⟩ else (⟨0, by omega⟩ : Fin n)
  property := by
    have : NeZero n := ⟨by omega⟩
    rw [mem_orientationPreservingMonoid_iff]
    change IsCyclicSeq fun x : Fin n ↦
      if x.1 = 1 then ⟨1, by omega⟩ else (⟨0, by omega⟩ : Fin n)
    rw [isCyclicSeq_iff]
    have hdrop : ∀ i : Fin n,
        (if (i + 1).1 = 1 then (⟨1, by omega⟩ : Fin n) else ⟨0, by omega⟩) <
          (if i.1 = 1 then (⟨1, by omega⟩ : Fin n) else ⟨0, by omega⟩) →
        i = ⟨1, by omega⟩ := fun i hi ↦ by
      by_cases h1 : i.1 = 1
      · exact Fin.ext h1
      · exfalso
        by_cases h2 : (i + 1).1 = 1
        · simp [h1, h2] at hi
        · simp [h1, h2] at hi
    intro i j hi hj
    exact (hdrop i hi).trans (hdrop j hj).symm

private lemma strictWitnessBeta_not_mem_O (n : ℕ) (hn : 3 ≤ n) :
    (strictWitnessBeta n hn).1 ∉ orderPreservingMonoid n := by
  intro hmono
  have hle : (⟨1, by omega⟩ : Fin n) ≤ ⟨2, by omega⟩ := Fin.mk_le_mk.mpr (by omega)
  have h := hmono hle
  change (if (⟨1, by omega⟩ : Fin n).1 = 1 then (⟨1, by omega⟩ : Fin n)
      else ⟨0, by omega⟩) ≤
    (if (⟨2, by omega⟩ : Fin n).1 = 1 then (⟨1, by omega⟩ : Fin n)
      else ⟨0, by omega⟩) at h
  have hval : (1 : ℕ) ≤ 0 := by simpa using Fin.le_def.mp h
  omega

private lemma strictWitnessBeta_isIdempotentElem (n : ℕ) (hn : 3 ≤ n) :
    IsIdempotentElem (strictWitnessBeta n hn) := by
  apply Subtype.ext
  apply MulOpposite.unop_injective
  funext x
  change (if (if x.1 = 1 then (⟨1, by omega⟩ : Fin n) else ⟨0, by omega⟩).1 = 1 then
      (⟨1, by omega⟩ : Fin n) else ⟨0, by omega⟩) =
    if x.1 = 1 then (⟨1, by omega⟩ : Fin n) else ⟨0, by omega⟩
  by_cases hx : x.1 = 1 <;> simp [hx]

private lemma strictWitnessBeta_greenL (n : ℕ) (hn : 3 ≤ n) (m : ℕ) :
    GreenL (strictWitnessBeta n hn)
      ⟨cyclicShift n ^ m * (strictWitnessF n hn).1,
        cyclicShift_pow_mul_mem_op m (strictWitnessF n hn)⟩ := by
  have : NeZero n := ⟨by omega⟩
  have hL0 : GreenL (strictWitnessBeta n hn)
      ⟨(strictWitnessF n hn).1,
        orderPreservingMonoid_le_orientationPreservingMonoid n (strictWitnessF n hn).2⟩ := by
    rw [orientationPreservingMonoid_greenL_iff_range_eq]
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      by_cases hx : x.1 = 1
      · refine ⟨⟨1, by omega⟩, ?_⟩
        change (if (1 : ℕ) = 0 then (⟨0, by omega⟩ : Fin n) else ⟨1, by omega⟩) =
          if x.1 = 1 then ⟨1, by omega⟩ else ⟨0, by omega⟩
        simp [hx]
      · refine ⟨⟨0, by omega⟩, ?_⟩
        change (if (0 : ℕ) = 0 then (⟨0, by omega⟩ : Fin n) else ⟨1, by omega⟩) =
          if x.1 = 1 then ⟨1, by omega⟩ else ⟨0, by omega⟩
        simp [hx]
    · rintro ⟨x, rfl⟩
      by_cases hx : x.1 = 0
      · refine ⟨⟨0, by omega⟩, ?_⟩
        change (if (0 : ℕ) = 1 then (⟨1, by omega⟩ : Fin n) else ⟨0, by omega⟩) =
          if x.1 = 0 then ⟨0, by omega⟩ else ⟨1, by omega⟩
        simp [hx]
      · refine ⟨⟨1, by omega⟩, ?_⟩
        change (if (1 : ℕ) = 1 then (⟨1, by omega⟩ : Fin n) else ⟨0, by omega⟩) =
          if x.1 = 0 then ⟨0, by omega⟩ else ⟨1, by omega⟩
        simp [hx]
  have h2 := (orientationPreservingMonoid_greenL_iff_orderPreservingMonoid 0 m
    (strictWitnessF n hn) (strictWitnessF n hn)).mpr (GreenL.refl _)
  have hf0 : (⟨cyclicShift n ^ 0 * (strictWitnessF n hn).1,
      cyclicShift_pow_mul_mem_op 0 (strictWitnessF n hn)⟩ : orientationPreservingMonoid n) =
      ⟨(strictWitnessF n hn).1,
        orderPreservingMonoid_le_orientationPreservingMonoid n (strictWitnessF n hn).2⟩ := by
    ext1; simp
  rw [hf0] at h2
  exact hL0.trans h2

private lemma strictWitnessBeta_isSemigroupInverse (n : ℕ) (hn : 3 ≤ n) :
    IsSemigroupInverse
      (⟨(strictWitnessF n hn).1,
        orderPreservingMonoid_le_orientationPreservingMonoid n (strictWitnessF n hn).2⟩ :
        orientationPreservingMonoid n)
      (strictWitnessBeta n hn) := by
  rw [isSemigroupInverse_iff]
  constructor
  · apply Subtype.ext
    apply MulOpposite.unop_injective
    funext x
    change (if (if (if x.1 = 0 then (⟨0, by omega⟩ : Fin n) else ⟨1, by omega⟩).1 = 1 then
        (⟨1, by omega⟩ : Fin n) else ⟨0, by omega⟩).1 = 0 then
        (⟨0, by omega⟩ : Fin n) else ⟨1, by omega⟩) =
      if x.1 = 0 then (⟨0, by omega⟩ : Fin n) else ⟨1, by omega⟩
    by_cases hx : x.1 = 0 <;> simp [hx]
  · apply Subtype.ext
    apply MulOpposite.unop_injective
    funext x
    change (if (if (if x.1 = 1 then (⟨1, by omega⟩ : Fin n) else ⟨0, by omega⟩).1 = 0 then
        (⟨0, by omega⟩ : Fin n) else ⟨1, by omega⟩).1 = 1 then
        (⟨1, by omega⟩ : Fin n) else ⟨0, by omega⟩) =
      if x.1 = 1 then (⟨1, by omega⟩ : Fin n) else ⟨0, by omega⟩
    by_cases hx : x.1 = 1 <;> simp [hx]

/-- For all $n \ge 3$, there exists $f \in O_n$ such that
$|E(L_f^{O_n})| < |E(L_{a^m f}^{\mathrm{OP}_n})|$ (and in particular at $m = 0$). -/
theorem exists_natCard_idempotents_greenL_lt {n : ℕ} (hn : 3 ≤ n) (m : ℕ) :
    ∃ f : orderPreservingMonoid n,
      Nat.card {e : orderPreservingMonoid n // IsIdempotentElem e ∧ GreenL e f} <
        Nat.card {e : orientationPreservingMonoid n // IsIdempotentElem e ∧
          GreenL e ⟨cyclicShift n ^ m * f.1, cyclicShift_pow_mul_mem_op m f⟩} := by
  have : Finite (orderPreservingMonoid n) := finite_oMonoid n
  have : Finite (orientationPreservingMonoid n) := finite_opMonoid n
  let f := strictWitnessF n hn
  let β := strictWitnessBeta n hn
  refine ⟨f, ?_⟩
  let target : {e : orientationPreservingMonoid n // IsIdempotentElem e ∧
      GreenL e ⟨cyclicShift n ^ m * f.1, cyclicShift_pow_mul_mem_op m f⟩} :=
    ⟨β, strictWitnessBeta_isIdempotentElem n hn, strictWitnessBeta_greenL n hn m⟩
  have hnot_mem : target ∉ Set.range (inclGreenLIdem m f) := by
    rintro ⟨e, he⟩
    have hval : (e.1.1 : (Function.End (Fin n))ᵐᵒᵖ) = β.1 := congrArg (fun x ↦ x.1.1) he
    exact strictWitnessBeta_not_mem_O n hn (hval ▸ e.1.2)
  have _ : Fintype {e : orderPreservingMonoid n // IsIdempotentElem e ∧ GreenL e f} :=
    Fintype.ofFinite _
  have _ : Fintype {e : orientationPreservingMonoid n // IsIdempotentElem e ∧
      GreenL e ⟨cyclicShift n ^ m * f.1, cyclicShift_pow_mul_mem_op m f⟩} :=
    Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  exact Fintype.card_lt_of_injective_of_notMem (inclGreenLIdem m f)
    (inclGreenLIdem_injective m f) hnot_mem

/-- For all $n \ge 3$, there exists $f \in O_n$ such that
$|V^{O_n}(f)| < |V^{\mathrm{OP}_n}(a^m f)|$. -/
theorem exists_natCard_semigroupInverse_lt {n : ℕ} (hn : 3 ≤ n) (m : ℕ) :
    ∃ f : orderPreservingMonoid n,
      Nat.card {x : orderPreservingMonoid n // IsSemigroupInverse f x} <
        Nat.card {x : orientationPreservingMonoid n // IsSemigroupInverse
          (⟨cyclicShift n ^ m * f.1, cyclicShift_pow_mul_mem_op m f⟩ :
            orientationPreservingMonoid n) x} := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨f, hL⟩ := exists_natCard_idempotents_greenL_lt hn m
  refine ⟨f, ?_⟩
  rw [natCard_semigroupInverse, natCard_semigroupInverse,
    ← natCard_idempotents_greenR_cyclicShift_pow_mul m f]
  obtain ⟨r, hr, hRr⟩ := (isRegular_orderPreservingMonoid n).exists_isIdempotentElem_greenR f
  have : Finite (orderPreservingMonoid n) := finite_oMonoid n
  have hR_pos : 0 < Nat.card {e : orderPreservingMonoid n // IsIdempotentElem e ∧ GreenR e f} :=
    Nat.card_pos_iff.mpr ⟨⟨⟨r, hr, hRr⟩⟩, inferInstance⟩
  exact Nat.mul_lt_mul_of_pos_right hL hR_pos

/-- For all $n \ge 3$ and any $m : \mathbb{N}$, there exists $f \in O_n$ and
$\beta \in V^{\mathrm{OP}_n}(a^m f)$ not of the form $f' a^{-m}$ for any $f' \in V^{O_n}(f)$. -/
theorem exists_semigroupInverse_ne_mul_cyclicShift_inv {n : ℕ} (hn : 3 ≤ n) (m : ℕ) :
    ∃ f : orderPreservingMonoid n, ∃ β : orientationPreservingMonoid n,
      IsSemigroupInverse
        (⟨cyclicShift n ^ m * f.1, cyclicShift_pow_mul_mem_op m f⟩ :
          orientationPreservingMonoid n) β ∧
      ∀ f' : orderPreservingMonoid n, IsSemigroupInverse f f' →
        β.1 ≠ f'.1 * ((cyclicShiftUnit n)⁻¹.val ^ m) := by
  let f := strictWitnessF n hn
  let β₀ := strictWitnessBeta n hn
  let u : (Function.End (Fin n))ᵐᵒᵖ := (cyclicShiftUnit n)⁻¹.val ^ m
  have hu_mem : u ∈ orientationPreservingMonoid n :=
    (orientationPreservingMonoid n).pow_mem
      (cyclicShiftUnit_inv_mem_orientationPreservingMonoid n) m
  let β : orientationPreservingMonoid n :=
    ⟨β₀.1 * u, (orientationPreservingMonoid n).mul_mem β₀.2 hu_mem⟩
  have hua : u * cyclicShift n ^ m = 1 := by
    simpa only [u, Units.val_mul, Units.val_pow_eq_pow_val, cyclicShiftUnit_val, Units.val_one]
      using congrArg Units.val (by rw [inv_pow, inv_mul_cancel] :
        (cyclicShiftUnit n)⁻¹ ^ m * (cyclicShiftUnit n) ^ m = 1)
  have hinv₀ := isSemigroupInverse_iff.mp (strictWitnessBeta_isSemigroupInverse n hn)
  have hfβf : f.1 * β₀.1 * f.1 = f.1 := congrArg (fun x ↦ x.1) hinv₀.1
  have hβfβ : β₀.1 * f.1 * β₀.1 = β₀.1 := congrArg (fun x ↦ x.1) hinv₀.2
  refine ⟨f, β, ?_, ?_⟩
  · rw [isSemigroupInverse_iff]
    constructor <;> apply Subtype.ext
    · change (cyclicShift n ^ m * f.1) * (β₀.1 * u) * (cyclicShift n ^ m * f.1) =
        cyclicShift n ^ m * f.1
      calc (cyclicShift n ^ m * f.1) * (β₀.1 * u) * (cyclicShift n ^ m * f.1)
          = cyclicShift n ^ m * (f.1 * β₀.1 * ((u * cyclicShift n ^ m) * f.1)) := by
            simp only [mul_assoc]
        _ = cyclicShift n ^ m * (f.1 * β₀.1 * f.1) := by rw [hua, one_mul]
        _ = cyclicShift n ^ m * f.1 := by rw [hfβf]
    · change (β₀.1 * u) * (cyclicShift n ^ m * f.1) * (β₀.1 * u) = β₀.1 * u
      calc (β₀.1 * u) * (cyclicShift n ^ m * f.1) * (β₀.1 * u)
          = β₀.1 * ((u * cyclicShift n ^ m) * f.1) * β₀.1 * u := by simp only [mul_assoc]
        _ = (β₀.1 * f.1 * β₀.1) * u := by rw [hua, one_mul]
        _ = β₀.1 * u := by rw [hβfβ]
  · intro f' _ heq
    have hβ_eq : β.1 = β₀.1 * u := rfl
    have hcancel : β₀.1 = f'.1 := by
      calc β₀.1 = (β₀.1 * u) * cyclicShift n ^ m := by rw [mul_assoc, hua, mul_one]
        _ = (f'.1 * u) * cyclicShift n ^ m := by rw [← hβ_eq, heq]
        _ = f'.1 := by rw [mul_assoc, hua, mul_one]
    exact strictWitnessBeta_not_mem_O n hn (hcancel ▸ f'.2)

/-- Explicit $n = 3$ witness $f = (0, 1, 1) \in O_3$. -/
def fin3InverseExampleF : orderPreservingMonoid 3 where
  val := MulOpposite.op (![0, 1, 1] : Function.End (Fin 3))
  property := by
    intro i j hij
    change (![0, 1, 1] : Fin 3 → Fin 3) i ≤ (![0, 1, 1] : Fin 3 → Fin 3) j
    fin_cases i <;> fin_cases j <;> simp_all

/-- Explicit $n = 3$ witness $\beta = (0, 1, 0) \in \mathrm{OP}_3$. -/
def fin3InverseExampleBeta : orientationPreservingMonoid 3 where
  val := MulOpposite.op (![0, 1, 0] : Function.End (Fin 3))
  property := by
    rw [mem_orientationPreservingMonoid_iff]
    change IsCyclicSeq (![0, 1, 0] : Fin 3 → Fin 3)
    rw [isCyclicSeq_iff]
    decide

/-- Verification of the $n = 3$ witness:
$\beta \in E(L_f^{\mathrm{OP}_3}) \cap V^{\mathrm{OP}_3}(f)$ yet $\beta \notin O_3$. -/
theorem fin3InverseExample_spec :
    IsIdempotentElem fin3InverseExampleBeta ∧
      GreenL fin3InverseExampleBeta
        ⟨fin3InverseExampleF.1,
          orderPreservingMonoid_le_orientationPreservingMonoid 3 fin3InverseExampleF.2⟩ ∧
      fin3InverseExampleBeta.1 ∉ orderPreservingMonoid 3 ∧
      IsSemigroupInverse
        (⟨fin3InverseExampleF.1,
          orderPreservingMonoid_le_orientationPreservingMonoid 3 fin3InverseExampleF.2⟩ :
          orientationPreservingMonoid 3)
        fin3InverseExampleBeta := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply Subtype.ext; apply MulOpposite.unop_injective; funext x; fin_cases x <;> decide
  · rw [orientationPreservingMonoid_greenL_iff_range_eq]
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      fin_cases x
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨0, rfl⟩
    · rintro ⟨x, rfl⟩
      fin_cases x
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨1, rfl⟩
  · intro h
    have hle := h (by decide : (1 : Fin 3) ≤ 2)
    change (1 : Fin 3) ≤ 0 at hle
    exact absurd hle (by decide)
  · rw [isSemigroupInverse_iff]
    constructor
    · apply Subtype.ext; apply MulOpposite.unop_injective; funext x; fin_cases x <;> rfl
    · apply Subtype.ext; apply MulOpposite.unop_injective; funext x; fin_cases x <;> rfl

end SemigroupInversesAndGreenR

section ConjugateUnionAndFixedPoints

/-- The union $U = \bigcup_{k=0}^{n-1} O_n^k \subseteq \mathrm{OP}_n$ of all conjugate
submonoids of $O_n$. -/
def conjugateOrderPreservingUnion (n : ℕ) : Set (orientationPreservingMonoid n) :=
  {α | ∃ k : ℕ, α.1 ∈ conjugateOrderPreservingMonoid n k}

/-- Definitional unfolding of `Papers.arxiv_2611_20987.conjugateOrderPreservingUnion`. -/
lemma conjugateOrderPreservingUnion_def (n : ℕ) :
    conjugateOrderPreservingUnion n =
      {α | ∃ k : ℕ, α.1 ∈ conjugateOrderPreservingMonoid n k} :=
  rfl

/-- Membership characterization for `Papers.arxiv_2611_20987.conjugateOrderPreservingUnion`. -/
@[simp, grind =]
theorem mem_conjugateOrderPreservingUnion_iff {n : ℕ} {α : orientationPreservingMonoid n} :
    α ∈ conjugateOrderPreservingUnion n ↔
      ∃ k : ℕ, α.1 ∈ conjugateOrderPreservingMonoid n k :=
  Iff.rfl

/-- For `n ≥ 1`, `conjugateOrderPreservingUnion n` is the union over `Fin n`. -/
theorem conjugateOrderPreservingUnion_eq_iUnion_fin (n : ℕ) [NeZero n] :
    conjugateOrderPreservingUnion n =
      ⋃ k : Fin n, {α : orientationPreservingMonoid n |
        α.1 ∈ conjugateOrderPreservingMonoid n k.val} := by
  ext α
  simp only [mem_conjugateOrderPreservingUnion_iff, Set.mem_iUnion, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨⟨k % n, Nat.mod_lt k (NeZero.pos n)⟩, ?_⟩
    rwa [conjugateOrderPreservingMonoid_mod]
  · rintro ⟨k, hk⟩
    exact ⟨k.val, hk⟩

/-- Fixed points of $a^{-k} f a^k$ are the $k$-shifts of fixed points of $f$. -/
theorem fixedPoint_cyclicShiftConjAut_iff {n : ℕ} [NeZero n] (k : ℕ)
    (f : (Function.End (Fin n))ᵐᵒᵖ) (x : Fin n) :
    (cyclicShiftConjAut n k f).unop x = x ↔
      f.unop (x - Fin.ofNat n k) = x - Fin.ofNat n k := by
  rw [cyclicShiftConjAut_unop_apply]
  constructor
  · intro h
    have := congrArg (· - Fin.ofNat n k) h
    simpa [add_sub_cancel_right] using this
  · intro h
    rw [h, sub_add_cancel]

/-- Every element of $U = \bigcup_k O_n^k$ ($n \ge 1$) has at least one fixed point. -/
theorem exists_fixedPoint_of_mem_conjugateOrderPreservingUnion {n : ℕ} [NeZero n]
    {α : orientationPreservingMonoid n} (hα : α ∈ conjugateOrderPreservingUnion n) :
    ∃ x : Fin n, α.1.unop x = x := by
  simp only [mem_conjugateOrderPreservingUnion_iff, mem_conjugateOrderPreservingMonoid_iff] at hα
  obtain ⟨k, f, hf, hfk⟩ := hα
  obtain ⟨y, hy⟩ := exists_fixedPoint_of_mem_orderPreservingMonoid hf
  refine ⟨y + Fin.ofNat n k, ?_⟩
  rw [← hfk, fixedPoint_cyclicShiftConjAut_iff, add_sub_cancel_right]
  exact hy

end ConjugateUnionAndFixedPoints

end Papers.arxiv_2611_20987
