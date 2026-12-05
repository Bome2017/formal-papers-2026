module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weiqi Zhou, "On number of cyclic $n$-roots
   and disjointness of Fourier supports", arXiv:2608.06335, https://arxiv.org/abs/2608.06335.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.PrincipalMinorConjecture
public import Papers.arxiv_2608_06335.CyclicFourier

import PaperLib.Analysis.Fourier.PrimeUncertainty

/-!
# Single-Vector Disjoint Fourier Supports, Principal Minors, and Abelian Product Groups

This module formalizes the single-vector Fourier support-disjointness theory on cyclic groups and
finite abelian product groups from Weiqi Zhou, *On number of cyclic $n$-roots and disjointness of
Fourier supports* (`arXiv:2608.06335`), under standard Lean axioms:

1. **Self-disjoint Fourier support and principal minors on `ZMod n`**:
   `HasSelfDisjointFourierSupport` ($\mathrm{supp}(x) \cap \mathrm{supp}(\hat x) = \emptyset$),
   `fourierSubmatrix` ($F|_{S \times S'}$), `vecRestrict` ($x|_S$), the restricted kernel
   characterization $F|_{\mathrm{supp}(x) \times \mathrm{supp}(x)}\, x|_{\mathrm{supp}(x)} = 0$,
   and equivalence between existence of a non-zero self-disjoint vector and existence of a singular
   principal submatrix $\det(F|_{S \times S}) = 0$.
2. **Prime non-existence, prime-power singularity, and the Caragea–Lee conjecture**:
   nonsingularity of all square submatrices of `fourierMatrix p` for prime $p$ via Chebotarëv's
   theorem, non-existence of non-zero self-disjoint vectors on `ZMod p`, explicit all-ones
   rescaled principal submatrix $\sqrt{p^m}\,F|_{H_p \times H_p} = \mathbf{1}_{p \times p}$ and
   self-disjoint witnesses on `ZMod (p ^ m)` for $m \ge 2$, and bridges to
   `ZMod.FourierPrincipalMinorConjectureAt`.
3. **Finite abelian product groups $G = \prod_{k} \mathbb{Z}_{n_k}$ and product zero-extension**:
   `abelianChar`, `abelianFourierMatrix`, `abelianFourierTransform` (with bridge to
   `ZMod.prodCharSum`), `HasAbelianSelfDisjointSupport`, the product principal-minor singularity
   criterion, and the group-product embedding $x \mapsto (x, 0)$ (`abelianZeroExtend`) preserving
   non-vanishing and self-disjoint Fourier support.

## Main declarations

* `Papers.arxiv_2608_06335.HasSelfDisjointFourierSupport`,
  `Papers.arxiv_2608_06335.fourierSubmatrix`, `Papers.arxiv_2608_06335.vecRestrict`,
  `Papers.arxiv_2608_06335.hasSelfDisjointFourierSupport_iff_fourierSubmatrix_mulVec_eq_zero`,
  `Papers.arxiv_2608_06335.det_fourierSubmatrix_eq_zero_of_hasSelfDisjointFourierSupport`,
  and `exists_selfDisjointFourierSupport_iff_exists_det_fourierSubmatrix_eq_zero`
  (in `Papers.arxiv_2608_06335`).
* `Papers.arxiv_2608_06335.det_fourierMatrix_submatrix_ne_zero_of_prime`,
  `Papers.arxiv_2608_06335.det_fourierSubmatrix_ne_zero_of_prime`,
  `Papers.arxiv_2608_06335.not_exists_selfDisjointFourierSupport_of_prime`,
  `Papers.arxiv_2608_06335.exists_selfDisjointFourierSupport_prime_pow`,
  `Papers.arxiv_2608_06335.fourierPrincipalMinorConjectureAt_iff_fourierSubmatrix`,
  `Papers.arxiv_2608_06335.fourierPrincipalMinorConjectureAt_iff_not_exists_selfDisjoint`.
* `Papers.arxiv_2608_06335.abelianChar`, `Papers.arxiv_2608_06335.abelianFourierMatrix`,
  `Papers.arxiv_2608_06335.abelianFourierTransform`,
  `Papers.arxiv_2608_06335.abelianFourierTransform_eq_prodCharSum`,
  `Papers.arxiv_2608_06335.HasAbelianSelfDisjointSupport`,
  `Papers.arxiv_2608_06335.exists_abelianSelfDisjointSupport_iff_exists_det_eq_zero`,
  `Papers.arxiv_2608_06335.abelianZeroExtend`,
  `Papers.arxiv_2608_06335.abelianZeroExtend_ne_zero`,
  `Papers.arxiv_2608_06335.hasAbelianSelfDisjointSupport_abelianZeroExtend`.

## Source correspondence

* Section 2.3 (`bspqr.tex`, lines 244–279):
  - `\label{EqCRR3}`: `HasSelfDisjointFourierSupport`, `hasSelfDisjointFourierSupport_def`,
    `hasSelfDisjointFourierSupport_iff`.
  - `\label{EqCRR4}`: `fourierSubmatrix`, `vecRestrict`,
    `hasSelfDisjointFourierSupport_iff_fourierSubmatrix_mulVec_eq_zero`,
    `det_fourierSubmatrix_eq_zero_of_hasSelfDisjointFourierSupport`,
    `exists_selfDisjointFourierSupport_iff_exists_det_fourierSubmatrix_eq_zero`.
  - Prime & prime-power cases (lines 260–263): `det_fourierMatrix_submatrix_ne_zero_of_prime`,
    `det_fourierSubmatrix_ne_zero_of_prime`, `not_exists_selfDisjointFourierSupport_of_prime`,
    `fourierSubmatrixPrimePowSubgroup`, `fourierSubmatrix_primePowSubgroup_apply`,
    `fourierSubmatrix_smul_primePowSubgroup`, `det_fourierSubmatrix_primePowSubgroup_eq_zero`,
    `exists_selfDisjointFourierSupport_prime_pow`.
  - `\label{ConjCLMP}` (lines 265–267): `fourierPrincipalMinorConjectureAt_iff_fourierSubmatrix`,
    `fourierPrincipalMinorConjectureAt_iff_not_exists_selfDisjoint`.
  - Finite abelian Fourier transform & zero-extension (lines 270–279): `abelianChar`,
    `abelianFourierMatrix`, `abelianFourierTransform`, `abelianFourierTransform_eq_prodCharSum`,
    `HasAbelianSelfDisjointSupport`, `abelianFourierSubmatrix`,
    `exists_abelianSelfDisjointSupport_iff_exists_det_eq_zero`, `abelianZeroExtend`,
    `abelianZeroExtend_ne_zero`, `hasAbelianSelfDisjointSupport_abelianZeroExtend`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators ComplexConjugate Matrix ZMod

namespace Papers.arxiv_2608_06335

/-! ### Section 1: Self-Disjoint Fourier Support and Principal Minors on `ZMod n` -/

section SingleVectorPrincipalMinors

private lemma sqrt_natCast_ne_zero' (n : ℕ) [NeZero n] : (Real.sqrt n : ℂ) ≠ 0 := by
  exact_mod_cast (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos n))).ne'

private lemma inv_sqrt_natCast_ne_zero (n : ℕ) [NeZero n] : (Real.sqrt n : ℂ)⁻¹ ≠ 0 :=
  inv_ne_zero (sqrt_natCast_ne_zero' n)

/-- Self-disjointness of time and frequency supports $\mathrm{supp}(x) \cap \mathrm{supp}(\hat x) =
\emptyset$ for a vector $x \colon \mathbb{Z}_n \to \mathbb{C}$. -/
def HasSelfDisjointFourierSupport {n : ℕ} [NeZero n] (x : ZMod n → ℂ) : Prop :=
  Disjoint (Function.support x) (Function.support (fourierTransform x))

/-- Definitional expansion of `HasSelfDisjointFourierSupport`. -/
theorem hasSelfDisjointFourierSupport_def {n : ℕ} [NeZero n] (x : ZMod n → ℂ) :
    HasSelfDisjointFourierSupport x =
      Disjoint (Function.support x) (Function.support (fourierTransform x)) := by rfl

/-- Unfolding equivalence for `HasSelfDisjointFourierSupport`. -/
@[simp, grind =]
theorem hasSelfDisjointFourierSupport_iff {n : ℕ} [NeZero n] {x : ZMod n → ℂ} :
    HasSelfDisjointFourierSupport x ↔
      Disjoint (Function.support x) (Function.support (fourierTransform x)) := by rfl

/-- Pointwise vanishing characterization of `HasSelfDisjointFourierSupport`:
$x(i)\,\hat x(i) = 0$ for every $i \in \mathbb{Z}_n$. -/
theorem hasSelfDisjointFourierSupport_iff_mul_eq_zero {n : ℕ} [NeZero n] {x : ZMod n → ℂ} :
    HasSelfDisjointFourierSupport x ↔ ∀ i : ZMod n, x i * fourierTransform x i = 0 := by
  rw [hasSelfDisjointFourierSupport_iff, Set.disjoint_left]
  refine forall_congr' fun i ↦ ?_
  simp only [Function.mem_support, mul_eq_zero, not_not]
  exact ⟨fun h ↦ by_cases (fun hx ↦ Or.inr (h hx)) (fun hx ↦ Or.inl (not_not.mp hx)),
    fun h hx ↦ h.resolve_left hx⟩

/-- The zero vector trivially satisfies `HasSelfDisjointFourierSupport`. -/
theorem hasSelfDisjointFourierSupport_zero {n : ℕ} [NeZero n] :
    HasSelfDisjointFourierSupport (0 : ZMod n → ℂ) := by
  simp

/-- Complex scalar multiples preserve `HasSelfDisjointFourierSupport`. -/
theorem hasSelfDisjointFourierSupport_smul {n : ℕ} [NeZero n] (c : ℂ) {x : ZMod n → ℂ}
    (hx : HasSelfDisjointFourierSupport x) :
    HasSelfDisjointFourierSupport (c • x) := by
  rw [hasSelfDisjointFourierSupport_iff, fourierTransform_smul]
  exact hx.mono (Function.support_const_smul_subset c x)
    (Function.support_const_smul_subset c (fourierTransform x))

/-- The $S \times S'$ submatrix $F|_{S \times S'} = [F_{i,j}]_{i \in S, j \in S'}$ of the
normalized cyclic Fourier matrix `fourierMatrix n`. -/
noncomputable def fourierSubmatrix {n : ℕ} [NeZero n] (S S' : Finset (ZMod n)) : Matrix S S' ℂ :=
  (fourierMatrix n).submatrix Subtype.val Subtype.val

/-- Definitional expansion of `fourierSubmatrix`. -/
theorem fourierSubmatrix_def {n : ℕ} [NeZero n] (S S' : Finset (ZMod n)) :
    fourierSubmatrix S S' = (fourierMatrix n).submatrix Subtype.val Subtype.val := by rfl

/-- Entrywise formula for `fourierSubmatrix`. -/
@[simp, grind =]
theorem fourierSubmatrix_apply {n : ℕ} [NeZero n] (S S' : Finset (ZMod n)) (i : S) (j : S') :
    fourierSubmatrix S S' i j =
      (Real.sqrt n : ℂ)⁻¹ * ZMod.stdAddChar ((i : ZMod n) * (j : ZMod n)) := by
  rw [fourierSubmatrix_def, Matrix.submatrix_apply, fourierMatrix_apply]

/-- Entrywise identification of `fourierSubmatrix` with `fourierMatrix n`. -/
theorem fourierSubmatrix_apply_eq_fourierMatrix {n : ℕ} [NeZero n] (S S' : Finset (ZMod n))
    (i : S) (j : S') :
    fourierSubmatrix S S' i j = fourierMatrix n (i : ZMod n) (j : ZMod n) := by
  rw [fourierSubmatrix_def, Matrix.submatrix_apply]

/-- Principal submatrices of `fourierMatrix n` coincide with `ZMod.stdAddCharPrincipalSubmatrix`
scaled by $n^{-1/2}$. -/
theorem fourierSubmatrix_eq_smul_stdAddCharPrincipalSubmatrix {n : ℕ} [NeZero n]
    (S : Finset (ZMod n)) :
    fourierSubmatrix S S = (Real.sqrt n : ℂ)⁻¹ • ZMod.stdAddCharPrincipalSubmatrix S := by
  ext i j
  rw [fourierSubmatrix_apply, Matrix.smul_apply, ZMod.stdAddCharPrincipalSubmatrix_apply,
    smul_eq_mul]

/-- Determinant relation between `fourierSubmatrix S S` and
`ZMod.stdAddCharPrincipalSubmatrix S`. -/
theorem fourierSubmatrix_det_eq {n : ℕ} [NeZero n] (S : Finset (ZMod n)) :
    (fourierSubmatrix S S).det =
      ((Real.sqrt n : ℂ)⁻¹) ^ S.card * (ZMod.stdAddCharPrincipalSubmatrix S).det := by
  rw [fourierSubmatrix_eq_smul_stdAddCharPrincipalSubmatrix, Matrix.det_smul, Fintype.card_coe]

/-- The empty principal minor of `fourierMatrix n` equals `1`. -/
theorem fourierSubmatrix_empty_det {n : ℕ} [NeZero n] :
    (fourierSubmatrix (∅ : Finset (ZMod n)) (∅ : Finset (ZMod n))).det = 1 := by
  rw [fourierSubmatrix_det_eq, Finset.card_empty, pow_zero, one_mul,
    ZMod.stdAddCharPrincipalSubmatrix_empty_det]

/-- Restriction $x|_S \colon S \to \mathbb{C}$ of a vector $x \colon \alpha \to \mathbb{C}$ to a
finite index set $S$. -/
def vecRestrict {α : Type*} (x : α → ℂ) (S : Finset α) : S → ℂ := fun i ↦ x i

/-- Definitional expansion of `vecRestrict`. -/
theorem vecRestrict_def {α : Type*} (x : α → ℂ) (S : Finset α) :
    vecRestrict x S = fun i : S ↦ x i := by rfl

/-- Pointwise evaluation of `vecRestrict`. -/
@[simp, grind =]
theorem vecRestrict_apply {α : Type*} (x : α → ℂ) (S : Finset α) (i : S) :
    vecRestrict x S i = x i := by rfl

/-- If $x \neq 0$ and $\mathrm{supp}(x) \subseteq S$, then `vecRestrict x S ≠ 0`. -/
theorem vecRestrict_ne_zero_of_support_subset {α : Type*} {x : α → ℂ} {S : Finset α}
    (hx : x ≠ 0) (hS : Function.support x ⊆ (S : Set α)) :
    vecRestrict x S ≠ 0 := by
  obtain ⟨a, ha⟩ := Function.ne_iff.mp hx
  have haS : a ∈ S := hS ha
  intro h0
  exact ha (congrFun h0 ⟨a, haS⟩)

/-- Whenever $\mathrm{supp}(x) \subseteq S'$, multiplying `fourierSubmatrix S S'` by
`vecRestrict x S'` yields the restricted Fourier transform `vecRestrict (fourierTransform x) S`. -/
theorem fourierSubmatrix_mulVec_vecRestrict {n : ℕ} [NeZero n] (x : ZMod n → ℂ)
    (S S' : Finset (ZMod n)) (hS' : Function.support x ⊆ (S' : Set (ZMod n))) :
    (fourierSubmatrix S S').mulVec (vecRestrict x S') = vecRestrict (fourierTransform x) S := by
  ext i
  rw [Matrix.mulVec, dotProduct, vecRestrict_apply, fourierTransform_apply]
  have hcoe :
      ∑ j : S', fourierSubmatrix S S' i j * vecRestrict x S' j =
        (Real.sqrt n : ℂ)⁻¹ * ∑ s ∈ S', x s * ZMod.stdAddChar (s * (i : ZMod n)) := by
    rw [Finset.mul_sum, ← Finset.sum_coe_sort S']
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [fourierSubmatrix_apply, vecRestrict_apply, mul_comm (i : ZMod n) (j : ZMod n)]
    ring
  rw [hcoe]
  congr 1
  refine Finset.sum_subset (Finset.subset_univ S') fun s _ hs ↦ ?_
  have hxs : x s = 0 := by
    by_contra hne
    exact hs (hS' hne)
  rw [hxs, zero_mul]

/-- Principal-submatrix kernel characterization of self-disjoint Fourier support: for
$S = \mathrm{supp}(x)$, $\mathrm{supp}(x) \cap \mathrm{supp}(\hat x) = \emptyset$ holds if and only
if $F|_{S \times S}\, x|_S = 0$. -/
theorem hasSelfDisjointFourierSupport_iff_fourierSubmatrix_mulVec_eq_zero {n : ℕ} [NeZero n]
    (x : ZMod n → ℂ) (S : Finset (ZMod n)) (hS : (S : Set (ZMod n)) = Function.support x) :
    HasSelfDisjointFourierSupport x ↔ (fourierSubmatrix S S).mulVec (vecRestrict x S) = 0 := by
  rw [fourierSubmatrix_mulVec_vecRestrict x S S (by rw [hS]), hasSelfDisjointFourierSupport_iff,
    ← hS, Set.disjoint_left]
  constructor
  · intro hdisj
    ext i
    rw [vecRestrict_apply, Pi.zero_apply]
    by_contra hne
    exact hdisj i.2 hne
  · intro hzero a haS hhat
    have hval := congrFun hzero ⟨a, haS⟩
    rw [vecRestrict_apply, Pi.zero_apply] at hval
    exact hhat hval

/-- If $x \neq 0$ has self-disjoint Fourier support and $S = \mathrm{supp}(x)$, then the principal
minor $\det(F|_{S \times S})$ vanishes. -/
theorem det_fourierSubmatrix_eq_zero_of_hasSelfDisjointFourierSupport {n : ℕ} [NeZero n]
    {x : ZMod n → ℂ} (hx : x ≠ 0) (hdisj : HasSelfDisjointFourierSupport x)
    (S : Finset (ZMod n)) (hS : (S : Set (ZMod n)) = Function.support x) :
    (fourierSubmatrix S S).det = 0 := by
  have hmul : (fourierSubmatrix S S).mulVec (vecRestrict x S) = 0 :=
    (hasSelfDisjointFourierSupport_iff_fourierSubmatrix_mulVec_eq_zero x S hS).mp hdisj
  have hv : vecRestrict x S ≠ 0 := vecRestrict_ne_zero_of_support_subset hx (by rw [hS])
  exact Matrix.exists_mulVec_eq_zero_iff.mp ⟨vecRestrict x S, hv, hmul⟩

/-- Existence of a non-zero vector $x \colon \mathbb{Z}_n \to \mathbb{C}$ with self-disjoint
Fourier support is equivalent to existence of a singular principal submatrix of `fourierMatrix n`.
-/
theorem exists_selfDisjointFourierSupport_iff_exists_det_fourierSubmatrix_eq_zero (n : ℕ)
    [NeZero n] :
    (∃ x : ZMod n → ℂ, x ≠ 0 ∧ HasSelfDisjointFourierSupport x) ↔
      ∃ S : Finset (ZMod n), (fourierSubmatrix S S).det = 0 := by
  classical
  constructor
  · rintro ⟨x, hx, hdisj⟩
    refine ⟨(Function.support x).toFinset, ?_⟩
    exact det_fourierSubmatrix_eq_zero_of_hasSelfDisjointFourierSupport hx hdisj
      (Function.support x).toFinset (Set.coe_toFinset (Function.support x))
  · rintro ⟨S, hdet⟩
    obtain ⟨v, hv_ne, hmul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    let x : ZMod n → ℂ := fun k ↦ if hk : k ∈ S then v ⟨k, hk⟩ else 0
    have hx_ne : x ≠ 0 := by
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hv_ne
      intro hx0
      have hval := congrFun hx0 i.1
      simp only [x, i.2, ↓reduceDIte, Pi.zero_apply] at hval
      exact hi hval
    have hsupp : Function.support x ⊆ (S : Set (ZMod n)) := by
      intro k hk
      by_contra hkS
      have hkS' : k ∉ S := hkS
      exact hk (by simp [x, hkS'])
    have hrestr : vecRestrict x S = v := by
      ext i
      simp [vecRestrict_apply, x, i.2]
    refine ⟨x, hx_ne, ?_⟩
    rw [hasSelfDisjointFourierSupport_iff, Set.disjoint_left]
    intro k hk_supp hk_hat
    have hkS : k ∈ S := hsupp hk_supp
    have hval := congrFun (fourierSubmatrix_mulVec_vecRestrict x S S hsupp) ⟨k, hkS⟩
    rw [hrestr, hmul, Pi.zero_apply, vecRestrict_apply] at hval
    exact hk_hat hval.symm

end SingleVectorPrincipalMinors

/-! ### Section 2: Prime Non-Existence, Prime-Power Singularity, and Caragea–Lee Conjecture -/

section PrimePrimePowerAndCarageaLee

/-- By Chebotarëv's theorem on roots of unity, every square submatrix of the normalized prime-order
Fourier matrix `fourierMatrix p` has non-zero determinant. -/
theorem det_fourierMatrix_submatrix_ne_zero_of_prime {p m : ℕ} [Fact p.Prime]
    {r c : Fin m → ZMod p} (hr : Function.Injective r) (hc : Function.Injective c) :
    ((fourierMatrix p).submatrix r c).det ≠ 0 := by
  have hmat :
      (fourierMatrix p).submatrix r c =
        (Real.sqrt p : ℂ)⁻¹ • Matrix.of fun i j : Fin m ↦ ZMod.stdAddChar (r i * c j) := by
    ext i j
    rw [Matrix.submatrix_apply, fourierMatrix_apply, Matrix.smul_apply, Matrix.of_apply,
      smul_eq_mul]
  rw [hmat, Matrix.det_smul, Fintype.card_fin]
  exact mul_ne_zero (pow_ne_zero m (inv_sqrt_natCast_ne_zero p))
    (ZMod.det_stdAddChar_submatrix_ne_zero hr hc)

/-- Every principal minor `(fourierSubmatrix S S).det` of the prime-order Fourier matrix on
`ZMod p` is non-zero. -/
theorem det_fourierSubmatrix_ne_zero_of_prime {p : ℕ} [Fact p.Prime] (S : Finset (ZMod p)) :
    (fourierSubmatrix S S).det ≠ 0 := by
  rw [fourierSubmatrix_det_eq]
  exact mul_ne_zero (pow_ne_zero S.card (inv_sqrt_natCast_ne_zero p))
    (ZMod.det_stdAddCharPrincipalSubmatrix_ne_zero S)

/-- For prime $p$, no non-zero vector $x \colon \mathbb{Z}_p \to \mathbb{C}$ has self-disjoint
Fourier support. -/
theorem not_exists_selfDisjointFourierSupport_of_prime {p : ℕ} [Fact p.Prime] :
    ¬ ∃ x : ZMod p → ℂ, x ≠ 0 ∧ HasSelfDisjointFourierSupport x := by
  rw [exists_selfDisjointFourierSupport_iff_exists_det_fourierSubmatrix_eq_zero]
  rintro ⟨S, hdet⟩
  exact det_fourierSubmatrix_ne_zero_of_prime S hdet

/-- The order-$p$ subgroup $H_p = p^{m-1}\mathbb{Z}_p = \{0, p^{m-1}, \dots, (p-1)p^{m-1}\}$ inside
`ZMod (p ^ m)` as a `Finset`. -/
def fourierSubmatrixPrimePowSubgroup (p m : ℕ) : Finset (ZMod (p ^ m)) :=
  Finset.univ.image fun k : Fin p ↦ ((p ^ (m - 1) * k.val : ℕ) : ZMod (p ^ m))

/-- Definitional expansion of `fourierSubmatrixPrimePowSubgroup`. -/
theorem fourierSubmatrixPrimePowSubgroup_def (p m : ℕ) :
    fourierSubmatrixPrimePowSubgroup p m =
      Finset.univ.image fun k : Fin p ↦ ((p ^ (m - 1) * k.val : ℕ) : ZMod (p ^ m)) := by rfl

/-- For prime $p$ and $m \ge 1$, the underlying set of `fourierSubmatrixPrimePowSubgroup p m`
equals `divisorSubgroup (p ^ m) p`. -/
theorem coe_fourierSubmatrixPrimePowSubgroup {p m : ℕ} [Fact p.Prime] (hm : 1 ≤ m) :
    (fourierSubmatrixPrimePowSubgroup p m : Set (ZMod (p ^ m))) =
      (divisorSubgroup (p ^ m) p : Set (ZMod (p ^ m))) := by
  have hp : p.Prime := Fact.out
  have hp_pos : 0 < p := hp.pos
  have hpow_eq : p ^ (m - 1) * p = p ^ m := by
    rw [← pow_succ, Nat.sub_add_cancel hm]
  have hdvd : p ∣ p ^ m := ⟨p ^ (m - 1), by rw [mul_comm, hpow_eq]⟩
  have hdiv : p ^ m / p = p ^ (m - 1) := by
    rw [← hpow_eq, Nat.mul_div_cancel _ hp_pos]
  ext x
  rw [Finset.mem_coe, fourierSubmatrixPrimePowSubgroup_def, Finset.mem_image, SetLike.mem_coe,
    mem_divisorSubgroup_iff_dvd_val hdvd, hdiv]
  constructor
  · rintro ⟨k, _, rfl⟩
    have hlt : p ^ (m - 1) * k.val < p ^ m := by
      calc p ^ (m - 1) * k.val < p ^ (m - 1) * p :=
            Nat.mul_lt_mul_of_pos_left k.isLt (pow_pos hp_pos _)
        _ = p ^ m := hpow_eq
    rw [ZMod.val_natCast_of_lt hlt]
    exact dvd_mul_right _ _
  · rintro ⟨q, hq⟩
    have hq_lt : q < p := by
      have hlt : p ^ (m - 1) * q < p ^ (m - 1) * p := by
        rw [← hq, hpow_eq]
        exact ZMod.val_lt x
      exact (Nat.mul_lt_mul_left (pow_pos hp_pos _)).mp hlt
    refine ⟨⟨q, hq_lt⟩, Finset.mem_univ _, ?_⟩
    rw [← hq, ZMod.natCast_zmod_val]

/-- For prime $p$ and $m \ge 1$, `fourierSubmatrixPrimePowSubgroup p m` has cardinality $p$. -/
theorem fourierSubmatrixPrimePowSubgroup_card {p m : ℕ} [Fact p.Prime] (hm : 1 ≤ m) :
    (fourierSubmatrixPrimePowSubgroup p m).card = p := by
  have hp : p.Prime := Fact.out
  have hpow_eq : p ^ (m - 1) * p = p ^ m := by
    rw [← pow_succ, Nat.sub_add_cancel hm]
  rw [fourierSubmatrixPrimePowSubgroup_def, Finset.card_image_of_injective]
  · simp
  · intro k₁ k₂ h
    have hlt₁ : p ^ (m - 1) * k₁.val < p ^ m :=
      lt_of_lt_of_eq (Nat.mul_lt_mul_of_pos_left k₁.isLt (pow_pos hp.pos _)) hpow_eq
    have hlt₂ : p ^ (m - 1) * k₂.val < p ^ m :=
      lt_of_lt_of_eq (Nat.mul_lt_mul_of_pos_left k₂.isLt (pow_pos hp.pos _)) hpow_eq
    have hval := congrArg ZMod.val h
    rw [ZMod.val_natCast_of_lt hlt₁, ZMod.val_natCast_of_lt hlt₂] at hval
    exact Fin.ext (Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos _) hval)

/-- For prime $p$ and $m \ge 2$, every entry of the principal submatrix of `fourierMatrix (p ^ m)`
on $H_p = p^{m-1}\mathbb{Z}_p$ equals $(p^m)^{-1/2}$. -/
theorem fourierSubmatrix_primePowSubgroup_apply {p m : ℕ} [Fact p.Prime] (hm : 2 ≤ m)
    (i j : fourierSubmatrixPrimePowSubgroup p m) :
    fourierSubmatrix (fourierSubmatrixPrimePowSubgroup p m)
      (fourierSubmatrixPrimePowSubgroup p m) i j =
      (Real.sqrt ((p ^ m : ℕ) : ℝ) : ℂ)⁻¹ := by
  obtain ⟨k₁, _, hk₁⟩ := Finset.mem_image.mp i.2
  obtain ⟨k₂, _, hk₂⟩ := Finset.mem_image.mp j.2
  rw [fourierSubmatrix_apply, ← hk₁, ← hk₂]
  have hprod :
      (((p ^ (m - 1) * k₁.val : ℕ) : ZMod (p ^ m)) *
        ((p ^ (m - 1) * k₂.val : ℕ) : ZMod (p ^ m))) = 0 := by
    rw [← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
    have hexp : p ^ (m - 1) * k₁.val * (p ^ (m - 1) * k₂.val) =
        p ^ m * (p ^ (m - 2) * (k₁.val * k₂.val)) := by
      have hpow : p ^ (m - 1) * p ^ (m - 1) = p ^ m * p ^ (m - 2) := by
        rw [← pow_add, ← pow_add]
        congr 1
        omega
      calc p ^ (m - 1) * k₁.val * (p ^ (m - 1) * k₂.val)
          = (p ^ (m - 1) * p ^ (m - 1)) * (k₁.val * k₂.val) := by ring
        _ = p ^ m * (p ^ (m - 2) * (k₁.val * k₂.val)) := by rw [hpow]; ring
    exact ⟨p ^ (m - 2) * (k₁.val * k₂.val), hexp⟩
  rw [hprod, AddChar.map_zero_eq_one, mul_one]

/-- Rescaling the $H_p \times H_p$ principal submatrix of `fourierMatrix (p ^ m)` ($m \ge 2$) by
$\sqrt{p^m}$ yields the $p \times p$ all-ones matrix. -/
theorem fourierSubmatrix_smul_primePowSubgroup {p m : ℕ} [Fact p.Prime] (hm : 2 ≤ m) :
    (Real.sqrt ((p ^ m : ℕ) : ℝ) : ℂ) •
      fourierSubmatrix (fourierSubmatrixPrimePowSubgroup p m)
        (fourierSubmatrixPrimePowSubgroup p m) =
      Matrix.of 1 := by
  ext i j
  rw [Matrix.smul_apply, fourierSubmatrix_primePowSubgroup_apply hm, smul_eq_mul,
    mul_inv_cancel₀ (sqrt_natCast_ne_zero' (p ^ m)), Matrix.of_apply, Pi.one_apply, Pi.one_apply]

/-- For prime $p$ and $m \ge 2$, the $H_p \times H_p$ principal minor of `fourierMatrix (p ^ m)`
vanishes. -/
theorem det_fourierSubmatrix_primePowSubgroup_eq_zero {p m : ℕ} [Fact p.Prime] (hm : 2 ≤ m) :
    (fourierSubmatrix (fourierSubmatrixPrimePowSubgroup p m)
      (fourierSubmatrixPrimePowSubgroup p m)).det = 0 := by
  have hp : p.Prime := Fact.out
  let k₀ : Fin p := ⟨0, hp.pos⟩
  let k₁ : Fin p := ⟨1, hp.one_lt⟩
  let i₀ : fourierSubmatrixPrimePowSubgroup p m :=
    ⟨((p ^ (m - 1) * k₀.val : ℕ) : ZMod (p ^ m)), Finset.mem_image_of_mem _ (Finset.mem_univ k₀)⟩
  let i₁ : fourierSubmatrixPrimePowSubgroup p m :=
    ⟨((p ^ (m - 1) * k₁.val : ℕ) : ZMod (p ^ m)), Finset.mem_image_of_mem _ (Finset.mem_univ k₁)⟩
  have hne : i₀ ≠ i₁ := by
    intro h
    have hlt : p ^ (m - 1) < p ^ m :=
      Nat.pow_lt_pow_right hp.one_lt (by omega)
    have hval := congrArg (fun z : fourierSubmatrixPrimePowSubgroup p m ↦ z.1.val) h
    simp only [i₀, i₁, k₀, k₁, mul_zero, Nat.cast_zero, ZMod.val_zero, mul_one] at hval
    rw [ZMod.val_natCast_of_lt hlt] at hval
    exact (pow_pos hp.pos (m - 1)).ne hval
  refine Matrix.det_zero_of_row_eq hne (funext fun j ↦ ?_)
  rw [fourierSubmatrix_primePowSubgroup_apply hm, fourierSubmatrix_primePowSubgroup_apply hm]

/-- Any `Finset` $S$ representing `divisorSubgroup (p ^ m) p` for $m \ge 2$ yields a singular
principal submatrix of `fourierMatrix (p ^ m)`. -/
theorem det_fourierSubmatrix_eq_zero_of_divisorSubgroup_prime_pow {p m : ℕ} [Fact p.Prime]
    (hm : 2 ≤ m) (S : Finset (ZMod (p ^ m)))
    (hS : (S : Set (ZMod (p ^ m))) = (divisorSubgroup (p ^ m) p : Set (ZMod (p ^ m)))) :
    (fourierSubmatrix S S).det = 0 := by
  have hEq : S = fourierSubmatrixPrimePowSubgroup p m :=
    Finset.coe_inj.mp (hS.trans (coe_fourierSubmatrixPrimePowSubgroup (by omega)).symm)
  subst hEq
  exact det_fourierSubmatrix_primePowSubgroup_eq_zero hm

/-- For every prime $p$ and exponent $m \ge 2$, there exists a non-zero vector on `ZMod (p ^ m)`
whose support is disjoint from the support of its cyclic Fourier transform. -/
theorem exists_selfDisjointFourierSupport_prime_pow {p m : ℕ} [Fact p.Prime] (hm : 2 ≤ m) :
    ∃ x : ZMod (p ^ m) → ℂ, x ≠ 0 ∧ HasSelfDisjointFourierSupport x :=
  (exists_selfDisjointFourierSupport_iff_exists_det_fourierSubmatrix_eq_zero (p ^ m)).mpr
    ⟨fourierSubmatrixPrimePowSubgroup p m, det_fourierSubmatrix_primePowSubgroup_eq_zero hm⟩

/-- Equivalence of `ZMod.FourierPrincipalMinorConjectureAt n` with non-vanishing of all principal
minors of the normalized cyclic Fourier matrix `fourierMatrix n` when $n$ is squarefree. -/
theorem fourierPrincipalMinorConjectureAt_iff_fourierSubmatrix {n : ℕ} [NeZero n] :
    ZMod.FourierPrincipalMinorConjectureAt n ↔
      (Squarefree n → ∀ S : Finset (ZMod n), (fourierSubmatrix S S).det ≠ 0) := by
  rw [ZMod.fourierPrincipalMinorConjectureAt_iff]
  refine forall_congr' fun _ ↦ forall_congr' fun S ↦ ?_
  rw [fourierSubmatrix_det_eq,
    mul_ne_zero_iff_left (pow_ne_zero S.card (inv_sqrt_natCast_ne_zero n))]

/-- Equivalence of `ZMod.FourierPrincipalMinorConjectureAt n` with the non-existence of non-zero
vectors on `ZMod n` having self-disjoint Fourier support when $n$ is squarefree. -/
theorem fourierPrincipalMinorConjectureAt_iff_not_exists_selfDisjoint {n : ℕ} [NeZero n] :
    ZMod.FourierPrincipalMinorConjectureAt n ↔
      (Squarefree n → ¬ ∃ x : ZMod n → ℂ, x ≠ 0 ∧ HasSelfDisjointFourierSupport x) := by
  rw [fourierPrincipalMinorConjectureAt_iff_fourierSubmatrix,
    exists_selfDisjointFourierSupport_iff_exists_det_fourierSubmatrix_eq_zero]
  refine forall_congr' fun _ ↦ ?_
  push Not
  rfl

end PrimePrimePowerAndCarageaLee

/-! ### Section 3: Finite Abelian Product Groups and Zero-Extension Embedding -/

section AbelianProductGroups

private lemma prod_neZero_pos {d : ℕ} (n : Fin d → ℕ) [∀ k, NeZero (n k)] :
    0 < ∏ k : Fin d, n k :=
  Finset.prod_pos fun k _ ↦ NeZero.pos (n k)

private lemma sqrt_prod_ne_zero {d : ℕ} (n : Fin d → ℕ) [∀ k, NeZero (n k)] :
    (Real.sqrt ((∏ k : Fin d, n k : ℕ) : ℝ) : ℂ) ≠ 0 := by
  exact_mod_cast (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (prod_neZero_pos n))).ne'

private lemma inv_sqrt_prod_ne_zero {d : ℕ} (n : Fin d → ℕ) [∀ k, NeZero (n k)] :
    (Real.sqrt ((∏ k : Fin d, n k : ℕ) : ℝ) : ℂ)⁻¹ ≠ 0 :=
  inv_ne_zero (sqrt_prod_ne_zero n)

/-- Product character pairing $\chi_s(t) = \prod_{k=0}^{d-1} \chi_{s_k}(t_k)$ on the finite abelian
group $G = \prod_{k : \mathrm{Fin}\,d} \mathbb{Z}_{n_k}$. -/
noncomputable def abelianChar {d : ℕ} {n : Fin d → ℕ} [∀ k, NeZero (n k)]
    (s t : ∀ k : Fin d, ZMod (n k)) : ℂ :=
  ∏ k : Fin d, ZMod.stdAddChar (s k * t k)

/-- Definitional expansion of `abelianChar`. -/
theorem abelianChar_def {d : ℕ} {n : Fin d → ℕ} [∀ k, NeZero (n k)]
    (s t : ∀ k : Fin d, ZMod (n k)) :
    abelianChar s t = ∏ k : Fin d, ZMod.stdAddChar (s k * t k) := by rfl

/-- Evaluation of `abelianChar`. -/
@[simp, grind =]
theorem abelianChar_apply {d : ℕ} {n : Fin d → ℕ} [∀ k, NeZero (n k)]
    (s t : ∀ k : Fin d, ZMod (n k)) :
    abelianChar s t = ∏ k : Fin d, ZMod.stdAddChar (s k * t k) := by rfl

/-- Evaluating `abelianChar` at `0` on the left gives `1`. -/
theorem abelianChar_zero_left {d : ℕ} {n : Fin d → ℕ} [∀ k, NeZero (n k)]
    (t : ∀ k : Fin d, ZMod (n k)) :
    abelianChar 0 t = 1 := by
  simp

/-- Evaluating `abelianChar` at `0` on the right gives `1`. -/
theorem abelianChar_zero_right {d : ℕ} {n : Fin d → ℕ} [∀ k, NeZero (n k)]
    (s : ∀ k : Fin d, ZMod (n k)) :
    abelianChar s 0 = 1 := by
  simp

/-- Symmetry $\chi_s(t) = \chi_t(s)$ of `abelianChar`. -/
theorem abelianChar_comm {d : ℕ} {n : Fin d → ℕ} [∀ k, NeZero (n k)]
    (s t : ∀ k : Fin d, ZMod (n k)) :
    abelianChar s t = abelianChar t s := by
  simp [mul_comm]

/-- Multiplicativity of `abelianChar` in its first argument. -/
theorem abelianChar_add_left {d : ℕ} {n : Fin d → ℕ} [∀ k, NeZero (n k)]
    (s₁ s₂ t : ∀ k : Fin d, ZMod (n k)) :
    abelianChar (s₁ + s₂) t = abelianChar s₁ t * abelianChar s₂ t := by
  rw [abelianChar_apply, abelianChar_apply, abelianChar_apply, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [Pi.add_apply, add_mul, AddChar.map_add_eq_mul]

/-- Multiplicativity of `abelianChar` in its second argument. -/
theorem abelianChar_add_right {d : ℕ} {n : Fin d → ℕ} [∀ k, NeZero (n k)]
    (s t₁ t₂ : ∀ k : Fin d, ZMod (n k)) :
    abelianChar s (t₁ + t₂) = abelianChar s t₁ * abelianChar s t₂ := by
  rw [abelianChar_comm, abelianChar_add_left, abelianChar_comm t₁, abelianChar_comm t₂]

/-- Every value of `abelianChar` has unit complex norm. -/
theorem norm_abelianChar {d : ℕ} {n : Fin d → ℕ} [∀ k, NeZero (n k)]
    (s t : ∀ k : Fin d, ZMod (n k)) :
    ‖abelianChar s t‖ = 1 := by
  rw [abelianChar_apply, norm_prod]
  exact Finset.prod_eq_one fun k _ ↦ (ZMod.stdAddChar (N := n k)).norm_apply (s k * t k)

/-- Normalized Fourier matrix $F = |G|^{-1/2}[\chi_s(t)]_{s, t \in G}$ on the finite abelian
product group $G = \prod_{k : \mathrm{Fin}\,d} \mathbb{Z}_{n_k}$. -/
noncomputable def abelianFourierMatrix {d : ℕ} (n : Fin d → ℕ) [∀ k, NeZero (n k)] :
    Matrix (∀ k, ZMod (n k)) (∀ k, ZMod (n k)) ℂ :=
  Matrix.of fun s t ↦ (Real.sqrt ((∏ k : Fin d, n k : ℕ) : ℝ) : ℂ)⁻¹ * abelianChar s t

/-- Definitional expansion of `abelianFourierMatrix`. -/
theorem abelianFourierMatrix_def {d : ℕ} (n : Fin d → ℕ) [∀ k, NeZero (n k)] :
    abelianFourierMatrix n =
      Matrix.of fun s t ↦
        (Real.sqrt ((∏ k : Fin d, n k : ℕ) : ℝ) : ℂ)⁻¹ * abelianChar s t := by rfl

/-- Entrywise evaluation of `abelianFourierMatrix`. -/
@[simp, grind =]
theorem abelianFourierMatrix_apply {d : ℕ} (n : Fin d → ℕ) [∀ k, NeZero (n k)]
    (s t : ∀ k : Fin d, ZMod (n k)) :
    abelianFourierMatrix n s t =
      (Real.sqrt ((∏ k : Fin d, n k : ℕ) : ℝ) : ℂ)⁻¹ *
        ∏ k : Fin d, ZMod.stdAddChar (s k * t k) := by rfl

/-- Symmetry of `abelianFourierMatrix`. -/
theorem abelianFourierMatrix_isSymm {d : ℕ} (n : Fin d → ℕ) [∀ k, NeZero (n k)] :
    (abelianFourierMatrix n).IsSymm := by
  ext s t
  simp [mul_comm]

/-- Normalized forward Fourier transform $\hat f = F f$ on the finite abelian product group
$G = \prod_{k : \mathrm{Fin}\,d} \mathbb{Z}_{n_k}$. -/
noncomputable def abelianFourierTransform {d : ℕ} {n : Fin d → ℕ} [∀ k, NeZero (n k)]
    (f : (∀ k : Fin d, ZMod (n k)) → ℂ) : (∀ k : Fin d, ZMod (n k)) → ℂ :=
  (abelianFourierMatrix n).mulVec f

/-- Definitional expansion of `abelianFourierTransform`. -/
theorem abelianFourierTransform_def {d : ℕ} {n : Fin d → ℕ} [∀ k, NeZero (n k)]
    (f : (∀ k : Fin d, ZMod (n k)) → ℂ) :
    abelianFourierTransform f = (abelianFourierMatrix n).mulVec f := by rfl

/-- Pointwise evaluation of `abelianFourierTransform`. -/
@[simp, grind =]
theorem abelianFourierTransform_apply {d : ℕ} {n : Fin d → ℕ} [∀ k, NeZero (n k)]
    (f : (∀ k : Fin d, ZMod (n k)) → ℂ) (t : ∀ k : Fin d, ZMod (n k)) :
    abelianFourierTransform f t =
      (Real.sqrt ((∏ k : Fin d, n k : ℕ) : ℝ) : ℂ)⁻¹ *
        ∑ s : (∀ k : Fin d, ZMod (n k)), f s * ∏ k : Fin d, ZMod.stdAddChar (s k * t k) := by
  rw [abelianFourierTransform_def, Matrix.mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [abelianFourierMatrix_apply]
  have hcomm :
      (∏ k : Fin d, ZMod.stdAddChar (t k * s k)) = ∏ k : Fin d, ZMod.stdAddChar (s k * t k) :=
    Finset.prod_congr rfl fun k _ ↦ by rw [mul_comm]
  rw [hcomm]
  ring

/-- Identification of `abelianFourierTransform` with `ZMod.prodCharSum` scaled by $|G|^{-1/2}$. -/
theorem abelianFourierTransform_eq_prodCharSum {d : ℕ} {n : Fin d → ℕ} [∀ k, NeZero (n k)]
    (f : (∀ k : Fin d, ZMod (n k)) → ℂ) :
    abelianFourierTransform f =
      (Real.sqrt ((∏ k : Fin d, n k : ℕ) : ℝ) : ℂ)⁻¹ • ZMod.prodCharSum f := by
  ext t
  rw [abelianFourierTransform_apply, Pi.smul_apply, smul_eq_mul, ZMod.prodCharSum_apply]

/-- `abelianFourierTransform` maps `0` to `0`. -/
theorem abelianFourierTransform_zero {d : ℕ} {n : Fin d → ℕ} [∀ k, NeZero (n k)] :
    abelianFourierTransform (0 : (∀ k : Fin d, ZMod (n k)) → ℂ) = 0 := by
  rw [abelianFourierTransform_def, Matrix.mulVec_zero]

/-- Additivity of `abelianFourierTransform`. -/
theorem abelianFourierTransform_add {d : ℕ} {n : Fin d → ℕ} [∀ k, NeZero (n k)]
    (f g : (∀ k : Fin d, ZMod (n k)) → ℂ) :
    abelianFourierTransform (f + g) = abelianFourierTransform f + abelianFourierTransform g := by
  rw [abelianFourierTransform_def, abelianFourierTransform_def, abelianFourierTransform_def,
    Matrix.mulVec_add]

/-- Negation equivariance of `abelianFourierTransform`. -/
theorem abelianFourierTransform_neg {d : ℕ} {n : Fin d → ℕ} [∀ k, NeZero (n k)]
    (f : (∀ k : Fin d, ZMod (n k)) → ℂ) :
    abelianFourierTransform (-f) = -abelianFourierTransform f := by
  rw [abelianFourierTransform_def, abelianFourierTransform_def, Matrix.mulVec_neg]

/-- Subtractivity of `abelianFourierTransform`. -/
theorem abelianFourierTransform_sub {d : ℕ} {n : Fin d → ℕ} [∀ k, NeZero (n k)]
    (f g : (∀ k : Fin d, ZMod (n k)) → ℂ) :
    abelianFourierTransform (f - g) = abelianFourierTransform f - abelianFourierTransform g := by
  rw [sub_eq_add_neg, abelianFourierTransform_add, abelianFourierTransform_neg, sub_eq_add_neg]

/-- Complex scalar homogeneity of `abelianFourierTransform`. -/
theorem abelianFourierTransform_smul {d : ℕ} {n : Fin d → ℕ} [∀ k, NeZero (n k)]
    (c : ℂ) (f : (∀ k : Fin d, ZMod (n k)) → ℂ) :
    abelianFourierTransform (c • f) = c • abelianFourierTransform f := by
  rw [abelianFourierTransform_def, abelianFourierTransform_def, Matrix.mulVec_smul]

/-- Self-disjointness $\mathrm{supp}(f) \cap \mathrm{supp}(\hat f) = \emptyset$ on the finite
abelian product group $G = \prod_{k : \mathrm{Fin}\,d} \mathbb{Z}_{n_k}$. -/
def HasAbelianSelfDisjointSupport {d : ℕ} {n : Fin d → ℕ} [∀ k, NeZero (n k)]
    (f : (∀ k : Fin d, ZMod (n k)) → ℂ) : Prop :=
  Disjoint (Function.support f) (Function.support (abelianFourierTransform f))

/-- Definitional expansion of `HasAbelianSelfDisjointSupport`. -/
theorem hasAbelianSelfDisjointSupport_def {d : ℕ} {n : Fin d → ℕ} [∀ k, NeZero (n k)]
    (f : (∀ k : Fin d, ZMod (n k)) → ℂ) :
    HasAbelianSelfDisjointSupport f =
      Disjoint (Function.support f) (Function.support (abelianFourierTransform f)) := by rfl

/-- Unfolding equivalence for `HasAbelianSelfDisjointSupport`. -/
@[simp, grind =]
theorem hasAbelianSelfDisjointSupport_iff {d : ℕ} {n : Fin d → ℕ} [∀ k, NeZero (n k)]
    {f : (∀ k : Fin d, ZMod (n k)) → ℂ} :
    HasAbelianSelfDisjointSupport f ↔
      Disjoint (Function.support f) (Function.support (abelianFourierTransform f)) := by rfl

/-- Equivalence between `HasAbelianSelfDisjointSupport f` and disjointness of `Function.support f`
from `Function.support (ZMod.prodCharSum f)`. -/
theorem hasAbelianSelfDisjointSupport_iff_prodCharSum {d : ℕ} {n : Fin d → ℕ} [∀ k, NeZero (n k)]
    {f : (∀ k : Fin d, ZMod (n k)) → ℂ} :
    HasAbelianSelfDisjointSupport f ↔
      Disjoint (Function.support f) (Function.support (ZMod.prodCharSum f)) := by
  have hsupp :
      Function.support ((Real.sqrt ((∏ k : Fin d, n k : ℕ) : ℝ) : ℂ)⁻¹ • ZMod.prodCharSum f) =
        Function.support (ZMod.prodCharSum f) :=
    Function.support_const_smul_of_ne_zero _ _ (inv_sqrt_prod_ne_zero n)
  rw [hasAbelianSelfDisjointSupport_iff, abelianFourierTransform_eq_prodCharSum, hsupp]

/-- The $S \times S'$ submatrix $F|_{S \times S'}$ of `abelianFourierMatrix n`. -/
noncomputable def abelianFourierSubmatrix {d : ℕ} {n : Fin d → ℕ} [∀ k, NeZero (n k)]
    (S S' : Finset (∀ k, ZMod (n k))) : Matrix S S' ℂ :=
  (abelianFourierMatrix n).submatrix Subtype.val Subtype.val

/-- Definitional expansion of `abelianFourierSubmatrix`. -/
theorem abelianFourierSubmatrix_def {d : ℕ} {n : Fin d → ℕ} [∀ k, NeZero (n k)]
    (S S' : Finset (∀ k, ZMod (n k))) :
    abelianFourierSubmatrix S S' =
      (abelianFourierMatrix n).submatrix Subtype.val Subtype.val := by rfl

/-- Entrywise evaluation of `abelianFourierSubmatrix`. -/
@[simp, grind =]
theorem abelianFourierSubmatrix_apply {d : ℕ} {n : Fin d → ℕ} [∀ k, NeZero (n k)]
    (S S' : Finset (∀ k, ZMod (n k))) (i : S) (j : S') :
    abelianFourierSubmatrix S S' i j =
      (Real.sqrt ((∏ k : Fin d, n k : ℕ) : ℝ) : ℂ)⁻¹ *
        ∏ k : Fin d, ZMod.stdAddChar ((i : ∀ k, ZMod (n k)) k * (j : ∀ k, ZMod (n k)) k) := by
  rw [abelianFourierSubmatrix_def, Matrix.submatrix_apply, abelianFourierMatrix_apply]

/-- Restricted multiplication identity for `abelianFourierSubmatrix` when
$\mathrm{supp}(f) \subseteq S'$. -/
theorem abelianFourierSubmatrix_mulVec_vecRestrict {d : ℕ} {n : Fin d → ℕ} [∀ k, NeZero (n k)]
    (f : (∀ k, ZMod (n k)) → ℂ) (S S' : Finset (∀ k, ZMod (n k)))
    (hS' : Function.support f ⊆ (S' : Set (∀ k, ZMod (n k)))) :
    (abelianFourierSubmatrix S S').mulVec (vecRestrict f S') =
      vecRestrict (abelianFourierTransform f) S := by
  ext i
  rw [Matrix.mulVec, dotProduct, vecRestrict_apply, abelianFourierTransform_apply]
  have hcoe :
      ∑ j : S', abelianFourierSubmatrix S S' i j * vecRestrict f S' j =
        (Real.sqrt ((∏ k : Fin d, n k : ℕ) : ℝ) : ℂ)⁻¹ *
          ∑ s ∈ S', f s * ∏ k : Fin d, ZMod.stdAddChar (s k * (i : ∀ k, ZMod (n k)) k) := by
    rw [Finset.mul_sum, ← Finset.sum_coe_sort S']
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [abelianFourierSubmatrix_apply, vecRestrict_apply]
    have hcomm :
        (∏ k : Fin d, ZMod.stdAddChar ((i : ∀ k, ZMod (n k)) k * (j : ∀ k, ZMod (n k)) k)) =
          ∏ k : Fin d, ZMod.stdAddChar ((j : ∀ k, ZMod (n k)) k * (i : ∀ k, ZMod (n k)) k) :=
      Finset.prod_congr rfl fun k _ ↦ by rw [mul_comm]
    rw [hcomm]
    ring
  rw [hcoe]
  congr 1
  refine Finset.sum_subset (Finset.subset_univ S') fun s _ hs ↦ ?_
  have hfs : f s = 0 := by
    by_contra hne
    exact hs (hS' hne)
  rw [hfs, zero_mul]

/-- Existence of a non-zero signal $f$ on $G = \prod_{k : \mathrm{Fin}\,d} \mathbb{Z}_{n_k}$ with
self-disjoint Fourier support is equivalent to existence of a singular principal submatrix of
`abelianFourierMatrix n`. -/
theorem exists_abelianSelfDisjointSupport_iff_exists_det_eq_zero {d : ℕ} (n : Fin d → ℕ)
    [∀ k, NeZero (n k)] :
    (∃ f : (∀ k, ZMod (n k)) → ℂ, f ≠ 0 ∧ HasAbelianSelfDisjointSupport f) ↔
      ∃ S : Finset (∀ k, ZMod (n k)), (abelianFourierSubmatrix S S).det = 0 := by
  classical
  constructor
  · rintro ⟨f, hf_ne, hdisj⟩
    let S : Finset (∀ k, ZMod (n k)) := (Function.support f).toFinset
    have hS : (S : Set (∀ k, ZMod (n k))) = Function.support f :=
      Set.coe_toFinset (Function.support f)
    refine ⟨S, ?_⟩
    have hmul : (abelianFourierSubmatrix S S).mulVec (vecRestrict f S) = 0 := by
      rw [abelianFourierSubmatrix_mulVec_vecRestrict f S S (by rw [hS])]
      ext i
      rw [vecRestrict_apply, Pi.zero_apply]
      by_contra hne
      exact Set.disjoint_left.mp hdisj (hS ▸ i.2) hne
    exact Matrix.exists_mulVec_eq_zero_iff.mp
      ⟨vecRestrict f S, vecRestrict_ne_zero_of_support_subset hf_ne (by rw [hS]), hmul⟩
  · rintro ⟨S, hdet⟩
    obtain ⟨v, hv_ne, hmul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    let f : (∀ k, ZMod (n k)) → ℂ := fun x ↦ if hx : x ∈ S then v ⟨x, hx⟩ else 0
    have hf_ne : f ≠ 0 := by
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hv_ne
      intro hf0
      have hval := congrFun hf0 i.1
      simp only [f, i.2, ↓reduceDIte, Pi.zero_apply] at hval
      exact hi hval
    have hsupp : Function.support f ⊆ (S : Set (∀ k, ZMod (n k))) := by
      intro x hx
      by_contra hxS
      have hxS' : x ∉ S := hxS
      exact hx (by simp [f, hxS'])
    have hrestr : vecRestrict f S = v := by
      ext i
      simp [vecRestrict_apply, f, i.2]
    refine ⟨f, hf_ne, ?_⟩
    rw [hasAbelianSelfDisjointSupport_iff, Set.disjoint_left]
    intro x hx_supp hx_hat
    have hxS : x ∈ S := hsupp hx_supp
    have hval := congrFun (abelianFourierSubmatrix_mulVec_vecRestrict f S S hsupp) ⟨x, hxS⟩
    rw [hrestr, hmul, Pi.zero_apply, vecRestrict_apply] at hval
    exact hx_hat hval.symm

/-- Scoped `NeZero` instance for appended modulus tuples `Fin.append n₁ n₂`. -/
scoped instance abelianInstNeZeroFinAppend {d₁ d₂ : ℕ} {n₁ : Fin d₁ → ℕ} {n₂ : Fin d₂ → ℕ}
    [∀ i, NeZero (n₁ i)] [∀ j, NeZero (n₂ j)] (k : Fin (d₁ + d₂)) :
    NeZero (Fin.append n₁ n₂ k) :=
  Fin.addCases (fun i ↦ by rw [Fin.append_left]; infer_instance)
    (fun j ↦ by rw [Fin.append_right]; infer_instance) k

private lemma zmod_cast_cast_of_eq {a b : ℕ} (h : a = b) (u : ZMod a) :
    (ZMod.cast (ZMod.cast u : ZMod b) : ZMod a) = u := by
  subst h
  cases a with
  | zero => rfl
  | succ m =>
    rw [ZMod.cast_eq_val, ZMod.natCast_zmod_val, ZMod.cast_eq_val, ZMod.natCast_zmod_val]

private lemma zmod_stdAddChar_cast_mul {a b : ℕ} [NeZero a] [NeZero b] (h : a = b)
    (u : ZMod a) (v : ZMod b) :
    ZMod.stdAddChar ((ZMod.cast u : ZMod b) * v) = ZMod.stdAddChar (u * ZMod.cast v) := by
  subst h
  have hu : (ZMod.cast u : ZMod a) = u := by rw [ZMod.cast_eq_val, ZMod.natCast_zmod_val]
  have hv : (ZMod.cast v : ZMod a) = v := by rw [ZMod.cast_eq_val, ZMod.natCast_zmod_val]
  rw [hu, hv]

/-- Direct-factor group embedding $x \mapsto (x, 0)$ from $G = \prod_{i : \mathrm{Fin}\,d_1}
\mathbb{Z}_{n_1(i)}$ into $G \times G' = \prod_{k : \mathrm{Fin}(d_1 + d_2)}
\mathbb{Z}_{(\mathrm{Fin.append}\;n_1\;n_2)(k)}$. -/
def abelianEmbedLeft {d₁ d₂ : ℕ} {n₁ : Fin d₁ → ℕ} {n₂ : Fin d₂ → ℕ}
    (x : ∀ i : Fin d₁, ZMod (n₁ i)) :
    ∀ k : Fin (d₁ + d₂), ZMod (Fin.append n₁ n₂ k) :=
  @Fin.addCases d₁ d₂ (fun k ↦ ZMod (Fin.append n₁ n₂ k))
    (fun i ↦ ZMod.cast (x i)) (fun _ ↦ 0)

/-- Definitional expansion of `abelianEmbedLeft`. -/
theorem abelianEmbedLeft_def {d₁ d₂ : ℕ} {n₁ : Fin d₁ → ℕ} {n₂ : Fin d₂ → ℕ}
    (x : ∀ i : Fin d₁, ZMod (n₁ i)) :
    abelianEmbedLeft (n₂ := n₂) x =
      @Fin.addCases d₁ d₂ (fun k ↦ ZMod (Fin.append n₁ n₂ k))
        (fun i ↦ ZMod.cast (x i)) (fun _ ↦ 0) := by rfl

private lemma abelianEmbedLeft_castAdd {d₁ d₂ : ℕ} {n₁ : Fin d₁ → ℕ} {n₂ : Fin d₂ → ℕ}
    (x : ∀ i : Fin d₁, ZMod (n₁ i)) (i : Fin d₁) :
    abelianEmbedLeft (n₂ := n₂) x (Fin.castAdd d₂ i) = ZMod.cast (x i) :=
  Fin.addCases_left i

private lemma abelianEmbedLeft_natAdd {d₁ d₂ : ℕ} {n₁ : Fin d₁ → ℕ} {n₂ : Fin d₂ → ℕ}
    (x : ∀ i : Fin d₁, ZMod (n₁ i)) (j : Fin d₂) :
    abelianEmbedLeft (n₂ := n₂) x (Fin.natAdd d₁ j) = 0 :=
  Fin.addCases_right j

private lemma abelianEmbedLeft_injective {d₁ d₂ : ℕ} {n₁ : Fin d₁ → ℕ} {n₂ : Fin d₂ → ℕ} :
    Function.Injective (abelianEmbedLeft (n₁ := n₁) (n₂ := n₂)) := by
  intro x₁ x₂ h
  ext i
  have hi := congrFun h (Fin.castAdd d₂ i)
  rw [abelianEmbedLeft_castAdd, abelianEmbedLeft_castAdd] at hi
  have hcast :=
    congrArg (ZMod.cast : ZMod (Fin.append n₁ n₂ (Fin.castAdd d₂ i)) → ZMod (n₁ i)) hi
  rwa [zmod_cast_cast_of_eq (Fin.append_left n₁ n₂ i).symm,
    zmod_cast_cast_of_eq (Fin.append_left n₁ n₂ i).symm] at hcast

/-- Zero-extension $f \mapsto ((x, y) \mapsto [y = 0]\,f(x))$ of a function on
$G = \prod_{i : \mathrm{Fin}\,d_1} \mathbb{Z}_{n_1(i)}$ to the product group
$G \times G' = \prod_{k : \mathrm{Fin}(d_1 + d_2)}
\mathbb{Z}_{(\mathrm{Fin.append}\;n_1\;n_2)(k)}$. -/
def abelianZeroExtend {d₁ d₂ : ℕ} {n₁ : Fin d₁ → ℕ} {n₂ : Fin d₂ → ℕ}
    (f : (∀ i : Fin d₁, ZMod (n₁ i)) → ℂ)
    (z : ∀ k : Fin (d₁ + d₂), ZMod (Fin.append n₁ n₂ k)) : ℂ :=
  if ∀ j : Fin d₂, z (Fin.natAdd d₁ j) = 0 then
    f (fun i : Fin d₁ ↦ ZMod.cast (z (Fin.castAdd d₂ i)))
  else 0

/-- Definitional expansion of `abelianZeroExtend`. -/
theorem abelianZeroExtend_def {d₁ d₂ : ℕ} {n₁ : Fin d₁ → ℕ} {n₂ : Fin d₂ → ℕ}
    (f : (∀ i : Fin d₁, ZMod (n₁ i)) → ℂ) :
    abelianZeroExtend (n₂ := n₂) f = fun z ↦
      if ∀ j : Fin d₂, z (Fin.natAdd d₁ j) = 0 then
        f (fun i : Fin d₁ ↦ ZMod.cast (z (Fin.castAdd d₂ i)))
      else 0 := by rfl

/-- Pointwise evaluation of `abelianZeroExtend`. -/
@[simp, grind =]
theorem abelianZeroExtend_apply {d₁ d₂ : ℕ} {n₁ : Fin d₁ → ℕ} {n₂ : Fin d₂ → ℕ}
    (f : (∀ i : Fin d₁, ZMod (n₁ i)) → ℂ)
    (z : ∀ k : Fin (d₁ + d₂), ZMod (Fin.append n₁ n₂ k)) :
    abelianZeroExtend (n₂ := n₂) f z =
      if ∀ j : Fin d₂, z (Fin.natAdd d₁ j) = 0 then
        f (fun i : Fin d₁ ↦ ZMod.cast (z (Fin.castAdd d₂ i)))
      else 0 := by rfl

/-- Evaluating `abelianZeroExtend f` on an embedded element `(x, 0)` recovers `f x`. -/
theorem abelianZeroExtend_embedLeft {d₁ d₂ : ℕ} {n₁ : Fin d₁ → ℕ} {n₂ : Fin d₂ → ℕ}
    (f : (∀ i : Fin d₁, ZMod (n₁ i)) → ℂ) (x : ∀ i : Fin d₁, ZMod (n₁ i)) :
    abelianZeroExtend (n₂ := n₂) f (abelianEmbedLeft (n₂ := n₂) x) = f x := by
  rw [abelianZeroExtend_apply]
  split_ifs with hz
  · congr 1
    ext i
    rw [abelianEmbedLeft_castAdd]
    exact zmod_cast_cast_of_eq (Fin.append_left n₁ n₂ i).symm (x i)
  · exfalso
    exact hz fun j ↦ abelianEmbedLeft_natAdd x j

/-- Zero-extension preserves non-vanishing: if $f \neq 0$ on $G$, then
`abelianZeroExtend f ≠ 0` on $G \times G'$. -/
theorem abelianZeroExtend_ne_zero {d₁ d₂ : ℕ} {n₁ : Fin d₁ → ℕ} {n₂ : Fin d₂ → ℕ}
    {f : (∀ i : Fin d₁, ZMod (n₁ i)) → ℂ} (hf : f ≠ 0) :
    abelianZeroExtend (n₂ := n₂) f ≠ 0 := by
  obtain ⟨x, hx⟩ := Function.ne_iff.mp hf
  intro h0
  have hval := congrFun h0 (abelianEmbedLeft (n₂ := n₂) x)
  rw [abelianZeroExtend_embedLeft, Pi.zero_apply] at hval
  exact hx hval

/-- Exact Fourier transform of `abelianZeroExtend f`: it depends only on the $G$-projection of the
frequency variable and equals $|G'|^{-1/2}$ times `abelianFourierTransform f`. -/
theorem abelianFourierTransform_abelianZeroExtend {d₁ d₂ : ℕ} {n₁ : Fin d₁ → ℕ}
    {n₂ : Fin d₂ → ℕ} [∀ i, NeZero (n₁ i)] [∀ j, NeZero (n₂ j)]
    (f : (∀ i : Fin d₁, ZMod (n₁ i)) → ℂ)
    (z : ∀ k : Fin (d₁ + d₂), ZMod (Fin.append n₁ n₂ k)) :
    abelianFourierTransform (abelianZeroExtend (n₂ := n₂) f) z =
      (Real.sqrt ((∏ j : Fin d₂, n₂ j : ℕ) : ℝ) : ℂ)⁻¹ *
        abelianFourierTransform f (fun i : Fin d₁ ↦ ZMod.cast (z (Fin.castAdd d₂ i))) := by
  classical
  let img : Finset (∀ k : Fin (d₁ + d₂), ZMod (Fin.append n₁ n₂ k)) :=
    Finset.univ.image (abelianEmbedLeft (n₁ := n₁) (n₂ := n₂))
  have hprod_n :
      (∏ k : Fin (d₁ + d₂), Fin.append n₁ n₂ k) = (∏ i : Fin d₁, n₁ i) * (∏ j : Fin d₂, n₂ j) := by
    rw [Fin.prod_univ_add]
    simp
  have hsqrt :
      (Real.sqrt ((∏ k : Fin (d₁ + d₂), Fin.append n₁ n₂ k : ℕ) : ℝ) : ℂ)⁻¹ =
        (Real.sqrt ((∏ j : Fin d₂, n₂ j : ℕ) : ℝ) : ℂ)⁻¹ *
          (Real.sqrt ((∏ i : Fin d₁, n₁ i : ℕ) : ℝ) : ℂ)⁻¹ := by
    rw [hprod_n, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _), Complex.ofReal_mul, mul_inv,
      mul_comm]
  have hsum_img :
      (∑ s : (∀ k : Fin (d₁ + d₂), ZMod (Fin.append n₁ n₂ k)),
          abelianZeroExtend (n₂ := n₂) f s *
            ∏ k : Fin (d₁ + d₂), ZMod.stdAddChar (s k * z k)) =
        ∑ s ∈ img,
          abelianZeroExtend (n₂ := n₂) f s *
            ∏ k : Fin (d₁ + d₂), ZMod.stdAddChar (s k * z k) := by
    refine (Finset.sum_subset (Finset.subset_univ img) fun s _ hs ↦ ?_).symm
    have hnot : ¬ ∀ j : Fin d₂, s (Fin.natAdd d₁ j) = 0 := by
      intro hz0
      apply hs
      refine Finset.mem_image.mpr
        ⟨fun i : Fin d₁ ↦ ZMod.cast (s (Fin.castAdd d₂ i)), Finset.mem_univ _, ?_⟩
      ext k
      refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
      · rw [abelianEmbedLeft_castAdd]
        exact zmod_cast_cast_of_eq (Fin.append_left n₁ n₂ i) (s (Fin.castAdd d₂ i))
      · rw [abelianEmbedLeft_natAdd, hz0 j]
    simp [abelianZeroExtend_apply, hnot]
  rw [abelianFourierTransform_apply, hsqrt, hsum_img,
    Finset.sum_image (fun x₁ _ x₂ _ h ↦ abelianEmbedLeft_injective h),
    abelianFourierTransform_apply, mul_assoc]
  congr 2
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [abelianZeroExtend_embedLeft, Fin.prod_univ_add]
  have hright :
      (∏ j : Fin d₂,
          ZMod.stdAddChar
            (abelianEmbedLeft (n₂ := n₂) x (Fin.natAdd d₁ j) * z (Fin.natAdd d₁ j))) = 1 := by
    refine Finset.prod_eq_one fun j _ ↦ ?_
    rw [abelianEmbedLeft_natAdd, zero_mul, AddChar.map_zero_eq_one]
  rw [hright, mul_one]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [abelianEmbedLeft_castAdd]
  exact zmod_stdAddChar_cast_mul (Fin.append_left n₁ n₂ i).symm (x i) (z (Fin.castAdd d₂ i))

/-- Zero-extending a function $f$ with self-disjoint Fourier support from $G$ to $G \times G'$
preserves `HasAbelianSelfDisjointSupport`. -/
theorem hasAbelianSelfDisjointSupport_abelianZeroExtend {d₁ d₂ : ℕ} {n₁ : Fin d₁ → ℕ}
    {n₂ : Fin d₂ → ℕ} [∀ i, NeZero (n₁ i)] [∀ j, NeZero (n₂ j)]
    {f : (∀ i : Fin d₁, ZMod (n₁ i)) → ℂ} (hf : HasAbelianSelfDisjointSupport f) :
    HasAbelianSelfDisjointSupport (abelianZeroExtend (n₂ := n₂) f) := by
  rw [hasAbelianSelfDisjointSupport_iff, Set.disjoint_left]
  intro z hz_supp hz_hat
  have hz_right : ∀ j : Fin d₂, z (Fin.natAdd d₁ j) = 0 := by
    by_contra hnot
    exact hz_supp (by simp [abelianZeroExtend_apply, hnot])
  let z₁ : ∀ i : Fin d₁, ZMod (n₁ i) := fun i ↦ ZMod.cast (z (Fin.castAdd d₂ i))
  have hz₁_supp : z₁ ∈ Function.support f := by
    rw [Function.mem_support]
    have hval : abelianZeroExtend (n₂ := n₂) f z = f z₁ := by
      simp [abelianZeroExtend_apply, hz_right, z₁]
    rwa [← hval]
  have hz₁_hat : z₁ ∈ Function.support (abelianFourierTransform f) := by
    rw [Function.mem_support] at hz_hat ⊢
    rw [abelianFourierTransform_abelianZeroExtend,
      mul_ne_zero_iff_left (inv_sqrt_prod_ne_zero n₂)] at hz_hat
    exact hz_hat
  exact Set.disjoint_left.mp hf hz₁_supp hz₁_hat

end AbelianProductGroups

end Papers.arxiv_2608_06335
