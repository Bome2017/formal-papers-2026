module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Severin Schraven, Simone Warzel,
   "Fractional Quantum Hall States: Infinite Matrix Product Representation and its
   Implications", arXiv:2601.12165 (v3), https://arxiv.org/abs/2601.12165. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Data.PNat.Basic

import Mathlib.Tactic.Ring

/-!
# Virtual Fock Space, Momentum Eigenspaces, and $D_\ell^\pm, W_m$ Operators

Formalization of Section 2.1--2.2 (constructions and momentum grading) of Schraven and Warzel,
*"Fractional Quantum Hall States: Infinite Matrix Product Representation and its Implications"*
(`arXiv:2601.12165v3`).

## Main declarations

- `VirtualFock`, `fockKet`, `fockVac`, `fockHilbertBasis`, `VirtualFockCore`, `toFock`,
  `coreKet`, `coreVac`, `coreBasis`, `denseRange_toFock`, `inner_toFock_eq`, `sum_coreBasis_repr`.
- `annihilMode`, `createMode`, `csqrt_nat_mul_self`, `csqrt_sub_add`, `annihilMode_comm`,
  `createMode_comm`, `annihilMode_createMode_commutator`, `inner_annihilMode_left`.
- `momentumWeight`, `totalMomentumOp`, `momentumSubspace`, `momentumSubspaceInt`,
  `isHilbertSum_momentumSubspace`, `projMomentum`, `hasSum_projMomentum`.
- `pnatIcc`, `momentumComps`, `modeProd`, `dExpSeries`, `dExpInt`, `DPlus`, `DMinus`,
  `dMinusAdj`, `dPlusAdj`, `WOp`, `wOp_apply_eq_sum`, `wOp_apply_eq_tsum`,
  `wOp_mem_momentumSubspace`.

## Formalization Notes

None. Since $D_\ell^+$ carries $(-1)^k$ while $D_\ell^-$ does not, $(D_\ell^-)^*$ is
`dMinusAdj` and $(D_\ell^+)^*$ is `dPlusAdj`.
-/

public section

namespace Papers.arxiv_2601_12165
open scoped ComplexConjugate InnerProductSpace
noncomputable section

section VirtualFockSpace

/-- Virtual bosonic Fock space
$\mathcal{H} = \ell^2(\mathbb{N}_+ \to_0 \mathbb{N}; \mathbb{C})$. -/
abbrev VirtualFock : Type := lp (fun _ : (ℕ+ →₀ ℕ) ↦ ℂ) 2
/-- Occupation-number ket $|p\rangle$ in `VirtualFock`. -/
@[expose] def fockKet (p : ℕ+ →₀ ℕ) : VirtualFock := lp.single 2 p (1 : ℂ)
/-- Vacuum state $|0\rangle$ in `VirtualFock`. -/
@[expose] def fockVac : VirtualFock := fockKet 0
/-- Inner product of two occupation-number kets in `VirtualFock`. -/
@[simp] theorem inner_fockKet (p q : ℕ+ →₀ ℕ) :
    ⟪fockKet p, fockKet q⟫_ℂ = if p = q then 1 else 0 := by
  classical
  rw [fockKet, fockKet, lp.inner_single_left, lp.single_apply, Pi.single_apply]
  split_ifs with h <;> [subst h; skip] <;> simp
/-- The occupation-number kets form an orthonormal family in `VirtualFock`. -/
theorem orthonormal_fockKet : Orthonormal ℂ fockKet := by
  classical
  exact orthonormal_iff_ite.mpr inner_fockKet
/-- Canonical Hilbert basis of `VirtualFock` given by occupation-number kets. -/
def fockHilbertBasis : HilbertBasis (ℕ+ →₀ ℕ) ℂ VirtualFock :=
  HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ VirtualFock)
/-- Coercion of `fockHilbertBasis` yields `fockKet`. -/
@[simp] theorem coe_fockHilbertBasis : ⇑fockHilbertBasis = fockKet := by
  ext1 p; rw [← fockHilbertBasis.repr_symm_single]; rfl

/-- Dense core subspace $\mathcal{H}_0 = \mathrm{span}_{\mathbb{C}}\{|p\rangle\}$. -/
abbrev VirtualFockCore : Submodule ℂ VirtualFock := Submodule.span ℂ (Set.range fockKet)
/-- Canonical isometric embedding $\mathcal{H}_0 \hookrightarrow \mathcal{H}$. -/
@[expose] def toFock : VirtualFockCore →ₗᵢ[ℂ] VirtualFock := VirtualFockCore.subtypeₗᵢ
/-- Coercion of `toFock x` equals the underlying vector in `VirtualFock`. -/
theorem toFock_apply (x : VirtualFockCore) : toFock x = (x : VirtualFock) := rfl
/-- The embedding `toFock` has dense range in `VirtualFock`. -/
theorem denseRange_toFock : DenseRange toFock := by
  rw [denseRange_iff_closure_range,
    show Set.range toFock = (VirtualFockCore : Set VirtualFock) from by ext v; simp [toFock],
    ← Submodule.topologicalClosure_coe,
    show VirtualFockCore.topologicalClosure = ⊤ from by
      simpa only [coe_fockHilbertBasis] using fockHilbertBasis.dense_span]; rfl

/-- Occupation-number ket $|p\rangle$ viewed in `VirtualFockCore`. -/
@[expose] def coreKet (p : ℕ+ →₀ ℕ) : VirtualFockCore := ⟨fockKet p, Submodule.subset_span ⟨p, rfl⟩⟩
/-- Vacuum state $|0\rangle$ viewed in `VirtualFockCore`. -/
abbrev coreVac : VirtualFockCore := coreKet 0
/-- Defining equation `coreVac = coreKet 0`. -/
theorem coreVac_def : coreVac = coreKet 0 := rfl
/-- Image of `coreKet p` under `toFock` is `fockKet p`. -/
@[simp] theorem toFock_coreKet (p : ℕ+ →₀ ℕ) : toFock (coreKet p) = fockKet p := rfl
/-- Canonical algebraic basis of `VirtualFockCore` given by `coreKet`. -/
def coreBasis : Module.Basis (ℕ+ →₀ ℕ) ℂ VirtualFockCore :=
  Module.Basis.span orthonormal_fockKet.linearIndependent
/-- Evaluating `coreBasis` at `p` yields `coreKet p`. -/
@[simp] theorem coreBasis_apply (p : ℕ+ →₀ ℕ) : coreBasis p = coreKet p := by
  simp [coreBasis, coreKet]
/-- Inner product of two core kets. -/
theorem inner_coreKet (p q : ℕ+ →₀ ℕ) :
    ⟪toFock (coreKet p), toFock (coreKet q)⟫_ℂ = if p = q then 1 else 0 := inner_fockKet p q
/-- Finite basis expansion of any vector `x : VirtualFockCore` in `coreKet`. -/
theorem sum_coreBasis_repr (x : VirtualFockCore) :
    ∑ p ∈ (coreBasis.repr x).support, coreBasis.repr x p • coreKet p = x := by
  simpa only [Finsupp.linearCombination_apply, Finsupp.sum, coreBasis_apply] using
    coreBasis.linearCombination_repr x
/-- Algebraic formula for the inner product of core vectors in terms of basis coordinates. -/
theorem inner_toFock_eq (x y : VirtualFockCore) :
    ⟪toFock x, toFock y⟫_ℂ =
      (coreBasis.repr x).sum fun p c ↦ starRingEnd ℂ c * coreBasis.repr y p := by
  have hrep (z : VirtualFockCore) :
      toFock z = Finsupp.linearCombination ℂ fockKet (coreBasis.repr z) := by
    simpa [Finsupp.linearCombination_apply, Finsupp.sum, toFock_coreKet] using
      (congrArg toFock (coreBasis.linearCombination_repr z)).symm
  rw [hrep x, hrep y, orthonormal_fockKet.inner_finsupp_eq_sum_left]
private lemma inner_toFock_ext {A B : Module.End ℂ VirtualFockCore}
    (h : ∀ p q : ℕ+ →₀ ℕ, ⟪toFock (A (coreKet p)), toFock (coreKet q)⟫_ℂ =
      ⟪toFock (coreKet p), toFock (B (coreKet q))⟫_ℂ)
    (x y : VirtualFockCore) : ⟪toFock (A x), toFock y⟫_ℂ = ⟪toFock x, toFock (B y)⟫_ℂ := by
  conv_lhs => rw [← sum_coreBasis_repr x, ← sum_coreBasis_repr y]
  conv_rhs => rw [← sum_coreBasis_repr x, ← sum_coreBasis_repr y]
  simp only [map_sum, map_smul, toFock_apply, sum_inner, inner_sum, inner_smul_left,
    inner_smul_right]
  exact Finset.sum_congr rfl fun q _ ↦ congrArg _ <|
    Finset.sum_congr rfl fun p _ ↦ congrArg _ (by simpa only [toFock_apply] using h p q)

end VirtualFockSpace

section ModeOperators

/-- Bosonic annihilation operator $a_n$ of mode $n \in \mathbb{N}_+$ on `VirtualFockCore`. -/
def annihilMode (n : ℕ+) : Module.End ℂ VirtualFockCore :=
  coreBasis.constr ℂ fun p ↦ if p n = 0 then 0
    else (Real.sqrt ((n : ℕ) * p n) : ℂ) • coreKet (p - Finsupp.single n 1)
/-- Bosonic creation operator $a_n^*$ of mode $n \in \mathbb{N}_+$ on `VirtualFockCore`. -/
def createMode (n : ℕ+) : Module.End ℂ VirtualFockCore :=
  coreBasis.constr ℂ fun p ↦
    (Real.sqrt ((n : ℕ) * (p n + 1)) : ℂ) • coreKet (p + Finsupp.single n 1)
/-- Action of `annihilMode n` on a basis ket `coreKet p`. -/
@[simp] theorem annihilMode_coreKet (n : ℕ+) (p : ℕ+ →₀ ℕ) :
    annihilMode n (coreKet p) = if p n = 0 then 0
      else (Real.sqrt ((n : ℕ) * p n) : ℂ) • coreKet (p - Finsupp.single n 1) := by
  rw [annihilMode, ← coreBasis_apply]; exact coreBasis.constr_basis ℂ _ p
/-- Annihilation operators annihilate the vacuum `coreVac`. -/
theorem annihilMode_coreVac (n : ℕ+) : annihilMode n coreVac = 0 := by simp [coreVac]
/-- Action of `createMode n` on a basis ket `coreKet p`. -/
@[simp] theorem createMode_coreKet (n : ℕ+) (p : ℕ+ →₀ ℕ) :
    createMode n (coreKet p) =
      (Real.sqrt ((n : ℕ) * (p n + 1)) : ℂ) • coreKet (p + Finsupp.single n 1) := by
  rw [createMode, ← coreBasis_apply]; exact coreBasis.constr_basis ℂ _ p
private lemma finsupp_add_sub_single {p : ℕ+ →₀ ℕ} {n : ℕ+} (hn : p n ≠ 0) :
    p - Finsupp.single n 1 + Finsupp.single n 1 = p := by
  ext k; simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
    Finsupp.single_apply]; split_ifs with hk <;> [subst hk; skip] <;> omega
private lemma finsupp_sub_add_single (p : ℕ+ →₀ ℕ) (n : ℕ+) :
    p + Finsupp.single n 1 - Finsupp.single n 1 = p := by
  ext k; simp only [Finsupp.coe_tsub, Finsupp.coe_add, Pi.sub_apply, Pi.add_apply,
    Finsupp.single_apply]; split_ifs <;> omega
/-- Squaring `(Real.sqrt ((a : ℕ) * (b : ℕ)) : ℂ)` yields `(a : ℂ) * b`. -/
theorem csqrt_nat_mul_self (a b : ℕ) :
    (Real.sqrt ((a : ℕ) * (b : ℕ)) : ℂ) * Real.sqrt ((a : ℕ) * (b : ℕ)) = (a : ℂ) * b := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]; push_cast; ring
/-- Simplification of `Real.sqrt (a * ((b - 1 : ℕ) + 1))` when `b ≠ 0`. -/
theorem csqrt_sub_add (a b : ℕ) (hb : b ≠ 0) :
    (Real.sqrt ((a : ℝ) * ((b - 1 : ℕ) + 1)) : ℂ) = Real.sqrt ((a : ℕ) * (b : ℕ)) := by
  rw [show ((b - 1 : ℕ) : ℝ) + 1 = b by exact_mod_cast Nat.sub_add_cancel (Nat.pos_of_ne_zero hb)]

/-- Annihilation operators commute pairwise: $a_n a_m = a_m a_n$. -/
theorem annihilMode_comm (n m : ℕ+) :
    annihilMode n * annihilMode m = annihilMode m * annihilMode n := by
  refine coreBasis.ext fun p ↦ ?_
  simp only [coreBasis_apply, mul_apply_eq_comp, annihilMode_coreKet]
  rcases eq_or_ne n m with rfl | hnm
  · rfl
  · by_cases hn : p n = 0 <;> by_cases hm : p m = 0
    · simp [hn, hm]
    · simp [hn, hm]
    · simp [hn, hm]
    · simp only [hn, hm, ↓reduceIte, map_smul, annihilMode_coreKet, Finsupp.coe_tsub,
        Pi.sub_apply, Finsupp.single_eq_of_ne hnm, Finsupp.single_eq_of_ne hnm.symm, tsub_zero,
        smul_smul, ← Complex.ofReal_mul]
      rw [mul_comm (Real.sqrt _), show p - Finsupp.single m 1 - Finsupp.single n 1 =
        p - Finsupp.single n 1 - Finsupp.single m 1 from by
          ext k; simp only [Finsupp.coe_tsub, Pi.sub_apply]; omega]
/-- Commutator of annihilation operators vanishes: $[a_n, a_m] = 0$. -/
theorem annihilMode_commutator (n m : ℕ+) :
    annihilMode n * annihilMode m - annihilMode m * annihilMode n = 0 :=
  sub_eq_zero.mpr (annihilMode_comm n m)
/-- Creation operators commute pairwise: $a_n^* a_m^* = a_m^* a_n^*$. -/
theorem createMode_comm (n m : ℕ+) :
    createMode n * createMode m = createMode m * createMode n := by
  refine coreBasis.ext fun p ↦ ?_
  simp only [coreBasis_apply, mul_apply_eq_comp, createMode_coreKet, map_smul, smul_smul]
  rcases eq_or_ne n m with rfl | hnm
  · rfl
  · simp [Finsupp.single_eq_of_ne hnm, Finsupp.single_eq_of_ne hnm.symm,
      add_right_comm p (Finsupp.single m 1), mul_comm]
/-- Commutator of creation operators vanishes: $[a_n^*, a_m^*] = 0$. -/
theorem createMode_commutator (n m : ℕ+) :
    createMode n * createMode m - createMode m * createMode n = 0 :=
  sub_eq_zero.mpr (createMode_comm n m)
/-- Canonical commutation relation $[a_n, a_m^*] = n \delta_{n,m} \mathbf{1}$. -/
theorem annihilMode_createMode_commutator (n m : ℕ+) :
    annihilMode n * createMode m - createMode m * annihilMode n =
      (if n = m then (n : ℂ) else 0) • (1 : Module.End ℂ VirtualFockCore) := by
  refine coreBasis.ext fun p ↦ ?_
  simp only [coreBasis_apply, LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.smul_apply,
    one_apply_eq_self]
  rcases eq_or_ne n m with rfl | hnm
  · simp only [↓reduceIte, createMode_coreKet, map_smul, annihilMode_coreKet, Finsupp.coe_add,
      Pi.add_apply, Finsupp.single_eq_same, Nat.add_eq_zero_iff, one_ne_zero, and_false,
      finsupp_sub_add_single, smul_smul]
    by_cases hp : p n = 0
    · simp [hp, ← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ (n : ℕ))]
    · simp only [hp, ↓reduceIte, map_smul, createMode_coreKet, Finsupp.coe_tsub, Pi.sub_apply,
        Finsupp.single_eq_same, smul_smul, finsupp_add_sub_single hp]
      rw [csqrt_sub_add (n : ℕ) (p n) hp, Nat.cast_add, Nat.cast_one,
        show ((n : ℝ) * ((p n : ℝ) + 1)) = ((n : ℕ) * ((p n + 1 : ℕ) : ℝ)) by push_cast; ring,
        csqrt_nat_mul_self (n : ℕ) (p n + 1), csqrt_nat_mul_self (n : ℕ) (p n), ← sub_smul]
      congr 1; push_cast; ring
  · simp only [hnm, ↓reduceIte, zero_smul, sub_eq_zero]
    by_cases hp : p n = 0
    · simp [hp, Finsupp.single_eq_of_ne hnm]
    · have hc : p + Finsupp.single m 1 - Finsupp.single n 1 =
          p - Finsupp.single n 1 + Finsupp.single m 1 := by
        ext k; simp only [Finsupp.coe_tsub, Finsupp.coe_add, Pi.sub_apply, Pi.add_apply,
          Finsupp.single_apply]; split_ifs with h1 h2 <;> simp_all
      simp [hp, Finsupp.single_eq_of_ne hnm, Finsupp.single_eq_of_ne hnm.symm, hc, smul_smul,
        mul_comm]
/-- Adjoint relation $\langle a_n x, y \rangle = \langle x, a_n^* y \rangle$. -/
theorem inner_annihilMode_left (n : ℕ+) (x y : VirtualFockCore) :
    ⟪toFock (annihilMode n x), toFock y⟫_ℂ = ⟪toFock x, toFock (createMode n y)⟫_ℂ := by
  refine inner_toFock_ext (fun p q ↦ ?_) x y
  by_cases hp : p n = 0
  · have hne : p ≠ q + Finsupp.single n 1 := fun h ↦ by
      have := Finsupp.ext_iff.mp h n; simp [hp] at this
    simp only [annihilMode_coreKet, createMode_coreKet, hp, ↓reduceIte, map_zero, map_smul,
      inner_zero_left, inner_smul_right, toFock_coreKet, inner_fockKet, hne, mul_zero]
  · simp only [annihilMode_coreKet, createMode_coreKet, hp, ↓reduceIte, map_smul,
      inner_smul_left, inner_smul_right, Complex.conj_ofReal, inner_coreKet]
    by_cases heq : p = q + Finsupp.single n 1
    · subst heq; simp only [finsupp_sub_add_single, Finsupp.coe_add, Pi.add_apply,
        Finsupp.single_eq_same, ↓reduceIte, mul_one]; push_cast; rfl
    · simp [heq, show p - Finsupp.single n 1 ≠ q from
        fun h ↦ heq (by rw [← h, finsupp_add_sub_single hp])]

end ModeOperators

section MomentumAndSubspaces

/-- Total momentum weight $\sum_{n \ge 1} n p_n$ of an occupation configuration $p$. -/
@[expose] def momentumWeight (p : ℕ+ →₀ ℕ) : ℕ := p.sum fun n c ↦ (n : ℕ) * c
/-- Total momentum weight of the zero configuration is `0`. -/
@[simp] theorem momentumWeight_zero : momentumWeight 0 = 0 := by simp [momentumWeight]
/-- Total momentum weight of a single-mode configuration `Finsupp.single n c`. -/
@[simp] theorem momentumWeight_single (n : ℕ+) (c : ℕ) :
    momentumWeight (Finsupp.single n c) = (n : ℕ) * c := by simp [momentumWeight]
/-- Total momentum weight is additive under configuration addition. -/
@[simp] theorem momentumWeight_add (p q : ℕ+ →₀ ℕ) :
    momentumWeight (p + q) = momentumWeight p + momentumWeight q := by
  classical
  exact Finsupp.sum_add_index (fun _ _ ↦ by simp) (fun _ _ _ _ ↦ by ring)
/-- Subtracting one quantum in mode `n` lowers momentum weight by `n`. -/
theorem momentumWeight_sub_single {p : ℕ+ →₀ ℕ} {n : ℕ+} (hp : p n ≠ 0) :
    momentumWeight (p - Finsupp.single n 1) + n = momentumWeight p := by
  simpa [momentumWeight_add, momentumWeight_single] using
    congrArg momentumWeight (finsupp_add_sub_single hp)
/-- Total momentum operator $L_0$ on `VirtualFockCore`. -/
def totalMomentumOp : Module.End ℂ VirtualFockCore :=
  coreBasis.constr ℂ fun p ↦ (momentumWeight p : ℂ) • coreKet p
/-- Action of `totalMomentumOp` on a basis ket `coreKet p`. -/
@[simp] theorem totalMomentumOp_coreKet (p : ℕ+ →₀ ℕ) :
    totalMomentumOp (coreKet p) = (momentumWeight p : ℂ) • coreKet p := by
  simpa [totalMomentumOp] using
    coreBasis.constr_basis ℂ (fun q ↦ (momentumWeight q : ℂ) • coreKet q) p
/-- The total momentum operator annihilates the vacuum `coreVac`. -/
theorem totalMomentumOp_coreVac : totalMomentumOp coreVac = 0 := by simp [coreVac]
/-- Commutation relation $L_0 a_j = a_j (L_0 - j \mathbf{1})$. -/
theorem totalMomentumOp_annihilMode (j : ℕ+) :
    totalMomentumOp * annihilMode j = annihilMode j * (totalMomentumOp - (j : ℂ) • 1) := by
  refine coreBasis.ext fun p ↦ ?_
  simp only [coreBasis_apply, mul_apply_eq_comp, LinearMap.sub_apply, LinearMap.smul_apply,
    one_apply_eq_self, annihilMode_coreKet, totalMomentumOp_coreKet]
  by_cases hp : p j = 0
  · simp [hp]
  · have h : (momentumWeight (p - Finsupp.single j 1) : ℂ) = (momentumWeight p : ℂ) - j := by
      rw [eq_sub_iff_add_eq]; exact_mod_cast momentumWeight_sub_single hp
    simp [hp, h, ← sub_smul, smul_smul, mul_comm]
/-- Commutation relation $a_j^* L_0 = (L_0 - j \mathbf{1}) a_j^*$. -/
theorem createMode_totalMomentumOp (j : ℕ+) :
    createMode j * totalMomentumOp = (totalMomentumOp - (j : ℂ) • 1) * createMode j := by
  refine coreBasis.ext fun p ↦ ?_
  simp only [coreBasis_apply, mul_apply_eq_comp, LinearMap.sub_apply, LinearMap.smul_apply,
    one_apply_eq_self, totalMomentumOp_coreKet, map_smul, createMode_coreKet, smul_smul,
    ← sub_smul, momentumWeight_add, momentumWeight_single, mul_one, Nat.cast_add]
  congr 1; ring
/-- Active momentum modes appearing in the basis support of `x : VirtualFockCore`. -/
@[expose] def modeSupport (x : VirtualFockCore) : Finset ℕ+ :=
  (coreBasis.repr x).support.biUnion Finsupp.support
/-- Representation $L_0 x = \sum_{n \in S} a_n^* a_n x$ for `modeSupport x ⊆ S`. -/
theorem totalMomentumOp_eq_sum (x : VirtualFockCore) {S : Finset ℕ+} (hS : modeSupport x ⊆ S) :
    totalMomentumOp x = ∑ n ∈ S, createMode n (annihilMode n x) := by
  conv_lhs => rw [← sum_coreBasis_repr x]
  conv_rhs => rw [← sum_coreBasis_repr x]
  simp only [map_sum, map_smul]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hsingle (n : ℕ+) : createMode n (annihilMode n (coreKet p)) =
      (((n : ℕ) * p n : ℕ) : ℂ) • coreKet p := by
    by_cases hn : p n = 0
    · simp [hn]
    · simp only [annihilMode_coreKet, hn, ↓reduceIte, map_smul, createMode_coreKet,
        Finsupp.coe_tsub, Pi.sub_apply, Finsupp.single_eq_same, finsupp_add_sub_single hn,
        smul_smul]
      rw [csqrt_sub_add (n : ℕ) (p n) hn, csqrt_nat_mul_self (n : ℕ) (p n)]; push_cast; rfl
  simp_rw [totalMomentumOp_coreKet, hsingle, ← Finset.smul_sum, ← Finset.sum_smul, ← Nat.cast_sum,
    smul_smul]
  congr 2; rw [momentumWeight, Finsupp.sum, Finset.sum_subset
    ((Finset.subset_biUnion_of_mem Finsupp.support hp).trans hS)
    fun n _ hn ↦ by simp [Finsupp.notMem_support_iff.mp hn]]
/-- Series representation $L_0 x = \sum_{n \in \mathbb{N}_+} a_n^* a_n x$. -/
theorem totalMomentumOp_eq_tsum (x : VirtualFockCore) :
    totalMomentumOp x = ∑' n : ℕ+, createMode n (annihilMode n x) := by
  rw [tsum_eq_sum (s := modeSupport x) fun n hn ↦ ?_]
  · exact totalMomentumOp_eq_sum x Finset.Subset.rfl
  · rw [← sum_coreBasis_repr x, map_sum, map_sum]
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    simp [show p n = 0 from by
      by_contra h0; exact hn (Finset.mem_biUnion.mpr ⟨p, hp, Finsupp.mem_support_iff.mpr h0⟩)]

/-- `totalMomentumOp` is symmetric on `VirtualFockCore`. -/
theorem totalMomentumOp_symmetric (x y : VirtualFockCore) :
    ⟪toFock (totalMomentumOp x), toFock y⟫_ℂ = ⟪toFock x, toFock (totalMomentumOp y)⟫_ℂ := by
  refine inner_toFock_ext (fun p q ↦ ?_) x y
  simp only [totalMomentumOp_coreKet, map_smul, inner_smul_left, inner_smul_right,
    Complex.conj_natCast, inner_coreKet]; split_ifs with h <;> simp [h]
/-- `totalMomentumOp` is non-negative on `VirtualFockCore`. -/
theorem totalMomentumOp_nonneg (x : VirtualFockCore) :
    0 ≤ Complex.re ⟪toFock x, toFock (totalMomentumOp x)⟫_ℂ := by
  conv_rhs => rw [← sum_coreBasis_repr x]
  simp only [map_sum, map_smul, totalMomentumOp_coreKet, sum_inner, inner_sum, inner_smul_left,
    inner_smul_right, inner_coreKet, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq']
  rw [Complex.re_sum]; refine Finset.sum_nonneg fun p hp ↦ ?_; simp only [hp, ↓reduceIte]
  rw [show (coreBasis.repr x p * ((momentumWeight p : ℂ) *
      starRingEnd ℂ (coreBasis.repr x p))).re = (momentumWeight p : ℝ) *
      ((coreBasis.repr x p).re ^ 2 + (coreBasis.repr x p).im ^ 2) by
    simp [Complex.mul_re]; ring]; positivity

private lemma totalMomentumOp_createMode_pow (j : ℕ+) {x : VirtualFockCore} {c : ℂ}
    (hx : totalMomentumOp x = c • x) :
    ∀ k : ℕ, totalMomentumOp ((createMode j ^ k) x) = (c + (j : ℂ) * k) • (createMode j ^ k) x
  | 0 => by simpa using hx
  | k + 1 => by
    rw [pow_succ', mul_apply_eq_comp]
    have hcomm := createMode_totalMomentumOp j
    rw [sub_mul, smul_mul_assoc, one_mul, eq_sub_iff_add_eq] at hcomm
    have hstep := congrArg (· ((createMode j ^ k) x)) hcomm
    simp only [LinearMap.add_apply, mul_apply_eq_comp, LinearMap.smul_apply] at hstep
    rw [← hstep, totalMomentumOp_createMode_pow j hx k, map_smul, ← add_smul]
    congr 1; push_cast; ring
private lemma totalMomentumOp_prod_createMode_gen :
    ∀ {K : ℕ} (m : Fin K → ℕ+) (n : Fin K → ℕ),
      totalMomentumOp ((List.ofFn fun j : Fin K ↦ createMode (m j) ^ n j).prod coreVac) =
        ((∑ j : Fin K, (m j : ℕ) * n j : ℕ) : ℂ) •
          (List.ofFn fun j : Fin K ↦ createMode (m j) ^ n j).prod coreVac
  | 0, _, _ => by simp
  | K + 1, m, n => by
    rw [List.ofFn_succ, List.prod_cons, mul_apply_eq_comp, Fin.sum_univ_succ]
    simpa [Nat.cast_add, Nat.cast_mul, add_comm] using totalMomentumOp_createMode_pow (m 0)
      (totalMomentumOp_prod_createMode_gen (fun j ↦ m j.succ) (fun j ↦ n j.succ)) (n 0)
/-- Action of $L_0$ on any monomial state $\left(\prod_{j=1}^K (a_j^*)^{n_j}\right)|0\rangle$. -/
theorem totalMomentumOp_prod_createMode_coreVac (K : ℕ) (n : Fin K → ℕ) :
    totalMomentumOp ((List.ofFn fun j : Fin K ↦
        createMode ⟨j.1 + 1, Nat.succ_pos _⟩ ^ n j).prod coreVac) =
      ((∑ j : Fin K, (j.1 + 1) * n j : ℕ) : ℂ) •
        (List.ofFn fun j : Fin K ↦ createMode ⟨j.1 + 1, Nat.succ_pos _⟩ ^ n j).prod coreVac :=
  totalMomentumOp_prod_createMode_gen (fun j ↦ ⟨j.1 + 1, Nat.succ_pos _⟩) n

/-- Fixed-momentum subspace $\mathcal{H}(M)$ of `VirtualFock` for $M \in \mathbb{N}_0$. -/
@[expose] def momentumSubspace (M : ℕ) : Submodule ℂ VirtualFock :=
  Submodule.span ℂ (fockKet '' {p | momentumWeight p = M})
/-- Each basis ket `coreKet p` lies in `momentumSubspace (momentumWeight p)`. -/
theorem coreKet_mem_momentumSubspace (p : ℕ+ →₀ ℕ) :
    toFock (coreKet p) ∈ momentumSubspace (momentumWeight p) := by
  rw [toFock_coreKet]; exact Submodule.subset_span ⟨p, rfl, rfl⟩
/-- Signed-index momentum subspace $\mathcal{H}(M)$ with $\mathcal{H}(M) = \{0\}$ for $M < 0$. -/
def momentumSubspaceInt (M : ℤ) : Submodule ℂ VirtualFock :=
  if 0 ≤ M then momentumSubspace M.toNat else ⊥
/-- For $M < 0$, `momentumSubspaceInt M` is the trivial subspace `⊥`. -/
@[simp] theorem momentumSubspaceInt_of_neg {M : ℤ} (h : M < 0) : momentumSubspaceInt M = ⊥ := by
  simp [momentumSubspaceInt, not_le.mpr h]
/-- Only finitely many occupation configurations have total momentum `M`. -/
theorem finite_momentumWeight_eq (M : ℕ) : Set.Finite {p : ℕ+ →₀ ℕ | momentumWeight p = M} := by
  refine Set.Finite.of_finite_image (f := fun p : ℕ+ →₀ ℕ ↦ fun i : Fin M ↦
      (⟨min (p ⟨i.1 + 1, Nat.succ_pos _⟩) M, Nat.lt_succ_of_le (min_le_right _ _)⟩ : Fin (M + 1)))
    (Set.toFinite _) fun p hp q hq heq ↦ ?_
  have hle (r : ℕ+ →₀ ℕ) (hr : momentumWeight r = M) (n : ℕ+) (hn : r n ≠ 0) :
      (n : ℕ) ≤ M ∧ r n ≤ M := by
    have hs : (n : ℕ) * r n ≤ M := hr ▸ Finset.single_le_sum (f := fun m : ℕ+ ↦ (m : ℕ) * r m)
      (fun _ _ ↦ Nat.zero_le _) (Finsupp.mem_support_iff.mpr hn)
    exact ⟨le_trans (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hn)) hs,
      le_trans (Nat.le_mul_of_pos_left _ n.pos) hs⟩
  ext n; by_cases hn : (n : ℕ) ≤ M
  · have hv := congrArg Fin.val (congrFun heq ⟨(n : ℕ) - 1, by have := n.pos; omega⟩)
    dsimp only at hv; rw [show (⟨(n : ℕ) - 1 + 1, Nat.succ_pos _⟩ : ℕ+) = n from
      Subtype.ext (Nat.sub_add_cancel n.pos)] at hv
    rwa [min_eq_left (if h0 : p n = 0 then by omega else (hle p hp n h0).2),
      min_eq_left (if h0 : q n = 0 then by omega else (hle q hq n h0).2)] at hv
  · rw [not_ne_iff.mp fun h ↦ hn (hle p hp n h).1, not_ne_iff.mp fun h ↦ hn (hle q hq n h).1]
/-- Each momentum eigenspace $\mathcal{H}(M)$ is finite-dimensional. -/
instance instFiniteDimensionalMomentumSubspace (M : ℕ) :
    FiniteDimensional ℂ (momentumSubspace M) :=
  FiniteDimensional.span_of_finite ℂ ((finite_momentumWeight_eq M).image fockKet)

/-- Distinct momentum eigenspaces are mutually orthogonal. -/
theorem momentumSubspace_orthogonal {M M' : ℕ} (h : M ≠ M') :
    momentumSubspace M ⟂ momentumSubspace M' := by
  rw [momentumSubspace, momentumSubspace, Submodule.isOrtho_iff_inner_eq]; intro x hx y hy
  induction hx using Submodule.span_induction with
  | zero => simp
  | add _ _ _ _ a b => rw [inner_add_left, a, b, add_zero]
  | smul _ _ _ a => rw [inner_smul_left, a, mul_zero]
  | mem _ hp =>
    rcases hp with ⟨p, hp, rfl⟩
    induction hy using Submodule.span_induction with
    | zero => simp
    | add _ _ _ _ a b => rw [inner_add_right, a, b, add_zero]
    | smul _ _ _ a => rw [inner_smul_right, a, mul_zero]
    | mem _ hq =>
      rcases hq with ⟨q, hq, rfl⟩; simp [show p ≠ q from fun h0 ↦ h (by rw [← hp, ← hq, h0])]
/-- Any two vectors in distinct momentum eigenspaces are orthogonal. -/
theorem inner_eq_zero_of_mem_momentumSubspace {M M' : ℕ} (h : M ≠ M') {x y : VirtualFock}
    (hx : x ∈ momentumSubspace M) (hy : y ∈ momentumSubspace M') : ⟪x, y⟫_ℂ = 0 :=
  (Submodule.isOrtho_iff_inner_eq.mp (momentumSubspace_orthogonal h)) x hx y hy

/-- The algebraic sum of all momentum eigenspaces is dense in `VirtualFock`. -/
theorem iSup_momentumSubspace_topologicalClosure :
    (⨆ M : ℕ, momentumSubspace M).topologicalClosure = ⊤ := by
  refine eq_top_iff.mpr ?_
  have hcore : VirtualFockCore ≤ ⨆ M : ℕ, momentumSubspace M := by
    rw [Submodule.span_le]; rintro _ ⟨p, rfl⟩
    exact Submodule.mem_iSup_of_mem (momentumWeight p) (Submodule.subset_span ⟨p, rfl, rfl⟩)
  rw [← show VirtualFockCore.topologicalClosure = ⊤ from by
    simpa only [coe_fockHilbertBasis] using fockHilbertBasis.dense_span]
  exact Submodule.topologicalClosure_mono hcore
/-- Orthogonal Hilbert-sum decomposition
$\mathcal{H} = \bigoplus_{M \in \mathbb{N}_0} \mathcal{H}(M)$. -/
theorem isHilbertSum_momentumSubspace :
    IsHilbertSum ℂ (fun M : ℕ ↦ momentumSubspace M) fun M ↦ (momentumSubspace M).subtypeₗᵢ := by
  refine IsHilbertSum.mkInternal _ ?_ iSup_momentumSubspace_topologicalClosure.ge
  rw [orthogonalFamily_iff_pairwise]; exact fun _ _ h ↦ momentumSubspace_orthogonal h
/-- Orthogonal projection $P_M : \mathcal{H} \to \mathcal{H}$ onto $\mathcal{H}(M)$. -/
def projMomentum (M : ℕ) : VirtualFock →L[ℂ] VirtualFock := (momentumSubspace M).starProjection
/-- Every $v \in \mathcal{H}$ expands as $v = \sum_{M=0}^\infty P_M v$. -/
theorem hasSum_projMomentum (v : VirtualFock) : HasSum (fun M : ℕ ↦ projMomentum M v) v := by
  have hs := isHilbertSum_momentumSubspace.hasSum_linearIsometryEquiv_symm
    (isHilbertSum_momentumSubspace.linearIsometryEquiv v)
  rw [LinearIsometryEquiv.symm_apply_apply] at hs
  refine hs.congr_fun fun M ↦ ?_
  change projMomentum M v = (isHilbertSum_momentumSubspace.linearIsometryEquiv v M : VirtualFock)
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero (K := momentumSubspace M) (u := v)
    (v := (isHilbertSum_momentumSubspace.linearIsometryEquiv v M : VirtualFock))
    (Subtype.coe_prop _) fun u hu ↦ ?_
  rw [inner_sub_left, sub_eq_zero, eq_comm]
  have htsum := hs.mapL (innerSLFlip ℂ (E := VirtualFock) u)
  simp only [innerSLFlip_apply_apply, Submodule.coe_subtypeₗᵢ, Submodule.coe_subtype] at htsum
  rw [← htsum.tsum_eq, tsum_eq_single M]
  intro m hm; exact inner_eq_zero_of_mem_momentumSubspace hm (Subtype.coe_prop _) hu
/-- Maximum momentum weight among the basis components of `x : VirtualFockCore`. -/
@[expose] def maxMomentum (x : VirtualFockCore) : ℕ :=
  (coreBasis.repr x).support.sup momentumWeight
/-- Coordinate characterization of membership in $\mathcal{H}(M)$ for core vectors. -/
theorem mem_momentumSubspace_iff (M : ℕ) (x : VirtualFockCore) :
    toFock x ∈ momentumSubspace M ↔ ∀ p, coreBasis.repr x p ≠ 0 → momentumWeight p = M := by
  constructor
  · intro hx p hp; by_contra hne
    have h0 := inner_eq_zero_of_mem_momentumSubspace (M := momentumWeight p) (M' := M) hne
      (Submodule.subset_span ⟨p, rfl, rfl⟩) hx
    have hcoord : ⟪fockKet p, toFock x⟫_ℂ = coreBasis.repr x p := by
      have h1 : ⟪toFock (coreKet p), toFock x⟫_ℂ = coreBasis.repr x p := by
        rw [inner_toFock_eq, ← coreBasis_apply, coreBasis.repr_self]
        simp [Finsupp.sum_single_index]
      simpa only [toFock_coreKet] using h1
    exact hp (hcoord.symm.trans h0)
  · intro h; rw [← sum_coreBasis_repr x, map_sum]
    exact Submodule.sum_mem _ fun p hp ↦ Submodule.smul_mem _ _
      (Submodule.subset_span ⟨p, h p (Finsupp.mem_support_iff.mp hp), rfl⟩)
/-- Coordinate characterization of membership in $\mathcal{H}(M)$ for $M \in \mathbb{Z}$. -/
theorem mem_momentumSubspaceInt_iff (M : ℤ) (x : VirtualFockCore) :
    toFock x ∈ momentumSubspaceInt M ↔
      ∀ p, coreBasis.repr x p ≠ 0 → (momentumWeight p : ℤ) = M := by
  by_cases hM : 0 ≤ M
  · simp only [momentumSubspaceInt, hM, ↓reduceIte, mem_momentumSubspace_iff]
    exact ⟨fun h p hp ↦ by have := h p hp; omega, fun h p hp ↦ by have := h p hp; omega⟩
  · simp only [momentumSubspaceInt, hM, ↓reduceIte, Submodule.mem_bot]
    refine ⟨fun hx p hp ↦ ?_, fun h ↦ ?_⟩
    · have hx0 : x = 0 := toFock.injective (hx.trans (map_zero toFock).symm); simp [hx0] at hp
    · have hrep : coreBasis.repr x = 0 := Finsupp.ext fun p ↦ by
        by_contra hp; have := h p hp; omega
      have hx0 : x = 0 := coreBasis.repr.injective (by simpa using hrep); simp [hx0]

end MomentumAndSubspaces

section DWOperators

/-- Finite set of positive integers $\{1, \dots, \ell\}$. -/
@[expose] def pnatIcc (ℓ : ℕ) : Finset ℕ+ :=
  (Finset.range ℓ).map ⟨Nat.succPNat, Nat.succPNat_injective⟩
/-- Membership characterization for `pnatIcc ℓ`. -/
theorem mem_pnatIcc_iff {ℓ : ℕ} {n : ℕ+} : n ∈ pnatIcc ℓ ↔ (n : ℕ) ≤ ℓ := by
  simp only [pnatIcc, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
  exact ⟨fun ⟨k, hk, h⟩ ↦ by subst h; simp only [Nat.succPNat_coe]; omega,
    fun hn ↦ ⟨(n : ℕ) - 1, by have := n.pos; omega, Subtype.ext (Nat.sub_add_cancel n.pos)⟩⟩
/-- Compositions of `ℓ` into `k` positive-integer parts. -/
@[expose] def momentumComps (k ℓ : ℕ) : Finset (Fin k → ℕ+) :=
  (Fintype.piFinset fun _ : Fin k ↦ pnatIcc ℓ).filter fun j ↦ ∑ s, (j s : ℕ) = ℓ
/-- Membership characterization for `momentumComps k ℓ`. -/
theorem mem_momentumComps_iff {k ℓ : ℕ} {j : Fin k → ℕ+} :
    j ∈ momentumComps k ℓ ↔ (∀ s, (j s : ℕ) ≤ ℓ) ∧ ∑ s, (j s : ℕ) = ℓ := by
  simp [momentumComps, mem_pnatIcc_iff]
/-- Zero-length compositions equal `Finset.univ` when `ℓ = 0` and `∅` otherwise. -/
@[simp] theorem momentumComps_zero_left {ℓ : ℕ} :
    momentumComps 0 ℓ = if ℓ = 0 then Finset.univ else ∅ := by
  ext j; split_ifs with h
  · simp only [Finset.mem_univ, iff_true, mem_momentumComps_iff, h]
    exact ⟨fun s ↦ Fin.elim0 s, Fin.sum_univ_zero _⟩
  · simp only [Finset.notMem_empty, iff_false, mem_momentumComps_iff]
    exact fun h0 ↦ h (by rw [Fin.sum_univ_zero] at h0; exact h0.2.symm)
/-- Ordered product $\prod_{t=0}^{k-1} \mathrm{op}(j_t)$ of mode operators. -/
def modeProd (op : ℕ+ → Module.End ℂ VirtualFockCore) {k : ℕ} (j : Fin k → ℕ+) :
    Module.End ℂ VirtualFockCore := (List.ofFn fun t ↦ op (j t)).prod
/-- Empty mode product equals the identity operator. -/
@[simp] theorem modeProd_zero (op : ℕ+ → Module.End ℂ VirtualFockCore) (j : Fin 0 → ℕ+) :
    modeProd op j = 1 := by simp [modeProd]
/-- Head-tail decomposition of `modeProd` along `Fin.succ`. -/
theorem modeProd_succ (op : ℕ+ → Module.End ℂ VirtualFockCore) {k : ℕ} (j : Fin (k + 1) → ℕ+) :
    modeProd op j = op (j 0) * modeProd op (fun t ↦ j t.succ) := by
  simp [modeProd, List.ofFn_succ]
/-- Init-last decomposition of `modeProd` along `Fin.castSucc` and `Fin.last`. -/
theorem modeProd_succ' (op : ℕ+ → Module.End ℂ VirtualFockCore) {k : ℕ} (j : Fin (k + 1) → ℕ+) :
    modeProd op j = modeProd op (fun t : Fin k ↦ j t.castSucc) * op (j (Fin.last k)) := by
  rw [modeProd, modeProd, List.ofFn_succ', List.prod_concat]
/-- Momentum-`ℓ` coefficient in the formal exponential series $\exp(\alpha \sum_n op(n)/n)$. -/
def dExpSeries (op : ℕ+ → Module.End ℂ VirtualFockCore) (α : ℂ) (ℓ : ℕ) :
    Module.End ℂ VirtualFockCore :=
  if ℓ = 0 then 1
  else ∑ k ∈ Finset.Icc 1 ℓ, (α ^ k / (k.factorial : ℂ)) •
    ∑ j ∈ momentumComps k ℓ, (∏ s, (1 / (j s : ℂ))) • modeProd op j
/-- Zero-momentum exponential mode series equals `1`. -/
@[simp] theorem dExpSeries_zero (op : ℕ+ → Module.End ℂ VirtualFockCore) (α : ℂ) :
    dExpSeries op α 0 = 1 := by simp [dExpSeries]
/-- Positive-momentum formula for `dExpSeries`. -/
theorem dExpSeries_of_ne_zero (op : ℕ+ → Module.End ℂ VirtualFockCore) (α : ℂ) {ℓ : ℕ}
    (h : ℓ ≠ 0) :
    dExpSeries op α ℓ = ∑ k ∈ Finset.Icc 1 ℓ, (α ^ k / (k.factorial : ℂ)) •
      ∑ j ∈ momentumComps k ℓ, (∏ s, (1 / (j s : ℂ))) • modeProd op j := by
  simp [dExpSeries, h]
/-- Integer-indexed exponential mode series, vanishing for negative momentum indices. -/
@[expose] def dExpInt (op : ℕ+ → Module.End ℂ VirtualFockCore) (α : ℂ) (ℓ : ℤ) :
    Module.End ℂ VirtualFockCore := if 0 ≤ ℓ then dExpSeries op α ℓ.toNat else 0
/-- Defining equation for `dExpInt`. -/
theorem dExpInt_def (op : ℕ+ → Module.End ℂ VirtualFockCore) (α : ℂ) (ℓ : ℤ) :
    dExpInt op α ℓ = if 0 ≤ ℓ then dExpSeries op α ℓ.toNat else 0 := rfl
/-- Annihilation exponential mode operator $D_\ell^+$. -/
@[expose] def DPlus (q : ℕ) (ℓ : ℤ) : Module.End ℂ VirtualFockCore :=
  dExpInt annihilMode (-(Real.sqrt q : ℂ)) ℓ
/-- Creation exponential mode operator $D_\ell^-$. -/
@[expose] def DMinus (q : ℕ) (ℓ : ℤ) : Module.End ℂ VirtualFockCore :=
  dExpInt createMode (Real.sqrt q : ℂ) ℓ
/-- Adjoint $(D_\ell^-)^*$ of $D_\ell^-$ on `VirtualFockCore`. -/
@[expose] def dMinusAdj (q : ℕ) (ℓ : ℤ) : Module.End ℂ VirtualFockCore :=
  dExpInt annihilMode (Real.sqrt q : ℂ) ℓ
/-- Adjoint $(D_\ell^+)^*$ of $D_\ell^+$ on `VirtualFockCore`. -/
@[expose] def dPlusAdj (q : ℕ) (ℓ : ℤ) : Module.End ℂ VirtualFockCore :=
  dExpInt createMode (-(Real.sqrt q : ℂ)) ℓ
/-- Defining equation for `DPlus`. -/
theorem dPlus_def (q : ℕ) (ℓ : ℤ) :
    DPlus q ℓ = dExpInt annihilMode (-(Real.sqrt q : ℂ)) ℓ := rfl
/-- Defining equation for `DMinus`. -/
theorem dMinus_def (q : ℕ) (ℓ : ℤ) :
    DMinus q ℓ = dExpInt createMode (Real.sqrt q : ℂ) ℓ := rfl
/-- Defining equation for `dMinusAdj`. -/
theorem dMinusAdj_def (q : ℕ) (ℓ : ℤ) :
    dMinusAdj q ℓ = dExpInt annihilMode (Real.sqrt q : ℂ) ℓ := rfl
/-- Defining equation for `dPlusAdj`. -/
theorem dPlusAdj_def (q : ℕ) (ℓ : ℤ) :
    dPlusAdj q ℓ = dExpInt createMode (-(Real.sqrt q : ℂ)) ℓ := rfl
/-- At zero momentum shift, $D_0^+ = 1$. -/
@[simp] theorem dPlus_zero (q : ℕ) : DPlus q 0 = 1 := by simp [DPlus, dExpInt]
/-- At zero momentum shift, $D_0^- = 1$. -/
@[simp] theorem dMinus_zero (q : ℕ) : DMinus q 0 = 1 := by simp [DMinus, dExpInt]
/-- At zero momentum shift, $(D_0^-)^* = 1$. -/
@[simp] theorem dMinusAdj_zero (q : ℕ) : dMinusAdj q 0 = 1 := by simp [dMinusAdj, dExpInt]
/-- For $\ell < 0$, $D_\ell^+ = 0$. -/
theorem dPlus_of_neg (q : ℕ) {ℓ : ℤ} (h : ℓ < 0) : DPlus q ℓ = 0 := by
  simp [DPlus, dExpInt, not_le.mpr h]
/-- For $\ell < 0$, $D_\ell^- = 0$. -/
theorem dMinus_of_neg (q : ℕ) {ℓ : ℤ} (h : ℓ < 0) : DMinus q ℓ = 0 := by
  simp [DMinus, dExpInt, not_le.mpr h]
/-- For $\ell < 0$, $(D_\ell^-)^* = 0$. -/
theorem dMinusAdj_of_neg (q : ℕ) {ℓ : ℤ} (h : ℓ < 0) : dMinusAdj q ℓ = 0 := by
  simp [dMinusAdj, dExpInt, not_le.mpr h]
/-- Explicit expansion of $D_\ell^+$ for $\ell > 0$. -/
theorem dPlus_of_pos (q : ℕ) {ℓ : ℕ} (h : 0 < ℓ) :
    DPlus q (ℓ : ℤ) = ∑ k ∈ Finset.Icc 1 ℓ,
      ((Real.sqrt q : ℂ) ^ k / (k.factorial : ℂ) * (-1 : ℂ) ^ k) •
        ∑ j ∈ (Fintype.piFinset fun _ : Fin k ↦
            (Finset.range ℓ).map ⟨Nat.succPNat, Nat.succPNat_injective⟩).filter
              (fun j ↦ ∑ s, (j s : ℕ) = ℓ),
          (∏ s, (1 / ((j s : ℕ) : ℂ))) • (List.ofFn fun t ↦ annihilMode (j t)).prod := by
  simp only [DPlus, dExpInt, Int.natCast_nonneg, ↓reduceIte, Int.toNat_natCast, dExpSeries,
    h.ne', momentumComps, modeProd, pnatIcc]
  exact Finset.sum_congr rfl fun k _ ↦ congrArg (· • _) (by ring)
/-- Explicit expansion of $D_\ell^-$ for $\ell > 0$. -/
theorem dMinus_of_pos (q : ℕ) {ℓ : ℕ} (h : 0 < ℓ) :
    DMinus q (ℓ : ℤ) = ∑ k ∈ Finset.Icc 1 ℓ,
      ((Real.sqrt q : ℂ) ^ k / (k.factorial : ℂ)) •
        ∑ j ∈ (Fintype.piFinset fun _ : Fin k ↦
            (Finset.range ℓ).map ⟨Nat.succPNat, Nat.succPNat_injective⟩).filter
              (fun j ↦ ∑ s, (j s : ℕ) = ℓ),
          (∏ s, (1 / ((j s : ℕ) : ℂ))) • (List.ofFn fun t ↦ createMode (j t)).prod := by
  simp [DMinus, dExpInt, h.ne', dExpSeries, momentumComps, modeProd, pnatIcc]

/-- Vertex operator $W_m = \sum_{\ell \in \mathbb{Z}} D_{m+\ell}^- D_\ell^+$. -/
def WOp (q : ℕ) (m : ℤ) : Module.End ℂ VirtualFockCore :=
  coreBasis.constr ℂ fun p ↦
    ∑ ℓ ∈ Finset.range (momentumWeight p + 1), DMinus q (m + ℓ) (DPlus q ℓ (coreKet p))

private lemma mem_momentumSubspaceInt_of_coreKet {f : Module.End ℂ VirtualFockCore} {M s : ℤ}
    (hf : ∀ p : ℕ+ →₀ ℕ, (momentumWeight p : ℤ) = M →
      toFock (f (coreKet p)) ∈ momentumSubspaceInt (M + s))
    {x : VirtualFockCore} (hx : toFock x ∈ momentumSubspaceInt M) :
    toFock (f x) ∈ momentumSubspaceInt (M + s) := by
  rw [mem_momentumSubspaceInt_iff] at hx; rw [← sum_coreBasis_repr x, map_sum, map_sum]
  exact Submodule.sum_mem _ fun p hp ↦ by
    rw [map_smul, map_smul]
    exact Submodule.smul_mem _ _ (hf p (hx p (Finsupp.mem_support_iff.mp hp)))
private lemma annihilMode_mem_shift (n : ℕ+) (M : ℤ) (x : VirtualFockCore)
    (hx : toFock x ∈ momentumSubspaceInt M) :
    toFock (annihilMode n x) ∈ momentumSubspaceInt (M + (-1 : ℤ) * n) := by
  refine mem_momentumSubspaceInt_of_coreKet (fun p hp ↦ ?_) hx
  rw [annihilMode_coreKet]; split_ifs with hn
  · simp
  · rw [map_smul]; refine Submodule.smul_mem _ _ ((mem_momentumSubspaceInt_iff _ _).mpr ?_)
    intro q hq; have hq0 : q = p - Finsupp.single n 1 := by
      by_contra hne; apply hq
      rw [← coreBasis_apply, coreBasis.repr_self, Finsupp.single_eq_of_ne hne]
    have := momentumWeight_sub_single hn; subst hq0; omega
private lemma createMode_mem_shift (n : ℕ+) (M : ℤ) (x : VirtualFockCore)
    (hx : toFock x ∈ momentumSubspaceInt M) :
    toFock (createMode n x) ∈ momentumSubspaceInt (M + (1 : ℤ) * n) := by
  refine mem_momentumSubspaceInt_of_coreKet (fun p hp ↦ ?_) hx
  rw [createMode_coreKet, map_smul]
  refine Submodule.smul_mem _ _ ((mem_momentumSubspaceInt_iff _ _).mpr fun q hq ↦ ?_)
  have hq0 : q = p + Finsupp.single n 1 := by
    by_contra hne; apply hq
    rw [← coreBasis_apply, coreBasis.repr_self, Finsupp.single_eq_of_ne hne]
  subst hq0; simp [momentumWeight_add, momentumWeight_single, ← hp]
private lemma modeProd_mem_shift {op : ℕ+ → Module.End ℂ VirtualFockCore} (s : ℤ)
    (hop : ∀ (n : ℕ+) (M : ℤ) (x : VirtualFockCore),
      toFock x ∈ momentumSubspaceInt M → toFock (op n x) ∈ momentumSubspaceInt (M + s * n)) :
    ∀ {k : ℕ} (j : Fin k → ℕ+) (M : ℤ) (x : VirtualFockCore),
      toFock x ∈ momentumSubspaceInt M →
        toFock (modeProd op j x) ∈ momentumSubspaceInt (M + s * ∑ t, (j t : ℕ))
  | 0, _, M, x, hx => by simpa [modeProd] using hx
  | k + 1, j, M, x, hx => by
    rw [modeProd_succ, mul_apply_eq_comp, Fin.sum_univ_succ]
    convert hop (j 0) _ _ (modeProd_mem_shift s hop (fun t ↦ j t.succ) M x hx) using 2
    push_cast; ring
private lemma dExpInt_mem_shift {op : ℕ+ → Module.End ℂ VirtualFockCore} (s : ℤ)
    (hop : ∀ (n : ℕ+) (M : ℤ) (x : VirtualFockCore),
      toFock x ∈ momentumSubspaceInt M → toFock (op n x) ∈ momentumSubspaceInt (M + s * n))
    (α : ℂ) (ℓ M : ℤ) {x : VirtualFockCore} (hx : toFock x ∈ momentumSubspaceInt M) :
    toFock (dExpInt op α ℓ x) ∈ momentumSubspaceInt (M + s * ℓ) := by
  by_cases hℓ : 0 ≤ ℓ
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hℓ
    rcases eq_or_ne n 0 with rfl | hn
    · simpa [dExpInt] using hx
    · simp only [dExpInt, Int.natCast_nonneg, ↓reduceIte, Int.toNat_natCast, dExpSeries, hn,
        LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply, map_sum, map_smul]
      exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ <|
        Submodule.sum_mem _ fun j hj ↦ Submodule.smul_mem _ _ <| by
          simpa [(Finset.mem_filter.mp hj).2] using modeProd_mem_shift s hop j M x hx
  · simp [dExpInt, hℓ]

/-- Momentum shift for $D_\ell^+$: $D_\ell^+ \mathcal{H}(M) \subseteq \mathcal{H}(M - \ell)$. -/
theorem dPlus_mem_momentumSubspace (q : ℕ) (ℓ : ℤ) (M : ℕ) {x : VirtualFockCore}
    (hx : toFock x ∈ momentumSubspace M) :
    toFock (DPlus q ℓ x) ∈ momentumSubspaceInt ((M : ℤ) - ℓ) := by
  simpa [DPlus, sub_eq_add_neg] using dExpInt_mem_shift (-1) annihilMode_mem_shift
    (-(Real.sqrt q : ℂ)) ℓ M (by simpa [momentumSubspaceInt] using hx)
/-- Momentum shift for $D_\ell^-$: $D_\ell^- \mathcal{H}(M) \subseteq \mathcal{H}(M + \ell)$. -/
theorem dMinus_mem_momentumSubspace (q : ℕ) (ℓ : ℤ) (M : ℕ) {x : VirtualFockCore}
    (hx : toFock x ∈ momentumSubspace M) :
    toFock (DMinus q ℓ x) ∈ momentumSubspaceInt ((M : ℤ) + ℓ) := by
  simpa [DMinus] using dExpInt_mem_shift 1 createMode_mem_shift (Real.sqrt q : ℂ) ℓ M
    (by simpa [momentumSubspaceInt] using hx)
/-- Momentum shift for $(D_\ell^-)^*$:
$(D_\ell^-)^* \mathcal{H}(M) \subseteq \mathcal{H}(M - \ell)$. -/
theorem dMinusAdj_mem_momentumSubspace (q : ℕ) (ℓ : ℤ) (M : ℕ) {x : VirtualFockCore}
    (hx : toFock x ∈ momentumSubspace M) :
    toFock (dMinusAdj q ℓ x) ∈ momentumSubspaceInt ((M : ℤ) - ℓ) := by
  simpa [dMinusAdj, sub_eq_add_neg] using dExpInt_mem_shift (-1) annihilMode_mem_shift
    (Real.sqrt q : ℂ) ℓ M (by simpa [momentumSubspaceInt] using hx)

/-- Maximum momentum of a basis ket `coreKet p` is at most `momentumWeight p`. -/
theorem maxMomentum_coreKet_le (p : ℕ+ →₀ ℕ) :
    maxMomentum (coreKet p) ≤ momentumWeight p := by
  rw [maxMomentum, ← coreBasis_apply, coreBasis.repr_self]
  exact Finset.sup_le fun q hq ↦ by
    rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hq)]
/-- Maximum momentum of the vacuum `coreVac` is `0`. -/
@[simp] theorem maxMomentum_coreVac : maxMomentum coreVac = 0 := by
  simpa [coreVac_def] using maxMomentum_coreKet_le 0
/-- $D_\ell^+ x = 0$ whenever $\ell > \mathrm{maxMomentum}(x)$. -/
theorem dPlus_eq_zero_of_maxMomentum_lt (q : ℕ) {ℓ : ℤ} {x : VirtualFockCore}
    (h : (maxMomentum x : ℤ) < ℓ) : DPlus q ℓ x = 0 := by
  rw [← sum_coreBasis_repr x, map_sum]; refine Finset.sum_eq_zero fun p hp ↦ ?_
  have hsh := dPlus_mem_momentumSubspace q ℓ (momentumWeight p) (coreKet_mem_momentumSubspace p)
  have hlt : (momentumWeight p : ℤ) - ℓ < 0 := by
    have : momentumWeight p ≤ maxMomentum x := Finset.le_sup hp; omega
  simp only [momentumSubspaceInt_of_neg hlt, Submodule.mem_bot] at hsh
  rw [map_smul, toFock.injective (hsh.trans (map_zero toFock).symm), smul_zero]

/-- Finite-cutoff formula $W_m x = \sum_{\ell=0}^N D_{m+\ell}^- D_\ell^+ x$. -/
theorem wOp_apply_eq_sum (q : ℕ) (m : ℤ) (x : VirtualFockCore) {N : ℕ} (hN : maxMomentum x ≤ N) :
    WOp q m x = ∑ ℓ ∈ Finset.range (N + 1), DMinus q (m + ℓ) (DPlus q ℓ x) := by
  conv_lhs => rw [← sum_coreBasis_repr x, map_sum]
  conv_rhs => rw [← sum_coreBasis_repr x]
  simp only [map_sum, map_smul]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hcb : WOp q m (coreKet p) = ∑ ℓ ∈ Finset.range (momentumWeight p + 1),
      DMinus q (m + ℓ) (DPlus q ℓ (coreKet p)) := by simp [WOp, ← coreBasis_apply]
  rw [hcb, Finset.smul_sum]
  refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (le_trans (Finset.le_sup hp) hN)))
    fun ℓ _ hℓ ↦ ?_
  rw [Finset.mem_range, not_lt] at hℓ; have hmax := maxMomentum_coreKet_le p
  rw [dPlus_eq_zero_of_maxMomentum_lt q (by omega), map_zero, smul_zero]
/-- Series formula $W_m x = \sum_{\ell \in \mathbb{Z}} D_{m+\ell}^- D_\ell^+ x$. -/
theorem wOp_apply_eq_tsum (q : ℕ) (m : ℤ) (x : VirtualFockCore) :
    WOp q m x = ∑' ℓ : ℤ, DMinus q (m + ℓ) (DPlus q ℓ x) := by
  rw [wOp_apply_eq_sum q m x le_rfl,
    tsum_eq_sum (s := (Finset.range (maxMomentum x + 1)).image Int.ofNat)]
  · exact (Finset.sum_image (f := fun ℓ : ℤ ↦ DMinus q (m + ℓ) (DPlus q ℓ x))
      fun _ _ _ _ h ↦ Int.ofNat.inj h).symm
  · intro ℓ hℓ; by_cases h0 : 0 ≤ ℓ
    · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h0
      have hn : maxMomentum x < n := by
        by_contra hle; exact hℓ (Finset.mem_image.mpr ⟨n, Finset.mem_range.mpr (by omega), rfl⟩)
      rw [dPlus_eq_zero_of_maxMomentum_lt q (by exact_mod_cast hn), map_zero]
    · rw [dPlus_of_neg q (not_le.mp h0), LinearMap.zero_apply, map_zero]
/-- Momentum shift for $W_k$: $W_k \mathcal{H}(M) \subseteq \mathcal{H}(M + k)$. -/
theorem wOp_mem_momentumSubspace (q : ℕ) (k : ℤ) (M : ℕ) {x : VirtualFockCore}
    (hx : toFock x ∈ momentumSubspace M) :
    toFock (WOp q k x) ∈ momentumSubspaceInt ((M : ℤ) + k) := by
  rw [wOp_apply_eq_sum q k x le_rfl, map_sum]; refine Submodule.sum_mem _ fun ℓ _ ↦ ?_
  have hd := dPlus_mem_momentumSubspace q ℓ M hx
  by_cases hMℓ : (0 : ℤ) ≤ (M : ℤ) - ℓ
  · simp only [momentumSubspaceInt, hMℓ, ↓reduceIte] at hd
    have h2 := dMinus_mem_momentumSubspace q (k + ℓ) ((M : ℤ) - ℓ).toNat hd
    rw [Int.toNat_of_nonneg hMℓ] at h2
    simpa [show ((M : ℤ) - ℓ) + (k + ℓ) = (M : ℤ) + k by omega] using h2
  · simp only [momentumSubspaceInt, hMℓ, ↓reduceIte, Submodule.mem_bot] at hd
    simp [toFock.injective (hd.trans (map_zero toFock).symm)]

end DWOperators
end
end Papers.arxiv_2601_12165
